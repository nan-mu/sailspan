//! An index of necessary conditions for the first visit. A fixed location
//! requires a reachable visit and a universal check over ALL its alternatives.
//! Cross-family order and possible aliasing are checked independently.
use std::collections::BTreeMap;

use isla_lib::smt::smtlib::bits64;

use super::{
    Directory, FirstLocation, TreeResult,
    proof::{ProofIndex, Tree, coordinates},
    solver::{Engine, and, combine, eq, not},
};

pub(super) fn resource(kind: &'static str) -> &'static str {
    match kind {
        "packet_read" | "packet_write" => "packet",
        "context_read" | "context_write" => "context",
        "helper_call" | "map_lookup" | "map_read" | "map_write" => "map",
        "rodata_read" => "rodata",
        _ => kind,
    }
}

fn first_location(engine: &mut Engine<'_>, tree: &Tree) -> Result<Option<FirstLocation>, String> {
    let fields = coordinates(tree.site.kind);
    let first = &tree.word[0];
    if fields.is_empty()
        || !engine.sat(&combine(
            first.iter().map(|x| x.guard.clone()).collect(),
            false,
        ))?
    {
        return Ok(None);
    }
    let proposed = {
        let mut model = engine.model();
        let mut observed = None;
        for case in first {
            if model.scalar(&case.guard)? != 0 {
                observed = Some(case);
                break;
            }
        }
        let case = observed.ok_or("no enabled first visit in the model")?;
        fields
            .iter()
            .map(|&(field, _)| Ok((field, model.scalar(&case.fields[field])?)))
            .collect::<Result<FirstLocation, String>>()?
    };
    let alternatives = first
        .iter()
        .map(|case| {
            let same = fields
                .iter()
                .map(|&(field, width)| {
                    eq(case.fields[field].clone(), bits64(proposed[field], width))
                })
                .collect();
            and(case.guard.clone(), not(combine(same, true)))
        })
        .collect();
    Ok((!engine.sat(&combine(alternatives, false))?).then_some(proposed))
}

#[derive(Default)]
struct Group {
    all: Vec<usize>,
    fixed: BTreeMap<FirstLocation, Vec<usize>>,
    unrestricted: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Index {
    groups: BTreeMap<(&'static str, &'static str), Group>,
}

impl Index {
    pub fn build(
        engine: &mut Engine<'_>,
        proof: &ProofIndex,
        directory: &mut Directory,
    ) -> Result<Self, String> {
        let mut index = Self::default();
        for (i, (tree, row)) in proof.trees.iter().zip(&mut directory.trees).enumerate() {
            if row.site != tree.site {
                return Err("observation directory changed during proof".into());
            }
            row.first_location = first_location(engine, tree)
                .map_err(|e| format!("first visit at {:?}: {e}", row.site))?;
            let group = index
                .groups
                .entry((row.resource, row.site.kind))
                .or_default();
            group.all.push(i);
            match &row.first_location {
                Some(key) => group.fixed.entry(key.clone()).or_default().push(i),
                None => group.unrestricted.push(i),
            }
        }
        if proof.trees.len() != directory.trees.len() {
            return Err("observation directory changed size during proof".into());
        }
        Ok(index)
    }

    fn group(&self, row: &TreeResult) -> Option<&Group> {
        self.groups.get(&(row.resource, row.site.kind))
    }

    // An unproved or domain-absent first visit can match ANY coordinate.
    // The two lists never intersect. No tree is paired by index or PC.
    pub fn candidates(&self, row: &TreeResult) -> impl Iterator<Item = usize> + '_ {
        let (fixed, rest): (&[usize], &[usize]) = match (self.group(row), &row.first_location) {
            (Some(g), Some(k)) => (
                g.fixed.get(k).map(Vec::as_slice).unwrap_or_default(),
                &g.unrestricted,
            ),
            (Some(g), None) => (&g.all, &[]),
            (None, _) => (&[], &[]),
        };
        fixed.iter().chain(rest).copied()
    }

    pub fn count(&self, row: &TreeResult) -> usize {
        self.group(row).map_or(0, |g| g.all.len())
    }

    pub fn excluded<'a>(&'a self, row: &'a TreeResult) -> impl Iterator<Item = usize> + 'a {
        self.group(row)
            .into_iter()
            .flat_map(|g| &g.fixed)
            .filter(|(k, _)| row.first_location.as_ref().is_some_and(|own| own != *k))
            .flat_map(|(_, indices)| indices.iter().copied())
    }
}
