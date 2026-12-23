//! Project every terminal onto the visits of one role. This necessary
//! condition remains informative when a whole-directory cover is impossible.
//! In particular a missing write peer does not erase unrelated read candidates.
use super::*;

struct Word {
    ids: Vec<usize>,
    guard: E,
}
type Words = BTreeMap<Site, Vec<Word>>;

fn project(side: &Side, room: &mut usize) -> Result<Words, String> {
    let mut out: Words = side.events.iter().map(|e| (e.0, vec![])).collect();
    for path in &side.paths {
        *room = room
            .checked_sub(path.len() + out.len())
            .ok_or("visit projection budget exceeded")?;
        let mut words = BTreeMap::<Site, Vec<usize>>::new();
        for &i in path {
            words.entry(side.events[i].0).or_default().push(i);
        }
        for (site, values) in &mut out {
            values.push(Word {
                ids: words.remove(site).unwrap_or_default(),
                guard: side.guard(path),
            });
        }
    }
    Ok(out)
}

fn agrees(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    xs: &[Word],
    ys: &[Word],
    room: &mut usize,
) -> Result<bool, String> {
    let mut rows = vec![vec![]; xs.len()];
    let mut columns = vec![vec![]; ys.len()];
    for (x, row) in xs.iter().zip(&mut rows) {
        for (y, col) in ys.iter().zip(&mut columns) {
            *room = room
                .checked_sub(1 + x.ids.len().min(y.ids.len()))
                .ok_or("visit comparison budget exceeded")?;
            if x.ids.len() != y.ids.len() {
                continue;
            }
            let mut tests = vec![x.guard.clone(), y.guard.clone()];
            for (&i, &j) in x.ids.iter().zip(&y.ids) {
                tests.push(sides[0].events[i].1.same_payload(
                    engine,
                    &sides[1].events[j].1,
                    false,
                )?);
            }
            let pair = engine.bind(combine(tests, true));
            row.push(pair.clone());
            col.push(pair);
        }
    }
    let gaps = xs
        .iter()
        .zip(rows)
        .chain(ys.iter().zip(columns))
        .map(|(word, terms)| and(word.guard.clone(), not(combine(terms, false))))
        .collect();
    Ok(!engine.sat(&combine(gaps, false))?)
}

type Screening = ([Vec<Role>; 2], [Vec<Role>; 2], Vec<usize>);

pub(super) fn screen(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    edges: &[Edge],
) -> Result<Screening, String> {
    let mut room = 1_000_000usize;
    let words = [
        project(&sides[0], &mut room)?,
        project(&sides[1], &mut room)?,
    ];
    let mut dead = [vec![], vec![]];
    for (map, out) in words.iter().zip(&mut dead) {
        for (site, alternatives) in map {
            let active = alternatives
                .iter()
                .filter(|w| !w.ids.is_empty())
                .map(|w| w.guard.clone())
                .collect();
            if !engine.sat(&combine(active, false))? {
                out.push(Role::from(*site));
            }
        }
    }
    let mut candidates = vec![];
    for (i, [a, b]) in edges.iter().enumerate() {
        if agrees(engine, sides, &words[0][a], &words[1][b], &mut room)? {
            candidates.push(i);
        }
    }
    Ok((
        words
            .each_ref()
            .map(|w| w.keys().copied().map(Role::from).collect()),
        dead,
        candidates,
    ))
}
