//! Representation of supplied memory relations using byte-sized virtual registers.
//!
//! Input terms must be well typed in the same Isla solver (or a compatible
//! successor checkpoint). Solver assertions used for localization must remain
//! true in successors. Pass local conditions in the access or binding.
use std::collections::BTreeMap;

use anyhow::{Result, ensure};
use isla_lib::{
    bitvector::{BV, b129::B129},
    smt::{
        Model, ModelVal, SmtResult, Solver, Sym,
        smtlib::{Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
};

pub type Term = Exp<Sym>;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ObjectId(pub u64);

#[derive(Clone, Debug)]
pub enum ObjectKind {
    Stack,
    MapValue { map: u64, key: Term },
    Context,
    Packet,
}

#[derive(Clone, Debug)]
pub struct ByteMetadata {
    /// Boolean term from the input model.
    pub initialized: Term,
    /// Bitvector of the configured tag width, such as pointer provenance or type.
    pub tag: Term,
}

#[derive(Clone, Debug)]
pub struct Cell {
    /// Eight-bit value.
    pub byte: Term,
    pub metadata: ByteMetadata,
}

impl Cell {
    fn pack(&self) -> Term {
        concat(
            self.metadata.tag.clone(),
            concat(
                ite(
                    self.metadata.initialized.clone(),
                    bits64(1, 1),
                    bits64(0, 1),
                ),
                self.byte.clone(),
            ),
        )
    }

    fn unpack(packed: Term, tag_bits: u32) -> Self {
        Self {
            byte: extract(7, 0, packed.clone()),
            metadata: ByteMetadata {
                initialized: eq(extract(8, 8, packed.clone()), bits64(1, 1)),
                tag: extract(tag_bits + 8, 9, packed),
            },
        }
    }
}

#[derive(Debug)]
pub struct ObjectSpec {
    pub id: ObjectId,
    pub kind: ObjectKind,
    pub live: Term,
    /// Input array indexed by 64-bit object-relative bytes. A packed cell has
    /// the tag in the high bits, then one initialization bit, then the byte.
    pub image: Term,
    pub cells: Vec<(u64, Cell)>,
}

#[derive(Clone, Debug)]
pub struct Binding {
    pub object: ObjectId,
    /// Input pointer bits retained for provenance and diagnostics.
    pub address: Term,
    /// A 64-bit object-relative byte offset, supplied by the environment.
    pub offset: Term,
    pub when: Term,
}

#[derive(Clone, Copy, Debug)]
pub struct Site {
    pub block: u64,
    pub instruction: u64,
}

#[derive(Clone, Copy, Debug)]
pub enum Endian {
    Little,
    Big,
}

#[derive(Clone, Debug)]
pub enum Check {
    Condition { passes: Term, fault: String },
    Live { fault: String },
    Initialized { fault: String },
}

#[derive(Clone, Debug)]
pub struct Access {
    pub site: Site,
    pub binding: Binding,
    /// Complete current path and operation condition for this binding.
    pub guard: Term,
    pub bytes: u32,
    pub endian: Endian,
    /// Input-model checks in fault priority order.
    pub checks: Vec<Check>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Register {
    pub offset: u64,
    /// Version of the packed cell at this byte. The owning object is in the access binding.
    pub cell: Sym,
}

#[derive(Debug)]
pub enum Path {
    Registers(Vec<Register>),
    Symbolic { image: Sym },
    Inactive,
}

#[derive(Debug)]
pub struct Fault {
    pub when: Term,
    pub label: String,
}

#[derive(Debug)]
pub struct Outcome {
    pub access: Access,
    /// The operation is reached and passes its checks. Stores also have a
    /// separate commit condition.
    pub success: Term,
    pub faults: Vec<Fault>,
    pub path: Path,
}

#[derive(Debug)]
pub struct Load {
    pub outcome: Outcome,
    /// The value and metadata are defined by the operation on its success condition.
    pub value: Term,
    pub metadata: Vec<ByteMetadata>,
}

#[derive(Debug)]
pub struct Store {
    pub outcome: Outcome,
    pub committed: Term,
}

#[derive(Clone, Debug)]
struct Object {
    kind: ObjectKind,
    live: Term,
    image: Sym,
    registers: BTreeMap<u64, Sym>,
}

/// Each object has one current image. Registers override the corresponding
/// array cells until a symbolic write folds them into a new backing array.
#[derive(Clone, Debug)]
pub struct Memory {
    tag_bits: u32,
    objects: BTreeMap<ObjectId, Object>,
}

impl Memory {
    pub fn new(tag_bits: u32) -> Result<Self> {
        ensure!(
            tag_bits > 0 && tag_bits <= u32::MAX - 9,
            "invalid metadata width"
        );
        Ok(Self {
            tag_bits,
            objects: BTreeMap::new(),
        })
    }

    pub fn image_type(&self) -> Ty {
        Ty::Array(
            Box::new(Ty::BitVec(64)),
            Box::new(Ty::BitVec(self.tag_bits + 9)),
        )
    }

    pub fn create(&mut self, solver: &mut Solver<B129>, spec: ObjectSpec) -> Result<()> {
        ensure!(
            !self.objects.contains_key(&spec.id),
            "object identity already used: {:?}",
            spec.id
        );
        let mut image = solver.define_const(spec.image, SourceLoc::unknown());
        for (offset, cell) in spec.cells {
            require_width(solver, &cell.byte, 8, "initial byte")?;
            require_width(solver, &cell.metadata.tag, self.tag_bits, "initial tag")?;
            image = solver.define_const(
                store(image, bits64(offset, 64), cell.pack()),
                SourceLoc::unknown(),
            );
        }
        self.objects.insert(
            spec.id,
            Object {
                kind: spec.kind,
                live: spec.live,
                image,
                registers: BTreeMap::new(),
            },
        );
        Ok(())
    }

    /// Invalidate this instance under the supplied environment condition.
    /// Bindings may still name it so liveness checks can report the original fault.
    pub fn retire(&mut self, id: ObjectId, when: Term) -> Result<()> {
        let object = self
            .objects
            .get_mut(&id)
            .ok_or_else(|| anyhow::anyhow!("cannot retire missing object {id:?}"))?;
        object.live = and(object.live.clone(), not(when));
        Ok(())
    }

    pub fn kind(&self, object: ObjectId) -> Option<&ObjectKind> {
        self.objects.get(&object).map(|object| &object.kind)
    }

    /// Refine an input lookup's candidate binding with equality to the entry's
    /// captured key. The caller supplies the candidate and its existence and
    /// lookup conditions. The returned binding owns the lookup-time key term.
    pub fn bind_map_value(
        &self,
        mut binding: Binding,
        map: u64,
        lookup_key: Term,
    ) -> Result<Binding> {
        let Some(ObjectKind::MapValue {
            map: container,
            key,
        }) = self.kind(binding.object)
        else {
            anyhow::bail!("missing map value binding for {:?}", binding.object);
        };
        ensure!(
            *container == map,
            "map value belongs to a different container"
        );
        binding.when = and(binding.when, eq(lookup_key, key.clone()));
        Ok(binding)
    }

    pub fn load(&mut self, solver: &mut Solver<B129>, access: Access) -> Result<Load> {
        bit_width(access.bytes)?;
        require_width(solver, &access.binding.offset, 64, "access offset")?;
        let object = self
            .objects
            .get_mut(&access.binding.object)
            .ok_or_else(|| {
                anyhow::anyhow!("missing storage binding for {:?}", access.binding.object)
            })?;
        let (success, faults) = object.conditions(solver, &access);
        let location = locate(solver, &access.binding.offset, &success);
        let (cells, path): (Vec<_>, _) = if let Location::Fixed(offset) = location {
            let registers = (0..access.bytes)
                .map(|lane| object.materialize(solver, offset.wrapping_add(u64::from(lane))))
                .collect::<Vec<_>>();
            let cells = registers
                .iter()
                .map(|register| Term::Var(register.cell))
                .collect();
            (cells, Path::Registers(registers))
        } else {
            let image = object.current_image(solver);
            let cells = (0..access.bytes)
                .map(|lane| select(image, byte_offset(&access.binding.offset, lane)))
                .collect();
            let path = match location {
                Location::Inactive => Path::Inactive,
                _ => Path::Symbolic { image },
            };
            (cells, path)
        };
        let (values, metadata): (Vec<_>, Vec<_>) = cells
            .into_iter()
            .map(|packed| Cell::unpack(packed, self.tag_bits))
            .map(|cell| (cell.byte, cell.metadata))
            .unzip();
        let value = assemble(access.endian, values).expect("nonzero access width");
        let outcome = Outcome {
            access,
            success,
            faults,
            path,
        };
        Ok(Load {
            outcome,
            value,
            metadata,
        })
    }

    /// The low `bytes * 8` bits of `value` are stored. Metadata is in ascending
    /// address order and describes the model's post-write initialization and tags.
    pub fn store(
        &mut self,
        solver: &mut Solver<B129>,
        access: Access,
        value: Term,
        metadata: &[ByteMetadata],
        commit: Term,
    ) -> Result<Store> {
        let width = bit_width(access.bytes)?;
        ensure!(
            metadata.len() == access.bytes as usize,
            "store metadata must cover every byte"
        );
        require_width(solver, &access.binding.offset, 64, "access offset")?;
        for lane in metadata {
            require_width(solver, &lane.tag, self.tag_bits, "store tag")?;
        }
        let object = self
            .objects
            .get_mut(&access.binding.object)
            .ok_or_else(|| {
                anyhow::anyhow!("missing storage binding for {:?}", access.binding.object)
            })?;
        let value = solver.define_const(value, SourceLoc::unknown());
        ensure!(
            solver.length(value).is_some_and(|bits| bits >= width),
            "store needs at least {width} bits"
        );
        let (success, faults) = object.conditions(solver, &access);
        let committed = and(success.clone(), commit);
        let cells = metadata.iter().enumerate().map(|(lane, metadata)| {
            let low = match access.endian {
                Endian::Little => lane as u32,
                Endian::Big => access.bytes - 1 - lane as u32,
            } * 8;
            Cell {
                byte: extract(low + 7, low, Term::Var(value)),
                metadata: metadata.clone(),
            }
            .pack()
        });
        let path = match locate(solver, &access.binding.offset, &committed) {
            Location::Fixed(offset) => {
                let registers = cells
                    .enumerate()
                    .map(|(lane, cell)| {
                        let offset = offset.wrapping_add(lane as u64);
                        let before = object.cell_at(offset);
                        let cell = solver.define_const(
                            ite(committed.clone(), cell, before),
                            SourceLoc::unknown(),
                        );
                        object.registers.insert(offset, cell);
                        Register { offset, cell }
                    })
                    .collect();
                Path::Registers(registers)
            }
            Location::Symbolic => {
                let before = object.current_image(solver);
                let mut after = before;
                for (lane, cell) in cells.enumerate() {
                    let offset = byte_offset(&access.binding.offset, lane as u32);
                    after = solver.define_const(store(after, offset, cell), SourceLoc::unknown());
                }
                object.image = solver.define_const(
                    ite(committed.clone(), Term::Var(after), Term::Var(before)),
                    SourceLoc::unknown(),
                );
                object.registers.clear();
                Path::Symbolic {
                    image: object.image,
                }
            }
            Location::Inactive => Path::Inactive,
        };
        let outcome = Outcome {
            access,
            success,
            faults,
            path,
        };
        Ok(Store { outcome, committed })
    }
}

impl Object {
    fn cell_at(&self, offset: u64) -> Term {
        self.registers
            .get(&offset)
            .copied()
            .map(Term::Var)
            .unwrap_or_else(|| select(self.image, bits64(offset, 64)))
    }

    fn materialize(&mut self, solver: &mut Solver<B129>, offset: u64) -> Register {
        let cell = *self.registers.entry(offset).or_insert_with(|| {
            solver.define_const(select(self.image, bits64(offset, 64)), SourceLoc::unknown())
        });
        Register { offset, cell }
    }

    fn current_image(&self, solver: &mut Solver<B129>) -> Sym {
        self.registers
            .iter()
            .fold(self.image, |image, (&offset, &cell)| {
                solver.define_const(
                    store(image, bits64(offset, 64), Term::Var(cell)),
                    SourceLoc::unknown(),
                )
            })
    }

    fn conditions(&self, solver: &mut Solver<B129>, access: &Access) -> (Term, Vec<Fault>) {
        let success = and(access.guard.clone(), access.binding.when.clone());
        let mut prefix = success;
        let mut faults = Vec::new();
        for check in &access.checks {
            let (passes, label) = match check {
                Check::Condition { passes, fault } => (passes.clone(), fault),
                Check::Live { fault } => (self.live.clone(), fault),
                Check::Initialized { fault } => (self.initialized(solver, access), fault),
            };
            faults.push(Fault {
                when: and(prefix.clone(), not(passes.clone())),
                label: label.clone(),
            });
            prefix = and(prefix, passes);
        }
        (prefix, faults)
    }

    fn initialized(&self, solver: &mut Solver<B129>, access: &Access) -> Term {
        let offset = &access.binding.offset;
        let position = fixed_offset(offset);
        let image = position.is_none().then(|| self.current_image(solver));
        (0..access.bytes)
            .map(|lane| {
                let packed = match image {
                    Some(image) => select(image, byte_offset(offset, lane)),
                    None => self.cell_at(position.unwrap().wrapping_add(u64::from(lane))),
                };
                eq(extract(8, 8, packed), bits64(1, 1))
            })
            .fold(Term::Bool(true), and)
    }
}

fn bit_width(bytes: u32) -> Result<u32> {
    bytes
        .checked_mul(8)
        .filter(|&n| n > 0)
        .ok_or_else(|| anyhow::anyhow!("invalid access width"))
}

fn require_width(solver: &mut Solver<B129>, value: &Term, width: u32, field: &str) -> Result<()> {
    let actual = match value {
        Term::Bits64(bits) => Some(bits.len()),
        Term::Bits(bits) => bits.len().try_into().ok(),
        Term::Var(symbol) => solver.length(*symbol),
        _ => {
            let symbol = solver.define_const(value.clone(), SourceLoc::unknown());
            solver.length(symbol)
        }
    };
    ensure!(
        actual == Some(width),
        "{field} must be a {width}-bit bitvector"
    );
    Ok(())
}

fn fixed_offset(offset: &Term) -> Option<u64> {
    match offset {
        Exp::Bits64(bits) => Some(bits.lower_u64()),
        Exp::Bits(bits) if !bits.iter().skip(64).any(|&bit| bit) => Some(
            bits.iter()
                .take(64)
                .enumerate()
                .fold(0, |value, (n, bit)| value | (u64::from(*bit) << n)),
        ),
        _ => None,
    }
}

pub(crate) enum Location {
    Fixed(u64),
    Symbolic,
    Inactive,
}

pub(crate) fn locate(solver: &mut Solver<B129>, offset: &Term, when: &Term) -> Location {
    if *when == Term::Bool(false) {
        return Location::Inactive;
    }
    if let Some(offset) = fixed_offset(offset) {
        return Location::Fixed(offset);
    }
    let loc = SourceLoc::unknown();
    match solver.check_sat_with(when, loc) {
        SmtResult::Unsat => return Location::Inactive,
        SmtResult::Unknown => return Location::Symbolic,
        SmtResult::Sat => {}
    }
    let candidate = {
        let mut model = Model::new(solver);
        model.set_complete_model(true);
        match model.get_exp(offset) {
            Ok(ModelVal::Exp(value)) => value,
            _ => return Location::Symbolic,
        }
    };
    if let Some(value) = fixed_offset(&candidate)
        && solver.check_sat_with(&and(when.clone(), not(eq(offset.clone(), candidate))), loc)
            == SmtResult::Unsat
    {
        return Location::Fixed(value);
    }
    Location::Symbolic
}

fn byte_offset(base: &Term, lane: u32) -> Term {
    if lane == 0 {
        base.clone()
    } else {
        Term::Bvadd(
            Box::new(base.clone()),
            Box::new(bits64(u64::from(lane), 64)),
        )
    }
}

fn assemble(endian: Endian, values: Vec<Term>) -> Option<Term> {
    values.into_iter().reduce(|prior, next| match endian {
        Endian::Little => concat(next, prior),
        Endian::Big => concat(prior, next),
    })
}

fn and(lhs: Term, rhs: Term) -> Term {
    match (lhs, rhs) {
        (Term::Bool(false), _) | (_, Term::Bool(false)) => Term::Bool(false),
        (Term::Bool(true), rhs) => rhs,
        (lhs, Term::Bool(true)) => lhs,
        (lhs, rhs) => Term::And(Box::new(lhs), Box::new(rhs)),
    }
}

fn not(test: Term) -> Term {
    match test {
        Term::Bool(value) => Term::Bool(!value),
        _ => Term::Not(Box::new(test)),
    }
}

fn ite(test: Term, yes: Term, no: Term) -> Term {
    match test {
        Term::Bool(true) => yes,
        Term::Bool(false) => no,
        _ => Term::Ite(Box::new(test), Box::new(yes), Box::new(no)),
    }
}

fn eq(lhs: Term, rhs: Term) -> Term {
    Term::Eq(Box::new(lhs), Box::new(rhs))
}

fn extract(high: u32, low: u32, value: Term) -> Term {
    Term::Extract(high, low, Box::new(value))
}

fn concat(high: Term, low: Term) -> Term {
    Term::Concat(Box::new(high), Box::new(low))
}

fn select(image: Sym, offset: Term) -> Term {
    Term::Select(Box::new(Term::Var(image)), Box::new(offset))
}

fn store(image: Sym, offset: Term, cell: Term) -> Term {
    Term::Store(Box::new(Term::Var(image)), Box::new(offset), Box::new(cell))
}
