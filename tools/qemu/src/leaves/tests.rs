use super::*;

#[test]
fn truncation() {
    for lengths in [&[1, 0][..], &[1, 1, 0], &[0, 1]] {
        assert!(aligned(lengths).is_err())
    }
}

struct Fixture {
    doc: Json,
    counts: Counts,
    refs: Inventory,
    path: Json,
    report: Json,
}
impl Fixture {
    fn new() -> Self {
        let site = json!({"pc":0,"ordinal":0,"kind":"finish"});
        let nodes=(0..2).map(|i|json!({"site":site,"arrival":7,"leaf":0,"case":i,"canonical":[i,0],"prefix":[[i,0]],"edges":[],"factors":[[[0,0,i]]]})).collect::<Vec<_>>();
        let doc = json!({"image":"fixture","mode":"ebpf","inventory":nodes});
        let counts = Counts::from([((0, 0, "finish".into()), (1, 2))]);
        let refs = inventory(&doc, &counts).unwrap();
        let path = json!({"segments":[[[0,0,0]]],"site":site,"history":7,"instance":0,"leaf":0,"case":0,"refs":[[0,0]],"events":[{"site":site,"fields":{"action":3}}]});
        let report = json!({"checks":{"events":true},"actual":[{"step":0,"site":site,"fields":{"action":3}}]});
        Self {
            doc,
            counts,
            refs,
            path,
            report,
        }
    }
    fn verify(&self) -> Result<Vec<Json>> {
        verify_path(
            &self.doc,
            &self.refs,
            &self.path,
            &json!({"trace":[{"pc":0}]}),
            &self.report,
            &[],
        )
    }
}
#[test]
fn wrong_case() {
    let mut f = Fixture::new();
    f.verify().unwrap();
    f.path["case"] = json!(1);
    assert!(f.verify().is_err())
}
#[test]
fn wrong_prefix() {
    let mut f = Fixture::new();
    f.refs.get_mut(&[0, 0]).unwrap()["prefix"] = json!([[1, 0]]);
    assert!(f.verify().is_err())
}
#[test]
fn wrong_value() {
    let mut f = Fixture::new();
    f.report["actual"][0]["fields"]["action"] = json!(1);
    assert!(f.verify().is_err())
}
#[test]
fn missing_leaf() {
    let mut f = Fixture::new();
    f.doc["inventory"] = json!([]);
    assert!(inventory(&f.doc, &f.counts).is_err())
}
#[test]
fn wrong_arrival() {
    let mut f = Fixture::new();
    f.doc["inventory"][1]["arrival"] = json!(8);
    assert!(inventory(&f.doc, &f.counts).is_err())
}
#[test]
fn missing_or_duplicate_finish() {
    let mut f = Fixture::new();
    f.doc["paths"] = json!([f.path]);
    assert!(validate_sampling(&f.doc, &f.refs).is_err());
    f.doc["paths"] = json!([f.path, f.path]);
    assert!(validate_sampling(&f.doc, &f.refs).is_err());
    f.doc["paths"][1]["refs"] = json!([[1, 0]]);
    validate_sampling(&f.doc, &f.refs).unwrap()
}
#[test]
fn signed_and_compressed_branches() {
    let mut regs = json!([0, 0xffff_ffffu64, 1, 0, 0, 0, 0, 0, 1]);
    assert_eq!(
        direction(&[0xc6, 1, 0, 0, 0, 0, 0, 0], &regs).unwrap(),
        Some(true)
    );
    assert_eq!(
        direction(&[0xc5, 1, 0, 0, 0, 0, 0, 0], &regs).unwrap(),
        Some(false)
    );
    assert_eq!(direction(&[1, 0xe0], &regs).unwrap(), Some(true));
    regs[8] = json!(0);
    assert_eq!(direction(&[1, 0xc0], &regs).unwrap(), Some(true));
    assert_eq!(
        direction(&[0x63, 0xc0, 0x20, 0], &regs).unwrap(),
        Some(true)
    );
}
