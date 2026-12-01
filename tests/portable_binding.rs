use sailspan::whole_model::{
    Binding, Isa, Limits, MapBinding, MapContract, MapKind, execute_with_layout,
};

const MODEL: &str = include_str!("../model/xdp.ir");
const IMAGE: &[u8] = include_bytes!("fixtures/xdp/v0.1.3/just_tx/images/llvm-aot.bin");
const LAYOUT: &str = include_str!("fixtures/xdp/v0.1.3/just_tx/images/llvm-aot.json");

fn released_aot_binding() -> (Binding, Limits) {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x10000;
    binding.lookup_target = Some(0x8000);
    binding.map = Some(MapBinding {
        symbol: Some("rxcnt".into()),
        handle: 0x10198,
        values_base: 0x6000,
    });
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 0,
        map: Some(MapContract {
            id: 1,
            kind: MapKind::Array,
            entries: 256,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    (binding, limits)
}

#[test]
fn portable_helper_binding_requires_word_alignment() {
    let (mut binding, limits) = released_aot_binding();
    assert!(execute_with_layout(MODEL, IMAGE, &binding, &limits, None, Some(LAYOUT)).is_ok());
    // The published deployment format requires 4-byte-aligned helper addresses.
    binding.lookup_target = Some(0x8002);
    let err = execute_with_layout(MODEL, IMAGE, &binding, &limits, None, Some(LAYOUT)).unwrap_err();
    assert!(err.contains("aligned"), "{err}");
}

#[test]
fn portable_binding_rejects_changed_helper_immediates() {
    let (binding, limits) = released_aot_binding();
    let mut modified = IMAGE.to_vec();
    // The published layout places the AUIPC/JALR pair at byte 278.
    modified[280] ^= 0x01;
    let err = execute_with_layout(MODEL, &modified, &binding, &limits, None, Some(LAYOUT))
        .expect_err("a portable helper site must contain its canonical immediate");
    assert!(
        err.contains("noncanonical CallPcrel fixup at file offset 0x116"),
        "{err}"
    );
}
