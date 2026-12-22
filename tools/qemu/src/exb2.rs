// EXB2 v2 known-answer vectors for the pinned 39-image experiment.
pub const LENGTH: usize = 8258;
pub const STEP_LIMIT: usize = 8192;

pub fn layout(pair: &str) -> Result<(serde_json::Value, u64, u64), String> {
    use serde_json::json;
    match pair.split_once('-').map(|(_, mode)| mode) {
        Some("ebpf") => Ok((
            json!({"entry":"0","isa":"ebpf","packet_base":131072}),
            8192,
            16384,
        )),
        Some("jit" | "llvm-aot") => Ok((
            json!({"entry":"0","isa":"rv32","code_base":0,
            "packet_base":131072,"ctx_base":196608,"stack_top":262144}),
            196608,
            262144,
        )),
        _ => Err(format!("invalid EXB2 pair {pair}")),
    }
}

fn words(xs: &[u32]) -> Vec<u8> {
    xs.iter().flat_map(|v| v.to_le_bytes()).collect()
}

pub fn vector(program: &str) -> Result<(Vec<u8>, Vec<u8>), String> {
    let (task, n, rounds, input, scratch, lo, hi): (u32, u32, u32, Vec<u8>, Vec<u8>, u32, u32) =
        match program {
            "noop" => (0, 0, 1, vec![], vec![], 0, 0),
            "prime" => (1, 7, 1, vec![], vec![], 4, 7),
            "log2" => (2, 2, 1, words(&[9, 65]), vec![], 9, (3 << 5) ^ 7),
            "copy" => (
                3,
                4,
                3,
                vec![0x44, 0x20, 0x82, 0x3c],
                vec![0x44, 0x20, 0x82, 0x3c],
                4,
                0,
            ),
            "fletcher32" => (4, 3, 1, vec![1, 2, 3], vec![], (1029 << 16) | 516, 0),
            "bsort" => (5, 3, 1, words(&[9, 2, 5]), words(&[2, 5, 9]), 2, 9),
            "strcmp" => (6, 2, 1, b"ab\0ac\0".to_vec(), vec![], u32::MAX, 2),
            "matmul" => (
                7,
                2,
                1,
                words(&[1, 2, 3, 4, 5, 6, 7, 8]),
                words(&[19, 22, 43, 50]),
                19,
                50,
            ),
            _ => return Err(format!("unknown EXB2 task {program}")),
        };
    let seed = 1;
    let mut request = vec![0xcc; LENGTH];
    request[..64].copy_from_slice(&words(&[
        0x32425845,
        (64 << 16) | 2,
        task,
        n,
        rounds,
        0,
        seed,
        input.len() as u32,
        scratch.len() as u32,
        u32::MAX,
        0,
        0,
        0,
        0,
        0,
        0,
    ]));
    let start = 64 + input.len();
    request[64..start].copy_from_slice(&input);
    request[start..start + scratch.len()].fill(0xa5);
    let mut expected = request.clone();
    let digest = (0..rounds).fold(seed ^ 0x811c9dc5, |d, r| {
        (d.rotate_left(5) ^ lo).wrapping_add(hi ^ r ^ 0x9e3779b9)
    });
    expected[36..56].copy_from_slice(&words(&[0, rounds, lo, hi, digest]));
    expected[start..start + scratch.len()].copy_from_slice(&scratch);
    Ok((request, expected))
}
