//! Opt-in guest execution for the exact bytes used by the native tests.
use sailspan::whole_model::{
    Binding,
    inference::Inference,
    tree_verification::{InputContract, all_leaf_paths},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf, process::Command};

pub fn run(
    name: &str,
    mode: &str,
    bytes: &[u8],
    binding: &Binding,
    index: &Inference,
    domain: &InputContract,
) {
    let out = PathBuf::from(
        std::env::var_os("SAILSPAN_QEMU_OUT")
            .expect("set SAILSPAN_QEMU_OUT to a fresh prepared guest directory"),
    );
    let pair = format!("{name}-{mode}");
    let dir = out.join("artifacts").join(name).join("images");
    fs::create_dir_all(&dir).unwrap();
    let layout =
        serde_json::to_vec(&json!({"maps":binding.map.iter().collect::<Vec<_>>()})).unwrap();
    let sha = |b: &[u8]| format!("{:x}", Sha256::digest(b));
    let counts = index
        .trees
        .iter()
        .map(|(k, t)| json!([k, t.leaves.len(), t.references().count()]))
        .collect::<Vec<_>>();
    let (inventory, paths) = all_leaf_paths(index, domain, 42).unwrap();
    let doc = json!({"fixture_counts":counts,"mode":mode,"inventory":inventory,"paths":paths,"seed":42,
        "image":sha(bytes),"layout":sha(&layout),"binding":binding,"map":domain.map,
        "packet_base":binding.packet_base,"ctx_base":binding.ctx_base,"stack_top":binding.stack_top});
    let path = out.join(format!("{pair}.json"));
    assert!(!path.exists());
    fs::write(dir.join(format!("{mode}.bin")), bytes).unwrap();
    fs::write(dir.join(format!("{mode}.json")), layout).unwrap();
    fs::write(path, serde_json::to_vec(&doc).unwrap()).unwrap();
    let mut driver = match std::env::var_os("SAILSPAN_QEMU_DRIVER") {
        Some(binary) => Command::new(binary),
        None => {
            let mut cmd = Command::new("sh");
            cmd.arg("tools/qemu/qemu.sh");
            cmd
        }
    };
    assert!(
        driver
            .args(["leaves", "--fixture"])
            .arg(&out)
            .arg(pair)
            .status()
            .unwrap()
            .success()
    );
}
