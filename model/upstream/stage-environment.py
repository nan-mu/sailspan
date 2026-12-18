"""Expand the shared source in place to keep downstream JIB file numbers stable."""

import sys
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root / sys.argv[1]).read_bytes()
include = b'$include "xdp-hash.sail"\n'
if source.count(include) != 1:
    raise ValueError("expected exactly one XDP hash implementation")
Path(sys.argv[2]).write_bytes(source.replace(include, (root / "xdp-hash.sail").read_bytes()))
