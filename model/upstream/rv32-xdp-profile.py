"""Build the chip-independent address space for the XDP abstract machine."""

import json
from pathlib import Path
import sys

profile = json.loads(Path(sys.argv[1]).read_text())
memory = profile["memory"]
region, = (region for region in memory["regions"]
           if region["attributes"]["mem_type"] == "MainMemory")
region["base"]["value"] = "0x0"
region["size"]["value"] = "0x100000000"
region["attributes"].update(
    atomic_support="AMONone",
    reservability="RsrvNone",
    supports_cbo_zero=False,
    supports_pte_read=False,
)
memory["regions"] = [region]
profile["platform"]["clint"]["supported"] = False
profile["platform"]["simple_interrupt_generator"]["supported"] = False
# The abstract machine has no device time source. Zicntr is optional in RV32IMC.
profile["extensions"]["Zicntr"]["supported"] = False
print(json.dumps(profile, indent=2))
