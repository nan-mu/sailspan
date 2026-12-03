"""Correct isla-sail's integer representation for the generated PMA constants."""

import re
import sys
from pathlib import Path

PMA = re.compile(rb"^struct zPMA \{[^}]+\}", re.MULTILINE)
REGISTER = re.compile(
    rb"^(register zpma_regions : %list\(%struct zPMA_Region\) \{\n)"
    rb"(.*?)(^\})",
    re.MULTILINE | re.DOTALL,
)
FIELDS = (
    b"zmisaligned_atomicity_granule_sizze_exp",
    b"zvector_misaligned_atomicity_granule_sizze_exp",
)


def normalize(ir):
    struct = PMA.search(ir)
    if struct is None or any(field + b": %i64" not in struct[0] for field in FIELDS):
        raise ValueError("expected fixed-width integer PMA fields")
    region = REGISTER.search(ir)
    if region is None:
        raise ValueError("expected generated PMA region constants")
    body = region[2]

    fields = rb"\b(?:" + b"|".join(FIELDS) + rb") = (zz4[0-9]+)"
    names = re.findall(fields, body)
    if len(names) < 2 or len(names) % 2 or len(set(names)) != len(names):
        raise ValueError("expected distinct constants for each region's MAG fields")
    for name in names:
        if len(re.findall(rb"\b" + name + rb"\b", body)) != 3:
            raise ValueError(f"unexpected use of PMA constant {name!r}")
        literal = (
            rb"^  " + name + rb" : %i (`[^\n]+);\n"
            rb"  " + name + rb" = zz5i64zDzKz5i\(([0-9]+)\) (`[^\n]+);$"
        )

        def correct(match):
            declaration, value, assignment = match.groups()
            if int(value) > 12:
                raise ValueError(f"MAG exponent out of range: {value!r}")
            return b"  " + name + b" : %i64 " + declaration + b";\n  " + name + b" = " + value + b" " + assignment + b";"

        body, replacements = re.subn(literal, correct, body, flags=re.MULTILINE)
        if replacements != 1:
            raise ValueError(f"missing widened MAG initializer for {name!r}")
    return ir[: region.start(2)] + body + ir[region.end(2) :]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_bytes(normalize(path.read_bytes()))
