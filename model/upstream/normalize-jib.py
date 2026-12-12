"""Alpha-rename isla-sail's generated formal parameters within each function."""

import re
import sys
from pathlib import Path

FUNCTION = re.compile(
    rb"^(fn [^()\n]+\()([^()\n]*)(\) \{\n)(.*?)(^\})",
    re.MULTILINE | re.DOTALL,
)
TOKEN = re.compile(rb'"(?:[^"\\]|\\.)*"|[a-zA-Z_][a-zA-Z_0-9]*')
GENERATED = re.compile(rb'z3zE[0-9]+')
PREFIX = b"zupstream_jib_param_"


def normalize(ir):
    if PREFIX in ir:
        raise ValueError("unexpected parameter normalization name in compiler output")

    def function(match):
        head, args, delimiter, body, end = match.groups()
        names = {
            name: PREFIX + str(index).encode("ascii")
            for index, name in enumerate(args.split(b", "))
            if GENERATED.fullmatch(name)
        }
        if not names:
            return match[0]

        def rename(token):
            return names.get(token[0], token[0])

        return head + TOKEN.sub(rename, args) + delimiter + TOKEN.sub(rename, body) + end

    return FUNCTION.sub(function, ir).rstrip(b"\n") + b"\n"


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_bytes(normalize(path.read_bytes()))
