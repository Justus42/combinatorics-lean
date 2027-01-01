#!/usr/bin/env python3
"""Check the Lean source rules that Palomar applies to the whole repository.

* every regular `.lean` file (outside `.git` and `.lake`) starts, after comments and blank lines,
  with the `module` header (`lakefile.lean` is exempt);
* at most 10,000 physical lines per `.lean` file;
* no `.lean` symbolic links;
* every statement module named in a `comparator*.json` (in a project folder or in its subfolders
  `palomar-*/`) has at most 1,000 lines and 100 KiB
  (a warning above 300 lines or 32 KiB).

Usage: check-lean-sources.py [repository root]. Exit code 0 only if every rule holds.
Written for this repository; it mirrors the rules stated in PalomarRegistry/PalomarPolicy,
CONTRIBUTING.md, sections 2.1 and 2.2, and is not Palomar's own checker.
"""
import json
import os
import re
import sys
from pathlib import Path

MAX_LINES = 10_000
CHALLENGE_LINES, CHALLENGE_BYTES = 1_000, 100 * 1024
WARN_LINES, WARN_BYTES = 300, 32 * 1024


def physical_lines(data: bytes) -> int:
    if not data:
        return 0
    return data.count(b"\n") + (0 if data.endswith(b"\n") else 1)


def strip_leading_comments(text: str) -> str:
    i = 0
    while True:
        while i < len(text) and text[i].isspace():
            i += 1
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j + 1
        elif text.startswith("/-", i) and not text.startswith("/-!", i) \
                and not text.startswith("/--", i):
            depth, i = 1, i + 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            return text[i:]


def main(root: Path) -> int:
    errors, n = [], 0
    for directory, subdirs, names in os.walk(root, followlinks=False):
        subdirs[:] = [d for d in subdirs if d not in (".git", ".lake")]
        for name in names:
            if not name.endswith(".lean"):
                continue
            path = Path(directory) / name
            rel = path.relative_to(root)
            n += 1
            if path.is_symlink():
                errors.append(f"{rel}: symbolic link")
                continue
            data = path.read_bytes()
            lines = physical_lines(data)
            if lines > MAX_LINES:
                errors.append(f"{rel}: {lines} lines > {MAX_LINES}")
            if name != "lakefile.lean":
                text = data.decode("utf-8")
                if not re.match(r"module\b", strip_leading_comments(text)):
                    errors.append(f"{rel}: no `module` header")
    configs = [(c, c.parent) for c in root.glob("*/comparator*.json")]
    # preflight entries keep their configurations in a subfolder palomar-*/ of the project
    configs += [(c, c.parent.parent) for c in root.glob("*/palomar-*/comparator*.json")]
    for config, project in sorted(configs):
        module = json.loads(config.read_text(encoding="utf-8"))["challenge_module"]
        path = project / (module.replace(".", "/") + ".lean")
        data = path.read_bytes()
        lines = physical_lines(data)
        rel = path.relative_to(root)
        if lines > CHALLENGE_LINES or len(data) > CHALLENGE_BYTES:
            errors.append(f"{rel}: statement file has {lines} lines / {len(data)} bytes "
                          f"(limit {CHALLENGE_LINES} lines, {CHALLENGE_BYTES} bytes)")
        elif lines > WARN_LINES or len(data) > WARN_BYTES:
            print(f"warning {rel}: {lines} lines / {len(data)} bytes (Palomar warns above "
                  f"{WARN_LINES} lines or {WARN_BYTES} bytes)")
        else:
            print(f"ok  {rel}: {lines} lines, {len(data)} bytes")
    for e in errors:
        print("FAIL " + e)
    print(f"check-lean-sources: {n} .lean files, " + ("OK" if not errors else f"{len(errors)} error(s)"))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()))
