#!/usr/bin/env python3
"""Split the Lean build of the CI (`.github/workflows/lean.yml`) into module groups.

The shard list is `.github/lean-shards.json`. Each project folder has three kinds of group:

* `shard:<name>`: the modules matched by the shard's patterns (`fnmatch`, case sensitive, on the
  module name, e.g. `MdsQ9.Cert.K6.[A-Z]0[0-9]*`); built in one matrix job each;
* `base`: every other module of the project that a shard module imports, directly or
  transitively; built first, in one job, and handed to the shard jobs;
* `final`: every remaining module (statement, solution, `Checks`, aggregating `All` modules, the
  negative control if present); built by the closing job, which also runs `lake build` on the
  whole project and every gate.

Every call first checks the plan and stops with exit code 1 on any of:
a pattern that matches no module, a module matched by two shards, a shard module that imports a
module of another shard, a base module that imports a shard module. So no module is built twice,
and a new shard never needs a change of the workflow.

PROJECT is a project folder at the repository root (the parent of `scripts/`); the script may be
called from any directory. Subcommands:
  matrix                          JSON matrices for the workflow (written to $GITHUB_OUTPUT if set)
  parts    PROJECT GROUP          the partial builds GROUP starts from (base, shard names), one line
  modules  PROJECT GROUP          the modules of GROUP, one per line
  targets  PROJECT GROUP          the same as lake targets (`+Module`), one line
  files    PROJECT GROUP          the build files of GROUP, relative to PROJECT (.lake/build/...),
                                  one per line; fails if a module has no .olean or no .trace
  check-built PROJECT GROUP LOG   fails if LOG (lake output) shows a module built outside GROUP;
                                  prints the modules built
  check-replay FINAL_LOG PART_LOG...
                                  fails unless every message (info, warning, error with a .lean
                                  position) of a module built in a partial job occurs in
                                  FINAL_LOG (built or replayed there) at least as often
  cache-key PROJECT GROUP         key of the cache of a shard between runs (see below)
  summary  [OLD_LOG]              groups, module counts and, with OLD_LOG (a lake output with
                                  times), the summed module times per group

Cache of a shard between runs (actions/cache): the key is
  lean-<project>-<shard>-<D>-<S>
with S the SHA-256 over the names and sources of the shard modules and D the SHA-256 over
lean-toolchain, lake-manifest.json, lakefile.toml, this script and the sources of every module of
the project that the shard imports (transitively). The workflow restores an older entry of the same
shard as a fallback; lake then rebuilds every module whose inputs changed, and the shard job fails if
it builds a module outside the shard. A run with the input `fresh` ignores every such cache.

Optional per shard: "timeout" (minutes, 1 to 240, default 90) for its job.
"""
import collections
import hashlib
import fnmatch
import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONFIG = ROOT / ".github" / "lean-shards.json"
IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)\s*$")
BUILT_RE = re.compile(r"^\S+ \[\d+/\d+\] Built (\S+)")
STATUS_RE = re.compile(r"^\S+ \[\d+/\d+\] (\w+) ")
TIME_RE = re.compile(r"^\S+ \[\d+/\d+\] Built (\S+)(?: \((?:(\d+)m)?([\d.]+)?(m?s)?\))?$")
MSG_START = re.compile(r"^(info|warning|error): \S+\.lean:\d+:\d+: ")
MSG_END = re.compile(r"^(info|warning|error): |^\S+ \[\d+/\d+\] |^Build completed|^All targets |^Some required ")
NAME_RE = re.compile(r"^[a-z0-9][a-z0-9-]*$")
DEFAULT_TIMEOUT, MAX_TIMEOUT = 90, 240
CACHE_VERSION = "v1"


def die(msg):
    print("lean-ci-plan: FAIL " + msg, file=sys.stderr)
    sys.exit(1)


def strip_block_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def header_imports(path):
    """Imports of the module header: lines up to the first command that is no import."""
    text = strip_block_comments(path.read_text(encoding="utf-8"))
    imports = []
    for raw in text.splitlines():
        line = raw.split("--", 1)[0].strip()
        if not line or line in ("module", "prelude"):
            continue
        m = IMPORT_RE.match(line)
        if not m:
            break
        imports.append(m.group(1))
    return imports


def project_modules(project):
    root = ROOT / project
    if not root.is_dir():
        die(f"no project folder {project}")
    mods = {}
    for directory, subdirs, names in os.walk(root):
        subdirs[:] = sorted(d for d in subdirs if d not in (".git", ".lake"))
        for name in names:
            if not name.endswith(".lean") or name == "lakefile.lean":
                continue
            p = Path(directory, name)
            mod = ".".join(p.relative_to(root).with_suffix("").parts)
            mods[mod] = p
    return mods


class Plan:
    def __init__(self, project, spec):
        self.project = project
        self.mods = project_modules(project)
        self.imports = {m: [i for i in header_imports(p) if i in self.mods]
                        for m, p in self.mods.items()}
        self.shards = collections.OrderedDict()
        self.timeout = {}
        owner = {}
        for sh in spec.get("shards", []):
            name = sh["name"]
            if not NAME_RE.match(name) or name in self.shards or name in ("base", "final"):
                die(f"{project}: shard name {name!r} invalid or repeated")
            t = sh.get("timeout", DEFAULT_TIMEOUT)
            if not isinstance(t, int) or not 1 <= t <= MAX_TIMEOUT:
                die(f"{project}: shard {name}: timeout {t!r} not an integer in 1..{MAX_TIMEOUT}")
            self.timeout[name] = t
            members = set()
            for pat in sh["modules"]:
                hit = {m for m in self.mods if fnmatch.fnmatchcase(m, pat)}
                if not hit:
                    die(f"{project}: pattern {pat!r} of shard {name} matches no module")
                members |= hit
            for m in members:
                if m in owner:
                    die(f"{project}: module {m} in shards {owner[m]} and {name}")
                owner[m] = name
            self.shards[name] = members
        self.owner = owner
        # base: transitive imports of shard modules that lie in no shard
        base, todo = set(), [i for s in self.shards.values() for m in s for i in self.imports[m]]
        while todo:
            m = todo.pop()
            if m in owner:
                continue
            if m not in base:
                base.add(m)
                todo.extend(self.imports[m])
        self.base = base
        for name, members in self.shards.items():
            for m in sorted(members):
                for i in self.imports[m]:
                    if i in owner and owner[i] != name:
                        die(f"{project}: {m} (shard {name}) imports {i} (shard {owner[i]})")
        for m in sorted(base):
            for i in self.imports[m]:
                if i in owner:
                    die(f"{project}: base module {m} imports {i} (shard {owner[i]})")
        self.final = set(self.mods) - base - set(owner)

    def closure(self, mods):
        seen, todo = set(), [i for m in mods for i in self.imports[m]]
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo.extend(self.imports[m])
        return seen - set(mods)

    def cache_key(self, g):
        if not g.startswith("shard:"):
            die(f"{self.project}: only shards have a cache, not {g!r}")
        mods = self.group(g)

        def digest(names, extra):
            h = hashlib.sha256()
            for path in extra:
                h.update(path.encode() + b"\0" + path_bytes(path) + b"\0")
            for m in sorted(names):
                h.update(m.encode() + b"\0" + self.mods[m].read_bytes() + b"\0")
            return h.hexdigest()[:20]

        def path_bytes(rel):
            p = ROOT / rel
            return p.read_bytes() if p.exists() else b"<missing>"

        extra = [f"{self.project}/{f}" for f in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")]
        extra.append("scripts/lean-ci-plan.py")
        d = digest(self.closure(mods), extra)
        s = digest(mods, [])
        return f"lean-{self.project}-{g[6:]}-{CACHE_VERSION}-{d}-{s}"

    def group(self, g):
        if g == "base":
            return self.base
        if g == "final":
            return self.final
        if g.startswith("shard:") and g[6:] in self.shards:
            return self.shards[g[6:]]
        die(f"{self.project}: unknown group {g!r}")


def load():
    spec = json.loads(CONFIG.read_text(encoding="utf-8"))
    projects = spec["projects"]
    return {p: Plan(p, s) for p, s in projects.items()}


def cmd_matrix(plans):
    base = [{"project": p} for p, pl in plans.items() if pl.base]
    shard = [{"project": p, "shard": s, "timeout": pl.timeout[s]}
             for p, pl in plans.items() for s in pl.shards]
    final = [{"project": p} for p in plans]
    out = {
        "base": json.dumps({"include": base}),
        "has_base": "true" if base else "false",
        "shard": json.dumps({"include": shard}),
        "has_shard": "true" if shard else "false",
        "final": json.dumps({"include": final}),
    }
    for k, v in out.items():
        print(f"{k}={v}")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
            for k, v in out.items():
                f.write(f"{k}={v}\n")


def module_files(project, mod):
    rel = Path(*mod.split("."))
    build = ROOT / project / ".lake" / "build"
    files = []
    for sub in ("lib/lean", "ir"):
        d = build / sub / rel.parent
        if d.is_dir():
            files += sorted(p for p in d.iterdir() if p.is_file() and p.name.startswith(rel.name + "."))
    return files


def cmd_files(plans, project, g):
    pl = plans[project]
    missing = []
    for m in sorted(pl.group(g)):
        fs = module_files(project, m)
        names = {p.name for p in fs}
        leaf = m.split(".")[-1]
        if leaf + ".olean" not in names or leaf + ".trace" not in names:
            missing.append(m)
        for p in fs:
            print(p.relative_to(ROOT / project))
    if missing:
        die(f"{project} {g}: no .olean or .trace for {missing}")


def built_modules(log):
    out = []
    for line in Path(log).read_text(encoding="utf-8").splitlines():
        m = BUILT_RE.match(line)
        if m:
            out.append(m.group(1))
    return out


def cmd_check_built(plans, project, g, log):
    allowed = plans[project].group(g)
    built = built_modules(log)
    mods = set(plans[project].mods)
    own = [m for m in built if m in mods]
    bad = [m for m in own if m not in allowed]
    print(f"{project} {g}: {len(own)} modules of the project built in this job, "
          f"{len(allowed)} planned in the group")
    for m in own:
        print(("FAIL " if m in bad else "ok   ") + m)
    if bad:
        die(f"{project} {g}: built outside the group (artifact not accepted?): {bad}")


def messages(log, built_only):
    """Message blocks of a lake output. A block belongs to the status line above it; with
    built_only, blocks under a "Replayed" line (a module of an earlier job) are skipped."""
    lines = Path(log).read_text(encoding="utf-8").splitlines()
    out, cur, keep = [], None, True
    for line in lines:
        if cur is not None and MSG_END.match(line):
            if keep:
                out.append("\n".join(cur))
            cur = None
        st = STATUS_RE.match(line)
        if st:
            keep = not built_only or st.group(1) == "Built"
        if MSG_START.match(line):
            cur = [line]
        elif cur is not None:
            cur.append(line)
    if cur is not None and keep:
        out.append("\n".join(cur))
    return collections.Counter(m.rstrip() for m in out)


def cmd_check_replay(final_log, parts):
    final = messages(final_log, False)
    need = collections.Counter()
    for p in parts:
        need += messages(p, True)
    lost = {m: n for m, n in need.items() if final[m] < n}
    print(f"messages in partial logs: {sum(need.values())}; in {final_log}: {sum(final.values())}")
    for m, n in lost.items():
        print(f"FAIL missing in the final log ({n}x, found {final[m]}x):\n{m}")
    if lost:
        die("messages of the partial builds are missing in the final log")
    print("check-replay: OK, every message of the partial builds occurs in the final log")


def cmd_summary(plans, old_log=None):
    times = {}
    if old_log:
        for line in Path(old_log).read_text(encoding="utf-8").splitlines():
            m = TIME_RE.match(line)
            if m:
                mins, val, unit = m.group(2), m.group(3), m.group(4)
                s = float(val or 0) * (0.001 if unit == "ms" else 1) + 60 * float(mins or 0)
                times[m.group(1)] = s
    for p, pl in plans.items():
        groups = [("base", pl.base)] + [("shard:" + s, v) for s, v in pl.shards.items()]
        groups.append(("final", pl.final))
        for g, mods in groups:
            t = sum(times.get(m, 0) for m in mods)
            extra = f"  {t / 60:6.1f} min module time" if old_log else ""
            print(f"{p:12} {g:16} {len(mods):4} modules{extra}")
        if pl.final:
            print(f"{p:12} final modules: " + " ".join(sorted(pl.final)))


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    cmd, args = argv[0], argv[1:]
    if cmd == "check-replay":
        cmd_check_replay(args[0], args[1:])
        return 0
    plans = load()
    if cmd == "matrix":
        cmd_matrix(plans)
    elif cmd == "parts":
        pl = plans[args[0]]
        pl.group(args[1])
        parts = [] if args[1] == "base" else (["base"] if pl.base else [])
        if args[1] == "final":
            parts += list(pl.shards)
        print(" ".join(parts))
    elif cmd in ("modules", "targets"):
        mods = sorted(plans[args[0]].group(args[1]))
        print("\n".join(mods) if cmd == "modules" else " ".join("+" + m for m in mods))
    elif cmd == "files":
        cmd_files(plans, args[0], args[1])
    elif cmd == "check-built":
        cmd_check_built(plans, *args)
    elif cmd == "cache-key":
        key = plans[args[0]].cache_key(args[1])
        print(key)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                f.write(f"key={key}\nprefix={key.rsplit('-', 1)[0]}-\nshard_prefix=lean-{args[0]}-{args[1][6:]}-{CACHE_VERSION}-\n")
    elif cmd == "summary":
        cmd_summary(plans, *args)
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
