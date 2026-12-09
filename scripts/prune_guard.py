#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""List released works that a `PaperLib` change would break on their next pin bump.

Standalone works in `formal-papers-<period>` pin a `PaperLib` tag, so deleting or renaming a
`PaperLib` module, or removing a public declaration, never fails their CI right away. It fails
the next time someone bumps the pin, usually long after the change, with nobody looking. This
script checks a change against the works statically (no Lean build) and lists every work that
would break, with the reason:

- `import`: a `.lean` file of the work imports a `PaperLib` module the change deletes or renames.
- `axiom`: the work's `formalization.yaml` `status.axioms` lists a `megatheorem` that `REF`
  declares and `HEAD` no longer declares anywhere (deleted with its module, or renamed).
- `name`: a `.lean` file that imports a module the change removes a public declaration from
  mentions that declaration outside comments and strings (by its last name component when that is
  distinctive, else with its parent, as in `IsTrueTwin.symm`). Each needs a look: the name may
  now come from Mathlib or TauCeti, and uses through modules imported only indirectly are not
  searched.

`--base REF` is the revision works are bumped from. CI passes `--base HEAD^1` to check one pull
request. `--base v4.36.0` (the tag works pin) lists what breaks when they are bumped to `HEAD`.

Works come from `--papers DIR...` (period repository checkouts or single works) or from
`--clone`, which shallow-clones each `formal-papers-<period>` repository with only its
`formalization.yaml` and `.lean` files, checks it and deletes it again. `--manifests-only`
skips the `.lean` files, so only the `axiom` check runs; it needs no `.lean` checkout.

Usage:
  python3 scripts/prune_guard.py --base HEAD^1 --clone [--format markdown]
  python3 scripts/prune_guard.py --base v4.36.0 --papers ../formal-papers-2024 [--format json]

Exit status is 0 unless `--fail-on-break` is given and some work would break, or 2 when a
period repository could not be read.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from collections.abc import Iterable, Sequence
import concurrent.futures
from dataclasses import dataclass, field
import datetime
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import formalization_yaml  # noqa: E402
import lean_source  # noqa: E402
import search_paper_lib  # noqa: E402

GITHUB = "https://github.com/google-deepmind"
SKIP_DIRS = frozenset({".git", ".lake", ".source", "node_modules", "__pycache__"})
STANDARD_LEAN_AXIOMS = frozenset(formalization_yaml.STANDARD_LEAN_AXIOMS)
MAX_DETAILS = 5  # per work and reason in text and markdown output

_LAST_IMPORT_RE = re.compile(r"(?m)^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import\b[^\n]*$")
_PIN_RE = re.compile(
    r'(?ms)^\[\[require\]\]\s*\n(?:(?!^\[).)*?^name[ \t]*=[ \t]*"PaperLib"(?:(?!^\[).)*?'
    r'^rev[ \t]*=[ \t]*"([^"\n]*)"'
)


@dataclass
class Change:
  """What a `PaperLib` change removes."""

  base: str
  head: str
  removed_modules: set[str] = field(default_factory=set)
  # Public declarations removed from modules that still exist at `head`: fqn -> module.
  removed_decls: dict[str, str] = field(default_factory=dict)


@dataclass
class WorkScan:
  """What one work depends on that the change removes (axioms are resolved afterwards)."""

  work: str
  pin: str
  axioms: list[str] = field(default_factory=list)
  imports: list[tuple[str, str]] = field(default_factory=list)  # (module, file:line)
  names: list[tuple[str, str]] = field(default_factory=list)  # (fqn, file:line), file imports module


# --- PaperLib side ------------------------------------------------------------------------------


def _git(repo: Path, *args: str, check: bool = True) -> str:
  return subprocess.run(
      ["git", "-C", str(repo), *args], check=check, capture_output=True, text=True
  ).stdout


def _module_of(rel_path: str) -> str | None:
  if not rel_path.startswith("PaperLib/") or not rel_path.endswith(".lean"):
    return None
  return lean_source.rel_path_to_module_name(rel_path)


def paperlib_modules(repo: Path, rev: str) -> set[str]:
  """Every `PaperLib` module in `rev`, read from the tree (works in blobless clones)."""
  out = _git(repo, "ls-tree", "-r", "--name-only", rev, "--", "PaperLib")
  return {m for line in out.splitlines() if (m := _module_of(line))}


def public_decls(text: str, module: str) -> set[str]:
  """Fully qualified names a work can use from one `PaperLib` module's source.

  Public declarations as `search_paper_lib` reads them, plus every `megatheorem` (works list
  those in `status.axioms` whatever their visibility).
  """
  _, decls = search_paper_lib.parse_lean_file_text(text, module.split(".", 1)[0], module)
  names = {search_paper_lib.normalize_fqn(d[2]) for d in decls}
  names |= {d.theorem for d in lean_source.scan_megatheorems_in_text(module, text)}
  return names - {""}


def _show(repo: Path, rev: str, rel_path: str) -> str:
  return _git(repo, "show", f"{rev}:{rel_path}")


def _show_many(repo: Path, rev: str, rel_paths: list[str]) -> dict[str, str]:
  """Several blobs at `rev` through one `git cat-file --batch`."""
  if not rel_paths:
    return {}
  proc = subprocess.run(
      ["git", "-C", str(repo), "cat-file", "--batch"],
      input="".join(f"{rev}:{p}\n" for p in rel_paths).encode(), capture_output=True, check=True,
  )
  out, pos, data = {}, 0, proc.stdout
  for rel_path in rel_paths:
    end = data.index(b"\n", pos)
    header = data[pos:end].split()
    pos = end + 1
    if len(header) < 3 or header[1] != b"blob":  # "<obj> missing"
      continue
    size = int(header[2])
    out[rel_path] = data[pos:pos + size].decode("utf-8", errors="replace")
    pos += size + 1
  return out


def change_between(repo: Path, base: str, head: str = "HEAD") -> Change:
  """Modules and public declarations that `base..head` removes from `PaperLib`.

  Renames count as removals of the old module name, since every importer of it breaks. A
  declaration counts as removed when no `PaperLib` module at `head` still declares it, so moving
  a declaration between modules, or dropping one copy of a duplicate, is not reported.
  """
  change = Change(base=base, head=head)
  diff = _git(repo, "diff", "--name-status", "--no-renames", base, head, "--", "PaperLib")
  head_modules = paperlib_modules(repo, head)
  modified, present = [], []
  for line in diff.splitlines():
    status, _, rel_path = line.partition("\t")
    if (mod := _module_of(rel_path)) is None:
      continue
    if status.startswith("D"):
      if mod not in head_modules:
        change.removed_modules.add(mod)
      continue
    if status.startswith("M"):
      modified.append(rel_path)
    present.append(rel_path)
  before: dict[str, str] = {}  # fqn -> module, for modified files
  for rel_path, text in _show_many(repo, base, modified).items():
    mod = _module_of(rel_path)
    for fqn in public_decls(text, mod):
      before[fqn] = mod
  after: set[str] = set()
  for rel_path, text in _show_many(repo, head, present).items():
    after |= public_decls(text, _module_of(rel_path))
  gone = {fqn: mod for fqn, mod in before.items() if fqn not in after}
  # A duplicate removed from one module while another module keeps it is not gone.
  kept = declared_at(repo, head, set(gone))
  change.removed_decls = {fqn: mod for fqn, mod in gone.items() if fqn not in kept}
  return change


_DECL_HEAD_RE = re.compile(
    r"\b(?:theorem|lemma|megatheorem|def|abbrev|irreducible_def|structure|class|inductive|instance"
    r"|axiom|opaque)\s+(?:\S*\.)?([A-Za-z_][A-Za-z0-9_'!?]*)"
)


def declared_at(repo: Path, rev: str, names: set[str]) -> set[str]:
  """Which of `names` some `PaperLib` module declares at `rev`.

  Reads every module once through `git cat-file --batch` and parses only the files that declare
  one of the short names.
  """
  if not names:
    return set()
  shorts = {n.rsplit(".", 1)[-1] for n in names}
  listing = _git(repo, "ls-tree", "-r", "--name-only", rev, "--", "PaperLib")
  rel_paths = [p for p in listing.splitlines() if p.endswith(".lean")]
  found: set[str] = set()
  for i in range(0, len(rel_paths), 2000):
    for rel_path, text in _show_many(repo, rev, rel_paths[i:i + 2000]).items():
      if not shorts.intersection(_DECL_HEAD_RE.findall(text)):
        continue
      if (mod := _module_of(rel_path)) is not None:
        found |= public_decls(text, mod) & names
  return found


def gone_axioms(repo: Path, change: Change, axioms: set[str]) -> set[str]:
  """Axioms works list that `change.base` declares and `change.head` declares nowhere."""
  axioms = axioms - STANDARD_LEAN_AXIOMS
  at_base = declared_at(repo, change.base, axioms)
  return at_base - declared_at(repo, change.head, at_base)


# --- Works side ---------------------------------------------------------------------------------


def find_works(root: Path) -> list[Path]:
  """Directories under `root` (or `root` itself) that hold a `formalization.yaml`."""
  found: list[Path] = []
  for dirpath, dirnames, filenames in os.walk(root):
    dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
    if "formalization.yaml" in filenames:
      found.append(Path(dirpath))  # a work may hold nested works; each is checked on its own
  return found


def work_pin(work: Path) -> str:
  try:
    m = _PIN_RE.search((work / "lakefile.toml").read_text(encoding="utf-8"))
  except (OSError, UnicodeDecodeError):
    return "?"
  return m.group(1) if m else "?"


def work_axioms(work: Path) -> list[str]:
  try:
    doc = formalization_yaml.load_formalization_yaml_file(work / "formalization.yaml")
  except (OSError, ValueError) as exc:
    print(f"warning: skipping {work}/formalization.yaml: {exc}", file=sys.stderr)
    return []
  status = doc.get("status") if isinstance(doc, dict) else None
  axioms = status.get("axioms") if isinstance(status, dict) else None
  return [a for a in axioms if isinstance(a, str)] if isinstance(axioms, list) else []


def header_imports(text: str) -> list[tuple[str, int]]:
  """`(module, line)` for each import in a Lean file's header, ignoring commented-out ones."""
  last = None
  for last in _LAST_IMPORT_RE.finditer(text, 0, min(len(text), 1 << 16)):
    pass
  if last is None:
    return []
  masked = lean_source.strip_comments_and_strings(text[: last.end()], mask_strings=False)
  recs = search_paper_lib._extract_header_import_records(masked, "")  # noqa: SLF001
  return [(mod, line) for mod, line, _ in recs]


def name_needle(fqn: str) -> str:
  """The text that counts as a mention of `fqn` in a work.

  A distinctive last component (one with `_`, or 12 characters or more) counts on its own, which
  also covers `open`-ed and partly qualified uses. A short one like `symm` or `map` only counts
  together with its parent (`IsTrueTwin.symm`), since bare it would match unrelated code.
  """
  parts = fqn.split(".")
  short = parts[-1]
  if "_" in short or len(short) >= 12 or len(parts) < 2:
    return short
  return f"{parts[-2]}.{short}"


def _needle_re(needles: Iterable[str]) -> re.Pattern[str] | None:
  alts = sorted(set(needles), key=len, reverse=True)
  if not alts:
    return None
  ident = "A-Za-z0-9_'"
  return re.compile(rf"(?<![{ident}])(?:{'|'.join(map(re.escape, alts))})(?![{ident}])")


def scan_work(work: Path, label: str, change: Change, *, manifests_only: bool) -> WorkScan:
  """Reads one work's manifest and `.lean` files for what `change` removes."""
  scan = WorkScan(work=label, pin=work_pin(work))
  scan.axioms = [a for a in work_axioms(work) if a not in STANDARD_LEAN_AXIOMS]
  if manifests_only:
    return scan
  lost: dict[str, dict[str, list[str]]] = defaultdict(lambda: defaultdict(list))  # module -> needle -> fqns
  for fqn, mod in change.removed_decls.items():
    lost[mod][name_needle(fqn)].append(fqn)
  for dirpath, dirnames, filenames in os.walk(work):
    dirnames[:] = sorted(
        d for d in dirnames if d not in SKIP_DIRS and not Path(dirpath, d, "formalization.yaml").is_file()
    )
    for fn in sorted(filenames):
      if not fn.endswith(".lean"):
        continue
      path = Path(dirpath, fn)
      rel = path.relative_to(work).as_posix()
      try:
        text = path.read_text(encoding="utf-8", errors="replace")
      except OSError:
        continue
      imports = header_imports(text)
      scan.imports += [(mod, f"{rel}:{line}") for mod, line in imports if mod in change.removed_modules]
      wanted: dict[str, list[str]] = defaultdict(list)
      for mod, _ in imports:
        for needle, fqns in lost.get(mod, {}).items():
          wanted[needle] += fqns
      if not wanted or (name_re := _needle_re(wanted)) is None or not name_re.search(text):
        continue
      code = lean_source.strip_comments_and_strings(text, mask_strings=True)  # same offsets
      for m in name_re.finditer(code):
        where = f"{rel}:{code.count(chr(10), 0, m.start()) + 1}"
        scan.names += [(fqn, where) for fqn in wanted[m.group()]]
  return scan


def scan_tree(root: Path, change: Change, *, manifests_only: bool, prefix: str = "") -> list[WorkScan]:
  out = []
  for w in find_works(root):
    label = prefix + (w.relative_to(root).as_posix() if w != root else w.name)
    out.append(scan_work(w, label, change, manifests_only=manifests_only))
  return out


def period_repos(year: int | None = None) -> list[str]:
  """All `formal-papers-<period>` repositories: pre1500, centuries, decades, then each year."""
  year = year or datetime.date.today().year
  periods = ["pre1500"] + [f"{c}00s" for c in range(15, 19)] + [f"{d}0s" for d in range(190, 200)]
  periods += [str(y) for y in range(2000, year + 1)]
  return [f"formal-papers-{p}" for p in periods]


def scan_cloned(repo: str, change: Change, *, manifests_only: bool, base_url: str) -> list[WorkScan] | None:
  """Shallow-clones one period repository with only the files the checks read, then deletes it."""
  tmp = Path(tempfile.mkdtemp(prefix="prune-guard-"))
  dest = tmp / repo
  patterns = ["/**/formalization.yaml", "/**/lakefile.toml"]
  if not manifests_only:
    patterns.append("/**/*.lean")
  try:
    for cmd in (
        ["clone", "-q", "--depth", "1", "--filter=blob:none", "--no-checkout", f"{base_url}/{repo}.git", str(dest)],
        ["-C", str(dest), "sparse-checkout", "set", "--no-cone", *patterns],
        ["-C", str(dest), "checkout", "-q"],
    ):
      subprocess.run(["git", *cmd], check=True, capture_output=True)
    prefix = repo.removeprefix("formal-papers-") + "/"
    return scan_tree(dest, change, manifests_only=manifests_only, prefix=prefix)
  except subprocess.CalledProcessError as exc:
    print(f"warning: could not read {repo}: {exc.stderr.decode(errors='replace').strip()}", file=sys.stderr)
    return None
  finally:
    shutil.rmtree(tmp, ignore_errors=True)


# --- Report -------------------------------------------------------------------------------------


def build_report(change: Change, scans: list[WorkScan], gone: set[str], unreadable: list[str]) -> dict:
  def entries(pairs: Iterable[tuple[str, str]]) -> list[dict]:
    return [{"what": w, "where": f} for w, f in dict.fromkeys(pairs)]

  breaks, named = [], []
  for s in sorted(scans, key=lambda s: s.work):
    row = {
        "work": s.work, "pin": s.pin,
        "import": entries(s.imports),
        "axiom": entries((a, "formalization.yaml") for a in s.axioms if a in gone),
        "name": entries(s.names),
    }
    if row["import"] or row["axiom"]:
      breaks.append(row)
    elif row["name"]:
      named.append(row)
  return {
      "base": change.base,
      "head": change.head,
      "removed_modules": len(change.removed_modules),
      "removed_decls": dict(sorted(change.removed_decls.items())),
      "gone_axioms": sorted(gone),
      "works_checked": len(scans),
      "unreadable_repos": unreadable,
      "breaks": breaks,
      "name_mentions": named,
  }


_VERBS = {"import": "imports", "axiom": "lists megatheorem", "name": "mentions"}


def _details(w: dict, reason: str) -> list[str]:
  items = w[reason]
  out = [f"{_VERBS[reason]} `{e['what']}` ({e['where']})" for e in items[:MAX_DETAILS]]
  if len(items) > MAX_DETAILS:
    out.append(f"and {len(items) - MAX_DETAILS} more")
  return out


def _summary(report: dict) -> list[str]:
  if not report["removed_modules"] and not report["removed_decls"]:
    return ["The change removes no `PaperLib` module and no public declaration, so no work was checked."]
  out = [(
      f"The change removes {report['removed_modules']} `PaperLib` module(s) and "
      f"{len(report['removed_decls'])} public declaration(s) from modules that stay. "
      f"Checked {report['works_checked']} works."
  )]
  if report["unreadable_repos"]:
    out.append(f"Could not read: {', '.join(report['unreadable_repos'])}.")
  return out


def format_markdown(report: dict) -> str:
  lines = [f"### Prune guard: released works against `{report['base']}`..`{report['head']}`", ""]
  lines += _summary(report) + [""]
  if report["breaks"]:
    lines += [f"**{len(report['breaks'])} work(s) would break on their next pin bump:**", "",
              "| Work | Pin | Why |", "|---|---|---|"]
    for w in report["breaks"]:
      why = _details(w, "import") + _details(w, "axiom")
      lines.append(f"| `{w['work']}` | `{w['pin']}` | {'<br>'.join(why)} |")
    lines.append("")
  named = sorted(report["name_mentions"] + [w for w in report["breaks"] if w["name"]], key=lambda w: w["work"])
  if named:
    lines += ["<details>", (f"<summary>{len(named)} work(s) import a module that loses a declaration and "
                            "mention it. Each needs a look: the name may now come from Mathlib or TauCeti."
                            "</summary>"), "",
              "| Work | Pin | Mentions |", "|---|---|---|"]
    for w in named:
      lines.append(f"| `{w['work']}` | `{w['pin']}` | {'<br>'.join(_details(w, 'name'))} |")
    lines += ["", "</details>", ""]
  if report["works_checked"] and not report["breaks"] and not named:
    lines += ["No released work imports or lists anything this change removes.", ""]
  return "\n".join(lines)


def format_text(report: dict) -> str:
  out = [f"Prune guard: released works against {report['base']}..{report['head']}"]
  out += [f"  {line}" for line in _summary(report)]
  out.append(f"  would break on bump: {len(report['breaks'])}")
  for w in report["breaks"] + report["name_mentions"]:
    out.append(f"  {w['work']} (pin {w['pin']})")
    for reason in ("import", "axiom", "name"):
      out += [f"    {d}" for d in _details(w, reason)]
  return "\n".join(out) + "\n"


def _render(report: dict, fmt: str) -> str:
  if fmt == "json":
    return json.dumps(report, indent=2) + "\n"
  return format_markdown(report) if fmt == "markdown" else format_text(report)


def run(
    repo: Path, base: str, head: str = "HEAD", *, papers: Sequence[Path] | None = None, clone: bool = False,
    repos: Sequence[str] | None = None, jobs: int = 4, manifests_only: bool = False, base_url: str = GITHUB,
) -> dict:
  """Checks the released works against `base..head` and returns the report.

  Works come from `papers` (checkouts) or, with `clone`, from the period repositories. Nothing is
  read when the change removes no module and no public declaration.
  """
  change = change_between(repo, base, head)
  scans: list[WorkScan] = []
  unreadable: list[str] = []
  if change.removed_modules or change.removed_decls:
    for root in papers or ():
      root = root.resolve()
      prefix = root.name.removeprefix("formal-papers-") + "/" if root.name.startswith("formal-papers-") else ""
      scans += scan_tree(root, change, manifests_only=manifests_only, prefix=prefix)
    if clone:
      with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futs = {pool.submit(scan_cloned, r, change, manifests_only=manifests_only, base_url=base_url): r
                for r in repos or period_repos()}
        for fut in concurrent.futures.as_completed(futs):
          if (got := fut.result()) is None:
            unreadable.append(futs[fut])
          else:
            scans += got
  gone = gone_axioms(repo, change, {a for s in scans for a in s.axioms})
  return build_report(change, scans, gone, sorted(unreadable))


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
  ap.add_argument("--repo-root", type=Path, default=SCRIPTS_DIR.parent, help="formal-papers checkout")
  ap.add_argument("--base", required=True, help="git revision works are bumped from (CI: HEAD^1)")
  ap.add_argument("--head", default="HEAD", help="git revision works are bumped to (default HEAD)")
  src = ap.add_mutually_exclusive_group(required=True)
  src.add_argument("--papers", nargs="+", type=Path, metavar="DIR", help="period repo checkouts or works")
  src.add_argument("--clone", action="store_true", help="clone each formal-papers-<period> repository")
  ap.add_argument("--repos", nargs="+", metavar="REPO", help="with --clone: only these repositories")
  ap.add_argument("--base-url", default=GITHUB, help=argparse.SUPPRESS)
  ap.add_argument("--jobs", type=int, default=4, help="with --clone: repositories at a time")
  ap.add_argument("--manifests-only", action="store_true", help="only the axiom check; skip .lean files")
  ap.add_argument("--format", choices=("text", "markdown", "json"), default="text")
  ap.add_argument("--fail-on-break", action="store_true", help="exit 1 when some work would break")
  args = ap.parse_args(argv)

  report = run(args.repo_root.resolve(), args.base, args.head, papers=args.papers, clone=args.clone,
               repos=args.repos, jobs=args.jobs, manifests_only=args.manifests_only, base_url=args.base_url)
  print(_render(report, args.format), end="")
  if report["unreadable_repos"]:
    return 2
  return 1 if args.fail_on_break and report["breaks"] else 0


if __name__ == "__main__":
  sys.exit(main())
