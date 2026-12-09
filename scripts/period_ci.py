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
"""CI runner helpers for standalone ``formal-papers-<period>`` repositories."""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Sequence

SCRIPTS_DIR = Path(__file__).resolve().parent

ZERO_SHA_RE = re.compile(r"^0+$")
SHA_RE = re.compile(r"^[0-9a-fA-F]{40}$")
REQUIRED_PACKAGE_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "formalization.yaml",
    "README.md",
)


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        check=False,
    )


def _git_has_file(repo: Path, rel: str, rev: str = "HEAD") -> bool:
    res = _git(repo, "ls-tree", "--name-only", rev, "--", rel)
    return res.returncode == 0 and bool(res.stdout.strip())


def _resolve_diff_range(repo: Path, *, event: str, before: str, head: str) -> tuple[str, str] | None:
    """Resolve ``(base, head)`` git refs for ``push`` vs ``pull_request``."""
    target = head.strip() or "HEAD"
    if event == "push":
        prev = before.strip()
        if prev and SHA_RE.fullmatch(prev) and not ZERO_SHA_RE.fullmatch(prev):
            if _git(repo, "cat-file", "-e", f"{prev}^{{commit}}").returncode != 0:
                _git(repo, "fetch", "--depth=1", "--filter=blob:none", "origin", prev)
            if _git(repo, "cat-file", "-e", f"{prev}^{{commit}}").returncode == 0:
                return (prev, target)
            print(
                f"warning: push base {prev} unavailable after fetch; falling back to {target}^1",
                file=sys.stderr,
            )
    if _git(repo, "rev-parse", "--verify", f"{target}^1").returncode == 0:
        return (f"{target}^1", target)
    return None


def _discover_papers(repo: Path, paths: Sequence[str], *, rev: str = "HEAD") -> list[str]:
    """Walk up each changed path to find unique existing directories containing ``lakefile.toml``."""
    cache: dict[str, bool] = {}
    papers: set[str] = set()
    for raw in paths:
        rel = raw.strip().replace("\\", "/").lstrip("./")
        if not rel:
            continue
        segs = rel.split("/")
        for i in range(1, len(segs)):
            cand = "/".join(segs[:i])
            if cand not in cache:
                cache[cand] = _git_has_file(repo, f"{cand}/lakefile.toml", rev=rev)
            if cache[cand]:
                papers.add(cand)
                break
    return sorted(papers)


def _emit_outputs(papers: Sequence[str], github_output: Path | None) -> None:
    payload = json.dumps(list(papers))
    print(f"Affected paper(s) ({len(papers)}): {payload}")
    if github_output is not None:
        with github_output.open("a", encoding="utf-8") as fh:
            fh.write(f"papers={payload}\n")
            fh.write(f"has_papers={'true' if papers else 'false'}\n")


def cmd_detect(args: argparse.Namespace) -> int:
    repo = args.repo.resolve()
    gh_out = args.github_output

    if args.event == "workflow_dispatch" and args.paper_dir.strip():
        paper = args.paper_dir.strip().strip("/")
        if not _git_has_file(repo, f"{paper}/lakefile.toml"):
            print(f"error: '{paper}/lakefile.toml' not found at HEAD", file=sys.stderr)
            return 1
        _emit_outputs([paper], gh_out)
        return 0

    diff_range = _resolve_diff_range(repo, event=args.event, before=args.before, head=args.head)
    if diff_range is None:
        print("warning: could not resolve git diff base; skipping paper verification", file=sys.stderr)
        _emit_outputs([], gh_out)
        return 0

    base_ref, head_ref = diff_range
    res = _git(repo, "diff", "--name-only", base_ref, head_ref)
    if res.returncode != 0:
        print(f"error: git diff {base_ref}..{head_ref} failed: {res.stderr.strip()}", file=sys.stderr)
        return 1

    papers = _discover_papers(repo, res.stdout.splitlines(), rev=head_ref)
    _emit_outputs(papers, gh_out)
    return 0


def _find_mod_dirs(paper_dir: Path) -> list[Path]:
    papers_root = paper_dir / "Papers"
    if not papers_root.is_dir():
        raise ValueError(f"Missing Papers/ directory in {paper_dir}")
    umbrellas = sorted(p.name for p in papers_root.glob("*.lean"))
    if umbrellas:
        raise ValueError(f"Forbidden umbrella file(s) in {papers_root}: {', '.join(umbrellas)}")
    mod_dirs = sorted(p for p in papers_root.iterdir() if p.is_dir())
    if not mod_dirs:
        raise ValueError(f"No Papers/<mod_id>/ module directory found in {paper_dir}")
    return mod_dirs


def _run_checked(cmd: Sequence[str], *, cwd: Path) -> int:
    print(f"+ {' '.join(cmd)}", flush=True)
    return subprocess.run(cmd, cwd=str(cwd), check=False).returncode


def cmd_check_static(args: argparse.Namespace) -> int:
    paper_dir = args.paper_dir.resolve()
    for req in REQUIRED_PACKAGE_FILES:
        if not (paper_dir / req).is_file():
            print(f"error: missing required file: {paper_dir / req}", file=sys.stderr)
            return 1

    try:
        mod_dirs = _find_mod_dirs(paper_dir)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    py = sys.executable
    rc = _run_checked([py, str(SCRIPTS_DIR / "formalization_yaml.py"), "validate", "formalization.yaml"], cwd=paper_dir)
    if rc != 0:
        return rc

    for mod_dir in mod_dirs:
        if not any(mod_dir.rglob("*.lean")):
            print(f"error: no .lean files found under {mod_dir}", file=sys.stderr)
            return 1
        rel_mod = str(mod_dir.relative_to(paper_dir))
        for script_cmd in (
            [py, str(SCRIPTS_DIR / "check_source_options.py"), rel_mod],
            [py, str(SCRIPTS_DIR / "fix_lean_lint.py"), "--check", rel_mod],
        ):
            rc = _run_checked(script_cmd, cwd=paper_dir)
            if rc != 0:
                return rc
    return 0


def cmd_audit(args: argparse.Namespace) -> int:
    paper_dir = args.paper_dir.resolve()
    try:
        mod_dirs = _find_mod_dirs(paper_dir)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    rc = _run_checked(["lake", "build", "--no-ansi", "-q"], cwd=paper_dir)
    if rc != 0:
        return rc

    for mod_dir in mod_dirs:
        mod_id = mod_dir.name
        for cmd in (
            ["lake", "exe", "runLinter", "--no-build", f"Papers.{mod_id}"],
            ["lake", "exe", "module-system", f"Papers.{mod_id}"],
        ):
            rc = _run_checked(cmd, cwd=paper_dir)
            if rc != 0:
                return rc

    return _run_checked(["lake", "exe", "axioms", "--root", "Papers"], cwd=paper_dir)


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="CI helper for formal-papers-<period> repositories.")
    sub = p.add_subparsers(dest="command", required=True)

    p_det = sub.add_parser("detect", help="Discover affected paper directories from git diff.")
    p_det.add_argument("--repo", type=Path, default=Path("."), help="Path to period repository checkout.")
    p_det.add_argument("--event", default=os.environ.get("GITHUB_EVENT_NAME", ""), help="GitHub event name.")
    p_det.add_argument("--before", default=os.environ.get("GITHUB_EVENT_BEFORE", ""), help="Push before SHA.")
    p_det.add_argument("--head", default="HEAD", help="Head ref/SHA.")
    p_det.add_argument("--paper-dir", default="", help="Explicit paper directory for workflow_dispatch.")
    p_det.add_argument(
        "--github-output",
        type=Path,
        default=Path(os.environ["GITHUB_OUTPUT"]) if os.environ.get("GITHUB_OUTPUT") else None,
        help="Path to GITHUB_OUTPUT file.",
    )
    p_det.set_defaults(func=cmd_detect)

    p_static = sub.add_parser("check-static", help="Validate package layout, metadata, and static source gates.")
    p_static.add_argument("--paper-dir", type=Path, required=True, help="Path to standalone paper directory.")
    p_static.set_defaults(func=cmd_check_static)

    p_audit = sub.add_parser("audit", help="Run lake build, runLinter, module-system, and axioms audits.")
    p_audit.add_argument("--paper-dir", type=Path, required=True, help="Path to standalone paper directory.")
    p_audit.set_defaults(func=cmd_audit)

    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
