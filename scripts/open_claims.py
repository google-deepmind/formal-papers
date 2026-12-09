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

"""Offline lookup of open `formal-papers` PRs/issues that already touch a module or declaration.

`fetch` snapshots open PRs (with their changed files) and open issues into the gitignored
`.lake/open_claims.json`. Every other entry point reads only that snapshot, so
`search_paper_lib.py --claims` and the advisory note in `pre_commit.py` stay offline.

Usage:
  python3 scripts/open_claims.py fetch [--repo OWNER/NAME] [--max-items N]
  python3 scripts/open_claims.py check <Module|path/to/Mod.lean|Decl>... [--json]

`fetch` uses `$GITHUB_TOKEN` / `$GH_TOKEN` when set, else `gh api` when `gh` is
installed, else anonymous HTTPS (60 requests/hour, enough for small snapshots).
"""

from __future__ import annotations

import argparse
from collections.abc import Callable, Iterable, Sequence
import datetime as dt
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.request

DEFAULT_REPO = "google-deepmind/formal-papers"
DEFAULT_CACHE_REL = ".lake/open_claims.json"
SCHEMA_VERSION = 1
STALE_AFTER_S = 7 * 24 * 3600
BODY_MAX_CHARS = 4000
MAX_FILE_PAGES = 30  # GitHub caps `pulls/{n}/files` at 3000 files (30 pages of 100).
USER_AGENT = "formal-papers-open-claims"
IGNORE_AUTHORS_ENV = "FORMAL_PAPERS_GITHUB_USER"

_NAME_CHARS = r"A-Za-z0-9_' -￿"
_TRANSPARENT_ROOTS = frozenset({"paperlib", "tauceti", "cslib", "cslibfrontier"})

Getter = Callable[[str], object]


# --- Fetch ------------------------------------------------------------------------------


def _token_from_env() -> str:
  return (os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN") or "").strip()


def _https_getter(token: str = "", *, timeout: int = 20) -> Getter:
  def _get(path: str) -> object:
    req = urllib.request.Request(
        f"https://api.github.com/{path.lstrip('/')}",
        headers={
            "Accept": "application/vnd.github+json",
            "User-Agent": USER_AGENT,
            "X-GitHub-Api-Version": "2022-11-28",
            **({"Authorization": f"Bearer {token}"} if token else {}),
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
      return json.loads(resp.read().decode("utf-8"))

  return _get


def _gh_getter(gh_bin: str) -> Getter:
  def _get(path: str) -> object:
    proc = subprocess.run(
        [gh_bin, "api", "-H", "Accept: application/vnd.github+json", path.lstrip("/")],
        check=False, capture_output=True, text=True, timeout=60,
    )
    if proc.returncode != 0:
      raise RuntimeError(f"`gh api {path}` failed: {proc.stderr.strip()[:300]}")
    return json.loads(proc.stdout)

  return _get


def default_getter() -> tuple[Getter, str]:
  """Returns `(getter, label)` using a token, then `gh`, then anonymous HTTPS."""
  if tok := _token_from_env():
    return _https_getter(tok), "https (token)"
  if gh_bin := shutil.which("gh"):
    return _gh_getter(gh_bin), "gh api"
  return _https_getter(), "https (anonymous)"


def _paged(getter: Getter, path: str, *, max_pages: int) -> Iterable[dict[str, object]]:
  sep = "&" if "?" in path else "?"
  for page in range(1, max_pages + 1):
    batch = getter(f"{path}{sep}per_page=100&page={page}")
    if not isinstance(batch, list):
      raise RuntimeError(f"unexpected GitHub response for `{path}` (page {page})")
    yield from (x for x in batch if isinstance(x, dict))
    if len(batch) < 100:
      return


def _login(obj: object) -> str:
  return str(obj.get("login") or "") if isinstance(obj, dict) else ""


def fetch_open_claims(
    repo: str,
    getter: Getter,
    *,
    max_items: int = 500,
    now: dt.datetime | None = None,
) -> dict[str, object]:
  """Snapshots open issues and PRs (with changed files) of `repo` via `getter`."""
  items: list[dict[str, object]] = []
  for raw in _paged(getter, f"repos/{repo}/issues?state=open&sort=updated", max_pages=max(1, -(-max_items // 100))):
    if len(items) >= max_items:
      break
    number = int(raw.get("number") or 0)
    if number <= 0:
      continue
    is_pr = isinstance(raw.get("pull_request"), dict)
    files: list[str] = []
    if is_pr:
      for f in _paged(getter, f"repos/{repo}/pulls/{number}/files", max_pages=MAX_FILE_PAGES):
        for key in ("filename", "previous_filename"):
          if (fn := str(f.get(key) or "")) and fn not in files:
            files.append(fn)
    labels = raw.get("labels") or []
    items.append({
        "kind": "pr" if is_pr else "issue",
        "number": number,
        "title": str(raw.get("title") or ""),
        "author": _login(raw.get("user")),
        "url": str(raw.get("html_url") or ""),
        "draft": bool(raw.get("draft", False)),
        "updated_at": str(raw.get("updated_at") or ""),
        "labels": sorted(str(lb.get("name") or "") for lb in labels if isinstance(lb, dict)),
        "body": str(raw.get("body") or "")[:BODY_MAX_CHARS],
        "files": sorted(files),
    })
  stamp = (now or dt.datetime.now(dt.timezone.utc)).astimezone(dt.timezone.utc)
  return {
      "schema": SCHEMA_VERSION,
      "repo": repo,
      "fetched_at": stamp.strftime("%Y-%m-%dT%H:%M:%SZ"),
      "items": items,
  }


# --- Cache ------------------------------------------------------------------------------


def default_cache_path(repo_root: Path) -> Path:
  if raw := os.environ.get("FORMAL_PAPERS_OPEN_CLAIMS", "").strip():
    return Path(os.path.abspath(raw))
  return repo_root / DEFAULT_CACHE_REL


def save_cache(path: Path, data: dict[str, object]) -> None:
  path.parent.mkdir(parents=True, exist_ok=True)
  tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
  tmp.write_text(json.dumps(data, indent=1, sort_keys=True) + "\n", encoding="utf-8")
  os.replace(tmp, path)


def load_cache(path: Path) -> dict[str, object] | None:
  """Returns the snapshot, or `None` when missing, unreadable, or from another schema."""
  try:
    data = json.loads(path.read_text(encoding="utf-8"))
  except (OSError, ValueError):
    return None
  if not isinstance(data, dict) or data.get("schema") != SCHEMA_VERSION or not isinstance(data.get("items"), list):
    return None
  return data


def snapshot_age_s(data: dict[str, object], now: dt.datetime | None = None) -> float | None:
  try:
    fetched = dt.datetime.strptime(str(data.get("fetched_at")), "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc)
  except ValueError:
    return None
  return ((now or dt.datetime.now(dt.timezone.utc)) - fetched).total_seconds()


def describe_snapshot(data: dict[str, object], now: dt.datetime | None = None) -> str:
  items = [x for x in data.get("items", []) if isinstance(x, dict)]  # type: ignore[union-attr]
  n_pr = sum(1 for x in items if x.get("kind") == "pr")
  age = snapshot_age_s(data, now)
  if age is None:
    age_s = "unknown age"
  elif age < 3600:
    age_s = f"{max(0, int(age // 60))}m old"
  elif age < 2 * 86400:
    age_s = f"{int(age // 3600)}h old"
  else:
    age_s = f"{int(age // 86400)}d old"
  stale = " (STALE: re-run `python3 scripts/open_claims.py fetch`)" if age is not None and age > STALE_AFTER_S else ""
  return f"{data.get('repo')} snapshot {data.get('fetched_at')}, {age_s}: {n_pr} open PR(s), {len(items) - n_pr} open issue(s){stale}"


# --- Matching ---------------------------------------------------------------------------


def _strip_root(name: str) -> str:
  head, _, tail = name.partition(".")
  return tail if tail and head.lower() in _TRANSPARENT_ROOTS else name


def _norm_path(raw: str) -> str:
  p = raw.strip().replace("\\", "/")
  while p.startswith("./"):
    p = p[2:]
  return p


def target_keys(repo_root: Path, target: str, *, extra_paths: Iterable[str] = ()) -> tuple[set[str], set[str]]:
  """Maps a module, `.lean` path, or declaration name to `(paths, names)` to look for."""
  t = target.strip().strip("`")
  paths = {_norm_path(p) for p in extra_paths if p}
  names: set[str] = set()
  if not t:
    return paths, names
  if t.endswith(".lean") or "/" in t:
    rel = _norm_path(t)
    if os.path.isabs(rel):
      try:
        rel = Path(rel).resolve().relative_to(repo_root.resolve()).as_posix()
      except ValueError:
        pass
    rel = rel if rel.endswith(".lean") else f"{rel.rstrip('/')}.lean"
    paths.add(rel)
    names.add(rel[:-5].replace("/", "."))
    return paths, names
  names.add(t)
  if (short := _strip_root(t)) != t and "." in short:
    names.add(short)
  as_path = t.replace(".", "/") + ".lean"
  if (repo_root / as_path).is_file():
    paths.add(as_path)
  return paths, names


def _mention_re(name: str) -> re.Pattern[str]:
  return re.compile(rf"(?<![{_NAME_CHARS}.]){re.escape(name)}(?![{_NAME_CHARS}])")


def find_claims(
    data: dict[str, object], *, paths: Iterable[str] = (), names: Iterable[str] = (),
) -> list[dict[str, object]]:
  """Returns open items that change one of `paths` or mention one of `names`/`paths`."""
  path_set = {_norm_path(p) for p in paths if p}
  mention_res = [(n, _mention_re(n)) for n in sorted({*names, *path_set}) if n]
  hits: list[dict[str, object]] = []
  for item in data.get("items", []):  # type: ignore[union-attr]
    if not isinstance(item, dict):
      continue
    why: list[str] = [f"changes `{f}`" for f in item.get("files", []) if f in path_set]
    text = f"{item.get('title', '')}\n{item.get('body', '')}"
    why.extend(f"mentions `{n}`" for n, rx in mention_res if rx.search(text))
    if why:
      hits.append({k: v for k, v in item.items() if k != "body"} | {"why": why})
  hits.sort(key=lambda h: (h.get("kind") != "pr", -int(h.get("number") or 0)))  # type: ignore[arg-type]
  return hits


def ignored_authors() -> set[str]:
  return {a.strip().lower() for a in os.environ.get(IGNORE_AUTHORS_ENV, "").split(",") if a.strip()}


def overlap_for_paths(
    data: dict[str, object], touched: Iterable[str], *, ignore: set[str] | None = None,
) -> dict[str, list[dict[str, object]]]:
  """Maps each touched path to open PRs (not by `ignore` authors) that also change it."""
  skip = ignored_authors() if ignore is None else {a.lower() for a in ignore}
  want = {_norm_path(p) for p in touched}
  out: dict[str, list[dict[str, object]]] = {}
  for item in data.get("items", []):  # type: ignore[union-attr]
    if not isinstance(item, dict) or item.get("kind") != "pr" or str(item.get("author", "")).lower() in skip:
      continue
    for f in item.get("files", []):
      if f in want:
        out.setdefault(f, []).append(item)
  return dict(sorted(out.items()))


def format_item(item: dict[str, object]) -> str:
  kind = "PR" if item.get("kind") == "pr" else "issue"
  draft = ", draft" if item.get("draft") else ""
  author = f" (@{item['author']})" if item.get("author") else ""
  return f"#{item.get('number')} [{kind}{draft}] {item.get('title', '')}{author} {item.get('url', '')}".rstrip()


def print_claims_report(
    data: dict[str, object] | None,
    results: Sequence[tuple[str, list[dict[str, object]]]],
    *,
    as_json: bool,
    limit: int = 20,
) -> int:
  """Prints `--claims` results; returns 2 (no snapshot), 1 (open claims found) or 0."""
  if data is None:
    msg = f"no open-claims snapshot; run `python3 scripts/open_claims.py fetch` (writes {DEFAULT_CACHE_REL})."
    if as_json:
      print(json.dumps({"error": msg}))
    else:
      print(f"ERROR: {msg}", file=sys.stderr)
    return 2
  found = any(hits for _, hits in results)
  if as_json:
    print(json.dumps({
        "snapshot": {k: data.get(k) for k in ("repo", "fetched_at")},
        "stale": (snapshot_age_s(data) or 0) > STALE_AFTER_S,
        "claimed": found,
        "results": {t: hits for t, hits in results},
    }, ensure_ascii=False))
    return 1 if found else 0
  print(f"=== Open claims ({describe_snapshot(data)}) ===")
  for target, hits in results:
    if not hits:
      print(f"OK (unclaimed): no open PR or issue touches `{target}`.")
      continue
    print(f"CLAIMED ({len(hits)}x): `{target}`; coordinate on the existing thread before starting:")
    for h in hits[: max(1, limit)]:
      print(f"  {format_item(h)}")
      print(f"      {'; '.join(h['why'])}")  # type: ignore[arg-type]
    if len(hits) > limit:
      print(f"  ... {len(hits) - limit} more (raise --limit)")
  return 1 if found else 0


# --- CLI --------------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent)
  sub = ap.add_subparsers(dest="cmd", required=True)
  f = sub.add_parser("fetch", help=f"Snapshot open PRs/issues into {DEFAULT_CACHE_REL}.")
  f.add_argument("--repo", default=DEFAULT_REPO, metavar="OWNER/NAME")
  f.add_argument("--max-items", type=int, default=500)
  f.add_argument("--out", type=Path, default=None, help=f"Snapshot path (default: {DEFAULT_CACHE_REL}).")
  c = sub.add_parser("check", help="List open PRs/issues touching modules, paths, or declarations.")
  c.add_argument("targets", nargs="+", metavar="MOD_PATH_OR_DECL")
  c.add_argument("--limit", type=int, default=20)
  c.add_argument("--json", action="store_true")
  return ap


def main(argv: Sequence[str] | None = None) -> int:
  args = build_parser().parse_args(argv)
  repo_root = args.repo_root.resolve()
  if args.cmd == "fetch":
    out = Path(os.path.abspath(args.out)) if args.out else default_cache_path(repo_root)
    getter, label = default_getter()
    try:
      data = fetch_open_claims(args.repo, getter, max_items=max(1, args.max_items))
    except (OSError, RuntimeError, ValueError, urllib.error.URLError, subprocess.SubprocessError) as exc:
      print(f"ERROR: could not fetch open PRs/issues for `{args.repo}` via {label}: {exc}", file=sys.stderr)
      return 1
    save_cache(out, data)
    print(f"Wrote {out}: {describe_snapshot(data)} (via {label}).")
    return 0
  data = load_cache(default_cache_path(repo_root))
  results = []
  for t in args.targets:
    paths, names = target_keys(repo_root, t)
    results.append((t, find_claims(data, paths=paths, names=names) if data else []))
  return print_claims_report(data, results, as_json=args.json, limit=args.limit)


if __name__ == "__main__":
  raise SystemExit(main())
