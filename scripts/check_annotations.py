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

"""Deterministic 3-gate validator for `PaperLib` `annotations/` (`literature-links` v1.0.2).

Gates:
  1. SCHEMA: Official `literature_links.discovery.collect` validation.
  2. LEAN_DECL: Every `lean` object resolves to an existing module (disk or `HEAD` blob in
     sparse checkouts), valid line bounds, real declaration FQN when `declaration` is set,
     and forbids `"role": "proves"` on unproved `megatheorem`/`axiom` and
     `@[megatheorem_corollary]` declarations (ratchetable via `--diff-base` or `--baseline`).
  3. AUTHORITY: External `subject` ends use canonical roles (`states`, `defines`, `proves`,
     `exposition`, `conjectures`; ratchetable via `--diff-base` or `--baseline`), include
     `citation.title`, checksum-valid ISBNs, and a verified `openalex`, `mathlib_bib`
     (checked against Mathlib `references.bib`), or `zbmath`/`mr` identifier (monographs
     without OpenAlex/Mathlib need valid ISBN or both `zbmath` and `mr`). Internal provenance
     ends verify their target `.tex` exists.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Sequence
import dataclasses
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any
import unicodedata
from urllib import parse as urllib_parse

SCRIPT_DIR = Path(__file__).resolve().parent
THIRD_PARTY_DIR = SCRIPT_DIR / "third_party"
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))
if THIRD_PARTY_DIR.is_dir() and str(THIRD_PARTY_DIR) not in sys.path:
  sys.path.insert(0, str(THIRD_PARTY_DIR))

try:
  from literature_links import companion  # noqa: E402
  from literature_links import discovery  # noqa: E402
except ModuleNotFoundError as _exc:
  if _exc.name and _exc.name.split(".", 1)[0] == "literature_links":
    raise SystemExit(
        "error: `literature_links` not installed; run: "
        'python3 -m pip install "git+https://github.com/mathlib-initiative/literature-links.git@v1.0.2"'
    ) from _exc
  raise
import lean_source  # noqa: E402

PROVENANCE_ROLES = frozenset({"used_to_build", "imported_by"})
_CORRUPTED_CONTAINER_TITLES: frozenset[str] = frozenset({
    "medical entomology and zoology",
})
CANONICAL_EXTERNAL_ROLES = frozenset({
    "states",
    "defines",
    "proves",
    "exposition",
    "conjectures",
})
_LEAN_DECL_MODIFIERS = frozenset({
    "public", "private", "protected", "noncomputable",
    "partial", "unsafe", "meta", "local", "scoped", "nonrec",
})
_COROLLARY_ATTR_ITEM_RE = re.compile(
    r"^(?:(?:local|scoped(?:\[[^\]]*\])?)\s+)?megatheorem_corollary(?:\s|$)"
)
_QUAL_NAME_RE = r"(?:«[^»\r\n]+»|[^\s.«»]+)(?:\.(?:«[^»\r\n]+»|[^\s.«»]+))*"
_SCOPE_OR_ATTR_HEAD_RE = re.compile(
    r"^[ \t]{0,4}(?:"
    rf"namespace[ \t]+(?P<ns>{_QUAL_NAME_RE})[ \t]*\r?$"
    rf"|(?:@\[[^\]\n]*\][ \t]*)*(?:(?:public|private|noncomputable|meta)[ \t]+)*section"
    rf"(?:[ \t]+(?P<sec>{_QUAL_NAME_RE}))?[ \t]*\r?$"
    r"|(?:(?:public|private|noncomputable|meta)[ \t]+)*mutual[ \t]*\r?$"
    rf"|end(?:[ \t]+(?P<end>{_QUAL_NAME_RE}))?[ \t]*\r?$"
    r"|(?P<attr_kw>(?:(?:local|scoped(?:\[[^\]]*\])?)[ \t]+)?attribute[ \t]*\[)"
    r")",
    re.MULTILINE,
)
_ATTR_TARGET_RE = re.compile(
    r"(?:«[^»\r\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'\u00a0-\uffff]*)"
    r"(?:\.(?:«[^»\r\n]+»|[A-Za-z0-9_'\u00a0-\uffff]+))*"
)
OPENALEX_ID_RE = re.compile(r"^W[1-9]\d{3,14}$")
ZBMATH_RE = re.compile(r"^(?:\d{4}\.\d{5}|\d{7,8})$")
MR_RE = re.compile(r"^(?:MR)?\d{4,10}$")
DOI_RE = re.compile(r"^10\.\d{4,9}/[^\s\"'`]+$")
_DOI_URI_RE = re.compile(r"^https?://(?:dx\.)?doi\.org/(.+)$", re.IGNORECASE)
_BIB_FIELD_HEAD_RE = re.compile(r"\s*,?\s*([A-Za-z0-9_-]+)\s*=\s*")
_TEX_ACCENT_RE = re.compile(
    r"\\(?:[`'^\"~=.]\s*\{?\s*|[uvHtcdbkr](?:\s*\{\s*|\s+))\\?([A-Za-z])\}?"
)
_TEX_LETTER_MACROS = (
    (re.compile(r"\\ss\b"), "ss"),
    (re.compile(r"\\ae\b"), "ae"),
    (re.compile(r"\\AE\b"), "AE"),
    (re.compile(r"\\oe\b"), "oe"),
    (re.compile(r"\\OE\b"), "OE"),
    (re.compile(r"\\aa\b"), "a"),
    (re.compile(r"\\AA\b"), "A"),
    (re.compile(r"\\dj\b"), "d"),
    (re.compile(r"\\DJ\b"), "D"),
    (re.compile(r"\\l\b"), "l"),
    (re.compile(r"\\L\b"), "L"),
    (re.compile(r"\\o\b"), "o"),
    (re.compile(r"\\O\b"), "O"),
)
_FOLD_TRANS = str.maketrans({
    "ß": "ss", "ø": "o", "Ø": "O", "ł": "l", "Ł": "L",
    "ı": "i", "İ": "I", "đ": "d", "Đ": "D", "ð": "d", "Ð": "D",
    "æ": "ae", "Æ": "AE", "œ": "oe", "Œ": "OE",
})


@dataclasses.dataclass(frozen=True)
class GateError:
  gate: str
  location: str
  message: str

  def __str__(self) -> str:
    return f"[{self.gate}] {self.location}: {self.message}"


def detex(s: str) -> str:
  """Strips common LaTeX accents, macros, braces, and math delimiters."""
  s = _TEX_ACCENT_RE.sub(r"\1", re.sub(r"\\([&%$#_])", r"\1", s))
  for pat, repl in _TEX_LETTER_MACROS:
    s = pat.sub(repl, s)
  s = re.sub(r"\\[A-Za-z]+\s*", " ", s)
  return re.sub(r"\s+", " ", s.translate(str.maketrans("", "", "{}$"))).strip()


def _scan_braced(text: str, pos: int) -> int:
  depth, n = 1, len(text)
  while pos < n and depth:
    depth += (text[pos] == "{") - (text[pos] == "}")
    pos += 1
  return pos


def parse_mathlib_bib(bib_path: Path) -> dict[str, dict[str, Any]]:
  """Parses Mathlib `references.bib` into `{bibkey: {"title": str, "year": int | None}}`."""
  if not bib_path.is_file():
    return {}
  text = bib_path.read_text(encoding="utf-8", errors="replace")
  entries: dict[str, dict[str, Any]] = {}
  for m in re.finditer(r"@[A-Za-z]+\s*\{\s*([^,\s]+)\s*,", text):
    end = _scan_braced(text, m.end())
    body, j = text[m.end() : end - 1], 0
    fields: dict[str, str] = {}
    while fm := _BIB_FIELD_HEAD_RE.match(body, j):
      fk, j = fm.group(1).lower(), fm.end()
      if j < len(body) and body[j] == "{":
        k = _scan_braced(body, j + 1)
        raw_val, j = body[j + 1 : k - 1], k
      elif j < len(body) and body[j] == '"':
        end_q, depth = j + 1, 0
        while end_q < len(body):
          ch = body[end_q]
          if ch == "\\":
            end_q += min(2, len(body) - end_q)
            continue
          if ch == '"' and depth == 0:
            break
          depth += (ch == "{") - (ch == "}")
          end_q += 1
        raw_val, j = body[j + 1 : end_q], end_q + 1
      else:
        c = body.find(",", j)
        comma = len(body) if c < 0 else c
        raw_val, j = body[j:comma].strip(), comma
      fields[fk] = detex(raw_val)
    if "title" in fields:
      ym = re.search(r"\b(1[5-9]\d\d|20\d\d)\b", fields.get("year", ""))
      entries[m.group(1).strip()] = {"title": fields["title"], "year": int(ym.group(1)) if ym else None}
  return entries


def _fold_title(s: str) -> str:
  s = (detex(s) if ("\\" in s or "{" in s) else s).translate(_FOLD_TRANS)
  return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))


def _titles_compatible(claimed: str, canonical: str) -> bool:
  tokens = lambda s: {w for w in re.sub(r"[^a-z0-9]+", " ", _fold_title(s).lower()).split() if len(w) >= 3}
  t_claim, t_canon = tokens(claimed), tokens(canonical)
  if not t_claim and not t_canon:
    a, b = re.sub(r"\s+", "", _fold_title(claimed)), re.sub(r"\s+", "", _fold_title(canonical))
    return bool(a) and a == b
  if not t_claim or not t_canon:
    return False
  return len(t_claim & t_canon) / min(len(t_claim), len(t_canon)) >= 0.6


def _extract_csl_years(citation: dict[str, Any]) -> list[int]:
  years: list[int] = []
  for field in ("issued", "original-date"):
    val = citation.get(field)
    dp = val.get("date-parts") if isinstance(val, dict) else None
    if (
        isinstance(dp, list) and dp and isinstance(dp[0], list) and dp[0]
        and isinstance(dp[0][0], int) and dp[0][0] not in years
    ):
      years.append(dp[0][0])
  return years


def isbn_valid(raw: str) -> bool:
  """Validates ISBN-10 (mod 11, trailing `X` = 10) or ISBN-13 (mod 10, weights 1/3)."""
  d = re.sub(r"[^0-9Xx]", "", raw or "").upper()
  if len(d) == 10 and re.fullmatch(r"\d{9}[\dX]", d):
    return sum((10 - i) * (10 if c == "X" else int(c)) for i, c in enumerate(d)) % 11 == 0
  if len(d) == 13 and d.isdigit() and d.startswith(("978", "979")):
    return sum(int(c) * (1 if i % 2 == 0 else 3) for i, c in enumerate(d)) % 10 == 0
  return False


def _subject_isbns(s_end: dict[str, Any]) -> list[str]:
  out = [
      p
      for raw in ((s_end.get("citation") or {}).get("ISBN"), (s_end.get("identifiers") or {}).get("isbn"))
      if isinstance(raw, str) and raw.strip()
      for p in re.split(r"[;,]\s*|\s+(?=97[89])", raw.strip())
      if p.strip()
  ]
  if (uri := s_end.get("uri") or "").lower().startswith("urn:isbn:"):
    out.append(uri[9:])
  return out


def git_sparse_skipped_paths(repo_root: Path, rel_paths: Sequence[str]) -> list[str]:
  """Returns the subset of `rel_paths` marked skip-worktree (`S`/`s`) in git's index."""
  if not rel_paths:
    return []
  git_env = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
  uniq = sorted(set(rel_paths))
  wanted = set(uniq)
  cmd = (
      ["git", "--literal-pathspecs", "ls-files", "-v", "-z", "--", *uniq]
      if len(uniq) <= 400
      else ["git", "ls-files", "-v", "-z"]
  )
  proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, env=git_env, check=False)
  if proc.returncode != 0:
    return []
  skipped = {
      rec[2:]
      for rec in proc.stdout.decode("utf-8", "replace").split("\0")
      if len(rec) >= 3 and rec[0] in ("S", "s") and rec[1] == " " and rec[2:] in wanted
  }
  return [p for p in uniq if p in skipped]


def _validate_object_uri(
    uri: str,
    rec_path: Path,
    *,
    repo_root: Path,
    annotations_dir: Path,
    require_http: bool,
) -> str | None:
  """Validates `object[].uri`, rejecting non-HTTP(S) schemes, bare paths, and `..` traversal."""
  raw = uri.strip()
  if not raw:
    return "must specify a non-empty URI"
  parsed = urllib_parse.urlsplit(raw)
  if parsed.scheme:
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
      return f"disallowed non-HTTP(S) URI {raw!r}"
    if any(seg == ".." for seg in re.split(r"[/\\]", urllib_parse.unquote(parsed.path))):
      return f"URI {raw!r} must not contain '..' path traversal"
    return None
  if require_http:
    return f"must use an HTTP(S) URI matching `_defaults.json`, got {raw!r}"
  # Relative repo-root references (`..`, `../..`, ...) per `literature-links` are permitted
  # only when `_defaults.json` is not HTTP(S) and the target stays inside the repo root.
  norm = raw.rstrip("/")
  segs = norm.split("/") if norm else []
  if segs and all(s == ".." for s in segs):
    try:
      target = (rec_path.parent / raw).resolve()
    except (OSError, ValueError):
      return f"invalid relative URI {raw!r}"
    if target.is_relative_to(repo_root) or target.is_relative_to(annotations_dir.parent):
      return None
    return f"relative URI {raw!r} escapes repository root"
  return f"disallowed non-HTTP(S) URI {raw!r}"


def _find_matching_bracket_open(text: str, close_idx: int) -> int | None:
  """Given `text[close_idx] == ']'`, returns the index of its matching `[` or `None`."""
  depth = 1
  i = close_idx - 1
  while i >= 0 and depth > 0:
    ch = text[i]
    if ch == "]":
      depth += 1
    elif ch == "[":
      depth -= 1
      if depth == 0:
        return i
    i -= 1
  return None


def _find_matching_bracket_close(text: str, open_idx: int) -> int | None:
  """Given `text[open_idx] == '['`, returns the index of its matching `]` or `None`."""
  depth = 1
  i = open_idx + 1
  n = len(text)
  while i < n and depth > 0:
    ch = text[i]
    if ch == "[":
      depth += 1
    elif ch == "]":
      depth -= 1
      if depth == 0:
        return i
    i += 1
  return None


def _attr_list_has_corollary(attr_body: str) -> bool:
  """Returns True iff a depth-0 comma-separated item in `attr_body` is `megatheorem_corollary`."""
  if "megatheorem_corollary" not in attr_body:
    return False
  depth = 0
  start = 0
  for i, ch in enumerate(attr_body):
    if ch in "([{":
      depth += 1
    elif ch in ")]}":
      depth = max(0, depth - 1)
    elif ch == "," and depth == 0:
      if _COROLLARY_ATTR_ITEM_RE.match(attr_body[start:i].strip()):
        return True
      start = i + 1
  return bool(_COROLLARY_ATTR_ITEM_RE.match(attr_body[start:].strip()))


def _prefix_has_corollary_attr(masked: str, line_start: int, line_end: int) -> bool:
  """Returns True if `@[...megatheorem_corollary...]` attaches to the decl on `masked[line_start:line_end]`."""
  cmd_m = lean_source.COMMAND_RE.match(masked, line_start)
  if cmd_m and cmd_m.group("kind") is not None and cmd_m.start("kind") <= line_end:
    pos = cmd_m.start("kind")
  else:
    pos = line_start

  while pos > 0:
    while pos > 0 and masked[pos - 1] in " \t\r\n":
      pos -= 1
    if pos == 0:
      break
    if masked[pos - 1] == "]":
      open_idx = _find_matching_bracket_open(masked, pos - 1)
      if open_idx is None:
        break
      if open_idx > 0 and masked[open_idx - 1] == "@":
        if _attr_list_has_corollary(masked[open_idx + 1 : pos - 1]):
          return True
        pos = open_idx - 1
        continue
      # Handle `scoped[Namespace]` modifier attached before the declaration.
      if (
          open_idx >= 6
          and masked[open_idx - 6 : open_idx] == "scoped"
          and (open_idx == 6 or masked[open_idx - 7] in " \t\r\n")
      ):
        pos = open_idx - 6
        continue
      break
    tok_end = pos
    while pos > 0 and (masked[pos - 1].isalnum() or masked[pos - 1] in "_'"):
      pos -= 1
    tok = masked[pos:tok_end]
    if tok in _LEAN_DECL_MODIFIERS and (pos == 0 or masked[pos - 1] in " \t\r\n"):
      continue
    break
  return False


def extract_megatheorem_corollaries(
    src: str,
    decls: Sequence[tuple[str, str, int]],
) -> set[str]:
  """Extracts normalized FQNs of declarations tagged with `@[megatheorem_corollary]`."""
  if "megatheorem_corollary" not in src or not decls:
    return set()
  masked = lean_source.strip_comments_and_strings(src)
  if "megatheorem_corollary" not in masked:
    return set()

  line_starts = [0]
  for m in re.finditer("\n", masked):
    line_starts.append(m.end())
  text_len = len(masked)

  cor_fqns: set[str] = set()
  all_fqns = {lean_source.normalize_fqn(fqn) for _, fqn, _ in decls}
  for _, fqn, ln in decls:
    if 1 <= ln <= len(line_starts):
      l_start = line_starts[ln - 1]
      l_end = line_starts[ln] - 1 if ln < len(line_starts) else text_len
      if _prefix_has_corollary_attr(masked, l_start, l_end):
        cor_fqns.add(lean_source.normalize_fqn(fqn))

  if "attribute" in masked:
    scopes: list[tuple[str, list[str], bool]] = []
    ns_segs: list[str] = []
    for m in _SCOPE_OR_ATTR_HEAD_RE.finditer(masked):
      if (ns_name := m.group("ns")) is not None:
        segs = lean_source.split_lean_name(ns_name)
        if segs == ["_root_"]:
          scopes.append(("ns_root", [], True))
          ns_segs.clear()
        elif segs:
          segs = segs[1:] if segs[0] == "_root_" else segs
          scopes.append(("ns", segs, True))
          ns_segs.extend(segs)
      elif m.group("attr_kw") is not None:
        open_idx = m.end("attr_kw") - 1
        close_idx = _find_matching_bracket_close(masked, open_idx)
        if close_idx is None:
          continue
        if not _attr_list_has_corollary(masked[open_idx + 1 : close_idx]):
          continue
        # Gather targets on the rest of this line (and indented continuation lines if blank).
        nl = masked.find("\n", close_idx + 1)
        tail = masked[close_idx + 1 : (text_len if nl < 0 else nl)]
        if not tail.strip() and nl >= 0:
          nl2 = masked.find("\n", nl + 1)
          cont = masked[nl + 1 : (text_len if nl2 < 0 else nl2)]
          if cont.startswith((" ", "\t")):
            tail = cont
        for tm in _ATTR_TARGET_RE.finditer(tail):
          t_segs = lean_source.split_lean_name(tm.group(0))
          if not t_segs:
            continue
          if t_segs[0] == "_root_":
            cand = lean_source.normalize_fqn(".".join(t_segs[1:]))
            if cand in all_fqns:
              cor_fqns.add(cand)
            continue
          for k in range(len(ns_segs), -1, -1):
            cand = lean_source.normalize_fqn(".".join([*ns_segs[:k], *t_segs]))
            if cand in all_fqns:
              cor_fqns.add(cand)
              break
      elif m.group(0).lstrip().startswith("end"):
        lean_source.pop_scope_end(scopes, ns_segs, m.group("end"))
      elif "section" in m.group(0):
        sraw = m.group("sec") or ""
        scopes.append(("sec", lean_source.split_lean_name(sraw) if sraw else [], True))
      else:
        scopes.append(("mut", [], True))

  return cor_fqns


def git_resolve_commit(repo_root: Path, rev: str) -> str | None:
  """Resolves `rev` to a canonical commit SHA in `repo_root`, or `None` if invalid."""
  if not rev or rev.startswith("-"):
    return None
  git_env = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
  proc = subprocess.run(
      ["git", "rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}"],
      cwd=repo_root, capture_output=True, env=git_env, check=False,
  )
  if proc.returncode != 0:
    return None
  sha = proc.stdout.decode("utf-8", "replace").strip()
  return sha if re.fullmatch(r"[0-9a-fA-F]{40,64}", sha) else None


def git_read_blobs(
    repo_root: Path,
    rel_paths: list[str],
    *,
    rev: str = "HEAD",
    allow_lazy_fetch: bool = False,
) -> dict[str, str]:
  """Reads `<rev>:<rel_path>` blobs via batched `git cat-file --batch`."""
  if not rel_paths or not rev or rev.startswith("-"):
    return {}
  # `GIT_NO_LAZY_FETCH` (git >= 2.45) is ignored by older git, unlike `--no-lazy-fetch`.
  git_env = dict(os.environ) if allow_lazy_fetch else {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
  sha_of: dict[str, str] = {}
  uniq = sorted({p for p in rel_paths if p and not p.startswith("/") and ".." not in Path(p).parts})
  for i in range(0, len(uniq), 400):
    proc = subprocess.run(
        ["git", "--literal-pathspecs", "ls-tree", "-z", rev, "--", *uniq[i : i + 400]],
        cwd=repo_root, capture_output=True, env=git_env, check=False,
    )
    if proc.returncode != 0:
      print(f"git ls-tree failed ({proc.returncode}): "
            f"{proc.stderr.decode('utf-8', 'replace').strip()}", file=sys.stderr)
      continue
    for rec in proc.stdout.decode("utf-8", "replace").split("\0"):
      meta, sep, path = rec.partition("\t")
      if sep and len(parts := meta.split()) == 3 and parts[1] == "blob":
        sha_of[path] = parts[2]
  if not sha_of:
    return {}
  shas = sorted(set(sha_of.values()))
  proc = subprocess.run(
      ["git", "cat-file", "--batch"],
      cwd=repo_root, input=("\n".join(shas) + "\n").encode(),
      capture_output=True, env=git_env, check=False,
  )
  data, pos, blobs = proc.stdout, 0, {}
  for _ in shas:
    if (nl := data.find(b"\n", pos)) < 0:
      break
    hdr = data[pos:nl].decode("utf-8", "replace").split()
    pos = nl + 1
    if len(hdr) == 3 and hdr[1] == "blob" and hdr[2].isdigit():
      size = int(hdr[2])
      blobs[hdr[0]] = data[pos : pos + size].decode("utf-8", "replace")
      pos += size + 1
  return {path: blobs[sha] for path, sha in sha_of.items() if sha in blobs}


def _subject_fingerprint(s_end: dict[str, Any]) -> tuple[str, str, str]:
  cit = s_end.get("citation") or {}
  return (
      str(s_end.get("uri") or "").strip(),
      str(cit.get("title") or "").strip(),
      str(cit.get("id") or "").strip(),
  )


def _ratchet_key(
    kind: str,
    rel_file: str,
    targets: Sequence[str],
    role: str,
    subj_fp: tuple[str, str, str],
) -> tuple[str, str, tuple[str, ...], str, tuple[str, str, str]]:
  return (kind, rel_file, tuple(sorted(set(targets))), role, subj_fp)


def _covering_defaults_rels(rel_ann: str, rel_ann_root: str) -> list[str]:
  """Returns repo-relative `_defaults.json` paths covering `rel_ann`, outermost first."""
  p = Path(rel_ann).parent
  root_p = Path(rel_ann_root)
  chain: list[str] = []
  cur = p
  while True:
    chain.append((cur / discovery.DEFAULTS).as_posix())
    if cur == root_p or cur == cur.parent:
      break
    try:
      cur.relative_to(root_p)
    except ValueError:
      break
    cur = cur.parent
  chain.reverse()
  return chain


def _baseline_ratchet_counts_from_git(
    repo_root: Path,
    annotations_dir: Path,
    diff_base_sha: str,
    rel_ann_files: Sequence[str],
) -> Counter[tuple[str, str, tuple[str, ...], str, tuple[str, str, str]]]:
  """Computes pre-existing ratcheted violation counts for `rel_ann_files` at `diff_base_sha`."""
  counts: Counter[tuple[str, str, tuple[str, ...], str, tuple[str, str, str]]] = Counter()
  in_repo_files = [p for p in rel_ann_files if p and not p.startswith("/")]
  if not in_repo_files:
    return counts

  try:
    rel_ann_root = annotations_dir.resolve().relative_to(repo_root.resolve()).as_posix()
  except ValueError:
    rel_ann_root = "annotations"

  defaults_needed = sorted({
      d for rf in in_repo_files for d in _covering_defaults_rels(rf, rel_ann_root)
  })
  blobs = git_read_blobs(
      repo_root, [*in_repo_files, *defaults_needed], rev=diff_base_sha, allow_lazy_fetch=True
  )
  ann_blobs = {rf: blobs[rf] for rf in in_repo_files if rf in blobs}
  if not ann_blobs:
    return counts

  parsed_defaults: dict[str, dict[str, Any]] = {}
  for d_rel in defaults_needed:
    if d_rel in blobs:
      try:
        doc = json.loads(blobs[d_rel])
        if isinstance(doc, dict):
          parsed_defaults[d_rel] = doc
      except ValueError:
        pass

  merged_defaults_cache: dict[str, dict[str, Any]] = {}

  def apply_base_defaults(rel_ann: str, rec: dict[str, Any]) -> dict[str, Any]:
    parent_key = Path(rel_ann).parent.as_posix()
    if parent_key not in merged_defaults_cache:
      merged: dict[str, Any] = {}
      ann_parent = Path(rel_ann).parent
      for d_rel in _covering_defaults_rels(rel_ann, rel_ann_root):
        if d_doc := parsed_defaults.get(d_rel):
          depth = len(ann_parent.relative_to(Path(d_rel).parent).parts)
          merged = companion.merge(
              merged,
              companion.rebase(d_doc, "../" * depth + discovery.DEFAULTS),
              defaults=True,
          )
      merged_defaults_cache[parent_key] = merged
    base_d = merged_defaults_cache[parent_key]
    return companion.merge(base_d, rec) if base_d else rec

  parsed_rows: list[tuple[str, dict[str, Any]]] = []
  needed_lean_rels: set[str] = set()
  for rel_ann, text in ann_blobs.items():
    if rel_ann.lower().endswith((".jsonl", ".ndjson")):
      raw_lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    else:
      raw_lines = [text]
    for raw in raw_lines:
      if not raw.strip(" \t"):
        continue
      try:
        rec = json.loads(raw)
      except ValueError:
        continue
      if not isinstance(rec, dict):
        continue
      rec = apply_base_defaults(rel_ann, rec)
      parsed_rows.append((rel_ann, rec))
      for o_end in rec.get("object") or ():
        if isinstance(o_end, dict) and isinstance(mod := (o_end.get("location") or {}).get("module"), str):
          if segs := lean_source.split_lean_name(mod):
            needed_lean_rels.add("/".join(segs) + ".lean")

  lean_blobs = git_read_blobs(
      repo_root, sorted(needed_lean_rels), rev=diff_base_sha, allow_lazy_fetch=True
  )
  base_cor_cache: dict[str, set[str]] = {}

  def base_corollaries(mod_name: str) -> set[str]:
    if mod_name not in base_cor_cache:
      segs = lean_source.split_lean_name(mod_name)
      rel = "/".join(segs) + ".lean" if segs else ""
      src = lean_blobs.get(rel)
      if src is None or "megatheorem_corollary" not in src:
        base_cor_cache[mod_name] = set()
      else:
        decls = lean_source.scan_public_declarations(src)
        base_cor_cache[mod_name] = extract_megatheorem_corollaries(src, decls)
    return base_cor_cache[mod_name]

  for rel_ann, rec in parsed_rows:
    cor_targets: list[str] = []
    all_targets: list[str] = []
    for o_end in rec.get("object") or ():
      if not isinstance(o_end, dict):
        continue
      o_loc = o_end.get("location") or {}
      mod_name = o_loc.get("module")
      if not isinstance(mod_name, str) or not mod_name:
        continue
      decl_name = o_loc.get("declaration")
      if isinstance(decl_name, str) and decl_name:
        norm_decl = lean_source.normalize_fqn(decl_name)
        target_id = f"{mod_name}:{norm_decl}"
        all_targets.append(target_id)
        if norm_decl in base_corollaries(mod_name):
          cor_targets.append(target_id)
      else:
        all_targets.append(mod_name)
    for s_end in rec.get("subject") or ():
      if not isinstance(s_end, dict):
        continue
      role = str(s_end.get("role") or "").strip()
      if role in PROVENANCE_ROLES:
        continue
      subj_fp = _subject_fingerprint(s_end)
      if cor_targets and role == "proves":
        for cor_target in sorted(set(cor_targets)):
          counts[_ratchet_key("corollary_proves", rel_ann, [cor_target], role, subj_fp)] += 1
      if role not in CANONICAL_EXTERNAL_ROLES:
        counts[_ratchet_key("non_canonical_role", rel_ann, all_targets, role, subj_fp)] += 1
  return counts


def _load_baseline_file(
    baseline_path: Path,
) -> Counter[tuple[str, str, tuple[str, ...], str, tuple[str, str, str]]]:
  """Loads a JSON baseline of ratcheted violation keys `{entries: [[kind, file, targets, role, subj], ...]}`."""
  raw = json.loads(baseline_path.read_text(encoding="utf-8"))
  entries = raw.get("entries", raw) if isinstance(raw, dict) else raw
  counts: Counter[tuple[str, str, tuple[str, ...], str, tuple[str, str, str]]] = Counter()
  if not isinstance(entries, list):
    raise ValueError("baseline JSON must be a list or an object containing an 'entries' list")
  for item in entries:
    if not isinstance(item, list) or len(item) != 5:
      raise ValueError(f"invalid baseline entry {item!r}; expected 5-element list")
    kind, rel_file, targets, role, subj = item
    if not (isinstance(targets, list) and isinstance(subj, list) and len(subj) == 3):
      raise ValueError(f"invalid baseline entry shape: {item!r}")
    key = _ratchet_key(
        str(kind),
        str(rel_file),
        [str(t) for t in targets],
        str(role),
        (str(subj[0]), str(subj[1]), str(subj[2])),
    )
    counts[key] += 1
  return counts


def check_annotations(
    repo_root: Path,
    annotations_dir: Path,
    *,
    files: Sequence[Path] | None = None,
    mathlib_bib_path: Path | None = None,
    require_authorities: bool = False,
    diff_base: str = "",
    baseline_path: Path | None = None,
    strict_roles: bool = False,
) -> tuple[list[GateError], dict[str, int]]:
  """Runs all 3 deterministic gates (`SCHEMA`, `LEAN_DECL`, `AUTHORITY`) on `annotations_dir`."""
  if files is not None:
    targets = [str(Path(f)) for f in files]
    if not targets:
      col = discovery.Collection()
    else:
      col = discovery.collect(targets, root=str(annotations_dir))
      if all(Path(t).name == discovery.DEFAULTS for t in targets):
        col.problems = [p for p in col.problems if p.code != "NO_ANNOTATIONS"]
  else:
    col = discovery.collect([str(annotations_dir)], root=str(annotations_dir))
  errors = [GateError("SCHEMA", p.path, f"{p.code}: {p.message}") for p in col.problems]

  def err(gate: str, loc: str, msg: str) -> None:
    errors.append(GateError(gate, loc, msg))

  resolved_repo_root = repo_root.resolve()
  resolved_annotations_dir = annotations_dir.resolve()
  use_diff_ratchet = bool(diff_base) and not strict_roles
  diff_base_sha: str | None = None
  if use_diff_ratchet:
    diff_base_sha = git_resolve_commit(resolved_repo_root, diff_base)
    if diff_base_sha is None:
      err("SCHEMA", str(resolved_annotations_dir), f"invalid --diff-base revision {diff_base!r}")
      use_diff_ratchet = False

  baseline_counts: Counter[tuple[str, str, tuple[str, ...], str, tuple[str, str, str]]] = Counter()
  use_baseline_file = baseline_path is not None and not strict_roles
  if use_baseline_file and baseline_path is not None:
    try:
      baseline_counts.update(_load_baseline_file(baseline_path))
    except (OSError, ValueError) as exc:
      err("SCHEMA", str(baseline_path), f"failed to load --baseline: {exc}")
      use_baseline_file = False

  require_http_object_uri = False
  defaults_path = resolved_annotations_dir / discovery.DEFAULTS
  if defaults_path.is_file():
    try:
      defaults_doc = json.loads(defaults_path.read_text(encoding="utf-8"))
      if isinstance(defaults_doc, dict) and isinstance(defaults_doc.get("object"), dict):
        uri_val = defaults_doc["object"].get("uri")
        if isinstance(uri_val, str) and uri_val.strip().lower().startswith(("http://", "https://")):
          require_http_object_uri = True
    except (OSError, UnicodeError, ValueError):
      pass

  missing_rels = [
      rel
      for rec in col.records
      for o_end in rec.annotation.get("object", [])
      if isinstance(mod := (o_end.get("location") or {}).get("module"), str)
      and (segs := lean_source.split_lean_name(mod))
      and not (repo_root / (rel := "/".join(segs) + ".lean")).is_file()
  ]
  sparse_missing = git_sparse_skipped_paths(repo_root, missing_rels)
  git_blobs = git_read_blobs(repo_root, sparse_missing)
  lean_cache: dict[str, tuple[int, set[str], set[str], set[str]] | None] = {}

  def load_module(mod_name: str) -> tuple[int, set[str], set[str], set[str]] | None:
    if mod_name not in lean_cache:
      segs = lean_source.split_lean_name(mod_name)
      rel = "/".join(segs) + ".lean" if segs else ""
      src = (
          disk.read_text(encoding="utf-8", errors="replace")
          if rel and (disk := repo_root / rel).is_file()
          else git_blobs.get(rel)
      )
      if src is None:
        lean_cache[mod_name] = None
      else:
        decls = lean_source.scan_public_declarations(src)
        lean_cache[mod_name] = (
            len(src.splitlines()),
            {lean_source.normalize_fqn(fqn) for _, fqn, _ in decls},
            {lean_source.normalize_fqn(fqn) for kind, fqn, _ in decls if kind in ("megatheorem", "axiom")},
            extract_megatheorem_corollaries(src, decls),
        )
    return lean_cache[mod_name]

  bib_path = mathlib_bib_path or (repo_root / ".lake/packages/mathlib/docs/references.bib")
  has_bib = bib_path.is_file()
  mathlib_bib = parse_mathlib_bib(bib_path) if has_bib else {}

  stats = {
      "files": len(col.files), "annotations": len(col.records),
      "external_citations": 0, "provenance_links": 0, "decl_links": 0, "module_links": 0,
      "skipped_authority_checks": 0, "openalex_checked": 0,
      "mathlib_bib_verified": 0, "registry_verified": 0,
      "ratcheted_legacy": 0,
  }

  def _rel_rec_path(p: Path) -> str:
    try:
      return p.resolve().relative_to(resolved_repo_root).as_posix()
    except ValueError:
      return p.as_posix()

  ratcheted_candidates: list[
      tuple[str, str, str, tuple[str, str, tuple[str, ...], str, tuple[str, str, str]]]
  ] = []

  for rec in col.records:
    loc_tag = f"{rec.path}:{rec.line}" if rec.line is not None else str(rec.path)
    rel_rec = _rel_rec_path(Path(rec.path))
    ann = rec.annotation

    linked_megatheorems: list[str] = []
    linked_corollaries: list[tuple[str, str]] = []
    all_obj_targets: list[str] = []
    objects = ann.get("object")
    if not isinstance(objects, list) or not objects:
      err("LEAN_DECL", loc_tag, "annotation must specify at least one lean object end")
    for o_idx, o_end in enumerate(objects if isinstance(objects, list) else ()):
      if o_end.get("type") != "lean":
        err("LEAN_DECL", loc_tag, f"object[{o_idx}] has non-lean type {o_end.get('type')!r}")
        continue
      if uri_err := _validate_object_uri(
          str(o_end.get("uri") or ""),
          Path(rec.path),
          repo_root=resolved_repo_root,
          annotations_dir=resolved_annotations_dir,
          require_http=require_http_object_uri,
      ):
        err("LEAN_DECL", loc_tag, f"object[{o_idx}].uri {uri_err}")
      o_loc = o_end.get("location") or {}
      if not (mod_name := o_loc.get("module")):
        err("LEAN_DECL", loc_tag, f"object[{o_idx}] must specify location.module")
        continue
      if (loaded := load_module(mod_name)) is None:
        err("LEAN_DECL", loc_tag, f"module '{mod_name}' not found on disk or in git")
        continue
      n_lines, fqns, mega_fqns, cor_fqns = loaded
      if decl_name := o_loc.get("declaration"):
        stats["decl_links"] += 1
        norm_decl = lean_source.normalize_fqn(decl_name)
        all_obj_targets.append(f"{mod_name}:{norm_decl}")
        if norm_decl not in fqns:
          err(
              "LEAN_DECL", loc_tag,
              f"declaration '{decl_name}' not found among public declarations of '{mod_name}'",
          )
        else:
          if norm_decl in mega_fqns:
            linked_megatheorems.append(decl_name)
          if norm_decl in cor_fqns:
            linked_corollaries.append((decl_name, f"{mod_name}:{norm_decl}"))
      else:
        stats["module_links"] += 1
        all_obj_targets.append(mod_name)
      if isinstance(lines := o_loc.get("lines"), list) and lines and max(lines) > n_lines:
        err("LEAN_DECL", loc_tag, f"location.lines {lines} exceeds {n_lines} lines in '{mod_name}'")

    for s_idx, s_end in enumerate(ann.get("subject", [])):
      idents = s_end.get("identifiers") or {}
      cit = s_end.get("citation") or {}
      uri = s_end.get("uri") or ""
      role = str(s_end.get("role") or "").strip()

      if role in PROVENANCE_ROLES:
        stats["provenance_links"] += 1
        if s_end.get("type") != "latex":
          err("AUTHORITY", loc_tag, f"provenance link subject[{s_idx}] must have type 'latex'")
        else:
          try:
            tex_path = (Path(rec.path).parent / uri).resolve()
          except (OSError, ValueError):
            err("AUTHORITY", loc_tag, f"provenance latex file '{uri}' is not a valid path")
          else:
            if not tex_path.is_relative_to(resolved_repo_root):
              err("AUTHORITY", loc_tag, f"provenance latex file '{uri}' escapes repo root")
            elif not tex_path.is_file():
              err("AUTHORITY", loc_tag, f"provenance latex file '{uri}' ({uri.lstrip('./')}) does not exist")
        continue

      subj_fp = _subject_fingerprint(s_end)
      if linked_megatheorems and role == "proves":
        err(
            "LEAN_DECL", loc_tag,
            f"subject[{s_idx}] uses role 'proves' for unproved megatheorem/axiom "
            f"{linked_megatheorems!r}; use 'states' or 'exposition'",
        )
      elif linked_corollaries and role == "proves":
        seen_cor_targets: set[str] = set()
        for decl_label, cor_target in linked_corollaries:
          if cor_target in seen_cor_targets:
            continue
          seen_cor_targets.add(cor_target)
          ratcheted_candidates.append((
              "LEAN_DECL",
              loc_tag,
              f"subject[{s_idx}] uses role 'proves' for unproved @[megatheorem_corollary] "
              f"'{decl_label}'; use 'states' or 'exposition'",
              _ratchet_key("corollary_proves", rel_rec, [cor_target], role, subj_fp),
          ))

      if role not in CANONICAL_EXTERNAL_ROLES:
        ratcheted_candidates.append((
            "AUTHORITY",
            loc_tag,
            f"subject[{s_idx}] uses non-canonical role {role!r}; "
            f"expected one of {sorted(CANONICAL_EXTERNAL_ROLES)}",
            _ratchet_key("non_canonical_role", rel_rec, all_obj_targets, role, subj_fp),
        ))

      stats["external_citations"] += 1
      if not cit.get("title"):
        err("AUTHORITY", loc_tag, f"external literature subject[{s_idx}] must include CSL-JSON citation.title")
        continue

      n_before = len(errors)
      subj_isbns = _subject_isbns(s_end)
      for raw_isbn in subj_isbns:
        if not isbn_valid(raw_isbn):
          err("AUTHORITY", loc_tag, f"subject[{s_idx}] ISBN '{raw_isbn}' fails ISBN-10/13 checksum")

      seen_dois: list[tuple[str, str]] = []
      for field_lbl, raw_doi in (
          ("identifiers.doi", idents.get("doi")),
          ("citation.DOI", cit.get("DOI")),
      ):
        if raw_doi not in (None, ""):
          doi_s = str(raw_doi).strip()
          if not DOI_RE.fullmatch(doi_s):
            err(
                "AUTHORITY", loc_tag,
                f"subject[{s_idx}] invalid {field_lbl} '{doi_s}' (expected canonical 10.<registrant>/<suffix>)",
            )
          else:
            seen_dois.append((field_lbl, doi_s))
      if m_doi_uri := _DOI_URI_RE.match(uri.strip()):
        uri_doi = urllib_parse.unquote(m_doi_uri.group(1)).strip()
        if not DOI_RE.fullmatch(uri_doi):
          err(
              "AUTHORITY", loc_tag,
              f"subject[{s_idx}] invalid DOI URI '{uri}' (expected https://doi.org/10.<registrant>/<suffix>)",
          )
        else:
          seen_dois.append(("uri", uri_doi))
      if len(seen_dois) >= 2:
        norm_dois = {d.lower() for _, d in seen_dois}
        if len(norm_dois) > 1:
          detail = ", ".join(f"{k}={v!r}" for k, v in seen_dois)
          err("AUTHORITY", loc_tag, f"subject[{s_idx}] inconsistent DOI values ({detail})")

      container_title = str(cit.get("container-title") or "").strip()
      if container_title and " ".join(container_title.casefold().split()) in _CORRUPTED_CONTAINER_TITLES:
        err(
            "AUTHORITY",
            loc_tag,
            f"subject[{s_idx}] corrupted citation.container-title {container_title!r} "
            "(known OpenAlex venue mis-resolution; remove or replace with the verified venue/series)",
        )

      zb_id = str(idents.get("zbmath") or "").strip()
      mr_id = str(idents.get("mr") or "").strip()
      if zb_id and not ZBMATH_RE.fullmatch(zb_id):
        err("AUTHORITY", loc_tag, f"invalid zbMATH identifier syntax '{zb_id}' (expected dddd.ddddd)")
      if mr_id and not MR_RE.fullmatch(mr_id):
        err("AUTHORITY", loc_tag, f"invalid MR identifier syntax '{mr_id}' (expected MR<digits>)")

      oa_id, mb_id = idents.get("openalex"), idents.get("mathlib_bib")
      if oa_id not in (None, ""):
        if not OPENALEX_ID_RE.fullmatch(str(oa_id)):
          err("AUTHORITY", loc_tag, f"invalid OpenAlex ID syntax '{oa_id}' (expected W<digits>)")
        elif len(errors) == n_before:
          stats["openalex_checked"] += 1

      if mb_id:
        if not has_bib:
          if require_authorities:
            err("AUTHORITY", loc_tag, "Mathlib references.bib missing (--require-authorities)")
          else:
            stats["skipped_authority_checks"] += 1
          continue
        if not (mb_entry := mathlib_bib.get(mb_id)):
          err("AUTHORITY", loc_tag, f"mathlib_bib key '{mb_id}' not found in Mathlib references.bib")
          continue
        n_mb = len(errors)
        if not _titles_compatible(cit["title"], mb_entry["title"]):
          err(
              "AUTHORITY", loc_tag,
              f"title mismatch for mathlib_bib '{mb_id}': claimed {cit['title']!r} vs {mb_entry['title']!r}",
          )
        claimed_yrs, mb_yr = _extract_csl_years(cit), mb_entry.get("year")
        if claimed_yrs and mb_yr and not any(abs(cy - int(mb_yr)) <= 2 for cy in claimed_yrs):
          err("AUTHORITY", loc_tag, f"year mismatch for mathlib_bib '{mb_id}': claimed {claimed_yrs} vs {mb_yr}")
        if len(errors) == n_mb:
          stats["mathlib_bib_verified"] += 1
      elif not oa_id:
        if not zb_id and not mr_id:
          err(
              "AUTHORITY", loc_tag,
              f"external subject[{s_idx}] must carry verified identifiers.openalex, "
              "identifiers.mathlib_bib, or registry identifiers.zbmath / identifiers.mr",
          )
        elif cit.get("type") == "book" and not any(map(isbn_valid, subj_isbns)) and not (zb_id and mr_id):
          err(
              "AUTHORITY", loc_tag,
              f"classic monograph subject[{s_idx}] without OpenAlex/Mathlib record needs a "
              "checksum-valid ISBN plus identifiers.zbmath or identifiers.mr (or both zbmath and mr)",
          )
        elif len(errors) == n_before:
          stats["registry_verified"] += 1

  if ratcheted_candidates:
    if use_diff_ratchet and diff_base_sha is not None:
      cand_files = sorted({key[1] for _, _, _, key in ratcheted_candidates if not key[1].startswith("/")})
      git_counts = _baseline_ratchet_counts_from_git(
          resolved_repo_root, resolved_annotations_dir, diff_base_sha, cand_files
      )
      # Element-wise max (never sum) when both `--diff-base` and `--baseline` are supplied.
      baseline_counts |= git_counts
    for gate, loc_tag, msg, key in ratcheted_candidates:
      if (use_diff_ratchet or use_baseline_file) and baseline_counts[key] > 0:
        baseline_counts[key] -= 1
        stats["ratcheted_legacy"] += 1
      else:
        err(gate, loc_tag, msg)

  return errors, stats


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description=__doc__)
  ap.add_argument(
      "files",
      nargs="*",
      help="Optional annotation file(s) to check instead of scanning --annotations-dir.",
  )
  ap.add_argument("--repo-root", default=str(SCRIPT_DIR.parent))
  ap.add_argument("--annotations-dir", default="annotations")
  ap.add_argument("--require-authorities", action="store_true")
  ap.add_argument(
      "--diff-base",
      default="",
      help=(
          "Git revision for ratcheting @[megatheorem_corollary] 'proves' and non-canonical "
          "role violations: pre-existing violations at this revision are grandfathered while "
          "any newly introduced violations fail."
      ),
  )
  ap.add_argument(
      "--baseline",
      default="",
      help="Optional JSON baseline file of grandfathered ratcheted role violations.",
  )
  ap.add_argument(
      "--strict-roles",
      action="store_true",
      help="Disable --diff-base / --baseline ratcheting and fail on all role violations.",
  )
  args = ap.parse_args(argv)

  repo_root = Path(args.repo_root).resolve()
  explicit_files: list[Path] | None = None
  if args.files:
    explicit_files = []
    for raw in args.files:
      p = Path(raw)
      explicit_files.append(p.absolute() if p.is_absolute() else (repo_root / p).absolute())
  baseline_path = Path(args.baseline).resolve() if args.baseline else None
  errors, stats = check_annotations(
      repo_root,
      (repo_root / args.annotations_dir).resolve(),
      files=explicit_files,
      require_authorities=args.require_authorities,
      diff_base=args.diff_base,
      baseline_path=baseline_path,
      strict_roles=args.strict_roles,
  )
  for e in errors:
    print(e, file=sys.stderr)
  notes: list[str] = []
  if stats["skipped_authority_checks"]:
    notes.append(
        f"skipped {stats['skipped_authority_checks']} Mathlib references.bib lookup(s); "
        "pass --require-authorities to enforce"
    )
  if stats["ratcheted_legacy"]:
    notes.append(
        f"ratcheted {stats['ratcheted_legacy']} pre-existing role/corollary violation(s); "
        "pass --strict-roles to enforce"
    )
  note_s = f" [{'; '.join(notes)}]" if notes else ""
  print(
      f"Checked {stats['annotations']} annotation(s) across {stats['files']} file(s) "
      f"(external={stats['external_citations']}, provenance={stats['provenance_links']}, "
      f"decl={stats['decl_links']}, module={stats['module_links']}; "
      f"openalex={stats['openalex_checked']}, mathlib_bib={stats['mathlib_bib_verified']}, "
      f"registry={stats['registry_verified']}): {len(errors)} error(s).{note_s}"
  )
  return 1 if errors else 0


if __name__ == "__main__":
  raise SystemExit(main())
