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

"""Pre-PR quality and documentation review script for Formal Papers work packages.

Checks Lean 4 modules (and companion `README.md` / `.source/*.tex` when present) for
common PR review findings that are not caught by `lake build` or `runLinter`:

1. `NON_TERMINAL_SIMP`: non-terminal bare `simp` or `simp [...]` without `only`.
2. `POSITIONAL_PROJECTION`: positional numeric projections (`.1`, `.2`, ...).
3. `UNDOCUMENTED_CHANGE_SHOW`: standalone `change`/`show` tactics without a brief
   comment explaining the definitional unfolding.
4. `MONOLITHIC_DECL`: declarations exceeding `--warn-decl-lines` (warning) or
   `--max-decl-lines` (error).
5. `DUPLICATE_PRIVATE_HELPER`: `private` helpers duplicated across sibling modules.
6. `CORE_WRAPPER_DUPLICATE`: local `private` wrappers duplicating standard Core/Mathlib
   lemmas (`dite_eq_left`/`ite_eq_left`, `eqToHom_map`, `eqToHom_trans`, etc.).
7. `README_UNKNOWN_DECL`: backticked Lean declarations cited in `README.md` tables or
   `Main.lean` module docstrings that do not exist in the package.
8. `DOC_CUSTOM_TEX_MACRO`: paper-local `\\newcommand`/`\\DeclareMathOperator` TeX macros
   from `.source/*.tex` leaked into Lean docstrings or `README.md`.
9. `DOC_COUNTER_DRIFT`: stale 2-level theorem/lemma numbers (`Lemma 2.1`) in docstrings
   when `.source/*.tex` uses 3-level subsection-scoped numbering (`Lemma 2.2.1`).
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import dataclasses
import fnmatch
import json
from pathlib import Path
import re
import sys
from typing import Sequence

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

from lean_source import strip_comments_and_strings  # noqa: E402


@dataclasses.dataclass(frozen=True)
class Finding:
  """Single review finding."""

  path: str
  line: int
  severity: str  # "ERROR" | "WARN"
  rule: str
  message: str


_INLINE_NON_TERMINAL_SIMP_RE = re.compile(
    r"(?<![A-Za-z0-9_.])simp(?![A-Za-z0-9_'])"
    r"(?!\s+only\b)"
    r"(?:\s*\[[^\]]*\])?"
    r"(?:\s+at\s+[^;]+)?"
    r"\s*;"
)
_STANDALONE_SIMP_RE = re.compile(
    r"^(?P<indent>[ \t]*)(?P<bullet>·[ \t]+)?simp(?![A-Za-z0-9_'])"
    r"(?!\s+only\b)"
    r"(?:\s*\[[^\]]*\])?"
    r"(?:\s+at\s+[A-Za-z0-9_'*⊢ ]+)?"
    r"[ \t]*$"
)
_NON_CONTINUATION_PREFIXES = (
    "|", "·", "case ", "end", "where", "private ", "protected ", "public ",
    "theorem ", "lemma ", "def ", "abbrev ", "instance ", "structure ",
    "class ", "inductive ", "example ", "section", "namespace ", "@[", "}",
    "noncomputable ", "open ", "variable ", "universe ", "attribute ",
)

_POS_PROJ_RE = re.compile(r"([A-Za-z0-9_')\]]+)\.([1-9][0-9]*)(?![0-9A-Za-z_'])")

_CHANGE_SHOW_RE = re.compile(r"^(?P<indent>[ \t]*)(?:·[ \t]+)?(?P<kw>change|show)\b")

_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s+)*"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\s+"
    r"(?P<name>[A-Za-z_«][A-Za-z0-9_.'«»]*)"
)
_NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.'«»]+)\s*$")
_SEC_OPEN_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|noncomputable\s+)*section(?:\s+([A-Za-z0-9_.'«»]+))?\s*$"
)
_END_SCOPE_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.'«»]+))?\s*$")

_CORE_WRAPPER_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (
        re.compile(r"^(?:d?ite)_(?:pos|neg)(?:_[A-Za-z0-9]+|')*$"),
        "duplicates Core `dite_eq_left`/`dite_eq_right`/`ite_eq_left`/`ite_eq_right`",
    ),
    (
        re.compile(r"^(?:functor_)?map_eqToHom(?:_[A-Za-z0-9]+|')*$"),
        "duplicates Mathlib `eqToHom_map`",
    ),
    (
        re.compile(r"^eqToIso_(?:hom_comp|hom_comp_assoc|inv_eq|hom_eq_id)(?:')*$"),
        "duplicates Mathlib `eqToIso.hom`/`eqToIso.inv`/`eqToHom_trans`/`eqToHom_trans_assoc`/`eqToHom_refl`",
    ),
)

_TEX_MACRO_DEF_RE = re.compile(
    r"\\(?:(?:re)?newcommand\*?|DeclareMathOperator\*?)\s*\{?\\([A-Za-z]{2,})\}?"
    r"|\\def\\([A-Za-z]{2,})\b"
)
_STANDARD_TEX_MACROS = frozenset({
    "alpha", "beta", "gamma", "delta", "epsilon", "varepsilon", "zeta", "eta", "theta",
    "vartheta", "iota", "kappa", "lambda", "mu", "nu", "xi", "pi", "varpi", "rho", "varrho",
    "sigma", "varsigma", "tau", "upsilon", "phi", "varphi", "chi", "psi", "omega",
    "Gamma", "Delta", "Theta", "Lambda", "Xi", "Pi", "Sigma", "Upsilon", "Phi", "Psi", "Omega",
    "mathbb", "mathcal", "mathfrak", "mathrm", "mathbf", "mathsf", "mathit", "mathtt",
    "operatorname", "text", "textbf", "textit", "textrm", "emph",
    "begin", "end", "left", "right", "big", "Big", "bigg", "Bigg",
    "frac", "dfrac", "tfrac", "binom", "sqrt", "sum", "prod", "int", "oint", "lim",
    "sup", "inf", "max", "min", "arg", "det", "dim", "ker", "hom", "Hom", "End", "Aut",
    "exp", "log", "ln", "sin", "cos", "tan", "sec", "csc", "cot", "sinh", "cosh", "tanh",
    "bigwedge", "bigvee", "bigoplus", "bigotimes", "bigcup", "bigcap", "bigsqcup",
    "wedge", "vee", "oplus", "otimes", "cup", "cap", "setminus", "cdot", "cdots", "dots",
    "ldots", "vdots", "ddots", "times", "circ", "bullet", "star", "pm", "mp", "div",
    "le", "leq", "ge", "geq", "ne", "neq", "approx", "equiv", "cong", "sim", "simeq",
    "propto", "in", "notin", "ni", "subset", "subseteq", "supset", "supseteq",
    "to", "rightarrow", "leftarrow", "leftrightarrow", "Rightarrow", "Leftarrow",
    "Leftrightarrow", "mapsto", "longmapsto", "hookrightarrow", "twoheadrightarrow",
    "xrightarrow", "xleftarrow", "implies", "iff", "forall", "exists", "neg", "lnot",
    "land", "lor", "top", "bot", "emptyset", "varnothing", "infty", "partial", "nabla",
    "overline", "underline", "widehat", "widetilde", "hat", "tilde", "bar", "vec", "dot",
    "ddot", "check", "acute", "grave", "breve", "quad", "qquad", "hspace", "vspace",
    "phantom", "label", "ref", "eqref", "cite", "footnote", "item", "section", "subsection",
    "subsubsection", "paragraph", "theorem", "lemma", "proposition", "corollary", "proof",
    "noindent", "displaystyle", "textstyle", "scriptstyle", "limits", "nolimits",
    "substack", "stackrel", "overset", "underset", "bmod", "pmod", "mid", "parallel",
    "perp", "angle", "triangle", "square", "Box", "Diamond", "dagger", "ddagger",
    "ell", "hbar", "Re", "Im", "wp", "aleph", "beth", "gimel", "daleth", "complement",
    "setminus", "smallsetminus", "ltimes", "rtimes", "bowtie", "models", "vdash", "dashv",
    "prec", "preceq", "succ", "succeq", "ll", "gg", "subsetneq", "supsetneq",
    "not", "colon", "prime", "backprime", "flat", "natural", "sharp",
    "color", "textcolor", "colorbox", "rule", "mbox", "hbox", "vbox",
    "array", "matrix", "pmatrix", "bmatrix", "Bmatrix", "vmatrix", "Vmatrix", "cases",
    "align", "aligned", "equation", "gather", "multline", "split", "eqnarray",
    "SL", "GL", "SO", "SU", "Sp", "Id", "id", "tr", "Tr", "rk", "rank", "Spec", "Proj",
    "Ext", "Tor", "Gal", "Pic", "Div", "Cl", "Res", "Ind", "Coind", "Rep", "Mod", "Vect",
    "Set", "Grp", "Ab", "Ring", "CRing", "Top", "Cat", "Fun", "Nat", "Obj", "Mor", "op",
})

_SUBSECTION_THEOREM_RE = re.compile(r"\\newtheorem\*?\{[^}]+\}(?:\[[^\]]+\])?\{[^}]+\}\[subsection\]")
_TWO_LEVEL_REF_RE = re.compile(r"\b(Lemma|Theorem|Proposition|Corollary)\s+\d+\.\d+\b(?!\.\d)")
_BACKTICK_RE = re.compile(r"`([^`\n]+)`")
_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.*]*$")
_TEX_LABEL_PREFIXES = (
    "thm:", "th:", "lem:", "le:", "prop:", "cor:", "def:", "eq:", "sec:", "fig:", "rem:", "ex:",
)


def _strip_comments_keep_lines(text: str) -> list[str]:
  """Mask Lean comments and strings while preserving exact line count."""
  masked = strip_comments_and_strings(text)
  if "«" in masked:
    masked = re.sub(r"«[ \n]*»", lambda m: text[m.start() : m.end()], masked)
  return masked.splitlines()


def _extract_docstring_lines(text: str) -> list[tuple[int, str]]:
  """Return `(1-based line_no, text)` for lines inside `/-! ... -/` and `/-- ... -/`."""
  out: list[tuple[int, str]] = []
  in_doc = False
  for idx, line in enumerate(text.splitlines(), 1):
    if not in_doc:
      m = re.search(r"/-[!-]", line)
      if m:
        rest = line[m.end() :]
        if "-/" in rest:
          out.append((idx, rest.split("-/", 1)[0]))
        else:
          in_doc = True
          out.append((idx, rest))
    else:
      if "-/" in line:
        out.append((idx, line.split("-/", 1)[0]))
        in_doc = False
      else:
        out.append((idx, line))
  return out


def _extract_module_docstring(text: str) -> list[tuple[int, str]]:
  """Return `(1-based line_no, text)` for the top `/-! ... -/` module docstring, if any."""
  out: list[tuple[int, str]] = []
  in_mod = False
  for idx, line in enumerate(text.splitlines(), 1):
    if not in_mod:
      pos = line.find("/-!")
      if pos >= 0:
        rest = line[pos + 3 :]
        if "-/" in rest:
          out.append((idx, rest.split("-/", 1)[0]))
          break
        in_mod = True
        out.append((idx, rest))
    else:
      if "-/" in line:
        out.append((idx, line.split("-/", 1)[0]))
        break
      out.append((idx, line))
  return out


def _check_non_terminal_simp(rel: str, masked_lines: Sequence[str]) -> list[Finding]:
  findings: list[Finding] = []
  n = len(masked_lines)
  for i, ln in enumerate(masked_lines):
    if _INLINE_NON_TERMINAL_SIMP_RE.search(ln):
      findings.append(Finding(
          rel, i + 1, "ERROR", "NON_TERMINAL_SIMP",
          "Non-terminal `simp` before `;` — replace with `simp only [...]` or an exact tactic (`rw`/`abel`).",
      ))
      continue
    m = _STANDALONE_SIMP_RE.match(ln)
    if not m:
      continue
    ind = len(m.group("indent")) + len(m.group("bullet") or "")
    for j in range(i + 1, n):
      nxt = masked_lines[j]
      ns = nxt.lstrip(" \t")
      if not ns:
        continue
      nind = len(nxt) - len(ns)
      if nind == ind and not ns.startswith(_NON_CONTINUATION_PREFIXES):
        findings.append(Finding(
            rel, i + 1, "ERROR", "NON_TERMINAL_SIMP",
            "Non-terminal `simp` followed by another tactic — replace with `simp only [...]`.",
        ))
      break
  return findings


def _check_positional_projections(rel: str, masked_lines: Sequence[str]) -> list[Finding]:
  findings: list[Finding] = []
  for i, ln in enumerate(masked_lines):
    for m in _POS_PROJ_RE.finditer(ln):
      recv = m.group(1)
      # Skip numeric literals such as `2.1`, `3.14`, or `0.5`.
      if recv.isdigit():
        continue
      findings.append(Finding(
          rel, i + 1, "ERROR", "POSITIONAL_PROJECTION",
          f"Positional projection `{recv}.{m.group(2)}` — use a named projection "
          "(`.val`/`.isLt`/`.property`/`.left`/`.right`/`.fst`/`.snd`) or `rcases`/`obtain`.",
      ))
      break
  return findings


def _check_undocumented_change_show(
    rel: str, raw_lines: Sequence[str], masked_lines: Sequence[str]
) -> list[Finding]:
  findings: list[Finding] = []
  for i, masked in enumerate(masked_lines):
    m = _CHANGE_SHOW_RE.match(masked)
    if not m:
      continue
    kw = m.group("kw")
    # Allow term-level `show P from h` expressions.
    if kw == "show" and re.search(r"\bfrom\b", masked):
      continue
    raw = raw_lines[i]
    if "--" in raw:
      continue
    prev_has_comment = False
    for j in range(i - 1, -1, -1):
      prev = raw_lines[j].strip()
      if not prev:
        continue
      if prev.startswith("--") or prev.startswith("· --") or "--" in prev:
        prev_has_comment = True
      break
    if not prev_has_comment:
      findings.append(Finding(
          rel, i + 1, "ERROR", "UNDOCUMENTED_CHANGE_SHOW",
          f"Undocumented `{kw}` defeq step — replace with `dsimp only [...]`/`rw [...]` "
          "or add a brief `-- ...` comment explaining the definitional unfolding.",
      ))
  return findings


@dataclasses.dataclass(frozen=True)
class DeclInfo:
  rel: str
  line: int
  end_line: int
  kind: str
  name: str
  fq_local: str
  is_private: bool


def _collect_decls(rel: str, masked_lines: Sequence[str]) -> list[DeclInfo]:
  """Collect top-level declarations with active namespace prefix and line spans."""
  raw_starts: list[tuple[int, str, str, str, bool]] = []
  scopes: list[tuple[str, str]] = []  # (kind: "ns"|"sec", name)
  for i, ln in enumerate(masked_lines):
    if m_ns := _NS_OPEN_RE.match(ln):
      scopes.append(("ns", m_ns.group(1)))
      continue
    if m_sec := _SEC_OPEN_RE.match(ln):
      scopes.append(("sec", m_sec.group(1) or ""))
      continue
    if m_end := _END_SCOPE_RE.match(ln):
      end_nm = m_end.group(1) or ""
      if scopes and (not end_nm or scopes[-1][1] == end_nm):
        scopes.pop()
      elif end_nm:
        for k in range(len(scopes) - 1, -1, -1):
          if scopes[k][1] == end_nm:
            del scopes[k:]
            break
      continue
    if ln and not ln[0].isspace():
      if m_d := _DECL_START_RE.match(ln):
        mods = (m_d.group("mods") or "").split()
        is_priv = "private" in mods
        kind = m_d.group("kind")
        name = m_d.group("name").strip("«»")
        ns_parts = [nm for sk, nm in scopes if sk == "ns" and nm]
        fq_local = ".".join((*ns_parts, name)) if ns_parts else name
        raw_starts.append((i, kind, name, fq_local, is_priv))

  n = len(masked_lines)
  out: list[DeclInfo] = []
  for idx, (s, kind, name, fq_local, is_priv) in enumerate(raw_starts):
    e = raw_starts[idx + 1][0] if idx + 1 < len(raw_starts) else n
    while e > s + 1 and (
        not masked_lines[e - 1].strip()
        or _END_SCOPE_RE.match(masked_lines[e - 1])
        or _NS_OPEN_RE.match(masked_lines[e - 1])
        or _SEC_OPEN_RE.match(masked_lines[e - 1])
    ):
      e -= 1
    out.append(DeclInfo(rel, s + 1, e, kind, name, fq_local, is_priv))
  return out


def _check_monolithic_decls(
    decls: Sequence[DeclInfo], *, warn_lines: int, max_lines: int
) -> list[Finding]:
  findings: list[Finding] = []
  for d in decls:
    if d.kind not in ("theorem", "lemma", "def", "instance"):
      continue
    span = d.end_line - d.line + 1
    if max_lines > 0 and span >= max_lines:
      findings.append(Finding(
          d.rel, d.line, "ERROR", "MONOLITHIC_DECL",
          f"`{d.kind} {d.name}` is {span} lines (limit {max_lines}) — factor repeated "
          "local `have` blocks into standalone helper lemmas.",
      ))
    elif warn_lines > 0 and span >= warn_lines:
      findings.append(Finding(
          d.rel, d.line, "WARN", "MONOLITHIC_DECL",
          f"`{d.kind} {d.name}` is {span} lines (warn threshold {warn_lines}) — consider "
          "factoring local `have` blocks into standalone helper lemmas.",
      ))
  return findings


def _check_core_wrappers(decls: Sequence[DeclInfo]) -> list[Finding]:
  findings: list[Finding] = []
  for d in decls:
    if not d.is_private:
      continue
    short = d.name.rsplit(".", 1)[-1]
    for pat, hint in _CORE_WRAPPER_PATTERNS:
      if pat.match(short):
        findings.append(Finding(
            d.rel, d.line, "ERROR", "CORE_WRAPPER_DUPLICATE",
            f"Private wrapper `{d.name}` {hint}.",
        ))
        break
  return findings


def _check_duplicate_private_helpers(all_decls: Sequence[DeclInfo]) -> list[Finding]:
  by_stem: dict[str, list[DeclInfo]] = defaultdict(list)
  for d in all_decls:
    if d.kind not in ("theorem", "lemma", "def", "abbrev"):
      continue
    stem = d.fq_local.rstrip("'")
    by_stem[stem].append(d)

  findings: list[Finding] = []
  for stem, items in sorted(by_stem.items()):
    distinct_files = {d.rel for d in items}
    if len(distinct_files) < 2 or not any(d.is_private for d in items):
      continue
    locations = ", ".join(f"{d.rel}:{d.line}" for d in items[:5])
    for d in items:
      if d.is_private:
        findings.append(Finding(
            d.rel, d.line, "ERROR", "DUPLICATE_PRIVATE_HELPER",
            f"Private helper `{d.name}` duplicates `{stem}` across sibling modules ({locations}) — "
            "promote to a single canonical declaration in its defining module.",
        ))
  return findings


def _is_candidate_decl_token(tok: str) -> bool:
  tok = tok.strip()
  if not tok or " " in tok or "/" in tok or "\\" in tok:
    return False
  if tok.endswith((".lean", ".yaml", ".yml", ".tex", ".md", ".py", ".json", ".toml")):
    return False
  if tok.startswith(("arXiv:", "http", "Papers.", "PaperLib.", "Mathlib.", "TauCeti.", "Lake.")):
    return False
  if any(tok.startswith(pfx) for pfx in _TEX_LABEL_PREFIXES):
    return False
  if not _LEAN_IDENT_RE.match(tok):
    return False
  # Skip single-letter or pure-math variables like `n`, `q`, `K`.
  if len(tok.replace("*", "")) <= 2:
    return False
  return True


def _decl_exists(tok: str, short_names: set[str], fq_suffixes: set[str]) -> bool:
  if "*" in tok:
    return any(
        fnmatch.fnmatchcase(nm, tok)
        for nm in (short_names | fq_suffixes)
    )
  return tok in short_names or tok in fq_suffixes


def _check_readme_and_main_decls(
    pkg_root: Path,
    lean_files: Sequence[Path],
    all_decls: Sequence[DeclInfo],
) -> list[Finding]:
  short_names: set[str] = set()
  fq_suffixes: set[str] = set()
  for d in all_decls:
    short_names.add(d.name)
    short_names.add(d.name.rsplit(".", 1)[-1])
    parts = d.fq_local.split(".")
    for k in range(len(parts)):
      fq_suffixes.add(".".join(parts[k:]))

  findings: list[Finding] = []
  readme = pkg_root / "README.md"
  if readme.is_file():
    lines = readme.read_text(encoding="utf-8", errors="replace").splitlines()
    decl_col_idx: int | None = None
    for idx, line in enumerate(lines, 1):
      s = line.strip()
      if s.startswith("|") and "|" in s[1:]:
        cells = [c.strip() for c in s.strip("|").split("|")]
        if all(re.match(r"^:?-{2,}:?$", c) for c in cells if c):
          continue
        if any("declaration" in c.lower() for c in cells):
          for ci, c in enumerate(cells):
            if "declaration" in c.lower():
              decl_col_idx = ci
              break
          continue
        if decl_col_idx is not None and decl_col_idx < len(cells):
          for tok in _BACKTICK_RE.findall(cells[decl_col_idx]):
            if _is_candidate_decl_token(tok) and not _decl_exists(tok, short_names, fq_suffixes):
              findings.append(Finding(
                  "README.md", idx, "ERROR", "README_UNKNOWN_DECL",
                  f"`README.md` cites `{tok}`, which was not found among package declarations.",
              ))
      else:
        decl_col_idx = None

  for path in lean_files:
    if path.name != "Main.lean":
      continue
    rel = str(path.relative_to(pkg_root))
    text = path.read_text(encoding="utf-8", errors="replace")
    for lno, dline in _extract_module_docstring(text):
      for tok in _BACKTICK_RE.findall(dline):
        if _is_candidate_decl_token(tok) and not _decl_exists(tok, short_names, fq_suffixes):
          findings.append(Finding(
              rel, lno, "ERROR", "README_UNKNOWN_DECL",
              f"`Main.lean` module docstring cites `{tok}`, which was not found among package declarations.",
          ))
  return findings


def _harvest_source_tex_info(pkg_root: Path) -> tuple[set[str], bool]:
  """Return `(custom_macros, uses_three_level_counters)` from `.source/*.tex`."""
  source_dir = pkg_root / ".source"
  custom_macros: set[str] = set()
  uses_three_level = False
  if source_dir.is_dir():
    for tex in sorted(source_dir.rglob("*.tex")):
      txt = tex.read_text(encoding="utf-8", errors="replace")
      if _SUBSECTION_THEOREM_RE.search(txt):
        uses_three_level = True
      for m in _TEX_MACRO_DEF_RE.finditer(txt):
        macro = m.group(1) or m.group(2)
        if macro and macro not in _STANDARD_TEX_MACROS:
          custom_macros.add(macro)
  tex_map = pkg_root / ".lake" / "tex_map.md"
  if not uses_three_level and tex_map.is_file():
    tm = tex_map.read_text(encoding="utf-8", errors="replace")
    has_3 = bool(re.search(r"\b(?:Lemma|Theorem|Proposition|Corollary)\s+\d+\.\d+\.\d+\b", tm))
    has_2 = bool(_TWO_LEVEL_REF_RE.search(tm))
    if has_3 and not has_2:
      uses_three_level = True
  return custom_macros, uses_three_level


def _check_doc_tex_hygiene(
    pkg_root: Path,
    lean_files: Sequence[Path],
    custom_macros: set[str],
    uses_three_level: bool,
) -> list[Finding]:
  findings: list[Finding] = []
  macro_re = (
      re.compile(r"\\(" + "|".join(re.escape(m) for m in sorted(custom_macros)) + r")\b")
      if custom_macros
      else None
  )

  targets: list[tuple[str, list[tuple[int, str]]]] = []
  for path in lean_files:
    rel = str(path.relative_to(pkg_root))
    text = path.read_text(encoding="utf-8", errors="replace")
    targets.append((rel, _extract_docstring_lines(text)))
  readme = pkg_root / "README.md"
  if readme.is_file():
    r_lines = [(i, ln) for i, ln in enumerate(readme.read_text(encoding="utf-8", errors="replace").splitlines(), 1)]
    targets.append(("README.md", r_lines))

  for rel, doc_lines in targets:
    for lno, dline in doc_lines:
      if macro_re is not None:
        for m in macro_re.finditer(dline):
          findings.append(Finding(
              rel, lno, "ERROR", "DOC_CUSTOM_TEX_MACRO",
              f"Custom paper-local TeX macro `\\{m.group(1)}` from `.source/` used in docstring/README — "
              "replace with standard LaTeX.",
          ))
      if uses_three_level:
        for m in _TWO_LEVEL_REF_RE.finditer(dline):
          findings.append(Finding(
              rel, lno, "WARN", "DOC_COUNTER_DRIFT",
              f"2-level reference `{m.group(0)}` found while `.source/` uses 3-level subsection-scoped numbering.",
          ))
  return findings


def review_work(
    target: Path,
    *,
    warn_decl_lines: int = 120,
    max_decl_lines: int = 250,
) -> tuple[list[Finding], int]:
  """Run all pre-PR review checks on a work package or `Papers/<mod_id>` directory."""
  target = target.resolve()
  if not target.exists():
    raise FileNotFoundError(f"path does not exist: {target}")

  if target.is_file():
    if target.suffix != ".lean":
      raise ValueError(f"expected a `.lean` file or directory, got: {target}")
    pkg_root = target.parent
    lean_files = [target]
  else:
    if (target / "Papers").is_dir():
      pkg_root = target
      lean_files = sorted((target / "Papers").rglob("*.lean"))
    elif target.parent.name == "Papers" and (target.parent.parent / "README.md").is_file():
      pkg_root = target.parent.parent
      lean_files = sorted(target.rglob("*.lean"))
    else:
      pkg_root = target
      lean_files = sorted(target.rglob("*.lean"))

  findings: list[Finding] = []
  all_decls: list[DeclInfo] = []

  for path in lean_files:
    rel = str(path.relative_to(pkg_root))
    text = path.read_text(encoding="utf-8", errors="replace")
    raw_lines = text.splitlines()
    masked_lines = _strip_comments_keep_lines(text)
    findings.extend(_check_non_terminal_simp(rel, masked_lines))
    findings.extend(_check_positional_projections(rel, masked_lines))
    findings.extend(_check_undocumented_change_show(rel, raw_lines, masked_lines))
    decls = _collect_decls(rel, masked_lines)
    all_decls.extend(decls)
    findings.extend(_check_monolithic_decls(decls, warn_lines=warn_decl_lines, max_lines=max_decl_lines))
    findings.extend(_check_core_wrappers(decls))

  findings.extend(_check_duplicate_private_helpers(all_decls))
  findings.extend(_check_readme_and_main_decls(pkg_root, lean_files, all_decls))
  custom_macros, uses_three_level = _harvest_source_tex_info(pkg_root)
  findings.extend(_check_doc_tex_hygiene(pkg_root, lean_files, custom_macros, uses_three_level))

  findings.sort(key=lambda f: (f.path, f.line, f.rule))
  return findings, len(lean_files)


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description=__doc__)
  ap.add_argument(
      "path",
      nargs="?",
      type=Path,
      default=Path("."),
      help="Work package root (containing `Papers/` and `README.md`), `Papers/<mod_id>`, or a `.lean` file.",
  )
  ap.add_argument(
      "--warn-decl-lines",
      type=int,
      default=120,
      help="Emit a WARN for declarations with at least this many lines (0 to disable; default: 120).",
  )
  ap.add_argument(
      "--max-decl-lines",
      type=int,
      default=250,
      help="Emit an ERROR for declarations with at least this many lines (0 to disable; default: 250).",
  )
  ap.add_argument(
      "--strict",
      action="store_true",
      help="Treat WARN findings as errors as well.",
  )
  ap.add_argument(
      "--json",
      action="store_true",
      help="Emit machine-readable JSON output.",
  )
  args = ap.parse_args(argv)

  if args.warn_decl_lines < 0 or args.max_decl_lines < 0:
    ap.error("--warn-decl-lines and --max-decl-lines must be non-negative")

  try:
    findings, file_count = review_work(
        args.path,
        warn_decl_lines=args.warn_decl_lines,
        max_decl_lines=args.max_decl_lines,
    )
  except (FileNotFoundError, ValueError) as exc:
    ap.error(str(exc))

  errors = [f for f in findings if f.severity == "ERROR"]
  warns = [f for f in findings if f.severity == "WARN"]
  failed = bool(errors) or (args.strict and bool(warns))

  if args.json:
    payload = {
        "ok": not failed,
        "files_checked": file_count,
        "error_count": len(errors),
        "warn_count": len(warns),
        "findings": [dataclasses.asdict(f) for f in findings],
    }
    print(json.dumps(payload, indent=2, ensure_ascii=False))
    return 1 if failed else 0

  for f in findings:
    print(f"{f.path}:{f.line}: [{f.severity}:{f.rule}] {f.message}")
  print(
      f"review_work: checked {file_count} Lean file(s) — "
      f"{len(errors)} error(s), {len(warns)} warning(s)."
  )
  return 1 if failed else 0


if __name__ == "__main__":
  raise SystemExit(main())
