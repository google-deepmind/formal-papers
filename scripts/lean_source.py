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

"""Shared lightweight Lean 4 lexical and module-path helpers for Formal Papers & PaperLib."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path
import re
from typing import Any

RAW_STRING_START = re.compile(r'r(#+)?"')
MOD_SEGMENT_RE = re.compile(r"«([^»]+)»|([^.«»]+)")
SIMPLE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
LEAN_KEYWORDS = frozenset({
    "abbrev", "admit", "axiom", "by", "calc", "class", "coinductive", "def", "deriving",
    "do", "elab", "else", "end", "example", "export", "extends", "for", "fun", "have",
    "if", "import", "in", "include", "inductive", "infix", "infixl", "infixr", "init_quot",
    "instance", "lemma", "let", "local", "macro", "macro_rules", "match", "meta", "module",
    "mutual", "namespace", "noncomputable", "nonrec", "notation", "omit", "opaque", "open",
    "partial", "postfix", "prefix", "private", "protected", "public", "renaming", "return",
    "scoped", "section", "set_option", "show", "sorry", "structure", "syntax", "then",
    "theorem", "universe", "universes", "unsafe", "variable", "variables", "where", "with",
})

_MODULE_KW_RE = re.compile(r"^\s*(?:prelude\s+)?module\b")
_ATTR_PREFIX = r"(?:@\[[^\]\n]*\][ \t]*)*"
_MODIFIERS_PAT = (
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local"
    r"|scoped(?:\[[^\]\n]*\])?)[ \t]+)*"
)
_MOD_TOKEN_RE = re.compile(r"\b(?:public|private|protected|noncomputable|partial|unsafe|meta|local|scoped)\b")
_DECL_KIND_ALT = (
    r"structure|class[ \t]+inductive|class|inductive|coinductive|def|abbrev|irreducible_def"
    r"|megatheorem|theorem|lemma|axiom|opaque|alias"
    r"|instance(?:[ \t]*\([ \t]*priority[ \t]*:=[ \t]*[^)\r\n]+\))?"
)
_QUAL_NAME_PAT = r"(?:«[^»\r\n]+»|[^\s.«»]+)(?:\.(?:«[^»\r\n]+»|[^\s.«»]+))*"
_DECL_NAME_PAT = (
    r"(?:«[^»\r\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'?!\u00a0-\uffff]*)"
    r"(?:\.(?:«[^»\r\n]+»|[A-Za-z0-9_'?!\u00a0-\uffff]+))*"
)
COMMAND_RE = re.compile(
    rf"^[ \t]{{0,4}}(?:"
    rf"{_ATTR_PREFIX}(?P<sec_mods>(?:(?:public|private|noncomputable|meta)[ \t]+)*)section"
    rf"(?:[ \t]+(?P<sec_name>{_QUAL_NAME_PAT}))?[ \t]*$"
    rf"|namespace[ \t]+(?P<ns_name>{_QUAL_NAME_PAT})[ \t]*$"
    rf"|(?P<mutual>(?:(?:public|private|noncomputable|meta)[ \t]+)*mutual)[ \t]*$"
    rf"|end(?:[ \t]+(?P<end_name>{_QUAL_NAME_PAT}))?[ \t]*$"
    rf"|(?P<inline_attrs>{_ATTR_PREFIX})(?P<mods>{_MODIFIERS_PAT})"
    rf"(?P<kind>{_DECL_KIND_ALT})[ \t]+(?P<name>{_DECL_NAME_PAT}|⟨[^⟩\r\n]+⟩)(?P<rest>[^\n]*))",
    re.MULTILINE,
)
_ALIAS_PAIR_RE = re.compile(r"^⟨\s*([^,⟩]+?)\s*,\s*([^,⟩]+?)\s*⟩$")
_NEXT_CMD_LINE_RE = re.compile(
    r"^(?:@\[|(?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|irreducible_def|structure|class|inductive|coinductive|instance"
    r"|axiom|opaque|megatheorem|alias|example|section|namespace|end|mutual|variable|open|export"
    r"|notation|infix[lr]?|prefix|postfix|macro|syntax|elab|attribute|set_option)\b)"
)
_FIELD_LINE_RE = re.compile(
    r"^[ \t]+(?P<fmods>(?:(?:private|protected)[ \t]+)*)"
    r"(?P<fname>«[^»\r\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'?!\u00a0-\uffff]*)"
    r"(?P<ftail>[ \t].*)$"
)
_CTOR_LINE_RE = re.compile(
    r"^[ \t]*\|[ \t]*(?P<cname>«[^»\r\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'?!\u00a0-\uffff]*)\b"
)
_PREC_MOD_LINE_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local"
    r"|scoped(?:\[[^\]\n]*\])?)(?:\s+|$))+$"
)


def _literal_can_start_after(char: str) -> bool:
  code = ord(char)
  return not (
      char.isalnum()
      or char in "_'!?.»"
      or 0x2100 <= code <= 0x214F
      or 0x1D49C <= code <= 0x1D59F
      or 0x2090 <= code <= 0x209C
      or 0x1D62 <= code <= 0x1D6A
      or code == 0x2C7C
  )


def _scan_comments_and_strings(text: str, *, mask_strings: bool = True) -> tuple[str, bool]:
  """Mask Lean comments and literals and report whether delimiters balance."""
  chars = list(text)
  i, n = 0, len(chars)
  block_depth = 0
  in_string = unclosed_guillemet = False
  raw_end: str | None = None

  def _blank_span(start: int, stop: int) -> None:
    for j in range(start, stop):
      if chars[j] != "\n":
        chars[j] = " "

  while i < n:
    if block_depth:
      if text.startswith("/-", i) or text.startswith("-/", i):
        block_depth += 1 if chars[i] == "/" else -1
        chars[i] = chars[i + 1] = " "
        i += 2
      else:
        if chars[i] != "\n":
          chars[i] = " "
        i += 1
    elif raw_end is not None:
      if text.startswith(raw_end, i):
        if mask_strings:
          _blank_span(i, i + len(raw_end))
        i, raw_end = i + len(raw_end), None
      else:
        if mask_strings and chars[i] != "\n":
          chars[i] = " "
        i += 1
    elif in_string:
      step = 2 if (chars[i] == "\\" and i + 1 < n) else 1
      if step == 1 and chars[i] == '"':
        in_string = False
      if mask_strings:
        _blank_span(i, i + step)
      i += step
    elif text.startswith("--", i):
      end = text.find("\n", i)
      end = n if end < 0 else end
      _blank_span(i, end)
      i = end
    elif text.startswith("/-", i):
      chars[i] = chars[i + 1] = " "
      block_depth, i = 1, i + 2
    elif chars[i] == "«":
      end = text.find("»", i + 1)
      if end < 0:
        if mask_strings:
          _blank_span(i + 1, n)
        unclosed_guillemet, i = True, n
      else:
        if mask_strings:
          _blank_span(i + 1, end)
        i = end + 1
    elif (
        chars[i] == "r"
        and (i == 0 or _literal_can_start_after(text[i - 1]))
        and (raw_m := RAW_STRING_START.match(text, i))
    ):
      raw_end = '"' + (raw_m.group(1) or "")
      if mask_strings:
        _blank_span(i, raw_m.end())
      i = raw_m.end()
    elif chars[i] == '"':
      if mask_strings:
        chars[i] = " "
      in_string, i = True, i + 1
    elif (
        chars[i] == "'"
        and (i == 0 or _literal_can_start_after(text[i - 1]))
        and i + 2 < n
        and (chars[i + 1] == "\\" or chars[i + 2] == "'")
    ):
      end = i + 1
      while end < n and chars[end] not in "'\n":
        end += 2 if chars[end] == "\\" and end + 1 < n else 1
      if end < n and chars[end] == "'":
        if mask_strings:
          _blank_span(i, end + 1)
        i = end + 1
      else:
        i += 1
    else:
      i += 1
  return "".join(chars), (block_depth == 0 and not in_string and raw_end is None and not unclosed_guillemet)


def strip_comments_and_strings(text: str, *, mask_strings: bool = True) -> str:
  """Mask Lean comments and literals while preserving byte offsets and newlines."""
  return _scan_comments_and_strings(text, mask_strings=mask_strings)[0]


def has_balanced_comments_and_strings(text: str) -> bool:
  """Return True iff block comments (`/- ... -/`), guillemets, and string literals balance."""
  return _scan_comments_and_strings(text, mask_strings=True)[1]


def lean_ident_segment(seg: str) -> str:
  return seg if (SIMPLE_LEAN_IDENT_RE.match(seg) and seg not in LEAN_KEYWORDS) else f"«{seg}»"


def rel_path_to_module_name(rel_path: Path | str) -> str:
  rel_str = (rel_path.as_posix() if isinstance(rel_path, Path) else str(rel_path)).removesuffix(".lean")
  return ".".join(lean_ident_segment(p) for p in rel_str.split("/") if p)


def module_name_to_rel_prefix(module_name: str) -> str:
  return "/".join(s for m in MOD_SEGMENT_RE.finditer(module_name.strip()) if (s := m.group(1) or m.group(2)))


def split_lean_name(raw: str) -> list[str]:
  """Splits a dotted Lean identifier or module name while unwrapping `«...»`."""
  return [
      seg.strip()
      for m in MOD_SEGMENT_RE.finditer(raw.strip())
      if (seg := (m.group(1) if m.group(1) is not None else m.group(2))) and seg.strip()
  ]


def normalize_fqn(raw: str) -> str:
  """Canonicalizes a Lean declaration or module name (unwrapping `«...»`)."""
  return ".".join(split_lean_name(raw.strip().removeprefix("_root_.")))


def pop_scope_end(scopes: list[Any], ns_segments: list[str], end_raw: str | None) -> None:
  """Applies `end [Name]` to a `(tag, segs, ...)` scope stack and updates `ns_segments`."""
  if not scopes:
    return
  if not end_raw:
    scopes.pop()
  else:
    rem = split_lean_name(end_raw)
    while scopes and rem:
      top = scopes[-1]
      tag, segs = top[0], top[1]
      if tag == "mut":
        scopes.pop()
      elif not segs:
        scopes.pop()
        break
      elif len(segs) <= len(rem) and rem[-len(segs) :] == segs:
        rem = rem[: -len(segs)]
        scopes.pop()
      elif len(segs) > len(rem) and segs[-len(rem) :] == rem:
        scopes[-1] = (tag, segs[: -len(rem)], *top[2:])
        break
      else:
        scopes.pop()
        break
  ns_segments.clear()
  for entry in scopes:
    if entry[0] == "ns_root":
      ns_segments.clear()
    elif entry[0] == "ns":
      ns_segments.extend(entry[1])


def _qualify_name(raw_name: str, ns_segments: Sequence[str]) -> str:
  segs = split_lean_name(raw_name)
  is_root = raw_name.startswith(("_root_.", "«_root_».")) or segs[:1] == ["_root_"]
  if segs[:1] == ["_root_"]:
    segs = segs[1:]
  return ".".join(segs if is_root else (*ns_segments, *segs)) if segs else ""


def _preceding_mods(masked_lines: Sequence[str], line_1idx: int) -> set[str]:
  mods: set[str] = set()
  idx = line_1idx - 2
  while idx >= 0:
    st = masked_lines[idx].strip()
    if not st:
      break
    if _PREC_MOD_LINE_RE.match(st):
      mods.update(_MOD_TOKEN_RE.findall(st))
      idx -= 1
      continue
    if st.startswith("@[") or st.endswith("]"):
      idx -= 1
      continue
    break
  return mods


def _has_depth0_field_colon(ftail: str) -> bool:
  i, n = 0, len(ftail)
  while i < n:
    ch = ftail[i]
    if ch in " \t":
      i += 1
    elif ch in "([{⦃":
      depth = 1
      i += 1
      while i < n and depth > 0:
        if ftail[i] in "([{⦃":
          depth += 1
        elif ftail[i] in ")]}⦄":
          depth -= 1
        i += 1
      if depth != 0:
        return False
    elif ch == ":":
      return ftail[i : i + 2] not in (":=", "::")
    else:
      return False
  return False


def scan_public_declarations(src: str) -> list[tuple[str, str, int]]:
  """Returns `[(kind, normalized_fqn, line_1idx), ...]` for non-private declarations in `src`."""
  masked = strip_comments_and_strings(src)
  masked_lines = masked.split("\n")
  root_pub = not bool(_MODULE_KW_RE.match(masked))
  scopes: list[tuple[str, list[str], bool]] = []
  ns_segments: list[str] = []
  decls: list[tuple[str, str, int]] = []

  def _restore_quoted_name(name: str, start: int) -> str:
    # The lexer masks quoted identifier interiors so they cannot introduce
    # spurious commands. Restore only the quoted parts of a matched name,
    # using the original source offsets, not the surrounding source text.
    return re.sub(
        r"«[^»\r\n]+»",
        lambda m: src[start + m.start():start + m.end()],
        name,
    )

  def _captured_name(command: re.Match[str], group: str) -> str | None:
    name = command.group(group)
    return None if name is None else _restore_quoted_name(name, command.start(group))

  def _vis(mod_str: str) -> bool:
    smods = set(_MOD_TOKEN_RE.findall(mod_str))
    if smods & {"private", "meta"}:
      return False
    return True if "public" in smods else (scopes[-1][2] if scopes else root_pub)

  last_pos, cur_line = 0, 1
  for m in COMMAND_RE.finditer(masked):
    cur_line += masked.count("\n", last_pos, m.start())
    last_pos = m.start()
    cur_pub = scopes[-1][2] if scopes else root_pub
    if (ns_name := _captured_name(m, "ns_name")) is not None:
      segs = split_lean_name(ns_name)
      if segs == ["_root_"]:
        scopes.append(("ns_root", [], cur_pub))
        ns_segments.clear()
      elif segs:
        segs = segs[1:] if segs[0] == "_root_" else segs
        scopes.append(("ns", segs, cur_pub))
        ns_segments.extend(segs)
    elif (sec_mods := m.group("sec_mods")) is not None:
      sraw = _captured_name(m, "sec_name") or ""
      scopes.append(("sec", split_lean_name(sraw) if sraw else [], _vis(sec_mods)))
    elif (mut_mods := m.group("mutual")) is not None:
      scopes.append(("mut", [], _vis(mut_mods)))
    elif (kind := m.group("kind")) is None:
      pop_scope_end(scopes, ns_segments, _captured_name(m, "end_name"))
    else:
      mods = set(_MOD_TOKEN_RE.findall(m.group("mods") or "")) | _preceding_mods(masked_lines, cur_line)
      if (mods & {"private", "meta"}) or (kind != "megatheorem" and "public" not in mods and not cur_pub):
        continue
      raw_name = m.group("name") or ""
      if kind == "alias":
        if raw_name.startswith("⟨"):
          if pm := _ALIAS_PAIR_RE.match(raw_name.strip()):
            for np in (pm.group(1).strip(), pm.group(2).strip()):
              if np != "_" and (afqn := _qualify_name(np, ns_segments)):
                decls.append(("alias", afqn, cur_line))
        elif afqn := _qualify_name(_restore_quoted_name(raw_name, m.start("name")), ns_segments):
          decls.append(("alias", afqn, cur_line))
        continue
      if raw_name.startswith("⟨") or not (
          fqn := _qualify_name(_restore_quoted_name(raw_name, m.start("name")), ns_segments)
      ):
        continue
      norm_kind = (
          "def" if kind == "irreducible_def"
          else ("inductive" if kind.startswith("class") and "inductive" in kind
                else ("instance" if kind.startswith("instance") else kind))
      )
      decls.append((norm_kind, fqn, cur_line))
      if norm_kind in ("structure", "class", "inductive", "coinductive"):
        rest = m.group("rest") or ""
        has_where = bool(re.search(r"\bwhere\b", rest))
        stop_line = cur_line
        if not has_where and ":=" not in rest:
          for lidx in range(cur_line, min(cur_line + 24, len(masked_lines))):
            st = masked_lines[lidx].strip()
            if not st or _NEXT_CMD_LINE_RE.match(st) or (
                norm_kind in ("inductive", "coinductive") and st.startswith("|")
            ):
              break
            stop_line = lidx + 1
            if re.search(r"\bwhere\b", st):
              has_where = True
              break
            if ":=" in st:
              break
        if norm_kind in ("structure", "class") and has_where:
          raw_dl = masked_lines[cur_line - 1]
          decl_indent = len(raw_dl) - len(raw_dl.lstrip(" \t"))
          field_indent: int | None = None
          for lidx in range(stop_line, min(stop_line + 80, len(masked_lines))):
            raw_fl = masked_lines[lidx]
            if not (st := raw_fl.strip()):
              continue
            cur_indent = len(raw_fl) - len(raw_fl.lstrip(" \t"))
            if cur_indent <= decl_indent or st.startswith("deriving ") or _NEXT_CMD_LINE_RE.match(st):
              if st.startswith("@["):
                continue
              break
            if field_indent is not None and cur_indent != field_indent:
              if cur_indent < field_indent:
                break
              continue
            if (fm := _FIELD_LINE_RE.match(raw_fl)) and _has_depth0_field_colon(fm.group("ftail")):
              fname = fm.group("fname").replace("«", "").replace("»", "")
              if fname and fname not in LEAN_KEYWORDS:
                if field_indent is None:
                  field_indent = cur_indent
                if "private" not in (fm.group("fmods") or "").split():
                  decls.append(("field", f"{fqn}.{fname}", lidx + 1))
        elif norm_kind in ("inductive", "coinductive"):
          for lidx in range(stop_line, min(stop_line + 60, len(masked_lines))):
            raw_cl = masked_lines[lidx]
            if not (st := raw_cl.strip()):
              continue
            if (not raw_cl[0].isspace() and not st.startswith("|")) or _NEXT_CMD_LINE_RE.match(st) or st.startswith("deriving "):
              break
            if cm := _CTOR_LINE_RE.match(raw_cl):
              if cname := cm.group("cname").replace("«", "").replace("»", ""):
                decls.append(("constructor", f"{fqn}.{cname}", lidx + 1))
  return decls
