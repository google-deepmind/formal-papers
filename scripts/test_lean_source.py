#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for quoted names in the public declaration scanner."""

import unittest

import lean_source


class QuotedDeclarationTests(unittest.TestCase):
  def assert_declarations(self, src, expected):
    self.assertEqual(
        [(kind, name) for kind, name, _ in lean_source.scan_public_declarations(src)],
        expected,
    )

  def test_quoted_keyword_declaration(self):
    src = """module
public section
namespace Ordinal.Seq
@[expose]
noncomputable def «repeat» (n : Nat) := n
end Ordinal.Seq
"""
    self.assertEqual(
        lean_source.scan_public_declarations(src),
        [("def", "Ordinal.Seq.repeat", 5)],
    )
    self.assertEqual(lean_source.normalize_fqn("Ordinal.Seq.«repeat»"), "Ordinal.Seq.repeat")

  def test_quoted_scopes_and_visibility(self):
    self.assert_declarations(
        """module
namespace «outside.part»
def hidden : Nat := 0
public section «public section»
namespace «inner space»
public def «if» : Nat := 0
private def «private» : Nat := 1
protected def «result.with.dot» : Nat := 2
def _root_.«root name» : Nat := 3
end «inner space»
def «after inner» : Nat := 4
end «public section»
def «hidden after» : Nat := 5
end «outside.part»
public def «after all» : Nat := 6
""",
        [
            ("def", "outside.part.inner space.if"),
            ("def", "outside.part.inner space.result.with.dot"),
            ("def", "root name"),
            ("def", "outside.part.after inner"),
            ("def", "after all"),
        ],
    )

  def test_comments_strings_and_unicode_offsets(self):
    self.assert_declarations(
        """module
public section
namespace X
-- Non-ASCII source offset: 𐐷
def «name /- not comment -/ -- yes» : Nat := 1
/- nested /- def «fake1» : Nat := 0 -/
def «fake2» : Nat := 0
-/
def s : String := "def «fake3» : Nat := 0"
def raw : String := r###"
def «fake4» : Nat := 0
namespace «fake»
"###
-- def «fake5» : Nat := 0
def «plain» : Nat := 2
end X
""",
        [
            ("def", "X.name /- not comment -/ -- yes"),
            ("def", "X.s"),
            ("def", "X.raw"),
            ("def", "X.plain"),
        ],
    )

  def test_direct_quoted_alias(self):
    self.assert_declarations(
        """module
public section
namespace «A.B»
alias «single,quoted» := existing
alias regularAlias := existing
end «A.B»
""",
        [("alias", "A.B.single,quoted"), ("alias", "A.B.regularAlias")],
    )

  def test_ordinary_names(self):
    self.assert_declarations(
        """module
public section
namespace A.B
structure S where
  field : Nat
inductive I where
  | a : I
  | b : Nat → I
def regular := 0
private def hidden := 0
alias simpleAlias := existing
end A.B
""",
        [
            ("structure", "A.B.S"),
            ("field", "A.B.S.field"),
            ("inductive", "A.B.I"),
            ("constructor", "A.B.I.a"),
            ("constructor", "A.B.I.b"),
            ("def", "A.B.regular"),
            ("alias", "A.B.simpleAlias"),
        ],
    )

  def test_multiline_and_unclosed_quotes(self):
    self.assert_declarations(
        """module
public section
def «multiline
def forged : Nat := 0
» : Nat := 0
def actual := 1
""",
        [("def", "actual")],
    )
    bad = "module\npublic section\ndef «unclosed\ndef fake := 0\n"
    self.assertFalse(lean_source.has_balanced_comments_and_strings(bad))
    self.assertEqual(lean_source.scan_public_declarations(bad), [])

  def test_global_mask_is_preserved(self):
    src = "def «repeat» (n : Nat) := n"
    self.assertEqual(
        lean_source.strip_comments_and_strings(src),
        "def «      » (n : Nat) := n",
    )
    self.assertEqual(lean_source.strip_comments_and_strings(src, mask_strings=False), src)


if __name__ == "__main__":
  unittest.main()
