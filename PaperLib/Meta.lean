module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Meta.Linters

/-!
# `PaperLib.Meta`

Lightweight metaprogramming and linter prelude for `PaperLib`.
Re-exports the `megatheorem` declaration command and
`@[megatheorem_corollary]` tag (`PaperLib.Meta.Megatheorem`), and repository
linters (`PaperLib.Meta.Linters`: `SorryStatement`, `StructurePropField`,
`ForbidAxioms`, and `UnusedPropHyp`).
-/

@[expose] public section
