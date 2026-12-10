module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import PaperLib.Meta.Megatheorem

/-!
# The Liebeck–Praeger–Saxl O'Nan–Scott Classification Theorem

This module states the Liebeck–Praeger–Saxl O'Nan–Scott classification theorem for finite faithful
primitive permutation groups as a universe-polymorphic `megatheorem` over the eight canonical
structural types defined in `PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types`, together
with a convenient `@[megatheorem_corollary]` specialization and unconditional base-case witnesses
under standard Lean axioms.

## Main declarations

All public declarations live in `namespace PaperLib.MulAction`:

- `oNanScott_classification`: the Liebeck–Praeger–Saxl O'Nan–Scott classification theorem
  (`MulAction.ONanScottTheoremStatement.{u, v}`).
- `existsUnique_isOfONanScottType`: `@[megatheorem_corollary]` unpacking
  `oNanScott_classification` for any finite faithful preprimitive action `(G, Ω)` with
  `Nontrivial Ω`.
- `oNanScott_baseCase_alternating_finFive`: unconditional witness under standard Lean axioms that
  the natural action of `alternatingGroup (Fin 5)` on `Fin 5` is finite, faithful, and
  preprimitive on a nontrivial domain.

## References

- M. W. Liebeck, C. E. Praeger, and J. Saxl, *On the O'Nan–Scott theorem for finite primitive
  permutation groups*, Journal of the Australian Mathematical Society (Series A) **44** (1988),
  no. 3, 389–396, DOI `10.1017/S144678870003216X`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer, 1996, Theorem 4.1A, DOI `10.1007/978-1-4612-0731-3`.
-/

public section

namespace PaperLib

namespace MulAction

universe u v

/-- **The Liebeck–Praeger–Saxl O'Nan–Scott Theorem**: every finite faithful primitive permutation
group `(G, Ω)` with `|Ω| ≥ 2` belongs to a unique one of the eight Liebeck–Praeger–Saxl
structural types (`HA`, `AS`, `SD`, `CD`, `HS`, `HC`, `PA`, `TW`).

Reference: M. W. Liebeck, C. E. Praeger, and J. Saxl, *On the O'Nan–Scott theorem for finite
primitive permutation groups*, J. Austral. Math. Soc. Ser. A **44** (1988), no. 3, 389–396,
DOI `10.1017/S144678870003216X`. -/
megatheorem oNanScott_classification : _root_.MulAction.ONanScottTheoremStatement.{u, v}

/-- Every finite faithful preprimitive permutation group `(G, Ω)` on a nontrivial finite set
belongs to a unique Liebeck–Praeger–Saxl O'Nan–Scott type. -/
@[megatheorem_corollary]
theorem existsUnique_isOfONanScottType (G : Type u) (Ω : Type v) [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [Finite Ω]
    [_root_.MulAction.IsPreprimitive G Ω] :
    ∃! t : _root_.MulAction.ONanScottType, _root_.MulAction.IsOfONanScottType t G Ω :=
  oNanScott_classification.{u, v} G Ω

/-- Unconditional non-vacuity witness under standard Lean axioms: the natural action of
`alternatingGroup (Fin 5)` on `Fin 5` satisfies all hypotheses of
`existsUnique_isOfONanScottType`. -/
theorem oNanScott_baseCase_alternating_finFive :
    Finite (alternatingGroup (Fin 5)) ∧ FaithfulSMul (alternatingGroup (Fin 5)) (Fin 5) ∧
      Nontrivial (Fin 5) ∧ Finite (Fin 5) ∧
      _root_.MulAction.IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    _root_.MulAction.almostSimple_primitive_witness_alternatingGroup_fin_five.right.left⟩

end MulAction

end PaperLib
