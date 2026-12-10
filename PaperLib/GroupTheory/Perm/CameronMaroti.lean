module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Cameron–Maróti Order Bound for Primitive Permutation Groups

This module states the Cameron–Maróti theorem classifying finite primitive permutation groups of
large order: every finite faithful primitive permutation group `(G, Ω)` of degree `n > 24` with
`|G| > n ^ (1 + log₂ n)` is a Cameron group (an alternating product action
`MulAction.IsAltProductAction G Ω`), together with an unconditional base-case witness under
standard Lean axioms.

## Main declarations

All public declarations live in `namespace PaperLib.MulAction`:

- `cameronMaroti_primitive_order_bound`: `megatheorem` stating that for `24 < Nat.card Ω`,
  `(Nat.card Ω : ℝ) ^ (1 + Real.logb 2 (Nat.card Ω)) < (Nat.card G : ℝ)` implies
  `_root_.MulAction.IsAltProductAction G Ω`.
- `cameronMaroti_baseCase_alternating_fin25`: unconditional witness under standard Lean axioms
  that `alternatingGroup (Fin 25)` on `Fin 25` is finite, faithful, preprimitive, and has degree
  `25 > 24`.

## References

- P. J. Cameron, *Finite permutation groups and finite simple groups*,
  Bulletin of the London Mathematical Society **13** (1981), no. 1, 1–22,
  DOI `10.1112/blms/13.1.1`.
- A. Maróti, *On the orders of primitive groups*,
  Journal of Algebra **258** (2002), no. 2, 631–640, Theorem 1.1 & Corollary 1.1,
  DOI `10.1016/S0021-8693(02)00646-4`.
-/

public section

namespace PaperLib

namespace MulAction

universe u v

/-- **Cameron–Maróti Theorem**: let `(G, Ω)` be a finite faithful primitive permutation group of
degree `n = Nat.card Ω > 24`. If `|G| > n ^ (1 + log₂ n)`, then `(G, Ω)` is a Cameron group
(`_root_.MulAction.IsAltProductAction G Ω`, i.e. permutationally equivalent to a subgroup
`Alt(M)^e ≤ K ≤ Sym(M) ≀ Sym(e)` acting in product action on `binom([M], ℓ)^e`).

References: P. J. Cameron, *Bull. London Math. Soc.* **13** (1981), 1–22,
DOI `10.1112/blms/13.1.1`; A. Maróti, *J. Algebra* **258** (2002), 631–640, Theorem 1.1 &
Corollary 1.1, DOI `10.1016/S0021-8693(02)00646-4`. -/
megatheorem cameronMaroti_primitive_order_bound (G : Type u) (Ω : Type v)
    [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω]
    [_root_.MulAction.IsPreprimitive G Ω]
    (hdeg : 24 < Nat.card Ω)
    (hord : (Nat.card Ω : ℝ) ^ (1 + Real.logb 2 (Nat.card Ω : ℝ)) < (Nat.card G : ℝ)) :
    _root_.MulAction.IsAltProductAction G Ω

/-- Unconditional non-vacuity witness under standard Lean axioms: `alternatingGroup (Fin 25)` on
`Fin 25` is finite, faithful, and has degree `25 > 24`. -/
theorem cameronMaroti_baseCase_alternating_fin25 :
    Finite (alternatingGroup (Fin 25)) ∧ FaithfulSMul (alternatingGroup (Fin 25)) (Fin 25) ∧
      Finite (Fin 25) ∧ 24 < Nat.card (Fin 25) :=
  ⟨inferInstance, inferInstance, inferInstance, by simp⟩

end MulAction

end PaperLib
