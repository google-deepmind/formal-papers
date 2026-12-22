module

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import PaperLib.Algebra.TwoDimAlgebra.CanonicalForms
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.TwoDimAlgebra.ClassificationCharNe
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras over Real Quadratically and Cubically Closed Fields

Defines sign-flipped matrices (`mscA2Neg`, `mscA6Neg`, `mscA11Neg`), 15 real canonical forms
(`CanonicalFormReal`) with `IsNormalized` and `SameClass`, ordered-field uniqueness,
`IsRealQuadCubicClosedField` (`ℝ`/`ℚ` witnesses), and complete classification theorems.

## Main declarations
- `TwoDimAlgebra.StructMatrix`: `mscA2Neg`, `mscA6Neg`, `mscA11Neg`, `mscA2NegSignFlipAlgEquiv`,
  `mscA6NegSignFlipAlgEquiv`, `CanonicalFormReal`, `CanonicalFormReal.toStructMatrix`,
  `CanonicalFormReal.IsNormalized`, `CanonicalFormReal.SameClass`, `sameClass_of_algEquiv`,
  `nonempty_algEquiv_iff_sameClass`, `eq_of_algEquiv_of_isNormalized`,
  `nonempty_algEquiv_iff_eq_of_isNormalized`, `exists_changeBasis_canonicalFormReal`,
  `exists_algEquiv_canonicalFormReal`, `existsUnique_canonicalFormReal`
- `TwoDimAlgebra`: `IsRealQuadCubicClosedField`, `isRealQuadCubicClosedField_real`,
  `exists_isRealQuadCubicClosedField`, `not_isRealQuadCubicClosedField_rat`,
  `exists_algEquiv_canonicalFormReal`, `existsUnique_canonicalFormReal`,
  `existsUnique_canonicalFormReal_real`

## References

* U. A. Rozikov, M. V. Velasco, B. A. Narkuziev, *Classification in a rotational flow of
  two-dimensional algebras*, arXiv:2204.13910 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace TwoDimAlgebra
namespace StructMatrix

/-! ### Sign-flipped canonical structure-constants matrices -/

section NegCanonical
variable {R : Type*} [CommRing R]
private theorem lt1 {M : StructMatrix R} {x : R} (h : M.α₁ + M.β₂ = x) : M.leftTrace₁ = x := h

private theorem lt2 {M : StructMatrix R} {x : R} (h : M.α₃ + M.β₄ = x) : M.leftTrace₂ = x := h

private theorem rt1 {M : StructMatrix R} {x : R} (h : M.α₁ + M.β₃ = x) : M.rightTrace₁ = x := h

private theorem rt2 {M : StructMatrix R} {x : R} (h : M.α₂ + M.β₄ = x) : M.rightTrace₂ = x := h

private theorem tdet {M : StructMatrix R} {x : R}
    (h : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = x) : M.traceDet = x := h

/-- Sign-flipped canonical matrix `A₂⁻(α₁, β₁, β₂)` with `α₄ = -1` over an ordered ring. -/
def mscA2Neg (α₁ β₁ β₂ : R) : StructMatrix R := ⟨α₁, 0, 0, -1, β₁, β₂, 1 - α₁, 0⟩

/-- Sign-flipped canonical matrix `A₆⁻(α₁, β₁)` with `α₄ = -1` over an ordered ring. -/
def mscA6Neg (α₁ β₁ : R) : StructMatrix R := ⟨α₁, 0, 0, -1, β₁, 1 - α₁, -α₁, 0⟩
variable {α₁ β₁ β₂ : R}
@[simp, grind =] theorem mscA2Neg_α₁ : (mscA2Neg α₁ β₁ β₂).α₁ = α₁ := rfl

@[simp, grind =] theorem mscA2Neg_α₂ : (mscA2Neg α₁ β₁ β₂).α₂ = 0 := rfl

@[simp, grind =] theorem mscA2Neg_α₃ : (mscA2Neg α₁ β₁ β₂).α₃ = 0 := rfl

@[simp, grind =] theorem mscA2Neg_α₄ : (mscA2Neg α₁ β₁ β₂).α₄ = -1 := rfl

@[simp, grind =] theorem mscA2Neg_β₁ : (mscA2Neg α₁ β₁ β₂).β₁ = β₁ := rfl

@[simp, grind =] theorem mscA2Neg_β₂ : (mscA2Neg α₁ β₁ β₂).β₂ = β₂ := rfl

@[simp, grind =] theorem mscA2Neg_β₃ : (mscA2Neg α₁ β₁ β₂).β₃ = 1 - α₁ := rfl

@[simp, grind =] theorem mscA2Neg_β₄ : (mscA2Neg α₁ β₁ β₂).β₄ = 0 := rfl

@[simp, grind =] theorem mscA2Neg_leftTrace₁ : (mscA2Neg α₁ β₁ β₂).leftTrace₁ = α₁ + β₂ := rfl

@[simp, grind =] theorem mscA2Neg_leftTrace₂ : (mscA2Neg α₁ β₁ β₂).leftTrace₂ = 0 := lt2 (by simp)

@[simp, grind =] theorem mscA2Neg_rightTrace₁ : (mscA2Neg α₁ β₁ β₂).rightTrace₁ = 1 :=
  rt1 (by simp)

@[simp, grind =] theorem mscA2Neg_rightTrace₂ : (mscA2Neg α₁ β₁ β₂).rightTrace₂ = 0 :=
  rt2 (by simp)

@[simp, grind =] theorem mscA2Neg_traceDet : (mscA2Neg α₁ β₁ β₂).traceDet = 0 := tdet (by simp)

/-- `mscA2Neg` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA2Neg [Nontrivial R] (α₁ β₁ β₂ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA2Neg α₁ β₁ β₂).Alg := by rw [isNonZeroMul_alg_iff]; simp

@[simp, grind =] theorem mscA6Neg_α₁ : (mscA6Neg α₁ β₁).α₁ = α₁ := rfl

@[simp, grind =] theorem mscA6Neg_α₂ : (mscA6Neg α₁ β₁).α₂ = 0 := rfl

@[simp, grind =] theorem mscA6Neg_α₃ : (mscA6Neg α₁ β₁).α₃ = 0 := rfl

@[simp, grind =] theorem mscA6Neg_α₄ : (mscA6Neg α₁ β₁).α₄ = -1 := rfl

@[simp, grind =] theorem mscA6Neg_β₁ : (mscA6Neg α₁ β₁).β₁ = β₁ := rfl

@[simp, grind =] theorem mscA6Neg_β₂ : (mscA6Neg α₁ β₁).β₂ = 1 - α₁ := rfl

@[simp, grind =] theorem mscA6Neg_β₃ : (mscA6Neg α₁ β₁).β₃ = -α₁ := rfl

@[simp, grind =] theorem mscA6Neg_β₄ : (mscA6Neg α₁ β₁).β₄ = 0 := rfl

@[simp, grind =] theorem mscA6Neg_leftTrace₁ : (mscA6Neg α₁ β₁).leftTrace₁ = 1 := lt1 (by simp)

@[simp, grind =] theorem mscA6Neg_leftTrace₂ : (mscA6Neg α₁ β₁).leftTrace₂ = 0 := lt2 (by simp)

@[simp, grind =] theorem mscA6Neg_rightTrace₁ : (mscA6Neg α₁ β₁).rightTrace₁ = 0 := rt1 (by simp)

@[simp, grind =] theorem mscA6Neg_rightTrace₂ : (mscA6Neg α₁ β₁).rightTrace₂ = 0 := rt2 (by simp)

@[simp, grind =] theorem mscA6Neg_traceDet : (mscA6Neg α₁ β₁).traceDet = 0 := tdet (by simp)

/-- `mscA6Neg` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA6Neg [Nontrivial R] (α₁ β₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA6Neg α₁ β₁).Alg := by rw [isNonZeroMul_alg_iff]; simp
variable (R)
/-- Sign-flipped sporadic canonical matrix `A₁₁⁻` with `β₁ = -1` over an ordered ring. -/
def mscA11Neg : StructMatrix R := ⟨0, 1, 1, 0, -1, 0, 0, -1⟩

@[simp, grind =] theorem mscA11Neg_α₁ : (mscA11Neg R).α₁ = 0 := rfl

@[simp, grind =] theorem mscA11Neg_α₂ : (mscA11Neg R).α₂ = 1 := rfl

@[simp, grind =] theorem mscA11Neg_α₃ : (mscA11Neg R).α₃ = 1 := rfl

@[simp, grind =] theorem mscA11Neg_α₄ : (mscA11Neg R).α₄ = 0 := rfl

@[simp, grind =] theorem mscA11Neg_β₁ : (mscA11Neg R).β₁ = -1 := rfl

@[simp, grind =] theorem mscA11Neg_β₂ : (mscA11Neg R).β₂ = 0 := rfl

@[simp, grind =] theorem mscA11Neg_β₃ : (mscA11Neg R).β₃ = 0 := rfl

@[simp, grind =] theorem mscA11Neg_β₄ : (mscA11Neg R).β₄ = -1 := rfl

@[simp, grind =] theorem mscA11Neg_leftTrace₁ : (mscA11Neg R).leftTrace₁ = 0 := lt1 (by simp)

@[simp, grind =] theorem mscA11Neg_leftTrace₂ : (mscA11Neg R).leftTrace₂ = 0 := lt2 (by simp)

@[simp, grind =] theorem mscA11Neg_rightTrace₁ : (mscA11Neg R).rightTrace₁ = 0 := rt1 (by simp)

@[simp, grind =] theorem mscA11Neg_rightTrace₂ : (mscA11Neg R).rightTrace₂ = 0 := rt2 (by simp)

@[simp, grind =] theorem mscA11Neg_traceDet : (mscA11Neg R).traceDet = 0 := tdet (by simp)

/-- `mscA11Neg` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA11Neg [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (mscA11Neg R).Alg := by rw [isNonZeroMul_alg_iff]; simp
end NegCanonical

/-! ### Sign-flip equivalences for `mscA2Neg` and `mscA6Neg` -/

section NegSignFlip
variable {F : Type*} [Field F]
private theorem cb_diagNeg (M : StructMatrix F) : M.changeBasis (gl2Mk 1 0 0 (-1) (by simp)) =
    ⟨M.α₁, -M.α₂, -M.α₃, M.α₄, -M.β₁, M.β₂, M.β₃, -M.β₄⟩ := by
  ext <;> simp [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄]

/-- Basis change by `diag(1, -1)` negates `β₁` in `mscA2Neg`. -/
theorem mscA2Neg_changeBasis_diagNeg (α₁ β₁ β₂ : F) :
    (mscA2Neg α₁ β₁ β₂).changeBasis (gl2Mk 1 0 0 (-1) (by simp)) = mscA2Neg α₁ (-β₁) β₂ :=
  (cb_diagNeg _).trans (by ext <;> simp)

/-- Basis change by `diag(1, -1)` negates `β₁` in `mscA6Neg`. -/
theorem mscA6Neg_changeBasis_diagNeg (α₁ β₁ : F) :
    (mscA6Neg α₁ β₁).changeBasis (gl2Mk 1 0 0 (-1) (by simp)) = mscA6Neg α₁ (-β₁) :=
  (cb_diagNeg _).trans (by ext <;> simp)

private theorem diagNeg_coords {M N : StructMatrix F}
    (h : M.changeBasis (gl2Mk 1 0 0 (-1) (by simp)) = N) :
    let e := h ▸ M.changeBasisAlgEquiv (gl2Mk 1 0 0 (-1) (by simp))
    (∀ u : M.Alg, (e u).fst = u.fst ∧ (e u).snd = -u.snd) ∧
    (∀ v : N.Alg, (e.symm v).fst = v.fst ∧ (e.symm v).snd = -v.snd) := by subst h; simp

/-- Sign-flip algebra equivalence `(mscA2Neg α₁ β₁ β₂).Alg ≃ₙₐ[F] (mscA2Neg α₁ (-β₁) β₂).Alg`. -/
def mscA2NegSignFlipAlgEquiv (α₁ β₁ β₂ : F) :
    (mscA2Neg α₁ β₁ β₂).Alg ≃ₙₐ[F] (mscA2Neg α₁ (-β₁) β₂).Alg :=
  mscA2Neg_changeBasis_diagNeg α₁ β₁ β₂ ▸
    (mscA2Neg α₁ β₁ β₂).changeBasisAlgEquiv (gl2Mk 1 0 0 (-1) (by simp))

/-- Sign-flip algebra equivalence `(mscA6Neg α₁ β₁).Alg ≃ₙₐ[F] (mscA6Neg α₁ (-β₁)).Alg`. -/
def mscA6NegSignFlipAlgEquiv (α₁ β₁ : F) :
    (mscA6Neg α₁ β₁).Alg ≃ₙₐ[F] (mscA6Neg α₁ (-β₁)).Alg :=
  mscA6Neg_changeBasis_diagNeg α₁ β₁ ▸
    (mscA6Neg α₁ β₁).changeBasisAlgEquiv (gl2Mk 1 0 0 (-1) (by simp))
variable (α₁ β₁ β₂ : F)
@[simp, grind =] theorem mscA2NegSignFlipAlgEquiv_apply_fst (u : (mscA2Neg α₁ β₁ β₂).Alg) :
    (mscA2NegSignFlipAlgEquiv α₁ β₁ β₂ u).fst = u.fst := ((diagNeg_coords _).1 u).1

@[simp, grind =] theorem mscA2NegSignFlipAlgEquiv_apply_snd (u : (mscA2Neg α₁ β₁ β₂).Alg) :
    (mscA2NegSignFlipAlgEquiv α₁ β₁ β₂ u).snd = -u.snd := ((diagNeg_coords _).1 u).2

@[simp, grind =] theorem mscA2NegSignFlipAlgEquiv_symm_apply_fst
    (v : (mscA2Neg α₁ (-β₁) β₂).Alg) :
    ((mscA2NegSignFlipAlgEquiv α₁ β₁ β₂).symm v).fst = v.fst := ((diagNeg_coords _).2 v).1

@[simp, grind =] theorem mscA2NegSignFlipAlgEquiv_symm_apply_snd
    (v : (mscA2Neg α₁ (-β₁) β₂).Alg) :
    ((mscA2NegSignFlipAlgEquiv α₁ β₁ β₂).symm v).snd = -v.snd := ((diagNeg_coords _).2 v).2

@[simp, grind =] theorem mscA6NegSignFlipAlgEquiv_apply_fst (u : (mscA6Neg α₁ β₁).Alg) :
    (mscA6NegSignFlipAlgEquiv α₁ β₁ u).fst = u.fst := ((diagNeg_coords _).1 u).1

@[simp, grind =] theorem mscA6NegSignFlipAlgEquiv_apply_snd (u : (mscA6Neg α₁ β₁).Alg) :
    (mscA6NegSignFlipAlgEquiv α₁ β₁ u).snd = -u.snd := ((diagNeg_coords _).1 u).2

@[simp, grind =] theorem mscA6NegSignFlipAlgEquiv_symm_apply_fst (v : (mscA6Neg α₁ (-β₁)).Alg) :
    ((mscA6NegSignFlipAlgEquiv α₁ β₁).symm v).fst = v.fst := ((diagNeg_coords _).2 v).1

@[simp, grind =] theorem mscA6NegSignFlipAlgEquiv_symm_apply_snd (v : (mscA6Neg α₁ (-β₁)).Alg) :
    ((mscA6NegSignFlipAlgEquiv α₁ β₁).symm v).snd = -v.snd := ((diagNeg_coords _).2 v).2
end NegSignFlip

/-! ### Real canonical form tags, normalization, and equivalence -/

/-- Canonical form tags (`A₁`–`A₁₅`) for nontrivial two-dimensional algebras over real
quadratically and cubically closed fields. -/
inductive CanonicalFormReal (R : Type*) where
  /-- Stratum I family `A₁(α₁, α₂, α₄, β₁)`. -/ | a1 (α₁ α₂ α₄ β₁ : R)
  /-- Stratum IIa family `A₂(α₁, β₁, β₂)` (`α₄ = 1`). -/ | a2 (α₁ β₁ β₂ : R)
  /-- Stratum IIa family `A₂⁻(α₁, β₁, β₂)` (`α₄ = -1`). -/ | a3 (α₁ β₁ β₂ : R)
  /-- Stratum IIa family `A₃(β₁, β₂)`. -/ | a4 (β₁ β₂ : R)
  /-- Stratum IIa family `A₄(α₁, β₂)`. -/ | a5 (α₁ β₂ : R)
  /-- Stratum IIa family `A₅(α₁)`. -/ | a6 (α₁ : R)
  /-- Stratum IIb family `A₆(α₁, β₁)` (`α₄ = 1`). -/ | a7 (α₁ β₁ : R)
  /-- Stratum IIb family `A₆⁻(α₁, β₁)` (`α₄ = -1`). -/ | a8 (α₁ β₁ : R)
  /-- Stratum IIb family `A₇(β₁)`. -/ | a9 (β₁ : R)
  /-- Stratum IIb family `A₈(α₁)`. -/ | a10 (α₁ : R)
  /-- Stratum IIb sporadic class `A₉`. -/ | a11
  /-- Stratum III sporadic class `A₁₁`. -/ | a12
  /-- Stratum III sporadic class `A₁₁⁻`. -/ | a13
  /-- Stratum III sporadic class `A₁₀`. -/ | a14
  /-- Stratum III sporadic class `A₁₂`. -/ | a15

namespace CanonicalFormReal
/-- Structure-constants matrix associated to a real canonical form tag. -/
def toStructMatrix {F : Type*} [Field F] : CanonicalFormReal F → StructMatrix F
  | a1 α₁ α₂ α₄ β₁ => mscA1 α₁ α₂ α₄ β₁ | a2 α₁ β₁ β₂ => mscA2 α₁ β₁ β₂ | a6 α₁ => mscA5 α₁
  | a3 α₁ β₁ β₂ => mscA2Neg α₁ β₁ β₂ | a4 β₁ β₂ => mscA3 β₁ β₂ | a5 α₁ β₂ => mscA4 α₁ β₂
  | a7 α₁ β₁ => mscA6 α₁ β₁ | a8 α₁ β₁ => mscA6Neg α₁ β₁ | a9 β₁ => mscA7 β₁ | a10 α₁ => mscA8 α₁
  | a11 => mscA9 F | a12 => mscA11 F | a13 => mscA11Neg F | a14 => mscA10 F | a15 => mscA12 F
section ToStructMatrixSimp
variable {F : Type*} [Field F] {α₁ α₂ α₄ β₁ β₂ : F}
@[simp, grind =] theorem toStructMatrix_a1 :
    (a1 α₁ α₂ α₄ β₁).toStructMatrix = mscA1 α₁ α₂ α₄ β₁ := rfl

@[simp, grind =] theorem toStructMatrix_a2 : (a2 α₁ β₁ β₂).toStructMatrix = mscA2 α₁ β₁ β₂ := rfl

@[simp, grind =] theorem toStructMatrix_a3 :
    (a3 α₁ β₁ β₂).toStructMatrix = mscA2Neg α₁ β₁ β₂ := rfl

@[simp, grind =] theorem toStructMatrix_a4 : (a4 β₁ β₂).toStructMatrix = mscA3 β₁ β₂ := rfl

@[simp, grind =] theorem toStructMatrix_a5 : (a5 α₁ β₂).toStructMatrix = mscA4 α₁ β₂ := rfl

@[simp, grind =] theorem toStructMatrix_a6 : (a6 α₁).toStructMatrix = mscA5 α₁ := rfl

@[simp, grind =] theorem toStructMatrix_a7 : (a7 α₁ β₁).toStructMatrix = mscA6 α₁ β₁ := rfl

@[simp, grind =] theorem toStructMatrix_a8 : (a8 α₁ β₁).toStructMatrix = mscA6Neg α₁ β₁ := rfl

@[simp, grind =] theorem toStructMatrix_a9 : (a9 β₁).toStructMatrix = mscA7 β₁ := rfl

@[simp, grind =] theorem toStructMatrix_a10 : (a10 α₁).toStructMatrix = mscA8 α₁ := rfl

@[simp, grind =] theorem toStructMatrix_a11 : (@a11 F).toStructMatrix = mscA9 F := rfl

@[simp, grind =] theorem toStructMatrix_a12 : (@a12 F).toStructMatrix = mscA11 F := rfl

@[simp, grind =] theorem toStructMatrix_a13 : (@a13 F).toStructMatrix = mscA11Neg F := rfl

@[simp, grind =] theorem toStructMatrix_a14 : (@a14 F).toStructMatrix = mscA10 F := rfl

@[simp, grind =] theorem toStructMatrix_a15 : (@a15 F).toStructMatrix = mscA12 F := rfl

/-- Every `CanonicalFormReal` algebra has nonzero multiplication. -/
theorem isNonZeroMul (c : CanonicalFormReal F) :
    NonAssocAlgebra.IsNonZeroMul c.toStructMatrix.Alg := by
  cases c <;> first | exact isNonZeroMul_mscA1 _ _ _ _ | exact isNonZeroMul_mscA4 _ _ |
    exact isNonZeroMul_mscA8 _ | (rw [isNonZeroMul_alg_iff]; simp)
end ToStructMatrixSimp
/-- Sign-normalization predicate on `CanonicalFormReal R`: `0 ≤ β₁` on `a2`, `a3`, `a7`, `a8`. -/
def IsNormalized {R : Type*} [LE R] [Zero R] : CanonicalFormReal R → Prop
  | a2 _ β₁ _ | a3 _ β₁ _ | a7 _ β₁ | a8 _ β₁ => 0 ≤ β₁
  | _ => True
section IsNormalizedSimp
variable {R : Type*} [LE R] [Zero R] {α₁ α₂ α₄ β₁ β₂ : R}
@[simp, grind =] theorem isNormalized_a1 : (a1 α₁ α₂ α₄ β₁).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a2 : (a2 α₁ β₁ β₂).IsNormalized ↔ 0 ≤ β₁ := .rfl

@[simp, grind =] theorem isNormalized_a3 : (a3 α₁ β₁ β₂).IsNormalized ↔ 0 ≤ β₁ := .rfl

@[simp, grind =] theorem isNormalized_a4 : (a4 β₁ β₂).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a5 : (a5 α₁ β₂).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a6 : (a6 α₁).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a7 : (a7 α₁ β₁).IsNormalized ↔ 0 ≤ β₁ := .rfl

@[simp, grind =] theorem isNormalized_a8 : (a8 α₁ β₁).IsNormalized ↔ 0 ≤ β₁ := .rfl

@[simp, grind =] theorem isNormalized_a9 : (a9 β₁).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a10 : (a10 α₁).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a11 : (a11 : CanonicalFormReal R).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a12 : (a12 : CanonicalFormReal R).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a13 : (a13 : CanonicalFormReal R).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a14 : (a14 : CanonicalFormReal R).IsNormalized ↔ True := .rfl

@[simp, grind =] theorem isNormalized_a15 : (a15 : CanonicalFormReal R).IsNormalized ↔ True := .rfl
end IsNormalizedSimp
/-- Equivalence relation on `CanonicalFormReal R` identifying `±β₁` on `a2`, `a3`, `a7`, `a8`. -/
def SameClass {R : Type*} [CommRing R] : CanonicalFormReal R → CanonicalFormReal R → Prop
  | a2 α₁ β₁ β₂, a2 α₁' β₁' β₂' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂'
  | a3 α₁ β₁ β₂, a3 α₁' β₁' β₂' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂'
  | a7 α₁ β₁, a7 α₁' β₁' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁')
  | a8 α₁ β₁, a8 α₁' β₁' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁')
  | c₁, c₂ => c₁ = c₂
section SameClassAPI
variable {R : Type*} [CommRing R]
/-- Reflexivity of `CanonicalFormReal.SameClass`. -/
@[simp] theorem sameClass_refl (c : CanonicalFormReal R) : c.SameClass c := by
  cases c <;> simp [SameClass]

/-- Equality implies `CanonicalFormReal.SameClass`. -/
theorem sameClass_of_eq {c₁ c₂ : CanonicalFormReal R} (h : c₁ = c₂) : c₁.SameClass c₂ :=
  h ▸ sameClass_refl c₁

@[simp, grind =] theorem sameClass_a1_iff (α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁' : R) :
    (a1 α₁ α₂ α₄ β₁).SameClass (a1 α₁' α₂' α₄' β₁') ↔
      α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁' := by simp [SameClass]

@[simp, grind =] theorem sameClass_a2_iff (α₁ β₁ β₂ α₁' β₁' β₂' : R) :
    (a2 α₁ β₁ β₂).SameClass (a2 α₁' β₁' β₂') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂' := .rfl

@[simp, grind =] theorem sameClass_a3_iff (α₁ β₁ β₂ α₁' β₁' β₂' : R) :
    (a3 α₁ β₁ β₂).SameClass (a3 α₁' β₁' β₂') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂' := .rfl

@[simp, grind =] theorem sameClass_a4_iff (β₁ β₂ β₁' β₂' : R) :
    (a4 β₁ β₂).SameClass (a4 β₁' β₂') ↔ β₁ = β₁' ∧ β₂ = β₂' := by simp [SameClass]

@[simp, grind =] theorem sameClass_a5_iff (α₁ β₂ α₁' β₂' : R) :
    (a5 α₁ β₂).SameClass (a5 α₁' β₂') ↔ α₁ = α₁' ∧ β₂ = β₂' := by simp [SameClass]

@[simp, grind =] theorem sameClass_a6_iff (α₁ α₁' : R) :
    (a6 α₁).SameClass (a6 α₁') ↔ α₁ = α₁' := by simp [SameClass]

@[simp, grind =] theorem sameClass_a7_iff (α₁ β₁ α₁' β₁' : R) :
    (a7 α₁ β₁).SameClass (a7 α₁' β₁') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') := Iff.rfl

@[simp, grind =] theorem sameClass_a8_iff (α₁ β₁ α₁' β₁' : R) :
    (a8 α₁ β₁).SameClass (a8 α₁' β₁') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') := Iff.rfl

@[simp, grind =] theorem sameClass_a9_iff (β₁ β₁' : R) :
    (a9 β₁).SameClass (a9 β₁') ↔ β₁ = β₁' := by simp [SameClass]

@[simp, grind =] theorem sameClass_a10_iff (α₁ α₁' : R) :
    (a10 α₁).SameClass (a10 α₁') ↔ α₁ = α₁' := by simp [SameClass]

/-- Symmetry of `CanonicalFormReal.SameClass`. -/
theorem sameClass_symm {c₁ c₂ : CanonicalFormReal R} (h : c₁.SameClass c₂) : c₂.SameClass c₁ := by
  cases c₁ <;> cases c₂ <;> first | exact h.symm |
    (rcases h with ⟨rfl, h | h, rfl⟩ <;> simp [h]) | (rcases h with ⟨rfl, h | h⟩ <;> simp [h])

/-- Transitivity of `CanonicalFormReal.SameClass`. -/
theorem sameClass_trans {c₁ c₂ c₃ : CanonicalFormReal R} (h₁₂ : c₁.SameClass c₂)
    (h₂₃ : c₂.SameClass c₃) : c₁.SameClass c₃ := by
  cases c₁ <;> cases c₂ <;> first | exact h₁₂ ▸ h₂₃ | (cases c₃ <;> first | (cases h₂₃; done) |
    (rcases h₁₂ with ⟨rfl, h₁, rfl⟩; rcases h₂₃ with ⟨rfl, h₂, rfl⟩
     rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂]) |
    (rcases h₁₂ with ⟨rfl, h₁ | h₁⟩ <;> rcases h₂₃ with ⟨rfl, h₂ | h₂⟩ <;> simp [h₁, h₂]))

/-- Negating `β₁` preserves `SameClass` on `a2`. -/
theorem sameClass_a2_neg (α₁ β₁ β₂ : R) : (a2 α₁ β₁ β₂).SameClass (a2 α₁ (-β₁) β₂) := by simp

/-- Negating `β₁` preserves `SameClass` on `a3`. -/
theorem sameClass_a3_neg (α₁ β₁ β₂ : R) : (a3 α₁ β₁ β₂).SameClass (a3 α₁ (-β₁) β₂) := by simp

/-- Negating `β₁` preserves `SameClass` on `a7`. -/
theorem sameClass_a7_neg (α₁ β₁ : R) : (a7 α₁ β₁).SameClass (a7 α₁ (-β₁)) := by simp

/-- Negating `β₁` preserves `SameClass` on `a8`. -/
theorem sameClass_a8_neg (α₁ β₁ : R) : (a8 α₁ β₁).SameClass (a8 α₁ (-β₁)) := by simp
end SameClassAPI
/-- Equivalent `CanonicalFormReal` tags yield isomorphic algebras. -/
theorem algEquiv_of_sameClass {F : Type*} [Field F] {c₁ c₂ : CanonicalFormReal F}
    (h : c₁.SameClass c₂) : Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) := by
  cases c₁ <;> cases c₂ <;> first | exact h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩ |
    (rcases h with ⟨rfl, rfl | rfl, rfl⟩
     exacts [⟨.refl F _⟩, ⟨(mscA2NegBeta1AlgEquiv _ _ _).symm⟩]) |
    (rcases h with ⟨rfl, rfl | rfl, rfl⟩
     exacts [⟨.refl F _⟩, ⟨(mscA2NegSignFlipAlgEquiv _ _ _).symm⟩]) |
    (rcases h with ⟨rfl, rfl | rfl⟩; exacts [⟨.refl F _⟩, ⟨(mscA6NegBeta1AlgEquiv _ _).symm⟩]) |
    (rcases h with ⟨rfl, rfl | rfl⟩; exacts [⟨.refl F _⟩, ⟨(mscA6NegSignFlipAlgEquiv _ _).symm⟩])

/-- Normalized `CanonicalFormReal` tags over a strict ordered ring are equivalent iff equal. -/
theorem sameClass_iff_eq_of_isNormalized {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {c₁ c₂ : CanonicalFormReal R}
    (h₁ : c₁.IsNormalized) (h₂ : c₂.IsNormalized) : c₁.SameClass c₂ ↔ c₁ = c₂ := by
  refine ⟨fun hsc ↦ ?_, fun h ↦ h ▸ sameClass_refl c₁⟩
  cases c₁ <;> cases c₂ <;> first | exact hsc |
    (rcases hsc with ⟨rfl, hβ, rfl⟩; congr 1; simp at h₁ h₂; cases hβ <;> linarith) |
    (rcases hsc with ⟨rfl, hβ⟩; congr 1; simp at h₁ h₂; cases hβ <;> linarith)

/-- Positive witness for `CanonicalFormReal.IsNormalized` and `SameClass` over `ℚ`. -/
theorem isNormalized_a3_rat_pos : (a3 (0 : ℚ) 1 0).IsNormalized ∧
    (a3 (0 : ℚ) 1 0).SameClass (a3 0 (-1) 0) := ⟨by norm_num, sameClass_a3_neg 0 1 0⟩

/-- Negative witness for `CanonicalFormReal.IsNormalized` and `SameClass` over `ℚ`. -/
theorem not_isNormalized_a3_rat_neg : ¬ (a3 (0 : ℚ) (-1) 0).IsNormalized ∧
    ¬ (a3 (0 : ℚ) 1 0).SameClass (a2 0 1 0) := ⟨by norm_num, by simp [SameClass]⟩
end CanonicalFormReal

/-! ### Pairwise non-isomorphism over ordered fields -/

section LowerAndInvariants
variable {F : Type*} [Field F]
private def gl2Lower (c d : F) (hd : d ≠ 0) : GL (Fin 2) F := gl2Mk 1 0 c d (by simpa using hd)

private def cbLower (M : StructMatrix F) (c d : F) (hd : d ≠ 0) : StructMatrix F :=
  M.changeBasis (gl2Lower c d hd)

private theorem gl2Lower_entries (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.cbLower c d hd).α₄ = d ^ 2 * M.α₄ ∧ (M.cbLower c d hd).α₂ = d * (M.α₂ + c * M.α₄) ∧
    (M.cbLower c d hd).α₁ = M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ ∧
    (M.cbLower c d hd).β₂ = -c * (M.α₂ + c * M.α₄) + (M.β₂ + c * M.β₄) ∧
    (M.cbLower c d hd).β₁ = d⁻¹ * (-c * (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) +
      (M.β₁ + c * (M.β₂ + M.β₃) + c ^ 2 * M.β₄)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cbLower, gl2Lower, changeBasis_gl2Mk_α₄,
    changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₁] <;>
    field_simp [hd] <;> ring

private theorem rightTrace_eq_zero_congr {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) ↔ (N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) :=
  have h : ∀ {P Q : StructMatrix F}, (P.Alg ≃ₙₐ[F] Q.Alg) → P.rightTrace₁ = 0 ∧ P.rightTrace₂ = 0 →
      Q.rightTrace₁ = 0 ∧ Q.rightTrace₂ = 0 := fun f ⟨h1, h2⟩ ↦ by
    obtain ⟨g, rfl⟩ := (nonempty_algEquiv_iff_exists_changeBasis _ _).mp ⟨f⟩
    simp [rightTrace₁_changeBasis, rightTrace₂_changeBasis, h1, h2]
  ⟨h e, h e.symm⟩

private theorem lower_of_algEquiv {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : (M.rightTrace₁ = 1 ∧ M.rightTrace₂ = 0 ∧ N.rightTrace₁ = 1 ∧ N.rightTrace₂ = 0) ∨
      (M.leftTrace₁ = 1 ∧ M.leftTrace₂ = 0 ∧ N.leftTrace₁ = 1 ∧ N.leftTrace₂ = 0)) :
    ∃ (c d : F) (hd : d ≠ 0), M.cbLower c d hd = N := by
  obtain ⟨g, hg⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  have h : g 0 0 = 1 ∧ g 0 1 = 0 := by
    rcases ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨by simpa [rightTrace₁_changeBasis, h1, h2, h3] using congrArg rightTrace₁ hg,
        by simpa [rightTrace₂_changeBasis, h1, h2, h4] using congrArg rightTrace₂ hg⟩
    · exact ⟨by simpa [leftTrace₁_changeBasis, h1, h2, h3] using congrArg leftTrace₁ hg,
        by simpa [leftTrace₂_changeBasis, h1, h2, h4] using congrArg leftTrace₂ hg⟩
  have hd : g 1 1 ≠ 0 := by
    simpa [Matrix.det_fin_two, h.1, h.2] using Matrix.GeneralLinearGroup.det_ne_zero g
  exact ⟨g 1 0, g 1 1, hd, by simpa [cbLower, (show gl2Lower (g 1 0) (g 1 1) hd = g from
    Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Lower, h.1, h.2])]
      using hg⟩

private theorem cbLower_ne_α₄ [LinearOrder F] [IsStrictOrderedRing F] {M N : StructMatrix F}
    {c d : F} {hd : d ≠ 0} (hg : M.cbLower c d hd = N) (hM : M.α₄ = -1)
    (hN : N.α₄ = 1 ∨ N.α₄ = 0) : False := by
  have h4 := (gl2Lower_entries M c d hd).1; rw [hg, hM] at h4
  rcases hN with hN | hN <;> (rw [hN] at h4; nlinarith [sq_pos_of_ne_zero hd])

private theorem cbLower_eq_a2_a6_signed {M N : StructMatrix F} {c d : F} {hd : d ≠ 0}
    (hg : M.cbLower c d hd = N) (hM4 : M.α₄ = -1) (hN4 : N.α₄ = -1)
    (hM2 : M.α₂ = 0) (hN2 : N.α₂ = 0) :
    M.α₁ = N.α₁ ∧ (M.β₁ = N.β₁ ∨ M.β₁ = -N.β₁) ∧ M.β₂ = N.β₂ := by
  have ⟨hl4, hl2, hl1, hlb2, hlb1⟩ := gl2Lower_entries M c d hd; rw [hg] at hl4 hl2 hl1 hlb2 hlb1
  have hc : c = 0 := (mul_eq_zero.mp (by simpa [hM2, hN2, hM4] using hl2.symm)).resolve_left hd
  simp only [hc, zero_mul, neg_zero, zero_pow two_ne_zero, add_zero, zero_add] at hl1 hlb2 hlb1
  refine ⟨hl1.symm, ?_, hlb2.symm⟩
  rcases sq_eq_one_iff.mp (by rw [hM4, hN4] at hl4; linear_combination hl4 : d ^ 2 = 1) with
    rfl | rfl
  · exact .inl (by simpa using hlb1.symm)
  · exact .inr (by simp at hlb1; linear_combination hlb1)

private theorem eq_zero_of_sq_add_sq_le_zero [LinearOrder F] [IsStrictOrderedRing F]
    {x y : F} (h : x ^ 2 + y ^ 2 ≤ 0) : x = 0 ∧ y = 0 :=
  ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

private theorem mscA11Neg_ne_mscA12 (e : (mscA11Neg F).Alg ≃ₙₐ[F] (mscA12 F).Alg) : False := by
  have h0 := congrArg Alg.snd (e.injective (show e (((mscA11Neg F).e₂ * (mscA11Neg F).e₂) *
    (mscA11Neg F).e₂) = e 0 by simp only [map_mul, map_zero]; ext <;> simp))
  simp [e₂_mul_e₂] at h0

private theorem mscA10_ne_mscA11Neg [LinearOrder F] [IsStrictOrderedRing F]
    (e : (mscA10 F).Alg ≃ₙₐ[F] (mscA11Neg F).Alg) : False := by
  let x := (mscA10 F).e₁; have hs := congrArg Alg.snd (show e x * e x = 0 by
    rw [← map_mul, show x * x = 0 by ext <;> simp [x], map_zero]); simp at hs
  obtain ⟨hx, hy⟩ := eq_zero_of_sq_add_sq_le_zero (x := (e x).fst) (y := (e x).snd) (by nlinarith)
  exact (by simp [x, Alg.ext_iff] : x ≠ 0) (e.injective ((Alg.ext hx hy).trans (map_zero e).symm))

private theorem mscA11_ne_mscA11Neg [LinearOrder F] [IsStrictOrderedRing F]
    (e : (mscA11 F).Alg ≃ₙₐ[F] (mscA11Neg F).Alg) : False := by
  let u := (mscA11 F).mkVec 1 1; let v := (mscA11 F).mkVec 1 (-1)
  have hs := congrArg Alg.snd (show e u * e u = -(e v * e v) by
    rw [← map_mul, ← map_mul, show u * u = -(v * v) by ext <;> simp [u, v], map_neg])
  simp at hs; obtain ⟨h1, h2'⟩ := eq_zero_of_sq_add_sq_le_zero (by
    nlinarith [sq_nonneg (e v).fst, sq_nonneg (e v).snd] : (e u).fst ^ 2 + (e u).snd ^ 2 ≤ 0)
  have h := congrArg (fun x ↦ (e.symm x).fst) (map_mul e u u)
  rw [show e u = 0 from Alg.ext h1 h2', zero_mul, map_zero] at h; simp [u] at h
end LowerAndInvariants

namespace CanonicalFormReal
private def toCharNe? {R : Type*} : CanonicalFormReal R → Option (CanonicalFormCharNe R)
  | .a1 α₁ α₂ α₄ β₁ => some (.a1 α₁ α₂ α₄ β₁) | .a2 α₁ β₁ β₂ => some (.a2 α₁ β₁ β₂)
  | .a4 β₁ β₂ => some (.a3 β₁ β₂) | .a5 α₁ β₂ => some (.a4 α₁ β₂) | .a6 α₁ => some (.a5 α₁)
  | .a7 α₁ β₁ => some (.a6 α₁ β₁) | .a9 β₁ => some (.a7 β₁) | .a10 α₁ => some (.a8 α₁)
  | .a11 => some .a9 | .a12 => some .a11 | .a14 => some .a10 | .a15 => some .a12 | _ => none

private theorem toCharNe?_toStructMatrix {F : Type*} [Field F] {c : CanonicalFormReal F}
    {k : CanonicalFormCharNe F} (h : toCharNe? c = some k) :
    k.toStructMatrix = c.toStructMatrix := by cases c <;> cases h <;> rfl

private theorem sameClass_of_toCharNe? {R : Type*} [CommRing R] {c₁ c₂ : CanonicalFormReal R}
    {k₁ k₂ : CanonicalFormCharNe R} (h₁ : toCharNe? c₁ = some k₁) (h₂ : toCharNe? c₂ = some k₂)
    (hk : k₁.SameClass k₂) : c₁.SameClass c₂ := by
  cases c₁ <;> cases h₁ <;> cases c₂ <;> cases h₂ <;> first | exact hk | (cases hk; done) |
    (cases hk; rfl)
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
/-- Isomorphic real canonical forms over a strict ordered field lie in the same class. -/
theorem sameClass_of_algEquiv {c₁ c₂ : CanonicalFormReal F}
    (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) : c₁.SameClass c₂ := by
  have neg : ∀ {x y : CanonicalFormReal F}, (x.toStructMatrix.Alg ≃ₙₐ[F] y.toStructMatrix.Alg) →
      toCharNe? x = none → x.SameClass y := fun {x y} exy hx ↦ by
    have h3 : (3 : F) ≠ 0 := three_ne_zero; have hdet := traceDet_ne_zero_congr exy
    have hrt := rightTrace_eq_zero_congr exy; have hts := traces_eq_zero_congr exy
    cases x with
    | a3 => cases y <;> first | (simp at hdet hrt hts; done) | (
        obtain ⟨_, _, _, hg⟩ := lower_of_algEquiv exy (.inl (by simp))
        first | exact cbLower_eq_a2_a6_signed hg rfl rfl rfl rfl |
          exact (cbLower_ne_α₄ hg rfl (by simp)).elim)
    | a8 => cases y <;> first | (simp [h3] at hdet hrt hts; done) | (
        obtain ⟨_, _, _, hg⟩ := lower_of_algEquiv exy (.inr (by simp [h3]))
        first | exact let h := cbLower_eq_a2_a6_signed hg rfl rfl rfl rfl; ⟨h.1, h.2.1⟩ |
          exact (cbLower_ne_α₄ hg rfl (by simp)).elim)
    | a13 => cases y <;> first | (simp [h3] at hdet hts; done) | rfl |
        exact (mscA11_ne_mscA11Neg exy.symm).elim | exact (mscA10_ne_mscA11Neg exy.symm).elim |
        exact (mscA11Neg_ne_mscA12 exy).elim
    | _ => cases hx
  cases h₁ : toCharNe? c₁ with | none => exact neg e h₁ | some k₁ =>
    cases h₂ : toCharNe? c₂ with | none => exact sameClass_symm (neg e.symm h₂) | some k₂ =>
      rw [← toCharNe?_toStructMatrix h₁, ← toCharNe?_toStructMatrix h₂] at e
      exact sameClass_of_toCharNe? h₁ h₂
        (CanonicalFormCharNe.sameClass_of_algEquiv two_ne_zero three_ne_zero e)

/-- Over any linearly ordered strict ordered field, two real canonical forms yield isomorphic
algebras iff they lie in the same canonical equivalence class. -/
theorem nonempty_algEquiv_iff_sameClass (c₁ c₂ : CanonicalFormReal F) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂ :=
  ⟨fun ⟨e⟩ ↦ sameClass_of_algEquiv e, algEquiv_of_sameClass⟩

/-- Isomorphic normalized real canonical forms over a strict ordered field are equal. -/
theorem eq_of_algEquiv_of_isNormalized {c₁ c₂ : CanonicalFormReal F} (h₁ : c₁.IsNormalized)
    (h₂ : c₂.IsNormalized) (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) : c₁ = c₂ :=
  (sameClass_iff_eq_of_isNormalized h₁ h₂).mp (sameClass_of_algEquiv e)

/-- Over any linearly ordered strict ordered field, two normalized real canonical forms yield
isomorphic algebras iff they are equal. -/
theorem nonempty_algEquiv_iff_eq_of_isNormalized {c₁ c₂ : CanonicalFormReal F}
    (h₁ : c₁.IsNormalized) (h₂ : c₂.IsNormalized) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁ = c₂ :=
  ⟨fun ⟨e⟩ ↦ eq_of_algEquiv_of_isNormalized h₁ h₂ e, fun h ↦ h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
end CanonicalFormReal
end StructMatrix

/-! ### Real quadratically and cubically closed fields -/

/-- An ordered field `F` (strict ordered ring) is real quadratically and cubically closed if every
nonnegative element has a square root in `F` and every cubic polynomial has a root in `F`. -/
def IsRealQuadCubicClosedField (F : Type*) [Field F] [LinearOrder F] : Prop :=
  IsStrictOrderedRing F ∧ (∀ x : F, 0 ≤ x → ∃ s : F, s ^ 2 = x) ∧ IsCubicClosedField F

/-- Definitional unfolding of `IsRealQuadCubicClosedField`. -/
theorem isRealQuadCubicClosedField_def (F : Type*) [Field F] [LinearOrder F] :
    IsRealQuadCubicClosedField F =
      (IsStrictOrderedRing F ∧ (∀ x : F, 0 ≤ x → ∃ s : F, s ^ 2 = x) ∧ IsCubicClosedField F) :=
  rfl

/-- Characterization of `IsRealQuadCubicClosedField`. -/
@[simp, grind =] theorem isRealQuadCubicClosedField_iff (F : Type*) [Field F] [LinearOrder F] :
    IsRealQuadCubicClosedField F ↔
      IsStrictOrderedRing F ∧ (∀ x : F, 0 ≤ x → ∃ s : F, s ^ 2 = x) ∧ IsCubicClosedField F :=
  Iff.rfl

/-- Every `IsRealQuadCubicClosedField` is a strict ordered ring. -/
theorem IsRealQuadCubicClosedField.isStrictOrderedRing {F : Type*} [Field F] [LinearOrder F]
    (hF : IsRealQuadCubicClosedField F) : IsStrictOrderedRing F := hF.1

/-- Every `IsRealQuadCubicClosedField` admits square roots of all nonnegative elements. -/
theorem IsRealQuadCubicClosedField.exists_sq_eq_of_nonneg {F : Type*} [Field F] [LinearOrder F]
    (hF : IsRealQuadCubicClosedField F) {x : F} (hx : 0 ≤ x) : ∃ s : F, s ^ 2 = x := hF.2.1 x hx

/-- Every `IsRealQuadCubicClosedField` is cubically closed. -/
theorem IsRealQuadCubicClosedField.isCubicClosedField {F : Type*} [Field F] [LinearOrder F]
    (hF : IsRealQuadCubicClosedField F) : IsCubicClosedField F := hF.2.2

/-- The real numbers `ℝ` form a real quadratically and cubically closed field. -/
theorem isRealQuadCubicClosedField_real : IsRealQuadCubicClosedField ℝ := by
  refine ⟨inferInstance, fun x hx ↦ ⟨Real.sqrt x, Real.sq_sqrt hx⟩, fun a b c d ha ↦ ?_⟩
  let p := b / a; let q := c / a; let r := d / a; let M := 1 + |p| + |q| + |r|
  let g : ℝ → ℝ := fun y ↦ y ^ 3 + p * y ^ 2 + q * y + r
  have hM1 : 1 ≤ M := by linarith [abs_nonneg p, abs_nonneg q, abs_nonneg r]
  have hbd : |p| * M ^ 2 + |q| * M + |r| ≤ M ^ 3 - M ^ 2 := by
    nlinarith [abs_nonneg q, abs_nonneg r, show M ≤ M ^ 2 by nlinarith,
      show 1 ≤ M ^ 2 by nlinarith,
      show (|p| + |q| + |r|) * M ^ 2 = M ^ 3 - M ^ 2 by dsimp [M]; ring]
  have hmem : (0 : ℝ) ∈ Set.Icc (g (-M)) (g M) := ⟨by
      dsimp [g]; nlinarith [hbd, hM1, le_abs_self p, neg_le_abs q, le_abs_self r, sq_nonneg M,
        show (-M) ^ 3 = -M ^ 3 by ring, show (-M) ^ 2 = M ^ 2 by ring],
    by dsimp [g]; nlinarith [hbd, hM1, neg_abs_le p, neg_abs_le q, neg_abs_le r, sq_nonneg M]⟩
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by linarith : -M ≤ M) (by fun_prop) hmem
  exact ⟨y, by rw [← show a * g y = a * y ^ 3 + b * y ^ 2 + c * y + d by
    simp only [g, p, q, r]; field_simp, hy, mul_zero]⟩

/-- Positive non-vacuity witness: there exists a real quadratically and cubically closed field. -/
theorem exists_isRealQuadCubicClosedField : ∃ (F : Type) (_ : Field F) (_ : LinearOrder F)
    (_ : IsStrictOrderedRing F), IsRealQuadCubicClosedField F :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, isRealQuadCubicClosedField_real⟩

/-- Negative witness: `ℚ` is not real quadratically and cubically closed. -/
theorem not_isRealQuadCubicClosedField_rat : ¬ IsRealQuadCubicClosedField ℚ := by
  intro h; obtain ⟨s, hs⟩ := h.2.1 2 (by norm_num)
  have hz : s.num ^ 2 = 2 * (s.den : ℤ) ^ 2 := by exact_mod_cast (show
    (s.num : ℚ) ^ 2 = 2 * (s.den : ℚ) ^ 2 by rw [← Rat.num_div_den s, div_pow,
      div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr s.den_nz))] at hs; exact hs)
  have hn : s.num.natAbs ^ 2 = 2 * s.den ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hz
  obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨s.den ^ 2, hn⟩
  exact absurd (Nat.dvd_gcd ⟨k, hk⟩ (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n := 2)
    ⟨k ^ 2, Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [← hn, hk]; ring)⟩))
    (by rw [s.reduced]; norm_num)

/-- Negative witness: there exists a strictly ordered field failing `IsRealQuadCubicClosedField`. -/
theorem exists_not_isRealQuadCubicClosedField : ∃ (F : Type) (_ : Field F) (_ : LinearOrder F)
    (_ : IsStrictOrderedRing F), ¬ IsRealQuadCubicClosedField F :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, not_isRealQuadCubicClosedField_rat⟩

/-! ### Existence and uniqueness classification over `IsRealQuadCubicClosedField` -/

namespace StructMatrix
section ReductionHelpers
variable {F : Type*} [Field F]
private theorem exists_form_of_changeBasis {M : StructMatrix F} (g : GL (Fin 2) F)
    (h : ∃ c k, (M.changeBasis g).changeBasis k = CanonicalFormReal.toStructMatrix c) :
    ∃ (c : CanonicalFormReal F) (k : GL (Fin 2) F), M.changeBasis k = c.toStructMatrix :=
  let ⟨c, k, hk⟩ := h; ⟨c, g * k, by rw [← changeBasis_mul, hk]⟩

private theorem eq_of_traces_and_entries {P Q : StructMatrix F}
    (hl1 : P.leftTrace₁ = Q.leftTrace₁) (hl2 : P.leftTrace₂ = Q.leftTrace₂)
    (hr1 : P.rightTrace₁ = Q.rightTrace₁) (hr2 : P.rightTrace₂ = Q.rightTrace₂)
    (hα₁ : P.α₁ = Q.α₁) (hα₂ : P.α₂ = Q.α₂) (hα₄ : P.α₄ = Q.α₄) (hβ₁ : P.β₁ = Q.β₁) : P = Q := by
  simp only [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def] at hl1 hl2 hr1 hr2
  ext <;> first | assumption | linear_combination hl2 - hr2 + hα₂ |
    linear_combination hl1 - hα₁ | linear_combination hr1 - hα₁ | linear_combination hr2 - hα₂

private theorem cbLower_lt1 {M : StructMatrix F} {c d : F} (hd : d ≠ 0) (hl2 : M.leftTrace₂ = 0) :
    (M.cbLower c d hd).leftTrace₁ = M.leftTrace₁ := by
  simp [cbLower, gl2Lower, leftTrace₁_changeBasis, hl2]

private theorem eq_of_III_cb {M Q : StructMatrix F} {g : GL (Fin 2) F}
    (ht : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 ∧ M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0)
    (hQ : Q.leftTrace₁ = 0 ∧ Q.leftTrace₂ = 0 ∧ Q.rightTrace₁ = 0 ∧ Q.rightTrace₂ = 0)
    (hα₁ : (M.changeBasis g).α₁ = Q.α₁) (hα₂ : (M.changeBasis g).α₂ = Q.α₂)
    (hα₄ : (M.changeBasis g).α₄ = Q.α₄) (hβ₁ : (M.changeBasis g).β₁ = Q.β₁) :
    M.changeBasis g = Q := by
  refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ hα₁ hα₂ hα₄ hβ₁ <;>
    simp [(traces_eq_zero_iff_of_changeBasis M g).mpr ht, hQ]

private theorem normalize_vec_gl2 (x y : F) (hxy : ¬ (x = 0 ∧ y = 0)) : ∃ g : GL (Fin 2) F,
    g 0 0 * x + g 1 0 * y = 1 ∧ g 0 1 * x + g 1 1 * y = 0 ∧
    (∀ u v : F, u * y - v * x = 0 → g 0 1 * u + g 1 1 * v = 0) := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun h ↦ hxy ⟨hx, h⟩
    exact ⟨gl2Mk 0 1 y⁻¹ 0 (by simpa using inv_ne_zero hy), by simp [hx, inv_mul_cancel₀ hy],
      by simp [hx], fun u v huv ↦ by simp [hx] at huv; simp [huv.resolve_right hy]⟩
  · exact ⟨gl2Mk x⁻¹ (-y) 0 x (by simp [inv_mul_cancel₀ hx]), by simp [inv_mul_cancel₀ hx],
      by simp; ring, fun u v huv ↦ by simp; linear_combination -huv⟩
section OrderedReduction
variable [LinearOrder F] [IsStrictOrderedRing F]
private theorem exists_sq_mul_inv (hF : IsRealQuadCubicClosedField F) {s x : F}
    (hpos : 0 < s * x) : ∃ a : F, a ≠ 0 ∧ a ^ 2 * x = s := by
  have hx := right_ne_zero_of_mul hpos.ne'
  have hinv : 0 < s * x⁻¹ := by
    rw [show s * x⁻¹ = s * x * x⁻¹ ^ 2 by field_simp [hx]]; exact mul_pos hpos (by positivity)
  obtain ⟨a, ha2⟩ := hF.exists_sq_eq_of_nonneg hinv.le
  exact ⟨a, fun h0 ↦ hinv.ne' (by rw [← ha2, h0]; ring), by rw [ha2]; field_simp [hx]⟩

private theorem exists_gl2Lower_alpha4 (hF : IsRealQuadCubicClosedField F) {M : StructMatrix F}
    {s : F} (hpos : 0 < s * M.α₄) :
    ∃ (c d : F) (hd : d ≠ 0), (M.cbLower c d hd).α₂ = 0 ∧ (M.cbLower c d hd).α₄ = s := by
  obtain ⟨d, hd, hd2⟩ := exists_sq_mul_inv hF hpos; have hα₄ := right_ne_zero_of_mul hpos.ne'
  have ⟨h4, h2, _⟩ := gl2Lower_entries M (-M.α₂ * M.α₄⁻¹) d hd
  exact ⟨_, d, hd, by rw [h2]; field_simp [hα₄]; ring, by rw [h4, hd2]⟩

private theorem exists_gl2Lower_alpha2 {M : StructMatrix F} (hα₄ : M.α₄ = 0)
    (hα₃ : M.α₃ = M.α₂) (hα₂ : M.α₂ ≠ 0) : ∃ (c d : F) (hd : d ≠ 0),
      (M.cbLower c d hd).α₁ = 0 ∧ (M.cbLower c d hd).α₂ = 1 ∧ (M.cbLower c d hd).α₄ = 0 := by
  have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
  have ⟨h4, h2, h1, _⟩ := gl2Lower_entries M (-M.α₁ * (2 * M.α₂)⁻¹) M.α₂⁻¹ hd
  exact ⟨_, _, hd, by rw [h1, hα₃, hα₄]; field_simp [two_ne_zero, hα₂]; ring,
    by rw [h2, hα₄]; simp [inv_mul_cancel₀ hα₂], by rw [h4, hα₄, mul_zero]⟩

private theorem exists_gl2Lower_diag {M : StructMatrix F} (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0)
    (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = 0) : ∃ (c d : F) (hd : d ≠ 0),
      (M.cbLower c d hd).α₁ = M.α₁ ∧ (M.cbLower c d hd).α₂ = 0 ∧ (M.cbLower c d hd).α₄ = 0 ∧
      ((M.cbLower c d hd).β₁ = 0 ∨ (M.β₂ + M.β₃ - M.α₁ = 0 ∧ (M.cbLower c d hd).β₁ = 1)) := by
  suffices ∃ (c d : F) (hd : d ≠ 0), (M.cbLower c d hd).β₁ = 0 ∨
      (M.β₂ + M.β₃ - M.α₁ = 0 ∧ (M.cbLower c d hd).β₁ = 1) by
    obtain ⟨c, d, hd, hb⟩ := this; have ⟨h4, h2, h1, _⟩ := gl2Lower_entries M c d hd
    exact ⟨c, d, hd, by simp [h1, hα₂, hα₃, hα₄], by simp [h2, hα₂, hα₄], by simp [h4, hα₄], hb⟩
  by_cases hk : M.β₂ + M.β₃ - M.α₁ = 0
  · by_cases hβ₁ : M.β₁ = 0
    · exact ⟨0, 1, one_ne_zero, .inl (by simp [(gl2Lower_entries M 0 1 one_ne_zero).2.2.2.2, hβ₁])⟩
    · exact ⟨0, M.β₁, hβ₁, .inr ⟨hk, by
        simp [(gl2Lower_entries M 0 M.β₁ hβ₁).2.2.2.2, inv_mul_cancel₀ hβ₁]⟩⟩
  · exact ⟨_, 1, one_ne_zero, .inl (by
      have hb1 := (gl2Lower_entries M (-M.β₁ * (M.β₂ + M.β₃ - M.α₁)⁻¹) 1 one_ne_zero).2.2.2.2
      rw [hb1, hα₂, hα₃, hα₄, hβ₄]; field_simp [hk]; ring)⟩

private theorem classify_stratumII (hF : IsRealQuadCubicClosedField F) {M : StructMatrix F}
    (hl2 : M.leftTrace₂ = 0) (hr2 : M.rightTrace₂ = 0) (isIIa : Bool)
    (h1 : (if isIIa then M.rightTrace₁ else M.leftTrace₁) = 1)
    (h0 : isIIa = false → M.rightTrace₁ = 0) :
    ∃ (c : CanonicalFormReal F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have hr1 : M.rightTrace₁ = if isIIa then 1 else 0 := by cases isIIa <;> simp_all
  have hl1 : isIIa = false → M.leftTrace₁ = 1 := fun hf ↦ by simpa [hf] using h1
  have hα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have go : ∀ (Q : CanonicalFormReal F) {c d : F} (hd : d ≠ 0),
      (Q.toStructMatrix.leftTrace₂ = 0 ∧ Q.toStructMatrix.rightTrace₁ = M.rightTrace₁ ∧
        Q.toStructMatrix.rightTrace₂ = 0) →
      (M.cbLower c d hd).α₁ = Q.toStructMatrix.α₁ → (M.cbLower c d hd).α₂ = Q.toStructMatrix.α₂ →
      (M.cbLower c d hd).α₄ = Q.toStructMatrix.α₄ → (M.cbLower c d hd).β₁ = Q.toStructMatrix.β₁ →
      (M.cbLower c d hd).leftTrace₁ = Q.toStructMatrix.leftTrace₁ →
      ∃ (c' : CanonicalFormReal F) (g : GL (Fin 2) F), M.changeBasis g = c'.toStructMatrix :=
    fun Q c d hd hQ h1' h2' h4' hb1 hl1' ↦ ⟨Q, _, eq_of_traces_and_entries hl1'
      (by simp [gl2Lower, leftTrace₂_changeBasis, hl2, hQ])
      (by simp [gl2Lower, rightTrace₁_changeBasis, hr2, hQ])
      (by simp [gl2Lower, rightTrace₂_changeBasis, hr2, hQ]) h1' h2' h4' hb1⟩
  rcases lt_trichotomy M.α₄ 0 with hα₄ | hα₄ | hα₄
  · obtain ⟨c, d, hd, h2, h4⟩ := exists_gl2Lower_alpha4 hF (s := -1) (by linarith); cases isIIa
    · exact go (.a8 _ _) hd (by simp [hr1]) rfl h2 h4 rfl (by simp [cbLower_lt1 hd hl2, hl1 rfl])
    · exact go (.a3 _ _ (M.cbLower c d hd).β₂) hd (by simp [hr1]) rfl h2 h4 rfl rfl
  · by_cases hα₂ : M.α₂ = 0
    · have hβ₄ : M.β₄ = 0 := by rw [rightTrace₂_def, hα₂, zero_add] at hr2; exact hr2
      obtain ⟨c, d, hd, h1', h2, h4, hb1 | ⟨hk, hb1⟩⟩ :=
        exists_gl2Lower_diag hα₂ (hα₃.trans hα₂) hα₄ hβ₄ <;> cases isIIa
      · exact go (.a10 _) hd (by simp [hr1]) h1' h2 h4 hb1 (by simp [cbLower_lt1 hd hl2, hl1 rfl])
      · exact go (.a5 M.α₁ M.β₂) hd (by simp [hr1]) h1' h2 h4 hb1
          (by rw [cbLower_lt1 hd hl2, leftTrace₁_def]; simp)
      · have hα₁ : M.α₁ = (3 : F)⁻¹ := mul_left_cancel₀ three_ne_zero (by
          have hl := hl1 rfl; have hr := h0 rfl
          rw [leftTrace₁_def] at hl; rw [rightTrace₁_def] at hr
          rw [mul_inv_cancel₀ three_ne_zero]; linear_combination -hk + hl + hr)
        exact go .a11 hd (by simp [hr1]) (h1'.trans hα₁) h2 h4 hb1
          (by rw [cbLower_lt1 hd hl2, hl1 rfl]; simp)
      · exact go (.a6 M.α₁) hd (by simp [hr1]) h1' h2 h4 hb1 (by
          simp [rightTrace₁_def] at hr1; rw [cbLower_lt1 hd hl2, leftTrace₁_def]
          simp; linear_combination hk - hr1)
    · obtain ⟨c, d, hd, h1', h2, h4⟩ := exists_gl2Lower_alpha2 hα₄ hα₃ hα₂; cases isIIa
      · exact go (.a9 _) hd (by simp [hr1]) h1' h2 h4 rfl (by simp [cbLower_lt1 hd hl2, hl1 rfl])
      · exact go (.a4 _ (M.cbLower c d hd).β₂) hd (by simp [hr1]) h1' h2 h4 rfl
          (by simp [leftTrace₁_def, h1'])
  · obtain ⟨c, d, hd, h2, h4⟩ := exists_gl2Lower_alpha4 hF (s := 1) (by linarith); cases isIIa
    · exact go (.a7 _ _) hd (by simp [hr1]) rfl h2 h4 rfl (by simp [cbLower_lt1 hd hl2, hl1 rfl])
    · exact go (.a2 _ _ (M.cbLower c d hd).β₂) hd (by simp [hr1]) rfl h2 h4 rfl rfl

private theorem normalize_stratumIII_alpha4 (hF : IsRealQuadCubicClosedField F)
    {M : StructMatrix F} (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    ∃ g : GL (Fin 2) F, (M.changeBasis g).α₄ = 0 := by
  by_cases hα₄ : M.α₄ = 0; · exact ⟨1, by rw [changeBasis_one, hα₄]⟩
  simp only [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def] at hl1 hl2 hr1 hr2
  obtain ⟨y, hy⟩ := (isCubicClosedField_iff F).mp hF.isCubicClosedField
    M.α₄ (3 * M.α₂) (3 * M.α₁) (-M.β₁) hα₄
  refine ⟨gl2Mk 0 1 1 y (by simp), ?_⟩
  rw [changeBasis_gl2Mk_α₄, show M.α₃ = M.α₂ by linear_combination hl2 - hr2,
    show M.β₄ = -M.α₂ by linear_combination hr2, show M.β₂ = -M.α₁ by linear_combination hl1,
    show M.β₃ = -M.α₁ by linear_combination hr1]; simp; linear_combination -hy

private theorem classify_stratumIII_alpha4_zero (hF : IsRealQuadCubicClosedField F)
    {M : StructMatrix F} (hM : NonAssocAlgebra.IsNonZeroMul M.Alg)
    (htM : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 ∧ M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0)
    (hα₄ : M.α₄ = 0) :
    ∃ (c : CanonicalFormReal F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have ⟨hl1, hl2, hr1, hr2⟩ := htM
  simp only [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def] at hl1 hl2 hr1 hr2
  have hβ₄ := eq_neg_of_add_eq_zero_right hr2; have hβ₂ := eq_neg_of_add_eq_zero_right hl1
  have hβ₃ := eq_neg_of_add_eq_zero_right hr1
  have hα₃ : M.α₃ = M.α₂ := by linear_combination hl2 - hr2
  by_cases hα₂ : M.α₂ = 0
  · by_cases hα₁ : M.α₁ = 0
    · have hβ₁ : M.β₁ ≠ 0 := by
        rw [isNonZeroMul_alg_iff] at hM; simpa [hα₁, hα₂, hα₃, hα₄, hβ₂, hβ₃, hβ₄] using hM
      have ⟨h4, h2, h1, _, hb1⟩ := gl2Lower_entries M 0 M.β₁ hβ₁
      exact ⟨.a15, gl2Lower 0 M.β₁ hβ₁, eq_of_III_cb htM (by simp)
        (by simpa [cbLower, hα₁] using h1) (by simpa [cbLower, hα₂, hα₄] using h2)
        (by simpa [cbLower, hα₄] using h4) (by simpa [cbLower, inv_mul_cancel₀ hβ₁] using hb1)⟩
    · refine ⟨.a14, gl2Mk 0 (-M.α₁⁻¹) 1 (-M.β₁ * (3 * M.α₁ ^ 2)⁻¹) (by simp [hα₁]),
        eq_of_III_cb htM (by simp) (by simp [changeBasis_gl2Mk_α₁, hα₃, hβ₄, hα₂, hα₄, hβ₂, hβ₃])
          (by simp [changeBasis_gl2Mk_α₂, hα₃, hβ₄, hα₂, hα₄, hβ₂, hβ₃]; field_simp [hα₁])
          (by simp only [CanonicalFormReal.toStructMatrix_a14, mscA10_α₄, changeBasis_gl2Mk_α₄,
              hα₂, hα₃, hα₄, hβ₂, hβ₃, hβ₄]; field_simp [hα₁, three_ne_zero]; ring)
          (by simp [changeBasis_gl2Mk_β₁, hα₃, hβ₄, hα₂, hα₄, hβ₂, hβ₃])⟩
  · obtain ⟨c, d, hd, hN1, hN2, hN4⟩ := exists_gl2Lower_alpha2 hα₄ hα₃ hα₂
    apply exists_form_of_changeBasis (gl2Lower c d hd); set N := M.cbLower c d hd
    have ht : N.leftTrace₁ = 0 ∧ N.leftTrace₂ = 0 ∧ N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0 :=
      (traces_eq_zero_iff_of_changeBasis M (gl2Lower c d hd)).mpr htM
    have diag_case : ∀ s : F, 0 < s * N.β₁ →
        ∃ g : GL (Fin 2) F, N.changeBasis g = ⟨0, 1, 1, 0, s, 0, 0, -1⟩ := fun s hpos ↦ by
      obtain ⟨a, ha, ha2⟩ := exists_sq_mul_inv hF hpos
      refine ⟨gl2Mk a 0 0 1 (by simpa using ha), eq_of_III_cb ht (by simp [leftTrace₁_def,
        leftTrace₂_def, rightTrace₁_def, rightTrace₂_def]) (by simp [changeBasis_gl2Mk_α₁, hN1])
        (by simp [changeBasis_gl2Mk_α₂, hN2, ha]) (by simp [changeBasis_gl2Mk_α₄, hN4])
        (by rw [changeBasis_gl2Mk_β₁, ← ha2]; field_simp [ha]; ring)⟩
    rcases lt_trichotomy N.β₁ 0 with hβ₁ | hβ₁ | hβ₁
    · exact let ⟨g₂, hg₂⟩ := diag_case (-1) (by linarith); ⟨.a13, g₂, hg₂⟩
    · exact ⟨.a14, 1, eq_of_III_cb (M := N) ht (by simp) (by simpa using hN1)
        (by simpa using hN2) (by simpa using hN4) (by simpa using hβ₁)⟩
    · exact let ⟨g₂, hg₂⟩ := diag_case 1 (by linarith); ⟨.a12, g₂, hg₂⟩
end OrderedReduction
end ReductionHelpers

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
/-- Every structure-constants matrix `M` with nonzero multiplication over a real quadratically and
cubically closed field `F` is `GL (Fin 2) F`-equivalent to `c.toStructMatrix`. -/
theorem exists_changeBasis_canonicalFormReal (hF : IsRealQuadCubicClosedField F)
    (M : StructMatrix F) (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ (c : CanonicalFormReal F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
    exact ⟨.a1 α₁ α₂ α₄ β₁, g, hg⟩
  · push Not at hdet; by_cases hrt : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0
    · by_cases hlt : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0
      · obtain ⟨g₀, hα₄⟩ := normalize_stratumIII_alpha4 hF hlt.1 hlt.2 hrt.1 hrt.2
        exact exists_form_of_changeBasis g₀ (classify_stratumIII_alpha4_zero hF
          ((NonAssocAlgebra.isNonZeroMul_congr (M.changeBasisAlgEquiv g₀)).mp hM)
          ((traces_eq_zero_iff_of_changeBasis M g₀).mpr ⟨hlt.1, hlt.2, hrt⟩) hα₄)
      · obtain ⟨g₀, h1, h2, _⟩ := normalize_vec_gl2 M.leftTrace₁ M.leftTrace₂ hlt
        exact exists_form_of_changeBasis g₀ (classify_stratumII hF
          (by simp [leftTrace₂_changeBasis, h2]) (by simp [rightTrace₂_changeBasis, hrt])
          false (by simp [leftTrace₁_changeBasis, h1]) (by simp [rightTrace₁_changeBasis, hrt]))
    · obtain ⟨g₀, h1, h2, h3⟩ := normalize_vec_gl2 M.rightTrace₁ M.rightTrace₂ hrt
      exact exists_form_of_changeBasis g₀ (classify_stratumII hF
        (by rw [leftTrace₂_changeBasis]; exact h3 _ _ (by rw [← traceDet_def]; exact hdet))
        (by simp [rightTrace₂_changeBasis, h2]) true (by simp [rightTrace₁_changeBasis, h1])
        (by simp))

/-- Every structure-constants algebra `M.Alg` with nonzero multiplication over a real quadratically
and cubically closed field `F` is isomorphic to `c.toStructMatrix.Alg`. -/
theorem exists_algEquiv_canonicalFormReal (hF : IsRealQuadCubicClosedField F) (M : StructMatrix F)
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormReal F, Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) :=
  let ⟨c, g, hg⟩ := exists_changeBasis_canonicalFormReal hF M hM
  ⟨c, (nonempty_algEquiv_iff_exists_changeBasis M c.toStructMatrix).mpr ⟨g, hg⟩⟩

open CanonicalFormReal in
private theorem exists_isNormalized_sameClass (c : CanonicalFormReal F) :
    ∃ c' : CanonicalFormReal F, c'.IsNormalized ∧ c.SameClass c' := by
  have flip : ∀ (f : F → CanonicalFormReal F) (β : F), (∀ x, 0 ≤ x → (f x).IsNormalized) →
      (∀ x, (f x).SameClass (f (-x))) → ∃ c', c'.IsNormalized ∧ (f β).SameClass c' :=
    fun f β hn hs ↦ (le_total 0 β).elim (fun h ↦ ⟨f β, hn β h, sameClass_refl _⟩)
      fun h ↦ ⟨f (-β), hn (-β) (neg_nonneg.mpr h), hs β⟩
  cases c with
  | a2 α₁ β₁ β₂ => exact flip (fun x ↦ .a2 α₁ x β₂) β₁ (fun _ h ↦ h) (sameClass_a2_neg _ · _)
  | a3 α₁ β₁ β₂ => exact flip (fun x ↦ .a3 α₁ x β₂) β₁ (fun _ h ↦ h) (sameClass_a3_neg _ · _)
  | a7 α₁ β₁ => exact flip (.a7 α₁) β₁ (fun _ h ↦ h) (sameClass_a7_neg _)
  | a8 α₁ β₁ => exact flip (.a8 α₁) β₁ (fun _ h ↦ h) (sameClass_a8_neg _)
  | _ => exact ⟨_, by simp, sameClass_refl _⟩

/-- Uniqueness and existence of normalized canonical forms for nontrivial `M.Alg` over a real
quadratically and cubically closed field `F`. -/
theorem existsUnique_canonicalFormReal (hF : IsRealQuadCubicClosedField F) (M : StructMatrix F)
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃! c : CanonicalFormReal F, c.IsNormalized ∧ Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨c₀, ⟨e₀⟩⟩ := exists_algEquiv_canonicalFormReal hF M hM
  obtain ⟨c, hc, hsc⟩ := exists_isNormalized_sameClass c₀
  obtain ⟨ec⟩ := CanonicalFormReal.algEquiv_of_sameClass hsc
  exact ⟨c, ⟨hc, ⟨e₀.trans ec⟩⟩, fun c' ⟨hc', ⟨e'⟩⟩ ↦
    CanonicalFormReal.eq_of_algEquiv_of_isNormalized hc' hc (e'.symm.trans (e₀.trans ec))⟩
end StructMatrix

section AbstractRealClassification
variable {F A : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
/-- Existence classification of nontrivial two-dimensional non-associative algebras over a real
quadratically and cubically closed field `F`. -/
theorem exists_algEquiv_canonicalFormReal (hF : IsRealQuadCubicClosedField F)
    (hdim : Module.finrank F A = 2) (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : StructMatrix.CanonicalFormReal F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨M, ⟨eM⟩⟩ := exists_algEquiv_structMatrix hdim
  obtain ⟨c, ⟨ec⟩⟩ := StructMatrix.exists_algEquiv_canonicalFormReal hF M
    ((NonAssocAlgebra.isNonZeroMul_congr eM).mp hA)
  exact ⟨c, ⟨eM.trans ec⟩⟩

/-- Complete classification of nontrivial 2D algebras over a real quadratically and cubically
closed field `F`: unique normalized `CanonicalFormReal F`. -/
theorem existsUnique_canonicalFormReal (hF : IsRealQuadCubicClosedField F)
    (hdim : Module.finrank F A = 2) (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃! c : StructMatrix.CanonicalFormReal F,
      c.IsNormalized ∧ Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨M, ⟨eM⟩⟩ := exists_algEquiv_structMatrix hdim
  obtain ⟨c, ⟨hc, ⟨ec⟩⟩, huniq⟩ := StructMatrix.existsUnique_canonicalFormReal hF M
    ((NonAssocAlgebra.isNonZeroMul_congr eM).mp hA)
  exact ⟨c, ⟨hc, ⟨eM.trans ec⟩⟩, fun c' ⟨hc', ⟨e'⟩⟩ ↦ huniq c' ⟨hc', ⟨eM.symm.trans e'⟩⟩⟩
end AbstractRealClassification

/-- Complete classification of nontrivial 2D real non-associative algebras over `ℝ` by unique
normalized `CanonicalFormReal ℝ`. -/
theorem existsUnique_canonicalFormReal_real {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (hdim : Module.finrank ℝ A = 2)
    (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃! c : StructMatrix.CanonicalFormReal ℝ,
      c.IsNormalized ∧ Nonempty (A ≃ₙₐ[ℝ] c.toStructMatrix.Alg) :=
  existsUnique_canonicalFormReal isRealQuadCubicClosedField_real hdim hA

end TwoDimAlgebra
