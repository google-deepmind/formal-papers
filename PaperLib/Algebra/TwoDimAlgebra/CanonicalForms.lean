module

public import PaperLib.Algebra.TwoDimAlgebra.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Structure-Constants Forms of Two-Dimensional Algebras

Explicit canonical structure-constants matrices (`mscA1`–`mscA12` and characteristic `2` / `3`
variants) for nontrivial two-dimensional non-associative algebras over a field `F`, inductive
classification tags (`CanonicalFormCharNe`, `CanonicalFormCharTwo`, `CanonicalFormCharThree`) with
their canonical equivalence relations (`SameClass`), non-zero multiplication and sign-flip
equivalences, and complete pairwise non-isomorphism (uniqueness) theorems in all characteristics.

## Main declarations

- Canonical matrices over `[CommRing R]` / `[Field F]`: `mscA1`–`mscA12`, `mscA3Char2`,
  `mscA5Char2`, `mscA6Char2`, `mscA7Char2`, `mscA8Char2`, `mscA9Char2`, `mscA10Char2`,
  `mscA11Char2`, `mscA5Char3`, `mscA11Char3`, with entry, trace, trace-determinant, and
  `isNonZeroMul` APIs
- Sign-flip equivalences: `mscA2_changeBasis_diagNeg`, `mscA6_changeBasis_diagNeg`,
  `mscA2NegBeta1AlgEquiv`, `mscA6NegBeta1AlgEquiv`
- Classification tags & uniqueness:
  - `CanonicalFormCharNe`, `CanonicalFormCharNe.toStructMatrix`, `CanonicalFormCharNe.SameClass`,
    `CanonicalFormCharNe.algEquiv_of_sameClass`, `CanonicalFormCharNe.sameClass_of_algEquiv`,
    `CanonicalFormCharNe.nonempty_algEquiv_iff_sameClass`
  - `CanonicalFormCharTwo`, `CanonicalFormCharTwo.toStructMatrix`,
    `CanonicalFormCharTwo.eq_of_algEquiv`, `CanonicalFormCharTwo.nonempty_algEquiv_iff_eq`
  - `CanonicalFormCharThree`, `CanonicalFormCharThree.toStructMatrix`,
    `CanonicalFormCharThree.SameClass`, `CanonicalFormCharThree.algEquiv_of_sameClass`,
    `CanonicalFormCharThree.sameClass_of_algEquiv`,
    `CanonicalFormCharThree.nonempty_algEquiv_iff_sameClass`

## References

* U. Bekbaev, *On finite dimensional algebras with only trivial derivations(automorphisms) and
  simple algebras*, arXiv:2403.15104 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace TwoDimAlgebra.StructMatrix

/-! ### Canonical structure-constants matrices -/

section ParameterizedDefs
variable {R : Type*} [CommRing R]
/-- Canonical structure-constants matrix `A₁(α₁, α₂, α₄, β₁)` (all characteristics). -/
def mscA1 (α₁ α₂ α₄ β₁ : R) : StructMatrix R := ⟨α₁, α₂, α₂ + 1, α₄, β₁, -α₁, -α₁ + 1, -α₂⟩
/-- Canonical structure-constants matrix `A₂(α₁, β₁, β₂)` (all characteristics). -/
def mscA2 (α₁ β₁ β₂ : R) : StructMatrix R := ⟨α₁, 0, 0, 1, β₁, β₂, 1 - α₁, 0⟩
/-- Canonical structure-constants matrix `A₃(β₁, β₂)` (`char ≠ 2`). -/
def mscA3 (β₁ β₂ : R) : StructMatrix R := ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩
/-- Canonical structure-constants matrix `A₄(α₁, β₂)` (all characteristics). -/
def mscA4 (α₁ β₂ : R) : StructMatrix R := ⟨α₁, 0, 0, 0, 0, β₂, 1 - α₁, 0⟩
/-- Canonical structure-constants matrix `A₅(α₁)` (`char ≠ 2, 3`). -/
def mscA5 (α₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩
/-- Canonical structure-constants matrix `A₆(α₁, β₁)` (`char ≠ 2`). -/
def mscA6 (α₁ β₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 1, β₁, 1 - α₁, -α₁, 0⟩
/-- Canonical structure-constants matrix `A₇(β₁)` (`char ≠ 2`). -/
def mscA7 (β₁ : R) : StructMatrix R := ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩
/-- Canonical structure-constants matrix `A₈(α₁)` (`char ≠ 2`). -/
def mscA8 (α₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 0, 0, 1 - α₁, -α₁, 0⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{3,2}(α₁, β₂)`. -/
def mscA3Char2 (α₁ β₂ : R) : StructMatrix R := ⟨α₁, 1, 1, 0, 0, β₂, 1 - α₁, 1⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{5,2}(α₁)`. -/
def mscA5Char2 (α₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 0, 1, 1, 1 - α₁, 0⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{6,2}(α₁, β₁)`. -/
def mscA6Char2 (α₁ β₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 1, β₁, 1 - α₁, α₁, 0⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{7,2}(α₁)`. -/
def mscA7Char2 (α₁ : R) : StructMatrix R := ⟨α₁, 1, 1, 0, 0, 1 - α₁, α₁, 1⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{8,2}(α₁)`. -/
def mscA8Char2 (α₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 0, 0, 1 - α₁, α₁, 0⟩
/-- Characteristic `3` canonical structure-constants matrix `A_{5,3}(α₁)`. -/
def mscA5Char3 (α₁ : R) : StructMatrix R := ⟨α₁, 0, 0, 0, 1, -1 - α₁, 1 - α₁, 0⟩
end ParameterizedDefs

section SporadicDefs
/-- Canonical structure-constants matrix `A₉` (`char ≠ 2, 3`). -/
def mscA9 (F : Type*) [Field F] : StructMatrix F :=
  ⟨(3 : F)⁻¹, 0, 0, 0, 1, 2 * (3 : F)⁻¹, -(3 : F)⁻¹, 0⟩
/-- Canonical structure-constants matrix `A₁₀` (`char ≠ 2`). -/
def mscA10 (R : Type*) [CommRing R] : StructMatrix R := ⟨0, 1, 1, 0, 0, 0, 0, -1⟩
/-- Canonical structure-constants matrix `A₁₁` (`char ≠ 2, 3`) and `A_{9,3}` (`char = 3`). -/
def mscA11 (R : Type*) [CommRing R] : StructMatrix R := ⟨0, 1, 1, 0, 1, 0, 0, -1⟩
/-- Canonical structure-constants matrix `A₁₂` (all characteristics). -/
def mscA12 (R : Type*) [CommRing R] : StructMatrix R := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{9,2}`. -/
def mscA9Char2 (R : Type*) [CommRing R] : StructMatrix R := ⟨1, 0, 0, 0, 1, 0, 1, 0⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{10,2}`. -/
def mscA10Char2 (R : Type*) [CommRing R] : StructMatrix R := ⟨0, 1, 1, 0, 0, 0, 0, 1⟩
/-- Characteristic `2` canonical structure-constants matrix `A_{11,2}`. -/
def mscA11Char2 (R : Type*) [CommRing R] : StructMatrix R := ⟨1, 1, 1, 0, 0, 1, 1, 1⟩
/-- Characteristic `3` canonical structure-constants matrix `A_{11,3}`. -/
def mscA11Char3 (R : Type*) [CommRing R] : StructMatrix R := ⟨1, 0, 0, 0, 1, -1, -1, 0⟩
end SporadicDefs

/-! ### Entry, trace, and nonzero-multiplication API -/

section CanonicalAPI

variable {R : Type*} [CommRing R]

private theorem lt1 {M : StructMatrix R} {x : R} (h : M.α₁ + M.β₂ = x) : M.leftTrace₁ = x :=
  M.leftTrace₁_def.trans h
private theorem lt2 {M : StructMatrix R} {x : R} (h : M.α₃ + M.β₄ = x) : M.leftTrace₂ = x :=
  M.leftTrace₂_def.trans h
private theorem rt1 {M : StructMatrix R} {x : R} (h : M.α₁ + M.β₃ = x) : M.rightTrace₁ = x :=
  M.rightTrace₁_def.trans h
private theorem rt2 {M : StructMatrix R} {x : R} (h : M.α₂ + M.β₄ = x) : M.rightTrace₂ = x :=
  M.rightTrace₂_def.trans h
private theorem tdet {M : StructMatrix R} {x : R}
    (h : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = x) : M.traceDet = x :=
  M.traceDet_def.trans h
private theorem nz_α₁ {M : StructMatrix R} (h : M.α₁ ≠ 0) : NonAssocAlgebra.IsNonZeroMul M.Alg :=
  M.isNonZeroMul_alg_iff.mpr (Or.inl h)
private theorem nz_α₂ {M : StructMatrix R} (h : M.α₂ ≠ 0) : NonAssocAlgebra.IsNonZeroMul M.Alg :=
  M.isNonZeroMul_alg_iff.mpr (Or.inr (Or.inl h))
private theorem nz_α₄ {M : StructMatrix R} (h : M.α₄ ≠ 0) : NonAssocAlgebra.IsNonZeroMul M.Alg :=
  M.isNonZeroMul_alg_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))
private theorem nz_β₁ {M : StructMatrix R} (h : M.β₁ ≠ 0) : NonAssocAlgebra.IsNonZeroMul M.Alg :=
  M.isNonZeroMul_alg_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

section A1toA8
variable {α₁ α₂ α₄ β₁ β₂ : R}

@[simp, grind =] theorem mscA1_α₁ : (mscA1 α₁ α₂ α₄ β₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA1_α₂ : (mscA1 α₁ α₂ α₄ β₁).α₂ = α₂ := rfl
@[simp, grind =] theorem mscA1_α₃ : (mscA1 α₁ α₂ α₄ β₁).α₃ = α₂ + 1 := rfl
@[simp, grind =] theorem mscA1_α₄ : (mscA1 α₁ α₂ α₄ β₁).α₄ = α₄ := rfl
@[simp, grind =] theorem mscA1_β₁ : (mscA1 α₁ α₂ α₄ β₁).β₁ = β₁ := rfl
@[simp, grind =] theorem mscA1_β₂ : (mscA1 α₁ α₂ α₄ β₁).β₂ = -α₁ := rfl
@[simp, grind =] theorem mscA1_β₃ : (mscA1 α₁ α₂ α₄ β₁).β₃ = -α₁ + 1 := rfl
@[simp, grind =] theorem mscA1_β₄ : (mscA1 α₁ α₂ α₄ β₁).β₄ = -α₂ := rfl
@[simp, grind =] theorem mscA1_leftTrace₁ : (mscA1 α₁ α₂ α₄ β₁).leftTrace₁ = 0 := lt1 (by simp)
@[simp, grind =] theorem mscA1_leftTrace₂ : (mscA1 α₁ α₂ α₄ β₁).leftTrace₂ = 1 := lt2 (by simp)
@[simp, grind =] theorem mscA1_rightTrace₁ : (mscA1 α₁ α₂ α₄ β₁).rightTrace₁ = 1 := rt1 (by simp)
@[simp, grind =] theorem mscA1_rightTrace₂ : (mscA1 α₁ α₂ α₄ β₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA1_traceDet : (mscA1 α₁ α₂ α₄ β₁).traceDet = -1 := tdet (by simp)
/-- `mscA1` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA1 [Nontrivial R] (α₁ α₂ α₄ β₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA1 α₁ α₂ α₄ β₁).Alg := by
  rw [isNonZeroMul_alg_iff]; by_cases h : α₂ = 0
  · exact Or.inr (Or.inr (Or.inl (by simp [h])))
  · exact Or.inr (Or.inl h)

@[simp, grind =] theorem mscA2_α₁ : (mscA2 α₁ β₁ β₂).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA2_α₂ : (mscA2 α₁ β₁ β₂).α₂ = 0 := rfl
@[simp, grind =] theorem mscA2_α₃ : (mscA2 α₁ β₁ β₂).α₃ = 0 := rfl
@[simp, grind =] theorem mscA2_α₄ : (mscA2 α₁ β₁ β₂).α₄ = 1 := rfl
@[simp, grind =] theorem mscA2_β₁ : (mscA2 α₁ β₁ β₂).β₁ = β₁ := rfl
@[simp, grind =] theorem mscA2_β₂ : (mscA2 α₁ β₁ β₂).β₂ = β₂ := rfl
@[simp, grind =] theorem mscA2_β₃ : (mscA2 α₁ β₁ β₂).β₃ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA2_β₄ : (mscA2 α₁ β₁ β₂).β₄ = 0 := rfl
@[simp, grind =] theorem mscA2_leftTrace₁ : (mscA2 α₁ β₁ β₂).leftTrace₁ = α₁ + β₂ := rfl
@[simp, grind =] theorem mscA2_leftTrace₂ : (mscA2 α₁ β₁ β₂).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA2_rightTrace₁ : (mscA2 α₁ β₁ β₂).rightTrace₁ = 1 := rt1 (by simp)
@[simp, grind =] theorem mscA2_rightTrace₂ : (mscA2 α₁ β₁ β₂).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA2_traceDet : (mscA2 α₁ β₁ β₂).traceDet = 0 := tdet (by simp)
/-- `mscA2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA2 [Nontrivial R] (α₁ β₁ β₂ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA2 α₁ β₁ β₂).Alg := nz_α₄ one_ne_zero

@[simp, grind =] theorem mscA3_α₁ : (mscA3 β₁ β₂).α₁ = 0 := rfl
@[simp, grind =] theorem mscA3_α₂ : (mscA3 β₁ β₂).α₂ = 1 := rfl
@[simp, grind =] theorem mscA3_α₃ : (mscA3 β₁ β₂).α₃ = 1 := rfl
@[simp, grind =] theorem mscA3_α₄ : (mscA3 β₁ β₂).α₄ = 0 := rfl
@[simp, grind =] theorem mscA3_β₁ : (mscA3 β₁ β₂).β₁ = β₁ := rfl
@[simp, grind =] theorem mscA3_β₂ : (mscA3 β₁ β₂).β₂ = β₂ := rfl
@[simp, grind =] theorem mscA3_β₃ : (mscA3 β₁ β₂).β₃ = 1 := rfl
@[simp, grind =] theorem mscA3_β₄ : (mscA3 β₁ β₂).β₄ = -1 := rfl
@[simp, grind =] theorem mscA3_leftTrace₁ : (mscA3 β₁ β₂).leftTrace₁ = β₂ := lt1 (by simp)
@[simp, grind =] theorem mscA3_leftTrace₂ : (mscA3 β₁ β₂).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA3_rightTrace₁ : (mscA3 β₁ β₂).rightTrace₁ = 1 := rt1 (by simp)
@[simp, grind =] theorem mscA3_rightTrace₂ : (mscA3 β₁ β₂).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA3_traceDet : (mscA3 β₁ β₂).traceDet = 0 := tdet (by simp)
/-- `mscA3` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA3 [Nontrivial R] (β₁ β₂ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA3 β₁ β₂).Alg := nz_α₂ one_ne_zero

@[simp, grind =] theorem mscA4_α₁ : (mscA4 α₁ β₂).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA4_α₂ : (mscA4 α₁ β₂).α₂ = 0 := rfl
@[simp, grind =] theorem mscA4_α₃ : (mscA4 α₁ β₂).α₃ = 0 := rfl
@[simp, grind =] theorem mscA4_α₄ : (mscA4 α₁ β₂).α₄ = 0 := rfl
@[simp, grind =] theorem mscA4_β₁ : (mscA4 α₁ β₂).β₁ = 0 := rfl
@[simp, grind =] theorem mscA4_β₂ : (mscA4 α₁ β₂).β₂ = β₂ := rfl
@[simp, grind =] theorem mscA4_β₃ : (mscA4 α₁ β₂).β₃ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA4_β₄ : (mscA4 α₁ β₂).β₄ = 0 := rfl
@[simp, grind =] theorem mscA4_leftTrace₁ : (mscA4 α₁ β₂).leftTrace₁ = α₁ + β₂ := rfl
@[simp, grind =] theorem mscA4_leftTrace₂ : (mscA4 α₁ β₂).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA4_rightTrace₁ : (mscA4 α₁ β₂).rightTrace₁ = 1 := rt1 (by simp)
@[simp, grind =] theorem mscA4_rightTrace₂ : (mscA4 α₁ β₂).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA4_traceDet : (mscA4 α₁ β₂).traceDet = 0 := tdet (by simp)
/-- `mscA4` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA4 [Nontrivial R] (α₁ β₂ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA4 α₁ β₂).Alg := by
  rw [isNonZeroMul_alg_iff]; by_cases h : α₁ = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h])))))))
  · exact Or.inl h

@[simp, grind =] theorem mscA5_α₁ : (mscA5 α₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA5_α₂ : (mscA5 α₁).α₂ = 0 := rfl
@[simp, grind =] theorem mscA5_α₃ : (mscA5 α₁).α₃ = 0 := rfl
@[simp, grind =] theorem mscA5_α₄ : (mscA5 α₁).α₄ = 0 := rfl
@[simp, grind =] theorem mscA5_β₁ : (mscA5 α₁).β₁ = 1 := rfl
@[simp, grind =] theorem mscA5_β₂ : (mscA5 α₁).β₂ = 2 * α₁ - 1 := rfl
@[simp, grind =] theorem mscA5_β₃ : (mscA5 α₁).β₃ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA5_β₄ : (mscA5 α₁).β₄ = 0 := rfl
@[simp, grind =] theorem mscA5_leftTrace₁ : (mscA5 α₁).leftTrace₁ = 3 * α₁ - 1 :=
  lt1 (by simp; ring)
@[simp, grind =] theorem mscA5_leftTrace₂ : (mscA5 α₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA5_rightTrace₁ : (mscA5 α₁).rightTrace₁ = 1 := rt1 (by simp)
@[simp, grind =] theorem mscA5_rightTrace₂ : (mscA5 α₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA5_traceDet : (mscA5 α₁).traceDet = 0 := tdet (by simp)
/-- `mscA5` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA5 [Nontrivial R] (α₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA5 α₁).Alg := nz_β₁ one_ne_zero

@[simp, grind =] theorem mscA6_α₁ : (mscA6 α₁ β₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA6_α₂ : (mscA6 α₁ β₁).α₂ = 0 := rfl
@[simp, grind =] theorem mscA6_α₃ : (mscA6 α₁ β₁).α₃ = 0 := rfl
@[simp, grind =] theorem mscA6_α₄ : (mscA6 α₁ β₁).α₄ = 1 := rfl
@[simp, grind =] theorem mscA6_β₁ : (mscA6 α₁ β₁).β₁ = β₁ := rfl
@[simp, grind =] theorem mscA6_β₂ : (mscA6 α₁ β₁).β₂ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA6_β₃ : (mscA6 α₁ β₁).β₃ = -α₁ := rfl
@[simp, grind =] theorem mscA6_β₄ : (mscA6 α₁ β₁).β₄ = 0 := rfl
@[simp, grind =] theorem mscA6_leftTrace₁ : (mscA6 α₁ β₁).leftTrace₁ = 1 := lt1 (by simp)
@[simp, grind =] theorem mscA6_leftTrace₂ : (mscA6 α₁ β₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA6_rightTrace₁ : (mscA6 α₁ β₁).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA6_rightTrace₂ : (mscA6 α₁ β₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA6_traceDet : (mscA6 α₁ β₁).traceDet = 0 := tdet (by simp)
/-- `mscA6` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA6 [Nontrivial R] (α₁ β₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA6 α₁ β₁).Alg := nz_α₄ one_ne_zero

@[simp, grind =] theorem mscA7_α₁ : (mscA7 β₁).α₁ = 0 := rfl
@[simp, grind =] theorem mscA7_α₂ : (mscA7 β₁).α₂ = 1 := rfl
@[simp, grind =] theorem mscA7_α₃ : (mscA7 β₁).α₃ = 1 := rfl
@[simp, grind =] theorem mscA7_α₄ : (mscA7 β₁).α₄ = 0 := rfl
@[simp, grind =] theorem mscA7_β₁ : (mscA7 β₁).β₁ = β₁ := rfl
@[simp, grind =] theorem mscA7_β₂ : (mscA7 β₁).β₂ = 1 := rfl
@[simp, grind =] theorem mscA7_β₃ : (mscA7 β₁).β₃ = 0 := rfl
@[simp, grind =] theorem mscA7_β₄ : (mscA7 β₁).β₄ = -1 := rfl
@[simp, grind =] theorem mscA7_leftTrace₁ : (mscA7 β₁).leftTrace₁ = 1 := lt1 (by simp)
@[simp, grind =] theorem mscA7_leftTrace₂ : (mscA7 β₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA7_rightTrace₁ : (mscA7 β₁).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA7_rightTrace₂ : (mscA7 β₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA7_traceDet : (mscA7 β₁).traceDet = 0 := tdet (by simp)
/-- `mscA7` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA7 [Nontrivial R] (β₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA7 β₁).Alg := nz_α₂ one_ne_zero

@[simp, grind =] theorem mscA8_α₁ : (mscA8 α₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA8_α₂ : (mscA8 α₁).α₂ = 0 := rfl
@[simp, grind =] theorem mscA8_α₃ : (mscA8 α₁).α₃ = 0 := rfl
@[simp, grind =] theorem mscA8_α₄ : (mscA8 α₁).α₄ = 0 := rfl
@[simp, grind =] theorem mscA8_β₁ : (mscA8 α₁).β₁ = 0 := rfl
@[simp, grind =] theorem mscA8_β₂ : (mscA8 α₁).β₂ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA8_β₃ : (mscA8 α₁).β₃ = -α₁ := rfl
@[simp, grind =] theorem mscA8_β₄ : (mscA8 α₁).β₄ = 0 := rfl
@[simp, grind =] theorem mscA8_leftTrace₁ : (mscA8 α₁).leftTrace₁ = 1 := lt1 (by simp)
@[simp, grind =] theorem mscA8_leftTrace₂ : (mscA8 α₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA8_rightTrace₁ : (mscA8 α₁).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA8_rightTrace₂ : (mscA8 α₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA8_traceDet : (mscA8 α₁).traceDet = 0 := tdet (by simp)
/-- `mscA8` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA8 [Nontrivial R] (α₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA8 α₁).Alg := by
  rw [isNonZeroMul_alg_iff]; by_cases h : α₁ = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h]))))))
  · exact Or.inl h
end A1toA8

section A10toA12
variable (R)
@[simp, grind =] theorem mscA10_α₁ : (mscA10 R).α₁ = 0 := rfl
@[simp, grind =] theorem mscA10_α₂ : (mscA10 R).α₂ = 1 := rfl
@[simp, grind =] theorem mscA10_α₃ : (mscA10 R).α₃ = 1 := rfl
@[simp, grind =] theorem mscA10_α₄ : (mscA10 R).α₄ = 0 := rfl
@[simp, grind =] theorem mscA10_β₁ : (mscA10 R).β₁ = 0 := rfl
@[simp, grind =] theorem mscA10_β₂ : (mscA10 R).β₂ = 0 := rfl
@[simp, grind =] theorem mscA10_β₃ : (mscA10 R).β₃ = 0 := rfl
@[simp, grind =] theorem mscA10_β₄ : (mscA10 R).β₄ = -1 := rfl
@[simp, grind =] theorem mscA10_leftTrace₁ : (mscA10 R).leftTrace₁ = 0 := lt1 (by simp)
@[simp, grind =] theorem mscA10_leftTrace₂ : (mscA10 R).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA10_rightTrace₁ : (mscA10 R).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA10_rightTrace₂ : (mscA10 R).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA10_traceDet : (mscA10 R).traceDet = 0 := tdet (by simp)
/-- `mscA10` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA10 [Nontrivial R] : NonAssocAlgebra.IsNonZeroMul (mscA10 R).Alg :=
  nz_α₂ one_ne_zero

@[simp, grind =] theorem mscA11_α₁ : (mscA11 R).α₁ = 0 := rfl
@[simp, grind =] theorem mscA11_α₂ : (mscA11 R).α₂ = 1 := rfl
@[simp, grind =] theorem mscA11_α₃ : (mscA11 R).α₃ = 1 := rfl
@[simp, grind =] theorem mscA11_α₄ : (mscA11 R).α₄ = 0 := rfl
@[simp, grind =] theorem mscA11_β₁ : (mscA11 R).β₁ = 1 := rfl
@[simp, grind =] theorem mscA11_β₂ : (mscA11 R).β₂ = 0 := rfl
@[simp, grind =] theorem mscA11_β₃ : (mscA11 R).β₃ = 0 := rfl
@[simp, grind =] theorem mscA11_β₄ : (mscA11 R).β₄ = -1 := rfl
@[simp, grind =] theorem mscA11_leftTrace₁ : (mscA11 R).leftTrace₁ = 0 := lt1 (by simp)
@[simp, grind =] theorem mscA11_leftTrace₂ : (mscA11 R).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA11_rightTrace₁ : (mscA11 R).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA11_rightTrace₂ : (mscA11 R).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA11_traceDet : (mscA11 R).traceDet = 0 := tdet (by simp)
/-- `mscA11` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA11 [Nontrivial R] : NonAssocAlgebra.IsNonZeroMul (mscA11 R).Alg :=
  nz_α₂ one_ne_zero

@[simp, grind =] theorem mscA12_α₁ : (mscA12 R).α₁ = 0 := rfl
@[simp, grind =] theorem mscA12_α₂ : (mscA12 R).α₂ = 0 := rfl
@[simp, grind =] theorem mscA12_α₃ : (mscA12 R).α₃ = 0 := rfl
@[simp, grind =] theorem mscA12_α₄ : (mscA12 R).α₄ = 0 := rfl
@[simp, grind =] theorem mscA12_β₁ : (mscA12 R).β₁ = 1 := rfl
@[simp, grind =] theorem mscA12_β₂ : (mscA12 R).β₂ = 0 := rfl
@[simp, grind =] theorem mscA12_β₃ : (mscA12 R).β₃ = 0 := rfl
@[simp, grind =] theorem mscA12_β₄ : (mscA12 R).β₄ = 0 := rfl
@[simp, grind =] theorem mscA12_leftTrace₁ : (mscA12 R).leftTrace₁ = 0 := lt1 (by simp)
@[simp, grind =] theorem mscA12_leftTrace₂ : (mscA12 R).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA12_rightTrace₁ : (mscA12 R).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA12_rightTrace₂ : (mscA12 R).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA12_traceDet : (mscA12 R).traceDet = 0 := tdet (by simp)
/-- `mscA12` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA12 [Nontrivial R] : NonAssocAlgebra.IsNonZeroMul (mscA12 R).Alg :=
  nz_β₁ one_ne_zero
end A10toA12

section Char2API
variable {α₁ β₁ β₂ : R}

@[simp, grind =] theorem mscA3Char2_α₁ : (mscA3Char2 α₁ β₂).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA3Char2_α₂ : (mscA3Char2 α₁ β₂).α₂ = 1 := rfl
@[simp, grind =] theorem mscA3Char2_α₃ : (mscA3Char2 α₁ β₂).α₃ = 1 := rfl
@[simp, grind =] theorem mscA3Char2_α₄ : (mscA3Char2 α₁ β₂).α₄ = 0 := rfl
@[simp, grind =] theorem mscA3Char2_β₁ : (mscA3Char2 α₁ β₂).β₁ = 0 := rfl
@[simp, grind =] theorem mscA3Char2_β₂ : (mscA3Char2 α₁ β₂).β₂ = β₂ := rfl
@[simp, grind =] theorem mscA3Char2_β₃ : (mscA3Char2 α₁ β₂).β₃ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA3Char2_β₄ : (mscA3Char2 α₁ β₂).β₄ = 1 := rfl
@[simp, grind =] theorem mscA3Char2_leftTrace₁ : (mscA3Char2 α₁ β₂).leftTrace₁ = α₁ + β₂ := rfl
@[simp, grind =] theorem mscA3Char2_leftTrace₂ : (mscA3Char2 α₁ β₂).leftTrace₂ = 2 :=
  lt2 (by simp; ring)
@[simp, grind =] theorem mscA3Char2_rightTrace₁ : (mscA3Char2 α₁ β₂).rightTrace₁ = 1 :=
  rt1 (by simp)
@[simp, grind =] theorem mscA3Char2_rightTrace₂ : (mscA3Char2 α₁ β₂).rightTrace₂ = 2 :=
  rt2 (by simp; ring)
@[simp, grind =] theorem mscA3Char2_traceDet :
    (mscA3Char2 α₁ β₂).traceDet = 2 * (α₁ + β₂ - 1) := tdet (by simp; ring)
/-- `mscA3Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA3Char2 [Nontrivial R] (α₁ β₂ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA3Char2 α₁ β₂).Alg := nz_α₂ one_ne_zero

@[simp, grind =] theorem mscA5Char2_α₁ : (mscA5Char2 α₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA5Char2_α₂ : (mscA5Char2 α₁).α₂ = 0 := rfl
@[simp, grind =] theorem mscA5Char2_α₃ : (mscA5Char2 α₁).α₃ = 0 := rfl
@[simp, grind =] theorem mscA5Char2_α₄ : (mscA5Char2 α₁).α₄ = 0 := rfl
@[simp, grind =] theorem mscA5Char2_β₁ : (mscA5Char2 α₁).β₁ = 1 := rfl
@[simp, grind =] theorem mscA5Char2_β₂ : (mscA5Char2 α₁).β₂ = 1 := rfl
@[simp, grind =] theorem mscA5Char2_β₃ : (mscA5Char2 α₁).β₃ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA5Char2_β₄ : (mscA5Char2 α₁).β₄ = 0 := rfl
@[simp, grind =] theorem mscA5Char2_leftTrace₁ : (mscA5Char2 α₁).leftTrace₁ = α₁ + 1 := rfl
@[simp, grind =] theorem mscA5Char2_leftTrace₂ : (mscA5Char2 α₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA5Char2_rightTrace₁ : (mscA5Char2 α₁).rightTrace₁ = 1 := rt1 (by simp)
@[simp, grind =] theorem mscA5Char2_rightTrace₂ : (mscA5Char2 α₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA5Char2_traceDet : (mscA5Char2 α₁).traceDet = 0 := tdet (by simp)
/-- `mscA5Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA5Char2 [Nontrivial R] (α₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA5Char2 α₁).Alg := nz_β₁ one_ne_zero

@[simp, grind =] theorem mscA6Char2_α₁ : (mscA6Char2 α₁ β₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA6Char2_α₂ : (mscA6Char2 α₁ β₁).α₂ = 0 := rfl
@[simp, grind =] theorem mscA6Char2_α₃ : (mscA6Char2 α₁ β₁).α₃ = 0 := rfl
@[simp, grind =] theorem mscA6Char2_α₄ : (mscA6Char2 α₁ β₁).α₄ = 1 := rfl
@[simp, grind =] theorem mscA6Char2_β₁ : (mscA6Char2 α₁ β₁).β₁ = β₁ := rfl
@[simp, grind =] theorem mscA6Char2_β₂ : (mscA6Char2 α₁ β₁).β₂ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA6Char2_β₃ : (mscA6Char2 α₁ β₁).β₃ = α₁ := rfl
@[simp, grind =] theorem mscA6Char2_β₄ : (mscA6Char2 α₁ β₁).β₄ = 0 := rfl
@[simp, grind =] theorem mscA6Char2_leftTrace₁ : (mscA6Char2 α₁ β₁).leftTrace₁ = 1 := lt1 (by simp)
@[simp, grind =] theorem mscA6Char2_leftTrace₂ : (mscA6Char2 α₁ β₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA6Char2_rightTrace₁ : (mscA6Char2 α₁ β₁).rightTrace₁ = 2 * α₁ :=
  rt1 (by simp; ring)
@[simp, grind =] theorem mscA6Char2_rightTrace₂ : (mscA6Char2 α₁ β₁).rightTrace₂ = 0 :=
  rt2 (by simp)
@[simp, grind =] theorem mscA6Char2_traceDet : (mscA6Char2 α₁ β₁).traceDet = 0 := tdet (by simp)
/-- `mscA6Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA6Char2 [Nontrivial R] (α₁ β₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA6Char2 α₁ β₁).Alg := nz_α₄ one_ne_zero

@[simp, grind =] theorem mscA7Char2_α₁ : (mscA7Char2 α₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA7Char2_α₂ : (mscA7Char2 α₁).α₂ = 1 := rfl
@[simp, grind =] theorem mscA7Char2_α₃ : (mscA7Char2 α₁).α₃ = 1 := rfl
@[simp, grind =] theorem mscA7Char2_α₄ : (mscA7Char2 α₁).α₄ = 0 := rfl
@[simp, grind =] theorem mscA7Char2_β₁ : (mscA7Char2 α₁).β₁ = 0 := rfl
@[simp, grind =] theorem mscA7Char2_β₂ : (mscA7Char2 α₁).β₂ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA7Char2_β₃ : (mscA7Char2 α₁).β₃ = α₁ := rfl
@[simp, grind =] theorem mscA7Char2_β₄ : (mscA7Char2 α₁).β₄ = 1 := rfl
@[simp, grind =] theorem mscA7Char2_leftTrace₁ : (mscA7Char2 α₁).leftTrace₁ = 1 := lt1 (by simp)
@[simp, grind =] theorem mscA7Char2_leftTrace₂ : (mscA7Char2 α₁).leftTrace₂ = 2 :=
  lt2 (by simp; ring)
@[simp, grind =] theorem mscA7Char2_rightTrace₁ : (mscA7Char2 α₁).rightTrace₁ = 2 * α₁ :=
  rt1 (by simp; ring)
@[simp, grind =] theorem mscA7Char2_rightTrace₂ : (mscA7Char2 α₁).rightTrace₂ = 2 :=
  rt2 (by simp; ring)
@[simp, grind =] theorem mscA7Char2_traceDet : (mscA7Char2 α₁).traceDet = 2 * (1 - 2 * α₁) :=
  tdet (by simp; ring)
/-- `mscA7Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA7Char2 [Nontrivial R] (α₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA7Char2 α₁).Alg := nz_α₂ one_ne_zero

@[simp, grind =] theorem mscA8Char2_α₁ : (mscA8Char2 α₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA8Char2_α₂ : (mscA8Char2 α₁).α₂ = 0 := rfl
@[simp, grind =] theorem mscA8Char2_α₃ : (mscA8Char2 α₁).α₃ = 0 := rfl
@[simp, grind =] theorem mscA8Char2_α₄ : (mscA8Char2 α₁).α₄ = 0 := rfl
@[simp, grind =] theorem mscA8Char2_β₁ : (mscA8Char2 α₁).β₁ = 0 := rfl
@[simp, grind =] theorem mscA8Char2_β₂ : (mscA8Char2 α₁).β₂ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA8Char2_β₃ : (mscA8Char2 α₁).β₃ = α₁ := rfl
@[simp, grind =] theorem mscA8Char2_β₄ : (mscA8Char2 α₁).β₄ = 0 := rfl
@[simp, grind =] theorem mscA8Char2_leftTrace₁ : (mscA8Char2 α₁).leftTrace₁ = 1 := lt1 (by simp)
@[simp, grind =] theorem mscA8Char2_leftTrace₂ : (mscA8Char2 α₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA8Char2_rightTrace₁ : (mscA8Char2 α₁).rightTrace₁ = 2 * α₁ :=
  rt1 (by simp; ring)
@[simp, grind =] theorem mscA8Char2_rightTrace₂ : (mscA8Char2 α₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA8Char2_traceDet : (mscA8Char2 α₁).traceDet = 0 := tdet (by simp)
/-- `mscA8Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA8Char2 [Nontrivial R] (α₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA8Char2 α₁).Alg := by
  rw [isNonZeroMul_alg_iff]; by_cases h : α₁ = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h]))))))
  · exact Or.inl h

variable (R)
@[simp, grind =] theorem mscA9Char2_α₁ : (mscA9Char2 R).α₁ = 1 := rfl
@[simp, grind =] theorem mscA9Char2_α₂ : (mscA9Char2 R).α₂ = 0 := rfl
@[simp, grind =] theorem mscA9Char2_α₃ : (mscA9Char2 R).α₃ = 0 := rfl
@[simp, grind =] theorem mscA9Char2_α₄ : (mscA9Char2 R).α₄ = 0 := rfl
@[simp, grind =] theorem mscA9Char2_β₁ : (mscA9Char2 R).β₁ = 1 := rfl
@[simp, grind =] theorem mscA9Char2_β₂ : (mscA9Char2 R).β₂ = 0 := rfl
@[simp, grind =] theorem mscA9Char2_β₃ : (mscA9Char2 R).β₃ = 1 := rfl
@[simp, grind =] theorem mscA9Char2_β₄ : (mscA9Char2 R).β₄ = 0 := rfl
@[simp, grind =] theorem mscA9Char2_leftTrace₁ : (mscA9Char2 R).leftTrace₁ = 1 := lt1 (by simp)
@[simp, grind =] theorem mscA9Char2_leftTrace₂ : (mscA9Char2 R).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA9Char2_rightTrace₁ : (mscA9Char2 R).rightTrace₁ = 2 :=
  rt1 (by simp; ring)
@[simp, grind =] theorem mscA9Char2_rightTrace₂ : (mscA9Char2 R).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA9Char2_traceDet : (mscA9Char2 R).traceDet = 0 := tdet (by simp)
/-- `mscA9Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA9Char2 [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (mscA9Char2 R).Alg := nz_α₁ one_ne_zero

@[simp, grind =] theorem mscA10Char2_α₁ : (mscA10Char2 R).α₁ = 0 := rfl
@[simp, grind =] theorem mscA10Char2_α₂ : (mscA10Char2 R).α₂ = 1 := rfl
@[simp, grind =] theorem mscA10Char2_α₃ : (mscA10Char2 R).α₃ = 1 := rfl
@[simp, grind =] theorem mscA10Char2_α₄ : (mscA10Char2 R).α₄ = 0 := rfl
@[simp, grind =] theorem mscA10Char2_β₁ : (mscA10Char2 R).β₁ = 0 := rfl
@[simp, grind =] theorem mscA10Char2_β₂ : (mscA10Char2 R).β₂ = 0 := rfl
@[simp, grind =] theorem mscA10Char2_β₃ : (mscA10Char2 R).β₃ = 0 := rfl
@[simp, grind =] theorem mscA10Char2_β₄ : (mscA10Char2 R).β₄ = 1 := rfl
@[simp, grind =] theorem mscA10Char2_leftTrace₁ : (mscA10Char2 R).leftTrace₁ = 0 := lt1 (by simp)
@[simp, grind =] theorem mscA10Char2_leftTrace₂ : (mscA10Char2 R).leftTrace₂ = 2 :=
  lt2 (by simp; ring)
@[simp, grind =] theorem mscA10Char2_rightTrace₁ : (mscA10Char2 R).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA10Char2_rightTrace₂ : (mscA10Char2 R).rightTrace₂ = 2 :=
  rt2 (by simp; ring)
@[simp, grind =] theorem mscA10Char2_traceDet : (mscA10Char2 R).traceDet = 0 := tdet (by simp)
/-- `mscA10Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA10Char2 [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (mscA10Char2 R).Alg := nz_α₂ one_ne_zero

@[simp, grind =] theorem mscA11Char2_α₁ : (mscA11Char2 R).α₁ = 1 := rfl
@[simp, grind =] theorem mscA11Char2_α₂ : (mscA11Char2 R).α₂ = 1 := rfl
@[simp, grind =] theorem mscA11Char2_α₃ : (mscA11Char2 R).α₃ = 1 := rfl
@[simp, grind =] theorem mscA11Char2_α₄ : (mscA11Char2 R).α₄ = 0 := rfl
@[simp, grind =] theorem mscA11Char2_β₁ : (mscA11Char2 R).β₁ = 0 := rfl
@[simp, grind =] theorem mscA11Char2_β₂ : (mscA11Char2 R).β₂ = 1 := rfl
@[simp, grind =] theorem mscA11Char2_β₃ : (mscA11Char2 R).β₃ = 1 := rfl
@[simp, grind =] theorem mscA11Char2_β₄ : (mscA11Char2 R).β₄ = 1 := rfl
@[simp, grind =] theorem mscA11Char2_leftTrace₁ : (mscA11Char2 R).leftTrace₁ = 2 :=
  lt1 (by simp; ring)
@[simp, grind =] theorem mscA11Char2_leftTrace₂ : (mscA11Char2 R).leftTrace₂ = 2 :=
  lt2 (by simp; ring)
@[simp, grind =] theorem mscA11Char2_rightTrace₁ : (mscA11Char2 R).rightTrace₁ = 2 :=
  rt1 (by simp; ring)
@[simp, grind =] theorem mscA11Char2_rightTrace₂ : (mscA11Char2 R).rightTrace₂ = 2 :=
  rt2 (by simp; ring)
@[simp, grind =] theorem mscA11Char2_traceDet : (mscA11Char2 R).traceDet = 0 := tdet (by simp)
/-- `mscA11Char2` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA11Char2 [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (mscA11Char2 R).Alg := nz_α₁ one_ne_zero
end Char2API

section Char3API
variable {α₁ : R}
@[simp, grind =] theorem mscA5Char3_α₁ : (mscA5Char3 α₁).α₁ = α₁ := rfl
@[simp, grind =] theorem mscA5Char3_α₂ : (mscA5Char3 α₁).α₂ = 0 := rfl
@[simp, grind =] theorem mscA5Char3_α₃ : (mscA5Char3 α₁).α₃ = 0 := rfl
@[simp, grind =] theorem mscA5Char3_α₄ : (mscA5Char3 α₁).α₄ = 0 := rfl
@[simp, grind =] theorem mscA5Char3_β₁ : (mscA5Char3 α₁).β₁ = 1 := rfl
@[simp, grind =] theorem mscA5Char3_β₂ : (mscA5Char3 α₁).β₂ = -1 - α₁ := rfl
@[simp, grind =] theorem mscA5Char3_β₃ : (mscA5Char3 α₁).β₃ = 1 - α₁ := rfl
@[simp, grind =] theorem mscA5Char3_β₄ : (mscA5Char3 α₁).β₄ = 0 := rfl
@[simp, grind =] theorem mscA5Char3_leftTrace₁ : (mscA5Char3 α₁).leftTrace₁ = -1 := lt1 (by simp)
@[simp, grind =] theorem mscA5Char3_leftTrace₂ : (mscA5Char3 α₁).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA5Char3_rightTrace₁ : (mscA5Char3 α₁).rightTrace₁ = 1 := rt1 (by simp)
@[simp, grind =] theorem mscA5Char3_rightTrace₂ : (mscA5Char3 α₁).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA5Char3_traceDet : (mscA5Char3 α₁).traceDet = 0 := tdet (by simp)
/-- `mscA5Char3` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA5Char3 [Nontrivial R] (α₁ : R) :
    NonAssocAlgebra.IsNonZeroMul (mscA5Char3 α₁).Alg := nz_β₁ one_ne_zero

variable (R)
@[simp, grind =] theorem mscA11Char3_α₁ : (mscA11Char3 R).α₁ = 1 := rfl
@[simp, grind =] theorem mscA11Char3_α₂ : (mscA11Char3 R).α₂ = 0 := rfl
@[simp, grind =] theorem mscA11Char3_α₃ : (mscA11Char3 R).α₃ = 0 := rfl
@[simp, grind =] theorem mscA11Char3_α₄ : (mscA11Char3 R).α₄ = 0 := rfl
@[simp, grind =] theorem mscA11Char3_β₁ : (mscA11Char3 R).β₁ = 1 := rfl
@[simp, grind =] theorem mscA11Char3_β₂ : (mscA11Char3 R).β₂ = -1 := rfl
@[simp, grind =] theorem mscA11Char3_β₃ : (mscA11Char3 R).β₃ = -1 := rfl
@[simp, grind =] theorem mscA11Char3_β₄ : (mscA11Char3 R).β₄ = 0 := rfl
@[simp, grind =] theorem mscA11Char3_leftTrace₁ : (mscA11Char3 R).leftTrace₁ = 0 := lt1 (by simp)
@[simp, grind =] theorem mscA11Char3_leftTrace₂ : (mscA11Char3 R).leftTrace₂ = 0 := lt2 (by simp)
@[simp, grind =] theorem mscA11Char3_rightTrace₁ : (mscA11Char3 R).rightTrace₁ = 0 := rt1 (by simp)
@[simp, grind =] theorem mscA11Char3_rightTrace₂ : (mscA11Char3 R).rightTrace₂ = 0 := rt2 (by simp)
@[simp, grind =] theorem mscA11Char3_traceDet : (mscA11Char3 R).traceDet = 0 := tdet (by simp)
/-- `mscA11Char3` has nonzero multiplication over every nontrivial commutative ring. -/
theorem isNonZeroMul_mscA11Char3 [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (mscA11Char3 R).Alg := nz_α₁ one_ne_zero
end Char3API

end CanonicalAPI

section A9API
variable (F : Type*) [Field F]
@[simp, grind =] theorem mscA9_α₁ : (mscA9 F).α₁ = (3 : F)⁻¹ := rfl
@[simp, grind =] theorem mscA9_α₂ : (mscA9 F).α₂ = 0 := rfl
@[simp, grind =] theorem mscA9_α₃ : (mscA9 F).α₃ = 0 := rfl
@[simp, grind =] theorem mscA9_α₄ : (mscA9 F).α₄ = 0 := rfl
@[simp, grind =] theorem mscA9_β₁ : (mscA9 F).β₁ = 1 := rfl
@[simp, grind =] theorem mscA9_β₂ : (mscA9 F).β₂ = 2 * (3 : F)⁻¹ := rfl
@[simp, grind =] theorem mscA9_β₃ : (mscA9 F).β₃ = -(3 : F)⁻¹ := rfl
@[simp, grind =] theorem mscA9_β₄ : (mscA9 F).β₄ = 0 := rfl
@[simp] theorem mscA9_leftTrace₁ (h3 : (3 : F) ≠ 0) : (mscA9 F).leftTrace₁ = 1 := by
  rw [leftTrace₁_def, mscA9_α₁, mscA9_β₂]
  calc (3 : F)⁻¹ + 2 * (3 : F)⁻¹ = 3 * (3 : F)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ h3
@[simp, grind =] theorem mscA9_leftTrace₂ : (mscA9 F).leftTrace₂ = 0 := by rw [leftTrace₂_def]; simp
@[simp, grind =] theorem mscA9_rightTrace₁ : (mscA9 F).rightTrace₁ = 0 := by
  rw [rightTrace₁_def]; simp
@[simp, grind =] theorem mscA9_rightTrace₂ : (mscA9 F).rightTrace₂ = 0 := by
  rw [rightTrace₂_def]; simp
@[simp, grind =] theorem mscA9_traceDet : (mscA9 F).traceDet = 0 := by rw [traceDet_def]; simp
/-- `mscA9` has nonzero multiplication over every field. -/
theorem isNonZeroMul_mscA9 : NonAssocAlgebra.IsNonZeroMul (mscA9 F).Alg :=
  (mscA9 F).isNonZeroMul_alg_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl one_ne_zero)))))
end A9API

/-! ### Sign-flip equivalences for `mscA2` and `mscA6` -/

section SignFlip
variable {F : Type*} [Field F]

/-- Basis change by `diag(1, -1)` negates `β₁` in `mscA2`. -/
theorem mscA2_changeBasis_diagNeg (α₁ β₁ β₂ : F) :
    (mscA2 α₁ β₁ β₂).changeBasis (gl2Mk 1 0 0 (-1) (by simp)) = mscA2 α₁ (-β₁) β₂ := by
  ext <;> simp [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄]

/-- Basis change by `diag(1, -1)` negates `β₁` in `mscA6`. -/
theorem mscA6_changeBasis_diagNeg (α₁ β₁ : F) :
    (mscA6 α₁ β₁).changeBasis (gl2Mk 1 0 0 (-1) (by simp)) = mscA6 α₁ (-β₁) := by
  ext <;> simp [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄]

omit [Field F] in
private theorem cast_alg_fst {M N : StructMatrix F} (h : M = N) (u : M.Alg) :
    (h ▸ u : N.Alg).fst = u.fst := by cases h; rfl
omit [Field F] in
private theorem cast_alg_snd {M N : StructMatrix F} (h : M = N) (u : M.Alg) :
    (h ▸ u : N.Alg).snd = u.snd := by cases h; rfl
private theorem cast_equiv_fst {M N P : StructMatrix F} (h : N = P) (e : M.Alg ≃ₙₐ[F] N.Alg)
    (u : M.Alg) : ((h ▸ e : M.Alg ≃ₙₐ[F] P.Alg) u).fst = (e u).fst := by cases h; rfl
private theorem cast_equiv_snd {M N P : StructMatrix F} (h : N = P) (e : M.Alg ≃ₙₐ[F] N.Alg)
    (u : M.Alg) : ((h ▸ e : M.Alg ≃ₙₐ[F] P.Alg) u).snd = (e u).snd := by cases h; rfl
private theorem cast_equiv_symm_fst {M N P : StructMatrix F} (h : N = P) (e : M.Alg ≃ₙₐ[F] N.Alg)
    (v : P.Alg) : ((h ▸ e : M.Alg ≃ₙₐ[F] P.Alg).symm v).fst = (e.symm (h.symm ▸ v)).fst := by
  cases h; rfl
private theorem cast_equiv_symm_snd {M N P : StructMatrix F} (h : N = P) (e : M.Alg ≃ₙₐ[F] N.Alg)
    (v : P.Alg) : ((h ▸ e : M.Alg ≃ₙₐ[F] P.Alg).symm v).snd = (e.symm (h.symm ▸ v)).snd := by
  cases h; rfl

/-- Sign-flip algebra equivalence `(mscA2 α₁ β₁ β₂).Alg ≃ₙₐ[F] (mscA2 α₁ (-β₁) β₂).Alg` induced
by `gl2Mk 1 0 0 (-1)`. -/
def mscA2NegBeta1AlgEquiv (α₁ β₁ β₂ : F) :
    (mscA2 α₁ β₁ β₂).Alg ≃ₙₐ[F] (mscA2 α₁ (-β₁) β₂).Alg :=
  mscA2_changeBasis_diagNeg α₁ β₁ β₂ ▸
    (mscA2 α₁ β₁ β₂).changeBasisAlgEquiv (gl2Mk 1 0 0 (-1) (by simp))

/-- Sign-flip algebra equivalence `(mscA6 α₁ β₁).Alg ≃ₙₐ[F] (mscA6 α₁ (-β₁)).Alg` induced
by `gl2Mk 1 0 0 (-1)`. -/
def mscA6NegBeta1AlgEquiv (α₁ β₁ : F) :
    (mscA6 α₁ β₁).Alg ≃ₙₐ[F] (mscA6 α₁ (-β₁)).Alg :=
  mscA6_changeBasis_diagNeg α₁ β₁ ▸
    (mscA6 α₁ β₁).changeBasisAlgEquiv (gl2Mk 1 0 0 (-1) (by simp))

@[simp, grind =] theorem mscA2NegBeta1AlgEquiv_apply_fst (α₁ β₁ β₂ : F)
    (u : (mscA2 α₁ β₁ β₂).Alg) : (mscA2NegBeta1AlgEquiv α₁ β₁ β₂ u).fst = u.fst := by
  rw [mscA2NegBeta1AlgEquiv, cast_equiv_fst]; simp
@[simp, grind =] theorem mscA2NegBeta1AlgEquiv_apply_snd (α₁ β₁ β₂ : F)
    (u : (mscA2 α₁ β₁ β₂).Alg) : (mscA2NegBeta1AlgEquiv α₁ β₁ β₂ u).snd = -u.snd := by
  rw [mscA2NegBeta1AlgEquiv, cast_equiv_snd]; simp
@[simp, grind =] theorem mscA2NegBeta1AlgEquiv_symm_apply_fst (α₁ β₁ β₂ : F)
    (v : (mscA2 α₁ (-β₁) β₂).Alg) : ((mscA2NegBeta1AlgEquiv α₁ β₁ β₂).symm v).fst = v.fst := by
  rw [mscA2NegBeta1AlgEquiv, cast_equiv_symm_fst]; simp [cast_alg_fst]
@[simp, grind =] theorem mscA2NegBeta1AlgEquiv_symm_apply_snd (α₁ β₁ β₂ : F)
    (v : (mscA2 α₁ (-β₁) β₂).Alg) : ((mscA2NegBeta1AlgEquiv α₁ β₁ β₂).symm v).snd = -v.snd := by
  rw [mscA2NegBeta1AlgEquiv, cast_equiv_symm_snd]; simp [cast_alg_snd]
@[simp, grind =] theorem mscA6NegBeta1AlgEquiv_apply_fst (α₁ β₁ : F)
    (u : (mscA6 α₁ β₁).Alg) : (mscA6NegBeta1AlgEquiv α₁ β₁ u).fst = u.fst := by
  rw [mscA6NegBeta1AlgEquiv, cast_equiv_fst]; simp
@[simp, grind =] theorem mscA6NegBeta1AlgEquiv_apply_snd (α₁ β₁ : F)
    (u : (mscA6 α₁ β₁).Alg) : (mscA6NegBeta1AlgEquiv α₁ β₁ u).snd = -u.snd := by
  rw [mscA6NegBeta1AlgEquiv, cast_equiv_snd]; simp
@[simp, grind =] theorem mscA6NegBeta1AlgEquiv_symm_apply_fst (α₁ β₁ : F)
    (v : (mscA6 α₁ (-β₁)).Alg) : ((mscA6NegBeta1AlgEquiv α₁ β₁).symm v).fst = v.fst := by
  rw [mscA6NegBeta1AlgEquiv, cast_equiv_symm_fst]; simp [cast_alg_fst]
@[simp, grind =] theorem mscA6NegBeta1AlgEquiv_symm_apply_snd (α₁ β₁ : F)
    (v : (mscA6 α₁ (-β₁)).Alg) : ((mscA6NegBeta1AlgEquiv α₁ β₁).symm v).snd = -v.snd := by
  rw [mscA6NegBeta1AlgEquiv, cast_equiv_symm_snd]; simp [cast_alg_snd]
end SignFlip

/-! ### Canonical form classification tags and equivalence relations -/

/-- Canonical form tags for nontrivial two-dimensional algebras over fields of characteristic
`≠ 2, 3`. -/
inductive CanonicalFormCharNe (F : Type*) where
  /-- Family `A₁(α₁, α₂, α₄, β₁)`. -/ | a1 (α₁ α₂ α₄ β₁ : F)
  /-- Family `A₂(α₁, β₁, β₂)`. -/ | a2 (α₁ β₁ β₂ : F)
  /-- Family `A₃(β₁, β₂)`. -/ | a3 (β₁ β₂ : F)
  /-- Family `A₄(α₁, β₂)`. -/ | a4 (α₁ β₂ : F)
  /-- Family `A₅(α₁)`. -/ | a5 (α₁ : F)
  /-- Family `A₆(α₁, β₁)`. -/ | a6 (α₁ β₁ : F)
  /-- Family `A₇(β₁)`. -/ | a7 (β₁ : F)
  /-- Family `A₈(α₁)`. -/ | a8 (α₁ : F)
  /-- Sporadic class `A₉`. -/ | a9
  /-- Sporadic class `A₁₀`. -/ | a10
  /-- Sporadic class `A₁₁`. -/ | a11
  /-- Sporadic class `A₁₂`. -/ | a12

/-- Canonical form tags for nontrivial two-dimensional algebras over fields of characteristic
`2`. -/
inductive CanonicalFormCharTwo (F : Type*) where
  /-- Family `A_{1,2}(α₁, α₂, α₄, β₁)`. -/ | a1 (α₁ α₂ α₄ β₁ : F)
  /-- Family `A_{2,2}(α₁, β₁, β₂)`. -/ | a2 (α₁ β₁ β₂ : F)
  /-- Family `A_{3,2}(α₁, β₂)`. -/ | a3 (α₁ β₂ : F)
  /-- Family `A_{4,2}(α₁, β₂)`. -/ | a4 (α₁ β₂ : F)
  /-- Family `A_{5,2}(α₁)`. -/ | a5 (α₁ : F)
  /-- Family `A_{6,2}(α₁, β₁)`. -/ | a6 (α₁ β₁ : F)
  /-- Family `A_{7,2}(α₁)`. -/ | a7 (α₁ : F)
  /-- Family `A_{8,2}(α₁)`. -/ | a8 (α₁ : F)
  /-- Sporadic class `A_{9,2}`. -/ | a9
  /-- Sporadic class `A_{10,2}`. -/ | a10
  /-- Sporadic class `A_{11,2}`. -/ | a11
  /-- Sporadic class `A_{12,2}`. -/ | a12

/-- Canonical form tags for nontrivial two-dimensional algebras over fields of characteristic
`3`. -/
inductive CanonicalFormCharThree (F : Type*) where
  /-- Family `A_{1,3}(α₁, α₂, α₄, β₁)`. -/ | a1 (α₁ α₂ α₄ β₁ : F)
  /-- Family `A_{2,3}(α₁, β₁, β₂)`. -/ | a2 (α₁ β₁ β₂ : F)
  /-- Family `A_{3,3}(β₁, β₂)`. -/ | a3 (β₁ β₂ : F)
  /-- Family `A_{4,3}(α₁, β₂)`. -/ | a4 (α₁ β₂ : F)
  /-- Family `A_{5,3}(α₁)`. -/ | a5 (α₁ : F)
  /-- Family `A_{6,3}(α₁, β₁)`. -/ | a6 (α₁ β₁ : F)
  /-- Family `A_{7,3}(β₁)`. -/ | a7 (β₁ : F)
  /-- Family `A_{8,3}(α₁)`. -/ | a8 (α₁ : F)
  /-- Sporadic class `A_{9,3}` (`mscA11`). -/ | a9
  /-- Sporadic class `A_{10,3}` (`mscA10`). -/ | a10
  /-- Sporadic class `A_{11,3}` (`mscA11Char3`). -/ | a11
  /-- Sporadic class `A_{12,3}` (`mscA12`). -/ | a12

namespace CanonicalFormCharNe

/-- Structure-constants matrix associated to a `char ≠ 2, 3` canonical form tag. -/
def toStructMatrix {F : Type*} [Field F] : CanonicalFormCharNe F → StructMatrix F
  | a1 α₁ α₂ α₄ β₁ => mscA1 α₁ α₂ α₄ β₁ | a2 α₁ β₁ β₂ => mscA2 α₁ β₁ β₂
  | a3 β₁ β₂ => mscA3 β₁ β₂ | a4 α₁ β₂ => mscA4 α₁ β₂ | a5 α₁ => mscA5 α₁
  | a6 α₁ β₁ => mscA6 α₁ β₁ | a7 β₁ => mscA7 β₁ | a8 α₁ => mscA8 α₁
  | a9 => mscA9 F | a10 => mscA10 F | a11 => mscA11 F | a12 => mscA12 F

section ToStructMatrixSimp
variable {F : Type*} [Field F] {α₁ α₂ α₄ β₁ β₂ : F}
@[simp, grind =] theorem toStructMatrix_a1 : (a1 α₁ α₂ α₄ β₁).toStructMatrix =
    mscA1 α₁ α₂ α₄ β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a2 : (a2 α₁ β₁ β₂).toStructMatrix = mscA2 α₁ β₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a3 : (a3 β₁ β₂).toStructMatrix = mscA3 β₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a4 : (a4 α₁ β₂).toStructMatrix = mscA4 α₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a5 : (a5 α₁).toStructMatrix = mscA5 α₁ := rfl
@[simp, grind =] theorem toStructMatrix_a6 : (a6 α₁ β₁).toStructMatrix = mscA6 α₁ β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a7 : (a7 β₁).toStructMatrix = mscA7 β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a8 : (a8 α₁).toStructMatrix = mscA8 α₁ := rfl
@[simp, grind =] theorem toStructMatrix_a9 : (a9 : CanonicalFormCharNe F).toStructMatrix =
    mscA9 F := rfl
@[simp, grind =] theorem toStructMatrix_a10 : (a10 : CanonicalFormCharNe F).toStructMatrix =
    mscA10 F := rfl
@[simp, grind =] theorem toStructMatrix_a11 : (a11 : CanonicalFormCharNe F).toStructMatrix =
    mscA11 F := rfl
@[simp, grind =] theorem toStructMatrix_a12 : (a12 : CanonicalFormCharNe F).toStructMatrix =
    mscA12 F := rfl

/-- Every `CanonicalFormCharNe` algebra has nonzero multiplication. -/
theorem isNonZeroMul (c : CanonicalFormCharNe F) :
    NonAssocAlgebra.IsNonZeroMul c.toStructMatrix.Alg := by
  cases c <;> first
    | exact isNonZeroMul_mscA1 _ _ _ _ | exact isNonZeroMul_mscA2 _ _ _
    | exact isNonZeroMul_mscA3 _ _ | exact isNonZeroMul_mscA4 _ _
    | exact isNonZeroMul_mscA5 _ | exact isNonZeroMul_mscA6 _ _
    | exact isNonZeroMul_mscA7 _ | exact isNonZeroMul_mscA8 _
    | exact isNonZeroMul_mscA9 F | exact isNonZeroMul_mscA10 F
    | exact isNonZeroMul_mscA11 F | exact isNonZeroMul_mscA12 F
end ToStructMatrixSimp

/-- Canonical equivalence relation on `CanonicalFormCharNe F` identifying `a2 α₁ β₁ β₂` with
`a2 α₁ (-β₁) β₂` and `a6 α₁ β₁` with `a6 α₁ (-β₁)`, and equality on all other forms. -/
def SameClass {F : Type*} [CommRing F] : CanonicalFormCharNe F → CanonicalFormCharNe F → Prop
  | a2 α₁ β₁ β₂, a2 α₁' β₁' β₂' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂'
  | a6 α₁ β₁, a6 α₁' β₁' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁')
  | c₁, c₂ => c₁ = c₂

section SameClassAPI
variable {F : Type*} [CommRing F]

/-- Reflexivity of `CanonicalFormCharNe.SameClass`. -/
@[simp] theorem sameClass_refl (c : CanonicalFormCharNe F) : c.SameClass c := by
  cases c <;> simp [SameClass]
/-- Equality implies `CanonicalFormCharNe.SameClass`. -/
theorem sameClass_of_eq {c₁ c₂ : CanonicalFormCharNe F} (h : c₁ = c₂) : c₁.SameClass c₂ :=
  h ▸ sameClass_refl c₁
/-- Symmetry of `CanonicalFormCharNe.SameClass`. -/
theorem sameClass_symm {c₁ c₂ : CanonicalFormCharNe F} (h : c₁.SameClass c₂) : c₂.SameClass c₁ := by
  cases c₁ <;> cases c₂ <;> first
  | exact h.symm
  | (rcases h with ⟨rfl, hβ, rfl⟩
     exact ⟨rfl, hβ.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, neg_neg])), rfl⟩)
  | (rcases h with ⟨rfl, hβ⟩
     exact ⟨rfl, hβ.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, neg_neg]))⟩)
/-- Transitivity of `CanonicalFormCharNe.SameClass`. -/
theorem sameClass_trans {c₁ c₂ c₃ : CanonicalFormCharNe F} (h₁₂ : c₁.SameClass c₂)
    (h₂₃ : c₂.SameClass c₃) : c₁.SameClass c₃ := by
  cases c₁ <;> cases c₂ <;> first
  | exact h₁₂ ▸ h₂₃
  | (cases c₃ <;> first | (cases h₂₃; done) | (
      rcases h₁₂ with ⟨rfl, h₁, rfl⟩; rcases h₂₃ with ⟨rfl, h₂, rfl⟩
      exact ⟨rfl, by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp, rfl⟩) | (
      rcases h₁₂ with ⟨rfl, h₁⟩; rcases h₂₃ with ⟨rfl, h₂⟩
      exact ⟨rfl, by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp⟩))

@[simp, grind =] theorem sameClass_a1_iff (α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁' : F) :
    (a1 α₁ α₂ α₄ β₁).SameClass (a1 α₁' α₂' α₄' β₁') ↔
      α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a2_iff (α₁ β₁ β₂ α₁' β₁' β₂' : F) :
    (a2 α₁ β₁ β₂).SameClass (a2 α₁' β₁' β₂') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂' :=
  Iff.rfl
@[simp, grind =] theorem sameClass_a3_iff (β₁ β₂ β₁' β₂' : F) :
    (a3 β₁ β₂).SameClass (a3 β₁' β₂') ↔ β₁ = β₁' ∧ β₂ = β₂' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a4_iff (α₁ β₂ α₁' β₂' : F) :
    (a4 α₁ β₂).SameClass (a4 α₁' β₂') ↔ α₁ = α₁' ∧ β₂ = β₂' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a5_iff (α₁ α₁' : F) :
    (a5 α₁).SameClass (a5 α₁') ↔ α₁ = α₁' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a6_iff (α₁ β₁ α₁' β₁' : F) :
    (a6 α₁ β₁).SameClass (a6 α₁' β₁') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') := Iff.rfl
@[simp, grind =] theorem sameClass_a7_iff (β₁ β₁' : F) :
    (a7 β₁).SameClass (a7 β₁') ↔ β₁ = β₁' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a8_iff (α₁ α₁' : F) :
    (a8 α₁).SameClass (a8 α₁') ↔ α₁ = α₁' := by simp [SameClass]
theorem sameClass_a2_neg (α₁ β₁ β₂ : F) : (a2 α₁ β₁ β₂).SameClass (a2 α₁ (-β₁) β₂) := by simp
theorem sameClass_a6_neg (α₁ β₁ : F) : (a6 α₁ β₁).SameClass (a6 α₁ (-β₁)) := by simp
end SameClassAPI

/-- Equivalent `CanonicalFormCharNe` tags yield isomorphic algebras. -/
theorem algEquiv_of_sameClass {F : Type*} [Field F] {c₁ c₂ : CanonicalFormCharNe F}
    (h : c₁.SameClass c₂) : Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) := by
  cases c₁ <;> cases c₂ <;> first
  | exact h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩
  | (rcases h with ⟨rfl, rfl | rfl, rfl⟩
     · exact ⟨NonUnitalAlgEquiv.refl F _⟩
     · exact ⟨(mscA2NegBeta1AlgEquiv _ _ _).symm⟩)
  | (rcases h with ⟨rfl, rfl | rfl⟩
     · exact ⟨NonUnitalAlgEquiv.refl F _⟩
     · exact ⟨(mscA6NegBeta1AlgEquiv _ _).symm⟩)

/-- Positive non-vacuity witness for `CanonicalFormCharNe.SameClass` over `ℚ`. -/
theorem sameClass_a2_rat_pos : (a2 (0 : ℚ) 1 0).SameClass (a2 0 (-1) 0) := sameClass_a2_neg 0 1 0
/-- Negative non-tautology witness for `CanonicalFormCharNe.SameClass` over `ℚ`. -/
theorem not_sameClass_a2_rat_neg : ¬ (a2 (0 : ℚ) 1 0).SameClass (a2 0 2 0) := by
  simp only [sameClass_a2_iff]; rintro ⟨_, h | h, _⟩ <;> norm_num at h

end CanonicalFormCharNe

namespace CanonicalFormCharTwo

/-- Structure-constants matrix associated to a `char = 2` canonical form tag. -/
def toStructMatrix {F : Type*} [CommRing F] : CanonicalFormCharTwo F → StructMatrix F
  | a1 α₁ α₂ α₄ β₁ => mscA1 α₁ α₂ α₄ β₁ | a2 α₁ β₁ β₂ => mscA2 α₁ β₁ β₂
  | a3 α₁ β₂ => mscA3Char2 α₁ β₂ | a4 α₁ β₂ => mscA4 α₁ β₂ | a5 α₁ => mscA5Char2 α₁
  | a6 α₁ β₁ => mscA6Char2 α₁ β₁ | a7 α₁ => mscA7Char2 α₁ | a8 α₁ => mscA8Char2 α₁
  | a9 => mscA9Char2 F | a10 => mscA10Char2 F | a11 => mscA11Char2 F | a12 => mscA12 F

section ToStructMatrixSimp
variable {F : Type*} [CommRing F] {α₁ α₂ α₄ β₁ β₂ : F}
@[simp, grind =] theorem toStructMatrix_a1 : (a1 α₁ α₂ α₄ β₁).toStructMatrix =
    mscA1 α₁ α₂ α₄ β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a2 : (a2 α₁ β₁ β₂).toStructMatrix = mscA2 α₁ β₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a3 : (a3 α₁ β₂).toStructMatrix = mscA3Char2 α₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a4 : (a4 α₁ β₂).toStructMatrix = mscA4 α₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a5 : (a5 α₁).toStructMatrix = mscA5Char2 α₁ := rfl
@[simp, grind =] theorem toStructMatrix_a6 : (a6 α₁ β₁).toStructMatrix = mscA6Char2 α₁ β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a7 : (a7 α₁).toStructMatrix = mscA7Char2 α₁ := rfl
@[simp, grind =] theorem toStructMatrix_a8 : (a8 α₁).toStructMatrix = mscA8Char2 α₁ := rfl
@[simp, grind =] theorem toStructMatrix_a9 : (a9 : CanonicalFormCharTwo F).toStructMatrix =
    mscA9Char2 F := rfl
@[simp, grind =] theorem toStructMatrix_a10 : (a10 : CanonicalFormCharTwo F).toStructMatrix =
    mscA10Char2 F := rfl
@[simp, grind =] theorem toStructMatrix_a11 : (a11 : CanonicalFormCharTwo F).toStructMatrix =
    mscA11Char2 F := rfl
@[simp, grind =] theorem toStructMatrix_a12 : (a12 : CanonicalFormCharTwo F).toStructMatrix =
    mscA12 F := rfl

/-- Every `CanonicalFormCharTwo` algebra has nonzero multiplication over a nontrivial ring. -/
theorem isNonZeroMul [Nontrivial F] (c : CanonicalFormCharTwo F) :
    NonAssocAlgebra.IsNonZeroMul c.toStructMatrix.Alg := by
  cases c <;> first
    | exact isNonZeroMul_mscA1 _ _ _ _ | exact isNonZeroMul_mscA2 _ _ _
    | exact isNonZeroMul_mscA3Char2 _ _ | exact isNonZeroMul_mscA4 _ _
    | exact isNonZeroMul_mscA5Char2 _ | exact isNonZeroMul_mscA6Char2 _ _
    | exact isNonZeroMul_mscA7Char2 _ | exact isNonZeroMul_mscA8Char2 _
    | exact isNonZeroMul_mscA9Char2 F | exact isNonZeroMul_mscA10Char2 F
    | exact isNonZeroMul_mscA11Char2 F | exact isNonZeroMul_mscA12 F
end ToStructMatrixSimp

end CanonicalFormCharTwo

namespace CanonicalFormCharThree

/-- Structure-constants matrix associated to a `char = 3` canonical form tag. -/
def toStructMatrix {F : Type*} [CommRing F] : CanonicalFormCharThree F → StructMatrix F
  | a1 α₁ α₂ α₄ β₁ => mscA1 α₁ α₂ α₄ β₁ | a2 α₁ β₁ β₂ => mscA2 α₁ β₁ β₂
  | a3 β₁ β₂ => mscA3 β₁ β₂ | a4 α₁ β₂ => mscA4 α₁ β₂ | a5 α₁ => mscA5Char3 α₁
  | a6 α₁ β₁ => mscA6 α₁ β₁ | a7 β₁ => mscA7 β₁ | a8 α₁ => mscA8 α₁
  | a9 => mscA11 F | a10 => mscA10 F | a11 => mscA11Char3 F | a12 => mscA12 F

section ToStructMatrixSimp
variable {F : Type*} [CommRing F] {α₁ α₂ α₄ β₁ β₂ : F}
@[simp, grind =] theorem toStructMatrix_a1 : (a1 α₁ α₂ α₄ β₁).toStructMatrix =
    mscA1 α₁ α₂ α₄ β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a2 : (a2 α₁ β₁ β₂).toStructMatrix = mscA2 α₁ β₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a3 : (a3 β₁ β₂).toStructMatrix = mscA3 β₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a4 : (a4 α₁ β₂).toStructMatrix = mscA4 α₁ β₂ := rfl
@[simp, grind =] theorem toStructMatrix_a5 : (a5 α₁).toStructMatrix = mscA5Char3 α₁ := rfl
@[simp, grind =] theorem toStructMatrix_a6 : (a6 α₁ β₁).toStructMatrix = mscA6 α₁ β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a7 : (a7 β₁).toStructMatrix = mscA7 β₁ := rfl
@[simp, grind =] theorem toStructMatrix_a8 : (a8 α₁).toStructMatrix = mscA8 α₁ := rfl
@[simp, grind =] theorem toStructMatrix_a9 : (a9 : CanonicalFormCharThree F).toStructMatrix =
    mscA11 F := rfl
@[simp, grind =] theorem toStructMatrix_a10 : (a10 : CanonicalFormCharThree F).toStructMatrix =
    mscA10 F := rfl
@[simp, grind =] theorem toStructMatrix_a11 : (a11 : CanonicalFormCharThree F).toStructMatrix =
    mscA11Char3 F := rfl
@[simp, grind =] theorem toStructMatrix_a12 : (a12 : CanonicalFormCharThree F).toStructMatrix =
    mscA12 F := rfl

/-- Every `CanonicalFormCharThree` algebra has nonzero multiplication over a nontrivial ring. -/
theorem isNonZeroMul [Nontrivial F] (c : CanonicalFormCharThree F) :
    NonAssocAlgebra.IsNonZeroMul c.toStructMatrix.Alg := by
  cases c <;> first
    | exact isNonZeroMul_mscA1 _ _ _ _ | exact isNonZeroMul_mscA2 _ _ _
    | exact isNonZeroMul_mscA3 _ _ | exact isNonZeroMul_mscA4 _ _
    | exact isNonZeroMul_mscA5Char3 _ | exact isNonZeroMul_mscA6 _ _
    | exact isNonZeroMul_mscA7 _ | exact isNonZeroMul_mscA8 _
    | exact isNonZeroMul_mscA11 F | exact isNonZeroMul_mscA10 F
    | exact isNonZeroMul_mscA11Char3 F | exact isNonZeroMul_mscA12 F
end ToStructMatrixSimp

/-- Canonical equivalence relation on `CanonicalFormCharThree F` identifying `a2 α₁ β₁ β₂` with
`a2 α₁ (-β₁) β₂` and `a6 α₁ β₁` with `a6 α₁ (-β₁)`, and equality on all other forms. -/
def SameClass {F : Type*} [CommRing F] :
    CanonicalFormCharThree F → CanonicalFormCharThree F → Prop
  | a2 α₁ β₁ β₂, a2 α₁' β₁' β₂' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂'
  | a6 α₁ β₁, a6 α₁' β₁' => α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁')
  | c₁, c₂ => c₁ = c₂

section SameClassAPI
variable {F : Type*} [CommRing F]

/-- Reflexivity of `CanonicalFormCharThree.SameClass`. -/
@[simp] theorem sameClass_refl (c : CanonicalFormCharThree F) : c.SameClass c := by
  cases c <;> simp [SameClass]
/-- Equality implies `CanonicalFormCharThree.SameClass`. -/
theorem sameClass_of_eq {c₁ c₂ : CanonicalFormCharThree F} (h : c₁ = c₂) : c₁.SameClass c₂ :=
  h ▸ sameClass_refl c₁
/-- Symmetry of `CanonicalFormCharThree.SameClass`. -/
theorem sameClass_symm {c₁ c₂ : CanonicalFormCharThree F} (h : c₁.SameClass c₂) :
    c₂.SameClass c₁ := by
  cases c₁ <;> cases c₂ <;> first
  | exact h.symm
  | (rcases h with ⟨rfl, hβ, rfl⟩
     exact ⟨rfl, hβ.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, neg_neg])), rfl⟩)
  | (rcases h with ⟨rfl, hβ⟩
     exact ⟨rfl, hβ.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, neg_neg]))⟩)
/-- Transitivity of `CanonicalFormCharThree.SameClass`. -/
theorem sameClass_trans {c₁ c₂ c₃ : CanonicalFormCharThree F} (h₁₂ : c₁.SameClass c₂)
    (h₂₃ : c₂.SameClass c₃) : c₁.SameClass c₃ := by
  cases c₁ <;> cases c₂ <;> first
  | exact h₁₂ ▸ h₂₃
  | (cases c₃ <;> first | (cases h₂₃; done) | (
      rcases h₁₂ with ⟨rfl, h₁, rfl⟩; rcases h₂₃ with ⟨rfl, h₂, rfl⟩
      exact ⟨rfl, by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp, rfl⟩) | (
      rcases h₁₂ with ⟨rfl, h₁⟩; rcases h₂₃ with ⟨rfl, h₂⟩
      exact ⟨rfl, by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp⟩))

@[simp, grind =] theorem sameClass_a1_iff (α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁' : F) :
    (a1 α₁ α₂ α₄ β₁).SameClass (a1 α₁' α₂' α₄' β₁') ↔
      α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a2_iff (α₁ β₁ β₂ α₁' β₁' β₂' : F) :
    (a2 α₁ β₁ β₂).SameClass (a2 α₁' β₁' β₂') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') ∧ β₂ = β₂' :=
  Iff.rfl
@[simp, grind =] theorem sameClass_a3_iff (β₁ β₂ β₁' β₂' : F) :
    (a3 β₁ β₂).SameClass (a3 β₁' β₂') ↔ β₁ = β₁' ∧ β₂ = β₂' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a4_iff (α₁ β₂ α₁' β₂' : F) :
    (a4 α₁ β₂).SameClass (a4 α₁' β₂') ↔ α₁ = α₁' ∧ β₂ = β₂' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a5_iff (α₁ α₁' : F) :
    (a5 α₁).SameClass (a5 α₁') ↔ α₁ = α₁' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a6_iff (α₁ β₁ α₁' β₁' : F) :
    (a6 α₁ β₁).SameClass (a6 α₁' β₁') ↔ α₁ = α₁' ∧ (β₁ = β₁' ∨ β₁ = -β₁') := Iff.rfl
@[simp, grind =] theorem sameClass_a7_iff (β₁ β₁' : F) :
    (a7 β₁).SameClass (a7 β₁') ↔ β₁ = β₁' := by simp [SameClass]
@[simp, grind =] theorem sameClass_a8_iff (α₁ α₁' : F) :
    (a8 α₁).SameClass (a8 α₁') ↔ α₁ = α₁' := by simp [SameClass]
theorem sameClass_a2_neg (α₁ β₁ β₂ : F) : (a2 α₁ β₁ β₂).SameClass (a2 α₁ (-β₁) β₂) := by simp
theorem sameClass_a6_neg (α₁ β₁ : F) : (a6 α₁ β₁).SameClass (a6 α₁ (-β₁)) := by simp
end SameClassAPI

/-- Equivalent `CanonicalFormCharThree` tags yield isomorphic algebras. -/
theorem algEquiv_of_sameClass {F : Type*} [Field F] {c₁ c₂ : CanonicalFormCharThree F}
    (h : c₁.SameClass c₂) : Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) := by
  cases c₁ <;> cases c₂ <;> first
  | exact h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩
  | (rcases h with ⟨rfl, rfl | rfl, rfl⟩
     · exact ⟨NonUnitalAlgEquiv.refl F _⟩
     · exact ⟨(mscA2NegBeta1AlgEquiv _ _ _).symm⟩)
  | (rcases h with ⟨rfl, rfl | rfl⟩
     · exact ⟨NonUnitalAlgEquiv.refl F _⟩
     · exact ⟨(mscA6NegBeta1AlgEquiv _ _).symm⟩)

/-- Positive non-vacuity witness for `CanonicalFormCharThree.SameClass` over `ℚ`. -/
theorem sameClass_a2_rat_pos : (a2 (0 : ℚ) 1 0).SameClass (a2 0 (-1) 0) := sameClass_a2_neg 0 1 0
/-- Negative non-tautology witness for `CanonicalFormCharThree.SameClass` over `ℚ`. -/
theorem not_sameClass_a2_rat_neg : ¬ (a2 (0 : ℚ) 1 0).SameClass (a2 0 2 0) := by
  simp only [sameClass_a2_iff]; rintro ⟨_, h | h, _⟩ <;> norm_num at h

end CanonicalFormCharThree

/-! ### Pairwise non-isomorphism and uniqueness helpers -/

section UniquenessHelpers

variable {F : Type*} [Field F]

private theorem gl2_det_ne_zero (g : GL (Fin 2) F) : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero g

private theorem gl2_eq_gl2Mk (g : GL (Fin 2) F) :
    g = gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl2_det_ne_zero g) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem leftTrace_eq_zero_congr {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0) ↔ (N.leftTrace₁ = 0 ∧ N.leftTrace₂ = 0) := by
  obtain ⟨g, rfl⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  refine ⟨fun ⟨h1, h2⟩ ↦ by simp [leftTrace₁_changeBasis, leftTrace₂_changeBasis, h1, h2],
    fun ⟨h1, h2⟩ ↦ ?_⟩
  have hd := gl2_det_ne_zero g
  rw [leftTrace₁_changeBasis] at h1; rw [leftTrace₂_changeBasis] at h2
  exact ⟨mul_left_cancel₀ hd (by linear_combination g 1 1 * h1 - g 1 0 * h2),
    mul_left_cancel₀ hd (by linear_combination -g 0 1 * h1 + g 0 0 * h2)⟩

private theorem rightTrace_eq_zero_congr {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) ↔ (N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) := by
  obtain ⟨g, rfl⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  refine ⟨fun ⟨h1, h2⟩ ↦ by simp [rightTrace₁_changeBasis, rightTrace₂_changeBasis, h1, h2],
    fun ⟨h1, h2⟩ ↦ ?_⟩
  have hd := gl2_det_ne_zero g
  rw [rightTrace₁_changeBasis] at h1; rw [rightTrace₂_changeBasis] at h2
  exact ⟨mul_left_cancel₀ hd (by linear_combination g 1 1 * h1 - g 1 0 * h2),
    mul_left_cancel₀ hd (by linear_combination -g 0 1 * h1 + g 0 0 * h2)⟩

private theorem mscA1_eq_of_algEquiv {α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁' : F}
    (e : (mscA1 α₁ α₂ α₄ β₁).Alg ≃ₙₐ[F] (mscA1 α₁' α₂' α₄' β₁').Alg) :
    α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁' := by
  obtain ⟨g, hg⟩ := (nonempty_algEquiv_iff_exists_changeBasis _ _).mp ⟨e⟩
  have h1 := congrArg leftTrace₁ hg; have h2 := congrArg leftTrace₂ hg
  have h3 := congrArg rightTrace₁ hg; have h4 := congrArg rightTrace₂ hg
  simp only [leftTrace₁_changeBasis, leftTrace₂_changeBasis, rightTrace₁_changeBasis,
    rightTrace₂_changeBasis, mscA1_leftTrace₁, mscA1_leftTrace₂, mscA1_rightTrace₁,
    mscA1_rightTrace₂, mul_zero, mul_one, zero_add, add_zero] at h1 h2 h3 h4
  have hg1 : g = 1 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  rw [hg1, changeBasis_one] at hg
  exact ⟨congrArg StructMatrix.α₁ hg, congrArg StructMatrix.α₂ hg,
    congrArg StructMatrix.α₄ hg, congrArg StructMatrix.β₁ hg⟩

private def HasUnitTrace (M N : StructMatrix F) : Prop :=
  (M.rightTrace₁ = 1 ∧ M.rightTrace₂ = 0 ∧ N.rightTrace₁ = 1 ∧ N.rightTrace₂ = 0) ∨
  (M.leftTrace₁ = 1 ∧ M.leftTrace₂ = 0 ∧ N.leftTrace₁ = 1 ∧ N.leftTrace₂ = 0)

private theorem lower_of_algEquiv {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) :
    ∃ g : GL (Fin 2) F, M.changeBasis g = N ∧ g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0 := by
  obtain ⟨g, hg⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  rcases ht with ⟨hM1, hM2, hN1, hN2⟩ | ⟨hM1, hM2, hN1, hN2⟩
  · have h1 := congrArg rightTrace₁ hg; have h2 := congrArg rightTrace₂ hg
    simp only [rightTrace₁_changeBasis, rightTrace₂_changeBasis, hM1, hM2, hN1, hN2,
      mul_one, mul_zero, add_zero] at h1 h2
    have hd := gl2_det_ne_zero g; rw [h1, h2] at hd
    exact ⟨g, hg, h1, h2, by simpa using hd⟩
  · have h1 := congrArg leftTrace₁ hg; have h2 := congrArg leftTrace₂ hg
    simp only [leftTrace₁_changeBasis, leftTrace₂_changeBasis, hM1, hM2, hN1, hN2,
      mul_one, mul_zero, add_zero] at h1 h2
    have hd := gl2_det_ne_zero g; rw [h1, h2] at hd
    exact ⟨g, hg, h1, h2, by simpa using hd⟩

private theorem lower_α₄ {M : StructMatrix F} {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hd : g 1 1 ≠ 0) :
    (M.changeBasis g).α₄ = (g 1 1) ^ 2 * M.α₄ := by
  conv_lhs => rw [gl2_eq_gl2Mk g]
  rw [changeBasis_gl2Mk_α₄, ha, hb, show (1 : F) * g 1 1 - 0 * g 1 0 = g 1 1 by ring]
  apply mul_right_cancel₀ hd
  calc _ = g 1 1 * (M.α₄ * g 1 1 * g 1 1) * ((g 1 1)⁻¹ * g 1 1) := by ring
    _ = (g 1 1) ^ 2 * M.α₄ * g 1 1 := by rw [inv_mul_cancel₀ hd]; ring

private theorem lower_α₂ {M : StructMatrix F} {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hd : g 1 1 ≠ 0) :
    (M.changeBasis g).α₂ = g 1 1 * (M.α₂ + g 1 0 * M.α₄) := by
  conv_lhs => rw [gl2_eq_gl2Mk g]
  rw [changeBasis_gl2Mk_α₂, ha, hb, show (1 : F) * g 1 1 - 0 * g 1 0 = g 1 1 by ring]
  apply mul_right_cancel₀ hd
  calc _ = g 1 1 * (M.α₂ * g 1 1 + M.α₄ * g 1 0 * g 1 1) * ((g 1 1)⁻¹ * g 1 1) := by ring
    _ = g 1 1 * (M.α₂ + g 1 0 * M.α₄) * g 1 1 := by rw [inv_mul_cancel₀ hd]; ring

private theorem lower_α₁ {M : StructMatrix F} {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hd : g 1 1 ≠ 0) :
    (M.changeBasis g).α₁ = M.α₁ + g 1 0 * (M.α₂ + M.α₃) + (g 1 0) ^ 2 * M.α₄ := by
  conv_lhs => rw [gl2_eq_gl2Mk g]
  rw [changeBasis_gl2Mk_α₁, ha, hb, show (1 : F) * g 1 1 - 0 * g 1 0 = g 1 1 by ring]
  apply mul_right_cancel₀ hd
  calc _ = g 1 1 * (M.α₁ + M.α₂ * g 1 0 + M.α₃ * g 1 0 + M.α₄ * g 1 0 * g 1 0) *
        ((g 1 1)⁻¹ * g 1 1) := by ring
    _ = (M.α₁ + g 1 0 * (M.α₂ + M.α₃) + (g 1 0) ^ 2 * M.α₄) * g 1 1 := by
        rw [inv_mul_cancel₀ hd]; ring

private theorem lower_β₂ {M : StructMatrix F} {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hd : g 1 1 ≠ 0) :
    (M.changeBasis g).β₂ = -g 1 0 * (M.α₂ + g 1 0 * M.α₄) + (M.β₂ + g 1 0 * M.β₄) := by
  conv_lhs => rw [gl2_eq_gl2Mk g]
  rw [changeBasis_gl2Mk_β₂, ha, hb, show (1 : F) * g 1 1 - 0 * g 1 0 = g 1 1 by ring]
  apply mul_right_cancel₀ hd
  calc _ = (-g 1 0 * (M.α₂ * g 1 1 + M.α₄ * g 1 0 * g 1 1) +
        (M.β₂ * g 1 1 + M.β₄ * g 1 0 * g 1 1)) * ((g 1 1)⁻¹ * g 1 1) := by ring
    _ = (-g 1 0 * (M.α₂ + g 1 0 * M.α₄) + (M.β₂ + g 1 0 * M.β₄)) * g 1 1 := by
        rw [inv_mul_cancel₀ hd]; ring

private theorem lower_β₁_mul {M : StructMatrix F} {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hd : g 1 1 ≠ 0) :
    g 1 1 * (M.changeBasis g).β₁ =
      -g 1 0 * (M.α₁ + g 1 0 * (M.α₂ + M.α₃) + (g 1 0) ^ 2 * M.α₄) +
        (M.β₁ + g 1 0 * (M.β₂ + M.β₃) + (g 1 0) ^ 2 * M.β₄) := by
  conv_lhs => arg 2; rw [gl2_eq_gl2Mk g]
  rw [changeBasis_gl2Mk_β₁, ha, hb, show (1 : F) * g 1 1 - 0 * g 1 0 = g 1 1 by ring]
  calc _ = (-g 1 0 * (M.α₁ + M.α₂ * g 1 0 + M.α₃ * g 1 0 + M.α₄ * g 1 0 * g 1 0) +
        (M.β₁ + M.β₂ * g 1 0 + M.β₃ * g 1 0 + M.β₄ * g 1 0 * g 1 0)) *
        ((g 1 1)⁻¹ * g 1 1) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hd]; ring

private theorem lower_ne_α₄ {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) (hM : M.α₄ = 1) (hN : N.α₄ = 0) : False := by
  obtain ⟨g, hg, ha, hb, hd⟩ := lower_of_algEquiv e ht
  have h := congrArg StructMatrix.α₄ hg; rw [lower_α₄ ha hb hd, hM, hN, mul_one] at h
  exact hd (sq_eq_zero_iff.mp h)

private theorem lower_ne_α₂ {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) (hM4 : M.α₄ = 0) (hM2 : M.α₂ = 1) (hN2 : N.α₂ = 0) : False := by
  obtain ⟨g, hg, ha, hb, hd⟩ := lower_of_algEquiv e ht
  have h := congrArg StructMatrix.α₂ hg; rw [lower_α₂ ha hb hd, hM4, hM2, hN2] at h
  exact hd (by simpa using h)

private theorem lower_ne_diag {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) (hM2 : M.α₂ = 0) (hM3 : M.α₃ = 0) (hM4 : M.α₄ = 0) (hMb4 : M.β₄ = 0)
    (hrel : M.β₂ + M.β₃ - M.α₁ = 0) (hMb1 : M.β₁ = 1) (hNb1 : N.β₁ = 0) : False := by
  obtain ⟨g, hg, ha, hb, hd⟩ := lower_of_algEquiv e ht
  have hb1 := congrArg (fun x ↦ g 1 1 * x.β₁) hg
  rw [lower_β₁_mul ha hb hd, hM2, hM3, hM4, hMb4, hMb1, hNb1] at hb1
  exact one_ne_zero (by linear_combination hb1 - g 1 0 * hrel : (1 : F) = 0)

private theorem a5Char2_rel (h2 : (2 : F) = 0) (α₁ : F) :
    (mscA5Char2 α₁).β₂ + (mscA5Char2 α₁).β₃ - (mscA5Char2 α₁).α₁ = 0 := by
  simp only [mscA5Char2_β₂, mscA5Char2_β₃, mscA5Char2_α₁]; linear_combination (1 - α₁) * h2

private theorem a5Char3_rel (h3 : (3 : F) = 0) (α₁ : F) :
    (mscA5Char3 α₁).β₂ + (mscA5Char3 α₁).β₃ - (mscA5Char3 α₁).α₁ = 0 := by
  simp only [mscA5Char3_β₂, mscA5Char3_β₃, mscA5Char3_α₁]; linear_combination -α₁ * h3

private theorem lower_eq_a2_a6 {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) (hM4 : M.α₄ = 1) (hN4 : N.α₄ = 1) (hM2 : M.α₂ = 0) (hN2 : N.α₂ = 0) :
    M.α₁ = N.α₁ ∧ (M.β₁ = N.β₁ ∨ M.β₁ = -N.β₁) ∧ M.β₂ = N.β₂ := by
  obtain ⟨g, hg, ha, hb, hd⟩ := lower_of_algEquiv e ht
  have h4 := congrArg StructMatrix.α₄ hg; rw [lower_α₄ ha hb hd, hM4, hN4, mul_one] at h4
  have h2 := congrArg StructMatrix.α₂ hg; rw [lower_α₂ ha hb hd, hM4, hM2, hN2] at h2
  have hc : g 1 0 = 0 := (mul_eq_zero.mp (by simpa using h2)).resolve_left hd
  have h1 := congrArg StructMatrix.α₁ hg; rw [lower_α₁ ha hb hd, hc] at h1
  have hb2 := congrArg StructMatrix.β₂ hg; rw [lower_β₂ ha hb hd, hc] at hb2
  have hb1 := congrArg (fun x ↦ g 1 1 * x.β₁) hg
  rw [lower_β₁_mul ha hb hd, hc] at hb1
  simp only [zero_mul, neg_zero, zero_pow two_ne_zero, add_zero, zero_add] at h1 hb2 hb1
  have hd1 : g 1 1 = 1 ∨ g 1 1 = -1 := by
    have : (g 1 1 - 1) * (g 1 1 + 1) = 0 := by linear_combination h4
    exact (mul_eq_zero.mp this).elim (fun h ↦ Or.inl (sub_eq_zero.mp h))
      (fun h ↦ Or.inr (eq_neg_of_add_eq_zero_left h))
  refine ⟨h1, ?_, hb2⟩
  rcases hd1 with h | h <;> rw [h] at hb1
  · exact Or.inl (by linear_combination hb1)
  · exact Or.inr (by linear_combination hb1)

private theorem lower_eq_a3_a7_charNe2 (h2 : (2 : F) ≠ 0) {M N : StructMatrix F}
    (e : M.Alg ≃ₙₐ[F] N.Alg) (ht : HasUnitTrace M N) (hM4 : M.α₄ = 0) (hM2 : M.α₂ = 1)
    (hM3 : M.α₃ = 1) (hN2 : N.α₂ = 1) (hM1 : M.α₁ = 0) (hN1 : N.α₁ = 0) : M = N := by
  obtain ⟨g, hg, ha, hb, hd⟩ := lower_of_algEquiv e ht
  have hα2 := congrArg StructMatrix.α₂ hg; rw [lower_α₂ ha hb hd, hM4, hM2, hN2] at hα2
  have hd1 : g 1 1 = 1 := by simpa using hα2
  have hα1 := congrArg StructMatrix.α₁ hg; rw [lower_α₁ ha hb hd, hM1, hM2, hM3, hM4, hN1] at hα1
  have hc : g 1 0 = 0 :=
    (mul_eq_zero.mp (show 2 * g 1 0 = 0 by linear_combination hα1)).resolve_left h2
  have hg1 : g = 1 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd1]
  simpa [hg1] using hg

private theorem lower_eq_a3_a7_char2 (h2 : (2 : F) = 0) {M N : StructMatrix F}
    (e : M.Alg ≃ₙₐ[F] N.Alg) (ht : HasUnitTrace M N) (hM4 : M.α₄ = 0) (hM2 : M.α₂ = 1)
    (hM3 : M.α₃ = 1) (hMb4 : M.β₄ = 1) : M.α₁ = N.α₁ ∧ M.β₂ = N.β₂ := by
  obtain ⟨g, hg, ha, hb, hd⟩ := lower_of_algEquiv e ht
  have h1 := congrArg StructMatrix.α₁ hg; rw [lower_α₁ ha hb hd, hM2, hM3, hM4] at h1
  have hb2 := congrArg StructMatrix.β₂ hg; rw [lower_β₂ ha hb hd, hM2, hM4, hMb4] at hb2
  exact ⟨by linear_combination h1 - g 1 0 * h2, by linear_combination hb2⟩

private theorem lower_eq_diag {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) (hM2 : M.α₂ = 0) (hM3 : M.α₃ = 0) (hM4 : M.α₄ = 0)
    (hMb4 : M.β₄ = 0) : M.α₁ = N.α₁ ∧ M.β₂ = N.β₂ := by
  obtain ⟨g, hg, ha, hb, hd⟩ := lower_of_algEquiv e ht
  have h1 := congrArg StructMatrix.α₁ hg; rw [lower_α₁ ha hb hd, hM2, hM3, hM4] at h1
  have hb2 := congrArg StructMatrix.β₂ hg; rw [lower_β₂ ha hb hd, hM2, hM4, hMb4] at hb2
  exact ⟨by simpa using h1, by simpa using hb2⟩

private def IsNilpThree (A : Type*) [Mul A] [Zero A] : Prop := ∀ u v w : A, (u * v) * w = 0

private theorem isNilpThree_congr {A B : Type*} [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (e : A ≃ₙₐ[F] B) :
    IsNilpThree A ↔ IsNilpThree B :=
  ⟨fun h u v w ↦ by
      have := congrArg e (h (e.symm u) (e.symm v) (e.symm w))
      simpa [map_mul, map_zero] using this,
    fun h u v w ↦ e.injective <| by simpa [map_mul, map_zero] using h (e u) (e v) (e w)⟩

private theorem isNilpThree_mscA12 : IsNilpThree (mscA12 F).Alg := fun _ _ _ ↦ by ext <;> simp

private theorem not_isNilpThree_of_e2 {M : StructMatrix F} (hα₄ : M.α₄ = 0)
    (hβ₄ : M.β₄ * M.β₄ ≠ 0) : ¬ IsNilpThree M.Alg := fun h ↦ by
  have h0 := congrArg Alg.snd (h M.e₂ M.e₂ M.e₂)
  simp only [e₂_mul_e₂, mul_snd, mkVec_fst, mkVec_snd, e₂_fst, e₂_snd, zero_snd, hα₄, mul_zero,
    add_zero, zero_add, mul_one] at h0
  exact hβ₄ (by simpa [mul_comm] using h0)

private theorem not_isNilpThree_mscA11Char3 : ¬ IsNilpThree (mscA11Char3 F).Alg := fun h ↦ by
  have h0 := congrArg Alg.fst (h (mscA11Char3 F).e₁ (mscA11Char3 F).e₁ (mscA11Char3 F).e₁)
  simp at h0

private def HasNonzeroSqZero (A : Type*) [Mul A] [Zero A] : Prop := ∃ u : A, u ≠ 0 ∧ u * u = 0

private theorem hasNonzeroSqZero_congr {A B : Type*} [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (e : A ≃ₙₐ[F] B) :
    HasNonzeroSqZero A ↔ HasNonzeroSqZero B :=
  ⟨fun ⟨u, hu0, husq⟩ ↦ ⟨e u, fun h ↦ hu0 (e.injective (by simpa using h)),
      by rw [← map_mul, husq, map_zero]⟩,
    fun ⟨v, hv0, hvsq⟩ ↦ ⟨e.symm v, fun h ↦ hv0 (e.symm.injective (by simpa using h)),
      by rw [← map_mul, hvsq, map_zero]⟩⟩

private theorem hasNonzeroSqZero_mscA10 : HasNonzeroSqZero (mscA10 F).Alg :=
  ⟨(mscA10 F).e₁, by simp [Alg.ext_iff], by ext <;> simp⟩
private theorem hasNonzeroSqZero_mscA10Char2 : HasNonzeroSqZero (mscA10Char2 F).Alg :=
  ⟨(mscA10Char2 F).e₁, by simp [Alg.ext_iff], by ext <;> simp⟩
private theorem hasNonzeroSqZero_mscA11Char3 : HasNonzeroSqZero (mscA11Char3 F).Alg :=
  ⟨(mscA11Char3 F).e₂, by simp [Alg.ext_iff], by ext <;> simp⟩

private theorem not_hasNonzeroSqZero_mscA11 (h2 : (2 : F) ≠ 0) :
    ¬ HasNonzeroSqZero (mscA11 F).Alg := fun ⟨u, hu0, husq⟩ ↦ by
  have hf := congrArg Alg.fst husq; have hs := congrArg Alg.snd husq
  simp only [mul_fst, mul_snd, mscA11_α₁, mscA11_α₂, mscA11_α₃, mscA11_α₄, mscA11_β₁, mscA11_β₂,
    mscA11_β₃, mscA11_β₄, zero_fst, zero_snd, zero_mul, one_mul, neg_one_mul, add_zero,
    zero_add] at hf hs
  have hxy : u.fst * u.snd = 0 :=
    (mul_eq_zero.mp (show 2 * (u.fst * u.snd) = 0 by linear_combination hf)).resolve_left h2
  rcases mul_eq_zero.mp hxy with hx | hy
  · have hy2 : u.snd * u.snd = 0 := by linear_combination -hs + hx * u.fst
    exact hu0 (Alg.ext hx (mul_self_eq_zero.mp hy2))
  · have hx2 : u.fst * u.fst = 0 := by linear_combination hs + hy * u.snd
    exact hu0 (Alg.ext (mul_self_eq_zero.mp hx2) hy)

private theorem not_hasNonzeroSqZero_mscA11Char2 (h2 : (2 : F) = 0) :
    ¬ HasNonzeroSqZero (mscA11Char2 F).Alg := fun ⟨u, hu0, husq⟩ ↦ by
  have hf := congrArg Alg.fst husq; have hs := congrArg Alg.snd husq
  simp only [mul_fst, mul_snd, mscA11Char2_α₁, mscA11Char2_α₂, mscA11Char2_α₃, mscA11Char2_α₄,
    mscA11Char2_β₁, mscA11Char2_β₂, mscA11Char2_β₃, mscA11Char2_β₄, zero_fst, zero_snd, zero_mul,
    one_mul, add_zero, zero_add] at hf hs
  have hx : u.fst = 0 := mul_self_eq_zero.mp (by linear_combination hf - u.fst * u.snd * h2)
  have hy : u.snd = 0 := mul_self_eq_zero.mp (by linear_combination hs - u.fst * u.snd * h2)
  exact hu0 (by ext <;> assumption)

private theorem exists_idempotent_mscA10 :
    ∃ u : (mscA10 F).Alg, NonAssocAlgebra.IsNonzeroIdempotent u :=
  ⟨-(mscA10 F).e₂, by simp [Alg.ext_iff], by ext <;> simp⟩

private theorem not_exists_idempotent_mscA11Char3 (h3 : (3 : F) = 0) :
    ¬ ∃ u : (mscA11Char3 F).Alg, NonAssocAlgebra.IsNonzeroIdempotent u := fun ⟨u, hu0, hid⟩ ↦ by
  have hf := congrArg Alg.fst hid; have hs := congrArg Alg.snd hid
  simp only [mul_fst, mul_snd, mscA11Char3_α₁, mscA11Char3_α₂, mscA11Char3_α₃, mscA11Char3_α₄,
    mscA11Char3_β₁, mscA11Char3_β₂, mscA11Char3_β₃, mscA11Char3_β₄, zero_mul, one_mul,
    neg_one_mul, add_zero] at hf hs
  have hx : u.fst = 0 ∨ u.fst = 1 :=
    (mul_eq_zero.mp (show u.fst * (u.fst - 1) = 0 by linear_combination hf)).elim
      Or.inl (fun h ↦ Or.inr (sub_eq_zero.mp h))
  rcases hx with hx0 | hx1
  · have hy0 : u.snd = 0 := by rw [hx0] at hs; simpa using hs.symm
    exact hu0 (by ext <;> assumption)
  · rw [hx1] at hs; exact one_ne_zero (by linear_combination hs + u.snd * h3 : (1 : F) = 0)

end UniquenessHelpers

/-! ### Uniqueness theorems in `char ≠ 2, 3`, `char = 2`, and `char = 3` -/

private inductive TraceStratum | s1 | s2a | s2b | s3

namespace CanonicalFormCharNe

private def stratum {F : Type*} : CanonicalFormCharNe F → TraceStratum
  | a1 _ _ _ _ => .s1 | a2 _ _ _ | a3 _ _ | a4 _ _ | a5 _ => .s2a
  | a6 _ _ | a7 _ | a8 _ | a9 => .s2b | a10 | a11 | a12 => .s3

private theorem stratum_eq_of_algEquiv {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    {c₁ c₂ : CanonicalFormCharNe F} (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) :
    c₁.stratum = c₂.stratum := by
  have hdet := traceDet_ne_zero_congr e
  have hrt := rightTrace_eq_zero_congr e
  have hlt := leftTrace_eq_zero_congr e
  cases c₁ <;> cases c₂ <;> first | rfl | (simp [h3] at hdet hrt hlt)

/-- Pairwise uniqueness of canonical forms in characteristic `≠ 2, 3`: isomorphic canonical
algebras belong to the same canonical equivalence class. -/
theorem sameClass_of_algEquiv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {c₁ c₂ : CanonicalFormCharNe F} (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) :
    c₁.SameClass c₂ := by
  have hst := stratum_eq_of_algEquiv h3 e
  cases c₁ <;> cases c₂ <;> first
  | (cases hst; done)
  | exact sameClass_refl _
  | exact (sameClass_a1_iff ..).mpr (mscA1_eq_of_algEquiv e)
  | (rw [sameClass_a2_iff]; exact lower_eq_a2_a6 e (by simp [HasUnitTrace]) rfl rfl rfl rfl)
  | (rw [sameClass_a6_iff]
     have h := lower_eq_a2_a6 e (by simp [HasUnitTrace]) rfl rfl rfl rfl; exact ⟨h.1, h.2.1⟩)
  | (rw [sameClass_a3_iff]
     have h := lower_eq_a3_a7_charNe2 h2 e (by simp [HasUnitTrace]) rfl rfl rfl rfl rfl rfl
     exact ⟨congrArg StructMatrix.β₁ h, congrArg StructMatrix.β₂ h⟩)
  | (rw [sameClass_a7_iff]
     have h := lower_eq_a3_a7_charNe2 h2 e (by simp [HasUnitTrace]) rfl rfl rfl rfl rfl rfl
     exact congrArg StructMatrix.β₁ h)
  | (rw [sameClass_a4_iff]; exact lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl)
  | (rw [sameClass_a5_iff]; exact (lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl).1)
  | (rw [sameClass_a8_iff]; exact (lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl).1)
  | (refine (lower_ne_α₄ e ?_ rfl rfl).elim; simp [HasUnitTrace, h3])
  | (refine (lower_ne_α₄ e.symm ?_ rfl rfl).elim; simp [HasUnitTrace, h3])
  | (refine (lower_ne_α₂ e ?_ rfl rfl rfl).elim; simp [HasUnitTrace, h3]; done)
  | (refine (lower_ne_α₂ e.symm ?_ rfl rfl rfl).elim; simp [HasUnitTrace, h3]; done)
  | (refine (lower_ne_diag e ?_ rfl rfl rfl rfl ?_ rfl rfl).elim
     · simp [HasUnitTrace, h3]
     · simp; ring)
  | (refine (lower_ne_diag e.symm ?_ rfl rfl rfl rfl ?_ rfl rfl).elim
     · simp [HasUnitTrace, h3]
     · simp; ring)
  | exact (not_hasNonzeroSqZero_mscA11 h2
      ((hasNonzeroSqZero_congr e).mp hasNonzeroSqZero_mscA10)).elim
  | exact (not_hasNonzeroSqZero_mscA11 h2
      ((hasNonzeroSqZero_congr e).mpr hasNonzeroSqZero_mscA10)).elim
  | (refine (not_isNilpThree_of_e2 (M := _) rfl ?_
      ((isNilpThree_congr e).mp isNilpThree_mscA12)).elim; simp)
  | (refine (not_isNilpThree_of_e2 (M := _) rfl ?_
      ((isNilpThree_congr e).mpr isNilpThree_mscA12)).elim; simp)

/-- In characteristic `≠ 2, 3`, two canonical forms give isomorphic algebras iff they lie in the
same canonical equivalence class. -/
theorem nonempty_algEquiv_iff_sameClass {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c₁ c₂ : CanonicalFormCharNe F) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂ :=
  ⟨fun ⟨e⟩ ↦ sameClass_of_algEquiv h2 h3 e, algEquiv_of_sameClass⟩

end CanonicalFormCharNe

namespace CanonicalFormCharTwo

private def stratum {F : Type*} : CanonicalFormCharTwo F → TraceStratum
  | a1 _ _ _ _ => .s1 | a2 _ _ _ | a3 _ _ | a4 _ _ | a5 _ => .s2a
  | a6 _ _ | a7 _ | a8 _ | a9 => .s2b | a10 | a11 | a12 => .s3

private theorem stratum_eq_of_algEquiv {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {c₁ c₂ : CanonicalFormCharTwo F} (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) :
    c₁.stratum = c₂.stratum := by
  have hdet := traceDet_ne_zero_congr e
  have hrt := rightTrace_eq_zero_congr e
  have hlt := leftTrace_eq_zero_congr e
  cases c₁ <;> cases c₂ <;> first | rfl | (simp [h2] at hdet hrt hlt)

/-- Pairwise uniqueness of canonical forms in characteristic `2`: isomorphic canonical algebras
have identical canonical form tags (no sign ambiguity). -/
theorem eq_of_algEquiv {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {c₁ c₂ : CanonicalFormCharTwo F} (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) :
    c₁ = c₂ := by
  have hst := stratum_eq_of_algEquiv h2 e
  have hneg : ∀ x : F, -x = x := fun x ↦ by linear_combination -x * h2
  cases c₁ <;> cases c₂ <;> first
  | (cases hst; done)
  | rfl
  | (rw [a1.injEq]; exact mscA1_eq_of_algEquiv e)
  | (rw [a2.injEq]
     obtain ⟨h1, hb1 | hb1, hb2⟩ := lower_eq_a2_a6 e (by simp [HasUnitTrace]) rfl rfl rfl rfl
     · exact ⟨h1, hb1, hb2⟩
     · exact ⟨h1, by simpa [hneg] using hb1, hb2⟩)
  | (rw [a6.injEq]
     obtain ⟨h1, hb1 | hb1, _⟩ := lower_eq_a2_a6 e (by simp [HasUnitTrace]) rfl rfl rfl rfl
     · exact ⟨h1, hb1⟩
     · exact ⟨h1, by simpa [hneg] using hb1⟩)
  | (rw [a3.injEq]
     exact lower_eq_a3_a7_char2 h2 e (by simp [HasUnitTrace, h2]) rfl rfl rfl rfl)
  | (rw [a7.injEq]
     exact (lower_eq_a3_a7_char2 h2 e (by simp [HasUnitTrace, h2]) rfl rfl rfl rfl).1)
  | (rw [a4.injEq]; exact lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl)
  | (rw [a5.injEq]; exact (lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl).1)
  | (rw [a8.injEq]; exact (lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl).1)
  | (refine (lower_ne_α₄ e ?_ rfl rfl).elim; simp [HasUnitTrace, h2])
  | (refine (lower_ne_α₄ e.symm ?_ rfl rfl).elim; simp [HasUnitTrace, h2])
  | (refine (lower_ne_α₂ e ?_ rfl rfl rfl).elim; simp [HasUnitTrace, h2]; done)
  | (refine (lower_ne_α₂ e.symm ?_ rfl rfl rfl).elim; simp [HasUnitTrace, h2]; done)
  | (refine (lower_ne_diag e ?_ rfl rfl rfl rfl (a5Char2_rel h2 _) rfl rfl).elim
     simp [HasUnitTrace])
  | (refine (lower_ne_diag e.symm ?_ rfl rfl rfl rfl (a5Char2_rel h2 _) rfl rfl).elim
     simp [HasUnitTrace])
  | (refine (lower_ne_diag e ?_ rfl rfl rfl rfl (by simp) rfl rfl).elim
     simp [HasUnitTrace]; done)
  | (refine (lower_ne_diag e.symm ?_ rfl rfl rfl rfl (by simp) rfl rfl).elim
     simp [HasUnitTrace]; done)
  | exact (not_hasNonzeroSqZero_mscA11Char2 h2
      ((hasNonzeroSqZero_congr e).mp hasNonzeroSqZero_mscA10Char2)).elim
  | exact (not_hasNonzeroSqZero_mscA11Char2 h2
      ((hasNonzeroSqZero_congr e).mpr hasNonzeroSqZero_mscA10Char2)).elim
  | (refine (not_isNilpThree_of_e2 (M := _) rfl ?_
      ((isNilpThree_congr e).mp isNilpThree_mscA12)).elim; simp)
  | (refine (not_isNilpThree_of_e2 (M := _) rfl ?_
      ((isNilpThree_congr e).mpr isNilpThree_mscA12)).elim; simp)

/-- In characteristic `2`, two canonical forms give isomorphic algebras iff they are equal. -/
theorem nonempty_algEquiv_iff_eq {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (c₁ c₂ : CanonicalFormCharTwo F) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁ = c₂ :=
  ⟨fun ⟨e⟩ ↦ eq_of_algEquiv h2 e, fun h ↦ h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩⟩

end CanonicalFormCharTwo

namespace CanonicalFormCharThree

private def stratum {F : Type*} : CanonicalFormCharThree F → TraceStratum
  | a1 _ _ _ _ => .s1 | a2 _ _ _ | a3 _ _ | a4 _ _ | a5 _ => .s2a
  | a6 _ _ | a7 _ | a8 _ => .s2b | a9 | a10 | a11 | a12 => .s3

private theorem stratum_eq_of_algEquiv {F : Type*} [Field F]
    {c₁ c₂ : CanonicalFormCharThree F} (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) :
    c₁.stratum = c₂.stratum := by
  have hdet := traceDet_ne_zero_congr e
  have hrt := rightTrace_eq_zero_congr e
  have hlt := leftTrace_eq_zero_congr e
  cases c₁ <;> cases c₂ <;> first | rfl | (simp at hdet hrt hlt)

/-- Pairwise uniqueness of canonical forms in characteristic `3`: isomorphic canonical algebras
belong to the same canonical equivalence class. -/
theorem sameClass_of_algEquiv {F : Type*} [Field F] (h3 : (3 : F) = 0)
    {c₁ c₂ : CanonicalFormCharThree F} (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) :
    c₁.SameClass c₂ := by
  have h2 : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)
  have hst := stratum_eq_of_algEquiv e
  cases c₁ <;> cases c₂ <;> first
  | (cases hst; done)
  | exact sameClass_refl _
  | exact (sameClass_a1_iff ..).mpr (mscA1_eq_of_algEquiv e)
  | (rw [sameClass_a2_iff]; exact lower_eq_a2_a6 e (by simp [HasUnitTrace]) rfl rfl rfl rfl)
  | (rw [sameClass_a6_iff]
     have h := lower_eq_a2_a6 e (by simp [HasUnitTrace]) rfl rfl rfl rfl; exact ⟨h.1, h.2.1⟩)
  | (rw [sameClass_a3_iff]
     have h := lower_eq_a3_a7_charNe2 h2 e (by simp [HasUnitTrace]) rfl rfl rfl rfl rfl rfl
     exact ⟨congrArg StructMatrix.β₁ h, congrArg StructMatrix.β₂ h⟩)
  | (rw [sameClass_a7_iff]
     have h := lower_eq_a3_a7_charNe2 h2 e (by simp [HasUnitTrace]) rfl rfl rfl rfl rfl rfl
     exact congrArg StructMatrix.β₁ h)
  | (rw [sameClass_a4_iff]; exact lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl)
  | (rw [sameClass_a5_iff]; exact (lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl).1)
  | (rw [sameClass_a8_iff]; exact (lower_eq_diag e (by simp [HasUnitTrace]) rfl rfl rfl rfl).1)
  | (refine (lower_ne_α₄ e ?_ rfl rfl).elim; simp [HasUnitTrace])
  | (refine (lower_ne_α₄ e.symm ?_ rfl rfl).elim; simp [HasUnitTrace])
  | (refine (lower_ne_α₂ e ?_ rfl rfl rfl).elim; simp [HasUnitTrace]; done)
  | (refine (lower_ne_α₂ e.symm ?_ rfl rfl rfl).elim; simp [HasUnitTrace]; done)
  | (refine (lower_ne_diag e ?_ rfl rfl rfl rfl (a5Char3_rel h3 _) rfl rfl).elim
     simp [HasUnitTrace])
  | (refine (lower_ne_diag e.symm ?_ rfl rfl rfl rfl (a5Char3_rel h3 _) rfl rfl).elim
     simp [HasUnitTrace])
  | exact (not_hasNonzeroSqZero_mscA11 h2
      ((hasNonzeroSqZero_congr e).mp hasNonzeroSqZero_mscA10)).elim
  | exact (not_hasNonzeroSqZero_mscA11 h2
      ((hasNonzeroSqZero_congr e).mpr hasNonzeroSqZero_mscA10)).elim
  | exact (not_hasNonzeroSqZero_mscA11 h2
      ((hasNonzeroSqZero_congr e).mp hasNonzeroSqZero_mscA11Char3)).elim
  | exact (not_hasNonzeroSqZero_mscA11 h2
      ((hasNonzeroSqZero_congr e).mpr hasNonzeroSqZero_mscA11Char3)).elim
  | (obtain ⟨u, hu⟩ := exists_idempotent_mscA10 (F := F)
     exact (not_exists_idempotent_mscA11Char3 h3
       ⟨e u, (NonAssocAlgebra.isNonzeroIdempotent_map_iff e u).mpr hu⟩).elim)
  | (obtain ⟨u, hu⟩ := exists_idempotent_mscA10 (F := F)
     exact (not_exists_idempotent_mscA11Char3 h3
       ⟨e.symm u, (NonAssocAlgebra.isNonzeroIdempotent_map_iff e.symm u).mpr hu⟩).elim)
  | (refine (not_isNilpThree_of_e2 (M := _) rfl ?_
      ((isNilpThree_congr e).mp isNilpThree_mscA12)).elim; simp; done)
  | (refine (not_isNilpThree_of_e2 (M := _) rfl ?_
      ((isNilpThree_congr e).mpr isNilpThree_mscA12)).elim; simp; done)
  | exact (not_isNilpThree_mscA11Char3 ((isNilpThree_congr e).mp isNilpThree_mscA12)).elim
  | exact (not_isNilpThree_mscA11Char3 ((isNilpThree_congr e).mpr isNilpThree_mscA12)).elim

/-- In characteristic `3`, two canonical forms give isomorphic algebras iff they lie in the same
canonical equivalence class. -/
theorem nonempty_algEquiv_iff_sameClass {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (c₁ c₂ : CanonicalFormCharThree F) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂ :=
  ⟨fun ⟨e⟩ ↦ sameClass_of_algEquiv h3 e, algEquiv_of_sameClass⟩

end CanonicalFormCharThree

end TwoDimAlgebra.StructMatrix
