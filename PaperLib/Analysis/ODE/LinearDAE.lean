/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.GeneralizedInverse.PolynomialIndex
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Linear Time-Invariant Differential-Algebraic Equations and the Campbell–Meyer–Rose Exponential

This module develops the closed-form solution theory for finite-dimensional linear time-invariant
differential-algebraic equations (LTI DAEs) `A *ᵥ deriv z t = H *ᵥ z t` over `RCLike` scalar
fields `𝕜` (`ℝ` or `ℂ`):

1. **Campbell–Meyer–Rose generalized matrix exponential (`Matrix.campbellExp`)**:
   `campbellExp A H t = NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) * (drazinInverse A * A)`,
   with basic specializations (`campbellExp_zero`, `campbellExp_one_left`, `campbellExp_zero_left`,
   `campbellExp_zero_right`, `campbellExp_coe_unit`, `campbellExp_of_isNilpotent`), reindexing and
   block-diagonal equivariance (`campbellExp_reindex`, `campbellExp_fromBlocks_zero`), semigroup and
   commutation laws under `Commute A H` (`campbellExp_add`, `commute_campbellExp`,
   `commute_campbellExp_right`, `commute_drazinInverse_campbellExp`,
   `commute_campbellExp_self`), and differentiation (`hasDerivAt_campbellExp`,
   `hasDerivAt_campbellExp_mulVec`).
2. **Global solution existence for commuting LTI DAEs**:
   `hasDerivAt_campbellExp_mulVec_dae`, showing without any pencil-regularity hypothesis that
   `t ↦ campbellExp A H t *ᵥ z₀` is differentiable, solves `A *ᵥ deriv z t = H *ᵥ z t`, and
   satisfies `z 0 = (drazinInverse A * A) *ᵥ z₀` whenever `Commute A H`.
3. **Nilpotent defect annihilation and Campbell–Meyer–Rose classification**:
   `eq_zero_of_isNilpotent_mulVec_deriv` (annihilation of differentiable solutions of regular
   commuting nilpotent DAEs by downward induction on the nilpotency index),
   `eq_campbellExp_mulVec_of_isUnit_sub` and `exists_ltiDAESol_iff` (uniqueness and exact
   consistent initial-state characterization `(drazinInverse A * A) *ᵥ z₀ = z₀`), and
   `eq_campbellExp_mulVec_of_pencil` / `exists_ltiDAESol_iff_of_pencil` (reduction of arbitrary
   non-commuting regular matrix pencils `a • A₀ - H₀ ∈ GL_n(𝕜)` to commuting normal form).
4. **Concrete index-2, mixed ODE–DAE, and singular-pencil sharpness witnesses**:
   `Matrix.jordanTwo` (index-2 nilpotent DAE on `Fin 2` with unique solution `0`),
   `Matrix.mixedDAEA` / `Matrix.mixedDAEH` (mixed ODE + index-2 DAE on `Fin 3` with explicit
   nonzero exponential trajectory matching `campbellExp`), and
   `Matrix.finOne_singularPencil_sharpness` (failure of uniqueness on `Fin 1` over `ℂ` when
   `IsUnit (c • A - H)` fails).

## Main declarations

* `Matrix.campbellExp`, `Matrix.campbellExp_def`, `Matrix.campbellExp_zero`,
  `Matrix.campbellExp_one_left`, `Matrix.campbellExp_zero_left`, `Matrix.campbellExp_zero_right`,
  `Matrix.campbellExp_coe_unit`, `Matrix.campbellExp_of_isNilpotent`,
  `Matrix.campbellExp_reindex`, `Matrix.drazinInverse_fromBlocks_rclike`,
  `Matrix.campbellExp_fromBlocks_zero`,
  `Matrix.campbellExp_add`, `Matrix.commute_campbellExp`, `Matrix.commute_campbellExp_right`,
  `Matrix.commute_drazinInverse_campbellExp`, `Matrix.commute_campbellExp_self`,
  `Matrix.hasDerivAt_campbellExp`, `Matrix.hasDerivAt_campbellExp_mulVec`.
* `Matrix.differentiable_campbellExp_mulVec`, `Matrix.hasDerivAt_campbellExp_mulVec_dae`.
* `Matrix.eq_zero_of_isNilpotent_mulVec_deriv`, `Matrix.eq_campbellExp_mulVec_of_isUnit_sub`,
  `Matrix.exists_ltiDAESol_iff`, `Matrix.pencil_mulVec_iff`, `Matrix.pencil_sub_eq_one`,
  `Matrix.commute_pencil`, `Matrix.eq_campbellExp_mulVec_of_pencil`,
  `Matrix.exists_ltiDAESol_iff_of_pencil`.
* `Matrix.jordanTwo`, `Matrix.drazinIndex_jordanTwo`,
  `Matrix.eq_zero_of_jordanTwo_mulVec_deriv`, `Matrix.mixedDAEA`, `Matrix.mixedDAEH`,
  `Matrix.mixedDAESol`, `Matrix.campbellExp_mixedDAE`, `Matrix.mixedDAESol_properties`,
  `Matrix.eq_mixedDAESol_of_mulVec_deriv`, `Matrix.finOne_singularPencil_sharpness`.

## References

* Alexander Schütz, Fabia Bayer, Remco I. Leine, *Koopman-based stability analysis of
  differential-algebraic equations with applications to frictional multibody systems*,
  arXiv:2607.17339 (2026) (source licensed under CC BY 4.0).
-/

public section

open NormedSpace

namespace Matrix

/-! ### 1. Campbell–Meyer–Rose Generalized Matrix Exponential -/

section CampbellExp

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- The **Campbell–Meyer–Rose generalized matrix exponential** of a pair `(A, H)` at time `t`,
defined as `NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) * (drazinInverse A * A)`. -/
noncomputable def campbellExp (A H : Matrix n n 𝕜) (t : ℝ) : Matrix n n 𝕜 :=
  NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) * (drazinInverse A * A)

/-- Definitional unfolding of `Matrix.campbellExp`. -/
theorem campbellExp_def (A H : Matrix n n 𝕜) (t : ℝ) :
    campbellExp A H t =
      NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) * (drazinInverse A * A) := by rfl

/-- At `t = 0`, `campbellExp A H 0` reduces to the core spectral projector `drazinInverse A * A`. -/
@[simp, grind =]
theorem campbellExp_zero (A H : Matrix n n 𝕜) :
    campbellExp A H 0 = drazinInverse A * A := by
  rw [campbellExp_def, RCLike.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul]

/-- When `A = 1`, `campbellExp 1 H t` reduces to the standard matrix exponential
`NormedSpace.exp ((t : 𝕜) • H)`. -/
@[simp]
theorem campbellExp_one_left (H : Matrix n n 𝕜) (t : ℝ) :
    campbellExp (1 : Matrix n n 𝕜) H t = NormedSpace.exp ((t : 𝕜) • H) := by
  rw [campbellExp_def, drazinInverse_one, one_mul, mul_one, mul_one]

/-- When `A = 0`, `campbellExp 0 H t` vanishes identically. -/
@[simp]
theorem campbellExp_zero_left (H : Matrix n n 𝕜) (t : ℝ) :
    campbellExp (0 : Matrix n n 𝕜) H t = 0 := by
  rw [campbellExp_def, drazinInverse_zero, zero_mul, zero_mul, mul_zero]

/-- When `H = 0`, `campbellExp A 0 t` reduces to the core projector `drazinInverse A * A`. -/
@[simp]
theorem campbellExp_zero_right (A : Matrix n n 𝕜) (t : ℝ) :
    campbellExp A 0 t = drazinInverse A * A := by
  rw [campbellExp_def, mul_zero, smul_zero, NormedSpace.exp_zero, one_mul]

/-- For an invertible matrix `u : (Matrix n n 𝕜)ˣ`, `campbellExp (u : _) H t` equals
`NormedSpace.exp ((t : 𝕜) • ((↑u⁻¹ : _) * H))`. -/
theorem campbellExp_coe_unit (u : (Matrix n n 𝕜)ˣ) (H : Matrix n n 𝕜) (t : ℝ) :
    campbellExp (u : Matrix n n 𝕜) H t =
      NormedSpace.exp ((t : 𝕜) • ((↑u⁻¹ : Matrix n n 𝕜) * H)) := by
  rw [campbellExp_def, drazinInverse_coe_unit, Units.inv_mul, mul_one]

/-- For a nilpotent matrix `A`, `campbellExp A H t = 0` for all `H` and `t`. -/
theorem campbellExp_of_isNilpotent {A : Matrix n n 𝕜} (hA : IsNilpotent A) (H : Matrix n n 𝕜)
    (t : ℝ) : campbellExp A H t = 0 := by
  rw [campbellExp_def, drazinInverse_of_isNilpotent hA, zero_mul, zero_mul, mul_zero]

/-- Unconditional idempotence of `(drazinInverse A * A)`. -/
theorem isIdempotentElem_drazinInverse_mul_self (A : Matrix n n 𝕜) :
    IsIdempotentElem (drazinInverse A * A) := by
  rw [IsIdempotentElem, ← mul_assoc, drazinInverse_mul_self]

/-- Unconditional absorption `(drazinInverse A * A) * (drazinInverse A * H) =
drazinInverse A * H`. -/
theorem drazinInverse_mul_self_mul_drazinInverse_mul (A H : Matrix n n 𝕜) :
    (drazinInverse A * A) * (drazinInverse A * H) = drazinInverse A * H := by
  rw [← mul_assoc, drazinInverse_mul_self]

/-- Unconditional right absorption
`campbellExp A H t * (drazinInverse A * A) = campbellExp A H t`. -/
theorem campbellExp_mul_drazinInverse_mul_self (A H : Matrix n n 𝕜) (t : ℝ) :
    campbellExp A H t * (drazinInverse A * A) = campbellExp A H t := by
  rw [campbellExp_def, mul_assoc, (isIdempotentElem_drazinInverse_mul_self A).eq]

private lemma commute_drazinInverse_mul_self_of_commute {A H : Matrix n n 𝕜} (hAH : Commute A H) :
    Commute (drazinInverse A * A) H :=
  ((Matrix.isDrazinInvertible A).commute_drazinInverse_of_commute hAH).mul_left hAH

private lemma drazinInverse_mul_self_mul_drazinInverse_mul_right {A H : Matrix n n 𝕜}
    (hAH : Commute A H) :
    (drazinInverse A * H) * (drazinInverse A * A) = drazinInverse A * H := by
  rw [mul_assoc, ← (commute_drazinInverse_mul_self_of_commute hAH).eq, ← mul_assoc,
    ← (commute_drazinInverse A).eq, ← mul_assoc, drazinInverse_mul_self]

private lemma commute_drazinInverse_mul_self_drazinInverse_mul {A H : Matrix n n 𝕜}
    (hAH : Commute A H) :
    Commute (drazinInverse A * A) (drazinInverse A * H) := by
  rw [Commute, SemiconjBy, drazinInverse_mul_self_mul_drazinInverse_mul,
    drazinInverse_mul_self_mul_drazinInverse_mul_right hAH]

/-- Left projector absorption `(drazinInverse A * A) * campbellExp A H t = campbellExp A H t`
when `Commute A H`. -/
theorem drazinInverse_mul_self_mul_campbellExp {A H : Matrix n n 𝕜} (hAH : Commute A H) (t : ℝ) :
    (drazinInverse A * A) * campbellExp A H t = campbellExp A H t := by
  have hexp : Commute (drazinInverse A * A)
      (NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H))) :=
    ((commute_drazinInverse_mul_self_drazinInverse_mul hAH).smul_right (t : 𝕜)).exp_right
  rw [campbellExp_def, ← mul_assoc, hexp.eq, mul_assoc,
    (isIdempotentElem_drazinInverse_mul_self A).eq]

/-- Semigroup composition law `campbellExp A H (s + t) = campbellExp A H s * campbellExp A H t`
when `A` and `H` commute. -/
theorem campbellExp_add {A H : Matrix n n 𝕜} (hAH : Commute A H) (s t : ℝ) :
    campbellExp A H (s + t) = campbellExp A H s * campbellExp A H t := by
  have hcomm : Commute (drazinInverse A * A)
      (NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H))) :=
    ((commute_drazinInverse_mul_self_drazinInverse_mul hAH).smul_right (t : 𝕜)).exp_right
  have hexp : NormedSpace.exp (((s + t : ℝ) : 𝕜) • (drazinInverse A * H)) =
      NormedSpace.exp ((s : 𝕜) • (drazinInverse A * H)) *
        NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) := by
    rw [RCLike.ofReal_add, add_smul]
    exact Matrix.exp_add_of_commute _ _
      (((Commute.refl _).smul_left (s : 𝕜)).smul_right (t : 𝕜))
  calc campbellExp A H (s + t)
      = NormedSpace.exp (((s + t : ℝ) : 𝕜) • (drazinInverse A * H)) *
          (drazinInverse A * A) := rfl
    _ = NormedSpace.exp ((s : 𝕜) • (drazinInverse A * H)) *
          NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) *
          (drazinInverse A * A) := by rw [hexp]
    _ = campbellExp A H s * campbellExp A H t := by
        calc NormedSpace.exp ((s : 𝕜) • (drazinInverse A * H)) *
              NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) * (drazinInverse A * A)
            = NormedSpace.exp ((s : 𝕜) • (drazinInverse A * H)) *
                NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) *
                ((drazinInverse A * A) * (drazinInverse A * A)) := by
              conv_lhs => rw [← (isIdempotentElem_drazinInverse_mul_self A).eq]
          _ = NormedSpace.exp ((s : 𝕜) • (drazinInverse A * H)) *
                ((NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H)) * (drazinInverse A * A)) *
                (drazinInverse A * A)) := by simp only [mul_assoc]
          _ = NormedSpace.exp ((s : 𝕜) • (drazinInverse A * H)) *
                (((drazinInverse A * A) * NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H))) *
                (drazinInverse A * A)) := by rw [hcomm.eq]
          _ = campbellExp A H s * campbellExp A H t := by
              simp only [campbellExp_def, mul_assoc]

/-- When `Commute A H`, `A` commutes with `campbellExp A H t`. -/
theorem commute_campbellExp {A H : Matrix n n 𝕜} (hAH : Commute A H) (t : ℝ) :
    Commute A (campbellExp A H t) := by
  have h1 : Commute A (drazinInverse A * H) := (commute_drazinInverse A).mul_right hAH
  have h2 : Commute A (NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H))) :=
    (h1.smul_right (t : 𝕜)).exp_right
  have h3 : Commute A (drazinInverse A * A) :=
    (commute_drazinInverse A).mul_right (Commute.refl A)
  exact h2.mul_right h3

/-- When `Commute A H`, `H` commutes with `campbellExp A H t`. -/
theorem commute_campbellExp_right {A H : Matrix n n 𝕜} (hAH : Commute A H) (t : ℝ) :
    Commute H (campbellExp A H t) := by
  have hdH : Commute (drazinInverse A) H :=
    (Matrix.isDrazinInvertible A).commute_drazinInverse_of_commute hAH
  have h1 : Commute H (drazinInverse A * H) := hdH.symm.mul_right (Commute.refl H)
  have h2 : Commute H (NormedSpace.exp ((t : 𝕜) • (drazinInverse A * H))) :=
    (h1.smul_right (t : 𝕜)).exp_right
  have h3 : Commute H (drazinInverse A * A) := hdH.symm.mul_right hAH.symm
  exact h2.mul_right h3

/-- When `Commute A H`, `campbellExp A H s` and `campbellExp A H t` commute for all `s, t : ℝ`. -/
theorem commute_campbellExp_self {A H : Matrix n n 𝕜} (hAH : Commute A H) (s t : ℝ) :
    Commute (campbellExp A H s) (campbellExp A H t) := by
  rw [Commute, SemiconjBy, ← campbellExp_add hAH s t, add_comm, campbellExp_add hAH t s]

/-- Permutation reindexing commutes with `Matrix.campbellExp`. -/
theorem campbellExp_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n)
    (A H : Matrix m m 𝕜) (t : ℝ) :
    campbellExp (A.reindex e e) (H.reindex e e) t = (campbellExp A H t).reindex e e := by
  let eAlg : Matrix m m 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜 := Matrix.reindexAlgEquiv 𝕜 𝕜 e
  have he : (reindex e e : Matrix m m 𝕜 → Matrix n n 𝕜) = eAlg := rfl
  rw [campbellExp_def, campbellExp_def, he, ← eAlg.map_drazinInverse, ← map_mul, ← map_smul,
    ← he, Matrix.exp_reindex, he, ← map_mul, ← map_mul]

/-- Drazin inverse distributes across block-diagonal matrices `fromBlocks A₁ 0 0 A₂`. -/
theorem drazinInverse_fromBlocks_rclike {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A₁ : Matrix m m 𝕜) (A₂ : Matrix p p 𝕜) :
    drazinInverse (fromBlocks A₁ 0 0 A₂) =
      fromBlocks (drazinInverse A₁) 0 0 (drazinInverse A₂) := by
  set k := max (drazinIndex A₁) (drazinIndex A₂)
  have h₁ : IsDrazinInverseOf A₁ (drazinInverse A₁) k :=
    (Matrix.isDrazinInvertible A₁).isDrazinInverseOf_drazinInverse.mono (le_max_left _ _)
  have h₂ : IsDrazinInverseOf A₂ (drazinInverse A₂) k :=
    (Matrix.isDrazinInvertible A₂).isDrazinInverseOf_drazinInverse.mono (le_max_right _ _)
  refine (isDrazinInverseOf_iff (k := k).mpr ⟨?_, ?_, ?_⟩).eq_drazinInverse.symm
  · rw [Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]
    simp [h₁.commute.eq, h₂.commute.eq]
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [h₁.mul_self, h₂.mul_self]
  · rw [fromBlocks_diagonal_pow, fromBlocks_multiply, fromBlocks_multiply]
    simp [h₁.pow_mul_self, h₂.pow_mul_self]

/-- `Matrix.campbellExp` distributes across block-diagonal matrices `fromBlocks A₁ 0 0 A₂` and
`fromBlocks H₁ 0 0 H₂`. -/
theorem campbellExp_fromBlocks_zero {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A₁ H₁ : Matrix m m 𝕜) (A₂ H₂ : Matrix p p 𝕜) (t : ℝ) :
    campbellExp (fromBlocks A₁ 0 0 A₂) (fromBlocks H₁ 0 0 H₂) t =
      fromBlocks (campbellExp A₁ H₁ t) 0 0 (campbellExp A₂ H₂ t) := by
  rw [campbellExp_def, campbellExp_def, campbellExp_def, drazinInverse_fromBlocks_rclike,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_smul, smul_zero]
  rw [Matrix.exp_fromBlocks_diagonal, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

end CampbellExp

/-! ### 2. Derivatives of `Matrix.campbellExp` and Commuting DAE Existence -/

section DerivativeAndExistence

section MulVecHelpers

variable {n : Type*} [Fintype n] {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def mulVecRealCLM (B : Matrix n n 𝕜) : (n → 𝕜) →L[ℝ] (n → 𝕜) where
  toLinearMap := B.mulVecLin.restrictScalars ℝ
  cont := by
    rw [continuous_pi_iff]
    intro i
    change Continuous fun v : n → 𝕜 ↦ ∑ j : n, B i j * v j
    fun_prop

private lemma hasDerivAt_mulVec_const {B : Matrix n n 𝕜} {f : ℝ → n → 𝕜} {f' : n → 𝕜} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ B *ᵥ f s) (B *ᵥ f') t :=
  (mulVecRealCLM B).hasFDerivAt.comp_hasDerivAt t hf

private lemma deriv_mulVec_const (B : Matrix n n 𝕜) {f : ℝ → n → 𝕜} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deriv (fun s : ℝ ↦ B *ᵥ f s) t = B *ᵥ deriv f t :=
  (hasDerivAt_mulVec_const hf.hasDerivAt).deriv

end MulVecHelpers

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- `campbellExp A H` is everywhere differentiable on `ℝ` with derivative
`(drazinInverse A * H) * campbellExp A H t`. -/
theorem hasDerivAt_campbellExp (A H : Matrix n n 𝕜) (t : ℝ) :
    HasDerivAt (campbellExp A H) ((drazinInverse A * H) * campbellExp A H t) t := by
  let B : Matrix n n 𝕜 := drazinInverse A * H
  let P : Matrix n n 𝕜 := drazinInverse A * A
  change HasDerivAt (fun (s : ℝ) (i j : n) ↦ campbellExp A H s i j)
    (fun i j ↦ (B * (NormedSpace.exp ((t : 𝕜) • B) * P)) i j) t
  have hcast : ∀ s : ℝ, ((s : 𝕜) • B) = s • B := fun s ↦ by
    rw [← algebraMap_smul 𝕜 s B, RCLike.algebraMap_eq_ofReal]
  have hcomm : NormedSpace.exp (t • B) * B = B * NormedSpace.exp (t • B) :=
    (((Commute.refl B).smul_right t).exp_right).symm.eq
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ k : n, NormedSpace.exp ((s : 𝕜) • B) i k * P k j)
      (∑ k : n, (B * NormedSpace.exp ((t : 𝕜) • B)) i k * P k j) t := by
    simp_rw [hcast]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ by
      rw [← hcomm]
      exact (Matrix.hasDerivAt_exp_smul_apply B i k t).mul_const (P k j)
  refine hsum.congr_deriv ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Differentiating `t ↦ campbellExp A H t *ᵥ z₀` in `n → 𝕜` yields
`(drazinInverse A * H) *ᵥ (campbellExp A H t *ᵥ z₀)`. -/
theorem hasDerivAt_campbellExp_mulVec (A H : Matrix n n 𝕜) (z₀ : n → 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ campbellExp A H s *ᵥ z₀)
      ((drazinInverse A * H) *ᵥ (campbellExp A H t *ᵥ z₀)) t := by
  have hentry := hasDerivAt_campbellExp A H t
  change HasDerivAt (fun (s : ℝ) (i j : n) ↦ campbellExp A H s i j)
    (fun i j ↦ ((drazinInverse A * H) * campbellExp A H t) i j) t at hentry
  rw [hasDerivAt_pi] at hentry
  rw [Matrix.mulVec_mulVec, hasDerivAt_pi]
  intro i
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : n, campbellExp A H s i j * z₀ j)
      (∑ j : n, ((drazinInverse A * H) * campbellExp A H t) i j * z₀ j) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hasDerivAt_pi.mp (hentry i)) j).mul_const (z₀ j)
  exact hsum

/-- For all `A, H` and `z₀`, `t ↦ campbellExp A H t *ᵥ z₀` is differentiable on `ℝ`. -/
theorem differentiable_campbellExp_mulVec (A H : Matrix n n 𝕜) (z₀ : n → 𝕜) :
    Differentiable ℝ (fun s : ℝ ↦ campbellExp A H s *ᵥ z₀) :=
  fun t ↦ (hasDerivAt_campbellExp_mulVec A H z₀ t).differentiableAt

/-- **Global solution existence for commuting LTI DAEs** (no pencil-regularity needed):
whenever `Commute A H`, the curve `z s := campbellExp A H s *ᵥ z₀` satisfies
`HasDerivAt z ((drazinInverse A * H) *ᵥ z t) t`, `A *ᵥ deriv z t = H *ᵥ z t`, and
`z 0 = (drazinInverse A * A) *ᵥ z₀`. -/
theorem hasDerivAt_campbellExp_mulVec_dae {A H : Matrix n n 𝕜} (hAH : Commute A H)
    (z₀ : n → 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ campbellExp A H s *ᵥ z₀)
        ((drazinInverse A * H) *ᵥ (campbellExp A H t *ᵥ z₀)) t ∧
      A *ᵥ deriv (fun s : ℝ ↦ campbellExp A H s *ᵥ z₀) t = H *ᵥ (campbellExp A H t *ᵥ z₀) ∧
      campbellExp A H 0 *ᵥ z₀ = (drazinInverse A * A) *ᵥ z₀ := by
  have hderiv := hasDerivAt_campbellExp_mulVec A H z₀ t
  refine ⟨hderiv, ?_, ?_⟩
  · rw [hderiv.deriv]
    calc A *ᵥ ((drazinInverse A * H) *ᵥ (campbellExp A H t *ᵥ z₀))
        = (A * (drazinInverse A * H)) *ᵥ (campbellExp A H t *ᵥ z₀) :=
            Matrix.mulVec_mulVec _ _ _
      _ = ((drazinInverse A * A) * H) *ᵥ (campbellExp A H t *ᵥ z₀) := by
            rw [← mul_assoc, (commute_drazinInverse A).eq]
      _ = (H * (drazinInverse A * A)) *ᵥ (campbellExp A H t *ᵥ z₀) := by
            rw [(commute_drazinInverse_mul_self_of_commute hAH).eq]
      _ = H *ᵥ ((drazinInverse A * A) *ᵥ (campbellExp A H t *ᵥ z₀)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = H *ᵥ (((drazinInverse A * A) * campbellExp A H t) *ᵥ z₀) := by
            congr 1
            exact Matrix.mulVec_mulVec _ _ _
      _ = H *ᵥ (campbellExp A H t *ᵥ z₀) := by
            rw [drazinInverse_mul_self_mul_campbellExp hAH t]
  · rw [campbellExp_zero]

/-- If `(drazinInverse A * A) *ᵥ z₀ = z₀`, then `campbellExp A H 0 *ᵥ z₀ = z₀`. -/
theorem campbellExp_zero_mulVec_of_eq {A H : Matrix n n 𝕜} {z₀ : n → 𝕜}
    (hz₀ : (drazinInverse A * A) *ᵥ z₀ = z₀) :
    campbellExp A H 0 *ᵥ z₀ = z₀ := by
  rw [campbellExp_zero, hz₀]

end DerivativeAndExistence

/-! ### 3. Nilpotent Defect Annihilation and Campbell–Meyer–Rose Classification -/

section UniquenessAndClassification

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- **Nilpotent defect annihilation**: if `N ^ k = 0`, `M` is invertible with
`(M : _) = c • N - H₂` and `Commute N (M : _)`, and `y : ℝ → n → 𝕜` is differentiable on `ℝ`
with `∀ t, N *ᵥ deriv y t = H₂ *ᵥ y t`, then `∀ t, y t = 0`. -/
theorem eq_zero_of_isNilpotent_mulVec_deriv {N H₂ : Matrix n n 𝕜} {k : ℕ} (hk : N ^ k = 0)
    {c : 𝕜} (M : (Matrix n n 𝕜)ˣ) (hM : (M : Matrix n n 𝕜) = c • N - H₂)
    (hcomm : Commute N (M : Matrix n n 𝕜)) {y : ℝ → n → 𝕜} (hy_diff : Differentiable ℝ y)
    (hy_dae : ∀ t : ℝ, N *ᵥ deriv y t = H₂ *ᵥ y t) :
    ∀ t : ℝ, y t = 0 := by
  have hH₂_eq : H₂ = c • N - (M : Matrix n n 𝕜) := by rw [hM, sub_sub_cancel]
  have hNH₂ : Commute N H₂ := by
    rw [hH₂_eq]
    exact ((Commute.refl N).smul_right c).sub_right hcomm
  have hdown : ∀ j : ℕ, j ≤ k → ∀ t : ℝ, (N ^ (k - j)) *ᵥ y t = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ t
      simp [hk]
    | succ j ih =>
      intro hj t
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hzero : (fun s : ℝ ↦ (N ^ (k - (j + 1) + 1)) *ᵥ y s) = fun _ ↦ 0 := by
        funext s
        simpa [← hsub] using ih hj_le s
      have hderiv0 : deriv (fun s : ℝ ↦ (N ^ (k - (j + 1) + 1)) *ᵥ y s) t = 0 := by
        rw [hzero]
        exact deriv_const t (0 : n → 𝕜)
      rw [deriv_mulVec_const _ (hy_diff t)] at hderiv0
      have hH₂y : H₂ *ᵥ ((N ^ (k - (j + 1))) *ᵥ y t) = 0 := by
        calc H₂ *ᵥ ((N ^ (k - (j + 1))) *ᵥ y t)
            = (H₂ * N ^ (k - (j + 1))) *ᵥ y t := Matrix.mulVec_mulVec _ _ _
          _ = (N ^ (k - (j + 1)) * H₂) *ᵥ y t := by rw [(hNH₂.pow_left _).eq]
          _ = N ^ (k - (j + 1)) *ᵥ (H₂ *ᵥ y t) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = N ^ (k - (j + 1)) *ᵥ (N *ᵥ deriv y t) := by rw [hy_dae t]
          _ = (N ^ (k - (j + 1)) * N) *ᵥ deriv y t := Matrix.mulVec_mulVec _ _ _
          _ = (N ^ (k - (j + 1) + 1)) *ᵥ deriv y t := by rw [pow_succ]
          _ = 0 := hderiv0
      have hMy : (M : Matrix n n 𝕜) *ᵥ ((N ^ (k - (j + 1))) *ᵥ y t) = 0 := by
        have hN_next : N *ᵥ ((N ^ (k - (j + 1))) *ᵥ y t) = 0 := by
          rw [Matrix.mulVec_mulVec, ← pow_succ', ← hsub]
          exact ih hj_le t
        rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, hN_next, smul_zero, hH₂y, sub_zero]
      calc (N ^ (k - (j + 1))) *ᵥ y t
          = ((↑M⁻¹ : Matrix n n 𝕜) * (M : Matrix n n 𝕜)) *ᵥ ((N ^ (k - (j + 1))) *ᵥ y t) := by
            rw [Units.inv_mul, Matrix.one_mulVec]
        _ = (↑M⁻¹ : Matrix n n 𝕜) *ᵥ ((M : Matrix n n 𝕜) *ᵥ ((N ^ (k - (j + 1))) *ᵥ y t)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMy, Matrix.mulVec_zero]
  intro t
  simpa using hdown k le_rfl t

private noncomputable def idempotentMulUnit {R : Type*} [Ring R] (u : Rˣ) {p : R}
    (hp : IsIdempotentElem p) (hpu : Commute p (u : R)) : Rˣ where
  val := (u : R) * p + (1 - p)
  inv := (↑u⁻¹ : R) * p + (1 - p)
  val_inv := by
    have hpu' : Commute p (↑u⁻¹ : R) := hpu.units_inv_right
    have h1 : (u : R) * p * ((↑u⁻¹ : R) * p) = p := by
      calc (u : R) * p * ((↑u⁻¹ : R) * p)
          = (u : R) * ((p * (↑u⁻¹ : R)) * p) := by simp only [mul_assoc]
        _ = (u : R) * (((↑u⁻¹ : R) * p) * p) := by rw [← hpu'.eq]
        _ = ((u : R) * (↑u⁻¹ : R)) * (p * p) := by simp only [mul_assoc]
        _ = p := by rw [Units.mul_inv, one_mul, hp.eq]
    have h2 : (u : R) * p * (1 - p) = 0 := by
      rw [mul_assoc, hp.mul_one_sub_self, mul_zero]
    have h3 : (1 - p) * ((↑u⁻¹ : R) * p) = 0 := by
      rw [← hpu'.eq, ← mul_assoc, hp.one_sub_mul_self, zero_mul]
    rw [mul_add, add_mul, add_mul, h1, h2, h3, hp.one_sub.eq, add_zero, zero_add, add_sub_cancel]
  inv_val := by
    have h1 : (↑u⁻¹ : R) * p * ((u : R) * p) = p := by
      calc (↑u⁻¹ : R) * p * ((u : R) * p)
          = (↑u⁻¹ : R) * ((p * (u : R)) * p) := by simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * (((u : R) * p) * p) := by rw [← hpu.eq]
        _ = ((↑u⁻¹ : R) * (u : R)) * (p * p) := by simp only [mul_assoc]
        _ = p := by rw [Units.inv_mul, one_mul, hp.eq]
    have h2 : (↑u⁻¹ : R) * p * (1 - p) = 0 := by
      rw [mul_assoc, hp.mul_one_sub_self, mul_zero]
    have h3 : (1 - p) * ((u : R) * p) = 0 := by
      rw [← hpu.eq, ← mul_assoc, hp.one_sub_mul_self, zero_mul]
    rw [mul_add, add_mul, add_mul, h1, h2, h3, hp.one_sub.eq, add_zero, zero_add, add_sub_cancel]

private lemma eq_exp_smul_mulVec_of_hasDerivAt {B : Matrix n n 𝕜} {d : ℝ → n → 𝕜}
    (hd : ∀ t : ℝ, HasDerivAt d (B *ᵥ d t) t) (t : ℝ) :
    d t = NormedSpace.exp ((t : 𝕜) • B) *ᵥ d 0 := by
  let E : ℝ → Matrix n n 𝕜 := fun s ↦ NormedSpace.exp (-(s : 𝕜) • B)
  have hE : ∀ s : ℝ, ∀ i j : n, HasDerivAt (fun r : ℝ ↦ E r i j) ((E s * (-B)) i j) s := by
    intro s i j
    have hcast : ∀ r : ℝ, -(r : 𝕜) • B = r • (-B) := fun r ↦ by
      rw [neg_smul, ← smul_neg, ← algebraMap_smul 𝕜 r (-B), RCLike.algebraMap_eq_ofReal]
    simpa only [E, hcast] using Matrix.hasDerivAt_exp_smul_apply (-B) i j s
  let g : ℝ → n → 𝕜 := fun s ↦ E s *ᵥ d s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have hsum : HasDerivAt (fun r : ℝ ↦ ∑ j : n, E r i j * d r j)
        (∑ j : n, ((E s * (-B)) i j * d s j + E s i j * (B *ᵥ d s) j)) s :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hE s i j).mul ((hasDerivAt_pi.mp (hd s)) j)
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_add_distrib]
    change ((E s * (-B)) *ᵥ d s) i + (E s *ᵥ (B *ᵥ d s)) i = (0 : n → 𝕜) i
    rw [mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Pi.neg_apply, neg_add_cancel,
      Pi.zero_apply]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hmul : NormedSpace.exp ((t : 𝕜) • B) *ᵥ g t = d t := by
    have hadd : NormedSpace.exp ((t : 𝕜) • B) * E t = 1 := by
      dsimp only [E]
      rw [← Matrix.exp_add_of_commute _ _
        (((Commute.refl B).smul_left _).smul_right _), neg_smul, add_neg_cancel,
        NormedSpace.exp_zero]
    dsimp only [g]
    rw [Matrix.mulVec_mulVec, hadd, Matrix.one_mulVec]
  have hg0 : g 0 = d 0 := by
    simp [g, E]
  rw [← hmul, hconst, hg0]

/-- **Campbell–Meyer–Rose uniqueness and trajectory formula**: if `Commute A H`,
`u : (Matrix n n 𝕜)ˣ` with `(u : _) = c • A - H`, `Differentiable ℝ z`, and
`∀ t, A *ᵥ deriv z t = H *ᵥ z t`, then `(drazinInverse A * A) *ᵥ z 0 = z 0`,
`∀ t, (drazinInverse A * A) *ᵥ z t = z t`, and `∀ t, z t = campbellExp A H t *ᵥ z 0`. -/
theorem eq_campbellExp_mulVec_of_isUnit_sub {A H : Matrix n n 𝕜} (hAH : Commute A H)
    {c : 𝕜} (u : (Matrix n n 𝕜)ˣ) (hu : (u : Matrix n n 𝕜) = c • A - H)
    {z : ℝ → n → 𝕜} (hz_diff : Differentiable ℝ z)
    (hz_dae : ∀ t : ℝ, A *ᵥ deriv z t = H *ᵥ z t) :
    (drazinInverse A * A) *ᵥ z 0 = z 0 ∧
      (∀ t : ℝ, (drazinInverse A * A) *ᵥ z t = z t) ∧
      (∀ t : ℝ, z t = campbellExp A H t *ᵥ z 0) := by
  let P_D : Matrix n n 𝕜 := drazinSpectralIdempotent A
  let Q : Matrix n n 𝕜 := drazinInverse A * A
  have hP_idemp : IsIdempotentElem P_D := isIdempotentElem_drazinSpectralIdempotent A
  have hPA : Commute P_D A := (commute_drazinSpectralIdempotent A).symm
  have hPH : Commute P_D H := commute_drazinSpectralIdempotent_of_commute hAH
  have hPu : Commute P_D (u : Matrix n n 𝕜) := by
    rw [hu]
    exact (hPA.smul_right c).sub_right hPH
  have hQ_eq : 1 - P_D = Q := by
    rw [one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse, (commute_drazinInverse A).eq]
  let N : Matrix n n 𝕜 := A * P_D
  let H₂ : Matrix n n 𝕜 := H * P_D - Q
  let M : (Matrix n n 𝕜)ˣ := idempotentMulUnit u hP_idemp hPu
  have hnil : IsNilpotent N :=
    (Matrix.isDrazinInvertible A).isNilpotent_mul_drazinSpectralIdempotent
  rcases hnil with ⟨k, hk⟩
  have hM_eq : (M : Matrix n n 𝕜) = c • N - H₂ := by
    change (u : Matrix n n 𝕜) * P_D + (1 - P_D) = c • (A * P_D) - (H * P_D - Q)
    rw [hQ_eq, hu, sub_mul, smul_mul_assoc]
    abel
  have hNM : Commute N (M : Matrix n n 𝕜) := by
    have hAu : Commute A (u : Matrix n n 𝕜) := by
      rw [hu]
      exact ((Commute.refl A).smul_right c).sub_right hAH
    have hAM : Commute A (M : Matrix n n 𝕜) := by
      change Commute A ((u : Matrix n n 𝕜) * P_D + (1 - P_D))
      exact (hAu.mul_right hPA.symm).add_right ((Commute.one_right A).sub_right hPA.symm)
    have hPM : Commute P_D (M : Matrix n n 𝕜) := by
      change Commute P_D ((u : Matrix n n 𝕜) * P_D + (1 - P_D))
      exact (hPu.mul_right (Commute.refl P_D)).add_right
        ((Commute.one_right P_D).sub_right (Commute.refl P_D))
    exact hAM.mul_left hPM
  let y : ℝ → n → 𝕜 := fun t ↦ P_D *ᵥ z t
  have hy_diff : Differentiable ℝ y := fun t ↦
    (hasDerivAt_mulVec_const (hz_diff t).hasDerivAt).differentiableAt
  have hy_dae : ∀ t : ℝ, N *ᵥ deriv y t = H₂ *ᵥ y t := by
    intro t
    have hQP : Q * P_D = 0 := by
      rw [← hQ_eq]
      exact hP_idemp.one_sub_mul_self
    rw [deriv_mulVec_const _ (hz_diff t)]
    calc N *ᵥ (P_D *ᵥ deriv z t)
        = ((A * P_D) * P_D) *ᵥ deriv z t := Matrix.mulVec_mulVec _ _ _
      _ = (P_D * A) *ᵥ deriv z t := by rw [mul_assoc, hP_idemp.eq, hPA.eq]
      _ = P_D *ᵥ (A *ᵥ deriv z t) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = P_D *ᵥ (H *ᵥ z t) := by rw [hz_dae t]
      _ = (H * P_D) *ᵥ z t := by rw [Matrix.mulVec_mulVec, hPH.eq]
      _ = (H * (P_D * P_D)) *ᵥ z t := by rw [hP_idemp.eq]
      _ = (H * P_D - Q) *ᵥ (P_D *ᵥ z t) := by
          rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQP,
            Matrix.zero_mulVec, sub_zero, mul_assoc]
  have hy_zero : ∀ t : ℝ, P_D *ᵥ z t = 0 :=
    eq_zero_of_isNilpotent_mulVec_deriv hk M hM_eq hNM hy_diff hy_dae
  have hQ_fix : ∀ t : ℝ, Q *ᵥ z t = z t := by
    intro t
    have h1 : (Q + P_D) *ᵥ z t = z t := by
      rw [← hQ_eq, sub_add_cancel, Matrix.one_mulVec]
    rwa [Matrix.add_mulVec, hy_zero t, add_zero] at h1
  refine ⟨hQ_fix 0, hQ_fix, ?_⟩
  have hz_ode : ∀ t : ℝ, HasDerivAt z ((drazinInverse A * H) *ᵥ z t) t := by
    intro t
    have hQ_fun : (fun s : ℝ ↦ Q *ᵥ z s) = z := funext hQ_fix
    have hderiv_z : HasDerivAt z (Q *ᵥ deriv z t) t := by
      simpa only [hQ_fun] using hasDerivAt_mulVec_const (B := Q) (hz_diff t).hasDerivAt
    have hQdz : Q *ᵥ deriv z t = (drazinInverse A * H) *ᵥ z t := by
      calc Q *ᵥ deriv z t
          = drazinInverse A *ᵥ (A *ᵥ deriv z t) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = drazinInverse A *ᵥ (H *ᵥ z t) := by rw [hz_dae t]
        _ = (drazinInverse A * H) *ᵥ z t := Matrix.mulVec_mulVec _ _ _
    rwa [hQdz] at hderiv_z
  intro t
  rw [eq_exp_smul_mulVec_of_hasDerivAt hz_ode t, campbellExp_def, ← Matrix.mulVec_mulVec, hQ_fix 0]

/-- **Consistent initial-state equivalence for commuting regular LTI DAEs**:
under `Commute A H` and `IsUnit (c • A - H)`, a differentiable solution of
`A *ᵥ deriv z t = H *ᵥ z t` with `z 0 = z₀` exists if and only if
`(drazinInverse A * A) *ᵥ z₀ = z₀`. -/
theorem exists_ltiDAESol_iff {A H : Matrix n n 𝕜} (hAH : Commute A H) {c : 𝕜}
    (hreg : IsUnit (c • A - H)) (z₀ : n → 𝕜) :
    (∃ z : ℝ → n → 𝕜, Differentiable ℝ z ∧ (∀ t : ℝ, A *ᵥ deriv z t = H *ᵥ z t) ∧ z 0 = z₀) ↔
      (drazinInverse A * A) *ᵥ z₀ = z₀ := by
  constructor
  · rintro ⟨z, hz_diff, hz_dae, hz0⟩
    rcases hreg with ⟨u, hu⟩
    have hfix := (eq_campbellExp_mulVec_of_isUnit_sub hAH u hu hz_diff hz_dae).1
    rwa [hz0] at hfix
  · intro hcons
    refine ⟨fun s ↦ campbellExp A H s *ᵥ z₀, differentiable_campbellExp_mulVec A H z₀,
      fun t ↦ (hasDerivAt_campbellExp_mulVec_dae hAH z₀ t).2.1,
      campbellExp_zero_mulVec_of_eq hcons⟩

/-- Left-multiplying by `↑u⁻¹` for an invertible pencil `u : (Matrix n n 𝕜)ˣ` preserves
`A₀ *ᵥ v = H₀ *ᵥ w`. -/
theorem pencil_mulVec_iff (u : (Matrix n n 𝕜)ˣ) (A₀ H₀ : Matrix n n 𝕜) (v w : n → 𝕜) :
    A₀ *ᵥ v = H₀ *ᵥ w ↔
      ((↑u⁻¹ : Matrix n n 𝕜) * A₀) *ᵥ v = ((↑u⁻¹ : Matrix n n 𝕜) * H₀) *ᵥ w := by
  constructor
  · intro h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  · intro h
    have h' := congrArg (fun x ↦ (u : Matrix n n 𝕜) *ᵥ x) h
    simpa only [Matrix.mulVec_mulVec, ← mul_assoc, Units.mul_inv, one_mul] using h'

/-- When `(u : _) = a • A₀ - H₀`, the preconditioned pair `Abar = ↑u⁻¹ * A₀`, `Hbar = ↑u⁻¹ * H₀`
satisfies `a • Abar - Hbar = 1`. -/
theorem pencil_sub_eq_one {A₀ H₀ : Matrix n n 𝕜} {a : 𝕜} (u : (Matrix n n 𝕜)ˣ)
    (hu : (u : Matrix n n 𝕜) = a • A₀ - H₀) :
    a • ((↑u⁻¹ : Matrix n n 𝕜) * A₀) - (↑u⁻¹ : Matrix n n 𝕜) * H₀ = 1 := by
  rw [← mul_smul_comm, ← mul_sub, ← hu, Units.inv_mul]

/-- When `(u : _) = a • A₀ - H₀`, the preconditioned matrices `(↑u⁻¹ : _) * A₀` and
`(↑u⁻¹ : _) * H₀` commute unconditionally (even when `A₀` and `H₀` do not commute). -/
theorem commute_pencil {A₀ H₀ : Matrix n n 𝕜} {a : 𝕜} (u : (Matrix n n 𝕜)ˣ)
    (hu : (u : Matrix n n 𝕜) = a • A₀ - H₀) :
    Commute ((↑u⁻¹ : Matrix n n 𝕜) * A₀) ((↑u⁻¹ : Matrix n n 𝕜) * H₀) := by
  have hH : (↑u⁻¹ : Matrix n n 𝕜) * H₀ = a • ((↑u⁻¹ : Matrix n n 𝕜) * A₀) - 1 := by
    rw [← pencil_sub_eq_one u hu]
    abel
  rw [hH]
  exact ((Commute.refl _).smul_right a).sub_right (Commute.one_right _)

/-- **Pencil preconditioning classification for general (possibly non-commuting) LTI DAEs**:
given any `A₀ H₀ : Matrix n n 𝕜` and `a : 𝕜` with `u : (Matrix n n 𝕜)ˣ` satisfying
`(u : _) = a • A₀ - H₀`, setting `Abar := (↑u⁻¹ : _) * A₀` and `Hbar := (↑u⁻¹ : _) * H₀`,
we have `A₀ *ᵥ deriv z t = H₀ *ᵥ z t ↔ Abar *ᵥ deriv z t = Hbar *ᵥ z t`, `Commute Abar Hbar`,
`a • Abar - Hbar = 1`, and a differentiable curve `z` solves `A₀ *ᵥ deriv z t = H₀ *ᵥ z t` on
`ℝ` if and only if `z t = campbellExp Abar Hbar t *ᵥ z 0` for all `t : ℝ`. -/
theorem eq_campbellExp_mulVec_of_pencil {A₀ H₀ : Matrix n n 𝕜} {a : 𝕜}
    (u : (Matrix n n 𝕜)ˣ) (hu : (u : Matrix n n 𝕜) = a • A₀ - H₀) :
    (∀ (z : ℝ → n → 𝕜) (t : ℝ),
        A₀ *ᵥ deriv z t = H₀ *ᵥ z t ↔
          ((↑u⁻¹ : Matrix n n 𝕜) * A₀) *ᵥ deriv z t = ((↑u⁻¹ : Matrix n n 𝕜) * H₀) *ᵥ z t) ∧
      Commute ((↑u⁻¹ : Matrix n n 𝕜) * A₀) ((↑u⁻¹ : Matrix n n 𝕜) * H₀) ∧
      a • ((↑u⁻¹ : Matrix n n 𝕜) * A₀) - (↑u⁻¹ : Matrix n n 𝕜) * H₀ = 1 ∧
      (∀ z : ℝ → n → 𝕜, Differentiable ℝ z →
        ((∀ t : ℝ, A₀ *ᵥ deriv z t = H₀ *ᵥ z t) ↔
          ∀ t : ℝ, z t = campbellExp ((↑u⁻¹ : Matrix n n 𝕜) * A₀)
            ((↑u⁻¹ : Matrix n n 𝕜) * H₀) t *ᵥ z 0)) := by
  have hcomm := commute_pencil u hu
  have hsub := pencil_sub_eq_one u hu
  refine ⟨fun z t ↦ pencil_mulVec_iff u A₀ H₀ (deriv z t) (z t), hcomm, hsub, fun z hz_diff ↦ ?_⟩
  constructor
  · intro hz_dae
    have hz_bar : ∀ t : ℝ,
        ((↑u⁻¹ : Matrix n n 𝕜) * A₀) *ᵥ deriv z t = ((↑u⁻¹ : Matrix n n 𝕜) * H₀) *ᵥ z t :=
      fun t ↦ (pencil_mulVec_iff u A₀ H₀ (deriv z t) (z t)).mp (hz_dae t)
    exact (eq_campbellExp_mulVec_of_isUnit_sub hcomm 1 hsub.symm hz_diff hz_bar).2.2
  · intro hz_eq t
    have hz_fun : z = fun s ↦ campbellExp ((↑u⁻¹ : Matrix n n 𝕜) * A₀)
        ((↑u⁻¹ : Matrix n n 𝕜) * H₀) s *ᵥ z 0 := funext hz_eq
    have hdae_bar : ((↑u⁻¹ : Matrix n n 𝕜) * A₀) *ᵥ deriv z t =
        ((↑u⁻¹ : Matrix n n 𝕜) * H₀) *ᵥ z t := by
      rw [hz_fun]
      exact (hasDerivAt_campbellExp_mulVec_dae hcomm (z 0) t).2.1
    exact (pencil_mulVec_iff u A₀ H₀ (deriv z t) (z t)).mpr hdae_bar

/-- **Consistent initial-state equivalence for general (possibly non-commuting) regular LTI DAEs**:
with `(u : _) = a • A₀ - H₀`, `Abar := (↑u⁻¹ : _) * A₀`, `Hbar := (↑u⁻¹ : _) * H₀`, a differentiable
solution of `A₀ *ᵥ deriv z t = H₀ *ᵥ z t` with `z 0 = z₀` exists iff
`(drazinInverse Abar * Abar) *ᵥ z₀ = z₀`. -/
theorem exists_ltiDAESol_iff_of_pencil {A₀ H₀ : Matrix n n 𝕜} {a : 𝕜}
    (u : (Matrix n n 𝕜)ˣ) (hu : (u : Matrix n n 𝕜) = a • A₀ - H₀) (z₀ : n → 𝕜) :
    (∃ z : ℝ → n → 𝕜, Differentiable ℝ z ∧ (∀ t : ℝ, A₀ *ᵥ deriv z t = H₀ *ᵥ z t) ∧
        z 0 = z₀) ↔
      (drazinInverse ((↑u⁻¹ : Matrix n n 𝕜) * A₀) * ((↑u⁻¹ : Matrix n n 𝕜) * A₀)) *ᵥ z₀ = z₀ := by
  have hcomm := commute_pencil u hu
  have hreg : IsUnit (a • ((↑u⁻¹ : Matrix n n 𝕜) * A₀) - (↑u⁻¹ : Matrix n n 𝕜) * H₀) := by
    rw [pencil_sub_eq_one u hu]
    exact isUnit_one
  rw [← exists_ltiDAESol_iff hcomm hreg z₀]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact forall_congr' fun t ↦ pencil_mulVec_iff u A₀ H₀ (deriv z t) (z t)

end UniquenessAndClassification

/-! ### 4. Index-2 Nilpotent, Mixed ODE–DAE, and Singular-Pencil Sharpness Witnesses -/

section Witnesses

/-- The $2 \times 2$ nilpotent upper Jordan block `[[0, 1], [0, 0]]`. -/
def jordanTwo (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.jordanTwo`. -/
theorem jordanTwo_def (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    jordanTwo 𝕜 = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.jordanTwo`. -/
@[simp, grind =]
theorem jordanTwo_apply (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (i j : Fin 2) :
    jordanTwo 𝕜 i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- `jordanTwo 𝕜` is nonzero over any nontrivial ring. -/
theorem jordanTwo_ne_zero (𝕜 : Type*) [Zero 𝕜] [One 𝕜] [NeZero (1 : 𝕜)] :
    jordanTwo 𝕜 ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- `jordanTwo 𝕜` squares to zero over any semiring. -/
@[simp]
theorem jordanTwo_sq (𝕜 : Type*) [Semiring 𝕜] : jordanTwo 𝕜 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `jordanTwo 𝕜` has exact Drazin index `2` over any field `𝕜`. -/
theorem drazinIndex_jordanTwo (𝕜 : Type*) [Field 𝕜] : drazinIndex (jordanTwo 𝕜) = 2 := by
  refine drazinIndex_eq_of_aeval_X_pow_mul (jordanTwo 𝕜) (k := 2) (f := 1)
    (by simp) (by simp) (Or.inr ?_)
  simpa using jordanTwo_ne_zero 𝕜

/-- **Index-2 nilpotent DAE witness on `Fin 2`**: for `A = jordanTwo 𝕜` and `H = 1`,
`c • A - 1` is invertible for every `c : 𝕜`, `campbellExp A 1 t = 0`, and every differentiable
solution `z : ℝ → Fin 2 → 𝕜` of `A *ᵥ deriv z t = 1 *ᵥ z t` is identically zero. -/
theorem eq_zero_of_jordanTwo_mulVec_deriv {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) :
    Commute (jordanTwo 𝕜) (1 : Matrix (Fin 2) (Fin 2) 𝕜) ∧
      IsUnit (c • jordanTwo 𝕜 - (1 : Matrix (Fin 2) (Fin 2) 𝕜)) ∧
      (∀ t : ℝ, campbellExp (jordanTwo 𝕜) 1 t = 0) ∧
      (∀ z : ℝ → Fin 2 → 𝕜, Differentiable ℝ z →
        (∀ t : ℝ, jordanTwo 𝕜 *ᵥ deriv z t = (1 : Matrix (Fin 2) (Fin 2) 𝕜) *ᵥ z t) →
        ∀ t : ℝ, z t = 0) := by
  let u : (Matrix (Fin 2) (Fin 2) 𝕜)ˣ :=
    { val := c • jordanTwo 𝕜 - 1
      inv := -(1 + c • jordanTwo 𝕜)
      val_inv := by
        have hsq : (c • jordanTwo 𝕜) * (c • jordanTwo 𝕜) = 0 := by
          rw [smul_mul_smul_comm, ← sq (jordanTwo 𝕜), jordanTwo_sq, smul_zero]
        simp only [mul_neg, mul_add, sub_mul, one_mul, mul_one, hsq, zero_sub]
        abel
      inv_val := by
        have hsq : (c • jordanTwo 𝕜) * (c • jordanTwo 𝕜) = 0 := by
          rw [smul_mul_smul_comm, ← sq (jordanTwo 𝕜), jordanTwo_sq, smul_zero]
        simp only [neg_mul, add_mul, mul_sub, one_mul, mul_one, hsq]
        abel }
  have hnil : IsNilpotent (jordanTwo 𝕜) := ⟨2, jordanTwo_sq 𝕜⟩
  have hcamp : ∀ t : ℝ, campbellExp (jordanTwo 𝕜) 1 t = 0 :=
    fun t ↦ campbellExp_of_isNilpotent hnil 1 t
  refine ⟨Commute.one_right _, ⟨u, rfl⟩, hcamp, fun z hz_diff hz_dae t ↦ ?_⟩
  have hsol :=
    (eq_campbellExp_mulVec_of_isUnit_sub (Commute.one_right _) u rfl hz_diff hz_dae).2.2 t
  rw [hcamp t, Matrix.zero_mulVec] at hsol
  exact hsol

/-- Leading matrix `A` of the $3 \times 3$ mixed ODE + index-2 DAE witness, obtained by
reindexing `fromBlocks 1 0 0 (jordanTwo 𝕜)` along `finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3`. -/
def mixedDAEA (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  (fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (jordanTwo 𝕜)).reindex finSumFinEquiv
    finSumFinEquiv

/-- Right-hand side matrix `H` of the $3 \times 3$ mixed ODE + index-2 DAE witness, obtained by
reindexing `fromBlocks (diagonal fun _ ↦ h₁) 0 0 1` along `finSumFinEquiv`. -/
def mixedDAEH {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (h₁ : 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  (fromBlocks (diagonal fun _ : Fin 1 ↦ h₁) 0 0 (1 : Matrix (Fin 2) (Fin 2) 𝕜)).reindex
    finSumFinEquiv finSumFinEquiv

/-- Definitional unfolding of `Matrix.mixedDAEA`. -/
theorem mixedDAEA_def (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    mixedDAEA 𝕜 =
      (fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (jordanTwo 𝕜)).reindex finSumFinEquiv
        finSumFinEquiv := by rfl

/-- Definitional unfolding of `Matrix.mixedDAEH`. -/
theorem mixedDAEH_def {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (h₁ : 𝕜) :
    mixedDAEH h₁ =
      (fromBlocks (diagonal fun _ : Fin 1 ↦ h₁) 0 0 (1 : Matrix (Fin 2) (Fin 2) 𝕜)).reindex
        finSumFinEquiv finSumFinEquiv := by rfl

private lemma finSum12_symm_0 :
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm 0 = Sum.inl 0 := by rfl

private lemma finSum12_symm_1 :
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm 1 = Sum.inr 0 := by rfl

private lemma finSum12_symm_2 :
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm 2 = Sum.inr 1 := by rfl

/-- Closed-form Campbell–Meyer–Rose generalized matrix exponential of `(mixedDAEA 𝕜, mixedDAEH h₁)`:
`NormedSpace.exp ((t : 𝕜) * h₁)` in the `(0, 0)` ODE entry and `0` elsewhere. -/
theorem campbellExp_mixedDAE {𝕜 : Type*} [RCLike 𝕜] (h₁ : 𝕜) (t : ℝ) :
    campbellExp (mixedDAEA 𝕜) (mixedDAEH h₁) t =
      (fromBlocks (diagonal fun _ : Fin 1 ↦ NormedSpace.exp ((t : 𝕜) * h₁)) 0 0
        (0 : Matrix (Fin 2) (Fin 2) 𝕜)).reindex finSumFinEquiv finSumFinEquiv := by
  rw [mixedDAEA_def, mixedDAEH_def, campbellExp_reindex, campbellExp_fromBlocks_zero,
    campbellExp_one_left, campbellExp_of_isNilpotent ⟨2, jordanTwo_sq 𝕜⟩]
  have hsmul : (t : 𝕜) • diagonal (fun _ : Fin 1 ↦ h₁) =
      diagonal (fun _ : Fin 1 ↦ (t : 𝕜) * h₁) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [smul_eq_mul]
  rw [hsmul, Matrix.exp_diagonal]
  simp only [Pi.exp_def]

/-- Explicit solution trajectory `t ↦ ![NormedSpace.exp ((t : 𝕜) * h₁) * v₀, 0, 0]` for the
$3 \times 3$ mixed ODE + index-2 DAE. -/
noncomputable def mixedDAESol {𝕜 : Type*} [RCLike 𝕜] (h₁ v₀ : 𝕜) (t : ℝ) : Fin 3 → 𝕜 :=
  ![NormedSpace.exp ((t : 𝕜) * h₁) * v₀, 0, 0]

/-- Definitional unfolding of `Matrix.mixedDAESol`. -/
theorem mixedDAESol_def {𝕜 : Type*} [RCLike 𝕜] (h₁ v₀ : 𝕜) (t : ℝ) :
    mixedDAESol h₁ v₀ t = ![NormedSpace.exp ((t : 𝕜) * h₁) * v₀, 0, 0] := by rfl

/-- **Mixed ODE + index-2 DAE witness on `Fin 3`**: `(mixedDAEA 𝕜, mixedDAEH h₁)` commutes and
has regular pencil at `c = h₁ + 1`, and for any `v₀ : 𝕜`, `mixedDAESol h₁ v₀` is differentiable,
solves `mixedDAEA 𝕜 *ᵥ deriv z t = mixedDAEH h₁ *ᵥ z t`, satisfies `z 0 = ![v₀, 0, 0]`, and
equals `campbellExp (mixedDAEA 𝕜) (mixedDAEH h₁) t *ᵥ ![v₀, 0, 0]`. -/
theorem mixedDAESol_properties {𝕜 : Type*} [RCLike 𝕜] (h₁ v₀ : 𝕜) :
    Commute (mixedDAEA 𝕜) (mixedDAEH h₁) ∧
      IsUnit ((h₁ + 1) • mixedDAEA 𝕜 - mixedDAEH h₁) ∧
      Differentiable ℝ (mixedDAESol h₁ v₀) ∧
      (∀ t : ℝ, mixedDAEA 𝕜 *ᵥ deriv (mixedDAESol h₁ v₀) t =
        mixedDAEH h₁ *ᵥ mixedDAESol h₁ v₀ t) ∧
      mixedDAESol h₁ v₀ 0 = ![v₀, 0, 0] ∧
      (∀ t : ℝ, mixedDAESol h₁ v₀ t =
        campbellExp (mixedDAEA 𝕜) (mixedDAEH h₁) t *ᵥ ![v₀, 0, 0]) := by
  let eAlg := Matrix.reindexAlgEquiv 𝕜 𝕜 (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3)
  have he : ∀ M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜,
      M.reindex finSumFinEquiv finSumFinEquiv = eAlg M := fun _ ↦ rfl
  have hcomm : Commute (mixedDAEA 𝕜) (mixedDAEH h₁) := by
    rw [mixedDAEA_def, mixedDAEH_def, Commute, SemiconjBy, he, he, ← map_mul, ← map_mul,
      fromBlocks_multiply, fromBlocks_multiply]
    simp
  have hreg : IsUnit ((h₁ + 1) • mixedDAEA 𝕜 - mixedDAEH h₁) := by
    let u2 : (Matrix (Fin 2) (Fin 2) 𝕜)ˣ :=
      (eq_zero_of_jordanTwo_mulVec_deriv (𝕜 := 𝕜) (h₁ + 1)).2.1.unit
    let Ublock : (Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜)ˣ :=
      { val := fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (u2 : Matrix (Fin 2) (Fin 2) 𝕜)
        inv := fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (↑u2⁻¹ : Matrix (Fin 2) (Fin 2) 𝕜)
        val_inv := by
          rw [fromBlocks_multiply]
          simp [fromBlocks_one]
        inv_val := by
          rw [fromBlocks_multiply]
          simp [fromBlocks_one] }
    have hblock : (h₁ + 1) • fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (jordanTwo 𝕜) -
        fromBlocks (diagonal fun _ : Fin 1 ↦ h₁) 0 0 (1 : Matrix (Fin 2) (Fin 2) 𝕜) =
        (Ublock : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜) := by
      have h11 : (h₁ + 1) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) - diagonal (fun _ : Fin 1 ↦ h₁) =
          1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp
      have h22 : (h₁ + 1) • jordanTwo 𝕜 - (1 : Matrix (Fin 2) (Fin 2) 𝕜) =
          (u2 : Matrix (Fin 2) (Fin 2) 𝕜) :=
        ((eq_zero_of_jordanTwo_mulVec_deriv (𝕜 := 𝕜) (h₁ + 1)).2.1.unit_spec).symm
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simpa [Ublock] using congrFun (congrFun h11 i) j
      · simp [Ublock]
      · simp [Ublock]
      · simpa [Ublock] using congrFun (congrFun h22 i) j
    have heq : (h₁ + 1) • mixedDAEA 𝕜 - mixedDAEH h₁ =
        eAlg (Ublock : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜) := by
      rw [mixedDAEA_def, mixedDAEH_def, he, he, ← map_smul, ← map_sub, hblock]
    rw [heq]
    exact Ublock.isUnit.map eAlg.toMonoidHom
  have hmatch : ∀ t : ℝ, mixedDAESol h₁ v₀ t =
      campbellExp (mixedDAEA 𝕜) (mixedDAEH h₁) t *ᵥ ![v₀, 0, 0] := by
    intro t
    rw [campbellExp_mixedDAE]
    ext i
    fin_cases i <;> simp [mixedDAESol_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.reindex_apply, finSum12_symm_0, finSum12_symm_1, finSum12_symm_2]
  have hdiff : Differentiable ℝ (mixedDAESol h₁ v₀) := by
    have hfun : mixedDAESol h₁ v₀ =
        fun s ↦ campbellExp (mixedDAEA 𝕜) (mixedDAEH h₁) s *ᵥ ![v₀, 0, 0] := funext hmatch
    rw [hfun]
    exact differentiable_campbellExp_mulVec _ _ _
  have hdae : ∀ t : ℝ, mixedDAEA 𝕜 *ᵥ deriv (mixedDAESol h₁ v₀) t =
      mixedDAEH h₁ *ᵥ mixedDAESol h₁ v₀ t := by
    intro t
    have hfun : mixedDAESol h₁ v₀ =
        fun s ↦ campbellExp (mixedDAEA 𝕜) (mixedDAEH h₁) s *ᵥ ![v₀, 0, 0] := funext hmatch
    rw [hfun]
    exact (hasDerivAt_campbellExp_mulVec_dae hcomm ![v₀, 0, 0] t).2.1
  have h0 : mixedDAESol h₁ v₀ 0 = ![v₀, 0, 0] := by
    ext i
    fin_cases i <;> simp [mixedDAESol_def]
  exact ⟨hcomm, hreg, hdiff, hdae, h0, hmatch⟩

/-- Any differentiable solution `y` of the `Fin 3` mixed ODE + index-2 DAE equals
`mixedDAESol h₁ (y 0 0)` everywhere on `ℝ`. -/
theorem eq_mixedDAESol_of_mulVec_deriv {𝕜 : Type*} [RCLike 𝕜] (h₁ : 𝕜) {y : ℝ → Fin 3 → 𝕜}
    (hy_diff : Differentiable ℝ y)
    (hy_dae : ∀ t : ℝ, mixedDAEA 𝕜 *ᵥ deriv y t = mixedDAEH h₁ *ᵥ y t) :
    ∀ t : ℝ, y t = mixedDAESol h₁ (y 0 0) t := by
  obtain ⟨hcomm, hreg, _, _, _, hmatch⟩ := mixedDAESol_properties (𝕜 := 𝕜) h₁ (y 0 0)
  rcases hreg with ⟨u, hu⟩
  have hres := eq_campbellExp_mulVec_of_isUnit_sub hcomm u hu hy_diff hy_dae
  have hsol := hres.2.2
  have hy_sub := hres.1
  have hproj : (drazinInverse (mixedDAEA 𝕜) * mixedDAEA 𝕜) =
      (fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0
        (0 : Matrix (Fin 2) (Fin 2) 𝕜)).reindex finSumFinEquiv finSumFinEquiv := by
    let eAlg := Matrix.reindexAlgEquiv 𝕜 𝕜 (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3)
    have he : ∀ M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜,
        M.reindex finSumFinEquiv finSumFinEquiv = eAlg M := fun _ ↦ rfl
    rw [mixedDAEA_def, he, ← eAlg.map_drazinInverse, ← map_mul, ← he,
      drazinInverse_fromBlocks_rclike, drazinInverse_one,
      drazinInverse_of_isNilpotent ⟨2, jordanTwo_sq 𝕜⟩, fromBlocks_multiply]
    simp
  have hy0 : y 0 = ![y 0 0, 0, 0] := by
    have hy1 : y 0 1 = 0 := by
      have hc := congrFun hy_sub 1
      rw [hproj] at hc
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.reindex_apply,
        finSum12_symm_0, finSum12_symm_1, finSum12_symm_2] using hc.symm
    have hy2 : y 0 2 = 0 := by
      have hc := congrFun hy_sub 2
      rw [hproj] at hc
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.reindex_apply,
        finSum12_symm_0, finSum12_symm_1, finSum12_symm_2] using hc.symm
    ext i
    fin_cases i <;> simp [hy1, hy2]
  intro t
  rw [hsol t, hy0, ← hmatch t]
  simp

/-- **Singular-pencil sharpness witness on `Fin 1` over `ℂ`**: for `A = 0` and `H = 0`,
`Commute A H` holds and `campbellExp A H t = 0`, but pencil regularity `IsUnit (c • A - H)` fails
for every `c : ℂ`, and `z t := fun _ ↦ (t : ℂ)` is a differentiable solution of
`0 *ᵥ deriv z t = 0 *ᵥ z t` with `z 0 = 0` and `z 1 ≠ 0 = campbellExp 0 0 1 *ᵥ z 0`. -/
theorem finOne_singularPencil_sharpness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    let z : ℝ → Fin 1 → ℂ := fun t _ ↦ (t : ℂ)
    Commute A H ∧
      (∀ c : ℂ, ¬ IsUnit (c • A - H)) ∧
      Differentiable ℝ z ∧
      (∀ t : ℝ, A *ᵥ deriv z t = H *ᵥ z t) ∧
      z 0 = 0 ∧
      z 1 ≠ 0 ∧
      z 1 ≠ campbellExp A H 1 *ᵥ z 0 := by
  refine ⟨Commute.zero_left 0, fun c hc ↦ ?_, ?_, fun t ↦ by simp, by ext i; simp, ?_, ?_⟩
  · simp only [smul_zero, sub_zero, isUnit_zero_iff] at hc
    exact one_ne_zero hc.symm
  · intro t
    exact (hasDerivAt_pi.mpr fun _ ↦
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).differentiableAt
  · intro h0
    have h := congrFun h0 0
    simp at h
  · intro h0
    have h := congrFun h0 0
    simp at h

end Witnesses

end Matrix

