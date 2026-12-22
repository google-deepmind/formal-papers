/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Extended Log-Determinant, Extended-Real Barrier, and von Neumann Matrix Divergences

Extending `PaperLib.Analysis.Matrix.LogDetDivergence.Basic` (`PaperLib.Matrix.logDetDiv`) and
`TauCeti.Analysis.Matrix.Entropy` (`Matrix.relativeEntropy`) over arbitrary `[RCLike 𝕜]` scalar
fields ($\mathbb{R}$ or $\mathbb{C}$) and finite index types, this module develops:

1. **Identity/invertibility specializations, extended-real barrier, and `vonNeumannDiv`**:
   `Matrix.logDetDiv_self_of_isUnit`, `Matrix.logDetDiv_one_left`, the extended-real LogDet
   barrier `Matrix.logDetDivEReal`, and `Matrix.vonNeumannDiv` together with its Umegaki
   relative-entropy bridge `Matrix.PosDef.vonNeumannDiv_eq_relativeEntropy_sub_trace`.
2. **von Neumann and Frobenius eigenvector-overlap spectral formulas**: expressing `vonNeumannDiv`
   and the squared Frobenius distance `RCLike.re ((X - Y)ᴴ * (X - Y)).trace` as doubly stochastic
   sums over eigenvalue pairs weighted by `‖⟪uᵢ, vⱼ⟫_𝕜‖ ^ 2`.
3. **General congruence/inversion, von Neumann definiteness, and `[RCLike 𝕜]` strict convexity**:
   invertible-`Y` congruence invariance and invertible-`X` inversion duality for `logDetDiv`,
   nonnegativity and indiscernibility (`= 0 ↔ X = Y`) of `vonNeumannDiv`, strict concavity of
   `X ↦ Real.log (RCLike.re X.det)` on `{X | X.PosDef}`, and left-argument strict convexity and
   convexity of `X ↦ logDetDiv X Y` over arbitrary `[RCLike 𝕜]`.
4. **Block-diagonal Bregman Pythagorean identity and unique block-Jacobi projection**: reindexing
   invariance (`logDetDiv_submatrix_equiv`, `logDetDiv_reindex`), positive definiteness of
   `Matrix.blockDiagonal'`, additive block decomposition for `Matrix.blockDiagonal'` and
   `Matrix.fromBlocks`, and uniqueness of the block-Jacobi minimizer `(S_{kk})_k`.
5. **Non-vacuity and sharpness witnesses**: concrete non-commuting complex `Fin 2` LogDet witness,
   block-Jacobi `Fin 1 ⊕ Fin 1` optimality witness, positive `vonNeumannDiv` witness, and
   positive-semidefinite boundary counterexamples.

## Main declarations

- **Extended-real barrier & von Neumann API**: `Matrix.logDetDiv_self_of_isUnit`,
  `Matrix.logDetDiv_one_left`, `Matrix.logDetDivEReal`, `Matrix.logDetDivEReal_def`,
  `Matrix.logDetDivEReal_of_posDef`, `Matrix.logDetDivEReal_of_not_posDef`,
  `Matrix.logDetDivEReal_lt_top_iff`, `Matrix.logDetDivEReal_eq_top_iff`,
  `Matrix.logDetDivEReal_ne_bot`, `Matrix.logDetDivEReal_self_of_posDef`,
  `Matrix.logDetDivEReal_one`, `Matrix.vonNeumannDiv`, `Matrix.vonNeumannDiv_def`,
  `Matrix.vonNeumannDiv_self`, `Matrix.vonNeumannDiv_one`, `Matrix.vonNeumannDiv_one_right`,
  `Matrix.PosDef.vonNeumannDiv_eq_relativeEntropy_sub_trace`.
- **Spectral overlap formulas**: `Matrix.PosSemidef.vonNeumannDiv_eq_sum_eigenvalues`,
  `Matrix.IsHermitian.re_trace_sub_sq_eq_sum_eigenvalues`.
- **Congruence, definiteness & `[RCLike 𝕜]` convexity**:
  `Matrix.logDetDiv_conjTranspose_mul_mul_of_isUnit`,
  `Matrix.logDetDiv_mul_mul_conjTranspose_of_isUnit`, `Matrix.logDetDiv_inv_of_isUnit`,
  `Matrix.PosSemidef.vonNeumannDiv_nonneg`, `Matrix.PosSemidef.vonNeumannDiv_eq_zero_iff`,
  `Matrix.PosSemidef.vonNeumannDiv_pos`, `Matrix.strictConcaveOn_re_det_log_posDef`,
  `Matrix.PosDef.strictConvexOn_logDetDiv_left`, `Matrix.PosDef.convexOn_logDetDiv_left`.
- **Block-diagonal Pythagorean & projection**: `Matrix.logDetDiv_submatrix_equiv`,
  `Matrix.logDetDiv_reindex`, `Matrix.PosDef.blockDiagonal'`,
  `Matrix.PosDef.logDetDiv_blockDiagonal'`, `Matrix.PosDef.isMin_logDetDiv_blockDiagonal'`,
  `Matrix.PosDef.eq_submatrix_of_isMin_logDetDiv_blockDiagonal'`,
  `Matrix.PosDef.logDetDiv_fromBlocks`, `Matrix.PosDef.isMin_logDetDiv_fromBlocks`,
  `Matrix.PosDef.eq_toBlocks_of_isMin_logDetDiv_fromBlocks`.
- **Witnesses**: `Matrix.logDetDiv_finTwo_complex_witness`,
  `Matrix.logDetDiv_fromBlocks_finTwo_witness`, `Matrix.vonNeumannDiv_finTwo_witness`,
  `Matrix.not_logDetDiv_nonneg_of_not_posDef_finTwo`,
  `Matrix.not_vonNeumannDiv_nonneg_of_not_posDef_finTwo`.

## References

* Andreas Bock, Martin S. Andersen, *Preconditioner Design via the Bregman Divergence*,
  arXiv:2304.12162 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Invertibility API, Extended-Real Barrier, and von Neumann Divergence -/

section DefinitionsAndAPI

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `logDetDiv X X = 0` for any invertible matrix `X`. -/
theorem logDetDiv_self_of_isUnit {X : Matrix n n 𝕜} (hX : IsUnit X) :
    logDetDiv X X = 0 := by
  have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  rw [logDetDiv_def, mul_nonsing_inv X hdet, trace_one, det_one, RCLike.one_re,
    Real.log_one, RCLike.natCast_re, sub_zero, sub_self]

/-- Left-identity specialization `logDetDiv 1 Y`. -/
theorem logDetDiv_one_left (Y : Matrix n n 𝕜) :
    logDetDiv 1 Y =
      RCLike.re Y⁻¹.trace - Real.log (RCLike.re Y⁻¹.det) - (Fintype.card n : ℝ) := by
  rw [logDetDiv_def, one_mul]

/-- Extended-real LogDet Bregman divergence: `↑(logDetDiv X Y)` when `X.PosDef ∧ Y.PosDef`,
and `⊤` (`+∞`) otherwise. -/
def logDetDivEReal (X Y : Matrix n n 𝕜) : EReal := by
  classical
  exact if X.PosDef ∧ Y.PosDef then (logDetDiv X Y : EReal) else ⊤

/-- Definitional unfolding of `Matrix.logDetDivEReal`. -/
theorem logDetDivEReal_def (X Y : Matrix n n 𝕜) [Decidable (X.PosDef ∧ Y.PosDef)] :
    logDetDivEReal X Y = if X.PosDef ∧ Y.PosDef then (logDetDiv X Y : EReal) else ⊤ := by
  dsimp [logDetDivEReal]
  congr!

/-- On positive-definite arguments, `logDetDivEReal X Y` coerces `logDetDiv X Y`. -/
@[simp, grind =]
theorem logDetDivEReal_of_posDef {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDivEReal X Y = (logDetDiv X Y : EReal) := by
  classical
  simp [logDetDivEReal, hX, hY]

/-- Outside the positive-definite cone, `logDetDivEReal X Y = ⊤`. -/
@[simp, grind =]
theorem logDetDivEReal_of_not_posDef {X Y : Matrix n n 𝕜} (h : ¬ (X.PosDef ∧ Y.PosDef)) :
    logDetDivEReal X Y = ⊤ := by
  classical
  simp [logDetDivEReal, h]

/-- `logDetDivEReal X Y < ⊤` if and only if both `X` and `Y` are positive definite. -/
@[simp]
theorem logDetDivEReal_lt_top_iff (X Y : Matrix n n 𝕜) :
    logDetDivEReal X Y < ⊤ ↔ X.PosDef ∧ Y.PosDef := by
  by_cases h : X.PosDef ∧ Y.PosDef
  · rw [logDetDivEReal_of_posDef h.1 h.2]
    exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
  · simp [h]

/-- `logDetDivEReal X Y = ⊤` if and only if `¬ (X.PosDef ∧ Y.PosDef)`. -/
@[simp]
theorem logDetDivEReal_eq_top_iff (X Y : Matrix n n 𝕜) :
    logDetDivEReal X Y = ⊤ ↔ ¬ (X.PosDef ∧ Y.PosDef) := by
  by_cases h : X.PosDef ∧ Y.PosDef
  · rw [logDetDivEReal_of_posDef h.1 h.2]
    exact ⟨fun heq ↦ absurd heq (EReal.coe_ne_top _), fun hn ↦ absurd h hn⟩
  · simp [h]

/-- `logDetDivEReal X Y` never takes the value `⊥`. -/
@[simp]
theorem logDetDivEReal_ne_bot (X Y : Matrix n n 𝕜) : logDetDivEReal X Y ≠ ⊥ := by
  by_cases h : X.PosDef ∧ Y.PosDef
  · rw [logDetDivEReal_of_posDef h.1 h.2]
    exact EReal.coe_ne_bot _
  · rw [logDetDivEReal_of_not_posDef h]
    exact top_ne_bot

/-- `logDetDivEReal X X = 0` for positive-definite `X`. -/
theorem logDetDivEReal_self_of_posDef {X : Matrix n n 𝕜} (hX : X.PosDef) :
    logDetDivEReal X X = 0 := by
  rw [logDetDivEReal_of_posDef hX hX, PaperLib.Matrix.PosDef.logDetDiv_self hX]
  rfl

/-- `logDetDivEReal 1 1 = 0`. -/
@[simp]
theorem logDetDivEReal_one : logDetDivEReal (1 : Matrix n n 𝕜) 1 = 0 :=
  logDetDivEReal_self_of_posDef PosDef.one

/-- The von Neumann matrix Bregman divergence
`D_vN(X, Y) = Re tr(X log X - X log Y - X + Y)` over `𝕜`, defined via the Hermitian continuous
functional calculus `cfc Real.log`. -/
def vonNeumannDiv (X Y : Matrix n n 𝕜) : ℝ :=
  RCLike.re (X * cfc Real.log X - X * cfc Real.log Y - X + Y).trace

/-- Definitional expansion of `Matrix.vonNeumannDiv`. -/
theorem vonNeumannDiv_def (X Y : Matrix n n 𝕜) :
    vonNeumannDiv X Y = RCLike.re (X * cfc Real.log X - X * cfc Real.log Y - X + Y).trace := by
  rw [vonNeumannDiv]

/-- `vonNeumannDiv X X = 0` for every matrix `X`. -/
@[simp]
theorem vonNeumannDiv_self (X : Matrix n n 𝕜) : vonNeumannDiv X X = 0 := by
  rw [vonNeumannDiv_def, sub_self, zero_sub, neg_add_cancel, trace_zero, map_zero]

/-- `vonNeumannDiv 1 1 = 0`. -/
theorem vonNeumannDiv_one : vonNeumannDiv (1 : Matrix n n 𝕜) 1 = 0 :=
  vonNeumannDiv_self 1

/-- Specialization `vonNeumannDiv X 1 = Re tr(X log X - X) + |n|`. -/
theorem vonNeumannDiv_one_right (X : Matrix n n 𝕜) :
    vonNeumannDiv X 1 = RCLike.re (X * cfc Real.log X - X).trace + (Fintype.card n : ℝ) := by
  have h1 : (1 : Matrix n n 𝕜) = algebraMap ℝ (Matrix n n 𝕜) 1 := (map_one _).symm
  have hlog1 : cfc Real.log (1 : Matrix n n 𝕜) = 0 := by
    rw [h1, cfc_algebraMap, Real.log_one, map_zero]
  rw [vonNeumannDiv_def, hlog1, mul_zero, sub_zero, trace_add, trace_one, map_add,
    RCLike.natCast_re]

/-- Bridge from `vonNeumannDiv` to TauCeti's extended-real `Matrix.relativeEntropy` when the
reference matrix `Y` is positive definite:
`(vonNeumannDiv X Y : EReal) = relativeEntropy X Y - RCLike.re (X.trace - Y.trace)`. -/
theorem PosDef.vonNeumannDiv_eq_relativeEntropy_sub_trace {X Y : Matrix n n 𝕜} (hY : Y.PosDef) :
    (vonNeumannDiv X Y : EReal) =
      relativeEntropy X Y - (RCLike.re (X.trace - Y.trace) : EReal) := by
  rw [relativeEntropy_of_posDef hY, ← EReal.coe_sub, EReal.coe_eq_coe_iff, vonNeumannDiv_def]
  have hmat : X * cfc Real.log X - X * cfc Real.log Y - X + Y =
      X * (cfc Real.log X - cfc Real.log Y) - (X - Y) := by
    rw [mul_sub]
    abel
  rw [hmat, trace_sub, trace_sub, map_sub]

end DefinitionsAndAPI

/-! ### 2. von Neumann and Frobenius Eigenvector-Overlap Spectral Formulas -/

section EigenvectorOverlap

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Eigenvector-overlap spectral formula for the von Neumann divergence**: for
positive-semidefinite `X` and positive-definite `Y` over `𝕜`,
`vonNeumannDiv X Y = ∑ i, ∑ j, ‖⟪uᵢ, vⱼ⟫‖² * (λᵢ(X) log(λᵢ(X) / λⱼ(Y)) - λᵢ(X) + λⱼ(Y))`. -/
theorem PosSemidef.vonNeumannDiv_eq_sum_eigenvalues {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    vonNeumannDiv X Y =
      ∑ i, ∑ j, ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        (hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i / hY.1.eigenvalues j) -
          hX.1.eigenvalues i + hY.1.eigenvalues j) := by
  let w : n → n → ℝ := fun i j ↦ ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  have hXlogX : RCLike.re (X * cfc Real.log X).trace =
      ∑ i, ∑ j, w i j * (hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i)) := by
    have hmul : X * cfc Real.log X =
        cfc (fun x : ℝ ↦ x * Real.log x) X * cfc (fun _ : ℝ ↦ (1 : ℝ)) Y := by
      rw [hX.1.mul_cfc, cfc_const_one ℝ Y hY.1.isSelfAdjoint, mul_one]
    rw [hmul, hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, mul_one]
    ring
  have hXlogY : RCLike.re (X * cfc Real.log Y).trace =
      ∑ i, ∑ j, w i j * (hX.1.eigenvalues i * Real.log (hY.1.eigenvalues j)) := by
    have hmul : X * cfc Real.log Y = cfc (fun x : ℝ ↦ x) X * cfc Real.log Y := by
      rw [cfc_id' ℝ X hX.1.isSelfAdjoint]
    rw [hmul, hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w]
    ring
  have hXtr : RCLike.re X.trace = ∑ i, ∑ j, w i j * hX.1.eigenvalues i := by
    have hmul : X = cfc (fun x : ℝ ↦ x) X * cfc (fun _ : ℝ ↦ (1 : ℝ)) Y := by
      rw [cfc_id' ℝ X hX.1.isSelfAdjoint, cfc_const_one ℝ Y hY.1.isSelfAdjoint, mul_one]
    conv_lhs => rw [hmul]
    rw [hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, mul_one]
    ring
  have hYtr : RCLike.re Y.trace = ∑ i, ∑ j, w i j * hY.1.eigenvalues j := by
    have hmul : Y = cfc (fun _ : ℝ ↦ (1 : ℝ)) X * cfc (fun x : ℝ ↦ x) Y := by
      rw [cfc_const_one ℝ X hX.1.isSelfAdjoint, cfc_id' ℝ Y hY.1.isSelfAdjoint, one_mul]
    conv_lhs => rw [hmul]
    rw [hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, one_mul]
    ring
  rw [vonNeumannDiv_def, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub,
    hXlogX, hXlogY, hXtr, hYtr]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (hX.eigenvalues_nonneg i).eq_or_lt with hai0 | haipos
  · dsimp only [w]
    rw [← hai0]
    simp
  · rw [Real.log_div haipos.ne' (hY.eigenvalues_pos j).ne']
    ring

/-- **Eigenvector-overlap spectral formula for the squared Frobenius distance**: for Hermitian
matrices `X` and `Y` over `𝕜`,
`RCLike.re ((X - Y)ᴴ * (X - Y)).trace = ∑ i, ∑ j, ‖⟪uᵢ, vⱼ⟫‖² * (λᵢ(X) - λⱼ(Y))²`. -/
theorem IsHermitian.re_trace_sub_sq_eq_sum_eigenvalues {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    RCLike.re ((X - Y)ᴴ * (X - Y)).trace =
      ∑ i, ∑ j, ‖⟪hX.eigenvectorBasis i, hY.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        (hX.eigenvalues i - hY.eigenvalues j) ^ 2 := by
  let w : n → n → ℝ := fun i j ↦ ‖⟪hX.eigenvectorBasis i, hY.eigenvectorBasis j⟫_𝕜‖ ^ 2
  have hsq : (X - Y)ᴴ * (X - Y) = X * X - X * Y - Y * X + Y * Y := by
    rw [conjTranspose_sub, hX.eq, hY.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have hXX : RCLike.re (X * X).trace = ∑ i, ∑ j, w i j * (hX.eigenvalues i) ^ 2 := by
    have hmul : X * X = cfc (fun x : ℝ ↦ x ^ 2) X * cfc (fun _ : ℝ ↦ (1 : ℝ)) Y := by
      rw [cfc_pow_id X 2 hX.isSelfAdjoint, pow_two, cfc_const_one ℝ Y hY.isSelfAdjoint, mul_one]
    rw [hmul, hX.re_trace_cfc_mul_cfc hY]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, mul_one]
    ring
  have hYY : RCLike.re (Y * Y).trace = ∑ i, ∑ j, w i j * (hY.eigenvalues j) ^ 2 := by
    have hmul : Y * Y = cfc (fun _ : ℝ ↦ (1 : ℝ)) X * cfc (fun x : ℝ ↦ x ^ 2) Y := by
      rw [cfc_pow_id Y 2 hY.isSelfAdjoint, pow_two, cfc_const_one ℝ X hX.isSelfAdjoint, one_mul]
    rw [hmul, hX.re_trace_cfc_mul_cfc hY]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, one_mul]
    ring
  have hXY : RCLike.re (X * Y).trace =
      ∑ i, ∑ j, w i j * (hX.eigenvalues i * hY.eigenvalues j) := by
    have hmul : X * Y = cfc (fun x : ℝ ↦ x) X * cfc (fun x : ℝ ↦ x) Y := by
      rw [cfc_id' ℝ X hX.isSelfAdjoint, cfc_id' ℝ Y hY.isSelfAdjoint]
    rw [hmul, hX.re_trace_cfc_mul_cfc hY]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w]
    ring
  have hYX : RCLike.re (Y * X).trace = RCLike.re (X * Y).trace := by
    rw [trace_mul_comm Y X]
  rw [hsq, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub, hYX, hXX, hXY, hYY]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [w]
  ring

end EigenvectorOverlap

/-! ### 3. General Congruence, Inversion, von Neumann Definiteness, and `[RCLike 𝕜]` Convexity -/

section PropertiesAndConvexity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isUnit_conjTranspose_iff' {P : Matrix n n 𝕜} : IsUnit Pᴴ ↔ IsUnit P := by
  rw [← star_eq_conjTranspose, isUnit_star]

private lemma conjTranspose_mul_mul_inv_eq {X Y P : Matrix n n 𝕜}
    (hY : IsUnit Y) (hP : IsUnit P) :
    (Pᴴ * X * P) * (Pᴴ * Y * P)⁻¹ = Pᴴ * (X * Y⁻¹) * (Pᴴ)⁻¹ := by
  have hPh : IsUnit Pᴴ := isUnit_conjTranspose_iff'.mpr hP
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPhdet : IsUnit Pᴴ.det := (isUnit_iff_isUnit_det Pᴴ).mp hPh
  have hYdet : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY
  have hinv : (Pᴴ * Y * P)⁻¹ = P⁻¹ * Y⁻¹ * (Pᴴ)⁻¹ := by
    refine inv_eq_right_inv ?_
    calc
      (Pᴴ * Y * P) * (P⁻¹ * Y⁻¹ * (Pᴴ)⁻¹)
          = Pᴴ * (Y * ((P * P⁻¹) * Y⁻¹)) * (Pᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Pᴴ * (Pᴴ)⁻¹ := by
          rw [mul_nonsing_inv P hPdet, Matrix.one_mul, mul_nonsing_inv Y hYdet, Matrix.mul_one]
      _ = 1 := mul_nonsing_inv Pᴴ hPhdet
  rw [hinv]
  calc
    (Pᴴ * X * P) * (P⁻¹ * Y⁻¹ * (Pᴴ)⁻¹)
        = Pᴴ * (X * (P * P⁻¹) * Y⁻¹) * (Pᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Pᴴ * (X * Y⁻¹) * (Pᴴ)⁻¹ := by
        rw [mul_nonsing_inv P hPdet, Matrix.mul_one, Matrix.mul_assoc]

/-- Left/right `*`-congruence invariance of `logDetDiv` for any invertible `P` and `Y`, with
arbitrary `X`. -/
theorem logDetDiv_conjTranspose_mul_mul_of_isUnit {X Y P : Matrix n n 𝕜}
    (hY : IsUnit Y) (hP : IsUnit P) :
    logDetDiv (Pᴴ * X * P) (Pᴴ * Y * P) = logDetDiv X Y := by
  have hPh : IsUnit Pᴴ := isUnit_conjTranspose_iff'.mpr hP
  have hPhdet : IsUnit Pᴴ.det := (isUnit_iff_isUnit_det Pᴴ).mp hPh
  have htr : (Pᴴ * (X * Y⁻¹) * (Pᴴ)⁻¹).trace = (X * Y⁻¹).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul Pᴴ hPhdet, Matrix.one_mul]
  have hdet : (Pᴴ * (X * Y⁻¹) * (Pᴴ)⁻¹).det = (X * Y⁻¹).det := by
    rw [det_mul, det_mul, mul_comm (Pᴴ.det * (X * Y⁻¹).det), ← mul_assoc, det_nonsing_inv,
      Ring.inverse_eq_inv', inv_mul_cancel₀ hPhdet.ne_zero, one_mul]
  rw [logDetDiv_def, logDetDiv_def, conjTranspose_mul_mul_inv_eq hY hP, htr, hdet]

/-- Right/left `*`-congruence invariance `logDetDiv (P * X * Pᴴ) (P * Y * Pᴴ) = logDetDiv X Y`
for any invertible `P` and `Y`, with arbitrary `X`. -/
theorem logDetDiv_mul_mul_conjTranspose_of_isUnit {X Y P : Matrix n n 𝕜}
    (hY : IsUnit Y) (hP : IsUnit P) :
    logDetDiv (P * X * Pᴴ) (P * Y * Pᴴ) = logDetDiv X Y := by
  simpa only [conjTranspose_conjTranspose] using
    logDetDiv_conjTranspose_mul_mul_of_isUnit hY (isUnit_conjTranspose_iff'.mpr hP)

/-- General inversion duality of `logDetDiv`: for invertible `X` over `𝕜` and arbitrary `Y`,
`logDetDiv Y⁻¹ X⁻¹ = logDetDiv X Y`. -/
theorem logDetDiv_inv_of_isUnit {X : Matrix n n 𝕜} (hX : IsUnit X) (Y : Matrix n n 𝕜) :
    logDetDiv Y⁻¹ X⁻¹ = logDetDiv X Y := by
  have hXinv : (X⁻¹)⁻¹ = X := by
    let _ : Invertible X := hX.invertible
    exact inv_inv_of_invertible X
  rw [logDetDiv_def, hXinv, trace_mul_comm Y⁻¹ X, det_mul, mul_comm Y⁻¹.det X.det,
    ← det_mul, logDetDiv_def]

private lemma scalar_vn_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp [hb.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb hapos)
    have hscaled : a * Real.log (b / a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left hlog hapos.le
    rw [Real.log_div hb.ne' hapos.ne', Real.log_div hapos.ne' hb.ne'] at *
    have hmul : a * (b / a - 1) = b - a := by field_simp [hapos.ne']
    linarith

private lemma scalar_vn_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) - a + b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [div_self hb.ne']⟩
  rcases ha.eq_or_lt with rfl | hapos
  · simp only [zero_div, Real.log_zero, mul_zero, zero_sub] at h
    linarith
  · by_contra hne
    have hba_ne : b / a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hapos.ne').mp h1).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hb hapos) hba_ne
    have hscaled : a * Real.log (b / a) < a * (b / a - 1) :=
      mul_lt_mul_of_pos_left hlt hapos
    rw [Real.log_div hb.ne' hapos.ne', Real.log_div hapos.ne' hb.ne'] at *
    have hmul : a * (b / a - 1) = b - a := by field_simp [hapos.ne']
    linarith

private lemma IsHermitian.eq_of_inner_ne_zero_imp_eigenvalues_eq {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (heig : ∀ i j, ⟪hX.eigenvectorBasis i, hY.eigenvectorBasis j⟫_𝕜 ≠ 0 →
      hX.eigenvalues i = hY.eigenvalues j) :
    X = Y := by
  have heig_overlap : ∀ i j,
      (hX.eigenvalues i : 𝕜) * ⟪hX.eigenvectorBasis i, hY.eigenvectorBasis j⟫_𝕜 =
        (hY.eigenvalues j : 𝕜) * ⟪hX.eigenvectorBasis i, hY.eigenvectorBasis j⟫_𝕜 := by
    intro i j
    by_cases hij : ⟪hX.eigenvectorBasis i, hY.eigenvectorBasis j⟫_𝕜 = 0
    · simp [hij]
    · rw [heig i j hij]
  have hlin : X.toEuclideanLin = Y.toEuclideanLin :=
    hY.eigenvectorBasis.toBasis.ext fun j ↦
      hX.eigenvectorBasis.repr.injective <| PiLp.ext fun i ↦ by
        have hsym := isSymmetric_toEuclideanLin_iff.mpr hX
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          OrthonormalBasis.coe_toBasis,
          ← hsym (hX.eigenvectorBasis i) (hY.eigenvectorBasis j),
          IsHermitian.toEuclideanLin_eigenvectorBasis hX,
          IsHermitian.toEuclideanLin_eigenvectorBasis hY,
          inner_smul_left, inner_smul_right, RCLike.conj_ofReal, heig_overlap i j]
  ext i j
  simpa only [toLpLin_apply, PiLp.ofLp_single, mulVec_single_one, col_apply] using
    congrArg (fun L ↦ (L (PiLp.single 2 j (1 : 𝕜))).ofLp i) hlin

/-- **Nonnegativity of the von Neumann divergence**: for positive-semidefinite `X` and
positive-definite `Y` over `𝕜`, `0 ≤ vonNeumannDiv X Y`. -/
theorem PosSemidef.vonNeumannDiv_nonneg {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosDef) : 0 ≤ vonNeumannDiv X Y := by
  rw [hX.vonNeumannDiv_eq_sum_eigenvalues hY]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (scalar_vn_nonneg (hX.eigenvalues_nonneg i) (hY.eigenvalues_pos j))

/-- **Indiscernibility of the von Neumann divergence**: for positive-semidefinite `X` and
positive-definite `Y` over `𝕜`, `vonNeumannDiv X Y = 0` if and only if `X = Y`. -/
theorem PosSemidef.vonNeumannDiv_eq_zero_iff {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosDef) : vonNeumannDiv X Y = 0 ↔ X = Y := by
  refine ⟨fun hzero ↦ ?_, fun hXY ↦ by subst hXY; exact vonNeumannDiv_self X⟩
  rw [hX.vonNeumannDiv_eq_sum_eigenvalues hY] at hzero
  have hterm_nn : ∀ i j : n, 0 ≤ ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
      (hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i / hY.1.eigenvalues j) -
        hX.1.eigenvalues i + hY.1.eigenvalues j) := fun i j ↦
    mul_nonneg (sq_nonneg _) (scalar_vn_nonneg (hX.eigenvalues_nonneg i) (hY.eigenvalues_pos j))
  refine hX.1.eq_of_inner_ne_zero_imp_eigenvalues_eq hY.1 fun i j hij ↦ ?_
  have hrow : ∑ j' : n, ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j'⟫_𝕜‖ ^ 2 *
      (hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i / hY.1.eigenvalues j') -
        hX.1.eigenvalues i + hY.1.eigenvalues j') = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j').mp hzero i (Finset.mem_univ i)
  have hcell : ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
      (hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i / hY.1.eigenvalues j) -
        hX.1.eigenvalues i + hY.1.eigenvalues j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn i j').mp hrow j (Finset.mem_univ j)
  have hw_ne : ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hij)
  exact (scalar_vn_eq_zero_iff (hX.eigenvalues_nonneg i) (hY.eigenvalues_pos j)).mp
    ((mul_eq_zero.mp hcell).resolve_left hw_ne)

/-- Strict positivity of `vonNeumannDiv X Y` for distinct `X.PosSemidef` and `Y.PosDef`. -/
theorem PosSemidef.vonNeumannDiv_pos {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hne : X ≠ Y) : 0 < vonNeumannDiv X Y :=
  lt_of_le_of_ne (hX.vonNeumannDiv_nonneg hY)
    (Ne.symm (mt (hX.vonNeumannDiv_eq_zero_iff hY).mp hne))

omit [Fintype n] [DecidableEq n] in
private lemma convex_combo_ne_left' {X Y : Matrix n n 𝕜} (hne : X ≠ Y)
    {a b : ℝ} (hb : 0 < b) (hab : a + b = 1) : a • X + b • Y ≠ X := by
  intro h
  have hdiff : b • (Y - X) = 0 := by
    have h1 : a • X + b • Y - (a + b) • X = 0 := by
      rw [hab, one_smul]
      exact sub_eq_zero.mpr h
    calc
      b • (Y - X) = a • X + b • Y - (a + b) • X := by module
      _ = 0 := h1
  rcases smul_eq_zero.mp hdiff with hb0 | hYX
  · exact hb.ne' hb0
  · exact hne (sub_eq_zero.mp hYX).symm

/-- **Strict concavity of `X ↦ Real.log (RCLike.re X.det)` on the positive-definite cone** over
arbitrary `[RCLike 𝕜]`. -/
theorem strictConcaveOn_re_det_log_posDef :
    StrictConcaveOn ℝ {X : Matrix n n 𝕜 | X.PosDef} (fun X ↦ Real.log (RCLike.re X.det)) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, ?_⟩
  intro X hX Y hY hne a b ha hb hab
  set M := a • X + b • Y
  have hM : M.PosDef := (hX.smul ha).add (hY.smul hb)
  have hMX : M ≠ X := convex_combo_ne_left' hne hb hab
  have hMY : M ≠ Y := by
    change a • X + b • Y ≠ Y
    rw [add_comm]
    exact convex_combo_ne_left' hne.symm ha (add_comm a b ▸ hab)
  have hdivX : 0 < logDetDiv X M := PaperLib.Matrix.PosDef.logDetDiv_pos_of_ne hX hM hMX.symm
  have hdivY : 0 < logDetDiv Y M := PaperLib.Matrix.PosDef.logDetDiv_pos_of_ne hY hM hMY.symm
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_bregman_inner hX hM] at hdivX
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_bregman_inner hY hM] at hdivY
  have hltX := mul_lt_mul_of_pos_left hdivX ha
  have hltY := mul_lt_mul_of_pos_left hdivY hb
  have hzero :
      a * RCLike.re ((-M⁻¹)ᴴ * (X - M)).trace +
        b * RCLike.re ((-M⁻¹)ᴴ * (Y - M)).trace = 0 := by
    have hlin : a • (X - M) + b • (Y - M) = 0 := by
      calc
        a • (X - M) + b • (Y - M) = (a • X + b • Y) - (a + b) • M := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    calc
      a * RCLike.re ((-M⁻¹)ᴴ * (X - M)).trace + b * RCLike.re ((-M⁻¹)ᴴ * (Y - M)).trace
          = RCLike.re ((-M⁻¹)ᴴ * (a • (X - M) + b • (Y - M))).trace := by
            simp only [mul_add, mul_smul_comm, trace_add, trace_smul, map_add, RCLike.smul_re]
      _ = 0 := by rw [hlin, mul_zero, trace_zero, map_zero]
  have hsum :
      a * Real.log (RCLike.re M.det) + b * Real.log (RCLike.re M.det) =
        Real.log (RCLike.re M.det) := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- **Strict convexity of `X ↦ logDetDiv X Y`** in the first argument on the positive-definite
cone over arbitrary `[RCLike 𝕜]` for fixed positive-definite `Y`. -/
theorem PosDef.strictConvexOn_logDetDiv_left {Y : Matrix n n 𝕜} (hY : Y.PosDef) :
    StrictConvexOn ℝ {X : Matrix n n 𝕜 | X.PosDef} (fun X ↦ logDetDiv X Y) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun X₁ hX₁ X₂ hX₂ hne a b ha hb hab ↦ ?_⟩
  have hM : (a • X₁ + b • X₂).PosDef := (hX₁.smul ha).add (hX₂.smul hb)
  have hlog := strictConcaveOn_re_det_log_posDef.2 hX₁ hX₂ hne ha hb hab
  have htr : RCLike.re ((a • X₁ + b • X₂) * Y⁻¹).trace =
      a * RCLike.re (X₁ * Y⁻¹).trace + b * RCLike.re (X₂ * Y⁻¹).trace := by
    simp only [add_mul, smul_mul_assoc, trace_add, trace_smul, map_add, RCLike.smul_re]
  have hcard : a * (Fintype.card n : ℝ) + b * (Fintype.card n : ℝ) = (Fintype.card n : ℝ) := by
    rw [← add_mul, hab, one_mul]
  have hlogY : a * Real.log (RCLike.re Y.det) + b * Real.log (RCLike.re Y.det) =
      Real.log (RCLike.re Y.det) := by
    rw [← add_mul, hab, one_mul]
  dsimp only
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hM hY,
    PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hX₁ hY,
    PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hX₂ hY, htr]
  simp only [smul_eq_mul] at hlog ⊢
  linarith

/-- **Convexity of `X ↦ logDetDiv X Y`** in the first argument on `{X | X.PosDef}` over arbitrary
`[RCLike 𝕜]`. -/
theorem PosDef.convexOn_logDetDiv_left {Y : Matrix n n 𝕜} (hY : Y.PosDef) :
    ConvexOn ℝ {X : Matrix n n 𝕜 | X.PosDef} (fun X ↦ logDetDiv X Y) :=
  hY.strictConvexOn_logDetDiv_left.convexOn

end PropertiesAndConvexity

/-! ### 4. Block-Diagonal Bregman Pythagorean Identity and Block-Jacobi Projection -/

section BlockDiagonalPythagorean

private lemma reindex_mul_reindex {𝕜 m n : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring 𝕜] (e : m ≃ n) (X Y : Matrix m m 𝕜) :
    X.reindex e e * Y.reindex e e = (X * Y).reindex e e := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp e.symm fun k ↦ X (e.symm i) k * Y k (e.symm j)

private lemma reindex_one' {𝕜 m n : Type*} [DecidableEq m] [DecidableEq n]
    [Zero 𝕜] [One 𝕜] (e : m ≃ n) :
    (1 : Matrix m m 𝕜).reindex e e = 1 := by
  ext i j
  simp [reindex_apply, Matrix.one_apply]

private lemma trace_reindex_self {𝕜 m n : Type*} [Fintype m] [Fintype n]
    [AddCommMonoid 𝕜] (e : m ≃ n) (M : Matrix m m 𝕜) :
    (M.reindex e e).trace = M.trace := by
  simp only [trace, diag_apply, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp e.symm fun k ↦ M k k

private lemma reindex_inv {𝕜 m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing 𝕜] (e : m ≃ n) (Y : Matrix m m 𝕜) :
    (Y.reindex e e)⁻¹ = Y⁻¹.reindex e e := by
  by_cases hY : IsUnit Y.det
  · refine inv_eq_right_inv ?_
    rw [reindex_mul_reindex, mul_nonsing_inv Y hY, reindex_one']
  · have hY' : ¬ IsUnit (Y.reindex e e).det := by rwa [det_reindex_self]
    rw [nonsing_inv_apply_not_isUnit _ hY, nonsing_inv_apply_not_isUnit _ hY']
    ext i j
    simp

/-- Reindexing both arguments of `logDetDiv` via `Matrix.submatrix` along an equivalence
`e : n ≃ m` leaves the divergence invariant. -/
@[simp]
theorem logDetDiv_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (X Y : Matrix m m 𝕜) :
    logDetDiv (X.submatrix e e) (Y.submatrix e e) = logDetDiv X Y := by
  have hsub : (X.submatrix e e) = X.reindex e.symm e.symm := by simp [reindex_apply]
  have hsubY : (Y.submatrix e e) = Y.reindex e.symm e.symm := by simp [reindex_apply]
  rw [hsub, hsubY, logDetDiv_def, logDetDiv_def, reindex_inv, reindex_mul_reindex,
    trace_reindex_self, det_reindex_self, Fintype.card_congr e.symm]

/-- Reindexing both arguments of `logDetDiv` along an equivalence `e : m ≃ n` leaves the
divergence invariant. -/
theorem logDetDiv_reindex {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (X Y : Matrix m m 𝕜) :
    logDetDiv (X.reindex e e) (Y.reindex e e) = logDetDiv X Y := by
  rw [reindex_apply, reindex_apply]
  exact logDetDiv_submatrix_equiv e.symm X Y

/-- A block-diagonal matrix `blockDiagonal' D` of positive-definite blocks is positive definite. -/
theorem PosDef.blockDiagonal' {𝕜 ι : Type*} {α : ι → Type*} [RCLike 𝕜]
    [Finite ι] [DecidableEq ι] [∀ k, Finite (α k)]
    {D : ∀ k, Matrix (α k) (α k) 𝕜} (hD : ∀ k, (D k).PosDef) :
    (Matrix.blockDiagonal' D).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ k, Fintype (α k) := fun k ↦ Fintype.ofFinite (α k)
  have hHerm : (Matrix.blockDiagonal' D).IsHermitian := by
    rw [IsHermitian, blockDiagonal'_conjTranspose]
    congr 1
    funext k
    exact (hD k).1.eq
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.blockDiagonal' D *ᵥ x) =
      ∑ k : ι, star (fun i ↦ x ⟨k, i⟩) ⬝ᵥ (D k *ᵥ fun i ↦ x ⟨k, i⟩) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ← Finset.univ_sigma_univ,
      Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp only [blockDiagonal'_apply_eq]
    · intro l _ hlk
      exact Finset.sum_eq_zero fun j _ ↦ by rw [blockDiagonal'_apply_ne D i j hlk.symm, zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hne : ∃ k : ι, (fun i ↦ x ⟨k, i⟩) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext fun ⟨k, i⟩ ↦ congrFun (hall k) i)
  obtain ⟨k₀, hk₀⟩ := hne
  rw [hquad]
  exact Finset.sum_pos' (fun k _ ↦ (hD k).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, (hD k₀).dotProduct_mulVec_pos hk₀⟩

private lemma blockDiagonal'_inv {𝕜 ι : Type*} {α : ι → Type*} [CommRing 𝕜]
    [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {D : ∀ k, Matrix (α k) (α k) 𝕜} (hD : ∀ k, IsUnit (D k)) :
    (Matrix.blockDiagonal' D)⁻¹ = Matrix.blockDiagonal' fun k ↦ (D k)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [← blockDiagonal'_mul]
  have hones : (fun k ↦ D k * (D k)⁻¹) = (1 : ∀ k, Matrix (α k) (α k) 𝕜) := by
    funext k
    exact mul_nonsing_inv (D k) ((isUnit_iff_isUnit_det _).mp (hD k))
  rw [hones, blockDiagonal'_one]

private lemma trace_mul_blockDiagonal' {𝕜 ι : Type*} {α : ι → Type*} [CommRing 𝕜]
    [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    (S : Matrix (Σ k, α k) (Σ k, α k) 𝕜) (M : ∀ k, Matrix (α k) (α k) 𝕜) :
    (S * Matrix.blockDiagonal' M).trace =
      ∑ k : ι, (S.submatrix (Sigma.mk k) (Sigma.mk k) * M k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, submatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro l _ hlk
    exact Finset.sum_eq_zero fun j _ ↦ by rw [blockDiagonal'_apply_ne M j i hlk, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **Block-diagonal Bregman Pythagorean identity**: for any positive-definite block matrix
`S : Matrix (Σ k, α k) (Σ k, α k) 𝕜` and positive-definite blocks `D k`,
`logDetDiv S (Matrix.blockDiagonal' D)` splits additively into the sum of block divergences
`∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k)) (D k)` plus the off-diagonal coupling gap
`∑ k, log Re det(S_{kk}) - log Re det(S)`. -/
theorem PosDef.logDetDiv_blockDiagonal' {𝕜 ι : Type*} {α : ι → Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef)
    {D : ∀ k, Matrix (α k) (α k) 𝕜} (hD : ∀ k, (D k).PosDef) :
    logDetDiv S (Matrix.blockDiagonal' D) =
      (∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k)) (D k)) +
        (∑ k, Real.log (RCLike.re (S.submatrix (Sigma.mk k) (Sigma.mk k)).det) -
          Real.log (RCLike.re S.det)) := by
  have hSk : ∀ k, (S.submatrix (Sigma.mk k) (Sigma.mk k)).PosDef := fun k ↦
    hS.submatrix (fun _ _ h ↦ by cases h; rfl)
  have hBD : (Matrix.blockDiagonal' D).PosDef := PosDef.blockDiagonal' hD
  have hinv : (Matrix.blockDiagonal' D)⁻¹ = Matrix.blockDiagonal' fun k ↦ (D k)⁻¹ :=
    blockDiagonal'_inv fun k ↦ (hD k).isUnit
  have htr : RCLike.re (S * (Matrix.blockDiagonal' D)⁻¹).trace =
      ∑ k, RCLike.re (S.submatrix (Sigma.mk k) (Sigma.mk k) * (D k)⁻¹).trace := by
    rw [hinv, trace_mul_blockDiagonal', map_sum]
  have hdet_BD : RCLike.re (Matrix.blockDiagonal' D).det = ∏ k, RCLike.re (D k).det := by
    rw [det_blockDiagonal']
    have hprod : (∏ k, (D k).det) = ((∏ k, RCLike.re (D k).det : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ ((hD k).1.ofReal_re_det).symm
    rw [hprod, RCLike.ofReal_re]
  have hlog_BD : Real.log (RCLike.re (Matrix.blockDiagonal' D).det) =
      ∑ k, Real.log (RCLike.re (D k).det) := by
    rw [hdet_BD, Real.log_prod fun k _ ↦ (PaperLib.Matrix.PosDef.re_det_pos (hD k)).ne']
  have hcard : (Fintype.card (Σ k, α k) : ℝ) = ∑ k, (Fintype.card (α k) : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hS hBD, htr, hlog_BD, hcard]
  have hrhs :
      (∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k)) (D k)) =
        ∑ k, (RCLike.re (S.submatrix (Sigma.mk k) (Sigma.mk k) * (D k)⁻¹).trace -
          (Real.log (RCLike.re (S.submatrix (Sigma.mk k) (Sigma.mk k)).det) -
            Real.log (RCLike.re (D k).det)) - (Fintype.card (α k) : ℝ)) :=
    Finset.sum_congr rfl fun k _ ↦
      PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det (hSk k) (hD k)
  rw [hrhs]
  simp only [Finset.sum_sub_distrib]
  ring

/-- The block-diagonal projection `(S.submatrix (Sigma.mk k) (Sigma.mk k))_k` minimizes
`D ↦ logDetDiv S (Matrix.blockDiagonal' D)` over all positive-definite block families `D`. -/
theorem PosDef.isMin_logDetDiv_blockDiagonal' {𝕜 ι : Type*} {α : ι → Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef) :
    IsMinOn (fun D ↦ logDetDiv S (Matrix.blockDiagonal' D))
      {D : ∀ k, Matrix (α k) (α k) 𝕜 | ∀ k, (D k).PosDef}
      (fun k ↦ S.submatrix (Sigma.mk k) (Sigma.mk k)) := by
  intro D hD
  have hSk : ∀ k, (S.submatrix (Sigma.mk k) (Sigma.mk k)).PosDef := fun k ↦
    hS.submatrix (fun _ _ h ↦ by cases h; rfl)
  simp only [Set.mem_ofPred_eq] at hD ⊢
  rw [hS.logDetDiv_blockDiagonal' hSk, hS.logDetDiv_blockDiagonal' hD]
  have hzero :
      (∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k))
          (S.submatrix (Sigma.mk k) (Sigma.mk k))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ PaperLib.Matrix.PosDef.logDetDiv_self (hSk k)
  have hnn : 0 ≤ ∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k)) (D k) :=
    Finset.sum_nonneg fun k _ ↦ PaperLib.Matrix.PosDef.logDetDiv_nonneg (hSk k) (hD k)
  linarith

/-- **Uniqueness of the block-Jacobi LogDet projection**: any positive-definite block family `D`
minimizing `D' ↦ logDetDiv S (Matrix.blockDiagonal' D')` agrees blockwise with
`S.submatrix (Sigma.mk k) (Sigma.mk k)`. -/
theorem PosDef.eq_submatrix_of_isMin_logDetDiv_blockDiagonal' {𝕜 ι : Type*}
    {α : ι → Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef)
    {D : ∀ k, Matrix (α k) (α k) 𝕜} (hD : ∀ k, (D k).PosDef)
    (hmin : IsMinOn (fun D' ↦ logDetDiv S (Matrix.blockDiagonal' D'))
      {D' : ∀ k, Matrix (α k) (α k) 𝕜 | ∀ k, (D' k).PosDef} D) :
    ∀ k, D k = S.submatrix (Sigma.mk k) (Sigma.mk k) := by
  have hSk : ∀ k, (S.submatrix (Sigma.mk k) (Sigma.mk k)).PosDef := fun k ↦
    hS.submatrix (fun _ _ h ↦ by cases h; rfl)
  have hle := hmin hSk
  simp only [Set.mem_ofPred_eq] at hle
  rw [hS.logDetDiv_blockDiagonal' hD, hS.logDetDiv_blockDiagonal' hSk] at hle
  have hzero :
      (∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k))
          (S.submatrix (Sigma.mk k) (Sigma.mk k))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ PaperLib.Matrix.PosDef.logDetDiv_self (hSk k)
  have hsum_nonpos :
      ∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k)) (D k) ≤ 0 := by
    linarith
  have hsum_zero :
      ∑ k, logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k)) (D k) = 0 :=
    le_antisymm hsum_nonpos
      (Finset.sum_nonneg fun k _ ↦ PaperLib.Matrix.PosDef.logDetDiv_nonneg (hSk k) (hD k))
  intro k
  have hk_zero : logDetDiv (S.submatrix (Sigma.mk k) (Sigma.mk k)) (D k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      PaperLib.Matrix.PosDef.logDetDiv_nonneg (hSk k') (hD k')).mp hsum_zero k (Finset.mem_univ k)
  exact ((PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff (hSk k) (hD k)).mp hk_zero).symm

section TwoBlockUniverse

universe u v

/-- **Two-block LogDet Bregman Pythagorean identity**: for positive-definite `S` on `m ⊕ n` and
positive-definite blocks `A` and `D`,
`logDetDiv S (fromBlocks A 0 0 D) = logDetDiv S.toBlocks₁₁ A + logDetDiv S.toBlocks₂₂ D +
(log Re det S₁₁ + log Re det S₂₂ - log Re det S)`. -/
theorem PosDef.logDetDiv_fromBlocks {𝕜 : Type*} {m : Type u} {n : Type v} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {S : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hS : S.PosDef)
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosDef) (hD : D.PosDef) :
    logDetDiv S (fromBlocks A 0 0 D) =
      logDetDiv S.toBlocks₁₁ A + logDetDiv S.toBlocks₂₂ D +
        (Real.log (RCLike.re S.toBlocks₁₁.det) + Real.log (RCLike.re S.toBlocks₂₂.det) -
          Real.log (RCLike.re S.det)) := by
  let F : Bool → Type (max u v) := fun b ↦ match b with | false => ULift.{v} m | true => ULift.{u} n
  let _ : ∀ b : Bool, Fintype (F b) := fun b ↦ by
    cases b <;> dsimp [F] <;> infer_instance
  let _ : ∀ b : Bool, DecidableEq (F b) := fun b ↦ by
    cases b <;> dsimp [F] <;> infer_instance
  let e : m ⊕ n ≃ Σ b : Bool, F b :=
    ⟨fun s ↦ match s with | Sum.inl i => ⟨false, ULift.up i⟩ | Sum.inr j => ⟨true, ULift.up j⟩,
     fun s ↦ match s with | ⟨false, i⟩ => Sum.inl i.down | ⟨true, j⟩ => Sum.inr j.down,
     fun s ↦ by cases s <;> rfl, fun s ↦ by rcases s with ⟨_ | _, _⟩ <;> rfl⟩
  let S' : Matrix (Σ b : Bool, F b) (Σ b : Bool, F b) 𝕜 := S.reindex e e
  have hS' : S'.PosDef := by
    simpa only [S', reindex_apply] using hS.submatrix e.symm.injective
  let B : ∀ b : Bool, Matrix (F b) (F b) 𝕜 := fun b ↦ match b with
    | false => A.reindex Equiv.ulift.symm Equiv.ulift.symm
    | true => D.reindex Equiv.ulift.symm Equiv.ulift.symm
  have hB : ∀ b : Bool, (B b).PosDef := fun b ↦ by
    cases b with
    | false =>
      simpa only [B, reindex_apply, Equiv.symm_symm] using hA.submatrix Equiv.ulift.injective
    | true =>
      simpa only [B, reindex_apply, Equiv.symm_symm] using hD.submatrix Equiv.ulift.injective
  have hBD : (fromBlocks A 0 0 D).reindex e e = Matrix.blockDiagonal' B := by
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    rcases b₁ with _ | _ <;> rcases b₂ with _ | _ <;>
      simp [e, B, reindex_apply, blockDiagonal'_apply]
  have hdiv : logDetDiv S (fromBlocks A 0 0 D) =
      logDetDiv S' (Matrix.blockDiagonal' B) := by
    rw [← logDetDiv_reindex e S (fromBlocks A 0 0 D), hBD]
  have hsub₁ : S'.submatrix (Sigma.mk false) (Sigma.mk false) =
      S.toBlocks₁₁.reindex Equiv.ulift.symm Equiv.ulift.symm := by
    ext i j
    simp [S', reindex_apply, toBlocks₁₁, e]
  have hsub₂ : S'.submatrix (Sigma.mk true) (Sigma.mk true) =
      S.toBlocks₂₂.reindex Equiv.ulift.symm Equiv.ulift.symm := by
    ext i j
    simp [S', reindex_apply, toBlocks₂₂, e]
  rw [hdiv, hS'.logDetDiv_blockDiagonal' hB, Fintype.sum_bool, Fintype.sum_bool,
    hsub₁, hsub₂]
  simp only [B, logDetDiv_reindex, det_reindex_self, S']
  ring

end TwoBlockUniverse

/-- The diagonal blocks `(S.toBlocks₁₁, S.toBlocks₂₂)` minimize
`(A, D) ↦ logDetDiv S (fromBlocks A 0 0 D)` over positive-definite pairs `(A, D)`. -/
theorem PosDef.isMin_logDetDiv_fromBlocks {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {S : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hS : S.PosDef) :
    IsMinOn (fun p : Matrix m m 𝕜 × Matrix n n 𝕜 ↦ logDetDiv S (fromBlocks p.1 0 0 p.2))
      {p : Matrix m m 𝕜 × Matrix n n 𝕜 | p.1.PosDef ∧ p.2.PosDef}
      (S.toBlocks₁₁, S.toBlocks₂₂) := by
  rintro ⟨A, D⟩ hAD
  have hA : A.PosDef := hAD.1
  have hD : D.PosDef := hAD.2
  have hS₁ : S.toBlocks₁₁.PosDef := by
    simpa only [toBlocks₁₁_eq_submatrix] using hS.submatrix Sum.inl_injective
  have hS₂ : S.toBlocks₂₂.PosDef := by
    simpa only [toBlocks₂₂_eq_submatrix] using hS.submatrix Sum.inr_injective
  simp only [Set.mem_ofPred_eq]
  rw [hS.logDetDiv_fromBlocks hS₁ hS₂, hS.logDetDiv_fromBlocks hA hD,
    PaperLib.Matrix.PosDef.logDetDiv_self hS₁, PaperLib.Matrix.PosDef.logDetDiv_self hS₂, add_zero]
  linarith [PaperLib.Matrix.PosDef.logDetDiv_nonneg hS₁ hA,
    PaperLib.Matrix.PosDef.logDetDiv_nonneg hS₂ hD]

/-- Uniqueness of the two-block Jacobi LogDet projection: any positive-definite pair `(A, D)`
minimizing `logDetDiv S (fromBlocks p.1 0 0 p.2)` satisfies `A = S.toBlocks₁₁` and
`D = S.toBlocks₂₂`. -/
theorem PosDef.eq_toBlocks_of_isMin_logDetDiv_fromBlocks {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {S : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hS : S.PosDef)
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosDef) (hD : D.PosDef)
    (hmin : IsMinOn
      (fun p : Matrix m m 𝕜 × Matrix n n 𝕜 ↦ logDetDiv S (fromBlocks p.1 0 0 p.2))
      {p : Matrix m m 𝕜 × Matrix n n 𝕜 | p.1.PosDef ∧ p.2.PosDef} (A, D)) :
    A = S.toBlocks₁₁ ∧ D = S.toBlocks₂₂ := by
  have hS₁ : S.toBlocks₁₁.PosDef := by
    simpa only [toBlocks₁₁_eq_submatrix] using hS.submatrix Sum.inl_injective
  have hS₂ : S.toBlocks₂₂.PosDef := by
    simpa only [toBlocks₂₂_eq_submatrix] using hS.submatrix Sum.inr_injective
  have hle := hmin (show (S.toBlocks₁₁, S.toBlocks₂₂) ∈
      {p : Matrix m m 𝕜 × Matrix n n 𝕜 | p.1.PosDef ∧ p.2.PosDef} from ⟨hS₁, hS₂⟩)
  simp only [Set.mem_ofPred_eq] at hle
  rw [hS.logDetDiv_fromBlocks hA hD, hS.logDetDiv_fromBlocks hS₁ hS₂,
    PaperLib.Matrix.PosDef.logDetDiv_self hS₁,
    PaperLib.Matrix.PosDef.logDetDiv_self hS₂, add_zero] at hle
  have h1 : 0 ≤ logDetDiv S.toBlocks₁₁ A := PaperLib.Matrix.PosDef.logDetDiv_nonneg hS₁ hA
  have h2 : 0 ≤ logDetDiv S.toBlocks₂₂ D := PaperLib.Matrix.PosDef.logDetDiv_nonneg hS₂ hD
  have hz1 : logDetDiv S.toBlocks₁₁ A = 0 := by linarith
  have hz2 : logDetDiv S.toBlocks₂₂ D = 0 := by linarith
  exact ⟨((PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hS₁ hA).mp hz1).symm,
    ((PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hS₂ hD).mp hz2).symm⟩

end BlockDiagonalPythagorean

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma cfc_diagonal_ofReal {𝕜 r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (d : r → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun k : r ↦ (d k : 𝕜))) = diagonal (fun k : r ↦ (f (d k) : 𝕜)) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun r 𝕜).toBasis.ext fun k ↦ ?_)
  have heig : toEuclideanLin (diagonal (fun j : r ↦ (d j : 𝕜)))
      (EuclideanSpace.basisFun r 𝕜 k) = (d k : 𝕜) • EuclideanSpace.basisFun r 𝕜 k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  have hdiag_herm : (diagonal fun j : r ↦ (d j : 𝕜)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  simp only [OrthonormalBasis.coe_toBasis]
  rw [IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hdiag_herm f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- Positive non-commuting `Fin 2` complex witness: for the Hermitian matrix
`X = [[2, I], [-I, 2]]` and `Y = diag(1, 2)` over `ℂ`, both are positive definite,
`X * Y ≠ Y * X`, and `logDetDiv X Y = 1 - Real.log (3 / 2) > 0`. -/
theorem logDetDiv_finTwo_complex_witness :
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then Complex.I else -Complex.I
    let Y : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
    X.PosDef ∧ Y.PosDef ∧ X * Y ≠ Y * X ∧
      logDetDiv X Y = 1 - Real.log (3 / 2) ∧ 0 < logDetDiv X Y := by
  intro X Y
  have hX_herm : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hX : X.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hX_herm, fun v hv ↦ ?_⟩
    have hq : star v ⬝ᵥ (X *ᵥ v) =
        star (v 0) * v 0 + star (v 1) * v 1 +
          star (v 0 + Complex.I * v 1) * (v 0 + Complex.I * v 1) := by
      simp only [X, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Pi.star_apply,
        RCLike.star_def, star_add, star_mul, Complex.conj_I, ↓reduceIte, Fin.isValue,
        Fin.reduceEq]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hq]
    have hnn (z : ℂ) : (0 : ℂ) ≤ star z * z := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
    have hpos {z : ℂ} (hz : z ≠ 0) : (0 : ℂ) < star z * z := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
      exact RCLike.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hz) 2)
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h0])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hpos h0) (hnn _)) (hnn _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (hnn _) (hpos h1)) (hnn _)
  have hY : Y.PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hnc : X * Y ≠ Y * X := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hYinv : Y⁻¹ = diagonal ![1, (2 : ℂ)⁻¹] := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have htr : RCLike.re (X * Y⁻¹).trace = 3 := by
    rw [hYinv]
    simp [X, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdet : RCLike.re (X * Y⁻¹).det = 3 / 2 := by
    rw [hYinv, det_mul, det_fin_two, det_diagonal, Fin.prod_univ_two]
    simp [X]
    norm_num
  have hval : logDetDiv X Y = 1 - Real.log (3 / 2) := by
    rw [logDetDiv_def, htr, hdet, Fintype.card_fin]
    ring
  have hneXY : X ≠ Y := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [X, Y] at h01
  exact ⟨hX, hY, hnc, hval, PaperLib.Matrix.PosDef.logDetDiv_pos_of_ne hX hY hneXY⟩

/-- Concrete `2 × 2` block-Jacobi optimality witness on `Fin 1 ⊕ Fin 1`: for
`S = fromBlocks 2 1 1 2`, the block-diagonal projection `fromBlocks 2 0 0 2` achieves the exact
Pythagorean gap `Real.log (4 / 3) > 0` and strictly improves on `fromBlocks 1 0 0 2`. -/
theorem logDetDiv_fromBlocks_finTwo_witness :
    let B₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks B₂ B₁ B₁ B₂
    S.PosDef ∧
      logDetDiv S (fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂) = Real.log (4 / 3) ∧
      0 < logDetDiv S (fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂) ∧
      logDetDiv S (fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂) <
        logDetDiv S (fromBlocks B₁ 0 0 B₂) := by
  intro B₂ B₁ S
  have hS_herm : S.IsHermitian := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [S, B₁, B₂]
  have hS : S.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hS_herm, fun v hv ↦ ?_⟩
    have hq : star v ⬝ᵥ (S *ᵥ v) =
        (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 + (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 := by
      simp [S, B₁, B₂, dotProduct, mulVec, Fintype.sum_sum_type]
      ring
    rw [hq]
    have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv (funext fun x ↦ by
        rcases x with i | j
        · fin_cases i; simp [h0]
        · fin_cases j; simp [h0])
    rcases hne with h0 | h1 <;> positivity
  have hB₁ : B₁.PosDef := PosDef.one
  have hB₂ : B₂.PosDef := by
    have hB₂_eq : B₂ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [B₂]
    rw [hB₂_eq]
    exact PosDef.one.smul (by norm_num)
  have hS1 : S.toBlocks₁₁.PosDef := by simpa [S] using hB₂
  have hS2 : S.toBlocks₂₂.PosDef := by simpa [S] using hB₂
  have hdet1 : S.toBlocks₁₁.det = 2 := by simp [S, B₂]
  have hdet2 : S.toBlocks₂₂.det = 2 := by simp [S, B₂]
  have hdetS : S.det = 3 := by
    let _ := hB₂.isUnit.invertible
    have hinv : B₂⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) := by
      refine inv_eq_right_inv ?_
      ext i j
      fin_cases i; fin_cases j
      simp [B₂, Matrix.mul_apply]
    rw [show S = fromBlocks B₂ B₁ B₁ B₂ from rfl, det_fromBlocks₁₁, invOf_eq_nonsing_inv, hinv]
    simp [B₁, B₂, det_unique]
    norm_num
  have hgap : logDetDiv S (fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂) = Real.log (4 / 3) := by
    rw [hS.logDetDiv_fromBlocks hS1 hS2, PaperLib.Matrix.PosDef.logDetDiv_self hS1,
      PaperLib.Matrix.PosDef.logDetDiv_self hS2, zero_add, zero_add,
      RCLike.re_to_real, RCLike.re_to_real, RCLike.re_to_real, hdet1, hdet2, hdetS]
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hpos : 0 < logDetDiv S (fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂) := by
    rw [hgap]
    exact Real.log_pos (by norm_num)
  have hlt : logDetDiv S (fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂) <
      logDetDiv S (fromBlocks B₁ 0 0 B₂) := by
    have hle := hS.isMin_logDetDiv_fromBlocks
      (show (B₁, B₂) ∈ {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ |
        p.1.PosDef ∧ p.2.PosDef} from ⟨hB₁, hB₂⟩)
    simp only [Set.mem_ofPred_eq] at hle
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have huniq := hS.eq_toBlocks_of_isMin_logDetDiv_fromBlocks hB₁ hB₂ ?_
    · have h00 := congrFun (congrFun huniq.1 0) 0
      simp [S, B₁, B₂] at h00
    · intro p hp
      simp only [Set.mem_ofPred_eq]
      rw [← heq]
      exact hS.isMin_logDetDiv_fromBlocks hp
  exact ⟨hS, hgap, hpos, hlt⟩

/-- Positive `Fin 2` witness for `vonNeumannDiv` over `[RCLike 𝕜]`: at `X = diag(2, 1)` and `Y = 1`,
`vonNeumannDiv X Y = 2 * Real.log 2 - 1 > 0`. -/
theorem vonNeumannDiv_finTwo_witness {𝕜 : Type*} [RCLike 𝕜] :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 1]
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    X.PosDef ∧ Y.PosDef ∧
      vonNeumannDiv X Y = 2 * Real.log 2 - 1 ∧ 0 < vonNeumannDiv X Y := by
  intro X Y
  have hX : X.PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hY : Y.PosDef := PosDef.one
  have hX_eq : X = diagonal (fun i : Fin 2 ↦ ((![(2 : ℝ), 1] i : ℝ) : 𝕜)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
    norm_cast
  have hlogX :
      cfc Real.log X = diagonal (fun i : Fin 2 ↦ ((Real.log (![(2 : ℝ), 1] i) : ℝ) : 𝕜)) := by
    rw [hX_eq]
    exact cfc_diagonal_ofReal ![2, 1] Real.log
  have hval : vonNeumannDiv X Y = 2 * Real.log 2 - 1 := by
    rw [vonNeumannDiv_one_right, hlogX, hX_eq, diagonal_mul_diagonal]
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  have hne : X ≠ Y := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [X, Y] at h00
  exact ⟨hX, hY, hval, hX.posSemidef.vonNeumannDiv_pos hY hne⟩

/-- Negative sharpness witness for `PosDef` in `PosDef.logDetDiv_nonneg`: with
`X = diag(1, 0)` (`PosSemidef`, `¬ PosDef`) and `Y = 1` (`PosDef`), totalized `Real.log 0 = 0`
gives `logDetDiv X Y = -1 < 0`, while `logDetDivEReal X Y = ⊤`. -/
theorem not_logDetDiv_nonneg_of_not_posDef_finTwo {𝕜 : Type*} [RCLike 𝕜] :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 0]
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    X.PosSemidef ∧ ¬ X.PosDef ∧ Y.PosDef ∧
      logDetDiv X Y = -1 ∧ logDetDiv X Y < 0 ∧ logDetDivEReal X Y = ⊤ := by
  intro X Y
  have hXpsd : X.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hXnpd : ¬ X.PosDef := by
    rw [posDef_diagonal_iff]
    push Not
    exact ⟨1, by norm_num⟩
  have hY : Y.PosDef := PosDef.one
  have hval : logDetDiv X Y = -1 := by
    rw [logDetDiv_def, inv_one, mul_one]
    simp [X, Matrix.trace, Fin.sum_univ_two, det_diagonal]
    norm_num
  have hereal : logDetDivEReal X Y = ⊤ :=
    logDetDivEReal_of_not_posDef fun h ↦ hXnpd h.1
  exact ⟨hXpsd, hXnpd, hY, hval, by linarith, hereal⟩

/-- Negative sharpness witness for `Y.PosDef` in `PosSemidef.vonNeumannDiv_nonneg`: with
`X = diag(1, 0)` (`PosSemidef`) and `Y = 0` (`PosSemidef`, `¬ PosDef`),
`vonNeumannDiv X Y = -1 < 0`. -/
theorem not_vonNeumannDiv_nonneg_of_not_posDef_finTwo {𝕜 : Type*} [RCLike 𝕜] :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 0]
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := 0
    X.PosSemidef ∧ Y.PosSemidef ∧ ¬ Y.PosDef ∧
      vonNeumannDiv X Y = -1 ∧ vonNeumannDiv X Y < 0 := by
  intro X Y
  have hXpsd : X.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hYpsd : Y.PosSemidef := PosSemidef.zero
  have hYnpd : ¬ Y.PosDef := fun h ↦ by
    have h0 := h.diag_pos (i := (0 : Fin 2))
    simp [Y] at h0
  have hX_eq : X = diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i : ℝ) : 𝕜)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hlogX : cfc Real.log X = 0 := by
    rw [hX_eq, cfc_diagonal_ofReal ![1, 0] Real.log]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hval : vonNeumannDiv X Y = -1 := by
    rw [vonNeumannDiv_def, hlogX, cfc_apply_zero]
    simp [X, Y, Matrix.trace, Fin.sum_univ_two]
  exact ⟨hXpsd, hYpsd, hYnpd, hval, by linarith⟩

end Witnesses

end Matrix
