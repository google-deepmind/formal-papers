module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Scherer–Gahinet–Chilali Dynamic Output-Feedback and Observer Covariance LMIs

This module develops a strict positive-definite top-left block Schur complement, spectral and
trace-inverse Loewner bounds, the Scherer–Gahinet–Chilali linearizing congruence transformation for
discrete-time dynamic output-feedback control, Luenberger observer error covariance LMI
equivalences, and concrete `Fin 2` feasibility and sharpness witnesses on an open-loop unstable
double integrator.

## Main declarations

- `Matrix.PosDef.fromBlocks₁₁_posDef`, `Matrix.PosDef.inv_le_inv_of_le`,
  `Matrix.leastRealEig`, `Matrix.leastRealEig_def`, `Matrix.PosDef.leastRealEig_pos`,
  `Matrix.PosDef.leastRealEig_smul_one_le`, `Matrix.PosDef.trace_inv_le_card_div_leastRealEig`.
- `Dynamics.closedLoopAugA`, `Dynamics.closedLoopAugB`, `Dynamics.closedLoopAugC`,
  `Dynamics.schererCongruenceMat`, `Dynamics.isUnit_schererCongruenceMat_iff`,
  `Dynamics.inv_schererCongruenceMat`, `Dynamics.isUnit_one_sub_mul_of_fromBlocks_posDef`,
  `Dynamics.closedLoopAugX`, `Dynamics.schererCongruence_closedLoopAugX`,
  `Dynamics.schererCongruence_closedLoopAugA`, `Dynamics.schererCongruence_closedLoopAugB`,
  `Dynamics.schererCongruence_closedLoopAugC`, `Dynamics.fromBlocks_controller_eq_mul_mul`,
  `Dynamics.closedLoopGainLMI`, `Dynamics.closedLoopPerfLMI`,
  `Dynamics.closedLoopGainLMI_posDef_iff_lyapunov`, `Dynamics.closedLoopPerfLMI_posDef_iff`,
  `Dynamics.isSchurStable_closedLoopAugA_of_lyapunov`.
- `Dynamics.observerLMI`, `Dynamics.observerLMI_posDef_iff_lyapunov`,
  `Dynamics.observerErrorBoundLMI_posDef_iff`, `Dynamics.isSchurStable_sub_mul_of_observerLMI`.
- `Dynamics.exists_closedLoopAndObserverLMI_fin_two`,
  `Dynamics.not_closedLoopGainLMI_of_zero_gain_fin_two`,
  `Dynamics.not_observerLMI_of_zero_gain_fin_two`,
  `Dynamics.not_closedLoopPerfLMI_of_tight_bound_fin_two`,
  `Dynamics.not_observerErrorBoundLMI_of_tight_bound_fin_two`.

## References

* Raman Goyal, Dhrubajit Chowdhury, Shantanu Rane, *System Design Approach for Control of
  Differentially Private Dynamical Systems*, arXiv:2403.08065 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Matrix

/-! ### Strict Positive-Definite Block Schur Complements and Spectral Bounds -/

section BlockSchurAndSpectral

/-- **Strict positive-definite 2×2 block Schur complement (top-left pivot)**: for positive
definite `A : Matrix m m ℝ`, `fromBlocks A B Bᵀ D` is positive definite if and only if
`D - Bᵀ * A⁻¹ * B` is positive definite. -/
theorem PosDef.fromBlocks₁₁_posDef {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  cases nonempty_fintype n
  classical
  cases hA.isUnit.nonempty_invertible
  have hpsd : (fromBlocks A B Bᵀ D).PosSemidef ↔ (D - Bᵀ * A⁻¹ * B).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.fromBlocks₁₁ B D
  have hunit : IsUnit (fromBlocks A B Bᵀ D) ↔ IsUnit (D - Bᵀ * A⁻¹ * B) := by
    simpa [invOf_eq_nonsing_inv] using
      isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := Bᵀ) (D := D)
  exact ⟨fun h ↦ (hpsd.mp h.posSemidef).posDef_iff_isUnit.mpr (hunit.mp h.isUnit),
    fun h ↦ (hpsd.mpr h.posSemidef).posDef_iff_isUnit.mpr (hunit.mpr h.isUnit)⟩

/-- **Loewner antitonicity of matrix inversion via 2×2 block Schur complements**: if `A` is
positive definite and `B - A` is positive semidefinite, then `A⁻¹ - B⁻¹` is positive
semidefinite. -/
theorem PosDef.inv_le_inv_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hle : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := add_sub_cancel A B ▸ hA.add_posSemidef hle
  cases hA.isUnit.nonempty_invertible
  cases hA.inv.isUnit.nonempty_invertible
  cases hB.isUnit.nonempty_invertible
  have hblock : (fromBlocks B (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)ᴴ A⁻¹).PosSemidef := by
    rw [hA.inv.fromBlocks₂₂ B (1 : Matrix n n ℝ)]
    simpa [Matrix.inv_inv_of_invertible A] using hle
  rw [hB.fromBlocks₁₁ (1 : Matrix n n ℝ) A⁻¹] at hblock
  simpa using hblock

private lemma PosDef.trace_inv_eq_sum_inv_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    A⁻¹.trace = ∑ i : n, (hA.isHermitian.eigenvalues i)⁻¹ := by
  let d := hA.isHermitian.eigenvalues
  let U : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
  let Dinv : Matrix n n ℝ := diagonal (fun i ↦ (d i)⁻¹)
  have hD_mul : Dinv * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq, one_apply_eq]
      exact inv_mul_cancel₀ (hA.eigenvalues_pos _).ne'
    · simp [hij]
  have hinvA : A⁻¹ = U * Dinv * star U := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hspec]
    calc (U * Dinv * star U) * (U * diagonal d * star U)
        = U * (Dinv * (star U * U) * diagonal d) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Dinv * diagonal d) * star U := by rw [hU_mul, Matrix.mul_one]
      _ = U * star U := by rw [hD_mul, Matrix.mul_one]
      _ = 1 := hU_mul'
  rw [hinvA, trace_mul_cycle, hU_mul, Matrix.one_mul, trace_diagonal]

/-- Minimum real eigenvalue of a square matrix `A : Matrix n n ℝ`, defined as
`sInf (Set.range hA.eigenvalues)` when `A` is Hermitian and `n` is nonempty, and `0` otherwise. -/
def leastRealEig {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ :=
  @dite ℝ (A.IsHermitian ∧ Nonempty n) (Classical.propDecidable _)
    (fun h ↦ sInf (Set.range h.1.eigenvalues)) (fun _ ↦ 0)

/-- Unfolding formula for `Matrix.leastRealEig` on a nonempty Hermitian matrix. -/
theorem leastRealEig_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    leastRealEig A = sInf (Set.range hA.eigenvalues) :=
  dite_eq_left ⟨hA, ‹Nonempty n›⟩

/-- On an empty index type, `Matrix.leastRealEig A` vanishes. -/
@[simp, grind =]
theorem leastRealEig_of_isEmpty {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    (A : Matrix n n ℝ) : leastRealEig A = 0 :=
  dite_eq_right fun h ↦ not_nonempty_iff.mpr ‹IsEmpty n› h.2

/-- The minimum eigenvalue of a positive definite matrix over a nonempty index type is strictly
positive. -/
theorem PosDef.leastRealEig_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    0 < leastRealEig A := by
  rw [leastRealEig_def hA.isHermitian]
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image hA.isHermitian.eigenvalues
    Finset.univ_nonempty
  have hleast : IsLeast (Set.range hA.isHermitian.eigenvalues) (hA.isHermitian.eigenvalues i₀) :=
    ⟨⟨i₀, rfl⟩, fun _ ⟨i, hi⟩ ↦ hi ▸ hi₀ i (Finset.mem_univ i)⟩
  rw [hleast.csInf_eq]
  exact hA.eigenvalues_pos i₀

private lemma unitary_conj_diagonal_sub_const {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℝ) (d : n → ℝ) (c : ℝ) :
    (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ) - c • (1 : Matrix n n ℝ) =
      (U : Matrix n n ℝ) * diagonal (fun i ↦ d i - c) * star (U : Matrix n n ℝ) := by
  have hU_mul : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hdiag_const : diagonal (fun _ : n ↦ c) = c • (1 : Matrix n n ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hsmul : c • (1 : Matrix n n ℝ) =
      (U : Matrix n n ℝ) * diagonal (fun _ ↦ c) * star (U : Matrix n n ℝ) := by
    rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
  rw [hsmul, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

/-- Spectral lower Loewner bound: for any positive definite `A`, `A - leastRealEig A • 1` is
positive semidefinite. -/
theorem PosDef.leastRealEig_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    (A - leastRealEig A • (1 : Matrix n n ℝ)).PosSemidef := by
  by_cases hne : Nonempty n
  · rw [leastRealEig_def hA.isHermitian]
    have hsub_eq : A - sInf (Set.range hA.isHermitian.eigenvalues) • (1 : Matrix n n ℝ) =
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
          diagonal (fun i ↦ hA.isHermitian.eigenvalues i -
            sInf (Set.range hA.isHermitian.eigenvalues)) *
          star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) := by
      rw [← unitary_conj_diagonal_sub_const]
      congr 2
      simpa [Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
    rw [hsub_eq]
    have hdiag : (diagonal (fun i ↦ hA.isHermitian.eigenvalues i -
        sInf (Set.range hA.isHermitian.eigenvalues))).PosSemidef := by
      rw [posSemidef_diagonal_iff]
      exact fun i ↦ sub_nonneg.mpr (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩)
    simpa [star_eq_conjTranspose] using
      hdiag.mul_mul_conjTranspose_same (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [leastRealEig_of_isEmpty, zero_smul, sub_zero]
    exact hA.posSemidef

/-- Upper bound on the trace of `A⁻¹` in terms of the dimension and minimum eigenvalue:
`A⁻¹.trace ≤ (Fintype.card n : ℝ) / leastRealEig A`. -/
theorem PosDef.trace_inv_le_card_div_leastRealEig {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    A⁻¹.trace ≤ (Fintype.card n : ℝ) / leastRealEig A := by
  by_cases hne : Nonempty n
  · rw [hA.trace_inv_eq_sum_inv_eigenvalues, div_eq_mul_inv]
    have hpos : 0 < leastRealEig A := hA.leastRealEig_pos
    have hle : ∀ i : n, (hA.isHermitian.eigenvalues i)⁻¹ ≤ (leastRealEig A)⁻¹ := fun i ↦ by
      refine inv_anti₀ hpos ?_
      rw [leastRealEig_def hA.isHermitian]
      exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    calc (∑ i : n, (hA.isHermitian.eigenvalues i)⁻¹)
        ≤ ∑ _i : n, (leastRealEig A)⁻¹ := Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Fintype.card n : ℝ) * (leastRealEig A)⁻¹ := by simp
  · have : IsEmpty n := not_nonempty_iff.mp hne
    simp [leastRealEig_of_isEmpty]

end BlockSchurAndSpectral

end Matrix

namespace Dynamics

open Matrix

/-! ### Scherer–Gahinet–Chilali Dynamic Output-Feedback Congruence and LMI Equivalence -/

section SchererCongruence

variable {nₓ nᵤ n_y n_w n_z : Type*}

/-- Closed-loop augmented state-transition matrix `[A, B * C_c; B_c * C, A_c]` coupling the
plant `(A, B, C)` with a full-order dynamic output-feedback controller `(A_c, B_c, C_c)`. -/
def closedLoopAugA [Fintype nᵤ] [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ)
    (C : Matrix n_y nₓ ℝ) (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ) :
    Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ :=
  fromBlocks A (B * C_c) (B_c * C) A_c

/-- Definitional unfolding of `Dynamics.closedLoopAugA`. -/
theorem closedLoopAugA_def [Fintype nᵤ] [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ)
    (C : Matrix n_y nₓ ℝ) (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ) :
    closedLoopAugA A B C A_c B_c C_c = fromBlocks A (B * C_c) (B_c * C) A_c := rfl

/-- Block evaluation of `Dynamics.closedLoopAugA`. -/
@[simp, grind =]
theorem closedLoopAugA_apply [Fintype nᵤ] [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ)
    (C : Matrix n_y nₓ ℝ) (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ) :
    closedLoopAugA A B C A_c B_c C_c = fromBlocks A (B * C_c) (B_c * C) A_c := rfl

/-- Closed-loop 4-column-block disturbance and measurement-noise input matrix
`[D, B, 0, 0; 0, 0, B_c, B_c]`. -/
def closedLoopAugB (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_c : Matrix nₓ n_y ℝ) :
    Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ :=
  fromBlocks (fromCols D B) 0 0 (fromCols B_c B_c)

/-- Definitional unfolding of `Dynamics.closedLoopAugB`. -/
theorem closedLoopAugB_def (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_c : Matrix nₓ n_y ℝ) :
    closedLoopAugB D B B_c = fromBlocks (fromCols D B) 0 0 (fromCols B_c B_c) := rfl

/-- Block evaluation of `Dynamics.closedLoopAugB`. -/
@[simp, grind =]
theorem closedLoopAugB_apply (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_c : Matrix nₓ n_y ℝ) :
    closedLoopAugB D B B_c = fromBlocks (fromCols D B) 0 0 (fromCols B_c B_c) := rfl

/-- Closed-loop regulated performance output matrix `[C_z, 0]`. -/
def closedLoopAugC (C_z : Matrix n_z nₓ ℝ) : Matrix n_z (nₓ ⊕ nₓ) ℝ :=
  fromCols C_z 0

/-- Definitional unfolding of `Dynamics.closedLoopAugC`. -/
theorem closedLoopAugC_def (C_z : Matrix n_z nₓ ℝ) : closedLoopAugC C_z = fromCols C_z 0 := rfl

/-- Block evaluation of `Dynamics.closedLoopAugC`. -/
@[simp, grind =]
theorem closedLoopAugC_apply (C_z : Matrix n_z nₓ ℝ) : closedLoopAugC C_z = fromCols C_z 0 := rfl

/-- Block-diagonal closed-loop noise covariance `blockDiag(W, V, Γ_w, Γ_v)` matching the
4-column-block structure of `Dynamics.closedLoopAugB`. -/
def closedLoopNoiseCov (W : Matrix n_w n_w ℝ) (V : Matrix nᵤ nᵤ ℝ) (Γ_w Γ_v : Matrix n_y n_y ℝ) :
    Matrix ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ :=
  fromBlocks (fromBlocks W 0 0 V) 0 0 (fromBlocks Γ_w 0 0 Γ_v)

/-- Definitional unfolding of `Dynamics.closedLoopNoiseCov`. -/
theorem closedLoopNoiseCov_def (W : Matrix n_w n_w ℝ) (V : Matrix nᵤ nᵤ ℝ)
    (Γ_w Γ_v : Matrix n_y n_y ℝ) :
    closedLoopNoiseCov W V Γ_w Γ_v =
      fromBlocks (fromBlocks W 0 0 V) 0 0 (fromBlocks Γ_w 0 0 Γ_v) := rfl

/-- Block evaluation of `Dynamics.closedLoopNoiseCov`. -/
@[simp, grind =]
theorem closedLoopNoiseCov_apply (W : Matrix n_w n_w ℝ) (V : Matrix nᵤ nᵤ ℝ)
    (Γ_w Γ_v : Matrix n_y n_y ℝ) :
    closedLoopNoiseCov W V Γ_w Γ_v =
      fromBlocks (fromBlocks W 0 0 V) 0 0 (fromBlocks Γ_w 0 0 Γ_v) := rfl

/-- Positive definiteness of `Dynamics.closedLoopNoiseCov` when all four block covariances are
positive definite. -/
theorem posDef_closedLoopNoiseCov [Finite n_w] [Finite nᵤ] [Finite n_y]
    {W : Matrix n_w n_w ℝ} {V : Matrix nᵤ nᵤ ℝ}
    {Γ_w : Matrix n_y n_y ℝ} {Γ_v : Matrix n_y n_y ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef) :
    (closedLoopNoiseCov W V Γ_w Γ_v).PosDef := by
  simp [closedLoopNoiseCov, hW, hV, hΓw, hΓv]

/-- Scherer–Gahinet–Chilali upper block-triangular congruence matrix
`Π₁ = fromBlocks 1 Y 0 Sᵀ`. -/
def schererCongruenceMat [DecidableEq nₓ] (Y S : Matrix nₓ nₓ ℝ) :
    Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ :=
  fromBlocks 1 Y 0 Sᵀ

/-- Definitional unfolding of `Dynamics.schererCongruenceMat`. -/
theorem schererCongruenceMat_def [DecidableEq nₓ] (Y S : Matrix nₓ nₓ ℝ) :
    schererCongruenceMat Y S = fromBlocks 1 Y 0 Sᵀ := rfl

/-- Block evaluation of `Dynamics.schererCongruenceMat`. -/
@[simp, grind =]
theorem schererCongruenceMat_apply [DecidableEq nₓ] (Y S : Matrix nₓ nₓ ℝ) :
    schererCongruenceMat Y S = fromBlocks 1 Y 0 Sᵀ := rfl

section CongruenceAlgebra

variable [Fintype nₓ] [DecidableEq nₓ]

/-- `Dynamics.schererCongruenceMat Y S` is invertible if and only if `S` is invertible. -/
theorem isUnit_schererCongruenceMat_iff (Y S : Matrix nₓ nₓ ℝ) :
    IsUnit (schererCongruenceMat Y S) ↔ IsUnit S := by
  rw [schererCongruenceMat_apply, isUnit_fromBlocks_zero₂₁]
  simp [isUnit_one, Matrix.isUnit_transpose]

/-- Explicit inverse of `Dynamics.schererCongruenceMat Y S` when `S` is invertible:
`fromBlocks 1 (-Y * (Sᵀ)⁻¹) 0 (Sᵀ)⁻¹`. -/
theorem inv_schererCongruenceMat (Y S : Matrix nₓ nₓ ℝ) (hS : IsUnit S) :
    (schererCongruenceMat Y S)⁻¹ = fromBlocks 1 (-Y * (Sᵀ)⁻¹) 0 (Sᵀ)⁻¹ := by
  have hST : IsUnit Sᵀ := by simpa using hS
  rw [schererCongruenceMat_apply,
    inv_fromBlocks_zero₂₁_of_isUnit_iff 1 Y Sᵀ (iff_of_true isUnit_one hST),
    inv_one, Matrix.one_mul, Matrix.neg_mul]

/-- If `fromBlocks X 1 1 Y` is positive definite, then `1 - Y * X` is invertible, and choosing
`S = Y` and `U = Y⁻¹ - X` yields invertible `S, U` satisfying `Y * X + S * U = 1`. -/
theorem isUnit_one_sub_mul_of_fromBlocks_posDef {X Y : Matrix nₓ nₓ ℝ}
    (hXY : (fromBlocks X 1 1 Y).PosDef) :
    IsUnit (1 - Y * X) ∧
      IsUnit Y ∧ IsUnit (Y⁻¹ - X) ∧ Y * X + Y * (Y⁻¹ - X) = 1 := by
  have hY : Y.PosDef := by
    have hsub := hXY.submatrix (@Sum.inr_injective nₓ nₓ)
    have heq : (fromBlocks X (1 : Matrix nₓ nₓ ℝ) 1 Y).submatrix Sum.inr Sum.inr = Y := by
      ext i j; simp
    rwa [heq] at hsub
  cases hY.isUnit.nonempty_invertible
  have hschur : (X - Y⁻¹).PosDef := by
    have h22 := (posDef_fromBlocks₂₂_iff X 1 hY).mp (by simpa [conjTranspose_one] using hXY)
    simpa using h22
  have hUY : IsUnit (Y⁻¹ - X) := by
    have hneg : IsUnit (-(X - Y⁻¹)) := hschur.isUnit.neg
    simpa [neg_sub] using hneg
  have hYX : Y * X + Y * (Y⁻¹ - X) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_inv_of_invertible Y]
    abel
  have h1sub : 1 - Y * X = Y * (Y⁻¹ - X) := by
    rw [Matrix.mul_sub, Matrix.mul_inv_of_invertible Y]
  exact ⟨h1sub ▸ hY.isUnit.mul hUY, hY.isUnit, hUY, hYX⟩

/-- Closed-loop Lyapunov covariance matrix `X_cl` associated with `(X, Y, S, U)` satisfying
`Y * X + S * U = 1`: `fromBlocks X Uᵀ U (-U * Y * (Sᵀ)⁻¹)`. -/
def closedLoopAugX (X Y S U : Matrix nₓ nₓ ℝ) :
    Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ :=
  fromBlocks X Uᵀ U (-U * Y * (Sᵀ)⁻¹)

/-- Definitional unfolding of `Dynamics.closedLoopAugX`. -/
theorem closedLoopAugX_def (X Y S U : Matrix nₓ nₓ ℝ) :
    closedLoopAugX X Y S U = fromBlocks X Uᵀ U (-U * Y * (Sᵀ)⁻¹) := rfl

/-- Block evaluation of `Dynamics.closedLoopAugX`. -/
@[simp, grind =]
theorem closedLoopAugX_apply (X Y S U : Matrix nₓ nₓ ℝ) :
    closedLoopAugX X Y S U = fromBlocks X Uᵀ U (-U * Y * (Sᵀ)⁻¹) := rfl

/-- Right multiplication of `Dynamics.closedLoopAugX X Y S U` by
`Dynamics.schererCongruenceMat Y S` yields `fromBlocks X 1 U 0`. -/
theorem closedLoopAugX_mul_schererCongruenceMat {X Y S U : Matrix nₓ nₓ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hYX : Y * X + S * U = 1) :
    closedLoopAugX X Y S U * schererCongruenceMat Y S = fromBlocks X 1 U 0 := by
  have hST : IsUnit Sᵀ := by simpa using hS
  cases hST.nonempty_invertible
  have hXY_tr : X * Y + Uᵀ * Sᵀ = 1 := by
    have htr := congrArg Matrix.transpose hYX
    simpa [transpose_add, transpose_mul, hX.eq, hY.eq] using htr
  rw [closedLoopAugX_apply, schererCongruenceMat_apply, fromBlocks_multiply]
  simp [hXY_tr]

/-- **Scherer–Gahinet–Chilali congruence on closed-loop state covariance**:
`(schererCongruenceMat Y S)ᵀ * closedLoopAugX X Y S U * schererCongruenceMat Y S =
  fromBlocks X 1 1 Y`. -/
theorem schererCongruence_closedLoopAugX {X Y S U : Matrix nₓ nₓ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hYX : Y * X + S * U = 1) :
    (schererCongruenceMat Y S)ᵀ * closedLoopAugX X Y S U * schererCongruenceMat Y S =
      fromBlocks X 1 1 Y := by
  rw [Matrix.mul_assoc, closedLoopAugX_mul_schererCongruenceMat hX hY hS hYX,
    schererCongruenceMat_apply, fromBlocks_transpose, transpose_one, transpose_zero,
    transpose_transpose, hY.eq, fromBlocks_multiply]
  simp [hYX]

/-- Symmetry of `Dynamics.closedLoopAugX X Y S U` when `X`, `Y` are symmetric, `S` is invertible,
and `Y * X + S * U = 1`. -/
theorem isSymm_closedLoopAugX {X Y S U : Matrix nₓ nₓ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hYX : Y * X + S * U = 1) :
    (closedLoopAugX X Y S U).IsSymm := by
  cases hS.nonempty_invertible
  have hU : U = S⁻¹ * (1 - Y * X) := by
    have hsub : S * U = 1 - Y * X := eq_sub_iff_add_eq'.mpr hYX
    rw [← hsub, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible S, Matrix.one_mul]
  have hUT : Uᵀ = (1 - X * Y) * (Sᵀ)⁻¹ := by
    have htr := congrArg Matrix.transpose hU
    simpa [transpose_mul, transpose_sub, transpose_one, hX.eq, hY.eq,
      transpose_nonsing_inv] using htr
  rw [IsSymm, closedLoopAugX_apply, fromBlocks_transpose, hX.eq, transpose_transpose]
  congr 1
  calc (-U * Y * (Sᵀ)⁻¹)ᵀ
      = -(((Sᵀ)⁻¹)ᵀ * Yᵀ * Uᵀ) := by
        rw [Matrix.neg_mul, Matrix.neg_mul, transpose_neg, transpose_mul, transpose_mul,
          Matrix.mul_assoc]
    _ = -(S⁻¹ * Y * ((1 - X * Y) * (Sᵀ)⁻¹)) := by
        rw [transpose_nonsing_inv, transpose_transpose, hY.eq, hUT]
    _ = -(S⁻¹ * (Y - Y * X * Y) * (Sᵀ)⁻¹) := by
        simp only [Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = -(S⁻¹ * (1 - Y * X) * Y * (Sᵀ)⁻¹) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    _ = -U * Y * (Sᵀ)⁻¹ := by
        rw [← hU, Matrix.neg_mul, Matrix.neg_mul]

/-- Positive definiteness of `Dynamics.closedLoopAugX X Y S U` is equivalent to positive
definiteness of `fromBlocks X 1 1 Y`. -/
theorem posDef_closedLoopAugX_iff {X Y S U : Matrix nₓ nₓ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hYX : Y * X + S * U = 1) :
    (closedLoopAugX X Y S U).PosDef ↔ (fromBlocks X 1 1 Y).PosDef := by
  have hPi1 : IsUnit (schererCongruenceMat Y S) :=
    (isUnit_schererCongruenceMat_iff Y S).mpr hS
  have hconj := (hPi1.posDef_star_left_conjugate_iff (x := closedLoopAugX X Y S U)).symm
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    schererCongruence_closedLoopAugX hX hY hS hYX] at hconj

/-- **Scherer–Gahinet–Chilali congruence on closed-loop dynamics** (forward variable change):
under `L = C_c * U`, `F = S * B_c`, and `Q = S * A_c * U + Y * A * X + F * C * X + Y * B * L`,
`Π₁ᵀ * A_cl * X_cl * Π₁ = fromBlocks (A * X + B * L) A Q (Y * A + F * C)`. -/
theorem schererCongruence_closedLoopAugA_of_eq [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    {X Y S U Q : Matrix nₓ nₓ ℝ} {F : Matrix nₓ n_y ℝ} {L : Matrix nᵤ nₓ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hYX : Y * X + S * U = 1)
    (hL : L = C_c * U) (hF : F = S * B_c)
    (hQ : Q = S * A_c * U + Y * A * X + F * C * X + Y * B * L) :
    (schererCongruenceMat Y S)ᵀ * closedLoopAugA A B C A_c B_c C_c *
        closedLoopAugX X Y S U * schererCongruenceMat Y S =
      fromBlocks (A * X + B * L) A Q (Y * A + F * C) := by
  rw [Matrix.mul_assoc _ (closedLoopAugX X Y S U),
    closedLoopAugX_mul_schererCongruenceMat hX hY hS hYX,
    closedLoopAugA_apply, schererCongruenceMat_apply, fromBlocks_transpose,
    transpose_one, transpose_zero, transpose_transpose, hY.eq,
    fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp only [Matrix.zero_mul, Matrix.one_mul, add_zero, Matrix.mul_assoc, hL]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero]
  · simp only [Matrix.add_mul, Matrix.mul_assoc, hL, hF, hQ]
    abel
  · simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.mul_assoc, hF]

/-- **Scherer–Gahinet–Chilali congruence on closed-loop dynamics** (controller reconstruction):
when `B_c = S⁻¹ * F`, `C_c = L * U⁻¹`, and
`A_c = S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹`,
`Π₁ᵀ * A_cl * X_cl * Π₁ = fromBlocks (A * X + B * L) A Q (Y * A + F * C)`. -/
theorem schererCongruence_closedLoopAugA [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hU : IsUnit U)
    (hYX : Y * X + S * U = 1) :
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    (schererCongruenceMat Y S)ᵀ * closedLoopAugA A B C A_c B_c C_c *
        closedLoopAugX X Y S U * schererCongruenceMat Y S =
      fromBlocks (A * X + B * L) A Q (Y * A + F * C) := by
  intro B_c C_c A_c
  cases hS.nonempty_invertible
  cases hU.nonempty_invertible
  have hL : L = C_c * U := by
    dsimp [C_c]
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible U, Matrix.mul_one]
  have hF : F = S * B_c := by
    dsimp [B_c]
    rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible S, Matrix.one_mul]
  have hQ : Q = S * A_c * U + Y * A * X + F * C * X + Y * B * L := by
    dsimp [A_c]
    rw [Matrix.mul_assoc S, Matrix.mul_assoc (S⁻¹ * _), Matrix.inv_mul_of_invertible U,
      Matrix.mul_one, ← Matrix.mul_assoc S S⁻¹ _, Matrix.mul_inv_of_invertible S, Matrix.one_mul]
    abel
  exact schererCongruence_closedLoopAugA_of_eq A B C A_c B_c C_c hX hY hS hYX hL hF hQ

/-- **Scherer–Gahinet–Chilali congruence on closed-loop noise input** (forward variable change):
under `F = S * B_c`,
`(schererCongruenceMat Y S)ᵀ * closedLoopAugB D B B_c =
  fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F)`. -/
theorem schererCongruence_closedLoopAugB_of_eq
    (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_c : Matrix nₓ n_y ℝ)
    {Y S : Matrix nₓ nₓ ℝ} {F : Matrix nₓ n_y ℝ}
    (hY : Y.IsSymm) (hF : F = S * B_c) :
    (schererCongruenceMat Y S)ᵀ * closedLoopAugB D B B_c =
      fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F) := by
  rw [closedLoopAugB_apply, schererCongruenceMat_apply, fromBlocks_transpose,
    transpose_one, transpose_zero, transpose_transpose, hY.eq, fromBlocks_multiply]
  simp [Matrix.mul_fromCols, hF]

/-- **Scherer–Gahinet–Chilali congruence on closed-loop noise input** (controller reconstruction):
for `B_c = S⁻¹ * F` with `IsUnit S`,
`(schererCongruenceMat Y S)ᵀ * closedLoopAugB D B (S⁻¹ * F) =
  fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F)`. -/
theorem schererCongruence_closedLoopAugB
    (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ)
    (Y S : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ)
    (hY : Y.IsSymm) (hS : IsUnit S) :
    (schererCongruenceMat Y S)ᵀ * closedLoopAugB D B (S⁻¹ * F) =
      fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F) := by
  cases hS.nonempty_invertible
  exact schererCongruence_closedLoopAugB_of_eq D B (S⁻¹ * F) hY
    (by rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible S, Matrix.one_mul])

/-- **Scherer–Gahinet–Chilali congruence on closed-loop regulated output**:
`closedLoopAugC C_z * closedLoopAugX X Y S U * schererCongruenceMat Y S =
  fromCols (C_z * X) C_z`. -/
theorem schererCongruence_closedLoopAugC
    (C_z : Matrix n_z nₓ ℝ) {X Y S U : Matrix nₓ nₓ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hYX : Y * X + S * U = 1) :
    closedLoopAugC C_z * closedLoopAugX X Y S U * schererCongruenceMat Y S =
      fromCols (C_z * X) C_z := by
  rw [Matrix.mul_assoc, closedLoopAugX_mul_schererCongruenceMat hX hY hS hYX,
    closedLoopAugC_apply, fromCols_mul_fromBlocks]
  simp

/-- **Controller reconstruction 3-matrix factorization**:
`fromBlocks A_c B_c C_c 0` equals the 3-matrix block product
`fromBlocks S⁻¹ (-S⁻¹ * Y * B) 0 1 * fromBlocks (Q - Y * A * X) F L 0 *
  fromBlocks U⁻¹ 0 (-C * X * U⁻¹) 1`. -/
theorem fromBlocks_controller_eq_mul_mul [Fintype nᵤ] [Fintype n_y]
    [DecidableEq nᵤ] [DecidableEq n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ) :
    fromBlocks (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
      (S⁻¹ * F) (L * U⁻¹) 0 =
      fromBlocks S⁻¹ (-S⁻¹ * Y * B) 0 1 *
        fromBlocks (Q - Y * A * X) F L 0 *
        fromBlocks U⁻¹ 0 (-C * X * U⁻¹) 1 := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg]
  congr 1
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp

end CongruenceAlgebra

section ControllerLMI

/-- Linearized Scherer–Gahinet–Chilali closed-loop covariance LMI block matrix in nested
`fromBlocks` form. -/
def closedLoopGainLMI [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix nᵤ nᵤ ℝ) (Γ_w Γ_v : Matrix n_y n_y ℝ) :
    Matrix (((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)))
      (((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y))) ℝ :=
  let X_hat := fromBlocks X 1 1 Y
  let A_hat := fromBlocks (A * X + B * L) A Q (Y * A + F * C)
  let B_hat := fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F)
  fromBlocks (fromBlocks X_hat A_hat A_hatᵀ X_hat) (fromRows B_hat 0) (fromCols B_hatᵀ 0)
    (closedLoopNoiseCov W⁻¹ V⁻¹ Γ_w⁻¹ Γ_v⁻¹)

/-- Definitional unfolding of `Dynamics.closedLoopGainLMI`. -/
theorem closedLoopGainLMI_def [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix nᵤ nᵤ ℝ) (Γ_w Γ_v : Matrix n_y n_y ℝ) :
    closedLoopGainLMI A B C D X Y Q F L W V Γ_w Γ_v =
      let X_hat := fromBlocks X 1 1 Y
      let A_hat := fromBlocks (A * X + B * L) A Q (Y * A + F * C)
      let B_hat := fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F)
      fromBlocks (fromBlocks X_hat A_hat A_hatᵀ X_hat) (fromRows B_hat 0) (fromCols B_hatᵀ 0)
        (closedLoopNoiseCov W⁻¹ V⁻¹ Γ_w⁻¹ Γ_v⁻¹) := rfl

/-- Block evaluation of `Dynamics.closedLoopGainLMI`. -/
@[simp, grind =]
theorem closedLoopGainLMI_apply [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix nᵤ nᵤ ℝ) (Γ_w Γ_v : Matrix n_y n_y ℝ) :
    closedLoopGainLMI A B C D X Y Q F L W V Γ_w Γ_v =
      let X_hat := fromBlocks X 1 1 Y
      let A_hat := fromBlocks (A * X + B * L) A Q (Y * A + F * C)
      let B_hat := fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F)
      fromBlocks (fromBlocks X_hat A_hat A_hatᵀ X_hat) (fromRows B_hat 0) (fromCols B_hatᵀ 0)
        (closedLoopNoiseCov W⁻¹ V⁻¹ Γ_w⁻¹ Γ_v⁻¹) := rfl

/-- Linearized Scherer–Gahinet–Chilali closed-loop regulated output covariance LMI block
matrix `fromBlocks Z_bar (fromCols (C_z * X) C_z) (fromRows (X * C_zᵀ) C_zᵀ)
  (fromBlocks X 1 1 Y)`. -/
def closedLoopPerfLMI [Fintype nₓ] [DecidableEq nₓ]
    (Z_bar : Matrix n_z n_z ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y : Matrix nₓ nₓ ℝ) : Matrix (n_z ⊕ (nₓ ⊕ nₓ)) (n_z ⊕ (nₓ ⊕ nₓ)) ℝ :=
  fromBlocks Z_bar (fromCols (C_z * X) C_z) (fromRows (X * C_zᵀ) C_zᵀ) (fromBlocks X 1 1 Y)

/-- Definitional unfolding of `Dynamics.closedLoopPerfLMI`. -/
theorem closedLoopPerfLMI_def [Fintype nₓ] [DecidableEq nₓ]
    (Z_bar : Matrix n_z n_z ℝ) (C_z : Matrix n_z nₓ ℝ) (X Y : Matrix nₓ nₓ ℝ) :
    closedLoopPerfLMI Z_bar C_z X Y =
      fromBlocks Z_bar (fromCols (C_z * X) C_z) (fromRows (X * C_zᵀ) C_zᵀ)
        (fromBlocks X 1 1 Y) := rfl

/-- Block evaluation of `Dynamics.closedLoopPerfLMI`. -/
@[simp, grind =]
theorem closedLoopPerfLMI_apply [Fintype nₓ] [DecidableEq nₓ]
    (Z_bar : Matrix n_z n_z ℝ) (C_z : Matrix n_z nₓ ℝ) (X Y : Matrix nₓ nₓ ℝ) :
    closedLoopPerfLMI Z_bar C_z X Y =
      fromBlocks Z_bar (fromCols (C_z * X) C_z) (fromRows (X * C_zᵀ) C_zᵀ)
        (fromBlocks X 1 1 Y) := rfl

private lemma inv_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : IsUnit A) (hD : IsUnit D) :
    (fromBlocks A (0 : Matrix m n ℝ) 0 D)⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ := by
  cases hA.nonempty_invertible
  cases hD.nonempty_invertible
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply]
  simp [Matrix.mul_inv_of_invertible]

private lemma inv_closedLoopNoiseCov [Fintype n_w] [Fintype nᵤ] [Fintype n_y]
    [DecidableEq n_w] [DecidableEq nᵤ] [DecidableEq n_y]
    {W : Matrix n_w n_w ℝ} {V : Matrix nᵤ nᵤ ℝ} {Γ_w Γ_v : Matrix n_y n_y ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef) :
    (closedLoopNoiseCov W V Γ_w Γ_v)⁻¹ = closedLoopNoiseCov W⁻¹ V⁻¹ Γ_w⁻¹ Γ_v⁻¹ := by
  rw [closedLoopNoiseCov_apply, closedLoopNoiseCov_apply,
    inv_fromBlocks_diag (posDef_fromBlocks_zero₁₂_zero₂₁_iff.mpr ⟨hW, hV⟩).isUnit
      (posDef_fromBlocks_zero₁₂_zero₂₁_iff.mpr ⟨hΓw, hΓv⟩).isUnit,
    inv_fromBlocks_diag hW.isUnit hV.isUnit, inv_fromBlocks_diag hΓw.isUnit hΓv.isUnit]

private lemma inv_closedLoopNoiseCov_inv [Fintype n_w] [Fintype nᵤ] [Fintype n_y]
    [DecidableEq n_w] [DecidableEq nᵤ] [DecidableEq n_y]
    {W : Matrix n_w n_w ℝ} {V : Matrix nᵤ nᵤ ℝ} {Γ_w Γ_v : Matrix n_y n_y ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef) :
    (closedLoopNoiseCov W⁻¹ V⁻¹ Γ_w⁻¹ Γ_v⁻¹)⁻¹ = closedLoopNoiseCov W V Γ_w Γ_v := by
  have hpos := posDef_closedLoopNoiseCov hW hV hΓw hΓv
  cases hpos.isUnit.nonempty_invertible
  rw [← inv_closedLoopNoiseCov hW hV hΓw hΓv, Matrix.inv_inv_of_invertible]

private lemma schererCongruence_lyapunov_sub_eq
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [DecidableEq nₓ]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (W_cl : Matrix ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hU : IsUnit U)
    (hYX : Y * X + S * U = 1) (hX_hat : (fromBlocks X 1 1 Y).PosDef) :
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let X_cl := closedLoopAugX X Y S U
    let A_cl := closedLoopAugA A B C A_c B_c C_c
    let B_cl := closedLoopAugB D B B_c
    let X_hat := fromBlocks X 1 1 Y
    let A_hat := fromBlocks (A * X + B * L) A Q (Y * A + F * C)
    let B_hat := fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F)
    X_hat - B_hat * W_cl * B_hatᵀ - A_hat * X_hat⁻¹ * A_hatᵀ =
      (schererCongruenceMat Y S)ᵀ * (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ) *
        schererCongruenceMat Y S := by
  intro B_c C_c A_c X_cl A_cl B_cl X_hat A_hat B_hat
  let Pi1 := schererCongruenceMat Y S
  have hPi1 : IsUnit Pi1 := (isUnit_schererCongruenceMat_iff Y S).mpr hS
  have hX_cl : X_cl.PosDef := (posDef_closedLoopAugX_iff hX hY hS hYX).mpr hX_hat
  have hX_symm : X_cl.IsSymm := isSymm_closedLoopAugX hX hY hS hYX
  have hXhat_eq : X_hat = Pi1ᵀ * X_cl * Pi1 :=
    (schererCongruence_closedLoopAugX hX hY hS hYX).symm
  have hAhat_eq : A_hat = Pi1ᵀ * A_cl * X_cl * Pi1 :=
    (schererCongruence_closedLoopAugA A B C X Y S U Q F L hX hY hS hU hYX).symm
  have hBhat_eq : B_hat = Pi1ᵀ * B_cl :=
    (schererCongruence_closedLoopAugB D B Y S F hY hS).symm
  cases hPi1.nonempty_invertible
  cases hX_cl.isUnit.nonempty_invertible
  cases (by simpa using hPi1 : IsUnit Pi1ᵀ).nonempty_invertible
  have hXhat_inv : X_hat⁻¹ = Pi1⁻¹ * X_cl⁻¹ * (Pi1ᵀ)⁻¹ := by
    rw [hXhat_eq]
    refine Matrix.inv_eq_right_inv ?_
    calc (Pi1ᵀ * X_cl * Pi1) * (Pi1⁻¹ * X_cl⁻¹ * (Pi1ᵀ)⁻¹)
        = Pi1ᵀ * X_cl * (Pi1 * Pi1⁻¹) * X_cl⁻¹ * (Pi1ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Pi1ᵀ * (X_cl * X_cl⁻¹) * (Pi1ᵀ)⁻¹ := by
          rw [Matrix.mul_inv_of_invertible Pi1, Matrix.mul_one, Matrix.mul_assoc Pi1ᵀ X_cl X_cl⁻¹]
      _ = Pi1ᵀ * (Pi1ᵀ)⁻¹ := by rw [Matrix.mul_inv_of_invertible X_cl, Matrix.mul_one]
      _ = 1 := Matrix.mul_inv_of_invertible Pi1ᵀ
  have hA_term : A_hat * X_hat⁻¹ * A_hatᵀ = Pi1ᵀ * (A_cl * X_cl * A_clᵀ) * Pi1 := by
    rw [hAhat_eq, hXhat_inv]
    have hAtr : (Pi1ᵀ * A_cl * X_cl * Pi1)ᵀ = Pi1ᵀ * X_cl * A_clᵀ * Pi1 := by
      simp [transpose_mul, hX_symm.eq, Matrix.mul_assoc]
    rw [hAtr]
    calc (Pi1ᵀ * A_cl * X_cl * Pi1) * (Pi1⁻¹ * X_cl⁻¹ * (Pi1ᵀ)⁻¹) *
          (Pi1ᵀ * X_cl * A_clᵀ * Pi1)
        = Pi1ᵀ * A_cl * X_cl * (Pi1 * Pi1⁻¹) * X_cl⁻¹ * ((Pi1ᵀ)⁻¹ * Pi1ᵀ) *
            X_cl * A_clᵀ * Pi1 := by simp only [Matrix.mul_assoc]
      _ = Pi1ᵀ * A_cl * (X_cl * X_cl⁻¹) * X_cl * A_clᵀ * Pi1 := by
          rw [Matrix.mul_inv_of_invertible Pi1, Matrix.inv_mul_of_invertible Pi1ᵀ]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Pi1ᵀ * (A_cl * X_cl * A_clᵀ) * Pi1 := by
          rw [Matrix.mul_inv_of_invertible X_cl]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hB_term : B_hat * W_cl * B_hatᵀ = Pi1ᵀ * (B_cl * W_cl * B_clᵀ) * Pi1 := by
    rw [hBhat_eq, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hA_term, hB_term, hXhat_eq]
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- **Scherer–Gahinet–Chilali closed-loop covariance LMI equivalence**: under the controller
reconstruction `B_c = S⁻¹ * F`, `C_c = L * U⁻¹`,
`A_c = S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹`, positive definiteness of
`closedLoopGainLMI` is equivalent to the closed-loop discrete-time Lyapunov covariance
inequality `(X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧ X_cl.PosDef`. -/
theorem closedLoopGainLMI_posDef_iff_lyapunov
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (X Y S U Q : Matrix nₓ nₓ ℝ)
    (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix nᵤ nᵤ ℝ)
    (Γ_w : Matrix n_y n_y ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1) :
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let X_cl := closedLoopAugX X Y S U
    let A_cl := closedLoopAugA A B C A_c B_c C_c
    let B_cl := closedLoopAugB D B B_c
    let W_cl := closedLoopNoiseCov W V Γ_w Γ_v
    (closedLoopGainLMI A B C D X Y Q F L W V Γ_w Γ_v).PosDef ↔
      (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧ X_cl.PosDef := by
  intro B_c C_c A_c X_cl A_cl B_cl W_cl
  let X_hat := fromBlocks X 1 1 Y
  let A_hat := fromBlocks (A * X + B * L) A Q (Y * A + F * C)
  let B_hat := fromBlocks (fromCols D B) 0 (fromCols (Y * D) (Y * B)) (fromCols F F)
  let W_cl_inv := closedLoopNoiseCov W⁻¹ V⁻¹ Γ_w⁻¹ Γ_v⁻¹
  have hW_inv_pos : W_cl_inv.PosDef :=
    posDef_closedLoopNoiseCov hW.inv hV.inv hΓw.inv hΓv.inv
  have hW_inv_eq : W_cl_inv⁻¹ = W_cl := inv_closedLoopNoiseCov_inv hW hV hΓw hΓv
  have htr_B : (fromCols B_hatᵀ (0 : Matrix ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) (nₓ ⊕ nₓ) ℝ)) =
      (fromRows B_hat (0 : Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ))ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, transpose_zero]
  have hstep1 :
      (closedLoopGainLMI A B C D X Y Q F L W V Γ_w Γ_v).PosDef ↔
        (fromBlocks (X_hat - B_hat * W_cl * B_hatᵀ) A_hat A_hatᵀ X_hat).PosDef := by
    cases hW_inv_pos.isUnit.nonempty_invertible
    rw [closedLoopGainLMI_apply]
    dsimp only
    rw [htr_B, posDef_fromBlocks₂₂_iff _ _ hW_inv_pos, hW_inv_eq,
      conjTranspose_eq_transpose_of_trivial]
    have hprod : (fromRows B_hat (0 : Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ)) *
        W_cl * (fromRows B_hat (0 : Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ))ᵀ =
        fromBlocks (B_hat * W_cl * B_hatᵀ) 0 0 0 := by
      rw [transpose_fromRows, transpose_zero, fromRows_mul, fromRows_mul_fromCols]
      simp [Matrix.mul_assoc]
    rw [hprod, show fromBlocks X_hat A_hat A_hatᵀ X_hat -
        fromBlocks (B_hat * W_cl * B_hatᵀ) 0 0 0 =
        fromBlocks (X_hat - B_hat * W_cl * B_hatᵀ) A_hat A_hatᵀ X_hat by
      ext (i | i) (j | j) <;> simp]
  have hX_iff : X_cl.PosDef ↔ X_hat.PosDef := posDef_closedLoopAugX_iff hX hY hS hYX
  have hPi1 : IsUnit (schererCongruenceMat Y S) :=
    (isUnit_schererCongruenceMat_iff Y S).mpr hS
  rw [hstep1, hX_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hlyap, hX_hat⟩ ↦ ?_⟩
  · have hX_hat : X_hat.PosDef := by
      have hsub := h.submatrix (@Sum.inr_injective (nₓ ⊕ nₓ) (nₓ ⊕ nₓ))
      have heq : (fromBlocks (X_hat - B_hat * W_cl * B_hatᵀ) A_hat A_hatᵀ X_hat).submatrix
          Sum.inr Sum.inr = X_hat := by ext i j; simp
      rwa [heq] at hsub
    cases hX_hat.isUnit.nonempty_invertible
    rw [← conjTranspose_eq_transpose_of_trivial (A := A_hat),
      posDef_fromBlocks₂₂_iff _ A_hat hX_hat, conjTranspose_eq_transpose_of_trivial,
      schererCongruence_lyapunov_sub_eq A B C D X Y S U Q F L W_cl hX hY hS hU hYX hX_hat] at h
    exact ⟨(hPi1.posDef_star_left_conjugate_iff).mp (by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h), hX_hat⟩
  · cases hX_hat.isUnit.nonempty_invertible
    rw [← conjTranspose_eq_transpose_of_trivial (A := A_hat),
      posDef_fromBlocks₂₂_iff _ A_hat hX_hat, conjTranspose_eq_transpose_of_trivial,
      schererCongruence_lyapunov_sub_eq A B C D X Y S U Q F L W_cl hX hY hS hU hYX hX_hat]
    exact (hPi1.posDef_star_left_conjugate_iff).mpr (by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hlyap)

private lemma closedLoopPerfLMI_schur_eq [Fintype nₓ] [DecidableEq nₓ]
    (C_z : Matrix n_z nₓ ℝ) (X Y : Matrix nₓ nₓ ℝ) (hX_hat : (fromBlocks X 1 1 Y).PosDef) :
    (fromCols (C_z * X) C_z) * (fromBlocks X 1 1 Y)⁻¹ * (fromCols (C_z * X) C_z)ᵀ =
      C_z * X * C_zᵀ := by
  let X_hat := fromBlocks X 1 1 Y
  have hC_eq : fromCols (C_z * X) C_z = closedLoopAugC C_z * X_hat := by
    rw [closedLoopAugC_apply]
    dsimp [X_hat]
    rw [fromCols_mul_fromBlocks]
    simp
  have hX_symm : X_hatᵀ = X_hat := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hX_hat.isHermitian.eq
  cases hX_hat.isUnit.nonempty_invertible
  rw [hC_eq, transpose_mul, hX_symm]
  calc (closedLoopAugC C_z * X_hat) * X_hat⁻¹ * (X_hat * (closedLoopAugC C_z)ᵀ)
      = closedLoopAugC C_z * (X_hat * X_hat⁻¹) * X_hat * (closedLoopAugC C_z)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = closedLoopAugC C_z * X_hat * (closedLoopAugC C_z)ᵀ := by
        rw [Matrix.mul_inv_of_invertible X_hat, Matrix.mul_one]
    _ = C_z * X * C_zᵀ := by
        rw [closedLoopAugC_apply, transpose_fromCols, transpose_zero]
        dsimp [X_hat]
        rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
        simp

/-- Standalone Schur-complement equivalence for `Dynamics.closedLoopPerfLMI`: for symmetric `X`,
`closedLoopPerfLMI Z_bar C_z X Y` is positive definite iff `Z_bar - C_z * X * C_zᵀ` and
`fromBlocks X 1 1 Y` are both positive definite. -/
theorem closedLoopPerfLMI_posDef_iff_sub_and_fromBlocks
    [Fintype nₓ] [Finite n_z] [DecidableEq nₓ]
    (Z_bar : Matrix n_z n_z ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y : Matrix nₓ nₓ ℝ) (hX : X.IsSymm) :
    (closedLoopPerfLMI Z_bar C_z X Y).PosDef ↔
      (Z_bar - C_z * X * C_zᵀ).PosDef ∧ (fromBlocks X 1 1 Y).PosDef := by
  cases nonempty_fintype n_z
  classical
  let X_hat := fromBlocks X 1 1 Y
  let C_hat := fromCols (C_z * X) C_z
  have htr : fromRows (X * C_zᵀ) C_zᵀ = C_hatᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, transpose_mul, hX.eq]
  rw [closedLoopPerfLMI_apply, htr]
  refine ⟨fun h ↦ ?_, fun ⟨hsub, hX_hat⟩ ↦ ?_⟩
  · have hX_hat : X_hat.PosDef := by
      have hsubm := h.submatrix
        (Sum.inr_injective : Function.Injective (Sum.inr : nₓ ⊕ nₓ → n_z ⊕ (nₓ ⊕ nₓ)))
      have heq : (fromBlocks Z_bar C_hat C_hatᴴ X_hat).submatrix Sum.inr Sum.inr = X_hat := by
        ext i j; simp
      rwa [heq] at hsubm
    cases hX_hat.isUnit.nonempty_invertible
    rw [posDef_fromBlocks₂₂_iff Z_bar C_hat hX_hat, conjTranspose_eq_transpose_of_trivial,
      closedLoopPerfLMI_schur_eq C_z X Y hX_hat] at h
    exact ⟨h, hX_hat⟩
  · cases hX_hat.isUnit.nonempty_invertible
    rw [posDef_fromBlocks₂₂_iff Z_bar C_hat hX_hat, conjTranspose_eq_transpose_of_trivial,
      closedLoopPerfLMI_schur_eq C_z X Y hX_hat]
    exact hsub

/-- **Scherer–Gahinet–Chilali closed-loop performance LMI equivalence**: for positive definite
`X_cl = closedLoopAugX X Y S U`, `(closedLoopPerfLMI Z_bar C_z X Y).PosDef` holds if and only
if `(Z_bar - closedLoopAugC C_z * X_cl * (closedLoopAugC C_z)ᵀ).PosDef`. -/
theorem closedLoopPerfLMI_posDef_iff
    [Fintype nₓ] [Finite n_z] [DecidableEq nₓ]
    (Z_bar : Matrix n_z n_z ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y S U : Matrix nₓ nₓ ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hS : IsUnit S) (hYX : Y * X + S * U = 1)
    (hX_cl : (closedLoopAugX X Y S U).PosDef) :
    (closedLoopPerfLMI Z_bar C_z X Y).PosDef ↔
      (Z_bar - closedLoopAugC C_z * closedLoopAugX X Y S U * (closedLoopAugC C_z)ᵀ).PosDef := by
  have hX_hat : (fromBlocks X 1 1 Y).PosDef :=
    (posDef_closedLoopAugX_iff hX hY hS hYX).mp hX_cl
  have hC_prod : closedLoopAugC C_z * closedLoopAugX X Y S U * (closedLoopAugC C_z)ᵀ =
      C_z * X * C_zᵀ := by
    rw [closedLoopAugC_apply, closedLoopAugX_apply, transpose_fromCols, transpose_zero,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp
  rw [closedLoopPerfLMI_posDef_iff_sub_and_fromBlocks Z_bar C_z X Y hX, hC_prod]
  exact and_iff_left hX_hat

/-- **Closed-loop discrete-time Schur stability from covariance Lyapunov inequality**: if
`X_cl.PosDef`, `W_cl.PosSemidef`, and `(X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef`,
then `A_cl.IsSchurStable`. -/
theorem isSchurStable_closedLoopAugA_of_lyapunov {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A_cl : Matrix ι ι ℝ} {B_cl : Matrix ι κ ℝ}
    {X_cl : Matrix ι ι ℝ} {W_cl : Matrix κ κ ℝ}
    (hX : X_cl.PosDef) (hW : W_cl.PosSemidef)
    (hLMI : (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef) :
    A_cl.IsSchurStable := by
  have hBWB : (B_cl * W_cl * B_clᵀ).PosSemidef := by
    have hmul := hW.conjTranspose_mul_mul_same B_clᴴ
    simpa [conjTranspose_eq_transpose_of_trivial] using hmul
  have hQ : (X_cl - A_cl * X_cl * A_clᵀ).PosDef := by
    have hadd : X_cl - A_cl * X_cl * A_clᵀ =
        (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ) + B_cl * W_cl * B_clᵀ := by
      abel
    rw [hadd]
    exact hLMI.add_posSemidef hBWB
  have hstein : steinLinearMap A_clᵀ X_cl = X_cl - A_cl * X_cl * A_clᵀ := by
    rw [steinLinearMap_apply, transpose_transpose]
  exact isSchurStable_transpose_iff.mp
    (isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨X_cl, _, hX, hQ, hstein⟩)

end ControllerLMI

end SchererCongruence

/-! ### Luenberger Observer Error Covariance LMI Equivalence -/

section ObserverLMI

variable {nₓ n_y n_w : Type*}

/-- Luenberger observer estimation-error noise matrix `[M_noise, -B_hat]` mapping process and
measurement disturbances `(w_k, v_k)` into the state estimation error dynamics. -/
def observerNoiseMat (M_noise : Matrix nₓ n_w ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    Matrix nₓ (n_w ⊕ n_y) ℝ :=
  fromCols M_noise (-B_hat)

/-- Definitional unfolding of `Dynamics.observerNoiseMat`. -/
theorem observerNoiseMat_def (M_noise : Matrix nₓ n_w ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    observerNoiseMat M_noise B_hat = fromCols M_noise (-B_hat) := rfl

/-- Block evaluation of `Dynamics.observerNoiseMat`. -/
@[simp, grind =]
theorem observerNoiseMat_apply (M_noise : Matrix nₓ n_w ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    observerNoiseMat M_noise B_hat = fromCols M_noise (-B_hat) := rfl

/-- Linearized Luenberger observer error covariance LMI block matrix in nested `fromBlocks`
form with `Z_hat = Y_hat * B_hat` and block inverse noise covariance `W_inv`. -/
def observerLMI [Fintype nₓ] [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (M_noise : Matrix nₓ n_w ℝ) (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W_inv : Matrix (n_w ⊕ n_y) (n_w ⊕ n_y) ℝ) :
    Matrix ((nₓ ⊕ nₓ) ⊕ (n_w ⊕ n_y)) ((nₓ ⊕ nₓ) ⊕ (n_w ⊕ n_y)) ℝ :=
  let B₁₃ := fromCols (Y_hat * M_noise) (-Z_hat)
  fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
    (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) W_inv

/-- Definitional unfolding of `Dynamics.observerLMI`. -/
theorem observerLMI_def [Fintype nₓ] [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (M_noise : Matrix nₓ n_w ℝ) (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W_inv : Matrix (n_w ⊕ n_y) (n_w ⊕ n_y) ℝ) :
    observerLMI A C M_noise Y_hat Z_hat W_inv =
      let B₁₃ := fromCols (Y_hat * M_noise) (-Z_hat)
      fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
        (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) W_inv := rfl

/-- Block evaluation of `Dynamics.observerLMI`. -/
@[simp, grind =]
theorem observerLMI_apply [Fintype nₓ] [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (M_noise : Matrix nₓ n_w ℝ) (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W_inv : Matrix (n_w ⊕ n_y) (n_w ⊕ n_y) ℝ) :
    observerLMI A C M_noise Y_hat Z_hat W_inv =
      let B₁₃ := fromCols (Y_hat * M_noise) (-Z_hat)
      fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
        (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) W_inv := rfl

/-- **Luenberger observer error covariance LMI equivalence**: for positive definite `Y_hat` and
`W_inv` and observer gain parameterization `Z_hat = Y_hat * B_hat` (`B_hat = Y_hat⁻¹ * Z_hat`),
`(observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef` holds if and only if
`(E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ - B_hat_noise * W_inv⁻¹ * B_hat_noiseᵀ).PosDef`
where `E = Y_hat⁻¹` and `B_hat_noise = observerNoiseMat M_noise B_hat`. -/
theorem observerLMI_posDef_iff_lyapunov
    [Fintype nₓ] [Fintype n_y] [Fintype n_w] [DecidableEq nₓ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ) (M_noise : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (W_inv : Matrix (n_w ⊕ n_y) (n_w ⊕ n_y) ℝ)
    (hY : Y_hat.PosDef) (hW : W_inv.PosDef) (hZ : Z_hat = Y_hat * B_hat) :
    let E := Y_hat⁻¹
    let B_hat_noise := observerNoiseMat M_noise B_hat
    (observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef ↔
      (E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
        B_hat_noise * W_inv⁻¹ * B_hat_noiseᵀ).PosDef := by
  intro E B_hat_noise
  let B₁₂ := Y_hat * A - Z_hat * C
  let B₁₃ := fromCols (Y_hat * M_noise) (-Z_hat)
  have hY_symm : Y_hatᵀ = Y_hat := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hY.isHermitian.eq
  have hE_symm : Eᵀ = E := by
    simpa [E, conjTranspose_eq_transpose_of_trivial] using hY.inv.isHermitian.eq
  have hB₁₂_tr : Aᵀ * Y_hat - Cᵀ * Z_hatᵀ = B₁₂ᵀ := by
    simp [B₁₂, transpose_sub, transpose_mul, hY_symm]
  have hB₁₃_tr : (fromCols B₁₃ᵀ (0 : Matrix (n_w ⊕ n_y) nₓ ℝ)) =
      (fromRows B₁₃ (0 : Matrix nₓ (n_w ⊕ n_y) ℝ))ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, transpose_zero]
  have hstep1 :
      (observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef ↔
        (fromBlocks (Y_hat - B₁₃ * W_inv⁻¹ * B₁₃ᵀ) B₁₂ B₁₂ᵀ Y_hat).PosDef := by
    cases hW.isUnit.nonempty_invertible
    change (fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C)
      (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat) (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) W_inv).PosDef ↔ _
    rw [hB₁₂_tr, hB₁₃_tr, posDef_fromBlocks₂₂_iff _ _ hW, conjTranspose_eq_transpose_of_trivial]
    have hprod : (fromRows B₁₃ (0 : Matrix nₓ (n_w ⊕ n_y) ℝ)) * W_inv⁻¹ *
        (fromRows B₁₃ (0 : Matrix nₓ (n_w ⊕ n_y) ℝ))ᵀ =
        fromBlocks (B₁₃ * W_inv⁻¹ * B₁₃ᵀ) 0 0 0 := by
      rw [transpose_fromRows, transpose_zero, fromRows_mul, fromRows_mul_fromCols]
      simp [Matrix.mul_assoc]
    rw [hprod, show fromBlocks Y_hat (Y_hat * A - Z_hat * C) B₁₂ᵀ Y_hat -
        fromBlocks (B₁₃ * W_inv⁻¹ * B₁₃ᵀ) 0 0 0 =
        fromBlocks (Y_hat - B₁₃ * W_inv⁻¹ * B₁₃ᵀ) B₁₂ B₁₂ᵀ Y_hat by
      ext (i | i) (j | j) <;> simp [B₁₂]]
  cases hY.isUnit.nonempty_invertible
  rw [hstep1, ← conjTranspose_eq_transpose_of_trivial (A := B₁₂),
    posDef_fromBlocks₂₂_iff _ B₁₂ hY, conjTranspose_eq_transpose_of_trivial]
  have hconj := (hY.inv.isUnit.posDef_star_left_conjugate_iff
    (x := Y_hat - B₁₃ * W_inv⁻¹ * B₁₃ᵀ - B₁₂ * Y_hat⁻¹ * B₁₂ᵀ)).symm
  have hYinvY : Y_hat⁻¹ * Y_hat = 1 := Matrix.inv_mul_of_invertible Y_hat
  have hE_eq : Y_hat⁻¹ = E := rfl
  have hYinvB₁₂ : Y_hat⁻¹ * B₁₂ = A - B_hat * C := by
    dsimp [B₁₂]
    rw [hZ, Matrix.mul_sub, ← Matrix.mul_assoc, hYinvY, Matrix.one_mul,
      ← Matrix.mul_assoc Y_hat⁻¹ (Y_hat * B_hat) C,
      ← Matrix.mul_assoc Y_hat⁻¹ Y_hat B_hat, hYinvY, Matrix.one_mul]
  have hB₁₂trYinv : B₁₂ᵀ * Y_hat⁻¹ = (A - B_hat * C)ᵀ := by
    rw [hE_eq, ← hE_symm, ← transpose_mul, hYinvB₁₂]
  have hYinvB₁₃ : Y_hat⁻¹ * B₁₃ = B_hat_noise := by
    dsimp [B₁₃, B_hat_noise, observerNoiseMat]
    rw [hZ, Matrix.mul_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hYinvY, Matrix.one_mul, Matrix.one_mul]
  have hB₁₃trYinv : B₁₃ᵀ * Y_hat⁻¹ = B_hat_noiseᵀ := by
    rw [hE_eq, ← hE_symm, ← transpose_mul, hYinvB₁₃]
  have hident : star Y_hat⁻¹ * (Y_hat - B₁₃ * W_inv⁻¹ * B₁₃ᵀ - B₁₂ * Y_hat⁻¹ * B₁₂ᵀ) * Y_hat⁻¹ =
      E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ - B_hat_noise * W_inv⁻¹ * B_hat_noiseᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hE_symm]
    dsimp [E]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.inv_mul_of_invertible Y_hat, Matrix.one_mul,
      ← Matrix.mul_assoc Y_hat⁻¹ (B₁₃ * W_inv⁻¹) B₁₃ᵀ,
      ← Matrix.mul_assoc Y_hat⁻¹ B₁₃ W_inv⁻¹, hYinvB₁₃,
      Matrix.mul_assoc (B_hat_noise * W_inv⁻¹) B₁₃ᵀ Y_hat⁻¹, hB₁₃trYinv,
      ← Matrix.mul_assoc Y_hat⁻¹ (B₁₂ * Y_hat⁻¹) B₁₂ᵀ,
      ← Matrix.mul_assoc Y_hat⁻¹ B₁₂ Y_hat⁻¹, hYinvB₁₂,
      Matrix.mul_assoc ((A - B_hat * C) * Y_hat⁻¹) B₁₂ᵀ Y_hat⁻¹, hB₁₂trYinv]
    abel
  rwa [hident] at hconj

/-- **Observer error covariance upper-bound Schur complement equivalence**: for positive definite
`Y_hat`, `(fromBlocks E_bar 1 1 Y_hat).PosDef ↔ (E_bar - Y_hat⁻¹).PosDef`. -/
theorem observerErrorBoundLMI_posDef_iff [Fintype nₓ] [DecidableEq nₓ]
    (E_bar Y_hat : Matrix nₓ nₓ ℝ) (hY : Y_hat.PosDef) :
    (fromBlocks E_bar 1 1 Y_hat).PosDef ↔ (E_bar - Y_hat⁻¹).PosDef := by
  cases hY.isUnit.nonempty_invertible
  have h1 : (1 : Matrix nₓ nₓ ℝ) = (1 : Matrix nₓ nₓ ℝ)ᴴ := conjTranspose_one.symm
  nth_rw 2 [h1]
  rw [posDef_fromBlocks₂₂_iff E_bar 1 hY]
  simp

/-- **Observer estimation-error Schur stability**: if `Y_hat.PosDef`, `W_inv.PosDef`,
`Z_hat = Y_hat * B_hat`, and `(observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef`, then the
observer error matrix `A - B_hat * C` is Schur stable. -/
theorem isSchurStable_sub_mul_of_observerLMI
    [Fintype nₓ] [Fintype n_y] [Finite n_w] [DecidableEq nₓ]
    (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ) (M_noise : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (W_inv : Matrix (n_w ⊕ n_y) (n_w ⊕ n_y) ℝ)
    (hY : Y_hat.PosDef) (hW : W_inv.PosDef) (hZ : Z_hat = Y_hat * B_hat)
    (hLMI : (observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef) :
    (A - B_hat * C).IsSchurStable := by
  cases nonempty_fintype n_w
  classical
  have hlyap := (observerLMI_posDef_iff_lyapunov A C M_noise Y_hat Z_hat B_hat W_inv
    hY hW hZ).mp hLMI
  exact isSchurStable_closedLoopAugA_of_lyapunov hY.inv hW.inv.posSemidef hlyap

end ObserverLMI

/-! ### Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

private lemma posDef_fin_two_of_sylvester {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 = M 1 0) (ha : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1) :
    M.PosDef := by
  have h11 : 0 < M 1 1 := by nlinarith [sq_nonneg (M 0 1)]
  refine Matrix.IsSymm.posDef_of_card_le_two
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [h01]) (by simp)
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; nlinarith)

private lemma not_posDef_of_entry_zero_nonpos {ι : Type*}
    {M : Matrix ι ι ℝ} (i₀ : ι) (hi₀ : M i₀ i₀ ≤ 0) : ¬ M.PosDef := by
  intro hM
  have hdiag : 0 < M i₀ i₀ := hM.diag_pos
  linarith

private lemma doubleIntegrator_pow_zero_zero (k : ℕ) :
    ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]; simp

private lemma not_isSchurStable_doubleIntegrator :
    ¬ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable := by
  intro hstab
  rw [isSchurStable_iff] at hstab
  have h00 : Filter.Tendsto (fun k : ℕ ↦
      ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 0) Filter.atTop (nhds 0) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hstab) 0)) 0
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds :
    Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1))
    (h00.congr doubleIntegrator_pow_zero_zero))

/-- **Nontrivial `Fin 2` joint LMI feasibility witness**: for the open-loop unstable discrete
double-integrator plant `A = ![![1, 1], ![0, 1]]` (`¬ A.IsSchurStable`), there exist symmetric
positive-definite covariance variables `(X, Y, Z_bar, E_bar, Y_hat)`, strictly positive-definite
noise covariances `(W, V, Γ_w, Γ_v, W_inv)`, and linearized gains `(Q, F, L, Z_hat)` jointly
satisfying `closedLoopGainLMI`, `closedLoopPerfLMI`, `observerLMI`, and
`fromBlocks E_bar 1 1 Y_hat`, with both the reconstructed closed-loop state matrix and the observer
error matrix Schur stable. -/
theorem exists_closedLoopAndObserverLMI_fin_two :
    ∃ (A B C D C_z M_noise : Matrix (Fin 2) (Fin 2) ℝ)
      (X Y S U Q F L Z_bar : Matrix (Fin 2) (Fin 2) ℝ)
      (W V Γ_w Γ_v : Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat Z_hat E_bar : Matrix (Fin 2) (Fin 2) ℝ)
      (W_inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      ¬ A.IsSchurStable ∧ X.IsSymm ∧ Y.IsSymm ∧
      W.PosDef ∧ V.PosDef ∧ Γ_w.PosDef ∧ Γ_v.PosDef ∧
      IsUnit S ∧ IsUnit U ∧ Y * X + S * U = 1 ∧ Y_hat.PosDef ∧ W_inv.PosDef ∧
      (closedLoopGainLMI A B C D X Y Q F L W V Γ_w Γ_v).PosDef ∧
      (closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef ∧
      (fromBlocks E_bar 1 1 Y_hat).PosDef ∧
      (closedLoopAugA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹)).IsSchurStable ∧
      (A - (Y_hat⁻¹ * Z_hat) * C).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X := (4 : ℝ) • I2; let U := (-(15 / 4 : ℝ)) • I2; let F := (-4 : ℝ) • A
  let Z_bar := (5 : ℝ) • I2; let W := (1 / 16 : ℝ) • I2; let Γ_w := (1 / 64 : ℝ) • I2
  let Z_hat := (4 : ℝ) • A
  let W_inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := (16 : ℝ) • 1
  have hX_symm : X.IsSymm := by simp [X, I2, IsSymm]
  have hW_pos : W.PosDef := PosDef.one.smul (by norm_num)
  have hΓw_pos : Γ_w.PosDef := PosDef.one.smul (by norm_num)
  have hX_pos : X.PosDef := PosDef.one.smul (by norm_num)
  have hU_pos : ((15 / 4 : ℝ) • I2).PosDef := PosDef.one.smul (by norm_num)
  have hU_unit : IsUnit U := by
    rw [show U = -((15 / 4 : ℝ) • I2) by simp [U, neg_smul]]; exact hU_pos.isUnit.neg
  have hXX : X * X + X * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, U, I2] <;> norm_num
  have hWinv_pos : W_inv.PosDef := PosDef.one.smul (by norm_num)
  have hXinv_eq : X⁻¹ = (1 / 4 : ℝ) • I2 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, I2]
  have hX_hat : (fromBlocks X 1 1 X).PosDef := by
    cases hX_pos.isUnit.nonempty_invertible
    nth_rw 2 [← conjTranspose_one (α := ℝ) (n := Fin 2)]
    rw [posDef_fromBlocks₂₂_iff X 1 hX_pos, hXinv_eq, show X - 1 * ((1 / 4 : ℝ) • I2) * 1ᴴ =
      (15 / 4 : ℝ) • I2 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, I2]; all_goals norm_num]
    exact hU_pos
  have hgain_iff := closedLoopGainLMI_posDef_iff_lyapunov A I2 I2 I2 X X X U 0 F F W W Γ_w Γ_w
    hX_symm hX_symm hW_pos hW_pos hΓw_pos hΓw_pos hX_pos.isUnit hU_unit hXX
  dsimp only at hgain_iff
  have hgain : (closedLoopGainLMI A I2 I2 I2 X X 0 F F W W Γ_w Γ_w).PosDef := by
    rw [hgain_iff]
    let X_hat := fromBlocks X 1 1 X
    let A_hat := fromBlocks (A * X + I2 * F) A (0 : Matrix (Fin 2) (Fin 2) ℝ) (X * A + F * I2)
    let B_hat := fromBlocks (fromCols I2 I2) 0 (fromCols (X * I2) (X * I2)) (fromCols F F)
    let W_cl := closedLoopNoiseCov W W Γ_w Γ_w
    have hX_cl : (closedLoopAugX X X X U).PosDef :=
      (posDef_closedLoopAugX_iff hX_symm hX_symm hX_pos.isUnit hXX).mpr hX_hat
    refine ⟨?_, hX_cl⟩
    have hPi1 : IsUnit (schererCongruenceMat X X) :=
      (isUnit_schererCongruenceMat_iff X X).mpr hX_pos.isUnit
    rw [← hPi1.posDef_star_left_conjugate_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,
      ← schererCongruence_lyapunov_sub_eq A I2 I2 I2 X X X U 0 F F W_cl
        hX_symm hX_symm hX_pos.isUnit hU_unit hXX hX_hat]
    have hAAt : A * Aᵀ = (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [A]
      norm_num
    have hAterm : A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks ((4 / 15 : ℝ) • (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 0 := by
      have hAhat' : A_hat = fromBlocks 0 A 0 0 := by
        simp only [A_hat]; congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [A, X, F, I2]
      rw [hAhat', show X_hat⁻¹ = fromBlocks ((4 / 15 : ℝ) • I2) ((-(1 / 15 : ℝ)) • I2)
          ((-(1 / 15 : ℝ)) • I2) ((4 / 15 : ℝ) • I2) by
        refine Matrix.inv_eq_right_inv ?_; rw [fromBlocks_multiply]
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X, I2] <;> norm_num,
        fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add,
        Matrix.mul_smul, Matrix.smul_mul]
      dsimp [I2]; rw [Matrix.mul_one, hAAt]; rfl
    have hBterm : B_hat * W_cl * B_hatᵀ =
        fromBlocks ((1 / 8 : ℝ) • I2) ((1 / 2 : ℝ) • I2) ((1 / 2 : ℝ) • I2)
          ((2 : ℝ) • I2 + (1 / 2 : ℝ) • (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [show B_hat * W_cl = fromBlocks (fromCols ((1 / 16 : ℝ) • I2) ((1 / 16 : ℝ) • I2)) 0
          (fromCols ((1 / 4 : ℝ) • I2) ((1 / 4 : ℝ) • I2))
          (fromCols ((-(1 / 16 : ℝ)) • A) ((-(1 / 16 : ℝ)) • A)) by
        rw [show W_cl = closedLoopNoiseCov W W Γ_w Γ_w from rfl, closedLoopNoiseCov_apply]
        dsimp [B_hat]; rw [fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromCols_mul_fromBlocks,
          Matrix.mul_smul, Matrix.smul_mul, W, X, F, Γ_w]
        congr 1 <;> ext i (j | j) <;> simp [I2] <;> ring]
      dsimp [B_hat]
      rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, transpose_fromCols,
        fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, X, F, hAAt]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [I2] <;> norm_num
    rw [show X_hat - B_hat * W_cl * B_hatᵀ - A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks ((31 / 8 : ℝ) • I2 - (4 / 15 : ℝ) • !![2, 1; 1, 1])
          ((1 / 2 : ℝ) • I2) ((1 / 2 : ℝ) • I2)
          ((2 : ℝ) • I2 - (1 / 2 : ℝ) • !![2, 1; 1, 1]) by
      rw [hBterm, hAterm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X_hat, X, I2] <;> norm_num]
    let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • I2 - (1 / 2 : ℝ) • !![2, 1; 1, 1]
    have hM₂₂ : M₂₂.PosDef := by
      refine posDef_fin_two_of_sylvester (by simp [M₂₂, I2])
        (by simp [M₂₂, I2]) (by simp [M₂₂, I2]; norm_num)
    cases hM₂₂.isUnit.nonempty_invertible
    have h12 : ((1 / 2 : ℝ) • I2)ᴴ = (1 / 2 : ℝ) • I2 := by
      simp [conjTranspose_eq_transpose_of_trivial, I2]
    nth_rw 2 [← h12]; rw [posDef_fromBlocks₂₂_iff _ ((1 / 2 : ℝ) • I2) hM₂₂]
    rw [h12, show M₂₂⁻¹ = !![6 / 5, 2 / 5; 2 / 5, 4 / 5] by
        refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
          rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [M₂₂, I2]; all_goals norm_num,
      show (31 / 8 : ℝ) • I2 - (4 / 15 : ℝ) • (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) -
          ((1 / 2 : ℝ) • I2) * !![6 / 5, 2 / 5; 2 / 5, 4 / 5] * ((1 / 2 : ℝ) • I2) =
          !![73 / 24, -(11 / 30); -(11 / 30), 409 / 120] by
        ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.sub_apply, Matrix.sub_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
          simp [I2] <;> norm_num]
    refine posDef_fin_two_of_sylvester (by norm_num) (by norm_num) (by norm_num)
  have hperf : (closedLoopPerfLMI Z_bar I2 X X).PosDef := by
    rw [closedLoopPerfLMI_posDef_iff_sub_and_fromBlocks Z_bar I2 X X hX_symm]
    refine ⟨?_, hX_hat⟩
    rw [show Z_bar - I2 * X * I2ᵀ = I2 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z_bar, X, I2] <;> norm_num]
    exact PosDef.one
  have hobs : (observerLMI A I2 I2 X Z_hat W_inv).PosDef := by
    have hobs_iff := observerLMI_posDef_iff_lyapunov A I2 I2 X Z_hat A W_inv
      hX_pos hWinv_pos (by simp [Z_hat, X, I2])
    dsimp only at hobs_iff; rw [hobs_iff, hXinv_eq]
    have hnoise : observerNoiseMat I2 A * (observerNoiseMat I2 A)ᵀ =
        (!![3, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] <;>
        simp [observerNoiseMat, A, I2]; all_goals norm_num
    rw [show W_inv⁻¹ = (1 / 16 : ℝ) • 1 by
        refine Matrix.inv_eq_right_inv ?_
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [W_inv],
      show (1 / 4 : ℝ) • I2 - (A - A * I2) * ((1 / 4 : ℝ) • I2) * (A - A * I2)ᵀ -
          observerNoiseMat I2 A * ((1 / 16 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) _ ℝ)) *
            (observerNoiseMat I2 A)ᵀ = !![1 / 16, -(1 / 16); -(1 / 16), 1 / 8] by
        rw [show A - A * I2 = 0 by simp [I2], Matrix.zero_mul, Matrix.zero_mul, sub_zero,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hnoise]
        ext i j; fin_cases i <;> fin_cases j <;> simp [I2]; all_goals norm_num]
    refine posDef_fin_two_of_sylvester (by norm_num) (by norm_num) (by norm_num)
  have herr : (fromBlocks I2 1 1 X).PosDef := by
    rw [observerErrorBoundLMI_posDef_iff I2 X hX_pos, hXinv_eq]
    nth_rw 1 [← one_smul ℝ I2]; rw [← sub_smul, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    exact PosDef.one.smul (by norm_num)
  have hcl_stab : (closedLoopAugA A I2 I2 (X⁻¹ * (0 - X * A * X - F * I2 * X - X * I2 * F) * U⁻¹)
      (X⁻¹ * F) (F * U⁻¹)).IsSchurStable :=
    isSchurStable_closedLoopAugA_of_lyapunov (hgain_iff.mp hgain).2
      (posDef_closedLoopNoiseCov hW_pos hW_pos hΓw_pos hΓw_pos).posSemidef (hgain_iff.mp hgain).1
  have hobs_stab : (A - (X⁻¹ * Z_hat) * I2).IsSchurStable := by
    have hZ : Z_hat = X * A := by simp [Z_hat, X, I2]
    rw [hZ, hXinv_eq, show (1 / 4 : ℝ) • I2 * (X * A) = A by
      dsimp [X, I2]; simp only [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      norm_num]
    exact isSchurStable_sub_mul_of_observerLMI A I2 I2 X Z_hat A W_inv hX_pos hWinv_pos hZ hobs
  exact ⟨A, I2, I2, I2, I2, I2, X, X, X, U, 0, F, F, Z_bar, W, W, Γ_w, Γ_w, X, Z_hat, I2,
    W_inv, not_isSchurStable_doubleIntegrator, hX_symm, hX_symm, hW_pos, hW_pos, hΓw_pos, hΓw_pos,
    hX_pos.isUnit, hU_unit, hXX, hX_pos, hWinv_pos, hgain, hperf, hobs, herr, hcl_stab, hobs_stab⟩

/-- **Negative sharpness witness (zero controller feedback gains on an unstable plant)**: for the
open-loop unstable plant `A = ![![1, 1], ![0, 1]]` with `F = 0` and `L = 0`, `closedLoopGainLMI`
fails positive definiteness for every choice of symmetric `(X, Y)`, `Q`, and positive-definite
noise covariances `(W, V, Γ_w, Γ_v)`. -/
theorem not_closedLoopGainLMI_of_zero_gain_fin_two
    (X Y Q W V Γ_w Γ_v : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.IsSymm) (hY : Y.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef) :
    ¬ (closedLoopGainLMI !![1, 1; 0, 1] 1 1 1 X Y Q 0 0 W V Γ_w Γ_v).PosDef := by
  intro hgain
  have hX_hat : (fromBlocks X 1 1 Y).PosDef := by
    let f : Fin 2 ⊕ Fin 2 → ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ⊕
        ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) := Sum.inl ∘ Sum.inl
    have hsub := hgain.submatrix (Sum.inl_injective.comp Sum.inl_injective : Function.Injective f)
    have heq : (closedLoopGainLMI !![1, 1; 0, 1] 1 1 1 X Y Q 0 0 W V Γ_w Γ_v).submatrix f f =
        fromBlocks X 1 1 Y := by
      ext i j
      change (closedLoopGainLMI !![1, 1; 0, 1] 1 1 1 X Y Q 0 0 W V Γ_w Γ_v)
        (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = fromBlocks X 1 1 Y i j
      rw [closedLoopGainLMI_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁]
    rwa [heq] at hsub
  obtain ⟨-, hY_unit, hU_unit, hYX⟩ := isUnit_one_sub_mul_of_fromBlocks_posDef hX_hat
  have hiff := closedLoopGainLMI_posDef_iff_lyapunov !![1, 1; 0, 1] 1 1 1 X Y Y (Y⁻¹ - X)
    Q 0 0 W V Γ_w Γ_v hX hY hW hV hΓw hΓv hY_unit hU_unit hYX
  dsimp only at hiff
  have hstab := isSchurStable_closedLoopAugA_of_lyapunov (hiff.mp hgain).2
    (posDef_closedLoopNoiseCov hW hV hΓw hΓv).posSemidef (hiff.mp hgain).1
  let A_c := Y⁻¹ * (Q - Y * !![1, 1; 0, 1] * X - 0 * 1 * X - Y * 1 * 0) * (Y⁻¹ - X)⁻¹
  rw [show closedLoopAugA !![1, 1; 0, 1] 1 1 A_c (Y⁻¹ * 0) (0 * (Y⁻¹ - X)⁻¹) =
      fromBlocks !![1, 1; 0, 1] 0 0 A_c by simp [closedLoopAugA_apply], isSchurStable_iff] at hstab
  have h00 : Filter.Tendsto (fun k : ℕ ↦ ((fromBlocks (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      0 0 A_c) ^ k) (Sum.inl 0) (Sum.inl 0)) Filter.atTop (nhds 0) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hstab) (Sum.inl 0))) (Sum.inl 0)
  have hpow : ∀ k : ℕ, ((fromBlocks (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 A_c) ^ k)
      (Sum.inl 0) (Sum.inl 0) = 1 := fun k ↦ by
    have hblk : (fromBlocks (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 A_c) ^ k =
        fromBlocks ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 0 (A_c ^ k) := by
      induction k with
      | zero => simp [fromBlocks_one]
      | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [← pow_succ]
    rw [hblk, fromBlocks_apply₁₁, doubleIntegrator_pow_zero_zero]
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds :
    Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1)) (h00.congr hpow))

/-- **Negative sharpness witness (zero observer gain on an unstable plant)**: when `Z_hat = 0`
on `A = ![![1, 1], ![0, 1]]`, `observerLMI` fails positive definiteness for every positive-definite
`Y_hat` and `W_inv`. -/
theorem not_observerLMI_of_zero_gain_fin_two (Y_hat : Matrix (Fin 2) (Fin 2) ℝ)
    (W_inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hY : Y_hat.PosDef) (hW : W_inv.PosDef) :
    ¬ (observerLMI !![1, 1; 0, 1] 1 1 Y_hat 0 W_inv).PosDef := by
  intro hobs
  exact not_isSchurStable_doubleIntegrator (by
    simpa only [Matrix.zero_mul, sub_zero] using isSchurStable_sub_mul_of_observerLMI
      !![1, 1; 0, 1] 1 1 Y_hat 0 0 W_inv hY hW (by simp) hobs)

/-- **Negative sharpness witness (violated performance covariance bound)**: if `Z_bar` fails to
dominate `C_z * X * C_zᵀ` at a diagonal entry, `closedLoopPerfLMI Z_bar C_z X Y` is not
positive definite. -/
theorem not_closedLoopPerfLMI_of_tight_bound_fin_two :
    ¬ (closedLoopPerfLMI ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((4 : ℝ) • 1) ((4 : ℝ) • 1)).PosDef := fun hperf ↦
  not_posDef_of_entry_zero_nonpos (0 : Fin 2) (by norm_num)
    ((closedLoopPerfLMI_posDef_iff_sub_and_fromBlocks ((2 : ℝ) • 1) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((4 : ℝ) • 1) ((4 : ℝ) • 1) (by simp [IsSymm])).mp hperf).1

/-- **Negative sharpness witness (violated observer error covariance bound)**: if `E_bar` fails
to dominate `Y_hat⁻¹` at a diagonal entry, `fromBlocks E_bar 1 1 Y_hat` is not positive
definite. -/
theorem not_observerErrorBoundLMI_of_tight_bound_fin_two :
    ¬ (fromBlocks ((1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1
      ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := fun herr ↦ by
  rw [observerErrorBoundLMI_posDef_iff _ _ (PosDef.one.smul (by norm_num)), show ((4 : ℝ) •
    (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp] at herr
  exact not_posDef_of_entry_zero_nonpos (0 : Fin 2) (by norm_num) herr

end FinTwoWitnesses
end Dynamics
end
