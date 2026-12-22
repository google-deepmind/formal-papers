/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.SketchEstimation
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.Concentration.EmpiricalDensityBernstein

/-!
# Stability and Sample Complexity of Tensor-Train Sketching

Acute equal-rank Moore–Penrose pseudoinverse perturbation bounds, dimension-free discrete
Duhamel chain stability, and finite-sample Bernstein complexity for one-dimensional tensor-train
sketching on discrete product state spaces, proved under standard Lean axioms.

## Main definitions

* `TensorTrain.ttSketchAccuracyConst`: explicit dimension-free accuracy constant `c_0 > 0`.
* `TensorTrain.ttSketchSampleConst`: explicit dimension-free sample complexity constant
  `C_samp > 0`.

## Main results

* `TensorTrain.spectralNorm_pinv_le_inv_singularValue`: spectral norm bound for the
  Moore–Penrose pseudoinverse in terms of the smallest nonzero singular value.
* `TensorTrain.spectralNorm_pinv_sub_le_of_rank_eq`,
  `TensorTrain.frobenius_norm_pinv_sub_le_of_rank_eq`: Wedin–Stewart acute equal-rank
  pseudoinverse perturbation bounds in spectral and Frobenius norms.
* `TensorTrain.abs_ttSketchFromMoments_eval_sub_le`: dimension-free discrete Duhamel chain
  perturbation theorem for tensor-train sketching.
* `TensorTrain.measureReal_ttSketchEstimator_sup_lt_ge`,
  `TensorTrain.measureReal_ttSketchEstimator_sup_lt_ge_of_le_one`: high-probability uniform
  density recovery sample complexity bounds via Bernstein concentration.

## References

* Y. Hur, J. G. Hoskins, M. Lindsey, E. M. Stoudenmire, and Y. Khoo,
  *Generative Modeling Via Tensor Train Sketching*, Applied and Computational Harmonic Analysis
  (2023), DOI `10.1016/j.acha.2023.101575`.
* X. Tang, Y. Hur, Y. Khoo, and L. Ying,
  *Generative modeling via tree tensor network states*, Research in the Mathematical Sciences 10,
  Paper No. 19 (2023), DOI `10.1007/s40687-023-00381-3`.
* G. W. Stewart, *On the Perturbation of Pseudo-Inverses, Projections and Linear Least Squares
  Problems*, SIAM Review 19(4) (1977), DOI `10.1137/1019104`.
* P.-Å. Wedin, *Perturbation theory for pseudo-inverses*, BIT Numerical Mathematics 13 (1973),
  DOI `10.1007/bf01933494`.
* Xun Tang, Yuehaw Khoo, Lexing Ying, *Initialization and training of matrix product state
  probabilistic models*, arXiv:2505.06419 (2025) (source licensed under CC BY 4.0).

## Tags

tensor train, sketching, Moore–Penrose pseudoinverse, perturbation theory, Bernstein inequality,
sample complexity
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace TensorTrain

/-! ### 1. Acute Pseudoinverse Perturbation and Discrete Duhamel Chain Stability -/

section Perturbation
open scoped Matrix.Norms.Frobenius

private abbrev stabCoreSliceSub {d : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ}
    (C_slice : (p : Fin d) → Fin (m p) → Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ)
    (k : ℕ) (hlt : k < d) (s : Fin (m ⟨k, hlt⟩)) :
    Matrix (Fin (L ⟨k, Nat.lt_succ_of_le hlt.le⟩)) (Fin (R ⟨k + 1, Nat.succ_lt_succ hlt⟩)) ℝ :=
  (C_slice ⟨k, hlt⟩ s).submatrix (Fin.cast rfl) (Fin.cast rfl)

private lemma stab_sum_fin_eq_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f (Fin.cast hn.symm (0 : Fin 1)) :=
  Finset.sum_eq_single _ (fun a _ ha ↦ absurd (Fin.ext (by have := a.isLt; simp; omega)) ha)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma mul_toEuclideanLin_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma frob_sq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma abs_entry_le_frob {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (i : α) (j : β) : |A i j| ≤ ‖A‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
  rw [sq_abs, frob_sq]; exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma frob_le_of_entry_le {α β : Type*} [Fintype α] [Fintype β] {A : Matrix α β ℝ}
    {S c : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) (hα : (Fintype.card α : ℝ) ≤ S)
    (hβ : (Fintype.card β : ℝ) ≤ S) (hent : ∀ i j, |A i j| ≤ c) : ‖A‖ ≤ S * c :=
  (sq_le_sq₀ (norm_nonneg A) (mul_nonneg hS hc)).mp <| by
    rw [frob_sq]; refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2).trans ?_
    simp; nlinarith [mul_le_mul hα hβ (Nat.cast_nonneg _) hS, sq_nonneg c]

private lemma frob_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg B))

private lemma mul_pinv_tr {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    (M * M.pinv)ᵀ = M * M.pinv :=
  (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (Matrix.isHermitian_mul_pinv M).eq

private lemma pinv_mul_tr {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    (M.pinv * M)ᵀ = M.pinv * M :=
  (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (Matrix.isHermitian_pinv_mul M).eq

private lemma sn_one_sub_idem {γ : Type*} [Fintype γ] [DecidableEq γ] {P : Matrix γ γ ℝ}
    (hsym : Pᵀ = P) (hid : P * P = P) : Matrix.spectralNorm (1 - P) ≤ 1 := by
  have hsq : Matrix.spectralNorm (1 - P) ^ 2 = Matrix.spectralNorm (1 - P) := by
    rw [← Matrix.spectralNorm_transpose_mul_self (1 - P), Matrix.transpose_sub,
      Matrix.transpose_one, hsym, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      hid, sub_self, sub_zero]
  by_contra! h; have hlt := mul_lt_mul_of_pos_right h (zero_lt_one.trans h)
  rw [one_mul, ← sq, hsq] at hlt; exact hlt.ne rfl

/-- **Spectral norm of the Moore–Penrose pseudoinverse.** For any real matrix `M` of rank `r ≥ 1`,
`spectralNorm M.pinv ≤ 1 / M.singularValue (r - 1)`. -/
theorem spectralNorm_pinv_le_inv_singularValue {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Matrix α β ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrank : M.rank = r) : Matrix.spectralNorm M.pinv ≤ 1 / M.singularValue (r - 1) := by
  -- Step 1: Extract a top-r left singular basis U and show M.pinv * (U * Uᵀ) = M.pinv.
  have hσ : 0 < M.singularValue (r - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  obtain ⟨U, hU⟩ := Matrix.exists_isTopLeftSingularBasis M (hrank ▸ M.rank_le_card_height)
  have hPinvU : M.pinv * (U * Uᵀ) = M.pinv := by
    have ht := congrArg Matrix.transpose (show (U * Uᵀ) * (M * M.pinv) = M * M.pinv by
      rw [← Matrix.mul_assoc, ((Matrix.isTopLeftSingularBasis_iff_of_rank_eq hrank U).mp hU).2])
    rw [Matrix.transpose_mul (U * Uᵀ), mul_pinv_tr] at ht
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    calc M.pinv * (U * Uᵀ) = M.pinv * (M * (M.pinv * (U * Uᵀ))) := by
          nth_rw 1 [← Matrix.pinv_mul_self_mul_pinv M]; simp only [Matrix.mul_assoc]
      _ = M.pinv := by rw [ht, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  -- Step 2: For any y, relate z = M.pinv y and x = (M.pinv)ᵀ z ∈ range U via Mᵀ x = z.
  refine (Matrix.spectralNorm_le_iff (by positivity)).mpr fun y ↦ ?_
  set z := M.pinv.toEuclideanLin y; set x := (M.pinv)ᵀ.toEuclideanLin z
  have hx_mem : x ∈ LinearMap.range U.toEuclideanLin := ⟨(Uᵀ * (M.pinv)ᵀ).toEuclideanLin z, by
    rw [← mul_toEuclideanLin_apply, ← show (M.pinv)ᵀ = U * (Uᵀ * (M.pinv)ᵀ) by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        (congrArg Matrix.transpose hPinvU).symm]⟩
  have hMz : Mᵀ.toEuclideanLin x = z := by dsimp only [x, z]; rw [← mul_toEuclideanLin_apply,
    ← mul_toEuclideanLin_apply, ← Matrix.transpose_mul M.pinv M, pinv_mul_tr,
    Matrix.pinv_mul_self_mul_pinv]
  -- Step 3: Combine the lower bound σ_{r-1}(M)‖x‖ ≤ ‖z‖ with Cauchy–Schwarz ‖z‖² ≤ ‖y‖‖x‖.
  have hlow : M.singularValue (r - 1) * ‖x‖ ≤ ‖z‖ := by
    simpa only [show r ≠ 0 by omega, ↓reduceIte, hMz] using hU.2.2.1 x hx_mem
  have hcs : ‖z‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    rw [← real_inner_self_eq_norm_sq z, show ⟪z, z⟫_ℝ = ⟪y, x⟫_ℝ by dsimp only [x, z]; rw
      [← Matrix.conjTranspose_eq_transpose_of_trivial M.pinv,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]]
    exact real_inner_le_norm y x
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | _
  · rw [← hz0]; positivity
  · rw [one_div_mul_eq_div, le_div_iff₀' hσ]
    nlinarith [(mul_le_mul_of_nonneg_left hcs hσ.le).trans
      ((mul_le_mul_of_nonneg_left hlow (norm_nonneg y)).trans_eq' (by ring))]

private lemma stewart_pinv_sub_of_norm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (N_ab : Matrix α β ℝ → ℝ) (N_ba : Matrix β α ℝ → ℝ) (N_aa : Matrix α α ℝ → ℝ)
    (h_nn : ∀ M, 0 ≤ N_ab M) (h_neg : ∀ M, N_ba (-M) = N_ba M)
    (h_add : ∀ M₁ M₂, N_ba (M₁ + M₂) ≤ N_ba M₁ + N_ba M₂) (h_tr : ∀ M, N_ba Mᵀ = N_ab M)
    (h_m1 : ∀ (P : Matrix β α ℝ) (M : Matrix α α ℝ),
      N_ba (P * M) ≤ Matrix.spectralNorm P * N_aa M)
    (h_m2 : ∀ (M : Matrix α β ℝ) (Q : Matrix β α ℝ),
      N_aa (M * Q) ≤ N_ab M * Matrix.spectralNorm Q)
    (h_m3 : ∀ (P : Matrix β β ℝ) (M : Matrix β α ℝ),
      N_ba (P * M) ≤ Matrix.spectralNorm P * N_ba M)
    (h_m4 : ∀ (M : Matrix β α ℝ) (Q : Matrix α α ℝ),
      N_ba (M * Q) ≤ N_ba M * Matrix.spectralNorm Q)
    {A B : Matrix α β ℝ} {r : ℕ} (hr : 1 ≤ r) (hArank : A.rank = r) (hBrank : B.rank = r)
    (hσB : A.singularValue (r - 1) / 2 ≤ B.singularValue (r - 1)) :
    N_ba (B.pinv - A.pinv) ≤ 7 * N_ab (B - A) / A.singularValue (r - 1) ^ 2 := by
  -- Step 1: Bound pseudoinverse spectral norms and orthogonal projector complements.
  have hσA : 0 < A.singularValue (r - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hAp := spectralNorm_pinv_le_inv_singularValue hr hArank
  have hBp : Matrix.spectralNorm B.pinv ≤ 2 / A.singularValue (r - 1) :=
    (spectralNorm_pinv_le_inv_singularValue hr hBrank).trans
      ((div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hσB) hσA).mpr (by linarith))
  have hQA := sn_one_sub_idem (mul_pinv_tr A)
    (by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self])
  have hQB := sn_one_sub_idem (pinv_mul_tr B)
    (by rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv])
  have hAT : Aᵀ * (1 - A * A.pinv) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← mul_pinv_tr A, ← Matrix.transpose_mul,
      Matrix.mul_pinv_mul_self, sub_self]
  have hBT : (1 - B.pinv * B) * Bᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← pinv_mul_tr B, ← Matrix.transpose_mul,
      ← Matrix.mul_assoc B B.pinv B, Matrix.mul_pinv_mul_self, sub_self]
  -- Step 2: Establish the Wedin–Stewart identity for B.pinv - A.pinv.
  set E := B - A
  have hid : B.pinv - A.pinv = -(B.pinv * E * A.pinv) +
      B.pinv * (B.pinv)ᵀ * Eᵀ * (1 - A * A.pinv) +
      (1 - B.pinv * B) * Eᵀ * (A.pinv)ᵀ * A.pinv := by
    have ht2 : B.pinv * (B.pinv)ᵀ * Eᵀ * (1 - A * A.pinv) = B.pinv - B.pinv * A * A.pinv := by
      rw [Matrix.transpose_sub, Matrix.mul_sub (B.pinv * (B.pinv)ᵀ), Matrix.sub_mul]
      simp only [Matrix.mul_assoc, hAT, Matrix.mul_zero, sub_zero]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc B.pinv,
        ← Matrix.transpose_mul B B.pinv, mul_pinv_tr, ← Matrix.mul_assoc,
        Matrix.pinv_mul_self_mul_pinv, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    have ht3 : (1 - B.pinv * B) * Eᵀ * (A.pinv)ᵀ * A.pinv = -(A.pinv - B.pinv * B * A.pinv) := by
      rw [Matrix.transpose_sub, Matrix.mul_sub (1 - B.pinv * B), Matrix.sub_mul _ _ (A.pinv)ᵀ,
        Matrix.sub_mul, hBT, Matrix.zero_mul, Matrix.zero_mul, zero_sub,
        show (1 - B.pinv * B) * Aᵀ * (A.pinv)ᵀ * A.pinv =
          (1 - B.pinv * B) * (Aᵀ * (A.pinv)ᵀ * A.pinv) by simp only [Matrix.mul_assoc],
        ← Matrix.transpose_mul A.pinv A, pinv_mul_tr, Matrix.pinv_mul_self_mul_pinv,
        Matrix.sub_mul, Matrix.one_mul]
    rw [show -(B.pinv * E * A.pinv) = -(B.pinv * B * A.pinv - B.pinv * A * A.pinv) by
      rw [Matrix.mul_sub B.pinv, Matrix.sub_mul], ht2, ht3]; abel
  -- Step 3: Bound each of the three Wedin–Stewart terms and sum coefficients (1*2 + 2^2 + 1^2 = 7).
  rw [hid]; have h_nn_ba : ∀ M : Matrix β α ℝ, 0 ≤ N_ba M :=
    fun M ↦ by rw [← Matrix.transpose_transpose M, h_tr]; exact h_nn _
  have h1 : N_ba (-(B.pinv * E * A.pinv)) ≤
      Matrix.spectralNorm A.pinv * Matrix.spectralNorm B.pinv * N_ab E := by
    rw [h_neg, Matrix.mul_assoc]; exact (h_m1 _ _).trans
      ((mul_le_mul_of_nonneg_left (h_m2 _ _) (Matrix.spectralNorm_nonneg _)).trans_eq (by ring))
  have h2 : N_ba (B.pinv * (B.pinv)ᵀ * Eᵀ * (1 - A * A.pinv)) ≤
      Matrix.spectralNorm B.pinv ^ 2 * N_ab E := (h_m4 _ _).trans <|
    (mul_le_mul_of_nonneg_left hQA (h_nn_ba _)).trans <| by
      rw [mul_one]
      exact (h_m3 _ _).trans_eq (by rw [Matrix.spectralNorm_mul_transpose_self, h_tr])
  have h3 : N_ba ((1 - B.pinv * B) * Eᵀ * (A.pinv)ᵀ * A.pinv) ≤
      Matrix.spectralNorm A.pinv ^ 2 * N_ab E := by
    rw [show (1 - B.pinv * B) * Eᵀ * (A.pinv)ᵀ * A.pinv =
      (1 - B.pinv * B) * (Eᵀ * ((A.pinv)ᵀ * A.pinv)) by simp only [Matrix.mul_assoc]]
    exact (h_m3 _ _).trans ((mul_le_mul_of_nonneg_right hQB (h_nn_ba _)).trans <| by
      rw [one_mul]; exact (h_m4 _ _).trans_eq
        (by rw [h_tr, Matrix.spectralNorm_transpose_mul_self]; ring))
  have ha0 := Matrix.spectralNorm_nonneg A.pinv; have hb0 := Matrix.spectralNorm_nonneg B.pinv
  have hsum : Matrix.spectralNorm A.pinv * Matrix.spectralNorm B.pinv +
      Matrix.spectralNorm B.pinv ^ 2 + Matrix.spectralNorm A.pinv ^ 2 ≤
      7 / A.singularValue (r - 1) ^ 2 :=
    (add_le_add (add_le_add (mul_le_mul hAp hBp hb0 (by positivity))
      (pow_le_pow_left₀ hb0 hBp 2)) (pow_le_pow_left₀ ha0 hAp 2)).trans_eq (by ring)
  exact (h_add _ _).trans <| (add_le_add (h_add _ _) h3).trans <|
    (add_le_add (add_le_add h1 h2) le_rfl).trans <| by
      rw [← add_mul, ← add_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hsum (h_nn E)

/-- **Acute equal-rank Moore–Penrose perturbation bound (spectral norm).** If `A` has rank
`r ≥ 1`, `B.rank ≤ r`, and `2 * Matrix.spectralNorm (B - A) ≤ A.singularValue (r - 1)`, then
`B.rank = r` and `Matrix.spectralNorm (B.pinv - A.pinv) ≤ 7 * Matrix.spectralNorm (B - A) /
A.singularValue (r - 1) ^ 2`. -/
theorem spectralNorm_pinv_sub_le_of_rank_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A B : Matrix α β ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hArank : A.rank = r) (hBrank_le : B.rank ≤ r)
    (hpert : 2 * Matrix.spectralNorm (B - A) ≤ A.singularValue (r - 1)) :
    B.rank = r ∧ Matrix.spectralNorm (B.pinv - A.pinv) ≤
      7 * Matrix.spectralNorm (B - A) / A.singularValue (r - 1) ^ 2 := by
  have hσB : A.singularValue (r - 1) / 2 ≤ B.singularValue (r - 1) := by
    linarith [neg_abs_le (B.singularValue (r - 1) - A.singularValue (r - 1)),
      Matrix.abs_singularValue_sub_le B A (r - 1)]
  have hBrank : B.rank = r := le_antisymm hBrank_le <| by
    have hσA : 0 < A.singularValue (r - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
    have hp := (Matrix.singularValue_pos_iff B (r - 1)).mp (lt_of_lt_of_le (by positivity) hσB)
    omega
  exact ⟨hBrank, stewart_pinv_sub_of_norm Matrix.spectralNorm Matrix.spectralNorm
    Matrix.spectralNorm (fun _ ↦ Matrix.spectralNorm_nonneg _) Matrix.spectralNorm_neg
    Matrix.spectralNorm_add_le Matrix.spectralNorm_transpose Matrix.spectralNorm_mul_le
    Matrix.spectralNorm_mul_le Matrix.spectralNorm_mul_le Matrix.spectralNorm_mul_le
    hr hArank hBrank hσB⟩

/-- **Acute equal-rank Moore–Penrose perturbation bound (Frobenius norm).** If `A` has rank
`r ≥ 1`, `B.rank ≤ r`, and `2 * ‖B - A‖ ≤ A.singularValue (r - 1)`, then `B.rank = r` and
`‖B.pinv - A.pinv‖ ≤ 7 * ‖B - A‖ / A.singularValue (r - 1) ^ 2`. -/
theorem frobenius_norm_pinv_sub_le_of_rank_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {A B : Matrix α β ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hArank : A.rank = r) (hBrank_le : B.rank ≤ r)
    (hpert : 2 * ‖B - A‖ ≤ A.singularValue (r - 1)) :
    B.rank = r ∧ ‖B.pinv - A.pinv‖ ≤ 7 * ‖B - A‖ / A.singularValue (r - 1) ^ 2 := by
  classical
  have hBrank := (spectralNorm_pinv_sub_le_of_rank_eq hr hArank hBrank_le
    ((mul_le_mul_of_nonneg_left (Matrix.spectralNorm_le_frobenius_norm _) zero_le_two).trans
      hpert)).1
  have hσB : A.singularValue (r - 1) / 2 ≤ B.singularValue (r - 1) := by
    linarith [neg_abs_le (B.singularValue (r - 1) - A.singularValue (r - 1)),
      Matrix.abs_singularValue_sub_le_frobenius_norm B A (r - 1)]
  exact ⟨hBrank, stewart_pinv_sub_of_norm norm norm norm (fun _ ↦ norm_nonneg _) norm_neg
    norm_add_le Matrix.frobenius_norm_transpose
    Matrix.frobenius_norm_mul_le_spectralNorm_mul Matrix.frobenius_norm_mul_le_mul_spectralNorm
    Matrix.frobenius_norm_mul_le_spectralNorm_mul Matrix.frobenius_norm_mul_le_mul_spectralNorm
    hr hArank hBrank hσB⟩

private lemma spectralNorm_proj_approx_sub_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A B : Matrix α β ℝ} {r : ℕ} (hArank : A.rank = r)
    {Uhat : Matrix α (Fin r) ℝ} (hUhat : Matrix.IsTopLeftSingularBasis B r Uhat) :
    Matrix.spectralNorm ((Uhat * Uhatᵀ) * B - A) ≤ 2 * Matrix.spectralNorm (B - A) := by
  have htail : Matrix.spectralNorm ((Uhat * Uhatᵀ) * B - B) ≤ B.singularValue r := by
    rw [show (Uhat * Uhatᵀ) * B - B = -((1 - Uhat * Uhatᵀ) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, neg_sub], Matrix.spectralNorm_neg,
      ← Matrix.spectralNorm_transpose, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine (Matrix.spectralNorm_le_iff (B.singularValue_nonneg r)).mpr fun x ↦ ?_
    let K := (LinearMap.range Uhat.toEuclideanLin)ᗮ
    have hproj := ContinuousLinearMap.ext_iff.mp
      hUhat.1.toEuclideanLin_one_sub_mul_transpose_eq_starProjection x
    change (1 - Uhat * Uhatᵀ).toEuclideanLin x = K.starProjection x at hproj
    rw [mul_toEuclideanLin_apply, hproj]
    exact (hUhat.2.2.2 _ (K.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le x) (B.singularValue_nonneg r))
  have hσr : B.singularValue r ≤ Matrix.spectralNorm (B - A) := by
    simpa only [Matrix.singularValue_eq_zero_of_rank_le hArank.le, sub_zero,
      abs_of_nonneg (B.singularValue_nonneg r)] using Matrix.abs_singularValue_sub_le B A r
  rw [show (Uhat * Uhatᵀ) * B - A = ((Uhat * Uhatᵀ) * B - B) + (B - A) by abel]
  linarith [Matrix.spectralNorm_add_le ((Uhat * Uhatᵀ) * B - B) (B - A)]

/-- Explicit dimension-free accuracy constant `c_0 > 0` for TT-sketch moment perturbation. -/
@[expose] noncomputable def ttSketchAccuracyConst (M_sk : ℝ) (S_max : ℕ) (σ_min : ℝ) : ℝ :=
  let S : ℝ := max 1 (S_max : ℝ); let K_slice : ℝ := S * (max 1 M_sk) ^ 2
  let K_prop : ℝ := max 1 (K_slice / σ_min)
  let C_step : ℝ := 28 * K_slice / σ_min ^ 2 + 1 / σ_min
  min (min (1 / (4 * S)) (σ_min / (4 * S)))
    (1 / (2 * (K_prop + 1) * S * (K_prop * C_step + K_slice * C_step + 1)))

/-- Definitional expansion of `TensorTrain.ttSketchAccuracyConst`. -/
theorem ttSketchAccuracyConst_def (M_sk : ℝ) (S_max : ℕ) (σ_min : ℝ) :
    ttSketchAccuracyConst M_sk S_max σ_min =
      let S : ℝ := max 1 (S_max : ℝ); let K_slice : ℝ := S * (max 1 M_sk) ^ 2
      let K_prop : ℝ := max 1 (K_slice / σ_min)
      let C_step : ℝ := 28 * K_slice / σ_min ^ 2 + 1 / σ_min
      min (min (1 / (4 * S)) (σ_min / (4 * S)))
        (1 / (2 * (K_prop + 1) * S * (K_prop * C_step + K_slice * C_step + 1))) := rfl

/-- `TensorTrain.ttSketchAccuracyConst M_sk S_max σ_min` is strictly positive when `0 < σ_min`. -/
theorem ttSketchAccuracyConst_pos (M_sk : ℝ) (S_max : ℕ) {σ_min : ℝ} (hσ : 0 < σ_min) :
    0 < ttSketchAccuracyConst M_sk S_max σ_min := by
  rw [ttSketchAccuracyConst_def]; positivity

private lemma duhamel_chain_le {d : ℕ} {R_dim : Fin (d + 1) → ℕ} {γ α : Type*}
    [Fintype γ] [Fintype α]
    (A_hat A_pop : (j : ℕ) → (hlt : j < d) →
      Matrix (Fin (R_dim ⟨j, Nat.lt_succ_of_le hlt.le⟩))
        (Fin (R_dim ⟨j + 1, Nat.succ_lt_succ hlt⟩)) ℝ)
    (v_hat v_pop : (j : ℕ) → (hj : j ≤ d) → Matrix (Fin (R_dim ⟨j, Nat.lt_succ_of_le hj⟩)) γ ℝ)
    (hv_last : v_hat d le_rfl = v_pop d le_rfl)
    (hv_h : ∀ (j : ℕ) (hlt : j < d), 1 ≤ j → v_hat j hlt.le = A_hat j hlt * v_hat (j + 1) hlt)
    (hv_p : ∀ (j : ℕ) (hlt : j < d), 1 ≤ j → v_pop j hlt.le = A_pop j hlt * v_pop (j + 1) hlt)
    {η : ℝ} (hη : 0 ≤ η)
    (hA_err : ∀ (j : ℕ) (hlt : j < d), 1 ≤ j → ‖A_hat j hlt - A_pop j hlt‖ ≤ η)
    (P : (j : ℕ) → (hj : j ≤ d) → Matrix α (Fin (R_dim ⟨j, Nat.lt_succ_of_le hj⟩)) ℝ)
    {K_P M_v : ℝ} (hK_P : 0 ≤ K_P) (k : ℕ) (hk1 : 1 ≤ k)
    (hP_norm : ∀ (j : ℕ) (hj : j ≤ d), k ≤ j → Matrix.spectralNorm (P j hj) ≤ K_P)
    (hP_step : ∀ (j : ℕ) (hlt : j < d), k ≤ j → P j hlt.le * A_pop j hlt = P (j + 1) hlt)
    (hv_le : ∀ (m₀ : ℕ) (hm₀ : m₀ ≤ d), k < m₀ → ‖v_hat m₀ hm₀‖ ≤ M_v)
    (j : ℕ) (hj : j ≤ d) (hkj : k ≤ j) :
    ‖P j hj * (v_hat j hj - v_pop j hj)‖ ≤ (d - j : ℕ) * (K_P * η * M_v) := by
  generalize hn : d - j = n; induction n generalizing j with
  | zero =>
    obtain rfl : j = d := by omega
    rw [hv_last, sub_self, Matrix.mul_zero, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have hlt : j < d := by omega
    have hj1 : 1 ≤ j := le_trans hk1 hkj
    rw [show P j hlt.le * (v_hat j hlt.le - v_pop j hlt.le) =
        P j hlt.le * ((A_hat j hlt - A_pop j hlt) * v_hat (j + 1) hlt) +
          P (j + 1) hlt * (v_hat (j + 1) hlt - v_pop (j + 1) hlt) by
      rw [hv_h j hlt hj1, hv_p j hlt hj1, ← hP_step j hlt hkj]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel]
    have ht1 : ‖P j hlt.le * ((A_hat j hlt - A_pop j hlt) * v_hat (j + 1) hlt)‖ ≤
        K_P * η * M_v := (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <|
      (mul_le_mul (hP_norm j hlt.le hkj) (frob_mul_le _ _) (norm_nonneg _) hK_P).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul (hA_err j hlt hj1) (hv_le (j + 1) hlt (by omega))
          (norm_nonneg _) hη) hK_P).trans_eq (by ring))
    exact (norm_add_le _ _).trans
      ((add_le_add ht1 (ih (j + 1) hlt (by omega) (by omega))).trans_eq (by push_cast; ring))

private lemma ttSketch_step_err_le {d : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ}
    (r : Fin (d + 1) → ℕ) (hrL : ∀ k : Fin (d + 1), r k ≤ L k)
    (X : ((q : Fin d) → Fin (m q)) → ℝ)
    (Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ)
    (Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ)
    (B_hat : (k : Fin (d + 1)) → Matrix (Fin (L k)) (Fin (R k)) ℝ)
    (C_hat : (p : Fin d) → Fin (m p) → Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ)
    (x : (q : Fin d) → Fin (m q)) {S τ K_slice σ_min : ℝ} (hS : 0 ≤ S) (hτ : 0 ≤ τ)
    (hSτ_Ks : S * τ ≤ K_slice) (h4Sτ : 4 * (S * τ) ≤ σ_min) (hσ_pos : 0 < σ_min)
    (hL_S : ∀ k, (Fintype.card (Fin (L k)) : ℝ) ≤ S)
    (hR_S : ∀ k, (Fintype.card (Fin (R k)) : ℝ) ≤ S)
    (h_bond_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (ttSketchPopBond X Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      σ_min ≤ (ttSketchPopBond X Φ Ψ k).singularValue (r k - 1))
    {j : ℕ} (hj1 : 1 ≤ j) (hlt : j < d)
    (hC_pop_le : ‖stabCoreSliceSub (ttSketchPopCoreSlice X Φ Ψ) j hlt (x ⟨j, hlt⟩)‖ ≤ K_slice)
    (hB_err : ∀ a b, |B_hat ⟨j, Nat.lt_succ_of_le hlt.le⟩ a b -
      ttSketchPopBond X Φ Ψ ⟨j, Nat.lt_succ_of_le hlt.le⟩ a b| ≤ τ)
    (hC_err : ∀ s a b, |C_hat ⟨j, hlt⟩ s a b - ttSketchPopCoreSlice X Φ Ψ ⟨j, hlt⟩ s a b| ≤ τ) :
    ‖ttSketchBondPinv r hrL B_hat ⟨j, Nat.lt_succ_of_le hlt.le⟩ *
        stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩) -
      (ttSketchPopBond X Φ Ψ ⟨j, Nat.lt_succ_of_le hlt.le⟩).pinv *
        stabCoreSliceSub (ttSketchPopCoreSlice X Φ Ψ) j hlt (x ⟨j, hlt⟩)‖ ≤
      (28 * K_slice / σ_min ^ 2 + 1 / σ_min) * (S * τ) := by
  -- Step 1: Bound the core slice difference and empirical slice Frobenius norm.
  let idx_j : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hlt.le⟩
  have hArank_j := h_bond_rk idx_j hj1 hlt; have hσj := h_sigma idx_j hj1 hlt
  have hhr : 1 ≤ r idx_j := by
    have hp := (Matrix.singularValue_pos_iff (ttSketchPopBond X Φ Ψ idx_j) (r idx_j - 1)).mp
      (lt_of_lt_of_le hσ_pos hσj); rw [hArank_j] at hp; omega
  have hC_diff : ‖stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩) -
      stabCoreSliceSub (ttSketchPopCoreSlice X Φ Ψ) j hlt (x ⟨j, hlt⟩)‖ ≤ S * τ :=
    frob_le_of_entry_le hS hτ (hL_S _) (hR_S _) fun a b ↦
      hC_err (x ⟨j, hlt⟩) (Fin.cast rfl a) (Fin.cast rfl b)
  have hC_hat_le : ‖stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩)‖ ≤ 2 * K_slice := by
    have htri := norm_add_le (stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩) -
      stabCoreSliceSub (ttSketchPopCoreSlice X Φ Ψ) j hlt (x ⟨j, hlt⟩))
      (stabCoreSliceSub (ttSketchPopCoreSlice X Φ Ψ) j hlt (x ⟨j, hlt⟩))
    rw [sub_add_cancel] at htri; linarith
  -- Step 2: Bound the SVD-projected bond pseudoinverse perturbation and population norm.
  have hB_spec := (Matrix.spectralNorm_le_frobenius_norm _).trans
    (frob_le_of_entry_le hS hτ (hL_S idx_j) (hR_S idx_j) hB_err)
  let Uhat := ttSketchLeftBasis r hrL B_hat idx_j
  have hBt_rk : ((Uhat * Uhatᵀ) * B_hat idx_j).rank ≤ r idx_j := by
    rw [Matrix.mul_assoc]; exact (Matrix.rank_mul_le_left Uhat _).trans
      (Uhat.rank_le_card_width.trans_eq (Fintype.card_fin _))
  have hBt_sp := (spectralNorm_proj_approx_sub_le hArank_j
    (isTopLeftSingularBasis_ttSketchLeftBasis hrL B_hat hj1 hlt)).trans
    (mul_le_mul_of_nonneg_left hB_spec zero_le_two)
  have hPinv_diff : Matrix.spectralNorm (ttSketchBondPinv r hrL B_hat idx_j -
      (ttSketchPopBond X Φ Ψ idx_j).pinv) ≤ 14 * (S * τ) / σ_min ^ 2 := by
    rw [ttSketchBondPinv_def]
    refine (spectralNorm_pinv_sub_le_of_rank_eq hhr hArank_j hBt_rk (by linarith)).2.trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBt_sp (by norm_num))
        (sq_nonneg _)).trans <| (div_le_div_of_nonneg_left (by positivity)
          (sq_pos_of_pos hσ_pos) (pow_le_pow_left₀ hσ_pos.le hσj 2)).trans_eq (by ring))
  have hPinv_pop := (spectralNorm_pinv_le_inv_singularValue hhr hArank_j).trans
    (one_div_le_one_div_of_le hσ_pos hσj)
  -- Step 3: Split the transfer product difference and combine the two Frobenius norm bounds.
  rw [show ttSketchBondPinv r hrL B_hat idx_j * stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩) -
      (ttSketchPopBond X Φ Ψ idx_j).pinv *
        stabCoreSliceSub (ttSketchPopCoreSlice X Φ Ψ) j hlt (x ⟨j, hlt⟩) =
      (ttSketchBondPinv r hrL B_hat idx_j - (ttSketchPopBond X Φ Ψ idx_j).pinv) *
        stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩) + (ttSketchPopBond X Φ Ψ idx_j).pinv *
        (stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩) -
          stabCoreSliceSub (ttSketchPopCoreSlice X Φ Ψ) j hlt (x ⟨j, hlt⟩)) by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add
    ((Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans
      (mul_le_mul hPinv_diff hC_hat_le (norm_nonneg _) (by positivity)))
    ((Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans
      (mul_le_mul hPinv_pop hC_diff (norm_nonneg _) (by positivity)))).trans_eq (by ring))

/-- **Dimension-Free Discrete Duhamel Perturbation Theorem for TT-Sketching.** When
`∑ y, |X y| ≤ 1`, sketch entries are bounded by `M_sk`, sketch dimensions are bounded by `S_max`,
and interior population bond singular values are at least `σ_min > 0`, entrywise moment accuracy
`≤ ttSketchAccuracyConst M_sk S_max σ_min * min 1 ε / d` implies uniform pointwise density
accuracy `|(ttSketchFromMoments ...).eval x - X x| < ε` with `ttSketchAccuracyConst` independent
of `d`, `m`, and `ε`. -/
theorem abs_ttSketchFromMoments_eval_sub_le {d : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ}
    (r : Fin (d + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrL : ∀ k : Fin (d + 1), r k ≤ L k)
    (hL0 : L 0 = 1) (hRd : R (Fin.last d) = 1) (hd : 1 ≤ d)
    {X : ((q : Fin d) → Fin (m q)) → ℝ} (hX_l1 : ∑ y, |X y| ≤ 1)
    {Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ}
    {Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ}
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨd : ∀ v b, Ψ (Fin.last d) v b = 1)
    {M_sk : ℝ} (hΦ_le : ∀ k a u, |Φ k a u| ≤ M_sk) (hΨ_le : ∀ k v b, |Ψ k v b| ≤ M_sk)
    {S_max : ℕ} (hL_le : ∀ k, L k ≤ S_max) (hR_le : ∀ k, R k ≤ S_max)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (h_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → r k = (prefixUnfolding X k.val).rank)
    (h_bond_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (ttSketchPopBond X Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      σ_min ≤ (ttSketchPopBond X Φ Ψ k).singularValue (r k - 1))
    {B_hat : (k : Fin (d + 1)) → Matrix (Fin (L k)) (Fin (R k)) ℝ}
    {C_hat : (p : Fin d) → Fin (m p) → Matrix (Fin (L p.castSucc)) (Fin (R p.succ)) ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hB_err : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → ∀ a b,
      |B_hat k a b - ttSketchPopBond X Φ Ψ k a b| ≤
        ttSketchAccuracyConst M_sk S_max σ_min * min 1 ε / d)
    (hC_err : ∀ (p : Fin d) (s : Fin (m p)) a b,
      |C_hat p s a b - ttSketchPopCoreSlice X Φ Ψ p s a b| ≤
        ttSketchAccuracyConst M_sk S_max σ_min * min 1 ε / d)
    (x : (q : Fin d) → Fin (m q)) :
    |(ttSketchFromMoments r hrL B_hat C_hat).eval x - X x| < ε := by
  -- Step 1: Unpack accuracy constants and establish bootstrap / total-error inequalities.
  let S : ℝ := max 1 (S_max : ℝ); let M : ℝ := max 1 M_sk
  let K_slice : ℝ := S * M ^ 2; let K_prop : ℝ := max 1 (K_slice / σ_min)
  let C_step : ℝ := 28 * K_slice / σ_min ^ 2 + 1 / σ_min
  let c₀ := ttSketchAccuracyConst M_sk S_max σ_min; let τ : ℝ := c₀ * min 1 ε / d
  let D : ℝ := (K_prop + 1) * S * (K_prop * C_step + K_slice * C_step + 1)
  have hKp1 : 1 ≤ K_prop := le_max_left _ _
  have hc₀_pos := ttSketchAccuracyConst_pos M_sk S_max hσ_pos
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hτ_pos : 0 < τ := by positivity
  have hdτ : (d : ℝ) * τ = c₀ * min 1 ε := by
    have : (d : ℝ) ≠ 0 := by positivity
    dsimp only [τ]; field_simp
  have hτ_le_c0 : τ ≤ c₀ :=
    (div_le_self (by positivity) hd1).trans (mul_le_of_le_one_right hc₀_pos.le (min_le_left 1 ε))
  have hD_pos : 0 < D := by positivity
  have hc0_le3 : c₀ ≤ 1 / (2 * D) := by
    refine (show c₀ ≤ 1 / (2 * (K_prop + 1) * S * (K_prop * C_step + K_slice * C_step + 1)) from
      by dsimp only [c₀, ttSketchAccuracyConst_def, K_prop, K_slice, C_step, S, M]
         exact min_le_right _ _).trans_eq ?_
    dsimp only [D]; ring
  have hDc0 : D * c₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hc0_le3 hD_pos.le).trans_eq <| by
    have : D ≠ 0 := hD_pos.ne'
    field_simp
  have hSne : S ≠ 0 := by positivity
  have h4Sτ_1 : 4 * (S * τ) ≤ 1 := by
    have hle : c₀ ≤ 1 / (4 * S) := by
      dsimp only [c₀, ttSketchAccuracyConst_def, S]
      exact (min_le_left _ _).trans (min_le_left _ _)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hτ_le_c0.trans hle)
      (by positivity)).trans_eq (by field_simp)
  have h4Sτ_σ : 4 * (S * τ) ≤ σ_min := by
    have hle : c₀ ≤ σ_min / (4 * S) := by
      dsimp only [c₀, ttSketchAccuracyConst_def, S]
      exact (min_le_left _ _).trans (min_le_right _ _)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hτ_le_c0.trans hle)
      (by positivity)).trans_eq (by field_simp)
  have hboot : (d : ℝ) * (K_prop * (C_step * (S * τ)) * (K_prop + 1)) ≤ 1 := by
    rw [show (d : ℝ) * (K_prop * (C_step * (S * τ)) * (K_prop + 1)) =
      (K_prop + 1) * S * (K_prop * C_step) * ((d : ℝ) * τ) by ring, hdτ]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith [show 0 < K_slice * C_step by positivity]) (by positivity))
      (mul_le_of_le_one_right hc₀_pos.le (min_le_left 1 ε)) (by positivity) hD_pos.le).trans
      (hDc0.trans (by norm_num))
  have htot : (S * τ) * (K_prop + 1) +
      (d : ℝ) * (K_slice * (C_step * (S * τ)) * (K_prop + 1)) ≤ ε / 2 := by
    have : S * τ ≤ S * ((d : ℝ) * τ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hτ_pos.le hd1) (by positivity)
    have h1τ : S * τ * (K_prop + 1) ≤ (K_prop + 1) * S * ((d : ℝ) * τ) := by nlinarith
    have h2 : (S * τ) * (K_prop + 1) + (d : ℝ) * (K_slice * (C_step * (S * τ)) * (K_prop + 1)) ≤
        D * ((d : ℝ) * τ) := (by linarith : _ ≤ (K_prop + 1) * S * (K_slice * C_step + 1) *
      ((d : ℝ) * τ)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [show 0 < K_prop * C_step by positivity]) (by positivity)) (by positivity))
    have h3 : D * (c₀ * min 1 ε) ≤ (1 / 2) * ε :=
      mul_assoc D c₀ (min 1 ε) ▸ mul_le_mul hDc0 (min_le_right 1 ε) (by positivity) (by norm_num)
    rw [hdτ] at h2; linarith
  -- Step 2: Bound population block moments, pseudoinverses, suffix chains, and single-step errors.
  have hL_S : ∀ k : Fin (d + 1), (Fintype.card (Fin (L k)) : ℝ) ≤ S :=
    fun k ↦ (Fintype.card_fin _).symm ▸ (Nat.cast_le.mpr (hL_le k)).trans (le_max_right _ _)
  have hR_S : ∀ k : Fin (d + 1), (Fintype.card (Fin (R k)) : ℝ) ≤ S :=
    fun k ↦ (Fintype.card_fin _).symm ▸ (Nat.cast_le.mpr (hR_le k)).trans (le_max_right _ _)
  have hBlock_norm : ∀ k j : Fin (d + 1), ‖ttSketchPopBlock X Φ Ψ k j x‖ ≤ K_slice := fun k j ↦ by
    refine frob_le_of_entry_le (by positivity) (sq_nonneg M) (hL_S k) (hR_S j) fun a b ↦ ?_
    rw [ttSketchPopBlock_apply]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)).trans
      ((Finset.sum_mul Finset.univ (fun y ↦ |X y|) (M ^ 2)).symm ▸
        (mul_le_mul_of_nonneg_right hX_l1 (sq_nonneg M)).trans_eq (one_mul _))
    split_ifs
    · rw [abs_mul, abs_mul, mul_assoc, sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul
        ((hΦ_le _ _ _).trans (le_max_right _ _)) ((hΨ_le _ _ _).trans (le_max_right _ _))
        (abs_nonneg _) (by positivity)) (abs_nonneg _)
    · rw [abs_zero]; positivity
  let B_pop := ttSketchPopBond X Φ Ψ; let C_pop := ttSketchPopCoreSlice X Φ Ψ
  let A_hat (j : ℕ) (hlt : j < d) := ttSketchBondPinv r hrL B_hat
    ⟨j, Nat.lt_succ_of_le hlt.le⟩ * stabCoreSliceSub C_hat j hlt (x ⟨j, hlt⟩)
  let A_pop (j : ℕ) (hlt : j < d) :=
    (B_pop ⟨j, Nat.lt_succ_of_le hlt.le⟩).pinv * stabCoreSliceSub C_pop j hlt (x ⟨j, hlt⟩)
  let v_hat (j : ℕ) (hj : j ≤ d) := ttSketchChainSuffix r hrL B_hat C_hat j hj x
  let v_pop (j : ℕ) (hj : j ≤ d) := ttSketchChainSuffix r hrL B_pop C_pop j hj x
  have hv_last_norm : ‖v_pop d le_rfl‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    dsimp only [v_pop]; rw [ttSketchChainSuffix_last, frob_sq,
      stab_sum_fin_eq_one ((congrArg R (Fin.ext (by simp))).trans hRd),
      Finset.sum_eq_single ⟨0, NeZero.pos (r (Fin.last d))⟩
        (fun b _ hb ↦ by simp [show (0 : ℕ) ≠ b.val from fun h ↦ hb (Fin.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hPinv_pop_le : ∀ (j : ℕ), 1 ≤ j → ∀ (hlt : j < d), Matrix.spectralNorm
      (B_pop ⟨j, Nat.lt_succ_of_le hlt.le⟩).pinv ≤ 1 / σ_min := fun j hj1 hlt ↦ by
    let idx_j : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hlt.le⟩
    have hp := (Matrix.singularValue_pos_iff (B_pop idx_j) (r idx_j - 1)).mp
      (lt_of_lt_of_le hσ_pos (h_sigma idx_j hj1 hlt))
    rw [h_bond_rk idx_j hj1 hlt] at hp
    exact (spectralNorm_pinv_le_inv_singularValue (by omega) (h_bond_rk idx_j hj1 hlt)).trans
      (one_div_le_one_div_of_le hσ_pos (h_sigma idx_j hj1 hlt))
  have hv_pop_le : ∀ (j : ℕ) (hj : j ≤ d), 1 ≤ j → ‖v_pop j hj‖ ≤ K_prop := fun j hj hj1 ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hv_last_norm.trans hKp1
    · dsimp only [v_pop]
      rw [ttSketchChainSuffix_pop_eq_pinv_mul_block hrL X Φ Ψ h_rk h_bond_rk j hj1 hlt x]
      exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <|
        (mul_le_mul (hPinv_pop_le j hj1 hlt) ((frob_mul_le _ _).trans
          (mul_le_mul (hBlock_norm _ _) hv_last_norm (norm_nonneg _) (by positivity)))
          (norm_nonneg _) (by positivity)).trans <| by
            rw [mul_one, one_div_mul_eq_div]; exact le_max_right _ _
  have h_blk_step : ∀ {k₀ : ℕ} (hk₀ : k₀ ≤ d) (j : ℕ) (hlt_j : j < d), k₀ ≤ j → 1 ≤ j →
      ttSketchPopBlock X Φ Ψ ⟨k₀, Nat.lt_succ_of_le hk₀⟩ ⟨j, Nat.lt_succ_of_le hlt_j.le⟩ x *
        A_pop j hlt_j =
      ttSketchPopBlock X Φ Ψ ⟨k₀, Nat.lt_succ_of_le hk₀⟩ ⟨j + 1, Nat.succ_lt_succ hlt_j⟩ x := by
    intro k₀ hk₀ j hlt_j hkj hj1; let idx_j : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hlt_j.le⟩
    dsimp only [A_pop, C_pop, stabCoreSliceSub]; rw [ttSketchPopCoreSlice_submatrix_eq_popBlock]
    simpa only [Matrix.mul_assoc] using ttSketchPopBlock_mul_pinv_block X Φ Ψ
      ⟨k₀, Nat.lt_succ_of_le hk₀⟩ idx_j ⟨j + 1, Nat.succ_lt_succ hlt_j⟩ hkj (Nat.le_succ j)
      (Matrix.isMoorePenroseInverse_pinv (B_pop idx_j)).1
      (by rw [h_bond_rk idx_j hj1 hlt_j, h_rk idx_j hj1 hlt_j]) x
  have hStep_err : ∀ (j : ℕ) (hlt : j < d), 1 ≤ j →
      ‖A_hat j hlt - A_pop j hlt‖ ≤ C_step * (S * τ) := fun j hlt hj1 ↦
    ttSketch_step_err_le r hrL X Φ Ψ B_hat C_hat x (by positivity) hτ_pos.le
      ((by linarith [show 0 ≤ S * τ by positivity] : S * τ ≤ 1).trans
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))))
      h4Sτ_σ hσ_pos hL_S hR_S h_bond_rk h_sigma hj1 hlt
      (by dsimp only [stabCoreSliceSub]
          rw [ttSketchPopCoreSlice_submatrix_eq_popBlock]; exact hBlock_norm _ _)
      (fun a b ↦ hB_err ⟨j, Nat.lt_succ_of_le hlt.le⟩ (by simp; omega) hlt a b)
      (fun s a b ↦ hC_err ⟨j, hlt⟩ s a b)
  have hv_h : ∀ (j : ℕ) (hlt : j < d), 1 ≤ j →
      v_hat j hlt.le = A_hat j hlt * v_hat (j + 1) hlt := fun j hlt _ ↦ by
    dsimp only [v_hat, A_hat]; rw [ttSketchChainSuffix_eq_mul, Matrix.mul_assoc]
  have hv_p : ∀ (j : ℕ) (hlt : j < d), 1 ≤ j →
      v_pop j hlt.le = A_pop j hlt * v_pop (j + 1) hlt := fun j hlt hj1 ↦ by
    dsimp only [v_pop, A_pop, B_pop, C_pop]
    rw [ttSketchChainSuffix_eq_mul, ttSketchBondPinv_pop_eq_pinv hrL X Φ Ψ
      (k := ⟨j, Nat.lt_succ_of_le hlt.le⟩) hj1 hlt (h_bond_rk _ hj1 hlt), Matrix.mul_assoc]
  -- Step 3: Prove uniform suffix-chain norm bound ‖v_hat k‖ ≤ K_prop + 1 by backward induction.
  have hv_hat_le : ∀ (k : ℕ) (hk : k ≤ d), 1 ≤ k → ‖v_hat k hk‖ ≤ K_prop + 1 := by
    intro k hk hk1; generalize hn : d - k = n
    induction n using Nat.strong_induction_on generalizing k with
    | ind n ih =>
      rcases eq_or_lt_of_le hk with hkd | hlt
      · have hvn : ‖v_hat k hk‖ ≤ 1 := by
          clear ih; cases hkd; dsimp only [v_hat]; rw [ttSketchChainSuffix_last]
          simpa only [v_pop, ttSketchChainSuffix_last] using hv_last_norm
        linarith [hKp1]
      · let idx_k : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hlt.le⟩
        let P_k (j : ℕ) (hj : j ≤ d) :
            Matrix (Fin (R idx_k)) (Fin (R ⟨j, Nat.lt_succ_of_le hj⟩)) ℝ :=
          if hkj : j = k then (1 : Matrix (Fin (R idx_k)) (Fin (R idx_k)) ℝ).submatrix id
            (Fin.cast (congrArg R (Fin.ext (by simp [idx_k, hkj]))))
          else (B_pop idx_k).pinv * ttSketchPopBlock X Φ Ψ idx_k ⟨j, Nat.lt_succ_of_le hj⟩ x
        have hPk_k : ∀ hk' : k ≤ d, P_k k hk' = 1 := fun hk' ↦ by
          dsimp only [P_k]; simp only [↓reduceDIte]; ext a b; simp [Matrix.one_apply, Fin.ext_iff]
        have hdiff := duhamel_chain_le A_hat A_pop v_hat v_pop (by simp [v_hat, v_pop]) hv_h hv_p
          (by positivity) hStep_err P_k (K_P := K_prop) (M_v := K_prop + 1)
          (zero_le_one.trans hKp1) k hk1 (fun j hj _ ↦ by
            by_cases hjk : j = k
            · subst hjk; rw [hPk_k hj]
              exact Matrix.isOrthonormalCols_one.spectralNorm_le_one.trans hKp1
            · dsimp only [P_k]; simp only [hjk, ↓reduceDIte]
              exact (Matrix.spectralNorm_le_frobenius_norm _).trans <|
                (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <|
                (mul_le_mul (hPinv_pop_le k hk1 hlt) (hBlock_norm _ _) (norm_nonneg _)
                  (by positivity)).trans <| by rw [one_div_mul_eq_div]; exact le_max_right _ _)
          (fun j hlt_j hkj ↦ by
            have hne : j + 1 ≠ k := by omega
            by_cases hjk : j = k
            · subst hjk; rw [hPk_k hlt_j.le, Matrix.one_mul]
              dsimp only [P_k, A_pop, C_pop, stabCoreSliceSub]
              simp only [hne, ↓reduceDIte, ttSketchPopCoreSlice_submatrix_eq_popBlock]; rfl
            · dsimp only [P_k]; simp only [hjk, hne, ↓reduceDIte, Matrix.mul_assoc]
              exact congrArg ((B_pop idx_k).pinv * ·) (h_blk_step hlt.le j hlt_j hkj (by omega)))
          (fun m₀ hm₀ hkm ↦ ih (d - m₀) (by omega) m₀ hm₀ (by omega) rfl) k hk le_rfl
        rw [hPk_k hk, Matrix.one_mul] at hdiff
        have htri := norm_add_le (v_hat k hk - v_pop k hk) (v_pop k hk)
        rw [sub_add_cancel] at htri
        linarith [hv_pop_le k hk hk1, hdiff.trans ((mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le d k) (by positivity)).trans hboot)]
  -- Step 4: Apply the discrete Duhamel bound at k = 0 and conclude via exact population recovery.
  let idx0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  have hD0 := duhamel_chain_le A_hat A_pop v_hat v_pop (by simp [v_hat, v_pop]) hv_h hv_p
    (by positivity) hStep_err (fun j hj ↦ ttSketchPopBlock X Φ Ψ idx0 ⟨j, Nat.lt_succ_of_le hj⟩ x)
    (K_P := K_slice) (M_v := K_prop + 1) (by positivity) 1 le_rfl
    (fun j hj _ ↦ (Matrix.spectralNorm_le_frobenius_norm _).trans (hBlock_norm _ _))
    (fun j hlt_j hj1 ↦ h_blk_step (Nat.zero_le d) j hlt_j (Nat.zero_le j) hj1)
    (fun m₀ hm₀ _ ↦ hv_hat_le m₀ hm₀ (by omega)) 1 hd le_rfl
  rw [← ttSketchPopCoreSlice_submatrix_eq_popBlock 0 hd x] at hD0
  have hC0_diff := frob_le_of_entry_le (by positivity) hτ_pos.le (hL_S idx0)
    (hR_S ⟨1, Nat.succ_lt_succ hd⟩) fun a b ↦ hC_err ⟨0, hd⟩ (x ⟨0, hd⟩) a b
  have hroot : |(ttSketchFromMoments r hrL B_hat C_hat).eval x -
      (ttSketchFromMoments r hrL B_pop C_pop).eval x| ≤
      (S * τ) * (K_prop + 1) + (d : ℝ) * (K_slice * (C_step * (S * τ)) * (K_prop + 1)) := by
    rw [ttSketchFromMoments_eval_eq_chain r hrL hL0 B_hat C_hat hd x,
      ttSketchFromMoments_eval_eq_chain r hrL hL0 B_pop C_pop hd x, ← Matrix.sub_apply]
    refine (abs_entry_le_frob _ _ _).trans ?_
    rw [show stabCoreSliceSub C_hat 0 hd (x ⟨0, hd⟩) * v_hat 1 hd -
        stabCoreSliceSub C_pop 0 hd (x ⟨0, hd⟩) * v_pop 1 hd =
        (stabCoreSliceSub C_hat 0 hd (x ⟨0, hd⟩) -
          stabCoreSliceSub C_pop 0 hd (x ⟨0, hd⟩)) * v_hat 1 hd +
        stabCoreSliceSub C_pop 0 hd (x ⟨0, hd⟩) * (v_hat 1 hd - v_pop 1 hd) by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((frob_mul_le _ _).trans
      (mul_le_mul hC0_diff (hv_hat_le 1 hd le_rfl) (norm_nonneg _) (by positivity)))
      (hD0.trans <|
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by positivity)))
  rw [← congr_fun
    (ttSketchFromMoments_pop_eval_eq r hrL hL0 hRd hd X Φ Ψ hΦ0 hΨd h_rk h_bond_rk) x]
  exact lt_of_le_of_lt (hroot.trans htot) (half_lt_self hε)

end Perturbation

/-! ### 2. High-Probability Bernstein Sample Complexity -/

section SampleComplexity

/-- Explicit dimension-free sample complexity constant `C_samp(M_sk, S_max, σ_min) > 0` for
high-probability uniform density recovery via empirical TT-sketching. -/
@[expose] noncomputable def ttSketchSampleConst (M_sk : ℝ) (S_max : ℕ) (σ_min : ℝ) : ℝ :=
  let c₀ : ℝ := ttSketchAccuracyConst M_sk S_max σ_min; let M : ℝ := max 1 M_sk
  max (8 * M ^ 4 / c₀ ^ 2) ((8 / 3) * M ^ 2 / c₀)

/-- Definitional expansion of `TensorTrain.ttSketchSampleConst`. -/
theorem ttSketchSampleConst_def (M_sk : ℝ) (S_max : ℕ) (σ_min : ℝ) :
    ttSketchSampleConst M_sk S_max σ_min =
      let c₀ : ℝ := ttSketchAccuracyConst M_sk S_max σ_min; let M : ℝ := max 1 M_sk
      max (8 * M ^ 4 / c₀ ^ 2) ((8 / 3) * M ^ 2 / c₀) := rfl

/-- `TensorTrain.ttSketchSampleConst M_sk S_max σ_min` is strictly positive when `0 < σ_min`. -/
theorem ttSketchSampleConst_pos (M_sk : ℝ) (S_max : ℕ) {σ_min : ℝ} (hσ : 0 < σ_min) :
    0 < ttSketchSampleConst M_sk S_max σ_min := by
  rw [ttSketchSampleConst_def]; have := ttSketchAccuracyConst_pos M_sk S_max hσ; positivity

private lemma bernstein_tail_le_of_sample_bound {B d : ℕ} {M_sk σ_min ε δ₀ τ : ℝ} {S_max : ℕ}
    (hd : 1 ≤ d) (hB1 : 1 ≤ B) (hε : 0 < ε) (hσ : 0 < σ_min) (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 2)
    (hτ : τ = ttSketchAccuracyConst M_sk S_max σ_min * min 1 ε / d)
    (hB : (B : ℝ) ≥ ttSketchSampleConst M_sk S_max σ_min *
      max ((d : ℝ) ^ 2 + d) (((d : ℝ) ^ 2 + ε * d) / ε ^ 2) * Real.log (2 / δ₀)) :
    2 * Real.exp (-(B : ℝ) * τ ^ 2 /
        (2 * ((max 1 M_sk) ^ 4 + (2 / 3) * (max 1 M_sk) ^ 2 * τ))) ≤ δ₀ := by
  set c₀ := ttSketchAccuracyConst M_sk S_max σ_min; set M := max 1 M_sk
  set K := max ((d : ℝ) ^ 2 + d) (((d : ℝ) ^ 2 + ε * d) / ε ^ 2); set L := Real.log (2 / δ₀)
  have hc₀ : 0 < c₀ := ttSketchAccuracyConst_pos M_sk S_max hσ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hδ₀).mpr hδ₀2)
  have hτ_pos : 0 < τ := by rw [hτ]; positivity
  have hd_sq : (d : ℝ) ^ 2 / min 1 ε ^ 2 ≤ K := by
    rcases le_or_gt 1 ε with h | h
    · rw [min_eq_left h, one_pow, div_one]; exact le_trans (by linarith) (le_max_left _ _)
    · rw [min_eq_right h.le]; exact ((div_le_div_iff₀ (sq_pos_of_pos hε)
        (sq_pos_of_pos hε)).mpr (by nlinarith [mul_pos hε hd_pos])).trans (le_max_right _ _)
  have hd_le : (d : ℝ) / min 1 ε ≤ K :=
    ((le_self_pow₀ ((one_le_div (by positivity)).mpr ((min_le_left 1 ε).trans
      (Nat.one_le_cast.mpr hd))) (by decide)).trans_eq (div_pow _ _ 2)).trans hd_sq
  have hK : 0 ≤ K := (div_nonneg (sq_nonneg _) (sq_nonneg _)).trans hd_sq
  have hKM : ∀ {A : ℝ}, A ≤ ttSketchSampleConst M_sk S_max σ_min → A * K * L ≤ B := fun hAm ↦
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAm hK) hL).trans hB
  have hq1 : 8 * M ^ 4 * L / B ≤ τ ^ 2 := by
    rw [show 8 * M ^ 4 * L = (8 * M ^ 4 / c₀ ^ 2 * ((d : ℝ) ^ 2 / min 1 ε ^ 2) * L) *
        (c₀ * min 1 ε / d) ^ 2 by field_simp [hc₀.ne'], div_le_iff₀' hB_pos, hτ]
    exact (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hKM (ttSketchSampleConst_def M_sk S_max σ_min ▸
        le_max_left _ _)) (by positivity))
  have hq2 : (4 / 3) * M ^ 2 * L / B ≤ τ / 2 := by
    have h2 : (8 / 3) * M ^ 2 * L ≤ B * τ := by
      rw [show (8 / 3) * M ^ 2 * L = ((8 / 3) * M ^ 2 / c₀ * ((d : ℝ) / min 1 ε) * L) *
          (c₀ * min 1 ε / d) by field_simp [hc₀.ne'], hτ]
      exact (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (hKM (ttSketchSampleConst_def M_sk S_max σ_min ▸
          le_max_right _ _)) (by positivity))
    rw [div_le_iff₀' hB_pos]; linarith
  have hs1 : Real.sqrt (2 * M ^ 4 * L / B) ≤ τ / 2 := Real.sqrt_le_iff.mpr
    ⟨by positivity, by rw [show 2 * M ^ 4 * L / B = (8 * M ^ 4 * L / B) / 4 by ring,
      show (τ / 2) ^ 2 = τ ^ 2 / 4 by ring]; exact div_le_div_of_nonneg_right hq1 (by norm_num)⟩
  exact ProbabilityTheory.exp_bernstein_le_delta_of_ge_quantile (N := (B : ℝ)) (v := M ^ 4)
    (b := (2 / 3) * M ^ 2) (δ := δ₀) (t := τ) hB_pos (by positivity) (by positivity)
    hδ₀ hδ₀2 (Or.inl (by positivity)) (by convert add_le_add hs1 hq2 using 1 <;> ring)

/-- **High-Probability Uniform Density Recovery Sample Complexity Theorem.** For any discrete
product distribution `pStar` with `1 ≤ d`, full-rank population bond sketches `Φ, Ψ` bounded by
`M_sk` with dimensions bounded by `S_max` and singular values `≥ σ_min > 0`, i.i.d. samples
`samples : Fin B → Ω → ((q : Fin d) → Fin (m q))` satisfy uniform pointwise error `< ε` with
probability `≥ 1 - δ` whenever
`B ≥ C_samp * max (d^2 + d) ((d^2 + ε d) / ε^2) * log (2 * N_mom / δ)`. -/
theorem measureReal_ttSketchEstimator_sup_lt_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {d B : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ}
    (r : Fin (d + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrL : ∀ k : Fin (d + 1), r k ≤ L k) (hL0 : L 0 = 1) (hRd : R (Fin.last d) = 1) (hd : 1 ≤ d)
    {pStar : ((q : Fin d) → Fin (m q)) → ℝ} (hp : ProbabilityTheory.IsProbDist pStar)
    {Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ}
    {Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ}
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨd : ∀ v b, Ψ (Fin.last d) v b = 1)
    {M_sk : ℝ} (hΦ_le : ∀ k a u, |Φ k a u| ≤ M_sk) (hΨ_le : ∀ k v b, |Ψ k v b| ≤ M_sk)
    {S_max : ℕ} (hL_le : ∀ k, L k ≤ S_max) (hR_le : ∀ k, R k ≤ S_max)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (h_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → r k = (prefixUnfolding pStar k.val).rank)
    (h_bond_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
        (ttSketchPopBond pStar Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      σ_min ≤ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1))
    {samples : Fin B → Ω → ((q : Fin d) → Fin (m q))}
    (hmeas : ∀ i, Measurable (samples i)) (hindep : ProbabilityTheory.iIndepFun samples μ)
    (hlaw : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hB_bound : (B : ℝ) ≥ ttSketchSampleConst M_sk S_max σ_min *
      max ((d : ℝ) ^ 2 + d) (((d : ℝ) ^ 2 + ε * d) / ε ^ 2) *
      Real.log (2 * (ttSketchMomentCount d m L R : ℝ) / δ)) :
    1 - δ ≤ μ.real {ω | ∀ x, |pStar x - (ttSketchEstimator r hrL Φ Ψ samples ω).eval x| < ε} := by
  -- Step 1: Set up the finite moment index set ι and verify 1 ≤ B from the sample bound.
  have : MeasureTheory.IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let α := (q : Fin d) → Fin (m q)
  let ι := (Σ k : Fin (d + 1), Fin (L k) × Fin (R k)) ⊕
    (Σ p : Fin d, Fin (m p) × Fin (L p.castSucc) × Fin (R p.succ))
  let s : Finset ι := Finset.univ
  have hs_ne : s.Nonempty := ⟨Sum.inl ⟨Fin.last d, ⟨⟨0, lt_of_lt_of_le (NeZero.pos _) (hrL _)⟩,
    ⟨0, hRd ▸ Nat.one_pos⟩⟩⟩, Finset.mem_univ _⟩
  have hcard : (s.card : ℝ) = (ttSketchMomentCount d m L R : ℝ) := by
    exact_mod_cast (by simp [s, ι, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
      ttSketchMomentCount_def, mul_assoc] : s.card = ttSketchMomentCount d m L R)
  have hM_cnt1 : 1 ≤ (ttSketchMomentCount d m L R : ℝ) :=
    hcard ▸ Nat.one_le_cast.mpr (Finset.Nonempty.card_pos hs_ne)
  have hB1 : 1 ≤ B := by
    have hK : 1 ≤ max ((d : ℝ) ^ 2 + d) (((d : ℝ) ^ 2 + ε * d) / ε ^ 2) :=
      (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; nlinarith : 1 ≤ (d : ℝ) ^ 2 + d).trans
        (le_max_left _ _)
    have hlog := Real.log_le_log zero_lt_two
      (show 2 ≤ 2 * (ttSketchMomentCount d m L R : ℝ) / δ by rw [le_div_iff₀ hδ]; nlinarith)
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos (mul_pos
      (ttSketchSampleConst_pos M_sk S_max hσ_pos) (by linarith))
      (lt_of_lt_of_le (Real.log_pos one_lt_two) hlog)) hB_bound))
  -- Step 2: Define bounded sketch observables φ and identify the pushforward measure ν_p.
  let φ : ι → α → ℝ := fun
    | Sum.inl ⟨k, a, b⟩, x => Φ k a (fun q ↦ x q.val) * Ψ k (fun q ↦ x q.val) b
    | Sum.inr ⟨p, sv, a, b⟩, x =>
        if x p = sv then Φ p.castSucc a (fun q ↦ x q.val) * Ψ p.succ (fun q ↦ x q.val) b else 0
  let M : ℝ := max 1 M_sk
  have hφ_le : ∀ j : ι, ∀ x : α, |φ j x| ≤ M ^ 2 := fun j x ↦ by
    have hb {k₁ k₂} (a : Fin (L k₁)) (u : PrefixIdx m k₁.val) (v : SuffixIdx m k₂.val)
        (b : Fin (R k₂)) : |Φ k₁ a u * Ψ k₂ v b| ≤ M ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul ((hΦ_le k₁ a u).trans (le_max_right _ _))
        ((hΨ_le k₂ v b).trans (le_max_right _ _)) (abs_nonneg _) (by positivity)
    rcases j with ⟨k, a, b⟩ | ⟨p, sv, a, b⟩
    · exact hb a _ _ b
    · dsimp only [φ]; split_ifs <;> [exact hb a _ _ b; simpa using sq_nonneg M]
  let ν_p : MeasureTheory.Measure α :=
    MeasureTheory.Measure.count.withDensity (fun x ↦ ENNReal.ofReal (pStar x))
  have h_law_ν : ∀ i, μ.map (samples i) = ν_p := fun i ↦
    MeasureTheory.Measure.ext_of_singleton fun x ↦ by
      rw [MeasureTheory.Measure.map_apply (hmeas i) (.singleton x),
        MeasureTheory.withDensity_apply _ (.singleton x), MeasureTheory.lintegral_singleton,
        MeasureTheory.Measure.count_singleton, mul_one, ← hlaw i x,
        MeasureTheory.ofReal_measureReal]
  have : MeasureTheory.IsProbabilityMeasure ν_p := ⟨by
    rw [← h_law_ν ⟨0, hB1⟩, MeasureTheory.Measure.map_apply (hmeas _) MeasurableSet.univ,
      Set.preimage_univ, MeasureTheory.measure_univ]⟩
  have h_int_p : ∀ f : α → ℝ, ∫ x, f x * 1 ∂ν_p = ∑ x : α, pStar x * f x := fun f ↦ by
    simp only [mul_one, MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, MeasureTheory.measureReal_def, show ν_p {x} = μ (samples ⟨0, hB1⟩ ⁻¹' {x}) by
        rw [← h_law_ν ⟨0, hB1⟩, MeasureTheory.Measure.map_apply (hmeas _) (.singleton x)],
      ← MeasureTheory.measureReal_def, hlaw, mul_comm]
  have h_int_sq : ∀ j : ι, ∫ x, (φ j x) ^ 2 ∂ν_p ≤ M ^ 4 := fun j ↦
    (MeasureTheory.integral_mono_ae .of_finite (MeasureTheory.integrable_const (M ^ 4))
      (.of_forall fun x ↦ (sq_abs (φ j x)).symm ▸ (pow_le_pow_left₀ (abs_nonneg _)
        (hφ_le j x) 2).trans_eq (by ring))).trans (by simp)
  -- Step 3: Apply the empirical density Bernstein union bound to bound μ.real E_bad ≤ δ.
  set τ : ℝ := ttSketchAccuracyConst M_sk S_max σ_min * min 1 ε / d
  have hτ_pos : 0 < τ := by have := ttSketchAccuracyConst_pos M_sk S_max hσ_pos; positivity
  have hbern := ProbabilityTheory.measureReal_sup'_abs_empiricalMean_sub_ge_le hs_ne
    (φ := φ) (p := fun _ ↦ (1 : ℝ)) (M_φ := M ^ 2) (M_p := 1) (t := τ) hB1 hindep
    (fun i ↦ (hmeas i).aemeasurable)
    (fun i ↦ by rw [show (fun _ : α ↦ ENNReal.ofReal 1) = (1 : α → ENNReal) from
      funext fun _ ↦ ENNReal.ofReal_one, MeasureTheory.withDensity_one]; exact h_law_ν i)
    Measurable.of_discrete.aemeasurable
    (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ le_rfl)
    (fun _ _ ↦ Measurable.of_discrete) (fun j _ ↦ .of_forall fun x ↦ hφ_le j x)
    (fun _ _ ↦ .of_finite) hτ_pos.le
  have htail := bernstein_tail_le_of_sample_bound hd hB1 hε hσ_pos (div_pos hδ (by positivity))
    ((div_le_self hδ.le hM_cnt1).trans (hδ1.trans one_le_two)) rfl <| by
      rwa [show 2 / (δ / (ttSketchMomentCount d m L R : ℝ)) =
        2 * (ttSketchMomentCount d m L R : ℝ) / δ by rw [div_div_eq_mul_div, mul_comm]]
  let E_bad : Set Ω := {ω | τ ≤ s.sup' hs_ne fun j ↦
    |ProbabilityTheory.empiricalMean samples (φ j) ω - ∫ x, φ j x * 1 ∂ν_p|}
  have hE_bad_le : μ.real E_bad ≤ δ := hbern.trans ((Finset.sum_le_sum fun j _ ↦ by
    have hden : 0 < 2 * (1 * ∫ x, (φ j x) ^ 2 ∂ν_p + 2 / 3 * M ^ 2 * τ) := by
      have : 0 ≤ ∫ x, (φ j x) ^ 2 ∂ν_p := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two).trans htail
    simpa only [neg_div, neg_mul] using neg_le_neg
      (div_le_div_of_nonneg_left (by positivity) hden (by linarith [h_int_sq j]))).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; exact (mul_div_cancel₀ δ (by positivity)).le)
  have hE_bad_meas : MeasurableSet E_bad := by
    rw [show E_bad = ⋃ j ∈ s, {ω | τ ≤ |ProbabilityTheory.empiricalMean samples (φ j) ω -
        ∫ x, φ j x * 1 ∂ν_p|} by ext ω; simp [E_bad, Finset.le_sup'_iff]]
    refine Finset.measurableSet_biUnion s fun j _ ↦ measurableSet_le measurable_const ?_
    simp_rw [ProbabilityTheory.empiricalMean_def]
    exact continuous_abs.measurable.comp (((Finset.measurable_sum Finset.univ fun i _ ↦
      (Measurable.of_discrete (f := φ j)).comp (hmeas i)).const_mul (B : ℝ)⁻¹).sub_const _)
  -- Step 4: On E_badᶜ, invoke the deterministic Duhamel perturbation theorem and conclude.
  have hE_good_sub : E_badᶜ ⊆
      {ω | ∀ x, |pStar x - (ttSketchEstimator r hrL Φ Ψ samples ω).eval x| < ε} := fun ω hω x ↦ by
    have hj_le : ∀ j : ι, |ProbabilityTheory.empiricalMean samples (φ j) ω -
        ∫ x, φ j x * 1 ∂ν_p| ≤ τ := fun j ↦ (s.le_sup' (fun j ↦
      |ProbabilityTheory.empiricalMean samples (φ j) ω - ∫ x, φ j x * 1 ∂ν_p|)
      (Finset.mem_univ j)).trans (lt_of_not_ge fun hle ↦ hω hle).le
    rw [abs_sub_comm]; refine abs_ttSketchFromMoments_eval_sub_le r hrL hL0 hRd hd
      (by simpa [abs_of_nonneg (hp.nonneg _)] using hp.sum_eq_one.le) hΦ0 hΨd hΦ_le hΨ_le
      hL_le hR_le hσ_pos h_rk h_bond_rk h_sigma hε (fun k _ _ a b ↦ by
        simpa only [ttSketchEmpiricalBond_apply, h_int_p, ttSketchPopBond_apply,
          show ∀ y, pStar y * φ (Sum.inl ⟨k, a, b⟩) y =
            pStar y * Φ k a (fun q ↦ y q.val) * Ψ k (fun q ↦ y q.val) b from
              fun y ↦ by dsimp only [φ]; ring] using hj_le (Sum.inl ⟨k, a, b⟩))
      (fun p sv a b ↦ by
        have heq : ∫ y, φ (Sum.inr ⟨p, sv, a, b⟩) y * 1 ∂ν_p =
            ttSketchPopCoreSlice pStar Φ Ψ p sv a b := by
          rw [h_int_p, ttSketchPopCoreSlice_apply]
          exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [φ]; split_ifs <;> ring
        simpa only [ttSketchEmpiricalCoreSlice_apply, heq] using hj_le (Sum.inr ⟨p, sv, a, b⟩)) x
  exact (show 1 - δ ≤ μ.real E_badᶜ by
    rw [MeasureTheory.measureReal_compl hE_bad_meas,
      show μ.real Set.univ = 1 by simp [MeasureTheory.measureReal_def]]; linarith).trans
    (MeasureTheory.measureReal_mono hE_good_sub)

/-- **Small-Accuracy `((d^2 + ε d) / ε^2)` Bernstein Sample Complexity Corollary.** When
`0 < ε ≤ 1`, `max (d^2 + d) ((d^2 + ε d) / ε^2) = (d^2 + ε d) / ε^2`. -/
theorem measureReal_ttSketchEstimator_sup_lt_ge_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {d B : ℕ} {m : Fin d → ℕ} {L R : Fin (d + 1) → ℕ}
    (r : Fin (d + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrL : ∀ k : Fin (d + 1), r k ≤ L k) (hL0 : L 0 = 1) (hRd : R (Fin.last d) = 1) (hd : 1 ≤ d)
    {pStar : ((q : Fin d) → Fin (m q)) → ℝ} (hp : ProbabilityTheory.IsProbDist pStar)
    {Φ : (k : Fin (d + 1)) → Matrix (Fin (L k)) (PrefixIdx m k.val) ℝ}
    {Ψ : (k : Fin (d + 1)) → Matrix (SuffixIdx m k.val) (Fin (R k)) ℝ}
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨd : ∀ v b, Ψ (Fin.last d) v b = 1)
    {M_sk : ℝ} (hΦ_le : ∀ k a u, |Φ k a u| ≤ M_sk) (hΨ_le : ∀ k v b, |Ψ k v b| ≤ M_sk)
    {S_max : ℕ} (hL_le : ∀ k, L k ≤ S_max) (hR_le : ∀ k, R k ≤ S_max)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (h_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → r k = (prefixUnfolding pStar k.val).rank)
    (h_bond_rk : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
        (ttSketchPopBond pStar Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      σ_min ≤ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1))
    {samples : Fin B → Ω → ((q : Fin d) → Fin (m q))}
    (hmeas : ∀ i, Measurable (samples i)) (hindep : ProbabilityTheory.iIndepFun samples μ)
    (hlaw : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hB_bound : (B : ℝ) ≥ ttSketchSampleConst M_sk S_max σ_min *
      (((d : ℝ) ^ 2 + ε * d) / ε ^ 2) *
      Real.log (2 * (ttSketchMomentCount d m L R : ℝ) / δ)) :
    1 - δ ≤ μ.real {ω | ∀ x, |pStar x - (ttSketchEstimator r hrL Φ Ψ samples ω).eval x| < ε} :=
  measureReal_ttSketchEstimator_sup_lt_ge r hrL hL0 hRd hd hp hΦ0 hΨd hΦ_le hΨ_le hL_le hR_le
    hσ_pos h_rk h_bond_rk h_sigma hmeas hindep hlaw hε hδ hδ1 <| by
      rwa [max_eq_right <| (le_div_iff₀ (sq_pos_of_pos hε)).mpr <| by
        have hε_sq : ε ^ 2 ≤ ε := sq ε ▸ mul_le_of_le_one_right hε.le hε1
        have hd1 : (d : ℝ) ^ 2 * ε ^ 2 ≤ (d : ℝ) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left hε_sq (Nat.cast_nonneg d)]]

end SampleComplexity

end TensorTrain
