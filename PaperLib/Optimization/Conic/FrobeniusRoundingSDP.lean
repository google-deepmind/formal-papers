module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.SpectralPart
import PaperLib.Optimization.Conic.HyperplaneRounding
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Frobenius-Norm Goemans–Williamson Rounding and Variational PSD Certificate

Quadratic lower-approximation bounds for $\frac{2}{\pi}\arcsin(t)$, a Frobenius-regularized
Goemans–Williamson hyperplane-rounding bound for positive-semidefinite matrices with bounded
diagonal, and a variational spectral-energy proof of the dual PSD certificate under standard Lean
axioms.

## Main results

- `PaperLib.Optimization.abs_arcsin_sub_le_three_halves_sq`: quadratic error bound
  $|\arcsin t - t| \le \frac{3}{2} t^2$ on $[-1, 1]$.
- `PaperLib.Optimization.abs_two_div_pi_arcsin_sub_le_sq`: rescaled bound
  $|\frac{2}{\pi}\arcsin t - \frac{2}{\pi} t| \le t^2$ on $[-1, 1]$.
- `PaperLib.Optimization.trace_mul_sub_frob_le_of_posSemidef_diag_le_one`: Frobenius-penalized SDP
  rounding inequality $\mathrm{tr}(W^\top X) - \mathrm{tr}(X^\top X) \le \frac{\pi}{2} B$ for
  symmetric zero-diagonal `W` with entries in `[-1, 1]` and PSD `X` with `X i i ≤ 1`.
- `PaperLib.Optimization.exists_diag_posSemidef_frob_certificate`: variational existence of `y ≥ 0`
  and `R ≽ 0` with `R i i ≤ 2`, `diagonal y - W + R ≽ 0`, and
  `∑ i, y i + (1 / 4) * (Rᵀ * R).trace ≤ (Real.pi / 2) * B`.

## References

* M. X. Goemans and D. P. Williamson, *Improved approximation algorithms for maximum cut and
  satisfiability problems using semidefinite programming*, J. Assoc. Comput. Mach. 42 (1995),
  no. 6, 1115–1145, doi:10.1145/227683.227684.
* E. Räty, B. Sudakov, and I. Tomon, *Positive discrepancy, MaxCut, and eigenvalues of graphs*,
  Trans. Amer. Math. Soc. 379 (2026), 2111–2140.
* Leyou Xu, Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, arXiv:2610.02681
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### 1. Quadratic Arcsine Approximation Bounds -/

private lemma abs_arcsin_sub_le_sq_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arcsin t - t| ≤ t ^ 2 := by
  have hle : t ≤ Real.arcsin t := by
    have hsin : Real.sin (Real.arcsin t) = t := Real.sin_arcsin (by linarith [ht.1]) ht.2
    have harc_nn : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.mpr ht.1
    simpa [hsin] using Real.sin_le harc_nn
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  by_cases h78 : (7 / 8 : ℝ) ≤ t
  · have hpi : Real.arcsin t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two t
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  · have ht_le : t ≤ 7 / 8 := le_of_not_ge h78
    let f : ℝ → ℝ := fun x ↦ x + x ^ 2 - Real.arcsin x
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (7 / 8)) := by
      refine Continuous.continuousOn ?_
      fun_prop
    have hf_hasDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) (7 / 8),
        HasDerivAt f (1 + 2 * x - 1 / Real.sqrt (1 - x ^ 2)) x := fun x hx ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + y ^ 2) (1 + 2 * x) x :=
        ((hasDerivAt_id' x).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      exact h1.sub (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2]))
    have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc (0 : ℝ) (7 / 8))) := by
      intro x hx
      rw [interior_Icc] at hx
      exact (hf_hasDeriv x hx).differentiableAt.differentiableWithinAt
    have hf_deriv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (7 / 8)), 0 ≤ deriv f x := by
      intro x hx
      rw [interior_Icc] at hx
      rw [(hf_hasDeriv x hx).deriv, sub_nonneg]
      have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
      rw [div_le_iff₀ hsqrt_pos]
      have hpoly : 1 ≤ (1 + 2 * x) ^ 2 * (1 - x ^ 2) := by
        have hx2 : x ^ 2 ≤ 49 / 64 := by nlinarith [hx.1, hx.2]
        have hx3 : x ^ 3 ≤ 343 / 512 := by nlinarith [hx.1, hx.2]
        nlinarith [hx.1, hx.2]
      have hsq : (1 : ℝ) ^ 2 ≤ ((1 + 2 * x) * Real.sqrt (1 - x ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mx.le]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num)
        (mul_nonneg (by linarith [hx.1]) hsqrt_pos.le) hsq
    have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (7 / 8)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf_cont hf_diff hf_deriv
    have hf0 : f 0 = 0 := by simp [f]
    have hft : f 0 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht.1, ht_le⟩ ht.1
    rw [hf0] at hft
    dsimp only [f] at hft
    linarith

private lemma abs_arcsin_sub_le_sq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.arcsin t - t| ≤ t ^ 2 := by
  by_cases h0 : 0 ≤ t
  · exact abs_arcsin_sub_le_sq_nonneg ⟨h0, ht.2⟩
  · have hneg : -t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.1]⟩
    have h := abs_arcsin_sub_le_sq_nonneg hneg
    rw [Real.arcsin_neg] at h
    simpa only [show -Real.arcsin t - -t = -(Real.arcsin t - t) by ring, abs_neg, neg_sq] using h

/-- Quadratic error bound `|Real.arcsin t - t| ≤ (3 / 2) * t ^ 2` on `[-1, 1]`. -/
theorem abs_arcsin_sub_le_three_halves_sq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.arcsin t - t| ≤ (3 / 2 : ℝ) * t ^ 2 :=
  (abs_arcsin_sub_le_sq ht).trans (by nlinarith [sq_nonneg t])

/-- Rescaled quadratic arcsine bound `|(2 / π) * arcsin t - (2 / π) * t| ≤ t ^ 2` on `[-1, 1]`. -/
theorem abs_two_div_pi_arcsin_sub_le_sq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(2 / Real.pi) * Real.arcsin t - (2 / Real.pi) * t| ≤ t ^ 2 := by
  have hpi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hpi_pos]
  calc (2 / Real.pi) * |Real.arcsin t - t|
      ≤ (2 / Real.pi) * ((3 / 2 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_arcsin_sub_le_three_halves_sq ht) hpi_pos.le
    _ = (3 / Real.pi) * t ^ 2 := by ring
    _ ≤ 1 * t ^ 2 :=
          mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).mpr Real.pi_gt_three.le)
            (sq_nonneg t)
    _ = t ^ 2 := one_mul _

/-! ### 2. Frobenius-Regularized Goemans–Williamson Rounding Bound -/

private lemma measurable_hyperplaneRound_eval {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (i : ι) : Measurable (fun r : κ → ℝ ↦ hyperplaneRound V r i) := by
  have hdot : Measurable (fun r : κ → ℝ ↦ dotProduct (fun k ↦ V k i) r) := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  simp_rw [hyperplaneRound_apply, hyperplaneSign_def]
  exact Measurable.ite (measurableSet_le measurable_const hdot) measurable_const measurable_const

private lemma expectedHyperplaneQubo_le_of_forall {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) {B : ℝ}
    (hcut : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (W *ᵥ σ) ≤ B) :
    expectedHyperplaneQubo W V ≤ B := by
  rw [expectedHyperplaneQubo_def]
  have hmeas : Measurable (fun r : EuclideanSpace ℝ κ ↦
      dotProduct (hyperplaneRound V r.ofLp) (W *ᵥ hyperplaneRound V r.ofLp)) := by
    have hm : Measurable (fun r : κ → ℝ ↦
        dotProduct (hyperplaneRound V r) (W *ᵥ hyperplaneRound V r)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun i _ ↦
        (measurable_hyperplaneRound_eval V i).mul
          (Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul (measurable_hyperplaneRound_eval V j))
    exact hm.comp (PiLp.continuous_ofLp 2 _).measurable
  have hint : Integrable (fun r : EuclideanSpace ℝ κ ↦
      dotProduct (hyperplaneRound V r.ofLp) (W *ᵥ hyperplaneRound V r.ofLp))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ i : ι, ∑ j : ι, |W i j|) ?_
    refine ae_of_all _ fun r ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : |hyperplaneRound V r.ofLp i| = 1 := by
      rw [hyperplaneRound_apply]; exact abs_hyperplaneSign _
    have h2 : |hyperplaneRound V r.ofLp j| = 1 := by
      rw [hyperplaneRound_apply]; exact abs_hyperplaneSign _
    rw [abs_mul, abs_mul, h1, h2]; simp
  have hpt : ∀ r : EuclideanSpace ℝ κ,
      dotProduct (hyperplaneRound V r.ofLp) (W *ᵥ hyperplaneRound V r.ofLp) ≤ B :=
    fun r ↦ hcut (hyperplaneRound V r.ofLp) fun i ↦ by
      rw [hyperplaneRound_apply]; exact hyperplaneSign_mem_pair _
  calc ∫ r : EuclideanSpace ℝ κ,
        dotProduct (hyperplaneRound V r.ofLp) (W *ᵥ hyperplaneRound V r.ofLp)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ))
      ≤ ∫ _, B ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)) :=
          integral_mono hint (integrable_const B) hpt
    _ = B := by simp

private lemma trace_transpose_mul_eq_sum {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (Aᵀ * B).trace = ∑ i : ι, ∑ j : ι, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Frobenius-penalized Goemans–Williamson SDP rounding bound: for real Hermitian `W` with zero
diagonal and `|W i j| ≤ 1`, and positive semidefinite `X` with `X i i ≤ 1`,
`(Wᵀ * X).trace - (Xᵀ * X).trace ≤ (Real.pi / 2) * B` whenever all binary cut values of `W`
are at most `B`. -/
theorem trace_mul_sub_frob_le_of_posSemidef_diag_le_one {ι : Type*} [Fintype ι]
    {W X : Matrix ι ι ℝ} (hW : W.IsHermitian) (hdiagW : ∀ i, W i i = 0)
    (hbd : ∀ i j, |W i j| ≤ 1) (hX : X.PosSemidef) (hdiagX : ∀ i, X i i ≤ 1) {B : ℝ}
    (hcut : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (W *ᵥ σ) ≤ B) :
    (Wᵀ * X).trace - (Xᵀ * X).trace ≤ (Real.pi / 2) * B := by
  classical
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hX
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  let V : Matrix (ι ⊕ ι) ι ℝ := Matrix.of fun k j ↦
    Sum.elim (fun i ↦ A i j) (fun i ↦ if i = j then Real.sqrt (1 - X j j) else 0) k
  have hV_inl : ∀ k j : ι, V (Sum.inl k) j = A k j := fun _ _ ↦ rfl
  have hV_inr : ∀ k j : ι, V (Sum.inr k) j = if k = j then Real.sqrt (1 - X j j) else 0 :=
    fun _ _ ↦ rfl
  have hVtV_eq : ∀ i j : ι, (Vᵀ * V) i j =
      X i j + (if i = j then 1 - X i i else 0) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, hV_inl, hV_inr]
    have h1 : ∑ k : ι, A k i * A k j = X i j := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hA.symm i) j
    have h2 : ∑ k : ι, (if k = i then Real.sqrt (1 - X i i) else 0) *
        (if k = j then Real.sqrt (1 - X j j) else 0) =
        if i = j then 1 - X i i else 0 := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp [Real.mul_self_sqrt (sub_nonneg.mpr (hdiagX i))]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    rw [h1, h2]
  have hV_diag : ∀ i : ι, (Vᵀ * V) i i = 1 := fun i ↦ by
    rw [hVtV_eq i i]; simp
  have hVtV_bd : ∀ i j : ι, |(Vᵀ * V) i j| ≤ 1 := fun i j ↦ by
    have hcs : ((Vᵀ * V) i j) ^ 2 ≤ (Vᵀ * V) i i * (Vᵀ * V) j j := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ V k i) (fun k ↦ V k j)
    rw [hV_diag i, hV_diag j, mul_one, ← sq_abs] at hcs
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le_one
      (by simpa only [one_pow] using hcs)
  have hX_diag_nn : ∀ i : ι, 0 ≤ X i i := fun i ↦ by
    have h1 : X i i = ∑ k : ι, (A k i) ^ 2 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hA i) i
    rw [h1]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hX_bd : ∀ i j : ι, X i j ∈ Set.Icc (-1 : ℝ) 1 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact ⟨by linarith [hX_diag_nn i], hdiagX i⟩
    · have heq : (Vᵀ * V) i j = X i j := by rw [hVtV_eq i j]; simp [hij]
      rw [← heq]
      exact abs_le.mp (hVtV_bd i j)
  have hexp_eq : expectedHyperplaneQubo W V =
      ∑ i : ι, ∑ j : ι, W i j * ((2 / Real.pi) * Real.arcsin (X i j)) := by
    rw [expectedHyperplaneQubo_eq_arccos_sum W hV_diag]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hdiagW i]
    · have heq : (Vᵀ * V) i j = X i j := by rw [hVtV_eq i j]; simp [hij]
      rw [heq, Real.arccos_eq_pi_div_two_sub_arcsin]
      field_simp [Real.pi_ne_zero]; ring
  have hexp_le : expectedHyperplaneQubo W V ≤ B :=
    expectedHyperplaneQubo_le_of_forall W V hcut
  have hWt : Wᵀ = W := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.eq
  have hXt : Xᵀ = X := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.1.eq
  have hWX_tr : (Wᵀ * X).trace = ∑ i : ι, ∑ j : ι, W i j * X i j := by
    rw [hWt]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hXji : X j i = X i j := by
      simpa [Matrix.transpose_apply] using (congrFun (congrFun hXt j) i).symm
    rw [hXji]
  have hdiff_le : (2 / Real.pi) * (Wᵀ * X).trace - expectedHyperplaneQubo W V ≤
      (2 / Real.pi) * (Xᵀ * X).trace := by
    rw [hWX_tr, trace_transpose_mul_eq_sum X X, hexp_eq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hterm_eq : (2 / Real.pi) * (W i j * X i j) -
        W i j * ((2 / Real.pi) * Real.arcsin (X i j)) =
        -W i j * ((2 / Real.pi) * Real.arcsin (X i j) - (2 / Real.pi) * X i j) := by ring
    rw [hterm_eq]
    have hpi_pos : (0 : ℝ) ≤ 2 / Real.pi := by positivity
    have harc : |(2 / Real.pi) * Real.arcsin (X i j) - (2 / Real.pi) * X i j| ≤
        (2 / Real.pi) * (X i j) ^ 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hpi_pos]
      exact mul_le_mul_of_nonneg_left (abs_arcsin_sub_le_sq (hX_bd i j)) hpi_pos
    calc -W i j * ((2 / Real.pi) * Real.arcsin (X i j) - (2 / Real.pi) * X i j)
        ≤ |-W i j * ((2 / Real.pi) * Real.arcsin (X i j) - (2 / Real.pi) * X i j)| :=
            le_abs_self _
      _ = |W i j| * |(2 / Real.pi) * Real.arcsin (X i j) - (2 / Real.pi) * X i j| := by
            rw [abs_mul, abs_neg]
      _ ≤ 1 * ((2 / Real.pi) * (X i j) ^ 2) :=
            mul_le_mul (hbd i j) harc (abs_nonneg _) zero_le_one
      _ = (2 / Real.pi) * (X i j * X i j) := by rw [one_mul, sq]
  have hmain : (2 / Real.pi) * ((Wᵀ * X).trace - (Xᵀ * X).trace) ≤ B := by linarith
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  calc (Wᵀ * X).trace - (Xᵀ * X).trace
      = (Real.pi / 2) * ((2 / Real.pi) * ((Wᵀ * X).trace - (Xᵀ * X).trace)) := by
          field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi / 2) * B := mul_le_mul_of_nonneg_left hmain hpi2_pos.le

/-! ### 3. Variational Existence of Dual Frobenius-Bounded PSD Certificate -/

private lemma continuous_posSquareEnergy_sub_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    Continuous (fun y : ι → ℝ ↦ (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy) := by
  have hsqrt_cont : Continuous (fun y : ι → ℝ ↦
      Real.sqrt (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hbound : ∀ y : ι → ℝ,
        |Real.sqrt (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy -
          Real.sqrt (hW.sub (Matrix.isHermitian_diagonal z)).posSquareEnergy| ≤
          Real.sqrt (∑ i : ι, (z i - y i) ^ 2) := fun y ↦ by
      have h := (hW.sub (Matrix.isHermitian_diagonal y)).abs_sqrt_posSquareEnergy_sub_le
        (hW.sub (Matrix.isHermitian_diagonal z))
      have hdiff : ((W - Matrix.diagonal y) - (W - Matrix.diagonal z)) =
          Matrix.diagonal (z - y) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have htr : ((Matrix.diagonal (z - y))ᵀ * Matrix.diagonal (z - y)).trace =
          ∑ i : ι, (z i - y i) ^ 2 := by
        simp [Matrix.trace, Matrix.diag_apply, sq]
      rwa [hdiff, htr] at h
    have hsum_tend : Tendsto (fun y : ι → ℝ ↦ Real.sqrt (∑ i : ι, (z i - y i) ^ 2))
        (𝓝 z) (𝓝 0) := by
      have hc : Continuous (fun y : ι → ℝ ↦ Real.sqrt (∑ i : ι, (z i - y i) ^ 2)) := by
        fun_prop
      have h0 : Real.sqrt (∑ i : ι, (z i - z i) ^ 2) = 0 := by simp
      simpa only [h0] using (hc.continuousAt (x := z)).tendsto
    have habs_tend : Tendsto (fun y : ι → ℝ ↦
        |Real.sqrt (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy -
          Real.sqrt (hW.sub (Matrix.isHermitian_diagonal z)).posSquareEnergy|)
        (𝓝 z) (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) hbound hsum_tend
    have hdiff_tend : Tendsto (fun y : ι → ℝ ↦
        Real.sqrt (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy -
          Real.sqrt (hW.sub (Matrix.isHermitian_diagonal z)).posSquareEnergy)
        (𝓝 z) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tend)
    have hres := hdiff_tend.add_const
      (Real.sqrt (hW.sub (Matrix.isHermitian_diagonal z)).posSquareEnergy)
    rw [zero_add] at hres
    exact hres.congr' (Eventually.of_forall fun y ↦ by ring)
  have hsq : (fun y : ι → ℝ ↦ (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy) =
      fun y : ι → ℝ ↦ (Real.sqrt (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy) ^ 2 := by
    ext y
    exact (Real.sq_sqrt (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy_nonneg).symm
  rw [hsq]
  exact hsqrt_cont.pow 2

private lemma trace_posPart_mul_diagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (i : ι) (c : ℝ) :
    (hQ.posPartᵀ * Matrix.diagonal (c • (Pi.single i (1 : ℝ) : ι → ℝ))).trace =
      c * hQ.posPart i i := by
  rw [hQ.posPart_transpose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp [mul_comm]

private lemma trace_sq_diagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (c : ℝ) :
    ((Matrix.diagonal (c • (Pi.single i (1 : ℝ) : ι → ℝ)))ᵀ *
      Matrix.diagonal (c • (Pi.single i (1 : ℝ) : ι → ℝ))).trace = c ^ 2 := by
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace,
    Matrix.diag_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp [sq]

/-- Variational existence of a dual Frobenius-bounded PSD certificate: for real Hermitian `W`
with zero diagonal and `|W i j| ≤ 1`, and binary cut upper bound `B ≥ 0`, there exist `y ≥ 0`
and `R ≽ 0` with `R i i ≤ 2`, `diagonal y - W + R ≽ 0`, and
`(∑ i, y i) + (1 / 4) * (Rᵀ * R).trace ≤ (Real.pi / 2) * B`. -/
theorem exists_diag_posSemidef_frob_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (hdiagW : ∀ i, W i i = 0)
    (hbd : ∀ i j, |W i j| ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hcut : ∀ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (W *ᵥ σ) ≤ B) :
    ∃ (y : ι → ℝ) (R : Matrix ι ι ℝ),
      (∀ i, 0 ≤ y i) ∧ R.PosSemidef ∧ (∀ i, R i i ≤ 2) ∧
      (Matrix.diagonal y - W + R).PosSemidef ∧
      (∑ i, y i) + (1 / 4 : ℝ) * (Rᵀ * R).trace ≤ (Real.pi / 2) * B := by
  by_cases hEmpty : IsEmpty ι
  · refine ⟨0, 0, fun i ↦ IsEmpty.elim hEmpty i, Matrix.PosSemidef.zero,
        fun i ↦ IsEmpty.elim hEmpty i, ?_, ?_⟩
    · have hzero : Matrix.diagonal (0 : ι → ℝ) - W + 0 = 0 := by
        ext i; exact IsEmpty.elim hEmpty i
      rw [hzero]
      exact Matrix.PosSemidef.zero
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.transpose_zero,
        Matrix.trace_zero, mul_zero, add_zero]
      positivity
  · let Φ : (ι → ℝ) → ℝ := fun y ↦
      (∑ i, y i) + (1 / 4 : ℝ) * (hW.sub (Matrix.isHermitian_diagonal y)).posSquareEnergy
    let M₀ : ℝ := Φ 0 + 1
    let K : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) M₀
    have hΦ0_nn : 0 ≤ Φ 0 := by
      dsimp only [Φ]
      have he := (hW.sub (Matrix.isHermitian_diagonal (0 : ι → ℝ))).posSquareEnergy_nonneg
      simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add]
      positivity
    have h0_mem : (0 : ι → ℝ) ∈ K := fun i _ ↦ by
      simp only [Pi.zero_apply]
      exact ⟨le_rfl, by linarith [hΦ0_nn]⟩
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hΦ_cont : Continuous Φ := by
      refine Continuous.add ?_ (continuous_const.mul (continuous_posSquareEnergy_sub_diagonal hW))
      fun_prop
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_mem⟩ hΦ_cont.continuousOn
    have hy₀_nn : ∀ i, 0 ≤ y₀ i := fun i ↦ (hy₀_mem i (Set.mem_univ i)).1
    have hΦ_le_0 : Φ y₀ ≤ Φ 0 := hy₀_min h0_mem
    have hy₀_le_Φ0 : ∀ i, y₀ i ≤ Φ 0 := fun i ↦ by
      have hsi : y₀ i ≤ ∑ j, y₀ j :=
        Finset.single_le_sum (fun j _ ↦ hy₀_nn j) (Finset.mem_univ i)
      have hEnn : 0 ≤ (1 / 4 : ℝ) *
          (hW.sub (Matrix.isHermitian_diagonal y₀)).posSquareEnergy :=
        mul_nonneg (by norm_num)
          (hW.sub (Matrix.isHermitian_diagonal y₀)).posSquareEnergy_nonneg
      dsimp only [Φ] at hΦ_le_0 ⊢
      simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at hΦ_le_0 ⊢
      linarith
    let hQ : (W - Matrix.diagonal y₀).IsHermitian := hW.sub (Matrix.isHermitian_diagonal y₀)
    let R : Matrix ι ι ℝ := hQ.posPart
    have hpert : ∀ (i : ι) (δ : ℝ), y₀ + δ • (Pi.single i (1 : ℝ) : ι → ℝ) ∈ K →
        0 ≤ δ * (1 - (1 / 2 : ℝ) * R i i) + (1 / 4 : ℝ) * δ ^ 2 := fun i δ hmem ↦ by
      let S : Matrix ι ι ℝ := Matrix.diagonal ((-δ) • (Pi.single i (1 : ℝ) : ι → ℝ))
      have hS : S.IsHermitian := Matrix.isHermitian_diagonal _
      have hmat : W - Matrix.diagonal (y₀ + δ • (Pi.single i (1 : ℝ) : ι → ℝ)) =
          (W - Matrix.diagonal y₀) + S := by
        ext a b
        by_cases hab : a = b <;> simp [S, hab]; ring
      have hadd := hQ.posSquareEnergy_add_le hS
      have hEq : (hQ.add hS).posSquareEnergy =
          (hW.sub (Matrix.isHermitian_diagonal
            (y₀ + δ • (Pi.single i (1 : ℝ) : ι → ℝ)))).posSquareEnergy := by
        congr 1; exact hmat.symm
      rw [hEq] at hadd
      rw [trace_posPart_mul_diagonal_single hQ i (-δ), trace_sq_diagonal_single i (-δ)] at hadd
      have hsum : ∑ j, (y₀ + δ • (Pi.single i (1 : ℝ) : ι → ℝ)) j = (∑ j, y₀ j) + δ := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmin : Φ y₀ ≤ Φ (y₀ + δ • (Pi.single i (1 : ℝ) : ι → ℝ)) := hy₀_min hmem
      dsimp only [Φ] at hmin
      rw [hsum] at hmin
      dsimp only [R]
      nlinarith
    have hR_diag_le : ∀ i, R i i ≤ 2 := fun i ↦ by
      by_contra hgt
      push Not at hgt
      let d : ℝ := R i i - 2
      have hd_pos : 0 < d := by linarith
      let δ : ℝ := min 1 d
      have hδ_pos : 0 < δ := lt_min zero_lt_one hd_pos
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_led : δ ≤ d := min_le_right _ _
      have hmem : y₀ + δ • (Pi.single i (1 : ℝ) : ι → ℝ) ∈ K := fun j _ ↦ by
        by_cases hji : j = i
        · subst hji
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          exact ⟨by linarith [hy₀_nn j], by linarith [hy₀_le_Φ0 j]⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hji,
            mul_zero, add_zero]
          exact hy₀_mem j (Set.mem_univ j)
      have hp := hpert i δ hmem
      have hneg : δ * (1 - (1 / 2 : ℝ) * R i i) + (1 / 4 : ℝ) * δ ^ 2 < 0 := by
        have hlin : 1 - (1 / 2 : ℝ) * R i i = -d / 2 := by dsimp [d]; ring
        rw [hlin]
        nlinarith
      linarith
    have hcs : ∀ i, 0 < y₀ i → R i i = 2 := fun i hyi ↦ by
      by_contra hne
      have hlt : R i i < 2 := lt_of_le_of_ne (hR_diag_le i) hne
      let d : ℝ := 2 - R i i
      have hd_pos : 0 < d := by linarith
      let ε : ℝ := min (y₀ i) d
      have hε_pos : 0 < ε := lt_min hyi hd_pos
      have hε_ley : ε ≤ y₀ i := min_le_left _ _
      have hε_led : ε ≤ d := min_le_right _ _
      have hmem : y₀ + (-ε) • (Pi.single i (1 : ℝ) : ι → ℝ) ∈ K := fun j _ ↦ by
        by_cases hji : j = i
        · subst hji
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          exact ⟨by linarith, by linarith [(hy₀_mem j (Set.mem_univ j)).2]⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hji,
            mul_zero, add_zero]
          exact hy₀_mem j (Set.mem_univ j)
      have hp := hpert i (-ε) hmem
      have hneg : (-ε) * (1 - (1 / 2 : ℝ) * R i i) + (1 / 4 : ℝ) * (-ε) ^ 2 < 0 := by
        have hlin : 1 - (1 / 2 : ℝ) * R i i = d / 2 := by dsimp [d]; ring
        rw [hlin]
        nlinarith
      linarith
    have hdual_psd : (Matrix.diagonal y₀ - W + R).PosSemidef := by
      have hsub : Matrix.diagonal y₀ - W + R = hQ.negPart := by
        have h1 : R - hQ.negPart = W - Matrix.diagonal y₀ := hQ.posPart_sub_negPart
        ext a b
        have hij := congrFun (congrFun h1 a) b
        simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
        linarith
      rw [hsub]
      exact hQ.negPart_posSemidef
    have hX_psd : ((1 / 2 : ℝ) • R).PosSemidef :=
      hQ.posPart_posSemidef.smul (by norm_num)
    have hX_diag : ∀ i, ((1 / 2 : ℝ) • R) i i ≤ 1 := fun i ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      linarith [hR_diag_le i]
    have hround := trace_mul_sub_frob_le_of_posSemidef_diag_le_one hW hdiagW hbd hX_psd hX_diag hcut
    have hWt_eq : Wᵀ = W := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.eq
    have hW_decomp : W = R - hQ.negPart + Matrix.diagonal y₀ := by
      have h1 : R - hQ.negPart = W - Matrix.diagonal y₀ := hQ.posPart_sub_negPart
      ext a b
      have hij := congrFun (congrFun h1 a) b
      simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
      linarith
    have htr1 : (Wᵀ * ((1 / 2 : ℝ) • R)).trace =
        (∑ i, y₀ i) + (1 / 2 : ℝ) * (Rᵀ * R).trace := by
      rw [hWt_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hWR_eq : W * R = (R - hQ.negPart + Matrix.diagonal y₀) * R :=
        congrArg (· * R) hW_decomp
      have hWR : (W * R).trace = (Rᵀ * R).trace + 2 * ∑ i, y₀ i := by
        calc (W * R).trace
            = ((R - hQ.negPart + Matrix.diagonal y₀) * R).trace := congrArg Matrix.trace hWR_eq
          _ = (R * R).trace - (hQ.negPart * R).trace + (Matrix.diagonal y₀ * R).trace := by
                rw [add_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub]
          _ = (Rᵀ * R).trace - 0 + (∑ i, y₀ i * R i i) := by
                rw [hQ.posPart_transpose, hQ.negPart_mul_posPart, Matrix.trace_zero]
                congr 1
                simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
          _ = (Rᵀ * R).trace + 2 * ∑ i, y₀ i := by
                have hyR : ∑ i, y₀ i * R i i = ∑ i, 2 * y₀ i := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rcases eq_or_lt_of_le (hy₀_nn i) with h0 | hpos
                  · rw [← h0]; ring
                  · rw [hcs i hpos]; ring
                rw [sub_zero, hyR, ← Finset.mul_sum]
      rw [hWR]; ring
    have htr2 : (((1 / 2 : ℝ) • R)ᵀ * ((1 / 2 : ℝ) • R)).trace =
        (1 / 4 : ℝ) * (Rᵀ * R).trace := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hval : (∑ i, y₀ i) + (1 / 4 : ℝ) * (Rᵀ * R).trace ≤ (Real.pi / 2) * B := by
      linarith
    exact ⟨y₀, R, hy₀_nn, hQ.posPart_posSemidef, hR_diag_le, hdual_psd, hval⟩

end PaperLib.Optimization
