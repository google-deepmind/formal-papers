/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Vector-Valued Martingale-Difference $L^1$–$L^{\mathfrak{p}}$ Moment Inequality

This module establishes, under standard Lean axioms, the discrete-time Hilbert-space
martingale-difference moment inequality of Liu and Zhou (2025, Lemma 4.3) for any exponent
$\mathfrak{p} \in [1, 2]$ with explicit constant $2\sqrt{2}$, assuming only $L^1(\mu)$-integrability
of the increments:
\[
  \int_\Omega \Bigl\|\sum_{s=0}^{k-1} d_s(\omega)\Bigr\| \,\mathrm{d}\mu(\omega)
  \le 2\sqrt{2} \int_\Omega
    \Bigl(\sum_{s=0}^{k-1} \|d_s(\omega)\|^{\mathfrak{p}}\Bigr)^{1/\mathfrak{p}}
    \,\mathrm{d}\mu(\omega).
\]
The proof constructs the elementary supermartingale potential
$U_n = (\|M_n\|^2 + S_n^2)^{1/2} - 2\sqrt{2}\,S_n$ where $M_n = \sum_{s < n} d_s$ and
$S_n = (\sum_{s < n} \|d_s\|^2)^{1/2}$, pairs it with the bounded predictable test vector
$V_n = (\|M_n\|^2 + S_n^2)^{-1/2} M_n$, and closes by $\ell^2$–$\ell^{\mathfrak{p}}$ monotonicity
for $\mathfrak{p} \in [1, 2]$.

## Main definitions

* `MeasureTheory.martingaleQuadSum`: finite-horizon quadratic norm sum
  $(\sum_{s < n} \|d_s(\omega)\|^2)^{1/2}$, with `@[simp, grind =]` boundary lemmas, monotonicity,
  strong measurability, and integrability APIs.

## Main results

* `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_le`:
  Hilbert-space $L^1$–$L^2$ inequality with constant $2\sqrt{2}$ for `MeasureTheory.martingaleSum`.
* `MeasureTheory.integral_norm_sum_range_rpow_le_of_condExp_eq_zero`,
  `MeasureTheory.integral_norm_sum_Icc_rpow_le_of_condExp_eq_zero`: finite-horizon `Finset.range k`
  and `Finset.Icc 1 k` versions requiring martingale-difference hypotheses only on the summands.
* `MeasureTheory.exists_nontrivial_vector_mds_rpow_bool`,
  `MeasureTheory.exists_not_martingaleDiff_vector_moment_fails_bool`: non-vacuity and sharpness
  witnesses in `EuclideanSpace ℝ (Fin 2)` over `Bool`.

## References

* Liu and Zhou (2025, Lemma 4.3).
* Haoxuan Wang, Yuchen Fang, Sen Na, *TR-SSQP: A Trust-Region Method for Constrained Stochastic
  Optimization under Heavy-Tailed Noise*, arXiv:2609.30732 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace MeasureTheory

/-! ### Quadratic norm sum API -/

section QuadSum

variable {Ω E : Type*} [SeminormedAddCommGroup E]

/-- Finite-horizon quadratic norm sum
`martingaleQuadSum d n ω = Real.sqrt (∑ s ∈ Finset.range n, ‖d s ω‖ ^ 2)`. -/
@[expose] def martingaleQuadSum (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (∑ s ∈ Finset.range n, ‖d s ω‖ ^ 2)

/-- Definitional expansion of `MeasureTheory.martingaleQuadSum`. -/
theorem martingaleQuadSum_def (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleQuadSum d n ω = Real.sqrt (∑ s ∈ Finset.range n, ‖d s ω‖ ^ 2) := rfl

/-- At horizon `0`, `MeasureTheory.martingaleQuadSum` vanishes. -/
@[simp, grind =] theorem martingaleQuadSum_zero (d : ℕ → Ω → E) (ω : Ω) :
    martingaleQuadSum d 0 ω = 0 := by
  simp [martingaleQuadSum_def]

/-- For the identically zero process, `MeasureTheory.martingaleQuadSum` vanishes. -/
@[simp, grind =] theorem martingaleQuadSum_zero_proc (n : ℕ) (ω : Ω) :
    martingaleQuadSum (0 : ℕ → Ω → E) n ω = 0 := by
  simp [martingaleQuadSum_def]

/-- Pointwise nonnegativity of `MeasureTheory.martingaleQuadSum`. -/
theorem martingaleQuadSum_nonneg (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    0 ≤ martingaleQuadSum d n ω :=
  Real.sqrt_nonneg _

/-- Exact square identity for `MeasureTheory.martingaleQuadSum`. -/
theorem martingaleQuadSum_sq (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleQuadSum d n ω ^ 2 = ∑ s ∈ Finset.range n, ‖d s ω‖ ^ 2 := by
  rw [martingaleQuadSum_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Pathwise monotonicity of `MeasureTheory.martingaleQuadSum` in the horizon `n`. -/
theorem monotone_martingaleQuadSum (d : ℕ → Ω → E) (ω : Ω) :
    Monotone (fun n ↦ martingaleQuadSum d n ω) := fun _ _ hmn ↦ by
  dsimp only
  rw [martingaleQuadSum_def, martingaleQuadSum_def]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun _ _ _ ↦ sq_nonneg _)

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
    have hi_nn : 0 ≤ a i := ha i (Finset.mem_insert_self _ _)
    have hs_nn : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    linarith [ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj), mul_nonneg hi_nn hs_nn]

/-- Pointwise triangle-inequality upper bound `martingaleQuadSum d n ω ≤ ∑ s < n, ‖d s ω‖`. -/
theorem martingaleQuadSum_le_sum_norm (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleQuadSum d n ω ≤ ∑ s ∈ Finset.range n, ‖d s ω‖ := by
  rw [martingaleQuadSum_def]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    sum_sq_le_sq_sum_of_nonneg (Finset.range n) fun _ _ ↦ norm_nonneg _⟩

/-- If each summand `d s` (`s < n`) is strongly `m`-measurable, then `martingaleQuadSum d n` is
strongly `m`-measurable. -/
theorem stronglyMeasurable_martingaleQuadSum {m : MeasurableSpace Ω}
    {d : ℕ → Ω → E} {n : ℕ} (hd : ∀ s < n, StronglyMeasurable[m] (d s)) :
    StronglyMeasurable[m] (martingaleQuadSum d n) := by
  rw [show martingaleQuadSum d n =
      fun ω ↦ Real.sqrt (∑ s ∈ Finset.range n, ‖d s ω‖ ^ 2) from rfl]
  refine Measurable.stronglyMeasurable ?_
  refine Real.continuous_sqrt.measurable.comp ?_
  exact Finset.measurable_sum _ fun s hs ↦
    ((hd s (Finset.mem_range.mp hs)).norm.measurable).pow_const 2

/-- If each summand `d s` (`s < n`) is `μ`-integrable, then `martingaleQuadSum d n` is
`μ`-integrable without assuming any $L^2$-integrability. -/
theorem integrable_martingaleQuadSum {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {d : ℕ → Ω → E} {n : ℕ} (hd : ∀ s < n, Integrable (d s) μ) :
    Integrable (martingaleQuadSum d n) μ := by
  have hfn : ∀ s ∈ Finset.range n, Integrable (fun ω ↦ ‖d s ω‖) μ := fun s hs ↦ by
    have hs' := hd s (Finset.mem_range.mp hs)
    exact ⟨hs'.aestronglyMeasurable.norm,
      by simpa only [HasFiniteIntegral, eNorm_norm] using hs'.hasFiniteIntegral⟩
  have hdom : Integrable (fun ω ↦ ∑ s ∈ Finset.range n, ‖d s ω‖) μ := by
    simpa only [Finset.sum_apply] using integrable_finsetSum (Finset.range n) hfn
  have haesm : AEStronglyMeasurable (martingaleQuadSum d n) μ := by
    rw [show martingaleQuadSum d n =
        fun ω ↦ Real.sqrt (∑ s ∈ Finset.range n, ‖d s ω‖ ^ 2) from rfl]
    refine Continuous.comp_aestronglyMeasurable Real.continuous_sqrt ?_
    refine aestronglyMeasurable_fun_sum _ fun s hs ↦ ?_
    exact (hd s (Finset.mem_range.mp hs)).aestronglyMeasurable.norm.pow 2
  refine hdom.mono' haesm (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (martingaleQuadSum_nonneg d n ω)]
  exact martingaleQuadSum_le_sum_norm d n ω

end QuadSum

/-! ### Elementary pointwise potential step inequality -/

section ScalarHelpers

private lemma sqrt_sub_sqrt_le_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt b - Real.sqrt a ≤ (b - a) / (2 * Real.sqrt a) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha.le, Real.sq_sqrt hb]

private lemma scaled_excess_ineq {r : ℝ} (hr : 0 < r) :
    Real.sqrt (2 * r ^ 2 + 2 * r + 1) + r + 2 * Real.sqrt 2 ≤
      2 * Real.sqrt 2 * Real.sqrt (r ^ 2 + 2 * r + 2) := by
  set P : ℝ := 2 * r ^ 2 + 2 * r + 1
  set Q : ℝ := r ^ 2 + 2 * r + 2
  set L : ℝ := r + 2 * Real.sqrt 2
  set A : ℝ := 7 * r ^ 2 + (14 + 4 * Real.sqrt 2) * r + 23
  set B : ℝ := 4 * Real.sqrt 2 * r + 16
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hL_pos : 0 < L := by positivity
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    conv_rhs => rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hdiff_poly :
      A ^ 2 - B ^ 2 * Q =
        17 * r ^ 4 + (132 - 72 * Real.sqrt 2) * r ^ 3 + (230 - 144 * Real.sqrt 2) * r ^ 2 +
          (132 - 72 * Real.sqrt 2) * r + 17 := by
    dsimp only [A, B, Q]
    ring_nf
    rw [hs2_sq]
    ring
  have hc1 : 0 < 132 - 72 * Real.sqrt 2 := by
    have hs2_lt_11_6 : Real.sqrt 2 < 11 / 6 := by
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 6)]
      exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    linarith only [hs2_lt_11_6]
  have hc2 : 0 < 230 - 144 * Real.sqrt 2 := by
    have hs2_lt_16 : Real.sqrt 2 < 16 / 11 := by
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 11)]
      exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    linarith only [hs2_lt_16]
  have hAB_sq : B ^ 2 * Q ≤ A ^ 2 := by
    have hpos : 0 ≤ A ^ 2 - B ^ 2 * Q := by rw [hdiff_poly]; positivity
    linarith only [hpos]
  have hAB : B * Real.sqrt Q ≤ A := by
    have hsq : (B * Real.sqrt Q) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ_pos.le]; exact hAB_sq
    exact (sq_le_sq₀ (by positivity) hA_pos.le).mp hsq
  have hident1 : 8 * Q + L ^ 2 - P = A := by
    dsimp only [Q, L, P, A]
    ring_nf
    rw [hs2_sq]
    ring
  have hident2 : 4 * Real.sqrt 2 * L = B := by
    dsimp only [L, B]
    ring_nf
    rw [hs2_sq]
    ring
  have hfirst_sq : P ≤ (2 * Real.sqrt 2 * Real.sqrt Q - L) ^ 2 := by
    have hmul : 2 * (2 * Real.sqrt 2 * L * Real.sqrt Q) ≤ 8 * Q + L ^ 2 - P := by
      rw [show 2 * (2 * Real.sqrt 2 * L * Real.sqrt Q) = B * Real.sqrt Q by rw [← hident2]; ring,
        hident1]
      exact hAB
    have hsq_eq : (2 * Real.sqrt 2 * Real.sqrt Q - L) ^ 2 =
        8 * Q + L ^ 2 - 2 * (2 * Real.sqrt 2 * L * Real.sqrt Q) := by
      have : (2 * Real.sqrt 2 * Real.sqrt Q) ^ 2 = 8 * Q := by
        rw [mul_pow, mul_pow, hs2_sq, Real.sq_sqrt hQ_pos.le]; ring
      linarith only [this, show (2 * Real.sqrt 2 * Real.sqrt Q - L) ^ 2 =
        (2 * Real.sqrt 2 * Real.sqrt Q) ^ 2 + L ^ 2 -
          2 * (2 * Real.sqrt 2 * L * Real.sqrt Q) by ring]
    linarith only [hmul, hsq_eq]
  have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt Q - L := by
    have h2 : 8 * Q - L ^ 2 = 7 * r ^ 2 + (16 - 4 * Real.sqrt 2) * r + 8 := by
      dsimp only [Q, L]; ring_nf; rw [hs2_sq]; ring
    have hc0 : 0 ≤ 16 - 4 * Real.sqrt 2 := by linarith only [hs2_lt2]
    have h8Q : L ^ 2 ≤ 8 * Q := by linarith only [show 0 ≤ 8 * Q - L ^ 2 by rw [h2]; positivity]
    have hsq : L ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt Q) ^ 2 := by
      calc L ^ 2 ≤ 8 * Q := h8Q
        _ = (2 * Real.sqrt 2 * Real.sqrt Q) ^ 2 := by
            rw [mul_pow, mul_pow, hs2_sq, Real.sq_sqrt hQ_pos.le]; ring
    linarith only [(sq_le_sq₀ hL_pos.le (by positivity)).mp hsq]
  have hsqrtP : Real.sqrt P ≤ 2 * Real.sqrt 2 * Real.sqrt Q - L := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) hrhs_nn).mp ?_
    rwa [Real.sq_sqrt hP_pos.le]
  have hL_eq : Real.sqrt P + r + 2 * Real.sqrt 2 = Real.sqrt P + L := by
    dsimp only [L]; ring
  rw [hL_eq]
  linarith only [hsqrtP]

private lemma hilbert_potential_step_ineq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v w : E) {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (‖v + w‖ ^ 2 + y ^ 2 + ‖w‖ ^ 2) - Real.sqrt (‖v‖ ^ 2 + y ^ 2) -
        (if Real.sqrt (‖v‖ ^ 2 + y ^ 2) = 0 then 0
          else ⟪v, w⟫_ℝ / Real.sqrt (‖v‖ ^ 2 + y ^ 2)) ≤
      2 * Real.sqrt 2 * (Real.sqrt (y ^ 2 + ‖w‖ ^ 2) - y) := by
  set R : ℝ := Real.sqrt (‖v‖ ^ 2 + y ^ 2)
  set t : ℝ := ‖w‖
  set u : ℝ := ⟪v, w⟫_ℝ
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have ht_nn : 0 ≤ t := norm_nonneg w
  have hR_sq : R ^ 2 = ‖v‖ ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm_add : ‖v + w‖ ^ 2 + y ^ 2 + t ^ 2 = R ^ 2 + 2 * u + 2 * t ^ 2 := by
    rw [norm_add_sq_real]; dsimp only [t, u]; linarith [hR_sq]
  rcases hR_nn.eq_or_lt with hR0 | hR_pos
  · have hite0 : (if R = 0 then (0 : ℝ) else u / R) = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hR0.symm h
    rw [hite0, ← hR0, sub_zero, sub_zero]
    have hsum0 : ‖v‖ ^ 2 + y ^ 2 = 0 := by
      have := congrArg (· ^ 2) hR0.symm
      simpa only [hR_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using this
    have hy0 : y = 0 := by nlinarith [sq_nonneg ‖v‖]
    have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖, sq_nonneg y])
    simp only [hv0, zero_add, hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, sub_zero]
    have htw : ‖w‖ ^ 2 + t ^ 2 = 2 * t ^ 2 := by dsimp only [t]; ring
    rw [htw, Real.sqrt_mul zero_le_two, Real.sqrt_sq ht_nn]
    nlinarith [Real.sqrt_nonneg 2]
  · have hite_nz : (if R = 0 then (0 : ℝ) else u / R) = u / R :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hR_pos.ne'
    rw [hite_nz]
    have hv_le_R : ‖v‖ ≤ R := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y])
    have hy_le_R : y ≤ R := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖v‖])
    have hu_abs : |u| ≤ R * t :=
      (abs_real_inner_le_norm v w).trans (mul_le_mul_of_nonneg_right hv_le_R ht_nn)
    have hu_low : -(R * t) ≤ u := (abs_le.mp hu_abs).1
    have hS_diff_mul :
        (Real.sqrt (y ^ 2 + t ^ 2) + y) * (Real.sqrt (y ^ 2 + t ^ 2) - y) = t ^ 2 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ y ^ 2 + t ^ 2)]
    have hS_diff_nn : 0 ≤ Real.sqrt (y ^ 2 + t ^ 2) - y := by
      linarith [Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t] : y ^ 2 ≤ y ^ 2 + t ^ 2)]
    by_cases htR : t ≤ R
    · have hconc := sqrt_sub_sqrt_le_div (sq_pos_of_pos hR_pos)
        (by positivity : 0 ≤ ‖v + w‖ ^ 2 + y ^ 2 + t ^ 2)
      rw [Real.sqrt_sq hR_pos.le, hnorm_add] at hconc
      have hlhs : Real.sqrt (‖v + w‖ ^ 2 + y ^ 2 + t ^ 2) - R - u / R ≤ t ^ 2 / R := by
        rw [hnorm_add]
        have heq : (R ^ 2 + 2 * u + 2 * t ^ 2 - R ^ 2) / (2 * R) = u / R + t ^ 2 / R := by
          field_simp [hR_pos.ne']; ring
        linarith
      have hs2_gt1 : 1 < Real.sqrt 2 :=
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hdenom : Real.sqrt (y ^ 2 + t ^ 2) + y ≤ 2 * Real.sqrt 2 * R := by
        have hy2t2 : y ^ 2 + t ^ 2 ≤ 2 * R ^ 2 := by nlinarith
        have hsqrt1 : Real.sqrt (y ^ 2 + t ^ 2) ≤ Real.sqrt 2 * R := by
          calc Real.sqrt (y ^ 2 + t ^ 2) ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt hy2t2
            _ = Real.sqrt 2 * R := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hR_pos.le]
        linarith
      have hrhs_mul : t ^ 2 ≤ 2 * Real.sqrt 2 * R * (Real.sqrt (y ^ 2 + t ^ 2) - y) := by
        calc t ^ 2 = (Real.sqrt (y ^ 2 + t ^ 2) + y) * (Real.sqrt (y ^ 2 + t ^ 2) - y) :=
              hS_diff_mul.symm
          _ ≤ (2 * Real.sqrt 2 * R) * (Real.sqrt (y ^ 2 + t ^ 2) - y) :=
              mul_le_mul_of_nonneg_right hdenom hS_diff_nn
      have hrhs : t ^ 2 / R ≤ 2 * Real.sqrt 2 * (Real.sqrt (y ^ 2 + t ^ 2) - y) := by
        rw [div_le_iff₀ hR_pos]; linarith
      exact hlhs.trans hrhs
    · have ht_gt : R < t := lt_of_not_ge htR
      have hA_sq_pos : 0 < R ^ 2 - 2 * R * t + 2 * t ^ 2 := by nlinarith
      set A : ℝ := Real.sqrt (R ^ 2 - 2 * R * t + 2 * t ^ 2)
      have hA_gt_R : R < A := by
        refine (sq_lt_sq₀ hR_pos.le (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt hA_sq_pos.le]
        nlinarith
      have hconc := sqrt_sub_sqrt_le_div hA_sq_pos
        (by positivity : 0 ≤ ‖v + w‖ ^ 2 + y ^ 2 + t ^ 2)
      rw [hnorm_add] at hconc
      have hnum_nn : 0 ≤ u + R * t := by linarith
      have hdiv_le : (R ^ 2 + 2 * u + 2 * t ^ 2 - (R ^ 2 - 2 * R * t + 2 * t ^ 2)) / (2 * A) ≤
          u / R + t := by
        have hstep1 :
            (R ^ 2 + 2 * u + 2 * t ^ 2 - (R ^ 2 - 2 * R * t + 2 * t ^ 2)) / (2 * A) =
              (u + R * t) / A := by
          field_simp [hR_pos.ne', (hR_pos.trans hA_gt_R).ne']; ring
        have hstep2 : (u + R * t) / A ≤ (u + R * t) / R :=
          div_le_div_of_nonneg_left hnum_nn hR_pos hA_gt_R.le
        have hstep3 : (u + R * t) / R = u / R + t := by field_simp [hR_pos.ne']
        linarith
      have hlhs : Real.sqrt (‖v + w‖ ^ 2 + y ^ 2 + t ^ 2) - R - u / R ≤ A - R + t := by
        rw [hnorm_add]; linarith
      have hS_lower : Real.sqrt (R ^ 2 + t ^ 2) - R ≤ Real.sqrt (y ^ 2 + t ^ 2) - y := by
        have hdenom_le : Real.sqrt (y ^ 2 + t ^ 2) + y ≤ Real.sqrt (R ^ 2 + t ^ 2) + R :=
          add_le_add (Real.sqrt_le_sqrt (by nlinarith)) hy_le_R
        have hR_prod :
            (Real.sqrt (R ^ 2 + t ^ 2) + R) * (Real.sqrt (R ^ 2 + t ^ 2) - R) = t ^ 2 := by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + t ^ 2)]
        have hD_pos : 0 < Real.sqrt (R ^ 2 + t ^ 2) + R := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hdenom_le hS_diff_nn]
      set r : ℝ := (t - R) / R
      have hr_pos : 0 < r := div_pos (sub_pos.mpr ht_gt) hR_pos
      have ht_eq : t = R * (1 + r) := by dsimp only [r]; field_simp [hR_pos.ne']; ring
      have hA_scale : A = R * Real.sqrt (2 * (1 + r) ^ 2 - 2 * (1 + r) + 1) := by
        have hsq_eq : R ^ 2 - 2 * R * t + 2 * t ^ 2 =
            R ^ 2 * (2 * (1 + r) ^ 2 - 2 * (1 + r) + 1) := by rw [ht_eq]; ring
        dsimp only [A]
        rw [hsq_eq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le]
      have hRt_scale : Real.sqrt (R ^ 2 + t ^ 2) = R * Real.sqrt ((1 + r) ^ 2 + 1) := by
        have hsq_eq : R ^ 2 + t ^ 2 = R ^ 2 * ((1 + r) ^ 2 + 1) := by rw [ht_eq]; ring
        rw [hsq_eq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le]
      have hscaled := scaled_excess_ineq hr_pos
      have hpoly_A :
          2 * (1 + r) ^ 2 - 2 * (1 + r) + 1 = 2 * r ^ 2 + 2 * r + 1 := by ring
      have hpoly_Q : (1 + r) ^ 2 + 1 = r ^ 2 + 2 * r + 2 := by ring
      rw [← hpoly_A, ← hpoly_Q] at hscaled
      have hmain_scale : A - R + t ≤ 2 * Real.sqrt 2 * (Real.sqrt (R ^ 2 + t ^ 2) - R) := by
        rw [hA_scale, hRt_scale, ht_eq]
        have hmul := mul_le_mul_of_nonneg_left hscaled hR_pos.le
        have hl :
            R * (Real.sqrt (2 * (1 + r) ^ 2 - 2 * (1 + r) + 1) + r + 2 * Real.sqrt 2) =
              R * Real.sqrt (2 * (1 + r) ^ 2 - 2 * (1 + r) + 1) - R + R * (1 + r) +
                2 * Real.sqrt 2 * R := by ring
        have hr :
            R * (2 * Real.sqrt 2 * Real.sqrt ((1 + r) ^ 2 + 1)) =
              2 * Real.sqrt 2 * (R * Real.sqrt ((1 + r) ^ 2 + 1) - R) +
                2 * Real.sqrt 2 * R := by ring
        linarith only [hmul, hl, hr]
      have h2s2_nn : 0 ≤ 2 * Real.sqrt 2 := by positivity
      exact hlhs.trans (hmain_scale.trans (mul_le_mul_of_nonneg_left hS_lower h2s2_nn))

private lemma sqrt_sum_sq_le_sum_rpow_div {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  set M : ℝ := (∑ i ∈ s, a i ^ p) ^ (1 / p)
  have hsum_nn : 0 ≤ ∑ i ∈ s, a i ^ p :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p
  have hM_nn : 0 ≤ M := Real.rpow_nonneg hsum_nn (1 / p)
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hsum0 : ∑ i ∈ s, a i ^ p = 0 := by
      have := congrArg (· ^ p) hM0.symm
      rw [Real.zero_rpow hp0.ne'] at this
      have hM_pow : M ^ p = ∑ i ∈ s, a i ^ p := by
        dsimp only [M]
        rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
      linarith
    have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦ by
      have hle := Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (ha j hj) p) hi
      rw [hsum0] at hle
      exact (Real.rpow_eq_zero (ha i hi) hp0.ne').mp
        (le_antisymm hle (Real.rpow_nonneg (ha i hi) p))
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, zero_pow two_ne_zero], Real.sqrt_zero, ← hM0]
  · refine Real.sqrt_le_iff.mpr ⟨hM_nn, ?_⟩
    have hM_pow : M ^ p = ∑ i ∈ s, a i ^ p := by
      dsimp only [M]
      rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hterm : ∀ i ∈ s, (a i / M) ^ 2 ≤ (a i / M) ^ p := fun i hi ↦ by
      have hq_nn : 0 ≤ a i / M := div_nonneg (ha i hi) hM_pos.le
      have hqp_le : (a i / M) ^ p ≤ 1 := by
        rw [Real.div_rpow (ha i hi) hM_pos.le, hM_pow]
        exact div_le_one_of_le₀ (Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (ha j hj) p) hi)
          hsum_nn
      have hq_le_one : a i / M ≤ 1 := by
        by_contra hgt
        have : 1 < (a i / M) ^ p := Real.one_lt_rpow (lt_of_not_ge hgt) hp0
        linarith
      have hrp := Real.rpow_le_rpow_of_exponent_ge' hq_nn hq_le_one hp0.le hp2
      simpa only [Real.rpow_two] using hrp
    have hsum_div : (∑ i ∈ s, a i ^ 2) / M ^ 2 ≤ 1 := by
      calc (∑ i ∈ s, a i ^ 2) / M ^ 2
          = ∑ i ∈ s, (a i / M) ^ 2 := by rw [Finset.sum_div]; simp_rw [div_pow]
        _ ≤ ∑ i ∈ s, (a i / M) ^ p := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, a i ^ p) / M ^ p := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i hi ↦ Real.div_rpow (ha i hi) hM_pos.le p
        _ = 1 := by rw [← hM_pow, div_self (Real.rpow_pos_of_pos hM_pos p).ne']
    exact (div_le_one (sq_pos_of_pos hM_pos)).mp hsum_div

private lemma sum_rpow_div_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, a i ^ p) ^ (1 / p) ≤ ∑ i ∈ s, a i := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set S : ℝ := ∑ i ∈ s, a i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg ha
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum ha hi).trans hS0.symm.le) (ha i hi)
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, Real.zero_rpow hp0.ne'],
      Real.zero_rpow (one_div_pos.mpr hp0).ne', ← hS0]
  · have hS_pow_pos : 0 < S ^ p := Real.rpow_pos_of_pos hS_pos p
    have hdiv_sum : (∑ i ∈ s, a i ^ p) / S ^ p ≤ 1 := by
      calc (∑ i ∈ s, a i ^ p) / S ^ p
          = ∑ i ∈ s, (a i / S) ^ p := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i hi ↦ (Real.div_rpow (ha i hi) hS_pos.le p).symm
        _ ≤ ∑ i ∈ s, a i / S := Finset.sum_le_sum fun i hi ↦ by
            have h1 : a i / S ≤ 1 :=
              div_le_one_of_le₀ (Finset.single_le_sum ha hi) hS_pos.le
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (ha i hi) hS_pos.le) h1 zero_le_one hp
        _ = (∑ i ∈ s, a i) / S := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hS_pos.ne'
    have hpow_le : ∑ i ∈ s, a i ^ p ≤ S ^ p := (div_le_one hS_pow_pos).mp hdiv_sum
    calc (∑ i ∈ s, a i ^ p) ^ (1 / p) ≤ (S ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p) hpow_le
            (one_div_nonneg.mpr hp0.le)
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

end ScalarHelpers

/-! ### Hilbert-space martingale-difference $L^1$–$L^{\mathfrak{p}}$ inequalities -/

section VectorMomentIneq

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
private lemma stronglyMeasurable_martingaleSum {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (martingaleSum d n) := by
  rw [show martingaleSum d n = ∑ s ∈ Finset.range n, d s from by
    ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun s hs ↦
    (hd.stronglyMeasurable_succ s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
private lemma integrable_martingaleSum {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) :
    Integrable (martingaleSum d n) μ := by
  rw [show martingaleSum d n = ∑ s ∈ Finset.range n, d s from by
    ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
  exact integrable_finsetSum' _ fun s _ ↦ hd.integrable s

private noncomputable def potentialRadius (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (‖martingaleSum d n ω‖ ^ 2 + martingaleQuadSum d n ω ^ 2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma potentialRadius_nonneg (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    0 ≤ potentialRadius d n ω :=
  Real.sqrt_nonneg _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_martingaleSum_le_potentialRadius (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ‖martingaleSum d n ω‖ ≤ potentialRadius d n ω :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (martingaleQuadSum d n ω)])

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma potentialRadius_le_add (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    potentialRadius d n ω ≤ ‖martingaleSum d n ω‖ + martingaleQuadSum d n ω := by
  rw [potentialRadius, Real.sqrt_le_iff]
  refine ⟨add_nonneg (norm_nonneg _) (martingaleQuadSum_nonneg d n ω), ?_⟩
  nlinarith [norm_nonneg (martingaleSum d n ω), martingaleQuadSum_nonneg d n ω]

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
private lemma stronglyMeasurable_potentialRadius {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (potentialRadius d n) := by
  have hsm_m := stronglyMeasurable_martingaleSum hd n
  have hsm_q : StronglyMeasurable[ℱ n] (martingaleQuadSum d n) :=
    stronglyMeasurable_martingaleQuadSum fun s hs ↦
      (hd.stronglyMeasurable_succ s).mono (ℱ.mono (Nat.succ_le_of_lt hs))
  exact Measurable.stronglyMeasurable (Real.continuous_sqrt.measurable.comp
    ((hsm_m.norm.measurable.pow_const 2).add (hsm_q.measurable.pow_const 2)))

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
private lemma integrable_potentialRadius {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) :
    Integrable (potentialRadius d n) μ := by
  have hint_m : Integrable (martingaleSum d n) μ := integrable_martingaleSum hd n
  have hint_q : Integrable (martingaleQuadSum d n) μ :=
    integrable_martingaleQuadSum fun s _ ↦ hd.integrable s
  refine (hint_m.norm.add hint_q).mono'
    ((stronglyMeasurable_potentialRadius hd n).mono (ℱ.le n)).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (potentialRadius_nonneg d n ω)]
  exact potentialRadius_le_add d n ω

private lemma integral_potentialRadius_succ_sub_le {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) :
    ∫ ω, potentialRadius d (n + 1) ω ∂μ - ∫ ω, potentialRadius d n ω ∂μ ≤
      2 * Real.sqrt 2 *
        (∫ ω, martingaleQuadSum d (n + 1) ω ∂μ - ∫ ω, martingaleQuadSum d n ω ∂μ) := by
  -- Step 1: Build the bounded predictable test vector `V = R_n⁻¹ • M_n` (`‖V‖ ≤ 1`).
  let V : Ω → E := fun ω ↦ (potentialRadius d n ω)⁻¹ • martingaleSum d n ω
  have hV_sm : StronglyMeasurable[ℱ n] V :=
    (Measurable.stronglyMeasurable (stronglyMeasurable_potentialRadius hd n).measurable.inv).smul
      (stronglyMeasurable_martingaleSum hd n)
  have hV_norm : ∀ ω, ‖V ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [V]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (potentialRadius_nonneg d n ω)]
    rcases (potentialRadius_nonneg d n ω).eq_or_lt with h0 | hpos
    · rw [← h0, inv_zero, zero_mul]; exact zero_le_one
    · rw [inv_mul_le_iff₀ hpos, mul_one]
      exact norm_martingaleSum_le_potentialRadius d n ω
  -- Step 2: Pair `V` with `d n` and show `∫ ⟪V, d n⟫_ℝ ∂μ = 0` by conditional pull-out.
  have hinner_int : Integrable (fun ω ↦ ⟪V ω, d n ω⟫_ℝ) μ := by
    have haesm : AEStronglyMeasurable (fun ω ↦ ⟪V ω, d n ω⟫_ℝ) μ :=
      (hV_sm.mono (ℱ.le n)).aestronglyMeasurable.inner (hd.integrable n).aestronglyMeasurable
    refine (hd.integrable n).norm.mono' haesm (ae_of_all μ fun ω ↦ ?_)
    calc ‖⟪V ω, d n ω⟫_ℝ‖ ≤ ‖V ω‖ * ‖d n ω‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖d n ω‖ := mul_le_mul_of_nonneg_right (hV_norm ω) (norm_nonneg _)
      _ = ‖d n ω‖ := one_mul _
  have hinner_zero : ∫ ω, ⟪V ω, d n ω⟫_ℝ ∂μ = 0 := by
    have hpull : μ[fun ω ↦ ⟪V ω, d n ω⟫_ℝ | ℱ n] =ᵐ[μ] fun ω ↦ ⟪V ω, μ[d n | ℱ n] ω⟫_ℝ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hV_sm hinner_int (hd.integrable n)
    have hcond : μ[fun ω ↦ ⟪V ω, d n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hd.condExp_ae_eq_zero n] with ω hp hz
      rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]
    rw [← integral_condExp (ℱ.le n), integral_congr_ae hcond]
    simp only [Pi.zero_apply, integral_zero]
  -- Step 3: Apply the pointwise potential step inequality and integrate over `Ω`.
  have hpt : ∀ ω,
      potentialRadius d (n + 1) ω - potentialRadius d n ω - ⟪V ω, d n ω⟫_ℝ ≤
        2 * Real.sqrt 2 * (martingaleQuadSum d (n + 1) ω - martingaleQuadSum d n ω) := by
    intro ω
    have hq_succ :
        martingaleQuadSum d (n + 1) ω = Real.sqrt (martingaleQuadSum d n ω ^ 2 + ‖d n ω‖ ^ 2) := by
      rw [martingaleQuadSum_def, Finset.sum_range_succ, ← martingaleQuadSum_sq]
    have hR_succ :
        potentialRadius d (n + 1) ω =
          Real.sqrt (‖martingaleSum d n ω + d n ω‖ ^ 2 +
            martingaleQuadSum d n ω ^ 2 + ‖d n ω‖ ^ 2) := by
      rw [potentialRadius, martingaleSum_succ, martingaleQuadSum_sq, Finset.sum_range_succ,
        ← martingaleQuadSum_sq, add_assoc]
    have hinner_eq :
        ⟪V ω, d n ω⟫_ℝ =
          if Real.sqrt (‖martingaleSum d n ω‖ ^ 2 + martingaleQuadSum d n ω ^ 2) = 0 then 0
          else ⟪martingaleSum d n ω, d n ω⟫_ℝ /
            Real.sqrt (‖martingaleSum d n ω‖ ^ 2 + martingaleQuadSum d n ω ^ 2) := by
      dsimp only [V, potentialRadius]
      rw [real_inner_smul_left, inv_mul_eq_div]
      split_ifs with h0
      · rw [h0, div_zero]
      · rfl
    rw [hR_succ, hq_succ, hinner_eq]
    exact hilbert_potential_step_ineq (martingaleSum d n ω) (d n ω)
      (martingaleQuadSum_nonneg d n ω)
  have hint_R : ∀ m, Integrable (potentialRadius d m) μ := integrable_potentialRadius hd
  have hint_S : ∀ m, Integrable (martingaleQuadSum d m) μ := fun m ↦
    integrable_martingaleQuadSum fun s _ ↦ hd.integrable s
  have hint_lhs :
      Integrable (fun ω ↦
        potentialRadius d (n + 1) ω - potentialRadius d n ω - ⟪V ω, d n ω⟫_ℝ) μ :=
    ((hint_R (n + 1)).sub (hint_R n)).sub hinner_int
  have hint_rhs :
      Integrable (fun ω ↦
        2 * Real.sqrt 2 * (martingaleQuadSum d (n + 1) ω - martingaleQuadSum d n ω)) μ :=
    ((hint_S (n + 1)).sub (hint_S n)).const_mul _
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  have hsub1 :
      ∫ ω, (potentialRadius d (n + 1) ω - potentialRadius d n ω - ⟪V ω, d n ω⟫_ℝ) ∂μ =
        (∫ ω, potentialRadius d (n + 1) ω ∂μ - ∫ ω, potentialRadius d n ω ∂μ) -
          ∫ ω, ⟪V ω, d n ω⟫_ℝ ∂μ := by
    have h1 := integral_sub ((hint_R (n + 1)).sub (hint_R n)) hinner_int
    have h2 := integral_sub (hint_R (n + 1)) (hint_R n)
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2]
  have hsub2 :
      ∫ ω, 2 * Real.sqrt 2 * (martingaleQuadSum d (n + 1) ω - martingaleQuadSum d n ω) ∂μ =
        2 * Real.sqrt 2 *
          (∫ ω, martingaleQuadSum d (n + 1) ω ∂μ - ∫ ω, martingaleQuadSum d n ω ∂μ) := by
    rw [integral_const_mul]
    exact congrArg (2 * Real.sqrt 2 * ·) (integral_sub (hint_S (n + 1)) (hint_S n))
  rw [hsub1, hsub2, hinner_zero, sub_zero] at hint_le
  exact hint_le

/-- **Hilbert-space martingale-difference $L^1$–$L^2$ moment inequality**: for any discrete-time
martingale-difference sequence `d` in a complete real inner product space `E` on a `σ`-finite
filtered measure space,
`∫ ω, ‖martingaleSum d k ω‖ ∂μ ≤ 2 * √2 * ∫ ω, martingaleQuadSum d k ω ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_le
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (k : ℕ) :
    ∫ ω, ‖martingaleSum d k ω‖ ∂μ ≤ 2 * Real.sqrt 2 * ∫ ω, martingaleQuadSum d k ω ∂μ := by
  have hpot_ind : ∀ n,
      ∫ ω, potentialRadius d n ω ∂μ ≤ 2 * Real.sqrt 2 * ∫ ω, martingaleQuadSum d n ω ∂μ := by
    intro n
    induction n with
    | zero =>
      simp only [potentialRadius, martingaleSum_zero, norm_zero, martingaleQuadSum_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero,
        integral_zero, mul_zero, le_refl]
    | succ n ih =>
      linarith [ih, integral_potentialRadius_succ_sub_le hd n]
  have hnorm_le : ∫ ω, ‖martingaleSum d k ω‖ ∂μ ≤ ∫ ω, potentialRadius d k ω ∂μ :=
    integral_mono (integrable_martingaleSum hd k).norm (integrable_potentialRadius hd k)
      (norm_martingaleSum_le_potentialRadius d k)
  exact hnorm_le.trans (hpot_ind k)

/-- **Hilbert-space martingale-difference $L^1$–$L^{\mathfrak{p}}$ moment inequality
($\mathfrak{p} \in [1, 2]$)**: for any discrete-time martingale-difference sequence `d` in a
complete real inner product space `E` on a `σ`-finite filtered measure space and any `1 ≤ p`,
`p ≤ 2`,
`∫ ω, ‖martingaleSum d k ω‖ ∂μ ≤ 2 * √2 * ∫ ω, (∑ s ∈ Finset.range k, ‖d s ω‖ ^ p) ^ (1 / p) ∂μ`. -/
private theorem IsMartingaleDifference.integral_norm_martingaleSum_rpow_le
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (k : ℕ) :
    ∫ ω, ‖martingaleSum d k ω‖ ∂μ ≤
      2 * Real.sqrt 2 * ∫ ω, (∑ s ∈ Finset.range k, ‖d s ω‖ ^ p) ^ (1 / p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hint_q : Integrable (martingaleQuadSum d k) μ :=
    integrable_martingaleQuadSum fun s _ ↦ hd.integrable s
  have hint_rp : Integrable (fun ω ↦ (∑ s ∈ Finset.range k, ‖d s ω‖ ^ p) ^ (1 / p)) μ := by
    have hfn : ∀ s ∈ Finset.range k, Integrable (fun ω ↦ ‖d s ω‖) μ := fun s _ ↦
      (hd.integrable s).norm
    have hdom : Integrable (fun ω ↦ ∑ s ∈ Finset.range k, ‖d s ω‖) μ := by
      simpa only [Finset.sum_apply] using integrable_finsetSum (Finset.range k) hfn
    have haesm : AEStronglyMeasurable
        (fun ω ↦ (∑ s ∈ Finset.range k, ‖d s ω‖ ^ p) ^ (1 / p)) μ := by
      refine Continuous.comp_aestronglyMeasurable (Real.continuous_rpow_const (by positivity)) ?_
      refine aestronglyMeasurable_fun_sum _ fun s _ ↦ ?_
      exact Continuous.comp_aestronglyMeasurable (Real.continuous_rpow_const hp0.le)
        (hd.integrable s).aestronglyMeasurable.norm
    refine hdom.mono' haesm (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (1 / p))]
    exact sum_rpow_div_le_sum (Finset.range k) (fun s ↦ ‖d s ω‖)
      (fun s _ ↦ norm_nonneg _) hp1
  have hmono :
      ∫ ω, martingaleQuadSum d k ω ∂μ ≤
        ∫ ω, (∑ s ∈ Finset.range k, ‖d s ω‖ ^ p) ^ (1 / p) ∂μ := by
    refine integral_mono hint_q hint_rp fun ω ↦ ?_
    rw [martingaleQuadSum_def]
    exact sqrt_sum_sq_le_sum_rpow_div (Finset.range k) (fun s ↦ ‖d s ω‖)
      (fun s _ ↦ norm_nonneg _) hp0 hp2
  exact (hd.integral_norm_martingaleSum_le k).trans
    (mul_le_mul_of_nonneg_left hmono (by positivity))

/-- **Finite-horizon `Finset.range k` Hilbert-space martingale-difference inequality**: requires the
martingale-difference hypotheses only on `s < k`. -/
theorem integral_norm_sum_range_rpow_le_of_condExp_eq_zero
    {d : ℕ → Ω → E} {k : ℕ}
    (hd_meas : ∀ s < k, StronglyMeasurable[ℱ (s + 1)] (d s))
    (hd_int : ∀ s < k, Integrable (d s) μ)
    (hd_cond : ∀ s < k, μ[d s | ℱ s] =ᵐ[μ] 0)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫ ω, ‖∑ s ∈ Finset.range k, d s ω‖ ∂μ ≤
      2 * Real.sqrt 2 * ∫ ω, (∑ s ∈ Finset.range k, ‖d s ω‖ ^ p) ^ (1 / p) ∂μ := by
  let d' : ℕ → Ω → E := fun s ω ↦ if s < k then d s ω else 0
  have hd' : IsMartingaleDifference d' ℱ μ := by
    refine isMartingaleDifference_iff.mpr ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · by_cases hs : s < k
      · simpa only [d', hs, ↓reduceIte] using hd_meas s hs
      · rw [show d' s = 0 from funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs]
        exact stronglyMeasurable_zero
    · by_cases hs : s < k
      · simpa only [d', hs, ↓reduceIte] using hd_int s hs
      · rw [show d' s = 0 from funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs]
        exact integrable_zero Ω E μ
    · by_cases hs : s < k
      · simpa only [d', hs, ↓reduceIte] using hd_cond s hs
      · rw [show d' s = 0 from funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs,
          condExp_zero]
  have hsum_eq : ∀ ω, ∑ s ∈ Finset.range k, d s ω = martingaleSum d' k ω := fun ω ↦ by
    rw [martingaleSum_def]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp [d', Finset.mem_range.mp hs]
  have hrp_eq : ∀ ω,
      ∑ s ∈ Finset.range k, ‖d s ω‖ ^ p = ∑ s ∈ Finset.range k, ‖d' s ω‖ ^ p := fun ω ↦
    Finset.sum_congr rfl fun s hs ↦ by simp [d', Finset.mem_range.mp hs]
  simpa only [hsum_eq, hrp_eq] using hd'.integral_norm_martingaleSum_rpow_le hp1 hp2 k

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ s ∈ Finset.Icc 1 k, f s = ∑ s ∈ Finset.range k, f (s + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [add_comm]

/-- **`Finset.Icc 1 k` Hilbert-space martingale-difference inequality**: for `1 ≤ s ≤ k` with `d s`
strongly `ℱ s`-measurable, `μ`-integrable, and `μ[d s | ℱ (s - 1)] =ᵐ[μ] 0`, and any `p ∈ [1, 2]`,
`∫ ω, ‖∑ s ∈ Finset.Icc 1 k, d s ω‖ ∂μ ≤`
`2 * √2 * ∫ ω, (∑ s ∈ Finset.Icc 1 k, ‖d s ω‖ ^ p) ^ (1 / p) ∂μ`. -/
theorem integral_norm_sum_Icc_rpow_le_of_condExp_eq_zero
    {d : ℕ → Ω → E} {k : ℕ}
    (hd_meas : ∀ s ∈ Finset.Icc 1 k, StronglyMeasurable[ℱ s] (d s))
    (hd_int : ∀ s ∈ Finset.Icc 1 k, Integrable (d s) μ)
    (hd_cond : ∀ s ∈ Finset.Icc 1 k, μ[d s | ℱ (s - 1)] =ᵐ[μ] 0)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫ ω, ‖∑ s ∈ Finset.Icc 1 k, d s ω‖ ∂μ ≤
      2 * Real.sqrt 2 * ∫ ω, (∑ s ∈ Finset.Icc 1 k, ‖d s ω‖ ^ p) ^ (1 / p) ∂μ := by
  let e : ℕ → Ω → E := fun s ω ↦ d (s + 1) ω
  have hmem : ∀ s < k, s + 1 ∈ Finset.Icc 1 k := fun s hs ↦
    Finset.mem_Icc.mpr ⟨Nat.succ_pos s, hs⟩
  have hrange := integral_norm_sum_range_rpow_le_of_condExp_eq_zero (ℱ := ℱ) (μ := μ) (d := e)
    (k := k) (fun s hs ↦ hd_meas (s + 1) (hmem s hs)) (fun s hs ↦ hd_int (s + 1) (hmem s hs))
    (fun s hs ↦ by simpa only [Nat.add_sub_cancel] using hd_cond (s + 1) (hmem s hs)) hp1 hp2
  have hsum_eq : ∀ ω, ∑ s ∈ Finset.Icc 1 k, d s ω = ∑ s ∈ Finset.range k, e s ω :=
    fun ω ↦ sum_Icc_one_eq_sum_range k (fun s ↦ d s ω)
  have hrp_eq : ∀ ω, ∑ s ∈ Finset.Icc 1 k, ‖d s ω‖ ^ p = ∑ s ∈ Finset.range k, ‖e s ω‖ ^ p :=
    fun ω ↦ sum_Icc_one_eq_sum_range k (fun s ↦ ‖d s ω‖ ^ p)
  simpa only [hsum_eq, hrp_eq] using hrange

end VectorMomentIneq

/-! ### Non-vacuity and sharpness witnesses on `Bool` and `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def vmFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def vmFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_vmFairCoinMeasure :
    IsProbabilityMeasure vmFairCoinMeasure where
  measure_univ := by
    simp only [vmFairCoinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_vmFairCoinMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Bool → F) :
    ∫ b, f b ∂vmFairCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [vmFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def rademacherVec2 : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => EuclideanSpace.single 0 (1 : ℝ)
  | 0, false => -(EuclideanSpace.single 0 (1 : ℝ))
  | _ + 1, _ => 0

private lemma isMartingaleDifference_rademacherVec2 :
    IsMartingaleDifference rademacherVec2 vmFairCoinFiltration vmFairCoinMeasure := by
  let : IsProbabilityMeasure vmFairCoinMeasure := isProbabilityMeasure_vmFairCoinMeasure
  refine isMartingaleDifference_iff.mpr ⟨fun s ↦ ?_, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  · cases s with
    | zero =>
      rw [show rademacherVec2 0 = fun b : Bool ↦
          if b then EuclideanSpace.single 0 (1 : ℝ) else -(EuclideanSpace.single 0 (1 : ℝ)) from
        funext fun b ↦ by cases b <;> rfl]
      exact StronglyMeasurable.ite (by trivial) stronglyMeasurable_const stronglyMeasurable_const
    | succ k =>
      rw [show rademacherVec2 (k + 1) = 0 from funext fun _ ↦ rfl]
      exact stronglyMeasurable_zero
  · cases n with
    | zero =>
      change vmFairCoinMeasure[rademacherVec2 0 | ⊥] =ᵐ[vmFairCoinMeasure] 0
      rw [condExp_bot']
      exact ae_of_all _ fun _ ↦ by
        rw [integral_vmFairCoinMeasure, rademacherVec2, rademacherVec2, smul_neg, add_neg_cancel,
          smul_zero, Pi.zero_apply]
    | succ k =>
      rw [show rademacherVec2 (k + 1) = 0 by ext; rfl, condExp_zero]

/-- **Non-vacuity witness on `Bool` and `EuclideanSpace ℝ (Fin 2)`**: the Rademacher step along
`e₀` is a genuine vector martingale-difference sequence satisfying
`∫ ω, ‖martingaleSum d 1 ω‖ ∂μ = 1` and the $L^{3/2}$ moment inequality with constant `2 * √2`. -/
theorem exists_nontrivial_vector_mds_rpow_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsMartingaleDifference d ℱ μ ∧
      ∫ ω, ‖martingaleSum d 1 ω‖ ∂μ = 1 ∧
      ∫ ω, ‖martingaleSum d 1 ω‖ ∂μ ≤
        2 * Real.sqrt 2 *
          ∫ ω, (∑ s ∈ Finset.range 1, ‖d s ω‖ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) ∂μ := by
  let : IsProbabilityMeasure vmFairCoinMeasure := isProbabilityMeasure_vmFairCoinMeasure
  have h1 : ∫ ω, ‖martingaleSum rademacherVec2 1 ω‖ ∂vmFairCoinMeasure = 1 := by
    have hnorm : ∀ b, ‖martingaleSum rademacherVec2 1 b‖ = 1 := by
      rintro (_ | _) <;>
        simp [martingaleSum_succ, martingaleSum_zero, rademacherVec2]
    simp_rw [hnorm, integral_vmFairCoinMeasure, smul_eq_mul]; norm_num
  exact ⟨vmFairCoinMeasure, vmFairCoinFiltration, rademacherVec2,
    isProbabilityMeasure_vmFairCoinMeasure, isMartingaleDifference_rademacherVec2, h1,
    isMartingaleDifference_rademacherVec2.integral_norm_martingaleSum_rpow_le (by norm_num)
      (by norm_num) 1⟩

/-- **Sharpness witness on `Bool` and `EuclideanSpace ℝ (Fin 2)`**: conditional centering cannot be
dropped — the adapted integrable constant sequence `dTilde _ _ = e₀` fails
`MeasureTheory.IsMartingaleDifference`, and at horizon `k = 9` and exponent `p = 2` violates the
`2 * √2` bound (`9 > 2 * √2 * √9 = 6 * √2`). -/
theorem exists_not_martingaleDiff_vector_moment_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (dTilde : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ dTilde ∧ (∀ n, Integrable (dTilde n) μ) ∧
      ¬ IsMartingaleDifference dTilde ℱ μ ∧
      2 * Real.sqrt 2 *
          ∫ ω, (∑ s ∈ Finset.range 9, ‖dTilde s ω‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ∂μ <
        ∫ ω, ‖martingaleSum dTilde 9 ω‖ ∂μ := by
  let : IsProbabilityMeasure vmFairCoinMeasure := isProbabilityMeasure_vmFairCoinMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let dTilde : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hnot_md : ¬ IsMartingaleDifference dTilde vmFairCoinFiltration vmFairCoinMeasure := by
    intro hmd
    have h0 := hmd.condExp_ae_eq_zero 0
    rw [condExp_const (vmFairCoinFiltration.le 0) e₀] at h0
    have hint := integral_congr_ae h0
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
    simp only [Pi.zero_apply, integral_zero] at hint
    have hnorm := congrArg norm hint
    rw [he₀_norm, norm_zero] at hnorm
    norm_num at hnorm
  have hlhs : ∫ ω, ‖martingaleSum dTilde 9 ω‖ ∂vmFairCoinMeasure = 9 := by
    have hpt : ∀ b : Bool, ‖martingaleSum dTilde 9 b‖ = 9 := fun b ↦ by
      rw [martingaleSum_def]
      change ‖∑ s ∈ Finset.range 9, e₀‖ = 9
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, he₀_norm,
        Real.norm_natCast]
      norm_num
    simp_rw [hpt, integral_vmFairCoinMeasure, smul_eq_mul]; norm_num
  have hrhs :
      ∫ ω, (∑ s ∈ Finset.range 9, ‖dTilde s ω‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ∂vmFairCoinMeasure =
        3 := by
    have hpt : ∀ b : Bool,
        (∑ s ∈ Finset.range 9, ‖dTilde s b‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = 3 := fun b ↦ by
      simp only [dTilde, he₀_norm, Real.one_rpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, ← Real.sqrt_eq_rpow]
      rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp_rw [hpt, integral_vmFairCoinMeasure, smul_eq_mul]; norm_num
  have hlt : 2 * Real.sqrt 2 * 3 < 9 := by
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    linarith
  refine ⟨vmFairCoinMeasure, vmFairCoinFiltration, dTilde,
    isProbabilityMeasure_vmFairCoinMeasure, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ Integrable.of_finite, hnot_md, ?_⟩
  rw [hlhs, hrhs]; exact hlt

end Witnesses

end MeasureTheory
