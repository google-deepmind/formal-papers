module

public import PaperLib.NumberTheory.MultipleZeta.IteratedIntegral
public import PaperLib.NumberTheory.MultipleZeta.MultiVarPolylog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Variable Differentiation of Multi-Variable Polylogarithms and Goncharov Iterated Integrals

This module develops analytic first-variable differentiation of multi-variable multiple
polylogarithms `MultipleZeta.mvPolylog` on the open prefix-product domain together with real
Goncharov iterated integrals $G(a_1, \dots, a_k; y)$, their affine path-reversal symmetry, and
their exact dictionary to `MultipleZeta.mvPolylog`.

## Main declarations

- `MultipleZeta.mvPolylog_cons_zero_head`, `MultipleZeta.mvPolylog_ofReal_im_eq_zero`,
  `MultipleZeta.mvPolylog_singleton_ofReal`: zero-head vanishing, reality, and depth-$1$ bridge
- `MultipleZeta.hasDerivAt_mvPolylog_complex_cons_of_two_le`,
  `MultipleZeta.hasDerivAt_mvPolylog_complex_one_singleton`,
  `MultipleZeta.hasDerivAt_mvPolylog_complex_cons_one_cons`,
  `MultipleZeta.hasDerivAt_mvPolylog_cons_of_two_le`,
  `MultipleZeta.hasDerivAt_mvPolylog_one_singleton`,
  `MultipleZeta.hasDerivAt_mvPolylog_cons_one_cons`,
  `MultipleZeta.hasDerivAt_mvPolylog_re_cons_of_two_le`,
  `MultipleZeta.hasDerivAt_mvPolylog_re_one_singleton`,
  `MultipleZeta.hasDerivAt_mvPolylog_re_cons_one_cons`,
  `MultipleZeta.continuousOn_mvPolylog_cons`, `MultipleZeta.continuousOn_mvPolylog_re_cons`:
  complex, real, and real-part first-variable derivatives and continuity of `MultipleZeta.mvPolylog`
- `MultipleZeta.goncharovIntegral`, `MultipleZeta.continuousOn_goncharovIntegral`,
  `MultipleZeta.hasDerivAt_goncharovIntegral`, `MultipleZeta.mul_deriv_goncharovIntegral`,
  `MultipleZeta.goncharovIntegral_singleton`, `MultipleZeta.goncharovIntegral_eq_iteratedIntegral`,
  `MultipleZeta.goncharovIntegral_reverse_sub`: real Goncharov iterated integrals, calculus,
  straight-line bridge, and affine reversal symmetry
- `MultipleZeta.goncharovRatioTail`, `MultipleZeta.goncharovRatios`,
  `MultipleZeta.prod_take_goncharovRatios`,
  `MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt`,
  `MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog`,
  `MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_re_of_abs_lt`,
  `MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_re`: ratio dictionary and
  exact Goncharov-to-multiple-polylogarithm identity
- `MultipleZeta.goncharovIntegral_singleton_one_half`,
  `MultipleZeta.mvPolylog_one_one_third_three_fourths`: concrete depth-$1$ and depth-$2$
  special-value evaluations

## References

* David Broadhurst, Stephan Ohlmeyer, *Dickman multiple polylogarithms and the Lindemann-Furry
  letters*, arXiv:2305.00563 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Reality, Zero-Head Vanishing, and Depth-$1$ Specialization -/

section MVPolylogBasic

private lemma mvHarmonicSum_cons_zero_head (n k₁ : ℕ) (ks : List ℕ) (cs : List ℂ) :
    mvHarmonicSum n (k₁ :: ks) (0 :: cs) = 0 := by
  rw [mvHarmonicSum_cons]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)]

/-- Vanishing of `MultipleZeta.mvPolylog` at a zero leading argument:
$\mathrm{Li}_{k_1, \dots, k_d}(0, c_2, \dots, c_d) = 0$. -/
@[simp, grind =] theorem mvPolylog_cons_zero_head (k₁ : ℕ) (ks : List ℕ) (cs : List ℂ) :
    mvPolylog (k₁ :: ks) (0 :: cs) = 0 := by
  simp_rw [mvPolylog_def, mvHarmonicSum_cons_zero_head]
  exact tendsto_const_nhds.limUnder_eq

private lemma mvHarmonicSum_ofReal_im_eq_zero (n : ℕ) (k : List ℕ) (x : List ℝ) :
    (mvHarmonicSum n k (x.map Complex.ofReal)).im = 0 := by
  induction k generalizing n x with
  | nil => simp
  | cons k₁ ks ih =>
    cases x with
    | nil => simp
    | cons x₁ xs =>
      rw [List.map_cons, mvHarmonicSum_cons, Complex.im_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hterm : ((x₁ : ℂ) ^ m / (m : ℂ) ^ k₁).im = 0 := by
        rw [show (x₁ : ℂ) ^ m / (m : ℂ) ^ k₁ = ((x₁ ^ m / (m : ℝ) ^ k₁ : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_im _
      rw [Complex.mul_im, hterm, ih (m - 1) xs, mul_zero, zero_mul, add_zero]

private lemma list_prod_map_ofReal (x : List ℝ) :
    (x.map Complex.ofReal).prod = (x.prod : ℂ) := by
  induction x with | nil => simp | cons a as ih => simp [ih]

/-- Reality of `MultipleZeta.mvPolylog` on real arguments in the open prefix-product domain:
if $|\mathbf{k}| = |\mathbf{x}|$ and $|\prod_{i=1}^m x_i| < 1$ for all $1 \le m \le |\mathbf{x}|$,
then $\mathrm{Im}\,\mathrm{Li}_{\mathbf{k}}(\mathbf{x}) = 0$. -/
theorem mvPolylog_ofReal_im_eq_zero {k : List ℕ} {x : List ℝ} (hlen : k.length = x.length)
    (hx : ∀ m, 1 ≤ m → m ≤ x.length → |(x.take m).prod| < 1) :
    (mvPolylog k (x.map Complex.ofReal)).im = 0 := by
  have hpref : ∀ j < (x.map Complex.ofReal).length,
      ‖((x.map Complex.ofReal).take (j + 1)).prod‖ < 1 := fun j hj ↦ by
    rw [List.length_map] at hj
    rw [← List.map_take, list_prod_map_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact hx (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj)
  have ht := Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_mvHarmonicSum_of_norm_prod_take_lt_one (by simpa using hlen) hpref)
  have h0 : Tendsto (fun n ↦ (mvHarmonicSum n k (x.map Complex.ofReal)).im) atTop (𝓝 0) := by
    simp_rw [mvHarmonicSum_ofReal_im_eq_zero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique ht h0

/-- On real arguments with $|x| < 1$, depth-$1$ `MultipleZeta.mvPolylog` coincides with
`(MultipleZeta.polylog k x : ℂ)`. -/
theorem mvPolylog_singleton_ofReal {k : ℕ} {x : ℝ} (hx : |x| < 1) :
    mvPolylog [k] [(x : ℂ)] = (polylog k x : ℂ) := by
  have hz : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  rw [← multiplePolylog_singleton_ofReal]
  simpa only [List.replicate_zero] using
    mvPolylog_cons_replicate_one_eq_multiplePolylog (k₁ := k) (r := 0) (ks := []) (z := (x : ℂ))
      rfl (fun _ hc ↦ (List.not_mem_nil hc).elim) (Or.inr hz)

end MVPolylogBasic

/-! ### First-Variable Differentiation and Continuity of `MultipleZeta.mvPolylog` -/

section MVPolylogDerivative

private lemma norm_nat_add_one_complex (n : ℕ) : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
  rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private noncomputable def prefixProdSup (cs : List ℂ) : ℝ :=
  (Finset.range (cs.length + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun j ↦ ‖(cs.take j).prod‖

private lemma one_le_prefixProdSup (cs : List ℂ) : 1 ≤ prefixProdSup cs := by
  have h0 : ‖(cs.take 0).prod‖ ≤ prefixProdSup cs :=
    Finset.le_sup' (fun j ↦ ‖(cs.take j).prod‖) (Finset.mem_range.mpr (Nat.succ_pos cs.length))
  simpa using h0

private lemma norm_prod_take_le_prefixProdSup (cs : List ℂ) {j : ℕ} (hj : j ≤ cs.length) :
    ‖(cs.take j).prod‖ ≤ prefixProdSup cs :=
  Finset.le_sup' (fun i ↦ ‖(cs.take i).prod‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma norm_mul_prefixProdSup_lt_one {w : ℂ} {cs : List ℂ}
    (hdom : ∀ m, 1 ≤ m → m ≤ (w :: cs).length → ‖((w :: cs).take m).prod‖ < 1) :
    ‖w‖ * prefixProdSup cs < 1 := by
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
  · rw [← hw0, zero_mul]; exact zero_lt_one
  · rw [← lt_div_iff₀' hwpos]
    refine (Finset.sup'_lt_iff _).mpr fun j hj ↦ ?_
    rw [lt_div_iff₀' hwpos]
    have hj_le : j ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simpa [List.take_succ_cons, List.prod_cons, norm_mul] using
      hdom (j + 1) (Nat.succ_pos j) (by simp; omega)

private lemma norm_mvHarmonicSum_le_prefixProdSup {ks : List ℕ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) (n : ℕ) :
    ‖mvHarmonicSum n ks cs‖ ≤ prefixProdSup cs ^ (n + 1) * (n + 1 : ℝ) ^ ks.length := by
  have hP_pos : 0 < prefixProdSup cs := lt_of_lt_of_le zero_lt_one (one_le_prefixProdSup cs)
  let x₁ : ℂ := ((prefixProdSup cs)⁻¹ : ℝ)
  have hpref : ∀ j < (x₁ :: cs).length, ‖((x₁ :: cs).take (j + 1)).prod‖ ≤ 1 := fun j hj ↦ by
    have hj_le : j ≤ cs.length := by simpa using Nat.lt_succ_iff.mp hj
    rw [List.take_succ_cons, List.prod_cons, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le)]
    exact (mul_le_mul_of_nonneg_left (norm_prod_take_le_prefixProdSup cs hj_le)
      (inv_nonneg.mpr hP_pos.le)).trans_eq (inv_mul_cancel₀ hP_pos.ne')
  have hlog := norm_mul_pow_mvHarmonicSum_le_log_pow hlen hks hpref n
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hlog_le : (1 + Real.log (n + 1 : ℝ)) ^ ks.length ≤ (n + 1 : ℝ) ^ ks.length :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hn1])
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 1)]) ks.length
  have hnorm : ‖x₁ ^ (n + 1) * mvHarmonicSum n ks cs‖ =
      (prefixProdSup cs)⁻¹ ^ (n + 1) * ‖mvHarmonicSum n ks cs‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le)]
  have hmul : (prefixProdSup cs)⁻¹ ^ (n + 1) * ‖mvHarmonicSum n ks cs‖ ≤
      (n + 1 : ℝ) ^ ks.length := hnorm ▸ hlog.trans hlog_le
  have hres := mul_le_mul_of_nonneg_left hmul (pow_nonneg hP_pos.le (n + 1))
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hP_pos.ne', one_pow, one_mul] at hres
  exact hres

private lemma summable_add_one_pow_mul_geom (d : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ d * ρ ^ n) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one d
    (by rwa [Real.norm_of_nonneg hρ0.le] : ‖ρ‖ < 1)
  have h2 : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ d * ρ ^ (n + 1)) :=
    (h1.comp_injective (add_left_injective 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; push_cast; rfl
  exact (h2.mul_left ρ⁻¹).congr fun n ↦ by
    rw [pow_succ', ← mul_assoc, mul_comm ρ⁻¹ ((n + 1 : ℝ) ^ d), mul_assoc,
      inv_mul_cancel_left₀ hρ0.ne']

private lemma hasDerivAt_mvPolylog_complex_series {k₁ : ℕ} {ks : List ℕ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {w₀ : ℂ}
    (hdom : ∀ m, 1 ≤ m → m ≤ (w₀ :: cs).length → ‖((w₀ :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ mvPolylog (k₁ :: ks) (w :: cs))
      (∑' n : ℕ, (n + 1 : ℂ) * w₀ ^ n / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks cs) w₀ := by
  let P : ℝ := prefixProdSup cs
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one (one_le_prefixProdSup cs)
  have hwP : ‖w₀‖ * P < 1 := norm_mul_prefixProdSup_lt_one hdom
  let ρ : ℝ := (‖w₀‖ * P + 1) / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [mul_nonneg (norm_nonneg w₀) hP_pos.le]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  let R : ℝ := ρ / P
  have hw₀_mem : w₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hP_pos]; dsimp only [ρ]; linarith
  have htsum_ball : ∀ w ∈ Metric.ball (0 : ℂ) R,
      mvPolylog (k₁ :: ks) (w :: cs) =
        ∑' n : ℕ, w ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks cs := fun w hw ↦ by
    have hwP_lt : ‖w‖ * P < 1 :=
      ((lt_div_iff₀ hP_pos).mp (by rwa [Metric.mem_ball, dist_zero_right] at hw)).trans hρ1
    refine mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one (by simp [hlen]) fun j hj ↦ ?_
    rw [List.take_succ_cons, List.prod_cons, norm_mul]
    exact (mul_le_mul_of_nonneg_left
      (norm_prod_take_le_prefixProdSup cs (by simpa using Nat.lt_succ_iff.mp hj))
      (norm_nonneg w)).trans_lt hwP_lt
  have hd_tsum : HasDerivAt
      (fun w : ℂ ↦ ∑' n : ℕ, w ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks cs)
      (∑' n : ℕ, (n + 1 : ℂ) * w₀ ^ n / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks cs) w₀ := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R)
      (g := fun (n : ℕ) (w : ℂ) ↦ w ^ (n + 1) / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks cs)
      (g' := fun (n : ℕ) (w : ℂ) ↦
        (n + 1 : ℂ) * w ^ n / (n + 1 : ℂ) ^ k₁ * mvHarmonicSum n ks cs)
      ((summable_add_one_pow_mul_geom (ks.length + 1) hρ0 hρ1).mul_left P)
      Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
      (fun n w _ ↦ ?_) (fun n w hw ↦ ?_) (Metric.mem_ball_self (div_pos hρ0 hP_pos)) ?_ hw₀_mem
    · refine (((hasDerivAt_pow (n + 1) w).div_const ((n + 1 : ℂ) ^ k₁)).mul_const
        (mvHarmonicSum n ks cs)).congr_deriv ?_
      push_cast; ring
    · have hwR : ‖w‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_nat_add_one_complex]
      have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) ^ k₁ :=
        one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
      have hdiv_le : (n + 1 : ℝ) * ‖w‖ ^ n / (n + 1 : ℝ) ^ k₁ ≤ (n + 1 : ℝ) * R ^ n :=
        (div_le_self (by positivity) h1n).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR.le n) (by positivity))
      calc (n + 1 : ℝ) * ‖w‖ ^ n / (n + 1 : ℝ) ^ k₁ * ‖mvHarmonicSum n ks cs‖
          ≤ ((n + 1 : ℝ) * R ^ n) * (P ^ (n + 1) * (n + 1 : ℝ) ^ ks.length) :=
            mul_le_mul hdiv_le (norm_mvHarmonicSum_le_prefixProdSup hlen hks n)
              (norm_nonneg _) (by positivity)
        _ = P * ((n + 1 : ℝ) ^ (ks.length + 1) * ρ ^ n) := by
            have hRP : R * P = ρ := div_mul_cancel₀ ρ hP_pos.ne'
            rw [pow_succ' P n, pow_succ' (n + 1 : ℝ) ks.length, ← hRP, mul_pow]; ring
    · simp only [zero_pow (Nat.succ_ne_zero _), zero_div, zero_mul]; exact summable_zero
  exact hd_tsum.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw₀_mem) htsum_ball)

private lemma summable_pow_mul_mvHarmonicSum {ks : List ℕ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {w₀ : ℂ}
    (hdom : ∀ m, 1 ≤ m → m ≤ (w₀ :: cs).length → ‖((w₀ :: cs).take m).prod‖ < 1) :
    Summable (fun n : ℕ ↦ w₀ ^ n * mvHarmonicSum n ks cs) := by
  let P : ℝ := prefixProdSup cs
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one (one_le_prefixProdSup cs)
  have hwP : ‖w₀‖ * P < 1 := norm_mul_prefixProdSup_lt_one hdom
  let ρ : ℝ := (‖w₀‖ * P + 1) / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [mul_nonneg (norm_nonneg w₀) hP_pos.le]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  refine Summable.of_norm_bounded ((summable_add_one_pow_mul_geom ks.length hρ0 hρ1).mul_left P)
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖w₀‖ ^ n * ‖mvHarmonicSum n ks cs‖
      ≤ ‖w₀‖ ^ n * (P ^ (n + 1) * (n + 1 : ℝ) ^ ks.length) :=
        mul_le_mul_of_nonneg_left (norm_mvHarmonicSum_le_prefixProdSup hlen hks n) (by positivity)
    _ = P * ((n + 1 : ℝ) ^ ks.length * (‖w₀‖ * P) ^ n) := by rw [pow_succ' P n, mul_pow]; ring
    _ ≤ P * ((n + 1 : ℝ) ^ ks.length * ρ ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp only [ρ]; linarith) n) (by positivity))
          hP_pos.le

private lemma hasDerivAt_comp_mul_ofReal {g : ℂ → ℂ} {g' c₁ : ℂ} {y : ℝ}
    (hg : HasDerivAt g g' (c₁ * (y : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ g (c₁ * (t : ℂ))) (c₁ * g') y := by
  have hf : HasDerivAt (fun t : ℝ ↦ c₁ * (t : ℂ)) c₁ y :=
    ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c₁).congr_deriv (by simp)
  exact ((hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hf).congr_deriv (by simp [mul_comm])

/-- Complex first-variable derivative of `MultipleZeta.mvPolylog` for leading weight $k_1 \ge 2$:
on the open prefix-product domain at $w_0 \ne 0$,
$\frac{d}{dw}\mathrm{Li}_{k_1, \mathrm{ks}}(w, \mathrm{cs})\big|_{w=w_0} =
\mathrm{Li}_{k_1 - 1, \mathrm{ks}}(w_0, \mathrm{cs}) / w_0$. -/
theorem hasDerivAt_mvPolylog_complex_cons_of_two_le {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {ks : List ℕ}
    {cs : List ℂ} (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0)
    (hdom : ∀ m, 1 ≤ m → m ≤ (w₀ :: cs).length → ‖((w₀ :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ mvPolylog (k₁ :: ks) (w :: cs))
      (mvPolylog ((k₁ - 1) :: ks) (w₀ :: cs) / w₀) w₀ := by
  refine (hasDerivAt_mvPolylog_complex_series (k₁ := k₁) hlen hks hdom).congr_deriv ?_
  refine (eq_div_iff hw₀).mpr ?_
  rw [← tsum_mul_right, mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one (by simp [hlen])
    fun j hj ↦ hdom (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj)]
  refine tsum_congr fun n ↦ ?_
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  conv_lhs => rw [show k₁ = (k₁ - 1) + 1 by omega, pow_succ (n + 1 : ℂ) (k₁ - 1)]
  rw [pow_succ w₀ n]; field_simp [hn]

/-- Complex first-variable derivative of depth-$1$, weight-$1$ `MultipleZeta.mvPolylog`:
for $\|w_0\| < 1$, $\frac{d}{dw}\mathrm{Li}_1(w)\big|_{w=w_0} = (1 - w_0)^{-1}$. -/
theorem hasDerivAt_mvPolylog_complex_one_singleton {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ mvPolylog [1] [w]) (1 / (1 - w₀)) w₀ := by
  have hdom : ∀ m, 1 ≤ m → m ≤ ([w₀] : List ℂ).length → ‖(([w₀] : List ℂ).take m).prod‖ < 1 := by
    intro m hm1 hm2; obtain rfl : m = 1 := by simp at hm2; omega
    simpa using hw₀
  refine (hasDerivAt_mvPolylog_complex_series (k₁ := 1) (ks := []) (cs := []) rfl
    (fun _ h ↦ (List.not_mem_nil h).elim) hdom).congr_deriv ?_
  have hsimp : (fun n : ℕ ↦ (n + 1 : ℂ) * w₀ ^ n / (n + 1 : ℂ) ^ 1 * mvHarmonicSum n [] []) =
      fun n : ℕ ↦ w₀ ^ n := funext fun n ↦ by
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [pow_one, mvHarmonicSum_nil_left, mul_one, mul_div_cancel_left₀ _ hn]
  rw [hsimp, tsum_geometric_of_norm_lt_one hw₀, one_div]

/-- Complex first-variable derivative of weight-$1$, depth-$\ge 2$ `MultipleZeta.mvPolylog`:
on the open prefix-product domain,
$\frac{d}{dw}\mathrm{Li}_{1, k_2, \mathrm{ks}}(w, c_2, \mathrm{cs})\big|_{w=w_0} =
(1 - w_0)^{-1} \mathrm{Li}_{k_2, \mathrm{ks}}(w_0 c_2, \mathrm{cs})$. -/
theorem hasDerivAt_mvPolylog_complex_cons_one_cons {k₂ : ℕ} {ks : List ℕ} {c₂ : ℂ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hk₂ : 1 ≤ k₂) (hks : ∀ k ∈ ks, 1 ≤ k) {w₀ : ℂ}
    (hdom : ∀ m, 1 ≤ m → m ≤ (w₀ :: c₂ :: cs).length →
      ‖((w₀ :: c₂ :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ mvPolylog (1 :: k₂ :: ks) (w :: c₂ :: cs))
      (mvPolylog (k₂ :: ks) ((w₀ * c₂) :: cs) / (1 - w₀)) w₀ := by
  have hk2s : ∀ k ∈ k₂ :: ks, 1 ≤ k := fun k hk ↦ by
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hk₂
    · exact hks k hk'
  have hlen2 : (k₂ :: ks).length = (c₂ :: cs).length := by simp [hlen]
  refine (hasDerivAt_mvPolylog_complex_series (k₁ := 1) hlen2 hk2s hdom).congr_deriv ?_
  have hw₀_lt : ‖w₀‖ < 1 := by simpa using hdom 1 le_rfl (by simp)
  have h1w : (1 : ℂ) - w₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; simp at hw₀_lt
  refine (eq_div_iff h1w).mpr ?_
  have hterm_eq : (fun n : ℕ ↦ (n + 1 : ℂ) * w₀ ^ n / (n + 1 : ℂ) ^ 1 *
        mvHarmonicSum n (k₂ :: ks) (c₂ :: cs)) =
      fun n : ℕ ↦ w₀ ^ n * mvHarmonicSum n (k₂ :: ks) (c₂ :: cs) := funext fun n ↦ by
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [pow_one, mul_div_cancel_left₀ _ hn]
  rw [hterm_eq]
  have hsum := summable_pow_mul_mvHarmonicSum hlen2 hk2s hdom
  have hsum_mul : Summable (fun n : ℕ ↦ w₀ ^ (n + 1) * mvHarmonicSum n (k₂ :: ks) (c₂ :: cs)) :=
    (hsum.mul_left w₀).congr fun n ↦ by rw [pow_succ']; ring
  have hsum_shift :
      Summable (fun n : ℕ ↦ w₀ ^ (n + 1) * mvHarmonicSum (n + 1) (k₂ :: ks) (c₂ :: cs)) :=
    (summable_nat_add_iff 1).mpr hsum
  have htele : (∑' n : ℕ, w₀ ^ n * mvHarmonicSum n (k₂ :: ks) (c₂ :: cs)) * (1 - w₀) =
      ∑' n : ℕ, (w₀ * c₂) ^ (n + 1) / (n + 1 : ℂ) ^ k₂ * mvHarmonicSum n ks cs := by
    rw [mul_sub, mul_one, ← tsum_mul_right, hsum.tsum_eq_zero_add,
      mvHarmonicSum_zero_of_ne_nil (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
      mul_zero, zero_add,
      show (fun n : ℕ ↦ w₀ ^ n * mvHarmonicSum n (k₂ :: ks) (c₂ :: cs) * w₀) =
        fun n : ℕ ↦ w₀ ^ (n + 1) * mvHarmonicSum n (k₂ :: ks) (c₂ :: cs) from
        funext fun n ↦ by rw [pow_succ]; ring,
      ← hsum_shift.tsum_sub hsum_mul]
    refine tsum_congr fun n ↦ ?_
    rw [mvHarmonicSum_succ, mul_add, add_sub_cancel_left, mul_pow]; ring
  rw [htele, mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one (by simp [hlen])]
  intro j hj
  simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using
    hdom (j + 2) (by omega) (by simp at hj ⊢; omega)

/-- Real-variable derivative of `MultipleZeta.mvPolylog` for leading weight $k_1 \ge 2$:
at $y \ne 0$ in the open prefix-product domain,
$\frac{d}{dt}\mathrm{Li}_{k_1, \mathrm{ks}}(c_1 t, \mathrm{cs})\big|_{t=y} =
\mathrm{Li}_{k_1 - 1, \mathrm{ks}}(c_1 y, \mathrm{cs}) / y$. -/
theorem hasDerivAt_mvPolylog_cons_of_two_le {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {ks : List ℕ} {c₁ : ℂ}
    {cs : List ℂ} (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {y : ℝ} (hy : y ≠ 0)
    (hdom : ∀ m, 1 ≤ m → m ≤ (c₁ * (y : ℂ) :: cs).length →
      ‖((c₁ * (y : ℂ) :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ mvPolylog (k₁ :: ks) (c₁ * (t : ℂ) :: cs))
      (mvPolylog ((k₁ - 1) :: ks) (c₁ * (y : ℂ) :: cs) / (y : ℂ)) y := by
  by_cases hc₁ : c₁ = 0
  · subst hc₁; simp only [zero_mul, mvPolylog_cons_zero_head, zero_div]
    exact hasDerivAt_const y (0 : ℂ)
  · have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    refine (hasDerivAt_comp_mul_ofReal (hasDerivAt_mvPolylog_complex_cons_of_two_le hk₁ hlen hks
      (mul_ne_zero hc₁ hyc) hdom)).congr_deriv ?_
    field_simp [hc₁, hyc]

/-- Real-variable derivative of depth-$1$, weight-$1$ `MultipleZeta.mvPolylog`:
for $\|c_1 y\| < 1$, $\frac{d}{dt}\mathrm{Li}_1(c_1 t)\big|_{t=y} = c_1 / (1 - c_1 y)$. -/
theorem hasDerivAt_mvPolylog_one_singleton {c₁ : ℂ} {y : ℝ} (hdom : ‖c₁ * (y : ℂ)‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ mvPolylog [1] [c₁ * (t : ℂ)]) (c₁ / (1 - c₁ * (y : ℂ))) y :=
  (hasDerivAt_comp_mul_ofReal (hasDerivAt_mvPolylog_complex_one_singleton hdom)).congr_deriv
    (by ring)

/-- Real-variable derivative of weight-$1$, depth-$\ge 2$ `MultipleZeta.mvPolylog`:
on the open prefix-product domain,
$\frac{d}{dt}\mathrm{Li}_{1, k_2, \mathrm{ks}}(c_1 t, c_2, \mathrm{cs})\big|_{t=y} =
\frac{c_1}{1 - c_1 y}\,\mathrm{Li}_{k_2, \mathrm{ks}}(c_1 c_2 y, \mathrm{cs})$. -/
theorem hasDerivAt_mvPolylog_cons_one_cons {k₂ : ℕ} {ks : List ℕ} {c₁ c₂ : ℂ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hk₂ : 1 ≤ k₂) (hks : ∀ k ∈ ks, 1 ≤ k) {y : ℝ}
    (hdom : ∀ m, 1 ≤ m → m ≤ (c₁ * (y : ℂ) :: c₂ :: cs).length →
      ‖((c₁ * (y : ℂ) :: c₂ :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ mvPolylog (1 :: k₂ :: ks) (c₁ * (t : ℂ) :: c₂ :: cs))
      (c₁ / (1 - c₁ * (y : ℂ)) * mvPolylog (k₂ :: ks) ((c₁ * c₂ * (y : ℂ)) :: cs)) y := by
  refine (hasDerivAt_comp_mul_ofReal
    (hasDerivAt_mvPolylog_complex_cons_one_cons hlen hk₂ hks hdom)).congr_deriv ?_
  rw [show c₁ * (y : ℂ) * c₂ = c₁ * c₂ * (y : ℂ) by ring]; ring

/-- Real-part derivative of `MultipleZeta.mvPolylog` for leading weight $k_1 \ge 2$ at $y \ne 0$. -/
theorem hasDerivAt_mvPolylog_re_cons_of_two_le {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {ks : List ℕ} {c₁ : ℂ}
    {cs : List ℂ} (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {y : ℝ} (hy : y ≠ 0)
    (hdom : ∀ m, 1 ≤ m → m ≤ (c₁ * (y : ℂ) :: cs).length →
      ‖((c₁ * (y : ℂ) :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ (mvPolylog (k₁ :: ks) (c₁ * (t : ℂ) :: cs)).re)
      ((mvPolylog ((k₁ - 1) :: ks) (c₁ * (y : ℂ) :: cs)).re / y) y := by
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_mvPolylog_cons_of_two_le hk₁ hlen hks hy hdom)).congr_deriv ?_
  simp only [Complex.reCLM_apply, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Real-part derivative of depth-$1$, weight-$1$ `MultipleZeta.mvPolylog`. -/
theorem hasDerivAt_mvPolylog_re_one_singleton {c₁ : ℂ} {y : ℝ} (hdom : ‖c₁ * (y : ℂ)‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ (mvPolylog [1] [c₁ * (t : ℂ)]).re)
      (c₁ / (1 - c₁ * (y : ℂ))).re y :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mvPolylog_one_singleton hdom)

/-- Real-part derivative of weight-$1$, depth-$\ge 2$ `MultipleZeta.mvPolylog`. -/
theorem hasDerivAt_mvPolylog_re_cons_one_cons {k₂ : ℕ} {ks : List ℕ} {c₁ c₂ : ℂ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hk₂ : 1 ≤ k₂) (hks : ∀ k ∈ ks, 1 ≤ k) {y : ℝ}
    (hdom : ∀ m, 1 ≤ m → m ≤ (c₁ * (y : ℂ) :: c₂ :: cs).length →
      ‖((c₁ * (y : ℂ) :: c₂ :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ (mvPolylog (1 :: k₂ :: ks) (c₁ * (t : ℂ) :: c₂ :: cs)).re)
      (c₁ / (1 - c₁ * (y : ℂ)) * mvPolylog (k₂ :: ks) ((c₁ * c₂ * (y : ℂ)) :: cs)).re y :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_mvPolylog_cons_one_cons hlen hk₂ hks hdom)

/-- Continuity of $t \mapsto \mathrm{Li}_{k_1, \mathrm{ks}}(c_1 t, \mathrm{cs})$ on any real set
contained in the open prefix-product domain. -/
theorem continuousOn_mvPolylog_cons {k₁ : ℕ} {ks : List ℕ} {c₁ : ℂ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {s : Set ℝ}
    (hdom : ∀ y ∈ s, ∀ m, 1 ≤ m → m ≤ (c₁ * (y : ℂ) :: cs).length →
      ‖((c₁ * (y : ℂ) :: cs).take m).prod‖ < 1) :
    ContinuousOn (fun t : ℝ ↦ mvPolylog (k₁ :: ks) (c₁ * (t : ℂ) :: cs)) s := fun y hy ↦
  let hd := hasDerivAt_comp_mul_ofReal
    (hasDerivAt_mvPolylog_complex_series (k₁ := k₁) hlen hks (hdom y hy))
  hd.continuousAt.continuousWithinAt

/-- Continuity of $t \mapsto \mathrm{Re}\,\mathrm{Li}_{k_1, \mathrm{ks}}(c_1 t, \mathrm{cs})$ on
any real set contained in the open prefix-product domain. -/
theorem continuousOn_mvPolylog_re_cons {k₁ : ℕ} {ks : List ℕ} {c₁ : ℂ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {s : Set ℝ}
    (hdom : ∀ y ∈ s, ∀ m, 1 ≤ m → m ≤ (c₁ * (y : ℂ) :: cs).length →
      ‖((c₁ * (y : ℂ) :: cs).take m).prod‖ < 1) :
    ContinuousOn (fun t : ℝ ↦ (mvPolylog (k₁ :: ks) (c₁ * (t : ℂ) :: cs)).re) s :=
  Complex.continuous_re.comp_continuousOn (continuousOn_mvPolylog_cons hlen hks hdom)

end MVPolylogDerivative

/-! ### Real Goncharov Iterated Integrals and Path Reversal -/

section GoncharovIteratedIntegral

/-- Real Goncharov iterated integral (hyperlogarithm)
$G(a_1, \dots, a_k; y) = \int_0^y \frac{dx_1}{x_1 - a_1} \int_0^{x_1} \frac{dx_2}{x_2 - a_2}
\cdots \int_0^{x_{k-1}} \frac{dx_k}{x_k - a_k}$, with $G(\varnothing; y) = 1$. -/
@[expose] noncomputable def goncharovIntegral : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a :: rest, y => ∫ x in (0 : ℝ)..y, goncharovIntegral rest x / (x - a)

/-- Explicit recursive definition of `MultipleZeta.goncharovIntegral`. -/
theorem goncharovIntegral_def (as : List ℝ) (y : ℝ) :
    goncharovIntegral as y = match as with
      | [] => 1
      | a :: rest => ∫ x in (0 : ℝ)..y, goncharovIntegral rest x / (x - a) := by
  cases as <;> rfl

/-- At the empty letter list, $G(\varnothing; y) = 1$. -/
@[simp, grind =] theorem goncharovIntegral_nil (y : ℝ) : goncharovIntegral [] y = 1 := rfl

/-- Recursive integral unfolding $G(a :: \mathrm{rest}; y) =
\int_0^y \frac{G(\mathrm{rest}; x)}{x - a}\,dx$. -/
theorem goncharovIntegral_cons (a : ℝ) (rest : List ℝ) (y : ℝ) :
    goncharovIntegral (a :: rest) y =
      ∫ x in (0 : ℝ)..y, goncharovIntegral rest x / (x - a) := rfl

/-- For any nonempty letter list $\mathbf{a}$, $G(\mathbf{a}; 0) = 0$. -/
@[simp, grind =] theorem goncharovIntegral_zero_of_ne_nil {as : List ℝ} (has : as ≠ []) :
    goncharovIntegral as 0 = 0 := by
  cases as with
  | nil => contradiction
  | cons a rest => simp [goncharovIntegral_cons]

private lemma continuousOn_intervalIntegral_zero_of_convex {f : ℝ → ℝ} {I : Set ℝ}
    (h0 : (0 : ℝ) ∈ I) (hconv : Convex ℝ I) (hf : ContinuousOn f I) :
    ContinuousOn (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, f x) I := fun y₀ hy₀ ↦ by
  obtain ⟨b₁, hb₁I, hb₁_le, hmem₁⟩ : ∃ b₁ ∈ I, b₁ ≤ y₀ ∧ Set.Ici b₁ ∈ 𝓝[I] y₀ := by
    by_cases h : ∃ b₁ ∈ I, b₁ < y₀
    · rcases h with ⟨b₁, hb₁I, hb₁_lt⟩
      exact ⟨b₁, hb₁I, hb₁_lt.le, nhdsWithin_le_nhds (Ici_mem_nhds hb₁_lt)⟩
    · push Not at h
      exact ⟨y₀, hy₀, le_rfl, Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ h x hx⟩
  obtain ⟨b₂, hb₂I, hy₀_le, hmem₂⟩ : ∃ b₂ ∈ I, y₀ ≤ b₂ ∧ Set.Iic b₂ ∈ 𝓝[I] y₀ := by
    by_cases h : ∃ b₂ ∈ I, y₀ < b₂
    · rcases h with ⟨b₂, hb₂I, hb₂_gt⟩
      exact ⟨b₂, hb₂I, hb₂_gt.le, nhdsWithin_le_nhds (Iic_mem_nhds hb₂_gt)⟩
    · push Not at h
      exact ⟨y₀, hy₀, le_rfl, Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ h x hx⟩
  let c₁ : ℝ := min 0 b₁
  let c₂ : ℝ := max 0 b₂
  have hc₁I : c₁ ∈ I := by rcases le_total 0 b₁ with h | h <;> simp [c₁, h, h0, hb₁I]
  have hc₂I : c₂ ∈ I := by rcases le_total 0 b₂ with h | h <;> simp [c₂, h, h0, hb₂I]
  have hc₁₂ : c₁ ≤ c₂ := (min_le_right 0 b₁).trans (hb₁_le.trans (hy₀_le.trans (le_max_right 0 b₂)))
  have hsub : Set.uIcc c₁ c₂ ⊆ I := by
    rw [Set.uIcc_of_le hc₁₂]; exact hconv.ordConnected.out hc₁I hc₂I
  have hint : IntervalIntegrable f volume c₁ c₂ := (hf.mono hsub).intervalIntegrable
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [Set.uIcc_of_le hc₁₂]; exact ⟨min_le_left 0 b₁, le_max_left 0 b₂⟩)
  have hy₀_mem : y₀ ∈ Set.uIcc c₁ c₂ := by
    rw [Set.uIcc_of_le hc₁₂]
    exact ⟨(min_le_right 0 b₁).trans hb₁_le, hy₀_le.trans (le_max_right 0 b₂)⟩
  have hnhds : Set.uIcc c₁ c₂ ∈ 𝓝[I] y₀ := by
    rw [Set.uIcc_of_le hc₁₂]
    exact Filter.mem_of_superset (Filter.inter_mem hmem₁ hmem₂) fun _ hx ↦
      ⟨(min_le_right 0 b₁).trans hx.1, hx.2.trans (le_max_right 0 b₂)⟩
  exact (hprim y₀ hy₀_mem).mono_of_mem_nhdsWithin hnhds

/-- Continuity of `MultipleZeta.goncharovIntegral` on any convex set $I \subseteq \mathbb{R}$
containing $0$ and avoiding all poles $a \in \mathbf{a}$. -/
theorem continuousOn_goncharovIntegral {as : List ℝ} {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (hconv : Convex ℝ I) (havoid : ∀ a ∈ as, a ∉ I) :
    ContinuousOn (goncharovIntegral as) I := by
  induction as with
  | nil => exact continuousOn_const
  | cons a rest ih =>
    have hrest := ih fun b hb ↦ havoid b (List.mem_cons_of_mem a hb)
    exact continuousOn_intervalIntegral_zero_of_convex h0 hconv
      (hrest.div (continuousOn_id.sub continuousOn_const) fun x hx ↦
        sub_ne_zero.mpr fun hxa ↦ havoid a List.mem_cons_self (hxa ▸ hx))

/-- Differentiation of `MultipleZeta.goncharovIntegral` on any open convex set
$I \subseteq \mathbb{R}$ containing $0$ and avoiding all poles in $a :: \mathrm{rest}$:
$\frac{d}{dy} G(a :: \mathrm{rest}; y) = G(\mathrm{rest}; y) / (y - a)$. -/
theorem hasDerivAt_goncharovIntegral {a : ℝ} {rest : List ℝ} {I : Set ℝ} (hopen : IsOpen I)
    (h0 : (0 : ℝ) ∈ I) (hconv : Convex ℝ I) (havoid : ∀ b ∈ a :: rest, b ∉ I) {y : ℝ}
    (hy : y ∈ I) :
    HasDerivAt (goncharovIntegral (a :: rest)) (goncharovIntegral rest y / (y - a)) y := by
  have hrest := continuousOn_goncharovIntegral h0 hconv
    fun b hb ↦ havoid b (List.mem_cons_of_mem a hb)
  have hquot : ContinuousOn (fun x : ℝ ↦ goncharovIntegral rest x / (x - a)) I :=
    hrest.div (continuousOn_id.sub continuousOn_const) fun x hx ↦
      sub_ne_zero.mpr fun hxa ↦ havoid a List.mem_cons_self (hxa ▸ hx)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hquot.mono (hconv.ordConnected.uIcc_subset h0 hy)).intervalIntegrable)
    (hquot.stronglyMeasurableAtFilter hopen y hy) (hquot.continuousAt (hopen.mem_nhds hy))

/-- Differential recurrence $(y - a) \frac{d}{dy} G(a :: \mathrm{rest}; y) = G(\mathrm{rest}; y)$
on any open convex pole-avoiding interval $I$ containing $0$. -/
theorem mul_deriv_goncharovIntegral {a : ℝ} {rest : List ℝ} {I : Set ℝ} (hopen : IsOpen I)
    (h0 : (0 : ℝ) ∈ I) (hconv : Convex ℝ I) (havoid : ∀ b ∈ a :: rest, b ∉ I) {y : ℝ}
    (hy : y ∈ I) :
    (y - a) * deriv (goncharovIntegral (a :: rest)) y = goncharovIntegral rest y := by
  rw [(hasDerivAt_goncharovIntegral hopen h0 hconv havoid hy).deriv]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr fun hya ↦ havoid a List.mem_cons_self (hya ▸ hy))

/-- Depth-$1$ logarithmic evaluation: for $|y| < |a|$, $G([a]; y) = \log(1 - y / a)$. -/
theorem goncharovIntegral_singleton {a y : ℝ} (h : |y| < |a|) :
    goncharovIntegral [a] y = Real.log (1 - y / a) := by
  have ha0 : a ≠ 0 := by
    intro ha; subst ha; rw [abs_zero] at h; exact not_lt_of_ge (abs_nonneg y) h
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) y, 0 < 1 - x / a := fun x hx ↦ by
    have hx_le : |x| ≤ |y| := by
      rcases le_total 0 y with hy0 | hy0
      · rw [Set.uIcc_of_le hy0] at hx
        rw [abs_of_nonneg hx.1, abs_of_nonneg hy0]; exact hx.2
      · rw [Set.uIcc_of_ge hy0] at hx
        rw [abs_of_nonpos hx.2, abs_of_nonpos hy0]; linarith [hx.1]
    have hdiv : |x / a| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr ha0)]; exact hx_le.trans_lt h
    linarith [(abs_lt.mp hdiv).2]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 - t / a)) (1 / (x - a)) x := fun x hx ↦ by
    have hne : 1 - x / a ≠ 0 := (hpos x hx).ne'
    have hxa : x - a ≠ 0 := fun h ↦ hne (by rw [show x = a by linarith, div_self ha0, sub_self])
    have hax : a - x ≠ 0 := fun h ↦ hxa (by linarith)
    refine ((Real.hasDerivAt_log hne).comp x
      (((hasDerivAt_id x).div_const a).const_sub 1)).congr_deriv ?_
    rw [show 1 - x / a = (a - x) / a by field_simp [ha0]]
    field_simp [ha0, hxa, hax]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / (x - a)) volume 0 y :=
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx hxa ↦ by
      change x - a = 0 at hxa
      have hx_eq : x = a := by linarith
      exact (hpos x hx).ne' (by rw [hx_eq, div_self ha0, sub_self])).intervalIntegrable
  rw [goncharovIntegral_cons]
  simpa only [goncharovIntegral_nil, zero_div, sub_zero, Real.log_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

/-- Bridge from `MultipleZeta.goncharovIntegral` to `MultipleZeta.iteratedIntegral`:
$(G(\mathbf{a}; y) : \mathbb{C}) =
\int_0^y \frac{dt}{t - a_k} \cdots \frac{dt}{t - a_1}$. -/
theorem goncharovIntegral_eq_iteratedIntegral (as : List ℝ) (y : ℝ) :
    (goncharovIntegral as y : ℂ) =
      iteratedIntegral 0 (y : ℂ) (as.reverse.map fun (a : ℝ) (t : ℂ) ↦ (t - (a : ℂ))⁻¹) := by
  induction as generalizing y with
  | nil => simp
  | cons a rest ih =>
    rw [goncharovIntegral_cons, List.reverse_cons, List.map_append, List.map_singleton,
      ← Complex.ofReal_zero, iteratedIntegral_real_concat, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_sub, ← ih t, div_eq_mul_inv]

private lemma iteratedIntegral_map_const_mul (a b c : ℂ) (fs : List (ℂ → ℂ)) :
    iteratedIntegral a b (fs.map fun f t ↦ c * f t) = c ^ fs.length * iteratedIntegral a b fs := by
  induction fs using List.reverseRecOn generalizing b with
  | nil => simp
  | append_singleton rest f ih =>
    rw [List.map_append, List.map_singleton, iteratedIntegral_concat, iteratedIntegral_concat,
      List.length_append, List.length_singleton, pow_succ]
    have hfun : (fun z : ℂ ↦ iteratedIntegral a z (rest.map fun g t ↦ c * g t)) =
        fun z : ℂ ↦ c ^ rest.length * iteratedIntegral a z rest := funext fun z ↦ ih z
    rw [hfun, pathIntStep_const_mul_left, pathIntStep_const_mul_right]; ring

/-- Path-reversal affine substitution symmetry for real Goncharov iterated integrals:
whenever no pole $a \in \mathbf{a}$ lies in the closed segment between $0$ and $y$,
$G(y - a_k, \dots, y - a_1; y) = (-1)^k G(a_1, \dots, a_k; y)$. -/
theorem goncharovIntegral_reverse_sub {as : List ℝ} {y : ℝ}
    (havoid : ∀ a ∈ as, a ∉ Set.uIcc 0 y) :
    goncharovIntegral (as.reverse.map fun a ↦ y - a) y =
      (-1 : ℝ) ^ as.length * goncharovIntegral as y := by
  let fs : List (ℂ → ℂ) := as.reverse.map fun (a : ℝ) (t : ℂ) ↦ (t - (a : ℂ))⁻¹
  have hfs_cont : ∀ f ∈ fs, ContinuousOn f (segment ℝ (0 : ℂ) (y : ℂ)) := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨a, ha, rfl⟩
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz hza ↦ ?_
    rw [segment_eq_image'] at hz; rcases hz with ⟨u, hu, rfl⟩
    have huy : u * y = a := Complex.ofReal_injective (by
      simpa [Complex.real_smul] using sub_eq_zero.mp hza)
    apply havoid a (List.mem_reverse.mp ha)
    rw [← huy]
    rcases le_total 0 y with hy0 | hy0
    · rw [Set.uIcc_of_le hy0]; exact ⟨mul_nonneg hu.1 hy0, mul_le_of_le_one_left hy0 hu.2⟩
    · rw [Set.uIcc_of_ge hy0]
      exact ⟨by nlinarith [hu.1, hu.2, hy0], mul_nonpos_of_nonneg_of_nonpos hu.1 hy0⟩
  let gs : List (ℂ → ℂ) :=
    (as.reverse.map fun a ↦ y - a).reverse.map fun (b : ℝ) (t : ℂ) ↦ (t - (b : ℂ))⁻¹
  have hmap : (fs.reverse.map fun f t ↦ f (0 + (y : ℂ) - t)) =
      gs.map fun g t ↦ (-1 : ℂ) * g t := by
    simp only [fs, gs, List.map_reverse, List.reverse_reverse, List.map_map]
    refine List.map_congr_left fun a _ ↦ funext fun t ↦ ?_
    simp only [Function.comp_apply, zero_add, Complex.ofReal_sub]
    rw [show (y : ℂ) - t - (a : ℂ) = -(t - ((y : ℂ) - (a : ℂ))) by ring, inv_neg]; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    goncharovIntegral_eq_iteratedIntegral, goncharovIntegral_eq_iteratedIntegral,
    iteratedIntegral_reverse hfs_cont, hmap, iteratedIntegral_map_const_mul,
    show gs.length = as.length by simp [gs], ← mul_assoc, ← mul_pow,
    show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]

end GoncharovIteratedIntegral

/-! ### Goncharov-to-Multiple-Polylogarithm Dictionary -/

section GoncharovDictionary

/-- Tail ratio list $[a / b_1, b_1 / b_2, \dots, b_{m-1} / b_m]$ in $\mathbb{C}$ associated to a
leading pole $a \in \mathbb{R}$ and subsequent poles $[b_1, \dots, b_m]$. -/
@[expose] noncomputable def goncharovRatioTail : ℝ → List ℝ → List ℂ
  | _, [] => []
  | a, b :: rest => ((a / b : ℝ) : ℂ) :: goncharovRatioTail b rest

/-- Explicit recursive definition of `MultipleZeta.goncharovRatioTail`. -/
theorem goncharovRatioTail_def (a : ℝ) (bs : List ℝ) :
    goncharovRatioTail a bs = match bs with
      | [] => []
      | b :: rest => ((a / b : ℝ) : ℂ) :: goncharovRatioTail b rest := by
  cases bs <;> rfl

/-- Empty-tail evaluation of `MultipleZeta.goncharovRatioTail`. -/
@[simp, grind =] theorem goncharovRatioTail_nil (a : ℝ) : goncharovRatioTail a [] = [] := rfl

/-- Cons unfolding of `MultipleZeta.goncharovRatioTail`. -/
@[simp, grind =] theorem goncharovRatioTail_cons (a b : ℝ) (rest : List ℝ) :
    goncharovRatioTail a (b :: rest) = ((a / b : ℝ) : ℂ) :: goncharovRatioTail b rest := rfl

/-- Length preservation for `MultipleZeta.goncharovRatioTail`. -/
@[simp, grind =] theorem goncharovRatioTail_length (a : ℝ) (bs : List ℝ) :
    (goncharovRatioTail a bs).length = bs.length := by
  induction bs generalizing a with | nil => rfl | cons b rest ih => simp [ih]

/-- Ratio argument list $[y / a_1, a_1 / a_2, \dots, a_{k-1} / a_k]$ in $\mathbb{C}$ converting
the Goncharov iterated integral $G(a_1, \dots, a_k; y)$ into `MultipleZeta.mvPolylog`. -/
@[expose] noncomputable def goncharovRatios : List ℝ → ℝ → List ℂ
  | [], _ => []
  | a₁ :: rest, y => ((y / a₁ : ℝ) : ℂ) :: goncharovRatioTail a₁ rest

/-- Explicit recursive definition of `MultipleZeta.goncharovRatios`. -/
theorem goncharovRatios_def (as : List ℝ) (y : ℝ) :
    goncharovRatios as y = match as with
      | [] => []
      | a₁ :: rest => ((y / a₁ : ℝ) : ℂ) :: goncharovRatioTail a₁ rest := by
  cases as <;> rfl

/-- Empty-list evaluation of `MultipleZeta.goncharovRatios`. -/
@[simp, grind =] theorem goncharovRatios_nil (y : ℝ) : goncharovRatios [] y = [] := rfl

/-- Cons unfolding of `MultipleZeta.goncharovRatios`. -/
@[simp, grind =] theorem goncharovRatios_cons (a₁ : ℝ) (rest : List ℝ) (y : ℝ) :
    goncharovRatios (a₁ :: rest) y = ((y / a₁ : ℝ) : ℂ) :: goncharovRatioTail a₁ rest := rfl

/-- Length preservation for `MultipleZeta.goncharovRatios`. -/
@[simp, grind =] theorem goncharovRatios_length (as : List ℝ) (y : ℝ) :
    (goncharovRatios as y).length = as.length := by
  cases as with | nil => rfl | cons _ _ => simp

private lemma prod_take_goncharovRatioTail {a : ℝ} {bs : List ℝ} (ha : a ≠ 0)
    (hbs : ∀ b ∈ bs, b ≠ 0) {j : ℕ} (hj : j < bs.length) :
    ((goncharovRatioTail a bs).take (j + 1)).prod = ((a / bs[j] : ℝ) : ℂ) := by
  induction bs generalizing a j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero => simp
    | succ j' =>
      have hb : b ≠ 0 := hbs b List.mem_cons_self
      rw [goncharovRatioTail_cons, List.take_succ_cons, List.prod_cons,
        ih hb (fun c hc ↦ hbs c (List.mem_cons_of_mem b hc)) (Nat.lt_of_succ_lt_succ hj)]
      simp only [List.getElem_cons_succ, ← Complex.ofReal_mul, div_mul_div_cancel₀ hb]

/-- Telescoping prefix product of `MultipleZeta.goncharovRatios`: when all poles $a \in \mathbf{a}$
are nonzero, the $(j + 1)$-st prefix product of `goncharovRatios as y` equals $y / a_j$. -/
theorem prod_take_goncharovRatios {as : List ℝ} (hne : ∀ a ∈ as, a ≠ 0) (y : ℝ) {j : ℕ}
    (hj : j < as.length) :
    ((goncharovRatios as y).take (j + 1)).prod = ((y / as[j] : ℝ) : ℂ) := by
  cases as with
  | nil => simp at hj
  | cons a₁ rest =>
    cases j with
    | zero => simp
    | succ j' =>
      have ha₁ : a₁ ≠ 0 := hne a₁ List.mem_cons_self
      rw [goncharovRatios_cons, List.take_succ_cons, List.prod_cons,
        prod_take_goncharovRatioTail ha₁ (fun b hb ↦ hne b (List.mem_cons_of_mem a₁ hb))
          (Nat.lt_of_succ_lt_succ hj)]
      simp only [List.getElem_cons_succ, ← Complex.ofReal_mul, div_mul_div_cancel₀ ha₁]

/-- **Goncharov-to-Multiple-Polylogarithm Dictionary** (symmetric domain): whenever $|y| < |a|$
for every $a \in \mathbf{a}$,
$(-1)^{|\mathbf{a}|} G(\mathbf{a}; y) = \mathrm{Li}_{1, \dots, 1}(y/a_1, a_1/a_2, \dots)$. -/
theorem neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt {as : List ℝ} {y : ℝ}
    (habs : ∀ a ∈ as, |y| < |a|) :
    ((-1 : ℝ) ^ as.length * goncharovIntegral as y : ℂ) =
      mvPolylog (List.replicate as.length 1) (goncharovRatios as y) := by
  induction as generalizing y with
  | nil => simp
  | cons a₁ rest ih =>
    have ha₁_abs : |y| < |a₁| := habs a₁ List.mem_cons_self
    have ha₁0 : a₁ ≠ 0 := by
      intro h; subst h; rw [abs_zero] at ha₁_abs; exact not_lt_of_ge (abs_nonneg y) ha₁_abs
    let M : ℝ := (Finset.univ : Finset (Fin (a₁ :: rest).length)).inf'
      ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ fun i ↦ |(a₁ :: rest)[i]|
    have hM_le : ∀ a ∈ a₁ :: rest, M ≤ |a| := fun a ha ↦ by
      rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
      exact Finset.inf'_le (fun j : Fin (a₁ :: rest).length ↦ |(a₁ :: rest)[j]|)
        (Finset.mem_univ ⟨i, hi⟩)
    have hy_lt_M : |y| < M :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ habs _ (List.getElem_mem i.isLt)
    have hM_pos : 0 < M := lt_of_le_of_lt (abs_nonneg y) hy_lt_M
    let I : Set ℝ := Set.Ioo (-M) M
    have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hM_pos, hM_pos⟩
    have hyI : y ∈ I := abs_lt.mp hy_lt_M
    have havoid : ∀ a ∈ a₁ :: rest, a ∉ I := fun a ha haI ↦
      not_lt_of_ge (hM_le a ha) (abs_lt.mpr haI)
    let F : ℝ → ℂ := fun t ↦ ((-1 : ℝ) ^ (a₁ :: rest).length * goncharovIntegral (a₁ :: rest) t : ℂ)
    let G : ℝ → ℂ := fun t ↦
      mvPolylog (List.replicate (a₁ :: rest).length 1) (goncharovRatios (a₁ :: rest) t)
    have hFG_deriv : ∀ t ∈ I, HasDerivAt (fun u ↦ F u - G u) 0 t := fun t ht ↦ by
      have ht_abs : ∀ a ∈ a₁ :: rest, |t| < |a| := fun a ha ↦
        (abs_lt.mpr ht).trans_le (hM_le a ha)
      have hne_all : ∀ a ∈ a₁ :: rest, a ≠ 0 := fun a ha h0 ↦
        not_lt_of_ge (abs_nonneg t) (by simpa [h0] using ht_abs a ha)
      have hta : t - a₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ havoid a₁ List.mem_cons_self (h ▸ ht)
      have hat : a₁ - t ≠ 0 := sub_ne_zero.mpr fun h ↦ havoid a₁ List.mem_cons_self (h.symm ▸ ht)
      have hF : HasDerivAt F
          (((1 / (a₁ - t) : ℝ) : ℂ) *
            ((-1 : ℝ) ^ rest.length * goncharovIntegral rest t : ℂ)) t := by
        have hd_c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_goncharovIntegral isOpen_Ioo h0I (convex_Ioo (-M) M) havoid ht)
        refine (hd_c.const_mul (((-1 : ℝ) : ℂ) ^ (a₁ :: rest).length)).congr_deriv ?_
        simp only [Complex.ofRealCLM_apply, List.length_cons, pow_succ, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_inj]
        field_simp [hta, hat]; ring
      have hdom_t : ∀ m, 1 ≤ m →
          m ≤ ((((a₁⁻¹ : ℝ) : ℂ) * (t : ℂ)) :: goncharovRatioTail a₁ rest).length →
          ‖(((((a₁⁻¹ : ℝ) : ℂ) * (t : ℂ)) :: goncharovRatioTail a₁ rest).take m).prod‖ < 1 := by
        intro m hm1 hm2
        have harg : ((((a₁⁻¹ : ℝ) : ℂ) * (t : ℂ)) :: goncharovRatioTail a₁ rest) =
            goncharovRatios (a₁ :: rest) t := by
          rw [goncharovRatios_cons, ← Complex.ofReal_mul, div_eq_inv_mul]
        rw [harg] at hm2 ⊢
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have hj : j < (a₁ :: rest).length := by simp at hm2 ⊢; omega
        rw [prod_take_goncharovRatios hne_all t hj, Complex.norm_real, Real.norm_eq_abs, abs_div,
          div_lt_one (abs_pos.mpr (hne_all _ (List.getElem_mem hj)))]
        exact ht_abs _ (List.getElem_mem hj)
      have hG_eq : G = fun u : ℝ ↦
          mvPolylog (1 :: List.replicate rest.length 1)
            ((((a₁⁻¹ : ℝ) : ℂ) * (u : ℂ)) :: goncharovRatioTail a₁ rest) := funext fun u ↦ by
        simp only [G, List.length_cons, List.replicate_succ, goncharovRatios_cons,
          ← Complex.ofReal_mul, div_eq_inv_mul]
      have hcoeff : ((a₁⁻¹ : ℝ) : ℂ) / (1 - ((a₁⁻¹ : ℝ) : ℂ) * (t : ℂ)) =
          ((1 / (a₁ - t) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_div, Complex.ofReal_inj]
        field_simp [ha₁0, hat]
      have hG : HasDerivAt G
          (((1 / (a₁ - t) : ℝ) : ℂ) *
            mvPolylog (List.replicate rest.length 1) (goncharovRatios rest t)) t := by
        rw [hG_eq]
        cases rest with
        | nil =>
          have h1 : ‖((a₁⁻¹ : ℝ) : ℂ) * (t : ℂ)‖ < 1 := by simpa using hdom_t 1 le_rfl (by simp)
          refine (hasDerivAt_mvPolylog_one_singleton h1).congr_deriv ?_
          rw [hcoeff, List.length_nil, List.replicate_zero, mvPolylog_nil_left, mul_one]
        | cons a₂ rest' =>
          have h1 := hasDerivAt_mvPolylog_cons_one_cons (k₂ := 1)
            (ks := List.replicate rest'.length 1) (c₁ := ((a₁⁻¹ : ℝ) : ℂ))
            (c₂ := ((a₁ / a₂ : ℝ) : ℂ)) (cs := goncharovRatioTail a₂ rest')
            (by simp) le_rfl (fun k hk ↦ by simp [List.mem_replicate.mp hk]) hdom_t
          refine h1.congr_deriv ?_
          have hprod : ((a₁⁻¹ : ℝ) : ℂ) * ((a₁ / a₂ : ℝ) : ℂ) * (t : ℂ) = ((t / a₂ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]; field_simp [ha₁0]
          simp only [List.length_cons, List.replicate_succ, goncharovRatios_cons, hcoeff, hprod]
      have hih_t := ih fun a ha ↦ ht_abs a (List.mem_cons_of_mem a₁ ha)
      simpa only [hih_t, sub_self] using hF.fun_sub hG
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-M) M).isPreconnected
      (fun t ht ↦ (hFG_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hFG_deriv t ht).deriv) hyI h0I
    have h0_eq : F 0 - G 0 = 0 := by
      simp [F, G, List.replicate_succ, goncharovIntegral_zero_of_ne_nil (List.cons_ne_nil _ _)]
    exact sub_eq_zero.mp (hconst.trans h0_eq)

/-- **Goncharov-to-Multiple-Polylogarithm Dictionary** (nonnegative real domain):
whenever $0 \le y$ and $y < a$ for every $a \in \mathbf{a}$,
$(-1)^{|\mathbf{a}|} G(\mathbf{a}; y) = \mathrm{Li}_{1, \dots, 1}(y/a_1, a_1/a_2, \dots)$. -/
theorem neg_one_pow_mul_goncharovIntegral_eq_mvPolylog {as : List ℝ} {y : ℝ} (hy0 : 0 ≤ y)
    (hpos : ∀ a ∈ as, y < a) :
    ((-1 : ℝ) ^ as.length * goncharovIntegral as y : ℂ) =
      mvPolylog (List.replicate as.length 1) (goncharovRatios as y) :=
  neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt fun a ha ↦ by
    rw [abs_of_nonneg hy0, abs_of_pos (lt_of_le_of_lt hy0 (hpos a ha))]
    exact hpos a ha

/-- Real-part form of `MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt`. -/
theorem neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_re_of_abs_lt {as : List ℝ} {y : ℝ}
    (habs : ∀ a ∈ as, |y| < |a|) :
    (-1 : ℝ) ^ as.length * goncharovIntegral as y =
      (mvPolylog (List.replicate as.length 1) (goncharovRatios as y)).re := by
  rw [← Complex.ofReal_re ((-1 : ℝ) ^ as.length * goncharovIntegral as y),
    Complex.ofReal_mul, Complex.ofReal_pow,
    neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt habs]

/-- Real-part form of `MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog`:
for $0 \le y$ and $y < a$ for every $a \in \mathbf{a}$,
$(-1)^{|\mathbf{a}|} G(\mathbf{a}; y) =
\mathrm{Re}\,\mathrm{Li}_{1, \dots, 1}(y/a_1, a_1/a_2, \dots)$. -/
theorem neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_re {as : List ℝ} {y : ℝ} (hy0 : 0 ≤ y)
    (hpos : ∀ a ∈ as, y < a) :
    (-1 : ℝ) ^ as.length * goncharovIntegral as y =
      (mvPolylog (List.replicate as.length 1) (goncharovRatios as y)).re := by
  rw [← Complex.ofReal_re ((-1 : ℝ) ^ as.length * goncharovIntegral as y),
    Complex.ofReal_mul, Complex.ofReal_pow,
    neg_one_pow_mul_goncharovIntegral_eq_mvPolylog hy0 hpos]

end GoncharovDictionary

/-! ### Special-Value Evaluations and Functional Identities -/

section SpecialValues

/-- Depth-$1$ special value: $G([1]; 1/2) = \log(1/2)$. -/
theorem goncharovIntegral_singleton_one_half :
    goncharovIntegral [1] (1 / 2 : ℝ) = Real.log (1 / 2 : ℝ) := by
  have h := goncharovIntegral_singleton (a := (1 : ℝ)) (y := (1 / 2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

/-- Depth-$2$ reversal-and-dictionary identity outside the unit polydisc:
$\mathrm{Li}_{1, 1}(1/3, 3/4) = \mathrm{Li}_{1, 1}(-1/3, 3/2)$. -/
theorem mvPolylog_one_one_third_three_fourths :
    mvPolylog [1, 1] [(1 / 3 : ℂ), (3 / 4 : ℂ)] =
      mvPolylog [1, 1] [(-1 / 3 : ℂ), (3 / 2 : ℂ)] := by
  have h1 := neg_one_pow_mul_goncharovIntegral_eq_mvPolylog (as := [3, 4]) (y := 1)
    zero_le_one (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> norm_num)
  have h2 := neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt (as := [-3, -2]) (y := 1)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> norm_num)
  have hrev := goncharovIntegral_reverse_sub (as := [3, 4]) (y := 1) (by
    intro a ha haI
    rw [Set.uIcc_of_le zero_le_one] at haI
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> linarith [haI.2])
  have hmap : ([3, 4] : List ℝ).reverse.map (fun a ↦ (1 : ℝ) - a) = [-3, -2] := by norm_num
  rw [hmap] at hrev
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.replicate_succ,
    List.replicate_zero, goncharovRatios_cons, goncharovRatioTail_cons, goncharovRatioTail_nil,
    even_two, Even.neg_pow, one_pow, one_mul] at h1 h2 hrev
  push_cast at h1 h2
  rw [← h1, ← hrev, h2]
  congr 1; norm_num

end SpecialValues

end MultipleZeta
