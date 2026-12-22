module

public import Mathlib.Analysis.Convolution

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Phragmén's Exponential Moment Theorem and Self-Convolution Vanishing

This module proves Phragmén's real exponential moment theorem on a compact interval `[0, a]` and
deduces the finite-interval self-convolution vanishing theorem for Mathlib's forward convolution
`MeasureTheory.posConvolution`:

1. **Phragmén's exponential moment theorem**: if `0 < a`, `g` is continuous on `[0, a]`, and the
   real exponential moments `∫ u in 0..a, Real.exp (σ * u) * g u` are uniformly bounded for
   `σ ≥ 0`, then `g` vanishes identically on `[0, a]`.
2. **Self-convolution vanishing**: if `0 < a`, `f` is continuous on `[0, 2a]`, and
   `posConvolution f f (mul ℝ ℝ) volume` vanishes on `[0, 2a]`, then `f` vanishes on `[0, a]`.

## Main declarations

* `MeasureTheory.eqOn_zero_of_abs_integral_exp_mul_le`
* `MeasureTheory.eqOn_zero_of_posConvolution_self_eq_zero`

## References

* Daniel Cao Labora, *An extension of the Cartwright-McMullen theorem in fractional calculus for
  the smooth Stieltjes case*, arXiv:2309.07148 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter ContinuousLinearMap
open scoped Topology Convolution

/-! ### Phragmén's Exponential Moment Theorem and Self-Convolution Vanishing -/

section PhragmenSelfConvolution

private lemma indicator_Ioo_eq_zero_of_nonpos (T : ℝ) (f : ℝ → ℝ) :
    ∀ x ≤ 0, (Ioo 0 T).indicator f x = 0 :=
  fun _ hx ↦ indicator_of_notMem (fun h : _ ∈ Ioo 0 T ↦ hx.not_gt h.1) f

private lemma eqOn_zero_of_intervalIntegral_eq_const {a c : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : ContinuousOn g (Icc 0 a))
    (hV : ∀ y ∈ Ioo 0 a, ∫ u in (0 : ℝ)..y, g u = c) : EqOn g 0 (Icc 0 a) := by
  refine (EqOn.of_subset_closure (fun x hx ↦ ?_) hg continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo ha.ne]))
  have h_ev : (fun y ↦ ∫ u in (0 : ℝ)..y, g u) =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hV y hy
  exact (intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    ((hg x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))).unique
    ((hasDerivAt_const x c).congr_of_eventuallyEq h_ev)

private lemma abs_integral_partial_exp_mul_le {a C x t : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : ContinuousOn g (Icc 0 a))
    (hbound : ∀ σ ≥ 0, |∫ u in (0 : ℝ)..a, Real.exp (σ * u) * g u| ≤ C)
    (ht : 0 < t) (N : ℕ) :
    |∫ u in (0 : ℝ)..a,
      (∑ k ∈ Finset.range N, -((-Real.exp (t * (u - x))) ^ (k + 1) /
        (k + 1).factorial)) * g u| ≤ C * (Real.exp (Real.exp (-(t * x))) - 1) := by
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hbound 0 le_rfl)
  have h_int : ∀ k ∈ Finset.range N, IntervalIntegrable
      (fun u ↦ -((-Real.exp (t * (u - x))) ^ (k + 1) / (k + 1).factorial) * g u) volume 0 a :=
    fun _ _ ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr
      (((Continuous.continuousOn (by fun_prop)).mul hg).integrableOn_Icc (μ := volume))
  simp_rw [Finset.sum_mul]; rw [intervalIntegral.integral_finsetSum h_int]
  have h_term : ∀ k : ℕ,
      ∫ u in (0 : ℝ)..a, (-((-Real.exp (t * (u - x))) ^ (k + 1) / (k + 1).factorial)) * g u =
      (-((-1 : ℝ) ^ (k + 1)) * (Real.exp (-(t * x)) ^ (k + 1) / (k + 1).factorial)) *
        ∫ u in (0 : ℝ)..a, Real.exp (((k : ℝ) + 1) * t * u) * g u := fun k ↦ by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : (-Real.exp (t * (u - x))) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) *
        Real.exp (-(t * x)) ^ (k + 1) * Real.exp (((k : ℝ) + 1) * t * u) := by
      rw [neg_eq_neg_one_mul (Real.exp _), mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    rw [hexp]; ring
  simp_rw [h_term]
  have h_each : ∀ k ∈ Finset.range N,
      |(-((-1 : ℝ) ^ (k + 1)) * (Real.exp (-(t * x)) ^ (k + 1) / (k + 1).factorial)) *
        ∫ u in (0 : ℝ)..a, Real.exp (((k : ℝ) + 1) * t * u) * g u| ≤
      C * (Real.exp (-(t * x)) ^ (k + 1) / (k + 1).factorial) := fun k _ ↦ by
    rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound (((k : ℝ) + 1) * t) (by positivity)) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_each).trans ?_)
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hC_nn
  have h_le := Real.sum_le_exp_of_nonneg (Real.exp_pos (-(t * x))).le (N + 1)
  rw [Finset.sum_range_succ'] at h_le
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h_le; linarith

private lemma abs_integral_one_sub_exp_neg_exp_mul_le {a C : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : ContinuousOn g (Icc 0 a))
    (hbound : ∀ σ ≥ 0, |∫ u in (0 : ℝ)..a, Real.exp (σ * u) * g u| ≤ C)
    {x t : ℝ} (hx : x ∈ Ioo 0 a) (ht : 0 < t) :
    |∫ u in (0 : ℝ)..a, (1 - Real.exp (-Real.exp (t * (u - x)))) * g u| ≤
      C * (Real.exp (Real.exp (-(t * x))) - 1) := by
  let S (N : ℕ) (u : ℝ) : ℝ :=
    ∑ k ∈ Finset.range N, -((-Real.exp (t * (u - x))) ^ (k + 1) / (k + 1).factorial)
  have h_lim : Tendsto (fun N ↦ ∫ u in Ioc 0 a, S N u * g u) atTop
      (𝓝 (∫ u in Ioc 0 a, (1 - Real.exp (-Real.exp (t * (u - x)))) * g u)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u ↦ Real.exp (Real.exp (t * a)) * ‖g u‖)
      (fun _ ↦ (((Continuous.continuousOn (by fun_prop)).mul hg).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((((hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).norm).const_mul _)
      (fun N ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_mul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h_term_le : ∀ k ∈ Finset.range N,
          |-((-Real.exp (t * (u - x))) ^ (k + 1) / (k + 1).factorial)| ≤
            Real.exp (t * (u - x)) ^ (k + 1) / (k + 1).factorial := fun _ _ ↦ by
        rw [abs_neg, abs_div, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_term_le).trans ?_)
      have h_sum_exp := Real.sum_le_exp_of_nonneg (Real.exp_pos (t * (u - x))).le (N + 1)
      rw [Finset.sum_range_succ'] at h_sum_exp
      have h1 : (0 : ℝ) ≤ Real.exp (t * (u - x)) ^ 0 / (Nat.factorial 0 : ℝ) := by positivity
      have h2 : Real.exp (Real.exp (t * (u - x))) ≤ Real.exp (Real.exp (t * a)) := by
        gcongr; nlinarith [hx.1, hu.2]
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      set r := Real.exp (t * (u - x))
      have h_sum : HasSum (fun m : ℕ ↦ (-r) ^ m / (m.factorial : ℝ)) (Real.exp (-r)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial (-r)).hasSum
      have h_eq : (fun N : ℕ ↦ 1 - ∑ m ∈ Finset.range (N + 1), (-r) ^ m / (m.factorial : ℝ)) =
          fun N ↦ S N u := by
        ext N; dsimp only [S]; rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.sum_neg_distrib]
        ring
      exact (h_eq ▸ ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (h_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))).mul tendsto_const_nhds
  have h_abs_lim : Tendsto (fun N ↦ |∫ u in (0 : ℝ)..a, S N u * g u|) atTop
      (𝓝 |∫ u in (0 : ℝ)..a, (1 - Real.exp (-Real.exp (t * (u - x)))) * g u|) := by
    simp_rw [intervalIntegral.integral_of_le ha.le]; exact h_lim.abs
  exact le_of_tendsto h_abs_lim
    (Eventually.of_forall (abs_integral_partial_exp_mul_le ha hg hbound ht))

/-- Phragmén's bounded exponential moment theorem: if `0 < a`, `g` is continuous on `[0, a]`, and
`|∫ u in 0..a, Real.exp (σ * u) * g u| ≤ C` for all `σ ≥ 0`, then `g` vanishes on `[0, a]`. -/
theorem eqOn_zero_of_abs_integral_exp_mul_le {a C : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : ContinuousOn g (Icc 0 a))
    (hbound : ∀ σ ≥ 0, |∫ u in (0 : ℝ)..a, Real.exp (σ * u) * g u| ≤ C) :
    EqOn g 0 (Icc 0 a) := by
  have h_tail_zero : ∀ x ∈ Ioo 0 a, ∫ u in x..a, g u = 0 := fun x hx ↦ by
    let K_n (n : ℕ) (u : ℝ) : ℝ := 1 - Real.exp (-Real.exp (((n : ℝ) + 1) * (u - x)))
    have h_dct : Tendsto (fun n ↦ ∫ u in Ioc 0 a, K_n n u * g u) atTop
        (𝓝 (∫ u in Ioc 0 a, (Ioi x).indicator g u)) := by
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖)
        (fun _ ↦ (((Continuous.continuousOn (by fun_prop)).mul hg).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (((hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).norm)
        (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
        rw [norm_mul, Real.norm_eq_abs]
        have h_le1 : Real.exp (-Real.exp (((n : ℝ) + 1) * (u - x))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (((n : ℝ) + 1) * (u - x))])
        have h_pos0 : 0 < Real.exp (-Real.exp (((n : ℝ) + 1) * (u - x))) := Real.exp_pos _
        rw [abs_of_nonneg (by dsimp only [K_n]; linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by dsimp only [K_n]; linarith)
      · have h_ne_x : ∀ᵐ u ∂volume.restrict (Ioc 0 a), u ≠ x :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        have h_n1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        filter_upwards [h_ne_x] with u hu_ne
        rcases lt_trichotomy u x with hlt | rfl | hgt
        · rw [indicator_of_notMem (not_lt.mpr hlt.le)]
          have h_e0 := Real.tendsto_exp_atBot.comp (h_n1.atTop_mul_const_of_neg (sub_neg.mpr hlt))
          have h_1 : Tendsto (fun n ↦ K_n n u) atTop (𝓝 0) := by
            simpa [K_n] using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (Real.continuous_exp.continuousAt.tendsto.comp h_e0.neg)
          simpa only [zero_mul] using h_1.mul tendsto_const_nhds
        · exact (hu_ne rfl).elim
        · rw [indicator_of_mem hgt]
          have h_etop := tendsto_neg_atTop_atBot.comp
            (Real.tendsto_exp_atTop.comp (h_n1.atTop_mul_const (sub_pos.mpr hgt)))
          have h_1 : Tendsto (fun n ↦ K_n n u) atTop (𝓝 1) := by
            simpa [K_n] using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (Real.tendsto_exp_atBot.comp h_etop)
          simpa only [one_mul] using h_1.mul tendsto_const_nhds
    have h_inter : Ioc 0 a ∩ Ioi x = Ioc x a := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩
    have h_ind_eq : ∫ u in Ioc 0 a, (Ioi x).indicator g u = ∫ u in x..a, g u := by
      rw [intervalIntegral.integral_of_le hx.2.le, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc, indicator_indicator, h_inter]
    rw [h_ind_eq] at h_dct
    have h_e0 : Tendsto (fun n : ℕ ↦ Real.exp (-(((n : ℝ) + 1) * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hx.1))
    have h_sub : Tendsto (fun n : ℕ ↦ Real.exp (Real.exp (-(((n : ℝ) + 1) * x))) - 1)
        atTop (𝓝 0) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp h_e0).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    have h_abs_zero : Tendsto (fun n ↦ |∫ u in (0 : ℝ)..a, K_n n u * g u|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun n ↦ abs_integral_one_sub_exp_neg_exp_mul_le ha hg hbound hx (by positivity))
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h_sub)
    simp_rw [intervalIntegral.integral_of_le ha.le] at h_abs_zero
    exact abs_eq_zero.mp (tendsto_nhds_unique h_dct.abs h_abs_zero)
  refine eqOn_zero_of_intervalIntegral_eq_const (c := ∫ u in (0 : ℝ)..a, g u) ha hg fun y hy ↦ ?_
  have h_add := intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc (μ := volume) hy.1.le)
    ((hg.mono (Icc_subset_Icc_left hy.1.le)).intervalIntegrable_of_Icc (μ := volume) hy.2.le)
  rwa [h_tail_zero y hy, add_zero] at h_add

private lemma abs_integral_two_mul_le_of_self_eq_zero {a K σ : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hK_nn : 0 ≤ K) (hσ : 0 ≤ σ) (hf : ContinuousOn f (Icc 0 (2 * a)))
    (hf_le : ∀ t ∈ Icc 0 (2 * a), |f t| ≤ K)
    (hff : ∀ t ∈ Icc 0 (2 * a), posConvolution f f (mul ℝ ℝ) volume t = 0) :
    |∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) * f t| ≤ 2 * a * K * Real.exp (-(σ * a)) := by
  let fσ : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) * f t
  let Fσ : ℝ → ℝ := (Ioo 0 (2 * a)).indicator fσ
  have hfσ_cont : ContinuousOn fσ (Icc 0 (2 * a)) := (Continuous.continuousOn (by fun_prop)).mul hf
  have hFσ_ioi : IntegrableOn Fσ (Ioi 0) := (((integrable_indicator_iff measurableSet_Ioo).mpr
    ((hfσ_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)).integrableOn)
  have h_Fσ_eval : ∫ t in Ioi (0 : ℝ), Fσ t = ∫ t in (0 : ℝ)..(2 * a), fσ t := by
    rw [← integral_indicator measurableSet_Ioi, indicator_indicator,
      inter_eq_right.mpr Ioo_subset_Ioi_self, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have h_prod_eq : (∫ t in (0 : ℝ)..(2 * a), fσ t) ^ 2 =
      ∫ u in Icc (2 * a) (4 * a), posConvolution Fσ Fσ (mul ℝ ℝ) volume u := by
    have h_ip := integral_posConvolution hFσ_ioi hFσ_ioi (mul ℝ ℝ)
    rw [mul_apply', h_Fσ_eval, ← sq, ← integral_indicator measurableSet_Ioi] at h_ip
    rw [← h_ip, ← integral_indicator measurableSet_Icc]; congr 1 with u
    change posConvolution Fσ Fσ (mul ℝ ℝ) volume u = _
    by_cases hm : u ∈ Icc (2 * a) (4 * a); · exact (indicator_of_mem hm _).symm
    rw [indicator_of_notMem hm]; rcases le_or_gt u 0 with hu0 | hu0
    · exact posConvolution_apply_of_nonpos _ _ _ _ hu0
    · rcases le_or_gt u (2 * a) with hu2 | hu2
      · rw [posConvolution_mul_eq_convolution_of_nonpos (indicator_Ioo_eq_zero_of_nonpos _ _)
            (indicator_Ioo_eq_zero_of_nonpos _ _),
          ← posConvolution_mul_eq_convolution_indicator_Ioo fσ fσ hu0.le hu2,
          posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ hu0.le]
        have h_sc : ∫ s in (0 : ℝ)..u, fσ s * fσ (u - s) =
            Real.exp (-(σ * u)) * posConvolution f f (mul ℝ ℝ) volume u := by
          rw [posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ hu0.le,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hexp : Real.exp (-(σ * u)) = Real.exp (-(σ * s)) * Real.exp (-(σ * (u - s))) := by
            rw [← Real.exp_add]; congr 1; ring
          dsimp only [fσ]; rw [hexp]; ring
        rw [h_sc, hff u ⟨hu0.le, hu2⟩, mul_zero]
      · have hu4 : 4 * a < u := not_le.mp fun h4 ↦ hm ⟨hu2.le, h4⟩
        rw [posConvolution_mul_apply_of_pos _ _ hu0]
        refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
        by_cases hs : s < 2 * a
        · rw [show Fσ (u - s) = 0 from indicator_of_notMem (fun h : u - s ∈ Ioo 0 (2 * a) ↦
            by linarith [h.2]) _, mul_zero]
        · rw [show Fσ s = 0 from indicator_of_notMem (fun h : s ∈ Ioo 0 (2 * a) ↦ hs h.2) _,
            zero_mul]
  have h_pt : ∀ u ∈ Icc (2 * a) (4 * a),
      ‖posConvolution Fσ Fσ (mul ℝ ℝ) volume u‖ ≤ 2 * a * K ^ 2 * Real.exp (-(2 * σ * a)) := by
    intro u hu
    rw [posConvolution_mul_eq_convolution_of_nonpos (indicator_Ioo_eq_zero_of_nonpos _ _)
      (indicator_Ioo_eq_zero_of_nonpos _ _), convolution_def]
    let dom : ℝ → ℝ := (Ioo 0 (2 * a)).indicator fun _ ↦ K ^ 2 * Real.exp (-(2 * σ * a))
    have hdom_int : Integrable dom volume := (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hdom_int (.of_forall fun s ↦ ?_)).trans_eq ?_)
    · simp only [mul_apply']
      by_cases hs : s ∈ Ioo 0 (2 * a); swap
      · rw [indicator_of_notMem hs, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) s
      rw [indicator_of_mem hs]
      by_cases hus : u - s ∈ Ioo 0 (2 * a); swap
      · rw [indicator_of_notMem hus, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) s
      rw [indicator_of_mem hus]; simp only [dom, indicator_of_mem hs, fσ, Real.norm_eq_abs]
      have hexp : |Real.exp (-(σ * s)) * f s * (Real.exp (-(σ * (u - s))) * f (u - s))| =
          Real.exp (-(σ * u)) * (|f s| * |f (u - s)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
      rw [hexp]
      exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hu.1, hσ] : -(σ * u) ≤ -(2 * σ * a)))
        (mul_le_mul (hf_le s ⟨hs.1.le, hs.2.le⟩) (hf_le (u - s) ⟨hus.1.le, hus.2.le⟩)
          (abs_nonneg _) hK_nn)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le).trans_eq (by ring)
    · simp only [dom, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * a)]
      ring
  have h_int : |∫ u in Icc (2 * a) (4 * a), posConvolution Fσ Fσ (mul ℝ ℝ) volume u| ≤
      (2 * a) * (2 * a * K ^ 2 * Real.exp (-(2 * σ * a))) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (integrable_posConvolution hFσ_ioi hFσ_ioi (mul ℝ ℝ)).integrableOn.norm
      (integrableOn_const (C := 2 * a * K ^ 2 * Real.exp (-(2 * σ * a)))
        (hs := measure_Icc_lt_top.ne)) measurableSet_Icc h_pt).trans_eq ?_)
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 4 * a - 2 * a)]; ring
  have hexp2 : Real.exp (-(2 * σ * a)) = Real.exp (-(σ * a)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h_sq : (∫ t in (0 : ℝ)..(2 * a), fσ t) ^ 2 ≤ (2 * a * K * Real.exp (-(σ * a))) ^ 2 := by
    rw [h_prod_eq]; exact (le_abs_self _).trans (h_int.trans_eq (by rw [hexp2]; ring))
  simpa only [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * a * K * Real.exp (-(σ * a)))]
    using h_sq

private lemma abs_integral_exp_mul_sub_le_of_self_eq_zero {a K σ : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hK_nn : 0 ≤ K) (hσ : 0 ≤ σ) (hf : ContinuousOn f (Icc 0 (2 * a)))
    (hf_le : ∀ t ∈ Icc 0 (2 * a), |f t| ≤ K)
    (hff : ∀ t ∈ Icc 0 (2 * a), posConvolution f f (mul ℝ ℝ) volume t = 0) :
    |∫ u in (0 : ℝ)..a, Real.exp (σ * u) * f (a - u)| ≤ 3 * a * K := by
  let fσ : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) * f t
  have hfσ_cont : ContinuousOn fσ (Icc 0 (2 * a)) := (Continuous.continuousOn (by fun_prop)).mul hf
  have h_2a := abs_integral_two_mul_le_of_self_eq_zero ha hK_nn hσ hf hf_le hff
  have h_tail : |∫ t in a..(2 * a), fσ t| ≤ a * K * Real.exp (-(σ * a)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (((hfσ_cont.mono (Icc_subset_Icc_left ha.le)).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self).norm
      (integrableOn_const (C := K * Real.exp (-(σ * a))) (hs := measure_Ioc_lt_top.ne)
        (hC := eNorm_ne_top)) measurableSet_Ioc fun t ht ↦ ?_).trans_eq ?_)
    · simp only [fσ, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.1] : -(σ * t) ≤ -(σ * a)))
        (hf_le t ⟨ha.le.trans ht.1.le, ht.2⟩) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    · simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * a - a)]; ring
  have h_adj := intervalIntegral.integral_add_adjacent_intervals
    ((hfσ_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
      (μ := volume) ha.le)
    ((hfσ_cont.mono (Icc_subset_Icc_left ha.le)).intervalIntegrable_of_Icc
      (μ := volume) (by linarith))
  have h_0a : |∫ t in (0 : ℝ)..a, fσ t| ≤ 3 * a * K * Real.exp (-(σ * a)) :=
    ((show ∫ t in (0 : ℝ)..a, fσ t = (∫ t in (0 : ℝ)..(2 * a), fσ t) - ∫ t in a..(2 * a), fσ t
      by linarith) ▸ abs_sub _ _).trans (by dsimp only [fσ] at *; linarith)
  have h_sub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ Real.exp (σ * (a - t)) * f t) a (a := 0) (b := a)
  simp only [sub_zero, sub_self, sub_sub_cancel] at h_sub
  have h_ch : ∫ u in (0 : ℝ)..a, Real.exp (σ * u) * f (a - u) =
      Real.exp (σ * a) * ∫ t in (0 : ℝ)..a, fσ t := by
    rw [h_sub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [fσ, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h_ch, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h_0a (Real.exp_pos _).le).trans_eq
    (by rw [show Real.exp (σ * a) * (3 * a * K * Real.exp (-(σ * a))) =
      3 * a * K * (Real.exp (σ * a) * Real.exp (-(σ * a))) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])

/-- Finite-interval self-convolution vanishing: if `0 < a`, `f` is continuous on `[0, 2a]`, and
`posConvolution f f (mul ℝ ℝ) volume` vanishes on `[0, 2a]`, then `f` vanishes on `[0, a]`. -/
theorem eqOn_zero_of_posConvolution_self_eq_zero {a : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f (Icc 0 (2 * a)))
    (hff : ∀ t ∈ Icc 0 (2 * a), posConvolution f f (mul ℝ ℝ) volume t = 0) :
    EqOn f 0 (Icc 0 a) := by
  obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hg_cont : ContinuousOn (fun u ↦ f (a - u)) (Icc 0 a) :=
    hf.comp (continuousOn_const.sub continuousOn_id)
      fun u hu ↦ ⟨sub_nonneg.mpr hu.2, (sub_le_self a hu.1).trans (by linarith)⟩
  have hg_zero := eqOn_zero_of_abs_integral_exp_mul_le ha hg_cont fun σ hσ ↦
    abs_integral_exp_mul_sub_le_of_self_eq_zero ha (le_max_right M 0) hσ hf
      (fun t ht ↦ (Real.norm_eq_abs _ ▸ hM_bound t ht).trans (le_max_left M 0)) hff
  intro t ht
  have hat : a - t ∈ Icc 0 a := ⟨sub_nonneg.mpr ht.2, sub_le_self a ht.1⟩
  simpa only [sub_sub_cancel, Pi.zero_apply] using hg_zero hat

end PhragmenSelfConvolution

end MeasureTheory

end
