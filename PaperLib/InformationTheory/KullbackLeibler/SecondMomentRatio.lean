module

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Second-Moment Ratio Bounds for Relative Entropy and Log-Likelihood Ratio

This module proves Wong–Shen (1995, Theorem 5) non-asymptotic bounds controlling the
Kullback–Leibler divergence `InformationTheory.klDiv` and the second moment and variance of the
log-likelihood ratio `MeasureTheory.llr` by the squared Hellinger distance
`InformationTheory.hellingerSq` and the Pearson second moment `1 + (chiSqDiv μ ν).toReal`, together
with pointwise bounded likelihood-ratio specializations and Bernoulli non-vacuity and sharpness
witnesses on `Bool`.

## Main declarations

* `InformationTheory.klFun_le_two_mul_sq_sqrt_sub_one`,
  `InformationTheory.mul_sq_log_le_four_mul_sq_sqrt_sub_one`,
  `InformationTheory.mul_sq_log_le_four_mul_sq_log_mul_sq_sqrt_sub_one`,
  `InformationTheory.klFun_le_four_mul_log_mul_sq_sqrt_sub_one`,
  `InformationTheory.klFun_le_log_div_mul_sq`,
  `InformationTheory.mul_sq_log_le_sq_log_div_mul_sq`,
  `InformationTheory.klFun_le_hellinger_add_tail`,
  `InformationTheory.mul_sq_log_le_hellinger_add_tail`: elementary scalar bounds separating the
  Hellinger core `0 ≤ r ≤ T` from the quadratic tail `T ≤ r`.
* `InformationTheory.integrable_sq_llr_of_chiSqDiv_ne_top`,
  `InformationTheory.memLp_two_llr_of_chiSqDiv_ne_top`: `L²(μ)` integrability of the
  log-likelihood ratio under finite Pearson `χ²`-divergence.
* `InformationTheory.toReal_klDiv_le_of_exp_two_le`,
  `InformationTheory.integral_sq_llr_le_of_exp_two_le`,
  `InformationTheory.toReal_klDiv_le_hellingerSq_mul_log_of_chiSqDiv`,
  `InformationTheory.integral_sq_llr_le_hellingerSq_mul_log_sq`,
  `InformationTheory.variance_llr_le_hellingerSq_mul_log_sq`: Wong–Shen Hellinger-to-KL and
  LLR second-moment / variance inequalities.
* `InformationTheory.chiSqDiv_ne_top_of_ae_rnDeriv_le`,
  `InformationTheory.one_add_toReal_chiSqDiv_le_of_ae_rnDeriv_le`,
  `InformationTheory.toReal_klDiv_le_of_ae_rnDeriv_le`,
  `InformationTheory.integral_sq_llr_le_of_ae_rnDeriv_le`,
  `InformationTheory.variance_llr_le_of_ae_rnDeriv_le`: specializations under an `a.e.` upper
  bound on the likelihood ratio.
* `InformationTheory.exists_bernoulliMeasure_secondMomentRatio_strict_witness`,
  `InformationTheory.exists_bernoulliMeasure_klDiv_gt_mul_hellingerSq`,
  `InformationTheory.exists_bernoulliMeasure_variance_llr_gt_mul_hellingerSq_mul_log`:
  non-vacuity and sharpness witnesses on `Bool` showing necessity of the logarithmic factors.

## References

* Sunrit Chakraborty, Rayleigh Lei, XuanLong Nguyen, *Learning topic hierarchies by
  tree-directed latent variable models*, arXiv:2408.14327 (2024) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Elementary scalar inequalities -/

section ScalarBounds

private lemma neg_mul_log_le_one_sub {u : ℝ} (hu : 0 < u) : -u * Real.log u ≤ 1 - u := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_neg, mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at h'
  linarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith [two_le_exp_one]
  rw [← exp_natCast_mul] at h
  norm_num at h
  exact h

private lemma log_div_antitone : AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Ici (Real.exp 1)) := by
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ (lt_of_lt_of_le he ht).ne'
    exact Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le he ht).ne'
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := (he.trans ht).ne'
    exact ((Real.differentiableAt_log ht0).div differentiableAt_id ht0).differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have htpos : 0 < t := he.trans ht
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log x / x) ((1 - Real.log t) / t ^ 2) t :=
      (((Real.hasDerivAt_log htpos.ne').div (hasDerivAt_id t) htpos.ne').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp; field_simp [htpos.ne'])
    rw [hd.deriv]
    have hlog : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log he ht.le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)

private lemma sq_log_div_antitone :
    AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t) (Ici (Real.exp 2)) := by
  have he2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ (lt_of_lt_of_le he2 ht).ne'
    exact (Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le he2 ht).ne').pow 2
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := (he2.trans ht).ne'
    exact (((Real.differentiableAt_log ht0).pow 2).div
      differentiableAt_id ht0).differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have htpos : 0 < t := he2.trans ht
    have hd : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / x)
        (Real.log t * (2 - Real.log t) / t ^ 2) t :=
      ((((Real.hasDerivAt_log htpos.ne').pow 2).div
        (hasDerivAt_id t) htpos.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (by simp; field_simp [htpos.ne'])
    rw [hd.deriv]
    have hlog : 2 ≤ Real.log t := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log he2 ht.le
    have hnum : Real.log t * (2 - Real.log t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)

/-- For `r ∈ [0, 1]`, the KL generator satisfies `klFun r ≤ 2 * (√r - 1) ^ 2`. -/
theorem klFun_le_two_mul_sq_sqrt_sub_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    klFun r ≤ 2 * (√r - 1) ^ 2 := by
  rcases hr0.eq_or_lt with rfl | hrpos
  · simp [klFun_zero]
  set u := √r
  have hu0 : 0 < u := Real.sqrt_pos.mpr hrpos
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr hr1
  have hru : r = u ^ 2 := (Real.sq_sqrt hr0).symm
  have hkl : klFun r = 2 * u ^ 2 * Real.log u + 1 - u ^ 2 := by
    rw [klFun_apply, hru, Real.log_pow]
    push_cast
    ring
  rw [hkl]
  let g : ℝ → ℝ := fun x ↦ 2 * (x - 1) ^ 2 - (2 * x ^ 2 * Real.log x + 1 - x ^ 2)
  have hg_anti : AntitoneOn g (Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · have hlog : ContinuousOn Real.log (Ioc 0 1) :=
        Real.continuousOn_log.mono fun x hx ↦ hx.1.ne'
      fun_prop (disch := assumption)
    · intro x hx
      rw [interior_Ioc] at hx
      have hlog : DifferentiableAt ℝ Real.log x := Real.differentiableAt_log hx.1.ne'
      exact (((((differentiableAt_id.sub (differentiableAt_const _)).pow 2).const_mul 2).sub
        ((((differentiableAt_id.pow 2).const_mul 2).mul hlog).add
          (differentiableAt_const _) |>.sub (differentiableAt_id.pow 2)))).differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hd : HasDerivAt g (4 * ((x - 1) - x * Real.log x)) x := by
        have h1 := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 2
        have h2 := (((hasDerivAt_id' x).pow 2).const_mul 2).mul (Real.hasDerivAt_log hx.1.ne')
        have h3 := ((hasDerivAt_id' x).pow 2).const_sub 1
        refine ((h1.sub (h2.add h3)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · dsimp [g]; simp; ring
        · simp; field_simp [hx.1.ne']; ring
      rw [hd.deriv]
      have hle := neg_mul_log_le_one_sub hx.1
      linarith
  have hge : g 1 ≤ g u := hg_anti ⟨hu0, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
  have hg1 : g 1 = 0 := by simp [g]
  dsimp [g] at hge
  linarith

/-- For `r ∈ [0, 1]`, `r * (Real.log r) ^ 2 ≤ 4 * (√r - 1) ^ 2`. -/
theorem mul_sq_log_le_four_mul_sq_sqrt_sub_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * (Real.log r) ^ 2 ≤ 4 * (√r - 1) ^ 2 := by
  rcases hr0.eq_or_lt with rfl | hrpos
  · norm_num
  set u := √r
  have hu0 : 0 < u := Real.sqrt_pos.mpr hrpos
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr hr1
  have hru : r = u ^ 2 := (Real.sq_sqrt hr0).symm
  have hlog : Real.log r = 2 * Real.log u := by
    rw [hru, Real.log_pow]; push_cast; ring
  have h0 : 0 ≤ -u * Real.log u := by
    have : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
    nlinarith
  have h1 : -u * Real.log u ≤ 1 - u := neg_mul_log_le_one_sub hu0
  have hsq : (-u * Real.log u) ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
  rw [hlog, hru]
  nlinarith

/-- For `1 ≤ r ≤ T` with `4 ≤ T`, `r * (Real.log r) ^ 2 ≤ 4 * (Real.log T) ^ 2 * (√r - 1) ^ 2`. -/
theorem mul_sq_log_le_four_mul_sq_log_mul_sq_sqrt_sub_one {r T : ℝ}
    (hr1 : 1 ≤ r) (hrT : r ≤ T) (hT : 4 ≤ T) :
    r * (Real.log r) ^ 2 ≤ 4 * (Real.log T) ^ 2 * (√r - 1) ^ 2 := by
  rcases hr1.eq_or_lt with rfl | hr1_lt
  · simp
  set u := √r
  set v := √T
  have hu1 : 1 < u := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr1_lt
  have huv : u ≤ v := Real.sqrt_le_sqrt hrT
  have hv2 : 2 ≤ v := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = √4 := by norm_num
      _ ≤ √T := Real.sqrt_le_sqrt hT
  have hmono : MonotoneOn (fun x : ℝ ↦ x * Real.log x / (x - 1)) (Ioi 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 1) ?_ ?_ ?_
    · refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const)
        fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
      exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans hx).ne')
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
      have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
      exact ((differentiableAt_id.mul (Real.differentiableAt_log hx0)).div
        (differentiableAt_id.sub (differentiableAt_const 1)) hx1).differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hxpos : 0 < x := zero_lt_one.trans hx
      have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
      have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t / (t - 1))
          ((x - 1 - Real.log x) / (x - 1) ^ 2) x := by
        have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hxpos.ne')).div
          ((hasDerivAt_id' x).sub_const 1) hx1
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
        · simp
        · simp; field_simp [hxpos.ne', hx1]; ring
      rw [hd.deriv]
      exact div_nonneg (by linarith [Real.log_le_sub_one_of_pos hxpos]) (sq_nonneg _)
  have hle_ratio : u * Real.log u / (u - 1) ≤ v * Real.log v / (v - 1) :=
    hmono hu1 (one_lt_two.trans_le hv2) huv
  have hlogv : Real.log v = Real.log T / 2 := Real.log_sqrt (by linarith)
  have hv_bound : v * Real.log v / (v - 1) ≤ Real.log T := by
    have hv1 : 0 < v - 1 := by linarith
    have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    rw [hlogv, div_le_iff₀ hv1]
    nlinarith
  have hu_le : u * Real.log u ≤ Real.log T * (u - 1) := by
    have := hle_ratio.trans hv_bound
    rwa [div_le_iff₀ (sub_pos.mpr hu1)] at this
  have hu_nonneg : 0 ≤ u * Real.log u :=
    mul_nonneg (by linarith) (Real.log_nonneg hu1.le)
  have hsq : (u * Real.log u) ^ 2 ≤ (Real.log T * (u - 1)) ^ 2 := by nlinarith
  have hru : r = u ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hlogr : Real.log r = 2 * Real.log u := by
    rw [hru, Real.log_pow]; push_cast; ring
  rw [hlogr, hru]
  nlinarith

private lemma klFun_le_four_mul_sq_sqrt_sub_one_of_le_exp_two {r : ℝ}
    (hr1 : 1 ≤ r) (hrE : r ≤ Real.exp 2) :
    klFun r ≤ 4 * (√r - 1) ^ 2 := by
  set u := √r
  have hu1 : 1 ≤ u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hue : u ≤ Real.exp 1 := by
    have h : √(Real.exp 2) = Real.exp 1 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← exp_natCast_mul]; norm_num,
        Real.sqrt_sq (Real.exp_pos 1).le]
    exact (Real.sqrt_le_sqrt hrE).trans_eq h
  have hru : r = u ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hkl : klFun r = 2 * u ^ 2 * Real.log u + 1 - u ^ 2 := by
    rw [klFun_apply, hru, Real.log_pow]; push_cast; ring
  rw [hkl]
  have hk_nonneg : ∀ x ∈ Icc (1 : ℝ) (Real.exp 1), 0 ≤ 2 * (x - 1) - x * Real.log x := by
    let k : ℝ → ℝ := fun x ↦ 2 * (x - 1) - x * Real.log x
    have hk_mono : MonotoneOn k (Icc 1 (Real.exp 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · have hlog : ContinuousOn Real.log (Icc 1 (Real.exp 1)) :=
          Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx.1).ne'
        fun_prop (disch := assumption)
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : x ≠ 0 := (zero_lt_one.trans hx.1).ne'
        exact (((differentiableAt_id.sub (differentiableAt_const _)).const_mul 2).sub
          (differentiableAt_id.mul (Real.differentiableAt_log hx0))).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < x := zero_lt_one.trans hx.1
        have hd : HasDerivAt k (1 - Real.log x) x := by
          have h1 := ((hasDerivAt_id' x).sub_const 1).const_mul 2
          have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hxpos.ne')
          refine ((h1.sub h2).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
          · dsimp [k]
          · simp; field_simp [hxpos.ne']; ring
        rw [hd.deriv]
        have : Real.log x ≤ 1 := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log hxpos hx.2.le
        linarith
    intro x hx
    have hge := hk_mono ⟨le_rfl, (one_le_two.trans two_le_exp_one)⟩ hx hx.1
    simpa [k] using hge
  let g : ℝ → ℝ := fun x ↦ 4 * (x - 1) ^ 2 - (2 * x ^ 2 * Real.log x + 1 - x ^ 2)
  have hg_mono : MonotoneOn g (Icc 1 (Real.exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · have hlog : ContinuousOn Real.log (Icc 1 (Real.exp 1)) :=
        Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx.1).ne'
      fun_prop (disch := assumption)
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : x ≠ 0 := (zero_lt_one.trans hx.1).ne'
      exact (((((differentiableAt_id.sub (differentiableAt_const _)).pow 2).const_mul 4).sub
        ((((differentiableAt_id.pow 2).const_mul 2).mul (Real.differentiableAt_log hx0)).add
          (differentiableAt_const _) |>.sub (differentiableAt_id.pow 2)))).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := zero_lt_one.trans hx.1
      have hd : HasDerivAt g (4 * (2 * (x - 1) - x * Real.log x)) x := by
        have h1 := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 4
        have h2 := (((hasDerivAt_id' x).pow 2).const_mul 2).mul (Real.hasDerivAt_log hxpos.ne')
        have h3 := ((hasDerivAt_id' x).pow 2).const_sub 1
        refine ((h1.sub (h2.add h3)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · dsimp [g]; simp; ring
        · simp; field_simp [hxpos.ne']; ring
      rw [hd.deriv]
      linarith [hk_nonneg x ⟨hx.1.le, hx.2.le⟩]
  have hge := hg_mono ⟨le_rfl, one_le_two.trans two_le_exp_one⟩ ⟨hu1, hue⟩ hu1
  have hg1 : g 1 = 0 := by simp [g]
  dsimp [g] at hge
  linarith

/-- For `1 ≤ r ≤ T` with `Real.exp 2 ≤ T`, `klFun r ≤ 4 * Real.log T * (√r - 1) ^ 2`. -/
theorem klFun_le_four_mul_log_mul_sq_sqrt_sub_one {r T : ℝ}
    (hr1 : 1 ≤ r) (hrT : r ≤ T) (hT : Real.exp 2 ≤ T) :
    klFun r ≤ 4 * Real.log T * (√r - 1) ^ 2 := by
  have hlogT : 2 ≤ Real.log T := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hT
  rcases le_total r (Real.exp 2) with hrE | hEr
  · have h1 := klFun_le_four_mul_sq_sqrt_sub_one_of_le_exp_two hr1 hrE
    nlinarith [sq_nonneg (√r - 1)]
  · have hu2 : 2 ≤ √r := by
      calc (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
        _ = √(Real.exp 2) := by
          rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← exp_natCast_mul]; norm_num,
            Real.sqrt_sq (Real.exp_pos 1).le]
        _ ≤ √r := Real.sqrt_le_sqrt hEr
    have hr_sq : r ≤ 4 * (√r - 1) ^ 2 := by
      have hsub : √r ≤ 2 * (√r - 1) := by linarith
      calc r = (√r) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ (2 * (√r - 1)) ^ 2 := by nlinarith
        _ = 4 * (√r - 1) ^ 2 := by ring
    have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hlogrT : Real.log r ≤ Real.log T := Real.log_le_log (by linarith) hrT
    rw [klFun_apply]
    nlinarith [sq_nonneg (√r - 1)]

/-- Tail bound for the KL generator: if `Real.exp 1 ≤ T ≤ r`, then
`klFun r ≤ (Real.log T / T) * r ^ 2`. -/
theorem klFun_le_log_div_mul_sq {r T : ℝ} (hT : Real.exp 1 ≤ T) (hTr : T ≤ r) :
    klFun r ≤ (Real.log T / T) * r ^ 2 := by
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hrpos : 0 < r := hTpos.trans_le hTr
  have hr1 : 1 ≤ r := by linarith [two_le_exp_one]
  have hanti : Real.log r / r ≤ Real.log T / T :=
    log_div_antitone hT (hT.trans hTr) hTr
  have hmul : r * Real.log r ≤ (Real.log T / T) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right hanti (sq_nonneg r)
    have hEq : Real.log r / r * r ^ 2 = r * Real.log r := by field_simp [hrpos.ne']
    linarith
  rw [klFun_apply]
  linarith

/-- Tail bound for `r * (Real.log r) ^ 2`: if `Real.exp 2 ≤ T ≤ r`, then
`r * (Real.log r) ^ 2 ≤ ((Real.log T) ^ 2 / T) * r ^ 2`. -/
theorem mul_sq_log_le_sq_log_div_mul_sq {r T : ℝ} (hT : Real.exp 2 ≤ T) (hTr : T ≤ r) :
    r * (Real.log r) ^ 2 ≤ ((Real.log T) ^ 2 / T) * r ^ 2 := by
  have hrpos : 0 < r := (Real.exp_pos 2).trans_le (hT.trans hTr)
  have hanti : (Real.log r) ^ 2 / r ≤ (Real.log T) ^ 2 / T :=
    sq_log_div_antitone hT (hT.trans hTr) hTr
  have := mul_le_mul_of_nonneg_right hanti (sq_nonneg r)
  have hEq : (Real.log r) ^ 2 / r * r ^ 2 = r * (Real.log r) ^ 2 := by field_simp [hrpos.ne']
  linarith

/-- Unified pointwise bound for the KL generator: for every `r ≥ 0` and `T ≥ Real.exp 2`,
`klFun r ≤ 4 * Real.log T * (√r - 1) ^ 2 + (Real.log T / T) * r ^ 2`. -/
theorem klFun_le_hellinger_add_tail {r T : ℝ} (hr0 : 0 ≤ r) (hT : Real.exp 2 ≤ T) :
    klFun r ≤ 4 * Real.log T * (√r - 1) ^ 2 + (Real.log T / T) * r ^ 2 := by
  have hlogT : 2 ≤ Real.log T := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hT
  have hTpos : 0 < T := (Real.exp_pos 2).trans_le hT
  have htail_nonneg : 0 ≤ (Real.log T / T) * r ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) hTpos.le) (sq_nonneg r)
  have hcore_nonneg : 0 ≤ 4 * Real.log T * (√r - 1) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rcases le_total r T with hrT | hTr
  · rcases le_total r 1 with hr1 | h1r
    · have h1 := klFun_le_two_mul_sq_sqrt_sub_one hr0 hr1
      nlinarith [sq_nonneg (√r - 1)]
    · linarith [klFun_le_four_mul_log_mul_sq_sqrt_sub_one h1r hrT hT]
  · have he1T : Real.exp 1 ≤ T :=
      (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans hT
    linarith [klFun_le_log_div_mul_sq he1T hTr]

/-- Unified pointwise bound for `r * (Real.log r) ^ 2`: for every `r ≥ 0` and `T ≥ Real.exp 2`,
`r * (Real.log r) ^ 2 ≤ 4 * (Real.log T) ^ 2 * (√r - 1) ^ 2 + ((Real.log T) ^ 2 / T) * r ^ 2`. -/
theorem mul_sq_log_le_hellinger_add_tail {r T : ℝ} (hr0 : 0 ≤ r) (hT : Real.exp 2 ≤ T) :
    r * (Real.log r) ^ 2 ≤
      4 * (Real.log T) ^ 2 * (√r - 1) ^ 2 + ((Real.log T) ^ 2 / T) * r ^ 2 := by
  have hlogT : 2 ≤ Real.log T := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hT
  have hTpos : 0 < T := (Real.exp_pos 2).trans_le hT
  have htail_nonneg : 0 ≤ ((Real.log T) ^ 2 / T) * r ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) hTpos.le) (sq_nonneg r)
  have hcore_nonneg : 0 ≤ 4 * (Real.log T) ^ 2 * (√r - 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  rcases le_total r T with hrT | hTr
  · rcases le_total r 1 with hr1 | h1r
    · have h1 := mul_sq_log_le_four_mul_sq_sqrt_sub_one hr0 hr1
      have hlogsq : 1 ≤ (Real.log T) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (√r - 1)]
    · have h4T : 4 ≤ T := four_le_exp_two.trans hT
      linarith [mul_sq_log_le_four_mul_sq_log_mul_sq_sqrt_sub_one h1r hrT h4T]
  · linarith [mul_sq_log_le_sq_log_div_mul_sq hT hTr]

end ScalarBounds

/-! ### Wong–Shen divergence and LLR second-moment inequalities -/

section DivergenceBounds

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma hellingerSq_eq_integral_sq_sqrt_rnDeriv_sub_one (hμν : μ ≪ ν) :
    hellingerSq μ ν = ∫ x, (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 ∂ν := by
  rw [hellingerSq_eq_integral_of_ac hμν Measure.AbsolutelyContinuous.rfl]
  refine integral_congr_ae ?_
  filter_upwards [ν.rnDeriv_self] with x hx
  simp [hx]

private lemma integrable_sq_sqrt_rnDeriv_sub_one :
    Integrable (fun x ↦ (√((μ.rnDeriv ν x).toReal) - 1) ^ 2) ν := by
  refine ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).add
    (integrable_const (1 : ℝ))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
  have hsq : (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 =
      (μ.rnDeriv ν x).toReal - 2 * √((μ.rnDeriv ν x).toReal) + 1 := by
    rw [sub_sq, Real.sq_sqrt h0]
    ring
  dsimp
  linarith [Real.sqrt_nonneg (μ.rnDeriv ν x).toReal]

private lemma integrable_toReal_rnDeriv_mul_sq_llr_of_chiSqDiv_ne_top
    (hχ : chiSqDiv μ ν ≠ ∞) :
    Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * llr μ ν x ^ 2) ν := by
  have hsq_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν :=
    (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).integrable_sq
  have hdom : Integrable (fun x ↦
      4 * (Real.log (Real.exp 2)) ^ 2 * (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 +
        ((Real.log (Real.exp 2)) ^ 2 / Real.exp 2) * (μ.rnDeriv ν x).toReal ^ 2) ν :=
    (integrable_sq_sqrt_rnDeriv_sub_one.const_mul _).add (hsq_int.const_mul _)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)), llr_def]
  exact mul_sq_log_le_hellinger_add_tail ENNReal.toReal_nonneg le_rfl

/-- Under finite Pearson `χ²`-divergence between probability measures `μ` and `ν`, the squared
log-likelihood ratio `(llr μ ν x) ^ 2` is `μ`-integrable. -/
theorem integrable_sq_llr_of_chiSqDiv_ne_top (hχ : chiSqDiv μ ν ≠ ∞) :
    Integrable (fun x ↦ llr μ ν x ^ 2) μ :=
  (integrable_toReal_rnDeriv_mul_iff (absolutelyContinuous_of_chiSqDiv_ne_top hχ)).mp
    (integrable_toReal_rnDeriv_mul_sq_llr_of_chiSqDiv_ne_top hχ)

/-- Under finite Pearson `χ²`-divergence between probability measures `μ` and `ν`, the
log-likelihood ratio `llr μ ν` belongs to `L²(μ)`. -/
theorem memLp_two_llr_of_chiSqDiv_ne_top (hχ : chiSqDiv μ ν ≠ ∞) :
    MemLp (llr μ ν) 2 μ :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    (integrable_sq_llr_of_chiSqDiv_ne_top hχ)

/-- **Cutoff Wong–Shen relative entropy bound**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞` and every cutoff `T ≥ Real.exp 2`,
`(klDiv μ ν).toReal ≤ 4 * Real.log T * hellingerSq μ ν +`
`(Real.log T / T) * (1 + (chiSqDiv μ ν).toReal)`. -/
theorem toReal_klDiv_le_of_exp_two_le (hχ : chiSqDiv μ ν ≠ ∞) {T : ℝ} (hT : Real.exp 2 ≤ T) :
    (klDiv μ ν).toReal ≤
      4 * Real.log T * hellingerSq μ ν + (Real.log T / T) * (1 + (chiSqDiv μ ν).toReal) := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  have hsq_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν :=
    (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).integrable_sq
  have hdom : Integrable (fun x ↦
      4 * Real.log T * (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 +
        (Real.log T / T) * (μ.rnDeriv ν x).toReal ^ 2) ν :=
    (integrable_sq_sqrt_rnDeriv_sub_one.const_mul _).add (hsq_int.const_mul _)
  have hkl_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν := by
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    exact klFun_le_hellinger_add_tail ENNReal.toReal_nonneg hT
  rw [toReal_klDiv_eq_integral_klFun hμν]
  refine (integral_mono hkl_int hdom fun x ↦
    klFun_le_hellinger_add_tail ENNReal.toReal_nonneg hT).trans_eq ?_
  rw [integral_add (integrable_sq_sqrt_rnDeriv_sub_one.const_mul _) (hsq_int.const_mul _),
    integral_const_mul, integral_const_mul,
    ← hellingerSq_eq_integral_sq_sqrt_rnDeriv_sub_one hμν,
    integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ, add_comm (chiSqDiv μ ν).toReal 1]

/-- **Cutoff Wong–Shen LLR second-moment bound**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞` and every cutoff `T ≥ Real.exp 2`,
`∫ x, llr μ ν x ^ 2 ∂μ ≤ 4 * (Real.log T) ^ 2 * hellingerSq μ ν +`
`((Real.log T) ^ 2 / T) * (1 + (chiSqDiv μ ν).toReal)`. -/
theorem integral_sq_llr_le_of_exp_two_le (hχ : chiSqDiv μ ν ≠ ∞) {T : ℝ} (hT : Real.exp 2 ≤ T) :
    ∫ x, llr μ ν x ^ 2 ∂μ ≤
      4 * (Real.log T) ^ 2 * hellingerSq μ ν +
        ((Real.log T) ^ 2 / T) * (1 + (chiSqDiv μ ν).toReal) := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  have hsq_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν :=
    (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).integrable_sq
  have hdom : Integrable (fun x ↦
      4 * (Real.log T) ^ 2 * (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 +
        ((Real.log T) ^ 2 / T) * (μ.rnDeriv ν x).toReal ^ 2) ν :=
    (integrable_sq_sqrt_rnDeriv_sub_one.const_mul _).add (hsq_int.const_mul _)
  rw [integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hχ]
  refine (integral_mono (integrable_toReal_rnDeriv_mul_sq_llr_of_chiSqDiv_ne_top hχ) hdom
    fun x ↦ ?_).trans_eq ?_
  · rw [llr_def]
    exact mul_sq_log_le_hellinger_add_tail ENNReal.toReal_nonneg hT
  · rw [integral_add (integrable_sq_sqrt_rnDeriv_sub_one.const_mul _) (hsq_int.const_mul _),
      integral_const_mul, integral_const_mul,
      ← hellingerSq_eq_integral_sq_sqrt_rnDeriv_sub_one hμν,
      integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ, add_comm (chiSqDiv μ ν).toReal 1]

/-- **Wong–Shen (1995, Theorem 5) relative entropy bound**: for probability measures `μ` and `ν`
with `chiSqDiv μ ν ≠ ∞`, setting `H = hellingerSq μ ν` and `M = 1 + (chiSqDiv μ ν).toReal`,
`(klDiv μ ν).toReal ≤ 5 * H * Real.log (max (Real.exp 2) (M / H))`. -/
theorem toReal_klDiv_le_hellingerSq_mul_log_of_chiSqDiv (hχ : chiSqDiv μ ν ≠ ∞) :
    (klDiv μ ν).toReal ≤
      5 * hellingerSq μ ν *
        Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) := by
  set H := hellingerSq μ ν
  set M := 1 + (chiSqDiv μ ν).toReal
  rcases (hellingerSq_nonneg μ ν).eq_or_lt with hH0 | hHpos
  · have hμν : μ = ν := hellingerSq_eq_zero_iff.mp hH0.symm
    subst hμν
    simp [H, hellingerSq_self]
  · set T := max (Real.exp 2) (M / H)
    have hTe2 : Real.exp 2 ≤ T := le_max_left _ _
    have hTpos : 0 < T := (Real.exp_pos 2).trans_le hTe2
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith [four_le_exp_two])
    have hMT : M / T ≤ H := by
      have h1 : M / H ≤ T := le_max_right _ _
      rw [div_le_iff₀ hTpos]
      have h2 : M ≤ T * H := (div_le_iff₀ hHpos).mp h1
      linarith
    have hbase := toReal_klDiv_le_of_exp_two_le hχ hTe2
    have htail : (Real.log T / T) * M ≤ Real.log T * H := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hMT hlogT
    linarith

/-- **Wong–Shen (1995, Theorem 5) LLR second-moment bound**: for probability measures `μ` and `ν`
with `chiSqDiv μ ν ≠ ∞`, setting `H = hellingerSq μ ν` and `M = 1 + (chiSqDiv μ ν).toReal`,
`∫ x, llr μ ν x ^ 2 ∂μ ≤ 5 * H * (Real.log (max (Real.exp 2) (M / H))) ^ 2`. -/
theorem integral_sq_llr_le_hellingerSq_mul_log_sq (hχ : chiSqDiv μ ν ≠ ∞) :
    ∫ x, llr μ ν x ^ 2 ∂μ ≤
      5 * hellingerSq μ ν *
        (Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν))) ^ 2 := by
  set H := hellingerSq μ ν
  set M := 1 + (chiSqDiv μ ν).toReal
  rcases (hellingerSq_nonneg μ ν).eq_or_lt with hH0 | hHpos
  · have hμν : μ = ν := hellingerSq_eq_zero_iff.mp hH0.symm
    subst hμν
    have hllr0 : (fun x ↦ llr μ μ x ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [μ.rnDeriv_self] with x hx
      simp [llr_def, hx]
    rw [integral_congr_ae hllr0]
    simp [H, hellingerSq_self]
  · set T := max (Real.exp 2) (M / H)
    have hTe2 : Real.exp 2 ≤ T := le_max_left _ _
    have hTpos : 0 < T := (Real.exp_pos 2).trans_le hTe2
    have hMT : M / T ≤ H := by
      have h1 : M / H ≤ T := le_max_right _ _
      rw [div_le_iff₀ hTpos]
      have h2 : M ≤ T * H := (div_le_iff₀ hHpos).mp h1
      linarith
    have hbase := integral_sq_llr_le_of_exp_two_le hχ hTe2
    have htail : ((Real.log T) ^ 2 / T) * M ≤ (Real.log T) ^ 2 * H := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hMT (sq_nonneg _)
    linarith

/-- **Wong–Shen (1995, Theorem 5) LLR variance bound**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞`, setting `H = hellingerSq μ ν` and `M = 1 + (chiSqDiv μ ν).toReal`,
`variance (llr μ ν) μ ≤ 5 * H * (Real.log (max (Real.exp 2) (M / H))) ^ 2`. -/
theorem variance_llr_le_hellingerSq_mul_log_sq (hχ : chiSqDiv μ ν ≠ ∞) :
    variance (llr μ ν) μ ≤
      5 * hellingerSq μ ν *
        (Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν))) ^ 2 :=
  (variance_le_expectation_sq (Measurable.aestronglyMeasurable (by fun_prop))).trans
    (integral_sq_llr_le_hellingerSq_mul_log_sq hχ)

end DivergenceBounds

/-! ### Pointwise bounded likelihood-ratio specialization -/

section BoundedLikelihoodRatio

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
/-- If `μ ≪ ν` and the likelihood ratio is `ν`-a.e. bounded above by `M`, then
`chiSqDiv μ ν ≠ ∞`. -/
theorem chiSqDiv_ne_top_of_ae_rnDeriv_le (hμν : μ ≪ ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M) :
    chiSqDiv μ ν ≠ ∞ := by
  have hint : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) ν := by
    refine (integrable_const ((max 1 M) ^ 2)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    have h1 : |(μ.rnDeriv ν x).toReal - 1| ≤ max 1 M := by
      rw [abs_le]
      exact ⟨by linarith [le_max_left (1 : ℝ) M], by linarith [le_max_right (1 : ℝ) M]⟩
    nlinarith [sq_abs ((μ.rnDeriv ν x).toReal - 1), abs_nonneg ((μ.rnDeriv ν x).toReal - 1)]
  rw [chiSqDiv_of_ac hμν]
  exact (lintegral_ofReal_ne_top_iff_integrable
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hint

/-- If `μ ≪ ν` and `(μ.rnDeriv ν x).toReal ≤ M` holds `ν`-a.e., then the Pearson second moment
satisfies `1 + (chiSqDiv μ ν).toReal ≤ M`. -/
theorem one_add_toReal_chiSqDiv_le_of_ae_rnDeriv_le (hμν : μ ≪ ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M) :
    1 + (chiSqDiv μ ν).toReal ≤ M := by
  have hχ := chiSqDiv_ne_top_of_ae_rnDeriv_le hμν hM
  rw [add_comm, ← integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ]
  have hle : (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ≤ᵐ[ν] fun x ↦ M * (μ.rnDeriv ν x).toReal := by
    filter_upwards [hM] with x hx
    nlinarith [ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)]
  refine (integral_mono_ae ((memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).integrable_sq)
    (Measure.integrable_toReal_rnDeriv.const_mul M) hle).trans_eq ?_
  rw [integral_const_mul, Measure.integral_toReal_rnDeriv hμν, probReal_univ, mul_one]

/-- Pointwise bounded likelihood-ratio KL bound: if `μ ≪ ν` and `(μ.rnDeriv ν x).toReal ≤ M`
holds `ν`-a.e., then `(klDiv μ ν).toReal ≤ 4 * hellingerSq μ ν * Real.log (max (Real.exp 2) M)`. -/
theorem toReal_klDiv_le_of_ae_rnDeriv_le (hμν : μ ≪ ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M) :
    (klDiv μ ν).toReal ≤ 4 * hellingerSq μ ν * Real.log (max (Real.exp 2) M) := by
  set T := max (Real.exp 2) M
  have hT : Real.exp 2 ≤ T := le_max_left _ _
  have hlogT : 2 ≤ Real.log T := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hT
  have hdom : Integrable (fun x ↦ 4 * Real.log T * (√((μ.rnDeriv ν x).toReal) - 1) ^ 2) ν :=
    integrable_sq_sqrt_rnDeriv_sub_one.const_mul _
  have hae : ∀ᵐ x ∂ν, klFun (μ.rnDeriv ν x).toReal ≤
      4 * Real.log T * (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 := by
    filter_upwards [hM] with x hx
    have hxT : (μ.rnDeriv ν x).toReal ≤ T := hx.trans (le_max_right _ _)
    rcases le_total (μ.rnDeriv ν x).toReal 1 with hr1 | h1r
    · have h1 := klFun_le_two_mul_sq_sqrt_sub_one ENNReal.toReal_nonneg hr1
      nlinarith [sq_nonneg (√((μ.rnDeriv ν x).toReal) - 1)]
    · exact klFun_le_four_mul_log_mul_sq_sqrt_sub_one h1r hxT hT
  have hkl_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν := by
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hae] with x hx
    rwa [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
  rw [toReal_klDiv_eq_integral_klFun hμν]
  refine (integral_mono_ae hkl_int hdom hae).trans_eq ?_
  rw [integral_const_mul, ← hellingerSq_eq_integral_sq_sqrt_rnDeriv_sub_one hμν]
  ring

/-- Pointwise bounded likelihood-ratio LLR second-moment bound: if `μ ≪ ν` and
`(μ.rnDeriv ν x).toReal ≤ M` holds `ν`-a.e., then
`∫ x, llr μ ν x ^ 2 ∂μ ≤ 4 * hellingerSq μ ν * (Real.log (max (Real.exp 2) M)) ^ 2`. -/
theorem integral_sq_llr_le_of_ae_rnDeriv_le (hμν : μ ≪ ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M) :
    ∫ x, llr μ ν x ^ 2 ∂μ ≤ 4 * hellingerSq μ ν * (Real.log (max (Real.exp 2) M)) ^ 2 := by
  have hχ := chiSqDiv_ne_top_of_ae_rnDeriv_le hμν hM
  set T := max (Real.exp 2) M
  have hT : Real.exp 2 ≤ T := le_max_left _ _
  have hlogT : 2 ≤ Real.log T := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hT
  have hdom : Integrable (fun x ↦ 4 * (Real.log T) ^ 2 * (√((μ.rnDeriv ν x).toReal) - 1) ^ 2) ν :=
    integrable_sq_sqrt_rnDeriv_sub_one.const_mul _
  have hae : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal * llr μ ν x ^ 2 ≤
      4 * (Real.log T) ^ 2 * (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 := by
    filter_upwards [hM] with x hx
    rw [llr_def]
    have hxT : (μ.rnDeriv ν x).toReal ≤ T := hx.trans (le_max_right _ _)
    rcases le_total (μ.rnDeriv ν x).toReal 1 with hr1 | h1r
    · have h1 := mul_sq_log_le_four_mul_sq_sqrt_sub_one ENNReal.toReal_nonneg hr1
      have hlogsq : 1 ≤ (Real.log T) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (√((μ.rnDeriv ν x).toReal) - 1)]
    · exact mul_sq_log_le_four_mul_sq_log_mul_sq_sqrt_sub_one h1r hxT (four_le_exp_two.trans hT)
  rw [integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hχ]
  refine (integral_mono_ae (integrable_toReal_rnDeriv_mul_sq_llr_of_chiSqDiv_ne_top hχ) hdom
    hae).trans_eq ?_
  rw [integral_const_mul, ← hellingerSq_eq_integral_sq_sqrt_rnDeriv_sub_one hμν]
  ring

/-- Pointwise bounded likelihood-ratio LLR variance bound: if `μ ≪ ν` and
`(μ.rnDeriv ν x).toReal ≤ M` holds `ν`-a.e., then
`variance (llr μ ν) μ ≤ 4 * hellingerSq μ ν * (Real.log (max (Real.exp 2) M)) ^ 2`. -/
theorem variance_llr_le_of_ae_rnDeriv_le (hμν : μ ≪ ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ M) :
    variance (llr μ ν) μ ≤ 4 * hellingerSq μ ν * (Real.log (max (Real.exp 2) M)) ^ 2 :=
  (variance_le_expectation_sq (Measurable.aestronglyMeasurable (by fun_prop))).trans
    (integral_sq_llr_le_of_ae_rnDeriv_le hμν hM)

end BoundedLikelihoodRatio

/-! ### Bernoulli non-vacuity and logarithmic-factor sharpness witnesses on `Bool` -/

section Witnesses

private lemma bernoulliMeasure_true_real (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_real (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulliMeasure_singleton_ne_zero {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (x : Bool) :
    bernoulliMeasure true false q {x} ≠ 0 := by
  cases x
  · rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
      ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
    change (1 - (q : ℝ)) ≠ 0; linarith
  · rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
    exact hq0.ne'

private lemma integral_bernoulli (p : unitInterval) (f : Bool → ℝ) :
    ∫ x, f x ∂bernoulliMeasure true false p = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, bernoulliMeasure_true_real, bernoulliMeasure_false_real]

private lemma variance_bernoulli (p : unitInterval) (f : Bool → ℝ) :
    variance f (bernoulliMeasure true false p) =
      (p : ℝ) * (1 - (p : ℝ)) * (f true - f false) ^ 2 := by
  rw [variance_eq_integral AEMeasurable.of_discrete, integral_bernoulli, integral_bernoulli]
  ring

private lemma bernoulli_rnDeriv_toReal (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (x : Bool) :
    ((bernoulliMeasure true false p).rnDeriv (bernoulliMeasure true false q) x).toReal =
      (bernoulliMeasure true false p).real {x} / (bernoulliMeasure true false q).real {x} := by
  rw [Measure.rnDeriv_eq_measure_singleton_div (bernoulliMeasure_singleton_ne_zero hq0 hq1 x)
    (measure_ne_top _ _), ENNReal.toReal_div]
  rfl

private lemma hellingerSq_bernoulli (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    hellingerSq (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      (√(p : ℝ) - √(q : ℝ)) ^ 2 + (√(1 - (p : ℝ)) - √(1 - (q : ℝ))) ^ 2 := by
  have hac : bernoulliMeasure true false p ≪ bernoulliMeasure true false q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      (bernoulliMeasure_singleton_ne_zero hq0 hq1)
  rw [hellingerSq_eq_integral_sq_sqrt_rnDeriv_sub_one hac, integral_bernoulli,
    bernoulli_rnDeriv_toReal p hq0 hq1 true, bernoulli_rnDeriv_toReal p hq0 hq1 false,
    bernoulliMeasure_true_real, bernoulliMeasure_true_real,
    bernoulliMeasure_false_real, bernoulliMeasure_false_real]
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have hq1_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  rw [Real.sqrt_div hp0, Real.sqrt_div hp1]
  have hsq1 : (q : ℝ) * (√(p : ℝ) / √(q : ℝ) - 1) ^ 2 = (√(p : ℝ) - √(q : ℝ)) ^ 2 := by
    have hqne : √(q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    calc (q : ℝ) * (√(p : ℝ) / √(q : ℝ) - 1) ^ 2
        = (√(q : ℝ)) ^ 2 * (√(p : ℝ) / √(q : ℝ) - 1) ^ 2 := by rw [Real.sq_sqrt hq0.le]
      _ = (√(q : ℝ) * (√(p : ℝ) / √(q : ℝ) - 1)) ^ 2 := by ring
      _ = (√(p : ℝ) - √(q : ℝ)) ^ 2 := by congr 1; field_simp [hqne]
  have hsq2 : (1 - (q : ℝ)) * (√(1 - (p : ℝ)) / √(1 - (q : ℝ)) - 1) ^ 2 =
      (√(1 - (p : ℝ)) - √(1 - (q : ℝ))) ^ 2 := by
    have hqne : √(1 - (q : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hq1_pos).ne'
    calc (1 - (q : ℝ)) * (√(1 - (p : ℝ)) / √(1 - (q : ℝ)) - 1) ^ 2
        = (√(1 - (q : ℝ))) ^ 2 * (√(1 - (p : ℝ)) / √(1 - (q : ℝ)) - 1) ^ 2 := by
          rw [Real.sq_sqrt hq1_pos.le]
      _ = (√(1 - (q : ℝ)) * (√(1 - (p : ℝ)) / √(1 - (q : ℝ)) - 1)) ^ 2 := by ring
      _ = (√(1 - (p : ℝ)) - √(1 - (q : ℝ))) ^ 2 := by congr 1; field_simp [hqne]
  rw [hsq1, hsq2]

private lemma variance_llr_bernoulli (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    variance (llr (bernoulliMeasure true false p) (bernoulliMeasure true false q))
        (bernoulliMeasure true false p) =
      (p : ℝ) * (1 - (p : ℝ)) *
        (Real.log ((p : ℝ) / (q : ℝ)) - Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ)))) ^ 2 := by
  rw [variance_bernoulli]
  simp only [llr_def, bernoulli_rnDeriv_toReal p hq0 hq1,
    bernoulliMeasure_true_real, bernoulliMeasure_false_real]

/-- Explicit `[Nontrivial]` strict witness on `Bool`: taking `μ = Ber(3/4)` and `ν = Ber(1/2)`
yields strictly positive finite `hellingerSq μ ν`, `chiSqDiv μ ν`, `klDiv μ ν`, and
`variance (llr μ ν) μ`, satisfying both Wong–Shen bounds strictly. -/
theorem exists_bernoulliMeasure_secondMomentRatio_strict_witness :
    ∃ μ ν : Measure Bool,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < hellingerSq μ ν ∧ 0 < chiSqDiv μ ν ∧ chiSqDiv μ ν ≠ ∞ ∧
      0 < klDiv μ ν ∧ 0 < variance (llr μ ν) μ ∧
      (klDiv μ ν).toReal <
        5 * hellingerSq μ ν *
          Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) ∧
      variance (llr μ ν) μ <
        5 * hellingerSq μ ν *
          (Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν))) ^ 2 := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hq0 : 0 < (q : ℝ) := by norm_num [q]
  have hq1 : (q : ℝ) < 1 := by norm_num [q]
  have hH_gt : (1 / 25 : ℝ) < hellingerSq μ ν := by
    rw [hellingerSq_bernoulli p hq0 hq1]
    have hsqrt2 : (7 / 5 : ℝ) < √2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : (√(1 / 2 : ℝ) - √(1 / 4 : ℝ)) = (√2 - 1) / 2 := by
      have h2 : √(1 / 2 : ℝ) = √2 / 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        linarith
      have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have h2 : (1 / 25 : ℝ) < (√(1 - (p : ℝ)) - √(1 - (q : ℝ))) ^ 2 := by
      change (1 / 25 : ℝ) < (√(1 - 3 / 4) - √(1 - 2⁻¹)) ^ 2
      have heq : (√(1 - 3 / 4 : ℝ) - √(1 - 2⁻¹)) ^ 2 = (√(1 / 2 : ℝ) - √(1 / 4 : ℝ)) ^ 2 := by
        norm_num; ring
      rw [heq, h1]
      nlinarith
    exact lt_add_of_nonneg_of_lt (sq_nonneg _) h2
  have hχ_eq : chiSqDiv μ ν = ENNReal.ofReal (1 / 4) := by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1]
    norm_num [p, q]
  have hχ_ne_top : chiSqDiv μ ν ≠ ∞ := by rw [hχ_eq]; exact ENNReal.ofReal_ne_top
  have hlog_ge : 2 ≤ Real.log (max (Real.exp 2)
      ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) :=
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) :=
        Real.log_le_log (Real.exp_pos 2) (le_max_left _ _)
  have hvar_eq : variance (llr μ ν) μ = (3 / 16 : ℝ) * (Real.log 3) ^ 2 := by
    rw [variance_llr_bernoulli p hq0 hq1]
    have hdiv : Real.log ((3 / 4 : ℝ) / 2⁻¹) - Real.log ((1 - 3 / 4) / (1 - 2⁻¹)) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    change (3 / 4 : ℝ) * (1 - 3 / 4) *
      (Real.log ((3 / 4 : ℝ) / 2⁻¹) - Real.log ((1 - 3 / 4) / (1 - 2⁻¹))) ^ 2 = _
    rw [hdiv]; ring
  refine ⟨μ, ν, inferInstance, inferInstance, by linarith, ?_, hχ_ne_top, ?_, ?_, ?_, ?_⟩
  · rw [hχ_eq, ENNReal.ofReal_pos]; norm_num
  · rw [← binaryKL_def, pos_iff_ne_zero]
    intro h0
    have hpq : p = q := binaryKL_eq_zero_iff.mp h0
    have : (3 / 4 : ℝ) = 2⁻¹ := congrArg Subtype.val hpq
    norm_num at this
  · rw [hvar_eq]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  · have hkl_le : (klDiv μ ν).toReal ≤ 1 / 4 := by
      have hle := ENNReal.toReal_mono hχ_ne_top (klDiv_le_chiSqDiv (μ := μ) (ν := ν))
      rw [hχ_eq, ENNReal.toReal_ofReal (by norm_num)] at hle
      exact hle
    nlinarith
  · rw [hvar_eq]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog3_lt : Real.log 3 < 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (by norm_num) (lt_of_lt_of_le (by norm_num) four_le_exp_two)
    have hlogsq : 4 ≤ (Real.log (max (Real.exp 2)
        ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν))) ^ 2 := by nlinarith
    nlinarith

/-- Necessity of the logarithmic factor in the KL–Hellinger bound: for every `C : ℝ`, there exist
probability measures `μ, ν` on `Bool` with `0 < hellingerSq μ ν` and `chiSqDiv μ ν ≠ ∞` such that
`C * hellingerSq μ ν < (klDiv μ ν).toReal`. -/
theorem exists_bernoulliMeasure_klDiv_gt_mul_hellingerSq (C : ℝ) :
    ∃ μ ν : Measure Bool,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < hellingerSq μ ν ∧ chiSqDiv μ ν ≠ ∞ ∧
      C * hellingerSq μ ν < (klDiv μ ν).toReal := by
  set t : ℝ := max 4 (8 * max C 1 + 1)
  have ht4 : 4 ≤ t := le_max_left _ _
  have htC : 8 * max C 1 + 1 ≤ t := le_max_right _ _
  set qv : ℝ := Real.exp (-t)
  have hqv0 : 0 < qv := Real.exp_pos _
  have hqv_le : qv ≤ 1 / 8 := by
    have h16 : (16 : ℝ) ≤ Real.exp t := by
      have h2 : (4 : ℝ) ≤ Real.exp 2 := four_le_exp_two
      have h4 : (16 : ℝ) ≤ Real.exp 4 := by
        have h : (4 : ℝ) ^ 2 ≤ (Real.exp 2) ^ 2 := by nlinarith [h2]
        rw [← exp_natCast_mul] at h
        norm_num at h
        exact h
      exact h4.trans (Real.exp_le_exp.mpr ht4)
    have hinv : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    rw [show qv = (Real.exp t)⁻¹ from hinv]
    rw [inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
    linarith
  let p : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨qv, hqv0.le, by linarith⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hq0 : 0 < (q : ℝ) := hqv0
  have hq1 : (q : ℝ) < 1 := by change qv < 1; linarith
  have hχ_ne_top : chiSqDiv μ ν ≠ ∞ := by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1]
    exact ENNReal.ofReal_ne_top
  have hHpos : 0 < hellingerSq μ ν := by
    rw [hellingerSq_bernoulli p hq0 hq1]
    have hne : √(2⁻¹ : ℝ) - √qv ≠ 0 := by
      intro h
      have hsq : (2⁻¹ : ℝ) = qv := by
        have := congrArg (fun x ↦ x ^ 2) (sub_eq_zero.mp h)
        rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt hqv0.le] at this
      linarith
    have h1 : 0 < (√(p : ℝ) - √(q : ℝ)) ^ 2 := sq_pos_of_ne_zero hne
    linarith [sq_nonneg (√(1 - (p : ℝ)) - √(1 - (q : ℝ)))]
  have hkl_ge : t / 4 ≤ (klDiv μ ν).toReal := by
    rw [← binaryKL_def, binaryKL_of_pos_of_lt_one p hq0 hq1]
    have hval : (p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) =
        (1 / 2 : ℝ) * Real.log (1 / (4 * qv * (1 - qv))) := by
      change (2⁻¹ : ℝ) * Real.log (2⁻¹ / qv) + (1 - 2⁻¹) * Real.log ((1 - 2⁻¹) / (1 - qv)) = _
      have h1 : (1 - 2⁻¹ : ℝ) = 2⁻¹ := by norm_num
      have h1q : 1 - qv ≠ 0 := by linarith
      have heq : (2⁻¹ : ℝ) / qv * ((2⁻¹ : ℝ) / (1 - qv)) = 1 / (4 * qv * (1 - qv)) := by
        field_simp [hqv0.ne', h1q]
        ring
      rw [h1, ← mul_add, ← Real.log_mul (by positivity) (by positivity), heq]
      norm_num
    rw [hval]
    have harg : (1 / (4 * qv)) ≤ 1 / (4 * qv * (1 - qv)) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith
    have hlog_ge : t - Real.log 4 ≤ Real.log (1 / (4 * qv)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hqv0.ne', Real.log_exp]
      ring_nf; rfl
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) four_le_exp_two
    have hlog_pos : 0 ≤ (1 / 2 : ℝ) * Real.log (1 / (4 * qv * (1 - qv))) := by
      have := hlog_ge.trans (Real.log_le_log (by positivity) harg)
      linarith
    rw [ENNReal.toReal_ofReal hlog_pos]
    have := hlog_ge.trans (Real.log_le_log (by positivity) harg)
    linarith
  have hH_le : hellingerSq μ ν ≤ 2 := hellingerSq_le_two μ ν
  refine ⟨μ, ν, inferInstance, inferInstance, hHpos, hχ_ne_top, ?_⟩
  have hC : C * hellingerSq μ ν ≤ max C 1 * 2 := by
    have h1 : C * hellingerSq μ ν ≤ max C 1 * hellingerSq μ ν :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hHpos.le
    have h2 : max C 1 * hellingerSq μ ν ≤ max C 1 * 2 :=
      mul_le_mul_of_nonneg_left hH_le (by linarith [le_max_right C 1])
    exact h1.trans h2
  linarith

/-- Necessity of the squared logarithmic factor in the LLR variance bound: for every `C : ℝ`,
there exist probability measures `μ, ν` on `Bool` with `0 < hellingerSq μ ν` and
`chiSqDiv μ ν ≠ ∞` such that
`C * hellingerSq μ ν * Real.log (max (Real.exp 2)`
`((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) < variance (llr μ ν) μ`. -/
theorem exists_bernoulliMeasure_variance_llr_gt_mul_hellingerSq_mul_log (C : ℝ) :
    ∃ μ ν : Measure Bool,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < hellingerSq μ ν ∧ chiSqDiv μ ν ≠ ∞ ∧
      C * hellingerSq μ ν *
        Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) <
          variance (llr μ ν) μ := by
  set t : ℝ := max 4 (64 * max C 1 + 1)
  have ht4 : 4 ≤ t := le_max_left _ _
  have htC : 64 * max C 1 + 1 ≤ t := le_max_right _ _
  set qv : ℝ := Real.exp (-t)
  have hqv0 : 0 < qv := Real.exp_pos _
  have hqv_le : qv ≤ 1 / 8 := by
    have h16 : (16 : ℝ) ≤ Real.exp t := by
      have h4 : (16 : ℝ) ≤ Real.exp 4 := by
        have h : (4 : ℝ) ^ 2 ≤ (Real.exp 2) ^ 2 := by nlinarith [four_le_exp_two]
        rw [← exp_natCast_mul] at h
        norm_num at h
        exact h
      exact h4.trans (Real.exp_le_exp.mpr ht4)
    rw [show qv = (Real.exp t)⁻¹ from Real.exp_neg t,
      inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
    linarith
  let p : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨qv, hqv0.le, by linarith⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hq0 : 0 < (q : ℝ) := hqv0
  have hq1 : (q : ℝ) < 1 := by change qv < 1; linarith
  have hχ_ne_top : chiSqDiv μ ν ≠ ∞ := by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1]
    exact ENNReal.ofReal_ne_top
  have hH_ge : (1 / 8 : ℝ) ≤ hellingerSq μ ν := by
    rw [hellingerSq_bernoulli p hq0 hq1]
    have hsqrt_le : √qv ≤ √(2⁻¹ : ℝ) / 2 := by
      have : √(1 / 8 : ℝ) = √(2⁻¹ : ℝ) / 2 := by
        rw [show (1 / 8 : ℝ) = 2⁻¹ * (2⁻¹) ^ 2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        ring
      exact (Real.sqrt_le_sqrt hqv_le).trans_eq this
    have hsq : (1 / 8 : ℝ) ≤ (√(2⁻¹ : ℝ) - √qv) ^ 2 := by
      have hsub : √(2⁻¹ : ℝ) / 2 ≤ √(2⁻¹ : ℝ) - √qv := by linarith
      have h2 : (√(2⁻¹ : ℝ) / 2) ^ 2 = 1 / 8 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (2⁻¹ : ℝ)]
    change (1 / 8 : ℝ) ≤ (√(2⁻¹ : ℝ) - √qv) ^ 2 + (√(1 - 2⁻¹) - √(1 - qv)) ^ 2
    linarith [sq_nonneg (√(1 - 2⁻¹ : ℝ) - √(1 - qv))]
  have hM_eq : 1 + (chiSqDiv μ ν).toReal = 1 / (4 * qv * (1 - qv)) := by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1,
      ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (mul_pos hq0 (sub_pos.mpr hq1)).le)]
    change 1 + (2⁻¹ - qv) ^ 2 / (qv * (1 - qv)) = _
    field_simp [hqv0.ne', (show 1 - qv ≠ 0 by linarith)]
    ring
  have hMH_le : (1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν ≤ 4 / qv := by
    rw [hM_eq]
    have hM_le : 1 / (4 * qv * (1 - qv)) ≤ 1 / (2 * qv) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith
    have hdiv : (1 / (2 * qv)) / (1 / 8 : ℝ) = 4 / qv := by field_simp [hqv0.ne']; ring
    calc 1 / (4 * qv * (1 - qv)) / hellingerSq μ ν
        ≤ 1 / (2 * qv) / hellingerSq μ ν := div_le_div_of_nonneg_right hM_le (by linarith)
      _ ≤ 1 / (2 * qv) / (1 / 8) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hH_ge
      _ = 4 / qv := hdiv
  have hlog_le : Real.log (max (Real.exp 2)
      ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) ≤ 2 * t := by
    have he2_le : Real.exp 2 ≤ 4 / qv := by
      rw [show qv = (Real.exp t)⁻¹ from Real.exp_neg t, div_inv_eq_mul]
      have : Real.exp 2 ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos t]
    have hmax_le : max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν) ≤ 4 / qv :=
      max_le he2_le hMH_le
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) four_le_exp_two
    have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)) hmax_le
    rw [Real.log_div (by norm_num) hqv0.ne', Real.log_exp] at h1
    linarith
  have hvar_ge : t ^ 2 / 16 ≤ variance (llr μ ν) μ := by
    rw [variance_llr_bernoulli p hq0 hq1]
    have hsub : Real.log ((2⁻¹ : ℝ) / qv) - Real.log ((1 - 2⁻¹) / (1 - qv)) =
        Real.log ((1 - qv) / qv) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp [hqv0.ne', (show 1 - qv ≠ 0 by linarith)]
      ring
    change t ^ 2 / 16 ≤ (2⁻¹ : ℝ) * (1 - 2⁻¹) *
      (Real.log ((2⁻¹ : ℝ) / qv) - Real.log ((1 - 2⁻¹) / (1 - qv))) ^ 2
    rw [hsub]
    have hratio : 1 / (2 * qv) ≤ (1 - qv) / qv := by
      rw [div_le_div_iff₀ (by positivity) hqv0]
      nlinarith
    have hlog_ge : t / 2 ≤ Real.log ((1 - qv) / qv) := by
      have hlog2_le : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (by norm_num) two_le_exp_one
      have h1 := Real.log_le_log (by positivity) hratio
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hqv0.ne', Real.log_exp] at h1
      linarith
    nlinarith
  have hH_le : hellingerSq μ ν ≤ 2 := hellingerSq_le_two μ ν
  have hlog_nonneg : 0 ≤ Real.log (max (Real.exp 2)
      ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) :=
    Real.log_nonneg ((one_le_two.trans (by linarith [four_le_exp_two])).trans (le_max_left _ _))
  refine ⟨μ, ν, inferInstance, inferInstance, by linarith, hχ_ne_top, ?_⟩
  have hC1 : C * hellingerSq μ ν ≤ max C 1 * 2 := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith : 0 ≤ hellingerSq μ ν)
    have h2 : max C 1 * hellingerSq μ ν ≤ max C 1 * 2 :=
      mul_le_mul_of_nonneg_left hH_le (zero_le_one.trans (le_max_right C 1))
    exact h1.trans h2
  have hC2 : C * hellingerSq μ ν *
      Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) ≤
      (max C 1 * 2) * (2 * t) := by
    have h1 := mul_le_mul_of_nonneg_right hC1 hlog_nonneg
    have h2 : max C 1 * 2 *
        Real.log (max (Real.exp 2) ((1 + (chiSqDiv μ ν).toReal) / hellingerSq μ ν)) ≤
        (max C 1 * 2) * (2 * t) :=
      mul_le_mul_of_nonneg_left hlog_le
        (mul_nonneg (zero_le_one.trans (le_max_right C 1)) (by norm_num))
    exact h1.trans h2
  nlinarith

end Witnesses

end InformationTheory
