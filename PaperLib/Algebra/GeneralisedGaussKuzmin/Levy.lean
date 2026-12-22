module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.ZetaValues

/-!
# The Logarithmic Gauss Integral and Lévy's Continued-Fraction Theorems

This module evaluates the logarithmic expectation of the classical Gauss invariant probability
measure `GenContFract.gaussMeasure` and establishes the exact Gauss-map product identity together
with Lévy's First and Second Theorems (1936) under standard Lean axioms:

- **Logarithmic Gauss integral**: `Real.log` is `gaussMeasure`-integrable,
  `∫ x in (0 : ℝ)..1, Real.log x / (1 + x) = -(Real.pi ^ 2 / 12)`, and
  `∫ x, Real.log x ∂gaussMeasure = -(Real.pi ^ 2 / (12 * Real.log 2)) < 0`.
- **Exact Gauss-map product identity**: for `x ∈ [0, 1)`, `1 ≤ n`, and `1 ≤ cfDigit x k`
  (`1 ≤ k ≤ n`),
  `∏ k ∈ Finset.range n, gaussMap^[k] x = 1 / (q_n + gaussMap^[n] x * q_{n - 1})`,
  yielding the two-sided bracket `(q_n)⁻¹ / 2 ≤ ∏_{k < n} gaussMap^[k] x ≤ (q_n)⁻¹` and the
  two-sided convergent error bracket
  `1 / (2 * q_n * q_{n + 1}) ≤ |x - p_n / q_n| ≤ 1 / (q_n * q_{n + 1})`.
- **Lévy's First and Second Theorems**: mutual absolute continuity between `gaussMeasure` and
  Lebesgue measure restricted to `[0, 1)` (and `(0, 1)`), combined with Birkhoff's pointwise ergodic
  theorem for `ergodic_gaussMap`, yields for Lebesgue-a.e. `x ∈ [0, 1)` (and `(0, 1)`):
  - `Real.log (cfDenSeq (cfDigit x) n : ℝ) / n → Real.pi ^ 2 / (12 * Real.log 2)`,
  - `(cfDenSeq (cfDigit x) n : ℝ) ^ ((n : ℝ)⁻¹) → Real.exp (Real.pi ^ 2 / (12 * Real.log 2))`,
  - `Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n →`
    `-(Real.pi ^ 2 / (6 * Real.log 2))`.
- **Witnesses**: concrete rational attainment for `prod_iterate_gaussMap_eq`, exceptional zero and
  golden-ratio counterexamples demonstrating necessity of the a.e. quantifier in both Lévy
  theorems, and non-integrability of `x⁻¹` against `gaussMeasure`.

## Main declarations

- `GenContFract.integral_log_div_one_add_unit`, `GenContFract.integrable_log_gaussMeasure`,
  `GenContFract.integral_log_gaussMeasure`, `GenContFract.integral_log_gaussMeasure_neg`:
  exact logarithmic integral evaluations on `(0, 1)` and against `gaussMeasure`.
- `GenContFract.prod_iterate_gaussMap_eq`, `GenContFract.inv_div_two_le_prod_iterate_gaussMap`,
  `GenContFract.prod_iterate_gaussMap_le_inv`, `GenContFract.abs_sub_cfNumSeq_div_cfDenSeq_bounds`:
  exact Gauss-map product formula, reciprocal continuant brackets, and convergent error bounds.
- `GenContFract.gaussMeasure_absolutelyContinuous_volume_Ico`,
  `GenContFract.volume_Ico_absolutelyContinuous_gaussMeasure`,
  `GenContFract.ae_gaussMeasure_iff_ae_volume_Ico`,
  `GenContFract.ae_volume_Ioo_iff_ae_volume_Ico`: mutual absolute continuity and almost-everywhere
  equivalence among `gaussMeasure`, `volume.restrict (Ico 0 1)`, and `volume.restrict (Ioo 0 1)`.
- `GenContFract.ae_tendsto_log_cfDenSeq_div_gaussMeasure`,
  `GenContFract.ae_tendsto_log_cfDenSeq_div`, `GenContFract.ae_tendsto_log_cfDenSeq_div_Ioo`,
  `GenContFract.ae_tendsto_cfDenSeq_rpow_inv`: Lévy's First Theorem in logarithmic and `n`-th root
  forms.
- `GenContFract.ae_tendsto_log_abs_sub_convergent_div_gaussMeasure`,
  `GenContFract.ae_tendsto_log_abs_sub_convergent_div`,
  `GenContFract.ae_tendsto_log_abs_sub_convergent_div_Ioo`: Lévy's Second Theorem.
- `GenContFract.prod_iterate_gaussMap_two_thirds_witness`,
  `GenContFract.not_tendsto_log_cfDenSeq_div_zero`,
  `GenContFract.not_tendsto_log_cfDenSeq_div_golden`,
  `GenContFract.not_tendsto_log_abs_sub_convergent_div_golden`,
  `GenContFract.not_integrable_inv_gaussMeasure`: rational attainment, irrational sharpness, and
  integrability-boundary witnesses.

## References

* Slade Sanderson, *Superoptimal continued fractions*, arXiv:2508.19743 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval Topology

namespace GenContFract

section LogGaussIntegral

private lemma integrableOn_log_Ioc_unit : IntegrableOn Real.log (Ioc (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    intervalIntegral.intervalIntegrable_log'

private lemma intervalIntegrable_mul_log_of_continuousOn {g h : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1)) (hg_bdd : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ 1)
    (heq : ∀ x ∈ Ioc (0 : ℝ) 1, g x * Real.log x = h x) :
    IntervalIntegrable h volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hmul : Integrable (fun x : ℝ ↦ g x * Real.log x) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine integrableOn_log_Ioc_unit.bdd_mul (c := (1 : ℝ))
      ((hg_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hg_bdd x hx
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact heq x hx

private lemma intervalIntegrable_pow_mul_log (k : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ k * Real.log x) volume 0 1 :=
  intervalIntegrable_mul_log_of_continuousOn (continuous_pow k).continuousOn
    (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le k)]
      exact pow_le_one₀ hx.1.le hx.2)
    (fun _ _ ↦ rfl)

private lemma integral_pow_mul_log_unit (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k * Real.log x = -((k + 1 : ℝ)⁻¹ ^ 2) := by
  let F : ℝ → ℝ := fun x ↦
    x ^ k * (x * Real.log x) / (k + 1 : ℝ) - x ^ (k + 1) / (k + 1 : ℝ) ^ 2
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    ((((continuous_pow k).mul Real.continuous_mul_log).div_const _).sub
      ((continuous_pow (k + 1)).div_const _)).continuousOn
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ k * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) ((k + 1 : ℕ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hmul : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) * Real.log t)
        (((k + 1 : ℕ) * x ^ k) * Real.log x + x ^ (k + 1) * x⁻¹) x :=
      hpow.mul (Real.hasDerivAt_log hx0)
    have hsub := (hmul.div_const (k + 1 : ℝ)).sub (hpow.div_const ((k + 1 : ℝ) ^ 2))
    have hF_eq : ((fun t : ℝ ↦ t ^ (k + 1) * Real.log t / (k + 1 : ℝ)) -
        fun t : ℝ ↦ t ^ (k + 1) / (k + 1 : ℝ) ^ 2) = F := by
      ext t
      simp only [Pi.sub_apply, F]
      rw [pow_succ]
      ring
    rw [hF_eq] at hsub
    refine hsub.congr_deriv ?_
    have hxpow : x ^ (k + 1) * x⁻¹ = x ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
    rw [hxpow]
    push_cast
    field_simp [hk1]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (intervalIntegrable_pow_mul_log k)]
  simp only [F, Real.log_one, Real.log_zero, mul_zero, zero_div, one_pow]
  rw [zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero, zero_sub, one_div, inv_pow, sub_zero]

private lemma hasSum_one_div_add_one_sq :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  refine h.congr_fun fun n ↦ ?_
  rw [one_div, inv_pow]

private lemma hasSum_neg_one_pow_mul_inv_sq :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (k + 1 : ℝ)⁻¹ ^ 2) (Real.pi ^ 2 / 12) := by
  let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹ ^ 2
  let b : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (n + 1 : ℝ)⁻¹ ^ 2
  have hs : HasSum s (Real.pi ^ 2 / 6) := hasSum_one_div_add_one_sq
  have heven : HasSum (fun m : ℕ ↦ s (2 * m) - b (2 * m)) 0 := by
    have hzero : (fun m : ℕ ↦ s (2 * m) - b (2 * m)) = fun _ ↦ 0 := by
      ext m
      simp [s, b, pow_mul]
    rw [hzero]
    exact hasSum_zero
  have hodd : HasSum (fun m : ℕ ↦ s (2 * m + 1) - b (2 * m + 1))
      ((1 / 2 : ℝ) * (Real.pi ^ 2 / 6)) := by
    have heq : (fun m : ℕ ↦ s (2 * m + 1) - b (2 * m + 1)) = fun m ↦ (1 / 2 : ℝ) * s m := by
      ext m
      simp only [s, b, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, mul_neg, mul_one]
      push_cast
      have h2m : (2 : ℝ) * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2m, mul_inv, mul_pow]
      ring
    rw [heq]
    exact hs.mul_left (1 / 2)
  have hdiff : HasSum (fun n : ℕ ↦ s n - b n) (0 + (1 / 2 : ℝ) * (Real.pi ^ 2 / 6)) :=
    HasSum.even_add_odd heven hodd
  have hb : b = fun n : ℕ ↦ s n - (s n - b n) := by
    ext n
    ring
  rw [show (fun k : ℕ ↦ (-1 : ℝ) ^ k * (k + 1 : ℝ)⁻¹ ^ 2) = b by rfl, hb]
  convert hs.sub hdiff using 1
  ring

private lemma geom_sum_neg_identity (x : ℝ) (N : ℕ) (hx : 1 + x ≠ 0) :
    (1 : ℝ) / (1 + x) = (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ k) + (-x) ^ N / (1 + x) := by
  have hgeom : (1 + x) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ k = 1 - (-x) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-x) N]
      ring
  field_simp [hx]
  linarith

/-- Exact evaluation of the alternating logarithmic integral on `[0, 1]`:
`∫ x in (0 : ℝ)..1, Real.log x / (1 + x) = -(Real.pi ^ 2 / 12)`. -/
theorem integral_log_div_one_add_unit :
    ∫ x in (0 : ℝ)..1, Real.log x / (1 + x) = -(Real.pi ^ 2 / 12) := by
  let f : ℝ → ℝ := fun x ↦ Real.log x / (1 + x)
  let I : ℝ := ∫ x in (0 : ℝ)..1, f x
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * -((k + 1 : ℝ)⁻¹ ^ 2)
  have hcont_den : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by
      dsimp
      linarith [hx.1]
  have hint_f : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_mul_log_of_continuousOn hcont_den
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [hx.1]))]
        exact inv_le_one_of_one_le₀ (by linarith [hx.1]))
      (fun x _ ↦ by simp only [f, div_eq_mul_inv, mul_comm])
  have hrem_bound : ∀ N : ℕ,
      ‖I - ∑ k ∈ Finset.range N, a k‖ ≤ (N + 1 : ℝ)⁻¹ ^ 2 := by
    intro N
    let R : ℝ → ℝ := fun x ↦ (-x) ^ N * Real.log x / (1 + x)
    have hcont_rem : ContinuousOn (fun x : ℝ ↦ (-x) ^ N / (1 + x)) (Icc (0 : ℝ) 1) :=
      (continuous_neg.pow N).continuousOn.div (continuousOn_const.add continuousOn_id)
        fun x hx ↦ by
          dsimp
          linarith [hx.1]
    have hint_R : IntervalIntegrable R volume 0 1 :=
      intervalIntegrable_mul_log_of_continuousOn hcont_rem
        (fun x hx ↦ by
          have h1x : 1 ≤ 1 + x := by linarith [hx.1]
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hx.1.le,
            abs_of_pos (by linarith : 0 < 1 + x)]
          exact div_le_one_of_le₀ ((pow_le_one₀ hx.1.le hx.2).trans h1x) (by linarith))
        (fun x _ ↦ by
          simp only [R]
          ring)
    have hint_sum : IntervalIntegrable
        (fun x : ℝ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (x ^ k * Real.log x)) volume 0 1 := by
      have h := IntervalIntegrable.sum (Finset.range N) fun k _ ↦
        (intervalIntegrable_pow_mul_log k).const_mul ((-1 : ℝ) ^ k)
      have heq : (∑ k ∈ Finset.range N, fun x : ℝ ↦ (-1 : ℝ) ^ k * (x ^ k * Real.log x)) =
          fun x : ℝ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (x ^ k * Real.log x) := by
        ext x
        simp only [Finset.sum_apply]
      rwa [heq] at h
    have hsplit : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
        f x = (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (x ^ k * Real.log x)) + R x := by
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      have hg := congrArg (· * Real.log x) (geom_sum_neg_identity x N h1x)
      simp only [one_div, add_mul, Finset.sum_mul] at hg
      calc
        f x = (1 + x)⁻¹ * Real.log x := by simp only [f, div_eq_mul_inv, mul_comm]
        _ = (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (x ^ k * Real.log x)) + R x := by
            rw [hg]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
            · simp only [R]
              ring
    have hI_eq : I = (∑ k ∈ Finset.range N, a k) + ∫ x in (0 : ℝ)..1, R x := by
      calc
        I = ∫ x in (0 : ℝ)..1,
            ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (x ^ k * Real.log x)) + R x) :=
          intervalIntegral.integral_congr_ae hsplit
        _ = (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (x ^ k * Real.log x)) +
              ∫ x in (0 : ℝ)..1, R x :=
          intervalIntegral.integral_add hint_sum hint_R
        _ = (∑ k ∈ Finset.range N, a k) + ∫ x in (0 : ℝ)..1, R x := by
          congr 1
          rw [intervalIntegral.integral_finsetSum fun k _ ↦
            (intervalIntegrable_pow_mul_log k).const_mul _]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, integral_pow_mul_log_unit k]
    have hdiff_eq : I - ∑ k ∈ Finset.range N, a k = ∫ x in (0 : ℝ)..1, R x := by
      linarith
    rw [hdiff_eq]
    calc
      ‖∫ x in (0 : ℝ)..1, R x‖ ≤ ∫ x in (0 : ℝ)..1, ‖R x‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ x in (0 : ℝ)..1, -(x ^ N * Real.log x) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_R.norm
          (intervalIntegrable_pow_mul_log N).neg fun x hx ↦ ?_
        rcases eq_or_lt_of_le hx.1 with rfl | hxpos
        · simp [R]
        · have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx.1 hx.2
          have h1x : 1 ≤ 1 + x := by linarith
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx.1,
            abs_of_nonpos hlog_le, abs_of_pos (by linarith : 0 < 1 + x)]
          have hle1 : x ^ N * (-Real.log x) / (1 + x) ≤ x ^ N * (-Real.log x) :=
            div_le_self (mul_nonneg (pow_nonneg hx.1 N) (neg_nonneg.mpr hlog_le)) h1x
          linarith
      _ = (N + 1 : ℝ)⁻¹ ^ 2 := by
        rw [intervalIntegral.integral_neg, integral_pow_mul_log_unit N, neg_neg]
  have hlim_zero : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_pow (by decide : 2 ≠ 0)] using h1.pow 2
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 I) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hlim_zero
    rw [norm_sub_rev]
    exact hrem_bound N
  have ha_sum : HasSum a (-(Real.pi ^ 2 / 12)) := by
    convert hasSum_neg_one_pow_mul_inv_sq.neg using 1
    ext k
    simp only [a, mul_neg]
  exact tendsto_nhds_unique hlim_sum ha_sum.tendsto_sum_nat

/-- `Real.log` is integrable with respect to the classical Gauss invariant probability measure
`gaussMeasure`. -/
theorem integrable_log_gaussMeasure : Integrable Real.log gaussMeasure := by
  rw [gaussMeasure_def, genGaussMeasure_def, integrable_withDensity_iff
    ((measurable_genGaussDensity 1).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hlog : Integrable Real.log (volume.restrict (Icc (0 : ℝ) 1)) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := Real.log) (a := (0 : ℝ)) (b := 1)).mpr
      integrableOn_log_Ioc_unit
  have hmul : Integrable (fun x : ℝ ↦ genGaussDensity 1 x * Real.log x)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine hlog.bdd_mul (c := (Real.log 2)⁻¹)
      (measurable_genGaussDensity 1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (genGaussDensity_nonneg zero_lt_one hx.1),
      genGaussDensity_eq]
    have hlog2 : 0 < Real.log (1 + 1 / (1 : ℝ)) := Real.log_pos (by norm_num)
    have h1x : 1 ≤ 1 + x := by linarith [hx.1]
    have hden : Real.log (1 + 1 / (1 : ℝ)) ≤ Real.log (1 + 1 / (1 : ℝ)) * (1 + x) :=
      le_mul_of_one_le_right hlog2.le h1x
    exact (inv_anti₀ hlog2 hden).trans_eq (by norm_num)
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal (genGaussDensity_nonneg zero_lt_one hx.1), mul_comm]

/-- Exact logarithmic expectation under the classical Gauss measure:
`∫ x, Real.log x ∂gaussMeasure = -(Real.pi ^ 2 / (12 * Real.log 2))`. -/
theorem integral_log_gaussMeasure :
    ∫ x, Real.log x ∂gaussMeasure = -(Real.pi ^ 2 / (12 * Real.log 2)) := by
  rw [integral_gaussMeasure_real, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun x : ℝ ↦ Real.log x * gaussDensity x) =
      fun x : ℝ ↦ (Real.log 2)⁻¹ * (Real.log x / (1 + x)) := by
    ext x
    rw [gaussDensity_eq, mul_inv, div_eq_mul_inv]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_log_div_one_add_unit]
  ring

/-- The logarithmic Gauss expectation `∫ x, Real.log x ∂gaussMeasure` is strictly negative. -/
theorem integral_log_gaussMeasure_neg : ∫ x, Real.log x ∂gaussMeasure < 0 := by
  rw [integral_log_gaussMeasure]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith [div_pos hpi (by positivity : 0 < 12 * Real.log 2)]

end LogGaussIntegral

section ProductIdentity

/-- **Exact Gauss-Map Product Identity**: for `x ∈ [0, 1)`, `1 ≤ n`, and positive partial quotients
`1 ≤ cfDigit x k` (`1 ≤ k ≤ n`),
`∏ k ∈ Finset.range n, gaussMap^[k] x = 1 / (q_n + gaussMap^[n] x * q_{n - 1})`. -/
theorem prod_iterate_gaussMap_eq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k) :
    ∏ k ∈ Finset.range n, gaussMap^[k] x =
      1 / ((cfDenSeq (cfDigit x) n : ℝ) +
        gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1)) := by
  let D : ℕ → ℝ := fun m ↦
    (cfDenSeq (cfDigit x) m : ℝ) + gaussMap^[m] x * cfDenSeq (cfDigit x) (m - 1)
  have hprod : ∀ m, 1 ≤ m → (∀ k, 1 ≤ k → k ≤ m → 1 ≤ cfDigit x k) →
      (∏ k ∈ Finset.range m, gaussMap^[k] x) * D m = 1 := by
    intro m hm hdm
    induction m, hm using Nat.le_induction with
    | base =>
      have hx_pos : 0 < x := by
        simpa using gaussMap_pos_of_mem_Ico hx (hdm 1 le_rfl le_rfl)
      have hD1 : D 1 = x⁻¹ := by
        simp only [D, Nat.sub_self, cfDenSeq_one, cfDenSeq_zero, Nat.cast_one, mul_one,
          Function.iterate_one]
        rw [cfDigit_succ_cast_real hx 0, Function.iterate_zero_apply, gaussDigit_add_gaussMap]
      rw [Finset.prod_range_one, Function.iterate_zero_apply, hD1, mul_inv_cancel₀ hx_pos.ne']
    | succ m hm ih =>
      have hdm' : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ cfDigit x k := fun k hk1 hkm ↦
        hdm k hk1 (hkm.trans (Nat.le_succ m))
      have hym_pos : 0 < gaussMap^[m] x :=
        gaussMap_pos_of_mem_Ico hx (hdm (m + 1) (by omega) le_rfl)
      have hrec : (cfDigit x (m + 1) : ℝ) + gaussMap^[m + 1] x = (gaussMap^[m] x)⁻¹ := by
        rw [cfDigit_succ_cast_real hx m, Function.iterate_succ_apply', gaussDigit_add_gaussMap]
      have hstep : gaussMap^[m] x * D (m + 1) = D m := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm
        have hq : cfDenSeq (cfDigit x) (m + 1) =
            cfDigit x (m + 1) * cfDenSeq (cfDigit x) m + cfDenSeq (cfDigit x) (m - 1) := by
          have hadd := cfDenSeq_add_two (cfDigit x) r
          rwa [show r + 2 = m + 1 by omega, show r + 1 = m by omega,
            ← show m - 1 = r by omega] at hadd
        have hD_eq : D (m + 1) = (gaussMap^[m] x)⁻¹ * cfDenSeq (cfDigit x) m +
            cfDenSeq (cfDigit x) (m - 1) := by
          simp only [D, Nat.add_sub_cancel, hq]
          push_cast
          rw [← hrec]
          ring
        rw [hD_eq, mul_add, mul_inv_cancel_left₀ hym_pos.ne']
      rw [Finset.prod_range_succ, mul_assoc, hstep, ih hdm']
  have hD_pos : 0 < D n := by
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n := Nat.cast_pos.mpr (cfDenSeq_pos hd)
    have hnonneg : 0 ≤ gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1) :=
      mul_nonneg (iterate_gaussMap_mem_Ico hx n).1 (Nat.cast_nonneg _)
    linarith
  exact eq_div_of_mul_eq hD_pos.ne' (hprod n hn hd)

/-- Lower reciprocal continuant bound for the Gauss-map orbit product:
`(cfDenSeq (cfDigit x) n : ℝ)⁻¹ / 2 ≤ ∏ k ∈ Finset.range n, gaussMap^[k] x`. -/
theorem inv_div_two_le_prod_iterate_gaussMap {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) (hd : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k) :
    (cfDenSeq (cfDigit x) n : ℝ)⁻¹ / 2 ≤ ∏ k ∈ Finset.range n, gaussMap^[k] x := by
  rw [prod_iterate_gaussMap_eq hx hn hd]
  have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n := Nat.cast_pos.mpr (cfDenSeq_pos hd)
  have hmono : (cfDenSeq (cfDigit x) (n - 1) : ℝ) ≤ cfDenSeq (cfDigit x) n := by
    exact_mod_cast cfDenSeq_mono hd (Nat.sub_le n 1)
  have ht := iterate_gaussMap_mem_Ico hx n
  have hden_le : (cfDenSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1) ≤
      2 * cfDenSeq (cfDigit x) n := by
    have h1 : gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1) ≤ 1 * cfDenSeq (cfDigit x) n :=
      mul_le_mul ht.2.le hmono (Nat.cast_nonneg _) zero_le_one
    linarith
  have hden_pos : 0 < (cfDenSeq (cfDigit x) n : ℝ) +
      gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1) :=
    add_pos_of_pos_of_nonneg hq_pos (mul_nonneg ht.1 (Nat.cast_nonneg _))
  rw [show (cfDenSeq (cfDigit x) n : ℝ)⁻¹ / 2 = 1 / (2 * cfDenSeq (cfDigit x) n) by ring]
  exact one_div_le_one_div_of_le hden_pos hden_le

/-- Upper reciprocal continuant bound for the Gauss-map orbit product:
`∏ k ∈ Finset.range n, gaussMap^[k] x ≤ (cfDenSeq (cfDigit x) n : ℝ)⁻¹`. -/
theorem prod_iterate_gaussMap_le_inv {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k) :
    ∏ k ∈ Finset.range n, gaussMap^[k] x ≤ (cfDenSeq (cfDigit x) n : ℝ)⁻¹ := by
  rw [prod_iterate_gaussMap_eq hx hn hd, ← one_div]
  have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n := Nat.cast_pos.mpr (cfDenSeq_pos hd)
  have ht := iterate_gaussMap_mem_Ico hx n
  exact one_div_le_one_div_of_le hq_pos
    (le_add_of_nonneg_right (mul_nonneg ht.1 (Nat.cast_nonneg _)))

/-- Two-sided continued-fraction convergent error bounds on `[0, 1)`:
`1 / (2 * q_n * q_{n + 1}) ≤ |x - p_n / q_n| ≤ 1 / (q_n * q_{n + 1})`. -/
theorem abs_sub_cfNumSeq_div_cfDenSeq_bounds {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) (hd : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ cfDigit x k) :
    1 / (2 * (cfDenSeq (cfDigit x) n : ℝ) * cfDenSeq (cfDigit x) (n + 1)) ≤
        |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| ∧
      |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| ≤
        1 / ((cfDenSeq (cfDigit x) n : ℝ) * cfDenSeq (cfDigit x) (n + 1)) := by
  have hd_n : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k := fun k hk1 hkn ↦
    hd k hk1 (hkn.trans (Nat.le_succ n))
  have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n := Nat.cast_pos.mpr (cfDenSeq_pos hd_n)
  have hq1_pos : (0 : ℝ) < cfDenSeq (cfDigit x) (n + 1) := Nat.cast_pos.mpr (cfDenSeq_pos hd)
  have hyn_pos : 0 < gaussMap^[n] x :=
    gaussMap_pos_of_mem_Ico hx (hd (n + 1) (by omega) le_rfl)
  have hyn_mem := iterate_gaussMap_mem_Ico hx n
  have hyn1_mem := iterate_gaussMap_mem_Ico hx (n + 1)
  have hden_pos : 0 < (cfDenSeq (cfDigit x) n : ℝ) +
      gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1) :=
    add_pos_of_pos_of_nonneg hq_pos (mul_nonneg hyn_mem.1 (Nat.cast_nonneg _))
  have herr : |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| =
      gaussMap^[n] x / ((cfDenSeq (cfDigit x) n : ℝ) *
        ((cfDenSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1))) := by
    rw [sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx hn hd_n, abs_div, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos hyn_pos, abs_of_pos (mul_pos hq_pos hden_pos)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hn
  have hq_succ : cfDenSeq (cfDigit x) (n + 1) =
      cfDigit x (n + 1) * cfDenSeq (cfDigit x) n + cfDenSeq (cfDigit x) (n - 1) := by
    have hadd := cfDenSeq_add_two (cfDigit x) r
    rwa [show r + 2 = n + 1 by omega, show r + 1 = n by omega,
      ← show n - 1 = r by omega] at hadd
  have hrec : (cfDigit x (n + 1) : ℝ) + gaussMap^[n + 1] x = (gaussMap^[n] x)⁻¹ := by
    rw [cfDigit_succ_cast_real hx n, Function.iterate_succ_apply', gaussDigit_add_gaussMap]
  have hinv : (cfDenSeq (cfDigit x) n : ℝ) * (gaussMap^[n] x)⁻¹ +
      cfDenSeq (cfDigit x) (n - 1) =
      (cfDenSeq (cfDigit x) (n + 1) : ℝ) + gaussMap^[n + 1] x * cfDenSeq (cfDigit x) n := by
    rw [← hrec, hq_succ]
    push_cast
    ring
  have hinv' : (cfDenSeq (cfDigit x) n : ℝ) +
      gaussMap^[n] x * (cfDenSeq (cfDigit x) (n - 1) : ℝ) =
      gaussMap^[n] x * ((cfDenSeq (cfDigit x) (n + 1) : ℝ) +
        gaussMap^[n + 1] x * (cfDenSeq (cfDigit x) n : ℝ)) := by
    calc
      (cfDenSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * (cfDenSeq (cfDigit x) (n - 1) : ℝ)
          = gaussMap^[n] x * ((cfDenSeq (cfDigit x) n : ℝ) * (gaussMap^[n] x)⁻¹ +
              cfDenSeq (cfDigit x) (n - 1)) := by
            field_simp [hyn_pos.ne']
      _ = gaussMap^[n] x * ((cfDenSeq (cfDigit x) (n + 1) : ℝ) +
            gaussMap^[n + 1] x * (cfDenSeq (cfDigit x) n : ℝ)) := by rw [hinv]
  have herr_inv : |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| =
      1 / ((cfDenSeq (cfDigit x) n : ℝ) *
        ((cfDenSeq (cfDigit x) (n + 1) : ℝ) + gaussMap^[n + 1] x * cfDenSeq (cfDigit x) n)) := by
    rw [herr, hinv']
    field_simp [hyn_pos.ne', hq_pos.ne']
  have hmono : (cfDenSeq (cfDigit x) n : ℝ) ≤ cfDenSeq (cfDigit x) (n + 1) := by
    exact_mod_cast cfDenSeq_mono hd (Nat.le_succ n)
  have hmid_lo : (cfDenSeq (cfDigit x) (n + 1) : ℝ) ≤
      (cfDenSeq (cfDigit x) (n + 1) : ℝ) + gaussMap^[n + 1] x * cfDenSeq (cfDigit x) n :=
    le_add_of_nonneg_right (mul_nonneg hyn1_mem.1 hq_pos.le)
  have hmid_hi : (cfDenSeq (cfDigit x) (n + 1) : ℝ) + gaussMap^[n + 1] x * cfDenSeq (cfDigit x) n ≤
      2 * cfDenSeq (cfDigit x) (n + 1) := by
    have h1 : gaussMap^[n + 1] x * cfDenSeq (cfDigit x) n ≤ 1 * cfDenSeq (cfDigit x) (n + 1) :=
      mul_le_mul hyn1_mem.2.le hmono hq_pos.le zero_le_one
    linarith
  have hmid_pos : 0 < (cfDenSeq (cfDigit x) (n + 1) : ℝ) +
      gaussMap^[n + 1] x * cfDenSeq (cfDigit x) n :=
    lt_of_lt_of_le hq1_pos hmid_lo
  rw [herr_inv]
  refine ⟨one_div_le_one_div_of_le (mul_pos hq_pos hmid_pos) ?_,
    one_div_le_one_div_of_le (mul_pos hq_pos hq1_pos) ?_⟩
  · calc
      (cfDenSeq (cfDigit x) n : ℝ) *
          ((cfDenSeq (cfDigit x) (n + 1) : ℝ) + gaussMap^[n + 1] x * cfDenSeq (cfDigit x) n)
          ≤ (cfDenSeq (cfDigit x) n : ℝ) * (2 * cfDenSeq (cfDigit x) (n + 1)) :=
            mul_le_mul_of_nonneg_left hmid_hi hq_pos.le
      _ = 2 * (cfDenSeq (cfDigit x) n : ℝ) * cfDenSeq (cfDigit x) (n + 1) := by ring
  · exact mul_le_mul_of_nonneg_left hmid_lo hq_pos.le

end ProductIdentity

section LevyTheorems

/-- `gaussMeasure` is absolutely continuous with respect to `volume.restrict (Ico 0 1)`. -/
theorem gaussMeasure_absolutelyContinuous_volume_Ico :
    gaussMeasure ≪ volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [gaussMeasure_def, genGaussMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact withDensity_absolutelyContinuous _ _

/-- `volume.restrict (Ico 0 1)` is absolutely continuous with respect to `gaussMeasure`. -/
theorem volume_Ico_absolutelyContinuous_gaussMeasure :
    volume.restrict (Set.Ico (0 : ℝ) 1) ≪ gaussMeasure := by
  rw [gaussMeasure_def, genGaussMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Icc]
  refine withDensity_absolutelyContinuous'
    (measurable_genGaussDensity 1).ennreal_ofReal.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (ENNReal.ofReal_pos.mpr (genGaussDensity_pos zero_lt_one hx.1)).ne'

/-- Almost-everywhere properties for `gaussMeasure` and `volume.restrict (Ico 0 1)` coincide. -/
theorem ae_gaussMeasure_iff_ae_volume_Ico {P : ℝ → Prop} :
    (∀ᵐ x ∂gaussMeasure, P x) ↔ ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1), P x :=
  ⟨fun h ↦ volume_Ico_absolutelyContinuous_gaussMeasure h,
    fun h ↦ gaussMeasure_absolutelyContinuous_volume_Ico h⟩

/-- Almost-everywhere properties for `volume.restrict (Ioo 0 1)` and `volume.restrict (Ico 0 1)`
coincide. -/
theorem ae_volume_Ioo_iff_ae_volume_Ico {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P x) ↔
      ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1), P x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]

private lemma ae_mem_Ico_irrational_volume_Ico :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1), x ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational x := by
  have hrat : (volume.restrict (Set.Ico (0 : ℝ) 1)) {x : ℝ | ¬ Irrational x} = 0 := by
    have hsub : {x : ℝ | ¬ Irrational x} ⊆ Set.range (Rat.cast : ℚ → ℝ) := fun x hx ↦ by
      by_contra hnr
      exact hx hnr
    refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ?_)
    calc
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.range (Rat.cast : ℚ → ℝ))
          ≤ volume (Set.range (Rat.cast : ℚ → ℝ)) := Measure.restrict_apply_le _ _
      _ = 0 := (countable_range _).measure_zero volume
  have hirr : ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1), Irrational x := by
    rw [ae_iff]
    exact hrat
  exact (ae_restrict_mem measurableSet_Ico).and hirr

private lemma tendsto_log_cfDenSeq_div_of_birkhoff {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x)
    (hbirk : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ (gaussMap : ℝ → ℝ) Real.log n x) atTop
      (𝓝 (-(Real.pi ^ 2 / (12 * Real.log 2))))) :
    Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / n) atTop
      (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  have hpos : ∀ k : ℕ, 0 < gaussMap^[k] x := fun k ↦
    gaussMap_pos_of_mem_Ico hx (hd (k + 1) (by omega))
  have hlim_lo : Tendsto (fun n : ℕ ↦
      -(birkhoffAverage ℝ (gaussMap : ℝ → ℝ) Real.log n x) - Real.log 2 / (n : ℝ)) atTop
      (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
    have h1 : Tendsto (fun n : ℕ ↦ -(birkhoffAverage ℝ (gaussMap : ℝ → ℝ) Real.log n x)) atTop
        (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
      simpa only [neg_neg] using hbirk.neg
    have h2 : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using h1.sub h2
  have hlim_hi : Tendsto (fun n : ℕ ↦ -(birkhoffAverage ℝ (gaussMap : ℝ → ℝ) Real.log n x)) atTop
      (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
    simpa only [neg_neg] using hbirk.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ hd k hk1)
    have hlo := inv_div_two_le_prod_iterate_gaussMap hx hn fun k hk1 _ ↦ hd k hk1
    have hlog := Real.log_le_log (by positivity) hlo
    rw [Real.log_div (inv_ne_zero hq_pos.ne') two_ne_zero, Real.log_inv,
      Real.log_prod fun k _ ↦ (hpos k).ne'] at hlog
    have hba : birkhoffAverage ℝ (gaussMap : ℝ → ℝ) Real.log n x =
        (∑ k ∈ Finset.range n, Real.log (gaussMap^[k] x)) / (n : ℝ) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hba, le_div_iff₀ hn_pos]
    linarith [div_mul_cancel₀ (Real.log 2) hn_pos.ne',
      div_mul_cancel₀ (∑ k ∈ Finset.range n, Real.log (gaussMap^[k] x)) hn_pos.ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hhi := prod_iterate_gaussMap_le_inv hx hn fun k hk1 _ ↦ hd k hk1
    have hprod_pos : 0 < ∏ k ∈ Finset.range n, gaussMap^[k] x :=
      Finset.prod_pos fun k _ ↦ hpos k
    have hlog := Real.log_le_log hprod_pos hhi
    rw [Real.log_inv, Real.log_prod fun k _ ↦ (hpos k).ne'] at hlog
    have hba : birkhoffAverage ℝ (gaussMap : ℝ → ℝ) Real.log n x =
        (∑ k ∈ Finset.range n, Real.log (gaussMap^[k] x)) / (n : ℝ) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hba, div_le_iff₀ hn_pos]
    linarith [div_mul_cancel₀ (∑ k ∈ Finset.range n, Real.log (gaussMap^[k] x)) hn_pos.ne']

/-- **Lévy's First Theorem (`gaussMeasure` form)**: for `gaussMeasure`-almost every `x`,
`Real.log (cfDenSeq (cfDigit x) n : ℝ) / n → Real.pi ^ 2 / (12 * Real.log 2)`. -/
theorem ae_tendsto_log_cfDenSeq_div_gaussMeasure :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / n) atTop
        (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  have hbirk := ergodic_gaussMap.ae_tendsto_birkhoffAverage_integral integrable_log_gaussMeasure
  rw [integral_log_gaussMeasure] at hbirk
  have hirr := gaussMeasure_absolutelyContinuous_volume_Ico ae_mem_Ico_irrational_volume_Ico
  filter_upwards [hirr, hbirk] with x ⟨hx, hxirr⟩ hbx
  exact tendsto_log_cfDenSeq_div_of_birkhoff hx hxirr hbx

/-- **Lévy's First Theorem (`[0, 1)` Lebesgue form)**: for Lebesgue-almost every `x ∈ [0, 1)`,
`Real.log (cfDenSeq (cfDigit x) n : ℝ) / n → Real.pi ^ 2 / (12 * Real.log 2)`. -/
theorem ae_tendsto_log_cfDenSeq_div :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / n) atTop
        (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) :=
  ae_gaussMeasure_iff_ae_volume_Ico.mp ae_tendsto_log_cfDenSeq_div_gaussMeasure

/-- **Lévy's First Theorem (`(0, 1)` Lebesgue form)**: for Lebesgue-almost every `x ∈ (0, 1)`,
`Real.log (cfDenSeq (cfDigit x) n : ℝ) / n → Real.pi ^ 2 / (12 * Real.log 2)`. -/
theorem ae_tendsto_log_cfDenSeq_div_Ioo :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / n) atTop
        (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) :=
  ae_volume_Ioo_iff_ae_volume_Ico.mpr ae_tendsto_log_cfDenSeq_div

/-- **Lévy's First Theorem (root-growth form)**: for Lebesgue-almost every `x ∈ [0, 1)`,
`(cfDenSeq (cfDigit x) n : ℝ) ^ ((n : ℝ)⁻¹) → Real.exp (Real.pi ^ 2 / (12 * Real.log 2))`. -/
theorem ae_tendsto_cfDenSeq_rpow_inv :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ (cfDenSeq (cfDigit x) n : ℝ) ^ ((n : ℝ)⁻¹)) atTop
        (𝓝 (Real.exp (Real.pi ^ 2 / (12 * Real.log 2)))) := by
  filter_upwards [ae_mem_Ico_irrational_volume_Ico, ae_tendsto_log_cfDenSeq_div] with
    x ⟨hx, hxirr⟩ hlog
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k := (irrational_iff_forall_one_le_cfDigit hx).mp hxirr
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ hd k hk1)
  rw [Function.comp_apply, Real.rpow_def_of_pos hq_pos, div_eq_mul_inv]

private lemma tendsto_log_abs_sub_convergent_div_of_first {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x)
    (hlevy1 : Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / n) atTop
      (𝓝 (Real.pi ^ 2 / (12 * Real.log 2)))) :
    Tendsto (fun n : ℕ ↦
        Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n) atTop
      (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2)))) := by
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  let L : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn0]
  have hsucc : Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) (n + 1) : ℝ) / (n + 1))
      atTop (𝓝 L) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hlevy1.comp (tendsto_add_atTop_nat 1)
  have hsum : Tendsto (fun n : ℕ ↦
      -(Real.log (cfDenSeq (cfDigit x) n : ℝ) / n +
        (Real.log (cfDenSeq (cfDigit x) (n + 1) : ℝ) / (n + 1)) * ((n + 1 : ℝ) / n))) atTop
      (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2)))) := by
    have hlim : -(L + L * 1) = -(Real.pi ^ 2 / (6 * Real.log 2)) := by
      simp only [L]
      ring
    rw [← hlim]
    exact (hlevy1.add (hsucc.mul hratio)).neg
  have hsum_lo : Tendsto (fun n : ℕ ↦
      -(Real.log (cfDenSeq (cfDigit x) n : ℝ) / n +
        (Real.log (cfDenSeq (cfDigit x) (n + 1) : ℝ) / (n + 1)) * ((n + 1 : ℝ) / n)) -
        Real.log 2 / (n : ℝ)) atTop
      (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2)))) := by
    simpa only [sub_zero] using
      hsum.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_lo hsum ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ hd k hk1)
    have hq1_pos : (0 : ℝ) < cfDenSeq (cfDigit x) (n + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ hd k hk1)
    have hb := (abs_sub_cfNumSeq_div_cfDenSeq_bounds hx hn fun k hk1 _ ↦ hd k hk1).1
    have hlog := Real.log_le_log (by positivity) hb
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) hq1_pos.ne',
      Real.log_mul two_ne_zero hq_pos.ne'] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < n + 1 := by linarith
    rw [le_div_iff₀ hn_pos]
    have hcalc : (-(Real.log (cfDenSeq (cfDigit x) n : ℝ) / ↑n +
        Real.log (cfDenSeq (cfDigit x) (n + 1) : ℝ) / (↑n + 1) * ((↑n + 1) / ↑n)) -
        Real.log 2 / ↑n) * ↑n =
        -(Real.log 2 + Real.log (cfDenSeq (cfDigit x) n : ℝ) +
          Real.log (cfDenSeq (cfDigit x) (n + 1) : ℝ)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ hd k hk1)
    have hq1_pos : (0 : ℝ) < cfDenSeq (cfDigit x) (n + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ hd k hk1)
    have hbd := abs_sub_cfNumSeq_div_cfDenSeq_bounds hx hn fun k hk1 _ ↦ hd k hk1
    have habs_pos : 0 < |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| :=
      lt_of_lt_of_le (by positivity) hbd.1
    have hlog := Real.log_le_log habs_pos hbd.2
    rw [one_div, Real.log_inv, Real.log_mul hq_pos.ne' hq1_pos.ne'] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < n + 1 := by linarith
    rw [div_le_iff₀ hn_pos]
    have hcalc : -(Real.log (cfDenSeq (cfDigit x) n : ℝ) / ↑n +
        Real.log (cfDenSeq (cfDigit x) (n + 1) : ℝ) / (↑n + 1) * ((↑n + 1) / ↑n)) * ↑n =
        -(Real.log (cfDenSeq (cfDigit x) n : ℝ) +
          Real.log (cfDenSeq (cfDigit x) (n + 1) : ℝ)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    linarith

/-- **Lévy's Second Theorem (`gaussMeasure` form)**: for `gaussMeasure`-almost every `x`,
`Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n →`
`-(Real.pi ^ 2 / (6 * Real.log 2))`. -/
theorem ae_tendsto_log_abs_sub_convergent_div_gaussMeasure :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun n : ℕ ↦
        Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n) atTop
        (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2)))) := by
  have hirr := gaussMeasure_absolutelyContinuous_volume_Ico ae_mem_Ico_irrational_volume_Ico
  filter_upwards [hirr, ae_tendsto_log_cfDenSeq_div_gaussMeasure] with x ⟨hx, hxirr⟩ hlevy1
  exact tendsto_log_abs_sub_convergent_div_of_first hx hxirr hlevy1

/-- **Lévy's Second Theorem (`[0, 1)` Lebesgue form)**: for Lebesgue-almost every `x ∈ [0, 1)`,
`Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n →`
`-(Real.pi ^ 2 / (6 * Real.log 2))`. -/
theorem ae_tendsto_log_abs_sub_convergent_div :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦
        Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n) atTop
        (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2)))) :=
  ae_gaussMeasure_iff_ae_volume_Ico.mp ae_tendsto_log_abs_sub_convergent_div_gaussMeasure

/-- **Lévy's Second Theorem (`(0, 1)` Lebesgue form)**: for Lebesgue-almost every `x ∈ (0, 1)`,
`Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n →`
`-(Real.pi ^ 2 / (6 * Real.log 2))`. -/
theorem ae_tendsto_log_abs_sub_convergent_div_Ioo :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦
        Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n) atTop
        (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2)))) :=
  ae_volume_Ioo_iff_ae_volume_Ico.mpr ae_tendsto_log_abs_sub_convergent_div

end LevyTheorems

section Witnesses

/-- Finite-step rational attainment witness for `prod_iterate_gaussMap_eq` at `x = 2 / 3`, `n = 2`:
`∏ k ∈ Finset.range 2, gaussMap^[k] (2 / 3 : ℝ) = 1 / 3 = (cfDenSeq (cfDigit (2 / 3)) 2 : ℝ)⁻¹`,
strictly above the lower bracket `1 / 6`. -/
theorem prod_iterate_gaussMap_two_thirds_witness :
    (∏ k ∈ Finset.range 2, gaussMap^[k] (2 / 3 : ℝ)) = 1 / 3 ∧
      (cfDenSeq (cfDigit (2 / 3 : ℝ)) 2 : ℝ)⁻¹ / 2 <
        ∏ k ∈ Finset.range 2, gaussMap^[k] (2 / 3 : ℝ) ∧
      ∏ k ∈ Finset.range 2, gaussMap^[k] (2 / 3 : ℝ) =
        (cfDenSeq (cfDigit (2 / 3 : ℝ)) 2 : ℝ)⁻¹ := by
  have hx : (2 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  have hc := cfDigit_witness
  have hd : ∀ k, 1 ≤ k → k ≤ 2 → 1 ≤ cfDigit (2 / 3 : ℝ) k := fun k hk1 hk2 ↦ by
    interval_cases k
    · rw [hc.2.1]
    · rw [hc.2.2.1]
      decide
  have h1 : gaussMap (2 / 3 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [gaussMap_eq_fract_inv, Int.fract,
      show ⌊(2 / 3 : ℝ)⁻¹⌋ = 1 by rw [Int.floor_eq_iff]; norm_num]
    norm_num
  have h2 : gaussMap^[2] (2 / 3 : ℝ) = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, gaussMap_eq_fract_inv]
    norm_num
  have hq2 : (cfDenSeq (cfDigit (2 / 3 : ℝ)) 2 : ℝ) = 3 := by
    rw [cfDenSeq_add_two, cfDenSeq_one, cfDenSeq_zero, hc.2.1, hc.2.2.1]
    norm_num
  have heq := prod_iterate_gaussMap_eq hx (n := 2) (by decide) hd
  rw [h2, hq2, zero_mul, add_zero] at heq
  rw [heq, hq2]
  exact ⟨rfl, by norm_num, by norm_num⟩

/-- Boundary rational witness showing `x = 0 ∈ [0, 1)` fails Lévy's First Theorem. -/
theorem not_tendsto_log_cfDenSeq_div_zero :
    (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit (0 : ℝ)) n : ℝ) / n) atTop
        (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  refine ⟨⟨le_rfl, zero_lt_one⟩, fun hlim ↦ ?_⟩
  have hzero : (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit (0 : ℝ)) n : ℝ) / n) = fun _ ↦ 0 := by
    ext n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have heven : cfDenSeq (cfDigit (0 : ℝ)) (2 * m) = 1 := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, cfDenSeq_add_two, ih, cfDigit_succ, Function.iterate_fixed
            gaussMap_zero, gaussDigit_zero]
          simp
      rw [heven, Nat.cast_one, Real.log_one, zero_div]
    · have hodd : cfDenSeq (cfDigit (0 : ℝ)) (2 * m + 1) = 0 := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, cfDenSeq_add_two, ih,
            cfDigit_succ, Function.iterate_fixed gaussMap_zero, gaussDigit_zero]
          simp
      rw [hodd, Nat.cast_zero, Real.log_zero, zero_div]
  rw [hzero] at hlim
  have heq : (0 : ℝ) = Real.pi ^ 2 / (12 * Real.log 2) :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith [div_pos hpi (by positivity : 0 < 12 * Real.log 2)]

private lemma cfDenSeq_golden_le (n : ℕ) :
    (cfDenSeq (cfDigit ((√5 - 1) / 2)) n : ℝ) ≤ (7 / 4 : ℝ) ^ n := by
  have hd : ∀ k, 1 ≤ k → cfDigit ((√5 - 1) / 2) k = 1 :=
    golden_ratio_infEval_witness.2.2.2.2.2
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [cfDenSeq_one, hd 1 le_rfl]
      norm_num
    · rw [cfDenSeq_add_two, hd (k + 2) (by omega)]
      push_cast
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hpow1 : (7 / 4 : ℝ) ^ (k + 1) = (7 / 4 : ℝ) ^ k * (7 / 4) := pow_succ _ k
      have hpow2 : (7 / 4 : ℝ) ^ k * (11 / 4 : ℝ) ≤ (7 / 4 : ℝ) ^ (k + 2) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      rw [hpow1] at h1
      linarith

private lemma log_two_lt_levy1 : Real.log 2 < Real.pi ^ 2 / (12 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 :=
    Real.log_two_lt_d9.trans (by norm_num)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hmul : 12 * Real.log 2 * Real.log 2 < Real.pi ^ 2 := by nlinarith
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith)

/-- Sharpness witness for Lévy's First Theorem: the irrational golden ratio `(√5 - 1) / 2 ∈ (0, 1)`
fails `Tendsto (fun n ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / n) atTop (𝓝 (π² / (12 log 2)))`,
showing the a.e. quantifier cannot be dropped even on irrationals in `(0, 1)`. -/
theorem not_tendsto_log_cfDenSeq_div_golden :
    (√5 - 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational ((√5 - 1) / 2) ∧
      ¬ Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit ((√5 - 1) / 2)) n : ℝ) / n) atTop
        (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  have hgw := golden_ratio_infEval_witness
  have hx_mem : (√5 - 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos : 0 < (√5 - 1) / 2 := by linarith [hgw.2.2.1]
    have hlt1 : (√5 - 1) / 2 < 1 := by linarith [hgw.1, hgw.2.2.2.1]
    exact ⟨hpos, hlt1⟩
  have hx_irr : Irrational ((√5 - 1) / 2) := by
    rw [← hgw.1]
    exact hgw.2.2.2.2.1
  refine ⟨hx_mem, hx_irr, fun hlim ↦ ?_⟩
  have hle : Real.pi ^ 2 / (12 * Real.log 2) ≤ Real.log 2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit ((√5 - 1) / 2)) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ (hgw.2.2.2.2.2 k hk1).ge)
    have hq_le : (cfDenSeq (cfDigit ((√5 - 1) / 2)) n : ℝ) ≤ (2 : ℝ) ^ n :=
      (cfDenSeq_golden_le n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
    have hlog_le : Real.log (cfDenSeq (cfDigit ((√5 - 1) / 2)) n : ℝ) ≤ n * Real.log 2 := by
      simpa only [Real.log_pow] using Real.log_le_log hq_pos hq_le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    linarith
  linarith [log_two_lt_levy1]

/-- Sharpness witness for Lévy's Second Theorem: the irrational golden ratio
`(√5 - 1) / 2 ∈ (0, 1)` fails
`Tendsto (fun n ↦ Real.log |x - p_n / q_n| / n) atTop (𝓝 (-(π² / (6 log 2))))`. -/
theorem not_tendsto_log_abs_sub_convergent_div_golden :
    (√5 - 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational ((√5 - 1) / 2) ∧
      ¬ Tendsto (fun n : ℕ ↦
        Real.log |(√5 - 1) / 2 -
          (cfNumSeq (cfDigit ((√5 - 1) / 2)) n : ℝ) / cfDenSeq (cfDigit ((√5 - 1) / 2)) n| / n)
        atTop (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2)))) := by
  have hgw := golden_ratio_infEval_witness
  have hx_mem : (√5 - 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos : 0 < (√5 - 1) / 2 := by linarith [hgw.2.2.1]
    have hlt1 : (√5 - 1) / 2 < 1 := by linarith [hgw.1, hgw.2.2.2.1]
    exact ⟨hpos, hlt1⟩
  have hx_irr : Irrational ((√5 - 1) / 2) := by
    rw [← hgw.1]
    exact hgw.2.2.2.2.1
  refine ⟨hx_mem, hx_irr, fun hlim ↦ ?_⟩
  let x : ℝ := (√5 - 1) / 2
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx_mem.1.le, hx_mem.2⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      -(Real.log (7 / 2 : ℝ) / (n : ℝ) + 2 * Real.log (7 / 4 : ℝ)) ≤
        Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ (hgw.2.2.2.2.2 k hk1).ge)
    have hq1_pos : (0 : ℝ) < cfDenSeq (cfDigit x) (n + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ (hgw.2.2.2.2.2 k hk1).ge)
    have hlo1 := (abs_sub_cfNumSeq_div_cfDenSeq_bounds hxIco hn
      fun k hk1 _ ↦ (hgw.2.2.2.2.2 k hk1).ge).1
    have hq_le := cfDenSeq_golden_le n
    have hq1_le := cfDenSeq_golden_le (n + 1)
    have hden_le : 2 * (cfDenSeq (cfDigit x) n : ℝ) * cfDenSeq (cfDigit x) (n + 1) ≤
        (7 / 2 : ℝ) * ((7 / 4 : ℝ) ^ n) ^ 2 := by
      have h1 : 2 * (cfDenSeq (cfDigit x) n : ℝ) * cfDenSeq (cfDigit x) (n + 1) ≤
          2 * (7 / 4 : ℝ) ^ n * (7 / 4 : ℝ) ^ (n + 1) := by
        gcongr
      refine h1.trans_eq ?_
      rw [pow_succ, sq]
      ring
    have hlow : 1 / ((7 / 2 : ℝ) * ((7 / 4 : ℝ) ^ n) ^ 2) ≤
        |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| :=
      (one_div_le_one_div_of_le (by positivity) hden_le).trans hlo1
    have hlog := Real.log_le_log (by positivity) hlow
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos]
    have hcalc : -(Real.log (7 / 2 : ℝ) / (n : ℝ) + 2 * Real.log (7 / 4 : ℝ)) * (n : ℝ) =
        -(Real.log (7 / 2 : ℝ) + 2 * ((n : ℝ) * Real.log (7 / 4 : ℝ))) := by
      field_simp [hn_pos.ne']
    linarith
  have hlim_lo : Tendsto (fun n : ℕ ↦
      -(Real.log (7 / 2 : ℝ) / (n : ℝ) + 2 * Real.log (7 / 4 : ℝ))) atTop
      (𝓝 (-(2 * Real.log (7 / 4 : ℝ)))) := by
    have h0 := (tendsto_const_nhds (x := Real.log (7 / 2 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop
    simpa only [zero_add] using (h0.add tendsto_const_nhds).neg
  have hge : -(2 * Real.log (7 / 4 : ℝ)) ≤ -(Real.pi ^ 2 / (6 * Real.log 2)) :=
    le_of_tendsto_of_tendsto hlim_lo hlim hbound
  have hlog74 : Real.log (7 / 4 : ℝ) < 3 / 4 := by
    have hne : (7 / 4 : ℝ) ≠ 1 := by norm_num
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4) hne
    linarith
  have hlevy2 : Real.pi ^ 2 / (6 * Real.log 2) > 3 / 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hmul : 3 / 2 * (6 * Real.log 2) < Real.pi ^ 2 := by nlinarith
    exact (lt_div_iff₀ (by positivity)).mpr hmul
  linarith

/-- Integrability boundary witness: while `Real.log` is `gaussMeasure`-integrable, the reciprocal
function `x ↦ x⁻¹` is not `gaussMeasure`-integrable. -/
theorem not_integrable_inv_gaussMeasure : ¬ Integrable (fun x : ℝ ↦ x⁻¹) gaussMeasure := by
  intro hint
  rw [gaussMeasure_def, genGaussMeasure_def, integrable_withDensity_iff
    ((measurable_genGaussDensity 1).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  have hint' : Integrable (fun x : ℝ ↦ x⁻¹ * genGaussDensity 1 x)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [ENNReal.toReal_ofReal (genGaussDensity_nonneg zero_lt_one hx.1)]
  have hinv_Icc : Integrable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hbdd : Integrable (fun x : ℝ ↦ (genGaussDensity 1 x)⁻¹ * (x⁻¹ * genGaussDensity 1 x))
        (volume.restrict (Icc (0 : ℝ) 1)) := by
      refine hint'.bdd_mul (c := 2 * Real.log 2)
        (measurable_genGaussDensity 1).inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (genGaussDensity_pos zero_lt_one hx.1)),
        genGaussDensity_eq, inv_inv]
      have hlog2 : 0 < Real.log (1 + 1 / (1 : ℝ)) := Real.log_pos (by norm_num)
      have h1x : 1 + x ≤ 2 := by linarith [hx.2]
      have hmul : Real.log (1 + 1 / (1 : ℝ)) * (1 + x) ≤ Real.log (1 + 1 / (1 : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left h1x hlog2.le
      refine hmul.trans_eq ?_
      norm_num [mul_comm]
    refine hbdd.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hpos := (genGaussDensity_pos zero_lt_one hx.1).ne'
    field_simp [hpos]
  have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (IntegrableOn.mono_set hinv_Icc Ioc_subset_Icc_self)
  have hiff := (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp hinv_int
  rcases hiff with h01 | hnot
  · norm_num at h01
  · exact hnot left_mem_uIcc

end Witnesses

end GenContFract
