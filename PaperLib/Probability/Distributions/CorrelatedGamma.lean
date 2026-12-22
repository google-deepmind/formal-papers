module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Gamma.Basic

import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Moments.Determinacy

/-!
# Multivariate Correlated Gamma Distribution

Beaulieu--Hemachandra (2011) generalized-correlation multivariate Gamma law constructed via a
hierarchical latent Gamma mixture (`t ~ gammaMeasure m 1` and conditionally independent
`bealieuGammaMixMeasure m (Ω l) (lam l) t` coordinates).

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, Su Pan, *Inverse Moment Matching Based
  Analysis of Cooperative HARQ-IR over Time-Correlated Nakagami Fading Channels*,
  arXiv:2209.10946 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### Private Algebraic, Series, and Integrability Helpers -/

private lemma one_sub_sq_pos_of_abs_lt_one {lam : ℝ} (hlam : |lam| < 1) : 0 < 1 - lam ^ 2 := by
  have : lam ^ 2 < 1 := by rw [← sq_abs lam]; nlinarith [abs_nonneg lam]
  linarith

private lemma two_mul_sqrt_mul_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * Real.sqrt (u * v) ≤ u + v := by
  have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, mul_assoc, ← Real.sqrt_mul hu] at hsq; linarith

private lemma two_mul_factorial_le (k : ℕ) : (2 * k).factorial ≤ 4 ^ k * (k.factorial) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, pow_succ']
      calc (2 * j + 2) * ((2 * j + 1) * (2 * j).factorial)
          ≤ 4 * (j + 1) ^ 2 * (4 ^ j * (j.factorial) ^ 2) := by
            rw [← mul_assoc]; exact Nat.mul_le_mul (by nlinarith) ih
        _ = 4 * 4 ^ j * ((j + 1) * j.factorial) ^ 2 := by ring

private lemma ascPochhammer_eval_pos_of_pos {m : ℝ} (hm : 0 < m) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval m := by
  induction k with
  | zero => simp
  | succ j ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ascPochhammer_eval_ge_min_pow_mul_factorial {m : ℝ} (hm : 0 < m) (k : ℕ) :
    (min 1 m) ^ k * (k.factorial : ℝ) ≤ (ascPochhammer ℝ k).eval m := by
  induction k with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_eval]
      have hstep : min 1 m * ((j : ℝ) + 1) ≤ m + (j : ℝ) := by
        rcases le_total m 1 with hm1 | hm1 <;>
          [rw [min_eq_right hm1]; rw [min_eq_left hm1]] <;> nlinarith
      calc (min 1 m ^ j * min 1 m) * (((j : ℝ) + 1) * (j.factorial : ℝ))
          = (min 1 m ^ j * (j.factorial : ℝ)) * (min 1 m * ((j : ℝ) + 1)) := by ring
        _ ≤ (ascPochhammer ℝ j).eval m * (m + (j : ℝ)) :=
            mul_le_mul ih hstep (by have := lt_min zero_lt_one hm; positivity)
              (ascPochhammer_eval_pos_of_pos hm j).le

private lemma hasSum_exp_div_factorial (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z

private lemma one_le_hypergeometric0F1_re_of_nonneg {m z : ℝ} (hm : 0 < m) (hz : 0 ≤ z) :
    1 ≤ (Complex.hypergeometric0F1 (m : ℂ) (z : ℂ)).re := by
  have hsum := Complex.hasSum_hypergeometric0F1_ofReal (fun _ ↦ by positivity) z
  rw [← hsum.tsum_eq]
  simpa using hsum.summable.le_tsum 0 fun k _ ↦ by
    have := ascPochhammer_eval_pos_of_pos hm k; positivity

private lemma hypergeometric0F1_re_le_exp_sqrt {m z : ℝ} (hm : 0 < m) (hz : 0 ≤ z) :
    (Complex.hypergeometric0F1 (m : ℂ) (z : ℂ)).re ≤
      Real.exp (2 * Real.sqrt (z / min 1 m)) := by
  have hsum := Complex.hasSum_hypergeometric0F1_ofReal (fun _ ↦ by positivity) z
  have hc : 0 < min 1 m := lt_min zero_lt_one hm
  let u : ℝ := 2 * Real.sqrt (z / min 1 m)
  have hu2 : u ^ 2 = 4 * (z / min 1 m) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hz hc.le)]; norm_num
  have hexp := hasSum_exp_div_factorial u
  have hbound : ∀ k : ℕ, z ^ k / ((ascPochhammer ℝ k).eval m * (k.factorial : ℝ)) ≤
      u ^ (2 * k) / ((2 * k).factorial : ℝ) := fun k ↦ by
    have hpoch := ascPochhammer_eval_ge_min_pow_mul_factorial hm k
    have h2f : ((2 * k).factorial : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by
      exact_mod_cast two_mul_factorial_le k
    rw [show u ^ (2 * k) = (4 : ℝ) ^ k * (z / min 1 m) ^ k by rw [pow_mul, hu2, mul_pow],
      div_le_div_iff₀ (mul_pos (ascPochhammer_eval_pos_of_pos hm k) (by positivity))
        (by positivity)]
    calc z ^ k * ((2 * k).factorial : ℝ)
        ≤ z ^ k * ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) := by gcongr
      _ = ((4 : ℝ) ^ k * (z / min 1 m) ^ k) * (min 1 m ^ k * (k.factorial : ℝ)) *
            (k.factorial : ℝ) := by rw [div_pow]; field_simp [hc.ne']
      _ ≤ ((4 : ℝ) ^ k * (z / min 1 m) ^ k) * (ascPochhammer ℝ k).eval m *
            (k.factorial : ℝ) := by gcongr
      _ = (4 : ℝ) ^ k * (z / min 1 m) ^ k *
            ((ascPochhammer ℝ k).eval m * (k.factorial : ℝ)) := by ring
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ Nat.mul_left_cancel two_pos h
  calc (Complex.hypergeometric0F1 (m : ℂ) (z : ℂ)).re
      = ∑' k : ℕ, z ^ k / ((ascPochhammer ℝ k).eval m * (k.factorial : ℝ)) := hsum.tsum_eq.symm
    _ ≤ ∑' k : ℕ, u ^ (2 * k) / ((2 * k).factorial : ℝ) :=
        hsum.summable.tsum_le_tsum hbound (hexp.summable.comp_injective hinj)
    _ ≤ Real.exp u := by
        rw [← hexp.tsum_eq]
        exact tsum_comp_le_tsum_of_inj hexp.summable (fun _ ↦ by positivity) hinj

private lemma hasSum_poisson_poly (z c₀ c₁ c₂ : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-z) * (z ^ k / (k.factorial : ℝ)) *
        (c₀ + c₁ * (k : ℝ) + c₂ * ((k : ℝ) * ((k : ℝ) - 1))))
      (c₀ + c₁ * z + c₂ * z ^ 2) := by
  have h1 : HasSum (fun k : ℕ ↦ (k : ℝ) * (z ^ k / (k.factorial : ℝ))) (z * Real.exp z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine ((hasSum_exp_div_factorial z).mul_left z).congr_fun fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]; field_simp
  have h2 : HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * (z ^ k / (k.factorial : ℝ)))
      (z ^ 2 * Real.exp z) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_sub,
      zero_mul, Nat.cast_one, sub_self, mul_zero, sub_zero]
    refine ((hasSum_exp_div_factorial z).mul_left (z ^ 2)).congr_fun fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_ofNat, show k + 2 = (k + 1) + 1 by rfl, Nat.factorial_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      pow_add]; field_simp; ring
  have hsum := ((((hasSum_exp_div_factorial z).mul_left (Real.exp (-z) * c₀)).add
    (h1.mul_left (Real.exp (-z) * c₁))).add (h2.mul_left (Real.exp (-z) * c₂))).congr_fun
    (g := fun k : ℕ ↦ Real.exp (-z) * (z ^ k / (k.factorial : ℝ)) *
      (c₀ + c₁ * (k : ℝ) + c₂ * ((k : ℝ) * ((k : ℝ) - 1)))) fun _ ↦ by ring
  convert hsum using 1
  rw [← mul_one (c₀ + c₁ * z + c₂ * z ^ 2),
    ← show Real.exp (-z) * Real.exp z = 1 by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
  ring

private lemma integrable_tsum_of_nonneg {μ : Measure ℝ} {F : ℕ → ℝ → ℝ}
    (hF_meas : Measurable (fun x ↦ ∑' k : ℕ, F k x)) (hF_nn : ∀ k x, 0 ≤ F k x)
    (hF_int : ∀ k, Integrable (F k) μ) (hF_sum : Summable (fun k : ℕ ↦ ∫ x, F k x ∂μ)) :
    Integrable (fun x ↦ ∑' k : ℕ, F k x) μ := by
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  have hlin : ∫⁻ x, ‖∑' k : ℕ, F k x‖ₑ ∂μ ≤ ∑' k : ℕ, ∫⁻ x, ‖F k x‖ₑ ∂μ :=
    (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
      (lintegral_tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm)
  have hnorm_eq : ∀ k, ∫⁻ x, ‖F k x‖ₑ ∂μ = ENNReal.ofReal (∫ x, F k x ∂μ) := fun k ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)]
    exact congrArg ENNReal.ofReal (integral_congr_ae (.of_forall fun x ↦
      Real.norm_of_nonneg (hF_nn k x)))
  simp_rw [hnorm_eq] at hlin
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hF_nn k)) hF_sum] at hlin
  exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top

/-! ### Section 1: Conditional Poisson--Gamma Mixture -/

/-- Conditional density of one coordinate in the Beaulieu--Hemachandra correlated Gamma model
given latent `t`. -/
def bealieuGammaMixPDFReal (m Ω lam t x : ℝ) : ℝ :=
  if 0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ t ∧ 0 ≤ x then
    let a := Ω * (1 - lam ^ 2) / m
    x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) *
      Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2))) *
      (Complex.hypergeometric0F1 (m : ℂ)
        (((x * lam ^ 2 * t / (a * (1 - lam ^ 2))) : ℝ) : ℂ)).re
  else 0

/-- Unfolding formula for `bealieuGammaMixPDFReal`. -/
theorem bealieuGammaMixPDFReal_def (m Ω lam t x : ℝ) :
    bealieuGammaMixPDFReal m Ω lam t x =
      if 0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ t ∧ 0 ≤ x then
        let a := Ω * (1 - lam ^ 2) / m
        x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) *
          Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2))) *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((x * lam ^ 2 * t / (a * (1 - lam ^ 2))) : ℝ) : ℂ)).re
      else 0 := (rfl)

/-- On the valid domain and `0 ≤ x`, `bealieuGammaMixPDFReal` takes its `₀F₁` formula. -/
theorem bealieuGammaMixPDFReal_of_pos {m Ω lam t x : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (hlam : |lam| < 1) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    bealieuGammaMixPDFReal m Ω lam t x =
      let a := Ω * (1 - lam ^ 2) / m
      x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) *
        Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2))) *
        (Complex.hypergeometric0F1 (m : ℂ)
          (((x * lam ^ 2 * t / (a * (1 - lam ^ 2))) : ℝ) : ℂ)).re := by
  rw [bealieuGammaMixPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hΩ, hlam, ht, hx⟩ h]

/-- For `x < 0`, `bealieuGammaMixPDFReal` vanishes. -/
@[simp, grind =]
theorem bealieuGammaMixPDFReal_of_neg {m Ω lam t x : ℝ} (hx : x < 0) :
    bealieuGammaMixPDFReal m Ω lam t x = 0 := by
  rw [bealieuGammaMixPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.2 (not_le.mpr hx)]

/-- `bealieuGammaMixPDFReal` is everywhere nonnegative. -/
theorem bealieuGammaMixPDFReal_nonneg (m Ω lam t x : ℝ) :
    0 ≤ bealieuGammaMixPDFReal m Ω lam t x := by
  rw [bealieuGammaMixPDFReal_def]; split_ifs with h
  · obtain ⟨hm, hΩ, hlam, ht, hx⟩ := h; have := one_sub_sq_pos_of_abs_lt_one hlam
    have ha : 0 < Ω * (1 - lam ^ 2) / m := by positivity
    have := zero_le_one.trans (one_le_hypergeometric0F1_re_of_nonneg hm
      (show 0 ≤ x * lam ^ 2 * t / (Ω * (1 - lam ^ 2) / m * (1 - lam ^ 2)) by positivity))
    positivity
  · exact le_rfl

/-- At valid parameters and `0 < x`, `bealieuGammaMixPDFReal` is strictly positive. -/
theorem bealieuGammaMixPDFReal_pos_of_pos {m Ω lam t x : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (hlam : |lam| < 1) (ht : 0 ≤ t) (hx : 0 < x) :
    0 < bealieuGammaMixPDFReal m Ω lam t x := by
  rw [bealieuGammaMixPDFReal_of_pos hm hΩ hlam ht hx.le]; have := one_sub_sq_pos_of_abs_lt_one hlam
  have ha : 0 < Ω * (1 - lam ^ 2) / m := by positivity
  have := lt_of_lt_of_le zero_lt_one (one_le_hypergeometric0F1_re_of_nonneg hm
    (show 0 ≤ x * lam ^ 2 * t / (Ω * (1 - lam ^ 2) / m * (1 - lam ^ 2)) by positivity))
  have := Real.Gamma_pos_of_pos hm; positivity

/-- The conditional mixture density is jointly Borel measurable in `(t, x)`. -/
@[fun_prop]
theorem measurable_uncurry_bealieuGammaMixPDFReal (m Ω lam : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ bealieuGammaMixPDFReal m Ω lam p.1 p.2 := by
  simp_rw [bealieuGammaMixPDFReal_def]
  by_cases hvalid : 0 < m ∧ 0 < Ω ∧ |lam| < 1
  · have hcond : MeasurableSet {p : ℝ × ℝ |
        0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} := by
      rw [show {p : ℝ × ℝ | 0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} =
          {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} by ext p; simp [hvalid]]
      exact (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
    have hcont : Continuous (Complex.hypergeometric0F1 (m : ℂ)) :=
      (Complex.analyticOnNhd_hypergeometric0F1 (fun _ ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
        have := hvalid.1; positivity)).continuousOn.comp_continuous continuous_id fun _ ↦ mem_univ _
    exact Measurable.ite hcond ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        p.2 ^ (m - 1) / (Real.Gamma m * (Ω * (1 - lam ^ 2) / m) ^ m) *
          Real.exp (-(p.2 / (Ω * (1 - lam ^ 2) / m))) *
          Real.exp (-(lam ^ 2 * p.1 / (1 - lam ^ 2)))).mul
      (Complex.continuous_re.measurable.comp
        (hcont.measurable.comp (Complex.continuous_ofReal.measurable.comp (by fun_prop)))))
      measurable_const
  · convert measurable_const (a := (0 : ℝ)) using 2 with p
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hvalid

/-- The conditional mixture density is Borel measurable in `x`. -/
@[fun_prop]
theorem measurable_bealieuGammaMixPDFReal (m Ω lam t : ℝ) :
    Measurable (bealieuGammaMixPDFReal m Ω lam t) :=
  (measurable_uncurry_bealieuGammaMixPDFReal m Ω lam).comp (measurable_const.prodMk measurable_id)

private lemma bealieuGammaMixPDFReal_le_exp_mul {m Ω lam t x ε : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t) (hx : 0 ≤ x) (hε : 0 < ε) :
    let a := Ω * (1 - lam ^ 2) / m
    let c := x * lam ^ 2 / (a * (1 - lam ^ 2) * min 1 m)
    bealieuGammaMixPDFReal m Ω lam t x ≤
      x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) * Real.exp (c / ε) *
        Real.exp (ε * t) := by
  intro a c
  have h1 := one_sub_sq_pos_of_abs_lt_one hlam
  have ha : 0 < a := by positivity
  have hc : 0 < min 1 m := lt_min zero_lt_one hm
  have hΓ := Real.Gamma_pos_of_pos hm
  rw [bealieuGammaMixPDFReal_of_pos hm hΩ hlam ht hx]
  have hhg : (Complex.hypergeometric0F1 (m : ℂ)
      (((x * lam ^ 2 * t / (a * (1 - lam ^ 2))) : ℝ) : ℂ)).re ≤ Real.exp (ε * t + c / ε) :=
    (hypergeometric0F1_re_le_exp_sqrt hm (by positivity)).trans (Real.exp_le_exp.mpr (by
      rw [div_div, show x * lam ^ 2 * t / (a * (1 - lam ^ 2) * min 1 m) = (ε * t) * (c / ε) by
        simp only [c]; field_simp [hε.ne']]
      exact two_mul_sqrt_mul_le (by positivity) (by positivity)))
  have hbase : 0 ≤ x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) := by positivity
  have hle1 : x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) *
      Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2))) ≤
      x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) * 1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)) hbase
  calc x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) *
        Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2))) *
        (Complex.hypergeometric0F1 (m : ℂ)
          (((x * lam ^ 2 * t / (a * (1 - lam ^ 2))) : ℝ) : ℂ)).re
      ≤ x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) * 1 *
          Real.exp (ε * t + c / ε) :=
        mul_le_mul hle1 hhg
          (zero_le_one.trans (one_le_hypergeometric0F1_re_of_nonneg hm (by positivity)))
          (by positivity)
    _ = x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) * Real.exp (c / ε) *
          Real.exp (ε * t) := by rw [mul_one, Real.exp_add]; ring

private lemma hasSum_poisson_mul_gammaPDFReal {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t) (x : ℝ) :
    HasSum (fun k : ℕ ↦ ((lam ^ 2 / (1 - lam ^ 2) * t) ^ k / (k.factorial : ℝ)) *
        gammaPDFReal (m + k) (m / (Ω * (1 - lam ^ 2))) x)
      (Real.exp (lam ^ 2 / (1 - lam ^ 2) * t) * bealieuGammaMixPDFReal m Ω lam t x) := by
  have h1 := one_sub_sq_pos_of_abs_lt_one hlam
  set a : ℝ := Ω * (1 - lam ^ 2) / m; set r : ℝ := m / (Ω * (1 - lam ^ 2))
  set μ : ℝ := lam ^ 2 / (1 - lam ^ 2)
  have ha : 0 < a := by positivity
  have hr : 0 < r := by positivity
  have har : r = a⁻¹ := by simp [a, r]
  have hexp_c : Real.exp (μ * t) * Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2))) = 1 := by
    rw [show lam ^ 2 * t / (1 - lam ^ 2) = μ * t by simp [μ]; ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [bealieuGammaMixPDFReal_of_neg hx, mul_zero]
    exact hasSum_zero.congr_fun fun k ↦ by
      rw [gammaPDFReal, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)), mul_zero]
  · rw [bealieuGammaMixPDFReal_of_pos hm hΩ hlam ht le_rfl]
    simp only [zero_mul, zero_div, Complex.ofReal_zero, Complex.hypergeometric0F1_zero_right,
      Complex.one_re, mul_one, neg_zero, Real.exp_zero]
    rw [show Real.exp (μ * t) * (0 ^ (m - 1) / (Real.Gamma m * a ^ m) *
        Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2)))) = 0 ^ (m - 1) / (Real.Gamma m * a ^ m) *
          (Real.exp (μ * t) * Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2)))) by ring, hexp_c, mul_one]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [sub_self, Real.rpow_zero, Real.Gamma_one, one_mul, Real.rpow_one, one_div, ← har]
      have hhs : HasSum (fun k : ℕ ↦ (μ * t) ^ k / (k.factorial : ℝ) * gammaPDFReal (1 + k) r 0)
          ((μ * t) ^ 0 / ((0 : ℕ).factorial : ℝ) * gammaPDFReal (1 + (0 : ℕ)) r 0) :=
        hasSum_single 0 fun k hk ↦ by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          rw [TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl,
            Real.zero_rpow (show (1 : ℝ) + ((j + 1 : ℕ) : ℝ) - 1 ≠ 0 by push_cast; linarith)]; ring
      simpa [TauCeti.Probability.gammaPDFReal_of_nonneg] using hhs
    · have hm1_ne : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
      rw [Real.zero_rpow hm1_ne, zero_div]
      refine hasSum_zero.congr_fun fun k ↦ ?_
      cases k with
      | zero => simp [Real.zero_rpow hm1_ne]
      | succ j =>
          rw [TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl,
            Real.zero_rpow (show m + ((j + 1 : ℕ) : ℝ) - 1 ≠ 0 by push_cast; linarith)]; ring
  · rw [bealieuGammaMixPDFReal_of_pos hm hΩ hlam ht hx.le]
    set z : ℝ := x * lam ^ 2 * t / (a * (1 - lam ^ 2))
    have hz_eq : z = r * x * (μ * t) := by
      simp only [z, r, a, μ]; field_simp [hm.ne', hΩ.ne', h1.ne']
    have hpre : r ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-(r * x)) =
        x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) := by
      rw [har, Real.inv_rpow ha.le, inv_mul_eq_div]; ring
    rw [show Real.exp (μ * t) * (x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)) *
          Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2))) *
          (Complex.hypergeometric0F1 (m : ℂ) (z : ℂ)).re) =
        (x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a))) *
          (Real.exp (μ * t) * Real.exp (-(lam ^ 2 * t / (1 - lam ^ 2)))) *
          (Complex.hypergeometric0F1 (m : ℂ) (z : ℂ)).re by ring, hexp_c, mul_one]
    refine ((Complex.hasSum_hypergeometric0F1_ofReal (fun _ ↦ by positivity) z).mul_left
      (x ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x / a)))).congr_fun fun k ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
      show Real.Gamma (m + k) = (ascPochhammer ℝ k).eval m * Real.Gamma m from
        (div_eq_iff (Real.Gamma_pos_of_pos hm).ne').mp
          (Real.Gamma_add_nat_div_Gamma_eq (n := k) m fun j _ ↦ by linarith),
      show r ^ (m + (k : ℝ)) = r ^ m * r ^ k by rw [Real.rpow_add hr, Real.rpow_natCast],
      show x ^ (m + (k : ℝ) - 1) = x ^ (m - 1) * x ^ k by
        rw [show m + (k : ℝ) - 1 = (m - 1) + (k : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast],
      ← hpre, hz_eq, mul_pow, mul_pow, mul_pow]
    have hp := (ascPochhammer_eval_pos_of_pos hm k).ne'
    have hΓ := (Real.Gamma_pos_of_pos hm).ne'
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hp, hΓ, hf]; rw [mul_pow]

/-- **Poisson--Gamma mixture expansion** of `bealieuGammaMixPDFReal`. -/
theorem bealieuGammaMixPDFReal_eq_tsum_gammaPDFReal {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t) (x : ℝ) :
    bealieuGammaMixPDFReal m Ω lam t x =
      Real.exp (-(lam ^ 2 / (1 - lam ^ 2) * t)) *
        ∑' k : ℕ, ((lam ^ 2 / (1 - lam ^ 2) * t) ^ k / (k.factorial : ℝ)) *
          gammaPDFReal (m + k) (m / (Ω * (1 - lam ^ 2))) x := by
  rw [(hasSum_poisson_mul_gammaPDFReal hm hΩ hlam ht x).tsum_eq, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- At `lam = 0`, `bealieuGammaMixPDFReal m Ω 0 t` reduces to `gammaPDFReal m (m / Ω)`. -/
theorem bealieuGammaMixPDFReal_zero_lam {m Ω t : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (ht : 0 ≤ t)
    (x : ℝ) : bealieuGammaMixPDFReal m Ω 0 t x = gammaPDFReal m (m / Ω) x := by
  rw [bealieuGammaMixPDFReal_eq_tsum_gammaPDFReal hm hΩ (by norm_num) ht x]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one, zero_mul,
    neg_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0] <;> simp +contextual [zero_pow]

/-- The conditional Poisson--Gamma mixture measure on `ℝ` given `t`. -/
def bealieuGammaMixMeasure (m Ω lam t : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (bealieuGammaMixPDFReal m Ω lam t x)

/-- Unfolding formula for `bealieuGammaMixMeasure`. -/
theorem bealieuGammaMixMeasure_def (m Ω lam t : ℝ) :
    bealieuGammaMixMeasure m Ω lam t =
      volume.withDensity fun x ↦ ENNReal.ofReal (bealieuGammaMixPDFReal m Ω lam t x) := (rfl)

/-- Outside the valid parameter domain, `bealieuGammaMixMeasure` is the zero measure. -/
theorem bealieuGammaMixMeasure_of_not_valid {m Ω lam t : ℝ}
    (h : ¬ (0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ t)) : bealieuGammaMixMeasure m Ω lam t = 0 := by
  rw [bealieuGammaMixMeasure_def,
    show (fun x ↦ ENNReal.ofReal (bealieuGammaMixPDFReal m Ω lam t x)) = 0 by
      ext x; rw [bealieuGammaMixPDFReal_def, ite_eq_right_iff.mpr fun hx ↦
        absurd ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩ h, ENNReal.ofReal_zero, Pi.zero_apply],
    withDensity_zero]

/-- `bealieuGammaMixMeasure` is always sigma-finite. -/
instance sigmaFinite_bealieuGammaMixMeasure (m Ω lam t : ℝ) :
    SigmaFinite (bealieuGammaMixMeasure m Ω lam t) := by
  rw [bealieuGammaMixMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Every `bealieuGammaMixMeasure` is concentrated on `(0, ∞)`. -/
theorem ae_pos_bealieuGammaMixMeasure (m Ω lam t : ℝ) :
    ∀ᵐ x ∂bealieuGammaMixMeasure m Ω lam t, 0 < x := by
  rw [bealieuGammaMixMeasure_def, ae_withDensity_iff
    (measurable_bealieuGammaMixPDFReal m Ω lam t).ennreal_ofReal]
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx hpdf
  by_contra hnpos
  rw [bealieuGammaMixPDFReal_of_neg (lt_of_le_of_ne (le_of_not_gt hnpos) hx),
    ENNReal.ofReal_zero] at hpdf; exact hpdf rfl

/-- On the valid domain, `bealieuGammaMixMeasure m Ω lam t` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bealieuGammaMixMeasure {m Ω lam t : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (hlam : |lam| < 1) (ht : 0 ≤ t) :
    IsProbabilityMeasure (bealieuGammaMixMeasure m Ω lam t) := by
  refine ⟨?_⟩
  rw [bealieuGammaMixMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := one_sub_sq_pos_of_abs_lt_one hlam
  set r : ℝ := m / (Ω * (1 - lam ^ 2)); set μ : ℝ := lam ^ 2 / (1 - lam ^ 2)
  have hr : 0 < r := by positivity
  have h_eq : ∀ x : ℝ, ENNReal.ofReal (bealieuGammaMixPDFReal m Ω lam t x) =
      ENNReal.ofReal (Real.exp (-(μ * t))) *
        ∑' k : ℕ, ENNReal.ofReal ((μ * t) ^ k / (k.factorial : ℝ)) * gammaPDF (m + k) r x :=
    fun x ↦ by
      rw [bealieuGammaMixPDFReal_eq_tsum_gammaPDFReal hm hΩ hlam ht x,
        ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by positivity)
          (gammaPDFReal_nonneg (by positivity) hr x))
          (hasSum_poisson_mul_gammaPDFReal hm hΩ hlam ht x).summable]
      congr 1; exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_mul (by positivity), gammaPDF]
  have hterm_eq : ∀ k : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal ((μ * t) ^ k / (k.factorial : ℝ)) * gammaPDF (m + k) r x =
        ENNReal.ofReal ((μ * t) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF (m + k) r),
      lintegral_gammaPDF_eq_one (by positivity) hr, mul_one]
  simp_rw [h_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum (f := fun (k : ℕ) (x : ℝ) ↦
      ENNReal.ofReal ((μ * t) ^ k / (k.factorial : ℝ)) * gammaPDF (m + k) r x) fun k ↦
      (measurable_const.mul (TauCeti.Probability.measurable_gammaPDF (m + k) r)).aemeasurable]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (hasSum_exp_div_factorial (μ * t)).summable,
    (hasSum_exp_div_factorial (μ * t)).tsum_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- `bealieuGammaMixMeasure m Ω lam t` is a probability measure iff
`0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ t`. -/
@[simp]
theorem isProbabilityMeasure_bealieuGammaMixMeasure_iff {m Ω lam t : ℝ} :
    IsProbabilityMeasure (bealieuGammaMixMeasure m Ω lam t) ↔
      0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ t :=
  ⟨fun hp ↦ by
      by_contra h; rw [bealieuGammaMixMeasure_of_not_valid h] at hp
      exact not_isProbabilityMeasure_zero hp,
    fun ⟨hm, hΩ, hlam, ht⟩ ↦ isProbabilityMeasure_bealieuGammaMixMeasure hm hΩ hlam ht⟩

/-- Every `bealieuGammaMixMeasure` is a finite measure. -/
instance isFiniteMeasure_bealieuGammaMixMeasure (m Ω lam t : ℝ) :
    IsFiniteMeasure (bealieuGammaMixMeasure m Ω lam t) := by
  by_cases h : 0 < m ∧ 0 < Ω ∧ |lam| < 1 ∧ 0 ≤ t
  · have _ := isProbabilityMeasure_bealieuGammaMixMeasure h.1 h.2.1 h.2.2.1 h.2.2.2; infer_instance
  · rw [bealieuGammaMixMeasure_of_not_valid h]; infer_instance

private lemma bealieuGammaMix_integrable_and_integral {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : ∀ k : ℕ, Integrable f (gammaMeasure (m + k) (m / (Ω * (1 - lam ^ 2)))))
    (hf_fnn : ∀ k : ℕ, ∀ x, 0 ≤ gammaPDFReal (m + k) (m / (Ω * (1 - lam ^ 2))) x * f x)
    (hf_sum : Summable fun k : ℕ ↦
      Real.exp (-(lam ^ 2 / (1 - lam ^ 2) * t)) *
        ((lam ^ 2 / (1 - lam ^ 2) * t) ^ k / (k.factorial : ℝ)) *
        ∫ x, f x ∂gammaMeasure (m + k) (m / (Ω * (1 - lam ^ 2)))) :
    Integrable f (bealieuGammaMixMeasure m Ω lam t) ∧
      ∫ x, f x ∂bealieuGammaMixMeasure m Ω lam t =
        ∑' k : ℕ, Real.exp (-(lam ^ 2 / (1 - lam ^ 2) * t)) *
          ((lam ^ 2 / (1 - lam ^ 2) * t) ^ k / (k.factorial : ℝ)) *
          ∫ x, f x ∂gammaMeasure (m + k) (m / (Ω * (1 - lam ^ 2))) := by
  have := one_sub_sq_pos_of_abs_lt_one hlam
  set r : ℝ := m / (Ω * (1 - lam ^ 2)); set μ : ℝ := lam ^ 2 / (1 - lam ^ 2)
  have hr : 0 < r := by positivity
  let F : ℕ → ℝ → ℝ := fun k x ↦
    Real.exp (-(μ * t)) * ((μ * t) ^ k / (k.factorial : ℝ)) * (gammaPDFReal (m + k) r x * f x)
  have hF_nn : ∀ k x, 0 ≤ F k x := fun k x ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (hf_fnn k x)
  have hF_int : ∀ k, Integrable (F k) volume := fun k ↦ by
    simpa only [F, smul_eq_mul] using ((TauCeti.Probability.integrable_gammaMeasure_iff
      (by positivity) hr).mp (hf_int k)).const_mul _
  have hF_eval : ∀ k, ∫ x, F k x = Real.exp (-(μ * t)) * ((μ * t) ^ k / (k.factorial : ℝ)) *
      ∫ x, f x ∂gammaMeasure (m + k) r := fun k ↦ by
    rw [TauCeti.Probability.integral_gammaMeasure_eq (by positivity) hr f, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp only [F, smul_eq_mul])
  have hF_sum : Summable fun k : ℕ ↦ ∫ x, F k x := by simp_rw [hF_eval]; exact hf_sum
  have htsum_eq : ∀ x : ℝ, bealieuGammaMixPDFReal m Ω lam t x * f x = ∑' k : ℕ, F k x := fun x ↦ by
    rw [bealieuGammaMixPDFReal_eq_tsum_gammaPDFReal hm hΩ hlam ht x, mul_assoc, mul_comm _ (f x),
      ← mul_assoc, ← tsum_mul_left]; exact tsum_congr fun k ↦ by simp only [F]; ring
  have hprod_int : Integrable (fun x : ℝ ↦ bealieuGammaMixPDFReal m Ω lam t x * f x) volume := by
    simp_rw [htsum_eq]
    exact integrable_tsum_of_nonneg (by
      convert (measurable_bealieuGammaMixPDFReal m Ω lam t).mul hf_meas using 1
      ext x; exact (htsum_eq x).symm) hF_nn hF_int hF_sum
  refine ⟨?_, ?_⟩
  · rw [bealieuGammaMixMeasure_def, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_bealieuGammaMixPDFReal m Ω lam t).aemeasurable
      (.of_forall (bealieuGammaMixPDFReal_nonneg m Ω lam t))]
    simpa only [smul_eq_mul] using hprod_int
  · rw [bealieuGammaMixMeasure_def, TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_bealieuGammaMixPDFReal m Ω lam t).aemeasurable
      (.of_forall (bealieuGammaMixPDFReal_nonneg m Ω lam t))]
    simp_rw [smul_eq_mul, htsum_eq, ← hF_eval]
    exact (integral_tsum_of_summable_integral_norm hF_int (hF_sum.congr fun k ↦
      integral_congr_ae (.of_forall fun x ↦ (Real.norm_of_nonneg (hF_nn k x)).symm))).symm

private lemma bealieuGammaMix_laplace_aux {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t)
    {s : ℝ} (hs : -(m / (Ω * (1 - lam ^ 2))) < s) :
    Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) (bealieuGammaMixMeasure m Ω lam t) ∧
      ∫ x : ℝ, Real.exp (-(s * x)) ∂bealieuGammaMixMeasure m Ω lam t =
        (1 + s * (Ω * (1 - lam ^ 2) / m)) ^ (-m) *
          Real.exp (-(s * Ω * lam ^ 2 * t / (m + s * Ω * (1 - lam ^ 2)))) := by
  have h1 := one_sub_sq_pos_of_abs_lt_one hlam
  set a : ℝ := Ω * (1 - lam ^ 2) / m; set r : ℝ := m / (Ω * (1 - lam ^ 2))
  set μ : ℝ := lam ^ 2 / (1 - lam ^ 2)
  have ha : 0 < a := by positivity
  have hr : 0 < r := by positivity
  have hmk : ∀ k : ℕ, 0 < m + (k : ℝ) := fun k ↦ by positivity
  have hsa : 0 < 1 + s * a := by
    have har : r = a⁻¹ := by simp [a, r]
    nlinarith [mul_inv_cancel₀ ha.ne', har ▸ hs]
  have hmgf_eq : ∀ k : ℕ, ∫ x, Real.exp (-(s * x)) ∂gammaMeasure (m + k) r =
      (1 + s * a) ^ (-m) * ((1 + s * a)⁻¹) ^ k := fun k ↦ by
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (hmk k) hr (t := -s) (by linarith)
    rw [mgf] at hmgf; simp only [id_eq, neg_mul] at hmgf
    rw [hmgf, show 1 - -s / r = 1 + s * a by
        simp only [r, a]; field_simp [hm.ne', hΩ.ne', h1.ne']; ring,
      neg_add_rev, Real.rpow_add hsa, Real.rpow_neg hsa.le, Real.rpow_natCast, ← inv_pow]; ring
  have hterm : ∀ k : ℕ, Real.exp (-(μ * t)) * ((μ * t) ^ k / (k.factorial : ℝ)) *
      ∫ x, Real.exp (-(s * x)) ∂gammaMeasure (m + k) r =
      (Real.exp (-(μ * t)) * (1 + s * a) ^ (-m)) *
        ((μ * t * (1 + s * a)⁻¹) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [hmgf_eq k, mul_pow]; ring
  have hint_k : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) (gammaMeasure (m + k) r) := fun k ↦ by
    simpa only [neg_mul] using
      TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (hmk k) hr (t := -s) (by linarith)
  have hbase := bealieuGammaMix_integrable_and_integral hm hΩ hlam ht (by fun_prop) hint_k
    (fun k x ↦ mul_nonneg (gammaPDFReal_nonneg (hmk k) hr x) (Real.exp_pos _).le)
    ((((hasSum_exp_div_factorial (μ * t * (1 + s * a)⁻¹)).summable).mul_left
      (Real.exp (-(μ * t)) * (1 + s * a) ^ (-m))).congr fun k ↦ (hterm k).symm)
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  rw [tsum_congr hterm, tsum_mul_left, (hasSum_exp_div_factorial _).tsum_eq,
    show Real.exp (-(μ * t)) * (1 + s * a) ^ (-m) * Real.exp (μ * t * (1 + s * a)⁻¹) =
      (1 + s * a) ^ (-m) * (Real.exp (-(μ * t)) * Real.exp (μ * t * (1 + s * a)⁻¹)) by ring,
    ← Real.exp_add]
  congr 2
  set D : ℝ := m + s * Ω * (1 - lam ^ 2)
  have hD : D ≠ 0 := by
    rw [show D = m * (1 + s * a) by simp [D, a]; field_simp]; exact (mul_pos hm hsa).ne'
  rw [show 1 + s * a = D / m by simp only [D, a]; field_simp [hm.ne'], inv_div]
  simp only [μ]; field_simp [h1.ne', hD]; simp only [D]; ring

/-- For `-(m / (Ω * (1 - lam ^ 2))) < s`, `x ↦ exp (-(s * x))` is integrable against
`bealieuGammaMixMeasure m Ω lam t`. -/
theorem integrable_exp_neg_mul_bealieuGammaMixMeasure {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t)
    {s : ℝ} (hs : -(m / (Ω * (1 - lam ^ 2))) < s) :
    Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) (bealieuGammaMixMeasure m Ω lam t) :=
  (bealieuGammaMix_laplace_aux hm hΩ hlam ht hs).1

/-- **Laplace transform of `bealieuGammaMixMeasure`**. -/
theorem laplace_bealieuGammaMixMeasure {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t)
    {s : ℝ} (hs : -(m / (Ω * (1 - lam ^ 2))) < s) :
    ∫ x : ℝ, Real.exp (-(s * x)) ∂bealieuGammaMixMeasure m Ω lam t =
      (1 + s * (Ω * (1 - lam ^ 2) / m)) ^ (-m) *
        Real.exp (-(s * Ω * lam ^ 2 * t / (m + s * Ω * (1 - lam ^ 2)))) :=
  (bealieuGammaMix_laplace_aux hm hΩ hlam ht hs).2

private lemma integral_exp_mul_bealieuGammaMixMeasure {m Ω lam t τ : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t) (hτ : τ < m / Ω) :
    ∫ y : ℝ, Real.exp (τ * y) ∂bealieuGammaMixMeasure m Ω lam t =
      (1 - τ * (Ω * (1 - lam ^ 2) / m)) ^ (-m) *
        Real.exp (τ * Ω * lam ^ 2 / (m - τ * Ω * (1 - lam ^ 2)) * t) := by
  have h1 := one_sub_sq_pos_of_abs_lt_one hlam
  have hτ_neg : -(m / (Ω * (1 - lam ^ 2))) < -τ := by
    have hle : m / Ω ≤ m / (Ω * (1 - lam ^ 2)) := div_le_div_of_nonneg_left hm.le
      (mul_pos hΩ h1) (mul_le_of_le_one_right hΩ.le (by nlinarith [sq_nonneg lam]))
    linarith
  rw [show (fun y : ℝ ↦ Real.exp (τ * y)) = fun y ↦ Real.exp (-((-τ) * y)) by ext y; ring_nf,
    laplace_bealieuGammaMixMeasure hm hΩ hlam ht hτ_neg]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- Every natural power `x ↦ x ^ k` is integrable under `bealieuGammaMixMeasure`. -/
theorem integrable_pow_bealieuGammaMixMeasure {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (bealieuGammaMixMeasure m Ω lam t) := by
  have := one_sub_sq_pos_of_abs_lt_one hlam
  set r : ℝ := m / (Ω * (1 - lam ^ 2)); have hr : 0 < r := by positivity
  refine integrable_pow_of_integrable_exp_mul (t := r / 2) (by positivity)
    ((integrable_exp_neg_mul_bealieuGammaMixMeasure hm hΩ hlam ht (s := -(r / 2))
      (by linarith)).congr (.of_forall fun _ ↦ by ring_nf))
    ((integrable_exp_neg_mul_bealieuGammaMixMeasure hm hΩ hlam ht (s := r / 2)
      (by linarith)).congr (.of_forall fun _ ↦ by ring_nf)) k

/-- Mean of `bealieuGammaMixMeasure m Ω lam t`. -/
@[simp]
theorem integral_id_bealieuGammaMixMeasure {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t) :
    ∫ x : ℝ, x ∂bealieuGammaMixMeasure m Ω lam t =
      Ω * (1 - lam ^ 2) + Ω * lam ^ 2 * t / m := by
  have h1 := one_sub_sq_pos_of_abs_lt_one hlam
  set a : ℝ := Ω * (1 - lam ^ 2) / m; set r : ℝ := m / (Ω * (1 - lam ^ 2))
  set μ : ℝ := lam ^ 2 / (1 - lam ^ 2); have hr : 0 < r := by positivity
  have hmk : ∀ k : ℕ, 0 < m + (k : ℝ) := fun k ↦ by positivity
  have hm_eq : ∀ k : ℕ, ∫ x : ℝ, x ∂gammaMeasure (m + k) r = a * (m + k) := fun k ↦ by
    rw [TauCeti.Probability.integral_id_gammaMeasure (hmk k) hr]; simp [a, r]; field_simp
  have hpoly := (hasSum_poisson_poly (μ * t) (a * m) a 0).congr_fun
    (g := fun k : ℕ ↦ Real.exp (-(μ * t)) * ((μ * t) ^ k / (k.factorial : ℝ)) *
      ∫ x, x ∂gammaMeasure (m + k) r) fun k ↦ by rw [hm_eq]; ring
  rw [(bealieuGammaMix_integrable_and_integral hm hΩ hlam ht (f := fun x : ℝ ↦ x) measurable_id
    (fun k ↦ by simpa using TauCeti.Probability.integrable_pow_gammaMeasure (hmk k) hr 1)
    (fun k x ↦ by
      by_cases hx : 0 ≤ x
      · exact mul_nonneg (gammaPDFReal_nonneg (hmk k) hr x) hx
      · rw [gammaPDFReal, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul])
    hpoly.summable).2, hpoly.tsum_eq]
  simp only [a, μ, zero_mul, add_zero]; field_simp [hm.ne', h1.ne']

/-- Second raw moment of `bealieuGammaMixMeasure m Ω lam t`. -/
@[simp]
theorem integral_sq_bealieuGammaMixMeasure {m Ω lam t : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) (ht : 0 ≤ t) :
    ∫ x : ℝ, x ^ 2 ∂bealieuGammaMixMeasure m Ω lam t =
      (Ω * (1 - lam ^ 2) / m) ^ 2 *
        ((m + lam ^ 2 / (1 - lam ^ 2) * t) ^ 2 + m + 2 * (lam ^ 2 / (1 - lam ^ 2) * t)) := by
  have := one_sub_sq_pos_of_abs_lt_one hlam
  set a : ℝ := Ω * (1 - lam ^ 2) / m; set r : ℝ := m / (Ω * (1 - lam ^ 2))
  set μ : ℝ := lam ^ 2 / (1 - lam ^ 2); have hr : 0 < r := by positivity
  have hmk : ∀ k : ℕ, 0 < m + (k : ℝ) := fun k ↦ by positivity
  have hm_eq : ∀ k : ℕ, ∫ x : ℝ, x ^ 2 ∂gammaMeasure (m + k) r =
      a ^ 2 * ((m + k) * (m + k + 1)) := fun k ↦ by
    rw [TauCeti.Probability.integral_sq_gammaMeasure (hmk k) hr]; simp only [a, r]; field_simp
  have hpoly := (hasSum_poisson_poly (μ * t) (a ^ 2 * (m * (m + 1))) (a ^ 2 * (2 * (m + 1)))
    (a ^ 2)).congr_fun
    (g := fun k : ℕ ↦ Real.exp (-(μ * t)) * ((μ * t) ^ k / (k.factorial : ℝ)) *
      ∫ x, x ^ 2 ∂gammaMeasure (m + k) r) fun k ↦ by rw [hm_eq]; ring
  rw [(bealieuGammaMix_integrable_and_integral hm hΩ hlam ht (by fun_prop)
    (fun k ↦ TauCeti.Probability.integrable_pow_gammaMeasure (hmk k) hr 2)
    (fun k x ↦ mul_nonneg (gammaPDFReal_nonneg (hmk k) hr x) (sq_nonneg x))
    hpoly.summable).2, hpoly.tsum_eq]; ring

/-! ### Section 2: Multivariate Correlated Gamma Density and Measure -/

private lemma integrableOn_bealieuGamma_integrand {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (x : Fin n → ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ gammaPDFReal m 1 t * ∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l))
      (Ioi 0) := by
  by_cases hx : ∀ l, 0 ≤ x l
  · let ε : ℝ := (2 * ((n : ℝ) + 1))⁻¹
    have hε : 0 < ε := by positivity
    have hc : 0 < min 1 m := lt_min zero_lt_one hm
    let pre : Fin n → ℝ := fun l ↦
      let a := Ω l * (1 - lam l ^ 2) / m
      let c := x l * lam l ^ 2 / (a * (1 - lam l ^ 2) * min 1 m)
      x l ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(x l / a)) * Real.exp (c / ε)
    have hpre_nn : ∀ l, 0 ≤ pre l := fun l ↦ by
      have := one_sub_sq_pos_of_abs_lt_one (hlam l); have := hΩ l; have := hx l
      have := Real.Gamma_pos_of_pos hm; positivity
    let C : ℝ := (∏ l, pre l) / Real.Gamma m
    have hC_nn : 0 ≤ C :=
      div_nonneg (Finset.prod_nonneg fun l _ ↦ hpre_nn l) (Real.Gamma_pos_of_pos hm).le
    have hker : IntegrableOn (fun t : ℝ ↦ t ^ (m - 1) * Real.exp (-(1 / 2 * t))) (Ioi 0) := by
      simpa only [Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := (1 : ℝ)) (s := m - 1) (b := 1 / 2) (by linarith) one_pos (by norm_num)
    refine Integrable.mono' (hker.const_mul C)
      (((measurable_gammaPDFReal m 1).mul (Finset.measurable_prod Finset.univ fun l _ ↦
        (measurable_uncurry_bealieuGammaMixPDFReal m (Ω l) (lam l)).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hγ_nn : 0 ≤ gammaPDFReal m 1 t := gammaPDFReal_nonneg hm one_pos t
    rw [Real.norm_of_nonneg (mul_nonneg hγ_nn (Finset.prod_nonneg fun l _ ↦
      bealieuGammaMixPDFReal_nonneg m (Ω l) (lam l) t (x l)))]
    have hprod_le : ∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l) ≤
        (∏ l, pre l) * Real.exp ((n : ℝ) * ε * t) :=
      (Finset.prod_le_prod₀ (fun l _ ↦ bealieuGammaMixPDFReal_nonneg _ _ _ _ _)
        (fun l _ ↦ bealieuGammaMixPDFReal_le_exp_mul hm (hΩ l) (hlam l) ht.le (hx l) hε)).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← exp_natCast_mul]
            congr 2; ring)
    have hne : (n : ℝ) * ε ≤ 1 / 2 := by
      simp only [ε]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    have hγ_eq : gammaPDFReal m 1 t = (Real.Gamma m)⁻¹ * t ^ (m - 1) * Real.exp (-t) := by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le, Real.one_rpow, one_div, one_mul]
    calc gammaPDFReal m 1 t * ∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l)
        ≤ gammaPDFReal m 1 t * ((∏ l, pre l) * Real.exp ((n : ℝ) * ε * t)) :=
          mul_le_mul_of_nonneg_left hprod_le hγ_nn
      _ = C * (t ^ (m - 1) * Real.exp (-t + (n : ℝ) * ε * t)) := by
          rw [hγ_eq, Real.exp_add]; simp only [C]; ring
      _ ≤ C * (t ^ (m - 1) * Real.exp (-(1 / 2 * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (Real.rpow_nonneg ht.le _)) hC_nn
  · obtain ⟨l₀, hl₀⟩ := not_forall.mp hx
    refine integrableOn_zero.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (bealieuGammaMixPDFReal_of_neg (lt_of_not_ge hl₀)),
      mul_zero]

/-- Joint probability density function of the Beaulieu--Hemachandra correlated Gamma law. -/
def bealieuGammaDensityReal {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  if 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) then
    ∫ t in Set.Ioi 0,
      gammaPDFReal m 1 t * ∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l)
  else 0

/-- Unfolding formula for `bealieuGammaDensityReal`. -/
theorem bealieuGammaDensityReal_def {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) (x : Fin n → ℝ) :
    bealieuGammaDensityReal m Ω lam x =
      if 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) then
        ∫ t in Set.Ioi 0,
          gammaPDFReal m 1 t * ∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l)
      else 0 := (rfl)

/-- On the valid parameter domain, `bealieuGammaDensityReal` equals the `Ioi 0` integral. -/
theorem bealieuGammaDensityReal_of_valid {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (x : Fin n → ℝ) :
    bealieuGammaDensityReal m Ω lam x =
      ∫ t in Set.Ioi 0,
        gammaPDFReal m 1 t * ∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l) := by
  rw [bealieuGammaDensityReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hΩ, hlam⟩ h]

/-- `bealieuGammaDensityReal` is everywhere nonnegative. -/
theorem bealieuGammaDensityReal_nonneg {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) (x : Fin n → ℝ) :
    0 ≤ bealieuGammaDensityReal m Ω lam x := by
  rw [bealieuGammaDensityReal_def]; split_ifs with h
  · exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (gammaPDFReal_nonneg h.1 one_pos t)
        (Finset.prod_nonneg fun l _ ↦ bealieuGammaMixPDFReal_nonneg m (Ω l) (lam l) t (x l))
  · exact le_rfl

/-- At valid parameters and `∀ l, 0 < x l`, `bealieuGammaDensityReal` is strictly positive. -/
theorem bealieuGammaDensityReal_pos_of_pos {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    {x : Fin n → ℝ} (hx : ∀ l, 0 < x l) : 0 < bealieuGammaDensityReal m Ω lam x := by
  rw [bealieuGammaDensityReal_of_valid hm hΩ hlam x, setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        exact mul_nonneg (gammaPDFReal_nonneg hm one_pos t)
          (Finset.prod_nonneg fun l _ ↦ bealieuGammaMixPDFReal_nonneg m (Ω l) (lam l) t (x l)))
    (integrableOn_bealieuGamma_integrand hm hΩ hlam x)]
  exact lt_of_lt_of_le (by simp) (measure_mono fun t ht ↦
    ⟨Function.mem_support.mpr (mul_pos (gammaPDFReal_pos hm one_pos ht) (Finset.prod_pos fun l _ ↦
      bealieuGammaMixPDFReal_pos_of_pos hm (hΩ l) (hlam l) (le_of_lt ht) (hx l))).ne', ht⟩)

/-- `bealieuGammaDensityReal m Ω lam` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_bealieuGammaDensityReal {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    Measurable (bealieuGammaDensityReal m Ω lam) := by
  change Measurable fun x ↦ bealieuGammaDensityReal m Ω lam x
  simp_rw [bealieuGammaDensityReal_def]
  by_cases hvalid : 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)
  · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hvalid h]
    exact (((measurable_gammaPDFReal m 1).comp measurable_snd).mul
      (Finset.measurable_prod Finset.univ fun l _ ↦
        (measurable_uncurry_bealieuGammaMixPDFReal m (Ω l) (lam l)).comp
          (measurable_snd.prodMk ((measurable_pi_apply l).comp
            measurable_fst)))).stronglyMeasurable.integral_prod_right.measurable
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvalid]; exact measurable_const

/-- The Beaulieu--Hemachandra correlated multivariate Gamma law on `Fin n → ℝ`. -/
def bealieuGammaMeasure {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  if 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) then
    (gammaMeasure m 1).bind
      (fun t ↦ Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t)
  else 0

/-- Unfolding formula for `bealieuGammaMeasure`. -/
theorem bealieuGammaMeasure_def {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    bealieuGammaMeasure m Ω lam =
      if 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) then
        (gammaMeasure m 1).bind
          (fun t ↦ Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t)
      else 0 := (rfl)

/-- On the valid domain, `bealieuGammaMeasure` equals the hierarchical `bind` mixture. -/
theorem bealieuGammaMeasure_eq_bind {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) :
    bealieuGammaMeasure m Ω lam =
      (gammaMeasure m 1).bind
        (fun t ↦ Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) := by
  rw [bealieuGammaMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hΩ, hlam⟩ h]

private lemma pi_bealieuGammaMixMeasure_eq_withDensity {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ)
    (t : ℝ) :
    Measure.pi (fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l))) := by
  have hpi := TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun l ↦ (measurable_bealieuGammaMixPDFReal m (Ω l) (lam l) t).ennreal_ofReal)
  rw [← MeasureTheory.volume_pi] at hpi
  change Measure.pi (fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) =
    (volume : Measure (Fin n → ℝ)).withDensity
      (fun x ↦ ∏ l, ENNReal.ofReal (bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l))) at hpi
  rw [hpi]
  exact withDensity_congr_ae (.of_forall fun x ↦ (ENNReal.ofReal_prod_of_nonneg fun l _ ↦
    bealieuGammaMixPDFReal_nonneg m (Ω l) (lam l) t (x l)).symm)

/-- The conditional product kernel
`t ↦ Measure.pi (fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t)` is Borel measurable. -/
@[fun_prop]
theorem measurable_pi_bealieuGammaMixMeasure {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    Measurable fun t : ℝ ↦ Measure.pi (fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) := by
  simp_rw [pi_bealieuGammaMixMeasure_eq_withDensity]
  exact measurable_withDensity (Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ
    fun l _ ↦ (measurable_uncurry_bealieuGammaMixPDFReal m (Ω l) (lam l)).comp
      (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))))

/-- On the valid domain, `bealieuGammaMeasure m Ω lam` is a probability measure on `Fin n → ℝ`. -/
theorem isProbabilityMeasure_bealieuGammaMeasure {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) :
    IsProbabilityMeasure (bealieuGammaMeasure m Ω lam) := by
  rw [bealieuGammaMeasure_eq_bind hm hΩ hlam]
  have _ := isProbabilityMeasure_gammaMeasure hm one_pos
  refine MeasureTheory.isProbabilityMeasure_bind
    (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
  have _ (l : Fin n) := isProbabilityMeasure_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le
  infer_instance

/-- `bealieuGammaMeasure m Ω lam` is a probability measure iff
`0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)`. -/
@[simp]
theorem isProbabilityMeasure_bealieuGammaMeasure_iff {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ} :
    IsProbabilityMeasure (bealieuGammaMeasure m Ω lam) ↔
      0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) :=
  ⟨fun hp ↦ by
      by_contra h; rw [bealieuGammaMeasure_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hp
      exact not_isProbabilityMeasure_zero hp,
    fun ⟨hm, hΩ, hlam⟩ ↦ isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam⟩

/-- `bealieuGammaMeasure` is always a finite measure. -/
instance isFiniteMeasure_bealieuGammaMeasure {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    IsFiniteMeasure (bealieuGammaMeasure m Ω lam) := by
  by_cases h : 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)
  · have _ := isProbabilityMeasure_bealieuGammaMeasure h.1 h.2.1 h.2.2; infer_instance
  · rw [bealieuGammaMeasure_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; infer_instance

/-- Lower Lebesgue integral of the conditional product density against `gammaMeasure m 1` equals
`ENNReal.ofReal (bealieuGammaDensityReal m Ω lam x)`. -/
theorem lintegral_gammaMeasure_one_prod_mixPDF {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (x : Fin n → ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l))
        ∂gammaMeasure m 1 = ENNReal.ofReal (bealieuGammaDensityReal m Ω lam x) := by
  have hmeas_x : Measurable fun t : ℝ ↦
      ENNReal.ofReal (∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l)) :=
    Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun l _ ↦
      (measurable_uncurry_bealieuGammaMixPDFReal m (Ω l) (lam l)).comp
        (measurable_id.prodMk measurable_const))
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ)))
      (TauCeti.Probability.measurable_gammaPDF m 1) hmeas_x,
    bealieuGammaDensityReal_of_valid hm hΩ hlam x,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_bealieuGamma_integrand hm hΩ hlam x) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact mul_nonneg (gammaPDFReal_nonneg hm one_pos t)
        (Finset.prod_nonneg fun l _ ↦ bealieuGammaMixPDFReal_nonneg m (Ω l) (lam l) t (x l)))]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    simp only [Pi.mul_apply, gammaPDF, ENNReal.ofReal_mul (gammaPDFReal_nonneg hm one_pos t)]

/-- **Joint Lebesgue density identification**: `bealieuGammaMeasure m Ω lam` is Lebesgue measure
on `Fin n → ℝ` weighted by `bealieuGammaDensityReal m Ω lam`. -/
theorem bealieuGammaMeasure_eq_withDensity {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    bealieuGammaMeasure m Ω lam =
      (volume : Measure (Fin n → ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (bealieuGammaDensityReal m Ω lam x) := by
  by_cases hvalid : 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)
  · obtain ⟨hm, hΩ, hlam⟩ := hvalid
    have hmeas_u : Measurable (Function.uncurry fun (t : ℝ) (x : Fin n → ℝ) ↦
        ENNReal.ofReal (∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (x l))) :=
      Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun l _ ↦
        (measurable_uncurry_bealieuGammaMixPDFReal m (Ω l) (lam l)).comp
          (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)))
    rw [bealieuGammaMeasure_eq_bind hm hΩ hlam]; simp_rw [pi_bealieuGammaMixMeasure_eq_withDensity]
    rw [Measure.bind_withDensity (gammaMeasure m 1) (volume : Measure (Fin n → ℝ))
      hmeas_u.aemeasurable]
    exact withDensity_congr_ae (.of_forall fun x ↦ by
      dsimp only; exact lintegral_gammaMeasure_one_prod_mixPDF hm hΩ hlam x)
  · rw [bealieuGammaMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hvalid,
      show (fun x : Fin n → ℝ ↦ ENNReal.ofReal (bealieuGammaDensityReal m Ω lam x)) = 0 by
        ext x; rw [bealieuGammaDensityReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hvalid,
          ENNReal.ofReal_zero, Pi.zero_apply], withDensity_zero]

/-- On the valid parameter domain, `bealieuGammaDensityReal m Ω lam` integrates to `1`. -/
theorem integral_bealieuGammaDensityReal_eq_one {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) :
    ∫ x : Fin n → ℝ, bealieuGammaDensityReal m Ω lam x = 1 := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  have h1 : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (bealieuGammaDensityReal m Ω lam x) = 1 := by
    have hu := measure_univ (μ := bealieuGammaMeasure m Ω lam)
    rwa [bealieuGammaMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (bealieuGammaDensityReal_nonneg m Ω lam))
    (measurable_bealieuGammaDensityReal m Ω lam).aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- **Coordinate marginals of `bealieuGammaMeasure`**: every coordinate `x l` follows
`gammaMeasure m (m / Ω l)`. -/
theorem bealieuGammaMeasure_map_eval {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (l : Fin n) :
    (bealieuGammaMeasure m Ω lam).map (Function.eval l) = gammaMeasure m (m / Ω l) := by
  have hmeas_mix : Measurable fun t : ℝ ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t := by
    simp_rw [bealieuGammaMixMeasure_def]
    exact measurable_withDensity
      (measurable_uncurry_bealieuGammaMixPDFReal m (Ω l) (lam l)).ennreal_ofReal
  have _ := isProbabilityMeasure_gammaMeasure hm one_pos
  have _ := isProbabilityMeasure_gammaMeasure hm (div_pos hm (hΩ l))
  have _ : IsProbabilityMeasure
      ((gammaMeasure m 1).bind fun t ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) :=
    MeasureTheory.isProbabilityMeasure_bind hmeas_mix.aemeasurable <| by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
      exact isProbabilityMeasure_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le
  rw [bealieuGammaMeasure_eq_bind hm hΩ hlam, Measure.map_bind
      (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable
      (measurable_pi_apply l).aemeasurable,
    Measure.bind_congr_right (by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
      have _ (j : Fin n) := isProbabilityMeasure_bealieuGammaMixMeasure hm (hΩ j) (hlam j) ht.le
      rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul])]
  have h1 := one_sub_sq_pos_of_abs_lt_one (hlam l)
  refine (TauCeti.Measure.ext_of_mgf (by
    rw [TauCeti.Probability.integrableExpSet_id_gammaMeasure hm (div_pos hm (hΩ l)),
      isOpen_Iio.interior_eq]; exact div_pos hm (hΩ l)) ?_).symm
  filter_upwards [Iio_mem_nhds (div_pos hm (hΩ l))] with τ (hτ : τ < m / Ω l)
  set a : ℝ := Ω l * (1 - lam l ^ 2) / m
  set α : ℝ := τ * Ω l * lam l ^ 2 / (m - τ * Ω l * (1 - lam l ^ 2))
  have hden_pos : 0 < m - τ * Ω l * (1 - lam l ^ 2) := by
    have hlt : τ * Ω l < m := (lt_div_iff₀ (hΩ l)).mp hτ; nlinarith [sq_nonneg (lam l)]
  have h1τa : 0 < 1 - τ * a := by
    rw [show 1 - τ * a = (m - τ * Ω l * (1 - lam l ^ 2)) / m by simp only [a]; field_simp [hm.ne']]
    exact div_pos hden_pos hm
  have hα_lt : α < 1 := by
    rw [div_lt_one hden_pos]; have hlt : τ * Ω l < m := (lt_div_iff₀ (hΩ l)).mp hτ; nlinarith
  have hint_bind : Integrable (fun y : ℝ ↦ Real.exp (τ * y))
      ((gammaMeasure m 1).bind fun t ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) := by
    rw [Measure.integrable_bind_iff hmeas_mix.aemeasurable (by fun_prop)]
    refine ⟨?_, ?_⟩
    · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
      have hτ_neg : -(m / (Ω l * (1 - lam l ^ 2))) < -τ := by
        have hle : m / Ω l ≤ m / (Ω l * (1 - lam l ^ 2)) := div_le_div_of_nonneg_left hm.le
          (mul_pos (hΩ l) h1) (mul_le_of_le_one_right (hΩ l).le (by nlinarith [sq_nonneg (lam l)]))
        linarith
      simpa only [neg_mul, neg_neg] using
        integrable_exp_neg_mul_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le hτ_neg
    · refine ((TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hm one_pos hα_lt).const_mul
        ((1 - τ * a) ^ (-m))).congr ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (integral_exp_mul_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le hτ).symm
  rw [TauCeti.Probability.mgf_id_gammaMeasure hm (div_pos hm (hΩ l)) hτ,
    mgf, show (fun x ↦ Real.exp (τ * id x)) = fun x ↦ Real.exp (τ * x) by rfl,
    Measure.integral_bind hmeas_mix.aemeasurable hint_bind,
    integral_congr_ae (by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
      exact integral_exp_mul_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le hτ),
    integral_const_mul]
  have houter := TauCeti.Probability.mgf_id_gammaMeasure hm one_pos hα_lt
  rw [mgf] at houter; simp only [id_eq, div_one] at houter
  rw [houter, ← Real.mul_rpow h1τa.le (sub_pos.mpr hα_lt).le]
  congr 1; simp only [α, a]; field_simp [hden_pos.ne', hm.ne', (hΩ l).ne']; ring

/-- Every `bealieuGammaMeasure` is almost surely strictly positive in every coordinate. -/
theorem bealieuGammaMeasure_ae_pos {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    ∀ᵐ x ∂bealieuGammaMeasure m Ω lam, ∀ l, 0 < x l := by
  by_cases hvalid : 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)
  · obtain ⟨hm, hΩ, hlam⟩ := hvalid; rw [ae_all_iff]; intro l
    refine ae_of_ae_map (measurable_pi_apply l).aemeasurable ?_
    rw [bealieuGammaMeasure_map_eval hm hΩ hlam l]
    exact TauCeti.Probability.ae_pos_gammaMeasure m (m / Ω l)
  · rw [bealieuGammaMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hvalid]; simp

/-! ### Section 3: Marginal Moments, Covariance, and Generalized Correlation -/

/-- Every coordinate projection `x ↦ x l` lies in `L²` of `bealieuGammaMeasure`. -/
theorem memLp_eval_bealieuGammaMeasure {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1) (l : Fin n) :
    MemLp (fun x : Fin n → ℝ ↦ x l) 2 (bealieuGammaMeasure m Ω lam) :=
  HasLaw.memLp ⟨(measurable_pi_apply l).aemeasurable, bealieuGammaMeasure_map_eval hm hΩ hlam l⟩
    (TauCeti.Probability.memLp_id_gammaMeasure hm (div_pos hm (hΩ l)))

/-- Every coordinate `x l` of `bealieuGammaMeasure m Ω lam` has mean `Ω l`. -/
@[simp]
theorem integral_eval_bealieuGammaMeasure {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1) (l : Fin n) :
    ∫ x : Fin n → ℝ, x l ∂bealieuGammaMeasure m Ω lam = Ω l := by
  have hid := HasLaw.integral_comp (E := ℝ)
    ⟨(measurable_pi_apply l).aemeasurable, bealieuGammaMeasure_map_eval hm hΩ hlam l⟩
    aestronglyMeasurable_id
  simp only [Function.comp_def, id_eq] at hid
  rw [hid, TauCeti.Probability.integral_id_gammaMeasure hm (div_pos hm (hΩ l))]; field_simp [hm.ne']

/-- Every coordinate `x l` of `bealieuGammaMeasure m Ω lam` has variance `Ω l ^ 2 / m`. -/
@[simp]
theorem variance_eval_bealieuGammaMeasure {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1) (l : Fin n) :
    Var[fun x : Fin n → ℝ ↦ x l; bealieuGammaMeasure m Ω lam] = Ω l ^ 2 / m := by
  rw [HasLaw.variance_eq
      ⟨(measurable_pi_apply l).aemeasurable, bealieuGammaMeasure_map_eval hm hΩ hlam l⟩,
    TauCeti.Probability.variance_id_gammaMeasure hm (div_pos hm (hΩ l))]
  field_simp [hm.ne', (hΩ l).ne']

/-- **Off-diagonal covariance of `bealieuGammaMeasure`**. -/
theorem bealieuGammaMeasure_cov_eq {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1)
    {l k : Fin n} (hlk : l ≠ k) :
    cov[fun x : Fin n → ℝ ↦ x l, fun x ↦ x k; bealieuGammaMeasure m Ω lam] =
      Ω l * Ω k * lam l ^ 2 * lam k ^ 2 / m := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  have _ := isProbabilityMeasure_gammaMeasure hm one_pos
  have hXl := memLp_eval_bealieuGammaMeasure hm hΩ hlam l
  have hXk := memLp_eval_bealieuGammaMeasure hm hΩ hlam k
  rw [covariance_eq_sub hXl hXk]
  simp only [Pi.mul_apply, integral_eval_bealieuGammaMeasure hm hΩ hlam]
  have hint_prod : Integrable (fun x : Fin n → ℝ ↦ x l * x k) (bealieuGammaMeasure m Ω lam) :=
    hXl.integrable_mul hXk
  rw [bealieuGammaMeasure_eq_bind hm hΩ hlam] at hint_prod ⊢
  set pl : ℝ := Ω l * (1 - lam l ^ 2); set ql : ℝ := Ω l * lam l ^ 2 / m
  set pk : ℝ := Ω k * (1 - lam k ^ 2); set qk : ℝ := Ω k * lam k ^ 2 / m
  rw [Measure.integral_bind (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable hint_prod,
    integral_congr_ae (g := fun t : ℝ ↦
      pl * pk + (pl * qk + pk * ql) * t + ql * qk * t ^ 2) (by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
      have _ (j : Fin n) := isProbabilityMeasure_bealieuGammaMixMeasure hm (hΩ j) (hlam j) ht.le
      have hmap := integral_map (μ := Measure.pi fun j ↦ bealieuGammaMixMeasure m (Ω j) (lam j) t)
        (Measurable.prodMk (measurable_pi_apply l) (measurable_pi_apply k)).aemeasurable
        (f := fun y : ℝ × ℝ ↦ y.1 * y.2) (measurable_fst.mul measurable_snd).aestronglyMeasurable
      rw [(TauCeti.measurePreserving_eval_pair
            (fun j ↦ bealieuGammaMixMeasure m (Ω j) (lam j) t) hlk).map_eq,
        MeasureTheory.integral_prod_mul (f := fun y : ℝ ↦ y) (g := fun y : ℝ ↦ y),
        integral_id_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le,
        integral_id_bealieuGammaMixMeasure hm (hΩ k) (hlam k) ht.le] at hmap
      rw [← hmap]; simp only [pl, ql, pk, qk]; ring)]
  have hi0 : Integrable (fun _ : ℝ ↦ pl * pk) (gammaMeasure m 1) := integrable_const _
  have hi1 : Integrable (fun t : ℝ ↦ (pl * qk + pk * ql) * t) (gammaMeasure m 1) :=
    ((TauCeti.Probability.integrable_pow_gammaMeasure hm one_pos 1).congr
      (.of_forall fun _ ↦ by simp)).const_mul _
  have hi2 : Integrable (fun t : ℝ ↦ ql * qk * t ^ 2) (gammaMeasure m 1) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure hm one_pos 2).const_mul _
  rw [integral_add (f := fun t : ℝ ↦ pl * pk + (pl * qk + pk * ql) * t) (hi0.add hi1) hi2,
    integral_add hi0 hi1, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure hm one_pos,
    TauCeti.Probability.integral_sq_gammaMeasure hm one_pos]
  simp only [div_one, one_pow, pl, ql, pk, qk]; field_simp [hm.ne']; ring

/-- **Generalized correlation coefficient**: for distinct `l ≠ k`, the Pearson correlation
between `x l` and `x k` under `bealieuGammaMeasure m Ω lam` equals `lam l ^ 2 * lam k ^ 2`. -/
theorem bealieuGammaMeasure_corr_eq {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1)
    {l k : Fin n} (hlk : l ≠ k) :
    cov[fun x : Fin n → ℝ ↦ x l, fun x ↦ x k; bealieuGammaMeasure m Ω lam] /
        Real.sqrt (Var[fun x : Fin n → ℝ ↦ x l; bealieuGammaMeasure m Ω lam] *
          Var[fun x : Fin n → ℝ ↦ x k; bealieuGammaMeasure m Ω lam]) =
      lam l ^ 2 * lam k ^ 2 := by
  rw [bealieuGammaMeasure_cov_eq hm hΩ hlam hlk, variance_eval_bealieuGammaMeasure hm hΩ hlam l,
    variance_eval_bealieuGammaMeasure hm hΩ hlam k,
    show Ω l ^ 2 / m * (Ω k ^ 2 / m) = (Ω l * Ω k / m) ^ 2 by ring,
    Real.sqrt_sq (by positivity [hΩ l, hΩ k])]
  field_simp [hm.ne', (hΩ l).ne', (hΩ k).ne']

/-! ### Section 4: Correlation Matrix and Multivariate Laplace Transform -/

/-- Generalized correlation square-root matrix `E` with `E_{l,l} = 1` and
`E_{l,k} = |lam l| * |lam k|` for `l ≠ k`. -/
def bealieuCorrMatrix {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l k ↦ if l = k then 1 else |lam l| * |lam k|

/-- Unfolding formula for `bealieuCorrMatrix`. -/
theorem bealieuCorrMatrix_def {n : ℕ} (lam : Fin n → ℝ) :
    bealieuCorrMatrix lam = Matrix.of fun l k ↦ if l = k then 1 else |lam l| * |lam k| := (rfl)

/-- Entrywise evaluation of `bealieuCorrMatrix`. -/
@[simp, grind =]
theorem bealieuCorrMatrix_apply {n : ℕ} (lam : Fin n → ℝ) (l k : Fin n) :
    bealieuCorrMatrix lam l k = if l = k then 1 else |lam l| * |lam k| := (rfl)

/-- `bealieuCorrMatrix lam` is symmetric. -/
theorem bealieuCorrMatrix_isSymm {n : ℕ} (lam : Fin n → ℝ) :
    (bealieuCorrMatrix lam).IsSymm := by
  ext l k; simp only [Matrix.transpose_apply, bealieuCorrMatrix_apply, eq_comm, mul_comm]

/-- **Diagonal-plus-rank-one decomposition** of `bealieuCorrMatrix`. -/
theorem bealieuCorrMatrix_eq_diagonal_add_vecMulVec {n : ℕ} (lam : Fin n → ℝ) :
    bealieuCorrMatrix lam =
      Matrix.diagonal (fun l ↦ 1 - lam l ^ 2) +
        Matrix.vecMulVec (fun l ↦ |lam l|) (fun l ↦ |lam l|) := by
  ext l k; simp only [bealieuCorrMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply]
  split_ifs with h
  · subst h; rw [← sq, sq_abs]; ring
  · rw [zero_add]

/-- Whenever `∀ l, |lam l| < 1`, `bealieuCorrMatrix lam` is strictly positive definite. -/
theorem bealieuCorrMatrix_posDef {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ l, |lam l| < 1) :
    (bealieuCorrMatrix lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext l k; simp [bealieuCorrMatrix_apply, eq_comm, mul_comm]) fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (bealieuCorrMatrix lam *ᵥ v) =
      (∑ l, (1 - lam l ^ 2) * v l ^ 2) + (∑ l, |lam l| * v l) ^ 2 := by
    rw [bealieuCorrMatrix_eq_diagonal_add_vecMulVec]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, add_mul, Finset.sum_add_distrib, mul_add]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [ite_mul, zero_mul]; ring
    · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ l, (1 - lam l ^ 2) * v l ^ 2 :=
    Finset.sum_pos' (fun l _ ↦ mul_nonneg (one_sub_sq_pos_of_abs_lt_one (hlam l)).le (sq_nonneg _))
      ⟨l₀, Finset.mem_univ l₀,
        mul_pos (one_sub_sq_pos_of_abs_lt_one (hlam l₀)) (sq_pos_iff.mpr hl₀)⟩
  linarith [sq_nonneg (∑ l, |lam l| * v l)]

private lemma det_one_add_diag_mul_bealieuCorrMatrix {n : ℕ} {m : ℝ} {Ω lam s : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (hs : ∀ l, 0 ≤ s l) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.diagonal (fun l ↦ s l * Ω l / m) * bealieuCorrMatrix lam).det =
      (∏ l, (1 + s l * (Ω l * (1 - lam l ^ 2) / m))) *
        (1 + ∑ l, s l * Ω l * lam l ^ 2 / (m + s l * Ω l * (1 - lam l ^ 2))) := by
  let d : Fin n → ℝ := fun l ↦ 1 + s l * (Ω l * (1 - lam l ^ 2) / m)
  have hd : ∀ l, 0 < d l := fun l ↦ by
    have := one_sub_sq_pos_of_abs_lt_one (hlam l); have := hs l; have := hΩ l; positivity
  have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.diagonal (fun l ↦ s l * Ω l / m) * bealieuCorrMatrix lam =
      Matrix.diagonal d + Matrix.vecMulVec (fun l ↦ s l * Ω l / m * |lam l|) (fun l ↦ |lam l|) := by
    rw [bealieuCorrMatrix_eq_diagonal_add_vecMulVec, Matrix.mul_add, ← add_assoc]
    congr 1
    · ext l k
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl.symm])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)]
      by_cases h : l = k <;> simp [h, d]; ring
    · ext l k; simp only [Matrix.diagonal_mul, Matrix.vecMulVec_apply]; ring
  rw [hmat, Matrix.det_diagonal_add_vecMulVec d _ _ (fun l ↦ (hd l).ne')]
  congr 2; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hden : m + s l * Ω l * (1 - lam l ^ 2) = m * d l := by simp only [d]; field_simp [hm.ne']
  have hsq : |lam l| * (s l * Ω l / m * |lam l|) = s l * Ω l * lam l ^ 2 / m := by
    rw [show |lam l| * (s l * Ω l / m * |lam l|) = s l * Ω l * (|lam l| * |lam l|) / m by ring,
      ← sq, sq_abs]
  rw [hden, hsq, div_div, mul_comm m (d l)]

/-- For nonnegative `s`, `x ↦ exp (-(∑ l, s l * x l))` is integrable under `bealieuGammaMeasure`. -/
theorem integrable_exp_neg_sum_mul_bealieuGammaMeasure {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ)
    {s : Fin n → ℝ} (hs : ∀ l, 0 ≤ s l) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (-(∑ l, s l * x l)))
      (bealieuGammaMeasure m Ω lam) := by
  refine Integrable.of_bound ((Finset.measurable_sum Finset.univ fun l _ ↦
    measurable_const.mul (measurable_pi_apply l)).neg.exp.aestronglyMeasurable) 1 ?_
  filter_upwards [bealieuGammaMeasure_ae_pos m Ω lam] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hs l) (hx l).le

/-- **Multivariate Laplace transform of `bealieuGammaMeasure`** with coordinate weights `s`. -/
theorem laplace_weighted_sum_bealieuGammaMeasure {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    {s : Fin n → ℝ} (hs : ∀ l, 0 ≤ s l) :
    ∫ x : Fin n → ℝ, Real.exp (-(∑ l, s l * x l)) ∂bealieuGammaMeasure m Ω lam =
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.diagonal (fun l ↦ s l * Ω l / m) * bealieuCorrMatrix lam).det ^ (-m) := by
  have hint := integrable_exp_neg_sum_mul_bealieuGammaMeasure m Ω lam hs
  rw [bealieuGammaMeasure_eq_bind hm hΩ hlam] at hint ⊢
  rw [Measure.integral_bind (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable hint]
  let d : Fin n → ℝ := fun l ↦ 1 + s l * (Ω l * (1 - lam l ^ 2) / m)
  have hd_pos : ∀ l, 0 < d l := fun l ↦ by
    have := one_sub_sq_pos_of_abs_lt_one (hlam l); have := hs l; have := hΩ l; positivity
  let α : ℝ := ∑ l, s l * Ω l * lam l ^ 2 / (m + s l * Ω l * (1 - lam l ^ 2))
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun l _ ↦ by
    have := one_sub_sq_pos_of_abs_lt_one (hlam l); have := hs l; have := hΩ l; positivity
  have hinner : ∀ᵐ t ∂gammaMeasure m 1,
      ∫ x : Fin n → ℝ, Real.exp (-(∑ l, s l * x l))
          ∂(Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) =
        (∏ l, d l ^ (-m)) * Real.exp (-(α * t)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
    have hfac : ∀ l : Fin n, ∫ y : ℝ, Real.exp (-(s l * y))
        ∂bealieuGammaMixMeasure m (Ω l) (lam l) t =
        d l ^ (-m) * Real.exp (-(s l * Ω l * lam l ^ 2 * t / (m + s l * Ω l * (1 - lam l ^ 2)))) :=
      fun l ↦ by
        have hpos : 0 < m / (Ω l * (1 - lam l ^ 2)) :=
          div_pos hm (mul_pos (hΩ l) (one_sub_sq_pos_of_abs_lt_one (hlam l)))
        exact laplace_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le (by linarith [hs l])
    rw [show (fun x : Fin n → ℝ ↦ Real.exp (-(∑ l, s l * x l))) =
        fun x ↦ ∏ l, (fun j y ↦ Real.exp (-(s j * y))) l (x l) by
      ext x; rw [← Finset.sum_neg_distrib, Real.exp_sum],
      integral_fintype_prod_eq_prod (fun j y ↦ Real.exp (-(s j * y)))]
    simp_rw [hfac, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← show α * t = ∑ l, s l * Ω l * lam l ^ 2 * t / (m + s l * Ω l * (1 - lam l ^ 2)) by
        simp only [α, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [integral_congr_ae hinner, integral_const_mul]
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hm one_pos (t := -α) (by linarith)
  rw [mgf] at hmgf; simp only [id_eq, neg_mul, div_one, sub_neg_eq_add] at hmgf
  rw [hmgf, det_one_add_diag_mul_bealieuCorrMatrix hm hΩ hlam hs,
    Real.finsetProd_rpow Finset.univ d (fun l _ ↦ (hd_pos l).le) (-m),
    ← Real.mul_rpow (Finset.prod_nonneg fun l _ ↦ (hd_pos l).le) (by linarith)]

/-- **Determinantal Laplace transform of the coordinate sum** of `bealieuGammaMeasure`. -/
theorem laplace_sum_bealieuGammaMeasure {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : Fin n → ℝ, Real.exp (-(s * ∑ l, x l)) ∂bealieuGammaMeasure m Ω lam =
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
        s • (Matrix.diagonal (fun l ↦ Ω l / m) * bealieuCorrMatrix lam)).det ^ (-m) := by
  rw [show (fun x : Fin n → ℝ ↦ Real.exp (-(s * ∑ l, x l))) = fun x ↦ Real.exp (-(∑ l, s * x l)) by
      ext x; rw [Finset.mul_sum],
    show s • (Matrix.diagonal (fun l ↦ Ω l / m) * bealieuCorrMatrix lam) =
        Matrix.diagonal (fun l ↦ s * Ω l / m) * bealieuCorrMatrix lam by
      ext l k; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul]; ring,
    laplace_weighted_sum_bealieuGammaMeasure hm hΩ hlam (s := fun _ ↦ s) (fun _ ↦ hs)]

/-- **Block-diagonal Laplace transform** for two independent Beaulieu--Gamma vectors. -/
theorem laplace_block_sum_bealieuGammaMeasure {n₁ n₂ : ℕ} {m : ℝ}
    {Ω₁ lam₁ : Fin n₁ → ℝ} {Ω₂ lam₂ : Fin n₂ → ℝ}
    (hm : 0 < m) (hΩ₁ : ∀ l, 0 < Ω₁ l) (hlam₁ : ∀ l, |lam₁ l| < 1)
    (hΩ₂ : ∀ k, 0 < Ω₂ k) (hlam₂ : ∀ k, |lam₂ k| < 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫ p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ), Real.exp (-(s * (∑ l, p.1 l + ∑ k, p.2 k)))
        ∂((bealieuGammaMeasure m Ω₁ lam₁).prod (bealieuGammaMeasure m Ω₂ lam₂)) =
      ((1 : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) +
        s • (Matrix.fromBlocks (Matrix.diagonal fun l ↦ Ω₁ l / m) 0 0
          (Matrix.diagonal fun k ↦ Ω₂ k / m) *
          Matrix.fromBlocks (bealieuCorrMatrix lam₁) 0 0 (bealieuCorrMatrix lam₂))).det ^ (-m) := by
  have hpm := MeasureTheory.integral_prod_mul
    (μ := bealieuGammaMeasure m Ω₁ lam₁) (ν := bealieuGammaMeasure m Ω₂ lam₂)
    (fun u ↦ Real.exp (-(s * ∑ l, u l))) (fun v ↦ Real.exp (-(s * ∑ k, v k)))
  rw [show (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ Real.exp (-(s * (∑ l, p.1 l + ∑ k, p.2 k)))) =
      fun p ↦ Real.exp (-(s * ∑ l, p.1 l)) * Real.exp (-(s * ∑ k, p.2 k)) by
    ext p; rw [← Real.exp_add]; congr 1; ring,
    hpm, laplace_sum_bealieuGammaMeasure hm hΩ₁ hlam₁ hs,
    laplace_sum_bealieuGammaMeasure hm hΩ₂ hlam₂ hs,
    show (1 : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) +
        s • (Matrix.fromBlocks (Matrix.diagonal fun l ↦ Ω₁ l / m) 0 0
          (Matrix.diagonal fun k ↦ Ω₂ k / m) *
          Matrix.fromBlocks (bealieuCorrMatrix lam₁) 0 0 (bealieuCorrMatrix lam₂)) =
      Matrix.fromBlocks
        ((1 : Matrix (Fin n₁) (Fin n₁) ℝ) +
          s • (Matrix.diagonal (fun l ↦ Ω₁ l / m) * bealieuCorrMatrix lam₁)) 0 0
        ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) +
          s • (Matrix.diagonal (fun k ↦ Ω₂ k / m) * bealieuCorrMatrix lam₂)) by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one,
        Matrix.fromBlocks_add]; simp,
    Matrix.det_fromBlocks_zero₂₁]
  have hdet_nn : ∀ {n : ℕ} {Ω lam : Fin n → ℝ}, (∀ l, 0 < Ω l) → (∀ l, |lam l| < 1) →
      0 ≤ ((1 : Matrix (Fin n) (Fin n) ℝ) +
        s • (Matrix.diagonal (fun l ↦ Ω l / m) * bealieuCorrMatrix lam)).det := by
    intro n Ω lam hΩ hlam
    rw [show s • (Matrix.diagonal (fun l ↦ Ω l / m) * bealieuCorrMatrix lam) =
        Matrix.diagonal (fun l ↦ s * Ω l / m) * bealieuCorrMatrix lam by
      ext l k; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul]; ring,
      det_one_add_diag_mul_bealieuCorrMatrix hm hΩ hlam (fun _ ↦ hs)]
    exact mul_nonneg (Finset.prod_nonneg fun l _ ↦ by
      have := one_sub_sq_pos_of_abs_lt_one (hlam l); have := hΩ l; positivity)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ by
        have := one_sub_sq_pos_of_abs_lt_one (hlam l); have := hΩ l; positivity))
  exact (Real.mul_rpow (hdet_nn hΩ₁ hlam₁) (hdet_nn hΩ₂ hlam₂)).symm

/-! ### Section 5: Independent Base Case and Witnesses -/

/-- When `lam = 0`, `bealieuGammaMeasure m Ω 0` reduces to the independent product of
`gammaMeasure m (m / Ω l)`. -/
theorem bealieuGammaMeasure_zero_lam {n : ℕ} {m : ℝ} {Ω : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) :
    bealieuGammaMeasure m Ω 0 = Measure.pi fun l ↦ gammaMeasure m (m / Ω l) := by
  rw [bealieuGammaMeasure_eq_bind hm hΩ (fun _ ↦ by norm_num)]
  have _ := isProbabilityMeasure_gammaMeasure hm one_pos
  have hconst :
      (fun t : ℝ ↦ Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) 0 t) =ᵐ[gammaMeasure m 1]
        fun _ ↦ Measure.pi fun l ↦ gammaMeasure m (m / Ω l) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
    congr 1; funext l; rw [bealieuGammaMixMeasure_def, gammaMeasure]
    exact withDensity_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [bealieuGammaMixPDFReal_zero_lam hm (hΩ l) ht.le x, gammaPDF])
  simp only [Pi.zero_apply]
  rw [Measure.bind_congr_right hconst, Measure.bind_const, measure_univ, one_smul]

/-- **Intended-domain non-vacuity witness** at `n = 2`, `m = 2`, `Ω = ![1, 2]`,
`lam = ![1/2, 1/3]`. -/
theorem exists_isProbabilityMeasure_bealieuGammaMeasure :
    ∃ (m : ℝ) (Ω lam : Fin 2 → ℝ),
      0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) ∧
        IsProbabilityMeasure (bealieuGammaMeasure m Ω lam) ∧
        (bealieuCorrMatrix lam).PosDef ∧
        cov[fun x : Fin 2 → ℝ ↦ x 0, fun x ↦ x 1; bealieuGammaMeasure m Ω lam] = 1 / 36 := by
  have hΩ : ∀ l : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) l := fun l ↦ by fin_cases l <;> norm_num
  have hlam : ∀ l : Fin 2, |((![1 / 2, 1 / 3] : Fin 2 → ℝ) l)| < 1 := fun l ↦ by
    fin_cases l <;> norm_num
  refine ⟨2, ![1, 2], ![1 / 2, 1 / 3], by norm_num, hΩ, hlam,
    isProbabilityMeasure_bealieuGammaMeasure (by norm_num) hΩ hlam,
    bealieuCorrMatrix_posDef hlam, ?_⟩
  rw [bealieuGammaMeasure_cov_eq (by norm_num) hΩ hlam (by decide)]; norm_num

/-- **Boundary sharpness witness**: at `n = 2` and `lam = ![1, 1]`, `bealieuCorrMatrix lam` is
not positive definite. -/
theorem not_posDef_bealieuCorrMatrix_one :
    ¬ (bealieuCorrMatrix (![1, 1] : Fin 2 → ℝ)).PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos (show (![1, -1] : Fin 2 → ℝ) ≠ 0 from fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, bealieuCorrMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
  norm_num at hpos

end ProbabilityTheory

end
