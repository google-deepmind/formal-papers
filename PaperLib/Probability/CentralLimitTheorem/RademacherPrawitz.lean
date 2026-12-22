module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.CentralLimitTheorem.PrawitzSmoothing

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prawitz Rademacher Characteristic-Function Envelopes and Tail Lower Bounds

This module formalizes uniform characteristic-function envelopes and Prawitz-type open upper tail
lower bounds for normalized finite Rademacher linear combinations under standard Lean axioms.

1. **Crossover angle `prawitzTheta`**: existence, uniqueness in `[0, π]`, and tight rational
   enclosure `(177808 / 100000, 177809 / 100000)` of the unique solution to
   `exp (-θ ^ 2 / 2) + cos θ = 0`.
2. **Gaussian-cosine gap and modulus-cap envelopes**: `ProbabilityTheory.rademacherCharFunGap`
   and `ProbabilityTheory.rademacherCharFunCap`, together with sharp uniform product bounds
   `ProbabilityTheory.abs_prod_cos_sub_exp_le_rademacherCharFunGap` and
   `ProbabilityTheory.abs_prod_cos_le_rademacherCharFunCap` over all unit-variance weight vectors
   bounded in magnitude by `a > 0`.
3. **Rademacher Prawitz bound and hypercube specialization**: the functional
   `ProbabilityTheory.rademacherPrawitzBound`, antitonicity in `a > 0`, the general Rademacher
   tail inequality `ProbabilityTheory.rademacherPrawitzBound_le_measureReal_Ioi`, its Boolean
   hypercube specialization
   `ProbabilityTheory.rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi`, the universal
   upper bound `ProbabilityTheory.rademacherPrawitzBound_le_one`, and nonnegativity of the
   supremum over `(T, q)` (`ProbabilityTheory.le_sSup_rademacherPrawitzBound_zero`).
4. **Witnesses and sharpness**: a strictly positive concrete lower-bound witness on `Fin 2` with
   Pythagorean weights `![3/5, 4/5]` and a sharpness counterexample showing that the maximum-weight
   hypothesis `∀ i, |b i| ≤ a` cannot be omitted.

## Main declarations

* `ProbabilityTheory.prawitzTheta`, `ProbabilityTheory.prawitzTheta_mem_Ioo`,
  `ProbabilityTheory.prawitzTheta_spec`, `ProbabilityTheory.prawitzTheta_unique_Icc`.
* `ProbabilityTheory.rademacherCharFunGap`, `ProbabilityTheory.rademacherCharFunCap`,
  `ProbabilityTheory.abs_prod_cos_sub_exp_le_rademacherCharFunGap`,
  `ProbabilityTheory.abs_prod_cos_le_rademacherCharFunCap`.
* `ProbabilityTheory.rademacherPrawitzBound`,
  `ProbabilityTheory.antitoneOn_rademacherPrawitzBound`,
  `ProbabilityTheory.rademacherPrawitzBound_le_measureReal_Ioi`,
  `ProbabilityTheory.rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi`.
* `ProbabilityTheory.rademacherPrawitzBound_le_one`,
  `ProbabilityTheory.le_sSup_rademacherPrawitzBound_zero`.
* `ProbabilityTheory.uniformBoolCube_rademacherPrawitzBound_fin2_witness`,
  `ProbabilityTheory.not_rademacherPrawitzBound_le_of_lt_max_weight`.

## Source correspondence

H. Prawitz, *Limits for a distribution, if the characteristic function is given in a finite
domain*, Scandinavian Actuarial Journal 1972(2):138–154, 1972; S. J. Montgomery-Smith, *The
distribution of Rademacher sums*, Proc. Amer. Math. Soc. 109(2):517–522, 1990:
-
  `ProbabilityTheory.prawitzTheta`, `ProbabilityTheory.prawitzTheta_mem_Ioo`,
  `ProbabilityTheory.prawitzTheta_mem_Icc`, `ProbabilityTheory.prawitzTheta_pos`,
  `ProbabilityTheory.pi_div_two_lt_prawitzTheta`, `ProbabilityTheory.prawitzTheta_lt_pi`,
  `ProbabilityTheory.prawitzTheta_spec`, `ProbabilityTheory.prawitzTheta_unique_Icc`.
-
  `ProbabilityTheory.rademacherCharFunGap`, `ProbabilityTheory.rademacherCharFunGap_def`,
  `ProbabilityTheory.rademacherCharFunCap`, `ProbabilityTheory.rademacherCharFunCap_def`,
  `ProbabilityTheory.rademacherPrawitzBound`, `ProbabilityTheory.rademacherPrawitzBound_def`.
-
  `ProbabilityTheory.abs_prod_cos_sub_exp_le_rademacherCharFunGap`,
  `ProbabilityTheory.abs_prod_cos_le_rademacherCharFunCap`.
-
  `ProbabilityTheory.antitoneOn_rademacherPrawitzBound`,
  `ProbabilityTheory.rademacherPrawitzBound_le_measureReal_Ioi`,
  `ProbabilityTheory.iIndepFun_boolSign_eval_uniformBoolCubeMeasure`,
  `ProbabilityTheory.map_boolSign_eval_uniformBoolCubeMeasure`,
  `ProbabilityTheory.rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi`.
-
  `ProbabilityTheory.rademacherPrawitzBound_le_one`,
  `ProbabilityTheory.le_sSup_rademacherPrawitzBound_zero`.
-
  `ProbabilityTheory.uniformBoolCube_rademacherPrawitzBound_fin2_witness`,
  `ProbabilityTheory.not_rademacherPrawitzBound_le_of_lt_max_weight`.

## References

* Vojtěch Dvořák, Ohad Klein, *Probability Mass of Rademacher Sums Beyond One Standard
  Deviation*, arXiv:2104.10005 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Crossover angle `prawitzTheta` and Rademacher characteristic-function envelopes -/

private lemma prawitz_phi_strictAntiOn :
    StrictAntiOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) + Real.cos t) (Set.Icc 0 Real.pi) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 Real.pi)
    (by fun_prop : Continuous _).continuousOn
    (f' := fun t : ℝ ↦ -t * Real.exp (-t ^ 2 / 2) - Real.sin t) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
      simpa [two_mul] using ((hasDerivAt_pow 2 t).neg.div_const 2)
    exact (hd1.exp.add (Real.hasDerivAt_cos t)).hasDerivWithinAt.congr_deriv (by ring)
  · intro t ht
    rw [interior_Icc] at ht
    have h1 : 0 < t * Real.exp (-t ^ 2 / 2) := mul_pos ht.1 (Real.exp_pos _)
    have h2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    linarith

private lemma prawitz_phi_eval_lo :
    0 < Real.exp (-(177808 / 100000 : ℝ) ^ 2 / 2) + Real.cos (177808 / 100000 : ℝ) := by
  have h1 : Real.exp (-(177808 / 100000 : ℝ) ^ 2 / 2) =
      Real.exp (-((177808 / 100000 : ℝ) ^ 2 / 4)) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; ring
  have h2 : Real.cos (177808 / 100000 : ℝ) =
      2 * Real.cos (177808 / 200000 : ℝ) ^ 2 - 1 := by
    rw [show (177808 / 100000 : ℝ) = 2 * (177808 / 200000 : ℝ) by norm_num, Real.cos_two_mul]
  have he := Real.exp_bound (x := -((177808 / 100000 : ℝ) ^ 2 / 4)) (by norm_num) (n := 10)
    (by decide)
  have hc := Complex.exp_bound (x := ((177808 / 200000 : ℝ) : ℂ) * Complex.I) (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; norm_num) (n := 10)
    (by decide)
  have hce : (∑ m ∈ Finset.range 10,
      (-((177808 / 100000 : ℝ) ^ 2 / 4)) ^ m / (m.factorial : ℝ)) -
      |-((177808 / 100000 : ℝ) ^ 2 / 4)| ^ 10 * ((10 + 1 : ℕ) / ((10 : ℕ).factorial * 10)) ≤
      Real.exp (-((177808 / 100000 : ℝ) ^ 2 / 4)) := by
    have := (abs_sub_le_iff.mp he).2; linarith
  have hcre : (Complex.exp (((177808 / 200000 : ℝ) : ℂ) * Complex.I)).re =
      Real.cos (177808 / 200000 : ℝ) :=
    Complex.exp_ofReal_mul_I_re _
  have hcc : ((∑ m ∈ Finset.range 10,
      (((177808 / 200000 : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re) -
      ‖((177808 / 200000 : ℝ) : ℂ) * Complex.I‖ ^ 10 *
        (((10 + 1 : ℕ) : ℝ) * (((10 : ℕ).factorial * 10 : ℝ)⁻¹)) ≤
      Real.cos (177808 / 200000 : ℝ) := by
    have hr := (Complex.abs_re_le_norm _).trans hc
    rw [Complex.sub_re, hcre] at hr
    linarith [(abs_sub_le_iff.mp hr).2]
  norm_num [Finset.sum_range_succ, Nat.factorial, Complex.norm_I, pow_succ, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re] at hce hcc
  rw [h1, h2]
  nlinarith

private lemma prawitz_phi_eval_hi :
    Real.exp (-(177809 / 100000 : ℝ) ^ 2 / 2) + Real.cos (177809 / 100000 : ℝ) < 0 := by
  have h1 : Real.exp (-(177809 / 100000 : ℝ) ^ 2 / 2) =
      Real.exp (-((177809 / 100000 : ℝ) ^ 2 / 4)) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; ring
  have h2 : Real.cos (177809 / 100000 : ℝ) =
      2 * Real.cos (177809 / 200000 : ℝ) ^ 2 - 1 := by
    rw [show (177809 / 100000 : ℝ) = 2 * (177809 / 200000 : ℝ) by norm_num, Real.cos_two_mul]
  have he := Real.exp_bound (x := -((177809 / 100000 : ℝ) ^ 2 / 4)) (by norm_num) (n := 10)
    (by decide)
  have hc := Complex.exp_bound (x := ((177809 / 200000 : ℝ) : ℂ) * Complex.I) (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; norm_num) (n := 10)
    (by decide)
  have hce : Real.exp (-((177809 / 100000 : ℝ) ^ 2 / 4)) ≤
      (∑ m ∈ Finset.range 10, (-((177809 / 100000 : ℝ) ^ 2 / 4)) ^ m / (m.factorial : ℝ)) +
      |-((177809 / 100000 : ℝ) ^ 2 / 4)| ^ 10 * ((10 + 1 : ℕ) / ((10 : ℕ).factorial * 10)) := by
    have := (abs_sub_le_iff.mp he).1; linarith
  have hcre : (Complex.exp (((177809 / 200000 : ℝ) : ℂ) * Complex.I)).re =
      Real.cos (177809 / 200000 : ℝ) :=
    Complex.exp_ofReal_mul_I_re _
  have hcc : Real.cos (177809 / 200000 : ℝ) ≤
      ((∑ m ∈ Finset.range 10,
        (((177809 / 200000 : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re) +
      ‖((177809 / 200000 : ℝ) : ℂ) * Complex.I‖ ^ 10 *
        (((10 + 1 : ℕ) : ℝ) * (((10 : ℕ).factorial * 10 : ℝ)⁻¹)) := by
    have hr := (Complex.abs_re_le_norm _).trans hc
    rw [Complex.sub_re, hcre] at hr
    linarith [(abs_sub_le_iff.mp hr).1]
  have he_nn : 0 ≤ Real.exp (-((177809 / 100000 : ℝ) ^ 2 / 4)) := (Real.exp_pos _).le
  have hc_nn : 0 ≤ Real.cos (177809 / 200000 : ℝ) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩).le
  norm_num [Finset.sum_range_succ, Nat.factorial, Complex.norm_I, pow_succ, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re] at hce hcc
  rw [h1, h2]
  nlinarith

private lemma exists_prawitzTheta :
    ∃ θ ∈ Set.Icc (177808 / 100000 : ℝ) (177809 / 100000 : ℝ),
      Real.exp (-θ ^ 2 / 2) + Real.cos θ = 0 :=
  intermediate_value_Icc' (a := (177808 / 100000 : ℝ)) (b := (177809 / 100000 : ℝ)) (by norm_num)
    (by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) + Real.cos t)).continuousOn
    ⟨prawitz_phi_eval_hi.le, prawitz_phi_eval_lo.le⟩

/-- The unique crossover angle `θ₀ ∈ [0, π]` solving `exp (-θ₀ ^ 2 / 2) + cos θ₀ = 0`, where the
Rademacher modulus envelope switches from the Gaussian bound to the cosine bound. -/
noncomputable def prawitzTheta : ℝ :=
  exists_prawitzTheta.choose

/-- Tight five-decimal rational enclosure `1.77808 < prawitzTheta < 1.77809`. -/
theorem prawitzTheta_mem_Ioo :
    prawitzTheta ∈ Set.Ioo (177808 / 100000 : ℝ) (177809 / 100000 : ℝ) := by
  unfold prawitzTheta
  have hspec := exists_prawitzTheta.choose_spec
  refine ⟨lt_of_le_of_ne hspec.1.1 fun h ↦ ?_, lt_of_le_of_ne hspec.1.2 fun h ↦ ?_⟩
  · have hlo := prawitz_phi_eval_lo
    rw [h, hspec.2] at hlo
    linarith
  · have hhi := prawitz_phi_eval_hi
    rw [← h, hspec.2] at hhi
    linarith

/-- `prawitzTheta` lies in `[0, π]`. -/
theorem prawitzTheta_mem_Icc : prawitzTheta ∈ Set.Icc (0 : ℝ) Real.pi :=
  have h := prawitzTheta_mem_Ioo
  ⟨by linarith [h.1], by linarith [h.2, Real.pi_gt_three]⟩

/-- `prawitzTheta` is strictly positive. -/
theorem prawitzTheta_pos : 0 < prawitzTheta := by
  linarith [prawitzTheta_mem_Ioo.1]

/-- `prawitzTheta` lies strictly above `π / 2`. -/
theorem pi_div_two_lt_prawitzTheta : Real.pi / 2 < prawitzTheta := by
  linarith [prawitzTheta_mem_Ioo.1, Real.pi_lt_d4]

/-- `prawitzTheta` lies strictly below `π`. -/
theorem prawitzTheta_lt_pi : prawitzTheta < Real.pi := by
  linarith [prawitzTheta_mem_Ioo.2, Real.pi_gt_three]

/-- Defining equation `exp (-prawitzTheta ^ 2 / 2) = -cos prawitzTheta`. -/
@[simp]
theorem prawitzTheta_spec : Real.exp (-prawitzTheta ^ 2 / 2) = -Real.cos prawitzTheta := by
  unfold prawitzTheta
  linarith [exists_prawitzTheta.choose_spec.2]

/-- `prawitzTheta` is the unique root of `exp (-θ ^ 2 / 2) + cos θ = 0` in `[0, π]`. -/
theorem prawitzTheta_unique_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (heq : Real.exp (-θ ^ 2 / 2) + Real.cos θ = 0) : θ = prawitzTheta := by
  have h0 : Real.exp (-prawitzTheta ^ 2 / 2) + Real.cos prawitzTheta = 0 := by
    linarith [prawitzTheta_spec]
  exact prawitz_phi_strictAntiOn.injOn hθ prawitzTheta_mem_Icc (heq.trans h0.symm)

/-- Rademacher Gaussian-vs-product-cosine error envelope `g(v, a)`. -/
noncomputable def rademacherCharFunGap (v a : ℝ) : ℝ :=
  if a * v ≤ Real.pi / 2 then Real.exp (-v ^ 2 / 2) - (Real.cos (a * v)) ^ (1 / a ^ 2)
  else Real.exp (-v ^ 2 / 2) + 1

/-- Unfolding equation for `rademacherCharFunGap`. -/
theorem rademacherCharFunGap_def (v a : ℝ) :
    rademacherCharFunGap v a =
      if a * v ≤ Real.pi / 2 then Real.exp (-v ^ 2 / 2) - (Real.cos (a * v)) ^ (1 / a ^ 2)
      else Real.exp (-v ^ 2 / 2) + 1 := by
  rfl

/-- Rademacher characteristic-function modulus cap `h(v, a)`. -/
noncomputable def rademacherCharFunCap (v a : ℝ) : ℝ :=
  if a * v ≤ prawitzTheta then Real.exp (-v ^ 2 / 2)
  else if a * v ≤ Real.pi then (-Real.cos (a * v)) ^ (1 / a ^ 2)
  else 1

/-- Unfolding equation for `rademacherCharFunCap`. -/
theorem rademacherCharFunCap_def (v a : ℝ) :
    rademacherCharFunCap v a =
      if a * v ≤ prawitzTheta then Real.exp (-v ^ 2 / 2)
      else if a * v ≤ Real.pi then (-Real.cos (a * v)) ^ (1 / a ^ 2)
      else 1 := by
  rfl

private lemma cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-x ^ 2 / 2) := by
  rcases eq_or_lt_of_le hxpi with rfl | hx_lt
  · rw [Real.cos_pi_div_two]; exact (Real.exp_pos _).le
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.log (Real.cos t) + t ^ 2 / 2)
      (Set.Ico 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 (Real.pi / 2)) ?_
      (f' := fun t : ℝ ↦ -Real.tan t + t) ?_ ?_
    · refine ContinuousOn.add ?_ (by fun_prop)
      refine Real.continuousOn_cos.log fun t ht ↦ ?_
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
    · intro t ht; rw [interior_Ico] at ht
      have hct : Real.cos t ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cos s)) (-Real.sin t / Real.cos t) t := by
        simpa [neg_div] using (Real.hasDerivAt_cos t).log hct
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa [two_mul] using (hasDerivAt_pow 2 t).div_const 2
      exact (hd1.add hd2).hasDerivWithinAt.congr_deriv (by rw [Real.tan_eq_sin_div_cos]; ring)
    · intro t ht; rw [interior_Ico] at ht
      linarith [Real.lt_tan ht.1 ht.2]
  have hle := hanti ⟨le_rfl, Real.pi_div_two_pos⟩ ⟨hx0, hx_lt⟩ hx0
  simp only [Real.cos_zero, Real.log_one, zero_pow two_ne_zero, zero_div, add_zero] at hle
  have hcpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt⟩
  rw [← Real.exp_log hcpos]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma abs_cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hxθ : x ≤ prawitzTheta) :
    |Real.cos x| ≤ Real.exp (-x ^ 2 / 2) := by
  rcases le_or_gt x (Real.pi / 2) with hx1 | hx1
  · rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx1⟩)]
    exact cos_le_exp_neg_sq_div_two hx0 hx1
  · have hpi := prawitzTheta_lt_pi
    have hcos_neg : Real.cos x < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hx1 (by linarith [Real.pi_pos])
    rw [abs_of_neg hcos_neg]
    have hphi : 0 ≤ Real.exp (-x ^ 2 / 2) + Real.cos x := by
      have h0 : Real.exp (-prawitzTheta ^ 2 / 2) + Real.cos prawitzTheta = 0 := by
        linarith [prawitzTheta_spec]
      linarith [prawitz_phi_strictAntiOn.antitoneOn ⟨hx0, hxθ.trans hpi.le⟩
        prawitzTheta_mem_Icc hxθ]
    linarith

private lemma cos_rpow_antitone_Ico {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi / 2) :
    (Real.cos y) ^ (x / y) ^ 2 ≤ Real.cos x := by
  let N : ℝ → ℝ := fun t ↦ -t * Real.tan t - 2 * Real.log (Real.cos t)
  have hN_cont : ContinuousOn N (Set.Ico 0 (Real.pi / 2)) := by
    refine (continuousOn_id.neg.mul ?_).sub (ContinuousOn.const_mul ?_ 2)
    · have htan : ContinuousOn (fun t : ℝ ↦ Real.sin t / Real.cos t)
          (Set.Ico 0 (Real.pi / 2)) :=
        Real.continuousOn_sin.div Real.continuousOn_cos fun t ht ↦
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
      exact htan.congr fun t _ ↦ Real.tan_eq_sin_div_cos t
    · exact Real.continuousOn_cos.log fun t ht ↦
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
  have hN_anti : AntitoneOn N (Set.Ico 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 (Real.pi / 2)) hN_cont
      (f' := fun t ↦ (Real.sin (2 * t) - 2 * t) / (2 * Real.cos t ^ 2)) ?_ ?_
    · intro t ht; rw [interior_Ico] at ht
      have hct : Real.cos t ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s * Real.tan s)
          (-1 * Real.tan t + -t * (1 / Real.cos t ^ 2)) t :=
        (hasDerivAt_id t).neg.mul (Real.hasDerivAt_tan hct)
      have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.log (Real.cos s))
          (2 * (-Real.sin t / Real.cos t)) t := by
        simpa [neg_div] using ((Real.hasDerivAt_cos t).log hct).const_mul 2
      refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
      field_simp [hct]; ring
    · intro t ht; rw [interior_Ico] at ht
      have hsin : Real.sin (2 * t) < 2 * t := Real.sin_lt (by linarith [ht.1])
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hN_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), N t ≤ 0 := fun t ht ↦ by
    have h0 := hN_anti ⟨le_rfl, Real.pi_div_two_pos⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    simpa [N] using h0
  have hq_anti : AntitoneOn (fun t : ℝ ↦ Real.log (Real.cos t) / t ^ 2)
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 (Real.pi / 2)) ?_
      (f' := fun t ↦ N t / t ^ 3) ?_ ?_
    · refine ContinuousOn.div (Real.continuousOn_cos.log fun t ht ↦
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne') (by fun_prop) fun t ht ↦
        pow_ne_zero 2 ht.1.ne'
    · intro t ht; rw [interior_Ioo] at ht
      have hct : Real.cos t ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cos s)) (-Real.sin t / Real.cos t) t := by
        simpa [neg_div] using (Real.hasDerivAt_cos t).log hct
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      refine (hd1.div hd2 (pow_ne_zero 2 ht.1.ne')).hasDerivWithinAt.congr_deriv ?_
      dsimp [N]
      rw [Real.tan_eq_sin_div_cos]; field_simp [ht.1.ne', hct]
    · intro t ht; rw [interior_Ioo] at ht
      exact div_nonpos_of_nonpos_of_nonneg (hN_nonpos t ht) (pow_nonneg ht.1.le 3)
  have hq := hq_anti ⟨hx0, hxy.trans_lt hy⟩ ⟨hx0.trans_le hxy, hy⟩ hxy
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy⟩
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxy.trans_lt hy⟩
  have hy0 : 0 < y := hx0.trans_le hxy
  rw [← Real.exp_log hcx, Real.rpow_def_of_pos hcy]
  refine Real.exp_le_exp.mpr ?_
  rw [show Real.log (Real.cos y) * (x / y) ^ 2 = (Real.log (Real.cos y) / y ^ 2) * x ^ 2 by
    field_simp [hy0.ne']]
  have := mul_le_mul_of_nonneg_right hq (sq_nonneg x)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hx0.ne')] at this

private lemma neg_cos_rpow_mono_Ioc {x y : ℝ} (hx : Real.pi / 2 < x) (hxy : x ≤ y)
    (hy : y ≤ Real.pi) : -Real.cos x ≤ (-Real.cos y) ^ (x / y) ^ 2 := by
  rcases eq_or_lt_of_le hy with rfl | hy_lt
  · rw [Real.cos_pi, neg_neg, Real.one_rpow]
    linarith [Real.neg_one_le_cos x]
  have hq_mono : MonotoneOn (fun t : ℝ ↦ Real.log (-Real.cos t) / t ^ 2)
      (Set.Ioo (Real.pi / 2) Real.pi) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo (Real.pi / 2) Real.pi) ?_
      (f' := fun t ↦ (-t * Real.tan t - 2 * Real.log (-Real.cos t)) / t ^ 3) ?_ ?_
    · refine ContinuousOn.div (Real.continuousOn_cos.neg.log fun t ht ↦ ?_) (by fun_prop)
        fun t ht ↦ pow_ne_zero 2 (by linarith [Real.pi_pos, ht.1])
      exact (neg_pos.mpr
        (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [Real.pi_pos, ht.2]))).ne'
    · intro t ht; rw [interior_Ioo] at ht
      have hct : Real.cos t ≠ 0 :=
        (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [Real.pi_pos, ht.2])).ne
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (-Real.cos s))
          (-(-Real.sin t) / (-Real.cos t)) t := by
        simpa using (Real.hasDerivAt_cos t).neg.log (neg_ne_zero.mpr hct)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      refine (hd1.div hd2
        (pow_ne_zero 2 (by linarith [Real.pi_pos, ht.1]))).hasDerivWithinAt.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hct, (by linarith [Real.pi_pos, ht.1] : t ≠ 0)]
    · intro t ht; rw [interior_Ioo] at ht
      have htan : Real.tan t < 0 := by
        have ht' := Real.tan_neg_of_neg_of_pi_div_two_lt (x := t - Real.pi)
          (by linarith [ht.2]) (by linarith [ht.1])
        rwa [sub_eq_add_neg, ← Real.tan_add_pi (t + -Real.pi),
          show t + -Real.pi + Real.pi = t by ring] at ht'
      have hnc_pos : 0 < -Real.cos t :=
        neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [Real.pi_pos, ht.2]))
      have hnc_lt_one : -Real.cos t < 1 := by
        have : -1 < Real.cos t := by
          have := Real.strictAntiOn_cos
            ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2
          linarith [Real.cos_pi]
        linarith
      have hlog : Real.log (-Real.cos t) < 0 := Real.log_neg hnc_pos hnc_lt_one
      have ht0 : 0 < t := by linarith [Real.pi_pos, ht.1]
      exact div_nonneg (by nlinarith) (pow_nonneg ht0.le 3)
  have hq := hq_mono ⟨hx, hxy.trans_lt hy_lt⟩ ⟨hx.trans_le hxy, hy_lt⟩ hxy
  have hcx : 0 < -Real.cos x :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hx (by linarith [Real.pi_pos, hxy, hy_lt]))
  have hcy : 0 < -Real.cos y :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (hx.trans_le hxy)
      (by linarith [Real.pi_pos, hy_lt]))
  have hx0 : 0 < x := by linarith [Real.pi_pos]
  have hy0 : 0 < y := hx0.trans_le hxy
  rw [← Real.exp_log hcx, Real.rpow_def_of_pos hcy]
  refine Real.exp_le_exp.mpr ?_
  rw [show Real.log (-Real.cos y) * (x / y) ^ 2 = (Real.log (-Real.cos y) / y ^ 2) * x ^ 2 by
    field_simp [hy0.ne']]
  have := mul_le_mul_of_nonneg_right hq (sq_nonneg x)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hx0.ne')] at this

/-- Lower-frequency Gaussian-proximity bound for products of cosines of normalized Rademacher
weights. -/
theorem abs_prod_cos_sub_exp_le_rademacherCharFunGap {ι : Type*} [Fintype ι] {b : ι → ℝ}
    {a v : ℝ} (ha : 0 < a) (hb_sum : ∑ i, b i ^ 2 = 1) (hb_le : ∀ i, |b i| ≤ a)
    (hv : 0 ≤ v) :
    |∏ i, Real.cos (b i * v) - Real.exp (-v ^ 2 / 2)| ≤ rademacherCharFunGap v a := by
  rw [rademacherCharFunGap_def]
  split_ifs with hav
  · have hcos_nn : ∀ i, 0 ≤ Real.cos (b i * v) := fun i ↦ by
      rw [← Real.cos_abs (b i * v), abs_mul, abs_of_nonneg hv]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_div_two_pos, mul_nonneg (abs_nonneg (b i)) hv],
          (mul_le_mul_of_nonneg_right (hb_le i) hv).trans hav⟩
    have hprod_pos : 0 ≤ ∏ i, Real.cos (b i * v) :=
      Finset.prod_nonneg fun i _ ↦ hcos_nn i
    have h_upper : ∏ i, Real.cos (b i * v) ≤ Real.exp (-v ^ 2 / 2) := by
      have hle : ∀ i, Real.cos (b i * v) ≤ Real.exp (-(b i * v) ^ 2 / 2) := fun i ↦ by
        rw [← Real.cos_abs (b i * v), abs_mul, abs_of_nonneg hv, ← sq_abs (b i * v), abs_mul,
          abs_of_nonneg hv]
        exact cos_le_exp_neg_sq_div_two (mul_nonneg (abs_nonneg (b i)) hv)
          ((mul_le_mul_of_nonneg_right (hb_le i) hv).trans hav)
      refine (Finset.prod_le_prod₀ (fun i _ ↦ hcos_nn i) (fun i _ ↦ hle i)).trans ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum : ∑ i, -(b i * v) ^ 2 / 2 = -v ^ 2 / 2 := by
        calc ∑ i, -(b i * v) ^ 2 / 2 = ∑ i, b i ^ 2 * (-v ^ 2 / 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i, b i ^ 2) * (-v ^ 2 / 2) := (Finset.sum_mul _ _ _).symm
          _ = -v ^ 2 / 2 := by rw [hb_sum, one_mul]
      rw [hsum]
    have h_lower : (Real.cos (a * v)) ^ (1 / a ^ 2) ≤ ∏ i, Real.cos (b i * v) := by
      rcases eq_or_lt_of_le hav with hav_eq | hav_lt
      · rw [hav_eq, Real.cos_pi_div_two, Real.zero_rpow (by positivity)]
        exact hprod_pos
      · have hcy : 0 < Real.cos (a * v) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg ha.le hv], hav_lt⟩
        have h_term : ∀ i, (Real.cos (a * v)) ^ ((b i / a) ^ 2) ≤ Real.cos (b i * v) := fun i ↦ by
          rcases eq_or_lt_of_le (abs_nonneg (b i)) with hbi0 | hbi_pos
          · have hb0 : b i = 0 := abs_eq_zero.mp hbi0.symm
            simp [hb0]
          · rcases eq_or_lt_of_le hv with rfl | hv_pos
            · simp
            · rw [← Real.cos_abs (b i * v), abs_mul, abs_of_pos hv_pos]
              have hxy : |b i| * v ≤ a * v := mul_le_mul_of_nonneg_right (hb_le i) hv_pos.le
              have hdiv : (b i / a) ^ 2 = (|b i| * v / (a * v)) ^ 2 := by
                rw [mul_div_mul_right _ _ hv_pos.ne', div_pow, div_pow, sq_abs]
              rw [hdiv]
              exact cos_rpow_antitone_Ico (mul_pos hbi_pos hv_pos) hxy hav_lt
        have hpow_sum : (Real.cos (a * v)) ^ (1 / a ^ 2) =
            ∏ i, (Real.cos (a * v)) ^ ((b i / a) ^ 2) := by
          rw [← Real.rpow_sum_of_pos hcy]
          congr 1
          simp_rw [div_pow]
          rw [← Finset.sum_div, hb_sum]
        rw [hpow_sum]
        exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos hcy _).le) fun i _ ↦ h_term i
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hprod_abs : |∏ i, Real.cos (b i * v)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
    have hexp_abs : |Real.exp (-v ^ 2 / 2)| = Real.exp (-v ^ 2 / 2) :=
      abs_of_pos (Real.exp_pos _)
    linarith [abs_sub (∏ i, Real.cos (b i * v)) (Real.exp (-v ^ 2 / 2)), hprod_abs, hexp_abs]

/-- Uniform modulus cap for products of cosines of normalized Rademacher frequencies. -/
theorem abs_prod_cos_le_rademacherCharFunCap {ι : Type*} [Fintype ι] {b : ι → ℝ} {a v : ℝ}
    (ha : 0 < a) (hb_sum : ∑ i, b i ^ 2 = 1) (hb_le : ∀ i, |b i| ≤ a) (hv : 0 ≤ v) :
    |∏ i, Real.cos (b i * v)| ≤ rademacherCharFunCap v a := by
  rw [rademacherCharFunCap_def]
  split_ifs with hθ hpi
  · have h_term : ∀ i, |Real.cos (b i * v)| ≤ Real.exp (-(b i * v) ^ 2 / 2) := fun i ↦ by
      rw [← Real.cos_abs (b i * v), abs_mul, abs_of_nonneg hv, ← sq_abs (b i * v), abs_mul,
        abs_of_nonneg hv]
      exact abs_cos_le_exp_neg_sq_div_two (mul_nonneg (abs_nonneg (b i)) hv)
        ((mul_le_mul_of_nonneg_right (hb_le i) hv).trans hθ)
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ h_term i).trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum : ∑ i, -(b i * v) ^ 2 / 2 = -v ^ 2 / 2 := by
      calc ∑ i, -(b i * v) ^ 2 / 2 = ∑ i, b i ^ 2 * (-v ^ 2 / 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i, b i ^ 2) * (-v ^ 2 / 2) := (Finset.sum_mul _ _ _).symm
        _ = -v ^ 2 / 2 := by rw [hb_sum, one_mul]
    rw [hsum]
  · have hθ_lt : prawitzTheta < a * v := lt_of_not_ge hθ
    have hpi_lt : Real.pi / 2 < a * v := pi_div_two_lt_prawitzTheta.trans hθ_lt
    have hv_pos : 0 < v := by
      by_contra hv0
      have hv_eq : v = 0 := le_antisymm (not_lt.mp hv0) hv
      rw [hv_eq, mul_zero] at hpi_lt
      linarith [Real.pi_div_two_pos]
    have hcy : 0 < -Real.cos (a * v) :=
      neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hpi_lt (by linarith [Real.pi_pos, hpi]))
    have hphi : Real.exp (-(a * v) ^ 2 / 2) ≤ -Real.cos (a * v) := by
      have h0 : Real.exp (-prawitzTheta ^ 2 / 2) + Real.cos prawitzTheta = 0 := by
        linarith [prawitzTheta_spec]
      have hle := prawitz_phi_strictAntiOn.antitoneOn prawitzTheta_mem_Icc
        ⟨(pi_div_two_lt_prawitzTheta.trans' Real.pi_div_two_pos).le.trans hθ_lt.le, hpi⟩
        hθ_lt.le
      linarith
    have h_term : ∀ i, |Real.cos (b i * v)| ≤ (-Real.cos (a * v)) ^ ((b i / a) ^ 2) := fun i ↦ by
      rw [← Real.cos_abs (b i * v), abs_mul, abs_of_pos hv_pos]
      rcases le_or_gt (|b i| * v) prawitzTheta with h1 | h1
      · refine (abs_cos_le_exp_neg_sq_div_two (mul_nonneg (abs_nonneg (b i)) hv_pos.le) h1).trans ?_
        have hexp_eq : Real.exp (-(|b i| * v) ^ 2 / 2) =
            (Real.exp (-(a * v) ^ 2 / 2)) ^ ((b i / a) ^ 2) := by
          rw [← Real.exp_mul]; congr 1
          rw [mul_pow, sq_abs]
          field_simp [ha.ne']
        rw [hexp_eq]
        exact Real.rpow_le_rpow (Real.exp_pos _).le hphi (sq_nonneg _)
      · have hpi2 : Real.pi / 2 < |b i| * v := pi_div_two_lt_prawitzTheta.trans h1
        have hxy : |b i| * v ≤ a * v := mul_le_mul_of_nonneg_right (hb_le i) hv_pos.le
        have hcn : Real.cos (|b i| * v) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hpi2 (by linarith [Real.pi_pos, hxy, hpi])
        have hdiv : (b i / a) ^ 2 = (|b i| * v / (a * v)) ^ 2 := by
          rw [mul_div_mul_right _ _ hv_pos.ne', div_pow, div_pow, sq_abs]
        rw [abs_of_neg hcn, hdiv]
        exact neg_cos_rpow_mono_Ioc hpi2 hxy hpi
    have hpow_sum : (-Real.cos (a * v)) ^ (1 / a ^ 2) =
        ∏ i, (-Real.cos (a * v)) ^ ((b i / a) ^ 2) := by
      rw [← Real.rpow_sum_of_pos hcy]; congr 1
      simp_rw [div_pow]
      rw [← Finset.sum_div, hb_sum]
    rw [Finset.abs_prod, hpow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ h_term i
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)

/-! ### 2. Rademacher Prawitz envelope functional, monotonicity, and tail lower bounds -/

/-- Prawitz-type Rademacher tail lower bound functional `F(a, x, T, q)`. -/
noncomputable def rademacherPrawitzBound (a x T q : ℝ) : ℝ :=
  1 / 2 -
    (∫ u in (0 : ℝ)..q, |prawitzKernel u x T| * rademacherCharFunGap (T * u) a) -
    (∫ u in q..1, |prawitzKernel u x T| * rademacherCharFunCap (T * u) a) -
    (∫ u in (0 : ℝ)..q, prawitzKernel u x T * Real.exp (-(T * u) ^ 2 / 2))

/-- Unfolding equation for `rademacherPrawitzBound`. -/
theorem rademacherPrawitzBound_def (a x T q : ℝ) :
    rademacherPrawitzBound a x T q =
      1 / 2 -
        (∫ u in (0 : ℝ)..q, |prawitzKernel u x T| * rademacherCharFunGap (T * u) a) -
        (∫ u in q..1, |prawitzKernel u x T| * rademacherCharFunCap (T * u) a) -
        (∫ u in (0 : ℝ)..q, prawitzKernel u x T * Real.exp (-(T * u) ^ 2 / 2)) := by
  rfl

private lemma rademacherCharFunGap_monotoneOn_Ioi {v : ℝ} (hv : 0 ≤ v) :
    MonotoneOn (fun a ↦ rademacherCharFunGap v a) (Set.Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ h₁₂
  dsimp only
  rw [rademacherCharFunGap_def, rademacherCharFunGap_def]
  have ha₁v : a₁ * v ≤ a₂ * v := mul_le_mul_of_nonneg_right h₁₂ hv
  have ha₁_pos : 0 < a₁ := ha₁
  have ha₂_pos : 0 < a₂ := ha₂
  by_cases h1 : a₁ * v ≤ Real.pi / 2
  · by_cases h2 : a₂ * v ≤ Real.pi / 2
    · simp only [h1, h2, ↓reduceIte]
      have hcos1 : 0 ≤ Real.cos (a₁ * v) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_div_two_pos, mul_nonneg ha₁_pos.le hv], h1⟩
      have hbase : (Real.cos (a₂ * v)) ^ (1 / a₂ ^ 2) ≤ (Real.cos (a₁ * v)) ^ (1 / a₁ ^ 2) := by
        rcases eq_or_lt_of_le hv with rfl | hv_pos
        · simp
        · rcases eq_or_lt_of_le h2 with h2eq | h2lt
          · rw [h2eq, Real.cos_pi_div_two, Real.zero_rpow (by positivity)]
            exact Real.rpow_nonneg hcos1 _
          · have hcos2 : 0 < Real.cos (a₂ * v) :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos ha₂_pos hv_pos], h2lt⟩
            have hstep := cos_rpow_antitone_Ico (mul_pos ha₁_pos hv_pos) ha₁v h2lt
            have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hcos2.le _) hstep
              (by positivity : 0 ≤ 1 / a₁ ^ 2)
            rwa [← Real.rpow_mul hcos2.le,
              show (a₁ * v / (a₂ * v)) ^ 2 * (1 / a₁ ^ 2) = 1 / a₂ ^ 2 by
                field_simp [ha₁_pos.ne', ha₂_pos.ne', hv_pos.ne']] at hrpow
      linarith
    · simp only [h1, h2, ↓reduceIte]
      have hnn : 0 ≤ (Real.cos (a₁ * v)) ^ (1 / a₁ ^ 2) :=
        Real.rpow_nonneg
          (Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_div_two_pos, mul_nonneg ha₁_pos.le hv], h1⟩) _
      linarith
  · have h2 : ¬a₂ * v ≤ Real.pi / 2 := fun h ↦ h1 (ha₁v.trans h)
    simp [h1, h2]

private lemma rademacherCharFunCap_monotoneOn_Ioi {v : ℝ} (hv : 0 ≤ v) :
    MonotoneOn (fun a ↦ rademacherCharFunCap v a) (Set.Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ h₁₂
  dsimp only
  rw [rademacherCharFunCap_def, rademacherCharFunCap_def]
  have ha₁v : a₁ * v ≤ a₂ * v := mul_le_mul_of_nonneg_right h₁₂ hv
  have ha₁_pos : 0 < a₁ := ha₁
  have ha₂_pos : 0 < a₂ := ha₂
  have hexp_le1 : Real.exp (-v ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  by_cases h1 : a₁ * v ≤ prawitzTheta
  · by_cases h2 : a₂ * v ≤ prawitzTheta
    · simp [h1, h2]
    · by_cases h3 : a₂ * v ≤ Real.pi
      · simp only [h1, h2, h3, ↓reduceIte]
        have hθ2 : prawitzTheta < a₂ * v := lt_of_not_ge h2
        have hphi2 : Real.exp (-(a₂ * v) ^ 2 / 2) ≤ -Real.cos (a₂ * v) := by
          have h0 : Real.exp (-prawitzTheta ^ 2 / 2) + Real.cos prawitzTheta = 0 := by
            linarith [prawitzTheta_spec]
          have hanti := prawitz_phi_strictAntiOn.antitoneOn prawitzTheta_mem_Icc
            ⟨by linarith [prawitzTheta_pos, hθ2], h3⟩ hθ2.le
          linarith
        have heq : Real.exp (-v ^ 2 / 2) = (Real.exp (-(a₂ * v) ^ 2 / 2)) ^ (1 / a₂ ^ 2) := by
          rw [← Real.exp_mul]; congr 1
          field_simp [ha₂_pos.ne']
        rw [heq]
        exact Real.rpow_le_rpow (Real.exp_pos _).le hphi2 (by positivity)
      · simp only [h1, h2, h3, ↓reduceIte]
        exact hexp_le1
  · have h2 : ¬a₂ * v ≤ prawitzTheta := fun h ↦ h1 (ha₁v.trans h)
    have hθ1 : prawitzTheta < a₁ * v := lt_of_not_ge h1
    have hpi1 : Real.pi / 2 < a₁ * v := pi_div_two_lt_prawitzTheta.trans hθ1
    by_cases h3 : a₁ * v ≤ Real.pi
    · have hnc1 : 0 ≤ -Real.cos (a₁ * v) :=
        (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hpi1
          (by linarith [Real.pi_pos, h3]))).le
      by_cases h4 : a₂ * v ≤ Real.pi
      · simp only [h1, h2, h3, h4, ↓reduceIte]
        have hnc2 : 0 ≤ -Real.cos (a₂ * v) :=
          (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (hpi1.trans_le ha₁v)
            (by linarith [Real.pi_pos, h4]))).le
        have hnc_le : -Real.cos (a₁ * v) ≤ -Real.cos (a₂ * v) := by
          have hcos_le : Real.cos (a₂ * v) ≤ Real.cos (a₁ * v) :=
            Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_div_two_pos, hpi1], h3⟩
              ⟨by linarith [Real.pi_div_two_pos, hpi1, ha₁v], h4⟩ ha₁v
          linarith
        have hstep1 : (-Real.cos (a₁ * v)) ^ (1 / a₁ ^ 2) ≤ (-Real.cos (a₂ * v)) ^ (1 / a₁ ^ 2) :=
          Real.rpow_le_rpow hnc1 hnc_le (by positivity)
        have hstep2 : (-Real.cos (a₂ * v)) ^ (1 / a₁ ^ 2) ≤ (-Real.cos (a₂ * v)) ^ (1 / a₂ ^ 2) :=
          Real.rpow_le_rpow_of_exponent_ge' hnc2 (by linarith [Real.neg_one_le_cos (a₂ * v)])
            (by positivity)
            (one_div_le_one_div_of_le (sq_pos_of_pos ha₁_pos) (sq_le_sq' (by linarith) h₁₂))
        exact hstep1.trans hstep2
      · simp only [h1, h2, h3, h4, ↓reduceIte]
        exact Real.rpow_le_one hnc1 (by linarith [Real.neg_one_le_cos (a₁ * v)]) (by positivity)
    · have h4 : ¬a₂ * v ≤ Real.pi := fun h ↦ h3 (ha₁v.trans h)
      simp [h1, h2, h3, h4]

private lemma intervalIntegrable_rademacherCharFunGap (x T a q : ℝ) (ha : 0 < a) (hT : 0 ≤ T)
    (hq : q ∈ Set.Icc 0 1) :
    IntervalIntegrable (fun u ↦ |prawitzKernel u x T| * rademacherCharFunGap (T * u) a)
      volume 0 q := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_prawitzKernel x T)
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have h_meas : Measurable fun u ↦ |prawitzKernel u x T| * rademacherCharFunGap (T * u) a := by
    have hk : Measurable fun u ↦ |prawitzKernel u x T| :=
      continuous_abs.measurable.comp
        (measurable_prawitzKernel.comp
          (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
    have hg : Measurable fun u ↦ rademacherCharFunGap (T * u) a := by
      unfold rademacherCharFunGap
      exact Measurable.ite
        (measurableSet_le (measurable_const.mul (measurable_const.mul measurable_id))
          measurable_const)
        (by fun_prop) (by fun_prop)
    exact hk.mul hg
  refine IntervalIntegrable.mono_fun'
    (intervalIntegrable_const (c := C * 2)) h_meas.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with u hu
  rw [Set.uIoc_of_le hq.1] at hu
  have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hq.2⟩
  have hK : |prawitzKernel u x T| ≤ C := (hC₀ u huIcc).trans (le_max_left _ _)
  have hg_le : |rademacherCharFunGap (T * u) a| ≤ 2 := by
    rw [rademacherCharFunGap_def]
    split_ifs with hav
    · have haTu : 0 ≤ a * (T * u) := mul_nonneg ha.le (mul_nonneg hT hu.1.le)
      have hc : 0 ≤ Real.cos (a * (T * u)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hav⟩
      have hr_nn : 0 ≤ (Real.cos (a * (T * u))) ^ (1 / a ^ 2) := Real.rpow_nonneg hc _
      have hr_le : (Real.cos (a * (T * u))) ^ (1 / a ^ 2) ≤ 1 :=
        Real.rpow_le_one hc (Real.cos_le_one _) (by positivity)
      have he_pos : 0 < Real.exp (-(T * u) ^ 2 / 2) := Real.exp_pos _
      have he_le : Real.exp (-(T * u) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_le]; constructor <;> linarith
    · have he_pos : 0 < Real.exp (-(T * u) ^ 2 / 2) := Real.exp_pos _
      have he_le : Real.exp (-(T * u) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_of_pos (by linarith)]; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  exact mul_le_mul hK hg_le (abs_nonneg _) hC

private lemma intervalIntegrable_rademacherCharFunCap (x T a q : ℝ) (ha : 0 < a)
    (hq : q ∈ Set.Icc 0 1) :
    IntervalIntegrable (fun u ↦ |prawitzKernel u x T| * rademacherCharFunCap (T * u) a)
      volume q 1 := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_prawitzKernel x T)
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have h_meas : Measurable fun u ↦ |prawitzKernel u x T| * rademacherCharFunCap (T * u) a := by
    have hk : Measurable fun u ↦ |prawitzKernel u x T| :=
      continuous_abs.measurable.comp
        (measurable_prawitzKernel.comp
          (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
    have hh : Measurable fun u ↦ rademacherCharFunCap (T * u) a := by
      unfold rademacherCharFunCap
      exact Measurable.ite
        (measurableSet_le (measurable_const.mul (measurable_const.mul measurable_id))
          measurable_const)
        (by fun_prop)
        (Measurable.ite
          (measurableSet_le (measurable_const.mul (measurable_const.mul measurable_id))
            measurable_const)
          (by fun_prop) measurable_const)
    exact hk.mul hh
  refine IntervalIntegrable.mono_fun'
    (intervalIntegrable_const (c := C)) h_meas.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with u hu
  rw [Set.uIoc_of_le hq.2] at hu
  have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.trans hu.1.le, hu.2⟩
  have hK : |prawitzKernel u x T| ≤ C := (hC₀ u huIcc).trans (le_max_left _ _)
  have hh_le : |rademacherCharFunCap (T * u) a| ≤ 1 := by
    rw [rademacherCharFunCap_def]
    split_ifs with h1 h2
    · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    · have hθ : prawitzTheta < a * (T * u) := lt_of_not_ge h1
      have hnc : 0 ≤ -Real.cos (a * (T * u)) :=
        (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (pi_div_two_lt_prawitzTheta.trans hθ)
          (by linarith [Real.pi_pos, h2]))).le
      rw [abs_of_nonneg (Real.rpow_nonneg hnc _)]
      exact Real.rpow_le_one hnc (by linarith [Real.neg_one_le_cos (a * (T * u))]) (by positivity)
    · norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  simpa using mul_le_mul hK hh_le (abs_nonneg _) hC

/-- For fixed threshold `x`, bandwidth `T > 0`, and split point `q ∈ [0, 1]`, the Rademacher
Prawitz tail bound `a ↦ rademacherPrawitzBound a x T q` is antitone on `(0, ∞)`. -/
theorem antitoneOn_rademacherPrawitzBound (x : ℝ) {T q : ℝ} (hT : 0 < T)
    (hq : q ∈ Set.Icc 0 1) :
    AntitoneOn (fun a ↦ rademacherPrawitzBound a x T q) (Set.Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ h₁₂
  dsimp only
  rw [rademacherPrawitzBound_def, rademacherPrawitzBound_def]
  have hgap : (∫ u in (0 : ℝ)..q, |prawitzKernel u x T| * rademacherCharFunGap (T * u) a₁) ≤
      ∫ u in (0 : ℝ)..q, |prawitzKernel u x T| * rademacherCharFunGap (T * u) a₂ := by
    refine intervalIntegral.integral_mono_on hq.1
      (intervalIntegrable_rademacherCharFunGap x T a₁ q ha₁ hT.le hq)
      (intervalIntegrable_rademacherCharFunGap x T a₂ q ha₂ hT.le hq) fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (rademacherCharFunGap_monotoneOn_Ioi (mul_nonneg hT.le hu.1) ha₁ ha₂ h₁₂) (abs_nonneg _)
  have hcap : (∫ u in q..1, |prawitzKernel u x T| * rademacherCharFunCap (T * u) a₁) ≤
      ∫ u in q..1, |prawitzKernel u x T| * rademacherCharFunCap (T * u) a₂ := by
    refine intervalIntegral.integral_mono_on hq.2
      (intervalIntegrable_rademacherCharFunCap x T a₁ q ha₁ hq)
      (intervalIntegrable_rademacherCharFunCap x T a₂ q ha₂ hq) fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (rademacherCharFunCap_monotoneOn_Ioi (mul_nonneg hT.le (hq.1.trans hu.1)) ha₁ ha₂ h₁₂)
      (abs_nonneg _)
  linarith

/-- **Prawitz's Rademacher tail lower bound**: for any finite family of independent Rademacher
variables `ε i` on a probability space `(Ω, P)` and normalized weights `∑ i, b i ^ 2 = 1` with
`∀ i, |b i| ≤ a` (`0 < a`), `rademacherPrawitzBound a x T q ≤ P.real {ω | x < ∑ i, b i * ε i ω}`
for every `q ∈ [0, 1]`, `T > 0`, and `x ∈ ℝ`. -/
theorem rademacherPrawitzBound_le_measureReal_Ioi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (ε : ι → Ω → ℝ) (h_indep : iIndepFun ε P)
    (h_rad : ∀ i, P.map (ε i) = TauCeti.Probability.rademacherMeasure) {b : ι → ℝ} {a : ℝ}
    (ha : 0 < a) (hb_sum : ∑ i, b i ^ 2 = 1) (hb_le : ∀ i, |b i| ≤ a) (x : ℝ)
    {T q : ℝ} (hT : 0 < T) (hq : q ∈ Set.Icc 0 1) :
    rademacherPrawitzBound a x T q ≤ P.real {ω | x < ∑ i, b i * ε i ω} := by
  let S : Ω → ℝ := fun ω ↦ ∑ i, b i * ε i ω
  have hε_aem : ∀ i, AEMeasurable (ε i) P := fun i ↦
    TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (h_rad i)
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hε_aem i).const_mul (b i)
  let μ : Measure ℝ := P.map S
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have h_scaled_indep : iIndepFun (fun i ω ↦ b i * ε i ω) P :=
    h_indep.comp (fun i y ↦ b i * y) (fun i ↦ measurable_const.mul measurable_id)
  have h_charFun : ∀ t : ℝ, charFun μ t = ∏ i, (Real.cos (b i * t) : ℂ) := fun t ↦ by
    have h_map := congrFun
      (h_scaled_indep.charFun_map_fun_sum_eq_prod (fun i ↦ (hε_aem i).const_mul (b i))) t
    change charFun (P.map S) t = _
    rw [h_map, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcomp : P.map (fun ω ↦ b i * ε i ω) = (P.map (ε i)).map (b i * ·) :=
      ((measurable_const_mul (b i)).aemeasurable.map_map_of_aemeasurable (hε_aem i)).symm
    rw [hcomp, h_rad i, MeasureTheory.charFun_map_mul,
      TauCeti.Probability.charFun_rademacherMeasure, mul_comm]
  have hμ_neg_eq : μ.neg = μ.map ((-1 : ℝ) * ·) := by
    ext s hs
    rw [Measure.neg_apply, Measure.map_apply (measurable_const_mul (-1)) hs]
    congr 1; ext y; simp
  have hμ_neg_fin : IsFiniteMeasure μ.neg := by
    rw [hμ_neg_eq]
    have hprob : IsProbabilityMeasure (μ.map ((-1 : ℝ) * ·)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_const_mul (-1)).aemeasurable).mpr hμ_prob
    infer_instance
  have h_neg_inv : μ.IsNegInvariant := by
    refine ⟨Measure.ext_of_charFun ?_⟩
    ext t
    rw [hμ_neg_eq, MeasureTheory.charFun_map_mul, h_charFun (-1 * t), h_charFun t]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show b i * (-1 * t) = -(b i * t) by ring, Real.cos_neg]
  have hprawitz := le_measureReal_Ioi_of_isNegInvariant μ x hT
  have h_tail : μ.real (Set.Ioi x) = P.real {ω | x < S ω} := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      Measure.map_apply_of_aemeasurable hS_aem measurableSet_Ioi]
    rfl
  rw [h_tail] at hprawitz
  have h_char_re : ∀ u : ℝ, (charFun μ (T * u)).re = ∏ i, Real.cos (b i * (T * u)) := fun u ↦ by
    rw [h_charFun (T * u)]
    have : ∏ i, ((Real.cos (b i * (T * u)) : ℝ) : ℂ) =
        ((∏ i, Real.cos (b i * (T * u)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have h_cont_re : Continuous fun u ↦ (charFun μ (T * u)).re := by
    simp_rw [h_char_re]; fun_prop
  have hi_tot : IntervalIntegrable (fun u ↦ prawitzKernel u x T * (charFun μ (T * u)).re)
      volume 0 1 :=
    ((continuousOn_prawitzKernel x T).mul h_cont_re.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hi_0q : IntervalIntegrable (fun u ↦ prawitzKernel u x T * (charFun μ (T * u)).re)
      volume 0 q := hi_tot.mono_set (by
        rw [Set.uIcc_of_le hq.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl hq.2)
  have hi_q1 : IntervalIntegrable (fun u ↦ prawitzKernel u x T * (charFun μ (T * u)).re)
      volume q 1 := hi_tot.mono_set (by
        rw [Set.uIcc_of_le hq.2, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hq.1 le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0q hi_q1
  have hi_gauss : IntervalIntegrable (fun u ↦ prawitzKernel u x T * Real.exp (-(T * u) ^ 2 / 2))
      volume 0 q :=
    ((continuousOn_prawitzKernel x T).mono
      (Set.Icc_subset_Icc le_rfl hq.2) |>.mul (by fun_prop : Continuous _).continuousOn).mono
      (by rw [Set.uIcc_of_le hq.1]) |>.intervalIntegrable
  have h_b1 : (∫ u in (0 : ℝ)..q, prawitzKernel u x T * (charFun μ (T * u)).re) ≤
      (∫ u in (0 : ℝ)..q, prawitzKernel u x T * Real.exp (-(T * u) ^ 2 / 2)) +
      ∫ u in (0 : ℝ)..q, |prawitzKernel u x T| * rademacherCharFunGap (T * u) a := by
    rw [← intervalIntegral.integral_add hi_gauss
      (intervalIntegrable_rademacherCharFunGap x T a q ha hT.le hq)]
    refine intervalIntegral.integral_mono_on hq.1 hi_0q
      (hi_gauss.add (intervalIntegrable_rademacherCharFunGap x T a q ha hT.le hq)) fun u hu ↦ ?_
    rw [h_char_re u]
    have hgap :=
      abs_prod_cos_sub_exp_le_rademacherCharFunGap ha hb_sum hb_le (mul_nonneg hT.le hu.1)
    have hprod_le : prawitzKernel u x T * (∏ i, Real.cos (b i * (T * u)) -
        Real.exp (-(T * u) ^ 2 / 2)) ≤ |prawitzKernel u x T| * rademacherCharFunGap (T * u) a :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hgap (abs_nonneg _))
    linarith
  have h_b2 : (∫ u in q..1, prawitzKernel u x T * (charFun μ (T * u)).re) ≤
      ∫ u in q..1, |prawitzKernel u x T| * rademacherCharFunCap (T * u) a := by
    refine intervalIntegral.integral_mono_on hq.2 hi_q1
      (intervalIntegrable_rademacherCharFunCap x T a q ha hq) fun u hu ↦ ?_
    rw [h_char_re u]
    have hcap := abs_prod_cos_le_rademacherCharFunCap ha hb_sum hb_le
      (mul_nonneg hT.le (hq.1.trans hu.1))
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hcap (abs_nonneg _))
  rw [rademacherPrawitzBound_def]
  linarith [hprawitz, hsplit, h_b1, h_b2]

/-- Evaluation coordinates pushed forward by `CommunicationComplexity.boolSign` under
`uniformBoolCubeMeasure ι` are mutually independent. -/
theorem iIndepFun_boolSign_eval_uniformBoolCubeMeasure (ι : Type*) [Fintype ι] :
    iIndepFun (fun (i : ι) (x : ι → Bool) ↦ CommunicationComplexity.boolSign (x i))
      (uniformBoolCubeMeasure ι) :=
  (iIndepFun_eval_uniformBoolCubeMeasure ι).comp
    (fun _ b ↦ CommunicationComplexity.boolSign b) (fun _ ↦ measurable_of_finite _)

/-- Each coordinate `x ↦ boolSign (x i)` has law `TauCeti.Probability.rademacherMeasure` under
`uniformBoolCubeMeasure ι`. -/
theorem map_boolSign_eval_uniformBoolCubeMeasure (ι : Type*) [Fintype ι] (i : ι) :
    (uniformBoolCubeMeasure ι).map (fun x : ι → Bool ↦ CommunicationComplexity.boolSign (x i)) =
      TauCeti.Probability.rademacherMeasure := by
  classical
  have hmp : Measure.map (fun x : ι → Bool ↦ x i) (uniformBoolCubeMeasure ι) =
      Measure.uniformOfFinset (Finset.univ : Finset Bool) :=
    (measurePreserving_eval_uniformBoolCubeMeasure (ι := ι) i).map_eq
  have hmap_comp :
      (uniformBoolCubeMeasure ι).map (fun x : ι → Bool ↦ CommunicationComplexity.boolSign (x i)) =
        ((uniformBoolCubeMeasure ι).map (fun x : ι → Bool ↦ x i)).map
          CommunicationComplexity.boolSign :=
    (Measure.map_map (μ := uniformBoolCubeMeasure ι) (g := CommunicationComplexity.boolSign)
      (f := fun x : ι → Bool ↦ x i) (measurable_of_finite _) (measurable_pi_apply i)).symm
  rw [hmap_comp, hmp, TauCeti.Probability.rademacherMeasure_eq]
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, Measure.uniformOfFinset_apply]
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [Finset.card_univ, Fintype.card_bool, huniv]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s
  · simp [h1, hm1, Finset.filter_insert, Finset.filter_singleton,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      div_eq_mul_inv, two_mul]
  · simp [h1, hm1, Finset.filter_insert, Finset.filter_singleton,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      div_eq_mul_inv]
  · simp [h1, hm1, Finset.filter_insert, Finset.filter_singleton,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      div_eq_mul_inv]
  · simp [h1, hm1, Finset.filter_insert, Finset.filter_singleton,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]

/-- **Rademacher Prawitz bound on the uniform Boolean hypercube**: specialization of
`rademacherPrawitzBound_le_measureReal_Ioi` to `uniformBoolCubeMeasure ι` and
`CommunicationComplexity.boolSign`. -/
theorem rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi {ι : Type*} [Fintype ι]
    {b : ι → ℝ} {a : ℝ} (ha : 0 < a) (hb_sum : ∑ i, b i ^ 2 = 1) (hb_le : ∀ i, |b i| ≤ a)
    (x : ℝ) {T q : ℝ} (hT : 0 < T) (hq : q ∈ Set.Icc 0 1) :
    rademacherPrawitzBound a x T q ≤
      (uniformBoolCubeMeasure ι).real
        {ω | x < ∑ i, b i * CommunicationComplexity.boolSign (ω i)} :=
  rademacherPrawitzBound_le_measureReal_Ioi (uniformBoolCubeMeasure ι)
    (fun i ω ↦ CommunicationComplexity.boolSign (ω i))
    (iIndepFun_boolSign_eval_uniformBoolCubeMeasure ι)
    (map_boolSign_eval_uniformBoolCubeMeasure ι) ha hb_sum hb_le x hT hq

/-! ### 3. Universal upper bound and `sSup` nonnegativity -/

/-- For every `a > 0`, threshold `x`, bandwidth `T > 0`, and split point `q ∈ [0, 1]`,
`rademacherPrawitzBound a x T q ≤ 1`. -/
theorem rademacherPrawitzBound_le_one {a : ℝ} (ha : 0 < a) (x : ℝ) {T q : ℝ}
    (hT : 0 < T) (hq : q ∈ Set.Icc 0 1) :
    rademacherPrawitzBound a x T q ≤ 1 := by
  let m : ℕ := max 1 ⌈1 / a ^ 2⌉₊
  have hm_pos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 ⌈1 / a ^ 2⌉₊))
  have hm_ge : 1 / a ^ 2 ≤ (m : ℝ) := by
    calc 1 / a ^ 2 ≤ (⌈1 / a ^ 2⌉₊ : ℝ) := Nat.le_ceil (1 / a ^ 2)
      _ ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 1 ⌈1 / a ^ 2⌉₊)
  let b : Fin m → ℝ := fun _ ↦ 1 / Real.sqrt m
  have hb_sum : ∑ i : Fin m, b i ^ 2 = 1 := by
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      inv_pow, Real.sq_sqrt hm_pos.le]
    exact mul_inv_cancel₀ hm_pos.ne'
  have hb_le : ∀ i : Fin m, |b i| ≤ a := fun _ ↦ by
    have hpos : 0 ≤ 1 / Real.sqrt m := by positivity
    rw [abs_of_nonneg hpos]
    have hsq : (1 / Real.sqrt m) ^ 2 ≤ a ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      calc 1 / (m : ℝ) ≤ 1 / (1 / a ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hm_ge
        _ = a ^ 2 := one_div_one_div (a ^ 2)
    nlinarith [ha]
  refine (rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi
    (ι := Fin m) (b := b) ha hb_sum hb_le x hT hq).trans ?_
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- The supremum of `rademacherPrawitzBound a x T q` over `T > 0` and `q ∈ [0, 1]` is always
nonnegative (`≥ 0`), realized in the vanishing-bandwidth limit `T → 0⁺` at `q = 0`. -/
theorem le_sSup_rademacherPrawitzBound_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ sSup {y : ℝ | ∃ T > 0, ∃ q ∈ Set.Icc (0 : ℝ) 1, y = rademacherPrawitzBound a x T q} := by
  let S : Set ℝ := {y : ℝ | ∃ T > 0, ∃ q ∈ Set.Icc (0 : ℝ) 1, y = rademacherPrawitzBound a x T q}
  change 0 ≤ sSup S
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro y ⟨T, hT, q, hq, rfl⟩
    exact rademacherPrawitzBound_le_one ha x hT hq
  let G : ℝ → ℝ → ℝ := fun T u ↦
    |prawitzKernel (max 0 (min 1 u)) x T| * Real.exp (-(T * u) ^ 2 / 2)
  have hG_cont : Continuous (Function.uncurry G) := by
    have hk : Continuous fun p : ℝ × ℝ ↦ prawitzKernel (max 0 (min 1 p.2)) x p.1 := by
      change Continuous ((fun q : ℝ × ℝ × ℝ ↦ prawitzKernel q.1 q.2.1 q.2.2) ∘
        fun p : ℝ × ℝ ↦ (max (0 : ℝ) (min 1 p.2), (x, p.1)))
      exact continuousOn_prawitzKernel_uncurry.comp_continuous (by fun_prop) fun p ↦
        ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩
    exact (continuous_abs.comp hk).mul (by fun_prop)
  have hI_cont : Continuous fun T : ℝ ↦ ∫ u in (0 : ℝ)..1, G T u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 1
  have hI_zero : (∫ u in (0 : ℝ)..1, G 0 u) = 1 / 2 := by
    have hcongr : (∫ u in (0 : ℝ)..1, G 0 u) = ∫ u in (0 : ℝ)..1, (1 - u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [G, min_eq_right hu.2, max_eq_right hu.1, zero_mul, neg_zero, zero_pow two_ne_zero,
        zero_div, Real.exp_zero, mul_one, prawitzKernel_zero_right hu x,
        abs_of_nonneg (sub_nonneg.mpr hu.2)]
    rw [hcongr]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - u) u :=
      fun u _ ↦ (hasDerivAt_id u).sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    norm_num
  let Tn : ℕ → ℝ := fun n ↦ (prawitzTheta / a) / ((n : ℝ) + 1)
  have hTn_pos : ∀ n : ℕ, 0 < Tn n := fun n ↦
    div_pos (div_pos prawitzTheta_pos ha) (by positivity)
  have hTn_tendsto : Tendsto Tn atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop
        (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop
    simpa [Tn, div_eq_mul_inv] using (tendsto_const_nhds (x := prawitzTheta / a)).mul hinv
  have h_eq : ∀ n : ℕ,
      rademacherPrawitzBound a x (Tn n) 0 = 1 / 2 - ∫ u in (0 : ℝ)..1, G (Tn n) u :=
    fun n ↦ by
      rw [rademacherPrawitzBound_def, intervalIntegral.integral_same,
        intervalIntegral.integral_same, sub_zero, sub_zero]
      congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have haTu : a * (Tn n * u) ≤ prawitzTheta := by
        have h1 : a * Tn n ≤ prawitzTheta := by
          have heq : a * Tn n = prawitzTheta / ((n : ℝ) + 1) := by
            dsimp [Tn]
            field_simp [ha.ne']
          rw [heq]
          exact div_le_self prawitzTheta_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        calc a * (Tn n * u) = (a * Tn n) * u := by ring
          _ ≤ prawitzTheta * 1 :=
            mul_le_mul h1 hu.2 hu.1 prawitzTheta_pos.le
          _ = prawitzTheta := mul_one _
      simp [G, min_eq_right hu.2, max_eq_right hu.1, rademacherCharFunCap_def, haTu]
  have hlim : Tendsto (fun n : ℕ ↦ rademacherPrawitzBound a x (Tn n) 0) atTop (𝓝 0) := by
    simp_rw [h_eq]
    have hc := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ((hI_cont.tendsto 0).comp hTn_tendsto)
    rwa [hI_zero, sub_self] at hc
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
  exact le_csSup hbdd ⟨Tn n, hTn_pos n, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

/-- Non-vacuous concrete witness on `Fin 2` with Pythagorean weights `b = ![3/5, 4/5]` (`a = 4/5`,
`x = 0`, `T = 1`, `q = 0`): `0 < rademacherPrawitzBound (4/5) 0 1 0` while the Boolean hypercube
tail equals `1 / 2`. -/
theorem uniformBoolCube_rademacherPrawitzBound_fin2_witness :
    let b : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    0 < rademacherPrawitzBound (4 / 5) 0 1 0 ∧
      rademacherPrawitzBound (4 / 5) 0 1 0 ≤
        (uniformBoolCubeMeasure (Fin 2)).real
          {ω | 0 < ∑ i : Fin 2, b i * CommunicationComplexity.boolSign (ω i)} ∧
      (uniformBoolCubeMeasure (Fin 2)).real
          {ω | 0 < ∑ i : Fin 2, b i * CommunicationComplexity.boolSign (ω i)} = 1 / 2 := by
  dsimp only
  have hb_sum : ∑ i : Fin 2, (![3 / 5, 4 / 5] : Fin 2 → ℝ) i ^ 2 = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  have hb_le : ∀ i : Fin 2, |(![3 / 5, 4 / 5] : Fin 2 → ℝ) i| ≤ 4 / 5 := fun i ↦ by
    fin_cases i <;> norm_num
  have hle := rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi (ι := Fin 2)
    (b := ![3 / 5, 4 / 5]) (a := 4 / 5) (by norm_num) hb_sum hb_le 0 (T := 1) (q := 0)
    zero_lt_one ⟨le_rfl, zero_le_one⟩
  have hcap_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |prawitzKernel u 0 1| * rademacherCharFunCap (1 * u) (4 / 5) =
      (1 - u) * Real.exp (-u ^ 2 / 2) := fun u hu ↦ by
    rw [prawitzKernel_zero_mid hu 1, abs_of_nonneg (sub_nonneg.mpr hu.2), one_mul,
      rademacherCharFunCap_def]
    have hθ : (4 / 5 : ℝ) * u ≤ prawitzTheta := by
      linarith [prawitzTheta_mem_Ioo.1, hu.2]
    simp [hθ]
  have hpos : 0 < rademacherPrawitzBound (4 / 5) 0 1 0 := by
    rw [rademacherPrawitzBound_def, intervalIntegral.integral_same,
      intervalIntegral.integral_same, sub_zero, sub_zero]
    have hcongr : (∫ u in (0 : ℝ)..1, |prawitzKernel u 0 1| *
        rademacherCharFunCap (1 * u) (4 / 5)) =
        ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-u ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact hcap_eq u hu
    have hhalf : (1 / 2 : ℝ) = ∫ u in (0 : ℝ)..1, (1 - u) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - u) u :=
        fun u _ ↦ (hasDerivAt_id u).sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; norm_num
    have hdiff : (0 : ℝ) < ∫ u in (0 : ℝ)..1, (1 - u) * (1 - Real.exp (-u ^ 2 / 2)) := by
      have hc : ContinuousOn (fun u : ℝ ↦ (1 - u) * (1 - Real.exp (-u ^ 2 / 2))) (Set.Icc 0 1) :=
        (by fun_prop : Continuous _).continuousOn
      have hnn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (1 - u) * (1 - Real.exp (-u ^ 2 / 2)) := fun u hu ↦
        mul_nonneg (sub_nonneg.mpr hu.2)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
      have hpos' : ∃ u ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - u) * (1 - Real.exp (-u ^ 2 / 2)) :=
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num)
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))⟩
      exact intervalIntegral.integral_pos zero_lt_one hc hnn hpos'
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) * Real.exp (-u ^ 2 / 2)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hsub : (∫ u in (0 : ℝ)..1, (1 - u) * (1 - Real.exp (-u ^ 2 / 2))) =
        (∫ u in (0 : ℝ)..1, (1 - u)) - ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-u ^ 2 / 2) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      congr 1 with u; ring
    rw [hcongr, hhalf]; linarith
  have hcard : (uniformBoolCubeMeasure (Fin 2)).real
      {ω | 0 < ∑ i : Fin 2, (![3 / 5, 4 / 5] : Fin 2 → ℝ) i *
        CommunicationComplexity.boolSign (ω i)} = 1 / 2 := by
    let S : Set (Fin 2 → Bool) :=
      {ω | 0 < ∑ i : Fin 2, (![3 / 5, 4 / 5] : Fin 2 → ℝ) i *
        CommunicationComplexity.boolSign (ω i)}
    have hS : S = {ω : Fin 2 → Bool | ω 1 = false} := by
      ext ω
      simp only [S, Set.mem_ofPred, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      cases h0 : ω 0 <;> cases h1 : ω 1 <;>
        simp [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true] <;>
        norm_num
    change (uniformBoolCubeMeasure (Fin 2)).real S = 1 / 2
    rw [hS, uniformBoolCubeMeasure_real_eval_singleton]
    norm_num
  exact ⟨hpos, hle, hcard⟩

/-- Hypothesis-sharpness witness for `rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi`:
the maximum-weight bound `∀ i, |b i| ≤ a` cannot be dropped. For unit-variance equal weights
`b = ![1 / √2, 1 / √2]` on `Fin 2`, the open upper tail above `0` has probability `1 / 4`, whereas
`rademacherPrawitzBound (1 / 40) 0 40 0 > 1 / 4`. -/
theorem not_rademacherPrawitzBound_le_of_lt_max_weight :
    let b : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    ∑ i : Fin 2, b i ^ 2 = 1 ∧
      (uniformBoolCubeMeasure (Fin 2)).real
          {ω | 0 < ∑ i : Fin 2, b i * CommunicationComplexity.boolSign (ω i)} = 1 / 4 ∧
      (uniformBoolCubeMeasure (Fin 2)).real
          {ω | 0 < ∑ i : Fin 2, b i * CommunicationComplexity.boolSign (ω i)} <
        rademacherPrawitzBound (1 / 40) 0 40 0 := by
  dsimp only
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hb_sum : ∑ i : Fin 2, (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) i ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, one_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  have htail : (uniformBoolCubeMeasure (Fin 2)).real
      {ω | 0 < ∑ i : Fin 2, (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) i *
        CommunicationComplexity.boolSign (ω i)} = 1 / 4 := by
    let S : Set (Fin 2 → Bool) :=
      {ω | 0 < ∑ i : Fin 2, (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) i *
        CommunicationComplexity.boolSign (ω i)}
    have hS : S = {fun _ : Fin 2 ↦ false} := by
      ext ω
      simp only [S, Set.mem_ofPred, Set.mem_singleton_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hc_pos : 0 < 1 / Real.sqrt 2 := by positivity
      constructor
      · intro hpos
        have hfalse : ω 0 = false ∧ ω 1 = false := by
          cases h0 : ω 0 <;> cases h1 : ω 1
          · exact ⟨rfl, rfl⟩
          · simp only [h0, h1, CommunicationComplexity.boolSign_false,
              CommunicationComplexity.boolSign_true] at hpos
            linarith
          · simp only [h0, h1, CommunicationComplexity.boolSign_false,
              CommunicationComplexity.boolSign_true] at hpos
            linarith
          · simp only [h0, h1, CommunicationComplexity.boolSign_true] at hpos
            linarith
        funext i
        fin_cases i
        · exact hfalse.1
        · exact hfalse.2
      · rintro rfl
        simp only [CommunicationComplexity.boolSign_false, mul_one]
        linarith
    change (uniformBoolCubeMeasure (Fin 2)).real S = 1 / 4
    rw [hS, uniformBoolCubeMeasure_real_singleton]
    norm_num
  have hbound : (1 / 4 : ℝ) < rademacherPrawitzBound (1 / 40) 0 40 0 := by
    rw [rademacherPrawitzBound_def, intervalIntegral.integral_same,
      intervalIntegral.integral_same, sub_zero, sub_zero]
    have hcongr : (∫ u in (0 : ℝ)..1, |prawitzKernel u 0 40| *
        rademacherCharFunCap (40 * u) (1 / 40)) =
        ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(40 * u) ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hθ : (1 / 40 : ℝ) * (40 * u) ≤ prawitzTheta := by
        linarith [prawitzTheta_mem_Ioo.1, hu.2]
      rw [prawitzKernel_zero_mid hu 40, abs_of_nonneg (sub_nonneg.mpr hu.2),
        rademacherCharFunCap_def, ite_eq_left_iff.mpr fun h ↦ (h hθ).elim]
    rw [hcongr]
    let f : ℝ → ℝ := fun u ↦ (1 - u) * Real.exp (-(40 * u) ^ 2 / 2)
    have hf_cont : Continuous f := by unfold f; fun_prop
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (1 / 8))
      (hf_cont.intervalIntegrable (μ := volume) (1 / 8) 1)).symm
    have hb1 : (∫ u in (0 : ℝ)..(1 / 8), f u) ≤ 1 / 8 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := (0 : ℝ)) (b := (1 / 8 : ℝ)) (f := f) fun u hu ↦ by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hu
          have h1u : 0 ≤ 1 - u := by linarith [hu.2]
          have hexp1 : Real.exp (-(40 * u) ^ 2 / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1u (Real.exp_pos _).le)]
          nlinarith [hu.1, Real.exp_pos (-(40 * u) ^ 2 / 2)]
      have hle : (∫ u in (0 : ℝ)..(1 / 8), f u) ≤ ‖∫ u in (0 : ℝ)..(1 / 8), f u‖ :=
        le_abs_self _
      norm_num at h
      exact hle.trans h
    have hb2 : (∫ u in (1 / 8 : ℝ)..1, f u) ≤ 7 / 72 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 9 : ℝ))
        (a := (1 / 8 : ℝ)) (b := (1 : ℝ)) (f := f) fun u hu ↦ by
          rw [Set.uIoc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 1)] at hu
          have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
          have h1u_le : 1 - u ≤ 1 := by linarith [hu.1]
          have h9 : (9 : ℝ) ≤ Real.exp ((40 * u) ^ 2 / 2) := by
            have hlin := Real.add_one_le_exp ((40 * u) ^ 2 / 2)
            nlinarith [hu.1]
          have hexp9 : Real.exp (-(40 * u) ^ 2 / 2) ≤ 1 / 9 := by
            rw [show -(40 * u) ^ 2 / 2 = -((40 * u) ^ 2 / 2) by ring, Real.exp_neg]
            exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by simpa using h9)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1u (Real.exp_pos _).le)]
          nlinarith [Real.exp_pos (-(40 * u) ^ 2 / 2)]
      have hle : (∫ u in (1 / 8 : ℝ)..1, f u) ≤ ‖∫ u in (1 / 8 : ℝ)..1, f u‖ :=
        le_abs_self _
      norm_num at h
      exact hle.trans h
    change 1 / 4 < 1 / 2 - ∫ u in (0 : ℝ)..1, f u
    linarith [hsplit, hb1, hb2]
  exact ⟨hb_sum, htail, by rw [htail]; exact hbound⟩

end ProbabilityTheory
