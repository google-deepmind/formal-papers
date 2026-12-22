module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Macdonald's Modified Bessel Function of the Second Kind

Real analytic theory of Macdonald's modified Bessel function of the second kind `K_ν`, defined
via Schläfli's hyperbolic integral, including its sharp integrability domain, positivity,
monotonicity, Basset–Macdonald integral representation, smoothness, contiguous recurrence,
modified Bessel differential equation, and complete monotonicity on `(0, ∞)`.

## Main declarations

* `Real.besselK`, `Real.besselK_def`, `Real.BesselKIntegrable`, `Real.besselKIntegrable_def`,
  `Real.integrableOn_exp_neg_mul_cosh_mul_cosh`, `Real.besselKIntegrable_of_pos`,
  `Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos`,
  `Real.not_besselKIntegrable_of_nonpos`, `Real.besselKIntegrable_iff`,
  `Real.exists_besselKIntegrable`, `Real.exists_not_besselKIntegrable`: Macdonald's function
  `K_ν(x)` via Schläfli's integral and its sharp integrability characterization (`0 < x`).
* `Real.besselK_neg_left`, `Real.besselK_pos`, `Real.besselK_anti_right`,
  `Real.besselK_mono_left`, `Real.integrableOn_bassetMacdonald`,
  `Real.besselK_eq_basset_integral`: order symmetry, positivity, monotonicity in argument and
  order, and Basset–Macdonald integral representation.
* `Real.hasDerivAt_besselK`, `Real.deriv_besselK_eq_neg_add_div`,
  `Real.contDiffOn_besselK_Ioi`, `Real.besselK_add_one_sub_besselK_sub_one`,
  `Real.deriv_besselK`, `Real.sq_mul_deriv_deriv_besselK_sub`,
  `Real.isCompletelyMonotoneOnIoi_besselK`: derivatives, `C^∞` smoothness, contiguous recurrence,
  modified Bessel differential equation, and complete monotonicity on `(0, ∞)`.

## References

* Zoran Hadzi-Velkov, Nikola Zlatanov, *Outage rates and outage durations of opportunistic
  relaying systems*, arXiv:1005.0732 (2010) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Real

/-! ### Macdonald's modified Bessel function `Real.besselK`, monotonicity, and Basset integral -/

/-- Macdonald's modified Bessel function of the second kind
`K_ν(x) = ∫ t in Ioi 0, exp (-x * cosh t) * cosh (ν * t)` (Schläfli's hyperbolic integral). -/
@[pp_nodot]
def besselK (ν x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * cosh (ν * t)

/-- Unfolds `Real.besselK` to Schläfli's integral on `(0, ∞)`. -/
theorem besselK_def (ν x : ℝ) :
    besselK ν x = ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * cosh (ν * t) := by rfl

/-- Integrability predicate for Schläfli's integral defining `Real.besselK ν x` on `(0, ∞)`. -/
def BesselKIntegrable (ν x : ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t)) (Ioi 0)

/-- Unfolds `Real.BesselKIntegrable` to `IntegrableOn` on `(0, ∞)`. -/
theorem besselKIntegrable_def (ν x : ℝ) :
    BesselKIntegrable ν x ↔
      IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t)) (Ioi 0) := by rfl

private lemma exp_abs_le_two_mul_cosh (t : ℝ) : exp |t| ≤ 2 * cosh t := by
  rw [cosh_eq]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [exp_pos (-t)]
  · rw [abs_of_neg ht]; linarith [exp_pos t]

private lemma cosh_le_exp_abs (u : ℝ) : cosh u ≤ exp |u| := by
  rw [cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h1 : exp (-u) ≤ exp u := exp_le_exp.mpr (by linarith)
    linarith
  · rw [abs_of_neg hu]
    have h1 : exp u ≤ exp (-u) := exp_le_exp.mpr (by linarith)
    linarith

private lemma abs_sinh_le_exp_abs (u : ℝ) : |sinh u| ≤ exp |u| := by
  have h1 : |sinh u| ≤ |cosh u| := sq_le_sq.mp (by linarith [cosh_sq_sub_sinh_sq u])
  rw [abs_of_pos (cosh_pos u)] at h1
  exact h1.trans (cosh_le_exp_abs u)

private lemma exp_neg_mul_cosh_mul_exp_abs_le (ν : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    exp (-x * cosh t) * exp (|ν| * |t|) ≤
      exp ((|ν| + 1) * (log (2 * (|ν| + 1) / x) - 1)) * exp (-|t|) := by
  set a : ℝ := |ν| + 1
  have ha : 0 < a := by positivity
  set M : ℝ := log (2 * a / x)
  have hexpM : (x / 2) * exp M = a := by
    rw [exp_log (by positivity)]; field_simp [hx.ne']
  have hlin : a * (1 + |t| - M) ≤ x * cosh t := by
    have h1 : 1 + (|t| - M) ≤ exp (|t| - M) := by linarith [add_one_le_exp (|t| - M)]
    have h2 : a * (1 + |t| - M) ≤ a * (exp |t| / exp M) := by
      rw [exp_sub] at h1
      exact mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h3 : a * (exp |t| / exp M) = (x / 2) * exp |t| := by
      rw [← hexpM]; field_simp [(exp_pos M).ne']
    have h4 : (x / 2) * exp |t| ≤ x * cosh t := by
      nlinarith [exp_abs_le_two_mul_cosh t]
    linarith
  rw [← exp_add, ← exp_add]
  exact exp_le_exp.mpr (by dsimp [a] at hlin ⊢; linarith)

private lemma integrable_exp_neg_abs : Integrable (fun t : ℝ ↦ exp (-|t|)) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi 0) := by
    simpa using GammaIntegral_convergent (s := 1) zero_lt_one
  have hIoi : IntegrableOn (fun t : ℝ ↦ exp (-|t|)) (Ioi 0) :=
    hpos.congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ exp (-|t|)) (Iic 0) := by
    have hIci : IntegrableOn (fun t : ℝ ↦ exp (-|t|)) (Ici 0) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_exp_neg_mul_cosh_add_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ exp (-x * cosh t + ν * t)) := by
  refine (integrable_exp_neg_abs.const_mul
    (exp ((|ν| + 1) * (log (2 * (|ν| + 1) / x) - 1)))).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_add]
  have hvt : exp (ν * t) ≤ exp (|ν| * |t|) :=
    exp_le_exp.mpr ((le_abs_self (ν * t)).trans_eq (abs_mul ν t))
  exact (mul_le_mul_of_nonneg_left hvt (exp_pos _).le).trans
    (exp_neg_mul_cosh_mul_exp_abs_le ν hx t)

private lemma integrable_exp_neg_mul_cosh_mul_cosh (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t)) := by
  refine (integrable_exp_neg_abs.const_mul
    (exp ((|ν| + 1) * (log (2 * (|ν| + 1) / x) - 1)))).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (cosh_pos _))]
  have hc : cosh (ν * t) ≤ exp (|ν| * |t|) := by
    simpa [abs_mul] using cosh_le_exp_abs (ν * t)
  exact (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans
    (exp_neg_mul_cosh_mul_exp_abs_le ν hx t)

/-- For `0 < x`, Schläfli's integrand `t ↦ exp (-x * cosh t) * cosh (ν * t)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_cosh_mul_cosh (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t)) (Ioi 0) :=
  (integrable_exp_neg_mul_cosh_mul_cosh ν hx).integrableOn

/-- Positive domain witness: `Real.BesselKIntegrable ν x` holds whenever `0 < x`. -/
theorem besselKIntegrable_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : BesselKIntegrable ν x :=
  integrableOn_exp_neg_mul_cosh_mul_cosh ν hx

/-- For `x ≤ 0`, Schläfli's integrand is bounded below by `1` on `(0, ∞)` and hence not integrable
on `(0, ∞)`. -/
theorem not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos (ν : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t)) (Ioi 0) := by
  intro hint
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hexp : 1 ≤ exp (-x * cosh t) :=
      one_le_exp (mul_nonneg (neg_nonneg.mpr hx) (cosh_pos t).le)
    have hcosh : 1 ≤ cosh (ν * t) := by
      rw [cosh_eq]
      have h := mul_inv_cancel₀ (exp_pos (ν * t)).ne'
      rw [← exp_neg] at h
      have hsq : 0 ≤ (exp (ν * t) - 1) ^ 2 * exp (-(ν * t)) :=
        mul_nonneg (sq_nonneg _) (exp_pos _).le
      have hexpand : (exp (ν * t) - 1) ^ 2 * exp (-(ν * t)) =
          exp (ν * t) - 2 + exp (-(ν * t)) := by
        linear_combination (exp (ν * t) - 2) * h
      linarith
    rw [norm_eq_abs, abs_one]
    nlinarith
  have hfin : volume (Ioi (0 : ℝ)) < ⊤ :=
    (integrableOn_const_iff (C := (1 : ℝ))).mp hconst |>.resolve_left (by simp)
  simp at hfin

/-- Negative domain witness: `Real.BesselKIntegrable ν x` fails whenever `x ≤ 0`. -/
theorem not_besselKIntegrable_of_nonpos (ν : ℝ) {x : ℝ} (hx : x ≤ 0) : ¬ BesselKIntegrable ν x :=
  not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos ν hx

/-- Sharp domain characterization `Real.BesselKIntegrable ν x ↔ 0 < x`. -/
@[simp, grind =]
theorem besselKIntegrable_iff {ν x : ℝ} : BesselKIntegrable ν x ↔ 0 < x :=
  ⟨fun h ↦ lt_of_not_ge fun hx ↦ not_besselKIntegrable_of_nonpos ν hx h,
    besselKIntegrable_of_pos ν⟩

/-- Non-vacuity witness: for every `ν : ℝ`, there exists `x : ℝ` satisfying `BesselKIntegrable`. -/
theorem exists_besselKIntegrable (ν : ℝ) : ∃ x : ℝ, BesselKIntegrable ν x :=
  ⟨1, besselKIntegrable_of_pos ν zero_lt_one⟩

/-- Non-tautology witness: for every `ν : ℝ`, there exists `x : ℝ` failing `BesselKIntegrable`. -/
theorem exists_not_besselKIntegrable (ν : ℝ) : ∃ x : ℝ, ¬ BesselKIntegrable ν x :=
  ⟨0, not_besselKIntegrable_of_nonpos ν le_rfl⟩

/-- Order symmetry `K_{-ν}(x) = K_ν(x)` for all `ν, x : ℝ`. -/
@[simp, grind =]
theorem besselK_neg_left (ν x : ℝ) : besselK (-ν) x = besselK ν x := by
  simp only [besselK_def, neg_mul, cosh_neg]

/-- Strict positivity `0 < K_ν(x)` for `0 < x`. -/
theorem besselK_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < besselK ν x := by
  rw [besselK_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : (Function.support fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t)) = univ :=
      eq_univ_iff_forall.mpr fun t ↦ (mul_pos (exp_pos _) (cosh_pos _)).ne'
    rw [hsupp, univ_inter]; simp
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t _ ↦
      (mul_pos (exp_pos _) (cosh_pos _)).le
  · exact integrableOn_exp_neg_mul_cosh_mul_cosh ν hx

/-- Argument antitonicity: for `0 < x ≤ y`, `K_ν(y) ≤ K_ν(x)`. -/
theorem besselK_anti_right (ν : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    besselK ν y ≤ besselK ν x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [besselK_def, besselK_def]
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cosh ν hy)
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx) measurableSet_Ioi fun t _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (cosh_pos _).le
  nlinarith [cosh_pos t]

/-- Order monotonicity on `[0, ∞)`: for `0 < x` and `0 ≤ μ ≤ ν`, `K_μ(x) ≤ K_ν(x)`. -/
theorem besselK_mono_left {μ ν x : ℝ} (hx : 0 < x) (hμ : 0 ≤ μ) (hμν : μ ≤ ν) :
    besselK μ x ≤ besselK ν x := by
  rw [besselK_def, besselK_def]
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cosh μ hx)
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have hmt : 0 ≤ μ * t := mul_nonneg hμ ht.le
  have hle : μ * t ≤ ν * t := mul_le_mul_of_nonneg_right hμν ht.le
  have hdiff : cosh (ν * t) - cosh (μ * t) =
      (exp (ν * t) - exp (μ * t)) * (1 - exp (-(μ * t + ν * t))) / 2 := by
    have he1 : exp (ν * t) * exp (-(μ * t + ν * t)) = exp (-(μ * t)) := by
      rw [← exp_add]; congr 1; ring
    have he2 : exp (μ * t) * exp (-(μ * t + ν * t)) = exp (-(ν * t)) := by
      rw [← exp_add]; congr 1; ring
    rw [cosh_eq, cosh_eq, sub_mul, mul_sub, mul_one, mul_sub, mul_one, he1, he2]; ring
  have h1 : 0 ≤ exp (ν * t) - exp (μ * t) := sub_nonneg.mpr (exp_le_exp.mpr hle)
  have h2 : 0 ≤ 1 - exp (-(μ * t + ν * t)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  linarith [mul_nonneg h1 h2]

private lemma integral_univ_eq_two_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, exp (-x * cosh t + ν * t) = 2 * besselK ν x := by
  have hf := integrable_exp_neg_mul_cosh_add_mul ν hx
  have hf_neg := integrable_exp_neg_mul_cosh_add_mul (-ν) hx
  have hneg : (∫ t : ℝ, exp (-x * cosh t + (-ν) * t)) = ∫ t : ℝ, exp (-x * cosh t + ν * t) := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [cosh_neg]; ring_nf
  have hadd : (∫ t : ℝ, exp (-x * cosh t + ν * t)) + (∫ t : ℝ, exp (-x * cosh t + (-ν) * t)) =
      2 * ∫ t : ℝ, exp (-x * cosh t) * cosh (ν * t) := by
    rw [← integral_add hf hf_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [exp_add, exp_add, cosh_eq (ν * t)]; ring_nf
  have heven : (∫ t : ℝ, exp (-x * cosh t) * cosh (ν * t)) = 2 * besselK ν x := by
    have habs := integral_comp_abs (f := fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t))
    have hcongr : (fun t : ℝ ↦ exp (-x * cosh |t|) * cosh (ν * |t|)) =
        fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t) := by
      ext t
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, cosh_neg, mul_neg, cosh_neg]
    rw [hcongr, ← besselK_def] at habs
    exact habs
  linarith

/-- Integrability of the Basset–Macdonald integrand `u ↦ u^(ν - 1) * exp (-(x / 2) * (u + u⁻¹))`
on `(0, ∞)` for `0 < x`. -/
theorem integrableOn_bassetMacdonald (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹))) (Ioi 0) := by
  have himg : exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ, range_exp]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn]
  refine (integrableOn_univ.mpr (integrable_exp_neg_mul_cosh_add_mul ν hx)).congr_fun
    (fun t _ ↦ ?_) MeasurableSet.univ
  dsimp only
  rw [smul_eq_mul, abs_of_pos (exp_pos t), ← exp_mul, ← mul_assoc, ← exp_add, ← exp_neg,
    show -(x / 2) * (exp t + exp (-t)) = -x * cosh t by rw [cosh_eq]; ring, ← exp_add]
  congr 1; ring

/-- **Basset–Macdonald integral representation**: for `0 < x`,
`K_ν(x) = (1 / 2) * ∫ u in Ioi 0, u^(ν - 1) * exp (-(x / 2) * (u + u⁻¹))`. -/
theorem besselK_eq_basset_integral (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK ν x = (1 / 2) * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹)) := by
  have himg : exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ, range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn]
  have hcongr : ∫ t in (univ : Set ℝ),
        |exp t| • ((exp t) ^ (ν - 1) * exp (-(x / 2) * (exp t + (exp t)⁻¹))) =
      ∫ t : ℝ, exp (-x * cosh t + ν * t) := by
    rw [setIntegral_univ]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, abs_of_pos (exp_pos t), ← exp_mul, ← mul_assoc, ← exp_add, ← exp_neg,
      show -(x / 2) * (exp t + exp (-t)) = -x * cosh t by rw [cosh_eq]; ring, ← exp_add]
    congr 1; ring
  rw [hcongr, integral_univ_eq_two_mul_besselK ν hx]
  ring

/-! ### Derivatives, recurrence, differential equation, and complete monotonicity of `K_ν` -/

private lemma two_mul_cosh_mul_cosh (ν t : ℝ) :
    2 * cosh t * cosh (ν * t) = cosh ((ν - 1) * t) + cosh ((ν + 1) * t) := by
  rw [show (ν - 1) * t = ν * t - t by ring, show (ν + 1) * t = ν * t + t by ring,
    cosh_sub, cosh_add]
  ring

/-- Derivative `K_ν'(x) = -(K_{ν - 1}(x) + K_{ν + 1}(x)) / 2` for `0 < x`. -/
theorem hasDerivAt_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselK ν) (-(besselK (ν - 1) x + besselK (ν + 1) x) / 2) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  let F : ℝ → ℝ → ℝ := fun y t ↦ exp (-y * cosh t) * cosh (ν * t)
  let F' : ℝ → ℝ → ℝ := fun y t ↦ -(exp (-y * cosh t) * cosh t * cosh (ν * t))
  let bound : ℝ → ℝ := fun t ↦
    (exp (-(x / 2) * cosh t) * cosh ((ν - 1) * t) +
      exp (-(x / 2) * cosh t) * cosh ((ν + 1) * t)) / 2
  have hb_int : IntegrableOn bound (Ioi 0) :=
    ((integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hx2).add
      (integrableOn_exp_neg_mul_cosh_mul_cosh (ν + 1) hx2)).div_const 2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx)
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable
    (Eventually.of_forall fun t y (hy : x / 2 < y) ↦ ?_)
    hb_int
    (Eventually.of_forall fun t y _ ↦ ?_)).2
  · refine hd.congr_deriv ?_
    have hcongr : (fun t : ℝ ↦ F' x t) = fun t ↦
        -((exp (-x * cosh t) * cosh ((ν - 1) * t) +
          exp (-x * cosh t) * cosh ((ν + 1) * t)) / 2) := by
      ext t; dsimp [F']
      linear_combination -exp (-x * cosh t) / 2 * two_mul_cosh_mul_cosh ν t
    rw [hcongr, integral_neg, integral_div,
      integral_add (integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hx)
        (integrableOn_exp_neg_mul_cosh_mul_cosh (ν + 1) hx),
      ← besselK_def, ← besselK_def]; ring
  · dsimp only [F', bound]
    rw [norm_eq_abs, abs_neg, abs_of_pos (mul_pos (mul_pos (exp_pos _) (cosh_pos _)) (cosh_pos _))]
    have hexp : exp (-y * cosh t) ≤ exp (-(x / 2) * cosh t) :=
      exp_le_exp.mpr (by nlinarith [cosh_pos t])
    calc exp (-y * cosh t) * cosh t * cosh (ν * t)
        ≤ exp (-(x / 2) * cosh t) * cosh t * cosh (ν * t) := by
          nlinarith [mul_pos (cosh_pos t) (cosh_pos (ν * t))]
      _ = (exp (-(x / 2) * cosh t) * cosh ((ν - 1) * t) +
            exp (-(x / 2) * cosh t) * cosh ((ν + 1) * t)) / 2 := by
          linear_combination exp (-(x / 2) * cosh t) / 2 * two_mul_cosh_mul_cosh ν t
  · dsimp only [F, F']
    have h1 : HasDerivAt (fun y : ℝ ↦ -y * cosh t) (-cosh t) y :=
      ((hasDerivAt_id y).neg.mul_const (cosh t)).congr_deriv (by ring)
    exact ((h1.exp).mul_const (cosh (ν * t))).congr_deriv (by ring)

/-- Formula `deriv (besselK ν) x = -(besselK (ν - 1) x + besselK (ν + 1) x) / 2` for `0 < x`. -/
theorem deriv_besselK_eq_neg_add_div (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselK ν) x = -(besselK (ν - 1) x + besselK (ν + 1) x) / 2 :=
  (hasDerivAt_besselK ν hx).deriv

private lemma contDiffOn_nat_besselK_Ioi (k : ℕ) :
    ∀ μ : ℝ, ContDiffOn ℝ k (besselK μ) (Ioi 0) := by
  induction k with
  | zero =>
    intro μ
    exact contDiffOn_zero.mpr fun x hx ↦ (hasDerivAt_besselK μ hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro μ x (hx : 0 < x)
    refine (contDiffAt_succ_iff_hasFDerivAt.mpr ?_).contDiffWithinAt
    let g : ℝ → ℝ := fun y ↦ -(besselK (μ - 1) y + besselK (μ + 1) y) / 2
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toContinuousLinearMap
    have hg : ContDiffAt ℝ k g x :=
      ((((ih (μ - 1)).contDiffAt (isOpen_Ioi.mem_nhds hx)).add
        ((ih (μ + 1)).contDiffAt (isOpen_Ioi.mem_nhds hx))).neg).div_const 2
    refine ⟨fun y ↦ L (g y), ⟨Ioi 0, isOpen_Ioi.mem_nhds hx, fun y hy ↦ ?_⟩,
      L.contDiff.contDiffAt.comp x hg⟩
    exact (hasDerivAt_besselK μ hy).hasFDerivAt

/-- `Real.besselK ν` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_besselK_Ioi (ν : ℝ) : ContDiffOn ℝ ∞ (besselK ν) (Ioi 0) :=
  contDiffOn_infty.mpr fun k ↦ contDiffOn_nat_besselK_Ioi k ν

/-- Contiguous recurrence `K_{ν + 1}(x) - K_{ν - 1}(x) = (2 ν / x) K_ν(x)` for `0 < x`. -/
theorem besselK_add_one_sub_besselK_sub_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK (ν + 1) x - besselK (ν - 1) x = 2 * ν / x * besselK ν x := by
  let g : ℝ → ℝ := fun t ↦ exp (-x * cosh t) * sinh (ν * t)
  let g' : ℝ → ℝ := fun t ↦
    ν * (exp (-x * cosh t) * cosh (ν * t)) -
      (x / 2) * (exp (-x * cosh t) * cosh ((ν + 1) * t) - exp (-x * cosh t) * cosh ((ν - 1) * t))
  have h2sinh (t : ℝ) : 2 * sinh t * sinh (ν * t) = cosh ((ν + 1) * t) - cosh ((ν - 1) * t) := by
    rw [show (ν + 1) * t = ν * t + t by ring, show (ν - 1) * t = ν * t - t by ring,
      cosh_add, cosh_sub]
    ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u ↦ exp (-x * cosh u)) ((-x * sinh t) * exp (-x * cosh t)) t := by
      have hc : HasDerivAt (fun u ↦ -x * cosh u) (-x * sinh t) t :=
        ((hasDerivAt_cosh t).const_mul (-x)).congr_deriv (by ring)
      exact hc.exp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u ↦ sinh (ν * u)) (ν * cosh (ν * t)) t :=
      ((hasDerivAt_sinh (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    linear_combination -(x / 2) * exp (-x * cosh t) * h2sinh t
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    ((integrableOn_exp_neg_mul_cosh_mul_cosh ν hx).const_mul ν).sub
      (((integrableOn_exp_neg_mul_cosh_mul_cosh (ν + 1) hx).sub
        (integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hx)).const_mul (x / 2))
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C : ℝ := exp ((|ν| + 1) * (log (2 * (|ν| + 1) / x) - 1))
    have hlim : Tendsto (fun t : ℝ ↦ C * exp (-t)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hs : |sinh (ν * t)| ≤ exp (|ν| * |t|) := by
      simpa [abs_mul] using abs_sinh_le_exp_abs (ν * t)
    calc exp (-x * cosh t) * |sinh (ν * t)|
        ≤ exp (-x * cosh t) * exp (|ν| * |t|) := mul_le_mul_of_nonneg_left hs (exp_pos _).le
      _ ≤ C * exp (-|t|) := exp_neg_mul_cosh_mul_exp_abs_le ν hx t
      _ = C * exp (-t) := by rw [abs_of_nonneg ht]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have heval : ∫ t in Ioi (0 : ℝ), g' t =
      ν * besselK ν x - (x / 2) * (besselK (ν + 1) x - besselK (ν - 1) x) := by
    have hi1 : IntegrableOn (fun t ↦ ν * (exp (-x * cosh t) * cosh (ν * t))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx).const_mul ν
    have hi2 : IntegrableOn (fun t ↦ (x / 2) *
        (exp (-x * cosh t) * cosh ((ν + 1) * t) -
          exp (-x * cosh t) * cosh ((ν - 1) * t))) (Ioi 0) :=
      ((integrableOn_exp_neg_mul_cosh_mul_cosh (ν + 1) hx).sub
        (integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hx)).const_mul (x / 2)
    dsimp only [g']
    rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    have hsub_int : (∫ t in Ioi (0 : ℝ),
        exp (-x * cosh t) * cosh ((ν + 1) * t) - exp (-x * cosh t) * cosh ((ν - 1) * t)) =
        besselK (ν + 1) x - besselK (ν - 1) x := by
      rw [integral_sub (integrableOn_exp_neg_mul_cosh_mul_cosh (ν + 1) hx)
        (integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hx), ← besselK_def, ← besselK_def]
    rw [hsub_int, ← besselK_def]
  rw [heval] at hftc
  field_simp [hx.ne']
  linarith

/-- Order-raising derivative formula `deriv (besselK ν) x = (ν / x) K_ν(x) - K_{ν + 1}(x)` for
`0 < x`. -/
theorem deriv_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselK ν) x = ν / x * besselK ν x - besselK (ν + 1) x := by
  rw [deriv_besselK_eq_neg_add_div ν hx]
  linear_combination (besselK_add_one_sub_besselK_sub_one ν hx) / 2

/-- **Modified Bessel differential equation** for `Real.besselK ν` on `(0, ∞)`. -/
theorem sq_mul_deriv_deriv_besselK_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselK ν)) x + x * deriv (besselK ν) x -
      (x ^ 2 + ν ^ 2) * besselK ν x = 0 := by
  have hev : deriv (besselK ν) =ᶠ[𝓝 x] fun y ↦ -(besselK (ν - 1) y + besselK (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselK_eq_neg_add_div ν hy
  have hd2 := ((((hasDerivAt_besselK (ν - 1) hx).add
    (hasDerivAt_besselK (ν + 1) hx)).neg).div_const 2).congr_of_eventuallyEq hev
  have h0 := besselK_add_one_sub_besselK_sub_one ν hx
  have hm := besselK_add_one_sub_besselK_sub_one (ν - 1) hx
  have hp := besselK_add_one_sub_besselK_sub_one (ν + 1) hx
  rw [hd2.deriv, deriv_besselK_eq_neg_add_div ν hx]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  field_simp [hx.ne'] at h0 hm hp
  linear_combination -x / 4 * hm + x / 4 * hp + ν / 2 * h0

/-- **Complete monotonicity of `K_ν`**: `Real.besselK ν` is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_besselK (ν : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi (besselK ν) := by
  refine ⟨contDiffOn_besselK_Ioi ν, ?_⟩
  suffices ∀ n : ℕ, ∀ μ : ℝ, ∀ x : ℝ, 0 < x → 0 ≤ (-1) ^ n * iteratedDeriv n (besselK μ) x from
    fun n x hx ↦ this n ν x hx
  intro n
  induction n with
  | zero =>
    intro μ x hx
    simpa [iteratedDeriv_zero] using (besselK_pos μ hx).le
  | succ n ih =>
    intro μ x hx
    have hev : deriv (besselK μ) =ᶠ[𝓝 x]
        fun y ↦ (-1 / 2 : ℝ) * (besselK (μ - 1) y + besselK (μ + 1) y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [deriv_besselK_eq_neg_add_div μ hy]; ring
    have hc1 : ContDiffAt ℝ n (besselK (μ - 1)) x :=
      ((contDiffOn_besselK_Ioi (μ - 1)).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le
        (by exact_mod_cast le_top)
    have hc2 : ContDiffAt ℝ n (besselK (μ + 1)) x :=
      ((contDiffOn_besselK_Ioi (μ + 1)).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le
        (by exact_mod_cast le_top)
    have hit : iteratedDeriv (n + 1) (besselK μ) x =
        (-1 / 2 : ℝ) * (iteratedDeriv n (besselK (μ - 1)) x +
          iteratedDeriv n (besselK (μ + 1)) x) := by
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_const_mul (-1 / 2)
        (hc1.add hc2), ← Pi.add_def, iteratedDeriv_add hc1 hc2]
    rw [hit, pow_succ]
    linarith [ih (μ - 1) x hx, ih (μ + 1) x hx]

end Real

end
