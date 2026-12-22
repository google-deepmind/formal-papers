module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
import PaperLib.Probability.Concentration.EmpiricalL1
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Empirical $p$-Wasserstein Concentration under Light-Tailed Laws

Standard Lean axioms stretched-exponential and exponential concentration for empirical
$p$-Wasserstein
distances (`TauCeti.wassersteinEDist (ENNReal.ofReal p)`, `1 ≤ p < ∞`) on proper real normed
spaces under light-tailed laws (`MeasureTheory.HasLightTail`), together with a general-$p$
finite-grid $W_p$--$\ell_1$ bound, canonical finite-$p$ calibration radii, and sharpness
counterexamples:

1. **Light-tailed distributions** (`MeasureTheory.HasLightTail`): exponential power-moment
   condition `∃ a > 0, ∃ t > 0, ∫⁻ u, ofReal (exp (t * ‖u‖ ^ a)) ∂P < ⊤`, bounded-support,
   finite-support, and Gaussian instances, and finiteness of all polynomial moments.
2. **General-$p$ finite-grid $W_p$--$\ell_1$ bound**: via `MeasureTheory.residualCoupling`,
   `W_p(finiteProbMeasure c w₁, finiteProbMeasure c w₂) ^ p ≤ (D ^ p / 2) ∑ i, |w₁ i - w₂ i|`
   whenever `dist (c i) (c j) ≤ D`.
3. **Truncated power-sum concentration and empirical $W_p$ concentration**: for every `1 ≤ p`,
   `a > 0`, `t > 0` with `∫⁻ u, ofReal (exp (t * ‖u‖ ^ a)) ∂P < ⊤`, and `ε > 0`,
   `P^⊗N {d | ofReal ε ≤ W_p(P, uniformProbMeasure d)} ≤ ofReal (C₁ * exp (-C₂ * N ^ min 1 (a/p)))`
   for all `N ≥ 1`, specializing to pure exponential decay `C₁ * exp (-C₂ * N)` whenever `p ≤ a`.
4. **Canonical finite-$p$ calibration radius** (`MeasureTheory.wassersteinCalibrationRadius`):
   unconditional strict positivity, finite-sample coverage `≥ 1 - β` for all `N ≥ 1`, and
   vanishing `wassersteinCalibrationRadius p P β N → 0` as `N → ∞`.
5. **Sharpness and witnesses**: `expOneMeasure` (`Exp(1)` on `[0, ∞)`) satisfies `HasLightTail`
   (`a = 1, t = 1 / 2`) yet refutes pure exponential `C₁ * exp (-C₂ * N)` decay at `p = 2`
   (`MeasureTheory.not_exp_tail_wassersteinEDist_two_expOneMeasure`); dyadic heavy-tail separation;
   and standard Gaussian `p = 2` exponential concentration witness.

## Main declarations

- `MeasureTheory.HasLightTail`, `MeasureTheory.hasLightTail_def`, `MeasureTheory.hasLightTail_iff`,
  `MeasureTheory.hasLightTail_of_ae_norm_le`, `MeasureTheory.hasLightTail_finiteProbMeasure`,
  `MeasureTheory.hasLightTail_gaussianReal`, `MeasureTheory.HasLightTail.lintegral_norm_rpow_lt_top`
- `MeasureTheory.wassersteinEDist_rpow_finiteProbMeasure_le_of_dist_le`,
  `MeasureTheory.wassersteinEDist_rpow_finiteProbMeasure_le_of_norm_le`
- `MeasureTheory.wassersteinEDist_empirical_stretched_exp_tail`,
  `MeasureTheory.wassersteinEDist_empirical_exp_tail`,
  `MeasureTheory.wassersteinEDist_empirical_stretched_exp_tail_of_hasLightTail`
- `MeasureTheory.wassersteinCalibrationRadius`, `MeasureTheory.wassersteinCalibrationRadius_def`,
  `MeasureTheory.wassersteinCalibrationRadius_pos`,
  `MeasureTheory.measure_wassersteinEDist_le_wassersteinCalibrationRadius`,
  `MeasureTheory.tendsto_wassersteinCalibrationRadius_zero`
- `MeasureTheory.expOneMeasure`, `MeasureTheory.expOneMeasure_def`,
  `MeasureTheory.isProbabilityMeasure_expOneMeasure`, `MeasureTheory.hasLightTail_expOneMeasure`,
  `MeasureTheory.not_exp_tail_wassersteinEDist_two_expOneMeasure`,
  `MeasureTheory.exists_heavyTail_probabilityMeasure_not_hasLightTail`,
  `MeasureTheory.exists_gaussianReal_empiricalWassersteinConcentration_witness`

## References

* Irina Wang, Cole Becker, Bart Van Parys, Bartolomeo Stellato, *Mean Robust Optimization*,
  arXiv:2207.10820 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Light-tailed distributions and polynomial moments -/

section LightTail

/-- A measure `P` on a normed additive commutative group `E` satisfies the **light-tailed**
condition if there exist `a > 0` and `t > 0` such that
`∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤`. -/
def HasLightTail {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (P : Measure E) : Prop :=
  ∃ a > (0 : ℝ), ∃ t > (0 : ℝ), ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤

/-- Definitional equation for `MeasureTheory.HasLightTail`. -/
theorem hasLightTail_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (P : Measure E) :
    HasLightTail P =
      (∃ a > (0 : ℝ), ∃ t > (0 : ℝ), ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤) := rfl

@[simp, grind =]
theorem hasLightTail_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (P : Measure E) :
    HasLightTail P ↔
      ∃ a > (0 : ℝ), ∃ t > (0 : ℝ), ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤ :=
  Iff.rfl

/-- Every finite measure with almost-everywhere bounded norm satisfies `HasLightTail`. -/
theorem hasLightTail_of_ae_norm_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {P : Measure E} [IsFiniteMeasure P] {R : ℝ} (hR : ∀ᵐ u ∂P, ‖u‖ ≤ R) : HasLightTail P := by
  refine ⟨1, one_pos, 1, one_pos, ?_⟩
  have hle : ∫⁻ u, ENNReal.ofReal (Real.exp (1 * ‖u‖ ^ (1 : ℝ))) ∂P ≤
      ∫⁻ _, ENNReal.ofReal (Real.exp R) ∂P :=
    lintegral_mono_ae (hR.mono fun u hu ↦ by
      rw [one_mul, Real.rpow_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hu))
  rw [lintegral_const] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _))

/-- Every finitely supported measure `finiteProbMeasure x w` satisfies `HasLightTail`. -/
theorem hasLightTail_finiteProbMeasure {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (x : ι → E) (w : ι → ℝ) :
    HasLightTail (finiteProbMeasure x w) := by
  refine ⟨1, one_pos, 1, one_pos, ?_⟩
  have hmeas : Measurable fun u : E ↦ ENNReal.ofReal (Real.exp (1 * ‖u‖ ^ (1 : ℝ))) := by
    simp only [one_mul, Real.rpow_one]
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_norm)
  rw [lintegral_finiteProbMeasure_of_measurable x w hmeas]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Every univariate Gaussian distribution `gaussianReal μ v` satisfies `HasLightTail`. -/
theorem hasLightTail_gaussianReal (μ : ℝ) (v : ℝ≥0) : HasLightTail (gaussianReal μ v) := by
  refine ⟨1, one_pos, 1, one_pos, ?_⟩
  have h1 : Integrable (fun u : ℝ ↦ Real.exp u) (gaussianReal μ v) := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := μ) (v := v) 1
  have h2 : Integrable (fun u : ℝ ↦ Real.exp (-u)) (gaussianReal μ v) := by
    simpa only [neg_one_mul] using integrable_exp_mul_gaussianReal (μ := μ) (v := v) (-1)
  refine (lintegral_mono fun u ↦ ?_).trans_lt (h1.add h2).2
  rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Pi.add_apply, ← ofReal_norm,
    Real.norm_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 u with hu | hu <;> [rw [abs_of_nonneg hu]; rw [abs_of_nonpos hu]] <;>
    linarith [Real.exp_pos (-u), Real.exp_pos u]

private lemma rpow_le_const_mul_exp {a s p : ℝ} (ha : 0 < a) (hs : 0 < s) (hp : 0 ≤ p) :
    ∃ C > 0, ∀ r ≥ (0 : ℝ), r ^ p ≤ C * Real.exp (s * r ^ a) := by
  let m : ℕ := Nat.ceil (p / a)
  have hma : p ≤ (m : ℝ) * a := (div_le_iff₀ ha).1 (Nat.le_ceil (p / a))
  refine ⟨1 + (m.factorial : ℝ) / s ^ m, by positivity, fun r hr ↦ ?_⟩
  have hexp_ge_one : 1 ≤ Real.exp (s * r ^ a) :=
    Real.one_le_exp (mul_nonneg hs.le (Real.rpow_nonneg hr a))
  have hpow : (s * r ^ a) ^ m ≤ (m.factorial : ℝ) * Real.exp (s * r ^ a) :=
    (div_le_iff₀' (Nat.cast_pos.2 (Nat.factorial_pos m))).1
      (Real.pow_div_factorial_le_exp (s * r ^ a) (mul_nonneg hs.le (Real.rpow_nonneg hr a)) m)
  have hrma : r ^ ((m : ℝ) * a) ≤ ((m.factorial : ℝ) / s ^ m) * Real.exp (s * r ^ a) := by
    rw [mul_comm (m : ℝ) a, Real.rpow_mul hr, Real.rpow_natCast, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos hs m), mul_comm _ (s ^ m), ← mul_pow]
    exact hpow
  have hrp : r ^ p ≤ 1 + r ^ ((m : ℝ) * a) := by
    rcases le_total r 1 with hr1 | hr1
    · linarith [Real.rpow_le_one hr hr1 hp, Real.rpow_nonneg hr ((m : ℝ) * a)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hr1 hma]
  calc r ^ p ≤ 1 + ((m.factorial : ℝ) / s ^ m) * Real.exp (s * r ^ a) := by linarith
    _ ≤ 1 * Real.exp (s * r ^ a) + ((m.factorial : ℝ) / s ^ m) * Real.exp (s * r ^ a) := by
        linarith
    _ = (1 + (m.factorial : ℝ) / s ^ m) * Real.exp (s * r ^ a) := by ring

private lemma rpow_mul_exp_half_le_const_mul_exp {a t p : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hp : 0 ≤ p) :
    ∃ C > 0, ∀ r ≥ (0 : ℝ), r ^ p * Real.exp ((t / 2) * r ^ a) ≤ C * Real.exp (t * r ^ a) := by
  obtain ⟨C, hC, hbd⟩ := rpow_le_const_mul_exp ha (half_pos ht) hp
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have heq : Real.exp (t * r ^ a) = Real.exp ((t / 2) * r ^ a) * Real.exp ((t / 2) * r ^ a) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbd r hr) (Real.exp_pos _).le

/-- Every light-tailed measure has finite polynomial moments of all nonnegative orders. -/
theorem HasLightTail.lintegral_norm_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {P : Measure E} (hP : HasLightTail P) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ u, ENNReal.ofReal (‖u‖ ^ p) ∂P < ⊤ := by
  obtain ⟨a, ha, t, ht, hlt⟩ := hP
  obtain ⟨C, hC, hbd⟩ := rpow_le_const_mul_exp ha ht hp
  calc ∫⁻ u, ENNReal.ofReal (‖u‖ ^ p) ∂P
      ≤ ∫⁻ u, ENNReal.ofReal (C * Real.exp (t * ‖u‖ ^ a)) ∂P :=
        lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (hbd ‖u‖ (norm_nonneg u))
    _ = ENNReal.ofReal C * ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P := by
        simp_rw [ENNReal.ofReal_mul hC.le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

end LightTail

/-! ### 2. General-$p$ finite-grid $W_p$--$\ell_1$ bound -/

section FiniteGridWp

private lemma sum_posPart_sub_eq_symm {ι : Type*} [Fintype ι] {w₁ w₂ : ι → ℝ}
    (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) :
    ∑ k, max (w₂ k - w₁ k) 0 = ∑ k, max (w₁ k - w₂ k) 0 := by
  have hdiff : ∑ k, (max (w₁ k - w₂ k) 0 - max (w₂ k - w₁ k) 0) = 0 := by
    have hpt : ∀ k, max (w₁ k - w₂ k) 0 - max (w₂ k - w₁ k) 0 = w₁ k - w₂ k := fun k ↦ by
      rcases le_total (w₁ k) (w₂ k) with h | h <;> simp [sub_nonpos.2, sub_nonneg.2, h]
    simp_rw [hpt, Finset.sum_sub_distrib, hw₁.sum_eq_one, hw₂.sum_eq_one, sub_self]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff; exact hdiff.symm

private lemma sum_abs_sub_eq_two_mul_posPart {ι : Type*} [Fintype ι] {w₁ w₂ : ι → ℝ}
    (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) :
    ∑ k, |w₁ k - w₂ k| = 2 * ∑ k, max (w₁ k - w₂ k) 0 := by
  have hpt : ∀ k, |w₁ k - w₂ k| = max (w₁ k - w₂ k) 0 + max (w₂ k - w₁ k) 0 := fun k ↦ by
    rcases le_total (w₁ k) (w₂ k) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h),
        max_eq_left (sub_nonneg.2 h), zero_add, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h),
        max_eq_right (sub_nonpos.2 h), add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, sum_posPart_sub_eq_symm hw₁ hw₂, two_mul]

/-- **General-$p$ finite-grid $W_p$--$\ell_1$ bound on pseudometric spaces.** If `0 < p` and
`dist (c i) (c j) ≤ D` for all `i, j`, then
`W_p(finiteProbMeasure c w₁, finiteProbMeasure c w₂) ^ p ≤ (D ^ p / 2) ∑ i, |w₁ i - w₂ i|`. -/
theorem wassersteinEDist_rpow_finiteProbMeasure_le_of_dist_le {ι X : Type*} [Fintype ι]
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] (c : ι → X)
    {w₁ w₂ : ι → ℝ} (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) {p D : ℝ} (hp : 0 < p)
    (hD : ∀ i j, dist (c i) (c j) ≤ D) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure c w₁)
        (finiteProbMeasure c w₂) ^ p ≤
      ENNReal.ofReal ((D ^ p / 2) * ∑ i, |w₁ i - w₂ i|) := by
  classical
  have hW := isDiscreteCoupling_residualCoupling hw₁ hw₂
  have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top c c hW
  rw [ENNReal.toReal_ofReal hp.le] at hle
  refine hle.trans ?_
  have hterm : ∀ i j, ENNReal.ofReal (residualCoupling w₁ w₂ i j) * edist (c i) (c j) ^ p =
      ENNReal.ofReal (residualCoupling w₁ w₂ i j * dist (c i) (c j) ^ p) := fun i j ↦ by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
      ← ENNReal.ofReal_mul (hW.nonneg i j)]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hW.nonneg _ j)
    (Real.rpow_nonneg dist_nonneg p)), ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.nonneg i j) (Real.rpow_nonneg dist_nonneg p))]
  refine ENNReal.ofReal_le_ofReal ?_
  let r : ℝ := ∑ k, max (w₁ k - w₂ k) 0
  have hr_symm : ∑ k, max (w₂ k - w₁ k) 0 = r := sum_posPart_sub_eq_symm hw₁ hw₂
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hcost_pt : ∀ i j, residualCoupling w₁ w₂ i j * dist (c i) (c j) ^ p ≤
      (max (w₁ i - w₂ i) 0 * max (w₂ j - w₁ j) 0 / r) * D ^ p := fun i j ↦ by
    rw [residualCoupling_def, add_mul]
    have hdiag : (if i = j then min (w₁ i) (w₂ i) else 0) * dist (c i) (c j) ^ p = 0 := by
      split_ifs with hij
      · subst hij; simp [Real.zero_rpow hp.ne']
      · simp
    rw [hdiag, zero_add]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hD i j) hp.le)
      (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hr_nn)
  calc ∑ i, ∑ j, residualCoupling w₁ w₂ i j * dist (c i) (c j) ^ p
      ≤ ∑ i, ∑ j, (max (w₁ i - w₂ i) 0 * max (w₂ j - w₁ j) 0 / r) * D ^ p :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcost_pt i j
    _ = (r * r / r) * D ^ p := by
        simp_rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hr_symm]
        rw [← Finset.sum_mul]
    _ = (D ^ p / 2) * ∑ i, |w₁ i - w₂ i| := by
        rw [sum_abs_sub_eq_two_mul_posPart hw₁ hw₂]
        rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
        · have hr0' : ∑ k, max (w₁ k - w₂ k) 0 = 0 := hr0.symm
          rw [show r = 0 from hr0', zero_mul, zero_div, zero_mul, hr0', mul_zero, mul_zero]
        · rw [mul_div_cancel_right₀ _ hr_pos.ne']; ring

/-- **General-$p$ finite-grid $W_p$--$\ell_1$ bound on normed groups.** If `0 < p` and
`‖c i‖ ≤ B` for all `i`, then
`W_p(finiteProbMeasure c w₁, finiteProbMeasure c w₂) ^ p ≤ ((2 * B) ^ p / 2) ∑ i, |w₁ i - w₂ i|`.
-/
theorem wassersteinEDist_rpow_finiteProbMeasure_le_of_norm_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E] (c : ι → E)
    {w₁ w₂ : ι → ℝ} (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) {p B : ℝ} (hp : 0 < p)
    (hB : ∀ i, ‖c i‖ ≤ B) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure c w₁)
        (finiteProbMeasure c w₂) ^ p ≤
      ENNReal.ofReal (((2 * B) ^ p / 2) * ∑ i, |w₁ i - w₂ i|) :=
  wassersteinEDist_rpow_finiteProbMeasure_le_of_dist_le c hw₁ hw₂ hp fun i j ↦ by
    calc dist (c i) (c j) = ‖c i - c j‖ := dist_eq_norm _ _
      _ ≤ ‖c i‖ + ‖c j‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB i) (hB j)
      _ = 2 * B := (two_mul B).symm

end FiniteGridWp

/-! ### 3. Stretched-exponential tail bound for truncated power sums -/

section TruncatedTailSum

private lemma exp_le_one_add_mul_exp {x : ℝ} : Real.exp x ≤ 1 + x * Real.exp x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h2
  linarith

private lemma measurable_exp_norm_rpow {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (a t : ℝ) :
    Measurable fun u : E ↦ Real.exp (t * ‖u‖ ^ a) :=
  Real.continuous_exp.measurable.comp ((measurable_norm.pow_const a).const_mul t)

private lemma integrable_exp_norm_rpow {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure E} {a t : ℝ}
    (hlt : ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤) :
    Integrable (fun u : E ↦ Real.exp (t * ‖u‖ ^ a)) P := by
  refine ⟨(measurable_exp_norm_rpow a t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun u ↦ (Real.exp_pos _).le)]
  exact hlt

private lemma exists_cutoff_tail_sum_stretched_exp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {p a t δ : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (ht : 0 < t) (hδ : 0 < δ)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤) :
    ∃ M ≥ (1 : ℝ), ∃ C₁ > 0, ∃ C₂ > 0,
      let Y : E → ℝ := fun u ↦ if M ≤ ‖u‖ then ‖u‖ ^ p else 0
      (∫ u, Y u ∂P ≤ δ / 4) ∧
      ∀ N ≥ 1, (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → E | (N : ℝ) * δ ≤ ∑ k : Fin N, Y (d k)} ≤
          ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ) ^ min 1 (a / p))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let α : ℝ := min 1 (a / p)
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos ha hp_pos)
  have hα_le_one : α ≤ 1 := min_le_left _ _
  have hαp_le_a : p * α ≤ a := by
    calc p * α ≤ p * (a / p) := mul_le_mul_of_nonneg_left (min_le_right _ _) hp_pos.le
      _ = a := mul_div_cancel₀ a hp_pos.ne'
  have hexp_int : Integrable (fun u : E ↦ Real.exp (t * ‖u‖ ^ a)) P :=
    integrable_exp_norm_rpow hlight
  let g : E → ℝ := fun u ↦ ‖u‖ ^ p * Real.exp ((t / 2) * ‖u‖ ^ a)
  have hg_meas : Measurable g :=
    (measurable_norm.pow_const p).mul (measurable_exp_norm_rpow a (t / 2))
  obtain ⟨Cg, hCg, hg_bd⟩ := rpow_mul_exp_half_le_const_mul_exp ha ht hp_pos.le
  have hg_int : Integrable g P :=
    (hexp_int.const_mul Cg).mono' hg_meas.aestronglyMeasurable
      (ae_of_all P fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg u) p)
          (Real.exp_pos _).le)]
        exact hg_bd ‖u‖ (norm_nonneg u))
  let hseq : ℕ → E → ℝ := fun n u ↦ if ((n : ℝ) + 1) ≤ ‖u‖ then g u else 0
  have hhseq_meas : ∀ n, Measurable (hseq n) := fun n ↦
    Measurable.ite (measurableSet_le measurable_const measurable_norm) hg_meas measurable_const
  have hhseq_lim : Tendsto (fun n : ℕ ↦ ∫ u, hseq n u ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence g
      (fun n ↦ (hhseq_meas n).aestronglyMeasurable) hg_int (fun n ↦ ae_of_all P fun u ↦ ?_)
      (ae_of_all P fun u ↦ ?_)
    · dsimp only [hseq]; split_ifs
      · exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg u) p)
          (Real.exp_pos _).le) |>.le
      · rw [norm_zero]; exact mul_nonneg (Real.rpow_nonneg (norm_nonneg u) p) (Real.exp_pos _).le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ⌈‖u‖⌉₊] with n hn
      have hlt_norm : ‖u‖ < (n : ℝ) + 1 := by
        have h1 : ‖u‖ ≤ (⌈‖u‖⌉₊ : ℝ) := Nat.le_ceil ‖u‖
        have h2 : (⌈‖u‖⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast hn
        linarith
      simp [hseq, not_le.2 hlt_norm]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (hhseq_lim.eventually (ge_mem_nhds (by positivity : 0 < δ / 4)))
  let M : ℝ := (n₀ : ℝ) + 1
  have hM_ge : 1 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  let Y : E → ℝ := fun u ↦ if M ≤ ‖u‖ then ‖u‖ ^ p else 0
  have hY_meas : Measurable Y :=
    Measurable.ite (measurableSet_le measurable_const measurable_norm)
      (measurable_norm.pow_const p) measurable_const
  have hY_nn : ∀ u, 0 ≤ Y u := fun u ↦ by
    dsimp only [Y]; split_ifs; exacts [Real.rpow_nonneg (norm_nonneg u) p, le_rfl]
  have hY_rpow_le : ∀ u, (Y u) ^ α ≤ ‖u‖ ^ a := fun u ↦ by
    dsimp only [Y]; split_ifs with hu
    · rw [← Real.rpow_mul (norm_nonneg u)]
      exact Real.rpow_le_rpow_of_exponent_le (hM_ge.trans hu) hαp_le_a
    · rw [Real.zero_rpow hα_pos.ne']; exact Real.rpow_nonneg (norm_nonneg u) a
  have hYexp_le : ∀ u, Y u * Real.exp ((t / 2) * (Y u) ^ α) ≤ hseq n₀ u := fun u ↦ by
    dsimp only [Y, hseq, M]; split_ifs with hu
    · refine mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (half_pos ht).le))
        (Real.rpow_nonneg (norm_nonneg u) p)
      rw [← Real.rpow_mul (norm_nonneg u)]
      exact Real.rpow_le_rpow_of_exponent_le (hM_ge.trans hu) hαp_le_a
    · simp
  have hhseq_int : Integrable (hseq n₀) P :=
    hg_int.mono' (hhseq_meas n₀).aestronglyMeasurable (ae_of_all P fun u ↦ by
      dsimp only [hseq]; split_ifs
      · exact (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg u) p)
          (Real.exp_pos _).le)).le
      · rw [norm_zero]; exact mul_nonneg (Real.rpow_nonneg (norm_nonneg u) p) (Real.exp_pos _).le)
  have hYexp_int : Integrable (fun u ↦ Y u * Real.exp ((t / 2) * (Y u) ^ α)) P :=
    hhseq_int.mono' ((hY_meas.mul (Real.continuous_exp.measurable.comp
      ((hY_meas.pow_const α).const_mul (t / 2)))).aestronglyMeasurable) (ae_of_all P fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hY_nn u) (Real.exp_pos _).le)]
        exact hYexp_le u)
  have hY_int : Integrable Y P :=
    hYexp_int.mono' hY_meas.aestronglyMeasurable (ae_of_all P fun u ↦ by
      rw [Real.norm_of_nonneg (hY_nn u)]
      exact le_mul_of_one_le_right (hY_nn u)
        (Real.one_le_exp (mul_nonneg (half_pos ht).le (Real.rpow_nonneg (hY_nn u) α))))
  have hYexp_mean : ∫ u, Y u * Real.exp ((t / 2) * (Y u) ^ α) ∂P ≤ δ / 4 :=
    (integral_mono hYexp_int hhseq_int hYexp_le).trans (hn₀ n₀ le_rfl)
  have hY_mean : ∫ u, Y u ∂P ≤ δ / 4 :=
    (integral_mono hY_int hYexp_int fun u ↦ le_mul_of_one_le_right (hY_nn u)
      (Real.one_le_exp (mul_nonneg (half_pos ht).le (Real.rpow_nonneg (hY_nn u) α)))).trans
      hYexp_mean
  let c₁ : ℝ := (t / 2) * (δ / 2) ^ α
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨CN, hCN, hN_absorb⟩ := rpow_le_const_mul_exp hα_pos hc₁ zero_le_one
  let A : ℝ := (∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P).toReal
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hA_eq : ENNReal.ofReal A = ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P :=
    ENNReal.ofReal_toReal hlight.ne
  refine ⟨M, hM_ge, CN * A + 1, by positivity, c₁, hc₁, hY_mean, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one hN)
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let L : ℝ := (N : ℝ) * δ / 2
  have hL_pos : 0 < L := by positivity
  let θ : ℝ := (t / 2) * L ^ (α - 1)
  have hθ_pos : 0 < θ := by positivity
  let W : E → ℝ := fun u ↦ if Y u ≤ L then Y u else 0
  have hW_meas : Measurable W :=
    Measurable.ite (measurableSet_le hY_meas measurable_const) hY_meas measurable_const
  have hW_nn : ∀ u, 0 ≤ W u := fun u ↦ by dsimp only [W]; split_ifs; exacts [hY_nn u, le_rfl]
  have hW_le_L : ∀ u, W u ≤ L := fun u ↦ by dsimp only [W]; split_ifs with h; exacts [h, hL_pos.le]
  have hW_le_Y : ∀ u, W u ≤ Y u := fun u ↦ by dsimp only [W]; split_ifs; exacts [le_rfl, hY_nn u]
  have hθW_le : ∀ u, θ * W u ≤ (t / 2) * (Y u) ^ α := fun u ↦ by
    rcases (hW_nn u).eq_or_lt with h0 | hW_pos
    · rw [← h0, mul_zero]; exact mul_nonneg (half_pos ht).le (Real.rpow_nonneg (hY_nn u) α)
    · have hWY : W u = Y u := by
        dsimp only [W] at hW_pos ⊢; split_ifs with h
        · rfl
        · simp [h] at hW_pos
      have hdiv_le : W u / L ≤ 1 := (div_le_one hL_pos).2 (hW_le_L u)
      have hratio_le : (W u / L) ^ (1 - α) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hW_pos.le hL_pos.le) hdiv_le (sub_nonneg.2 hα_le_one)
      have hid : L ^ (α - 1) * W u = (W u / L) ^ (1 - α) * (W u) ^ α := by
        rw [Real.div_rpow hW_pos.le hL_pos.le, div_mul_eq_mul_div,
          ← Real.rpow_add hW_pos, sub_add_cancel, Real.rpow_one, div_eq_mul_inv,
          ← Real.rpow_neg hL_pos.le, neg_sub, mul_comm]
      rw [hWY] at hid hratio_le ⊢
      calc θ * Y u = (t / 2) * (L ^ (α - 1) * Y u) := by dsimp only [θ]; ring
        _ = (t / 2) * ((Y u / L) ^ (1 - α) * (Y u) ^ α) := by rw [hid]
        _ ≤ (t / 2) * (1 * (Y u) ^ α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hratio_le (Real.rpow_nonneg (hY_nn u) α))
              (half_pos ht).le
        _ = (t / 2) * (Y u) ^ α := by rw [one_mul]
  have hmgf_int : Integrable (fun u ↦ Real.exp (θ * W u)) P :=
    (integrable_const (Real.exp (θ * L))).mono'
      (Real.continuous_exp.measurable.comp (hW_meas.const_mul θ)).aestronglyMeasurable
      (ae_of_all P fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hW_le_L u) hθ_pos.le))
  have hmgf_le : ∫ u, Real.exp (θ * W u) ∂P ≤ Real.exp (θ * δ / 4) := by
    have hpt : ∀ u, Real.exp (θ * W u) ≤ 1 + θ * (Y u * Real.exp ((t / 2) * (Y u) ^ α)) :=
      fun u ↦ by
      calc Real.exp (θ * W u) ≤ 1 + (θ * W u) * Real.exp (θ * W u) := exp_le_one_add_mul_exp
        _ ≤ 1 + (θ * Y u) * Real.exp ((t / 2) * (Y u) ^ α) :=
            add_le_add_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (hW_le_Y u) hθ_pos.le)
                (Real.exp_le_exp.2 (hθW_le u)) (Real.exp_pos _).le
                (mul_nonneg hθ_pos.le (hY_nn u))) 1
        _ = 1 + θ * (Y u * Real.exp ((t / 2) * (Y u) ^ α)) := by ring
    calc ∫ u, Real.exp (θ * W u) ∂P
        ≤ ∫ u, (1 + θ * (Y u * Real.exp ((t / 2) * (Y u) ^ α))) ∂P :=
          integral_mono hmgf_int ((integrable_const 1).add (hYexp_int.const_mul θ)) hpt
      _ = 1 + θ * ∫ u, Y u * Real.exp ((t / 2) * (Y u) ^ α) ∂P := by
          rw [integral_add (integrable_const 1) (hYexp_int.const_mul θ), integral_const,
            probReal_univ, one_smul, integral_const_mul]
      _ ≤ 1 + θ * (δ / 4) := by gcongr
      _ = θ * δ / 4 + 1 := by ring
      _ ≤ Real.exp (θ * δ / 4) := Real.add_one_le_exp _
  let E₁ : Set (Fin N → E) := {d | ∃ k : Fin N, L < Y (d k)}
  let E₂ : Set (Fin N → E) := {d | (N : ℝ) * δ ≤ ∑ k : Fin N, W (d k)}
  have hsub : {d : Fin N → E | (N : ℝ) * δ ≤ ∑ k : Fin N, Y (d k)} ⊆ E₁ ∪ E₂ := fun d hd ↦ by
    by_cases h1 : d ∈ E₁
    · exact Or.inl h1
    · refine Or.inr ?_
      simp only [E₁, mem_ofPred_eq, not_exists, not_lt] at h1
      have hsum_eq : ∑ k : Fin N, W (d k) = ∑ k : Fin N, Y (d k) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp only [W]; simp [h1 k]
      simpa only [E₂, mem_ofPred_eq, hsum_eq] using hd
  have htL : t * L ^ α = 2 * c₁ * (N : ℝ) ^ α := by
    have hL_eq : L = (N : ℝ) * (δ / 2) := by dsimp only [L]; ring
    rw [hL_eq, Real.mul_rpow hN_pos.le (half_pos hδ).le]; dsimp only [c₁]; ring
  have hE₁_le : μN E₁ ≤ ENNReal.ofReal (CN * A * Real.exp (-c₁ * (N : ℝ) ^ α)) := by
    have hunion : E₁ = ⋃ k : Fin N, (Function.eval k) ⁻¹' {u : E | L < Y u} := by ext d; simp [E₁]
    have hsingle : P {u : E | L < Y u} ≤ ENNReal.ofReal (A * Real.exp (-2 * c₁ * (N : ℝ) ^ α)) := by
      have hmark : ENNReal.ofReal (Real.exp (t * L ^ α)) * P {u : E | L < Y u} ≤
          ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P := by
        have hsub_u : {u : E | L < Y u} ⊆
            {u : E | ENNReal.ofReal (Real.exp (t * L ^ α)) ≤
              ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a))} := fun u hu ↦ by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht.le))
          exact (Real.rpow_le_rpow hL_pos.le (le_of_lt hu) hα_pos.le).trans (hY_rpow_le u)
        exact (mul_le_mul_of_nonneg_left (measure_mono hsub_u) zero_le).trans
          (mul_meas_ge_le_lintegral₀
            (ENNReal.measurable_ofReal.comp (measurable_exp_norm_rpow a t)).aemeasurable _)
      have hpos_e : ENNReal.ofReal (Real.exp (t * L ^ α)) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      have hne_top_e : ENNReal.ofReal (Real.exp (t * L ^ α)) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [← hA_eq] at hmark
      have hdiv : P {u : E | L < Y u} ≤
          ENNReal.ofReal A / ENNReal.ofReal (Real.exp (t * L ^ α)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl hne_top_e)).2 (by rwa [mul_comm])
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
        ← ENNReal.ofReal_mul hA_nn, htL,
        show -(2 * c₁ * (N : ℝ) ^ α) = -2 * c₁ * (N : ℝ) ^ α by ring]
    have hmeas_single : MeasurableSet {u : E | L < Y u} :=
      measurableSet_lt measurable_const hY_meas
    calc μN E₁ ≤ ∑ k : Fin N, μN ((Function.eval k) ⁻¹' {u : E | L < Y u}) := by
          rw [hunion]; exact measure_iUnion_fintype_le _ _
      _ = ∑ _k : Fin N, P {u : E | L < Y u} := Finset.sum_congr rfl fun k _ ↦
          (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) k).measure_preimage
            hmeas_single.nullMeasurableSet
      _ = (N : ℝ≥0∞) * P {u : E | L < Y u} := by simp
      _ ≤ ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (A * Real.exp (-2 * c₁ * (N : ℝ) ^ α)) := by
          rw [ENNReal.ofReal_natCast]; exact mul_le_mul_of_nonneg_left hsingle zero_le
      _ = ENNReal.ofReal ((N : ℝ) * (A * Real.exp (-2 * c₁ * (N : ℝ) ^ α))) :=
          (ENNReal.ofReal_mul hN_pos.le).symm
      _ ≤ ENNReal.ofReal (CN * A * Real.exp (-c₁ * (N : ℝ) ^ α)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hNa := hN_absorb (N : ℝ) hN_pos.le
          rw [Real.rpow_one] at hNa
          have hexp_split : Real.exp (-2 * c₁ * (N : ℝ) ^ α) =
              Real.exp (-(c₁ * (N : ℝ) ^ α)) * Real.exp (-c₁ * (N : ℝ) ^ α) := by
            rw [← Real.exp_add]; congr 1; ring
          have hNa' : (N : ℝ) * Real.exp (-(c₁ * (N : ℝ) ^ α)) ≤ CN := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            exact hNa
          calc (N : ℝ) * (A * Real.exp (-2 * c₁ * (N : ℝ) ^ α))
              = ((N : ℝ) * Real.exp (-(c₁ * (N : ℝ) ^ α))) *
                  (A * Real.exp (-c₁ * (N : ℝ) ^ α)) := by
                rw [hexp_split]; ring
            _ ≤ CN * (A * Real.exp (-c₁ * (N : ℝ) ^ α)) :=
                mul_le_mul_of_nonneg_right hNa' (mul_nonneg hA_nn (Real.exp_pos _).le)
            _ = CN * A * Real.exp (-c₁ * (N : ℝ) ^ α) := by ring
  have hE₂_le : μN E₂ ≤ ENNReal.ofReal (Real.exp (-c₁ * (N : ℝ) ^ α)) := by
    let F : (Fin N → E) → ℝ := fun d ↦ ∏ k : Fin N, Real.exp (θ * W (d k))
    have hF_meas : Measurable F :=
      Finset.measurable_prod Finset.univ fun k _ ↦
        (Real.continuous_exp.measurable.comp (hW_meas.const_mul θ)).comp (measurable_pi_apply k)
    have hF_nn : ∀ d, 0 ≤ F d := fun d ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hF_int : Integrable F μN :=
      (integrable_const (Real.exp (θ * L) ^ N)).mono' hF_meas.aestronglyMeasurable
        (ae_of_all μN fun d ↦ by
          rw [Real.norm_of_nonneg (hF_nn d)]; dsimp only [F]
          rw [← Real.exp_sum, ← Real.exp_natCast_mul]
          refine Real.exp_le_exp.2 ?_
          calc ∑ k : Fin N, θ * W (d k) ≤ ∑ _k : Fin N, θ * L :=
                Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hW_le_L (d k)) hθ_pos.le
            _ = (N : ℝ) * (θ * L) := by simp)
    have hF_mean : ∫ d, F d ∂μN ≤ Real.exp ((N : ℝ) * (θ * δ / 4)) := by
      have hprod := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin N) (μ := P)
        (fun u ↦ Real.exp (θ * W u))
      rw [Fintype.card_fin] at hprod
      calc ∫ d, F d ∂μN = (∫ u, Real.exp (θ * W u) ∂P) ^ N := hprod
        _ ≤ (Real.exp (θ * δ / 4)) ^ N :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf_le N
        _ = Real.exp ((N : ℝ) * (θ * δ / 4)) := (Real.exp_natCast_mul N _).symm
    have hF_ge : ∀ d ∈ E₂, Real.exp (θ * ((N : ℝ) * δ)) ≤ F d := fun d hd ↦ by
      dsimp only [F]; rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hθ_pos.le)
    have hmark : ENNReal.ofReal (Real.exp (θ * ((N : ℝ) * δ))) * μN E₂ ≤
        ∫⁻ d, ENNReal.ofReal (F d) ∂μN :=
      (mul_le_mul_of_nonneg_left
        (measure_mono fun d hd ↦ ENNReal.ofReal_le_ofReal (hF_ge d hd)) zero_le).trans
        (mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable _)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all μN hF_nn)] at hmark
    have hdiv : μN E₂ ≤
        ENNReal.ofReal (∫ d, F d ∂μN) / ENNReal.ofReal (Real.exp (θ * ((N : ℝ) * δ))) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
    refine hdiv.trans ?_
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ← ENNReal.ofReal_mul (integral_nonneg hF_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hθNδ : θ * ((N : ℝ) * δ) = 2 * c₁ * (N : ℝ) ^ α := by
      have h1 : θ * ((N : ℝ) * δ) = t * L ^ α := by
        have h2L : (N : ℝ) * δ = 2 * L := by dsimp only [L]; ring
        rw [h2L]; dsimp only [θ]
        calc (t / 2) * L ^ (α - 1) * (2 * L) = t * (L ^ (α - 1) * L ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = t * L ^ α := by rw [← Real.rpow_add hL_pos, sub_add_cancel]
      exact h1.trans htL
    calc (∫ d, F d ∂μN) * Real.exp (-(θ * ((N : ℝ) * δ)))
        ≤ Real.exp ((N : ℝ) * (θ * δ / 4)) * Real.exp (-(θ * ((N : ℝ) * δ))) :=
          mul_le_mul_of_nonneg_right hF_mean (Real.exp_pos _).le
      _ = Real.exp (-(3 / 4 : ℝ) * (θ * ((N : ℝ) * δ))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-c₁ * (N : ℝ) ^ α) := by
          rw [hθNδ]; exact Real.exp_le_exp.2 (by nlinarith [hc₁, Real.rpow_pos_of_pos hN_pos α])
  calc μN {d : Fin N → E | (N : ℝ) * δ ≤ ∑ k : Fin N, Y (d k)}
      ≤ μN (E₁ ∪ E₂) := measure_mono hsub
    _ ≤ μN E₁ + μN E₂ := measure_union_le E₁ E₂
    _ ≤ ENNReal.ofReal (CN * A * Real.exp (-c₁ * (N : ℝ) ^ α)) +
          ENNReal.ofReal (Real.exp (-c₁ * (N : ℝ) ^ α)) := add_le_add hE₁_le hE₂_le
    _ = ENNReal.ofReal ((CN * A + 1) * Real.exp (-c₁ * (N : ℝ) ^ α)) := by
        rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]; congr 1; ring

end TruncatedTailSum

/-! ### 4. Empirical $W_p$ concentration (`1 ≤ p < ∞`) -/

section EmpiricalWpConcentration

private lemma wassersteinEDist_map_rpow_le_lintegral {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    {T : E → E} (hT : Measurable T) {p : ℝ} (hp : 0 < p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map T) ^ p ≤
      ∫⁻ u, edist u (T u) ^ p ∂μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have h1 := ENNReal.rpow_le_rpow
    (TauCeti.wassersteinEDist_map_le (μ := μ) measurable_edist hT.aemeasurable (ENNReal.ofReal p))
    hp.le
  refine h1.trans_eq ?_
  have hed : Measurable fun u : E ↦ edist u (T u) := measurable_edist.comp (measurable_id.prodMk hT)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hed.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  exact lintegral_congr fun u ↦ by simp

/-- **Stretched-exponential empirical $W_p$ concentration under light-tailed laws (`1 ≤ p < ∞`).**
On any proper real normed space `E`, if `P` is a Borel probability measure satisfying
`∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤` (`a > 0, t > 0`), then for every `1 ≤ p`
and `ε > 0`, there exist `C₁ > 0` and `C₂ > 0` such that for all `N ≥ 1`,
`P^⊗N {d | ofReal ε ≤ W_p(P, uniformProbMeasure d)} ≤ ofReal (C₁ * exp (-C₂ * N ^ min 1 (a/p)))`.
-/
theorem wassersteinEDist_empirical_stretched_exp_tail {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {p a t ε : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (ht : 0 < t)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤) (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ N ≥ 1,
      (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → E |
          ENNReal.ofReal ε ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ) ^ min 1 (a / p))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hr_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let r : ℝ := ε / 8
  have hr : 0 < r := by positivity
  let δ : ℝ := r ^ p
  have hδ : 0 < δ := Real.rpow_pos_of_pos hr p
  let α : ℝ := min 1 (a / p)
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos ha hp_pos)
  have hα_le_one : α ≤ 1 := min_le_left _ _
  obtain ⟨M, hM_ge, C₁', hC₁', C₂', hC₂', hY_mean, hY_tail⟩ :=
    exists_cutoff_tail_sum_stretched_exp hp ha ht hδ hlight
  let Y : E → ℝ := fun u ↦ if M ≤ ‖u‖ then ‖u‖ ^ p else 0
  have hY_meas : Measurable Y :=
    Measurable.ite (measurableSet_le measurable_const measurable_norm)
      (measurable_norm.pow_const p) measurable_const
  have hY_nn : ∀ u, 0 ≤ Y u := fun u ↦ by
    dsimp only [Y]; split_ifs; exacts [Real.rpow_nonneg (norm_nonneg u) p, le_rfl]
  have hY_int : Integrable Y P := by
    obtain ⟨C, hC, hbd⟩ := rpow_le_const_mul_exp ha ht hp_pos.le
    refine ((integrable_exp_norm_rpow hlight).const_mul C).mono' hY_meas.aestronglyMeasurable
      (ae_of_all P fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hY_nn u)]; dsimp only [Y]; split_ifs
    · exact hbd ‖u‖ (norm_nonneg u)
    · exact mul_nonneg hC.le (Real.exp_pos _).le
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  obtain ⟨K, Q, c, hQ_meas, hQ_disj, hQ_cover, hc_norm, hQ_int, hQ_last, hc_last⟩ :=
    exists_measurablePartition_ball (E := E) hM_pos.le hr
  let T : E → E := quantizeMap Q c
  have hT_meas : Measurable T := measurable_quantizeMap hQ_meas hQ_disj hQ_cover c
  have hT_disp : ∀ u : E, ‖u - T u‖ ^ p ≤ r ^ p + Y u := fun u ↦ by
    by_cases hu : u ∈ Metric.ball (0 : E) M
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ_cover ▸ mem_univ u)
      refine Fin.lastCases (motive := fun i ↦ u ∈ Q i → ‖u - T u‖ ^ p ≤ r ^ p + Y u) ?_ ?_ i hi
      · intro hlast; rw [hQ_last] at hlast; exact False.elim (hlast hu)
      · intro j hj
        have hTu : T u = c j.castSucc := quantizeMap_of_mem hQ_disj c hj
        have hdist : ‖u - T u‖ ≤ r := by
          rw [hTu, ← dist_eq_norm]; exact (Metric.mem_ball.1 (hQ_int j hj).1).le
        exact (Real.rpow_le_rpow (norm_nonneg _) hdist hp_pos.le).trans
          (le_add_of_nonneg_right (hY_nn u))
    · have hM_le : M ≤ ‖u‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hu
      have hlast : u ∈ Q (Fin.last K) := by rwa [hQ_last]
      have hTu : T u = 0 := by
        rw [show T u = c (Fin.last K) from quantizeMap_of_mem hQ_disj c hlast, hc_last]
      rw [hTu, sub_zero]; dsimp only [Y]; simp only [hM_le, ↓reduceIte]
      exact le_add_of_nonneg_left hδ.le
  have h2_le_2p : (2 : ℝ) * r ^ p ≤ (2 * r) ^ p := by
    rw [Real.mul_rpow zero_le_two hr.le]
    have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
    exact mul_le_mul_of_nonneg_right h2p hδ.le
  have hP_map : P.map T = finiteProbMeasure c (quantizedWeights P Q) :=
    (map_quantizeMap P hQ_meas hQ_disj hQ_cover c).trans
      (quantizedMeasure_eq_finiteProbMeasure P Q c)
  have hw₁_vec : IsWeightVec (quantizedWeights P Q) :=
    isWeightVec_quantizedWeights hQ_meas hQ_disj (by rw [hQ_cover, compl_univ, measure_empty])
  have hb1 : TauCeti.wassersteinEDist (ENNReal.ofReal p) P (P.map T) ≤ ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.rpow_le_rpow_iff hp_pos, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
    refine (wassersteinEDist_map_rpow_le_lintegral P hT_meas hp_pos).trans ?_
    calc ∫⁻ u, edist u (T u) ^ p ∂P
        ≤ ∫⁻ u, ENNReal.ofReal (r ^ p + Y u) ∂P := lintegral_mono fun u ↦ by
          rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          exact ENNReal.ofReal_le_ofReal (hT_disp u)
      _ = ENNReal.ofReal (∫ u, (r ^ p + Y u) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal ((integrable_const _).add hY_int)
            (ae_of_all P fun u ↦ add_nonneg hδ.le (hY_nn u))).symm
      _ ≤ ENNReal.ofReal ((2 * r) ^ p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add (integrable_const _) hY_int, integral_const, probReal_univ, smul_eq_mul,
            one_mul]
          dsimp only [δ] at hY_mean ⊢; linarith [h2_le_2p]
  let s : ℝ := (2 * r) ^ p / (((K + 1 : ℕ) : ℝ) * (2 * M) ^ p)
  have hs_pos : 0 < s := by positivity
  let cellIdx : E → Fin (K + 1) := fun u ↦ Classical.choose (mem_iUnion.1 (hQ_cover ▸ mem_univ u))
  have hcell_mem : ∀ u, u ∈ Q (cellIdx u) :=
    fun u ↦ Classical.choose_spec (mem_iUnion.1 (hQ_cover ▸ mem_univ u))
  have hcell_iff : ∀ (u : E) (i : Fin (K + 1)), cellIdx u = i ↔ u ∈ Q i := fun u i ↦
    ⟨fun h ↦ h ▸ hcell_mem u, fun hui ↦ by
      by_contra hne; exact (hQ_disj hne).le_bot ⟨hcell_mem u, hui⟩⟩
  have hT_eq_comp : T = c ∘ cellIdx := funext fun u ↦ quantizeMap_of_mem hQ_disj c (hcell_mem u)
  refine ⟨2 * ((K + 1 : ℕ) : ℝ) + C₁', by positivity, min (2 * s ^ 2) C₂', by positivity,
    fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le zero_lt_one hN
  let : NeZero N := ⟨hN_pos.ne'⟩
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let Ycell : Fin N → (Fin N → E) → Fin (K + 1) := fun k d ↦ cellIdx (d k)
  let f_ind : Fin (K + 1) → E → ℝ := fun i u ↦ (Q i).indicator 1 u
  let B_freq : Set (Fin N → E) := {d | ∃ i : Fin (K + 1),
    (1 : ℝ) * s < |((N : ℝ)⁻¹ * ∑ k : Fin N, f_ind i (d k)) -
      ∫ d' : Fin N → E, f_ind i (d' 0) ∂μN|}
  let B_tail : Set (Fin N → E) := {d | (N : ℝ) * δ ≤ ∑ k : Fin N, Y (d k)}
  have hf_mean : ∀ i : Fin (K + 1),
      ∫ d' : Fin N → E, f_ind i (d' 0) ∂μN = quantizedWeights P Q i := by
    intro i
    have hint : Integrable (f_ind i) P :=
      (integrable_indicator_iff (hQ_meas i)).2 (integrableOn_const (hs := measure_ne_top P _))
    rw [integral_comp_eval (μ := fun _ : Fin N ↦ P) hint.aestronglyMeasurable,
      integral_indicator_one (hQ_meas i), Measure.real_def, quantizedWeights_def]
  have hfreq_eq : ∀ (d : Fin N → E) (i : Fin (K + 1)),
      empiricalFreq Ycell d i = (N : ℝ)⁻¹ * ∑ k : Fin N, f_ind i (d k) := fun d i ↦ by
    rw [empiricalFreq_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (if cellIdx (d k) = i then (1 : ℝ) else 0) = (Q i).indicator 1 (d k)
    by_cases hk : d k ∈ Q i <;> simp [hcell_iff, hk]
  have hsub_bad :
      {d : Fin N → E | ENNReal.ofReal ε ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ⊆
        B_freq ∪ B_tail := fun d hd_ge ↦ by
    by_contra hnot_bad; rcases not_or.1 hnot_bad with ⟨hnot_freq, hnot_tail⟩
    simp only [B_freq, mem_ofPred_eq, one_mul, hf_mean, ← hfreq_eq] at hnot_freq
    push Not at hnot_freq
    simp only [B_tail, mem_ofPred_eq, not_le] at hnot_tail
    have heq_emp_map : (uniformProbMeasure d).map T =
        finiteProbMeasure c (empiricalFreq Ycell d) := by
      rw [map_uniformProbMeasure d hT_meas, hT_eq_comp]
      have hmap_c := map_finiteProbMeasure id (empiricalFreq Ycell d) (f := c)
        (fun s _ ↦ (Set.toFinite (c ⁻¹' s)).measurableSet)
      rwa [finiteProbMeasure_id_empiricalFreq Ycell d,
        map_uniformProbMeasure _ (fun s _ ↦ (Set.toFinite (c ⁻¹' s)).measurableSet)] at hmap_c
    have hb2 : TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map T)
        ((uniformProbMeasure d).map T) ≤ ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.rpow_le_rpow_iff hp_pos,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le, hP_map, heq_emp_map]
      refine (wassersteinEDist_rpow_finiteProbMeasure_le_of_norm_le c hw₁_vec
        (isWeightVec_empiricalFreq hN_pos Ycell d) hp_pos hc_norm).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hsum_abs : ∑ i : Fin (K + 1), |quantizedWeights P Q i - empiricalFreq Ycell d i| ≤
          ((K + 1 : ℕ) : ℝ) * s := by
        calc ∑ i : Fin (K + 1), |quantizedWeights P Q i - empiricalFreq Ycell d i|
            ≤ ∑ _i : Fin (K + 1), s := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_sub_comm]; exact hnot_freq i
          _ = ((K + 1 : ℕ) : ℝ) * s := by simp
      have hcalc : ((2 * M) ^ p / 2) * (((K + 1 : ℕ) : ℝ) * s) = (2 * r) ^ p / 2 := by
        dsimp only [s]; field_simp [(show ((K + 1 : ℕ) : ℝ) ≠ 0 by positivity),
          (Real.rpow_pos_of_pos (mul_pos zero_lt_two hM_pos) p).ne']
      calc ((2 * M) ^ p / 2) * ∑ i, |quantizedWeights P Q i - empiricalFreq Ycell d i|
          ≤ ((2 * M) ^ p / 2) * (((K + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ = (2 * r) ^ p / 2 := hcalc
        _ ≤ (2 * r) ^ p := half_le_self (by positivity)
    have hb3 : TauCeti.wassersteinEDist (ENNReal.ofReal p) ((uniformProbMeasure d).map T)
        (uniformProbMeasure d) ≤ ENNReal.ofReal (2 * r) := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist, ← ENNReal.rpow_le_rpow_iff hp_pos,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
      refine (wassersteinEDist_map_rpow_le_lintegral (uniformProbMeasure d) hT_meas hp_pos).trans ?_
      rw [uniformProbMeasure_def, lintegral_finiteProbMeasure, Fintype.card_fin]
      have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
      have hsum_le : ∑ k : Fin N, ENNReal.ofReal (N : ℝ)⁻¹ * edist (d k) (T (d k)) ^ p ≤
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ k : Fin N, (r ^ p + Y (d k))) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
          mul_nonneg (inv_nonneg.2 hN_real.le) (add_nonneg hδ.le (hY_nn (d k))))]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hN_real.le)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hT_disp (d k)) (inv_nonneg.2 hN_real.le))
      refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add,
        ← mul_assoc, inv_mul_cancel₀ hN_real.ne', one_mul]
      have havg_lt : (N : ℝ)⁻¹ * ∑ k : Fin N, Y (d k) < δ := by
        rw [inv_mul_lt_iff₀ hN_real]; exact hnot_tail
      dsimp only [δ] at havg_lt ⊢; linarith [h2_le_2p]
    have : IsFiniteMeasure (P.map T) := by rw [hP_map]; infer_instance
    have : IsFiniteMeasure ((uniformProbMeasure d).map T) := by rw [heq_emp_map]; infer_instance
    have htot : TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d) ≤
        ENNReal.ofReal (6 * r) := calc
      TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)
          ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) P (P.map T) +
              (TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map T)
                  ((uniformProbMeasure d).map T) +
                TauCeti.wassersteinEDist (ENNReal.ofReal p) ((uniformProbMeasure d).map T)
                  (uniformProbMeasure d)) :=
        (TauCeti.wassersteinEDist_triangle measurable_edist hr_ge P (P.map T) _).trans
          (add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist hr_ge (P.map T)
            ((uniformProbMeasure d).map T) _))
      _ ≤ ENNReal.ofReal (2 * r) + (ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r)) :=
        add_le_add hb1 (add_le_add hb2 hb3)
      _ = ENNReal.ofReal (6 * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    exact (htot.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by dsimp only [r]; linarith))).not_ge hd_ge
  have h_indep : iIndepFun (fun (k : Fin N) (d : Fin N → E) ↦ d k) μN :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h_ident : ∀ k : Fin N, IdentDistrib (fun d : Fin N → E ↦ d k) (fun d ↦ d 0) μN μN := fun k ↦
    { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := ((MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) k).map_eq).trans
        (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) 0).map_eq.symm }
  have hhoeff := uniform_hoeffding_finset_tail_le (f := f_ind) h_indep h_ident
    (fun i ↦ measurable_const.indicator (hQ_meas i)) (c_bar := 1)
    (fun i u ↦ by dsimp only [f_ind]; by_cases hu : u ∈ Q i <;> simp [hu]) hs_pos.le
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNα_le_N : (N : ℝ) ^ α ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge_one hα_le_one
  have hB_freq_le : μN B_freq ≤
      ENNReal.ofReal (2 * ((K + 1 : ℕ) : ℝ) * Real.exp (-min (2 * s ^ 2) C₂' * (N : ℝ) ^ α)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μN B_freq), ← Measure.real_def]
    refine ENNReal.ofReal_le_ofReal (hhoeff.trans ?_)
    simp only [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : min (2 * s ^ 2) C₂' * (N : ℝ) ^ α ≤ (2 * s ^ 2) * (N : ℝ) :=
      mul_le_mul (min_le_left _ _) hNα_le_N (Real.rpow_nonneg (by positivity) α) (by positivity)
    linarith
  have hB_tail_le : μN B_tail ≤
      ENNReal.ofReal (C₁' * Real.exp (-min (2 * s ^ 2) C₂' * (N : ℝ) ^ α)) := by
    refine (hY_tail N hN).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁'.le
    have h1 : min (2 * s ^ 2) C₂' * (N : ℝ) ^ α ≤ C₂' * (N : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by positivity) α)
    linarith
  calc μN {d : Fin N → E | ENNReal.ofReal ε ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)}
      ≤ μN (B_freq ∪ B_tail) := measure_mono hsub_bad
    _ ≤ μN B_freq + μN B_tail := measure_union_le B_freq B_tail
    _ ≤ ENNReal.ofReal (2 * ((K + 1 : ℕ) : ℝ) * Real.exp (-min (2 * s ^ 2) C₂' * (N : ℝ) ^ α)) +
          ENNReal.ofReal (C₁' * Real.exp (-min (2 * s ^ 2) C₂' * (N : ℝ) ^ α)) :=
        add_le_add hB_freq_le hB_tail_le
    _ = ENNReal.ofReal ((2 * ((K + 1 : ℕ) : ℝ) + C₁') *
          Real.exp (-min (2 * s ^ 2) C₂' * (N : ℝ) ^ α)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Exponential empirical $W_p$ concentration when $a \ge p$.** When the light-tail exponent
satisfies `p ≤ a`, `min 1 (a / p) = 1`, yielding genuine exponential decay `C₁ * exp (-C₂ * N)`. -/
theorem wassersteinEDist_empirical_exp_tail {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {p a t ε : ℝ} (hp : 1 ≤ p) (hap : p ≤ a) (ht : 0 < t)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂P < ⊤) (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ N ≥ 1,
      (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → E |
          ENNReal.ofReal ε ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmin : min (1 : ℝ) (a / p) = 1 := min_eq_left ((one_le_div hp_pos).2 hap)
  obtain ⟨C₁, hC₁, C₂, hC₂, htail⟩ :=
    wassersteinEDist_empirical_stretched_exp_tail hp (hp_pos.trans_le hap) ht hlight hε
  refine ⟨C₁, hC₁, C₂, hC₂, fun N hN ↦ ?_⟩
  simpa only [hmin, Real.rpow_one] using htail N hN

/-- **Empirical $W_p$ stretched-exponential concentration under `HasLightTail P`.** -/
theorem wassersteinEDist_empirical_stretched_exp_tail_of_hasLightTail {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {p ε : ℝ} (hp : 1 ≤ p) (hlight : HasLightTail P) (hε : 0 < ε) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∀ N ≥ 1,
      (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → E |
          ENNReal.ofReal ε ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ) ^ α)) := by
  obtain ⟨a, ha, t, ht, hlt⟩ := hlight
  obtain ⟨C₁, hC₁, C₂, hC₂, htail⟩ :=
    wassersteinEDist_empirical_stretched_exp_tail hp ha ht hlt hε
  exact ⟨min 1 (a / p),
    ⟨lt_min zero_lt_one (div_pos ha (zero_lt_one.trans_le hp)), min_le_left _ _⟩,
    C₁, hC₁, C₂, hC₂, htail⟩

end EmpiricalWpConcentration

/-! ### 5. Canonical finite-$p$ Wasserstein calibration radius -/

section CalibrationRadius

/-- **Canonical $p$-Wasserstein calibration radius.** Given `p : ℝ`, measure `P` on `E`,
confidence parameter `β : ℝ`, and sample size `N : ℕ`, `wassersteinCalibrationRadius p P β N`
adds `1 / (N + 1)` to the infimum of thresholds `ε > 0` whose strict empirical `W_p` upper tail
is at most `β / 2`. -/
def wassersteinCalibrationRadius {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p : ℝ) (P : Measure E) (β : ℝ) (N : ℕ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ (Measure.pi fun _ : Fin N ↦ P)
    {d : Fin N → E | ENNReal.ofReal ε <
      TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
      ENNReal.ofReal (β / 2)} + 1 / ((N : ℝ) + 1)

/-- Definitional equation for `MeasureTheory.wassersteinCalibrationRadius`. -/
theorem wassersteinCalibrationRadius_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p : ℝ) (P : Measure E) (β : ℝ) (N : ℕ) :
    wassersteinCalibrationRadius p P β N =
      sInf {ε : ℝ | 0 < ε ∧ (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → E | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
          ENNReal.ofReal (β / 2)} + 1 / ((N : ℝ) + 1) := rfl

private abbrev wpCalSet {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p : ℝ) (P : Measure E) (β : ℝ) (N : ℕ) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ (Measure.pi fun _ : Fin N ↦ P)
    {d : Fin N → E | ENNReal.ofReal ε <
      TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
      ENNReal.ofReal (β / 2)}

/-- `MeasureTheory.wassersteinCalibrationRadius` is unconditionally strictly positive. -/
theorem wassersteinCalibrationRadius_pos {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p : ℝ) (P : Measure E) (β : ℝ) (N : ℕ) : 0 < wassersteinCalibrationRadius p P β N := by
  rw [wassersteinCalibrationRadius_def]
  have hsInf : 0 ≤ sInf (wpCalSet p P β N) := Real.sInf_nonneg fun _ hε ↦ hε.1.le
  have hterm : 0 < 1 / ((N : ℝ) + 1) := by positivity
  linarith

private lemma bddBelow_wpCalSet {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p : ℝ) (P : Measure E) (β : ℝ) (N : ℕ) : BddBelow (wpCalSet p P β N) :=
  ⟨0, fun _ hε ↦ hε.1.le⟩

private lemma norm_sub_rpow_le_two_rpow {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    (u v : E) : ‖u - v‖ ^ p ≤ (2 : ℝ) ^ p * (‖u‖ ^ p + ‖v‖ ^ p) := by
  have h1 : ‖u - v‖ ≤ 2 * max ‖u‖ ‖v‖ := by
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ ≤ max ‖u‖ ‖v‖ + max ‖u‖ ‖v‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖u‖ ‖v‖ := (two_mul _).symm
  have h2 : (max ‖u‖ ‖v‖) ^ p ≤ ‖u‖ ^ p + ‖v‖ ^ p := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg u) p)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg v) p)
  calc ‖u - v‖ ^ p ≤ (2 * max ‖u‖ ‖v‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
    _ = (2 : ℝ) ^ p * (max ‖u‖ ‖v‖) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg u))
    _ ≤ (2 : ℝ) ^ p * (‖u‖ ^ p + ‖v‖ ^ p) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma nonempty_wpCalSet_of_hasLightTail {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {p β : ℝ} (hp : 1 ≤ p) (hlight : HasLightTail P) (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) : (wpCalSet p P β N).Nonempty := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmom_lt : ∫⁻ u, ENNReal.ofReal (‖u‖ ^ p) ∂P < ⊤ :=
    hlight.lintegral_norm_rpow_lt_top hp_pos.le
  let Mp : ℝ := (∫⁻ u, ENNReal.ofReal (‖u‖ ^ p) ∂P).toReal
  have hMp_nn : 0 ≤ Mp := ENNReal.toReal_nonneg
  have hMp_eq : ENNReal.ofReal Mp = ∫⁻ u, ENNReal.ofReal (‖u‖ ^ p) ∂P :=
    ENNReal.ofReal_toReal hmom_lt.ne
  let ε : ℝ := ((2 : ℝ) ^ p * (2 * Mp + 1) / (β / 2)) ^ (1 / p)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεp : ε ^ p = (2 : ℝ) ^ p * (2 * Mp + 1) / (β / 2) := by
    dsimp only [ε]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]
  refine ⟨ε, hε_pos, ?_⟩
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let F : (Fin N → E) → ℝ≥0∞ := fun d ↦
    ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal Mp +
      ENNReal.ofReal (N : ℝ)⁻¹ * ∑ k : Fin N, ENNReal.ofReal (‖d k‖ ^ p))
  have hF_meas : Measurable F :=
    measurable_const.mul (measurable_const.add (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ENNReal.measurable_ofReal.comp
          ((measurable_norm.pow_const p).comp (measurable_pi_apply k)))))
  have hW_le_F : ∀ d : Fin N → E,
      TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d) ^ p ≤ F d := fun d ↦ by
    have := isProbabilityMeasure_uniformProbMeasure d
    have hprod := TauCeti.wassersteinEDist_rpow_le_lintegral (X := E) measurable_edist
      (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top
      (TauCeti.isCoupling_prod P (uniformProbMeasure d))
    rw [ENNReal.toReal_ofReal hp_pos.le] at hprod
    refine hprod.trans ?_
    have hpt : ∀ z : E × E, edist z.1 z.2 ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (‖z.1‖ ^ p) + ENNReal.ofReal (‖z.2‖ ^ p)) :=
      fun z ↦ by
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) p)
            (Real.rpow_nonneg (norm_nonneg _) p),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_rpow_le_two_rpow hp_pos z.1 z.2)
    have hm1 : Measurable fun z : E × E ↦ ENNReal.ofReal (‖z.1‖ ^ p) :=
      ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const p).comp measurable_fst)
    have hm2 : Measurable fun z : E × E ↦ ENNReal.ofReal (‖z.2‖ ^ p) :=
      ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const p).comp measurable_snd)
    calc ∫⁻ z, edist z.1 z.2 ^ p ∂(P.prod (uniformProbMeasure d))
        ≤ ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (‖z.1‖ ^ p) + ENNReal.ofReal (‖z.2‖ ^ p))
            ∂(P.prod (uniformProbMeasure d)) := lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ p) ∂(P.prod (uniformProbMeasure d)) +
              ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ p) ∂(P.prod (uniformProbMeasure d))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
      _ = F d := by
          dsimp only [F]; congr 1; congr 1
          · rw [MeasureTheory.lintegral_prod _ hm1.aemeasurable]
            simp [hMp_eq]
          · rw [MeasureTheory.lintegral_prod _ hm2.aemeasurable]
            simp only [lintegral_const, measure_univ, mul_one]
            rw [uniformProbMeasure_def, lintegral_finiteProbMeasure, Fintype.card_fin,
              ← Finset.mul_sum]
  have hsub : {d : Fin N → E | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ⊆
      {d : Fin N → E | ENNReal.ofReal (ε ^ p) ≤ F d} := fun d hd ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg hε_pos.le hp_pos.le]
    exact (ENNReal.rpow_le_rpow hd.le hp_pos.le).trans (hW_le_F d)
  have hlint_F : ∫⁻ d, F d ∂μN = ENNReal.ofReal ((2 : ℝ) ^ p * (2 * Mp)) := by
    dsimp only [F]
    have hmk : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        Measurable fun d : Fin N → E ↦ ENNReal.ofReal (‖d k‖ ^ p) := fun k _ ↦
      ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const p).comp (measurable_pi_apply k))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum Finset.univ hmk]
    have hcoord : ∀ k : Fin N, ∫⁻ d, ENNReal.ofReal (‖d k‖ ^ p) ∂μN = ENNReal.ofReal Mp :=
      fun k ↦ by
      have hg : Measurable fun u : E ↦ ENNReal.ofReal (‖u‖ ^ p) :=
        ENNReal.measurable_ofReal.comp (measurable_norm.pow_const p)
      exact ((MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) k).lintegral_comp hg).trans
        hMp_eq.symm
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hN_real.le),
      inv_mul_cancel₀ hN_real.ne', ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_add hMp_nn hMp_nn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hmark : ENNReal.ofReal (ε ^ p) *
      μN {d : Fin N → E | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * (2 * Mp)) := by
    rw [← hlint_F]
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (mul_meas_ge_le_lintegral₀ hF_meas.aemeasurable (ENNReal.ofReal (ε ^ p)))
  have hdiv : μN {d : Fin N → E | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * (2 * Mp)) / ENNReal.ofReal (ε ^ p) :=
    (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hε_pos p)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
  refine hdiv.trans ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hε_pos p)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hεp, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2p : 0 < (2 : ℝ) ^ p := by positivity
  nlinarith

/-- **Finite-sample coverage of `wassersteinCalibrationRadius` under `HasLightTail`.** For every
`1 ≤ p`, light-tailed probability measure `P`, `0 < N`, and `0 < β < 1`,
`P^⊗N {d | W_p(P, uniformProbMeasure d) ≤ ofReal (wassersteinCalibrationRadius p P β N)} ≥
  ofReal (1 - β)`. -/
theorem measure_wassersteinEDist_le_wassersteinCalibrationRadius {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p) (hlight : HasLightTail P) {N : ℕ} (hN : 0 < N)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ENNReal.ofReal (1 - β) ≤ (Measure.pi fun _ : Fin N ↦ P)
      {d : Fin N → E |
        TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d) ≤
          ENNReal.ofReal (wassersteinCalibrationRadius p P β N)} := by
  have hne := nonempty_wpCalSet_of_hasLightTail hp hlight hβ₀ hN
  have hcush : 0 < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨ε₀, hε₀_mem, hε₀_lt⟩ := exists_lt_of_csInf_lt hne
    (show sInf (wpCalSet p P β N) < wassersteinCalibrationRadius p P β N by
      rw [wassersteinCalibrationRadius_def]; linarith)
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let G_ev : Set (Fin N → E) :=
    {d | TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d) ≤
      ENNReal.ofReal (wassersteinCalibrationRadius p P β N)}
  have hcompl_sub : G_evᶜ ⊆
      {d : Fin N → E | ENNReal.ofReal ε₀ <
        TauCeti.wassersteinEDist (ENNReal.ofReal p) P (uniformProbMeasure d)} :=
    fun _ hd ↦ (ENNReal.ofReal_le_ofReal hε₀_lt.le).trans_lt (not_le.1 hd)
  have hcompl_le : μN G_evᶜ ≤ ENNReal.ofReal β :=
    (measure_mono hcompl_sub).trans (hε₀_mem.2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have huniv : (1 : ℝ≥0∞) ≤ μN G_ev + μN G_evᶜ := by
    rw [← measure_univ (μ := μN), ← union_compl_self G_ev]; exact measure_union_le G_ev G_evᶜ
  have hsum_one : ENNReal.ofReal (1 - β) + ENNReal.ofReal β = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hβ₀.le, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
    (hsum_one.trans_le (huniv.trans (add_le_add le_rfl hcompl_le)))

/-- **Vanishing of `wassersteinCalibrationRadius` as $N \to \infty$.** Under `HasLightTail P` on a
proper Borel normed space `E`, `wassersteinCalibrationRadius p P β N → 0` as `N → ∞` for every
`1 ≤ p` and `0 < β`. -/
theorem tendsto_wassersteinCalibrationRadius_zero {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 1 ≤ p) (hlight : HasLightTail P) {β : ℝ} (hβ : 0 < β) :
    Tendsto (wassersteinCalibrationRadius p P β) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨α, hα, C₁, _, C₂, hC₂, htail⟩ :=
    wassersteinEDist_empirical_stretched_exp_tail_of_hasLightTail hp hlight (ε := δ / 3)
      (by positivity)
  have hexp_lim : Tendsto (fun N : ℕ ↦ C₁ * Real.exp (-C₂ * (N : ℝ) ^ α)) atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα.1).comp tendsto_natCast_atTop_atTop
    have hbot : Tendsto (fun N : ℕ ↦ -C₂ * (N : ℝ) ^ α) atTop atBot := by
      simp_rw [neg_mul]
      exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hC₂ hpow_top)
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hexp_lim.eventually (ge_mem_nhds (half_pos hβ)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN1 : N ≥ 1 := (le_max_right _ _).trans hN
  have hN_N1 : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hN
  have hN_N2 : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hN
  have hsInf_le : sInf (wpCalSet p P β N) ≤ δ / 3 :=
    csInf_le (bddBelow_wpCalSet p P β N) ⟨by positivity,
      (measure_mono fun _ hd ↦ mem_ofPred.2 (le_of_lt (mem_ofPred.1 hd))).trans
        ((htail N hN1).trans (ENNReal.ofReal_le_ofReal (hN₁ N hN_N1)))⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (wassersteinCalibrationRadius_pos p P β N).le,
    wassersteinCalibrationRadius_def]
  linarith [hN₂ N hN_N2]

end CalibrationRadius

/-! ### 6. Sharpness counterexamples and non-vacuity witnesses -/

section SharpnessAndWitnesses

/-- Standard exponential distribution `Exp(1)` on `[0, ∞) ⊆ ℝ` with density `x ↦ exp (-x)`. -/
def expOneMeasure : Measure ℝ :=
  (volume.restrict (Set.Ici (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x)))

/-- Definitional equation for `MeasureTheory.expOneMeasure`. -/
theorem expOneMeasure_def :
    expOneMeasure =
      (volume.restrict (Set.Ici (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x))) :=
  rfl

private lemma expOneMeasure_Ici (R : ℝ) (hR : 0 ≤ R) :
    expOneMeasure (Set.Ici R) = ENNReal.ofReal (Real.exp (-R)) := by
  have hsub : Set.Ici R ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.2 hR
  rw [expOneMeasure_def, withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_self_of_subset_left hsub,
    ← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi R)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_Ioi R]

/-- `MeasureTheory.expOneMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_expOneMeasure : IsProbabilityMeasure expOneMeasure := by
  refine ⟨?_⟩
  rw [expOneMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- `MeasureTheory.expOneMeasure` satisfies `HasLightTail` with exponent `a = 1` and `t = 1 / 2`. -/
theorem hasLightTail_expOneMeasure : HasLightTail expOneMeasure := by
  refine ⟨1, one_pos, 1 / 2, by norm_num, ?_⟩
  have hf : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)
  have hg : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ (1 : ℝ))) := by
    simp only [Real.rpow_one]
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_norm.const_mul _))
  rw [expOneMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hf hg,
    ← restrict_Ioi_eq_restrict_Ici]
  simp only [Pi.mul_apply]
  have hcongr : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-x)) *
        ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ (1 : ℝ))) ∂volume =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * x)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Real.rpow_one,
      Real.norm_of_nonneg (Set.mem_Ioi.1 hx).le]
    congr 2; ring
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

/-- **Sharpness counterexample for $a < p$: `Exp(1)` refutes pure exponential $W_2$ decay.**
Although `expOneMeasure` satisfies `HasLightTail` (`a = 1, t = 1 / 2`), its empirical
$2$-Wasserstein deviation probability at scale `ε = 1` is bounded below by
`exp (-(1 + M₂) * √N)`, refuting any pure exponential bound `C₁ * exp (-C₂ * N)`. -/
theorem not_exp_tail_wassersteinEDist_two_expOneMeasure :
    HasLightTail expOneMeasure ∧
      ¬ ∃ C₁ > 0, ∃ C₂ > 0, ∀ N ≥ 1,
        (Measure.pi fun _ : Fin N ↦ expOneMeasure)
          {d : Fin N → ℝ |
            ENNReal.ofReal 1 ≤
              TauCeti.wassersteinEDist (ENNReal.ofReal 2) expOneMeasure (uniformProbMeasure d)} ≤
          ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ))) := by
  refine ⟨hasLightTail_expOneMeasure, ?_⟩
  rintro ⟨C₁, hC₁, C₂, hC₂, hbound⟩
  have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hmom2 : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂expOneMeasure < ⊤ :=
    hasLightTail_expOneMeasure.lintegral_norm_rpow_lt_top zero_le_two
  let M₂ : ℝ := Real.sqrt ((∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂expOneMeasure).toReal) + 1
  have hM₂_pos : 0 < M₂ := by dsimp only [M₂]; positivity
  have hed0 : Measurable fun x : ℝ ↦ edist (0 : ℝ) x :=
    measurable_edist.comp (measurable_const.prodMk measurable_id)
  have hW_dirac_P : TauCeti.wassersteinEDist 2 (Measure.dirac (0 : ℝ)) expOneMeasure ≤
      ENNReal.ofReal M₂ := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 2,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hed0.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self, edist_dist, Real.dist_eq, zero_sub, abs_neg]
    have hlint : ∫⁻ x, ENNReal.ofReal |x| ^ (2 : ℝ) ∂expOneMeasure =
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂expOneMeasure :=
      lintegral_congr fun x ↦ by
        rw [Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) zero_le_two]
    rw [hlint, ← ENNReal.ofReal_toReal hmom2.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow]; dsimp only [M₂]; linarith
  have hdecay : ∀ N : ℕ, 1 ≤ N →
      Real.exp (-(1 + M₂) * Real.sqrt (N : ℝ)) ≤ C₁ * Real.exp (-C₂ * (N : ℝ)) := by
    intro N hN
    have hN_pos : 0 < N := Nat.lt_of_lt_of_le zero_lt_one hN
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    let i₀ : Fin N := ⟨0, hN_pos⟩
    have : Nonempty (Fin N) := ⟨i₀⟩
    let R : ℝ := (1 + M₂) * Real.sqrt (N : ℝ)
    have hR_nn : 0 ≤ R := by positivity
    have hsub : (Function.eval i₀) ⁻¹' Set.Ici R ⊆
        {d : Fin N → ℝ | ENNReal.ofReal 1 ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal 2) expOneMeasure (uniformProbMeasure d)} := by
      intro d hd
      have := isProbabilityMeasure_uniformProbMeasure d
      have hd0 : R ≤ d i₀ := hd
      have hW_dirac_emp : ENNReal.ofReal (1 + M₂) ≤
          TauCeti.wassersteinEDist 2 (Measure.dirac (0 : ℝ)) (uniformProbMeasure d) := by
        rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 2,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hed0.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, eNorm_eq_self, edist_dist, Real.dist_eq, zero_sub, abs_neg,
          uniformProbMeasure_def, lintegral_finiteProbMeasure, Fintype.card_fin]
        rw [← ENNReal.rpow_le_rpow_iff zero_lt_two, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k : Fin N ↦ ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal |d k| ^ (2 : ℝ))
          (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hN_real.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (1 + M₂) ^ (2 : ℝ) = (N : ℝ)⁻¹ * R ^ (2 : ℝ) := by
          dsimp only [R]
          rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.rpow_two,
            Real.rpow_two, Real.sq_sqrt hN_real.le]; field_simp [hN_real.ne']
        rw [hsq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR_nn (hd0.trans (le_abs_self _)) zero_le_two)
          (inv_nonneg.2 hN_real.le)
      rw [h2_eq]
      have htri := TauCeti.wassersteinEDist_triangle measurable_edist one_le_two
        (Measure.dirac (0 : ℝ)) expOneMeasure (uniformProbMeasure d)
      have hadd := hW_dirac_emp.trans (htri.trans (add_le_add hW_dirac_P le_rfl))
      rw [ENNReal.ofReal_add zero_le_one hM₂_pos.le, add_comm (ENNReal.ofReal M₂)] at hadd
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hadd
    have hmeas_ge : ENNReal.ofReal (Real.exp (-(1 + M₂) * Real.sqrt (N : ℝ))) ≤
        (Measure.pi fun _ : Fin N ↦ expOneMeasure)
          {d : Fin N → ℝ | ENNReal.ofReal 1 ≤
            TauCeti.wassersteinEDist (ENNReal.ofReal 2) expOneMeasure (uniformProbMeasure d)} := by
      have heval := (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ expOneMeasure) i₀)
        |>.measure_preimage (s := Set.Ici R) measurableSet_Ici.nullMeasurableSet
      rw [expOneMeasure_Ici R hR_nn,
        show -R = -(1 + M₂) * Real.sqrt (N : ℝ) by dsimp only [R]; ring] at heval
      exact heval.symm.trans_le (measure_mono hsub)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hmeas_ge.trans (hbound N hN))
  have hlim : Tendsto (fun N : ℕ ↦ C₂ * (N : ℝ) - (1 + M₂) * Real.sqrt (N : ℝ)) atTop atTop := by
    have hrewrite : (fun N : ℕ ↦ C₂ * (N : ℝ) - (1 + M₂) * Real.sqrt (N : ℝ)) =
        fun N : ℕ ↦ Real.sqrt (N : ℝ) * (C₂ * Real.sqrt (N : ℝ) - (1 + M₂)) := by
      ext N; have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg N)
      nlinarith
    rw [hrewrite]
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
        fun N ↦ (Real.sqrt_eq_rpow (N : ℝ)).symm
    exact hsqrt.atTop_mul_atTop₀
      ((Tendsto.const_mul_atTop hC₂ hsqrt).atTop_add tendsto_const_nhds)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((Real.tendsto_exp_atTop.comp hlim).eventually (eventually_gt_atTop C₁))
  let N : ℕ := max N₀ 1
  have hgt : C₁ < Real.exp (C₂ * (N : ℝ) - (1 + M₂) * Real.sqrt (N : ℝ)) :=
    hN₀ N (le_max_left _ _)
  have hle : Real.exp (C₂ * (N : ℝ) - (1 + M₂) * Real.sqrt (N : ℝ)) ≤ C₁ := by
    have h1 := mul_le_mul_of_nonneg_left (hdecay N (le_max_right _ _)) (Real.exp_pos (C₂ * N)).le
    have hlhs : Real.exp (C₂ * (N : ℝ)) * Real.exp (-(1 + M₂) * Real.sqrt (N : ℝ)) =
        Real.exp (C₂ * (N : ℝ) - (1 + M₂) * Real.sqrt (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrhs : Real.exp (C₂ * (N : ℝ)) * (C₁ * Real.exp (-C₂ * (N : ℝ))) = C₁ := by
      rw [mul_left_comm, ← Real.exp_add, show C₂ * (N : ℝ) + -C₂ * (N : ℝ) = 0 by ring,
        Real.exp_zero, mul_one]
    linarith
  linarith

/-- **Heavy-tail separation on $\mathbb{R}$.** The dyadic heavy-tailed probability law
`∑' n, 2⁻¹ ^ (n + 1) • dirac (2 ^ n)` is a probability measure failing `HasLightTail`. -/
theorem exists_heavyTail_probabilityMeasure_not_hasLightTail :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ ¬ HasLightTail P := by
  let P : Measure ℝ :=
    Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ n)
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩; rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  refine ⟨P, hprob, ?_⟩
  rintro ⟨a, ha, t, ht, hlt⟩
  have h1a : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha
  have hdiv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ a) ^ n)
      atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 h1a
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt h1a)
    simpa only [pow_one, ← add_div, div_mul_eq_mul_div, zero_add, zero_mul] using
      (h1.add h2).mul_const (Real.log 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hdiv.eventually (gt_mem_nhds ht))
  have hge : ∀ n ≥ N₀, (1 : ℝ≥0∞) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal (Real.exp (t * ‖((2 : ℝ) ^ n)‖ ^ a)) := by
    intro n hn
    have hlin : (n + 1 : ℝ) * Real.log 2 ≤ t * ((2 : ℝ) ^ a) ^ n :=
      ((div_lt_iff₀ (by positivity)).1 (hN₀ n hn)).le
    have hnorm : ‖((2 : ℝ) ^ n)‖ ^ a = ((2 : ℝ) ^ a) ^ n := by
      rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hexp : (2 : ℝ) ^ (n + 1) ≤ Real.exp (t * ‖((2 : ℝ) ^ n)‖ ^ a) := by
      rw [hnorm, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (n + 1)), Real.log_pow]
      exact Real.exp_le_exp.2 (by simpa using hlin)
    calc (1 : ℝ≥0∞) = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← ENNReal.inv_pow]
          exact (ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).symm
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal (Real.exp (t * ‖((2 : ℝ) ^ n)‖ ^ a)) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp) zero_le
  have hmeas : Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((measurable_norm.pow_const a).const_mul t))
  rw [lintegral_sum_measure] at hlt
  have hfin : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' n : ℕ,
      ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂
        (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ n)) := fun M ↦
    calc (M : ℝ≥0∞) = ∑ _ ∈ Finset.Ico N₀ (N₀ + M), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ n ∈ Finset.Ico N₀ (N₀ + M),
          ∫⁻ u, ENNReal.ofReal (Real.exp (t * ‖u‖ ^ a)) ∂
            (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ n)) :=
        Finset.sum_le_sum fun n hn ↦ by
          rw [lintegral_smul_measure, lintegral_dirac' _ hmeas, smul_eq_mul]
          exact hge n (Finset.mem_Ico.1 hn).1
      _ ≤ _ := sum_le_tsum (Finset.Ico N₀ (N₀ + M))
  exact hlt.ne (eq_top_iff.2 (le_of_tendsto' ENNReal.tendsto_nat_nhds_top hfin))

/-- **Standard Gaussian $p = 2$ non-vacuity witness.** The standard Gaussian `gaussianReal 0 1`
has finite quadratic exponential moment (`a = 2, t = 1 / 4`), hence satisfies pure exponential
empirical `W_2` concentration and has vanishing `wassersteinCalibrationRadius 2`. -/
theorem exists_gaussianReal_empiricalWassersteinConcentration_witness {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) :
    HasLightTail (gaussianReal 0 1) ∧
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ N ≥ 1,
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)
          {d : Fin N → ℝ |
            ENNReal.ofReal ε ≤
              TauCeti.wassersteinEDist (ENNReal.ofReal 2) (gaussianReal 0 1)
                (uniformProbMeasure d)} ≤
          ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ)))) ∧
      Tendsto (wassersteinCalibrationRadius 2 (gaussianReal 0 1) β) atTop (𝓝 0) := by
  have hquad : ∫⁻ u, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℝ))) ∂gaussianReal 0 1 <
      ⊤ := by
    have hg : Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp ((measurable_norm.pow_const 2).const_mul _))
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg]
    have hcongr : ∫⁻ x : ℝ, (gaussianPDF 0 1 *
          fun u : ℝ ↦ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℝ)))) x ∂volume =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * x ^ 2)) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      simp only [Pi.mul_apply]
      rw [gaussianPDF_def, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        ← Real.exp_add]
      congr 3; ring
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨hasLightTail_gaussianReal 0 1,
    wassersteinEDist_empirical_exp_tail one_le_two le_rfl (by norm_num) hquad hε,
    tendsto_wassersteinCalibrationRadius_zero one_le_two (hasLightTail_gaussianReal 0 1) hβ⟩

end SharpnessAndWitnesses

end MeasureTheory

end
