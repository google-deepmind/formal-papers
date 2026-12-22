module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

import PaperLib.Probability.LargeDeviations.InverseContraction
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.LargeDeviations.Contraction

/-!
# Sanov's Large Deviation Theorem in $L^p$-Wasserstein Topology

Wang–Wang–Wu's necessary and sufficient Sanov large deviation theorem for empirical probability
measures of independent and identically distributed sequences on complete separable metric Borel
spaces `(E, d)` equipped with the $L^p$-Wasserstein metric (`1 ≤ p < ∞`) on
`TauCeti.WassersteinSpace p E`.

Following Wang, Wang, and Wu (*Statist. Probab. Lett.* 80 (2010), 505–512), the empirical
measures satisfy a large deviation principle on `TauCeti.WassersteinSpace p E` at speed `(n + 1)⁻¹`
with a good rate function if and only if `μ` has finite `p`-exponential moments at all positive
scales `∀ l > 0, ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂μ < ∞`, in which case the
unique rate function is relative entropy `wassersteinSanovRate μ ν = klDiv ν μ`. Both `p : ℝ≥0∞`
(`[Fact (1 ≤ p)]`, `p ≠ ∞`) and `p : ℝ` (`[Fact (1 ≤ p)]`, via `ENNReal.ofReal p`) interfaces are
provided, together with `gaussianReal 0 1` (`W_1`) and `expMeasure 1` (`W_2`) witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.hasFiniteMoment_empiricalMeasureOfFintype`,
  `ProbabilityTheory.hasFiniteMoment_empiricalMeasure`,
  `ProbabilityTheory.wassersteinEmpiricalMeasureOfFintype`,
  `ProbabilityTheory.wassersteinEmpiricalMeasure`, `ProbabilityTheory.wassersteinSanovRate`
- `ProbabilityTheory.integrable_exp_mul_dist_rpow_iff`,
  `ProbabilityTheory.forall_exp_dist_rpow_lintegral_lt_top_iff`,
  `ProbabilityTheory.forall_integrable_exp_mul_dist_rpow_iff`,
  `ProbabilityTheory.exists_exp_dist_rpow_lintegral_lt_top_iff_forall`
- `ProbabilityTheory.hasFiniteMoment_of_sanovRate_ne_top`,
  `ProbabilityTheory.hasFiniteMoment_ofReal_of_sanovRate_ne_top`,
  `ProbabilityTheory.integral_dist_rpow_le_sanovRate_add_log`
- `ProbabilityTheory.isExponentiallyTight_wassersteinEmpiricalMeasure`,
  `ProbabilityTheory.isExponentiallyTight_wassersteinEmpiricalMeasure_ofReal`,
  `ProbabilityTheory.isGoodRateFunction_wassersteinSanovRate`,
  `ProbabilityTheory.isGoodRateFunction_wassersteinSanovRate_ofReal`,
  `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure`,
  `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure_ofReal`,
  `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure_of_iIndepFun`,
  `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure_ofReal_of_iIndepFun`
- `ProbabilityTheory.eq_wassersteinSanovRate_of_hasLDP`,
  `ProbabilityTheory.exp_dist_rpow_lintegral_lt_top_of_hasLDP`,
  `ProbabilityTheory.exp_dist_rpow_lintegral_lt_top_of_hasLDP_ofReal`,
  `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure_iff`,
  `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure_ofReal_iff`,
  `ProbabilityTheory.exists_isGoodRateFunction_hasLDP_wassersteinEmpiricalMeasure_iff`,
  `ProbabilityTheory.exists_isGoodRateFunction_hasLDP_wassersteinEmpiricalMeasure_ofReal_iff`
- `ProbabilityTheory.exp_dist_one_lintegral_lt_top_gaussianReal`,
  `ProbabilityTheory.isGoodRateFunction_wassersteinSanovRate_one_gaussianReal`,
  `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure_one_gaussianReal`,
  `ProbabilityTheory.hasFiniteMoment_expMeasure_one`,
  `ProbabilityTheory.hasFiniteMoment_two_expMeasure_one`,
  `ProbabilityTheory.exp_dist_sq_lintegral_eq_top_expMeasure_one`,
  `ProbabilityTheory.not_hasLDP_wassersteinEmpiricalMeasure_two_expMeasure_one`

## References

* Wei Liu, Liming Wu, *Large deviations for empirical measures of mean field Gibbs measures*,
  arXiv:1804.02071 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Real-exponent `Fact` bridge and Wasserstein empirical measures -/

namespace WassersteinSanov

/-- Scoped bridge synthesizing `Fact (1 ≤ ENNReal.ofReal p)` from `[Fact (1 ≤ p)]` (`p : ℝ`). -/
scoped instance instFactOneLeENNRealOfReal (p : ℝ) [Fact (1 ≤ p)] :
    Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.2 Fact.out⟩

end WassersteinSanov

open scoped WassersteinSanov

section EmpiricalDefinitions

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Every finite-population empirical probability measure `empiricalMeasureOfFintype x` has finite
`p`-moment for every exponent `p : ℝ≥0∞`, since its support is contained in a closed ball. -/
theorem hasFiniteMoment_empiricalMeasureOfFintype (p : ℝ≥0∞) {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → E) : HasFiniteMoment p (empiricalMeasureOfFintype x : Measure E) := by
  let x₀ : E := x (Classical.arbitrary ι)
  obtain ⟨r, hr⟩ := (Set.finite_range x).isBounded.subset_closedBall x₀
  refine hasFiniteMoment_of_ae_mem_of_isBounded (s := Metric.closedBall x₀ r) x₀
    Metric.isBounded_closedBall ?_
  rw [ae_iff, show {y : E | y ∉ Metric.closedBall x₀ r} = (Metric.closedBall x₀ r)ᶜ from rfl,
    empiricalMeasureOfFintype_apply Metric.isClosed_closedBall.isOpen_compl.measurableSet,
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (not_not.2 (hr (Set.mem_range_self i))) _,
    mul_zero]

/-- Every `(n + 1)`-sample empirical measure `empiricalMeasure x n` has finite `p`-moment. -/
theorem hasFiniteMoment_empiricalMeasure (p : ℝ≥0∞) (x : ℕ → E) (n : ℕ) :
    HasFiniteMoment p (empiricalMeasure x n : Measure E) := by
  have heq : (empiricalMeasure x n : Measure E) =
      (empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) : Measure E) := by
    rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range
      (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (n + 1)).symm
  exact heq ▸ hasFiniteMoment_empiricalMeasureOfFintype p (fun i : Fin (n + 1) ↦ x i)

/-- The empirical measure of a nonempty finite family `x : ι → E` packaged in
`TauCeti.WassersteinSpace p E`. -/
def wassersteinEmpiricalMeasureOfFintype {p : ℝ≥0∞} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → E) : WassersteinSpace p E :=
  WassersteinSpace.mk (empiricalMeasureOfFintype x) (hasFiniteMoment_empiricalMeasureOfFintype p x)

/-- Definitional expansion of `wassersteinEmpiricalMeasureOfFintype`. -/
theorem wassersteinEmpiricalMeasureOfFintype_def {p : ℝ≥0∞} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → E) : wassersteinEmpiricalMeasureOfFintype (p := p) x =
      WassersteinSpace.mk (empiricalMeasureOfFintype x)
        (hasFiniteMoment_empiricalMeasureOfFintype p x) := by
  rw [wassersteinEmpiricalMeasureOfFintype]

@[simp, grind =]
theorem coe_wassersteinEmpiricalMeasureOfFintype {p : ℝ≥0∞} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → E) : (wassersteinEmpiricalMeasureOfFintype (p := p) x : ProbabilityMeasure E) =
      empiricalMeasureOfFintype x := by
  rw [wassersteinEmpiricalMeasureOfFintype, WassersteinSpace.coe_mk]

/-- `wassersteinEmpiricalMeasureOfFintype` is Giry-measurable into `WassersteinSpace p E`. -/
theorem measurable_wassersteinEmpiricalMeasureOfFintype {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    [Nonempty ι] : Measurable (wassersteinEmpiricalMeasureOfFintype (E := E) (p := p) (ι := ι)) :=
  WassersteinSpace.measurable_mk measurable_empiricalMeasureOfFintype
    (hasFiniteMoment_empiricalMeasureOfFintype p)

/-- Pushing forward a law on `ι → E` by `wassersteinEmpiricalMeasureOfFintype` and projecting to
`ProbabilityMeasure E` recovers the pushforward by `empiricalMeasureOfFintype`. -/
theorem map_toProbabilityMeasure_wassersteinEmpiricalMeasureOfFintype {p : ℝ≥0∞} {ι : Type*}
    [Fintype ι] [Nonempty ι] (m : Measure (ι → E)) :
    (m.map (wassersteinEmpiricalMeasureOfFintype (p := p))).map
        WassersteinSpace.toProbabilityMeasure = m.map empiricalMeasureOfFintype := by
  rw [Measure.map_map WassersteinSpace.measurable_toProbabilityMeasure
    measurable_wassersteinEmpiricalMeasureOfFintype]
  exact congrArg (fun f ↦ m.map f) (funext fun x ↦ coe_wassersteinEmpiricalMeasureOfFintype x)

/-- The `(n + 1)`-sample empirical measure of `x : ℕ → E` in `TauCeti.WassersteinSpace p E`. -/
def wassersteinEmpiricalMeasure {p : ℝ≥0∞} (x : ℕ → E) (n : ℕ) : WassersteinSpace p E :=
  wassersteinEmpiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i)

/-- Definitional expansion of `wassersteinEmpiricalMeasure`. -/
theorem wassersteinEmpiricalMeasure_def {p : ℝ≥0∞} (x : ℕ → E) (n : ℕ) :
    wassersteinEmpiricalMeasure (p := p) x n =
      wassersteinEmpiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  rw [wassersteinEmpiricalMeasure]

@[simp, grind =]
theorem coe_wassersteinEmpiricalMeasure {p : ℝ≥0∞} (x : ℕ → E) (n : ℕ) :
    (wassersteinEmpiricalMeasure (p := p) x n : ProbabilityMeasure E) = empiricalMeasure x n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinEmpiricalMeasure_def, coe_wassersteinEmpiricalMeasureOfFintype,
    empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (n + 1)

/-- For measurable `X : ℕ → Ω → E`, `ω ↦ wassersteinEmpiricalMeasure (fun k ↦ X k ω) n` is
measurable. -/
theorem measurable_wassersteinEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] {p : ℝ≥0∞}
    {X : ℕ → Ω → E} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable fun ω ↦ wassersteinEmpiricalMeasure (p := p) (fun k ↦ X k ω) n :=
  (show (fun ω ↦ wassersteinEmpiricalMeasure (p := p) (fun k ↦ X k ω) n) =
      wassersteinEmpiricalMeasureOfFintype (p := p) ∘ fun ω (i : Fin (n + 1)) ↦ X i ω from
    funext fun ω ↦ wassersteinEmpiricalMeasure_def (fun k ↦ X k ω) n) ▸
    measurable_wassersteinEmpiricalMeasureOfFintype.comp
      (measurable_pi_iff.2 fun i : Fin (n + 1) ↦ hX i)

end PseudoMetric

section SanovRate

variable {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] {p : ℝ≥0∞}

/-- The Wasserstein Sanov rate functional `ν ↦ sanovRate μ (ν : ProbabilityMeasure E)` on
`TauCeti.WassersteinSpace p E`, equal to `klDiv (ν : Measure E) (μ : Measure E)`. -/
def wassersteinSanovRate (μ : ProbabilityMeasure E) (ν : WassersteinSpace p E) : ℝ≥0∞ :=
  sanovRate μ (ν : ProbabilityMeasure E)

/-- Definitional expansion of `wassersteinSanovRate`. -/
theorem wassersteinSanovRate_def (μ : ProbabilityMeasure E) : wassersteinSanovRate (p := p) μ =
    fun ν : WassersteinSpace p E ↦ sanovRate μ (ν : ProbabilityMeasure E) := by
  ext ν; rw [wassersteinSanovRate]

@[simp, grind =]
theorem wassersteinSanovRate_apply (μ : ProbabilityMeasure E) (ν : WassersteinSpace p E) :
    wassersteinSanovRate μ ν = sanovRate μ (ν : ProbabilityMeasure E) := by
  rw [wassersteinSanovRate]

/-- Explicit relative-entropy expansion of `wassersteinSanovRate`. -/
theorem wassersteinSanovRate_eq_klDiv (μ : ProbabilityMeasure E) (ν : WassersteinSpace p E) :
    wassersteinSanovRate μ ν = klDiv ((ν : ProbabilityMeasure E) : Measure E) (μ : Measure E) := by
  rw [wassersteinSanovRate_apply, sanovRate_def]

/-- Composition form `wassersteinSanovRate μ = sanovRate μ ∘ toProbabilityMeasure`. -/
theorem wassersteinSanovRate_eq_comp (μ : ProbabilityMeasure E) :
    wassersteinSanovRate (p := p) μ = sanovRate μ ∘ WassersteinSpace.toProbabilityMeasure := by
  ext ν; rw [wassersteinSanovRate_apply, Function.comp_apply]

end SanovRate

end EmpiricalDefinitions

/-! ### 2. Shared private helpers -/

section Helpers

private lemma speed_tendsto_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]; simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma speed_pos (n : ℕ) : (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ := inv_pos.2 (by positivity)

private lemma speed_nonneg_ereal (n : ℕ) :
    (0 : EReal) ≤ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
  EReal.coe_nonneg.2 (((n + 1 : ℝ≥0))⁻¹).coe_nonneg

private lemma speed_coe_ereal (n : ℕ) :
    (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = ((((n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
  push_cast; rfl

private lemma speed_mul_log_ofReal_exp_le (n : ℕ) (r : ℝ) :
    (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * r)))) ≤ ((-r : ℝ) : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, speed_coe_ereal, ← EReal.coe_mul,
    EReal.coe_le_coe_iff]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

private lemma tsum_inv_two_pow_succ_ennreal : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]; norm_num [ENNReal.inv_two_add_inv_two]]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma prod_ofReal_exp_eq_ofReal_exp_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, ENNReal.ofReal (Real.exp (f i))) = ENNReal.ofReal (Real.exp (∑ i : ι, f i)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]

private lemma ofReal_exp_neg_mul_cancel (x : ℝ) :
    ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp x) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one]

private lemma map_wassersteinEmpiricalMeasure_eq_map_pi {E Ω : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {p : ℝ≥0∞}
    {P : Measure Ω} {X : ℕ → Ω → E} {μ : ProbabilityMeasure E}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure E) P) (n : ℕ) :
    P.map (fun ω ↦ wassersteinEmpiricalMeasure (p := p) (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := p)) := by
  have h_eq : (fun ω ↦ wassersteinEmpiricalMeasure (p := p) (fun k ↦ X k ω) n) =
      wassersteinEmpiricalMeasureOfFintype (p := p) ∘ fun ω (i : Fin (n + 1)) ↦ X i ω :=
    funext fun ω ↦ wassersteinEmpiricalMeasure_def (fun k ↦ X k ω) n
  have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
    measurable_wassersteinEmpiricalMeasureOfFintype.aemeasurable hpi.aemeasurable, hpi.map_eq]

end Helpers

/-! ### 3. Basepoint independence of all-scale `p`-exponential moments -/

section BasepointIndependence

private lemma dist_rpow_le_two_rpow_mul_add {E : Type*} [PseudoMetricSpace E] {p : ℝ} (hp : 0 ≤ p)
    (x x₀ x₁ : E) : dist x x₁ ^ p ≤ (2 : ℝ) ^ p * (dist x x₀ ^ p + dist x₀ x₁ ^ p) := by
  have htri : dist x x₁ ≤ 2 * max (dist x x₀) (dist x₀ x₁) := (dist_triangle x x₀ x₁).trans
    ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
  have hmax : (max (dist x x₀) (dist x₀ x₁)) ^ p ≤ dist x x₀ ^ p + dist x₀ x₁ ^ p := by
    rcases le_total (dist x x₀) (dist x₀ x₁) with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
  exact (Real.rpow_le_rpow dist_nonneg htri hp).trans
    ((Real.mul_rpow zero_le_two (le_max_of_le_left dist_nonneg)).trans_le
      (mul_le_mul_of_nonneg_left hmax (by positivity)))

/-- On an opens-measurable pseudometric space, Bochner integrability of
`x ↦ Real.exp (l * dist x x₀ ^ p)` (`0 ≤ p`) is equivalent to finiteness of its `lintegral`. -/
theorem integrable_exp_mul_dist_rpow_iff {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) (x₀ : E) (l : ℝ) :
    Integrable (fun x : E ↦ Real.exp (l * dist x x₀ ^ p)) μ ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂μ < ∞ := by
  have hcont : Continuous (fun x : E ↦ Real.exp (l * dist x x₀ ^ p)) := Real.continuous_exp.comp <|
    continuous_const.mul <| (continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hp
  rw [Integrable, and_iff_right hcont.aestronglyMeasurable, HasFiniteIntegral]
  exact eq_iff_iff.1 <| congrArg (· < ∞) <| lintegral_congr fun _ ↦
    Real.eNorm_eq_ofReal (Real.exp_pos _).le

private lemma exp_dist_rpow_lintegral_lt_top_transfer {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) {x₀ x₁ : E}
    (h₀ : ∀ l : ℝ, 0 < l → ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂μ < ∞)
    {l : ℝ} (hl : 0 < l) : ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₁ ^ p)) ∂μ < ∞ := by
  set l' : ℝ := (2 : ℝ) ^ p * l
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (l' * dist x₀ x₁ ^ p))
  have hpt : ∀ x : E, ENNReal.ofReal (Real.exp (l * dist x x₁ ^ p)) ≤
      C * ENNReal.ofReal (Real.exp (l' * dist x x₀ ^ p)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hmul := mul_le_mul_of_nonneg_left (dist_rpow_le_two_rpow_mul_add hp x x₀ x₁) hl.le
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by dsimp only [l']; linarith))
  exact lt_of_le_of_lt ((lintegral_mono hpt).trans_eq
    (lintegral_const_mul' C _ ENNReal.ofReal_ne_top))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h₀ l' (by positivity)))

/-- **Basepoint independence of all-scale `p`-exponential moments (`0 ≤ p`).** -/
theorem forall_exp_dist_rpow_lintegral_lt_top_iff {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) (x₀ x₁ : E) :
    (∀ l : ℝ, 0 < l → ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂μ < ∞) ↔
      (∀ l : ℝ, 0 < l → ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₁ ^ p)) ∂μ < ∞) :=
  ⟨fun h _ hl ↦ exp_dist_rpow_lintegral_lt_top_transfer hp h hl,
    fun h _ hl ↦ exp_dist_rpow_lintegral_lt_top_transfer hp h hl⟩

/-- **Basepoint independence of all-scale `p`-exponential Bochner integrability (`0 ≤ p`).** -/
theorem forall_integrable_exp_mul_dist_rpow_iff {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) (x₀ x₁ : E) :
    (∀ l : ℝ, 0 < l → Integrable (fun x : E ↦ Real.exp (l * dist x x₀ ^ p)) μ) ↔
      (∀ l : ℝ, 0 < l → Integrable (fun x : E ↦ Real.exp (l * dist x x₁ ^ p)) μ) := by
  simp_rw [integrable_exp_mul_dist_rpow_iff hp]
  exact forall_exp_dist_rpow_lintegral_lt_top_iff hp x₀ x₁

/-- For any probability measure `μ` and `0 ≤ p`, the all-scale `p`-exponential moment condition
holds at some basepoint if and only if it holds at every basepoint. -/
theorem exists_exp_dist_rpow_lintegral_lt_top_iff_forall {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (μ : ProbabilityMeasure E) {p : ℝ} (hp : 0 ≤ p) :
    (∃ x₀ : E, ∀ l : ℝ, 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞) ↔
      ∀ (x₀ : E) (l : ℝ), 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞ :=
  ⟨fun ⟨x₀, hx₀⟩ x₁ l hl ↦ (forall_exp_dist_rpow_lintegral_lt_top_iff hp x₀ x₁).1 hx₀ l hl,
    fun h ↦ let ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure E); ⟨x₀, h x₀⟩⟩

end BasepointIndependence

/-! ### 4. Sufficiency and exponential tightness in `W_p` -/

section Sufficiency

private lemma lintegral_edist_rpow_le_of_sanovRate_ne_top {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ ν : ProbabilityMeasure E} {q : ℝ} (hq : 0 ≤ q)
    {x₀ : E} (hμ : ∫⁻ x, ENNReal.ofReal (Real.exp (1 * dist x x₀ ^ q)) ∂(μ : Measure E) < ∞)
    (hν : sanovRate μ ν ≠ ∞) : ∫⁻ x, edist x₀ x ^ q ∂(ν : Measure E) ≤
      ENNReal.ofReal ((sanovRate μ ν).toReal +
        Real.log (∫ x, Real.exp (dist x x₀ ^ q) ∂(μ : Measure E))) := by
  have hexp_int : Integrable (fun x : E ↦ Real.exp (dist x x₀ ^ q)) (μ : Measure E) := by
    simpa only [one_mul] using (integrable_exp_mul_dist_rpow_iff hq x₀ 1).2 hμ
  set C : ℝ := (sanovRate μ ν).toReal + Real.log (∫ x, Real.exp (dist x x₀ ^ q) ∂(μ : Measure E))
  let f : ℕ → E → ℝ := fun M x ↦ min (dist x x₀ ^ q) (M : ℝ)
  have hf_cont : ∀ M : ℕ, Continuous (f M) := fun M ↦
    ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hq).min continuous_const
  have hf_nn : ∀ (M : ℕ) (x : E), 0 ≤ f M x := fun M _ ↦ le_min (by positivity) (Nat.cast_nonneg M)
  have hM_bound : ∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (f M x) ∂(ν : Measure E) ≤ ENNReal.ofReal C :=
    fun M ↦ by
      have hf_int : Integrable (f M) (ν : Measure E) := .of_bound (hf_cont M).aestronglyMeasurable M
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn M x)]; exact min_le_right _ _)
      have hef_int : Integrable (fun x ↦ Real.exp (f M x)) (μ : Measure E) :=
        .of_bound (Real.continuous_exp.comp (hf_cont M)).aestronglyMeasurable (Real.exp M)
          (ae_of_all _ fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.2 (min_le_right _ _))
      have hdv := ofReal_integral_sub_log_integral_exp_le_klDiv
        (μ := (ν : Measure E)) (ν := (μ : Measure E)) hf_int hef_int
      rw [← sanovRate_def] at hdv
      have hdv_real := (ENNReal.ofReal_le_iff_le_toReal hν).1 hdv
      have hlog_le := Real.log_le_log (integral_exp_pos hef_int)
        (integral_mono hef_int hexp_int fun _ ↦ Real.exp_le_exp.2 (min_le_left _ _))
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ (hf_nn M))]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)
  have hiSup : ∀ x : E, (⨆ M : ℕ, ENNReal.ofReal (f M x)) = edist x₀ x ^ q := fun x ↦ by
    rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq]
    refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (dist x x₀ ^ q)
    exact le_iSup_of_le M (by simp [f, min_eq_left hM])
  calc ∫⁻ x, edist x₀ x ^ q ∂(ν : Measure E)
      = ∫⁻ x, (⨆ M : ℕ, ENNReal.ofReal (f M x)) ∂(ν : Measure E) :=
        lintegral_congr fun x ↦ (hiSup x).symm
    _ = ⨆ M : ℕ, ∫⁻ x, ENNReal.ofReal (f M x) ∂(ν : Measure E) :=
        lintegral_iSup (fun M ↦ ENNReal.measurable_ofReal.comp (hf_cont M).measurable)
          (fun _ _ hab _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hab)))
    _ ≤ ENNReal.ofReal C := iSup_le hM_bound

/-- **Finite `p`-moment of finite-entropy measures (`0 < p < ∞`).** -/
theorem hasFiniteMoment_of_sanovRate_ne_top {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {μ ν : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞)
    (hν : sanovRate μ ν ≠ ∞) : HasFiniteMoment p (ν : Measure E) :=
  let ⟨x₀, hx₀⟩ := hexp
  (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ (ν : Measure E)).2
    ((lintegral_edist_rpow_le_of_sanovRate_ne_top ENNReal.toReal_nonneg
      (hx₀ 1 zero_lt_one) hν).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Finite `p`-moment of finite-entropy measures (real-exponent form, `0 < p`).** -/
theorem hasFiniteMoment_ofReal_of_sanovRate_ne_top {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {p : ℝ} (hp : 0 < p) {μ ν : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞)
    (hν : sanovRate μ ν ≠ ∞) : HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E) :=
  hasFiniteMoment_of_sanovRate_ne_top (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (by simpa only [ENNReal.toReal_ofReal hp.le] using hexp) hν

/-- **Donsker–Varadhan `p`-moment entropy bound (`0 < p`).** -/
theorem integral_dist_rpow_le_sanovRate_add_log {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp : 0 < p) {μ ν : ProbabilityMeasure E} {x₀ : E}
    (hμ : Integrable (fun x : E ↦ Real.exp (dist x x₀ ^ p)) (μ : Measure E))
    (hν : sanovRate μ ν ≠ ∞) : ∫ x, dist x x₀ ^ p ∂(ν : Measure E) ≤
      (sanovRate μ ν).toReal + Real.log (∫ x, Real.exp (dist x x₀ ^ p) ∂(μ : Measure E)) := by
  have hμ_lint := (integrable_exp_mul_dist_rpow_iff hp.le x₀ 1).1 (by simpa only [one_mul] using hμ)
  have hbound := lintegral_edist_rpow_le_of_sanovRate_ne_top hp.le hμ_lint hν
  have hfin : HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E) :=
    (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top x₀ (ν : Measure E)).2 <| by
        rw [ENNReal.toReal_ofReal hp.le]; exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  let νW : WassersteinSpace (ENNReal.ofReal p) E := WassersteinSpace.mk ν hfin
  have hcoe : ((νW : ProbabilityMeasure E) : Measure E) = (ν : Measure E) :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ν hfin)
  have hint : Integrable (fun x : E ↦ dist x x₀ ^ p) (ν : Measure E) := by
    simpa only [ENNReal.toReal_ofReal hp.le, hcoe] using
      WassersteinSpace.integrable_dist_rpow νW x₀
  have heq : ENNReal.ofReal (∫ x, dist x x₀ ^ p ∂(ν : Measure E)) =
      ∫⁻ x, edist x₀ x ^ p ∂(ν : Measure E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    exact lintegral_congr fun _ ↦ by
      rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  rw [← heq] at hbound
  have hZ_ge : 1 ≤ ∫ x, Real.exp (dist x x₀ ^ p) ∂(μ : Measure E) := by
    simpa using integral_mono (integrable_const (1 : ℝ)) hμ fun _ ↦ Real.one_le_exp (by positivity)
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hZ_ge))).1 hbound

private lemma exists_radius_lintegral_exp_indicator_le_two {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : ProbabilityMeasure E} {q : ℝ} (hq : 0 ≤ q)
    {x₀ : E} {l : ℝ} (hl : 0 < l)
    (hμ : ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ q)) ∂(μ : Measure E) < ∞) :
    ∃ R : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp
      (l * {y : E | R ≤ nnDist x₀ y}.indicator (fun y ↦ dist y x₀ ^ q) x))
      ∂(μ : Measure E) ≤ 2 := by
  have hdom := (integrable_exp_mul_dist_rpow_iff hq x₀ l).2 hμ
  let g : ℕ → E → ℝ := fun k x ↦
    Real.exp (l * {y : E | (k : ℝ≥0) ≤ nnDist x₀ y}.indicator (fun y ↦ dist y x₀ ^ q) x)
  have hA : ∀ k : ℕ, MeasurableSet {y : E | (k : ℝ≥0) ≤ nnDist x₀ y} := fun _ ↦
    (isClosed_le continuous_const (continuous_const.nnDist continuous_id)).measurableSet
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ Real.continuous_exp.measurable.comp <|
    measurable_const.mul (((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr hq).measurable.indicator (hA k))
  have hg_bd : ∀ k : ℕ, ∀ᵐ x ∂(μ : Measure E), ‖g k x‖ ≤ Real.exp (l * dist x x₀ ^ q) := fun k ↦
    ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl.le)
      by_cases hx : (k : ℝ≥0) ≤ nnDist x₀ x <;> simp [hx, show 0 ≤ dist x x₀ ^ q by positivity]
  have hg_lim : ∀ᵐ x ∂(μ : Measure E), Tendsto (fun k : ℕ ↦ g k x) atTop (𝓝 1) :=
    ae_of_all _ fun x ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt (nnDist x₀ x)
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun k hk ↦ by
        simp [g, not_le.2 (hK.trans_le (Nat.cast_le.2 hk))])
  have htend := tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (l * dist x x₀ ^ q))
    (fun k ↦ (hg_meas k).aestronglyMeasurable) hdom hg_bd hg_lim
  rw [integral_const, probReal_univ, one_smul] at htend
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds one_lt_two)).exists
  refine ⟨(k : ℝ≥0), ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hdom.mono' (hg_meas k).aestronglyMeasurable (hg_bd k))
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal hk.le).trans_eq (by norm_num)

private lemma pi_empirical_moment_tail_le {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : ProbabilityMeasure E) {q : ℝ} (hq : 0 ≤ q) (x₀ : E) (R : ℝ≥0)
    (ε : ℝ) {l : ℝ} (hl : 0 < l)
    (hμ : ∫⁻ x, ENNReal.ofReal (Real.exp
      (l * {y : E | R ≤ nnDist x₀ y}.indicator (fun y ↦ dist y x₀ ^ q) x)) ∂(μ : Measure E) ≤ 2)
    (n : ℕ) : Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure E))
        {x : Fin (n + 1) → E | ENNReal.ofReal ε < ∫⁻ y in {y | R ≤ nnDist x₀ y}, edist x₀ y ^ q
            ∂(empiricalMeasureOfFintype x : Measure E)} ≤
      (2 * ENNReal.ofReal (Real.exp (-(l * ε)))) ^ (n + 1) := by
  let mμ : Measure (Fin (n + 1) → E) := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)
  let A : Set E := {y : E | R ≤ nnDist x₀ y}
  have hA : MeasurableSet A :=
    (isClosed_le continuous_const (continuous_const.nnDist continuous_id)).measurableSet
  let h : E → ℝ := A.indicator fun y ↦ dist y x₀ ^ q
  have hh_meas : Measurable h :=
    (((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hq).measurable).indicator hA
  let g : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (l * h y))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul hh_meas))
  have hG_int : ∫⁻ x, (∏ i : Fin (n + 1), g (x i)) ∂mμ ≤ (2 : ℝ≥0∞) ^ (n + 1) := by
    rw [lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ (μ : Measure E)) fun _ ↦ hgm]
    exact (Finset.prod_le_prod fun _ _ ↦ hμ).trans_eq (by simp)
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * (l * ε)))
  have hsub : {x : Fin (n + 1) → E | ENNReal.ofReal ε <
        ∫⁻ y in A, edist x₀ y ^ q ∂(empiricalMeasureOfFintype x : Measure E)} ⊆
      {x : Fin (n + 1) → E | c ≤ ∏ i : Fin (n + 1), g (x i)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hind_eq : ∀ y : E, A.indicator (fun z ↦ edist x₀ z ^ q) y = ENNReal.ofReal (h y) :=
      fun y ↦ by
        by_cases hy : y ∈ A
        · simp [h, hy, edist_dist, dist_comm x₀ y, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq]
        · simp [h, hy]
    have hlint : ∫⁻ y in A, edist x₀ y ^ q ∂(empiricalMeasureOfFintype x : Measure E) =
        ENNReal.ofReal (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), h (x i)) := by
      rw [← lintegral_indicator hA,
        lintegral_empiricalMeasureOfFintype (f := A.indicator fun z ↦ edist x₀ z ^ q)
          (((continuous_const.edist continuous_id).measurable.pow_const q).indicator hA),
        Fintype.card_fin]
      simp_rw [hind_eq]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _]
      congr 2; norm_cast
    rw [hlint] at hx
    have havg_gt := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1 (bot_le.trans_lt hx))).1 hx
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hsum_ge : (n + 1 : ℝ) * ε ≤ ∑ i : Fin (n + 1), h (x i) := by
      simpa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne'] using
        (mul_lt_mul_of_pos_left havg_gt hn_pos).le
    rw [show (∏ i : Fin (n + 1), g (x i)) =
        ENNReal.ofReal (Real.exp (∑ i : Fin (n + 1), l * h (x i))) from
      prod_ofReal_exp_eq_ofReal_exp_sum fun i ↦ l * h (x i)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [← Finset.mul_sum, show (n + 1 : ℝ) * (l * ε) = l * ((n + 1 : ℝ) * ε) by ring]
    exact mul_le_mul_of_nonneg_left hsum_ge hl.le
  have hmarkov : c * mμ {x | ENNReal.ofReal ε <
        ∫⁻ y in A, edist x₀ y ^ q ∂(empiricalMeasureOfFintype x : Measure E)} ≤
      (2 : ℝ≥0∞) ^ (n + 1) := (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans <|
    (mul_meas_ge_le_lintegral₀ (Finset.measurable_prod _ fun i _ ↦
      hgm.comp (measurable_pi_apply i)).aemeasurable c).trans hG_int
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (l * ε))))
  calc mμ {x | ENNReal.ofReal ε <
          ∫⁻ y in A, edist x₀ y ^ q ∂(empiricalMeasureOfFintype x : Measure E)}
      = d * (c * mμ {x | ENNReal.ofReal ε <
          ∫⁻ y in A, edist x₀ y ^ q ∂(empiricalMeasureOfFintype x : Measure E)}) := by
        rw [← mul_assoc, ofReal_exp_neg_mul_cancel, one_mul]
    _ ≤ d * (2 : ℝ≥0∞) ^ (n + 1) := mul_le_mul_of_nonneg_left hmarkov bot_le
    _ = (2 * ENNReal.ofReal (Real.exp (-(l * ε)))) ^ (n + 1) := by
        rw [mul_comm, mul_pow]; congr 1; dsimp only [d]
        rw [← ENNReal.ofReal_pow
            (Real.exp_pos _).le, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exponential tightness of empirical measures in `W_p` (`1 ≤ p < ∞`).** -/
theorem isExponentiallyTight_wassersteinEmpiricalMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := p))) := by
  let _ : BorelSpace (WassersteinSpace p E) := WassersteinSpace.borelSpace hp
  obtain ⟨x₀, hx₀⟩ := hexp
  set q : ℝ := p.toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  rw [isExponentiallyTight_def]; intro M
  set L : ℝ := (M : ℝ) + 2
  obtain ⟨K₀, hK₀_comp, hK₀_lim⟩ :=
    (isExponentiallyTight_def _ _ _).1 (isExponentiallyTight_empiricalMeasure_polish μ) (M + 2)
  rw [show -(((M + 2 : ℝ≥0) : ℝ) : EReal) = -(L : EReal) by dsimp only [L]; push_cast; rfl]
    at hK₀_lim
  let εSeq : ℕ → ℝ := fun m ↦ ((m + 1 : ℝ))⁻¹
  let lSeq : ℕ → ℝ := fun m ↦ (m + 1 : ℝ) * (L + (m + 2 : ℝ) * Real.log 2)
  have hl_pos : ∀ m : ℕ, 0 < lSeq m := fun _ ↦
    mul_pos (by positivity) (add_pos_of_pos_of_nonneg (by dsimp only [L]; positivity)
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
  choose R hR_int using fun m : ℕ ↦
    exists_radius_lintegral_exp_indicator_le_two hq (hl_pos m) (hx₀ (lSeq m) (hl_pos m))
  let S : Set (WassersteinSpace p E) := {ν | (ν : ProbabilityMeasure E) ∈ K₀ ∧ ∀ m : ℕ,
    ∫⁻ y in {y | R m ≤ nnDist x₀ y}, edist x₀ y ^ q
      ∂((ν : ProbabilityMeasure E) : Measure E) ≤ ENNReal.ofReal (εSeq m)}
  have hS_tight : IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ S} :=
    (isTightMeasureSet_of_isCompact_closure (by simpa only [hK₀_comp.isClosed.closure_eq])).subset
      fun _ ⟨ν, hνS, hEq⟩ ↦ ⟨(ν : ProbabilityMeasure E), hνS.1, hEq⟩
  have hK_comp : IsCompact (closure S) :=
    WassersteinSpace.isCompact_closure_of_isTightMeasureSet_of_exists_setLIntegral_edist_rpow_le
      hp x₀ hS_tight fun ε hε ↦ by
        rcases eq_or_ne ε ∞ with rfl | hε_top
        · exact ⟨0, fun _ _ ↦ le_top⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hε_top)
        refine ⟨R m, fun ν hνS ↦ (hνS.2 m).trans ?_⟩
        rw [← ENNReal.ofReal_toReal hε_top]
        exact ENNReal.ofReal_le_ofReal (by simpa only [εSeq, one_div] using hm.le)
  refine ⟨closure S, hK_comp, ?_⟩
  let lawsW : ℕ → Measure (WassersteinSpace p E) := fun n ↦
    (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
      (wassersteinEmpiricalMeasureOfFintype (p := p))
  let lawsP : ℕ → Measure (ProbabilityMeasure E) := fun n ↦
    (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype
  have hmeas_le : ∀ n : ℕ, lawsW n (closure S)ᶜ ≤
      lawsP n K₀ᶜ + ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * L))) := fun n ↦ by
    rw [Measure.map_apply measurable_wassersteinEmpiricalMeasureOfFintype
        isClosed_closure.isOpen_compl.measurableSet,
      Measure.map_apply measurable_empiricalMeasureOfFintype
        hK₀_comp.isClosed.isOpen_compl.measurableSet]
    let mμ : Measure (Fin (n + 1) → E) := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)
    let Bad : ℕ → Set (Fin (n + 1) → E) := fun m ↦
      {x | ENNReal.ofReal (εSeq m) < ∫⁻ y in {y | R m ≤ nnDist x₀ y}, edist x₀ y ^ q
        ∂(empiricalMeasureOfFintype x : Measure E)}
    have hsub : wassersteinEmpiricalMeasureOfFintype (p := p) ⁻¹' (closure S)ᶜ ⊆
        empiricalMeasureOfFintype ⁻¹' K₀ᶜ ∪ ⋃ m : ℕ, Bad m := fun x hx ↦ by
      have hxS : wassersteinEmpiricalMeasureOfFintype (p := p) x ∉ S :=
        fun hmem ↦ hx (subset_closure hmem)
      simp only [S, Set.mem_ofPred_eq, coe_wassersteinEmpiricalMeasureOfFintype, not_and,
        not_forall, not_le] at hxS
      by_cases hxK₀ : empiricalMeasureOfFintype x ∈ K₀
      · obtain ⟨m, hm⟩ := hxS hxK₀; exact Or.inr (Set.mem_iUnion.2 ⟨m, hm⟩)
      · exact Or.inl hxK₀
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add le_rfl ?_)
    calc mμ (⋃ m : ℕ, Bad m)
        ≤ ∑' m : ℕ, mμ (Bad m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, (ENNReal.ofReal (Real.exp (-L)) ^ (n + 1) * (2 : ℝ≥0∞)⁻¹ ^ (m + 1)) := by
          refine tsum_le_tsum fun m ↦ ?_
          have hlm_u : lSeq m * εSeq m = L + (m + 2 : ℝ) * Real.log 2 := by
            dsimp only [lSeq, εSeq]
            have hm : (m + 1 : ℝ) ≠ 0 := by positivity
            field_simp
          have hbase : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(lSeq m * εSeq m))) =
              ENNReal.ofReal (Real.exp (-L)) * (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
            have hexp2 : Real.exp (-((m + 2 : ℝ) * Real.log 2)) = (2 : ℝ)⁻¹ ^ (m + 2) := by
              rw [Real.exp_neg, show (m + 2 : ℝ) * Real.log 2 =
                  ((m + 2 : ℕ) : ℝ) * Real.log 2 by push_cast; rfl,
                Real.exp_natCast_mul, Real.exp_log (by norm_num), inv_pow]
            rw [hlm_u, neg_add, Real.exp_add, hexp2, ENNReal.ofReal_mul (Real.exp_pos _).le,
              mul_left_comm]; congr 1
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
              pow_succ', ← mul_assoc]; norm_num [ENNReal.mul_inv_cancel]
          refine (pi_empirical_moment_tail_le μ hq x₀ (R m) (εSeq m)
            (hl_pos m) (hR_int m) n).trans ?_
          rw [hbase, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one bot_le
            (pow_le_one (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) _) (Nat.succ_ne_zero n)) bot_le
      _ = ENNReal.ofReal (Real.exp (-L)) ^ (n + 1) * ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + 1) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * L))) := by
          rw [tsum_inv_two_pow_succ_ennreal, mul_one, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
            ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have hlim_exp : limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * L))))) atTop ≤ -(L : EReal) :=
    (limsup_le_limsup (Eventually.of_forall fun n ↦ speed_mul_log_ofReal_exp_le n L)).trans_eq
      (limsup_const _)
  refine (((limsup_le_limsup (Eventually.of_forall fun n ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le n))
      (speed_nonneg_ereal n))).trans_eq
    (limsup_mul_log_add speed_tendsto_zero _ _)).trans (max_le hK₀_lim.le hlim_exp)).trans_lt ?_
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; dsimp only [L]; linarith

/-- **Exponential tightness of empirical measures in `W_p` (real-exponent form).** -/
theorem isExponentiallyTight_wassersteinEmpiricalMeasure_ofReal (p : ℝ) [Fact (1 ≤ p)]
    {μ : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p))) :=
  isExponentiallyTight_wassersteinEmpiricalMeasure ENNReal.ofReal_ne_top
    (by simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using hexp)

/-- **Goodness of `wassersteinSanovRate μ` on `WassersteinSpace p E` (`1 ≤ p < ∞`).** -/
theorem isGoodRateFunction_wassersteinSanovRate {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞) :
    IsGoodRateFunction (wassersteinSanovRate (p := p) μ) := by
  let _ : BorelSpace (WassersteinSpace p E) := WassersteinSpace.borelSpace hp
  rw [wassersteinSanovRate_eq_comp]
  refine isGoodRateFunction_comp_of_continuous_injective_map speed_tendsto_zero
    WassersteinSpace.continuous_toProbabilityMeasure
    WassersteinSpace.toProbabilityMeasure_injective
    (isExponentiallyTight_wassersteinEmpiricalMeasure hp hexp) ?_
  simp_rw [map_toProbabilityMeasure_wassersteinEmpiricalMeasureOfFintype]
  exact hasLDP_empiricalMeasure_polish μ

/-- **Goodness of `wassersteinSanovRate μ` (real-exponent form).** -/
theorem isGoodRateFunction_wassersteinSanovRate_ofReal (p : ℝ) [Fact (1 ≤ p)]
    {μ : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞) :
    IsGoodRateFunction (wassersteinSanovRate (p := ENNReal.ofReal p) μ) :=
  isGoodRateFunction_wassersteinSanovRate ENNReal.ofReal_ne_top
    (by simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using hexp)

/-- **Sanov's theorem in `W_p` (sufficiency, `1 ≤ p < ∞`).** -/
theorem hasLDP_wassersteinEmpiricalMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := p)))
      (wassersteinSanovRate (p := p) μ) := by
  let _ : BorelSpace (WassersteinSpace p E) := WassersteinSpace.borelSpace hp
  rw [wassersteinSanovRate_eq_comp]
  refine hasLDP_of_continuous_injective_map speed_tendsto_zero
    WassersteinSpace.continuous_toProbabilityMeasure
    WassersteinSpace.toProbabilityMeasure_injective
    (isExponentiallyTight_wassersteinEmpiricalMeasure hp hexp) ?_
  simp_rw [map_toProbabilityMeasure_wassersteinEmpiricalMeasureOfFintype]
  exact hasLDP_empiricalMeasure_polish μ

/-- **Sanov's theorem in `W_p` (real-exponent sufficiency).** -/
theorem hasLDP_wassersteinEmpiricalMeasure_ofReal (p : ℝ) [Fact (1 ≤ p)]
    {μ : ProbabilityMeasure E}
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p)))
      (wassersteinSanovRate (p := ENNReal.ofReal p) μ) :=
  hasLDP_wassersteinEmpiricalMeasure ENNReal.ofReal_ne_top
    (by simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using hexp)

/-- **Sanov's theorem in `W_p` for i.i.d. sequences (`1 ≤ p < ∞`).** -/
theorem hasLDP_wassersteinEmpiricalMeasure_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {X : ℕ → Ω → E}
    {μ : ProbabilityMeasure E} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure E) P)
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ wassersteinEmpiricalMeasure (p := p) (fun k ↦ X k ω) n))
      (wassersteinSanovRate (p := p) μ) := by
  rw [show (fun n ↦ P.map (fun ω ↦ wassersteinEmpiricalMeasure (p := p) (fun k ↦ X k ω) n)) =
      fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := p)) from
    funext fun n ↦ map_wassersteinEmpiricalMeasure_eq_map_pi hind hX n]
  exact hasLDP_wassersteinEmpiricalMeasure hp hexp

/-- **Sanov's theorem in `W_p` for i.i.d. sequences (real-exponent form).** -/
theorem hasLDP_wassersteinEmpiricalMeasure_ofReal_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (p : ℝ) [Fact (1 ≤ p)] {X : ℕ → Ω → E} {μ : ProbabilityMeasure E}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure E) P)
    (hexp : ∃ x₀ : E, ∀ l : ℝ, 0 < l →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦
        wassersteinEmpiricalMeasure (p := ENNReal.ofReal p) (fun k ↦ X k ω) n))
      (wassersteinSanovRate (p := ENNReal.ofReal p) μ) :=
  hasLDP_wassersteinEmpiricalMeasure_of_iIndepFun ENNReal.ofReal_ne_top hind hX
    (by simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using hexp)

end Sufficiency

/-! ### 5. Necessity of all-scale `p`-exponential moments and sharp iff -/

section Necessity

private lemma lintegral_edist_rpow_le_add_setLIntegral {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {q : ℝ} (hq : 0 ≤ q) (τ : Measure E)
    [IsProbabilityMeasure τ] (x₀ : E) (R : ℝ≥0) :
    ∫⁻ y, edist x₀ y ^ q ∂τ ≤ ENNReal.ofReal ((R : ℝ) ^ q) +
      ∫⁻ y in {y : E | R ≤ nnDist x₀ y}, edist x₀ y ^ q ∂τ := by
  have hA : MeasurableSet {y : E | R ≤ nnDist x₀ y} :=
    (isClosed_le continuous_const (continuous_const.nnDist continuous_id)).measurableSet
  calc ∫⁻ y, edist x₀ y ^ q ∂τ
      ≤ ∫⁻ y, (ENNReal.ofReal ((R : ℝ) ^ q) +
          {y : E | R ≤ nnDist x₀ y}.indicator (fun y ↦ edist x₀ y ^ q) y) ∂τ :=
        lintegral_mono fun y ↦ by
          by_cases hy : R ≤ nnDist x₀ y
          · simp [hy]
          · rw [Set.indicator_of_notMem hy, add_zero, edist_dist,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg (not_le.1 hy).le hq)
    _ = ENNReal.ofReal ((R : ℝ) ^ q) + ∫⁻ y in {y : E | R ≤ nnDist x₀ y}, edist x₀ y ^ q ∂τ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator hA]

private lemma lintegral_exp_lt_top_of_linear_tail_decay {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {q u l : ℝ} (hq : 0 ≤ q) (hu : 1 ≤ u) (hl : 0 < l) (x₀ : E) (N : ℕ)
    (htail : ∀ n : ℕ, N ≤ n → μ {y : E | (n + 1 : ℝ) * u ≤ dist y x₀ ^ q} ≤
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * ((l + 1) * u))))) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (l * dist y x₀ ^ q)) ∂μ < ∞ := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  let S : ℕ → Set E := fun k ↦ {y : E | ((N + k : ℕ) + 1 : ℝ) * u ≤ dist y x₀ ^ q ∧
    dist y x₀ ^ q < ((N + k : ℕ) + 2 : ℝ) * u}
  have hdist_meas : Measurable fun y : E ↦ dist y x₀ ^ q :=
    ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hq).measurable
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun _ ↦
    (measurableSet_le measurable_const hdist_meas).inter
      (measurableSet_lt hdist_meas measurable_const)
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (l * ((N + 1 : ℝ) * u)))
  let g : ℕ → E → ℝ≥0∞ := fun k ↦
    (S k).indicator fun _ ↦ ENNReal.ofReal (Real.exp (l * (((N + k : ℕ) + 2 : ℝ) * u)))
  have hpt : ∀ y : E, ENNReal.ofReal (Real.exp (l * dist y x₀ ^ q)) ≤
      C₀ + ∑' k : ℕ, g k y := fun y ↦ by
    rcases lt_or_ge (dist y x₀ ^ q) ((N + 1 : ℝ) * u) with hlt | hge
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hlt.le hl.le))).trans le_self_add
    · set m : ℕ := ⌊dist y x₀ ^ q / u⌋₊
      have hm_ge : N + 1 ≤ m := (Nat.le_floor_iff (by positivity)).2 <| by
        simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hu_pos).2 hge
      set k : ℕ := m - (N + 1)
      have hyS : y ∈ S k := ⟨by
        have hcast1 : (((N + k : ℕ) : ℝ) + 1) = (m : ℝ) := by
          exact_mod_cast (by omega : N + k + 1 = m)
        rw [hcast1]; exact (le_div_iff₀ hu_pos).1
          (Nat.floor_le (a := dist y x₀ ^ q / u) (by positivity)), by
        have hcast : (((N + k : ℕ) : ℝ) + 2) = (m : ℝ) + 1 := by
          exact_mod_cast (by omega : (N + k) + 2 = m + 1)
        rw [hcast]; exact (div_lt_iff₀ hu_pos).1 (Nat.lt_floor_add_one _)⟩
      have hle_gk : ENNReal.ofReal (Real.exp (l * dist y x₀ ^ q)) ≤ g k y := by
        simp only [g, Set.indicator_of_mem hyS]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left hyS.2.le hl.le))
      exact (hle_gk.trans (le_tsum (fun j ↦ g j y) k)).trans le_add_self
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((l - (N : ℝ) - 1) * u))
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-u))
  have hterm : ∀ k : ℕ, ∫⁻ y, g k y ∂μ ≤ C₁ * r ^ k := fun k ↦ by
    rw [lintegral_indicator (hS_meas k), setLIntegral_const]
    have hsub : S k ⊆ {y : E | ((N + k : ℕ) + 1 : ℝ) * u ≤ dist y x₀ ^ q} := fun _ hy ↦ hy.1
    refine ((mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans
      (mul_le_mul_of_nonneg_left (htail (N + k) (Nat.le_add_right N k)) bot_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; dsimp only [C₁, r]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; push_cast; ring
  have htsum_lt : ∑' k : ℕ, r ^ k < ∞ := by
    rw [ENNReal.tsum_geometric]
    exact (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2
      (ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (by linarith)))).ne').lt_top
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (l * dist y x₀ ^ q)) ∂μ
      ≤ ∫⁻ y, (C₀ + ∑' k : ℕ, g k y) ∂μ := lintegral_mono hpt
    _ = C₀ + ∑' k : ℕ, ∫⁻ y, g k y ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun k ↦ (measurable_const.indicator (hS_meas k)).aemeasurable]
    _ ≤ C₀ + C₁ * ∑' k : ℕ, r ^ k := by
        rw [← ENNReal.tsum_mul_left]; exact add_le_add le_rfl (tsum_le_tsum hterm)
    _ < ∞ := ENNReal.add_lt_top.2
        ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top htsum_lt⟩

private lemma le_wassersteinSanovRate_of_lintegral_ge {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {p : ℝ≥0∞} {μ : ProbabilityMeasure E}
    (hμ_fin : HasFiniteMoment p (μ : Measure E)) (x₀ : E) {l : ℝ} (hl : 0 < l)
    {Rnn : ℝ≥0} (hR_pos : 0 < (Rnn : ℝ))
    (hK₁_tail : ∀ σ : WassersteinSpace p E, wassersteinSanovRate μ σ ≤ 1 →
      ∫⁻ y in {y : E | Rnn ≤ nnDist x₀ y}, edist x₀ y ^ p.toReal
        ∂((σ : ProbabilityMeasure E) : Measure E) ≤ ENNReal.ofReal ((4 * (l + 1))⁻¹))
    {u : ℝ} (hu1 : 1 ≤ u) (hu2 : 2 * (Rnn : ℝ) ^ p.toReal + 2 * (4 * (l + 1))⁻¹ ≤ u)
    {ν : WassersteinSpace p E}
    (hνFu : ENNReal.ofReal u ≤
      ∫⁻ y, edist x₀ y ^ p.toReal ∂((ν : ProbabilityMeasure E) : Measure E)) :
    ENNReal.ofReal (2 * (l + 1) * u) ≤ wassersteinSanovRate μ ν := by
  by_cases htop : wassersteinSanovRate μ ν = ∞
  · rw [htop]; exact le_top
  set q : ℝ := p.toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  set ε : ℝ := (4 * (l + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hgt1 : 1 < wassersteinSanovRate μ ν := lt_of_not_ge fun hνK₁ ↦ by
    have hle := (lintegral_edist_rpow_le_add_setLIntegral hq
      ((ν : ProbabilityMeasure E) : Measure E) x₀ Rnn).trans (add_le_add le_rfl (hK₁_tail ν hνK₁))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
    exact not_lt_of_ge (hνFu.trans hle) ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le hu1)).2
      (by linarith [Real.rpow_pos_of_pos hR_pos q, show 0 < ε by positivity]))
  set D : ℝ := (wassersteinSanovRate μ ν).toReal
  have hD1 : 1 < D := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hgt1
  have hD_pos : 0 < D := zero_lt_one.trans hD1
  let θ : ℝ≥0 := ⟨D⁻¹, by positivity⟩
  let b : ℝ≥0 := 1 - θ
  have hθb : θ + b = 1 := add_tsub_cancel_of_le (NNReal.coe_le_coe.1 (inv_le_one_of_one_le₀ hD1.le))
  let μW : WassersteinSpace p E := WassersteinSpace.mk μ hμ_fin
  obtain ⟨σ, hσ_meas⟩ := WassersteinSpace.exists_coe_eq_smul_add_smul
    (show (θ : ℝ≥0∞) + (b : ℝ≥0∞) = 1 by exact_mod_cast hθb) ν μW
  have hσ_K₁ : wassersteinSanovRate μ σ ≤ 1 := by
    rw [wassersteinSanovRate_eq_klDiv, hσ_meas,
      congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk μ hμ_fin)]
    have hconv := klDiv_smul_add_smul_le
      (μ := ((ν : ProbabilityMeasure E) : Measure E)) (ν := (μ : Measure E))
      (ρ := (μ : Measure E)) hθb
    rw [klDiv_self, mul_zero, add_zero] at hconv
    refine (show klDiv ((θ : ℝ≥0∞) • ((ν : ProbabilityMeasure E) : Measure E) +
        (b : ℝ≥0∞) • (μ : Measure E)) (μ : Measure E) =
        klDiv (θ • ((ν : ProbabilityMeasure E) : Measure E) + b • (μ : Measure E))
          (μ : Measure E) from rfl).trans_le (hconv.trans_eq ?_)
    rw [← sanovRate_def, ← wassersteinSanovRate_apply, ← ENNReal.ofReal_toReal htop,
      show (θ : ℝ≥0∞) = ENNReal.ofReal D⁻¹ from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hD_pos.ne', ENNReal.ofReal_one]
  have hθ_tail : (θ : ℝ≥0∞) * ∫⁻ y in {y : E | Rnn ≤ nnDist x₀ y}, edist x₀ y ^ q
      ∂((ν : ProbabilityMeasure E) : Measure E) ≤ ENNReal.ofReal ε := by
    refine le_trans ?_ (hK₁_tail σ hσ_K₁)
    rw [hσ_meas, Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul]; exact le_self_add
  have hν_tail : ∫⁻ y in {y : E | Rnn ≤ nnDist x₀ y}, edist x₀ y ^ q
      ∂((ν : ProbabilityMeasure E) : Measure E) ≤ ENNReal.ofReal (D * ε) := by
    have hmul := mul_le_mul_of_nonneg_left hθ_tail (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal D)
    have hDθ : ENNReal.ofReal D * (θ : ℝ≥0∞) = 1 := by
      rw [show (θ : ℝ≥0∞) = ENNReal.ofReal D⁻¹ from ENNReal.ofReal_coe_nnreal.symm,
        ← ENNReal.ofReal_mul hD_pos.le, mul_inv_cancel₀ hD_pos.ne', ENNReal.ofReal_one]
    rwa [← mul_assoc, hDθ, one_mul, ← ENNReal.ofReal_mul hD_pos.le] at hmul
  have hu_le : u ≤ (Rnn : ℝ) ^ q + D * ε := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <| by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hνFu.trans ((lintegral_edist_rpow_le_add_setLIntegral hq
      ((ν : ProbabilityMeasure E) : Measure E) x₀ Rnn).trans (add_le_add le_rfl hν_tail))
  have hhalf : u / 2 ≤ D / (4 * (l + 1)) := by
    dsimp only [ε] at hu_le; rw [← div_eq_mul_inv] at hu_le; linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (l + 1))] at hhalf
  rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal (by linarith)

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rate identification and finite `p`-moment under a `W_p`-LDP (`1 ≤ p < ∞`).** -/
theorem eq_wassersteinSanovRate_of_hasLDP {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ProbabilityMeasure E} {J : WassersteinSpace p E → ℝ≥0∞} (hJ : IsGoodRateFunction J)
    (hLDP : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := p))) J) :
    (∀ ν : WassersteinSpace p E, J ν = wassersteinSanovRate μ ν) ∧
      HasFiniteMoment p (μ : Measure E) := by
  let _ : BorelSpace (WassersteinSpace p E) := WassersteinSpace.borelSpace hp
  have hpush : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype)
      (contractedRate (WassersteinSpace.toProbabilityMeasure (p := p) (X := E)) J) := by
    simpa only [map_toProbabilityMeasure_wassersteinEmpiricalMeasureOfFintype] using
      hLDP.map hJ WassersteinSpace.continuous_toProbabilityMeasure
  have hrate_eq : contractedRate (WassersteinSpace.toProbabilityMeasure (p := p) (X := E)) J =
      sanovRate μ := hpush.rate_unique (hasLDP_empiricalMeasure_polish μ)
  have hJ_eq : ∀ ν : WassersteinSpace p E, J ν = wassersteinSanovRate μ ν := fun ν ↦ by
    have hpre : WassersteinSpace.toProbabilityMeasure ⁻¹' {(ν : ProbabilityMeasure E)} = {ν} := by
      ext τ; simp [WassersteinSpace.ext_iff]
    rw [← show contractedRate WassersteinSpace.toProbabilityMeasure J (ν : ProbabilityMeasure E) =
      J ν by rw [contractedRate_apply, hpre, iInf_singleton], hrate_eq, wassersteinSanovRate_apply]
  have hμ_zero : contractedRate (WassersteinSpace.toProbabilityMeasure (p := p) (X := E)) J μ ≠ ∞ :=
    by rw [hrate_eq, sanovRate_self]; exact ENNReal.zero_ne_top
  obtain ⟨μW, hμW_coe, -⟩ :=
    hJ.exists_eq_contractedRate WassersteinSpace.continuous_toProbabilityMeasure hμ_zero
  exact ⟨hJ_eq, hμW_coe ▸ μW.hasFiniteMoment⟩

/-- **Necessity of all-scale `p`-exponential moments for Sanov's theorem in `W_p`
(`1 ≤ p < ∞`).** -/
theorem exp_dist_rpow_lintegral_lt_top_of_hasLDP {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : ProbabilityMeasure E} {J : WassersteinSpace p E → ℝ≥0∞} (hJ : IsGoodRateFunction J)
    (hLDP : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := p))) J) :
    (∀ ν : WassersteinSpace p E, J ν = wassersteinSanovRate μ ν) ∧
      ∀ (x₀ : E) (l : ℝ), 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞ := by
  let _ : BorelSpace (WassersteinSpace p E) := WassersteinSpace.borelSpace hp
  obtain ⟨hJ_eq, hμ_fin⟩ := eq_wassersteinSanovRate_of_hasLDP hp hJ hLDP
  refine ⟨hJ_eq, fun x₀ l hl ↦ ?_⟩
  set q : ℝ := p.toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  set ε : ℝ := (4 * (l + 1))⁻¹
  let K₁ : Set (WassersteinSpace p E) := {ν | wassersteinSanovRate μ ν ≤ 1}
  have hK₁_comp : IsCompact K₁ :=
    (show K₁ = {ν | J ν ≤ 1} by ext ν; simp [K₁, hJ_eq ν]) ▸
      hJ.isCompact_sublevel 1 ENNReal.one_ne_top
  obtain ⟨R₀, hR₀⟩ := WassersteinSpace.exists_setLIntegral_edist_rpow_le_of_isCompact_closure
    (S := K₁) (by simpa only [hK₁_comp.isClosed.closure_eq]) x₀
    (ENNReal.ofReal_pos.2 (show 0 < ε by positivity))
  let Rnn : ℝ≥0 := R₀ + 1
  have hK₁_tail : ∀ ν ∈ K₁, ∫⁻ y in {y : E | Rnn ≤ nnDist x₀ y}, edist x₀ y ^ q
      ∂((ν : ProbabilityMeasure E) : Measure E) ≤ ENNReal.ofReal ε := fun ν hν ↦
    (lintegral_mono_set (s := {y : E | Rnn ≤ nnDist x₀ y}) (t := {y : E | R₀ ≤ nnDist x₀ y})
      fun _ (hy : Rnn ≤ nnDist x₀ _) ↦ (le_self_add : R₀ ≤ Rnn).trans hy).trans (hR₀ ν hν)
  set u : ℝ := max 1 (2 * (Rnn : ℝ) ^ q + 2 * ε)
  have hu1 : 1 ≤ u := le_max_left _ _
  let Fu : Set (WassersteinSpace p E) :=
    {ν | ENNReal.ofReal u ≤ ∫⁻ y, edist x₀ y ^ q ∂((ν : ProbabilityMeasure E) : Measure E)}
  have hFu_closed : IsClosed Fu :=
    isClosed_le continuous_const (WassersteinSpace.continuous_lintegral_edist_rpow x₀)
  have hFu_rate : ENNReal.ofReal (2 * (l + 1) * u) ≤ ⨅ ν ∈ Fu, J ν :=
    le_iInf₂ fun ν hνFu ↦ hJ_eq ν ▸ le_wassersteinSanovRate_of_lintegral_ge hμ_fin x₀ hl
      (by dsimp only [Rnn]; positivity) hK₁_tail hu1 (le_max_right _ _) hνFu
  let lawsW : ℕ → Measure (WassersteinSpace p E) := fun n ↦
    (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
      (wassersteinEmpiricalMeasureOfFintype (p := p))
  have hcoord : ∀ n : ℕ, (μ : Measure E) {y : E | (n + 1 : ℝ) * u ≤ dist y x₀ ^ q} ≤
      lawsW n Fu := fun n ↦ by
    have hT_meas : MeasurableSet {y : E | (n + 1 : ℝ) * u ≤ dist y x₀ ^ q} :=
      measurableSet_le measurable_const
        (((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hq).measurable)
    have heval := measurePreserving_eval (fun _ : Fin (n + 1) ↦ (μ : Measure E)) (0 : Fin (n + 1))
    rw [← heval.measure_preimage hT_meas.nullMeasurableSet,
      Measure.map_apply measurable_wassersteinEmpiricalMeasureOfFintype hFu_closed.measurableSet]
    refine measure_mono fun x hx ↦ ?_
    simp only [Set.mem_preimage, Function.eval, Fu, Set.mem_ofPred_eq,
      coe_wassersteinEmpiricalMeasureOfFintype] at hx ⊢
    rw [lintegral_empiricalMeasureOfFintype (f := fun y : E ↦ edist x₀ y ^ q)
      ((continuous_const.edist continuous_id).measurable.pow_const q), Fintype.card_fin]
    have h0 := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ edist x₀ (x i) ^ q)
      (fun _ _ ↦ bot_le) (Finset.mem_univ (0 : Fin (n + 1)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 bot_le)
    rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq,
      show ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((n + 1 : ℝ))⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast,
      ← ENNReal.ofReal_mul (by positivity)]
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    exact ENNReal.ofReal_le_ofReal (by
      simpa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne'] using
        mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hn_pos.le))
  have hup := (hLDP.upper_bound Fu hFu_closed).trans
    (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hFu_rate))
  have hup_lt : limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (lawsW n Fu)) atTop < ((-((l + 1) * u) : ℝ) : EReal) := by
    refine hup.trans_lt ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity : 0 ≤ 2 * (l + 1) * u),
      ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith [show 0 < (l + 1) * u by positivity]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hup_lt)
  refine lintegral_exp_lt_top_of_linear_tail_decay hq hu1 hl x₀ N fun n hn ↦ ?_
  refine (hcoord n).trans (((mul_ennrealLog_le_coe_iff (speed_pos n)).1 (hN n hn).le).trans_eq ?_)
  congr 2
  simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_inv_eq_mul]
  ring

/-- **Necessity of all-scale `p`-exponential moments (real-exponent form).** -/
theorem exp_dist_rpow_lintegral_lt_top_of_hasLDP_ofReal (p : ℝ) [Fact (1 ≤ p)]
    {μ : ProbabilityMeasure E} {J : WassersteinSpace (ENNReal.ofReal p) E → ℝ≥0∞}
    (hJ : IsGoodRateFunction J)
    (hLDP : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p))) J) :
    (∀ ν : WassersteinSpace (ENNReal.ofReal p) E, J ν = wassersteinSanovRate μ ν) ∧
      ∀ (x₀ : E) (l : ℝ), 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞ := by
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using
    exp_dist_rpow_lintegral_lt_top_of_hasLDP ENNReal.ofReal_ne_top hJ hLDP

/-- **Wang–Wang–Wu necessary and sufficient Sanov theorem in `W_p` (`1 ≤ p < ∞`).** -/
theorem hasLDP_wassersteinEmpiricalMeasure_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : ProbabilityMeasure E) :
    (IsGoodRateFunction (wassersteinSanovRate (p := p) μ) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          (wassersteinEmpiricalMeasureOfFintype (p := p)))
        (wassersteinSanovRate (p := p) μ)) ↔
      ∀ (x₀ : E) (l : ℝ), 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞ := by
  refine ⟨fun ⟨hgood, hldp⟩ ↦ (exp_dist_rpow_lintegral_lt_top_of_hasLDP hp hgood hldp).2,
    fun hall ↦ ?_⟩
  have hex := (exists_exp_dist_rpow_lintegral_lt_top_iff_forall μ ENNReal.toReal_nonneg).2 hall
  exact ⟨isGoodRateFunction_wassersteinSanovRate hp hex, hasLDP_wassersteinEmpiricalMeasure hp hex⟩

/-- **Wang–Wang–Wu necessary and sufficient Sanov theorem in `W_p` (real-exponent form).** -/
theorem hasLDP_wassersteinEmpiricalMeasure_ofReal_iff (p : ℝ) [Fact (1 ≤ p)]
    (μ : ProbabilityMeasure E) :
    (IsGoodRateFunction (wassersteinSanovRate (p := ENNReal.ofReal p) μ) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p)))
        (wassersteinSanovRate (p := ENNReal.ofReal p) μ)) ↔
      ∀ (x₀ : E) (l : ℝ), 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞ := by
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using
    hasLDP_wassersteinEmpiricalMeasure_iff (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top μ

/-- **Existential good-rate characterization of the `W_p` Sanov LDP (`1 ≤ p < ∞`).** -/
theorem exists_isGoodRateFunction_hasLDP_wassersteinEmpiricalMeasure_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (μ : ProbabilityMeasure E) :
    (∃ J : WassersteinSpace p E → ℝ≥0∞, IsGoodRateFunction J ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          (wassersteinEmpiricalMeasureOfFintype (p := p))) J) ↔
      ∀ (x₀ : E) (l : ℝ), 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p.toReal)) ∂(μ : Measure E) < ∞ :=
  ⟨fun ⟨_, hJ, hldp⟩ ↦ (exp_dist_rpow_lintegral_lt_top_of_hasLDP hp hJ hldp).2,
    fun hall ↦ ⟨wassersteinSanovRate (p := p) μ,
      (hasLDP_wassersteinEmpiricalMeasure_iff hp μ).2 hall⟩⟩

/-- **Existential good-rate characterization of the `W_p` Sanov LDP (real-exponent form).** -/
theorem exists_isGoodRateFunction_hasLDP_wassersteinEmpiricalMeasure_ofReal_iff (p : ℝ)
    [Fact (1 ≤ p)] (μ : ProbabilityMeasure E) :
    (∃ J : WassersteinSpace (ENNReal.ofReal p) E → ℝ≥0∞, IsGoodRateFunction J ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          (wassersteinEmpiricalMeasureOfFintype (p := ENNReal.ofReal p))) J) ↔
      ∀ (x₀ : E) (l : ℝ), 0 < l →
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ p)) ∂(μ : Measure E) < ∞ := by
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using
    exists_isGoodRateFunction_hasLDP_wassersteinEmpiricalMeasure_iff
      (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top μ

end Necessity

/-! ### 6. Positive and sharpness witnesses on `ℝ` -/

section Witnesses

/-- **All-scale `1`-exponential moments of `gaussianReal 0 1` on `ℝ`.** -/
theorem exp_dist_one_lintegral_lt_top_gaussianReal (x₀ : ℝ) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x x₀ ^ (1 : ℝ))) ∂(gaussianReal 0 1) < ∞ := by
  refine (forall_exp_dist_rpow_lintegral_lt_top_iff zero_le_one (0 : ℝ) x₀).1 (fun t _ ↦ ?_) l hl
  rw [← integrable_exp_mul_dist_rpow_iff zero_le_one (0 : ℝ) t]
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.dist continuous_const).rpow_const
        fun _ ↦ Or.inr zero_le_one))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one, Real.dist_eq, sub_zero]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- **Goodness of `wassersteinSanovRate` for `gaussianReal 0 1` on `WassersteinSpace 1 ℝ`.** -/
theorem isGoodRateFunction_wassersteinSanovRate_one_gaussianReal :
    IsGoodRateFunction
      (wassersteinSanovRate (p := 1) (gaussianReal 0 1).toProbabilityMeasure) :=
  isGoodRateFunction_wassersteinSanovRate ENNReal.one_ne_top ⟨0, fun l hl ↦ by
    rw [ENNReal.toReal_one]
    change ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x 0 ^ (1 : ℝ))) ∂(gaussianReal 0 1) < ∞
    exact exp_dist_one_lintegral_lt_top_gaussianReal 0 hl⟩

/-- **Positive `W_1` Sanov witness for `gaussianReal 0 1` on `ℝ`.** -/
theorem hasLDP_wassersteinEmpiricalMeasure_one_gaussianReal :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)).map
        (wassersteinEmpiricalMeasureOfFintype (p := 1)))
      (wassersteinSanovRate (p := 1) (gaussianReal 0 1).toProbabilityMeasure) :=
  hasLDP_wassersteinEmpiricalMeasure (p := 1) ENNReal.one_ne_top
    (μ := (gaussianReal 0 1).toProbabilityMeasure) ⟨0, fun l hl ↦ by
      rw [ENNReal.toReal_one]
      change ∫⁻ x, ENNReal.ofReal (Real.exp (l * dist x 0 ^ (1 : ℝ))) ∂(gaussianReal 0 1) < ∞
      exact exp_dist_one_lintegral_lt_top_gaussianReal 0 hl⟩

/-- **Finite polynomial moments of `expMeasure 1` of every finite order `q ≠ ∞`.** -/
theorem hasFiniteMoment_expMeasure_one {q : ℝ≥0∞} (hq : q ≠ ∞) :
    HasFiniteMoment q (expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rcases eq_or_ne q 0 with rfl | hq0
  · exact hasFiniteMoment_def.2 ⟨0, memLp_zero_iff.2
      ⟨measurable_edist_right.aestronglyMeasurable, measure_lt_top _ _⟩⟩
  · refine (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hq0 hq (0 : ℝ) (expMeasure 1)).2 ?_
    have hpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hint : Integrable (fun x : ℝ ↦ x ^ q.toReal) (expMeasure 1) :=
      (integrable_rpow_expMeasure_iff zero_lt_one q.toReal).2 (by linarith)
    have hae : (fun x : ℝ ↦ edist (0 : ℝ) x ^ q.toReal) =ᵐ[expMeasure 1]
        fun x ↦ ‖x ^ q.toReal‖ₑ := by
      filter_upwards [ae_pos_expMeasure 1] with x hx
      rw [edist_dist, dist_zero_left, Real.norm_eq_abs, abs_of_pos hx,
        ENNReal.ofReal_rpow_of_pos hx, Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hx _).le]
    rw [lintegral_congr_ae hae]; exact hint.hasFiniteIntegral.ne

/-- **Membership of `expMeasure 1` in `WassersteinSpace 2 ℝ` (`HasFiniteMoment 2`).** -/
theorem hasFiniteMoment_two_expMeasure_one : HasFiniteMoment 2 (expMeasure 1) :=
  hasFiniteMoment_expMeasure_one ENNReal.ofNat_ne_top

/-- **Divergence of the quadratic exponential moment of `expMeasure 1` on `ℝ`.** -/
theorem exp_dist_sq_lintegral_eq_top_expMeasure_one :
    ∫⁻ x, ENNReal.ofReal (Real.exp (dist x 0 ^ (2 : ℝ))) ∂(expMeasure 1) = ∞ := by
  have hpdf_meas : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hg_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (dist x 0 ^ (2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr zero_le_two).measurable))
  rw [expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul₀ hpdf_meas.aemeasurable hg_meas.aemeasurable]
  refine top_unique ?_
  calc (∞ : ℝ≥0∞)
      = volume (Set.Ici (1 : ℝ)) := Real.volume_Ici.symm
    _ = ∫⁻ _ in Set.Ici (1 : ℝ), 1 ∂volume := by rw [setLIntegral_one]
    _ ≤ ∫⁻ x in Set.Ici (1 : ℝ),
          exponentialPDF 1 x * ENNReal.ofReal (Real.exp (dist x 0 ^ (2 : ℝ))) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_
        have hx1 : (1 : ℝ) ≤ x := hx
        have hx0 : 0 ≤ x := zero_le_one.trans hx1
        rw [exponentialPDF_of_nonneg hx0, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg hx0,
          Real.rpow_two, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by nlinarith))
    _ ≤ ∫⁻ x, exponentialPDF 1 x * ENNReal.ofReal (Real.exp (dist x 0 ^ (2 : ℝ))) ∂volume :=
        setLIntegral_le_lintegral _ _

/-- **Failure of the `W_2` Sanov large deviation principle for `expMeasure 1` on `ℝ`.** -/
theorem not_hasLDP_wassersteinEmpiricalMeasure_two_expMeasure_one :
    ¬ ∃ J : WassersteinSpace 2 ℝ → ℝ≥0∞, IsGoodRateFunction J ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).map
          (wassersteinEmpiricalMeasureOfFintype (p := 2))) J := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rintro ⟨J, hJ, hLDP⟩
  have hlt := (exp_dist_rpow_lintegral_lt_top_of_hasLDP (p := 2) ENNReal.ofNat_ne_top
    (μ := (expMeasure 1).toProbabilityMeasure) hJ hLDP).2 0 1 zero_lt_one
  simp only [one_mul, ENNReal.toReal_ofNat] at hlt
  change ∫⁻ x, ENNReal.ofReal (Real.exp (dist x 0 ^ (2 : ℝ))) ∂(expMeasure 1) < ∞ at hlt
  exact hlt.ne exp_dist_sq_lintegral_eq_top_expMeasure_one

end Witnesses

end ProbabilityTheory
