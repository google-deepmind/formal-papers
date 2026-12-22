module

public import PaperLib.Probability.LargeDeviations.Varadhan

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Data.EReal.Operations

/-!
# The Dupuis–Ellis Laplace Principle, Lipschitz Sufficiency, and Speed Asymptotic Invariance

This module develops the Dupuis–Ellis / Budhiraja–Dupuis Laplace principle for large deviations,
extending `TauCeti.Probability.LargeDeviations.Basic` and
`PaperLib.Probability.LargeDeviations.{Basic,Varadhan}` with the infimal Laplace dual,
one-sided Laplace-to-LDP transfer bounds, Lipschitz sufficiency for the Laplace lower bound, full
equivalence with good-rate LDPs, asymptotic speed-ratio invariance (`n⁻¹` vs `(n + 1)⁻¹`), and `ℝ`
witnesses. All results hold under standard Lean axioms.

## Main declarations

- `laplaceDualOn`, `laplaceDualOn_def`, `laplaceDualOn_eq_sInf_image`, `laplaceDualOn_empty`,
  `laplaceDualOn_singleton`, `laplaceDualOn_eq_neg_varadhanDualOn_neg`, `laplaceDualOn_anti_set`,
  `laplaceDualOn_mono_fun`, `laplaceDualOn_mono_rate`, `laplaceDualOn_add_const`
- `laplaceDual`, `laplaceDual_def`, `laplaceDual_eq_sInf_range`,
  `laplaceDual_eq_neg_varadhanDual_neg`, `laplaceDual_mono_fun`, `laplaceDual_mono_rate`,
  `laplaceDual_add_const`, `laplaceDual_indicator_compl_singleton`
- `scaledNegLogLaplace`, `scaledNegLogLaplace_def`,
  `scaledNegLogLaplace_eq_neg_mul_log_ofReal_integral`,
  `scaledNegLogLaplace_eq_coe_neg_mul_log_integral`, `scaledNegLogLaplace_add_const`,
  `scaledNegLogLaplace_zero`
- `HasLaplaceUpperBound`, `hasLaplaceUpperBound_def`, `HasLaplaceLowerBound`,
  `hasLaplaceLowerBound_def`, `HasLipschitzLaplaceLowerBound`,
  `hasLipschitzLaplaceLowerBound_def`, `HasLaplaceLowerBound.hasLipschitzLaplaceLowerBound`,
  `HasLaplacePrinciple`, `hasLaplacePrinciple_def`, `hasLaplacePrinciple_iff_upper_and_lower`,
  `HasLaplacePrinciple.hasLaplaceUpperBound`, `HasLaplacePrinciple.hasLaplaceLowerBound`
- `HasLaplaceUpperBound.limsup_mul_log_closed_le`,
  `HasLaplaceUpperBound.limsup_mul_log_closed_le_prob`,
  `HasLipschitzLaplaceLowerBound.liminf_mul_log_open_ge`,
  `HasLipschitzLaplaceLowerBound.liminf_mul_log_open_ge_prob`,
  `HasLaplaceLowerBound.liminf_mul_log_open_ge`,
  `hasLDP_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound`,
  `hasLaplacePrinciple_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound`,
  `hasLaplacePrinciple_of_hasLDP`, `hasLaplacePrinciple_prob_of_hasLDP`,
  `hasLDP_iff_hasLaplacePrinciple`
- `limsup_mul_log_eq_of_tendsto_div_one`, `liminf_mul_log_eq_of_tendsto_div_one`,
  `hasLDP_congr_speed`, `hasLDP_iff_congr_speed`, `tendsto_inv_div_add_one_inv_atTop`,
  `limsup_mul_log_inv_eq_add_one_inv`, `liminf_mul_log_inv_eq_add_one_inv`,
  `hasLDP_inv_iff_add_one_inv`
- `hasLaplacePrinciple_dirac_real`, `not_hasLaplaceUpperBound_dirac_real_shift`,
  `not_hasLipschitzLaplaceLowerBound_dirac_real_shift`, `not_hasLaplaceUpperBound_dirac_real_top`,
  `not_hasLipschitzLaplaceLowerBound_dirac_real_zero`

## References

* Amarjit Budhiraja, Adam Waterbury, Pavlos Zoubouloglou, *Large deviations for empirical
  measures of self-interacting Markov chains*, arXiv:2304.01384 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Topology MeasureTheory Set TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Laplace Infimal Dual and Scaled Negative Log-Laplace Functional -/

section DualAndFunctional

variable {ι X : Type*}

/-- Restricted Laplace infimal variational functional `inf_{x ∈ S, I x < ∞} (F x + I x)` in
`EReal`. -/
noncomputable def laplaceDualOn (S : Set X) (I : X → ℝ≥0∞) (F : X → ℝ) : EReal :=
  sInf ((fun x : X ↦ (F x : EReal) + (I x : EReal)) '' {x ∈ S | I x ≠ ∞})

/-- Definitional expansion of `laplaceDualOn`. -/
theorem laplaceDualOn_def (S : Set X) (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDualOn S I F =
      sInf ((fun x : X ↦ (F x : EReal) + (I x : EReal)) '' {x ∈ S | I x ≠ ∞}) := by rfl

/-- Since `(F x : EReal) + ⊤ = ⊤`, restricting to `{x ∈ S | I x ≠ ∞}` agrees with taking the
infimum of `(F x : EReal) + (I x : EReal)` over all `x ∈ S`. -/
theorem laplaceDualOn_eq_sInf_image (S : Set X) (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDualOn S I F = sInf ((fun x : X ↦ (F x : EReal) + (I x : EReal)) '' S) := by
  refine le_antisymm (le_sInf fun _ ⟨x, hxS, hEq⟩ ↦ ?_)
    (sInf_le_sInf (image_mono fun _ hx ↦ hx.1))
  subst hEq
  by_cases hxI : I x = ∞
  · simp [hxI]
  · exact sInf_le (mem_image_of_mem _ ⟨hxS, hxI⟩)

/-- Over the empty set, the restricted Laplace infimal dual equals `⊤`. -/
@[simp, grind =]
theorem laplaceDualOn_empty (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDualOn (∅ : Set X) I F = ⊤ := by simp [laplaceDualOn]

/-- Over a singleton `{x}`, the restricted Laplace infimal dual equals
`(F x : EReal) + (I x : EReal)`. -/
@[simp]
theorem laplaceDualOn_singleton (x : X) (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDualOn ({x} : Set X) I F = (F x : EReal) + (I x : EReal) := by
  simp [laplaceDualOn_eq_sInf_image]

/-- Duality between `laplaceDualOn` and `varadhanDualOn` under sign flip:
`laplaceDualOn S I F = -varadhanDualOn S I (fun x ↦ -F x)`. -/
theorem laplaceDualOn_eq_neg_varadhanDualOn_neg (S : Set X) (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDualOn S I F = -varadhanDualOn S I (fun x ↦ -F x) := by
  rw [laplaceDualOn_eq_sInf_image, varadhanDualOn_eq_sSup_image]
  have hneg : ∀ x : X, -(((-F x : ℝ) : EReal) - (I x : EReal)) = (F x : EReal) + (I x : EReal) :=
    fun x ↦ by rw [EReal.neg_coe_sub, EReal.coe_neg, sub_eq_add_neg, neg_neg, add_comm]
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg]
    refine sSup_le ?_
    rintro _ ⟨x, hxS, rfl⟩
    exact EReal.le_neg.2 (hneg x ▸ sInf_le (mem_image_of_mem _ hxS))
  · refine le_sInf ?_
    rintro _ ⟨x, hxS, rfl⟩
    dsimp only
    exact EReal.neg_le.2 (by rw [← hneg x, neg_neg]; exact le_sSup (mem_image_of_mem _ hxS))

/-- Antitonicity of `laplaceDualOn` in the domain `S`. -/
theorem laplaceDualOn_anti_set {S T : Set X} (hST : S ⊆ T) (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDualOn T I F ≤ laplaceDualOn S I F := by
  rw [laplaceDualOn_eq_sInf_image, laplaceDualOn_eq_sInf_image]
  exact sInf_le_sInf (image_mono hST)

/-- Pointwise monotonicity of `laplaceDualOn` in `F` on `S`. -/
theorem laplaceDualOn_mono_fun (S : Set X) (I : X → ℝ≥0∞) {F G : X → ℝ}
    (hFG : ∀ x ∈ S, F x ≤ G x) : laplaceDualOn S I F ≤ laplaceDualOn S I G := by
  rw [laplaceDualOn_eq_sInf_image, laplaceDualOn_eq_sInf_image]
  exact le_sInf fun _ ⟨x, hxS, hEq⟩ ↦ hEq ▸ (sInf_le (mem_image_of_mem _ hxS)).trans
    (add_le_add (EReal.coe_le_coe_iff.2 (hFG x hxS)) le_rfl)

/-- Pointwise monotonicity of `laplaceDualOn` in the rate `I` on `S`. -/
theorem laplaceDualOn_mono_rate (S : Set X) {I₁ I₂ : X → ℝ≥0∞}
    (hI : ∀ x ∈ S, I₁ x ≤ I₂ x) (F : X → ℝ) :
    laplaceDualOn S I₁ F ≤ laplaceDualOn S I₂ F := by
  rw [laplaceDualOn_eq_sInf_image, laplaceDualOn_eq_sInf_image]
  exact le_sInf fun _ ⟨x, hxS, hEq⟩ ↦ hEq ▸ (sInf_le (mem_image_of_mem _ hxS)).trans
    (add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hI x hxS)))

/-- Adding a real constant `c` to `F` shifts `laplaceDualOn S I F` by `(c : EReal)`. -/
theorem laplaceDualOn_add_const (S : Set X) (I : X → ℝ≥0∞) (F : X → ℝ) (c : ℝ) :
    laplaceDualOn S I (fun x ↦ F x + c) = laplaceDualOn S I F + (c : EReal) := by
  rw [laplaceDualOn_eq_neg_varadhanDualOn_neg, laplaceDualOn_eq_neg_varadhanDualOn_neg]
  have hfun : (fun x ↦ -(F x + c)) = fun x ↦ -F x + (-c) := funext fun _ ↦ neg_add _ _
  rw [hfun, varadhanDualOn_add_const, EReal.coe_neg, ← sub_eq_add_neg, EReal.neg_sub_coe,
    sub_eq_add_neg, add_comm]

/-- Global Laplace infimal variational functional `inf_{x : X, I x < ∞} (F x + I x)` in `EReal`. -/
noncomputable def laplaceDual (I : X → ℝ≥0∞) (F : X → ℝ) : EReal := laplaceDualOn Set.univ I F

/-- Definitional expansion of `laplaceDual`. -/
theorem laplaceDual_def (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDual I F = laplaceDualOn Set.univ I F := by rfl

/-- `laplaceDual I F` equals the infimum of `(F x : EReal) + (I x : EReal)` over `x : X`. -/
theorem laplaceDual_eq_sInf_range (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDual I F = sInf (Set.range fun x : X ↦ (F x : EReal) + (I x : EReal)) := by
  rw [laplaceDual_def, laplaceDualOn_eq_sInf_image, image_univ]

/-- Sign-flip duality: `laplaceDual I F = -varadhanDual I (fun x ↦ -F x)`. -/
theorem laplaceDual_eq_neg_varadhanDual_neg (I : X → ℝ≥0∞) (F : X → ℝ) :
    laplaceDual I F = -varadhanDual I (fun x ↦ -F x) := by
  rw [laplaceDual_def, varadhanDual_def]; exact laplaceDualOn_eq_neg_varadhanDualOn_neg Set.univ I F

/-- Pointwise monotonicity of `laplaceDual` in `F`. -/
theorem laplaceDual_mono_fun (I : X → ℝ≥0∞) {F G : X → ℝ} (hFG : ∀ x, F x ≤ G x) :
    laplaceDual I F ≤ laplaceDual I G := laplaceDualOn_mono_fun Set.univ I fun x _ ↦ hFG x

/-- Pointwise monotonicity of `laplaceDual` in the rate function `I`. -/
theorem laplaceDual_mono_rate {I₁ I₂ : X → ℝ≥0∞} (hI : ∀ x, I₁ x ≤ I₂ x) (F : X → ℝ) :
    laplaceDual I₁ F ≤ laplaceDual I₂ F := laplaceDualOn_mono_rate Set.univ (fun x _ ↦ hI x) F

/-- Adding a real constant `c` to `F` shifts `laplaceDual I F` by `(c : EReal)`. -/
@[simp]
theorem laplaceDual_add_const (I : X → ℝ≥0∞) (F : X → ℝ) (c : ℝ) :
    laplaceDual I (fun x ↦ F x + c) = laplaceDual I F + (c : EReal) :=
  laplaceDualOn_add_const Set.univ I F c

/-- For the Dirac indicator rate vanishing only at `x₀`, `laplaceDual` evaluates `F` at `x₀`. -/
@[simp, grind =]
theorem laplaceDual_indicator_compl_singleton (x₀ : X) (F : X → ℝ) :
    laplaceDual (Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) F = (F x₀ : EReal) := by
  rw [laplaceDual_eq_neg_varadhanDual_neg, varadhanDual_indicator_compl_singleton, EReal.coe_neg,
    neg_neg]

/-- **Scaled negative log-Laplace functional**
`-ε * log (∫⁻ x, ENNReal.ofReal (exp (-F x / ε)) ∂μ)` in `EReal`. -/
noncomputable def scaledNegLogLaplace [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    (F : X → ℝ) : EReal :=
  -(((ε : ℝ) : EReal) * ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (-F x / (ε : ℝ))) ∂μ))

/-- Definitional expansion of `scaledNegLogLaplace`. -/
theorem scaledNegLogLaplace_def [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X) (F : X → ℝ) :
    scaledNegLogLaplace ε μ F = -(((ε : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (-F x / (ε : ℝ))) ∂μ)) := by rfl

private lemma integrable_exp_neg_div [MeasurableSpace X] {ε : ℝ≥0} (hε : 0 < ε) (μ : Measure X)
    [IsFiniteMeasure μ] {F : X → ℝ} (hFm : AEMeasurable F μ) {C : ℝ}
    (hFb : ∀ x, |F x| ≤ C) :
    Integrable (fun x ↦ Real.exp (-F x / (ε : ℝ))) μ :=
  (integrable_const (Real.exp (|C| / (ε : ℝ)))).mono'
    (Real.continuous_exp.measurable.comp_aemeasurable (hFm.neg.div_const _)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      refine (le_abs_self _).trans ((abs_div _ _).trans_le ?_)
      rw [abs_of_pos (NNReal.coe_pos.2 hε)]
      exact div_le_div_of_nonneg_right
        ((abs_neg (F x)).trans_le ((hFb x).trans (le_abs_self C))) (NNReal.coe_nonneg _))

/-- For a finite measure `μ`, `0 < ε`, and bounded measurable `F`, `scaledNegLogLaplace ε μ F`
rewrites via the Bochner integral `∫ x, Real.exp (-F x / ε) ∂μ`. -/
theorem scaledNegLogLaplace_eq_neg_mul_log_ofReal_integral [MeasurableSpace X] {ε : ℝ≥0}
    (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {F : X → ℝ} (hFm : AEMeasurable F μ)
    {C : ℝ} (hFb : ∀ x, |F x| ≤ C) :
    scaledNegLogLaplace ε μ F =
      -(((ε : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (∫ x, Real.exp (-F x / (ε : ℝ)) ∂μ))) := by
  rw [scaledNegLogLaplace_def, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_div hε μ hFm hFb) (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]

/-- When `μ` is a probability measure, `0 < ε`, and `F` is bounded and measurable,
`∫ exp (-F / ε) ∂μ > 0`, so `scaledNegLogLaplace ε μ F` equals the coerced real expression
`((-(ε : ℝ) * Real.log (∫ x, Real.exp (-F x / (ε : ℝ)) ∂μ) : ℝ) : EReal)`. -/
theorem scaledNegLogLaplace_eq_coe_neg_mul_log_integral [MeasurableSpace X] {ε : ℝ≥0}
    (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {F : X → ℝ} (hFm : AEMeasurable F μ)
    {C : ℝ} (hFb : ∀ x, |F x| ≤ C) :
    scaledNegLogLaplace ε μ F =
      ((-(ε : ℝ) * Real.log (∫ x, Real.exp (-F x / (ε : ℝ)) ∂μ) : ℝ) : EReal) := by
  rw [scaledNegLogLaplace_eq_neg_mul_log_ofReal_integral hε μ hFm hFb]
  have hint := integrable_exp_neg_div hε μ hFm hFb
  have hlow : ∀ x, Real.exp (-|C| / (ε : ℝ)) ≤ Real.exp (-F x / (ε : ℝ)) := fun x ↦ by
    rw [Real.exp_le_exp]
    have h1 : |-F x / (ε : ℝ)| ≤ |C| / (ε : ℝ) := by
      rw [abs_div, abs_neg, abs_of_pos (NNReal.coe_pos.2 hε)]
      exact div_le_div_of_nonneg_right ((hFb x).trans (le_abs_self C)) (NNReal.coe_nonneg _)
    linarith [(abs_le.1 h1).1, neg_div (ε : ℝ) |C|]
  have hpos : 0 < ∫ x, Real.exp (-F x / (ε : ℝ)) ∂μ := by
    have hle := integral_mono (integrable_const (Real.exp (-|C| / (ε : ℝ)))) hint hlow
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_neg, neg_mul]

/-- Shifting `F` by a real constant `c` shifts `scaledNegLogLaplace ε μ F` by `(c : EReal)`
whenever `0 < ε`. -/
theorem scaledNegLogLaplace_add_const [MeasurableSpace X] {ε : ℝ≥0} (hε : 0 < ε)
    (μ : Measure X) (F : X → ℝ) (c : ℝ) :
    scaledNegLogLaplace ε μ (fun x ↦ F x + c) = scaledNegLogLaplace ε μ F + (c : EReal) := by
  have he_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hfun : (fun x ↦ ENNReal.ofReal (Real.exp (-(F x + c) / (ε : ℝ)))) =
      fun x ↦ ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) *
        ENNReal.ofReal (Real.exp (-F x / (ε : ℝ))) := funext fun x ↦ by
    rw [neg_add, add_comm (-F x) (-c), add_div, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [scaledNegLogLaplace_def, scaledNegLogLaplace_def, hfun,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.log_mul_add,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 he_real.le) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ _ he_real.ne', EReal.coe_neg, add_comm (-(c : EReal)),
    ← sub_eq_add_neg, EReal.neg_sub_coe, sub_eq_add_neg, add_comm]

/-- At `F = 0` for a probability measure `μ`, `scaledNegLogLaplace ε μ 0 = 0`. -/
@[simp, grind =]
theorem scaledNegLogLaplace_zero [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    scaledNegLogLaplace ε μ (fun _ ↦ 0) = 0 := by
  simp [scaledNegLogLaplace_def, measure_univ]

/-! ### 2. Laplace Principle Predicates -/

/-- **Laplace Upper Bound** (corresponding to the closed-set LDP upper bound): for every bounded
continuous `F : X →ᵇ ℝ`, `laplaceDual I F ≤ liminf (scaledNegLogLaplace (ε i) (μ i) F) l`
(equivalently, `limsup (-scaledNegLogLaplace) ≤ -laplaceDual I F`). -/
def HasLaplaceUpperBound [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop :=
  ∀ F : X →ᵇ ℝ, laplaceDual I F ≤ liminf (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l

/-- Definitional unfolding of `HasLaplaceUpperBound`. -/
theorem hasLaplaceUpperBound_def [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) :
    HasLaplaceUpperBound l ε μ I ↔
      ∀ F : X →ᵇ ℝ, laplaceDual I F ≤ liminf (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l := .rfl

/-- **Laplace Lower Bound** (corresponding to the open-set LDP lower bound): for every bounded
continuous `F : X →ᵇ ℝ`, `limsup (scaledNegLogLaplace (ε i) (μ i) F) l ≤ laplaceDual I F`. -/
def HasLaplaceLowerBound [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop :=
  ∀ F : X →ᵇ ℝ, limsup (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l ≤ laplaceDual I F

/-- Definitional unfolding of `HasLaplaceLowerBound`. -/
theorem hasLaplaceLowerBound_def [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) :
    HasLaplaceLowerBound l ε μ I ↔
      ∀ F : X →ᵇ ℝ, limsup (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l ≤ laplaceDual I F := .rfl

/-- **Lipschitz Laplace Lower Bound**: the Laplace lower bound restricted to bounded Lipschitz
functions `F : X →ᵇ ℝ`. -/
def HasLipschitzLaplaceLowerBound [PseudoMetricSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop :=
  ∀ F : X →ᵇ ℝ, (∃ K : ℝ≥0, LipschitzWith K F) →
    limsup (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l ≤ laplaceDual I F

/-- Definitional unfolding of `HasLipschitzLaplaceLowerBound`. -/
theorem hasLipschitzLaplaceLowerBound_def [PseudoMetricSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) :
    HasLipschitzLaplaceLowerBound l ε μ I ↔
      ∀ F : X →ᵇ ℝ, (∃ K : ℝ≥0, LipschitzWith K F) →
        limsup (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l ≤ laplaceDual I F := .rfl

/-- `HasLaplaceLowerBound` immediately implies `HasLipschitzLaplaceLowerBound`. -/
theorem HasLaplaceLowerBound.hasLipschitzLaplaceLowerBound [PseudoMetricSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLaplaceLowerBound l ε μ I) : HasLipschitzLaplaceLowerBound l ε μ I := fun F _ ↦ h F

/-- **The Dupuis–Ellis Laplace Principle**: for every bounded continuous `F : X →ᵇ ℝ`,
`scaledNegLogLaplace (ε i) (μ i) F` converges along `l` to `laplaceDual I F`. -/
def HasLaplacePrinciple [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop :=
  ∀ F : X →ᵇ ℝ, Tendsto (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l (𝓝 (laplaceDual I F))

/-- Definitional unfolding of `HasLaplacePrinciple`. -/
theorem hasLaplacePrinciple_def [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) :
    HasLaplacePrinciple l ε μ I ↔
      ∀ F : X →ᵇ ℝ,
        Tendsto (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l (𝓝 (laplaceDual I F)) := .rfl

/-- `HasLaplacePrinciple` implies `HasLaplaceUpperBound`. -/
theorem HasLaplacePrinciple.hasLaplaceUpperBound [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLaplacePrinciple l ε μ I) : HasLaplaceUpperBound l ε μ I := fun F ↦ by
  rcases eq_or_neBot l with rfl | _ <;> [simp; exact (h F).liminf_eq.symm.le]

/-- `HasLaplacePrinciple` implies `HasLaplaceLowerBound`. -/
theorem HasLaplacePrinciple.hasLaplaceLowerBound [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLaplacePrinciple l ε μ I) : HasLaplaceLowerBound l ε μ I := fun F ↦ by
  rcases eq_or_neBot l with rfl | _ <;> [simp; exact (h F).limsup_eq.le]

/-- Along any filter `l`, `HasLaplacePrinciple l ε μ I` holds if and only if both
`HasLaplaceUpperBound l ε μ I` and `HasLaplaceLowerBound l ε μ I` hold. -/
theorem hasLaplacePrinciple_iff_upper_and_lower [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} :
    HasLaplacePrinciple l ε μ I ↔
      HasLaplaceUpperBound l ε μ I ∧ HasLaplaceLowerBound l ε μ I := by
  refine ⟨fun h ↦ ⟨h.hasLaplaceUpperBound, h.hasLaplaceLowerBound⟩, fun ⟨hup, hlow⟩ F ↦ ?_⟩
  rcases eq_or_neBot l with rfl | _
  · simp
  · have hls : liminf (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l ≤
        limsup (fun i ↦ scaledNegLogLaplace (ε i) (μ i) F) l := liminf_le_limsup
    exact tendsto_of_liminf_eq_limsup (le_antisymm (hls.trans (hlow F)) (hup F))
      (le_antisymm (hlow F) ((hup F).trans hls))

end DualAndFunctional

/-! ### 3. Dupuis–Ellis / Budhiraja–Dupuis One-Sided Bounds and Full Equivalence -/

section Equivalence

variable {ι X : Type*}

private lemma exists_lipschitz_bcf_cutoff [PseudoMetricSpace X] (S : Set X) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ g : X →ᵇ ℝ, (∃ K : ℝ≥0, LipschitzWith K g) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ M) ∧ (∀ x ∈ S, g x = 0) ∧
      (∀ x, x ∉ Metric.thickening δ S → g x = M) := by
  let θ : X →ᵇ ℝ≥0 := thickenedIndicator hδ S
  have hbnd : ∀ x, 0 ≤ 1 - (θ x : ℝ) ∧ 1 - (θ x : ℝ) ≤ 1 := fun x ↦
    ⟨sub_nonneg.2 (by exact_mod_cast thickenedIndicator_le_one hδ S x),
      sub_le_self _ (θ x).val_nonneg⟩
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ M * (1 - (θ x : ℝ)),
      continuous_const.mul (continuous_const.sub (NNReal.continuous_coe.comp θ.continuous))⟩
    M (fun x y ↦ by
      change |M * (1 - (θ x : ℝ)) - M * (1 - (θ y : ℝ))| ≤ M
      rw [abs_le]
      exact ⟨by nlinarith [(hbnd x).1, (hbnd y).2], by nlinarith [(hbnd x).2, (hbnd y).1]⟩)
  refine ⟨g, ⟨M.toNNReal * δ.toNNReal⁻¹, lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_⟩,
    fun x ↦ ⟨mul_nonneg hM (hbnd x).1, (mul_le_mul_of_nonneg_left (hbnd x).2 hM).trans_eq
      (mul_one M)⟩,
    fun x hxS ↦ by change M * (1 - (thickenedIndicator hδ S x : ℝ)) = 0
                   simp [thickenedIndicator_one hδ S hxS],
    fun x hxout ↦ by change M * (1 - (thickenedIndicator hδ S x : ℝ)) = M
                     simp [thickenedIndicator_zero hδ S hxout]⟩
  have hθ := (lipschitzWith_iff_dist_le_mul.1 (lipschitzWith_thickenedIndicator hδ S)) x y
  rw [NNReal.dist_eq] at hθ
  change |M * (1 - (θ x : ℝ)) - M * (1 - (θ y : ℝ))| ≤
    ((M.toNNReal * δ.toNNReal⁻¹ : ℝ≥0) : ℝ) * dist x y
  rw [show M * (1 - (θ x : ℝ)) - M * (1 - (θ y : ℝ)) = -M * ((θ x : ℝ) - (θ y : ℝ)) by ring,
    abs_mul, abs_neg, abs_of_nonneg hM, NNReal.coe_mul, Real.coe_toNNReal M hM, mul_assoc]
  exact mul_le_mul_of_nonneg_left hθ hM

/-- **One-sided Laplace Upper Bound → Closed-Set LDP Upper Bound**
. On a Borel-open pseudometric space, if `I` is a good
rate function, `0 < ε i` and `μ i univ ≤ 1` eventually along `l`, and `HasLaplaceUpperBound l ε μ I`
holds, then every closed set `F ⊆ X` satisfies `limsup (ε i * log (μ i F)) ≤ -(⨅ x ∈ F, I x)`. -/
theorem HasLaplaceUpperBound.limsup_mul_log_closed_le [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} (hμ_univ : ∀ᶠ i in l, μ i Set.univ ≤ 1)
    {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) (hup : HasLaplaceUpperBound l ε μ I)
    {F : Set X} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
      -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) := by
  rcases eq_or_neBot l with rfl | _
  · simp
  rcases F.eq_empty_or_nonempty with rfl | _
  · have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅)) =ᶠ[l]
        fun _ ↦ (⊥ : EReal) := hε_pos.mono fun i hi ↦ by
      simp only [measure_empty, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))
    rw [limsup_congr hEq, limsup_const_bot]
    exact bot_le
  have hle_zero : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤ 0 :=
    (limsup_le_limsup (hμ_univ.mono fun i hi ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
        (ENNReal.log_le_zero_iff.2 ((measure_mono (subset_univ F)).trans hi)))).trans_eq
      (limsup_const 0)
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases lt_or_ge (-z) 0 with hzn | hz0
  · exact hle_zero.trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le
  · set M : ℝ := -z
    have hM_lt : ENNReal.ofReal M < ⨅ x ∈ F, I x := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hz0]
      change ((-z : ℝ) : EReal) < ((⨅ x ∈ F, I x : ℝ≥0∞) : EReal)
      rw [EReal.coe_neg]; simpa using EReal.neg_lt_neg_iff.2 hz
    have hK : IsCompact {x : X | I x ≤ ENNReal.ofReal M} :=
      hI.isCompact_sublevel _ ENNReal.ofReal_ne_top
    have hdisj : Disjoint {x : X | I x ≤ ENNReal.ofReal M} F :=
      Set.disjoint_left.2 fun x hx hxF ↦ not_lt_of_ge ((biInf_le _ hxF).trans hx) hM_lt
    obtain ⟨δ, hδ_pos, hdisj_δ⟩ := hdisj.exists_thickenings hK hF
    obtain ⟨g, -, hg_bnd, hg_F, hg_out⟩ := exists_lipschitz_bcf_cutoff F hz0 hδ_pos
    have hdual_ge : (M : EReal) ≤ laplaceDual I g := by
      rw [laplaceDual_eq_sInf_range]
      refine le_sInf ?_
      rintro _ ⟨x, rfl⟩
      by_cases hx_th : x ∈ Metric.thickening δ F
      · have hxI : ENNReal.ofReal M < I x := by
          by_contra hle
          exact Set.disjoint_left.1 hdisj_δ
            (Metric.self_subset_thickening hδ_pos _ (not_lt.1 hle)) hx_th
        have hMI : (M : EReal) ≤ (I x : EReal) := by
          have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.2 hxI.le
          rwa [EReal.coe_ennreal_ofReal, max_eq_left hz0] at h1
        exact (zero_add (M : EReal)) ▸ add_le_add (EReal.coe_nonneg.2 (hg_bnd x).1) hMI
      · dsimp only
        rw [hg_out x hx_th]
        exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
    have hpt : ∀ᶠ i in l,
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i F) ≤ -scaledNegLogLaplace (ε i) (μ i) g :=
      hε_pos.mono fun i _ ↦ by
        rw [scaledNegLogLaplace_def, neg_neg]
        refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
          (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
        have hconst : μ i F = ∫⁻ _ in F, (1 : ℝ≥0∞) ∂μ i := by simp
        refine hconst.trans_le ((setLIntegral_mono' hF.measurableSet fun x hxF ↦ ?_).trans
          (setLIntegral_le_lintegral _ _))
        simp [hg_F x hxF]
    refine (limsup_le_limsup hpt).trans (EReal.limsup_neg.trans_le ?_)
    simpa [M, EReal.coe_neg] using EReal.neg_le_neg_iff.2 (hdual_ge.trans (hup g))

/-- Probability-measure specialization of `HasLaplaceUpperBound.limsup_mul_log_closed_le`. -/
theorem HasLaplaceUpperBound.limsup_mul_log_closed_le_prob [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) (hup : HasLaplaceUpperBound l ε μ I)
    {F : Set X} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
      -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) :=
  hup.limsup_mul_log_closed_le hε_pos (Eventually.of_forall fun _ ↦ prob_le_one) hI hF

/-- **One-sided Lipschitz Laplace Lower Bound → Open-Set LDP Lower Bound**
. On a Borel-open pseudometric space with
`ε → 0`, `0 < ε i` eventually, and `μ i univ ≤ 1` eventually along `l`, if
`HasLipschitzLaplaceLowerBound l ε μ I` holds (requiring neither lower semicontinuity nor goodness
of `I`), then every open set `G ⊆ X` satisfies `-(⨅ x ∈ G, I x) ≤ liminf (ε i * log (μ i G))`. -/
theorem HasLipschitzLaplaceLowerBound.liminf_mul_log_open_ge [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    (hμ_univ : ∀ᶠ i in l, μ i Set.univ ≤ 1) {I : X → ℝ≥0∞}
    (hlow : HasLipschitzLaplaceLowerBound l ε μ I) {G : Set X} (hG : IsOpen G) :
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  rcases eq_or_neBot l with rfl | _
  · simp
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  refine le_iInf fun x₀ ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hx₀G ↦ EReal.neg_le.1 ?_
  rcases eq_top_or_lt_top (I x₀) with htop | _
  · simp [htop]
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.1 hG x₀ hx₀G
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  obtain ⟨z', hz_z', hz'_I⟩ := EReal.exists_between_coe_real hz
  have hr_pos : 0 < -z' := EReal.coe_pos.1 (lt_of_le_of_lt (EReal.coe_ennreal_nonneg _)
    (by rw [EReal.coe_neg]; simpa using EReal.neg_lt_neg_iff.2 hz'_I))
  set M : ℝ := -z' + 1
  obtain ⟨g, hg_lip, hg_bnd, hg_zero, hg_out⟩ :=
    exists_lipschitz_bcf_cutoff {x₀} (by dsimp [M]; linarith : 0 ≤ M) hδ_pos
  have hg_Gc : ∀ y ∈ Gᶜ, g y = M := fun y hyGc ↦ hg_out y fun hy_th ↦ hyGc (hball_sub (by
    rwa [Metric.thickening_singleton] at hy_th))
  have hdual_le : laplaceDual I g ≤ (I x₀ : EReal) := by
    rw [laplaceDual_eq_sInf_range]
    exact (sInf_le (mem_range_self x₀)).trans_eq (by simp [hg_zero x₀ (mem_singleton x₀)])
  have hliminf_ge : -(I x₀ : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (-g y / (ε i : ℝ))) ∂μ i)) l := by
    have h1 : -limsup (fun i ↦ scaledNegLogLaplace (ε i) (μ i) g) l =
        liminf (fun i ↦ -scaledNegLogLaplace (ε i) (μ i) g) l := EReal.liminf_neg.symm
    have h2 : (fun i ↦ -scaledNegLogLaplace (ε i) (μ i) g) =
        fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (-g y / (ε i : ℝ))) ∂μ i) :=
      funext fun _ ↦ neg_neg _
    exact (EReal.neg_le_neg_iff.2 ((hlow g hg_lip).trans hdual_le)).trans_eq (h1.trans (by rw [h2]))
  have hint_bound : ∀ᶠ i in l,
      ∫⁻ y, ENNReal.ofReal (Real.exp (-g y / (ε i : ℝ))) ∂μ i ≤
        μ i G + ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) :=
    (hε_pos.and hμ_univ).mono fun i ⟨_, hi_univ⟩ ↦ by
      rw [← lintegral_add_compl _ hG.measurableSet]
      refine add_le_add ?_ ?_
      · have hcG : ∫⁻ _ in G, (1 : ℝ≥0∞) ∂μ i = μ i G := by simp
        refine (setLIntegral_mono' hG.measurableSet fun y _ ↦ ?_).trans_eq hcG
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (by linarith [(hg_bnd y).1]) (NNReal.coe_nonneg _)))
      · have hconst : ∫⁻ _ in Gᶜ, ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) ∂μ i =
            ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) * μ i Gᶜ := by simp
        exact (setLIntegral_mono' hG.isClosed_compl.measurableSet fun y hy ↦ by
          rw [hg_Gc y hy]).trans
          (hconst.trans_le (mul_le_of_le_one_right' ((measure_mono (subset_univ _)).trans hi_univ)))
  have hc : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hε).mul_const (Real.log 2)
  have hzz' : z < z' := EReal.coe_lt_coe_iff.1 hz_z'
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hε_pos, hint_bound,
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hz'_I hliminf_ge),
    (tendsto_order.1 hc).2 _
      (lt_min (by linarith : 0 < (z' - z) / 2) (by norm_num : 0 < (1 : ℝ) / 2))]
    with i hi hsum hi1 hi2
  set c_i : ℝ := (ε i : ℝ) * Real.log 2
  have hexp_log : ((ε i : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (Real.exp (-M / (ε i : ℝ)))) = ((-M : ℝ) : EReal) := by
    have he_real : (0 : ℝ) < (ε i : ℝ) := NNReal.coe_pos.2 hi
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
      mul_div_cancel₀ _ he_real.ne']
  have hstep : (z' : EReal) < (c_i : EReal) +
      max (((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) ((-M : ℝ) : EReal) := by
    refine lt_of_lt_of_le hi1 ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone hsum)
      (by exact_mod_cast (ε i).val_nonneg)).trans ?_)
    have h2 := mul_log_add_le_coe_add_max (ε i) (μ i G)
      (ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))))
    rwa [hexp_log] at h2
  rcases le_total (((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) ((-M : ℝ) : EReal) with hle | hle
  · rw [max_eq_right hle] at hstep
    exact absurd (lt_trans hstep (by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [M]
                                     linarith [lt_of_lt_of_le hi2 (min_le_right _ _)]))
      (lt_irrefl _)
  · rw [max_eq_left hle] at hstep
    have hgood : (c_i : EReal) + (z : EReal) < (z' : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [lt_of_lt_of_le hi2 (min_le_left _ _)]
    exact le_of_not_gt fun hcontr ↦
      not_le_of_gt (lt_trans hgood hstep) (add_le_add_right hcontr.le (c_i : EReal))

/-- Probability-measure specialization of
`HasLipschitzLaplaceLowerBound.liminf_mul_log_open_ge`. -/
theorem HasLipschitzLaplaceLowerBound.liminf_mul_log_open_ge_prob [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (hlow : HasLipschitzLaplaceLowerBound l ε μ I) {G : Set X} (hG : IsOpen G) :
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l :=
  hlow.liminf_mul_log_open_ge hε hε_pos (Eventually.of_forall fun _ ↦ prob_le_one) hG

/-- Corollary of `HasLipschitzLaplaceLowerBound.liminf_mul_log_open_ge` for `HasLaplaceLowerBound`
over all bounded continuous functions. -/
theorem HasLaplaceLowerBound.liminf_mul_log_open_ge [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} (hμ_univ : ∀ᶠ i in l, μ i Set.univ ≤ 1)
    {I : X → ℝ≥0∞} (hlow : HasLaplaceLowerBound l ε μ I) {G : Set X} (hG : IsOpen G) :
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l :=
  hlow.hasLipschitzLaplaceLowerBound.liminf_mul_log_open_ge hε hε_pos hμ_univ hG

/-- **Dupuis–Ellis / Budhiraja–Dupuis Sufficiency Theorem: Laplace Upper Bound + Lipschitz Laplace
Lower Bound ⇒ Full LDP.** Under a good rate function `I` on a Borel-open pseudometric space with
`ε → 0`, `0 < ε i` eventually, and `μ i univ ≤ 1` eventually (in particular for probability
measures), `HasLaplaceUpperBound l ε μ I` together with `HasLipschitzLaplaceLowerBound l ε μ I`
implies `HasLDP l ε μ I`. -/
theorem hasLDP_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    (hμ_univ : ∀ᶠ i in l, μ i Set.univ ≤ 1) {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    (hup : HasLaplaceUpperBound l ε μ I) (hlow : HasLipschitzLaplaceLowerBound l ε μ I) :
    HasLDP l ε μ I where
  lowerSemicontinuous := hI.lowerSemicontinuous
  lower_bound _ hG := hlow.liminf_mul_log_open_ge hε hε_pos hμ_univ hG
  upper_bound _ hF := hup.limsup_mul_log_closed_le hε_pos hμ_univ hI hF

/-- **Varadhan-to-Laplace Direction (`HasLDP → HasLaplacePrinciple`).** On any topological space
with open sets measurable, if `μ` satisfies `HasLDP l ε μ I` with `ε → 0`, `0 < ε i` eventually,
and `limsup (ε i * log (μ i univ)) ≤ 0`, then `μ` satisfies `HasLaplacePrinciple l ε μ I` (without
requiring `I` to be good or `X` to be metrizable). -/
theorem hasLaplacePrinciple_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0) :
    HasLaplacePrinciple l ε μ I := fun F ↦ by
  rcases eq_or_neBot l with rfl | _
  · simp
  · rw [laplaceDual_eq_neg_varadhanDual_neg]
    exact continuous_neg.continuousAt.tendsto.comp
      (h.tendsto_varadhan_boundedContinuous hε hε_pos hμ_univ (-F))

/-- Probability-measure specialization of `hasLaplacePrinciple_of_hasLDP`. -/
theorem hasLaplacePrinciple_prob_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) :
    HasLaplacePrinciple l ε μ I := by
  rcases eq_or_neBot l with rfl | _
  · intro _; simp
  · exact hasLaplacePrinciple_of_hasLDP hε hε_pos h (by
      have h0 : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [measure_univ]
      rw [h0, limsup_const])

/-- **Lipschitz Upgrade for the Laplace Principle.** Under a good rate function `I` on a Borel-open
pseudometric space with `ε → 0`, `0 < ε i` eventually, and `μ i univ ≤ 1` eventually along `l`,
`HasLaplaceUpperBound l ε μ I` combined with the Lipschitz-only
`HasLipschitzLaplaceLowerBound l ε μ I` upgrades automatically to the full `HasLaplacePrinciple`
(and hence `HasLaplaceLowerBound`) for *all* bounded continuous functions `F : X →ᵇ ℝ`. -/
theorem hasLaplacePrinciple_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} (hμ_univ : ∀ᶠ i in l, μ i Set.univ ≤ 1) {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (hup : HasLaplaceUpperBound l ε μ I)
    (hlow : HasLipschitzLaplaceLowerBound l ε μ I) :
    HasLaplacePrinciple l ε μ I := by
  rcases eq_or_neBot l with rfl | _
  · intro _; simp
  · have hldp :=
      hasLDP_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound hε hε_pos hμ_univ hI hup hlow
    have hsup_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0 :=
      (limsup_le_limsup (hμ_univ.mono fun i hi ↦
        mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
          (ENNReal.log_le_zero_iff.2 hi))).trans_eq (limsup_const 0)
    exact hasLaplacePrinciple_of_hasLDP hε hε_pos hldp hsup_univ

/-- **Equivalence of the Large Deviation Principle and the Laplace Principle**
. On a Borel-open pseudometric space, for any good rate
function `I: X → ℝ≥0∞`, speed `ε → 0` with `0 < ε i` eventually, and family of probability
measures `μ i`, `HasLDP l ε μ I` holds if and only if `HasLaplacePrinciple l ε μ I` holds. -/
theorem hasLDP_iff_hasLaplacePrinciple [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) :
    HasLDP l ε μ I ↔ HasLaplacePrinciple l ε μ I :=
  ⟨fun h ↦ hasLaplacePrinciple_prob_of_hasLDP hε hε_pos h, fun h ↦
    hasLDP_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound hε hε_pos
      (Eventually.of_forall fun _ ↦ prob_le_one) hI h.hasLaplaceUpperBound
      h.hasLaplaceLowerBound.hasLipschitzLaplaceLowerBound⟩

end Equivalence

/-! ### 4. Asymptotic Speed-Ratio Invariance (`n⁻¹` vs `(n + 1)⁻¹`) -/

section SpeedInvariance

variable {ι X : Type*}

private lemma mul_eq_div_mul {e e' : ℝ≥0} (he : 0 < e) (x : EReal) :
    ((e' : ℝ) : EReal) * x = (((e' : ℝ) / (e : ℝ) : ℝ) : EReal) * (((e : ℝ) : EReal) * x) := by
  rw [← mul_assoc, ← EReal.coe_mul, div_mul_cancel₀ _ (NNReal.coe_pos.2 he).ne']

private lemma limsup_mul_le_of_tendsto_div_one {l : Filter ι} {ε ε' : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε'_pos : ∀ᶠ i in l, 0 < ε' i)
    (hratio : Tendsto (fun i ↦ (ε' i : ℝ) / (ε i : ℝ)) l (𝓝 1))
    (u : ι → EReal) :
    limsup (fun i ↦ ((ε' i : ℝ) : EReal) * u i) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * u i) l := by
  rcases eq_or_neBot l with rfl | _
  · simp
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  obtain ⟨y, hy_gt, hyz⟩ := EReal.exists_between_coe_real hz
  have hyz_real : y < z := EReal.coe_lt_coe_iff.1 hyz
  by_cases hz0 : 0 ≤ z
  · by_cases hz_eq : z = 0
    · subst hz_eq
      refine (limsup_le_limsup ?_).trans_eq (limsup_const (0 : EReal))
      filter_upwards [hε_pos, (tendsto_order.1 hratio).1 0 zero_lt_one,
        eventually_lt_of_limsup_lt hy_gt] with i hi hrat hi_u
      rw [mul_eq_div_mul hi]
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 hrat.le)
        (hi_u.le.trans (EReal.coe_le_coe_iff.2 hyz_real.le))
    · have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz_eq)
      set y₁ : ℝ := max (z / 2) ((y + z) / 2)
      have hy1_pos : 0 < y₁ := lt_of_lt_of_le (half_pos hz_pos) (le_max_left _ _)
      have hy_lt_y1 : limsup (fun i ↦ ((ε i : ℝ) : EReal) * u i) l < (y₁ : EReal) :=
        lt_of_lt_of_le hy_gt (EReal.coe_le_coe_iff.2
          (le_trans (by linarith : y ≤ (y + z) / 2) (le_max_right _ _)))
      have hc_gt : 1 < z / y₁ := (one_lt_div hy1_pos).2 (max_lt (half_lt_self hz_pos) (by linarith))
      refine (limsup_le_limsup ?_).trans_eq (limsup_const (z : EReal))
      filter_upwards [hε_pos, hε'_pos, (tendsto_order.1 hratio).2 (z / y₁) hc_gt,
        eventually_lt_of_limsup_lt hy_lt_y1] with i hi hi' hrat hi_u
      rw [mul_eq_div_mul hi]
      rcases le_or_gt (((ε i : ℝ) : EReal) * u i) 0 with hnonpos | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos
          (EReal.coe_nonneg.2 (div_pos (NNReal.coe_pos.2 hi') (NNReal.coe_pos.2 hi)).le)
          hnonpos).trans (EReal.coe_nonneg.2 hz0)
      · refine (mul_le_mul (EReal.coe_le_coe_iff.2 hrat.le) hi_u.le hpos.le
          (EReal.coe_nonneg.2 (lt_trans zero_lt_one hc_gt).le)).trans ?_
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff, div_mul_cancel₀ _ hy1_pos.ne']
  · push Not at hz0
    have hy_neg : y < 0 := hyz_real.trans hz0
    have hc_pos : 0 < z / y := div_pos_of_neg_of_neg hz0 hy_neg
    have hc_lt : z / y < 1 := (div_lt_one_of_neg hy_neg).2 hyz_real
    refine (limsup_le_limsup ?_).trans_eq (limsup_const (z : EReal))
    filter_upwards [hε_pos, (tendsto_order.1 hratio).1 (z / y) hc_lt,
      eventually_lt_of_limsup_lt hy_gt] with i hi hrat hi_u
    rw [mul_eq_div_mul hi]
    refine (mul_le_mul_of_nonneg_left hi_u.le
      (EReal.coe_nonneg.2 (lt_trans hc_pos hrat).le)).trans ?_
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h3 : (z / y) * (-y) < ((ε' i : ℝ) / (ε i : ℝ)) * (-y) :=
      mul_lt_mul_of_pos_right hrat (neg_pos.2 hy_neg)
    linarith [div_mul_cancel₀ z hy_neg.ne]

private lemma tendsto_div_symm_of_tendsto_div_one {l : Filter ι} {ε ε' : ι → ℝ≥0}
    (hratio : Tendsto (fun i ↦ (ε' i : ℝ) / (ε i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i ↦ (ε i : ℝ) / (ε' i : ℝ)) l (𝓝 1) := by
  simpa only [inv_one, inv_div] using hratio.inv₀ one_ne_zero

/-- **Asymptotic Speed-Ratio Invariance for `limsup`.**
If `ε` and `ε'` are eventually positive along `l` and `(ε' i: ℝ) / (ε i: ℝ) → 1`, then
`limsup (ε' i * log (a i)) = limsup (ε i * log (a i))` in `EReal` for every `a: ι → ℝ≥0∞`. -/
theorem limsup_mul_log_eq_of_tendsto_div_one {l : Filter ι} {ε ε' : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε'_pos : ∀ᶠ i in l, 0 < ε' i)
    (hratio : Tendsto (fun i ↦ (ε' i : ℝ) / (ε i : ℝ)) l (𝓝 1)) (a : ι → ℝ≥0∞) :
    limsup (fun i ↦ ((ε' i : ℝ) : EReal) * ENNReal.log (a i)) l =
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l :=
  le_antisymm (limsup_mul_le_of_tendsto_div_one hε_pos hε'_pos hratio _)
    (limsup_mul_le_of_tendsto_div_one hε'_pos hε_pos
      (tendsto_div_symm_of_tendsto_div_one hratio) _)

/-- **Asymptotic Speed-Ratio Invariance for `liminf`.**
If `ε` and `ε'` are eventually positive along `l` and `(ε' i: ℝ) / (ε i: ℝ) → 1`, then
`liminf (ε' i * log (a i)) = liminf (ε i * log (a i))` in `EReal` for every `a: ι → ℝ≥0∞`. -/
theorem liminf_mul_log_eq_of_tendsto_div_one {l : Filter ι} {ε ε' : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε'_pos : ∀ᶠ i in l, 0 < ε' i)
    (hratio : Tendsto (fun i ↦ (ε' i : ℝ) / (ε i : ℝ)) l (𝓝 1)) (a : ι → ℝ≥0∞) :
    liminf (fun i ↦ ((ε' i : ℝ) : EReal) * ENNReal.log (a i)) l =
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l := by
  have hneg : ∀ e : ι → ℝ≥0,
      liminf (fun i ↦ ((e i : ℝ) : EReal) * ENNReal.log (a i)) l =
        -limsup (fun i ↦ ((e i : ℝ) : EReal) * (-ENNReal.log (a i))) l := fun e ↦ by
    have hfun : (fun i ↦ ((e i : ℝ) : EReal) * (-ENNReal.log (a i))) =
        -(fun i ↦ ((e i : ℝ) : EReal) * ENNReal.log (a i)) := funext fun _ ↦ mul_neg _ _
    rw [hfun, EReal.limsup_neg, neg_neg]
  rw [hneg ε', hneg ε]
  congr 1
  exact le_antisymm (limsup_mul_le_of_tendsto_div_one hε_pos hε'_pos hratio _)
    (limsup_mul_le_of_tendsto_div_one hε'_pos hε_pos
      (tendsto_div_symm_of_tendsto_div_one hratio) _)

/-- **Speed Congruence for `HasLDP`.** If `ε` and `ε'` are eventually positive along `l` with
`(ε' i : ℝ) / (ε i : ℝ) → 1`, then `HasLDP l ε μ I` transfers to `HasLDP l ε' μ I`. -/
theorem hasLDP_congr_speed [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε ε' : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε'_pos : ∀ᶠ i in l, 0 < ε' i)
    (hratio : Tendsto (fun i ↦ (ε' i : ℝ) / (ε i : ℝ)) l (𝓝 1))
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) :
    HasLDP l ε' μ I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := by
    rw [liminf_mul_log_eq_of_tendsto_div_one hε_pos hε'_pos hratio]; exact h.lower_bound G hG
  upper_bound F hF := by
    rw [limsup_mul_log_eq_of_tendsto_div_one hε_pos hε'_pos hratio]; exact h.upper_bound F hF

/-- Bidirectional speed equivalence for `HasLDP` under asymptotic ratio `1`. -/
theorem hasLDP_iff_congr_speed [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε ε' : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε'_pos : ∀ᶠ i in l, 0 < ε' i)
    (hratio : Tendsto (fun i ↦ (ε' i : ℝ) / (ε i : ℝ)) l (𝓝 1))
    {μ : ι → Measure X} {I : X → ℝ≥0∞} :
    HasLDP l ε' μ I ↔ HasLDP l ε μ I :=
  ⟨hasLDP_congr_speed hε'_pos hε_pos (tendsto_div_symm_of_tendsto_div_one hratio),
    hasLDP_congr_speed hε_pos hε'_pos hratio⟩

/-- Along `atTop` on `ℕ`, the speed ratio `((n : ℝ≥0)⁻¹ : ℝ) / (((n + 1 : ℝ≥0))⁻¹ : ℝ)` converges
to `1`. -/
theorem tendsto_inv_div_add_one_inv_atTop :
    Tendsto (fun n : ℕ ↦ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  refine h1.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  field_simp

/-- On `ℕ` along `atTop`, speeds `(n : ℝ≥0)⁻¹` and `((n + 1 : ℝ≥0))⁻¹` yield identical scaled
logarithmic `limsup`s. -/
theorem limsup_mul_log_inv_eq_add_one_inv (a : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (a n)) atTop =
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (a n)) atTop :=
  limsup_mul_log_eq_of_tendsto_div_one (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_atTop.2 ⟨1, fun _ hn ↦ inv_pos.2 (by exact_mod_cast hn)⟩)
    tendsto_inv_div_add_one_inv_atTop a

/-- On `ℕ` along `atTop`, speeds `(n : ℝ≥0)⁻¹` and `((n + 1 : ℝ≥0))⁻¹` yield identical scaled
logarithmic `liminf`s. -/
theorem liminf_mul_log_inv_eq_add_one_inv (a : ℕ → ℝ≥0∞) :
    liminf (fun n : ℕ ↦ ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (a n)) atTop =
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (a n)) atTop :=
  liminf_mul_log_eq_of_tendsto_div_one (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_atTop.2 ⟨1, fun _ hn ↦ inv_pos.2 (by exact_mod_cast hn)⟩)
    tendsto_inv_div_add_one_inv_atTop a

/-- On `ℕ` along `atTop`, `HasLDP` at speed `(n : ℝ≥0)⁻¹` is equivalent to `HasLDP` at speed
`((n + 1 : ℝ≥0))⁻¹` with the same rate function `I`. -/
theorem hasLDP_inv_iff_add_one_inv [TopologicalSpace X] [MeasurableSpace X]
    {μ : ℕ → Measure X} {I : X → ℝ≥0∞} :
    HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) μ I ↔
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ I :=
  hasLDP_iff_congr_speed (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_atTop.2 ⟨1, fun _ hn ↦ inv_pos.2 (by exact_mod_cast hn)⟩)
    tendsto_inv_div_add_one_inv_atTop

end SpeedInvariance

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma isGoodRateFunction_indicator_compl_singleton_real (x₀ : ℝ) :
    IsGoodRateFunction (Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) where
  lowerSemicontinuous := isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
  isCompact_sublevel α hα := by
    rw [show {x : ℝ | Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) x ≤ α} = {x₀} by
      ext x; by_cases hx : x = x₀ <;> simp [hx, hα]]
    exact isCompact_singleton

private lemma dirac_mul_log_compl_singleton_eq_bot (x₀ : ℝ) :
    (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (Measure.dirac x₀ ({x₀} : Set ℝ)ᶜ)) = fun _ ↦ (⊥ : EReal) :=
  funext fun _ ↦ by
    have hnot : x₀ ∉ ({x₀} : Set ℝ)ᶜ := by simp
    simp only [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet,
      Set.indicator_of_notMem hnot, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (by positivity))

/-- **Positive witness on `ℝ`.** Constant Dirac mass `Measure.dirac x₀` on `ℝ` satisfies
`HasLaplacePrinciple` along `atTop` at speed `((n + 1 : ℝ≥0))⁻¹` with the indicator rate function
vanishing at `x₀`. -/
theorem hasLaplacePrinciple_dirac_real (x₀ : ℝ) :
    HasLaplacePrinciple atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun _ ↦ Measure.dirac x₀)
      (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)) :=
  hasLaplacePrinciple_prob_of_hasLDP
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    (Eventually.of_forall fun _ ↦ by positivity) (hasLDP_dirac_real x₀)

/-- **Negative witness for `HasLaplaceUpperBound` on `ℝ`.** For `x₀ ≠ x₁`, `Measure.dirac x₀`
fails `HasLaplaceUpperBound` with the shifted indicator rate centered at `x₁`. -/
theorem not_hasLaplaceUpperBound_dirac_real_shift {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) :
    ¬ HasLaplaceUpperBound atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun _ ↦ Measure.dirac x₀)
        (Set.indicator ({x₁}ᶜ) (fun _ ↦ ∞)) := by
  intro hup
  have hclosed := hup.limsup_mul_log_closed_le_prob
    (Eventually.of_forall fun _ ↦ by positivity)
    (isGoodRateFunction_indicator_compl_singleton_real x₁) (F := {x₀}) isClosed_singleton
  have hzero : (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (Measure.dirac x₀ {x₀})) = fun _ ↦ (0 : EReal) :=
    funext fun _ ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton x₀)]
  have hinf : (⨅ x ∈ ({x₀} : Set ℝ), Set.indicator ({x₁}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) x) = ∞ := by
    simp [Set.indicator_of_mem (show x₀ ∈ ({x₁} : Set ℝ)ᶜ from hne)]
  rw [hzero, limsup_const, hinf] at hclosed
  exact absurd hclosed (by simp)

private lemma not_hasLipschitzLaplaceLowerBound_dirac_real_of_inf_compl_zero {x₀ : ℝ}
    {I : ℝ → ℝ≥0∞} (hinf : (⨅ x ∈ ({x₀} : Set ℝ)ᶜ, I x) = 0) :
    ¬ HasLipschitzLaplaceLowerBound atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun _ ↦ Measure.dirac x₀) I := by
  intro hlow
  have hopen := hlow.liminf_mul_log_open_ge_prob
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    (Eventually.of_forall fun _ ↦ by positivity) (G := {x₀}ᶜ) isClosed_singleton.isOpen_compl
  rw [dirac_mul_log_compl_singleton_eq_bot x₀, liminf_const, hinf] at hopen
  exact absurd hopen (by simp)

/-- **Negative witness for `HasLipschitzLaplaceLowerBound` on `ℝ` (shifted Dirac rate).** For
`x₀ ≠ x₁`, `Measure.dirac x₀` fails `HasLipschitzLaplaceLowerBound` with the indicator rate
centered at `x₁`. -/
theorem not_hasLipschitzLaplaceLowerBound_dirac_real_shift {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) :
    ¬ HasLipschitzLaplaceLowerBound atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun _ ↦ Measure.dirac x₀) (Set.indicator ({x₁}ᶜ) (fun _ ↦ ∞)) :=
  not_hasLipschitzLaplaceLowerBound_dirac_real_of_inf_compl_zero
    (le_antisymm (iInf₂_le_of_le x₁ hne.symm (by simp)) bot_le)

/-- **Negative witness for `HasLaplaceUpperBound` on `ℝ` (identically infinite rate).**
`Measure.dirac x₀` fails `HasLaplaceUpperBound` with the identically infinite rate `fun _ ↦ ∞`. -/
theorem not_hasLaplaceUpperBound_dirac_real_top (x₀ : ℝ) :
    ¬ HasLaplaceUpperBound atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun _ ↦ Measure.dirac x₀) (fun _ : ℝ ↦ ∞) := by
  intro hup
  have h0 := hup 0
  have hzero : (fun n : ℕ ↦ scaledNegLogLaplace (((n + 1 : ℝ≥0))⁻¹) (Measure.dirac x₀)
      (0 : ℝ →ᵇ ℝ)) = fun _ ↦ (0 : EReal) := funext fun _ ↦ scaledNegLogLaplace_zero _ _
  have hdual : laplaceDual (fun _ : ℝ ↦ (∞ : ℝ≥0∞)) (0 : ℝ →ᵇ ℝ) = ⊤ := by
    simp [laplaceDual_def, laplaceDualOn_def]
  rw [hzero, liminf_const, hdual] at h0
  exact absurd h0 (by simp)

/-- **Negative witness for `HasLipschitzLaplaceLowerBound` on `ℝ` (identically zero rate).**
`Measure.dirac x₀` fails `HasLipschitzLaplaceLowerBound` with the identically zero rate
`fun _ ↦ 0`. -/
theorem not_hasLipschitzLaplaceLowerBound_dirac_real_zero (x₀ : ℝ) :
    ¬ HasLipschitzLaplaceLowerBound atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun _ ↦ Measure.dirac x₀) (fun _ : ℝ ↦ 0) :=
  not_hasLipschitzLaplaceLowerBound_dirac_real_of_inf_compl_zero
    (le_antisymm (iInf₂_le_of_le (x₀ + 1) (by simp) le_rfl) bot_le)

end Witnesses

end ProbabilityTheory
