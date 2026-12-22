module

public import PaperLib.Optimization.Performative.Sensitivity
public import PaperLib.Optimization.Performative.Stability
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.Probability.MonteCarlo.Ergodicity
import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Clipped Performative Gradient Operators, Total-Variation Sensitivity, and Step-Size Recurrences

Reusable infrastructure for clipped stochastic and performative optimization on real normed and
inner product spaces, total-variation distribution sensitivity, performative stability, smoothness
descent, and time-varying contraction step-size recurrences:

1. **Normed-space gradient clipping (`Performative.clipVec`)**: radius-`c` norm-projection
   `min 1 (c / ‖v‖) • v`, with complete `_def`, `@[simp, grind =]` boundary values, norm and
   clipping-error bounds, real scalar clamping equivalence, continuity, Borel measurability,
   Bochner integrability preservation, and expected clipping bias under a.e. norm bounds.
2. **Performative stability and stationary stability (`Performative.IsPerformativeStableOn`,
   `Performative.IsStationaryPerformativeStable`)**: stationary fixed-point definitions, bridges
   to `Performative.IsFirstOrderOptimalOn`, projected-gradient fixed points via
   `Optimization.metricProj`, unconstrained stationarity, and uniqueness under `β * L < μ`.
3. **Smoothness descent, strong-convexity monotonicity, and joint performative gradient
   continuity**: quadratic tangent upper bound (`smooth_quadratic_upper_bound`), strong-convexity
   gradient inner-product monotonicity (`strongConvexOn_grad_inner_le`), and joint parameter-plus-
   distribution Lipschitzness of expected gradients (`norm_expectedGrad_sub_le`,
   `norm_expectedGrad_diag_sub_le`).
4. **Total-variation distribution sensitivity (`Performative.IsTVSensitive`)**: sensitivity in
   half of Mathlib's `MeasureTheory.tvDist`, monotonicity, constant maps, and bounded-expectation
   perturbation bounds via `ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist`.
5. **Contraction step-size recurrences and separation witnesses**: unrolled linear recurrences,
   telescoping step-size weights (`mul_sum_mul_prod_one_sub_eq`, `sum_mul_prod_one_sub_le`),
   weighted power-sum contraction bounds (`sum_pow_mul_prod_one_sub_le`), sharpness
   counterexample for `γ ^ p` ratios (`exists_sum_pow_mul_prod_violation_of_pow_ratio`), and
   positive/negative witnesses (`exists_clipVec_strict_bias`, `exists_isTVSensitive_and_not`).

## Main declarations

- `Performative.clipVec`, `Performative.clipVec_def`, `Performative.clipVec_zero`,
  `Performative.clipVec_zero_threshold`, `Performative.clipVec_eq_self_of_norm_le`,
  `Performative.clipVec_eq_smul_of_le_norm`, `Performative.norm_clipVec_eq_min`,
  `Performative.norm_clipVec_le`, `Performative.norm_clipVec_le_norm`,
  `Performative.norm_clipVec_sub_self`, `Performative.norm_clipVec_sub_self_le`,
  `Performative.clipVec_real_eq`, `Performative.continuous_clipVec`,
  `Performative.measurable_clipVec`, `Performative.integrable_clipVec`,
  `Performative.norm_integral_clipVec_sub_le`.
- `Performative.IsStationaryPerformativeStable`,
  `Performative.isStationaryPerformativeStable_def`,
  `Performative.isStationaryPerformativeStable_iff`,
  `Performative.IsPerformativeStableOn.isFirstOrderOptimalOn`,
  `Performative.IsPerformativeStableOn.metricProj_sub_smul_eq_self`,
  `Performative.IsPerformativeStableOn.isStationaryPerformativeStable_of_univ`,
  `Performative.IsPerformativeStableOn.unique`.
- `Performative.smooth_quadratic_upper_bound`, `Performative.strongConvexOn_grad_inner_le`,
  `Performative.norm_expectedGrad_sub_le`, `Performative.norm_expectedGrad_diag_sub_le`.
- `Performative.IsTVSensitive`, `Performative.isTVSensitive_def`, `Performative.isTVSensitive_iff`,
  `Performative.IsTVSensitive.nonneg`, `Performative.IsTVSensitive.half_tvDist_le`,
  `Performative.IsTVSensitive.tvDist_le`, `Performative.isTVSensitive_const`,
  `Performative.IsTVSensitive.mono`, `Performative.abs_integral_sub_integral_le_of_isTVSensitive`.
- `Performative.unroll_linear_recurrence`, `Performative.unroll_linear_recurrence_Icc`,
  `Performative.mul_sum_mul_prod_one_sub_eq`, `Performative.sum_mul_prod_one_sub_le`,
  `Performative.sum_pow_mul_prod_one_sub_le`,
  `Performative.exists_sum_pow_mul_prod_violation_of_pow_ratio`,
  `Performative.exists_clipVec_strict_bias`, `Performative.exists_isTVSensitive_and_not`.

## References

* Qiang Li, Michal Yemini, Hoi-To Wai, *Clipped SGD Algorithms for Performative Prediction:
  Tight Bounds for Clipping Bias and Remedies*, arXiv:2404.10995 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Performative

/-! ### Normed-space vector clipping operator -/

section ClipVec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm-based clipping operator on a real normed space `E`: scales `v : E` by `min 1 (c / ‖v‖)`,
returning `v` when `‖v‖ ≤ c` (`0 ≤ c`) and projecting onto the closed ball of radius `c` when
`0 ≤ c ≤ ‖v‖` (defaulting to `0` at `v = 0` or `c = 0`). -/
noncomputable def clipVec (c : ℝ) (v : E) : E :=
  min 1 (c / ‖v‖) • v

/-- Definitional unfolding of `Performative.clipVec`. -/
theorem clipVec_def (c : ℝ) (v : E) : clipVec c v = min 1 (c / ‖v‖) • v :=
  rfl

/-- Clipping the zero vector yields zero for every threshold `c : ℝ`. -/
@[simp, grind =]
theorem clipVec_zero (c : ℝ) : clipVec c (0 : E) = 0 := by
  simp [clipVec]

/-- Clipping with zero threshold yields zero for every vector `v : E`. -/
@[simp, grind =]
theorem clipVec_zero_threshold (v : E) : clipVec 0 v = 0 := by
  simp [clipVec]

/-- When `0 ≤ c` and `‖v‖ ≤ c`, `clipVec c v` leaves `v` unchanged. -/
theorem clipVec_eq_self_of_norm_le {c : ℝ} {v : E} (_hc : 0 ≤ c) (hv : ‖v‖ ≤ c) :
    clipVec c v = v := by
  by_cases hv0 : v = 0
  · subst hv0
    exact clipVec_zero c
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hle : 1 ≤ c / ‖v‖ := (one_le_div hpos).mpr hv
    have hmin : min 1 (c / ‖v‖) = 1 := min_eq_left hle
    rw [clipVec_def, hmin, one_smul]

/-- When `0 ≤ c ≤ ‖v‖` and `v ≠ 0`, `clipVec c v = (c / ‖v‖) • v`. -/
theorem clipVec_eq_smul_of_le_norm {c : ℝ} {v : E} (_hc : 0 ≤ c) (hv : c ≤ ‖v‖) (hv0 : v ≠ 0) :
    clipVec c v = (c / ‖v‖) • v := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hle : c / ‖v‖ ≤ 1 := (div_le_one hpos).mpr hv
  have hmin : min 1 (c / ‖v‖) = c / ‖v‖ := min_eq_right hle
  rw [clipVec_def, hmin]

/-- For `0 ≤ c`, `‖clipVec c v‖ = min ‖v‖ c`. -/
theorem norm_clipVec_eq_min {c : ℝ} {v : E} (hc : 0 ≤ c) : ‖clipVec c v‖ = min ‖v‖ c := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [clipVec_zero, norm_zero, min_eq_left hc]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hnn : 0 ≤ min 1 (c / ‖v‖) := le_min zero_le_one (div_nonneg hc hpos.le)
    rw [clipVec_def, norm_smul, Real.norm_of_nonneg hnn, min_mul_of_nonneg _ _ hpos.le,
      one_mul, div_mul_cancel₀ _ hpos.ne']

/-- For `0 ≤ c`, `‖clipVec c v‖ ≤ c`. -/
theorem norm_clipVec_le {c : ℝ} {v : E} (hc : 0 ≤ c) : ‖clipVec c v‖ ≤ c :=
  (norm_clipVec_eq_min hc).trans_le (min_le_right _ _)

/-- For `0 ≤ c`, `‖clipVec c v‖ ≤ ‖v‖`. -/
theorem norm_clipVec_le_norm {c : ℝ} {v : E} (hc : 0 ≤ c) : ‖clipVec c v‖ ≤ ‖v‖ :=
  (norm_clipVec_eq_min hc).trans_le (min_le_left _ _)

/-- Exact clipping-error norm for `0 ≤ c`: `‖clipVec c v - v‖ = max (‖v‖ - c) 0`. -/
theorem norm_clipVec_sub_self {c : ℝ} {v : E} (hc : 0 ≤ c) :
    ‖clipVec c v - v‖ = max (‖v‖ - c) 0 := by
  rcases le_total ‖v‖ c with hle | hge
  · rw [clipVec_eq_self_of_norm_le hc hle, sub_self, norm_zero,
      max_eq_right (sub_nonpos.mpr hle)]
  · by_cases hv0 : v = 0
    · subst hv0
      rw [clipVec_zero, sub_zero, norm_zero, zero_sub, max_eq_right (neg_nonpos.mpr hc)]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      rw [clipVec_eq_smul_of_le_norm hc hge hv0]
      have hdiff : (c / ‖v‖) • v - v = (c / ‖v‖ - 1) • v := by rw [sub_smul, one_smul]
      have hnonpos : c / ‖v‖ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hpos).mpr hge)
      rw [hdiff, norm_smul, Real.norm_of_nonpos hnonpos, neg_sub, sub_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne', max_eq_left (sub_nonneg.mpr hge)]

/-- Clipping-error bound under a norm bound `‖v‖ ≤ G` (`0 ≤ c`):
`‖clipVec c v - v‖ ≤ max (G - c) 0`. -/
theorem norm_clipVec_sub_self_le {c G : ℝ} {v : E} (hc : 0 ≤ c) (hv : ‖v‖ ≤ G) :
    ‖clipVec c v - v‖ ≤ max (G - c) 0 := by
  rw [norm_clipVec_sub_self hc]
  exact max_le_max (sub_le_sub_right hv c) le_rfl

/-- Scalar specialization on `ℝ`: for `0 ≤ c`, `clipVec c x = max (-c) (min c x)`. -/
theorem clipVec_real_eq {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    clipVec c x = max (-c) (min c x) := by
  rcases le_total |x| c with hx | hx
  · have hnorm : ‖x‖ ≤ c := by simpa [Real.norm_eq_abs] using hx
    rw [clipVec_eq_self_of_norm_le hc hnorm]
    rcases abs_le.mp hx with ⟨hlo, hhi⟩
    rw [min_eq_right hhi, max_eq_right hlo]
  · have hnorm : c ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using hx
    rcases le_total 0 x with hx0 | hx0
    · by_cases hxne : x = 0
      · subst hxne
        have hc0 : c = 0 := le_antisymm (by simpa using hx) hc
        subst hc0
        simp
      · rw [clipVec_eq_smul_of_le_norm hc hnorm hxne, Real.norm_of_nonneg hx0, smul_eq_mul,
          div_mul_cancel₀ _ hxne]
        have hcx : c ≤ x := by simpa [abs_of_nonneg hx0] using hx
        rw [min_eq_left hcx, max_eq_right (by linarith)]
    · by_cases hxne : x = 0
      · subst hxne
        have hc0 : c = 0 := le_antisymm (by simpa using hx) hc
        subst hc0
        simp
      · rw [clipVec_eq_smul_of_le_norm hc hnorm hxne, Real.norm_of_nonpos hx0, smul_eq_mul]
        have hcalc : c / -x * x = -c := by field_simp
        have hcx : x ≤ -c := by
          rw [abs_of_nonpos hx0] at hx
          linarith
        rw [hcalc, min_eq_right (hcx.trans (by linarith)), max_eq_left hcx]

/-- Continuity of `clipVec c : E → E` whenever `0 ≤ c`. -/
theorem continuous_clipVec {c : ℝ} (hc : 0 ≤ c) : Continuous (clipVec c : E → E) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · have hzero : (clipVec 0 : E → E) = fun _ ↦ 0 := funext clipVec_zero_threshold
    rw [hzero]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : ‖v‖ < c
    · have hev : clipVec c =ᶠ[𝓝 v] id := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with w hw
        exact clipVec_eq_self_of_norm_le hcpos.le (le_of_lt hw)
      exact continuousAt_id.congr hev.symm
    · push Not at hv
      have hv0 : ‖v‖ ≠ 0 := (hcpos.trans_le hv).ne'
      have hcont : ContinuousAt (fun w : E ↦ min 1 (c / ‖w‖) • w) v :=
        (continuousAt_const.min
          (continuousAt_const.div continuous_norm.continuousAt hv0)).smul continuousAt_id
      exact hcont

/-- Borel measurability of `clipVec c : E → E` whenever `0 ≤ c`. -/
theorem measurable_clipVec [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 ≤ c) :
    Measurable (clipVec c : E → E) :=
  (continuous_clipVec hc).measurable

/-- Clipped maps preserve Bochner integrability when `0 ≤ c`. -/
theorem integrable_clipVec {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {g : Z → E} {c : ℝ}
    (hc : 0 ≤ c) (hg : Integrable g μ) :
    Integrable (fun z ↦ clipVec c (g z)) μ :=
  hg.mono ((continuous_clipVec hc).comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ (norm_clipVec_le_norm hc).trans le_rfl)

/-- **Expected clipping bias bound**: for a probability measure `μ`, `0 ≤ c`, integrable `g`, and
`∀ᵐ z ∂μ, ‖g z‖ ≤ G`, we have `‖(∫ z, clipVec c (g z) ∂μ) - ∫ z, g z ∂μ‖ ≤ max (G - c) 0`. -/
theorem norm_integral_clipVec_sub_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {g : Z → E} {c G : ℝ} (hc : 0 ≤ c) (hg : Integrable g μ)
    (hG : ∀ᵐ z ∂μ, ‖g z‖ ≤ G) :
    ‖(∫ z, clipVec c (g z) ∂μ) - ∫ z, g z ∂μ‖ ≤ max (G - c) 0 := by
  have hcint : Integrable (fun z ↦ clipVec c (g z)) μ := integrable_clipVec hc hg
  rw [← integral_sub hcint hg]
  calc
    ‖∫ z, (clipVec c (g z) - g z) ∂μ‖ ≤ ∫ z, ‖clipVec c (g z) - g z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _z, max (G - c) 0 ∂μ :=
      integral_mono_ae (hcint.sub hg).norm (integrable_const _)
        (hG.mono fun _ hz ↦ norm_clipVec_sub_self_le hc hz)
    _ = max (G - c) 0 := by rw [integral_const, probReal_univ, one_smul]

end ClipVec

/-! ### Performative stability and stationary performative stability -/

section PerformativeStability

/-- A decision `θ ∈ X` is **stationary performatively stable** for constraint set `X`, distribution
map `D`, and stochastic gradient `g` if `θ ∈ X` and `∫ z, g θ z ∂(D θ) = 0`. -/
def IsStationaryPerformativeStable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (X : Set E) (D : E → Measure Z) (g : E → Z → E) (θ : E) : Prop :=
  θ ∈ X ∧ ∫ z, g θ z ∂(D θ) = 0

/-- Definitional unfolding of `Performative.IsStationaryPerformativeStable`. -/
theorem isStationaryPerformativeStable_def {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Z] (X : Set E) (D : E → Measure Z) (g : E → Z → E)
    (θ : E) :
    IsStationaryPerformativeStable X D g θ ↔ θ ∈ X ∧ ∫ z, g θ z ∂(D θ) = 0 :=
  Iff.rfl

/-- Characterization of `Performative.IsStationaryPerformativeStable`. -/
@[simp, grind =]
theorem isStationaryPerformativeStable_iff {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z} {g : E → Z → E}
    {θ : E} :
    IsStationaryPerformativeStable X D g θ ↔ θ ∈ X ∧ ∫ z, g θ z ∂(D θ) = 0 :=
  Iff.rfl

/-- A performatively stable point on a convex set `X` is first-order optimal for the expected
gradient field `x ↦ ∫ z, g x z ∂(D x)`. -/
theorem IsPerformativeStableOn.isFirstOrderOptimalOn {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] {X : Set E} {D : E → Measure Z}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {θ : E} (hX : Convex ℝ X)
    (hps : IsPerformativeStableOn X D ℓ θ)
    (hf : HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D θ)) (innerSL ℝ (∫ z, g θ z ∂(D θ))) θ) :
    IsFirstOrderOptimalOn X (fun x ↦ ∫ z, g x z ∂(D x)) θ := by
  have hps' := isPerformativeStableOn_iff.mp hps
  simp only [decoupledRisk_def] at hps'
  exact isFirstOrderOptimalOn_of_isMinOn hX hps'.1 hps'.2 hf

/-- **Projected-gradient fixed-point bridge**: any performatively stable point `θ` on a closed
convex set `X` satisfies `Optimization.metricProj X (θ - γ • ∫ z, g θ z ∂(D θ)) = θ` for every
`0 ≤ γ`. -/
theorem IsPerformativeStableOn.metricProj_sub_smul_eq_self {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z] {X : Set E}
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E} {θ : E} {γ : ℝ}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hγ : 0 ≤ γ)
    (hps : IsPerformativeStableOn X D ℓ θ)
    (hf : HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D θ)) (innerSL ℝ (∫ z, g θ z ∂(D θ))) θ) :
    Optimization.metricProj X (θ - γ • ∫ z, g θ z ∂(D θ)) = θ := by
  have hps' := isPerformativeStableOn_iff.mp hps
  have hopt := hps.isFirstOrderOptimalOn hconv hf
  rw [isFirstOrderOptimalOn_iff] at hopt
  symm
  rw [Optimization.eq_metricProj_iff ⟨θ, hps'.1⟩ hclosed hconv]
  refine ⟨hps'.1, fun y hy ↦ ?_⟩
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact mul_nonneg hγ (hopt.2 y hy)

/-- Unconstrained performative stability implies stationary performative stability. -/
theorem IsPerformativeStableOn.isStationaryPerformativeStable_of_univ {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z] {D : E → Measure Z}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {θ : E}
    (hps : IsPerformativeStableOn Set.univ D ℓ θ)
    (hf : HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D θ)) (innerSL ℝ (∫ z, g θ z ∂(D θ))) θ) :
    IsStationaryPerformativeStable Set.univ D g θ := by
  have hopt := hps.isFirstOrderOptimalOn convex_univ hf
  rw [isFirstOrderOptimalOn_iff] at hopt
  refine ⟨mem_univ θ, ?_⟩
  set v : E := ∫ z, g θ z ∂(D θ)
  have hle := hopt.2 (θ - v) (mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hle
  have hsq : ‖v‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Uniqueness of performatively stable solutions** when `β * L < μ`: under `β`-sensitivity of
`D` in `1`-Wasserstein, `μ`-strong convexity of `ℓ · z` (`0 < μ`), and `L`-Lipschitzness of
`g θ₂ ·` (`0 ≤ L`), any two performatively stable points `θ₁, θ₂ ∈ X` coincide. -/
theorem IsPerformativeStableOn.unique {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] [PseudoMetricSpace Z] {X : Set E}
    {D : E → Measure Z} {β μ L : ℝ} {ℓ : E → Z → ℝ} {g : E → Z → E} {θ₁ θ₂ : E}
    [IsProbabilityMeasure (D θ₁)]
    (hX : Convex ℝ X) (hμ : 0 < μ) (hL : 0 ≤ L) (hβL : β * L < μ)
    (hD : IsEpsilonSensitive D β)
    (hℓ : ∀ z : Z, StrongConvexOn X μ (fun x ↦ ℓ x z))
    (hintℓ : ∀ x ∈ X, Integrable (ℓ x) (D θ₁))
    (hg_lip : ∀ z₁ z₂ : Z, ‖g θ₂ z₁ - g θ₂ z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintg₁ : Integrable (g θ₂) (D θ₁)) (hintg₂ : Integrable (g θ₂) (D θ₂))
    (h₁ : IsPerformativeStableOn X D ℓ θ₁) (h₂ : IsPerformativeStableOn X D ℓ θ₂)
    (hf₁_θ₁ :
      HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D θ₁)) (innerSL ℝ (∫ z, g θ₁ z ∂(D θ₁))) θ₁)
    (hf₁_θ₂ :
      HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D θ₁)) (innerSL ℝ (∫ z, g θ₂ z ∂(D θ₁))) θ₂)
    (hf₂_θ₂ :
      HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D θ₂)) (innerSL ℝ (∫ z, g θ₂ z ∂(D θ₂))) θ₂) :
    θ₁ = θ₂ := by
  have h₁' := isPerformativeStableOn_iff.mp h₁
  have h₂' := isPerformativeStableOn_iff.mp h₂
  simp only [decoupledRisk_def] at h₁' h₂'
  have hsens := norm_sub_le_of_isMinOn_expected_loss hX hμ hL hD hℓ hintℓ hg_lip hd hintg₁
    hintg₂ h₁'.1 h₂'.1 h₁'.2 h₂'.2 hf₁_θ₁ hf₁_θ₂ hf₂_θ₂
  rw [dist_eq_norm] at hsens
  have hlt1 : L * β / μ < 1 := (div_lt_one hμ).mpr (by linarith)
  have hmul : (1 - L * β / μ) * ‖θ₁ - θ₂‖ ≤ 0 := by linarith
  have hnn : ‖θ₁ - θ₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hlt1)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnn (norm_nonneg _)))

end PerformativeStability

/-! ### Smoothness descent, strong-convexity monotonicity, and joint gradient continuity -/

section SmoothStrongJointGrad

/-- **Smoothness quadratic upper bound**: if `f : E → ℝ` has Fréchet gradient `g` everywhere on a
real inner product space `E` and `‖g x - g y‖ ≤ L * ‖x - y‖`, then
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem smooth_quadratic_upper_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L : ℝ} (hf : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  let φ : ℝ → ℝ := fun t ↦ f (γ t) - f x - t * ⟪g x, y - x⟫_ℝ - (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hφ : ∀ t : ℝ,
      HasDerivAt φ (⟪g (γ t) - g x, y - x⟫_ℝ - L * t * ‖y - x‖ ^ 2) t := fun t ↦ by
    have hfγ : HasDerivAt (fun s ↦ f (γ s)) ⟪g (γ t), y - x⟫_ℝ t := by
      simpa only [Function.comp_def, innerSL_apply_apply] using (hf (γ t)).comp_hasDerivAt t (hγ t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, y - x⟫_ℝ) (1 * ⟪g x, y - x⟫_ℝ) t :=
      (hasDerivAt_id' t).mul_const _
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        ((L / 2) * ((2 : ℕ) * t ^ (2 - 1)) * ‖y - x‖ ^ 2) t :=
      ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const _
    convert ((hfγ.sub_const (f x)).sub hlin).sub hquad using 1
    rw [inner_sub_left]
    push_cast
    ring
  have hanti : AntitoneOn φ (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ t).hasDerivWithinAt) (fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := (interior_subset ht).1
    calc
      ⟪g (γ t) - g x, y - x⟫_ℝ - L * t * ‖y - x‖ ^ 2
          ≤ ‖g (γ t) - g x‖ * ‖y - x‖ - L * t * ‖y - x‖ ^ 2 :=
        sub_le_sub_right (real_inner_le_norm _ _) _
      _ ≤ (L * ‖γ t - x‖) * ‖y - x‖ - L * t * ‖y - x‖ ^ 2 := by
        gcongr
        exact hg (γ t) x
      _ = 0 := by
        rw [show γ t - x = t • (y - x) by simp [γ], norm_smul, Real.norm_of_nonneg ht0]
        ring
  have h10 := hanti (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) zero_le_one
  have h0 : φ 0 = 0 := by simp [φ, γ]
  have h1 : φ 1 = f y - f x - ⟪g x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 := by
    simp [φ, γ]
  linarith

/-- **Strong-convexity gradient monotonicity**: if `f` is `μ`-strongly convex on `s` with Fréchet
gradients `gx` at `x ∈ s` and `gy` at `y ∈ s`, then `μ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ`. -/
theorem strongConvexOn_grad_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {μ : ℝ} {f : E → ℝ} {x y gx gy : E} (hconv : StrongConvexOn s μ f)
    (hx : x ∈ s) (hy : y ∈ s) (hfx : HasFDerivAt f (innerSL ℝ gx) x)
    (hfy : HasFDerivAt f (innerSL ℝ gy) y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ := by
  have h1 := hconv.add_add_le_of_hasFDerivWithinAt hx hy hfx.hasFDerivWithinAt
  have h2 := hconv.add_add_le_of_hasFDerivWithinAt hy hx hfy.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at h1 h2
  rw [norm_sub_rev y x] at h1
  have hneg : ⟪gx, y - x⟫_ℝ = -⟪gx, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

/-- **Joint performative expected-gradient continuity**: if `D` is `β`-sensitive in `W₁`,
`D θ` are probability measures, and `g` is jointly `L`-Lipschitz in `(θ, z)`, then
`‖(∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ')‖ ≤ L * ‖θ₀ - θ₁‖ + L * β * ‖θ - θ'‖`. -/
theorem norm_expectedGrad_sub_le {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] [PseudoMetricSpace Z] {D : E → Measure Z} {β L : ℝ}
    (hD : IsEpsilonSensitive D β) [∀ θ, IsProbabilityMeasure (D θ)] (hL : 0 ≤ L)
    {g : E → Z → E} (hg : ∀ θ₁ θ₂ z₁ z₂, ‖g θ₁ z₁ - g θ₂ z₂‖ ≤ L * (‖θ₁ - θ₂‖ + dist z₁ z₂))
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {θ₀ θ₁ θ θ' : E} (h₀ : Integrable (g θ₀) (D θ)) (h₁ : Integrable (g θ₁) (D θ))
    (h₁' : Integrable (g θ₁) (D θ')) :
    ‖(∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ')‖ ≤ L * ‖θ₀ - θ₁‖ + L * β * ‖θ - θ'‖ := by
  have hsplit : (∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ') =
      ((∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ)) +
        ((∫ z, g θ₁ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ')) := by
    abel
  have hparam : ‖(∫ z, g θ₀ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ)‖ ≤ L * ‖θ₀ - θ₁‖ :=
    norm_integral_sub_integral_le_of_pointwise
      (fun z ↦ by simpa only [dist_self, add_zero] using hg θ₀ θ₁ z z) h₀ h₁
  have hdist : ‖(∫ z, g θ₁ z ∂(D θ)) - ∫ z, g θ₁ z ∂(D θ')‖ ≤ L * β * ‖θ - θ'‖ := by
    have h := norm_integral_grad_sub_le_of_isEpsilonSensitive hD hL
      (fun z₁ z₂ ↦ by simpa only [sub_self, norm_zero, zero_add] using hg θ₁ θ₁ z₁ z₂) hd h₁ h₁'
    rwa [dist_eq_norm] at h
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hparam hdist)

/-- Diagonal specialization of `norm_expectedGrad_sub_le`:
`‖(∫ z, g θ z ∂(D θ)) - ∫ z, g θ' z ∂(D θ')‖ ≤ L * (1 + β) * ‖θ - θ'‖`. -/
theorem norm_expectedGrad_diag_sub_le {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] [PseudoMetricSpace Z] {D : E → Measure Z} {β L : ℝ}
    (hD : IsEpsilonSensitive D β) [∀ θ, IsProbabilityMeasure (D θ)] (hL : 0 ≤ L)
    {g : E → Z → E} (hg : ∀ θ₁ θ₂ z₁ z₂, ‖g θ₁ z₁ - g θ₂ z₂‖ ≤ L * (‖θ₁ - θ₂‖ + dist z₁ z₂))
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {θ θ' : E} (h₀ : Integrable (g θ) (D θ)) (h₁ : Integrable (g θ') (D θ))
    (h₁' : Integrable (g θ') (D θ')) :
    ‖(∫ z, g θ z ∂(D θ)) - ∫ z, g θ' z ∂(D θ')‖ ≤ L * (1 + β) * ‖θ - θ'‖ := by
  have h := norm_expectedGrad_sub_le hD hL hg hd h₀ h₁ h₁'
  linarith

end SmoothStrongJointGrad

/-! ### Total-variation distribution sensitivity -/

section TVSensitive

/-- A measure-valued map `D : X → Measure Z` is `β`-total-variation sensitive if `0 ≤ β` and
`(1 / 2) * tvDist (D x) (D x') ≤ β * dist x x'` for all `x, x' : X` (matching the standard
`sup_A |μ A - ν A|` normalization, which is half of Mathlib's `MeasureTheory.tvDist`). -/
def IsTVSensitive {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    (D : X → Measure Z) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ x x' : X, (1 / 2 : ℝ) * MeasureTheory.tvDist (D x) (D x') ≤ β * dist x x'

/-- Definitional unfolding of `Performative.IsTVSensitive`. -/
theorem isTVSensitive_def {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    (D : X → Measure Z) (β : ℝ) :
    IsTVSensitive D β ↔
      0 ≤ β ∧ ∀ x x' : X, (1 / 2 : ℝ) * MeasureTheory.tvDist (D x) (D x') ≤ β * dist x x' :=
  Iff.rfl

/-- Characterization of `Performative.IsTVSensitive`. -/
@[simp, grind =]
theorem isTVSensitive_iff {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    {D : X → Measure Z} {β : ℝ} :
    IsTVSensitive D β ↔
      0 ≤ β ∧ ∀ x x' : X, (1 / 2 : ℝ) * MeasureTheory.tvDist (D x) (D x') ≤ β * dist x x' :=
  Iff.rfl

/-- A `β`-total-variation sensitive map has nonnegative sensitivity constant `0 ≤ β`. -/
theorem IsTVSensitive.nonneg {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    {D : X → Measure Z} {β : ℝ} (hD : IsTVSensitive D β) : 0 ≤ β :=
  hD.1

/-- Half-`tvDist` Lipschitz bound extracted from `Performative.IsTVSensitive`. -/
theorem IsTVSensitive.half_tvDist_le {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    {D : X → Measure Z} {β : ℝ} (hD : IsTVSensitive D β) (x x' : X) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist (D x) (D x') ≤ β * dist x x' :=
  hD.2 x x'

/-- Total-variation bound `tvDist (D x) (D x') ≤ 2 * β * dist x x'` from `IsTVSensitive`. -/
theorem IsTVSensitive.tvDist_le {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    {D : X → Measure Z} {β : ℝ} (hD : IsTVSensitive D β) (x x' : X) :
    MeasureTheory.tvDist (D x) (D x') ≤ 2 * β * dist x x' := by
  linarith [hD.2 x x']

/-- Any constant distribution map is `0`-total-variation sensitive. -/
theorem isTVSensitive_const {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    (μ : Measure Z) : IsTVSensitive (fun _ : X ↦ μ) 0 := by
  refine ⟨le_rfl, fun _ _ ↦ ?_⟩
  simp

/-- Total-variation sensitivity is monotone in the sensitivity constant `β`. -/
theorem IsTVSensitive.mono {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    {D : X → Measure Z} {β₁ β₂ : ℝ} (hD : IsTVSensitive D β₁) (hβ : β₁ ≤ β₂) :
    IsTVSensitive D β₂ := by
  refine ⟨hD.1.trans hβ, fun x x' ↦ (hD.2 x x').trans ?_⟩
  exact mul_le_mul_of_nonneg_right hβ dist_nonneg

/-- **Bounded-expectation sensitivity under total variation**: if `D` is `β`-TV sensitive, `D x`
and `D x'` are finite measures, `f` is measurable, `0 ≤ M`, and `∀ z, |f z| ≤ M`, then
`|(∫ z, f z ∂(D x)) - ∫ z, f z ∂(D x')| ≤ 2 * M * β * dist x x'`. -/
theorem abs_integral_sub_integral_le_of_isTVSensitive {X Z : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] {D : X → Measure Z} {β M : ℝ} (hD : IsTVSensitive D β) {x x' : X}
    [IsFiniteMeasure (D x)] [IsFiniteMeasure (D x')] {f : Z → ℝ} (hf : Measurable f)
    (hM : 0 ≤ M) (hbound : ∀ z : Z, |f z| ≤ M) :
    |(∫ z, f z ∂(D x)) - ∫ z, f z ∂(D x')| ≤ 2 * M * β * dist x x' := by
  have h1 := ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist hf hbound
    (α := D x) (β := D x')
  have h2 : M * MeasureTheory.tvDist (D x) (D x') ≤ M * (2 * β * dist x x') :=
    mul_le_mul_of_nonneg_left (hD.tvDist_le x x') hM
  calc
    |(∫ z, f z ∂(D x)) - ∫ z, f z ∂(D x')| ≤ M * MeasureTheory.tvDist (D x) (D x') := h1
    _ ≤ M * (2 * β * dist x x') := h2
    _ = 2 * M * β * dist x x' := by ring

end TVSensitive

/-! ### Contraction step-size recurrences -/

section Recurrences

/-- **Unrolled 0-indexed linear recurrence**: if `0 ≤ q k` and `u (k + 1) ≤ q k * u k + b k` for
all `k : ℕ`, then for every `t : ℕ`,
`u t ≤ (∏ i ∈ Finset.range t, q i) * u 0 +
∑ i ∈ Finset.range t, b i * ∏ j ∈ Finset.Ico (i + 1) t, q j`. -/
theorem unroll_linear_recurrence {u q b : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hstep : ∀ k, u (k + 1) ≤ q k * u k + b k) (t : ℕ) :
    u t ≤ (∏ i ∈ Finset.range t, q i) * u 0 +
      ∑ i ∈ Finset.range t, b i * ∏ j ∈ Finset.Ico (i + 1) t, q j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : q t * u t ≤ q t * ((∏ i ∈ Finset.range t, q i) * u 0 +
        ∑ i ∈ Finset.range t, b i * ∏ j ∈ Finset.Ico (i + 1) t, q j) :=
      mul_le_mul_of_nonneg_left ih (hq t)
    have hrec := (hstep t).trans (add_le_add hmul le_rfl)
    have hprod : q t * ((∏ i ∈ Finset.range t, q i) * u 0) =
        (∏ i ∈ Finset.range (t + 1), q i) * u 0 := by
      rw [Finset.prod_range_succ]
      ring
    have hsum : q t * (∑ i ∈ Finset.range t, b i * ∏ j ∈ Finset.Ico (i + 1) t, q j) + b t =
        ∑ i ∈ Finset.range (t + 1), b i * ∏ j ∈ Finset.Ico (i + 1) (t + 1), q j := by
      rw [Finset.mul_sum, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      rw [Finset.prod_Ico_succ_top hit]
      ring
    linarith

private lemma prod_Icc_succ (q : ℕ → ℝ) (t : ℕ) :
    ∏ i ∈ Finset.Icc 1 (t + 1), q i = q (t + 1) * ∏ i ∈ Finset.Icc 1 t, q i := by
  have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
  have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.prod_insert hnot]

private lemma sum_Icc_mul_prod_Icc_succ (f q : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 (t + 1), f j * ∏ l ∈ Finset.Icc (j + 1) (t + 1), q l =
      q (t + 1) * (∑ j ∈ Finset.Icc 1 t, f j * ∏ l ∈ Finset.Icc (j + 1) t, q l) + f (t + 1) := by
  have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
  have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert hnot, show Finset.Icc (t + 1 + 1) (t + 1) = ∅ by simp,
    Finset.prod_empty, mul_one, Finset.mul_sum, add_comm (f (t + 1))]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ t := (Finset.mem_Icc.mp hj).2
  have hnot' : t + 1 ∉ Finset.Icc (j + 1) t := by simp
  have hsub : Finset.Icc (j + 1) (t + 1) = insert (t + 1) (Finset.Icc (j + 1) t) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsub, Finset.prod_insert hnot']
  ring

/-- **Unrolled 1-indexed linear recurrence**: if `0 ≤ γ_q (k + 1)` and
`u (k + 1) ≤ γ_q (k + 1) * u k + b (k + 1)` for all `k : ℕ`, then for every `t : ℕ`,
`u t ≤ (∏ i ∈ Finset.Icc 1 t, γ_q i) * u 0 +
∑ i ∈ Finset.Icc 1 t, b i * ∏ j ∈ Finset.Icc (i + 1) t, γ_q j`. -/
theorem unroll_linear_recurrence_Icc {u γ_q b : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ_q (k + 1))
    (hstep : ∀ k, u (k + 1) ≤ γ_q (k + 1) * u k + b (k + 1)) (t : ℕ) :
    u t ≤ (∏ i ∈ Finset.Icc 1 t, γ_q i) * u 0 +
      ∑ i ∈ Finset.Icc 1 t, b i * ∏ j ∈ Finset.Icc (i + 1) t, γ_q j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : γ_q (t + 1) * u t ≤ γ_q (t + 1) * ((∏ i ∈ Finset.Icc 1 t, γ_q i) * u 0 +
        ∑ i ∈ Finset.Icc 1 t, b i * ∏ j ∈ Finset.Icc (i + 1) t, γ_q j) :=
      mul_le_mul_of_nonneg_left ih (hγ t)
    have hrec := (hstep t).trans (add_le_add hmul le_rfl)
    rw [prod_Icc_succ, sum_Icc_mul_prod_Icc_succ]
    linarith

/-- **Telescoping identity for contraction product sums**:
`a * ∑ j ∈ Finset.Icc 1 t, γ j * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) =
1 - ∏ l ∈ Finset.Icc 1 t, (1 - a * γ l)`. -/
theorem mul_sum_mul_prod_one_sub_eq (a : ℝ) (γ : ℕ → ℝ) (t : ℕ) :
    a * ∑ j ∈ Finset.Icc 1 t, γ j * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) =
      1 - ∏ l ∈ Finset.Icc 1 t, (1 - a * γ l) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Icc_mul_prod_Icc_succ, prod_Icc_succ]
    calc
      a * ((1 - a * γ (t + 1)) *
            (∑ j ∈ Finset.Icc 1 t, γ j * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l)) +
          γ (t + 1))
          = (1 - a * γ (t + 1)) *
              (a * ∑ j ∈ Finset.Icc 1 t, γ j * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l)) +
            a * γ (t + 1) := by ring
      _ = (1 - a * γ (t + 1)) * (1 - ∏ l ∈ Finset.Icc 1 t, (1 - a * γ l)) + a * γ (t + 1) := by
        rw [ih]
      _ = 1 - (1 - a * γ (t + 1)) * ∏ l ∈ Finset.Icc 1 t, (1 - a * γ l) := by ring

/-- **Telescoping contraction bound (`p = 0`)**: for `0 < a` and `0 ≤ γ j ≤ 2 / a` on
`j ∈ Finset.Icc 1 t`,
`∑ j ∈ Finset.Icc 1 t, γ j * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) ≤ 2 / a`. -/
theorem sum_mul_prod_one_sub_le {a : ℝ} {γ : ℕ → ℝ} {t : ℕ} (ha : 0 < a)
    (hnn : ∀ j ∈ Finset.Icc 1 t, 0 ≤ γ j) (hle : ∀ j ∈ Finset.Icc 1 t, γ j ≤ 2 / a) :
    ∑ j ∈ Finset.Icc 1 t, γ j * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) ≤ 2 / a := by
  have habs_prod : |∏ l ∈ Finset.Icc 1 t, (1 - a * γ l)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun l hl ↦ ?_
    have h0 : 0 ≤ a * γ l := mul_nonneg ha.le (hnn l hl)
    have h2 : a * γ l ≤ 2 := (le_div_iff₀' ha).mp (hle l hl)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hneg1 : -1 ≤ ∏ l ∈ Finset.Icc 1 t, (1 - a * γ l) := (abs_le.mp habs_prod).1
  have hmul : a * ∑ j ∈ Finset.Icc 1 t, γ j * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) ≤ 2 := by
    rw [mul_sum_mul_prod_one_sub_eq]
    linarith
  exact (le_div_iff₀' ha).mpr hmul

/-- **Weighted contraction power-sum bound** (repaired general-`p` step-size lemma): if `0 < a`,
`t ≥ 1`, `0 ≤ γ j ≤ 1 / a` for `j ∈ Finset.Icc 1 t`, and
`γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p` for `j ∈ Finset.Icc 1 (t - 1)`, then
`∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) ≤
(2 / a) * γ t ^ p`. -/
theorem sum_pow_mul_prod_one_sub_le {a : ℝ} {γ : ℕ → ℝ} {p t : ℕ} (ha : 0 < a) (ht : 1 ≤ t)
    (hnn : ∀ j ∈ Finset.Icc 1 t, 0 ≤ γ j) (hle : ∀ j ∈ Finset.Icc 1 t, γ j ≤ 1 / a)
    (hratio : ∀ j ∈ Finset.Icc 1 (t - 1),
      γ j ^ p ≤ (1 + (a / 2) * γ (j + 1)) * γ (j + 1) ^ p) :
    ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) ≤
      (2 / a) * γ t ^ p := by
  induction t, ht using Nat.le_induction with
  | base =>
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    have h1le : γ 1 ≤ 2 / a := (hle 1 h1).trans (by gcongr; norm_num)
    simp only [Finset.Icc_self, Finset.sum_singleton, show Finset.Icc 2 1 = ∅ by simp,
      Finset.prod_empty, mul_one, pow_succ']
    exact mul_le_mul_of_nonneg_right h1le (pow_nonneg (hnn 1 h1) p)
  | succ t ht ih =>
    have hsub : ∀ j ∈ Finset.Icc 1 t, j ∈ Finset.Icc 1 (t + 1) := fun j hj ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ t)⟩
    have hsub_pred : ∀ j ∈ Finset.Icc 1 (t - 1), j ∈ Finset.Icc 1 t := fun j hj ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.sub_le t 1)⟩
    have hprev := ih (fun j hj ↦ hnn j (hsub j hj)) (fun j hj ↦ hle j (hsub j hj))
      (fun j hj ↦ hratio j (hsub_pred j hj))
    have ht1_mem : t + 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have ht_mem : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
    have hγt1_nn : 0 ≤ γ (t + 1) := hnn (t + 1) ht1_mem
    have hγt1_le : γ (t + 1) ≤ 1 / a := hle (t + 1) ht1_mem
    have hfactor_nn : 0 ≤ 1 - a * γ (t + 1) :=
      sub_nonneg.mpr ((le_div_iff₀' ha).mp (by simpa only [one_div] using hγt1_le))
    have hrat := hratio t (by simpa [Nat.add_sub_cancel] using ht_mem)
    have hstep1 :
        (1 - a * γ (t + 1)) *
            (∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l)) +
          γ (t + 1) ^ (p + 1) ≤
        (1 - a * γ (t + 1)) * ((2 / a) * γ t ^ p) + γ (t + 1) ^ (p + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hprev hfactor_nn) le_rfl
    have hstep2 :
        (1 - a * γ (t + 1)) * ((2 / a) * γ t ^ p) + γ (t + 1) ^ (p + 1) ≤
        (1 - a * γ (t + 1)) * ((2 / a) * ((1 + (a / 2) * γ (t + 1)) * γ (t + 1) ^ p)) +
          γ (t + 1) ^ (p + 1) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrat (div_nonneg (by norm_num) ha.le)) hfactor_nn) le_rfl
    have halg :
        (1 - a * γ (t + 1)) * ((2 / a) * ((1 + (a / 2) * γ (t + 1)) * γ (t + 1) ^ p)) +
            γ (t + 1) ^ (p + 1) =
          (2 / a - a * γ (t + 1) ^ 2) * γ (t + 1) ^ p := by
      have ha0 : a ≠ 0 := ha.ne'
      rw [pow_succ']
      field_simp
      ring
    have hfin : (2 / a - a * γ (t + 1) ^ 2) * γ (t + 1) ^ p ≤ (2 / a) * γ (t + 1) ^ p := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγt1_nn p)
      linarith [mul_nonneg ha.le (sq_nonneg (γ (t + 1)))]
    rw [sum_Icc_mul_prod_Icc_succ]
    exact hstep1.trans (hstep2.trans (halg ▸ hfin))

end Recurrences

/-! ### Nontrivial separation and sharpness witnesses -/

section Witnesses

/-- **Sharpness witness for `sum_pow_mul_prod_one_sub_le`**: replacing the ratio factor
`(a / 2) * γ (j + 1)` by `(a / 2) * γ (j + 1) ^ p` fails for `p = 2` (even when `0 < γ j < 1 / a`
for all `j`), witnessed at `a = 1 / 100`, `p = 2`, `t = 2`, `γ 1 = 99`, `γ 2 = 40`. -/
theorem exists_sum_pow_mul_prod_violation_of_pow_ratio :
    ∃ (a : ℝ) (γ : ℕ → ℝ) (p t : ℕ),
      0 < a ∧ 1 ≤ t ∧
      (∀ j ∈ Finset.Icc 1 t, 0 < γ j ∧ γ j < 1 / a) ∧
      (∀ j ∈ Finset.Icc 1 (t - 1),
        γ j ^ p ≤ (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p) ∧
      (2 / a) * γ t ^ p <
        ∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - a * γ l) := by
  refine ⟨1 / 100, fun j ↦ if j = 1 then 99 else 40, 2, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro j hj
    have hj12 : j = 1 ∨ j = 2 := by
      have hm := Finset.mem_Icc.mp hj
      omega
    rcases hj12 with rfl | rfl <;> norm_num
  · intro j hj
    have hj1 : j = 1 := by
      have hm := Finset.mem_Icc.mp hj
      omega
    subst hj1
    norm_num
  · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by norm_num)]
    have h22 : Finset.Icc 2 2 = {2} := by decide
    have h32 : Finset.Icc 3 2 = ∅ := by decide
    rw [h22, h32]
    norm_num

/-- **Strict clipping bias witness**: on `ℝ` with `μ = (1 / 4) • δ_3 + (3 / 4) • δ_{-1}`,
`g = id`, and `c = 1`, `μ` is a probability measure with `∫ g ∂μ = 0`, yet
`∫ clipVec 1 (g z) ∂μ = -1 / 2 ≠ 0`. -/
theorem exists_clipVec_strict_bias :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (g : ℝ → ℝ) (c : ℝ),
      0 < c ∧ Integrable g μ ∧ (∫ z, g z ∂μ) = 0 ∧
      (∫ z, clipVec c (g z) ∂μ) ≠ 0 ∧
      0 < ‖(∫ z, clipVec c (g z) ∂μ) - ∫ z, g z ∂μ‖ := by
  let w₁ : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  let w₂ : ℝ≥0∞ := ENNReal.ofReal (3 / 4)
  let μ : Measure ℝ := w₁ • Measure.dirac 3 + w₂ • Measure.dirac (-1)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      w₁, w₂, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have hint_id : Integrable (fun z : ℝ ↦ z) μ := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_clip : Integrable (fun z : ℝ ↦ clipVec 1 z) μ :=
    integrable_clipVec zero_le_one hint_id
  have h_eval : ∀ (f : ℝ → ℝ), Integrable f μ →
      ∫ z, f z ∂μ = (1 / 4 : ℝ) * f 3 + (3 / 4 : ℝ) * f (-1) := fun f hf ↦ by
    have hf1 : Integrable f (w₁ • Measure.dirac 3) :=
      hf.mono_measure (Measure.le_add_right le_rfl)
    have hf2 : Integrable f (w₂ • Measure.dirac (-1)) :=
      hf.mono_measure (Measure.le_add_left le_rfl)
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    simp only [w₁, w₂, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hg0 : ∫ z : ℝ, z ∂μ = 0 := by
    change ∫ z : ℝ, id z ∂μ = 0
    rw [h_eval id hint_id]
    norm_num
  have hc_eq : ∫ z : ℝ, clipVec 1 z ∂μ = -1 / 2 := by
    rw [h_eval (fun z ↦ clipVec 1 z) hint_clip,
      clipVec_real_eq zero_le_one 3, clipVec_real_eq zero_le_one (-1)]
    norm_num
  refine ⟨μ, hprob, id, 1, zero_lt_one, hint_id, hg0, ?_, ?_⟩
  · simp [hc_eq]
  · simp [hc_eq, hg0]

/-- **Nontrivial separation witness for `IsTVSensitive`**: the clamped mixture
`D x = (1 - p(x)) • δ_0 + p(x) • δ_1` with `p(x) = max 0 (min 1 x)` is a family of probability
measures that is `1`-total-variation sensitive and NOT `(1 / 2)`-total-variation sensitive. -/
theorem exists_isTVSensitive_and_not :
    ∃ D : ℝ → Measure ℝ,
      (∀ x, IsProbabilityMeasure (D x)) ∧ IsTVSensitive D 1 ∧ ¬ IsTVSensitive D (1 / 2) := by
  let p : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  let D : ℝ → Measure ℝ := fun x ↦
    ENNReal.ofReal (1 - p x) • Measure.dirac 0 + ENNReal.ofReal (p x) • Measure.dirac 1
  have hp_mem : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hp_lip : ∀ x x', |p x - p x'| ≤ |x - x'| := fun x x' ↦ by
    have h1 : |min (1 : ℝ) x - min 1 x'| ≤ |x - x'| := by
      simpa using abs_min_sub_min_le_max (1 : ℝ) x 1 x'
    simpa only [p, max_comm (0 : ℝ)] using
      (abs_max_sub_max_le_abs (min 1 x) (min 1 x') 0).trans h1
  have hprob : ∀ x, IsProbabilityMeasure (D x) := fun x ↦ ⟨by
    obtain ⟨hp0, hp1⟩ := hp_mem x
    simp only [D, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
    norm_num⟩
  have hsens1 : IsTVSensitive D 1 := by
    refine ⟨zero_le_one, fun x x' ↦ ?_⟩
    have hpx : IsProbabilityMeasure (D x) := hprob x
    have hpx' : IsProbabilityMeasure (D x') := hprob x'
    have huniv : (D x) univ = (D x') univ := by simp
    have hetv : MeasureTheory.etvDist (D x) (D x') ≤ 2 * ENNReal.ofReal |p x - p x'| := by
      rw [MeasureTheory.etvDist_le_two_mul_iff huniv]
      intro A _
      obtain ⟨hx0, hx1⟩ := hp_mem x
      obtain ⟨hx'0, hx'1⟩ := hp_mem x'
      have hsub_mem : ∀ _z : ℝ,
          ENNReal.ofReal (1 - p x) * Set.indicator A 1 0 +
            ENNReal.ofReal (p x) * Set.indicator A 1 1 ≤
          ENNReal.ofReal (1 - p x') * Set.indicator A 1 0 +
            ENNReal.ofReal (p x') * Set.indicator A 1 1 + ENNReal.ofReal |p x - p x'| := fun _ ↦ by
        by_cases h0 : (0 : ℝ) ∈ A <;> by_cases h1 : (1 : ℝ) ∈ A
        · simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, mul_one, Pi.one_apply]
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hx1) hx0,
            ← ENNReal.ofReal_add (sub_nonneg.mpr hx'1) hx'0]
          ring_nf
          exact le_self_add
        · simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, mul_one, mul_zero,
            add_zero, Pi.one_apply]
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hx'1) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (p x - p x')])
        · simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, mul_zero, mul_one,
            zero_add, Pi.one_apply]
          rw [← ENNReal.ofReal_add hx'0 (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (p x - p x')])
        · simp [h0, h1]
      simpa only [D, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply, Set.indicator_apply, Pi.one_apply] using hsub_mem 0
    have htv : MeasureTheory.tvDist (D x) (D x') ≤ 2 * |p x - p x'| := by
      rw [MeasureTheory.tvDist]
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using hreal
    have hlin := htv.trans (mul_le_mul_of_nonneg_left (hp_lip x x') (by norm_num))
    rw [Real.dist_eq, one_mul]
    linarith
  have hnot : ¬ IsTVSensitive D (1 / 2) := by
    intro h
    have h01 := h.2 0 1
    have hD0 : D 0 = Measure.dirac 0 := by simp [D, p]
    have hD1 : D 1 = Measure.dirac 1 := by simp [D, p]
    have htv01 : MeasureTheory.tvDist (D 0) (D 1) = 2 := by
      rw [hD0, hD1, MeasureTheory.tvDist_dirac_left]
      simp [Measure.real, Measure.dirac_apply']
    rw [htv01] at h01
    norm_num [Real.dist_eq] at h01
  exact ⟨D, hprob, hsens1, hnot⟩

end Witnesses

end Performative
