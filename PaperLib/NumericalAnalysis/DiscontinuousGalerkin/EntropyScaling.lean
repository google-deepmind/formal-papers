module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Convex.Basic

/-!
# Entropy Jensen Gaps and Multi-Entropy Cell-Average-Preserving Scaling Limiters

Reusable Layer 3 mathematical infrastructure for finite-measure entropy Jensen gaps, two-sided
quadratic variance bounds via Bregman divergences, and cell-average-preserving scaling limiters
enforcing arbitrary (finite or infinite) families of convex entropy inequalities simultaneously.

## Main declarations

* **Jensen gap and Bregman quadratic bounds**:
  `jensenGap`, `jensenGap_def`, `jensenGap_const`, `jensenGap_eq_setAverage_bregmanDivergence`,
  `jensenGap_ge_of_bregman_lower`, `jensenGap_le_of_bregman_upper`,
  `jensenGap_ge_div_measureReal`, `jensenGap_le_div_measureReal`,
  `jensenGap_nonneg_of_bregman_nonneg`.
* **Cell-average-preserving scaling path and profile**:
  `entropyScalingPath`, `entropyScalingPath_def`, `entropyScalingPath_apply`,
  `entropyScalingPath_zero`, `entropyScalingPath_one`, `entropyScalingPath_eq_convex_comb`,
  `entropyScalingPath_mem`, `setAverage_entropyScalingPath`, `entropyScalingProfile`,
  `entropyScalingProfile_def`, `entropyScalingProfile_one`, `entropyScalingProfile_zero`,
  `entropyScalingProfile_le_affine`.
* **Single- and multi-entropy scaling limiters**:
  `singleEntropyLimiterParam`, `singleEntropyLimiterParam_def`,
  `singleEntropyLimiterParam_eq_one_of_le`, `singleEntropyLimiterParam_eq_div_of_lt`,
  `singleEntropyLimiterParam_nonneg`, `singleEntropyLimiterParam_le_one`,
  `singleEntropyLimiterParam_mem_Icc`, `affine_bound_of_le_singleEntropyLimiterParam`,
  `affine_bound_singleEntropyLimiterParam`,
  `entropyScalingProfile_le_of_le_singleEntropyLimiterParam`,
  `entropyScalingProfile_singleEntropyLimiterParam_le`,
  `multiEntropyLimiterParam`, `multiEntropyLimiterParam_def`,
  `multiEntropyLimiterParam_eq_iInf`, `multiEntropyLimiterParam_of_isEmpty`,
  `multiEntropyLimiterParam_nonneg`, `multiEntropyLimiterParam_le_one`,
  `multiEntropyLimiterParam_mem_Icc`, `multiEntropyLimiterParam_le`,
  `entropyScalingPath_multiEntropyLimiterParam_mem`,
  `entropyScalingProfile_multiEntropyLimiterParam_le`.
* **Nontrivial positive and negative witnesses**:
  `singleEntropyLimiterParam_witness_fin2`, `multiEntropyLimiterParam_witness_fin2`,
  `singleEntropyLimiterParam_neg_witness_fin2`, `jensenGap_sign_witness_fin2`.

## References

* Valentin Carlier, Florent Renac, *Invariant domain preserving high-order spectral
  discontinuous approximations of hyperbolic systems*, arXiv:2203.05452 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### Auxiliary measure-theoretic helpers -/

section Helpers

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : Set X}

private lemma setAverage_mono_on {f g : X → ℝ} (hf : IntegrableOn f K μ)
    (hg : IntegrableOn g K μ) (hfg : ∀ x ∈ K, f x ≤ g x) :
    ⨍ x in K, f x ∂μ ≤ ⨍ x in K, g x ∂μ := by
  have hle : f ≤ᵐ[μ.restrict K] g :=
    (ae_restrict_iff₀ (hf.aestronglyMeasurable.nullMeasurableSet_le
      hg.aestronglyMeasurable)).2 (Filter.Eventually.of_forall hfg)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict hf hg hle)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

private lemma integrableOn_bregmanDivergence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η : E → ℝ} {u : X → E} (hKtop : μ K ≠ ⊤)
    (hu : IntegrableOn u K μ) (hηu : IntegrableOn (η ∘ u) K μ) (v : E) :
    IntegrableOn (fun x ↦ bregmanDivergence η (u x) v) K μ := by
  have hconst : IntegrableOn (fun _ : X ↦ η v) K μ := integrableOn_const hKtop
  have hlin : IntegrableOn (fun x ↦ fderiv ℝ η v (u x - v)) K μ :=
    (fderiv ℝ η v).integrable_comp (hu.sub (integrableOn_const hKtop))
  have heq : (fun x ↦ bregmanDivergence η (u x) v) =
      fun x ↦ (η (u x) - η v) - fderiv ℝ η v (u x - v) := by
    ext x
    exact bregmanDivergence_def η (u x) v
  rw [heq]; exact (hηu.sub hconst).sub hlin

end Helpers

/-! ### Jensen gap and quadratic Bregman bounds -/

section JensenGap

variable {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Jensen gap `(⨍ x in K, η (u x) ∂μ) - η (⨍ x in K, u x ∂μ)` of a scalar potential
`η : E → ℝ` and an `E`-valued field `u : X → E` over a subset `K` with respect to `μ`. -/
noncomputable def jensenGap (μ : Measure X) (K : Set X) (η : E → ℝ) (u : X → E) : ℝ :=
  (⨍ x in K, η (u x) ∂μ) - η (⨍ x in K, u x ∂μ)

/-- Definitional unfolding of `jensenGap`. -/
theorem jensenGap_def (μ : Measure X) (K : Set X) (η : E → ℝ) (u : X → E) :
    jensenGap μ K η u = (⨍ x in K, η (u x) ∂μ) - η (⨍ x in K, u x ∂μ) := rfl

/-- The Jensen gap of a constant field vanishes on any set of positive finite measure. -/
theorem jensenGap_const [CompleteSpace E] {μ : Measure X} {K : Set X} (hK0 : μ K ≠ 0)
    (hKtop : μ K ≠ ⊤) (η : E → ℝ) (c : E) :
    jensenGap μ K η (fun _ ↦ c) = 0 := by
  rw [jensenGap_def, setAverage_const hK0 hKtop, setAverage_const hK0 hKtop, sub_self]

/-- **Bregman representation of the Jensen gap**: on any set `K` of positive finite measure, the
Jensen gap of `η` and `u` equals the cell average of the Bregman divergence from `u x` to the cell
average `⨍ y in K, u y ∂μ`. -/
theorem jensenGap_eq_setAverage_bregmanDivergence [CompleteSpace E] {μ : Measure X} {K : Set X}
    {η : E → ℝ} {u : X → E} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hu : IntegrableOn u K μ) (hηu : IntegrableOn (η ∘ u) K μ) :
    jensenGap μ K η u = ⨍ x in K, bregmanDivergence η (u x) (⨍ y in K, u y ∂μ) ∂μ := by
  set uBar : E := ⨍ y in K, u y ∂μ
  set L : E →L[ℝ] ℝ := fderiv ℝ η uBar
  have hconst : IntegrableOn (fun _ : X ↦ η uBar) K μ := integrableOn_const hKtop
  have hdiff : IntegrableOn (fun x ↦ u x - uBar) K μ := hu.sub (integrableOn_const hKtop)
  have hlin_int : IntegrableOn (fun x ↦ L (u x - uBar)) K μ := L.integrable_comp hdiff
  have hlin_zero : ⨍ x in K, L (u x - uBar) ∂μ = 0 := by
    rw [setAverage_eq, L.integral_comp_comm hdiff, setAverage_sub_setAverage hKtop u,
      map_zero, smul_zero]
  have hηu' : IntegrableOn (fun x ↦ η (u x)) K μ := hηu
  have hsub : IntegrableOn (fun x ↦ η (u x) - η uBar) K μ := hηu'.sub hconst
  have heq : (fun x ↦ bregmanDivergence η (u x) uBar) =
      fun x ↦ (η (u x) - η uBar) - L (u x - uBar) := by
    ext x
    exact bregmanDivergence_def η (u x) uBar
  rw [heq, setAverage_fun_sub hsub hlin_int, hlin_zero, sub_zero,
    setAverage_fun_sub hηu' hconst, setAverage_const hK0 hKtop, jensenGap_def]

/-- **Quadratic lower bound on the Jensen gap**: if the Bregman divergence of `η` on a set `B`
dominates `(μ_η / 2) * ‖w - v‖ ^ 2`, then the Jensen gap over `K` is at least `(μ_η / 2)`
times the averaged squared fluctuation around the cell average. -/
theorem jensenGap_ge_of_bregman_lower [CompleteSpace E] {μ : Measure X} {K : Set X} {B : Set E}
    {η : E → ℝ} {u : X → E} {μ_η : ℝ} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hu : IntegrableOn u K μ) (hηu : IntegrableOn (η ∘ u) K μ)
    (hsq : IntegrableOn (fun x ↦ ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2) K μ)
    (huB : ∀ x ∈ K, u x ∈ B) (huBarB : (⨍ y in K, u y ∂μ) ∈ B)
    (hlow : ∀ w ∈ B, ∀ v ∈ B, (μ_η / 2) * ‖w - v‖ ^ 2 ≤ bregmanDivergence η w v) :
    (μ_η / 2) * (⨍ x in K, ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2 ∂μ) ≤
      jensenGap μ K η u := by
  rw [jensenGap_eq_setAverage_bregmanDivergence hK0 hKtop hu hηu, ← average_const_mul]
  exact setAverage_mono_on (hsq.const_mul (μ_η / 2))
    (integrableOn_bregmanDivergence hKtop hu hηu _)
    fun x hx ↦ hlow (u x) (huB x hx) _ huBarB

/-- **Quadratic upper bound on the Jensen gap**: if the Bregman divergence of `η` on a set `B` is
bounded above by `(ν_η / 2) * ‖w - v‖ ^ 2`, then the Jensen gap over `K` is bounded above by
`(ν_η / 2)` times the averaged squared fluctuation around the cell average. -/
theorem jensenGap_le_of_bregman_upper [CompleteSpace E] {μ : Measure X} {K : Set X} {B : Set E}
    {η : E → ℝ} {u : X → E} {ν_η : ℝ} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hu : IntegrableOn u K μ) (hηu : IntegrableOn (η ∘ u) K μ)
    (hsq : IntegrableOn (fun x ↦ ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2) K μ)
    (huB : ∀ x ∈ K, u x ∈ B) (huBarB : (⨍ y in K, u y ∂μ) ∈ B)
    (hupp : ∀ w ∈ B, ∀ v ∈ B, bregmanDivergence η w v ≤ (ν_η / 2) * ‖w - v‖ ^ 2) :
    jensenGap μ K η u ≤
      (ν_η / 2) * (⨍ x in K, ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2 ∂μ) := by
  rw [jensenGap_eq_setAverage_bregmanDivergence hK0 hKtop hu hηu, ← average_const_mul]
  exact setAverage_mono_on (integrableOn_bregmanDivergence hKtop hu hηu _)
    (hsq.const_mul (ν_η / 2))
    fun x hx ↦ hupp (u x) (huB x hx) _ huBarB

/-- `setIntegral` form of `jensenGap_ge_of_bregman_lower`, expressing the lower bound in terms of
`(μ_η / (2 * μ.real K))` and `∫ x in K, ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2 ∂μ`. -/
theorem jensenGap_ge_div_measureReal [CompleteSpace E] {μ : Measure X} {K : Set X} {B : Set E}
    {η : E → ℝ} {u : X → E} {μ_η : ℝ} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hu : IntegrableOn u K μ) (hηu : IntegrableOn (η ∘ u) K μ)
    (hsq : IntegrableOn (fun x ↦ ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2) K μ)
    (huB : ∀ x ∈ K, u x ∈ B) (huBarB : (⨍ y in K, u y ∂μ) ∈ B)
    (hlow : ∀ w ∈ B, ∀ v ∈ B, (μ_η / 2) * ‖w - v‖ ^ 2 ≤ bregmanDivergence η w v) :
    (μ_η / (2 * μ.real K)) * ∫ x in K, ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2 ∂μ ≤
      jensenGap μ K η u := by
  have h := jensenGap_ge_of_bregman_lower hK0 hKtop hu hηu hsq huB huBarB hlow
  rw [setAverage_eq, smul_eq_mul] at h
  convert h using 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- `setIntegral` form of `jensenGap_le_of_bregman_upper`, expressing the upper bound in terms of
`(ν_η / (2 * μ.real K))` and `∫ x in K, ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2 ∂μ`. -/
theorem jensenGap_le_div_measureReal [CompleteSpace E] {μ : Measure X} {K : Set X} {B : Set E}
    {η : E → ℝ} {u : X → E} {ν_η : ℝ} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hu : IntegrableOn u K μ) (hηu : IntegrableOn (η ∘ u) K μ)
    (hsq : IntegrableOn (fun x ↦ ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2) K μ)
    (huB : ∀ x ∈ K, u x ∈ B) (huBarB : (⨍ y in K, u y ∂μ) ∈ B)
    (hupp : ∀ w ∈ B, ∀ v ∈ B, bregmanDivergence η w v ≤ (ν_η / 2) * ‖w - v‖ ^ 2) :
    jensenGap μ K η u ≤
      (ν_η / (2 * μ.real K)) * ∫ x in K, ‖u x - ⨍ y in K, u y ∂μ‖ ^ 2 ∂μ := by
  have h := jensenGap_le_of_bregman_upper hK0 hKtop hu hηu hsq huB huBarB hupp
  rw [setAverage_eq, smul_eq_mul] at h
  convert h using 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Nonnegativity of the Jensen gap whenever the Bregman divergence of `η` is nonnegative on `B`,
without requiring square-integrability of fluctuations. -/
theorem jensenGap_nonneg_of_bregman_nonneg [CompleteSpace E] {μ : Measure X} {K : Set X}
    {B : Set E} {η : E → ℝ} {u : X → E} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hu : IntegrableOn u K μ) (hηu : IntegrableOn (η ∘ u) K μ)
    (huB : ∀ x ∈ K, u x ∈ B) (huBarB : (⨍ y in K, u y ∂μ) ∈ B)
    (hnn : ∀ w ∈ B, ∀ v ∈ B, 0 ≤ bregmanDivergence η w v) :
    0 ≤ jensenGap μ K η u := by
  rw [jensenGap_eq_setAverage_bregmanDivergence hK0 hKtop hu hηu, ← average_zero (μ.restrict K)]
  exact setAverage_mono_on integrableOn_zero
    (integrableOn_bregmanDivergence hKtop hu hηu _)
    fun x hx ↦ hnn (u x) (huB x hx) _ huBarB

end JensenGap

/-! ### Cell-average-preserving scaling path -/

section ScalingPath

variable {X : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cell-average-preserving linear scaling path `x ↦ uBar + θ • (u x - uBar)` interpolating
between the constant state `uBar` (at `θ = 0`) and the field `u` (at `θ = 1`). -/
def entropyScalingPath (uBar : E) (u : X → E) (θ : ℝ) (x : X) : E :=
  uBar + θ • (u x - uBar)

/-- Definitional unfolding of `entropyScalingPath`. -/
theorem entropyScalingPath_def (uBar : E) (u : X → E) (θ : ℝ) :
    entropyScalingPath uBar u θ = fun x ↦ uBar + θ • (u x - uBar) := rfl

@[simp, grind =]
theorem entropyScalingPath_apply (uBar : E) (u : X → E) (θ : ℝ) (x : X) :
    entropyScalingPath uBar u θ x = uBar + θ • (u x - uBar) := rfl

@[simp, grind =]
theorem entropyScalingPath_zero (uBar : E) (u : X → E) :
    entropyScalingPath uBar u 0 = fun _ ↦ uBar := by
  ext x
  simp [entropyScalingPath]

@[simp, grind =]
theorem entropyScalingPath_one (uBar : E) (u : X → E) :
    entropyScalingPath uBar u 1 = u := by
  ext x
  simp [entropyScalingPath]

/-- Convex-combination form `entropyScalingPath uBar u θ x = (1 - θ) • uBar + θ • u x`. -/
theorem entropyScalingPath_eq_convex_comb (uBar : E) (u : X → E) (θ : ℝ) (x : X) :
    entropyScalingPath uBar u θ x = (1 - θ) • uBar + θ • u x := by
  rw [entropyScalingPath_apply]
  module

/-- Convex invariant-region preservation along `entropyScalingPath` for `θ ∈ [0, 1]`. -/
theorem entropyScalingPath_mem {B : Set E} {uBar : E} {u : X → E} {θ : ℝ} {x : X}
    (hB : Convex ℝ B) (huBar : uBar ∈ B) (hu : u x ∈ B) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    entropyScalingPath uBar u θ x ∈ B := by
  rw [entropyScalingPath_eq_convex_comb]
  exact hB huBar hu (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)

end ScalingPath

/-! ### Entropy scaling profile and single-entropy scaling limiter -/

section SingleEntropyLimiter

variable {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cell-average preservation**: scaling `u` around its cell average `⨍ y in K, u y ∂μ` by
any real parameter `θ : ℝ` preserves the cell average over `K`. -/
theorem setAverage_entropyScalingPath [CompleteSpace E] {μ : Measure X} {K : Set X} {u : X → E}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hu : IntegrableOn u K μ) (θ : ℝ) :
    ⨍ x in K, entropyScalingPath (⨍ y in K, u y ∂μ) u θ x ∂μ =
      ⨍ y in K, u y ∂μ := by
  set uBar : E := ⨍ y in K, u y ∂μ
  have hconst : IntegrableOn (fun _ : X ↦ uBar) K μ := integrableOn_const hKtop
  have hscaled : IntegrableOn (fun x ↦ θ • (u x - uBar)) K μ := (hu.sub hconst).smul θ
  simp_rw [entropyScalingPath_apply]
  rw [setAverage_fun_add hconst hscaled, setAverage_const hK0 hKtop,
    average_const_smul, setAverage_fun_sub hu hconst, setAverage_const hK0 hKtop,
    sub_self, smul_zero, add_zero]

/-- Cell-averaged entropy `θ ↦ ⨍ x in K, η (entropyScalingPath uBar u θ x) ∂μ` along the
scaling path centered at `uBar`. -/
noncomputable def entropyScalingProfile (μ : Measure X) (K : Set X) (η : E → ℝ) (uBar : E)
    (u : X → E) (θ : ℝ) : ℝ :=
  ⨍ x in K, η (entropyScalingPath uBar u θ x) ∂μ

/-- Definitional unfolding of `entropyScalingProfile`. -/
theorem entropyScalingProfile_def (μ : Measure X) (K : Set X) (η : E → ℝ) (uBar : E)
    (u : X → E) (θ : ℝ) :
    entropyScalingProfile μ K η uBar u θ =
      ⨍ x in K, η (entropyScalingPath uBar u θ x) ∂μ :=
  rfl

@[simp, grind =]
theorem entropyScalingProfile_one (μ : Measure X) (K : Set X) (η : E → ℝ) (uBar : E)
    (u : X → E) :
    entropyScalingProfile μ K η uBar u 1 = ⨍ x in K, η (u x) ∂μ := by
  simp [entropyScalingProfile]

/-- At `θ = 0`, the entropy scaling profile evaluates to `η uBar` on any set of positive finite
measure. -/
theorem entropyScalingProfile_zero {μ : Measure X} {K : Set X} (hK0 : μ K ≠ 0)
    (hKtop : μ K ≠ ⊤) (η : E → ℝ) (uBar : E) (u : X → E) :
    entropyScalingProfile μ K η uBar u 0 = η uBar := by
  simp [entropyScalingProfile, setAverage_const hK0 hKtop]

/-- **Secant (affine) upper bound for the entropy scaling profile**: for a convex entropy `η` on
`B` and `θ ∈ [0, 1]`, the scaled cell-averaged entropy lies below the affine chord connecting
`η uBar` (at `θ = 0`) to `entropyScalingProfile μ K η uBar u 1` (at `θ = 1`). -/
theorem entropyScalingProfile_le_affine {μ : Measure X} {K : Set X} {B : Set E} {η : E → ℝ}
    {uBar : E} {u : X → E} {θ : ℝ} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hη : ConvexOn ℝ B η) (huBar : uBar ∈ B) (huB : ∀ x ∈ K, u x ∈ B)
    (hηu : IntegrableOn (η ∘ u) K μ)
    (hηθ : IntegrableOn (fun x ↦ η (entropyScalingPath uBar u θ x)) K μ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    entropyScalingProfile μ K η uBar u θ ≤
      η uBar + θ * (entropyScalingProfile μ K η uBar u 1 - η uBar) := by
  have hconst : IntegrableOn (fun _ : X ↦ (1 - θ) * η uBar) K μ := integrableOn_const hKtop
  have hterm : IntegrableOn (fun x ↦ θ * η (u x)) K μ := hηu.const_mul θ
  have hpw : ∀ x ∈ K,
      η (entropyScalingPath uBar u θ x) ≤ (1 - θ) * η uBar + θ * η (u x) := fun x hx ↦ by
    rw [entropyScalingPath_eq_convex_comb]
    simpa only [smul_eq_mul] using
      hη.2 huBar (huB x hx) (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
  have hle := setAverage_mono_on hηθ (hconst.add hterm) hpw
  rw [setAverage_add hconst hterm, setAverage_const hK0 hKtop, average_const_mul] at hle
  rw [entropyScalingProfile_def, entropyScalingProfile_one]
  linarith

/-- Explicit single-entropy scaling limiter parameter enforcing a cell-averaged entropy budget
`budget` via the affine secant bound: equals `1` if the unscaled profile already satisfies the
budget, and `(budget - η uBar) / (E₁ - η uBar)` otherwise. -/
noncomputable def singleEntropyLimiterParam (μ : Measure X) (K : Set X) (η : E → ℝ) (uBar : E)
    (u : X → E) (budget : ℝ) : ℝ :=
  if entropyScalingProfile μ K η uBar u 1 ≤ budget then 1
  else (budget - η uBar) / (entropyScalingProfile μ K η uBar u 1 - η uBar)

/-- Definitional unfolding of `singleEntropyLimiterParam`. -/
theorem singleEntropyLimiterParam_def (μ : Measure X) (K : Set X) (η : E → ℝ) (uBar : E)
    (u : X → E) (budget : ℝ) :
    singleEntropyLimiterParam μ K η uBar u budget =
      if entropyScalingProfile μ K η uBar u 1 ≤ budget then 1
      else (budget - η uBar) / (entropyScalingProfile μ K η uBar u 1 - η uBar) :=
  rfl

/-- If the unscaled cell-averaged entropy already lies below `budget`, no limiting is applied
(`singleEntropyLimiterParam = 1`). -/
theorem singleEntropyLimiterParam_eq_one_of_le {μ : Measure X} {K : Set X} {η : E → ℝ}
    {uBar : E} {u : X → E} {budget : ℝ}
    (h : entropyScalingProfile μ K η uBar u 1 ≤ budget) :
    singleEntropyLimiterParam μ K η uBar u budget = 1 := by
  simp only [singleEntropyLimiterParam_def, h, ↓reduceIte]

/-- If the unscaled cell-averaged entropy strictly exceeds `budget`, `singleEntropyLimiterParam`
equals `(budget - η uBar) / (entropyScalingProfile μ K η uBar u 1 - η uBar)`. -/
theorem singleEntropyLimiterParam_eq_div_of_lt {μ : Measure X} {K : Set X} {η : E → ℝ}
    {uBar : E} {u : X → E} {budget : ℝ}
    (h : budget < entropyScalingProfile μ K η uBar u 1) :
    singleEntropyLimiterParam μ K η uBar u budget =
      (budget - η uBar) / (entropyScalingProfile μ K η uBar u 1 - η uBar) := by
  simp only [singleEntropyLimiterParam_def, not_le.mpr h, ↓reduceIte]

/-- Under the feasibility condition `η uBar ≤ budget`, the single-entropy limiter parameter is
nonnegative. -/
theorem singleEntropyLimiterParam_nonneg {μ : Measure X} {K : Set X} {η : E → ℝ} {uBar : E}
    {u : X → E} {budget : ℝ} (hbudget : η uBar ≤ budget) :
    0 ≤ singleEntropyLimiterParam μ K η uBar u budget := by
  rw [singleEntropyLimiterParam_def]
  split_ifs with h
  · exact zero_le_one
  · push Not at h
    exact div_nonneg (sub_nonneg.mpr hbudget) (sub_nonneg.mpr (hbudget.trans h.le))

/-- Under the feasibility condition `η uBar ≤ budget`, the single-entropy limiter parameter is at
most `1`. -/
theorem singleEntropyLimiterParam_le_one {μ : Measure X} {K : Set X} {η : E → ℝ} {uBar : E}
    {u : X → E} {budget : ℝ} (hbudget : η uBar ≤ budget) :
    singleEntropyLimiterParam μ K η uBar u budget ≤ 1 := by
  rw [singleEntropyLimiterParam_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hden : 0 < entropyScalingProfile μ K η uBar u 1 - η uBar := by linarith
    exact (div_le_one hden).mpr (by linarith)

/-- Under `η uBar ≤ budget`, the single-entropy limiter parameter lies in `[0, 1]`. -/
theorem singleEntropyLimiterParam_mem_Icc {μ : Measure X} {K : Set X} {η : E → ℝ} {uBar : E}
    {u : X → E} {budget : ℝ} (hbudget : η uBar ≤ budget) :
    singleEntropyLimiterParam μ K η uBar u budget ∈ Icc (0 : ℝ) 1 :=
  ⟨singleEntropyLimiterParam_nonneg hbudget, singleEntropyLimiterParam_le_one hbudget⟩

/-- Any parameter `θ ∈ [0, singleEntropyLimiterParam μ K η uBar u budget]` satisfies the affine
secant budget inequality `η uBar + θ * (E₁ - η uBar) ≤ budget`. -/
theorem affine_bound_of_le_singleEntropyLimiterParam {μ : Measure X} {K : Set X} {η : E → ℝ}
    {uBar : E} {u : X → E} {budget θ : ℝ} (hbudget : η uBar ≤ budget) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ singleEntropyLimiterParam μ K η uBar u budget) :
    η uBar + θ * (entropyScalingProfile μ K η uBar u 1 - η uBar) ≤ budget := by
  rw [singleEntropyLimiterParam_def] at hθ
  split_ifs at hθ with h
  · have h1 : (1 - θ) * η uBar ≤ (1 - θ) * budget :=
      mul_le_mul_of_nonneg_left hbudget (sub_nonneg.mpr hθ)
    have h2 : θ * entropyScalingProfile μ K η uBar u 1 ≤ θ * budget :=
      mul_le_mul_of_nonneg_left h hθ0
    linarith
  · push Not at h
    have hden : 0 < entropyScalingProfile μ K η uBar u 1 - η uBar := by linarith
    have hmul : θ * (entropyScalingProfile μ K η uBar u 1 - η uBar) ≤ budget - η uBar :=
      (le_div_iff₀ hden).mp hθ
    linarith

/-- At `θ = singleEntropyLimiterParam μ K η uBar u budget`, the affine secant upper bound is
at most `budget`. -/
theorem affine_bound_singleEntropyLimiterParam {μ : Measure X} {K : Set X} {η : E → ℝ}
    {uBar : E} {u : X → E} {budget : ℝ} (hbudget : η uBar ≤ budget) :
    η uBar + singleEntropyLimiterParam μ K η uBar u budget *
        (entropyScalingProfile μ K η uBar u 1 - η uBar) ≤ budget :=
  affine_bound_of_le_singleEntropyLimiterParam hbudget
    (singleEntropyLimiterParam_nonneg hbudget) le_rfl

/-- **Single-entropy scaling budget guarantee**: any parameter
`θ ∈ [0, singleEntropyLimiterParam μ K η uBar u budget]` enforces
`entropyScalingProfile μ K η uBar u θ ≤ budget`. -/
theorem entropyScalingProfile_le_of_le_singleEntropyLimiterParam {μ : Measure X} {K : Set X}
    {B : Set E} {η : E → ℝ} {uBar : E} {u : X → E} {budget θ : ℝ} (hK0 : μ K ≠ 0)
    (hKtop : μ K ≠ ⊤) (hη : ConvexOn ℝ B η) (huBar : uBar ∈ B)
    (huB : ∀ x ∈ K, u x ∈ B) (hηu : IntegrableOn (η ∘ u) K μ)
    (hηθ : IntegrableOn (fun x ↦ η (entropyScalingPath uBar u θ x)) K μ)
    (hbudget : η uBar ≤ budget) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ singleEntropyLimiterParam μ K η uBar u budget) :
    entropyScalingProfile μ K η uBar u θ ≤ budget :=
  (entropyScalingProfile_le_affine hK0 hKtop hη huBar huB hηu hηθ
    ⟨hθ0, hθ.trans (singleEntropyLimiterParam_le_one hbudget)⟩).trans
    (affine_bound_of_le_singleEntropyLimiterParam hbudget hθ0 hθ)

/-- Specialization of `entropyScalingProfile_le_of_le_singleEntropyLimiterParam` at
`θ = singleEntropyLimiterParam μ K η uBar u budget`. -/
theorem entropyScalingProfile_singleEntropyLimiterParam_le {μ : Measure X} {K : Set X}
    {B : Set E} {η : E → ℝ} {uBar : E} {u : X → E} {budget : ℝ} (hK0 : μ K ≠ 0)
    (hKtop : μ K ≠ ⊤) (hη : ConvexOn ℝ B η) (huBar : uBar ∈ B)
    (huB : ∀ x ∈ K, u x ∈ B) (hηu : IntegrableOn (η ∘ u) K μ)
    (hηθ : IntegrableOn (fun x ↦ η (entropyScalingPath uBar u
      (singleEntropyLimiterParam μ K η uBar u budget) x)) K μ)
    (hbudget : η uBar ≤ budget) :
    entropyScalingProfile μ K η uBar u
      (singleEntropyLimiterParam μ K η uBar u budget) ≤ budget :=
  entropyScalingProfile_le_of_le_singleEntropyLimiterParam hK0 hKtop hη huBar huB hηu hηθ
    hbudget (singleEntropyLimiterParam_nonneg hbudget) le_rfl

end SingleEntropyLimiter

/-! ### Multi-entropy scaling limiter -/

section MultiEntropyLimiter

variable {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multi-entropy scaling limiter parameter over an arbitrary index type `ι` (finite or infinite),
defined as the infimum of the single-entropy limiter parameters when `ι` is nonempty and `1`
when `ι` is empty. -/
noncomputable def multiEntropyLimiterParam {ι : Type*} (μ : Measure X) (K : Set X)
    (η : ι → E → ℝ) (uBar : E) (u : X → E) (budget : ι → ℝ) : ℝ :=
  have := Classical.propDecidable (Nonempty ι)
  if Nonempty ι then ⨅ q : ι, singleEntropyLimiterParam μ K (η q) uBar u (budget q) else 1

/-- Definitional unfolding of `multiEntropyLimiterParam`. -/
theorem multiEntropyLimiterParam_def {ι : Type*} (μ : Measure X) (K : Set X)
    (η : ι → E → ℝ) (uBar : E) (u : X → E) (budget : ι → ℝ) :
    multiEntropyLimiterParam μ K η uBar u budget =
      have := Classical.propDecidable (Nonempty ι)
      if Nonempty ι then ⨅ q : ι, singleEntropyLimiterParam μ K (η q) uBar u (budget q)
      else 1 :=
  rfl

/-- For a nonempty family `ι`, `multiEntropyLimiterParam` equals the infimum of the individual
single-entropy limiter parameters. -/
theorem multiEntropyLimiterParam_eq_iInf {ι : Type*} [Nonempty ι] (μ : Measure X) (K : Set X)
    (η : ι → E → ℝ) (uBar : E) (u : X → E) (budget : ι → ℝ) :
    multiEntropyLimiterParam μ K η uBar u budget =
      ⨅ q : ι, singleEntropyLimiterParam μ K (η q) uBar u (budget q) := by
  simp only [multiEntropyLimiterParam_def, ‹Nonempty ι›, ↓reduceIte]

/-- For an empty index type `ι`, `multiEntropyLimiterParam` defaults to `1` (no limiting). -/
@[simp, grind =]
theorem multiEntropyLimiterParam_of_isEmpty {ι : Type*} [IsEmpty ι] (μ : Measure X) (K : Set X)
    (η : ι → E → ℝ) (uBar : E) (u : X → E) (budget : ι → ℝ) :
    multiEntropyLimiterParam μ K η uBar u budget = 1 := by
  simp only [multiEntropyLimiterParam_def, not_nonempty_iff.mpr ‹IsEmpty ι›, ↓reduceIte]

/-- Under the family feasibility condition `∀ q, η q uBar ≤ budget q`, the multi-entropy
limiter parameter is nonnegative. -/
theorem multiEntropyLimiterParam_nonneg {ι : Type*} {μ : Measure X} {K : Set X}
    {η : ι → E → ℝ} {uBar : E} {u : X → E} {budget : ι → ℝ}
    (hbudget : ∀ q : ι, η q uBar ≤ budget q) :
    0 ≤ multiEntropyLimiterParam μ K η uBar u budget := by
  by_cases hι : Nonempty ι
  · rw [multiEntropyLimiterParam_eq_iInf]
    exact le_ciInf fun q ↦ singleEntropyLimiterParam_nonneg (hbudget q)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [multiEntropyLimiterParam_of_isEmpty]
    exact zero_le_one

/-- For every index `q : ι`, the multi-entropy limiter parameter is at most the single-entropy
limiter parameter for `η q` (whether `ι` is finite or infinite, attained or not). -/
theorem multiEntropyLimiterParam_le {ι : Type*} {μ : Measure X} {K : Set X}
    {η : ι → E → ℝ} {uBar : E} {u : X → E} {budget : ι → ℝ}
    (hbudget : ∀ r : ι, η r uBar ≤ budget r) (q : ι) :
    multiEntropyLimiterParam μ K η uBar u budget ≤
      singleEntropyLimiterParam μ K (η q) uBar u (budget q) := by
  have : Nonempty ι := ⟨q⟩
  rw [multiEntropyLimiterParam_eq_iInf]
  exact ciInf_le
    ⟨0, forall_mem_range.mpr fun r ↦ singleEntropyLimiterParam_nonneg (hbudget r)⟩ q

/-- Under `∀ q, η q uBar ≤ budget q`, the multi-entropy limiter parameter is at most `1`. -/
theorem multiEntropyLimiterParam_le_one {ι : Type*} {μ : Measure X} {K : Set X}
    {η : ι → E → ℝ} {uBar : E} {u : X → E} {budget : ι → ℝ}
    (hbudget : ∀ q : ι, η q uBar ≤ budget q) :
    multiEntropyLimiterParam μ K η uBar u budget ≤ 1 := by
  by_cases hι : Nonempty ι
  · obtain ⟨q⟩ := hι
    exact (multiEntropyLimiterParam_le hbudget q).trans
      (singleEntropyLimiterParam_le_one (hbudget q))
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [multiEntropyLimiterParam_of_isEmpty]

/-- Under `∀ q, η q uBar ≤ budget q`, the multi-entropy limiter parameter lies in `[0, 1]`. -/
theorem multiEntropyLimiterParam_mem_Icc {ι : Type*} {μ : Measure X} {K : Set X}
    {η : ι → E → ℝ} {uBar : E} {u : X → E} {budget : ι → ℝ}
    (hbudget : ∀ q : ι, η q uBar ≤ budget q) :
    multiEntropyLimiterParam μ K η uBar u budget ∈ Icc (0 : ℝ) 1 :=
  ⟨multiEntropyLimiterParam_nonneg hbudget, multiEntropyLimiterParam_le_one hbudget⟩

/-- Convex invariant-region preservation under the multi-entropy scaling limiter. -/
theorem entropyScalingPath_multiEntropyLimiterParam_mem {ι : Type*} {μ : Measure X} {K : Set X}
    {B : Set E} {η : ι → E → ℝ} {uBar : E} {u : X → E} {budget : ι → ℝ} {x : X}
    (hB : Convex ℝ B) (huBar : uBar ∈ B) (hu : u x ∈ B)
    (hbudget : ∀ r : ι, η r uBar ≤ budget r) :
    entropyScalingPath uBar u (multiEntropyLimiterParam μ K η uBar u budget) x ∈ B :=
  entropyScalingPath_mem hB huBar hu (multiEntropyLimiterParam_mem_Icc hbudget)

/-- **Multi-entropy scaling theorem**: for an arbitrary (finite or infinite) index type `ι` and
any feasible budget family `∀ r, η r uBar ≤ budget r`, scaling along `entropyScalingPath` by
`multiEntropyLimiterParam` simultaneously enforces every convex entropy budget `budget q`,
whether or not the infimum is attained. -/
theorem entropyScalingProfile_multiEntropyLimiterParam_le {ι : Type*} {μ : Measure X} {K : Set X}
    {B : Set E} {η : ι → E → ℝ} {uBar : E} {u : X → E} {budget : ι → ℝ} {q : ι}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hη : ConvexOn ℝ B (η q)) (huBar : uBar ∈ B)
    (huB : ∀ x ∈ K, u x ∈ B) (hηu : IntegrableOn (η q ∘ u) K μ)
    (hηθ : IntegrableOn (fun x ↦ η q (entropyScalingPath uBar u
      (multiEntropyLimiterParam μ K η uBar u budget) x)) K μ)
    (hbudget : ∀ r : ι, η r uBar ≤ budget r) :
    entropyScalingProfile μ K (η q) uBar u
      (multiEntropyLimiterParam μ K η uBar u budget) ≤ budget q :=
  entropyScalingProfile_le_of_le_singleEntropyLimiterParam hK0 hKtop hη huBar huB hηu hηθ
    (hbudget q) (multiEntropyLimiterParam_nonneg hbudget) (multiEntropyLimiterParam_le hbudget q)

end MultiEntropyLimiter

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private lemma setAverage_count_univ_fin2 (f : Fin 2 → ℝ) :
    ⨍ x in (univ : Set (Fin 2)), f x ∂Measure.count = (f 0 + f 1) / 2 := by
  rw [Measure.restrict_univ, average_count, Finset.expect_univ, Fin.sum_univ_two, Fintype.card_fin]
  simp only [Nat.cast_ofNat, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_ofNat]
  ring

/-- Concrete two-point witness on `(Fin 2, Measure.count, Set.univ)` for `u = ![-1, 1]`,
`η(x) = x ^ 2 / 2`, and `budget = 1 / 8`: the single-entropy limiter parameter is strictly in
`(0, 1)` (`= 1 / 4`), the scaled entropy profile drops to `1 / 32 ≤ 1 / 8`, and the cell average
remains `0`. -/
theorem singleEntropyLimiterParam_witness_fin2 :
    let u : Fin 2 → ℝ := ![(-1 : ℝ), 1]
    let η : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let θ := singleEntropyLimiterParam Measure.count (univ : Set (Fin 2)) η 0 u (1 / 8)
    (⨍ x in (univ : Set (Fin 2)), u x ∂Measure.count = 0) ∧
      θ = 1 / 4 ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      entropyScalingProfile Measure.count (univ : Set (Fin 2)) η 0 u θ = 1 / 32 ∧
      entropyScalingProfile Measure.count (univ : Set (Fin 2)) η 0 u θ ≤ 1 / 8 ∧
      ⨍ x in (univ : Set (Fin 2)), entropyScalingPath 0 u θ x ∂Measure.count = 0 := by
  intro u η θ
  have huBar : ⨍ x in (univ : Set (Fin 2)), u x ∂Measure.count = 0 := by
    rw [setAverage_count_univ_fin2]; norm_num [u]
  have hE1 : entropyScalingProfile Measure.count (univ : Set (Fin 2)) η 0 u 1 = 1 / 2 := by
    rw [entropyScalingProfile_one, setAverage_count_univ_fin2]; norm_num [u, η]
  have hθ : θ = 1 / 4 := by
    dsimp only [θ]; rw [singleEntropyLimiterParam_eq_div_of_lt (by linarith [hE1]), hE1]
    norm_num [η]
  have hprof : entropyScalingProfile Measure.count (univ : Set (Fin 2)) η 0 u θ = 1 / 32 := by
    rw [hθ, entropyScalingProfile_def, setAverage_count_univ_fin2]
    norm_num [u, η, entropyScalingPath_apply]
  have havg : ⨍ x in (univ : Set (Fin 2)), entropyScalingPath 0 u θ x ∂Measure.count = 0 := by
    rw [hθ, setAverage_count_univ_fin2]; norm_num [u, entropyScalingPath_apply]
  exact ⟨huBar, hθ, ⟨by linarith, by linarith⟩, hprof, by linarith, havg⟩

/-- Concrete two-entropy witness (`ι = Fin 2`) on `(Fin 2, Measure.count, Set.univ)` with
`u = ![-1, 1]`, distinct convex entropies `η₀(x) = x ^ 2 / 2` and `η₁(x) = x ^ 4 / 2`, and
budgets `1 / 4` and `1 / 8`: `multiEntropyLimiterParam = 1 / 4` simultaneously enforces both
budgets. -/
theorem multiEntropyLimiterParam_witness_fin2 :
    let u : Fin 2 → ℝ := ![(-1 : ℝ), 1]
    let ηs : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2 / 2, fun x ↦ x ^ 4 / 2]
    let budget : Fin 2 → ℝ := ![1 / 4, 1 / 8]
    let θ := multiEntropyLimiterParam Measure.count (univ : Set (Fin 2)) ηs 0 u budget
    θ = 1 / 4 ∧
      ∀ q : Fin 2,
        entropyScalingProfile Measure.count (univ : Set (Fin 2)) (ηs q) 0 u θ ≤ budget q := by
  intro u ηs budget θ
  have hE1_0 : entropyScalingProfile Measure.count (univ : Set (Fin 2)) (ηs 0) 0 u 1 = 1 / 2 := by
    rw [entropyScalingProfile_one, setAverage_count_univ_fin2]; norm_num [u, ηs]
  have hE1_1 : entropyScalingProfile Measure.count (univ : Set (Fin 2)) (ηs 1) 0 u 1 = 1 / 2 := by
    rw [entropyScalingProfile_one, setAverage_count_univ_fin2]; norm_num [u, ηs]
  have hθ0 : singleEntropyLimiterParam Measure.count (univ : Set (Fin 2)) (ηs 0) 0 u
      (budget 0) = 1 / 2 := by
    rw [singleEntropyLimiterParam_eq_div_of_lt (by norm_num [budget, hE1_0]), hE1_0]
    norm_num [ηs, budget]
  have hθ1 : singleEntropyLimiterParam Measure.count (univ : Set (Fin 2)) (ηs 1) 0 u
      (budget 1) = 1 / 4 := by
    rw [singleEntropyLimiterParam_eq_div_of_lt (by norm_num [budget, hE1_1]), hE1_1]
    norm_num [ηs, budget]
  have hfeas : ∀ q : Fin 2, ηs q 0 ≤ budget q := by
    rw [Fin.forall_fin_two]; norm_num [ηs, budget]
  have hθ : θ = 1 / 4 := by
    apply le_antisymm
    · exact (multiEntropyLimiterParam_le hfeas (1 : Fin 2)).trans_eq hθ1
    · dsimp only [θ]; rw [multiEntropyLimiterParam_eq_iInf]
      exact le_ciInf (Fin.forall_fin_two.mpr ⟨by linarith [hθ0], by linarith [hθ1]⟩)
  refine ⟨hθ, ?_⟩
  rw [Fin.forall_fin_two, hθ]
  constructor <;>
  · rw [entropyScalingProfile_def, setAverage_count_univ_fin2]
    norm_num [u, ηs, budget, entropyScalingPath_apply]

/-- Negative sharpness witness: when the feasibility condition `η uBar ≤ budget` is violated
(`budget = -1 < η 0 = 0`), `singleEntropyLimiterParam` becomes strictly negative (`= -2 < 0`). -/
theorem singleEntropyLimiterParam_neg_witness_fin2 :
    let u : Fin 2 → ℝ := ![(-1 : ℝ), 1]
    let η : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    (-1 : ℝ) < η 0 ∧
      singleEntropyLimiterParam Measure.count (univ : Set (Fin 2)) η 0 u (-1) = -2 ∧
      singleEntropyLimiterParam Measure.count (univ : Set (Fin 2)) η 0 u (-1) < 0 := by
  intro u η
  have hE1 : entropyScalingProfile Measure.count (univ : Set (Fin 2)) η 0 u 1 = 1 / 2 := by
    rw [entropyScalingProfile_one, setAverage_count_univ_fin2]; norm_num [u, η]
  have hval : singleEntropyLimiterParam Measure.count (univ : Set (Fin 2)) η 0 u (-1) = -2 := by
    rw [singleEntropyLimiterParam_eq_div_of_lt (by linarith [hE1]), hE1]; norm_num [η]
  exact ⟨by norm_num [η], hval, by linarith⟩

/-- Positive and negative sign-separation witnesses for `jensenGap` on `(Fin 2, Measure.count)`:
strictly positive (`= 1 / 2`) for `x ↦ x ^ 2 / 2` and strictly negative (`= -1 / 2`) for
`x ↦ -(x ^ 2 / 2)`. -/
theorem jensenGap_sign_witness_fin2 :
    let u : Fin 2 → ℝ := ![(-1 : ℝ), 1]
    let ηPos : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let ηNeg : ℝ → ℝ := fun x ↦ -(x ^ 2 / 2)
    jensenGap Measure.count (univ : Set (Fin 2)) ηPos u = 1 / 2 ∧
      0 < jensenGap Measure.count (univ : Set (Fin 2)) ηPos u ∧
      jensenGap Measure.count (univ : Set (Fin 2)) ηNeg u = -(1 / 2) ∧
      jensenGap Measure.count (univ : Set (Fin 2)) ηNeg u < 0 := by
  intro u ηPos ηNeg
  have hpos : jensenGap Measure.count (univ : Set (Fin 2)) ηPos u = 1 / 2 := by
    rw [jensenGap_def, setAverage_count_univ_fin2, setAverage_count_univ_fin2]; norm_num [u, ηPos]
  have hneg :
      jensenGap Measure.count (univ : Set (Fin 2)) ηNeg u = -(1 / 2) := by
    rw [jensenGap_def, setAverage_count_univ_fin2, setAverage_count_univ_fin2]; norm_num [u, ηNeg]
  exact ⟨hpos, by linarith, hneg, by linarith⟩

end Witnesses

end NumericalAnalysis.DiscontinuousGalerkin
