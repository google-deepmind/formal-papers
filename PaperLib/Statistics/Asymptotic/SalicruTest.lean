module

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Salicrú Two-Sample Divergence Tests, Quadratic-Remainder Chi-Squared Asymptotics, and Duality

This module formalizes the general two-sample divergence test statistic of Salicrú et al.
(1994), asymptotic chi-squared quantile calibration for arbitrary sequences of test statistics
converging in distribution to a positive-degree chi-squared law, the bivariate quadratic-remainder
$\chi^2_1$ limit theorem for two-sample divergence statistics, and Lehmann–Romano confidence-region
duality for threshold and chi-squared acceptance regions:

1. **Two-sample Salicrú divergence statistic and chi-squared decision regions**:
   `ProbabilityTheory.twoSampleDivergenceStat` defines the harmonic-size scaled statistic
   `2 * N₁ * N₂ / (N₁ + N₂) * v * d θ₁ θ₂`, paired with level-`α` chi-squared acceptance and
   rejection sets `ProbabilityTheory.chiSquaredAcceptSet` and
   `ProbabilityTheory.chiSquaredRejectSet`.
2. **Chi-squared quantile calibration and asymptotic level control**:
   exact CDF-quantile inversion `ProbabilityTheory.cdf_chiSquaredMeasure_quantile`, positivity
   `ProbabilityTheory.chiSquaredMeasure_quantile_pos`, and asymptotic acceptance/rejection limits
   `ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile` and
   `ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile` for any family of statistics
   converging in distribution to `TauCeti.Probability.chiSquaredMeasure k` (`0 < k`).
3. **Bivariate quadratic-remainder $\chi^2_1$ asymptotic theorem**:
   when `r₁, r₂` converge in probability to `r₀`, their standardized difference
   `Z i ω = √((N₁ i * N₂ i) / (N₁ i + N₂ i)) * (r₁ i ω - r₂ i ω) / σ` converges in distribution to
   `gaussianReal 0 1`, and a bivariate contrast `D` vanishes on the diagonal near `r₀` with
   quadratic Hessian limit `1 / (2 * v * σ ^ 2)` off the diagonal, the quadratic remainder
   `twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω) - (Z i ω) ^ 2` vanishes in
   probability (`ProbabilityTheory.tendsto_measureReal_abs_twoSampleDivergenceStat_sub_sq_ge`),
   yielding the $\chi^2_1$ weak limit
   `ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one` and asymptotic
   level-`α` calibration.
4. **Confidence-region duality bridge**:
   exact identification of `ProbabilityTheory.dualConfidenceRegion` for sublevel and chi-squared
   acceptance sets, finite-sample equivalence with `ProbabilityTheory.IsConfidenceRegion`, and
   asymptotic `(1 - α)`-coverage under chi-squared weak limits.
5. **Active non-vacuity witness**:
   `ProbabilityTheory.exists_tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one_witness`
   instantiates the core theorem on `(ℝ, gaussianReal 0 1)` with a non-quadratic contrast
   `D x y = (x - y) ^ 2 / 2 + (x - y) ^ 4` whose remainder is genuinely nonzero at every finite
   sample size.

## Main declarations

* `ProbabilityTheory.twoSampleDivergenceStat`, `ProbabilityTheory.chiSquaredAcceptSet`,
  `ProbabilityTheory.chiSquaredRejectSet`
* `ProbabilityTheory.cdf_chiSquaredMeasure_quantile`,
  `ProbabilityTheory.chiSquaredMeasure_quantile_pos`,
  `ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile`,
  `ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile`
* `ProbabilityTheory.tendsto_measureReal_abs_twoSampleDivergenceStat_sub_sq_ge`,
  `ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one`,
  `ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile_twoSampleDivergenceStat`,
  `ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat`
* `ProbabilityTheory.dualConfidenceRegion_sublevel_eq`,
  `ProbabilityTheory.dualConfidenceRegion_chiSquaredAcceptSet_eq`,
  `ProbabilityTheory.isConfidenceRegion_dualConfidenceRegion_sublevel_iff`,
  `ProbabilityTheory.isConfidenceRegion_dualConfidenceRegion_chiSquaredAcceptSet_iff`,
  `ProbabilityTheory.tendsto_measureReal_mem_dualConfidenceRegion_chiSquaredAcceptSet`,
  `ProbabilityTheory.tendsto_measureReal_mem_dualConfidenceRegion_twoSampleDivergenceStat`
* `ProbabilityTheory.exists_tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one_witness`

## References

* M. Salicrú, D. Morales, M. L. Menéndez, and L. Pardo, *On the applications of divergence type
  measures in testing statistical hypotheses*, J. Multivariate Anal. 51 (1994), 372–391.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, §3.5.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Two-Sample Salicrú Divergence Statistic and Chi-Squared Decision Sets -/

section Definitions

/-- The two-sample Salicrú divergence test statistic
$\frac{2 N_1 N_2}{N_1 + N_2} v \, d(\theta_1, \theta_2)$ comparing two parameter estimates
`θ₁, θ₂ : Θ` from samples of sizes `N₁, N₂ : ℕ` with scaling constant `v : ℝ` and divergence
contrast `d : Θ → Θ → ℝ`. -/
def twoSampleDivergenceStat {Θ : Type*} (N₁ N₂ : ℕ) (v : ℝ) (d : Θ → Θ → ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  (2 * (N₁ : ℝ) * (N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) * v * d θ₁ θ₂

/-- Definitional unfolding of `ProbabilityTheory.twoSampleDivergenceStat`. -/
lemma twoSampleDivergenceStat_def {Θ : Type*} (N₁ N₂ : ℕ) (v : ℝ) (d : Θ → Θ → ℝ)
    (θ₁ θ₂ : Θ) :
    twoSampleDivergenceStat N₁ N₂ v d θ₁ θ₂ =
      (2 * (N₁ : ℝ) * (N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) * v * d θ₁ θ₂ := rfl

/-- When the first sample size vanishes, `twoSampleDivergenceStat` equals `0`. -/
@[simp] lemma twoSampleDivergenceStat_zero_left {Θ : Type*} (N₂ : ℕ) (v : ℝ) (d : Θ → Θ → ℝ)
    (θ₁ θ₂ : Θ) : twoSampleDivergenceStat 0 N₂ v d θ₁ θ₂ = 0 := by
  simp [twoSampleDivergenceStat_def]

/-- When the second sample size vanishes, `twoSampleDivergenceStat` equals `0`. -/
@[simp] lemma twoSampleDivergenceStat_zero_right {Θ : Type*} (N₁ : ℕ) (v : ℝ) (d : Θ → Θ → ℝ)
    (θ₁ θ₂ : Θ) : twoSampleDivergenceStat N₁ 0 v d θ₁ θ₂ = 0 := by
  simp [twoSampleDivergenceStat_def]

/-- When the scaling constant vanishes, `twoSampleDivergenceStat` equals `0`. -/
@[simp] lemma twoSampleDivergenceStat_zero_scale {Θ : Type*} (N₁ N₂ : ℕ) (d : Θ → Θ → ℝ)
    (θ₁ θ₂ : Θ) : twoSampleDivergenceStat N₁ N₂ 0 d θ₁ θ₂ = 0 := by
  simp [twoSampleDivergenceStat_def]

/-- On identical parameter values where `d θ θ = 0`, `twoSampleDivergenceStat` vanishes. -/
@[simp] lemma twoSampleDivergenceStat_self {Θ : Type*} (N₁ N₂ : ℕ) (v : ℝ) {d : Θ → Θ → ℝ}
    {θ : Θ} (hd : d θ θ = 0) : twoSampleDivergenceStat N₁ N₂ v d θ θ = 0 := by
  simp [twoSampleDivergenceStat_def, hd]

/-- Symmetry of `twoSampleDivergenceStat` when the contrast `d` satisfies `d θ₁ θ₂ = d θ₂ θ₁`
and both samples `(N₁, θ₁)` and `(N₂, θ₂)` are exchanged. -/
lemma twoSampleDivergenceStat_comm {Θ : Type*} (N₁ N₂ : ℕ) (v : ℝ) {d : Θ → Θ → ℝ}
    {θ₁ θ₂ : Θ} (hd : d θ₁ θ₂ = d θ₂ θ₁) :
    twoSampleDivergenceStat N₁ N₂ v d θ₁ θ₂ = twoSampleDivergenceStat N₂ N₁ v d θ₂ θ₁ := by
  rw [twoSampleDivergenceStat_def, twoSampleDivergenceStat_def, hd]
  ring

/-- Nonnegativity of `twoSampleDivergenceStat` whenever `0 ≤ v` and `0 ≤ d θ₁ θ₂`. -/
lemma twoSampleDivergenceStat_nonneg {Θ : Type*} (N₁ N₂ : ℕ) {v : ℝ} {d : Θ → Θ → ℝ}
    {θ₁ θ₂ : Θ} (hv : 0 ≤ v) (hd : 0 ≤ d θ₁ θ₂) :
    0 ≤ twoSampleDivergenceStat N₁ N₂ v d θ₁ θ₂ := by
  rw [twoSampleDivergenceStat_def]
  positivity

/-- The level-`α` chi-squared acceptance region
`{x | S x ≤ (chiSquaredMeasure k).quantile (1 - α)}` for a real-valued test statistic `S : X → ℝ`
with `k` degrees of freedom. -/
def chiSquaredAcceptSet {X : Type*} (k α : ℝ) (S : X → ℝ) : Set X :=
  {x : X | S x ≤ (chiSquaredMeasure k).quantile (1 - α)}

/-- Definitional unfolding of `ProbabilityTheory.chiSquaredAcceptSet`. -/
lemma chiSquaredAcceptSet_def {X : Type*} (k α : ℝ) (S : X → ℝ) :
    chiSquaredAcceptSet k α S = {x : X | S x ≤ (chiSquaredMeasure k).quantile (1 - α)} := rfl

/-- Membership characterization for `ProbabilityTheory.chiSquaredAcceptSet`. -/
@[simp] lemma mem_chiSquaredAcceptSet {X : Type*} {k α : ℝ} {S : X → ℝ} {x : X} :
    x ∈ chiSquaredAcceptSet k α S ↔ S x ≤ (chiSquaredMeasure k).quantile (1 - α) := Iff.rfl

/-- The level-`α` chi-squared rejection region
`{x | (chiSquaredMeasure k).quantile (1 - α) < S x}` for a real-valued test statistic `S : X → ℝ`
with `k` degrees of freedom. -/
def chiSquaredRejectSet {X : Type*} (k α : ℝ) (S : X → ℝ) : Set X :=
  {x : X | (chiSquaredMeasure k).quantile (1 - α) < S x}

/-- Definitional unfolding of `ProbabilityTheory.chiSquaredRejectSet`. -/
lemma chiSquaredRejectSet_def {X : Type*} (k α : ℝ) (S : X → ℝ) :
    chiSquaredRejectSet k α S = {x : X | (chiSquaredMeasure k).quantile (1 - α) < S x} := rfl

/-- Membership characterization for `ProbabilityTheory.chiSquaredRejectSet`. -/
@[simp] lemma mem_chiSquaredRejectSet {X : Type*} {k α : ℝ} {S : X → ℝ} {x : X} :
    x ∈ chiSquaredRejectSet k α S ↔ (chiSquaredMeasure k).quantile (1 - α) < S x := Iff.rfl

/-- The complement of `chiSquaredAcceptSet k α S` is `chiSquaredRejectSet k α S`. -/
@[simp] lemma compl_chiSquaredAcceptSet {X : Type*} (k α : ℝ) (S : X → ℝ) :
    (chiSquaredAcceptSet k α S)ᶜ = chiSquaredRejectSet k α S := by
  ext x; simp [not_le]

/-- The complement of `chiSquaredRejectSet k α S` is `chiSquaredAcceptSet k α S`. -/
@[simp] lemma compl_chiSquaredRejectSet {X : Type*} (k α : ℝ) (S : X → ℝ) :
    (chiSquaredRejectSet k α S)ᶜ = chiSquaredAcceptSet k α S := by
  ext x; simp [not_lt]

/-- `chiSquaredAcceptSet k α S` and `chiSquaredRejectSet k α S` are disjoint. -/
lemma disjoint_chiSquaredAcceptSet_chiSquaredRejectSet {X : Type*} (k α : ℝ) (S : X → ℝ) :
    Disjoint (chiSquaredAcceptSet k α S) (chiSquaredRejectSet k α S) := by
  rw [← compl_chiSquaredAcceptSet]; exact disjoint_compl_right

/-- `chiSquaredAcceptSet k α S` and `chiSquaredRejectSet k α S` partition `Set.univ`. -/
@[simp] lemma chiSquaredAcceptSet_union_chiSquaredRejectSet {X : Type*} (k α : ℝ) (S : X → ℝ) :
    chiSquaredAcceptSet k α S ∪ chiSquaredRejectSet k α S = univ := by
  rw [← compl_chiSquaredAcceptSet, union_compl_self]

/-- For a measurable statistic `S`, `chiSquaredAcceptSet k α S` is measurable. -/
lemma measurableSet_chiSquaredAcceptSet {X : Type*} [MeasurableSpace X] (k α : ℝ) {S : X → ℝ}
    (hS : Measurable S) : MeasurableSet (chiSquaredAcceptSet k α S) :=
  measurableSet_le hS measurable_const

/-- For a measurable statistic `S`, `chiSquaredRejectSet k α S` is measurable. -/
lemma measurableSet_chiSquaredRejectSet {X : Type*} [MeasurableSpace X] (k α : ℝ) {S : X → ℝ}
    (hS : Measurable S) : MeasurableSet (chiSquaredRejectSet k α S) :=
  measurableSet_lt measurable_const hS

end Definitions

/-! ### Chi-Squared Quantile Inversion and Asymptotic Level Calibration -/

section ChiSquaredCalibration

/-- Exact CDF-quantile inversion for the chi-squared law of positive degree `k`: for every
`α ∈ (0, 1)`, `cdf (chiSquaredMeasure k) ((chiSquaredMeasure k).quantile (1 - α)) = 1 - α`. -/
theorem cdf_chiSquaredMeasure_quantile {k α : ℝ} (hk : 0 < k) (hα₀ : 0 < α) (hα₁ : α < 1) :
    cdf (chiSquaredMeasure k) ((chiSquaredMeasure k).quantile (1 - α)) = 1 - α := by
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα₁, sub_lt_self 1 hα₀⟩
  rw [quantile_chiSquaredMeasure hk.le h1α, cdf_chiSquaredMeasure_eq hk,
    mul_div_cancel_left₀ _ two_ne_zero,
    TauCeti.regularizedGamma_inverseRegularizedGamma (half_pos hk) h1α]

/-- Every interior quantile `u ∈ (0, 1)` of a positive-degree chi-squared law is strictly
positive. -/
theorem chiSquaredMeasure_quantile_pos {k u : ℝ} (hk : 0 < k) (hu₀ : 0 < u) (hu₁ : u < 1) :
    0 < (chiSquaredMeasure k).quantile u := by
  rw [quantile_chiSquaredMeasure hk.le ⟨hu₀, hu₁⟩]
  exact mul_pos two_pos (TauCeti.inverseRegularizedGamma_pos (half_pos hk) ⟨hu₀, hu₁⟩)

private lemma measureReal_gt_eq_one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (c : ℝ) :
    P.real {ω | c < X ω} = 1 - P.real {ω | X ω ≤ c} := by
  have hmap_le : (P.map X).real (Iic c) = P.real {ω | X ω ≤ c} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX measurableSet_Iic, ← measureReal_def]
    rfl
  have hmap_gt : (P.map X).real (Ioi c) = P.real {ω | c < X ω} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX measurableSet_Ioi, ← measureReal_def]
    rfl
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [← hmap_le, ← hmap_gt, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

section AsymptoticCalibration

variable {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Asymptotic acceptance probability calibration**: if a family of statistics `S i : Ω i → ℝ`
converges in distribution along a filter `l` under probability measures `P i` to a random variable
`W` with law `chiSquaredMeasure k` (`0 < k`), then for every `α ∈ (0, 1)`, the acceptance
probability `(P i).real {ω | S i ω ≤ (chiSquaredMeasure k).quantile (1 - α)}` converges along `l`
to `1 - α`. -/
theorem tendsto_measureReal_le_chiSquaredQuantile {S : (i : ι) → Ω i → ℝ} {W : Ω' → ℝ}
    {l : Filter ι} {k α : ℝ} (hk : 0 < k) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hS : TendstoInDistribution S l W P P') (hW : HasLaw W (chiSquaredMeasure k) P') :
    Tendsto (fun i ↦ (P i).real {ω | S i ω ≤ (chiSquaredMeasure k).quantile (1 - α)})
      l (𝓝 (1 - α)) := by
  let c : ℝ := (chiSquaredMeasure k).quantile (1 - α)
  let _ : NullSingletonClass (P'.map W) :=
    hW.map_eq.symm ▸ nullSingletonClass_chiSquaredMeasure hk
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hS.tendsto
    (Measure.continuous_cdf_of_noAtoms (P'.map W)).continuousAt (x := c)
  simp only [Measure.coe_toProbabilityMeasure] at hcdf
  have hlim : cdf (P'.map W) c = 1 - α := by
    rw [hW.map_eq]
    exact cdf_chiSquaredMeasure_quantile hk hα₀ hα₁
  rw [hlim] at hcdf
  refine hcdf.congr fun i ↦ ?_
  exact Measure.cdf_map (P i) (S i) (hS.forall_aemeasurable i) c

/-- **Asymptotic rejection probability calibration (asymptotic size `α`)**: if `S i : Ω i → ℝ`
converges in distribution along `l` under probability measures `P i` to a random variable `W` with
law `chiSquaredMeasure k` (`0 < k`), then for every `α ∈ (0, 1)`, the rejection probability
`(P i).real {ω | (chiSquaredMeasure k).quantile (1 - α) < S i ω}` converges along `l` to `α`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile {S : (i : ι) → Ω i → ℝ} {W : Ω' → ℝ}
    {l : Filter ι} {k α : ℝ} (hk : 0 < k) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hS : TendstoInDistribution S l W P P') (hW : HasLaw W (chiSquaredMeasure k) P') :
    Tendsto (fun i ↦ (P i).real {ω | (chiSquaredMeasure k).quantile (1 - α) < S i ω})
      l (𝓝 α) := by
  have hle := tendsto_measureReal_le_chiSquaredQuantile hk hα₀ hα₁ hS hW
  have hsub : Tendsto
      (fun i ↦ 1 - (P i).real {ω | S i ω ≤ (chiSquaredMeasure k).quantile (1 - α)}) l (𝓝 α) := by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hle
  exact hsub.congr fun i ↦
    (measureReal_gt_eq_one_sub_le (hS.forall_aemeasurable i) _).symm

end AsymptoticCalibration

end ChiSquaredCalibration

/-! ### Bivariate Quadratic-Remainder Chi-Squared-One Asymptotic Theorem -/

section BivariateQuadraticRemainder

variable {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

private lemma eventually_measureReal_abs_gt_lt_of_tendsto_gaussian {Z : (i : ι) → Ω i → ℝ}
    {Z₀ : Ω' → ℝ} {l : Filter ι} (hZ : TendstoInDistribution Z l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P') {η : ℝ} (hη : 0 < η) :
    ∃ M > (0 : ℝ), ∀ᶠ i in l, (P i).real {ω | M < |Z i ω|} < η := by
  let _ : NullSingletonClass (P'.map Z₀) :=
    hZ₀.map_eq.symm ▸ nullSingletonClass_gaussianReal one_ne_zero
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds hη4))
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (by linarith : 1 - η / 4 < 1)))
  let M : ℝ := max 1 (max (-a) b)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_neg : -M ≤ a := by linarith [le_max_left (-a) b, le_max_right (1 : ℝ) (max (-a) b)]
  have hM_pos' : b ≤ M := (le_max_right (-a) b).trans (le_max_right (1 : ℝ) (max (-a) b))
  have hcdf_neg : cdf (gaussianReal 0 1) (-M) < η / 4 := ha (-M) hM_neg
  have hcdf_pos : 1 - cdf (gaussianReal 0 1) M < η / 4 := by linarith [hb M hM_pos']
  have hlim_neg : Tendsto (fun i ↦ (P i).real {ω | Z i ω ≤ -M}) l
      (𝓝 (cdf (gaussianReal 0 1) (-M))) := by
    have h := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hZ.tendsto
      (Measure.continuous_cdf_of_noAtoms (P'.map Z₀)).continuousAt (x := -M)
    simp only [Measure.coe_toProbabilityMeasure, hZ₀.map_eq] at h
    exact h.congr fun i ↦ Measure.cdf_map (P i) (Z i) (hZ.forall_aemeasurable i) (-M)
  have hlim_pos : Tendsto (fun i ↦ 1 - (P i).real {ω | Z i ω ≤ M}) l
      (𝓝 (1 - cdf (gaussianReal 0 1) M)) := by
    have h := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hZ.tendsto
      (Measure.continuous_cdf_of_noAtoms (P'.map Z₀)).continuousAt (x := M)
    simp only [Measure.coe_toProbabilityMeasure, hZ₀.map_eq] at h
    exact (tendsto_const_nhds.sub h).congr fun i ↦ by
      rw [Measure.cdf_map (P i) (Z i) (hZ.forall_aemeasurable i) M]; rfl
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards
    [hlim_neg.eventually (gt_mem_nhds (lt_trans hcdf_neg (by linarith : η / 4 < η / 2))),
     hlim_pos.eventually (gt_mem_nhds (lt_trans hcdf_pos (by linarith : η / 4 < η / 2)))]
    with i hi_neg hi_pos
  have hsub : {ω | M < |Z i ω|} ⊆ {ω | Z i ω ≤ -M} ∪ {ω | M < Z i ω} := by
    intro ω hω
    rcases lt_abs.mp (mem_ofPred_eq.mp hω) with hgt | hlt
    · exact Or.inr hgt
    · exact Or.inl (mem_ofPred_eq.mpr (by linarith))
  have hle := (measureReal_mono (μ := P i) hsub).trans (measureReal_union_le _ _)
  rw [measureReal_gt_eq_one_sub_le (hZ.forall_aemeasurable i) M] at hle
  linarith

private lemma twoSampleDivergenceStat_sub_sq_eq (N₁ N₂ : ℕ) {v σ x y : ℝ}
    (hv : v ≠ 0) (hσ : σ ≠ 0) (hxy : x ≠ y) (D : ℝ → ℝ → ℝ) :
    twoSampleDivergenceStat N₁ N₂ v D x y -
        (√(((N₁ : ℝ) * (N₂ : ℝ)) / ((N₁ : ℝ) + (N₂ : ℝ))) * (x - y) / σ) ^ 2 =
      (2 * v * σ ^ 2) * (D x y / (x - y) ^ 2 - 1 / (2 * v * σ ^ 2)) *
        (√(((N₁ : ℝ) * (N₂ : ℝ)) / ((N₁ : ℝ) + (N₂ : ℝ))) * (x - y) / σ) ^ 2 := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hm_nonneg : 0 ≤ ((N₁ : ℝ) * (N₂ : ℝ)) / ((N₁ : ℝ) + (N₂ : ℝ)) := by positivity
  rw [twoSampleDivergenceStat_def, div_pow, mul_pow, Real.sq_sqrt hm_nonneg]
  field_simp [hv, hσ, hsub]

/-- **Quadratic-remainder convergence in probability for two-sample divergence statistics**:
if `r₁, r₂` converge in `P i`-probability to `r₀`, the standardized difference
`Z i ω = √((N₁ i * N₂ i) / (N₁ i + N₂ i)) * (r₁ i ω - r₂ i ω) / σ` converges in distribution along
`l` to `gaussianReal 0 1`, and the bivariate contrast `D` vanishes on the diagonal in a
neighborhood of `r₀` with quadratic Hessian limit `1 / (2 * v * σ ^ 2)` off the diagonal at
`(r₀, r₀)`, then `twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω) - (Z i ω) ^ 2 → 0`
in `P i`-probability along `l`. -/
theorem tendsto_measureReal_abs_twoSampleDivergenceStat_sub_sq_ge {l : Filter ι} {N₁ N₂ : ι → ℕ}
    {r₁ r₂ : (i : ι) → Ω i → ℝ} {Z₀ : Ω' → ℝ} {D : ℝ → ℝ → ℝ} {r₀ v σ : ℝ} (hv : v ≠ 0)
    (hσ : σ ≠ 0)
    (hr₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₁ i ω - r₀|}) l (𝓝 0))
    (hr₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₂ i ω - r₀|}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) *
        (r₁ i ω - r₂ i ω) / σ) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P')
    (hD_diag : ∀ᶠ r in 𝓝 r₀, D r r = 0)
    (hD_lim : Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * v * σ ^ 2))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω) -
        (√(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) *
          (r₁ i ω - r₂ i ω) / σ) ^ 2|}) l (𝓝 0) := by
  let Z : (i : ι) → Ω i → ℝ := fun i ω ↦
    √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * (r₁ i ω - r₂ i ω) / σ
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM_pos, hM_ev⟩ :=
    eventually_measureReal_abs_gt_lt_of_tendsto_gaussian hZ hZ₀ (by positivity : 0 < η / 3)
  have hc_pos : 0 < |2 * v * σ ^ 2| := abs_pos.mpr (by positivity [hv, hσ])
  let κ : ℝ := ε / (|2 * v * σ ^ 2| * M ^ 2)
  have hκ_pos : 0 < κ := by positivity
  have hlim_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (r₀, r₀), p.1 ≠ p.2 →
      |D p.1 p.2 / (p.1 - p.2) ^ 2 - 1 / (2 * v * σ ^ 2)| < κ := by
    have h := hD_lim.eventually (Metric.ball_mem_nhds _ hκ_pos)
    rw [Filter.eventually_inf_principal] at h
    exact h.mono fun p hp hne ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hp hne
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hlim_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hD_diag
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  filter_upwards [hM_ev,
    (hr₁ δ hδ_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 3)),
    (hr₂ δ hδ_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 3))] with i hiM hi₁ hi₂
  have hsub : {ω | ε ≤ |twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω) -
      (Z i ω) ^ 2|} ⊆
      {ω | δ ≤ |r₁ i ω - r₀|} ∪ ({ω | δ ≤ |r₂ i ω - r₀|} ∪ {ω | M < |Z i ω|}) := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    have h1' : |r₁ i ω - r₀| < δ₁ := h1.trans_le (min_le_left _ _)
    have h2' : |r₂ i ω - r₀| < δ₁ := h2.trans_le (min_le_left _ _)
    have hlt_ε :
        |twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω) - (Z i ω) ^ 2| < ε := by
      by_cases heq : r₁ i ω = r₂ i ω
      · have hdiag : D (r₁ i ω) (r₂ i ω) = 0 := by
          rw [← heq]
          exact hδ₂ (by simpa only [Real.dist_eq] using h1.trans_le (min_le_right _ _))
        have hZ0 : Z i ω = 0 := by simp [Z, heq]
        rw [twoSampleDivergenceStat_def, hdiag, mul_zero, hZ0, zero_pow two_ne_zero, sub_zero,
          abs_zero]
        exact hε
      · have hdist : dist (r₁ i ω, r₂ i ω) (r₀, r₀) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt h1' h2'
        have hq := hδ₁ hdist heq
        rw [twoSampleDivergenceStat_sub_sq_eq (N₁ i) (N₂ i) hv hσ heq D, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (Z i ω))]
        have hZsq_le : (Z i ω) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (Z i ω)]
          exact sq_le_sq' (by linarith [abs_nonneg (Z i ω)]) h3
        calc
          |2 * v * σ ^ 2| * |D (r₁ i ω) (r₂ i ω) / (r₁ i ω - r₂ i ω) ^ 2 - 1 / (2 * v * σ ^ 2)| *
              (Z i ω) ^ 2
              ≤ |2 * v * σ ^ 2| * |D (r₁ i ω) (r₂ i ω) / (r₁ i ω - r₂ i ω) ^ 2 -
                  1 / (2 * v * σ ^ 2)| * M ^ 2 := by
                gcongr
          _ < |2 * v * σ ^ 2| * κ * M ^ 2 := by
                have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
                nlinarith [mul_pos hc_pos hM2_pos]
          _ = ε := by dsimp [κ]; field_simp [hc_pos.ne', hM_pos.ne']
    exact not_le_of_gt hlt_ε hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hm1 := measureReal_mono (μ := P i) hsub
  have hm2 := measureReal_union_le (μ := P i) {ω | δ ≤ |r₁ i ω - r₀|}
    ({ω | δ ≤ |r₂ i ω - r₀|} ∪ {ω | M < |Z i ω|})
  have hm3 := measureReal_union_le (μ := P i) {ω | δ ≤ |r₂ i ω - r₀|} {ω | M < |Z i ω|}
  linarith

/-- **Salicrú two-sample divergence $\chi^2_1$ asymptotic theorem**: under consistent estimators
`r₁, r₂ → r₀` in probability, asymptotic normality of the standardized difference
`√((N₁ i * N₂ i) / (N₁ i + N₂ i)) * (r₁ i ω - r₂ i ω) / σ → N(0, 1)`, diagonal vanishing of `D`
near `r₀`, the off-diagonal bivariate quadratic Hessian limit
`D(x, y) / (x - y) ^ 2 → 1 / (2 * v * σ ^ 2)` as `(x, y) → (r₀, r₀)`, and almost-everywhere
measurability of `ω ↦ D (r₁ i ω) (r₂ i ω)`, the two-sample Salicrú divergence statistic converges
in distribution along any countably generated filter `l` to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one {Ω'' : Type*}
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {N₁ N₂ : ι → ℕ} {r₁ r₂ : (i : ι) → Ω i → ℝ}
    {Z₀ : Ω' → ℝ} {W : Ω'' → ℝ} {D : ℝ → ℝ → ℝ} {r₀ v σ : ℝ} (hv : v ≠ 0) (hσ : σ ≠ 0)
    (hr₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₁ i ω - r₀|}) l (𝓝 0))
    (hr₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₂ i ω - r₀|}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) *
        (r₁ i ω - r₂ i ω) / σ) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (r₁ i ω) (r₂ i ω)) (P i))
    (hD_diag : ∀ᶠ r in 𝓝 r₀, D r r = 0)
    (hD_lim : Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * v * σ ^ 2))))
    (hW : HasLaw W (chiSquaredMeasure 1) P'') :
    TendstoInDistribution (fun i ω ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω))
      l W P P'' := by
  have hZsq : TendstoInDistribution
      (fun i ω ↦ (√(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) *
        (r₁ i ω - r₂ i ω) / σ) ^ 2)
      l (fun ω' ↦ (Z₀ ω') ^ 2) P P' :=
    hZ.continuous_comp (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have hT_aem (i : ι) :
      AEMeasurable (fun ω ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω)) (P i) := by
    simp only [twoSampleDivergenceStat_def]
    exact (hD_aem i).const_mul _
  have hT_Zsq := tendstoInDistribution_of_tendsto_measure_dist_ge hZsq hT_aem fun ε hε ↦ by
    simpa only [Real.dist_eq] using
      tendsto_measureReal_abs_twoSampleDivergenceStat_sub_sq_ge hv hσ hr₁ hr₂ hZ hZ₀ hD_diag
        hD_lim hε
  have hsq_law : P'.map (fun ω' ↦ (Z₀ ω') ^ 2) = chiSquaredMeasure 1 := by
    have hcomp : (fun ω' ↦ (Z₀ ω') ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ Z₀ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ₀.aemeasurable, hZ₀.map_eq,
      gaussianReal_map_sq]
  have hlim_eq : (P'.map (fun ω' ↦ (Z₀ ω') ^ 2)).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hsq_law.trans hW.map_eq.symm)
  exact ⟨hT_Zsq.forall_aemeasurable, hW.aemeasurable, hlim_eq ▸ hT_Zsq.tendsto⟩

/-- **Asymptotic acceptance probability for the two-sample Salicrú divergence test**: under the
hypotheses of `tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one`, for every
`α ∈ (0, 1)`, the probability of staying inside `chiSquaredAcceptSet 1 α` converges to `1 - α`. -/
theorem tendsto_measureReal_le_chiSquaredQuantile_twoSampleDivergenceStat {l : Filter ι}
    [l.IsCountablyGenerated] {N₁ N₂ : ι → ℕ} {r₁ r₂ : (i : ι) → Ω i → ℝ} {Z₀ : Ω' → ℝ}
    {D : ℝ → ℝ → ℝ} {r₀ v σ α : ℝ} (hv : v ≠ 0) (hσ : σ ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₁ i ω - r₀|}) l (𝓝 0))
    (hr₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₂ i ω - r₀|}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) *
        (r₁ i ω - r₂ i ω) / σ) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (r₁ i ω) (r₂ i ω)) (P i))
    (hD_diag : ∀ᶠ r in 𝓝 r₀, D r r = 0)
    (hD_lim : Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * v * σ ^ 2)))) :
    Tendsto (fun i ↦ (P i).real {ω | twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω) ≤
      (chiSquaredMeasure 1).quantile (1 - α)}) l (𝓝 (1 - α)) := by
  have hW : HasLaw (fun x : ℝ ↦ x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussianReal_map_sq⟩
  exact tendsto_measureReal_le_chiSquaredQuantile zero_lt_one hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one hv hσ hr₁ hr₂ hZ hZ₀ hD_aem
      hD_diag hD_lim hW) hW

/-- **Asymptotic rejection probability (level-`α` calibration) for the two-sample Salicrú
divergence test**: under the hypotheses of
`tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one`, for every `α ∈ (0, 1)`, the
rejection probability converges to `α`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat {l : Filter ι}
    [l.IsCountablyGenerated] {N₁ N₂ : ι → ℕ} {r₁ r₂ : (i : ι) → Ω i → ℝ} {Z₀ : Ω' → ℝ}
    {D : ℝ → ℝ → ℝ} {r₀ v σ α : ℝ} (hv : v ≠ 0) (hσ : σ ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₁ i ω - r₀|}) l (𝓝 0))
    (hr₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₂ i ω - r₀|}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) *
        (r₁ i ω - r₂ i ω) / σ) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (r₁ i ω) (r₂ i ω)) (P i))
    (hD_diag : ∀ᶠ r in 𝓝 r₀, D r r = 0)
    (hD_lim : Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * v * σ ^ 2)))) :
    Tendsto (fun i ↦ (P i).real {ω | (chiSquaredMeasure 1).quantile (1 - α) <
      twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω) (r₂ i ω)}) l (𝓝 α) := by
  have hW : HasLaw (fun x : ℝ ↦ x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussianReal_map_sq⟩
  exact tendsto_measureReal_gt_chiSquaredQuantile zero_lt_one hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one hv hσ hr₁ hr₂ hZ hZ₀ hD_aem
      hD_diag hD_lim hW) hW

end BivariateQuadraticRemainder

/-! ### Confidence-Region Duality Bridge for Threshold and Chi-Squared Tests -/

section ConfidenceRegionDuality

/-- The dual confidence region of the family of threshold acceptance sets `{x | T θ x ≤ c}` is
`{θ ∈ Θ₀ | T θ x ≤ c}`. -/
lemma dualConfidenceRegion_sublevel_eq {Θ X : Type*} (Θ₀ : Set Θ) (T : Θ → X → ℝ) (c : ℝ)
    (x : X) :
    dualConfidenceRegion Θ₀ (fun θ ↦ {x : X | T θ x ≤ c}) x = {θ ∈ Θ₀ | T θ x ≤ c} := by
  rw [dualConfidenceRegion_def]; rfl

/-- Membership characterization for the dual confidence region of threshold acceptance sets. -/
lemma mem_dualConfidenceRegion_sublevel_iff {Θ X : Type*} {Θ₀ : Set Θ} {T : Θ → X → ℝ}
    {c : ℝ} {x : X} {θ : Θ} :
    θ ∈ dualConfidenceRegion Θ₀ (fun θ ↦ {x : X | T θ x ≤ c}) x ↔ θ ∈ Θ₀ ∧ T θ x ≤ c :=
  mem_dualConfidenceRegion_iff

/-- The dual confidence region of the chi-squared acceptance family `chiSquaredAcceptSet k α (T θ)`
is `{θ ∈ Θ₀ | T θ x ≤ (chiSquaredMeasure k).quantile (1 - α)}`. -/
lemma dualConfidenceRegion_chiSquaredAcceptSet_eq {Θ X : Type*} (Θ₀ : Set Θ) (T : Θ → X → ℝ)
    (k α : ℝ) (x : X) :
    dualConfidenceRegion Θ₀ (fun θ ↦ chiSquaredAcceptSet k α (T θ)) x =
      {θ ∈ Θ₀ | T θ x ≤ (chiSquaredMeasure k).quantile (1 - α)} := by
  rw [dualConfidenceRegion_def]; rfl

/-- Membership characterization for the dual confidence region of chi-squared acceptance sets. -/
lemma mem_dualConfidenceRegion_chiSquaredAcceptSet_iff {Θ X : Type*} {Θ₀ : Set Θ}
    {T : Θ → X → ℝ} {k α : ℝ} {x : X} {θ : Θ} :
    θ ∈ dualConfidenceRegion Θ₀ (fun θ ↦ chiSquaredAcceptSet k α (T θ)) x ↔
      θ ∈ Θ₀ ∧ T θ x ≤ (chiSquaredMeasure k).quantile (1 - α) :=
  mem_dualConfidenceRegion_iff

/-- **Finite-sample confidence-region duality for threshold statistics**: under probability sampling
measures `(P θ)` and measurable acceptance sublevel sets `{x | T θ x ≤ c}`, the dual region
`x ↦ {θ ∈ Θ₀ | T θ x ≤ c}` is a `(1 - α)`-confidence region (`ProbabilityTheory.IsConfidenceRegion`)
on `Θ₀` if and only if the rejection probability `(P θ).real {x | c < T θ x}` is at most `α` for
every `θ ∈ Θ₀`. -/
theorem isConfidenceRegion_dualConfidenceRegion_sublevel_iff {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {Θ₀ : Set Θ} {T : Θ → X → ℝ} {c : ℝ}
    (hT : ∀ θ ∈ Θ₀, MeasurableSet {x : X | T θ x ≤ c}) (α : ℝ) :
    IsConfidenceRegion P Θ₀ (dualConfidenceRegion Θ₀ (fun θ ↦ {x : X | T θ x ≤ c})) α ↔
      ∀ θ ∈ Θ₀, (P θ).real {x : X | c < T θ x} ≤ α := by
  rw [isConfidenceRegion_dualConfidenceRegion_iff hT α]
  refine forall₂_congr fun θ hθ ↦ ?_
  have hcompl : ({x : X | T θ x ≤ c} : Set X)ᶜ = {x : X | c < T θ x} := by
    ext x; simp [not_le]
  rw [testPower_indicator_one (hT θ hθ).compl, hcompl]

/-- **Finite-sample confidence-region duality for chi-squared acceptance tests**: under probability
sampling measures `(P θ)` and measurable chi-squared acceptance sets, the dual region
`dualConfidenceRegion Θ₀ (fun θ ↦ chiSquaredAcceptSet k α (T θ))` is a `(1 - α)`-confidence region
on `Θ₀` if and only if `(P θ).real (chiSquaredRejectSet k α (T θ)) ≤ α` for all `θ ∈ Θ₀`. -/
theorem isConfidenceRegion_dualConfidenceRegion_chiSquaredAcceptSet_iff {Θ X : Type*}
    [MeasurableSpace X] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {Θ₀ : Set Θ}
    {T : Θ → X → ℝ} {k α : ℝ}
    (hT : ∀ θ ∈ Θ₀, MeasurableSet (chiSquaredAcceptSet k α (T θ))) :
    IsConfidenceRegion P Θ₀ (dualConfidenceRegion Θ₀ (fun θ ↦ chiSquaredAcceptSet k α (T θ))) α ↔
      ∀ θ ∈ Θ₀, (P θ).real (chiSquaredRejectSet k α (T θ)) ≤ α :=
  isConfidenceRegion_dualConfidenceRegion_sublevel_iff hT α

/-- **Asymptotic coverage of dual chi-squared confidence regions**: if `θ ∈ Θ₀` and the test
statistic `T i θ : Ω i → ℝ` converges in distribution along `l` under probability measures `P i` to
`chiSquaredMeasure k` (`0 < k`), then for every `α ∈ (0, 1)`, the dual confidence region
`C i ω = dualConfidenceRegion Θ₀ (fun θ' ↦ chiSquaredAcceptSet k α (T i θ')) ω` covers `θ` with
asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_mem_dualConfidenceRegion_chiSquaredAcceptSet
    {ι Θ Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {Θ₀ : Set Θ} {T : (i : ι) → Θ → Ω i → ℝ} {W : Ω' → ℝ}
    {θ : Θ} {k α : ℝ} (hθ : θ ∈ Θ₀) (hk : 0 < k) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : TendstoInDistribution (fun i ↦ T i θ) l W P P')
    (hW : HasLaw W (chiSquaredMeasure k) P') :
    Tendsto (fun i ↦ (P i).real {ω | θ ∈ dualConfidenceRegion Θ₀
      (fun θ' ↦ chiSquaredAcceptSet k α (T i θ')) ω}) l (𝓝 (1 - α)) := by
  have hcov : ∀ i, {ω | θ ∈ dualConfidenceRegion Θ₀
      (fun θ' ↦ chiSquaredAcceptSet k α (T i θ')) ω} =
      {ω | T i θ ω ≤ (chiSquaredMeasure k).quantile (1 - α)} := fun i ↦ by
    ext ω; simp [hθ]
  simp_rw [hcov]
  exact tendsto_measureReal_le_chiSquaredQuantile hk hα₀ hα₁ hT hW

/-- **Asymptotic coverage of dual Salicrú divergence confidence regions**: holding the second
argument as the candidate parameter `θ' ∈ Θ₀` in `twoSampleDivergenceStat (N₁ i) (N₂ i) v D
(r₁ i ω) θ'`, if `r₁ → r₀` in probability, `√((N₁ i * N₂ i) / (N₁ i + N₂ i)) * (r₁ i ω - r₀) / σ`
converges in distribution to `gaussianReal 0 1`, and `D` satisfies the diagonal-vanishing and
quadratic Hessian limit conditions at `(r₀, r₀)`, then the dual $\chi^2_1$ confidence region covers
`r₀ ∈ Θ₀` with asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_mem_dualConfidenceRegion_twoSampleDivergenceStat
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {Θ₀ : Set ℝ} {N₁ N₂ : ι → ℕ}
    {r₁ : (i : ι) → Ω i → ℝ} {Z₀ : Ω' → ℝ} {D : ℝ → ℝ → ℝ} {r₀ v σ α : ℝ}
    (hr₀ : r₀ ∈ Θ₀) (hv : v ≠ 0) (hσ : σ ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |r₁ i ω - r₀|}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) *
        (r₁ i ω - r₀) / σ) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (r₁ i ω) r₀) (P i))
    (hD_diag : ∀ᶠ r in 𝓝 r₀, D r r = 0)
    (hD_lim : Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * v * σ ^ 2)))) :
    Tendsto (fun i ↦ (P i).real {ω | r₀ ∈ dualConfidenceRegion Θ₀
      (fun θ ↦ chiSquaredAcceptSet 1 α
        (fun ω' ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω') θ)) ω})
      l (𝓝 (1 - α)) := by
  have hW : HasLaw (fun x : ℝ ↦ x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussianReal_map_sq⟩
  have hr₂ : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω : Ω i | ε ≤ |r₀ - r₀|}) l (𝓝 0) := fun ε hε ↦ by
    have hempty (i : ι) : {ω : Ω i | ε ≤ |r₀ - r₀|} = ∅ :=
      eq_empty_of_forall_notMem fun _ hω ↦ not_le_of_gt hε (by simpa using hω)
    simp_rw [hempty, measureReal_empty]
    exact tendsto_const_nhds
  exact tendsto_measureReal_mem_dualConfidenceRegion_chiSquaredAcceptSet hr₀ zero_lt_one hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one (r₂ := fun _ _ ↦ r₀) hv hσ
      hr₁ hr₂ hZ hZ₀ hD_aem hD_diag hD_lim hW) hW

end ConfidenceRegionDuality

/-! ### Active Non-Vacuity Witness -/

section Witness

/-- Active non-vacuity witness on `(ℝ, gaussianReal 0 1)` instantiating
`ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one` and
`ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat`: with
`N₁ n = N₂ n = 2 * (n + 1)`, `r₁ n ω = ω / √(n + 1)`, `r₂ n ω = 0`, `v = 1`, `σ = 1`, and the
non-quadratic contrast `D x y = (x - y) ^ 2 / 2 + (x - y) ^ 4` (whose remainder at `ω = 1` is
strictly positive for every `n`), every hypothesis holds and the Salicrú statistic converges in
distribution to `chiSquaredMeasure 1` with asymptotic rejection probability `α` for all
`α ∈ (0, 1)`. -/
theorem exists_tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one_witness :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    Nontrivial ℝ ∧
      ∃ (N₁ N₂ : ℕ → ℕ) (r₁ r₂ : ℕ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (r₀ v σ : ℝ),
        v ≠ 0 ∧ σ ≠ 0 ∧
        (∀ ε > 0, Tendsto (fun n ↦ (gaussianReal 0 1).real {ω | ε ≤ |r₁ n ω - r₀|}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (gaussianReal 0 1).real {ω | ε ≤ |r₂ n ω - r₀|}) atTop (𝓝 0)) ∧
        TendstoInDistribution
          (fun n ω ↦ √(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) *
            (r₁ n ω - r₂ n ω) / σ)
          atTop (id : ℝ → ℝ) (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) ∧
        (∀ᶠ r in 𝓝 r₀, D r r = 0) ∧
        Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
          (𝓝 (r₀, r₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * v * σ ^ 2))) ∧
        (∀ n, twoSampleDivergenceStat (N₁ n) (N₂ n) v D (r₁ n 1) (r₂ n 1) ≠
          (√(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) *
            (r₁ n 1 - r₂ n 1) / σ) ^ 2) ∧
        TendstoInDistribution
          (fun n ω ↦ twoSampleDivergenceStat (N₁ n) (N₂ n) v D (r₁ n ω) (r₂ n ω))
          atTop (id : ℝ → ℝ) (fun _ ↦ gaussianReal 0 1) (chiSquaredMeasure 1) ∧
        ∀ α ∈ Ioo (0 : ℝ) 1,
          Tendsto (fun n ↦ (gaussianReal 0 1).real
            (chiSquaredRejectSet 1 α
              (fun ω ↦ twoSampleDivergenceStat (N₁ n) (N₂ n) v D (r₁ n ω) (r₂ n ω))))
            atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let N₁ : ℕ → ℕ := fun n ↦ 2 * (n + 1)
  let N₂ : ℕ → ℕ := fun n ↦ 2 * (n + 1)
  let r₁ : ℕ → ℝ → ℝ := fun n ω ↦ ω / √((n : ℝ) + 1)
  let r₂ : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  let D : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2 / 2 + (x - y) ^ 4
  have hm_eq (n : ℕ) :
      ((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ)) = (n : ℝ) + 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [N₁, N₂]; push_cast; field_simp [hpos.ne']; ring
  have hZ_eq (n : ℕ) (ω : ℝ) :
      √(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) * (r₁ n ω - r₂ n ω) / 1 = ω := by
    rw [hm_eq n]; dsimp [r₁, r₂]
    have hsq : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq]; ring
  have hZ : TendstoInDistribution
      (fun n ω ↦ √(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) *
        (r₁ n ω - r₂ n ω) / 1)
      atTop (id : ℝ → ℝ) (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
    have heq : (fun n ω ↦ √(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) *
        (r₁ n ω - r₂ n ω) / 1) = fun _ : ℕ ↦ (id : ℝ → ℝ) := by
      funext n ω; exact hZ_eq n ω
    rw [heq]
    exact tendstoInDistribution_const (l := atTop) (μ' := gaussianReal 0 1) aemeasurable_id
  have hr₁ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (gaussianReal 0 1).real {ω : ℝ | ε ≤ |r₁ n ω - 0|}) atTop (𝓝 0) := by
    have hgrow : Tendsto (fun n : ℕ ↦ ε * √((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hε
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hneg : Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) (-(ε * √((n : ℝ) + 1)))) atTop (𝓝 0) :=
      (tendsto_cdf_atBot (gaussianReal 0 1)).comp (tendsto_neg_atTop_atBot.comp hgrow)
    have hpos : Tendsto (fun n : ℕ ↦ 1 - cdf (gaussianReal 0 1) (ε * √((n : ℝ) + 1) - 1))
        atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℕ ↦ ε * √((n : ℝ) + 1) - 1) atTop atTop := by
        simpa only [sub_eq_add_neg] using hgrow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
      simpa only [Function.comp_def, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_cdf_atTop (gaussianReal 0 1)).comp hshift)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hneg.add hpos)
    have hsqrt_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsub : {ω : ℝ | ε ≤ |r₁ n ω - 0|} ⊆
        Iic (-(ε * √((n : ℝ) + 1))) ∪ (Iic (ε * √((n : ℝ) + 1) - 1))ᶜ := by
      intro ω hω
      have hω' : ε * √((n : ℝ) + 1) ≤ |ω| := by
        dsimp [r₁] at hω
        rwa [sub_zero, abs_div, abs_of_pos hsqrt_pos, le_div_iff₀ hsqrt_pos] at hω
      rcases le_abs.mp hω' with hge | hle
      · exact Or.inr (by simp only [mem_compl_iff, mem_Iic, not_le]; linarith)
      · exact Or.inl (by simp only [mem_Iic]; linarith)
    calc
      (gaussianReal 0 1).real {ω : ℝ | ε ≤ |r₁ n ω - 0|}
          ≤ (gaussianReal 0 1).real (Iic (-(ε * √((n : ℝ) + 1)))) +
              (gaussianReal 0 1).real (Iic (ε * √((n : ℝ) + 1) - 1))ᶜ :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ = cdf (gaussianReal 0 1) (-(ε * √((n : ℝ) + 1))) +
            (1 - cdf (gaussianReal 0 1) (ε * √((n : ℝ) + 1) - 1)) := by
            rw [probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real, cdf_eq_real]
  have hr₂ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n : ℕ ↦ (gaussianReal 0 1).real {ω : ℝ | ε ≤ |r₂ n ω - 0|}) atTop (𝓝 0) := by
    have hempty (n : ℕ) : {ω : ℝ | ε ≤ |r₂ n ω - 0|} = ∅ :=
      eq_empty_of_forall_notMem fun _ hω ↦ not_le_of_gt hε (by simpa [r₂] using hω)
    simp_rw [hempty, measureReal_empty]
    exact tendsto_const_nhds
  have hD_aem (n : ℕ) : AEMeasurable (fun ω ↦ D (r₁ n ω) (r₂ n ω)) (gaussianReal 0 1) := by
    dsimp [D, r₁, r₂]; fun_prop
  have hD_diag : ∀ᶠ r in 𝓝 (0 : ℝ), D r r = 0 := Eventually.of_forall fun r ↦ by simp [D]
  have hD_lim : Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
      (𝓝 ((0 : ℝ), (0 : ℝ)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * 1 * 1 ^ 2))) := by
    have hcont : Tendsto (fun p : ℝ × ℝ ↦ (1 : ℝ) / 2 + (p.1 - p.2) ^ 2)
        (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (1 / (2 * 1 * 1 ^ 2))) := by
      have h0 : (1 : ℝ) / 2 + ((0 : ℝ) - 0) ^ 2 = 1 / (2 * 1 * 1 ^ 2) := by norm_num
      rw [← h0]
      exact (Continuous.tendsto (by fun_prop) (0, 0))
    refine (hcont.mono_left inf_le_left).congr' ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨{p : ℝ × ℝ | p.1 ≠ p.2}, Filter.mem_inf_of_right (Filter.mem_principal_self _),
      fun p hp ↦ ?_⟩
    have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
    dsimp [D]; field_simp [hsub]
  have hrem_ne (n : ℕ) :
      twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (r₁ n 1) (r₂ n 1) ≠
        (√(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) *
          (r₁ n 1 - r₂ n 1) / 1) ^ 2 := by
    rw [hZ_eq n 1, twoSampleDivergenceStat_def,
      show 2 * (N₁ n : ℝ) * (N₂ n : ℝ) / ((N₁ n : ℝ) + (N₂ n : ℝ)) =
        2 * (((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) by ring,
      hm_eq n]
    dsimp [D, r₁, r₂]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsq : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hpos.le
    have h4 : (1 / √((n : ℝ) + 1)) ^ 4 = ((n : ℝ) + 1)⁻¹ ^ 2 := by
      rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq, one_div, inv_pow]
    have h2 : (1 / √((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
      rw [div_pow, one_pow, hsq, one_div]
    rw [sub_zero, h2, h4, mul_one, mul_add]
    have hterm1 : 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ / 2) = 1 := by
      field_simp [hpos.ne']
    have hterm2_pos : 0 < 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ ^ 2 := by positivity
    linarith
  exact ⟨inferInstance, N₁, N₂, r₁, r₂, D, 0, 1, 1, one_ne_zero, one_ne_zero, hr₁, hr₂, hZ,
    hD_diag, hD_lim, hrem_ne,
    tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one one_ne_zero one_ne_zero
      hr₁ hr₂ hZ HasLaw.id hD_aem hD_diag hD_lim HasLaw.id,
    fun α hα ↦ tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat one_ne_zero
      one_ne_zero hα.1 hα.2 hr₁ hr₂ hZ HasLaw.id hD_aem hD_diag hD_lim⟩

end Witness

end ProbabilityTheory
