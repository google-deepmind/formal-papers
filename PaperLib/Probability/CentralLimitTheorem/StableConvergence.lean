module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Stable Convergence, Conditional Characterizations, and Continuous Mapping

Stable convergence (Rényi 1963; Häusler–Luschgy 2015) strengthens convergence in distribution with
respect to a conditioning sub-$\sigma$-algebra `mG ≤ m₀` on a probability space `(Ω, P)`, laying
the foundation for random-scale Slutsky transfers and stable Cramér–Wold theorems.

## Main declarations

* `MeasureTheory.TendstoStablyKernel`, `MeasureTheory.TendstoStably`,
  `MeasureTheory.TendstoMixing`: $\mathcal{G}$-stable convergence to a Markov transition family
  `κ : Ω → Measure E`, $\mathcal{G}$-stable convergence to a random variable on `(Ω, P)`, and
  $\mathcal{G}$-mixing convergence to a deterministic target law.
* `MeasureTheory.tendstoStablyKernel_iff_forall_cond`,
  `MeasureTheory.tendstoStably_iff_forall_cond`,
  `MeasureTheory.tendstoStablyKernel_iff_forall_cond_cdf`,
  `MeasureTheory.tendstoStablyKernel_iff_forall_cond_charFun`,
  `MeasureTheory.TendstoStablyKernel.tendsto_probabilityMeasure`,
  `MeasureTheory.TendstoStablyKernel.tendstoInDistribution`,
  `MeasureTheory.TendstoStably.tendstoInDistribution`,
  `MeasureTheory.TendstoMixing.tendstoInDistribution`: characterizations via conditional
  probability measures `P[|F]`, conditional cumulative distribution functions, and conditional
  characteristic functions, together with reduction to ordinary convergence in distribution.
* `MeasureTheory.TendstoStablyKernel.continuous_comp_of_ae_continuousAt`,
  `MeasureTheory.TendstoStablyKernel.continuous_comp`,
  `MeasureTheory.TendstoStably.continuous_comp_of_ae_continuousAt`,
  `MeasureTheory.TendstoStably.continuous_comp`,
  `MeasureTheory.TendstoStablyKernel.congr_kernel_ae`: almost-everywhere continuous mapping
  theorems for stable convergence.

## References

* Edwin Fong, Andrew Yiu, *Asymptotics for parametric martingale posteriors*, arXiv:2410.17692
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definitions and Basic API for Stable and Mixing Convergence -/

section Definitions

variable {ι Ω Ω' E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- **Kernel-valued $\mathcal{G}$-stable convergence**: random variables `X i : Ω → E` converge
`mG`-stably along `l` under `P` to the Markov transition family `κ : Ω → Measure E` when `mG ≤ m₀`,
each `X i` is `P`-a.e. measurable, each `κ ω` is a probability measure with `s ↦ (ω ↦ κ ω s)`
`mG`-measurable, and for every `f ∈ L¹(P)` and `h : E →ᵇ ℝ`,
`∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P → ∫ ω, f ω * (∫ y, h y ∂κ ω) ∂P` along `l`. -/
def TendstoStablyKernel (X : ι → Ω → E) (l : Filter ι) (κ : Ω → Measure E)
    (mG : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
    (∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s)) ∧
    ∀ (f : Ω → ℝ), Integrable f P → ∀ h : E →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P) l
        (𝓝 (∫ ω, f ω * (∫ y, h y ∂κ ω) ∂P))

/-- Definitional unfolding of `MeasureTheory.TendstoStablyKernel`. -/
theorem tendstoStablyKernel_def (X : ι → Ω → E) (l : Filter ι) (κ : Ω → Measure E)
    (mG : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (P : Measure Ω) :
    TendstoStablyKernel X l κ mG P =
      (mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
        (∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s)) ∧
        ∀ (f : Ω → ℝ), Integrable f P → ∀ h : E →ᵇ ℝ,
          Tendsto (fun i ↦ ∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P) l
            (𝓝 (∫ ω, f ω * (∫ y, h y ∂κ ω) ∂P))) := by rfl

/-- Equivalence characterization of `MeasureTheory.TendstoStablyKernel`. -/
@[simp, grind =]
theorem tendstoStablyKernel_iff {X : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} :
    TendstoStablyKernel X l κ mG P ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
        (∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s)) ∧
        ∀ (f : Ω → ℝ), Integrable f P → ∀ h : E →ᵇ ℝ,
          Tendsto (fun i ↦ ∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P) l
            (𝓝 (∫ ω, f ω * (∫ y, h y ∂κ ω) ∂P)) := by rfl

/-- **Random-variable $\mathcal{G}$-stable convergence** on `(Ω, P)`: `X i → Z` `mG`-stably along
`l` when `mG ≤ m₀`, `X i` and `Z` are `P`-a.e. measurable, and
`E[f * E[h(X i) | mG]] → E[f * E[h(Z) | mG]]` for every `f ∈ L¹(P)` and `h : E →ᵇ ℝ`. -/
def TendstoStably (X : ι → Ω → E) (l : Filter ι) (Z : Ω → E)
    (mG : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ AEMeasurable Z P ∧
    ∀ (f : Ω → ℝ), Integrable f P → ∀ h : E →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P) l
        (𝓝 (∫ ω, f ω * P[fun ω' ↦ h (Z ω') | mG] ω ∂P))

/-- Definitional unfolding of `MeasureTheory.TendstoStably`. -/
theorem tendstoStably_def (X : ι → Ω → E) (l : Filter ι) (Z : Ω → E)
    (mG : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (P : Measure Ω) :
    TendstoStably X l Z mG P =
      (mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ AEMeasurable Z P ∧
        ∀ (f : Ω → ℝ), Integrable f P → ∀ h : E →ᵇ ℝ,
          Tendsto (fun i ↦ ∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P) l
            (𝓝 (∫ ω, f ω * P[fun ω' ↦ h (Z ω') | mG] ω ∂P))) := by rfl

/-- Equivalence characterization of `MeasureTheory.TendstoStably`. -/
@[simp, grind =]
theorem tendstoStably_iff {X : ι → Ω → E} {l : Filter ι} {Z : Ω → E}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} :
    TendstoStably X l Z mG P ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ AEMeasurable Z P ∧
        ∀ (f : Ω → ℝ), Integrable f P → ∀ h : E →ᵇ ℝ,
          Tendsto (fun i ↦ ∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P) l
            (𝓝 (∫ ω, f ω * P[fun ω' ↦ h (Z ω') | mG] ω ∂P)) := by rfl

/-- **$\mathcal{G}$-mixing convergence**: `X i → Z` `mG`-mixing along `l` when `X i` converges
`mG`-stably to the constant limit transition kernel `fun _ ↦ P'.map Z`. -/
def TendstoMixing (X : ι → Ω → E) (l : Filter ι) (Z : Ω' → E)
    (mG : MeasurableSpace Ω) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω') : Prop :=
  TendstoStablyKernel X l (fun _ ↦ P'.map Z) mG P ∧ AEMeasurable Z P'

/-- Definitional unfolding of `MeasureTheory.TendstoMixing`. -/
theorem tendstoMixing_def (X : ι → Ω → E) (l : Filter ι) (Z : Ω' → E)
    (mG : MeasurableSpace Ω) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω') :
    TendstoMixing X l Z mG P P' =
      (TendstoStablyKernel X l (fun _ ↦ P'.map Z) mG P ∧ AEMeasurable Z P') := by rfl

/-- Equivalence characterization of `MeasureTheory.TendstoMixing`. -/
@[simp, grind =]
theorem tendstoMixing_iff {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} :
    TendstoMixing X l Z mG P P' ↔
      TendstoStablyKernel X l (fun _ ↦ P'.map Z) mG P ∧ AEMeasurable Z P' := by rfl

end Definitions

section Helpers

variable {ι Ω E : Type*} [TopologicalSpace E] [mE : MeasurableSpace E]

private lemma stronglyMeasurable_kernel_integral_bcf [OpensMeasurableSpace E]
    [mΩ : MeasurableSpace Ω]
    {κ : Ω → Measure E} (hκ_meas : ∀ s : Set E, MeasurableSet s → Measurable[mΩ] (fun ω ↦ κ ω s))
    (h : E →ᵇ ℝ) :
    StronglyMeasurable[mΩ] (fun ω ↦ ∫ y, h y ∂κ ω) := by
  let κ₀ : Kernel Ω E := ⟨κ, Measure.measurable_of_measurable_coe κ hκ_meas⟩
  exact StronglyMeasurable.integral_kernel (κ := κ₀) h.continuous.measurable.stronglyMeasurable

private lemma integrable_kernel_integral_bcf [OpensMeasurableSpace E]
    [mG : MeasurableSpace Ω]
    {κ : Ω → Measure E} (hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ_meas : ∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s))
    (h : E →ᵇ ℝ) :
    StronglyMeasurable[mG] (fun ω ↦ ∫ y, h y ∂κ ω) ∧
      (∀ ω, ‖∫ y, h y ∂κ ω‖ ≤ ‖h‖) := by
  refine ⟨stronglyMeasurable_kernel_integral_bcf hκ_meas h, fun ω ↦ ?_⟩
  let _ : IsProbabilityMeasure (κ ω) := hκ_prob ω
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    ∫ y, ‖h y‖ ∂κ ω ≤ ∫ _, ‖h‖ ∂κ ω :=
      integral_mono (h.integrable (κ ω)).norm (integrable_const ‖h‖) fun y ↦ h.norm_coe_le_norm y
    _ = ‖h‖ := by simp

private lemma integral_mul_condExp_eq_integral_condExp_mul {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hm : mG ≤ m₀) {f g : Ω → ℝ} {C : ℝ} (hf : Integrable f P)
    (hg_meas : AEStronglyMeasurable g P) (hg_bdd : ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, f ω * P[g | mG] ω ∂P = ∫ ω, P[f | mG] ω * g ω ∂P := by
  have hg_int : Integrable g P := Integrable.of_bound hg_meas C (ae_of_all _ hg_bdd)
  have hcondg_sm : StronglyMeasurable[mG] (P[g | mG]) := stronglyMeasurable_condExp (m := mG)
  have hcondg_bdd : ∀ᵐ ω ∂P, ‖P[g | mG] ω‖ ≤ C := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := mG) (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hg_bdd ω)] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hf_cg_int : Integrable (f * P[g | mG]) P :=
    Integrable.mul_bdd hf (hcondg_sm.mono hm).aestronglyMeasurable hcondg_bdd
  have hcf_g_int : Integrable (P[f | mG] * g) P :=
    Integrable.mul_bdd integrable_condExp hg_meas (ae_of_all _ hg_bdd)
  have h1 : P[f * P[g | mG] | mG] =ᵐ[P] P[f | mG] * P[g | mG] :=
    condExp_mul_of_stronglyMeasurable_right hcondg_sm hf_cg_int hf
  have h2 : P[P[f | mG] * g | mG] =ᵐ[P] P[f | mG] * P[g | mG] :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (m := mG)) hcf_g_int hg_int
  have h_lhs : ∫ ω, (f * P[g | mG]) ω ∂P = ∫ ω, P[f * P[g | mG] | mG] ω ∂P :=
    (integral_condExp (μ := P) (m := mG) (f := f * P[g | mG]) hm).symm
  have h_rhs : ∫ ω, (P[f | mG] * g) ω ∂P = ∫ ω, P[P[f | mG] * g | mG] ω ∂P :=
    (integral_condExp (μ := P) (m := mG) (f := P[f | mG] * g) hm).symm
  have lhs_eq : ∫ ω, f ω * P[g | mG] ω ∂P = ∫ ω, P[f | mG] ω * P[g | mG] ω ∂P :=
    h_lhs.trans (integral_congr_ae h1)
  have rhs_eq : ∫ ω, P[f | mG] ω * g ω ∂P = ∫ ω, P[f | mG] ω * P[g | mG] ω ∂P :=
    h_rhs.trans (integral_congr_ae h2)
  exact lhs_eq.trans rhs_eq.symm

private lemma integral_cond_map_bcf [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {F : Set Ω} (hF : MeasurableSet F)
    {X : Ω → E} (hX : AEMeasurable X P) (h : E →ᵇ ℝ) :
    ∫ y, h y ∂((P[|F]).map X) =
      (P.real F)⁻¹ * ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * h (X ω) ∂P := by
  have hXF : AEMeasurable X (P[|F]) := hX.mono_ac cond_absolutelyContinuous
  rw [integral_map hXF h.continuous.aestronglyMeasurable]
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, ← integral_indicator hF]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ F <;> simp [hω]

private lemma integral_cond_bind_bcf [OpensMeasurableSpace E] {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : mG ≤ m₀)
    {F : Set Ω} (hF : MeasurableSet F) (hFP : P F ≠ 0) {κ : Ω → Measure E}
    (hκp : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ_meas : ∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s))
    (h : E →ᵇ ℝ) :
    ∫ y, h y ∂((P[|F]).bind κ) =
      (P.real F)⁻¹ * ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * (∫ y, h y ∂κ ω) ∂P := by
  have hκ_amb : Measurable κ :=
    (@Measure.measurable_of_measurable_coe E Ω mE mG κ hκ_meas).mono hm le_rfl
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  let _ : IsProbabilityMeasure ((P[|F]).bind κ) :=
    isProbabilityMeasure_bind hκ_amb.aemeasurable (ae_of_all _ hκp)
  rw [Measure.integral_bind hκ_amb.aemeasurable (h.integrable _)]
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, ← integral_indicator hF]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ F <;> simp [hω]

private lemma integral_mul_eq_condExp_mul_of_stronglyMeasurable {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm : mG ≤ m₀)
    {f u : Ω → ℝ} {C : ℝ} (hf : Integrable f P) (hu_sm : StronglyMeasurable[mG] u)
    (hu_bdd : ∀ᵐ ω ∂P, ‖u ω‖ ≤ C) :
    ∫ ω, f ω * u ω ∂P = ∫ ω, P[f | mG] ω * u ω ∂P := by
  have hint1 : Integrable (f * u) P :=
    Integrable.mul_bdd hf (hu_sm.mono hm).aestronglyMeasurable hu_bdd
  have hint2 : Integrable (P[f | mG] * u) P :=
    Integrable.mul_bdd integrable_condExp (hu_sm.mono hm).aestronglyMeasurable hu_bdd
  have h1 := condExp_mul_of_stronglyMeasurable_right hu_sm hint1 hf
  have h2 := condExp_mul_of_stronglyMeasurable_right hu_sm hint2 integrable_condExp
  have h_lhs : ∫ ω, (f * u) ω ∂P = ∫ ω, P[f * u | mG] ω ∂P :=
    (integral_condExp (μ := P) (m := mG) (f := f * u) hm).symm
  have h_rhs : ∫ ω, (P[f | mG] * u) ω ∂P = ∫ ω, P[P[f | mG] * u | mG] ω ∂P :=
    (integral_condExp (μ := P) (m := mG) (f := P[f | mG] * u) hm).symm
  have h2' : P[P[f | mG] * u | mG] =ᵐ[P] P[f | mG] * u := by
    filter_upwards [h2, condExp_condExp_of_le (μ := P) (f := f) le_rfl hm] with ω h2ω hccω
    simpa only [Pi.mul_apply, hccω] using h2ω
  exact (h_lhs.trans (integral_congr_ae h1)).trans (h_rhs.trans (integral_congr_ae h2')).symm

private lemma simpleFunc_mul_integral_eq {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : mG ≤ m₀) (s : @SimpleFunc Ω mG ℝ)
    {u : Ω → ℝ} {C : ℝ} (hu : AEStronglyMeasurable u P) (hub : ∀ᵐ ω ∂P, ‖u ω‖ ≤ C) :
    ∫ ω, (s : Ω → ℝ) ω * u ω ∂P =
      ∑ c ∈ @SimpleFunc.range Ω ℝ mG s,
        c * ∫ ω, (s ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ)) ω * u ω ∂P := by
  have hpt : (fun ω ↦ (s : Ω → ℝ) ω * u ω) =
      fun ω ↦ ∑ c ∈ @SimpleFunc.range Ω ℝ mG s,
        c * ((s ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ)) ω * u ω) := by
    ext ω
    have hsum : (∑ c ∈ @SimpleFunc.range Ω ℝ mG s,
        c * ((s ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ)) ω * u ω)) = (s : Ω → ℝ) ω * u ω := by
      rw [Finset.sum_eq_single (s ω)
        (fun c _ hc ↦ by simp [Ne.symm hc])
        (fun hn ↦ absurd (@SimpleFunc.mem_range_self Ω ℝ mG s ω) hn)]
      simp
    exact hsum.symm
  rw [hpt, integral_finsetSum]
  · refine Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
  · intro c _
    exact (Integrable.mul_bdd ((integrable_const (1 : ℝ)).indicator
      (hm _ (@SimpleFunc.measurableSet_fiber Ω ℝ mG s c))) hu hub).const_mul c

private lemma exists_simpleFunc_trim_l1_approx {Ω : Type*} [mG : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : SimpleFunc Ω ℝ, Integrable (fun ω ↦ s ω) μ ∧
      eLpNorm (g - (s : Ω → ℝ)) 1 μ < ENNReal.ofReal δ := by
  obtain ⟨s, hs, _⟩ := (memLp_one_iff_integrable.mpr hg).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hδ).ne'
  exact ⟨s, SimpleFunc.integrable_of_isFiniteMeasure s, hs⟩

/-- Shared `L¹` simple-function extension lemma: if `g i` and `gLim` are uniformly bounded `P`-a.e.
`StronglyMeasurable[mG]` functions and `∫_F g i → ∫_F gLim` for every `F ∈ mG`, then
`∫ f * g i → ∫ f * gLim` for every `f ∈ L¹(P)`. -/
private lemma tendsto_integral_mul_of_forall_indicator {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm : mG ≤ m₀)
    {l : Filter ι} {g : ι → Ω → ℝ} {gLim : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg_sm : ∀ i, StronglyMeasurable[mG] (g i)) (hg_bdd : ∀ i, ∀ᵐ ω ∂P, ‖g i ω‖ ≤ C)
    (hgL_sm : AEStronglyMeasurable[mG] gLim (P.trim hm)) (hgL_bdd : ∀ᵐ ω ∂P, ‖gLim ω‖ ≤ C)
    (hind : ∀ F : Set Ω, MeasurableSet[mG] F →
      Tendsto (fun i ↦ ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * g i ω ∂P) l
        (𝓝 (∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * gLim ω ∂P)))
    {f : Ω → ℝ} (hf : Integrable f P) :
    Tendsto (fun i ↦ ∫ ω, f ω * g i ω ∂P) l (𝓝 (∫ ω, f ω * gLim ω ∂P)) := by
  have hgL_amb : AEStronglyMeasurable gLim P :=
    ⟨hgL_sm.mk gLim, (hgL_sm.stronglyMeasurable_mk).mono hm,
      measure_eq_zero_of_trim_eq_zero hm hgL_sm.ae_eq_mk⟩
  have hrew_i (i : ι) : ∫ ω, f ω * g i ω ∂P = ∫ ω, P[f | mG] ω * g i ω ∂P :=
    integral_mul_eq_condExp_mul_of_stronglyMeasurable hm hf (hg_sm i) (hg_bdd i)
  have hrew_lim : ∫ ω, f ω * gLim ω ∂P = ∫ ω, P[f | mG] ω * gLim ω ∂P := by
    let gL₀ := hgL_sm.mk gLim
    have hgL_eq : gLim =ᵐ[P] gL₀ := measure_eq_zero_of_trim_eq_zero hm hgL_sm.ae_eq_mk
    have hgL₀_bdd : ∀ᵐ ω ∂P, ‖gL₀ ω‖ ≤ C := by
      filter_upwards [hgL_bdd, hgL_eq] with ω hω heq
      rwa [← heq]
    have heq_main := integral_mul_eq_condExp_mul_of_stronglyMeasurable hm hf
      hgL_sm.stronglyMeasurable_mk hgL₀_bdd
    have h1 : (fun ω ↦ f ω * gLim ω) =ᵐ[P] fun ω ↦ f ω * gL₀ ω :=
      hgL_eq.mono fun _ hω ↦ congrArg (f _ * ·) hω
    have h2 : (fun ω ↦ P[f | mG] ω * gLim ω) =ᵐ[P] fun ω ↦ P[f | mG] ω * gL₀ ω :=
      hgL_eq.mono fun _ hω ↦ congrArg (P[f | mG] _ * ·) hω
    exact (integral_congr_ae h1).trans (heq_main.trans (integral_congr_ae h2).symm)
  have hsimp (s : @SimpleFunc Ω mG ℝ) :
      Tendsto (fun i ↦ ∫ ω, (s : Ω → ℝ) ω * g i ω ∂P) l
        (𝓝 (∫ ω, (s : Ω → ℝ) ω * gLim ω ∂P)) := by
    simp_rw [simpleFunc_mul_integral_eq hm s ((hg_sm _).mono hm).aestronglyMeasurable (hg_bdd _),
      simpleFunc_mul_integral_eq hm s hgL_amb hgL_bdd]
    exact tendsto_finsetSum (@SimpleFunc.range Ω ℝ mG s) fun c _ ↦
      (hind (s ⁻¹' {c}) (@SimpleFunc.measurableSet_fiber Ω ℝ mG s c)).const_mul c
  have hcf_trim_int : Integrable (P[f | mG]) (P.trim hm) :=
    (integrable_condExp (μ := P) (m := mG) (f := f)).trim hm (stronglyMeasurable_condExp (m := mG))
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε3 : 0 < ε / (3 * (C + 1)) := by positivity
  let _ : @IsFiniteMeasure Ω mG (P.trim hm) := @MeasureTheory.isFiniteMeasure_trim Ω mG m₀ P hm _
  obtain ⟨s, hs_trim_int, hs_err⟩ :=
    @exists_simpleFunc_trim_l1_approx Ω mG (P.trim hm) _ (P[f | mG]) hcf_trim_int _ hε3
  have hs_sm : StronglyMeasurable[mG] (s : Ω → ℝ) := @SimpleFunc.stronglyMeasurable Ω ℝ mG _ s
  have hs_int : Integrable (fun ω ↦ s ω) P :=
    Integrable.of_bound (hs_sm.mono hm).aestronglyMeasurable
      (∑ c ∈ @SimpleFunc.range Ω ℝ mG s, |c|)
      (ae_of_all _ fun ω ↦ Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
        (@SimpleFunc.mem_range_self Ω ℝ mG s ω))
  have hcf_sm : StronglyMeasurable[mG] (P[f | mG]) := stronglyMeasurable_condExp (m := mG)
  have hs_L1 : ∫ ω, |P[f | mG] ω - s ω| ∂P < ε / (3 * (C + 1)) := by
    have htr : eLpNorm (P[f | mG] - (s : Ω → ℝ)) 1 P =
        eLpNorm (P[f | mG] - (s : Ω → ℝ)) 1 (P.trim hm) :=
      (eLpNorm_trim hm (hcf_sm.sub hs_sm)).symm
    have hdiff_int : Integrable (P[f | mG] - (s : Ω → ℝ)) P :=
      (integrable_condExp (μ := P) (m := mG) (f := f)).sub hs_int
    have hl1 : ∫ ω, |P[f | mG] ω - s ω| ∂P = (eLpNorm (P[f | mG] - (s : Ω → ℝ)) 1 P).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      · rfl
      · exact hdiff_int.aestronglyMeasurable
    rw [hl1, htr]
    exact ENNReal.toReal_lt_of_lt_ofReal hs_err
  have h_err (u : Ω → ℝ) (hu_sm : AEStronglyMeasurable u P) (hu_bdd : ∀ᵐ ω ∂P, ‖u ω‖ ≤ C) :
      |∫ ω, P[f | mG] ω * u ω ∂P - ∫ ω, (s : Ω → ℝ) ω * u ω ∂P| < ε / 3 := by
    have h1 : Integrable (fun ω ↦ P[f | mG] ω * u ω) P :=
      Integrable.mul_bdd integrable_condExp hu_sm hu_bdd
    have h2 : Integrable (fun ω ↦ (s : Ω → ℝ) ω * u ω) P :=
      Integrable.mul_bdd hs_int hu_sm hu_bdd
    have hsub_eq : (fun ω ↦ P[f | mG] ω * u ω - (s : Ω → ℝ) ω * u ω) =
        fun ω ↦ (P[f | mG] ω - s ω) * u ω := by ext; ring
    have hdiff_int : Integrable (fun ω ↦ (P[f | mG] ω - s ω) * u ω) P :=
      Integrable.mul_bdd (integrable_condExp.sub hs_int) hu_sm hu_bdd
    rw [← integral_sub h1 h2, hsub_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hle : ∫ ω, ‖(P[f | mG] ω - s ω) * u ω‖ ∂P ≤ (C + 1) * ∫ ω, |P[f | mG] ω - s ω| ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae hdiff_int.norm
        ((integrable_condExp.sub hs_int).abs.const_mul _) ?_
      filter_upwards [hu_bdd] with ω hω
      rw [norm_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hω.trans (le_add_of_nonneg_right zero_le_one))
        (abs_nonneg _)
    calc _ ≤ (C + 1) * ∫ ω, |P[f | mG] ω - s ω| ∂P := hle
      _ < (C + 1) * (ε / (3 * (C + 1))) := mul_lt_mul_of_pos_left hs_L1 (by positivity)
      _ = ε / 3 := by field_simp
  have hs_lim := hsimp s
  rw [Metric.tendsto_nhds] at hs_lim
  filter_upwards [hs_lim (ε / 3) (by positivity)] with i hi
  rw [Real.dist_eq, hrew_i i, hrew_lim]
  rw [Real.dist_eq] at hi
  have he1 := h_err (g i) ((hg_sm i).mono hm).aestronglyMeasurable (hg_bdd i)
  have he2 := h_err gLim hgL_amb hgL_bdd
  calc
    |∫ ω, P[f | mG] ω * g i ω ∂P - ∫ ω, P[f | mG] ω * gLim ω ∂P|
      ≤ |∫ ω, P[f | mG] ω * g i ω ∂P - ∫ ω, (s : Ω → ℝ) ω * g i ω ∂P| +
          |∫ ω, (s : Ω → ℝ) ω * g i ω ∂P - ∫ ω, P[f | mG] ω * gLim ω ∂P| :=
        abs_sub_le _ _ _
    _ ≤ |∫ ω, P[f | mG] ω * g i ω ∂P - ∫ ω, (s : Ω → ℝ) ω * g i ω ∂P| +
          (|∫ ω, (s : Ω → ℝ) ω * g i ω ∂P - ∫ ω, (s : Ω → ℝ) ω * gLim ω ∂P| +
            |∫ ω, (s : Ω → ℝ) ω * gLim ω ∂P - ∫ ω, P[f | mG] ω * gLim ω ∂P|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ = |∫ ω, P[f | mG] ω * g i ω ∂P - ∫ ω, (s : Ω → ℝ) ω * g i ω ∂P| +
          |∫ ω, (s : Ω → ℝ) ω * g i ω ∂P - ∫ ω, (s : Ω → ℝ) ω * gLim ω ∂P| +
          |∫ ω, P[f | mG] ω * gLim ω ∂P - ∫ ω, (s : Ω → ℝ) ω * gLim ω ∂P| := by
        rw [abs_sub_comm (∫ ω, (s : Ω → ℝ) ω * gLim ω ∂P) _]; ring
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add he1 hi) he2
    _ = ε := by ring

end Helpers

/-! ### 2. Conditional Probability, CDF, and Characteristic Function Characterizations -/

section Characterizations

variable {ι ι' Ω Ω' E : Type*} [TopologicalSpace E] [mE : MeasurableSpace E]

/-- Precomposing a `TendstoStablyKernel` family along a filter map `u : ι' → ι` tending to `l`
preserves stable convergence. -/
theorem TendstoStablyKernel.comp_tendsto {X : ι → Ω → E} {l : Filter ι} {l' : Filter ι'}
    {κ : Ω → Measure E} {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {u : ι' → ι}
    (h : TendstoStablyKernel X l κ mG P) (hu : Tendsto u l' l) :
    TendstoStablyKernel (fun k ↦ X (u k)) l' κ mG P :=
  ⟨h.1, fun k ↦ h.2.1 (u k), h.2.2.1, h.2.2.2.1, fun f hf g ↦ (h.2.2.2.2 f hf g).comp hu⟩

/-- Kernel-valued $\mathcal{G}$-stable convergence is monotone in the index filter. -/
theorem TendstoStablyKernel.mono_left {X : ι → Ω → E} {l₁ l₂ : Filter ι}
    {κ : Ω → Measure E} {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (h : TendstoStablyKernel X l₂ κ mG P) (hl : l₁ ≤ l₂) :
    TendstoStablyKernel X l₁ κ mG P :=
  h.comp_tendsto (tendsto_id'.2 hl)

/-- Replacing a stably convergent family by an eventually `P`-a.e. equal `AEMeasurable` family
preserves kernel-valued $\mathcal{G}$-stable convergence. -/
theorem TendstoStablyKernel.congr'
    {X Y : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (h : TendstoStablyKernel X l κ mG P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hXY : ∀ᶠ i in l, X i =ᵐ[P] Y i) : TendstoStablyKernel Y l κ mG P := by
  refine ⟨h.1, hY, h.2.2.1, h.2.2.2.1, fun f hf g ↦ ?_⟩
  refine (h.2.2.2.2 f hf g).congr' ?_
  filter_upwards [hXY] with i hi
  have hcond : P[fun ω' ↦ g (X i ω') | mG] =ᵐ[P] P[fun ω' ↦ g (Y i ω') | mG] :=
    condExp_congr_ae (hi.mono fun _ hω ↦ congrArg g hω)
  exact integral_congr_ae (hcond.mono fun _ hω ↦ congrArg (fun x ↦ f _ * x) hω)

/-- Replacing a stably convergent family by a pointwise `P`-a.e. equal family preserves
kernel-valued $\mathcal{G}$-stable convergence. -/
theorem TendstoStablyKernel.congr
    {X Y : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (h : TendstoStablyKernel X l κ mG P) (hXY : ∀ i, X i =ᵐ[P] Y i) :
    TendstoStablyKernel Y l κ mG P :=
  h.congr' (fun i ↦ (h.2.1 i).congr (hXY i)) (.of_forall hXY)

/-- Precomposing a `TendstoStably` family along a filter map `u : ι' → ι` tending to `l` preserves
random-variable stable convergence. -/
theorem TendstoStably.comp_tendsto {X : ι → Ω → E} {l : Filter ι} {l' : Filter ι'}
    {Z : Ω → E} {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {u : ι' → ι}
    (h : TendstoStably X l Z mG P) (hu : Tendsto u l' l) :
    TendstoStably (fun k ↦ X (u k)) l' Z mG P :=
  ⟨h.1, fun k ↦ h.2.1 (u k), h.2.2.1, fun f hf g ↦ (h.2.2.2 f hf g).comp hu⟩

/-- Random-variable $\mathcal{G}$-stable convergence is monotone in the index filter. -/
theorem TendstoStably.mono_left {X : ι → Ω → E} {l₁ l₂ : Filter ι}
    {Z : Ω → E} {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (h : TendstoStably X l₂ Z mG P) (hl : l₁ ≤ l₂) :
    TendstoStably X l₁ Z mG P :=
  h.comp_tendsto (tendsto_id'.2 hl)

/-- Projecting a $\mathcal{G}$-mixing family to its constant kernel-valued stable limit. -/
theorem TendstoMixing.tendstoStablyKernel {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} (h : TendstoMixing X l Z mG P P') :
    TendstoStablyKernel X l (fun _ ↦ P'.map Z) mG P :=
  h.1

/-- Precomposing a `TendstoMixing` family along a filter map `u : ι' → ι` tending to `l` preserves
mixing convergence. -/
theorem TendstoMixing.comp_tendsto {X : ι → Ω → E} {l : Filter ι} {l' : Filter ι'}
    {Z : Ω' → E} {mG : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {u : ι' → ι} (h : TendstoMixing X l Z mG P P') (hu : Tendsto u l' l) :
    TendstoMixing (fun k ↦ X (u k)) l' Z mG P P' :=
  ⟨h.1.comp_tendsto hu, h.2⟩

/-- $\mathcal{G}$-mixing convergence is monotone in the index filter. -/
theorem TendstoMixing.mono_left {X : ι → Ω → E} {l₁ l₂ : Filter ι} {Z : Ω' → E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} (h : TendstoMixing X l₂ Z mG P P') (hl : l₁ ≤ l₂) :
    TendstoMixing X l₁ Z mG P P' :=
  h.comp_tendsto (tendsto_id'.2 hl)

private lemma tendsto_cond_of_integral_condExp_tendsto [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E} {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : mG ≤ m₀)
    (hX : ∀ i, AEMeasurable (X i) P) (hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ_meas : ∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s))
    (hlim : ∀ (f : Ω → ℝ), Integrable f P → ∀ h : E →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ ω, f ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P) l
        (𝓝 (∫ ω, f ω * (∫ y, h y ∂κ ω) ∂P)))
    {F : Set Ω} (hF : MeasurableSet[mG] F) (hFP : P F ≠ 0) :
    Tendsto
      (fun i ↦ @Measure.toProbabilityMeasure E mE ((P[|F]).map (X i)) (by
        let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP; infer_instance))
      l
      (𝓝 (@Measure.toProbabilityMeasure E mE ((P[|F]).bind κ) (by
        let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
        exact isProbabilityMeasure_bind
          ((@Measure.measurable_of_measurable_coe E Ω mE mG κ hκ_meas).mono hm le_rfl).aemeasurable
          (ae_of_all _ hκ_prob)))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro h
  have hintF : Integrable (F.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hm F hF)
  have hcond : ∀ i,
      ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P =
        ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * h (X i ω) ∂P := fun i ↦ by
    have hmeas : AEStronglyMeasurable (fun ω' ↦ h (X i ω')) P :=
      (h.continuous.measurable.comp_aemeasurable (hX i)).aestronglyMeasurable
    rw [integral_mul_condExp_eq_integral_condExp_mul hm hintF hmeas
        (fun ω ↦ h.norm_coe_le_norm (X i ω)),
      condExp_of_stronglyMeasurable hm ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hF)
        hintF]
  have h_lim_f := (hlim (F.indicator (fun _ ↦ (1 : ℝ))) hintF h).const_mul (P.real F)⁻¹
  refine (h_lim_f.congr' (.of_forall fun i ↦ ?_)).trans_eq (congrArg 𝓝 ?_)
  · change (P.real F)⁻¹ *
      ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P = _
    rw [hcond i, ← integral_cond_map_bcf (hm F hF) (hX i) h, Measure.coe_toProbabilityMeasure]
  · rw [Measure.coe_toProbabilityMeasure]
    exact (integral_cond_bind_bcf hm (hm F hF) hFP hκ_prob hκ_meas h).symm

/-- **Conditional-probability characterization of $\mathcal{G}$-stable convergence**:
`X i → κ` `mG`-stably along `l` if and only if for every `F ∈ mG` with `P F ≠ 0`, the conditional
laws `(P[|F]).map (X i)` converge weakly to `(P[|F]).bind κ` in `ProbabilityMeasure E`. -/
theorem tendstoStablyKernel_iff_forall_cond [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E} {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    TendstoStablyKernel X l κ mG P ↔
      ∃ (hm : mG ≤ m₀) (_ : ∀ i, AEMeasurable (X i) P)
        (hκp : ∀ ω, IsProbabilityMeasure (κ ω))
        (hκm : ∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s)),
        ∀ F : Set Ω, MeasurableSet[mG] F → ∀ hFP : P F ≠ 0,
          Tendsto
            (fun i ↦ @Measure.toProbabilityMeasure E mE ((P[|F]).map (X i)) (by
              let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
              infer_instance))
            l
            (𝓝 (@Measure.toProbabilityMeasure E mE ((P[|F]).bind κ) (by
              let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
              exact isProbabilityMeasure_bind
                ((@Measure.measurable_of_measurable_coe E Ω mE mG κ hκm).mono hm
                  le_rfl).aemeasurable
                (ae_of_all _ hκp)))) := by
  constructor
  · rintro ⟨hm, hX, hκp, hκm, hlim⟩
    exact ⟨hm, hX, hκp, hκm, fun F hF hFP ↦
      tendsto_cond_of_integral_condExp_tendsto hm hX hκp hκm hlim hF hFP⟩
  · rintro ⟨hm, hX, hκp, hκm, hcond⟩
    refine ⟨hm, hX, hκp, hκm, fun f hf h ↦ ?_⟩
    obtain ⟨hk_sm, hk_bdd⟩ := @integrable_kernel_integral_bcf Ω E _ mE _ mG κ hκp hκm h
    refine tendsto_integral_mul_of_forall_indicator hm (norm_nonneg h)
      (fun _ ↦ stronglyMeasurable_condExp (m := mG))
      (fun i ↦ ae_bdd_abs_condExp_of_ae_bdd_abs (m := mG) (ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm (X i ω)))
      hk_sm.aestronglyMeasurable (ae_of_all _ hk_bdd) (fun F hF ↦ ?_) hf
    by_cases hFP : P F = 0
    · have hnot : ∀ᵐ ω ∂P, ω ∉ F := by
        rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hFP
      refine ((tendsto_const_nhds (x := (0 : ℝ))).congr' (.of_forall fun i ↦ ?_)).trans_eq
        (congrArg 𝓝 ?_)
      · exact ((integral_congr_ae (hnot.mono fun _ hω ↦ by
          simp [Set.indicator_of_notMem hω])).trans (integral_zero Ω ℝ)).symm
      · exact ((integral_congr_ae (hnot.mono fun _ hω ↦ by
          simp [Set.indicator_of_notMem hω])).trans (integral_zero Ω ℝ)).symm
    · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
      have hintF : Integrable (F.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hm F hF)
      have h_w := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (hcond F hF hFP)) h).const_mul (P.real F)
      have hF_pos : P.real F ≠ 0 := by
        rw [Measure.real, ENNReal.toReal_ne_zero]; exact ⟨hFP, measure_ne_top P F⟩
      refine (h_w.congr' (.of_forall fun i ↦ ?_)).trans_eq (congrArg 𝓝 ?_)
      · change P.real F * ∫ y, h y ∂((P[|F]).map (X i)) = _
        calc P.real F * ∫ y, h y ∂((P[|F]).map (X i))
            = P.real F * ((P.real F)⁻¹ *
                ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * h (X i ω) ∂P) := by
              rw [integral_cond_map_bcf (hm F hF) (hX i) h]
          _ = ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * h (X i ω) ∂P := by
              rw [← mul_assoc, mul_inv_cancel₀ hF_pos, one_mul]
          _ = ∫ ω, P[F.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * h (X i ω) ∂P := by
              rw [condExp_of_stronglyMeasurable hm
                ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hF) hintF]
          _ = ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P :=
              (integral_mul_condExp_eq_integral_condExp_mul hm hintF
                (h.continuous.measurable.comp_aemeasurable (hX i)).aestronglyMeasurable
                (fun ω ↦ h.norm_coe_le_norm (X i ω))).symm
      · change P.real F * ∫ y, h y ∂((P[|F]).bind κ) = _
        rw [integral_cond_bind_bcf hm (hm F hF) hFP hκp hκm h, ← mul_assoc,
          mul_inv_cancel₀ hF_pos, one_mul]

/-- **Conditional-probability characterization of random-variable $\mathcal{G}$-stable
convergence**: `X i → Z` `mG`-stably along `l` if and only if for every `F ∈ mG` with `P F ≠ 0`,
`(P[|F]).map (X i) → (P[|F]).map Z` weakly in `ProbabilityMeasure E`. -/
theorem tendstoStably_iff_forall_cond [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {Z : Ω → E} {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    TendstoStably X l Z mG P ↔
      ∃ (_ : mG ≤ m₀) (_ : ∀ i, AEMeasurable (X i) P) (_ : AEMeasurable Z P),
        ∀ F : Set Ω, MeasurableSet[mG] F → ∀ hFP : P F ≠ 0,
          Tendsto
            (fun i ↦ @Measure.toProbabilityMeasure E mE ((P[|F]).map (X i)) (by
              let _ := cond_isProbabilityMeasure hFP; infer_instance))
            l (𝓝 (@Measure.toProbabilityMeasure E mE ((P[|F]).map Z) (by
              let _ := cond_isProbabilityMeasure hFP; infer_instance))) := by
  constructor
  · rintro ⟨hm, hX, hZ, hlim⟩
    refine ⟨hm, hX, hZ, fun F hF hFP ↦ ?_⟩
    let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro h
    have hintF : Integrable (F.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hm F hF)
    have hcond_eq (Y : Ω → E) (hY : AEMeasurable Y P) :
        ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ h (Y ω') | mG] ω ∂P =
          ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * h (Y ω) ∂P := by
      have hmeas : AEStronglyMeasurable (fun ω' ↦ h (Y ω')) P :=
        (h.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable
      rw [integral_mul_condExp_eq_integral_condExp_mul hm hintF hmeas
          (fun ω ↦ h.norm_coe_le_norm (Y ω)),
        condExp_of_stronglyMeasurable hm
          ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hF) hintF]
    have h_lim_f := (hlim (F.indicator (fun _ ↦ (1 : ℝ))) hintF h).const_mul (P.real F)⁻¹
    refine (h_lim_f.congr' (.of_forall fun i ↦ ?_)).trans_eq (congrArg 𝓝 ?_)
    · change (P.real F)⁻¹ *
        ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ h (X i ω') | mG] ω ∂P = _
      rw [hcond_eq (X i) (hX i), ← integral_cond_map_bcf (hm F hF) (hX i) h,
        Measure.coe_toProbabilityMeasure]
    · rw [hcond_eq Z hZ, ← integral_cond_map_bcf (hm F hF) hZ h, Measure.coe_toProbabilityMeasure]
  · rintro ⟨hm, hX, hZ, hcond⟩
    refine ⟨hm, hX, hZ, fun f hf h ↦ ?_⟩
    refine tendsto_integral_mul_of_forall_indicator hm (norm_nonneg h)
      (fun _ ↦ stronglyMeasurable_condExp (m := mG))
      (fun i ↦ ae_bdd_abs_condExp_of_ae_bdd_abs (m := mG) (ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm (X i ω)))
      (stronglyMeasurable_condExp (m := mG)).aestronglyMeasurable
      (ae_bdd_abs_condExp_of_ae_bdd_abs (m := mG) (ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm (Z ω)))
      (fun F hF ↦ ?_) hf
    by_cases hFP : P F = 0
    · have hnot : ∀ᵐ ω ∂P, ω ∉ F := by
        rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hFP
      refine ((tendsto_const_nhds (x := (0 : ℝ))).congr' (.of_forall fun i ↦ ?_)).trans_eq
        (congrArg 𝓝 ?_)
      · exact ((integral_congr_ae (hnot.mono fun _ hω ↦ by
          simp [Set.indicator_of_notMem hω])).trans (integral_zero Ω ℝ)).symm
      · exact ((integral_congr_ae (hnot.mono fun _ hω ↦ by
          simp [Set.indicator_of_notMem hω])).trans (integral_zero Ω ℝ)).symm
    · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
      have hintF : Integrable (F.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hm F hF)
      have h_w := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (hcond F hF hFP)) h).const_mul (P.real F)
      have hF_pos : P.real F ≠ 0 := by
        rw [Measure.real, ENNReal.toReal_ne_zero]; exact ⟨hFP, measure_ne_top P F⟩
      have hcond_eq (Y : Ω → E) (hY : AEMeasurable Y P) :
          P.real F * ∫ y, h y ∂((P[|F]).map Y) =
            ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ h (Y ω') | mG] ω ∂P := by
        calc P.real F * ∫ y, h y ∂((P[|F]).map Y)
            = P.real F * ((P.real F)⁻¹ *
                ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * h (Y ω) ∂P) := by
              rw [integral_cond_map_bcf (hm F hF) hY h]
          _ = ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * h (Y ω) ∂P := by
              rw [← mul_assoc, mul_inv_cancel₀ hF_pos, one_mul]
          _ = ∫ ω, P[F.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * h (Y ω) ∂P := by
              rw [condExp_of_stronglyMeasurable hm
                ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hF) hintF]
          _ = ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω * P[fun ω' ↦ h (Y ω') | mG] ω ∂P :=
              (integral_mul_condExp_eq_integral_condExp_mul hm hintF
                (h.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable
                (fun ω ↦ h.norm_coe_le_norm (Y ω))).symm
      refine (h_w.congr' (.of_forall fun i ↦ ?_)).trans_eq (congrArg 𝓝 ?_)
      · exact hcond_eq (X i) (hX i)
      · exact hcond_eq Z hZ

/-- **$\mathcal{G}$-stable convergence implies weak convergence of pushforward measures**:
specializing `tendstoStablyKernel_iff_forall_cond` to `F = Set.univ` shows `P.map (X i) → P.bind κ`
in `ProbabilityMeasure E`. -/
theorem TendstoStablyKernel.tendsto_probabilityMeasure [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E} {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : TendstoStablyKernel X l κ mG P) :
    ∃ hprob : IsProbabilityMeasure (P.bind κ),
      Tendsto (fun i ↦ (P.map (X i)).toProbabilityMeasure) l
        (𝓝 (@Measure.toProbabilityMeasure E mE (P.bind κ) hprob)) := by
  have ⟨hm, _, hκp, hκm, hcond⟩ := tendstoStablyKernel_iff_forall_cond.mp h
  have hprob : IsProbabilityMeasure (P.bind κ) :=
    isProbabilityMeasure_bind
      ((@Measure.measurable_of_measurable_coe E Ω mE mG κ hκm).mono hm le_rfl).aemeasurable
      (ae_of_all _ hκp)
  have hF := hcond Set.univ MeasurableSet.univ (by simp)
  simp only [cond_univ] at hF
  exact ⟨hprob, hF⟩

/-- **$\mathcal{G}$-stable convergence implies ordinary convergence in distribution**: specializing
`tendstoStablyKernel_iff_forall_cond` to `F = Set.univ` shows `X i → id` in distribution toward
`P.bind κ`. -/
theorem TendstoStablyKernel.tendstoInDistribution [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E} {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : TendstoStablyKernel X l κ mG P) [IsProbabilityMeasure (P.bind κ)] :
    TendstoInDistribution X l (id : E → E) (fun _ ↦ P) (P.bind κ) := by
  obtain ⟨_, ht⟩ := h.tendsto_probabilityMeasure
  exact ⟨h.2.1, aemeasurable_id, by simpa using ht⟩

/-- **Random-variable $\mathcal{G}$-stable convergence implies ordinary convergence in
distribution**. -/
theorem TendstoStably.tendstoInDistribution [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {Z : Ω → E} {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : TendstoStably X l Z mG P) :
    TendstoInDistribution X l Z (fun _ ↦ P) P := by
  have ⟨_, hX, hZ, hcond⟩ := tendstoStably_iff_forall_cond.mp h
  have hF := hcond Set.univ MeasurableSet.univ (by simp)
  simp only [cond_univ] at hF
  exact ⟨hX, hZ, hF⟩

/-- **$\mathcal{G}$-mixing convergence implies ordinary convergence in distribution**. -/
theorem TendstoMixing.tendstoInDistribution [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E} {mG : MeasurableSpace Ω}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (h : TendstoMixing X l Z mG P P') :
    TendstoInDistribution X l Z (fun _ ↦ P) P' := by
  obtain ⟨_, ht⟩ := h.1.tendsto_probabilityMeasure
  have hbind : P.bind (fun _ : Ω ↦ P'.map Z) = P'.map Z := by simp [Measure.bind_const]
  exact ⟨h.1.2.1, h.2, by simpa [hbind] using ht⟩

/-- **Conditional CDF characterization on `ℝ`**: `X i → κ` `mG`-stably along a countably
generated filter `l` if and only if for every `F ∈ mG` with `P F ≠ 0`, the conditional laws
converge at every continuity point `x : ℝ` of `(P[|F]).bind κ`. -/
theorem tendstoStablyKernel_iff_forall_cond_cdf
    {X : ι → Ω → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure ℝ}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    TendstoStablyKernel X l κ mG P ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
        (∀ s : Set ℝ, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s)) ∧
        ∀ F : Set Ω, MeasurableSet[mG] F → P F ≠ 0 →
          ∀ x : ℝ, ((P[|F]).bind κ) {x} = 0 →
            Tendsto (fun i ↦ (P[|F]).real {ω | X i ω ≤ x}) l
              (𝓝 (((P[|F]).bind κ).real (Set.Iic x))) := by
  rw [tendstoStablyKernel_iff_forall_cond]
  refine ⟨fun ⟨hm, hX, hκp, hκm, hcond⟩ ↦ ⟨hm, hX, hκp, hκm, fun F hF hFP x hx ↦ ?_⟩,
    fun ⟨hm, hX, hκp, hκm, hcdf⟩ ↦ ⟨hm, hX, hκp, hκm, fun F hF hFP ↦ ?_⟩⟩
  · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    let hbind_prob : IsProbabilityMeasure ((P[|F]).bind κ) :=
      isProbabilityMeasure_bind
        ((@Measure.measurable_of_measurable_coe ℝ Ω _ mG κ hκm).mono hm le_rfl).aemeasurable
        (ae_of_all _ hκp)
    have hmap_cdf (i : ι) (y : ℝ) :
        cdf ((P[|F]).map (X i)) y = (P[|F]).real {ω | X i ω ≤ y} :=
      Measure.cdf_map (P[|F]) (X i) ((hX i).mono_ac cond_absolutelyContinuous) y
    have hlim_cdf (y : ℝ) : cdf ((P[|F]).bind κ) y = ((P[|F]).bind κ).real (Set.Iic y) :=
      cdf_eq_real _ _
    rw [← hlim_cdf x]
    have hcont : ContinuousAt (cdf ((P[|F]).bind κ)) x :=
      (Measure.continuousAt_cdf_iff ((P[|F]).bind κ) x).mpr hx
    exact (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
      (hcond F hF hFP) hcont).congr fun i ↦ by
        simp only [Measure.coe_toProbabilityMeasure, hmap_cdf]
  · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    let hbind_prob : IsProbabilityMeasure ((P[|F]).bind κ) :=
      isProbabilityMeasure_bind
        ((@Measure.measurable_of_measurable_coe ℝ Ω _ mG κ hκm).mono hm le_rfl).aemeasurable
        (ae_of_all _ hκp)
    have hmap_cdf (i : ι) (y : ℝ) :
        cdf ((P[|F]).map (X i)) y = (P[|F]).real {ω | X i ω ≤ y} :=
      Measure.cdf_map (P[|F]) (X i) ((hX i).mono_ac cond_absolutelyContinuous) y
    have hlim_cdf (y : ℝ) : cdf ((P[|F]).bind κ) y = ((P[|F]).bind κ).real (Set.Iic y) :=
      cdf_eq_real _ _
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    refine ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf.mpr fun x hx ↦ ?_
    have hsing : ((P[|F]).bind κ) {x} = 0 :=
      (Measure.continuousAt_cdf_iff ((P[|F]).bind κ) x).mp hx
    simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, hmap_cdf, hlim_cdf] using
      (hcdf F hF hFP x hsing).comp hu

end Characterizations

section CondCharFun

variable {ι Ω E : Type*}

/-- **Conditional characteristic-function characterization**: on a finite-dimensional real inner
product Borel space `E` along a countably generated filter `l`, `X i → κ` `mG`-stably if and only
if for every `F ∈ mG` with `P F ≠ 0` and every `u : E`, `charFun ((P[|F]).map (X i)) u`
converges to `charFun ((P[|F]).bind κ) u` along `l`. -/
theorem tendstoStablyKernel_iff_forall_cond_charFun
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [mE : MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    TendstoStablyKernel X l κ mG P ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
        (∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ ω s)) ∧
        ∀ F : Set Ω, MeasurableSet[mG] F → P F ≠ 0 → ∀ u : E,
          Tendsto (fun i ↦ charFun ((P[|F]).map (X i)) u) l
            (𝓝 (charFun ((P[|F]).bind κ) u)) := by
  rw [tendstoStablyKernel_iff_forall_cond]
  refine ⟨fun ⟨hm, hX, hκp, hκm, hcond⟩ ↦ ⟨hm, hX, hκp, hκm, fun F hF hFP u ↦ ?_⟩,
    fun ⟨hm, hX, hκp, hκm, hcf⟩ ↦ ⟨hm, hX, hκp, hκm, fun F hF hFP ↦ ?_⟩⟩
  · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    let _ : IsProbabilityMeasure ((P[|F]).bind κ) :=
      isProbabilityMeasure_bind
        ((@Measure.measurable_of_measurable_coe E Ω mE mG κ hκm).mono hm le_rfl).aemeasurable
        (ae_of_all _ hκp)
    have hcont : Tendsto (fun i ↦ ∫ x, BoundedContinuousFunction.innerProbChar u x
        ∂((P[|F]).map (X i))) l
        (𝓝 (∫ x, BoundedContinuousFunction.innerProbChar u x ∂((P[|F]).bind κ))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hcond F hF hFP)
        (BoundedContinuousFunction.innerProbChar u)
    simpa [charFun_eq_integral_innerProbChar] using hcont
  · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    let _ : IsProbabilityMeasure ((P[|F]).bind κ) :=
      isProbabilityMeasure_bind
        ((@Measure.measurable_of_measurable_coe E Ω mE mG κ hκm).mono hm le_rfl).aemeasurable
        (ae_of_all _ hκp)
    rw [tendsto_iff_seq_tendsto]
    intro s hs
    exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ (hcf F hF hFP u).comp hs

end CondCharFun

/-! ### 3. Continuous Mapping Theorem for Weak and Stable Convergence -/

section ContinuousMapping

variable {ι E E' : Type*} [mE : MeasurableSpace E] [mE' : MeasurableSpace E']

private theorem tendsto_map_of_ae_continuousAt_of_measurable
    [TopologicalSpace E] [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [TopologicalSpace E'] [OpensMeasurableSpace E']
    {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E}
    {g : E → E'} (hg_meas : Measurable g) (hg_cont : ∀ᵐ x ∂(μ : Measure E), ContinuousAt g x)
    (h : Tendsto μs l (𝓝 μ)) :
    Tendsto
      (fun i ↦ ((μs i : Measure E).map g).toProbabilityMeasure)
      l (𝓝 ((μ : Measure E).map g).toProbabilityMeasure) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
  have hmap (i : ι) :
      ((((μs i : Measure E).map g).toProbabilityMeasure : ProbabilityMeasure E') : Measure E') F =
        (μs i : Measure E) (g ⁻¹' F) := by
    simp [Measure.map_apply hg_meas hF.measurableSet]
  have hlim :
      ((((μ : Measure E).map g).toProbabilityMeasure : ProbabilityMeasure E') : Measure E') F =
        (μ : Measure E) (g ⁻¹' F) := by
    simp [Measure.map_apply hg_meas hF.measurableSet]
  rw [funext hmap, hlim]
  exact ProbabilityMeasure.limsup_measure_preimage_le_of_tendsto h hg_cont hF

/-- **Almost-everywhere continuous mapping theorem for $\mathcal{G}$-stable convergence**
(Häusler–Luschgy, Theorem 3.18): if `X i → κ` `mG`-stably along a countably generated filter `l`
and `g : E → E'` is measurable and `(P.bind κ)`-a.e. continuous, then `g ∘ X i → (fun ω ↦
(κ ω).map g)` `mG`-stably along `l`. -/
theorem TendstoStablyKernel.continuous_comp_of_ae_continuousAt
    {Ω : Type*}
    [TopologicalSpace E] [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [TopologicalSpace E'] [OpensMeasurableSpace E']
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E → E'} (hg_meas : Measurable g)
    (hg_cont : ∀ᵐ x ∂(P.bind κ), ContinuousAt g x)
    (h : TendstoStablyKernel X l κ mG P) :
    TendstoStablyKernel (fun i ω ↦ g (X i ω)) l (fun ω ↦ (κ ω).map g) mG P := by
  rw [tendstoStablyKernel_iff_forall_cond] at h ⊢
  obtain ⟨hm, hX, hκp, hκm, hcond⟩ := h
  have hκ_amb : Measurable κ :=
    (@Measure.measurable_of_measurable_coe E Ω mE mG κ hκm).mono hm le_rfl
  refine ⟨hm, fun i ↦ hg_meas.comp_aemeasurable (hX i), fun ω ↦ by
      let _ : IsProbabilityMeasure (κ ω) := hκp ω; infer_instance,
    fun s hs ↦ ?_, fun F hF hFP ↦ ?_⟩
  · have heq : (fun ω ↦ (κ ω).map g s) = fun ω ↦ κ ω (g ⁻¹' s) := by
      ext ω; rw [Measure.map_apply hg_meas hs]
    rw [heq]; exact hκm (g ⁻¹' s) (hg_meas hs)
  · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    have hcont_F : ∀ᵐ x ∂((P[|F]).bind κ), ContinuousAt g x := by
      have hac : (P[|F]).bind κ ≪ P.bind κ := Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ by
        have hm_coe : Measurable (fun a ↦ κ a s) := (Measure.measurable_coe hs).comp hκ_amb
        rw [Measure.bind_apply hs hκ_amb.aemeasurable, lintegral_eq_zero_iff hm_coe] at hPs ⊢
        exact cond_absolutelyContinuous.ae_le hPs
      exact hg_cont.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hac)
    have hmap_comp : ∀ i,
        @Measure.toProbabilityMeasure E' mE' ((P[|F]).map (fun ω ↦ g (X i ω))) inferInstance =
          (((P[|F]).map (X i)).map g).toProbabilityMeasure := fun i ↦
      ProbabilityMeasure.toMeasure_injective
        (AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
          ((hX i).mono_ac cond_absolutelyContinuous)).symm
    have hbind_comp :
        @Measure.toProbabilityMeasure E' mE' ((P[|F]).bind (fun ω ↦ (κ ω).map g)) (by
            exact isProbabilityMeasure_bind
              ((Measure.measurable_map g hg_meas).comp hκ_amb).aemeasurable
              (ae_of_all _ fun ω ↦ by
                let _ : IsProbabilityMeasure (κ ω) := hκp ω; infer_instance)) =
          @Measure.toProbabilityMeasure E' mE' (((P[|F]).bind κ).map g) (by
            let _ : IsProbabilityMeasure ((P[|F]).bind κ) :=
              isProbabilityMeasure_bind hκ_amb.aemeasurable (ae_of_all _ hκp)
            infer_instance) :=
      ProbabilityMeasure.toMeasure_injective
        (Measure.map_bind hκ_amb.aemeasurable hg_meas.aemeasurable).symm
    have ht := tendsto_map_of_ae_continuousAt_of_measurable hg_meas hcont_F
      (μ := @Measure.toProbabilityMeasure E mE ((P[|F]).bind κ)
        (isProbabilityMeasure_bind hκ_amb.aemeasurable (ae_of_all _ hκp)))
      (hcond F hF hFP)
    simp only [Measure.coe_toProbabilityMeasure] at ht
    simpa only [← hmap_comp, ← hbind_comp] using ht

/-- **Continuous mapping theorem for $\mathcal{G}$-stable convergence** when `g` is everywhere
continuous. -/
theorem TendstoStablyKernel.continuous_comp
    {Ω : Type*}
    [TopologicalSpace E] [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [TopologicalSpace E'] [BorelSpace E']
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {κ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E → E'} (hg : Continuous g) (h : TendstoStablyKernel X l κ mG P) :
    TendstoStablyKernel (fun i ω ↦ g (X i ω)) l (fun ω ↦ (κ ω).map g) mG P :=
  h.continuous_comp_of_ae_continuousAt hg.measurable (ae_of_all _ fun _ ↦ hg.continuousAt)

/-- **Almost-everywhere continuous mapping theorem for random-variable $\mathcal{G}$-stable
convergence** on `(Ω, P)`. -/
theorem TendstoStably.continuous_comp_of_ae_continuousAt
    {Ω : Type*}
    [TopologicalSpace E] [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [TopologicalSpace E'] [OpensMeasurableSpace E']
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {Z : Ω → E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E → E'} (hg_meas : Measurable g)
    (hg_cont : ∀ᵐ x ∂(P.map Z), ContinuousAt g x) (h : TendstoStably X l Z mG P) :
    TendstoStably (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) mG P := by
  rw [tendstoStably_iff_forall_cond] at h ⊢
  obtain ⟨hm, hX, hZ, hcond⟩ := h
  refine ⟨hm, fun i ↦ hg_meas.comp_aemeasurable (hX i), hg_meas.comp_aemeasurable hZ,
    fun F hF hFP ↦ ?_⟩
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  have hcont_F : ∀ᵐ x ∂((P[|F]).map Z), ContinuousAt g x := by
    have hac : (P[|F]).map Z ≪ P.map Z := Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ by
      rw [Measure.map_apply_of_aemeasurable hZ hs] at hPs
      rw [Measure.map_apply_of_aemeasurable (hZ.mono_ac cond_absolutelyContinuous) hs]
      exact cond_absolutelyContinuous hPs
    exact hg_cont.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hac)
  have hmapX : ∀ i,
      ((P[|F]).map (fun ω ↦ g (X i ω))).toProbabilityMeasure =
        (((P[|F]).map (X i)).map g).toProbabilityMeasure := fun i ↦
    ProbabilityMeasure.toMeasure_injective
      (AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
        ((hX i).mono_ac cond_absolutelyContinuous)).symm
  have hmapZ :
      ((P[|F]).map (fun ω ↦ g (Z ω))).toProbabilityMeasure =
        (((P[|F]).map Z).map g).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective
      (AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
        (hZ.mono_ac cond_absolutelyContinuous)).symm
  have ht := tendsto_map_of_ae_continuousAt_of_measurable hg_meas hcont_F
    (μ := ((P[|F]).map Z).toProbabilityMeasure) (hcond F hF hFP)
  simp only [Measure.coe_toProbabilityMeasure] at ht
  simpa only [← hmapX, ← hmapZ] using ht

/-- **Continuous mapping theorem for random-variable $\mathcal{G}$-stable convergence** when `g`
is everywhere continuous. -/
theorem TendstoStably.continuous_comp
    {Ω : Type*}
    [TopologicalSpace E] [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [TopologicalSpace E'] [BorelSpace E']
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {Z : Ω → E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E → E'} (hg : Continuous g) (h : TendstoStably X l Z mG P) :
    TendstoStably (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) mG P :=
  h.continuous_comp_of_ae_continuousAt hg.measurable (ae_of_all _ fun _ ↦ hg.continuousAt)

/-- Replacing the limit Markov kernel `κ₁` by an `mG`-measurable Markov kernel `κ₂` that agrees
`P`-almost everywhere preserves `TendstoStablyKernel`. -/
theorem TendstoStablyKernel.congr_kernel_ae
    {Ω : Type*} {X : ι → Ω → E} {l : Filter ι} {κ₁ κ₂ : Ω → Measure E}
    {mG : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace E]
    (h : TendstoStablyKernel X l κ₁ mG P) (hκ₂p : ∀ ω, IsProbabilityMeasure (κ₂ ω))
    (hκ₂m : ∀ s : Set E, MeasurableSet s → Measurable[mG] (fun ω ↦ κ₂ ω s))
    (hae : ∀ᵐ ω ∂P, κ₁ ω = κ₂ ω) :
    TendstoStablyKernel X l κ₂ mG P := by
  refine ⟨h.1, h.2.1, hκ₂p, hκ₂m, fun f hf g ↦ ?_⟩
  refine (h.2.2.2.2 f hf g).trans_eq (congrArg 𝓝 ?_)
  exact integral_congr_ae (hae.mono fun ω hω ↦ by simp [hω])

end ContinuousMapping

end MeasureTheory
