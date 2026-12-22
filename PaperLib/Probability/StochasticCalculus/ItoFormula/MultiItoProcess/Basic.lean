module

public import PaperLib.Probability.HypoellipticDiffusion.PowerSeriesIto
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.StochasticInterval

/-!
# Localized Multi-Brownian Itô Processes: Definition, Integral, and Closure Rules

This module develops localized multi-Brownian Itô integrals and localized multi-Brownian Itô
processes on canonical finite-dimensional product Wiener space `MultiWienerSpace κ` (`[Fintype κ]`):

1. **Multi-Brownian localized Itô integral** (`ProbabilityTheory.multiWienerLocalItoIntegral`):
   the finite sum $\sum_{k \in \kappa} \int_0^t b^{(k)}_s\,dW^{(k)}_s$ of coordinatewise
   localized Brownian Itô integrals (`IsFilteredPreBrownianReal.localItoIntegral`), together with
   its definitional API (`multiWienerLocalItoIntegral_def`,
   `multiWienerLocalItoIntegral_apply`), bridge to `multiItoIntegral`
   (`multiWienerLocalItoIntegral_eq_multiItoIntegral`), linearity, stopping-time consistency, and
   pathwise congruence.
2. **Localized multi-Brownian Itô processes** (`ProbabilityTheory.IsMultiLocalItoProcess`):
   strongly predictable, `multiWienerMeasure κ`-a.s. continuous processes satisfying
   $$X_t = X_0 + \int_0^t a_s\,ds + \sum_{k \in \kappa} \int_0^t b^{(k)}_s\,dW^{(k)}_s$$
   up to indistinguishability, with locally Lebesgue-integrable drift $a$ and locally
   Brownian-integrable diffusions $b^{(k)}$, closed under constants, coordinate Brownian motions,
   addition, scalar multiplication, subtraction, stopping times, and a.s. congruence, and importing
   every `IsBoundedMultiItoProcess` (`IsMultiLocalItoProcess.of_isBoundedMultiItoProcess`).
3. **Bounded-process expectation identity**
   (`ProbabilityTheory.IsMultiLocalItoProcess.expectation_eq_of_bdd`):
   if `X` is uniformly bounded on `[0, t]` almost surely and its pathwise drift norm integral is
   integrable, then $\mathbb{E}[X_t] = \mathbb{E}[X_0] + \mathbb{E}[\int_0^t a_s\,ds]$.

## Main declarations

* `ProbabilityTheory.multiWienerLocalItoIntegral`,
  `ProbabilityTheory.multiWienerLocalItoIntegral_def`,
  `ProbabilityTheory.multiWienerLocalItoIntegral_apply`,
  `ProbabilityTheory.multiWienerLocalItoIntegral_eq_multiItoIntegral`,
  `ProbabilityTheory.isStronglyPredictable_multiWienerLocalItoIntegral`,
  `ProbabilityTheory.ae_continuous_multiWienerLocalItoIntegral`,
  `ProbabilityTheory.stoppedProcess_multiWienerLocalItoIntegral_indist`,
  `ProbabilityTheory.multiWienerLocalItoIntegral_add_indist`,
  `ProbabilityTheory.multiWienerLocalItoIntegral_const_mul_indist`,
  `ProbabilityTheory.multiWienerLocalItoIntegral_sub_indist`,
  `ProbabilityTheory.multiWienerLocalItoIntegral_congr_indist`.
* `ProbabilityTheory.IsMultiLocalItoProcess`, `ProbabilityTheory.isMultiLocalItoProcess_iff`,
  `ProbabilityTheory.IsMultiLocalItoProcess.of_isBoundedMultiItoProcess`,
  `ProbabilityTheory.IsMultiLocalItoProcess.zero_ae_eq`,
  `ProbabilityTheory.IsMultiLocalItoProcess.const`,
  `ProbabilityTheory.IsMultiLocalItoProcess.of_multiWienerCoord`,
  `ProbabilityTheory.IsMultiLocalItoProcess.add`, `ProbabilityTheory.IsMultiLocalItoProcess.smul`,
  `ProbabilityTheory.IsMultiLocalItoProcess.sub`,
  `ProbabilityTheory.IsMultiLocalItoProcess.stoppedProcess`,
  `ProbabilityTheory.IsMultiLocalItoProcess.congr_ae`,
  `ProbabilityTheory.IsMultiLocalItoProcess.expectation_eq_of_bdd`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Predictability and stopping-time integral helpers -/

section PrivateHelpers

private lemma isStronglyPredictable_stoppedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (stoppedProcess X τ) := by
  classical
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then stoppedValue X τ ω else 0
  have hY : IsStronglyPredictable ℱ Y := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hgt : MeasurableSet {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
      have heq : {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)} =
          {(p : ℝ≥0 × Ω) | (p.1 : WithTop ℝ≥0) ≤ τ p.2}ᶜ := by
        ext ⟨t, ω⟩; exact (not_le (a := (t : WithTop ℝ≥0)) (b := τ ω)).symm
      rw [heq]; exact hτ.measurableSet_predictable_ge.compl
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hA : MeasurableSet
        {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} := by
      have hunion : {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} =
          ⋃ q : ℚ, Ioi ((q : ℝ).toNNReal) ×ˢ
            (stoppedValue X τ ⁻¹' S ∩ {ω | τ ω ≤ (((q : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0)}) := by
        ext ⟨t, ω⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, mem_inter_iff, mem_preimage]
        refine ⟨fun ⟨hlt, hm⟩ ↦ ?_,
          fun ⟨q, hqt, hm, hτq⟩ ↦ ⟨hτq.trans_lt (WithTop.coe_lt_coe.mpr hqt), hm⟩⟩
        cases hτw : τ ω with
        | top => exact absurd (hτw ▸ hlt) (not_lt_of_ge le_top)
        | coe u =>
          rw [hτw, WithTop.coe_lt_coe] at hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
          have hq0 : (0 : ℝ) ≤ q := u.coe_nonneg.trans hq1.le
          exact ⟨q, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq2, hm,
            by rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le⟩
      rw [hunion]
      exact MeasurableSet.iUnion fun q ↦ measurableSet_predictable_Ioi_prod
        (measurableSet_preimage_stoppedValue_inter hX.isStronglyProgressive hτ hS
          ((q : ℝ).toNNReal))
    have hpre : Function.uncurry Y ⁻¹' S =
        {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} ∪
          if (0 : ℝ) ∈ S then {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)}ᶜ else ∅ := by
      ext ⟨t, ω⟩; simp only [mem_preimage, Function.uncurry, Y, mem_union, mem_ofPred_eq]
      by_cases hlt : τ ω < (t : WithTop ℝ≥0) <;> by_cases h0 : (0 : ℝ) ∈ S
      · rw [ite_eq_left hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_left hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
      · rw [ite_eq_right hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_right hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
    rw [hpre]; refine hA.union ?_; split_ifs; exacts [hgt.compl, MeasurableSet.empty]
  have hsum : stoppedProcess X τ =
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then X t ω else 0) + Y := by
    ext t ω; simp only [Pi.add_apply, Y]; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle, ite_eq_left hle, ite_eq_right (not_lt_of_ge hle), add_zero]
    · have hlt := lt_of_not_ge hle
      rw [ite_eq_right hle, ite_eq_left hlt, zero_add, stoppedProcess_eq_of_ge hlt.le]; rfl
  rw [hsum]; exact (hX.ite_le hτ).add hY

private lemma integral_Ioc_ite_le_eq_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) ∂nnvolume) =
      stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, f s ω' ∂nnvolume) τ t ω := by
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
      ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hle)
  · have hlt := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hle
    | coe u =>
      have hut : u ≤ t := WithTop.coe_le_coe.mp (hτ ▸ hlt.le)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with s
      by_cases hs : s ∈ Ioc 0 u
      · rw [indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, hs.2.trans hut⟩), indicator_of_mem hs,
          ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
      · rw [indicator_of_notMem hs]; by_cases hst : s ∈ Ioc 0 t
        · rw [indicator_of_mem hst, ite_eq_right fun h ↦ hs ⟨hst.1, WithTop.coe_le_coe.mp h⟩]
        · rw [indicator_of_notMem hst]

private lemma integrableOn_ite_le {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {T : ℝ≥0} {ω : Ω} (hf : IntegrableOn (fun s ↦ f s ω) (Ioc 0 T) nnvolume) :
    IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0)
      (Ioc 0 T) nnvolume := by
  cases hτ : τ ω with
  | top => simpa only [le_top, ↓reduceIte] using hf
  | coe u =>
    rw [show (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then f s ω else 0) =
        (Iic u).indicator (fun s ↦ f s ω) by
      ext s; simp only [WithTop.coe_le_coe, indicator_apply, mem_Iic]]
    exact hf.indicator measurableSet_Iic

private lemma ite_le_inf {Ω : Type*}
    [DecidableRel ((· ≤ ·) : WithTop ℝ≥0 → WithTop ℝ≥0 → Prop)]
    (H : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
  ext t ω; change (if (t : WithTop ℝ≥0) ≤ σ ω ⊓ τ ω then H t ω else 0) = _
  by_cases h1 : (t : WithTop ℝ≥0) ≤ σ ω <;> by_cases h2 : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left (le_inf h1 h2), ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_right h2]

end PrivateHelpers

namespace ProbabilityTheory

/-! ### 2. Multi-Brownian localized Itô integral -/

section MultiLocalItoIntegral

variable {κ : Type*} [Fintype κ]

/-- Multi-Brownian localized Itô integral
$\sum_{k \in \kappa} \int_0^t b^{(k)}_s\,dW^{(k)}_s$ on `MultiWienerSpace κ`. -/
def multiWienerLocalItoIntegral (b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
  ∑ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (b k) t ω

/-- Definitional characterization of `ProbabilityTheory.multiWienerLocalItoIntegral`. -/
theorem multiWienerLocalItoIntegral_def (b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) :
    multiWienerLocalItoIntegral b = fun t ω ↦
      ∑ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (b k) t ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multiWienerLocalItoIntegral`. -/
@[simp, grind =]
theorem multiWienerLocalItoIntegral_apply (b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiWienerLocalItoIntegral b t ω =
      ∑ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (b k) t ω := rfl

/-- When each coordinate diffusion is `BrownianIntegrable`, `multiWienerLocalItoIntegral` is
`multiWienerMeasure κ`-indistinguishable from `multiItoIntegral`. -/
theorem multiWienerLocalItoIntegral_eq_multiItoIntegral
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    multiWienerLocalItoIntegral b ≡ᵐ[multiWienerMeasure κ] multiItoIntegral b := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_eq_itoIntegral_indist
      (.of_forall (continuous_multiWienerCoord k)) (hb k)] with ω hω t
  simp only [multiWienerLocalItoIntegral_apply, multiItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- Strong predictability of `multiWienerLocalItoIntegral b`. -/
theorem isStronglyPredictable_multiWienerLocalItoIntegral
    (b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) :
    IsStronglyPredictable (multiWienerFiltration κ) (multiWienerLocalItoIntegral b) := by
  change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
  rw [show Function.uncurry (multiWienerLocalItoIntegral b) = ∑ k : κ, Function.uncurry
      ((isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (b k)) by ext ⟨t, ω⟩; simp]
  exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).isStronglyPredictable_localItoIntegral (b k)

/-- Almost-sure sample-path continuity of `multiWienerLocalItoIntegral b` when every coordinate
integrand is `LocallyBrownianIntegrable`. -/
theorem ae_continuous_multiWienerLocalItoIntegral
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ multiWienerLocalItoIntegral b t ω) := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).ae_continuous_localItoIntegral
      (.of_forall (continuous_multiWienerCoord k)) (hb k)] with ω hω
  exact continuous_finsetSum Finset.univ fun k _ ↦ hω k

/-- Stopping-time consistency of `multiWienerLocalItoIntegral`. -/
theorem stoppedProcess_multiWienerLocalItoIntegral_indist
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k))
    {τ : MultiWienerSpace κ → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration κ) τ) :
    stoppedProcess (multiWienerLocalItoIntegral b) τ ≡ᵐ[multiWienerMeasure κ]
      multiWienerLocalItoIntegral (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b k t ω else 0) := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).stoppedProcess_localItoIntegral_indist
      (.of_forall (continuous_multiWienerCoord k)) (hb k) hτ] with ω hω t
  simp only [stoppedProcess, multiWienerLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- Additivity of `multiWienerLocalItoIntegral` up to indistinguishability. -/
theorem multiWienerLocalItoIntegral_add_indist
    {b₁ b₂ : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb₁ : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b₁ k))
    (hb₂ : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b₂ k)) :
    multiWienerLocalItoIntegral (fun k t ω ↦ b₁ k t ω + b₂ k t ω) ≡ᵐ[multiWienerMeasure κ]
      multiWienerLocalItoIntegral b₁ + multiWienerLocalItoIntegral b₂ := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_add_indist
      (.of_forall (continuous_multiWienerCoord k)) (hb₁ k) (hb₂ k)] with ω hω t
  simp only [Pi.add_apply, multiWienerLocalItoIntegral_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- Scalar homogeneity of `multiWienerLocalItoIntegral` up to indistinguishability. -/
theorem multiWienerLocalItoIntegral_const_mul_indist (c : ℝ)
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    multiWienerLocalItoIntegral (fun k t ω ↦ c * b k t ω) ≡ᵐ[multiWienerMeasure κ]
      fun t ω ↦ c * multiWienerLocalItoIntegral b t ω := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_const_mul_indist
      (.of_forall (continuous_multiWienerCoord k)) c (hb k)] with ω hω t
  simp only [multiWienerLocalItoIntegral_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- Subtraction linearity of `multiWienerLocalItoIntegral` up to indistinguishability. -/
theorem multiWienerLocalItoIntegral_sub_indist
    {b₁ b₂ : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb₁ : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b₁ k))
    (hb₂ : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b₂ k)) :
    multiWienerLocalItoIntegral (fun k t ω ↦ b₁ k t ω - b₂ k t ω) ≡ᵐ[multiWienerMeasure κ]
      multiWienerLocalItoIntegral b₁ - multiWienerLocalItoIntegral b₂ := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_sub_indist
      (.of_forall (continuous_multiWienerCoord k)) (hb₁ k) (hb₂ k)] with ω hω t
  simp only [Pi.sub_apply, multiWienerLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- Almost-everywhere congruence of `multiWienerLocalItoIntegral`. -/
theorem multiWienerLocalItoIntegral_congr_indist
    {b b' : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k))
    (hb'_pred : ∀ k : κ, IsStronglyPredictable (multiWienerFiltration κ) (b' k))
    (heq : ∀ k : κ, ∀ T : ℝ≥0, ∀ᵐ ω ∂(multiWienerMeasure κ),
      ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), b k s ω = b' k s ω) :
    multiWienerLocalItoIntegral b ≡ᵐ[multiWienerMeasure κ] multiWienerLocalItoIntegral b' := by
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_congr_indist
      (.of_forall (continuous_multiWienerCoord k)) (hb k) (hb'_pred k) (heq k)] with ω hω t
  simp only [multiWienerLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

end MultiLocalItoIntegral

/-! ### 3. Localized multi-Brownian Itô processes (`IsMultiLocalItoProcess`) -/

section IsMultiLocalItoProcessDef

variable {κ : Type*} [Fintype κ]

/-- **Localized multi-Brownian Itô process** on `MultiWienerSpace κ`: a strongly predictable,
`multiWienerMeasure κ`-a.s. continuous process `X` with initial value `X₀`, strongly predictable
locally Lebesgue-integrable drift `a`, and locally Brownian-integrable diffusions `b k`,
satisfying
$$X_t = X_0 + \int_0^t a_s\,ds + \sum_{k \in \kappa} \int_0^t b^{(k)}_s\,dW^{(k)}_s$$
up to `multiWienerMeasure κ`-indistinguishability. -/
structure IsMultiLocalItoProcess
    (X : ℝ≥0 → MultiWienerSpace κ → ℝ) (X₀ : MultiWienerSpace κ → ℝ)
    (a : ℝ≥0 → MultiWienerSpace κ → ℝ) (b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) : Prop where
  isStronglyPredictable_X : IsStronglyPredictable (multiWienerFiltration κ) X
  ae_continuous_X : ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ X t ω)
  isStronglyPredictable_drift : IsStronglyPredictable (multiWienerFiltration κ) a
  ae_integrableOn_drift :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) nnvolume
  locallyBrownianIntegrable_diff :
    ∀ k : κ, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)
  eq_indist : X ≡ᵐ[multiWienerMeasure κ] fun t ω ↦
    X₀ ω + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + multiWienerLocalItoIntegral b t ω

/-- Definitional `↔` characterization of `ProbabilityTheory.IsMultiLocalItoProcess`. -/
@[simp, grind =]
theorem isMultiLocalItoProcess_iff
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} :
    IsMultiLocalItoProcess X X₀ a b ↔
      IsStronglyPredictable (multiWienerFiltration κ) X ∧
      (∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ X t ω)) ∧
      IsStronglyPredictable (multiWienerFiltration κ) a ∧
      (∀ᵐ ω ∂(multiWienerMeasure κ),
        ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) nnvolume) ∧
      (∀ k : κ, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) ∧
      X ≡ᵐ[multiWienerMeasure κ] fun t ω ↦
        X₀ ω + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + multiWienerLocalItoIntegral b t ω :=
  ⟨fun h ↦ ⟨h.isStronglyPredictable_X, h.ae_continuous_X, h.isStronglyPredictable_drift,
      h.ae_integrableOn_drift, h.locallyBrownianIntegrable_diff, h.eq_indist⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every `IsBoundedMultiItoProcess` is an `IsMultiLocalItoProcess`. -/
theorem IsMultiLocalItoProcess.of_isBoundedMultiItoProcess
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) :
    IsMultiLocalItoProcess X X₀ a b := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  have ha_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) nnvolume :=
    (ae_integrableOn_and_continuous_integral_Ioc
      (brownianIntegrable_of_local_bound hX.isStronglyPredictable_drift hX.local_bound_drift)).mono
      fun _ h ↦ h.1
  have hb_loc (k : κ) : LocallyBrownianIntegrable ℱ P (b k) :=
    (hX.brownianIntegrable_diff k).locallyBrownianIntegrable
  refine ⟨hX.isStronglyPredictable_X, hX.ae_continuous_X, hX.isStronglyPredictable_drift,
    ha_int, hb_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hX.ae_continuous_X (by
    filter_upwards [ha_int, ae_continuous_multiWienerLocalItoIntegral hb_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro t
  filter_upwards [hX.ae_eq t,
    (multiWienerLocalItoIntegral_eq_multiItoIntegral hX.brownianIntegrable_diff).ae_eq_eval t]
    with ω h1 h2
  rw [h1, h2]

/-- At time `0`, a localized multi-Brownian Itô process agrees a.s. with its initial value. -/
theorem IsMultiLocalItoProcess.zero_ae_eq
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    X 0 =ᵐ[multiWienerMeasure κ] X₀ := by
  filter_upwards [hX.eq_indist.ae_eq_eval 0, ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_zero_time_ae_eq
      (.of_forall (continuous_multiWienerCoord k)) (hX.locallyBrownianIntegrable_diff k)]
    with ω h1 h2
  have hmi : multiWienerLocalItoIntegral b 0 ω = 0 := by
    simp only [multiWienerLocalItoIntegral_apply]; exact Finset.sum_eq_zero fun k _ ↦ h2 k
  rw [hmi] at h1; simpa using h1

/-- Any `multiWienerFiltration κ 0`-measurable time-constant process is an `IsMultiLocalItoProcess`
with zero drift and zero diffusion. -/
theorem IsMultiLocalItoProcess.const {ξ : MultiWienerSpace κ → ℝ}
    (hξ : StronglyMeasurable[multiWienerFiltration κ 0] ξ) :
    IsMultiLocalItoProcess (κ := κ) (fun _ ω ↦ ξ ω) ξ (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  let P := multiWienerMeasure κ
  refine ⟨((locallyBrownianIntegrable_const_iff (P := P)).mpr hξ).isStronglyPredictable,
    .of_forall fun _ ↦ continuous_const, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [ae_all_iff.mpr fun k : κ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_zero_indist
      (.of_forall (continuous_multiWienerCoord k))] with ω hω t
  rw [show multiWienerLocalItoIntegral (fun (_ : κ) _ _ ↦ (0 : ℝ)) t ω = 0 from
    Finset.sum_eq_zero fun k _ ↦ hω k t]; simp

/-- Each coordinate Brownian motion `multiWienerCoord k` is an `IsMultiLocalItoProcess` with
initial value `0`, drift `0`, and diffusion `j ↦ if j = k then 1 else 0`. -/
theorem IsMultiLocalItoProcess.of_multiWienerCoord (k : κ) :
    IsMultiLocalItoProcess (multiWienerCoord k) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun j _ _ ↦ by classical exact if j = k then 1 else 0) := by
  classical
  let P := multiWienerMeasure κ
  let hW (j : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) j
  have hc (j : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord j t ω) :=
    .of_forall (continuous_multiWienerCoord j)
  refine ⟨(adapted_multiWienerCoord k).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord k),
    hc k, stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [(hW k).localItoIntegral_one_indist (hc k),
    ae_all_iff.mpr fun j ↦ (hW j).localItoIntegral_zero_indist (hc j)] with ω hk hj t
  simp only [zero_add, integral_zero, add_zero, multiWienerLocalItoIntegral_apply]
  rw [Finset.sum_eq_single k (fun j _ hne ↦ by
    rw [show (fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ if j = k then (1 : ℝ) else 0) = 0 from
      funext₂ fun _ _ ↦ ite_eq_right hne]
    exact hj j t) (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
  rw [show (fun (_ : ℝ≥0) (_ : MultiWienerSpace κ) ↦ if k = k then (1 : ℝ) else 0) = 1 from
    funext₂ fun _ _ ↦ ite_eq_left rfl]
  exact (hk t).symm

/-- Addition of two localized multi-Brownian Itô processes. -/
theorem IsMultiLocalItoProcess.add
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ} {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (hY : IsMultiLocalItoProcess Y Y₀ c d) :
    IsMultiLocalItoProcess (X + Y) (X₀ + Y₀) (a + c) (fun k t ω ↦ b k t ω + d k t ω) := by
  refine ⟨hX.isStronglyPredictable_X.add hY.isStronglyPredictable_X, ?_,
    hX.isStronglyPredictable_drift.add hY.isStronglyPredictable_drift, ?_,
    fun k ↦ (hX.locallyBrownianIntegrable_diff k).add (hY.locallyBrownianIntegrable_diff k), ?_⟩
  · filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with _ cx cy; exact cx.add cy
  · filter_upwards [hX.ae_integrableOn_drift, hY.ae_integrableOn_drift] with _ ia ic T
    exact (ia T).add (ic T)
  · filter_upwards [hX.eq_indist, hY.eq_indist, hX.ae_integrableOn_drift,
      hY.ae_integrableOn_drift, multiWienerLocalItoIntegral_add_indist
        hX.locallyBrownianIntegrable_diff hY.locallyBrownianIntegrable_diff]
      with ω ex ey ia ic hadd t
    simp only [Pi.add_apply] at ex ey hadd ⊢
    rw [ex t, ey t, integral_add (ia t) (ic t), hadd t]; ring

/-- Scalar multiplication of a localized multi-Brownian Itô process. -/
theorem IsMultiLocalItoProcess.smul (c : ℝ)
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ c * X t ω) (fun ω ↦ c * X₀ ω)
      (fun t ω ↦ c * a t ω) (fun k t ω ↦ c * b k t ω) := by
  refine ⟨hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.isStronglyPredictable_drift.const_mul c,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    fun k ↦ (hX.locallyBrownianIntegrable_diff k).const_mul c, ?_⟩
  filter_upwards [hX.eq_indist,
    multiWienerLocalItoIntegral_const_mul_indist c hX.locallyBrownianIntegrable_diff]
    with ω ex hmul t
  rw [ex t, integral_const_mul, hmul t]; ring

/-- Subtraction of two localized multi-Brownian Itô processes. -/
theorem IsMultiLocalItoProcess.sub
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ} {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (hY : IsMultiLocalItoProcess Y Y₀ c d) :
    IsMultiLocalItoProcess (X - Y) (X₀ - Y₀) (a - c) (fun k t ω ↦ b k t ω - d k t ω) := by
  have hneg : IsMultiLocalItoProcess (-Y) (-Y₀) (-c) (fun k t ω ↦ -(d k t ω)) := by
    have hsm := hY.smul (-1)
    rwa [show (fun t ω ↦ (-1 : ℝ) * Y t ω) = -Y by ext; simp,
      show (fun ω ↦ (-1 : ℝ) * Y₀ ω) = -Y₀ by ext; simp,
      show (fun t ω ↦ (-1 : ℝ) * c t ω) = -c by ext; simp,
      show (fun k t ω ↦ (-1 : ℝ) * d k t ω) = fun k t ω ↦ -(d k t ω) by ext; simp] at hsm
  simpa only [sub_eq_add_neg] using hX.add hneg

/-- Stopping a localized multi-Brownian Itô process at any `multiWienerFiltration κ`-stopping time
`τ` yields a localized multi-Brownian Itô process with drift and diffusions cut off after `τ`. -/
theorem IsMultiLocalItoProcess.stoppedProcess
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    {τ : MultiWienerSpace κ → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration κ) τ) :
    IsMultiLocalItoProcess (MeasureTheory.stoppedProcess X τ) X₀
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then a t ω else 0)
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b k t ω else 0) := by
  refine ⟨isStronglyPredictable_stoppedProcess hX.isStronglyPredictable_X hτ,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_stoppedProcess hc τ,
    hX.isStronglyPredictable_drift.ite_le hτ,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ integrableOn_ite_le (hi T),
    fun k ↦ (hX.locallyBrownianIntegrable_diff k).ite_le hτ, ?_⟩
  filter_upwards [hX.eq_indist,
    stoppedProcess_multiWienerLocalItoIntegral_indist hX.locallyBrownianIntegrable_diff hτ]
    with ω hω hstop t
  rw [integral_Ioc_ite_le_eq_stoppedProcess, ← hstop t]
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · simp only [stoppedProcess_eq_of_le hle]; exact hω t
  · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact hω (τ ω).untopA

/-- Congruence of `IsMultiLocalItoProcess` under a.s. equality of process, initial value, drift,
and diffusions. -/
theorem IsMultiLocalItoProcess.congr_ae
    {X X' : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ X₀' : MultiWienerSpace κ → ℝ}
    {a a' : ℝ≥0 → MultiWienerSpace κ → ℝ} {b b' : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    (hX'_pred : IsStronglyPredictable (multiWienerFiltration κ) X')
    (ha'_pred : IsStronglyPredictable (multiWienerFiltration κ) a')
    (hb'_pred : ∀ k : κ, IsStronglyPredictable (multiWienerFiltration κ) (b' k))
    (hXX' : X ≡ᵐ[multiWienerMeasure κ] X')
    (hX₀ : X₀ =ᵐ[multiWienerMeasure κ] X₀')
    (haa' : ∀ T : ℝ≥0, ∀ᵐ ω ∂(multiWienerMeasure κ),
      ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), a s ω = a' s ω)
    (hbb' : ∀ k : κ, ∀ T : ℝ≥0, ∀ᵐ ω ∂(multiWienerMeasure κ),
      ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), b k s ω = b' k s ω) :
    IsMultiLocalItoProcess X' X₀' a' b' := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  have hX'_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X' t ω) := by
    filter_upwards [hX.ae_continuous_X, hXX'] with _ hc hω; exact hc.congr fun t ↦ hω t
  have ha'_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a' s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hX.ae_integrableOn_drift, ae_all_iff.mpr fun n : ℕ ↦ haa' n] with ω hi heq T
    obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
    have hTn : T ≤ (n : ℝ≥0) := by exact_mod_cast hn
    exact (hi T).congr_fun_ae
      ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hTn) (heq n)).mono fun _ h ↦ h)
  have hb'_loc (k : κ) : LocallyBrownianIntegrable ℱ P (b' k) :=
    locallyBrownianIntegrable_iff_nat.mpr ⟨hb'_pred k, fun n ↦ by
      filter_upwards [(hX.locallyBrownianIntegrable_diff k).ae_memLp, hbb' k n] with ω hm heq
      have hm' := hm n
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm'
      rw [← NNReal.coe_zero, ← NNReal.coe_natCast n, Measure.comap_coe_nnreal_restrict_Ioc,
        ← nnvolume_def]
      exact hm'.ae_eq heq⟩
  refine ⟨hX'_pred, hX'_cont, ha'_pred, ha'_int, hb'_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hX'_cont (by
    filter_upwards [ha'_int, ae_continuous_multiWienerLocalItoIntegral hb'_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro t
  filter_upwards [hXX'.ae_eq_eval t, hX.eq_indist.ae_eq_eval t, hX₀, haa' t,
    (multiWienerLocalItoIntegral_congr_indist
      hX.locallyBrownianIntegrable_diff hb'_pred hbb').ae_eq_eval t] with
    ω hX_eq hrep h0 heq_a hmi
  rw [← hX_eq, hrep, h0, integral_congr_ae heq_a, hmi]

private lemma exists_joint_localizing_bi
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence (multiWienerFiltration κ) σ (multiWienerMeasure κ) ∧
      ∀ n : ℕ, ∀ k : κ, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) := by
  classical
  let ℱ := multiWienerFiltration κ; let P := multiWienerMeasure κ
  have hex : ∀ s : Finset κ, ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧
      ∀ n : ℕ, ∀ k ∈ s, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun _ _ hk ↦ absurd hk (by simp)⟩
    | insert j s' _ ih =>
      obtain ⟨σ', hσ'_loc, hσ'_bi⟩ := ih
      obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := (hb j).exists_isLocalizingSequence_brownianIntegrable
      refine ⟨min τ σ', hτ_loc.min hσ'_loc, fun n k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · change BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
        rw [ite_le_inf (b k) (τ n) (σ' n)]; exact (hτ_bi n).ite_le (hσ'_loc.isStoppingTime n)
      · change BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
        rw [inf_comm, ite_le_inf (b k) (σ' n) (τ n)]
        exact (hσ'_bi n k hks).ite_le (hτ_loc.isStoppingTime n)
  obtain ⟨σ, hσ_loc, hσ_bi⟩ := hex Finset.univ
  exact ⟨σ, hσ_loc, fun n k ↦ hσ_bi n k (Finset.mem_univ k)⟩

/-- **Bounded-process expectation identity**: if `X` is an `IsMultiLocalItoProcess` that is
uniformly bounded on `[0, t]` almost surely and its pathwise drift norm integral
`ω ↦ ∫ s in Ioc 0 t, |a s ω| ∂nnvolume` is `multiWienerMeasure κ`-integrable, then
$$\mathbb{E}[X_t] = \mathbb{E}[X_0] + \mathbb{E}\!\left[\int_0^t a_s\,ds\right].$$ -/
theorem IsMultiLocalItoProcess.expectation_eq_of_bdd
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (t : ℝ≥0) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s ≤ t, |X s ω| ≤ M)
    (ha_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |a s ω| ∂nnvolume) (multiWienerMeasure κ)) :
    ∫ ω, X t ω ∂(multiWienerMeasure κ) =
      (∫ ω, X₀ ω ∂(multiWienerMeasure κ)) +
      ∫ ω, (∫ s in Ioc 0 t, a s ω ∂nnvolume) ∂(multiWienerMeasure κ) := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨σ, hσ_loc, hσ_bi⟩ := exists_joint_localizing_bi hX.locallyBrownianIntegrable_diff
  have hX0_int : Integrable X₀ P :=
    ((integrable_const (max 0 M)).mono'
      ((hX.isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
      (by filter_upwards [hX_bdd] with ω hbd
          rw [Real.norm_eq_abs]; exact (hbd 0 zero_le).trans (le_max_right 0 M))).congr
      hX.zero_ae_eq
  let an (n : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ σ n ω then a s ω else 0
  let bn (n : ℕ) (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ σ n ω then b k s ω else 0
  have hstop_bdd (n : ℕ) : ∀ᵐ ω ∂P, |MeasureTheory.stoppedProcess X (σ n) t ω| ≤ max 0 M := by
    filter_upwards [hX_bdd] with ω hbd
    by_cases hle : (t : WithTop ℝ≥0) ≤ σ n ω
    · rw [stoppedProcess_eq_of_le hle]; exact (hbd t le_rfl).trans (le_max_right 0 M)
    · cases hσw : σ n ω with
      | top => exact absurd (hσw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
          show (σ n ω).untopA = u by rw [hσw]; rfl]
        exact (hbd u (WithTop.coe_le_coe.mp (hσw ▸ (lt_of_not_ge hle).le))).trans
          (le_max_right 0 M)
  have hstop_int (n : ℕ) : Integrable (MeasureTheory.stoppedProcess X (σ n) t) P :=
    (integrable_const (max 0 M)).mono'
      (((isStronglyPredictable_stoppedProcess hX.isStronglyPredictable_X
        (hσ_loc.isStoppingTime n)).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      ((hstop_bdd n).mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have han_dom (n : ℕ) : ∀ᵐ ω ∂P,
      ‖∫ s in Ioc 0 t, an n s ω ∂nnvolume‖ ≤ ∫ s in Ioc 0 t, |a s ω| ∂nnvolume := by
    filter_upwards [hX.ae_integrableOn_drift] with ω hi
    rw [Real.norm_eq_abs]
    calc |∫ s in Ioc 0 t, an n s ω ∂nnvolume|
        ≤ ∫ s in Ioc 0 t, |an n s ω| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ an n s ω)
      _ ≤ ∫ s in Ioc 0 t, |a s ω| ∂nnvolume :=
          integral_mono
            ((integrableOn_ite_le (hi t)).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
            ((hi t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)) fun s ↦ by
              dsimp only [an]
              by_cases hle : (s : WithTop ℝ≥0) ≤ σ n ω
              · rw [ite_eq_left hle]
              · rw [ite_eq_right hle, abs_zero]; exact abs_nonneg _
  have han_int (n : ℕ) : Integrable (fun ω ↦ ∫ s in Ioc 0 t, an n s ω ∂nnvolume) P :=
    ha_int.mono'
      (((isStronglyPredictable_integral_Ioc (hX.isStronglyPredictable_drift.ite_le
        (hσ_loc.isStoppingTime n))).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (han_dom n)
  have hstep_n (n : ℕ) : ∫ ω, MeasureTheory.stoppedProcess X (σ n) t ω ∂P =
      (∫ ω, X₀ ω ∂P) + ∫ ω, (∫ s in Ioc 0 t, an n s ω ∂nnvolume) ∂P := by
    have hXn := hX.stoppedProcess (hσ_loc.isStoppingTime n)
    have hmi_int : Integrable (multiItoIntegral (bn n) t) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hW k).memLp_itoIntegral (hcW k) (hσ_bi n k) t).integrable one_le_two
    have hmi_zero : ∫ ω, multiItoIntegral (bn n) t ω ∂P = 0 := by
      simp only [multiItoIntegral_apply]
      rw [integral_finsetSum Finset.univ fun k _ ↦
        ((hW k).memLp_itoIntegral (hcW k) (hσ_bi n k) t).integrable one_le_two]
      exact Finset.sum_eq_zero fun k _ ↦ (hW k).integral_itoIntegral_eq_zero (hcW k) (hσ_bi n k) t
    have hae_rep : MeasureTheory.stoppedProcess X (σ n) t =ᵐ[P] fun ω ↦
        X₀ ω + (∫ s in Ioc 0 t, an n s ω ∂nnvolume) + multiItoIntegral (bn n) t ω := by
      filter_upwards [hXn.eq_indist.ae_eq_eval t,
        (multiWienerLocalItoIntegral_eq_multiItoIntegral (hσ_bi n)).ae_eq_eval t] with ω h1 h2
      dsimp only [an, bn]; rw [h1, h2]
    have hsum_int : Integrable (fun ω ↦ X₀ ω + ∫ s in Ioc 0 t, an n s ω ∂nnvolume) P :=
      hX0_int.add (han_int n)
    rw [integral_congr_ae hae_rep, integral_add hsum_int hmi_int,
      integral_add hX0_int (han_int n), hmi_zero, add_zero]
  exact tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun _ ↦ max 0 M)
      (fun n ↦ (hstop_int n).aestronglyMeasurable) (integrable_const (max 0 M))
      (fun n ↦ (hstop_bdd n).mono fun _ h ↦ by rwa [Real.norm_eq_abs])
      (hσ_loc.tendsto_top.mono fun _ htop ↦ tendsto_const_nhds.congr'
        ((htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).mono fun _ hn ↦
          (stoppedProcess_eq_of_le hn.le).symm)))
    ((tendsto_const_nhds.add (tendsto_integral_of_dominated_convergence
      (fun ω ↦ ∫ s in Ioc 0 t, |a s ω| ∂nnvolume)
      (fun n ↦ (han_int n).aestronglyMeasurable) ha_int han_dom
      (hσ_loc.tendsto_top.mono fun _ htop ↦ tendsto_const_nhds.congr'
        ((htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).mono fun _ hn ↦
          (setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
            ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hn.le)).symm)))).congr
      fun n ↦ (hstep_n n).symm)

end IsMultiLocalItoProcessDef

end ProbabilityTheory

end
end
