module

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.ProductIto
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.ContinuousSupermartingale
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Process.StochasticInterval

/-!
# General Filtered Multi-Brownian Itô Processes: Definition, Closure, and Supermartingales

This module develops continuous localized multi-Brownian Itô processes
(`ProbabilityTheory.IsFilteredMultiItoProcess`) on an arbitrary filtered probability space
`(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})` driven by a finite family of
mutually independent continuous filtered Brownian motions `B : ι → ℝ≥0 → Ω → ℝ`
(`ProbabilityTheory.IsFilteredIndepPreBrownian`):

1. **Localized multi-Brownian Itô integral zero lemma**:
   `multiLocalItoIntegral_zero_indist` (complementing additivity, subtraction, and congruence
   from `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.ProductIto`).
2. **Predicate `IsFilteredMultiItoProcess` and closure rules**:
   definitional API (`isFilteredMultiItoProcess_iff`), `stronglyAdapted_X`, `zero_ae_eq`, `const`,
   `of_brownian`, `of_hasDerivAt`, `add`, `smul`, `sub`, `stoppedProcess`,
   `stoppedProcess_const`, and `congr_ae`.
3. **Supermartingale bridge and expectation identities**:
   `supermartingale_of_drift_nonpos` (combining `locally_martingale_multiLocalItoIntegral`,
   `Locally.martingale_add_initial`, and `supermartingale_of_locally_martingale_sub_mono`),
   `integral_le_initial_of_drift_nonpos`, `integrable_of_brownianIntegrable`,
   `setIntegral_sub_eq_of_brownianIntegrable`, and `expectation_eq_of_brownianIntegrable`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.multiLocalItoIntegral_zero_indist`.
* `ProbabilityTheory.IsFilteredMultiItoProcess`,
  `ProbabilityTheory.isFilteredMultiItoProcess_iff`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.stronglyAdapted_X`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.zero_ae_eq`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.const`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.of_brownian`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.of_hasDerivAt`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.add`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.smul`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.sub`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.stoppedProcess`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.stoppedProcess_const`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.congr_ae`.
* `ProbabilityTheory.IsFilteredMultiItoProcess.supermartingale_of_drift_nonpos`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.integral_le_initial_of_drift_nonpos`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.integrable_of_brownianIntegrable`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.setIntegral_sub_eq_of_brownianIntegrable`,
  `ProbabilityTheory.IsFilteredMultiItoProcess.expectation_eq_of_brownianIntegrable`.

## References

* Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin Chen, *Concentration of Stochastic System
  Trajectories with Time-varying Contraction Conditions*, arXiv:2604.01403 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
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
        ext ⟨t, ω⟩
        exact (not_le (a := (t : WithTop ℝ≥0)) (b := τ ω)).symm
      rw [heq]
      exact hτ.measurableSet_predictable_ge.compl
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hA : MeasurableSet
        {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} := by
      have hunion : {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} =
          ⋃ q : ℚ, Ioi ((q : ℝ).toNNReal) ×ˢ
            (stoppedValue X τ ⁻¹' S ∩
              {ω | τ ω ≤ (((q : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0)}) := by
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
      ext ⟨t, ω⟩
      simp only [mem_preimage, Function.uncurry, Y, mem_union, mem_ofPred_eq]
      by_cases hlt : τ ω < (t : WithTop ℝ≥0) <;> by_cases h0 : (0 : ℝ) ∈ S
      · rw [ite_eq_left hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_left hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
      · rw [ite_eq_right hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_right hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
    rw [hpre]
    refine hA.union ?_
    split_ifs
    exacts [hgt.compl, MeasurableSet.empty]
  have hsum : stoppedProcess X τ =
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then X t ω else 0) + Y := by
    ext t ω
    simp only [Pi.add_apply, Y]
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle, ite_eq_left hle, ite_eq_right (not_lt_of_ge hle), add_zero]
    · have hlt := lt_of_not_ge hle
      rw [ite_eq_right hle, ite_eq_left hlt, zero_add, stoppedProcess_eq_of_ge hlt.le]
      rfl
  rw [hsum]
  exact (hX.ite_le hτ).add hY

private lemma integral_Ioc_ite_le_eq_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) ∂nnvolume) =
      stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, f s ω' ∂nnvolume) τ t ω := by
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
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
      · rw [indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, hs.2.trans hut⟩),
          indicator_of_mem hs, ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
      · rw [indicator_of_notMem hs]
        by_cases hst : s ∈ Ioc 0 t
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

private lemma stoppedProcess_const_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) = fun t ω ↦ X (min t T) ω := by
  ext t ω
  rcases le_total t T with hle | hge
  · rw [MeasureTheory.stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hle), min_eq_left hle]
  · rw [MeasureTheory.stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hge), min_eq_right hge]
    rfl

end PrivateHelpers

namespace ProbabilityTheory

/-! ### 2. Multidimensional localized integral zero lemma -/

namespace IsFilteredIndepPreBrownian

section MultiLocalLinearity

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- The multidimensional localized Itô integral of zero diffusions is `P`-indistinguishable from
`0`. -/
theorem multiLocalItoIntegral_zero_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) :
    multiLocalItoIntegral hB (fun (_ : ι) _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun i : ι ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_indist (hc i)] with ω hω t
  simp only [multiLocalItoIntegral_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ hω i t

end MultiLocalLinearity

end IsFilteredIndepPreBrownian

/-! ### 3. Filtered multi-Brownian Itô processes (`IsFilteredMultiItoProcess`) -/

section FilteredMultiItoProcessDef

/-- **Filtered multi-Brownian continuous localized Itô process** on an arbitrary filtered
probability space `(Ω, mΩ, ℱ, P)` driven by a finite family `B : ι → ℝ≥0 → Ω → ℝ` of
independent continuous filtered Brownian motions: `X` is strongly predictable and `P`-a.s.
continuous, with strongly predictable locally Lebesgue-integrable drift `a` and locally
Brownian-integrable diffusions `b i`, satisfying
$$X_t = X_0 + \int_0^t a_s\,ds + \sum_{i \in \iota} \int_0^t b^{(i)}_s\,dB^{(i)}_s$$
up to `P`-indistinguishability. -/
structure IsFilteredMultiItoProcess {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : ι → ℝ≥0 → Ω → ℝ) : Prop where
  /-- The driving family `B` is filtered independent pre-Brownian relative to `(ℱ, P)`. -/
  isFilteredIndepPreBrownian : IsFilteredIndepPreBrownian ℱ B P
  /-- Each coordinate Brownian motion `B i` has `P`-almost surely continuous sample paths. -/
  ae_continuous_B : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)
  /-- The process `X` is strongly predictable relative to `ℱ`. -/
  isStronglyPredictable_X : IsStronglyPredictable ℱ X
  /-- Sample paths of `X` are `P`-almost surely continuous on `ℝ≥0`. -/
  ae_continuous_X : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  /-- The drift `a` is strongly predictable relative to `ℱ`. -/
  isStronglyPredictable_drift : IsStronglyPredictable ℱ a
  /-- Outside one `P`-null set, `a · ω` is Lebesgue integrable on `Ioc 0 T` for every `T`. -/
  ae_integrableOn_drift : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) nnvolume
  /-- Each diffusion coefficient `b i` is locally Brownian-integrable relative to `(ℱ, P)`. -/
  locallyBrownianIntegrable_diff : ∀ i : ι, LocallyBrownianIntegrable ℱ P (b i)
  /-- Integral representation `X_t = X_0 + ∫₀^t a_s ds + ∑_i ∫₀^t b^{(i)}_s dB^{(i)}_s` up to
  `P`-indistinguishability. -/
  eq_indist : X ≡ᵐ[P] fun t ω ↦
    X₀ ω + (∫ s in Ioc 0 t, a s ω ∂nnvolume) +
      multiLocalItoIntegral isFilteredIndepPreBrownian b t ω

/-- Definitional `↔` characterization of `ProbabilityTheory.IsFilteredMultiItoProcess`. -/
@[simp, grind =]
theorem isFilteredMultiItoProcess_iff {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ} :
    IsFilteredMultiItoProcess ℱ B P X X₀ a b ↔
      ∃ hB : IsFilteredIndepPreBrownian ℱ B P,
        (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) ∧
        IsStronglyPredictable ℱ X ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        IsStronglyPredictable ℱ a ∧
        (∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) nnvolume) ∧
        (∀ i : ι, LocallyBrownianIntegrable ℱ P (b i)) ∧
        X ≡ᵐ[P] fun t ω ↦
          X₀ ω + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + multiLocalItoIntegral hB b t ω :=
  ⟨fun h ↦ ⟨h.isFilteredIndepPreBrownian, h.ae_continuous_B, h.isStronglyPredictable_X,
      h.ae_continuous_X, h.isStronglyPredictable_drift, h.ae_integrableOn_drift,
          h.locallyBrownianIntegrable_diff, h.eq_indist⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

namespace IsFilteredMultiItoProcess

section BasicAPI

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ}
  {a c : ℝ≥0 → Ω → ℝ} {b d : ι → ℝ≥0 → Ω → ℝ}

/-- Strong `ℱ`-adaptedness of a filtered multi-Brownian Itô process. -/
theorem stronglyAdapted_X (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) :
    StronglyAdapted ℱ X :=
  hX.isStronglyPredictable_X.stronglyAdapted

/-- At time `0`, a filtered multi-Brownian Itô process agrees `P`-almost surely with `X₀`. -/
theorem zero_ae_eq (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) :
    X 0 =ᵐ[P] X₀ := by
  have hB := hX.isFilteredIndepPreBrownian
  filter_upwards [hX.eq_indist.ae_eq_eval 0,
    hB.multiLocalItoIntegral_zero_time_ae_eq hX.ae_continuous_B
      hX.locallyBrownianIntegrable_diff] with ω h1 h2
  have h2' : multiLocalItoIntegral hB b 0 ω = 0 := h2
  rw [h2'] at h1
  simpa using h1

/-- Any `ℱ 0`-measurable time-constant process is a filtered multi-Brownian Itô process with zero
drift and zero diffusion. -/
theorem const (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsFilteredMultiItoProcess ℱ B P (fun _ ω ↦ ξ ω) ξ (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  have hprob := hB.isProbabilityMeasure
  refine ⟨hB, hc, ((locallyBrownianIntegrable_const_iff (P := P)).mpr hξ).isStronglyPredictable,
    .of_forall fun _ ↦ continuous_const, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hB.multiLocalItoIntegral_zero_indist hc] with ω h0 t
  have h0t : multiLocalItoIntegral hB (fun (_ : ι) _ _ ↦ (0 : ℝ)) t ω = 0 := h0 t
  rw [h0t]
  simp

/-- A strongly predictable coordinate Brownian motion `B i` is a filtered multi-Brownian Itô
process with initial value `0`, drift `0`, and `i`-th coordinate unit diffusion. -/
theorem of_brownian (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {i : ι} (hBp : IsStronglyPredictable ℱ (B i)) :
    IsFilteredMultiItoProcess ℱ B P (B i) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun j _ _ ↦ by classical exact if j = i then 1 else 0) := by
  classical
  have hprob := hB.isProbabilityMeasure
  have hBi := hB.coord_isFilteredPreBrownianReal i
  refine ⟨hB, hc, hBp, hc i, stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hBi.localItoIntegral_one_indist (hc i),
    ae_all_iff.mpr fun j : ι ↦
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hc j)]
    with ω hi hj t
  simp only [zero_add, integral_zero, add_zero, multiLocalItoIntegral_apply]
  rw [Finset.sum_eq_single i (fun j _ hne ↦ by
    rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ if j = i then (1 : ℝ) else 0) = 0 from
      funext₂ fun _ _ ↦ ite_eq_right hne]
    exact hj j t) (fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem)]
  rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ if i = i then (1 : ℝ) else 0) = 1 from
    funext₂ fun _ _ ↦ ite_eq_left rfl]
  exact (hi t).symm

/-- Any deterministic `C¹` function `φ : ℝ → ℝ` with continuous derivative `φ'` defines a
filtered multi-Brownian Itô process `t ↦ φ t` with initial value `φ 0`, drift `φ'`, and zero
diffusion. -/
theorem of_hasDerivAt (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (φ φ' : ℝ → ℝ) (hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'_cont : Continuous φ') :
    IsFilteredMultiItoProcess ℱ B P (fun t _ ↦ φ (t : ℝ)) (fun _ ↦ φ 0)
      (fun t _ ↦ φ' (t : ℝ)) (fun _ _ _ ↦ 0) := by
  have hprob := hB.isProbabilityMeasure
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ x).continuousAt
  refine ⟨hB, hc,
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ_cont.comp NNReal.continuous_coe),
    .of_forall fun _ ↦ hφ_cont.comp NNReal.continuous_coe,
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ'_cont.comp NNReal.continuous_coe),
    .of_forall fun _ T ↦ by
      have hint : IntervalIntegrable φ' volume 0 (T : ℝ) := hφ'_cont.intervalIntegrable 0 (T : ℝ)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg] at hint
      have hsub : (fun s : ℝ≥0 ↦ φ' (s : ℝ)) = φ' ∘ ((↑) : ℝ≥0 → ℝ) := rfl
      rw [IntegrableOn, hsub]
      have hsub_rng : Ioc (0 : ℝ) T ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
      have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ioc 0 T)) =
          volume.restrict (Ioc (0 : ℝ) T) := by
        rw [nnvolume_def, ← Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
          Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
          inter_eq_right.mpr hsub_rng]
      exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp
        (by rwa [hmap])),
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hB.multiLocalItoIntegral_zero_indist hc] with ω h0 t
  have h0t : multiLocalItoIntegral hB (fun (_ : ι) _ _ ↦ (0 : ℝ)) t ω = 0 := by
    simpa [Pi.zero_apply] using h0 t
  have hint_eq : ∫ s in Ioc 0 t, φ' (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), φ' r := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have hmap : nnvolume.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ici (0 : ℝ)) := map_coe_nnvolume
    have h1 : ∫ r in Ioc (0 : ℝ) (t : ℝ), φ' r =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), φ' r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
    rw [h1, setIntegral_map measurableSet_Ioc hφ'_cont.aestronglyMeasurable
      NNReal.continuous_coe.aemeasurable]
    rfl
  rw [h0t, add_zero, hint_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hφ x)
      (hφ'_cont.intervalIntegrable 0 (t : ℝ))]
  ring

/-- Addition of two filtered multi-Brownian Itô processes. -/
theorem add (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hY : IsFilteredMultiItoProcess ℱ B P Y Y₀ c d) :
    IsFilteredMultiItoProcess ℱ B P (X + Y) (X₀ + Y₀) (a + c)
      (fun i t ω ↦ b i t ω + d i t ω) := by
  have hB := hX.isFilteredIndepPreBrownian
  refine ⟨hB, hX.ae_continuous_B,
    hX.isStronglyPredictable_X.add hY.isStronglyPredictable_X, ?_,
    hX.isStronglyPredictable_drift.add hY.isStronglyPredictable_drift, ?_,
    fun i ↦ (hX.locallyBrownianIntegrable_diff i).add (hY.locallyBrownianIntegrable_diff i), ?_⟩
  · filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with _ cx cy
    exact cx.add cy
  · filter_upwards [hX.ae_integrableOn_drift, hY.ae_integrableOn_drift] with _ ia ic T
    exact (ia T).add (ic T)
  · filter_upwards [hX.eq_indist, hY.eq_indist, hX.ae_integrableOn_drift,
      hY.ae_integrableOn_drift,
      hB.multiLocalItoIntegral_add_indist hX.ae_continuous_B
        hX.locallyBrownianIntegrable_diff hY.locallyBrownianIntegrable_diff]
      with ω ex ey ia ic hadd t
    simp only [Pi.add_apply] at ex ey hadd ⊢
    rw [ex t, ey t, integral_add (ia t) (ic t), hadd t]
    ring

/-- Scalar multiplication of a filtered multi-Brownian Itô process. -/
theorem smul (r : ℝ) (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ r * X t ω) (fun ω ↦ r * X₀ ω)
      (fun t ω ↦ r * a t ω) (fun i t ω ↦ r * b i t ω) := by
  have hB := hX.isFilteredIndepPreBrownian
  refine ⟨hB, hX.ae_continuous_B, hX.isStronglyPredictable_X.const_mul r,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.isStronglyPredictable_drift.const_mul r,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul r,
    fun i ↦ (hX.locallyBrownianIntegrable_diff i).const_mul r, ?_⟩
  filter_upwards [hX.eq_indist,
    hB.multiLocalItoIntegral_const_mul_indist hX.ae_continuous_B r
      hX.locallyBrownianIntegrable_diff] with ω ex hmul t
  rw [ex t, integral_const_mul, hmul t]
  ring

/-- Subtraction of two filtered multi-Brownian Itô processes. -/
theorem sub (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hY : IsFilteredMultiItoProcess ℱ B P Y Y₀ c d) :
    IsFilteredMultiItoProcess ℱ B P (X - Y) (X₀ - Y₀) (a - c)
      (fun i t ω ↦ b i t ω - d i t ω) := by
  have hneg : IsFilteredMultiItoProcess ℱ B P (-Y) (-Y₀) (-c) (fun i t ω ↦ -(d i t ω)) := by
    have hsm := hY.smul (-1)
    rwa [show (fun t ω ↦ (-1 : ℝ) * Y t ω) = -Y by ext; simp,
      show (fun ω ↦ (-1 : ℝ) * Y₀ ω) = -Y₀ by ext; simp,
      show (fun t ω ↦ (-1 : ℝ) * c t ω) = -c by ext; simp,
      show (fun i t ω ↦ (-1 : ℝ) * d i t ω) = fun i t ω ↦ -(d i t ω) by ext; simp] at hsm
  simpa only [sub_eq_add_neg] using hX.add hneg

/-- Stopping a filtered multi-Brownian Itô process at any `ℱ`-stopping time `τ` yields a filtered
multi-Brownian Itô process with drift and diffusions cut off after `τ`. -/
theorem stoppedProcess (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsFilteredMultiItoProcess ℱ B P (MeasureTheory.stoppedProcess X τ) X₀
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then a t ω else 0)
      (fun i t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b i t ω else 0) := by
  have hB := hX.isFilteredIndepPreBrownian
  refine ⟨hB, hX.ae_continuous_B,
    isStronglyPredictable_stoppedProcess hX.isStronglyPredictable_X hτ,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_stoppedProcess hc τ,
    hX.isStronglyPredictable_drift.ite_le hτ,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ integrableOn_ite_le (hi T),
    fun i ↦ (hX.locallyBrownianIntegrable_diff i).ite_le hτ, ?_⟩
  filter_upwards [hX.eq_indist,
    hB.stoppedProcess_multiLocalItoIntegral_indist hX.ae_continuous_B
      hX.locallyBrownianIntegrable_diff hτ] with ω hω hstop t
  rw [integral_Ioc_ite_le_eq_stoppedProcess, ← hstop t]
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · simp only [MeasureTheory.stoppedProcess_eq_of_le hle]
    exact hω t
  · simp only [MeasureTheory.stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
    exact hω (τ ω).untopA

/-- Stopping a filtered multi-Brownian Itô process at a deterministic time `T : ℝ≥0` yields a
filtered multi-Brownian Itô process `t ↦ X (min t T)` with drift and diffusions cut off after
`T`. -/
theorem stoppedProcess_const (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) (T : ℝ≥0) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ X (min t T) ω) X₀
      (fun t ω ↦ if t ≤ T then a t ω else 0)
      (fun i t ω ↦ if t ≤ T then b i t ω else 0) := by
  simpa only [stoppedProcess_const_eq, WithTop.coe_le_coe] using
    hX.stoppedProcess (isStoppingTime_const ℱ T)

/-- Congruence of `IsFilteredMultiItoProcess` under `P`-indistinguishability of `X`, `P`-a.e.
equality of `X₀`, and pathwise `nnvolume`-a.e. equality of drift and diffusions. -/
theorem congr_ae (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    {X' : ℝ≥0 → Ω → ℝ} {X₀' : Ω → ℝ} {a' : ℝ≥0 → Ω → ℝ} {b' : ι → ℝ≥0 → Ω → ℝ}
    (hX'_pred : IsStronglyPredictable ℱ X')
    (ha'_pred : IsStronglyPredictable ℱ a')
    (hb'_pred : ∀ i : ι, IsStronglyPredictable ℱ (b' i))
    (hXX' : X ≡ᵐ[P] X')
    (hX₀ : X₀ =ᵐ[P] X₀')
    (haa' : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), a s ω = a' s ω)
    (hbb' : ∀ i : ι, ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), b i s ω = b' i s ω) :
    IsFilteredMultiItoProcess ℱ B P X' X₀' a' b' := by
  have hB := hX.isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have hX'_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X' t ω) := by
    filter_upwards [hX.ae_continuous_X, hXX'] with _ hc hω
    exact hc.congr fun t ↦ hω t
  have ha'_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a' s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hX.ae_integrableOn_drift, ae_all_iff.mpr fun n : ℕ ↦ haa' n] with ω hi heq T
    obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
    have hTn : T ≤ (n : ℝ≥0) := by exact_mod_cast hn
    exact (hi T).congr_fun_ae
      ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hTn) (heq n)).mono fun _ h ↦ h)
  have hb'_loc (i : ι) : LocallyBrownianIntegrable ℱ P (b' i) :=
    locallyBrownianIntegrable_iff_nat.mpr ⟨hb'_pred i, fun n ↦ by
      filter_upwards [(hX.locallyBrownianIntegrable_diff i).ae_memLp, hbb' i n] with ω hm heq
      have hm' := hm n
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm'
      rw [← NNReal.coe_zero, ← NNReal.coe_natCast n, Measure.comap_coe_nnreal_restrict_Ioc,
        ← nnvolume_def]
      exact hm'.ae_eq heq⟩
  refine ⟨hB, hX.ae_continuous_B, hX'_pred, hX'_cont, ha'_pred, ha'_int, hb'_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hX'_cont (by
    filter_upwards [ha'_int,
      hB.ae_continuous_multiLocalItoIntegral hX.ae_continuous_B hb'_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro t
  filter_upwards [hXX'.ae_eq_eval t, hX.eq_indist.ae_eq_eval t, hX₀, haa' t,
    (hB.multiLocalItoIntegral_congr_indist hX.ae_continuous_B
      hX.locallyBrownianIntegrable_diff hb'_pred hbb').ae_eq_eval t] with
    ω hX_eq hrep h0 heq_a hmi
  rw [← hX_eq, hrep, h0, integral_congr_ae heq_a, hmi]

end BasicAPI

/-! ### 4. Supermartingale bridge and expectation identities -/

section SupermartingaleAndExpectation

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}

/-- **Supermartingale criterion for filtered multi-Brownian Itô processes with nonpositive drift**:
if `X ≥ 0` a.s. simultaneously in `t`, `a ≤ 0` a.s. simultaneously in `t`, and `X 0 ∈ L¹(P)`,
then `X` is an `(ℱ, P)`-supermartingale. -/
theorem supermartingale_of_drift_nonpos
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hX_nonneg : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω)
    (ha_nonpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a t ω ≤ 0)
    (hX0_int : Integrable (X 0) P) :
    Supermartingale X ℱ P := by
  have hB := hX.isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
    multiLocalItoIntegral hB b t ω + X 0 ω
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ -(∫ s in Ioc 0 t, a s ω ∂nnvolume)
  have hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P :=
    (hB.locally_martingale_multiLocalItoIntegral hX.ae_continuous_B
      hX.locallyBrownianIntegrable_diff).martingale_add_initial (hX.stronglyAdapted_X 0)
  have hD_adp : StronglyAdapted ℱ D := by
    simpa only [D, neg_one_mul] using
      ((isStronglyPredictable_integral_Ioc hX.isStronglyPredictable_drift).const_mul
        (-1)).stronglyAdapted
  have hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0 := by
    filter_upwards [hX.ae_integrableOn_drift, ha_nonpos] with ω hi hle
    refine ⟨fun s t hst ↦ ?_, by simp [D]⟩
    dsimp only [D]
    rw [neg_le_neg_iff]
    have hsplit : ∫ u in Ioc 0 t, a u ω ∂nnvolume =
        (∫ u in Ioc 0 s, a u ω ∂nnvolume) + ∫ u in Ioc s t, a u ω ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hst]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hi t).mono_set (Ioc_subset_Ioc_right hst)) ((hi t).mono_set (Ioc_subset_Ioc_left zero_le))
    rw [hsplit]
    have hnonpos : ∫ u in Ioc s t, a u ω ∂nnvolume ≤ 0 := integral_nonpos fun u ↦ hle u
    linarith
  have hsum : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω + D t ω = M t ω := by
    filter_upwards [hX.eq_indist, hX.zero_ae_eq] with ω hω h0 t
    have ht := hω t
    have h0' : X 0 ω = X₀ ω := h0
    dsimp only [D, M]
    linarith
  exact supermartingale_of_locally_martingale_sub_mono hX.stronglyAdapted_X hD_adp
    hX_nonneg hD_mono hsum hM_loc hX0_int

/-- **Expectation comparison for nonnegative supermartingale Itô processes**: if `X ≥ 0` a.s.
simultaneously in `t`, `a ≤ 0` a.s. simultaneously in `t`, and `X₀ ∈ L¹(P)`, then
`∫ ω, X t ω ∂P ≤ ∫ ω, X₀ ω ∂P` for every `t : ℝ≥0`. -/
theorem integral_le_initial_of_drift_nonpos
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hX_nonneg : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω)
    (ha_nonpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a t ω ≤ 0)
    (hX₀_int : Integrable X₀ P) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P ≤ ∫ ω, X₀ ω ∂P := by
  have hprob := hX.isFilteredIndepPreBrownian.isProbabilityMeasure
  have hsup := hX.supermartingale_of_drift_nonpos hX_nonneg ha_nonpos
    (hX₀_int.congr hX.zero_ae_eq.symm)
  have hle := hsup.setIntegral_le (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  rw [Measure.restrict_univ, integral_congr_ae hX.zero_ae_eq] at hle
  exact hle

/-- Integrability of `X t` when `X₀ ∈ L¹(P)`, every `b i` is `BrownianIntegrable`, and the
pathwise drift norm integral belongs to `L¹(P)`. -/
theorem integrable_of_brownianIntegrable
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hX₀_int : Integrable X₀ P)
    (hb_bi : ∀ i : ι, BrownianIntegrable ℱ P (b i))
    {t : ℝ≥0}
    (ha_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |a s ω| ∂nnvolume) P) :
    Integrable (X t) P := by
  have hB := hX.isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have hA_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, a s ω ∂nnvolume) P :=
    ha_int.mono'
      ((((isStronglyPredictable_integral_Ioc hX.isStronglyPredictable_drift).stronglyAdapted
        t).mono (ℱ.le t)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ a s ω))
  have hM_int : Integrable (indepMultiIto hB b t) P :=
    (hB.martingale_indepMultiIto hX.ae_continuous_B hb_bi).integrable t
  refine ((hX₀_int.add hA_int).add hM_int).congr ?_
  filter_upwards [hX.eq_indist.ae_eq_eval t,
    (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hX.ae_continuous_B hb_bi).ae_eq_eval t]
    with ω hx hm
  change X₀ ω + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + indepMultiIto hB b t ω = X t ω
  rw [hx, hm]

/-- **Set-integral increment identity for `BrownianIntegrable` filtered multi-Brownian Itô
processes**: when every `b i` is `BrownianIntegrable` and `∫_{0}^t |a_s| ds ∈ L¹(P)`, for every
`s ≤ t` and every `A ∈ ℱ s`, `∫_{A} (X_t - X_s) dP = ∫_{A} (∫_{s}^t a_u du) dP`. -/
theorem setIntegral_sub_eq_of_brownianIntegrable
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hb_bi : ∀ i : ι, BrownianIntegrable ℱ P (b i))
    {s t : ℝ≥0} (hst : s ≤ t)
    (ha_int : Integrable (fun ω ↦ ∫ u in Ioc 0 t, |a u ω| ∂nnvolume) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (X t ω - X s ω) ∂P = ∫ ω in A, (∫ u in Ioc s t, a u ω ∂nnvolume) ∂P := by
  have hB := hX.isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have hM := hB.martingale_indepMultiIto hX.ae_continuous_B hb_bi
  have hA_diff_int : Integrable (fun ω ↦ ∫ u in Ioc s t, a u ω ∂nnvolume) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ ∫ u in Ioc s t, a u ω ∂nnvolume) P := by
      have hpred := isStronglyPredictable_integral_Ioc hX.isStronglyPredictable_drift
      have hae : (fun ω ↦ (∫ u in Ioc 0 t, a u ω ∂nnvolume) -
            ∫ u in Ioc 0 s, a u ω ∂nnvolume) =ᵐ[P]
          fun ω ↦ ∫ u in Ioc s t, a u ω ∂nnvolume := by
        filter_upwards [hX.ae_integrableOn_drift] with ω hi
        have hsplit : ∫ u in Ioc 0 t, a u ω ∂nnvolume =
            (∫ u in Ioc 0 s, a u ω ∂nnvolume) + ∫ u in Ioc s t, a u ω ∂nnvolume := by
          rw [← Ioc_union_Ioc_eq_Ioc zero_le hst]
          exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            ((hi t).mono_set (Ioc_subset_Ioc_right hst))
            ((hi t).mono_set (Ioc_subset_Ioc_left zero_le))
        linarith
      exact (((hpred.stronglyAdapted t).mono (ℱ.le t)).sub
        ((hpred.stronglyAdapted s).mono (ℱ.le s))).aestronglyMeasurable.congr hae
    refine ha_int.mono' hsm ?_
    filter_upwards [hX.ae_integrableOn_drift] with ω hi
    rw [Real.norm_eq_abs]
    calc |∫ u in Ioc s t, a u ω ∂nnvolume|
        ≤ ∫ u in Ioc s t, |a u ω| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ a u ω)
      _ ≤ ∫ u in Ioc 0 t, |a u ω| ∂nnvolume :=
          setIntegral_mono_set ((hi t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
            (.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_left zero_le))
  have hae_sub : (fun ω ↦ X t ω - X s ω) =ᵐ[P]
      fun ω ↦ (∫ u in Ioc s t, a u ω ∂nnvolume) +
        (indepMultiIto hB b t ω - indepMultiIto hB b s ω) := by
    filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift,
      hB.multiLocalItoIntegral_eq_indepMultiIto_indist hX.ae_continuous_B hb_bi]
      with ω hXω hi hMω
    have hsplit : ∫ u in Ioc 0 t, a u ω ∂nnvolume =
        (∫ u in Ioc 0 s, a u ω ∂nnvolume) + ∫ u in Ioc s t, a u ω ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hst]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hi t).mono_set (Ioc_subset_Ioc_right hst))
        ((hi t).mono_set (Ioc_subset_Ioc_left zero_le))
    rw [hXω t, hXω s, hMω t, hMω s, hsplit]
    ring
  have hM_sub_int : Integrable (fun ω ↦ indepMultiIto hB b t ω - indepMultiIto hB b s ω) P :=
    (hM.integrable t).sub (hM.integrable s)
  have hM_set_zero : ∫ ω in A, (indepMultiIto hB b t ω - indepMultiIto hB b s ω) ∂P = 0 := by
    rw [integral_sub (hM.integrable t).integrableOn (hM.integrable s).integrableOn,
      hM.setIntegral_eq hst hA, sub_self]
  rw [integral_congr_ae (ae_restrict_of_ae hae_sub),
    integral_add hA_diff_int.integrableOn hM_sub_int.integrableOn, hM_set_zero, add_zero]

/-- **Expectation identity for `BrownianIntegrable` filtered multi-Brownian Itô processes**:
when `X₀ ∈ L¹(P)`, every `b i` is `BrownianIntegrable`, and `∫_{0}^t |a_s| ds ∈ L¹(P)`,
`∫ ω, X t ω ∂P = (∫ ω, X₀ ω ∂P) + ∫ ω, (∫ s in Ioc 0 t, a s ω ∂nnvolume) ∂P`. -/
theorem expectation_eq_of_brownianIntegrable
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b)
    (hX₀_int : Integrable X₀ P)
    (hb_bi : ∀ i : ι, BrownianIntegrable ℱ P (b i))
    {t : ℝ≥0}
    (ha_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |a s ω| ∂nnvolume) P) :
    ∫ ω, X t ω ∂P = (∫ ω, X₀ ω ∂P) + ∫ ω, (∫ s in Ioc 0 t, a s ω ∂nnvolume) ∂P := by
  have hset := hX.setIntegral_sub_eq_of_brownianIntegrable hb_bi (zero_le : (0 : ℝ≥0) ≤ t)
    ha_int (MeasurableSet.univ : MeasurableSet[ℱ 0] Set.univ)
  rw [Measure.restrict_univ] at hset
  have hXt_int : Integrable (X t) P := hX.integrable_of_brownianIntegrable hX₀_int hb_bi ha_int
  have hX0_int : Integrable (X 0) P := hX₀_int.congr hX.zero_ae_eq.symm
  rw [integral_sub hXt_int hX0_int, integral_congr_ae hX.zero_ae_eq] at hset
  linarith

end SupermartingaleAndExpectation

end IsFilteredMultiItoProcess

end FilteredMultiItoProcessDef

end ProbabilityTheory

end
end
