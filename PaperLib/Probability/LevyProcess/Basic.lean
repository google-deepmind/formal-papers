module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Lévy Processes, Càdlàg Paths, and Subordinators

Foundational theory of normed-space- and real-valued Lévy processes, càdlàg left limits and jumps,
spectrally one-sided processes, subordinators, running-extrema measurability and time-reversal
duality, Lévy measures and Lévy–Itô decompositions, canonical Poisson-random-measure subordinators,
and singular sample-path differentiability of driftless subordinators.

## Main declarations

- `IsLevyProcessInProb`, `IsLevyProcess`, `pathLeftLim`, `pathJump`, `IsLevyProcess.ae_leftLim_eq`,
  `IsLevyProcess.ae_continuousAt`.
- `IsSpectrallyPositivePath`, `IsSpectrallyNegativePath`, `IsSpectrallyPositiveLevyProcess`,
  `IsSpectrallyNegativeLevyProcess`, `IsSubordinator`.
- `IsLevyProcess.measurable_sSup_Icc`, `IsLevyProcess.measurable_sInf_Icc`,
  `IsLevyProcess.identDistrib_sSup_sub_eq_sSup`.
- `IsLevyMeasure`, `IsFiniteVariationLevyMeasure`, `IsSubordinatorLevyMeasure`,
  `spatialSliceMeasure`, `IsLevyItoDecomposition`, `prmSubordinator`, `HasZeroDriftSubordinatorLaw`,
  `HasZeroDriftSubordinatorLaw.ae_hasDerivAt_zero`, `unitPoissonProcess`, and witnesses.

## References

* Jian Wang, Hao Yang, Jianliang Zhai, Tusheng Zhang, *Accessibility of SPDEs driven by pure
  jump noise and its applications*, arXiv:2209.04875 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section LevyProcessDef

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
  {P : Measure Ω} {X : ℝ → Ω → E}

/-- A stochastic process `X : ℝ → Ω → E` is a **Lévy process in probability** under `P` if `P` is a
probability measure, `X t` is measurable for `t ≥ 0`, `X 0 = 0` a.s., and `X` has independent
stationary increments and stochastic continuity on `[0, ∞)`. -/
def IsLevyProcessInProb (P : Measure Ω) (X : ℝ → Ω → E) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧
    HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P ∧
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Measure.map (fun ω ↦ X t ω - X s ω) P = Measure.map (X (t - s)) P) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Ici 0] t) (𝓝 0)

@[simp, grind =] theorem isLevyProcessInProb_iff :
    IsLevyProcessInProb P X ↔
      IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P ∧
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
          Measure.map (fun ω ↦ X t ω - X s ω) P = Measure.map (X (t - s)) P) ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
          Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := Iff.rfl
theorem IsLevyProcessInProb.isProbabilityMeasure (h : IsLevyProcessInProb P X) :
    IsProbabilityMeasure P := h.1
theorem IsLevyProcessInProb.measurable_eval (h : IsLevyProcessInProb P X) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (X t) := h.2.1 ht
theorem IsLevyProcessInProb.ae_zero (h : IsLevyProcessInProb P X) : ∀ᵐ ω ∂P, X 0 ω = 0 := h.2.2.1
theorem IsLevyProcessInProb.hasIndepIncrements (h : IsLevyProcessInProb P X) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P := h.2.2.2.1
theorem IsLevyProcessInProb.map_sub_eq (h : IsLevyProcessInProb P X) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : Measure.map (fun ω ↦ X t ω - X s ω) P = Measure.map (X (t - s)) P :=
  h.2.2.2.2.1 hs hst
theorem IsLevyProcessInProb.identDistrib_sub [MeasurableSub₂ E] (h : IsLevyProcessInProb P X)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : IdentDistrib (fun ω ↦ X t ω - X s ω) (X (t - s)) P P :=
  ⟨((h.measurable_eval (hs.trans hst)).sub (h.measurable_eval hs)).aemeasurable,
    (h.measurable_eval (sub_nonneg.mpr hst)).aemeasurable, h.map_sub_eq hs hst⟩
theorem IsLevyProcessInProb.tendsto_measure_norm_sub_gt (h : IsLevyProcessInProb P X) {t : ℝ}
    (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := h.2.2.2.2.2 ht hε

/-- A **càdlàg Lévy process** is a Lévy process in probability with càdlàg paths on `[0, ∞)`
vanishing identically at `0`. -/
def IsLevyProcess (P : Measure Ω) (X : ℝ → Ω → E) : Prop :=
  IsLevyProcessInProb P X ∧ (∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω)) ∧ (∀ ω, X 0 ω = 0)

@[simp, grind =] theorem isLevyProcess_iff :
    IsLevyProcess P X ↔
      IsLevyProcessInProb P X ∧ (∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω)) ∧ (∀ ω, X 0 ω = 0) :=
  Iff.rfl
theorem IsLevyProcess.isLevyProcessInProb (h : IsLevyProcess P X) : IsLevyProcessInProb P X := h.1
theorem IsLevyProcess.isCadlag (h : IsLevyProcess P X) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω) := h.2.1 ω
theorem IsLevyProcess.zero_apply (h : IsLevyProcess P X) (ω : Ω) : X 0 ω = 0 := h.2.2 ω
theorem IsLevyProcess.isProbabilityMeasure (h : IsLevyProcess P X) : IsProbabilityMeasure P := h.1.1
theorem IsLevyProcess.measurable_eval (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (X t) := h.1.measurable_eval ht
theorem IsLevyProcess.hasIndepIncrements (h : IsLevyProcess P X) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P := h.1.hasIndepIncrements
theorem IsLevyProcess.map_sub_eq (h : IsLevyProcess P X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Measure.map (fun ω ↦ X t ω - X s ω) P = Measure.map (X (t - s)) P := h.1.map_sub_eq hs hst
theorem IsLevyProcess.identDistrib_sub [MeasurableSub₂ E] (h : IsLevyProcess P X) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : IdentDistrib (fun ω ↦ X t ω - X s ω) (X (t - s)) P P :=
  h.1.identDistrib_sub hs hst
theorem IsLevyProcess.tendsto_measure_norm_sub_gt (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Ici 0] t) (𝓝 0) :=
  h.1.tendsto_measure_norm_sub_gt ht hε

end LevyProcessDef

section LevyClosure

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] {P : Measure Ω} {X : ℝ → Ω → E}

private theorem isLevyProcess_comp_hom [MeasurableSub₂ E] (h : IsLevyProcess P X) {g : E → F}
    (hgm : Measurable g) (hgc : Continuous g) (hg0 : g 0 = 0) (hsub : ∀ x y, g x - g y = g (x - y))
    (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ g (X t ω)) P)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖g x‖ ≤ C * ‖x‖) :
    IsLevyProcess P (fun t ω ↦ g (X t ω)) := by
  refine ⟨⟨h.isProbabilityMeasure, fun t ht ↦ hgm.comp (h.measurable_eval ht),
      ae_of_all _ fun ω ↦ by simp [h.zero_apply ω, hg0], hind, fun s t hs hst ↦ ?_,
      fun t ht ε hε ↦ ?_⟩,
    fun ω ↦ (h.isCadlag ω).continuous_comp hgc, fun ω ↦ by simp [h.zero_apply ω, hg0]⟩
  · have hm : Measurable (fun ω ↦ X t ω - X s ω) :=
      (h.measurable_eval (hs.trans hst)).sub (h.measurable_eval hs)
    rw [show (fun ω ↦ g (X t ω) - g (X s ω)) = g ∘ (fun ω ↦ X t ω - X s ω) from
        funext fun ω ↦ hsub .., ← Measure.map_map hgm hm, h.map_sub_eq hs hst,
      Measure.map_map hgm (h.measurable_eval (sub_nonneg.mpr hst))]; rfl
  · rcases hC.eq_or_lt with rfl | hCp
    · have h0 (s ω) : ‖g (X s ω) - g (X t ω)‖ = 0 :=
        le_antisymm (by rw [hsub]; simpa using hbound _) (norm_nonneg _)
      simpa [h0, not_lt_of_ge hε.le] using tendsto_const_nhds
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h.tendsto_measure_norm_sub_gt ht (div_pos hε hCp)) (fun _ ↦ zero_le) fun s ↦
          measure_mono fun ω (hω : ε < _) ↦ (div_lt_iff₀' hCp).mpr
            (hω.trans_le (by rw [hsub]; exact hbound _))

/-- Applying a continuous linear map preserves càdlàg Lévy processes. -/
theorem IsLevyProcess.comp_continuousLinearMap [NormedSpace ℝ E] [NormedSpace ℝ F]
    [OpensMeasurableSpace E] [BorelSpace F] [MeasurableSub₂ E]
    (h : IsLevyProcess P X) (L : E →L[ℝ] F) : IsLevyProcess P (fun t ω ↦ L (X t ω)) :=
  isLevyProcess_comp_hom h L.measurable L.continuous (map_zero L) (fun _ _ ↦ (map_sub ..).symm)
    (h.hasIndepIncrements.map L) (norm_nonneg L) L.le_opNorm

/-- The negation of a càdlàg Lévy process is a càdlàg Lévy process. -/
theorem isLevyProcess_neg [MeasurableNeg E] [MeasurableSub₂ E] (h : IsLevyProcess P X) :
    IsLevyProcess P (fun t ω ↦ -X t ω) :=
  isLevyProcess_comp_hom (g := Neg.neg) h measurable_neg continuous_neg neg_zero
    (fun _ _ ↦ by abel) h.hasIndepIncrements.neg zero_le_one (fun x ↦ by simp)

/-- Scaling a càdlàg Lévy process by a real constant yields a càdlàg Lévy process. -/
theorem isLevyProcess_smul [NormedSpace ℝ E] [MeasurableConstSMul ℝ E] [MeasurableSub₂ E]
    (h : IsLevyProcess P X) (c : ℝ) : IsLevyProcess P (fun t ω ↦ c • X t ω) :=
  isLevyProcess_comp_hom (g := (c • ·)) h (measurable_const_smul c) (continuous_const_smul c)
    (smul_zero c) (fun _ _ ↦ (smul_sub ..).symm) (h.hasIndepIncrements.smul c) (norm_nonneg c)
    (fun x ↦ by simp [norm_smul])

/-- Adding a deterministic linear drift `t • c` preserves càdlàg Lévy processes. -/
theorem isLevyProcess_add_mul_const [NormedSpace ℝ E] [MeasurableAdd E] [MeasurableSub₂ E]
    (h : IsLevyProcess P X) (c : E) : IsLevyProcess P (fun t ω ↦ X t ω + t • c) := by
  refine ⟨⟨h.isProbabilityMeasure, fun t ht ↦ (h.measurable_eval ht).add_const (t • c),
      ae_of_all _ fun ω ↦ by simp [h.zero_apply ω], fun n t ht ↦ ?_, fun s t hs hst ↦ ?_,
      fun t ht ε hε ↦ ?_⟩,
    fun ω ↦ (h.isCadlag ω).add ((NNReal.continuous_coe.smul continuous_const).isCadlag),
    fun ω ↦ by simp [h.zero_apply ω]⟩
  · convert (h.hasIndepIncrements n t ht).comp
      (fun (i : Fin n) (x : E) ↦ x + ((t i.succ : ℝ) - (t i.castSucc : ℝ)) • c)
      (fun _ ↦ measurable_id.add_const _) using 2 with i
    ext ω; simp only [comp_apply, sub_smul]; abel
  · have hm : Measurable (fun ω ↦ X t ω - X s ω) :=
      (h.measurable_eval (hs.trans hst)).sub (h.measurable_eval hs)
    have htr : Measurable (fun x : E ↦ x + (t - s) • c) := measurable_id.add_const _
    rw [show (fun ω ↦ X t ω + t • c - (X s ω + s • c)) =
          (fun x ↦ x + (t - s) • c) ∘ (fun ω ↦ X t ω - X s ω) by
        ext ω; simp only [comp_apply, sub_smul]; abel,
      ← Measure.map_map htr hm, h.map_sub_eq hs hst,
      Measure.map_map htr (h.measurable_eval (sub_nonneg.mpr hst))]; rfl
  · have hc : Continuous (fun s : ℝ ↦ ‖(s - t) • c‖) :=
      ((continuous_id.sub continuous_const).smul continuous_const).norm
    have hcont : Tendsto (fun s : ℝ ↦ ‖(s - t) • c‖) (𝓝[Ici 0] t) (𝓝 0) := by
      simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.tendsto_measure_norm_sub_gt ht (half_pos hε)) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hcont.eventually (gt_mem_nhds (half_pos hε))] with s hs
    refine measure_mono fun ω (hω : ε < _) ↦ ?_; simp only [mem_ofPred_eq]
    have htri := norm_add_le (X s ω - X t ω) ((s - t) • c)
    rw [show (X s ω - X t ω) + (s - t) • c = (X s ω + s • c) - (X t ω + t • c) by
      rw [sub_smul]; abel] at htri; linarith

/-- Deterministic linear drift `t • c` is a càdlàg Lévy process under any probability measure. -/
theorem isLevyProcess_mul_const [NormedSpace ℝ E] [MeasurableAdd E] [MeasurableSub₂ E]
    [IsProbabilityMeasure P] (c : E) : IsLevyProcess P (fun t _ ↦ t • c) := by
  have hzero : IsLevyProcess P (fun _ _ ↦ (0 : E)) := by
    refine ⟨⟨inferInstance, fun _ _ ↦ measurable_const, ae_of_all _ fun _ ↦ rfl, fun n _ _ ↦ ?_,
        fun _ _ _ _ ↦ by simp, fun _ _ ε hε ↦ by
          simpa [not_lt_of_ge hε.le] using tendsto_const_nhds⟩,
      fun _ ↦ IsCadlag.const, fun _ ↦ rfl⟩
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s _
    by_cases h0 : ∀ i ∈ S, (0 : E) ∈ s i
    · rw [show (⋂ i ∈ S, (fun _ : Ω ↦ (0 : E) - 0) ⁻¹' s i) = univ by
          ext _; simp only [sub_self, mem_iInter, mem_preimage, mem_univ, iff_true]; exact h0,
        measure_univ, Finset.prod_eq_one fun i hi ↦ by
          rw [show (fun _ : Ω ↦ (0 : E) - 0) ⁻¹' s i = univ by ext _; simp [h0 i hi], measure_univ]]
    · push Not at h0; obtain ⟨i, hi, hni⟩ := h0
      rw [show (⋂ j ∈ S, (fun _ : Ω ↦ (0 : E) - 0) ⁻¹' s j) = ∅ from
          eq_empty_iff_forall_notMem.mpr fun _ h ↦ hni (by simpa using mem_iInter₂.mp h i hi),
        measure_empty, (Finset.prod_eq_zero hi (by simp [hni]))]
  simpa using isLevyProcess_add_mul_const hzero c

/-- Subtracting linear time from a real càdlàg Lévy process yields a càdlàg Lévy process. -/
theorem isLevyProcess_sub_id {X : ℝ → Ω → ℝ} (h : IsLevyProcess P X) :
    IsLevyProcess P (fun t ω ↦ X t ω - t) := by
  simpa [sub_eq_add_neg] using isLevyProcess_add_mul_const h (-1 : ℝ)

/-- Reflecting a real càdlàg Lévy process across linear time yields a càdlàg Lévy process. -/
theorem isLevyProcess_id_sub {X : ℝ → Ω → ℝ} (h : IsLevyProcess P X) :
    IsLevyProcess P (fun t ω ↦ t - X t ω) := by
  simpa [sub_eq_add_neg, add_comm] using isLevyProcess_add_mul_const (isLevyProcess_neg h) (1 : ℝ)

end LevyClosure

section LeftLimAndContinuity

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- Left limit of a real-indexed path `f : ℝ → E`: `f 0` for `t ≤ 0` and `limUnder (𝓝[<] t) f`
for `t > 0`. -/
def pathLeftLim (f : ℝ → E) (t : ℝ) : E := if t ≤ 0 then f 0 else limUnder (𝓝[<] t) f
theorem pathLeftLim_def (f : ℝ → E) (t : ℝ) :
    pathLeftLim f t = if t ≤ 0 then f 0 else limUnder (𝓝[<] t) f := rfl

/-- Jump size `f t - pathLeftLim f t` of a real-indexed path at time `t`. -/
def pathJump (f : ℝ → E) (t : ℝ) : E := f t - pathLeftLim f t
theorem pathJump_def (f : ℝ → E) (t : ℝ) : pathJump f t = f t - pathLeftLim f t := rfl
@[simp, grind =] theorem pathLeftLim_of_nonpos (f : ℝ → E) {t : ℝ} (ht : t ≤ 0) :
    pathLeftLim f t = f 0 := by simp [pathLeftLim_def, ht]
@[grind =] theorem pathLeftLim_zero (f : ℝ → E) : pathLeftLim f 0 = f 0 :=
  pathLeftLim_of_nonpos f le_rfl
@[simp, grind =] theorem pathJump_zero (f : ℝ → E) : pathJump f 0 = 0 := by simp [pathJump_def]

/-- If `f` has a left limit `l` at `t > 0`, then `pathLeftLim f t = l`. -/
theorem pathLeftLim_eq_of_tendsto {f : ℝ → E} {t : ℝ} (ht : 0 < t) {l : E}
    (h : Tendsto f (𝓝[<] t) (𝓝 l)) : pathLeftLim f t = l := by
  rw [pathLeftLim_def, ite_eq_right (fun hle ↦ absurd ht (not_lt_of_ge hle))]; exact h.limUnder_eq

/-- If `f` is continuous at `t > 0`, then `pathLeftLim f t = f t`. -/
theorem pathLeftLim_eq_of_continuousAt {f : ℝ → E} {t : ℝ} (ht : 0 < t) (h : ContinuousAt f t) :
    pathLeftLim f t = f t := pathLeftLim_eq_of_tendsto ht (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- A càdlàg path on `[0, ∞)` converges from the left at any `t > 0` to `pathLeftLim f t`. -/
theorem tendsto_pathLeftLim {f : ℝ → E} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 < t) : Tendsto f (𝓝[<] t) (𝓝 (pathLeftLim f t)) := by
  let t' : ℝ≥0 := ⟨t, ht.le⟩; obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t'
  have hmap : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Iio t)); rwa [Real.toNNReal_of_nonneg ht.le] at hc)
      (by filter_upwards [Ioo_mem_nhdsLT ht] with s hs
          change Real.toNNReal s < t'
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2)
  have hft : Tendsto f (𝓝[<] t) (𝓝 l) := (hl.comp hmap).congr'
    (by filter_upwards [Ioo_mem_nhdsLT ht] with s hs; simp [Real.coe_toNNReal s hs.1.le])
  rwa [pathLeftLim_eq_of_tendsto ht hft]

private theorem isCadlag_continuousWithinAt_Ioi {f : ℝ → E}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ioi t) t := by
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Ioi t)); rwa [Real.toNNReal_of_nonneg ht] at hc)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          change t' < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hs.le)]; exact hs)
  exact ((hf.isRightContinuous t').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [Real.coe_toNNReal s (ht.trans hs.le)])

theorem pathLeftLim_neg {f : ℝ → E} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (t : ℝ) :
    pathLeftLim (fun s ↦ -f s) t = -pathLeftLim f t :=
  if ht : t ≤ 0 then by simp [ht]
  else pathLeftLim_eq_of_tendsto (not_le.mp ht) ((tendsto_pathLeftLim hf (not_le.mp ht)).neg)

/-- Every càdlàg Lévy process has almost surely no jump at any fixed time `t ≥ 0`. -/
theorem IsLevyProcess.ae_leftLim_eq [MeasurableSpace E] {P : Measure Ω} {X : ℝ → Ω → E}
    (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ ω ∂P, pathLeftLim (X · ω) t = X t ω := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact ae_of_all _ fun ω ↦ pathLeftLim_zero (X · ω)
  · let s (n : ℕ) : ℝ := t * (1 - ((n : ℝ) + 2)⁻¹)
    have hs_pos (n : ℕ) : 0 < s n :=
      mul_pos hpos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    have hs_lt (n : ℕ) : s n < t := mul_lt_of_lt_one_right hpos (sub_lt_self 1 (by positivity))
    have hs_lim : Tendsto s atTop (𝓝 t) := by
      simpa [s] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul t
    have hnull (ε : ℝ) (hε : 0 < ε) : P {ω | ε < ‖pathLeftLim (X · ω) t - X t ω‖} = 0 := by
      refine measure_mono_null (t := ⋃ N : ℕ, ⋂ n ≥ N, {ω | ε < ‖X (s n) ω - X t ω‖})
        (fun ω (hω : ε < _) ↦ ?_) (measure_iUnion_null fun N ↦ le_antisymm (ge_of_tendsto
          ((h.tendsto_measure_norm_sub_gt ht hε).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
              (.of_forall fun n ↦ (hs_pos n).le)))
          (eventually_atTop.mpr ⟨N, fun n hn ↦ measure_mono fun ω hω ↦ mem_iInter₂.mp hω n hn⟩))
          zero_le)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (((((tendsto_pathLeftLim (f := fun r ↦ X r ω)
        (h.isCadlag ω) hpos).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hs_lim (.of_forall hs_lt))).sub tendsto_const_nhds).norm).eventually (lt_mem_nhds hω))
      exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
    rw [ae_iff]
    exact measure_mono_null
      (t := ⋃ k : ℕ, {ω | ((k : ℝ) + 1)⁻¹ < ‖pathLeftLim (X · ω) t - X t ω‖})
      (fun ω hω ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (norm_sub_pos_iff.mpr hω)
        mem_iUnion.mpr ⟨k, by simpa [one_div] using hk⟩)
      (measure_iUnion_null fun k ↦ hnull _ (by positivity))

/-- Every càdlàg Lévy process is almost surely continuous at any fixed positive time `t > 0`. -/
theorem IsLevyProcess.ae_continuousAt [MeasurableSpace E] {P : Measure Ω} {X : ℝ → Ω → E}
    (h : IsLevyProcess P X) {t : ℝ} (ht : 0 < t) : ∀ᵐ ω ∂P, ContinuousAt (X · ω) t := by
  filter_upwards [h.ae_leftLim_eq ht.le] with ω hω
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, isCadlag_continuousWithinAt_Ioi (f := fun r ↦ X r ω) (h.isCadlag ω) ht.le⟩
  have hlt := tendsto_pathLeftLim (f := fun r ↦ X r ω) (h.isCadlag ω) ht; rwa [hω] at hlt

end LeftLimAndContinuity

section SpectrallyOneSided

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {f : ℝ → ℝ}

/-- A real path is **spectrally positive** if it is càdlàg on `[0, ∞)` and has no negative jumps. -/
def IsSpectrallyPositivePath (f : ℝ → ℝ) : Prop :=
  IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)) ∧ ∀ ⦃t : ℝ⦄, 0 < t → pathLeftLim f t ≤ f t
@[simp, grind =] theorem isSpectrallyPositivePath_iff :
    IsSpectrallyPositivePath f ↔
      IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)) ∧ ∀ ⦃t : ℝ⦄, 0 < t → pathLeftLim f t ≤ f t := Iff.rfl

/-- A real path is **spectrally negative** if it is càdlàg on `[0, ∞)` and has no positive jumps. -/
def IsSpectrallyNegativePath (f : ℝ → ℝ) : Prop :=
  IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)) ∧ ∀ ⦃t : ℝ⦄, 0 < t → f t ≤ pathLeftLim f t
@[simp, grind =] theorem isSpectrallyNegativePath_iff :
    IsSpectrallyNegativePath f ↔
      IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)) ∧ ∀ ⦃t : ℝ⦄, 0 < t → f t ≤ pathLeftLim f t := Iff.rfl

/-- A real càdlàg Lévy process is **spectrally positive** if every path has no negative jumps. -/
def IsSpectrallyPositiveLevyProcess (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  IsLevyProcess P X ∧ ∀ ω, IsSpectrallyPositivePath (X · ω)
@[simp, grind =] theorem isSpectrallyPositiveLevyProcess_iff :
    IsSpectrallyPositiveLevyProcess P X ↔
      IsLevyProcess P X ∧ ∀ ω, IsSpectrallyPositivePath (X · ω) := Iff.rfl

/-- A real càdlàg Lévy process is **spectrally negative** if every path has no positive jumps. -/
def IsSpectrallyNegativeLevyProcess (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  IsLevyProcess P X ∧ ∀ ω, IsSpectrallyNegativePath (X · ω)
@[simp, grind =] theorem isSpectrallyNegativeLevyProcess_iff :
    IsSpectrallyNegativeLevyProcess P X ↔
      IsLevyProcess P X ∧ ∀ ω, IsSpectrallyNegativePath (X · ω) := Iff.rfl

/-- Negation exchanges spectrally positive and spectrally negative paths. -/
theorem isSpectrallyNegativePath_neg_iff :
    IsSpectrallyNegativePath (fun t ↦ -f t) ↔ IsSpectrallyPositivePath f := by
  refine ⟨fun ⟨hc, hj⟩ ↦ ?_, fun ⟨hf, hj⟩ ↦ ⟨hf.continuous_comp continuous_neg, fun t ht ↦ by
    rw [pathLeftLim_neg hf t]; linarith [hj ht]⟩⟩
  have hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)) := by
    simpa [Function.comp_def] using hc.continuous_comp continuous_neg
  exact ⟨hf, fun t ht ↦ by have h1 := hj ht; rw [pathLeftLim_neg hf t] at h1; linarith⟩

/-- Negation exchanges spectrally positive and spectrally negative Lévy processes. -/
theorem isSpectrallyNegativeLevyProcess_neg_iff :
    IsSpectrallyNegativeLevyProcess P (fun t ω ↦ -X t ω) ↔ IsSpectrallyPositiveLevyProcess P X :=
  ⟨fun ⟨hL, hp⟩ ↦ ⟨by simpa using isLevyProcess_neg hL,
      fun ω ↦ isSpectrallyNegativePath_neg_iff.mp (hp ω)⟩,
   fun ⟨hL, hp⟩ ↦ ⟨isLevyProcess_neg hL, fun ω ↦ isSpectrallyNegativePath_neg_iff.mpr (hp ω)⟩⟩

/-- Subtracting linear time preserves spectrally positive Lévy processes. -/
theorem isSpectrallyPositiveLevyProcess_sub_id (h : IsSpectrallyPositiveLevyProcess P X) :
    IsSpectrallyPositiveLevyProcess P (fun t ω ↦ X t ω - t) :=
  ⟨isLevyProcess_sub_id h.1, fun ω ↦ ⟨(isLevyProcess_sub_id h.1).isCadlag ω, fun t ht ↦ by
    have hlim : Tendsto (fun s ↦ X s ω - s) (𝓝[<] t) (𝓝 (pathLeftLim (X · ω) t - t)) :=
      (tendsto_pathLeftLim (f := fun r ↦ X r ω) (h.1.isCadlag ω) ht).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    change pathLeftLim (fun s ↦ X s ω - s) t ≤ X t ω - t
    rw [pathLeftLim_eq_of_tendsto ht hlim]; linarith [(h.2 ω).2 ht]⟩⟩

/-- Reflecting a spectrally positive Lévy process across linear time is spectrally negative. -/
theorem isSpectrallyNegativeLevyProcess_id_sub (h : IsSpectrallyPositiveLevyProcess P X) :
    IsSpectrallyNegativeLevyProcess P (fun t ω ↦ t - X t ω) := by
  simpa [sub_eq_add_neg] using
    isSpectrallyNegativeLevyProcess_neg_iff.mpr (isSpectrallyPositiveLevyProcess_sub_id h)

/-- A **subordinator** is a real càdlàg Lévy process with nondecreasing paths on `[0, ∞)`. -/
def IsSubordinator (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  IsLevyProcess P X ∧ ∀ ω, MonotoneOn (X · ω) (Ici 0)
@[simp, grind =] theorem isSubordinator_iff :
    IsSubordinator P X ↔ IsLevyProcess P X ∧ ∀ ω, MonotoneOn (X · ω) (Ici 0) := Iff.rfl
theorem IsSubordinator.isLevyProcess (h : IsSubordinator P X) : IsLevyProcess P X := h.1
theorem IsSubordinator.monotoneOn (h : IsSubordinator P X) (ω : Ω) :
    MonotoneOn (X · ω) (Ici 0) := h.2 ω

/-- Every subordinator is nonnegative on `[0, ∞)`. -/
theorem IsSubordinator.nonneg (h : IsSubordinator P X) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ X t ω := by rw [← h.1.zero_apply ω]; exact h.2 ω (mem_Ici.mpr le_rfl) ht ht

/-- Every subordinator is a spectrally positive Lévy process. -/
theorem IsSubordinator.isSpectrallyPositiveLevyProcess (h : IsSubordinator P X) :
    IsSpectrallyPositiveLevyProcess P X :=
  ⟨h.1, fun ω ↦ ⟨h.1.isCadlag ω, fun t ht ↦ le_of_tendsto
    (tendsto_pathLeftLim (f := fun r ↦ X r ω) (h.1.isCadlag ω) ht)
    (by filter_upwards [Ioo_mem_nhdsLT ht] with s hs using h.2 ω hs.1.le ht.le hs.2.le)⟩⟩

end SpectrallyOneSided

section ExtremaAndTimeReversal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}

/-- Joint measurability of `(ω, s) ↦ X (max s 0) ω` for a real càdlàg Lévy process. -/
theorem IsLevyProcess.measurable_uncurry (h : IsLevyProcess P X) :
    Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1) := by
  let d (k : ℕ) (s : ℝ) : ℝ := ((⌊(2 : ℝ) ^ k * max s 0⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k (p : Ω × ℝ) ↦ X (d k p.2) p.1)
    (fun k ↦ (measurable_from_prod_countable_left
      (f := fun q : Ω × ℕ ↦ X (((q.2 : ℝ) + 1) / (2 : ℝ) ^ k) q.1)
      fun m : ℕ ↦ h.measurable_eval (show 0 ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ k by positivity)).comp
      (measurable_fst.prodMk (Measurable.nat_floor
        ((measurable_const (a := (2 : ℝ) ^ k)).mul
          (measurable_snd.max (measurable_const (a := (0 : ℝ))))))))
    (tendsto_pi_nhds.mpr fun ⟨ω, s⟩ ↦ ?_)
  have hgt (k : ℕ) : max s 0 < d k s := by
    rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
  have hle (k : ℕ) : d k s ≤ max s 0 + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc d k s = (⌊(2 : ℝ) ^ k * max s 0⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          simp [d, add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * max s 0) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = max s 0 + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  exact (isCadlag_continuousWithinAt_Ioi (f := fun r ↦ X r ω) (h.isCadlag ω)
    (le_max_right s 0)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (max s 0))
        (fun k ↦ (hgt k).le) hle) (.of_forall hgt))

private theorem isCadlag_bdd_Icc {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) : BddAbove (f '' Icc 0 t) ∧ BddBelow (f '' Icc 0 t) := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun s : ℝ≥0 ↦ f (s : ℝ)) '' Icc 0 ⟨t, ht⟩ = f '' Icc 0 t from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.val_nonneg, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd
  exact ⟨hbdd.bddAbove, hbdd.bddBelow⟩

private theorem isCadlag_sSup_Icc_eq_dense {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) {D : Set ℝ} (hDsub : D ⊆ Icc 0 t) (htD : t ∈ D)
    (hDdense : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ t → ∃ u ∈ D, a < u ∧ u < b) :
    sSup (f '' Icc 0 t) = sSup (f '' D) := by
  have hbdd := (isCadlag_bdd_Icc hf ht).1; have hDbdd := hbdd.mono (image_mono hDsub)
  refine le_antisymm (csSup_le ⟨f t, mem_image_of_mem f ⟨ht, le_rfl⟩⟩ ?_)
    (csSup_le_csSup hbdd ⟨f t, mem_image_of_mem f htD⟩ (image_mono hDsub))
  rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_csSup hDbdd (mem_image_of_mem f htD)
  · by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((isCadlag_continuousWithinAt_Ioi hf hs0).tendsto (Ioi_mem_nhds hgt))
    obtain ⟨u, huD, hsu, hub⟩ :=
      hDdense hs0 (lt_min hlt (show s < s + δ by linarith)) (min_le_left _ _)
    exact not_lt_of_ge (le_csSup hDbdd (mem_image_of_mem f huD)) (hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsu)]
      linarith [lt_of_lt_of_le hub (min_le_right _ _)], hsu⟩)

/-- The running supremum `ω ↦ sSup ((X · ω) '' [0, t])` is measurable for every `t ≥ 0`. -/
theorem IsLevyProcess.measurable_sSup_Icc (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω ↦ sSup ((fun s ↦ X s ω) '' Icc 0 t)) := by
  let D : Set ℝ := (range ((↑) : ℚ → ℝ) ∩ Icc 0 t) ∪ {t}
  have hDsub : D ⊆ Icc 0 t :=
    union_subset inter_subset_right (singleton_subset_iff.mpr ⟨ht, le_rfl⟩)
  have htD : t ∈ D := Or.inr rfl
  have hDdense : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ t → ∃ u ∈ D, a < u ∧ u < b := fun a b ha hab hb ↦
    let ⟨q, h1, h2⟩ := exists_rat_btwn hab
    ⟨q, Or.inl ⟨mem_range_self q, ha.trans h1.le, h2.le.trans hb⟩, h1, h2⟩
  have hDcnt : D.Countable :=
    ((countable_range _).mono inter_subset_left).union (countable_singleton t)
  obtain ⟨d, hd⟩ := hDcnt.exists_eq_range ⟨t, htD⟩
  simp_rw [fun ω ↦ isCadlag_sSup_Icc_eq_dense
    (f := fun r ↦ X r ω) (h.isCadlag ω) ht hDsub htD hDdense]
  refine measurable_of_Iic fun a ↦ ?_
  rw [show (fun ω ↦ sSup ((fun s ↦ X s ω) '' D)) ⁻¹' Iic a = ⋂ n : ℕ, {ω | X (d n) ω ≤ a} by
    ext ω; rw [mem_preimage, mem_Iic,
      csSup_le_iff ((isCadlag_bdd_Icc (f := fun r ↦ X r ω) (h.isCadlag ω) ht).1.mono
        (image_mono hDsub)) ⟨X t ω, mem_image_of_mem _ htD⟩,
      forall_mem_image, hd, forall_mem_range]; simp only [mem_iInter, mem_ofPred_eq]]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_le (h.measurable_eval (hDsub (hd.symm ▸ mem_range_self n)).1) measurable_const

open scoped Pointwise in
/-- The running infimum `ω ↦ sInf ((X · ω) '' [0, t])` is measurable for every `t ≥ 0`. -/
theorem IsLevyProcess.measurable_sInf_Icc (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω ↦ sInf ((fun s ↦ X s ω) '' Icc 0 t)) := by
  rw [show (fun ω ↦ sInf ((fun s ↦ X s ω) '' Icc 0 t)) =
      fun ω ↦ -sSup ((fun s ↦ -X s ω) '' Icc 0 t) by
    ext ω; rw [show (fun s ↦ -X s ω) '' Icc 0 t = -((fun s ↦ X s ω) '' Icc 0 t) by
      ext y; simp only [mem_image, Set.mem_neg]
      exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by linarith⟩, fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by linarith⟩⟩,
      Real.sSup_neg, neg_neg]]
  exact ((isLevyProcess_neg h).measurable_sSup_Icc ht).neg

private theorem fin_sum_sub_telescope {N : ℕ} (a : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val), (a i.succ - a i.castSucc) =
      a k - a 0 := by
  suffices h : ∀ r (hr : r ≤ N),
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < r), (a i.succ - a i.castSucc) =
        a ⟨r, Nat.lt_succ_of_le hr⟩ - a 0 from h k.val (Nat.lt_succ_iff.mp k.isLt)
  intro r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    rw [show Finset.univ.filter (fun i : Fin N ↦ i.val < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin N ↦ i.val < r)) by
      ext i; simp [le_iff_lt_or_eq, Fin.ext_iff, or_comm],
      Finset.sum_insert (by simp), ih (Nat.le_of_lt hr)]
    exact by change (a ⟨r + 1, _⟩ - a ⟨r, _⟩) + (a ⟨r, _⟩ - a 0) = _; ring

private theorem tendsto_measure_dyadicSup [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {t : ℝ}
    (hpos : 0 < t) (hYcad : ∀ ω, IsCadlag (fun s : ℝ≥0 ↦ Y (s : ℝ) ω))
    (hYm : ∀ ⦃s : ℝ⦄, 0 ≤ s → Measurable (Y s)) (a : ℝ) :
    Tendsto (fun m : ℕ ↦ P {ω | Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (2 ^ m + 1) ↦ Y ((k.val : ℝ) / (2 ^ m : ℝ) * t) ω) ≤ a})
      atTop (𝓝 (P {ω | sSup ((fun s ↦ Y s ω) '' Icc 0 t) ≤ a})) := by
  let g (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := (k.val : ℝ) / (2 ^ m : ℝ) * t
  let D : Set ℝ := ⋃ m : ℕ, range (g m)
  have hDsub : D ⊆ Icc 0 t := iUnion_subset fun m ↦ range_subset_iff.mpr fun k ↦
    ⟨by positivity, by
      have hk : (k.val : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      nlinarith [(div_le_one (by positivity : (0 : ℝ) < (2 ^ m : ℝ))).mpr hk]⟩
  have hDdense : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < y → y ≤ t → ∃ u ∈ D, x < u ∧ u < y := by
    intro x y hx hxy hy; obtain ⟨m, hm⟩ := exists_nat_gt (t / (y - x))
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hstep : t / (2 : ℝ) ^ m < y - x := (div_lt_iff₀ h2m).mpr <| by
      have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hxy)).mp hm, sub_pos.mpr hxy]
    let k : ℕ := ⌊(2 : ℝ) ^ m * x / t⌋₊ + 1
    have hkx : x < (k : ℝ) / (2 : ℝ) ^ m * t := by
      have h1 : (2 : ℝ) ^ m * x < (k : ℝ) * t := (div_lt_iff₀ hpos).mp
        (by simpa [k] using Nat.lt_floor_add_one ((2 : ℝ) ^ m * x / t))
      rw [div_mul_eq_mul_div, lt_div_iff₀ h2m]; linarith
    have hky : (k : ℝ) / (2 : ℝ) ^ m * t < y := by
      have h2 : (⌊(2 : ℝ) ^ m * x / t⌋₊ : ℝ) / (2 : ℝ) ^ m * t ≤ x :=
        calc _ ≤ ((2 : ℝ) ^ m * x / t) / (2 : ℝ) ^ m * t := by
              gcongr; exact Nat.floor_le (by positivity)
          _ = x := by field_simp
      rw [show (k : ℝ) / (2 : ℝ) ^ m * t =
        (⌊(2 : ℝ) ^ m * x / t⌋₊ : ℝ) / (2 : ℝ) ^ m * t + t / (2 : ℝ) ^ m by
        simp only [k, Nat.cast_add, Nat.cast_one]; ring]; linarith
    have hk_le : k ≤ 2 ^ m := Nat.le_of_lt (by
      exact_mod_cast (div_lt_one h2m).mp
        (show (k : ℝ) / (2 : ℝ) ^ m < 1 by nlinarith [hky.trans_le hy]))
    exact ⟨_, mem_iUnion.mpr ⟨m, mem_range_self ⟨k, Nat.lt_succ_of_le hk_le⟩⟩, hkx, hky⟩
  have htD : t ∈ D := mem_iUnion.mpr ⟨0, ⟨1, by simp [g]⟩⟩
  have hmono (ω) : Monotone (fun m : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 ^ m + 1) ↦ Y (g m k) ω) :=
    monotone_nat_of_le_succ fun m ↦ Finset.sup'_le _ _ fun k _ ↦ by
      let k' : Fin (2 ^ (m + 1) + 1) := ⟨2 * k.val, by omega⟩
      rw [show g m k = g (m + 1) k' by
        simp only [g, k', pow_succ, Nat.cast_mul, Nat.cast_ofNat]; field_simp]
      exact Finset.le_sup' (fun j ↦ Y (g (m + 1) j) ω) (Finset.mem_univ k')
  rw [show {ω | sSup ((fun s ↦ Y s ω) '' Icc 0 t) ≤ a} =
      ⋂ m : ℕ, {ω | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ Y (g m k) ω) ≤ a} by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    rw [isCadlag_sSup_Icc_eq_dense (f := fun r ↦ Y r ω) (hYcad ω) hpos.le hDsub htD hDdense,
      csSup_le_iff ((isCadlag_bdd_Icc (f := fun r ↦ Y r ω) (hYcad ω) hpos.le).1.mono
        (image_mono hDsub)) ⟨Y t ω, mem_image_of_mem _ htD⟩, forall_mem_image]
    simp only [D, mem_iUnion, mem_range, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
    exact ⟨fun h1 m k ↦ @h1 (g m k) ⟨m, k, rfl⟩, fun h1 _ ⟨m, k, hx⟩ ↦ hx ▸ h1 m k⟩]
  exact tendsto_measure_iInter_atTop (μ := P)
    (fun m ↦ ((by
      convert Finset.measurable_sup' Finset.univ_nonempty (f := fun k ω ↦ Y (g m k) ω)
        (fun k _ ↦ hYm (by positivity)) using 1; ext ω; simp :
      Measurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ Y (g m k) ω))
        measurableSet_Iic).nullMeasurableSet)
    (fun _ _ hmn ω hω ↦ le_trans (hmono ω hmn) hω) ⟨0, measure_ne_top P _⟩

/-- **Time-reversal duality for running suprema**: for a real càdlàg Lévy process `X` and `t ≥ 0`,
`sup_{0 ≤ s ≤ t} (X t - X s)` has the same distribution as `sup_{0 ≤ s ≤ t} X s`. -/
theorem IsLevyProcess.identDistrib_sSup_sub_eq_sSup (h : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ sSup ((fun s ↦ X t ω - X s ω) '' Icc 0 t))
      (fun ω ↦ sSup ((fun s ↦ X s ω) '' Icc 0 t)) P P := by
  have hP := h.isProbabilityMeasure; have hMmeas := h.measurable_sSup_Icc ht
  have hM'meas : Measurable (fun ω ↦ sSup ((fun s ↦ X t ω - X s ω) '' Icc 0 t)) := by
    rw [show (fun ω ↦ sSup ((fun s ↦ X t ω - X s ω) '' Icc 0 t)) =
        fun ω ↦ X t ω - sInf ((fun s ↦ X s ω) '' Icc 0 t) by
      ext ω; have hbdd := isCadlag_bdd_Icc (f := fun r ↦ X r ω) (h.isCadlag ω) ht
      refine le_antisymm (csSup_le ⟨X t ω - X 0 ω, mem_image_of_mem _ ⟨le_rfl, ht⟩⟩
          fun _ ⟨s, hs, hy⟩ ↦ hy ▸ sub_le_sub_left (csInf_le hbdd.2 (mem_image_of_mem _ hs)) _) ?_
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine le_csInf ⟨X 0 ω, mem_image_of_mem _ ⟨le_rfl, ht⟩⟩ fun _ ⟨s, hs, hy⟩ ↦ ?_
      have hbdd' := (isCadlag_bdd_Icc (f := fun r ↦ X t ω - X r ω)
        ((h.isCadlag ω).continuous_comp (continuous_const.sub continuous_id)) ht).1
      linarith [hy, le_csSup hbdd' (mem_image_of_mem (fun r ↦ X t ω - X r ω) hs)]]
    exact (h.measurable_eval ht).sub (h.measurable_sInf_Icc ht)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [show (fun ω ↦ sSup ((fun s ↦ X 0 ω - X s ω) '' Icc 0 0)) =
      (fun ω ↦ sSup ((fun s ↦ X s ω) '' Icc 0 0)) by ext ω; simp [h.zero_apply ω]]
    exact IdentDistrib.refl hMmeas.aemeasurable
  · let g (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := (k.val : ℝ) / (2 ^ m : ℝ) * t
    have hstep (m : ℕ) : IdentDistrib
        (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ X t ω - X (g m k) ω)
        (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ X (g m k) ω) P P := by
      let N := 2 ^ m; let τ : Fin (N + 1) → ℝ≥0 := fun k ↦ ⟨g m k, by positivity⟩
      have hτ : Monotone τ := fun i j hij ↦ by
        change g m i ≤ g m j
        have : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
        dsimp only [g]; gcongr
      let Δ (ω : Ω) (i : Fin N) : ℝ := X (g m i.succ) ω - X (g m i.castSucc) ω
      have hind := h.hasIndepIncrements N τ hτ
      have hlaw (i : Fin N) : HasLaw (fun ω ↦ Δ ω i) (P.map (X (t / (N : ℝ)))) P := by
        have hid := h.identDistrib_sub (by positivity) (hτ (Fin.castSucc_le_succ i))
        rw [show g m i.succ - g m i.castSucc = t / (N : ℝ) by
          simp only [g, N, Fin.val_succ, Fin.val_castSucc]; push_cast; field_simp; ring] at hid
        exact ⟨hid.aemeasurable_fst, hid.map_eq⟩
      have hΔid : IdentDistrib (fun ω i ↦ Δ ω (Fin.rev i)) Δ P P :=
        ((hind.precomp Fin.rev_injective).hasLaw_pi fun i ↦ hlaw (Fin.rev i)).identDistrib
          (hind.hasLaw_pi hlaw)
      let Φ (v : Fin N → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val), v i
      have hΦm : Measurable Φ := by
        convert Finset.measurable_sup' Finset.univ_nonempty
          (f := fun (k : Fin (N + 1)) (v : Fin N → ℝ) ↦
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val), v i)
          (fun k _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i) using 1
        ext v; simp [Φ]
      have hΦΔ (ω : Ω) : Φ (Δ ω) = Finset.univ.sup' Finset.univ_nonempty fun k ↦ X (g m k) ω :=
        Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ by
          simpa [Δ, g, h.zero_apply ω] using fin_sum_sub_telescope (fun j ↦ X (g m j) ω) k
      have hΦrev (ω : Ω) : Φ (fun i ↦ Δ ω (Fin.rev i)) =
          Finset.univ.sup' Finset.univ_nonempty fun k ↦ X t ω - X (g m k) ω := by
        let a (j : Fin (N + 1)) : ℝ := -X (g m (Fin.rev j)) ω
        have hsum (k : Fin (N + 1)) :
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val), Δ ω (Fin.rev i) =
              X t ω - X (g m (Fin.rev k)) ω := by
          have hinc (i : Fin N) : Δ ω (Fin.rev i) = a i.succ - a i.castSucc := by
            have h1 : Fin.rev i.succ = (Fin.rev i).castSucc := by ext; simp [Fin.val_rev]
            have h2 : Fin.rev i.castSucc = (Fin.rev i).succ := by ext; simp [Fin.val_rev]; omega
            simp only [Δ, a, h1, h2]; ring
          simp_rw [hinc]; rw [fin_sum_sub_telescope a k]; simp [a, g, N]; ring
        refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
          rw [hsum k]; exact Finset.le_sup' (fun j ↦ X t ω - X (g m j) ω) (Finset.mem_univ _))
          (Finset.sup'_le _ _ fun k _ ↦ by
            have hk := hsum (Fin.rev k); rw [Fin.rev_rev] at hk; rw [← hk]
            exact Finset.le_sup' (fun l : Fin (N + 1) ↦
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < l.val), Δ ω (Fin.rev i))
              (Finset.mem_univ _))
      simpa only [Function.comp_def, hΦrev, hΦΔ] using hΔid.comp hΦm
    refine ⟨hM'meas.aemeasurable, hMmeas.aemeasurable, Measure.ext_of_Iic _ _ fun a ↦ ?_⟩
    rw [Measure.map_apply hM'meas measurableSet_Iic, Measure.map_apply hMmeas measurableSet_Iic]
    exact tendsto_nhds_unique
      (tendsto_measure_dyadicSup (Y := fun s ω ↦ X t ω - X s ω) hpos
        (fun ω ↦ (h.isCadlag ω).continuous_comp (continuous_const.sub continuous_id))
        (fun _ hs ↦ (h.measurable_eval ht).sub (h.measurable_eval hs)) a)
      ((tendsto_measure_dyadicSup (Y := X) hpos h.isCadlag
          (fun _ hs ↦ h.measurable_eval hs) a).congr
        fun m ↦ ((hstep m).measure_preimage_eq measurableSet_Iic).symm)

end ExtremaAndTimeReversal

section LevyMeasureDef

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A measure `Q` on `E` is a **Lévy measure** if `Q {0} = 0` and `∫⁻ x, min (‖x‖ ^ 2) 1 dQ < ∞`. -/
def IsLevyMeasure (Q : Measure E) : Prop :=
  Q {0} = 0 ∧ ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q < ∞
@[simp, grind =] theorem isLevyMeasure_iff {Q : Measure E} :
    IsLevyMeasure Q ↔ Q {0} = 0 ∧ ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q < ∞ := Iff.rfl

/-- A Lévy measure `Q` has **finite variation** if `∫⁻ x, min ‖x‖ 1 dQ < ∞`. -/
def IsFiniteVariationLevyMeasure (Q : Measure E) : Prop :=
  IsLevyMeasure Q ∧ ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂Q < ∞
@[simp, grind =] theorem isFiniteVariationLevyMeasure_iff {Q : Measure E} :
    IsFiniteVariationLevyMeasure Q ↔
      IsLevyMeasure Q ∧ ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂Q < ∞ := Iff.rfl

/-- A real Lévy measure is **spectrally positive** if it puts zero mass on `(-∞, 0]`. -/
def IsSpectrallyPositiveLevyMeasure (Q : Measure ℝ) : Prop := IsLevyMeasure Q ∧ Q (Iic 0) = 0
@[simp, grind =] theorem isSpectrallyPositiveLevyMeasure_iff {Q : Measure ℝ} :
    IsSpectrallyPositiveLevyMeasure Q ↔ IsLevyMeasure Q ∧ Q (Iic 0) = 0 := Iff.rfl

/-- A real Lévy measure is **spectrally negative** if it puts zero mass on `[0, ∞)`. -/
def IsSpectrallyNegativeLevyMeasure (Q : Measure ℝ) : Prop := IsLevyMeasure Q ∧ Q (Ici 0) = 0
@[simp, grind =] theorem isSpectrallyNegativeLevyMeasure_iff {Q : Measure ℝ} :
    IsSpectrallyNegativeLevyMeasure Q ↔ IsLevyMeasure Q ∧ Q (Ici 0) = 0 := Iff.rfl

/-- A **subordinator Lévy measure** is spectrally positive and integrates `x` on `(0, 1)`. -/
def IsSubordinatorLevyMeasure (Q : Measure ℝ) : Prop :=
  IsSpectrallyPositiveLevyMeasure Q ∧ ∫⁻ x in Ioo 0 1, ENNReal.ofReal x ∂Q < ∞
@[simp, grind =] theorem isSubordinatorLevyMeasure_iff {Q : Measure ℝ} :
    IsSubordinatorLevyMeasure Q ↔
      IsSpectrallyPositiveLevyMeasure Q ∧ ∫⁻ x in Ioo 0 1, ENNReal.ofReal x ∂Q < ∞ := Iff.rfl

/-- Every Lévy measure assigns finite mass to the exterior of any positive-radius ball. -/
theorem IsLevyMeasure.measure_norm_ge_lt_top [OpensMeasurableSpace E] {Q : Measure E}
    (hQ : IsLevyMeasure Q) {r : ℝ} (hr : 0 < r) : Q {x | r ≤ ‖x‖} < ∞ := by
  have hc_ne : ENNReal.ofReal (min (r ^ 2) 1) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [lt_min (sq_pos_of_pos hr) zero_lt_one]
  have hle : ENNReal.ofReal (min (r ^ 2) 1) * Q {x | r ≤ ‖x‖} ≤
      ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q := by
    rw [← lintegral_indicator_const (measurableSet_le measurable_const continuous_norm.measurable)]
    exact lintegral_mono fun x ↦ by
      by_cases hx : x ∈ {x : E | r ≤ ‖x‖}
      · rw [indicator_of_mem hx]; have hx' : r ≤ ‖x‖ := hx
        exact ENNReal.ofReal_le_ofReal (min_le_min_right 1 (by nlinarith))
      · rw [indicator_of_notMem hx]; exact zero_le
  exact lt_top_iff_ne_top.mpr fun htop ↦
    not_lt_of_ge (by rwa [htop, ENNReal.mul_top hc_ne] at hle) hQ.2

/-- Every Lévy measure on a normed group with open sets measurable is `σ`-finite. -/
theorem sigmaFinite_of_isLevyMeasure [OpensMeasurableSpace E] {Q : Measure E}
    (hQ : IsLevyMeasure Q) : SigmaFinite Q :=
  ⟨⟨{ set := fun n : ℕ ↦ {0} ∪ {x : E | ((n : ℝ) + 1)⁻¹ ≤ ‖x‖}, set_mem := fun _ ↦ trivial
      finite := fun n ↦ (measure_union_le _ _).trans_lt (by
        rw [hQ.1, zero_add]; exact hQ.measure_norm_ge_lt_top (by positivity))
      spanning := by
        ext x; simp only [mem_iUnion, mem_union, mem_singleton_iff, mem_ofPred_eq, mem_univ,
          iff_true]
        by_cases hx : x = 0
        · exact ⟨0, Or.inl hx⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
          exact ⟨n, Or.inr (by simpa [one_div] using hn.le)⟩ }⟩⟩

/-- A real measure is a subordinator Lévy measure iff it is spectrally positive of finite variation.
-/
theorem isSubordinatorLevyMeasure_iff_finiteVariation {Q : Measure ℝ} :
    IsSubordinatorLevyMeasure Q ↔
      IsSpectrallyPositiveLevyMeasure Q ∧ IsFiniteVariationLevyMeasure Q := by
  have hioo : ∫⁻ x in Ioo 0 1, ENNReal.ofReal x ∂Q =
      ∫⁻ x in Ioo 0 1, ENNReal.ofReal (min ‖x‖ 1) ∂Q :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos hx.1, min_eq_left hx.2.le]
  refine ⟨fun ⟨hsp, hint⟩ ↦ ⟨hsp, hsp.1, ?_⟩,
    fun ⟨hsp, _, hfv⟩ ↦ ⟨hsp, hioo ▸ (setLIntegral_le_lintegral _ _).trans_lt hfv⟩⟩
  have hge1 : Q (Ici 1) < ∞ := (measure_mono (show Ici (1 : ℝ) ⊆ {x | 1 ≤ ‖x‖} from fun x hx ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx)).trans_lt
    (hsp.1.measure_norm_ge_lt_top zero_lt_one)
  rw [← Measure.restrict_univ (μ := Q), show (univ : Set ℝ) = Iic 0 ∪ (Ioo 0 1 ∪ Ici 1) by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
    by_cases h0 : x ≤ 0
    · exact Or.inl h0
    · exact if h1 : x < 1 then Or.inr (Or.inl ⟨not_le.mp h0, h1⟩)
        else Or.inr (Or.inr (not_lt.mp h1))]
  refine ((lintegral_union_le _ _ _).trans
    (add_le_add le_rfl (lintegral_union_le _ _ _))).trans_lt ?_
  rw [Measure.restrict_eq_zero.mpr hsp.2, lintegral_zero_measure, zero_add, ← hioo,
    setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx), min_eq_right hx,
        ENNReal.ofReal_one]]
  simpa using ENNReal.add_lt_top.mpr ⟨hint, hge1⟩

end LevyMeasureDef

section SpatialSliceAndIto

variable {Ω E : Type*} [MeasurableSpace E]

private theorem prod_restrict_fst (μ : Measure ℝ) [SFinite μ] (Q : Measure E) [SFinite Q]
    (I : Set ℝ) : (μ.prod Q).restrict (I ×ˢ univ) = (μ.restrict I).prod Q := by
  simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ := μ) (ν := Q) I univ).symm

/-- Spatial projection of a time-space random measure `N` restricted to a time set `I : Set ℝ`. -/
def spatialSliceMeasure (N : Ω → Measure (ℝ × E)) (I : Set ℝ) (ω : Ω) : Measure E :=
  Measure.map Prod.snd ((N ω).restrict (I ×ˢ univ))
theorem spatialSliceMeasure_def (N : Ω → Measure (ℝ × E)) (I : Set ℝ) (ω : Ω) :
    spatialSliceMeasure N I ω = Measure.map Prod.snd ((N ω).restrict (I ×ˢ univ)) := rfl

/-- Evaluating `spatialSliceMeasure N I ω` on a measurable set `U` yields `N ω (I ×ˢ U)`. -/
@[simp, grind =] theorem spatialSliceMeasure_apply (N : Ω → Measure (ℝ × E)) (I : Set ℝ) (ω : Ω)
    {U : Set E} (hU : MeasurableSet U) : spatialSliceMeasure N I ω U = N ω (I ×ˢ U) := by
  rw [spatialSliceMeasure_def, Measure.map_apply measurable_snd hU,
    Measure.restrict_apply (measurable_snd hU)]
  congr 1; ext ⟨t, x⟩; simp [and_comm]

/-- Expected Lebesgue integral against the spatial slice of a homogeneous PRM over `[s, t]`. -/
theorem lintegral_spatialSliceMeasure_Icc_eq [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × E)} {Q : Measure E} [SigmaFinite Q]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume.restrict (Ioi 0)).prod Q))
    {s t : ℝ} (hs : 0 ≤ s) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂spatialSliceMeasure N (Icc s t) ω ∂P =
      ENNReal.ofReal (t - s) * ∫⁻ x, f x ∂Q := by
  let Λ : Measure (ℝ × E) := (volume.restrict (Ioi 0)).prod Q
  have hP := hN.isProbabilityMeasure
  have hmap : P.map N = Λ.poissonLaw := by
    simpa using (hN.identDistrib (Measure.isPoissonRandomMeasure_poissonLaw Λ)).map_eq
  let g : ℝ × E → ℝ≥0∞ := (Icc s t ×ˢ univ).indicator (fun p ↦ f p.2)
  have hg : Measurable g := (hf.comp measurable_snd).indicator (measurableSet_Icc.prod .univ)
  simp_rw [(fun ω ↦ by rw [spatialSliceMeasure_def, lintegral_map hf measurable_snd,
    ← lintegral_indicator (measurableSet_Icc.prod .univ)] :
    ∀ ω, ∫⁻ x, f x ∂spatialSliceMeasure N (Icc s t) ω = ∫⁻ p, g p ∂(N ω))]
  rw [← lintegral_map (Measure.measurable_lintegral hg) hN.measurable, hmap,
    ← Measure.lintegral_join hg.aemeasurable, Measure.join_poissonLaw,
    lintegral_indicator (measurableSet_Icc.prod .univ), prod_restrict_fst,
    lintegral_prod (fun p : ℝ × E ↦ f p.2) (hf.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [mul_comm]; congr 1; rw [Measure.restrict_apply measurableSet_Icc]
  exact le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_Icc)
    (Real.volume_Ioc.symm.trans_le (measure_mono fun x hx ↦ ⟨⟨hx.1.le, hx.2⟩, hs.trans_lt hx.1⟩))

/-- **Lévy–Itô decomposition** of a càdlàg Lévy process `X` into drift `t • a`, a centered
Gaussian continuous Lévy (Wiener) process `B`, the $L^2$-limit `M` of compensated small-jump
integrals, and large jumps driven by a homogeneous PRM `N` with intensity `dt ⊗ Q`. -/
def IsLevyItoDecomposition [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (X B M : ℝ → Ω → E) (N : Ω → Measure (ℝ × E)) (Q : Measure E) (a : E) : Prop :=
  IsLevyProcess P X ∧ IsLevyProcess P B ∧ (∀ ω, Continuous (fun t : ℝ≥0 ↦ B (t : ℝ) ω)) ∧
    (∀ ξ : E →L[ℝ] ℝ, ∃ σ : ℝ≥0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
      P.map (fun ω ↦ ξ (B t ω)) = gaussianReal 0 (Real.toNNReal (t * (σ : ℝ) ^ 2))) ∧
    IsLevyProcess P M ∧ IsLevyMeasure Q ∧
    TauCeti.Probability.IsPoissonRandomMeasure P N ((volume.restrict (Ioi 0)).prod Q) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t →
      Tendsto (fun ε : ℝ ↦ ∫⁻ ω, (‖M t ω -
          ((∫ x in {x : E | ε ≤ ‖x‖ ∧ ‖x‖ < 1}, x ∂spatialSliceMeasure N (Ioc 0 t) ω) -
            t • ∫ x in {x : E | ε ≤ ‖x‖ ∧ ‖x‖ < 1}, x ∂Q)‖ₑ) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P,
      X t ω = t • a + B t ω + M t ω +
        ∫ x in {x : E | 1 ≤ ‖x‖}, x ∂spatialSliceMeasure N (Ioc 0 t) ω
@[simp, grind =] theorem isLevyItoDecomposition_iff [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {X B M : ℝ → Ω → E} {N : Ω → Measure (ℝ × E)}
    {Q : Measure E} {a : E} :
    IsLevyItoDecomposition P X B M N Q a ↔
      IsLevyProcess P X ∧ IsLevyProcess P B ∧ (∀ ω, Continuous (fun t : ℝ≥0 ↦ B (t : ℝ) ω)) ∧
        (∀ ξ : E →L[ℝ] ℝ, ∃ σ : ℝ≥0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
          P.map (fun ω ↦ ξ (B t ω)) = gaussianReal 0 (Real.toNNReal (t * (σ : ℝ) ^ 2))) ∧
        IsLevyProcess P M ∧ IsLevyMeasure Q ∧
        TauCeti.Probability.IsPoissonRandomMeasure P N ((volume.restrict (Ioi 0)).prod Q) ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t →
          Tendsto (fun ε : ℝ ↦ ∫⁻ ω, (‖M t ω -
              ((∫ x in {x : E | ε ≤ ‖x‖ ∧ ‖x‖ < 1}, x ∂spatialSliceMeasure N (Ioc 0 t) ω) -
                t • ∫ x in {x : E | ε ≤ ‖x‖ ∧ ‖x‖ < 1}, x ∂Q)‖ₑ) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0)) ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P,
          X t ω = t • a + B t ω + M t ω +
            ∫ x in {x : E | 1 ≤ ‖x‖}, x ∂spatialSliceMeasure N (Ioc 0 t) ω := Iff.rfl

end SpatialSliceAndIto

section CanonicalSubordinator

private abbrev prmGood (ω : Measure (ℝ × ℝ)) : Prop :=
  ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞

private theorem one_sub_exp_neg_le_min (y : ℝ) : 1 - Real.exp (-y) ≤ min y 1 :=
  le_min (by linarith [Real.add_one_le_exp (-y)]) (by linarith [Real.exp_pos (-y)])

private theorem integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hnn : ∀ ω, 0 ≤ f ω)
    {c : ℝ} (hc : 0 ≤ c) : Integrable (fun ω ↦ Real.exp (-c * f ω)) P :=
  Integrable.of_bound
    (Real.continuous_exp.measurable.comp (measurable_const.mul hf)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith [hnn ω])

private theorem integrable_min_one {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q) :
    Integrable (fun x : ℝ ↦ min x 1) (Q.restrict (Ioi 0)) :=
  ⟨(continuous_id.min continuous_const).aestronglyMeasurable, by
    rw [HasFiniteIntegral]
    exact (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [Real.eNorm_eq_ofReal (le_min hx.le zero_le_one), Real.norm_eq_abs, abs_of_pos hx])
      |>.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt
        (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2.2)⟩

private theorem integrable_one_sub_exp_neg_mul {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) (Q.restrict (Ioi 0)) := by
  refine ((integrable_min_one hQ).const_mul (max lam 1)).mono'
    ((continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))),
    neg_mul]
  refine (one_sub_exp_neg_le_min (lam * x)).trans ?_
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_left hx1]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
  · rw [min_eq_right hx1, mul_one]; exact (min_le_right _ _).trans (le_max_right _ _)

private theorem measurable_prmJumpSum_set {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in A, ENNReal.ofReal p.2 ∂ω) := by
  have hm := Measure.measurable_lintegral
    (f := A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2))
    ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hA)
  convert hm using 1; ext ω; exact (lintegral_indicator hA _).symm

/-- Canonical pure-jump subordinator on `Measure (ℝ × ℝ)` associated to a Lévy measure `Q`. -/
def prmSubordinator (Q : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ := by
  classical exact if IsSubordinatorLevyMeasure Q ∧ 0 ≤ t ∧
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ then
    (∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω).toReal else 0
theorem prmSubordinator_def (Q : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    prmSubordinator Q t ω = by
      classical exact if IsSubordinatorLevyMeasure Q ∧ 0 ≤ t ∧
          ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ then
        (∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω).toReal else 0 := rfl

private theorem prmSubordinator_of_good {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {t : ℝ} (ht : 0 ≤ t) {ω : Measure (ℝ × ℝ)} (hω : prmGood ω) :
    prmSubordinator Q t ω = (∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω).toReal := by
  classical rw [prmSubordinator_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hQ, ht, hω⟩ hc]

private theorem prmSubordinator_of_not_good {Q : Measure ℝ} {t : ℝ} {ω : Measure (ℝ × ℝ)}
    (hω : ¬ prmGood ω) : prmSubordinator Q t ω = 0 := by
  classical rw [prmSubordinator_def, ite_eq_right fun hc ↦ absurd hc.2.2 hω]

private theorem measurable_prmSubordinator {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {t : ℝ} (ht : 0 ≤ t) : Measurable (prmSubordinator Q t) := by
  have hS : MeasurableSet {ω | prmGood ω} := by
    rw [show {ω | prmGood ω} = ⋂ n : ℕ, {ω | ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ),
        ENNReal.ofReal p.2 ∂ω < ∞} by ext; simp [prmGood]]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt
      (measurable_prmJumpSum_set (measurableSet_Ioc.prod measurableSet_Ioi)) measurable_const
  rw [show prmSubordinator Q t = {ω | prmGood ω}.indicator
      (fun ω ↦ (∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω).toReal) by
    ext ω; by_cases hω : prmGood ω
    · rw [prmSubordinator_of_good hQ ht hω, indicator_of_mem hω]
    · rw [prmSubordinator_of_not_good hω, indicator_of_notMem hω]]
  exact (measurable_prmJumpSum_set (measurableSet_Ioc.prod measurableSet_Ioi)).ennreal_toReal
    |>.indicator hS

private theorem expNeg_ofReal_eq {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-y)) := by
  rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.expNeg_coe,
    show ((ENNReal.ofReal y).toNNReal : ℝ) = y from ENNReal.toReal_ofReal hy]; rfl

private theorem laplaceFunctional_Ioc_Ioi {Q : Measure ℝ} [SigmaFinite Q]
    (hQ : IsSubordinatorLevyMeasure Q) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    ∫⁻ ω, ENNReal.expNeg (ENNReal.ofReal lam * ∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw =
      ENNReal.ofReal (Real.exp (-t * ∫ x in Ioi 0, (1 - Real.exp (-lam * x)) ∂Q)) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod Q
  have hI : MeasurableSet (Ioc 0 t ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioc.prod measurableSet_Ioi
  let f : ℝ × ℝ → ℝ≥0∞ := (Ioc 0 t ×ˢ Ioi 0).indicator (fun p ↦ ENNReal.ofReal (lam * p.2))
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).indicator hI
  have hlhs : ∫⁻ ω, ENNReal.expNeg (ENNReal.ofReal lam * ∫⁻ p in Ioc 0 t ×ˢ Ioi 0,
      ENNReal.ofReal p.2 ∂ω) ∂Λ.poissonLaw = Λ.poissonLaw.laplaceFunctional id f := by
    rw [Measure.laplaceFunctional_def]
    refine lintegral_congr fun ω ↦ congrArg (fun z : ℝ≥0 ↦ (z : ℝ≥0∞)) (congrArg ENNReal.expNeg ?_)
    rw [lintegral_indicator hI, id_eq,
      ← lintegral_const_mul _ (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (by fun_prop)]
    exact (setLIntegral_congr_fun hI fun _ _ ↦ ENNReal.ofReal_mul hlam).symm
  rw [hlhs, Measure.laplaceFunctional_poissonLaw Λ hf,
    show (fun p : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) =
        (Ioc 0 t ×ˢ Ioi 0).indicator (fun p ↦ ENNReal.ofReal (1 - Real.exp (-lam * p.2))) by
      ext p; by_cases hp : p ∈ Ioc 0 t ×ˢ Ioi 0
      · simp only [f, indicator_of_mem hp, expNeg_ofReal_eq (mul_nonneg hlam hp.2.le),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), neg_mul]
      · simp [f, indicator_of_notMem hp],
    lintegral_indicator hI, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 - Real.exp (-lam * p.2))) (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
  have hnn : ∀ᵐ x ∂Q.restrict (Ioi 0), 0 ≤ 1 - Real.exp (-lam * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))
  rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal (integrable_one_sub_exp_neg_mul hQ hlam) hnn,
    ← ENNReal.ofReal_mul ht, expNeg_ofReal_eq (mul_nonneg ht (integral_nonneg_of_ae hnn)), neg_mul]

private theorem ae_prmGood {Q : Measure ℝ} [SigmaFinite Q] (hQ : IsSubordinatorLevyMeasure Q) :
    ∀ᵐ ω ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw, prmGood ω := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  rw [ae_all_iff]; intro n
  let S (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω
  have hSm : MeasurableSet {ω | S ω < ∞} := measurableSet_lt
    (measurable_prmJumpSum_set (measurableSet_Ioc.prod measurableSet_Ioi)) measurable_const
  let c (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x in Ioi 0, (1 - Real.exp (-c k * x)) ∂Q) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun k x ↦ 1 - Real.exp (-c k * x))
      (f := fun _ ↦ (0 : ℝ)) (fun x ↦ min x 1) (fun _ ↦ by fun_prop) (integrable_min_one hQ)
      (fun k ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hc0 : 0 ≤ c k := by positivity
        have hc1 : c k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))),
          neg_mul]
        exact (one_sub_exp_neg_le_min (c k * x)).trans
          (min_le_min_right 1 (by nlinarith [hx.le])))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          have h0 : Tendsto (fun k : ℕ ↦ -c k * x) atTop (𝓝 0) := by
            simpa [c] using ((tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg).mul_const x
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (Real.continuous_exp.continuousAt.tendsto.comp h0))
    rwa [integral_zero] at h
  have hlim1 : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ∫ x in Ioi 0, (1 - Real.exp (-c k * x)) ∂Q)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hlim_int.const_mul (-(n : ℝ))))
  have h1 : 1 ≤ P {ω | S ω < ∞} := le_of_tendsto hlim1 (.of_forall fun k ↦ by
    rw [← laplaceFunctional_Ioc_Ioi hQ (Nat.cast_nonneg n) (show 0 ≤ c k by positivity),
      ← lintegral_indicator_one hSm]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : S ω < ∞
    · rw [indicator_of_mem hω]; exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    · have htop : ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω = ∞ :=
        top_unique (le_of_not_gt hω)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < c k)).ne',
        ENNReal.expNeg_top]; exact zero_le)
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (μ := P) hSm).mpr (le_antisymm prob_le_one h1)

/-- Laplace transform of the canonical PRM subordinator `prmSubordinator Q`. -/
theorem laplace_prmSubordinator {Q : Measure ℝ} [SigmaFinite Q] (hQ : IsSubordinatorLevyMeasure Q)
    {t : ℝ} (ht : 0 ≤ t) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-lam * prmSubordinator Q t ω)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw =
      Real.exp (-t * ∫ x in Ioi 0, (1 - Real.exp (-lam * x)) ∂Q) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  have hint := integrable_exp_neg_mul (P := P) (measurable_prmSubordinator hQ ht)
    (fun ω ↦ by classical rw [prmSubordinator_def]; split_ifs <;> positivity) hlam
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (Real.exp_nonneg _)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    ← laplaceFunctional_Ioc_Ioi hQ ht hlam]
  refine lintegral_congr_ae ?_; filter_upwards [ae_prmGood hQ] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hfin : ∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω < ∞ :=
    (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) Subset.rfl)).trans_lt (hω n)
  rw [prmSubordinator_of_good hQ ht hω, ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top hfin.ne), expNeg_ofReal_eq ENNReal.toReal_nonneg,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam, neg_mul]

private theorem prmSubordinator_monotoneOn {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    (ω : Measure (ℝ × ℝ)) : MonotoneOn (prmSubordinator Q · ω) (Ici 0) := by
  intro s hs t ht hst; change prmSubordinator Q s ω ≤ prmSubordinator Q t ω
  by_cases hω : prmGood ω
  · rw [prmSubordinator_of_good hQ hs hω, prmSubordinator_of_good hQ ht hω]
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ENNReal.toReal_mono
      ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) Subset.rfl)).trans_lt (hω n)).ne
      (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hst) Subset.rfl))
  · rw [prmSubordinator_of_not_good hω, prmSubordinator_of_not_good hω]

private theorem prmSubordinator_isCadlag {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    (ω : Measure (ℝ × ℝ)) : IsCadlag (fun t : ℝ≥0 ↦ prmSubordinator Q (t : ℝ) ω) := by
  have hmono' : Monotone (fun t : ℝ≥0 ↦ prmSubordinator Q (t : ℝ) ω) :=
    fun s t hst ↦ prmSubordinator_monotoneOn hQ ω s.val_nonneg t.val_nonneg hst
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, hmono'.tendsto_nhdsLT t⟩⟩
  by_cases hω : prmGood ω
  · let ν := ω.withDensity (fun p ↦ ENNReal.ofReal p.2)
    have hν (u : ℝ) : ν (Ioc 0 u ×ˢ Ioi 0) = ∫⁻ p in Ioc 0 u ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω :=
      withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ioi)
    let A (k : ℕ) : Set (ℝ × ℝ) := Ioc 0 ((t : ℝ) + ((k : ℝ) + 1)⁻¹) ×ˢ Ioi 0
    obtain ⟨n, hn⟩ := exists_nat_ge ((t : ℝ) + 1)
    have hfin0 : ν (A 0) ≠ ∞ := by
      rw [show A 0 = Ioc 0 ((t : ℝ) + ((0 : ℕ) + 1 : ℝ)⁻¹) ×ˢ Ioi 0 from rfl, hν]
      exact ((lintegral_mono_set (Set.prod_mono
        (Ioc_subset_Ioc_right (by linarith)) Subset.rfl)).trans_lt (hω n)).ne
    have hinter : ⋂ k : ℕ, A k = Ioc 0 (t : ℝ) ×ˢ Ioi 0 := by
      ext ⟨a, b⟩; simp only [A, mem_iInter, mem_prod, mem_Ioc, mem_Ioi]
      refine ⟨fun h ↦ ⟨⟨(h 0).1.1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, (h 0).2⟩,
        fun h k ↦ ⟨⟨h.1.1, h.1.2.trans (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
          ⟩, h.2⟩⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [(h k).1.2, show ((k : ℝ) + 1)⁻¹ < ε by simpa [one_div] using hk]
    have hlim_ν := tendsto_measure_iInter_atTop (μ := ν) (s := A)
      (fun _ ↦ (measurableSet_Ioc.prod measurableSet_Ioi).nullMeasurableSet)
      (fun _ _ hkl ↦ Set.prod_mono (Ioc_subset_Ioc_right (by gcongr)) Subset.rfl) ⟨0, hfin0⟩
    rw [hinter] at hlim_ν
    have hseq : Tendsto (fun k : ℕ ↦ prmSubordinator Q ((t : ℝ) + ((k : ℝ) + 1)⁻¹) ω)
        atTop (𝓝 (prmSubordinator Q (t : ℝ) ω)) := by
      rw [prmSubordinator_of_good hQ (NNReal.coe_nonneg t) hω]
      simp_rw [fun k : ℕ ↦ prmSubordinator_of_good hQ
        (show 0 ≤ (t : ℝ) + ((k : ℝ) + 1)⁻¹ by positivity) hω]
      have ht_fin : ν (Ioc 0 (t : ℝ) ×ˢ Ioi 0) ≠ ∞ := ne_top_of_le_ne_top hfin0
        (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right (by norm_num)) Subset.rfl))
      simpa [Function.comp_def, A, hν] using
        (ENNReal.continuousAt_toReal ht_fin).tendsto.comp hlim_ν
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hseq.eventually (Metric.ball_mem_nhds _ hε))
    refine ⟨((k : ℝ) + 1)⁻¹, by positivity, fun s (hs : t < s) hdist ↦ ?_⟩
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))] at hdist
    have htk : 0 ≤ (t : ℝ) + ((k : ℝ) + 1)⁻¹ := by positivity
    have h1 := prmSubordinator_monotoneOn hQ ω (NNReal.coe_nonneg t) htk
      (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
    have hb := hk k le_rfl; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)] at hb
    have h1' := hmono' hs.le
    have h2 := prmSubordinator_monotoneOn hQ ω (NNReal.coe_nonneg s) htk (by linarith : (s : ℝ) ≤ _)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1')]; linarith
  · rw [show (fun s : ℝ≥0 ↦ prmSubordinator Q (s : ℝ) ω) = fun _ ↦ 0 by
      ext s; exact prmSubordinator_of_not_good hω]; exact continuousWithinAt_const

/-- The canonical PRM subordinator is a subordinator under
`((volume.restrict (Ioi 0)).prod Q).poissonLaw`. -/
theorem isSubordinator_prmSubordinator {Q : Measure ℝ} [SigmaFinite Q]
    (hQ : IsSubordinatorLevyMeasure Q) :
    IsSubordinator ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw (prmSubordinator Q) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod Q
  let P := Λ.poissonLaw; have hPRM := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hzero (ω : Measure (ℝ × ℝ)) : prmSubordinator Q 0 ω = 0 := by
    classical rw [prmSubordinator_def]; split_ifs <;> simp
  let φ (μ : Measure (ℝ × ℝ)) : ℝ := (∫⁻ p in univ ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂μ).toReal
  have hUI : MeasurableSet ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hφ : Measurable φ := (measurable_prmJumpSum_set hUI).ennreal_toReal
  have hsub_ae {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      (fun ω ↦ prmSubordinator Q t ω - prmSubordinator Q s ω) =ᵐ[P]
        fun ω ↦ φ (ω.restrict (Ioc s t ×ˢ univ)) := by
    filter_upwards [ae_prmGood hQ] with ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hdisj : Disjoint (Ioc (0 : ℝ) s ×ˢ Ioi (0 : ℝ)) (Ioc s t ×ˢ Ioi 0) :=
      disjoint_left.mpr fun p hp1 hp2 ↦ not_lt_of_ge hp1.1.2 hp2.1.1
    have hadd : ∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω =
        (∫⁻ p in Ioc 0 s ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω) +
          ∫⁻ p in Ioc s t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω := by
      rw [show Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ) = (Ioc 0 s ×ˢ Ioi 0) ∪ (Ioc s t ×ˢ Ioi 0) by
          rw [← union_prod, Ioc_union_Ioc_eq_Ioc hs hst],
        lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi) hdisj]
    have ht_fin := ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) Subset.rfl))
      |>.trans_lt (hω n)).ne
    rw [prmSubordinator_of_good hQ (hs.trans hst) hω, prmSubordinator_of_good hQ hs hω, hadd,
      ENNReal.toReal_add (fun h ↦ ht_fin (by rw [hadd, h, top_add]))
        (fun h ↦ ht_fin (by rw [hadd, h, add_top])), add_sub_cancel_left]
    dsimp only [φ]; congr 1; rw [Measure.restrict_restrict hUI]
    congr 2; ext ⟨a, b⟩; simp [and_comm]
  have hind : HasIndepIncrements (fun t : ℝ≥0 ↦ prmSubordinator Q (t : ℝ)) P := fun n t ht ↦ by
    have hd : Pairwise (Disjoint on fun i : Fin n ↦
        Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ (univ : Set ℝ)) :=
      fun i j hij ↦ disjoint_left.mpr fun p hpi hpj ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact not_lt_of_ge (hpi.1.2.trans (ht (Fin.succ_le_castSucc_iff.mpr hlt))) hpj.1.1
        · exact not_lt_of_ge (hpj.1.2.trans (ht (Fin.succ_le_castSucc_iff.mpr hgt))) hpi.1.1
    exact ((hPRM.iIndepFun_restrict (fun _ ↦ measurableSet_Ioc.prod .univ) hd).comp
      (fun _ ↦ φ) (fun _ ↦ hφ)).congr fun i ↦
        (hsub_ae (t i.castSucc).val_nonneg (ht (Fin.castSucc_le_succ i))).symm
  have hstat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Measure.map (fun ω ↦ prmSubordinator Q t ω - prmSubordinator Q s ω) P =
        Measure.map (prmSubordinator Q (t - s)) P := by
    intro s t hs hst
    let shift : ℝ × ℝ → ℝ × ℝ := Prod.map (· - s) id
    have hshift : Measurable shift := (measurable_sub_const s).prodMap measurable_id
    have hP1 := (hPRM.restrict (measurableSet_Ioc.prod .univ (s := Ioc s t))).map hshift
    have hP2 := hPRM.restrict (measurableSet_Ioc.prod .univ (s := Ioc 0 (t - s)))
    have hint_eq : (Λ.restrict (Ioc s t ×ˢ univ)).map shift =
        Λ.restrict (Ioc 0 (t - s) ×ˢ univ) := by
      rw [prod_restrict_fst, prod_restrict_fst,
        ← Measure.map_prod_map _ _ (measurable_sub_const s) measurable_id, Measure.map_id]
      congr 1
      rw [Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
      ext U hU
      rw [Measure.map_apply (measurable_sub_const s) hU,
        Measure.restrict_apply ((measurable_sub_const s) hU), Measure.restrict_apply hU,
        show (· - s) ⁻¹' U ∩ Ioc s t = (· - s) ⁻¹' (U ∩ Ioc 0 (t - s)) by
          ext x; simp only [mem_preimage, mem_inter_iff, mem_Ioc]
          exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩,
            fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩,
        (measurePreserving_sub_right volume s).measure_preimage
          (hU.inter measurableSet_Ioc).nullMeasurableSet]
    rw [hint_eq] at hP1
    have hφ_sh (ω : Measure (ℝ × ℝ)) :
        φ ((ω.restrict (Ioc s t ×ˢ univ)).map shift) = φ (ω.restrict (Ioc s t ×ˢ univ)) := by
      dsimp only [φ]; congr 1
      rw [← lintegral_indicator hUI, lintegral_map (f := ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2))
        ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hUI) hshift,
        show (fun a ↦ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (shift a)) =
          ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) by
          ext ⟨a, b⟩; by_cases hb : 0 < b <;> simp [shift, hb], lintegral_indicator hUI]
    have h1 := (hsub_ae hs hst).mono fun ω hω ↦ hω.trans (hφ_sh ω).symm
    have h2 : prmSubordinator Q (t - s) =ᵐ[P] fun ω ↦ φ (ω.restrict (Ioc 0 (t - s) ×ˢ univ)) :=
      (hsub_ae le_rfl (sub_nonneg.mpr hst)).mono fun ω hω ↦ by simpa [hzero ω] using hω
    rw [Measure.map_congr h1, Measure.map_congr h2]
    exact ((hP1.identDistrib hP2).comp hφ).map_eq
  have hsc : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖prmSubordinator Q s ω - prmSubordinator Q t ω‖})
        (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    let B (n : ℕ) : Set (Measure (ℝ × ℝ)) := {ω | ε < prmSubordinator Q ((n : ℝ) + 1)⁻¹ ω}
    have hnn (n : ℕ) : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have hB_lim : Tendsto (fun n ↦ P (B n)) atTop (𝓝 0) := by
      have hempty : ⋂ n : ℕ, B n = ∅ := eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have hlim0 : Tendsto (fun n : ℕ ↦ prmSubordinator Q ((n : ℝ) + 1)⁻¹ ω) atTop (𝓝 0) := by
          rw [← hzero ω]
          exact (isCadlag_continuousWithinAt_Ioi (f := fun r ↦ prmSubordinator Q r ω)
            (prmSubordinator_isCadlag hQ ω) le_rfl).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              (.of_forall fun n ↦ show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity))
        exact not_le_of_gt hε (ge_of_tendsto' hlim0 fun n ↦ (mem_iInter.mp hω n).le)
      simpa [Function.comp_def, hempty] using tendsto_measure_iInter_atTop (μ := P) (s := B)
        (fun n ↦ (measurableSet_lt measurable_const
          (measurable_prmSubordinator hQ (hnn n))).nullMeasurableSet)
        (fun m n hmn ω hω ↦ hω.trans_le (prmSubordinator_monotoneOn hQ ω (hnn n) (hnn m)
          (by gcongr))) ⟨0, measure_ne_top P _⟩
    rw [ENNReal.tendsto_nhds_zero] at hB_lim ⊢; intro δ hδ
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hB_lim δ hδ)
    have hbound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hba : b - a ≤ ((n : ℝ) + 1)⁻¹) :
        P {ω | ε < ‖prmSubordinator Q b ω - prmSubordinator Q a ω‖} ≤ δ := by
      have hm := congrArg (fun μ ↦ μ (Ioi ε)) (hstat ha hab)
      have hms : Measurable (fun ω ↦ prmSubordinator Q b ω - prmSubordinator Q a ω) :=
        (measurable_prmSubordinator hQ (ha.trans hab)).sub (measurable_prmSubordinator hQ ha)
      rw [Measure.map_apply hms measurableSet_Ioi,
        Measure.map_apply (measurable_prmSubordinator hQ (sub_nonneg.mpr hab)) measurableSet_Ioi]
        at hm
      calc P {ω | ε < ‖prmSubordinator Q b ω - prmSubordinator Q a ω‖}
          = P {ω | ε < prmSubordinator Q (b - a) ω} := by
            simp_rw [Real.norm_eq_abs, fun ω ↦ abs_of_nonneg (sub_nonneg.mpr
              (prmSubordinator_monotoneOn hQ ω ha (ha.trans hab) hab))]; exact hm
        _ ≤ P (B n) := measure_mono fun ω hω ↦ hω.trans_le
            (prmSubordinator_monotoneOn hQ ω (sub_nonneg.mpr hab) (hnn n) hba)
        _ ≤ δ := hn n le_rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))]
      with s hs hdist
    rw [Metric.mem_ball, Real.dist_eq] at hdist
    rcases le_total s t with hst | hts
    · simp_rw [norm_sub_rev]
      exact hbound hs hst (by linarith [abs_of_nonpos (sub_nonpos.mpr hst)])
    · exact hbound ht hts (by linarith [abs_of_nonneg (sub_nonneg.mpr hts)])
  exact ⟨⟨⟨inferInstance, fun _ ht ↦ measurable_prmSubordinator hQ ht, ae_of_all _ hzero,
    hind, hstat, hsc⟩, prmSubordinator_isCadlag hQ, hzero⟩, prmSubordinator_monotoneOn hQ⟩

/-- A subordinator `X` has **zero-drift subordinator law** with Lévy measure `Q` if `Q` is a
subordinator Lévy measure and `E[exp (-lam * X t)] = exp (-t * ∫_{x > 0} (1 - exp (-lam * x)) dQ)`.
-/
def HasZeroDriftSubordinatorLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ)
    (Q : Measure ℝ) : Prop :=
  IsSubordinator P X ∧ IsSubordinatorLevyMeasure Q ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
      ∫ ω, Real.exp (-lam * X t ω) ∂P =
        Real.exp (-t * ∫ x in Ioi 0, (1 - Real.exp (-lam * x)) ∂Q)
@[simp, grind =] theorem hasZeroDriftSubordinatorLaw_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {Q : Measure ℝ} :
    HasZeroDriftSubordinatorLaw P X Q ↔
      IsSubordinator P X ∧ IsSubordinatorLevyMeasure Q ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
          ∫ ω, Real.exp (-lam * X t ω) ∂P =
            Real.exp (-t * ∫ x in Ioi 0, (1 - Real.exp (-lam * x)) ∂Q) := Iff.rfl

/-- The canonical PRM subordinator has zero-drift subordinator law with Lévy measure `Q`. -/
theorem hasZeroDriftSubordinatorLaw_prmSubordinator {Q : Measure ℝ} [SigmaFinite Q]
    (hQ : IsSubordinatorLevyMeasure Q) :
    HasZeroDriftSubordinatorLaw ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
      (prmSubordinator Q) Q :=
  ⟨isSubordinator_prmSubordinator hQ, hQ, fun _ ht _ hlam ↦ laplace_prmSubordinator hQ ht hlam⟩

/-- Every driftless subordinator has almost surely zero sample-path derivative a.e. on `(0, ∞)`. -/
theorem HasZeroDriftSubordinatorLaw.ae_hasDerivAt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : HasZeroDriftSubordinatorLaw P X Q) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt (X · ω) 0 s := by
  have hP := h.1.1.isProbabilityMeasure
  let ψ (lam : ℝ) : ℝ := ∫ x in Ioi 0, (1 - Real.exp (-lam * x)) ∂Q
  have hψ_div : Tendsto (fun lam : ℝ ↦ ψ lam / lam) atTop (𝓝 0) := by
    have hlim : Tendsto (fun lam : ℝ ↦ ∫ x in Ioi 0, (1 - Real.exp (-lam * x)) / lam ∂Q)
        atTop (𝓝 (∫ _ in Ioi 0, (0 : ℝ) ∂Q)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ min x 1)
        (.of_forall fun _ ↦ by fun_prop) (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
        (integrable_min_one h.2.1) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (by nlinarith [hx.le]))) (by linarith)), div_le_iff₀ (by linarith : 0 < lam), neg_mul]
        refine (one_sub_exp_neg_le_min (lam * x)).trans ?_
        rcases le_total x 1 with hx1 | hx1
        · rw [min_eq_left hx1]; exact (min_le_left _ _).trans_eq (mul_comm lam x)
        · rw [min_eq_right hx1, one_mul]; exact (min_le_right _ _).trans hlam
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
          tendsto_inv_atTop_zero
        rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (by nlinarith [hx.le]))) (by linarith)), ← one_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * x)]) (by linarith)
    simpa [ψ, integral_div] using hlim
  let hn (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹; have hhn_pos (n : ℕ) : 0 < hn n := by positivity
  let F (n : ℕ) (p : Ω × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (1 - Real.exp (-((X (max (p.2 + hn n) 0) p.1 - X (max p.2 0) p.1) / hn n)))
  have hF_meas (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.continuous_exp.measurable.comp
      ((((h.1.1.measurable_uncurry.comp (measurable_fst.prodMk (measurable_snd.add_const (hn n))))
        |>.sub h.1.1.measurable_uncurry).div_const (hn n)).neg)))
  have hN (N : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) N)), HasDerivAt (X · ω) 0 s := by
    let μN := volume.restrict (Ioo (0 : ℝ) N)
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫⁻ ω, ∫⁻ s, F n (ω, s) ∂μN ∂P) atTop (𝓝 0) := by
      have heval (n : ℕ) : ∫⁻ ω, ∫⁻ s, F n (ω, s) ∂μN ∂P =
          (N : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-(ψ ((2 : ℝ) ^ n) / (2 : ℝ) ^ n))) := by
        rw [lintegral_lintegral_swap (hF_meas n).aemeasurable,
          setLIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ ?_),
          setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_natCast, mul_comm]
        let u (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-(y / hn n)))
        have hid := (h.1.1.identDistrib_sub (t := s + hn n) hs.1.le
          (by linarith [hhn_pos n])).comp (u := u) (by fun_prop)
        rw [show (fun ω ↦ F n (ω, s)) = u ∘ (fun ω ↦ X (s + hn n) ω - X s ω) by
          ext ω; simp [F, u, max_eq_left hs.1.le,
            max_eq_left (by linarith [hs.1, hhn_pos n] : 0 ≤ s + hn n)],
          hid.lintegral_eq, add_sub_cancel_left]
        have hdiv (ω) :
            Real.exp (-(X (hn n) ω / hn n)) = Real.exp (-((2 : ℝ) ^ n) * X (hn n) ω) := by
          congr 1; simp [hn, div_eq_mul_inv]; ring
        have hint_e := integrable_exp_neg_mul (P := P) (h.1.1.measurable_eval (hhn_pos n).le)
          (fun ω ↦ h.1.nonneg ω (hhn_pos n).le) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
        have hint1 : Integrable (fun ω ↦ 1 - Real.exp (-((2 : ℝ) ^ n) * X (hn n) ω)) P :=
          (integrable_const 1).sub hint_e
        simp_rw [Function.comp_def, u, hdiv]
        rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun ω ↦ sub_nonneg.mpr
              (Real.exp_le_one_iff.mpr (by
                nlinarith [h.1.nonneg ω (hhn_pos n).le, pow_nonneg (zero_le_two (α := ℝ)) n]))),
          integral_sub (integrable_const 1) hint_e, integral_const, probReal_univ, smul_eq_mul,
          one_mul, h.2.2 (hhn_pos n).le (by positivity)]
        congr 3; simp only [hn, ψ, div_eq_mul_inv]; ring
      simp_rw [heval]
      simpa [Function.comp_def] using ENNReal.Tendsto.const_mul
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.continuous_exp.continuousAt.tendsto.comp
            ((hψ_div.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).neg))))
        (Or.inr (ENNReal.natCast_ne_top N))
    have hfatou : ∫⁻ p, liminf (fun n ↦ F n p) atTop ∂(P.prod μN) = 0 :=
      le_antisymm ((lintegral_liminf_le hF_meas).trans_eq (by
        rw [show (fun n ↦ ∫⁻ p, F n p ∂(P.prod μN)) = fun n ↦ ∫⁻ ω, ∫⁻ s, F n (ω, s) ∂μN ∂P from
          funext fun n ↦ lintegral_prod _ (hF_meas n).aemeasurable]; exact hlim_int.liminf_eq))
        zero_le
    have hm_li : Measurable (fun p : Ω × ℝ ↦ liminf (fun n ↦ F n p) atTop) :=
      Measurable.liminf hF_meas
    rw [lintegral_prod _ hm_li.aemeasurable] at hfatou
    filter_upwards [(lintegral_eq_zero_iff hm_li.lintegral_prod_right').mp hfatou] with ω hω
    have hli := (lintegral_eq_zero_iff (hm_li.comp (measurable_const.prodMk measurable_id))).mp hω
    have hdiff := ((h.1.monotoneOn ω).mono (show Ioo (0 : ℝ) N ⊆ Ici 0 from fun _ hx ↦ hx.1.le))
      |>.ae_differentiableWithinAt measurableSet_Ioo
    filter_upwards [hli, hdiff, ae_restrict_mem measurableSet_Ioo] with s hs_li hs_diff hs_mem
    have hhd : HasDerivAt (X · ω) (deriv (X · ω) s) s :=
      (hs_diff.differentiableAt (isOpen_Ioo.mem_nhds hs_mem)).hasDerivAt
    have hslope : Tendsto (fun n : ℕ ↦ (X (s + hn n) ω - X s ω) / hn n) atTop
        (𝓝 (deriv (X · ω) s)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hhd).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [hn] using (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add s)
          (.of_forall fun n ↦ ne_of_gt (by linarith [hhn_pos n])))).congr fun n ↦ by
        simp [slope_def_field, add_sub_cancel_left, hn]
    have hd_nn : 0 ≤ deriv (X · ω) s := ge_of_tendsto' hslope fun n ↦ div_nonneg (sub_nonneg.mpr
      (h.1.monotoneOn ω hs_mem.1.le (show 0 ≤ s + hn n by linarith [hs_mem.1, hhn_pos n])
        (by linarith [hhn_pos n]))) (hhn_pos n).le
    have hF_lim : Tendsto (fun n : ℕ ↦ F n (ω, s)) atTop
        (𝓝 (ENNReal.ofReal (1 - Real.exp (-deriv (X · ω) s)))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.continuous_exp.continuousAt.tendsto.comp hslope.neg))).congr fun n ↦ by
        simp [F, max_eq_left hs_mem.1.le,
          max_eq_left (by linarith [hs_mem.1, hhn_pos n] : 0 ≤ s + hn n)]
    have h0 := ENNReal.ofReal_eq_zero.mp (hF_lim.liminf_eq.symm.trans hs_li)
    rwa [le_antisymm
      (by linarith [Real.one_le_exp_iff.mp (by linarith : 1 ≤ Real.exp (-deriv (X · ω) s))]) hd_nn]
      at hhd
  filter_upwards [ae_all_iff.mpr hN] with ω hω
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr fun N ↦ (ae_restrict_iff' measurableSet_Ioo).mp (hω N)]
    with s hs hp
  obtain ⟨N, hN'⟩ := exists_nat_gt s; exact hs N ⟨hp, hN'⟩

/-- Unit-rate Poisson process on `Measure (ℝ × ℝ)`, realized as `prmSubordinator (Measure.dirac 1)`.
-/
def unitPoissonProcess : ℝ → Measure (ℝ × ℝ) → ℝ := prmSubordinator (Measure.dirac 1)
theorem unitPoissonProcess_def : unitPoissonProcess = prmSubordinator (Measure.dirac 1) := rfl

/-- `Measure.dirac 1` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_dirac_one :
    IsSubordinatorLevyMeasure (Measure.dirac (1 : ℝ)) := by
  refine ⟨⟨⟨by simp, ?_⟩, by simp⟩, ?_⟩
  · rw [lintegral_dirac' _ (by fun_prop)]; simp
  · rw [Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]; exact ENNReal.zero_lt_top

/-- At any `t ≥ 0`, `unitPoissonProcess t` has the Poisson law with parameter `t`. -/
theorem hasLaw_unitPoissonProcess {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (unitPoissonProcess t) ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ))
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))
  let P := Λ.poissonLaw; have hPRM := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hA1 : MeasurableSet (Ioc 0 t ×ˢ ({1} : Set ℝ)) :=
    measurableSet_Ioc.prod (measurableSet_singleton 1)
  have hA0 : MeasurableSet (Ioc 0 t ×ˢ (Ioi (0 : ℝ) \ {1})) :=
    measurableSet_Ioc.prod (measurableSet_Ioi.diff (measurableSet_singleton 1))
  have hΛ1 : Λ (Ioc 0 t ×ˢ ({1} : Set ℝ)) = ENNReal.ofReal t := by
    simp [Λ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc]
  have hΛ0 : Λ (Ioc 0 t ×ˢ (Ioi (0 : ℝ) \ {1})) = 0 := by simp [Λ, Measure.prod_prod]
  have hae0 : ∀ᵐ ω ∂P, ω (Ioc 0 t ×ˢ (Ioi (0 : ℝ) \ {1})) = 0 := by
    have hlaw0 := hPRM.hasLaw_natFloor hA0 (by rw [hΛ0]; exact ENNReal.zero_lt_top)
    rw [hΛ0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero] at hlaw0
    have h0 : ∀ᵐ ω ∂P, ⌊(ω (Ioc 0 t ×ˢ (Ioi (0 : ℝ) \ {1}))).toNNReal⌋₊ = 0 :=
      (ae_map_iff hlaw0.aemeasurable (measurableSet_singleton 0)).mp (by rw [hlaw0.map_eq]; simp)
    filter_upwards [h0, hPRM.ae_natCast_natFloor_eq hA0 (by rw [hΛ0]; exact ENNReal.zero_lt_top)]
      with ω h1 h2; exact h2.symm.trans (by simp [h1])
  have hlaw1 : HasLaw (fun ω : Measure (ℝ × ℝ) ↦ (⌊(ω (Ioc 0 t ×ˢ ({1} : Set ℝ))).toNNReal⌋₊ : ℝ))
      ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) P := by
    have hf := hPRM.hasLaw_natFloor hA1 (by rw [hΛ1]; exact ENNReal.ofReal_lt_top)
    rw [hΛ1, ENNReal.ofReal, ENNReal.toNNReal_coe] at hf
    exact (hasLaw_map (P := poissonMeasure t.toNNReal)
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp hf
  refine hlaw1.congr ?_
  filter_upwards [ae_prmGood isSubordinatorLevyMeasure_dirac_one, hae0,
    hPRM.ae_natCast_natFloor_eq hA1 (by rw [hΛ1]; exact ENNReal.ofReal_lt_top)] with ω hω h0 hnat
  have hdisj : Disjoint (Ioc 0 t ×ˢ ({1} : Set ℝ)) (Ioc 0 t ×ˢ (Ioi (0 : ℝ) \ {1})) :=
    disjoint_left.mpr fun p hp1 hp2 ↦ hp2.2.2 hp1.2
  rw [unitPoissonProcess_def, prmSubordinator_of_good isSubordinatorLevyMeasure_dirac_one ht hω,
    show Ioc 0 t ×ˢ Ioi (0 : ℝ) = (Ioc 0 t ×ˢ ({1} : Set ℝ)) ∪ (Ioc 0 t ×ˢ (Ioi 0 \ {1})) by
      rw [← prod_union, union_sdiff_cancel (singleton_subset_iff.mpr zero_lt_one)],
    lintegral_union hA0 hdisj, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure, add_zero,
    setLIntegral_congr_fun hA1 fun p hp ↦ by rw [mem_singleton_iff.mp hp.2, ENNReal.ofReal_one],
    setLIntegral_const, one_mul]
  exact (congrArg ENNReal.toReal hnat.symm).trans (ENNReal.toReal_natCast _)

/-- The unit Poisson process has positive probability of making exactly one jump in `(0, 1/2]`. -/
theorem unitPoissonLaw_half_eq_one_pos :
    0 < ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
      {ω | unitPoissonProcess (1 / 2) ω = 1} := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hm := congrArg (fun μ ↦ μ {(1 : ℝ)})
    (hasLaw_unitPoissonProcess (by norm_num : (0 : ℝ) ≤ 1 / 2)).map_eq
  rw [unitPoissonProcess_def, Measure.map_apply ((isSubordinator_prmSubordinator
      isSubordinatorLevyMeasure_dirac_one).1.measurable_eval (by norm_num))
      (measurableSet_singleton 1),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1),
    show ((Nat.cast : ℕ → ℝ) ⁻¹' {(1 : ℝ)}) = {(1 : ℕ)} by ext n; simp] at hm
  change 0 < P (unitPoissonProcess (1 / 2) ⁻¹' {(1 : ℝ)})
  rw [unitPoissonProcess_def, hm]
  refine pos_iff_ne_zero.mpr ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 1).mpr
    (Or.inl fun h0 ↦ ?_))
  have h1 : ((1 / 2 : ℝ).toNNReal : ℝ) = 0 := by rw [h0]; simp
  rw [Real.coe_toNNReal _ (by norm_num)] at h1; norm_num at h1

end CanonicalSubordinator

section Witnesses

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem exists_isLevyProcess_euclideanSpace_nontrivial (d : ℕ) [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsLevyProcess P X ∧ 0 < P {ω | X (1 / 2) ω ≠ 0} := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  let L := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  refine ⟨Measure (ℝ × ℝ), inferInstance,
    ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw,
    fun t ω ↦ L (unitPoissonProcess t ω),
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1.comp_continuousLinearMap
      L, lt_of_lt_of_le unitPoissonLaw_half_eq_one_pos (measure_mono fun ω (hω : _ = 1) ↦ ?_)⟩
  simp only [mem_ofPred_eq, L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    hω, one_smul]
  intro h0
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h0; simp [e₀] at this

/-- Nontrivial negative witness: nonzero constant process on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`).
-/
theorem exists_not_isLevyProcessInProb_euclideanSpace (d : ℕ) [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ ¬ IsLevyProcessInProb P X := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  refine ⟨ℝ, inferInstance, Measure.dirac (0 : ℝ), fun _ _ ↦ e₀, inferInstance, fun h ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩)
    (by simpa using h.ae_zero : e₀ = 0)
  simp [e₀] at this

/-- Negative witness for `IsLevyMeasure`: the Dirac mass at `0` is not a Lévy measure. -/
theorem not_isLevyMeasure_dirac_zero : ¬ IsLevyMeasure (Measure.dirac (0 : ℝ)) := by
  rintro ⟨h0, _⟩; simp at h0

end Witnesses

end ProbabilityTheory
