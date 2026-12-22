module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LimitProcess

import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Process.StoppedValue

/-!
# Extended Stopped Values, Closure Equivalences, and Stopping-Time Measurability

When stopping times take values in `WithTop ι` and may attain `⊤` with positive measure, Mathlib's
`MeasureTheory.stoppedValue` evaluates `X` at an arbitrary fallback index where `τ ω = ⊤`, breaking
optional stopping even for bounded martingales. This module defines the extended stopped value
`MeasureTheory.stoppedValueAtTop X ℱ μ τ`, which evaluates `X t ω` on `{τ = t}` and the
`⨆ t, ℱ t`-strongly measurable limit process `ℱ.limitProcess X μ ω` on `{τ = ⊤}`, establishes its
evaluation and truncation API, proves the four-way `TFAE` closure and `L¹`-convergence
characterization of uniformly `L¹`-integrable real martingales, proves strong `ℱ_τ`-measurability
of `stoppedValueAtTop` in countable time without topological countability assumptions on the state
space, and proves pointwise convergence along bounded truncations `τ ⊓ N`.

## Main declarations

* `MeasureTheory.stoppedValueAtTop`: extended stopped value evaluating `X t ω` when `τ ω = (t : ι)`
  and `ℱ.limitProcess X μ ω` when `τ ω = ⊤`, together with evaluation and truncation lemmas
  (`stoppedValueAtTop_def`, `stoppedValueAtTop_of_eq_coe`, `stoppedValueAtTop_of_eq_top`,
  `stoppedValueAtTop_coe`, `stoppedValueAtTop_const_coe`, `stoppedValueAtTop_const_zero`,
  `stoppedValueAtTop_const_top`, `stoppedValueAtTop_eq_stoppedValue_of_ne_top`,
  `stoppedValueAtTop_eq_stoppedValue_of_le_const`,
  `stoppedValueAtTop_min_const_eq_stoppedValue`).
* `MeasureTheory.Martingale.tfae_uniformIntegrable`,
  `MeasureTheory.Martingale.uniformIntegrable_iff_exists_ae_eq_condExp`,
  `MeasureTheory.Martingale.uniformIntegrable_iff_exists_tendsto_eLpNorm_one`: four-way closure and
  `L¹`-convergence characterization of uniformly `L¹`-integrable real martingales on finite measure
  spaces.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_stoppedValueAtTop`,
  `MeasureTheory.tendsto_stoppedValue_min_const_stoppedValueAtTop`,
  `MeasureTheory.tendsto_stoppedValueAtTop_min_const`: strong `ℱ_τ`-measurability of
  `stoppedValueAtTop` in countable time (without topological countability assumptions on the state
  space) and pointwise convergence along bounded truncations `τ ⊓ N`.
-/

@[expose] public section

open Filter
open scoped Topology ENNReal MeasureTheory

namespace MeasureTheory

/-! ### Extended stopped value at unbounded stopping times -/

section StoppedValueAtTop

variable {Ω ι E : Type*} {m0 : MeasurableSpace Ω}

/-- Given a process `X : ι → Ω → E`, a filtration `ℱ : Filtration ι m0`, a measure `μ`, and a
random time `τ : Ω → WithTop ι`, the **extended stopped value** `stoppedValueAtTop X ℱ μ τ`
evaluates `X t ω` when `τ ω = (t : ι)` is finite and `ℱ.limitProcess X μ ω` when `τ ω = ⊤`. -/
noncomputable def stoppedValueAtTop [Preorder ι] [TopologicalSpace E] [Zero E]
    (X : ι → Ω → E) (ℱ : Filtration ι m0) (μ : Measure Ω) (τ : Ω → WithTop ι) (ω : Ω) : E :=
  match τ ω with
  | (t : ι) => X t ω
  | ⊤ => ℱ.limitProcess X μ ω

/-- Definitional unfolding of `MeasureTheory.stoppedValueAtTop` by cases on `τ ω`. -/
theorem stoppedValueAtTop_def [Preorder ι] [TopologicalSpace E] [Zero E]
    (X : ι → Ω → E) (ℱ : Filtration ι m0) (μ : Measure Ω) (τ : Ω → WithTop ι) (ω : Ω) :
    stoppedValueAtTop X ℱ μ τ ω =
      match τ ω with
      | (t : ι) => X t ω
      | ⊤ => ℱ.limitProcess X μ ω := by
  rfl

/-- At a sample point `ω` where `τ ω = t` is finite, `stoppedValueAtTop` equals `X t ω`. -/
theorem stoppedValueAtTop_of_eq_coe [Preorder ι] [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} {ℱ : Filtration ι m0} {μ : Measure Ω} {τ : Ω → WithTop ι} {t : ι} {ω : Ω}
    (h : τ ω = t) :
    stoppedValueAtTop X ℱ μ τ ω = X t ω := by
  simp [stoppedValueAtTop, h]

/-- At a sample point `ω` where `τ ω = ⊤`, `stoppedValueAtTop` equals `ℱ.limitProcess X μ ω`. -/
theorem stoppedValueAtTop_of_eq_top [Preorder ι] [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} {ℱ : Filtration ι m0} {μ : Measure Ω} {τ : Ω → WithTop ι} {ω : Ω}
    (h : τ ω = ⊤) :
    stoppedValueAtTop X ℱ μ τ ω = ℱ.limitProcess X μ ω := by
  simp [stoppedValueAtTop, h]

/-- For an everywhere-finite random time `ω ↦ (τ ω : WithTop ι)`, `stoppedValueAtTop` evaluates
`X (τ ω) ω` pointwise. -/
@[simp]
theorem stoppedValueAtTop_coe [Preorder ι] [TopologicalSpace E] [Zero E]
    (X : ι → Ω → E) (ℱ : Filtration ι m0) (μ : Measure Ω) (τ : Ω → ι) :
    stoppedValueAtTop X ℱ μ (fun ω ↦ (τ ω : WithTop ι)) = fun ω ↦ X (τ ω) ω := by
  rfl

/-- At a constant finite time `t : ι`, `stoppedValueAtTop` recovers `X t`. -/
theorem stoppedValueAtTop_const_coe [Preorder ι] [TopologicalSpace E] [Zero E]
    (X : ι → Ω → E) (ℱ : Filtration ι m0) (μ : Measure Ω) (t : ι) :
    stoppedValueAtTop X ℱ μ (fun _ ↦ (t : WithTop ι)) = X t := by
  rfl

/-- At the constant time `0`, `stoppedValueAtTop` recovers `X 0`. -/
@[simp, grind =]
theorem stoppedValueAtTop_const_zero [Preorder ι] [Zero ι] [TopologicalSpace E] [Zero E]
    (X : ι → Ω → E) (ℱ : Filtration ι m0) (μ : Measure Ω) :
    stoppedValueAtTop X ℱ μ (fun _ ↦ (0 : WithTop ι)) = X 0 := by
  rfl

/-- At the constant infinite time `⊤`, `stoppedValueAtTop` recovers `ℱ.limitProcess X μ`. -/
@[simp, grind =]
theorem stoppedValueAtTop_const_top [Preorder ι] [TopologicalSpace E] [Zero E]
    (X : ι → Ω → E) (ℱ : Filtration ι m0) (μ : Measure Ω) :
    stoppedValueAtTop X ℱ μ (fun _ ↦ (⊤ : WithTop ι)) = ℱ.limitProcess X μ := by
  rfl

/-- When `τ` never takes the value `⊤`, `stoppedValueAtTop` coincides identically with Mathlib's
finite-horizon `stoppedValue`. -/
theorem stoppedValueAtTop_eq_stoppedValue_of_ne_top [Preorder ι] [Nonempty ι]
    [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} {ℱ : Filtration ι m0} {μ : Measure Ω} {τ : Ω → WithTop ι}
    (h : ∀ ω, τ ω ≠ ⊤) :
    stoppedValueAtTop X ℱ μ τ = stoppedValue X τ := by
  ext ω
  lift τ ω to ι using h ω with t ht
  exact (stoppedValueAtTop_of_eq_coe ht.symm).trans (stoppedValue_of_eq ht.symm).symm

/-- When `τ` is bounded above by a deterministic index `N : ι`, `stoppedValueAtTop` coincides
identically with `stoppedValue`. -/
theorem stoppedValueAtTop_eq_stoppedValue_of_le_const [Preorder ι] [Nonempty ι]
    [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} {ℱ : Filtration ι m0} {μ : Measure Ω} {τ : Ω → WithTop ι} {N : ι}
    (h : ∀ ω, τ ω ≤ N) :
    stoppedValueAtTop X ℱ μ τ = stoppedValue X τ :=
  stoppedValueAtTop_eq_stoppedValue_of_ne_top fun ω ↦
    ((h ω).trans_lt (WithTop.coe_lt_top N)).ne

/-- Truncating `τ` at a deterministic horizon `N` identifies `stoppedValueAtTop` with
`stoppedValue`. -/
theorem stoppedValueAtTop_min_const_eq_stoppedValue [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace E] [Zero E]
    (X : ι → Ω → E) (ℱ : Filtration ι m0) (μ : Measure Ω) (τ : Ω → WithTop ι) (N : ι) :
    stoppedValueAtTop X ℱ μ (fun ω ↦ min (τ ω) N) = stoppedValue X (fun ω ↦ min (τ ω) N) :=
  stoppedValueAtTop_eq_stoppedValue_of_le_const fun _ ↦ min_le_right _ _

end StoppedValueAtTop

/-! ### Closure equivalences and stopping-time measurability -/

section ClosureAndMeasurability

/-- **Four-way characterization of uniformly integrable martingales**: for a real-valued
discrete-time martingale `X : ℕ → Ω → ℝ` on a finite measure space, uniform `L¹(μ)`-integrability,
representation as conditional expectations `μ[Z | ℱ n]` of an integrable random variable `Z`,
`L¹(μ)`-convergence to an integrable random variable, and simultaneous almost-sure and `L¹(μ)`
convergence to `ℱ.limitProcess X μ` with `X n =ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n]` are equivalent. -/
theorem Martingale.tfae_uniformIntegrable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) :
    List.TFAE
      [UniformIntegrable X 1 μ,
       ∃ Z : Ω → ℝ, Integrable Z μ ∧ ∀ n, X n =ᵐ[μ] μ[Z | ℱ n],
       ∃ Z : Ω → ℝ, Integrable Z μ ∧ Tendsto (fun n ↦ eLpNorm (X n - Z) 1 μ) atTop (𝓝 0),
       Integrable (ℱ.limitProcess X μ) μ ∧
         (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
         Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) 1 μ) atTop (𝓝 0) ∧
         ∀ n, X n =ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n]] := by
  tfae_have 1 → 4 := fun hui ↦
    ⟨(hX.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt one_ne_zero).integrable le_rfl,
      hX.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui,
      hX.submartingale.tendsto_eLpNorm_one_limitProcess hui,
      hX.ae_eq_condExp_limitProcess hui⟩
  tfae_have 4 → 2 := fun ⟨hint, _, _, hcond⟩ ↦ ⟨ℱ.limitProcess X μ, hint, hcond⟩
  tfae_have 4 → 3 := fun ⟨hint, _, hl1, _⟩ ↦ ⟨ℱ.limitProcess X μ, hint, hl1⟩
  tfae_have 2 → 1 := fun ⟨Z, hZ, hcond⟩ ↦
    (hZ.uniformIntegrable_condExp (fun n ↦ ℱ.le n)).ae_eq fun n ↦ (hcond n).symm
  tfae_have 3 → 1 := fun ⟨Z, hZ, hl1⟩ ↦ by
    have hmemX : ∀ n, MemLp (X n) 1 μ := fun n ↦ memLp_one_iff_integrable.mpr (hX.integrable n)
    have hmemZ : MemLp Z 1 μ := memLp_one_iff_integrable.mpr hZ
    have hunif : UnifIntegrable X 1 μ :=
      unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top hmemX hmemZ hl1
    have ht : Tendsto (fun n ↦ (eLpNorm (X n - Z) 1 μ).toNNReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hl1
    obtain ⟨C, hC⟩ := ht.bddAbove_range
    have hsup : ⨆ n, eLpNorm (X n) 1 μ ≤ ↑(C + (eLpNorm Z 1 μ).toNNReal) := iSup_le fun n ↦ by
      have htri : eLpNorm (X n) 1 μ ≤ eLpNorm (X n - Z) 1 μ + eLpNorm Z 1 μ := by
        simpa only [sub_add_cancel] using eLpNorm_add_le (f := X n - Z) (g := Z) (μ := μ) le_rfl
      have hsub_ne : eLpNorm (X n - Z) 1 μ ≠ ∞ := ((hmemX n).sub hmemZ).eLpNorm_ne_top
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hmemZ.eLpNorm_ne_top]
      refine htri.trans (add_le_add ?_ le_rfl)
      rw [← ENNReal.coe_toNNReal hsub_ne]
      exact ENNReal.coe_le_coe.mpr (hC ⟨n, rfl⟩)
    exact ⟨hunif, hsup.trans_lt ENNReal.coe_lt_top⟩
  tfae_finish

/-- A real discrete-time martingale on a finite measure space is uniformly `L¹`-integrable if and
only if it is closed by an integrable random variable `Z` via `X n =ᵐ[μ] μ[Z | ℱ n]`. -/
theorem Martingale.uniformIntegrable_iff_exists_ae_eq_condExp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) :
    UniformIntegrable X 1 μ ↔ ∃ Z : Ω → ℝ, Integrable Z μ ∧ ∀ n, X n =ᵐ[μ] μ[Z | ℱ n] :=
  hX.tfae_uniformIntegrable.out 1 2 (by norm_num) (by norm_num)

/-- A real discrete-time martingale on a finite measure space is uniformly `L¹`-integrable if and
only if it converges in `L¹(μ)` to some integrable random variable `Z`. -/
theorem Martingale.uniformIntegrable_iff_exists_tendsto_eLpNorm_one
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) :
    UniformIntegrable X 1 μ ↔
      ∃ Z : Ω → ℝ, Integrable Z μ ∧ Tendsto (fun n ↦ eLpNorm (X n - Z) 1 μ) atTop (𝓝 0) :=
  hX.tfae_uniformIntegrable.out 1 3 (by norm_num) (by norm_num)

/-- For a strongly adapted process indexed by a countable linear order (such as `ℕ`) and an
arbitrary stopping time `τ`, the extended stopped value `stoppedValueAtTop X ℱ μ τ` is strongly
measurable with respect to the stopped σ-algebra `hτ.measurableSpace`, with no metrizability or
second-countability hypotheses on `E`. -/
theorem StronglyAdapted.stronglyMeasurable_stoppedValueAtTop
    {Ω ι E : Type*} {m0 : MeasurableSpace Ω} [LinearOrder ι] [Countable ι]
    [TopologicalSpace E] [Zero E]
    {ℱ : Filtration ι m0} {μ : Measure Ω} {X : ι → Ω → E} {τ : Ω → WithTop ι}
    (hX : StronglyAdapted ℱ X) (hτ : IsStoppingTime ℱ τ) :
    StronglyMeasurable[hτ.measurableSpace] (stoppedValueAtTop X ℱ μ τ) := by
  classical
  let s : WithTop ι → Set Ω := fun a ↦ {ω | τ ω = a}
  let R : Set (WithTop ι) := Set.range τ
  let sr : R → Set Ω := fun a ↦ s a.val
  have hs : IndexedPartition sr := IndexedPartition.mk' sr
    (fun a b hab ↦ Set.disjoint_left.2 fun ω ha hb ↦
      hab (Subtype.ext (ha.symm.trans hb)))
    (fun a ↦ by obtain ⟨ω, hω⟩ := a.property; exact ⟨ω, hω⟩)
    (fun ω ↦ ⟨⟨τ ω, ⟨ω, rfl⟩⟩, rfl⟩)
  have htop_meas : MeasurableSet[hτ.measurableSpace] (s ⊤) := by
    have hcompl : s ⊤ = (⋃ i : ι, {ω | τ ω = i})ᶜ := by
      ext ω
      simp only [s, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      simpa [eq_comm] using WithTop.eq_top_iff_forall_ne (x := τ ω)
    rw [hcompl]
    exact (MeasurableSet.iUnion fun i ↦ hτ.measurableSet_eq_of_countable' i).compl
  have hm (a : R) : MeasurableSet[hτ.measurableSpace] (sr a) := by
    rcases a with ⟨a, _⟩
    cases a with
    | top => exact htop_meas
    | coe t => exact hτ.measurableSet_eq_of_countable' t
  let f : R → Ω → E := fun a ↦ (sr a).indicator (stoppedValueAtTop X ℱ μ (fun _ ↦ a.val))
  have hf (a : R) : StronglyMeasurable[hτ.measurableSpace] (f a) := by
    rcases a with ⟨a, _⟩
    cases a with
    | top =>
      change StronglyMeasurable[hτ.measurableSpace] ((s ⊤).indicator (ℱ.limitProcess X μ))
      refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on htop_meas.1
        (fun u hu ↦ ⟨hu, fun j ↦ ?_⟩)
        (ℱ.stronglyMeasurable_limitProcess.indicator htop_meas.1)
        (fun ω hω ↦ Set.indicator_of_notMem hω _)
      have hemp : s ⊤ ∩ u ∩ {ω | τ ω ≤ j} = ∅ := by
        ext ω
        simp only [s, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro h1 h2
        rw [h1.1] at h2
        exact WithTop.not_top_le_coe j h2
      rw [hemp]
      exact @MeasurableSet.empty _ (ℱ j)
    | coe t =>
      change StronglyMeasurable[hτ.measurableSpace] ((s t).indicator (X t))
      have hslice : MeasurableSet[ℱ t] (s t) := hτ.measurableSet_eq_of_countable t
      refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hslice
        (fun u hu ↦ ?_) ((hX t).indicator hslice) (fun ω hω ↦ Set.indicator_of_notMem hω _)
      rwa [Set.inter_comm, hτ.measurableSet_inter_eq_iff, Set.inter_comm]
  let _ : MeasurableSpace Ω := hτ.measurableSpace
  convert hs.stronglyMeasurable_piecewise hm hf using 1
  ext ω
  rw [IndexedPartition.piecewise_apply]
  have hmem : ω ∈ sr (hs.index ω) := hs.mem_index ω
  dsimp only [f]
  rw [Set.indicator_of_mem hmem]
  have hτω : τ ω = (hs.index ω).val := hmem
  cases hval : (hs.index ω).val with
  | top => exact stoppedValueAtTop_of_eq_top (hτω.trans hval)
  | coe t => exact stoppedValueAtTop_of_eq_coe (hτω.trans hval)

/-- At any sample point `ω` where `X N ω` converges to `ℱ.limitProcess X μ ω`, the finite-horizon
stopped values `stoppedValue X (τ ⊓ N) ω` converge to `stoppedValueAtTop X ℱ μ τ ω` as `N → ∞`. -/
theorem tendsto_stoppedValue_min_const_stoppedValueAtTop {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [TopologicalSpace E] [Zero E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {τ : Ω → WithTop ℕ} {ω : Ω}
    (hlim : Tendsto (fun N ↦ X N ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) :
    Tendsto (fun N : ℕ ↦ stoppedValue X (fun ω' ↦ min (τ ω') N) ω)
      atTop (𝓝 (stoppedValueAtTop X ℱ μ τ ω)) := by
  cases hτ : τ ω with
  | top =>
    have heq : (fun N : ℕ ↦ stoppedValue X (fun ω' ↦ min (τ ω') N) ω) = fun N ↦ X N ω := by
      ext N
      exact stoppedValue_of_eq (by simp [hτ])
    simpa [heq, stoppedValueAtTop_of_eq_top hτ] using hlim
  | coe n =>
    refine tendsto_atTop_of_eventually_const (i₀ := n) fun N hN ↦ ?_
    have hmin : min (τ ω) (N : WithTop ℕ) = (n : WithTop ℕ) := by
      rw [hτ]
      exact min_eq_left (WithTop.coe_le_coe.mpr hN)
    exact (stoppedValue_of_eq (u := X) (τ := fun ω' ↦ min (τ ω') N) hmin).trans
      (stoppedValueAtTop_of_eq_coe hτ).symm

/-- At any sample point `ω` where `X N ω` converges to `ℱ.limitProcess X μ ω`, the truncated
extended stopped values `stoppedValueAtTop X ℱ μ (τ ⊓ N) ω` converge to
`stoppedValueAtTop X ℱ μ τ ω` as `N → ∞`. -/
theorem tendsto_stoppedValueAtTop_min_const {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [TopologicalSpace E] [Zero E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {τ : Ω → WithTop ℕ} {ω : Ω}
    (hlim : Tendsto (fun N ↦ X N ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) :
    Tendsto (fun N : ℕ ↦ stoppedValueAtTop X ℱ μ (fun ω' ↦ min (τ ω') N) ω)
      atTop (𝓝 (stoppedValueAtTop X ℱ μ τ ω)) := by
  have heq : (fun N : ℕ ↦ stoppedValueAtTop X ℱ μ (fun ω' ↦ min (τ ω') N) ω) =
      fun N : ℕ ↦ stoppedValue X (fun ω' ↦ min (τ ω') N) ω := by
    ext N
    exact congrFun (stoppedValueAtTop_min_const_eq_stoppedValue X ℱ μ τ N) ω
  rw [heq]
  exact tendsto_stoppedValue_min_const_stoppedValueAtTop hlim

end ClosureAndMeasurability

end MeasureTheory
