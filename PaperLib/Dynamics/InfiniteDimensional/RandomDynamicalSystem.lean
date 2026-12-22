module

public import PaperLib.Dynamics.Ergodic.GroupSystem
public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.Dynamics.Ergodic.AddCircle

/-!
# Random Dynamical Systems, Measurable Flows, and Tempered Random Sets

This module develops continuous-time random dynamical systems (RDS), random sets, norm radii,
temperedness, and Castaing measurable selection on metric and normed phase spaces:

1. **Measurable flows and metric dynamical systems**: `Dynamics.Random.IsMeasurableFlow`,
   `Dynamics.Random.IsMetricDynamicalSystem`, invariant full-measure restrictions, and witnesses
   on `UnitAddCircle`, `Bool`, and `ℝ`.
2. **Continuous random dynamical systems**: `Dynamics.Random.IsContinuousRDS`, cocycle calculus,
   base/state restrictions, semigroup bridges, `Dynamics.Random.expContractionRDS`, and witnesses.
3. **Random sets, norm radii, and temperedness**: `Dynamics.Random.IsRandomSet`,
   `Dynamics.Random.IsBoundedRandomSet`, `Dynamics.Random.IsCompactRandomSet`,
   `Dynamics.Random.IsAECompactRandomSet`, `Dynamics.Random.setNormRadius`,
   `Dynamics.Random.realSetNormRadius`, `Dynamics.Random.IsTemperedRVAt`,
   `Dynamics.Random.IsTemperedRV`, `Dynamics.Random.IsTemperedRandomSet`, and witnesses.
4. **Castaing measurable selection theorem**:
   `Dynamics.Random.IsRandomSet.exists_seq_measurable_selector` and norm-radius measurability.

## Main declarations

- `Dynamics.Random.IsMeasurableFlow`, `Dynamics.Random.IsMetricDynamicalSystem`,
  `Dynamics.Random.IsMetricDynamicalSystem.restrict_invariant`,
  `Dynamics.Random.isMetricDynamicalSystem_unitAddCircle`.
- `Dynamics.Random.IsContinuousRDS`, `Dynamics.Random.IsContinuousSemigroup.isContinuousRDS_const`,
  `Dynamics.Random.expContractionRDS`, `Dynamics.Random.isContinuousRDS_expContractionRDS`.
- `Dynamics.Random.IsRandomSet`, `Dynamics.Random.isRandomSet_iff_measurable_infDist`,
  `Dynamics.Random.IsBoundedRandomSet`, `Dynamics.Random.IsCompactRandomSet`,
  `Dynamics.Random.IsAECompactRandomSet`.
- `Dynamics.Random.setNormRadius`, `Dynamics.Random.realSetNormRadius`,
  `Dynamics.Random.setNormRadius_ne_top_of_isBounded`, `Dynamics.Random.realSetNormRadius_le`.
- `Dynamics.Random.IsTemperedRVAt`, `Dynamics.Random.IsTemperedRV`,
  `Dynamics.Random.IsTemperedRandomSet`, `Dynamics.Random.isTemperedRandomSet_const_of_isBounded`,
  `Dynamics.Random.IsTemperedRandomSet.mono`,
  `Dynamics.Random.isTemperedRandomSet_closedBall_zero`,
  `Dynamics.Random.not_isTemperedRV_exp_abs`.
- `Dynamics.Random.IsRandomSet.exists_seq_measurable_selector`,
  `Dynamics.Random.IsRandomSet.measurable_setNormRadius`.

## References

* Anhui Gu, Yangrong Li, Jia Li, *A random attractor for stochastic porous media equations on
  infinite lattices*, arXiv:1409.5938 (2014) (source licensed under CC BY 3.0).
-/

public section

namespace Dynamics.Random

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Measurable flows and metric dynamical systems -/

section MeasurableFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable flow on `(Ω, ℱ)` is a family `θ : ℝ → Ω → Ω` jointly measurable on `ℝ × Ω`
with `θ 0 ω = ω` and `θ (s + t) ω = θ t (θ s ω)`. -/
def IsMeasurableFlow (θ : ℝ → Ω → Ω) : Prop :=
  Measurable (fun p : ℝ × Ω ↦ θ p.1 p.2) ∧
    (∀ ω : Ω, θ 0 ω = ω) ∧ (∀ s t : ℝ, ∀ ω : Ω, θ (s + t) ω = θ t (θ s ω))

/-- Definitional equality unfolding `Dynamics.Random.IsMeasurableFlow`. -/
lemma isMeasurableFlow_def :
    IsMeasurableFlow (Ω := Ω) = fun θ ↦
      Measurable (fun p : ℝ × Ω ↦ θ p.1 p.2) ∧
        (∀ ω : Ω, θ 0 ω = ω) ∧ (∀ s t : ℝ, ∀ ω : Ω, θ (s + t) ω = θ t (θ s ω)) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsMeasurableFlow`. -/
@[simp, grind =]
lemma isMeasurableFlow_iff {θ : ℝ → Ω → Ω} :
    IsMeasurableFlow θ ↔
      Measurable (fun p : ℝ × Ω ↦ θ p.1 p.2) ∧
        (∀ ω : Ω, θ 0 ω = ω) ∧ (∀ s t : ℝ, ∀ ω : Ω, θ (s + t) ω = θ t (θ s ω)) :=
  Iff.rfl

/-- Joint measurability of `(t, ω) ↦ θ t ω` extracted from `IsMeasurableFlow θ`. -/
lemma IsMeasurableFlow.measurable_uncurry {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) :
    Measurable (fun p : ℝ × Ω ↦ θ p.1 p.2) :=
  (isMeasurableFlow_iff.mp hθ).1

/-- For each fixed `t : ℝ`, `θ t : Ω → Ω` is measurable under `IsMeasurableFlow θ`. -/
lemma IsMeasurableFlow.measurable {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) (t : ℝ) :
    Measurable (θ t) :=
  hθ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Identity at time `0` for a measurable flow `θ`. -/
lemma IsMeasurableFlow.map_zero {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) (ω : Ω) : θ 0 ω = ω :=
  (isMeasurableFlow_iff.mp hθ).2.1 ω

/-- Additive flow law `θ (s + t) ω = θ t (θ s ω)` for a measurable flow `θ`. -/
lemma IsMeasurableFlow.map_add {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) (s t : ℝ) (ω : Ω) :
    θ (s + t) ω = θ t (θ s ω) :=
  (isMeasurableFlow_iff.mp hθ).2.2 s t ω

/-- Backward time reversal `θ (-t) (θ t ω) = ω` for a measurable flow `θ`. -/
lemma IsMeasurableFlow.neg_comp {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) (t : ℝ) (ω : Ω) :
    θ (-t) (θ t ω) = ω := by
  rw [← hθ.map_add t (-t) ω, add_neg_cancel, hθ.map_zero ω]

/-- Forward time cancellation `θ t (θ (-t) ω) = ω` for a measurable flow `θ`. -/
lemma IsMeasurableFlow.comp_neg {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) (t : ℝ) (ω : Ω) :
    θ t (θ (-t) ω) = ω := by
  rw [← hθ.map_add (-t) t ω, neg_add_cancel, hθ.map_zero ω]

/-- Every time-`t` map of a measurable flow is bijective. -/
lemma IsMeasurableFlow.bijective {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) (t : ℝ) :
    Function.Bijective (θ t) :=
  Function.bijective_iff_has_inverse.mpr ⟨θ (-t), hθ.neg_comp t, hθ.comp_neg t⟩

/-- Each time slice `θ t` of a measurable flow as a measurable equivalence `Ω ≃ᵐ Ω`. -/
def IsMeasurableFlow.measurableEquiv {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ) (t : ℝ) :
    Ω ≃ᵐ Ω where
  toFun := θ t
  invFun := θ (-t)
  left_inv := hθ.neg_comp t
  right_inv := hθ.comp_neg t
  measurable_toFun := hθ.measurable t
  measurable_invFun := hθ.measurable (-t)

/-- The stationary identity flow `(t, ω) ↦ ω` is a measurable flow on any measurable space `Ω`. -/
theorem isMeasurableFlow_id : IsMeasurableFlow (fun (_ : ℝ) (ω : Ω) ↦ ω) :=
  isMeasurableFlow_iff.mpr ⟨measurable_snd, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The real translation flow `(t, ω) ↦ ω + t` is a measurable flow on `ℝ`. -/
theorem isMeasurableFlow_add : IsMeasurableFlow (fun (t ω : ℝ) ↦ ω + t) :=
  isMeasurableFlow_iff.mpr
    ⟨(continuous_snd.add continuous_fst).measurable, fun _ ↦ add_zero _,
      fun _ _ _ ↦ (add_assoc _ _ _).symm⟩

/-- On any nontrivial measurable space `Ω`, there exists `θ : ℝ → Ω → Ω` that is not a flow. -/
theorem exists_not_isMeasurableFlow [Nontrivial Ω] : ∃ θ : ℝ → Ω → Ω, ¬ IsMeasurableFlow θ := by
  rcases exists_pair_ne Ω with ⟨x, y, hxy⟩
  exact ⟨fun _ _ ↦ y, fun h ↦ hxy (h.map_zero x).symm⟩

end MeasurableFlow

section MetricDynamicalSystem

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A metric dynamical system `(Ω, ℱ, μ, θ)` is a probability space `(Ω, ℱ, μ)` with a
measure-preserving, ergodic measurable flow `θ : ℝ → Ω → Ω`. -/
def IsMetricDynamicalSystem (θ : ℝ → Ω → Ω) (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧
    IsMeasurableFlow θ ∧ IsFamilyMeasurePreserving θ μ ∧ IsFamilyErgodic θ μ

/-- Definitional equality unfolding `Dynamics.Random.IsMetricDynamicalSystem`. -/
lemma isMetricDynamicalSystem_def :
    IsMetricDynamicalSystem (Ω := Ω) = fun θ μ ↦
      IsProbabilityMeasure μ ∧
        IsMeasurableFlow θ ∧ IsFamilyMeasurePreserving θ μ ∧ IsFamilyErgodic θ μ := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsMetricDynamicalSystem`. -/
@[simp, grind =]
lemma isMetricDynamicalSystem_iff {θ : ℝ → Ω → Ω} {μ : Measure Ω} :
    IsMetricDynamicalSystem θ μ ↔
      IsProbabilityMeasure μ ∧
        IsMeasurableFlow θ ∧ IsFamilyMeasurePreserving θ μ ∧ IsFamilyErgodic θ μ :=
  Iff.rfl

/-- Constructor from `[IsProbabilityMeasure μ]`, `IsMeasurableFlow θ`, and `IsFamilyErgodic θ μ`. -/
lemma isMetricDynamicalSystem_of_isFamilyErgodic {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    [hprob : IsProbabilityMeasure μ] (hθ : IsMeasurableFlow θ) (herg : IsFamilyErgodic θ μ) :
    IsMetricDynamicalSystem θ μ :=
  isMetricDynamicalSystem_iff.mpr ⟨hprob, hθ, herg.isFamilyMeasurePreserving, herg⟩

/-- Extract `IsProbabilityMeasure μ` from `IsMetricDynamicalSystem θ μ`. -/
lemma IsMetricDynamicalSystem.isProbabilityMeasure {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    (h : IsMetricDynamicalSystem θ μ) : IsProbabilityMeasure μ :=
  (isMetricDynamicalSystem_iff.mp h).1

/-- Extract `IsMeasurableFlow θ` from `IsMetricDynamicalSystem θ μ`. -/
lemma IsMetricDynamicalSystem.isMeasurableFlow {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    (h : IsMetricDynamicalSystem θ μ) : IsMeasurableFlow θ :=
  (isMetricDynamicalSystem_iff.mp h).2.1

/-- Extract `IsFamilyMeasurePreserving θ μ` from `IsMetricDynamicalSystem θ μ`. -/
lemma IsMetricDynamicalSystem.isFamilyMeasurePreserving {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    (h : IsMetricDynamicalSystem θ μ) : IsFamilyMeasurePreserving θ μ :=
  (isMetricDynamicalSystem_iff.mp h).2.2.1

/-- Extract `IsFamilyErgodic θ μ` from `IsMetricDynamicalSystem θ μ`. -/
lemma IsMetricDynamicalSystem.isFamilyErgodic {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    (h : IsMetricDynamicalSystem θ μ) : IsFamilyErgodic θ μ :=
  (isMetricDynamicalSystem_iff.mp h).2.2.2

/-- Any measurable function into a nonempty countably separated space that is a.e. invariant under
a metric dynamical system is almost everywhere constant. -/
theorem IsMetricDynamicalSystem.ae_const_of_invariant {E : Type*} [Nonempty E]
    [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    {θ : ℝ → Ω → Ω} {μ : Measure Ω} (h : IsMetricDynamicalSystem θ μ) {f : Ω → E}
    (hf : Measurable f) (hinv : ∀ t : ℝ, f ∘ θ t =ᵐ[μ] f) :
    ∃ c : E, f =ᵐ[μ] Function.const Ω c :=
  h.isFamilyErgodic.ae_const_of_invariant hf hinv

/-- Restricting a metric dynamical system `(θ, μ)` to a measurable, strictly `θ`-invariant,
full-measure subset `S : Set Ω` yields a metric dynamical system on `S` for `μ.comap Subtype.val`.
-/
theorem IsMetricDynamicalSystem.restrict_invariant {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    (h : IsMetricDynamicalSystem θ μ) {S : Set Ω} (hS_meas : MeasurableSet S)
    (hS_inv : ∀ t : ℝ, ∀ ω ∈ S, θ t ω ∈ S) (hS_full : μ S = 1) :
    IsMetricDynamicalSystem (fun (t : ℝ) (ω : S) ↦ (⟨θ t ω.val, hS_inv t ω.val ω.property⟩ : S))
      (μ.comap Subtype.val) := by
  have hprob_amb := h.isProbabilityMeasure
  let θ_S : ℝ → S → S := fun t ω ↦ ⟨θ t ω.val, hS_inv t ω.val ω.property⟩
  let μ_S : Measure S := μ.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : S → Ω) := MeasurableEmbedding.subtypeVal hS_meas
  have hae_S : ∀ᵐ ω ∂μ, ω ∈ S := by
    rw [Filter.eventually_iff, mem_ae_iff]
    exact (prob_compl_eq_zero_iff hS_meas).mpr hS_full
  have hae_range : ∀ᵐ ω ∂μ, ω ∈ Set.range (Subtype.val : S → Ω) := by
    simpa [Subtype.range_coe] using hae_S
  have hprob_S : IsProbabilityMeasure μ_S := hemb.isProbabilityMeasure_comap hae_range
  have hflow_S : IsMeasurableFlow θ_S := by
    refine isMeasurableFlow_iff.mpr ⟨?_, fun ω ↦ Subtype.ext (h.isMeasurableFlow.map_zero ω.val),
      fun s t ω ↦ Subtype.ext (h.isMeasurableFlow.map_add s t ω.val)⟩
    exact (h.isMeasurableFlow.measurable_uncurry.comp
      (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))).subtype_mk
  have hval_map : μ_S.map (Subtype.val : S → Ω) = μ := by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hae_S
  have hval_mp : MeasurePreserving (Subtype.val : S → Ω) μ_S μ := ⟨measurable_subtypeVal, hval_map⟩
  have hmp_S : IsFamilyMeasurePreserving θ_S μ_S := fun t ↦ by
    refine ⟨hflow_S.measurable t, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (hflow_S.measurable t) hA, hemb.comap_apply, hemb.comap_apply]
    have hE_meas : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hA
    have himg : Subtype.val '' ((θ_S t) ⁻¹' A) = θ t ⁻¹' (Subtype.val '' A) ∩ S := by
      ext ω
      refine ⟨fun ⟨p, hp, hω⟩ ↦ hω ▸ ⟨⟨θ_S t p, hp, rfl⟩, p.property⟩,
        fun ⟨⟨q, hq, hqω⟩, hωS⟩ ↦ ⟨⟨ω, hωS⟩, ?_, rfl⟩⟩
      change θ_S t ⟨ω, hωS⟩ ∈ A
      rwa [show θ_S t ⟨ω, hωS⟩ = q from Subtype.ext hqω.symm]
    rw [himg, ← Measure.restrict_apply' hS_meas, Measure.restrict_eq_self_of_ae_mem hae_S]
    exact (h.isFamilyMeasurePreserving t).measure_preimage hE_meas.nullMeasurableSet
  refine isMetricDynamicalSystem_iff.mpr ⟨hprob_S, hflow_S, hmp_S, hmp_S, fun A hA hA_inv ↦ ?_⟩
  let E : Set Ω := Subtype.val '' A
  have hE_meas : MeasurableSet E := hemb.measurableSet_image.mpr hA
  have hE_inv : ∀ t : ℝ, θ t ⁻¹' E =ᵐ[μ] E := fun t ↦ by
    have hae_sub : ∀ᵐ ω : S ∂μ_S, (θ t ω.val ∈ E) ↔ (ω.val ∈ E) := by
      filter_upwards [Filter.eventuallyEqSet_iff.mp (hA_inv t)] with ω hω
      change ((θ_S t ω).val ∈ Subtype.val '' A) ↔ (ω.val ∈ Subtype.val '' A)
      rwa [Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image]
    have hae_amb : ∀ᵐ ω ∂μ, (θ t ω ∈ E) ↔ (ω ∈ E) := by
      have hm_eq : MeasurableSet {x : Ω | θ t x ∈ E ↔ x ∈ E} := by
        have h1 : MeasurableSet (θ t ⁻¹' E) := h.isMeasurableFlow.measurable t hE_meas
        have heq : {x : Ω | θ t x ∈ E ↔ x ∈ E} =
            ((θ t ⁻¹' E) ∩ E) ∪ ((θ t ⁻¹' E)ᶜ ∩ Eᶜ) := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
            Set.mem_preimage, Set.mem_compl_iff]; tauto
        rw [heq]
        exact (h1.inter hE_meas).union (h1.compl.inter hE_meas.compl)
      rw [← hval_map, ae_map_iff measurable_subtypeVal.aemeasurable hm_eq]
      exact hae_sub
    exact Filter.eventuallyEqSet_iff.mpr hae_amb
  rcases h.isFamilyErgodic.2 E hE_meas hE_inv with hE0 | hEc0
  · left
    rwa [← hemb.comap_apply] at hE0
  · right
    have hpre_compl : (Subtype.val : S → Ω) ⁻¹' Eᶜ = Aᶜ := by ext ω; simp [E]
    rwa [← hval_mp.measure_preimage hE_meas.compl.nullMeasurableSet, hpre_compl] at hEc0

/-- Concrete `[Nontrivial]` witness: translation `(t, x) ↦ x + (t : UnitAddCircle)` on
`UnitAddCircle` with Haar probability measure `volume` is a metric dynamical system. -/
theorem isMetricDynamicalSystem_unitAddCircle :
    IsMetricDynamicalSystem (fun (t : ℝ) (x : UnitAddCircle) ↦ x + (t : UnitAddCircle))
      (volume : Measure UnitAddCircle) := by
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hflow : IsMeasurableFlow (fun (t : ℝ) (x : UnitAddCircle) ↦ x + (t : UnitAddCircle)) :=
    isMeasurableFlow_iff.mpr
      ⟨(continuous_snd.add ((QuotientAddGroup.continuous_mk).comp continuous_fst)).measurable,
        fun _ ↦ by simp, fun _ _ _ ↦ by simp [add_assoc]⟩
  have hmp : IsFamilyMeasurePreserving
      (fun (t : ℝ) (x : UnitAddCircle) ↦ x + (t : UnitAddCircle))
      (volume : Measure UnitAddCircle) :=
    fun t ↦ measurePreserving_add_right volume (t : UnitAddCircle)
  refine isMetricDynamicalSystem_iff.mpr ⟨hprob, hflow, hmp, hmp, fun s hs hinv ↦ ?_⟩
  let u : ℕ → UnitAddCircle := fun n ↦ (((1 : ℝ) / ((n + 2 : ℕ) : ℝ) * 1 : ℝ) : UnitAddCircle)
  have hu_ord : ∀ n : ℕ, addOrderOf (u n) = n + 2 := fun n ↦ by
    simpa [u] using AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) (m := 1)
      (n := n + 2) (by omega) (Nat.gcd_one_left _)
  have hu_vadd : ∀ n : ℕ, (u n +ᵥ s : Set UnitAddCircle) =ᵐ[volume] s := fun n ↦ by
    let t_n : ℝ := (1 : ℝ) / ((n + 2 : ℕ) : ℝ) * 1
    have h_eq : (u n +ᵥ s : Set UnitAddCircle) =
        (fun x : UnitAddCircle ↦ x + ((-t_n : ℝ) : UnitAddCircle)) ⁻¹' s := by
      ext x
      simp only [u, t_n, Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage,
        QuotientAddGroup.mk_neg]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have : (t_n : UnitAddCircle) + y + -(t_n : UnitAddCircle) = y := by abel
          rwa [← hyx, this],
        fun hx ↦ ⟨x + -(t_n : UnitAddCircle), hx, by abel⟩⟩
    rw [h_eq]
    exact hinv (-t_n)
  have hu_top : Tendsto (addOrderOf ∘ u) atTop atTop := by
    simp_rw [Function.comp_def, hu_ord]
    exact (tendsto_add_atTop_nat 2).comp tendsto_id
  rcases AddCircle.ae_empty_or_univ_of_forall_vadd_ae_eq_self hs.nullMeasurableSet hu_vadd hu_top
    with h0 | h1
  · exact Or.inl (ae_eq_empty.mp h0)
  · exact Or.inr (by simpa [ae_eq_univ] using h1)

/-- Non-tautology witness on `Bool`: the identity flow with uniform probability measure is
measurable and measure-preserving, yet fails ergodicity. -/
theorem not_isMetricDynamicalSystem_id_uniformBool :
    ∃ (θ : ℝ → Bool → Bool) (μ : Measure Bool),
      IsProbabilityMeasure μ ∧ IsMeasurableFlow θ ∧ IsFamilyMeasurePreserving θ μ ∧
        ¬ IsMetricDynamicalSystem θ μ := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  refine ⟨fun _ b ↦ b, μ, hprob, isMeasurableFlow_id, fun _ ↦ MeasurePreserving.id μ, fun h ↦ ?_⟩
  rcases h.isFamilyErgodic.2 {true} MeasurableSet.of_discrete (fun _ ↦ Filter.EventuallyEqSet.rfl)
    with h0 | hc0
  · simp [μ] at h0
  · have hf0 : μ {false} = 0 := measure_mono_null (by simp) hc0
    simp [μ] at hf0

/-- Non-tautology witness on `ℝ`: translation preserves Lebesgue `volume`, yet `volume` is not a
probability measure. -/
theorem not_isMetricDynamicalSystem_add_volume :
    IsMeasurableFlow (fun (t ω : ℝ) ↦ ω + t) ∧
      IsFamilyMeasurePreserving (fun (t ω : ℝ) ↦ ω + t) (volume : Measure ℝ) ∧
      ¬ IsMetricDynamicalSystem (fun (t ω : ℝ) ↦ ω + t) (volume : Measure ℝ) := by
  refine ⟨isMeasurableFlow_add, fun t ↦ measurePreserving_add_right volume t, fun hmds ↦ ?_⟩
  have h1 : (volume : Measure ℝ) Set.univ = 1 := hmds.isProbabilityMeasure.measure_univ
  simp at h1

end MetricDynamicalSystem

/-! ### 2. Continuous random dynamical systems -/

section ContinuousRDS

section CoreRDS

variable {Ω H : Type*} [MeasurableSpace Ω] [TopologicalSpace H] [MeasurableSpace H]

/-- A continuous random dynamical system (RDS) over `θ : ℝ → Ω → Ω` is a jointly measurable
cocycle `φ : ℝ≥0 → Ω → H → H` continuous in the state `x ∈ H`, equal to `id` at `t = 0`, and
satisfying `φ (s + t) ω x = φ t (θ s ω) (φ s ω x)`. -/
def IsContinuousRDS (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) : Prop :=
  Measurable (fun p : ℝ≥0 × Ω × H ↦ φ p.1 p.2.1 p.2.2) ∧
    (∀ (t : ℝ≥0) (ω : Ω), Continuous (φ t ω)) ∧
    (∀ (ω : Ω) (x : H), φ 0 ω x = x) ∧
    (∀ (s t : ℝ≥0) (ω : Ω) (x : H), φ (s + t) ω x = φ t (θ (s : ℝ) ω) (φ s ω x))

/-- Definitional equality unfolding `Dynamics.Random.IsContinuousRDS`. -/
lemma isContinuousRDS_def (θ : ℝ → Ω → Ω) :
    IsContinuousRDS (Ω := Ω) (H := H) θ = fun φ ↦
      Measurable (fun p : ℝ≥0 × Ω × H ↦ φ p.1 p.2.1 p.2.2) ∧
        (∀ (t : ℝ≥0) (ω : Ω), Continuous (φ t ω)) ∧
        (∀ (ω : Ω) (x : H), φ 0 ω x = x) ∧
        (∀ (s t : ℝ≥0) (ω : Ω) (x : H), φ (s + t) ω x = φ t (θ (s : ℝ) ω) (φ s ω x)) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsContinuousRDS`. -/
@[simp, grind =]
lemma isContinuousRDS_iff {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} :
    IsContinuousRDS θ φ ↔
      Measurable (fun p : ℝ≥0 × Ω × H ↦ φ p.1 p.2.1 p.2.2) ∧
        (∀ (t : ℝ≥0) (ω : Ω), Continuous (φ t ω)) ∧
        (∀ (ω : Ω) (x : H), φ 0 ω x = x) ∧
        (∀ (s t : ℝ≥0) (ω : Ω) (x : H), φ (s + t) ω x = φ t (θ (s : ℝ) ω) (φ s ω x)) :=
  Iff.rfl

/-- Joint measurability of `(t, ω, x) ↦ φ t ω x` extracted from `IsContinuousRDS θ φ`. -/
lemma IsContinuousRDS.measurable_uncurry {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) : Measurable (fun p : ℝ≥0 × Ω × H ↦ φ p.1 p.2.1 p.2.2) :=
  (isContinuousRDS_iff.mp hφ).1

/-- State continuity of `φ t ω : H → H` extracted from `IsContinuousRDS θ φ`. -/
lemma IsContinuousRDS.continuous {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) (t : ℝ≥0) (ω : Ω) : Continuous (φ t ω) :=
  (isContinuousRDS_iff.mp hφ).2.1 t ω

/-- Identity property `φ 0 ω x = x` extracted from `IsContinuousRDS θ φ`. -/
lemma IsContinuousRDS.map_zero {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) (ω : Ω) (x : H) : φ 0 ω x = x :=
  (isContinuousRDS_iff.mp hφ).2.2.1 ω x

/-- Cocycle composition identity `φ (s + t) ω x = φ t (θ s ω) (φ s ω x)`. -/
lemma IsContinuousRDS.map_add {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) (s t : ℝ≥0) (ω : Ω) (x : H) :
    φ (s + t) ω x = φ t (θ (s : ℝ) ω) (φ s ω x) :=
  (isContinuousRDS_iff.mp hφ).2.2.2 s t ω x

/-- Set-image identity `φ 0 ω '' B = B` for a continuous RDS. -/
lemma IsContinuousRDS.image_zero {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) (ω : Ω) (B : Set H) : φ 0 ω '' B = B := by
  ext y; simp [hφ.map_zero]

/-- Set-image cocycle identity `φ (s + t) ω '' B = φ t (θ s ω) '' (φ s ω '' B)`. -/
lemma IsContinuousRDS.image_add {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) (s t : ℝ≥0) (ω : Ω) (B : Set H) :
    φ (s + t) ω '' B = φ t (θ (s : ℝ) ω) '' (φ s ω '' B) := by
  rw [Set.image_image]
  exact Set.image_congr fun x _ ↦ hφ.map_add s t ω x

/-- For fixed `t : ℝ≥0` and `ω : Ω`, `φ t ω : H → H` is measurable. -/
lemma IsContinuousRDS.measurable {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) (t : ℝ≥0) (ω : Ω) : Measurable (φ t ω) :=
  hφ.measurable_uncurry.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- For fixed `t : ℝ≥0` and `x : H`, `ω ↦ φ t ω x` is measurable. -/
lemma IsContinuousRDS.measurable_eval {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) (t : ℝ≥0) (x : H) : Measurable (fun ω ↦ φ t ω x) :=
  hφ.measurable_uncurry.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

/-- Restricting a continuous RDS `φ` over `θ` to a `θ`-invariant subset `S : Set Ω` preserves
`IsContinuousRDS`. -/
theorem IsContinuousRDS.restrict {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) {S : Set Ω} (hS : ∀ t : ℝ, ∀ ω ∈ S, θ t ω ∈ S) :
    IsContinuousRDS (fun (t : ℝ) (ω : S) ↦ (⟨θ t ω.val, hS t ω.val ω.property⟩ : S))
      (fun (t : ℝ≥0) (ω : S) (x : H) ↦ φ t ω.val x) := by
  refine isContinuousRDS_iff.mpr ⟨?_, fun t ω ↦ hφ.continuous t ω.val, fun ω x ↦ hφ.map_zero ω.val
      x,
    fun s t ω x ↦ hφ.map_add s t ω.val x⟩
  exact hφ.measurable_uncurry.comp
    (measurable_fst.prodMk ((measurable_subtypeVal.comp measurable_snd.fst).prodMk
      measurable_snd.snd))

/-- Restricting a continuous RDS `φ` to a forward-invariant subset `X : Set H` yields a
continuous RDS on the subspace `X`. -/
theorem IsContinuousRDS.restrict_state {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hφ : IsContinuousRDS θ φ) {X : Set H}
    (hX : ∀ (t : ℝ≥0) (ω : Ω) ⦃x : H⦄, x ∈ X → φ t ω x ∈ X) :
    IsContinuousRDS θ (fun (t : ℝ≥0) (ω : Ω) (x : X) ↦ (⟨φ t ω x.val, hX t ω x.property⟩ : X)) := by
  refine isContinuousRDS_iff.mpr
    ⟨?_, fun t ω ↦ ((hφ.continuous t ω).comp continuous_subtypeVal).subtype_mk _,
      fun ω x ↦ Subtype.ext (hφ.map_zero ω x.val),
      fun s t ω x ↦ Subtype.ext (hφ.map_add s t ω x.val)⟩
  exact (hφ.measurable_uncurry.comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_subtypeVal.comp measurable_snd.snd)))).subtype_mk

/-- Bridge from autonomous continuous semigroups: any `IsContinuousSemigroup S` with jointly
measurable `(t, x) ↦ S (t : ℝ) x` on `ℝ≥0 × H` lifts to a constant-in-`ω` continuous RDS. -/
theorem IsContinuousSemigroup.isContinuousRDS_const (θ : ℝ → Ω → Ω)
    {S : ℝ → H → H} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    (hS_meas : Measurable (fun p : ℝ≥0 × H ↦ S (p.1 : ℝ) p.2)) :
    IsContinuousRDS θ (fun (t : ℝ≥0) (_ : Ω) (x : H) ↦ S (t : ℝ) x) := by
  refine isContinuousRDS_iff.mpr
    ⟨hS_meas.comp (measurable_fst.prodMk measurable_snd.snd),
      fun t _ ↦ hS.continuous_map t.val_nonneg, fun _ x ↦ hS.map_zero x, fun s t _ x ↦ ?_⟩
  simp only [NNReal.coe_add]
  rw [add_comm (s : ℝ) (t : ℝ)]
  exact hS.map_add t.val_nonneg s.val_nonneg x

/-- Autonomous semigroup bridge assuming joint continuity on `ℝ≥0 × H` and a Borel phase space. -/
theorem IsContinuousSemigroup.isContinuousRDS_const_of_continuous [BorelSpace H]
    (θ : ℝ → Ω → Ω) {S : ℝ → H → H} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    (hS_cont : Continuous (fun p : ℝ≥0 × H ↦ S (p.1 : ℝ) p.2)) :
    IsContinuousRDS θ (fun (t : ℝ≥0) (_ : Ω) (x : H) ↦ S (t : ℝ) x) :=
  IsContinuousSemigroup.isContinuousRDS_const θ hS hS_cont.measurable

/-- Non-tautology witness: on nonempty `Ω` and nontrivial `H`, some map fails `IsContinuousRDS`. -/
theorem exists_not_isContinuousRDS [Nonempty Ω] [Nontrivial H] (θ : ℝ → Ω → Ω) :
    ∃ φ : ℝ≥0 → Ω → H → H, ¬ IsContinuousRDS θ φ := by
  rcases exists_pair_ne H with ⟨x, y, hxy⟩
  exact ⟨fun _ _ _ ↦ y, fun h ↦ hxy (h.map_zero (Classical.arbitrary Ω) x).symm⟩

end CoreRDS

section ExpContractionRDS

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift of `PaperLib.Dynamics.Semigroup.expContractionFlow` to a continuous-time RDS
`(t, ω, x) ↦ exp (-γ * t) • x`. -/
noncomputable def expContractionRDS (γ : ℝ) (t : ℝ≥0) (_ : Ω) (x : E) : E :=
  PaperLib.Dynamics.Semigroup.expContractionFlow γ (t : ℝ) x

/-- Definitional equality unfolding `Dynamics.Random.expContractionRDS`. -/
lemma expContractionRDS_def (γ : ℝ) :
    expContractionRDS (Ω := Ω) (E := E) γ =
      fun (t : ℝ≥0) (_ : Ω) (x : E) ↦
        PaperLib.Dynamics.Semigroup.expContractionFlow γ (t : ℝ) x := by
  rfl

/-- Pointwise evaluation of `Dynamics.Random.expContractionRDS`. -/
@[simp, grind =]
lemma expContractionRDS_apply (γ : ℝ) (t : ℝ≥0) (ω : Ω) (x : E) :
    expContractionRDS γ t ω x = Real.exp (-γ * (t : ℝ)) • x := by
  rfl

/-- Norm scaling identity `‖expContractionRDS γ t ω x‖ = Real.exp (-γ * t) * ‖x‖`. -/
lemma norm_expContractionRDS (γ : ℝ) (t : ℝ≥0) (ω : Ω) (x : E) :
    ‖expContractionRDS γ t ω x‖ = Real.exp (-γ * (t : ℝ)) * ‖x‖ := by
  rw [expContractionRDS_apply]
  exact PaperLib.Dynamics.Semigroup.norm_expContractionFlow γ (t : ℝ) x

/-- For every `γ : ℝ` and driving map `θ`, `expContractionRDS γ` is a continuous RDS on `E`. -/
theorem isContinuousRDS_expContractionRDS [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    (θ : ℝ → Ω → Ω) (γ : ℝ) :
    IsContinuousRDS θ (expContractionRDS (Ω := Ω) (E := E) γ) := by
  have hcont : Continuous
      (fun p : ℝ≥0 × E ↦ PaperLib.Dynamics.Semigroup.expContractionFlow γ (p.1 : ℝ) p.2) := by
    simp_rw [PaperLib.Dynamics.Semigroup.expContractionFlow_apply]
    exact (Real.continuous_exp.comp
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst))).smul continuous_snd
  have h := IsContinuousSemigroup.isContinuousRDS_const_of_continuous θ
    (PaperLib.Dynamics.Semigroup.isContinuousSemigroup_expContractionFlow γ) hcont
  rwa [← expContractionRDS_def γ] at h

/-- Active non-autonomous `ω`-dependent witness: for any measurable flow `θ` and measurable
`u : Ω → E`, `(t, ω, x) ↦ e^{-γ t}(x - u(ω)) + u(θ_t ω)` is a continuous RDS over `θ`. -/
theorem exists_nonautonomous_isContinuousRDS [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {θ : ℝ → Ω → Ω} (hθ : IsMeasurableFlow θ)
    (γ : ℝ) (u : Ω → E) (hu : Measurable u) :
    IsContinuousRDS θ (fun (t : ℝ≥0) (ω : Ω) (x : E) ↦
      PaperLib.Dynamics.Semigroup.expContractionFlow γ (t : ℝ) (x - u ω) + u (θ (t : ℝ) ω)) := by
  refine isContinuousRDS_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · have h_exp : Measurable (fun p : ℝ≥0 × Ω × E ↦ Real.exp (-γ * (p.1 : ℝ))) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        measurable_fst
    have h_diff : Measurable (fun p : ℝ≥0 × Ω × E ↦ p.2.2 - u p.2.1) :=
      measurable_snd.snd.sub (hu.comp measurable_snd.fst)
    have h_uθ : Measurable (fun p : ℝ≥0 × Ω × E ↦ u (θ (p.1 : ℝ) p.2.1)) :=
      hu.comp (hθ.measurable_uncurry.comp
        ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd.fst))
    simp_rw [PaperLib.Dynamics.Semigroup.expContractionFlow_apply]
    exact (h_exp.smul h_diff).add h_uθ
  · intro t ω
    simp_rw [PaperLib.Dynamics.Semigroup.expContractionFlow_apply]
    exact (continuous_const.smul (continuous_id.sub continuous_const)).add continuous_const
  · intro ω x
    simp [PaperLib.Dynamics.Semigroup.expContractionFlow_apply, hθ.map_zero ω]
  · intro s t ω x
    simp only [PaperLib.Dynamics.Semigroup.expContractionFlow_apply, NNReal.coe_add,
      add_sub_cancel_right, smul_smul, ← Real.exp_add, hθ.map_add (s : ℝ) (t : ℝ) ω]
    rw [show -γ * (t : ℝ) + -γ * (s : ℝ) = -γ * ((s : ℝ) + (t : ℝ)) by ring]

/-- Concrete non-tautology witness on `ℝ`: `(t, ω, x) ↦ x + (t : ℝ) ^ 2` fails the cocycle law. -/
theorem not_isContinuousRDS_add_sq [MeasurableSpace Ω] [Nonempty Ω] (θ : ℝ → Ω → Ω) :
    ¬ IsContinuousRDS θ (fun (t : ℝ≥0) (_ : Ω) (x : ℝ) ↦ x + (t : ℝ) ^ 2) := by
  intro h
  have h12 := h.map_add 1 1 (Classical.arbitrary Ω) 0
  norm_num at h12

end ExpContractionRDS

end ContinuousRDS

/-! ### 3. Random sets, norm radii, and temperedness -/

section RandomSets

section PseudoMetricRandomSet

variable {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]

/-- A set-valued map `B : Ω → Set H` is a **random set** if `ω ↦ Metric.infEDist x (B ω)` is
measurable for every `x : H`. -/
def IsRandomSet (B : Ω → Set H) : Prop :=
  ∀ x : H, Measurable fun ω ↦ Metric.infEDist x (B ω)

/-- Definitional equality unfolding `Dynamics.Random.IsRandomSet`. -/
lemma isRandomSet_def :
    IsRandomSet (Ω := Ω) (H := H) =
      fun B ↦ ∀ x : H, Measurable fun ω ↦ Metric.infEDist x (B ω) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsRandomSet`. -/
@[simp, grind =]
lemma isRandomSet_iff {B : Ω → Set H} :
    IsRandomSet B ↔ ∀ x : H, Measurable fun ω ↦ Metric.infEDist x (B ω) :=
  Iff.rfl

/-- For nonempty-valued `B : Ω → Set H`, `IsRandomSet B` is equivalent to measurability of
`ω ↦ Metric.infDist x (B ω)` for every `x : H`. -/
theorem isRandomSet_iff_measurable_infDist {B : Ω → Set H} (hne : ∀ ω, (B ω).Nonempty) :
    IsRandomSet B ↔ ∀ x : H, Measurable fun ω ↦ Metric.infDist x (B ω) := by
  rw [isRandomSet_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simp_rw [Metric.infDist]; exact (h x).ennreal_toReal
  · have h_eq : (fun ω ↦ Metric.infEDist x (B ω)) =
        fun ω ↦ ENNReal.ofReal (Metric.infDist x (B ω)) := by
      ext ω; exact (ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hne ω))).symm
    rw [h_eq]; exact ENNReal.measurable_ofReal.comp (h x)

/-- The constant empty set `ω ↦ ∅` is a random set. -/
lemma isRandomSet_empty : IsRandomSet (fun _ : Ω ↦ (∅ : Set H)) :=
  isRandomSet_iff.mpr fun _ ↦ measurable_const

/-- Any constant set-valued map `ω ↦ s` is a random set. -/
lemma isRandomSet_const (s : Set H) : IsRandomSet (fun _ : Ω ↦ s) :=
  isRandomSet_iff.mpr fun _ ↦ measurable_const

/-- The singleton map `ω ↦ {f ω}` of any measurable `f : Ω → H` is a random set. -/
lemma isRandomSet_singleton [MeasurableSpace H] [OpensMeasurableSpace H]
    {f : Ω → H} (hf : Measurable f) : IsRandomSet (fun ω ↦ ({f ω} : Set H)) :=
  isRandomSet_iff.mpr fun x ↦ by
    simp_rw [Metric.infEDist_singleton]; exact (measurable_edist_right (x := x)).comp hf

/-- For fixed `x₀ : H` and measurable `r : Ω → ℝ`, `ω ↦ Metric.closedBall x₀ (r ω)` is a random set.
-/
theorem isRandomSet_closedBall (x₀ : H) {r : Ω → ℝ} (hr : Measurable r) :
    IsRandomSet (fun ω ↦ Metric.closedBall x₀ (r ω)) := by
  rw [isRandomSet_iff]
  intro x
  have hanti : Antitone (fun R : ℝ ↦ Metric.infEDist x (Metric.closedBall x₀ R)) :=
    fun _ _ hR ↦ Metric.infEDist_anti (Metric.closedBall_subset_closedBall hR)
  exact hanti.measurable.comp hr

/-- Pointwise closure preserves `IsRandomSet`. -/
lemma isRandomSet_closure {B : Ω → Set H} :
    IsRandomSet (fun ω ↦ closure (B ω)) ↔ IsRandomSet B := by
  simp only [isRandomSet_iff, Metric.infEDist_closure]

/-- On nonempty `H`, the emptiness locus `{ω | B ω = ∅}` of a random set `B` is measurable. -/
lemma IsRandomSet.measurableSet_empty [Nonempty H] {B : Ω → Set H} (hB : IsRandomSet B) :
    MeasurableSet {ω : Ω | B ω = ∅} := by
  let x₀ : H := Classical.arbitrary H
  have h_eq : {ω : Ω | B ω = ∅} = (fun ω ↦ Metric.infEDist x₀ (B ω)) ⁻¹' {⊤} := by
    ext ω; simp [Metric.infEDist_eq_top_iff]
  rw [h_eq]
  exact (isRandomSet_iff.mp hB x₀) (measurableSet_singleton ⊤)

/-- Concrete non-tautology witness: on `ℝ` with the pullback σ-algebra under `x ↦ x ^ 2`,
`x ↦ {x}` is not a random set. -/
theorem not_isRandomSet_comap_sq :
    ¬ @IsRandomSet ℝ ℝ (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) _
      (fun x ↦ ({x} : Set ℝ)) := by
  intro h
  have h0 : @Measurable ℝ ℝ≥0∞
      (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) _
      (fun ω ↦ Metric.infEDist (1 : ℝ) {ω}) := h 1
  rcases h0 (measurableSet_Iio (a := (1 : ℝ≥0∞))) with ⟨t, _, ht⟩
  have h1 : (1 : ℝ) ∈ (fun x : ℝ ↦ x ^ 2) ⁻¹' t := by rw [ht]; simp
  have hm1 : (-1 : ℝ) ∈ (fun x : ℝ ↦ x ^ 2) ⁻¹' t := by simpa using h1
  rw [ht] at hm1
  simp only [Set.mem_preimage, Metric.infEDist_singleton, Set.mem_Iio, edist_dist,
    Real.dist_eq, show |(1 : ℝ) - (-1)| = 2 by norm_num, ENNReal.ofReal_ofNat] at hm1
  exact not_lt_of_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2) hm1

/-- A set-valued map `B : Ω → Set H` is a **bounded random set** if there exist `x₀ : H` and
measurable `r : Ω → ℝ` with `∀ ω, 0 < r ω` and `∀ ω, B ω ⊆ Metric.closedBall x₀ (r ω)`. -/
def IsBoundedRandomSet (B : Ω → Set H) : Prop :=
  ∃ (x₀ : H) (r : Ω → ℝ), Measurable r ∧ (∀ ω, 0 < r ω) ∧ ∀ ω, B ω ⊆ Metric.closedBall x₀ (r ω)

/-- Definitional equality unfolding `Dynamics.Random.IsBoundedRandomSet`. -/
lemma isBoundedRandomSet_def :
    IsBoundedRandomSet (Ω := Ω) (H := H) = fun B ↦
      ∃ (x₀ : H) (r : Ω → ℝ), Measurable r ∧ (∀ ω, 0 < r ω) ∧
        ∀ ω, B ω ⊆ Metric.closedBall x₀ (r ω) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsBoundedRandomSet`. -/
@[simp, grind =]
lemma isBoundedRandomSet_iff {B : Ω → Set H} :
    IsBoundedRandomSet B ↔
      ∃ (x₀ : H) (r : Ω → ℝ), Measurable r ∧ (∀ ω, 0 < r ω) ∧
        ∀ ω, B ω ⊆ Metric.closedBall x₀ (r ω) :=
  Iff.rfl

/-- Every fiber `B ω` of a bounded random set is bornologically bounded in `H`. -/
lemma IsBoundedRandomSet.isBounded {B : Ω → Set H} (hB : IsBoundedRandomSet B) (ω : Ω) :
    Bornology.IsBounded (B ω) := by
  rcases isBoundedRandomSet_iff.mp hB with ⟨x₀, r, _, _, hsub⟩
  exact Metric.isBounded_closedBall.subset (hsub ω)

/-- Pointwise subset monotonicity for `IsBoundedRandomSet`. -/
lemma IsBoundedRandomSet.mono {B₁ B₂ : Ω → Set H} (hB₂ : IsBoundedRandomSet B₂)
    (hsub : ∀ ω, B₁ ω ⊆ B₂ ω) : IsBoundedRandomSet B₁ := by
  rcases isBoundedRandomSet_iff.mp hB₂ with ⟨x₀, r, hr_meas, hr_pos, hr_sub⟩
  exact isBoundedRandomSet_iff.mpr ⟨x₀, r, hr_meas, hr_pos, fun ω ↦ (hsub ω).trans (hr_sub ω)⟩

/-- Any constant bounded set `ω ↦ s` in a nonempty pseudometric space is a bounded random set. -/
lemma isBoundedRandomSet_const_of_isBounded [Nonempty H] {s : Set H}
    (hs : Bornology.IsBounded s) : IsBoundedRandomSet (fun _ : Ω ↦ s) := by
  let x₀ : H := Classical.arbitrary H
  rcases hs.subset_closedBall x₀ with ⟨R, hR⟩
  refine isBoundedRandomSet_iff.mpr ⟨x₀, fun _ ↦ max R 1, measurable_const,
    fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun _ ↦ ?_⟩
  exact hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))

/-- A random closed ball with positive measurable radius is a bounded random set. -/
lemma isBoundedRandomSet_closedBall (x₀ : H) {r : Ω → ℝ}
    (hr_meas : Measurable r) (hr_pos : ∀ ω, 0 < r ω) :
    IsBoundedRandomSet (fun ω ↦ Metric.closedBall x₀ (r ω)) :=
  isBoundedRandomSet_iff.mpr ⟨x₀, r, hr_meas, hr_pos, fun _ ↦ Subset.rfl⟩

/-- Non-tautology witness: on nonempty `Ω`, `ω ↦ (univ : Set ℝ)` is not a bounded random set. -/
theorem not_isBoundedRandomSet_univ [Nonempty Ω] :
    ¬ IsBoundedRandomSet (fun _ : Ω ↦ (Set.univ : Set ℝ)) := by
  intro hB
  rcases (hB.isBounded (Classical.arbitrary Ω)).subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  have hmem : max R 0 + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmem
  linarith [le_max_left R 0]

/-- A set-valued map `B : Ω → Set H` is a **compact random set** if `IsRandomSet B` and
`∀ ω, IsCompact (B ω)`. -/
def IsCompactRandomSet (B : Ω → Set H) : Prop :=
  IsRandomSet B ∧ ∀ ω, IsCompact (B ω)

/-- Definitional equality unfolding `Dynamics.Random.IsCompactRandomSet`. -/
lemma isCompactRandomSet_def :
    IsCompactRandomSet (Ω := Ω) (H := H) = fun B ↦ IsRandomSet B ∧ ∀ ω, IsCompact (B ω) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsCompactRandomSet`. -/
@[simp, grind =]
lemma isCompactRandomSet_iff {B : Ω → Set H} :
    IsCompactRandomSet B ↔ IsRandomSet B ∧ ∀ ω, IsCompact (B ω) :=
  Iff.rfl

/-- Extract `IsRandomSet B` from `IsCompactRandomSet B`. -/
lemma IsCompactRandomSet.isRandomSet {B : Ω → Set H} (hB : IsCompactRandomSet B) : IsRandomSet B :=
  (isCompactRandomSet_iff.mp hB).1

/-- Extract fiberwise compactness from `IsCompactRandomSet B`. -/
lemma IsCompactRandomSet.isCompact {B : Ω → Set H} (hB : IsCompactRandomSet B) (ω : Ω) :
    IsCompact (B ω) :=
  (isCompactRandomSet_iff.mp hB).2 ω

/-- Every fiber of a compact random set is bounded. -/
lemma IsCompactRandomSet.isBounded {B : Ω → Set H} (hB : IsCompactRandomSet B) (ω : Ω) :
    Bornology.IsBounded (B ω) :=
  (hB.isCompact ω).isBounded

/-- Any constant compact set `ω ↦ K` is a compact random set. -/
lemma isCompactRandomSet_const_of_isCompact {K : Set H} (hK : IsCompact K) :
    IsCompactRandomSet (fun _ : Ω ↦ K) :=
  isCompactRandomSet_iff.mpr ⟨isRandomSet_const K, fun _ ↦ hK⟩

/-- Non-tautology witness: `ω ↦ Ici (0 : ℝ)` is a random set yet not a compact random set. -/
theorem not_isCompactRandomSet_Ici [Nonempty Ω] :
    IsRandomSet (fun _ : Ω ↦ Set.Ici (0 : ℝ)) ∧
      ¬ IsCompactRandomSet (fun _ : Ω ↦ Set.Ici (0 : ℝ)) := by
  refine ⟨isRandomSet_const _, fun h ↦ ?_⟩
  rcases (h.isBounded (Classical.arbitrary Ω)).subset_closedBall 0 with ⟨R, hR⟩
  have hmem : max R 0 + 1 ∈ Metric.closedBall (0 : ℝ) R :=
    hR (show (0 : ℝ) ≤ max R 0 + 1 by positivity)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmem
  linarith [le_max_left R 0]

/-- A set-valued map `B : Ω → Set H` is an **almost-everywhere compact random set** for `μ` if
`IsRandomSet B` and `∀ᵐ ω ∂μ, IsCompact (B ω)`. -/
def IsAECompactRandomSet (B : Ω → Set H) (μ : Measure Ω) : Prop :=
  IsRandomSet B ∧ ∀ᵐ ω ∂μ, IsCompact (B ω)

/-- Definitional equality unfolding `Dynamics.Random.IsAECompactRandomSet`. -/
lemma isAECompactRandomSet_def :
    IsAECompactRandomSet (Ω := Ω) (H := H) =
      fun B μ ↦ IsRandomSet B ∧ ∀ᵐ ω ∂μ, IsCompact (B ω) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsAECompactRandomSet`. -/
@[simp, grind =]
lemma isAECompactRandomSet_iff {B : Ω → Set H} {μ : Measure Ω} :
    IsAECompactRandomSet B μ ↔ IsRandomSet B ∧ ∀ᵐ ω ∂μ, IsCompact (B ω) :=
  Iff.rfl

/-- Extract `IsRandomSet B` from `IsAECompactRandomSet B μ`. -/
lemma IsAECompactRandomSet.isRandomSet {B : Ω → Set H} {μ : Measure Ω}
    (hB : IsAECompactRandomSet B μ) : IsRandomSet B :=
  (isAECompactRandomSet_iff.mp hB).1

/-- Extract `μ`-almost-everywhere compactness from `IsAECompactRandomSet B μ`. -/
lemma IsAECompactRandomSet.ae_isCompact {B : Ω → Set H} {μ : Measure Ω}
    (hB : IsAECompactRandomSet B μ) : ∀ᵐ ω ∂μ, IsCompact (B ω) :=
  (isAECompactRandomSet_iff.mp hB).2

/-- Every compact random set is almost-everywhere compact for any measure `μ`. -/
lemma IsCompactRandomSet.isAECompactRandomSet {B : Ω → Set H} (hB : IsCompactRandomSet B)
    (μ : Measure Ω) : IsAECompactRandomSet B μ :=
  isAECompactRandomSet_iff.mpr ⟨hB.isRandomSet, Eventually.of_forall hB.isCompact⟩

/-- Almost every fiber of an a.e. compact random set is bounded. -/
lemma IsAECompactRandomSet.ae_isBounded {B : Ω → Set H} {μ : Measure Ω}
    (hB : IsAECompactRandomSet B μ) : ∀ᵐ ω ∂μ, Bornology.IsBounded (B ω) :=
  hB.ae_isCompact.mono fun _ h ↦ h.isBounded

end PseudoMetricRandomSet

section MetricRandomSet

variable {Ω H : Type*} [MeasurableSpace Ω] [MetricSpace H]

/-- In a metric space `H`, every fiber of a compact random set is closed. -/
lemma IsCompactRandomSet.isClosed {B : Ω → Set H} (hB : IsCompactRandomSet B) (ω : Ω) :
    IsClosed (B ω) :=
  (hB.isCompact ω).isClosed

/-- In a metric space `H`, almost every fiber of an a.e. compact random set is closed. -/
lemma IsAECompactRandomSet.ae_isClosed {B : Ω → Set H} {μ : Measure Ω}
    (hB : IsAECompactRandomSet B μ) : ∀ᵐ ω ∂μ, IsClosed (B ω) :=
  hB.ae_isCompact.mono fun _ h ↦ h.isClosed

end MetricRandomSet

section NormRadius

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Extended norm radius `⨆ x ∈ s, ‖x‖ₑ` of a subset `s : Set H`. -/
noncomputable def setNormRadius (s : Set H) : ℝ≥0∞ :=
  ⨆ x ∈ s, ‖x‖ₑ

/-- Definitional equality unfolding `Dynamics.Random.setNormRadius`. -/
lemma setNormRadius_def (s : Set H) : setNormRadius s = ⨆ x ∈ s, ‖x‖ₑ := by rfl

/-- Real norm radius `(setNormRadius s).toReal` (guarded against `⊤` by `Bornology.IsBounded s`).
-/
noncomputable def realSetNormRadius (s : Set H) : ℝ :=
  (setNormRadius s).toReal

/-- Definitional equality unfolding `Dynamics.Random.realSetNormRadius`. -/
lemma realSetNormRadius_def (s : Set H) : realSetNormRadius s = (setNormRadius s).toReal := by rfl

/-- The extended norm radius of the empty set is `0`. -/
@[simp, grind =]
lemma setNormRadius_empty : setNormRadius (∅ : Set H) = 0 := by simp [setNormRadius_def]

/-- The real norm radius of the empty set is `0`. -/
@[simp, grind =]
lemma realSetNormRadius_empty : realSetNormRadius (∅ : Set H) = 0 := by simp [realSetNormRadius_def]

/-- The extended norm radius of a singleton `{x}` is `‖x‖ₑ`. -/
@[simp, grind =]
lemma setNormRadius_singleton (x : H) : setNormRadius ({x} : Set H) = ‖x‖ₑ := by
  simp [setNormRadius_def]

/-- The real norm radius of a singleton `{x}` is `‖x‖`. -/
@[simp, grind =]
lemma realSetNormRadius_singleton (x : H) : realSetNormRadius ({x} : Set H) = ‖x‖ := by
  simp [realSetNormRadius_def]

/-- Every element `x ∈ s` satisfies `‖x‖ₑ ≤ setNormRadius s`. -/
lemma enorm_le_setNormRadius {s : Set H} {x : H} (hx : x ∈ s) : ‖x‖ₑ ≤ setNormRadius s := by
  rw [setNormRadius_def]
  exact le_iSup₂ (f := fun y (_ : y ∈ s) ↦ ‖y‖ₑ) x hx

/-- Upper bound characterization of `Dynamics.Random.setNormRadius`. -/
lemma setNormRadius_le_iff {s : Set H} {r : ℝ≥0∞} : setNormRadius s ≤ r ↔ ∀ x ∈ s, ‖x‖ₑ ≤ r := by
  rw [setNormRadius_def]; exact iSup₂_le_iff

/-- Monotonicity of `Dynamics.Random.setNormRadius` under subset inclusion. -/
lemma setNormRadius_mono {s t : Set H} (h : s ⊆ t) : setNormRadius s ≤ setNormRadius t :=
  setNormRadius_le_iff.mpr fun _ hx ↦ enorm_le_setNormRadius (h hx)

/-- Upper bound `setNormRadius (Metric.closedBall 0 r) ≤ ENNReal.ofReal r`. -/
lemma setNormRadius_closedBall_zero_le (r : ℝ) :
    setNormRadius (Metric.closedBall (0 : H) r) ≤ ENNReal.ofReal r := by
  refine setNormRadius_le_iff.mpr fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  simpa [eNorm_eq_nnNorm] using ENNReal.ofReal_le_ofReal hx

/-- Exact evaluation `setNormRadius (Metric.closedBall 0 r) = ENNReal.ofReal r` on any nontrivial
real normed vector space. -/
theorem setNormRadius_closedBall_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (r : ℝ) : setNormRadius (Metric.closedBall (0 : E) r) = ENNReal.ofReal r := by
  refine le_antisymm (setNormRadius_closedBall_zero_le r) ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos hr]; exact bot_le
  · rcases exists_ne (0 : E) with ⟨v, hv⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let x : E := (r / ‖v‖) • v
    have hx_norm : ‖x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    have hx_mem : x ∈ Metric.closedBall (0 : E) r := by
      rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
    have hx_enorm : ‖x‖ₑ = ENNReal.ofReal r := by rw [← ofReal_norm, hx_norm]
    exact hx_enorm ▸ enorm_le_setNormRadius hx_mem

/-- `Dynamics.Random.realSetNormRadius` is always nonnegative. -/
lemma realSetNormRadius_nonneg (s : Set H) : 0 ≤ realSetNormRadius s := ENNReal.toReal_nonneg

/-- Upper bound `realSetNormRadius (Metric.closedBall 0 r) ≤ max r 0`. -/
lemma realSetNormRadius_closedBall_zero_le (r : ℝ) :
    realSetNormRadius (Metric.closedBall (0 : H) r) ≤ max r 0 := by
  rw [realSetNormRadius_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (setNormRadius_closedBall_zero_le r)).trans_eq
    (by rw [ENNReal.toReal_ofReal'])

/-- Exact evaluation `realSetNormRadius (Metric.closedBall 0 r) = max r 0` on a nontrivial normed
space. -/
theorem realSetNormRadius_closedBall_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (r : ℝ) : realSetNormRadius (Metric.closedBall (0 : E) r) = max r 0 := by
  rw [realSetNormRadius_def, setNormRadius_closedBall_zero, ENNReal.toReal_ofReal']

/-- For every bounded set `s : Set H`, `setNormRadius s ≠ ⊤`. -/
theorem setNormRadius_ne_top_of_isBounded {s : Set H} (hs : Bornology.IsBounded s) :
    setNormRadius s ≠ ⊤ := by
  rcases hs.subset_closedBall (0 : H) with ⟨R, hR⟩
  exact ((setNormRadius_mono hR).trans (setNormRadius_closedBall_zero_le R)).trans_lt
    ENNReal.ofReal_lt_top |>.ne

/-- `setNormRadius s < ⊤` if and only if `s` is bounded in `H`. -/
theorem setNormRadius_lt_top_iff_isBounded {s : Set H} :
    setNormRadius s < ⊤ ↔ Bornology.IsBounded s := by
  refine ⟨fun hlt ↦ (Metric.isBounded_closedBall (x := (0 : H))
      (r := realSetNormRadius s)).subset fun x hx ↦ ?_,
    fun hs ↦ (setNormRadius_ne_top_of_isBounded hs).lt_top⟩
  rw [Metric.mem_closedBall, dist_zero_right, realSetNormRadius_def]
  have hx_le : ‖x‖ₑ ≤ setNormRadius s := enorm_le_setNormRadius hx
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hlt.ne] at hx_le
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx_le

/-- On any bounded set `s : Set H`, `ENNReal.ofReal (realSetNormRadius s) = setNormRadius s`. -/
lemma ofReal_realSetNormRadius {s : Set H} (hs : Bornology.IsBounded s) :
    ENNReal.ofReal (realSetNormRadius s) = setNormRadius s := by
  rw [realSetNormRadius_def, ENNReal.ofReal_toReal (setNormRadius_ne_top_of_isBounded hs)]

/-- If `0 ≤ r` and `‖x‖ ≤ r` for all `x ∈ s`, then `realSetNormRadius s ≤ r`. -/
theorem realSetNormRadius_le {s : Set H} {r : ℝ} (hr : 0 ≤ r) (hs : ∀ x ∈ s, ‖x‖ ≤ r) :
    realSetNormRadius s ≤ r := by
  have hsub : s ⊆ Metric.closedBall (0 : H) r := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hs x hx
  have hle : setNormRadius s ≤ ENNReal.ofReal r :=
    (setNormRadius_mono hsub).trans (setNormRadius_closedBall_zero_le r)
  rw [realSetNormRadius_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hr)

/-- On any bounded set `s : Set H`, every `x ∈ s` satisfies `‖x‖ ≤ realSetNormRadius s`. -/
lemma norm_le_realSetNormRadius {s : Set H} (hs : Bornology.IsBounded s) {x : H} (hx : x ∈ s) :
    ‖x‖ ≤ realSetNormRadius s := by
  rw [realSetNormRadius_def]
  simpa using ENNReal.toReal_mono (setNormRadius_ne_top_of_isBounded hs) (enorm_le_setNormRadius hx)

/-- Monotonicity of `Dynamics.Random.realSetNormRadius` when the larger set is bounded. -/
lemma realSetNormRadius_mono {s t : Set H} (ht : Bornology.IsBounded t) (hsub : s ⊆ t) :
    realSetNormRadius s ≤ realSetNormRadius t := by
  rw [realSetNormRadius_def, realSetNormRadius_def]
  exact ENNReal.toReal_mono (setNormRadius_ne_top_of_isBounded ht) (setNormRadius_mono hsub)

/-- A bounded random set admits a strictly positive measurable radius bound centered at `0`. -/
lemma IsBoundedRandomSet.exists_norm_radius_bound {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Set H} (hB : IsBoundedRandomSet B) :
    ∃ r : Ω → ℝ, Measurable r ∧ (∀ ω, 0 < r ω) ∧ ∀ ω, B ω ⊆ Metric.closedBall (0 : H) (r ω) := by
  rcases isBoundedRandomSet_iff.mp hB with ⟨x₀, r, hr_meas, hr_pos, hr_sub⟩
  refine ⟨fun ω ↦ r ω + ‖x₀‖, hr_meas.add_const _, fun ω ↦ by positivity [hr_pos ω],
    fun ω x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' := hr_sub ω hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx'
  calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    _ ≤ r ω + ‖x₀‖ := by linarith

end NormRadius

section Tempered

section TemperedRV

variable {Ω : Type*}

/-- `r : Ω → ℝ` is **tempered at `ω`** under `θ` if `exp (-γ * t) * |r (θ (-t) ω)| → 0` as
`t → +∞` for every `γ > 0`. -/
def IsTemperedRVAt (θ : ℝ → Ω → Ω) (r : Ω → ℝ) (ω : Ω) : Prop :=
  ∀ γ : ℝ, 0 < γ → Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * |r (θ (-t) ω)|) atTop (𝓝 0)

/-- Definitional equality unfolding `Dynamics.Random.IsTemperedRVAt`. -/
lemma isTemperedRVAt_def (θ : ℝ → Ω → Ω) (r : Ω → ℝ) (ω : Ω) :
    IsTemperedRVAt θ r ω =
      ∀ γ : ℝ, 0 < γ → Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * |r (θ (-t) ω)|) atTop (𝓝 0) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsTemperedRVAt`. -/
@[simp, grind =]
lemma isTemperedRVAt_iff {θ : ℝ → Ω → Ω} {r : Ω → ℝ} {ω : Ω} :
    IsTemperedRVAt θ r ω ↔
      ∀ γ : ℝ, 0 < γ → Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * |r (θ (-t) ω)|) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `IsTemperedRVAt` for everywhere nonnegative functions `r : Ω → ℝ`. -/
lemma isTemperedRVAt_iff_of_nonneg {θ : ℝ → Ω → Ω} {r : Ω → ℝ} (hr : ∀ ω, 0 ≤ r ω) {ω : Ω} :
    IsTemperedRVAt θ r ω ↔
      ∀ γ : ℝ, 0 < γ → Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * r (θ (-t) ω)) atTop (𝓝 0) := by
  simp only [isTemperedRVAt_iff, abs_of_nonneg (hr _)]

/-- Any constant function `ω ↦ c` is tempered at every `ω : Ω` under any `θ`. -/
lemma isTemperedRVAt_const (θ : ℝ → Ω → Ω) (c : ℝ) (ω : Ω) : IsTemperedRVAt θ (fun _ ↦ c) ω :=
  fun _ hγ ↦ by
    simpa [mul_comm] using
      PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ |c|

/-- Monotonicity of `IsTemperedRVAt` under pointwise absolute bounds. -/
lemma IsTemperedRVAt.mono {θ : ℝ → Ω → Ω} {r₁ r₂ : Ω → ℝ} {ω : Ω}
    (hr₂ : IsTemperedRVAt θ r₂ ω) (hle : ∀ ω', |r₁ ω'| ≤ |r₂ ω'|) : IsTemperedRVAt θ r₁ ω :=
  fun γ hγ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hr₂ γ hγ)
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    fun _ ↦ mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le

/-- Sum of two functions tempered at `ω` is tempered at `ω`. -/
lemma IsTemperedRVAt.add {θ : ℝ → Ω → Ω} {r₁ r₂ : Ω → ℝ} {ω : Ω}
    (h₁ : IsTemperedRVAt θ r₁ ω) (h₂ : IsTemperedRVAt θ r₂ ω) :
    IsTemperedRVAt θ (fun ω' ↦ r₁ ω' + r₂ ω') ω := fun γ hγ ↦ by
  have hsum : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * |r₁ (θ (-t) ω)| +
      Real.exp (-γ * t) * |r₂ (θ (-t) ω)|) atTop (𝓝 0) := by
    simpa using (h₁ γ hγ).add (h₂ γ hγ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) fun t ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le

/-- Constant scalar multiplication preserves `IsTemperedRVAt`. -/
lemma IsTemperedRVAt.const_mul {θ : ℝ → Ω → Ω} {r : Ω → ℝ} {ω : Ω}
    (h : IsTemperedRVAt θ r ω) (c : ℝ) : IsTemperedRVAt θ (fun ω' ↦ c * r ω') ω := fun γ hγ ↦ by
  have hmul : Tendsto (fun t : ℝ ↦ |c| * (Real.exp (-γ * t) * |r (θ (-t) ω)|)) atTop (𝓝 0) := by
    simpa using (h γ hγ).const_mul |c|
  exact hmul.congr fun t ↦ by rw [abs_mul]; ring

variable [MeasurableSpace Ω]

/-- `r : Ω → ℝ` is `μ`-a.e. **tempered** under `θ` if `IsTemperedRVAt θ r ω` holds `μ`-a.e. -/
def IsTemperedRV (θ : ℝ → Ω → Ω) (μ : Measure Ω) (r : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, IsTemperedRVAt θ r ω

/-- Definitional equality unfolding `Dynamics.Random.IsTemperedRV`. -/
lemma isTemperedRV_def (θ : ℝ → Ω → Ω) (μ : Measure Ω) (r : Ω → ℝ) :
    IsTemperedRV θ μ r = ∀ᵐ ω ∂μ, IsTemperedRVAt θ r ω := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsTemperedRV`. -/
@[simp, grind =]
lemma isTemperedRV_iff {θ : ℝ → Ω → Ω} {μ : Measure Ω} {r : Ω → ℝ} :
    IsTemperedRV θ μ r ↔ ∀ᵐ ω ∂μ, IsTemperedRVAt θ r ω :=
  Iff.rfl

/-- Any constant function is a tempered random variable for every `(θ, μ)`. -/
lemma isTemperedRV_const (θ : ℝ → Ω → Ω) (μ : Measure Ω) (c : ℝ) :
    IsTemperedRV θ μ (fun _ ↦ c) :=
  isTemperedRV_iff.mpr (Eventually.of_forall (isTemperedRVAt_const θ c))

/-- Monotonicity of `IsTemperedRV` under pointwise absolute bounds. -/
lemma IsTemperedRV.mono {θ : ℝ → Ω → Ω} {μ : Measure Ω} {r₁ r₂ : Ω → ℝ}
    (hr₂ : IsTemperedRV θ μ r₂) (hle : ∀ ω, |r₁ ω| ≤ |r₂ ω|) : IsTemperedRV θ μ r₁ := by
  filter_upwards [isTemperedRV_iff.mp hr₂] with ω hω
  exact hω.mono hle

/-- Sum of two tempered random variables is tempered. -/
lemma IsTemperedRV.add {θ : ℝ → Ω → Ω} {μ : Measure Ω} {r₁ r₂ : Ω → ℝ}
    (h₁ : IsTemperedRV θ μ r₁) (h₂ : IsTemperedRV θ μ r₂) :
    IsTemperedRV θ μ (fun ω ↦ r₁ ω + r₂ ω) := by
  filter_upwards [isTemperedRV_iff.mp h₁, isTemperedRV_iff.mp h₂] with ω ha hb
  exact ha.add hb

/-- Constant scalar multiplication preserves `IsTemperedRV`. -/
lemma IsTemperedRV.const_mul {θ : ℝ → Ω → Ω} {μ : Measure Ω} {r : Ω → ℝ}
    (h : IsTemperedRV θ μ r) (c : ℝ) : IsTemperedRV θ μ (fun ω ↦ c * r ω) := by
  filter_upwards [isTemperedRV_iff.mp h] with ω hω
  exact hω.const_mul c

end TemperedRV

section TemperedRandomSet

variable {Ω H : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup H]

/-- `B : Ω → Set H` is a **tempered random set** for `(θ, μ)` if `B` is a bounded random set
whose real norm radius decays subexponentially along `θ (-t) ω` for `μ`-almost every `ω`. -/
def IsTemperedRandomSet (θ : ℝ → Ω → Ω) (μ : Measure Ω) (B : Ω → Set H) : Prop :=
  IsRandomSet B ∧ IsBoundedRandomSet B ∧
    ∀ᵐ ω ∂μ, ∀ γ : ℝ, 0 < γ →
      Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * realSetNormRadius (B (θ (-t) ω))) atTop (𝓝 0)

/-- Definitional equality unfolding `Dynamics.Random.IsTemperedRandomSet`. -/
lemma isTemperedRandomSet_def (θ : ℝ → Ω → Ω) (μ : Measure Ω) (B : Ω → Set H) :
    IsTemperedRandomSet θ μ B =
      (IsRandomSet B ∧ IsBoundedRandomSet B ∧
        ∀ᵐ ω ∂μ, ∀ γ : ℝ, 0 < γ →
          Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * realSetNormRadius (B (θ (-t) ω)))
            atTop (𝓝 0)) := by
  rfl

/-- Logical characterization of `Dynamics.Random.IsTemperedRandomSet`. -/
@[simp, grind =]
lemma isTemperedRandomSet_iff {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Ω → Set H} :
    IsTemperedRandomSet θ μ B ↔
      IsRandomSet B ∧ IsBoundedRandomSet B ∧
        ∀ᵐ ω ∂μ, ∀ γ : ℝ, 0 < γ →
          Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * realSetNormRadius (B (θ (-t) ω)))
            atTop (𝓝 0) :=
  Iff.rfl

/-- Extract `IsRandomSet B` from `IsTemperedRandomSet θ μ B`. -/
lemma IsTemperedRandomSet.isRandomSet {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Ω → Set H}
    (hB : IsTemperedRandomSet θ μ B) : IsRandomSet B :=
  (isTemperedRandomSet_iff.mp hB).1

/-- Extract `IsBoundedRandomSet B` from `IsTemperedRandomSet θ μ B`. -/
lemma IsTemperedRandomSet.isBoundedRandomSet {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Ω → Set H}
    (hB : IsTemperedRandomSet θ μ B) : IsBoundedRandomSet B :=
  (isTemperedRandomSet_iff.mp hB).2.1

/-- Extract `μ`-almost-everywhere temperedness of the real norm radius. -/
lemma IsTemperedRandomSet.ae_tempered {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Ω → Set H}
    (hB : IsTemperedRandomSet θ μ B) :
    ∀ᵐ ω ∂μ, ∀ γ : ℝ, 0 < γ →
      Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * realSetNormRadius (B (θ (-t) ω))) atTop (𝓝 0) :=
  (isTemperedRandomSet_iff.mp hB).2.2

/-- The real norm radius `ω ↦ realSetNormRadius (B ω)` of a tempered random set is tempered. -/
lemma IsTemperedRandomSet.isTemperedRV {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Ω → Set H}
    (hB : IsTemperedRandomSet θ μ B) : IsTemperedRV θ μ (fun ω ↦ realSetNormRadius (B ω)) := by
  rw [isTemperedRV_iff]
  filter_upwards [hB.ae_tempered] with ω hω
  exact (isTemperedRVAt_iff_of_nonneg (fun _ ↦ realSetNormRadius_nonneg _)).mpr hω

/-- Characterization of `IsTemperedRandomSet` via `IsTemperedRV` of `realSetNormRadius`. -/
lemma isTemperedRandomSet_iff_isTemperedRV {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Ω → Set H} :
    IsTemperedRandomSet θ μ B ↔
      IsRandomSet B ∧ IsBoundedRandomSet B ∧
        IsTemperedRV θ μ (fun ω ↦ realSetNormRadius (B ω)) := by
  simp only [isTemperedRandomSet_iff, isTemperedRV_iff,
    isTemperedRVAt_iff_of_nonneg (fun _ ↦ realSetNormRadius_nonneg _)]

/-- Any constant bounded set `ω ↦ B₀` is a tempered random set for every `(θ, μ)`. -/
theorem isTemperedRandomSet_const_of_isBounded (θ : ℝ → Ω → Ω) (μ : Measure Ω) {B₀ : Set H}
    (hB₀ : Bornology.IsBounded B₀) : IsTemperedRandomSet θ μ (fun _ ↦ B₀) := by
  refine isTemperedRandomSet_iff.mpr ⟨isRandomSet_const B₀,
    isBoundedRandomSet_const_of_isBounded hB₀, Eventually.of_forall fun _ _ hγ ↦ ?_⟩
  simpa [mul_comm] using
    PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ
      (realSetNormRadius B₀)

/-- Subset monotonicity of `IsTemperedRandomSet` assuming `IsRandomSet` for the smaller family. -/
theorem IsTemperedRandomSet.mono {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B₁ B₂ : Ω → Set H}
    (hB₂ : IsTemperedRandomSet θ μ B₂) (hB₁_rand : IsRandomSet B₁)
    (hsub : ∀ ω, B₁ ω ⊆ B₂ ω) : IsTemperedRandomSet θ μ B₁ := by
  refine isTemperedRandomSet_iff.mpr ⟨hB₁_rand, hB₂.isBoundedRandomSet.mono hsub, ?_⟩
  filter_upwards [hB₂.ae_tempered] with ω hω γ hγ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω γ hγ)
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (realSetNormRadius_nonneg _)) fun t ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (realSetNormRadius_mono (hB₂.isBoundedRandomSet.isBounded (θ (-t) ω)) (hsub (θ (-t) ω)))
    (Real.exp_pos _).le

/-- A positive measurable tempered RV `r` defines a tempered random set `ω ↦ closedBall 0 (r ω)`.
-/
theorem isTemperedRandomSet_closedBall_zero (θ : ℝ → Ω → Ω) (μ : Measure Ω) {r : Ω → ℝ}
    (hr_meas : Measurable r) (hr_pos : ∀ ω, 0 < r ω) (hr_temp : IsTemperedRV θ μ r) :
    IsTemperedRandomSet θ μ (fun ω ↦ Metric.closedBall (0 : H) (r ω)) := by
  refine isTemperedRandomSet_iff.mpr ⟨isRandomSet_closedBall 0 hr_meas,
    isBoundedRandomSet_closedBall 0 hr_meas hr_pos, ?_⟩
  filter_upwards [isTemperedRV_iff.mp hr_temp] with ω hω γ hγ
  have hr_lim := (isTemperedRVAt_iff_of_nonneg (fun ω' ↦ (hr_pos ω').le)).mp hω γ hγ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_lim
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (realSetNormRadius_nonneg _)) fun t ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa [max_eq_left (hr_pos _).le] using
    realSetNormRadius_closedBall_zero_le (H := H) (r (θ (-t) ω))

end TemperedRandomSet

section TemperedWitnesses

/-- Pointwise negative witness on `ℝ`: `ω ↦ Real.exp |ω|` fails `IsTemperedRVAt` under
translation `θ t x = x + t`. -/
theorem not_isTemperedRVAt_exp_abs (ω : ℝ) :
    ¬ IsTemperedRVAt (fun (t x : ℝ) ↦ x + t) (fun x : ℝ ↦ Real.exp |x|) ω := by
  intro h
  rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp (h (1 / 2) (by norm_num))) 1 zero_lt_one)
    with ⟨T, hT⟩
  let t : ℝ := max T (2 * |ω|)
  have ht_abs : 2 * |ω| ≤ t := le_max_right T (2 * |ω|)
  have ht_lt := hT t (le_max_left T (2 * |ω|))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
    abs_of_pos (Real.exp_pos _), ← Real.exp_add] at ht_lt
  have hexp_ge : 1 ≤ Real.exp (-(1 / 2) * t + |ω + (-t)|) := by
    rw [Real.one_le_exp_iff]
    have h1 : t - ω ≤ |ω + (-t)| := by
      simpa [sub_eq_add_neg, neg_add_rev] using neg_le_abs (ω + (-t))
    linarith [le_abs_self ω]
  linarith

/-- Negative witness on `ℝ`: for every nonzero `μ : Measure ℝ`, `ω ↦ Real.exp |ω|` is not
`μ`-tempered under translation. -/
theorem not_isTemperedRV_exp_abs (μ : Measure ℝ) [NeZero μ] :
    ¬ IsTemperedRV (fun (t x : ℝ) ↦ x + t) μ (fun x : ℝ ↦ Real.exp |x|) := by
  intro h
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  rcases (isTemperedRV_iff.mp h).exists with ⟨ω, hω⟩
  exact not_isTemperedRVAt_exp_abs ω hω

/-- Witness on `(ℝ, μ)` with `[NeZero μ]`: `ω ↦ closedBall 0 (exp |ω|)` is a bounded random set
that is not tempered under translation. -/
theorem not_isTemperedRandomSet_closedBall_exp_abs (μ : Measure ℝ) [NeZero μ] :
    IsBoundedRandomSet (fun ω : ℝ ↦ Metric.closedBall (0 : ℝ) (Real.exp |ω|)) ∧
      ¬ IsTemperedRandomSet (fun (t x : ℝ) ↦ x + t) μ
          (fun ω : ℝ ↦ Metric.closedBall (0 : ℝ) (Real.exp |ω|)) := by
  refine ⟨isBoundedRandomSet_closedBall 0 (Real.continuous_exp.comp continuous_abs).measurable
      (fun ω ↦ Real.exp_pos |ω|), fun h ↦ ?_⟩
  have hr : IsTemperedRV (fun (t x : ℝ) ↦ x + t) μ (fun ω : ℝ ↦ Real.exp |ω|) := by
    have h_eq : (fun ω : ℝ ↦ realSetNormRadius (Metric.closedBall (0 : ℝ) (Real.exp |ω|))) =
        fun ω : ℝ ↦ Real.exp |ω| := by
      ext ω; rw [realSetNormRadius_closedBall_zero, max_eq_left (Real.exp_pos |ω|).le]
    simpa [h_eq] using h.isTemperedRV
  exact not_isTemperedRV_exp_abs μ hr

end TemperedWitnesses

end Tempered

end RandomSets

/-! ### 4. Castaing measurable selection theorem -/

section CastaingSelection

private lemma isEffrosMeasurable_of_isRandomSet {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] [SeparableSpace H] {B : Ω → Set H} (hB : IsRandomSet B) :
    MeasureTheory.IsEffrosMeasurable B := by
  intro U hU
  rcases exists_countable_dense H with ⟨D, hD_cnt, hD_dense⟩
  let S : Set (H × ℚ) :=
    {p | p.1 ∈ D ∩ U ∧ 0 < (p.2 : ℝ) ∧ Metric.ball p.1 (p.2 : ℝ) ⊆ U}
  have hS_cnt : S.Countable := ((hD_cnt.mono Set.inter_subset_left).prod Set.countable_univ).mono
    fun ⟨_, _⟩ ⟨hd, _⟩ ↦ Set.mk_mem_prod hd (Set.mem_univ _)
  have h_eq : SetValuedMap.preimage B U =
      ⋃ p ∈ S, (fun ω ↦ Metric.infEDist p.1 (B ω)) ⁻¹' Set.Iio (ENNReal.ofReal (p.2 : ℝ)) := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio,
      exists_prop]
    constructor
    · rintro ⟨y, hyB, hyU⟩
      rcases Metric.isOpen_iff.mp hU y hyU with ⟨ε, hε, hεU⟩
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hε)
      have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      obtain ⟨d, hdD, hd_ball⟩ := Metric.mem_closure_iff.mp (hD_dense y) (q : ℝ) hq_real
      have h_sub : Metric.ball d (q : ℝ) ⊆ U := fun z hz ↦ hεU (by
        rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle_right z y d])
      refine ⟨(d, q), ⟨⟨hdD, h_sub (Metric.mem_ball_self hq_real)⟩, hq_real, h_sub⟩, ?_⟩
      refine (Metric.infEDist_le_edist_of_mem hyB).trans_lt ?_
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hq_real]
      rwa [dist_comm] at hd_ball
    · rintro ⟨⟨d, q⟩, ⟨_, hq_pos, h_sub⟩, h_inf⟩
      rcases Metric.infEDist_lt_iff.mp h_inf with ⟨y, hyB, hy_edist⟩
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hq_pos] at hy_edist
      exact ⟨y, hyB, h_sub (Metric.mem_ball'.mpr hy_edist)⟩
  rw [h_eq]
  exact MeasurableSet.biUnion hS_cnt fun p _ ↦ (isRandomSet_iff.mp hB p.1) measurableSet_Iio

/-- **Castaing measurable selection theorem**: any random set `B : Ω → Set H` with closed nonempty
values in a complete separable metric Borel space admits a sequence of measurable selectors
`f : ℕ → Ω → H` with `f n ω ∈ B ω` and `B ω = closure (Set.range fun n ↦ f n ω)`. -/
theorem IsRandomSet.exists_seq_measurable_selector {Ω H : Type*} [MeasurableSpace Ω]
    [MetricSpace H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {B : Ω → Set H} (hB : IsRandomSet B) (hB_closed : ∀ ω, IsClosed (B ω))
    (hB_ne : ∀ ω, (B ω).Nonempty) :
    ∃ f : ℕ → Ω → H, (∀ n, Measurable (f n)) ∧ (∀ n ω, f n ω ∈ B ω) ∧
      ∀ ω, B ω = closure (Set.range fun n ↦ f n ω) :=
  MeasureTheory.exists_castaing_seq hB_ne hB_closed (isEffrosMeasurable_of_isRandomSet hB)

/-- Measurability of `ω ↦ setNormRadius (B ω)` for a closed nonempty random set in a separable
complete normed Borel space. -/
theorem IsRandomSet.measurable_setNormRadius {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {B : Ω → Set H} (hB : IsRandomSet B) (hB_closed : ∀ ω, IsClosed (B ω))
    (hB_ne : ∀ ω, (B ω).Nonempty) : Measurable (fun ω ↦ setNormRadius (B ω)) := by
  rcases hB.exists_seq_measurable_selector hB_closed hB_ne with ⟨f, hf_meas, hf_mem, hf_dense⟩
  have h_eq : (fun ω ↦ setNormRadius (B ω)) = fun ω ↦ ⨆ n : ℕ, ‖f n ω‖ₑ := by
    ext ω
    refine le_antisymm (setNormRadius_le_iff.mpr fun x hx ↦ ?_)
      (iSup_le fun n ↦ enorm_le_setNormRadius (hf_mem n ω))
    rw [hf_dense ω] at hx
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : H | (⨆ n : ℕ, ‖f n ω‖ₑ) < ‖y‖ₑ} :=
      isOpen_lt continuous_const continuous_eNorm
    rcases Metric.isOpen_iff.mp hopen x hlt with ⟨ε, hε, hball⟩
    rcases Metric.mem_closure_iff.mp hx ε hε with ⟨z, ⟨n, rfl⟩, hxz⟩
    have hz_lt : (⨆ m : ℕ, ‖f m ω‖ₑ) < ‖f n ω‖ₑ := hball (Metric.mem_ball'.mpr hxz)
    exact not_le_of_gt hz_lt (le_iSup (fun m ↦ ‖f m ω‖ₑ) n)
  rw [h_eq]
  exact Measurable.iSup fun n ↦ (hf_meas n).eNorm

/-- Measurability of `ω ↦ realSetNormRadius (B ω)` for a closed nonempty random set in a
separable complete normed Borel space. -/
theorem IsRandomSet.measurable_realSetNormRadius {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {B : Ω → Set H} (hB : IsRandomSet B) (hB_closed : ∀ ω, IsClosed (B ω))
    (hB_ne : ∀ ω, (B ω).Nonempty) : Measurable (fun ω ↦ realSetNormRadius (B ω)) := by
  simp_rw [realSetNormRadius_def]
  exact (hB.measurable_setNormRadius hB_closed hB_ne).ennreal_toReal

end CastaingSelection

end Dynamics.Random
