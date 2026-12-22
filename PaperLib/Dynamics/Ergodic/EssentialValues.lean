module

public import PaperLib.Dynamics.Ergodic.SkewRecurrence
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Essential Values of Cocycles and Closed Subgroup Structure

This module develops Schmidt's theory of essential values for measurable cocycles into topological
abelian groups over measure-preserving dynamical systems:

1. **Two-sided and positive-time essential values (`MeasureTheory.essentialValues`,
   `MeasureTheory.posEssentialValues`)**:
   - `essentialValues e φ μ` is the set of `a : G` such that for every measurable `A ⊆ X` with
     `0 < μ A` and every neighborhood `U ∈ 𝓝 a`, there exists `n : ℤ` with
     `0 < μ {x ∈ A | (e ^ n) x ∈ A ∧ birkhoffSumInt e φ n x ∈ U}`.
   - `posEssentialValues T φ μ` restricts to strictly positive times `1 ≤ n : ℕ`, with
     `posEssentialValues_subset_essentialValues`, metric-ball and discrete-group characterizations,
     and almost-everywhere cocycle invariance (`essentialValues_congr_ae`).
2. **Closedness and closed subgroup structure**:
   - `isClosed_essentialValues` and `isClosed_posEssentialValues` establish topological closedness.
   - `essentialValuesSubgroup` and `exists_isClosed_addSubgroup_essentialValues` prove that
     `essentialValues e.toEquiv φ μ` is always a closed additive subgroup of `G` whenever
     `e : X ≃ᵐ X` preserves `μ` and `φ` is measurable.
3. **Positive-time subgroup dichotomy and conservative equality**:
   - Under `[IsAtomless μ]` on a σ-finite countably separated space `(X, μ)` with `e`
     ergodic, `posEssentialValues (e : X → X) φ μ` is either empty or a closed additive subgroup
     (`posEssentialValues_eq_empty_or_closed_addSubgroup`), and when nonempty coincides with
     `essentialValues e.toEquiv φ μ` (`posEssentialValues_eq_essentialValues_of_nonempty`).
   - Whenever `skewProduct (e : X → X) φ` is conservative with respect to `μ.prod ν` for an
     `s`-finite open-positive measure `ν` on `G`, `(0 : G) ∈ posEssentialValues (e : X → X) φ μ`
     and `posEssentialValues (e : X → X) φ μ = essentialValues e.toEquiv φ μ`
     (`posEssentialValues_eq_essentialValues_of_conservative`).
4. **Sharpness and separation witnesses**:
   - On `(Unit, Measure.dirac (), id)` with constant cocycle `1 : ℤ`,
     `posEssentialValues = {k : ℤ | 1 ≤ k}` is nonempty yet omits `0`
     (`posEssentialValues_unit_const_one_not_addSubgroup`), demonstrating why `[IsAtomless μ]` is
     essential for the positive-time subgroup property.
   - On `(AddCircle (1 : ℝ), volume)` under an irrational rotation, the constant cocycle `1 : ℤ`
     has `posEssentialValues = ∅`, exhibiting the empty positive-time branch on an atomless
     ergodic probability space.
   - On `(Bool, uniformBoolMeasure, Bool.not)`, the indicator cocycle into `Fin 2` satisfies
     `posEssentialValues = essentialValues = Set.univ`, whereas the constant cocycle `1 : ℤ` has
     proper nontrivial subgroup `essentialValues = AddSubgroup.zmultiples 2`.

## Main declarations

- `MeasureTheory.essentialValues`, `MeasureTheory.posEssentialValues`,
  `MeasureTheory.essentialValues_iff_forall_ball`,
  `MeasureTheory.posEssentialValues_iff_forall_ball`,
  `MeasureTheory.posEssentialValues_subset_essentialValues`,
  `MeasureTheory.mem_essentialValues_iff_discrete`,
  `MeasureTheory.mem_posEssentialValues_iff_discrete`,
  `MeasureTheory.essentialValues_congr_ae`.
- `MeasureTheory.isClosed_essentialValues`, `MeasureTheory.isClosed_posEssentialValues`,
  `MeasureTheory.zero_mem_essentialValues`, `MeasureTheory.neg_mem_essentialValues`,
  `MeasureTheory.add_mem_essentialValues`, `MeasureTheory.essentialValuesSubgroup`,
  `MeasureTheory.exists_isClosed_addSubgroup_essentialValues`.
- `MeasureTheory.posEssentialValues_eq_empty_or_closed_addSubgroup`,
  `MeasureTheory.posEssentialValues_eq_essentialValues_of_nonempty`,
  `MeasureTheory.posEssentialValues_eq_essentialValues_of_conservative`.
- `MeasureTheory.posEssentialValues_unit_const_one`,
  `MeasureTheory.posEssentialValues_unit_const_one_not_addSubgroup`,
  `MeasureTheory.boolHalfModTwoObs`,
  `MeasureTheory.posEssentialValues_bool_finTwo_eq_univ`,
  `MeasureTheory.essentialValues_bool_finTwo_eq_univ`,
  `MeasureTheory.essentialValues_bool_const_one_int`,
  `MeasureTheory.posEssentialValues_addCircle_irrational_const_one_eq_empty`,
  `MeasureTheory.exists_nontrivial_essentialValues_witnesses`.

## References

* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. Essential Values: Definitions and Basic API -/

section Definitions

/-- The set of two-sided *essential values* of a cocycle `φ : X → G` over an invertible
transformation `e : Equiv.Perm X` with respect to `μ`. An element `a : G` is an essential value iff
for every measurable `A ⊆ X` with `0 < μ A` and every neighborhood `U ∈ 𝓝 a`, there exists `n : ℤ`
such that `0 < μ {x ∈ A | (e ^ n) x ∈ A ∧ birkhoffSumInt e φ n x ∈ U}`. -/
def essentialValues {X G : Type*} [MeasurableSpace X] [AddCommGroup G] [TopologicalSpace G]
    (e : Equiv.Perm X) (φ : X → G) (μ : Measure X := by volume_tac) : Set G :=
  {a : G | ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ U ∈ 𝓝 a,
    ∃ n : ℤ, 0 < μ {x ∈ A | (e ^ n) x ∈ A ∧ birkhoffSumInt e φ n x ∈ U}}

/-- Definitional unfolding of `MeasureTheory.essentialValues`. -/
lemma essentialValues_def {X G : Type*} [MeasurableSpace X] [AddCommGroup G] [TopologicalSpace G]
    (e : Equiv.Perm X) (φ : X → G) (μ : Measure X) :
    essentialValues e φ μ =
      {a : G | ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ U ∈ 𝓝 a,
        ∃ n : ℤ, 0 < μ {x ∈ A | (e ^ n) x ∈ A ∧ birkhoffSumInt e φ n x ∈ U}} := rfl

/-- Membership characterization for `MeasureTheory.essentialValues`. -/
lemma mem_essentialValues_iff {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] {e : Equiv.Perm X} {φ : X → G} {μ : Measure X} {a : G} :
    a ∈ essentialValues e φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ U ∈ 𝓝 a,
        ∃ n : ℤ, 0 < μ {x ∈ A | (e ^ n) x ∈ A ∧ birkhoffSumInt e φ n x ∈ U} := Iff.rfl

/-- The set of positive-time *essential values* of a cocycle `φ : X → G` over `T : X → X` with
respect to `μ`, using strictly positive return times `1 ≤ n : ℕ`. -/
def posEssentialValues {X G : Type*} [MeasurableSpace X] [AddCommMonoid G] [TopologicalSpace G]
    (T : X → X) (φ : X → G) (μ : Measure X := by volume_tac) : Set G :=
  {a : G | ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ U ∈ 𝓝 a,
    ∃ n : ℕ, 1 ≤ n ∧ 0 < μ {x ∈ A | T^[n] x ∈ A ∧ birkhoffSum T φ n x ∈ U}}

/-- Definitional unfolding of `MeasureTheory.posEssentialValues`. -/
lemma posEssentialValues_def {X G : Type*} [MeasurableSpace X] [AddCommMonoid G]
    [TopologicalSpace G] (T : X → X) (φ : X → G) (μ : Measure X) :
    posEssentialValues T φ μ =
      {a : G | ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ U ∈ 𝓝 a,
        ∃ n : ℕ, 1 ≤ n ∧ 0 < μ {x ∈ A | T^[n] x ∈ A ∧ birkhoffSum T φ n x ∈ U}} := rfl

/-- Membership characterization for `MeasureTheory.posEssentialValues`. -/
lemma mem_posEssentialValues_iff {X G : Type*} [MeasurableSpace X] [AddCommMonoid G]
    [TopologicalSpace G] {T : X → X} {φ : X → G} {μ : Measure X} {a : G} :
    a ∈ posEssentialValues T φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ U ∈ 𝓝 a,
        ∃ n : ℕ, 1 ≤ n ∧ 0 < μ {x ∈ A | T^[n] x ∈ A ∧ birkhoffSum T φ n x ∈ U} := Iff.rfl

/-- Metric-ball characterization of `MeasureTheory.essentialValues` on pseudo-metric groups. -/
theorem essentialValues_iff_forall_ball {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [PseudoMetricSpace G] {e : Equiv.Perm X} {φ : X → G} {μ : Measure X} {a : G} :
    a ∈ essentialValues e φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℤ, 0 < μ {x ∈ A | (e ^ n) x ∈ A ∧ birkhoffSumInt e φ n x ∈ Metric.ball a ε} := by
  constructor
  · intro ha A hAm hApos ε hε
    exact ha A hAm hApos (Metric.ball a ε) (Metric.ball_mem_nhds a hε)
  · intro h A hAm hApos U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := h A hAm hApos ε hε
    exact ⟨n, hn.trans_le (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1, hball hx.2.2⟩)⟩

/-- Metric-ball characterization of `MeasureTheory.posEssentialValues` on pseudo-metric monoids. -/
theorem posEssentialValues_iff_forall_ball {X G : Type*} [MeasurableSpace X] [AddCommMonoid G]
    [PseudoMetricSpace G] {T : X → X} {φ : X → G} {μ : Measure X} {a : G} :
    a ∈ posEssentialValues T φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 1 ≤ n ∧
          0 < μ {x ∈ A | T^[n] x ∈ A ∧ birkhoffSum T φ n x ∈ Metric.ball a ε} := by
  constructor
  · intro ha A hAm hApos ε hε
    exact ha A hAm hApos (Metric.ball a ε) (Metric.ball_mem_nhds a hε)
  · intro h A hAm hApos U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn1, hn⟩ := h A hAm hApos ε hε
    exact ⟨n, hn1, hn.trans_le (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1, hball hx.2.2⟩)⟩

/-- Every positive-time essential value over `e : Equiv.Perm X` is a two-sided essential value. -/
theorem posEssentialValues_subset_essentialValues {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] (e : Equiv.Perm X) (φ : X → G) (μ : Measure X) :
    posEssentialValues e φ μ ⊆ essentialValues e φ μ := by
  intro a ha A hAm hApos U hU
  obtain ⟨n, _, hn⟩ := ha A hAm hApos U hU
  refine ⟨(n : ℤ), ?_⟩
  simpa only [zpow_natCast, Equiv.Perm.coe_pow, birkhoffSumInt_natCast] using hn

/-- On a discrete topological group, `a` is an essential value iff `{x ∈ A | ... = a}` has positive
measure for every measurable `A` of positive measure. -/
theorem mem_essentialValues_iff_discrete {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] {e : Equiv.Perm X} {φ : X → G} {μ : Measure X}
    {a : G} :
    a ∈ essentialValues e φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A →
        ∃ n : ℤ, 0 < μ {x ∈ A | (e ^ n) x ∈ A ∧ birkhoffSumInt e φ n x = a} := by
  refine ⟨fun ha A hAm hApos ↦ ?_, fun h A hAm hApos U hU ↦ ?_⟩
  · simpa using ha A hAm hApos {a} (isOpen_discrete _ |>.mem_nhds rfl)
  · obtain ⟨n, hn⟩ := h A hAm hApos
    exact ⟨n, hn.trans_le (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2 ▸ mem_of_mem_nhds hU⟩)⟩

/-- On a discrete topological monoid, `a` is a positive-time essential value iff `{x ∈ A | ... = a}`
has positive measure for some `n ≥ 1`. -/
theorem mem_posEssentialValues_iff_discrete {X G : Type*} [MeasurableSpace X] [AddCommMonoid G]
    [TopologicalSpace G] [DiscreteTopology G] {T : X → X} {φ : X → G} {μ : Measure X}
    {a : G} :
    a ∈ posEssentialValues T φ μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A →
        ∃ n : ℕ, 1 ≤ n ∧ 0 < μ {x ∈ A | T^[n] x ∈ A ∧ birkhoffSum T φ n x = a} := by
  refine ⟨fun ha A hAm hApos ↦ ?_, fun h A hAm hApos U hU ↦ ?_⟩
  · simpa using ha A hAm hApos {a} (isOpen_discrete _ |>.mem_nhds rfl)
  · obtain ⟨n, hn1, hn⟩ := h A hAm hApos
    exact ⟨n, hn1, hn.trans_le
      (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2 ▸ mem_of_mem_nhds hU⟩)⟩

/-- Almost-everywhere equal cocycles over a nonsingular automorphism have identical essential
values. -/
theorem essentialValues_congr_ae {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] {e : Equiv.Perm X} {μ : Measure X}
    (he_qmp : QuasiMeasurePreserving (e : X → X) μ μ)
    (hes_qmp : QuasiMeasurePreserving (e.symm : X → X) μ μ)
    {φ ψ : X → G} (hφψ : φ =ᵐ[μ] ψ) :
    essentialValues e φ μ = essentialValues e ψ μ := by
  have hb_ae : ∀ᵐ x ∂μ, ∀ n : ℤ, birkhoffSumInt e φ n x = birkhoffSumInt e ψ n x := by
    rw [ae_all_iff]
    intro z
    cases z with
    | ofNat n =>
      filter_upwards [he_qmp.birkhoffSum_ae_eq_of_ae_eq hφψ n] with x hx
      simpa only [Int.ofNat_eq_natCast, birkhoffSumInt_natCast] using hx
    | negSucc n =>
      have hcomp : φ ∘ (e.symm : X → X) =ᵐ[μ] ψ ∘ (e.symm : X → X) :=
        hes_qmp.ae_eq_comp hφψ
      filter_upwards [hes_qmp.birkhoffSum_ae_eq_of_ae_eq hcomp (n + 1)] with x hx
      change -birkhoffSum (⇑e.symm) (φ ∘ ⇑e.symm) (n + 1) x =
        -birkhoffSum (⇑e.symm) (ψ ∘ ⇑e.symm) (n + 1) x
      exact congrArg Neg.neg hx
  suffices h : ∀ f g : X → G,
      (∀ᵐ x ∂μ, ∀ n : ℤ, birkhoffSumInt e f n x = birkhoffSumInt e g n x) →
        essentialValues e f μ ⊆ essentialValues e g μ from
    Subset.antisymm (h φ ψ hb_ae) (h ψ φ (hb_ae.mono fun x hx n ↦ (hx n).symm))
  intro f g hfg a ha A hAm hApos U hU
  let N : Set X := {x : X | ¬ ∀ n : ℤ, birkhoffSumInt e f n x = birkhoffSumInt e g n x}
  let M : Set X := (toMeasurable μ N)ᶜ
  have hM_null : μ Mᶜ = 0 := by rw [compl_compl, measure_toMeasurable]; exact ae_iff.mp hfg
  have hAM_pos : 0 < μ (A ∩ M) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hApos.ne' (measure_mono_null (fun x hxA ↦ ?_)
      (measure_union_null h0 hM_null))
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨hxA, hxM⟩
    · exact Or.inr hxM
  obtain ⟨n, hn⟩ := ha (A ∩ M) (hAm.inter (measurableSet_toMeasurable μ N).compl) hAM_pos U hU
  refine ⟨n, hn.trans_le (measure_mono fun x ⟨⟨hxA, hxM⟩, hnx, hfx⟩ ↦ ⟨hxA, hnx.1, ?_⟩)⟩
  have hxeq : ∀ k : ℤ, birkhoffSumInt e f k x = birkhoffSumInt e g k x := by
    by_contra hne
    exact hxM (subset_toMeasurable μ N hne)
  rwa [← hxeq n]

end Definitions

/-! ### 2. Closedness and Closed Subgroup Structure -/

section ClosedSubgroup

private lemma measurable_birkhoffSumInt {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {e : X ≃ᵐ X} {φ : X → G}
    (hφm : Measurable φ) (k : ℤ) : Measurable (birkhoffSumInt e.toEquiv φ k) := by
  cases k with
  | ofNat m =>
    change Measurable (birkhoffSum (e : X → X) φ m)
    rw [show birkhoffSum (e : X → X) φ m = fun x ↦ ∑ j ∈ Finset.range m, φ ((e : X → X)^[j] x) from
      funext fun x ↦ rfl]
    exact Finset.measurable_sum _ fun j _ ↦ hφm.comp (e.measurable.iterate j)
  | negSucc m =>
    change Measurable (fun x ↦ -birkhoffSum (e.symm : X → X) (φ ∘ e.symm) (m + 1) x)
    rw [show (fun x ↦ -birkhoffSum (e.symm : X → X) (φ ∘ e.symm) (m + 1) x) =
        fun x ↦ -∑ j ∈ Finset.range (m + 1), (φ ∘ (e.symm : X → X)) ((e.symm : X → X)^[j] x) from
      funext fun x ↦ rfl]
    exact (Finset.measurable_sum _ fun j _ ↦
      (hφm.comp e.symm.measurable).comp (e.symm.measurable.iterate j)).neg

private lemma measurable_zpow_perm {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (k : ℤ) :
    Measurable ⇑(e.toEquiv ^ k) := by
  cases k with
  | ofNat m =>
    have hpow : ⇑(e.toEquiv ^ Int.ofNat m) = (e : X → X)^[m] := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]; rfl
    rw [hpow]
    exact e.measurable.iterate m
  | negSucc m =>
    have hpow : ⇑(e.toEquiv ^ Int.negSucc m) = (e.symm : X → X)^[m + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hpow]
    exact e.symm.measurable.iterate (m + 1)

private lemma measure_image_zpow_eq {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X}
    {μ : Measure X} (he : MeasurePreserving e μ μ) (k : ℤ) {S : Set X} (hSm : MeasurableSet S) :
    μ (⇑(e.toEquiv ^ k) ⁻¹' S) = μ S := by
  cases k with
  | ofNat m =>
    have hmp := he.iterate m
    have hpow : ⇑(e.toEquiv ^ Int.ofNat m) = (e : X → X)^[m] := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]; rfl
    rw [hpow]
    exact hmp.measure_preimage hSm.nullMeasurableSet
  | negSucc m =>
    have hmp := (he.symm e).iterate (m + 1)
    have hpow : ⇑(e.toEquiv ^ Int.negSucc m) = (e.symm : X → X)^[m + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hpow]
    exact hmp.measure_preimage hSm.nullMeasurableSet

/-- The set `essentialValues e φ μ` is closed in `G`. -/
theorem isClosed_essentialValues {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] (e : Equiv.Perm X) (φ : X → G) (μ : Measure X) :
    IsClosed (essentialValues e φ μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro a ha
  simp only [mem_compl_iff, mem_essentialValues_iff, not_forall, not_exists, not_lt,
    nonpos_iff_eq_zero] at ha
  rcases ha with ⟨A, hAm, hApos, U, hU, hzero⟩
  obtain ⟨V, hVU, hVo, haV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, fun b hbV hb_ess ↦ ?_, hVo, haV⟩
  obtain ⟨n, hn⟩ := hb_ess A hAm hApos V (hVo.mem_nhds hbV)
  refine hn.ne' (measure_mono_null (fun x hx ↦ ?_) (hzero n))
  exact ⟨hx.1, hx.2.1, hVU hx.2.2⟩

/-- The set `posEssentialValues T φ μ` is closed in `G`. -/
theorem isClosed_posEssentialValues {X G : Type*} [MeasurableSpace X] [AddCommMonoid G]
    [TopologicalSpace G] (T : X → X) (φ : X → G) (μ : Measure X) :
    IsClosed (posEssentialValues T φ μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro a ha
  simp only [mem_compl_iff, mem_posEssentialValues_iff, not_forall, not_exists] at ha
  rcases ha with ⟨A, hAm, hApos, U, hU, hzero⟩
  obtain ⟨V, hVU, hVo, haV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, fun b hbV hb_ess ↦ ?_, hVo, haV⟩
  obtain ⟨n, hn1, hn⟩ := hb_ess A hAm hApos V (hVo.mem_nhds hbV)
  exact (not_and.mp (hzero n) hn1)
    (hn.trans_le (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1, hVU hx.2.2⟩))

/-- Zero always belongs to `essentialValues e φ μ`. -/
theorem zero_mem_essentialValues {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] (e : Equiv.Perm X) (φ : X → G) (μ : Measure X) :
    (0 : G) ∈ essentialValues e φ μ := by
  intro A _ hApos U hU
  refine ⟨0, ?_⟩
  simpa only [zpow_zero, Equiv.Perm.one_apply, birkhoffSumInt_zero, mem_of_mem_nhds hU, and_true,
    and_self, Set.ofPred_mem_eq] using hApos

/-- If `e` preserves `μ` and `φ` is measurable, then `essentialValues e φ μ` is closed under
negation. -/
theorem neg_mem_essentialValues {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [ContinuousNeg G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {e : X ≃ᵐ X} {μ : Measure X} (he : MeasurePreserving e μ μ) {φ : X → G}
    (hφm : Measurable φ) {a : G} (ha : a ∈ essentialValues e.toEquiv φ μ) :
    -a ∈ essentialValues e.toEquiv φ μ := by
  intro A hAm hApos U hU
  have hV_nhds : (- · : G → G) ⁻¹' U ∈ 𝓝 a :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa only [neg_neg] using hU)
  obtain ⟨W, hWV, hWo, haW⟩ := mem_nhds_iff.mp hV_nhds
  obtain ⟨n, hn_pos⟩ := ha A hAm hApos W (hWo.mem_nhds haW)
  let S : Set X := {x ∈ A | (e.toEquiv ^ n) x ∈ A ∧ birkhoffSumInt e.toEquiv φ n x ∈ W}
  have hSm : MeasurableSet S :=
    hAm.inter ((measurable_zpow_perm e n hAm).inter
      (measurable_birkhoffSumInt hφm n hWo.measurableSet))
  have hpre_sub : ⇑(e.toEquiv ^ (-n)) ⁻¹' S ⊆
      {y ∈ A | (e.toEquiv ^ (-n)) y ∈ A ∧ birkhoffSumInt e.toEquiv φ (-n) y ∈ U} := by
    intro y ⟨hy1, hy2, hy3⟩
    have hy_mem : y ∈ A := by
      simpa only [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Equiv.Perm.one_apply] using hy2
    refine ⟨hy_mem, hy1, ?_⟩
    rw [birkhoffSumInt_neg]
    exact hWV hy3
  refine ⟨-n, ?_⟩
  have hpre_pos : 0 < μ (⇑(e.toEquiv ^ (-n)) ⁻¹' S) := by
    rwa [measure_image_zpow_eq he (-n) hSm]
  exact hpre_pos.trans_le (measure_mono hpre_sub)

/-- If `e` preserves `μ` and `φ` is measurable, then `essentialValues e φ μ` is closed under
addition. -/
theorem add_mem_essentialValues {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [ContinuousAdd G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {e : X ≃ᵐ X} {μ : Measure X} (he : MeasurePreserving e μ μ) {φ : X → G}
    (hφm : Measurable φ) {a b : G}
    (ha : a ∈ essentialValues e.toEquiv φ μ) (hb : b ∈ essentialValues e.toEquiv φ μ) :
    a + b ∈ essentialValues e.toEquiv φ μ := by
  intro A hAm hApos U hU
  have hprod_nhds : (fun p : G × G ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 (a, b) :=
    continuous_add.continuousAt.preimage_mem_nhds hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_nhds
  rcases hprod_nhds with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
  obtain ⟨V₁, hV₁W, hV₁o, haV₁⟩ := mem_nhds_iff.mp hW₁_nhds
  obtain ⟨V₂, hV₂W, hV₂o, hbV₂⟩ := mem_nhds_iff.mp hW₂_nhds
  obtain ⟨n₁, hn₁⟩ := ha A hAm hApos V₁ (hV₁o.mem_nhds haV₁)
  let B : Set X := {x ∈ A | (e.toEquiv ^ n₁) x ∈ A ∧ birkhoffSumInt e.toEquiv φ n₁ x ∈ V₁}
  have hBm : MeasurableSet B :=
    hAm.inter ((measurable_zpow_perm e n₁ hAm).inter
      (measurable_birkhoffSumInt hφm n₁ hV₁o.measurableSet))
  let C : Set X := ⇑(e.toEquiv ^ (-n₁)) ⁻¹' B
  have hCm : MeasurableSet C := measurable_zpow_perm e (-n₁) hBm
  have hCpos : 0 < μ C := by rwa [measure_image_zpow_eq he (-n₁) hBm]
  obtain ⟨n₂, hn₂⟩ := hb C hCm hCpos V₂ (hV₂o.mem_nhds hbV₂)
  let D : Set X := {y ∈ C | (e.toEquiv ^ n₂) y ∈ C ∧ birkhoffSumInt e.toEquiv φ n₂ y ∈ V₂}
  have hDm : MeasurableSet D :=
    hCm.inter ((measurable_zpow_perm e n₂ hCm).inter
      (measurable_birkhoffSumInt hφm n₂ hV₂o.measurableSet))
  have hDpos : 0 < μ D := hn₂
  let E : Set X := ⇑(e.toEquiv ^ n₁) ⁻¹' D
  have hEpos : 0 < μ E := by rwa [measure_image_zpow_eq he n₁ hDm]
  have hE_sub : E ⊆ {x ∈ A | (e.toEquiv ^ (n₁ + n₂)) x ∈ A ∧
      birkhoffSumInt e.toEquiv φ (n₁ + n₂) x ∈ U} := by
    intro x ⟨hxB, hnxB, hsum2⟩
    have hxC : (e.toEquiv ^ (-n₁)) ((e.toEquiv ^ n₁) x) ∈ B := hxB
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply] at hxC
    have hB_mem' : (e.toEquiv ^ n₁) ((e.toEquiv ^ (-n₁)) ((e.toEquiv ^ n₂) ((e.toEquiv ^ n₁) x)))
        ∈ A := hnxB.2.1
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at hB_mem'
    refine ⟨hxC.1, ?_, ?_⟩
    · rw [add_comm n₁ n₂, zpow_add, Equiv.Perm.mul_apply]
      exact hB_mem'
    · rw [birkhoffSumInt_add]
      exact hW_sub (Set.mk_mem_prod (hV₁W hxC.2.2) (hV₂W hsum2))
  exact ⟨n₁ + n₂, hEpos.trans_le (measure_mono hE_sub)⟩

/-- Under a measure-preserving measurable automorphism `e : X ≃ᵐ X` and a measurable cocycle
`φ : X → G` into a topological abelian group with measurable addition/negation and measurable
open sets, `essentialValues e φ μ` is a closed additive subgroup of `G`. -/
def essentialValuesSubgroup {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [IsTopologicalAddGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {e : X ≃ᵐ X} {μ : Measure X} (he : MeasurePreserving e μ μ) {φ : X → G}
    (hφm : Measurable φ) : AddSubgroup G where
  carrier := essentialValues e.toEquiv φ μ
  zero_mem' := zero_mem_essentialValues e.toEquiv φ μ
  add_mem' := add_mem_essentialValues he hφm
  neg_mem' := neg_mem_essentialValues he hφm

/-- Definitional carrier equality for `MeasureTheory.essentialValuesSubgroup`. -/
@[simp, grind =]
theorem coe_essentialValuesSubgroup {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [IsTopologicalAddGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {e : X ≃ᵐ X} {μ : Measure X} (he : MeasurePreserving e μ μ) {φ : X → G}
    (hφm : Measurable φ) :
    (essentialValuesSubgroup he hφm : Set G) = essentialValues e.toEquiv φ μ := rfl

/-- `essentialValues e φ μ` is a closed additive subgroup whenever `e` preserves `μ` and `φ` is
measurable. -/
theorem exists_isClosed_addSubgroup_essentialValues {X G : Type*} [MeasurableSpace X]
    [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [IsTopologicalAddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {e : X ≃ᵐ X} {μ : Measure X} (he : MeasurePreserving e μ μ)
    {φ : X → G} (hφm : Measurable φ) :
    ∃ H : AddSubgroup G, IsClosed (H : Set G) ∧ essentialValues e.toEquiv φ μ = H :=
  ⟨essentialValuesSubgroup he hφm, isClosed_essentialValues e.toEquiv φ μ, rfl⟩

end ClosedSubgroup

/-! ### 3. Positive-Time Subgroup Dichotomy and Ergodicity Criterion -/

section PosSubgroupAndCriterion

private lemma measurable_birkhoffSumNat {X G : Type*} [MeasurableSpace X] [AddCommMonoid G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {T : X → X} (hT : Measurable T) {φ : X → G}
    (hφm : Measurable φ) (n : ℕ) : Measurable (birkhoffSum T φ n) := by
  rw [show birkhoffSum T φ n = fun x ↦ ∑ j ∈ Finset.range n, φ (T^[j] x) from funext fun _ ↦ rfl]
  exact Finset.measurable_sum _ fun j _ ↦ hφm.comp (hT.iterate j)

private lemma iterate_apply_symm_iterate {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (n : ℕ) :
    ∀ y : X, (e : X → X)^[n] ((e.symm : X → X)^[n] y) = y := by
  induction n with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    rw [iterate_succ_apply, iterate_succ_apply', e.apply_symm_apply]
    exact ih y

private lemma symm_iterate_apply_iterate {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (n : ℕ) :
    ∀ z : X, (e.symm : X → X)^[n] ((e : X → X)^[n] z) = z := by
  induction n with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    rw [iterate_succ_apply, iterate_succ_apply', e.symm_apply_apply]
    exact ih z

private lemma measurableSet_fixedPoints_iterate {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {f : X → X} (hf : Measurable f) (k : ℕ) :
    MeasurableSet {x : X | f^[k] x = x} := by
  obtain ⟨b, bct, hbm, hb⟩ :=
    (MeasurableSpace.countablySeparated_def.mp ‹MeasurableSpace.CountablySeparated X›)
  have hcompl : {x : X | f^[k] x = x}ᶜ =
      ⋃ s ∈ b, ((s \ (f^[k]) ⁻¹' s) ∪ ((f^[k]) ⁻¹' s \ s)) := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_union, Set.mem_sdiff, mem_preimage,
      exists_prop]
    constructor
    · intro hne
      by_contra hnone
      push Not at hnone
      refine hne (hb _ (mem_univ _) _ (mem_univ _) fun s hs ↦ ?_)
      exact ⟨(hnone s hs).2, (hnone s hs).1⟩
    · rintro ⟨s, _, ⟨hx, hfx⟩ | ⟨hfx, hx⟩⟩ heq
      · exact hfx (heq.symm ▸ hx)
      · exact hx (heq ▸ hfx)
  rw [← compl_compl {x : X | f^[k] x = x}, hcompl]
  refine (MeasurableSet.biUnion bct fun s hs ↦ ?_).compl
  have hsm := hbm s hs
  exact (hsm.diff (hf.iterate k hsm)).union ((hf.iterate k hsm).diff hsm)

private lemma measure_fixedPoints_iterate_eq_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [SigmaFinite μ] [IsAtomless μ]
    [NeZero μ] {e : X ≃ᵐ X} (herg : Ergodic e μ) {k : ℕ} (hk : 1 ≤ k) :
    μ {x : X | (e : X → X)^[k] x = x} = 0 := by
  let F : Set X := {x : X | (e : X → X)^[k] x = x}
  have hFm : MeasurableSet F := measurableSet_fixedPoints_iterate e.measurable k
  have hFinv : (e : X → X) ⁻¹' F = F := by
    ext x
    simp only [F, mem_preimage, mem_ofPred_eq]
    rw [← iterate_succ_apply (e : X → X) k x, iterate_succ_apply' (e : X → X) k x]
    exact e.injective.eq_iff
  have hFinv_ae : ((e : X → X) ⁻¹' F : Set X) =ᵐ[μ] F := by rw [hFinv]
  rcases herg.measure_self_or_compl_eq_zero hFm.nullMeasurableSet hFinv_ae with h0 | hcompl0
  · exact h0
  · exfalso
    have hae_fix : (e : X → X)^[k] =ᵐ[μ] id := by
      refine ae_iff.mpr ?_
      simpa only [F, compl_def, mem_ofPred_eq, id_eq] using hcompl0
    obtain ⟨S, hSm, hSpos, hSfin⟩ :
        ∃ S : Set X, MeasurableSet S ∧ 0 < μ S ∧ μ S < μ univ / (k : ℝ≥0∞) := by
      by_cases huniv : μ univ = ∞
      · obtain ⟨S, hSm, _, hSpos, hSfin⟩ :=
          Measure.exists_subset_measure_lt_top .univ (Measure.measure_univ_pos.mpr (NeZero.ne μ))
        refine ⟨S, hSm, hSpos, ?_⟩
        rw [huniv, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top k)]
        exact hSfin
      · have hupos : 0 < μ univ := Measure.measure_univ_pos.mpr (NeZero.ne μ)
        have hε : 0 < μ univ / (k + 1 : ℕ) :=
          ENNReal.div_pos hupos.ne' (ENNReal.natCast_ne_top (k + 1))
        obtain ⟨A, hAm, _, hApos, hAle⟩ :=
          IsAtomless.exists_subset_measure_pos_le .univ hupos (lt_top_iff_ne_top.mpr huniv) hε
        refine ⟨A, hAm, hApos, hAle.trans_lt ?_⟩
        exact ENNReal.div_lt_div_left hupos.ne' huniv (by exact_mod_cast Nat.lt_succ_self k)
    let U : Set X := ⋃ j ∈ Finset.range k, (e : X → X)^[j] ⁻¹' S
    have hUm : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun j _ ↦ (e.measurable.iterate j) hSm
    have hUpos : 0 < μ U := by
      refine hSpos.trans_le (measure_mono ?_)
      exact subset_biUnion_of_mem (u := fun j ↦ (e : X → X)^[j] ⁻¹' S)
        (Finset.mem_range.mpr hk)
    have hU_lt : μ U < μ univ := by
      refine (measure_biUnion_finset_le _ _).trans_lt ?_
      have hcard : ∀ j : ℕ, μ ((e : X → X)^[j] ⁻¹' S) = μ S := fun j ↦
        (herg.toMeasurePreserving.iterate j).measure_preimage hSm.nullMeasurableSet
      simp only [hcard, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases huniv : μ univ = ∞
      · rw [huniv] at hSfin ⊢
        rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top k)] at hSfin
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) hSfin
      · have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc (k : ℝ≥0∞) * μ S < (k : ℝ≥0∞) * (μ univ / (k : ℝ≥0∞)) :=
              ENNReal.mul_lt_mul_right hk0 (ENNReal.natCast_ne_top k) hSfin
          _ ≤ μ univ := ENNReal.mul_div_le
    have hUinv : ((e : X → X) ⁻¹' U : Set X) =ᵐ[μ] U := by
      have hpre : (e : X → X) ⁻¹' U = ⋃ j ∈ Finset.range k, (e : X → X)^[j + 1] ⁻¹' S := by
        ext x
        simp only [U, mem_preimage, mem_iUnion, Finset.mem_range, exists_prop, iterate_succ_apply]
      rw [hpre]
      have hEq1 : (⋃ j ∈ Finset.range k, (e : X → X)^[j + 1] ⁻¹' S) =
          ((e : X → X)^[k] ⁻¹' S) ∪ ⋃ j ∈ Finset.Ico 1 k, (e : X → X)^[j] ⁻¹' S := by
        ext x
        simp only [mem_iUnion, Finset.mem_range, Finset.mem_Ico, mem_union, mem_preimage,
          exists_prop]
        constructor
        · rintro ⟨j, hj, hmem⟩
          by_cases hjk : j + 1 = k
          · exact Or.inl (hjk ▸ hmem)
          · exact Or.inr ⟨j + 1, ⟨by omega, by omega⟩, hmem⟩
        · rintro (hmem | ⟨j, ⟨hj1, hj2⟩, hmem⟩)
          · exact ⟨k - 1, by omega, by rwa [show k - 1 + 1 = k by omega]⟩
          · exact ⟨j - 1, by omega, by rwa [show j - 1 + 1 = j by omega]⟩
      have hEq2 : U = S ∪ ⋃ j ∈ Finset.Ico 1 k, (e : X → X)^[j] ⁻¹' S := by
        ext x
        simp only [U, mem_iUnion, Finset.mem_range, Finset.mem_Ico, mem_union, mem_preimage,
          exists_prop]
        constructor
        · rintro ⟨j, hj, hmem⟩
          rcases j.eq_zero_or_pos with rfl | hj0
          · exact Or.inl hmem
          · exact Or.inr ⟨j, ⟨hj0, hj⟩, hmem⟩
        · rintro (hmem | ⟨j, ⟨_, hj2⟩, hmem⟩)
          · exact ⟨0, hk, hmem⟩
          · exact ⟨j, hj2, hmem⟩
      rw [hEq1, hEq2]
      filter_upwards [hae_fix] with x hx
      simp only [mem_union, mem_preimage, hx, id_eq]
    rcases herg.measure_self_or_compl_eq_zero hUm.nullMeasurableSet hUinv with hU0 | hUc0
    · exact hUpos.ne' hU0
    · have huniv_eq : (univ : Set X) =ᵐ[μ] U := by
        filter_upwards [ae_iff.mpr hUc0] with x hx
        simp [hx]
      exact hU_lt.not_ge (measure_congr huniv_eq).le

private lemma exists_subset_disjoint_iterate_preimage {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [SigmaFinite μ] [IsAtomless μ]
    [NeZero μ] {e : X ≃ᵐ X} (herg : Ergodic e μ) {B : Set X} (hBm : MeasurableSet B)
    (hBpos : 0 < μ B) :
    ∀ N : ℕ, ∃ C : Set X, MeasurableSet C ∧ C ⊆ B ∧ 0 < μ C ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → Disjoint C ((e : X → X)^[k] ⁻¹' C) := by
  intro N
  induction N with
  | zero => exact ⟨B, hBm, Subset.rfl, hBpos, fun k hk1 hk0 ↦ by omega⟩
  | succ N ih =>
    obtain ⟨C, hCm, hCB, hCpos, hCdisj⟩ := ih
    let F : Set X := {x : X | (e : X → X)^[N + 1] x = x}
    have hF0 : μ F = 0 := measure_fixedPoints_iterate_eq_zero herg (Nat.succ_pos N)
    obtain ⟨b, bct, hbm, hb⟩ :=
      (MeasurableSpace.countablySeparated_def.mp ‹MeasurableSpace.CountablySeparated X›)
    let P : Set X → Set X := fun s ↦ (C \ F) ∩ (s \ (e : X → X)^[N + 1] ⁻¹' s)
    let Q : Set X → Set X := fun s ↦ (C \ F) ∩ ((e : X → X)^[N + 1] ⁻¹' s \ s)
    have hcov : C \ F ⊆ ⋃ s ∈ b, (P s ∪ Q s) := by
      intro x ⟨hxC, hxF⟩
      have hne : (e : X → X)^[N + 1] x ≠ x := hxF
      by_contra hnone
      refine hne (hb _ (mem_univ _) _ (mem_univ _) fun s hs ↦ ?_)
      simp only [mem_iUnion, mem_union, P, Q, mem_inter_iff, Set.mem_sdiff, mem_preimage,
        exists_prop, not_exists, not_and] at hnone
      have hns := hnone s hs
      constructor
      · intro hfx
        by_contra hx
        exact hns (Or.inr ⟨⟨hxC, hxF⟩, hfx, hx⟩)
      · intro hx
        by_contra hfx
        exact hns (Or.inl ⟨⟨hxC, hxF⟩, hx, hfx⟩)
    have hCFpos : 0 < μ (C \ F) := by
      have hsub : C ⊆ (C \ F) ∪ F := fun x hx ↦ by
        by_cases hxF : x ∈ F
        · exact Or.inr hxF
        · exact Or.inl ⟨hx, hxF⟩
      have hle : μ C ≤ μ (C \ F) + μ F := (measure_mono hsub).trans (measure_union_le _ _)
      rw [hF0, add_zero] at hle
      exact hCpos.trans_le hle
    have hpos_union : ∃ s ∈ b, 0 < μ (P s) ∨ 0 < μ (Q s) := by
      by_contra hzero
      push Not at hzero
      have hzero' : μ (⋃ s ∈ b, (P s ∪ Q s)) = 0 :=
        (measure_biUnion_null_iff bct).mpr fun s hs ↦
          measure_union_null (nonpos_iff_eq_zero.mp (hzero s hs).1)
            (nonpos_iff_eq_zero.mp (hzero s hs).2)
      exact hCFpos.ne' (measure_mono_null hcov hzero')
    rcases hpos_union with ⟨s, hs, hP | hQ⟩
    · refine ⟨P s, (hCm.diff (measurableSet_fixedPoints_iterate e.measurable (N + 1))).inter
        ((hbm s hs).diff (e.measurable.iterate (N + 1) (hbm s hs))),
        inter_subset_left.trans sdiff_subset |>.trans hCB, hP, fun k hk1 hkN ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hkN with rfl | hlt
      · refine Set.disjoint_left.mpr fun x hx hfx ↦ ?_
        exact hx.2.2 hfx.2.1
      · exact (hCdisj k hk1 (Nat.lt_succ_iff.mp hlt)).mono
          (inter_subset_left.trans sdiff_subset)
          (preimage_mono (inter_subset_left.trans sdiff_subset))
    · refine ⟨Q s, (hCm.diff (measurableSet_fixedPoints_iterate e.measurable (N + 1))).inter
        ((e.measurable.iterate (N + 1) (hbm s hs)).diff (hbm s hs)),
        inter_subset_left.trans sdiff_subset |>.trans hCB, hQ, fun k hk1 hkN ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hkN with rfl | hlt
      · refine Set.disjoint_left.mpr fun x hx hfx ↦ ?_
        exact hfx.2.2 hx.2.1
      · exact (hCdisj k hk1 (Nat.lt_succ_iff.mp hlt)).mono
          (inter_subset_left.trans sdiff_subset)
          (preimage_mono (inter_subset_left.trans sdiff_subset))

private lemma exists_diff_return_pos {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    {e : X ≃ᵐ X} {μ : Measure X} [SigmaFinite μ] [IsAtomless μ] [NeZero μ]
    (herg : Ergodic e μ) {φ : X → G} (hφm : Measurable φ) {A B : Set X}
    (hBm : MeasurableSet B) (hBpos : 0 < μ B) (n₁ : ℕ) {a₂ : G}
    (ha₂ : a₂ ∈ posEssentialValues (e : X → X) φ μ) {V₁ V₂ U : Set G}
    (hV₁o : IsOpen V₁) (ha₂V₁ : a₂ ∈ V₁)
    (hB_mem : ∀ x ∈ B, x ∈ A ∧ (e : X → X)^[n₁] x ∈ A ∧ birkhoffSum (e : X → X) φ n₁ x ∈ V₂)
    (hsub : ∀ g₁ ∈ V₁, ∀ g₂ ∈ V₂, g₁ - g₂ ∈ U) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < μ {y ∈ A | (e : X → X)^[m] y ∈ A ∧ birkhoffSum (e : X → X) φ m y ∈ U} := by
  obtain ⟨C, hCm, hCB, hCpos, hCdisj⟩ :=
    exists_subset_disjoint_iterate_preimage herg hBm hBpos n₁
  obtain ⟨n₂, hn₂, hDpos⟩ := ha₂ C hCm hCpos V₁ (hV₁o.mem_nhds ha₂V₁)
  let D : Set X := {x ∈ C | (e : X → X)^[n₂] x ∈ C ∧ birkhoffSum (e : X → X) φ n₂ x ∈ V₁}
  have hn1_lt_n2 : n₁ < n₂ := by
    by_contra hle
    obtain ⟨x, hxC, hnxC, _⟩ := nonempty_of_measure_ne_zero hDpos.ne'
    exact Set.disjoint_left.mp (hCdisj n₂ hn₂ (not_lt.mp hle)) hxC hnxC
  have hDm : MeasurableSet D :=
    hCm.inter (((e.measurable.iterate n₂) hCm).inter
      (measurable_birkhoffSumNat e.measurable hφm n₂ hV₁o.measurableSet))
  have hEpos : 0 < μ ((e.symm : X → X)^[n₁] ⁻¹' D) := by
    rwa [((herg.toMeasurePreserving.symm e).iterate n₁).measure_preimage hDm.nullMeasurableSet]
  refine ⟨n₂ - n₁, by omega, hEpos.trans_le (measure_mono fun y hyE ↦ ?_)⟩
  let x := (e.symm : X → X)^[n₁] y
  have hyx : (e : X → X)^[n₁] x = y := iterate_apply_symm_iterate e n₁ y
  obtain ⟨hxC, hnxC, hsum2⟩ := hyE
  obtain ⟨_, hnxA, hsum1⟩ := hB_mem x (hCB hxC)
  refine ⟨hyx ▸ hnxA, ?_, ?_⟩
  · have hm_add : n₂ - n₁ + n₁ = n₂ := Nat.sub_add_cancel hn1_lt_n2.le
    rw [← hyx, ← iterate_add_apply, hm_add]
    exact (hB_mem _ (hCB hnxC)).1
  · let m := n₂ - n₁
    have hm_add : n₁ + m = n₂ := Nat.add_sub_of_le hn1_lt_n2.le
    have hc : birkhoffSum (e : X → X) φ n₂ x =
        birkhoffSum (e : X → X) φ n₁ x +
          birkhoffSum (e : X → X) φ m ((e : X → X)^[n₁] x) := by
      rw [← hm_add, birkhoffSum_add_right_apply]
    rw [hyx] at hc
    rw [show n₂ - n₁ = m from rfl, eq_sub_of_add_eq' hc.symm]
    exact hsub _ hsum2 _ hsum1

private lemma zero_mem_posEssentialValues_of_nonempty {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    {e : X ≃ᵐ X} {μ : Measure X} [SigmaFinite μ] [IsAtomless μ] [NeZero μ]
    (herg : Ergodic e μ) {φ : X → G} (hφm : Measurable φ)
    (hne : (posEssentialValues (e : X → X) φ μ).Nonempty) :
    (0 : G) ∈ posEssentialValues (e : X → X) φ μ := by
  obtain ⟨a₀, ha₀⟩ := hne
  intro A hAm hApos U hU
  have hsub_nhds : (fun p : G × G ↦ p.1 - p.2) ⁻¹' U ∈ 𝓝 (a₀, a₀) :=
    continuous_sub.continuousAt.preimage_mem_nhds (by simpa only [sub_self] using hU)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsub_nhds
  rcases hsub_nhds with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
  let W := interior (W₁ ∩ W₂)
  have hWo : IsOpen W := isOpen_interior
  have ha₀W : a₀ ∈ W := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hW₁_nhds hW₂_nhds)
  obtain ⟨n₁, _, hBpos⟩ := ha₀ A hAm hApos W (hWo.mem_nhds ha₀W)
  have hBm : MeasurableSet {x ∈ A | (e : X → X)^[n₁] x ∈ A ∧ birkhoffSum (e : X → X) φ n₁ x ∈ W} :=
    hAm.inter (((e.measurable.iterate n₁) hAm).inter
      (measurable_birkhoffSumNat e.measurable hφm n₁ hWo.measurableSet))
  exact exists_diff_return_pos herg hφm hBm hBpos n₁ ha₀ hWo ha₀W (fun _ hx ↦ hx) fun _ hg₁ _ hg₂ ↦
    hW_sub (Set.mk_mem_prod (interior_subset hg₁).1 (interior_subset hg₂).2)

private lemma neg_mem_posEssentialValues_of_zero_mem {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    {e : X ≃ᵐ X} {μ : Measure X} [SigmaFinite μ] [IsAtomless μ] [NeZero μ]
    (herg : Ergodic e μ) {φ : X → G} (hφm : Measurable φ)
    (h0 : (0 : G) ∈ posEssentialValues (e : X → X) φ μ) {a : G}
    (ha : a ∈ posEssentialValues (e : X → X) φ μ) :
    -a ∈ posEssentialValues (e : X → X) φ μ := by
  intro A hAm hApos U hU
  have hsub_nhds : (fun p : G × G ↦ p.1 - p.2) ⁻¹' U ∈ 𝓝 (0, a) :=
    continuous_sub.continuousAt.preimage_mem_nhds (by simpa only [zero_sub] using hU)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsub_nhds
  rcases hsub_nhds with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
  obtain ⟨V₁, hV₁W, hV₁o, h0V₁⟩ := mem_nhds_iff.mp hW₁_nhds
  obtain ⟨V₂, hV₂W, hV₂o, haV₂⟩ := mem_nhds_iff.mp hW₂_nhds
  obtain ⟨n₁, _, hBpos⟩ := ha A hAm hApos V₂ (hV₂o.mem_nhds haV₂)
  have hBm : MeasurableSet {x ∈ A | (e : X → X)^[n₁] x ∈ A ∧ birkhoffSum (e : X → X) φ n₁ x ∈ V₂} :=
    hAm.inter (((e.measurable.iterate n₁) hAm).inter
      (measurable_birkhoffSumNat e.measurable hφm n₁ hV₂o.measurableSet))
  exact exists_diff_return_pos herg hφm hBm hBpos n₁ h0 hV₁o h0V₁ (fun _ hx ↦ hx) fun _ hg₁ _ hg₂ ↦
    hW_sub (Set.mk_mem_prod (hV₁W hg₁) (hV₂W hg₂))

private lemma add_mem_posEssentialValues {X G : Type*} [MeasurableSpace X] [AddCommMonoid G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [ContinuousAdd G]
    [MeasurableAdd₂ G] {e : X ≃ᵐ X} {μ : Measure X} (he : MeasurePreserving e μ μ)
    {φ : X → G} (hφm : Measurable φ) {a b : G}
    (ha : a ∈ posEssentialValues (e : X → X) φ μ)
    (hb : b ∈ posEssentialValues (e : X → X) φ μ) :
    a + b ∈ posEssentialValues (e : X → X) φ μ := by
  intro A hAm hApos U hU
  have hprod_nhds : (fun p : G × G ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 (a, b) :=
    continuous_add.continuousAt.preimage_mem_nhds hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_nhds
  rcases hprod_nhds with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
  obtain ⟨V₁, hV₁W, hV₁o, haV₁⟩ := mem_nhds_iff.mp hW₁_nhds
  obtain ⟨V₂, hV₂W, hV₂o, hbV₂⟩ := mem_nhds_iff.mp hW₂_nhds
  obtain ⟨n₁, hn₁, hBpos⟩ := ha A hAm hApos V₁ (hV₁o.mem_nhds haV₁)
  let B : Set X := {x ∈ A | (e : X → X)^[n₁] x ∈ A ∧ birkhoffSum (e : X → X) φ n₁ x ∈ V₁}
  have hBm : MeasurableSet B :=
    hAm.inter (((e.measurable.iterate n₁) hAm).inter
      (measurable_birkhoffSumNat e.measurable hφm n₁ hV₁o.measurableSet))
  let C : Set X := (e.symm : X → X)^[n₁] ⁻¹' B
  have hCm : MeasurableSet C := (e.symm.measurable.iterate n₁) hBm
  have hCpos : 0 < μ C := by rwa [((he.symm e).iterate n₁).measure_preimage hBm.nullMeasurableSet]
  obtain ⟨n₂, hn₂, hDpos⟩ := hb C hCm hCpos V₂ (hV₂o.mem_nhds hbV₂)
  let D : Set X := {y ∈ C | (e : X → X)^[n₂] y ∈ C ∧ birkhoffSum (e : X → X) φ n₂ y ∈ V₂}
  have hDm : MeasurableSet D :=
    hCm.inter (((e.measurable.iterate n₂) hCm).inter
      (measurable_birkhoffSumNat e.measurable hφm n₂ hV₂o.measurableSet))
  let E : Set X := (e : X → X)^[n₁] ⁻¹' D
  have hEpos : 0 < μ E := by rwa [(he.iterate n₁).measure_preimage hDm.nullMeasurableSet]
  have hE_sub : E ⊆ {x ∈ A | (e : X → X)^[n₁ + n₂] x ∈ A ∧
      birkhoffSum (e : X → X) φ (n₁ + n₂) x ∈ U} := by
    intro x hxE
    have hxB : (e.symm : X → X)^[n₁] ((e : X → X)^[n₁] x) ∈ B := hxE.1
    rw [symm_iterate_apply_iterate e n₁ x] at hxB
    have hnxB : (e.symm : X → X)^[n₁] ((e : X → X)^[n₂] ((e : X → X)^[n₁] x)) ∈ B := hxE.2.1
    have hfinA : (e : X → X)^[n₂] ((e : X → X)^[n₁] x) ∈ A := by
      have h1 := hnxB.2.1
      rwa [iterate_apply_symm_iterate e n₁] at h1
    refine ⟨hxB.1, ?_, ?_⟩
    · rw [Nat.add_comm n₁ n₂, iterate_add_apply]
      exact hfinA
    · rw [birkhoffSum_add_right_apply]
      exact hW_sub (Set.mk_mem_prod (hV₁W hxB.2.2) (hV₂W hxE.2.2))
  exact ⟨n₁ + n₂, by omega, hEpos.trans_le (measure_mono hE_sub)⟩

/-- Under an ergodic measure-preserving measurable automorphism `e : X ≃ᵐ X` on an atomless
σ-finite countably separated measure space `(X, μ)` and a measurable cocycle `φ : X → G`,
`posEssentialValues e φ μ` is either empty or a closed additive subgroup of `G`. -/
theorem posEssentialValues_eq_empty_or_closed_addSubgroup {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    {e : X ≃ᵐ X} {μ : Measure X} [SigmaFinite μ] [IsAtomless μ]
    (herg : Ergodic e μ) {φ : X → G} (hφm : Measurable φ) :
    posEssentialValues (e : X → X) φ μ = ∅ ∨
      ∃ H : AddSubgroup G, IsClosed (H : Set G) ∧ posEssentialValues (e : X → X) φ μ = H := by
  by_cases hμ0 : μ = 0
  · refine Or.inr ⟨⊤, isClosed_univ, ?_⟩
    ext a
    simp [mem_posEssentialValues_iff, hμ0]
  have : NeZero μ := ⟨hμ0⟩
  by_cases hne : (posEssentialValues (e : X → X) φ μ).Nonempty
  · refine Or.inr ⟨{
        carrier := posEssentialValues (e : X → X) φ μ
        zero_mem' := zero_mem_posEssentialValues_of_nonempty herg hφm hne
        add_mem' := add_mem_posEssentialValues herg.toMeasurePreserving hφm
        neg_mem' := fun ha ↦ neg_mem_posEssentialValues_of_zero_mem herg hφm
          (zero_mem_posEssentialValues_of_nonempty herg hφm hne) ha },
      isClosed_posEssentialValues (e : X → X) φ μ, rfl⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Whenever `posEssentialValues e φ μ` is nonempty under an ergodic automorphism on an atomless
σ-finite countably separated space, it coincides with two-sided `essentialValues e φ μ`. -/
theorem posEssentialValues_eq_essentialValues_of_nonempty {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] {e : X ≃ᵐ X} {μ : Measure X} [SigmaFinite μ] [IsAtomless μ]
    (herg : Ergodic e μ) {φ : X → G} (hφm : Measurable φ)
    (hne : (posEssentialValues (e : X → X) φ μ).Nonempty) :
    posEssentialValues (e : X → X) φ μ = essentialValues e.toEquiv φ μ := by
  by_cases hμ0 : μ = 0
  · ext a
    simp [mem_posEssentialValues_iff, mem_essentialValues_iff, hμ0]
  have : NeZero μ := ⟨hμ0⟩
  refine Subset.antisymm (posEssentialValues_subset_essentialValues e.toEquiv φ μ) ?_
  have h0_pos : (0 : G) ∈ posEssentialValues (e : X → X) φ μ :=
    zero_mem_posEssentialValues_of_nonempty herg hφm hne
  have hneg_pos : ∀ a : G, a ∈ essentialValues e.toEquiv φ μ →
      -a ∈ posEssentialValues (e : X → X) φ μ := by
    intro a ha A hAm hApos U hU
    have hsub_nhds : (fun p : G × G ↦ p.1 - p.2) ⁻¹' U ∈ 𝓝 (0, a) :=
      continuous_sub.continuousAt.preimage_mem_nhds (by simpa only [zero_sub] using hU)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hsub_nhds
    rcases hsub_nhds with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
    obtain ⟨V₁, hV₁W, hV₁o, h0V₁⟩ := mem_nhds_iff.mp hW₁_nhds
    obtain ⟨V₂, hV₂W, hV₂o, haV₂⟩ := mem_nhds_iff.mp hW₂_nhds
    obtain ⟨n, hBpos⟩ := ha A hAm hApos V₂ (hV₂o.mem_nhds haV₂)
    let B : Set X := {x ∈ A | (e.toEquiv ^ n) x ∈ A ∧ birkhoffSumInt e.toEquiv φ n x ∈ V₂}
    have hBm : MeasurableSet B :=
      hAm.inter ((measurable_zpow_perm e n hAm).inter
        (measurable_birkhoffSumInt hφm n hV₂o.measurableSet))
    cases le_or_gt n 0 with
    | inl hle =>
      let k : ℕ := (-n).toNat
      have hnk : n = -(k : ℤ) := by omega
      obtain ⟨n₂, hn₂, hDpos⟩ := h0_pos B hBm hBpos V₁ (hV₁o.mem_nhds h0V₁)
      let D : Set X := {x ∈ B | (e : X → X)^[n₂] x ∈ B ∧ birkhoffSum (e : X → X) φ n₂ x ∈ V₁}
      have hDm : MeasurableSet D :=
        hBm.inter (((e.measurable.iterate n₂) hBm).inter
          (measurable_birkhoffSumNat e.measurable hφm n₂ hV₁o.measurableSet))
      let E : Set X := (e : X → X)^[k] ⁻¹' D
      have hEpos : 0 < μ E := by
        rwa [(herg.toMeasurePreserving.iterate k).measure_preimage hDm.nullMeasurableSet]
      have hE_sub : E ⊆ {z ∈ A | (e : X → X)^[k + n₂] z ∈ A ∧
          birkhoffSum (e : X → X) φ (k + n₂) z ∈ U} := by
        intro z hzE
        let x := (e : X → X)^[k] z
        have hxD : x ∈ D := hzE
        have hzx : (e.toEquiv ^ n) x = z := by
          rw [hnk, zpow_neg, zpow_natCast]
          have hpow : ⇑(e.toEquiv ^ k) = (e : X → X)^[k] := by
            rw [Equiv.Perm.coe_pow]; rfl
          change (e.toEquiv ^ k).symm ((e : X → X)^[k] z) = z
          rw [← hpow]
          exact (e.toEquiv ^ k).symm_apply_apply z
        have hzA : z ∈ A := hzx ▸ hxD.1.2.1
        have hknzA : (e : X → X)^[k + n₂] z ∈ A := by
          rw [Nat.add_comm k n₂, iterate_add_apply]
          exact hxD.2.1.1
        have hsum_mem : birkhoffSum (e : X → X) φ (k + n₂) z ∈ U := by
          rw [birkhoffSum_add_right_apply]
          have hk_neg : birkhoffSum (e : X → X) φ k z = -birkhoffSumInt e.toEquiv φ n x := by
            rw [hnk, birkhoffSumInt_neg, birkhoffSumInt_natCast, neg_neg]
            have hxz : (e.toEquiv ^ (-(k : ℤ))) x = z := by rwa [← hnk]
            change birkhoffSum (e : X → X) φ k z =
              birkhoffSum (e : X → X) φ k ((e.toEquiv ^ (-(k : ℤ))) x)
            rw [hxz]
          rw [hk_neg, neg_add_eq_sub]
          exact hW_sub (Set.mk_mem_prod (hV₁W hxD.2.2) (hV₂W hxD.1.2.2))
        exact ⟨hzA, hknzA, hsum_mem⟩
      exact ⟨k + n₂, by omega, hEpos.trans_le (measure_mono hE_sub)⟩
    | inr hpos =>
      let n₁ : ℕ := n.toNat
      have hnn₁ : n = (n₁ : ℤ) := by omega
      refine exists_diff_return_pos herg hφm hBm hBpos n₁ h0_pos hV₁o h0V₁ (fun x hxB ↦ ?_)
        fun _ hg₁ _ hg₂ ↦ hW_sub (Set.mk_mem_prod (hV₁W hg₁) (hV₂W hg₂))
      obtain ⟨hxA, hnxA, hsum1⟩ := hxB
      rw [hnn₁, zpow_natCast, Equiv.Perm.coe_pow] at hnxA
      rw [hnn₁, birkhoffSumInt_natCast] at hsum1
      exact ⟨hxA, hnxA, hsum1⟩
  intro a ha
  have hne_a := hneg_pos (-a) (neg_mem_essentialValues herg.toMeasurePreserving hφm ha)
  simpa only [neg_neg] using hne_a

/-- When `skewProduct (e : X → X) φ` is conservative with respect to `μ.prod ν` for an `s`-finite
open-positive measure `ν` on `G`, `posEssentialValues (e : X → X) φ μ` coincides with two-sided
`essentialValues e.toEquiv φ μ`. -/
theorem posEssentialValues_eq_essentialValues_of_conservative {X G : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] {e : X ≃ᵐ X} {μ : Measure X} [SigmaFinite μ] [IsAtomless μ]
    (herg : Ergodic e μ) {ν : Measure G} [SFinite ν] [ν.IsOpenPosMeasure] {φ : X → G}
    (hφm : Measurable φ) (hcons : Conservative (skewProduct (e : X → X) φ) (μ.prod ν)) :
    posEssentialValues (e : X → X) φ μ = essentialValues e.toEquiv φ μ := by
  have h0 : (0 : G) ∈ posEssentialValues (e : X → X) φ μ := by
    intro A hAm hApos U hU
    obtain ⟨V, hVU, hVo, h0V⟩ := mem_nhds_iff.mp hU
    let S : ℕ → Set X := fun n ↦
      {x ∈ A | (e : X → X)^[n] x ∈ A ∧ birkhoffSum (e : X → X) φ n x ∈ V}
    have hSm : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
      hAm.inter (((e.measurable.iterate n) hAm).inter
        (measurable_birkhoffSumNat e.measurable hφm n hVo.measurableSet))
    by_contra hnone
    push Not at hnone
    let N : Set X := ⋃ n : {n : ℕ // 1 ≤ n}, S n.val
    have hNm : MeasurableSet N := MeasurableSet.iUnion fun n ↦ hSm n.val
    have hN0 : μ N = 0 := measure_iUnion_null fun n ↦ by
      have h0n : μ {x ∈ A | (e : X → X)^[n.val] x ∈ A ∧
          birkhoffSum (e : X → X) φ n.val x ∈ U} = 0 :=
        nonpos_iff_eq_zero.mp (hnone n.val n.property)
      refine measure_mono_null (fun x hx ↦ ?_) h0n
      exact ⟨hx.1, hx.2.1, hVU hx.2.2⟩
    have hAN_pos : 0 < μ (A \ N) := by
      have hcov : A ⊆ (A \ N) ∪ N := fun x hx ↦ by
        by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · exact Or.inl ⟨hx, hxN⟩
      have hle : μ A ≤ μ (A \ N) + μ N := (measure_mono hcov).trans (measure_union_le _ _)
      rw [hN0, add_zero] at hle
      exact hApos.trans_le hle
    obtain ⟨n, hn1, x, hxAN, hnxAN, hsum⟩ :=
      hcons.exists_mem_iterate_birkhoffSum_mem_nhds (hAm.diff hNm) hAN_pos (hVo.mem_nhds h0V)
    exact hxAN.2 (mem_iUnion.mpr ⟨⟨n, hn1⟩, hxAN.1, hnxAN.1, hsum⟩)
  exact posEssentialValues_eq_essentialValues_of_nonempty herg hφm ⟨0, h0⟩

end PosSubgroupAndCriterion

/-! ### 4. Sharpness and Separation Witnesses -/

section Witnesses

/-- On the atomic one-point space `(Unit, Measure.dirac ())` under `id`, the positive-time
essential values of the constant cocycle `1 : ℤ` form the strictly positive integers
`{k : ℤ | 1 ≤ k}`. -/
theorem posEssentialValues_unit_const_one :
    posEssentialValues (id : Unit → Unit) (fun _ ↦ (1 : ℤ)) (Measure.dirac ()) =
      {k : ℤ | 1 ≤ k} := by
  ext k
  rw [mem_posEssentialValues_iff_discrete, mem_ofPred_eq]
  constructor
  · intro hk
    obtain ⟨n, hn1, hpos⟩ := hk univ .univ (by simp)
    obtain ⟨x, _, _, hsum⟩ := nonempty_of_measure_ne_zero hpos.ne'
    rw [birkhoffSum_apply_of_comp_eq rfl n x, nsmul_eq_mul, mul_one] at hsum
    omega
  · intro hk1
    refine fun A hAm hApos ↦ ⟨k.toNat, by omega, ?_⟩
    have hmemA : () ∈ A := by
      by_contra hnot
      rw [Measure.dirac_apply' () hAm, indicator_of_notMem hnot] at hApos
      exact lt_irrefl 0 hApos
    have hsub : ({()} : Set Unit) ⊆
        {x ∈ A | (id : Unit → Unit)^[k.toNat] x ∈ A ∧
          birkhoffSum id (fun _ ↦ (1 : ℤ)) k.toNat x = k} := by
      rintro ⟨⟩ _
      refine ⟨hmemA, by simpa using hmemA, ?_⟩
      rw [birkhoffSum_apply_of_comp_eq rfl k.toNat (), nsmul_eq_mul, mul_one]
      omega
    exact (by simp : (0 : ℝ≥0∞) < (Measure.dirac ()) {()}).trans_le (measure_mono hsub)

/-- On the atomic space `(Unit, Measure.dirac (), id)` with constant cocycle `1 : ℤ`,
`posEssentialValues` is nonempty yet does not form an additive subgroup of `ℤ`, showing that
`[IsAtomless μ]` cannot be omitted in `posEssentialValues_eq_empty_or_closed_addSubgroup`. -/
theorem posEssentialValues_unit_const_one_not_addSubgroup :
    (posEssentialValues (id : Unit → Unit) (fun _ ↦ (1 : ℤ)) (Measure.dirac ())).Nonempty ∧
      ¬ ∃ H : AddSubgroup ℤ,
          posEssentialValues (id : Unit → Unit) (fun _ ↦ (1 : ℤ)) (Measure.dirac ()) = H := by
  rw [posEssentialValues_unit_const_one]
  refine ⟨⟨1, by simp⟩, ?_⟩
  rintro ⟨H, hH⟩
  have h0 : (0 : ℤ) ∈ (H : Set ℤ) := H.zero_mem
  rw [← hH, mem_ofPred_eq] at h0
  omega

/-- The indicator cocycle `b ↦ if b then 1 else 0` from `Bool` into `Fin 2`. -/
def boolHalfModTwoObs (b : Bool) : Fin 2 :=
  if b then 1 else 0

/-- Definitional expansion of `MeasureTheory.boolHalfModTwoObs`. -/
lemma boolHalfModTwoObs_def : boolHalfModTwoObs = fun b : Bool ↦ if b then (1 : Fin 2) else 0 :=
  rfl

@[simp, grind =]
lemma boolHalfModTwoObs_true : boolHalfModTwoObs true = 1 := rfl

@[simp, grind =]
lemma boolHalfModTwoObs_false : boolHalfModTwoObs false = 0 := rfl

private lemma uniformBoolMeasure_singleton_pos (b : Bool) :
    0 < uniformBoolMeasure ({b} : Set Bool) := by
  by_contra hle
  have h0 : uniformBoolMeasure ({b} : Set Bool) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hcompl : uniformBoolMeasure ({!b} : Set Bool) = 0 := by
    have hpre : Bool.not ⁻¹' ({b} : Set Bool) = {!b} := by ext x; cases x <;> cases b <;> simp
    rw [← hpre, measurePreserving_not_uniformBoolMeasure.measure_preimage
      (MeasurableSet.singleton b).nullMeasurableSet, h0]
  have huniv : uniformBoolMeasure (univ : Set Bool) = 0 := by
    have hu : (univ : Set Bool) = {b} ∪ {!b} := by ext x; cases x <;> cases b <;> simp
    rw [hu]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [h0, hcompl]))
  exact (Measure.measure_univ_pos.mpr (NeZero.ne uniformBoolMeasure)).ne' huniv

/-- On `(Bool, uniformBoolMeasure, Bool.not)`, the `Fin 2`-valued cocycle `boolHalfModTwoObs`
has `posEssentialValues = Set.univ`. -/
theorem posEssentialValues_bool_finTwo_eq_univ :
    posEssentialValues Bool.not boolHalfModTwoObs uniformBoolMeasure = Set.univ := by
  ext a
  simp only [mem_univ, iff_true]
  rw [mem_posEssentialValues_iff_discrete]
  intro A _ hApos
  obtain ⟨b, hbA⟩ := nonempty_of_measure_ne_zero hApos.ne'
  fin_cases a
  · refine ⟨4, by omega, (uniformBoolMeasure_singleton_pos b).trans_le (measure_mono ?_)⟩
    intro x hx
    rcases mem_singleton_iff.mp hx with rfl
    refine ⟨hbA, ?_, ?_⟩
    · have h4 : Bool.not^[4] x = x := by cases x <;> rfl
      rw [h4]
      exact hbA
    · cases x <;> decide
  · refine ⟨2, by omega, (uniformBoolMeasure_singleton_pos b).trans_le (measure_mono ?_)⟩
    intro x hx
    rcases mem_singleton_iff.mp hx with rfl
    refine ⟨hbA, ?_, ?_⟩
    · have h2 : Bool.not^[2] x = x := by cases x <;> rfl
      rw [h2]
      exact hbA
    · cases x <;> decide

/-- On `(Bool, uniformBoolMeasure)` under the swap permutation `Equiv.swap false true`,
`boolHalfModTwoObs` has two-sided `essentialValues = Set.univ`. -/
theorem essentialValues_bool_finTwo_eq_univ :
    essentialValues (Equiv.swap false true) boolHalfModTwoObs uniformBoolMeasure = Set.univ := by
  refine Subset.antisymm (subset_univ _) ?_
  have hsub := posEssentialValues_subset_essentialValues
    (Equiv.swap false true) boolHalfModTwoObs uniformBoolMeasure
  have hcoe : ⇑(Equiv.swap false true) = Bool.not := by ext b; cases b <;> rfl
  rwa [hcoe, posEssentialValues_bool_finTwo_eq_univ] at hsub

/-- On `(Bool, uniformBoolMeasure)` under `Equiv.swap false true`, the constant cocycle `1 : ℤ`
has proper nontrivial closed subgroup `essentialValues = AddSubgroup.zmultiples 2`. -/
theorem essentialValues_bool_const_one_int :
    essentialValues (Equiv.swap false true) (fun _ ↦ (1 : ℤ)) uniformBoolMeasure =
      (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) := by
  let e : Equiv.Perm Bool := Equiv.swap false true
  have he_apply : ∀ b : Bool, e b = !b := fun b ↦ by cases b <;> rfl
  have he_symm : e.symm = e := Equiv.symm_swap false true
  have hsum_eq : ∀ (n : ℤ) (b : Bool), birkhoffSumInt e (fun _ ↦ (1 : ℤ)) n b = n := by
    intro n b
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, birkhoffSumInt_natCast,
        birkhoffSum_apply_of_comp_eq rfl m b, nsmul_eq_mul, mul_one]
    | negSucc m =>
      change -birkhoffSum e.symm (fun _ ↦ (1 : ℤ)) (m + 1) b = Int.negSucc m
      rw [birkhoffSum_apply_of_comp_eq rfl (m + 1) b, nsmul_eq_mul, mul_one]
      omega
  ext k
  rw [mem_essentialValues_iff_discrete, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hk
    obtain ⟨n, hpos⟩ := hk {false} (.singleton false) (uniformBoolMeasure_singleton_pos false)
    obtain ⟨x, hx1, hx2, hx3⟩ := nonempty_of_measure_ne_zero hpos.ne'
    rw [mem_singleton_iff] at hx1 hx2
    subst hx1
    rw [hsum_eq] at hx3
    subst hx3
    have hpar : ∀ m : ℕ, (e^[m] false = false) → ∃ q : ℤ, q • (2 : ℤ) = (m : ℤ) := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => exact ⟨0, by simp⟩
        | 1 => simp [he_apply] at hm
        | m + 2 =>
          have hm' : e^[m] false = false := by
            simpa [iterate_succ_apply', he_apply] using hm
          obtain ⟨q, hq⟩ := ih m (by omega) hm'
          refine ⟨q + 1, ?_⟩
          rw [zsmul_eq_mul] at hq ⊢
          push_cast at hq ⊢
          linarith
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] at hx2
      simpa only [Int.ofNat_eq_natCast] using hpar m hx2
    | negSucc m =>
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, he_symm, Equiv.Perm.coe_pow] at hx2
      obtain ⟨q, hq⟩ := hpar (m + 1) hx2
      refine ⟨-q, ?_⟩
      rw [zsmul_eq_mul] at hq ⊢
      push_cast at hq ⊢
      change _ = -((m : ℤ) + 1)
      linarith
  · rintro ⟨q, rfl⟩ A _ hApos
    obtain ⟨b, hbA⟩ := nonempty_of_measure_ne_zero hApos.ne'
    refine ⟨q • (2 : ℤ), (uniformBoolMeasure_singleton_pos b).trans_le (measure_mono ?_)⟩
    intro x hx
    rcases mem_singleton_iff.mp hx with rfl
    have he2 : e ^ (2 : ℤ) = 1 := by
      ext y; change e (e y) = y; cases y <;> rfl
    have hpow : (e ^ (q • (2 : ℤ))) x = x := by
      rw [zsmul_eq_mul, mul_comm, zpow_mul, he2, one_zpow, Equiv.Perm.one_apply]
    have hpowA : (Equiv.swap false true ^ (q • (2 : ℤ))) x ∈ A := by
      change (e ^ (q • (2 : ℤ))) x ∈ A
      rwa [hpow]
    exact ⟨hbA, hpowA, hsum_eq _ x⟩

private lemma nullSingletonClass_volume_unitAddCircle_of_addOrderOf_eq_zero
    {a : UnitAddCircle} (ha : addOrderOf a = 0) :
    NullSingletonClass (volume : Measure UnitAddCircle) := by
  refine ⟨fun x ↦ ?_⟩
  have hinj : Function.Injective (fun i : ℕ ↦ x + i • a) := by
    intro i j hij
    by_contra hne
    wlog hij_lt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hij_lt) (Ne.symm hne))
    have hsub : (j - i) • a = 0 := by
      have h1 : j • a = i • a := add_left_cancel hij.symm
      have h2 : (i + (j - i)) • a = i • a + 0 := by
        rw [Nat.add_sub_of_le hij_lt.le, h1, add_zero]
      rw [add_nsmul] at h2
      exact add_left_cancel h2
    exact (addOrderOf_eq_zero_iff.mp ha)
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨j - i, by omega, hsub⟩)
  by_contra hne0
  have hfin : volume (univ : Set UnitAddCircle) < ∞ := measure_lt_top volume univ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, volume (univ : Set UnitAddCircle) < (m : ℝ≥0∞) * volume {x} := by
    obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hfin.ne hne0).ne
    refine ⟨r, ?_⟩
    exact (ENNReal.div_lt_iff (Or.inl hne0) (Or.inl (measure_ne_top volume {x}))).mp hr
  let S : Set UnitAddCircle := ⋃ i ∈ Finset.range m, {x + i • a}
  have hS_eq : volume S = (m : ℝ≥0∞) * volume {x} := by
    rw [measure_biUnion_finset]
    · have hconst : ∀ i ∈ Finset.range m,
          volume ({x + i • a} : Set UnitAddCircle) = volume {x} := by
        intro i _
        have hpre : (· + (-(i • a))) ⁻¹' ({x} : Set UnitAddCircle) = {x + i • a} := by
          ext y
          simp
        rw [← hpre, measure_preimage_add_right]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro i _ j _ hij
      exact Set.disjoint_singleton.mpr fun heq ↦ hij (hinj heq)
    · intro i _
      exact MeasurableSet.singleton _
  exact hm.not_ge (hS_eq ▸ measure_mono (subset_univ S))

/-- On `(UnitAddCircle, volume)` under an irrational rotation (`addOrderOf a = 0`), the
constant cocycle `1 : ℤ` has `posEssentialValues = ∅`, realizing the empty branch of
`posEssentialValues_eq_empty_or_closed_addSubgroup` on an atomless ergodic probability space. -/
theorem posEssentialValues_addCircle_irrational_const_one_eq_empty
    {a : UnitAddCircle} (ha : addOrderOf a = 0) :
    posEssentialValues (fun x : UnitAddCircle ↦ x + a) (fun _ ↦ (1 : ℤ)) volume = ∅ := by
  let e : UnitAddCircle ≃ᵐ UnitAddCircle := MeasurableEquiv.addRight a
  have herg : Ergodic e (volume : Measure UnitAddCircle) :=
    AddCircle.ergodic_add_right.mpr ha
  have hns : NullSingletonClass (volume : Measure UnitAddCircle) :=
    nullSingletonClass_volume_unitAddCircle_of_addOrderOf_eq_zero ha
  have hatom : IsAtomless (volume : Measure UnitAddCircle) :=
    (isAtomless_iff_nullSingletonClass (X := UnitAddCircle)).mpr hns
  rcases posEssentialValues_eq_empty_or_closed_addSubgroup herg
    (measurable_const : Measurable fun _ : UnitAddCircle ↦ (1 : ℤ)) with h0 | ⟨H, _, hH⟩
  · exact h0
  · exfalso
    have hzero : (0 : ℤ) ∈ posEssentialValues (e : UnitAddCircle → UnitAddCircle)
        (fun _ ↦ (1 : ℤ)) volume := by
      rw [hH]
      exact H.zero_mem
    rw [mem_posEssentialValues_iff_discrete] at hzero
    obtain ⟨n, hn1, hpos⟩ := hzero univ .univ (Measure.measure_univ_pos.mpr (NeZero.ne volume))
    obtain ⟨x, _, _, hsum⟩ := nonempty_of_measure_ne_zero hpos.ne'
    rw [birkhoffSum_apply_of_comp_eq rfl n x, nsmul_eq_mul, mul_one] at hsum
    omega

/-- Combined separation witness for essential values: exhibits a nontrivial full-group cocycle
(`essentialValues = Set.univ`), a nontrivial proper-subgroup cocycle (`essentialValues ≠ {0}` and
`essentialValues ≠ Set.univ`), and an atomless ergodic system with `posEssentialValues = ∅`. -/
theorem exists_nontrivial_essentialValues_witnesses :
    (posEssentialValues Bool.not boolHalfModTwoObs uniformBoolMeasure = Set.univ) ∧
      ((2 : ℤ) ∈ essentialValues (Equiv.swap false true)
        (fun _ ↦ (1 : ℤ)) uniformBoolMeasure ∧
        (1 : ℤ) ∉ essentialValues (Equiv.swap false true)
        (fun _ ↦ (1 : ℤ)) uniformBoolMeasure) ∧
      (∃ a : UnitAddCircle, addOrderOf a = 0 ∧
        posEssentialValues (fun x : UnitAddCircle ↦ x + a) (fun _ ↦ (1 : ℤ)) volume = ∅) := by
  refine ⟨posEssentialValues_bool_finTwo_eq_univ, ⟨?_, ?_⟩, ?_⟩
  · rw [essentialValues_bool_const_one_int, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, one_smul ℤ 2⟩
  · rw [essentialValues_bool_const_one_int, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    rintro ⟨q, hq⟩
    rw [zsmul_eq_mul] at hq
    omega
  · have hirr : Irrational (Real.sqrt 2 / (1 : ℝ)) := by
      simpa only [div_one] using irrational_sqrt_two
    have hdense :=
      (AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2) (p := (1 : ℝ))).mpr hirr
    have hord : addOrderOf ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 :=
      AddCircle.denseRange_zsmul_iff.mp hdense
    exact ⟨(Real.sqrt 2 : ℝ), hord,
      posEssentialValues_addCircle_irrational_const_one_eq_empty hord⟩

end Witnesses

end MeasureTheory
