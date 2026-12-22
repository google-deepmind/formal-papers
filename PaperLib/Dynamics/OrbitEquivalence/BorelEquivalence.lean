module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Logic.Equiv.PartialEquiv
public import TauCeti.MeasureTheory.MeasurableSpace.Graph
public import TauCeti.SetTheory.Descriptive.EZero

import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.Group.CountableAction

/-!
# Countable Borel Equivalence Relations and Full Pseudogroups

This module develops countable Borel and countably measurably generated equivalence relations,
the full pseudogroup `[[E]]` and Borel full group `[E]`, invariance and ergodicity of measures,
bridges to countable group actions and the dyadic tail relation `E₀`, and functoriality under
measurable orbit equivalence.

## Main declarations

- `MeasurableEquiv.instGroup`: group structure under composition on `X ≃ᵐ X`.
- `Setoid.IsCountableBorel`: countable Borel equivalence relations.
- `Setoid.IsCountablyMeasurablyGenerated`: countably measurably generated equivalence relations,
  with `Setoid.IsCountablyMeasurablyGenerated.isCountableBorel`.
- `TauCeti.instIsCountablyMeasurablyGeneratedEZero`, `TauCeti.instIsCountableBorelEZero`: the
  dyadic tail relation `E₀` on `ℕ → Bool` is countably measurably generated and countable Borel.
- `Setoid.PartialBorelEquiv`, `Setoid.borelFullGroup`: the full pseudogroup `[[E]]` and Borel full
  group `[E]`.
- `Setoid.IsMeasurePreserving`, `Setoid.IsInvariantSet`, `Setoid.IsErgodic`: measure preservation,
  set invariance, and ergodicity for setoids, bridged to countable group actions.
- `Setoid.MeasurableOrbitEquiv`: measurable orbit equivalence and transfer of `[[E]]`, `[E]`,
  measure preservation, and ergodicity.

## References

* Sergey Bezuglyi, Palle E. T. Jorgensen, *IFS measures on generalized Bratteli diagrams*,
  arXiv:2210.14059 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Set

namespace MeasurableEquiv

section Group

variable {X : Type*} [MeasurableSpace X]

/-- Measurable automorphisms `X ≃ᵐ X` form a group under composition, with `(f * g) x = f (g x)`
and `f⁻¹ = f.symm`. -/
instance instGroup : Group (X ≃ᵐ X) where
  mul f g := g.trans f
  mul_assoc _ _ _ := rfl
  one := .refl X
  one_mul _ := ext (funext fun _ ↦ rfl)
  mul_one _ := ext (funext fun _ ↦ rfl)
  inv := .symm
  inv_mul_cancel := self_trans_symm

/-- The identity measurable automorphism acts as the identity function. -/
@[simp, grind =]
theorem one_apply (x : X) : (1 : X ≃ᵐ X) x = x := by rfl

/-- Composition multiplication in `X ≃ᵐ X` acts by function composition. -/
@[simp, grind =]
theorem mul_apply (f g : X ≃ᵐ X) (x : X) : (f * g) x = f (g x) := by rfl

/-- Group inversion in `X ≃ᵐ X` coincides with `MeasurableEquiv.symm`. -/
@[simp, grind =]
theorem inv_eq_symm (f : X ≃ᵐ X) : f⁻¹ = f.symm := by rfl

end Group

end MeasurableEquiv

namespace Setoid

/-! ### 1. Countable Borel and countably measurably generated equivalence relations -/

/-- A setoid `E` on a measurable space `X` is a countable Borel equivalence relation if its graph
is measurable in `X × X` and every `E`-equivalence class is countable. -/
class IsCountableBorel {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop where
  /-- The graph `{(x, y) | E x y}` is measurable in `X × X`. -/
  measurableSet_graph : MeasurableSet {p : X × X | E p.1 p.2}
  /-- Every `E`-equivalence class `{y | E x y}` is countable. -/
  countable_equivClass : ∀ x : X, {y : X | E x y}.Countable

/-- Characterization of `Setoid.IsCountableBorel`. -/
theorem isCountableBorel_iff {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.IsCountableBorel ↔
      MeasurableSet {p : X × X | E p.1 p.2} ∧ ∀ x : X, {y : X | E x y}.Countable :=
  ⟨fun h ↦ ⟨h.measurableSet_graph, h.countable_equivClass⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A setoid `E` on a measurable space `X` is countably measurably generated if there exists a
sequence of measurable maps `ψ : ℕ → X → X` generating every `E`-equivalence class. -/
class IsCountablyMeasurablyGenerated {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop where
  /-- Existence of a countable family of measurable self-maps generating `E`. -/
  exists_measurable_generators :
    ∃ ψ : ℕ → X → X, (∀ n, Measurable (ψ n)) ∧ ∀ x y, E x y ↔ ∃ n : ℕ, y = ψ n x

/-- Characterization of `Setoid.IsCountablyMeasurablyGenerated`. -/
theorem isCountablyMeasurablyGenerated_iff {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.IsCountablyMeasurablyGenerated ↔
      ∃ ψ : ℕ → X → X, (∀ n, Measurable (ψ n)) ∧ ∀ x y, E x y ↔ ∃ n : ℕ, y = ψ n x :=
  ⟨fun h ↦ h.exists_measurable_generators, fun h ↦ ⟨h⟩⟩

/-- On a measurable space with measurable diagonal, every countably measurably generated setoid is
a countable Borel equivalence relation. -/
instance IsCountablyMeasurablyGenerated.isCountableBorel {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] {E : Setoid X} [IsCountablyMeasurablyGenerated E] : IsCountableBorel E where
  measurableSet_graph := by
    obtain ⟨ψ, hψ_meas, hψ_iff⟩ :=
      IsCountablyMeasurablyGenerated.exists_measurable_generators (E := E)
    have hgraph : {p : X × X | E p.1 p.2} = ⋃ n : ℕ, {p : X × X | p.2 = ψ n p.1} := by
      ext ⟨x, y⟩; simp [hψ_iff]
    rw [hgraph]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_eq_fun measurable_snd ((hψ_meas n).comp measurable_fst)
  countable_equivClass x := by
    obtain ⟨ψ, _, hψ_iff⟩ :=
      IsCountablyMeasurablyGenerated.exists_measurable_generators (E := E)
    refine (countable_range fun n : ℕ ↦ ψ n x).mono fun y hy ↦ ?_
    obtain ⟨n, rfl⟩ := (hψ_iff x y).1 hy
    exact ⟨n, rfl⟩

/-- The indiscrete setoid `⊤` on `ℝ` is not countable Borel because `ℝ` is uncountable. -/
theorem not_isCountableBorel_top_real : ¬ IsCountableBorel (⊤ : Setoid ℝ) := fun h ↦
  Cardinal.not_countable_real (by simpa using h.countable_equivClass (0 : ℝ))

/-- The indiscrete setoid `⊤` on `ℝ` is not countably measurably generated. -/
theorem not_isCountablyMeasurablyGenerated_top_real :
    ¬ IsCountablyMeasurablyGenerated (⊤ : Setoid ℝ) := fun _ ↦
  not_isCountableBorel_top_real IsCountablyMeasurablyGenerated.isCountableBorel

end Setoid

namespace TauCeti

/-- The dyadic tail equivalence relation `E₀` on `ℕ → Bool` is countably measurably generated by
coordinate bit-flips over finite subsets of `ℕ`. -/
instance instIsCountablyMeasurablyGeneratedEZero :
    eZero.IsCountablyMeasurablyGenerated where
  exists_measurable_generators := by
    classical
    obtain ⟨s, hs⟩ := exists_surjective_nat (Finset ℕ)
    refine ⟨fun k x n ↦ if n ∈ s k then !x n else x n, fun k ↦ ?_, fun x y ↦ ?_⟩
    · refine Measurable.of_eval fun n ↦ ?_
      by_cases hn : n ∈ s k
      · simpa [hn, Function.comp_def] using
          (measurable_of_countable (!·)).comp (measurable_pi_apply n)
      · simpa [hn] using measurable_pi_apply n
    · rw [eZero_iff_finite]
      refine ⟨fun hfin ↦ ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hs hfin.toFinset
        refine ⟨k, funext fun n ↦ ?_⟩
        by_cases hne : x n = y n
        · have hn : n ∉ s k := by simp [hk, hne]
          simp [hn, hne]
        · have hn : n ∈ s k := by simp [hk, hne]
          cases hx : x n <;> cases hy : y n <;> simp_all
      · rintro ⟨k, rfl⟩
        refine (s k).finite_toSet.subset fun n hn ↦ ?_
        by_contra hns
        have hns' : n ∉ s k := Finset.mem_coe.not.1 hns
        exact hn (by simp [hns'])

/-- The dyadic tail equivalence relation `E₀` on `ℕ → Bool` is countable Borel. -/
instance instIsCountableBorelEZero : eZero.IsCountableBorel where
  measurableSet_graph := measurableSet_eZero
  countable_equivClass := countable_setOf_eZero

end TauCeti

namespace Setoid

/-! ### 2. Full pseudogroup and Borel full group -/

/-- An element of the full pseudogroup `[[E]]` of a setoid `E` on a measurable space `X`:
a partial bijection between measurable subsets `source` and `target` of `X`, measurable in both
directions on those subsets, keeping every point of `source` within its `E`-class. -/
structure PartialBorelEquiv {X : Type*} [MeasurableSpace X] (E : Setoid X) extends
    PartialEquiv X X where
  /-- The domain `source` of the partial bijection is measurable. -/
  measurableSet_source : MeasurableSet source
  /-- The codomain `target` of the partial bijection is measurable. -/
  measurableSet_target : MeasurableSet target
  /-- The forward map restricted to `source` is measurable. -/
  measurable_toFun : Measurable (fun x : source ↦ toFun x)
  /-- The inverse map restricted to `target` is measurable. -/
  measurable_invFun : Measurable (fun y : target ↦ invFun y)
  /-- Every element of `source` is `E`-related to its image under `toFun`. -/
  rel_toFun : ∀ x ∈ source, E x (toFun x)

namespace PartialBorelEquiv

section Basic

variable {X : Type*} [MeasurableSpace X] {E : Setoid X}

/-- Underlying function of a `PartialBorelEquiv`. -/
@[coe]
def toFun' (θ : PartialBorelEquiv E) : X → X := θ.toPartialEquiv.toFun

/-- Coercion of a `PartialBorelEquiv` to `X → X`. -/
instance instCoeFun : CoeFun (PartialBorelEquiv E) fun _ ↦ X → X := ⟨toFun'⟩

/-- Coercing `θ.toPartialEquiv` to a function agrees with coercing `θ`. -/
@[simp]
theorem coe_toPartialEquiv (θ : PartialBorelEquiv E) : (θ.toPartialEquiv : X → X) = θ := by rfl

/-- The `toFun` field of `θ : PartialBorelEquiv E` agrees with its function coercion. -/
theorem toFun_eq_coe (θ : PartialBorelEquiv E) : θ.toFun = θ := by rfl

/-- Injective forgetful map from `PartialBorelEquiv E` to `PartialEquiv X X`. -/
theorem toPartialEquiv_injective :
    Injective (toPartialEquiv : PartialBorelEquiv E → PartialEquiv X X)
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl => rfl

/-- Extensionality for `PartialBorelEquiv E`. -/
@[ext]
theorem ext {θ₁ θ₂ : PartialBorelEquiv E} (h₁ : ∀ x, θ₁ x = θ₂ x)
    (h₂ : ∀ x, θ₁.toPartialEquiv.symm x = θ₂.toPartialEquiv.symm x)
    (hs : θ₁.source = θ₂.source) : θ₁ = θ₂ :=
  toPartialEquiv_injective (PartialEquiv.ext h₁ h₂ hs)

/-- `θ : PartialBorelEquiv E` maps points of `θ.source` into `θ.target`. -/
@[simp]
theorem map_source (θ : PartialBorelEquiv E) {x : X} (hx : x ∈ θ.source) : θ x ∈ θ.target :=
  θ.map_source' hx

/-- Every element of `θ.source` is `E`-related to its image under `θ`. -/
theorem rel_apply (θ : PartialBorelEquiv E) {x : X} (hx : x ∈ θ.source) : E x (θ x) :=
  θ.rel_toFun x hx

/-- Measurability of `θ.source ∩ θ ⁻¹' S` for measurable `S`. -/
theorem measurableSet_source_inter_preimage (θ : PartialBorelEquiv E) {S : Set X}
    (hS : MeasurableSet S) : MeasurableSet (θ.source ∩ θ ⁻¹' S) := by
  have heq : θ.source ∩ θ ⁻¹' S =
      (Subtype.val : θ.source → X) '' ((fun x : θ.source ↦ θ x) ⁻¹' S) := by
    ext x; simp [and_comm]
  rw [heq]
  exact (MeasurableEmbedding.subtypeVal θ.measurableSet_source).measurableSet_image.2
    (θ.measurable_toFun hS)

/-- The image under `θ` of any measurable subset `C ⊆ θ.source` is measurable. -/
theorem measurableSet_image_of_subset_source (θ : PartialBorelEquiv E) {C : Set X}
    (hC : MeasurableSet C) (hsub : C ⊆ θ.source) : MeasurableSet (θ '' C) := by
  have heq : θ '' C =
      (Subtype.val : θ.target → X) '' ((fun y : θ.target ↦ θ.invFun y) ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x, hxC, rfl⟩
      refine ⟨⟨θ x, θ.map_source' (hsub hxC)⟩, ?_, rfl⟩
      change θ.invFun (θ.toFun x) ∈ C
      rwa [θ.left_inv' (hsub hxC)]
    · rintro ⟨⟨y, hy⟩, hyC, rfl⟩
      exact ⟨θ.invFun y, hyC, θ.right_inv' hy⟩
  rw [heq]
  exact (MeasurableEmbedding.subtypeVal θ.measurableSet_target).measurableSet_image.2
    (θ.measurable_invFun hC)

/-- Identity element of `[[E]]`. -/
protected def refl (E : Setoid X) : PartialBorelEquiv E where
  toPartialEquiv := PartialEquiv.refl X
  measurableSet_source := MeasurableSet.univ
  measurableSet_target := MeasurableSet.univ
  measurable_toFun := measurable_subtypeVal
  measurable_invFun := measurable_subtypeVal
  rel_toFun x _ := E.refl x

/-- The domain of `PartialBorelEquiv.refl E` is `Set.univ`. -/
@[simp, grind =]
theorem source_refl (E : Setoid X) : (PartialBorelEquiv.refl E).source = univ := by rfl

/-- The codomain of `PartialBorelEquiv.refl E` is `Set.univ`. -/
@[simp, grind =]
theorem target_refl (E : Setoid X) : (PartialBorelEquiv.refl E).target = univ := by rfl

/-- `PartialBorelEquiv.refl E` acts as the identity function. -/
@[simp, grind =]
theorem refl_apply (E : Setoid X) (x : X) : PartialBorelEquiv.refl E x = x := by rfl

/-- Inverse of an element of `[[E]]`. -/
@[symm]
protected def symm (θ : PartialBorelEquiv E) : PartialBorelEquiv E where
  toPartialEquiv := θ.toPartialEquiv.symm
  measurableSet_source := θ.measurableSet_target
  measurableSet_target := θ.measurableSet_source
  measurable_toFun := θ.measurable_invFun
  measurable_invFun := θ.measurable_toFun
  rel_toFun y hy := by
    have hrel := θ.rel_toFun (θ.invFun y) (θ.map_target' hy)
    rw [θ.right_inv' hy] at hrel
    exact E.symm hrel

/-- The domain of `θ.symm` equals `θ.target`. -/
@[simp, grind =]
theorem source_symm (θ : PartialBorelEquiv E) : θ.symm.source = θ.target := by rfl

/-- The codomain of `θ.symm` equals `θ.source`. -/
@[simp, grind =]
theorem target_symm (θ : PartialBorelEquiv E) : θ.symm.target = θ.source := by rfl

/-- The underlying `PartialEquiv` of `θ.symm` equals `θ.toPartialEquiv.symm`. -/
theorem symm_toPartialEquiv (θ : PartialBorelEquiv E) :
    θ.symm.toPartialEquiv = θ.toPartialEquiv.symm := by rfl

/-- Coercing `θ.toPartialEquiv.symm` to a function agrees with coercing `θ.symm`. -/
@[simp]
theorem coe_toPartialEquiv_symm (θ : PartialBorelEquiv E) :
    (θ.toPartialEquiv.symm : X → X) = θ.symm := by rfl

/-- Inversion on `PartialBorelEquiv E` is involutive. -/
@[simp, grind =]
theorem symm_symm (θ : PartialBorelEquiv E) : θ.symm.symm = θ := by rfl

/-- `θ.symm` maps points of `θ.target` into `θ.source`. -/
@[simp]
theorem map_target (θ : PartialBorelEquiv E) {y : X} (hy : y ∈ θ.target) :
    θ.symm y ∈ θ.source := θ.map_target' hy

/-- Left inverse identity `θ.symm (θ x) = x` on `θ.source`. -/
@[simp]
theorem left_inv (θ : PartialBorelEquiv E) {x : X} (hx : x ∈ θ.source) :
    θ.symm (θ x) = x := θ.left_inv' hx

/-- Right inverse identity `θ (θ.symm y) = y` on `θ.target`. -/
@[simp]
theorem right_inv (θ : PartialBorelEquiv E) {y : X} (hy : y ∈ θ.target) :
    θ (θ.symm y) = y := θ.right_inv' hy

/-- Composition of two elements of `[[E]]`. -/
@[trans]
protected def trans (θ₁ θ₂ : PartialBorelEquiv E) : PartialBorelEquiv E where
  toPartialEquiv := θ₁.toPartialEquiv.trans θ₂.toPartialEquiv
  measurableSet_source := θ₁.measurableSet_source_inter_preimage θ₂.measurableSet_source
  measurableSet_target := θ₂.symm.measurableSet_source_inter_preimage θ₁.measurableSet_target
  measurable_toFun := by
    let g₁ : (θ₁.toPartialEquiv.trans θ₂.toPartialEquiv).source → θ₁.source :=
      fun x ↦ ⟨x.val, x.property.1⟩
    let g₂ : (θ₁.toPartialEquiv.trans θ₂.toPartialEquiv).source → θ₂.source :=
      fun x ↦ ⟨θ₁ (g₁ x), x.property.2⟩
    have hg₁ : Measurable g₁ := Measurable.subtype_mk measurable_subtypeVal
    have hg₂ : Measurable g₂ := Measurable.subtype_mk (θ₁.measurable_toFun.comp hg₁)
    exact θ₂.measurable_toFun.comp hg₂
  measurable_invFun := by
    let g₁ : (θ₁.toPartialEquiv.trans θ₂.toPartialEquiv).target → θ₂.target :=
      fun y ↦ ⟨y.val, y.property.1⟩
    let g₂ : (θ₁.toPartialEquiv.trans θ₂.toPartialEquiv).target → θ₁.target :=
      fun y ↦ ⟨θ₂.symm (g₁ y), y.property.2⟩
    have hg₁ : Measurable g₁ := Measurable.subtype_mk measurable_subtypeVal
    have hg₂ : Measurable g₂ := Measurable.subtype_mk (θ₂.measurable_invFun.comp hg₁)
    exact θ₁.measurable_invFun.comp hg₂
  rel_toFun x hx := E.trans (θ₁.rel_toFun x hx.1) (θ₂.rel_toFun (θ₁ x) hx.2)

/-- Domain of the composition `θ₁.trans θ₂`. -/
@[simp, grind =]
theorem source_trans (θ₁ θ₂ : PartialBorelEquiv E) :
    (θ₁.trans θ₂).source = θ₁.source ∩ θ₁ ⁻¹' θ₂.source := by rfl

/-- Codomain of the composition `θ₁.trans θ₂`. -/
@[simp, grind =]
theorem target_trans (θ₁ θ₂ : PartialBorelEquiv E) :
    (θ₁.trans θ₂).target = θ₂.target ∩ θ₂.symm ⁻¹' θ₁.target := by rfl

/-- Pointwise evaluation of the composition `θ₁.trans θ₂`. -/
@[simp, grind =]
theorem trans_apply (θ₁ θ₂ : PartialBorelEquiv E) (x : X) :
    θ₁.trans θ₂ x = θ₂ (θ₁ x) := by rfl

/-- Restriction of `θ : PartialBorelEquiv E` to a measurable subset `C ⊆ θ.source`. -/
def restrict (θ : PartialBorelEquiv E) {C : Set X} (hC : MeasurableSet C)
    (hsub : C ⊆ θ.source) : PartialBorelEquiv E where
  toPartialEquiv :=
    { toFun := θ
      invFun := θ.symm
      source := C
      target := θ '' C
      map_source' := fun _ hx ↦ mem_image_of_mem θ hx
      map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa [θ.left_inv (hsub hx)] using hx
      left_inv' := fun x hx ↦ θ.left_inv (hsub hx)
      right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [θ.left_inv (hsub hx)] }
  measurableSet_source := hC
  measurableSet_target := θ.measurableSet_image_of_subset_source hC hsub
  measurable_toFun := by
    let inc : C → θ.source := fun x ↦ ⟨x.val, hsub x.property⟩
    have hinc : Measurable inc := Measurable.subtype_mk measurable_subtypeVal
    exact θ.measurable_toFun.comp hinc
  measurable_invFun := by
    let inc : (θ '' C : Set X) → θ.target := fun y ↦
      ⟨y.val, by obtain ⟨x, hx, hxy⟩ := y.property; exact hxy ▸ θ.map_source (hsub hx)⟩
    have hinc : Measurable inc := Measurable.subtype_mk measurable_subtypeVal
    exact θ.measurable_invFun.comp hinc
  rel_toFun x hx := θ.rel_toFun x (hsub hx)

/-- The domain of `θ.restrict hC hsub` is `C`. -/
@[simp, grind =]
theorem source_restrict (θ : PartialBorelEquiv E) {C : Set X} (hC : MeasurableSet C)
    (hsub : C ⊆ θ.source) : (θ.restrict hC hsub).source = C := by rfl

/-- The codomain of `θ.restrict hC hsub` is `θ '' C`. -/
@[simp, grind =]
theorem target_restrict (θ : PartialBorelEquiv E) {C : Set X} (hC : MeasurableSet C)
    (hsub : C ⊆ θ.source) : (θ.restrict hC hsub).target = θ '' C := by rfl

/-- `θ.restrict hC hsub` agrees pointwise with `θ`. -/
@[simp, grind =]
theorem restrict_apply (θ : PartialBorelEquiv E) {C : Set X} (hC : MeasurableSet C)
    (hsub : C ⊆ θ.source) (x : X) : θ.restrict hC hsub x = θ x := by rfl

/-- `(θ.restrict hC hsub).symm` agrees pointwise with `θ.symm`. -/
@[simp, grind =]
theorem symm_restrict_apply (θ : PartialBorelEquiv E) {C : Set X} (hC : MeasurableSet C)
    (hsub : C ⊆ θ.source) (y : X) : (θ.restrict hC hsub).symm y = θ.symm y := by rfl

end Basic

end PartialBorelEquiv

section BorelFullGroup

variable {X : Type*} [MeasurableSpace X]

/-- The Borel full group `[E]` of a setoid `E` on `X`, as a subgroup of `X ≃ᵐ X`. -/
def borelFullGroup (E : Setoid X) : Subgroup (X ≃ᵐ X) where
  carrier := {g : X ≃ᵐ X | ∀ x : X, E x (g x)}
  one_mem' x := E.refl x
  mul_mem' {g₁ g₂} hg₁ hg₂ x := E.trans (hg₂ x) (hg₁ (g₂ x))
  inv_mem' {g} hg x := by
    have h := hg (g.symm x)
    rw [g.apply_symm_apply] at h
    exact E.symm h

/-- Carrier characterization of `Setoid.borelFullGroup`. -/
theorem borelFullGroup_def (E : Setoid X) :
    (borelFullGroup E : Set (X ≃ᵐ X)) = {g : X ≃ᵐ X | ∀ x : X, E x (g x)} := by rfl

/-- Membership characterization for `Setoid.borelFullGroup E`. -/
@[simp, grind =]
theorem mem_borelFullGroup_iff {E : Setoid X} {g : X ≃ᵐ X} :
    g ∈ borelFullGroup E ↔ ∀ x : X, E x (g x) := Iff.rfl

/-- Canonical embedding of `borelFullGroup E` into `PartialBorelEquiv E`. -/
def toPartialBorelEquiv {E : Setoid X} (g : borelFullGroup E) : PartialBorelEquiv E where
  toPartialEquiv := g.val.toEquiv.toPartialEquiv
  measurableSet_source := MeasurableSet.univ
  measurableSet_target := MeasurableSet.univ
  measurable_toFun := g.val.measurable.comp measurable_subtypeVal
  measurable_invFun := g.val.symm.measurable.comp measurable_subtypeVal
  rel_toFun x _ := g.property x

/-- The domain of `Setoid.toPartialBorelEquiv g` is `Set.univ`. -/
@[simp, grind =]
theorem source_toPartialBorelEquiv {E : Setoid X} (g : borelFullGroup E) :
    (toPartialBorelEquiv g).source = univ := by rfl

/-- The codomain of `Setoid.toPartialBorelEquiv g` is `Set.univ`. -/
@[simp, grind =]
theorem target_toPartialBorelEquiv {E : Setoid X} (g : borelFullGroup E) :
    (toPartialBorelEquiv g).target = univ := by rfl

/-- Pointwise evaluation of `Setoid.toPartialBorelEquiv g`. -/
@[simp, grind =]
theorem toPartialBorelEquiv_apply {E : Setoid X} (g : borelFullGroup E) (x : X) :
    toPartialBorelEquiv g x = g.val x := by rfl

/-- Injectivity of `Setoid.toPartialBorelEquiv`. -/
theorem toPartialBorelEquiv_injective {E : Setoid X} :
    Injective (toPartialBorelEquiv (E := E)) := fun _ _ h ↦ by
  ext x; exact congrArg (fun θ : PartialBorelEquiv E ↦ θ x) h

end BorelFullGroup

/-! ### 3. Measure-preserving and ergodic relations, group actions, and orbit equivalence -/

section InvarianceAndErgodicity

variable {X : Type*} [MeasurableSpace X]

/-- A setoid `E` on `(X, μ)` is `μ`-preserving if every `θ : PartialBorelEquiv E` preserves the
`μ`-measure of every measurable subset of `θ.source`. -/
def IsMeasurePreserving (E : Setoid X) (μ : Measure X) : Prop :=
  ∀ (θ : PartialBorelEquiv E) ⦃C : Set X⦄,
    MeasurableSet C → C ⊆ θ.source → μ (θ.toPartialEquiv '' C) = μ C

/-- Unfolding characterization of `Setoid.IsMeasurePreserving`. -/
theorem isMeasurePreserving_def (E : Setoid X) (μ : Measure X) :
    E.IsMeasurePreserving μ ↔
      ∀ (θ : PartialBorelEquiv E) ⦃C : Set X⦄,
        MeasurableSet C → C ⊆ θ.source → μ (θ.toPartialEquiv '' C) = μ C := Iff.rfl

/-- Under `E.IsMeasurePreserving μ`, `θ` preserves the measure of measurable subsets of
`θ.source`. -/
theorem IsMeasurePreserving.measure_image_eq {E : Setoid X} {μ : Measure X}
    (h : E.IsMeasurePreserving μ) (θ : PartialBorelEquiv E) {C : Set X}
    (hC : MeasurableSet C) (hsub : C ⊆ θ.source) : μ (θ '' C) = μ C :=
  h θ hC hsub

/-- Under `E.IsMeasurePreserving μ`, every `θ : PartialBorelEquiv E` has equal target and source
measures. -/
theorem IsMeasurePreserving.measure_target_eq_measure_source {E : Setoid X} {μ : Measure X}
    (h : E.IsMeasurePreserving μ) (θ : PartialBorelEquiv E) : μ θ.target = μ θ.source := by
  rw [← θ.toPartialEquiv.image_source_eq_target]
  exact h θ θ.measurableSet_source Subset.rfl

/-- A subset `A ⊆ X` is `E`-invariant if it is saturated under `E`. -/
def IsInvariantSet {Y : Type*} (E : Setoid Y) (A : Set Y) : Prop :=
  ∀ ⦃x y : Y⦄, E x y → x ∈ A → y ∈ A

/-- Characterization of `Setoid.IsInvariantSet` by saturation under `E`. -/
@[simp, grind =]
theorem isInvariantSet_iff {Y : Type*} {E : Setoid Y} {A : Set Y} :
    E.IsInvariantSet A ↔ ∀ ⦃x y : Y⦄, E x y → x ∈ A → y ∈ A := Iff.rfl

/-- Complements of `E`-invariant sets are `E`-invariant. -/
theorem IsInvariantSet.compl {Y : Type*} {E : Setoid Y} {A : Set Y} (h : E.IsInvariantSet A) :
    E.IsInvariantSet Aᶜ :=
  fun _ _ hxy hx hy ↦ hx (h (E.symm hxy) hy)

/-- A setoid `E` on `(X, μ)` is `μ`-ergodic if every measurable `E`-invariant set is null or
conull. -/
def IsErgodic (E : Setoid X) (μ : Measure X) : Prop :=
  ∀ ⦃A : Set X⦄, MeasurableSet A → E.IsInvariantSet A → μ A = 0 ∨ μ Aᶜ = 0

/-- Unfolding characterization of `Setoid.IsErgodic`. -/
theorem isErgodic_def (E : Setoid X) (μ : Measure X) :
    E.IsErgodic μ ↔ ∀ ⦃A : Set X⦄, MeasurableSet A → E.IsInvariantSet A → μ A = 0 ∨ μ Aᶜ = 0 :=
  Iff.rfl

end InvarianceAndErgodicity

section BoolWitnesses

/-- Positive witness on `Bool`: `{true}` is `⊥`-invariant. -/
theorem isInvariantSet_singleton_bot_bool :
    (⊥ : Setoid Bool).IsInvariantSet ({true} : Set Bool) :=
  fun _ _ hxy hx ↦ hxy ▸ hx

/-- Negative witness on `Bool`: `{true}` is not `⊤`-invariant since `⊤ true false` holds. -/
theorem not_isInvariantSet_singleton_top_bool :
    ¬ (⊤ : Setoid Bool).IsInvariantSet ({true} : Set Bool) := fun h ↦ by
  have hfalse : false ∈ ({true} : Set Bool) := h trivial rfl
  exact Bool.false_ne_true hfalse

/-- Positive witness on `Bool`: `⊤` preserves `Measure.dirac false + Measure.dirac true`. -/
theorem isMeasurePreserving_top_bool :
    (⊤ : Setoid Bool).IsMeasurePreserving (Measure.dirac false + Measure.dirac true) := by
  intro θ C _ hsub
  have hsing : ∀ b : Bool, (Measure.dirac false + Measure.dirac true) {b} = 1 := fun b ↦ by
    rw [add_apply, Measure.dirac_apply' _ (measurableSet_singleton b),
      Measure.dirac_apply' _ (measurableSet_singleton b)]
    cases b <;> simp
  by_cases hf : false ∈ C <;> by_cases ht : true ∈ C
  · have hCU : C = univ := eq_univ_of_forall fun b ↦ by cases b <;> assumption
    subst hCU
    have hne : θ false ≠ θ true := fun heq ↦
      Bool.false_ne_true (θ.toPartialEquiv.injOn (hsub (mem_univ _)) (hsub (mem_univ _)) heq)
    have himg : θ.toPartialEquiv '' (univ : Set Bool) = univ := by
      ext b
      simp only [PartialBorelEquiv.coe_toPartialEquiv, image_univ, mem_range, mem_univ, iff_true]
      cases hb : θ false <;> cases ht' : θ true <;> cases b
      · exact ⟨false, hb⟩
      · exact absurd (hb.trans ht'.symm) hne
      · exact ⟨false, hb⟩
      · exact ⟨true, ht'⟩
      · exact ⟨true, ht'⟩
      · exact ⟨false, hb⟩
      · exact absurd (hb.trans ht'.symm) hne
      · exact ⟨false, hb⟩
    rw [himg]
  · have hCF : C = {false} := by ext b; cases b <;> simp [hf, ht]
    subst hCF; rw [image_singleton, hsing, hsing]
  · have hCT : C = {true} := by ext b; cases b <;> simp [hf, ht]
    subst hCT; rw [image_singleton, hsing, hsing]
  · have hCE : C = ∅ := by ext b; cases b <;> simp [hf, ht]
    subst hCE; simp

/-- Negative witness on `Bool`: `⊤` does not preserve `Measure.dirac true`. -/
theorem not_isMeasurePreserving_top_dirac_bool :
    ¬ (⊤ : Setoid Bool).IsMeasurePreserving (Measure.dirac true) := by
  intro h
  let g : Bool ≃ᵐ Bool := MeasurableEquiv.ofInvolutive (!·) (fun b ↦ by cases b <;> rfl)
    (measurable_of_countable _)
  let θ : PartialBorelEquiv (⊤ : Setoid Bool) := toPartialBorelEquiv ⟨g, fun _ ↦ trivial⟩
  have hmeas := h θ (measurableSet_singleton true) (subset_univ _)
  have himg : θ.toPartialEquiv '' ({true} : Set Bool) = {false} := by
    rw [image_singleton, PartialBorelEquiv.coe_toPartialEquiv, toPartialBorelEquiv_apply]
    rfl
  rw [himg, Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton true)] at hmeas
  simp at hmeas

/-- Positive witness on `Bool`: `⊤` is ergodic for `Measure.dirac false + Measure.dirac true`. -/
theorem isErgodic_top_bool :
    (⊤ : Setoid Bool).IsErgodic (Measure.dirac false + Measure.dirac true) := by
  intro A _ hinv
  by_cases hne : A.Nonempty
  · obtain ⟨x, hx⟩ := hne
    right
    have huniv : A = univ := eq_univ_of_forall fun _ ↦ hinv trivial hx
    simp [huniv]
  · left
    simp [not_nonempty_iff_eq_empty.1 hne]

/-- Negative witness on `Bool`: `⊥` is not ergodic for
`Measure.dirac false + Measure.dirac true`. -/
theorem not_isErgodic_bot_bool :
    ¬ (⊥ : Setoid Bool).IsErgodic (Measure.dirac false + Measure.dirac true) := by
  intro h
  have hinv : (⊥ : Setoid Bool).IsInvariantSet ({true} : Set Bool) := fun _ _ hxy hx ↦ hxy ▸ hx
  rcases h (measurableSet_singleton true) hinv with h₀ | h₁
  · rw [add_apply, Measure.dirac_apply' _ (measurableSet_singleton true),
      Measure.dirac_apply' _ (measurableSet_singleton true)] at h₀
    simp at h₀
  · have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [hcompl, add_apply, Measure.dirac_apply' _ (measurableSet_singleton false),
      Measure.dirac_apply' _ (measurableSet_singleton false)] at h₁
    simp at h₁

end BoolWitnesses

section CountableGroupAction

variable {G X : Type*} [Group G] [Countable G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X]

/-- The orbit equivalence relation of a measurable countable group action is countably measurably
generated. -/
instance instIsCountablyMeasurablyGeneratedOrbitRel :
    (MulAction.orbitRel G X).IsCountablyMeasurablyGenerated where
  exists_measurable_generators := by
    obtain ⟨γ, hγ⟩ := exists_surjective_nat G
    refine ⟨fun k x ↦ γ k • x, fun k ↦ measurable_const_smul (γ k), fun x y ↦ ?_⟩
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ let ⟨k, hk⟩ := hγ g⁻¹; ⟨k, by dsimp only; rw [hk, ← hg, inv_smul_smul]⟩,
      fun ⟨k, hk⟩ ↦ ⟨(γ k)⁻¹, by dsimp only at hk; rw [hk, inv_smul_smul]⟩⟩

/-- The orbit equivalence relation of a measurable countable group action on a space with
measurable diagonal is countable Borel. -/
instance instIsCountableBorelOrbitRel [MeasurableEq X] :
    (MulAction.orbitRel G X).IsCountableBorel :=
  IsCountablyMeasurablyGenerated.isCountableBorel

/-- If a countable group `G` acts measurably on a space `X` with measurable diagonal preserving `μ`,
then `MulAction.orbitRel G X` is `μ`-preserving. -/
theorem isMeasurePreserving_orbitRel [MeasurableEq X] (μ : Measure X)
    [SMulInvariantMeasure G X μ] :
    (MulAction.orbitRel G X).IsMeasurePreserving μ := by
  classical
  intro θ C hC hsub
  obtain ⟨γ, hγ⟩ := exists_surjective_nat G
  let inc : C → θ.source := fun x ↦ ⟨x.val, hsub x.property⟩
  have hinc : Measurable inc := Measurable.subtype_mk measurable_subtypeVal
  let fC : C → X := fun x ↦ θ (inc x)
  have hfC : Measurable fC := θ.measurable_toFun.comp hinc
  let D : ℕ → Set C := fun k ↦
    {x : C | fC x = γ k • x.val} \ ⋃ j : Fin k, {x : C | fC x = γ j.val • x.val}
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦
    (measurableSet_eq_fun hfC ((measurable_const_smul (γ k)).comp measurable_subtypeVal)).diff
      (MeasurableSet.iUnion fun j : Fin k ↦
        measurableSet_eq_fun hfC ((measurable_const_smul (γ j.val)).comp measurable_subtypeVal))
  let Cseq : ℕ → Set X := fun k ↦ Subtype.val '' D k
  have hCseq_meas : ∀ k, MeasurableSet (Cseq k) := fun k ↦
    (MeasurableEmbedding.subtypeVal hC).measurableSet_image.2 (hD_meas k)
  have hCseq_sub : ∀ k, Cseq k ⊆ C := fun k ↦ by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hCseq_disj : Pairwise (Disjoint on Cseq) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
    obtain rfl : x = y := Subtype.ext hxy.symm
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hyj.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, hxi.1⟩)
    · exact hxi.2 (mem_iUnion.2 ⟨⟨j, hgt⟩, hyj.1⟩)
  have hCseq_union : ⋃ k, Cseq k = C := by
    refine Subset.antisymm (iUnion_subset hCseq_sub) fun x hx ↦ ?_
    have hrel := θ.rel_toFun x (hsub hx)
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
    obtain ⟨g, hg⟩ := hrel
    obtain ⟨m, hm⟩ := hγ g⁻¹
    have hθx : θ x = g⁻¹ • x :=
      (inv_smul_smul g (θ x)).symm.trans (congrArg (g⁻¹ • ·) hg)
    have hex : ∃ k : ℕ, θ x = γ k • x := ⟨m, by rw [hm, hθx]⟩
    refine mem_iUnion.2 ⟨Nat.find hex, ⟨x, hx⟩, ⟨Nat.find_spec hex, ?_⟩, rfl⟩
    intro hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact Nat.find_min hex j.isLt hj
  have himg_eq : ∀ k, θ.toPartialEquiv '' Cseq k = (fun x ↦ (γ k)⁻¹ • x) ⁻¹' Cseq k := fun k ↦ by
    ext y; constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      have hθ : θ z.val = γ k • z.val := hz.1
      rw [PartialBorelEquiv.coe_toPartialEquiv, hθ, mem_preimage, inv_smul_smul]
      exact ⟨z, hz, rfl⟩
    · intro hy
      refine ⟨(γ k)⁻¹ • y, hy, ?_⟩
      obtain ⟨z, hz, hzy⟩ := hy
      have hzy' : z.val = (γ k)⁻¹ • y := hzy
      have hθ : θ z.val = γ k • z.val := hz.1
      rw [PartialBorelEquiv.coe_toPartialEquiv, ← hzy', hθ, hzy', smul_inv_smul]
  have himg_disj : Pairwise (Disjoint on fun k ↦ θ.toPartialEquiv '' Cseq k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
    obtain rfl : x = y := θ.toPartialEquiv.injOn (hsub (hCseq_sub i hxi))
      (hsub (hCseq_sub j hyj)) hxy.symm
    exact Set.disjoint_left.1 (hCseq_disj hij) hxi hyj
  have himg_meas : ∀ k, MeasurableSet (θ.toPartialEquiv '' Cseq k) := fun k ↦
    θ.measurableSet_image_of_subset_source (hCseq_meas k) ((hCseq_sub k).trans hsub)
  calc
    μ (θ.toPartialEquiv '' C) = μ (⋃ k, θ.toPartialEquiv '' Cseq k) := by
      rw [← image_iUnion, hCseq_union]
    _ = ∑' k, μ (θ.toPartialEquiv '' Cseq k) := measure_iUnion himg_disj himg_meas
    _ = ∑' k, μ (Cseq k) := by
      congr 1; ext k; rw [himg_eq k, measure_preimage_smul]
    _ = μ (⋃ k, Cseq k) := (measure_iUnion hCseq_disj hCseq_meas).symm
    _ = μ C := by rw [hCseq_union]

/-- For a measurable countable group action preserving `μ`, `(MulAction.orbitRel G X).IsErgodic μ`
is equivalent to `ErgodicSMul G X μ`. -/
theorem isErgodic_orbitRel_iff (μ : Measure X) [SMulInvariantMeasure G X μ] :
    (MulAction.orbitRel G X).IsErgodic μ ↔ ErgodicSMul G X μ := by
  rw [TauCeti.MeasureTheory.ergodicSMul_iff_forall_smul_invariant]
  have hinv_iff : ∀ t : Set X,
      (MulAction.orbitRel G X).IsInvariantSet t ↔ ∀ g : G, (fun x ↦ g • x) ⁻¹' t = t := by
    intro t; constructor
    · intro hinv g; ext x
      refine ⟨fun hx ↦ hinv ?_ hx, fun hx ↦ hinv ?_ hx⟩
      · rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; exact ⟨g, rfl⟩
      · rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; exact ⟨g⁻¹, by simp⟩
    · intro hinv x y hxy hx
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
      obtain ⟨g, rfl⟩ := hxy
      have hmem : g • y ∈ (fun z ↦ g⁻¹ • z) ⁻¹' t := (Set.ext_iff.1 (hinv g⁻¹) (g • y)).2 hx
      simpa using hmem
  have hae_iff : ∀ t : Set X, Filter.EventuallyEmptyOrUniv t (ae μ) ↔ μ t = 0 ∨ μ tᶜ = 0 := by
    intro t; rw [Filter.eventuallyEmptyOrUniv_iff']; simp
  exact ⟨fun herg t ht hsmul ↦ (hae_iff t).2 (herg ht ((hinv_iff t).2 hsmul)),
    fun herg t ht hinv ↦ (hae_iff t).1 (herg t ht ((hinv_iff t).1 hinv))⟩

end CountableGroupAction

/-! ### Measurable orbit equivalence -/

/-- A measurable orbit equivalence from `E` on `X` to `F` on `Y`: a measurable isomorphism
`X ≃ᵐ Y` carrying `E`-classes bijectively onto `F`-classes. -/
structure MeasurableOrbitEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : Setoid X) (F : Setoid Y) extends X ≃ᵐ Y where
  /-- Two elements of `X` are `E`-related iff their images are `F`-related. -/
  rel_iff' : ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (toMeasurableEquiv x₁) (toMeasurableEquiv x₂)

namespace MeasurableOrbitEquiv

section Basic

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {E : Setoid X} {F : Setoid Y} {G : Setoid Z}

/-- Underlying map of a `MeasurableOrbitEquiv`. -/
@[coe]
def toFun' (Φ : MeasurableOrbitEquiv E F) : X → Y := Φ.toMeasurableEquiv

/-- Coercion of `MeasurableOrbitEquiv E F` to `X → Y`. -/
instance instCoeFun : CoeFun (MeasurableOrbitEquiv E F) fun _ ↦ X → Y := ⟨toFun'⟩

/-- Coercing `Φ.toMeasurableEquiv` to a function agrees with coercing `Φ`. -/
@[simp]
theorem coe_toMeasurableEquiv (Φ : MeasurableOrbitEquiv E F) :
    (Φ.toMeasurableEquiv : X → Y) = Φ := by rfl

/-- Injectivity of `toMeasurableEquiv`. -/
theorem toMeasurableEquiv_injective :
    Injective (toMeasurableEquiv : MeasurableOrbitEquiv E F → (X ≃ᵐ Y))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Extensionality for `MeasurableOrbitEquiv`. -/
@[ext]
theorem ext {Φ₁ Φ₂ : MeasurableOrbitEquiv E F} (h : ∀ x, Φ₁ x = Φ₂ x) : Φ₁ = Φ₂ :=
  toMeasurableEquiv_injective (MeasurableEquiv.ext (funext h))

/-- Images under `Φ : MeasurableOrbitEquiv E F` are `F`-related if and only if the inputs are
`E`-related. -/
@[simp, grind =]
theorem rel_iff (Φ : MeasurableOrbitEquiv E F) {x₁ x₂ : X} : F (Φ x₁) (Φ x₂) ↔ E x₁ x₂ :=
  (Φ.rel_iff' x₁ x₂).symm

/-- Identity measurable orbit equivalence. -/
protected def refl (E : Setoid X) : MeasurableOrbitEquiv E E where
  toMeasurableEquiv := MeasurableEquiv.refl X
  rel_iff' _ _ := Iff.rfl

/-- `MeasurableOrbitEquiv.refl E` acts as the identity function. -/
@[simp, grind =]
theorem refl_apply (E : Setoid X) (x : X) : MeasurableOrbitEquiv.refl E x = x := by rfl

/-- Inverse measurable orbit equivalence. -/
@[symm]
protected def symm (Φ : MeasurableOrbitEquiv E F) : MeasurableOrbitEquiv F E where
  toMeasurableEquiv := Φ.toMeasurableEquiv.symm
  rel_iff' y₁ y₂ := by
    simpa using (Φ.rel_iff' (Φ.toMeasurableEquiv.symm y₁) (Φ.toMeasurableEquiv.symm y₂)).symm

/-- The underlying `MeasurableEquiv` of `Φ.symm` equals `Φ.toMeasurableEquiv.symm`. -/
@[simp]
theorem symm_toMeasurableEquiv (Φ : MeasurableOrbitEquiv E F) :
    Φ.symm.toMeasurableEquiv = Φ.toMeasurableEquiv.symm := by rfl

/-- Coercing `Φ.toMeasurableEquiv.symm` to a function agrees with coercing `Φ.symm`. -/
@[simp]
theorem coe_toMeasurableEquiv_symm (Φ : MeasurableOrbitEquiv E F) :
    (Φ.toMeasurableEquiv.symm : Y → X) = Φ.symm := by rfl

/-- Inversion on `MeasurableOrbitEquiv` is involutive. -/
@[simp, grind =]
theorem symm_symm (Φ : MeasurableOrbitEquiv E F) : Φ.symm.symm = Φ := by rfl

/-- Left inverse cancellation `Φ.symm (Φ x) = x`. -/
@[simp, grind =]
theorem symm_apply_apply (Φ : MeasurableOrbitEquiv E F) (x : X) : Φ.symm (Φ x) = x :=
  Φ.toMeasurableEquiv.symm_apply_apply x

/-- Right inverse cancellation `Φ (Φ.symm y) = y`. -/
@[simp, grind =]
theorem apply_symm_apply (Φ : MeasurableOrbitEquiv E F) (y : Y) : Φ (Φ.symm y) = y :=
  Φ.toMeasurableEquiv.apply_symm_apply y

/-- Composition of measurable orbit equivalences. -/
@[trans]
protected def trans (Φ₁ : MeasurableOrbitEquiv E F) (Φ₂ : MeasurableOrbitEquiv F G) :
    MeasurableOrbitEquiv E G where
  toMeasurableEquiv := Φ₁.toMeasurableEquiv.trans Φ₂.toMeasurableEquiv
  rel_iff' x₁ x₂ := (Φ₁.rel_iff' x₁ x₂).trans (Φ₂.rel_iff' (Φ₁ x₁) (Φ₁ x₂))

/-- Pointwise evaluation of the composition `Φ₁.trans Φ₂`. -/
@[simp, grind =]
theorem trans_apply (Φ₁ : MeasurableOrbitEquiv E F) (Φ₂ : MeasurableOrbitEquiv F G) (x : X) :
    Φ₁.trans Φ₂ x = Φ₂ (Φ₁ x) := by rfl

/-- Conjugation of `PartialBorelEquiv E` along a measurable orbit equivalence `Φ`. -/
def mapPartialBorelEquiv (Φ : MeasurableOrbitEquiv E F) (θ : PartialBorelEquiv E) :
    PartialBorelEquiv F where
  toPartialEquiv :=
    { toFun := fun y ↦ Φ (θ (Φ.symm y))
      invFun := fun y ↦ Φ (θ.symm (Φ.symm y))
      source := Φ.symm ⁻¹' θ.source
      target := Φ.symm ⁻¹' θ.target
      map_source' := fun _ hy ↦ by simpa using θ.map_source hy
      map_target' := fun _ hy ↦ by simpa using θ.map_target hy
      left_inv' := fun _ hy ↦ by simp [θ.left_inv hy]
      right_inv' := fun _ hy ↦ by simp [θ.right_inv hy] }
  measurableSet_source := θ.measurableSet_source.preimage Φ.toMeasurableEquiv.symm.measurable
  measurableSet_target := θ.measurableSet_target.preimage Φ.toMeasurableEquiv.symm.measurable
  measurable_toFun := by
    let g : (Φ.symm ⁻¹' θ.source : Set Y) → θ.source := fun y ↦ ⟨Φ.symm y.val, y.property⟩
    have hg : Measurable g := Measurable.subtype_mk
      (Φ.toMeasurableEquiv.symm.measurable.comp measurable_subtypeVal)
    exact Φ.toMeasurableEquiv.measurable.comp (θ.measurable_toFun.comp hg)
  measurable_invFun := by
    let g : (Φ.symm ⁻¹' θ.target : Set Y) → θ.target := fun y ↦ ⟨Φ.symm y.val, y.property⟩
    have hg : Measurable g := Measurable.subtype_mk
      (Φ.toMeasurableEquiv.symm.measurable.comp measurable_subtypeVal)
    exact Φ.toMeasurableEquiv.measurable.comp (θ.measurable_invFun.comp hg)
  rel_toFun y hy := by
    simpa using (Φ.rel_iff' (Φ.symm y) (θ (Φ.symm y))).1 (θ.rel_toFun (Φ.symm y) hy)

/-- Bijection `[[E]] ≃ [[F]]` between full pseudogroups induced by conjugation along `Φ`. -/
def partialBorelEquivCongr (Φ : MeasurableOrbitEquiv E F) :
    PartialBorelEquiv E ≃ PartialBorelEquiv F where
  toFun := Φ.mapPartialBorelEquiv
  invFun := Φ.symm.mapPartialBorelEquiv
  left_inv θ := by
    apply PartialBorelEquiv.ext
    · intro x; change Φ.symm (Φ (θ (Φ.symm (Φ x)))) = θ x; simp
    · intro x; change Φ.symm (Φ (θ.symm (Φ.symm (Φ x)))) = θ.symm x; simp
    · ext z; change Φ.symm (Φ z) ∈ θ.source ↔ z ∈ θ.source; simp
  right_inv θ := by
    apply PartialBorelEquiv.ext
    · intro y; change Φ (Φ.symm (θ (Φ (Φ.symm y)))) = θ y; simp
    · intro y; change Φ (Φ.symm (θ.symm (Φ (Φ.symm y)))) = θ.symm y; simp
    · ext z; change Φ (Φ.symm z) ∈ θ.source ↔ z ∈ θ.source; simp

/-- Domain of `Φ.partialBorelEquivCongr θ`. -/
@[simp, grind =]
theorem source_partialBorelEquivCongr (Φ : MeasurableOrbitEquiv E F) (θ : PartialBorelEquiv E) :
    (Φ.partialBorelEquivCongr θ).source = Φ.symm ⁻¹' θ.source := by rfl

/-- Codomain of `Φ.partialBorelEquivCongr θ`. -/
@[simp, grind =]
theorem target_partialBorelEquivCongr (Φ : MeasurableOrbitEquiv E F) (θ : PartialBorelEquiv E) :
    (Φ.partialBorelEquivCongr θ).target = Φ.symm ⁻¹' θ.target := by rfl

/-- Pointwise evaluation of `Φ.partialBorelEquivCongr θ`. -/
@[simp, grind =]
theorem partialBorelEquivCongr_apply (Φ : MeasurableOrbitEquiv E F) (θ : PartialBorelEquiv E)
    (y : Y) : Φ.partialBorelEquivCongr θ y = Φ (θ (Φ.symm y)) := by rfl

/-- The inverse of `Φ.partialBorelEquivCongr` equals `Φ.symm.partialBorelEquivCongr`. -/
@[simp]
theorem symm_partialBorelEquivCongr (Φ : MeasurableOrbitEquiv E F) :
    Φ.partialBorelEquivCongr.symm = Φ.symm.partialBorelEquivCongr := by rfl

/-- Group isomorphism `[E] ≃* [F]` between Borel full groups induced by conjugation along `Φ`. -/
def borelFullGroupCongr (Φ : MeasurableOrbitEquiv E F) :
    borelFullGroup E ≃* borelFullGroup F where
  toFun g :=
    ⟨Φ.toMeasurableEquiv.symm.trans (g.val.trans Φ.toMeasurableEquiv), fun y ↦ by
      simpa using (Φ.rel_iff' (Φ.symm y) (g.val (Φ.symm y))).1 (g.property (Φ.symm y))⟩
  invFun h :=
    ⟨Φ.toMeasurableEquiv.trans (h.val.trans Φ.toMeasurableEquiv.symm), fun x ↦ by
      have hx : F (Φ x) (Φ (Φ.symm (h.val (Φ x)))) := by simpa using h.property (Φ x)
      simpa using (Φ.rel_iff' x (Φ.symm (h.val (Φ x)))).2 hx⟩
  left_inv g := by ext x; simp
  right_inv h := by ext y; simp
  map_mul' g₁ g₂ := by ext y; simp

/-- Pointwise evaluation of `Φ.borelFullGroupCongr g`. -/
@[simp, grind =]
theorem borelFullGroupCongr_apply (Φ : MeasurableOrbitEquiv E F) (g : borelFullGroup E) (y : Y) :
    (Φ.borelFullGroupCongr g : Y ≃ᵐ Y) y = Φ (g.val (Φ.symm y)) := by rfl

/-- The inverse of `Φ.borelFullGroupCongr` equals `Φ.symm.borelFullGroupCongr`. -/
@[simp]
theorem symm_borelFullGroupCongr (Φ : MeasurableOrbitEquiv E F) :
    Φ.borelFullGroupCongr.symm = Φ.symm.borelFullGroupCongr := by rfl

private lemma map_symm_map_measure (Φ : MeasurableOrbitEquiv E F) (μ : Measure X) :
    (μ.map Φ.toMeasurableEquiv).map Φ.toMeasurableEquiv.symm = μ := by
  rw [Measure.map_map Φ.toMeasurableEquiv.symm.measurable Φ.toMeasurableEquiv.measurable,
    Φ.toMeasurableEquiv.symm_comp_self, Measure.map_id]

/-- Forward transfer of `Setoid.IsMeasurePreserving` along `Φ`. -/
theorem map_isMeasurePreserving (Φ : MeasurableOrbitEquiv E F) {μ : Measure X}
    (h : E.IsMeasurePreserving μ) : F.IsMeasurePreserving (μ.map Φ.toMeasurableEquiv) := by
  intro θ D hD hsub
  have hθD : MeasurableSet (θ.toPartialEquiv '' D) :=
    θ.measurableSet_image_of_subset_source hD hsub
  rw [Measure.map_apply Φ.toMeasurableEquiv.measurable hθD,
    Measure.map_apply Φ.toMeasurableEquiv.measurable hD]
  let θ₀ : PartialBorelEquiv E := Φ.symm.partialBorelEquivCongr θ
  have hpre : Φ.toMeasurableEquiv ⁻¹' (θ.toPartialEquiv '' D) =
      θ₀.toPartialEquiv '' (Φ.toMeasurableEquiv ⁻¹' D) := by
    ext x; constructor
    · rintro ⟨y, hyD, hyx⟩
      refine ⟨Φ.symm y, by simpa using hyD, ?_⟩
      have hyx' : θ y = Φ x := hyx
      simp [θ₀, hyx']
    · rintro ⟨z, hzD, rfl⟩
      exact ⟨Φ z, hzD, by simp [θ₀]⟩
  rw [hpre]
  exact h θ₀ (hD.preimage Φ.toMeasurableEquiv.measurable) fun x hx ↦ by
    simpa [θ₀] using hsub hx

/-- `Φ` intertwines `μ`-preservation of `E` with `(μ.map Φ.toMeasurableEquiv)`-preservation of
`F`. -/
theorem isMeasurePreserving_iff (Φ : MeasurableOrbitEquiv E F) (μ : Measure X) :
    E.IsMeasurePreserving μ ↔ F.IsMeasurePreserving (μ.map Φ.toMeasurableEquiv) := by
  refine ⟨Φ.map_isMeasurePreserving, fun hF ↦ ?_⟩
  have hmap := Φ.symm.map_isMeasurePreserving hF
  rwa [symm_toMeasurableEquiv, Φ.map_symm_map_measure μ] at hmap

/-- Forward transfer of `Setoid.IsErgodic` along `Φ`. -/
theorem map_isErgodic (Φ : MeasurableOrbitEquiv E F) {μ : Measure X} (h : E.IsErgodic μ) :
    F.IsErgodic (μ.map Φ.toMeasurableEquiv) := by
  intro B hB hB_inv
  rw [Measure.map_apply Φ.toMeasurableEquiv.measurable hB,
    Measure.map_apply Φ.toMeasurableEquiv.measurable hB.compl]
  exact h (hB.preimage Φ.toMeasurableEquiv.measurable)
    fun x₁ x₂ hrel hx₁ ↦ hB_inv ((Φ.rel_iff' x₁ x₂).1 hrel) hx₁

/-- `Φ` intertwines `μ`-ergodicity of `E` with `(μ.map Φ.toMeasurableEquiv)`-ergodicity of `F`. -/
theorem isErgodic_iff (Φ : MeasurableOrbitEquiv E F) (μ : Measure X) :
    E.IsErgodic μ ↔ F.IsErgodic (μ.map Φ.toMeasurableEquiv) := by
  refine ⟨Φ.map_isErgodic, fun hF ↦ ?_⟩
  have hmap := Φ.symm.map_isErgodic hF
  rwa [symm_toMeasurableEquiv, Φ.map_symm_map_measure μ] at hmap

private lemma map_isCountableBorel (Φ : MeasurableOrbitEquiv E F) (hE : E.IsCountableBorel) :
    F.IsCountableBorel where
  measurableSet_graph := by
    have hpre : {p : Y × Y | F p.1 p.2} =
        Prod.map Φ.symm Φ.symm ⁻¹' {p : X × X | E p.1 p.2} := by
      ext ⟨y₁, y₂⟩; exact Φ.symm.rel_iff' y₁ y₂
    rw [hpre]
    exact hE.measurableSet_graph.preimage
      (Φ.toMeasurableEquiv.symm.measurable.prodMap Φ.toMeasurableEquiv.symm.measurable)
  countable_equivClass y := by
    refine ((hE.countable_equivClass (Φ.symm y)).image (fun x ↦ Φ x)).mono ?_
    intro y' hy'
    exact ⟨Φ.symm y', (Φ.symm.rel_iff' y y').1 hy', Φ.apply_symm_apply y'⟩

/-- Transfer of `Setoid.IsCountableBorel` across a measurable orbit equivalence. -/
theorem isCountableBorel_iff (Φ : MeasurableOrbitEquiv E F) :
    E.IsCountableBorel ↔ F.IsCountableBorel :=
  ⟨Φ.map_isCountableBorel, Φ.symm.map_isCountableBorel⟩

private lemma map_isCountablyMeasurablyGenerated (Φ : MeasurableOrbitEquiv E F)
    (hE : E.IsCountablyMeasurablyGenerated) : F.IsCountablyMeasurablyGenerated where
  exists_measurable_generators := by
    obtain ⟨ψ, hψ_meas, hψ_iff⟩ := hE
    refine ⟨fun n y ↦ Φ (ψ n (Φ.symm y)),
      fun n ↦ Φ.toMeasurableEquiv.measurable.comp
        ((hψ_meas n).comp Φ.toMeasurableEquiv.symm.measurable),
      fun y₁ y₂ ↦ ?_⟩
    rw [Φ.symm.rel_iff' y₁ y₂, symm_toMeasurableEquiv, coe_toMeasurableEquiv_symm, hψ_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
    · dsimp only; rw [← hn, Φ.apply_symm_apply]
    · dsimp only at hn; rw [hn, Φ.symm_apply_apply]

/-- Transfer of `Setoid.IsCountablyMeasurablyGenerated` across a measurable orbit equivalence. -/
theorem isCountablyMeasurablyGenerated_iff (Φ : MeasurableOrbitEquiv E F) :
    E.IsCountablyMeasurablyGenerated ↔ F.IsCountablyMeasurablyGenerated :=
  ⟨Φ.map_isCountablyMeasurablyGenerated, Φ.symm.map_isCountablyMeasurablyGenerated⟩

end Basic

end MeasurableOrbitEquiv

end Setoid
