module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Perfect

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Topology.MetricSpace.Perfect

/-!
# Bernstein Sets in Topological and Polish Spaces

This module formalizes Bernstein subsets of topological and Polish spaces together with the ZFC
transfinite construction of a Bernstein subset of `ℝ` of cardinality continuum:
1. Cardinality bounds for open, closed, and uncountable closed subsets in second-countable,
   completely metrizable, and Polish spaces (`Descriptive.card_isOpen_le_continuum`,
   `Descriptive.card_isClosed_le_continuum`,
   `Descriptive.continuum_le_card_of_isClosed_not_countable`,
   `Descriptive.card_eq_continuum_of_isClosed_not_countable`), reusing
   `Perfect.continuum_le_mk` and `TauCeti.mk_le_continuum_of_secondCountableTopology`.
2. Bernstein sets (`Descriptive.IsBernsteinSet`), complementation and homeomorphism symmetries,
   countability of closed and compact subsets contained in or disjoint from a Bernstein set,
   non-`σ`-compactness of uncountable Bernstein sets in Hausdorff spaces, and the Cantor–Bendixson
   perfect-set characterization `Descriptive.isBernsteinSet_iff_perfect` in Polish spaces.
3. Transfinite recursion along `Cardinal.continuum.ord.ToType` constructing
   `Descriptive.bernsteinSetReal : Set ℝ` of cardinality `𝔠` whose complement also has cardinality
   `𝔠`, together with `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Descriptive.card_isOpen_le_continuum`, `Descriptive.card_isClosed_le_continuum`,
  `Descriptive.not_countable_of_perfect_nonempty`,
  `Descriptive.continuum_le_card_of_isClosed_not_countable`,
  `Descriptive.card_eq_continuum_of_isClosed_not_countable`,
  `Descriptive.card_eq_continuum_of_isClosed_not_countable_real`: cardinality bounds for open,
  closed, perfect, and uncountable closed sets.
- `Descriptive.IsBernsteinSet`, `Descriptive.IsBernsteinSet.compl`,
  `Descriptive.isBernsteinSet_compl_iff`, `Descriptive.IsBernsteinSet.preimage_homeomorph`,
  `Descriptive.IsBernsteinSet.image_homeomorph`, `Homeomorph.isBernsteinSet_preimage_iff`,
  `Homeomorph.isBernsteinSet_image_iff`: Bernstein sets and their complement and homeomorphism
  symmetries.
- `Descriptive.IsBernsteinSet.countable_of_isClosed_of_subset`,
  `Descriptive.IsBernsteinSet.countable_of_isClosed_of_disjoint`,
  `Descriptive.IsBernsteinSet.countable_of_isCompact_of_subset`,
  `Descriptive.IsBernsteinSet.countable_of_isCompact_of_disjoint`,
  `Descriptive.IsBernsteinSet.countable_of_isCompact_subtype`,
  `Descriptive.IsBernsteinSet.not_sigmaCompactSpace`,
  `Descriptive.isBernsteinSet_iff_perfect`: countability of closed/compact subsets,
  non-`σ`-compactness, and the Polish perfect-set characterization.
- `Descriptive.UncountableClosedReal`, `Descriptive.bernsteinEnumClosed`,
  `Descriptive.bernsteinStep`, `Descriptive.bernsteinPairs`, `Descriptive.bernsteinSetReal`,
  `Descriptive.isBernsteinSet_bernsteinSetReal`, `Descriptive.card_bernsteinSetReal`,
  `Descriptive.card_compl_bernsteinSetReal`, `Descriptive.not_sigmaCompactSpace_bernsteinSetReal`,
  `Descriptive.exists_nontrivial_isBernsteinSet`,
  `Descriptive.exists_nontrivial_not_isBernsteinSet`: ZFC construction of a real Bernstein set of
  cardinality `𝔠` and `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Descriptive

section CardinalityBounds

open Set Cardinal TopologicalSpace

universe u

/-- In any second-countable topological space `X`, the collection of open subsets of `X` has
cardinality at most the continuum `𝔠 = 2 ^ ℵ₀`. -/
theorem card_isOpen_le_continuum (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    #{U : Set X | IsOpen U} ≤ 𝔠 := by
  let B := countableBasis X
  have hB : IsTopologicalBasis B := isBasis_countableBasis X
  let f : Set B → {U : Set X | IsOpen U} := fun S ↦
    ⟨⋃ b ∈ S, b.val, isOpen_biUnion fun b _ ↦ hB.isOpen b.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨U, hU⟩
    refine ⟨{b : B | b.val ⊆ U}, Subtype.ext ?_⟩
    ext x
    simp only [f, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨b, _, hbU, hxb⟩ ↦ hbU hxb,
      fun hxU ↦ let ⟨b, hbB, hxb, hbU⟩ := hB.exists_subset_of_mem_open hxU hU
        ⟨b, hbB, hbU, hxb⟩⟩
  calc
    #{U : Set X | IsOpen U} ≤ #(Set B) := Cardinal.mk_le_of_surjective hf
    _ = 2 ^ #B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero mk_le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- In any second-countable topological space `X`, the collection of closed subsets of `X` has
cardinality at most the continuum `𝔠 = 2 ^ ℵ₀`. -/
theorem card_isClosed_le_continuum (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    #{F : Set X | IsClosed F} ≤ 𝔠 := by
  let e : {F : Set X | IsClosed F} ≃ {U : Set X | IsOpen U} :=
    { toFun := fun F ↦ ⟨F.valᶜ, F.property.isOpen_compl⟩
      invFun := fun U ↦ ⟨U.valᶜ, isClosed_compl_iff.mpr U.property⟩
      left_inv := fun F ↦ Subtype.ext (compl_compl F.val)
      right_inv := fun U ↦ Subtype.ext (compl_compl U.val) }
  rw [Cardinal.mk_congr e]
  exact card_isOpen_le_continuum X

/-- In any completely metrizable topological space `X`, every nonempty perfect subset `P ⊆ X` is
uncountable. -/
theorem not_countable_of_perfect_nonempty {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {P : Set X} (hP : Perfect P) (hne : P.Nonempty) :
    ¬ P.Countable := fun hcnt ↦
  not_lt_of_ge (hP.continuum_le_mk hne) (hcnt.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)

/-- By the Cantor–Bendixson theorem, every uncountable closed subset `F` of a second-countable
completely metrizable space `X` has cardinality at least `𝔠`. -/
theorem continuum_le_card_of_isClosed_not_countable {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyMetrizableSpace X] {F : Set X} (hF : IsClosed F)
    (hnc : ¬ F.Countable) : 𝔠 ≤ #F := by
  obtain ⟨P, hP, hne, hPF⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hF hnc
  exact (hP.continuum_le_mk hne).trans (Cardinal.mk_le_mk_of_subset hPF)

/-- In a Polish space `X`, every uncountable closed subset `F ⊆ X` has cardinality `𝔠`. -/
theorem card_eq_continuum_of_isClosed_not_countable {X : Type u} [TopologicalSpace X]
    [PolishSpace X] {F : Set X} (hF : IsClosed F) (hnc : ¬ F.Countable) : #F = 𝔠 :=
  le_antisymm (TauCeti.mk_le_continuum_of_secondCountableTopology F)
    (continuum_le_card_of_isClosed_not_countable hF hnc)

/-- Every uncountable closed subset `F ⊆ ℝ` has cardinality `𝔠`. -/
theorem card_eq_continuum_of_isClosed_not_countable_real {F : Set ℝ} (hF : IsClosed F)
    (hnc : ¬ F.Countable) : #F = 𝔠 :=
  card_eq_continuum_of_isClosed_not_countable hF hnc

end CardinalityBounds

section BernsteinSets

open Set TopologicalSpace

universe u v

/-- A subset `B` of a topological space `X` is a **Bernstein set** if both `B` and its complement
`Bᶜ` intersect every uncountable closed subset `F ⊆ X`. -/
def IsBernsteinSet {X : Type u} [TopologicalSpace X] (B : Set X) : Prop :=
  ∀ F : Set X, IsClosed F → ¬ F.Countable → (F ∩ B).Nonempty ∧ (F ∩ Bᶜ).Nonempty

/-- Definitional unfolding of `IsBernsteinSet`. -/
lemma isBernsteinSet_def {X : Type u} [TopologicalSpace X] (B : Set X) :
    IsBernsteinSet B =
      (∀ F : Set X, IsClosed F → ¬ F.Countable → (F ∩ B).Nonempty ∧ (F ∩ Bᶜ).Nonempty) :=
  rfl

/-- Characterization of `IsBernsteinSet`. -/
@[simp, grind =]
theorem isBernsteinSet_iff {X : Type u} [TopologicalSpace X] {B : Set X} :
    IsBernsteinSet B ↔
      ∀ F : Set X, IsClosed F → ¬ F.Countable → (F ∩ B).Nonempty ∧ (F ∩ Bᶜ).Nonempty :=
  Iff.rfl

/-- Every Bernstein set `B ⊆ X` meets every uncountable closed subset `F ⊆ X`. -/
lemma IsBernsteinSet.inter_nonempty {X : Type u} [TopologicalSpace X] {B F : Set X}
    (hB : IsBernsteinSet B) (hF : IsClosed F) (hnc : ¬ F.Countable) : (F ∩ B).Nonempty :=
  (hB F hF hnc).1

/-- The complement `Bᶜ` of a Bernstein set `B ⊆ X` meets every uncountable closed subset
`F ⊆ X`. -/
lemma IsBernsteinSet.inter_compl_nonempty {X : Type u} [TopologicalSpace X] {B F : Set X}
    (hB : IsBernsteinSet B) (hF : IsClosed F) (hnc : ¬ F.Countable) : (F ∩ Bᶜ).Nonempty :=
  (hB F hF hnc).2

/-- Complementation preserves Bernstein sets. -/
theorem IsBernsteinSet.compl {X : Type u} [TopologicalSpace X] {B : Set X}
    (hB : IsBernsteinSet B) : IsBernsteinSet Bᶜ := fun F hF hnc ↦ by
  rw [compl_compl]
  exact (hB F hF hnc).symm

/-- A subset `B ⊆ X` is a Bernstein set if and only if its complement `Bᶜ` is a Bernstein set. -/
@[grind =]
theorem isBernsteinSet_compl_iff {X : Type u} [TopologicalSpace X] {B : Set X} :
    IsBernsteinSet Bᶜ ↔ IsBernsteinSet B :=
  ⟨fun h ↦ compl_compl B ▸ h.compl, IsBernsteinSet.compl⟩

/-- Pulling back a Bernstein set along a homeomorphism yields a Bernstein set. -/
theorem IsBernsteinSet.preimage_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {B : Set Y} (hB : IsBernsteinSet B) :
    IsBernsteinSet (e ⁻¹' B) := by
  intro F hF hnc
  have hFe_closed : IsClosed (e '' F) := (e.isClosed_image).mpr hF
  have hFe_nc : ¬ (e '' F).Countable := fun hc ↦
    hnc ((mapsTo_image e F).countable_of_injOn e.injective.injOn hc)
  obtain ⟨⟨y₁, ⟨x₁, hx₁, rfl⟩, hy₁⟩, ⟨y₂, ⟨x₂, hx₂, rfl⟩, hy₂⟩⟩ := hB (e '' F) hFe_closed hFe_nc
  exact ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩

/-- Pushing forward a Bernstein set along a homeomorphism yields a Bernstein set. -/
theorem IsBernsteinSet.image_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {B : Set X} (hB : IsBernsteinSet B) :
    IsBernsteinSet (e '' B) := by
  rw [e.image_eq_preimage_symm]
  exact hB.preimage_homeomorph e.symm

/-- Preimage under a homeomorphism preserves `IsBernsteinSet` exactly. -/
@[grind =]
theorem _root_.Homeomorph.isBernsteinSet_preimage_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {B : Set Y} :
    IsBernsteinSet (e ⁻¹' B) ↔ IsBernsteinSet B :=
  ⟨fun h ↦ by simpa using h.image_homeomorph e, fun h ↦ h.preimage_homeomorph e⟩

/-- Image under a homeomorphism preserves `IsBernsteinSet` exactly. -/
@[grind =]
theorem _root_.Homeomorph.isBernsteinSet_image_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {B : Set X} :
    IsBernsteinSet (e '' B) ↔ IsBernsteinSet B := by
  rw [e.image_eq_preimage_symm, e.symm.isBernsteinSet_preimage_iff]

/-- Every closed subset `F ⊆ X` contained in a Bernstein set `B ⊆ X` is countable. -/
theorem IsBernsteinSet.countable_of_isClosed_of_subset {X : Type u} [TopologicalSpace X]
    {B F : Set X} (hB : IsBernsteinSet B) (hF : IsClosed F) (hsub : F ⊆ B) : F.Countable := by
  by_contra hnc
  obtain ⟨x, hxF, hxBc⟩ := hB.inter_compl_nonempty hF hnc
  exact hxBc (hsub hxF)

/-- Every closed subset `F ⊆ X` disjoint from a Bernstein set `B ⊆ X` is countable. -/
theorem IsBernsteinSet.countable_of_isClosed_of_disjoint {X : Type u} [TopologicalSpace X]
    {B F : Set X} (hB : IsBernsteinSet B) (hF : IsClosed F) (hdisj : Disjoint F B) :
    F.Countable :=
  hB.compl.countable_of_isClosed_of_subset hF (Set.disjoint_left.mp hdisj)

/-- Every compact subset `K ⊆ X` of a Hausdorff space `X` contained in a Bernstein set `B ⊆ X` is
countable. -/
theorem IsBernsteinSet.countable_of_isCompact_of_subset {X : Type u} [TopologicalSpace X]
    [T2Space X] {B K : Set X} (hB : IsBernsteinSet B) (hK : IsCompact K) (hsub : K ⊆ B) :
    K.Countable :=
  hB.countable_of_isClosed_of_subset hK.isClosed hsub

/-- Every compact subset `K ⊆ X` of a Hausdorff space `X` disjoint from a Bernstein set `B ⊆ X` is
countable. -/
theorem IsBernsteinSet.countable_of_isCompact_of_disjoint {X : Type u} [TopologicalSpace X]
    [T2Space X] {B K : Set X} (hB : IsBernsteinSet B) (hK : IsCompact K) (hdisj : Disjoint K B) :
    K.Countable :=
  hB.countable_of_isClosed_of_disjoint hK.isClosed hdisj

/-- Every compact subset `K ⊆ B` (in the subspace topology) of a Bernstein set `B ⊆ X` in a
Hausdorff space `X` is countable. -/
theorem IsBernsteinSet.countable_of_isCompact_subtype {X : Type u} [TopologicalSpace X]
    [T2Space X] {B : Set X} (hB : IsBernsteinSet B) {K : Set B} (hK : IsCompact K) :
    K.Countable := by
  have himg : ((Subtype.val : B → X) '' K).Countable :=
    hB.countable_of_isCompact_of_subset (hK.image continuous_subtypeVal)
      (Subtype.coe_image_subset B K)
  exact (mapsTo_image Subtype.val K).countable_of_injOn Subtype.val_injective.injOn himg

/-- In any Hausdorff space `X`, any uncountable Bernstein set `B ⊆ X` is not `σ`-compact in the
subspace topology. -/
theorem IsBernsteinSet.not_sigmaCompactSpace {X : Type u} [TopologicalSpace X] [T2Space X]
    {B : Set X} (hB : IsBernsteinSet B) (hnc : ¬ B.Countable) : ¬ SigmaCompactSpace B := by
  intro h
  have huniv_cnt : (univ : Set B).Countable := by
    rw [← iUnion_compactCovering B]
    exact Set.countable_iUnion fun n ↦
      hB.countable_of_isCompact_subtype (isCompact_compactCovering B n)
  exact hnc (Set.countable_coe_iff.mp (Set.countable_univ_iff.mp huniv_cnt))

/-- In any completely metrizable space `X`, every Bernstein set `B ⊆ X` meets every nonempty
perfect subset `P ⊆ X`. -/
theorem IsBernsteinSet.inter_perfect_nonempty {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {B P : Set X} (hB : IsBernsteinSet B) (hP : Perfect P)
    (hne : P.Nonempty) : (P ∩ B).Nonempty :=
  hB.inter_nonempty hP.isClosed (not_countable_of_perfect_nonempty hP hne)

/-- In any completely metrizable space `X`, the complement `Bᶜ` of any Bernstein set `B ⊆ X` meets
every nonempty perfect subset `P ⊆ X`. -/
theorem IsBernsteinSet.inter_compl_perfect_nonempty {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {B P : Set X} (hB : IsBernsteinSet B) (hP : Perfect P)
    (hne : P.Nonempty) : (P ∩ Bᶜ).Nonempty :=
  hB.inter_compl_nonempty hP.isClosed (not_countable_of_perfect_nonempty hP hne)

/-- **Cantor–Bendixson perfect-set characterization of Bernstein sets**: in any Polish space `X`,
a subset `B ⊆ X` is a Bernstein set if and only if both `B` and `Bᶜ` meet every nonempty perfect
subset `P ⊆ X`. -/
theorem isBernsteinSet_iff_perfect {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {B : Set X} :
    IsBernsteinSet B ↔
      ∀ P : Set X, Perfect P → P.Nonempty → (P ∩ B).Nonempty ∧ (P ∩ Bᶜ).Nonempty := by
  refine ⟨fun hB P hP hne ↦ ⟨hB.inter_perfect_nonempty hP hne,
    hB.inter_compl_perfect_nonempty hP hne⟩, fun h F hF hnc ↦ ?_⟩
  obtain ⟨P, hP, hne, hPF⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hF hnc
  obtain ⟨hPB, hPBc⟩ := h P hP hne
  exact ⟨hPB.mono (inter_subset_inter_left B hPF), hPBc.mono (inter_subset_inter_left Bᶜ hPF)⟩

end BernsteinSets

section TransfiniteConstructionReal

open Set Cardinal

private lemma not_countable_univ_real : ¬ (univ : Set ℝ).Countable := by
  intro h
  have hle : #(univ : Set ℝ) ≤ ℵ₀ := h.le_aleph0
  rw [Cardinal.mk_univ, Cardinal.mk_real] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- The empty subset of `ℝ` is not a Bernstein set. -/
theorem not_isBernsteinSet_empty_real : ¬ IsBernsteinSet (∅ : Set ℝ) := by
  intro h
  obtain ⟨_, _, hx⟩ := h.inter_nonempty isClosed_univ not_countable_univ_real
  exact hx

/-- The whole space `ℝ` is not a Bernstein set in `ℝ`. -/
theorem not_isBernsteinSet_univ_real : ¬ IsBernsteinSet (univ : Set ℝ) := by
  rw [← isBernsteinSet_compl_iff, compl_univ]
  exact not_isBernsteinSet_empty_real

/-- The type of uncountable closed subsets of `ℝ`. -/
def UncountableClosedReal : Type :=
  {F : Set ℝ // IsClosed F ∧ ¬ F.Countable}

/-- Definitional unfolding of `UncountableClosedReal`. -/
lemma uncountableClosedReal_def :
    UncountableClosedReal = {F : Set ℝ // IsClosed F ∧ ¬ F.Countable} :=
  rfl

/-- Underlying subset of `ℝ` of an element of `UncountableClosedReal`. -/
def UncountableClosedReal.carrier (F : UncountableClosedReal) : Set ℝ :=
  F.val

/-- Definitional unfolding of `UncountableClosedReal.carrier`. -/
lemma UncountableClosedReal.carrier_def (F : UncountableClosedReal) : F.carrier = F.val :=
  rfl

@[simp, grind =]
lemma UncountableClosedReal.carrier_mk (F : Set ℝ) (h : IsClosed F ∧ ¬ F.Countable) :
    UncountableClosedReal.carrier ⟨F, h⟩ = F :=
  rfl

/-- Every element of `UncountableClosedReal` has a closed underlying set. -/
lemma UncountableClosedReal.isClosed (F : UncountableClosedReal) : IsClosed F.carrier :=
  F.property.1

/-- Every element of `UncountableClosedReal` has an uncountable underlying set. -/
lemma UncountableClosedReal.not_countable (F : UncountableClosedReal) : ¬ F.carrier.Countable :=
  F.property.2

/-- Extensionality for `UncountableClosedReal` via underlying sets. -/
@[ext]
lemma UncountableClosedReal.ext {F₁ F₂ : UncountableClosedReal} (h : F₁.carrier = F₂.carrier) :
    F₁ = F₂ :=
  Subtype.ext h

/-- `UncountableClosedReal` is nonempty, witnessed by `Set.univ`. -/
instance instNonemptyUncountableClosedReal : Nonempty UncountableClosedReal :=
  ⟨⟨univ, isClosed_univ, not_countable_univ_real⟩⟩

/-- Every initial segment `{β // β < α}` of `Cardinal.continuum.ord.ToType` has cardinality
strictly less than `𝔠`. -/
lemma card_Iio_continuum_ord_toType_lt (α : Cardinal.continuum.{0}.ord.ToType) :
    #{β : Cardinal.continuum.{0}.ord.ToType // β < α} < 𝔠 :=
  (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
    (Cardinal.mk_ord_toType _)

/-- Existence of a surjective enumeration of `UncountableClosedReal` indexed by
`Cardinal.continuum.{0}.ord.ToType`. -/
lemma exists_surjective_uncountableClosedReal :
    ∃ enum : Cardinal.continuum.{0}.ord.ToType → UncountableClosedReal,
      Function.Surjective enum := by
  let g : UncountableClosedReal → {F : Set ℝ | IsClosed F} := fun F ↦ ⟨F.carrier, F.isClosed⟩
  have hg_inj : Function.Injective g :=
    fun _ _ h ↦ UncountableClosedReal.ext (congrArg (fun s : {F : Set ℝ | IsClosed F} ↦ s.val) h)
  have hle : #UncountableClosedReal ≤ #Cardinal.continuum.{0}.ord.ToType := by
    rw [Cardinal.mk_ord_toType 𝔠]
    exact (Cardinal.mk_le_of_injective hg_inj).trans (card_isClosed_le_continuum ℝ)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

/-- Surjective enumeration of all uncountable closed subsets of `ℝ` indexed by
`Cardinal.continuum.{0}.ord.ToType`. -/
noncomputable def bernsteinEnumClosed : Cardinal.continuum.{0}.ord.ToType → UncountableClosedReal :=
  exists_surjective_uncountableClosedReal.choose

/-- Definitional unfolding of `bernsteinEnumClosed`. -/
lemma bernsteinEnumClosed_def :
    bernsteinEnumClosed = exists_surjective_uncountableClosedReal.choose :=
  rfl

/-- `bernsteinEnumClosed` surjects onto `UncountableClosedReal`. -/
theorem surjective_bernsteinEnumClosed : Function.Surjective bernsteinEnumClosed :=
  exists_surjective_uncountableClosedReal.choose_spec

/-- At each stage `α < 𝔠`, the `α`-th uncountable closed subset of `ℝ` contains two distinct points
outside all previously selected pairs. -/
lemma bernsteinStep_exists (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) :
    ∃ x ∈ (bernsteinEnumClosed α).carrier \
        (range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦
          (prev β.val β.property).1) ∪
          range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦
            (prev β.val β.property).2)),
      ∃ y ∈ (bernsteinEnumClosed α).carrier \
        (range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦
          (prev β.val β.property).1) ∪
          range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦
            (prev β.val β.property).2)),
      x ≠ y := by
  let F := (bernsteinEnumClosed α).carrier
  have hF : #F = 𝔠 :=
    card_eq_continuum_of_isClosed_not_countable_real
      (bernsteinEnumClosed α).isClosed (bernsteinEnumClosed α).not_countable
  let ι := {β : Cardinal.continuum.{0}.ord.ToType // β < α}
  have hι : #ι < 𝔠 := card_Iio_continuum_ord_toType_lt α
  let u : ι → ℝ := fun β ↦ (prev β.val β.property).1
  let v : ι → ℝ := fun β ↦ (prev β.val β.property).2
  let U : Set ℝ := range u ∪ range v
  have hU : #U < 𝔠 := by
    calc
      #U ≤ #(range u) + #(range v) := Cardinal.mk_union_le _ _
      _ ≤ #ι + #ι := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hι hι
  have hdiff_inf : (F \ U).Infinite := by
    intro hfin
    have : Finite (F \ U : Set ℝ) := hfin.to_subtype
    have hdiff_lt : #(F \ U : Set ℝ) < 𝔠 :=
      (mk_lt_aleph0 _).trans_le Cardinal.aleph0_le_continuum
    have hF_lt : #F < 𝔠 := by
      calc
        #F = #(F ∩ U ∪ F \ U : Set ℝ) := by rw [Set.inter_union_sdiff]
        _ ≤ #(F ∩ U : Set ℝ) + #(F \ U : Set ℝ) := Cardinal.mk_union_le _ _
        _ ≤ #U + #(F \ U : Set ℝ) :=
          add_le_add (Cardinal.mk_le_mk_of_subset inter_subset_right) le_rfl
        _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hU hdiff_lt
    exact hF_lt.ne hF
  rcases hdiff_inf.nontrivial with ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, hx, y, hy, hxy⟩

/-- Transfinite step selecting two distinct points `(x_α, y_α)` from the `α`-th uncountable closed
subset of `ℝ` outside all previously chosen points. -/
noncomputable def bernsteinStep (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) : ℝ × ℝ :=
  let hex := bernsteinStep_exists α prev
  (hex.choose, hex.choose_spec.2.choose)

/-- Definitional unfolding of `bernsteinStep`. -/
lemma bernsteinStep_def (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) :
    bernsteinStep α prev =
      (let hex := bernsteinStep_exists α prev; (hex.choose, hex.choose_spec.2.choose)) :=
  rfl

/-- Transfinite sequence of pairs `(x_α, y_α) ∈ ℝ × ℝ` constructed by well-founded recursion along
`Cardinal.continuum.{0}.ord.ToType`. -/
noncomputable def bernsteinPairs : Cardinal.continuum.{0}.ord.ToType → ℝ × ℝ :=
  WellFoundedLT.fix bernsteinStep

/-- Definitional unfolding of `bernsteinPairs`. -/
lemma bernsteinPairs_def : bernsteinPairs = WellFoundedLT.fix bernsteinStep :=
  rfl

/-- Unfolding equation for `bernsteinPairs`. -/
lemma bernsteinPairs_eq (α : Cardinal.continuum.{0}.ord.ToType) :
    bernsteinPairs α = bernsteinStep α (fun β _ ↦ bernsteinPairs β) :=
  WellFoundedLT.fix_eq bernsteinStep α

/-- At stage `α`, the first coordinate of `bernsteinPairs α` avoids all coordinates chosen at
earlier stages `β < α`. -/
lemma bernsteinPairs_fst_not_mem_prev (α : Cardinal.continuum.{0}.ord.ToType) :
    (bernsteinPairs α).1 ∉
      (range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦ (bernsteinPairs β.val).1) ∪
        range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦
          (bernsteinPairs β.val).2)) := by
  rw [bernsteinPairs_eq]
  exact (bernsteinStep_exists α (fun β _ ↦ bernsteinPairs β)).choose_spec.1.2

/-- At stage `α`, the second coordinate of `bernsteinPairs α` avoids all coordinates chosen at
earlier stages `β < α`. -/
lemma bernsteinPairs_snd_not_mem_prev (α : Cardinal.continuum.{0}.ord.ToType) :
    (bernsteinPairs α).2 ∉
      (range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦ (bernsteinPairs β.val).1) ∪
        range (fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦
          (bernsteinPairs β.val).2)) := by
  rw [bernsteinPairs_eq]
  exact (bernsteinStep_exists α (fun β _ ↦ bernsteinPairs β)).choose_spec.2.choose_spec.1.2

/-- At every stage `α`, the two coordinates of `bernsteinPairs α` are distinct. -/
lemma bernsteinPairs_fst_ne_snd (α : Cardinal.continuum.{0}.ord.ToType) :
    (bernsteinPairs α).1 ≠ (bernsteinPairs α).2 := by
  rw [bernsteinPairs_eq]
  exact (bernsteinStep_exists α (fun β _ ↦ bernsteinPairs β)).choose_spec.2.choose_spec.2

/-- The canonical Bernstein subset of `ℝ` consisting of the first coordinates `(bernsteinPairs α).1`
for `α : Cardinal.continuum.{0}.ord.ToType`. -/
noncomputable def bernsteinSetReal : Set ℝ :=
  range (fun α : Cardinal.continuum.{0}.ord.ToType ↦ (bernsteinPairs α).1)

/-- Definitional unfolding of `bernsteinSetReal`. -/
lemma bernsteinSetReal_def :
    bernsteinSetReal = range (fun α : Cardinal.continuum.{0}.ord.ToType ↦ (bernsteinPairs α).1) :=
  rfl

@[simp, grind =]
lemma mem_bernsteinSetReal_iff {x : ℝ} :
    x ∈ bernsteinSetReal ↔ ∃ α : Cardinal.continuum.{0}.ord.ToType, (bernsteinPairs α).1 = x :=
  Iff.rfl

private lemma second_coord_notMem_bernsteinSetReal (α : Cardinal.continuum.{0}.ord.ToType) :
    (bernsteinPairs α).2 ∉ bernsteinSetReal := by
  rintro ⟨β, hβ⟩
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact bernsteinPairs_fst_not_mem_prev β (Or.inr ⟨⟨α, hlt⟩, hβ.symm⟩)
  · exact bernsteinPairs_fst_ne_snd α hβ
  · exact bernsteinPairs_snd_not_mem_prev α (Or.inl ⟨⟨β, hgt⟩, hβ⟩)

/-- The canonical set `bernsteinSetReal` is a Bernstein set in `ℝ`. -/
theorem isBernsteinSet_bernsteinSetReal : IsBernsteinSet bernsteinSetReal := by
  intro F hF hnc
  obtain ⟨α, hα⟩ := surjective_bernsteinEnumClosed ⟨F, hF, hnc⟩
  have hF_eq : (bernsteinEnumClosed α).carrier = F := congrArg UncountableClosedReal.carrier hα
  have hfst : (bernsteinPairs α).1 ∈ (bernsteinEnumClosed α).carrier := by
    rw [bernsteinPairs_eq]
    exact (bernsteinStep_exists α (fun β _ ↦ bernsteinPairs β)).choose_spec.1.1
  have hsnd : (bernsteinPairs α).2 ∈ (bernsteinEnumClosed α).carrier := by
    rw [bernsteinPairs_eq]
    exact (bernsteinStep_exists α (fun β _ ↦ bernsteinPairs β)).choose_spec.2.choose_spec.1.1
  exact ⟨⟨(bernsteinPairs α).1, hF_eq ▸ hfst, ⟨α, rfl⟩⟩,
    ⟨(bernsteinPairs α).2, hF_eq ▸ hsnd, second_coord_notMem_bernsteinSetReal α⟩⟩

/-- The complement of `bernsteinSetReal` is also a Bernstein set in `ℝ`. -/
theorem isBernsteinSet_compl_bernsteinSetReal : IsBernsteinSet bernsteinSetRealᶜ :=
  isBernsteinSet_bernsteinSetReal.compl

/-- The Bernstein set `bernsteinSetReal` has cardinality `𝔠`. -/
@[simp, grind =]
theorem card_bernsteinSetReal : #bernsteinSetReal = 𝔠 := by
  apply le_antisymm (TauCeti.mk_le_continuum_of_secondCountableTopology bernsteinSetReal)
  have hinj :
      Function.Injective (fun α : Cardinal.continuum.{0}.ord.ToType ↦ (bernsteinPairs α).1) := by
    intro α β h
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (bernsteinPairs_fst_not_mem_prev β (Or.inl ⟨⟨α, hlt⟩, h⟩))
    · rfl
    · exact False.elim (bernsteinPairs_fst_not_mem_prev α (Or.inl ⟨⟨β, hgt⟩, h.symm⟩))
  rw [← Cardinal.mk_ord_toType 𝔠]
  exact Cardinal.mk_le_of_injective
    (f := fun α : Cardinal.continuum.{0}.ord.ToType ↦
      (⟨(bernsteinPairs α).1, ⟨α, rfl⟩⟩ : bernsteinSetReal))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h))

/-- The complement `bernsteinSetRealᶜ` in `ℝ` also has cardinality `𝔠`. -/
@[simp, grind =]
theorem card_compl_bernsteinSetReal : #(bernsteinSetRealᶜ : Set ℝ) = 𝔠 := by
  apply le_antisymm (TauCeti.mk_le_continuum_of_secondCountableTopology (bernsteinSetRealᶜ : Set ℝ))
  have hinj :
      Function.Injective (fun α : Cardinal.continuum.{0}.ord.ToType ↦ (bernsteinPairs α).2) := by
    intro α β h
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (bernsteinPairs_snd_not_mem_prev β (Or.inr ⟨⟨α, hlt⟩, h⟩))
    · rfl
    · exact False.elim (bernsteinPairs_snd_not_mem_prev α (Or.inr ⟨⟨β, hgt⟩, h.symm⟩))
  rw [← Cardinal.mk_ord_toType 𝔠]
  exact Cardinal.mk_le_of_injective
    (f := fun α : Cardinal.continuum.{0}.ord.ToType ↦
      (⟨(bernsteinPairs α).2,
        second_coord_notMem_bernsteinSetReal α⟩ : (bernsteinSetRealᶜ : Set ℝ)))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h))

/-- The Bernstein set `bernsteinSetReal` is uncountable. -/
theorem not_countable_bernsteinSetReal : ¬ bernsteinSetReal.Countable := fun hcnt ↦
  not_lt_of_ge (card_bernsteinSetReal ▸ le_rfl)
    (hcnt.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)

/-- Every closed subset `F ⊆ ℝ` contained in `bernsteinSetReal` is countable. -/
theorem countable_of_isClosed_subset_bernsteinSetReal {F : Set ℝ} (hF : IsClosed F)
    (hsub : F ⊆ bernsteinSetReal) : F.Countable :=
  isBernsteinSet_bernsteinSetReal.countable_of_isClosed_of_subset hF hsub

/-- Every compact subset `K ⊆ ℝ` contained in `bernsteinSetReal` is countable. -/
theorem countable_of_isCompact_subset_bernsteinSetReal {K : Set ℝ} (hK : IsCompact K)
    (hsub : K ⊆ bernsteinSetReal) : K.Countable :=
  isBernsteinSet_bernsteinSetReal.countable_of_isCompact_of_subset hK hsub

/-- Every compact subset of `bernsteinSetReal` in the subspace topology is countable. -/
theorem countable_of_isCompact_bernsteinSetReal {K : Set bernsteinSetReal} (hK : IsCompact K) :
    K.Countable :=
  isBernsteinSet_bernsteinSetReal.countable_of_isCompact_subtype hK

/-- The Bernstein set `bernsteinSetReal` is not `σ`-compact in the subspace topology on `ℝ`. -/
theorem not_sigmaCompactSpace_bernsteinSetReal : ¬ SigmaCompactSpace bernsteinSetReal :=
  isBernsteinSet_bernsteinSetReal.not_sigmaCompactSpace not_countable_bernsteinSetReal

/-- Positive witness for `IsBernsteinSet` on a nontrivial Polish space (`ℝ`). -/
theorem exists_nontrivial_isBernsteinSet :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PolishSpace X) (_ : Nontrivial X) (B : Set X),
      IsBernsteinSet B :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, bernsteinSetReal,
    isBernsteinSet_bernsteinSetReal⟩

/-- Negative witness for `IsBernsteinSet` on a nontrivial Polish space (`ℝ`). -/
theorem exists_nontrivial_not_isBernsteinSet :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PolishSpace X) (_ : Nontrivial X) (B : Set X),
      ¬ IsBernsteinSet B :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, ∅, not_isBernsteinSet_empty_real⟩

end TransfiniteConstructionReal

end Descriptive
