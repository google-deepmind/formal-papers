module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.WithTopology

import TauCeti.Topology.Maps.Proper.Basic

/-!
# Hausdorff Compactifications, Remainders, Proper Dominance, and Local Compactness

This module develops Hausdorff compactifications of arbitrary topological spaces on canonical
`Mathlib` and `TauCeti` carriers: the universe-polymorphic predicate
`TopologicalSpace.IsHausdorffCompactification`, the remainder
`TopologicalSpace.compactificationRemainder`, same-universe bundled compactifications
`TopologicalSpace.HausdorffCompactification` with unique identity-extending morphisms
(`HausdorffCompactification.Hom`), equivalences (`HausdorffCompactification.Equiv`), and the
dominance preorder, Tychonoff embeddability and rigidity of already-compact Hausdorff spaces,
morphism quotient properness, singleton interior fibers, and proper remainder restrictions, the
four-way `List.TFAE` characterizing local compactness via closed remainders, domain-authentic
`[Nontrivial]` witnesses on $\mathbb{R}$, $\mathbb{Q} \cap [0, 1]$, and indiscrete `Fin 2`, and
trace neighborhood injectivity with the $2^{2^{|X|}}$ cardinal bound and Stone--Čech quotient
universe reduction.

## Main declarations

- `TopologicalSpace.IsHausdorffCompactification`, `TopologicalSpace.compactificationRemainder`,
  `TopologicalSpace.HausdorffCompactification`, `TopologicalSpace.HausdorffCompactification.Hom`,
  `TopologicalSpace.HausdorffCompactification.Equiv`: unbundled and bundled Hausdorff
  compactifications, remainders, unique morphisms, equivalences, and dominance preorder.
- `TopologicalSpace.exists_isHausdorffCompactification_iff_t35Space`,
  `TopologicalSpace.nonempty_hausdorffCompactification_iff_t35Space`,
  `TopologicalSpace.IsHausdorffCompactification.homeomorphOfCompactSpace`,
  `TopologicalSpace.HausdorffCompactification.equivId`: Tychonoff characterization and compact
  rigidity.
- `TopologicalSpace.IsHausdorffCompactification.eq_of_continuous_comp_eq`,
  `TopologicalSpace.IsHausdorffCompactification.surjective_of_continuous_comp_eq`,
  `TopologicalSpace.IsHausdorffCompactification.isProperMap_of_continuous_comp_eq`,
  `TopologicalSpace.IsHausdorffCompactification.isQuotientMap_of_continuous_comp_eq`,
  `TopologicalSpace.IsHausdorffCompactification.preimage_singleton_apply_eq`,
  `TopologicalSpace.IsHausdorffCompactification.remainderRestrict`,
  `TopologicalSpace.IsHausdorffCompactification.isProperMap_remainderRestrict`: morphism
  uniqueness, quotient properness, singleton interior fibers, and proper remainder restriction.
- `TopologicalSpace.IsHausdorffCompactification.locallyCompactSpace_tfae`,
  `TopologicalSpace.IsHausdorffCompactification.locallyCompactSpace_iff_isClosed_remainder`,
  `TopologicalSpace.RatUnitInterval`, `TopologicalSpace.not_isClosed_remainder_ratUnitInterval`,
  `TopologicalSpace.not_t35Space_indiscrete_fin_two`: local compactness `List.TFAE` and nontrivial
  witnesses.
- `TopologicalSpace.traceNhdsSets`,
  `TopologicalSpace.IsHausdorffCompactification.injective_traceNhdsSets`,
  `TopologicalSpace.IsHausdorffCompactification.lift_cardinalMk_le`,
  `TopologicalSpace.IsHausdorffCompactification.toHausdorffCompactification`: trace neighborhood
  injectivity, $2^{2^{|X|}}$ cardinal bound, and Stone--Čech quotient universe reduction.
-/

@[expose] public section

namespace TopologicalSpace

open Filter Function Set Topology
open scoped Cardinal OnePoint

universe u v w

/-! ### Unbundled Hausdorff compactifications and remainders -/
section RemainderDefs
variable {X : Type u} {Y : Type v}

/-- The *remainder* (or *corona*) $\partial_\iota Y = Y \setminus \iota(X)$ of $\iota : X \to Y$. -/
def compactificationRemainder (ι : X → Y) : Set Y := (Set.range ι)ᶜ

theorem compactificationRemainder_def (ι : X → Y) :
    compactificationRemainder ι = (Set.range ι)ᶜ := rfl

@[simp, grind =] theorem mem_compactificationRemainder_iff {ι : X → Y} {y : Y} :
    y ∈ compactificationRemainder ι ↔ y ∉ Set.range ι := Iff.rfl

@[simp] theorem range_union_compactificationRemainder (ι : X → Y) :
    Set.range ι ∪ compactificationRemainder ι = Set.univ := Set.union_compl_self (Set.range ι)

/-- The range of `ι` and its remainder `compactificationRemainder ι` are disjoint. -/
theorem disjoint_range_compactificationRemainder (ι : X → Y) :
    Disjoint (Set.range ι) (compactificationRemainder ι) := disjoint_compl_right

@[simp] theorem compl_compactificationRemainder (ι : X → Y) :
    (compactificationRemainder ι)ᶜ = Set.range ι := compl_compl (Set.range ι)

/-- No point in the image of `ι` belongs to the remainder `compactificationRemainder ι`. -/
theorem apply_notMem_compactificationRemainder (ι : X → Y) (x : X) :
    ι x ∉ compactificationRemainder ι := not_not.mpr (Set.mem_range_self x)

@[simp] theorem compactificationRemainder_id : compactificationRemainder (id : X → X) = ∅ := by
  simp [compactificationRemainder_def]
end RemainderDefs
section Predicate
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Universe-polymorphic predicate asserting that $\iota : X \to Y$ is a *Hausdorff
compactification* of $X$: $Y$ is compact Hausdorff ($T_2$) and $\iota$ is a dense embedding. -/
def IsHausdorffCompactification (ι : X → Y) : Prop :=
  CompactSpace Y ∧ T2Space Y ∧ IsDenseEmbedding ι

theorem isHausdorffCompactification_def (ι : X → Y) :
    IsHausdorffCompactification ι = (CompactSpace Y ∧ T2Space Y ∧ IsDenseEmbedding ι) := rfl

@[simp, grind =] theorem isHausdorffCompactification_iff {ι : X → Y} :
    IsHausdorffCompactification ι ↔ CompactSpace Y ∧ T2Space Y ∧ IsDenseEmbedding ι := Iff.rfl

namespace IsHausdorffCompactification

variable {ι : X → Y}

/-- The codomain of a Hausdorff compactification is compact. -/
protected theorem compactSpace (hι : IsHausdorffCompactification ι) : CompactSpace Y := hι.1

/-- The codomain of a Hausdorff compactification is Hausdorff ($T_2$). -/
protected theorem t2Space (hι : IsHausdorffCompactification ι) : T2Space Y := hι.2.1

/-- The underlying map of a Hausdorff compactification is a dense topological embedding. -/
protected theorem isDenseEmbedding (hι : IsHausdorffCompactification ι) : IsDenseEmbedding ι :=
  hι.2.2

/-- The underlying map of a Hausdorff compactification is a topological embedding. -/
protected theorem isEmbedding (hι : IsHausdorffCompactification ι) : IsEmbedding ι :=
  hι.isDenseEmbedding.isEmbedding

/-- The underlying map of a Hausdorff compactification is continuous. -/
protected theorem continuous (hι : IsHausdorffCompactification ι) : Continuous ι :=
  hι.isEmbedding.continuous

/-- The underlying map of a Hausdorff compactification is injective. -/
protected theorem injective (hι : IsHausdorffCompactification ι) : Function.Injective ι :=
  hι.isDenseEmbedding.injective

/-- The underlying map of a Hausdorff compactification has dense range. -/
protected theorem denseRange (hι : IsHausdorffCompactification ι) : DenseRange ι :=
  hι.isDenseEmbedding.dense

/-- Any space admitting a Hausdorff compactification is Tychonoff ($T_{3\frac{1}{2}}$). -/
protected theorem t35Space (hι : IsHausdorffCompactification ι) : T35Space X := by
  have := hι.compactSpace; have := hι.t2Space; exact hι.isEmbedding.t35Space

/-- Transport a Hausdorff compactification along a homeomorphism on the codomain. -/
protected theorem comp_homeomorph {Z : Type w} [TopologicalSpace Z]
    (hι : IsHausdorffCompactification ι) (e : Y ≃ₜ Z) : IsHausdorffCompactification (e ∘ ι) := by
  have := hι.compactSpace; have := hι.t2Space
  exact ⟨e.compactSpace, e.symm.isEmbedding.t2Space,
    { toIsInducing := e.isEmbedding.isInducing.comp hι.isEmbedding.isInducing
      dense := e.surjective.denseRange.comp hι.denseRange e.continuous
      injective := e.injective.comp hι.injective }⟩
end IsHausdorffCompactification
end Predicate
/-! ### Bundled Hausdorff compactifications and unbundled dominance exactness -/

/-- A bundled same-universe *Hausdorff compactification* of $X : \mathrm{Type}\ u$, consisting of a
compact Hausdorff space `carrier : Type u` and a dense topological embedding `emb : X → carrier`. -/
structure HausdorffCompactification (X : Type u) [TopologicalSpace X] : Type (u + 1) where
  /-- The underlying compact Hausdorff topological space. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The dense topological embedding of $X$ into `carrier`. -/
  emb : X → carrier
  /-- Proof that `emb` is a dense topological embedding. -/
  isDenseEmbedding_emb : IsDenseEmbedding emb

attribute [instance] HausdorffCompactification.topologicalSpace
  HausdorffCompactification.compactSpace HausdorffCompactification.t2Space

namespace HausdorffCompactification
section BundledBasic
variable {X : Type u} [TopologicalSpace X]

/-- Coercion of a bundled `HausdorffCompactification` to its underlying carrier type. -/
instance instCoeSort : CoeSort (HausdorffCompactification X) (Type u) :=
  ⟨HausdorffCompactification.carrier⟩

/-- The canonical map `C.emb : X → C` satisfies `IsHausdorffCompactification`. -/
theorem isHausdorffCompactification_emb (C : HausdorffCompactification X) :
    IsHausdorffCompactification C.emb := ⟨C.compactSpace, C.t2Space, C.isDenseEmbedding_emb⟩

/-- The canonical embedding `C.emb` of a bundled Hausdorff compactification is continuous. -/
@[continuity, fun_prop]
theorem continuous_emb (C : HausdorffCompactification X) : Continuous C.emb :=
  C.isDenseEmbedding_emb.continuous

/-- The canonical embedding `C.emb` of a bundled Hausdorff compactification is injective. -/
theorem injective_emb (C : HausdorffCompactification X) : Function.Injective C.emb :=
  C.isDenseEmbedding_emb.injective

@[simp, grind =] theorem emb_inj (C : HausdorffCompactification X) {x₁ x₂ : X} :
    C.emb x₁ = C.emb x₂ ↔ x₁ = x₂ := C.injective_emb.eq_iff

/-- The canonical embedding `C.emb` of a bundled Hausdorff compactification has dense range. -/
theorem denseRange_emb (C : HausdorffCompactification X) : DenseRange C.emb :=
  C.isDenseEmbedding_emb.dense

/-- The *remainder* $\partial C = C \setminus C.\mathrm{emb}(X)$ of `C`. -/
def remainder (C : HausdorffCompactification X) : Set C := compactificationRemainder C.emb

theorem remainder_def (C : HausdorffCompactification X) : C.remainder = (Set.range C.emb)ᶜ := rfl

@[simp, grind =] theorem mem_remainder_iff (C : HausdorffCompactification X) {y : C} :
    y ∈ C.remainder ↔ y ∉ Set.range C.emb := Iff.rfl

/-- No embedded point `C.emb x` belongs to the remainder `C.remainder`. -/
theorem emb_notMem_remainder (C : HausdorffCompactification X) (x : X) :
    C.emb x ∉ C.remainder := apply_notMem_compactificationRemainder C.emb x

@[simp] theorem range_emb_union_remainder (C : HausdorffCompactification X) :
    Set.range C.emb ∪ C.remainder = Set.univ := range_union_compactificationRemainder C.emb

/-- The embedded range `Set.range C.emb` and the remainder `C.remainder` are disjoint. -/
theorem disjoint_range_emb_remainder (C : HausdorffCompactification X) :
    Disjoint (Set.range C.emb) C.remainder := disjoint_range_compactificationRemainder C.emb

/-- Construct a bundled `HausdorffCompactification` from `IsHausdorffCompactification`. -/
def ofIsHausdorffCompactification {Y : Type u} [TopologicalSpace Y] {ι : X → Y}
    (hι : IsHausdorffCompactification ι) : HausdorffCompactification X :=
  have := hι.compactSpace; have := hι.t2Space
  { carrier := Y, emb := ι, isDenseEmbedding_emb := hι.isDenseEmbedding }

@[simp] theorem emb_ofIsHausdorffCompactification {Y : Type u} [TopologicalSpace Y] {ι : X → Y}
    (hι : IsHausdorffCompactification ι) : (ofIsHausdorffCompactification hι).emb = ι := rfl
end BundledBasic
end HausdorffCompactification
namespace IsHausdorffCompactification

section DominanceExactness

variable {X : Type u} {Y₁ : Type v} {Y₂ : Type w}
  [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂] {ι₁ : X → Y₁} {ι₂ : X → Y₂}

/-- Continuous maps $q_1, q_2 : Y_1 \to Y_2$ agreeing along $\iota_1$ are equal. -/
theorem eq_of_continuous_comp_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q₁ q₂ : Y₁ → Y₂}
    (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hcomm₁ : q₁ ∘ ι₁ = ι₂) (hcomm₂ : q₂ ∘ ι₁ = ι₂) : q₁ = q₂ := by
  have := hι₂.t2Space
  exact hq₁.ext_on hι₁.denseRange hq₂ fun _ ⟨x, hx⟩ ↦
    hx ▸ (congrFun hcomm₁ x).trans (congrFun hcomm₂ x).symm

/-- Every continuous map $q : Y_1 \to Y_2$ with $q \circ \iota_1 = \iota_2$ is surjective. -/
theorem surjective_of_continuous_comp_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) : Function.Surjective q := by
  have := hι₁.compactSpace; have := hι₂.t2Space
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range q) := (isCompact_range hq).isClosed
  have hsub : Set.range ι₂ ⊆ Set.range q := fun _ ⟨x, hx⟩ ↦ ⟨ι₁ x, (congrFun hcomm x).trans hx⟩
  exact Set.univ_subset_iff.mp (hι₂.denseRange.closure_range ▸ hcl.closure_subset_iff.mpr hsub)

/-- Every morphism $q : Y_1 \to Y_2$ of Hausdorff compactifications is a quotient map. -/
theorem isQuotientMap_of_continuous_comp_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) : Topology.IsQuotientMap q := by
  have := hι₁.compactSpace; have := hι₂.t2Space
  exact .of_surjective_continuous (surjective_of_continuous_comp_eq hι₁ hι₂ hq hcomm) hq

/-- Every morphism $q : Y_1 \to Y_2$ of Hausdorff compactifications is a closed map. -/
theorem isClosedMap_of_continuous_comp_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) : IsClosedMap q := by
  have := hι₁.compactSpace; have := hι₂.t2Space
  exact (isQuotientMap_of_continuous_comp_eq hι₁ hι₂ hq hcomm).continuous.isClosedMap

/-- Every morphism $q : Y_1 \to Y_2$ of Hausdorff compactifications is Bourbaki-proper. -/
theorem isProperMap_of_continuous_comp_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) : IsProperMap q := by
  have := hι₁.compactSpace; have := hι₂.t2Space
  exact (isQuotientMap_of_continuous_comp_eq hι₁ hι₂ hq hcomm).continuous.isProperMap

/-- **Interior fiber singleton rigidity**: $q(y) = \iota_2(x)$ implies $y = \iota_1(x)$. -/
theorem eq_apply_of_map_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) {y : Y₁} {x : X} (hy : q y = ι₂ x) : y = ι₁ x := by
  have := hι₁.t2Space
  by_contra hne
  obtain ⟨U, V, hU, hV, hyU, hxV, hdisj⟩ := t2_separation hne
  have hW_nhds : ι₁ ⁻¹' V ∈ Filter.comap ι₂ (𝓝 (ι₂ x)) := by
    rw [← hι₂.isEmbedding.isInducing.nhds_eq_comap, hι₁.isEmbedding.isInducing.nhds_eq_comap]
    exact preimage_mem_comap (hV.mem_nhds hxV)
  rcases mem_comap.mp hW_nhds with ⟨W, hW_mem, hW_sub⟩
  rcases mem_nhds_iff.mp hW_mem with ⟨W₀, hW₀W, hW₀_open, hxW₀⟩
  rcases hι₁.denseRange.inter_open_nonempty (U ∩ q ⁻¹' W₀) (hU.inter (hW₀_open.preimage hq))
    ⟨y, hyU, by simpa [hy] using hxW₀⟩ with ⟨_, ⟨hx'U, hx'W₀⟩, x', rfl⟩
  have hq_eq : q (ι₁ x') = ι₂ x' := congrFun hcomm x'
  exact Set.disjoint_left.mp hdisj hx'U (hW_sub (hW₀W (hq_eq ▸ hx'W₀)))

/-- Exact singleton interior fibers: $q^{-1}(\{\iota_2(x)\}) = \{\iota_1(x)\}$ for all $x \in X$. -/
theorem preimage_singleton_apply_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) (x : X) : q ⁻¹' {ι₂ x} = {ι₁ x} :=
  Set.ext fun _ ↦ ⟨eq_apply_of_map_eq hι₁ hι₂ hq hcomm, fun hy ↦ hy ▸ congrFun hcomm x⟩

/-- Preimage exactness on the embedded space: $q^{-1}(\iota_2(X)) = \iota_1(X)$. -/
theorem preimage_range_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) : q ⁻¹' Set.range ι₂ = Set.range ι₁ :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x, (eq_apply_of_map_eq hι₁ hι₂ hq hcomm hx.symm).symm⟩,
    fun ⟨x, hy⟩ ↦ ⟨x, hy ▸ (congrFun hcomm x).symm⟩⟩

/-- Preimage exactness on remainders: $q^{-1}(\partial_{\iota_2} Y_2) = \partial_{\iota_1} Y_1$. -/
theorem preimage_compactificationRemainder_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) :
    q ⁻¹' compactificationRemainder ι₂ = compactificationRemainder ι₁ := by
  rw [compactificationRemainder_def, compactificationRemainder_def, Set.preimage_compl,
    preimage_range_eq hι₁ hι₂ hq hcomm]

/-- Image exactness on remainders: $q(\partial_{\iota_1} Y_1) = \partial_{\iota_2} Y_2$. -/
theorem image_compactificationRemainder_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) :
    q '' compactificationRemainder ι₁ = compactificationRemainder ι₂ :=
  preimage_compactificationRemainder_eq hι₁ hι₂ hq hcomm ▸
    (surjective_of_continuous_comp_eq hι₁ hι₂ hq hcomm).image_preimage _

/-- Restricted remainder map $\partial q : \partial_{\iota_1} Y_1 \to \partial_{\iota_2} Y_2$. -/
def remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂)
    (y : compactificationRemainder ι₁) : compactificationRemainder ι₂ :=
  ⟨q y.val, Set.mem_preimage.mp
    ((preimage_compactificationRemainder_eq hι₁ hι₂ hq hcomm).symm ▸ y.property)⟩

@[simp, grind =]
theorem coe_remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂)
    (y : compactificationRemainder ι₁) : (remainderRestrict hι₁ hι₂ hq hcomm y : Y₂) = q y.val :=
      rfl

/-- Continuity of the restricted remainder map
$\partial q : \partial_{\iota_1} Y_1 \to \partial_{\iota_2} Y_2$. -/
theorem continuous_remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) : Continuous (remainderRestrict hι₁ hι₂ hq hcomm) :=
  (hq.comp continuous_subtypeVal).subtype_mk _

/-- Surjectivity of the restricted remainder map $\partial q$. -/
theorem surjective_remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) :
    Function.Surjective (remainderRestrict hι₁ hι₂ hq hcomm) := fun ⟨y₂, hy₂⟩ ↦ by
  rw [← image_compactificationRemainder_eq hι₁ hι₂ hq hcomm] at hy₂
  rcases hy₂ with ⟨y₁, hy₁, rfl⟩; exact ⟨⟨y₁, hy₁⟩, rfl⟩

/-- Bourbaki properness of the restricted remainder map $\partial q$. -/
theorem isProperMap_remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) : IsProperMap (remainderRestrict hι₁ hι₂ hq hcomm) :=
  (isProperMap_of_continuous_comp_eq hι₁ hι₂ hq hcomm).of_isEmbedding_of_range_eq
    IsInducing.subtypeVal IsEmbedding.subtypeVal rfl (by
      rw [Subtype.range_coe, Subtype.range_coe,
        preimage_compactificationRemainder_eq hι₁ hι₂ hq hcomm])

/-- The restricted remainder map $\partial q : \partial_{\iota_1} Y_1 \to \partial_{\iota_2} Y_2$
is a closed map. -/
theorem isClosedMap_remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂}
    (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) :
    IsClosedMap (remainderRestrict hι₁ hι₂ hq hcomm) :=
  (isProperMap_remainderRestrict hι₁ hι₂ hq hcomm).isClosedMap
end DominanceExactness
end IsHausdorffCompactification
/-! ### Bundled morphisms, equivalences, and the dominance preorder -/

namespace HausdorffCompactification
section HomAndEquiv
variable {X : Type u} [TopologicalSpace X]

/-- A *morphism of Hausdorff compactifications* from `C₁` to `C₂` is a continuous map
`q : C₁ → C₂` satisfying `q (C₁.emb x) = C₂.emb x` for every `x : X`. -/
structure Hom (C₁ C₂ : HausdorffCompactification X) where
  /-- The underlying continuous map `C(C₁, C₂)`. -/
  toContinuousMap : C(C₁, C₂)
  /-- Compatibility with the canonical dense embeddings of `X`. -/
  map_emb' : ∀ x : X, toContinuousMap (C₁.emb x) = C₂.emb x

namespace Hom

variable {C₁ C₂ C₃ : HausdorffCompactification X}

/-- `FunLike` instance for morphisms of Hausdorff compactifications. -/
instance instFunLike : FunLike (Hom C₁ C₂) C₁ C₂ where
  coe f := f.toContinuousMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `ContinuousMapClass` instance for morphisms of Hausdorff compactifications. -/
instance instContinuousMapClass : ContinuousMapClass (Hom C₁ C₂) C₁ C₂ where
  map_continuous f := f.toContinuousMap.continuous

@[ext] theorem ext {f g : Hom C₁ C₂} (h : ∀ y : C₁, f y = g y) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_emb (f : Hom C₁ C₂) (x : X) : f (C₁.emb x) = C₂.emb x := f.map_emb' x

@[simp] theorem comp_emb (f : Hom C₁ C₂) : (f : C₁ → C₂) ∘ C₁.emb = C₂.emb := funext f.map_emb

/-- Every morphism of Hausdorff compactifications is continuous. -/
@[continuity, fun_prop] protected theorem continuous (f : Hom C₁ C₂) : Continuous f :=
  f.toContinuousMap.continuous

/-- The identity morphism on a Hausdorff compactification `C`. -/
protected def id (C : HausdorffCompactification X) : Hom C C := ⟨ContinuousMap.id C, fun _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (C : HausdorffCompactification X) (y : C) : Hom.id C y = y := rfl

/-- Composition of morphisms of Hausdorff compactifications. -/
def comp (g : Hom C₂ C₃) (f : Hom C₁ C₂) : Hom C₁ C₃ :=
  ⟨g.toContinuousMap.comp f.toContinuousMap, fun x ↦ (congrArg g (f.map_emb x)).trans (g.map_emb x)⟩

@[simp, grind =] theorem comp_apply (g : Hom C₂ C₃) (f : Hom C₁ C₂) (y : C₁) :
    g.comp f y = g (f y) := rfl

/-- Uniqueness of morphisms between Hausdorff compactifications: `Hom C₁ C₂` is a `Subsingleton`. -/
instance instSubsingleton : Subsingleton (Hom C₁ C₂) where
  allEq f g := DFunLike.coe_injective <|
    C₁.isHausdorffCompactification_emb.eq_of_continuous_comp_eq
      C₂.isHausdorffCompactification_emb f.continuous g.continuous f.comp_emb g.comp_emb

@[simp] theorem comp_id (f : Hom C₁ C₂) : f.comp (Hom.id C₁) = f := Subsingleton.elim _ _

@[simp] theorem id_comp (f : Hom C₁ C₂) : (Hom.id C₂).comp f = f := Subsingleton.elim _ _

/-- Every morphism of Hausdorff compactifications is surjective. -/
theorem surjective (f : Hom C₁ C₂) : Function.Surjective f :=
  C₁.isHausdorffCompactification_emb.surjective_of_continuous_comp_eq
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

/-- Every morphism of Hausdorff compactifications is a closed map. -/
theorem isClosedMap (f : Hom C₁ C₂) : IsClosedMap f := f.continuous.isClosedMap

/-- Every morphism of Hausdorff compactifications is Bourbaki-proper. -/
theorem isProperMap (f : Hom C₁ C₂) : IsProperMap f := f.continuous.isProperMap

/-- Every morphism of Hausdorff compactifications is a quotient map. -/
theorem isQuotientMap (f : Hom C₁ C₂) : Topology.IsQuotientMap f :=
  C₁.isHausdorffCompactification_emb.isQuotientMap_of_continuous_comp_eq
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

@[simp] theorem preimage_singleton_emb (f : Hom C₁ C₂) (x : X) : f ⁻¹' {C₂.emb x} = {C₁.emb x} :=
  C₁.isHausdorffCompactification_emb.preimage_singleton_apply_eq
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb x

@[simp] theorem preimage_range_emb (f : Hom C₁ C₂) : f ⁻¹' Set.range C₂.emb = Set.range C₁.emb :=
  C₁.isHausdorffCompactification_emb.preimage_range_eq
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

@[simp] theorem preimage_remainder (f : Hom C₁ C₂) : f ⁻¹' C₂.remainder = C₁.remainder :=
  C₁.isHausdorffCompactification_emb.preimage_compactificationRemainder_eq
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

@[simp] theorem image_remainder (f : Hom C₁ C₂) : f '' C₁.remainder = C₂.remainder :=
  C₁.isHausdorffCompactification_emb.image_compactificationRemainder_eq
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

/-- Bundled continuous map between remainders induced by `f : Hom C₁ C₂`. -/
def remainderMap (f : Hom C₁ C₂) : C(C₁.remainder, C₂.remainder) :=
  ⟨C₁.isHausdorffCompactification_emb.remainderRestrict
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb,
    C₁.isHausdorffCompactification_emb.continuous_remainderRestrict
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb⟩

@[simp, grind =] theorem coe_remainderMap_apply (f : Hom C₁ C₂) (y : C₁.remainder) :
    (f.remainderMap y : C₂) = f y.val := rfl

/-- The induced remainder map `f.remainderMap` of a compactification morphism is surjective. -/
theorem surjective_remainderMap (f : Hom C₁ C₂) : Function.Surjective f.remainderMap :=
  C₁.isHausdorffCompactification_emb.surjective_remainderRestrict
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

/-- The induced remainder map `f.remainderMap` of a compactification morphism is Bourbaki-proper. -/
theorem isProperMap_remainderMap (f : Hom C₁ C₂) : IsProperMap f.remainderMap :=
  C₁.isHausdorffCompactification_emb.isProperMap_remainderRestrict
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

/-- The induced remainder map `f.remainderMap` of a compactification morphism is a closed map. -/
theorem isClosedMap_remainderMap (f : Hom C₁ C₂) : IsClosedMap f.remainderMap :=
  C₁.isHausdorffCompactification_emb.isClosedMap_remainderRestrict
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

end Hom

/-- An *equivalence* (or *isomorphism*) of Hausdorff compactifications from `C₁` to `C₂` is a
homeomorphism `e : C₁ ≃ₜ C₂` satisfying `e (C₁.emb x) = C₂.emb x` for all `x : X`. -/
structure Equiv (C₁ C₂ : HausdorffCompactification X) where
  /-- The underlying homeomorphism `C₁ ≃ₜ C₂`. -/
  toHomeomorph : C₁ ≃ₜ C₂
  /-- Compatibility with the canonical dense embeddings of `X`. -/
  map_emb' : ∀ x : X, toHomeomorph (C₁.emb x) = C₂.emb x

namespace Equiv

variable {C₁ C₂ C₃ : HausdorffCompactification X}

/-- `EquivLike` instance for equivalences of Hausdorff compactifications. -/
instance instEquivLike : EquivLike (Equiv C₁ C₂) C₁ C₂ where
  coe e := e.toHomeomorph
  inv e := e.toHomeomorph.symm
  left_inv e := e.toHomeomorph.left_inv
  right_inv e := e.toHomeomorph.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `HomeomorphClass` instance for equivalences of Hausdorff compactifications. -/
instance instHomeomorphClass : HomeomorphClass (Equiv C₁ C₂) C₁ C₂ where
  map_continuous e := e.toHomeomorph.continuous
  inv_continuous e := e.toHomeomorph.continuous_symm

@[ext] theorem ext {e₁ e₂ : Equiv C₁ C₂} (h : ∀ y : C₁, e₁ y = e₂ y) : e₁ = e₂ := DFunLike.ext _ _ h

@[simp, grind =] theorem apply_emb (e : Equiv C₁ C₂) (x : X) : e (C₁.emb x) = C₂.emb x :=
  e.map_emb' x

/-- Forgetful conversion of an equivalence of Hausdorff compactifications to a morphism. -/
def toHom (e : Equiv C₁ C₂) : Hom C₁ C₂ := ⟨e.toHomeomorph.toContinuousMap, e.map_emb'⟩

@[simp] theorem coe_toHom (e : Equiv C₁ C₂) : (e.toHom : C₁ → C₂) = e := rfl

/-- The forgetful map `Equiv.toHom` from compactification equivalences to morphisms is injective. -/
theorem toHom_injective : Function.Injective (toHom : Equiv C₁ C₂ → Hom C₁ C₂) :=
  fun _ _ h ↦ ext fun y ↦ DFunLike.congr_fun h y

/-- Uniqueness of equivalences: `Equiv C₁ C₂` is a `Subsingleton`. -/
instance instSubsingleton : Subsingleton (Equiv C₁ C₂) where
  allEq e₁ e₂ := ext fun y ↦ DFunLike.congr_fun (Subsingleton.elim e₁.toHom e₂.toHom) y

/-- The identity equivalence on a Hausdorff compactification `C`. -/
protected def refl (C : HausdorffCompactification X) : Equiv C C :=
  ⟨Homeomorph.refl C, fun _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (C : HausdorffCompactification X) (y : C) :
    Equiv.refl C y = y := rfl

/-- Canonical `Inhabited` instance on `Equiv C C`, given by the identity equivalence. -/
instance instInhabited (C : HausdorffCompactification X) : Inhabited (Equiv C C) :=
  ⟨Equiv.refl C⟩

@[simp] theorem toHom_refl (C : HausdorffCompactification X) :
    (Equiv.refl C).toHom = Hom.id C := Subsingleton.elim _ _

@[simp] theorem toHomeomorph_refl (C : HausdorffCompactification X) :
    (Equiv.refl C).toHomeomorph = Homeomorph.refl C := rfl

/-- Symmetric inverse of an equivalence of Hausdorff compactifications. -/
protected def symm (e : Equiv C₁ C₂) : Equiv C₂ C₁ :=
  ⟨e.toHomeomorph.symm, fun x ↦ e.toHomeomorph.symm_apply_eq.mpr (e.apply_emb x).symm⟩

/-- The inverse of a compactification equivalence sends `C₂.emb x` to `C₁.emb x`. -/
@[grind =] theorem symm_apply_emb (e : Equiv C₁ C₂) (x : X) : e.symm (C₂.emb x) = C₁.emb x :=
  e.symm.map_emb' x

@[simp] theorem symm_apply_apply (e : Equiv C₁ C₂) (y : C₁) : e.symm (e y) = y :=
  e.toHomeomorph.symm_apply_apply y

@[simp] theorem apply_symm_apply (e : Equiv C₁ C₂) (y : C₂) : e (e.symm y) = y :=
  e.toHomeomorph.apply_symm_apply y

@[simp] theorem toHomeomorph_symm (e : Equiv C₁ C₂) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

@[simp] theorem symm_symm (e : Equiv C₁ C₂) : e.symm.symm = e := Subsingleton.elim _ _

/-- Symmetry `Equiv.symm : Equiv C₁ C₂ → Equiv C₂ C₁` is a bijection. -/
theorem symm_bijective : Function.Bijective (Equiv.symm : Equiv C₁ C₂ → Equiv C₂ C₁) :=
  Function.bijective_iff_has_inverse.mpr ⟨Equiv.symm, symm_symm, symm_symm⟩

@[simp] theorem symm_refl (C : HausdorffCompactification X) :
    (Equiv.refl C).symm = Equiv.refl C := Subsingleton.elim _ _

/-- Transitive composition of equivalences of Hausdorff compactifications. -/
protected def trans (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) : Equiv C₁ C₃ :=
  ⟨e₁.toHomeomorph.trans e₂.toHomeomorph,
    fun x ↦ (congrArg e₂ (e₁.apply_emb x)).trans (e₂.apply_emb x)⟩

@[simp, grind =] theorem trans_apply (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) (y : C₁) :
    e₁.trans e₂ y = e₂ (e₁ y) := rfl

@[simp] theorem toHom_trans (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := Subsingleton.elim _ _

@[simp] theorem toHomeomorph_trans (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

@[simp] theorem refl_trans (e : Equiv C₁ C₂) :
    (Equiv.refl C₁).trans e = e := Subsingleton.elim _ _

@[simp] theorem trans_refl (e : Equiv C₁ C₂) :
    e.trans (Equiv.refl C₂) = e := Subsingleton.elim _ _

/-- Associativity of transitive composition of compactification equivalences. -/
theorem trans_assoc {C₄ : HausdorffCompactification X}
    (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) (e₃ : Equiv C₃ C₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := Subsingleton.elim _ _

@[simp] theorem self_trans_symm (e : Equiv C₁ C₂) : e.trans e.symm = Equiv.refl C₁ :=
  Subsingleton.elim _ _

@[simp] theorem symm_trans_self (e : Equiv C₁ C₂) : e.symm.trans e = Equiv.refl C₂ :=
  Subsingleton.elim _ _

@[simp] theorem symm_trans (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := Subsingleton.elim _ _

/-- Bundled homeomorphism between remainders induced by an equivalence `e : Equiv C₁ C₂`. -/
def remainderHomeomorph (e : Equiv C₁ C₂) : C₁.remainder ≃ₜ C₂.remainder where
  toFun := e.toHom.remainderMap
  invFun := e.symm.toHom.remainderMap
  left_inv y := Subtype.ext (e.symm_apply_apply y.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := e.toHom.remainderMap.continuous
  continuous_invFun := e.symm.toHom.remainderMap.continuous

/-- Definitional evaluation of `Equiv.remainderHomeomorph` in terms of `Hom.remainderMap`. -/
theorem remainderHomeomorph_def (e : Equiv C₁ C₂) (y : C₁.remainder) :
    e.remainderHomeomorph y = e.toHom.remainderMap y := rfl

@[simp, grind =] theorem coe_remainderHomeomorph_apply (e : Equiv C₁ C₂) (y : C₁.remainder) :
    (e.remainderHomeomorph y : C₂) = e y.val := rfl

@[simp, grind =] theorem coe_remainderHomeomorph_symm_apply (e : Equiv C₁ C₂)
    (y : C₂.remainder) : (e.remainderHomeomorph.symm y : C₁) = e.symm y.val := rfl

@[simp] theorem remainderHomeomorph_refl (C : HausdorffCompactification X) :
    (Equiv.refl C).remainderHomeomorph = Homeomorph.refl C.remainder :=
  Homeomorph.ext fun _ ↦ Subtype.ext rfl

@[simp] theorem remainderHomeomorph_symm (e : Equiv C₁ C₂) :
    e.symm.remainderHomeomorph = e.remainderHomeomorph.symm :=
  Homeomorph.ext fun _ ↦ Subtype.ext rfl

@[simp] theorem remainderHomeomorph_trans (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) :
    (e₁.trans e₂).remainderHomeomorph =
      e₁.remainderHomeomorph.trans e₂.remainderHomeomorph :=
  Homeomorph.ext fun _ ↦ Subtype.ext rfl

end Equiv

/-- Two morphisms `f : Hom C₁ C₂` and `g : Hom C₂ C₁` are automatically mutual inverses by
morphism uniqueness, assembling into an equivalence `Equiv C₁ C₂`. -/
def equivOfHomOfHom {C₁ C₂ : HausdorffCompactification X}
    (f : Hom C₁ C₂) (g : Hom C₂ C₁) : Equiv C₁ C₂ :=
  ⟨{ toFun := f, invFun := g,
      left_inv := fun y ↦ DFunLike.congr_fun (Subsingleton.elim (g.comp f) (Hom.id C₁)) y,
      right_inv := fun y ↦ DFunLike.congr_fun (Subsingleton.elim (f.comp g) (Hom.id C₂)) y,
      continuous_toFun := f.continuous, continuous_invFun := g.continuous }, f.map_emb⟩

@[simp] theorem equivOfHomOfHom_apply {C₁ C₂ : HausdorffCompactification X}
    (f : Hom C₁ C₂) (g : Hom C₂ C₁) (y : C₁) : equivOfHomOfHom f g y = f y := rfl

@[simp] theorem equivOfHomOfHom_symm_apply {C₁ C₂ : HausdorffCompactification X}
    (f : Hom C₁ C₂) (g : Hom C₂ C₁) (y : C₂) : (equivOfHomOfHom f g).symm y = g y := rfl

/-- **Dominance preorder on Hausdorff compactifications**: `C₂ ≤ C₁` (`C₁` dominates `C₂`) holds if
and only if there exists a morphism of compactifications `Hom C₁ C₂` from `C₁` to `C₂`. -/
instance instPreorder : Preorder (HausdorffCompactification X) where
  le C₂ C₁ := Nonempty (Hom C₁ C₂)
  le_refl C := ⟨Hom.id C⟩
  le_trans _ _ _ := fun ⟨f₂₁⟩ ⟨f₃₂⟩ ↦ ⟨f₂₁.comp f₃₂⟩

@[simp, grind =] theorem le_iff_nonempty_hom {C₁ C₂ : HausdorffCompactification X} :
    C₂ ≤ C₁ ↔ Nonempty (Hom C₁ C₂) := Iff.rfl

/-- **Antisymmetry up to equivalence**: `C₁ ≤ C₂ ∧ C₂ ≤ C₁ ↔ Nonempty (Equiv C₁ C₂)`. -/
theorem le_antisymm_iff_nonempty_equiv {C₁ C₂ : HausdorffCompactification X} :
    C₁ ≤ C₂ ∧ C₂ ≤ C₁ ↔ Nonempty (Equiv C₁ C₂) :=
  ⟨fun ⟨⟨g⟩, ⟨f⟩⟩ ↦ ⟨equivOfHomOfHom f g⟩, fun ⟨e⟩ ↦ ⟨⟨e.symm.toHom⟩, ⟨e.toHom⟩⟩⟩

/-- Mutual dominance holds if and only if there is a unique homeomorphism `C₁ ≃ₜ C₂` commuting
with the canonical dense embeddings of `X`. -/
theorem existsUnique_equiv_iff_le_and_le {C₁ C₂ : HausdorffCompactification X} :
    (∃! e : C₁ ≃ₜ C₂, ∀ x : X, e (C₁.emb x) = C₂.emb x) ↔ C₁ ≤ C₂ ∧ C₂ ≤ C₁ := by
  constructor
  · rintro ⟨e, he, -⟩; exact le_antisymm_iff_nonempty_equiv.mpr ⟨⟨e, he⟩⟩
  · intro h; rcases le_antisymm_iff_nonempty_equiv.mp h with ⟨e⟩
    refine ⟨e.toHomeomorph, e.apply_emb, fun e' he' ↦ ?_⟩
    ext y
    exact DFunLike.congr_fun
      (congrArg Equiv.toHomeomorph (Subsingleton.elim (⟨e', he'⟩ : Equiv C₁ C₂) e)) y
end HomAndEquiv
end HausdorffCompactification
/-! ### Tychonoff embeddability and rigidity of already-compact Hausdorff spaces -/
section StoneCechCharacterization
variable {X : Type u} [TopologicalSpace X]

/-- When $X$ is Tychonoff ($T_{3\frac{1}{2}}$), `stoneCechUnit : X → StoneCech X` is a Hausdorff
compactification of $X$. -/
theorem isHausdorffCompactification_stoneCechUnit [T35Space X] :
    IsHausdorffCompactification (stoneCechUnit : X → StoneCech X) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_stoneCechUnit⟩

variable (X) in
/-- The Stone--Čech compactification packaged as a bundled `HausdorffCompactification X`. -/
noncomputable def HausdorffCompactification.stoneCech [T35Space X] :
    HausdorffCompactification X := ⟨StoneCech X, stoneCechUnit, isDenseEmbedding_stoneCechUnit⟩

variable (X) in
@[simp] theorem HausdorffCompactification.emb_stoneCech [T35Space X] :
    (HausdorffCompactification.stoneCech X).emb = stoneCechUnit := rfl

/-- **Tychonoff embeddability characterization** (unbundled): $X : \mathrm{Type}\ u$ admits a
Hausdorff compactification in `Type u` if and only if $X$ is Tychonoff ($T_{3\frac{1}{2}}$). -/
theorem exists_isHausdorffCompactification_iff_t35Space :
    (∃ (Y : Type u) (tY : TopologicalSpace Y) (ι : X → Y),
      @IsHausdorffCompactification X Y _ tY ι) ↔ T35Space X :=
  ⟨fun ⟨_, _, _, hι⟩ ↦ hι.t35Space,
    fun _ ↦ ⟨StoneCech X, inferInstance, stoneCechUnit, isHausdorffCompactification_stoneCechUnit⟩⟩

/-- **Tychonoff embeddability characterization** (bundled): `HausdorffCompactification X` is
nonempty if and only if $X$ is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
@[simp, grind =]
theorem nonempty_hausdorffCompactification_iff_t35Space :
    Nonempty (HausdorffCompactification X) ↔ T35Space X :=
  ⟨fun ⟨C⟩ ↦ C.isHausdorffCompactification_emb.t35Space,
    fun _ ↦ ⟨HausdorffCompactification.stoneCech X⟩⟩
end StoneCechCharacterization
section IdCompactification
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- For an already-compact Hausdorff space $X$, $\mathrm{id}_X : X \to X$ is a Hausdorff
compactification of $X$. -/
theorem isHausdorffCompactification_id : IsHausdorffCompactification (id : X → X) :=
  ⟨inferInstance, inferInstance, IsDenseEmbedding.id⟩

variable (X) in
/-- The trivial bundled Hausdorff compactification $(X, \mathrm{id}_X)$ of a compact $T_2$ space. -/
def HausdorffCompactification.id : HausdorffCompactification X := ⟨X, _root_.id, .id⟩

@[simp, grind =] theorem HausdorffCompactification.emb_id_apply (x : X) :
    (HausdorffCompactification.id X).emb x = x := rfl

@[simp] theorem HausdorffCompactification.remainder_id :
    (HausdorffCompactification.id X).remainder = ∅ := compactificationRemainder_id
end IdCompactification
namespace IsHausdorffCompactification
section CompactRigidity
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
  {ι : X → Y}

/-- If $X$ is already compact and $(Y, \iota)$ is any Hausdorff compactification of $X$, then
$\iota(X) = Y$. -/
theorem range_eq_univ_of_compactSpace (hι : IsHausdorffCompactification ι) :
    Set.range ι = Set.univ := by
  have := hι.t2Space
  rw [← (isCompact_range hι.continuous).isClosed.closure_eq, hι.denseRange.closure_range]

/-- If $X$ is already compact and $(Y, \iota)$ is any Hausdorff compactification of $X$, then
$\partial_\iota Y = \emptyset$. -/
theorem remainder_eq_empty_of_compactSpace (hι : IsHausdorffCompactification ι) :
    compactificationRemainder ι = ∅ := by
  rw [compactificationRemainder_def, hι.range_eq_univ_of_compactSpace, Set.compl_univ]

/-- **Rigidity of already-compact Hausdorff spaces**: if $X$ is compact and $(Y, \iota)$ is any
Hausdorff compactification of $X$, then $\iota$ is a homeomorphism $X \simeq_{\mathrm{t}} Y$. -/
noncomputable def homeomorphOfCompactSpace (hι : IsHausdorffCompactification ι) : X ≃ₜ Y := by
  have := hι.t2Space
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ι ⟨hι.injective, Set.range_eq_univ.mp hι.range_eq_univ_of_compactSpace⟩)
    hι.continuous

@[simp, grind =] theorem homeomorphOfCompactSpace_apply (hι : IsHausdorffCompactification ι)
    (x : X) : hι.homeomorphOfCompactSpace x = ι x := rfl

@[simp] theorem homeomorphOfCompactSpace_symm_apply (hι : IsHausdorffCompactification ι) (x : X) :
    hι.homeomorphOfCompactSpace.symm (ι x) = x := hι.homeomorphOfCompactSpace.symm_apply_apply x
end CompactRigidity
end IsHausdorffCompactification
section BundledEquivId
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Every bundled Hausdorff compactification `C` of an already-compact Hausdorff space $X$ is
canonically equivalent to `HausdorffCompactification.id X`. -/
noncomputable def HausdorffCompactification.equivId (C : HausdorffCompactification X) :
    HausdorffCompactification.Equiv C (.id X) :=
  (HausdorffCompactification.Equiv.mk
    C.isHausdorffCompactification_emb.homeomorphOfCompactSpace fun _ ↦ rfl).symm

@[simp, grind =] theorem HausdorffCompactification.equivId_symm_apply
    (C : HausdorffCompactification X) (x : X) : C.equivId.symm x = C.emb x := rfl

/-- The canonical equivalence `C.equivId` to `HausdorffCompactification.id X` sends `C.emb x` to
`x`. -/
@[grind =] theorem HausdorffCompactification.equivId_apply_emb
    (C : HausdorffCompactification X) (x : X) : C.equivId (C.emb x) = x := C.equivId.apply_emb x
end BundledEquivId
/-! ### Local compactness and closedness of compactification remainders -/

namespace IsHausdorffCompactification
section LocalCompactness
/-- The remainder `compactificationRemainder ι` is closed if and only if `Set.range ι` is open. -/
theorem isClosed_remainder_iff_isOpen_range {X : Type u} {Y : Type v} [TopologicalSpace Y]
    {ι : X → Y} : IsClosed (compactificationRemainder ι) ↔ IsOpen (Set.range ι) := by
  rw [compactificationRemainder_def, isClosed_compl_iff]

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}

/-- If $X$ is weakly locally compact and $\iota : X \to Y$ is a Hausdorff compactification, then
$\iota(X)$ is open in $Y$. -/
theorem isOpen_range_of_weaklyLocallyCompactSpace (hι : IsHausdorffCompactification ι)
    [WeaklyLocallyCompactSpace X] : IsOpen (Set.range ι) := by
  have := hι.t2Space
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, rfl⟩
  obtain ⟨K, hK_compact, hK_nhds⟩ := exists_compact_mem_nhds x
  have h_int_nhds : interior K ∈ Filter.comap ι (𝓝 (ι x)) := by
    rw [← hι.isEmbedding.isInducing.nhds_eq_comap]; exact interior_mem_nhds.mpr hK_nhds
  rcases mem_comap.mp h_int_nhds with ⟨W, hW_nhds, hW_sub⟩
  rcases mem_nhds_iff.mp hW_nhds with ⟨V, hVW, hV_open, hxV⟩
  have hVK : Set.range ι ∩ V ⊆ ι '' K := fun _ ⟨⟨x', hx'⟩, hx'V⟩ ↦
    ⟨x', interior_subset (hW_sub (hVW (hx' ▸ hx'V))), hx'⟩
  have hclK : IsClosed (ι '' K) := (hK_compact.image hι.continuous).isClosed
  have hV_sub : V ⊆ ι '' K :=
    calc
      V = closure (Set.range ι) ∩ V := by rw [hι.denseRange.closure_range, Set.univ_inter]
      _ ⊆ closure (ι '' K) := hV_open.closure_inter.trans (closure_mono hVK)
      _ = ι '' K := hclK.closure_eq
  exact ⟨V, hV_sub.trans (Set.image_subset_range ι K), hV_open, hxV⟩

/-- **Four-way characterization of local compactness via Hausdorff compactifications**: local
compactness of $X$, weak local compactness of $X$, openness of $\iota(X)$ in $Y$, and closedness of
$\partial_\iota Y$ in $Y$ are equivalent. -/
theorem locallyCompactSpace_tfae (hι : IsHausdorffCompactification ι) :
    List.TFAE [LocallyCompactSpace X, WeaklyLocallyCompactSpace X,
      IsOpen (Set.range ι), IsClosed (compactificationRemainder ι)] := by
  tfae_have 1 → 2 := fun h ↦ @WeaklyLocallyCompactSpace.mk X _
    (fun x ↦ let ⟨K, hxK, _, hK⟩ := @local_compact_nhds X _ h x Set.univ univ_mem; ⟨K, hK, hxK⟩)
  tfae_have 2 → 3 := fun h ↦ @isOpen_range_of_weaklyLocallyCompactSpace X Y _ _ ι hι h
  tfae_have 3 ↔ 4 := isClosed_remainder_iff_isOpen_range.symm
  tfae_have 3 → 1 := fun hopen ↦ by
    have := hι.compactSpace; have := hι.t2Space
    exact (Topology.IsOpenEmbedding.mk hι.isEmbedding hopen).locallyCompactSpace
  tfae_finish

/-- For any space admitting a Hausdorff compactification, local compactness is equivalent to weak
local compactness. -/
theorem locallyCompactSpace_iff_weaklyLocallyCompactSpace (hι : IsHausdorffCompactification ι) :
    LocallyCompactSpace X ↔ WeaklyLocallyCompactSpace X := (hι.locallyCompactSpace_tfae).out 1 2

/-- For a Hausdorff compactification $\iota : X \to Y$, $\iota(X)$ is open in $Y$ if and only if
$X$ is locally compact. -/
theorem isOpen_range_iff_locallyCompactSpace (hι : IsHausdorffCompactification ι) :
    IsOpen (Set.range ι) ↔ LocallyCompactSpace X := (hι.locallyCompactSpace_tfae).out 3 1

/-- Equivalence between `Topology.IsOpenEmbedding ι` and `LocallyCompactSpace X`. -/
theorem isOpenEmbedding_iff_locallyCompactSpace (hι : IsHausdorffCompactification ι) :
    Topology.IsOpenEmbedding ι ↔ LocallyCompactSpace X :=
  ⟨fun h ↦ hι.isOpen_range_iff_locallyCompactSpace.mp h.isOpen_range,
    fun h ↦ ⟨hι.isEmbedding, hι.isOpen_range_iff_locallyCompactSpace.mpr h⟩⟩

/-- Equivalence between `LocallyCompactSpace X` and `IsClosed (compactificationRemainder ι)`. -/
theorem locallyCompactSpace_iff_isClosed_remainder (hι : IsHausdorffCompactification ι) :
    LocallyCompactSpace X ↔ IsClosed (compactificationRemainder ι) :=
  (hι.locallyCompactSpace_tfae).out 1 4

/-- Equivalence between `IsCompact (compactificationRemainder ι)` and `LocallyCompactSpace X`. -/
theorem isCompact_remainder_iff_locallyCompactSpace (hι : IsHausdorffCompactification ι) :
    IsCompact (compactificationRemainder ι) ↔ LocallyCompactSpace X := by
  have := hι.compactSpace; have := hι.t2Space
  exact ⟨fun h ↦ hι.locallyCompactSpace_iff_isClosed_remainder.mpr h.isClosed,
    fun h ↦ (hι.locallyCompactSpace_iff_isClosed_remainder.mp h).isCompact⟩
end LocalCompactness
end IsHausdorffCompactification
/-- Four-way `List.TFAE` for local compactness of $X$ via a bundled `HausdorffCompactification`. -/
theorem HausdorffCompactification.locallyCompactSpace_tfae {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) :
    List.TFAE [LocallyCompactSpace X, WeaklyLocallyCompactSpace X,
      IsOpen (Set.range C.emb), IsClosed C.remainder] :=
  C.isHausdorffCompactification_emb.locallyCompactSpace_tfae

/-- Local compactness of $X$ is equivalent to closedness of `C.remainder`. -/
theorem HausdorffCompactification.locallyCompactSpace_iff_isClosed_remainder {X : Type u}
    [TopologicalSpace X] (C : HausdorffCompactification X) :
    LocallyCompactSpace X ↔ IsClosed C.remainder :=
  C.isHausdorffCompactification_emb.locallyCompactSpace_iff_isClosed_remainder

/-! ### Nontrivial positive and negative witnesses -/
section Witnesses
/-- **Positive witness**: `ℝ → OnePoint ℝ` is a Hausdorff compactification of `ℝ`. -/
theorem isHausdorffCompactification_onePoint_real :
    IsHausdorffCompactification ((↑) : ℝ → OnePoint ℝ) :=
  ⟨inferInstance, inferInstance, OnePoint.isDenseEmbedding_coe⟩

/-- The remainder of the one-point compactification `ℝ → OnePoint ℝ` is closed. -/
theorem isClosed_remainder_onePoint_real :
    IsClosed (compactificationRemainder ((↑) : ℝ → OnePoint ℝ)) :=
  isHausdorffCompactification_onePoint_real.locallyCompactSpace_iff_isClosed_remainder.mp
    inferInstance

/-- **Negative witness for local compactness on a Tychonoff space**: $\mathbb{Q} \cap [0, 1]$ inside
$[0, 1]$. -/
abbrev RatUnitInterval : Type := {x : Set.Icc (0 : ℝ) 1 // ∃ q : ℚ, (q : ℝ) = x}

/-- `RatUnitInterval` is `[Nontrivial]`, witnessed by $0$ and $1$. -/
instance instNontrivialRatUnitInterval : Nontrivial RatUnitInterval :=
  ⟨⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩, ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩,
    fun h ↦ zero_ne_one (congrArg (fun z : RatUnitInterval ↦ z.val.val) h)⟩

private lemma exists_subinterval_mem_ball_unitInterval {x : Set.Icc (0 : ℝ) 1}
    {U : Set (Set.Icc (0 : ℝ) 1)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ a b : ℝ, a < b ∧ ∀ r : ℝ, a < r → r < b →
      ∃ hr : r ∈ Set.Icc (0 : ℝ) 1, (⟨r, hr⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  rcases Metric.isOpen_iff.mp hV x.val hxU with ⟨ε, hε, hball⟩
  have h0 : (0 : ℝ) ≤ x.val := x.property.1; have h1 : x.val ≤ 1 := x.property.2
  refine ⟨max 0 (x.val - ε / 2), min 1 (x.val + ε / 2), ?_, fun r har hrb ↦ ?_⟩
  · simp only [lt_min_iff, max_lt_iff]; refine ⟨⟨by norm_num, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · refine ⟨⟨le_trans (le_max_left _ _) har.le, le_trans hrb.le (min_le_left _ _)⟩, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (x.val - ε / 2)], by linarith [min_le_right 1 (x.val +
      ε / 2)]⟩

/-- Subspace inclusion `RatUnitInterval → Set.Icc (0 : ℝ) 1` is a Hausdorff compactification. -/
theorem isHausdorffCompactification_ratUnitInterval :
    IsHausdorffCompactification (Subtype.val : RatUnitInterval → Set.Icc (0 : ℝ) 1) := by
  refine ⟨inferInstance, inferInstance, { IsEmbedding.subtypeVal with dense := fun x ↦ ?_ }⟩
  rw [mem_closure_iff]; intro U hU hxU
  obtain ⟨a, b, hab, hmem⟩ := exists_subinterval_mem_ball_unitInterval hU hxU
  rcases exists_rat_btwn hab with ⟨q, haq, hqb⟩
  rcases hmem q haq hqb with ⟨hq_mem, hqU⟩
  exact ⟨⟨q, hq_mem⟩, hqU, ⟨⟨q, hq_mem⟩, q, rfl⟩, rfl⟩

/-- The remainder $[0, 1] \setminus (\mathbb{Q} \cap [0, 1])$ is dense in $[0, 1]$. -/
theorem dense_remainder_ratUnitInterval :
    Dense (compactificationRemainder (Subtype.val : RatUnitInterval → Set.Icc (0 : ℝ) 1)) := by
  intro x; rw [mem_closure_iff]; intro U hU hxU
  obtain ⟨a, b, hab, hmem⟩ := exists_subinterval_mem_ball_unitInterval hU hxU
  rcases exists_irrational_btwn hab with ⟨r, hr, har, hrb⟩
  rcases hmem r har hrb with ⟨hr_mem, hrU⟩
  exact ⟨⟨r, hr_mem⟩, hrU, fun ⟨⟨_, q, hq⟩, hy⟩ ↦ hr ⟨q, hq.trans (congrArg Subtype.val hy)⟩⟩

/-- The remainder of `RatUnitInterval` in `Set.Icc (0 : ℝ) 1` is not closed. -/
theorem not_isClosed_remainder_ratUnitInterval :
    ¬ IsClosed (compactificationRemainder (Subtype.val : RatUnitInterval → Set.Icc (0 : ℝ) 1)) := by
  intro hcl
  have huniv := hcl.closure_eq ▸ dense_remainder_ratUnitInterval.closure_eq
  let x₀ : RatUnitInterval := ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  exact apply_notMem_compactificationRemainder Subtype.val x₀ (huniv ▸ Set.mem_univ _)

/-- `RatUnitInterval` is a Tychonoff space failing weak local compactness. -/
theorem not_weaklyLocallyCompactSpace_ratUnitInterval :
    ¬ WeaklyLocallyCompactSpace RatUnitInterval := fun hwlc ↦ by
  have h := isHausdorffCompactification_ratUnitInterval
  exact not_isClosed_remainder_ratUnitInterval
    (h.locallyCompactSpace_iff_isClosed_remainder.mp
      (h.locallyCompactSpace_iff_weaklyLocallyCompactSpace.mpr hwlc))

/-- **Negative witness for `IsHausdorffCompactification`**: `id : ℝ → ℝ` fails compactness. -/
theorem not_isHausdorffCompactification_id_real :
    ¬ IsHausdorffCompactification (id : ℝ → ℝ) := fun h ↦
  not_compactSpace_iff.mpr inferInstance h.compactSpace

/-- **Negative witness for Tychonoff compactifiability**: indiscrete `Fin 2` (`WithTopology (Fin 2)
⊤`) is `[Nontrivial]`, yet fails `T35Space` and admits no `HausdorffCompactification`. -/
theorem not_t35Space_indiscrete_fin_two : ¬ T35Space (WithTopology (Fin 2) ⊤) := by
  intro h
  have : T0Space (WithTopology (Fin 2) ⊤) := h.toT0Space
  have hab : Inseparable (WithTopology.toTopology ⊤ (0 : Fin 2))
      (WithTopology.toTopology ⊤ (1 : Fin 2)) := by
    rw [inseparable_iff_forall_isOpen]; intro U hU
    rw [WithTopology.isOpen_iff, isOpen_top_iff] at hU
    rcases hU with h_empty | h_univ
    · exact iff_of_false
        (fun ha ↦ by
          have hm : (0 : Fin 2) ∈ WithTopology.toTopology (X := Fin 2) ⊤ ⁻¹' U := ha
          rw [h_empty] at hm; exact hm)
        (fun hb ↦ by
          have hm : (1 : Fin 2) ∈ WithTopology.toTopology (X := Fin 2) ⊤ ⁻¹' U := hb
          rw [h_empty] at hm; exact hm)
    · exact iff_of_true
        (show (0 : Fin 2) ∈ WithTopology.toTopology (X := Fin 2) ⊤ ⁻¹' U by rw [h_univ]; trivial)
        (show (1 : Fin 2) ∈ WithTopology.toTopology (X := Fin 2) ⊤ ⁻¹' U by rw [h_univ]; trivial)
  exact Fin.zero_ne_one ((WithTopology.toTopology_injective ⊤) hab.eq)

/-- Indiscrete `Fin 2` admits no bundled `HausdorffCompactification`. -/
theorem isEmpty_hausdorffCompactification_indiscrete_fin_two :
    IsEmpty (HausdorffCompactification (WithTopology (Fin 2) ⊤)) :=
  not_nonempty_iff.mp (mt nonempty_hausdorffCompactification_iff_t35Space.mp
    not_t35Space_indiscrete_fin_two)
end Witnesses
/-! ### Trace neighborhood filters, cardinal bound, and universe reduction -/
section CardinalAndReduction
/-- The *trace neighborhood collection* $\Phi_\iota(y) := \{\iota^{-1}(U) \mid U \in
\mathcal{N}_Y(y)\} \subseteq \mathcal{P}(X)$ of a point $y \in Y$ along $\iota : X \to Y$. -/
def traceNhdsSets {X : Type u} {Y : Type v} [TopologicalSpace Y] (ι : X → Y) (y : Y) :
    Set (Set X) := {S : Set X | ∃ U ∈ 𝓝 y, ι ⁻¹' U = S}

theorem traceNhdsSets_def {X : Type u} {Y : Type v} [TopologicalSpace Y] (ι : X → Y) (y : Y) :
    traceNhdsSets ι y = {S : Set X | ∃ U ∈ 𝓝 y, ι ⁻¹' U = S} := rfl

@[simp, grind =] theorem mem_traceNhdsSets_iff {X : Type u} {Y : Type v} [TopologicalSpace Y]
    {ι : X → Y} {y : Y} {S : Set X} : S ∈ traceNhdsSets ι y ↔ ∃ U ∈ 𝓝 y, ι ⁻¹' U = S := Iff.rfl

namespace IsHausdorffCompactification
section TraceAndCardinal
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}

/-- For a Hausdorff compactification $\iota : X \to Y$, a subset $S \subseteq X$ belongs to
`traceNhdsSets ι y` if and only if it belongs to `Filter.comap ι (𝓝 y)`. -/
theorem mem_traceNhdsSets_iff_mem_comap (hι : IsHausdorffCompactification ι) {y : Y} {S : Set X} :
    S ∈ traceNhdsSets ι y ↔ S ∈ Filter.comap ι (𝓝 y) := by
  refine ⟨fun ⟨U, hU, hUS⟩ ↦ hUS ▸ preimage_mem_comap hU, fun hS ↦ ?_⟩
  rcases mem_comap.mp hS with ⟨U, hU, hUS⟩
  refine ⟨U ∪ ι '' S, mem_of_superset hU Set.subset_union_left, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, hι.injective.eq_iff, exists_eq_right]
  exact ⟨fun h ↦ h.elim (fun hxU ↦ hUS hxU) id, Or.inr⟩

/-- **Injectivity of trace neighborhood collections**: for any Hausdorff compactification
$(Y, \iota)$ of $X$, the map $y \mapsto \Phi_\iota(y) \in \mathcal{P}(\mathcal{P}(X))$ is
injective. -/
theorem injective_traceNhdsSets (hι : IsHausdorffCompactification ι) :
    Function.Injective (traceNhdsSets ι) := by
  have := hι.t2Space
  intro y₁ y₂ hEq
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hy₁, hy₂, hdisj⟩ := t2_separation hne
  have hmem₁ : ι ⁻¹' U₁ ∈ traceNhdsSets ι y₁ := ⟨U₁, hU₁.mem_nhds hy₁, rfl⟩
  rw [hEq] at hmem₁
  rcases hmem₁ with ⟨W, hW_nhds, hW_eq⟩
  rcases mem_nhds_iff.mp hW_nhds with ⟨W₀, hW₀W, hW₀_open, hy₂W₀⟩
  rcases hι.denseRange.inter_open_nonempty (U₂ ∩ W₀) (hU₂.inter hW₀_open) ⟨y₂, hy₂, hy₂W₀⟩ with
    ⟨_, ⟨hxU₂, hxW₀⟩, x, rfl⟩
  have hxW : x ∈ ι ⁻¹' W := hW₀W hxW₀
  rw [hW_eq] at hxW
  exact Set.disjoint_left.mp hdisj hxW hxU₂

/-- Injectivity of `y ↦ Filter.comap ι (𝓝 y)` for any Hausdorff compactification $(Y, \iota)$. -/
theorem injective_comap_nhds (hι : IsHausdorffCompactification ι) :
    Function.Injective (fun y : Y ↦ Filter.comap ι (𝓝 y)) := by
  intro y₁ y₂ (hEq : Filter.comap ι (𝓝 y₁) = Filter.comap ι (𝓝 y₂))
  apply hι.injective_traceNhdsSets
  ext S; rw [hι.mem_traceNhdsSets_iff_mem_comap, hι.mem_traceNhdsSets_iff_mem_comap, hEq]

/-- **Universe-polymorphic cardinal bound**: $|Y| \le 2^{2^{|X|}}$ for any Hausdorff
compactification $(Y, \iota)$ of $X$. -/
theorem lift_cardinalMk_le (hι : IsHausdorffCompactification ι) :
    Cardinal.lift.{u, v} #Y ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.lift.{v, u} #X) := by
  have hinj := Cardinal.lift_mk_le_lift_mk_of_injective hι.injective_traceNhdsSets
  simpa [Cardinal.mk_set, Cardinal.lift_two_power] using hinj

/-- Continuous Stone--Čech extension `C(StoneCech X, Y)` of $\iota : X \to Y$. -/
noncomputable def stoneCechExtensionMap (hι : IsHausdorffCompactification ι) : C(StoneCech X, Y) :=
  have := hι.compactSpace; have := hι.t2Space
  ⟨stoneCechExtend hι.continuous, continuous_stoneCechExtend hι.continuous⟩

/-- The Stone--Čech extension `hι.stoneCechExtensionMap : C(StoneCech X, Y)` is a quotient map. -/
theorem isQuotientMap_stoneCechExtensionMap (hι : IsHausdorffCompactification ι) :
    Topology.IsQuotientMap hι.stoneCechExtensionMap := by
  have := hι.compactSpace; have := hι.t2Space; have := hι.t35Space
  exact .of_surjective_continuous
    (isHausdorffCompactification_stoneCechUnit.surjective_of_continuous_comp_eq hι
      hι.stoneCechExtensionMap.continuous (stoneCechExtend_extends hι.continuous))
    hι.stoneCechExtensionMap.continuous

/-- **Smallness / universe reduction**: any Hausdorff compactification $(Y, \iota)$ of
$X : \mathrm{Type}\ u$ (with $Y : \mathrm{Type}\ v$) descends to a bundled
`HausdorffCompactification X` in `Type u` via the kernel quotient of `hι.stoneCechExtensionMap`. -/
noncomputable def toHausdorffCompactification (hι : IsHausdorffCompactification ι) :
    HausdorffCompactification X :=
  HausdorffCompactification.ofIsHausdorffCompactification
    (hι.comp_homeomorph hι.isQuotientMap_stoneCechExtensionMap.homeomorph.symm)

/-- Canonical homeomorphism `hι.toHausdorffCompactification ≃ₜ Y` commuting with `emb` and `ι`. -/
noncomputable def toHausdorffCompactificationHomeomorph (hι : IsHausdorffCompactification ι) :
    hι.toHausdorffCompactification ≃ₜ Y := hι.isQuotientMap_stoneCechExtensionMap.homeomorph

@[simp, grind =] theorem toHausdorffCompactificationHomeomorph_emb
    (hι : IsHausdorffCompactification ι) (x : X) :
    hι.toHausdorffCompactificationHomeomorph (hι.toHausdorffCompactification.emb x) = ι x :=
  hι.isQuotientMap_stoneCechExtensionMap.homeomorph.apply_symm_apply (ι x)

@[simp] theorem toHausdorffCompactificationHomeomorph_symm_apply
    (hι : IsHausdorffCompactification ι) (x : X) :
    hι.toHausdorffCompactificationHomeomorph.symm (ι x) =
      hι.toHausdorffCompactification.emb x := rfl

/-- Every Hausdorff compactification $(Y, \iota)$ of $X : \mathrm{Type}\ u$ in any universe `Type v`
is homeomorphic under $X$ to a bundled `HausdorffCompactification X` in `Type u`. -/
theorem exists_hausdorffCompactification_homeomorph (hι : IsHausdorffCompactification ι) :
    ∃ (C : HausdorffCompactification X) (e : C ≃ₜ Y), ∀ x : X, e (C.emb x) = ι x :=
  ⟨hι.toHausdorffCompactification, hι.toHausdorffCompactificationHomeomorph,
    hι.toHausdorffCompactificationHomeomorph_emb⟩
end TraceAndCardinal
/-- **Same-universe cardinal bound**: $\#Y \le 2^{2^{\#X}}$ when $X, Y : \mathrm{Type}\ u$. -/
theorem cardinalMk_le {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : IsHausdorffCompactification ι) : #Y ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ #X) := by
  have hinj := Cardinal.mk_le_of_injective hι.injective_traceNhdsSets
  simpa [Cardinal.mk_set] using hinj

end IsHausdorffCompactification

/-- Cardinal bound `#C ≤ 2 ^ (2 ^ #X)` for any bundled `HausdorffCompactification` of $X$. -/
theorem HausdorffCompactification.cardinalMk_le {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) : #C ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ #X) :=
  C.isHausdorffCompactification_emb.cardinalMk_le

end CardinalAndReduction

end TopologicalSpace
