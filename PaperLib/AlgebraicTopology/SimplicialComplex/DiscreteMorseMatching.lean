module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
import Mathlib.Data.Finset.Grade

/-!
# Discrete Morse Matchings, Parity Cancellation, and Morse Collapsibility

Foundational theory of discrete Morse matchings on down-closed families of subsets and finite
subsets, single-element covering characterizations, combinatorial Alexander duality on finite
ground types, alternating-sign and parity cancellation under complete matchings, Euler
characteristic obstructions on augmented face families, and acyclic discrete Morse matchings
following Kozlov's combinatorial formulation, proved under standard Lean axioms.

## Main declarations

- `Set.IsDownClosed`, `Set.IsDownClosed.toLowerSet`, `LowerSet.isDownClosed_coe`,
  `Set.covBy_iff_exists_mem_sdiff_union`, `Set.covBy_iff_ncard_sdiff_eq_one`,
  `Set.eq_of_mem_inter_of_sdiff_singleton_covBy`, `Finset.IsDownClosed`,
  `Finset.IsDownClosed.toPreAbstractSimplicialComplex`, `PreAbstractSimplicialComplex.augFaces`,
  `Finset.alexanderDual`, `Finset.alexanderDual_alexanderDual`.
- `Set.IsCompleteMatching`, `Set.even_ncard_of_isCompleteMatching`, `Finset.IsCompleteMatching`,
  `Finset.coeSetEquiv`, `Finset.sum_neg_one_pow_card_eq_zero_of_isCompleteMatching`,
  `Finset.card_even_eq_card_odd_of_isCompleteMatching`, `Finset.even_card_of_isCompleteMatching`,
  `PreAbstractSimplicialComplex.reducedEulerChar_eq_zero_of_isCompleteMatching`,
  `PreAbstractSimplicialComplex.eulerChar_eq_one_of_isCompleteMatching`.
- `Set.IsAcyclicMatching`, `Set.isAcyclicMatching_iff_chain`, `Set.IsMorseCollapsible`,
  `Finset.IsAcyclicMatching`, `Finset.isAcyclicMatching_iff_chain`, `Finset.IsMorseCollapsible`,
  `Finset.isAcyclicMatching_iff_set`, `Finset.isMorseCollapsible_iff_set`,
  `PreAbstractSimplicialComplex.isMorseCollapsible_augFaces_point`.

## References

* Darij Grinberg, *The Elser nuclei sum revisited*, arXiv:2009.11527 (2020) (source licensed
  under CC0 1.0).
-/

public section

/-! ### 1. Down-closed families, set cover relations, augmented faces, and Alexander duality -/

namespace Set
section DownClosed
variable {E : Type*}

/-- A family `𝒜 : Set (Set E)` is down-closed if every subset of a member lies in `𝒜`. -/
def IsDownClosed (𝒜 : Set (Set E)) : Prop := ∀ ⦃P Q : Set E⦄, P ∈ 𝒜 → Q ⊆ P → Q ∈ 𝒜

theorem isDownClosed_def (𝒜 : Set (Set E)) :
    IsDownClosed 𝒜 ↔ ∀ ⦃P Q : Set E⦄, P ∈ 𝒜 → Q ⊆ P → Q ∈ 𝒜 := Iff.rfl

@[simp, grind =] theorem isDownClosed_iff {𝒜 : Set (Set E)} :
    IsDownClosed 𝒜 ↔ ∀ P Q : Set E, P ∈ 𝒜 → Q ⊆ P → Q ∈ 𝒜 := isDownClosed_def 𝒜

/-- Down-closure of `𝒜 : Set (Set E)` coincides with `IsLowerSet 𝒜`. -/
theorem isDownClosed_iff_isLowerSet {𝒜 : Set (Set E)} : IsDownClosed 𝒜 ↔ IsLowerSet 𝒜 :=
  ⟨fun h _ _ hQP hP ↦ h hP hQP, fun h _ _ hP hQP ↦ h hQP hP⟩

theorem IsDownClosed.isLowerSet {𝒜 : Set (Set E)} (h : IsDownClosed 𝒜) : IsLowerSet 𝒜 :=
  isDownClosed_iff_isLowerSet.mp h

theorem isDownClosed_empty : IsDownClosed (∅ : Set (Set E)) := fun _ _ hP _ ↦ False.elim hP

/-- Packages a down-closed family `𝒜 : Set (Set E)` as an element of `LowerSet (Set E)`. -/
def IsDownClosed.toLowerSet {𝒜 : Set (Set E)} (h : IsDownClosed 𝒜) : LowerSet (Set E) :=
  ⟨𝒜, h.isLowerSet⟩

theorem IsDownClosed.toLowerSet_def {𝒜 : Set (Set E)} (h : IsDownClosed 𝒜) :
    h.toLowerSet = ⟨𝒜, h.isLowerSet⟩ := by rfl

@[simp, grind =] theorem IsDownClosed.coe_toLowerSet {𝒜 : Set (Set E)} (h : IsDownClosed 𝒜) :
    (h.toLowerSet : Set (Set E)) = 𝒜 := by rfl

@[simp, grind =] theorem IsDownClosed.mem_toLowerSet_iff {𝒜 : Set (Set E)}
    (h : IsDownClosed 𝒜) {S : Set E} : S ∈ h.toLowerSet ↔ S ∈ 𝒜 := Iff.rfl
end DownClosed

section Cover
variable {E : Type*}

/-- Characterization of `A ⋖ B` on `Set E` via an element `b ∈ B \ A` with `B = A ∪ {b}`. -/
theorem covBy_iff_exists_mem_sdiff_union {A B : Set E} : A ⋖ B ↔ ∃ b ∈ B \ A, B = A ∪ {b} := by
  rw [Set.covBy_iff_exists_insert]; refine ⟨?_, ?_⟩
  · rintro ⟨b, hbA, rfl⟩; exact ⟨b, ⟨Set.mem_insert b A, hbA⟩, Set.union_singleton.symm⟩
  · rintro ⟨b, ⟨_, hbA⟩, rfl⟩; exact ⟨b, hbA, Set.union_singleton.symm⟩

/-- Characterization of `A ⋖ B` on `Set E` via `A ⊆ B` and `(B \ A).ncard = 1`. -/
theorem covBy_iff_ncard_sdiff_eq_one {A B : Set E} : A ⋖ B ↔ A ⊆ B ∧ (B \ A).ncard = 1 := by
  rw [covBy_iff_exists_mem_sdiff_union]
  refine ⟨fun ⟨b, ⟨_, hbA⟩, hB⟩ ↦ ?_, fun ⟨hAB, hcard⟩ ↦ ?_⟩
  · subst hB
    have hdiff : (A ∪ {b}) \ A = {b} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim (fun h ↦ absurd h hxA) id, fun hx ↦ ⟨Or.inr hx, hx ▸ hbA⟩⟩
    exact ⟨Set.subset_union_left, by rw [hdiff, Set.ncard_singleton]⟩
  · obtain ⟨b, hdiff⟩ := Set.ncard_eq_one.mp hcard
    exact ⟨b, hdiff ▸ Set.mem_singleton b, by rw [← hdiff, Set.union_sdiff_cancel hAB]⟩

/-- Deletion-cover rigidity: if `u ∈ X ∩ Y` and `X \ {u} ⋖ Y`, then `X = Y`. -/
theorem eq_of_mem_inter_of_sdiff_singleton_covBy {X Y : Set E} {u : E}
    (hu : u ∈ X ∩ Y) (hcov : X \ {u} ⋖ Y) : X = Y := by
  obtain ⟨b, _, rfl⟩ := covBy_iff_exists_mem_sdiff_union.mp hcov
  have hub : u = b := ((Set.mem_union u (X \ {u}) {b}).mp hu.2).elim
    (fun h ↦ absurd (Set.mem_singleton u) h.2) Set.mem_singleton_iff.mp
  rw [← hub, Set.sdiff_union_self,
    Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hu.1)]
end Cover
end Set

namespace LowerSet
/-- The underlying family of any `F : LowerSet (Set E)` is down-closed (`Set.IsDownClosed`). -/
theorem isDownClosed_coe {E : Type*} (F : LowerSet (Set E)) :
    Set.IsDownClosed (F : Set (Set E)) := fun _ _ hP hQP ↦ F.lower hQP hP
end LowerSet

namespace Finset
section DownClosedAndCover
variable {E : Type*}

/-- Deletion-cover rigidity on `Finset E`: if `u ∈ X ∩ Y` and `X \ {u} ⋖ Y`, then `X = Y`. -/
theorem eq_of_mem_inter_of_sdiff_singleton_covBy [DecidableEq E] {X Y : Finset E} {u : E}
    (hu : u ∈ X ∩ Y) (hcov : X \ {u} ⋖ Y) : X = Y :=
  Finset.coe_injective <| Set.eq_of_mem_inter_of_sdiff_singleton_covBy (u := u)
    (by simpa only [Finset.coe_inter] using Finset.mem_coe.mpr hu)
    (by simpa only [Finset.coe_sdiff, Finset.coe_singleton] using Finset.coe_covBy_coe.mpr hcov)

/-- Erase-cover rigidity on `Finset E`: if `u ∈ X`, `u ∈ Y`, and `X.erase u ⋖ Y`, then `X = Y`. -/
theorem eq_of_mem_of_erase_covBy [DecidableEq E] {X Y : Finset E} {u : E}
    (huX : u ∈ X) (huY : u ∈ Y) (hcov : X.erase u ⋖ Y) : X = Y :=
  eq_of_mem_inter_of_sdiff_singleton_covBy (Finset.mem_inter.mpr ⟨huX, huY⟩)
    (by rwa [Finset.sdiff_singleton_eq_erase])

/-- A finite family `𝒜 : Finset (Finset E)` is down-closed if subsets of members remain in `𝒜`. -/
def IsDownClosed (𝒜 : Finset (Finset E)) : Prop := ∀ ⦃P Q : Finset E⦄, P ∈ 𝒜 → Q ⊆ P → Q ∈ 𝒜

theorem isDownClosed_def (𝒜 : Finset (Finset E)) :
    IsDownClosed 𝒜 ↔ ∀ ⦃P Q : Finset E⦄, P ∈ 𝒜 → Q ⊆ P → Q ∈ 𝒜 := Iff.rfl

@[simp, grind =] theorem isDownClosed_iff {𝒜 : Finset (Finset E)} :
    IsDownClosed 𝒜 ↔ ∀ P Q : Finset E, P ∈ 𝒜 → Q ⊆ P → Q ∈ 𝒜 := isDownClosed_def 𝒜

theorem isDownClosed_empty : IsDownClosed (∅ : Finset (Finset E)) :=
  fun _ _ hP _ ↦ absurd hP (Finset.notMem_empty _)

/-- Coercing members of a down-closed `Finset (Finset E)` family to `Set E` preserves closure. -/
theorem IsDownClosed.isDownClosed_image_coe {𝒜 : Finset (Finset E)} (h : IsDownClosed 𝒜) :
    Set.IsDownClosed (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E))) := by
  rintro P Q ⟨σ, hσ, rfl⟩ hQP; have hQfin : Q.Finite := σ.finite_toSet.subset hQP
  exact ⟨hQfin.toFinset, h hσ (fun x hx ↦ Finset.mem_coe.mp (hQP (hQfin.mem_toFinset.mp hx))),
    hQfin.coe_toFinset⟩

/-- Down-closure of `𝒜 : Finset (Finset E)` matches down-closure of its `Set (Set E)` image. -/
theorem isDownClosed_iff_set {𝒜 : Finset (Finset E)} :
    IsDownClosed 𝒜 ↔ Set.IsDownClosed (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E))) := by
  refine ⟨IsDownClosed.isDownClosed_image_coe, fun h P Q hP hQP ↦ ?_⟩
  obtain ⟨σ, hσ, hσeq⟩ := h ⟨P, Finset.mem_coe.mpr hP, rfl⟩ (Finset.coe_subset.mpr hQP)
  exact Finset.coe_injective hσeq ▸ Finset.mem_coe.mp hσ

/-- Restricts a down-closed `𝒜 : Finset (Finset E)` to nonempty members as a precomplex. -/
def IsDownClosed.toPreAbstractSimplicialComplex {𝒜 : Finset (Finset E)} (h : IsDownClosed 𝒜) :
    PreAbstractSimplicialComplex E where
  faces := {σ : Finset E | σ.Nonempty ∧ σ ∈ 𝒜}
  isRelLowerSet_faces :=
    fun _ ⟨hσne, hσ𝒜⟩ ↦ ⟨hσne, fun _ hτσ hτne ↦ ⟨hτne, isDownClosed_iff.mp h _ _ hσ𝒜 hτσ⟩⟩

theorem IsDownClosed.toPreAbstractSimplicialComplex_def {𝒜 : Finset (Finset E)}
    (h : IsDownClosed 𝒜) :
    h.toPreAbstractSimplicialComplex =
      { faces := {σ : Finset E | σ.Nonempty ∧ σ ∈ 𝒜}
        isRelLowerSet_faces := fun _ ⟨hσne, hσ𝒜⟩ ↦
          ⟨hσne, fun _ hτσ hτne ↦ ⟨hτne, isDownClosed_iff.mp h _ _ hσ𝒜 hτσ⟩⟩ } := by rfl

@[simp, grind =] theorem IsDownClosed.mem_toPreAbstractSimplicialComplex_iff
    {𝒜 : Finset (Finset E)} (h : IsDownClosed 𝒜) {σ : Finset E} :
    σ ∈ h.toPreAbstractSimplicialComplex ↔ σ.Nonempty ∧ σ ∈ 𝒜 := Iff.rfl

theorem IsDownClosed.faces_finite_toPreAbstractSimplicialComplex {𝒜 : Finset (Finset E)}
    (h : IsDownClosed 𝒜) : h.toPreAbstractSimplicialComplex.faces.Finite :=
  𝒜.finite_toSet.subset fun _ hσ ↦ Finset.mem_coe.mpr hσ.2
end DownClosedAndCover
end Finset

namespace PreAbstractSimplicialComplex
section AugFaces
variable {E : Type*}

/-- Augmented face finset `K.augFaces hfin = insert ∅ hfin.toFinset` of finite-face `K`. -/
noncomputable def augFaces [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    (hfin : K.faces.Finite) : Finset (Finset E) := insert ∅ hfin.toFinset

theorem augFaces_def [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    (hfin : K.faces.Finite) : K.augFaces hfin = insert ∅ hfin.toFinset := by rfl

@[simp, grind =] theorem mem_augFaces_iff [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    {hfin : K.faces.Finite} {σ : Finset E} : σ ∈ K.augFaces hfin ↔ σ = ∅ ∨ σ ∈ K := by
  rw [augFaces_def, Finset.mem_insert, Set.Finite.mem_toFinset]; rfl

theorem empty_mem_augFaces [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    (hfin : K.faces.Finite) : (∅ : Finset E) ∈ K.augFaces hfin :=
  mem_augFaces_iff.mpr (Or.inl rfl)

theorem mem_augFaces_of_mem [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    (hfin : K.faces.Finite) {σ : Finset E} (hσ : σ ∈ K) : σ ∈ K.augFaces hfin :=
  mem_augFaces_iff.mpr (Or.inr hσ)

/-- A finset `σ` lies in `K.augFaces hfin` iff `(σ : Set E) ∈ K.faceIdeal`. -/
theorem mem_augFaces_iff_coe_mem_faceIdeal [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    {hfin : K.faces.Finite} {σ : Finset E} :
    σ ∈ K.augFaces hfin ↔ (σ : Set E) ∈ K.faceIdeal := by
  rw [mem_augFaces_iff, coe_mem_faceIdeal_iff]

/-- Cardinality of `K.augFaces hfin` equals `hfin.toFinset.card + 1`. -/
theorem card_augFaces [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    (hfin : K.faces.Finite) : (K.augFaces hfin).card = hfin.toFinset.card + 1 := by
  have hnot : (∅ : Finset E) ∉ hfin.toFinset := fun h ↦
    (K.isRelLowerSet_faces (hfin.mem_toFinset.mp h)).1.ne_empty rfl
  rw [augFaces_def, Finset.card_insert_of_notMem hnot]

/-- The augmented face finset `K.augFaces hfin` of any finite-face precomplex is down-closed. -/
theorem isDownClosed_augFaces [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    (hfin : K.faces.Finite) : Finset.IsDownClosed (K.augFaces hfin) := by
  intro P Q hP hQP; rw [mem_augFaces_iff] at hP ⊢
  exact hP.elim (fun h0 ↦ Or.inl (Finset.subset_empty.mp (h0 ▸ hQP))) fun hPK ↦
    Q.eq_empty_or_nonempty.elim Or.inl fun hQne ↦ Or.inr ((K.isRelLowerSet_faces hPK).2 hQP hQne)
end AugFaces
end PreAbstractSimplicialComplex

namespace Finset
section AlexanderDual
variable {E : Type*}

/-- For down-closed `𝒜` with `∅ ∈ 𝒜`, `augFaces` of `h.toPreAbstractSimplicialComplex` is `𝒜`. -/
theorem IsDownClosed.augFaces_toPreAbstractSimplicialComplex [DecidableEq E]
    {𝒜 : Finset (Finset E)} (h : IsDownClosed 𝒜) (hempty : ∅ ∈ 𝒜) :
    h.toPreAbstractSimplicialComplex.augFaces h.faces_finite_toPreAbstractSimplicialComplex =
      𝒜 := by
  ext σ; rw [PreAbstractSimplicialComplex.mem_augFaces_iff]
  rw [h.mem_toPreAbstractSimplicialComplex_iff]
  exact ⟨fun hσ ↦ hσ.elim (fun h0 ↦ h0 ▸ hempty) And.right,
    fun hσ ↦ σ.eq_empty_or_nonempty.elim Or.inl fun hne ↦ Or.inr ⟨hne, hσ⟩⟩

/-- Combinatorial Alexander dual `{F : Finset E | Fᶜ ∉ 𝒜}` on a finite ground type `E`. -/
def alexanderDual [Fintype E] [DecidableEq E] (𝒜 : Finset (Finset E)) : Finset (Finset E) :=
  Finset.univ.filter fun F ↦ Fᶜ ∉ 𝒜

theorem alexanderDual_def [Fintype E] [DecidableEq E] (𝒜 : Finset (Finset E)) :
    alexanderDual 𝒜 = Finset.univ.filter fun F ↦ Fᶜ ∉ 𝒜 := by rfl

@[simp, grind =] theorem mem_alexanderDual_iff [Fintype E] [DecidableEq E]
    {𝒜 : Finset (Finset E)} {F : Finset E} : F ∈ alexanderDual 𝒜 ↔ Fᶜ ∉ 𝒜 := by
  rw [alexanderDual_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ F)

/-- The combinatorial Alexander dual of a down-closed `𝒜 : Finset (Finset E)` is down-closed. -/
theorem isDownClosed_alexanderDual [Fintype E] [DecidableEq E] {𝒜 : Finset (Finset E)}
    (h𝒜 : IsDownClosed 𝒜) : IsDownClosed (alexanderDual 𝒜) := fun P Q hP hQP ↦ by
  rw [mem_alexanderDual_iff] at hP ⊢
  exact fun hQ ↦ hP (h𝒜 hQ (Finset.compl_subset_compl.mpr hQP))

/-- Alexander biduality on `Finset (Finset E)`: `alexanderDual (alexanderDual 𝒜) = 𝒜`. -/
@[simp] theorem alexanderDual_alexanderDual [Fintype E] [DecidableEq E]
    (𝒜 : Finset (Finset E)) : alexanderDual (alexanderDual 𝒜) = 𝒜 := by ext F; simp [compl_compl]

/-- Membership compatibility between `Finset.alexanderDual` and `LowerSet.alexanderDual`. -/
theorem mem_alexanderDual_iff_mem_lowerSet_alexanderDual [Fintype E] [DecidableEq E]
    {𝒜 : Finset (Finset E)} (h𝒜 : IsDownClosed 𝒜) {F : Finset E} :
    F ∈ alexanderDual 𝒜 ↔ (F : Set E) ∈ (h𝒜.isDownClosed_image_coe.toLowerSet).alexanderDual := by
  rw [mem_alexanderDual_iff, LowerSet.mem_alexanderDual_iff, Set.IsDownClosed.mem_toLowerSet_iff]
  refine ⟨fun hnot ⟨G, hG, hGeq⟩ ↦ ?_, fun hnot hmem ↦ hnot ⟨Fᶜ, hmem, Finset.coe_compl F⟩⟩
  exact hnot (Finset.coe_injective (hGeq.trans (Finset.coe_compl F).symm) ▸ Finset.mem_coe.mp hG)

/-- Set-image compatibility between `Finset.alexanderDual` and `LowerSet.alexanderDual`. -/
theorem image_coe_alexanderDual [Fintype E] [DecidableEq E] {𝒜 : Finset (Finset E)}
    (h𝒜 : IsDownClosed 𝒜) :
    (((↑) : Finset E → Set E) '' (alexanderDual 𝒜 : Set (Finset E))) =
      ((h𝒜.isDownClosed_image_coe.toLowerSet).alexanderDual : Set (Set E)) := by
  classical
  ext S; simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨F, hF, hFS⟩ ↦
      hFS ▸ (mem_alexanderDual_iff_mem_lowerSet_alexanderDual h𝒜).mp (Finset.mem_coe.mp hF),
    fun hS ↦ ⟨S.toFinset, Finset.mem_coe.mpr
      ((mem_alexanderDual_iff_mem_lowerSet_alexanderDual h𝒜).mpr ?_), S.coe_toFinset⟩⟩
  simpa only [Set.coe_toFinset] using hS
end AlexanderDual
end Finset

/-! ### 2. Complete matchings, parity cancellation, and Euler characteristic -/

namespace Set
section CompleteMatching
variable {E : Type*}

/-- Involutive cover matching `μ : 𝒜 → 𝒜` on `𝒜 : Set (Set E)`. -/
def IsCompleteMatching (𝒜 : Set (Set E)) (μ : 𝒜 → 𝒜) : Prop :=
  Function.Involutive μ ∧ ∀ F : 𝒜, (μ F : Set E) ⋖ (F : Set E) ∨ (F : Set E) ⋖ (μ F : Set E)

theorem isCompleteMatching_def (𝒜 : Set (Set E)) (μ : 𝒜 → 𝒜) :
    IsCompleteMatching 𝒜 μ ↔ Function.Involutive μ ∧
      ∀ F : 𝒜, (μ F : Set E) ⋖ (F : Set E) ∨ (F : Set E) ⋖ (μ F : Set E) := Iff.rfl

@[simp, grind =] theorem isCompleteMatching_iff {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜} :
    IsCompleteMatching 𝒜 μ ↔ Function.Involutive μ ∧
      ∀ F : 𝒜, (μ F : Set E) ⋖ (F : Set E) ∨ (F : Set E) ⋖ (μ F : Set E) :=
  isCompleteMatching_def 𝒜 μ

/-- A complete matching on `Set (Set E)` has no fixed points. -/
theorem IsCompleteMatching.ne_self {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜}
    (h : IsCompleteMatching 𝒜 μ) (F : 𝒜) : μ F ≠ F := fun hEq ↦ by
  rcases h.2 F with hcov | hcov <;> { rw [hEq] at hcov; exact hcov.ne rfl }

/-- Any finite family `𝒜 : Set (Set E)` admitting a complete matching has even cardinality. -/
theorem even_ncard_of_isCompleteMatching {𝒜 : Set (Set E)} (h𝒜 : 𝒜.Finite) {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteMatching 𝒜 μ) : Even 𝒜.ncard := by
  let := h𝒜.fintype
  let e : 𝒜 ≃ Fin (Fintype.card 𝒜) := Fintype.equivFin 𝒜
  let sgn : 𝒜 → ℤ := fun x ↦ if e x < e (μ x) then 1 else -1
  have hsgn_sum : ∑ x : 𝒜, sgn x = 0 := by
    refine Finset.sum_involution (fun x _ ↦ μ x) (fun x _ ↦ ?_)
      (fun x _ _ ↦ hμ.ne_self x) (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ hμ.1 x)
    have hlt_or : e x < e (μ x) ∨ e (μ x) < e x :=
      lt_or_gt_of_ne (e.injective.ne (hμ.ne_self x).symm)
    simp only [sgn, hμ.1 x]; split_ifs <;> omega
  have heven : Even (∑ x : 𝒜, ((1 : ℤ) - sgn x)) := by
    refine Finset.even_sum _ fun x _ ↦ ?_
    dsimp only [sgn]; split_ifs
    · exact Even.zero
    · exact ⟨1, by ring⟩
  have hcard : (Fintype.card 𝒜 : ℤ) = ∑ x : 𝒜, ((1 : ℤ) - sgn x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hsgn_sum, sub_zero]
  rw [Set.ncard_eq_toFinset_card 𝒜 h𝒜, Set.Finite.card_toFinset, ← Int.even_natCast, hcard]
  exact heven
end CompleteMatching
end Set

namespace Finset
section CompleteMatching
variable {E : Type*}

/-- Involutive cover matching `μ : 𝒜 → 𝒜` on `𝒜 : Finset (Finset E)`. -/
def IsCompleteMatching (𝒜 : Finset (Finset E)) (μ : 𝒜 → 𝒜) : Prop :=
  Function.Involutive μ ∧
    ∀ F : 𝒜, (μ F : Finset E) ⋖ (F : Finset E) ∨ (F : Finset E) ⋖ (μ F : Finset E)

theorem isCompleteMatching_def (𝒜 : Finset (Finset E)) (μ : 𝒜 → 𝒜) :
    IsCompleteMatching 𝒜 μ ↔ Function.Involutive μ ∧
      ∀ F : 𝒜, (μ F : Finset E) ⋖ (F : Finset E) ∨ (F : Finset E) ⋖ (μ F : Finset E) := Iff.rfl

@[simp, grind =] theorem isCompleteMatching_iff {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} :
    IsCompleteMatching 𝒜 μ ↔ Function.Involutive μ ∧
      ∀ F : 𝒜, (μ F : Finset E) ⋖ (F : Finset E) ∨ (F : Finset E) ⋖ (μ F : Finset E) :=
  isCompleteMatching_def 𝒜 μ

/-- A complete matching on `Finset (Finset E)` has no fixed points. -/
theorem IsCompleteMatching.ne_self {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜}
    (h : IsCompleteMatching 𝒜 μ) (F : 𝒜) : μ F ≠ F := fun hEq ↦ by
  rcases h.2 F with hcov | hcov <;> { rw [hEq] at hcov; exact hcov.ne rfl }

/-- Equivalence between `𝒜 : Finset (Finset E)` and its coercion image in `Set (Set E)`. -/
noncomputable def coeSetEquiv (𝒜 : Finset (Finset E)) :
    𝒜 ≃ (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E))) where
  toFun F := ⟨(F.val : Set E), ⟨F.val, Finset.mem_coe.mpr F.property, rfl⟩⟩
  invFun S := ⟨S.property.choose, Finset.mem_coe.mp S.property.choose_spec.1⟩
  left_inv F := Subtype.ext (Finset.coe_injective
    (⟨F.val, Finset.mem_coe.mpr F.property, rfl⟩ :
      ∃ σ ∈ (𝒜 : Set (Finset E)), (σ : Set E) = (F.val : Set E)).choose_spec.2)
  right_inv S := Subtype.ext S.property.choose_spec.2

theorem coeSetEquiv_def (𝒜 : Finset (Finset E)) :
    coeSetEquiv 𝒜 =
      { toFun := fun F ↦ ⟨(F.val : Set E), ⟨F.val, Finset.mem_coe.mpr F.property, rfl⟩⟩
        invFun := fun S ↦ ⟨S.property.choose, Finset.mem_coe.mp S.property.choose_spec.1⟩
        left_inv := fun F ↦ Subtype.ext (Finset.coe_injective
          (⟨F.val, Finset.mem_coe.mpr F.property, rfl⟩ :
            ∃ σ ∈ (𝒜 : Set (Finset E)), (σ : Set E) = (F.val : Set E)).choose_spec.2)
        right_inv := fun S ↦ Subtype.ext S.property.choose_spec.2 } := by rfl

@[simp, grind =] theorem coeSetEquiv_apply_coe (𝒜 : Finset (Finset E)) (F : 𝒜) :
    ((coeSetEquiv 𝒜 F : (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E)))) : Set E) =
      (F.val : Set E) := by rfl

@[simp, grind =] theorem coeSetEquiv_symm_coe (𝒜 : Finset (Finset E))
    (S : (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E)))) :
    (((coeSetEquiv 𝒜).symm S : Finset E) : Set E) = (S : Set E) := S.property.choose_spec.2

/-- Set-coercion conjugacy characterization of `Finset.IsCompleteMatching`. -/
theorem isCompleteMatching_iff_set {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} :
    IsCompleteMatching 𝒜 μ ↔
      Set.IsCompleteMatching (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E)))
        (fun S ↦ coeSetEquiv 𝒜 (μ ((coeSetEquiv 𝒜).symm S))) := by
  rw [isCompleteMatching_iff, Set.isCompleteMatching_iff]
  refine ⟨fun ⟨hinv, hcov⟩ ↦ ⟨fun S ↦ by simp [hinv _], fun S ↦ ?_⟩,
    fun ⟨hinv, hcov⟩ ↦ ⟨fun F ↦ (coeSetEquiv 𝒜).injective (by simpa using hinv (coeSetEquiv 𝒜 F)),
      fun F ↦ ?_⟩⟩
  · simpa only [← Finset.coe_covBy_coe, coeSetEquiv_apply_coe, coeSetEquiv_symm_coe] using
      hcov ((coeSetEquiv 𝒜).symm S)
  · simpa only [← Finset.coe_covBy_coe, coeSetEquiv_apply_coe, Equiv.symm_apply_apply] using
      hcov (coeSetEquiv 𝒜 F)

/-- Alternating-sign cancellation `∑ F ∈ 𝒜, (-1 : ℤ) ^ F.card = 0` under a complete matching. -/
theorem sum_neg_one_pow_card_eq_zero_of_isCompleteMatching {𝒜 : Finset (Finset E)}
    {μ : 𝒜 → 𝒜} (hμ : IsCompleteMatching 𝒜 μ) : ∑ F ∈ 𝒜, (-1 : ℤ) ^ F.card = 0 := by
  refine Finset.sum_involution (fun F hF ↦ (μ ⟨F, hF⟩ : Finset E)) (fun F hF ↦ ?_)
    (fun F hF _ ↦ Subtype.val_injective.ne (hμ.ne_self ⟨F, hF⟩)) (fun F hF ↦ (μ ⟨F, hF⟩).property)
    (fun F hF ↦ congrArg Subtype.val (hμ.1 ⟨F, hF⟩))
  rcases hμ.2 ⟨F, hF⟩ with hcov | hcov <;>
    { rw [← Nat.covBy_iff_add_one_eq.mp hcov.card_finset, pow_succ]; ring }

/-- Even-cardinality and odd-cardinality face counts coincide under a complete matching. -/
theorem card_even_eq_card_odd_of_isCompleteMatching {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteMatching 𝒜 μ) :
    (𝒜.filter fun F ↦ Even F.card).card = (𝒜.filter fun F ↦ Odd F.card).card := by
  have hsum := sum_neg_one_pow_card_eq_zero_of_isCompleteMatching hμ
  rw [← Finset.sum_filter_add_sum_filter_not 𝒜 (fun F ↦ Even F.card)] at hsum
  have heven : ∑ F ∈ 𝒜.filter (fun F ↦ Even F.card), (-1 : ℤ) ^ F.card =
      ((𝒜.filter fun F ↦ Even F.card).card : ℤ) := by
    rw [Finset.sum_congr rfl fun F hF ↦ (Finset.mem_filter.mp hF).2.neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hflt : 𝒜.filter (fun F ↦ ¬ Even F.card) = 𝒜.filter (fun F ↦ Odd F.card) :=
    Finset.filter_congr fun F _ ↦ Nat.not_even_iff_odd
  have hodd : ∑ F ∈ 𝒜.filter (fun F ↦ ¬ Even F.card), (-1 : ℤ) ^ F.card =
      - ((𝒜.filter fun F ↦ Odd F.card).card : ℤ) := by
    rw [hflt, Finset.sum_congr rfl fun F hF ↦ (Finset.mem_filter.mp hF).2.neg_one_pow,
      Finset.sum_const, nsmul_eq_mul]; ring
  rw [heven, hodd] at hsum; omega

/-- Every `𝒜 : Finset (Finset E)` admitting a complete matching has even cardinality. -/
theorem even_card_of_isCompleteMatching {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteMatching 𝒜 μ) : Even 𝒜.card := by
  have hsum := sum_neg_one_pow_card_eq_zero_of_isCompleteMatching hμ
  have heven : Even (∑ F ∈ 𝒜, ((1 : ℤ) - (-1 : ℤ) ^ F.card)) :=
    Finset.even_sum _ fun F _ ↦ (neg_one_pow_eq_or ℤ F.card).elim
      (fun h ↦ by rw [h, sub_self]; exact Even.zero) (fun h ↦ ⟨1, by rw [h]; ring⟩)
  have hcard : (𝒜.card : ℤ) = ∑ F ∈ 𝒜, ((1 : ℤ) - (-1 : ℤ) ^ F.card) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, sub_zero]
  rw [← Int.even_natCast, hcard]; exact heven
end CompleteMatching
end Finset

namespace PreAbstractSimplicialComplex
section CompleteMatchingEuler
variable {E : Type*}
/-- Any finite-face precomplex with a complete matching on `K.augFaces hfin` satisfies `K ≠ ⊥`. -/
theorem ne_bot_of_isCompleteMatching_augFaces [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} (hfin : K.faces.Finite)
    {μ : K.augFaces hfin → K.augFaces hfin}
    (hμ : Finset.IsCompleteMatching (K.augFaces hfin) μ) : K ≠ ⊥ := fun hbot ↦ by
  let x : K.augFaces hfin := μ ⟨∅, empty_mem_augFaces hfin⟩
  rcases hμ.2 ⟨∅, empty_mem_augFaces hfin⟩ with hcov | hcov
  · exact not_lt_bot hcov.lt
  · exact (mem_augFaces_iff.mp x.property).elim hcov.ne.symm
      fun hxK ↦ (hbot ▸ hxK : (x : Finset E) ∈ (⊥ : PreAbstractSimplicialComplex E))

/-- A complete matching on `K.augFaces hfin` forces `K.reducedEulerChar = 0`. -/
theorem reducedEulerChar_eq_zero_of_isCompleteMatching [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} (hfin : K.faces.Finite)
    {μ : K.augFaces hfin → K.augFaces hfin}
    (hμ : Finset.IsCompleteMatching (K.augFaces hfin) μ) : K.reducedEulerChar = 0 := by
  have hsum := Finset.sum_neg_one_pow_card_eq_zero_of_isCompleteMatching hμ
  have hnot : (∅ : Finset E) ∉ hfin.toFinset := fun h ↦
    (K.isRelLowerSet_faces (hfin.mem_toFinset.mp h)).1.ne_empty rfl
  rw [augFaces_def, Finset.sum_insert hnot, Finset.card_empty, pow_zero] at hsum
  have hfaces : ∑ σ ∈ hfin.toFinset, (-1 : ℤ) ^ σ.card = - K.eulerChar := by
    rw [eulerChar_eq_sum_toFinset hfin, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [pow_succ]; ring
  rw [hfaces] at hsum; rw [reducedEulerChar_def]; omega

/-- Finite-face precomplexes with a complete matching on `augFaces` have `eulerChar = 1`. -/
theorem eulerChar_eq_one_of_isCompleteMatching [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} (hfin : K.faces.Finite)
    {μ : K.augFaces hfin → K.augFaces hfin}
    (hμ : Finset.IsCompleteMatching (K.augFaces hfin) μ) : K.eulerChar = 1 := by
  have hred := reducedEulerChar_eq_zero_of_isCompleteMatching hfin hμ
  rw [reducedEulerChar_def] at hred; omega
end CompleteMatchingEuler
end PreAbstractSimplicialComplex

/-! ### 3. Acyclic discrete Morse matchings and Morse collapsibility -/

private theorem forall_mod_succ_iff_chain {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Fin n → Prop) :
    (∀ i : Fin n, P i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) ↔
      (∀ (i : ℕ) (hi : i + 1 < n), P ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) ∧
        P ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ ⟨0, by omega⟩ := by
  have hpos : 0 < n := by omega
  have hsub : n - 1 < n := Nat.sub_lt hpos Nat.one_pos
  refine ⟨fun hcyc ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hstep, hwrap⟩ i ↦ ?_⟩
  · rw [show (⟨i + 1, hi⟩ : Fin n) = ⟨(i + 1) % n, Nat.mod_lt _ hpos⟩ from
      Fin.ext (Nat.mod_eq_of_lt hi).symm]
    exact hcyc ⟨i, Nat.lt_of_succ_lt hi⟩
  · rw [show (⟨0, hpos⟩ : Fin n) = ⟨((n - 1) + 1) % n, Nat.mod_lt _ hpos⟩ from
      Fin.ext (by dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])]
    exact hcyc ⟨n - 1, hsub⟩
  · by_cases hi : i.val + 1 < n
    · rw [show (⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = ⟨i.val + 1, hi⟩ from
        Fin.ext (Nat.mod_eq_of_lt hi)]
      exact hstep i.val hi
    · have hi_eq : i.val = n - 1 := by have := i.isLt; omega
      rw [show (⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = ⟨0, hpos⟩ from
        Fin.ext (by dsimp; rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]),
        show i = ⟨n - 1, hsub⟩ from Fin.ext hi_eq]
      exact hwrap

namespace Set
section Acyclic
variable {E : Type*}

/-- Complete matching `μ` on `𝒜 : Set (Set E)` admitting no injective alternating cycle. -/
def IsAcyclicMatching (𝒜 : Set (Set E)) (μ : 𝒜 → 𝒜) : Prop :=
  IsCompleteMatching 𝒜 μ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜), Function.Injective B →
    (∀ i : Fin n, (μ (B i) : Set E) ⋖ (B i : Set E)) →
    (∀ i : Fin n, (μ (B i) : Set E) ⋖ (B ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Set E)) →
    False

theorem isAcyclicMatching_def (𝒜 : Set (Set E)) (μ : 𝒜 → 𝒜) :
    IsAcyclicMatching 𝒜 μ ↔ IsCompleteMatching 𝒜 μ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜),
      Function.Injective B → (∀ i : Fin n, (μ (B i) : Set E) ⋖ (B i : Set E)) →
      (∀ i : Fin n, (μ (B i) : Set E) ⋖ (B ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Set E)) →
      False := Iff.rfl

@[simp, grind =] theorem isAcyclicMatching_iff {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜} :
    IsAcyclicMatching 𝒜 μ ↔ IsCompleteMatching 𝒜 μ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜),
      Function.Injective B → (∀ i : Fin n, (μ (B i) : Set E) ⋖ (B i : Set E)) →
      (∀ i : Fin n, (μ (B i) : Set E) ⋖ (B ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Set E)) →
      False := isAcyclicMatching_def 𝒜 μ

/-- Split-chain characterization of `Set.IsAcyclicMatching`. -/
theorem isAcyclicMatching_iff_chain {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜} :
    IsAcyclicMatching 𝒜 μ ↔ IsCompleteMatching 𝒜 μ ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜), Function.Injective B →
        (∀ i : Fin n, (μ (B i) : Set E) ⋖ (B i : Set E)) →
        (∀ (i : ℕ) (hi : i + 1 < n),
          (μ (B ⟨i, Nat.lt_of_succ_lt hi⟩) : Set E) ⋖ (B ⟨i + 1, hi⟩ : Set E)) →
        (μ (B ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) : Set E) ⋖
          (B ⟨0, by omega⟩ : Set E) → False := by
  rw [isAcyclicMatching_iff]; refine and_congr_right' (forall₅_congr fun n hn B _ _ ↦ ?_)
  rw [forall_mod_succ_iff_chain hn (fun i j ↦ (μ (B i) : Set E) ⋖ (B j : Set E)), and_imp]

/-- A family `𝒜 : Set (Set E)` is Morse-collapsible if down-closed with an acyclic matching. -/
def IsMorseCollapsible (𝒜 : Set (Set E)) : Prop :=
  IsDownClosed 𝒜 ∧ ∃ μ : 𝒜 → 𝒜, IsAcyclicMatching 𝒜 μ

theorem isMorseCollapsible_def (𝒜 : Set (Set E)) :
    IsMorseCollapsible 𝒜 ↔ IsDownClosed 𝒜 ∧ ∃ μ : 𝒜 → 𝒜, IsAcyclicMatching 𝒜 μ := Iff.rfl

@[simp, grind =] theorem isMorseCollapsible_iff {𝒜 : Set (Set E)} :
    IsMorseCollapsible 𝒜 ↔ IsDownClosed 𝒜 ∧ ∃ μ : 𝒜 → 𝒜, IsAcyclicMatching 𝒜 μ :=
  isMorseCollapsible_def 𝒜

/-- The empty family `∅ : Set (Set E)` is Morse-collapsible via the empty matching. -/
theorem isMorseCollapsible_empty : IsMorseCollapsible (∅ : Set (Set E)) :=
  ⟨isDownClosed_empty, id, ⟨⟨fun x ↦ False.elim x.property, fun x ↦ False.elim x.property⟩,
    fun _ hn B _ _ _ ↦ False.elim (B ⟨0, by omega⟩).property⟩⟩
end Acyclic
end Set

namespace Finset
section Acyclic
variable {E : Type*}

/-- Complete matching `μ` on `𝒜 : Finset (Finset E)` admitting no injective alternating cycle. -/
def IsAcyclicMatching (𝒜 : Finset (Finset E)) (μ : 𝒜 → 𝒜) : Prop :=
  IsCompleteMatching 𝒜 μ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜), Function.Injective B →
    (∀ i : Fin n, (μ (B i) : Finset E) ⋖ (B i : Finset E)) →
    (∀ i : Fin n,
      (μ (B i) : Finset E) ⋖ (B ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Finset E)) →
    False

theorem isAcyclicMatching_def (𝒜 : Finset (Finset E)) (μ : 𝒜 → 𝒜) :
    IsAcyclicMatching 𝒜 μ ↔ IsCompleteMatching 𝒜 μ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜),
      Function.Injective B → (∀ i : Fin n, (μ (B i) : Finset E) ⋖ (B i : Finset E)) →
      (∀ i : Fin n,
        (μ (B i) : Finset E) ⋖ (B ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Finset E)) →
      False := Iff.rfl

@[simp, grind =] theorem isAcyclicMatching_iff {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} :
    IsAcyclicMatching 𝒜 μ ↔ IsCompleteMatching 𝒜 μ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜),
      Function.Injective B → (∀ i : Fin n, (μ (B i) : Finset E) ⋖ (B i : Finset E)) →
      (∀ i : Fin n,
        (μ (B i) : Finset E) ⋖ (B ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Finset E)) →
      False := isAcyclicMatching_def 𝒜 μ

/-- Split-chain characterization of `Finset.IsAcyclicMatching`. -/
theorem isAcyclicMatching_iff_chain {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} :
    IsAcyclicMatching 𝒜 μ ↔ IsCompleteMatching 𝒜 μ ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (B : Fin n → 𝒜), Function.Injective B →
        (∀ i : Fin n, (μ (B i) : Finset E) ⋖ (B i : Finset E)) →
        (∀ (i : ℕ) (hi : i + 1 < n),
          (μ (B ⟨i, Nat.lt_of_succ_lt hi⟩) : Finset E) ⋖ (B ⟨i + 1, hi⟩ : Finset E)) →
        (μ (B ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) : Finset E) ⋖
          (B ⟨0, by omega⟩ : Finset E) → False := by
  rw [isAcyclicMatching_iff]; refine and_congr_right' (forall₅_congr fun n hn B _ _ ↦ ?_)
  rw [forall_mod_succ_iff_chain hn (fun i j ↦ (μ (B i) : Finset E) ⋖ (B j : Finset E)), and_imp]

/-- A finite family `𝒜 : Finset (Finset E)` is Morse-collapsible if down-closed and acyclic. -/
def IsMorseCollapsible (𝒜 : Finset (Finset E)) : Prop :=
  IsDownClosed 𝒜 ∧ ∃ μ : 𝒜 → 𝒜, IsAcyclicMatching 𝒜 μ

theorem isMorseCollapsible_def (𝒜 : Finset (Finset E)) :
    IsMorseCollapsible 𝒜 ↔ IsDownClosed 𝒜 ∧ ∃ μ : 𝒜 → 𝒜, IsAcyclicMatching 𝒜 μ := Iff.rfl

@[simp, grind =] theorem isMorseCollapsible_iff {𝒜 : Finset (Finset E)} :
    IsMorseCollapsible 𝒜 ↔ IsDownClosed 𝒜 ∧ ∃ μ : 𝒜 → 𝒜, IsAcyclicMatching 𝒜 μ :=
  isMorseCollapsible_def 𝒜

/-- The empty finite family `∅ : Finset (Finset E)` is Morse-collapsible. -/
theorem isMorseCollapsible_empty : IsMorseCollapsible (∅ : Finset (Finset E)) :=
  ⟨isDownClosed_empty, id, ⟨⟨fun x ↦ absurd x.property (Finset.notMem_empty _),
    fun x ↦ absurd x.property (Finset.notMem_empty _)⟩,
    fun _ hn B _ _ _ ↦ absurd (B ⟨0, by omega⟩).property (Finset.notMem_empty _)⟩⟩

/-- Set-coercion conjugacy characterization of `Finset.IsAcyclicMatching`. -/
theorem isAcyclicMatching_iff_set {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} :
    IsAcyclicMatching 𝒜 μ ↔
      Set.IsAcyclicMatching (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E)))
        (fun S ↦ coeSetEquiv 𝒜 (μ ((coeSetEquiv 𝒜).symm S))) := by
  rw [isAcyclicMatching_iff, Set.isAcyclicMatching_iff, isCompleteMatching_iff_set]
  refine and_congr_right' ⟨fun h n hn B hB_inj hB_up hB_cyc ↦
      h n hn (fun i ↦ (coeSetEquiv 𝒜).symm (B i)) ((coeSetEquiv 𝒜).symm.injective.comp hB_inj)
        (fun i ↦ by simpa only [← Finset.coe_covBy_coe, coeSetEquiv_apply_coe,
          coeSetEquiv_symm_coe] using hB_up i)
        (fun i ↦ by simpa only [← Finset.coe_covBy_coe, coeSetEquiv_apply_coe,
          coeSetEquiv_symm_coe] using hB_cyc i),
    fun h n hn B hB_inj hB_up hB_cyc ↦
      h n hn (fun i ↦ coeSetEquiv 𝒜 (B i)) ((coeSetEquiv 𝒜).injective.comp hB_inj)
        (fun i ↦ by simpa only [← Finset.coe_covBy_coe, coeSetEquiv_apply_coe,
          Equiv.symm_apply_apply] using hB_up i)
        (fun i ↦ by simpa only [← Finset.coe_covBy_coe, coeSetEquiv_apply_coe,
          Equiv.symm_apply_apply] using hB_cyc i)⟩

/-- `𝒜 : Finset (Finset E)` is Morse-collapsible iff its `Set (Set E)` image is. -/
theorem isMorseCollapsible_iff_set {𝒜 : Finset (Finset E)} :
    IsMorseCollapsible 𝒜 ↔
      Set.IsMorseCollapsible (((↑) : Finset E → Set E) '' (𝒜 : Set (Finset E))) := by
  rw [isMorseCollapsible_iff, Set.isMorseCollapsible_iff, isDownClosed_iff_set]
  refine and_congr_right' ⟨fun ⟨μ, hμ⟩ ↦ ⟨_, isAcyclicMatching_iff_set.mp hμ⟩,
    fun ⟨μs, hμs⟩ ↦ ⟨fun F ↦ (coeSetEquiv 𝒜).symm (μs (coeSetEquiv 𝒜 F)), ?_⟩⟩
  rw [isAcyclicMatching_iff_set]; convert hμs; simp

/-- Parity obstruction: `{∅} : Finset (Finset E)` is down-closed yet never Morse-collapsible. -/
theorem not_isMorseCollapsible_singleton_empty :
    ¬ IsMorseCollapsible ({∅} : Finset (Finset E)) := by
  rintro ⟨_, _, hμ⟩; have heven := even_card_of_isCompleteMatching hμ.1
  rw [Finset.card_singleton] at heven; exact Nat.not_even_one heven
end Acyclic
end Finset

namespace PreAbstractSimplicialComplex
section MorseEulerAndPoint
variable {E : Type*}

/-- On `K.augFaces hfin`, Morse collapsibility reduces to existence of an acyclic matching. -/
theorem isMorseCollapsible_augFaces_iff [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    (hfin : K.faces.Finite) :
    Finset.IsMorseCollapsible (K.augFaces hfin) ↔
      ∃ μ : K.augFaces hfin → K.augFaces hfin, Finset.IsAcyclicMatching (K.augFaces hfin) μ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨isDownClosed_augFaces hfin, h⟩⟩

/-- Morse collapsibility of `K.augFaces hfin` implies `K.reducedEulerChar = 0`. -/
theorem reducedEulerChar_eq_zero_of_isMorseCollapsible [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} (hfin : K.faces.Finite)
    (hM : Finset.IsMorseCollapsible (K.augFaces hfin)) : K.reducedEulerChar = 0 :=
  let ⟨_, hμ⟩ := hM.2; reducedEulerChar_eq_zero_of_isCompleteMatching hfin hμ.1

/-- Morse collapsibility of `K.augFaces hfin` implies `K.eulerChar = 1`. -/
theorem eulerChar_eq_one_of_isMorseCollapsible [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} (hfin : K.faces.Finite)
    (hM : Finset.IsMorseCollapsible (K.augFaces hfin)) : K.eulerChar = 1 :=
  let ⟨_, hμ⟩ := hM.2; eulerChar_eq_one_of_isCompleteMatching hfin hμ.1

/-- The single-vertex precomplex `point v` has finitely many faces. -/
theorem faces_finite_point (v : E) : (point v).faces.Finite :=
  (Set.finite_singleton ({v} : Finset E)).subset fun _ hσ ↦
    Set.mem_singleton_iff.mpr (mem_point.mp hσ)

/-- For any `v : E`, `(point v).augFaces` is Morse-collapsible by swapping `∅` and `{v}`. -/
theorem isMorseCollapsible_augFaces_point [DecidableEq E] (v : E)
    (hfin : (point v).faces.Finite := faces_finite_point v) :
    Finset.IsMorseCollapsible ((point v).augFaces hfin) := by
  let μ : (point v).augFaces hfin → (point v).augFaces hfin := fun x ↦
    if x.val = ∅ then ⟨{v}, mem_augFaces_of_mem hfin (mem_point.mpr rfl)⟩
    else ⟨∅, empty_mem_augFaces hfin⟩
  refine ⟨isDownClosed_augFaces hfin, μ,
    ⟨⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun n hn B hB_inj hB_up _ ↦ ?_⟩⟩
  · rcases mem_augFaces_iff.mp x.property with hx0 | hxv
    · rw [show μ x = ⟨{v}, mem_augFaces_of_mem hfin (mem_point.mpr rfl)⟩ by simp [μ, hx0]]
      exact Subtype.ext (by simp [μ, hx0])
    · rw [mem_point] at hxv
      rw [show μ x = ⟨∅, empty_mem_augFaces hfin⟩ by simp [μ, hxv]]
      exact Subtype.ext (by simp [μ, hxv])
  · rcases mem_augFaces_iff.mp x.property with hx0 | hxv
    · exact Or.inr (by simp [μ, hx0, Finset.empty_covBy_singleton v])
    · rw [mem_point] at hxv
      exact Or.inl (by simp [μ, hxv, Finset.empty_covBy_singleton v])
  · have hmem : ∀ i : Fin n, (B i).val = {v} := fun i ↦ (mem_augFaces_iff.mp (B i).property).elim
      (fun h0 ↦ absurd (h0 ▸ hB_up i).lt not_lt_bot) mem_point.mp
    exact (hB_inj.ne (by simp [Fin.ext_iff]) : B ⟨0, by omega⟩ ≠ B ⟨1, by omega⟩)
      (Subtype.ext ((hmem ⟨0, by omega⟩).trans (hmem ⟨1, by omega⟩).symm))
end MorseEulerAndPoint
end PreAbstractSimplicialComplex
