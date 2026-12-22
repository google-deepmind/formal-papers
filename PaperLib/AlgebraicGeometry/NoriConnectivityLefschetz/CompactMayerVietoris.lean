/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.EuclideanFundClass
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Compactness.LocallyCompact
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair

/-!
# Mayer–Vietoris Sequence for Rational Compactly Supported Cohomology

For a locally compact Hausdorff space `X` covered by two open subsets `U, V ⊆ X`, this module
constructs the long exact Mayer–Vietoris sequence in rational singular cohomology with compact
supports:
`⋯ ⟶ H^p_c(U ∩ V; ℚ) ⟶ H^p_c(U; ℚ) ⊞ H^p_c(V; ℚ) ⟶ H^p_c(X; ℚ) ⟶ H^{p+1}_c(U ∩ V; ℚ) ⟶ ⋯`.
The sign convention matches the singular homology Mayer–Vietoris sequence:
`csMVToBiprod` is `(i_U!, -i_V!)`, `csMVFromBiprod` is `j_U! + j_V!`, and `csMVδ` is assembled
from `relCochainMVδ : H^p(X, Kᶜ ∩ Lᶜ) ⟶ H^{p+1}(X, Kᶜ ∪ Lᶜ)` and excision along `U ∩ V ↪ X`.

## Main declarations

* Open cover and compact helpers: `compactsImageSub`, `compactsInterUV`,
  `exists_compacts_union_subset`.
* Relative cochain Mayer–Vietoris: `relCochainMVToBiprod`, `relCochainMVFromBiprod`,
  `relCochainMVδ`, `relCochainMV_exact₁`, `relCochainMV_exact₂`, `relCochainMV_exact₃`,
  `relCochainMVδ_naturality`.
* Compactly supported Mayer–Vietoris: `csMVToBiprod`, `csMVFromBiprod`, `csMVδ`, `csMV_exact₁`,
  `csMV_exact₂`, `csMV_exact₃`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Topology

namespace AlgebraicGeometry

/-! ### Open Cover Maps and Compact Set Helpers -/

section OpenCoverHelpers

variable {X : TopCat.{0}}

/-- The subtype inclusion `TopCat.of ↥U ⟶ X` is an open embedding when `U` is open in `X`. -/
lemma isOpenEmbedding_subtypeVal_hom {U : Set X} (hU : IsOpen U) :
    IsOpenEmbedding (TopCat.ofHom (ContinuousMap.subtypeVal U)) :=
  hU.isOpenEmbedding_subtypeVal

/-- The inclusion `U ∩ V ↪ U` is an open embedding when `V` is open in `X`. -/
lemma isOpenEmbedding_incl_inter_left {U V : Set X} (hV : IsOpen V) :
    IsOpenEmbedding (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U)
      (t := V)))) := by
  refine ⟨IsEmbedding.inclusion Set.inter_subset_left, ?_⟩
  have hrange : Set.range (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))) =
      Subtype.val ⁻¹' V := by
    ext ⟨x, hxU⟩
    simp only [Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨⟨y, hy⟩, hyx⟩ ↦ by cases hyx; exact hy.2,
      fun hxV ↦ ⟨⟨x, hxU, hxV⟩, rfl⟩⟩
  rw [show Set.range (TopCat.ofHom (ContinuousMap.inclusion
      (Set.inter_subset_left (s := U) (t := V)))) = Subtype.val ⁻¹' V from hrange]
  exact hV.preimage continuous_subtypeVal

/-- The inclusion `U ∩ V ↪ V` is an open embedding when `U` is open in `X`. -/
lemma isOpenEmbedding_incl_inter_right {U V : Set X} (hU : IsOpen U) :
    IsOpenEmbedding (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)
      (t := V)))) := by
  refine ⟨IsEmbedding.inclusion Set.inter_subset_right, ?_⟩
  have hrange : Set.range (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))) =
      Subtype.val ⁻¹' U := by
    ext ⟨x, hxV⟩
    simp only [Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨⟨y, hy⟩, hyx⟩ ↦ by cases hyx; exact hy.1,
      fun hxU ↦ ⟨⟨x, hxU, hxV⟩, rfl⟩⟩
  rw [show Set.range (TopCat.ofHom (ContinuousMap.inclusion
      (Set.inter_subset_right (s := U) (t := V)))) = Subtype.val ⁻¹' U from hrange]
  exact hU.preimage continuous_subtypeVal

/-- The image of a compact subset `K ⊆ U` in `X`. -/
abbrev compactsImageSub {U : Set X} (K : Compacts (TopCat.of ↥U)) : Compacts X :=
  K.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) (ContinuousMap.subtypeVal U).continuous

/-- For compact subsets `K ⊆ U` and `L ⊆ V` of a Hausdorff space `X`, their intersection
`K ∩ L` viewed as a compact subset of `U ∩ V`. -/
def compactsInterUV [T2Space X] {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    Compacts (TopCat.of ↥(U ∩ V)) where
  carrier := Subtype.val ⁻¹' ((compactsImageSub K : Set X) ∩ (compactsImageSub L : Set X))
  isCompact' := by
    have hcomp : IsCompact ((compactsImageSub K : Set X) ∩ (compactsImageSub L : Set X)) :=
      (compactsImageSub K).isCompact.inter (compactsImageSub L).isCompact
    have hsub : ((compactsImageSub K : Set X) ∩ (compactsImageSub L : Set X)) ⊆
        Set.range (Subtype.val : ↥(U ∩ V) → X) := by
      rintro x ⟨⟨⟨u, hu⟩, -, rfl⟩, ⟨⟨v, hv⟩, -, hvu⟩⟩
      have heq : v = u := hvu
      subst heq
      exact ⟨⟨v, hu, hv⟩, rfl⟩
    exact IsInducing.subtypeVal.isCompact_preimage' hcomp hsub

/-- Membership in `compactsInterUV K L` amounts to membership in both `K` and `L` inside `X`. -/
@[simp]
lemma mem_compactsInterUV [T2Space X] {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (x : ↥(U ∩ V)) :
    x ∈ compactsInterUV K L ↔
      (x : X) ∈ (compactsImageSub K : Set X) ∧ (x : X) ∈ (compactsImageSub L : Set X) :=
  Iff.rfl

/-- The image of `compactsInterUV K L` in `X` is the intersection of the images of `K` and `L`. -/
lemma coe_compactsInterUV_map [T2Space X] {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    (compactsImageSub (compactsInterUV K L) : Set X) =
      (compactsImageSub K : Set X) ∩ (compactsImageSub L : Set X) := by
  ext x
  simp only [Compacts.coe_map, Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · rintro ⟨hxK, hxL⟩
    have hxU : x ∈ U := by obtain ⟨⟨u, hu⟩, -, rfl⟩ := hxK; exact hu
    have hxV : x ∈ V := by obtain ⟨⟨v, hv⟩, -, rfl⟩ := hxL; exact hv
    exact ⟨⟨x, hxU, hxV⟩, ⟨hxK, hxL⟩, rfl⟩

/-- `compactsInterUV` is monotone in both compact arguments. -/
lemma compactsInterUV_mono [T2Space X] {U V : Set X}
    {K K' : Compacts (TopCat.of ↥U)} {L L' : Compacts (TopCat.of ↥V)}
    (hK : K ≤ K') (hL : L ≤ L') :
    compactsInterUV K L ≤ compactsInterUV K' L' :=
  fun _ ⟨hxK, hxL⟩ ↦ ⟨Compacts.map_mono _ _ hK hxK, Compacts.map_mono _ _ hL hxL⟩

/-- Mapping `compactsInterUV K L` into `U` lands inside `K`. -/
lemma compactsInterUV_map_left_le [T2Space X] {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    (compactsInterUV K L).map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))
      (ContinuousMap.inclusion Set.inter_subset_left).continuous ≤ K := by
  rintro ⟨x, hxU⟩ ⟨⟨y, hy⟩, ⟨hyK, -⟩, hyx⟩
  cases hyx
  obtain ⟨u, huK, huy⟩ := hyK
  have : u = ⟨y, hy.1⟩ := Subtype.ext huy
  rwa [← this]

/-- Mapping `compactsInterUV K L` into `V` lands inside `L`. -/
lemma compactsInterUV_map_right_le [T2Space X] {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    (compactsInterUV K L).map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))
      (ContinuousMap.inclusion Set.inter_subset_right).continuous ≤ L := by
  rintro ⟨x, hxV⟩ ⟨⟨y, hy⟩, ⟨-, hyL⟩, hyx⟩
  cases hyx
  obtain ⟨v, hvL, hvy⟩ := hyL
  have : v = ⟨y, hy.2⟩ := Subtype.ext hvy
  rwa [← this]

/-- Universal upper bound for `compactsInterUV K L` from images in `U` and `V`. -/
lemma le_compactsInterUV_of_maps [T2Space X] {U V : Set X}
    (N : Compacts (TopCat.of ↥(U ∩ V))) {K : Compacts (TopCat.of ↥U)}
    {L : Compacts (TopCat.of ↥V)}
    (hK : N.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))
      (ContinuousMap.inclusion Set.inter_subset_left).continuous ≤ K)
    (hL : N.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))
      (ContinuousMap.inclusion Set.inter_subset_right).continuous ≤ L) :
    N ≤ compactsInterUV K L := by
  intro x hxN
  exact ⟨⟨⟨x.val, x.property.1⟩, hK ⟨x, hxN, rfl⟩, rfl⟩, ⟨⟨x.val, x.property.2⟩, hL ⟨x, hxN, rfl⟩,
      rfl⟩⟩

/-- The identity maps `(A ⊔ B)ᶜ` into `Aᶜ ∩ Bᶜ`. -/
lemma mapsTo_compl_sup_to_inter (A B : Compacts X) :
    Set.MapsTo (𝟙 X) ((A ⊔ B : Compacts X) : Set X)ᶜ ((A : Set X)ᶜ ∩ (B : Set X)ᶜ) := by
  intro x hx
  rw [Compacts.coe_sup, Set.compl_union] at hx
  exact hx

/-- The identity maps `Aᶜ ∩ Bᶜ` into `(A ⊔ B)ᶜ`. -/
lemma mapsTo_inter_to_compl_sup (A B : Compacts X) :
    Set.MapsTo (𝟙 X) ((A : Set X)ᶜ ∩ (B : Set X)ᶜ) ((A ⊔ B : Compacts X) : Set X)ᶜ := by
  intro x hx
  rw [Compacts.coe_sup, Set.compl_union]
  exact hx

/-- An inclusion `A ⊆ B` yields a `Set.MapsTo` witness for `𝟙 X`. -/
lemma mapsTo_id_of_subset {A B : Set X} (h : A ⊆ B) : Set.MapsTo (𝟙 X) A B := h

private lemma moduleCat_biprod_decomp {M₁ M₂ : ModuleCat.{0} ℚ} (z : ↥(M₁ ⊞ M₂)) :
    (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) z) +
      (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) z) = z := by
  have h := ConcreteCategory.congr_hom (biprod.total (X := M₁) (Y := M₂)) z
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.id_apply] at h
  exact h

private lemma moduleCat_biprod_ext {M₁ M₂ : ModuleCat.{0} ℚ} {a b : ↥(M₁ ⊞ M₂)}
    (h1 : (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) a = (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) b)
    (h2 : (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) a = (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) b) : a = b := by
  rw [← moduleCat_biprod_decomp a, ← moduleCat_biprod_decomp b, h1, h2]

/-- In a locally compact space covered by two open sets `U, V`, every compact subset `M ⊆ X`
is contained in `K_X ∪ L_X` for some compact `K ⊆ U` and `L ⊆ V`. -/
theorem exists_compacts_union_subset [LocallyCompactSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (M : Compacts X) :
    ∃ (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)),
      M ≤ compactsImageSub K ⊔ compactsImageSub L := by
  have hex : ∀ x : X, ∃ N : Set X, IsCompact N ∧ x ∈ interior N ∧ (N ⊆ U ∨ N ⊆ V) := by
    intro x
    have hx : x ∈ U ∪ V := by rw [hUV]; exact Set.mem_univ x
    rcases hx with hxU | hxV
    · obtain ⟨N, hNc, hxN, hNU⟩ := exists_compact_subset hU hxU
      exact ⟨N, hNc, hxN, Or.inl hNU⟩
    · obtain ⟨N, hNc, hxN, hNV⟩ := exists_compact_subset hV hxV
      exact ⟨N, hNc, hxN, Or.inr hNV⟩
  choose N hNc hxN hNsub using hex
  obtain ⟨s, hs⟩ := M.isCompact.elim_finite_subcover (fun x ↦ interior (N x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxN x⟩)
  let KU : Set X := ⋃ (x ∈ s) (_ : N x ⊆ U), N x
  let LV : Set X := ⋃ (x ∈ s) (_ : N x ⊆ V), N x
  have hKU_comp : IsCompact KU :=
    s.isCompact_biUnion fun x _ ↦ isCompact_iUnion fun _ ↦ hNc x
  have hLV_comp : IsCompact LV :=
    s.isCompact_biUnion fun x _ ↦ isCompact_iUnion fun _ ↦ hNc x
  have hKU_sub : KU ⊆ U := by
    rintro y hy
    simp only [KU, Set.mem_iUnion] at hy
    obtain ⟨x, -, hsub, hyN⟩ := hy
    exact hsub hyN
  have hLV_sub : LV ⊆ V := by
    rintro y hy
    simp only [LV, Set.mem_iUnion] at hy
    obtain ⟨x, -, hsub, hyN⟩ := hy
    exact hsub hyN
  let K : Compacts (TopCat.of ↥U) :=
    ⟨Subtype.val ⁻¹' KU, IsInducing.subtypeVal.isCompact_preimage' hKU_comp
      (by rwa [Subtype.range_coe])⟩
  let L : Compacts (TopCat.of ↥V) :=
    ⟨Subtype.val ⁻¹' LV, IsInducing.subtypeVal.isCompact_preimage' hLV_comp
      (by rwa [Subtype.range_coe])⟩
  refine ⟨K, L, fun y hyM ↦ ?_⟩
  have hycov := hs hyM
  simp only [Set.mem_iUnion] at hycov
  obtain ⟨x, hxs, hyint⟩ := hycov
  have hyNx : y ∈ N x := interior_subset hyint
  rcases hNsub x with hsubU | hsubV
  · left
    refine ⟨⟨y, hsubU hyNx⟩, ?_, rfl⟩
    simp only [K, Set.mem_preimage, KU, Set.mem_iUnion]
    exact ⟨x, hxs, hsubU, hyNx⟩
  · right
    refine ⟨⟨y, hsubV hyNx⟩, ?_, rfl⟩
    simp only [L, Set.mem_preimage, LV, Set.mem_iUnion]
    exact ⟨x, hxs, hsubV, hyNx⟩

end OpenCoverHelpers

/-! ### Relative Cochain Mayer–Vietoris Sequence for Two Open Subsets -/

section RelativeCochainMV

variable {X : TopCat.{0}}

/-- The map of singular pairs `(X, W) ⟶ (X, small(A, B))` for `W ⊆ ![A, B] i`. -/
abbrev relMVToSmallPair (A B : Set X) {W : Set X} {i : Fin 2} (h : W ⊆ ![A, B] i) :
    TopPair.toSSetPair.obj (TopPair.ofSubset W) ⟶ (X.smallSingularSubcomplex ![A, B]).pair :=
  SSetPair.homMk (TopCat.toSmallSingularSubcomplex ![A, B] h) (𝟙 _)
    ((TopCat.toSmallSingularSubcomplex_ι _ _).trans (Category.comp_id _).symm)

private lemma toSSetPair_map_ofSubsetMap_id_left {W₁ W₂ : Set X} (h : Set.MapsTo (𝟙 X) W₁ W₂) :
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h)).left =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (show W₁ ⊆ W₂ from h))) := by
  rw [TopPair.toSSetPair_map_left]
  congr 1
  ext x
  exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)

private lemma toSSetPair_map_ofSubsetMap_id_right {W₁ W₂ : Set X} (h : Set.MapsTo (𝟙 X) W₁ W₂) :
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h)).right = 𝟙 (TopCat.toSSet.obj X) :=
  (congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst (𝟙 X) h)).trans (TopCat.toSSet.map_id X)

/-- The left component of `toSSetPair.map (ofSubsetMap (𝟙 X) h)` is a monomorphism. -/
lemma mono_toSSetPair_map_ofSubsetMap_id_left {W₁ W₂ : Set X} (h : Set.MapsTo (𝟙 X) W₁ W₂) :
    Mono (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h)).left := by
  rw [toSSetPair_map_ofSubsetMap_id_left]
  exact Functor.map_mono _ _

/-- The right component of `toSSetPair.map (ofSubsetMap (𝟙 X) h)` is a monomorphism. -/
lemma mono_toSSetPair_map_ofSubsetMap_id_right {W₁ W₂ : Set X} (h : Set.MapsTo (𝟙 X) W₁ W₂) :
    Mono (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h)).right := by
  refine ⟨fun g g' hgh ↦ ?_⟩
  rw [toSSetPair_map_ofSubsetMap_id_right] at hgh
  exact (Category.comp_id g).symm.trans (hgh.trans (Category.comp_id g'))

attribute [local instance] mono_toSSetPair_map_ofSubsetMap_id_left
  mono_toSSetPair_map_ofSubsetMap_id_right

/-- Pushout square of subcomplexes for `(X, A ∩ B)`, `(X, A)`, `(X, B)`, `(X, small(A, B))`. -/
lemma relMVIsPushoutLeft (A B : Set X) :
    IsPushout (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.inter_subset_left))).left
      (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.inter_subset_right))).left
      (relMVToSmallPair A B (i := 0) (Matrix.cons_val_zero A ![B]).superset).left
      (relMVToSmallPair A B (i := 1)
        ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset).left := by
  rw [toSSetPair_map_ofSubsetMap_id_left, toSSetPair_map_ofSubsetMap_id_left]
  exact TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B

/-- Pushout square of ambient simplicial sets (all identities on `X.toSSet`). -/
lemma relMVIsPushoutRight (A B : Set X) :
    IsPushout (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.inter_subset_left))).right
      (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.inter_subset_right))).right
      (relMVToSmallPair A B (i := 0) (Matrix.cons_val_zero A ![B]).superset).right
      (relMVToSmallPair A B (i := 1)
        ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset).right := by
  rw [toSSetPair_map_ofSubsetMap_id_right, toSSetPair_map_ofSubsetMap_id_right]
  exact IsPushout.of_id_fst

private lemma toSmallSingularSubcomplex_comp_toUnion (A B : Set X) {W : Set X} {i : Fin 2}
    (h : W ⊆ ![A, B] i) (h' : W ⊆ A ∪ B) :
    TopCat.toSmallSingularSubcomplex ![A, B] h ≫ TopCat.smallSingularSubcomplexToUnion A B =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion h')) := by
  have : Mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (A ∪ B)))) :=
    Functor.map_mono _ _
  rw [← cancel_mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (A ∪ B)))),
    Category.assoc, TopCat.smallSingularSubcomplexToUnion_comp,
    TopCat.toSmallSingularSubcomplex_ι, ← Functor.map_comp]
  rfl

private lemma relMVToSmallPair_comp_smallPairToUnion (A B : Set X) {W : Set X} {i : Fin 2}
    (h : W ⊆ ![A, B] i) (h' : Set.MapsTo (𝟙 X) W (A ∪ B)) :
    relMVToSmallPair A B h ≫ TopCat.smallSingularSubcomplexPairToUnion A B =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h') := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rw [MorphismProperty.Comma.comp_left, TopCat.smallSingularSubcomplexPairToUnion_left,
      toSSetPair_map_ofSubsetMap_id_left]
    exact toSmallSingularSubcomplex_comp_toUnion A B h h'
  · rw [MorphismProperty.Comma.comp_right, TopCat.smallSingularSubcomplexPairToUnion_right,
      toSSetPair_map_ofSubsetMap_id_right]
    exact Category.comp_id _

private lemma relMVToSmallPair_comp_smallPairMap {A B A' B' : Set X}
    (hA : Set.MapsTo (𝟙 X) A A') (hB : Set.MapsTo (𝟙 X) B B') {W W' : Set X} {i : Fin 2}
    (h : W ⊆ ![A, B] i) (h' : W' ⊆ ![A', B'] i) (hWW' : Set.MapsTo (𝟙 X) W W') :
    relMVToSmallPair A B h ≫ TopCat.smallSingularSubcomplexPairMap (𝟙 X) hA hB =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hWW') ≫ relMVToSmallPair A' B' h' := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
      TopCat.smallSingularSubcomplexPairMap_left, toSSetPair_map_ofSubsetMap_id_left]
    refine (TopCat.toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ (𝟙 X) id _ h h'
      hWW').trans ?_
    congr 2
  · rw [MorphismProperty.Comma.comp_right, MorphismProperty.Comma.comp_right,
      TopCat.smallSingularSubcomplexPairMap_right, TopPair.toSSetPair_map_right,
      TopPair.ofSubsetMap_fst]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- First map `H^p(X, A ∪ B) ⟶ H^p(X, A) ⊞ H^p(X, B)` with signs `(r^*, -b^*)`. -/
def relCochainMVToBiprod (A B : Set X) (p : ℕ) :
    (TopPair.ofSubset (A ∪ B)).singularCohomology ratMod ℚ ratMod p ⟶
      (TopPair.ofSubset A).singularCohomology ratMod ℚ ratMod p ⊞
        (TopPair.ofSubset B).singularCohomology ratMod ℚ ratMod p :=
  biprod.lift
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset Set.subset_union_left)) p)
    (-TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset Set.subset_union_right)) p)

/-- First projection of `relCochainMVToBiprod` is restriction to `(X, A)`. -/
@[reassoc (attr := simp)]
lemma relCochainMVToBiprod_fst (A B : Set X) (p : ℕ) :
    relCochainMVToBiprod A B p ≫ biprod.fst =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.subset_union_left)) p :=
  biprod.lift_fst _ _

/-- Second projection of `relCochainMVToBiprod` is minus restriction to `(X, B)`. -/
@[reassoc (attr := simp)]
lemma relCochainMVToBiprod_snd (A B : Set X) (p : ℕ) :
    relCochainMVToBiprod A B p ≫ biprod.snd =
      -TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.subset_union_right)) p :=
  biprod.lift_snd _ _

/-- Second map `H^p(X, A) ⊞ H^p(X, B) ⟶ H^p(X, A ∩ B)` given by `t^* + l^*`. -/
def relCochainMVFromBiprod (A B : Set X) (p : ℕ) :
    (TopPair.ofSubset A).singularCohomology ratMod ℚ ratMod p ⊞
        (TopPair.ofSubset B).singularCohomology ratMod ℚ ratMod p ⟶
      (TopPair.ofSubset (A ∩ B)).singularCohomology ratMod ℚ ratMod p :=
  biprod.desc
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset Set.inter_subset_left)) p)
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset Set.inter_subset_right)) p)

/-- Left inclusion into `relCochainMVFromBiprod` is restriction from `(X, A)` to `(X, A ∩ B)`. -/
@[reassoc (attr := simp)]
lemma inl_relCochainMVFromBiprod (A B : Set X) (p : ℕ) :
    biprod.inl ≫ relCochainMVFromBiprod A B p =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.inter_subset_left)) p :=
  biprod.inl_desc _ _

/-- Right inclusion into `relCochainMVFromBiprod` is restriction from `(X, B)` to `(X, A ∩ B)`. -/
@[reassoc (attr := simp)]
lemma inr_relCochainMVFromBiprod (A B : Set X) (p : ℕ) :
    biprod.inr ≫ relCochainMVFromBiprod A B p =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.inter_subset_right)) p :=
  biprod.inr_desc _ _

private lemma isIso_smallPairToUnion_cochain {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (m : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopCat.smallSingularSubcomplexPairToUnion A B)) m) :=
  TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
    ratMod ℚ ratMod A B (hA.preimage continuous_subtypeVal)
    (hB.preimage continuous_subtypeVal) m

/-- The connecting morphism `H^p(X, A ∩ B; ℚ) ⟶ H^m(X, A ∪ B; ℚ)` (`p + 1 = m`) for open
subsets `A, B ⊆ X`. -/
def relCochainMVδ {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (p m : ℕ)
    (h : p + 1 = m := by lia) :
    (TopPair.ofSubset (A ∩ B)).singularCohomology ratMod ℚ ratMod p ⟶
      (TopPair.ofSubset (A ∪ B)).singularCohomology ratMod ℚ ratMod m :=
  have := isIso_smallPairToUnion_cochain hA hB m
  SSetPair.mayerVietorisCochainδ ratMod ℚ ratMod
      (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p m h ≫
    inv (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopCat.smallSingularSubcomplexPairToUnion A B)) m)

/-- Post-composing `relCochainMVδ` with the small-chains map recovers `mayerVietorisCochainδ`. -/
@[reassoc (attr := simp)]
lemma relCochainMVδ_comp_smallPairToUnion {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (p m : ℕ) (h : p + 1 = m := by lia) :
    relCochainMVδ hA hB p m h ≫
        HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopCat.smallSingularSubcomplexPairToUnion A B)) m =
      SSetPair.mayerVietorisCochainδ ratMod ℚ ratMod
        (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p m h := by
  have := isIso_smallPairToUnion_cochain hA hB m
  rw [relCochainMVδ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Automorphism `(x, y) ↦ (x, -y)` reconciling the sign conventions of `SSetPair` and
compactly supported Mayer–Vietoris. -/
private def biprodFlipIso (M₁ M₂ : ModuleCat.{0} ℚ) : M₁ ⊞ M₂ ≅ M₁ ⊞ M₂ where
  hom := biprod.map (𝟙 M₁) (-𝟙 M₂)
  inv := biprod.map (𝟙 M₁) (-𝟙 M₂)
  hom_inv_id := by apply biprod.hom_ext <;> simp
  inv_hom_id := by apply biprod.hom_ext <;> simp

private lemma smallPairToUnion_comp_toBiprod_comp_flip (A B : Set X) (p : ℕ) :
    HomologicalComplex.homologyMap
        (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopCat.smallSingularSubcomplexPairToUnion A B)) p ≫
      SSetPair.mayerVietorisCochainToBiprod ratMod ℚ ratMod
        (relMVToSmallPair A B (i := 0) (Matrix.cons_val_zero A ![B]).superset)
        (relMVToSmallPair A B (i := 1)
          ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset) p ≫
      (biprodFlipIso _ _).hom = relCochainMVToBiprod A B p := by
  apply biprod.hom_ext
  · simp only [biprodFlipIso, Category.assoc, biprod.map_fst, Category.comp_id,
      SSetPair.mayerVietorisCochainToBiprod_fst, relCochainMVToBiprod_fst,
      ← HomologicalComplex.homologyMap_comp, ← SSetPair.cochainComplexMap_comp,
      relMVToSmallPair_comp_smallPairToUnion _ _ _ (mapsTo_id_of_subset Set.subset_union_left),
      TopPair.singularCohomologyMap_eq]
  · simp only [biprodFlipIso, Category.assoc, biprod.map_snd, Preadditive.comp_neg,
      Category.comp_id, SSetPair.mayerVietorisCochainToBiprod_snd, relCochainMVToBiprod_snd,
      ← HomologicalComplex.homologyMap_comp, ← SSetPair.cochainComplexMap_comp,
      relMVToSmallPair_comp_smallPairToUnion _ _ _ (mapsTo_id_of_subset Set.subset_union_right),
      TopPair.singularCohomologyMap_eq]

private lemma flip_comp_fromBiprod (A B : Set X) (p : ℕ) :
    (biprodFlipIso _ _).inv ≫
      SSetPair.mayerVietorisCochainFromBiprod ratMod ℚ ratMod
        (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_id_of_subset Set.inter_subset_left)))
        (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_id_of_subset Set.inter_subset_right))) p =
      relCochainMVFromBiprod A B p := by
  apply biprod.hom_ext'
  · simp [biprodFlipIso, TopPair.singularCohomologyMap_eq]
  · simp [biprodFlipIso, TopPair.singularCohomologyMap_eq]

/-- The composite `relCochainMVToBiprod ≫ relCochainMVFromBiprod` vanishes. -/
@[reassoc (attr := simp)]
lemma relCochainMVToBiprod_fromBiprod (A B : Set X) (p : ℕ) :
    relCochainMVToBiprod A B p ≫ relCochainMVFromBiprod A B p = 0 := by
  rw [← smallPairToUnion_comp_toBiprod_comp_flip, ← flip_comp_fromBiprod, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc,
    SSetPair.mayerVietorisCochainToBiprod_fromBiprod ratMod ℚ ratMod
      (MorphismProperty.Arrow.Hom.ext (relMVIsPushoutLeft A B).w (relMVIsPushoutRight A B).w),
    comp_zero]

/-- The composite `relCochainMVδ ≫ relCochainMVToBiprod` vanishes. -/
@[reassoc (attr := simp)]
lemma relCochainMVδ_toBiprod {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (p m : ℕ)
    (h : p + 1 = m := by lia) :
    relCochainMVδ hA hB p m h ≫ relCochainMVToBiprod A B m = 0 := by
  rw [← smallPairToUnion_comp_toBiprod_comp_flip, ← Category.assoc, ← Category.assoc,
    relCochainMVδ_comp_smallPairToUnion hA hB p m h,
    SSetPair.mayerVietorisCochainδ_toBiprod ratMod ℚ ratMod
      (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p m h,
    zero_comp]

/-- The composite `relCochainMVFromBiprod ≫ relCochainMVδ` vanishes. -/
@[reassoc (attr := simp)]
lemma relCochainMVFromBiprod_δ {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (p m : ℕ)
    (h : p + 1 = m := by lia) :
    relCochainMVFromBiprod A B p ≫ relCochainMVδ hA hB p m h = 0 := by
  rw [← flip_comp_fromBiprod, relCochainMVδ, Category.assoc,
    SSetPair.mayerVietorisCochainFromBiprod_δ_assoc ratMod ℚ ratMod
      (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p m h,
    zero_comp, comp_zero]

/-- Exactness of the relative cochain Mayer–Vietoris sequence at `H^m(X, A ∪ B; ℚ)`. -/
lemma relCochainMV_exact₁ {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (p m : ℕ)
    (h : p + 1 = m := by lia) :
    (ShortComplex.mk _ _ (relCochainMVδ_toBiprod hA hB p m h)).Exact := by
  have := isIso_smallPairToUnion_cochain hA hB m
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSetPair.mayerVietorisCochain_exact₁ ratMod ℚ ratMod
      (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p m h)
  refine ShortComplex.isoMk (Iso.refl _)
    (asIso (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopCat.smallSingularSubcomplexPairToUnion A B)) m)).symm
    (biprodFlipIso _ _) ?_ ?_
  · simp [relCochainMVδ]
  · simp [← smallPairToUnion_comp_toBiprod_comp_flip]

/-- Exactness of the relative cochain Mayer–Vietoris sequence at `H^p(X, A) ⊞ H^p(X, B)`. -/
lemma relCochainMV_exact₂ {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (p : ℕ) :
    (ShortComplex.mk _ _ (relCochainMVToBiprod_fromBiprod A B p)).Exact := by
  have := isIso_smallPairToUnion_cochain hA hB p
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSetPair.mayerVietorisCochain_exact₂ ratMod ℚ ratMod
      (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p)
  refine ShortComplex.isoMk
    (asIso (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopCat.smallSingularSubcomplexPairToUnion A B)) p)).symm
    (biprodFlipIso _ _) (Iso.refl _) ?_ ?_
  · simp [← smallPairToUnion_comp_toBiprod_comp_flip]
  · simp [← flip_comp_fromBiprod]

/-- Exactness of the relative cochain Mayer–Vietoris sequence at `H^p(X, A ∩ B; ℚ)`. -/
lemma relCochainMV_exact₃ {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (p m : ℕ)
    (h : p + 1 = m := by lia) :
    (ShortComplex.mk _ _ (relCochainMVFromBiprod_δ hA hB p m h)).Exact := by
  have := isIso_smallPairToUnion_cochain hA hB m
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSetPair.mayerVietorisCochain_exact₃ ratMod ℚ ratMod
      (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p m h)
  refine ShortComplex.isoMk (biprodFlipIso _ _) (Iso.refl _)
    (asIso (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopCat.smallSingularSubcomplexPairToUnion A B)) m)).symm ?_ ?_
  · simp [← flip_comp_fromBiprod]
  · simp [relCochainMVδ]

/-- Naturality of `relCochainMVδ` under shrinking open subsets `A ⊆ A'` and `B ⊆ B'`. -/
@[reassoc]
lemma relCochainMVδ_naturality {A B A' B' : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A') (hB' : IsOpen B')
    (hAA' : A ⊆ A') (hBB' : B ⊆ B') (p m : ℕ) (h : p + 1 = m := by lia) :
    relCochainMVδ hA' hB' p m h ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset (Set.union_subset_union hAA' hBB'))) m =
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset (Set.inter_subset_inter hAA' hBB'))) p ≫
        relCochainMVδ hA hB p m h := by
  have := isIso_smallPairToUnion_cochain hA hB m
  have := isIso_smallPairToUnion_cochain hA' hB' m
  have hmA : Set.MapsTo (𝟙 X) A A' := fun _ hx ↦ hAA' hx
  have hmB : Set.MapsTo (𝟙 X) B B' := fun _ hx ↦ hBB' hx
  have hnat := SSetPair.mayerVietorisCochainδ_naturality ratMod ℚ ratMod
    (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B)
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset (Set.inter_subset_inter hAA' hBB'))))
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hmA))
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hmB))
    (TopCat.smallSingularSubcomplexPairMap (𝟙 X) hmA hmB)
    (relMVIsPushoutLeft A' B') (relMVIsPushoutRight A' B')
    (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg TopPair.toSSetPair.map (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl))
    (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg TopPair.toSSetPair.map (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl))
    (relMVToSmallPair_comp_smallPairMap hmA hmB _ _ hmA)
    (relMVToSmallPair_comp_smallPairMap hmA hmB _ _ hmB) p m h
  have hsmall :
      inv (HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopCat.smallSingularSubcomplexPairToUnion A' B')) m) ≫
        HomologicalComplex.homologyMap (SSetPair.cochainComplexMap
          (TopPair.toSSetPair.map
            (TopPair.ofSubsetMap (𝟙 X)
              (mapsTo_id_of_subset (Set.union_subset_union hAA' hBB'))))) m =
      HomologicalComplex.homologyMap (SSetPair.cochainComplexMap
          (TopCat.smallSingularSubcomplexPairMap (𝟙 X) hmA hmB)) m ≫
        inv (HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopCat.smallSingularSubcomplexPairToUnion A B)) m) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    simp only [← HomologicalComplex.homologyMap_comp, ← SSetPair.cochainComplexMap_comp]
    rw [TopCat.smallSingularSubcomplexPairToUnion_comp_ofSubsetMap]
  simp only [relCochainMVδ, TopPair.singularCohomologyMap_eq, Category.assoc, hsmall,
    reassoc_of% hnat]

end RelativeCochainMV

/-! ### Compactly Supported Mayer–Vietoris Sequence -/

section CompactSupportMV

variable {X : TopCat.{0}} [T2Space X]

/-- First map `H^p_c(U ∩ V; ℚ) ⟶ H^p_c(U; ℚ) ⊞ H^p_c(V; ℚ)` with components `(i_U!, -i_V!)`. -/
def csMVToBiprod {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    (TopCat.of ↥(U ∩ V)).compactSupportCohomology ratMod ℚ ratMod p ⟶
      (TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod p ⊞
        (TopCat.of ↥V).compactSupportCohomology ratMod ℚ ratMod p :=
  biprod.lift
    (TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_left hV) p)
    (-TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_right hU) p)

/-- First projection of `csMVToBiprod` is extension by zero `i_U!`. -/
@[reassoc (attr := simp)]
lemma csMVToBiprod_fst {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    csMVToBiprod hU hV p ≫ biprod.fst =
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_left hV) p :=
  biprod.lift_fst _ _

/-- Second projection of `csMVToBiprod` is minus extension by zero `-i_V!`. -/
@[reassoc (attr := simp)]
lemma csMVToBiprod_snd {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    csMVToBiprod hU hV p ≫ biprod.snd =
      -TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_right hU) p :=
  biprod.lift_snd _ _

/-- Second map `H^p_c(U; ℚ) ⊞ H^p_c(V; ℚ) ⟶ H^p_c(X; ℚ)` given by `j_U! + j_V!`. -/
def csMVFromBiprod {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    (TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod p ⊞
        (TopCat.of ↥V).compactSupportCohomology ratMod ℚ ratMod p ⟶
      X.compactSupportCohomology ratMod ℚ ratMod p :=
  biprod.desc
    (TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hU) p)
    (TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hV) p)

/-- Left inclusion into `csMVFromBiprod` is extension by zero `j_U!`. -/
@[reassoc (attr := simp)]
lemma inl_csMVFromBiprod {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    biprod.inl ≫ csMVFromBiprod hU hV p =
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hU) p :=
  biprod.inl_desc _ _

/-- Right inclusion into `csMVFromBiprod` is extension by zero `j_V!`. -/
@[reassoc (attr := simp)]
lemma inr_csMVFromBiprod {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    biprod.inr ≫ csMVFromBiprod hU hV p =
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hV) p :=
  biprod.inr_desc _ _

/-- The composite `csMVToBiprod ≫ csMVFromBiprod` vanishes. -/
@[reassoc (attr := simp)]
lemma csMVToBiprod_fromBiprod {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    csMVToBiprod hU hV p ≫ csMVFromBiprod hU hV p = 0 := by
  have h1 : TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod)
      (isOpenEmbedding_incl_inter_left (U := U) hV) p ≫
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hU) p =
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) p := by
    rw [← TopCat.compactSupportCohomologyExtend_comp (isOpenEmbedding_incl_inter_left (U := U) hV)
      (isOpenEmbedding_subtypeVal_hom hU) p
      ((isOpenEmbedding_subtypeVal_hom hU).comp (isOpenEmbedding_incl_inter_left (U := U) hV))]
    exact TopCat.compactSupportCohomologyExtend_congr rfl _ _ p
  have h2 : TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod)
      (isOpenEmbedding_incl_inter_right (V := V) hU) p ≫
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hV) p =
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) p := by
    rw [← TopCat.compactSupportCohomologyExtend_comp (isOpenEmbedding_incl_inter_right (V := V) hU)
      (isOpenEmbedding_subtypeVal_hom hV) p
      ((isOpenEmbedding_subtypeVal_hom hV).comp (isOpenEmbedding_incl_inter_right (V := V) hU))]
    exact TopCat.compactSupportCohomologyExtend_congr rfl _ _ p
  simp [csMVToBiprod, csMVFromBiprod, h1, h2]

/-- The open-subset map `(U ∩ V, (U ∩ V) \ (K ∩ L)) ⟶ (X, K_Xᶜ ∪ L_Xᶜ)`. -/
def interUVPairHom {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    TopPair.ofSubset ((compactsInterUV K L : Set (TopCat.of ↥(U ∩ V)))ᶜ) ⟶
      TopPair.ofSubset ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) :=
  TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V))) (fun _ hx ↦ by
    rw [Set.mem_compl_iff] at hx
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, ← not_and_or]
    exact hx)

/-- The ambient map of `interUVPairHom K L` is the subtype inclusion `U ∩ V ↪ X`. -/
@[simp]
lemma interUVPairHom_fst {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    TopPair.Hom.fst (interUVPairHom K L) = TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)) :=
  TopPair.ofSubsetMap_fst _ _

/-- Factorization of `interUVPairHom K L` via `(X, (K_X ∩ L_X)ᶜ)`. -/
lemma interUVPairHom_eq_comp {U V : Set X}
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    interUVPairHom K L =
      TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))
        (TopCat.mapsTo_compl_compacts_map Subtype.val_injective (compactsInterUV K L)) ≫
        TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset
          (by rw [coe_compactsInterUV_map, Set.compl_inter])) :=
  (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm

/-- Composing two `TopPair.ofSubsetMap (𝟙 Y) _` morphisms collapses to a single one. -/
private lemma ofSubsetMap_id_comp {Y : TopCat.{0}} {A B C : Set Y}
    (h₁ : Set.MapsTo (𝟙 Y) A B) (h₂ : Set.MapsTo (𝟙 Y) B C) :
    TopPair.ofSubsetMap (𝟙 Y) h₁ ≫ TopPair.ofSubsetMap (𝟙 Y) h₂ =
      TopPair.ofSubsetMap (𝟙 Y) (h₂.comp h₁) :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq h₁ h₂ (h₂.comp h₁) (Category.id_comp _)

/-- Excision isomorphism `H^m(X, K_Xᶜ ∪ L_Xᶜ) ≅ H^m(U ∩ V, (U ∩ V) \ (K ∩ L))`. -/
lemma isIso_interUVPairHom {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (m : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (interUVPairHom K L) m) := by
  have hcompl : ((compactsImageSub (compactsInterUV K L) : Set X)ᶜ) =
      ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) := by
    rw [coe_compactsInterUV_map, Set.compl_inter]
  let e : TopPair.ofSubset ((compactsImageSub (compactsInterUV K L) : Set X)ᶜ) ≅
      TopPair.ofSubset ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) :=
    { hom := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset hcompl.subset)
      inv := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset hcompl.superset)
      hom_inv_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)
      inv_hom_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _) }
  rw [interUVPairHom_eq_comp K L, TopPair.singularCohomologyMap_comp]
  have h1 : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) e.hom m) :=
    ⟨TopPair.singularCohomologyMap e.inv m,
      by rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id, TopPair.singularCohomologyMap_id],
      by rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id, TopPair.singularCohomologyMap_id]⟩
  have h2 : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))
        (TopCat.mapsTo_compl_compacts_map Subtype.val_injective (compactsInterUV K L))) m) :=
    TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map
      (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) (compactsInterUV K L) m
  infer_instance

/-- The connecting map on a single pair `(K, L)` from `H^p(X, (K_X ⊔ L_X)ᶜ)` to `H^m_c(U ∩ V)`. -/
def csMVδCompAux {U V : Set X} (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V))
    (p m : ℕ) (h : p + 1 = m := by lia) :
    (TopPair.ofSubset ((compactsImageSub K ⊔ compactsImageSub L : Compacts X) : Set X)ᶜ
      ).singularCohomology ratMod ℚ ratMod p ⟶
      (TopCat.of ↥(U ∩ V)).compactSupportCohomology ratMod ℚ ratMod m :=
  TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 X) (mapsTo_inter_to_compl_sup (compactsImageSub K)
        (compactsImageSub L))) p ≫
    relCochainMVδ (compactsImageSub K).isCompact.isClosed.isOpen_compl
      (compactsImageSub L).isCompact.isClosed.isOpen_compl p m h ≫
    TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
    TopCat.compactSupportCohomologyι m (compactsInterUV K L)

/-- Unfolding formula for `csMVδCompAux K L`. -/
lemma csMVδCompAux_eq {U V : Set X} (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V))
    (p m : ℕ) (h : p + 1 = m := by lia) :
    csMVδCompAux K L p m h =
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (mapsTo_inter_to_compl_sup (compactsImageSub K)
            (compactsImageSub L))) p ≫
        relCochainMVδ (compactsImageSub K).isCompact.isClosed.isOpen_compl
          (compactsImageSub L).isCompact.isClosed.isOpen_compl p m h ≫
        TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
        TopCat.compactSupportCohomologyι m (compactsInterUV K L) := by rfl

/-- Enlarging `(K, L)` to `(K', L')` is compatible with `csMVδCompAux`. -/
@[reassoc]
lemma csMVδCompAux_mono {U V : Set X}
    {K K' : Compacts (TopCat.of ↥U)} {L L' : Compacts (TopCat.of ↥V)}
    (hK : K ≤ K') (hL : L ≤ L') (p m : ℕ) (h : p + 1 = m := by lia) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (TopCat.mapsTo_id_compl_compacts (sup_le_sup (Compacts.map_mono _ _ hK)
          (Compacts.map_mono _ _ hL)))) p ≫
      csMVδCompAux K' L' p m h = csMVδCompAux K L p m h := by
  have hA : ((compactsImageSub K' : Set X)ᶜ) ⊆ (compactsImageSub K : Set X)ᶜ :=
    Set.compl_subset_compl.2 (Compacts.map_mono _ _ hK)
  have hB : ((compactsImageSub L' : Set X)ᶜ) ⊆ (compactsImageSub L : Set X)ᶜ :=
    Set.compl_subset_compl.2 (Compacts.map_mono _ _ hL)
  rw [csMVδCompAux_eq K' L' p m h, csMVδCompAux_eq K L p m h]
  rw [← TopPair.singularCohomologyMap_comp_assoc]
  have h1 : TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_inter_to_compl_sup (compactsImageSub K') (compactsImageSub L')) ≫
      TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts
        (sup_le_sup (Compacts.map_mono _ _ hK) (Compacts.map_mono _ _ hL))) =
      TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset (Set.inter_subset_inter hA hB)) ≫
        TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_inter_to_compl_sup (compactsImageSub K) (compactsImageSub L)) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl
  rw [h1, TopPair.singularCohomologyMap_comp_assoc,
    ← relCochainMVδ_naturality_assoc
      (compactsImageSub K').isCompact.isClosed.isOpen_compl
      (compactsImageSub L').isCompact.isClosed.isOpen_compl
      (compactsImageSub K).isCompact.isClosed.isOpen_compl
      (compactsImageSub L).isCompact.isClosed.isOpen_compl hA hB p m h,
    ← TopPair.singularCohomologyMap_comp_assoc]
  have h2 : interUVPairHom K' L' ≫
        TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset (Set.union_subset_union hA hB)) =
      TopPair.ofSubsetMap (𝟙 _) (TopCat.mapsTo_id_compl_compacts (compactsInterUV_mono hK hL)) ≫
        interUVPairHom K L :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  rw [h2, TopPair.singularCohomologyMap_comp_assoc,
    TopCat.singularCohomologyMap_comp_compactSupportCohomologyι m (compactsInterUV_mono hK hL)]

/-- `restrict ≫ csMVδCompAux K L` is independent of the choice of `(K, L)` covering `M`. -/
lemma restrict_comp_csMVδCompAux_eq {U V : Set X} {M : Compacts X}
    {K₁ K₂ : Compacts (TopCat.of ↥U)} {L₁ L₂ : Compacts (TopCat.of ↥V)}
    (h₁ : M ≤ compactsImageSub K₁ ⊔ compactsImageSub L₁)
    (h₂ : M ≤ compactsImageSub K₂ ⊔ compactsImageSub L₂) (p m : ℕ) (h : p + 1 = m := by lia) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts h₁))
        p ≫ csMVδCompAux K₁ L₁ p m h =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts h₂))
        p ≫ csMVδCompAux K₂ L₂ p m h := by
  have hle1 : compactsImageSub K₁ ⊔ compactsImageSub L₁ ≤
      compactsImageSub (K₁ ⊔ K₂) ⊔ compactsImageSub (L₁ ⊔ L₂) :=
    sup_le_sup (Compacts.map_mono _ _ le_sup_left) (Compacts.map_mono _ _ le_sup_left)
  have hle2 : compactsImageSub K₂ ⊔ compactsImageSub L₂ ≤
      compactsImageSub (K₁ ⊔ K₂) ⊔ compactsImageSub (L₁ ⊔ L₂) :=
    sup_le_sup (Compacts.map_mono _ _ le_sup_right) (Compacts.map_mono _ _ le_sup_right)
  calc
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts h₁))
        p ≫ csMVδCompAux K₁ L₁ p m h
      = TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts h₁)) p ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts hle1)) p ≫
        csMVδCompAux (K₁ ⊔ K₂) (L₁ ⊔ L₂) p m h := by
          rw [csMVδCompAux_mono le_sup_left le_sup_left p m h]
    _ = TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts (h₁.trans hle1))) p ≫
        csMVδCompAux (K₁ ⊔ K₂) (L₁ ⊔ L₂) p m h := by
          rw [TopCat.singularCohomologyMap_ofSubsetMap_id_trans_assoc h₁ hle1 p]
    _ = TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts h₂)) p ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts hle2)) p ≫
        csMVδCompAux (K₁ ⊔ K₂) (L₁ ⊔ L₂) p m h := by
          rw [TopCat.singularCohomologyMap_ofSubsetMap_id_trans_assoc h₂ hle2 p]
    _ = TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts h₂)) p ≫
        csMVδCompAux K₂ L₂ p m h := by
          rw [csMVδCompAux_mono le_sup_right le_sup_right p m h]

variable [LocallyCompactSpace X]

/-- **The connecting morphism of the compactly supported Mayer–Vietoris sequence**:
`csMVδ : H^p_c(X; ℚ) ⟶ H^m_c(U ∩ V; ℚ)` (`p + 1 = m`). -/
def csMVδ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p m : ℕ) (h : p + 1 = m := by lia) :
    X.compactSupportCohomology ratMod ℚ ratMod p ⟶
      (TopCat.of ↥(U ∩ V)).compactSupportCohomology ratMod ℚ ratMod m :=
  TopCat.compactSupportCohomologyDesc
    (fun M ↦
      let hKL := exists_compacts_union_subset hU hV hUV M
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts hKL.choose_spec.choose_spec)) p ≫
        csMVδCompAux hKL.choose hKL.choose_spec.choose p m h)
    (fun M₁ M₂ hM ↦ by
      dsimp only
      let hKL₁ := exists_compacts_union_subset hU hV hUV M₁
      let hKL₂ := exists_compacts_union_subset hU hV hUV M₂
      rw [TopCat.singularCohomologyMap_ofSubsetMap_id_trans_assoc hM
        hKL₂.choose_spec.choose_spec p]
      exact restrict_comp_csMVδCompAux_eq (hM.trans hKL₂.choose_spec.choose_spec)
        hKL₁.choose_spec.choose_spec p m h)

/-- On `H^p(X, (K_X ⊔ L_X)ᶜ)`, `csMVδ` is given explicitly by `csMVδCompAux K L`. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyι_comp_csMVδ {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V))
    (p m : ℕ) (h : p + 1 = m := by lia) :
    TopCat.compactSupportCohomologyι p (compactsImageSub K ⊔ compactsImageSub L) ≫
        csMVδ hU hV hUV p m h = csMVδCompAux K L p m h := by
  rw [csMVδ, TopCat.compactSupportCohomologyι_desc]
  have hEq := restrict_comp_csMVδCompAux_eq
    (exists_compacts_union_subset hU hV hUV (compactsImageSub K ⊔ compactsImageSub L)
      ).choose_spec.choose_spec le_rfl p m h
  refine hEq.trans ?_
  have hid : TopPair.ofSubsetMap (𝟙 X)
      (TopCat.mapsTo_id_compl_compacts (le_refl (compactsImageSub K ⊔ compactsImageSub L))) =
      𝟙 _ := TopPair.ofSubsetMap_id _
  rw [hid, TopPair.singularCohomologyMap_id, Category.id_comp]

/-! ### Exactness of the Compactly Supported Mayer–Vietoris Sequence -/

omit [LocallyCompactSpace X] in
/-- Auxiliary identity: restricting from `(X, K_Xᶜ ∪ L_Xᶜ)` to `(U ∩ V, (U ∩ V) \ (K ∩ L))`,
extending to `(U, U \ (K ∩ L))`, and enlarging to `(U, U \ K)` matches restricting to `(X, K_Xᶜ)`
and excising to `(U, U \ K)`. -/
private lemma interUVPairHom_comp_inv_left {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (m : ℕ) :
    TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_incl_inter_left hV) (compactsInterUV K L) m).inv ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (TopCat.mapsTo_id_compl_compacts (compactsInterUV_map_left_le K L))) m =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_id_of_subset Set.subset_union_left)) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_subtypeVal_hom hU) K m).hom := by
  let fUKL : TopPair.ofSubset
      (((compactsInterUV K L).map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))
        (ContinuousMap.inclusion Set.inter_subset_left).continuous : Set (TopCat.of ↥U))ᶜ) ⟶
      TopPair.ofSubset ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) :=
    TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) (fun ⟨x, hxU⟩ hx ↦ by
      rw [Set.mem_compl_iff] at hx
      rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, ← not_and_or]
      rintro ⟨hxK, hxL⟩
      have hxV : x ∈ V := by obtain ⟨⟨v, hv⟩, -, hvy⟩ := hxL; cases hvy; exact hv
      exact hx ⟨⟨x, hxU, hxV⟩, ⟨hxK, hxL⟩, rfl⟩)
  have h1 : TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_incl_inter_left hV) (compactsInterUV K L) m).inv =
      TopPair.singularCohomologyMap fUKL m := by
    rw [Iso.comp_inv_eq, TopCat.singularCohomologyComplCompactsMapIso_hom,
      ← TopPair.singularCohomologyMap_comp]
    exact congrArg (TopPair.singularCohomologyMap · m)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x; rfl)).symm
  rw [← Category.assoc, h1, ← TopPair.singularCohomologyMap_comp,
    TopCat.singularCohomologyComplCompactsMapIso_hom, ← TopPair.singularCohomologyMap_comp]
  exact congrArg (TopPair.singularCohomologyMap · m)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp))

omit [LocallyCompactSpace X] in
private lemma interUVPairHom_comp_inv_right {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (m : ℕ) :
    TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_incl_inter_right hU) (compactsInterUV K L) m).inv ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (TopCat.mapsTo_id_compl_compacts (compactsInterUV_map_right_le K L))) m =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_id_of_subset Set.subset_union_right)) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_subtypeVal_hom hV) L m).hom := by
  let fVKL : TopPair.ofSubset
      (((compactsInterUV K L).map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))
        (ContinuousMap.inclusion Set.inter_subset_right).continuous : Set (TopCat.of ↥V))ᶜ) ⟶
      TopPair.ofSubset ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) :=
    TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) (fun ⟨x, hxV⟩ hx ↦ by
      rw [Set.mem_compl_iff] at hx
      rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, ← not_and_or]
      rintro ⟨hxK, hxL⟩
      have hxU : x ∈ U := by obtain ⟨⟨u, hu⟩, -, huy⟩ := hxK; cases huy; exact hu
      exact hx ⟨⟨x, hxU, hxV⟩, ⟨hxK, hxL⟩, rfl⟩)
  have h1 : TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_incl_inter_right hU) (compactsInterUV K L) m).inv =
      TopPair.singularCohomologyMap fVKL m := by
    rw [Iso.comp_inv_eq, TopCat.singularCohomologyComplCompactsMapIso_hom,
      ← TopPair.singularCohomologyMap_comp]
    exact congrArg (TopPair.singularCohomologyMap · m)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x; rfl)).symm
  rw [← Category.assoc, h1, ← TopPair.singularCohomologyMap_comp,
    TopCat.singularCohomologyComplCompactsMapIso_hom, ← TopPair.singularCohomologyMap_comp]
  exact congrArg (TopPair.singularCohomologyMap · m)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp))

omit [LocallyCompactSpace X] in
private lemma interUVPairHom_comp_extend_left {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (m : ℕ) :
    TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
        TopCat.compactSupportCohomologyι m (compactsInterUV K L) ≫
        TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_left hV) m =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_id_of_subset Set.subset_union_left)) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_subtypeVal_hom hU) K m).hom ≫
        TopCat.compactSupportCohomologyι m K := by
  rw [TopCat.compactSupportCohomologyι_comp_extend,
    ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι m
      (compactsInterUV_map_left_le K L),
    ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc (TopPair.singularCohomologyMap (interUVPairHom K L) m),
    interUVPairHom_comp_inv_left hU hV K L m, Category.assoc]

omit [LocallyCompactSpace X] in
private lemma interUVPairHom_comp_extend_right {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (m : ℕ) :
    TopPair.singularCohomologyMap (interUVPairHom K L) m ≫
        TopCat.compactSupportCohomologyι m (compactsInterUV K L) ≫
        TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_right hU) m =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_id_of_subset Set.subset_union_right)) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_subtypeVal_hom hV) L m).hom ≫
        TopCat.compactSupportCohomologyι m L := by
  rw [TopCat.compactSupportCohomologyι_comp_extend,
    ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι m
      (compactsInterUV_map_right_le K L),
    ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc (TopPair.singularCohomologyMap (interUVPairHom K L) m),
    interUVPairHom_comp_inv_right hU hV K L m, Category.assoc]

/-- The composite `csMVδ ≫ csMVToBiprod` vanishes. -/
@[reassoc (attr := simp)]
lemma csMVδ_toBiprod {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p m : ℕ) (h : p + 1 = m := by lia) :
    csMVδ hU hV hUV p m h ≫ csMVToBiprod hU hV m = 0 := by
  refine TopCat.compactSupportCohomology_hom_ext fun M ↦ ?_
  obtain ⟨K, L, hM⟩ := exists_compacts_union_subset hU hV hUV M
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι p hM, Category.assoc,
    Category.assoc, compactSupportCohomologyι_comp_csMVδ_assoc hU hV hUV K L p m h, comp_zero]
  suffices hsuff : csMVδCompAux K L p m h ≫ csMVToBiprod hU hV m = 0 by
    rw [hsuff, comp_zero]
  apply biprod.hom_ext
  · rw [zero_comp, Category.assoc, csMVToBiprod_fst, csMVδCompAux, Category.assoc, Category.assoc,
      Category.assoc, interUVPairHom_comp_extend_left hU hV K L m, ← relCochainMVToBiprod_fst]
    simp only [Category.assoc, relCochainMVδ_toBiprod_assoc, zero_comp, comp_zero]
  · rw [zero_comp, Category.assoc, csMVToBiprod_snd, Preadditive.comp_neg, csMVδCompAux,
      Category.assoc, Category.assoc, Category.assoc,
      interUVPairHom_comp_extend_right hU hV K L m, ← Preadditive.comp_neg,
      ← Preadditive.comp_neg, ← Preadditive.neg_comp, ← relCochainMVToBiprod_snd]
    simp only [Category.assoc, relCochainMVδ_toBiprod_assoc, zero_comp, comp_zero]

/-- The composite `csMVFromBiprod ≫ csMVδ` vanishes. -/
@[reassoc (attr := simp)]
lemma csMVFromBiprod_δ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p m : ℕ) (h : p + 1 = m := by lia) :
    csMVFromBiprod hU hV p ≫ csMVδ hU hV hUV p m h = 0 := by
  apply biprod.hom_ext'
  · rw [comp_zero, inl_csMVFromBiprod_assoc]
    refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
    rw [TopCat.compactSupportCohomologyι_comp_extend_assoc, comp_zero]
    have hle : compactsImageSub K ≤
        compactsImageSub K ⊔ compactsImageSub (⊥ : Compacts (TopCat.of ↥V)) :=
      le_sup_left
    rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι p hle, Category.assoc,
      compactSupportCohomologyι_comp_csMVδ hU hV hUV K ⊥ p m h, csMVδCompAux]
    have hcomp :
        TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hle)) p ≫
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
            (mapsTo_inter_to_compl_sup (compactsImageSub K)
              (compactsImageSub (⊥ : Compacts (TopCat.of ↥V))))) p =
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
            (mapsTo_id_of_subset Set.inter_subset_left)) p := by
      rw [← TopPair.singularCohomologyMap_comp]
      exact congrArg (TopPair.singularCohomologyMap · p) (ofSubsetMap_id_comp _ _)
    rw [← Category.assoc (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (TopCat.mapsTo_id_compl_compacts hle)) p), hcomp, ← inl_relCochainMVFromBiprod,
      Category.assoc,
      relCochainMVFromBiprod_δ_assoc (compactsImageSub K).isCompact.isClosed.isOpen_compl
        (compactsImageSub (⊥ : Compacts (TopCat.of ↥V))).isCompact.isClosed.isOpen_compl p m h,
      zero_comp, comp_zero, comp_zero]
  · rw [comp_zero, inr_csMVFromBiprod_assoc]
    refine TopCat.compactSupportCohomology_hom_ext fun L ↦ ?_
    rw [TopCat.compactSupportCohomologyι_comp_extend_assoc, comp_zero]
    have hle : compactsImageSub L ≤
        compactsImageSub (⊥ : Compacts (TopCat.of ↥U)) ⊔ compactsImageSub L :=
      le_sup_right
    rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι p hle, Category.assoc,
      compactSupportCohomologyι_comp_csMVδ hU hV hUV ⊥ L p m h, csMVδCompAux]
    have hcomp :
        TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hle)) p ≫
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
            (mapsTo_inter_to_compl_sup (compactsImageSub (⊥ : Compacts (TopCat.of ↥U)))
              (compactsImageSub L))) p =
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
            (mapsTo_id_of_subset Set.inter_subset_right)) p := by
      rw [← TopPair.singularCohomologyMap_comp]
      exact congrArg (TopPair.singularCohomologyMap · p) (ofSubsetMap_id_comp _ _)
    rw [← Category.assoc (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (TopCat.mapsTo_id_compl_compacts hle)) p), hcomp, ← inr_relCochainMVFromBiprod,
      Category.assoc,
      relCochainMVFromBiprod_δ_assoc
        (compactsImageSub (⊥ : Compacts (TopCat.of ↥U))).isCompact.isClosed.isOpen_compl
        (compactsImageSub L).isCompact.isClosed.isOpen_compl p m h,
      zero_comp, comp_zero, comp_zero]

/-- **Exactness of compactly supported Mayer–Vietoris at `H^m_c(U ∩ V; ℚ)`.** -/
theorem csMV_exact₁ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p m : ℕ) (h : p + 1 = m := by lia) :
    (ShortComplex.mk _ _ (csMVδ_toBiprod hU hV hUV p m h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  let MU := (TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod m
  let MV := (TopCat.of ↥V).compactSupportCohomology ratMod ℚ ratMod m
  have hx1 : TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_left (U := U) hV) m
      x = 0 := by
    have h1 := congrArg (fun z ↦ (biprod.fst : MU ⊞ MV ⟶ MU) z) hx
    rw [← ConcreteCategory.comp_apply, csMVToBiprod_fst, map_zero] at h1
    exact h1
  have hx2 : TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_right (V := V) hU) m
      x = 0 := by
    have h2 := congrArg (fun z ↦ (biprod.snd : MU ⊞ MV ⟶ MV) z) hx
    rw [← ConcreteCategory.comp_apply, csMVToBiprod_snd, map_zero] at h2
    change -(TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_right (V := V) hU) m
      x) = 0 at h2
    exact neg_eq_zero.1 h2
  obtain ⟨N, -, y₀, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  rw [← ConcreteCategory.comp_apply, TopCat.compactSupportCohomologyι_comp_extend,
    ConcreteCategory.comp_apply, TopCat.compactSupportCohomologyι_eq_zero_iff] at hx1 hx2
  obtain ⟨K, hNK, hK0⟩ := hx1
  obtain ⟨L, hNL, hL0⟩ := hx2
  have hNle : N ≤ compactsInterUV K L := le_compactsInterUV_of_maps N hNK hNL
  let y := TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
    (TopCat.mapsTo_id_compl_compacts hNle)) m y₀
  have hy_eq : TopCat.compactSupportCohomologyι m (compactsInterUV K L) y =
      TopCat.compactSupportCohomologyι m N y₀ :=
    TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply m hNle y₀
  have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (interUVPairHom K L) m) := isIso_interUVPairHom hU hV K L m
  let eUV := asIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
    (interUVPairHom K L) m)
  let z := eUV.inv y
  have hz_map : TopPair.singularCohomologyMap (interUVPairHom K L) m z = y :=
    eUV.inv_hom_id_apply y
  have hz_left : TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset Set.subset_union_left)) m z = 0 := by
    let eU := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
      (isOpenEmbedding_subtypeVal_hom hU) K m
    apply (ModuleCat.mono_iff_injective eU.hom).1 inferInstance
    rw [map_zero]
    have happ := ConcreteCategory.congr_hom (interUVPairHom_comp_inv_left hU hV K L m).symm z
    simp only [ConcreteCategory.comp_apply, hz_map] at happ
    rw [happ]
    have hnat := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyComplCompactsMapIso_inv_naturality (R := ratMod) (k := ℚ)
        (M := ratMod) (isOpenEmbedding_incl_inter_left (U := U) hV) hNle m) y₀
    simp only [ConcreteCategory.comp_apply] at hnat
    change TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
        (TopCat.mapsTo_id_compl_compacts (compactsInterUV_map_left_le K L))) m
      ((TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_incl_inter_left hV) (compactsInterUV K L) m).inv y) = 0
    rw [hnat, ← ConcreteCategory.comp_apply,
      TopCat.singularCohomologyMap_ofSubsetMap_id_trans
        (Compacts.map_mono _ _ hNle) (compactsInterUV_map_left_le K L) m]
    exact hK0
  have hz_right : TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset Set.subset_union_right)) m z = 0 := by
    let eV := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
      (isOpenEmbedding_subtypeVal_hom hV) L m
    apply (ModuleCat.mono_iff_injective eV.hom).1 inferInstance
    rw [map_zero]
    have happ := ConcreteCategory.congr_hom (interUVPairHom_comp_inv_right hU hV K L m).symm z
    simp only [ConcreteCategory.comp_apply, hz_map] at happ
    rw [happ]
    have hnat := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyComplCompactsMapIso_inv_naturality (R := ratMod) (k := ℚ)
        (M := ratMod) (isOpenEmbedding_incl_inter_right (V := V) hU) hNle m) y₀
    simp only [ConcreteCategory.comp_apply] at hnat
    change TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
        (TopCat.mapsTo_id_compl_compacts (compactsInterUV_map_right_le K L))) m
      ((TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_incl_inter_right hU) (compactsInterUV K L) m).inv y) = 0
    rw [hnat, ← ConcreteCategory.comp_apply,
      TopCat.singularCohomologyMap_ofSubsetMap_id_trans
        (Compacts.map_mono _ _ hNle) (compactsInterUV_map_right_le K L) m]
    exact hL0
  have hz_zero : relCochainMVToBiprod (compactsImageSub K : Set X)ᶜ
      (compactsImageSub L : Set X)ᶜ m z = 0 := by
    refine moduleCat_biprod_ext ?_ ?_
    · rw [map_zero, ← ConcreteCategory.comp_apply, relCochainMVToBiprod_fst]; exact hz_left
    · rw [map_zero, ← ConcreteCategory.comp_apply, relCochainMVToBiprod_snd]
      change -(TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_of_subset Set.subset_union_right)) m z) = 0
      rw [hz_right, neg_zero]
  obtain ⟨α, hα⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (relCochainMV_exact₁ (compactsImageSub K).isCompact.isClosed.isOpen_compl
      (compactsImageSub L).isCompact.isClosed.isOpen_compl p m h) z hz_zero
  let α' := TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (𝟙 X) (mapsTo_compl_sup_to_inter (compactsImageSub K)
      (compactsImageSub L))) p α
  refine ⟨TopCat.compactSupportCohomologyι p (compactsImageSub K ⊔ compactsImageSub L) α', ?_⟩
  rw [← ConcreteCategory.comp_apply, compactSupportCohomologyι_comp_csMVδ hU hV hUV K L p m h,
    csMVδCompAux]
  simp only [ConcreteCategory.comp_apply]
  have hcancel : TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 X) (mapsTo_inter_to_compl_sup (compactsImageSub K)
        (compactsImageSub L))) p α' = α := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hid : TopPair.ofSubsetMap (𝟙 X) (mapsTo_inter_to_compl_sup (compactsImageSub K)
          (compactsImageSub L)) ≫
        TopPair.ofSubsetMap (𝟙 X) (mapsTo_compl_sup_to_inter (compactsImageSub K)
          (compactsImageSub L)) =
        𝟙 (TopPair.ofSubset ((compactsImageSub K : Set X)ᶜ ∩ (compactsImageSub L : Set X)ᶜ)) :=
      (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)
    rw [hid, TopPair.singularCohomologyMap_id, ModuleCat.id_apply]
  rw [hcancel, hα, hz_map, hy_eq]

/-- **Exactness of compactly supported Mayer–Vietoris at `H^p_c(U; ℚ) ⊞ H^p_c(V; ℚ)`.** -/
theorem csMV_exact₂ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p : ℕ) :
    (ShortComplex.mk _ _ (csMVToBiprod_fromBiprod hU hV p)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro xy hxy
  let MU := (TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod p
  let MV := (TopCat.of ↥V).compactSupportCohomology ratMod ℚ ratMod p
  let xU : MU := (biprod.fst : MU ⊞ MV ⟶ MU) xy
  let xV : MV := (biprod.snd : MU ⊞ MV ⟶ MV) xy
  have hxy_decomp : (biprod.inl : MU ⟶ MU ⊞ MV) xU + (biprod.inr : MV ⟶ MU ⊞ MV) xV = xy :=
    moduleCat_biprod_decomp xy
  have hsum : TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hU) p xU +
      TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hV) p xV = 0 := by
    change csMVFromBiprod hU hV p xy = 0 at hxy
    rw [← hxy_decomp, map_add, ← ConcreteCategory.comp_apply (biprod.inl : MU ⟶ MU ⊞ MV),
      ← ConcreteCategory.comp_apply (biprod.inr : MV ⟶ MU ⊞ MV),
      inl_csMVFromBiprod, inr_csMVFromBiprod] at hxy
    exact hxy
  obtain ⟨K₀, -, u₀, hu₀⟩ := TopCat.exists_compactSupportCohomologyι_eq xU ⊥
  obtain ⟨L₀, -, v₀, hv₀⟩ := TopCat.exists_compactSupportCohomologyι_eq xV ⊥
  let u₀' := (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom hU) K₀ p).inv u₀
  let v₀' := (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom hV) L₀ p).inv v₀
  have hιsum : TopCat.compactSupportCohomologyι p (compactsImageSub K₀ ⊔ compactsImageSub L₀)
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts le_sup_left)) p u₀' +
       TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts le_sup_right)) p v₀') = 0 := by
    rw [map_add, TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p le_sup_left,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p le_sup_right]
    have hU' : TopCat.compactSupportCohomologyι p (compactsImageSub K₀) u₀' =
        TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hU) p xU := by
      rw [← hu₀, ← ConcreteCategory.comp_apply (TopCat.compactSupportCohomologyι p K₀),
        TopCat.compactSupportCohomologyι_comp_extend]
      rfl
    have hV' : TopCat.compactSupportCohomologyι p (compactsImageSub L₀) v₀' =
        TopCat.compactSupportCohomologyExtend (isOpenEmbedding_subtypeVal_hom hV) p xV := by
      rw [← hv₀, ← ConcreteCategory.comp_apply (TopCat.compactSupportCohomologyι p L₀),
        TopCat.compactSupportCohomologyι_comp_extend]
      rfl
    rw [hU', hV', hsum]
  obtain ⟨M, hM₀, hMzero⟩ := (TopCat.compactSupportCohomologyι_eq_zero_iff _).1 hιsum
  obtain ⟨K₁, L₁, hM₁⟩ := exists_compacts_union_subset hU hV hUV M
  let K := K₀ ⊔ K₁
  let L := L₀ ⊔ L₁
  have hK₀K : K₀ ≤ K := le_sup_left
  have hL₀L : L₀ ≤ L := le_sup_left
  have hMK : M ≤ compactsImageSub K ⊔ compactsImageSub L :=
    hM₁.trans (sup_le_sup (Compacts.map_mono _ _ le_sup_right) (Compacts.map_mono _ _ le_sup_right))
  let HK := (TopPair.ofSubset (compactsImageSub K : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p
  let HL := (TopPair.ofSubset (compactsImageSub L : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p
  let u' : HK := TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
    (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono _ _ hK₀K))) p u₀'
  let v' : HL := TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
    (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono _ _ hL₀L))) p v₀'
  have huv_zero : relCochainMVFromBiprod (compactsImageSub K : Set X)ᶜ
      (compactsImageSub L : Set X)ᶜ p
        ((biprod.inl : HK ⟶ HK ⊞ HL) u' + (biprod.inr : HL ⟶ HK ⊞ HL) v') = 0 := by
    rw [map_add, ← ConcreteCategory.comp_apply (biprod.inl : HK ⟶ HK ⊞ HL),
      ← ConcreteCategory.comp_apply (biprod.inr : HL ⟶ HK ⊞ HL),
      inl_relCochainMVFromBiprod, inr_relCochainMVFromBiprod]
    have hfacU : TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset Set.inter_subset_left) ≫
          TopPair.ofSubsetMap (𝟙 X)
            (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono _ _ hK₀K)) =
        TopPair.ofSubsetMap (𝟙 X)
            (mapsTo_inter_to_compl_sup (compactsImageSub K) (compactsImageSub L)) ≫
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hMK) ≫
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hM₀) ≫
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts le_sup_left) := by
      simp only [ofSubsetMap_id_comp]
    have hfacV : TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset Set.inter_subset_right) ≫
          TopPair.ofSubsetMap (𝟙 X)
            (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono _ _ hL₀L)) =
        TopPair.ofSubsetMap (𝟙 X)
            (mapsTo_inter_to_compl_sup (compactsImageSub K) (compactsImageSub L)) ≫
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hMK) ≫
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hM₀) ≫
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts le_sup_right) := by
      simp only [ofSubsetMap_id_comp]
    have h1 := ConcreteCategory.congr_hom
      (congrArg (TopPair.singularCohomologyMap · p) hfacU) u₀'
    have h2 := ConcreteCategory.congr_hom
      (congrArg (TopPair.singularCohomologyMap · p) hfacV) v₀'
    simp only [TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply] at h1 h2
    change _ + _ = 0
    rw [h1, h2, ← map_add, ← map_add, ← map_add, hMzero, map_zero, map_zero]
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (relCochainMV_exact₂ (compactsImageSub K).isCompact.isClosed.isOpen_compl
      (compactsImageSub L).isCompact.isClosed.isOpen_compl p) _ huv_zero
  have hwU : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset Set.subset_union_left)) p w = u' := by
    have h1 := congrArg (fun z ↦ (biprod.fst : HK ⊞ HL ⟶ HK) z) hw
    rw [← ConcreteCategory.comp_apply (relCochainMVToBiprod _ _ p), relCochainMVToBiprod_fst,
      map_add, ← ConcreteCategory.comp_apply (biprod.inl : HK ⟶ HK ⊞ HL),
      ← ConcreteCategory.comp_apply (biprod.inr : HL ⟶ HK ⊞ HL), biprod.inl_fst, biprod.inr_fst,
      ModuleCat.id_apply] at h1
    change _ = u' + 0 at h1
    rwa [add_zero] at h1
  have hwV : -TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset Set.subset_union_right)) p w = v' := by
    have h2 := congrArg (fun z ↦ (biprod.snd : HK ⊞ HL ⟶ HL) z) hw
    rw [← ConcreteCategory.comp_apply (relCochainMVToBiprod _ _ p), relCochainMVToBiprod_snd,
      map_add, ← ConcreteCategory.comp_apply (biprod.inl : HK ⟶ HK ⊞ HL),
      ← ConcreteCategory.comp_apply (biprod.inr : HL ⟶ HK ⊞ HL), biprod.inl_snd, biprod.inr_snd,
      ModuleCat.id_apply] at h2
    change -(TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_id_of_subset Set.subset_union_right)) p w) = 0 + v' at h2
    rwa [zero_add] at h2
  let wUV := TopPair.singularCohomologyMap (interUVPairHom K L) p w
  refine ⟨TopCat.compactSupportCohomologyι p (compactsInterUV K L) wUV, ?_⟩
  refine moduleCat_biprod_ext ?_ ?_
  · change (csMVToBiprod hU hV p ≫ biprod.fst) _ = xU
    rw [csMVToBiprod_fst]
    have h1 := ConcreteCategory.congr_hom (interUVPairHom_comp_extend_left hU hV K L p) w
    simp only [ConcreteCategory.comp_apply] at h1
    rw [h1, hwU]
    have hnat := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyComplCompactsMapIso_inv_naturality (R := ratMod) (k := ℚ)
        (M := ratMod) (isOpenEmbedding_subtypeVal_hom hU) hK₀K p) u₀
    simp only [ConcreteCategory.comp_apply] at hnat
    have hu' : u' = (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_subtypeVal_hom hU) K p).inv
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (TopCat.mapsTo_id_compl_compacts hK₀K)) p u₀) := hnat.symm
    rw [hu', Iso.inv_hom_id_apply,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hK₀K, hu₀]
  · change (csMVToBiprod hU hV p ≫ biprod.snd) _ = xV
    rw [csMVToBiprod_snd]
    change -(TopCat.compactSupportCohomologyExtend (isOpenEmbedding_incl_inter_right hU) p
      (TopCat.compactSupportCohomologyι p (compactsInterUV K L) wUV)) = xV
    have h2 := ConcreteCategory.congr_hom (interUVPairHom_comp_extend_right hU hV K L p) w
    simp only [ConcreteCategory.comp_apply] at h2
    rw [h2, ← map_neg, ← map_neg]
    change TopCat.compactSupportCohomologyι p L
      ((TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_subtypeVal_hom hV) L p).hom (-TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset Set.subset_union_right)) p w)) = xV
    rw [hwV]
    have hnat := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyComplCompactsMapIso_inv_naturality (R := ratMod) (k := ℚ)
        (M := ratMod) (isOpenEmbedding_subtypeVal_hom hV) hL₀L p) v₀
    simp only [ConcreteCategory.comp_apply] at hnat
    have hv' : v' = (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_subtypeVal_hom hV) L p).inv
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (TopCat.mapsTo_id_compl_compacts hL₀L)) p v₀) := hnat.symm
    rw [hv', Iso.inv_hom_id_apply,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hL₀L, hv₀]

omit [LocallyCompactSpace X] in
private lemma csMV_exact₃_hδα {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {K₀ K : Compacts (TopCat.of ↥U)} {L₀ L : Compacts (TopCat.of ↥V)}
    (hK₀K : K₀ ≤ K) (hL₀L : L₀ ≤ L) {N : Compacts (TopCat.of ↥(U ∩ V))}
    (hNKL : N ≤ compactsInterUV K L) (hNle : compactsInterUV K₀ L₀ ≤ N) {p m : ℕ} (h : p + 1 = m)
    (α₀ : (TopPair.ofSubset ((compactsImageSub K₀ ⊔ compactsImageSub L₀ : Compacts X) :
      Set X)ᶜ).singularCohomology ratMod ℚ ratMod p)
    (hNzero : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
        (TopCat.mapsTo_id_compl_compacts hNle)) m
      (TopPair.singularCohomologyMap (interUVPairHom K₀ L₀) m
        (relCochainMVδ (compactsImageSub K₀).isCompact.isClosed.isOpen_compl
          (compactsImageSub L₀).isCompact.isClosed.isOpen_compl p m h
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
            (mapsTo_inter_to_compl_sup (compactsImageSub K₀) (compactsImageSub L₀))) p α₀))) = 0) :
    relCochainMVδ (compactsImageSub K).isCompact.isClosed.isOpen_compl
      (compactsImageSub L).isCompact.isClosed.isOpen_compl p m h
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_inter_to_compl_sup (compactsImageSub K) (compactsImageSub L))) p
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts (sup_le_sup (Compacts.map_mono _ _ hK₀K)
            (Compacts.map_mono _ _ hL₀L)))) p α₀)) = 0 := by
  have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (interUVPairHom K L) m) := isIso_interUVPairHom hU hV K L m
  apply (ModuleCat.mono_iff_injective (TopPair.singularCohomologyMap (interUVPairHom K L) m)).1
    inferInstance
  rw [map_zero]
  have hA : ((compactsImageSub K : Set X)ᶜ) ⊆ (compactsImageSub K₀ : Set X)ᶜ :=
    Set.compl_subset_compl.2 (Compacts.map_mono _ _ hK₀K)
  have hB : ((compactsImageSub L : Set X)ᶜ) ⊆ (compactsImageSub L₀ : Set X)ᶜ :=
    Set.compl_subset_compl.2 (Compacts.map_mono _ _ hL₀L)
  have hα_eq :
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_inter_to_compl_sup (compactsImageSub K) (compactsImageSub L))) p
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl_compacts (sup_le_sup (Compacts.map_mono _ _ hK₀K)
            (Compacts.map_mono _ _ hL₀L)))) p α₀) =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset (Set.inter_subset_inter hA hB))) p
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_inter_to_compl_sup (compactsImageSub K₀) (compactsImageSub L₀))) p α₀) := by
    simp only [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      ofSubsetMap_id_comp]
  rw [hα_eq, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← relCochainMVδ_naturality_assoc
      (compactsImageSub K).isCompact.isClosed.isOpen_compl
      (compactsImageSub L).isCompact.isClosed.isOpen_compl
      (compactsImageSub K₀).isCompact.isClosed.isOpen_compl
      (compactsImageSub L₀).isCompact.isClosed.isOpen_compl hA hB p m h,
    ← TopPair.singularCohomologyMap_comp]
  have h2 : interUVPairHom K L ≫
        TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset (Set.union_subset_union hA hB)) =
      TopPair.ofSubsetMap (𝟙 _) (TopCat.mapsTo_id_compl_compacts hNKL) ≫
        TopPair.ofSubsetMap (𝟙 _) (TopCat.mapsTo_id_compl_compacts hNle) ≫
        interUVPairHom K₀ L₀ := by
    rw [← Category.assoc, ofSubsetMap_id_comp]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  rw [h2, TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    hNzero, map_zero]

omit [LocallyCompactSpace X] in
private lemma csMV_exact₃_lift_eq {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {K : Compacts (TopCat.of ↥U)} {L : Compacts (TopCat.of ↥V)} (p : ℕ)
    (α' : (TopPair.ofSubset ((compactsImageSub K ⊔ compactsImageSub L : Compacts X) :
      Set X)ᶜ).singularCohomology ratMod ℚ ratMod p)
    (uv' : ↥((TopPair.ofSubset (compactsImageSub K : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p ⊞
      (TopPair.ofSubset (compactsImageSub L : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p))
    (huv' : relCochainMVFromBiprod (compactsImageSub K : Set X)ᶜ
        (compactsImageSub L : Set X)ᶜ p uv' =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_inter_to_compl_sup (compactsImageSub K) (compactsImageSub L))) p α') :
    ∃ xy, csMVFromBiprod hU hV p xy =
      TopCat.compactSupportCohomologyι p (compactsImageSub K ⊔ compactsImageSub L) α' := by
  let HK := (TopPair.ofSubset (compactsImageSub K : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p
  let HL := (TopPair.ofSubset (compactsImageSub L : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p
  let u' : HK := (biprod.fst : HK ⊞ HL ⟶ HK) uv'
  let v' : HL := (biprod.snd : HK ⊞ HL ⟶ HL) uv'
  let u := (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom hU) K p).hom u'
  let v := (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom hV) L p).hom v'
  let MU := (TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod p
  let MV := (TopCat.of ↥V).compactSupportCohomology ratMod ℚ ratMod p
  refine ⟨(biprod.inl : MU ⟶ MU ⊞ MV) (TopCat.compactSupportCohomologyι p K u) +
    (biprod.inr : MV ⟶ MU ⊞ MV) (TopCat.compactSupportCohomologyι p L v), ?_⟩
  rw [map_add, ← ConcreteCategory.comp_apply (biprod.inl : MU ⟶ MU ⊞ MV),
    ← ConcreteCategory.comp_apply (biprod.inr : MV ⟶ MU ⊞ MV),
    inl_csMVFromBiprod, inr_csMVFromBiprod,
    ← ConcreteCategory.comp_apply (TopCat.compactSupportCohomologyι p K),
    ← ConcreteCategory.comp_apply (TopCat.compactSupportCohomologyι p L),
    TopCat.compactSupportCohomologyι_comp_extend, TopCat.compactSupportCohomologyι_comp_extend,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply,
    Iso.hom_inv_id_apply]
  change TopCat.compactSupportCohomologyι p (compactsImageSub K) u' +
    TopCat.compactSupportCohomologyι p (compactsImageSub L) v' = _
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p
      (le_sup_left : compactsImageSub K ≤ compactsImageSub K ⊔ compactsImageSub L),
    ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p
      (le_sup_right : compactsImageSub L ≤ compactsImageSub K ⊔ compactsImageSub L),
    ← map_add]
  congr 1
  have huv'_eq := (congrArg (relCochainMVFromBiprod (compactsImageSub K : Set X)ᶜ
    (compactsImageSub L : Set X)ᶜ p) (moduleCat_biprod_decomp uv')).trans huv'
  rw [map_add, ← ConcreteCategory.comp_apply (biprod.inl : HK ⟶ HK ⊞ HL),
    ← ConcreteCategory.comp_apply (biprod.inr : HL ⟶ HK ⊞ HL),
    inl_relCochainMVFromBiprod, inr_relCochainMVFromBiprod] at huv'_eq
  have hsum := congrArg (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
    (TopPair.ofSubsetMap (𝟙 X)
      (mapsTo_compl_sup_to_inter (compactsImageSub K) (compactsImageSub L))) p) huv'_eq
  simp only [map_add, ← ConcreteCategory.comp_apply (TopPair.singularCohomologyMap _ p),
    ← TopPair.singularCohomologyMap_comp, ofSubsetMap_id_comp, TopPair.ofSubsetMap_id,
    TopPair.singularCohomologyMap_id, ModuleCat.id_apply] at hsum
  exact hsum

/-- **Exactness of compactly supported Mayer–Vietoris at `H^p_c(X; ℚ)`.** -/
theorem csMV_exact₃ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p m : ℕ) (h : p + 1 = m := by lia) :
    (ShortComplex.mk _ _ (csMVFromBiprod_δ hU hV hUV p m h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨M, -, x₀, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  obtain ⟨K₀, L₀, hM⟩ := exists_compacts_union_subset hU hV hUV M
  let α₀ := TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
    (TopCat.mapsTo_id_compl_compacts hM)) p x₀
  have hx_eq : TopCat.compactSupportCohomologyι p (compactsImageSub K₀ ⊔ compactsImageSub L₀) α₀ =
      TopCat.compactSupportCohomologyι p M x₀ :=
    TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hM x₀
  rw [← hx_eq, ← ConcreteCategory.comp_apply,
    compactSupportCohomologyι_comp_csMVδ hU hV hUV K₀ L₀ p m h, csMVδCompAux,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TopCat.compactSupportCohomologyι_eq_zero_iff] at hx
  obtain ⟨N, hNle, hNzero⟩ := hx
  let K := K₀ ⊔ N.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))
    (ContinuousMap.inclusion Set.inter_subset_left).continuous
  let L := L₀ ⊔ N.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))
    (ContinuousMap.inclusion Set.inter_subset_right).continuous
  have hK₀K : K₀ ≤ K := le_sup_left; have hL₀L : L₀ ≤ L := le_sup_left
  have hNKL : N ≤ compactsInterUV K L := le_compactsInterUV_of_maps N le_sup_right le_sup_right
  have hδα := csMV_exact₃_hδα hU hV hK₀K hL₀L hNKL hNle h α₀ hNzero
  obtain ⟨uv', huv'⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (relCochainMV_exact₃ (compactsImageSub K).isCompact.isClosed.isOpen_compl
      (compactsImageSub L).isCompact.isClosed.isOpen_compl p m h) _ hδα
  have hKL : compactsImageSub K₀ ⊔ compactsImageSub L₀ ≤
      compactsImageSub K ⊔ compactsImageSub L :=
    sup_le_sup (Compacts.map_mono _ _ hK₀K) (Compacts.map_mono _ _ hL₀L)
  obtain ⟨xy, hxy⟩ := csMV_exact₃_lift_eq hU hV p (TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hKL)) p α₀) uv' huv'
  refine ⟨xy, hxy.trans ?_⟩
  rw [TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hKL, hx_eq]

end CompactSupportMV

end AlgebraicGeometry
