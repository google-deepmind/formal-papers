/-
Copyright (c) 2026 PaperLib. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib
-/
module

public import PaperLib.CategoryTheory.HigherToposAlgebra.CellPushout
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.MinimalTrivialization
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# Finite-Base Pullbacks, Compactness Reduction, and Trivial Kan Fibrations

This module provides the point-set and simplicial infrastructure needed to prove that geometric
realization sends Kan fibrations to Serre fibrations:

1. **Quotient and proper-map helpers** for pushouts in `TopCat.{u}`.
2. **Finite-base pullback preservation** (`SSet.isPullback_toTop_of_finite`): for finite simplicial
   sets `A, K` and morphisms `q : M ⟶ A`, `f : K ⟶ A`, geometric realization preserves the pullback
   square `|pullback q f| ≅ |M| ×_{|A|} |K|`.
3. **Compactness reduction** (`SSet.mem_serreFibrations_toTop_of_forall_finite`): `|p|` is a Serre
   fibration if its base change over every finite subcomplex `A : B.Subcomplex` is a Serre
   fibration.
4. **Trivial Kan fibrations** (`SSet.mem_serreFibrations_toTop_of_rlp_monomorphisms`): every
   morphism with the right lifting property with respect to all monomorphisms realizes to a Serre
   fibration.
5. **Single-cell peeling** (`SSet.exists_peel_simplex_of_finite`) and pullback stability of
   pushouts in `SSet` (`SSet.isPushout_pullback_sSet`).

## Main declarations

* `SSet.isPullback_fromPreimage`
* `SSet.isPullback_toTop_of_finite`
* `SSet.mem_serreFibrations_toTop_of_forall_finite`
* `SSet.mem_serreFibrations_toTop_of_rlp_monomorphisms`
* `SSet.exists_peel_simplex_of_finite`
* `SSet.isPushout_pullback_sSet`
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MorphismProperty HomotopicalAlgebra unitInterval

open scoped Topology

universe u

namespace SSet

/-! ### 1. Point-Set Topology Helpers for Pushouts and Quotients in `TopCat` -/

private def indiscreteTopCat (α : Type u) : TopCat.{u} :=
  @TopCat.of α ⊤

private def indiscreteHom {X : TopCat.{u}} {α : Type u} (f : X → α) :
    X ⟶ indiscreteTopCat α :=
  let _ : TopologicalSpace α := ⊤
  @TopCat.ofHom X (indiscreteTopCat α) _ ⊤ ⟨f, continuous_top⟩

/-- In a pushout square in `TopCat.{u}`, the bottom-right leg `s : Y ⟶ P` is injective on the
complement of `Set.range i`. -/
lemma inj_outside_of_isPushout_topCat {C X Y P : TopCat.{u}}
    {g : C ⟶ X} {i : C ⟶ Y} {i' : X ⟶ P} {s : Y ⟶ P} (hpo : IsPushout g i i' s)
    {y₁ y₂ : Y} (hy₁ : y₁ ∉ Set.range i) (heq : s y₁ = s y₂) : y₁ = y₂ := by
  classical
  let fX : X ⟶ indiscreteTopCat (ULift Bool) := indiscreteHom fun _ ↦ ULift.up false
  let fY : Y ⟶ indiscreteTopCat (ULift Bool) :=
    indiscreteHom fun y ↦ ULift.up (decide (y = y₁))
  have hcompat : g ≫ fX = i ≫ fY := by
    ext c
    change ULift.up false = ULift.up (decide (i c = y₁))
    have hne : i c ≠ y₁ := fun h ↦ hy₁ ⟨c, h⟩
    simp [hne]
  let h : P ⟶ indiscreteTopCat (ULift Bool) := hpo.desc fX fY hcompat
  have h1 : h (s y₁) = ULift.up true := by
    have h1' : h (s y₁) = fY y₁ := ConcreteCategory.congr_hom (hpo.inr_desc fX fY hcompat) y₁
    change h (s y₁) = ULift.up (decide (y₁ = y₁)) at h1'
    simpa using h1'
  have h2 : h (s y₂) = ULift.up (decide (y₂ = y₁)) :=
    ConcreteCategory.congr_hom (hpo.inr_desc fX fY hcompat) y₂
  have h12 : ULift.up (decide (y₂ = y₁)) = ULift.up true := h2.symm.trans (heq ▸ h1)
  exact (of_decide_eq_true (congrArg ULift.down h12)).symm

/-- Restricting a quotient map to the preimage of an open set yields a quotient map. -/
lemma isQuotientMap_restrictPreimage_of_isOpen {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : Topology.IsQuotientMap π) {V : Set Y} (hV : IsOpen V) :
    Topology.IsQuotientMap (V.restrictPreimage π) := by
  have hsurj : Function.Surjective (V.restrictPreimage π) := by
    intro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hπ.surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  refine ⟨.of_isOpen_preimage_iff_isOpen fun U ↦
      ⟨fun hU ↦ ?_, fun hU ↦ hU.preimage hπ.continuous.restrictPreimage⟩, hsurj⟩
  have hopen_X : IsOpen ((Subtype.val : π ⁻¹' V → X) '' (V.restrictPreimage π ⁻¹' U)) :=
    (hV.preimage hπ.continuous).isOpenMap_subtypeVal _ hU
  have hpre_eq : π ⁻¹' ((Subtype.val : V → Y) '' U) =
      (Subtype.val : π ⁻¹' V → X) '' (V.restrictPreimage π ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyU, hxy⟩
      have hxV : π x ∈ V := hxy.symm ▸ hy
      refine ⟨⟨x, hxV⟩, ?_, rfl⟩
      have hsub : V.restrictPreimage π ⟨x, hxV⟩ = ⟨y, hy⟩ := Subtype.ext hxy.symm
      simpa [Set.mem_preimage, hsub] using hyU
    · rintro ⟨⟨x', hx'⟩, hx'U, rfl⟩
      exact ⟨⟨π x', hx'⟩, hx'U, rfl⟩
  have hopen_Y : IsOpen ((Subtype.val : V → Y) '' U) :=
    hπ.isCoinducing.isOpen_preimage.1 (hpre_eq ▸ hopen_X)
  have hU_eq : U = (Subtype.val : V → Y) ⁻¹' ((Subtype.val : V → Y) '' U) :=
    (Set.preimage_image_eq U Subtype.val_injective).symm
  rw [hU_eq]
  exact hopen_Y.preimage continuous_subtypeVal

/-- Restricting a closed map to the preimage of any set yields a closed map. -/
lemma isClosedMap_restrictPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsClosedMap f) (S : Set Y) : IsClosedMap (S.restrictPreimage f) := by
  intro C hC
  rw [isClosed_induced_iff] at hC
  obtain ⟨D, hD, rfl⟩ := hC
  have himg : S.restrictPreimage f '' ((Subtype.val : f ⁻¹' S → X) ⁻¹' D) =
      (Subtype.val : S → Y) ⁻¹' (f '' D) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hx⟩, hxD, hxy⟩
      exact ⟨x, hxD, congrArg Subtype.val hxy⟩
    · rintro ⟨x, hxD, rfl⟩
      exact ⟨⟨x, hy⟩, hxD, rfl⟩
  rw [himg]
  exact (hf D hD).preimage continuous_subtypeVal

/-- If `π : X → Y` is proper and surjective, then `V.restrictPreimage π × id_F` is a quotient map
for every subset `V ⊆ Y` and every topological space `F`. -/
lemma isQuotientMap_prodMap_restrictPreimage_of_isProperMap {X Y F : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F] {π : X → Y}
    (hπ : IsProperMap π) (hsurj : Function.Surjective π) (V : Set Y) :
    Topology.IsQuotientMap (Prod.map (V.restrictPreimage π) (id : F → F)) := by
  have hclosed_prod : IsClosedMap (Prod.map π (id : F → F)) := hπ.universally_closed F
  let S : Set (Y × F) := V ×ˢ Set.univ
  have hclosed_S : IsClosedMap (S.restrictPreimage (Prod.map π (id : F → F))) :=
    isClosedMap_restrictPreimage hclosed_prod S
  let e₁ : (π ⁻¹' V) × F ≃ₜ ((Prod.map π (id : F → F)) ⁻¹' S) :=
    { toFun := fun p ↦ ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
      invFun := fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd) _
      continuous_invFun :=
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _).prodMk
          (continuous_snd.comp continuous_subtypeVal) }
  let e₂ : (S : Type _) ≃ₜ V × F :=
    { toFun := fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
      invFun := fun p ↦ ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _).prodMk
          (continuous_snd.comp continuous_subtypeVal)
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd) _ }
  have hcomp : Prod.map (V.restrictPreimage π) (id : F → F) =
      e₂ ∘ (S.restrictPreimage (Prod.map π (id : F → F))) ∘ e₁ := rfl
  have hclosed : IsClosedMap (Prod.map (V.restrictPreimage π) (id : F → F)) := by
    rw [hcomp]
    exact e₂.isClosedMap.comp (hclosed_S.comp e₁.isClosedMap)
  have hsurj' : Function.Surjective (Prod.map (V.restrictPreimage π) (id : F → F)) := by
    rintro ⟨⟨y, hy⟩, f⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨(⟨x, hy⟩, f), rfl⟩
  exact hclosed.isQuotientMap (hπ.continuous.restrictPreimage.prodMap continuous_id) hsurj'

/-- Homeomorphism identifying the preimage of a set under `Sum.elim f g` with the disjoint union
of the preimages under `f` and `g`. -/
@[expose] def sumElimPreimageHomeo {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Z} {g : Y → Z} {V : Set Z} {U₁ : Set X} {U₂ : Set Y}
    (h₁ : f ⁻¹' V = U₁) (h₂ : g ⁻¹' V = U₂) :
    (Sum.elim f g ⁻¹' V) ≃ₜ U₁ ⊕ U₂ where
  toFun x := match x with
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, h₁ ▸ ha⟩
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, h₂ ▸ hb⟩
  invFun s := ⟨Sum.elim (Sum.inl ∘ Subtype.val) (Sum.inr ∘ Subtype.val) s, by
    cases s with
    | inl a => exact h₁.symm ▸ a.property
    | inr b => exact h₂.symm ▸ b.property⟩
  left_inv x := by rcases x with ⟨a | b, _⟩ <;> rfl
  right_inv s := by cases s <;> rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a | b, h⟩
    · let S_L : Set (Sum.elim f g ⁻¹' V) :=
        (Subtype.val : Sum.elim f g ⁻¹' V → X ⊕ Y) ⁻¹' Set.range Sum.inl
      have hopen : IsOpen S_L := isOpen_range_inl.preimage continuous_subtypeVal
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨a, rfl⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      let k : S_L → U₁ := fun x ↦ match x with
        | ⟨⟨Sum.inl a, ha⟩, _⟩ => ⟨a, h₁ ▸ ha⟩
        | ⟨⟨Sum.inr _, _⟩, h⟩ => absurd h (by rintro ⟨_, h'⟩; cases h')
      have hk : Continuous k := by
        rw [continuous_induced_rng]
        have hco : Continuous (Sum.inl (β := Y) ∘ Subtype.val ∘ k) := by
          have heq : (Sum.inl (β := Y) ∘ Subtype.val ∘ k) = fun x : S_L ↦ x.val.val := by
            funext x
            rcases x with ⟨⟨a | b, h⟩, hh⟩
            · rfl
            · exact absurd hh (by rintro ⟨_, h'⟩; cases h')
          rw [heq]
          exact continuous_subtypeVal.comp continuous_subtypeVal
        exact Topology.IsEmbedding.inl.isInducing.continuous_iff.2 hco
      have hdom : S_L.domRestrict (fun x : Sum.elim f g ⁻¹' V ↦
          (match x with
          | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, h₁ ▸ ha⟩
          | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, h₂ ▸ hb⟩ : U₁ ⊕ U₂)) = Sum.inl ∘ k := by
        funext x
        rcases x with ⟨⟨a | b, h⟩, hh⟩
        · rfl
        · exact absurd hh (by rintro ⟨_, h'⟩; cases h')
      rw [hdom]
      exact continuous_inl.comp hk
    · let S_R : Set (Sum.elim f g ⁻¹' V) :=
        (Subtype.val : Sum.elim f g ⁻¹' V → X ⊕ Y) ⁻¹' Set.range Sum.inr
      have hopen : IsOpen S_R := isOpen_range_inr.preimage continuous_subtypeVal
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨b, rfl⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      let k : S_R → U₂ := fun x ↦ match x with
        | ⟨⟨Sum.inl _, _⟩, h⟩ => absurd h (by rintro ⟨_, h'⟩; cases h')
        | ⟨⟨Sum.inr b, hb⟩, _⟩ => ⟨b, h₂ ▸ hb⟩
      have hk : Continuous k := by
        rw [continuous_induced_rng]
        have hco : Continuous (Sum.inr (α := X) ∘ Subtype.val ∘ k) := by
          have heq : (Sum.inr (α := X) ∘ Subtype.val ∘ k) = fun x : S_R ↦ x.val.val := by
            funext x
            rcases x with ⟨⟨a | b, h⟩, hh⟩
            · exact absurd hh (by rintro ⟨_, h'⟩; cases h')
            · rfl
          rw [heq]
          exact continuous_subtypeVal.comp continuous_subtypeVal
        exact Topology.IsEmbedding.inr.isInducing.continuous_iff.2 hco
      have hdom : S_R.domRestrict (fun x : Sum.elim f g ⁻¹' V ↦
          (match x with
          | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, h₁ ▸ ha⟩
          | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, h₂ ▸ hb⟩ : U₁ ⊕ U₂)) = Sum.inr ∘ k := by
        funext x
        rcases x with ⟨⟨a | b, h⟩, hh⟩
        · exact absurd hh (by rintro ⟨_, h'⟩; cases h')
        · rfl
      rw [hdom]
      exact continuous_inr.comp hk
  continuous_invFun := Continuous.subtype_mk
    (Continuous.sumElim (continuous_inl.comp continuous_subtypeVal)
      (continuous_inr.comp continuous_subtypeVal)) _

/-- Homeomorphism identifying the preimage of `V` under `Sum.elim f g` with `g ⁻¹' V` when the
image of `f` is disjoint from `V`. -/
def sumElimPreimageRightHomeo {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Z} {g : Y → Z} {V : Set Z} (hdisj : ∀ x : X, f x ∉ V) :
    (Sum.elim f g ⁻¹' V) ≃ₜ (g ⁻¹' V) where
  toFun x := match x with
    | ⟨Sum.inl a, ha⟩ => absurd ha (hdisj a)
    | ⟨Sum.inr b, hb⟩ => ⟨b, hb⟩
  invFun b := ⟨Sum.inr b.val, b.property⟩
  left_inv x := by
    rcases x with ⟨a | b, h⟩
    · exact absurd h (hdisj a)
    · rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_induced_rng]
    have hco : Continuous (Sum.inr (α := X) ∘ Subtype.val ∘ fun x : Sum.elim f g ⁻¹' V ↦
        match x with
        | ⟨Sum.inl a, ha⟩ => absurd ha (hdisj a)
        | ⟨Sum.inr b, hb⟩ => ⟨b, hb⟩) := by
      have heq : (Sum.inr (α := X) ∘ Subtype.val ∘ fun x : Sum.elim f g ⁻¹' V ↦
          match x with
          | ⟨Sum.inl a, ha⟩ => absurd ha (hdisj a)
          | ⟨Sum.inr b, hb⟩ => ⟨b, hb⟩) = fun x : Sum.elim f g ⁻¹' V ↦ x.val := by
        funext x
        rcases x with ⟨a | b, h⟩
        · exact absurd h (hdisj a)
        · rfl
      rw [heq]
      exact continuous_subtypeVal
    exact Topology.IsEmbedding.inr.isInducing.continuous_iff.2 hco
  continuous_invFun := Continuous.subtype_mk (continuous_inr.comp continuous_subtypeVal) _

/-- A continuous map landing in the range of a closed embedding lifts continuously. -/
lemma continuous_lift_of_isClosedEmbedding {Z X Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    {i : X → Y} (hi : Topology.IsClosedEmbedding i) {g : Z → Y} (hg : Continuous g)
    (hrange : Set.range g ⊆ Set.range i) :
    ∃ g' : C(Z, X), i ∘ g' = g := by
  have hex : ∀ z : Z, ∃ x : X, i x = g z := fun z ↦ hrange ⟨z, rfl⟩
  choose f hf using hex
  have hfc : Continuous f := by
    rw [hi.isInducing.continuous_iff]
    convert hg using 1
    exact funext hf
  exact ⟨⟨f, hfc⟩, funext hf⟩

/-! ### 2. Pullback Squares for Preimages and Finite-Base Pullback Preservation -/

/-- For any morphism `q : E ⟶ B` and subcomplex `A : B.Subcomplex`, the preimage square is a
pullback square in `SSet.{u}`. -/
lemma isPullback_fromPreimage {E B : SSet.{u}} (q : E ⟶ B) (A : B.Subcomplex) :
    IsPullback (A.preimage q).ι (A.fromPreimage q) q A.ι := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ (Subcomplex.fromPreimage_ι A q).symm) ?_
  have hlift_le : ∀ s : PullbackCone q A.ι, Subcomplex.range s.fst ≤ A.preimage q := by
    intro s
    rintro Δ _ ⟨x, rfl⟩
    change q.app Δ (s.fst.app Δ x) ∈ A.obj Δ
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
    change q.app Δ (s.fst.app Δ x) = A.ι.app Δ (s.snd.app Δ x) at h
    rw [h]
    exact (s.snd.app Δ x).property
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.fst (hlift_le s))
    (fun s ↦ Subcomplex.lift_ι _ _)
    (fun s ↦ by
      rw [← cancel_mono A.ι, Category.assoc, Subcomplex.fromPreimage_ι,
        ← Category.assoc, Subcomplex.lift_ι, s.condition])
    (fun s m hm1 _ ↦ by
      rw [← cancel_mono (A.preimage q).ι, Subcomplex.lift_ι, hm1])

/-- For finite simplicial sets `A` and `K` and any morphisms `q : M ⟶ A`, `f : K ⟶ A`,
geometric realization preserves the pullback `|pullback q f| ≅ |M| ×_{|A|} |K|`. -/
theorem isPullback_toTop_of_finite {M A K : SSet.{u}} [A.Finite] [K.Finite]
    (q : M ⟶ A) (f : K ⟶ A) :
    IsPullback (toTop.map (pullback.fst q f)) (toTop.map (pullback.snd q f))
      (toTop.map q) (toTop.map f) := by
  let diag : A ⟶ A ⊗ A := CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A)
  have hmono_diag : Mono diag := by
    have : IsSplitMono diag := ⟨⟨fst A A, CartesianMonoidalCategory.lift_fst _ _⟩⟩
    infer_instance
  let Δ_A : (A ⊗ A).Subcomplex := Subcomplex.range diag
  let fq : K ⊗ M ⟶ A ⊗ A := f ⊗ₘ q
  let P : (K ⊗ M).Subcomplex := Δ_A.preimage fq
  have hP_comm : (P.ι ≫ snd K M) ≫ q = (P.ι ≫ fst K M) ≫ f := by
    have hmem : ∀ (Δ : SimplexCategoryᵒᵖ) (p : (P : SSet.{u}).obj Δ),
        q.app Δ (p.val.2) = f.app Δ (p.val.1) := by
      intro Δ p
      have hp : fq.app Δ p.val ∈ Δ_A.obj Δ := p.property
      obtain ⟨a, ha⟩ := hp
      exact (congrArg Prod.snd ha).symm.trans (congrArg Prod.fst ha)
    ext Δ p
    exact hmem Δ p
  let toPB : (P : SSet.{u}) ⟶ pullback q f :=
    pullback.lift (P.ι ≫ snd K M) (P.ι ≫ fst K M) hP_comm
  have hpb_mem : Subcomplex.range (CartesianMonoidalCategory.lift (pullback.snd q f)
      (pullback.fst q f)) ≤ P := by
    rintro Δ _ ⟨x, rfl⟩
    change ((f.app Δ ((pullback.snd q f).app Δ x), q.app Δ ((pullback.fst q f).app Δ x)) :
      (A ⊗ A).obj Δ) ∈ Δ_A.obj Δ
    refine ⟨(pullback.fst q f ≫ q).app Δ x, ?_⟩
    apply Prod.ext
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := q) (g := f)) Δ) x
    · rfl
  let fromPB : pullback q f ⟶ P :=
    Subcomplex.lift (CartesianMonoidalCategory.lift (pullback.snd q f) (pullback.fst q f)) hpb_mem
  have htoPB_fromPB : toPB ≫ fromPB = 𝟙 (P : SSet.{u}) := by
    rw [← cancel_mono P.ι, Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext <;> simp [toPB]
  have hfromPB_toPB : fromPB ≫ toPB = 𝟙 (pullback q f) := by
    apply pullback.hom_ext <;> simp [toPB, fromPB]
  let eP : (P : SSet.{u}) ≅ pullback q f :=
    { hom := toPB, inv := fromPB, hom_inv_id := htoPB_fromPB, inv_hom_id := hfromPB_toPB }
  have : IsIso (toTopProdComparison K M) := isIso_toTopProdComparison_of_finite K M
  have : IsIso (toTopProdComparison A A) := isIso_toTopProdComparison_of_finite A A
  let prodKM : |K ⊗ M| ≅ |K| ⊗ |M| := asIso (toTopProdComparison K M)
  let prodAA : |A ⊗ A| ≅ |A| ⊗ |A| := asIso (toTopProdComparison A A)
  let j : |P| ⟶ |K| ⊗ |M| := toTop.map P.ι ≫ prodKM.hom
  have hj_ce : Topology.IsClosedEmbedding j :=
    (TopCat.homeoOfIso prodKM).isClosedEmbedding.comp (isClosedEmbedding_toTop_map_of_mono P.ι)
  have hj_fst : j ≫ fst |K| |M| = toTop.map (P.ι ≫ fst K M) := by
    simp [j, prodKM, toTopProdComparison_fst]
  have hj_snd : j ≫ snd |K| |M| = toTop.map (P.ι ≫ snd K M) := by
    simp [j, prodKM, toTopProdComparison_snd]
  have hdiag_range : Set.range (toTop.map Δ_A.ι ≫ prodAA.hom) =
      Set.ofPred fun p : toTop.obj A × toTop.obj A ↦ p.1 = p.2 := by
    let eΔ : A ≅ Δ_A := asIso (Subcomplex.toRange diag)
    have heq : toTop.map eΔ.hom ≫ toTop.map Δ_A.ι ≫ prodAA.hom =
        CartesianMonoidalCategory.lift (𝟙 |A|) (𝟙 |A|) := by
      rw [← Category.assoc, ← toTop.map_comp, asIso_hom, Subcomplex.toRange_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, asIso_hom, toTopProdComparison_fst, ← toTop.map_comp,
          CartesianMonoidalCategory.lift_fst, toTop.map_id, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, asIso_hom, toTopProdComparison_snd, ← toTop.map_comp,
          CartesianMonoidalCategory.lift_snd, toTop.map_id, CartesianMonoidalCategory.lift_snd]
    ext ⟨a₁, a₂⟩
    constructor
    · rintro ⟨z, hz⟩
      let a : |A| := toTop.map eΔ.inv z
      have hza : toTop.map eΔ.hom a = z := by
        change (toTop.map eΔ.inv ≫ toTop.map eΔ.hom) z = z
        rw [← toTop.map_comp, eΔ.inv_hom_id, toTop.map_id]; rfl
      have h := ConcreteCategory.congr_hom heq a
      rw [ConcreteCategory.comp_apply, hza] at h
      have hpair : (a₁, a₂) = (a, a) := hz.symm.trans h
      exact (congrArg Prod.fst hpair).trans (congrArg Prod.snd hpair).symm
    · intro h12
      refine ⟨toTop.map eΔ.hom a₁, ?_⟩
      have h := ConcreteCategory.congr_hom heq a₁
      rw [ConcreteCategory.comp_apply] at h
      exact h.trans (Prod.ext rfl h12)
  have hj_range : Set.range j =
      Set.ofPred fun p : toTop.obj K × toTop.obj M ↦ toTop.map f p.1 = toTop.map q p.2 := by
    have hnat : prodKM.inv ≫ toTop.map fq ≫ prodAA.hom = toTop.map f ⊗ₘ toTop.map q := by
      rw [Iso.inv_comp_eq]
      exact toTopProdComparison_naturality f q
    ext ⟨k, m⟩
    constructor
    · rintro ⟨p, hp⟩
      have h1 : toTop.map (P.ι ≫ snd K M) p = m := by
        have := ConcreteCategory.congr_hom hj_snd p
        rw [ConcreteCategory.comp_apply, hp] at this
        exact this.symm
      have h2 : toTop.map (P.ι ≫ fst K M) p = k := by
        have := ConcreteCategory.congr_hom hj_fst p
        rw [ConcreteCategory.comp_apply, hp] at this
        exact this.symm
      change toTop.map f k = toTop.map q m
      rw [← h2, ← h1, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← toTop.map_comp, ← toTop.map_comp, hP_comm]
    · intro hkm
      let km : |K ⊗ M| := prodKM.inv (k, m)
      have hfq_mem : toTop.map fq km ∈ Set.range (toTop.map Δ_A.ι) := by
        have hcomp : prodAA.hom (toTop.map fq km) = (toTop.map f k, toTop.map q m) :=
          ConcreteCategory.congr_hom hnat (k, m)
        have hin : prodAA.hom (toTop.map fq km) ∈ Set.range (toTop.map Δ_A.ι ≫ prodAA.hom) := by
          rw [hdiag_range, hcomp]; exact hkm
        obtain ⟨z, hz⟩ := hin
        exact ⟨z, (TopCat.homeoOfIso prodAA).injective hz⟩
      have hkm_mem : km ∈ Set.range (toTop.map P.ι) := by
        rw [range_toTop_map_preimage_ι fq Δ_A]; exact hfq_mem
      obtain ⟨p, hp⟩ := hkm_mem
      refine ⟨p, ?_⟩
      change prodKM.hom (toTop.map P.ι p) = (k, m)
      rw [hp]
      change (prodKM.inv ≫ prodKM.hom) (k, m) = (k, m)
      rw [prodKM.inv_hom_id]; rfl
  have hsqP : IsPullback (toTop.map (P.ι ≫ snd K M)) (toTop.map (P.ι ≫ fst K M))
      (toTop.map q) (toTop.map f) := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk _ _
      (by rw [← toTop.map_comp, ← toTop.map_comp, hP_comm])) ?_
    have hlift : ∀ s : PullbackCone (toTop.map q) (toTop.map f),
        ∃ g' : C(s.pt, |P|), j ∘ g' = fun z ↦ (s.snd z, s.fst z) := fun s ↦
      continuous_lift_of_isClosedEmbedding hj_ce (s.snd.hom.continuous.prodMk s.fst.hom.continuous)
        (by
          rintro _ ⟨z, rfl⟩
          rw [hj_range]
          exact (ConcreteCategory.congr_hom s.condition z).symm)
    refine PullbackCone.IsLimit.mk _
      (fun s ↦ TopCat.ofHom (hlift s).choose)
      (fun s ↦ by
        ext z
        have hspec : j ((hlift s).choose z) = (s.snd z, s.fst z) :=
          congrFun (hlift s).choose_spec z
        have h := ConcreteCategory.congr_hom hj_snd ((hlift s).choose z)
        exact h.symm.trans (congrArg Prod.snd hspec))
      (fun s ↦ by
        ext z
        have hspec : j ((hlift s).choose z) = (s.snd z, s.fst z) :=
          congrFun (hlift s).choose_spec z
        have h := ConcreteCategory.congr_hom hj_fst ((hlift s).choose z)
        exact h.symm.trans (congrArg Prod.fst hspec))
      (fun s m hm1 hm2 ↦ by
        ext z
        apply hj_ce.injective
        have hspec : j ((hlift s).choose z) = (s.snd z, s.fst z) :=
          congrFun (hlift s).choose_spec z
        change j (m z) = j ((hlift s).choose z)
        rw [hspec]
        exact Prod.ext
          ((ConcreteCategory.congr_hom hj_fst (m z)).trans (ConcreteCategory.congr_hom hm2 z))
          ((ConcreteCategory.congr_hom hj_snd (m z)).trans (ConcreteCategory.congr_hom hm1 z)))
  refine hsqP.of_iso (toTop.mapIso eP) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, ← toTop.map_comp]
    dsimp [eP, toPB]; simp
  · rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, ← toTop.map_comp]
    dsimp [eP, toPB]; simp

/-! ### 3. Compactness Reduction and Trivial Kan Fibrations -/

/-- A morphism `p : E ⟶ B` in `SSet.{u}` realizes to a Serre fibration if its base change over
every finite subcomplex `A : B.Subcomplex` realizes to a Serre fibration. -/
theorem mem_serreFibrations_toTop_of_forall_finite {E B : SSet.{u}} (p : E ⟶ B)
    (h : ∀ (A : B.Subcomplex) [A.toSSet.Finite],
      TauCeti.TopCat.serreFibrations (toTop.map (A.fromPreimage p))) :
    TauCeti.TopCat.serreFibrations (toTop.map p) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro n f H hH
  obtain ⟨A, hAfin, hHA⟩ := exists_fin_subcx_of_isCompact (isCompact_range H.continuous)
  have hA_ce : Topology.IsClosedEmbedding (toTop.map A.ι) :=
    isClosedEmbedding_toTop_map_of_mono A.ι
  have hP_ce : Topology.IsClosedEmbedding (toTop.map (A.preimage p).ι) :=
    isClosedEmbedding_toTop_map_of_mono (A.preimage p).ι
  obtain ⟨H_A, hH_A⟩ := continuous_lift_of_isClosedEmbedding hA_ce H.continuous hHA
  have hf_range : Set.range f ⊆ Set.range (toTop.map (A.preimage p).ι) := by
    rw [range_toTop_map_preimage_ι p A]
    rintro _ ⟨y, rfl⟩
    change toTop.map p (f y) ∈ Set.range (toTop.map A.ι)
    rw [← hH y]
    exact hHA ⟨(0, y), rfl⟩
  obtain ⟨f_A, hf_A⟩ := continuous_lift_of_isClosedEmbedding hP_ce f.continuous hf_range
  have hH_A_0 : ∀ y, H_A (0, y) = toTop.map (A.fromPreimage p) (f_A y) := by
    intro y
    apply hA_ce.injective
    have h1 : toTop.map A.ι (toTop.map (A.fromPreimage p) (f_A y)) =
        toTop.map p (toTop.map (A.preimage p).ι (f_A y)) := by
      change (toTop.map (A.fromPreimage p) ≫ toTop.map A.ι) (f_A y) =
        (toTop.map (A.preimage p).ι ≫ toTop.map p) (f_A y)
      rw [← toTop.map_comp, ← toTop.map_comp, Subcomplex.fromPreimage_ι]
    rw [h1]
    have h2 : toTop.map A.ι (H_A (0, y)) = H (0, y) := congrFun hH_A (0, y)
    have h3 : toTop.map (A.preimage p).ι (f_A y) = f y := congrFun hf_A y
    rw [h2, h3, hH y]
  obtain ⟨G_A, hG_A, hG_A0⟩ :=
    (TauCeti.TopCat.mem_serreFibrations_iff_cube.1 (h A) n) f_A H_A hH_A_0
  refine ⟨(toTop.map (A.preimage p).ι).hom.comp G_A, funext fun z ↦ ?_, fun y ↦ ?_⟩
  · change (toTop.map (A.preimage p).ι ≫ toTop.map p) (G_A z) = H z
    rw [← toTop.map_comp, ← Subcomplex.fromPreimage_ι, toTop.map_comp,
      ConcreteCategory.comp_apply]
    have h1 : toTop.map (A.fromPreimage p) (G_A z) = H_A z := congrFun hG_A z
    rw [h1]
    exact congrFun hH_A z
  · change toTop.map (A.preimage p).ι (G_A (0, y)) = f y
    rw [hG_A0 y]
    exact congrFun hf_A y

/-- Every trivial Kan fibration (morphism with the right lifting property with respect to all
monomorphisms) realizes to a Serre fibration. -/
theorem mem_serreFibrations_toTop_of_rlp_monomorphisms {E B : SSet.{u}} {p : E ⟶ B}
    (hp : (monomorphisms SSet.{u}).rlp p) :
    TauCeti.TopCat.serreFibrations (toTop.map p) := by
  refine mem_serreFibrations_toTop_of_forall_finite p fun A _ ↦ ?_
  let p_A : (A.preimage p : SSet.{u}) ⟶ A.toSSet := A.fromPreimage p
  have hp_A : (monomorphisms SSet.{u}).rlp p_A :=
    ((monomorphisms SSet.{u}).rlp).of_isPullback (isPullback_fromPreimage p A) hp
  let g : (A.preimage p : SSet.{u}) ⟶ (A.preimage p : SSet.{u}) ⊗ A.toSSet :=
    CartesianMonoidalCategory.lift (𝟙 _) p_A
  have hmono_g : Mono g := by
    have : IsSplitMono g := ⟨⟨fst _ _, CartesianMonoidalCategory.lift_fst _ _⟩⟩
    infer_instance
  have : HasLiftingProperty g p_A := hp_A g (monomorphisms.infer_property g)
  have hsq : CommSq (𝟙 _) g p_A (snd (A.preimage p : SSet.{u}) A.toSSet) :=
    ⟨by simp [g]⟩
  let ret : RetractArrow p_A (snd (A.preimage p : SSet.{u}) A.toSSet) :=
    { i := Arrow.homMk g (𝟙 A.toSSet) (by simp [g])
      r := Arrow.homMk hsq.lift (𝟙 A.toSSet) (by simp)
      retract := by ext <;> simp }
  have hret_top : RetractArrow (toTop.map p_A)
      (toTop.map (snd (A.preimage p : SSet.{u}) A.toSSet)) :=
    ret.map toTop
  have hserre_snd : TauCeti.TopCat.serreFibrations
      (toTop.map (snd (A.preimage p : SSet.{u}) A.toSSet)) := by
    have : IsIso (toTopProdComparison A.toSSet (A.preimage p : SSet.{u})) :=
      isIso_toTopProdComparison_of_finite A.toSSet (A.preimage p : SSet.{u})
    let e : |((A.preimage p : SSet.{u}) ⊗ A.toSSet)| ≅
        |A.toSSet| ⊗ |(A.preimage p : SSet.{u})| :=
      toTop.mapIso (β_ _ A.toSSet) ≪≫ asIso (toTopProdComparison A.toSSet (A.preimage p : SSet.{u}))
    have hcomm : e.hom ≫ fst |A.toSSet| |(A.preimage p : SSet.{u})| =
        toTop.map (snd (A.preimage p : SSet.{u}) A.toSSet) := by
      dsimp [e]
      rw [Category.assoc, toTopProdComparison_fst, ← toTop.map_comp]
      simp
    rw [← hcomm]
    have hiso : TauCeti.TopCat.serreFibrations e.hom :=
      MorphismProperty.of_isIso TauCeti.TopCat.serreFibrations e.hom
    exact TauCeti.TopCat.serreFibrations.comp_mem _ _ hiso TauCeti.TopCat.mem_serreFibrations_fst
  exact TauCeti.TopCat.serreFibrations.of_retract hret_top hserre_snd

/-! ### 4. Peeling a Top-Dimensional Simplex and Pullbacks of Pushouts in `SSet` -/

/-- Any finite simplicial set `A` with at least one nondegenerate simplex can be written as a
pushout `A' ∪_{∂Δ[d]} Δ[d]` where `A'` is a subcomplex with strictly fewer nondegenerate
simplices. -/
lemma exists_peel_simplex_of_finite (A : SSet.{u}) [A.Finite] (hne : Nonempty A.N) :
    ∃ (d : ℕ) (A' : A.Subcomplex) (g : (∂Δ[d] : SSet.{u}) ⟶ A') (cell : (Δ[d] : SSet.{u}) ⟶ A),
      IsPushout g (boundary.{u} d).ι A'.ι cell ∧
      A'.preimage cell = boundary.{u} d ∧
      ∀ (h1 : Fintype A.N) (h2 : Fintype A'.toSSet.N),
        @Fintype.card A'.toSSet.N h2 < @Fintype.card A.N h1 := by
  classical
  let hN : Fintype A.N := Fintype.ofFinite A.N
  have hfin : (Finset.univ : Finset A.N).Nonempty := Finset.univ_nonempty_iff.2 hne
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset A.N)
    (fun x : A.N ↦ x.dim) hfin
  let d : ℕ := x₀.dim
  let A' : A.Subcomplex :=
    ⨆ (x : {x : A.N // x ≠ x₀}), Subcomplex.ofSimplex x.val.simplex
  have hx₀_notMem : x₀.simplex ∉ A'.obj (op ⦋d⦌) := by
    intro hmem
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
    obtain ⟨⟨x, hxne⟩, hxmem⟩ := hmem
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hxmem
    obtain ⟨f, hf⟩ := hxmem
    have hle : x.dim ≤ d := hx₀_max x (Finset.mem_univ x)
    have hf_mono : Mono f := by
      have hfac := image.fac f
      have hdeg : ¬ Function.Injective (factorThruImage f).toOrderHom → False := by
        intro hnotinj
        have hlt : (image f).len < d := by
          have h1 : (image f).len ≤ d := SimplexCategory.le_of_epi (factorThruImage f)
          rcases Nat.eq_or_lt_of_le h1 with heq | hlt
          · exfalso
            have hsurj : Function.Surjective (factorThruImage f).toOrderHom :=
              SimplexCategory.epi_iff_surjective.1 inferInstance
            have hbij : Function.Bijective (factorThruImage f).toOrderHom :=
              (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [heq]⟩
            exact hnotinj hbij.1
          · exact hlt
        have hmem_deg : x₀.simplex ∈ A.degenerate d := by
          rw [mem_degenerate_iff]
          refine ⟨(image f).len, hlt, factorThruImage f, inferInstance,
            A.map (image.ι f).op x.simplex, ?_⟩
          rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, hfac, hf]
        exact x₀.nonDegenerate hmem_deg
      rw [SimplexCategory.mono_iff_injective]
      by_contra hnot
      exact hdeg fun h ↦ hnot (by
        intro a b hab
        have hfa : (image.ι f).toOrderHom ((factorThruImage f).toOrderHom a) = f.toOrderHom a := by
          change (factorThruImage f ≫ image.ι f).toOrderHom a = f.toOrderHom a
          rw [hfac]
        have hfb : (image.ι f).toOrderHom ((factorThruImage f).toOrderHom b) = f.toOrderHom b := by
          change (factorThruImage f ≫ image.ι f).toOrderHom b = f.toOrderHom b
          rw [hfac]
        exact h ((SimplexCategory.mono_iff_injective.1 inferInstance)
          (hfa.trans (hab.trans hfb.symm))))
    have hge : d ≤ x.dim := SimplexCategory.le_of_mono f
    have hdim_eq : x.dim = d := le_antisymm hle hge
    have hf_iso : f = eqToHom (congrArg SimplexCategory.mk hdim_eq.symm) := by
      have hinj : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.1 hf_mono
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      have hmono : StrictMono f.toOrderHom := f.toOrderHom.monotone.strictMono_of_injective hinj
      have hle1 : ∀ j : Fin (d + 1), j.val ≤ (f.toOrderHom j).val := by
        intro j
        rcases j with ⟨j, hj⟩
        induction j with
        | zero => exact Nat.zero_le _
        | succ m ihm =>
          have hlt' : f.toOrderHom ⟨m, Nat.lt_of_succ_lt hj⟩ < f.toOrderHom ⟨m + 1, hj⟩ :=
            hmono (Fin.lt_def.2 (Nat.lt_succ_self m))
          have hlt'' : (f.toOrderHom ⟨m, Nat.lt_of_succ_lt hj⟩).val <
              (f.toOrderHom ⟨m + 1, hj⟩).val := hlt'
          have hm : m ≤ (f.toOrderHom ⟨m, Nat.lt_of_succ_lt hj⟩).val := ihm (Nat.lt_of_succ_lt hj)
          change m + 1 ≤ (f.toOrderHom ⟨m + 1, hj⟩).val
          omega
      have hle2 : ∀ j : Fin (d + 1), (f.toOrderHom j).val + (d - j.val) ≤ x.dim := by
        intro j
        induction hrem : d - j.val generalizing j with
        | zero =>
          have hlt_x : (f.toOrderHom j).val < x.dim + 1 := (f.toOrderHom j).isLt
          omega
        | succ m ihm =>
          have hjlt : j.val + 1 < d + 1 := by omega
          let j' : Fin (d + 1) := ⟨j.val + 1, hjlt⟩
          have hlt' : (f.toOrderHom j).val < (f.toOrderHom j').val :=
            hmono (Fin.lt_def.2 (Nat.lt_succ_self j.val))
          have ihj' := ihm j' (by change d - (j.val + 1) = m; omega)
          omega
      have := hle1 k
      have := hle2 k
      apply Fin.ext
      simpa [eqToHom_map] using (show (f.toOrderHom k).val = k.val by omega)
    apply hxne
    obtain ⟨tx, xnd, rfl⟩ := N.mk'_surjective x
    obtain ⟨dx, sx, rfl⟩ := tx.mk_surjective
    dsimp only at hdim_eq hf hf_iso
    rw [N.ext_iff, S.ext_iff']
    refine ⟨hdim_eq, ?_⟩
    subst hdim_eq
    simp only [eqToHom_refl] at hf_iso
    rw [hf_iso, op_id, A.map_id] at hf
    exact hf
  let cell : (Δ[d] : SSet.{u}) ⟶ A := yonedaEquiv.symm x₀.simplex
  have hcell_app : ∀ (m : ℕ) (s : (Δ[d] : SSet.{u}) _⦋m⦌),
      cell.app (op ⦋m⦌) s = A.map (stdSimplex.objEquiv s).op x₀.simplex :=
    fun _ _ ↦ rfl
  have hpre : A'.preimage cell = boundary.{u} d := by
    ext Δ s
    obtain ⟨Δ⟩ := Δ
    induction Δ using SimplexCategory.rec with | _ m =>
    constructor
    · intro hs
      change cell.app (op ⦋m⦌) s ∈ A'.obj (op ⦋m⦌) at hs
      by_contra hnotbd
      have hepi : Epi (stdSimplex.objEquiv s) := by
        rw [SimplexCategory.epi_iff_surjective]
        intro i
        by_contra hnotran
        apply hnotbd
        rw [mem_boundary_iff_notMem_range]
        exact ⟨i, fun ⟨j, hj⟩ ↦ hnotran ⟨j, hj⟩⟩
      obtain ⟨⟨sec⟩⟩ := isSplitEpi_of_epi (stdSimplex.objEquiv s)
      have hmap : A.map sec.section_.op (cell.app (op ⦋m⦌) s) ∈ A'.obj (op ⦋d⦌) :=
        A'.map sec.section_.op hs
      rw [hcell_app, ← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, sec.id, op_id,
        A.map_id] at hmap
      exact hx₀_notMem hmap
    · intro hs
      change cell.app (op ⦋m⦌) s ∈ A'.obj (op ⦋m⦌)
      obtain ⟨k, f, hf, y, hy⟩ := A.exists_nonDegenerate (cell.app (op ⦋m⦌) s)
      have hlt : k < d := by
        rw [hcell_app] at hy
        have hnotepi : ¬ Function.Surjective (stdSimplex.objEquiv s).toOrderHom := by
          rw [mem_boundary_iff_notMem_range] at hs
          obtain ⟨i, hi⟩ := hs
          intro hsurj
          obtain ⟨j, hj⟩ := hsurj i
          exact hi ⟨j, hj⟩
        have him_lt : (image (stdSimplex.objEquiv s)).len < d := by
          have hle := SimplexCategory.le_of_mono (image.ι (stdSimplex.objEquiv s))
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exfalso
            apply hnotepi
            have hmono_im : Function.Injective (image.ι (stdSimplex.objEquiv s)).toOrderHom :=
              SimplexCategory.mono_iff_injective.1 inferInstance
            have hcard_im : Fintype.card (Fin ((image (stdSimplex.objEquiv s)).len + 1)) =
                Fintype.card (Fin (d + 1)) := by
              simp only [Fintype.card_fin]
              exact congrArg (· + 1) heq
            have hbij_im : Function.Bijective (image.ι (stdSimplex.objEquiv s)).toOrderHom :=
              (Fintype.bijective_iff_injective_and_card _).2 ⟨hmono_im, hcard_im⟩
            have hsurj_fac :
                Function.Surjective (factorThruImage (stdSimplex.objEquiv s)).toOrderHom :=
              SimplexCategory.epi_iff_surjective.1 inferInstance
            rw [← image.fac (stdSimplex.objEquiv s)]
            exact hbij_im.2.comp hsurj_fac
          · exact hlt
        obtain ⟨k', f', hf', y', hy'⟩ :=
          A.exists_nonDegenerate (A.map (image.ι (stdSimplex.objEquiv s)).op x₀.simplex)
        have hk'le : k' ≤ (image (stdSimplex.objEquiv s)).len := SimplexCategory.le_of_epi f'
        have heq_nd : A.map f.op y.val =
            A.map (factorThruImage (stdSimplex.objEquiv s) ≫ f').op y'.val := by
          rw [op_comp, A.map_comp, ConcreteCategory.comp_apply, ← hy',
            ← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, image.fac, ← hy]
        have hepi_comp : Epi (factorThruImage (stdSimplex.objEquiv s) ≫ f') := epi_comp _ _
        have hkk' : k = k' := unique_nonDegenerate_dim (X := A) (A.map f.op y.val) f y rfl
          (factorThruImage (stdSimplex.objEquiv s) ≫ f') y' heq_nd
        omega
      have hy_ne : N.mk _ y.property ≠ x₀ := fun h ↦ by
        have := congrArg (fun t : A.N ↦ t.dim) h
        dsimp [N.mk] at this
        omega
      rw [hy, Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨⟨N.mk _ y.property, hy_ne⟩, ?_⟩
      rw [Subcomplex.mem_ofSimplex_obj_iff]
      exact ⟨f, rfl⟩
  let g : (∂Δ[d] : SSet.{u}) ⟶ A' :=
    Subcomplex.lift ((boundary.{u} d).ι ≫ cell) (by
      rintro Δ _ ⟨x, rfl⟩
      have hx : x.val ∈ (A'.preimage cell).obj Δ := hpre.symm ▸ x.property
      exact hx)
  have hg_comm : g ≫ A'.ι = (boundary.{u} d).ι ≫ cell := Subcomplex.lift_ι _ _
  have hpo : IsPushout g (boundary.{u} d).ι A'.ι cell := by
    refine ⟨⟨hg_comm⟩, ⟨evaluationJointlyReflectsColimits _ fun Δ ↦ ?_⟩⟩
    obtain ⟨Δ⟩ := Δ
    induction Δ using SimplexCategory.rec with | _ m =>
    have hpb_m : IsPullback (g.app (op ⦋m⦌)) ((boundary.{u} d).ι.app (op ⦋m⦌))
        (A'.ι.app (op ⦋m⦌)) (cell.app (op ⦋m⦌)) := by
      rw [Types.isPullback_iff]
      refine ⟨NatTrans.congr_app hg_comm (op ⦋m⦌),
        fun _ _ ⟨_, hl⟩ ↦ Subtype.ext hl, fun a' s hs ↦ ?_⟩
      have hs' : s ∈ (boundary.{u} d).obj (op ⦋m⦌) := by
        rw [← hpre]
        change cell.app (op ⦋m⦌) s ∈ A'.obj (op ⦋m⦌)
        rw [← hs]
        exact a'.property
      refine ⟨⟨s, hs'⟩, ?_, rfl⟩
      apply Subtype.ext
      have := ConcreteCategory.congr_hom (NatTrans.congr_app hg_comm (op ⦋m⦌)) ⟨s, hs'⟩
      exact this.trans hs.symm
    have hsurj_m : Set.range (A'.ι.app (op ⦋m⦌)) ⊔ Set.range (cell.app (op ⦋m⦌)) = Set.univ := by
      ext a
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨k, f, hf, y, rfl⟩ := A.exists_nonDegenerate a
      by_cases hy : N.mk _ y.property = x₀
      · right
        have hk : k = d := congrArg (fun t : A.N ↦ t.dim) hy
        subst hk
        have hyx : y.val = x₀.simplex := by
          rw [N.ext_iff, S.ext_iff'] at hy
          exact hy.2
        refine ⟨stdSimplex.objEquiv.symm f, ?_⟩
        rw [hcell_app, Equiv.apply_symm_apply, hyx]
      · left
        have hmem : A.map f.op y.val ∈ A'.obj (op ⦋m⦌) := by
          rw [Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨N.mk _ y.property, hy⟩, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, rfl⟩⟩
        exact ⟨⟨A.map f.op y.val, hmem⟩, rfl⟩
    have hpo_m : IsPushout (g.app (op ⦋m⦌)) ((boundary.{u} d).ι.app (op ⦋m⦌))
        (A'.ι.app (op ⦋m⦌)) (cell.app (op ⦋m⦌)) := by
      refine Types.isPushout_of_isPullback_of_mono' hpb_m hsurj_m fun s₁ s₂ hs₁ hs₂ hceq ↦ ?_
      have hepi₁ : Epi (stdSimplex.objEquiv s₁) := by
        rw [SimplexCategory.epi_iff_surjective]
        intro i; by_contra hnot
        exact hs₁ ⟨⟨s₁, (mem_boundary_iff_notMem_range s₁).2 ⟨i, fun ⟨j, hj⟩ ↦ hnot ⟨j, hj⟩⟩⟩, rfl⟩
      have hepi₂ : Epi (stdSimplex.objEquiv s₂) := by
        rw [SimplexCategory.epi_iff_surjective]
        intro i; by_contra hnot
        exact hs₂ ⟨⟨s₂, (mem_boundary_iff_notMem_range s₂).2 ⟨i, fun ⟨j, hj⟩ ↦ hnot ⟨j, hj⟩⟩⟩, rfl⟩
      have hmap_eq : stdSimplex.objEquiv s₁ = stdSimplex.objEquiv s₂ :=
        unique_nonDegenerate_map (X := A) (cell.app (op ⦋m⦌) s₁)
          (stdSimplex.objEquiv s₁) ⟨x₀.simplex, x₀.nonDegenerate⟩ (hcell_app m s₁)
          (stdSimplex.objEquiv s₂) ⟨x₀.simplex, x₀.nonDegenerate⟩ (hceq.trans (hcell_app m s₂))
      exact stdSimplex.objEquiv.injective hmap_eq
    exact (isColimitMapCoconePushoutCoconeEquiv _ _).invFun hpo_m.isColimit
  refine ⟨d, A', g, cell, hpo, hpre, fun h1 h2 ↦ ?_⟩
  let emb : A'.toSSet.N → A.N := fun x ↦
    N.mk (A'.ι.app (op ⦋x.dim⦌) x.simplex)
      ((nonDegenerate_iff_of_mono A'.ι x.simplex).2 x.nonDegenerate)
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    obtain ⟨tx, xnd, rfl⟩ := N.mk'_surjective x
    obtain ⟨dx, sx, rfl⟩ := tx.mk_surjective
    obtain ⟨ty, ynd, rfl⟩ := N.mk'_surjective y
    obtain ⟨dy, sy, rfl⟩ := ty.mk_surjective
    rw [N.ext_iff, S.ext_iff'] at hxy
    rcases hxy with ⟨hd, hs⟩
    change dx = dy at hd
    subst hd
    rw [N.ext_iff, S.ext_iff']
    exact ⟨rfl, Subtype.ext hs⟩
  have hx₀_notran : x₀ ∉ Set.range emb := by
    rintro ⟨x, hEq⟩
    obtain ⟨tx, xnd, rfl⟩ := N.mk'_surjective x
    obtain ⟨dx, sx, rfl⟩ := tx.mk_surjective
    rw [N.ext_iff, S.ext_iff'] at hEq
    rcases hEq with ⟨hd, hs⟩
    change dx = d at hd
    subst hd
    change sx.val = x₀.simplex at hs
    exact hx₀_notMem (hs ▸ sx.property)
  have hssub : @Finset.image _ _ (Classical.decEq A.N) emb (@Finset.univ A'.toSSet.N h2) ⊂
      @Finset.univ A.N h1 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ hx₀_notran ?_⟩
    have hxmem : x₀ ∈ @Finset.image _ _ (Classical.decEq A.N) emb
        (@Finset.univ A'.toSSet.N h2) := by
      rw [heq]; exact Finset.mem_univ x₀
    rw [Finset.mem_image] at hxmem
    obtain ⟨x, _, hx⟩ := hxmem
    exact ⟨x, hx⟩
  have hlt := Finset.card_lt_card hssub
  rw [Finset.card_image_of_injective _ hemb_inj] at hlt
  exact hlt

/-- Pullbacks in `SSet.{u}` preserve pushout squares along monomorphisms. -/
lemma isPushout_pullback_sSet {C X Y P M : SSet.{u}}
    {g : C ⟶ X} {i : C ⟶ Y} {i' : X ⟶ P} {s : Y ⟶ P} (hpo : IsPushout g i i' s)
    [Mono i] [Mono i'] (q : M ⟶ P)
    {M_C M_X M_Y : SSet.{u}}
    {g_M : M_C ⟶ M_X} {i_M : M_C ⟶ M_Y} {i'_M : M_X ⟶ M} {s_M : M_Y ⟶ M}
    {q_C : M_C ⟶ C} {q_X : M_X ⟶ X} {q_Y : M_Y ⟶ Y}
    (hpbC : IsPullback i_M q_C q_Y i) (hpbX : IsPullback i'_M q_X q i')
    (hpbY : IsPullback s_M q_Y q s) (_hpbCX : IsPullback g_M q_C q_X g)
    (hw : g_M ≫ i'_M = i_M ≫ s_M) :
    IsPushout g_M i_M i'_M s_M := by
  refine ⟨⟨hw⟩, ⟨evaluationJointlyReflectsColimits _ fun Δ ↦ ?_⟩⟩
  have hpoΔ : IsPushout (g.app Δ) (i.app Δ) (i'.app Δ) (s.app Δ) :=
    hpo.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)
  have hpbCΔ := hpbC.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)
  have hpbXΔ := hpbX.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)
  have hpbYΔ := hpbY.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)
  have hmono_iM : Mono i_M :=
    (monomorphisms SSet.{u}).of_isPullback hpbC.flip (monomorphisms.infer_property i)
  have hmono_i'M : Mono i'_M :=
    (monomorphisms SSet.{u}).of_isPullback hpbX.flip (monomorphisms.infer_property i')
  have hiM_inj : Function.Injective (i_M.app Δ) := (mono_iff_injective _).1 inferInstance
  have hdesc_ind : ∀ y₀ : Y.obj Δ, y₀ ∉ Set.range (i.app Δ) →
      ∃ h : P.obj Δ ⟶ ULift Bool,
        (∀ x : X.obj Δ, h (i'.app Δ x) = ULift.up false) ∧
        (∀ y : Y.obj Δ,
          h (s.app Δ y) = ULift.up (@decide (y = y₀) (Classical.propDecidable _))) := by
    intro y₀ hy₀
    classical
    let fX : X.obj Δ ⟶ ULift Bool := TypeCat.ofHom fun _ ↦ ULift.up false
    let fY : Y.obj Δ ⟶ ULift Bool :=
      TypeCat.ofHom fun y ↦ ULift.up (@decide (y = y₀) (Classical.propDecidable _))
    have hc : g.app Δ ≫ fX = i.app Δ ≫ fY := by
      ext c
      have hne : i.app Δ c ≠ y₀ := fun h ↦ hy₀ ⟨c, h⟩
      change false = @decide (i.app Δ c = y₀) (Classical.propDecidable _)
      simp [hne]
    exact ⟨hpoΔ.desc fX fY hc,
      fun x ↦ ConcreteCategory.congr_hom (hpoΔ.inl_desc fX fY hc) x,
      fun y ↦ ConcreteCategory.congr_hom (hpoΔ.inr_desc fX fY hc) y⟩
  have hpb_m : IsPullback (g_M.app Δ) (i_M.app Δ) (i'_M.app Δ) (s_M.app Δ) := by
    rw [Types.isPullback_iff]
    refine ⟨NatTrans.congr_app hw Δ, fun _ _ ⟨_, hl⟩ ↦ hiM_inj hl, fun mX mY hm ↦ ?_⟩
    have hqeq : i'.app Δ (q_X.app Δ mX) = s.app Δ (q_Y.app Δ mY) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hpbX.w Δ) mX
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hpbY.w Δ) mY
      exact h1.symm.trans ((congrArg (q.app Δ) hm).trans h2)
    have hq_ran : q_Y.app Δ mY ∈ Set.range (i.app Δ) := by
      by_contra hnot
      obtain ⟨h, hX, hY⟩ := hdesc_ind (q_Y.app Δ mY) hnot
      have h1 : h (s.app Δ (q_Y.app Δ mY)) = ULift.up true := by simpa using hY (q_Y.app Δ mY)
      have h2 : h (i'.app Δ (q_X.app Δ mX)) = ULift.up false := hX (q_X.app Δ mX)
      rw [hqeq, h1] at h2
      exact Bool.false_ne_true (congrArg ULift.down h2).symm
    obtain ⟨c, hc⟩ := hq_ran
    obtain ⟨mC, hmC1, _⟩ := ((Types.isPullback_iff _ _ _ _).1 hpbCΔ).2.2 mY c hc.symm
    refine ⟨mC, ?_, hmC1⟩
    have hi'M_inj : Function.Injective (i'_M.app Δ) := (mono_iff_injective _).1 inferInstance
    apply hi'M_inj
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hw Δ) mC
    exact h1.trans ((congrArg (s_M.app Δ) hmC1).trans hm.symm)
  have hsurj_m : Set.range (i'_M.app Δ) ⊔ Set.range (s_M.app Δ) = Set.univ := by
    ext m
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    have hsurj : ∀ p : P.obj Δ, p ∈ Set.range (i'.app Δ) ∨ p ∈ Set.range (s.app Δ) := by
      intro p
      by_contra hnot
      classical
      let f₁ : P.obj Δ ⟶ ULift Bool := TypeCat.ofHom fun p' ↦
        ULift.up (decide (p' ∈ Set.range (i'.app Δ) ∨ p' ∈ Set.range (s.app Δ)))
      let f₂ : P.obj Δ ⟶ ULift Bool := TypeCat.ofHom fun _ ↦ ULift.up true
      have heq : f₁ = f₂ := hpoΔ.hom_ext
        (by
          ext x
          change decide (i'.app Δ x ∈ Set.range (i'.app Δ) ∨
            i'.app Δ x ∈ Set.range (s.app Δ)) = true
          exact decide_eq_true (Or.inl ⟨x, rfl⟩))
        (by
          ext y
          change decide (s.app Δ y ∈ Set.range (i'.app Δ) ∨
            s.app Δ y ∈ Set.range (s.app Δ)) = true
          exact decide_eq_true (Or.inr ⟨y, rfl⟩))
      exact hnot (of_decide_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom heq p)))
    rcases hsurj (q.app Δ m) with ⟨x, hx⟩ | ⟨y, hy⟩
    · left
      obtain ⟨mX, hmX1, _⟩ := ((Types.isPullback_iff _ _ _ _).1 hpbXΔ).2.2 m x hx.symm
      exact ⟨mX, hmX1⟩
    · right
      obtain ⟨mY, hmY1, _⟩ := ((Types.isPullback_iff _ _ _ _).1 hpbYΔ).2.2 m y hy.symm
      exact ⟨mY, hmY1⟩
  have hpo_m : IsPushout (g_M.app Δ) (i_M.app Δ) (i'_M.app Δ) (s_M.app Δ) := by
    refine Types.isPushout_of_isPullback_of_mono' hpb_m hsurj_m fun mY₁ mY₂ hmY₁ _ heq ↦ ?_
    have hq_notran : q_Y.app Δ mY₁ ∉ Set.range (i.app Δ) := by
      rintro ⟨c, hc⟩
      obtain ⟨mC, hmC1, _⟩ := ((Types.isPullback_iff _ _ _ _).1 hpbCΔ).2.2 mY₁ c hc.symm
      exact hmY₁ ⟨mC, hmC1⟩
    have hseq : s.app Δ (q_Y.app Δ mY₁) = s.app Δ (q_Y.app Δ mY₂) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hpbY.w Δ) mY₁
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hpbY.w Δ) mY₂
      exact h1.symm.trans ((congrArg (q.app Δ) heq).trans h2)
    obtain ⟨h, _, hY⟩ := hdesc_ind (q_Y.app Δ mY₁) hq_notran
    have h1 : h (s.app Δ (q_Y.app Δ mY₁)) = ULift.up true := by simpa using hY (q_Y.app Δ mY₁)
    have h2 : h (s.app Δ (q_Y.app Δ mY₂)) =
        ULift.up (@decide (q_Y.app Δ mY₂ = q_Y.app Δ mY₁) (Classical.propDecidable _)) :=
      hY (q_Y.app Δ mY₂)
    have h12 : ULift.up (@decide (q_Y.app Δ mY₂ = q_Y.app Δ mY₁) (Classical.propDecidable _)) =
        ULift.up true := h2.symm.trans (hseq ▸ h1)
    have hqeq : q_Y.app Δ mY₁ = q_Y.app Δ mY₂ :=
      (@of_decide_eq_true _ (Classical.propDecidable _) (congrArg ULift.down h12)).symm
    exact ((Types.isPullback_iff _ _ _ _).1 hpbYΔ).2.1 mY₁ mY₂ ⟨heq, hqeq⟩
  exact (isColimitMapCoconePushoutCoconeEquiv _ _).invFun hpo_m.isColimit

end SSet
