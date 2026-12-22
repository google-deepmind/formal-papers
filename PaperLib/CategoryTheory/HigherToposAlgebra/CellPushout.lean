module

public import PaperLib.CategoryTheory.HigherToposAlgebra.MinimalFibration
public import PaperLib.CategoryTheory.HigherToposAlgebra.RealizationPullback

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Single-Cell Pushouts and Topological Quotient Lemmas

This module provides topological quotient and proper-product continuity lemmas together with
single-cell pushout decompositions of finite simplicial sets and their pullbacks along morphisms,
used to prove local triviality of geometric realizations of minimal Kan fibrations.

## Main declarations

* `SSet.isQuotientMap_sumElim_of_isPushout`: a pushout in `TopCat` is a quotient of the coproduct.
* `SSet.continuous_prod_of_sumElim_compact_t2`: gluing continuous maps out of `W × F` across a
  compact-to-Hausdorff coproduct surjection for an arbitrary fiber space `F`.
* `SSet.exists_single_cell_pushout`: removing a maximal-dimension nondegenerate simplex decomposes
  a simplicial set as a single-cell pushout.
* `SSet.isPushout_pullback_single_cell`: pulling back a single-cell pushout along any morphism
  yields a pushout square in `SSet`.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory

open scoped SSet.modelCategoryQuillen Topology

universe u

namespace SSet

section TopHelpers

private def Indiscrete (α : Type u) : Type u := α

private instance instSixU1 (α : Type u) : TopologicalSpace (Indiscrete α) := ⊤

private structure CoinducedCarrier {α β : Type u} (_ : α → β) where
  val : β

private instance instSixU2 {α β : Type u} [TopologicalSpace α] (q : α → β) :
    TopologicalSpace (CoinducedCarrier q) :=
  TopologicalSpace.coinduced (fun x ↦ ⟨q x⟩) inferInstance

/-- In `TopCat`, a pushout square exhibits the target as a quotient of the coproduct of the two
intermediate spaces. -/
lemma isQuotientMap_sumElim_of_isPushout {P X Y Z : TopCat.{u}}
    {f : P ⟶ X} {g : P ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z} (hpo : IsPushout f g inl inr) :
    Topology.IsQuotientMap (Sum.elim inl inr) := by
  classical
  let q : X ⊕ Y → Z := Sum.elim inl inr
  have hcont : Continuous q := Continuous.sumElim inl.hom.continuous inr.hom.continuous
  have hsurj : Function.Surjective q := by
    let S : Set Z := Set.range q
    let T_ind : TopCat.{u} := TopCat.of (Indiscrete (ULift.{u} Bool))
    let h1 : Z ⟶ T_ind := TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_top⟩
    let h2 : Z ⟶ T_ind :=
      TopCat.ofHom ⟨fun z ↦ ULift.up (decide (z ∈ S)), continuous_top⟩
    have heq : h1 = h2 := hpo.hom_ext
      (by
        ext x
        have hx : inl x ∈ S := ⟨Sum.inl x, rfl⟩
        change ULift.up true = ULift.up (decide (inl x ∈ S))
        simp [hx])
      (by
        ext y
        have hy : inr y ∈ S := ⟨Sum.inr y, rfl⟩
        change ULift.up true = ULift.up (decide (inr y ∈ S))
        simp [hy])
    intro z
    have hz : ULift.up true = ULift.up (decide (z ∈ S)) :=
      ConcreteCategory.congr_hom heq z
    exact of_decide_eq_true (congrArg ULift.down hz.symm)
  refine (Topology.isQuotientMap_iff _).2
    ⟨Topology.isCoinducing_iff.2 fun U ↦
      ⟨fun hpre ↦ ?_, fun hU ↦ hU.preimage hcont⟩, hsurj⟩
  -- Give `Z` the coinduced topology from `q` and compare via the universal property of `hpo`.
  let Z' : TopCat.{u} := TopCat.of (CoinducedCarrier q)
  let q' : X ⊕ Y → CoinducedCarrier q := fun x ↦ ⟨q x⟩
  let inl' : X ⟶ Z' :=
    TopCat.ofHom ⟨fun x ↦ ⟨inl x⟩, (continuous_coinduced_rng (f := q')).comp continuous_inl⟩
  let inr' : Y ⟶ Z' :=
    TopCat.ofHom ⟨fun y ↦ ⟨inr y⟩, (continuous_coinduced_rng (f := q')).comp continuous_inr⟩
  have hw : f ≫ inl' = g ≫ inr' := by
    ext p; exact congrArg CoinducedCarrier.mk (ConcreteCategory.congr_hom hpo.w p)
  let desc : Z ⟶ Z' := hpo.desc inl' inr' hw
  have hdesc_id : ∀ z : Z, (desc z).val = z := by
    intro z
    obtain ⟨w, rfl⟩ := hsurj z
    cases w with
    | inl x =>
      exact congrArg CoinducedCarrier.val (ConcreteCategory.congr_hom (hpo.inl_desc inl' inr' hw) x)
    | inr y =>
      exact congrArg CoinducedCarrier.val (ConcreteCategory.congr_hom (hpo.inr_desc inl' inr' hw) y)
  let U' : Set Z' := {z' | z'.val ∈ U}
  have hU' : IsOpen U' := by
    change @IsOpen (CoinducedCarrier q) (TopologicalSpace.coinduced q' inferInstance) U'
    rw [isOpen_coinduced]; exact hpre
  have hpre_desc : IsOpen (desc ⁻¹' U') := hU'.preimage desc.hom.continuous
  have hpre_eq : desc ⁻¹' U' = U := by
    ext z; exact iff_of_eq (congrArg (· ∈ U) (hdesc_id z))
  rwa [hpre_eq] at hpre_desc

/-- For a continuous surjection `q : X → Y` from a compact space to a T2 space and ANY topological
space `Z`, `Prod.map q id : X × Z → Y × Z` is a quotient map. -/
lemma isQuotientMap_prodMap_id_of_compact_t2 {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace X] [T2Space Y]
    {q : X → Y} (hq_cont : Continuous q) (hq_surj : Function.Surjective q) :
    Topology.IsQuotientMap (Prod.map q (id : Z → Z)) := by
  have hprop : IsProperMap q :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨hq_cont, hq_cont.isClosedMap, fun y ↦ (isClosed_singleton.preimage hq_cont).isCompact⟩
  have hclosed : IsClosedMap (Prod.map q (id : Z → Z)) :=
    (hprop.prodMap isProperMap_id).isClosedMap
  exact hclosed.isQuotientMap (hq_cont.prodMap continuous_id)
    (hq_surj.prodMap Function.surjective_id)

/-- A continuous map `q : X ⊕ Y → Z` induces a continuous map out of an open subset `W ⊆ Z` if
its compositions with `inl` on `inl ⁻¹' W` and `inr` on `inr ⁻¹' W` are continuous, provided
`q` is a quotient map. -/
lemma continuous_of_isQuotientMap_sumElim {X Y Z T : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]
    {f : X → Z} {g : Y → Z} (hq : Topology.IsQuotientMap (Sum.elim f g))
    {W : Set Z} (hW : IsOpen W) (h : W → T)
    (hf : Continuous fun x : (f ⁻¹' W : Set X) ↦ h ⟨f x.val, x.property⟩)
    (hg : Continuous fun y : (g ⁻¹' W : Set Y) ↦ h ⟨g y.val, y.property⟩) :
    Continuous h := by
  have hqW := hq.restrictPreimage_isOpen hW
  rw [hqW.continuous_iff]
  let e : ((f ⁻¹' W : Set X) ⊕ (g ⁻¹' W : Set Y)) ≃ₜ
      ((Sum.elim f g) ⁻¹' W : Set (X ⊕ Y)) :=
    { toFun := Sum.elim (fun x ↦ ⟨Sum.inl x.val, x.property⟩) (fun y ↦ ⟨Sum.inr y.val, y.property⟩)
      invFun := fun z ↦ match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      left_inv := by rintro (⟨x, hx⟩ | ⟨y, hy⟩) <;> rfl
      right_inv := by rintro ⟨x | y, hxy⟩ <;> rfl
      continuous_toFun := by
        refine Continuous.sumElim ?_ ?_
        · exact (continuous_inl.comp continuous_subtypeVal).subtype_mk _
        · exact (continuous_inr.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := by
        refine continuous_def.2 fun U hU ↦ ?_
        rw [isOpen_sum_iff] at hU
        obtain ⟨U₁, hU₁, hU₁eq⟩ := isOpen_induced_iff.1 hU.1
        obtain ⟨U₂, hU₂, hU₂eq⟩ := isOpen_induced_iff.1 hU.2
        rw [isOpen_induced_iff]
        refine ⟨Sum.inl '' U₁ ∪ Sum.inr '' U₂,
          ((Topology.IsOpenEmbedding.inl (X := X) (Y := Y)).isOpenMap _ hU₁).union
            ((Topology.IsOpenEmbedding.inr (X := X) (Y := Y)).isOpenMap _ hU₂), ?_⟩
        ext ⟨x | y, hxy⟩
        · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Sum.inl.injEq,
            exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
          exact Set.ext_iff.1 hU₁eq ⟨x, hxy⟩
        · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Sum.inr.injEq,
            exists_eq_right, reduceCtorEq, and_false, exists_false, false_or]
          exact Set.ext_iff.1 hU₂eq ⟨y, hxy⟩ }
  have hcomp : Continuous ((h ∘ W.restrictPreimage (Sum.elim f g)) ∘ e) := by
    convert Continuous.sumElim hf hg using 1
    funext x; rcases x with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl
  simpa [Function.comp_assoc] using hcomp.comp e.symm.continuous

/-- A continuous map `W × F → T` where `W ⊆ Z` is open and `Sum.elim f g : X ⊕ Y → Z` is a
continuous surjection from compact `X ⊕ Y` to T2 `Z` is continuous iff its pullbacks to
`(f ⁻¹' W) × F` and `(g ⁻¹' W) × F` are continuous. -/
lemma continuous_prod_of_sumElim_compact_t2 {X Y Z F T : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace F] [TopologicalSpace T]
    [CompactSpace X] [CompactSpace Y] [T2Space Z]
    {f : X → Z} {g : Y → Z} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hsurj : Function.Surjective (Sum.elim f g))
    {W : Set Z} (hW : IsOpen W) (h : W × F → T)
    (h1 : Continuous fun p : (f ⁻¹' W : Set X) × F ↦ h (⟨f p.1.val, p.1.property⟩, p.2))
    (h2 : Continuous fun p : (g ⁻¹' W : Set Y) × F ↦ h (⟨g p.1.val, p.1.property⟩, p.2)) :
    Continuous h := by
  have hq : Topology.IsQuotientMap (Prod.map (Sum.elim f g) (id : F → F)) :=
    isQuotientMap_prodMap_id_of_compact_t2 (Continuous.sumElim hf_cont hg_cont) hsurj
  have hW' : IsOpen (W ×ˢ (Set.univ : Set F)) := hW.prod isOpen_univ
  have hqW := hq.restrictPreimage_isOpen hW'
  let eW : (W ×ˢ (Set.univ : Set F) : Set (Z × F)) ≃ₜ W × F :=
    { toFun p := (⟨p.val.1, p.property.1⟩, p.val.2)
      invFun p := ⟨(p.1.val, p.2), p.1.property, trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  suffices Continuous (h ∘ eW) by
    simpa [Function.comp_assoc] using this.comp eW.symm.continuous
  rw [hqW.continuous_iff]
  let eDom : (((f ⁻¹' W : Set X) × F) ⊕ ((g ⁻¹' W : Set Y) × F)) ≃ₜ
      ((Prod.map (Sum.elim f g) (id : F → F)) ⁻¹' (W ×ˢ (Set.univ : Set F)) :
        Set ((X ⊕ Y) × F)) :=
    { toFun := Sum.elim
        (fun p ↦ ⟨(Sum.inl p.1.val, p.2), p.1.property, trivial⟩)
        (fun p ↦ ⟨(Sum.inr p.1.val, p.2), p.1.property, trivial⟩)
      invFun := fun z ↦ match z with
        | ⟨(Sum.inl x, t), hx, _⟩ => Sum.inl (⟨x, hx⟩, t)
        | ⟨(Sum.inr y, t), hy, _⟩ => Sum.inr (⟨y, hy⟩, t)
      left_inv := by rintro (⟨⟨x, hx⟩, t⟩ | ⟨⟨y, hy⟩, t⟩) <;> rfl
      right_inv := by rintro ⟨⟨x | y, t⟩, hxy, _⟩ <;> rfl
      continuous_toFun := by
        refine Continuous.sumElim ?_ ?_
        · exact ((continuous_inl.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
            continuous_snd).subtype_mk _
        · exact ((continuous_inr.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
            continuous_snd).subtype_mk _
      continuous_invFun := by
        refine continuous_def.2 fun U hU ↦ ?_
        rw [isOpen_sum_iff] at hU
        have h1_ind : Topology.IsInducing
            (fun p : (f ⁻¹' W : Set X) × F ↦ (p.1.val, p.2)) :=
          Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
        have h2_ind : Topology.IsInducing
            (fun p : (g ⁻¹' W : Set Y) × F ↦ (p.1.val, p.2)) :=
          Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
        obtain ⟨U₁, hU₁, hU₁eq⟩ := h1_ind.isOpen_iff.1 hU.1
        obtain ⟨U₂, hU₂, hU₂eq⟩ := h2_ind.isOpen_iff.1 hU.2
        rw [isOpen_induced_iff]
        have hO₁ : IsOpen ((Prod.map (Sum.inl : X → X ⊕ Y) (id : F → F)) '' U₁) :=
          ((Topology.IsOpenEmbedding.inl (X := X) (Y := Y)).isOpenMap.prodMap IsOpenMap.id) _ hU₁
        have hO₂ : IsOpen ((Prod.map (Sum.inr : Y → X ⊕ Y) (id : F → F)) '' U₂) :=
          ((Topology.IsOpenEmbedding.inr (X := X) (Y := Y)).isOpenMap.prodMap IsOpenMap.id) _ hU₂
        refine ⟨(Prod.map (Sum.inl : X → X ⊕ Y) (id : F → F)) '' U₁ ∪
          (Prod.map (Sum.inr : Y → X ⊕ Y) (id : F → F)) '' U₂, hO₁.union hO₂, ?_⟩
        ext ⟨⟨x | y, t⟩, hxy, _⟩
        · constructor
          · rintro (⟨⟨x', t'⟩, hmem, heq⟩ | ⟨⟨y', t'⟩, _, heq⟩)
            · rcases Prod.mk.inj heq with ⟨hx, ht⟩
              cases Sum.inl.inj hx; cases ht
              exact (Set.ext_iff.1 hU₁eq (⟨x, hxy⟩, t')).1 hmem
            · cases (Prod.mk.inj heq).1
          · intro hmem
            exact Or.inl ⟨(x, t), (Set.ext_iff.1 hU₁eq (⟨x, hxy⟩, t)).2 hmem, rfl⟩
        · constructor
          · rintro (⟨⟨x', t'⟩, _, heq⟩ | ⟨⟨y', t'⟩, hmem, heq⟩)
            · cases (Prod.mk.inj heq).1
            · rcases Prod.mk.inj heq with ⟨hy, ht⟩
              cases Sum.inr.inj hy; cases ht
              exact (Set.ext_iff.1 hU₂eq (⟨y, hxy⟩, t')).1 hmem
          · intro hmem
            exact Or.inr ⟨(y, t), (Set.ext_iff.1 hU₂eq (⟨y, hxy⟩, t)).2 hmem, rfl⟩ }
  have hcomp : Continuous (((h ∘ eW) ∘
      (W ×ˢ (Set.univ : Set F)).restrictPreimage (Prod.map (Sum.elim f g) (id : F → F))) ∘
      eDom) := by
    convert Continuous.sumElim h1 h2 using 1
    funext p; rcases p with ⟨⟨x, hx⟩, t⟩ | ⟨⟨y, hy⟩, t⟩ <;> rfl
  simpa [Function.comp_assoc] using hcomp.comp eDom.symm.continuous

end TopHelpers

section FiniteLocalTriviality

/-- Removing a maximal-dimension nondegenerate simplex `σ` from a simplicial set `B` yields a
subcomplex `A` fitting into a pushout square with `∂Δ[n] ↪ Δ[n]`. -/
lemma exists_single_cell_pushout {B : SSet.{u}} (σ : B.N)
    (hmax : ∀ τ : B.N, τ.dim ≤ σ.dim) :
    ∃ (A : B.Subcomplex) (φ_bd : (∂Δ[σ.dim] : SSet.{u}) ⟶ A),
      (∀ {m : ℕ} (x : B _⦋m⦌), x ∈ A.obj (op ⦋m⦌) ↔ (S.mk x).toN ≠ σ) ∧
      φ_bd ≫ A.ι = ∂Δ[σ.dim].ι ≫ yonedaEquiv.symm σ.simplex ∧
      IsPushout ∂Δ[σ.dim].ι φ_bd (yonedaEquiv.symm σ.simplex) A.ι := by
  classical
  let n := σ.dim
  let φ : (Δ[n] : SSet.{u}) ⟶ B := yonedaEquiv.symm σ.simplex
  let A : B.Subcomplex := ⨆ (τ : {τ : B.N // τ ≠ σ}), τ.val.subcomplex
  have hmem : ∀ {m : ℕ} (x : B _⦋m⦌), x ∈ A.obj (op ⦋m⦌) ↔ (S.mk x).toN ≠ σ := by
    intro m x
    simp only [A, Subfunctor.iSup_obj, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨τ, hτσ⟩, hxτ⟩ hEq
      have hle : σ ≤ τ := by
        rw [N.le_iff, ← hEq, S.subcomplex_toN]
        exact (Subcomplex.ofSimplex_le_iff _ _).2 hxτ
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hτσ rfl
      · exact absurd (N.dim_lt_of_lt hlt) (not_lt.2 (hmax τ))
    · intro hne
      refine ⟨⟨(S.mk x).toN, hne⟩, ?_⟩
      rw [S.subcomplex_toN]
      exact Subcomplex.mem_ofSimplex_obj x
  have hbd_le : Subcomplex.range (∂Δ[n].ι ≫ φ) ≤ A := by
    rintro ⟨k⟩ _ ⟨y, rfl⟩
    induction k using SimplexCategory.rec with | _ m =>
    rw [hmem]
    intro hEq
    change (S.mk (φ.app (op ⦋m⦌) y.val)).toN = σ at hEq
    have hmem_bd : y.val ∈ (∂Δ[n]).obj (op ⦋m⦌) := y.property
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range y.val).1 hmem_bd
    have hmap : φ.app (op ⦋m⦌) y.val = B.map (stdSimplex.objEquiv y.val).op σ.simplex := by
      simp [φ, yonedaEquiv_symm_app]
    have hEpi : Epi (stdSimplex.objEquiv y.val) := by
      -- Since `(S.mk (φ y)).toN = σ`, `y.1` has image containing all vertices of `Δ[n]`.
      have hle : σ.subcomplex ≤ (S.mk (φ.app (op ⦋m⦌) y.val)).subcomplex := by
        rw [← hEq, S.subcomplex_toN]
      obtain ⟨g, hg⟩ : ∃ g : (op ⦋m⦌) ⟶ (op ⦋n⦌),
          B.map g (φ.app (op ⦋m⦌) y.val) = σ.simplex :=
        (Subcomplex.ofSimplex_le_iff _ _).1 hle
      rw [hmap, ← comp_apply, ← B.map_comp] at hg
      have hge : (stdSimplex.objEquiv y.val).op ≫ g = (g.unop ≫ stdSimplex.objEquiv y.val).op := rfl
      rw [hge] at hg
      have heq_f : 𝟙 ⦋n⦌ = g.unop ≫ stdSimplex.objEquiv y.val :=
        B.unique_nonDegenerate_map σ.simplex (𝟙 ⦋n⦌) ⟨σ.simplex, σ.nonDegenerate⟩
          (by rw [op_id, B.map_id]; rfl)
          (g.unop ≫ stdSimplex.objEquiv y.val) ⟨σ.simplex, σ.nonDegenerate⟩ hg.symm
      exact SimplexCategory.epi_iff_surjective.2 fun i ↦
        ⟨g.unop.toOrderHom i, by
          have := congrArg (fun u : ⦋n⦌ ⟶ ⦋n⦌ ↦ u.toOrderHom i) heq_f.symm
          exact this⟩
    have hsurj := SimplexCategory.epi_iff_surjective.1 hEpi
    obtain ⟨a, ha⟩ := hsurj j
    exact hj ⟨a, ha⟩
  let φ_bd : (∂Δ[n] : SSet.{u}) ⟶ A := Subcomplex.lift (∂Δ[n].ι ≫ φ) hbd_le
  have hφ_bd : φ_bd ≫ A.ι = ∂Δ[n].ι ≫ φ := Subcomplex.lift_ι _ _
  refine ⟨A, φ_bd, hmem, hφ_bd, ⟨⟨hφ_bd.symm⟩, ⟨?_⟩⟩⟩
  refine PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s u hu1 hu2 ↦ ?_)
  · -- Construct the desc morphism `B ⟶ s.pt`
    have hnotmem : ∀ {m : ℕ} (x : B _⦋m⦌), x ∉ A.obj (op ⦋m⦌) → (S.mk x).toN = σ :=
      fun x hx ↦ by by_contra hne; exact hx ((hmem x).2 hne)
    refine { app d := ↾fun x ↦ ?_, naturality d₁ d₂ f := ?_ }
    · induction d using Opposite.rec with | op d =>
      induction d using SimplexCategory.rec with | _ m =>
      exact if hx : x ∈ A.obj (op ⦋m⦌) then s.inr.app (op ⦋m⦌) ⟨x, hx⟩
        else s.inl.app (op ⦋m⦌)
          (stdSimplex.objEquiv.symm (S.existsUnique_toNπ (hnotmem x hx)).exists.choose)
    · induction d₁ using Opposite.rec with | op d₁ =>
      induction d₁ using SimplexCategory.rec with | _ m₁ =>
      induction d₂ using Opposite.rec with | op d₂ =>
      induction d₂ using SimplexCategory.rec with | _ m₂ =>
      ext x
      change (if hx' : B.map f x ∈ A.obj (op ⦋m₂⦌) then
            s.inr.app (op ⦋m₂⦌) ⟨B.map f x, hx'⟩
          else s.inl.app (op ⦋m₂⦌)
            (stdSimplex.objEquiv.symm (S.existsUnique_toNπ (hnotmem _ hx')).exists.choose)) =
        s.pt.map f (if hx : x ∈ A.obj (op ⦋m₁⦌) then s.inr.app (op ⦋m₁⦌) ⟨x, hx⟩
          else s.inl.app (op ⦋m₁⦌)
            (stdSimplex.objEquiv.symm (S.existsUnique_toNπ (hnotmem x hx)).exists.choose))
      by_cases hx : x ∈ A.obj (op ⦋m₁⦌)
      · have hx' : B.map f x ∈ A.obj (op ⦋m₂⦌) := A.map f hx
        rw [dite_eq_left hx, dite_eq_left hx']
        exact ConcreteCategory.congr_hom (s.inr.naturality f) ⟨x, hx⟩
      · rw [dite_eq_right hx]
        let e₁ := (S.existsUnique_toNπ (hnotmem x hx)).exists.choose
        have he₁ : Epi e₁ ∧ B.map e₁.op σ.simplex = x :=
          (S.existsUnique_toNπ (hnotmem x hx)).exists.choose_spec
        have hcomp : B.map (f.unop ≫ e₁).op σ.simplex = B.map f x := by
          rw [op_comp, B.map_comp, comp_apply, he₁.2]; rfl
        have hnat :
            s.inl.app (op ⦋m₂⦌) ((Δ[n] : SSet.{u}).map f (stdSimplex.objEquiv.symm e₁)) =
            s.pt.map f (s.inl.app (op ⦋m₁⦌) (stdSimplex.objEquiv.symm e₁)) :=
          ConcreteCategory.congr_hom (s.inl.naturality f) (stdSimplex.objEquiv.symm e₁)
        have hmap_e₁ : (Δ[n] : SSet.{u}).map f (stdSimplex.objEquiv.symm e₁) =
            stdSimplex.objEquiv.symm (f.unop ≫ e₁) := by
          apply stdSimplex.objEquiv.injective
          rfl
        change _ = s.pt.map f (s.inl.app (op ⦋m₁⦌) (stdSimplex.objEquiv.symm e₁))
        rw [← hnat, hmap_e₁]
        by_cases hx' : B.map f x ∈ A.obj (op ⦋m₂⦌)
        · rw [dite_eq_left hx']
          have hnotepi : ¬ Epi (f.unop ≫ e₁) := by
            intro hE
            have htoN : (S.mk (B.map f x)).toN = σ := by
              rw [S.toN_eq_iff]
              exact (S.subcomplex_eq_of_epi (S.mk (B.map f x)) σ.toS (f.unop ≫ e₁) hcomp).symm
            exact ((hmem _).1 hx') htoN
          have hmem_bd : stdSimplex.objEquiv.symm (f.unop ≫ e₁) ∈
              (∂Δ[n]).obj (op ⦋m₂⦌) := by
            rw [mem_boundary_iff_notMem_range]
            have hnsurj : ¬ Function.Surjective (f.unop ≫ e₁).toOrderHom := by
              rwa [← SimplexCategory.epi_iff_surjective]
            by_contra hall
            push Not at hall
            exact hnsurj fun j ↦ hall j
          have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋m₂⦌))
            ⟨stdSimplex.objEquiv.symm (f.unop ≫ e₁), hmem_bd⟩
          have hφ_bd_val : φ_bd.app (op ⦋m₂⦌)
              ⟨stdSimplex.objEquiv.symm (f.unop ≫ e₁), hmem_bd⟩ = ⟨B.map f x, hx'⟩ := by
            apply Subtype.ext
            have := ConcreteCategory.congr_hom (NatTrans.congr_app hφ_bd (op ⦋m₂⦌))
              ⟨stdSimplex.objEquiv.symm (f.unop ≫ e₁), hmem_bd⟩
            simpa [φ, yonedaEquiv_symm_app, he₁.2] using this
          simpa [hφ_bd_val] using hcond.symm
        · rw [dite_eq_right hx']
          have hE : Epi (f.unop ≫ e₁) := by
            by_contra hnotepi
            have hmem_bd : stdSimplex.objEquiv.symm (f.unop ≫ e₁) ∈
                (∂Δ[n]).obj (op ⦋m₂⦌) := by
              rw [mem_boundary_iff_notMem_range]
              have hnsurj : ¬ Function.Surjective (f.unop ≫ e₁).toOrderHom := by
                rwa [← SimplexCategory.epi_iff_surjective]
              by_contra hall; push Not at hall; exact hnsurj fun j ↦ hall j
            have hmemA : B.map f x ∈ A.obj (op ⦋m₂⦌) := by
              have hval : (∂Δ[n].ι ≫ φ).app (op ⦋m₂⦌)
                  ⟨stdSimplex.objEquiv.symm (f.unop ≫ e₁), hmem_bd⟩ = B.map f x := by
                simpa [φ, yonedaEquiv_symm_app] using hcomp
              rw [← hval]; exact hbd_le _ ⟨_, rfl⟩
            exact hx' hmemA
          have heq_epi : (S.existsUnique_toNπ (hnotmem _ hx')).exists.choose = f.unop ≫ e₁ :=
            (S.existsUnique_toNπ (hnotmem _ hx')).unique
              (S.existsUnique_toNπ (hnotmem _ hx')).exists.choose_spec ⟨hE, hcomp⟩
          rw [heq_epi]
  · -- `inl ≫ desc = s.inl`
    ext ⟨⟨m⟩⟩ y
    change (if hx : φ.app (op ⦋m⦌) y ∈ A.obj (op ⦋m⦌) then
        s.inr.app (op ⦋m⦌) ⟨_, hx⟩
      else s.inl.app (op ⦋m⦌) (stdSimplex.objEquiv.symm _)) = s.inl.app (op ⦋m⦌) y
    have hφy : φ.app (op ⦋m⦌) y = B.map (stdSimplex.objEquiv y).op σ.simplex := by
      simp [φ, yonedaEquiv_symm_app]
    by_cases hx : φ.app (op ⦋m⦌) y ∈ A.obj (op ⦋m⦌)
    · rw [dite_eq_left hx]
      have hy_bd : y ∈ (∂Δ[n]).obj (op ⦋m⦌) := by
        rw [mem_boundary_iff_notMem_range]
        have hnotepi : ¬ Epi (stdSimplex.objEquiv y) := by
          intro hE
          have htoN : (S.mk (φ.app (op ⦋m⦌) y)).toN = σ := by
            rw [S.toN_eq_iff]
            exact (S.subcomplex_eq_of_epi (S.mk (φ.app (op ⦋m⦌) y)) σ.toS
              (stdSimplex.objEquiv y) hφy).symm
          exact ((hmem _).1 hx) htoN
        have hnsurj : ¬ Function.Surjective (stdSimplex.objEquiv y).toOrderHom := by
          rwa [← SimplexCategory.epi_iff_surjective]
        by_contra hall; push Not at hall; exact hnsurj fun j ↦ hall j
      have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋m⦌))
        ⟨y, hy_bd⟩
      have hval : φ_bd.app (op ⦋m⦌) ⟨y, hy_bd⟩ = ⟨φ.app (op ⦋m⦌) y, hx⟩ := by
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hφ_bd (op ⦋m⦌)) ⟨y, hy_bd⟩
      simpa [hval] using hcond.symm
    · rw [dite_eq_right hx]
      have hE : Epi (stdSimplex.objEquiv y) := by
        by_contra hnotepi
        have hy_bd : y ∈ (∂Δ[n]).obj (op ⦋m⦌) := by
          rw [mem_boundary_iff_notMem_range]
          have hnsurj : ¬ Function.Surjective (stdSimplex.objEquiv y).toOrderHom := by
            rwa [← SimplexCategory.epi_iff_surjective]
          by_contra hall; push Not at hall; exact hnsurj fun j ↦ hall j
        exact hx (hbd_le _ ⟨⟨y, hy_bd⟩, rfl⟩)
      have hnot : (S.mk (φ.app (op ⦋m⦌) y)).toN = σ := by
        by_contra h; exact hx ((hmem _).2 h)
      have heq_epi : (S.existsUnique_toNπ hnot).exists.choose = stdSimplex.objEquiv y :=
        (S.existsUnique_toNπ hnot).unique
          (S.existsUnique_toNπ hnot).exists.choose_spec ⟨hE, hφy⟩
      rw [heq_epi, Equiv.symm_apply_apply]
  · -- `inr ≫ desc = s.inr`
    ext ⟨⟨m⟩⟩ ⟨x, hx⟩
    change (if hx' : x ∈ A.obj (op ⦋m⦌) then s.inr.app (op ⦋m⦌) ⟨x, hx'⟩ else _) =
      s.inr.app (op ⦋m⦌) ⟨x, hx⟩
    rw [dite_eq_left hx]
  · -- Uniqueness of `u`
    ext ⟨⟨m⟩⟩ x
    change u.app (op ⦋m⦌) x = if hx : x ∈ A.obj (op ⦋m⦌) then
        s.inr.app (op ⦋m⦌) ⟨x, hx⟩
      else s.inl.app (op ⦋m⦌) (stdSimplex.objEquiv.symm _)
    by_cases hx : x ∈ A.obj (op ⦋m⦌)
    · rw [dite_eq_left hx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hu2 (op ⦋m⦌)) ⟨x, hx⟩
    · rw [dite_eq_right hx]
      have hnot : (S.mk x).toN = σ := by by_contra hne; exact hx ((hmem x).2 hne)
      let e := (S.existsUnique_toNπ hnot).exists.choose
      have he : B.map e.op σ.simplex = x := (S.existsUnique_toNπ hnot).exists.choose_spec.2
      have hφe : φ.app (op ⦋m⦌) (stdSimplex.objEquiv.symm e) = x := by
        simpa [φ, yonedaEquiv_symm_app] using he
      conv_lhs => rw [← hφe]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hu1 (op ⦋m⦌))
        (stdSimplex.objEquiv.symm e)

/-- Pulling back a single-cell pushout square along any morphism `p : E ⟶ B` in `SSet` yields a
pushout square. -/
lemma isPushout_pullback_single_cell {E B : SSet.{u}} (p : E ⟶ B)
    {A : B.Subcomplex} {n : ℕ} {φ : (Δ[n] : SSet.{u}) ⟶ B}
    {φ_bd : (∂Δ[n] : SSet.{u}) ⟶ A} (hφ_bd : φ_bd ≫ A.ι = ∂Δ[n].ι ≫ φ)
    (hpo : IsPushout ∂Δ[n].ι φ_bd φ A.ι) :
    let E_A : E.Subcomplex := A.preimage p
    let E_Δ : SSet.{u} := pullback p φ
    let E_bd : SSet.{u} := pullback p (∂Δ[n].ι ≫ φ)
    let i_Δ : E_bd ⟶ E_Δ :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ∂Δ[n].ι)
        (by rw [Category.assoc, pullback.condition])
    let i_A : E_bd ⟶ E_A :=
      Subcomplex.lift (pullback.fst _ _) (by
        rintro m _ ⟨z, rfl⟩
        rw [Subcomplex.preimage_obj, Set.mem_preimage]
        have hc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p) (g := ∂Δ[n].ι ≫ φ)) m) z
        change p.app m ((pullback.fst p (∂Δ[n].ι ≫ φ)).app m z) =
          (∂Δ[n].ι ≫ φ).app m ((pullback.snd p (∂Δ[n].ι ≫ φ)).app m z) at hc
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hφ_bd m)
          ((pullback.snd p (∂Δ[n].ι ≫ φ)).app m z)
        change (φ_bd.app m _).val = (∂Δ[n].ι ≫ φ).app m _ at h1
        rw [hc, ← h1]; exact (φ_bd.app m _).property)
    IsPushout i_Δ i_A (pullback.fst p φ) E_A.ι := by
  classical
  intro E_A E_Δ E_bd i_Δ i_A
  have hw : i_Δ ≫ pullback.fst p φ = i_A ≫ E_A.ι := by
    simp [i_Δ, i_A]
  -- Helper: a `y : Δ[n]_m` whose image under `φ` lies outside `A_m` is outside `∂Δ[n]_m`.
  have hnot_bd_of_not_A : ∀ {m : SimplexCategoryᵒᵖ} {y : (Δ[n] : SSet.{u}).obj m},
      φ.app m y ∉ A.obj m → y ∉ (∂Δ[n]).obj m := by
    intro m y hny hy
    apply hny
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hφ_bd m) ⟨y, hy⟩
    change (φ_bd.app m ⟨y, hy⟩).val = φ.app m y at h1
    rw [← h1]; exact (φ_bd.app m ⟨y, hy⟩).property
  -- Helper: `φ.app m` maps `Δ[n]_m \ ∂Δ[n]_m` injectively outside `A_m`.
  have hmem_bd_of_mem_A : ∀ {m : SimplexCategoryᵒᵖ} {y : (Δ[n] : SSet.{u}).obj m},
      φ.app m y ∈ A.obj m → y ∈ (∂Δ[n]).obj m := by
    intro m y hyA
    by_contra hnbd
    have hpo_m : IsPushout (∂Δ[n].ι.app m) (φ_bd.app m) (φ.app m) (A.ι.app m) :=
      hpo.map ((evaluation _ _).obj m)
    let f_A : A.toSSet.obj m ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up false
    let f_Δ : (Δ[n] : SSet.{u}).obj m ⟶ ULift.{u} Bool :=
      ↾fun w ↦ ULift.up (if w ∈ (∂Δ[n]).obj m then false else true)
    have hfw : ∂Δ[n].ι.app m ≫ f_Δ = φ_bd.app m ≫ f_A := by
      ext ⟨w, hw⟩; simp [f_Δ, f_A, hw]
    let d := hpo_m.desc f_Δ f_A hfw
    have h1 : d (φ.app m y) = ULift.up true := by
      have h := ConcreteCategory.congr_hom (hpo_m.inl_desc f_Δ f_A hfw) y
      change d (φ.app m y) = f_Δ y at h
      rw [h]; simp [f_Δ, hnbd]
    have h2 : d (φ.app m y) = ULift.up false := by
      have h := ConcreteCategory.congr_hom (hpo_m.inr_desc f_Δ f_A hfw) ⟨φ.app m y, hyA⟩
      change d (φ.app m y) = f_A ⟨φ.app m y, hyA⟩ at h
      exact h
    exact Bool.noConfusion (congrArg ULift.down (h1.symm.trans h2))
  have hinj_off_bd : ∀ {m : SimplexCategoryᵒᵖ} {y y' : (Δ[n] : SSet.{u}).obj m},
      y ∉ (∂Δ[n]).obj m → y' ∉ (∂Δ[n]).obj m →
      φ.app m y' = φ.app m y → y' = y := by
    intro m y y' hy hy' hEq
    have hpo_m : IsPushout (∂Δ[n].ι.app m) (φ_bd.app m) (φ.app m) (A.ι.app m) :=
      hpo.map ((evaluation _ _).obj m)
    let f_A : A.toSSet.obj m ⟶ Option ((Δ[n] : SSet.{u}).obj m) := ↾fun _ ↦ none
    let f_Δ : (Δ[n] : SSet.{u}).obj m ⟶ Option ((Δ[n] : SSet.{u}).obj m) :=
      ↾fun w ↦ if w ∈ (∂Δ[n]).obj m then none else some w
    have hfw : ∂Δ[n].ι.app m ≫ f_Δ = φ_bd.app m ≫ f_A := by
      ext ⟨w, hw⟩; simp [f_Δ, f_A, hw]
    let d := hpo_m.desc f_Δ f_A hfw
    have h1 : d (φ.app m y') = some y' := by
      have h := ConcreteCategory.congr_hom (hpo_m.inl_desc f_Δ f_A hfw) y'
      change d (φ.app m y') = f_Δ y' at h
      rw [h]; simp [f_Δ, hy']
    have h2 : d (φ.app m y) = some y := by
      have h := ConcreteCategory.congr_hom (hpo_m.inl_desc f_Δ f_A hfw) y
      change d (φ.app m y) = f_Δ y at h
      rw [h]; simp [f_Δ, hy]
    exact Option.some.inj (h1.symm.trans (by rw [hEq]; exact h2))
  -- Every `e : E.obj m` with `p e ∉ A` lifts uniquely to `E_Δ.obj m`.
  have hlift : ∀ {m : SimplexCategoryᵒᵖ} (e : E.obj m), p.app m e ∉ A.obj m →
      ∃! z : E_Δ.obj m, (pullback.fst p φ).app m z = e := by
    intro m e he
    induction m using Opposite.rec with | op m =>
    induction m using SimplexCategory.rec with | _ k =>
    have hpo_m : IsPushout (∂Δ[n].ι.app (op ⦋k⦌)) (φ_bd.app (op ⦋k⦌))
        (φ.app (op ⦋k⦌)) (A.ι.app (op ⦋k⦌)) :=
      hpo.map ((evaluation _ _).obj (op ⦋k⦌))
    have hsurj : ∃ y : (Δ[n] : SSet.{u}) _⦋k⦌,
        φ.app (op ⦋k⦌) y = p.app (op ⦋k⦌) e := by
      obtain ⟨j, a, ha⟩ :=
        Types.jointly_surjective_of_isColimit hpo_m.isColimit (p.app (op ⦋k⦌) e)
      cases j with
      | none =>
        exfalso; apply he
        have : (∂Δ[n].ι.app (op ⦋k⦌) ≫ φ.app (op ⦋k⦌)) a = p.app (op ⦋k⦌) e := ha
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hφ_bd (op ⦋k⦌)) a
        change (φ_bd.app (op ⦋k⦌) a).val =
          (∂Δ[n].ι.app (op ⦋k⦌) ≫ φ.app (op ⦋k⦌)) a at h1
        rw [← this, ← h1]; exact (φ_bd.app (op ⦋k⦌) a).property
      | some j =>
        cases j with
        | left => exact ⟨a, ha⟩
        | right =>
          exfalso; apply he
          have : A.ι.app (op ⦋k⦌) a = p.app (op ⦋k⦌) e := ha
          rw [← this]; exact a.property
    obtain ⟨y, hy⟩ := hsurj
    let e_map : (Δ[k] : SSet.{u}) ⟶ E := yonedaEquiv.symm e
    let y_map : (Δ[k] : SSet.{u}) ⟶ Δ[n] := yonedaEquiv.symm y
    have hpe : e_map ≫ p = y_map ≫ φ := yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hy])
    let z : E_Δ _⦋k⦌ := yonedaEquiv (pullback.lift e_map y_map hpe)
    have hz_fst : (pullback.fst p φ).app (op ⦋k⦌) z = e := by
      dsimp only [z]
      rw [← yonedaEquiv_comp, pullback.lift_fst]
      exact Equiv.apply_symm_apply _ _
    have hz_snd : (pullback.snd p φ).app (op ⦋k⦌) z = y := by
      dsimp only [z]
      rw [← yonedaEquiv_comp, pullback.lift_snd]
      exact Equiv.apply_symm_apply _ _
    refine ⟨z, hz_fst, fun z' hz' ↦ ?_⟩
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        hz', hz_fst]
    · let y' := (pullback.snd p φ).app (op ⦋k⦌) z'
      have hy' : φ.app (op ⦋k⦌) y' = p.app (op ⦋k⦌) e := by
        have hc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p) (g := φ)) (op ⦋k⦌)) z'
        change p.app (op ⦋k⦌) ((pullback.fst p φ).app (op ⦋k⦌) z') =
          φ.app (op ⦋k⦌) y' at hc
        rw [← hc, hz']
      have heqy : y' = y :=
        hinj_off_bd (hnot_bd_of_not_A (by rwa [hy])) (hnot_bd_of_not_A (by rwa [hy']))
          (hy'.trans hy.symm)
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact heqy.trans hz_snd.symm
  -- Helper: lifting an element of `E_Δ.obj m` with `p (fst z) ∈ A` into `E_bd.obj m`.
  have hlift_bd : ∀ {m : SimplexCategoryᵒᵖ} (z : E_Δ.obj m)
      (he : p.app m ((pullback.fst p φ).app m z) ∈ A.obj m),
      ∃ w : E_bd.obj m, i_Δ.app m w = z ∧
        i_A.app m w = ⟨(pullback.fst p φ).app m z, he⟩ := by
    intro m z he
    induction m using Opposite.rec with | op m =>
    induction m using SimplexCategory.rec with | _ k =>
    let y := (pullback.snd p φ).app (op ⦋k⦌) z
    have hy_φ :
        φ.app (op ⦋k⦌) y = p.app (op ⦋k⦌) ((pullback.fst p φ).app (op ⦋k⦌) z) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := p) (g := φ)) (op ⦋k⦌)) z).symm
    have hy_bd : y ∈ (∂Δ[n]).obj (op ⦋k⦌) := hmem_bd_of_mem_A (by rw [hy_φ]; exact he)
    let e_map : (Δ[k] : SSet.{u}) ⟶ E :=
      yonedaEquiv.symm ((pullback.fst p φ).app (op ⦋k⦌) z)
    let y_map : (Δ[k] : SSet.{u}) ⟶ ∂Δ[n] := yonedaEquiv.symm ⟨y, hy_bd⟩
    have hcomm : e_map ≫ p = y_map ≫ (∂Δ[n].ι ≫ φ) := yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hy_φ.symm)
    let w : E_bd _⦋k⦌ := yonedaEquiv (pullback.lift e_map y_map hcomm)
    refine ⟨w, ?_, ?_⟩
    · apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only [w, i_Δ]
        rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc,
          pullback.lift_fst, pullback.lift_fst]
        exact Equiv.apply_symm_apply _ _
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only [w, i_Δ]
        rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc,
          pullback.lift_snd, pullback.lift_snd_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
    · apply Subtype.ext
      have hiA : i_A ≫ E_A.ι = pullback.fst p (∂Δ[n].ι ≫ φ) := Subcomplex.lift_ι _ _
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hiA (op ⦋k⦌)) w
      change (i_A.app (op ⦋k⦌) w).val =
        (pullback.fst p (∂Δ[n].ι ≫ φ)).app (op ⦋k⦌) w at h1
      rw [h1]
      dsimp only [w]
      rw [← yonedaEquiv_comp, pullback.lift_fst]
      exact Equiv.apply_symm_apply _ _
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s u hu1 hu2 ↦ ?_)⟩⟩
  · refine
      { app m := ↾fun e ↦
          if he : p.app m e ∈ A.obj m then s.inr.app m ⟨e, he⟩
          else s.inl.app m (hlift e he).exists.choose
        naturality m₁ m₂ f := ?_ }
    ext e
    change (if he' : p.app m₂ (E.map f e) ∈ A.obj m₂ then s.inr.app m₂ ⟨E.map f e, he'⟩
        else s.inl.app m₂ (hlift (E.map f e) he').exists.choose) =
      s.pt.map f (if he : p.app m₁ e ∈ A.obj m₁ then s.inr.app m₁ ⟨e, he⟩
        else s.inl.app m₁ (hlift e he).exists.choose)
    by_cases he : p.app m₁ e ∈ A.obj m₁
    · have hpnat : p.app m₂ (E.map f e) = B.map f (p.app m₁ e) :=
        ConcreteCategory.congr_hom (p.naturality f) e
      have he' : p.app m₂ (E.map f e) ∈ A.obj m₂ := by rw [hpnat]; exact A.map f he
      rw [dite_eq_left he, dite_eq_left he']
      exact ConcreteCategory.congr_hom (s.inr.naturality f) ⟨e, he⟩
    · rw [dite_eq_right he]
      let z := (hlift e he).exists.choose
      have hz : (pullback.fst p φ).app m₁ z = e := (hlift e he).exists.choose_spec
      have hfnat : (pullback.fst p φ).app m₂ (E_Δ.map f z) =
          E.map f ((pullback.fst p φ).app m₁ z) :=
        ConcreteCategory.congr_hom ((pullback.fst p φ).naturality f) z
      have hfz : (pullback.fst p φ).app m₂ (E_Δ.map f z) = E.map f e := by
        rw [hfnat, hz]
      have hsnat : s.inl.app m₂ (E_Δ.map f z) = s.pt.map f (s.inl.app m₁ z) :=
        ConcreteCategory.congr_hom (s.inl.naturality f) z
      change _ = s.pt.map f (s.inl.app m₁ z)
      rw [← hsnat]
      by_cases he' : p.app m₂ (E.map f e) ∈ A.obj m₂
      · rw [dite_eq_left he']
        have he'_z : p.app m₂ ((pullback.fst p φ).app m₂ (E_Δ.map f z)) ∈ A.obj m₂ := by
          rwa [hfz]
        obtain ⟨w, hw_Δ, hw_A⟩ := hlift_bd (E_Δ.map f z) he'_z
        have hw_A' : i_A.app m₂ w = ⟨E.map f e, he'⟩ := by
          apply Subtype.ext; rw [hw_A]; exact hfz
        have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition m₂) w
        simpa [hw_Δ, hw_A'] using hcond.symm
      · rw [dite_eq_right he']
        have heq_z : (hlift (E.map f e) he').exists.choose = E_Δ.map f z :=
          (hlift (E.map f e) he').unique (hlift (E.map f e) he').exists.choose_spec hfz
        rw [heq_z]
  · -- `pullback.fst ≫ desc = s.inl`
    ext m z
    change (if he : p.app m ((pullback.fst p φ).app m z) ∈ A.obj m then
        s.inr.app m ⟨(pullback.fst p φ).app m z, he⟩
      else s.inl.app m (hlift _ he).exists.choose) = s.inl.app m z
    by_cases he : p.app m ((pullback.fst p φ).app m z) ∈ A.obj m
    · rw [dite_eq_left he]
      obtain ⟨w, hw_Δ, hw_A⟩ := hlift_bd z he
      have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition m) w
      simpa [hw_Δ, hw_A] using hcond.symm
    · rw [dite_eq_right he]
      have heq_z : (hlift ((pullback.fst p φ).app m z) he).exists.choose = z :=
        (hlift _ he).unique (hlift _ he).exists.choose_spec rfl
      rw [heq_z]
  · -- `E_A.ι ≫ desc = s.inr`
    ext m ⟨e, he⟩
    have heA : p.app m e ∈ A.obj m := he
    change (if he' : p.app m e ∈ A.obj m then s.inr.app m ⟨e, he'⟩ else _) =
      s.inr.app m ⟨e, he⟩
    rw [dite_eq_left heA]
  · -- Uniqueness of `u`
    ext m e
    change u.app m e = if he : p.app m e ∈ A.obj m then s.inr.app m ⟨e, he⟩
      else s.inl.app m (hlift e he).exists.choose
    by_cases he : p.app m e ∈ A.obj m
    · rw [dite_eq_left he]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hu2 m) ⟨e, he⟩
    · rw [dite_eq_right he]
      have hz : (pullback.fst p φ).app m (hlift e he).exists.choose = e :=
        (hlift e he).exists.choose_spec
      conv_lhs => rw [← hz]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hu1 m) _

/-- Homeomorphism `|A.preimage p| ≃ₜ {z : |E| × |A| // |p| z.1 = |A.ι| z.2}` for finite `A`. -/
noncomputable def toTopPreimageHomeo {E B : SSet.{u}} (p : E ⟶ B) (A : B.Subcomplex)
    [A.toSSet.Finite] :
    |(A.preimage p : SSet.{u})| ≃ₜ {z : |E| × |A| // toTop.map p z.1 = toTop.map A.ι z.2} :=
  (TopCat.homeoOfIso (toTop.mapIso (Subcomplex.isPullback_fromPreimage p A).isoPullback)).trans
    (toTopPullbackHomeo p A.ι)

@[simp]
lemma toTopPreimageHomeo_apply {E B : SSet.{u}} (p : E ⟶ B) (A : B.Subcomplex)
    [A.toSSet.Finite] (x : |(A.preimage p : SSet.{u})|) :
    (toTopPreimageHomeo p A x).val =
      (toTop.map (A.preimage p).ι x, toTop.map (A.fromPreimage p) x) := by
  dsimp [toTopPreimageHomeo]
  rw [toTopPullbackHomeo_apply]
  ext
  · change toTop.map (pullback.fst p A.ι)
      (toTop.map (Subcomplex.isPullback_fromPreimage p A).isoPullback.hom x) = _
    rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, IsPullback.isoPullback_hom_fst]
  · change toTop.map (pullback.snd p A.ι)
      (toTop.map (Subcomplex.isPullback_fromPreimage p A).isoPullback.hom x) = _
    rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, IsPullback.isoPullback_hom_snd]

/-- The radial projection of `{z : |Δ[k + 1]| | 1 / 2 < ‖dHomeo z‖}` onto `|∂Δ[k + 1]|`. -/
noncomputable def stdSimplexDiskMap (k : ℕ) (z : |(Δ[k + 1] : SSet.{u})|) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  ((toTopStdSimplexIsoDisk.{u} (k + 1)).hom z).down.val

lemma stdSimplexDiskMap_apply (k : ℕ) (z : |(Δ[k + 1] : SSet.{u})|) :
    stdSimplexDiskMap.{u} k z = ((toTopStdSimplexIsoDisk.{u} (k + 1)).hom z).down.val := by
  rfl

lemma continuous_stdSimplexDiskMap (k : ℕ) :
    Continuous (stdSimplexDiskMap.{u} k) :=
  continuous_subtypeVal.comp (continuous_uliftDown.comp
    (toTopStdSimplexIsoDisk.{u} (k + 1)).hom.hom.continuous)

lemma norm_stdSimplexDiskMap_eq_one_iff (k : ℕ) (z : |(Δ[k + 1] : SSet.{u})|) :
    ‖stdSimplexDiskMap.{u} k z‖ = 1 ↔
      z ∈ Set.range (toTop.map (∂Δ[k + 1].ι : (∂Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 1])) := by
  let w := ⦋k + 1⦌.toTopHomeo z
  have hz : z = ⦋k + 1⦌.toTopHomeo.symm w := (Homeomorph.symm_apply_apply _ z).symm
  rw [hz]
  have hnorm : ‖stdSimplexDiskMap.{u} k (⦋k + 1⦌.toTopHomeo.symm w)‖ =
      ‖(stdSimplexDiskHomeo (k + 1) w : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
    dsimp [stdSimplexDiskMap]; rw [toTopStdSimplexIsoDisk_hom_apply]
  rw [hnorm, norm_stdSimplexDiskHomeo_eq_one_iff,
    ← mem_range_diskBoundaryInclusion_toTopStdSimplexIsoDisk_iff]
  have hsq : (toTopBoundaryIsoDiskBoundary.{u} (k + 1)).hom.left ≫
        TopCat.diskBoundaryInclusion (k + 1) =
      toTop.map ∂Δ[k + 1].ι ≫ (toTopBoundaryIsoDiskBoundary.{u} (k + 1)).hom.right :=
    (toTopBoundaryIsoDiskBoundary.{u} (k + 1)).hom.w
  have hright : (toTopBoundaryIsoDiskBoundary.{u} (k + 1)).hom.right =
      (toTopStdSimplexIsoDisk.{u} (k + 1)).hom := by
    have := toTopBoundaryIsoDiskBoundary_right.{u} (k + 1)
    exact congrArg Iso.hom this
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(toTopBoundaryIsoDiskBoundary.{u} (k + 1)).inv.left s, ?_⟩
    apply (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} (k + 1))).injective
    change (toTopStdSimplexIsoDisk.{u} (k + 1)).hom _ = _
    rw [← hright, ← ConcreteCategory.comp_apply, ← hsq, ConcreteCategory.comp_apply]
    have hli : (toTopBoundaryIsoDiskBoundary.{u} (k + 1)).hom.left
        ((toTopBoundaryIsoDiskBoundary.{u} (k + 1)).inv.left s) = s := by
      rw [← ConcreteCategory.comp_apply]
      have := congrArg Arrow.Hom.left (toTopBoundaryIsoDiskBoundary.{u} (k + 1)).inv_hom_id
      rw [CategoryTheory.Arrow.comp_left] at this
      rw [this]; rfl
    rw [hli]; exact hs
  · rintro ⟨u, hu⟩
    refine ⟨(toTopBoundaryIsoDiskBoundary.{u} (k + 1)).hom.left u, ?_⟩
    rw [← ConcreteCategory.comp_apply, hsq, ConcreteCategory.comp_apply, hright, hu]

end FiniteLocalTriviality

end SSet
