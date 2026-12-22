/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Jordan
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscGrow
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ArcDrawings

@[expose] public section

namespace PaperLib.GraphMinor.GM09

open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11

universe u v w

variable {α : Type u} {β : Type v}

/-! ## Module 2: `GraphDrawing` Transport, Gluing, and Atomic Constructors -/

/-- Transport a drawing `D : Drawing S` whose point set `D.U` is compact along a continuous map
`f : S → S'` injective on `D.U`. -/
theorem exists_transport_of_isCompact {S S' : Type*} [TopologicalSpace S] [Nonempty S]
    [TopologicalSpace S'] [T2Space S']
    (D : Drawing S) (hUc : IsCompact D.U) {f : S → S'} (hf : Continuous f) (hinj : InjOn f D.U) :
    ∃ D' : Drawing S', D'.U = f '' D.U ∧ D'.V = f '' D.V ∧ D'.E = image f '' D.E ∧
      ∀ e ∈ D.E, closure (f '' e) = f '' closure e := by
  classical
  have : CompactSpace D.U := isCompact_iff_compactSpace.mp hUc
  let ι : D.U → S' := fun x => f x.val
  have hιc : Continuous ι := hf.comp continuous_subtypeVal
  have hιi : Function.Injective ι := fun x y h => Subtype.ext (hinj x.property y.property h)
  have hemb := hιc.isClosedEmbedding hιi
  have hrange : range ι = f '' D.U := by
    ext y
    simp [ι]
  let φ : D.U ≃ₜ range ι := hemb.isEmbedding.toHomeomorph
  let g : S' → S := Function.invFunOn f D.U
  have hgf : ∀ x ∈ D.U, g (f x) = x := fun x hx => by
    have h := Function.invFunOn_mem (f := f) (s := D.U) ⟨x, hx, rfl⟩
    exact hinj h hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have hg : ContinuousOn g (f '' D.U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (f '' D.U).domRestrict g =
        fun y => (φ.symm ⟨y.val, hrange.symm ▸ y.property⟩).val := by
      funext y
      have h₁ : ι (φ.symm ⟨y.val, hrange.symm ▸ y.property⟩) = y.val :=
        congrArg Subtype.val (φ.apply_symm_apply ⟨y.val, hrange.symm ▸ y.property⟩)
      have h₂ := hgf _ (φ.symm ⟨y.val, hrange.symm ▸ y.property⟩).property
      change g y.val = _
      rw [← h₂]
      exact congrArg g h₁.symm
    rw [heq]
    refine continuous_subtypeVal.comp (φ.symm.continuous.comp ?_)
    exact Continuous.subtype_mk continuous_subtypeVal _
  have hsub : D.U \ D.V ⊆ D.U := sdiff_subset
  have hgF : ContinuousOn g (f '' (D.U \ D.V)) := hg.mono (image_mono hsub)
  have harc := arcComponentsIn_image (F := D.U \ D.V) hf.continuousOn hgF fun x hx => hgf x hx.1
  have hdiff : f '' D.U \ f '' D.V = f '' (D.U \ D.V) :=
    (InjOn.image_sdiff_subset hinj D.V_subset_U).symm
  have hcl : ∀ e ∈ D.E, closure (f '' e) = f '' closure e := by
    intro e he
    apply subset_antisymm
    · have hc : IsCompact (f '' closure e) :=
        (hUc.of_isClosed_subset isClosed_closure (D.closure_subset_U he)).image hf
      exact closure_minimal (image_mono subset_closure) hc.isClosed
    · exact image_closure_subset_closure_image hf
  have hcap : ∀ e ∈ D.E, closure (f '' e) ∩ f '' D.V = f '' (closure e ∩ D.V) := by
    intro e he
    rw [hcl e he]
    exact (InjOn.image_inter hinj (D.closure_subset_U he) D.V_subset_U).symm
  refine ⟨⟨f '' D.U, f '' D.V, image_mono D.V_subset_U, hUc.image hf |>.isClosed,
    D.finite_V.image f, ?_, ?_⟩, rfl, rfl, ?_, hcl⟩
  rotate_left 2
  · change arcComponentsIn (f '' D.U \ f '' D.V) = _
    rw [hdiff, harc]
    rfl
  · rw [hdiff, harc]
    exact D.finite_edges.image _
  · rw [hdiff, harc]
    rintro _ ⟨e, he, rfl⟩
    have hinje : InjOn f (closure e) := hinj.mono (D.closure_subset_U he)
    rw [hcap e he]
    rcases D.edge_cond e he with ⟨u, v, huv, hc, hL⟩ | ⟨u, hc, hF⟩
    · left
      have hmem : ∀ z ∈ ({u, v} : Set S), z ∈ closure e := fun z hz => by
        rw [← hc] at hz
        exact hz.1
      refine ⟨f u, f v, fun h => huv (hinje (hmem u (by simp)) (hmem v (by simp)) h), ?_, ?_⟩
      · rw [hc, image_pair]
      · obtain ⟨φ₁, h0, h1⟩ := hL
        have hc₁ : Continuous fun t => f (φ₁ t).val :=
          hf.comp (continuous_subtypeVal.comp φ₁.continuous)
        have hi₁ : Function.Injective fun t => f (φ₁ t).val := fun x y h =>
          φ₁.injective (Subtype.ext (hinje (φ₁ x).property (φ₁ y).property h))
        have hl := isLine_range hc₁ hi₁
        have hr : range (fun t => f (φ₁ t).val) = f '' closure e := by
          ext y
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨_, (φ₁ t).property, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨φ₁.symm ⟨x, hx⟩, by simp⟩
        rw [hr, ← hcl e he] at hl
        simpa only [h0, h1] using hl
    · right
      refine ⟨f u, ?_, ?_⟩
      · rw [hc, image_singleton]
      · obtain ⟨φ₂⟩ := hF
        have hc₂ : Continuous fun t => f (φ₂ t).val :=
          hf.comp (continuous_subtypeVal.comp φ₂.continuous)
        have hi₂ : Function.Injective fun t => f (φ₂ t).val := fun x y h =>
          φ₂.injective (Subtype.ext (hinje (φ₂ x).property (φ₂ y).property h))
        have hr : range (fun t => f (φ₂ t).val) = f '' closure e := by
          ext y
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨_, (φ₂ t).property, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨φ₂.symm ⟨x, hx⟩, by simp⟩
        have hem := (hc₂.isClosedEmbedding hi₂).isEmbedding.toHomeomorph
        exact ⟨hem.trans (Homeomorph.setCongr (hr.trans (hcl e he).symm))⟩

/-- If `Γ : GraphDrawing G S` has `(Γ.iso.vertexEquiv v).1 = ν v.1` for all `v : V(G)`, then
`Γ.drawing.V = ν '' V(G)`. -/
theorem drawing_V_eq_image {S : Type*} [TopologicalSpace S] {G : Graph α β}
    (Γ : GraphDrawing G S) {ν : α → S}
    (hν : ∀ v : V(G), (Γ.iso.vertexEquiv v).val = ν v.val) :
    Γ.drawing.V = ν '' V(G) := by
  ext y
  constructor
  · intro hy
    let v := Γ.iso.vertexEquiv.symm ⟨y, hy⟩
    refine ⟨v.val, v.property, ?_⟩
    rw [← hν v, Γ.iso.vertexEquiv.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩
    rw [← hν ⟨x, hx⟩]
    exact (Γ.iso.vertexEquiv ⟨x, hx⟩).property

/-- Transport a `GraphDrawing G S` with compact `U` along a continuous map `f : S → S'` injective on
`U`. -/
theorem GraphDrawing.transport {S S' : Type*} [TopologicalSpace S] [Nonempty S]
    [TopologicalSpace S'] [T2Space S'] {G : Graph α β}
    (Γ : GraphDrawing G S) (hUc : IsCompact Γ.drawing.U) {ν : α → S}
    (hν : ∀ v : V(G), (Γ.iso.vertexEquiv v).val = ν v.val)
    {f : S → S'} (hf : Continuous f) (hinj : InjOn f Γ.drawing.U) :
    ∃ Γ' : GraphDrawing G S',
      Γ'.drawing.U = f '' Γ.drawing.U ∧
      Γ'.drawing.V = f '' Γ.drawing.V ∧
      ∀ v : V(G), (Γ'.iso.vertexEquiv v).val = f (ν v.val) := by
  obtain ⟨D', hU', hV', hE', hcl⟩ := exists_transport_of_isCompact Γ.drawing hUc hf hinj
  have hinjV : InjOn f Γ.drawing.V := hinj.mono Γ.drawing.V_subset_U
  have hinjE : InjOn (image f) Γ.drawing.E := by
    intro e₁ he₁ e₂ he₂ heq
    ext x
    constructor
    · intro hx₁
      have hfx : f x ∈ f '' e₂ := heq ▸ ⟨x, hx₁, rfl⟩
      obtain ⟨y, hy₂, hfy⟩ := hfx
      have hxy : y = x :=
        hinj (Γ.drawing.closure_subset_U he₂ (subset_closure hy₂))
          (Γ.drawing.closure_subset_U he₁ (subset_closure hx₁)) hfy
      exact hxy ▸ hy₂
    · intro hx₂
      have hfx : f x ∈ f '' e₁ := heq.symm ▸ ⟨x, hx₂, rfl⟩
      obtain ⟨y, hy₁, hfy⟩ := hfx
      have hxy : y = x :=
        hinj (Γ.drawing.closure_subset_U he₁ (subset_closure hy₁))
          (Γ.drawing.closure_subset_U he₂ (subset_closure hx₂)) hfy
      exact hxy ▸ hy₁
  let vFun : Γ.drawing.V → D'.V := fun x => ⟨f x.val, hV' ▸ ⟨x.val, x.property, rfl⟩⟩
  have hvFun_bij : Function.Bijective vFun :=
    ⟨fun x y h => Subtype.ext (hinjV x.property y.property (congrArg Subtype.val h)),
     fun z => by
       have hz : z.val ∈ f '' Γ.drawing.V := hV' ▸ z.property
       obtain ⟨x, hx, hfx⟩ := hz
       exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  let eFun : Γ.drawing.E → D'.E := fun e => ⟨f '' e.val, hE' ▸ ⟨e.val, e.property, rfl⟩⟩
  have heFun_bij : Function.Bijective eFun :=
    ⟨fun e₁ e₂ h => Subtype.ext (hinjE e₁.property e₂.property (congrArg Subtype.val h)),
     fun a => by
       have ha : a.val ∈ image f '' Γ.drawing.E := hE' ▸ a.property
       obtain ⟨e, he, hfe⟩ := ha
       exact ⟨⟨e, he⟩, Subtype.ext hfe⟩⟩
  let vEquiv : Γ.drawing.V ≃ D'.V := Equiv.ofBijective vFun hvFun_bij
  let eEquiv : Γ.drawing.E ≃ D'.E := Equiv.ofBijective eFun heFun_bij
  have hvEquiv_val : ∀ x : Γ.drawing.V, (vEquiv x).val = f x.val := fun _ => rfl
  have heEquiv_val : ∀ e : Γ.drawing.E, (eEquiv e).val = f '' e.val := fun _ => rfl
  let iso' : Iso G D'.toGraph :=
    { vertexEquiv := Γ.iso.vertexEquiv.trans vEquiv
      edgeEquiv := Γ.iso.edgeEquiv.trans eEquiv
      isLink_iff := fun {e x y} => by
        rw [Γ.iso.isLink_iff]
        let e₀ := Γ.iso.edgeEquiv e
        let x₀ := Γ.iso.vertexEquiv x
        let y₀ := Γ.iso.vertexEquiv y
        change Γ.drawing.toGraph.IsLink e₀.val x₀.val y₀.val ↔
          D'.toGraph.IsLink (f '' e₀.val) (f x₀.val) (f y₀.val)
        have he' : f '' e₀.val ∈ D'.E := hE' ▸ ⟨e₀.val, e₀.property, rfl⟩
        have hx' : f x₀.val ∈ D'.V := hV' ▸ ⟨x₀.val, x₀.property, rfl⟩
        have hy' : f y₀.val ∈ D'.V := hV' ▸ ⟨y₀.val, y₀.property, rfl⟩
        have hcap : closure (f '' e₀.val) ∩ D'.V = f '' (closure e₀.val ∩ Γ.drawing.V) := by
          rw [hcl e₀.val e₀.property, hV']
          exact (InjOn.image_inter hinj
              (Γ.drawing.closure_subset_U e₀.property) Γ.drawing.V_subset_U).symm
        constructor
        · rintro ⟨_, _, _, hc⟩
          refine ⟨he', hx', hy', ?_⟩
          rw [hcap, hc, image_pair]
        · rintro ⟨_, _, _, hc'⟩
          refine ⟨e₀.property, x₀.property, y₀.property, ?_⟩
          rw [hcap, ← image_pair] at hc'
          have hsub1 : closure e₀.val ∩ Γ.drawing.V ⊆ Γ.drawing.U :=
            inter_subset_right.trans Γ.drawing.V_subset_U
          have hsub2 : ({x₀.val, y₀.val} : Set S) ⊆ Γ.drawing.U := by
            rintro z (rfl | rfl)
            · exact Γ.drawing.V_subset_U x₀.property
            · exact Γ.drawing.V_subset_U y₀.property
          exact hinj.image_eq_image_iff hsub1 hsub2 |>.mp hc' }
  refine ⟨⟨D', iso'⟩, hU', hV', fun v => ?_⟩
  change f (Γ.iso.vertexEquiv v).val = f (ν v.val)
  rw [hν v]

/-- Glue two `GraphDrawing`s on `G₁, G₂ ≤ G` whose drawings meet only inside `ν '' (V(G₁) ∩
V(G₂))`. -/
theorem GraphDrawing.glue_edges {S : Type*} [TopologicalSpace S] {G G₁ G₂ : Graph α β}
    (hG₁ : G₁ ≤ G) (hG₂ : G₂ ≤ G)
    (hV_union : V(G₁) ∪ V(G₂) = V(G))
    (hE_union : E(G₁) ∪ E(G₂) = E(G))
    (hE_disj : Disjoint E(G₁) E(G₂))
    {ν : α → S} (hν_inj : InjOn ν V(G))
    (Γ₁ : GraphDrawing G₁ S) (Γ₂ : GraphDrawing G₂ S)
    (hν₁ : ∀ v : V(G₁), (Γ₁.iso.vertexEquiv v).val = ν v.val)
    (hν₂ : ∀ v : V(G₂), (Γ₂.iso.vertexEquiv v).val = ν v.val)
    (hmeet : Γ₁.drawing.U ∩ Γ₂.drawing.U ⊆ ν '' (V(G₁) ∩ V(G₂))) :
    ∃ Γ : GraphDrawing G S,
      Γ.drawing.U = Γ₁.drawing.U ∪ Γ₂.drawing.U ∧
      (∀ v : V(G), (Γ.iso.vertexEquiv v).val = ν v.val) ∧
      (∀ e, graphDrawingEdgeSet Γ e =
        graphDrawingEdgeSet Γ₁ e ∪ graphDrawingEdgeSet Γ₂ e) := by
  classical
  have hV₁_eq : Γ₁.drawing.V = ν '' V(G₁) := drawing_V_eq_image Γ₁ hν₁
  have hV₂_eq : Γ₂.drawing.V = ν '' V(G₂) := drawing_V_eq_image Γ₂ hν₂
  have hmeet_V : Γ₁.drawing.U ∩ Γ₂.drawing.U ⊆ Γ₁.drawing.V ∩ Γ₂.drawing.V := by
    refine hmeet.trans ?_
    rw [hV₁_eq, hV₂_eq]
    exact image_inter_subset ν V(G₁) V(G₂)
  let D := Γ₁.drawing.glue Γ₂.drawing hmeet_V
  have hD_V : D.V = ν '' V(G) := by
    change Γ₁.drawing.V ∪ Γ₂.drawing.V = _
    rw [hV₁_eq, hV₂_eq, ← image_union, hV_union]
  have hD_E : D.E = Γ₁.drawing.E ∪ Γ₂.drawing.E := Drawing.glue_E hmeet_V
  have hsub₁ : Γ₁.drawing.IsSubdrawing D :=
    ⟨subset_union_left, hD_E.symm ▸ subset_union_left⟩
  have hsub₂ : Γ₂.drawing.IsSubdrawing D :=
    ⟨subset_union_right, hD_E.symm ▸ subset_union_right⟩
  have hdisj_DE : Disjoint Γ₁.drawing.E Γ₂.drawing.E := by
    rw [disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨z, hz⟩ := ha₁.1
    have hz₁ : z ∈ Γ₁.drawing.U \ Γ₁.drawing.V := ha₁.2.1 hz
    have hz₂ : z ∈ Γ₂.drawing.U \ Γ₂.drawing.V := ha₂.2.1 hz
    exact hz₁.2 (hmeet_V ⟨hz₁.1, hz₂.1⟩).1
  let vFun : V(G) → D.V := fun v => ⟨ν v.val, hD_V ▸ ⟨v.val, v.property, rfl⟩⟩
  have hvFun_bij : Function.Bijective vFun :=
    ⟨fun v₁ v₂ h => Subtype.ext (hν_inj v₁.property v₂.property (congrArg Subtype.val h)),
     fun z => by
       have hz : z.val ∈ ν '' V(G) := hD_V ▸ z.property
       obtain ⟨x, hx, hnx⟩ := hz
       exact ⟨⟨x, hx⟩, Subtype.ext hnx⟩⟩
  let vEquiv : V(G) ≃ D.V := Equiv.ofBijective vFun hvFun_bij
  have hvEquiv_val : ∀ v : V(G), (vEquiv v).val = ν v.val := fun _ => rfl
  have he₂_of_not_1 : ∀ e : E(G), e.val ∉ E(G₁) → e.val ∈ E(G₂) := fun e he₁ => by
    have : e.val ∈ E(G₁) ∪ E(G₂) := hE_union.symm ▸ e.property
    exact this.resolve_left he₁
  let eFun : E(G) → D.E := fun e =>
    if he₁ : e.val ∈ E(G₁) then
      ⟨(Γ₁.iso.edgeEquiv ⟨e.val, he₁⟩).val, hD_E ▸ Or.inl (Γ₁.iso.edgeEquiv ⟨e.val, he₁⟩).property⟩
    else
      ⟨(Γ₂.iso.edgeEquiv ⟨e.val, he₂_of_not_1 e he₁⟩).val,
       hD_E ▸ Or.inr (Γ₂.iso.edgeEquiv ⟨e.val, he₂_of_not_1 e he₁⟩).property⟩
  have heFun_bij : Function.Bijective eFun := by
    refine ⟨fun e₁ e₂ heq => ?_, fun a => ?_⟩
    · have hval := congrArg Subtype.val heq
      dsimp [eFun] at hval
      split_ifs at hval with h1 h2 h2
      · have h := Γ₁.iso.edgeEquiv.injective (Subtype.ext hval)
        have h' : e₁.val = e₂.val := congrArg (fun x : E(G₁) => x.val) h
        exact Subtype.ext h'
      · exfalso
        have ha₁ : (Γ₁.iso.edgeEquiv ⟨e₁.val, h1⟩).val ∈ Γ₁.drawing.E :=
          (Γ₁.iso.edgeEquiv ⟨e₁.val, h1⟩).property
        have ha₂ : (Γ₁.iso.edgeEquiv ⟨e₁.val, h1⟩).val ∈ Γ₂.drawing.E := by
          rw [hval]
          exact (Γ₂.iso.edgeEquiv ⟨e₂.val, he₂_of_not_1 e₂ h2⟩).property
        exact disjoint_left.mp hdisj_DE ha₁ ha₂
      · exfalso
        have ha₁ : (Γ₁.iso.edgeEquiv ⟨e₂.val, h2⟩).val ∈ Γ₁.drawing.E :=
          (Γ₁.iso.edgeEquiv ⟨e₂.val, h2⟩).property
        have ha₂ : (Γ₁.iso.edgeEquiv ⟨e₂.val, h2⟩).val ∈ Γ₂.drawing.E := by
          rw [← hval]
          exact (Γ₂.iso.edgeEquiv ⟨e₁.val, he₂_of_not_1 e₁ h1⟩).property
        exact disjoint_left.mp hdisj_DE ha₁ ha₂
      · have h := Γ₂.iso.edgeEquiv.injective (Subtype.ext hval)
        have h' : e₁.val = e₂.val := congrArg (fun x : E(G₂) => x.val) h
        exact Subtype.ext h'
    · have ha_union : a.val ∈ Γ₁.drawing.E ∪ Γ₂.drawing.E := hD_E ▸ a.property
      rcases ha_union with ha₁ | ha₂
      · let e₁ := Γ₁.iso.edgeEquiv.symm ⟨a.val, ha₁⟩
        have he₁_1 : e₁.val ∈ E(G₁) := e₁.property
        refine ⟨⟨e₁.val, hG₁.edgeSet_mono he₁_1⟩, ?_⟩
        apply Subtype.ext
        dsimp [eFun]
        split_ifs
        exact congrArg (fun x : Γ₁.drawing.E => x.val)
          (Γ₁.iso.edgeEquiv.apply_symm_apply ⟨a.val, ha₁⟩)
      · let e₂ := Γ₂.iso.edgeEquiv.symm ⟨a.val, ha₂⟩
        have he₂_not_1 : e₂.val ∉ E(G₁) := disjoint_right.mp hE_disj e₂.property
        refine ⟨⟨e₂.val, hG₂.edgeSet_mono e₂.property⟩, ?_⟩
        apply Subtype.ext
        dsimp [eFun]
        split_ifs
        exact congrArg (fun x : Γ₂.drawing.E => x.val)
          (Γ₂.iso.edgeEquiv.apply_symm_apply ⟨a.val, ha₂⟩)
  let eEquiv : E(G) ≃ D.E := Equiv.ofBijective eFun heFun_bij
  have heEquiv_val : ∀ e : E(G), (eEquiv e).val = (eFun e).val := fun _ => rfl
  let iso : Iso G D.toGraph :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      isLink_iff := fun {e x y} => by
        change G.IsLink e.val x.val y.val ↔
            D.toGraph.IsLink (eEquiv e).val (vEquiv x).val (vEquiv y).val
        rw [heEquiv_val, hvEquiv_val, hvEquiv_val]
        dsimp [eFun]
        split_ifs with he₁
        · have ha₁ : (Γ₁.iso.edgeEquiv ⟨e.val, he₁⟩).val ∈ Γ₁.drawing.E :=
            (Γ₁.iso.edgeEquiv ⟨e.val, he₁⟩).property
          rw [← hsub₁.isLink_iff ha₁]
          constructor
          · intro hlinkG
            have hlink₁ : G₁.IsLink e.val x.val y.val := (hG₁.isLink_iff he₁).mpr hlinkG
            have hx₁ : x.val ∈ V(G₁) := hlink₁.left_mem
            have hy₁ : y.val ∈ V(G₁) := hlink₁.right_mem
            have hlinkD' := (Γ₁.iso.isLink_iff (e := ⟨e.val, he₁⟩) (x := ⟨x.val, hx₁⟩)
              (y := ⟨y.val, hy₁⟩)).mp hlink₁
            change Γ₁.drawing.toGraph.IsLink (Γ₁.iso.edgeEquiv ⟨e.val, he₁⟩).val
              (Γ₁.iso.vertexEquiv ⟨x.val, hx₁⟩).val (Γ₁.iso.vertexEquiv ⟨y.val, hy₁⟩).val at hlinkD'
            rwa [hν₁ ⟨x.val, hx₁⟩, hν₁ ⟨y.val, hy₁⟩] at hlinkD'
          · intro hlinkD
            have hxV₁ : ν x.val ∈ Γ₁.drawing.V := hlinkD.2.1
            have hyV₁ : ν y.val ∈ Γ₁.drawing.V := hlinkD.2.2.1
            rw [hV₁_eq] at hxV₁ hyV₁
            obtain ⟨x', hx'₁, hx'_eq⟩ := hxV₁
            obtain ⟨y', hy'₁, hy'_eq⟩ := hyV₁
            have hx_eq : x' = x.val := hν_inj (hG₁.vertexSet_mono hx'₁) x.property hx'_eq
            have hy_eq : y' = y.val := hν_inj (hG₁.vertexSet_mono hy'₁) y.property hy'_eq
            have hx₁ : x.val ∈ V(G₁) := hx_eq ▸ hx'₁
            have hy₁ : y.val ∈ V(G₁) := hy_eq ▸ hy'₁
            have hlinkD' : Γ₁.drawing.toGraph.IsLink (Γ₁.iso.edgeEquiv ⟨e.val, he₁⟩).val
                (Γ₁.iso.vertexEquiv ⟨x.val, hx₁⟩).val (Γ₁.iso.vertexEquiv ⟨y.val, hy₁⟩).val := by
              rwa [hν₁ ⟨x.val, hx₁⟩, hν₁ ⟨y.val, hy₁⟩]
            exact ((Γ₁.iso.isLink_iff (e := ⟨e.val, he₁⟩) (x := ⟨x.val, hx₁⟩)
              (y := ⟨y.val, hy₁⟩)).mpr hlinkD').mono hG₁
        · have he₂ : e.val ∈ E(G₂) := he₂_of_not_1 e he₁
          have ha₂ : (Γ₂.iso.edgeEquiv ⟨e.val, he₂⟩).val ∈ Γ₂.drawing.E :=
            (Γ₂.iso.edgeEquiv ⟨e.val, he₂⟩).property
          rw [← hsub₂.isLink_iff ha₂]
          constructor
          · intro hlinkG
            have hlink₂ : G₂.IsLink e.val x.val y.val := (hG₂.isLink_iff he₂).mpr hlinkG
            have hx₂ : x.val ∈ V(G₂) := hlink₂.left_mem
            have hy₂ : y.val ∈ V(G₂) := hlink₂.right_mem
            have hlinkD' := (Γ₂.iso.isLink_iff (e := ⟨e.val, he₂⟩) (x := ⟨x.val, hx₂⟩)
              (y := ⟨y.val, hy₂⟩)).mp hlink₂
            change Γ₂.drawing.toGraph.IsLink (Γ₂.iso.edgeEquiv ⟨e.val, he₂⟩).val
              (Γ₂.iso.vertexEquiv ⟨x.val, hx₂⟩).val (Γ₂.iso.vertexEquiv ⟨y.val, hy₂⟩).val at hlinkD'
            rwa [hν₂ ⟨x.val, hx₂⟩, hν₂ ⟨y.val, hy₂⟩] at hlinkD'
          · intro hlinkD
            have hxV₂ : ν x.val ∈ Γ₂.drawing.V := hlinkD.2.1
            have hyV₂ : ν y.val ∈ Γ₂.drawing.V := hlinkD.2.2.1
            rw [hV₂_eq] at hxV₂ hyV₂
            obtain ⟨x', hx'₂, hx'_eq⟩ := hxV₂
            obtain ⟨y', hy'₂, hy'_eq⟩ := hyV₂
            have hx_eq : x' = x.val := hν_inj (hG₂.vertexSet_mono hx'₂) x.property hx'_eq
            have hy_eq : y' = y.val := hν_inj (hG₂.vertexSet_mono hy'₂) y.property hy'_eq
            have hx₂ : x.val ∈ V(G₂) := hx_eq ▸ hx'₂
            have hy₂ : y.val ∈ V(G₂) := hy_eq ▸ hy'₂
            have hlinkD' : Γ₂.drawing.toGraph.IsLink (Γ₂.iso.edgeEquiv ⟨e.val, he₂⟩).val
                (Γ₂.iso.vertexEquiv ⟨x.val, hx₂⟩).val (Γ₂.iso.vertexEquiv ⟨y.val, hy₂⟩).val := by
              rwa [hν₂ ⟨x.val, hx₂⟩, hν₂ ⟨y.val, hy₂⟩]
            exact ((Γ₂.iso.isLink_iff (e := ⟨e.val, he₂⟩) (x := ⟨x.val, hx₂⟩)
              (y := ⟨y.val, hy₂⟩)).mpr hlinkD').mono hG₂ }
  refine ⟨⟨D, iso⟩, rfl, hvEquiv_val, fun e => ?_⟩
  ext x
  simp only [graphDrawingEdgeSet, mem_iUnion, mem_union]
  constructor
  · rintro ⟨he, hx⟩
    have hx' : x ∈ (eFun ⟨e, he⟩).val := hx
    dsimp [eFun] at hx'
    split_ifs at hx' with he₁
    · exact Or.inl ⟨he₁, hx'⟩
    · exact Or.inr ⟨he₂_of_not_1 ⟨e, he⟩ he₁, hx'⟩
  · rintro (⟨he₁, hx⟩ | ⟨he₂, hx⟩)
    · refine ⟨hG₁.edgeSet_mono he₁, ?_⟩
      change x ∈ (eFun ⟨e, hG₁.edgeSet_mono he₁⟩).val
      dsimp [eFun]
      rw [dite_eq_left_of_eq_true (eq_true he₁)]
      exact hx
    · have hn : e ∉ E(G₁) := disjoint_right.mp hE_disj he₂
      refine ⟨hG₂.edgeSet_mono he₂, ?_⟩
      change x ∈ (eFun ⟨e, hG₂.edgeSet_mono he₂⟩).val
      dsimp [eFun]
      rw [dite_eq_right_of_eq_false (eq_false hn)]
      exact hx

/-- Gluing two drawings along common vertices. -/
theorem GraphDrawing.glue {S : Type*} [TopologicalSpace S] {G G₁ G₂ : Graph α β}
    (hG₁ : G₁ ≤ G) (hG₂ : G₂ ≤ G)
    (hV_union : V(G₁) ∪ V(G₂) = V(G))
    (hE_union : E(G₁) ∪ E(G₂) = E(G))
    (hE_disj : Disjoint E(G₁) E(G₂))
    {ν : α → S} (hν_inj : InjOn ν V(G))
    (Γ₁ : GraphDrawing G₁ S) (Γ₂ : GraphDrawing G₂ S)
    (hν₁ : ∀ v : V(G₁), (Γ₁.iso.vertexEquiv v).val = ν v.val)
    (hν₂ : ∀ v : V(G₂), (Γ₂.iso.vertexEquiv v).val = ν v.val)
    (hmeet : Γ₁.drawing.U ∩ Γ₂.drawing.U ⊆ ν '' (V(G₁) ∩ V(G₂))) :
    ∃ Γ : GraphDrawing G S,
      Γ.drawing.U = Γ₁.drawing.U ∪ Γ₂.drawing.U ∧
      ∀ v : V(G), (Γ.iso.vertexEquiv v).val = ν v.val := by
  obtain ⟨Γ, h₁, h₂, -⟩ := GraphDrawing.glue_edges hG₁ hG₂ hV_union hE_union hE_disj hν_inj Γ₁ Γ₂
    hν₁ hν₂ hmeet
  exact ⟨Γ, h₁, h₂⟩

/-- Construct a `GraphDrawing` for an edgeless finite graph `G` from an injection `ν` on `V(G)`. -/
theorem GraphDrawing.of_edgeless {S : Type*} [TopologicalSpace S] [T1Space S] {G : Graph α β}
    (hV_fin : V(G).Finite) (hE : E(G) = ∅) {ν : α → S} (hν_inj : InjOn ν V(G)) :
    ∃ Γ : GraphDrawing G S,
      Γ.drawing.U = ν '' V(G) ∧
      ∀ v : V(G), (Γ.iso.vertexEquiv v).val = ν v.val := by
  let D := pointsDrawing (hV_fin.image ν)
  have hD_E : D.E = ∅ := by
    refine Subset.antisymm (fun C hC => ?_) (empty_subset _)
    rcases hC with ⟨⟨x, hx⟩, hsub, -⟩
    exact (hsub hx).2 (hsub hx).1
  let vEquiv : V(G) ≃ D.V := Equiv.Set.imageOfInjOn ν V(G) hν_inj
  have h_no_e : ∀ e : E(G), False := fun ⟨x, hx⟩ => by rw [hE] at hx; exact hx
  have h_no_a : ∀ a : D.E, False := fun ⟨x, hx⟩ => by rw [hD_E] at hx; exact hx
  let eEquiv : E(G) ≃ D.E :=
    { toFun := fun e => (h_no_e e).elim
      invFun := fun a => (h_no_a a).elim
      left_inv := fun e => (h_no_e e).elim
      right_inv := fun a => (h_no_a a).elim }
  let iso : Iso G D.toGraph :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      isLink_iff := fun {e _ _} => (h_no_e e).elim }
  exact ⟨⟨D, iso⟩, rfl, fun _ => rfl⟩

/-- Construct a `GraphDrawing` for a single non-loop edge `e₀` between `u ≠ v` along a line `K`. -/
theorem GraphDrawing.of_single_edge {S : Type*} [TopologicalSpace S] [T2Space S] {G : Graph α β}
    {u v : α} {e₀ : β} (hV : V(G) = {u, v}) (hE : E(G) = {e₀}) (hlink : G.IsLink e₀ u v)
    {ν : α → S} (hν_ne : ν u ≠ ν v) {K : Set S} (hK : IsLineWithEnds K (ν u) (ν v)) :
    ∃ Γ : GraphDrawing G S,
      Γ.drawing.U = K ∧
      ∀ w : V(G), (Γ.iso.vertexEquiv w).val = ν w.val := by
  have huv : u ≠ v := fun h => hν_ne (congrArg ν h)
  have hν_inj : InjOn ν V(G) := by
    rw [hV]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · exact (hν_ne hxy).elim
    · exact (hν_ne hxy.symm).elim
    · rfl
  let D := lineDrawing hK hν_ne
  have hD_V : D.V = ν '' V(G) := by
    change {ν u, ν v} = _
    rw [hV, image_pair]
  have hD_E : D.E = {K \ {ν u, ν v}} := lineDrawing_E hK hν_ne
  let vFun : V(G) → D.V := fun w => ⟨ν w.val, hD_V ▸ ⟨w.val, w.property, rfl⟩⟩
  have hvFun_bij : Function.Bijective vFun :=
    ⟨fun w₁ w₂ h => Subtype.ext (hν_inj w₁.property w₂.property (congrArg Subtype.val h)),
     fun z => by
       have hz : z.val ∈ ν '' V(G) := hD_V ▸ z.property
       obtain ⟨x, hx, hnx⟩ := hz
       exact ⟨⟨x, hx⟩, Subtype.ext hnx⟩⟩
  let vEquiv : V(G) ≃ D.V := Equiv.ofBijective vFun hvFun_bij
  have hvEquiv_val : ∀ w : V(G), (vEquiv w).val = ν w.val := fun _ => rfl
  let eEquiv : E(G) ≃ D.E :=
    { toFun := fun _ => ⟨K \ {ν u, ν v}, hD_E ▸ mem_singleton _⟩
      invFun := fun _ => ⟨e₀, hE ▸ mem_singleton e₀⟩
      left_inv := fun e => Subtype.ext (mem_singleton_iff.mp (hE ▸ e.property)).symm
      right_inv := fun a => Subtype.ext (mem_singleton_iff.mp (hD_E ▸ a.property)).symm }
  have hcl_inter : closure (K \ {ν u, ν v}) ∩ D.V = {ν u, ν v} := by
    rw [closure_sdiff_pair hK]
    exact inter_eq_right.mpr D.V_subset_U
  let iso : Iso G D.toGraph :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      isLink_iff := fun {e x y} => by
        change G.IsLink e.val x.val y.val ↔
            D.toGraph.IsLink (K \ {ν u, ν v}) (vEquiv x).val (vEquiv y).val
        rw [hvEquiv_val, hvEquiv_val]
        have he_eq : e.val = e₀ := mem_singleton_iff.mp (hE ▸ e.property)
        rw [he_eq]
        constructor
        · intro hxy_link
          refine ⟨hD_E ▸ mem_singleton _, (vEquiv x).property, (vEquiv y).property, ?_⟩
          rw [hcl_inter]
          rcases hxy_link.eq_and_eq_or_eq_and_eq hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact pair_comm _ _
        · rintro ⟨_, _, _, hc⟩
          rw [hcl_inter] at hc
          have hx_uv : x.val = u ∨ x.val = v := by simpa [hV] using x.property
          have hy_uv : y.val = u ∨ y.val = v := by simpa [hV] using y.property
          rcases hx_uv with hxu | hxv <;> rcases hy_uv with hyu | hyv
          · exfalso
            rw [hxu, hyu, pair_eq_singleton] at hc
            have hνv : ν v ∈ ({ν u} : Set S) := hc ▸ by simp
            exact hν_ne (mem_singleton_iff.mp hνv).symm
          · exact hxu ▸ hyv ▸ hlink
          · exact hxv ▸ hyu ▸ hlink.symm
          · exfalso
            rw [hxv, hyv, pair_eq_singleton] at hc
            have hνu : ν u ∈ ({ν v} : Set S) := hc ▸ by simp
            exact hν_ne (mem_singleton_iff.mp hνu) }
  exact ⟨⟨D, iso⟩, rfl, hvEquiv_val⟩

/-- Construct a `GraphDrawing` for a single loop `e₀` at `u` along an `O`-arc `F` containing `ν
u`. -/
theorem GraphDrawing.of_single_loop {S : Type*} [TopologicalSpace S] [T2Space S] {G : Graph α β}
    {u : α} {e₀ : β} (hV : V(G) = {u}) (hE : E(G) = {e₀}) (hlink : G.IsLink e₀ u u)
    {ν : α → S} {F : Set S} (hF : IsOArc F) (hνu : ν u ∈ F) :
    ∃ Γ : GraphDrawing G S,
      Γ.drawing.U = F ∧
      ∀ w : V(G), (Γ.iso.vertexEquiv w).val = ν w.val := by
  obtain ⟨D, hDU, hDV⟩ := exists_loop_drawing hF hνu
  obtain ⟨p, hp, h0, h2, hper, himg, hr⟩ := exists_oArc_par hF hνu
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hsd : F \ {ν u} = p '' Ioo 0 (2 * Real.pi) := by
    ext y
    constructor
    · rintro ⟨hy, hya⟩
      rw [← himg] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hya ?_, hs.2⟩, rfl⟩
      rw [← h, h0]
      exact mem_singleton (ν u)
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hr ⟨s, rfl⟩, fun h => ?_⟩
      obtain ⟨m, hm⟩ := hper s 0 (h.trans h0.symm)
      rw [zero_add] at hm
      have h₁ : (0 : ℝ) < m := by by_contra hc; push Not at hc; nlinarith [hs.1]
      have h₂ : (m : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith [hs.2]
      have h₃ : (0 : ℤ) < m := by exact_mod_cast h₁
      have h₄ : m < (1 : ℤ) := by exact_mod_cast h₂
      omega
  have hpc : IsPathConnected (F \ {ν u}) := by
    rw [hsd]
    exact ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr hpos)).image hp
  have hD_E : D.E = {F \ {ν u}} := by
    change arcComponentsIn (D.U \ D.V) = _
    rw [hDU, hDV]
    refine Subset.antisymm (fun C ⟨_, hsub, _, hmax⟩ => ?_) ?_
    · rw [mem_singleton_iff]
      exact (hmax _ Subset.rfl hpc hsub).symm
    · rw [singleton_subset_iff]
      exact ⟨hpc.nonempty, Subset.rfl, hpc, fun C hC _ hsub => Subset.antisymm hC hsub⟩
  let vEquiv : V(G) ≃ D.V :=
    { toFun := fun _ => ⟨ν u, hDV ▸ mem_singleton (ν u)⟩
      invFun := fun _ => ⟨u, hV ▸ mem_singleton u⟩
      left_inv := fun w => Subtype.ext (mem_singleton_iff.mp (hV ▸ w.property)).symm
      right_inv := fun z => Subtype.ext (mem_singleton_iff.mp (hDV ▸ z.property)).symm }
  have hvEquiv_val : ∀ w : V(G), (vEquiv w).val = ν w.val := fun w => by
    have hw : w.val = u := mem_singleton_iff.mp (hV ▸ w.property)
    simp [vEquiv, hw]
  let eEquiv : E(G) ≃ D.E :=
    { toFun := fun _ => ⟨F \ {ν u}, hD_E ▸ mem_singleton _⟩
      invFun := fun _ => ⟨e₀, hE ▸ mem_singleton e₀⟩
      left_inv := fun e => Subtype.ext (mem_singleton_iff.mp (hE ▸ e.property)).symm
      right_inv := fun a => Subtype.ext (mem_singleton_iff.mp (hD_E ▸ a.property)).symm }
  have hcl_inter : closure (F \ {ν u}) ∩ D.V = {ν u} := by
    have he_mem : F \ {ν u} ∈ D.E := hD_E ▸ mem_singleton _
    rcases D.edge_cond (F \ {ν u}) he_mem with ⟨a, b, hab, hc, _⟩ | ⟨a, hc, _⟩
    · exfalso
      have ha_in : a ∈ closure (F \ {ν u}) ∩ D.V := hc ▸ by simp
      have hb_in : b ∈ closure (F \ {ν u}) ∩ D.V := hc ▸ by simp
      have ha : a = ν u := mem_singleton_iff.mp (hDV ▸ ha_in.2)
      have hb : b = ν u := mem_singleton_iff.mp (hDV ▸ hb_in.2)
      exact hab (ha.trans hb.symm)
    · have ha_in : a ∈ closure (F \ {ν u}) ∩ D.V := hc ▸ by simp
      have ha : a = ν u := mem_singleton_iff.mp (hDV ▸ ha_in.2)
      exact ha ▸ hc
  let iso : Iso G D.toGraph :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      isLink_iff := fun {e x y} => by
        change G.IsLink e.val x.val y.val ↔
            D.toGraph.IsLink (F \ {ν u}) (vEquiv x).val (vEquiv y).val
        have he_eq : e.val = e₀ := mem_singleton_iff.mp (hE ▸ e.property)
        have hx_eq : x.val = u := mem_singleton_iff.mp (hV ▸ x.property)
        have hy_eq : y.val = u := mem_singleton_iff.mp (hV ▸ y.property)
        rw [hvEquiv_val, hvEquiv_val, he_eq, hx_eq, hy_eq]
        constructor
        · intro _
          refine ⟨hD_E ▸ mem_singleton _, hDV ▸ mem_singleton _, hDV ▸ mem_singleton _, ?_⟩
          rw [pair_eq_singleton]
          exact hcl_inter
        · intro _
          exact hlink }
  exact ⟨⟨D, iso⟩, hDU, hvEquiv_val⟩

/-! ### Module 3: Loop Circles in the Closed Unit Disc and Base Case Drawing -/

/-- A small circle in `ClosedUnitDisc` tangent to `UnitCircle` at `p ∈ sphere 0 1` of radius `ρ`. -/
def loopCircle (p : ℂ) (ρ : ℝ) : Set ℂ :=
  range (fun w : Circle => (1 - (ρ : ℂ)) * p + (ρ : ℂ) * (w : ℂ))

theorem isOArc_loopCircle (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsOArc (loopCircle p ρ) := by
  let g : Circle → ℂ := fun w => (1 - (ρ : ℂ)) * p + (ρ : ℂ) * (w : ℂ)
  have hg_cont : Continuous g := by fun_prop
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ heq
    have hmul : (ρ : ℂ) * (w₁ : ℂ) = (ρ : ℂ) * (w₂ : ℂ) := add_left_cancel heq
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    exact Subtype.ext (mul_left_cancel₀ hρ_ne hmul)
  have hemb := hg_cont.isClosedEmbedding hg_inj
  exact ⟨hemb.isEmbedding.toHomeomorph⟩

theorem mem_loopCircle_self {p : ℂ} (hp : p ∈ Metric.sphere (0 : ℂ) 1) (ρ : ℝ) :
    p ∈ loopCircle p ρ := by
  refine ⟨⟨p, hp⟩, ?_⟩
  change (1 - (ρ : ℂ)) * p + (ρ : ℂ) * p = p
  ring

private theorem normSq_loopCircle_pt (p w : ℂ) (ρ : ℝ) :
    Complex.normSq ((1 - (ρ : ℂ)) * p + (ρ : ℂ) * w) =
      (1 - ρ) * Complex.normSq p + ρ * Complex.normSq w -
        ρ * (1 - ρ) * Complex.normSq (w - p) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem loopCircle_implicit_eq (p w : ℂ) (ρ : ℝ) :
    let z := (1 - (ρ : ℂ)) * p + (ρ : ℂ) * w
    Complex.normSq (z - p) + 2 * ρ * ((z.re - p.re) * p.re + (z.im - p.im) * p.im) =
      ρ ^ 2 * (Complex.normSq w - Complex.normSq p) := by
  intro z
  change Complex.normSq (((1 - (ρ : ℂ)) * p + (ρ : ℂ) * w) - p) +
    2 * ρ * ((((1 - (ρ : ℂ)) * p + (ρ : ℂ) * w).re - p.re) * p.re +
      (((1 - (ρ : ℂ)) * p + (ρ : ℂ) * w).im - p.im) * p.im) =
    ρ ^ 2 * (Complex.normSq w - Complex.normSq p)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

theorem loopCircle_subset_closedBall {p : ℂ} (hp : p ∈ Metric.sphere (0 : ℂ) 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    loopCircle p ρ ⊆ Metric.closedBall (0 : ℂ) 1 := by
  rintro z ⟨w, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hp_norm : ‖p‖ = 1 := by simpa using hp
  have hw_norm : ‖(w : ℂ)‖ = 1 := by simp
  calc
    ‖(1 - (ρ : ℂ)) * p + (ρ : ℂ) * (w : ℂ)‖
      ≤ ‖(1 - (ρ : ℂ)) * p‖ + ‖(ρ : ℂ) * (w : ℂ)‖ := norm_add_le _ _
    _ = ‖(1 - (ρ : ℂ))‖ * ‖p‖ + ‖(ρ : ℂ)‖ * ‖(w : ℂ)‖ := by rw [norm_mul, norm_mul]
    _ = |1 - ρ| * 1 + |ρ| * 1 := by
      rw [hp_norm, hw_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - ρ) + ρ := by
      rw [abs_of_pos (by linarith), abs_of_pos hρ0, mul_one, mul_one]
    _ = 1 := by ring

theorem loopCircle_inter_sphere {p : ℂ} (hp : p ∈ Metric.sphere (0 : ℂ) 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    loopCircle p ρ ∩ Metric.sphere (0 : ℂ) 1 = {p} := by
  refine Subset.antisymm (fun z ⟨⟨w, hw⟩, hz_sph⟩ => ?_) (singleton_subset_iff.mpr
    ⟨mem_loopCircle_self hp ρ, hp⟩)
  rw [mem_singleton_iff]
  change (1 - (ρ : ℂ)) * p + (ρ : ℂ) * (w : ℂ) = z at hw
  have hp_sq : Complex.normSq p = 1 := by
    have hp1 : ‖p‖ = 1 := by simpa using hp
    rw [Complex.normSq_eq_norm_sq, hp1, one_pow]
  have hw_sq : Complex.normSq (w : ℂ) = 1 := by
    have hw1 : ‖(w : ℂ)‖ = 1 := by simp
    rw [Complex.normSq_eq_norm_sq, hw1, one_pow]
  have hz_sq : Complex.normSq z = 1 := by
    have hz1 : ‖z‖ = 1 := by simpa using hz_sph
    rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
  have hId := normSq_loopCircle_pt p (w : ℂ) ρ
  rw [hw, hp_sq, hw_sq, hz_sq] at hId
  have hsub_zero : Complex.normSq ((w : ℂ) - p) = 0 := by
    have hpos : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
    nlinarith
  have hwp : (w : ℂ) = p := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hsub_zero)
  rw [← hw, hwp]
  ring

theorem loopCircle_inter_loopCircle_same {p : ℂ} (hp : p ∈ Metric.sphere (0 : ℂ) 1)
    {ρ₁ ρ₂ : ℝ} (hne : ρ₁ ≠ ρ₂) :
    loopCircle p ρ₁ ∩ loopCircle p ρ₂ = {p} := by
  refine Subset.antisymm (fun z ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ => ?_) (singleton_subset_iff.mpr
    ⟨mem_loopCircle_self hp ρ₁, mem_loopCircle_self hp ρ₂⟩)
  rw [mem_singleton_iff]
  change (1 - (ρ₁ : ℂ)) * p + (ρ₁ : ℂ) * (w₁ : ℂ) = z at hw₁
  change (1 - (ρ₂ : ℂ)) * p + (ρ₂ : ℂ) * (w₂ : ℂ) = z at hw₂
  have hp_sq : Complex.normSq p = 1 := by
    have hp1 : ‖p‖ = 1 := by simpa using hp
    rw [Complex.normSq_eq_norm_sq, hp1, one_pow]
  have hw₁_sq : Complex.normSq (w₁ : ℂ) = 1 := by
    have hw1 : ‖(w₁ : ℂ)‖ = 1 := by simp
    rw [Complex.normSq_eq_norm_sq, hw1, one_pow]
  have hw₂_sq : Complex.normSq (w₂ : ℂ) = 1 := by
    have hw2 : ‖(w₂ : ℂ)‖ = 1 := by simp
    rw [Complex.normSq_eq_norm_sq, hw2, one_pow]
  have h1 := loopCircle_implicit_eq p (w₁ : ℂ) ρ₁
  dsimp only at h1
  rw [hw₁, hw₁_sq, hp_sq, sub_self, mul_zero] at h1
  have h2 := loopCircle_implicit_eq p (w₂ : ℂ) ρ₂
  dsimp only at h2
  rw [hw₂, hw₂_sq, hp_sq, sub_self, mul_zero] at h2
  have hdot : (z.re - p.re) * p.re + (z.im - p.im) * p.im = 0 := by
    have hdiff : 2 * (ρ₁ - ρ₂) * ((z.re - p.re) * p.re + (z.im - p.im) * p.im) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with hρ | hd
    · exfalso; apply hne; linarith
    · exact hd
  have hnorm_zero : Complex.normSq (z - p) = 0 := by
    rw [hdot, mul_zero, add_zero] at h1
    exact h1
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hnorm_zero)

theorem norm_sub_le_two_mul_of_mem_loopCircle {p z : ℂ} (hp : p ∈ Metric.sphere (0 : ℂ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hz : z ∈ loopCircle p ρ) :
    ‖z - p‖ ≤ 2 * ρ := by
  rcases hz with ⟨w, rfl⟩
  have hsub : (1 - (ρ : ℂ)) * p + (ρ : ℂ) * (w : ℂ) - p = (ρ : ℂ) * ((w : ℂ) - p) := by ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hp_norm : ‖p‖ = 1 := by simpa using hp
  have hw_norm : ‖(w : ℂ)‖ = 1 := by simp
  have hle : ‖(w : ℂ) - p‖ ≤ 2 := by
    calc ‖(w : ℂ) - p‖ ≤ ‖(w : ℂ)‖ + ‖p‖ := norm_sub_le _ _
      _ = 2 := by rw [hw_norm, hp_norm]; norm_num
  nlinarith

theorem loopCircle_disjoint_of_dist {p q : ℂ}
    (hp : p ∈ Metric.sphere (0 : ℂ) 1) (hq : q ∈ Metric.sphere (0 : ℂ) 1)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hdist : 2 * ρ₁ + 2 * ρ₂ < ‖p - q‖) :
    loopCircle p ρ₁ ∩ loopCircle q ρ₂ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz₁, hz₂⟩ => ?_
  have h1 := norm_sub_le_two_mul_of_mem_loopCircle hp hρ₁ hz₁
  have h2 := norm_sub_le_two_mul_of_mem_loopCircle hq hρ₂ hz₂
  have htri : ‖p - q‖ ≤ ‖z - p‖ + ‖z - q‖ := by
    calc ‖p - q‖ = ‖(p - z) + (z - q)‖ := by congr 1; ring
      _ ≤ ‖p - z‖ + ‖z - q‖ := norm_add_le _ _
      _ = ‖z - p‖ + ‖z - q‖ := by rw [norm_sub_rev]
  linarith

/-- For any finite set of vertices mapped injectively into `ℂ`, there exists `0 < δ < 1 / 4`
such that distinct vertices are at distance strictly greater than `4 * δ`. -/
theorem exists_pos_delta_lt_dist {V : Set α} (hV : V.Finite) {ν : α → ℂ} (hν : InjOn ν V) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 4 * δ < ‖ν u - ν v‖ := by
  have hP_fin : {p : α × α | p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2}.Finite :=
    (hV.prod hV).subset (fun _ hp => ⟨hp.1, hp.2.1⟩)
  suffices ∀ P : Set (α × α), P.Finite → (∀ p ∈ P, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2) →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ p ∈ P, 4 * δ < ‖ν p.1 - ν p.2‖ by
    obtain ⟨δ, hδ0, hδ1, hδ⟩ := this _ hP_fin (fun _ hp => hp)
    exact ⟨δ, hδ0, hδ1, fun u hu v hv huv => hδ (u, v) ⟨hu, hv, huv⟩⟩
  intro P hP
  refine Set.Finite.induction_on P hP ?_ ?_
  · intro _
    exact ⟨1 / 8, by norm_num, by norm_num, fun _ hp => False.elim hp⟩
  · intro a s _ _ ih hsub
    obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hδ₀⟩ := ih (fun p hp => hsub p (mem_insert_of_mem a hp))
    have ha_mem := hsub a (mem_insert a s)
    have hne : ν a.1 ≠ ν a.2 := fun heq => ha_mem.2.2 (hν ha_mem.1 ha_mem.2.1 heq)
    have hnorm_pos : 0 < ‖ν a.1 - ν a.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let δ := min δ₀ (‖ν a.1 - ν a.2‖ / 8)
    refine ⟨δ, lt_min hδ₀_pos (by linarith), lt_of_le_of_lt (min_le_left _ _) hδ₀_lt, ?_⟩
    intro p hp
    rcases mem_insert_iff.mp hp with rfl | hps
    · have : δ ≤ ‖ν p.1 - ν p.2‖ / 8 := min_le_right _ _
      linarith
    · have : δ ≤ δ₀ := min_le_left _ _
      linarith [hδ₀ p hps]

theorem GraphDrawing.of_eq {S : Type*} [TopologicalSpace S] {G₁ G₂ : Graph α β}
    (h : G₁ = G₂) (Γ : GraphDrawing G₁ S) {ν : α → S}
    (hν : ∀ v : V(G₁), (Γ.iso.vertexEquiv v).val = ν v.val) :
    ∃ Γ' : GraphDrawing G₂ S,
      Γ'.drawing = Γ.drawing ∧
      ∀ v : V(G₂), (Γ'.iso.vertexEquiv v).val = ν v.val := by
  subst h
  exact ⟨Γ, rfl, hν⟩

/-- Base case drawing construction: if `G` is a finite graph whose edges are all loops and `ν`
injectively maps `V(G)` into `sphere (0 : ℂ) 1`, then `G` admits a drawing in `closedBall (0 : ℂ) 1`
intersecting `sphere (0 : ℂ) 1` exactly at `ν '' V(G)`. -/
theorem exists_drawing_of_loops_only {G : Graph α β}
    (hV_fin : V(G).Finite) (hE_fin : E(G).Finite)
    (hloops : ∀ e x y, G.IsLink e x y → x = y)
    {ν : α → ℂ} (hν_inj : InjOn ν V(G)) (hν_sph : ∀ v ∈ V(G), ν v ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ Γ : GraphDrawing G ℂ,
      Γ.drawing.U ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      Γ.drawing.U ∩ Metric.sphere (0 : ℂ) 1 = ν '' V(G) ∧
      ∀ v : V(G), (Γ.iso.vertexEquiv v).val = ν v.val := by
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_dist⟩ := exists_pos_delta_lt_dist hV_fin hν_inj
  let ρ : ℕ → ℝ := fun k => δ / ((k : ℝ) + 2)
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k => div_pos hδ_pos (by positivity)
  have hρ_lt_delta : ∀ k : ℕ, ρ k < δ := fun k => by
    dsimp [ρ]
    exact div_lt_self hδ_pos (by linarith : (1 : ℝ) < (k : ℝ) + 2)
  have hρ_lt_one : ∀ k : ℕ, ρ k < 1 := fun k => by linarith [hρ_lt_delta k]
  have hρ_inj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ρ k₁ ≠ ρ k₂ := fun k₁ k₂ hne heq => by
    dsimp [ρ] at heq
    have h1 : (0 : ℝ) < (k₁ : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < (k₂ : ℝ) + 2 := by positivity
    have hmul : δ * ((k₂ : ℝ) + 2) = δ * ((k₁ : ℝ) + 2) := (div_eq_div_iff h1.ne' h2.ne').mp heq
    have hcast : (k₂ : ℝ) = (k₁ : ℝ) := by nlinarith
    exact hne (Nat.cast_injective hcast.symm)
  suffices ∀ (n : ℕ) (F : Set β), F ⊆ E(G) → F.ncard = n →
      ∃ Γ : GraphDrawing (G.restrict F) ℂ,
        ν '' V(G) ⊆ Γ.drawing.U ∧
        Γ.drawing.U ⊆ ν '' V(G) ∪ {z : ℂ | ∃ k < n, ∃ u ∈ V(G), z ∈ loopCircle (ν u) (ρ k)} ∧
        ∀ v : V(G.restrict F), (Γ.iso.vertexEquiv v).val = ν v.val by
    obtain ⟨Γ₀, hU_sub₁, hU_sub₂, hν₀⟩ := this E(G).ncard E(G) Subset.rfl rfl
    have hG_eq : G.restrict E(G) = G := by
      refine le_antisymm restrict_le ⟨by simp, fun {e x y} hl => ?_⟩
      refine (restrict_le.isLink_iff ?_).mpr hl
      rw [edgeSet_restrict, inter_self]
      exact hl.edge_mem
    obtain ⟨Γ, hD_eq, hν⟩ := GraphDrawing.of_eq hG_eq Γ₀ hν₀
    refine ⟨Γ, ?_, ?_, hν⟩
    · rw [hD_eq]
      refine Subset.trans hU_sub₂ ?_
      refine union_subset ?_ ?_
      · rintro z ⟨v, hv, rfl⟩
        exact Metric.sphere_subset_closedBall (hν_sph v hv)
      · rintro z ⟨k, _, u, hu, hzk⟩
        exact loopCircle_subset_closedBall (hν_sph u hu) (hρ_pos k) (hρ_lt_one k) hzk
    · rw [hD_eq]
      refine Subset.antisymm ?_ ?_
      · rintro z ⟨hzU, hzS⟩
        rcases hU_sub₂ hzU with hzV | ⟨k, _, u, hu, hzk⟩
        · exact hzV
        · have hzu : z = ν u := mem_singleton_iff.mp
            ((loopCircle_inter_sphere (hν_sph u hu) (hρ_pos k) (hρ_lt_one k)) ▸ ⟨hzk, hzS⟩)
          exact ⟨u, hu, hzu.symm⟩
      · rintro z ⟨v, hv, rfl⟩
        exact ⟨hU_sub₁ ⟨v, hv, rfl⟩, hν_sph v hv⟩
  intro n
  induction n with
  | zero =>
    intro F hF hn
    have hF_fin : F.Finite := hE_fin.subset hF
    have hF_empty : F = ∅ := (ncard_eq_zero hF_fin).mp hn
    have hE_empty : E(G.restrict F) = ∅ := by simp [edgeSet_restrict, hF_empty]
    have hV_eq : V(G.restrict F) = V(G) := vertexSet_restrict G F
    obtain ⟨Γ, hU, hν⟩ := GraphDrawing.of_edgeless
      (hV_eq ▸ hV_fin) hE_empty (hV_eq ▸ hν_inj)
    refine ⟨Γ, ?_, ?_, hν⟩
    · rw [hU, hV_eq]
    · rw [hU, hV_eq]
      exact subset_union_left
  | succ n ih =>
    intro F hF hn
    have hF_fin : F.Finite := hE_fin.subset hF
    have hF_ne : F.Nonempty := (ncard_pos hF_fin).mp (by omega)
    obtain ⟨e₀, he₀F⟩ := hF_ne
    let F' := F \ {e₀}
    have hF'_sub : F' ⊆ E(G) := Subset.trans sdiff_subset hF
    have hF'_card : F'.ncard = n := by
      change (F \ {e₀}).ncard = n
      rw [ncard_sdiff_singleton_of_mem he₀F, hn]
      omega
    obtain ⟨Γ₁, hU₁_sub₁, hU₁_sub₂, hν₁⟩ := ih F' hF'_sub hF'_card
    have he₀E : e₀ ∈ E(G) := hF he₀F
    obtain ⟨u, v, hlink⟩ := exists_isLink_of_mem_edgeSet he₀E
    have huv : u = v := hloops e₀ u v hlink
    subst huv
    have huV : u ∈ V(G) := hlink.left_mem
    let H₂ : Graph α β := (G.induce {u}).restrict {e₀}
    have hV₂ : V(H₂) = {u} := by simp [H₂]
    have hE₂ : E(H₂) = {e₀} := by
      ext e
      simp only [H₂, edgeSet_restrict, mem_inter_iff, mem_singleton_iff, edgeSet_induce,
        mem_ofPred_eq]
      refine ⟨fun h => h.2, fun h => ?_⟩
      subst h
      exact ⟨⟨u, u, hlink, rfl, rfl⟩, rfl⟩
    have hH₂_le_F : H₂ ≤ G.restrict F :=
      ⟨by simp [H₂, huV], fun {_ _ _} hl => ⟨hl.1 ▸ he₀F, hl.2.1⟩⟩
    have hlink₂ : H₂.IsLink e₀ u u := ⟨rfl, hlink, rfl, rfl⟩
    let K := loopCircle (ν u) (ρ n)
    have hK_oArc : IsOArc K := isOArc_loopCircle (ν u) (hρ_pos n)
    have hu_in_K : ν u ∈ K := mem_loopCircle_self (hν_sph u huV) (ρ n)
    obtain ⟨Γ₂, hU₂, hν₂⟩ := GraphDrawing.of_single_loop hV₂ hE₂ hlink₂ hK_oArc hu_in_K
    have hG₁_le : G.restrict F' ≤ G.restrict F :=
      ⟨by simp, fun {_ _ _} hl => ⟨sdiff_subset hl.1, hl.2⟩⟩
    have hV_union : V(G.restrict F') ∪ V(H₂) = V(G.restrict F) := by
      rw [hV₂, vertexSet_restrict, vertexSet_restrict, union_eq_self_of_subset_right]
      exact singleton_subset_iff.mpr huV
    have hE_union : E(G.restrict F') ∪ E(H₂) = E(G.restrict F) := by
      rw [hE₂, edgeSet_restrict, edgeSet_restrict]
      ext e
      simp only [mem_union, mem_inter_iff, mem_sdiff, mem_singleton_iff, F']
      constructor
      · rintro (⟨heG, heF, _⟩ | rfl)
        · exact ⟨heG, heF⟩
        · exact ⟨he₀E, he₀F⟩
      · rintro ⟨heG, heF⟩
        by_cases he : e = e₀
        · exact Or.inr he
        · exact Or.inl ⟨heG, heF, he⟩
    have hE_disj : Disjoint E(G.restrict F') E(H₂) := by
      rw [hE₂, edgeSet_restrict, disjoint_singleton_right]
      simp [F']
    have hU_inter : Γ₁.drawing.U ∩ Γ₂.drawing.U ⊆ ν '' (V(G.restrict F') ∩ V(H₂)) := by
      have hV_inter : V(G.restrict F') ∩ V(H₂) = {u} := by
        rw [hV₂, vertexSet_restrict, inter_eq_right]
        exact singleton_subset_iff.mpr huV
      rw [hV_inter, image_singleton, hU₂]
      rintro z ⟨hz₁, hz₂⟩
      rcases hU₁_sub₂ hz₁ with ⟨v, hv, rfl⟩ | ⟨k, hk_lt, v, hv, hzk⟩
      · have h_sph : ν v ∈ K ∩ Metric.sphere (0 : ℂ) 1 := ⟨hz₂, hν_sph v hv⟩
        rwa [loopCircle_inter_sphere (hν_sph u huV) (hρ_pos n) (hρ_lt_one n)] at h_sph
      · by_cases hvu : v = u
        · subst hvu
          have h_inter : z ∈ loopCircle (ν v) (ρ k) ∩ K := ⟨hzk, hz₂⟩
          rwa [loopCircle_inter_loopCircle_same (hν_sph v hv) (hρ_inj k n (Nat.ne_of_lt hk_lt))]
            at h_inter
        · exfalso
          have hdist : 2 * ρ k + 2 * ρ n < ‖ν v - ν u‖ := by
            have h1 := hρ_lt_delta k
            have h2 := hρ_lt_delta n
            have h3 := hδ_dist v hv u huV hvu
            linarith
          have h_empty := loopCircle_disjoint_of_dist (hν_sph v hv) (hν_sph u huV)
            (hρ_pos k) (hρ_pos n) hdist
          have h_mem : z ∈ loopCircle (ν v) (ρ k) ∩ K := ⟨hzk, hz₂⟩
          rw [h_empty] at h_mem
          exact h_mem
    obtain ⟨Γ, hU_eq, hν_eq⟩ := GraphDrawing.glue hG₁_le hH₂_le_F hV_union hE_union hE_disj
      (by rwa [vertexSet_restrict]) Γ₁ Γ₂ hν₁ hν₂ hU_inter
    refine ⟨Γ, ?_, ?_, hν_eq⟩
    · rw [hU_eq]
      exact Subset.trans hU₁_sub₁ subset_union_left
    · rw [hU_eq, hU₂]
      refine union_subset ?_ ?_
      · refine Subset.trans hU₁_sub₂ (union_subset subset_union_left ?_)
        rintro z ⟨k, hk, v, hv, hzk⟩
        exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, v, hv, hzk⟩
      · intro z hzK
        exact Or.inr ⟨n, Nat.lt_succ_self n, u, huV, hzK⟩

/-! ### Module 4: Half-Disc Maps, Lens Arcs, and Angular Boundary Alignment -/

noncomputable section

/-- The `k`-th subdivision point `-1 + 2 * k / (m - 1)` on `[-1, 1]`. -/
def pathX (m k : ℕ) : ℝ :=
  -1 + 2 * (k : ℝ) / ((m : ℝ) - 1)

theorem pathX_zero (m : ℕ) : pathX m 0 = -1 := by
  simp [pathX]

theorem pathX_pred {m : ℕ} (hm : 2 ≤ m) : pathX m (m - 1) = 1 := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  dsimp [pathX]
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, mul_div_cancel_right₀ _ hm1.ne']
  ring

theorem pathX_strictMono {m : ℕ} (hm : 2 ≤ m) {j k : ℕ} (hjk : j < k) :
    pathX m j < pathX m k := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  dsimp [pathX]
  have : 2 * (j : ℝ) / ((m : ℝ) - 1) < 2 * (k : ℝ) / ((m : ℝ) - 1) :=
    div_lt_div_of_pos_right (by linarith) hm1
  linarith

theorem pathX_mem_Icc {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : k < m) :
    pathX m k ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← pathX_zero m]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact le_rfl
    · exact (pathX_strictMono hm hpos).le
  · rw [← pathX_pred hm]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
    · exact (pathX_strictMono hm hlt).le
    · exact le_rfl

/-- Polynomial vanishing on `[-1, 1]` precisely at `{pathX m 0, ..., pathX m (m - 1)}`
and bounded in `[0, 1]` on `[-1, 1]`. -/
def pathPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.range m, ((x - pathX m k) / 2) ^ 2

theorem continuous_pathPoly (m : ℕ) : Continuous (pathPoly m) := by
  unfold pathPoly
  fun_prop

theorem pathPoly_nonneg (m : ℕ) (x : ℝ) : 0 ≤ pathPoly m x :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem pathPoly_le_one {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    pathPoly m x ≤ 1 := by
  have h_fac : ∀ k ∈ Finset.range m, ((x - pathX m k) / 2) ^ 2 ≤ 1 := fun k hk => by
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hxk := pathX_mem_Icc hm hk_lt
    have h1 : -1 ≤ (x - pathX m k) / 2 := by linarith [hx.1, hxk.2]
    have h2 : (x - pathX m k) / 2 ≤ 1 := by linarith [hx.2, hxk.1]
    nlinarith
  suffices ∀ s : Finset ℕ, (∀ k ∈ s, ((x - pathX m k) / 2) ^ 2 ≤ 1) →
      ∏ k ∈ s, ((x - pathX m k) / 2) ^ 2 ≤ 1 from this (Finset.range m) h_fac
  intro s
  refine Finset.induction_on s (by simp) fun a s ha ih hs => ?_
  rw [Finset.prod_insert ha]
  have ha1 : ((x - pathX m a) / 2) ^ 2 ≤ 1 := hs a (Finset.mem_insert_self a s)
  have ha0 : 0 ≤ ((x - pathX m a) / 2) ^ 2 := sq_nonneg _
  have hs1 : ∏ k ∈ s, ((x - pathX m k) / 2) ^ 2 ≤ 1 :=
    ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
  have hs0 : 0 ≤ ∏ k ∈ s, ((x - pathX m k) / 2) ^ 2 :=
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  nlinarith

theorem pathPoly_eq_zero_iff (m : ℕ) (x : ℝ) :
    pathPoly m x = 0 ↔ ∃ k < m, x = pathX m k := by
  simp only [pathPoly, Finset.prod_eq_zero_iff, Finset.mem_range, sq_eq_zero_iff,
    div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, sub_eq_zero]

theorem pathPoly_mul_sqrt_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    pathPoly m x * Real.sqrt (1 - x ^ 2) = 0 ↔ ∃ k < m, x = pathX m k := by
  rw [mul_eq_zero, pathPoly_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | hsqrt
  · exact h
  · have hnonneg : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : 1 - x ^ 2 = 0 := (Real.sqrt_eq_zero hnonneg).mp hsqrt
    have hx_eq : x = -1 ∨ x = 1 := by
      have : (x + 1) * (x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h2 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hx_eq with rfl | rfl
    · exact ⟨0, by omega, (pathX_zero m).symm⟩
    · exact ⟨m - 1, by omega, (pathX_pred hm).symm⟩

/-- Upper pinched half-disc map `F⁺`. -/
def upperDiscMap (m : ℕ) (z : ℂ) : ℂ :=
  (z.re : ℂ) +
    (((z.im + Real.sqrt (1 - z.re ^ 2)) / 2 +
      pathPoly m z.re * (Real.sqrt (1 - z.re ^ 2) - z.im) / 4 : ℝ) : ℂ) * Complex.I

/-- Lower pinched half-disc map `F⁻`. -/
def lowerDiscMap (m : ℕ) (z : ℂ) : ℂ :=
  (z.re : ℂ) +
    (((z.im - Real.sqrt (1 - z.re ^ 2)) / 2 -
      pathPoly m z.re * (Real.sqrt (1 - z.re ^ 2) + z.im) / 4 : ℝ) : ℂ) * Complex.I

@[simp]
theorem upperDiscMap_re (m : ℕ) (z : ℂ) : (upperDiscMap m z).re = z.re := by
  simp [upperDiscMap]

@[simp]
theorem upperDiscMap_im (m : ℕ) (z : ℂ) :
    (upperDiscMap m z).im =
      (z.im + Real.sqrt (1 - z.re ^ 2)) / 2 +
        pathPoly m z.re * (Real.sqrt (1 - z.re ^ 2) - z.im) / 4 := by
  simp [upperDiscMap]

@[simp]
theorem lowerDiscMap_re (m : ℕ) (z : ℂ) : (lowerDiscMap m z).re = z.re := by
  simp [lowerDiscMap]

@[simp]
theorem lowerDiscMap_im (m : ℕ) (z : ℂ) :
    (lowerDiscMap m z).im =
      (z.im - Real.sqrt (1 - z.re ^ 2)) / 2 -
        pathPoly m z.re * (Real.sqrt (1 - z.re ^ 2) + z.im) / 4 := by
  simp [lowerDiscMap]

theorem continuous_upperDiscMap (m : ℕ) : Continuous (upperDiscMap m) := by
  have h1 : Continuous (pathPoly m) := continuous_pathPoly m
  unfold upperDiscMap
  fun_prop

theorem continuous_lowerDiscMap (m : ℕ) : Continuous (lowerDiscMap m) := by
  have h1 : Continuous (pathPoly m) := continuous_pathPoly m
  unfold lowerDiscMap
  fun_prop

theorem mem_closedBall_unit_iff {z : ℂ} :
    z ∈ Metric.closedBall (0 : ℂ) 1 ↔
      z.re ∈ Icc (-1 : ℝ) 1 ∧
        -Real.sqrt (1 - z.re ^ 2) ≤ z.im ∧ z.im ≤ Real.sqrt (1 - z.re ^ 2) := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg z),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  constructor
  · intro h
    have hre : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    have him : z.im ^ 2 ≤ 1 - z.re ^ 2 := by linarith
    have hx : z.re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have hsqrt : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt him
    exact ⟨hx, (abs_le.mp hsqrt).1, (abs_le.mp hsqrt).2⟩
  · rintro ⟨hx, h1, h2⟩
    have hnonneg : 0 ≤ 1 - z.re ^ 2 := by nlinarith [hx.1, hx.2]
    have habs : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) := abs_le.mpr ⟨h1, h2⟩
    have hsq : z.im ^ 2 ≤ 1 - z.re ^ 2 := by
      calc z.im ^ 2 = |z.im| ^ 2 := (sq_abs z.im).symm
        _ ≤ (Real.sqrt (1 - z.re ^ 2)) ^ 2 := sq_le_sq.mpr
            (by rwa [abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
        _ = 1 - z.re ^ 2 := Real.sq_sqrt hnonneg
    linarith

theorem mem_sphere_unit_iff {z : ℂ} :
    z ∈ Metric.sphere (0 : ℂ) 1 ↔
      z.re ∈ Icc (-1 : ℝ) 1 ∧
        (z.im = Real.sqrt (1 - z.re ^ 2) ∨ z.im = -Real.sqrt (1 - z.re ^ 2)) := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hnorm_iff : ‖z‖ = 1 ↔ Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact ⟨fun h => by rw [h, one_pow], fun h => by nlinarith [norm_nonneg z]⟩
  rw [hnorm_iff, Complex.normSq_apply]
  constructor
  · intro h
    have hre : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    have hx : z.re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have hnonneg : 0 ≤ 1 - z.re ^ 2 := by nlinarith
    have him : z.im ^ 2 = (Real.sqrt (1 - z.re ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hnonneg]
      linarith
    exact ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp him⟩
  · rintro ⟨hx, him | him⟩
    · have hnonneg : 0 ≤ 1 - z.re ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq : z.im ^ 2 = 1 - z.re ^ 2 := by rw [him, Real.sq_sqrt hnonneg]
      linarith
    · have hnonneg : 0 ≤ 1 - z.re ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq : z.im ^ 2 = 1 - z.re ^ 2 := by rw [him, neg_sq, Real.sq_sqrt hnonneg]
      linarith

theorem injOn_upperDiscMap {m : ℕ} (hm : 2 ≤ m) :
    InjOn (upperDiscMap m) (Metric.closedBall (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ _ heq
  have hre : z₁.re = z₂.re := by simpa using congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [upperDiscMap_im, hre] at him
  have hx₂ : z₂.re ∈ Icc (-1 : ℝ) 1 := hre ▸ (mem_closedBall_unit_iff.mp hz₁).1
  have hb1 : pathPoly m z₂.re ≤ 1 := pathPoly_le_one hm hx₂
  have him_eq : z₁.im = z₂.im := by nlinarith
  exact Complex.ext hre him_eq

theorem injOn_lowerDiscMap {m : ℕ} (hm : 2 ≤ m) :
    InjOn (lowerDiscMap m) (Metric.closedBall (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ _ heq
  have hre : z₁.re = z₂.re := by simpa using congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [lowerDiscMap_im, hre] at him
  have hx₂ : z₂.re ∈ Icc (-1 : ℝ) 1 := hre ▸ (mem_closedBall_unit_iff.mp hz₁).1
  have hb1 : pathPoly m z₂.re ≤ 1 := pathPoly_le_one hm hx₂
  have him_eq : z₁.im = z₂.im := by nlinarith
  exact Complex.ext hre him_eq

theorem upperDiscMap_im_ge {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    pathPoly m z.re * Real.sqrt (1 - z.re ^ 2) / 2 ≤ (upperDiscMap m z).im := by
  obtain ⟨hx, h1, _⟩ := mem_closedBall_unit_iff.mp hz
  have hb1 : pathPoly m z.re ≤ 1 := pathPoly_le_one hm hx
  rw [upperDiscMap_im]
  nlinarith

theorem upperDiscMap_im_le {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (upperDiscMap m z).im ≤ Real.sqrt (1 - z.re ^ 2) := by
  obtain ⟨hx, _, h2⟩ := mem_closedBall_unit_iff.mp hz
  have hb1 : pathPoly m z.re ≤ 1 := pathPoly_le_one hm hx
  rw [upperDiscMap_im]
  nlinarith

theorem upperDiscMap_im_nonneg {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 ≤ (upperDiscMap m z).im := by
  have hge := upperDiscMap_im_ge hm hz
  have hb0 : 0 ≤ pathPoly m z.re := pathPoly_nonneg m z.re
  have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
  nlinarith

theorem upperDiscMap_mem_closedBall {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    upperDiscMap m z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_unit_iff, upperDiscMap_re]
  refine ⟨(mem_closedBall_unit_iff.mp hz).1, ?_, upperDiscMap_im_le hm hz⟩
  have h0 := upperDiscMap_im_nonneg hm hz
  have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
  linarith

theorem upperDiscMap_eq_self_of_mem_sphere {m : ℕ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) (him : 0 ≤ z.im) :
    upperDiscMap m z = z := by
  obtain ⟨_, h_eq | h_eq⟩ := mem_sphere_unit_iff.mp hz
  · apply Complex.ext (upperDiscMap_re m z)
    rw [upperDiscMap_im, h_eq]
    ring
  · have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
    have h_zero : z.im = 0 := by linarith
    have hs_zero : Real.sqrt (1 - z.re ^ 2) = 0 := by linarith
    apply Complex.ext (upperDiscMap_re m z)
    rw [upperDiscMap_im, h_zero, hs_zero]
    ring

theorem upperDiscMap_mem_sphere_iff {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    upperDiscMap m z ∈ Metric.sphere (0 : ℂ) 1 ↔
      z ∈ Metric.sphere (0 : ℂ) 1 ∧ 0 ≤ z.im := by
  constructor
  · intro h_sph
    obtain ⟨hx, h1, h2⟩ := mem_closedBall_unit_iff.mp hz
    have hb1 : pathPoly m z.re ≤ 1 := pathPoly_le_one hm hx
    have h_im_nonneg : 0 ≤ (upperDiscMap m z).im := upperDiscMap_im_nonneg hm hz
    obtain ⟨_, h_up | h_low⟩ := mem_sphere_unit_iff.mp h_sph
    · rw [upperDiscMap_re, upperDiscMap_im] at h_up
      have him_eq : z.im = Real.sqrt (1 - z.re ^ 2) := by nlinarith
      exact ⟨mem_sphere_unit_iff.mpr ⟨hx, Or.inl him_eq⟩,
        him_eq.symm ▸ Real.sqrt_nonneg _⟩
    · rw [upperDiscMap_re] at h_low
      have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
      have hs_zero : Real.sqrt (1 - z.re ^ 2) = 0 := by linarith
      have him_eq : z.im = Real.sqrt (1 - z.re ^ 2) := by linarith
      exact ⟨mem_sphere_unit_iff.mpr ⟨hx, Or.inl him_eq⟩, by linarith⟩
  · rintro ⟨h_sph, him⟩
    rwa [upperDiscMap_eq_self_of_mem_sphere h_sph him]

theorem upperDiscMap_pathX (m : ℕ) {k : ℕ} (hk : k < m) :
    upperDiscMap m ((pathX m k : ℂ) - (Real.sqrt (1 - (pathX m k) ^ 2) : ℂ) * Complex.I) =
      (pathX m k : ℂ) := by
  have hb : pathPoly m (pathX m k) = 0 :=
    (pathPoly_eq_zero_iff m (pathX m k)).mpr ⟨k, hk, rfl⟩
  apply Complex.ext
  · simp [upperDiscMap]
  · simp [upperDiscMap, hb]

theorem lowerDiscMap_im_le {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (lowerDiscMap m z).im ≤ -(pathPoly m z.re * Real.sqrt (1 - z.re ^ 2) / 2) := by
  obtain ⟨hx, _, h2⟩ := mem_closedBall_unit_iff.mp hz
  have hb1 : pathPoly m z.re ≤ 1 := pathPoly_le_one hm hx
  rw [lowerDiscMap_im]
  nlinarith

theorem lowerDiscMap_im_ge {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    -Real.sqrt (1 - z.re ^ 2) ≤ (lowerDiscMap m z).im := by
  obtain ⟨hx, h1, _⟩ := mem_closedBall_unit_iff.mp hz
  have hb1 : pathPoly m z.re ≤ 1 := pathPoly_le_one hm hx
  rw [lowerDiscMap_im]
  nlinarith

theorem lowerDiscMap_im_nonpos {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (lowerDiscMap m z).im ≤ 0 := by
  have hle := lowerDiscMap_im_le hm hz
  have hb0 : 0 ≤ pathPoly m z.re := pathPoly_nonneg m z.re
  have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
  nlinarith

theorem lowerDiscMap_mem_closedBall {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    lowerDiscMap m z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_unit_iff, lowerDiscMap_re]
  refine ⟨(mem_closedBall_unit_iff.mp hz).1, lowerDiscMap_im_ge hm hz, ?_⟩
  have h0 := lowerDiscMap_im_nonpos hm hz
  have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
  linarith

theorem lowerDiscMap_eq_self_of_mem_sphere {m : ℕ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) (him : z.im ≤ 0) :
    lowerDiscMap m z = z := by
  obtain ⟨_, h_eq | h_eq⟩ := mem_sphere_unit_iff.mp hz
  · have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
    have h_zero : z.im = 0 := by linarith
    have hs_zero : Real.sqrt (1 - z.re ^ 2) = 0 := by linarith
    apply Complex.ext (lowerDiscMap_re m z)
    rw [lowerDiscMap_im, h_zero, hs_zero]
    ring
  · apply Complex.ext (lowerDiscMap_re m z)
    rw [lowerDiscMap_im, h_eq]
    ring

theorem lowerDiscMap_mem_sphere_iff {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    lowerDiscMap m z ∈ Metric.sphere (0 : ℂ) 1 ↔
      z ∈ Metric.sphere (0 : ℂ) 1 ∧ z.im ≤ 0 := by
  constructor
  · intro h_sph
    obtain ⟨hx, h1, h2⟩ := mem_closedBall_unit_iff.mp hz
    have hb1 : pathPoly m z.re ≤ 1 := pathPoly_le_one hm hx
    have h_im_nonpos : (lowerDiscMap m z).im ≤ 0 := lowerDiscMap_im_nonpos hm hz
    obtain ⟨_, h_up | h_low⟩ := mem_sphere_unit_iff.mp h_sph
    · rw [lowerDiscMap_re] at h_up
      have hs0 : 0 ≤ Real.sqrt (1 - z.re ^ 2) := Real.sqrt_nonneg _
      have hs_zero : Real.sqrt (1 - z.re ^ 2) = 0 := by linarith
      have him_eq : z.im = -Real.sqrt (1 - z.re ^ 2) := by linarith
      exact ⟨mem_sphere_unit_iff.mpr ⟨hx, Or.inr him_eq⟩, by linarith⟩
    · rw [lowerDiscMap_re, lowerDiscMap_im] at h_low
      have him_eq : z.im = -Real.sqrt (1 - z.re ^ 2) := by nlinarith
      exact ⟨mem_sphere_unit_iff.mpr ⟨hx, Or.inr him_eq⟩,
        by linarith [Real.sqrt_nonneg (1 - z.re ^ 2)]⟩
  · rintro ⟨h_sph, him⟩
    rwa [lowerDiscMap_eq_self_of_mem_sphere h_sph him]

theorem lowerDiscMap_pathX (m : ℕ) {k : ℕ} (hk : k < m) :
    lowerDiscMap m ((pathX m k : ℂ) + (Real.sqrt (1 - (pathX m k) ^ 2) : ℂ) * Complex.I) =
      (pathX m k : ℂ) := by
  have hb : pathPoly m (pathX m k) = 0 :=
    (pathPoly_eq_zero_iff m (pathX m k)).mpr ⟨k, hk, rfl⟩
  apply Complex.ext
  · simp [lowerDiscMap]
  · simp [lowerDiscMap, hb]

theorem upperDiscMap_inter_lowerDiscMap {m : ℕ} (hm : 2 ≤ m) :
    (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩
      (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) ⊆
      {w : ℂ | ∃ k < m, w = (pathX m k : ℂ)} := by
  rintro w ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, h₂⟩⟩
  have hge := upperDiscMap_im_ge hm hz₁
  have hle := lowerDiscMap_im_le hm hz₂
  have hre : z₂.re = z₁.re := by
    have := congrArg Complex.re h₂
    simpa using this
  have him : (lowerDiscMap m z₂).im = (upperDiscMap m z₁).im := congrArg Complex.im h₂
  rw [hre, him] at hle
  have hmul_nonneg : 0 ≤ pathPoly m z₁.re * Real.sqrt (1 - z₁.re ^ 2) :=
    mul_nonneg (pathPoly_nonneg m z₁.re) (Real.sqrt_nonneg _)
  have hmul_zero : pathPoly m z₁.re * Real.sqrt (1 - z₁.re ^ 2) = 0 := by linarith
  have him_zero : (upperDiscMap m z₁).im = 0 := by linarith
  have hx₁ : z₁.re ∈ Icc (-1 : ℝ) 1 := (mem_closedBall_unit_iff.mp hz₁).1
  obtain ⟨k, hk, hxk⟩ := (pathPoly_mul_sqrt_eq_zero_iff hm hx₁).mp hmul_zero
  refine ⟨k, hk, Complex.ext ?_ ?_⟩
  · simp [hxk]
  · simpa using him_zero

/-- Curve for a lens arc connecting `(pathX m k, 0)` and `(pathX m (k + 1), 0)`
with vertical scale `c`. -/
def lensCurve (m k : ℕ) (c : ℝ) (t : ℝ) : ℂ :=
  let x := (1 - t) * pathX m k + t * pathX m (k + 1)
  (x : ℂ) + ((c * pathPoly m x * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * Complex.I

/-- Lens arc connecting `(pathX m k, 0)` and `(pathX m (k + 1), 0)`. -/
def lensArc (m k : ℕ) (c : ℝ) : Set ℂ :=
  lensCurve m k c '' Icc 0 1

@[simp]
theorem lensCurve_re (m k : ℕ) (c t : ℝ) :
    (lensCurve m k c t).re = (1 - t) * pathX m k + t * pathX m (k + 1) := by
  simp [lensCurve]

@[simp]
theorem lensCurve_im (m k : ℕ) (c t : ℝ) :
    (lensCurve m k c t).im =
      let x := (1 - t) * pathX m k + t * pathX m (k + 1)
      c * pathPoly m x * Real.sqrt (1 - x ^ 2) := by
  simp [lensCurve]

theorem lensCurve_zero (m : ℕ) {k : ℕ} (hk : k < m) (c : ℝ) :
    lensCurve m k c 0 = (pathX m k : ℂ) := by
  have hb : pathPoly m (pathX m k) = 0 :=
    (pathPoly_eq_zero_iff m (pathX m k)).mpr ⟨k, hk, rfl⟩
  apply Complex.ext <;> simp [lensCurve, hb]

theorem lensCurve_one (m : ℕ) {k : ℕ} (hk : k + 1 < m) (c : ℝ) :
    lensCurve m k c 1 = (pathX m (k + 1) : ℂ) := by
  have hb : pathPoly m (pathX m (k + 1)) = 0 :=
    (pathPoly_eq_zero_iff m (pathX m (k + 1))).mpr ⟨k + 1, hk, rfl⟩
  apply Complex.ext <;> simp [lensCurve, hb]

theorem isLineWithEnds_lensArc {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m) (c : ℝ) :
    IsLineWithEnds (lensArc m k c) (pathX m k : ℂ) (pathX m (k + 1) : ℂ) := by
  have hcont : Continuous (lensCurve m k c) := by
    have := continuous_pathPoly m
    unfold lensCurve
    fun_prop
  have hinj : InjOn (lensCurve m k c) (Icc 0 1) := by
    intro t₁ _ t₂ _ heq
    have hre := congrArg Complex.re heq
    simp only [lensCurve_re] at hre
    have hlt : pathX m k < pathX m (k + 1) := pathX_strictMono hm (Nat.lt_succ_self k)
    nlinarith
  have hL := PaperLib.GraphMinor.GM11.isLine_of_injOn hcont zero_lt_one hinj
  rwa [lensCurve_zero m (Nat.lt_of_succ_lt hk) c, lensCurve_one m hk c] at hL

theorem mem_lensArc_props {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m) {c : ℝ} {w : ℂ}
    (hw : w ∈ lensArc m k c) :
    w.re ∈ Icc (pathX m k) (pathX m (k + 1)) ∧
      w.re ∈ Icc (-1 : ℝ) 1 ∧
      w.im = c * pathPoly m w.re * Real.sqrt (1 - w.re ^ 2) := by
  rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hlt : pathX m k < pathX m (k + 1) := pathX_strictMono hm (Nat.lt_succ_self k)
  have hxk := pathX_mem_Icc hm (Nat.lt_of_succ_lt hk)
  have hxk1 := pathX_mem_Icc hm hk
  have hre_k : pathX m k ≤ (lensCurve m k c t).re := by
    rw [lensCurve_re]; nlinarith
  have hre_k1 : (lensCurve m k c t).re ≤ pathX m (k + 1) := by
    rw [lensCurve_re]; nlinarith
  refine ⟨⟨hre_k, hre_k1⟩, ⟨by linarith [hxk.1], by linarith [hxk1.2]⟩, ?_⟩
  simp

end
end PaperLib.GraphMinor.GM09
end
