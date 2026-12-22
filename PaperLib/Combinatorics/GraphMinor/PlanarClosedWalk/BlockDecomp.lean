module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.TreeLifting
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Infinite Block-Cut Tree Decomposition and Reduction to 2-Connected Graphs

This module proves that `G.blockCutGraph` with carrier bags `G.blockCutBag` forms an
`Aut(G)`-canonical, adhesion-`≤ 1`, tight-edge-separation tree decomposition whose adhesion
torsos are the induced subgraphs on individual blocks and cut vertices, and derives the reduction
under standard Lean axioms of `HasBoundedClosedWalkGenerator` from general locally finite,
quasi-transitive, Wagner-planar graphs (optionally with at most one end) to 2-vertex-connected
ones.
-/

@[expose] public section

namespace SimpleGraph

universe u

section BlockCutTreeDecomposition

variable {V : Type u}

/-- The bag family of the block-cut tree decomposition: each block vertex carries its vertex set,
and each cut-vertex node carries its singleton `{c}`. -/
def blockCutBag (G : SimpleGraph V) : G.BlockCutVertex → Set V
  | .inl B => B.val
  | .inr c => {c.val}

@[simp] lemma blockCutBag_inl (G : SimpleGraph V) (B : G.BlockVertex) :
    G.blockCutBag (.inl B) = B.val := rfl

@[simp] lemma blockCutBag_inr (G : SimpleGraph V) (c : G.CutVertex) :
    G.blockCutBag (.inr c) = {c.val} := rfl

/-- The canonical automorphism action of `G ≃g G` on `G.BlockCutVertex`. -/
@[instance_reducible]
def blockCutMulAction (G : SimpleGraph V) : MulAction (G ≃g G) G.BlockCutVertex where
  smul g t :=
    match t with
    | .inl B => .inl ⟨g '' B.val, B.property.image g⟩
    | .inr c => .inr ⟨g c.val, c.property.map g⟩
  one_smul t := by
    cases t with
    | inl B =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact Set.image_id B.val
    | inr c => rfl
  mul_smul g₁ g₂ t := by
    cases t with
    | inl B =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact Set.image_comp (g₁ : V → V) (g₂ : V → V) B.val
    | inr c => rfl

/-- For any connected simple graph `G`, `(G.blockCutGraph, G.blockCutBag)` is a tree
decomposition of `G`. -/
theorem isTreeDecomposition_blockCutGraph {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsTreeDecomposition G.blockCutGraph G.blockCutBag := by
  refine ⟨G.blockCutGraph_isTree_iff.mpr hconn, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨B, hB, hvB⟩ := G.exists_isBlock_mem v
    exact ⟨.inl ⟨B, hB⟩, hvB⟩
  · intro u v hadj
    obtain ⟨B, hB, hpair⟩ := hadj.exists_isBlock_superset_pair
    exact ⟨.inl ⟨B, hB⟩, hpair (by simp), hpair (by simp)⟩
  · intro v x y
    by_cases hv : G.IsCutVertex v
    · let c : G.CutVertex := ⟨v, hv⟩
      let vc : {t : G.BlockCutVertex // v ∈ G.blockCutBag t} := ⟨.inr c, Set.mem_singleton v⟩
      have hto : ∀ t : {t : G.BlockCutVertex // v ∈ G.blockCutBag t},
          (G.blockCutGraph.induce {t : G.BlockCutVertex | v ∈ G.blockCutBag t}).Reachable
            t vc := by
        rintro ⟨B | w, ht⟩
        · exact Adj.reachable ((G.blockCutGraph_adj_block_cutVertex B c).2 ht)
        · have hw : w = c := Subtype.ext (Set.mem_singleton_iff.mp ht).symm
          have hteq : (⟨.inr w, ht⟩ : {t : G.BlockCutVertex // v ∈ G.blockCutBag t}) = vc :=
            Subtype.ext (congrArg Sum.inr hw)
          rw [hteq]
      exact (hto x).trans (hto y).symm
    · have huniq : x = y := by
        rcases x with ⟨B | w, hx⟩ <;> rcases y with ⟨C | z, hy⟩
        · by_cases hBC : (B : Set V) = C
          · exact Subtype.ext (congrArg Sum.inl (Subtype.ext hBC))
          · exact (hv (B.property.isCutVertex_of_ne C.property hBC hx hy)).elim
        · exact (hv ((Set.mem_singleton_iff.mp hy).symm ▸ z.property)).elim
        · exact (hv ((Set.mem_singleton_iff.mp hx).symm ▸ w.property)).elim
        · exact (hv ((Set.mem_singleton_iff.mp hx).symm ▸ w.property)).elim
      rw [huniq]

/-- The block-cut tree decomposition of a connected simple graph is `Aut(G)`-canonical. -/
theorem isCanonicalTreeDecomposition_blockCutGraph {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsCanonicalTreeDecomposition G.blockCutGraph G.blockCutBag := by
  let act := blockCutMulAction G
  refine ⟨isTreeDecomposition_blockCutGraph hconn, act, ⟨fun g x y ↦ ?_⟩, fun g t ↦ ?_⟩
  · rcases x with B | c <;> rcases y with C | d
    · exact iff_of_false (G.not_blockCutGraph_adj_block_block _ _)
        (G.not_blockCutGraph_adj_block_block _ _)
    · rw [G.blockCutGraph_adj_block_cutVertex]
      change G.blockCutGraph.Adj (Sum.inl _) (Sum.inr _) ↔ _
      rw [G.blockCutGraph_adj_block_cutVertex]
      exact g.injective.mem_set_image
    · rw [G.blockCutGraph_adj_cutVertex_block]
      change G.blockCutGraph.Adj (Sum.inr _) (Sum.inl _) ↔ _
      rw [G.blockCutGraph_adj_cutVertex_block]
      exact g.injective.mem_set_image
    · exact iff_of_false (G.not_blockCutGraph_adj_cutVertex_cutVertex _ _)
        (G.not_blockCutGraph_adj_cutVertex_cutVertex _ _)
  · cases t with
    | inl B => rfl
    | inr c =>
      change ({g c.val} : Set V) = (g : V → V) '' {c.val}
      exact (Set.image_singleton).symm

/-- Every adhesion of the block-cut tree decomposition is a singleton, hence has size at
most `1`. -/
theorem hasAdhesionLe_one_blockCutGraph (G : SimpleGraph V) :
    HasAdhesionLe G.blockCutGraph G.blockCutBag 1 := by
  rintro (B | c) (C | d) hadj
  · exact (G.not_blockCutGraph_adj_block_block B C hadj).elim
  · have hmem : d.val ∈ B.val := (G.blockCutGraph_adj_block_cutVertex B d).mp hadj
    have hinter : G.blockCutBag (.inl B) ∩ G.blockCutBag (.inr d) = {d.val} := by
      ext v
      simp only [blockCutBag_inl, blockCutBag_inr, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
    rw [hinter]
    exact ⟨Set.finite_singleton d.val, by simp⟩
  · have hmem : c.val ∈ C.val := (G.blockCutGraph_adj_cutVertex_block c C).mp hadj
    have hinter : G.blockCutBag (.inr c) ∩ G.blockCutBag (.inl C) = {c.val} := by
      ext v
      simp only [blockCutBag_inr, blockCutBag_inl, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hmem⟩⟩
    rw [hinter]
    exact ⟨Set.finite_singleton c.val, by simp⟩
  · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d hadj).elim

/-- Every edge of the block-cut tree decomposition induces a tight separation of `G`. -/
theorem hasTightEdgeSeparations_blockCutGraph {G : SimpleGraph V} (hconn : G.Connected) :
    G.HasTightEdgeSeparations G.blockCutGraph G.blockCutBag := by
  have hTD := isTreeDecomposition_blockCutGraph hconn
  have htight_bc : ∀ (B : G.BlockVertex) (c : G.CutVertex), (c : V) ∈ (B : Set V) →
      G.IsTightSeparation
        (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1
        (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 := by
    intro B c hcB
    have hadj : G.blockCutGraph.Adj (.inl B) (.inr c) :=
      (G.blockCutGraph_adj_block_cutVertex B c).mpr hcB
    have hsep := hTD.isSeparation_edgeSep hadj
    set S : Set V := (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∩
      (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2
    have hinter : S = {c.val} := by
      change (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∩
        (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 = {c.val}
      rw [hTD.edgeSep_inter_eq hadj]
      ext v
      simp only [blockCutBag_inl, blockCutBag_inr, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hcB, h⟩⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hcB₁, hcB₂⟩ := c.property.exists_isBlock_ne
    obtain ⟨C, hC, hCB, hcC⟩ : ∃ C, G.IsBlock C ∧ C ≠ B.val ∧ c.val ∈ C := by
      by_cases h1 : B₁ = B.val
      · exact ⟨B₂, hB₂, h1 ▸ hB₁₂.symm, hcB₂⟩
      · exact ⟨B₁, hB₁, h1, hcB₁⟩
    obtain ⟨u, huB, hcu⟩ := B.property.exists_adj_of_ne hC hCB.symm hcB hcC
    obtain ⟨w, hwC, hcw⟩ := hC.exists_adj_of_ne B.property hCB hcC hcB
    have hu_notS : u ∉ S := by rw [hinter, Set.mem_singleton_iff]; exact hcu.ne'
    have hw_notS : w ∉ S := by rw [hinter, Set.mem_singleton_iff]; exact hcw.ne'
    have huA : u ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 :=
      Set.mem_biUnion (self_mem_treeSide _ _ _) huB
    have hC_side : (Sum.inl ⟨C, hC⟩ : G.BlockCutVertex) ∈
        treeSide G.blockCutGraph (.inr c) (.inl B) := by
      rw [mem_treeSide_iff]
      have hadjC : G.blockCutGraph.Adj (.inr c) (.inl ⟨C, hC⟩) :=
        (G.blockCutGraph_adj_cutVertex_block c ⟨C, hC⟩).mpr hcC
      refine reachable_deleteEdges_iff_exists_walk.mpr ⟨hadjC.toWalk, fun hm ↦ ?_⟩
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
        Sym2.eq_iff] at hm
      rcases hm with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact hCB (congrArg Subtype.val (Sum.inl.inj hEq)).symm
      · cases hEq
    have hwB : w ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 :=
      Set.mem_biUnion hC_side hwC
    let C₁ : G.ComponentCompl S := G.componentComplMk hu_notS
    let C₂ : G.ComponentCompl S := G.componentComplMk hw_notS
    refine ⟨hsep, C₁, C₂, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx_notS, hxeq⟩ := ComponentCompl.mem_supp_iff.mp hx
      obtain ⟨p⟩ := ConnectedComponent.exact hxeq
      let ι : G.induce Sᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      by_cases hxB : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2
      · obtain ⟨z, hz_supp, hz_S⟩ :=
          hsep.exists_mem_inter_of_walk huA hxB ((p.reverse.map ι).copy rfl rfl)
        rw [Walk.support_copy, Walk.support_map] at hz_supp
        obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz_supp
        exact (z'.property hz_S).elim
      · have hxA : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 :=
          (show x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∪
            (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 from
              hsep.1.symm ▸ Set.mem_univ x).resolve_right hxB
        exact ⟨hxA, hxB⟩
    · intro x hx
      obtain ⟨hx_notS, hxeq⟩ := ComponentCompl.mem_supp_iff.mp hx
      obtain ⟨p⟩ := ConnectedComponent.exact hxeq
      let ι : G.induce Sᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      by_cases hxA : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1
      · obtain ⟨z, hz_supp, hz_S⟩ :=
          hsep.symm.exists_mem_inter_of_walk hwB hxA ((p.reverse.map ι).copy rfl rfl)
        rw [Walk.support_copy, Walk.support_map] at hz_supp
        obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz_supp
        exact (z'.property ⟨hz_S.2, hz_S.1⟩).elim
      · have hxB : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 :=
          (show x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∪
            (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 from
              hsep.1.symm ▸ Set.mem_univ x).resolve_left hxA
        exact ⟨hxB, hxA⟩
    · intro s hs
      have hsc : s = c.val := Set.mem_singleton_iff.mp (hinter ▸ hs)
      exact ⟨u, G.componentComplMk_mem hu_notS, hsc ▸ hcu⟩
    · intro s hs
      have hsc : s = c.val := Set.mem_singleton_iff.mp (hinter ▸ hs)
      exact ⟨w, G.componentComplMk_mem hw_notS, hsc ▸ hcw⟩
  rintro (B | c) (C | d) hadj
  · exact (G.not_blockCutGraph_adj_block_block B C hadj).elim
  · exact htight_bc B d ((G.blockCutGraph_adj_block_cutVertex B d).mp hadj)
  · exact (htight_bc C c ((G.blockCutGraph_adj_cutVertex_block c C).mp hadj)).symm
  · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d hadj).elim

/-- Because every adhesion of the block-cut tree decomposition has size `1`, its adhesion
supergraph coincides with `G`. -/
theorem adhesionSupergraph_blockCutGraph_eq (G : SimpleGraph V) :
    adhesionSupergraph G G.blockCutGraph G.blockCutBag = G := by
  ext u v
  simp only [adhesionSupergraph_adj, or_iff_left_iff_imp]
  rintro ⟨hne, a, c, hac, hu, hv⟩
  rcases a with B | d <;> rcases c with C | e
  · exact (G.not_blockCutGraph_adj_block_block B C hac).elim
  · exact (hne ((Set.mem_singleton_iff.mp hu.2).trans (Set.mem_singleton_iff.mp hv.2).symm)).elim
  · exact (hne ((Set.mem_singleton_iff.mp hu.1).trans (Set.mem_singleton_iff.mp hv.1).symm)).elim
  · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex d e hac).elim

/-- Every adhesion torso of the block-cut tree decomposition is the induced subgraph on its bag. -/
theorem adhesionTorso_blockCutGraph_eq (G : SimpleGraph V) (t : G.BlockCutVertex) :
    adhesionTorso G G.blockCutGraph G.blockCutBag t = G.induce (G.blockCutBag t) := by
  ext u v
  rw [adhesionTorso_adj, ← adhesionSupergraph_adj, adhesionSupergraph_blockCutGraph_eq]
  rfl

end BlockCutTreeDecomposition

section ReductionToTwoConnected

variable {V : Type u}

/-- If `G` has at most one end, then every connected component of `G` has at most one end. -/
theorem HasAtMostOneEnd.induce_connectedComponent {G : SimpleGraph V}
    (h1 : G.HasAtMostOneEnd) (C : G.ConnectedComponent) :
    (G.induce C.supp).HasAtMostOneEnd := by
  classical
  intro S hS D₁ D₂ hinf₁ hinf₂
  let SG : Set V := Subtype.val '' S
  have hSGfin : SG.Finite := hS.image _
  let f : (Sᶜ : Set C.supp) → (SGᶜ : Set V) :=
    fun x ↦ ⟨x.val.val, fun ⟨z, hzS, hzx⟩ ↦ x.property (Subtype.ext hzx ▸ hzS)⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : (SGᶜ : Set V) ↦ z.val) h))
  let hfhom : (G.induce C.supp).induce Sᶜ →g G.induce SGᶜ :=
    { toFun := f, map_rel' := id }
  induction D₁ using ConnectedComponent.ind with
  | _ x₁ =>
    induction D₂ using ConnectedComponent.ind with
    | _ x₂ =>
      let E₁ := (G.induce SGᶜ).connectedComponentMk (f x₁)
      let E₂ := (G.induce SGᶜ).connectedComponentMk (f x₂)
      have hsub : ∀ x₀ : (Sᶜ : Set C.supp),
          f '' (((G.induce C.supp).induce Sᶜ).connectedComponentMk x₀).supp ⊆
            ((G.induce SGᶜ).connectedComponentMk (f x₀)).supp := by
        rintro x₀ _ ⟨y, hy, rfl⟩
        exact ConnectedComponent.sound ((ConnectedComponent.exact hy).map hfhom)
      have hE_eq : E₁ = E₂ := h1 SG hSGfin E₁ E₂
        ((hinf₁.image hfinj.injOn).mono (hsub x₁))
        ((hinf₂.image hfinj.injOn).mono (hsub x₂))
      obtain ⟨p⟩ := ConnectedComponent.exact hE_eq
      have hreach_sub : ∀ {a b : (SGᶜ : Set V)} (q : (G.induce SGᶜ).Walk a b),
          (ha : a.val ∈ C.supp) → (hb : b.val ∈ C.supp) →
          ((G.induce C.supp).induce Sᶜ).Reachable
            ⟨⟨a.val, ha⟩, fun h ↦ a.property ⟨⟨a.val, ha⟩, h, rfl⟩⟩
            ⟨⟨b.val, hb⟩, fun h ↦ b.property ⟨⟨b.val, hb⟩, h, rfl⟩⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact .refl _
        | @cons a w b haw q' ih =>
          intro ha hb
          have hawG : G.Adj a.val w.val := haw
          have hw : w.val ∈ C.supp :=
            (ConnectedComponent.sound (Adj.reachable hawG.symm)).trans ha
          have hadj : ((G.induce C.supp).induce Sᶜ).Adj
              ⟨⟨a.val, ha⟩, fun h ↦ a.property ⟨⟨a.val, ha⟩, h, rfl⟩⟩
              ⟨⟨w.val, hw⟩, fun h ↦ w.property ⟨⟨w.val, hw⟩, h, rfl⟩⟩ := hawG
          exact hadj.reachable.trans (ih hw hb)
      exact ConnectedComponent.sound (hreach_sub p x₁.val.property x₂.val.property)

private lemma hasBoundedClosedWalkGenerator_of_forall_twoConnected_aux (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop) (hP : P G)
    (hP_comp : ∀ C : G.ConnectedComponent, P G → P (G.induce C.supp))
    (hP_block : ∀ (C : G.ConnectedComponent) (B : (G.induce C.supp).BlockVertex),
      P (G.induce C.supp) → P ((G.induce C.supp).induce B.val))
    (h2 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 2 → H.IsWagnerPlanar → H.IsQuasiTransitive → P H →
      H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator := by
  classical
  refine hasBoundedClosedWalkGenerator_of_connectedComponents hqt fun C ↦ ?_
  let GC := G.induce C.supp
  let _ : GC.LocallyFinite := locallyFiniteInduce G C.supp
  have hconnC : GC.Connected := C.maximal_connected_induce_supp.prop
  have hqtC : GC.IsQuasiTransitive := isQuasiTransitive_induce_connectedComponent hqt C
  have hplanC : GC.IsWagnerPlanar :=
    hplan.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
  have hPC : P GC := hP_comp C hP
  have hcan := isCanonicalTreeDecomposition_blockCutGraph hconnC
  have htight := hasTightEdgeSeparations_blockCutGraph hconnC
  have hadh := hasAdhesionLe_one_blockCutGraph GC
  have hfinFiber := hcan.1.finite_fiber_of_hasTightEdgeSeparations htight
  have hfinAdh : ∀ ⦃a c : GC.BlockCutVertex⦄, GC.blockCutGraph.Adj a c →
      (GC.blockCutBag a ∩ GC.blockCutBag c).Finite := fun _ _ h ↦ (hadh h).1
  have hneBag : ∀ t : GC.BlockCutVertex, (GC.blockCutBag t).Nonempty := by
    rintro (B | c)
    · exact B.property.nonempty
    · exact Set.singleton_nonempty c.val
  obtain ⟨hTD, act, hiso, hequiv⟩ := hcan
  let _ : MulAction (GC ≃g GC) GC.BlockCutVertex := act
  have : GC.blockCutGraph.IsIsometricAction (GC ≃g GC) := hiso
  refine IsCanonicalTreeDecomposition.hasBoundedClosedWalkGenerator_of_adhesionTorso
    hconnC hqtC ⟨hTD, act, hiso, hequiv⟩ hfinFiber hfinAdh hneBag fun t ↦ ?_
  have hqt_t : (adhesionTorso GC GC.blockCutGraph GC.blockCutBag t).IsQuasiTransitive :=
    IsCanonicalTreeDecomposition.isQuasiTransitive_adhesionTorso hqtC hequiv hfinFiber t
  have hmin_t : IsMinor (adhesionTorso GC GC.blockCutGraph GC.blockCutBag t) GC :=
    hTD.isMinor_adhesionTorso_of_adhesion_le_two htight hfinAdh
      (fun _ _ h ↦ (hadh h).2.trans (by decide)) t
  have hplan_t : (adhesionTorso GC GC.blockCutGraph GC.blockCutBag t).IsWagnerPlanar :=
    hplanC.of_isMinor hmin_t
  rw [adhesionTorso_blockCutGraph_eq] at hqt_t hplan_t ⊢
  cases t with
  | inr c =>
    have : Finite (GC.blockCutBag (.inr c)) := (Set.finite_singleton c.val).to_subtype
    exact hasBoundedClosedWalkGenerator_of_finite _
  | inl B =>
    let _ : (GC.induce (GC.blockCutBag (.inl B))).LocallyFinite :=
      locallyFiniteInduce GC (GC.blockCutBag (.inl B))
    by_cases h3 : (3 : ENat) ≤ B.val.encard
    · exact h2 (GC.blockCutBag (.inl B)) (GC.induce (GC.blockCutBag (.inl B)))
        (B.property.isVertexConnected_two h3) hplan_t hqt_t (hP_block C B hPC)
    · have hfinB : B.val.Finite :=
        Set.encard_lt_top_iff.mp ((lt_of_not_ge h3).trans (ENat.natCast_lt_top 3))
      have : Finite (GC.blockCutBag (.inl B)) := hfinB.to_subtype
      exact hasBoundedClosedWalkGenerator_of_finite _

/-- **Reduction to 2-vertex-connected blocks (general case)**: to prove
`HasBoundedClosedWalkGenerator` for a locally finite, quasi-transitive, Wagner-planar graph `G`,
it suffices to prove it for every 2-vertex-connected, locally finite, quasi-transitive,
Wagner-planar graph in the same universe. -/
theorem hasBoundedClosedWalkGenerator_of_forall_twoConnected (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (h2 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 2 → H.IsWagnerPlanar → H.IsQuasiTransitive →
      H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator :=
  hasBoundedClosedWalkGenerator_of_forall_twoConnected_aux G hplan hqt (fun _ ↦ True) trivial
    (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun W H _ h2H hp hq _ ↦ h2 W H h2H hp hq)

/-- **Reduction to 2-vertex-connected blocks (at-most-one-end case)**: preserves `HasAtMostOneEnd`
through both connected components and block-cut bags. -/
theorem hasBoundedClosedWalkGenerator_of_forall_twoConnected_oneEnd (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (h1 : G.HasAtMostOneEnd)
    (h2 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 2 → H.IsWagnerPlanar → H.IsQuasiTransitive →
      H.HasAtMostOneEnd → H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator :=
  hasBoundedClosedWalkGenerator_of_forall_twoConnected_aux G hplan hqt
    (fun H ↦ H.HasAtMostOneEnd) h1
    (fun C h ↦ h.induce_connectedComponent C)
    (fun C B h ↦ by
      have hconnC := C.maximal_connected_induce_supp.prop
      have hTD := isTreeDecomposition_blockCutGraph hconnC
      have htight := hasTightEdgeSeparations_blockCutGraph hconnC
      have h1t := hTD.hasAtMostOneEnd_adhesionTorso htight h (.inl B)
      rwa [adhesionTorso_blockCutGraph_eq] at h1t)
    h2

end ReductionToTwoConnected

end SimpleGraph
