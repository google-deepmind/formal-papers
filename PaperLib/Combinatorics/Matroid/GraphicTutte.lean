module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.TutteUniversality
public import PaperLib.Combinatorics.NowhereZeroFlow.GroupFlow
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial

import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Graphic Tutte Polynomials, Chromatic Bridges, and Nowhere-Zero Flow Polynomials

Bridges multigraph and simple-graph isomorphisms to `Matroid.Iso` on cycle and bond matroids
(`Graph.Iso.cycleMatroidIso`, `Graph.Iso.bondMatroidIso`, `SimpleGraph.Iso.cycleMatroidIso`),
develops the `PaperLib.SimpleGraph.cycleMatroid` API, proves the chromatic-characteristic and
acyclic-orientation Tutte bridges
(`SimpleGraph.chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly`,
`SimpleGraph.acyclicOrientationCount_eq_eval_two_zero_tuttePoly`), establishes Tutte's generalized
recipe and bond-characteristic formulas for nowhere-zero group flows
(`Graph.flowCount_eq_genTutteEval`, `Graph.flowCount_eq_neg_one_pow_mul_eval_tuttePoly`,
`Graph.flowCount_eq_bondMatroid_charPoly_eval`), and provides non-degenerate `K_3` verification
witnesses.

## Main declarations

- `Graph.Iso.cycleMatroidIso`, `Graph.Iso.bondMatroidIso`, `SimpleGraph.Iso.cycleMatroidIso`:
  isomorphism transport from multigraphs and simple graphs to cycle and bond matroids.
- `PaperLib.SimpleGraph.cycleMatroid`: cycle matroid of a simple graph with looplessness,
  rank-component,
  edge-deletion, and bridge-coloop APIs.
- `SimpleGraph.cycleMatroid_contractEdge_charPoly`,
  `SimpleGraph.chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly`,
  `SimpleGraph.chromaticPolynomial_eq_X_pow_mul_neg_one_pow_tuttePoly`,
  `SimpleGraph.acyclicOrientationCount_eq_eval_two_zero_tuttePoly`: chromatic and acyclic
  orientation Tutte bridges.
- `Graph.flowCount_eq_genTutteEval`, `Graph.flowCount_eq_neg_one_pow_mul_eval_tuttePoly`,
  `Graph.flowCount_eq_bondMatroid_charPoly_eval`: nowhere-zero group flow Tutte and bond bridges.
- `SimpleGraph.k3_cycleMatroid_isIso_unif_two_three`: isomorphism `M(K_3) ≅ U_{2,3}`.
-/

public section

open Set Function
open scoped Graph Matroid

universe u v w u' v'

private lemma eq_ndrec_matroid_iso_toEquiv {γ δ : Type*} {M₁ M₂ : Matroid γ}
    {N₁ N₂ : Matroid δ} (hM : M₁ = M₂) (hN : N₁ = N₂) (e : M₁.Iso N₁) (x : M₂.E) :
    ((hM ▸ hN ▸ e : M₂.Iso N₂).toEquiv x : δ) = (e.toEquiv ⟨x.val, hM ▸ x.property⟩ : δ) := by
  subst hM; subst hN; rfl

namespace Graph

section MatroidIsoBridge

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A multigraph isomorphism `f : G.Iso H` induces `G.cycleMatroid.Iso H.cycleMatroid`. -/
noncomputable def Iso.cycleMatroidIso (f : G.Iso H) : G.cycleMatroid.Iso H.cycleMatroid :=
  let eE : G.cycleMatroid.E ≃ H.cycleMatroid.E :=
    { toFun := fun x ↦ ⟨(f.edgeEquiv ⟨x.val, G.cycleMatroid_ground ▸ x.property⟩).val,
        H.cycleMatroid_ground.symm ▸
            (f.edgeEquiv ⟨x.val, G.cycleMatroid_ground ▸ x.property⟩).property⟩
      invFun := fun y ↦ ⟨(f.edgeEquiv.symm ⟨y.val, H.cycleMatroid_ground ▸ y.property⟩).val,
        G.cycleMatroid_ground.symm ▸
            (f.edgeEquiv.symm ⟨y.val, H.cycleMatroid_ground ▸ y.property⟩).property⟩
      left_inv := fun x ↦ Subtype.ext (by simp), right_inv := fun y ↦ Subtype.ext (by simp) }
  Matroid.Iso.ofForallIndep eE fun I ↦ by
    let I₀ : Set β := (↑) '' I; let J₀ : Set β' := (↑) '' (eE '' I)
    have hI₀ : I₀ ⊆ E(G) := by rintro _ ⟨x, _, rfl⟩; exact G.cycleMatroid_ground ▸ x.property
    have hJ₀ : J₀ ⊆ E(H) := by rintro _ ⟨y, _, rfl⟩; exact H.cycleMatroid_ground ▸ y.property
    have hmap : ∀ (e : β) (he : e ∈ E(G)), e ∈ I₀ ↔ (f.edgeEquiv ⟨e, he⟩).val ∈ J₀ := fun e he ↦
      ⟨fun ⟨x, hxI, hx⟩ ↦ ⟨eE x, ⟨x, hxI, rfl⟩, by subst hx; rfl⟩,
       fun ⟨y, ⟨x, hxI, hy⟩, hye⟩ ↦ ⟨x, hxI, congrArg Subtype.val <| f.edgeEquiv.injective <|
         Subtype.ext <| by simpa [eE, ← hy] using hye⟩⟩
    let eRes : Graph.Iso (G.restrict I₀) (H.restrict J₀) :=
      { vertexEquiv :=
          { toFun := fun x ↦ ⟨(f.vertexEquiv ⟨x.val,
              (G.vertexSet_restrict I₀).subset x.property⟩).val,
              (H.vertexSet_restrict J₀).superset
                (f.vertexEquiv ⟨x.val, (G.vertexSet_restrict I₀).subset x.property⟩).property⟩
            invFun := fun y ↦ ⟨(f.vertexEquiv.symm ⟨y.val,
                (H.vertexSet_restrict J₀).subset y.property⟩).val,
              (G.vertexSet_restrict I₀).superset
                (f.vertexEquiv.symm ⟨y.val, (H.vertexSet_restrict J₀).subset y.property⟩).property⟩
            left_inv := fun x ↦ Subtype.ext (by simp), right_inv := fun y ↦ Subtype.ext (by simp) }
        edgeEquiv :=
          { toFun := fun e ↦ have he := (G.edgeSet_restrict I₀).subset e.property
              ⟨(f.edgeEquiv ⟨e.val, he.1⟩).val, (H.edgeSet_restrict J₀).superset
                ⟨(f.edgeEquiv ⟨e.val, he.1⟩).property, (hmap e.val he.1).mp he.2⟩⟩
            invFun := fun e ↦ have he := (H.edgeSet_restrict J₀).subset e.property
              let he' := f.edgeEquiv.symm ⟨e.val, he.1⟩
              ⟨he'.val, (G.edgeSet_restrict I₀).superset
                ⟨he'.property, (hmap _ he'.property).mpr (by simpa [he'] using he.2)⟩⟩
            left_inv := fun e ↦ Subtype.ext (by simp), right_inv := fun e ↦ Subtype.ext (by simp) }
        map_isLink_iff := fun e x y ↦ by
          have he := (G.edgeSet_restrict I₀).subset e.property
          rw [restrict_isLink, restrict_isLink]; simp [(hmap e.val he.1).mp he.2, he.2] }
    rw [G.cycleMatroid_indep_iff, H.cycleMatroid_indep_iff, and_iff_right hI₀,
      and_iff_right hJ₀, eRes.isForest_iff]

/-- Underlying edge-set action of `Graph.Iso.cycleMatroidIso`. -/
@[simp] theorem Iso.coe_cycleMatroidIso_toEquiv_apply (f : G.Iso H) (x : G.cycleMatroid.E) :
    (f.cycleMatroidIso.toEquiv x : β') =
        (f.edgeEquiv ⟨x.val, G.cycleMatroid_ground ▸ x.property⟩).val := by
  rw [Iso.cycleMatroidIso, Matroid.Iso.ofForallIndep_toEquiv]; rfl

/-- A multigraph isomorphism `f : G.Iso H` induces `G.bondMatroid.Iso H.bondMatroid`. -/
noncomputable def Iso.bondMatroidIso (f : G.Iso H) : G.bondMatroid.Iso H.bondMatroid :=
  G.bondMatroid_def.symm ▸ H.bondMatroid_def.symm ▸ f.cycleMatroidIso.dual

/-- Underlying edge-set action of `Graph.Iso.bondMatroidIso`. -/
@[simp] theorem Iso.coe_bondMatroidIso_toEquiv_apply (f : G.Iso H) (x : G.bondMatroid.E) :
    (f.bondMatroidIso.toEquiv x : β') =
        (f.edgeEquiv ⟨x.val, G.bondMatroid_ground ▸ x.property⟩).val := by
  rw [Iso.bondMatroidIso, eq_ndrec_matroid_iso_toEquiv, Matroid.Iso.dual_toEquiv]
  exact f.coe_cycleMatroidIso_toEquiv_apply _

end MatroidIsoBridge

end Graph

namespace SimpleGraph

section CycleMatroidAPI

variable {V : Type u} {W : Type u'} (G : SimpleGraph V)

/-- The graphic cycle matroid of a simple graph `G : SimpleGraph V`, defined as
`(Graph.ofSimpleGraph G).cycleMatroid` on ground set `G.edgeSet ⊆ Sym2 V`. -/
noncomputable def _root_.PaperLib.SimpleGraph.cycleMatroid : Matroid (Sym2 V) :=
  (Graph.ofSimpleGraph G).cycleMatroid

/-- Unfolded definition of `PaperLib.SimpleGraph.cycleMatroid`. -/
theorem cycleMatroid_def : (PaperLib.SimpleGraph.cycleMatroid G) =
  (Graph.ofSimpleGraph G).cycleMatroid := by
  rw [PaperLib.SimpleGraph.cycleMatroid]

/-- The ground set of `G.cycleMatroid` is `G.edgeSet`. -/
@[simp, grind =]
theorem _root_.PaperLib.SimpleGraph.cycleMatroid_ground :
    (PaperLib.SimpleGraph.cycleMatroid G).E = G.edgeSet :=
  by
  rw [cycleMatroid_def, Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph]

/-- Independence characterization of `G.cycleMatroid`. -/
@[simp, grind =] theorem _root_.PaperLib.SimpleGraph.cycleMatroid_indep_iff {I : Set (Sym2 V)} :
    (PaperLib.SimpleGraph.cycleMatroid G).Indep I ↔ I ⊆ G.edgeSet ∧
      ((Graph.ofSimpleGraph G).restrict I).IsForest := by
  rw [cycleMatroid_def, Graph.cycleMatroid_indep_iff, Graph.edgeSet_ofSimpleGraph]

/-- `G.cycleMatroid` is always finitary. -/
instance instFinitaryCycleMatroid : (PaperLib.SimpleGraph.cycleMatroid G).Finitary :=
  Graph.instFinitaryCycleMatroid (Graph.ofSimpleGraph G)

/-- When `V` is finite, `G.cycleMatroid` is finite. -/
instance instFiniteCycleMatroid [Finite V] : (PaperLib.SimpleGraph.cycleMatroid G).Finite :=
  ⟨(Set.toFinite G.edgeSet).subset (by rw [PaperLib.SimpleGraph.cycleMatroid_ground])⟩

/-- When `V` is finite, `G.cycleMatroid` has finite rank. -/
instance instRankFiniteCycleMatroid [Finite V] : (PaperLib.SimpleGraph.cycleMatroid G).RankFinite :=
  Graph.instRankFiniteCycleMatroid (Graph.ofSimpleGraph G)

/-- The cycle matroid of any simple graph is loopless. -/
theorem cycleMatroid_loopless : (PaperLib.SimpleGraph.cycleMatroid G).Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]; intro e _ hl; rw [cycleMatroid_def] at hl
  obtain ⟨x, hx⟩ := Graph.cycleMatroid_isLoop_iff_exists_isLoopAt.mp hl
  have hlink : (Graph.ofSimpleGraph G).IsLink e x x := Graph.isLink_self_iff.mpr hx
  rw [Graph.ofSimpleGraph_isLink] at hlink
  exact G.ne_of_adj (G.mem_edgeSet.mp (hlink.1 ▸ hlink.2)) rfl

/-- When `V` is finite, `G.cycleMatroid.rank + Nat.card G.ConnectedComponent = Nat.card V`. -/
theorem cycleMatroid_rank_add_natCard_connectedComponent [Finite V] :
    (PaperLib.SimpleGraph.cycleMatroid G).rank + Nat.card G.ConnectedComponent = Nat.card V := by
  have h := (Graph.ofSimpleGraph G).cycleMatroid_rank_add_componentCount
  rwa [Graph.componentCount_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ] at h

/-- When `V` is finite, `G.cycleMatroid.rank = Nat.card V - Nat.card G.ConnectedComponent`. -/
theorem cycleMatroid_rank_eq [Finite V] :
    (PaperLib.SimpleGraph.cycleMatroid G).rank = Nat.card V - Nat.card G.ConnectedComponent := by
  have := G.cycleMatroid_rank_add_natCard_connectedComponent; omega

/-- Deleting `D : Set (Sym2 V)` from `G` deletes `D` from `G.cycleMatroid`. -/
@[simp, grind =] theorem cycleMatroid_deleteEdges (D : Set (Sym2 V)) :
    (PaperLib.SimpleGraph.cycleMatroid
      (G.deleteEdges D)) = (PaperLib.SimpleGraph.cycleMatroid G) ＼ D := by
  have hEq : Graph.ofSimpleGraph (G.deleteEdges D) = (Graph.ofSimpleGraph G).deleteEdges D := by
    refine Graph.ext (by simp) fun e x y ↦ ?_
    simp only [Graph.ofSimpleGraph_isLink, Graph.deleteEdges_isLink, edgeSet_deleteEdges, mem_sdiff]
    tauto
  rw [cycleMatroid_def, hEq, Graph.cycleMatroid_deleteEdges, cycleMatroid_def]

/-- Coloops of `G.cycleMatroid` are precisely bridges of `Graph.ofSimpleGraph G`. -/
theorem cycleMatroid_isColoop_iff {e : Sym2 V} :
    (PaperLib.SimpleGraph.cycleMatroid G).IsColoop e ↔ (Graph.ofSimpleGraph G).IsBridge e := by
  rw [cycleMatroid_def, Graph.cycleMatroid_isColoop_iff]

private def isoToGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Graph.Iso (Graph.ofSimpleGraph G) (Graph.ofSimpleGraph H) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨e x.val, (Graph.vertexSet_ofSimpleGraph H).superset (mem_univ _)⟩
      invFun := fun y ↦ ⟨e.symm y.val, (Graph.vertexSet_ofSimpleGraph G).superset (mem_univ _)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  edgeEquiv :=
    { toFun := fun f ↦ ⟨Sym2.map e f.val, (Graph.edgeSet_ofSimpleGraph H).superset <| by
        obtain ⟨s, hs⟩ := f; induction s with | mk u v =>
          simpa [mem_edgeSet, e.map_adj_iff] using (Graph.edgeSet_ofSimpleGraph G).subset hs⟩
      invFun := fun f ↦ ⟨Sym2.map e.symm f.val, (Graph.edgeSet_ofSimpleGraph G).superset <| by
        obtain ⟨s, hs⟩ := f; induction s with | mk u v =>
          simpa [mem_edgeSet, e.symm.map_adj_iff] using
            (Graph.edgeSet_ofSimpleGraph H).subset hs⟩
      left_inv := fun f ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun f ↦ Subtype.ext (by simp [Sym2.map_map]) }
  map_isLink_iff := fun f x y ↦ by
    obtain ⟨s, hs⟩ := f; induction s with | mk u v =>
      have hsG : s(u, v) ∈ G.edgeSet := (Graph.edgeSet_ofSimpleGraph G).subset hs
      have hsH : s(e u, e v) ∈ H.edgeSet := by simpa [mem_edgeSet, e.map_adj_iff] using hsG
      simp only [Graph.ofSimpleGraph_isLink, Equiv.coe_fn_mk, Sym2.map_mk, Sym2.eq_iff,
        EmbeddingLike.apply_eq_iff_eq, hsG, hsH, and_true]

/-- A simple-graph isomorphism `e : G ≃g H` induces `G.cycleMatroid.Iso H.cycleMatroid`. -/
noncomputable def Iso.cycleMatroidIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (PaperLib.SimpleGraph.cycleMatroid G).Iso (PaperLib.SimpleGraph.cycleMatroid H) :=
  (cycleMatroid_def G).symm ▸ (cycleMatroid_def H).symm ▸ (isoToGraphIso e).cycleMatroidIso

/-- Underlying edge-set action of `SimpleGraph.Iso.cycleMatroidIso`. -/
@[simp] theorem Iso.coe_cycleMatroidIso_toEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : (PaperLib.SimpleGraph.cycleMatroid G).E) :
    (e.cycleMatroidIso.toEquiv x : Sym2 W) = Sym2.map e x.val := by
  refine (eq_ndrec_matroid_iso_toEquiv (cycleMatroid_def G).symm (cycleMatroid_def H).symm
    (isoToGraphIso e).cycleMatroidIso x).trans ?_
  rw [Graph.Iso.coe_cycleMatroidIso_toEquiv_apply]; rfl

end CycleMatroidAPI

section ChromaticAndAcyclicBridge

variable {V : Type u}

private noncomputable def contractEdgeConnectedComponentEquiv {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : (G.contractEdge s(u, v)).ConnectedComponent ≃ G.ConnectedComponent := by
  let π := contractProj s(u, v)
  have hrel : ∀ {a b : V}, π a = π b → G.Reachable a b := fun h ↦ by
    rcases contractProj_eq_iff.mp h with rfl | hpair
    · exact .refl _
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [huv.reachable, huv.symm.reachable]
  have hp_reach : ∀ {c₁ c₂ : Quotient (edgeSetoid s(u, v))},
      (G.contractEdge s(u, v)).Walk c₁ c₂ → G.Reachable c₁.out c₂.out := fun p ↦ by
    induction p with
    | nil => exact .refl _
    | @cons c₁ c₂ _ hadj _ ih =>
      obtain ⟨_, x, y, hxy, hx, hy⟩ := contractEdge_adj_iff.mp hadj
      exact ((hrel ((Quotient.out_eq c₁).trans hx.symm)).trans
        (hxy.reachable.trans (hrel (hy.trans (Quotient.out_eq c₂).symm)))).trans ih
  have hpush : ∀ {a b : V}, G.Reachable a b →
      (G.contractEdge s(u, v)).Reachable (π a) (π b) := by
    classical
    intro a b ⟨p⟩; induction p with
    | nil => exact .refl _
    | @cons a b _ hab _ ih =>
      by_cases heq : π a = π b
      · rwa [heq]
      · exact (Adj.reachable (contractEdge_adj_iff.mpr ⟨heq, a, b, hab, rfl, rfl⟩)).trans ih
  let qToCC : Quotient (edgeSetoid s(u, v)) → G.ConnectedComponent :=
    Quotient.lift G.connectedComponentMk fun _ _ h ↦
      ConnectedComponent.sound (hrel (Quotient.sound h))
  refine ⟨ConnectedComponent.lift qToCC fun c₁ c₂ p _ ↦ by
      rw [show qToCC c₁ = G.connectedComponentMk c₁.out from by
          nth_rw 1 [← Quotient.out_eq c₁]; rfl,
        show qToCC c₂ = G.connectedComponentMk c₂.out from by
          nth_rw 1 [← Quotient.out_eq c₂]; rfl]
      exact ConnectedComponent.sound (hp_reach p),
    ConnectedComponent.lift (fun x ↦ (G.contractEdge s(u, v)).connectedComponentMk (π x))
      fun _ _ p _ ↦ ConnectedComponent.sound (hpush p.reachable),
    fun C ↦ C.ind fun c ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rfl,
    fun C ↦ C.ind fun _ ↦ rfl⟩

private lemma natCard_connectedComponent_contractEdge {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    Nat.card (G.contractEdge s(u, v)).ConnectedComponent = Nat.card G.ConnectedComponent :=
  Nat.card_congr (contractEdgeConnectedComponentEquiv huv)

private lemma natCard_connectedComponent_deleteEdges [Finite V] {G : SimpleGraph V} {e : Sym2 V} :
    ((PaperLib.SimpleGraph.cycleMatroid G).IsColoop e →
      Nat.card (G.deleteEdges {e}).ConnectedComponent = Nat.card G.ConnectedComponent + 1) ∧
    (¬ (PaperLib.SimpleGraph.cycleMatroid G).IsColoop e →
      Nat.card (G.deleteEdges {e}).ConnectedComponent = Nat.card G.ConnectedComponent) := by
  have h1 := G.cycleMatroid_rank_add_natCard_connectedComponent
  have h2 := (G.deleteEdges {e}).cycleMatroid_rank_add_natCard_connectedComponent
  rw [cycleMatroid_deleteEdges] at h2; refine ⟨fun hc ↦ ?_, fun hnc ↦ ?_⟩
  · rw [← hc.deleteElem_rank_add_one_eq] at h1; omega
  · rw [← Matroid.deleteElem_rank_eq_of_not_isColoop hnc] at h1; omega

/-- **Contraction invariance of `Matroid.charPoly` across simple-graph contraction**: for any
edge `e ∈ G.edgeSet` of a finite simple graph `G`,
`(G.contractEdge e).cycleMatroid.charPoly = (G.cycleMatroid ／ {e}).charPoly`. -/
theorem cycleMatroid_contractEdge_charPoly [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    (PaperLib.SimpleGraph.cycleMatroid (G.contractEdge e)).charPoly =
      ((PaperLib.SimpleGraph.cycleMatroid G) ／ {e}).charPoly := by
  classical
  induction e with | mk u v =>
  let e : Sym2 V := s(u, v); let G0 := Graph.ofSimpleGraph G
  let H := G0.contractEdges {e}; let G' := G.contractEdge e
  have hreach_iff : ∀ {x y : V}, (G0.restrict {e}).Reachable x y ↔ x = y ∨ s(x, y) = e := by
    intro x y; constructor
    · intro h; obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp h; clear h; induction w with
      | nil => exact Or.inl rfl
      | @cons a b _ f hf _ ih =>
        rw [Graph.restrict_isLink, Set.mem_singleton_iff, Graph.ofSimpleGraph_isLink] at hf
        rcases hf with ⟨rfl, hab, _⟩; rcases ih with rfl | hby
        · exact Or.inr hab.symm
        · rcases Sym2.eq_iff.mp (hab.symm.trans hby.symm) with ⟨h1, _⟩ | ⟨h1, _⟩
          exacts [Or.inr (h1 ▸ hby), Or.inl h1]
    · rintro (rfl | hxy)
      · exact Graph.Reachable.refl (by simp [G0])
      · exact Graph.IsLink.reachable (e := e)
          (by rw [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hxy.symm, he⟩)
  have hproj_iff : ∀ {x y : V}, G0.contractProj {e} x = G0.contractProj {e} y ↔
      contractProj e x = contractProj e y := fun {x y} ↦ by
    rw [G0.contractProj_eq_iff_reachable_restrict (by simp [G0]), contractProj_eq_iff, hreach_iff]
  let liftQ : Quotient (edgeSetoid e) → Quotient (G0.contractSetoid {e}) :=
    Quotient.lift (G0.contractProj {e}) fun _ _ h ↦
      hproj_iff.mpr (contractProj_def e ▸ Quotient.sound h)
  have hliftQ_apply : ∀ x : V, liftQ (contractProj e x) = G0.contractProj {e} x := fun x ↦ by
    rw [contractProj_def]; rfl
  have hliftQ_inj : Function.Injective liftQ := Quotient.ind₂ fun _ _ h ↦
    contractProj_def e ▸ hproj_iff.mp h
  have hV_H : V(H) = Set.range liftQ := by
    ext c; rw [Graph.vertexSet_contractEdges, Graph.vertexSet_ofSimpleGraph, image_univ]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨contractProj e x, by rw [hliftQ_apply, hx]⟩, fun ⟨d, hd⟩ ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep d
      exact ⟨x, by rw [← hd]; exact (hliftQ_apply x).symm⟩⟩
  have hE_H : E(H) = G.edgeSet \ {e} := by
    rw [Graph.edgeSet_contractEdges, Graph.edgeSet_ofSimpleGraph]
  have hnot_loop : ∀ f c, ¬ H.IsLoopAt f c := fun f c hc ↦ by
    rw [← Graph.isLink_self_iff, Graph.contractEdges_isLink] at hc
    obtain ⟨x, y, hxy, hf, hx, hy⟩ := hc; rw [Graph.ofSimpleGraph_isLink] at hxy
    rcases contractProj_eq_iff.mp (hproj_iff.mp (hx.trans hy.symm)) with rfl | hpair
    · exact G.ne_of_adj (G.mem_edgeSet.mp (hxy.1 ▸ hxy.2)) rfl
    · exact hf (Set.mem_singleton_iff.mpr (hxy.1.trans hpair))
  have hlink_H (f : Sym2 V) (a b : Quotient (G0.contractSetoid {e})) :
      H.IsLink f a b ↔ f ∈ E(H) ∧ ∃ x y, G.Adj x y ∧ f = s(x, y) ∧
        G0.contractProj {e} x = a ∧ G0.contractProj {e} y = b := by
    rw [Graph.contractEdges_isLink, hE_H]
    simp only [Graph.ofSimpleGraph_isLink, G0, mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, y, ⟨h1, h2⟩, hf, hx, hy⟩ ↦
        ⟨⟨h2, hf⟩, x, y, G.mem_edgeSet.mp (h1 ▸ h2), h1, hx, hy⟩,
      fun ⟨⟨_, hf⟩, x, y, hxy, h1, hx, hy⟩ ↦ ⟨x, y, ⟨h1, h1 ▸ G.mem_edgeSet.mpr hxy⟩, hf, hx, hy⟩⟩
  have hex (p : G'.edgeSet) :
      ∃ x y : V, G.Adj x y ∧ s(contractProj e x, contractProj e y) = p.val := by
    obtain ⟨s, hs⟩ := p; induction s with | mk d₁ d₂ =>
      obtain ⟨_, x, y, hxy, rfl, rfl⟩ :=
        contractEdge_adj_iff.mp (G'.mem_edgeSet.mp ((Graph.edgeSet_ofSimpleGraph G').subset hs))
      exact ⟨x, y, hxy, rfl⟩
  let edgeOf (p : G'.edgeSet) : Sym2 V := s((hex p).choose, (hex p).choose_spec.choose)
  have hedgeOf_spec (p : G'.edgeSet) : edgeOf p ∈ E(H) ∧
      ∀ d₁ d₂, H.IsLink (edgeOf p) (liftQ d₁) (liftQ d₂) ↔ s(d₁, d₂) = p.val := by
    let x := (hex p).choose; let y := (hex p).choose_spec.choose
    have hxy := (hex p).choose_spec.choose_spec.1; have hp_eq := (hex p).choose_spec.choose_spec.2
    have hne : contractProj e x ≠ contractProj e y :=
      (contractEdge_adj_iff.mp (G'.mem_edgeSet.mp (hp_eq.symm ▸ p.property))).1
    have hmem : edgeOf p ∈ E(H) := by
      rw [hE_H]; exact ⟨G.mem_edgeSet.mpr hxy, fun h ↦ hne (contractProj_eq_iff.mpr (Or.inr h))⟩
    refine ⟨hmem, fun a₁ a₂ ↦ ?_⟩; rw [hlink_H]; constructor
    · rintro ⟨_, x', y', _, heq, ha₁, ha₂⟩
      rw [← hliftQ_apply x'] at ha₁; rw [← hliftQ_apply y'] at ha₂
      rw [← hliftQ_inj ha₁, ← hliftQ_inj ha₂, ← hp_eq]
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
    · intro hq; rw [← hp_eq, Sym2.eq_iff] at hq; rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hmem, x, y, hxy, rfl, (hliftQ_apply x).symm.trans (congrArg liftQ h1.symm),
          (hliftQ_apply y).symm.trans (congrArg liftQ h2.symm)⟩
      · exact ⟨hmem, y, x, hxy.symm, Sym2.eq_swap,
          (hliftQ_apply y).symm.trans (congrArg liftQ h1.symm),
          (hliftQ_apply x).symm.trans (congrArg liftQ h2.symm)⟩
  let T : Set (Sym2 V) := Set.range edgeOf
  have hT_sub : T ⊆ E(H) := by rintro _ ⟨p, rfl⟩; exact (hedgeOf_spec p).1
  have hedgeOf_inj : Function.Injective edgeOf := fun p₁ p₂ heq ↦ by
    let x := (hex p₁).choose; let y := (hex p₁).choose_spec.choose
    have h1 := ((hedgeOf_spec p₁).2 (contractProj e x) (contractProj e y)).mpr
      (hex p₁).choose_spec.choose_spec.2
    rw [heq] at h1; exact Subtype.ext ((hex p₁).choose_spec.choose_spec.2.symm.trans
      (((hedgeOf_spec p₂).2 _ _).mp h1))
  let toEdge : E(Graph.ofSimpleGraph G') → G'.edgeSet :=
    fun p ↦ ⟨p.val, (Graph.edgeSet_ofSimpleGraph G').subset p.property⟩
  let ofEdge : G'.edgeSet → E(Graph.ofSimpleGraph G') :=
    fun p ↦ ⟨p.val, (Graph.edgeSet_ofSimpleGraph G').superset p.property⟩
  have hV_res : V(H.restrict T) = Set.range liftQ := (H.vertexSet_restrict T).trans hV_H
  have hE_res : E(H.restrict T) = T :=
    (H.edgeSet_restrict T).trans (inter_eq_self_of_subset_right hT_sub)
  have hm_vert : ∀ d : V(Graph.ofSimpleGraph G'), liftQ d.val ∈ V(H.restrict T) :=
    fun d ↦ hV_res.symm ▸ ⟨d.val, rfl⟩
  have hm_rng : ∀ c : V(H.restrict T), c.val ∈ Set.range liftQ := fun c ↦ hV_res ▸ c.property
  have hm_edge : ∀ p : E(Graph.ofSimpleGraph G'), edgeOf (toEdge p) ∈ E(H.restrict T) :=
    fun p ↦ hE_res.symm ▸ ⟨toEdge p, rfl⟩
  have hm_T : ∀ f : E(H.restrict T), f.val ∈ T :=
    fun f ↦ ((H.edgeSet_restrict T).subset f.property).2
  have hIsoG' : Graph.Iso (Graph.ofSimpleGraph G') (H.restrict T) :=
    { vertexEquiv :=
        { toFun := fun d ↦ ⟨liftQ d.val, hm_vert d⟩
          invFun := fun c ↦
            ⟨(hm_rng c).choose, (Graph.vertexSet_ofSimpleGraph G').superset (mem_univ _)⟩
          left_inv := fun d ↦
            Subtype.ext <| hliftQ_inj (hm_rng ⟨liftQ d.val, hm_vert d⟩).choose_spec
          right_inv := fun c ↦ Subtype.ext (hm_rng c).choose_spec }
      edgeEquiv :=
        { toFun := fun p ↦ ⟨edgeOf (toEdge p), hm_edge p⟩
          invFun := fun f ↦ ofEdge (hm_T f).choose
          left_inv := fun p ↦ Subtype.ext <| congrArg Subtype.val <|
            hedgeOf_inj (hm_T ⟨edgeOf (toEdge p), hm_edge p⟩).choose_spec
          right_inv := fun f ↦ Subtype.ext (hm_T f).choose_spec }
      map_isLink_iff := fun p d₁ d₂ ↦ by
        rw [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink]
        change edgeOf (toEdge p) ∈ T ∧
          H.IsLink (edgeOf (toEdge p)) (liftQ d₁.val) (liftQ d₂.val) ↔ _
        rw [(hedgeOf_spec (toEdge p)).2 d₁.val d₂.val]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨h.symm, (toEdge p).property⟩,
          fun ⟨h, _⟩ ↦ ⟨⟨toEdge p, rfl⟩, h.symm⟩⟩ }
  have hcov : ∀ f ∈ H.cycleMatroid.E \ T, ∃ t ∈ T, H.cycleMatroid.IsCircuit {f, t} := by
    intro f ⟨hfE, hfT⟩; rw [Graph.cycleMatroid_ground] at hfE
    obtain ⟨x, y, hxy, hfxy⟩ : ∃ x y, G.Adj x y ∧ f = s(x, y) := by
      induction f with | mk a b => exact ⟨a, b, G.mem_edgeSet.mp (hE_H ▸ hfE).1, rfl⟩
    let c₁ := G0.contractProj {e} x; let c₂ := G0.contractProj {e} y
    have hfc1c2 : H.IsLink f c₁ c₂ := (hlink_H f c₁ c₂).mpr ⟨hfE, x, y, hxy, hfxy, rfl, rfl⟩
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hnot_loop f c₁ (Graph.isLink_self_iff.mp (h ▸ hfc1c2))
    let p : G'.edgeSet := ⟨s(contractProj e x, contractProj e y), G'.mem_edgeSet.mpr <|
      contractEdge_adj_iff.mpr ⟨fun h ↦ hc_ne (hproj_iff.mpr h), x, y, hxy, rfl, rfl⟩⟩
    have hft : f ≠ edgeOf p := fun h ↦ hfT (h ▸ ⟨p, rfl⟩)
    have htc2c1 : H.IsLink (edgeOf p) c₂ c₁ := by
      change H.IsLink (edgeOf p) (G0.contractProj {e} y) (G0.contractProj {e} x)
      rw [← hliftQ_apply x, ← hliftQ_apply y]
      exact ((hedgeOf_spec p).2 (contractProj e y) (contractProj e x)).mpr
        (by simp [p, Sym2.eq_swap])
    let w : H.Walk c₁ c₁ := Graph.Walk.cons f hfc1c2 htc2c1.toWalk
    refine ⟨edgeOf p, ⟨p, rfl⟩, Graph.cycleMatroid_isCircuit_iff.mpr
      ⟨c₁, by rw [hV_H]; exact ⟨contractProj e x, hliftQ_apply x⟩, w, ?_,
        by ext g; simp only [w, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk, List.mem_cons,
          List.not_mem_nil, or_false, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, eq_comm]⟩⟩
    rw [Graph.Walk.cons_isCycle_iff]; exact ⟨htc2c1.isPath_toWalk_iff.mpr hc_ne.symm, by simp [hft]⟩
  have : Finite E(H) := by rw [hE_H]; exact Set.Finite.to_subtype (Set.toFinite G.edgeSet).sdiff
  have hchar1 := Matroid.charPoly_restrict_eq_of_forall_isCircuit_pair
    (by rwa [Graph.cycleMatroid_ground]) hcov
  rw [cycleMatroid_def, cycleMatroid_def, hIsoG'.cycleMatroidIso.charPoly_eq,
    Graph.cycleMatroid_restrict hT_sub, ← hchar1, Graph.cycleMatroid_contractEdges]

private lemma chromaticPolynomial_eq_X_pow_mul_aux :
    ∀ (m : ℕ) {V : Type u} [Finite V] (G : SimpleGraph V), G.edgeSet.ncard ≤ m →
      (PaperLib.Combinatorics.chromaticPolynomial G) =
        Polynomial.X ^ Nat.card G.ConnectedComponent * (PaperLib.SimpleGraph.cycleMatroid
          G).charPoly := by
  intro m; induction m with
  | zero =>
    intro V _ G hm
    have hemp : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite G.edgeSet)).mp (by omega)
    have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      exact fun huv ↦ Set.eq_empty_iff_forall_notMem.mp hemp s(u, v) (G.mem_edgeSet.mpr huv)
    subst hbot
    have hM : (PaperLib.SimpleGraph.cycleMatroid (⊥ : SimpleGraph V)) = Matroid.emptyOn (Sym2 V) :=
      Matroid.ground_eq_empty_iff.mp (by simp)
    have hcard : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
      rw [← Graph.componentCount_ofSimpleGraph,
        show Graph.ofSimpleGraph (⊥ : SimpleGraph V) = Graph.noEdge Set.univ (Sym2 V) by
          ext <;> simp, Graph.componentCount_noEdge, Set.ncard_univ]
    rw [chromaticPolynomial_bot_natCard, hM, Matroid.emptyOn_charPoly, mul_one, hcard]
  | succ m ih =>
    intro V _ G hm
    rcases G.edgeSet.eq_empty_or_nonempty with hemp | ⟨e, he⟩
    · exact ih G (by simp [hemp])
    · induction e with | mk u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hdel_le : (G.deleteEdges {s(u, v)}).edgeSet.ncard ≤ m := by
        rw [edgeSet_deleteEdges]
        have := Set.ncard_sdiff_singleton_add_one he (Set.toFinite G.edgeSet); omega
      have hcon_le : (G.contractEdge s(u, v)).edgeSet.ncard ≤ m := by
        have := huv.ncard_edgeSet_contractEdge_add_one_le; omega
      have ih_del := ih (G.deleteEdges {s(u, v)}) hdel_le
      have ih_con := ih (G.contractEdge s(u, v)) hcon_le
      rw [cycleMatroid_deleteEdges] at ih_del
      rw [cycleMatroid_contractEdge_charPoly he,
        natCard_connectedComponent_contractEdge huv] at ih_con
      rw [huv.chromaticPolynomial_eq_deleteEdges_sub_contractEdge, ih_del, ih_con]
      obtain ⟨hc_cc, hnc_cc⟩ := natCard_connectedComponent_deleteEdges (G := G) (e := s(u, v))
      by_cases hc : (PaperLib.SimpleGraph.cycleMatroid G).IsColoop s(u, v)
      · rw [hc_cc hc,
          Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hc),
          hc.charPoly_eq,
          Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hc), pow_succ]
        ring
      · rw [hnc_cc hc, Matroid.charPoly_eq_sub_of_not_isLoop_of_not_isColoop
          (by simpa [PaperLib.SimpleGraph.cycleMatroid_ground] using he)
          (@Matroid.not_isLoop _ (PaperLib.SimpleGraph.cycleMatroid G) G.cycleMatroid_loopless s(u,
            v)) hc]; ring

/-- **Chromatic-Characteristic Bridge**: for any simple graph `G` on a finite vertex type `V`,
`G.chromaticPolynomial = Polynomial.X ^ Nat.card G.ConnectedComponent * G.cycleMatroid.charPoly`. -/
theorem chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      Polynomial.X ^ Nat.card G.ConnectedComponent * (PaperLib.SimpleGraph.cycleMatroid G).charPoly
        :=
  chromaticPolynomial_eq_X_pow_mul_aux G.edgeSet.ncard G le_rfl

/-- `Fintype.card` version of
`SimpleGraph.chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly`. -/
theorem chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly_fintype [Finite V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      Polynomial.X ^ Fintype.card G.ConnectedComponent * (PaperLib.SimpleGraph.cycleMatroid
        G).charPoly := by
  rw [← Nat.card_eq_fintype_card, chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly]

/-- Expressing `G.chromaticPolynomial` directly in terms of `G.cycleMatroid.tuttePoly`. -/
theorem chromaticPolynomial_eq_X_pow_mul_neg_one_pow_tuttePoly [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      Polynomial.X ^ Nat.card G.ConnectedComponent * (-1 : Polynomial ℤ) ^
        (PaperLib.SimpleGraph.cycleMatroid G).rank *
        MvPolynomial.aeval ![1 - Polynomial.X, 0] (PaperLib.SimpleGraph.cycleMatroid G).tuttePoly :=
          by
  rw [chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly, Matroid.charPoly_eq_aeval_tuttePoly,
    mul_assoc]

/-- **Tutte Specialization for Acyclic Orientations**: for any simple graph `G` on a finite vertex
type `V`, `(G.acyclicOrientationCount : ℤ) = MvPolynomial.eval ![2, 0] G.cycleMatroid.tuttePoly`. -/
theorem acyclicOrientationCount_eq_eval_two_zero_tuttePoly [Finite V] (G : SimpleGraph V) :
    (G.acyclicOrientationCount : ℤ) = MvPolynomial.eval ![2, 0] (PaperLib.SimpleGraph.cycleMatroid
      G).tuttePoly := by
  rw [acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard,
    chromaticPolynomial_eq_X_pow_mul_neg_one_pow_tuttePoly]
  have hev : (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)]
      (PaperLib.SimpleGraph.cycleMatroid G).tuttePoly).eval (-1) = MvPolynomial.eval ![2,
        0] (PaperLib.SimpleGraph.cycleMatroid G).tuttePoly := by
    have hhom : (Polynomial.evalRingHom (-1 : ℤ)).comp
        (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)]).toRingHom =
        MvPolynomial.eval ![2, 0] :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ by fin_cases i <;> norm_num
    simpa using RingHom.congr_fun hhom (PaperLib.SimpleGraph.cycleMatroid G).tuttePoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_neg,
    Polynomial.eval_one, hev]
  calc (-1 : ℤ) ^ Nat.card V * ((-1 : ℤ) ^ Nat.card G.ConnectedComponent *
          (-1 : ℤ) ^ (PaperLib.SimpleGraph.cycleMatroid G).rank * MvPolynomial.eval ![2,
            0] (PaperLib.SimpleGraph.cycleMatroid G).tuttePoly)
      = (-1 : ℤ) ^ (Nat.card V + ((PaperLib.SimpleGraph.cycleMatroid G).rank
        + Nat.card G.ConnectedComponent)) *
          MvPolynomial.eval ![2, 0] (PaperLib.SimpleGraph.cycleMatroid G).tuttePoly := by
            rw [pow_add, pow_add]; ring
    _ = MvPolynomial.eval ![2, 0] (PaperLib.SimpleGraph.cycleMatroid G).tuttePoly := by
          rw [G.cycleMatroid_rank_add_natCard_connectedComponent, ← two_mul, pow_mul]; norm_num

end ChromaticAndAcyclicBridge

end SimpleGraph

namespace Graph

section FlowBridge

variable {α : Type u} {β : Type v} {A : Type w}

private theorem flowCount_eq_genTutteEval_aux [AddCommGroup A] [Fintype A] :
    ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite E(G)], E(G).ncard = n →
      (G.flowCount A : ℤ) =
        G.cycleMatroid.genTutteEval (-1) 1 0 ((Fintype.card A : ℤ) - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α G _ hn
    by_cases hE : E(G) = ∅
    · have hM : G.cycleMatroid = Matroid.emptyOn β :=
        Matroid.ground_eq_empty_iff.mp (by rw [cycleMatroid_ground, hE])
      rw [flowCount_eq_one_of_edgeSet_empty hE A, hM, Matroid.emptyOn_genTutteEval]; rfl
    · obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hE
      have heM : e ∈ G.cycleMatroid.E := by rwa [cycleMatroid_ground]
      have hdel_lt : E(G.deleteEdges {e}).ncard < n := by
        rw [edgeSet_deleteEdges, ← hn]
        exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
      by_cases hl : G.cycleMatroid.IsLoop e
      · obtain ⟨_, hloop⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp hl
        rw [flowCount_deleteEdges_isLoopAt hloop A, Nat.cast_mul, Nat.cast_sub Fintype.card_pos,
          Nat.cast_one, ih _ hdel_lt (G.deleteEdges {e}) rfl, cycleMatroid_deleteEdges,
          hl.genTutteEval_eq]
      · by_cases hc : G.cycleMatroid.IsColoop e
        · rw [flowCount_eq_zero_of_cycleMatroid_isColoop hc A, hc.genTutteEval_eq, zero_mul,
            Nat.cast_zero]
        · obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
          have huv : u ≠ v := fun h ↦ hl (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr
            ⟨u, isLink_self_iff.mp (h ▸ hlink)⟩)
          have hcon_lt : E(G.contractEdges {e}).ncard < n := by
            rw [edgeSet_contractEdges, ← hn]
            exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
          have hflow_eq : (G.flowCount A : ℤ) = (-1 : ℤ) * ((G.deleteEdges {e}).flowCount A : ℤ) +
              1 * ((G.contractEdges {e}).flowCount A : ℤ) := by
            have hfc := flowCount_contractEdges_eq_add_deleteEdges hlink huv A; zify at hfc; omega
          rw [hflow_eq, ih _ hdel_lt (G.deleteEdges {e}) rfl,
            ih _ hcon_lt (G.contractEdges {e}) rfl, cycleMatroid_deleteEdges,
            cycleMatroid_contractEdges,
            Matroid.genTutteEval_eq_add_of_not_isLoop_of_not_isColoop heM hl hc]

/-- **Generalized Tutte Formula for Group Flows**: for any finite-edge multigraph `G` and finite
abelian group `A`,
`(G.flowCount A : ℤ) = G.cycleMatroid.genTutteEval (-1) 1 0 ((Fintype.card A : ℤ) - 1)`. -/
theorem flowCount_eq_genTutteEval (G : Graph α β) [Finite E(G)] (A : Type w)
    [AddCommGroup A] [Fintype A] :
    (G.flowCount A : ℤ) = G.cycleMatroid.genTutteEval (-1) 1 0 ((Fintype.card A : ℤ) - 1) :=
  flowCount_eq_genTutteEval_aux E(G).ncard G rfl

/-- **Tutte Polynomial Specialization for Nowhere-Zero Flows**: for any finite-edge multigraph `G`
and finite abelian group `A`,
`(G.flowCount A : ℤ) = (-1) ^ G.cycleMatroid.nullity G.cycleMatroid.E *
  MvPolynomial.eval ![0, 1 - (Fintype.card A : ℤ)] G.cycleMatroid.tuttePoly`. -/
theorem flowCount_eq_neg_one_pow_mul_eval_tuttePoly (G : Graph α β) [Finite E(G)] (A : Type w)
    [AddCommGroup A] [Fintype A] :
    (G.flowCount A : ℤ) = (-1 : ℤ) ^ G.cycleMatroid.nullity G.cycleMatroid.E *
      MvPolynomial.eval ![0, 1 - (Fintype.card A : ℤ)] G.cycleMatroid.tuttePoly := by
  have h := Matroid.genTutteEval_mul_eq_aeval_tuttePoly (M := G.cycleMatroid) (-1 : ℤ) 1 0
    (1 - (Fintype.card A : ℤ))
  rw [one_mul, one_pow, mul_one,
    show (-1 : ℤ) * (1 - (Fintype.card A : ℤ)) = (Fintype.card A : ℤ) - 1 by ring] at h
  rw [flowCount_eq_genTutteEval, h]; rfl

/-- **Flow--Bond Characteristic Bridge**: for any finite-edge multigraph `G` and finite abelian
group `A`, `(G.flowCount A : ℤ) = G.bondMatroid.charPoly.eval (Fintype.card A : ℤ)`. -/
theorem flowCount_eq_bondMatroid_charPoly_eval (G : Graph α β) [Finite E(G)] (A : Type w)
    [AddCommGroup A] [Fintype A] :
    (G.flowCount A : ℤ) = G.bondMatroid.charPoly.eval (Fintype.card A : ℤ) := by
  rw [flowCount_eq_neg_one_pow_mul_eval_tuttePoly, bondMatroid_def,
    Matroid.charPoly_eq_aeval_tuttePoly]
  have hnull : G.cycleMatroid.nullity G.cycleMatroid.E = G.cycleMatroid✶.rank := by
    have := G.cycleMatroid.rank_add_dual_rank
    have hrk := G.cycleMatroid.rk_add_nullity (X := G.cycleMatroid.E)
      (by rw [inter_self]; exact G.cycleMatroid.ground_finite)
    rw [inter_self, Matroid.rk_ground] at hrk; omega
  have hev : (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)]
      G.cycleMatroid✶.tuttePoly).eval (Fintype.card A : ℤ) =
      MvPolynomial.eval ![0, 1 - (Fintype.card A : ℤ)] G.cycleMatroid.tuttePoly := by
    rw [Matroid.dual_tuttePoly, MvPolynomial.aeval_rename]
    have hhom : (Polynomial.evalRingHom (Fintype.card A : ℤ)).comp
        (MvPolynomial.aeval ((![1 - Polynomial.X, (0 : Polynomial ℤ)]) ∘
          Equiv.swap (0 : Fin 2) 1)).toRingHom =
        MvPolynomial.eval ![0, 1 - (Fintype.card A : ℤ)] :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ by fin_cases i <;> simp
    simpa using RingHom.congr_fun hhom G.cycleMatroid.tuttePoly
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, hnull,
    hev]

end FlowBridge

end Graph

namespace SimpleGraph

section Witnesses

private def k3EdgeOfFin : Fin 3 → Sym2 (Fin 3)
  | 0 => s(1, 2) | 1 => s(0, 2) | 2 => s(0, 1)

private def k3EdgeEquiv : Fin 3 ≃ ((⊤ : SimpleGraph (Fin 3)).edgeSet) where
  toFun i := ⟨k3EdgeOfFin i, by fin_cases i <;> decide⟩
  invFun e := if e.val = s(1, 2) then 0 else if e.val = s(0, 2) then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv e := by
    obtain ⟨s, hs⟩ := e; induction s with | mk a b =>
      have hab : a ≠ b := by simpa [mem_edgeSet] using hs
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact Subtype.ext (by simp [k3EdgeOfFin])

/-- The cycle matroid of `K_3` (`⊤ : SimpleGraph (Fin 3)`) is isomorphic to `unif 2 3`. -/
theorem k3_cycleMatroid_isIso_unif_two_three :
    (PaperLib.SimpleGraph.cycleMatroid (⊤ : SimpleGraph (Fin 3))).IsIso (Matroid.unif 2 3) := by
  let K₃ : SimpleGraph (Fin 3) := ⊤; let G₃ := Graph.ofSimpleGraph K₃
  have hC₃ : (PaperLib.SimpleGraph.cycleMatroid K₃).IsCircuit K₃.edgeSet := by
    rw [cycleMatroid_def, Graph.cycleMatroid_isCircuit_iff]
    have h01 : G₃.IsLink s(0, 1) 0 1 := by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
    have h12 : G₃.IsLink s(1, 2) 1 2 := by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
    have h20 : G₃.IsLink s(2, 0) 2 0 := by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
    let w : G₃.Walk 0 0 := Graph.Walk.cons s(0, 1) h01 (Graph.Walk.cons s(1, 2) h12 h20.toWalk)
    refine ⟨0, Graph.vertexSet_ofSimpleGraph K₃ ▸ Set.mem_univ 0, w, ?_, ?_⟩
    · rw [Graph.Walk.cons_isCycle_iff]
      exact ⟨(Graph.Walk.isPath_cons _ _ _).mpr ⟨h20.isPath_toWalk_iff.mpr (by decide), by simp⟩,
        by simp⟩
    · ext f; induction f with | mk a b =>
        fin_cases a <;> fin_cases b <;> simp only [w, Graph.Walk.edges_cons,
          Graph.IsLink.edges_toWalk, List.mem_cons, mem_ofPred_eq] <;> decide
  have hE_card : K₃.edgeSet.encard = 3 := by
    have hfin := Set.toFinite K₃.edgeSet; rw [hfin.encard_eq_coe_toFinset_card]
    have hc : hfin.toFinset.card = 3 := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr <|
        (Equiv.subtypeEquivRight (fun x ↦ hfin.mem_toFinset)).trans k3EdgeEquiv.symm
    rw [hc]; norm_num
  let hground : (PaperLib.SimpleGraph.cycleMatroid K₃).E ≃ (Matroid.unif 2 3).E :=
    ⟨fun x ↦ ⟨k3EdgeEquiv.symm ⟨x.val, PaperLib.SimpleGraph.cycleMatroid_ground K₃ ▸ x.property⟩,
       (Matroid.unif_ground (k := 2) (n := 3)).symm ▸ trivial⟩,
     fun i ↦ ⟨(k3EdgeEquiv i.val).val, (PaperLib.SimpleGraph.cycleMatroid_ground K₃).symm ▸
         (k3EdgeEquiv i.val).property⟩,
     fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  refine ⟨Matroid.Iso.ofForallIndep hground fun I ↦ ?_⟩; let I₀ : Set (Sym2 (Fin 3)) := (↑) '' I
  have hI₀_sub : I₀ ⊆ K₃.edgeSet := by
      rintro _ ⟨x, _, rfl⟩; exact PaperLib.SimpleGraph.cycleMatroid_ground K₃ ▸ x.property
  have hcard : ((↑) '' (hground '' I) : Set (Fin 3)).encard = I₀.encard := by
    rw [Subtype.val_injective.encard_image, hground.injective.encard_image,
      ← Subtype.val_injective.encard_image]
  rw [Matroid.unif_indep_iff, hcard]
  refine ⟨fun hI ↦ by_contra fun hnot ↦ ?_, fun hle ↦ hC₃.ssubset_indep (ssubset_iff_subset_ne.mpr
    ⟨hI₀_sub, fun hEq ↦ not_le_of_gt (by norm_num : (2 : ℕ∞) < 3) (hE_card ▸ hEq ▸ hle)⟩)⟩
  have hEq_card : I₀.encard = K₃.edgeSet.encard := hE_card ▸ le_antisymm
    (hE_card ▸ encard_mono hI₀_sub) (Order.add_one_le_of_lt (lt_of_not_ge hnot))
  exact hC₃.not_indep (((Set.toFinite K₃.edgeSet).eq_of_subset_of_encard_le'
    hI₀_sub hEq_card.symm.le) ▸ hI)

/-- Concrete `K_3` witness connecting `cycleMatroid.tuttePoly`, `cycleMatroid.charPoly`,
`chromaticPolynomial`, and `acyclicOrientationCount`. -/
private theorem k3_tutte_chromatic_acyclic_witness :
    (PaperLib.SimpleGraph.cycleMatroid (⊤ : SimpleGraph (Fin 3))).tuttePoly =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      (PaperLib.SimpleGraph.cycleMatroid (⊤ : SimpleGraph (Fin 3))).charPoly = (Polynomial.X - 1) *
        (Polynomial.X - 2) ∧
      (PaperLib.Combinatorics.chromaticPolynomial (⊤ : SimpleGraph (Fin 3))) =
        Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) ∧
      ((⊤ : SimpleGraph (Fin 3)).acyclicOrientationCount : ℤ) = 6 := by
  obtain ⟨eIso⟩ := k3_cycleMatroid_isIso_unif_two_three
  have ht : (PaperLib.SimpleGraph.cycleMatroid (⊤ : SimpleGraph (Fin 3))).tuttePoly =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [eIso.tuttePoly_eq, Matroid.unif_tuttePoly_eq (by omega) (by omega),
      show Finset.Icc 1 2 = {1, 2} by decide, show 3 - 2 = 1 by omega, Finset.Icc_self,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]; norm_num; ring
  have hcp : (PaperLib.SimpleGraph.cycleMatroid (⊤ : SimpleGraph (Fin 3))).charPoly =
      (Polynomial.X - 1) * (Polynomial.X - 2) := by
    rw [Matroid.charPoly_eq_aeval_tuttePoly,
      show (PaperLib.SimpleGraph.cycleMatroid (⊤ : SimpleGraph (Fin 3))).rank = 2 by
      rw [eIso.rank_eq, Matroid.unif_rank_eq]; norm_num, ht]
    simp only [map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hcomp : Nat.card (⊤ : SimpleGraph (Fin 3)).ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨(⊤ : SimpleGraph (Fin 3)).connectedComponentMk 0,
      fun C ↦ C.ind fun x ↦
        ConnectedComponent.sound ((connected_top (V := Fin 3)).preconnected x 0)⟩
  refine ⟨ht, hcp, ?_, ?_⟩
  · rw [chromaticPolynomial_eq_X_pow_mul_cycleMatroid_charPoly, hcomp, pow_one, hcp]; ring
  · rw [acyclicOrientationCount_eq_eval_two_zero_tuttePoly, ht]; norm_num

end Witnesses

end SimpleGraph

namespace Graph

section Witnesses

/-- Concrete `K_3` flow-counting witness over `ZMod 3`. -/
private theorem k3_flowCount_zmod_three_witness :
    let K₃ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    K₃.flowCount (ZMod 3) = 2 ∧ K₃.bondMatroid.charPoly = Polynomial.X - 1 ∧
      K₃.cycleMatroid.nullity K₃.cycleMatroid.E = 1 := by
  dsimp only; let K₃ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  obtain ⟨eIso⟩ := SimpleGraph.k3_cycleMatroid_isIso_unif_two_three
  have hB_iso : K₃.bondMatroid.Iso (Matroid.unif 1 3) := by
    rw [bondMatroid_def, ← Matroid.unif_dual_eq (k := 2) (n := 3) (by omega)]
    exact ((SimpleGraph.cycleMatroid_def (⊤ : SimpleGraph (Fin 3))) ▸ eIso).dual
  have hB_tutte : K₃.bondMatroid.tuttePoly =
      MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 + MvPolynomial.X 0 := by
    rw [hB_iso.tuttePoly_eq, Matroid.unif_tuttePoly_eq (by omega) (by omega),
      show Finset.Icc 1 2 = {1, 2} by decide, show 3 - 1 = 2 by omega, Finset.Icc_self,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]; norm_num; ring
  have hB_rk : K₃.bondMatroid.rank = 1 := by rw [hB_iso.rank_eq, Matroid.unif_rank_eq]; norm_num
  have hB_cp : K₃.bondMatroid.charPoly = Polynomial.X - 1 := by
    rw [Matroid.charPoly_eq_aeval_tuttePoly, hB_rk, hB_tutte]
    simp only [map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hnull : K₃.cycleMatroid.nullity K₃.cycleMatroid.E = 1 := by
    have := K₃.cycleMatroid.rank_add_dual_rank
    have hrk := K₃.cycleMatroid.rk_add_nullity (X := K₃.cycleMatroid.E)
      (by rw [inter_self]; exact K₃.cycleMatroid.ground_finite)
    rw [inter_self, Matroid.rk_ground] at hrk; rw [← bondMatroid_def, hB_rk] at *; omega
  exact ⟨Nat.cast_injective (R := ℤ) (by
    rw [flowCount_eq_bondMatroid_charPoly_eval, hB_cp]; simp [ZMod.card]), hB_cp, hnull⟩

end Witnesses

end Graph
