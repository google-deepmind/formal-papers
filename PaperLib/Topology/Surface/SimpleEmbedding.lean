module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CellularDecomposition
public import PaperLib.Topology.Surface.PolygonalModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Graph.Serre.Iso

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Cellular Surface Embeddings of Simple Graphs and Discharging Foundations

Combinatorial surface embeddings of simple graphs on canonical `TauCeti.SurfaceModel` and
`TauCeti.SerreGraph` carriers, local corner and triangular-face incidence bounds, weighted Euler
threshold identities in `ℤ` and `ℝ`, general discharging charge conservation, and verified
complete-graph triangulations ($K_3, K_4, K_6, K_7, K_9$).

## Main declarations

- `TauCeti.SerreGraph.Iso.vertexDegree_eq`, `natCard_V_eq`, `natCard_E_eq`,
  `natCard_geomEdge_eq` (extending `TauCeti.SerreGraph.Iso`).
- `SimpleGraph.Iso.toSerreGraphIso`, `SimpleGraph.toSerreGraph_vertexDegree`,
  `SimpleGraph.toSerreGraph_loopless`, `SimpleGraph.toSerreGraph_simple`,
  `SimpleGraph.toSerreGraph_connected_iff`.
- `TauCeti.SurfaceModel.transportGraph`, `TauCeti.SurfaceModel.reindexFace`.
- `SimpleGraph.HasClosedSurfaceEmbedding`, `hasClosedSurfaceEmbedding_of_surfaceModel`,
  `hasClosedSurfaceEmbedding_iff_exists_graph_eq`, `Iso.hasClosedSurfaceEmbedding_iff`,
  `HasClosedSurfaceEmbedding.finite`, `HasClosedSurfaceEmbedding.connected`,
  `not_hasClosedSurfaceEmbedding_bot_fin2`.
- `TauCeti.SurfaceModel.two_le_sides`, `three_le_sides_of_two_le_vertexDegree`,
  `three_le_sides_of_three_le_natCard_V`, `pairwise_ne_of_sides_eq_three`,
  `SimpleGraph.exists_ordered_vertices_of_sides_eq_three`, `cornersAt`,
  `IsClosed.natCard_cornersAt_eq_vertexDegree`, `incidentThreeFaces`,
  `IsClosed.ncard_incidentThreeFaces_le_vertexDegree`, `edgeIncidentThreeFaces`,
  `mem_edgeIncidentThreeFaces_iff_exists_corners`, `IsClosed.ncard_edgeIncidentThreeFaces_le_two`,
  `IsClosed.ncard_commonThreeFaces_le_two`.
- `TauCeti.SurfaceModel.IsClosed.sum_vertexDegree_sub_six_add_sum_two_mul_sides_sub_six`,
  `sum_vertexDegree_sub_six_le`, `sum_vertexDegree_sub_six_add_sum_two_mul_sides_sub_six_real`,
  `sum_vertexDegree_sub_six_le_real`, `sum_vertexDegree_sub_four_add_sum_sides_sub_four`,
  `sum_vertexDegree_sub_four_add_sum_sides_sub_four_real`.
- `Finset.dischargedWeight`, `Finset.sum_dischargedWeight`, `Fintype.dischargedVertexWeight`,
  `Fintype.dischargedFaceWeight`, `Fintype.sum_dischargedVertexWeight_add_sum_dischargedFaceWeight`.
- `TauCeti.SurfaceModel.ofCompleteGraphTriangles`, `completeGraph3Sphere`, `completeGraph4Sphere`,
  `completeGraph6ProjectivePlane`, `not_isOrientable_completeGraph6ProjectivePlane`,
  `completeGraph7Torus`, `completeGraph9N5`, `hasClosedSurfaceEmbedding_completeGraph_fin3`,
  `hasClosedSurfaceEmbedding_completeGraph_fin4`, `hasClosedSurfaceEmbedding_completeGraph_fin6`,
  `hasClosedSurfaceEmbedding_completeGraph_fin7`, `hasClosedSurfaceEmbedding_completeGraph_fin9`,
  `SimpleGraph.exists_nontrivial_hasClosedSurfaceEmbedding_and_not`.
-/

@[expose] public section

universe u v w x y z u' v' w'

namespace TauCeti.SerreGraph

/-! ### Serre-graph isomorphism cardinalities and degree invariance -/

namespace Iso

variable {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}

theorem map_src_symm (φ : Γ.Iso Δ) (d : Δ.E) :
    Γ.src (φ.equivE.symm d) = φ.equivV.symm (Δ.src d) := φ.symm.map_src d

theorem map_rev_symm (φ : Γ.Iso Δ) (d : Δ.E) :
    φ.equivE.symm (Δ.rev d) = Γ.rev (φ.equivE.symm d) := φ.symm.map_rev d

theorem map_tgt_symm (φ : Γ.Iso Δ) (d : Δ.E) :
    Γ.tgt (φ.equivE.symm d) = φ.equivV.symm (Δ.tgt d) := φ.symm.map_tgt d

/-- Vertex degrees are preserved by a Serre-graph isomorphism. -/
theorem vertexDegree_eq (φ : Γ.Iso Δ) (v : Γ.V) :
    Δ.vertexDegree (φ.equivV v) = Γ.vertexDegree v := by
  rw [Δ.vertexDegree_def, Γ.vertexDegree_def]
  exact (Nat.card_congr
    { toFun := fun e : {e : Γ.E // Γ.src e = v} ↦
        ⟨φ.equivE e.val, (φ.map_src e.val).trans (congrArg φ.equivV e.property)⟩
      invFun := fun d : {d : Δ.E // Δ.src d = φ.equivV v} ↦
        ⟨φ.equivE.symm d.val,
          (φ.map_src_symm d.val).trans (by rw [d.property]; exact φ.equivV.symm_apply_apply v)⟩
      left_inv := fun e ↦ Subtype.ext (φ.equivE.symm_apply_apply e.val)
      right_inv := fun d ↦ Subtype.ext (φ.equivE.apply_symm_apply d.val) }).symm

theorem natCard_V_eq (φ : Γ.Iso Δ) : Nat.card Γ.V = Nat.card Δ.V := Nat.card_congr φ.equivV

theorem natCard_E_eq (φ : Γ.Iso Δ) : Nat.card Γ.E = Nat.card Δ.E := Nat.card_congr φ.equivE

theorem natCard_geomEdge_eq (φ : Γ.Iso Δ) : Nat.card Γ.GeomEdge = Nat.card Δ.GeomEdge :=
  Nat.card_congr φ.geomEdgeEquiv

end Iso
end TauCeti.SerreGraph

/-! ### SimpleGraph bridges to Serre graphs -/

namespace SimpleGraph
section ToSerreGraph

variable {V : Type u} {W : Type w}

/-- A simple-graph isomorphism induces an isomorphism of the associated Serre graphs. -/
def Iso.toSerreGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.toSerreGraph.Iso H.toSerreGraph where
  equivV := e.toEquiv
  equivE :=
    { toFun := fun d : G.Dart ↦ ⟨(e d.fst, e d.snd), e.map_adj_iff.2 d.adj⟩
      invFun := fun d : H.Dart ↦ ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.2 d.adj⟩
      left_inv := fun d ↦
        SimpleGraph.Dart.ext _ _ (Prod.ext (e.symm_apply_apply d.fst) (e.symm_apply_apply d.snd))
      right_inv := fun d ↦
        SimpleGraph.Dart.ext _ _ (Prod.ext (e.apply_symm_apply d.fst) (e.apply_symm_apply d.snd)) }
  map_src _ := rfl; map_rev _ := rfl

@[simp, grind =] theorem Iso.toSerreGraphIso_equivV {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : e.toSerreGraphIso.equivV = e.toEquiv := rfl

@[simp, grind =] theorem Iso.toSerreGraphIso_equivE_fst {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : G.Dart) : (e.toSerreGraphIso.equivE d).fst = e d.fst := rfl

@[simp, grind =] theorem Iso.toSerreGraphIso_equivE_snd {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : G.Dart) : (e.toSerreGraphIso.equivE d).snd = e d.snd := rfl

/-- The Serre-graph vertex degree of `G.toSerreGraph` agrees with `G.degree`. -/
theorem toSerreGraph_vertexDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toSerreGraph.vertexDegree v = G.degree v := by
  classical
  let eqv : {e : G.toSerreGraph.E // G.toSerreGraph.src e = v} ≃ G.neighborSet v :=
    { toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, by have h : d.fst = v := hd; exact h ▸ d.adj⟩
      invFun := fun w ↦ ⟨⟨(v, w.val), w.property⟩, rfl⟩
      left_inv := fun ⟨_, hd⟩ ↦ Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext hd.symm rfl))
      right_inv := fun _ ↦ rfl }
  refine (G.toSerreGraph.vertexDegree_def v).trans ?_
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, ← G.card_neighborFinset_eq_degree]
  exact (Set.toFinset_card _).symm.trans (congrArg Finset.card (by ext w; simp))

/-- The Serre graph of a simple graph is loopless. -/
theorem toSerreGraph_loopless (G : SimpleGraph V) (e : G.toSerreGraph.E) :
    G.toSerreGraph.src e ≠ G.toSerreGraph.tgt e := G.ne_of_adj e.adj

/-- The Serre graph of a simple graph has no parallel darts. -/
theorem toSerreGraph_simple (G : SimpleGraph V) {e₁ e₂ : G.toSerreGraph.E}
    (hs : G.toSerreGraph.src e₁ = G.toSerreGraph.src e₂)
    (ht : G.toSerreGraph.tgt e₁ = G.toSerreGraph.tgt e₂) : e₁ = e₂ :=
  SimpleGraph.Dart.ext e₁ e₂ (Prod.ext hs ht)

/-- Connectedness of `G.toSerreGraph` agrees with `SimpleGraph.Connected`. -/
theorem toSerreGraph_connected_iff (G : SimpleGraph V) :
    G.toSerreGraph.Connected ↔ G.Connected := by
  rw [G.toSerreGraph.connected_iff, G.toSerreGraph.preconnected_iff]
  constructor
  · rintro ⟨hne, hpre⟩
    refine { preconnected := fun u v ↦ ?_, nonempty := hne }
    obtain ⟨p⟩ := hpre u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl u
    | @cons b c _ e ih =>
      let d : G.Dart := e.val
      have h1 : d.fst = b := e.property.1; have h2 : d.snd = c := e.property.2
      exact ih.trans (show G.Adj b c by rw [← h1, ← h2]; exact d.adj).reachable
  · intro h
    refine ⟨h.nonempty, fun u v ↦ ?_⟩
    obtain ⟨w⟩ := h.preconnected u v
    induction w with
    | nil => exact ⟨.nil⟩
    | @cons a b c hadj _ ih =>
      obtain ⟨q⟩ := ih
      exact ⟨(Quiver.Hom.toPath (⟨⟨(a, b), hadj⟩, rfl, rfl⟩ :
        Quiver.Hom (V := G.toSerreGraph.V) a b)).comp q⟩

end ToSerreGraph

end SimpleGraph

/-! ### Transport and face reindexing on `TauCeti.SurfaceModel` -/

namespace TauCeti.SurfaceModel

open PolygonalComplex

section TransportAndReindex

private lemma hasSurfaceLink_of_linkIso {C : PolygonalComplex.{u', v', w'}}
    {S : SurfaceModel.{u, v, w}} {v : C.graph.V} (φ : C.graph.Iso S.graph)
    (ψ : (C.vertexLink v).Iso (S.vertexLink (φ.equivV v)))
    (hdeg : ∀ e : C.graph.E, C.linkDegree e = S.linkDegree (φ.equivE e)) :
    C.HasSurfaceLink v := by
  obtain ⟨_, hconn, hd⟩ := (S.hasSurfaceLink_iff (φ.equivV v)).mp (S.hasSurfaceLink _)
  refine (C.hasSurfaceLink_iff v).mpr
    ⟨Finite.of_equiv _ ψ.equivE.symm, ψ.connected_iff.mp hconn, ?_⟩
  rcases hd with hcirc | ⟨e₁, e₂, hne, hs₁, hs₂, hd₁, hd₂, hrest⟩
  · exact .inl fun e he ↦ (hdeg e).trans (hcirc _ ((φ.map_src e).trans (congrArg φ.equivV he)))
  · refine .inr ⟨φ.equivE.symm e₁, φ.equivE.symm e₂, fun h ↦ hne (φ.equivE.symm.injective h),
      by rw [φ.map_src_symm, hs₁, φ.equivV.symm_apply_apply],
      by rw [φ.map_src_symm, hs₂, φ.equivV.symm_apply_apply],
      by rw [hdeg, φ.equivE.apply_symm_apply]; exact hd₁,
      by rw [hdeg, φ.equivE.apply_symm_apply]; exact hd₂,
      fun e he h1 h2 ↦ (hdeg e).trans (hrest (φ.equivE e)
        ((φ.map_src e).trans (congrArg φ.equivV he))
        (fun h ↦ h1 ((Equiv.eq_symm_apply φ.equivE).mpr h))
        (fun h ↦ h2 ((Equiv.eq_symm_apply φ.equivE).mpr h)))⟩

/-- Underlying polygonal complex obtained by transporting `S` along `φ : Γ.Iso S.graph`. -/
abbrev transportGraphComplex (S : SurfaceModel.{u, v, w}) (Γ : SerreGraph.{u', v'})
    (φ : Γ.Iso S.graph) : PolygonalComplex.{u', v', w} where
  graph := Γ; Face := S.Face; sides := S.sides; sides_pos := S.sides_pos
  side f i := φ.equivE.symm (S.side f i)
  tgt_side f i := by rw [φ.map_tgt_symm, φ.map_src_symm, S.tgt_side f i]

private lemma transportGraphComplex_sideCount (S : SurfaceModel.{u, v, w})
    (Γ : SerreGraph.{u', v'}) (φ : Γ.Iso S.graph) (e : Γ.E) :
    (transportGraphComplex S Γ φ).sideCount e = S.sideCount (φ.equivE e) := by
  let C := transportGraphComplex S Γ φ
  rw [C.sideCount_def, S.sideCount_def]
  exact Nat.card_congr
    { toFun := fun c ↦ ⟨c.val, (S.outgoing_def _).trans
        ((Equiv.symm_apply_eq φ.equivE).mp ((C.outgoing_def _).symm.trans c.property))⟩
      invFun := fun c ↦ ⟨c.val, (C.outgoing_def _).trans
        ((Equiv.symm_apply_eq φ.equivE).mpr ((S.outgoing_def _).symm.trans c.property))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Pull back a polygonal surface model `S` along `φ : Γ.Iso S.graph`, keeping faces and side
counts while transporting attaching walks via `φ.equivE.symm`. -/
def transportGraph (S : SurfaceModel.{u, v, w}) (Γ : SerreGraph.{u', v'})
    (φ : Γ.Iso S.graph) : SurfaceModel.{u', v', w} where
  toPolygonalComplex := transportGraphComplex S Γ φ
  finite_face := S.finite_face
  connected := φ.connected_iff.mp S.connected
  hasSurfaceLink v := by
    let C := transportGraphComplex S Γ φ
    have hcv : ∀ c : C.Corner, C.cornerVertex c = φ.equivV.symm (S.cornerVertex c) := fun c ↦ by
      rw [← C.src_outgoing, ← S.src_outgoing, C.outgoing_def, S.outgoing_def]
      exact φ.map_src_symm (S.side c.1 c.2)
    have hld : ∀ e : Γ.E, C.linkDegree e = S.linkDegree (φ.equivE e) := fun e ↦ by
      have _ : Finite C.Face := S.finite_face
      rw [C.linkDegree_eq_sideCount_rev_add_sideCount, S.linkDegree_eq_sideCount_rev_add_sideCount,
        transportGraphComplex_sideCount, transportGraphComplex_sideCount, φ.map_rev]
    let ψ : (C.vertexLink v).Iso (S.vertexLink (φ.equivV v)) :=
      { equivV :=
          { toFun := fun e ↦ ⟨φ.equivE e.val, (φ.map_src e.val).trans
              (congrArg φ.equivV e.property)⟩
            invFun := fun d ↦ ⟨φ.equivE.symm d.val,
              (φ.map_src_symm d.val).trans (by rw [d.property]; exact φ.equivV.symm_apply_apply v)⟩
            left_inv := fun e ↦ Subtype.ext (φ.equivE.symm_apply_apply e.val)
            right_inv := fun d ↦ Subtype.ext (φ.equivE.apply_symm_apply d.val) }
        equivE :=
          { toFun := fun d ↦ (⟨d.1.val,
              (Equiv.symm_apply_eq φ.equivV).mp ((hcv d.1.val).symm.trans d.1.property)⟩, d.2)
            invFun := fun d ↦ (⟨d.1.val, by rw [hcv, d.1.property, φ.equivV.symm_apply_apply]⟩, d.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        map_src := fun d ↦ by
          rcases d with ⟨⟨c, hc⟩, _ | _⟩
          · apply Subtype.ext
            refine (S.vertexLink_src_false ⟨c, _⟩).trans (Eq.trans ?_
              (congrArg φ.equivE (C.vertexLink_src_false ⟨c, hc⟩).symm))
            rw [S.incoming_def, C.incoming_def]
            change S.graph.rev (S.side c.1 _) = φ.equivE (Γ.rev (φ.equivE.symm (S.side c.1 _)))
            rw [φ.map_rev, φ.equivE.apply_symm_apply]
          · apply Subtype.ext
            refine (S.vertexLink_src_true ⟨c, _⟩).trans (Eq.trans ?_
              (congrArg φ.equivE (C.vertexLink_src_true ⟨c, hc⟩).symm))
            rw [S.outgoing_def, C.outgoing_def]
            exact (φ.equivE.apply_symm_apply (S.side c.1 c.2)).symm
        map_rev := fun _ ↦ rfl }
    exact hasSurfaceLink_of_linkIso (C := C) φ ψ hld

section TransportLemmas
variable (S : SurfaceModel.{u, v, w}) (Γ : SerreGraph.{u', v'}) (φ : Γ.Iso S.graph)

@[simp, grind =] theorem transportGraph_graph : (S.transportGraph Γ φ).graph = Γ := rfl

@[simp, grind =] theorem transportGraph_sides (f : S.Face) :
    (S.transportGraph Γ φ).sides f = S.sides f := rfl

/-- Transporting a surface model along `φ` preserves the side count of every dart. -/
theorem transportGraph_sideCount (e : Γ.E) :
    (S.transportGraph Γ φ).sideCount e = S.sideCount (φ.equivE e) :=
  transportGraphComplex_sideCount S Γ φ e

/-- Transporting a surface model along `φ` preserves the link degree of every dart. -/
theorem transportGraph_linkDegree (e : Γ.E) :
    (S.transportGraph Γ φ).linkDegree e = S.linkDegree (φ.equivE e) :=
  ((S.transportGraph Γ φ).linkDegree_eq_sideCount_rev_add_sideCount e).trans
    ((congrArg₂ (· + ·) (transportGraph_sideCount S Γ φ (Γ.rev e))
      (transportGraph_sideCount S Γ φ e)).trans
      (by rw [φ.map_rev, S.linkDegree_eq_sideCount_rev_add_sideCount]))

/-- Transporting a surface model along `φ` preserves closedness. -/
theorem transportGraph_isClosed_iff : (S.transportGraph Γ φ).IsClosed ↔ S.IsClosed := by
  rw [isClosed_iff_forall_linkDegree_eq_two, isClosed_iff_forall_linkDegree_eq_two]
  exact ⟨fun h d ↦ by simpa [transportGraph_linkDegree] using h (φ.equivE.symm d),
    fun h e ↦ (transportGraph_linkDegree S Γ φ e).trans (h (φ.equivE e))⟩

@[simp, grind =] theorem transportGraph_eulerChar :
    (S.transportGraph Γ φ).eulerChar = S.eulerChar := by
  rw [PolygonalComplex.eulerChar_def, S.eulerChar_def]
  change (Nat.card Γ.V : ℤ) - Nat.card Γ.GeomEdge + Nat.card S.Face = _
  rw [φ.natCard_V_eq, φ.natCard_geomEdge_eq]

end TransportLemmas

private lemma sigma_fin_cast_heq {α : Type*} {p : α → ℕ} {x a : α} (h : x = a)
    (i : Fin (p a)) : HEq (Fin.cast (congrArg p h.symm) i) i := by subst h; rfl

private noncomputable def sigmaReindexEquiv {α : Type w} {β : Type w'} {p : α → ℕ} (e : α ≃ β) :
    (Σ b : β, Fin (p (e.symm b))) ≃ (Σ a : α, Fin (p a)) := by
  refine Equiv.ofBijective (fun ⟨b, i⟩ ↦ ⟨e.symm b, i⟩) ⟨?_, ?_⟩
  · rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
    obtain rfl : b₁ = b₂ := e.symm.injective (congrArg Sigma.fst h)
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2
  · rintro ⟨a, i⟩
    exact ⟨⟨e a, Fin.cast (congrArg p (e.symm_apply_apply a).symm) i⟩,
      Sigma.ext (e.symm_apply_apply a) (sigma_fin_cast_heq (e.symm_apply_apply a) i)⟩

/-- Underlying polygonal complex obtained by reindexing the faces of `S` along `e : S.Face ≃ F'`. -/
abbrev reindexFaceComplex (S : SurfaceModel.{u, v, w}) {F' : Type w'} (e : S.Face ≃ F') :
    PolygonalComplex.{u, v, w'} where
  graph := S.graph; Face := F'
  sides f' := S.sides (e.symm f'); sides_pos f' := S.sides_pos (e.symm f')
  side f' i := S.side (e.symm f') i; tgt_side f' i := S.tgt_side (e.symm f') i

private lemma reindexFaceComplex_sideCount (S : SurfaceModel.{u, v, w}) {F' : Type w'}
    (e : S.Face ≃ F') (d : S.graph.E) : (reindexFaceComplex S e).sideCount d = S.sideCount d := by
  let C := reindexFaceComplex S e; let eqC : C.Corner ≃ S.Corner := sigmaReindexEquiv e
  have hout : ∀ c : C.Corner, S.outgoing (eqC c) = C.outgoing c := fun c ↦ by
    rw [S.outgoing_def, C.outgoing_def]; rfl
  rw [C.sideCount_def, S.sideCount_def]
  exact Nat.card_congr
    { toFun := fun c ↦ ⟨eqC c.val, (hout c.val).trans c.property⟩
      invFun := fun c ↦ ⟨eqC.symm c.val,
        (hout (eqC.symm c.val)).symm.trans (by rw [eqC.apply_symm_apply]; exact c.property)⟩
      left_inv := fun c ↦ Subtype.ext (eqC.symm_apply_apply c.val)
      right_inv := fun c ↦ Subtype.ext (eqC.apply_symm_apply c.val) }

/-- Reindex the face type of `S` along `e : S.Face ≃ F'`, preserving `graph`, `IsClosed`,
`eulerChar`, and `sides`. -/
def reindexFace (S : SurfaceModel.{u, v, w}) {F' : Type w'} (e : S.Face ≃ F') :
    SurfaceModel.{u, v, w'} where
  toPolygonalComplex := reindexFaceComplex S e
  finite_face := Finite.of_equiv S.Face e
  connected := S.connected
  hasSurfaceLink v := by
    let C := reindexFaceComplex S e; let eqC : C.Corner ≃ S.Corner := sigmaReindexEquiv e
    have hout : ∀ c : C.Corner, S.outgoing (eqC c) = C.outgoing c := fun c ↦ by
      rw [S.outgoing_def, C.outgoing_def]; rfl
    have hin : ∀ c : C.Corner, S.incoming (eqC c) = C.incoming c := fun c ↦ by
      rw [S.incoming_def, C.incoming_def]; rfl
    have hcv : ∀ c : C.Corner, S.cornerVertex (eqC c) = C.cornerVertex c := fun c ↦ by
      rw [← S.src_outgoing, ← C.src_outgoing, hout c]
    have hld : ∀ d : S.graph.E, C.linkDegree d = S.linkDegree d := fun d ↦ by
      have _ : Finite C.Face := Finite.of_equiv S.Face e
      rw [C.linkDegree_eq_sideCount_rev_add_sideCount, S.linkDegree_eq_sideCount_rev_add_sideCount,
        reindexFaceComplex_sideCount, reindexFaceComplex_sideCount]
    let ψ : (C.vertexLink v).Iso (S.vertexLink v) :=
      { equivV := Equiv.refl _
        equivE :=
          { toFun := fun d ↦ (⟨eqC d.1.val, (hcv d.1.val).trans d.1.property⟩, d.2)
            invFun := fun d ↦ (⟨eqC.symm d.1.val,
              (hcv (eqC.symm d.1.val)).symm.trans
                  (by rw [eqC.apply_symm_apply]; exact d.1.property)⟩, d.2)
            left_inv := fun ⟨⟨c, _⟩, _⟩ ↦ Prod.ext (Subtype.ext (eqC.symm_apply_apply c)) rfl
            right_inv := fun ⟨⟨c, _⟩, _⟩ ↦ Prod.ext (Subtype.ext (eqC.apply_symm_apply c)) rfl }
        map_src := fun d ↦ by
          rcases d with ⟨⟨c, hc⟩, _ | _⟩
          · exact Subtype.ext ((S.vertexLink_src_false ⟨eqC c, (hcv c).trans hc⟩).trans
              ((congrArg S.graph.rev (hin c)).trans (C.vertexLink_src_false ⟨c, hc⟩).symm))
          · exact Subtype.ext ((S.vertexLink_src_true ⟨eqC c, (hcv c).trans hc⟩).trans
              ((hout c).trans (C.vertexLink_src_true ⟨c, hc⟩).symm))
        map_rev := fun _ ↦ rfl }
    exact hasSurfaceLink_of_linkIso (C := C) (SerreGraph.Iso.refl S.graph) ψ hld

section ReindexLemmas
variable (S : SurfaceModel.{u, v, w}) {F' : Type w'} (e : S.Face ≃ F')

@[simp, grind =] theorem reindexFace_graph : (S.reindexFace e).graph = S.graph := rfl

@[simp, grind =] theorem reindexFace_sides (f' : F') :
    (S.reindexFace e).sides f' = S.sides (e.symm f') := rfl

/-- Reindexing faces preserves the side count of every dart. -/
theorem reindexFace_sideCount (d : S.graph.E) :
    (S.reindexFace e).sideCount d = S.sideCount d := reindexFaceComplex_sideCount S e d

/-- Reindexing faces preserves the link degree of every dart. -/
theorem reindexFace_linkDegree (d : S.graph.E) :
    (S.reindexFace e).linkDegree d = S.linkDegree d :=
  ((S.reindexFace e).linkDegree_eq_sideCount_rev_add_sideCount d).trans
    ((congrArg₂ (· + ·) (reindexFace_sideCount S e (S.graph.rev d))
      (reindexFace_sideCount S e d)).trans
      (S.linkDegree_eq_sideCount_rev_add_sideCount d).symm)

/-- Reindexing faces preserves closedness of a surface model. -/
theorem reindexFace_isClosed_iff : (S.reindexFace e).IsClosed ↔ S.IsClosed := by
  rw [isClosed_iff_forall_linkDegree_eq_two, isClosed_iff_forall_linkDegree_eq_two]
  exact forall_congr' fun d ↦ by rw [reindexFace_linkDegree S e d]

@[simp, grind =] theorem reindexFace_eulerChar : (S.reindexFace e).eulerChar = S.eulerChar := by
  rw [PolygonalComplex.eulerChar_def, S.eulerChar_def]
  change (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card F' = _
  rw [Nat.card_congr e.symm]

end ReindexLemmas
end TransportAndReindex
end TauCeti.SurfaceModel

/-! ### Closed cellular surface embeddings of simple graphs -/

namespace SimpleGraph
section HasClosedSurfaceEmbedding
open TauCeti

/-- A simple graph `G` admits a closed cellular surface embedding of Euler characteristic `ε`
if there exists a closed polygonal surface model `S` (`Face : Type 0`) with `S.eulerChar = ε`
and one-skeleton isomorphic to `G.toSerreGraph`. -/
def HasClosedSurfaceEmbedding {V : Type u} (G : SimpleGraph V) (ε : ℤ) : Prop :=
  ∃ S : SurfaceModel.{u, u, 0},
    S.IsClosed ∧ S.eulerChar = ε ∧ Nonempty (G.toSerreGraph.Iso S.graph)

theorem hasClosedSurfaceEmbedding_def {V : Type u} (G : SimpleGraph V) (ε : ℤ) :
    G.HasClosedSurfaceEmbedding ε =
      ∃ S : SurfaceModel.{u, u, 0},
        S.IsClosed ∧ S.eulerChar = ε ∧ Nonempty (G.toSerreGraph.Iso S.graph) := rfl

@[simp, grind =] theorem hasClosedSurfaceEmbedding_iff {V : Type u} {G : SimpleGraph V} {ε : ℤ} :
    G.HasClosedSurfaceEmbedding ε ↔
      ∃ S : SurfaceModel.{u, u, 0},
        S.IsClosed ∧ S.eulerChar = ε ∧ Nonempty (G.toSerreGraph.Iso S.graph) := Iff.rfl

/-- Any closed polygonal surface model (in arbitrary universes) with Euler characteristic `ε` and
one-skeleton isomorphic to `G.toSerreGraph` witnesses `G.HasClosedSurfaceEmbedding ε`. -/
theorem hasClosedSurfaceEmbedding_of_surfaceModel {V : Type u} {G : SimpleGraph V} {ε : ℤ}
    (S : SurfaceModel.{v, w, x}) (hcl : S.IsClosed) (hχ : S.eulerChar = ε)
    (φ : G.toSerreGraph.Iso S.graph) : G.HasClosedSurfaceEmbedding ε := by
  classical
  cases nonempty_fintype S.Face
  let e := Fintype.equivFin S.Face; let S' := S.reindexFace e
  refine ⟨S'.transportGraph G.toSerreGraph φ,
    (SurfaceModel.transportGraph_isClosed_iff S' G.toSerreGraph φ).mpr
      ((SurfaceModel.reindexFace_isClosed_iff S e).mpr hcl),
    ((SurfaceModel.transportGraph_eulerChar S' G.toSerreGraph φ).trans
      (SurfaceModel.reindexFace_eulerChar S e)).trans hχ, ⟨SerreGraph.Iso.refl _⟩⟩

/-- `G.HasClosedSurfaceEmbedding ε` holds iff there is a closed surface model whose one-skeleton
equals `G.toSerreGraph` on the nose. -/
theorem hasClosedSurfaceEmbedding_iff_exists_graph_eq {V : Type u} {G : SimpleGraph V} {ε : ℤ} :
    G.HasClosedSurfaceEmbedding ε ↔
      ∃ S : SurfaceModel.{u, u, 0}, S.graph = G.toSerreGraph ∧ S.IsClosed ∧ S.eulerChar = ε :=
  ⟨fun ⟨S, hcl, hχ, ⟨φ⟩⟩ ↦ ⟨S.transportGraph G.toSerreGraph φ, rfl,
      (SurfaceModel.transportGraph_isClosed_iff S G.toSerreGraph φ).mpr hcl,
      (SurfaceModel.transportGraph_eulerChar S G.toSerreGraph φ).trans hχ⟩,
    fun ⟨S, hgraph, hcl, hχ⟩ ↦ ⟨S, hcl, hχ, hgraph ▸ ⟨SerreGraph.Iso.refl _⟩⟩⟩

/-- Isomorphism invariance of `HasClosedSurfaceEmbedding` across arbitrary universes. -/
theorem Iso.hasClosedSurfaceEmbedding_iff {V : Type u} {W : Type w}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ε : ℤ} :
    G.HasClosedSurfaceEmbedding ε ↔ H.HasClosedSurfaceEmbedding ε :=
  ⟨fun ⟨S, hcl, hχ, ⟨φ⟩⟩ ↦
      hasClosedSurfaceEmbedding_of_surfaceModel S hcl hχ (e.symm.toSerreGraphIso.trans φ),
    fun ⟨S, hcl, hχ, ⟨φ⟩⟩ ↦
      hasClosedSurfaceEmbedding_of_surfaceModel S hcl hχ (e.toSerreGraphIso.trans φ)⟩

/-- Every graph with a closed cellular surface embedding has finitely many vertices. -/
theorem HasClosedSurfaceEmbedding.finite {V : Type u} {G : SimpleGraph V} {ε : ℤ}
    (h : G.HasClosedSurfaceEmbedding ε) : Finite V := by
  obtain ⟨S, -, -, ⟨φ⟩⟩ := h; exact Finite.of_equiv S.graph.V φ.equivV.symm

/-- Every graph with a closed cellular surface embedding is connected. -/
theorem HasClosedSurfaceEmbedding.connected {V : Type u} {G : SimpleGraph V} {ε : ℤ}
    (h : G.HasClosedSurfaceEmbedding ε) : G.Connected := by
  obtain ⟨S, -, -, ⟨φ⟩⟩ := h
  exact (toSerreGraph_connected_iff G).mp (φ.connected_iff.mp S.connected)

/-- Negative witness: `(⊥ : SimpleGraph (Fin 2))` has no closed cellular surface embedding. -/
theorem not_hasClosedSurfaceEmbedding_bot_fin2 (ε : ℤ) :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasClosedSurfaceEmbedding ε := fun h ↦ by
  obtain ⟨w⟩ := h.connected.preconnected 0 1
  cases w with | cons hadj _ => exact (bot_adj 0 _).mp hadj

end HasClosedSurfaceEmbedding
end SimpleGraph

/-! ### Local combinatorics of loopless and simple closed surface models -/

namespace TauCeti.SurfaceModel

open PolygonalComplex

section FaceAndCornerBounds

variable {S : SurfaceModel.{u, v, w}}

private lemma finRotate_val_two {n : ℕ} (hn : n = 2) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % 2 := by subst hn; fin_cases i <;> decide

private lemma finRotate_val_three {n : ℕ} (hn : n = 3) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % 3 := by subst hn; fin_cases i <;> decide

private lemma finRotate_three_dichotomy {n : ℕ} (hn : n = 3) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    finRotate n k₁ = k₂ ∨ finRotate n k₂ = k₁ := by
  subst hn; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide

/-- In a loopless surface model, every face has at least `2` sides. -/
theorem two_le_sides (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) (f : S.Face) :
    2 ≤ S.sides f := by
  have hpos := S.sides_pos f; by_contra hlt
  have h1 : S.sides f = 1 := by omega
  let i : Fin (S.sides f) := ⟨0, by omega⟩
  have hrot : finRotate (S.sides f) i = i :=
    Fin.ext (by have h := (finRotate (S.sides f) i).isLt; omega)
  have htgt := S.tgt_side f i; rw [hrot] at htgt
  exact hloop (S.side f i) htgt.symm

private lemma unique_dart_of_loop_corner (c : S.Corner)
    (hloopc : S.outgoing c = S.graph.rev (S.incoming c)) :
    ∀ e : S.graph.E, S.graph.src e = S.graph.src (S.outgoing c) → e = S.outgoing c := by
  intro e he
  let v := S.graph.src (S.outgoing c); let L := S.vertexLink v
  let a : L.V := ⟨S.outgoing c, rfl⟩
  let c' : {x : S.Corner // S.cornerVertex x = v} := ⟨c, (S.src_outgoing c).symm⟩
  let pT : L.E := (c', true); let pF : L.E := (c', false)
  have hpT : L.src pT = a := Subtype.ext (S.vertexLink_src_true c')
  have hpF : L.src pF = a := Subtype.ext ((S.vertexLink_src_false c').trans hloopc.symm)
  have hdeg_le : S.linkDegree (S.outgoing c) ≤ 2 := by
    rcases S.linkDegree_eq_one_or_two (S.outgoing c) with h | h <;> omega
  have hall : ∀ d : L.E, L.src d = a → d = pT ∨ d = pF := by
    classical
    intro d hd; by_contra hne; push Not at hne
    let fib := {x : L.E // (L.src x).val = S.outgoing c}
    have hcard : Nat.card fib ≤ 2 := by simpa only [fib, S.linkDegree_def] using hdeg_le
    have hfin : Finite fib := inferInstanceAs (Finite {x : L.E // (L.src x).val = S.outgoing c})
    let f3 : Fin 3 → fib := fun j ↦ match j with
      | 0 => ⟨pT, congrArg Subtype.val hpT⟩ | 1 => ⟨pF, congrArg Subtype.val hpF⟩
      | 2 => ⟨d, congrArg Subtype.val hd⟩
    have hinj : Function.Injective f3 := fun j₁ j₂ hj ↦ by
      have hv' := congrArg Subtype.val hj
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [f3, pT, pF] at hv' <;>
        first | rfl | exact Bool.noConfusion (congrArg Prod.snd hv')
              | exact absurd hv' hne.1 | exact absurd hv' hne.2
              | exact absurd hv'.symm hne.1 | exact absurd hv'.symm hne.2
    have h3 : 3 ≤ Nat.card fib := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f3 hinj
    omega
  obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
  obtain ⟨-, hpre⟩ := L.connected_iff.mp hconn
  obtain ⟨p⟩ := L.preconnected_iff.mp hpre a ⟨e, he⟩
  have hp_eq : ∀ {b : L.V}, L.Path a b → b = a := fun q ↦ by
    induction q with
    | nil => rfl
    | @cons x y _ step ih =>
      rcases hall step.val (step.property.1.trans ih) with hs | hs
      · exact step.property.2.symm.trans (by rw [hs, S.vertexLink_tgt]; exact hpF)
      · exact step.property.2.symm.trans (by rw [hs, S.vertexLink_tgt]; exact hpT)
  exact congrArg Subtype.val (hp_eq p)

private lemma vertex_unique_dart_of_sides_eq_two
    (hsimple : ∀ e₁ e₂ : S.graph.E,
      S.graph.src e₁ = S.graph.src e₂ → S.graph.tgt e₁ = S.graph.tgt e₂ → e₁ = e₂)
    {f : S.Face} (h2 : S.sides f = 2) :
    S.side f ⟨1, by omega⟩ = S.graph.rev (S.side f ⟨0, by omega⟩) ∧
      (∀ e : S.graph.E, S.graph.src e = S.graph.src (S.side f ⟨0, by omega⟩) →
        e = S.side f ⟨0, by omega⟩) ∧
      (∀ e : S.graph.E, S.graph.src e = S.graph.src (S.side f ⟨1, by omega⟩) →
        e = S.side f ⟨1, by omega⟩) := by
  have hr0 : finRotate (S.sides f) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
    Fin.ext (by rw [finRotate_val_two h2]; rfl)
  have hr1 : finRotate (S.sides f) ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [finRotate_val_two h2]; change (1 + 1) % 2 = 0; decide)
  have ht0 : S.graph.tgt (S.side f ⟨0, by omega⟩) = S.graph.src (S.side f ⟨1, by omega⟩) := by
    simpa only [hr0] using S.tgt_side f ⟨0, by omega⟩
  have ht1 : S.graph.tgt (S.side f ⟨1, by omega⟩) = S.graph.src (S.side f ⟨0, by omega⟩) := by
    simpa only [hr1] using S.tgt_side f ⟨1, by omega⟩
  have hrev : S.side f ⟨1, by omega⟩ = S.graph.rev (S.side f ⟨0, by omega⟩) :=
    hsimple _ _ (by rw [SerreGraph.src_rev, ht0]) (by rw [SerreGraph.tgt_rev, ht1])
  have hrev0 : S.side f ⟨0, by omega⟩ = S.graph.rev (S.side f ⟨1, by omega⟩) := by
    rw [hrev, SerreGraph.rev_rev]
  have uniq := fun (k : Fin (S.sides f))
      (hl : S.outgoing ⟨f, k⟩ = S.graph.rev (S.incoming ⟨f, k⟩)) (e : S.graph.E)
      (he : S.graph.src e = S.graph.src (S.side f k)) ↦ by
    have h := unique_dart_of_loop_corner ⟨f, k⟩ hl e (by rwa [S.outgoing_def])
    rwa [S.outgoing_def] at h
  exact ⟨hrev,
    uniq ⟨0, by omega⟩ (by
      rw [S.outgoing_def, S.incoming_def, (Equiv.symm_apply_eq _).mpr hr1.symm]; exact hrev0),
    uniq ⟨1, by omega⟩ (by
      rw [S.outgoing_def, S.incoming_def, (Equiv.symm_apply_eq _).mpr hr0.symm]; exact hrev)⟩

/-- In a loopless, simple surface model with minimum degree `≥ 2`, every face has `≥ 3` sides. -/
theorem three_le_sides_of_two_le_vertexDegree
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e)
    (hsimple : ∀ e₁ e₂ : S.graph.E,
      S.graph.src e₁ = S.graph.src e₂ → S.graph.tgt e₁ = S.graph.tgt e₂ → e₁ = e₂)
    (hdeg : ∀ v : S.graph.V, 2 ≤ S.graph.vertexDegree v) (f : S.Face) : 3 ≤ S.sides f := by
  have h2 := two_le_sides hloop f; by_contra hlt
  have heq : S.sides f = 2 := by omega
  obtain ⟨-, huniq0, -⟩ := vertex_unique_dart_of_sides_eq_two hsimple heq
  let d₀ := S.side f ⟨0, by omega⟩
  have h1 : S.graph.vertexDegree (S.graph.src d₀) = 1 := by
    rw [SerreGraph.vertexDegree_def]
    have _ : Unique {e : S.graph.E // S.graph.src e = S.graph.src d₀} :=
      ⟨⟨⟨d₀, rfl⟩⟩, fun e ↦ Subtype.ext (huniq0 e.val e.property)⟩
    exact Nat.card_unique
  have := hdeg (S.graph.src d₀); omega

/-- In a loopless, simple surface model with `≥ 3` vertices, every face has `≥ 3` sides. -/
theorem three_le_sides_of_three_le_natCard_V
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e)
    (hsimple : ∀ e₁ e₂ : S.graph.E,
      S.graph.src e₁ = S.graph.src e₂ → S.graph.tgt e₁ = S.graph.tgt e₂ → e₁ = e₂)
    (hV : 3 ≤ Nat.card S.graph.V) (f : S.Face) : 3 ≤ S.sides f := by
  have h2 := two_le_sides hloop f; by_contra hlt
  have heq : S.sides f = 2 := by omega
  obtain ⟨hrev, huniq0, huniq1⟩ := vertex_unique_dart_of_sides_eq_two hsimple heq
  set d₀ := S.side f ⟨0, by omega⟩; set d₁ := S.side f ⟨1, by omega⟩
  have ht0 : S.graph.tgt d₀ = S.graph.src d₁ := by rw [hrev, SerreGraph.src_rev]
  have ht1 : S.graph.tgt d₁ = S.graph.src d₀ := by rw [hrev, SerreGraph.tgt_rev]
  obtain ⟨-, hpre⟩ := S.graph.connected_iff.mp S.connected
  have hmem : ∀ w : S.graph.V, w = S.graph.src d₀ ∨ w = S.graph.src d₁ := fun w ↦ by
    obtain ⟨p⟩ := S.graph.preconnected_iff.mp hpre (S.graph.src d₀) w
    induction p with
    | nil => exact .inl rfl
    | @cons x y _ step ih =>
      rcases ih with rfl | rfl
      · exact .inr (step.property.2.symm.trans (by rw [huniq0 step.val step.property.1]; exact ht0))
      · exact .inl (step.property.2.symm.trans (by rw [huniq1 step.val step.property.1]; exact ht1))
  have hle : Nat.card S.graph.V ≤ Nat.card Bool :=
    Nat.card_le_card_of_surjective (fun b : Bool ↦ cond b (S.graph.src d₀) (S.graph.src d₁))
      fun w ↦ by
        rcases hmem w with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

/-- In a loopless surface model, the three vertices of any `3`-sided face are pairwise distinct. -/
theorem pairwise_ne_of_sides_eq_three
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) {f : S.Face} (hf : S.sides f = 3) :
    let v₀ := S.cornerVertex ⟨f, ⟨0, by omega⟩⟩
    let v₁ := S.cornerVertex ⟨f, ⟨1, by omega⟩⟩
    let v₂ := S.cornerVertex ⟨f, ⟨2, by omega⟩⟩
    v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₂ ≠ v₀ := by
  have hstep : ∀ (i j : Fin (S.sides f)), finRotate (S.sides f) i = j →
      S.cornerVertex ⟨f, i⟩ ≠ S.cornerVertex ⟨f, j⟩ := fun i j hij ↦ by
    have h1 : S.cornerVertex ⟨f, i⟩ = S.graph.src (S.side f i) := by
      rw [← S.src_outgoing, S.outgoing_def]
    have h2 : S.cornerVertex ⟨f, j⟩ = S.graph.tgt (S.side f i) := by
      rw [← S.src_outgoing, S.outgoing_def, ← hij, S.tgt_side f i]
    rw [h1, h2]; exact hloop _
  exact ⟨hstep ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext (by rw [finRotate_val_three hf]; rfl)),
    hstep ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext (by rw [finRotate_val_three hf]; rfl)),
    hstep ⟨2, by omega⟩ ⟨0, by omega⟩
      (Fin.ext (by rw [finRotate_val_three hf]; change (2 + 1) % 3 = 0; decide))⟩

/-- The subtype of corners of `S` incident to vertex `v`. -/
def cornersAt (S : SurfaceModel.{u, v, w}) (v : S.graph.V) : Type w :=
  {c : S.Corner // S.graph.src (S.outgoing c) = v}

private lemma vertexLink_vertexDegree_eq_linkDegree {v : S.graph.V}
    (a : (S.vertexLink v).V) : (S.vertexLink v).vertexDegree a = S.linkDegree a.val := by
  obtain ⟨e, he⟩ := a; subst he
  exact (SerreGraph.vertexDegree_def (S.vertexLink (S.graph.src e)) ⟨e, rfl⟩).trans
    ((Nat.card_congr
      { toFun := fun d ↦ ⟨d.val, congrArg Subtype.val d.property⟩
        invFun := fun d ↦ ⟨d.val, Subtype.ext d.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans
      (S.linkDegree_def e).symm)

/-- In a closed polygonal surface model, the number of corners at vertex `v` equals
`S.graph.vertexDegree v`. -/
theorem IsClosed.natCard_cornersAt_eq_vertexDegree (hS : S.IsClosed) (v : S.graph.V) :
    Nat.card (S.cornersAt v) = S.graph.vertexDegree v := by
  classical
  let L := S.vertexLink v
  have _ : Finite L.V := inferInstanceAs (Finite {e : S.graph.E // S.graph.src e = v})
  have _ : Finite L.E := inferInstanceAs (Finite ({c : S.Corner // S.cornerVertex c = v} × Bool))
  have hE : Nat.card L.E = 2 * Nat.card (S.cornersAt v) := by
    let eqv : L.E ≃ S.cornersAt v × Bool :=
      { toFun := fun d ↦ (⟨d.1.val, (S.src_outgoing d.1.val).trans d.1.property⟩, d.2)
        invFun := fun p ↦ (⟨p.1.val, (S.src_outgoing p.1.val).symm.trans p.1.property⟩, p.2)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_comm]
  have hsum : (∑ᶠ a : L.V, L.vertexDegree a) = Nat.card L.E :=
    L.finsum_vertexDegree_eq_card_dart
  have h2 : ∀ a : L.V, L.vertexDegree a = 2 := fun a ↦
    (vertexLink_vertexDegree_eq_linkDegree a).trans
      (isClosed_iff_forall_linkDegree_eq_two.mp hS a.val)
  cases nonempty_fintype L.V
  have hV : (∑ᶠ a : L.V, L.vertexDegree a) = 2 * S.graph.vertexDegree v := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun a _ ↦ h2 a,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card,
      SerreGraph.vertexDegree_def]; rfl
  omega

/-- The set of `3`-sided faces incident to vertex `v`. -/
def incidentThreeFaces (S : SurfaceModel.{u, v, w}) (v : S.graph.V) : Set S.Face :=
  {f : S.Face | S.sides f = 3 ∧ ∃ k : Fin (S.sides f), S.cornerVertex ⟨f, k⟩ = v}

theorem incidentThreeFaces_def (S : SurfaceModel.{u, v, w}) (v : S.graph.V) :
    S.incidentThreeFaces v =
      {f : S.Face | S.sides f = 3 ∧ ∃ k : Fin (S.sides f), S.cornerVertex ⟨f, k⟩ = v} := rfl

@[simp, grind =] theorem mem_incidentThreeFaces_iff {v : S.graph.V} {f : S.Face} :
    f ∈ S.incidentThreeFaces v ↔
      S.sides f = 3 ∧ ∃ k : Fin (S.sides f), S.cornerVertex ⟨f, k⟩ = v := Iff.rfl

/-- In a closed surface model, at most `S.graph.vertexDegree v` triangular faces meet `v`. -/
theorem IsClosed.ncard_incidentThreeFaces_le_vertexDegree (hS : S.IsClosed) (v : S.graph.V) :
    (S.incidentThreeFaces v).ncard ≤ S.graph.vertexDegree v := by
  classical
  have _ : Finite (S.cornersAt v) :=
    inferInstanceAs (Finite {c : S.Corner // S.graph.src (S.outgoing c) = v})
  let ι : S.incidentThreeFaces v → S.cornersAt v := fun f ↦
    ⟨⟨f.val, f.property.2.choose⟩, (S.src_outgoing _).trans f.property.2.choose_spec⟩
  have hinj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : S.cornersAt v ↦ x.val.1) h)
  rw [← Nat.card_coe_set_eq, ← hS.natCard_cornersAt_eq_vertexDegree v]
  exact Nat.card_le_card_of_injective ι hinj

/-- The set of `3`-sided faces traversing the geometric edge of dart `e` (`e` or `rev e`). -/
def edgeIncidentThreeFaces (S : SurfaceModel.{u, v, w}) (e : S.graph.E) : Set S.Face :=
  {f : S.Face | S.sides f = 3 ∧
    ∃ k : Fin (S.sides f), S.outgoing ⟨f, k⟩ = e ∨ S.outgoing ⟨f, k⟩ = S.graph.rev e}

theorem edgeIncidentThreeFaces_def (S : SurfaceModel.{u, v, w}) (e : S.graph.E) :
    S.edgeIncidentThreeFaces e =
      {f : S.Face | S.sides f = 3 ∧
        ∃ k : Fin (S.sides f), S.outgoing ⟨f, k⟩ = e ∨ S.outgoing ⟨f, k⟩ = S.graph.rev e} := rfl

@[simp, grind =] theorem mem_edgeIncidentThreeFaces_iff {e : S.graph.E} {f : S.Face} :
    f ∈ S.edgeIncidentThreeFaces e ↔
      S.sides f = 3 ∧
        ∃ k : Fin (S.sides f), S.outgoing ⟨f, k⟩ = e ∨ S.outgoing ⟨f, k⟩ = S.graph.rev e := Iff.rfl

/-- In a loopless, simple surface model, a `3`-sided face traverses the geometric edge of `e` iff
both `src e` and `tgt e` appear among its corners. -/
theorem mem_edgeIncidentThreeFaces_iff_exists_corners
    (hloop : ∀ d : S.graph.E, S.graph.src d ≠ S.graph.tgt d)
    (hsimple : ∀ e₁ e₂ : S.graph.E,
      S.graph.src e₁ = S.graph.src e₂ → S.graph.tgt e₁ = S.graph.tgt e₂ → e₁ = e₂)
    {e : S.graph.E} {f : S.Face} :
    f ∈ S.edgeIncidentThreeFaces e ↔
      S.sides f = 3 ∧
        (∃ k₁ : Fin (S.sides f), S.cornerVertex ⟨f, k₁⟩ = S.graph.src e) ∧
        (∃ k₂ : Fin (S.sides f), S.cornerVertex ⟨f, k₂⟩ = S.graph.tgt e) := by
  rw [mem_edgeIncidentThreeFaces_iff]
  constructor
  · rintro ⟨hf, k, hk | hk⟩
    · refine ⟨hf, ⟨k, by rw [← S.src_outgoing, hk]⟩, ⟨finRotate (S.sides f) k, ?_⟩⟩
      rw [← S.src_outgoing, S.outgoing_def, ← S.tgt_side f k, ← S.outgoing_def ⟨f, k⟩, hk]
    · refine ⟨hf, ⟨finRotate (S.sides f) k, ?_⟩,
        ⟨k, by rw [← S.src_outgoing, hk, SerreGraph.src_rev]⟩⟩
      rw [← S.src_outgoing, S.outgoing_def, ← S.tgt_side f k, ← S.outgoing_def ⟨f, k⟩, hk,
        SerreGraph.tgt_rev]
  · rintro ⟨hf, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine ⟨hf, ?_⟩
    have hne : k₁ ≠ k₂ := fun h ↦ by subst h; exact hloop e (hk₁.symm.trans hk₂)
    rcases finRotate_three_dichotomy hf hne with hrot | hrot
    · refine ⟨k₁, .inl (hsimple _ _ (by rw [S.src_outgoing, hk₁]) ?_)⟩
      rw [S.outgoing_def, S.tgt_side f k₁, hrot, ← S.outgoing_def ⟨f, k₂⟩, S.src_outgoing]
      exact hk₂
    · refine ⟨k₂, .inr (hsimple _ _ (by rw [S.src_outgoing, SerreGraph.src_rev, hk₂]) ?_)⟩
      rw [S.outgoing_def, S.tgt_side f k₂, hrot, SerreGraph.tgt_rev, ← S.outgoing_def ⟨f, k₁⟩,
        S.src_outgoing]; exact hk₁

/-- In any closed surface model, at most `2` triangular faces traverse any geometric edge. -/
theorem IsClosed.ncard_edgeIncidentThreeFaces_le_two (hS : S.IsClosed) (e : S.graph.E) :
    (S.edgeIncidentThreeFaces e).ncard ≤ 2 := by
  classical
  cases nonempty_fintype S.Corner
  let A : Finset S.Corner := Finset.univ.filter fun c ↦ S.outgoing c = S.graph.rev e
  let B : Finset S.Corner := Finset.univ.filter fun c ↦ S.outgoing c = e
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    S.graph.rev_ne e (h1.symm.trans h2)
  let U : Finset S.Corner := A ∪ B
  have hcard : U.card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj, ← Fintype.card_subtype, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← S.sideCount_def, ← S.sideCount_def]
    exact isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two.mp hS e
  let ι : S.edgeIncidentThreeFaces e → U := fun f ↦
    ⟨⟨f.val, f.property.2.choose⟩, by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases f.property.2.choose_spec with h | h
      · exact .inr ⟨Finset.mem_univ _, h⟩
      · exact .inl ⟨Finset.mem_univ _, h⟩⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (fun x : U ↦ x.val.1) h)
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective ι hinj).trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard])

/-- In a closed, loopless, simple surface model, at most `2` triangular faces contain both
endpoints of any dart `e`. -/
theorem IsClosed.ncard_commonThreeFaces_le_two (hS : S.IsClosed)
    (hloop : ∀ d : S.graph.E, S.graph.src d ≠ S.graph.tgt d)
    (hsimple : ∀ e₁ e₂ : S.graph.E,
      S.graph.src e₁ = S.graph.src e₂ → S.graph.tgt e₁ = S.graph.tgt e₂ → e₁ = e₂)
    (e : S.graph.E) :
    {f : S.Face | S.sides f = 3 ∧
      (∃ k₁ : Fin (S.sides f), S.cornerVertex ⟨f, k₁⟩ = S.graph.src e) ∧
      (∃ k₂ : Fin (S.sides f), S.cornerVertex ⟨f, k₂⟩ = S.graph.tgt e)}.ncard ≤ 2 := by
  convert hS.ncard_edgeIncidentThreeFaces_le_two e using 2
  ext f; exact (mem_edgeIncidentThreeFaces_iff_exists_corners hloop hsimple).symm

end FaceAndCornerBounds

/-! ### Weighted Euler threshold identities in `ℤ` and `ℝ` -/

section EulerThresholds

variable {S : SurfaceModel.{u, v, w}}

private lemma sum_sub_eq_neg_sum {α : Type*} [Fintype α] (a b : α → ℤ) :
    (∑ x : α, (a x - b x)) = -(∑ x : α, (b x - a x)) := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Threshold-`6` weighted Euler identity in `ℤ`. -/
theorem IsClosed.sum_vertexDegree_sub_six_add_sum_two_mul_sides_sub_six
    [Fintype S.graph.V] [Fintype S.Face] (hS : S.IsClosed) :
    (∑ v : S.graph.V, ((S.graph.vertexDegree v : ℤ) - 6)) +
      (∑ f : S.Face, (2 * (S.sides f : ℤ) - 6)) = -6 * S.eulerChar := by
  have h := S.finsum_six_sub_vertexDegree_add_finsum_six_sub_two_mul_sides (isClosed_iff.mp hS)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
  rw [sum_sub_eq_neg_sum (fun v ↦ (S.graph.vertexDegree v : ℤ)) (fun _ ↦ 6),
    sum_sub_eq_neg_sum (fun f ↦ 2 * (S.sides f : ℤ)) (fun _ ↦ 6)]
  linarith

/-- Threshold-`6` vertex-degree upper bound in `ℤ` when every face has `≥ 3` sides. -/
theorem IsClosed.sum_vertexDegree_sub_six_le [Fintype S.graph.V]
    (hS : S.IsClosed) (hge : ∀ f : S.Face, 3 ≤ S.sides f) :
    (∑ v : S.graph.V, ((S.graph.vertexDegree v : ℤ) - 6)) ≤ -6 * S.eulerChar := by
  classical
  cases nonempty_fintype S.Face
  have h := hS.sum_vertexDegree_sub_six_add_sum_two_mul_sides_sub_six
  have hf : 0 ≤ ∑ f : S.Face, (2 * (S.sides f : ℤ) - 6) :=
    Finset.sum_nonneg fun f _ ↦ by have := hge f; omega
  linarith

/-- Threshold-`6` weighted Euler identity in `ℝ`. -/
theorem IsClosed.sum_vertexDegree_sub_six_add_sum_two_mul_sides_sub_six_real
    [Fintype S.graph.V] [Fintype S.Face] (hS : S.IsClosed) :
    (∑ v : S.graph.V, ((S.graph.vertexDegree v : ℝ) - 6)) +
      (∑ f : S.Face, (2 * (S.sides f : ℝ) - 6)) = -6 * (S.eulerChar : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) hS.sum_vertexDegree_sub_six_add_sum_two_mul_sides_sub_six
  push_cast at h; exact h

/-- Threshold-`6` vertex-degree upper bound in `ℝ` when every face has `≥ 3` sides. -/
theorem IsClosed.sum_vertexDegree_sub_six_le_real [Fintype S.graph.V]
    (hS : S.IsClosed) (hge : ∀ f : S.Face, 3 ≤ S.sides f) :
    (∑ v : S.graph.V, ((S.graph.vertexDegree v : ℝ) - 6)) ≤ -6 * (S.eulerChar : ℝ) := by
  have h : ((∑ v : S.graph.V, ((S.graph.vertexDegree v : ℤ) - 6) : ℤ) : ℝ) ≤
      ((-6 * S.eulerChar : ℤ) : ℝ) := Int.cast_le.mpr (hS.sum_vertexDegree_sub_six_le hge)
  push_cast at h; exact h

/-- Threshold-`4` weighted Euler identity in `ℤ`. -/
theorem IsClosed.sum_vertexDegree_sub_four_add_sum_sides_sub_four
    [Fintype S.graph.V] [Fintype S.Face] (hS : S.IsClosed) :
    (∑ v : S.graph.V, ((S.graph.vertexDegree v : ℤ) - 4)) +
      (∑ f : S.Face, ((S.sides f : ℤ) - 4)) = -4 * S.eulerChar := by
  have h := S.finsum_four_sub_vertexDegree_add_finsum_four_sub_sides (isClosed_iff.mp hS)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
  rw [sum_sub_eq_neg_sum (fun v ↦ (S.graph.vertexDegree v : ℤ)) (fun _ ↦ 4),
    sum_sub_eq_neg_sum (fun f ↦ (S.sides f : ℤ)) (fun _ ↦ 4)]
  linarith

/-- Threshold-`4` weighted Euler identity in `ℝ`. -/
theorem IsClosed.sum_vertexDegree_sub_four_add_sum_sides_sub_four_real
    [Fintype S.graph.V] [Fintype S.Face] (hS : S.IsClosed) :
    (∑ v : S.graph.V, ((S.graph.vertexDegree v : ℝ) - 4)) +
      (∑ f : S.Face, ((S.sides f : ℝ) - 4)) = -4 * (S.eulerChar : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) hS.sum_vertexDegree_sub_four_add_sum_sides_sub_four
  push_cast at h; exact h

end EulerThresholds

end TauCeti.SurfaceModel

/-! ### SimpleGraph instantiations for `3`-faces -/

namespace SimpleGraph

section SimpleTriangleFaces

private lemma exists_sorted_fin3 (d : Fin 3 → ℕ) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ d i ≤ d j ∧ d j ≤ d k := by
  by_cases h01 : d 0 ≤ d 1
  · by_cases h12 : d 1 ≤ d 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : d 0 ≤ d 2
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, by omega⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h01⟩
  · by_cases h02 : d 0 ≤ d 2
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h02⟩
    · by_cases h12 : d 1 ≤ d 2
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, by omega⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

/-- In a surface model whose one-skeleton is `G.toSerreGraph`, every `3`-sided face `f` has three
pairwise distinct, pairwise adjacent vertices `v₁, v₂, v₃` in nondecreasing degree order
`G.degree v₁ ≤ G.degree v₂ ≤ G.degree v₃` coinciding with the three corner vertices of `f`. -/
theorem exists_ordered_vertices_of_sides_eq_three {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : TauCeti.SurfaceModel.{u, u, w}) (hG : S.graph = G.toSerreGraph)
    {f : S.Face} (hf : S.sides f = 3) :
    ∃ v₁ v₂ v₃ : V,
      v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₁ ≠ v₃ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₁ v₃ ∧
      G.degree v₁ ≤ G.degree v₂ ∧ G.degree v₂ ≤ G.degree v₃ ∧
      (∀ k : Fin (S.sides f),
        (cast (congrArg TauCeti.SerreGraph.V hG) (S.cornerVertex ⟨f, k⟩)) ∈
          ({v₁, v₂, v₃} : Set V)) ∧
      (∃ k₁ : Fin (S.sides f),
        cast (congrArg TauCeti.SerreGraph.V hG) (S.cornerVertex ⟨f, k₁⟩) = v₁) ∧
      (∃ k₂ : Fin (S.sides f),
        cast (congrArg TauCeti.SerreGraph.V hG) (S.cornerVertex ⟨f, k₂⟩) = v₂) ∧
      (∃ k₃ : Fin (S.sides f),
        cast (congrArg TauCeti.SerreGraph.V hG) (S.cornerVertex ⟨f, k₃⟩) = v₃) := by
  cases S with
  | mk C conn hlink =>
    cases C with
    | mk Γ Face sides sides_pos side tgt_side =>
      dsimp only at hG hf; subst hG
      let toF : Fin 3 → Fin (sides f) := fun i ↦ ⟨i.val, by omega⟩
      let u : Fin 3 → V := fun i ↦ (side f (toF i)).fst
      have hrot : ∀ i : Fin 3, finRotate (sides f) (toF i) = toF (finRotate 3 i) := by
        have h : ∀ {m : ℕ} (hm : m = 3) (i : Fin 3),
            (finRotate m ⟨i.val, by omega⟩).val = (finRotate 3 i).val := by rintro m rfl i; rfl
        exact fun i ↦ Fin.ext (h hf i)
      have hstep : ∀ i : Fin 3, G.Adj (u i) (u (finRotate 3 i)) := fun i ↦ by
        have ht := tgt_side f (toF i); rw [hrot i] at ht
        change (side f (toF i)).snd = u (finRotate 3 i) at ht
        rw [← ht]; exact (side f (toF i)).adj
      have hadj : ∀ i j : Fin 3, i ≠ j → G.Adj (u i) (u j) := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact hstep 0 | exact (hstep 0).symm
                | exact hstep 1 | exact (hstep 1).symm | exact hstep 2 | exact (hstep 2).symm
      obtain ⟨i, j, l, hij, hjl, hil, hd1, hd2⟩ := exists_sorted_fin3 (fun x ↦ G.degree (u x))
      have hcv : ∀ k : Fin (sides f),
          cast (congrArg TauCeti.SerreGraph.V (rfl : G.toSerreGraph = G.toSerreGraph))
            (TauCeti.PolygonalComplex.cornerVertex
              { graph := G.toSerreGraph, Face := Face, sides := sides,
                sides_pos := sides_pos, side := side, tgt_side := tgt_side } ⟨f, k⟩) =
            (side f k).fst := fun k ↦ by
        rw [cast_eq, ← TauCeti.PolygonalComplex.src_outgoing,
          TauCeti.PolygonalComplex.outgoing_def]; rfl
      refine ⟨u i, u j, u l, (hadj i j hij).ne, (hadj j l hjl).ne, (hadj i l hil).ne,
        hadj i j hij, hadj j l hjl, hadj i l hil, hd1, hd2, fun k ↦ ?_,
        ⟨toF i, hcv (toF i)⟩, ⟨toF j, hcv (toF j)⟩, ⟨toF l, hcv (toF l)⟩⟩
      dsimp only; rw [hcv k]
      have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have hjl' : j.val ≠ l.val := fun h ↦ hjl (Fin.ext h)
      have hil' : i.val ≠ l.val := fun h ↦ hil (Fin.ext h)
      have hk : k.val < 3 := by simpa only [hf] using k.isLt
      have hcases : k.val = i.val ∨ k.val = j.val ∨ k.val = l.val := by omega
      rcases hcases with h | h | h
      · exact .inl (congrArg (fun t ↦ (side f t).fst) (Fin.ext h))
      · exact .inr (.inl (congrArg (fun t ↦ (side f t).fst) (Fin.ext h)))
      · exact .inr (.inr (congrArg (fun t ↦ (side f t).fst) (Fin.ext h)))

end SimpleTriangleFaces

end SimpleGraph

/-! ### General discharging charge conservation -/

namespace Finset
section Discharging

variable {α R : Type*} [AddCommGroup R]

/-- Discharged weight on a finite set `s`: `w x` plus inflow `∑ y ∈ s, t y x` minus outflow
`∑ y ∈ s, t x y`. -/
def dischargedWeight (s : Finset α) (w : α → R) (t : α → α → R) (x : α) : R :=
  w x + (∑ y ∈ s, t y x) - ∑ y ∈ s, t x y

theorem dischargedWeight_def (s : Finset α) (w : α → R) (t : α → α → R) (x : α) :
    s.dischargedWeight w t x = w x + (∑ y ∈ s, t y x) - ∑ y ∈ s, t x y := rfl

/-- Total charge is conserved by any transfer function `t : α → α → R` on `s`. -/
theorem sum_dischargedWeight (s : Finset α) (w : α → R) (t : α → α → R) :
    ∑ x ∈ s, s.dischargedWeight w t x = ∑ x ∈ s, w x := by
  simp_rw [dischargedWeight_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := t), add_sub_cancel_right]

end Discharging
end Finset

namespace Fintype
section CoupledDischarging

variable {V F R : Type*} [Fintype V] [AddCommGroup R]

/-- Final face weight under vertex-to-face transfer `tVF`. -/
def dischargedFaceWeight (wF : F → R) (tVF : V → F → R) (f : F) : R :=
  wF f + ∑ v : V, tVF v f

theorem dischargedFaceWeight_def (wF : F → R) (tVF : V → F → R) (f : F) :
    dischargedFaceWeight wF tVF f = wF f + ∑ v : V, tVF v f := rfl

variable [Fintype F]

/-- Final vertex weight under coupled vertex-to-vertex transfer `tVV` and vertex-to-face
transfer `tVF`. -/
def dischargedVertexWeight (wV : V → R) (tVV : V → V → R) (tVF : V → F → R) (v : V) : R :=
  wV v + (∑ u : V, tVV u v) - (∑ u : V, tVV v u) - ∑ f : F, tVF v f

theorem dischargedVertexWeight_def (wV : V → R) (tVV : V → V → R) (tVF : V → F → R) (v : V) :
    dischargedVertexWeight wV tVV tVF v =
      wV v + (∑ u : V, tVV u v) - (∑ u : V, tVV v u) - ∑ f : F, tVF v f := rfl

/-- Coupled vertex--face discharging conservation law. -/
theorem sum_dischargedVertexWeight_add_sum_dischargedFaceWeight
    (wV : V → R) (wF : F → R) (tVV : V → V → R) (tVF : V → F → R) :
    (∑ v : V, dischargedVertexWeight wV tVV tVF v) +
      (∑ f : F, dischargedFaceWeight wF tVF f) =
    (∑ v : V, wV v) + ∑ f : F, wF f := by
  simp_rw [dischargedVertexWeight_def, dischargedFaceWeight_def, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hVV : ∑ v : V, ∑ u : V, tVV u v = ∑ v : V, ∑ u : V, tVV v u := Finset.sum_comm
  have hVF : ∑ f : F, ∑ v : V, tVF v f = ∑ v : V, ∑ f : F, tVF v f := Finset.sum_comm
  rw [hVV, hVF]; abel

end CoupledDischarging
end Fintype

/-! ### Reusable triangulated `completeGraph` builder and concrete witnesses -/

namespace TauCeti.SurfaceModel
open PolygonalComplex SimpleGraph
section CompleteGraphTriangulations

/-- Number of oriented sides of triangle `t = (a, b, c)` traversing `{u, v}`. -/
def triEdgeMult {n : ℕ} (t : Fin n × Fin n × Fin n) (u v : Fin n) : ℕ :=
  (if (t.1 = u ∧ t.2.1 = v) ∨ (t.1 = v ∧ t.2.1 = u) then 1 else 0) +
  (if (t.2.1 = u ∧ t.2.2 = v) ∨ (t.2.1 = v ∧ t.2.2 = u) then 1 else 0) +
  (if (t.2.2 = u ∧ t.1 = v) ∨ (t.2.2 = v ∧ t.1 = u) then 1 else 0)

/-- Total multiplicity of `{u, v}` across a list of oriented triangles. -/
def listTriEdgeMult {n : ℕ} (tris : List (Fin n × Fin n × Fin n)) (u v : Fin n) : ℕ :=
  (tris.map fun t ↦ triEdgeMult t u v).sum

/-- Decidable check that some triangle in `tris` gives a corner at `v` joining `x` and `y`. -/
def triHasStep {n : ℕ} (tris : List (Fin n × Fin n × Fin n)) (v x y : Fin n) : Bool :=
  tris.any fun t ↦
    (t.1 == v && ((t.2.1 == x && t.2.2 == y) || (t.2.1 == y && t.2.2 == x))) ||
    (t.2.1 == v && ((t.2.2 == x && t.1 == y) || (t.2.2 == y && t.1 == x))) ||
    (t.2.2 == v && ((t.1 == x && t.2.1 == y) || (t.1 == y && t.2.1 == x)))

/-- Decidable check that consecutive elements of a neighbor list are joined in `vertexLink v`. -/
def isLinkChain {n : ℕ} (tris : List (Fin n × Fin n × Fin n)) (v : Fin n) :
    List (Fin n) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => triHasStep tris v x y && isLinkChain tris v (y :: rest)

/-- Polygonal complex on `completeGraph (Fin n)` with `tris.length` triangular faces. -/
abbrev triComplex {n : ℕ} (tris : List (Fin n × Fin n × Fin n))
    (hdist : ∀ f : Fin tris.length, (tris[f]).1 ≠ (tris[f]).2.1 ∧
      (tris[f]).2.1 ≠ (tris[f]).2.2 ∧ (tris[f]).2.2 ≠ (tris[f]).1) :
    PolygonalComplex.{0, 0, 0} where
  graph := (completeGraph (Fin n)).toSerreGraph; Face := Fin tris.length
  sides _ := 3; sides_pos _ := by decide
  side f i := match i with
    | 0 => ⟨((tris[f]).1, (tris[f]).2.1), (hdist f).1⟩
    | 1 => ⟨((tris[f]).2.1, (tris[f]).2.2), (hdist f).2.1⟩
    | 2 => ⟨((tris[f]).2.2, (tris[f]).1), (hdist f).2.2⟩
  tgt_side _ i := by fin_cases i <;> rfl

private def triSidePair {n : ℕ} (t : Fin n × Fin n × Fin n) (i : Fin 3) : Fin n × Fin n :=
  match i with | 0 => (t.1, t.2.1) | 1 => (t.2.1, t.2.2) | 2 => (t.2.2, t.1)

private lemma sum_fin_eq_list_map_sum {α : Type*} (l : List α) (g : α → ℕ) :
    (∑ i : Fin l.length, g l[i]) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact (Fin.sum_univ_succ fun i : Fin (l.length + 1) ↦ g (a :: l)[i]).trans
      (by rw [List.map_cons, List.sum_cons, ← ih]; rfl)

private lemma triComplex_sideCount_rev_add {n : ℕ} (tris : List (Fin n × Fin n × Fin n))
    (hdist : ∀ f : Fin tris.length, (tris[f]).1 ≠ (tris[f]).2.1 ∧
      (tris[f]).2.1 ≠ (tris[f]).2.2 ∧ (tris[f]).2.2 ≠ (tris[f]).1)
    (e : (completeGraph (Fin n)).Dart) :
    (triComplex tris hdist).sideCount ((completeGraph (Fin n)).toSerreGraph.rev e) +
      (triComplex tris hdist).sideCount e = listTriEdgeMult tris e.fst e.snd := by
  let C := triComplex tris hdist
  let F := fun p : Fin n × Fin n ↦
    Finset.univ.filter fun q : Fin tris.length × Fin 3 ↦ triSidePair tris[q.1] q.2 = p
  have hside : ∀ (d : (completeGraph (Fin n)).Dart), C.sideCount d = (F (d.fst, d.snd)).card :=
    fun d ↦ by
      let eqv : {c : C.Corner // C.outgoing c = d} ≃
          {p : Fin tris.length × Fin 3 // triSidePair tris[p.1] p.2 = (d.fst, d.snd)} :=
        { toFun := fun ⟨⟨f, i⟩, h⟩ ↦ ⟨(f, i), by
            have h' : (C.side f i).toProd = d.toProd :=
              congrArg SimpleGraph.Dart.toProd ((C.outgoing_def _).symm.trans h)
            fin_cases i <;> exact h'⟩
          invFun := fun ⟨⟨f, i⟩, h⟩ ↦ ⟨⟨f, i⟩, by
            rw [C.outgoing_def]; apply SimpleGraph.Dart.ext; fin_cases i <;> exact h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      exact (C.sideCount_def d).trans (by
        rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype])
  have hrev_ne : (e.snd, e.fst) ≠ (e.fst, e.snd) := fun h ↦ e.adj (congrArg Prod.fst h).symm
  have hdisj : Disjoint (F (e.snd, e.fst)) (F (e.fst, e.snd)) := by
    rw [Finset.disjoint_filter]; exact fun _ _ ha hb ↦ hrev_ne (ha.symm.trans hb)
  have hunion : F (e.snd, e.fst) ∪ F (e.fst, e.snd) =
      Finset.univ.filter fun p : Fin tris.length × Fin 3 ↦
        triSidePair tris[p.1] p.2 = (e.fst, e.snd) ∨
          triSidePair tris[p.1] p.2 = (e.snd, e.fst) := by ext p; simp [F, or_comm]
  have h1 : C.sideCount e.symm = (F (e.snd, e.fst)).card := hside e.symm
  change C.sideCount e.symm + C.sideCount e = _
  rw [h1, hside e, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_filter,
    listTriEdgeMult, ← sum_fin_eq_list_map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun f _ ↦ by
    rw [Fin.sum_univ_three]
    simp [triSidePair, triEdgeMult, Prod.ext_iff, add_assoc]

private lemma triComplex_link_step {n : ℕ} (tris : List (Fin n × Fin n × Fin n))
    (hdist : ∀ f : Fin tris.length, (tris[f]).1 ≠ (tris[f]).2.1 ∧
      (tris[f]).2.1 ≠ (tris[f]).2.2 ∧ (tris[f]).2.2 ≠ (tris[f]).1)
    {v x y : Fin n} (hx : v ≠ x) (hy : v ≠ y) (hstep : triHasStep tris v x y = true) :
    Nonempty (((triComplex tris hdist).vertexLink v).Path
      ⟨⟨(v, x), hx⟩, rfl⟩ ⟨⟨(v, y), hy⟩, rfl⟩) := by
  let C := triComplex tris hdist
  rw [triHasStep, List.any_eq_true] at hstep
  obtain ⟨t, ht, hf⟩ := hstep
  obtain ⟨f, hflt, rfl⟩ := List.mem_iff_getElem.mp ht
  let fi : Fin tris.length := ⟨f, hflt⟩
  have mkCorner : ∀ (i : Fin 3) (hv : C.graph.src (C.side fi i) = v) (a b : (C.vertexLink v).V),
      a.val = C.side fi i → b.val = C.graph.rev (C.side fi ((finRotate 3).symm i)) →
      Nonempty ((C.vertexLink v).Path a b) := fun i hv a b ha hb ↦
    C.nonempty_vertexLink_path
      ⟨⟨fi, i⟩, (C.src_outgoing _).symm.trans ((congrArg C.graph.src (C.outgoing_def _)).trans hv)⟩
      (ha.trans (C.outgoing_def ⟨fi, i⟩).symm)
      (hb.trans (congrArg C.graph.rev (C.incoming_def ⟨fi, i⟩).symm))
  have mkBoth : ∀ (i : Fin 3) (hv : (C.side fi i).fst = v),
      (((C.side fi i).snd = x ∧ (C.side fi ((finRotate 3).symm i)).fst = y) ∨
       ((C.side fi i).snd = y ∧ (C.side fi ((finRotate 3).symm i)).fst = x)) →
      Nonempty ((C.vertexLink v).Path ⟨⟨(v, x), hx⟩, rfl⟩ ⟨⟨(v, y), hy⟩, rfl⟩) := fun i hv h ↦ by
    have htgt : (C.side fi ((finRotate 3).symm i)).snd = v :=
      (C.tgt_side fi ((finRotate 3).symm i)).trans (by
        change (C.side fi (finRotate 3 ((finRotate 3).symm i))).fst = v
        rw [Equiv.apply_symm_apply]; exact hv)
    rcases h with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · exact mkCorner i hv _ _
        (Dart.ext _ _ (Prod.ext hv.symm hs1.symm)) (Dart.ext _ _ (Prod.ext htgt.symm hs2.symm))
    · obtain ⟨p⟩ := mkCorner i hv ⟨⟨(v, y), hy⟩, rfl⟩ ⟨⟨(v, x), hx⟩, rfl⟩
        (Dart.ext _ _ (Prod.ext hv.symm hs1.symm)) (Dart.ext _ _ (Prod.ext htgt.symm hs2.symm))
      exact ⟨p.reverse⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
  rcases hf with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact mkBoth 0 h1 h2
  · exact mkBoth 1 h1 h2
  · exact mkBoth 2 h1 h2

private lemma triComplex_link_chain {n : ℕ} (tris : List (Fin n × Fin n × Fin n))
    (hdist : ∀ f : Fin tris.length, (tris[f]).1 ≠ (tris[f]).2.1 ∧
      (tris[f]).2.1 ≠ (tris[f]).2.2 ∧ (tris[f]).2.2 ≠ (tris[f]).1)
    {v a : Fin n} (l : List (Fin n)) (ha : v ≠ a) (hne : ∀ w ∈ l, v ≠ w)
    (hch : isLinkChain tris v (a :: l) = true) :
    ∀ w ∈ a :: l, ∀ hw : v ≠ w,
      Nonempty (((triComplex tris hdist).vertexLink v).Path
        ⟨⟨(v, a), ha⟩, rfl⟩ ⟨⟨(v, w), hw⟩, rfl⟩) := by
  induction l generalizing a with
  | nil => intro w hw _; simp only [List.mem_singleton] at hw; subst hw; exact ⟨.nil⟩
  | cons b rest ih =>
    intro w hw hvw
    simp only [isLinkChain, Bool.and_eq_true] at hch
    have hb : v ≠ b := hne b List.mem_cons_self
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ⟨.nil⟩
    · obtain ⟨p⟩ := triComplex_link_step tris hdist ha hb hch.1
      obtain ⟨q⟩ := ih hb (fun z hz ↦ hne z (List.mem_cons_of_mem b hz)) hch.2 w hmem hvw
      exact ⟨p.comp q⟩

section Builder
variable {n : ℕ} (hn : 2 ≤ n) (tris : List (Fin n × Fin n × Fin n))
  (hdist : ∀ f : Fin tris.length, (tris[f]).1 ≠ (tris[f]).2.1 ∧
    (tris[f]).2.1 ≠ (tris[f]).2.2 ∧ (tris[f]).2.2 ≠ (tris[f]).1)
  (hedge : ∀ u v : Fin n, u ≠ v → listTriEdgeMult tris u v = 2)
  (ord : Fin n → List (Fin n)) (hord_ne : ∀ v : Fin n, ∀ w ∈ ord v, v ≠ w)
  (hord_mem : ∀ v w : Fin n, v ≠ w → w ∈ ord v)
  (hord_chain : ∀ v : Fin n, isLinkChain tris v (ord v) = true)

/-- Reusable closed-triangulation builder on `completeGraph (Fin n)` from a list of oriented
triangles `tris`. -/
def ofCompleteGraphTriangles : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := triComplex tris hdist
  finite_face := inferInstanceAs (Finite (Fin tris.length))
  connected := by
    change (completeGraph (Fin n)).toSerreGraph.Connected
    rw [SimpleGraph.toSerreGraph_connected_iff]
    exact { preconnected := fun u v ↦ by
              by_cases huv : u = v
              · subst huv; exact SimpleGraph.Reachable.refl u
              · exact (show (completeGraph (Fin n)).Adj u v from huv).reachable,
            nonempty := ⟨⟨0, by omega⟩⟩ }
  hasSurfaceLink v := by
    let C := triComplex tris hdist
    have _ : Finite C.Face := inferInstanceAs (Finite (Fin tris.length))
    refine (C.hasSurfaceLink_iff v).mpr ⟨inferInstance, ?_, .inl fun e _ ↦ ?_⟩
    · cases hl : ord v with
      | nil =>
        have ⟨w, hw⟩ : ∃ w : Fin n, (v : Fin n) ≠ w := by
          by_cases hv : (v : Fin n) = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, fun h ↦ by
              have hval := congrArg Fin.val (hv.symm.trans h); simp at hval⟩
          · exact ⟨⟨0, by omega⟩, hv⟩
        exact absurd (hl ▸ hord_mem v w hw) List.not_mem_nil
      | cons a rest =>
        have ha : (v : Fin n) ≠ a := hord_ne v a (by rw [hl]; exact List.mem_cons_self)
        let base : (C.vertexLink v).V := ⟨⟨(v, a), ha⟩, rfl⟩
        refine (C.vertexLink v).connected_iff.mpr
          ⟨⟨base⟩, (C.vertexLink v).preconnected_of_forall_nonempty_path base ?_⟩
        rintro ⟨⟨⟨u, w⟩, huw⟩, hu⟩
        have hvu : u = v := hu; subst hvu
        have hch := hord_chain u; rw [hl] at hch
        exact triComplex_link_chain tris hdist rest ha
          (fun z hz ↦ hord_ne u z (by rw [hl]; exact List.mem_cons_of_mem a hz))
          hch w (by rw [← hl]; exact hord_mem u w huw) huw
    · rw [C.linkDegree_eq_sideCount_rev_add_sideCount, triComplex_sideCount_rev_add tris hdist e]
      exact hedge e.fst e.snd e.adj

/-- Every model built by `ofCompleteGraphTriangles` is closed. -/
theorem isClosed_ofCompleteGraphTriangles :
    (ofCompleteGraphTriangles hn tris hdist hedge ord hord_ne hord_mem hord_chain).IsClosed := by
  rw [isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two]
  exact fun e ↦ (triComplex_sideCount_rev_add tris hdist e).trans (hedge e.fst e.snd e.adj)

end Builder

private lemma eulerChar_ofCompleteGraphTriangles_eq {n : ℕ} {hn : 2 ≤ n}
    {tris : List (Fin n × Fin n × Fin n)}
    {hdist : ∀ f : Fin tris.length, (tris[f]).1 ≠ (tris[f]).2.1 ∧
      (tris[f]).2.1 ≠ (tris[f]).2.2 ∧ (tris[f]).2.2 ≠ (tris[f]).1}
    {hedge : ∀ u v : Fin n, u ≠ v → listTriEdgeMult tris u v = 2}
    {ord : Fin n → List (Fin n)} {hne : ∀ v : Fin n, ∀ w ∈ ord v, v ≠ w}
    {hmem : ∀ v w : Fin n, v ≠ w → w ∈ ord v}
    {hch : ∀ v : Fin n, isLinkChain tris v (ord v) = true}
    {χ : ℤ} (hχ : 2 * χ = 2 * (n : ℤ) - (tris.length : ℤ)) :
    (ofCompleteGraphTriangles hn tris hdist hedge ord hne hmem hch).eulerChar = χ := by
  set S := ofCompleteGraphTriangles hn tris hdist hedge ord hne hmem hch
  have hS : S.IsClosed := isClosed_ofCompleteGraphTriangles hn tris hdist hedge ord hne hmem hch
  have := hS.three_mul_natCard_face_eq_two_mul_geomEdge fun _ ↦ rfl
  have := S.eulerChar_def
  have hV : Nat.card S.graph.V = n := Nat.card_fin n
  have hF : Nat.card S.Face = tris.length := Nat.card_fin tris.length
  omega

/-! ### Concrete verified triangulations: $K_3, K_4, K_6, K_7, K_9$ -/

/-- Closed triangulation of the `2`-sphere (`χ = 2`) with one-skeleton $K_3$ (`2` triangles). -/
def completeGraph3Sphere : SurfaceModel.{0, 0, 0} :=
  ofCompleteGraphTriangles (n := 3) (by decide) [(0, 1, 2), (0, 2, 1)] (by decide) (by decide)
    (fun v ↦ match v with | 0 => [1, 2] | 1 => [0, 2] | 2 => [0, 1])
    (by decide) (by decide) (by decide)

/-- The $K_3$ triangulation of the `2`-sphere is a closed surface model. -/
theorem isClosed_completeGraph3Sphere : completeGraph3Sphere.IsClosed :=
  isClosed_ofCompleteGraphTriangles _ _ _ _ _ _ _ _

@[simp, grind =] theorem eulerChar_completeGraph3Sphere : completeGraph3Sphere.eulerChar = 2 :=
  eulerChar_ofCompleteGraphTriangles_eq (by decide)

/-- Closed triangulation of the `2`-sphere (`χ = 2`) with one-skeleton $K_4$ (`4` triangles). -/
def completeGraph4Sphere : SurfaceModel.{0, 0, 0} :=
  ofCompleteGraphTriangles (n := 4) (by decide)
    [(1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1)] (by decide) (by decide)
    (fun v ↦ match v with
      | 0 => [1, 3, 2] | 1 => [0, 3, 2] | 2 => [0, 3, 1] | 3 => [0, 2, 1])
    (by decide) (by decide) (by decide)

/-- The $K_4$ triangulation of the `2`-sphere is a closed surface model. -/
theorem isClosed_completeGraph4Sphere : completeGraph4Sphere.IsClosed :=
  isClosed_ofCompleteGraphTriangles _ _ _ _ _ _ _ _

@[simp, grind =] theorem eulerChar_completeGraph4Sphere : completeGraph4Sphere.eulerChar = 2 :=
  eulerChar_ofCompleteGraphTriangles_eq (by decide)

/-- Closed triangulation of the real projective plane $\mathbb{RP}^2$ (`χ = 1`, non-orientable)
with one-skeleton $K_6$ (`10` triangles). -/
def completeGraph6ProjectivePlane : SurfaceModel.{0, 0, 0} :=
  ofCompleteGraphTriangles (n := 6) (by decide)
    [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
     (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3)]
    (by decide) (by decide)
    (fun v ↦ match v with
      | 0 => [1, 2, 3, 4, 5] | 1 => [0, 2, 4, 3, 5] | 2 => [0, 1, 4, 5, 3]
      | 3 => [0, 2, 5, 1, 4] | 4 => [0, 3, 1, 2, 5] | 5 => [0, 4, 2, 3, 1])
    (by decide) (by decide) (by decide)

/-- The $K_6$ triangulation of $\mathbb{RP}^2$ is a closed surface model. -/
theorem isClosed_completeGraph6ProjectivePlane : completeGraph6ProjectivePlane.IsClosed :=
  isClosed_ofCompleteGraphTriangles _ _ _ _ _ _ _ _

@[simp, grind =] theorem eulerChar_completeGraph6ProjectivePlane :
    completeGraph6ProjectivePlane.eulerChar = 1 :=
  eulerChar_ofCompleteGraphTriangles_eq (by decide)

/-- The $K_6$ triangulation of $\mathbb{RP}^2$ is non-orientable: faces `5, 7, 9, 6, 8` form an
odd `5`-cycle of faces pairwise sharing darts in the same direction. -/
theorem not_isOrientable_completeGraph6ProjectivePlane :
    ¬ completeGraph6ProjectivePlane.IsOrientable := by
  rw [completeGraph6ProjectivePlane.isOrientable_iff]
  rintro ⟨σ, hσ⟩
  have hne : ∀ {f₁ f₂ : Fin 10} {k₁ k₂ : Fin 3}, f₁ ≠ f₂ →
      completeGraph6ProjectivePlane.side f₁ k₁ = completeGraph6ProjectivePlane.side f₂ k₂ →
      σ f₁ ≠ σ f₂ := by
    intro f₁ f₂ k₁ k₂ hff hside hsame
    let S := completeGraph6ProjectivePlane
    have hout : S.outgoing ⟨f₁, k₁⟩ = S.outgoing ⟨f₂, k₂⟩ := by
      rw [S.outgoing_def, S.outgoing_def]; exact hside
    have hor := hσ ⟨f₁, k₁⟩ ⟨f₂, k₂⟩ (fun h ↦ hff (congrArg Sigma.fst h))
      (congrArg S.graph.toGeomEdge hout)
    cases hs : σ f₁
    · have hs' : σ f₂ = false := hsame.symm.trans hs
      rw [S.orientedSide_of_eq_false hs', S.orientedSide_of_eq_false hs,
        hout, SerreGraph.rev_rev] at hor
      exact S.graph.rev_ne _ hor
    · have hs' : σ f₂ = true := hsame.symm.trans hs
      rw [S.orientedSide_of_eq_true hs', S.orientedSide_of_eq_true hs, hout] at hor
      exact S.graph.rev_ne _ hor.symm
  have h57 : σ (5 : Fin 10) ≠ σ (7 : Fin 10) := hne (k₁ := 2) (k₂ := 1) (by decide) rfl
  have h79 : σ (7 : Fin 10) ≠ σ (9 : Fin 10) := hne (k₁ := 2) (k₂ := 1) (by decide) rfl
  have h96 : σ (9 : Fin 10) ≠ σ (6 : Fin 10) := hne (k₁ := 2) (k₂ := 1) (by decide) rfl
  have h68 : σ (6 : Fin 10) ≠ σ (8 : Fin 10) := hne (k₁ := 2) (k₂ := 1) (by decide) rfl
  have h85 : σ (8 : Fin 10) ≠ σ (5 : Fin 10) := hne (k₁ := 2) (k₂ := 1) (by decide) rfl
  cases hs5 : σ (5 : Fin 10) <;> cases hs7 : σ (7 : Fin 10) <;> cases hs9 : σ (9 : Fin 10) <;>
    cases hs6 : σ (6 : Fin 10) <;> cases hs8 : σ (8 : Fin 10) <;> simp_all

/-- Closed triangulation of the torus $T^2$ (`χ = 0`) with one-skeleton $K_7$ (`14` triangles). -/
def completeGraph7Torus : SurfaceModel.{0, 0, 0} :=
  ofCompleteGraphTriangles (n := 7) (by decide)
    [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2),
     (0, 3, 2), (1, 4, 3), (2, 5, 4), (3, 6, 5), (4, 0, 6), (5, 1, 0), (6, 2, 1)]
    (by decide) (by decide)
    (fun v ↦ match v with
      | 0 => [1, 3, 2, 6, 4, 5] | 1 => [0, 3, 4, 2, 6, 5] | 2 => [0, 6, 1, 4, 5, 3]
      | 3 => [0, 1, 4, 6, 5, 2] | 4 => [0, 5, 2, 1, 3, 6] | 5 => [0, 4, 2, 3, 6, 1]
      | 6 => [0, 2, 1, 5, 3, 4])
    (by decide) (by decide) (by decide)

/-- The $K_7$ triangulation of the torus $T^2$ is a closed surface model. -/
theorem isClosed_completeGraph7Torus : completeGraph7Torus.IsClosed :=
  isClosed_ofCompleteGraphTriangles _ _ _ _ _ _ _ _

@[simp, grind =] theorem eulerChar_completeGraph7Torus : completeGraph7Torus.eulerChar = 0 :=
  eulerChar_ofCompleteGraphTriangles_eq (by decide)

/-- Closed triangulation of the non-orientable surface $N_5$ (`χ = -3`) with one-skeleton $K_9$
(`24` triangles). -/
def completeGraph9N5 : SurfaceModel.{0, 0, 0} :=
  ofCompleteGraphTriangles (n := 9) (by decide)
    [(8, 0, 1), (8, 1, 2), (8, 2, 3), (8, 3, 4), (8, 4, 5), (8, 5, 6), (8, 6, 7), (8, 7, 0),
     (0, 1, 3), (0, 2, 4), (0, 2, 5), (0, 3, 6), (0, 4, 6), (0, 5, 7), (1, 2, 6), (1, 3, 7),
     (1, 4, 5), (1, 4, 6), (1, 5, 7), (2, 3, 5), (2, 4, 7), (2, 6, 7), (3, 4, 7), (3, 5, 6)]
    (by decide) (by decide)
    (fun v ↦ match v with
      | 0 => [1, 8, 7, 5, 2, 4, 6, 3] | 1 => [0, 8, 2, 6, 4, 5, 7, 3]
      | 2 => [0, 4, 7, 6, 1, 8, 3, 5] | 3 => [0, 1, 7, 4, 8, 2, 5, 6]
      | 4 => [0, 2, 7, 3, 8, 5, 1, 6] | 5 => [0, 2, 3, 6, 8, 4, 1, 7]
      | 6 => [0, 3, 5, 8, 7, 2, 1, 4] | 7 => [0, 8, 6, 2, 4, 3, 1, 5]
      | 8 => [0, 1, 2, 3, 4, 5, 6, 7])
    (by decide) (by decide) (by decide)

/-- The $K_9$ triangulation of $N_5$ is a closed surface model. -/
theorem isClosed_completeGraph9N5 : completeGraph9N5.IsClosed :=
  isClosed_ofCompleteGraphTriangles _ _ _ _ _ _ _ _

@[simp, grind =] theorem eulerChar_completeGraph9N5 : completeGraph9N5.eulerChar = -3 :=
  eulerChar_ofCompleteGraphTriangles_eq (by decide)

end CompleteGraphTriangulations
end TauCeti.SurfaceModel

/-! ### Complete-graph embedding witnesses and nontrivial separation -/

namespace SimpleGraph
section EmbeddingWitnesses
open TauCeti TauCeti.SurfaceModel

/-- $K_3$ embeds cellularly in the `2`-sphere (`χ = 2`). -/
theorem hasClosedSurfaceEmbedding_completeGraph_fin3 :
    (completeGraph (Fin 3)).HasClosedSurfaceEmbedding 2 :=
  ⟨_, isClosed_completeGraph3Sphere, eulerChar_completeGraph3Sphere, ⟨SerreGraph.Iso.refl _⟩⟩

/-- $K_4$ embeds cellularly in the `2`-sphere (`χ = 2`). -/
theorem hasClosedSurfaceEmbedding_completeGraph_fin4 :
    (completeGraph (Fin 4)).HasClosedSurfaceEmbedding 2 :=
  ⟨_, isClosed_completeGraph4Sphere, eulerChar_completeGraph4Sphere, ⟨SerreGraph.Iso.refl _⟩⟩

/-- $K_6$ embeds cellularly in the real projective plane $\mathbb{RP}^2$ (`χ = 1`). -/
theorem hasClosedSurfaceEmbedding_completeGraph_fin6 :
    (completeGraph (Fin 6)).HasClosedSurfaceEmbedding 1 :=
  ⟨_, isClosed_completeGraph6ProjectivePlane, eulerChar_completeGraph6ProjectivePlane,
    ⟨SerreGraph.Iso.refl _⟩⟩

/-- $K_7$ embeds cellularly in the torus $T^2$ (`χ = 0`). -/
theorem hasClosedSurfaceEmbedding_completeGraph_fin7 :
    (completeGraph (Fin 7)).HasClosedSurfaceEmbedding 0 :=
  ⟨_, isClosed_completeGraph7Torus, eulerChar_completeGraph7Torus, ⟨SerreGraph.Iso.refl _⟩⟩

/-- $K_9$ embeds cellularly in the non-orientable surface $N_5$ (`χ = -3`). -/
theorem hasClosedSurfaceEmbedding_completeGraph_fin9 :
    (completeGraph (Fin 9)).HasClosedSurfaceEmbedding (-3) :=
  ⟨_, isClosed_completeGraph9N5, eulerChar_completeGraph9N5, ⟨SerreGraph.Iso.refl _⟩⟩

/-- Nontrivial positive and negative separation witnesses for `HasClosedSurfaceEmbedding`. -/
theorem exists_nontrivial_hasClosedSurfaceEmbedding_and_not :
    (∃ (V : Type) (G : SimpleGraph V), Nontrivial V ∧ G.HasClosedSurfaceEmbedding 2) ∧
      (∃ (V : Type) (G : SimpleGraph V), Nontrivial V ∧
        ∀ ε : ℤ, ¬ G.HasClosedSurfaceEmbedding ε) :=
  ⟨⟨Fin 3, completeGraph (Fin 3), inferInstance, hasClosedSurfaceEmbedding_completeGraph_fin3⟩,
    ⟨Fin 2, ⊥, inferInstance, not_hasClosedSurfaceEmbedding_bot_fin2⟩⟩

end EmbeddingWitnesses
end SimpleGraph
