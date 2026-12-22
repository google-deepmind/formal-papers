module

public import PaperLib.Analysis.MetricGraph.Gluing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Basic

/-!
# Equilateral Metric Realizations of Simple Graphs and Local Branch Order

Bridges combinatorial simple graphs and intrinsic metric-graph topology on compact rayless
equilateral realizations:

1. **Equilateral realization (`SimpleGraph.toEquilateralMetricGraph`)**: equips `G : SimpleGraph V`
   with uniform bounded-edge length `L > 0` on `(V, G.edgeSet, Empty)` via `Quot.out`, proving
   looplessness, `HasPosInfEdgeLen`, combinatorial compactness, walk-connectivity equivalence,
   half-edge-to-neighbor bijection `SimpleGraph.incidHalfEdgeToEquilateralEquiv`, exact degree
   agreement `SimpleGraph.vertexDegree_toEquilateralMetricGraph`, functorial isomorphism lift,
   and degree-multiset `CombIso` obstruction.
2. **Topological local branch order (`MetricGraph.HasBranchOrder`)**: defines local punctured
   connected-neighborhood component count, proves uniqueness, open-subspace locality, homeomorphism
   and isometry invariance, evaluates `2` on interior edge/ray points and `Γ.vertexDegree v` on
   finite-degree vertices, yields topological and isometric non-isomorphism at degrees `d ≠ 2`,
   and includes benchmark witnesses (`K₂` vs `segmentGraph`, `K_{1,3}` vs `P₄`, and degree-`2`
   sharpness `K₂(2)` vs `P₃(1)`).

## Main declarations

- `SimpleGraph.toEquilateralMetricGraph`, `SimpleGraph.toEquilateralMetricGraph_endpoints`,
  `SimpleGraph.toEquilateralMetricGraph_hasPosInfEdgeLen`,
  `SimpleGraph.toEquilateralMetricGraph_isCompactGraph`,
  `SimpleGraph.toEquilateralMetricGraph_isFiniteGraph`,
  `SimpleGraph.Preconnected.toEquilateralMetricGraph_isPreconnected`,
  `SimpleGraph.Connected.toEquilateralMetricGraph_isConnected`,
  `SimpleGraph.incidHalfEdgeToEquilateralEquiv`,
  `SimpleGraph.vertexDegree_toEquilateralMetricGraph`,
  `SimpleGraph.Iso.toEquilateralMetricGraphCombIso`,
  `SimpleGraph.isEmpty_combIso_toEquilateralMetricGraph_of_degree_multiset_ne`
- `MetricGraph.HasBranchOrder`, `MetricGraph.HasBranchOrder.unique`,
  `MetricGraph.IsOpen.hasBranchOrder_iff`, `MetricGraph.hasBranchOrder_iff_of_homeomorph`,
  `MetricGraph.hasBranchOrder_iff_of_isometryEquiv`, `MetricGraph.hasBranchOrder_real`,
  `MetricGraph.hasBranchOrder_edge`, `MetricGraph.hasBranchOrder_ray`,
  `MetricGraph.hasBranchOrder_vertex`, `MetricGraph.hasBranchOrder_vertex_iff`,
  `MetricGraph.vertexDegreeSubtypeEquivHasBranchOrder`,
  `MetricGraph.isEmpty_homeomorph_toEquilateralMetricGraph_of_ncard_degree_ne`,
  `MetricGraph.isEmpty_isometryEquiv_toEquilateralMetricGraph_of_ncard_degree_ne`
- `MetricGraph.completeTwoEquilateralCombIsoSegment`,
  `MetricGraph.exists_four_vertex_tree_equilateral_separation_witness`,
  `MetricGraph.exists_degree_two_sharpness_isometryEquiv_witness`

## References

* John Stewart Fabila-Carrasco, Fernando Lledó, Olaf Post, *Isospectral graphs via spectral
  bracketing*, arXiv:2207.03924 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Equilateral Metric Realization of a Simple Graph -/

namespace SimpleGraph

section EquilateralDef

variable {V : Type*} (G : SimpleGraph V) (L : ℝ) (hL : 0 < L)

/-- Canonical rayless equilateral metric multigraph of uniform edge length `L > 0` associated with
a simple graph `G`, on `(V, G.edgeSet, Empty)` with `(Quot.out e.1).1` and `(Quot.out e.1).2`. -/
noncomputable def toEquilateralMetricGraph : MetricGraph V G.edgeSet Empty :=
  MetricGraph.ofEdgeLen (fun e ↦ (Quot.out e.val).1) (fun e ↦ (Quot.out e.val).2)
    (fun _ ↦ L) (fun _ ↦ hL) Empty.elim

lemma toEquilateralMetricGraph_def :
    G.toEquilateralMetricGraph L hL =
      MetricGraph.ofEdgeLen (fun e ↦ (Quot.out e.val).1) (fun e ↦ (Quot.out e.val).2)
        (fun _ ↦ L) (fun _ ↦ hL) Empty.elim := rfl

@[simp, grind =] lemma toEquilateralMetricGraph_src (e : G.edgeSet) :
    (G.toEquilateralMetricGraph L hL).src e = (Quot.out e.val).1 := rfl

@[simp, grind =] lemma toEquilateralMetricGraph_tgt (e : G.edgeSet) :
    (G.toEquilateralMetricGraph L hL).tgt e = (Quot.out e.val).2 := rfl

@[simp, grind =] lemma toEquilateralMetricGraph_edgeLen (e : G.edgeSet) :
    (G.toEquilateralMetricGraph L hL).edgeLen e = L := rfl

@[simp, grind =] lemma toEquilateralMetricGraph_rayOrigin :
    (G.toEquilateralMetricGraph L hL).rayOrigin = Empty.elim := rfl

/-- The unordered endpoint pair of every edge `e` in `G.toEquilateralMetricGraph L hL` is `e.1`. -/
@[grind =] theorem toEquilateralMetricGraph_endpoints (e : G.edgeSet) :
    s((G.toEquilateralMetricGraph L hL).src e, (G.toEquilateralMetricGraph L hL).tgt e) = e.val :=
  Sym2.mk_fst_out_snd_out e.val

/-- For every edge `e : G.edgeSet`, `src e` and `tgt e` are adjacent in `G`. -/
theorem toEquilateralMetricGraph_adj (e : G.edgeSet) :
    G.Adj ((G.toEquilateralMetricGraph L hL).src e) ((G.toEquilateralMetricGraph L hL).tgt e) := by
  rw [← G.mem_edgeSet, G.toEquilateralMetricGraph_endpoints L hL e]; exact e.property

/-- Every bounded edge of `G.toEquilateralMetricGraph L hL` has distinct endpoints. -/
theorem toEquilateralMetricGraph_src_ne_tgt (e : G.edgeSet) :
    (G.toEquilateralMetricGraph L hL).src e ≠ (G.toEquilateralMetricGraph L hL).tgt e :=
  (G.toEquilateralMetricGraph_adj L hL e).ne

/-- Every equilateral metric realization has positive infimal bounded-edge length. -/
theorem toEquilateralMetricGraph_hasPosInfEdgeLen :
    (G.toEquilateralMetricGraph L hL).HasPosInfEdgeLen := ⟨L, hL, fun _ ↦ le_rfl⟩

/-- Automatic `Fact` instance witnessing `HasPosInfEdgeLen` for `G.toEquilateralMetricGraph L hL`.
-/
instance instFactHasPosInfEdgeLenToEquilateralMetricGraph :
    Fact (G.toEquilateralMetricGraph L hL).HasPosInfEdgeLen :=
  ⟨G.toEquilateralMetricGraph_hasPosInfEdgeLen L hL⟩

/-- When `V` is finite, `G.toEquilateralMetricGraph L hL` is combinatorially compact. -/
theorem toEquilateralMetricGraph_isCompactGraph [Finite V] :
    (G.toEquilateralMetricGraph L hL).IsCompactGraph := by
  classical cases nonempty_fintype V; exact ⟨inferInstance, inferInstance⟩

private noncomputable def walkToEquilateral {u w : V} :
    G.Walk u w → (G.toEquilateralMetricGraph L hL).Walk u w
  | .nil => .nil u
  | .cons (v := z) hadj p => by
      classical
      let e : G.edgeSet := ⟨s(u, z), G.mem_edgeSet.mpr hadj⟩
      have hend := G.toEquilateralMetricGraph_endpoints L hL e
      exact if hs : (G.toEquilateralMetricGraph L hL).src e = u ∧
          (G.toEquilateralMetricGraph L hL).tgt e = z then
        .consFwd e hs.1 hs.2 (walkToEquilateral p)
      else .consBwd e ((Sym2.eq_iff.mp hend).resolve_left hs).2
        ((Sym2.eq_iff.mp hend).resolve_left hs).1 (walkToEquilateral p)

private lemma reachable_of_equilateralWalk {G : SimpleGraph V} {L : ℝ} {hL : 0 < L} {u w : V}
    (p : (G.toEquilateralMetricGraph L hL).Walk u w) : G.Reachable u w := by
  induction p with
  | nil _ => exact Reachable.rfl
  | consFwd e hs ht _ ih =>
      exact (hs ▸ ht ▸ (G.toEquilateralMetricGraph_adj L hL e).reachable).trans ih
  | consBwd e ht hs _ ih =>
      exact (ht ▸ hs ▸ (G.toEquilateralMetricGraph_adj L hL e).symm.reachable).trans ih

/-- A preconnected simple graph induces a walk-preconnected equilateral metric graph. -/
theorem Preconnected.toEquilateralMetricGraph_isPreconnected {G : SimpleGraph V}
    (hG : G.Preconnected) (L : ℝ) (hL : 0 < L) :
    (G.toEquilateralMetricGraph L hL).IsPreconnected := fun u w ↦ by
  obtain ⟨p⟩ := hG u w; exact ⟨G.walkToEquilateral L hL p⟩

/-- `G.toEquilateralMetricGraph L hL` is walk-preconnected if and only if `G` is preconnected. -/
@[simp, grind =] theorem toEquilateralMetricGraph_isPreconnected_iff :
    (G.toEquilateralMetricGraph L hL).IsPreconnected ↔ G.Preconnected :=
  ⟨fun h u w ↦ let ⟨p⟩ := h u w; reachable_of_equilateralWalk p,
   fun h ↦ h.toEquilateralMetricGraph_isPreconnected L hL⟩

/-- A connected simple graph induces a connected equilateral metric graph. -/
theorem Connected.toEquilateralMetricGraph_isConnected {G : SimpleGraph V}
    (hG : G.Connected) (L : ℝ) (hL : 0 < L) : (G.toEquilateralMetricGraph L hL).IsConnected :=
  ⟨hG.nonempty, hG.preconnected.toEquilateralMetricGraph_isPreconnected L hL⟩

/-- `G.toEquilateralMetricGraph L hL` is connected if and only if `G` is connected. -/
@[simp, grind =] theorem toEquilateralMetricGraph_isConnected_iff :
    (G.toEquilateralMetricGraph L hL).IsConnected ↔ G.Connected :=
  ⟨fun ⟨hne, hpre⟩ ↦
    { preconnected := (G.toEquilateralMetricGraph_isPreconnected_iff L hL).mp hpre
      nonempty := hne },
   fun h ↦ h.toEquilateralMetricGraph_isConnected L hL⟩

/-- On a finite vertex type, a connected simple graph with an edge induces an `IsFiniteGraph`. -/
theorem toEquilateralMetricGraph_isFiniteGraph [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.edgeSet.Nonempty) (L : ℝ) (hL : 0 < L) :
    (G.toEquilateralMetricGraph L hL).IsFiniteGraph := by
  classical cases nonempty_fintype V
  rw [MetricGraph.isFiniteGraph_iff_connected_and_finite_edges]
  obtain ⟨e, he⟩ := hne
  exact ⟨hG.toEquilateralMetricGraph_isConnected L hL, ⟨.inl ⟨e, he⟩⟩, inferInstance, inferInstance⟩

/-- Characterization of `IsFiniteGraph` for finite-vertex equilateral realizations. -/
theorem toEquilateralMetricGraph_isFiniteGraph_iff [Finite V] :
    (G.toEquilateralMetricGraph L hL).IsFiniteGraph ↔ G.Connected ∧ G.edgeSet.Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hne⟩ ↦ toEquilateralMetricGraph_isFiniteGraph hG hne L hL⟩
  rw [MetricGraph.isFiniteGraph_iff_connected_and_finite_edges] at h
  rcases h with ⟨hconn, ⟨e | r⟩, -, -⟩
  · exact ⟨(G.toEquilateralMetricGraph_isConnected_iff L hL).mp hconn, ⟨e.val, e.property⟩⟩
  · exact r.elim

/-- On a finite nontrivial vertex type, every connected simple graph induces an `IsFiniteGraph`. -/
theorem Connected.toEquilateralMetricGraph_isFiniteGraph_of_nontrivial [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (L : ℝ) (hL : 0 < L) :
    (G.toEquilateralMetricGraph L hL).IsFiniteGraph := by
  obtain ⟨u, w, huw⟩ := exists_pair_ne V
  obtain ⟨_ | ⟨hadj, _⟩⟩ := hG u w
  · exact (huw rfl).elim
  · exact toEquilateralMetricGraph_isFiniteGraph hG ⟨s(u, _), G.mem_edgeSet.mpr hadj⟩ L hL

/-- Canonical bijection between incident half-edges at `v` in `G.toEquilateralMetricGraph L hL`
and combinatorial neighbors `G.neighborSet v`. -/
noncomputable def incidHalfEdgeToEquilateralEquiv (v : V) :
    (G.toEquilateralMetricGraph L hL).IncidHalfEdge v ≃ G.neighborSet v where
  toFun
    | .outEdge e hs => ⟨(G.toEquilateralMetricGraph L hL).tgt e,
        hs ▸ G.toEquilateralMetricGraph_adj L hL e⟩
    | .inEdge e ht => ⟨(G.toEquilateralMetricGraph L hL).src e,
        ht ▸ (G.toEquilateralMetricGraph_adj L hL e).symm⟩
    | .ray r _ => r.elim
  invFun w := by
    classical
    let e : G.edgeSet := ⟨s(v, w.val), G.mem_edgeSet.mpr w.property⟩
    exact if hs : (G.toEquilateralMetricGraph L hL).src e = v then .outEdge e hs
      else .inEdge e <| by
        have hend : s((G.toEquilateralMetricGraph L hL).src e,
            (G.toEquilateralMetricGraph L hL).tgt e) = s(v, w.val) :=
          G.toEquilateralMetricGraph_endpoints L hL e
        exact ((Sym2.eq_iff.mp hend).resolve_left fun h ↦ hs h.1).2
  left_inv h := by
    classical
    cases h with
    | outEdge e hs =>
        dsimp only
        set e' : G.edgeSet := ⟨s(v, (G.toEquilateralMetricGraph L hL).tgt e),
          G.mem_edgeSet.mpr (hs ▸ G.toEquilateralMetricGraph_adj L hL e)⟩
        have he' : e' = e := Subtype.ext <| by
          change s(v, (G.toEquilateralMetricGraph L hL).tgt e) = e.val
          rw [← hs]; exact G.toEquilateralMetricGraph_endpoints L hL e
        split_ifs with hs'
        · have hcongr : ∀ e₀ (_ : e₀ = e)
              (hs₀ : (G.toEquilateralMetricGraph L hL).src e₀ = v),
              (MetricGraph.IncidHalfEdge.outEdge e₀ hs₀ :
                (G.toEquilateralMetricGraph L hL).IncidHalfEdge v) = .outEdge e hs := by
            rintro _ rfl _; rfl
          exact hcongr e' he' hs'
        · exact absurd ((congrArg (G.toEquilateralMetricGraph L hL).src he').trans hs) hs'
    | inEdge e ht =>
        dsimp only
        set e' : G.edgeSet := ⟨s(v, (G.toEquilateralMetricGraph L hL).src e),
          G.mem_edgeSet.mpr (ht ▸ (G.toEquilateralMetricGraph_adj L hL e).symm)⟩
        have he' : e' = e := Subtype.ext <| by
          change s(v, (G.toEquilateralMetricGraph L hL).src e) = e.val
          rw [← ht, Sym2.eq_swap]; exact G.toEquilateralMetricGraph_endpoints L hL e
        split_ifs with hs'
        · exact absurd (((congrArg (G.toEquilateralMetricGraph L hL).src he').symm.trans hs'
            |>.trans ht.symm)) (G.toEquilateralMetricGraph_src_ne_tgt L hL e)
        · have hcongr : ∀ e₀ (_ : e₀ = e)
              (ht₀ : (G.toEquilateralMetricGraph L hL).tgt e₀ = v),
              (MetricGraph.IncidHalfEdge.inEdge e₀ ht₀ :
                (G.toEquilateralMetricGraph L hL).IncidHalfEdge v) = .inEdge e ht := by
            rintro _ rfl _; rfl
          exact hcongr e' he' _
    | ray r _ => exact r.elim
  right_inv w := by
    classical
    let e : G.edgeSet := ⟨s(v, w.val), G.mem_edgeSet.mpr w.property⟩
    have hend := G.toEquilateralMetricGraph_endpoints L hL e
    dsimp only; split_ifs with hs
    · refine Subtype.ext ?_
      rcases Sym2.eq_iff.mp hend with ⟨_, htw⟩ | ⟨hsw, _⟩
      · exact htw
      · exact absurd (hs.symm.trans hsw) w.property.ne
    · refine Subtype.ext ?_
      rcases Sym2.eq_iff.mp hend with ⟨hsv, _⟩ | ⟨hsw, _⟩
      · exact (hs hsv).elim
      · exact hsw

/-- Metric-graph vertex degree of `G.toEquilateralMetricGraph L hL` equals `G.degree v`. -/
@[simp, grind =] theorem vertexDegree_toEquilateralMetricGraph (v : V) [Fintype (G.neighborSet v)] :
    (G.toEquilateralMetricGraph L hL).vertexDegree v = G.degree v := by
  rw [MetricGraph.vertexDegree_def, Nat.card_congr (G.incidHalfEdgeToEquilateralEquiv L hL v),
    Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

end EquilateralDef

section EquilateralIso

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Functorial lift of `φ : G₁ ≃g G₂` to a combinatorial metric-graph isomorphism between
equilateral realizations of common edge length `L > 0`. -/
noncomputable def Iso.toEquilateralMetricGraphCombIso (φ : G₁ ≃g G₂) (L : ℝ) (hL : 0 < L) :
    MetricGraph.CombIso (G₁.toEquilateralMetricGraph L hL)
      (G₂.toEquilateralMetricGraph L hL) where
  vEquiv := φ.toEquiv
  bEdgeEquiv := φ.mapEdgeSet
  rayEquiv := Equiv.refl Empty
  edgeLen_eq _ := rfl
  endpoints_eq e := by
    rw [G₂.toEquilateralMetricGraph_endpoints L hL]
    change Sym2.map φ e.val = s(φ ((G₁.toEquilateralMetricGraph L hL).src e),
      φ ((G₁.toEquilateralMetricGraph L hL).tgt e))
    rw [← G₁.toEquilateralMetricGraph_endpoints L hL e, Sym2.map_mk]
  rayOrigin_eq r := r.elim

@[simp, grind =] lemma Iso.toEquilateralMetricGraphCombIso_vEquiv (φ : G₁ ≃g G₂) (L : ℝ)
    (hL : 0 < L) : (φ.toEquilateralMetricGraphCombIso L hL).vEquiv = φ.toEquiv := rfl

@[simp, grind =] lemma Iso.toEquilateralMetricGraphCombIso_bEdgeEquiv (φ : G₁ ≃g G₂) (L : ℝ)
    (hL : 0 < L) : (φ.toEquilateralMetricGraphCombIso L hL).bEdgeEquiv = φ.mapEdgeSet := rfl

@[simp, grind =] lemma Iso.toEquilateralMetricGraphCombIso_rayEquiv (φ : G₁ ≃g G₂) (L : ℝ)
    (hL : 0 < L) : (φ.toEquilateralMetricGraphCombIso L hL).rayEquiv = Equiv.refl Empty := rfl

/-- Any `CombIso` between equilateral realizations of finite simple graphs preserves degree
multisets. -/
theorem degree_multiset_eq_of_combIso_toEquilateralMetricGraph [Fintype V₁] [Fintype V₂]
    [∀ v, Fintype (G₁.neighborSet v)] [∀ w, Fintype (G₂.neighborSet w)]
    {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    (ψ : MetricGraph.CombIso (G₁.toEquilateralMetricGraph L₁ hL₁)
      (G₂.toEquilateralMetricGraph L₂ hL₂)) :
    (Finset.univ : Finset V₁).val.map (fun v ↦ G₁.degree v) =
      (Finset.univ : Finset V₂).val.map (fun w ↦ G₂.degree w) := by
  have huniv : (Finset.univ : Finset V₂).val = (Finset.univ : Finset V₁).val.map ψ.vEquiv := by
    simp
  rw [huniv, Multiset.map_map]
  refine congrArg (fun f ↦ (Finset.univ : Finset V₁).val.map f) (funext fun v ↦ ?_)
  have hdeg := ψ.vertexDegree_eq v
  rw [G₁.vertexDegree_toEquilateralMetricGraph L₁ hL₁,
    G₂.vertexDegree_toEquilateralMetricGraph L₂ hL₂] at hdeg
  exact hdeg.symm

/-- Degree-multiset obstruction to combinatorial metric-graph isomorphism between equilateral
realizations. -/
theorem isEmpty_combIso_toEquilateralMetricGraph_of_degree_multiset_ne [Fintype V₁] [Fintype V₂]
    [∀ v, Fintype (G₁.neighborSet v)] [∀ w, Fintype (G₂.neighborSet w)]
    (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hne : (Finset.univ : Finset V₁).val.map (fun v ↦ G₁.degree v) ≠
      (Finset.univ : Finset V₂).val.map (fun w ↦ G₂.degree w)) :
    IsEmpty (MetricGraph.CombIso (G₁.toEquilateralMetricGraph L₁ hL₁)
      (G₂.toEquilateralMetricGraph L₂ hL₂)) :=
  ⟨fun ψ ↦ hne (degree_multiset_eq_of_combIso_toEquilateralMetricGraph ψ)⟩

end EquilateralIso

end SimpleGraph

/-! ### 2. Topological Local Branch Order and Metric/Topological Rigidity -/

namespace MetricGraph

section BranchOrderGeneral

/-- Topological local branch order `d : ℕ` of `p : X`: `p` admits a neighborhood basis of
connected open sets, and on some open neighborhood `U` of `p`, every connected open `V ⊆ U`
containing `p` satisfies `Finite (ConnectedComponents ↥(V \ {p}))` and `Nat.card (...) = d`. -/
def HasBranchOrder {X : Type*} [TopologicalSpace X] (p : X) (d : ℕ) : Prop :=
  (∀ W ∈ 𝓝 p, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ _root_.IsConnected V) ∧
  ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    ∀ V : Set X, IsOpen V → p ∈ V → V ⊆ U → _root_.IsConnected V →
      Finite (ConnectedComponents ↥(V \ {p})) ∧
        Nat.card (ConnectedComponents ↥(V \ {p})) = d

lemma hasBranchOrder_def {X : Type*} [TopologicalSpace X] (p : X) (d : ℕ) :
    HasBranchOrder p d =
      ((∀ W ∈ 𝓝 p, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ _root_.IsConnected V) ∧
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
        ∀ V : Set X, IsOpen V → p ∈ V → V ⊆ U → _root_.IsConnected V →
          Finite (ConnectedComponents ↥(V \ {p})) ∧
            Nat.card (ConnectedComponents ↥(V \ {p})) = d) := rfl

@[grind =] lemma hasBranchOrder_iff {X : Type*} [TopologicalSpace X] {p : X} {d : ℕ} :
    HasBranchOrder p d ↔
      (∀ W ∈ 𝓝 p, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ _root_.IsConnected V) ∧
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
        ∀ V : Set X, IsOpen V → p ∈ V → V ⊆ U → _root_.IsConnected V →
          Finite (ConnectedComponents ↥(V \ {p})) ∧
            Nat.card (ConnectedComponents ↥(V \ {p})) = d := Iff.rfl

/-- Local branch order is unique whenever it exists. -/
theorem HasBranchOrder.unique {X : Type*} [TopologicalSpace X] {p : X} {d₁ d₂ : ℕ}
    (h₁ : HasBranchOrder p d₁) (h₂ : HasBranchOrder p d₂) : d₁ = d₂ := by
  obtain ⟨hbasis, U₁, hU₁_open, hp₁, hU₁⟩ := h₁
  obtain ⟨_, U₂, hU₂_open, hp₂, hU₂⟩ := h₂
  obtain ⟨V, hV_open, hpV, hVU, hV_conn⟩ :=
    hbasis (U₁ ∩ U₂) ((hU₁_open.inter hU₂_open).mem_nhds ⟨hp₁, hp₂⟩)
  exact ((hU₁ V hV_open hpV (hVU.trans inter_subset_left) hV_conn).2.symm).trans
    (hU₂ V hV_open hpV (hVU.trans inter_subset_right) hV_conn).2

private lemma isConnected_subtype_image {X : Type*} [TopologicalSpace X] {O : Set X} {s : Set O} :
    _root_.IsConnected (Subtype.val '' s) ↔ _root_.IsConnected s :=
  and_congr Set.image_nonempty Topology.IsInducing.subtypeVal.isPreconnected_image

private noncomputable def homeomorphConnectedComponents {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) : ConnectedComponents A ≃ ConnectedComponents B where
  toFun := Quotient.map' e fun _ _ h ↦ connectedComponent_eq_iff_mem.mpr <|
    (isPreconnected_connectedComponent.image e e.continuous.continuousOn).subset_connectedComponent
      (mem_image_of_mem e mem_connectedComponent)
      (mem_image_of_mem e (connectedComponent_eq_iff_mem.mp h))
  invFun := Quotient.map' e.symm fun _ _ h ↦ connectedComponent_eq_iff_mem.mpr <|
    (isPreconnected_connectedComponent.image e.symm
      e.symm.continuous.continuousOn).subset_connectedComponent
      (mem_image_of_mem e.symm mem_connectedComponent)
      (mem_image_of_mem e.symm (connectedComponent_eq_iff_mem.mp h))
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (e.symm_apply_apply x)
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (e.apply_symm_apply y)

private theorem HasBranchOrder.map_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {p : X} {d : ℕ} (h : HasBranchOrder p d) :
    HasBranchOrder (e p) d := by
  obtain ⟨hbasis, U, hU_open, hpU, hU⟩ := h
  refine ⟨fun W hW ↦ ?_, e '' U, e.isOpenMap U hU_open, mem_image_of_mem e hpU,
    fun V' hV'_open hpV' hV'U hV'_conn ↦ ?_⟩
  · obtain ⟨V, hV_open, hpV, hVW, hV_conn⟩ :=
      hbasis (e ⁻¹' W) (e.continuous.continuousAt.preimage_mem_nhds hW)
    exact ⟨e '' V, e.isOpenMap V hV_open, mem_image_of_mem e hpV, image_subset_iff.mpr hVW,
      hV_conn.image e e.continuous.continuousOn⟩
  · let V : Set X := e.symm '' V'
    have hVU : V ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hxU, rfl⟩ := hV'U hy; simpa using hxU
    obtain ⟨_, hcard⟩ := hU V (e.symm.isOpenMap V' hV'_open) ⟨e p, hpV', e.symm_apply_apply p⟩
      hVU (hV'_conn.image e.symm e.symm.continuous.continuousOn)
    let ψ : ↥(V \ {p}) ≃ₜ ↥(V' \ {e p}) :=
      { toFun := fun x ↦ ⟨e x.val, ⟨by obtain ⟨y, hy, hyx⟩ := x.property.1; simpa [← hyx] using hy,
          fun heq ↦ x.property.2 (by simpa using congrArg e.symm heq)⟩⟩
        invFun := fun y ↦ ⟨e.symm y.val, ⟨mem_image_of_mem e.symm y.property.1,
          fun heq ↦ y.property.2 (by simpa using congrArg e heq)⟩⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
        continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
    let eqv := homeomorphConnectedComponents ψ
    exact ⟨Finite.of_equiv _ eqv, (Nat.card_congr eqv.symm).trans hcard⟩

/-- Topological local branch order is invariant under arbitrary homeomorphisms. -/
theorem hasBranchOrder_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (p : X) (d : ℕ) : HasBranchOrder (e p) d ↔ HasBranchOrder p d :=
  ⟨fun h ↦ by simpa using h.map_homeomorph e.symm, fun h ↦ h.map_homeomorph e⟩

/-- Topological local branch order is invariant under surjective global isometries. -/
theorem hasBranchOrder_iff_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (p : X) (d : ℕ) :
    HasBranchOrder (e p) d ↔ HasBranchOrder p d :=
  hasBranchOrder_iff_of_homeomorph e.toHomeomorph p d

private noncomputable def subtypeDiffHomeomorph {X : Type*} [TopologicalSpace X] {O : Set X}
    (p : O) (V' : Set O) : ↥(V' \ {p}) ≃ₜ ↥((Subtype.val '' V') \ {p.val}) where
  toFun z := ⟨z.val.val, ⟨⟨z.val, z.property.1, rfl⟩, fun heq ↦ z.property.2 (Subtype.ext heq)⟩⟩
  invFun z :=
    ⟨⟨z.val, by obtain ⟨y, _, hyz⟩ := z.property.1; rw [← hyz]; exact y.property⟩,
     ⟨by obtain ⟨y, hy, hyz⟩ := z.property.1
         have hyz' : y = ⟨z.val, by rw [← hyz]; exact y.property⟩ := Subtype.ext hyz
         exact hyz' ▸ hy,
      fun heq ↦ z.property.2 (congrArg Subtype.val heq)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- Open-subspace locality for `HasBranchOrder`. -/
theorem IsOpen.hasBranchOrder_iff {X : Type*} [TopologicalSpace X] {O : Set X} (hO : IsOpen O)
    {p : X} (hp : p ∈ O) (d : ℕ) : HasBranchOrder (⟨p, hp⟩ : O) d ↔ HasBranchOrder p d := by
  let p' : O := ⟨p, hp⟩
  refine ⟨fun ⟨hbasis', U', hU'_open, hpU', hU'⟩ ↦ ?_, fun ⟨hbasis, U, hU_open, hpU, hU⟩ ↦ ?_⟩
  · refine ⟨fun W hW ↦ ?_, Subtype.val '' U', hO.isOpenMap_subtypeVal U' hU'_open,
      ⟨p', hpU', rfl⟩, fun V hV_open hpV hVU hV_conn ↦ ?_⟩
    · obtain ⟨V', hV'_open, hpV', hV'W, hV'_conn⟩ :=
        hbasis' (Subtype.val ⁻¹' W) (continuous_subtypeVal.continuousAt.preimage_mem_nhds hW)
      exact ⟨Subtype.val '' V', hO.isOpenMap_subtypeVal V' hV'_open, ⟨p', hpV', rfl⟩,
        image_subset_iff.mpr hV'W, hV'_conn.image _ continuous_subtypeVal.continuousOn⟩
    · let V' : Set O := Subtype.val ⁻¹' V
      have himg : Subtype.val '' V' = V := (Subtype.image_preimage_coe O V).trans
        (inter_eq_right.mpr (hVU.trans (Subtype.coe_image_subset O U')))
      have hV'U' : V' ⊆ U' := fun y hy ↦ by
        obtain ⟨z, hz, hzy⟩ := hVU hy; exact Subtype.val_injective hzy ▸ hz
      obtain ⟨_, hcard⟩ := hU' V' (hV_open.preimage continuous_subtypeVal) hpV hV'U'
        ((isConnected_subtype_image (s := V')).mp (by rw [himg]; exact hV_conn))
      let ψ : ↥(V' \ {p'}) ≃ₜ ↥(V \ {p}) :=
        (subtypeDiffHomeomorph p' V').trans (Homeomorph.setCongr (congrArg (· \ {p}) himg))
      let eqv := homeomorphConnectedComponents ψ
      exact ⟨Finite.of_equiv _ eqv, (Nat.card_congr eqv.symm).trans hcard⟩
  · refine ⟨fun W' hW' ↦ ?_, Subtype.val ⁻¹' (U ∩ O),
      (hU_open.inter hO).preimage continuous_subtypeVal, ⟨hpU, hp⟩,
      fun V' hV'_open hpV' hV'U hV'_conn ↦ ?_⟩
    · rw [nhds_induced, Filter.mem_comap] at hW'; obtain ⟨W, hW, hWW'⟩ := hW'
      obtain ⟨V, hV_open, hpV, hVW, hV_conn⟩ :=
        hbasis (W ∩ O) (Filter.inter_mem hW (hO.mem_nhds hp))
      let V'' : Set O := Subtype.val ⁻¹' V
      have himg : Subtype.val '' V'' = V :=
        (Subtype.image_preimage_coe O V).trans (inter_eq_right.mpr (hVW.trans inter_subset_right))
      exact ⟨V'', hV_open.preimage continuous_subtypeVal, hpV,
        fun y hy ↦ hWW' ((hVW hy).1),
        (isConnected_subtype_image (s := V'')).mp (by rw [himg]; exact hV_conn)⟩
    · obtain ⟨_, hcard⟩ := hU _ (hO.isOpenMap_subtypeVal V' hV'_open) ⟨p', hpV', rfl⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact (hV'U hy).1)
        (hV'_conn.image _ continuous_subtypeVal.continuousOn)
      let eqv := homeomorphConnectedComponents (subtypeDiffHomeomorph p' V')
      exact ⟨Finite.of_equiv _ eqv.symm, (Nat.card_congr eqv).trans hcard⟩

private lemma isClopen_of_disjoint_isOpen_cover {α ι : Type*} [TopologicalSpace α] {U : ι → Set α}
    (hopen : ∀ i, IsOpen (U i)) (hdisj : Pairwise (onFun Disjoint U)) (hcov : (⋃ i, U i) = univ)
    (i : ι) : IsClopen (U i) := by
  refine ⟨?_, hopen i⟩
  rw [← isOpen_compl_iff]
  have hcompl : (U i)ᶜ = ⋃ (j : ι) (_ : j ≠ i), U j := by
    ext x; simp only [mem_compl_iff, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨j, hji, hxj⟩ hxi ↦ (Set.disjoint_left.mp (hdisj hji) hxj) hxi⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    exact ⟨j, fun hji ↦ hx (hji ▸ hxj), hxj⟩
  rw [hcompl]; exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen j

/-- Every point `x : ℝ` has local branch order `2` in `ℝ`. -/
theorem hasBranchOrder_real (x : ℝ) : HasBranchOrder x 2 := by
  refine ⟨fun W hW ↦ ?_, univ, isOpen_univ, mem_univ x, fun V hV_open hxV _ hV_conn ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
    exact ⟨Ioo (x - r) (x + r), isOpen_Ioo, ⟨by linarith [hr], by linarith [hr]⟩,
      by rwa [Real.ball_eq_Ioo] at hball, isConnected_Ioo (by linarith [hr])⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open x hxV; rw [Real.ball_eq_Ioo] at hball
    have hV_ord : OrdConnected V := isPreconnected_iff_ordConnected.mp hV_conn.isPreconnected
    let C : Bool → Set ↥(V \ {x}) := fun b ↦ Subtype.val ⁻¹' (if b then Ioi x else Iio x)
    have hopen : ∀ b, IsOpen (C b) := fun b ↦ by
      cases b
      · exact isOpen_Iio.preimage continuous_subtypeVal
      · exact isOpen_Ioi.preimage continuous_subtypeVal
    have hdisj : Pairwise (onFun Disjoint C) := fun b₁ b₂ hb ↦ by
      cases b₁ <;> cases b₂
      · exact (hb rfl).elim
      · exact disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
      · exact disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h2 h1
      · exact (hb rfl).elim
    have hcov : (⋃ b, C b) = univ := by
      ext z; simp only [C, mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact (lt_or_gt_of_ne z.property.2).elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    have hconn : ∀ b, _root_.IsConnected (C b) := fun b ↦ by
      cases b
      · have himg : Subtype.val '' C false = V ∩ Iio x := by
          ext y; simp only [C, Bool.false_eq_true, ↓reduceIte, mem_image, mem_preimage,
            Subtype.exists]
          exact ⟨fun ⟨_, ha, haP, hay⟩ ↦ ⟨hay ▸ ha.1, hay ▸ haP⟩,
            fun ⟨hyV, hyx⟩ ↦ ⟨y, ⟨hyV, hyx.ne⟩, hyx, rfl⟩⟩
        refine (isConnected_subtype_image (s := C false)).mp ?_
        rw [himg]
        exact ⟨⟨x - r / 2, hball ⟨by linarith [hr], by linarith [hr]⟩,
          Set.mem_Iio.mpr (by linarith [hr])⟩, (hV_ord.inter ordConnected_Iio).isPreconnected⟩
      · have himg : Subtype.val '' C true = V ∩ Ioi x := by
          ext y; simp only [C, ↓reduceIte, mem_image, mem_preimage, Subtype.exists]
          exact ⟨fun ⟨_, ha, haQ, hay⟩ ↦ ⟨hay ▸ ha.1, hay ▸ haQ⟩,
            fun ⟨hyV, hyx⟩ ↦ ⟨y, ⟨hyV, hyx.ne'⟩, hyx, rfl⟩⟩
        refine (isConnected_subtype_image (s := C true)).mp ?_
        rw [himg]
        exact ⟨⟨x + r / 2, hball ⟨by linarith [hr], by linarith [hr]⟩,
          Set.mem_Ioi.mpr (by linarith [hr])⟩, (hV_ord.inter ordConnected_Ioi).isPreconnected⟩
    let eqv := ConnectedComponents.equivOfIsClopenOfIsConnected
      (isClopen_of_disjoint_isOpen_cover hopen hdisj hcov) hdisj hcov hconn
    exact ⟨Finite.of_equiv Bool eqv.symm, by simp [Nat.card_congr eqv]⟩

end BranchOrderGeneral

section BranchOrderMetricGraph

variable {V BEdge Ray : Type*}

private lemma hasBranchOrder_two_of_isometry_ball_Ioo {X : Type*} [PseudoMetricSpace X]
    {p : X} {s ρ : ℝ} (hρ : 0 < ρ) (iso : ↥(Ioo (s - ρ) (s + ρ)) ≃ᵢ ↥(Metric.ball p ρ))
    (hs : (iso ⟨s, ⟨by linarith, by linarith⟩⟩).val = p) : HasBranchOrder p 2 := by
  have hs_mem : s ∈ Ioo (s - ρ) (s + ρ) := ⟨by linarith, by linarith⟩
  have hp_ball : p ∈ Metric.ball p ρ := Metric.mem_ball_self hρ
  have h2 := (hasBranchOrder_iff_of_isometryEquiv iso ⟨s, hs_mem⟩ 2).mpr
    ((IsOpen.hasBranchOrder_iff isOpen_Ioo hs_mem 2).mpr (hasBranchOrder_real s))
  rw [show iso ⟨s, hs_mem⟩ = ⟨p, hp_ball⟩ from Subtype.ext hs] at h2
  exact (IsOpen.hasBranchOrder_iff Metric.isOpen_ball hp_ball 2).mp h2

private lemma edge_ball_mem_Ioo_of_dist_lt (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    (e : BEdge) (s : Ioo (0 : ℝ) (Γ.edgeLen e)) {ρ : ℝ}
    (hρ_le : ρ ≤ min s.val (Γ.edgeLen e - s.val)) {y : Γ.Point}
    (hy : y ∈ Metric.ball (Point.edge e s : Γ.Point) ρ) :
    ∃ u : Ioo (0 : ℝ) (Γ.edgeLen e), y = .edge e u ∧ |u.val - s.val| < ρ := by
  rw [Metric.mem_ball, dist_comm] at hy
  have hy_mem : y ∈ Γ.openEdgeSet e := by
    by_contra hnot
    exact hy.not_ge (hρ_le.trans (Γ.min_le_dist_edge_of_notMem_openEdgeSet e s hnot))
  obtain ⟨u, rfl⟩ := hy_mem; refine ⟨u, rfl, ?_⟩
  have hmin := (Γ.min_abs_sub_le_dist_edgeMap e ⟨s.property.1.le, s.property.2.le⟩
      ⟨u.property.1.le, u.property.2.le⟩).trans_lt
    (by simpa [Γ.edgeMap_coe_Ioo] using hy)
  have hdetour : ρ < Γ.edgeLen e - |u.val - s.val| := by
    rcases le_or_gt s.val u.val with hsu | hus
    · rw [abs_of_nonneg (sub_nonneg.mpr hsu)]; linarith [min_le_left s.val (Γ.edgeLen e -
        s.val), u.property.2]
    · rw [abs_of_neg (sub_neg.mpr hus)]; linarith [min_le_right s.val (Γ.edgeLen e -
        s.val), u.property.1]
  exact (min_lt_iff.mp hmin).resolve_right hdetour.not_gt

private lemma ray_ball_mem_Ioi_of_dist_lt (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    (r : Ray) (s : Ioi (0 : ℝ)) {ρ : ℝ} (hρ_le : ρ ≤ s.val) {y : Γ.Point}
    (hy : y ∈ Metric.ball (Point.ray r s : Γ.Point) ρ) :
    ∃ u : Ioi (0 : ℝ), y = .ray r u ∧ |u.val - s.val| < ρ := by
  rw [Metric.mem_ball, dist_comm] at hy
  have hy_mem : y ∈ Γ.openRaySet r := by
    by_contra hnot; exact hy.not_ge (hρ_le.trans (Γ.le_dist_ray_of_notMem_openRaySet r s hnot))
  obtain ⟨u, rfl⟩ := hy_mem
  rw [← Γ.rayMap_coe_Ioi r s, ← Γ.rayMap_coe_Ioi r u, Γ.dist_rayMap_eq_abs_sub r s.property.le
      u.property.le]
    at hy
  exact ⟨u, rfl, hy⟩

/-- Every interior bounded-edge point `.edge e s` on a walk-preconnected metric multigraph has
local branch order `2`. -/
theorem hasBranchOrder_edge (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    (e : BEdge) (s : Ioo (0 : ℝ) (Γ.edgeLen e)) :
    HasBranchOrder (Point.edge e s : Γ.Point) 2 := by
  set ρ := min (min s.val (Γ.edgeLen e - s.val)) (Γ.edgeLen e / 4)
  have hρ_pos : 0 < ρ :=
      lt_min (lt_min s.property.1 (sub_pos.mpr s.property.2)) (by linarith [Γ.edgeLen_pos e])
  have hρ_min : ρ ≤ min s.val (Γ.edgeLen e - s.val) := min_le_left _ _
  have hρ_qtr : ρ ≤ Γ.edgeLen e / 4 := min_le_right _ _
  have htIoo {t : ℝ} (ht : t ∈ Ioo (s.val - ρ) (s.val + ρ)) : t ∈ Ioo 0 (Γ.edgeLen e) :=
    ⟨by linarith [min_le_left s.val (Γ.edgeLen e - s.val), hρ_min, ht.1],
     by linarith [min_le_right s.val (Γ.edgeLen e - s.val), hρ_min, ht.2]⟩
  have hdist {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (s.val - ρ) (s.val + ρ))
      (ht₂ : t₂ ∈ Ioo (s.val - ρ) (s.val +
          ρ)) : dist (Γ.edgeMap e t₁) (Γ.edgeMap e t₂) = |t₂ - t₁| :=
    Γ.dist_edgeMap_eq_abs_sub_of_le_half e (Ioo_subset_Icc_self (htIoo ht₁))
      (Ioo_subset_Icc_self (htIoo ht₂))
      (abs_le.mpr ⟨by linarith [ht₁.2, ht₂.1, hρ_qtr], by linarith [ht₁.1, ht₂.2, hρ_qtr]⟩)
  let iso : ↥(Ioo (s.val - ρ) (s.val + ρ)) ≃ᵢ ↥(Metric.ball (Point.edge e s : Γ.Point) ρ) :=
    { toFun := fun t ↦ ⟨Γ.edgeMap e t.val, by
        rw [Metric.mem_ball, ← Γ.edgeMap_coe_Ioo e s, hdist t.property ⟨by linarith, by linarith⟩]
        exact abs_lt.mpr ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
      invFun := fun y ↦ let h := edge_ball_mem_Ioo_of_dist_lt Γ e s hρ_min y.property
        ⟨h.choose.val, ⟨by linarith [(abs_lt.mp h.choose_spec.2).1],
          by linarith [(abs_lt.mp h.choose_spec.2).2]⟩⟩
      left_inv := fun t ↦ by
        dsimp only; generalize_proofs hp
        have hL : Point.edge e ⟨t.val, htIoo t.property⟩ = Point.edge e hp.choose :=
          (Γ.edgeMap_of_mem_Ioo e (htIoo t.property)).symm.trans hp.choose_spec.1
        injection hL with _ hsub; exact Subtype.ext (congrArg Subtype.val hsub).symm
      right_inv := fun y ↦ by
        dsimp only; generalize_proofs hp
        exact Subtype.ext ((Γ.edgeMap_coe_Ioo e hp.choose).trans hp.choose_spec.1.symm)
      isometry_toFun := Isometry.of_dist_eq fun t₁ t₂ ↦ by
        change dist (Γ.edgeMap e t₁.val) (Γ.edgeMap e t₂.val) = |t₁.val - t₂.val|
        rw [hdist t₁.property t₂.property, abs_sub_comm] }
  exact hasBranchOrder_two_of_isometry_ball_Ioo hρ_pos iso (Γ.edgeMap_coe_Ioo e s)

/-- Every interior ray point `.ray r s` on a walk-preconnected metric multigraph has local branch
order `2`. -/
theorem hasBranchOrder_ray (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    (r : Ray) (s : Ioi (0 : ℝ)) : HasBranchOrder (Point.ray r s : Γ.Point) 2 := by
  set ρ := s.val / 2
  have hρ_eq : ρ = s.val / 2 := rfl
  have hρ_pos : 0 < ρ := half_pos s.property
  have ht_pos {t : ℝ} (ht : t ∈ Ioo (s.val - ρ) (s.val + ρ)) : 0 < t := by
      linarith [ht.1, hρ_eq, s.property]
  let iso : ↥(Ioo (s.val - ρ) (s.val + ρ)) ≃ᵢ ↥(Metric.ball (Point.ray r s : Γ.Point) ρ) :=
    { toFun := fun t ↦ ⟨Γ.rayMap r t.val, by
        rw [Metric.mem_ball, ← Γ.rayMap_coe_Ioi r s,
          Γ.dist_rayMap_eq_abs_sub r (ht_pos t.property).le s.property.le]
        exact abs_lt.mpr ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
      invFun := fun y ↦
        let h := ray_ball_mem_Ioi_of_dist_lt Γ r s (by linarith [hρ_eq, s.property]) y.property
        ⟨h.choose.val, ⟨by linarith [(abs_lt.mp h.choose_spec.2).1],
          by linarith [(abs_lt.mp h.choose_spec.2).2]⟩⟩
      left_inv := fun t ↦ by
        dsimp only; generalize_proofs hp
        have hL : Point.ray r ⟨t.val, ht_pos t.property⟩ = Point.ray r hp.choose :=
          (Γ.rayMap_of_pos r (ht_pos t.property)).symm.trans hp.choose_spec.1
        injection hL with _ hsub; exact Subtype.ext (congrArg Subtype.val hsub).symm
      right_inv := fun y ↦ by
        dsimp only; generalize_proofs hp
        exact Subtype.ext ((Γ.rayMap_coe_Ioi r hp.choose).trans hp.choose_spec.1.symm)
      isometry_toFun := Isometry.of_dist_eq fun t₁ t₂ ↦ by
        change dist (Γ.rayMap r t₁.val) (Γ.rayMap r t₂.val) = |t₁.val - t₂.val|
        rw [Γ.dist_rayMap_eq_abs_sub r (ht_pos t₁.property).le
            (ht_pos t₂.property).le, abs_sub_comm] }
  exact hasBranchOrder_two_of_isometry_ball_Ioo hρ_pos iso (Γ.rayMap_coe_Ioi r s)

private noncomputable def halfEdgeParam (Γ : MetricGraph V BEdge Ray) {v : V}
    (h : Γ.IncidHalfEdge v) (t : ℝ) : Γ.Point :=
  match h with
  | .outEdge e _ => Γ.edgeMap e t
  | .inEdge e _ => Γ.edgeMap e (Γ.edgeLen e - t)
  | .ray r _ => Γ.rayMap r t

private lemma halfEdgeParam_zero (Γ : MetricGraph V BEdge Ray) {v : V} (h : Γ.IncidHalfEdge v) :
    halfEdgeParam Γ h 0 = .vertex v := by
  cases h with
  | outEdge e hs => exact (Γ.edgeMap_zero e).trans (congrArg Point.vertex hs)
  | inEdge e ht => simp [halfEdgeParam, ht]
  | ray r hr => exact (Γ.rayMap_zero r).trans (congrArg Point.vertex hr)

private lemma continuous_halfEdgeParam (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    {v : V} (h : Γ.IncidHalfEdge v) : Continuous (halfEdgeParam Γ h) := by
  cases h with
  | outEdge e _ => exact Γ.continuous_edgeMap e
  | inEdge e _ => exact (Γ.continuous_edgeMap e).comp (continuous_const.sub continuous_id)
  | ray r _ => exact Γ.continuous_rayMap r

private lemma dist_halfEdgeParam_eq (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    {ℓ₀ : ℝ} (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ Γ.edgeLen e) {v : V} (h : Γ.IncidHalfEdge v)
    {s t : ℝ} (hs : s ∈ Icc 0 (ℓ₀ / 4)) (ht : t ∈ Icc 0 (ℓ₀ / 4)) :
    dist (halfEdgeParam Γ h s) (halfEdgeParam Γ h t) = |t - s| := by
  cases h with
  | outEdge e _ =>
      have hlen := hℓ₀ e
      exact Γ.dist_edgeMap_eq_abs_sub_of_le_half e ⟨hs.1, by linarith [hs.1, hs.2, hlen]⟩
        ⟨ht.1, by linarith [ht.1, ht.2, hlen]⟩
        (abs_le.mpr ⟨by linarith [hs.1, hs.2, ht.1, hlen], by linarith [hs.1, ht.1, ht.2, hlen]⟩)
  | inEdge e _ =>
      have hlen := hℓ₀ e
      exact (Γ.dist_edgeMap_eq_abs_sub_of_le_half e
        ⟨by linarith [hs.1, hs.2, hlen], by linarith [hs.1]⟩
        ⟨by linarith [ht.1, ht.2, hlen], by linarith [ht.1]⟩
        (by rw [show Γ.edgeLen e - t - (Γ.edgeLen e - s) = -(t - s) by ring, abs_neg]
            exact abs_le.mpr ⟨by linarith [hs.1, hs.2, ht.1, hlen],
              by linarith [hs.1, ht.1, ht.2, hlen]⟩)).trans
        (by rw [show Γ.edgeLen e - t - (Γ.edgeLen e - s) = -(t - s) by ring, abs_neg])
  | ray r _ => exact Γ.dist_rayMap_eq_abs_sub r hs.1 ht.1

private lemma isOpen_image_halfEdgeParam_Ioo (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    {ℓ₀ : ℝ} (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ Γ.edgeLen e) {v : V} (h : Γ.IncidHalfEdge v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ ℓ₀ / 4) : IsOpen (halfEdgeParam Γ h '' Ioo a b) := by
  rw [Metric.isOpen_iff]; rintro _ ⟨s, hs, rfl⟩
  set δ := min (s - a) (b - s)
  have hδ1 : δ ≤ s - a := min_le_left _ _; have hδ2 : δ ≤ b - s := min_le_right _ _
  refine ⟨δ, lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2), fun y hy ↦ ?_⟩
  cases h with
  | outEdge e _ =>
      have hlen := hℓ₀ e
      have hsIoo : s ∈ Ioo 0 (Γ.edgeLen e) :=
        ⟨by linarith [ha, hs.1], by linarith [ha, hs.1, hs.2, hb, hlen]⟩
      have hδ_le : δ ≤ min s (Γ.edgeLen e - s) :=
        le_min (by linarith [ha, hδ1]) (by linarith [ha, hs.1, hs.2, hb, hlen, hδ2])
      have hy' : y ∈ Metric.ball (Point.edge e ⟨s, hsIoo⟩ : Γ.Point) δ := by
        simpa [halfEdgeParam, Γ.edgeMap_of_mem_Ioo e hsIoo] using hy
      obtain ⟨u, rfl, hu⟩ := edge_ball_mem_Ioo_of_dist_lt Γ e ⟨s, hsIoo⟩ hδ_le hy'
      exact ⟨u.val, ⟨by linarith [(abs_lt.mp hu).1, hδ1], by linarith [(abs_lt.mp hu).2, hδ2]⟩,
        Γ.edgeMap_coe_Ioo e u⟩
  | inEdge e _ =>
      have hlen := hℓ₀ e
      have hs' : Γ.edgeLen e - s ∈ Ioo 0 (Γ.edgeLen e) :=
        ⟨by linarith [ha, hs.1, hs.2, hb, hlen], by linarith [ha, hs.1]⟩
      have hδ_le : δ ≤ min (Γ.edgeLen e - s) (Γ.edgeLen e - (Γ.edgeLen e - s)) :=
        le_min (by linarith [ha, hs.1, hs.2, hb, hlen, hδ2]) (by linarith [ha, hδ1])
      have hy' : y ∈ Metric.ball (Point.edge e ⟨Γ.edgeLen e - s, hs'⟩ : Γ.Point) δ := by
        simpa [halfEdgeParam, Γ.edgeMap_of_mem_Ioo e hs'] using hy
      obtain ⟨u, rfl, hu⟩ := edge_ball_mem_Ioo_of_dist_lt Γ e ⟨Γ.edgeLen e - s, hs'⟩ hδ_le hy'
      have habs : |(Γ.edgeLen e - u.val) - s| < δ := by
        rw [show (Γ.edgeLen e - u.val) - s =
            -(u.val - (Γ.edgeLen e - s)) by ring, abs_neg]; exact hu
      refine ⟨Γ.edgeLen e - u.val,
        ⟨by linarith [(abs_lt.mp habs).1, hδ1], by linarith [(abs_lt.mp habs).2, hδ2]⟩, ?_⟩
      simp [halfEdgeParam, sub_sub_cancel]
  | ray r _ =>
      have hs_pos : 0 < s := by linarith [ha, hs.1]
      have hy' : y ∈ Metric.ball (Point.ray r ⟨s, hs_pos⟩ : Γ.Point) δ := by
        simpa [halfEdgeParam, Γ.rayMap_of_pos r hs_pos] using hy
      obtain ⟨u, rfl, hu⟩ :=
        ray_ball_mem_Ioi_of_dist_lt Γ r ⟨s, hs_pos⟩ (by linarith [ha, hδ1]) hy'
      exact ⟨u.val, ⟨by linarith [(abs_lt.mp hu).1, hδ1], by linarith [(abs_lt.mp hu).2, hδ2]⟩,
        Γ.rayMap_coe_Ioi r u⟩

private lemma ball_vertex_eq_union_halfEdgeParam (Γ : MetricGraph V BEdge Ray)
    [Fact Γ.IsPreconnected] {ℓ₀ : ℝ} (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ Γ.edgeLen e)
    (v : V) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ℓ₀ / 4) :
    Metric.ball (Point.vertex v : Γ.Point) ρ =
      {.vertex v} ∪ ⋃ h : Γ.IncidHalfEdge v, halfEdgeParam Γ h '' Ioo 0 ρ := by
  classical
  let uV : V → ℝ := fun w ↦ if w = v then 0 else ρ
  let uE : BEdge → ℝ → ℝ := fun e u ↦ if Γ.src e = v then
      if Γ.tgt e = v then min (min u (Γ.edgeLen e - u)) ρ else min u ρ
    else if Γ.tgt e = v then min (Γ.edgeLen e - u) ρ else ρ
  let uR : Ray → ℝ → ℝ := fun r u ↦ if Γ.rayOrigin r = v then min u ρ else ρ
  have hE0 (e : BEdge) : uE e 0 = uV (Γ.src e) := by
    have hlen := hℓ₀ e
    by_cases hs : Γ.src e = v <;> by_cases ht : Γ.tgt e = v <;>
      simp [uE, uV, hs, ht, hρ_pos.le, Γ.edgeLen_nonneg e, show ρ ≤ Γ.edgeLen e by linarith]
  have hEl (e : BEdge) : uE e (Γ.edgeLen e) = uV (Γ.tgt e) := by
    have hlen := hℓ₀ e
    by_cases hs : Γ.src e = v <;> by_cases ht : Γ.tgt e = v <;>
      simp [uE, uV, hs, ht, hρ_pos.le, Γ.edgeLen_nonneg e, show ρ ≤ Γ.edgeLen e by linarith]
  have hR0 (r : Ray) : uR r 0 = uV (Γ.rayOrigin r) := by
    by_cases hr : Γ.rayOrigin r = v <;> simp [uR, uV, hr, hρ_pos.le]
  have hle (y : Γ.Point) : Γ.mkFun uV uE uR y ≤ dist (Point.vertex v : Γ.Point) y := by
    have hb := Γ.abs_sub_le_dist_of_edge_ray_lipschitz (f := Γ.mkFun uV uE uR)
      (fun e s hs t ht ↦ by
        rw [Γ.mkFun_edgeMap uV uE uR e (hE0 e) (hEl e) hs,
          Γ.mkFun_edgeMap uV uE uR e (hE0 e) (hEl e) ht]
        by_cases hs' : Γ.src e = v <;> by_cases ht' : Γ.tgt e = v <;>
          simp only [uE, hs', ht', ↓reduceIte]
        · exact (abs_min_sub_min_le_max _ ρ _ ρ).trans (by
            rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
            exact (abs_min_sub_min_le_max _ _ _ _).trans
              (max_le le_rfl (by rw [sub_sub_sub_cancel_left, abs_sub_comm])))
        · exact (abs_min_sub_min_le_max _ ρ _ ρ).trans (by simp [abs_nonneg])
        · exact (abs_min_sub_min_le_max _ ρ _ ρ).trans (by
            rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left,
              abs_sub_comm])
        · simp)
      (fun r s hs t ht ↦ by
        rw [Γ.mkFun_rayMap uV uE uR r (hR0 r) hs, Γ.mkFun_rayMap uV uE uR r (hR0 r) ht]
        by_cases hr : Γ.rayOrigin r = v <;> simp only [uR, hr, ↓reduceIte]
        · exact (abs_min_sub_min_le_max _ ρ _ ρ).trans (by simp [abs_nonneg])
        · simp) (.vertex v) y
    have hv0 : Γ.mkFun uV uE uR (.vertex v) = 0 := by simp [uV]
    rw [hv0, sub_zero] at hb; exact (le_abs_self _).trans hb
  ext y; simp only [Metric.mem_ball, singleton_union, mem_insert_iff, mem_iUnion, mem_image]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rw [dist_comm] at hy; have hgy := (hle y).trans_lt hy
    cases y with
    | vertex w =>
        by_cases hw : w = v
        · exact Or.inl (congrArg Point.vertex hw)
        · simp [uV, hw] at hgy
    | edge e u =>
        simp only [mkFun_edge, uE] at hgy
        by_cases hs : Γ.src e = v <;> by_cases ht : Γ.tgt e = v <;>
          simp only [hs, ht, ↓reduceIte] at hgy
        · rcases min_lt_iff.mp ((min_lt_iff.mp hgy).resolve_right (lt_irrefl ρ)) with h1 | h2
          · exact Or.inr ⟨.outEdge e hs, u.val, ⟨u.property.1, h1⟩, Γ.edgeMap_coe_Ioo e u⟩
          · exact Or.inr ⟨.inEdge e ht, Γ.edgeLen e - u.val, ⟨sub_pos.mpr u.property.2, h2⟩, by
              simp [halfEdgeParam, sub_sub_cancel]⟩
        · exact Or.inr ⟨.outEdge e hs, u.val,
            ⟨u.property.1, (min_lt_iff.mp hgy).resolve_right (lt_irrefl ρ)⟩, Γ.edgeMap_coe_Ioo e u⟩
        · exact Or.inr ⟨.inEdge e ht, Γ.edgeLen e - u.val,
            ⟨sub_pos.mpr u.property.2, (min_lt_iff.mp hgy).resolve_right (lt_irrefl ρ)⟩, by
              simp [halfEdgeParam, sub_sub_cancel]⟩
        · exact (lt_irrefl _ hgy).elim
    | ray r u =>
        simp only [mkFun_ray, uR] at hgy
        by_cases hr : Γ.rayOrigin r = v <;> simp only [hr, ↓reduceIte] at hgy
        · exact Or.inr ⟨.ray r hr, u.val,
            ⟨u.property, (min_lt_iff.mp hgy).resolve_right (lt_irrefl ρ)⟩, Γ.rayMap_coe_Ioi r u⟩
        · exact (lt_irrefl _ hgy).elim
  · rintro (rfl | ⟨h, t, ht, rfl⟩)
    · simpa using hρ_pos
    · rw [← halfEdgeParam_zero Γ h, dist_comm,
        dist_halfEdgeParam_eq Γ hℓ₀ h ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht.2.le.trans hρ_le⟩,
        sub_zero, abs_of_pos ht.1]
      exact ht.2

private lemma isConnected_ball_vertex (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    {ℓ₀ : ℝ} (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ Γ.edgeLen e) (v : V)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ℓ₀ / 4) :
    _root_.IsConnected (Metric.ball (Point.vertex v : Γ.Point) ρ) := by
  refine ⟨⟨.vertex v, Metric.mem_ball_self hρ_pos⟩, ?_⟩
  have hcov : Metric.ball (Point.vertex v : Γ.Point) ρ =
      {.vertex v} ∪ ⋃ h : Γ.IncidHalfEdge v, halfEdgeParam Γ h '' Ico 0 ρ := by
    rw [ball_vertex_eq_union_halfEdgeParam Γ hℓ₀ v hρ_pos hρ_le]
    ext y; simp only [singleton_union, mem_insert_iff, mem_iUnion, mem_image]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨h, t, ht, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h, t, ⟨ht.1.le, ht.2⟩, rfl⟩
    · rintro (rfl | ⟨h, t, ht, rfl⟩)
      · exact Or.inl rfl
      · exact (eq_or_lt_of_le ht.1).elim (fun h0 ↦ Or.inl (h0 ▸ halfEdgeParam_zero Γ h))
          fun ht_pos ↦ Or.inr ⟨h, t, ⟨ht_pos, ht.2⟩, rfl⟩
  rw [hcov]; refine isPreconnected_of_forall_pair fun x hx y hy ↦ ?_
  have hsub (z : Γ.Point) (hz : z ∈ ({.vertex v} : Set Γ.Point) ∪
      ⋃ h : Γ.IncidHalfEdge v, halfEdgeParam Γ h '' Ico 0 ρ) :
      ∃ S : Set Γ.Point, S ⊆ ({.vertex v} ∪ ⋃ h : Γ.IncidHalfEdge v, halfEdgeParam Γ h '' Ico 0 ρ)
        ∧ .vertex v ∈ S ∧ z ∈ S ∧ _root_.IsPreconnected S := by
    rcases hz with rfl | hz'
    · exact ⟨{.vertex v}, subset_union_left, rfl, rfl, isPreconnected_singleton⟩
    · obtain ⟨h, t, ht, rfl⟩ := mem_iUnion.mp hz'
      exact ⟨halfEdgeParam Γ h '' Ico 0 ρ,
        (subset_iUnion (fun h' : Γ.IncidHalfEdge v ↦ halfEdgeParam Γ h' '' Ico 0 ρ) h).trans
          subset_union_right,
        ⟨0, ⟨le_rfl, hρ_pos⟩, halfEdgeParam_zero Γ h⟩, ⟨t, ht, rfl⟩,
        isPreconnected_Ico.image _ (continuous_halfEdgeParam Γ h).continuousOn⟩
  obtain ⟨Sx, hSx_sub, hvx, hxx, hSx_pre⟩ := hsub x hx
  obtain ⟨Sy, hSy_sub, hvy, hyy, hSy_pre⟩ := hsub y hy
  exact ⟨Sx ∪ Sy, union_subset hSx_sub hSy_sub, Or.inl hxx, Or.inr hyy,
    hSx_pre.union' ⟨.vertex v, hvx, hvy⟩ hSy_pre⟩

private lemma disjoint_halfEdgeParam_Ioo (Γ : MetricGraph V BEdge Ray)
    {ℓ₀ : ℝ} (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ Γ.edgeLen e) (v : V) :
    Pairwise (onFun Disjoint fun h : Γ.IncidHalfEdge v ↦ halfEdgeParam Γ h '' Ioo 0 (ℓ₀ / 4)) := by
  intro h₁ h₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
  cases h₁ <;> cases h₂
  case outEdge.outEdge e₁ _ e₂ _ =>
    have h1 := hℓ₀ e₁; have h2 := hℓ₀ e₂; change Γ.edgeMap e₂ s₂ = Γ.edgeMap e₁ s₁ at heq
    rw [Γ.edgeMap_of_mem_Ioo e₁ ⟨hs₁.1, by linarith [hs₁.1, hs₁.2, h1]⟩,
      Γ.edgeMap_of_mem_Ioo e₂ ⟨hs₂.1, by linarith [hs₂.1, hs₂.2, h2]⟩] at heq
    injection heq with he _; subst he; exact hne rfl
  case outEdge.inEdge e₁ _ e₂ _ =>
    have h1 := hℓ₀ e₁; have h2 := hℓ₀ e₂
    change Γ.edgeMap e₂ (Γ.edgeLen e₂ - s₂) = Γ.edgeMap e₁ s₁ at heq
    rw [Γ.edgeMap_of_mem_Ioo e₁ ⟨hs₁.1, by linarith [hs₁.1, hs₁.2, h1]⟩,
      Γ.edgeMap_of_mem_Ioo e₂ ⟨by linarith [hs₂.1, hs₂.2, h2], by linarith [hs₂.1]⟩] at heq
    injection heq with he hval; subst he
    have := congrArg Subtype.val (eq_of_heq hval); linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, h2]
  case inEdge.outEdge e₁ _ e₂ _ =>
    have h1 := hℓ₀ e₁; have h2 := hℓ₀ e₂
    change Γ.edgeMap e₂ s₂ = Γ.edgeMap e₁ (Γ.edgeLen e₁ - s₁) at heq
    rw [Γ.edgeMap_of_mem_Ioo e₁ ⟨by linarith [hs₁.1, hs₁.2, h1], by linarith [hs₁.1]⟩,
      Γ.edgeMap_of_mem_Ioo e₂ ⟨hs₂.1, by linarith [hs₂.1, hs₂.2, h2]⟩] at heq
    injection heq with he hval; subst he
    have := congrArg Subtype.val (eq_of_heq hval); linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, h1]
  case inEdge.inEdge e₁ _ e₂ _ =>
    have h1 := hℓ₀ e₁; have h2 := hℓ₀ e₂
    change Γ.edgeMap e₂ (Γ.edgeLen e₂ - s₂) = Γ.edgeMap e₁ (Γ.edgeLen e₁ - s₁) at heq
    rw [Γ.edgeMap_of_mem_Ioo e₁ ⟨by linarith [hs₁.1, hs₁.2, h1], by linarith [hs₁.1]⟩,
      Γ.edgeMap_of_mem_Ioo e₂ ⟨by linarith [hs₂.1, hs₂.2, h2], by linarith [hs₂.1]⟩] at heq
    injection heq with he _; subst he; exact hne rfl
  case ray.ray r₁ _ r₂ _ =>
    change Γ.rayMap r₂ s₂ = Γ.rayMap r₁ s₁ at heq
    rw [Γ.rayMap_of_pos r₁ hs₁.1, Γ.rayMap_of_pos r₂ hs₂.1] at heq
    injection heq with hr _; subst hr; exact hne rfl
  case outEdge.ray e₁ _ r₂ _ =>
    have h1 := hℓ₀ e₁; change Γ.rayMap r₂ s₂ = Γ.edgeMap e₁ s₁ at heq
    rw [Γ.edgeMap_of_mem_Ioo e₁ ⟨hs₁.1, by linarith [hs₁.1, hs₁.2, h1]⟩,
      Γ.rayMap_of_pos r₂ hs₂.1] at heq; cases heq
  case inEdge.ray e₁ _ r₂ _ =>
    have h1 := hℓ₀ e₁; change Γ.rayMap r₂ s₂ = Γ.edgeMap e₁ (Γ.edgeLen e₁ - s₁) at heq
    rw [Γ.edgeMap_of_mem_Ioo e₁ ⟨by linarith [hs₁.1, hs₁.2, h1], by linarith [hs₁.1]⟩,
      Γ.rayMap_of_pos r₂ hs₂.1] at heq; cases heq
  case ray.outEdge r₁ _ e₂ _ =>
    have h2 := hℓ₀ e₂; change Γ.edgeMap e₂ s₂ = Γ.rayMap r₁ s₁ at heq
    rw [Γ.rayMap_of_pos r₁ hs₁.1,
      Γ.edgeMap_of_mem_Ioo e₂ ⟨hs₂.1, by linarith [hs₂.1, hs₂.2, h2]⟩] at heq; cases heq
  case ray.inEdge r₁ _ e₂ _ =>
    have h2 := hℓ₀ e₂; change Γ.edgeMap e₂ (Γ.edgeLen e₂ - s₂) = Γ.rayMap r₁ s₁ at heq
    rw [Γ.rayMap_of_pos r₁ hs₁.1,
      Γ.edgeMap_of_mem_Ioo e₂ ⟨by linarith [hs₂.1, hs₂.2, h2], by linarith [hs₂.1]⟩] at heq
    cases heq

private noncomputable def puncturedVertexComponentsEquiv (Γ : MetricGraph V BEdge Ray)
    [Fact Γ.IsPreconnected] [Fact Γ.HasPosInfEdgeLen] {ℓ₀ : ℝ}
    (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e : BEdge, ℓ₀ ≤ Γ.edgeLen e) (v : V)
    {W : Set Γ.Point} (hW_open : IsOpen W) (hvW : .vertex v ∈ W)
    (hWU : W ⊆ Metric.ball (.vertex v) (ℓ₀ / 4)) (hW_conn : _root_.IsConnected W) :
    ConnectedComponents ↥(W \ {.vertex v}) ≃ Γ.IncidHalfEdge v := by
  set r₀ := ℓ₀ / 4
  have hr₀_eq : r₀ = ℓ₀ / 4 := rfl
  have hr₀ : 0 < r₀ := by rw [hr₀_eq]; positivity
  let B : Γ.IncidHalfEdge v → Set Γ.Point := fun h ↦ halfEdgeParam Γ h '' Ioo 0 r₀
  let C : Γ.IncidHalfEdge v → Set ↥(W \ {.vertex v}) := fun h ↦ Subtype.val ⁻¹' B h
  have hB_not_v : ∀ h, (Point.vertex v : Γ.Point) ∉ B h := by
    rintro h ⟨t, ht, heq⟩
    have hd := dist_halfEdgeParam_eq Γ hℓ₀ h ⟨le_rfl, hr₀_eq ▸ hr₀.le⟩
      ⟨ht.1.le, ht.2.le.trans hr₀_eq.le⟩
    rw [halfEdgeParam_zero Γ h, heq, dist_self, sub_zero, abs_of_pos ht.1] at hd
    exact ht.1.ne hd
  have hC_disj : Pairwise (onFun Disjoint C) :=
    fun h₁ h₂ hne ↦ ((disjoint_halfEdgeParam_Ioo Γ hℓ₀ v) hne).preimage Subtype.val
  have hC_cov : (⋃ h, C h) = univ := by
    ext z; simp only [C, mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hzU := hWU z.property.1
    rw [ball_vertex_eq_union_halfEdgeParam Γ hℓ₀ v hr₀ le_rfl] at hzU
    exact hzU.elim (fun h ↦ (z.property.2 h).elim) mem_iUnion.mp
  have hC_clopen : ∀ h, IsClopen (C h) := isClopen_of_disjoint_isOpen_cover
    (fun h ↦ (isOpen_image_halfEdgeParam_Ioo Γ hℓ₀ h le_rfl hr₀_eq.le).preimage
      continuous_subtypeVal)
    hC_disj hC_cov
  have hC_conn : ∀ h, _root_.IsConnected (C h) := fun h ↦ by
    let I_h : Set ℝ := {t ∈ Ioo 0 r₀ | halfEdgeParam Γ h t ∈ W}
    have hcont := continuous_halfEdgeParam Γ h
    have hvW' : halfEdgeParam Γ h 0 ∈ W := (halfEdgeParam_zero Γ h).symm ▸ hvW
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hvW'))
    rw [Real.ball_eq_Ioo] at hδ
    have hI_ne : I_h.Nonempty := ⟨min (δ / 2) (r₀ / 2),
      ⟨lt_min (half_pos hδ_pos) (half_pos hr₀), (min_le_right _ _).trans_lt (half_lt_self hr₀)⟩,
      hδ ⟨by linarith [lt_min (half_pos hδ_pos) (half_pos hr₀)],
        by linarith [min_le_left (δ / 2) (r₀ / 2)]⟩⟩
    have hdown : ∀ {t s : ℝ}, 0 < t → t < s → s ∈ I_h → t ∈ I_h := fun {t s} ht hts hsI ↦ by
      refine ⟨⟨ht, hts.trans hsI.1.2⟩, ?_⟩
      by_contra htW
      have hsub := hW_conn.isPreconnected.subset_or_subset
        (isOpen_image_halfEdgeParam_Ioo Γ hℓ₀ h ht.le hr₀_eq.le)
        ((@Metric.isOpen_ball Γ.Point _ (.vertex v) r₀).sdiff
          (isCompact_Icc.image hcont).isClosed)
        (Set.disjoint_left.mpr fun _ ⟨u, hu, heq⟩ ⟨_, hk⟩ ↦
          hk ⟨u, Ioo_subset_Icc_self hu, heq⟩)
        (fun y hyW ↦ by
          by_cases hyK : y ∈ halfEdgeParam Γ h '' Icc t r₀
          · obtain ⟨u, hu, huy⟩ := hyK; subst huy
            have hur₀ : u < r₀ := (eq_or_lt_of_le hu.2).elim (fun hur ↦ by
              subst hur; have hball := hWU hyW
              rw [Metric.mem_ball, ← halfEdgeParam_zero Γ h, dist_comm,
                dist_halfEdgeParam_eq Γ hℓ₀ h ⟨le_rfl, hr₀_eq ▸ hr₀.le⟩
                  ⟨hr₀.le, hr₀_eq.le⟩, sub_zero, abs_of_pos hr₀] at hball
              exact (lt_irrefl _ hball).elim) id
            exact Or.inl ⟨u, ⟨lt_of_le_of_ne hu.1 fun h ↦ htW (h ▸ hyW), hur₀⟩, rfl⟩
          · exact Or.inr ⟨hWU hyW, hyK⟩)
      rcases hsub with h1 | h2
      · obtain ⟨u, hu, heq⟩ := h1 hvW
        have h1' : u ∈ Ioo t r₀ := hu
        have hd := dist_halfEdgeParam_eq Γ hℓ₀ h ⟨le_rfl, hr₀_eq ▸ hr₀.le⟩
          ⟨ht.le.trans h1'.1.le, h1'.2.le.trans hr₀_eq.le⟩
        rw [halfEdgeParam_zero Γ h, heq, dist_self, sub_zero, abs_of_pos (ht.trans h1'.1)] at hd
        exact (ht.trans h1'.1).ne hd
      · exact (h2 hsI.2).2 ⟨s, ⟨hts.le, hsI.1.2.le⟩, rfl⟩
    have hI_conn : _root_.IsConnected I_h := ⟨hI_ne,
      (OrdConnected.mk fun a ha b hb c hc ↦
        (eq_or_lt_of_le hc.2).elim (· ▸ hb) fun hlt ↦ hdown (ha.1.1.trans_le hc.1) hlt hb)
      |>.isPreconnected⟩
    have himg : Subtype.val '' C h = halfEdgeParam Γ h '' I_h := by
      ext y; simp only [C, B, I_h, mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨_, ⟨hxW, _⟩, ⟨t, ht, htx⟩, hxy⟩ ↦ ⟨t, ⟨ht, htx ▸ hxW⟩, htx.trans hxy⟩,
        fun ⟨t, ⟨ht, htW⟩, hy⟩ ↦ ⟨_, ⟨hy ▸ htW, fun hveq ↦ hB_not_v h ⟨t, ht, hy.trans hveq⟩⟩,
          ⟨t, ht, hy⟩, rfl⟩⟩
    exact (isConnected_subtype_image (s := C h)).mp
      (by rw [himg]; exact hI_conn.image _ hcont.continuousOn)
  exact ConnectedComponents.equivOfIsClopenOfIsConnected hC_clopen hC_disj hC_cov hC_conn

/-- Vertex local branch order characterization. -/
theorem hasBranchOrder_vertex_iff (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    [Fact Γ.HasPosInfEdgeLen] (v : V) (d : ℕ) :
    HasBranchOrder (Point.vertex v : Γ.Point) d ↔
      Finite (Γ.IncidHalfEdge v) ∧ Γ.vertexDegree v = d := by
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := Fact.out (p := Γ.HasPosInfEdgeLen)
  have hbasis : ∀ W ∈ 𝓝 (Point.vertex v : Γ.Point),
      ∃ V' : Set Γ.Point, IsOpen V' ∧ .vertex v ∈ V' ∧ V' ⊆ W ∧ _root_.IsConnected V' := by
    intro W hW; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
    let ρ := min (ε / 2) (ℓ₀ / 4)
    have hρ : 0 < ρ := lt_min (half_pos hε) (by positivity)
    exact ⟨Metric.ball (.vertex v) ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ,
      (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hε.le))).trans hball,
      isConnected_ball_vertex Γ hℓ₀ v hρ (min_le_right _ _)⟩
  refine ⟨fun ⟨_, U', hU'_open, hvU', hU'⟩ ↦ ?_, fun ⟨_, hdeg⟩ ↦ ?_⟩
  · have hr₀ : 0 < ℓ₀ / 4 := by positivity
    obtain ⟨W, hW_open, hvW, hWU, hW_conn⟩ := hbasis (Metric.ball (.vertex v) (ℓ₀ / 4) ∩ U')
      ((Metric.isOpen_ball.inter hU'_open).mem_nhds ⟨Metric.mem_ball_self hr₀, hvU'⟩)
    obtain ⟨_, hcardW⟩ := hU' W hW_open hvW (hWU.trans inter_subset_right) hW_conn
    let eqv := puncturedVertexComponentsEquiv Γ hℓ₀_pos hℓ₀ v hW_open hvW
      (hWU.trans inter_subset_left) hW_conn
    exact ⟨Finite.of_equiv _ eqv, (Nat.card_congr eqv.symm).trans hcardW⟩
  · have hr₀ : 0 < ℓ₀ / 4 := by positivity
    refine ⟨hbasis, Metric.ball (.vertex v) (ℓ₀ / 4), Metric.isOpen_ball,
      Metric.mem_ball_self hr₀, fun W hW_open hvW hWU hW_conn ↦ ?_⟩
    let eqv := puncturedVertexComponentsEquiv Γ hℓ₀_pos hℓ₀ v hW_open hvW hWU hW_conn
    exact ⟨Finite.of_equiv _ eqv.symm, (Nat.card_congr eqv).trans hdeg⟩

/-- Every finite-degree vertex `.vertex v` has local branch order `Γ.vertexDegree v`. -/
theorem hasBranchOrder_vertex (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    [Fact Γ.HasPosInfEdgeLen] (v : V) [Finite (Γ.IncidHalfEdge v)] :
    HasBranchOrder (Point.vertex v : Γ.Point) (Γ.vertexDegree v) :=
  (hasBranchOrder_vertex_iff Γ v (Γ.vertexDegree v)).mpr ⟨inferInstance, rfl⟩

/-- For `d ≠ 2`, `HasBranchOrder p d` holds iff `p = .vertex v` with `Γ.vertexDegree v = d`. -/
theorem hasBranchOrder_point_iff_of_ne_two (Γ : MetricGraph V BEdge Ray) [Fact Γ.IsPreconnected]
    [Fact Γ.HasPosInfEdgeLen] [∀ v, Finite (Γ.IncidHalfEdge v)] {p : Γ.Point} {d : ℕ}
    (hd : d ≠ 2) : HasBranchOrder p d ↔ ∃ v : V, p = .vertex v ∧ Γ.vertexDegree v = d := by
  cases p with
  | vertex v =>
      rw [hasBranchOrder_vertex_iff Γ v d]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨v, rfl, h⟩,
        fun ⟨w, hw, hdeg⟩ ↦ ⟨inferInstance, Point.vertex.inj hw ▸ hdeg⟩⟩
  | edge e s =>
      exact ⟨fun h ↦ (hd (h.unique (hasBranchOrder_edge Γ e s))).elim, fun ⟨_, h, _⟩ ↦ by cases h⟩
  | ray r s =>
      exact ⟨fun h ↦ (hd (h.unique (hasBranchOrder_ray Γ r s))).elim, fun ⟨_, h, _⟩ ↦ by cases h⟩

/-- Canonical bijection between degree-`d` vertices and branch-order-`d` points for `d ≠ 2`. -/
noncomputable def vertexDegreeSubtypeEquivHasBranchOrder (Γ : MetricGraph V BEdge Ray)
    [Fact Γ.IsPreconnected] [Fact Γ.HasPosInfEdgeLen] [∀ v, Finite (Γ.IncidHalfEdge v)]
    {d : ℕ} (hd : d ≠ 2) :
    { v : V // Γ.vertexDegree v = d } ≃ { p : Γ.Point // HasBranchOrder p d } where
  toFun v := ⟨.vertex v.val, by simpa [v.property] using hasBranchOrder_vertex Γ v.val⟩
  invFun p := let h :=
      (hasBranchOrder_point_iff_of_ne_two Γ hd).mp p.property; ⟨h.choose, h.choose_spec.2⟩
  left_inv v := by
    dsimp only; generalize_proofs hp; exact Subtype.ext (Point.vertex.inj hp.choose_spec.1).symm
  right_inv p := by
    dsimp only; generalize_proofs hp; exact Subtype.ext hp.choose_spec.1.symm

/-- Homeomorphism invariance of degree-`d` vertex counts (`d ≠ 2`) on equilateral realizations. -/
theorem ncard_degree_eq_of_homeomorph_toEquilateralMetricGraph {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [∀ v, Fintype (G₁.neighborSet v)] [∀ w, Fintype (G₂.neighborSet w)]
    {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    [Fact (G₁.toEquilateralMetricGraph L₁ hL₁).IsPreconnected]
    [Fact (G₂.toEquilateralMetricGraph L₂ hL₂).IsPreconnected]
    (Φ : (G₁.toEquilateralMetricGraph L₁ hL₁).Point ≃ₜ
      (G₂.toEquilateralMetricGraph L₂ hL₂).Point) {d : ℕ} (hd : d ≠ 2) :
    { v : V₁ | G₁.degree v = d }.ncard = { w : V₂ | G₂.degree w = d }.ncard := by
  let Γ₁ := G₁.toEquilateralMetricGraph L₁ hL₁
  let Γ₂ := G₂.toEquilateralMetricGraph L₂ hL₂
  have (v : V₁) : Finite (Γ₁.IncidHalfEdge v) :=
    Finite.of_equiv _ (G₁.incidHalfEdgeToEquilateralEquiv L₁ hL₁ v).symm
  have (w : V₂) : Finite (Γ₂.IncidHalfEdge w) :=
    Finite.of_equiv _ (G₂.incidHalfEdgeToEquilateralEquiv L₂ hL₂ w).symm
  let eqvPt : { p : Γ₁.Point // HasBranchOrder p d } ≃ { q : Γ₂.Point // HasBranchOrder q d } :=
    ⟨fun p ↦ ⟨Φ p.val, (hasBranchOrder_iff_of_homeomorph Φ p.val d).mpr p.property⟩,
     fun q ↦ ⟨Φ.symm q.val, (hasBranchOrder_iff_of_homeomorph Φ.symm q.val d).mpr q.property⟩,
     fun p ↦ Subtype.ext (Φ.symm_apply_apply p.val), fun q ↦ Subtype.ext (Φ.apply_symm_apply q.val)⟩
  let eqvV : { v : V₁ | G₁.degree v = d } ≃ { w : V₂ | G₂.degree w = d } :=
    (Equiv.subtypeEquivRight fun v ↦
      (G₁.vertexDegree_toEquilateralMetricGraph L₁ hL₁ v).symm ▸ Iff.rfl).trans <|
    (vertexDegreeSubtypeEquivHasBranchOrder Γ₁ hd).trans <| eqvPt.trans <|
    (vertexDegreeSubtypeEquivHasBranchOrder Γ₂ hd).symm.trans <|
    Equiv.subtypeEquivRight fun w ↦ (G₂.vertexDegree_toEquilateralMetricGraph L₂ hL₂ w) ▸ Iff.rfl
  rw [Set.ncard_def, Set.ncard_def]
  exact congrArg ENat.toNat (ENat.card_congr eqvV)

/-- Topological non-homeomorphism criterion via mismatch in degree-`d` vertex counts (`d ≠ 2`). -/
theorem isEmpty_homeomorph_toEquilateralMetricGraph_of_ncard_degree_ne {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [∀ v, Fintype (G₁.neighborSet v)] [∀ w, Fintype (G₂.neighborSet w)]
    (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    [Fact (G₁.toEquilateralMetricGraph L₁ hL₁).IsPreconnected]
    [Fact (G₂.toEquilateralMetricGraph L₂ hL₂).IsPreconnected] {d : ℕ} (hd : d ≠ 2)
    (hne : { v : V₁ | G₁.degree v = d }.ncard ≠ { w : V₂ | G₂.degree w = d }.ncard) :
    IsEmpty ((G₁.toEquilateralMetricGraph L₁ hL₁).Point ≃ₜ
      (G₂.toEquilateralMetricGraph L₂ hL₂).Point) :=
  ⟨fun Φ ↦ hne (ncard_degree_eq_of_homeomorph_toEquilateralMetricGraph Φ hd)⟩

/-- Metric non-isometry criterion via mismatch in degree-`d` vertex counts (`d ≠ 2`). -/
theorem isEmpty_isometryEquiv_toEquilateralMetricGraph_of_ncard_degree_ne {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [∀ v, Fintype (G₁.neighborSet v)] [∀ w, Fintype (G₂.neighborSet w)]
    (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    [Fact (G₁.toEquilateralMetricGraph L₁ hL₁).IsPreconnected]
    [Fact (G₂.toEquilateralMetricGraph L₂ hL₂).IsPreconnected] {d : ℕ} (hd : d ≠ 2)
    (hne : { v : V₁ | G₁.degree v = d }.ncard ≠ { w : V₂ | G₂.degree w = d }.ncard) :
    IsEmpty ((G₁.toEquilateralMetricGraph L₁ hL₁).Point ≃ᵢ
      (G₂.toEquilateralMetricGraph L₂ hL₂).Point) :=
  ⟨fun Ψ ↦ hne (ncard_degree_eq_of_homeomorph_toEquilateralMetricGraph Ψ.toHomeomorph hd)⟩

end BranchOrderMetricGraph

/-! ### 3. Benchmark Equilateral Realizations and Sharpness Witnesses -/

section BenchmarkWitnesses

/-- Canonical combinatorial metric-graph isomorphism between
`(⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph L hL` and `segmentGraph L hL`. -/
noncomputable def completeTwoEquilateralCombIsoSegment (L : ℝ) (hL : 0 < L) :
    CombIso ((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph L hL) (segmentGraph L hL) := by
  let Γ := (⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph L hL
  let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp⟩
  have hne : Γ.src e₀ ≠ Γ.tgt e₀ :=
    (⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph_src_ne_tgt L hL e₀
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  let vEq : Fin 2 ≃ Bool :=
    { toFun := fun v ↦ decide (v = Γ.tgt e₀)
      invFun := fun b ↦ if b then Γ.tgt e₀ else Γ.src e₀
      left_inv := fun v ↦ by
        rcases h01 v with rfl | rfl <;> rcases h01 (Γ.src e₀) with hs | hs <;>
          rcases h01 (Γ.tgt e₀) with ht | ht <;> simp_all
      right_inv := fun b ↦ by cases b <;> simp [hne] }
  have : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := by
    refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ Subtype.ext ?_⟩
    induction z₁ using Sym2.ind with | _ a₁ b₁ =>
    induction z₂ using Sym2.ind with | _ a₂ b₂ =>
    have h1 : a₁ ≠ b₁ := by simpa using hz₁
    have h2 : a₂ ≠ b₂ := by simpa using hz₂
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      first | contradiction | rfl | exact Sym2.eq_swap
  exact
    { vEquiv := vEq
      bEdgeEquiv := ⟨fun _ ↦ (), fun _ ↦ e₀, fun e ↦ Subsingleton.elim e₀ e,
        fun u ↦ Subsingleton.elim () u⟩
      rayEquiv := Equiv.refl Empty
      edgeLen_eq := fun _ ↦ rfl
      endpoints_eq := fun e ↦ by
        obtain rfl : e = e₀ := Subsingleton.elim e e₀
        change s((segmentGraph L hL).src (), (segmentGraph L hL).tgt ()) =
          s(vEq (Γ.src e₀), vEq (Γ.tgt e₀))
        simp [vEq, decide_eq_false hne]
      rayOrigin_eq := fun r ↦ r.elim }

/-- `K_{1,3}` vs `P₄` witness using Mathlib's `SimpleGraph.starGraph (0 : Fin 4)` and
`SimpleGraph.pathGraph 4`: connected `4`-vertex graphs whose equilateral realizations admit
no `CombIso`, no homeomorphism `≃ₜ`, and no global isometry `≃ᵢ`. -/
theorem exists_four_vertex_tree_equilateral_separation_witness :
    ∃ (G₁ G₂ : SimpleGraph (Fin 4))
      (_ : Fact (G₁.toEquilateralMetricGraph 1 zero_lt_one).IsPreconnected)
      (_ : Fact (G₂.toEquilateralMetricGraph 1 zero_lt_one).IsPreconnected),
      G₁.Connected ∧ G₂.Connected ∧
      IsEmpty (CombIso (G₁.toEquilateralMetricGraph 1 zero_lt_one)
        (G₂.toEquilateralMetricGraph 1 zero_lt_one)) ∧
      IsEmpty ((G₁.toEquilateralMetricGraph 1 zero_lt_one).Point ≃ₜ
        (G₂.toEquilateralMetricGraph 1 zero_lt_one).Point) ∧
      IsEmpty ((G₁.toEquilateralMetricGraph 1 zero_lt_one).Point ≃ᵢ
        (G₂.toEquilateralMetricGraph 1 zero_lt_one).Point) := by
  let S₄ := SimpleGraph.starGraph (0 : Fin 4)
  let P₄ := SimpleGraph.pathGraph 4
  have hconn₁ : S₄.Connected := SimpleGraph.connected_starGraph 0
  have hconn₂ : P₄.Connected := SimpleGraph.connected_pathGraph_add_one 3
  have : Fact (S₄.toEquilateralMetricGraph 1 zero_lt_one).IsPreconnected :=
    ⟨hconn₁.preconnected.toEquilateralMetricGraph_isPreconnected 1 zero_lt_one⟩
  have : Fact (P₄.toEquilateralMetricGraph 1 zero_lt_one).IsPreconnected :=
    ⟨hconn₂.preconnected.toEquilateralMetricGraph_isPreconnected 1 zero_lt_one⟩
  have hncard₁ : { v : Fin 4 | S₄.degree v = 3 }.ncard = 1 := by
    have hset : { v : Fin 4 | S₄.degree v = 3 } = {0} := by ext v; fin_cases v <;> decide
    rw [hset, Set.ncard_singleton]
  have hncard₂ : { w : Fin 4 | P₄.degree w = 3 }.ncard = 0 := by
    have hset : { w : Fin 4 | P₄.degree w = 3 } = ∅ := by ext w; fin_cases w <;> decide
    rw [hset, Set.ncard_empty]
  have hne_ncard : { v : Fin 4 | S₄.degree v = 3 }.ncard ≠
      { w : Fin 4 | P₄.degree w = 3 }.ncard := by omega
  have hne_mset : (Finset.univ : Finset (Fin 4)).val.map (fun v ↦ S₄.degree v) ≠
      (Finset.univ : Finset (Fin 4)).val.map (fun w ↦ P₄.degree w) := by
    intro hm
    have hc := congrArg (Multiset.count 3) hm
    have hc1 : Multiset.count 3 ((Finset.univ : Finset (Fin 4)).val.map (fun v ↦ S₄.degree v)) =
        1 := by decide
    have hc2 : Multiset.count 3 ((Finset.univ : Finset (Fin 4)).val.map (fun w ↦ P₄.degree w)) =
        0 := by decide
    omega
  exact ⟨S₄, P₄, inferInstance, inferInstance, hconn₁, hconn₂,
    SimpleGraph.isEmpty_combIso_toEquilateralMetricGraph_of_degree_multiset_ne
      1 1 zero_lt_one zero_lt_one hne_mset,
    isEmpty_homeomorph_toEquilateralMetricGraph_of_ncard_degree_ne
      1 1 zero_lt_one zero_lt_one (by decide : 3 ≠ 2) hne_ncard,
    isEmpty_isometryEquiv_toEquilateralMetricGraph_of_ncard_degree_ne
      1 1 zero_lt_one zero_lt_one (by decide : 3 ≠ 2) hne_ncard⟩

/-- Sharpness of `d ≠ 2`: `⊤ : SimpleGraph (Fin 2)` has `0` degree-`2` vertices while
`SimpleGraph.pathGraph 3` has `1`, yet `K₂(2)` and `P₃(1)` are globally isometric (`≃ᵢ`). -/
theorem exists_degree_two_sharpness_isometryEquiv_witness :
    ∃ (G₂ : SimpleGraph (Fin 3)) (_ : ∀ w, Fintype (G₂.neighborSet w))
      (_ : Fact ((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 2 two_pos).IsPreconnected)
      (_ : Fact (G₂.toEquilateralMetricGraph 1 zero_lt_one).IsPreconnected),
      G₂.Preconnected ∧
      { v : Fin 2 | (⊤ : SimpleGraph (Fin 2)).degree v = 2 }.ncard ≠
        { w : Fin 3 | G₂.degree w = 2 }.ncard ∧
      Nonempty (((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 2 two_pos).Point ≃ᵢ
        (G₂.toEquilateralMetricGraph 1 zero_lt_one).Point) := by
  let P₃ := SimpleGraph.pathGraph 3
  have hP₃ : P₃.Preconnected := SimpleGraph.preconnected_pathGraph 3
  have : Fact ((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 2 two_pos).IsPreconnected :=
    ⟨(SimpleGraph.preconnected_top (V := Fin 2)).toEquilateralMetricGraph_isPreconnected 2 two_pos⟩
  have : Fact (P₃.toEquilateralMetricGraph 1 zero_lt_one).IsPreconnected :=
    ⟨hP₃.toEquilateralMetricGraph_isPreconnected 1 zero_lt_one⟩
  refine ⟨P₃, inferInstance, inferInstance, inferInstance, hP₃, ?_, ?_⟩
  · have h1 : { v : Fin 2 | (⊤ : SimpleGraph (Fin 2)).degree v = 2 } = ∅ := by
      ext v; fin_cases v <;> decide
    have h2 : { w : Fin 3 | P₃.degree w = 2 } = {1} := by
      ext w; fin_cases w <;> decide
    rw [h1, h2, Set.ncard_empty, Set.ncard_singleton]; decide
  · let S := (segmentGraph 2 two_pos).subdivideEdge () 1 ⟨zero_lt_one, one_lt_two⟩
    have : Fact S.IsPreconnected :=
      ⟨((segmentGraph 2 two_pos).isConnected_subdivideEdge () 1 ⟨zero_lt_one, one_lt_two⟩
        (isConnected_segmentGraph 2 two_pos).isPreconnected).2⟩
    let e01 : P₃.edgeSet := ⟨s(0, 1), by decide⟩
    let e12 : P₃.edgeSet := ⟨s(1, 2), by decide⟩
    let vEq : Option Bool ≃ Fin 3 :=
      { toFun := fun | some false => 0 | none => 1 | some true => 2
        invFun := fun | 0 => some false | 1 => none | 2 => some true
        left_inv := fun o ↦ by rcases o with _ | (false | true) <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let eEq : SubdivideEdgeIdx ( () : PUnit.{1} ) ≃ P₃.edgeSet :=
      { toFun := fun | .inl ⟨(), h⟩ => (h rfl).elim | .inr false => e01 | .inr true => e12
        invFun := fun e ↦ if e.val = s(0, 1) then .inr false else .inr true
        left_inv := fun x ↦ by
          rcases x with ⟨⟨⟩, h⟩ | (false | true)
          · exact (h rfl).elim
          · simp [e01]
          · have hne : (s(1, 2) : Sym2 (Fin 3)) ≠ s(0, 1) := by decide
            simp [e12, hne]
        right_inv := fun ⟨z, hz⟩ ↦ by
          induction z using Sym2.ind with | _ a b =>
          fin_cases a <;> fin_cases b
          all_goals
            first
            | (exfalso; revert hz; decide)
            | (apply Subtype.ext; dsimp only [e01, e12]
               split_ifs with h
               · first | rfl | exact Sym2.eq_swap | (exfalso; revert h; decide)
               · first | rfl | exact Sym2.eq_swap | (exfalso; exact h (by decide))) }
    let cIso : CombIso S (P₃.toEquilateralMetricGraph 1 zero_lt_one) :=
      { vEquiv := vEq, bEdgeEquiv := eEq, rayEquiv := Equiv.refl Empty
        edgeLen_eq := fun x ↦ by
          rcases x with ⟨⟨⟩, h⟩ | (false | true)
          · exact (h rfl).elim
          · change (1 : ℝ) = 1; rfl
          · change (1 : ℝ) = (2 : ℝ) - 1; norm_num
        endpoints_eq := fun x ↦ by
          rcases x with ⟨⟨⟩, h⟩ | (false | true)
          · exact (h rfl).elim
          · rw [P₃.toEquilateralMetricGraph_endpoints 1 zero_lt_one]; rfl
          · rw [P₃.toEquilateralMetricGraph_endpoints 1 zero_lt_one]; rfl
        rayOrigin_eq := fun r ↦ r.elim }
    exact ⟨(completeTwoEquilateralCombIsoSegment 2 two_pos).toIsometryEquiv.trans
      (((segmentGraph 2 two_pos).subdivideEdgeIsometryEquiv () 1
        ⟨zero_lt_one, one_lt_two⟩).symm.trans cIso.toIsometryEquiv)⟩

end BenchmarkWitnesses

end MetricGraph
