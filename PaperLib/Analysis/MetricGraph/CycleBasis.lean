module

public import PaperLib.Analysis.MetricGraph.Walk
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Handshaking, Combinatorial Betti Number, Spanning Trees, and Shortest Loop Systems

Finite-combinatorics homology and cycle-basis theory of metric multigraphs built on
`PaperLib.Analysis.MetricGraph.Walk`: handshaking and boundary rank-nullity, spanning trees and
fundamental cycle bases, shortest loop systems (without connectedness), stability under edge-length
perturbations, and nontrivial witnesses on the 2-vertex, 3-edge theta graph.

## Main declarations

- **Handshaking & Betti number**: `MetricGraph.sum_vertexDegree_eq`, `MetricGraph.bettiNumber`,
  `MetricGraph.CombIso.bettiNumber_eq`, `MetricGraph.sum_edgeBoundary_eq_zero`,
  `MetricGraph.mem_range_edgeBoundary_iff`, `MetricGraph.coe_range_edgeBoundary`,
  `MetricGraph.finrank_range_edgeBoundary_eq`, `MetricGraph.card_vertex_le_card_bEdge_add_one`,
  `MetricGraph.bettiNumber_add_card_vertex_eq`, `MetricGraph.finrank_cycleSpace_eq_bettiNumber`,
  `MetricGraph.bettiNumber_eq_zero_iff_card_eq`,
  `MetricGraph.cycleSpace_eq_bot_iff_bettiNumber_eq_zero`
- **Spanning trees & fundamental cycles**: `MetricGraph.Walk.InEdgeSet`,
  `MetricGraph.card_vertex_le_card_add_one_of_spanning`, `MetricGraph.IsSpanningTree`,
  `MetricGraph.isSpanningTree_iff_acyclic`, `MetricGraph.exists_isSpanningTree`,
  `MetricGraph.card_compl_of_isSpanningTree`,
  `MetricGraph.eq_zero_of_chainSupport_subset_isSpanningTree`, `MetricGraph.fundamentalCycle`,
  `MetricGraph.fundamentalCycle_unique`, `MetricGraph.eq_sum_fundamentalCycle`,
  `MetricGraph.eq_sum_filter_fundamentalCycle`, `MetricGraph.fundamentalCycleBasis`
- **Shortest loop systems**: `MetricGraph.basisLengths`, `MetricGraph.IsShortestLoopSystem`,
  `MetricGraph.isShortestLoopSystem_tfae`, `MetricGraph.isShortestLoopSystem_iff_greedy`,
  `MetricGraph.exists_isShortestLoopSystem`, `MetricGraph.shortestLoopBasis`,
  `MetricGraph.shortestLoopLengths`, `MetricGraph.halfShortestLoopLengths`,
  `MetricGraph.span_le_threshold_eq`, `MetricGraph.finrank_span_le_threshold_eq`,
  `MetricGraph.finrank_span_le_threshold_eq_card_filter`,
  `MetricGraph.CombIso.shortestLoopLengths_eq`, `MetricGraph.shortestLoopLengths_le_of_notMem_span`,
  `MetricGraph.shortestLoopLengths_perturb_abs_le`
- **Witnesses**: `MetricGraph.exists_isSpanningTree_nontrivial`,
  `MetricGraph.exists_not_isSpanningTree_nontrivial`,
  `MetricGraph.exists_isShortestLoopSystem_nontrivial`,
  `MetricGraph.exists_not_isShortestLoopSystem_nontrivial`
-/

@[expose] public section

namespace MetricGraph

section WalkEdgeSet
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- Predicate stating that every bounded edge traversed by `p` lies in `T : Finset BEdge`. -/
def Walk.InEdgeSet (T : Finset BEdge) : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil _ => True
  | _, _, .consFwd e _ _ p | _, _, .consBwd e _ _ p => e ∈ T ∧ p.InEdgeSet T

lemma Walk.inEdgeSet_def (T : Finset BEdge) {u v : V} (p : G.Walk u v) :
    p.InEdgeSet T = match p with
      | .nil _ => True | .consFwd e _ _ q | .consBwd e _ _ q => e ∈ T ∧ q.InEdgeSet T := by
  cases p <;> rfl

@[simp] lemma Walk.inEdgeSet_nil (T : Finset BEdge) (u : V) :
    (Walk.nil (G := G) u).InEdgeSet T := trivial

@[simp, grind =] lemma Walk.inEdgeSet_consFwd (T : Finset BEdge) {u v w : V} (e : BEdge)
    (hs : G.src e = u) (ht : G.tgt e = v) (p : G.Walk v w) :
    (Walk.consFwd e hs ht p).InEdgeSet T ↔ e ∈ T ∧ p.InEdgeSet T := Iff.rfl

@[simp, grind =] lemma Walk.inEdgeSet_consBwd (T : Finset BEdge) {u v w : V} (e : BEdge)
    (ht : G.tgt e = u) (hs : G.src e = v) (p : G.Walk v w) :
    (Walk.consBwd e ht hs p).InEdgeSet T ↔ e ∈ T ∧ p.InEdgeSet T := Iff.rfl

lemma Walk.InEdgeSet.mono {T₁ T₂ : Finset BEdge} (hsub : T₁ ⊆ T₂) {u v : V} {p : G.Walk u v}
    (hp : p.InEdgeSet T₁) : p.InEdgeSet T₂ := by
  induction p with
  | nil _ => trivial | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => exact ⟨hsub hp.1, ih hp.2⟩

@[simp, grind =] lemma Walk.inEdgeSet_append (T : Finset BEdge) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).InEdgeSet T ↔ p.InEdgeSet T ∧ q.InEdgeSet T := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih, and_assoc]

@[simp, grind =] lemma Walk.inEdgeSet_reverse (T : Finset BEdge) {u v : V} (p : G.Walk u v) :
    p.reverse.InEdgeSet T ↔ p.InEdgeSet T := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih, and_comm]

/-- If every edge of `p` lies in `T`, then `chainSupport p.toChain ⊆ T`. -/
theorem Walk.chainSupport_toChain_subset [Fintype BEdge] {T : Finset BEdge} {u v : V}
    {p : G.Walk u v} (hp : p.InEdgeSet T) : chainSupport p.toChain ⊆ T := by
  classical
  induction p with
  | nil _ => simp
  | consFwd e _ _ q ih | consBwd e _ _ q ih =>
    intro x hx; have hm := chainSupport_add_subset q.toChain (singleChain e) hx
    rw [Finset.mem_union, chainSupport_singleChain, Finset.mem_singleton] at hm
    exact hm.elim (ih hp.2 ·) (· ▸ hp.1)
end WalkEdgeSet

section HandshakingAndBetti
variable {V BEdge Ray : Type*}

private lemma sum_card_fiber [Fintype V] {α : Type*} [Fintype α] [DecidableEq V] (f : α → V) :
    ∑ v : V, Finset.card {a : α | f a = v} = Fintype.card α := by
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset V)) f

/-- Handshaking lemma: $\sum_{v \in V} \deg(v) = 2|E_{\mathrm{b}}| + |E_\infty|$. -/
theorem sum_vertexDegree_eq [Fintype V] [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) :
    ∑ v : V, G.vertexDegree v = 2 * Fintype.card BEdge + Fintype.card Ray := by
  classical
  simp_rw [G.vertexDegree_eq_card_filter_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_card_fiber G.src, sum_card_fiber G.tgt,
    sum_card_fiber G.rayOrigin, two_mul]

/-- Combinatorial first Betti number $\beta_1(G) := |E_{\mathrm{b}}| + 1 - |V| \in \mathbb{N}$. -/
def bettiNumber [Fintype V] [Fintype BEdge] (_ : MetricGraph V BEdge Ray) : ℕ :=
  Fintype.card BEdge + 1 - Fintype.card V

lemma bettiNumber_def [Fintype V] [Fintype BEdge] (G : MetricGraph V BEdge Ray) :
    G.bettiNumber = Fintype.card BEdge + 1 - Fintype.card V := rfl

/-- Combinatorial metric-graph isomorphisms preserve `bettiNumber`. -/
theorem CombIso.bettiNumber_eq {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    [Fintype V₁] [Fintype BEdge₁] [Fintype V₂] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) : G₂.bettiNumber = G₁.bettiNumber := by
  rw [bettiNumber_def, bettiNumber_def, Fintype.card_congr φ.bEdgeEquiv.symm,
    Fintype.card_congr φ.vEquiv.symm]

private def vertexSumMap [Fintype V] : (V →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun f := ∑ v : V, f v
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

private lemma vertexSumMap_single [Fintype V] (u : V) (a : ZMod 2) :
    vertexSumMap (Finsupp.single u a) = a := by
  classical
  change ∑ v : V, Finsupp.single u a v = a; simp [Finsupp.single_apply]

/-- For every binary `1`-chain `c`, the boundary `G.edgeBoundary c` has zero total vertex sum. -/
theorem sum_edgeBoundary_eq_zero [Fintype V] [Fintype BEdge] (G : MetricGraph V BEdge Ray)
    (c : BEdge → ZMod 2) : ∑ v : V, G.edgeBoundary c v = 0 := by
  change vertexSumMap (G.edgeBoundary c) = 0; rw [G.edgeBoundary_def, map_sum]
  exact Finset.sum_eq_zero fun e _ ↦ by
    rw [map_smul, map_add, vertexSumMap_single, vertexSumMap_single, CharTwo.add_self_eq_zero,
      smul_zero]

private lemma finrank_ker_vertexSumMap [Fintype V] (hV : Nonempty V) :
    Module.finrank (ZMod 2) (LinearMap.ker (vertexSumMap (V := V))) = Fintype.card V - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨v₀⟩ := hV
  have hsurj : LinearMap.range (vertexSumMap (V := V)) = ⊤ :=
    eq_top_iff.mpr fun a _ ↦ ⟨Finsupp.single v₀ a, vertexSumMap_single v₀ a⟩
  have hfin := LinearMap.finrank_range_add_finrank_ker (vertexSumMap (V := V))
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_finsupp_self] at hfin; omega

private def extendByZero [DecidableEq BEdge] (T : Finset BEdge) :
    ({e : BEdge // e ∈ T} → ZMod 2) →ₗ[ZMod 2] (BEdge → ZMod 2) where
  toFun c e := if h : e ∈ T then c ⟨e, h⟩ else 0
  map_add' _ _ := by ext e; by_cases h : e ∈ T <;> simp [h]
  map_smul' _ _ := by ext e; by_cases h : e ∈ T <;> simp [h]

private lemma extendByZero_injective [DecidableEq BEdge] (T : Finset BEdge) :
    Function.Injective (extendByZero T) := fun _ _ h ↦ by
  ext ⟨e, he⟩; simpa [extendByZero, he] using congrFun h e

private lemma exists_preimage_extendByZero [Fintype BEdge] [DecidableEq BEdge] {T : Finset BEdge}
    {c : BEdge → ZMod 2} (hsupp : chainSupport c ⊆ T) :
    ∃ d : {e : BEdge // e ∈ T} → ZMod 2, extendByZero T d = c := by
  refine ⟨fun e ↦ c e.val, funext fun e ↦ ?_⟩; by_cases he : e ∈ T
  · simp [extendByZero, he]
  · simp only [extendByZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right_iff.mpr (he · |>.elim)]
    by_contra hne; exact he (hsupp (mem_chainSupport_iff.mpr (Ne.symm hne)))

private noncomputable def edgeBoundaryOn [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Ray) (T : Finset BEdge) :=
  G.edgeBoundary.comp (extendByZero T)

private lemma range_edgeBoundaryOn_eq_ker [Fintype V] [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Ray) {T : Finset BEdge} (hV : Nonempty V)
    (hspan : ∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet T) :
    LinearMap.range (G.edgeBoundaryOn T) = LinearMap.ker (vertexSumMap (V := V)) := by
  classical
  ext f; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  change (∃ c, G.edgeBoundary (extendByZero T c) = f) ↔ ∑ v : V, f v = 0
  refine ⟨by rintro ⟨c, rfl⟩; exact G.sum_edgeBoundary_eq_zero _, fun hf ↦ ?_⟩
  obtain ⟨v₀⟩ := hV; choose p hp using fun v : V ↦ hspan v₀ v
  let c : BEdge → ZMod 2 := ∑ v : V, f v • (p v).toChain
  have hsupp : chainSupport c ⊆ T := fun e he ↦ by
    rw [mem_chainSupport_iff] at he
    simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact Walk.chainSupport_toChain_subset (hp v)
      (mem_chainSupport_iff.mpr (right_ne_zero_of_mul hv))
  obtain ⟨d, hd⟩ := exists_preimage_extendByZero hsupp
  refine ⟨d, ?_⟩; rw [hd]; simp only [c, map_sum, map_smul, edgeBoundary_walk_toChain]
  rw [Finset.sum_congr rfl fun v _ ↦ smul_add (f v) _ _, Finset.sum_add_distrib,
    ← Finset.sum_smul, hf, zero_smul, zero_add]
  ext u; simp

private lemma finrank_ker_edgeBoundaryOn_add [Fintype V] [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Ray) {T : Finset BEdge} (hV : Nonempty V)
    (hspan : ∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet T) :
    (Fintype.card V - 1) + Module.finrank (ZMod 2) (LinearMap.ker (G.edgeBoundaryOn T)) =
      T.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin := LinearMap.finrank_range_add_finrank_ker (G.edgeBoundaryOn T)
  rw [G.range_edgeBoundaryOn_eq_ker hV hspan, finrank_ker_vertexSumMap hV,
    Module.finrank_pi, Fintype.card_coe] at hfin; omega

section ConnectedBetti
variable [Fintype V] [Fintype BEdge] (G : MetricGraph V BEdge Ray)

/-- On a connected finite graph, `f ∈ range G.edgeBoundary` iff $\sum_{v \in V} f(v) = 0$. -/
theorem mem_range_edgeBoundary_iff (hG : G.IsConnected) (f : V →₀ ZMod 2) :
    f ∈ LinearMap.range G.edgeBoundary ↔ ∑ v : V, f v = 0 := by
  classical
  have hspan : ∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet Finset.univ := fun u v ↦ by
    obtain ⟨p⟩ := hG.isPreconnected u v
    exact ⟨p, by induction p with | nil _ => trivial | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih =>
      exact ⟨Finset.mem_univ _, ih⟩⟩
  refine ⟨by rintro ⟨c, rfl⟩; exact G.sum_edgeBoundary_eq_zero c, fun hf ↦ ?_⟩
  obtain ⟨d, hd⟩ : f ∈ LinearMap.range (G.edgeBoundaryOn Finset.univ) := by
    rw [G.range_edgeBoundaryOn_eq_ker hG.nonempty hspan]; exact hf
  exact ⟨extendByZero Finset.univ d, hd⟩

/-- On a connected finite graph, `range G.edgeBoundary` is `{f : V →₀ ZMod 2 | ∑ v, f v = 0}`. -/
theorem coe_range_edgeBoundary (hG : G.IsConnected) :
    (LinearMap.range G.edgeBoundary : Set (V →₀ ZMod 2)) =
      {f : V →₀ ZMod 2 | ∑ v : V, f v = 0} := by ext f; exact G.mem_range_edgeBoundary_iff hG f

/-- On a connected finite graph, `range G.edgeBoundary` has dimension `Fintype.card V - 1`. -/
theorem finrank_range_edgeBoundary_eq (hG : G.IsConnected) :
    Module.finrank (ZMod 2) (LinearMap.range G.edgeBoundary) = Fintype.card V - 1 := by
  have heq : LinearMap.range G.edgeBoundary = LinearMap.ker (vertexSumMap (V := V)) := by
    ext f; exact G.mem_range_edgeBoundary_iff hG f
  rw [heq, finrank_ker_vertexSumMap hG.nonempty]

/-- On any connected finite-vertex, finite-edge multigraph, $|V| \le |E_{\mathrm{b}}| + 1$. -/
theorem card_vertex_le_card_bEdge_add_one (hG : G.IsConnected) :
    Fintype.card V ≤ Fintype.card BEdge + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin := LinearMap.finrank_range_add_finrank_ker G.edgeBoundary
  rw [G.finrank_range_edgeBoundary_eq hG, Module.finrank_pi] at hfin
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty; omega

/-- On any connected finite-vertex, finite-edge graph, $\beta_1(G) + |V| = |E_{\mathrm{b}}| + 1$. -/
theorem bettiNumber_add_card_vertex_eq (hG : G.IsConnected) :
    G.bettiNumber + Fintype.card V = Fintype.card BEdge + 1 := by
  rw [bettiNumber_def]; have := G.card_vertex_le_card_bEdge_add_one hG; omega

/-- Rank-nullity dimension formula: $\dim_{\mathbb{F}_2} Z_1(G; \mathbb{F}_2) = \beta_1(G)$. -/
theorem finrank_cycleSpace_eq_bettiNumber (hG : G.IsConnected) :
    Module.finrank (ZMod 2) G.cycleSpace = G.bettiNumber := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin := LinearMap.finrank_range_add_finrank_ker G.edgeBoundary
  rw [G.finrank_range_edgeBoundary_eq hG, Module.finrank_pi, ← G.cycleSpace_def] at hfin
  rw [bettiNumber_def]; have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty; omega

/-- A connected finite graph has `G.bettiNumber = 0` iff $|E_{\mathrm{b}}| + 1 = |V|$. -/
theorem bettiNumber_eq_zero_iff_card_eq (hG : G.IsConnected) :
    G.bettiNumber = 0 ↔ Fintype.card BEdge + 1 = Fintype.card V := by
  have := G.bettiNumber_add_card_vertex_eq hG; omega

/-- On a connected finite graph, `G.cycleSpace = ⊥` iff `G.bettiNumber = 0`. -/
theorem cycleSpace_eq_bot_iff_bettiNumber_eq_zero (hG : G.IsConnected) :
    G.cycleSpace = ⊥ ↔ G.bettiNumber = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← G.finrank_cycleSpace_eq_bettiNumber hG, Submodule.finrank_eq_zero]
end ConnectedBetti
end HandshakingAndBetti

section SpanningTreesAndFundamentalCycles
variable {V BEdge Ray : Type*}

/-- Every spanning edge set `T` on a finite-edge graph satisfies `Fintype.card V ≤ T.card + 1`. -/
theorem card_vertex_le_card_add_one_of_spanning [Fintype V] [Finite BEdge]
    (G : MetricGraph V BEdge Ray) (hV : Nonempty V) {T : Finset BEdge}
    (hspan : ∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet T) : Fintype.card V ≤ T.card + 1 := by
  classical
  cases nonempty_fintype BEdge
  have := G.finrank_ker_edgeBoundaryOn_add hV hspan
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV; omega

section SpanningTreeDef
variable [Fintype V]

/-- `T : Finset BEdge` is a spanning tree of `G` if `G` is connected, every pair of vertices is
joined by a `T`-walk, and $|T| + 1 = |V|$. -/
def IsSpanningTree (G : MetricGraph V BEdge Ray) (T : Finset BEdge) : Prop :=
  G.IsConnected ∧ (∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet T) ∧ T.card + 1 = Fintype.card V

lemma isSpanningTree_def (G : MetricGraph V BEdge Ray) (T : Finset BEdge) :
    G.IsSpanningTree T = (G.IsConnected ∧ (∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet T) ∧
      T.card + 1 = Fintype.card V) := rfl

@[grind =] lemma isSpanningTree_iff (G : MetricGraph V BEdge Ray) (T : Finset BEdge) :
    G.IsSpanningTree T ↔ G.IsConnected ∧ (∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet T) ∧
      T.card + 1 = Fintype.card V := Iff.rfl

lemma IsSpanningTree.isConnected {G : MetricGraph V BEdge Ray} {T : Finset BEdge}
    (hT : G.IsSpanningTree T) : G.IsConnected := hT.1

lemma IsSpanningTree.exists_walk {G : MetricGraph V BEdge Ray} {T : Finset BEdge}
    (hT : G.IsSpanningTree T) (u v : V) : ∃ p : G.Walk u v, p.InEdgeSet T := hT.2.1 u v

lemma IsSpanningTree.card_add_one {G : MetricGraph V BEdge Ray} {T : Finset BEdge}
    (hT : G.IsSpanningTree T) : T.card + 1 = Fintype.card V := hT.2.2

/-- Acyclicity characterization: a spanning edge set `T` has `T.card + 1 = Fintype.card V` iff no
nonzero binary cycle is supported inside `T`. -/
theorem isSpanningTree_iff_acyclic [Fintype BEdge] (G : MetricGraph V BEdge Ray)
    (T : Finset BEdge) :
    G.IsSpanningTree T ↔ G.IsConnected ∧ (∀ u v : V, ∃ p : G.Walk u v, p.InEdgeSet T) ∧
      ∀ c : G.cycleSpace, chainSupport c.val ⊆ T → c = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine and_congr_right fun hG ↦ and_congr_right fun hspan ↦ ?_
  have hfin := G.finrank_ker_edgeBoundaryOn_add hG.nonempty hspan
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (G.edgeBoundaryOn T)) = 0 ↔
      ∀ c : G.cycleSpace, chainSupport c.val ⊆ T → c = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    refine ⟨fun hbot c hsupp ↦ ?_, fun hcyc d hd ↦ ?_⟩
    · obtain ⟨d, hd⟩ := exists_preimage_extendByZero hsupp
      have hd0 : d = 0 := hbot d (by
        change G.edgeBoundary (extendByZero T d) = 0
        rw [hd]; exact (G.mem_cycleSpace_iff _).mp c.property)
      exact Subtype.ext (by rw [← hd, hd0, map_zero]; rfl)
    · have hc : extendByZero T d ∈ G.cycleSpace := (G.mem_cycleSpace_iff _).mpr hd
      have hsupp : chainSupport (extendByZero T d) ⊆ T := fun e he ↦ by
        by_contra hnot; exact (mem_chainSupport_iff.mp he) (by simp [extendByZero, hnot])
      exact extendByZero_injective T (by simpa using congrArg Subtype.val (hcyc ⟨_, hc⟩ hsupp))
  rw [← hker]; omega

/-- No nonzero cycle in `G.cycleSpace` can be supported inside a spanning tree `T`. -/
theorem eq_zero_of_chainSupport_subset_isSpanningTree [Fintype BEdge]
    {G : MetricGraph V BEdge Ray} {T : Finset BEdge} (hT : G.IsSpanningTree T)
    {c : G.cycleSpace} (hsupp : chainSupport c.val ⊆ T) : c = 0 :=
  ((G.isSpanningTree_iff_acyclic T).mp hT).2.2 c hsupp
end SpanningTreeDef

private lemma Walk.exists_crossing_edge {G : MetricGraph V BEdge Ray} (S : Finset V)
    {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ (e : BEdge) (x y : V), x ∈ S ∧ y ∉ S ∧
      ((G.src e = x ∧ G.tgt e = y) ∨ (G.tgt e = x ∧ G.src e = y)) := by
  classical
  induction p with
  | nil _ => exact absurd hu hw
  | @consFwd u v _ e hs ht _ ih =>
    exact if hv : v ∈ S then ih hv hw else ⟨e, u, v, hu, hv, Or.inl ⟨hs, ht⟩⟩
  | @consBwd u v _ e ht hs _ ih =>
    exact if hv : v ∈ S then ih hv hw else ⟨e, u, v, hu, hv, Or.inr ⟨ht, hs⟩⟩

private lemma grow_spanningTree [Fintype V] [DecidableEq V] {G : MetricGraph V BEdge Ray}
    (hpre : G.IsPreconnected) (v₀ : V) :
    ∀ n : ℕ, ∀ (S : Finset V) (T : Finset BEdge),
      (Sᶜ).card = n → v₀ ∈ S → T.card + 1 = S.card →
      (∀ u ∈ S, ∃ p : G.Walk v₀ u, p.InEdgeSet T) →
      (∀ e ∈ T, G.src e ∈ S ∧ G.tgt e ∈ S) →
      ∃ T' : Finset BEdge, (∀ u : V, ∃ p : G.Walk v₀ u, p.InEdgeSet T') ∧
        T'.card + 1 = Fintype.card V := by
  classical
  intro n; induction n with
  | zero =>
    intro S T hcard _ hTcard hreach _
    have hS : S = Finset.univ := by
      ext u; simp only [Finset.mem_univ, iff_true]; by_contra hu
      have hce : Sᶜ = ∅ := Finset.card_eq_zero.mp hcard
      exact Finset.notMem_empty u (hce ▸ Finset.mem_compl.mpr hu)
    exact ⟨T, fun u ↦ hreach u (hS ▸ Finset.mem_univ u), by rw [hTcard, hS, Finset.card_univ]⟩
  | succ k ih =>
    intro S T hcard hv₀ hTcard hreach hclosed
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Sᶜ).card)
    obtain ⟨pw⟩ := hpre v₀ w
    obtain ⟨e, x, y, hxS, hyS, hxy⟩ := pw.exists_crossing_edge S hv₀ (Finset.mem_compl.mp hw)
    have heT : e ∉ T := fun h ↦ hyS (hxy.elim (·.2 ▸ (hclosed e h).2) (·.2 ▸ (hclosed e h).1))
    have hcard' : ((insert y S)ᶜ).card = k := by
      rw [show (insert y S)ᶜ = (Sᶜ).erase y by ext z; simp,
        Finset.card_erase_of_mem (Finset.mem_compl.mpr hyS), hcard]; omega
    refine ih (insert y S) (insert e T) hcard' (Finset.mem_insert_of_mem hv₀)
      (by rw [Finset.card_insert_of_notMem heT, Finset.card_insert_of_notMem hyS]; omega)
      (fun u hu ↦ ?_) (fun e' he' ↦ ?_)
    · rcases Finset.mem_insert.mp hu with huy | huS
      · subst huy; obtain ⟨px, hpx⟩ := hreach x hxS
        have hq : ∃ q : G.Walk x u, q.InEdgeSet (insert e T) := hxy.elim
          (fun ⟨hs, ht⟩ ↦ ⟨.consFwd e hs ht (.nil u), Finset.mem_insert_self e T, trivial⟩)
          (fun ⟨ht, hs⟩ ↦ ⟨.consBwd e ht hs (.nil u), Finset.mem_insert_self e T, trivial⟩)
        obtain ⟨q, hq⟩ := hq
        exact ⟨px.append q, Walk.inEdgeSet_append _ _ _ |>.mpr
          ⟨hpx.mono (Finset.subset_insert e T), hq⟩⟩
      · obtain ⟨pu, hpu⟩ := hreach u huS; exact ⟨pu, hpu.mono (Finset.subset_insert e T)⟩
    · rcases Finset.mem_insert.mp he' with rfl | he'T
      · rcases hxy with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · exact ⟨hs ▸ Finset.mem_insert_of_mem hxS, ht ▸ Finset.mem_insert_self _ S⟩
        · exact ⟨hs ▸ Finset.mem_insert_self _ S, ht ▸ Finset.mem_insert_of_mem hxS⟩
      · exact ⟨Finset.mem_insert_of_mem (hclosed e' he'T).1,
          Finset.mem_insert_of_mem (hclosed e' he'T).2⟩

/-- Every connected finite-vertex metric multigraph admits a spanning tree. -/
theorem exists_isSpanningTree [Fintype V] (G : MetricGraph V BEdge Ray) (hG : G.IsConnected) :
    ∃ T : Finset BEdge, G.IsSpanningTree T := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨T, hreach, hcard⟩ :=
    grow_spanningTree hG.isPreconnected v₀ (({v₀} : Finset V)ᶜ).card {v₀} ∅ rfl
      (Finset.mem_singleton_self v₀) (by simp)
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact ⟨.nil v₀, trivial⟩)
      (fun e he ↦ absurd he (Finset.notMem_empty e))
  refine ⟨T, hG, fun u v ↦ ?_, hcard⟩
  obtain ⟨pu, hpu⟩ := hreach u; obtain ⟨pv, hpv⟩ := hreach v
  exact ⟨pu.reverse.append pv, by simp [hpu, hpv]⟩

/-- The number of non-tree chords equals the combinatorial first Betti number. -/
theorem card_compl_of_isSpanningTree [Fintype V] [Fintype BEdge] [DecidableEq BEdge]
    {G : MetricGraph V BEdge Ray} {T : Finset BEdge} (hT : G.IsSpanningTree T) :
    (Tᶜ).card = G.bettiNumber := by
  rw [Finset.card_compl, bettiNumber_def]
  have := Finset.card_le_univ T; have := hT.card_add_one; omega

section FundamentalCycleAPI
variable [Fintype V] [Fintype BEdge] (G : MetricGraph V BEdge Ray)

/-- Fundamental cycle $C_T(e) \in Z_1(G; \mathbb{F}_2)$ associated with an edge `e` and spanning
tree `T`: unique cycle supported in `insert e T` with coefficient `1` on `e` when `e ∉ T`, and `0`
when `e ∈ T`. -/
noncomputable def fundamentalCycle (T : Finset BEdge) (hT : G.IsSpanningTree T) (e : BEdge) :
    G.cycleSpace :=
  let p := Classical.choose (hT.exists_walk (G.tgt e) (G.src e))
  ⟨(Walk.consFwd e rfl rfl p).toChain, (Walk.consFwd e rfl rfl p).toChain_mem_cycleSpace⟩

lemma fundamentalCycle_def (T : Finset BEdge) (hT : G.IsSpanningTree T) (e : BEdge) :
    (G.fundamentalCycle T hT e).val =
      (Classical.choose (hT.exists_walk (G.tgt e) (G.src e))).toChain + singleChain e := rfl

private lemma fundamentalCycle_apply_of_notMem_eq {T : Finset BEdge} (hT : G.IsSpanningTree T)
    (e : BEdge) {e' : BEdge} (he' : e' ∉ T) :
    (G.fundamentalCycle T hT e).val e' = singleChain e e' := by
  rw [G.fundamentalCycle_def]
  have hp0 : (Classical.choose (hT.exists_walk (G.tgt e) (G.src e))).toChain e' = 0 := by
    by_contra hne0
    exact he' (Walk.chainSupport_toChain_subset
      (Classical.choose_spec (hT.exists_walk (G.tgt e) (G.src e)))
      (mem_chainSupport_iff.mpr hne0))
  simp [Pi.add_apply, hp0]

/-- Outside `T`, `G.fundamentalCycle T hT e` vanishes on every edge `e' ≠ e`. -/
theorem fundamentalCycle_apply_of_notMem {T : Finset BEdge} (hT : G.IsSpanningTree T) {e e' : BEdge}
    (he' : e' ∉ T) (hne : e' ≠ e) : (G.fundamentalCycle T hT e).val e' = 0 := by
  rw [G.fundamentalCycle_apply_of_notMem_eq hT e he', singleChain_of_ne hne]

/-- The support of `G.fundamentalCycle T hT e` is contained in `insert e T`. -/
theorem chainSupport_fundamentalCycle_subset [DecidableEq BEdge] {T : Finset BEdge}
    (hT : G.IsSpanningTree T) (e : BEdge) :
    chainSupport (G.fundamentalCycle T hT e).val ⊆ insert e T := fun e' he' ↦ by
  rw [Finset.mem_insert]; by_cases h : e' = e
  · exact Or.inl h
  · right; by_contra hnot
    exact (mem_chainSupport_iff.mp he') (G.fundamentalCycle_apply_of_notMem hT hnot h)

/-- For any chord `e ∉ T`, `G.fundamentalCycle T hT e` evaluates to `1` at `e`. -/
@[simp, grind =] theorem fundamentalCycle_apply_self {T : Finset BEdge} (hT : G.IsSpanningTree T)
    {e : BEdge} (he : e ∉ T) : (G.fundamentalCycle T hT e).val e = 1 := by
  rw [G.fundamentalCycle_apply_of_notMem_eq hT e he, singleChain_self]

/-- For any tree edge `e ∈ T`, `G.fundamentalCycle T hT e` is `0`. -/
@[simp, grind =] theorem fundamentalCycle_of_mem {T : Finset BEdge} (hT : G.IsSpanningTree T)
    {e : BEdge} (he : e ∈ T) : G.fundamentalCycle T hT e = 0 :=
  eq_zero_of_chainSupport_subset_isSpanningTree hT fun e' he' ↦ by
    by_cases h : e' = e
    · exact h ▸ he
    · by_contra hnot
      exact (mem_chainSupport_iff.mp he') (G.fundamentalCycle_apply_of_notMem hT hnot h)

/-- Uniqueness of the fundamental cycle: any cycle `c` supported in `insert e T` with `c.1 e = 1`
(for `e ∉ T`) equals `G.fundamentalCycle T hT e`. -/
theorem fundamentalCycle_unique [DecidableEq BEdge] {T : Finset BEdge} (hT : G.IsSpanningTree T)
    {e : BEdge} (he : e ∉ T) {c : G.cycleSpace} (hsupp : chainSupport c.val ⊆ insert e T)
    (hce : c.val e = 1) : c = G.fundamentalCycle T hT e := by
  have hdiff : c + G.fundamentalCycle T hT e = 0 :=
    eq_zero_of_chainSupport_subset_isSpanningTree hT fun e' he' ↦ by
      rw [mem_chainSupport_iff] at he'; by_cases h : e' = e
      · subst h; exfalso; apply he'; change c.val e' + (G.fundamentalCycle T hT e').val e' = 0
        rw [hce, G.fundamentalCycle_apply_self hT he, CharTwo.add_self_eq_zero]
      · by_contra hnot; apply he'; change c.val e' + (G.fundamentalCycle T hT e).val e' = 0
        have hc0 : c.val e' = 0 := by
          by_contra hne0
          exact (Finset.mem_insert.mp (hsupp (mem_chainSupport_iff.mpr hne0))).elim h hnot
        rw [hc0, G.fundamentalCycle_apply_of_notMem hT hnot h, add_zero]
  ext e'; exact CharTwo.add_eq_zero.mp (congrFun (congrArg Subtype.val hdiff) e')

private lemma sum_smul_fundamentalCycle_apply [DecidableEq BEdge] {T : Finset BEdge}
    (hT : G.IsSpanningTree T) (g : {e : BEdge // e ∉ T} → ZMod 2) (e' : {e : BEdge // e ∉ T}) :
    (∑ e : {e : BEdge // e ∉ T}, g e • G.fundamentalCycle T hT e.val).val e'.val = g e' := by
  have hval : (∑ e : {e : BEdge // e ∉ T}, g e • G.fundamentalCycle T hT e.val).val e'.val =
      ∑ e : {e : BEdge // e ∉ T}, g e * (G.fundamentalCycle T hT e.val).val e'.val := by
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hval, Finset.sum_eq_single e']
  · rw [G.fundamentalCycle_apply_self hT e'.property, mul_one]
  · intro e _ hne
    rw [G.fundamentalCycle_apply_of_notMem hT e'.property
        (Subtype.coe_ne_coe.mpr hne).symm, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ e') h

/-- Fundamental-cycle expansion: every binary cycle `z` equals the sum over chords `e ∉ T` of
`z.1 e • fundamentalCycle T hT e`. -/
theorem eq_sum_fundamentalCycle [DecidableEq BEdge] {T : Finset BEdge} (hT : G.IsSpanningTree T)
    (z : G.cycleSpace) :
    z = ∑ e : {e : BEdge // e ∉ T}, z.val e.val • G.fundamentalCycle T hT e.val := by
  let s : G.cycleSpace := ∑ e : {e : BEdge // e ∉ T}, z.val e.val • G.fundamentalCycle T hT e.val
  have hdiff : z + s = 0 := eq_zero_of_chainSupport_subset_isSpanningTree hT fun e' he' ↦ by
    by_contra hnot; apply (mem_chainSupport_iff.mp he'); change z.val e' + s.val e' = 0
    rw [G.sum_smul_fundamentalCycle_apply hT
        (fun e ↦ z.val e.val) ⟨e', hnot⟩, CharTwo.add_self_eq_zero]
  ext e'; exact CharTwo.add_eq_zero.mp (congrFun (congrArg Subtype.val hdiff) e')

/-- Filtered `Finset` form of the fundamental-cycle expansion. -/
theorem eq_sum_filter_fundamentalCycle [DecidableEq BEdge] {T : Finset BEdge}
    (hT : G.IsSpanningTree T) (z : G.cycleSpace) :
    z = ∑ e ∈ (Tᶜ).filter (fun e ↦ z.val e = 1), G.fundamentalCycle T hT e := by
  conv_lhs => rw [G.eq_sum_fundamentalCycle hT z]
  rw [show ∑ e : {e : BEdge // e ∉ T}, z.val e.val • G.fundamentalCycle T hT e.val =
      ∑ e ∈ Tᶜ, z.val e • G.fundamentalCycle T hT e from
    Finset.sum_bij (fun e _ ↦ e.val) (fun e _ ↦ Finset.mem_compl.mpr e.property)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, Finset.mem_compl.mp hb⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h : z.val e = 0 ∨ z.val e = 1 := match z.val e with | 0 => Or.inl rfl | 1 => Or.inr rfl
  rcases h with h | h <;> simp [h]

/-- Every cycle belongs to the $\mathbb{F}_2$-span of the fundamental cycles of `T`. -/
theorem fundamentalCycle_mem_span {T : Finset BEdge} (hT : G.IsSpanningTree T) (z : G.cycleSpace) :
    z ∈ Submodule.span (ZMod 2)
      (Set.range fun e : {e : BEdge // e ∉ T} ↦ G.fundamentalCycle T hT e.val) := by
  classical
  rw [G.eq_sum_fundamentalCycle hT z]
  exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

/-- The fundamental cycles of `T` span `G.cycleSpace`. -/
theorem span_fundamentalCycle_eq_top {T : Finset BEdge} (hT : G.IsSpanningTree T) :
    Submodule.span (ZMod 2)
      (Set.range fun e : {e : BEdge // e ∉ T} ↦ G.fundamentalCycle T hT e.val) = ⊤ :=
  eq_top_iff.mpr fun z _ ↦ G.fundamentalCycle_mem_span hT z

/-- The fundamental cycles indexed by chords `e ∉ T` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_fundamentalCycle {T : Finset BEdge} (hT : G.IsSpanningTree T) :
    LinearIndependent (ZMod 2) (fun e : {e : BEdge // e ∉ T} ↦ G.fundamentalCycle T hT e.val) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg e'
  have h := congrFun (congrArg Subtype.val hg) e'.val
  rwa [G.sum_smul_fundamentalCycle_apply hT g e'] at h

/-- Explicit $\mathbb{F}_2$-basis of `G.cycleSpace` formed by the fundamental cycles of `T`. -/
noncomputable def fundamentalCycleBasis {T : Finset BEdge} (hT : G.IsSpanningTree T) :
    Module.Basis {e : BEdge // e ∉ T} (ZMod 2) G.cycleSpace :=
  Module.Basis.mk (G.linearIndependent_fundamentalCycle hT) (G.span_fundamentalCycle_eq_top hT).ge

lemma fundamentalCycleBasis_def {T : Finset BEdge} (hT : G.IsSpanningTree T) :
    G.fundamentalCycleBasis hT = Module.Basis.mk (G.linearIndependent_fundamentalCycle hT)
      (G.span_fundamentalCycle_eq_top hT).ge := rfl

@[simp, grind =] lemma fundamentalCycleBasis_apply {T : Finset BEdge} (hT : G.IsSpanningTree T)
    (e : {e : BEdge // e ∉ T}) :
    G.fundamentalCycleBasis hT e = G.fundamentalCycle T hT e.val := by simp [fundamentalCycleBasis]

@[simp, grind =] lemma fundamentalCycleBasis_repr_apply {T : Finset BEdge}
    (hT : G.IsSpanningTree T) (z : G.cycleSpace) (e : {e : BEdge // e ∉ T}) :
    (G.fundamentalCycleBasis hT).repr z e = z.val e.val := by
  classical
  have h := congrFun (congrArg Subtype.val ((G.fundamentalCycleBasis hT).sum_repr z)) e.val
  simp only [fundamentalCycleBasis_apply] at h
  rwa [G.sum_smul_fundamentalCycle_apply hT (fun x ↦ (G.fundamentalCycleBasis hT).repr z x) e] at h
end FundamentalCycleAPI
end SpanningTreesAndFundamentalCycles

section ShortestLoopSystems
variable {V BEdge Ray : Type*}

section BasicShortest
variable [Fintype BEdge] (G : MetricGraph V BEdge Ray)

/-- Lengths of basis cycles indexed by `i : ι` for an $\mathbb{F}_2$-basis `b` of `G.cycleSpace`. -/
noncomputable def basisLengths {ι : Type*} (b : Module.Basis ι (ZMod 2) G.cycleSpace) (i : ι) : ℝ :=
  G.chainLength (b i).val

lemma basisLengths_def {ι : Type*} (b : Module.Basis ι (ZMod 2) G.cycleSpace) (i : ι) :
    G.basisLengths b i = G.chainLength (b i).val := rfl

/-- Every cycle in a basis of `G.cycleSpace` has strictly positive length. -/
theorem basisLengths_pos {ι : Type*} (b : Module.Basis ι (ZMod 2) G.cycleSpace) (i : ι) :
    0 < G.basisLengths b i := G.chainLength_pos_of_ne_zero fun h ↦ b.ne_zero i (Subtype.ext h)

lemma basisLengths_nonneg {ι : Type*} (b : Module.Basis ι (ZMod 2) G.cycleSpace) (i : ι) :
    0 ≤ G.basisLengths b i := (G.basisLengths_pos b i).le

/-- An ordered $\mathbb{F}_2$-basis `b` of `G.cycleSpace` is a shortest loop system if its lengths
are non-decreasing and componentwise minimal among all non-decreasing ordered bases. -/
def IsShortestLoopSystem
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace) : Prop :=
  Monotone (G.basisLengths b) ∧
    ∀ (b' : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace),
      Monotone (G.basisLengths b') →
      ∀ i : Fin (Module.finrank (ZMod 2) G.cycleSpace), G.basisLengths b i ≤ G.basisLengths b' i

lemma isShortestLoopSystem_def
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace) :
    G.IsShortestLoopSystem b = (Monotone (G.basisLengths b) ∧
      ∀ (b' : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace),
        Monotone (G.basisLengths b') → ∀ i, G.basisLengths b i ≤ G.basisLengths b' i) := rfl

@[grind =] lemma isShortestLoopSystem_iff
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace) :
    G.IsShortestLoopSystem b ↔ Monotone (G.basisLengths b) ∧
      ∀ (b' : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace),
        Monotone (G.basisLengths b') → ∀ i, G.basisLengths b i ≤ G.basisLengths b' i := Iff.rfl

lemma IsShortestLoopSystem.monotone {G : MetricGraph V BEdge Ray}
    {b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace}
    (hb : G.IsShortestLoopSystem b) : Monotone (G.basisLengths b) := hb.1

lemma IsShortestLoopSystem.le_of_monotone {G : MetricGraph V BEdge Ray}
    {b b' : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace}
    (hb : G.IsShortestLoopSystem b) (hb' : Monotone (G.basisLengths b'))
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.basisLengths b i ≤ G.basisLengths b' i := hb.2 b' hb' i
end BasicShortest

private lemma exists_le_notMem_span_lt {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {n : ℕ} (b b' : Module.Basis (Fin n) (ZMod 2) M) (k : Fin n) :
    ∃ j : Fin n, j ≤ k ∧ b' j ∉ Submodule.span (ZMod 2) (b '' {i : Fin n | i < k}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Module.Finite (ZMod 2) M := Module.Finite.of_basis b
  by_contra h; push Not at h
  have hsub : Submodule.span (ZMod 2) (b' '' {j : Fin n | j ≤ k}) ≤
      Submodule.span (ZMod 2) (b '' {i : Fin n | i < k}) :=
    Submodule.span_le.mpr fun _ ⟨j, hj, hx⟩ ↦ hx ▸ h j hj
  have := Submodule.finrank_mono hsub
  have heqS : {i : Fin n // i < k} ≃ Fin k.val :=
    ⟨fun i ↦ ⟨i.val.val, i.property⟩, fun j ↦ ⟨⟨j.val, j.isLt.trans k.isLt⟩, j.isLt⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩
  have heqT : {j : Fin n // j ≤ k} ≃ Fin (k.val + 1) :=
    ⟨fun j ↦ ⟨j.val.val, Nat.lt_succ_of_le j.property⟩,
     fun i ↦ ⟨⟨i.val, by omega⟩, Nat.le_of_lt_succ i.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hdimS : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (b '' {i | i < k})) = k := by
    rw [show b '' {i | i < k} = Set.range (⇑b ∘ (Subtype.val : {i : Fin n // i < k} → Fin n)) by
        ext; simp, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
      Fintype.card_congr heqS, Fintype.card_fin]
  have hdimT : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (b' '' {j | j ≤ k})) = k + 1 := by
    rw [show b' '' {j | j ≤ k} = Set.range (⇑b' ∘ (Subtype.val : {j : Fin n // j ≤ k} → Fin n)) by
        ext; simp, finrank_span_eq_card (b'.linearIndependent.comp _ Subtype.val_injective),
      Fintype.card_congr heqT, Fintype.card_fin]
  omega

private def cycleShiftPerm {n : ℕ} (r m : Fin n) (hrm : r ≤ m) : Equiv.Perm (Fin n) where
  toFun i := if i = r then m else if h : r < i ∧ i ≤ m then ⟨i.val - 1, by omega⟩ else i
  invFun j := if j = m then r else if h : r ≤ j ∧ j < m then ⟨j.val + 1, by omega⟩ else j
  left_inv i := by have : r.val ≤ m.val := hrm; ext; dsimp only; split_ifs <;> grind
  right_inv j := by have : r.val ≤ m.val := hrm; ext; dsimp only; split_ifs <;> grind

private lemma cycleShift_update_lt {n : ℕ} (f : Fin n → ℝ) {r m : Fin n} (hrm : r ≤ m)
    (val : ℝ) {i : Fin n} (hir : i < r) :
    Function.update f m val (cycleShiftPerm r m hrm i) = f i := by
  have hτ : cycleShiftPerm r m hrm i = i := by
    change (if i = r then m else if _ : r < i ∧ i ≤ m then _ else i) = i
    simp [ne_of_lt hir, not_lt_of_gt hir]
  rw [hτ, Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hir hrm))]

private lemma cycleShift_update_self {n : ℕ} (f : Fin n → ℝ) {r m : Fin n} (hrm : r ≤ m)
    (val : ℝ) : Function.update f m val (cycleShiftPerm r m hrm r) = val := by
  change Function.update f m val (if r = r then m else _) = val; simp

private lemma cycleShift_update_mid {n : ℕ} (f : Fin n → ℝ) {r m : Fin n} (hrm : r ≤ m)
    (val : ℝ) {i : Fin n} (hri : r < i) (him : i ≤ m) :
    Function.update f m val (cycleShiftPerm r m hrm i) = f ⟨i.val - 1, by omega⟩ := by
  have hτ : cycleShiftPerm r m hrm i = ⟨i.val - 1, by omega⟩ := by
    change (if i = r then m else if _ : r < i ∧ i ≤ m then _ else i) = _
    simp [ne_of_gt hri, hri, him]
  have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ m := by
    intro h; have := congrArg Fin.val h; dsimp at this
    have : r.val < i.val := hri; have : i.val ≤ m.val := him; omega
  rw [hτ, Function.update_of_ne hne]

private lemma cycleShift_update_gt {n : ℕ} (f : Fin n → ℝ) {r m : Fin n} (hrm : r ≤ m)
    (val : ℝ) {i : Fin n} (hmi : m < i) :
    Function.update f m val (cycleShiftPerm r m hrm i) = f i := by
  have hτ : cycleShiftPerm r m hrm i = i := by
    change (if i = r then m else if _ : r < i ∧ i ≤ m then _ else i) = i
    simp [ne_of_gt (lt_of_le_of_lt hrm hmi), not_le_of_gt hmi]
  rw [hτ, Function.update_of_ne (ne_of_gt hmi)]

private lemma cycleShift_update_mono {n : ℕ} {f : Fin n → ℝ} (hf : Monotone f) {r m : Fin n}
    (hrm : r ≤ m) {val : ℝ} (hvr : val ≤ f r) (hge : ∀ j < r, f j ≤ val) :
    Monotone (fun i ↦ Function.update f m val (cycleShiftPerm r m hrm i)) := fun i j hij ↦ by
  dsimp only
  rcases lt_trichotomy i r with hir | rfl | hri
  · rw [cycleShift_update_lt f hrm val hir]
    rcases lt_trichotomy j r with hjr | rfl | hrj
    · rw [cycleShift_update_lt f hrm val hjr]; exact hf hij
    · rw [cycleShift_update_self]; exact hge i hir
    · by_cases hjm : j ≤ m
      · rw [cycleShift_update_mid f hrm val hrj hjm]
        exact hf (by change i.val ≤ j.val - 1; have : i.val < r.val := hir
                     have : r.val < j.val := hrj; omega)
      · rw [cycleShift_update_gt f hrm val (not_le.mp hjm)]; exact hf hij
  · rw [cycleShift_update_self]; rcases eq_or_lt_of_le hij with rfl | hrj
    · rw [cycleShift_update_self]
    · by_cases hjm : j ≤ m
      · rw [cycleShift_update_mid f hrm val hrj hjm]
        exact hvr.trans (hf (by change i.val ≤ j.val - 1; have : i.val < j.val := hrj; omega))
      · rw [cycleShift_update_gt f hrm val (not_le.mp hjm)]; exact hvr.trans (hf hij)
  · by_cases him : i ≤ m
    · rw [cycleShift_update_mid f hrm val hri him]; by_cases hjm : j ≤ m
      · rw [cycleShift_update_mid f hrm val (lt_of_lt_of_le hri hij) hjm]
        exact hf (by change i.val - 1 ≤ j.val - 1; have : i.val ≤ j.val := hij; omega)
      · rw [cycleShift_update_gt f hrm val (not_le.mp hjm)]
        exact hf (by change i.val - 1 ≤ j.val; have : i.val ≤ j.val := hij; omega)
    · rw [cycleShift_update_gt f hrm val (not_le.mp him),
        cycleShift_update_gt f hrm val (lt_of_lt_of_le (not_le.mp him) hij)]
      exact hf hij

private lemma linearIndependent_update_of_repr_ne_zero {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {n : ℕ} (b : Module.Basis (Fin n) (ZMod 2) M) {m : Fin n}
    {z : M} (hm : b.repr z m ≠ 0) : LinearIndependent (ZMod 2) (Function.update (⇑b) m z) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Fintype.linearIndependent_iff]; intro g hg
  have heval : ∀ k : Fin n, ∑ x : Fin n, g x * b.repr (Function.update (⇑b) m z x) k = 0 := fun k ↦
    by simpa [map_sum, map_smul, sum_apply, smul_eq_mul] using
      congrArg (fun x ↦ b.repr x k) hg
  have hbm : g m = 0 := by
    have h := heval m; rw [Finset.sum_eq_single m] at h
    · rw [Function.update_self] at h; exact (mul_eq_zero.mp h).resolve_right hm
    · intro i _ hne; rw [Function.update_of_ne hne, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ m) h
  intro i; by_cases hi : i = m
  · exact hi ▸ hbm
  · have h := heval i; rw [Finset.sum_eq_single i] at h
    · simpa [Function.update_of_ne hi, Module.Basis.repr_self] using h
    · intro j _ hj; by_cases hjm : j = m
      · rw [hjm, hbm, zero_mul]
      · rw [Function.update_of_ne hjm, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hj.symm, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Matroid-exchange three-way equivalence characterizing shortest loop systems:
(1) componentwise dominance over all monotone ordered bases,
(2) greedy threshold property, and
(3) lexicographic minimality among all monotone ordered bases. -/
theorem isShortestLoopSystem_tfae [Fintype BEdge] (G : MetricGraph V BEdge Ray)
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace) :
    List.TFAE
      [G.IsShortestLoopSystem b,
       Monotone (G.basisLengths b) ∧
         ∀ (k : Fin (Module.finrank (ZMod 2) G.cycleSpace)) (z : G.cycleSpace),
           z ∉ Submodule.span (ZMod 2) (b '' {j | j < k}) →
             G.chainLength (b k).val ≤ G.chainLength z.val,
       Monotone (G.basisLengths b) ∧
         ∀ (b' : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace),
           Monotone (G.basisLengths b') →
           ¬ ∃ k : Fin (Module.finrank (ZMod 2) G.cycleSpace),
               (∀ j < k, G.basisLengths b' j = G.basisLengths b j) ∧
                 G.basisLengths b' k < G.basisLengths b k] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  tfae_have 1 → 3 := fun ⟨hmono, hdom⟩ ↦
    ⟨hmono, fun b' hb' ⟨k, _, hlt⟩ ↦ not_le_of_gt hlt (hdom b' hb' k)⟩
  tfae_have 2 → 1 := fun ⟨hmono, hgreedy⟩ ↦ ⟨hmono, fun b' hb' k ↦ by
    obtain ⟨j, hjk, hjmem⟩ := exists_le_notMem_span_lt b b' k
    exact (hgreedy k (b' j) hjmem).trans (hb' hjk)⟩
  tfae_have 3 → 2 := fun ⟨hmono, hlex⟩ ↦ ⟨hmono, fun k z hz ↦ by
    classical
    by_contra hlt; rw [not_le] at hlt
    have hex : ∃ m : Fin (Module.finrank (ZMod 2) G.cycleSpace), k ≤ m ∧ b.repr z m ≠ 0 := by
      by_contra hno; push Not at hno; apply hz; rw [← b.sum_repr z]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hik : i < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)
      · rw [hno i (not_lt.mp hik), zero_smul]; exact Submodule.zero_mem _
    obtain ⟨m, hkm, hm⟩ := hex
    let s := Finset.univ.filter fun i : Fin (Module.finrank (ZMod 2) G.cycleSpace) ↦
      G.chainLength z.val < G.chainLength (b i).val
    have hks : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
    let r := s.min' ⟨k, hks⟩
    have hr_mem : G.chainLength z.val < G.chainLength (b r).val :=
      (Finset.mem_filter.mp (s.min'_mem ⟨k, hks⟩)).2
    have hrm : r ≤ m := (Finset.min'_le s k hks).trans hkm
    have hr_min : ∀ j < r, G.basisLengths b j ≤ G.chainLength z.val := fun j hj ↦ by
      by_contra hgt; exact not_le_of_gt hj (Finset.min'_le s j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, not_le.mp hgt⟩))
    have hli := linearIndependent_update_of_repr_ne_zero b hm
    let τ := cycleShiftPerm r m hrm
    let b' := (basisOfLinearIndependentOfCardEqFinrank' (Function.update (⇑b) m z) hli
      (Fintype.card_fin _)).reindex τ.symm
    have hlen : G.basisLengths b' =
        fun i ↦ Function.update (G.basisLengths b) m (G.chainLength z.val) (τ i) := by
      funext i; rw [basisLengths_def, Module.Basis.reindex_apply]
      simp only [Equiv.symm_symm, coe_basisOfLinearIndependentOfCardEqFinrank']
      by_cases h : τ i = m <;> simp [h, basisLengths_def]
    refine hlex b' ?_ ⟨r, fun j hj ↦ ?_, ?_⟩
    · rw [hlen]; exact cycleShift_update_mono hmono hrm hr_mem.le hr_min
    · rw [hlen]; exact cycleShift_update_lt _ hrm _ hj
    · rw [hlen]; dsimp only; rw [cycleShift_update_self]; exact hr_mem⟩
  tfae_finish

/-- Greedy-threshold characterization of `G.IsShortestLoopSystem b`. -/
theorem isShortestLoopSystem_iff_greedy [Fintype BEdge] (G : MetricGraph V BEdge Ray)
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace) :
    G.IsShortestLoopSystem b ↔
      Monotone (G.basisLengths b) ∧
        ∀ (k : Fin (Module.finrank (ZMod 2) G.cycleSpace)) (z : G.cycleSpace),
          z ∉ Submodule.span (ZMod 2) (b '' {j | j < k}) →
            G.chainLength (b k).val ≤ G.chainLength z.val :=
  (G.isShortestLoopSystem_tfae b).out 1 2

private lemma exists_greedy_prefix [Fintype BEdge] (G : MetricGraph V BEdge Ray) :
    ∀ k : ℕ, k ≤ Module.finrank (ZMod 2) G.cycleSpace →
      ∃ v : Fin k → G.cycleSpace,
        LinearIndependent (ZMod 2) v ∧ Monotone (fun i ↦ G.chainLength (v i).val) ∧
        ∀ (i : Fin k) (z : G.cycleSpace),
          z ∉ Submodule.span (ZMod 2) (v '' {j | j < i}) →
            G.chainLength (v i).val ≤ G.chainLength z.val := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k; induction k with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, linearIndependent_empty_type,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk; obtain ⟨v, hli, hmono, hgreedy⟩ := ih (Nat.le_of_succ_le hk)
    let W := Submodule.span (ZMod 2) (Set.range v)
    have hWne : W ≠ ⊤ := fun h ↦ by
      have : Module.finrank (ZMod 2) W = k := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      rw [h, finrank_top] at this; omega
    let S : Finset G.cycleSpace := Finset.univ.filter fun z ↦ z ∉ W
    have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hWne (eq_top_iff.mpr fun z _ ↦ by
        by_contra hz
        exact Finset.notMem_empty z (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩))
    obtain ⟨z₀, hz₀S, hz₀min⟩ := Finset.exists_min_image S (fun z ↦ G.chainLength z.val) hSne
    have hz₀W : z₀ ∉ W := (Finset.mem_filter.mp hz₀S).2
    let v' : Fin (k + 1) → G.cycleSpace := Fin.snoc v z₀
    have hli' : LinearIndependent (ZMod 2) v' := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsplit : ∑ i : Fin k, g i.castSucc • v i + g (Fin.last k) • z₀ = 0 := by
        simpa [v', Fin.sum_univ_castSucc] using hg
      have hlast : g (Fin.last k) = 0 := by
        by_contra hne; apply hz₀W
        rw [show z₀ = (g (Fin.last k))⁻¹ • (- ∑ i : Fin k, g i.castSucc • v i) by
          rw [← eq_neg_of_add_eq_zero_right hsplit, inv_smul_smul₀ hne]]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
      rw [hlast, zero_smul, add_zero] at hsplit
      exact Fin.lastCases hlast
        ((Fintype.linearIndependent_iff.mp hli) (fun i ↦ g i.castSucc) hsplit)
    have hle_last : ∀ i : Fin k, G.chainLength (v i).val ≤ G.chainLength z₀.val := fun i ↦
      hgreedy i z₀ fun hz ↦ hz₀W (Submodule.span_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩) hz)
    refine ⟨v', hli', fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · revert hij; refine Fin.lastCases (fun hij ↦ by rw [le_antisymm (Fin.le_last j) hij])
        (fun i' ↦ Fin.lastCases (fun _ ↦ by simpa [v'] using hle_last i')
          (fun j' hij ↦ by simpa [v'] using hmono (Fin.castSucc_le_castSucc_iff.mp hij)) j) i
    · refine Fin.lastCases (fun z hz ↦ ?_) (fun i' z hz ↦ ?_) i
      · have himg : v' '' {j | j < Fin.last k} = Set.range v := by
          ext x; refine ⟨?_, fun ⟨j', hj'⟩ ↦
            ⟨j'.castSucc, Fin.castSucc_lt_last j', by simpa [v'] using hj'⟩⟩
          rintro ⟨j, hj, rfl⟩; revert hj
          exact Fin.lastCases (fun hlt ↦ (lt_irrefl _ (Set.mem_ofPred.mp hlt)).elim)
            (fun j' _ ↦ ⟨j', by simp [v']⟩) j
        rw [himg] at hz; simpa [v'] using hz₀min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
      · have himg : v' '' {j | j < i'.castSucc} = v '' {j | j < i'} := by
          ext x; refine ⟨?_, fun ⟨j', hj', hx⟩ ↦
            ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj', by simpa [v'] using hx⟩⟩
          rintro ⟨j, hj, rfl⟩; revert hj
          exact Fin.lastCases (fun hlt ↦ (lt_irrefl _ (lt_of_lt_of_le (Set.mem_ofPred.mp hlt)
            (Fin.le_last _))).elim)
            (fun j' hj' ↦ ⟨j', Fin.castSucc_lt_castSucc_iff.mp hj', by simp [v']⟩) j
        rw [himg] at hz; simpa [v'] using hgreedy i' z hz

/-- Every finite-edge metric multigraph admits a shortest loop system (no connectedness needed). -/
theorem exists_isShortestLoopSystem [Fintype BEdge] (G : MetricGraph V BEdge Ray) :
    ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace,
      G.IsShortestLoopSystem b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hli, hmono, hgreedy⟩ :=
    G.exists_greedy_prefix (Module.finrank (ZMod 2) G.cycleSpace) le_rfl
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli (Fintype.card_fin _)
  have hcoe : (⇑b : Fin _ → G.cycleSpace) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hli _
  refine ⟨b, (G.isShortestLoopSystem_iff_greedy b).mpr ⟨fun i j hij ↦ ?_, fun k z hz ↦ ?_⟩⟩
  · rw [basisLengths_def, basisLengths_def, hcoe]; exact hmono hij
  · rw [hcoe] at hz ⊢; exact hgreedy k z hz

section CanonicalLengths
variable [Fintype BEdge] (G : MetricGraph V BEdge Ray)

/-- Chosen canonical shortest loop basis of `G.cycleSpace`. -/
noncomputable def shortestLoopBasis :
    Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace :=
  Classical.choose G.exists_isShortestLoopSystem

lemma shortestLoopBasis_def :
    G.shortestLoopBasis = Classical.choose G.exists_isShortestLoopSystem := rfl

/-- `G.shortestLoopBasis` satisfies `G.IsShortestLoopSystem`. -/
theorem shortestLoopBasis_spec : G.IsShortestLoopSystem G.shortestLoopBasis :=
  Classical.choose_spec G.exists_isShortestLoopSystem

/-- Canonical sorted shortest loop lengths $\Lambda_0(G) \le \dots \le \Lambda_{\beta_1 - 1}(G)$. -/
noncomputable def shortestLoopLengths : Fin (Module.finrank (ZMod 2) G.cycleSpace) → ℝ :=
  G.basisLengths G.shortestLoopBasis

lemma shortestLoopLengths_def : G.shortestLoopLengths = G.basisLengths G.shortestLoopBasis := rfl

/-- Any shortest loop system of `G` has the same sorted lengths as `G.shortestLoopLengths`. -/
theorem shortestLoopLengths_eq_of_isShortestLoopSystem {G : MetricGraph V BEdge Ray}
    {b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace}
    (hb : G.IsShortestLoopSystem b) : G.shortestLoopLengths = G.basisLengths b := by
  ext i
  exact le_antisymm (G.shortestLoopBasis_spec.le_of_monotone hb.monotone i)
    (hb.le_of_monotone G.shortestLoopBasis_spec.monotone i)

/-- The canonical shortest loop lengths are non-decreasing. -/
theorem monotone_shortestLoopLengths : Monotone G.shortestLoopLengths :=
  G.shortestLoopBasis_spec.monotone

/-- Every canonical shortest loop length is strictly positive. -/
theorem shortestLoopLengths_pos (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    0 < G.shortestLoopLengths i := G.basisLengths_pos G.shortestLoopBasis i

/-- Canonical half-shortest-loop lengths $s_i(G) := \Lambda_i(G) / 2 > 0$. -/
noncomputable def halfShortestLoopLengths (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) : ℝ :=
  G.shortestLoopLengths i / 2

lemma halfShortestLoopLengths_def (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.halfShortestLoopLengths i = G.shortestLoopLengths i / 2 := rfl

/-- The half-shortest-loop lengths are non-decreasing. -/
theorem monotone_halfShortestLoopLengths : Monotone G.halfShortestLoopLengths :=
  fun _ _ hij ↦ div_le_div_of_nonneg_right (G.monotone_shortestLoopLengths hij) (by norm_num)

/-- Every half-shortest-loop length is strictly positive. -/
theorem halfShortestLoopLengths_pos (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    0 < G.halfShortestLoopLengths i := half_pos (G.shortestLoopLengths_pos i)

/-- Greedy lower bound: if `b` is a shortest loop system and `z ∉ span {b j | j < k}`, then
`G.shortestLoopLengths k ≤ G.chainLength z.1`. -/
theorem shortestLoopLengths_le_of_notMem_span {G : MetricGraph V BEdge Ray}
    {b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace}
    (hb : G.IsShortestLoopSystem b) (k : Fin (Module.finrank (ZMod 2) G.cycleSpace))
    {z : G.cycleSpace} (hz : z ∉ Submodule.span (ZMod 2) (b '' {j | j < k})) :
    G.shortestLoopLengths k ≤ G.chainLength z.val := by
  rw [shortestLoopLengths_eq_of_isShortestLoopSystem hb, basisLengths_def]
  exact ((G.isShortestLoopSystem_iff_greedy b).mp hb).2 k z hz

/-- Threshold-span equality: for every `r : ℝ` and shortest loop system `b`, the span of cycles of
length `≤ r` equals the span of elements of `b` of length `≤ r`. -/
theorem span_le_threshold_eq {G : MetricGraph V BEdge Ray}
    {b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace}
    (hb : G.IsShortestLoopSystem b) (r : ℝ) :
    Submodule.span (ZMod 2) {c : G.cycleSpace | G.chainLength c.val ≤ r} =
      Submodule.span (ZMod 2) (b '' {i | G.chainLength (b i).val ≤ r}) := by
  refine le_antisymm ?_ (Submodule.span_mono (by rintro _ ⟨i, hi, rfl⟩; exact hi))
  rw [Submodule.span_le]; intro z hz; classical
  let s := Finset.univ.filter fun i : Fin (Module.finrank (ZMod 2) G.cycleSpace) ↦
    r < G.chainLength (b i).val
  by_cases hs : s.Nonempty
  · let k := s.min' hs
    have hkr : r < G.chainLength (b k).val := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hset : {i | i < k} = {i | G.chainLength (b i).val ≤ r} := by
      ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · by_contra hgt; exact not_le_of_gt hi
          (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩))
      · by_contra hge
        have hle : G.chainLength (b k).val ≤ G.chainLength (b i).val := hb.monotone (not_lt.mp hge)
        linarith [Set.mem_ofPred.mp hi]
    rw [← hset]; by_contra hznot
    exact not_lt_of_ge ((((G.isShortestLoopSystem_iff_greedy b).mp hb).2 k z hznot).trans hz) hkr
  · have hall : ∀ i, G.chainLength (b i).val ≤ r := fun i ↦ by
      by_contra hgt; exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩⟩
    rw [show b '' {i | G.chainLength (b i).val ≤ r} = Set.range b by ext; simp [hall], b.span_eq]
    trivial

/-- Dimension of the sublevel cycle space: for every `r : ℝ`,
$\dim_{\mathbb{F}_2} \mathrm{span}\{c \in Z_1(G; \mathbb{F}_2) : \ell(c) \le r\}$ equals the
number of shortest loop lengths `≤ r`. -/
theorem finrank_span_le_threshold_eq (r : ℝ) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) {c : G.cycleSpace | G.chainLength c.val ≤ r}) =
      Nat.card {i : Fin (Module.finrank (ZMod 2) G.cycleSpace) // G.shortestLoopLengths i ≤ r} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [span_le_threshold_eq G.shortestLoopBasis_spec r]
  let b := G.shortestLoopBasis
  have hli := b.linearIndependent.comp
    (Subtype.val : {i : Fin _ // G.shortestLoopLengths i ≤ r} → _) Subtype.val_injective
  rw [show b '' {i | G.chainLength (b i).val ≤ r} =
      Set.range (⇑b ∘ (Subtype.val : {i : Fin _ // G.shortestLoopLengths i ≤ r} → _)) by
        ext; simp [b, shortestLoopLengths_def, basisLengths_def],
    finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- Filtered `Finset.card` form of `finrank_span_le_threshold_eq`. -/
theorem finrank_span_le_threshold_eq_card_filter (r : ℝ)
    [DecidablePred fun i ↦ G.shortestLoopLengths i ≤ r] :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) {c : G.cycleSpace | G.chainLength c.val ≤ r}) =
      (Finset.univ.filter (fun i ↦ G.shortestLoopLengths i ≤ r)).card := by
  rw [G.finrank_span_le_threshold_eq r, Nat.card_eq_fintype_card, Fintype.card_subtype]
end CanonicalLengths

section TransferAndPerturb
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}

/-- Combinatorial metric-graph isomorphisms preserve `Module.finrank (ZMod 2) G.cycleSpace`. -/
theorem CombIso.finrank_cycleSpace_eq (φ : G₁.CombIso G₂) :
    Module.finrank (ZMod 2) G₁.cycleSpace = Module.finrank (ZMod 2) G₂.cycleSpace :=
  φ.cycleSpaceEquiv.finrank_eq

/-- Combinatorial metric-graph isomorphisms preserve `shortestLoopLengths` up to `Fin.cast`. -/
theorem CombIso.shortestLoopLengths_eq (φ : G₁.CombIso G₂)
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) :
    G₂.shortestLoopLengths (Fin.cast φ.finrank_cycleSpace_eq i) = G₁.shortestLoopLengths i := by
  let hdim := φ.finrank_cycleSpace_eq
  let b₂ := (G₁.shortestLoopBasis.map φ.cycleSpaceEquiv).reindex (finCongr hdim)
  have hb₂_len : ∀ j, G₂.basisLengths b₂ j =
      G₁.basisLengths G₁.shortestLoopBasis (Fin.cast hdim.symm j) := fun j ↦ by
    rw [basisLengths_def, basisLengths_def, Module.Basis.reindex_apply]
    exact φ.chainLength_cycleSpaceEquiv _
  have hb₂_mono : Monotone (G₂.basisLengths b₂) := fun j₁ j₂ hj ↦ by
    rw [hb₂_len, hb₂_len]
    exact G₁.shortestLoopBasis_spec.monotone (by change j₁.val ≤ j₂.val; exact hj)
  have hb₂_short : G₂.IsShortestLoopSystem b₂ := ⟨hb₂_mono, fun b₂' hb₂' j ↦ by
    let b₁' := (b₂'.map φ.cycleSpaceEquiv.symm).reindex (finCongr hdim.symm)
    have hb₁'_len : ∀ k, G₁.basisLengths b₁' k = G₂.basisLengths b₂' (Fin.cast hdim k) := fun k ↦ by
      rw [basisLengths_def, basisLengths_def, Module.Basis.reindex_apply]
      simpa using (φ.chainLength_cycleSpaceEquiv (φ.cycleSpaceEquiv.symm _)).symm
    have hb₁'_mono : Monotone (G₁.basisLengths b₁') := fun k₁ k₂ hk ↦ by
      rw [hb₁'_len, hb₁'_len]; exact hb₂' (by change k₁.val ≤ k₂.val; exact hk)
    rw [hb₂_len]
    simpa [hb₁'_len] using
      G₁.shortestLoopBasis_spec.le_of_monotone hb₁'_mono (Fin.cast hdim.symm j)⟩
  rw [shortestLoopLengths_eq_of_isShortestLoopSystem hb₂_short, hb₂_len]
  simp [shortestLoopLengths_def]

/-- Combinatorial metric-graph isomorphisms preserve `halfShortestLoopLengths`. -/
theorem CombIso.halfShortestLoopLengths_eq (φ : G₁.CombIso G₂)
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) :
    G₂.halfShortestLoopLengths (Fin.cast φ.finrank_cycleSpace_eq i) =
      G₁.halfShortestLoopLengths i := by
  rw [halfShortestLoopLengths_def, halfShortestLoopLengths_def, φ.shortestLoopLengths_eq]
end TransferAndPerturb

/-- Graphs sharing `(src, tgt)` have identical binary cycle spaces. -/
theorem cycleSpace_eq_of_src_tgt [Fintype BEdge] {G₁ G₂ : MetricGraph V BEdge Ray}
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) : G₁.cycleSpace = G₂.cycleSpace := by
  ext c; rw [G₁.mem_cycleSpace_iff, G₂.mem_cycleSpace_iff, G₁.edgeBoundary_def, G₂.edgeBoundary_def,
    hsrc, htgt]

/-- Graphs sharing `(src, tgt)` have identical cycle-space dimension. -/
theorem finrank_cycleSpace_eq_of_src_tgt [Fintype BEdge] {G₁ G₂ : MetricGraph V BEdge Ray}
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) :
    Module.finrank (ZMod 2) G₁.cycleSpace = Module.finrank (ZMod 2) G₂.cycleSpace := by
  rw [cycleSpace_eq_of_src_tgt hsrc htgt]

/-- Edge-length perturbation bound on binary `1`-chains. -/
theorem abs_chainLength_sub_le [Fintype BEdge] {G₁ G₂ : MetricGraph V BEdge Ray}
    {δ : ℝ} (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ) (c : BEdge → ZMod 2) :
    |G₁.chainLength c - G₂.chainLength c| ≤ (Fintype.card BEdge : ℝ) * δ := by
  rw [G₁.chainLength_def, G₂.chainLength_def, ← Finset.sum_sub_distrib]
  by_cases hE : Nonempty BEdge
  · obtain ⟨e₀⟩ := hE; have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ e₀)
    calc |∑ e ∈ chainSupport c, (G₁.edgeLen e - G₂.edgeLen e)|
        ≤ ∑ e ∈ chainSupport c, |G₁.edgeLen e - G₂.edgeLen e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ chainSupport c, δ := Finset.sum_le_sum fun e _ ↦ hδ e
      _ = ((chainSupport c).card : ℝ) * δ := by simp
      _ ≤ (Fintype.card BEdge : ℝ) * δ := by gcongr; exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · rw [not_nonempty_iff] at hE
    simp [Finset.eq_empty_of_isEmpty (chainSupport c), Fintype.card_eq_zero]

private lemma shortestLoopLengths_sub_le_of_perturb [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Ray} (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt)
    {δ : ℝ} (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ)
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) :
    G₂.shortestLoopLengths (Fin.cast (finrank_cycleSpace_eq_of_src_tgt hsrc htgt) i) ≤
      G₁.shortestLoopLengths i + (Fintype.card BEdge : ℝ) * δ := by
  let hdim := finrank_cycleSpace_eq_of_src_tgt hsrc htgt
  let b₁' := (G₁.shortestLoopBasis.map
    (LinearEquiv.ofEq _ _ (cycleSpace_eq_of_src_tgt hsrc htgt))).reindex (finCongr hdim)
  obtain ⟨j, hji, hjnot⟩ := exists_le_notMem_span_lt G₂.shortestLoopBasis b₁' (Fin.cast hdim i)
  have h1 := G₂.shortestLoopLengths_le_of_notMem_span G₂.shortestLoopBasis_spec _ hjnot
  have hval : (b₁' j).val = (G₁.shortestLoopBasis (Fin.cast hdim.symm j)).val := by
    rw [Module.Basis.reindex_apply]; rfl
  have h2 := neg_le_of_abs_le (abs_chainLength_sub_le hδ (b₁' j).val)
  have h3 : G₁.chainLength (b₁' j).val ≤ G₁.shortestLoopLengths i := by
    rw [hval]; exact G₁.monotone_shortestLoopLengths (by change j.val ≤ i.val; exact hji)
  linarith

/-- Stability of shortest loop lengths under edge-length perturbations on a fixed skeleton. -/
theorem shortestLoopLengths_perturb_abs_le [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Ray} (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt)
    {δ : ℝ} (hδ : ∀ e : BEdge, |G₁.edgeLen e - G₂.edgeLen e| ≤ δ)
    (i : Fin (Module.finrank (ZMod 2) G₁.cycleSpace)) :
    |G₁.shortestLoopLengths i -
      G₂.shortestLoopLengths (Fin.cast (finrank_cycleSpace_eq_of_src_tgt hsrc htgt) i)| ≤
      (Fintype.card BEdge : ℝ) * δ := by
  have hδ' : ∀ e : BEdge, |G₂.edgeLen e - G₁.edgeLen e| ≤ δ := fun e ↦ by
    rw [abs_sub_comm]; exact hδ e
  have hup := shortestLoopLengths_sub_le_of_perturb hsrc htgt hδ i
  have hlo := shortestLoopLengths_sub_le_of_perturb hsrc.symm htgt.symm hδ'
    (Fin.cast (finrank_cycleSpace_eq_of_src_tgt hsrc htgt) i)
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hlo
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
end ShortestLoopSystems

section CycleBasisWitnesses
private def thetaEdgeLen : Fin 3 → ℝ := ![1, 2, 3]

private def thetaGraph : MetricGraph Bool (Fin 3) Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) thetaEdgeLen
    (fun e ↦ by fin_cases e <;> simp [thetaEdgeLen]) Empty.elim

private lemma thetaGraph_isConnected : thetaGraph.IsConnected := by
  refine ⟨⟨false⟩, fun u v ↦ ?_⟩; cases u <;> cases v
  · exact ⟨.nil false⟩
  · exact ⟨.consFwd 0 rfl rfl (.nil true)⟩
  · exact ⟨.consBwd 0 rfl rfl (.nil false)⟩
  · exact ⟨.nil true⟩

private lemma thetaGraph_finrank : Module.finrank (ZMod 2) thetaGraph.cycleSpace = 2 := by
  rw [thetaGraph.finrank_cycleSpace_eq_bettiNumber thetaGraph_isConnected, bettiNumber_def]; decide

private lemma thetaGraph_mem_cycleSpace_iff (c : Fin 3 → ZMod 2) :
    c ∈ thetaGraph.cycleSpace ↔ c 0 + c 1 + c 2 = 0 := by
  rw [thetaGraph.mem_cycleSpace_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrArg DFunLike.coe h) false
    rw [thetaGraph.edgeBoundary_apply c false] at h0
    simpa [thetaGraph, Fin.sum_univ_three, add_assoc] using h0
  · ext v; rw [thetaGraph.edgeBoundary_apply c v]
    cases v <;> simpa [thetaGraph, Fin.sum_univ_three, add_assoc] using h

private def thetaC01 : thetaGraph.cycleSpace :=
  ⟨![1, 1, 0], (thetaGraph_mem_cycleSpace_iff _).mpr (by decide)⟩

private def thetaC02 : thetaGraph.cycleSpace :=
  ⟨![1, 0, 1], (thetaGraph_mem_cycleSpace_iff _).mpr (by decide)⟩

private def thetaC12 : thetaGraph.cycleSpace :=
  ⟨![0, 1, 1], (thetaGraph_mem_cycleSpace_iff _).mpr (by decide)⟩

private lemma theta_len (c : Fin 3 → ZMod 2) (i j : Fin 3) (hne : i ≠ j)
    (hs : Finset.univ.filter (fun e : Fin 3 ↦ c e ≠ 0) = {i, j}) :
    thetaGraph.chainLength c = thetaEdgeLen i + thetaEdgeLen j := by
  rw [thetaGraph.chainLength_def, chainSupport_def, hs, Finset.sum_pair hne]; rfl

private lemma thetaC01_len : thetaGraph.chainLength thetaC01.val = 3 := by
  rw [theta_len _ 0 1 (by decide) (by decide)]; simp [thetaEdgeLen]; norm_num

private lemma thetaC02_len : thetaGraph.chainLength thetaC02.val = 4 := by
  rw [theta_len _ 0 2 (by decide) (by decide)]; simp [thetaEdgeLen]; norm_num

private lemma thetaC12_len : thetaGraph.chainLength thetaC12.val = 5 := by
  rw [theta_len _ 1 2 (by decide) (by decide)]; simp [thetaEdgeLen]; norm_num

private lemma theta_cases (z : thetaGraph.cycleSpace) :
    z = 0 ∨ z = thetaC01 ∨ z = thetaC02 ∨ z = thetaC12 := by
  have hz := (thetaGraph_mem_cycleSpace_iff z.val).mp z.property
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun | 0 => Or.inl rfl | 1 => Or.inr rfl
  rcases h2 (z.val 0) with h0 | h0 <;> rcases h2 (z.val 1) with h1 | h1 <;>
    rcases h2 (z.val 2) with h2 | h2
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · rw [h0, h1, h2] at hz; exact absurd hz (by decide)
  · rw [h0, h1, h2] at hz; exact absurd hz (by decide)
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [thetaC12, h0, h1, h2])))
  · rw [h0, h1, h2] at hz; exact absurd hz (by decide)
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [thetaC02, h0, h1, h2])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [thetaC01, h0, h1, h2]))
  · rw [h0, h1, h2] at hz; exact absurd hz (by decide)

private lemma fin_theta_cases (i : Fin (Module.finrank (ZMod 2) thetaGraph.cycleSpace)) :
    i = Fin.cast thetaGraph_finrank.symm 0 ∨ i = Fin.cast thetaGraph_finrank.symm 1 := by
  have hi : i.val < 2 := lt_of_lt_of_eq i.isLt thetaGraph_finrank
  exact (by omega : i.val = 0 ∨ i.val = 1).imp Fin.ext Fin.ext

private lemma theta_li_pair {c₁ c₂ : thetaGraph.cycleSpace} {e₁ e₂ : Fin 3}
    (h11 : c₁.val e₁ = 1) (h21 : c₂.val e₁ = 0) (h12 : c₁.val e₂ = 0) (h22 : c₂.val e₂ = 1) :
    LinearIndependent (ZMod 2) ![c₁, c₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have ha := congrFun (congrArg Subtype.val hg) e₁
  have hb := congrFun (congrArg Subtype.val hg) e₂
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
    Submodule.coe_smul, ZeroMemClass.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, h11, h21, h12, h22, mul_one, mul_zero, add_zero, zero_add] at ha hb
  intro i; fin_cases i <;> assumption

private noncomputable def mkThetaBasis (c₁ c₂ : thetaGraph.cycleSpace)
    (hli : LinearIndependent (ZMod 2) ![c₁, c₂]) :
    Module.Basis (Fin (Module.finrank (ZMod 2) thetaGraph.cycleSpace))
      (ZMod 2) thetaGraph.cycleSpace :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (basisOfLinearIndependentOfCardEqFinrank' ![c₁, c₂] hli
    (by rw [Fintype.card_fin, thetaGraph_finrank])).reindex (finCongr thetaGraph_finrank.symm)

private lemma mkThetaBasis_apply (c₁ c₂ : thetaGraph.cycleSpace)
    (hli : LinearIndependent (ZMod 2) ![c₁, c₂]) (i : Fin 2) :
    mkThetaBasis c₁ c₂ hli (Fin.cast thetaGraph_finrank.symm i) = ![c₁, c₂] i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mkThetaBasis, Module.Basis.reindex_apply]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ![c₁, c₂] hli
    (by rw [Fintype.card_fin, thetaGraph_finrank])) i

private lemma thetaBasis_monotone {b : Module.Basis (Fin (Module.finrank (ZMod 2)
    thetaGraph.cycleSpace)) (ZMod 2) thetaGraph.cycleSpace}
    (hle : thetaGraph.basisLengths b (Fin.cast thetaGraph_finrank.symm 0) ≤
      thetaGraph.basisLengths b (Fin.cast thetaGraph_finrank.symm 1)) :
    Monotone (thetaGraph.basisLengths b) := fun i j hij ↦ by
  rcases fin_theta_cases i with rfl | rfl <;> rcases fin_theta_cases j with rfl | rfl
  · exact le_rfl
  · exact hle
  · exfalso; have : (1 : ℕ) ≤ 0 := hij; omega
  · exact le_rfl

/-- Nontrivial positive witness for `IsSpanningTree` on the 2-vertex, 3-edge theta graph. -/
theorem exists_isSpanningTree_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point) (T : Finset (Fin 3)),
      G.IsSpanningTree T := by
  refine ⟨thetaGraph, inferInstance, {0}, thetaGraph_isConnected, fun u v ↦ ?_, by decide⟩
  cases u <;> cases v
  · exact ⟨.nil false, trivial⟩
  · exact ⟨.consFwd 0 rfl rfl (.nil true), ⟨Finset.mem_singleton_self 0, trivial⟩⟩
  · exact ⟨.consBwd 0 rfl rfl (.nil false), ⟨Finset.mem_singleton_self 0, trivial⟩⟩
  · exact ⟨.nil true, trivial⟩

/-- Nontrivial negative witness failing `IsSpanningTree` on the 2-vertex, 3-edge theta graph. -/
theorem exists_not_isSpanningTree_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point) (T : Finset (Fin 3)),
      ¬ G.IsSpanningTree T :=
  ⟨thetaGraph, inferInstance, {0, 1}, fun h ↦ by have hc := h.card_add_one; norm_num at hc⟩

/-- Nontrivial positive witness for `IsShortestLoopSystem`: on the theta graph with edge lengths
`(1, 2, 3)`, the ordered basis `(c₀₁, c₀₂)` has lengths `(3, 4)` and is a shortest loop system. -/
theorem exists_isShortestLoopSystem_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point)
      (hdim : Module.finrank (ZMod 2) G.cycleSpace = 2)
      (b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace),
      G.IsShortestLoopSystem b ∧
        G.basisLengths b (Fin.cast hdim.symm 0) = 3 ∧
        G.basisLengths b (Fin.cast hdim.symm 1) = 4 := by
  have hli := theta_li_pair (c₁ := thetaC01) (c₂ := thetaC02) (e₁ := 1) (e₂ := 2) rfl rfl rfl rfl
  let b := mkThetaBasis thetaC01 thetaC02 hli
  have hb0 : b (Fin.cast thetaGraph_finrank.symm 0) = thetaC01 := mkThetaBasis_apply _ _ hli 0
  have hb1 : b (Fin.cast thetaGraph_finrank.symm 1) = thetaC02 := mkThetaBasis_apply _ _ hli 1
  have hl0 : thetaGraph.basisLengths b (Fin.cast thetaGraph_finrank.symm 0) = 3 := by
    rw [basisLengths_def, hb0, thetaC01_len]
  have hl1 : thetaGraph.basisLengths b (Fin.cast thetaGraph_finrank.symm 1) = 4 := by
    rw [basisLengths_def, hb1, thetaC02_len]
  refine ⟨thetaGraph, inferInstance, thetaGraph_finrank, b, ?_, hl0, hl1⟩
  rw [thetaGraph.isShortestLoopSystem_iff_greedy b]
  refine ⟨thetaBasis_monotone (by rw [hl0, hl1]; norm_num), fun k z hz ↦ ?_⟩
  rcases fin_theta_cases k with rfl | rfl
  · rw [hb0, thetaC01_len]; rcases theta_cases z with rfl | rfl | rfl | rfl
    · exact absurd (Submodule.zero_mem _) hz
    · rw [thetaC01_len]
    · rw [thetaC02_len]; norm_num
    · rw [thetaC12_len]; norm_num
  · rw [hb1, thetaC02_len]; rcases theta_cases z with rfl | rfl | rfl | rfl
    · exact absurd (Submodule.zero_mem _) hz
    · exfalso; exact hz (Submodule.subset_span ⟨Fin.cast thetaGraph_finrank.symm 0,
        by change (0 : ℕ) < 1; omega, hb0⟩)
    · rw [thetaC02_len]
    · rw [thetaC12_len]; norm_num

/-- Nontrivial negative witness failing `IsShortestLoopSystem`: on the theta graph with edge
lengths `(1, 2, 3)`, the monotone ordered basis `(c₀₁, c₁₂)` has lengths `(3, 5)` and is not a
shortest loop system. -/
theorem exists_not_isShortestLoopSystem_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point)
      (hdim : Module.finrank (ZMod 2) G.cycleSpace = 2)
      (b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace),
      Monotone (G.basisLengths b) ∧ ¬ G.IsShortestLoopSystem b ∧
        G.basisLengths b (Fin.cast hdim.symm 0) = 3 ∧
        G.basisLengths b (Fin.cast hdim.symm 1) = 5 := by
  have hli := theta_li_pair (c₁ := thetaC01) (c₂ := thetaC12) (e₁ := 0) (e₂ := 2) rfl rfl rfl rfl
  let b := mkThetaBasis thetaC01 thetaC12 hli
  have hb0 : b (Fin.cast thetaGraph_finrank.symm 0) = thetaC01 := mkThetaBasis_apply _ _ hli 0
  have hb1 : b (Fin.cast thetaGraph_finrank.symm 1) = thetaC12 := mkThetaBasis_apply _ _ hli 1
  have hl0 : thetaGraph.basisLengths b (Fin.cast thetaGraph_finrank.symm 0) = 3 := by
    rw [basisLengths_def, hb0, thetaC01_len]
  have hl1 : thetaGraph.basisLengths b (Fin.cast thetaGraph_finrank.symm 1) = 5 := by
    rw [basisLengths_def, hb1, thetaC12_len]
  refine ⟨thetaGraph, inferInstance, thetaGraph_finrank, b,
    thetaBasis_monotone (by rw [hl0, hl1]; norm_num), fun hshort ↦ ?_, hl0, hl1⟩
  have hnot : thetaC02 ∉ Submodule.span (ZMod 2)
      (b '' {j | j < Fin.cast thetaGraph_finrank.symm 1}) := by
    have hset : b '' {j | j < Fin.cast thetaGraph_finrank.symm 1} = {thetaC01} := by
      ext x; refine ⟨?_, fun h ↦ by subst h; exact ⟨Fin.cast thetaGraph_finrank.symm 0,
        by change (0 : ℕ) < 1; omega, hb0⟩⟩
      rintro ⟨j, hj, rfl⟩
      rw [show j = Fin.cast thetaGraph_finrank.symm 0 from
        Fin.ext (by have : j.val < 1 := hj; change j.val = 0; omega), hb0]; rfl
    rw [hset, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
    have h2 := congrFun (congrArg Subtype.val ha) (2 : Fin 3)
    simp [thetaC01, thetaC02] at h2
  have hle := ((thetaGraph.isShortestLoopSystem_iff_greedy b).mp hshort).2
    (Fin.cast thetaGraph_finrank.symm 1) thetaC02 hnot
  rw [hb1, thetaC12_len, thetaC02_len] at hle; norm_num at hle
end CycleBasisWitnesses

end MetricGraph
