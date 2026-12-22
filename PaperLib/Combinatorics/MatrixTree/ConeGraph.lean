module

public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Spanning Trees, Symmetric Edge Weights, and Cone-Graph Rooted Forest Decomposition

Provides the bundled spanning-tree type `SimpleGraph.SpanningTree`, symmetric `Sym2`-indexed edge
weights `SimpleGraph.sym2Weight`, `SimpleGraph.someEquivNeNone`, and the rooted spanning-forest
decomposition of spanning trees of `SimpleGraph.coneGraph G` (reused from
`PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal`).

## Main declarations

- `SpanningTree`, `spanningTreeEquivSubtype`, `Connected.nonempty_spanningTree`,
  `card_edgeFinset_spanningTree`, `someEquivNeNone`
- `sym2Weight`, `sym2Weight_def`, `sym2Weight_mk_of_symm`, `sym2Weight_nonneg`, `sym2Weight_pos`,
  `sym2Weight_map_of_symm`, `sym2Weight_map_some`
- `coneForest`, `coneForest_adj`, `coneForest_le`, `isAcyclic_coneForest`, `coneRootSet`,
  `coneRoots`, `coneRoots_nonempty`, `existsUnique_mem_coneRootSet_reachable`,
  `existsUnique_mem_coneRoots_reachable`, `coneRoot`
- `edgeSet_coneTree_eq_union`, `disjoint_image_coneForest_coneRootSet`,
  `edgeFinset_coneTree_eq_image_union`, `disjoint_image_coneForest_coneRoots`,
  `card_coneForest_edgeFinset_add_card_coneRoots`, `prod_edgeFinset_coneTree_eq`
- `extendAtRoot`, `isAcyclic_extendAtRoot`, `isTree_extendAtRoot`,
  `coneSingleRootEquivSpanningTree`
- `IsForestConnected`, `isForestConnected_iff_exists_walk_notMem_none`,
  `isForestConnected_iff_same_coneRoot`, `forestConnectedRootTrees`,
  `disjoint_forestConnectedRootTrees`, `disjoint_forestConnectedRootTrees_swap`,
  `disjiUnion_forestConnectedRootTrees`, `biUnion_forestConnectedRootTrees`,
  `forestConnectedRootTrees_eq_empty_of_not_reachable`, `nonempty_forestConnectedRootTrees_iff`,
  `nonempty_forestConnectedRootTrees_of_connected`
- `coneGraph_mono`, `isTree_coneGraph_bot`, `coneStarSpanningTree`, `topSpanningTreeFinTwo`,
  `witness_coneGraph_fin_two`
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### Bundled Spanning Trees -/

section SpanningTree
variable {V : Type*}

/-- A spanning tree of `G : SimpleGraph V`: a subgraph `toSimpleGraph ≤ G` that is a tree. -/
@[ext]
structure SpanningTree (G : SimpleGraph V) where
  /-- The underlying tree simple graph. -/
  toSimpleGraph : SimpleGraph V
  /-- Containment in the ambient graph `G`. -/
  le : toSimpleGraph ≤ G
  /-- The underlying graph is a tree. -/
  isTree : toSimpleGraph.IsTree

/-- Coercion from a bundled spanning tree to its underlying `SimpleGraph V`. -/
instance instCoeOutSpanningTree {G : SimpleGraph V} :
    CoeOut G.SpanningTree (SimpleGraph V) where coe := SpanningTree.toSimpleGraph

/-- Equivalence between `G.SpanningTree` and `{H : SimpleGraph V // H ≤ G ∧ H.IsTree}`. -/
def spanningTreeEquivSubtype (G : SimpleGraph V) :
    G.SpanningTree ≃ {H : SimpleGraph V // H ≤ G ∧ H.IsTree} where
  toFun T := ⟨T.toSimpleGraph, T.le, T.isTree⟩
  invFun H := ⟨H.val, H.property.1, H.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem spanningTreeEquivSubtype_apply {G : SimpleGraph V} (T : G.SpanningTree) :
    spanningTreeEquivSubtype G T = ⟨T.toSimpleGraph, T.le, T.isTree⟩ := rfl

@[simp] theorem spanningTreeEquivSubtype_symm_apply {G : SimpleGraph V}
    (H : {H : SimpleGraph V // H ≤ G ∧ H.IsTree}) :
    (spanningTreeEquivSubtype G).symm H = ⟨H.val, H.property.1, H.property.2⟩ := rfl

/-- The type of spanning trees of a graph on a finite vertex type is finite. -/
noncomputable instance instFintypeSpanningTree [Fintype V] (G : SimpleGraph V) :
    Fintype G.SpanningTree := by
  classical
  have : Finite (SimpleGraph V) :=
    Finite.of_injective (fun H : SimpleGraph V ↦ H.edgeSet) edgeSet_injective
  have : Finite G.SpanningTree :=
    Finite.of_equiv {H : SimpleGraph V // H ≤ G ∧ H.IsTree} (spanningTreeEquivSubtype G).symm
  exact Fintype.ofFinite G.SpanningTree

/-- Discrete measurable space (`⊤`) on `G.SpanningTree`. -/
instance instMeasurableSpaceSpanningTree (G : SimpleGraph V) :
    MeasurableSpace G.SpanningTree := ⊤

/-- Every subset of `G.SpanningTree` is measurable under the discrete sigma-algebra `⊤`. -/
instance instDiscreteMeasurableSpaceSpanningTree (G : SimpleGraph V) :
    DiscreteMeasurableSpace G.SpanningTree := ⟨fun _ ↦ trivial⟩

/-- Any spanning tree witnesses nonemptiness of the vertex type `V`. -/
theorem SpanningTree.nonempty {G : SimpleGraph V} (T : G.SpanningTree) : Nonempty V :=
  T.isTree.connected.nonempty

/-- Every connected simple graph admits at least one spanning tree. -/
theorem Connected.nonempty_spanningTree {G : SimpleGraph V} (hG : G.Connected) :
    Nonempty G.SpanningTree :=
  let ⟨T, hle, hT⟩ := hG.exists_spanning_tree; ⟨⟨T, hle, hT⟩⟩

/-- Any spanning tree on a finite vertex type `V` satisfies `|E(T)| + 1 = |V|`. -/
theorem card_edgeFinset_spanningTree [Fintype V] {G : SimpleGraph V} (T : G.SpanningTree)
    [Fintype T.toSimpleGraph.edgeSet] : T.toSimpleGraph.edgeFinset.card + 1 = Fintype.card V :=
  T.isTree.card_edgeFinset
end SpanningTree

/-! ### Symmetric Edge Weights on `Sym2` -/

section Sym2Weight
variable {V W R : Type*}

/-- Lift `w : V → V → R` to `Sym2 V` via `Quot.out`; equals `w i j` on `s(i, j)` when symmetric. -/
noncomputable def sym2Weight (w : V → V → R) (e : Sym2 V) : R := w e.out.1 e.out.2

/-- Definitional expansion of `SimpleGraph.sym2Weight`. -/
theorem sym2Weight_def (w : V → V → R) (e : Sym2 V) : sym2Weight w e = w e.out.1 e.out.2 := rfl

/-- Evaluation of `sym2Weight` on `s(i, j)` for any symmetric weight function `w`. -/
theorem sym2Weight_mk_of_symm {w : V → V → R} (hw : ∀ i j, w i j = w j i) (i j : V) :
    sym2Weight w s(i, j) = w i j := by
  have hout := Sym2.mk_fst_out_snd_out s(i, j)
  rw [Sym2.eq_iff] at hout; rw [sym2Weight_def]
  rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hw]

/-- `sym2Weight w` is nonnegative everywhere when `w` is nonnegative. -/
theorem sym2Weight_nonneg [Zero R] [LE R] {w : V → V → R} (hw : ∀ i j, 0 ≤ w i j) (e : Sym2 V) :
    0 ≤ sym2Weight w e := hw e.out.1 e.out.2

/-- `sym2Weight w` is positive everywhere when `w` is positive. -/
theorem sym2Weight_pos [Zero R] [LT R] {w : V → V → R} (hw : ∀ i j, 0 < w i j) (e : Sym2 V) :
    0 < sym2Weight w e := hw e.out.1 e.out.2

/-- Pullback of a symmetric weight `w : W → W → R` along `Sym2.map f`. -/
theorem sym2Weight_map_of_symm (f : V → W) {w : W → W → R} (hw : ∀ a b, w a b = w b a)
    (e : Sym2 V) : sym2Weight w (Sym2.map f e) = sym2Weight (fun i j ↦ w (f i) (f j)) e := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk, sym2Weight_mk_of_symm hw, sym2Weight_mk_of_symm (fun a b ↦ hw (f a) (f b))]

/-- Pullback of a symmetric weight on `Option V` along `Sym2.map Option.some`. -/
theorem sym2Weight_map_some {w : Option V → Option V → R} (hw : ∀ a b, w a b = w b a)
    (e : Sym2 V) :
    sym2Weight w (Sym2.map Option.some e) = sym2Weight (fun i j ↦ w (some i) (some j)) e :=
  sym2Weight_map_of_symm Option.some hw e
end Sym2Weight

/-! ### Option Non-Apex Equivalence -/

section OptionEquiv
/-- Canonical equivalence between `V` and `{u : Option V // u ≠ none}`. -/
def someEquivNeNone (V : Type*) : V ≃ {u : Option V // u ≠ none} where
  toFun x := ⟨some x, Option.some_ne_none x⟩
  invFun u := u.val.get (Option.isSome_iff_ne_none.mpr u.property)
  left_inv _ := rfl
  right_inv u := by rcases u with ⟨_ | x, hx⟩ <;> first | exact absurd rfl hx | rfl

@[simp] theorem someEquivNeNone_apply (V : Type*) (x : V) :
    someEquivNeNone V x = ⟨some x, Option.some_ne_none x⟩ := rfl

@[simp] theorem someEquivNeNone_symm_apply (V : Type*) (x : V)
    (hx : some x ≠ none := Option.some_ne_none x) : (someEquivNeNone V).symm ⟨some x, hx⟩ = x := rfl

@[simp] theorem some_someEquivNeNone_symm (V : Type*) (u : {u : Option V // u ≠ none}) :
    some ((someEquivNeNone V).symm u) = u.val := by
  rcases u with ⟨_ | x, hx⟩ <;> first | exact absurd rfl hx | rfl
end OptionEquiv

/-! ### Private Walk-Lifting Helpers for `Option V` -/

section WalkLift
variable {V : Type*}

private def comapSomeHom (K : SimpleGraph (Option V)) : K.comap Option.some →g K :=
  ⟨Option.some, fun h ↦ h⟩

private theorem liftWalk_exists {K : SimpleGraph (Option V)} {u v : Option V}
    (p : K.Walk u v) (hp : none ∉ p.support) :
    ∀ {a b : V}, u = some a → v = some b →
      ∃ q : (K.comap Option.some).Walk a b,
        q.support.map Option.some = p.support ∧
        q.edges.map (Sym2.map Option.some) = p.edges ∧ q.length = p.length := by
  induction p with
  | nil =>
    intro a b ha hb; have hab : a = b := Option.some.inj (ha.symm.trans hb); subst hab
    exact ⟨.nil, by simp [ha], rfl, rfl⟩
  | @cons x y z h w ih =>
    intro a b hx hz; subst hx
    cases y with
    | none =>
      exfalso; apply hp; rw [Walk.support_cons, List.mem_cons]; exact Or.inr w.start_mem_support
    | some c =>
      have hw : none ∉ w.support := fun hmem ↦ hp (by simp [hmem])
      obtain ⟨q, hsupp, hedges, hlen⟩ := ih hw rfl hz
      have hac : (K.comap Option.some).Adj a c := h
      exact ⟨.cons hac q,
        by rw [Walk.support_cons, List.map_cons, hsupp, Walk.support_cons],
        by rw [Walk.edges_cons, List.map_cons, Sym2.map_mk, hedges, Walk.edges_cons],
        by rw [Walk.length_cons, hlen, Walk.length_cons]⟩

private theorem isAcyclic_comap_some {K : SimpleGraph (Option V)} (hK : K.IsAcyclic) :
    (K.comap Option.some).IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]; intro v c hc
  exact hK (c.map (comapSomeHom K))
    { edges_nodup := by
        rw [Walk.edges_map]
        exact hc.edges_nodup.map (Sym2.map.injective (Option.some_injective V))
      ne_nil := by cases c with | nil => exact absurd rfl hc.ne_nil | cons _ _ => simp
      support_nodup := by
        rw [Walk.support_map, ← List.map_tail]
        exact hc.support_nodup.map (Option.some_injective V) }
end WalkLift

/-! ### Rooted Spanning Forest Decomposition of `(coneGraph G).SpanningTree` -/

section ConeForest
variable {V : Type*} {G : SimpleGraph V}

/-- The base spanning forest on `V` obtained by deleting the apex `none` from `T`. -/
def coneForest (T : (coneGraph G).SpanningTree) : SimpleGraph V :=
  T.toSimpleGraph.comap Option.some

/-- Definitional formula for `SimpleGraph.coneForest`. -/
theorem coneForest_def (T : (coneGraph G).SpanningTree) :
    coneForest T = T.toSimpleGraph.comap Option.some := rfl

@[simp, grind =] theorem coneForest_adj (T : (coneGraph G).SpanningTree) (i j : V) :
    (coneForest T).Adj i j ↔ T.toSimpleGraph.Adj (some i) (some j) := Iff.rfl

/-- Decidable adjacency instance for `coneForest T`. -/
instance instDecidableRelConeForestAdj (T : (coneGraph G).SpanningTree)
    [DecidableRel T.toSimpleGraph.Adj] : DecidableRel (coneForest T).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (T.toSimpleGraph.Adj (some i) (some j)))

/-- The base forest `coneForest T` is a subgraph of `G`. -/
theorem coneForest_le (T : (coneGraph G).SpanningTree) : coneForest T ≤ G :=
  fun i j h ↦ (coneGraph_adj_some_some G i j).mp (T.le h)

/-- The base forest `coneForest T` is acyclic. -/
theorem isAcyclic_coneForest (T : (coneGraph G).SpanningTree) : (coneForest T).IsAcyclic :=
  isAcyclic_comap_some T.isTree.isAcyclic

/-- The set of roots of `T`: vertices `i : V` with `some i` adjacent to `none` in `T`. -/
def coneRootSet (T : (coneGraph G).SpanningTree) : Set V :=
  {i | T.toSimpleGraph.Adj (some i) none}

/-- Definitional expansion of `SimpleGraph.coneRootSet`. -/
theorem coneRootSet_def (T : (coneGraph G).SpanningTree) :
    coneRootSet T = {i | T.toSimpleGraph.Adj (some i) none} := rfl

@[simp, grind =] theorem mem_coneRootSet (T : (coneGraph G).SpanningTree) (i : V) :
    i ∈ coneRootSet T ↔ T.toSimpleGraph.Adj (some i) none := Iff.rfl

/-- The finite set of roots of a cone-graph spanning tree `T` when `V` is finite. -/
noncomputable def coneRoots [Fintype V] (T : (coneGraph G).SpanningTree) : Finset V := by
  classical exact Finset.univ.filter fun i ↦ T.toSimpleGraph.Adj (some i) none

@[simp, grind =] theorem mem_coneRoots [Fintype V] (T : (coneGraph G).SpanningTree) (i : V) :
    i ∈ coneRoots T ↔ T.toSimpleGraph.Adj (some i) none := by classical simp [coneRoots]

@[simp] theorem coe_coneRoots [Fintype V] (T : (coneGraph G).SpanningTree) :
    (coneRoots T : Set V) = coneRootSet T := by ext i; simp

/-- Every cone-graph spanning tree on a nonempty vertex type `V` has at least one root. -/
theorem coneRootSet_nonempty [Nonempty V] (T : (coneGraph G).SpanningTree) :
    (coneRootSet T).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty V›; obtain ⟨p⟩ := T.isTree.connected none (some x)
  cases p with
  | @cons _ b _ h _ =>
    cases hb : b with
    | none => exact absurd (hb ▸ h) (T.toSimpleGraph.loopless.irrefl none)
    | some r => exact ⟨r, (hb ▸ h).symm⟩

/-- Every cone-graph spanning tree on a finite nonempty vertex type `V` has nonempty root finset. -/
theorem coneRoots_nonempty [Fintype V] [Nonempty V] (T : (coneGraph G).SpanningTree) :
    (coneRoots T).Nonempty :=
  let ⟨r, hr⟩ := coneRootSet_nonempty T; ⟨r, (mem_coneRoots T r).mpr hr⟩

private def coneForestHom (T : (coneGraph G).SpanningTree) : coneForest T →g T.toSimpleGraph :=
  ⟨Option.some, fun h ↦ h⟩

private theorem reachable_coneForest_iff_exists_walk_notMem_none
    (T : (coneGraph G).SpanningTree) (x y : V) :
    (coneForest T).Reachable x y ↔
      ∃ p : T.toSimpleGraph.Walk (some x) (some y), none ∉ p.support := by
  constructor
  · rintro ⟨w⟩; exact ⟨w.map (coneForestHom T), by simp [Walk.support_map, coneForestHom]⟩
  · rintro ⟨p, hp⟩; obtain ⟨q, -, -, -⟩ := liftWalk_exists p hp rfl rfl; exact ⟨q⟩

/-- **Unique root property** (`Set` form, arbitrary `V`): every vertex `x : V` is reachable in
`coneForest T` from a unique root `r ∈ coneRootSet T`. -/
theorem existsUnique_mem_coneRootSet_reachable (T : (coneGraph G).SpanningTree) (x : V) :
    ∃! r, r ∈ coneRootSet T ∧ (coneForest T).Reachable x r := by
  classical
  obtain ⟨p, hp⟩ := (T.isTree.existsUnique_path none (some x)).exists
  cases p with
  | @cons _ b _ h q =>
    cases b with
    | none => exact absurd h (T.toSimpleGraph.loopless.irrefl none)
    | some r =>
      have hq_none : none ∉ q.support := by
        have hnd := hp.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have hreach : (coneForest T).Reachable x r :=
        ((reachable_coneForest_iff_exists_walk_notMem_none T r x).mpr ⟨q, hq_none⟩).symm
      refine ⟨r, ⟨h.symm, hreach⟩, fun r' ⟨hr', hreach'⟩ ↦ ?_⟩
      obtain ⟨w, hw_none⟩ :=
        (reachable_coneForest_iff_exists_walk_notMem_none T r' r).mp (hreach'.symm.trans hreach)
      have hs_none : none ∉ w.bypass.support :=
        fun hm ↦ hw_none (w.support_bypass_subset_support hm)
      have hp1 : (Walk.cons hr'.symm w.bypass).IsPath := w.bypass_isPath.cons hs_none
      have hp2 : (Walk.cons h Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp)
      simpa using congrArg Walk.snd ((T.isTree.existsUnique_path none (some r)).unique hp1 hp2)

/-- **Unique root property** (`Finset` form, finite `V`): every vertex `x : V` is reachable in
`coneForest T` from a unique root `r ∈ coneRoots T`. -/
theorem existsUnique_mem_coneRoots_reachable [Fintype V] (T : (coneGraph G).SpanningTree) (x : V) :
    ∃! r, r ∈ coneRoots T ∧ (coneForest T).Reachable x r := by
  simpa only [mem_coneRoots, mem_coneRootSet] using existsUnique_mem_coneRootSet_reachable T x

/-- The unique root in `coneRootSet T` lying in the `coneForest T`-component of `x`. -/
noncomputable def coneRoot (T : (coneGraph G).SpanningTree) (x : V) : V :=
  (existsUnique_mem_coneRootSet_reachable T x).choose

/-- `coneRoot T x` lies in `coneRootSet T`. -/
theorem coneRoot_mem_coneRootSet (T : (coneGraph G).SpanningTree) (x : V) :
    coneRoot T x ∈ coneRootSet T := (existsUnique_mem_coneRootSet_reachable T x).choose_spec.1.1

/-- `coneRoot T x` lies in `coneRoots T`. -/
theorem coneRoot_mem_coneRoots [Fintype V] (T : (coneGraph G).SpanningTree) (x : V) :
    coneRoot T x ∈ coneRoots T := (mem_coneRoots T _).mpr (coneRoot_mem_coneRootSet T x)

/-- `x` is reachable from `coneRoot T x` in `coneForest T`. -/
theorem reachable_coneRoot (T : (coneGraph G).SpanningTree) (x : V) :
    (coneForest T).Reachable x (coneRoot T x) :=
  (existsUnique_mem_coneRootSet_reachable T x).choose_spec.1.2

/-- Characterization of `coneRoot T x = r`. -/
theorem coneRoot_eq_iff (T : (coneGraph G).SpanningTree) {x r : V} :
    coneRoot T x = r ↔ r ∈ coneRootSet T ∧ (coneForest T).Reachable x r :=
  ⟨fun h ↦ h ▸ ⟨coneRoot_mem_coneRootSet T x, reachable_coneRoot T x⟩,
    fun hr ↦ ((existsUnique_mem_coneRootSet_reachable T x).choose_spec.2 r hr).symm⟩

/-- Every root is its own `coneRoot`. -/
theorem coneRoot_eq_self_of_mem {T : (coneGraph G).SpanningTree} {r : V}
    (hr : r ∈ coneRootSet T) : coneRoot T r = r := (coneRoot_eq_iff T).mpr ⟨hr, Reachable.rfl⟩

/-! ### Edge Partition, Cardinality Identity, and Weight Factorization -/

private def someEdgeEmbedding (V : Type*) : Sym2 V ↪ Sym2 (Option V) :=
  ⟨Sym2.map Option.some, Sym2.map.injective (Option.some_injective V)⟩

private def apexEdgeEmbedding (V : Type*) : V ↪ Sym2 (Option V) where
  toFun i := s(some i, none)
  inj' i j h := by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Option.some.inj h1
    · cases h1

private theorem map_some_ne_apex (e : Sym2 V) (i : V) :
    Sym2.map Option.some e ≠ s(some i, (none : Option V)) := by
  induction e using Sym2.ind with
  | _ a b =>
    intro h; simp only [Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

/-- Base forest edges and apex edges are disjoint in `Set (Sym2 (Option V))`. -/
theorem disjoint_image_coneForest_coneRootSet (T : (coneGraph G).SpanningTree) :
    Disjoint (Sym2.map Option.some '' (coneForest T).edgeSet)
      ((fun i : V ↦ s(some i, (none : Option V))) '' coneRootSet T) := by
  rw [Set.disjoint_left]; rintro _ ⟨e, _, rfl⟩ ⟨i, _, heq⟩; exact map_some_ne_apex e i heq.symm

/-- Set-level partition of `T.toSimpleGraph.edgeSet` into base forest edges and apex edges. -/
theorem edgeSet_coneTree_eq_union (T : (coneGraph G).SpanningTree) :
    T.toSimpleGraph.edgeSet =
      Sym2.map Option.some '' (coneForest T).edgeSet ∪
      (fun i : V ↦ s(some i, (none : Option V))) '' coneRootSet T := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro h; cases u <;> cases v
      · exact absurd h (T.toSimpleGraph.loopless.irrefl none)
      · exact Or.inr ⟨_, h.symm, Sym2.eq_swap⟩
      · exact Or.inr ⟨_, h, rfl⟩
      · exact Or.inl ⟨s(_, _), h, rfl⟩
    · rintro (⟨e', he', heq⟩ | ⟨i, hi, heq⟩)
      · induction e' using Sym2.ind with
        | _ a b => rw [Sym2.map_mk] at heq; rw [← heq]; exact he'
      · rw [← heq]; exact hi

private theorem disjoint_map_coneForest_coneRoots [Fintype V] (T : (coneGraph G).SpanningTree)
    [Fintype (coneForest T).edgeSet] :
    Disjoint ((coneForest T).edgeFinset.map (someEdgeEmbedding V))
      ((coneRoots T).map (apexEdgeEmbedding V)) := by
  rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_map] at h1 h2
  rcases h1 with ⟨e', _, rfl⟩; rcases h2 with ⟨i, _, heq⟩; exact map_some_ne_apex e' i heq.symm

private theorem edgeFinset_coneTree_eq_disjUnion [Fintype V] (T : (coneGraph G).SpanningTree)
    [Fintype T.toSimpleGraph.edgeSet] [Fintype (coneForest T).edgeSet] :
    T.toSimpleGraph.edgeFinset =
      ((coneForest T).edgeFinset.map (someEdgeEmbedding V)).disjUnion
        ((coneRoots T).map (apexEdgeEmbedding V)) (disjoint_map_coneForest_coneRoots T) := by
  rw [← Finset.coe_inj]
  simp only [coe_edgeFinset, Finset.coe_disjUnion, Finset.coe_map, coe_coneRoots]
  exact edgeSet_coneTree_eq_union T

/-- Disjointness of `Finset.image` base edges and apex edges. -/
theorem disjoint_image_coneForest_coneRoots [Fintype V] [DecidableEq V]
    (T : (coneGraph G).SpanningTree) [Fintype (coneForest T).edgeSet] :
    Disjoint ((coneForest T).edgeFinset.image (Sym2.map Option.some))
      ((coneRoots T).image (fun i : V ↦ s(some i, (none : Option V)))) := by
  have h := disjoint_map_coneForest_coneRoots T
  rwa [Finset.map_eq_image, Finset.map_eq_image] at h

/-- `Finset.image` union decomposition of `T.toSimpleGraph.edgeFinset`. -/
theorem edgeFinset_coneTree_eq_image_union [Fintype V] [DecidableEq V]
    (T : (coneGraph G).SpanningTree)
    [Fintype T.toSimpleGraph.edgeSet] [Fintype (coneForest T).edgeSet] :
    T.toSimpleGraph.edgeFinset =
      (coneForest T).edgeFinset.image (Sym2.map Option.some) ∪
      (coneRoots T).image (fun i : V ↦ s(some i, (none : Option V))) := by
  rw [edgeFinset_coneTree_eq_disjUnion T, Finset.disjUnion_eq_union, Finset.map_eq_image,
    Finset.map_eq_image]; rfl

/-- **Cardinality identity**: for any spanning tree `T` of `coneGraph G` on finite `V`, the
number of forest edges plus the number of roots equals `|V|`. -/
theorem card_coneForest_edgeFinset_add_card_coneRoots [Fintype V]
    (T : (coneGraph G).SpanningTree) [Fintype (coneForest T).edgeSet] :
    (coneForest T).edgeFinset.card + (coneRoots T).card = Fintype.card V := by
  classical
  have htree := T.isTree.card_edgeFinset
  have hsplit : T.toSimpleGraph.edgeFinset.card =
      (coneForest T).edgeFinset.card + (coneRoots T).card := by
    rw [edgeFinset_coneTree_eq_disjUnion T, Finset.card_disjUnion, Finset.card_map, Finset.card_map]
  rw [Fintype.card_option] at htree; omega

/-- **Multiplicative weight factorization**: for any commutative monoid `R` and symmetric weight
`w : Option V → Option V → R`, the product of `sym2Weight w` over `T.toSimpleGraph.edgeFinset`
factors into the product over `coneForest T` times the product over `coneRoots T`. -/
theorem prod_edgeFinset_coneTree_eq [Fintype V] (T : (coneGraph G).SpanningTree)
    [Fintype T.toSimpleGraph.edgeSet] [Fintype (coneForest T).edgeSet]
    {R : Type*} [CommMonoid R] {w : Option V → Option V → R} (hw : ∀ a b, w a b = w b a) :
    ∏ e ∈ T.toSimpleGraph.edgeFinset, sym2Weight w e =
      (∏ e ∈ (coneForest T).edgeFinset, sym2Weight (fun i j ↦ w (some i) (some j)) e) *
      (∏ i ∈ coneRoots T, w (some i) none) := by
  rw [edgeFinset_coneTree_eq_disjUnion T, Finset.prod_disjUnion, Finset.prod_map, Finset.prod_map]
  congr 1
  · exact Finset.prod_congr rfl fun e _ ↦ sym2Weight_map_some hw e
  · exact Finset.prod_congr rfl fun i _ ↦ sym2Weight_mk_of_symm hw (some i) none

/-! ### Single-Root Extension and Equivalence with `G.SpanningTree` -/

/-- Adjoin a single apex edge `s(some x, none)` to `F : SimpleGraph V`. -/
def extendAtRoot (x : V) (F : SimpleGraph V) : SimpleGraph (Option V) where
  Adj u v := match u, v with
    | none, none => False | none, some y => y = x | some y, none => y = x
    | some a, some b => F.Adj a b
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u ↦ by cases u with | none => exact id | some a => exact F.loopless.irrefl a⟩

/-- Definitional expansion of `SimpleGraph.extendAtRoot`. -/
theorem extendAtRoot_def (x : V) (F : SimpleGraph V) (u v : Option V) :
    (extendAtRoot x F).Adj u v = match u, v with
      | none, none => False | none, some y => y = x | some y, none => y = x
      | some a, some b => F.Adj a b := rfl

theorem extendAtRoot_adj_none_none (x : V) (F : SimpleGraph V) :
    ¬(extendAtRoot x F).Adj none none := id

@[simp, grind =] theorem extendAtRoot_adj_none_some (x : V) (F : SimpleGraph V) (y : V) :
    (extendAtRoot x F).Adj none (some y) ↔ y = x := Iff.rfl

@[simp, grind =] theorem extendAtRoot_adj_some_none (x : V) (F : SimpleGraph V) (y : V) :
    (extendAtRoot x F).Adj (some y) none ↔ y = x := Iff.rfl

@[simp, grind =] theorem extendAtRoot_adj_some_some (x : V) (F : SimpleGraph V) (a b : V) :
    (extendAtRoot x F).Adj (some a) (some b) ↔ F.Adj a b := Iff.rfl

/-- If `F ≤ G`, then `extendAtRoot x F ≤ coneGraph G`. -/
theorem extendAtRoot_le_coneGraph {F : SimpleGraph V} (hFG : F ≤ G) (x : V) :
    extendAtRoot x F ≤ coneGraph G := by
  intro u v h; cases u <;> cases v <;> first | exact h | exact trivial | exact hFG h

/-- If `F` is acyclic, attaching the single pendant vertex `none` at `some x` stays acyclic. -/
theorem isAcyclic_extendAtRoot (x : V) {F : SimpleGraph V} (hF : F.IsAcyclic) :
    (extendAtRoot x F).IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]; intro u c hc
  by_cases hmem : none ∈ c.support
  · let c' := c.rotate none hmem
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hmem).mpr hc
    have huniq : ∀ w : Option V, (extendAtRoot x F).Adj none w → w = some x := by
      rintro (_ | y) hadj
      · exact absurd hadj (extendAtRoot_adj_none_none x F)
      · exact congrArg some ((extendAtRoot_adj_none_some x F y).mp hadj)
    exact hc'.snd_ne_penultimate <|
      (huniq _ (c'.adj_snd hc'.not_nil)).trans (huniq _ (c'.adj_penultimate hc'.not_nil).symm).symm
  · cases u with
    | none => exact hmem c.start_mem_support
    | some a =>
      obtain ⟨q, hsupp, hedges, hlen⟩ := liftWalk_exists c hmem rfl rfl
      exact hF q
        { edges_nodup := List.Nodup.of_map (Sym2.map Option.some) (hedges.symm ▸ hc.edges_nodup)
          ne_nil := fun hnil ↦ by
            cases c with
            | nil => exact hc.ne_nil rfl
            | cons _ _ => subst hnil; exact Nat.zero_ne_add_one _ hlen
          support_nodup := List.Nodup.of_map Option.some
            ((by rw [List.map_tail, hsupp] : q.support.tail.map Option.some = c.support.tail).symm
              ▸ hc.support_nodup) }

/-- If `F` is a tree, then `extendAtRoot x F` is a tree on `Option V`. -/
theorem isTree_extendAtRoot (x : V) {F : SimpleGraph V} (hF : F.IsTree) :
    (extendAtRoot x F).IsTree := by
  refine ⟨?_, isAcyclic_extendAtRoot x hF.isAcyclic⟩
  have : Nonempty (Option V) := ⟨none⟩; refine ⟨fun u v ↦ ?_⟩
  have hto : ∀ w : Option V, (extendAtRoot x F).Reachable (some x) w := fun w ↦ by
    cases w with
    | none => exact Adj.reachable rfl
    | some y => obtain ⟨p⟩ := hF.connected x y; exact ⟨p.map (comapSomeHom (extendAtRoot x F))⟩
  exact (hto u).symm.trans (hto v)

/-- **Single-root equivalence**: spanning trees of `coneGraph G` with single root `{x}` are in
explicit bijection with spanning trees of `G`. -/
def coneSingleRootEquivSpanningTree (G : SimpleGraph V) (x : V) :
    {T : (coneGraph G).SpanningTree // coneRootSet T = {x}} ≃ G.SpanningTree where
  toFun T :=
    { toSimpleGraph := coneForest T.val, le := coneForest_le T.val
      isTree := by
        refine ⟨?_, isAcyclic_coneForest T.val⟩
        have : Nonempty V := ⟨x⟩; refine ⟨fun u v ↦ ?_⟩
        have hEq : ∀ w : V, coneRoot T.val w = x := fun w ↦ by
          have hm := coneRoot_mem_coneRootSet T.val w; rwa [T.property, Set.mem_singleton_iff] at hm
        exact (hEq u ▸ reachable_coneRoot T.val u).trans (hEq v ▸ reachable_coneRoot T.val v).symm }
  invFun F :=
    ⟨{ toSimpleGraph := extendAtRoot x F.toSimpleGraph, le := extendAtRoot_le_coneGraph F.le x
       isTree := isTree_extendAtRoot x F.isTree }, by ext i; simp [coneRootSet_def]⟩
  left_inv T := by
    apply Subtype.ext; ext u v; cases u <;> cases v
    · simp
    · rename_i y; change (y = x) ↔ T.val.toSimpleGraph.Adj none (some y)
      rw [T.val.toSimpleGraph.adj_comm, ← mem_coneRootSet, T.property, Set.mem_singleton_iff]
    · rename_i y; change (y = x) ↔ T.val.toSimpleGraph.Adj (some y) none
      rw [← mem_coneRootSet, T.property, Set.mem_singleton_iff]
    · rfl
  right_inv _ := by ext a b; rfl

@[simp] theorem coneSingleRootEquivSpanningTree_apply (G : SimpleGraph V) (x : V)
    (T : {T : (coneGraph G).SpanningTree // coneRootSet T = {x}}) :
    (coneSingleRootEquivSpanningTree G x T).toSimpleGraph = coneForest T.val := rfl

@[simp] theorem coneSingleRootEquivSpanningTree_symm_apply (G : SimpleGraph V) (x : V)
    (F : G.SpanningTree) :
    ((coneSingleRootEquivSpanningTree G x).symm F).val.toSimpleGraph =
      extendAtRoot x F.toSimpleGraph := rfl

/-! ### Forest-Connected Root Trees -/

/-- Two vertices `x, y : V` are *forest-connected* in `T` if they lie in the same component of
`coneForest T`. -/
def IsForestConnected (T : (coneGraph G).SpanningTree) (x y : V) : Prop :=
  (coneForest T).Reachable x y

/-- Definitional expansion of `SimpleGraph.IsForestConnected`. -/
theorem isForestConnected_def (T : (coneGraph G).SpanningTree) (x y : V) :
    IsForestConnected T x y = (coneForest T).Reachable x y := rfl

@[simp, grind =] theorem isForestConnected_iff (T : (coneGraph G).SpanningTree) (x y : V) :
    IsForestConnected T x y ↔ (coneForest T).Reachable x y := Iff.rfl

theorem IsForestConnected.refl (T : (coneGraph G).SpanningTree) (x : V) :
    IsForestConnected T x x := Reachable.rfl

theorem IsForestConnected.symm {T : (coneGraph G).SpanningTree} {x y : V}
    (h : IsForestConnected T x y) : IsForestConnected T y x := Reachable.symm h

theorem IsForestConnected.trans {T : (coneGraph G).SpanningTree} {x y z : V}
    (h1 : IsForestConnected T x y) (h2 : IsForestConnected T y z) :
    IsForestConnected T x z := Reachable.trans h1 h2

/-- `x` and `y` are forest-connected in `T` iff there is a walk in `T` from `some x` to `some y`
avoiding the apex `none`. -/
theorem isForestConnected_iff_exists_walk_notMem_none (T : (coneGraph G).SpanningTree) (x y : V) :
    IsForestConnected T x y ↔
      ∃ p : T.toSimpleGraph.Walk (some x) (some y), none ∉ p.support :=
  reachable_coneForest_iff_exists_walk_notMem_none T x y

/-- `x` and `y` are forest-connected in `T` iff they share the same unique root. -/
theorem isForestConnected_iff_same_coneRoot (T : (coneGraph G).SpanningTree) (x y : V) :
    IsForestConnected T x y ↔ coneRoot T x = coneRoot T y :=
  ⟨fun h ↦ (coneRoot_eq_iff T).mpr ⟨coneRoot_mem_coneRootSet T y, h.trans (reachable_coneRoot T y)⟩,
    fun h ↦ (reachable_coneRoot T x).trans (h ▸ (reachable_coneRoot T y).symm)⟩

/-- The finset of spanning trees `T : (coneGraph G).SpanningTree` in which `y` is the unique root
of `x`'s component in `coneForest T` (equivalently `coneRoot T x = y`). -/
noncomputable def forestConnectedRootTrees [Fintype V] (G : SimpleGraph V) (x y : V) :
    Finset (coneGraph G).SpanningTree := by
  classical exact Finset.univ.filter fun T ↦ y ∈ coneRoots T ∧ IsForestConnected T x y

/-- Membership in `forestConnectedRootTrees G x y` via root containment and forest connectivity. -/
theorem mem_forestConnectedRootTrees [Fintype V] (G : SimpleGraph V) (x y : V)
    (T : (coneGraph G).SpanningTree) :
    T ∈ forestConnectedRootTrees G x y ↔ y ∈ coneRoots T ∧ IsForestConnected T x y := by
  classical simp [forestConnectedRootTrees]

/-- Membership in `forestConnectedRootTrees G x y` is equivalent to `coneRoot T x = y`. -/
@[simp, grind =]
theorem mem_forestConnectedRootTrees_iff_coneRoot_eq [Fintype V] (G : SimpleGraph V) (x y : V)
    (T : (coneGraph G).SpanningTree) : T ∈ forestConnectedRootTrees G x y ↔ coneRoot T x = y := by
  rw [mem_forestConnectedRootTrees, mem_coneRoots, isForestConnected_iff, coneRoot_eq_iff,
    mem_coneRootSet]

/-- Distinct roots `x ≠ y` yield disjoint sets of spanning trees rooted for a fixed vertex `u`. -/
theorem disjoint_forestConnectedRootTrees [Fintype V] (G : SimpleGraph V) (u : V)
    {x y : V} (hxy : x ≠ y) :
    Disjoint (forestConnectedRootTrees G u x) (forestConnectedRootTrees G u y) := by
  rw [Finset.disjoint_left]; intro T hx hy
  rw [mem_forestConnectedRootTrees_iff_coneRoot_eq] at hx hy; exact hxy (hx.symm.trans hy)

/-- Swapping `x` and `y` yields disjoint sets of spanning trees whenever `x ≠ y`. -/
theorem disjoint_forestConnectedRootTrees_swap [Fintype V] (G : SimpleGraph V)
    {x y : V} (hxy : x ≠ y) :
    Disjoint (forestConnectedRootTrees G x y) (forestConnectedRootTrees G y x) := by
  rw [Finset.disjoint_left]; intro T h1 h2; rw [mem_forestConnectedRootTrees] at h1
  have hr : coneRoot T y = y := coneRoot_eq_self_of_mem ((mem_coneRoots T y).mp h1.1)
  have hr' : coneRoot T y = x := (mem_forestConnectedRootTrees_iff_coneRoot_eq G y x T).mp h2
  exact hxy (hr'.symm.trans hr)

/-- As `r` varies over `V`, `forestConnectedRootTrees G x r` forms a disjoint union partitioning
`(coneGraph G).SpanningTree` (no `DecidableEq` required). -/
theorem disjiUnion_forestConnectedRootTrees [Fintype V] (G : SimpleGraph V) (x : V) :
    Finset.univ.disjiUnion (forestConnectedRootTrees G x)
      (fun _ _ _ _ hne ↦ disjoint_forestConnectedRootTrees G x hne) =
      (Finset.univ : Finset (coneGraph G).SpanningTree) := by
  rw [Finset.ext_iff]; intro T; simp only [Finset.mem_univ, iff_true]
  exact Finset.mem_disjiUnion.mpr ⟨coneRoot T x, Finset.mem_univ _,
    (mem_forestConnectedRootTrees_iff_coneRoot_eq G x _ T).mpr rfl⟩

/-- `Finset.biUnion` form of `disjiUnion_forestConnectedRootTrees`. -/
theorem biUnion_forestConnectedRootTrees [Fintype V] (G : SimpleGraph V)
    [DecidableEq (coneGraph G).SpanningTree] (x : V) :
    Finset.univ.biUnion (forestConnectedRootTrees G x) =
      (Finset.univ : Finset (coneGraph G).SpanningTree) := by
  rw [Finset.ext_iff]; intro T; simp

/-- `forestConnectedRootTrees G x y` is empty whenever `x` and `y` are not reachable in `G`. -/
theorem forestConnectedRootTrees_eq_empty_of_not_reachable [Fintype V] (G : SimpleGraph V)
    {x y : V} (h : ¬G.Reachable x y) : forestConnectedRootTrees G x y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro T hT
  exact h (((mem_forestConnectedRootTrees G x y T).mp hT).2.mono (coneForest_le T))

/-- `forestConnectedRootTrees G x y` is nonempty iff `x` and `y` are reachable in `G`. -/
theorem nonempty_forestConnectedRootTrees_iff [Fintype V] (G : SimpleGraph V) (x y : V) :
    (forestConnectedRootTrees G x y).Nonempty ↔ G.Reachable x y := by
  constructor
  · rintro ⟨T, hT⟩; exact ((mem_forestConnectedRootTrees G x y T).mp hT).2.mono (coneForest_le T)
  · intro hxy
    obtain ⟨F, hFG, hF_acyc, hF_reach⟩ := G.exists_isAcyclic_reachable_eq_le
    obtain ⟨T, hHT, hTle, hT_tree⟩ :=
      (connected_coneGraph G).exists_isTree_le_of_le_of_isAcyclic
        (extendAtRoot_le_coneGraph hFG y) (isAcyclic_extendAtRoot y hF_acyc)
    let T' : (coneGraph G).SpanningTree := ⟨T, hTle, hT_tree⟩
    refine ⟨T', (mem_forestConnectedRootTrees G x y T').mpr ⟨?_, ?_⟩⟩
    · exact (mem_coneRoots T' y).mpr (hHT ((extendAtRoot_adj_some_none y F y).mpr rfl))
    · have hFT : F ≤ coneForest T' := fun a b hab ↦
        hHT ((extendAtRoot_adj_some_some y F a b).mpr hab)
      exact ((congrFun (congrFun hF_reach x) y).mpr hxy).mono hFT

/-- When `G` is connected, `forestConnectedRootTrees G x y` is nonempty for every `x, y : V`. -/
theorem nonempty_forestConnectedRootTrees_of_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (x y : V) : (forestConnectedRootTrees G x y).Nonempty :=
  (nonempty_forestConnectedRootTrees_iff G x y).mpr (hG x y)
end ConeForest

/-! ### Apex Star Spanning Tree and Concrete `Fin 2` Witnesses -/

section Witnesses

/-- `coneGraph` is monotone with respect to the subgraph order on `SimpleGraph V`. -/
theorem coneGraph_mono {V : Type*} {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) :
    coneGraph H₁ ≤ coneGraph H₂ := by
  intro u v huv
  cases u <;> cases v <;> first
    | exact huv
    | exact (coneGraph_adj_some_some H₂ _ _).mpr (h ((coneGraph_adj_some_some H₁ _ _).mp huv))

/-- The apex star `coneGraph (⊥ : SimpleGraph V)` is a tree on `Option V` for every type `V`. -/
theorem isTree_coneGraph_bot (V : Type*) : (coneGraph (⊥ : SimpleGraph V)).IsTree := by
  classical
  refine ⟨connected_coneGraph ⊥, isAcyclic_iff_forall_not_isCycle.mpr fun u c hc ↦ ?_⟩
  have hsome : ∀ (x : V) (w : (coneGraph (⊥ : SimpleGraph V)).Walk (some x) (some x)),
      ¬w.IsCycle := fun x w hw ↦ by
    have huniq : ∀ y : Option V, (coneGraph (⊥ : SimpleGraph V)).Adj (some x) y → y = none := by
      rintro (_ | z) hadj
      · rfl
      · exact False.elim ((coneGraph_adj_some_some ⊥ x z).mp hadj)
    exact hw.snd_ne_penultimate <|
      (huniq _ (w.adj_snd hw.not_nil)).trans (huniq _ (w.adj_penultimate hw.not_nil).symm).symm
  cases u with
  | some x => exact hsome x c hc
  | none =>
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ h w =>
      cases b with
      | none => exact absurd h (coneGraph_adj_none_none ⊥)
      | some x =>
        have hmem : some x ∈ (Walk.cons h w).support := by simp [Walk.support_cons]
        exact hsome x ((Walk.cons h w).rotate (some x) hmem) ((Walk.isCycle_rotate hmem).mpr hc)

/-- Every `coneGraph G` admits `coneGraph ⊥` as a spanning tree (`coneForest = ⊥`). -/
def coneStarSpanningTree {V : Type*} (G : SimpleGraph V) : (coneGraph G).SpanningTree where
  toSimpleGraph := coneGraph ⊥; le := coneGraph_mono bot_le; isTree := isTree_coneGraph_bot V

@[simp] theorem coneForest_coneStarSpanningTree {V : Type*} (G : SimpleGraph V) :
    coneForest (coneStarSpanningTree G) = ⊥ := by ext a b; simp [coneStarSpanningTree]

@[simp] theorem coneRootSet_coneStarSpanningTree {V : Type*} (G : SimpleGraph V) :
    coneRootSet (coneStarSpanningTree G) = Set.univ := by ext a; simp [coneStarSpanningTree]

@[simp] theorem coneRoots_coneStarSpanningTree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    coneRoots (coneStarSpanningTree G) = Finset.univ := by ext a; simp [coneStarSpanningTree]

/-- The complete graph `⊤` on `Fin 2` is a tree (a single edge `s(0, 1)`). -/
theorem isTree_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine ⟨connected_top, isAcyclic_iff_forall_not_isCycle.mpr fun _ c hc ↦ ?_⟩
  have hle : c.support.tail.length ≤ Fintype.card (Fin 2) := hc.support_nodup.length_le_card
  have h3 := hc.three_le_length
  have hlen : c.support.tail.length = c.length := by simp [Walk.length_support]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  omega

/-- The unique spanning tree of `(⊤ : SimpleGraph (Fin 2))`. -/
def topSpanningTreeFinTwo : (⊤ : SimpleGraph (Fin 2)).SpanningTree :=
  ⟨⊤, le_rfl, isTree_top_fin_two⟩

/-- Concrete non-vacuity and non-tautology witnesses on `[Nontrivial] Fin 2`:
`⊤` admits a spanning tree while `⊥` does not; `coneGraph ⊤` admits both a single-root tree `T₁`
(forest-connected on `0, 1`, in `forestConnectedRootTrees ⊤ 1 0` and not in `0 1`) and a two-root
star `T₂` (not forest-connected); `coneGraph ⊥` admits a two-root star `T₃` (not forest-connected)
and `forestConnectedRootTrees ⊥ 0 1 = ∅`. -/
theorem witness_coneGraph_fin_two :
    Nonempty (⊤ : SimpleGraph (Fin 2)).SpanningTree ∧
    IsEmpty (⊥ : SimpleGraph (Fin 2)).SpanningTree ∧
    (∃ T₁ : (coneGraph (⊤ : SimpleGraph (Fin 2))).SpanningTree,
      coneRoots T₁ = {0} ∧ IsForestConnected T₁ 0 1 ∧
      T₁ ∈ forestConnectedRootTrees (⊤ : SimpleGraph (Fin 2)) 1 0 ∧
      T₁ ∉ forestConnectedRootTrees (⊤ : SimpleGraph (Fin 2)) 0 1) ∧
    (∃ T₂ : (coneGraph (⊤ : SimpleGraph (Fin 2))).SpanningTree,
      coneRoots T₂ = Finset.univ ∧ (coneRoots T₂).card = 2 ∧ ¬IsForestConnected T₂ 0 1) ∧
    (∃ T₃ : (coneGraph (⊥ : SimpleGraph (Fin 2))).SpanningTree,
      coneRoots T₃ = Finset.univ ∧ ¬IsForestConnected T₃ 0 1) ∧
    forestConnectedRootTrees (⊥ : SimpleGraph (Fin 2)) 0 1 = ∅ := by
  refine ⟨⟨topSpanningTreeFinTwo⟩, ⟨fun T ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h01 : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := (T.isTree.connected 0 1).mono T.le
    rw [reachable_bot] at h01; exact absurd h01 (by decide)
  · let T₁ := ((coneSingleRootEquivSpanningTree (⊤ : SimpleGraph (Fin 2)) 0).symm
      topSpanningTreeFinTwo).val
    have hroot : coneRootSet T₁ = {0} :=
      ((coneSingleRootEquivSpanningTree (⊤ : SimpleGraph
          (Fin 2)) 0).symm topSpanningTreeFinTwo).property
    have hroots : coneRoots T₁ = {0} := by
      ext i; rw [mem_coneRoots, ← mem_coneRootSet, hroot]; simp
    have hconn : IsForestConnected T₁ 0 1 :=
      Adj.reachable (by change (⊤ : SimpleGraph (Fin 2)).Adj 0 1; decide)
    refine ⟨T₁, hroots, hconn, ?_, ?_⟩
    · rw [mem_forestConnectedRootTrees]; exact ⟨by simp [hroots], hconn.symm⟩
    · rw [mem_forestConnectedRootTrees]; intro h
      exact absurd (Finset.mem_singleton.mp (hroots ▸ h.1)) (by decide)
  · refine ⟨coneStarSpanningTree ⊤, coneRoots_coneStarSpanningTree ⊤, by simp, ?_⟩
    rw [isForestConnected_iff, coneForest_coneStarSpanningTree, reachable_bot]; decide
  · refine ⟨coneStarSpanningTree ⊥, coneRoots_coneStarSpanningTree ⊥, ?_⟩
    rw [isForestConnected_iff, coneForest_coneStarSpanningTree, reachable_bot]; decide
  · refine forestConnectedRootTrees_eq_empty_of_not_reachable ⊥ ?_; rw [reachable_bot]; decide
end Witnesses

end SimpleGraph
