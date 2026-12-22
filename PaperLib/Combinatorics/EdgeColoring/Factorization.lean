module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Graph Factors, 1-Factorizations, and Line-Graph Colorings

This module develops $k$-factors, $1$-factors (perfect matchings as fixed-point-free involutions),
$k$-factorizations and $1$-factorizability of simple graphs (`SimpleGraph V`), bridges to
`SimpleGraph.Subgraph.IsPerfectMatching`, `TauCeti.PerfectMatching`, and proper vertex colorings
of the line graph (`SimpleGraph.lineGraph`), and the classical round-robin $1$-factorization of
complete graphs of even order.

## Main declarations

- `SimpleGraph.IsKFactor`: `H ≤ G` with every vertex having neighbor-set `encard` equal to `k`.
- `SimpleGraph.IsOneFactor`: fixed-point-free graph-adjacent involution `μ : V → V`, with canonical
  bridges `SimpleGraph.IsOneFactor.toSimpleGraph`, `SimpleGraph.IsOneFactor.toPerm`,
  `SimpleGraph.IsOneFactor.toTauCetiPerfectMatching`, `SimpleGraph.IsOneFactor.toSubgraph`,
  `SimpleGraph.isKFactor_one_iff_exists_isOneFactor`,
  `SimpleGraph.exists_isOneFactor_iff_exists_isPerfectMatching`,
  `SimpleGraph.even_card_of_isOneFactor`, `SimpleGraph.even_card_of_isKFactor_one`, and
  `SimpleGraph.IsOneFactor.congr`.
- `SimpleGraph.IsKFactorization`, `SimpleGraph.IsKFactorable`, `SimpleGraph.IsOneFactorable`:
  edge-disjoint factor decompositions covering `G`, degree and regularity consequences
  (`SimpleGraph.IsKFactorization.degree_eq`, `SimpleGraph.IsKFactorization.isRegularOfDegree`),
  even-order parity (`SimpleGraph.IsKFactorable.even_card_of_pos`,
  `SimpleGraph.IsOneFactorable.even_card_of_ne_bot`), and line-graph coloring bridges
  (`SimpleGraph.IsKFactorization.lineGraphColoring`,
  `SimpleGraph.IsKFactorable.colorable_lineGraph`).
- `SimpleGraph.roundRobinPartner`, `SimpleGraph.roundRobinFactor`,
  `SimpleGraph.isKFactorization_top_option_zmod`,
  `SimpleGraph.exists_isKFactorization_top_of_even_card`,
  `SimpleGraph.isOneFactorable_top_iff_even_card`: round-robin $1$-factorization of complete
  graphs of even order.
- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 2`, `Fin 3`, `Fin 4`,
  `pathGraph 3`, and `pathGraph 4` (plus the empty-factorization corner case at `Fin 1`).

## References

* Zhiwei Guo, Haixing Zhao, Hong-Jian Lai, Yaping Mao, *On the regular k-independence number of
  graphs*, arXiv:1505.04867 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section KFactor

variable {V W : Type*}

/-- A spanning subgraph `H : SimpleGraph V` is a **`k`-factor** of `G : SimpleGraph V` if `H ≤ G`
and every vertex `v : V` has exactly `k` neighbors in `H` (measured by `Set.encard`). -/
def IsKFactor (G H : SimpleGraph V) (k : ℕ) : Prop :=
  H ≤ G ∧ ∀ v : V, (H.neighborSet v).encard = k

/-- Definitional expansion of `SimpleGraph.IsKFactor`. -/
theorem isKFactor_def (G H : SimpleGraph V) (k : ℕ) :
    G.IsKFactor H k = (H ≤ G ∧ ∀ v : V, (H.neighborSet v).encard = k) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsKFactor`. -/
@[simp, grind =]
theorem isKFactor_iff {G H : SimpleGraph V} {k : ℕ} :
    G.IsKFactor H k ↔ H ≤ G ∧ ∀ v : V, (H.neighborSet v).encard = k :=
  Iff.rfl

/-- A `k`-factor `H` of `G` is a spanning subgraph (`H ≤ G`). -/
theorem IsKFactor.le {G H : SimpleGraph V} {k : ℕ} (h : G.IsKFactor H k) : H ≤ G :=
  h.1

/-- In a `k`-factor `H` of `G`, every vertex has neighbor-set `encard` equal to `k`. -/
theorem IsKFactor.encard_neighborSet {G H : SimpleGraph V} {k : ℕ}
    (h : G.IsKFactor H k) (v : V) : (H.neighborSet v).encard = k :=
  h.2 v

/-- In a `k`-factor `H` of `G`, any vertex with finite `H`-neighborhood has `H.degree v = k`. -/
theorem IsKFactor.degree_eq {G H : SimpleGraph V} {k : ℕ}
    (h : G.IsKFactor H k) (v : V) [Fintype (H.neighborSet v)] : H.degree v = k := by
  have henc := h.encard_neighborSet v
  rw [H.encard_neighborSet v] at henc
  exact Nat.cast_injective henc

/-- For a locally finite graph `H`, being a `k`-factor of `G` is equivalent to `H ≤ G` and `H`
being `k`-regular. -/
theorem isKFactor_iff_isRegularOfDegree {G H : SimpleGraph V} {k : ℕ} [H.LocallyFinite] :
    G.IsKFactor H k ↔ H ≤ G ∧ H.IsRegularOfDegree k := by
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [H.encard_neighborSet v, Nat.cast_inj]

/-- Monotonicity of `SimpleGraph.IsKFactor` in the ambient graph: any `k`-factor of `G` is also a
`k`-factor of any supergraph `G' ≥ G`. -/
theorem IsKFactor.mono_graph {G G' H : SimpleGraph V} {k : ℕ}
    (h : G.IsKFactor H k) (hGG' : G ≤ G') : G'.IsKFactor H k :=
  ⟨h.le.trans hGG', h.2⟩

/-- Every `k`-factor of `G` is a `k`-factor of the complete graph `⊤` via `le_top`. -/
theorem IsKFactor.of_le_top {G H : SimpleGraph V} {k : ℕ}
    (h : G.IsKFactor H k) : (⊤ : SimpleGraph V).IsKFactor H k :=
  h.mono_graph le_top

/-- Any graph `H` with `∀ v, (H.neighborSet v).encard = k` is a `k`-factor of `⊤`. -/
theorem isKFactor_top_iff {H : SimpleGraph V} {k : ℕ} :
    (⊤ : SimpleGraph V).IsKFactor H k ↔ ∀ v : V, (H.neighborSet v).encard = k :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨le_top, h⟩⟩

/-- The edgeless graph `⊥` is a `0`-factor of every graph `G`. -/
theorem isKFactor_bot_zero (G : SimpleGraph V) : G.IsKFactor ⊥ 0 :=
  ⟨bot_le, fun v ↦ by simp⟩

/-- Transporting a `k`-factor along a graph isomorphism `e : G ≃g G'`. -/
theorem IsKFactor.congr {G : SimpleGraph V} {G' : SimpleGraph W} {H : SimpleGraph V} {k : ℕ}
    (h : G.IsKFactor H k) (e : G ≃g G') :
    G'.IsKFactor (H.map e.toEquiv.toEmbedding) k := by
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨u, v, huv, rfl, rfl⟩ := (H.map_adj e.toEquiv.toEmbedding x y).mp hxy
    exact e.map_adj_iff.mpr (h.le huv)
  · obtain ⟨v, rfl⟩ := e.surjective w
    have hbij : H.neighborSet v ≃ (H.map e.toEquiv.toEmbedding).neighborSet (e v) := by
      refine
        { toFun := fun u ↦ ⟨e u, ?_⟩
          invFun := fun u ↦ ⟨e.symm u, ?_⟩
          left_inv := fun u ↦ by simp
          right_inv := fun u ↦ by simp }
      · rw [mem_neighborSet, map_adj]
        exact ⟨v, u.val, u.property, rfl, rfl⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := (H.map_adj e.toEquiv.toEmbedding (e v) u.val).mp u.property
        have ha' : a = v := e.injective ha
        have hb' : b = e.symm u.val := e.injective (by simpa using hb)
        simpa [ha', hb'] using hab
    rw [← ENat.card_coe_set_eq, ← ENat.card_congr hbij, ENat.card_coe_set_eq]
    exact h.encard_neighborSet v

end KFactor

section OneFactor

variable {V W : Type*}

/-- An involution `μ : V → V` is a **`1`-factor** (functional perfect matching) of `G` if
`G.Adj v (μ v)` for every vertex `v : V`. -/
def IsOneFactor (G : SimpleGraph V) (μ : V → V) : Prop :=
  Function.Involutive μ ∧ ∀ v : V, G.Adj v (μ v)

/-- Definitional expansion of `SimpleGraph.IsOneFactor`. -/
theorem isOneFactor_def (G : SimpleGraph V) (μ : V → V) :
    G.IsOneFactor μ = (Function.Involutive μ ∧ ∀ v : V, G.Adj v (μ v)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsOneFactor`. -/
@[simp, grind =]
theorem isOneFactor_iff {G : SimpleGraph V} {μ : V → V} :
    G.IsOneFactor μ ↔ Function.Involutive μ ∧ ∀ v : V, G.Adj v (μ v) :=
  Iff.rfl

/-- The involution property of a `1`-factor. -/
theorem IsOneFactor.involutive {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ) :
    Function.Involutive μ :=
  hμ.1

/-- Applying a `1`-factor twice returns the original vertex. -/
theorem IsOneFactor.apply_apply {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (v : V) : μ (μ v) = v :=
  hμ.1 v

/-- Every vertex is adjacent to its partner under a `1`-factor. -/
theorem IsOneFactor.adj {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (v : V) : G.Adj v (μ v) :=
  hμ.2 v

/-- A `1`-factor has no fixed points, by looplessness of `G`. -/
theorem IsOneFactor.ne {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (v : V) : μ v ≠ v :=
  (hμ.adj v).ne'

/-- The `1`-regular spanning subgraph of `G` induced by a `1`-factor `μ`. -/
def IsOneFactor.toSimpleGraph {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : SimpleGraph V where
  Adj v w := μ v = w
  symm.symm _ _ h := by rw [← h, hμ.apply_apply]
  loopless.irrefl _ h := hμ.ne _ h

/-- Adjacency in `hμ.toSimpleGraph` holds if and only if `μ v = w`. -/
@[simp, grind =]
theorem IsOneFactor.toSimpleGraph_adj {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (v w : V) : hμ.toSimpleGraph.Adj v w ↔ μ v = w :=
  Iff.rfl

/-- The neighbor set of `v` in `hμ.toSimpleGraph` is the singleton `{μ v}`. -/
@[simp]
theorem IsOneFactor.neighborSet_toSimpleGraph {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (v : V) : hμ.toSimpleGraph.neighborSet v = {μ v} := by
  ext w
  simp [eq_comm]

/-- The simple graph induced by a `1`-factor `μ` of `G` is a `1`-factor (`IsKFactor ... 1`) of
`G`. -/
theorem IsOneFactor.isKFactor_toSimpleGraph {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : G.IsKFactor hμ.toSimpleGraph 1 := by
  refine ⟨fun v w hvw ↦ ?_, fun v ↦ by simp⟩
  rw [← (hμ.toSimpleGraph_adj v w).mp hvw]
  exact hμ.adj v

/-- Transporting a `1`-factor across a graph isomorphism `e : G ≃g G'`. -/
theorem IsOneFactor.congr {G : SimpleGraph V} {G' : SimpleGraph W} {μ : V → V}
    (hμ : G.IsOneFactor μ) (e : G ≃g G') :
    G'.IsOneFactor (fun w ↦ e (μ (e.symm w))) := by
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · simp [hμ.apply_apply]
  · simpa using e.map_adj_iff.mpr (hμ.adj (e.symm w))

/-- Monotonicity of `SimpleGraph.IsOneFactor` under graph inclusion `G ≤ G'`. -/
theorem IsOneFactor.mono_graph {G G' : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (hGG' : G ≤ G') : G'.IsOneFactor μ :=
  ⟨hμ.involutive, fun v ↦ hGG' (hμ.adj v)⟩

/-- Graph isomorphisms preserve and reflect the existence of a `1`-factor. -/
theorem Iso.exists_isOneFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    (∃ μ, G.IsOneFactor μ) ↔ ∃ μ', G'.IsOneFactor μ' :=
  ⟨fun ⟨_, hμ⟩ ↦ ⟨_, hμ.congr e⟩, fun ⟨_, hμ'⟩ ↦ ⟨_, hμ'.congr e.symm⟩⟩

/-- The permutation of `V` underlying a `1`-factor `μ` of `G`. -/
def IsOneFactor.toPerm {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ) : Equiv.Perm V :=
  hμ.involutive.toPerm μ

/-- Evaluation of `IsOneFactor.toPerm`. -/
@[simp]
theorem IsOneFactor.toPerm_apply {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (v : V) : hμ.toPerm v = μ v :=
  rfl

/-- The permutation associated to a `1`-factor satisfies `TauCeti.IsPerfectMatching`. -/
theorem IsOneFactor.isPerfectMatching_toPerm {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : TauCeti.IsPerfectMatching hμ.toPerm :=
  TauCeti.isPerfectMatching_iff.mpr ⟨fun v ↦ hμ.apply_apply v, fun v ↦ hμ.ne v⟩

/-- The `TauCeti.PerfectMatching V` determined by a `1`-factor `μ` of `G`. -/
def IsOneFactor.toTauCetiPerfectMatching {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : TauCeti.PerfectMatching V :=
  ⟨hμ.toPerm, hμ.isPerfectMatching_toPerm⟩

/-- The underlying permutation of `hμ.toTauCetiPerfectMatching` is `hμ.toPerm`. -/
@[simp]
theorem IsOneFactor.toTauCetiPerfectMatching_val {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : hμ.toTauCetiPerfectMatching.val = hμ.toPerm :=
  rfl

/-- Every `TauCeti.PerfectMatching V` yields a `1`-factor of the complete graph `⊤`. -/
theorem isOneFactor_top_of_perfectMatching (D : TauCeti.PerfectMatching V) :
    (⊤ : SimpleGraph V).IsOneFactor D.val :=
  ⟨D.apply_apply, fun v ↦ (D.apply_ne v).symm⟩

/-- The spanning subgraph `G.Subgraph` determined by a `1`-factor `μ` of `G`. -/
def IsOneFactor.toSubgraph {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : G.Subgraph :=
  G.toSubgraph hμ.toSimpleGraph hμ.isKFactor_toSimpleGraph.le

/-- Vertex set of `hμ.toSubgraph` is `Set.univ`. -/
@[simp]
theorem IsOneFactor.toSubgraph_verts {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : hμ.toSubgraph.verts = Set.univ :=
  rfl

/-- Adjacency in `hμ.toSubgraph` holds if and only if `μ v = w`. -/
@[simp, grind =]
theorem IsOneFactor.toSubgraph_adj {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) (v w : V) : hμ.toSubgraph.Adj v w ↔ μ v = w :=
  Iff.rfl

/-- The subgraph `hμ.toSubgraph` is a `SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem IsOneFactor.isPerfectMatching_toSubgraph {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : hμ.toSubgraph.IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨μ v, (hμ.toSubgraph_adj v (μ v)).mpr rfl, fun w hw ↦ ((hμ.toSubgraph_adj v w).mp hw).symm⟩

/-- A spanning subgraph `H` is a `1`-factor (`G.IsKFactor H 1`) if and only if it arises as
`hμ.toSimpleGraph` for some `1`-factor involution `μ` of `G`. -/
theorem isKFactor_one_iff_exists_isOneFactor {G H : SimpleGraph V} :
    G.IsKFactor H 1 ↔ ∃ (μ : V → V) (hμ : G.IsOneFactor μ), hμ.toSimpleGraph = H := by
  classical
  constructor
  · intro h
    have hex : ∀ v : V, ∃ w : V, H.neighborSet v = {w} :=
      fun v ↦ Set.encard_eq_one.mp (h.encard_neighborSet v)
    let μ : V → V := fun v ↦ (hex v).choose
    have hns : ∀ v : V, H.neighborSet v = {μ v} := fun v ↦ (hex v).choose_spec
    have hadj : ∀ v : V, H.Adj v (μ v) := fun v ↦ by
      rw [← mem_neighborSet, hns v]
      exact Set.mem_singleton _
    have hinv : Function.Involutive μ := fun v ↦ by
      have h' : v ∈ H.neighborSet (μ v) := (hadj v).symm
      rw [hns (μ v), Set.mem_singleton_iff] at h'
      exact h'.symm
    have hμ : G.IsOneFactor μ := ⟨hinv, fun v ↦ h.le (hadj v)⟩
    refine ⟨μ, hμ, ?_⟩
    ext v w
    rw [hμ.toSimpleGraph_adj, ← mem_neighborSet, hns v, Set.mem_singleton_iff, eq_comm]
  · rintro ⟨μ, hμ, rfl⟩
    exact hμ.isKFactor_toSimpleGraph

/-- A simple graph `G` has a `1`-factor involution if and only if it has a `G.Subgraph` perfect
matching. -/
theorem exists_isOneFactor_iff_exists_isPerfectMatching {G : SimpleGraph V} :
    (∃ μ : V → V, G.IsOneFactor μ) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨hμ.toSubgraph, hμ.isPerfectMatching_toSubgraph⟩
  · rintro ⟨M, hM⟩
    rw [Subgraph.isPerfectMatching_iff] at hM
    let μ : V → V := fun v ↦ (hM v).choose
    have hMadj : ∀ v : V, M.Adj v (μ v) := fun v ↦ (hM v).choose_spec.1
    have hMuniq : ∀ v w : V, M.Adj v w → w = μ v := fun v w hw ↦ (hM v).choose_spec.2 w hw
    have hinv : Function.Involutive μ := fun v ↦ (hMuniq (μ v) v (hMadj v).symm).symm
    exact ⟨μ, hinv, fun v ↦ M.adj_sub (hMadj v)⟩

/-- Any finite graph admitting a `1`-factor has even number of vertices. -/
theorem even_card_of_isOneFactor [Fintype V] {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : Even (Fintype.card V) :=
  TauCeti.even_card_of_nonempty_perfectMatching V ⟨hμ.toTauCetiPerfectMatching⟩

/-- Any finite graph admitting a `1`-factor (`G.IsKFactor H 1`) has even number of vertices. -/
theorem even_card_of_isKFactor_one [Fintype V] {G H : SimpleGraph V}
    (h : G.IsKFactor H 1) : Even (Fintype.card V) := by
  obtain ⟨μ, hμ, -⟩ := isKFactor_one_iff_exists_isOneFactor.mp h
  exact even_card_of_isOneFactor hμ

end OneFactor

section Factorization

variable {V W : Type*}

/-- A family `H : ι → SimpleGraph V` is a **`k`-factorization** of `G` if each `H i` is a
`k`-factor of `G`, distinct factors are edge-disjoint, and `⨆ i, H i = G`. -/
def IsKFactorization (G : SimpleGraph V) (k : ℕ) {ι : Type*} (H : ι → SimpleGraph V) : Prop :=
  (∀ i, G.IsKFactor (H i) k) ∧ Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G

/-- Definitional expansion of `SimpleGraph.IsKFactorization`. -/
theorem isKFactorization_def (G : SimpleGraph V) (k : ℕ) {ι : Type*} (H : ι → SimpleGraph V) :
    G.IsKFactorization k H =
      ((∀ i, G.IsKFactor (H i) k) ∧ Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsKFactorization`. -/
@[simp, grind =]
theorem isKFactorization_iff {G : SimpleGraph V} {k : ℕ} {ι : Type*} {H : ι → SimpleGraph V} :
    G.IsKFactorization k H ↔
      (∀ i, G.IsKFactor (H i) k) ∧ Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G :=
  Iff.rfl

/-- Each factor in a `k`-factorization is a `k`-factor of `G`. -/
theorem IsKFactorization.isKFactor {G : SimpleGraph V} {k : ℕ} {ι : Type*} {H : ι → SimpleGraph V}
    (hH : G.IsKFactorization k H) (i : ι) : G.IsKFactor (H i) k :=
  hH.1 i

/-- Distinct factors in a `k`-factorization are edge-disjoint. -/
theorem IsKFactorization.pairwise_disjoint {G : SimpleGraph V} {k : ℕ} {ι : Type*}
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) :
    Pairwise (fun i j ↦ Disjoint (H i) (H j)) :=
  hH.2.1

/-- The supremum of the factors in a `k`-factorization is `G`. -/
theorem IsKFactorization.iSup_eq {G : SimpleGraph V} {k : ℕ} {ι : Type*} {H : ι → SimpleGraph V}
    (hH : G.IsKFactorization k H) : ⨆ i, H i = G :=
  hH.2.2

/-- Reindexing a `k`-factorization along an equivalence of index types. -/
theorem IsKFactorization.comp_equiv {G : SimpleGraph V} {k : ℕ} {ι ι' : Type*}
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) (e : ι' ≃ ι) :
    G.IsKFactorization k (H ∘ e) := by
  refine ⟨fun i ↦ hH.isKFactor (e i), fun i j hij ↦ hH.pairwise_disjoint (e.injective.ne hij), ?_⟩
  rw [← hH.iSup_eq]
  exact e.iSup_comp (g := H)

/-- Transporting a `k`-factorization along a graph isomorphism `e : G ≃g G'`. -/
theorem IsKFactorization.congr {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ} {ι : Type*}
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) (e : G ≃g G') :
    G'.IsKFactorization k (fun i ↦ (H i).map e.toEquiv.toEmbedding) := by
  refine ⟨fun i ↦ (hH.isKFactor i).congr e, fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [← disjoint_edgeSet, edgeSet_map, edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective)
      (disjoint_edgeSet.mpr (hH.pairwise_disjoint hij))
  · ext w₁ w₂
    obtain ⟨v₁, rfl⟩ := e.surjective w₁
    obtain ⟨v₂, rfl⟩ := e.surjective w₂
    rw [SimpleGraph.iSup_adj, e.map_adj_iff]
    have hG : (⨆ i, H i).Adj v₁ v₂ ↔ G.Adj v₁ v₂ := by rw [hH.iSup_eq]
    rw [← hG, SimpleGraph.iSup_adj]
    refine exists_congr fun i ↦ ?_
    exact map_adj_apply (f := e.toEquiv.toEmbedding) (G := H i)

/-- A simple graph `G` is **`(k, m)`-factorable** if it admits a `k`-factorization indexed by
`Fin m`. -/
def IsKFactorable (G : SimpleGraph V) (k m : ℕ) : Prop :=
  ∃ H : Fin m → SimpleGraph V, G.IsKFactorization k H

/-- Definitional expansion of `SimpleGraph.IsKFactorable`. -/
theorem isKFactorable_def (G : SimpleGraph V) (k m : ℕ) :
    G.IsKFactorable k m = ∃ H : Fin m → SimpleGraph V, G.IsKFactorization k H :=
  rfl

/-- Logical characterization of `SimpleGraph.IsKFactorable`. -/
@[simp, grind =]
theorem isKFactorable_iff {G : SimpleGraph V} {k m : ℕ} :
    G.IsKFactorable k m ↔ ∃ H : Fin m → SimpleGraph V, G.IsKFactorization k H :=
  Iff.rfl

/-- Any `k`-factorization indexed by a finite type `ι` witnesses
`G.IsKFactorable k (Fintype.card ι)`. -/
theorem IsKFactorization.isKFactorable {G : SimpleGraph V} {k : ℕ} {ι : Type*} [Fintype ι]
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) : G.IsKFactorable k (Fintype.card ι) :=
  ⟨H ∘ (Fintype.equivFin ι).symm, hH.comp_equiv (Fintype.equivFin ι).symm⟩

/-- A simple graph `G` is **`1`-factorable** if it admits a `1`-factorization by `Fin m` for some
`m : ℕ`. -/
def IsOneFactorable (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, G.IsKFactorable 1 m

/-- Definitional expansion of `SimpleGraph.IsOneFactorable`. -/
theorem isOneFactorable_def (G : SimpleGraph V) :
    G.IsOneFactorable = ∃ m : ℕ, G.IsKFactorable 1 m :=
  rfl

/-- Logical characterization of `SimpleGraph.IsOneFactorable`. -/
@[simp, grind =]
theorem isOneFactorable_iff {G : SimpleGraph V} :
    G.IsOneFactorable ↔ ∃ m : ℕ, G.IsKFactorable 1 m :=
  Iff.rfl

/-- Transporting `IsKFactorable` across a graph isomorphism. -/
theorem IsKFactorable.congr {G : SimpleGraph V} {G' : SimpleGraph W} {k m : ℕ}
    (h : G.IsKFactorable k m) (e : G ≃g G') : G'.IsKFactorable k m := by
  obtain ⟨H, hH⟩ := h
  exact ⟨_, hH.congr e⟩

/-- Graph isomorphisms preserve and reflect `IsKFactorable`. -/
theorem Iso.isKFactorable_iff {G : SimpleGraph V} {G' : SimpleGraph W} {k m : ℕ} (e : G ≃g G') :
    G.IsKFactorable k m ↔ G'.IsKFactorable k m :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Graph isomorphisms preserve and reflect `IsOneFactorable`. -/
theorem Iso.isOneFactorable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.IsOneFactorable ↔ G'.IsOneFactorable :=
  exists_congr fun _ ↦ e.isKFactorable_iff

/-- The edgeless graph `⊥` is `(k, 0)`-factorable for every `k : ℕ`. -/
theorem isKFactorable_bot_zero (V : Type*) (k : ℕ) : (⊥ : SimpleGraph V).IsKFactorable k 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- The edgeless graph `⊥` is vacuously `1`-factorable (using `0` factors). -/
theorem isOneFactorable_bot (V : Type*) : (⊥ : SimpleGraph V).IsOneFactorable :=
  ⟨0, isKFactorable_bot_zero V 1⟩

/-- In a finite-index `k`-factorization of `G`, every vertex with finite `G`-neighborhood has
degree `Fintype.card ι * k`. -/
theorem IsKFactorization.degree_eq {G : SimpleGraph V} {k : ℕ} {ι : Type*} [Fintype ι]
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = Fintype.card ι * k := by
  classical
  have (i : ι) : Fintype ((H i).neighborSet v) :=
    ((G.neighborSet v).toFinite.subset (neighborSet_mono (hH.isKFactor i).le v)).fintype
  have hfin : G.neighborFinset v = Finset.univ.biUnion fun i ↦ (H i).neighborFinset v := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [← hH.iSup_eq, iSup_adj]
  have hdisj : ((Finset.univ : Finset ι) : Set ι).Pairwise
      fun i j ↦ Disjoint ((H i).neighborFinset v) ((H j).neighborFinset v) :=
    fun i _ j _ hij ↦ disjoint_neighborFinset_of_disjoint (H i) (H j) v (hH.pairwise_disjoint hij)
  rw [← G.card_neighborFinset_eq_degree, hfin, Finset.card_biUnion hdisj]
  simp_rw [card_neighborFinset_eq_degree, fun i ↦ (hH.isKFactor i).degree_eq v]
  simp [Finset.sum_const]

/-- A locally finite graph admitting a `Fintype`-indexed `k`-factorization is regular of degree
`Fintype.card ι * k`. -/
theorem IsKFactorization.isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {ι : Type*} [Fintype ι] {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) :
    G.IsRegularOfDegree (Fintype.card ι * k) :=
  fun v ↦ hH.degree_eq v

/-- A locally finite graph admitting a `(k, m)`-factorization is regular of degree `m * k`. -/
theorem IsKFactorable.isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite] {k m : ℕ}
    (h : G.IsKFactorable k m) : G.IsRegularOfDegree (m * k) := by
  obtain ⟨H, hH⟩ := h
  simpa using hH.isRegularOfDegree

/-- Every locally finite `1`-factorable graph is regular. -/
theorem IsOneFactorable.exists_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    (h : G.IsOneFactorable) : ∃ m : ℕ, G.IsRegularOfDegree m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by simpa using hm.isRegularOfDegree⟩

/-- A finite graph admitting a `(1, m)`-factorization with `0 < m` has even number of vertices. -/
theorem IsKFactorable.even_card_of_pos [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (h : G.IsKFactorable 1 m) (hm : 0 < m) : Even (Fintype.card V) := by
  obtain ⟨H, hH⟩ := h
  exact even_card_of_isKFactor_one (hH.isKFactor ⟨0, hm⟩)

/-- A finite non-edgeless `1`-factorable graph has even number of vertices. -/
theorem IsOneFactorable.even_card_of_ne_bot [Fintype V] {G : SimpleGraph V}
    (h : G.IsOneFactorable) (hG : G ≠ ⊥) : Even (Fintype.card V) := by
  obtain ⟨m, H, hH⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    apply hG
    rw [← hH.iSup_eq]
    exact iSup_of_empty _
  · exact IsKFactorable.even_card_of_pos ⟨H, hH⟩ hm

/-- Every edge of `G` belongs to at least one factor of a `k`-factorization. -/
theorem IsKFactorization.exists_mem_edgeSet {G : SimpleGraph V} {k : ℕ} {ι : Type*}
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) (e : G.edgeSet) :
    ∃ i : ι, (e : Sym2 V) ∈ (H i).edgeSet := by
  have he' : (e : Sym2 V) ∈ (⨆ i, H i).edgeSet := hH.iSup_eq.symm ▸ e.property
  rwa [edgeSet_iSup, Set.mem_iUnion] at he'

/-- A `1`-factorization `H : ι → SimpleGraph V` of `G` induces a proper `ι`-coloring of the line
graph `G.lineGraph`. -/
noncomputable def IsKFactorization.lineGraphColoring {G : SimpleGraph V} {ι : Type*}
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization 1 H) : G.lineGraph.Coloring ι := by
  classical
  refine Coloring.mk (fun e ↦ (hH.exists_mem_edgeSet e).choose) ?_
  intro e₁ e₂ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
  let i := (hH.exists_mem_edgeSet e₁).choose
  have h1 : (e₁ : Sym2 V) ∈ (H i).edgeSet := (hH.exists_mem_edgeSet e₁).choose_spec
  have h2 : (e₂ : Sym2 V) ∈ (H i).edgeSet := by
    have h2' := (hH.exists_mem_edgeSet e₂).choose_spec
    change (e₁ : Sym2 V) ∈ (H i).edgeSet at h1
    rwa [← heq] at h2'
  let w₁ := Sym2.Mem.other hv₁
  let w₂ := Sym2.Mem.other hv₂
  have hw₁ : (e₁ : Sym2 V) = s(v, w₁) := (Sym2.other_spec hv₁).symm
  have hw₂ : (e₂ : Sym2 V) = s(v, w₂) := (Sym2.other_spec hv₂).symm
  have hadj₁ : (H i).Adj v w₁ := by rwa [← mem_edgeSet, ← hw₁]
  have hadj₂ : (H i).Adj v w₂ := by rwa [← mem_edgeSet, ← hw₂]
  have hw : w₁ = w₂ := Set.encard_le_one_iff.mp (hH.isKFactor i |>.encard_neighborSet v).le
    w₁ w₂ hadj₁ hadj₂
  exact hne (Subtype.ext (hw₁.trans (hw ▸ hw₂.symm)))

/-- An edge is assigned color `i` by `hH.lineGraphColoring` if and only if it belongs to factor
`H i`. -/
@[simp]
theorem IsKFactorization.lineGraphColoring_eq_iff {G : SimpleGraph V} {ι : Type*}
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization 1 H) (e : G.edgeSet) (i : ι) :
    hH.lineGraphColoring e = i ↔ (e : Sym2 V) ∈ (H i).edgeSet := by
  have hmem : (e : Sym2 V) ∈ (H (hH.lineGraphColoring e)).edgeSet :=
    (hH.exists_mem_edgeSet e).choose_spec
  constructor
  · rintro rfl
    exact hmem
  · intro hi
    by_contra hne
    have hdisj := disjoint_edgeSet.mpr (hH.pairwise_disjoint hne)
    exact Set.disjoint_left.mp hdisj hmem hi

/-- If `G` is `(1, m)`-factorable, then its line graph `G.lineGraph` is `m`-colorable. -/
theorem IsKFactorable.colorable_lineGraph {G : SimpleGraph V} {m : ℕ}
    (h : G.IsKFactorable 1 m) : G.lineGraph.Colorable m := by
  obtain ⟨_, hH⟩ := h
  exact ⟨hH.lineGraphColoring⟩

end Factorization

section RoundRobin

/-- The round-robin partner involution on `Option (ZMod (2 * m + 1))` for round `i`:
pairs `none ↔ some i` and `some x ↔ some (2 * i - x)` for `x ≠ i`. -/
def roundRobinPartner (m : ℕ) (i : ZMod (2 * m + 1)) :
    Option (ZMod (2 * m + 1)) → Option (ZMod (2 * m + 1))
  | none => some i
  | some x => if x = i then none else some (2 * i - x)

/-- Definitional expansion of `SimpleGraph.roundRobinPartner`. -/
theorem roundRobinPartner_def (m : ℕ) (i : ZMod (2 * m + 1)) (v : Option (ZMod (2 * m + 1))) :
    roundRobinPartner m i v =
      match v with
      | none => some i
      | some x => if x = i then none else some (2 * i - x) :=
  rfl

/-- In round `i`, the extra vertex `none` is matched with `some i`. -/
@[simp, grind =]
theorem roundRobinPartner_none (m : ℕ) (i : ZMod (2 * m + 1)) :
    roundRobinPartner m i none = some i :=
  rfl

/-- In round `i`, vertex `some i` is matched with `none`. -/
@[simp, grind =]
theorem roundRobinPartner_some_self (m : ℕ) (i : ZMod (2 * m + 1)) :
    roundRobinPartner m i (some i) = none := by
  simp [roundRobinPartner]

/-- In round `i`, vertex `some x` (`x ≠ i`) is matched with `some (2 * i - x)`. -/
@[simp, grind =]
theorem roundRobinPartner_some_of_ne (m : ℕ) {i x : ZMod (2 * m + 1)} (h : x ≠ i) :
    roundRobinPartner m i (some x) = some (2 * i - x) := by
  simp [roundRobinPartner, h]

private theorem zmod_two_mul_add_one_cancel_two {m : ℕ} {a : ZMod (2 * m + 1)}
    (h : (2 : ZMod (2 * m + 1)) * a = 0) : a = 0 := by
  have hinv : ((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2 = 1 := by
    have hcast :
        ((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2 = ((2 * m + 1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
      push_cast
      ring
    rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  calc
    a = 1 * a := (one_mul a).symm
    _ = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * a := by rw [hinv]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * a) := by rw [mul_assoc]
    _ = 0 := by rw [h, mul_zero]

private theorem roundRobinPartner_involutive (m : ℕ) (i : ZMod (2 * m + 1)) :
    Function.Involutive (roundRobinPartner m i) := by
  rintro (_ | x)
  · simp
  · by_cases hxi : x = i
    · subst hxi
      simp
    · have h2 : 2 * i - x ≠ i := fun h ↦ hxi (by
        calc
          x = 2 * i - (2 * i - x) := by ring
          _ = 2 * i - i := by rw [h]
          _ = i := by ring)
      rw [roundRobinPartner_some_of_ne m hxi, roundRobinPartner_some_of_ne m h2]
      congr 1
      ring

private theorem roundRobinPartner_ne (m : ℕ) (i : ZMod (2 * m + 1))
    (v : Option (ZMod (2 * m + 1))) : roundRobinPartner m i v ≠ v := by
  rcases v with _ | x
  · simp
  · by_cases hxi : x = i
    · subst hxi
      simp
    · rw [roundRobinPartner_some_of_ne m hxi, ne_eq, Option.some.injEq]
      intro h
      apply hxi
      have h2 : (2 : ZMod (2 * m + 1)) * (i - x) = 0 := by
        calc
          (2 : ZMod (2 * m + 1)) * (i - x) = (2 * i - x) - x := by ring
          _ = x - x := by rw [h]
          _ = 0 := sub_self x
      exact (sub_eq_zero.mp (zmod_two_mul_add_one_cancel_two h2)).symm

/-- Each round `i : ZMod (2 * m + 1)` of `roundRobinPartner` defines a `1`-factor of the complete
graph on `Option (ZMod (2 * m + 1))`. -/
theorem isOneFactor_top_roundRobinPartner (m : ℕ) (i : ZMod (2 * m + 1)) :
    (⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))).IsOneFactor (roundRobinPartner m i) :=
  ⟨roundRobinPartner_involutive m i, fun v ↦ (roundRobinPartner_ne m i v).symm⟩

/-- The `1`-factor subgraph of `⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))` given by round `i` of
the round-robin schedule. -/
def roundRobinFactor (m : ℕ) (i : ZMod (2 * m + 1)) :
    SimpleGraph (Option (ZMod (2 * m + 1))) :=
  (isOneFactor_top_roundRobinPartner m i).toSimpleGraph

/-- Adjacency in `roundRobinFactor m i` holds iff `roundRobinPartner m i u = v`. -/
@[simp, grind =]
theorem roundRobinFactor_adj (m : ℕ) (i : ZMod (2 * m + 1))
    (u v : Option (ZMod (2 * m + 1))) :
    (roundRobinFactor m i).Adj u v ↔ roundRobinPartner m i u = v :=
  Iff.rfl

/-- Each `roundRobinFactor m i` is a `1`-factor (`IsKFactor ... 1`) of `⊤`. -/
theorem isKFactor_top_roundRobinFactor (m : ℕ) (i : ZMod (2 * m + 1)) :
    (⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))).IsKFactor (roundRobinFactor m i) 1 :=
  (isOneFactor_top_roundRobinPartner m i).isKFactor_toSimpleGraph

private theorem pairwise_disjoint_roundRobinFactor (m : ℕ) :
    Pairwise (fun i j : ZMod (2 * m + 1) ↦
      Disjoint (roundRobinFactor m i) (roundRobinFactor m j)) := by
  intro i j hij
  rw [disjoint_left]
  intro u v hiu hjv
  rw [roundRobinFactor_adj] at hiu hjv
  have heq : roundRobinPartner m i u = roundRobinPartner m j u := hiu.trans hjv.symm
  rcases u with _ | x
  · exact hij (Option.some.inj (by simpa using heq))
  · by_cases hxi : x = i <;> by_cases hxj : x = j
    · exact hij (hxi.symm.trans hxj)
    · rw [hxi, roundRobinPartner_some_self, roundRobinPartner_some_of_ne m (hxi ▸ hxj)] at heq
      cases heq
    · rw [roundRobinPartner_some_of_ne m hxi, hxj, roundRobinPartner_some_self] at heq
      cases heq
    · rw [roundRobinPartner_some_of_ne m hxi, roundRobinPartner_some_of_ne m hxj,
        Option.some.injEq] at heq
      have h2 : (2 : ZMod (2 * m + 1)) * (i - j) = 0 := by
        calc
          (2 : ZMod (2 * m + 1)) * (i - j) = (2 * i - x) - (2 * j - x) := by ring
          _ = 0 := sub_eq_zero.mpr heq
      exact hij (sub_eq_zero.mp (zmod_two_mul_add_one_cancel_two h2))

private theorem iSup_roundRobinFactor (m : ℕ) :
    ⨆ i : ZMod (2 * m + 1), roundRobinFactor m i = ⊤ := by
  refine le_antisymm (iSup_le fun i ↦ le_top) fun u v huv ↦ ?_
  rw [iSup_adj]
  rcases u with _ | x <;> rcases v with _ | y
  · exact absurd rfl huv
  · exact ⟨y, by simp⟩
  · exact ⟨x, by simp⟩
  · have hxy : x ≠ y := fun h ↦ huv (congrArg some h)
    let i : ZMod (2 * m + 1) := ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (x + y)
    have h2i : 2 * i = x + y := by
      have hinv : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = 1 := by
        have hcast :
            (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
              ((2 * m + 1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
          push_cast
          ring
        rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      calc
        2 * i = (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * (x + y) := by
          dsimp [i]
          ring
        _ = 1 * (x + y) := by rw [hinv]
        _ = x + y := one_mul _
    have hxi : x ≠ i := fun h ↦ hxy (by
      have h2x : x + x = x + y := by
        calc
          x + x = 2 * x := by ring
          _ = 2 * i := by rw [h]
          _ = x + y := h2i
      exact add_left_cancel h2x)
    refine ⟨i, ?_⟩
    rw [roundRobinFactor_adj, roundRobinPartner_some_of_ne m hxi, Option.some.injEq]
    calc
      2 * i - x = (x + y) - x := by rw [h2i]
      _ = y := by ring

/-- The round-robin `1`-factorization of `⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))` indexed by
`ZMod (2 * m + 1)`. -/
theorem isKFactorization_top_option_zmod (m : ℕ) :
    (⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))).IsKFactorization 1 (roundRobinFactor m) :=
  ⟨isKFactor_top_roundRobinFactor m, pairwise_disjoint_roundRobinFactor m,
    iSup_roundRobinFactor m⟩

/-- The round-robin `1`-factorization of `⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))` indexed by
`Fin (2 * m + 1)`. -/
theorem isKFactorization_top_option_zmod_fin (m : ℕ) :
    (⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))).IsKFactorization 1
      (fun i : Fin (2 * m + 1) ↦ roundRobinFactor m (ZMod.finEquiv (2 * m + 1) i)) :=
  (isKFactorization_top_option_zmod m).comp_equiv (ZMod.finEquiv (2 * m + 1)).toEquiv

/-- The round-robin `1`-factorization of `⊤ : SimpleGraph (Option (Fin (2 * m + 1)))` indexed by
`Fin (2 * m + 1)`. -/
theorem isKFactorization_top_option_fin (m : ℕ) :
    (⊤ : SimpleGraph (Option (Fin (2 * m + 1)))).IsKFactorization 1
      (fun i : Fin (2 * m + 1) ↦
        (roundRobinFactor m (ZMod.finEquiv (2 * m + 1) i)).map
          (Equiv.optionCongr (ZMod.finEquiv (2 * m + 1)).symm.toEquiv).toEmbedding) := by
  let e : (⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))) ≃g
      (⊤ : SimpleGraph (Option (Fin (2 * m + 1)))) :=
    Iso.completeGraph (Equiv.optionCongr (ZMod.finEquiv (2 * m + 1)).symm.toEquiv)
  exact (isKFactorization_top_option_zmod_fin m).congr e

/-- Every complete graph on `2 * m + 2` vertices is `(1, 2 * m + 1)`-factorable. -/
theorem isKFactorable_top_of_card_eq_two_mul_add_two {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m + 2) :
    (⊤ : SimpleGraph V).IsKFactorable 1 (2 * m + 1) := by
  have hcard' : Fintype.card (Option (ZMod (2 * m + 1))) = Fintype.card V := by
    rw [Fintype.card_option, ZMod.card, hcard]
  let e := Iso.completeGraph (Fintype.equivOfCardEq hcard')
  exact ⟨_, ((isKFactorization_top_option_zmod_fin m).congr e)⟩

/-- Every complete graph on a finite vertex type `V` of even cardinality admits a
`1`-factorization with `Fintype.card V - 1` factors (including `Fintype.card V = 0`). -/
theorem exists_isKFactorization_top_of_even_card {V : Type*} [Fintype V]
    (heven : Even (Fintype.card V)) :
    ∃ H : Fin (Fintype.card V - 1) → SimpleGraph V, (⊤ : SimpleGraph V).IsKFactorization 1 H := by
  rcases heven with ⟨k, hk⟩
  rcases k with _ | m
  · have hzero : Fintype.card V = 0 := by omega
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hzero
    have htop : (⊤ : SimpleGraph V) = ⊥ := Subsingleton.elim _ _
    have hsub : Fintype.card V - 1 = 0 := by omega
    rw [hsub, htop]
    exact isKFactorable_bot_zero V 1
  · have hcard : Fintype.card V = 2 * m + 2 := by omega
    have hsub : Fintype.card V - 1 = 2 * m + 1 := by omega
    rw [hsub]
    exact isKFactorable_top_of_card_eq_two_mul_add_two hcard

/-- Complete graphs of even order are `1`-factorable (with `Fintype.card V - 1` factors). -/
theorem isOneFactorable_top_of_even_card {V : Type*} [Fintype V]
    (heven : Even (Fintype.card V)) : (⊤ : SimpleGraph V).IsOneFactorable :=
  ⟨Fintype.card V - 1, exists_isKFactorization_top_of_even_card heven⟩

/-- Unconditional characterization of `1`-factorability of the complete graph `⊤` on a finite
vertex type `V`: `(⊤ : SimpleGraph V).IsOneFactorable` holds if and only if `Fintype.card V` is
even or `Fintype.card V = 1` (since `⊤ = ⊥` on a singleton admits the empty `0`-factorization). -/
theorem isOneFactorable_top_iff_even_or_card_eq_one {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).IsOneFactorable ↔ Even (Fintype.card V) ∨ Fintype.card V = 1 := by
  constructor
  · intro h
    by_cases h1 : Fintype.card V = 1
    · exact Or.inr h1
    · refine Or.inl ?_
      by_cases h0 : Fintype.card V = 0
      · rw [h0]
        exact Even.zero
      · have h2 : 1 < Fintype.card V := by omega
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
        obtain ⟨u, v, huv⟩ := exists_pair_ne V
        have hne : (⊤ : SimpleGraph V) ≠ ⊥ := by
          intro heq
          have hadj : (⊤ : SimpleGraph V).Adj u v := huv
          rw [heq] at hadj
          exact hadj
        exact h.even_card_of_ne_bot hne
  · rintro (heven | h1)
    · exact isOneFactorable_top_of_even_card heven
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
      have htop : (⊤ : SimpleGraph V) = ⊥ := Subsingleton.elim _ _
      rw [htop]
      exact isOneFactorable_bot V

/-- For any finite vertex type `V` with `Fintype.card V ≠ 1` (including `Fintype.card V = 0`),
the complete graph `⊤` is `1`-factorable if and only if `Fintype.card V` is even. -/
theorem isOneFactorable_top_iff_even_card {V : Type*} [Fintype V] (hcard : Fintype.card V ≠ 1) :
    (⊤ : SimpleGraph V).IsOneFactorable ↔ Even (Fintype.card V) := by
  rw [isOneFactorable_top_iff_even_or_card_eq_one, or_iff_left hcard]

/-- For any nontrivial finite vertex type `V`, the complete graph `⊤` is `1`-factorable if and only
if `Fintype.card V` is even. -/
theorem isOneFactorable_top_iff_even_card_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).IsOneFactorable ↔ Even (Fintype.card V) :=
  isOneFactorable_top_iff_even_card Fintype.one_lt_card.ne'

/-- Without excluding `Fintype.card V = 1`, admitting a nonempty `1`-factorization (`m > 0`) on `⊤`
characterizes even vertex cardinality unconditionally for all finite `V`. -/
theorem exists_pos_isKFactorable_top_iff_even_card {V : Type*} [Fintype V] :
    (∃ m : ℕ, 0 < m ∧ (⊤ : SimpleGraph V).IsKFactorable 1 m) ↔ Even (Fintype.card V) := by
  constructor
  · rintro ⟨m, hm, h⟩
    exact h.even_card_of_pos hm
  · intro heven
    by_cases h0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      refine ⟨1, Nat.one_pos, fun _ ↦ ⊥, fun _ ↦ ⟨bot_le, fun v ↦ isEmptyElim v⟩,
        fun _ _ _ ↦ disjoint_bot_left, ?_⟩
      ext v
      exact isEmptyElim v
    · obtain ⟨k, hk⟩ := heven
      have hpos : 0 < Fintype.card V - 1 := by omega
      exact ⟨Fintype.card V - 1, hpos, exists_isKFactorization_top_of_even_card ⟨k, hk⟩⟩

end RoundRobin

section Witnesses

/-- Positive `IsOneFactor` and `IsKFactor` witness on `⊤ : SimpleGraph (Fin 2)`: swapping `0` and
`1` gives a `1`-factor of `K₂`. -/
theorem witness_isOneFactor_top_fin_two :
    ∃ μ : Fin 2 → Fin 2,
      (⊤ : SimpleGraph (Fin 2)).IsOneFactor μ ∧
        (⊤ : SimpleGraph (Fin 2)).IsKFactor (⊤ : SimpleGraph (Fin 2)) 1 := by
  let μ : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  have hμ : (⊤ : SimpleGraph (Fin 2)).IsOneFactor μ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> decide
  have hk : (⊤ : SimpleGraph (Fin 2)).IsKFactor (⊤ : SimpleGraph (Fin 2)) 1 := by
    refine ⟨le_rfl, fun i ↦ ?_⟩
    fin_cases i
    · have hns : ((⊤ : SimpleGraph (Fin 2)).neighborSet 0) = {1} := by
        ext j
        fin_cases j <;> decide
      simp [hns]
    · have hns : ((⊤ : SimpleGraph (Fin 2)).neighborSet 1) = {0} := by
        ext j
        fin_cases j <;> decide
      simp [hns]
  exact ⟨μ, hμ, hk⟩

/-- Positive `IsOneFactorable` and `IsKFactorable` witness on `⊤ : SimpleGraph (Fin 2)`. -/
theorem witness_isOneFactorable_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsKFactorable 1 1 ∧ (⊤ : SimpleGraph (Fin 2)).IsOneFactorable := by
  have hk : (⊤ : SimpleGraph (Fin 2)).IsKFactorable 1 1 :=
    isKFactorable_top_of_card_eq_two_mul_add_two (V := Fin 2) (m := 0) (by decide)
  exact ⟨hk, ⟨1, hk⟩⟩

/-- Positive `IsOneFactor`, `IsKFactor`, `IsKFactorable`, and `IsOneFactorable` witnesses on
`⊤ : SimpleGraph (Fin 4)`. -/
theorem witness_top_fin_four :
    (∃ μ : Fin 4 → Fin 4, ∃ hμ : (⊤ : SimpleGraph (Fin 4)).IsOneFactor μ,
        (⊤ : SimpleGraph (Fin 4)).IsKFactor hμ.toSimpleGraph 1) ∧
      (⊤ : SimpleGraph (Fin 4)).IsKFactorable 1 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsOneFactorable := by
  let μ : Fin 4 → Fin 4 := fun i ↦
    if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
  have hμ : (⊤ : SimpleGraph (Fin 4)).IsOneFactor μ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> decide
  have hk : (⊤ : SimpleGraph (Fin 4)).IsKFactorable 1 3 :=
    isKFactorable_top_of_card_eq_two_mul_add_two (V := Fin 4) (m := 1) (by decide)
  exact ⟨⟨μ, hμ, hμ.isKFactor_toSimpleGraph⟩, hk, ⟨3, hk⟩⟩

/-- Negative witness on `⊤ : SimpleGraph (Fin 3)`: `K₃` admits neither a `1`-factor involution, nor
any `1`-factor subgraph, nor a `1`-factorization. -/
theorem witness_not_isOneFactorable_top_fin_three :
    (¬ ∃ μ : Fin 3 → Fin 3, (⊤ : SimpleGraph (Fin 3)).IsOneFactor μ) ∧
      (¬ ∃ H : SimpleGraph (Fin 3), (⊤ : SimpleGraph (Fin 3)).IsKFactor H 1) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsOneFactorable := by
  have hne : ¬ Even (Fintype.card (Fin 3)) := by decide
  refine ⟨fun ⟨μ, hμ⟩ ↦ hne (even_card_of_isOneFactor hμ),
    fun ⟨H, hH⟩ ↦ hne (even_card_of_isKFactor_one hH), ?_⟩
  rw [isOneFactorable_top_iff_even_card (by decide)]
  exact hne

/-- Non-regular negative witnesses: neither `pathGraph 3` nor `pathGraph 4` is `1`-factorable
(even though `pathGraph 4` has even order `4` and `pathGraph 4 ≠ ⊥`), because degree `0` is `1`
whereas degree `1` is `2`. -/
theorem witness_not_isOneFactorable_pathGraph :
    ¬ (pathGraph 3).IsOneFactorable ∧ ¬ (pathGraph 4).IsOneFactorable := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_isRegularOfDegree
    have h0 : (pathGraph 3).degree 0 = 1 := by decide
    have h1 : (pathGraph 3).degree 1 = 2 := by decide
    have heq := (hm 0).trans (hm 1).symm
    omega
  · intro h
    obtain ⟨m, hm⟩ := h.exists_isRegularOfDegree
    have h0 : (pathGraph 4).degree 0 = 1 := by decide
    have h1 : (pathGraph 4).degree 1 = 2 := by decide
    have heq := (hm 0).trans (hm 1).symm
    omega

/-- Corner-case witness for `Fintype.card V = 1`: `⊤ : SimpleGraph (Fin 1)` equals `⊥` and
therefore satisfies `IsOneFactorable` (with `0` factors) even though `Fintype.card (Fin 1) = 1`
is odd, confirming sharpness of `Fintype.card V ≠ 1` in
`SimpleGraph.isOneFactorable_top_iff_even_card`. -/
theorem witness_isOneFactorable_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).IsOneFactorable ∧ ¬ Even (Fintype.card (Fin 1)) := by
  refine ⟨?_, by decide⟩
  rw [isOneFactorable_top_iff_even_or_card_eq_one]
  exact Or.inr (Fintype.card_fin 1)

end Witnesses

end SimpleGraph
