module

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Isolated Edges and Punctured Metric Balls on Simple Graphs

This module develops isolated edges and punctured closed metric balls for simple graphs
(`SimpleGraph V`), complementing `SimpleGraph.closedBallFinset` (re-exported from
`PaperLib.Combinatorics.SimpleGraph.GraphBurning`) and `SimpleGraph.metricBall` (re-exported from
`PaperLib.Combinatorics.SimpleGraph.MetricBall`):

1. **Isolated edges (`SimpleGraph.IsIsolatedEdge`, `SimpleGraph.NoIsolatedEdges`)**:
   an edge $e \in E(G)$ is isolated if it is vertex-disjoint from every other edge of $G$;
   `SimpleGraph.NoIsolatedEdges` holds iff $\max(d_G(u), d_G(v)) \ge 2$ for every edge
   $\{u, v\} \in E(G)$.
2. **Punctured metric balls (`SimpleGraph.puncturedBallFinset`)**:
   the finite punctured ball
   $B_r^\circ(u) = B_r(u) \setminus \{u\} = \{w \in V \mid 1 \le \mathrm{edist}_G(u, w) \le r\}$,
   together with $|B_r(u)| = |B_r^\circ(u)| + 1$, $B_0^\circ(u) = \emptyset$,
   $B_1^\circ(u) = N_G(u)$, radius/supergraph monotonicity, isomorphism invariance, and
   `Set`/`Set.ncard` bridges to `SimpleGraph.metricBall`.
3. **Concrete witnesses**: `SimpleGraph.noIsolatedEdges_pathGraph_three`,
   `SimpleGraph.isIsolatedEdge_pathGraph_two`, and `SimpleGraph.not_noIsolatedEdges_pathGraph_two`.

## Main declarations

- **Isolated edges**: `SimpleGraph.IsIsolatedEdge`, `SimpleGraph.isIsolatedEdge_def`,
  `SimpleGraph.isIsolatedEdge_iff`, `SimpleGraph.isIsolatedEdge_iff_disjoint`,
  `SimpleGraph.isIsolatedEdge_mk_iff`, `SimpleGraph.IsIsolatedEdge.degree_eq_one`,
  `SimpleGraph.isIsolatedEdge_mk_iff_degree_le_one`, `SimpleGraph.Iso.isIsolatedEdge_iff`,
  `SimpleGraph.NoIsolatedEdges`, `SimpleGraph.noIsolatedEdges_def`,
  `SimpleGraph.noIsolatedEdges_iff`, `SimpleGraph.NoIsolatedEdges.exists_ne_not_disjoint`,
  `SimpleGraph.noIsolatedEdges_iff_forall_adj_two_le_degree`,
  `SimpleGraph.noIsolatedEdges_iff_forall_adj_two_le_max_degree`,
  `SimpleGraph.noIsolatedEdges_of_forall_two_le_degree`,
  `SimpleGraph.noIsolatedEdges_top_of_three_le_card`, `SimpleGraph.Iso.noIsolatedEdges_iff`.
- **Punctured metric balls**: `SimpleGraph.puncturedBallFinset`,
  `SimpleGraph.puncturedBallFinset_def`, `SimpleGraph.mem_puncturedBallFinset`,
  `SimpleGraph.mem_puncturedBallFinset_iff_one_le_edist`,
  `SimpleGraph.Reachable.mem_puncturedBallFinset_iff`,
  `SimpleGraph.card_closedBallFinset_eq_card_puncturedBallFinset_add_one`,
  `SimpleGraph.puncturedBallFinset_zero`, `SimpleGraph.puncturedBallFinset_one`,
  `SimpleGraph.card_puncturedBallFinset_one`, `SimpleGraph.puncturedBallFinset_mono`,
  `SimpleGraph.card_puncturedBallFinset_mono`, `SimpleGraph.coe_closedBallFinset_eq_metricBall`,
  `SimpleGraph.coe_puncturedBallFinset_eq_metricBall_sdiff`,
  `SimpleGraph.coe_puncturedBallFinset_eq_setOf_pos_edist`,
  `SimpleGraph.Iso.card_puncturedBallFinset`.

## References

* Ghurumuruhan Ganesan, *Strong and Weighted Matchings in Inhomogenous Random Graphs*,
  arXiv:2108.07650 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Isolated Edges -/

section IsolatedEdges

variable {V W : Type*}

/-- An edge `e : Sym2 V` is *isolated* in `G` if `e ∈ G.edgeSet` and `e` is vertex-disjoint from
every other edge `e' ∈ G.edgeSet`. -/
@[expose]
def IsIsolatedEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ ⦃e'⦄, e' ∈ G.edgeSet → e' ≠ e → ∀ ⦃v⦄, v ∈ e → v ∉ e'

/-- Definitional expansion of `SimpleGraph.IsIsolatedEdge`. -/
theorem isIsolatedEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.IsIsolatedEdge e =
      (e ∈ G.edgeSet ∧ ∀ ⦃e'⦄, e' ∈ G.edgeSet → e' ≠ e → ∀ ⦃v⦄, v ∈ e → v ∉ e') :=
  rfl

/-- Logical characterization of `SimpleGraph.IsIsolatedEdge`. -/
@[grind =]
theorem isIsolatedEdge_iff {G : SimpleGraph V} {e : Sym2 V} :
    G.IsIsolatedEdge e ↔
      e ∈ G.edgeSet ∧ ∀ ⦃e'⦄, e' ∈ G.edgeSet → e' ≠ e → ∀ ⦃v⦄, v ∈ e → v ∉ e' :=
  Iff.rfl

/-- Set-disjointness characterization of `SimpleGraph.IsIsolatedEdge`. -/
theorem isIsolatedEdge_iff_disjoint {G : SimpleGraph V} {e : Sym2 V} :
    G.IsIsolatedEdge e ↔
      e ∈ G.edgeSet ∧ ∀ ⦃e'⦄, e' ∈ G.edgeSet → e' ≠ e → Disjoint (e : Set V) (e' : Set V) := by
  simp only [isIsolatedEdge_iff, Set.disjoint_left, SetLike.mem_coe]

/-- Endpoint characterization of `SimpleGraph.IsIsolatedEdge`: an unordered pair `s(u, v)` is an
isolated edge of `G` iff `G.Adj u v` and `u` and `v` have no other neighbors besides each other. -/
theorem isIsolatedEdge_mk_iff {G : SimpleGraph V} {u v : V} :
    G.IsIsolatedEdge s(u, v) ↔
      G.Adj u v ∧ (∀ w, G.Adj u w → w = v) ∧ ∀ w, G.Adj v w → w = u := by
  refine ⟨fun ⟨huv, hiso⟩ ↦ ⟨huv, fun w huw ↦ ?_, fun w hvw ↦ ?_⟩, ?_⟩
  · by_contra hne
    have hne_edge : s(u, w) ≠ s(u, v) := fun heq ↦ hne (Sym2.congr_right.mp heq)
    exact hiso huw hne_edge (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u w)
  · by_contra hne
    have hne_edge : s(v, w) ≠ s(u, v) := fun heq ↦
      hne (Sym2.congr_right.mp (heq.trans Sym2.eq_swap))
    exact hiso hvw hne_edge (Sym2.mem_mk_right u v) (Sym2.mem_mk_left v w)
  · rintro ⟨huv, hu, hv⟩
    refine ⟨huv, fun e' he' hne x hx hx' ↦ ?_⟩
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he'
      simp only [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
      · exact hne (congrArg (s(x, ·)) (hu b hab))
      · exact hne ((congrArg (s(·, x)) (hu a hab.symm)).trans Sym2.eq_swap)
      · exact hne ((congrArg (s(x, ·)) (hv b hab)).trans Sym2.eq_swap)
      · exact hne (congrArg (s(·, x)) (hv a hab.symm))

/-- An edgeless graph `⊥` has no isolated edges. -/
@[simp]
theorem not_isIsolatedEdge_bot (e : Sym2 V) : ¬ (⊥ : SimpleGraph V).IsIsolatedEdge e :=
  fun h ↦ by simp [isIsolatedEdge_iff] at h

/-- Every isolated edge belongs to `G.edgeSet`. -/
theorem IsIsolatedEdge.mem_edgeSet {G : SimpleGraph V} {e : Sym2 V} (h : G.IsIsolatedEdge e) :
    e ∈ G.edgeSet :=
  h.1

/-- An isolated edge is set-disjoint from every other edge of `G`. -/
theorem IsIsolatedEdge.disjoint {G : SimpleGraph V} {e e' : Sym2 V} (h : G.IsIsolatedEdge e)
    (he' : e' ∈ G.edgeSet) (hne : e' ≠ e) : Disjoint (e : Set V) (e' : Set V) :=
  (isIsolatedEdge_iff_disjoint.mp h).2 he' hne

/-- An isolated edge shares no vertices with any other edge of `G`. -/
theorem IsIsolatedEdge.notMem_of_ne {G : SimpleGraph V} {e e' : Sym2 V} (h : G.IsIsolatedEdge e)
    (he' : e' ∈ G.edgeSet) (hne : e' ≠ e) {v : V} (hv : v ∈ e) : v ∉ e' :=
  h.2 he' hne hv

/-- Both endpoints of an isolated edge have degree `1` in `G`. -/
theorem IsIsolatedEdge.degree_eq_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (h : G.IsIsolatedEdge s(u, v)) : G.degree u = 1 ∧ G.degree v = 1 := by
  obtain ⟨huv, hu, hv⟩ := isIsolatedEdge_mk_iff.mp h
  have hnu : G.neighborFinset u = {v} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨hu w, fun hw ↦ hw ▸ huv⟩
  have hnv : G.neighborFinset v = {u} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨hv w, fun hw ↦ hw ▸ huv.symm⟩
  simp [← card_neighborFinset_eq_degree, hnu, hnv]

/-- For an edge `G.Adj u v`, `s(u, v)` is isolated iff `G.degree u ≤ 1` and `G.degree v ≤ 1`. -/
theorem isIsolatedEdge_mk_iff_degree_le_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    G.IsIsolatedEdge s(u, v) ↔ G.degree u ≤ 1 ∧ G.degree v ≤ 1 := by
  refine ⟨fun h ↦ let hd := h.degree_eq_one; ⟨hd.1.le, hd.2.le⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  classical
  rw [isIsolatedEdge_mk_iff]
  refine ⟨huv, fun w huw ↦ ?_, fun w hvw ↦ ?_⟩
  · by_contra hne
    have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa [mem_neighborFinset]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne), card_neighborFinset_eq_degree] at hcard
    omega
  · by_contra hne
    have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset] at hx ⊢
      rcases hx with rfl | rfl
      · exact huv.symm
      · exact hvw
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne), card_neighborFinset_eq_degree] at hcard
    omega

/-- Graph isomorphisms preserve and reflect isolated edges. -/
theorem Iso.isIsolatedEdge_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {e : Sym2 V} : H.IsIsolatedEdge (e.map φ) ↔ G.IsIsolatedEdge e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.map_mk, isIsolatedEdge_mk_iff, φ.map_adj_iff]
    refine ⟨fun ⟨huv, hu, hv⟩ ↦ ⟨huv, fun w hw ↦ ?_, fun w hw ↦ ?_⟩,
      fun ⟨huv, hu, hv⟩ ↦ ⟨huv, fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
    · exact φ.injective (hu (φ w) (φ.map_adj_iff.mpr hw))
    · exact φ.injective (hv (φ w) (φ.map_adj_iff.mpr hw))
    · rw [← φ.apply_symm_apply w]
      exact congrArg φ (hu (φ.symm w) (by simpa using φ.symm.map_adj_iff.mpr hw))
    · rw [← φ.apply_symm_apply w]
      exact congrArg φ (hv (φ.symm w) (by simpa using φ.symm.map_adj_iff.mpr hw))

/-- A simple graph `G` *has no isolated edges* if no edge in `G.edgeSet` is isolated. -/
@[expose]
def NoIsolatedEdges (G : SimpleGraph V) : Prop :=
  ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ¬ G.IsIsolatedEdge e

/-- Definitional expansion of `SimpleGraph.NoIsolatedEdges`. -/
theorem noIsolatedEdges_def (G : SimpleGraph V) :
    G.NoIsolatedEdges = ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ¬ G.IsIsolatedEdge e :=
  rfl

/-- Logical characterization of `SimpleGraph.NoIsolatedEdges`. -/
@[grind =]
theorem noIsolatedEdges_iff {G : SimpleGraph V} :
    G.NoIsolatedEdges ↔ ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ¬ G.IsIsolatedEdge e :=
  Iff.rfl

/-- Every edge of a graph with no isolated edges is not isolated. -/
theorem NoIsolatedEdges.not_isIsolatedEdge {G : SimpleGraph V} (h : G.NoIsolatedEdges)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ¬ G.IsIsolatedEdge e :=
  h he

/-- Every edge in a graph with no isolated edges shares a vertex with a distinct edge of `G`. -/
theorem NoIsolatedEdges.exists_ne_not_disjoint {G : SimpleGraph V} (h : G.NoIsolatedEdges)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ e' ∈ G.edgeSet, e' ≠ e ∧ ∃ v : V, v ∈ e ∧ v ∈ e' := by
  have hnot := h he
  rw [isIsolatedEdge_iff] at hnot
  push Not at hnot
  exact hnot he

/-- The edgeless graph `⊥` vacuously has no isolated edges. -/
@[simp]
theorem noIsolatedEdges_bot : (⊥ : SimpleGraph V).NoIsolatedEdges := by
  intro e he
  simp at he

/-- A finite simple graph `G` has no isolated edges if and only if
`2 ≤ G.degree u ∨ 2 ≤ G.degree v` for every edge `G.Adj u v`. -/
theorem noIsolatedEdges_iff_forall_adj_two_le_degree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] :
    G.NoIsolatedEdges ↔ ∀ ⦃u v : V⦄, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v := by
  rw [noIsolatedEdges_iff]
  constructor
  · intro h u v huv
    have hnot := h (show s(u, v) ∈ G.edgeSet from huv)
    rw [isIsolatedEdge_mk_iff_degree_le_one huv] at hnot
    omega
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      change G.Adj u v at he
      rw [isIsolatedEdge_mk_iff_degree_le_one he]
      have hd := h he
      omega

/-- A finite simple graph `G` has no isolated edges if and only if
`2 ≤ max (G.degree u) (G.degree v)` for every edge `G.Adj u v`. -/
theorem noIsolatedEdges_iff_forall_adj_two_le_max_degree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] :
    G.NoIsolatedEdges ↔ ∀ ⦃u v : V⦄, G.Adj u v → 2 ≤ max (G.degree u) (G.degree v) := by
  rw [noIsolatedEdges_iff_forall_adj_two_le_degree]
  simp only [le_max_iff]

/-- Any finite simple graph in which every vertex has degree at least `2` has no isolated edges. -/
theorem noIsolatedEdges_of_forall_two_le_degree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) : G.NoIsolatedEdges :=
  noIsolatedEdges_iff_forall_adj_two_le_degree.mpr fun u _ _ ↦ Or.inl (hdeg u)

/-- A complete graph `⊤` on at least `3` vertices has no isolated edges. -/
theorem noIsolatedEdges_top_of_three_le_card [Fintype V] (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).NoIsolatedEdges := by
  classical
  refine noIsolatedEdges_of_forall_two_le_degree fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl, Finset.card_singleton]
  omega

/-- Graph isomorphisms preserve and reflect `SimpleGraph.NoIsolatedEdges`. -/
theorem Iso.noIsolatedEdges_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    H.NoIsolatedEdges ↔ G.NoIsolatedEdges := by
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · rw [← φ.isIsolatedEdge_iff]
    refine h ?_
    induction e using Sym2.ind with
    | _ u v => exact φ.map_adj_iff.mpr he
  · induction e using Sym2.ind with
    | _ u v =>
      have hnot := h (show s(φ.symm u, φ.symm v) ∈ G.edgeSet from φ.symm.map_adj_iff.mpr he)
      rw [← φ.isIsolatedEdge_iff] at hnot
      simpa using hnot

end IsolatedEdges

/-! ### 2. Punctured Metric Balls -/

section PuncturedBallFinset

variable {V W : Type*} [Fintype V]

/-- The finite punctured closed metric ball
$B_r^\circ(u) = B_r(u) \setminus \{u\} = \{w \in V \mid 1 \le \mathrm{edist}_G(u, w) \le r\}$
of radius `r : ℕ` centered at `u : V` in a finite simple graph `G : SimpleGraph V`. -/
@[expose]
noncomputable def puncturedBallFinset (G : SimpleGraph V) (u : V) (r : ℕ) : Finset V := by
  classical exact (G.closedBallFinset u r).erase u

/-- Definitional expansion of `SimpleGraph.puncturedBallFinset`. -/
theorem puncturedBallFinset_def (G : SimpleGraph V) (u : V) (r : ℕ) :
    G.puncturedBallFinset u r = by classical exact (G.closedBallFinset u r).erase u :=
  rfl

/-- A vertex `w` belongs to `G.puncturedBallFinset u r` iff `w ≠ u` and `G.edist u w ≤ r`. -/
@[simp, grind =]
theorem mem_puncturedBallFinset {G : SimpleGraph V} {u w : V} {r : ℕ} :
    w ∈ G.puncturedBallFinset u r ↔ w ≠ u ∧ G.edist u w ≤ r := by
  classical simp [puncturedBallFinset]

/-- Extended-distance characterization of `SimpleGraph.puncturedBallFinset`:
`w ∈ G.puncturedBallFinset u r` iff `1 ≤ G.edist u w` and `G.edist u w ≤ r`. -/
theorem mem_puncturedBallFinset_iff_one_le_edist {G : SimpleGraph V} {u w : V} {r : ℕ} :
    w ∈ G.puncturedBallFinset u r ↔ 1 ≤ G.edist u w ∧ G.edist u w ≤ r := by
  simp only [mem_puncturedBallFinset, Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq]
  rw [edist_eq_zero_iff, eq_comm]

/-- When `w` is reachable from `u` in `G`, membership in `G.puncturedBallFinset u r` is
equivalent to `1 ≤ G.dist u w ∧ G.dist u w ≤ r`. -/
theorem Reachable.mem_puncturedBallFinset_iff {G : SimpleGraph V} {u w : V}
    (hr : G.Reachable u w) {r : ℕ} :
    w ∈ G.puncturedBallFinset u r ↔ 1 ≤ G.dist u w ∧ G.dist u w ≤ r := by
  rw [mem_puncturedBallFinset_iff_one_le_edist, ← hr.coe_dist_eq_edist, ← Nat.cast_one,
    Nat.cast_le, Nat.cast_le]

/-- No vertex belongs to its own punctured ball. -/
theorem notMem_puncturedBallFinset_self (G : SimpleGraph V) (u : V) (r : ℕ) :
    u ∉ G.puncturedBallFinset u r := by
  simp

/-- The punctured ball is contained in the closed ball of the same radius. -/
theorem puncturedBallFinset_subset_closedBallFinset (G : SimpleGraph V) (u : V) (r : ℕ) :
    G.puncturedBallFinset u r ⊆ G.closedBallFinset u r := by
  intro w hw
  exact mem_closedBallFinset.mpr (mem_puncturedBallFinset.mp hw).2

/-- Inserting the center `u` into `G.puncturedBallFinset u r` recovers `G.closedBallFinset u r`. -/
theorem insert_puncturedBallFinset [DecidableEq V] (G : SimpleGraph V) (u : V) (r : ℕ) :
    insert u (G.puncturedBallFinset u r) = G.closedBallFinset u r := by
  ext w
  simp only [Finset.mem_insert, mem_puncturedBallFinset, mem_closedBallFinset]
  by_cases hwu : w = u
  · subst hwu; simp
  · simp [hwu]

/-- Cardinality decomposition $|B_r(u)| = |B_r^\circ(u)| + 1$. -/
theorem card_closedBallFinset_eq_card_puncturedBallFinset_add_one (G : SimpleGraph V) (u : V)
    (r : ℕ) : (G.closedBallFinset u r).card = (G.puncturedBallFinset u r).card + 1 := by
  classical
  rw [← G.insert_puncturedBallFinset u r, Finset.card_insert_of_notMem (by simp)]

/-- Cardinality bound $|B_r^\circ(u)| \le |B_r(u)|$. -/
theorem card_puncturedBallFinset_le_card_closedBallFinset (G : SimpleGraph V) (u : V) (r : ℕ) :
    (G.puncturedBallFinset u r).card ≤ (G.closedBallFinset u r).card := by
  rw [G.card_closedBallFinset_eq_card_puncturedBallFinset_add_one u r]
  exact Nat.le_succ _

/-- The punctured ball of radius `0` is empty. -/
@[simp]
theorem puncturedBallFinset_zero (G : SimpleGraph V) (u : V) : G.puncturedBallFinset u 0 = ∅ := by
  ext w
  simp only [mem_puncturedBallFinset, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    Finset.notMem_empty, iff_false, not_and]
  intro hne heq
  exact absurd heq.symm hne

/-- The punctured ball of radius `0` has cardinality `0`. -/
theorem card_puncturedBallFinset_zero (G : SimpleGraph V) (u : V) :
    (G.puncturedBallFinset u 0).card = 0 := by
  simp

/-- The punctured ball of radius `1` around `u` equals `G.neighborFinset u`. -/
@[simp]
theorem puncturedBallFinset_one (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.puncturedBallFinset u 1 = G.neighborFinset u := by
  ext w
  simp only [mem_puncturedBallFinset, Nat.cast_one, edist_le_one_iff_adj_or_eq,
    mem_neighborFinset]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right (Ne.symm hne), fun hadj ↦ ⟨hadj.ne.symm, Or.inl hadj⟩⟩

/-- The punctured ball of radius `1` around `u` has cardinality `G.degree u`. -/
theorem card_puncturedBallFinset_one (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.puncturedBallFinset u 1).card = G.degree u := by
  rw [puncturedBallFinset_one, card_neighborFinset_eq_degree]

/-- Punctured balls are monotone with respect to the radius. -/
@[gcongr]
theorem puncturedBallFinset_mono {G : SimpleGraph V} {u : V} {r₁ r₂ : ℕ} (hk : r₁ ≤ r₂) :
    G.puncturedBallFinset u r₁ ⊆ G.puncturedBallFinset u r₂ := by
  intro w hw
  rw [mem_puncturedBallFinset] at hw ⊢
  exact ⟨hw.1, hw.2.trans (Nat.cast_le.mpr hk)⟩

/-- Punctured-ball cardinalities are monotone with respect to the radius. -/
theorem card_puncturedBallFinset_mono {G : SimpleGraph V} {u : V} {r₁ r₂ : ℕ} (hk : r₁ ≤ r₂) :
    (G.puncturedBallFinset u r₁).card ≤ (G.puncturedBallFinset u r₂).card :=
  Finset.card_le_card (puncturedBallFinset_mono hk)

/-- Adding edges to a simple graph enlarges punctured metric balls. -/
@[gcongr]
theorem puncturedBallFinset_mono_graph {G G' : SimpleGraph V} {u : V} {r : ℕ} (h : G ≤ G') :
    G.puncturedBallFinset u r ⊆ G'.puncturedBallFinset u r := by
  intro w hw
  rw [mem_puncturedBallFinset] at hw ⊢
  exact ⟨hw.1, (edist_anti h).trans hw.2⟩

/-- On the edgeless graph `⊥`, every punctured ball is empty. -/
@[simp]
theorem puncturedBallFinset_bot (u : V) (r : ℕ) :
    (⊥ : SimpleGraph V).puncturedBallFinset u r = ∅ := by
  ext w
  simp only [mem_puncturedBallFinset, Finset.notMem_empty, iff_false, not_and]
  intro hne
  simp [edist_bot_of_ne hne.symm]

/-- On the complete graph `⊤`, every punctured ball of positive radius is `Finset.univ.erase u`. -/
theorem puncturedBallFinset_top_of_pos [DecidableEq V] (u : V) {r : ℕ} (hr : 0 < r) :
    (⊤ : SimpleGraph V).puncturedBallFinset u r = Finset.univ.erase u := by
  ext w
  by_cases hwu : w = u
  · simp [hwu]
  · simp only [mem_puncturedBallFinset, ne_eq, hwu, not_false_eq_true, true_and,
      Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    rw [edist_top_of_ne (Ne.symm hwu)]
    exact_mod_cast hr

/-- If `1 ≤ r` and `1 ≤ G.degree u`, then `0 < (G.puncturedBallFinset u r).card`. -/
theorem card_puncturedBallFinset_pos_of_pos_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {r : ℕ} (hr : 1 ≤ r) (hdeg : 1 ≤ G.degree u) :
    0 < (G.puncturedBallFinset u r).card := by
  have h1 : G.degree u ≤ (G.puncturedBallFinset u r).card := by
    rw [← G.card_puncturedBallFinset_one u]
    exact card_puncturedBallFinset_mono hr
  omega

/-- The coercion of `G.closedBallFinset u r` to `Set V` equals `G.metricBall u r`. -/
@[simp, norm_cast]
theorem coe_closedBallFinset_eq_metricBall (G : SimpleGraph V) (u : V) (r : ℕ) :
    (G.closedBallFinset u r : Set V) = G.metricBall u r := by
  ext w
  simp [mem_closedBallFinset, mem_metricBall_iff]

/-- The cardinality of `G.closedBallFinset u r` equals `(G.metricBall u r).ncard`. -/
theorem card_closedBallFinset_eq_ncard_metricBall (G : SimpleGraph V) (u : V) (r : ℕ) :
    (G.closedBallFinset u r).card = (G.metricBall u r).ncard := by
  rw [← coe_closedBallFinset_eq_metricBall, Set.ncard_coe_finset]

/-- The coercion of `G.puncturedBallFinset u r` to `Set V` equals `G.metricBall u r \ {u}`. -/
theorem coe_puncturedBallFinset_eq_metricBall_sdiff (G : SimpleGraph V) (u : V) (r : ℕ) :
    (G.puncturedBallFinset u r : Set V) = G.metricBall u r \ {u} := by
  ext w
  simp [mem_puncturedBallFinset, mem_metricBall_iff]
  tauto

/-- The coercion of `G.puncturedBallFinset u r` equals `{w | 0 < G.edist u w ∧ G.edist u w ≤ r}`. -/
theorem coe_puncturedBallFinset_eq_setOf_pos_edist (G : SimpleGraph V) (u : V) (r : ℕ) :
    (G.puncturedBallFinset u r : Set V) = {w : V | 0 < G.edist u w ∧ G.edist u w ≤ r} := by
  ext w
  simp [mem_puncturedBallFinset, pos_iff_ne_zero, ne_eq]
  tauto

/-- The cardinality of `G.puncturedBallFinset u r` equals the `Set.ncard` of
`{w : V | 0 < G.edist u w ∧ G.edist u w ≤ r}`. -/
theorem card_puncturedBallFinset_eq_ncard_setOf_pos_edist (G : SimpleGraph V) (u : V) (r : ℕ) :
    (G.puncturedBallFinset u r).card =
      ({w : V | 0 < G.edist u w ∧ G.edist u w ≤ r} : Set V).ncard := by
  rw [← coe_puncturedBallFinset_eq_setOf_pos_edist, Set.ncard_coe_finset]

section Iso

variable [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve and reflect membership in punctured metric balls. -/
theorem Iso.mem_puncturedBallFinset_iff (φ : G ≃g H) {u w : V} {r : ℕ} :
    φ w ∈ H.puncturedBallFinset (φ u) r ↔ w ∈ G.puncturedBallFinset u r := by
  simp [φ.injective.eq_iff]

/-- A graph isomorphism maps `G.puncturedBallFinset u r` onto `H.puncturedBallFinset (φ u) r`. -/
theorem Iso.puncturedBallFinset_map (φ : G ≃g H) (u : V) (r : ℕ) :
    (G.puncturedBallFinset u r).map φ.toEquiv.toEmbedding = H.puncturedBallFinset (φ u) r := by
  ext y
  rw [Finset.mem_map]
  refine ⟨?_, fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
  · rintro ⟨z, hz, rfl⟩
    exact φ.mem_puncturedBallFinset_iff.mpr hz
  · rwa [← φ.mem_puncturedBallFinset_iff, φ.apply_symm_apply]

/-- Graph isomorphisms preserve punctured-ball cardinalities. -/
@[simp]
theorem Iso.card_puncturedBallFinset (φ : G ≃g H) (u : V) (r : ℕ) :
    (H.puncturedBallFinset (φ u) r).card = (G.puncturedBallFinset u r).card := by
  rw [← φ.puncturedBallFinset_map, Finset.card_map]

end Iso

end PuncturedBallFinset

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- On `SimpleGraph.pathGraph 3`, `d(1) = 2`, so `pathGraph 3` has no isolated edges. -/
theorem noIsolatedEdges_pathGraph_three : (pathGraph 3).NoIsolatedEdges := by
  rw [noIsolatedEdges_iff_forall_adj_two_le_degree]
  decide

/-- On `SimpleGraph.pathGraph 2`, the unique edge `s(0, 1)` is isolated. -/
theorem isIsolatedEdge_pathGraph_two : (pathGraph 2).IsIsolatedEdge s(0, 1) := by
  rw [isIsolatedEdge_mk_iff_degree_le_one (by decide)]
  decide

/-- On `SimpleGraph.pathGraph 2`, `SimpleGraph.NoIsolatedEdges` fails. -/
theorem not_noIsolatedEdges_pathGraph_two : ¬ (pathGraph 2).NoIsolatedEdges :=
  fun h ↦ h (show s((0 : Fin 2), 1) ∈ (pathGraph 2).edgeSet by decide) isIsolatedEdge_pathGraph_two

end Witnesses

end SimpleGraph
