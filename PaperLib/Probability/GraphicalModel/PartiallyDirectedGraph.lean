module

public import PaperLib.Combinatorics.MixedGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Probability.GraphicalModel.DSeparation

/-!
# Partially Directed Acyclic Graphs, Chain Graphs, and Consistent DAG Extensions

This module develops the structural theory of partially directed acyclic graphs (PDAGs),
Lauritzen–Wermuth–Frydenberg chain graphs, consistent DAG extensions (`MixedGraph.Represents`),
and edge orientation on `MixedGraph V`:

1. **PDAGs, partially directed cycles, and chain graphs (`def:gm-pdag-chain`)**:
   - `MixedGraph.directedDigraph`, `MixedGraph.IsPDAG`, `MixedGraph.HasPartiallyDirectedCycle`,
     and `MixedGraph.IsChainGraph` (`G.IsPDAG ∧ ¬ G.HasPartiallyDirectedCycle`).
   - `MixedGraph.IsPDAG.of_not_hasPartiallyDirectedCycle`,
     `MixedGraph.IsChainGraph.not_arc_of_digon_reachable`.
2. **Consistent DAG extensions and arc orientation (`def:gm-pdag-represents`)**:
   - `MixedGraph.IsVStructure`, `MixedGraph.Represents`, and `MixedGraph.orientArc`.
   - `MixedGraph.Represents.isImmorality_iff`, `MixedGraph.Represents.orientArc`.
3. **Chordality of chain-graph components (`lem:gm-pdag-chordal`)**:
   - `MixedGraph.IsChainGraph.digon_isChordal_of_forall_isImmorality`: absence of partially
     directed cycles forces `G.digon.IsChordal` whenever a consistent DAG extension directs every
     immorality in `G`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `MixedGraph.directedDigraph`, `MixedGraph.IsPDAG`, `MixedGraph.HasPartiallyDirectedCycle`,
  `MixedGraph.IsChainGraph`, `MixedGraph.IsPDAG.of_not_hasPartiallyDirectedCycle`,
  `MixedGraph.IsChainGraph.not_arc_of_digon_reachable`
- `MixedGraph.IsVStructure`, `MixedGraph.Represents`, `MixedGraph.Represents.isImmorality_iff`,
  `MixedGraph.orientArc`, `MixedGraph.Represents.orientArc`
- `MixedGraph.IsChainGraph.digon_isChordal_of_forall_isImmorality`

## References

* Christine W. Bang, Vanessa Didelez, *Do we become wiser with time? On causal equivalence with
  tiered background knowledge*, arXiv:2306.01638 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace MixedGraph

section PDAGAndChainGraph
variable {V : Type*}

/-- The directed subgraph `G_d` of a mixed graph `G`, retaining only its oriented arcs `G.arc`. -/
def directedDigraph (G : MixedGraph V) : Digraph V where
  Adj := G.arc

/-- Definitional unfolding of `MixedGraph.directedDigraph`. -/
lemma directedDigraph_def (G : MixedGraph V) : G.directedDigraph = ⟨G.arc⟩ := by
  with_unfolding_all rfl

/-- Adjacency characterization for `MixedGraph.directedDigraph`. -/
@[simp, grind =] theorem directedDigraph_adj (G : MixedGraph V) (u v : V) :
    G.directedDigraph.Adj u v ↔ G.arc u v := by
  rw [directedDigraph_def]

/-- A mixed graph `G` is a **partially directed acyclic graph (PDAG)** if its directed part
`G.directedDigraph` is acyclic. -/
def IsPDAG (G : MixedGraph V) : Prop :=
  G.directedDigraph.IsAcyclic

/-- Definitional unfolding of `MixedGraph.IsPDAG`. -/
lemma isPDAG_def (G : MixedGraph V) : G.IsPDAG = G.directedDigraph.IsAcyclic := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsPDAG`. -/
@[simp, grind =] theorem isPDAG_iff {G : MixedGraph V} :
    G.IsPDAG ↔ G.directedDigraph.IsAcyclic := by
  rw [isPDAG_def]

/-- A mixed graph `G` contains a **partially directed cycle** if some oriented arc `u → v` closes
into a cycle along undirected or forward-directed edges of `G.toDigraph`. -/
def HasPartiallyDirectedCycle (G : MixedGraph V) : Prop :=
  ∃ u v : V, G.arc u v ∧ ReflTransGen G.toDigraph.Adj v u

/-- Definitional unfolding of `MixedGraph.HasPartiallyDirectedCycle`. -/
lemma hasPartiallyDirectedCycle_def (G : MixedGraph V) :
    G.HasPartiallyDirectedCycle = (∃ u v : V, G.arc u v ∧ ReflTransGen G.toDigraph.Adj v u) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.HasPartiallyDirectedCycle`. -/
@[simp, grind =] theorem hasPartiallyDirectedCycle_iff {G : MixedGraph V} :
    G.HasPartiallyDirectedCycle ↔ ∃ u v : V, G.arc u v ∧ ReflTransGen G.toDigraph.Adj v u := by
  rw [hasPartiallyDirectedCycle_def]

/-- Every mixed graph without partially directed cycles is a PDAG. -/
theorem IsPDAG.of_not_hasPartiallyDirectedCycle {G : MixedGraph V}
    (h : ¬ G.HasPartiallyDirectedCycle) : G.IsPDAG := by
  rw [isPDAG_iff, Digraph.isAcyclic_iff]
  intro v hvv
  obtain ⟨u, huv, hvu⟩ := TransGen.head'_iff.mp hvv
  have hvu' : ReflTransGen G.toDigraph.Adj u v :=
    ReflTransGen.mono (fun _ _ hadj ↦ toDigraph_adj G _ _ |>.mpr (.inr hadj)) u v hvu
  exact h ⟨v, u, huv, hvu'⟩

/-- A mixed graph `G` is a **(Lauritzen–Wermuth–Frydenberg) chain graph** if it is a PDAG with no
partially directed cycles. -/
def IsChainGraph (G : MixedGraph V) : Prop :=
  G.IsPDAG ∧ ¬ G.HasPartiallyDirectedCycle

/-- Definitional unfolding of `MixedGraph.IsChainGraph`. -/
lemma isChainGraph_def (G : MixedGraph V) :
    G.IsChainGraph = (G.IsPDAG ∧ ¬ G.HasPartiallyDirectedCycle) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsChainGraph`. -/
@[simp, grind =] theorem isChainGraph_iff {G : MixedGraph V} :
    G.IsChainGraph ↔ G.IsPDAG ∧ ¬ G.HasPartiallyDirectedCycle := by
  rw [isChainGraph_def]

/-- A chain graph is a PDAG. -/
theorem IsChainGraph.isPDAG {G : MixedGraph V} (h : G.IsChainGraph) : G.IsPDAG := h.1

/-- A chain graph has no partially directed cycles. -/
theorem IsChainGraph.not_hasPartiallyDirectedCycle {G : MixedGraph V} (h : G.IsChainGraph) :
    ¬ G.HasPartiallyDirectedCycle := h.2

/-- A mixed graph with no partially directed cycles is a chain graph. -/
theorem isChainGraph_of_not_hasPartiallyDirectedCycle {G : MixedGraph V}
    (h : ¬ G.HasPartiallyDirectedCycle) : G.IsChainGraph :=
  ⟨IsPDAG.of_not_hasPartiallyDirectedCycle h, h⟩

/-- In a chain graph `G`, no oriented arc can connect two vertices in the same connected component
of `G.digon`. -/
theorem IsChainGraph.not_arc_of_digon_reachable {G : MixedGraph V} (h : G.IsChainGraph)
    {u v : V} (hreach : G.digon.Reachable u v) : ¬ G.arc u v := by
  intro harc
  obtain ⟨p⟩ := hreach.symm
  have hto : ReflTransGen G.toDigraph.Adj v u := by
    clear hreach harc
    induction p with
    | nil => exact .refl
    | @cons _ w _ hadj _ ih =>
      exact .head (toDigraph_adj G _ _ |>.mpr (.inl hadj)) ih
  exact h.2 ⟨u, v, harc, hto⟩

/-- Every chain graph `G` whose DAG extension `D` directs all immoralities inside `G` has chordal
undirected subgraph `G.digon`. -/
theorem IsChainGraph.digon_isChordal_of_forall_isImmorality {G : MixedGraph V}
    (hchain : G.IsChainGraph) {D : Digraph V} (hD : D.IsAcyclic)
    (hsk : D.toSimpleGraphInclusive = G.underlyingGraph)
    (himm : ∀ a b c : V, D.IsImmorality a b c → G.arc a b ∧ G.arc c b) :
    G.digon.IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 + 2 := ⟨m - 4, by omega⟩
  let S : Set V := Set.range f
  have hSfin : Finite S := (Set.finite_range f).to_subtype
  have hSne : Nonempty S := ⟨⟨f 0, 0, rfl⟩⟩
  obtain ⟨⟨s, i, his⟩, hs_sink⟩ := (hD.induce S).exists_isSink
  have hadj_prev : (SimpleGraph.cycleGraph (k + 2 + 2)).Adj (i - 1) i := by
    rw [SimpleGraph.cycleGraph_adj]
    exact .inr (sub_sub_cancel i 1)
  have hadj_next : (SimpleGraph.cycleGraph (k + 2 + 2)).Adj (i + 1) i := by
    rw [SimpleGraph.cycleGraph_adj]
    exact .inl (add_sub_cancel_left i 1)
  have hne_pn : i - 1 ≠ i + 1 := by
    intro heq
    have h2 : (2 : Fin (k + 2 + 2)) = 0 := by
      calc (2 : Fin (k + 2 + 2)) = (i + 1) - (i - 1) := by abel
        _ = 0 := sub_eq_zero.mpr heq.symm
    have h2v := congrArg Fin.val h2
    rw [Fin.coe_ofNat_eq_mod, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h2v
    omega
  have hnadj_pn : ¬ (SimpleGraph.cycleGraph (k + 2 + 2)).Adj (i - 1) (i + 1) := by
    rw [SimpleGraph.cycleGraph_adj]
    have hsub1 : (i - 1) - (i + 1) = (-2 : Fin (k + 2 + 2)) := by abel
    have hsub2 : (i + 1) - (i - 1) = (2 : Fin (k + 2 + 2)) := by abel
    rw [hsub1, hsub2]
    rintro (h | h)
    · have h3 : ((1 : Fin (k + 2 + 2)) + 2).val = 0 := by
        rw [← h, neg_add_cancel, Fin.val_zero]
      rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod] at h3
      have h1m : (1 : ℕ) % (k + 2 + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      have h2m : (2 : ℕ) % (k + 2 + 2) = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [h1m, h2m] at h3
      rw [Nat.mod_eq_of_lt (by omega)] at h3
      omega
    · have h2v := congrArg Fin.val h
      rw [Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod] at h2v
      have h1m : (1 : ℕ) % (k + 2 + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      have h2m : (2 : ℕ) % (k + 2 + 2) = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [h1m, h2m] at h2v
      omega
  have hf_prev : G.digon.Adj (f (i - 1)) s := by
    rw [← his]; exact (f.map_adj_iff).mpr hadj_prev
  have hf_next : G.digon.Adj (f (i + 1)) s := by
    rw [← his]; exact (f.map_adj_iff).mpr hadj_next
  have hreach_pn : G.digon.Reachable (f (i - 1)) (f (i + 1)) := by
    obtain ⟨w⟩ := SimpleGraph.preconnected_cycleGraph (n := k + 2 + 2) (i - 1) (i + 1)
    exact ⟨w.map f.toHom⟩
  have hnund_pn : ¬ G.underlyingGraph.Adj (f (i - 1)) (f (i + 1)) := by
    rw [G.underlyingGraph_adj]
    rintro (hd | harc | harc)
    · exact hnadj_pn ((f.map_adj_iff).mp hd)
    · exact hchain.not_arc_of_digon_reachable hreach_pn harc
    · exact hchain.not_arc_of_digon_reachable hreach_pn.symm harc
  have hnD_pn : ¬ D.Adj (f (i - 1)) (f (i + 1)) ∧ ¬ D.Adj (f (i + 1)) (f (i - 1)) := by
    have hsk_pn : ¬ D.toSimpleGraphInclusive.Adj (f (i - 1)) (f (i + 1)) := hsk ▸ hnund_pn
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hsk_pn
    exact ⟨fun h ↦ hsk_pn ⟨f.injective.ne hne_pn, .inl h⟩,
      fun h ↦ hsk_pn ⟨f.injective.ne hne_pn, .inr h⟩⟩
  have hD_prev : D.Adj (f (i - 1)) s := by
    have hsk_ps : D.toSimpleGraphInclusive.Adj (f (i - 1)) s :=
      hsk ▸ G.adj_underlyingGraph_of_digon hf_prev
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hsk_ps
    exact hsk_ps.2.resolve_right fun hs' ↦
      (hs_sink.not_adj ⟨f (i - 1), i - 1, rfl⟩) (Digraph.induce_adj.mpr hs')
  have hD_next : D.Adj (f (i + 1)) s := by
    have hsk_ns : D.toSimpleGraphInclusive.Adj (f (i + 1)) s :=
      hsk ▸ G.adj_underlyingGraph_of_digon hf_next
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hsk_ns
    exact hsk_ns.2.resolve_right fun hs' ↦
      (hs_sink.not_adj ⟨f (i + 1), i + 1, rfl⟩) (Digraph.induce_adj.mpr hs')
  have himm_pn : D.IsImmorality (f (i - 1)) s (f (i + 1)) :=
    ⟨f.injective.ne hne_pn, hD_prev, hD_next, hnD_pn.1, hnD_pn.2⟩
  exact G.disjoint_digon_arc hf_prev (himm _ _ _ himm_pn).1

/-- An unshielded collider triple `(u, w, v)` in a mixed graph `G`: `u ≠ v`, oriented arcs
`u → w ← v`, and no edge between `u` and `v` in `G.underlyingGraph`. -/
def IsVStructure (G : MixedGraph V) (u w v : V) : Prop :=
  u ≠ v ∧ G.arc u w ∧ G.arc v w ∧ ¬ G.underlyingGraph.Adj u v

/-- Definitional unfolding of `MixedGraph.IsVStructure`. -/
lemma isVStructure_def (G : MixedGraph V) (u w v : V) :
    G.IsVStructure u w v = (u ≠ v ∧ G.arc u w ∧ G.arc v w ∧ ¬ G.underlyingGraph.Adj u v) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsVStructure`. -/
@[simp, grind =] theorem isVStructure_iff {G : MixedGraph V} {u w v : V} :
    G.IsVStructure u w v ↔ u ≠ v ∧ G.arc u w ∧ G.arc v w ∧ ¬ G.underlyingGraph.Adj u v := by
  rw [isVStructure_def]

/-- Outer vertices of a v-structure `(u, w, v)` are distinct. -/
theorem IsVStructure.ne {G : MixedGraph V} {u w v : V} (h : G.IsVStructure u w v) : u ≠ v :=
  (isVStructure_iff.mp h).1

/-- Left arc `u → w` of a v-structure `(u, w, v)`. -/
theorem IsVStructure.arc_left {G : MixedGraph V} {u w v : V} (h : G.IsVStructure u w v) :
    G.arc u w :=
  (isVStructure_iff.mp h).2.1

/-- Right arc `v → w` of a v-structure `(u, w, v)`. -/
theorem IsVStructure.arc_right {G : MixedGraph V} {u w v : V} (h : G.IsVStructure u w v) :
    G.arc v w :=
  (isVStructure_iff.mp h).2.2.1

/-- Non-adjacency of outer vertices in a v-structure `(u, w, v)`. -/
theorem IsVStructure.not_adj {G : MixedGraph V} {u w v : V} (h : G.IsVStructure u w v) :
    ¬ G.underlyingGraph.Adj u v :=
  (isVStructure_iff.mp h).2.2.2

/-- A v-structure `(u, w, v)` is symmetric in `u` and `v`. -/
theorem IsVStructure.symm {G : MixedGraph V} {u w v : V} (h : G.IsVStructure u w v) :
    G.IsVStructure v w u :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun hadj ↦ h.2.2.2 hadj.symm⟩

/-- A digraph `D` is a **consistent DAG extension** of a mixed graph `G` (`G.Represents D`) if `D`
is acyclic, has skeleton `G.underlyingGraph`, preserves all oriented arcs of `G`, and introduces no
v-structures absent from `G`. -/
def Represents (G : MixedGraph V) (D : Digraph V) : Prop :=
  D.IsAcyclic ∧ D.toSimpleGraphInclusive = G.underlyingGraph ∧
    (∀ u v : V, G.arc u v → D.Adj u v) ∧
    (∀ u w v : V, D.IsImmorality u w v → G.IsVStructure u w v)

/-- Definitional unfolding of `MixedGraph.Represents`. -/
lemma represents_def (G : MixedGraph V) (D : Digraph V) :
    G.Represents D =
      (D.IsAcyclic ∧ D.toSimpleGraphInclusive = G.underlyingGraph ∧
        (∀ u v : V, G.arc u v → D.Adj u v) ∧
        (∀ u w v : V, D.IsImmorality u w v → G.IsVStructure u w v)) := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.Represents`. -/
@[simp, grind =] theorem represents_iff {G : MixedGraph V} {D : Digraph V} :
    G.Represents D ↔
      D.IsAcyclic ∧ D.toSimpleGraphInclusive = G.underlyingGraph ∧
        (∀ u v : V, G.arc u v → D.Adj u v) ∧
        (∀ u w v : V, D.IsImmorality u w v → G.IsVStructure u w v) := by
  rw [represents_def]

/-- Any DAG represented by `G` is acyclic. -/
theorem Represents.isAcyclic {G : MixedGraph V} {D : Digraph V} (h : G.Represents D) :
    D.IsAcyclic := h.1

/-- Any DAG represented by `G` has skeleton `G.underlyingGraph`. -/
theorem Represents.toSimpleGraphInclusive_eq {G : MixedGraph V} {D : Digraph V}
    (h : G.Represents D) : D.toSimpleGraphInclusive = G.underlyingGraph := h.2.1

/-- Any DAG represented by `G` contains every oriented arc of `G`. -/
theorem Represents.adj_of_arc {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {u v : V} (huv : G.arc u v) : D.Adj u v := h.2.2.1 u v huv

/-- An oriented arc `G.arc u v` excludes `D.Adj v u` in any consistent DAG extension `D`. -/
theorem Represents.not_adj_symm_of_arc {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {u v : V} (huv : G.arc u v) : ¬ D.Adj v u :=
  fun hvu ↦ h.isAcyclic.not_transGen_self u (.head (h.adj_of_arc huv) (.single hvu))

/-- Every digon `{u, v}` of `G` is oriented either `u → v` or `v → u` in any consistent DAG
extension `D`. -/
theorem Represents.adj_or_adj_of_digon {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {u v : V} (hd : G.digon.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  have hadj : D.toSimpleGraphInclusive.Adj u v :=
    h.toSimpleGraphInclusive_eq ▸ G.adj_underlyingGraph_of_digon hd
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
  exact hadj.2

/-- Every immorality of a DAG represented by `G` is already a v-structure of `G`. -/
theorem Represents.isVStructure_of_isImmorality {G : MixedGraph V} {D : Digraph V}
    (h : G.Represents D) {u w v : V} (himm : D.IsImmorality u w v) : G.IsVStructure u w v :=
  h.2.2.2 u w v himm

/-- In any DAG represented by `G`, immoralities coincide with v-structures of `G`. -/
theorem Represents.isImmorality_iff {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {u w v : V} : D.IsImmorality u w v ↔ G.IsVStructure u w v := by
  refine ⟨h.isVStructure_of_isImmorality, fun ⟨hne, huw, hvw, hnadj⟩ ↦ ?_⟩
  have hnuv : ¬ D.Adj u v := fun hadj ↦ hnadj (h.2.1 ▸ (by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨hne, .inl hadj⟩))
  have hnvu : ¬ D.Adj v u := fun hadj ↦ hnadj (h.2.1 ▸ (by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨hne, .inr hadj⟩))
  exact ⟨hne, h.adj_of_arc huw, h.adj_of_arc hvw, hnuv, hnvu⟩

/-- Orient the undirected edge `{u, v}` (when present in `G.digon`) into the directed arc
`u → v`, leaving `G` unchanged if `¬ G.digon.Adj u v`. -/
def orientArc (G : MixedGraph V) (u v : V) : MixedGraph V where
  digon :=
    ⟨fun a b ↦ G.digon.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)),
      ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩))⟩⟩,
      ⟨fun a h ↦ G.digon.loopless.irrefl a h.1⟩⟩
  arc a b := G.arc a b ∨ (G.digon.Adj u v ∧ a = u ∧ b = v)
  arc_asymm := by
    rintro a b (hab | ⟨huv, rfl, rfl⟩) (hba | ⟨huv', hbu, hav⟩)
    · exact G.arc_asymm hab hba
    · exact G.disjoint_digon_arc_symm huv' (hbu ▸ hav ▸ hab)
    · exact G.disjoint_digon_arc_symm huv hba
    · exact huv.ne hav
  disjoint_digon_arc := by
    rintro a b ⟨hd, hne⟩ (ha | ⟨_, rfl, rfl⟩)
    · exact G.disjoint_digon_arc hd ha
    · exact hne (.inl ⟨rfl, rfl⟩)

/-- Definitional unfolding of `MixedGraph.orientArc`. -/
lemma orientArc_def (G : MixedGraph V) (u v : V) :
    G.orientArc u v =
      ⟨⟨fun a b ↦ G.digon.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)),
        ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩))⟩⟩,
        ⟨fun a h ↦ G.digon.loopless.irrefl a h.1⟩⟩,
        fun a b ↦ G.arc a b ∨ (G.digon.Adj u v ∧ a = u ∧ b = v),
        by
          rintro a b (hab | ⟨huv, rfl, rfl⟩) (hba | ⟨huv', hbu, hav⟩)
          · exact G.arc_asymm hab hba
          · exact G.disjoint_digon_arc_symm huv' (hbu ▸ hav ▸ hab)
          · exact G.disjoint_digon_arc_symm huv hba
          · exact huv.ne hav,
        by
          rintro a b ⟨hd, hne⟩ (ha | ⟨_, rfl, rfl⟩)
          · exact G.disjoint_digon_arc hd ha
          · exact hne (.inl ⟨rfl, rfl⟩)⟩ := by
  with_unfolding_all rfl

/-- Digon adjacency in `G.orientArc u v`. -/
@[simp, grind =] theorem orientArc_digon_adj (G : MixedGraph V) (u v a b : V) :
    (G.orientArc u v).digon.Adj a b ↔ G.digon.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  rw [orientArc_def]

/-- Oriented arcs in `G.orientArc u v`. -/
@[simp, grind =] theorem orientArc_arc (G : MixedGraph V) (u v a b : V) :
    (G.orientArc u v).arc a b ↔ G.arc a b ∨ (G.digon.Adj u v ∧ a = u ∧ b = v) := by
  rw [orientArc_def]

/-- Orienting a single digon preserves the underlying simple graph `G.underlyingGraph`. -/
@[simp] theorem orientArc_underlyingGraph (G : MixedGraph V) (u v : V) :
    (G.orientArc u v).underlyingGraph = G.underlyingGraph := by
  ext a b
  simp only [underlyingGraph_adj, orientArc_digon_adj, orientArc_arc]
  constructor
  · rintro (⟨hd, _⟩ | (ha | ⟨huv, rfl, rfl⟩) | (ha | ⟨huv, rfl, rfl⟩))
    · exact .inl hd
    · exact .inr (.inl ha)
    · exact .inl huv
    · exact .inr (.inr ha)
    · exact .inl huv.symm
  · rintro (hd | ha | ha)
    · by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl (.inr ⟨hd, rfl, rfl⟩))
        · exact .inr (.inr (.inr ⟨hd.symm, rfl, rfl⟩))
      · exact .inl ⟨hd, h⟩
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inr (.inl ha))

/-- Orienting a pair not joined by a digon leaves `G` unchanged. -/
theorem orientArc_eq_self_of_not_digon {G : MixedGraph V} {u v : V} (h : ¬ G.digon.Adj u v) :
    G.orientArc u v = G := by
  ext a b
  · simp only [orientArc_digon_adj]
    refine ⟨And.left, fun hd ↦ ⟨hd, ?_⟩⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h hd
    · exact h hd.symm
  · simp only [orientArc_arc, h, false_and, or_false]

/-- Every oriented arc of `G` remains oriented in `G.orientArc u v`. -/
theorem arc_le_orientArc (G : MixedGraph V) (u v a b : V) (h : G.arc a b) :
    (G.orientArc u v).arc a b :=
  (orientArc_arc G u v a b).mpr (.inl h)

/-- Orienting an edge `u → v` consistent with a DAG extension `D` preserves representation of `D`.
-/
theorem Represents.orientArc {G : MixedGraph V} {D : Digraph V} (h : G.Represents D)
    {u v : V} (huv : D.Adj u v) : (G.orientArc u v).Represents D := by
  refine ⟨h.isAcyclic, by simp [h.toSimpleGraphInclusive_eq], ?_, ?_⟩
  · intro a b hab
    rcases (orientArc_arc G u v a b).mp hab with ha | ⟨_, rfl, rfl⟩
    · exact h.adj_of_arc ha
    · exact huv
  · intro a b c himm
    obtain ⟨hne, hab, hcb, hn⟩ := h.isVStructure_of_isImmorality himm
    exact ⟨hne, G.arc_le_orientArc u v a b hab, G.arc_le_orientArc u v c b hcb,
      by simpa [orientArc_underlyingGraph] using hn⟩

end PDAGAndChainGraph

end MixedGraph
