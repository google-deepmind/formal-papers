module

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.SimpleGraph.Chordal.DoublyLexical
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Strongly Chordal Graphs, Strong Elimination Orderings, and Farber's Duality Theorem

This module develops Farber's structural and duality theory of strongly chordal graphs on canonical
`SimpleGraph` carriers under standard Lean axioms (Farber 1983, *Discrete Math.* 43, 173–189;
Farber 1984, *SIAM J. Algebraic Discrete Methods* 5, 363–374; Brandstädt–Le–Spinrad 1999):

1. **Odd chords and strongly chordal graphs (`SimpleGraph.Walk.HasOddChord`,
   `SimpleGraph.IsStronglyChordal`)**: chordal graphs in which every simple even cycle of length at
   least `6` possesses an odd chord, together with parity and cycle-distance characterizations,
   induced-subgraph heredity, isomorphism invariance, and closure under disjoint sums.
2. **Simple vertices and simple/strong elimination orderings (`SimpleGraph.IsSimpleVertex`,
   `SimpleGraph.IsStrongElimination`)**: linear inclusion ordering of closed neighborhoods around a
   simple vertex, simpliciality of simple vertices, equivalence between the index and
   induced-subgraph formulations of successive simple-vertex elimination (note:
   `IsStrongElimination` formalizes Farber's simple elimination ordering without the extra
   index-monotonicity condition of a $\Gamma$-free strong elimination ordering, which characterizes
   the same class of strongly chordal graphs), and proof that every graph admitting such an
   ordering is strongly chordal.
3. **Farber's strong elimination characterization
   (`SimpleGraph.IsStronglyChordal.exists_isSimpleVertex`,
   `SimpleGraph.IsStronglyChordal.exists_isStrongElimination`,
   `SimpleGraph.isStronglyChordal_iff_exists_isStrongElimination`)**: if `G` is strongly chordal,
   its closed-neighborhood bipartite graph is chordal bipartite; applying Lubiw's doubly lexical
   $\Gamma$-free theorem yields a simple vertex in every nonempty finite strongly chordal graph and
   hence a strong elimination ordering.
4. **Farber's domination–packing duality
   (`SimpleGraph.IsStronglyChordal.subsetDominationNumber_eq_subsetPackingNumber`,
   `SimpleGraph.IsStronglyChordal.dominationNumber_eq_packingNumber`)**: every finite strongly
   chordal graph satisfies $\gamma(G, X) = \rho(G, X)$ for all $X \subseteq V$, and in particular
   $\gamma(G) = \rho(G)$.
5. **Bipartite split graphs and benchmark witnesses (`SimpleGraph.bipartiteSplit`,
   `SimpleGraph.sunGraphThree`)**: clique-completion along a vertex subset, strong chordality of the
   diamond graph `(cycleGraph 4).bipartiteSplit {0, 2}`, and the $3$-sun graph
   `(cycleGraph 6).bipartiteSplit {1, 3, 5}` separating chordal from strongly chordal graphs.

## Main declarations

- `SimpleGraph.Walk.HasOddChord`, `SimpleGraph.IsStronglyChordal`,
  `SimpleGraph.Embedding.isStronglyChordal`, `SimpleGraph.IsStronglyChordal.induce`,
  `SimpleGraph.Iso.isStronglyChordal_iff`, `SimpleGraph.IsStronglyChordal.sum`
- `SimpleGraph.IsSimpleVertex`, `SimpleGraph.IsSimpleVertex.isSimplicial`,
  `SimpleGraph.IsStrongElimination`, `SimpleGraph.IsStrongElimination.isPerfectElimination`,
  `SimpleGraph.IsStrongElimination.isStronglyChordal`
- `SimpleGraph.IsStronglyChordal.exists_isSimpleVertex`,
  `SimpleGraph.IsStronglyChordal.exists_isStrongElimination`,
  `SimpleGraph.isStronglyChordal_iff_exists_isStrongElimination`
- `SimpleGraph.IsStronglyChordal.subsetDominationNumber_eq_subsetPackingNumber`,
  `SimpleGraph.IsStronglyChordal.dominationNumber_eq_packingNumber`
- `SimpleGraph.bipartiteSplit`, `SimpleGraph.sunGraphThree`,
  `SimpleGraph.isChordal_sunGraphThree`, `SimpleGraph.not_isStronglyChordal_sunGraphThree`,
  `SimpleGraph.isStronglyChordal_diamond`

## References

* Ákos Dúcz, Anna Gujgiczer, *Domination and packing in graphs*, arXiv:2602.18402 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section StronglyChordalBasic

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A closed walk (in particular, a cycle) `p` in `G` has an odd chord if there exist vertex
positions `i < j < p.length` at odd index difference `Odd (j - i)` whose vertices are adjacent
in `G` via an edge not traversed by `p`. Because `p.getVert p.length = p.getVert 0` on closed
walks, restricting to `j < p.length` avoids duplicating the endpoint. -/
def Walk.HasOddChord {u v : V} (p : G.Walk u v) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < p.length ∧ Odd (j - i) ∧
    G.Adj (p.getVert i) (p.getVert j) ∧ s(p.getVert i, p.getVert j) ∉ p.edges

lemma Walk.hasOddChord_def {u v : V} (p : G.Walk u v) :
    p.HasOddChord =
      ∃ i j : ℕ, i < j ∧ j < p.length ∧ Odd (j - i) ∧
        G.Adj (p.getVert i) (p.getVert j) ∧ s(p.getVert i, p.getVert j) ∉ p.edges := by rfl

/-- Logical characterization of `SimpleGraph.Walk.HasOddChord`. -/
@[grind =]
theorem Walk.hasOddChord_iff {u v : V} {p : G.Walk u v} :
    p.HasOddChord ↔
      ∃ i j : ℕ, i < j ∧ j < p.length ∧ Odd (j - i) ∧
        G.Adj (p.getVert i) (p.getVert j) ∧ s(p.getVert i, p.getVert j) ∉ p.edges := by rfl

/-- Opposite-parity characterization of `SimpleGraph.Walk.HasOddChord`: a walk `p` has an odd chord
if and only if two positions `i, j < p.length` of opposite parity modulo `2` are adjacent in `G`
via an edge not in `p.edges`. -/
theorem Walk.hasOddChord_iff_mod_two_ne {u v : V} {p : G.Walk u v} :
    p.HasOddChord ↔
      ∃ i < p.length, ∃ j < p.length, i % 2 ≠ j % 2 ∧
        G.Adj (p.getVert i) (p.getVert j) ∧ s(p.getVert i, p.getVert j) ∉ p.edges := by
  rw [Walk.hasOddChord_iff]
  refine ⟨fun ⟨i, j, hij, hj, ⟨k, hk⟩, hadj, hne⟩ ↦ ⟨i, by omega, j, hj, by omega, hadj, hne⟩,
    fun ⟨i, hi, j, hj, hpar, hadj, hne⟩ ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h : i = j ↦ hpar (h ▸ rfl)) with hij | hji
  · exact ⟨i, j, hij, hj, ⟨(j - i) / 2, by omega⟩, hadj, hne⟩
  · rw [Sym2.eq_swap] at hne
    exact ⟨j, i, hji, hi, ⟨(i - j) / 2, by omega⟩, hadj.symm, hne⟩

/-- On a simple cycle `c` of even length, an odd chord is equivalently an adjacency between two
positions `i < j < c.length` at odd difference `j - i` satisfying `3 ≤ j - i` and
`j - i + 3 ≤ c.length`. -/
theorem Walk.IsCycle.hasOddChord_iff_odd_dist {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (heven : Even c.length) :
    c.HasOddChord ↔
      ∃ i j : ℕ, i < j ∧ j < c.length ∧ Odd (j - i) ∧
        3 ≤ j - i ∧ j - i + 3 ≤ c.length ∧ G.Adj (c.getVert i) (c.getVert j) := by
  rw [Walk.hasOddChord_iff]
  obtain ⟨m, hm⟩ := heven
  refine ⟨fun ⟨i, j, hij, hj, hodd, hadj, hnotMem⟩ ↦ ?_,
    fun ⟨i, j, hij, hj, hodd, h3, h3', hadj⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hodd
    have hnot1 : j ≠ i + 1 := fun heq ↦
      hnotMem (heq ▸ c.mk_mem_edges_iff_exists.mpr ⟨i, by omega, rfl⟩)
    have hnotlast : ¬ (i = 0 ∧ j + 1 = c.length) := by
      rintro ⟨rfl, hjlast⟩
      refine hnotMem (c.mk_mem_edges_iff_exists.mpr ⟨j, hj, ?_⟩)
      rw [hjlast, c.getVert_length, c.getVert_zero, Sym2.eq_swap]
    exact ⟨i, j, hij, hj, ⟨r, hr⟩, by omega, by omega, hadj⟩
  · refine ⟨i, j, hij, hj, hodd, hadj, fun hmem ↦ ?_⟩
    obtain ⟨t, ht, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem
    by_cases htlast : t + 1 = c.length
    · rw [htlast, c.getVert_length] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hti, huj⟩ | ⟨htj, hui⟩
      · have h1 : i = t := hc.getVert_injOn' (by simp; omega) (by simp; omega) hti.symm
        have h2 : j = 0 := hc.getVert_injOn' (by simp; omega) (by simp; omega)
          (huj.symm.trans c.getVert_zero.symm)
        omega
      · have h1 : i = 0 := hc.getVert_injOn' (by simp; omega) (by simp; omega)
          (hui.symm.trans c.getVert_zero.symm)
        have h2 : j = t := hc.getVert_injOn' (by simp; omega) (by simp; omega) htj.symm
        omega
    · rcases Sym2.eq_iff.mp heq with ⟨hti, ht1j⟩ | ⟨htj, ht1i⟩
      · have h1 : i = t := hc.getVert_injOn' (by simp; omega) (by simp; omega) hti.symm
        have h2 : j = t + 1 := hc.getVert_injOn' (by simp; omega) (by simp; omega) ht1j.symm
        omega
      · have h1 : i = t + 1 := hc.getVert_injOn' (by simp; omega) (by simp; omega) ht1i.symm
        have h2 : j = t := hc.getVert_injOn' (by simp; omega) (by simp; omega) htj.symm
        omega

/-- Any walk possessing an odd chord is not chordless. -/
theorem Walk.HasOddChord.not_isChordless {u v : V} {p : G.Walk u v} (hp : p.HasOddChord) :
    ¬ p.IsChordless := by
  obtain ⟨i, j, _, _, _, hadj, hnotMem⟩ := Walk.hasOddChord_iff.mp hp
  exact fun hcl ↦ hnotMem (hcl.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj)

private lemma Embedding.hasOddChord_map_iff (f : G ↪g H) {u v : V} {p : G.Walk u v} :
    (p.map f.toHom).HasOddChord ↔ p.HasOddChord := by
  simp only [Walk.hasOddChord_iff, Walk.length_map, Walk.getVert_map, Walk.edges_map, List.mem_map]
  refine exists_congr fun i ↦ exists_congr fun j ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr f.map_adj_iff (not_congr ?_)
  refine ⟨fun ⟨e, he, heq⟩ ↦ ?_, fun h ↦ ⟨s(p.getVert i, p.getVert j), h, rfl⟩⟩
  induction e with | mk a b =>
  have hab : s(a, b) = s(p.getVert i, p.getVert j) := Sym2.map.injective f.injective heq
  exact hab ▸ he

/-- A simple graph `G` is strongly chordal (Farber 1983) if `G` is chordal and every simple cycle
in `G` of even length at least `6` possesses an odd chord. -/
def IsStronglyChordal (G : SimpleGraph V) : Prop :=
  G.IsChordal ∧
    ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → Even c.length → 6 ≤ c.length → c.HasOddChord

lemma isStronglyChordal_def (G : SimpleGraph V) :
    G.IsStronglyChordal =
      (G.IsChordal ∧
        ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → Even c.length → 6 ≤ c.length → c.HasOddChord) :=
  by rfl

/-- Logical characterization of `SimpleGraph.IsStronglyChordal`. -/
@[grind =]
theorem isStronglyChordal_iff :
    G.IsStronglyChordal ↔
      G.IsChordal ∧
        ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → Even c.length → 6 ≤ c.length → c.HasOddChord :=
  by rfl

/-- Every strongly chordal graph is chordal. -/
theorem IsStronglyChordal.isChordal (hG : G.IsStronglyChordal) : G.IsChordal :=
  hG.1

/-- In a strongly chordal graph, every simple even cycle of length at least `6` has an odd
chord. -/
theorem IsStronglyChordal.hasOddChord (hG : G.IsStronglyChordal) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (heven : Even c.length) (hlen : 6 ≤ c.length) : c.HasOddChord :=
  hG.2 hc heven hlen

/-- Pulling back along an induced graph embedding `G ↪g H` preserves strong chordality. -/
theorem Embedding.isStronglyChordal (f : G ↪g H) (hH : H.IsStronglyChordal) :
    G.IsStronglyChordal := by
  rw [isStronglyChordal_iff] at hH ⊢
  refine ⟨f.isChordal hH.1, fun u c hc heven hlen ↦ ?_⟩
  have hc' : (c.map f.toHom).IsCycle := hc.map f.injective
  have heven' : Even (c.map f.toHom).length := by simpa using heven
  have hlen' : 6 ≤ (c.map f.toHom).length := by simpa using hlen
  exact (Embedding.hasOddChord_map_iff f).1 (hH.2 hc' heven' hlen')

/-- Strong chordality is hereditary: every induced subgraph `G.induce S` of a strongly chordal
graph `G` is strongly chordal. -/
theorem IsStronglyChordal.induce (hG : G.IsStronglyChordal) (S : Set V) :
    (G.induce S).IsStronglyChordal :=
  (Embedding.induce S).isStronglyChordal hG

/-- Strong chordality is invariant under graph isomorphism. -/
theorem Iso.isStronglyChordal_iff (e : G ≃g H) :
    G.IsStronglyChordal ↔ H.IsStronglyChordal :=
  ⟨e.symm.toEmbedding.isStronglyChordal, e.toEmbedding.isStronglyChordal⟩

/-- Every acyclic simple graph (forest) is strongly chordal. -/
theorem IsAcyclic.isStronglyChordal (hG : G.IsAcyclic) : G.IsStronglyChordal := by
  rw [isStronglyChordal_iff]
  exact ⟨hG.isChordal, fun _ _ hc _ _ ↦ (hG _ hc).elim⟩

/-- The edgeless simple graph `⊥` on any vertex type is strongly chordal. -/
@[simp]
theorem isStronglyChordal_bot : (⊥ : SimpleGraph V).IsStronglyChordal :=
  isAcyclic_bot.isStronglyChordal

/-- The complete simple graph `⊤` on any vertex type is strongly chordal. -/
@[simp]
theorem isStronglyChordal_top : (⊤ : SimpleGraph V).IsStronglyChordal := by
  rw [isStronglyChordal_iff]
  refine ⟨isChordal_top, fun u c hc heven hlen ↦ ?_⟩
  rw [hc.hasOddChord_iff_odd_dist heven]
  have hne : c.getVert 0 ≠ c.getVert 3 := fun heq ↦ by
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) heq
    omega
  exact ⟨0, 3, by omega, by omega, ⟨1, rfl⟩, by omega, by omega, (top_adj _ _).2 hne⟩

private lemma mem_range_sumInl_of_walk {u : V} :
    ∀ {x : V ⊕ W} (p : (G ⊕g H).Walk (.inl u) x) {z : V ⊕ W},
      z ∈ p.support → z ∈ Set.range (Embedding.sumInl : G ↪g G ⊕g H)
  | _, .nil, _, hz => by rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ⟨u, rfl⟩
  | _, .cons (v := .inl _) _ p, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨u, rfl⟩
    · exact mem_range_sumInl_of_walk p hz'
  | _, .cons (v := .inr _) hadj _, _, _ => (not_adj_sum_inl_inr _ _ hadj).elim

private lemma hasOddChord_sum_inl (hG : G.IsStronglyChordal) {u : V}
    {c : (G ⊕g H).Walk (.inl u) (.inl u)} (hc : c.IsCycle) (heven : Even c.length)
    (hlen : 6 ≤ c.length) : c.HasOddChord := by
  let S : Set (V ⊕ W) := Set.range (Embedding.sumInl : G ↪g G ⊕g H)
  have hsub : ∀ z ∈ c.support, z ∈ S := fun _ hz ↦ mem_range_sumInl_of_walk c hz
  let cS := c.induce S hsub
  have hmap : cS.map (Embedding.induce S).toHom = c := Walk.map_induce c hsub
  have hc' : (cS.map (Embedding.induce S).toHom).IsCycle := by rwa [hmap]
  have hcS : cS.IsCycle := Walk.IsCycle.of_map hc'
  have hlen_eq : cS.length = c.length := by
    have h1 := congrArg Walk.length hmap
    rwa [Walk.length_map] at h1
  have hS : ((G ⊕g H).induce S).IsStronglyChordal :=
    (Embedding.sumInl.isoInduceRange.isStronglyChordal_iff).1 hG
  have hoddS := hS.hasOddChord hcS (hlen_eq ▸ heven) (by omega)
  have hodd_map : (cS.map (Embedding.induce S).toHom).HasOddChord :=
    (Embedding.hasOddChord_map_iff (Embedding.induce S)).2 hoddS
  rwa [hmap] at hodd_map

/-- The disjoint sum `G ⊕g H` of two strongly chordal simple graphs is strongly chordal. -/
theorem IsStronglyChordal.sum (hG : G.IsStronglyChordal) (hH : H.IsStronglyChordal) :
    (G ⊕g H).IsStronglyChordal := by
  rw [isStronglyChordal_iff]
  refine ⟨hG.isChordal.sum hH.isChordal, ?_⟩
  rintro (u | u) c hc heven hlen
  · exact hasOddChord_sum_inl hG hc heven hlen
  · have hc' : (c.map Iso.sumComm.toHom).IsCycle := hc.map Iso.sumComm.injective
    have heven' : Even (c.map Iso.sumComm.toHom).length := by simpa using heven
    have hlen' : 6 ≤ (c.map Iso.sumComm.toHom).length := by simpa using hlen
    exact (Embedding.hasOddChord_map_iff Iso.sumComm.toEmbedding).1
      (hasOddChord_sum_inl hH hc' heven' hlen')

end StronglyChordalBasic

section SimpleVertexAndStrongElimination

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v` is a simple vertex in `G` (Farber 1983) if the closed neighborhoods in `G` of the
vertices in `G.closedNeighborSet v` are linearly ordered by set inclusion. -/
def IsSimpleVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ G.closedNeighborSet v → y ∈ G.closedNeighborSet v →
    G.closedNeighborSet x ⊆ G.closedNeighborSet y ∨
      G.closedNeighborSet y ⊆ G.closedNeighborSet x

lemma isSimpleVertex_def (G : SimpleGraph V) (v : V) :
    G.IsSimpleVertex v =
      ∀ ⦃x y : V⦄, x ∈ G.closedNeighborSet v → y ∈ G.closedNeighborSet v →
        G.closedNeighborSet x ⊆ G.closedNeighborSet y ∨
          G.closedNeighborSet y ⊆ G.closedNeighborSet x := by rfl

/-- Logical characterization of `SimpleGraph.IsSimpleVertex`. -/
@[grind =]
theorem isSimpleVertex_iff {v : V} :
    G.IsSimpleVertex v ↔
      ∀ ⦃x y : V⦄, x ∈ G.closedNeighborSet v → y ∈ G.closedNeighborSet v →
        G.closedNeighborSet x ⊆ G.closedNeighborSet y ∨
          G.closedNeighborSet y ⊆ G.closedNeighborSet x := by rfl

/-- Every vertex of the edgeless graph `⊥` is simple. -/
@[simp]
theorem isSimpleVertex_bot (v : V) : (⊥ : SimpleGraph V).IsSimpleVertex v := by
  rw [isSimpleVertex_iff]
  intro x y hx hy
  simp only [closedNeighborSet_bot, Set.mem_singleton_iff] at hx hy
  subst hx; subst hy; exact .inl Set.Subset.rfl

/-- Every vertex of the complete graph `⊤` is simple. -/
@[simp]
theorem isSimpleVertex_top (v : V) : (⊤ : SimpleGraph V).IsSimpleVertex v := by
  rw [isSimpleVertex_iff]
  intro _ _ _ _
  simp [closedNeighborSet_top]

private lemma Iso.isSimpleVertex_pull (e : G ≃g H) (v : V) (h : H.IsSimpleVertex (e v)) :
    G.IsSimpleVertex v := by
  rw [SimpleGraph.isSimpleVertex_iff] at h ⊢
  intro x y hx hy
  have hx' : e x ∈ H.closedNeighborSet (e v) := e.image_closedNeighborSet v ▸ ⟨x, hx, rfl⟩
  have hy' : e y ∈ H.closedNeighborSet (e v) := e.image_closedNeighborSet v ▸ ⟨y, hy, rfl⟩
  refine (h hx' hy').imp (fun hxy ↦ ?_) (fun hyx ↦ ?_)
  · rwa [← e.image_closedNeighborSet, ← e.image_closedNeighborSet,
      Set.image_subset_image_iff e.injective] at hxy
  · rwa [← e.image_closedNeighborSet, ← e.image_closedNeighborSet,
      Set.image_subset_image_iff e.injective] at hyx

/-- Simple vertices are preserved and reflected under graph isomorphisms. -/
theorem Iso.isSimpleVertex_iff (e : G ≃g H) (v : V) :
    H.IsSimpleVertex (e v) ↔ G.IsSimpleVertex v :=
  ⟨e.isSimpleVertex_pull v, fun h ↦ e.symm.isSimpleVertex_pull (e v) (by simpa using h)⟩

/-- Every simple vertex in a simple graph `G` is simplicial in `G`. -/
theorem IsSimpleVertex.isSimplicial {v : V} (hv : G.IsSimpleVertex v) : G.IsSimplicial v := by
  rw [isSimplicial_iff]
  intro x hx y hy hne
  rcases (isSimpleVertex_iff.mp hv) (G.neighborSet_subset_closedNeighborSet v hx)
      (G.neighborSet_subset_closedNeighborSet v hy) with hxy | hyx
  · rcases (G.mem_closedNeighborSet y x).mp (hxy (G.self_mem_closedNeighborSet x)) with heq | hadj
    · exact (hne heq).elim
    · exact hadj.symm
  · rcases (G.mem_closedNeighborSet x y).mp (hyx (G.self_mem_closedNeighborSet y)) with heq | hadj
    · exact (hne heq.symm).elim
    · exact hadj

/-- A bijection `σ : Fin n ≃ V` is a simple elimination ordering (here named
`IsStrongElimination`, characterizing strongly chordal graphs by Farber 1983) if for every
`i : Fin n` and every pair of indices `j, k ≥ i` with `σ j, σ k ∈ G.closedNeighborSet (σ i)`,
the closed neighborhoods of `σ j` and `σ k` restricted to `{σ l | i ≤ l}` are comparable under
inclusion. Unlike Farber's order-monotone ($\Gamma$-free) strong elimination ordering, this
condition does not require the inclusion direction to match the index order `j ≤ k`. -/
def IsStrongElimination (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i ≤ j → i ≤ k →
    σ j ∈ G.closedNeighborSet (σ i) → σ k ∈ G.closedNeighborSet (σ i) →
      (∀ l : Fin n, i ≤ l → σ l ∈ G.closedNeighborSet (σ j) → σ l ∈ G.closedNeighborSet (σ k)) ∨
      (∀ l : Fin n, i ≤ l → σ l ∈ G.closedNeighborSet (σ k) → σ l ∈ G.closedNeighborSet (σ j))

lemma isStrongElimination_def (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    G.IsStrongElimination σ =
      ∀ ⦃i j k : Fin n⦄, i ≤ j → i ≤ k →
        σ j ∈ G.closedNeighborSet (σ i) → σ k ∈ G.closedNeighborSet (σ i) →
          (∀ l : Fin n, i ≤ l → σ l ∈ G.closedNeighborSet (σ j) →
            σ l ∈ G.closedNeighborSet (σ k)) ∨
          (∀ l : Fin n, i ≤ l → σ l ∈ G.closedNeighborSet (σ k) →
            σ l ∈ G.closedNeighborSet (σ j)) := by rfl

/-- Logical characterization of `SimpleGraph.IsStrongElimination`. -/
@[grind =]
theorem isStrongElimination_iff {n : ℕ} {σ : Fin n ≃ V} :
    G.IsStrongElimination σ ↔
      ∀ ⦃i j k : Fin n⦄, i ≤ j → i ≤ k →
        σ j ∈ G.closedNeighborSet (σ i) → σ k ∈ G.closedNeighborSet (σ i) →
          (∀ l : Fin n, i ≤ l → σ l ∈ G.closedNeighborSet (σ j) →
            σ l ∈ G.closedNeighborSet (σ k)) ∨
          (∀ l : Fin n, i ≤ l → σ l ∈ G.closedNeighborSet (σ k) →
            σ l ∈ G.closedNeighborSet (σ j)) := by rfl

/-- Induced-subgraph characterization of `SimpleGraph.IsStrongElimination`:
`G.IsStrongElimination σ` holds if and only if for every `i : Fin n`, `σ i` is a simple vertex in
the induced subgraph `G.induce {v | i ≤ σ.symm v}`. -/
theorem isStrongElimination_iff_forall_induce_isSimpleVertex {n : ℕ} {σ : Fin n ≃ V} :
    G.IsStrongElimination σ ↔
      ∀ i : Fin n,
        (G.induce {v : V | i ≤ σ.symm v}).IsSimpleVertex ⟨σ i, (σ.symm_apply_apply i).ge⟩ := by
  rw [isStrongElimination_iff]
  have mem_ind {S : Set V} {a b : S} :
      b ∈ (G.induce S).closedNeighborSet a ↔ b.val ∈ G.closedNeighborSet a.val := by
    simp [mem_closedNeighborSet, Subtype.ext_iff]
  refine ⟨fun h i ↦ ?_, fun h i j k hij hik hj hk ↦ ?_⟩
  · rw [isSimpleVertex_iff]
    intro a b ha hb
    rw [mem_ind] at ha hb
    have hj : σ (σ.symm a.val) ∈ G.closedNeighborSet (σ i) := by simpa using ha
    have hk : σ (σ.symm b.val) ∈ G.closedNeighborSet (σ i) := by simpa using hb
    rcases h a.property b.property hj hk with hjk | hkj
    · left; intro z hz; rw [mem_ind] at hz ⊢
      simpa using hjk (σ.symm z.val) z.property (by simpa using hz)
    · right; intro z hz; rw [mem_ind] at hz ⊢
      simpa using hkj (σ.symm z.val) z.property (by simpa using hz)
  · let v₀ : {v : V | i ≤ σ.symm v} := ⟨σ i, (σ.symm_apply_apply i).ge⟩
    let x : {v : V | i ≤ σ.symm v} := ⟨σ j, by simpa using hij⟩
    let y : {v : V | i ≤ σ.symm v} := ⟨σ k, by simpa using hik⟩
    have hx : x ∈ (G.induce {v : V | i ≤ σ.symm v}).closedNeighborSet v₀ := mem_ind.mpr hj
    have hy : y ∈ (G.induce {v : V | i ≤ σ.symm v}).closedNeighborSet v₀ := mem_ind.mpr hk
    rcases (isSimpleVertex_iff.mp (h i)) hx hy with hxy | hyx
    · left; intro l hil hl
      exact mem_ind.mp (hxy (a := ⟨σ l, by simpa using hil⟩) (mem_ind.mpr hl))
    · right; intro l hil hl
      exact mem_ind.mp (hyx (a := ⟨σ l, by simpa using hil⟩) (mem_ind.mpr hl))

/-- Strong elimination orderings transport along graph isomorphisms. -/
theorem Iso.isStrongElimination_iff (e : G ≃g H) {n : ℕ} (σ : Fin n ≃ V) :
    H.IsStrongElimination (σ.trans e.toEquiv) ↔ G.IsStrongElimination σ := by
  have mem_iff (a b : V) : e b ∈ H.closedNeighborSet (e a) ↔ b ∈ G.closedNeighborSet a := by
    simp [mem_closedNeighborSet, e.injective.eq_iff, e.map_adj_iff]
  simp only [SimpleGraph.isStrongElimination_iff, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    mem_iff]

/-- Every strong elimination ordering of `G` is a perfect elimination ordering of `G`. -/
theorem IsStrongElimination.isPerfectElimination {n : ℕ} {σ : Fin n ≃ V}
    (hσ : G.IsStrongElimination σ) : G.IsPerfectElimination σ := by
  rw [isPerfectElimination_iff]
  intro i j k hij hik hjk hadj_j hadj_k
  rcases (isStrongElimination_iff.mp hσ) (le_of_lt hij) (le_of_lt hik) (.inr hadj_j) (.inr hadj_k)
    with hjk_sub | hkj_sub
  · have hmem := hjk_sub j (le_of_lt hij) (G.self_mem_closedNeighborSet (σ j))
    rcases (G.mem_closedNeighborSet (σ k) (σ j)).mp hmem with heq | hadj
    · exact (hjk (σ.injective heq)).elim
    · exact hadj.symm
  · have hmem := hkj_sub k (le_of_lt hik) (G.self_mem_closedNeighborSet (σ k))
    rcases (G.mem_closedNeighborSet (σ j) (σ k)).mp hmem with heq | hadj
    · exact (hjk (σ.injective heq.symm)).elim
    · exact hadj

/-- Every simple graph admitting a strong elimination ordering is strongly chordal. -/
theorem IsStrongElimination.isStronglyChordal {n : ℕ} {σ : Fin n ≃ V}
    (hσ : G.IsStrongElimination σ) : G.IsStronglyChordal := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin n) σ
  have hchord : G.IsChordal := by
    have heq : Fintype.card V = n := by
      rw [← Fintype.card_fin n]
      exact Fintype.card_congr σ.symm
    exact isChordal_iff_exists_isPerfectElimination.mpr
      (heq ▸ ⟨σ, hσ.isPerfectElimination⟩)
  rw [isStronglyChordal_iff]
  refine ⟨hchord, fun u c hc heven hlen ↦ ?_⟩
  rw [hc.hasOddChord_iff_odd_dist heven]
  let L := c.length
  have hL_pos : 0 < L := by omega
  obtain ⟨r₀, -, hr₀_min⟩ :=
    (Finset.univ : Finset (Fin L)).exists_min_image (fun r : Fin L ↦ σ.symm (c.getVert r.val))
      ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩
  let i₀ : Fin n := σ.symm (c.getVert r₀.val)
  have hσ_i₀ : σ i₀ = c.getVert r₀.val := σ.apply_symm_apply _
  have hi₀_le (t : ℕ) (ht : t < L) : i₀ ≤ σ.symm (c.getVert t) :=
    hr₀_min ⟨t, ht⟩ (Finset.mem_univ _)
  have mod_adj (t : ℕ) : G.Adj (c.getVert (t % L)) (c.getVert ((t + 1) % L)) := by
    have ht_lt : t % L < L := Nat.mod_lt t hL_pos
    by_cases hlast : t % L + 1 = L
    · have hmod : (t + 1) % L = 0 := by
        rw [← Nat.mod_add_mod, hlast, Nat.mod_self]
      rw [hmod, Walk.getVert_zero]
      have hpen : t % L = c.length - 1 := by omega
      rw [hpen]
      exact c.adj_penultimate hc.not_nil
    · have hmod : (t + 1) % L = t % L + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : t % L + 1 < L)]
      rw [hmod]
      exact c.adj_getVert_succ ht_lt
  let p_m2 : ℕ := (r₀.val + L - 2) % L
  let p_m1 : ℕ := (r₀.val + L - 1) % L
  let p_p1 : ℕ := (r₀.val + 1) % L
  let p_p2 : ℕ := (r₀.val + 2) % L
  have hadj_0_m1 : G.Adj (c.getVert r₀.val) (c.getVert p_m1) := by
    have h := (mod_adj (r₀.val + L - 1)).symm
    have hmod0 : ((r₀.val + L - 1) + 1) % L = r₀.val := by
      have hr := r₀.isLt
      rw [show r₀.val + L - 1 + 1 = L + r₀.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    rwa [hmod0] at h
  have hadj_0_p1 : G.Adj (c.getVert r₀.val) (c.getVert p_p1) := by
    have hr := r₀.isLt
    simpa [p_p1, Nat.mod_eq_of_lt hr] using mod_adj r₀.val
  have hadj_m1_m2 : G.Adj (c.getVert p_m1) (c.getVert p_m2) := by
    have h := (mod_adj (r₀.val + L - 2)).symm
    have hmod1 : ((r₀.val + L - 2) + 1) % L = p_m1 := by
      dsimp only [p_m1]; congr 1; omega
    rwa [hmod1] at h
  have hadj_p1_p2 : G.Adj (c.getVert p_p1) (c.getVert p_p2) := by
    have h := mod_adj (r₀.val + 1)
    simpa [p_p1, p_p2, Nat.add_assoc] using h
  let j_m1 := σ.symm (c.getVert p_m1)
  let j_p1 := σ.symm (c.getVert p_p1)
  have hj_m1 : σ j_m1 ∈ G.closedNeighborSet (σ i₀) :=
    .inr (by simpa [j_m1, i₀] using hadj_0_m1)
  have hj_p1 : σ j_p1 ∈ G.closedNeighborSet (σ i₀) :=
    .inr (by simpa [j_p1, i₀] using hadj_0_p1)
  have finish_step3 (a : ℕ) (hadj_a3 : c.getVert (a % L) ∈ G.closedNeighborSet
      (c.getVert ((a + 3) % L))) :
      ∃ i j : ℕ, i < j ∧ j < L ∧ Odd (j - i) ∧ 3 ≤ j - i ∧ j - i + 3 ≤ L ∧
        G.Adj (c.getVert i) (c.getVert j) := by
    obtain ⟨m, hm⟩ := heven
    have hL_eq : L = m + m := hm
    let x := a % L
    let y := (a + 3) % L
    have hx_lt : x < L := Nat.mod_lt a hL_pos
    have hy_lt : y < L := Nat.mod_lt (a + 3) hL_pos
    have hy_eq : y = (x + 3) % L := by
      dsimp only [x, y]; rw [Nat.mod_add_mod]
    by_cases hwrap : x + 3 < L
    · have hy_val : y = x + 3 := by rw [hy_eq, Nat.mod_eq_of_lt hwrap]
      have hne_xy : c.getVert x ≠ c.getVert y := fun heq ↦ by
        have := hc.getVert_injOn' (by simp; omega) (by simp; omega) heq; omega
      have hadj : G.Adj (c.getVert x) (c.getVert y) :=
        (((G.mem_closedNeighborSet _ _).mp hadj_a3).resolve_left hne_xy).symm
      exact ⟨x, y, by omega, hy_lt, ⟨1, by omega⟩, by omega, by omega, hadj⟩
    · have hy_val : y = x + 3 - L := by
        calc y = (L + (x + 3 - L)) % L := by rw [hy_eq]; congr 1; omega
          _ = x + 3 - L := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hne_xy : c.getVert x ≠ c.getVert y := fun heq ↦ by
        have := hc.getVert_injOn' (by simp; omega) (by simp; omega) heq; omega
      have hadj : G.Adj (c.getVert y) (c.getVert x) :=
        ((G.mem_closedNeighborSet _ _).mp hadj_a3).resolve_left hne_xy
      exact ⟨y, x, by omega, hx_lt, ⟨m - 2, by omega⟩, by omega, by omega, hadj⟩
  rcases (isStrongElimination_iff.mp hσ) (hi₀_le p_m1 (Nat.mod_lt _ hL_pos))
      (hi₀_le p_p1 (Nat.mod_lt _ hL_pos)) hj_m1 hj_p1 with hsub1 | hsub2
  · have hmem := hsub1 (σ.symm (c.getVert p_m2)) (hi₀_le p_m2 (Nat.mod_lt _ hL_pos))
      (by simp [mem_closedNeighborSet, hadj_m1_m2])
    simp only [Equiv.apply_symm_apply] at hmem
    have heq3 : ((r₀.val + L - 2) + 3) % L = p_p1 := by
      have hr := r₀.isLt; dsimp only [p_p1]
      rw [show r₀.val + L - 2 + 3 = L + (r₀.val + 1) by omega, Nat.add_mod_left]
    exact finish_step3 (r₀.val + L - 2) (by simpa [p_m2, heq3] using hmem)
  · have hmem := hsub2 (σ.symm (c.getVert p_p2)) (hi₀_le p_p2 (Nat.mod_lt _ hL_pos))
      (by simp [mem_closedNeighborSet, hadj_p1_p2])
    simp only [Equiv.apply_symm_apply] at hmem
    have hmem_symm : c.getVert p_m1 ∈ G.closedNeighborSet (c.getVert p_p2) :=
      ((G.mem_closedNeighborSet _ _).mp hmem).imp Eq.symm Adj.symm
    have heq3 : ((r₀.val + L - 1) + 3) % L = p_p2 := by
      have hr := r₀.isLt; dsimp only [p_p2]
      rw [show r₀.val + L - 1 + 3 = L + (r₀.val + 2) by omega, Nat.add_mod_left]
    exact finish_step3 (r₀.val + L - 1) (by simpa [p_m1, heq3] using hmem_symm)

end SimpleVertexAndStrongElimination

section FarberCharacterization

variable {V : Type*} {G : SimpleGraph V}

private def closedNeighborBipartite (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | .inl u, .inr v => v ∈ G.closedNeighborSet u
    | .inr v, .inl u => v ∈ G.closedNeighborSet u
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

private lemma closedNeighborBipartite_isBipartiteWith (G : SimpleGraph V) :
    (closedNeighborBipartite G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h)
  mem_of_adj x y hadj := by
    rcases x with u | v <;> rcases y with u' | v'
    · cases hadj
    · exact .inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact .inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · cases hadj

private lemma exists_shortest_walk_internal_mem {C : Set V} {x y : V} (hne : x ≠ y)
    (hnadj : ¬ G.Adj x y) (hex : ∃ p : G.Walk x y, ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.IsChordless ∧ 2 ≤ p.length ∧
      ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ p : G.Walk x y, p.length = n ∧
    ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C
  obtain ⟨p₀, hp₀⟩ := hex
  have hP0 : ∃ n, P n := ⟨p₀.length, p₀, rfl, hp₀⟩
  obtain ⟨p, hplen, hpsupp⟩ : P (Nat.find hP0) := Nat.find_spec hP0
  have hmin : ∀ q : G.Walk x y,
      (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C) → p.length ≤ q.length :=
    fun q hq ↦ hplen ▸ Nat.find_min' hP0 ⟨q, rfl, hq⟩
  have hp_path : p.IsPath := p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp
    (hmin p.bypass fun z hz ↦ hpsupp z (p.support_bypass_subset_support hz)))
  have hp_len : 2 ≤ p.length := by
    rcases p with _ | ⟨hadj, _ | _⟩
    · exact (hne rfl).elim
    · exact (hnadj hadj).elim
    · simp
  refine ⟨p, hp_path, ?_, hp_len, hpsupp⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  by_contra hnotMem
  obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  wlog hle : ia ≤ ib generalizing a b ia ib
  · rw [Sym2.eq_swap] at hnotMem
    exact this hb ha hadj.symm hnotMem ib hib_eq hib_le ia hia_eq hia_le (by omega)
  have hlt : ia + 1 < ib := by
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact (hadj.ne (hia_eq.symm.trans hib_eq)).elim
    · by_cases heq : ia + 1 = ib
      · exact (hnotMem (hia_eq ▸ hib_eq ▸ heq ▸
          p.mk_mem_edges_iff_exists.mpr ⟨ia, by omega, rfl⟩)).elim
      · omega
  let q : G.Walk x y :=
    ((p.take ia).copy rfl hia_eq).append (Walk.cons hadj ((p.drop ib).copy hib_eq rfl))
  have hq_supp : ∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C := fun z hz ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz1 | hza | hz2
    · exact hpsupp z ((p.isSubwalk_take ia).support_subset (by simpa using hz1))
    · exact hza ▸ hpsupp a ha
    · exact hpsupp z ((p.isSubwalk_drop ib).support_subset (by simpa using hz2))
  have hq_len : q.length < p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.take_length,
      Walk.drop_length]; omega
  exact absurd (hmin q hq_supp) (by omega)

private lemma false_of_pinned_closedNeighborCycle (hG : G.IsChordal) {m : ℕ} (hm : 6 ≤ m)
    {f : cycleGraph m ↪g closedNeighborBipartite G} {x : V}
    (hf0 : f ⟨0, by omega⟩ = .inl x) (hf1 : f ⟨1, by omega⟩ = .inr x) : False := by
  let B := closedNeighborBipartite G
  have : NeZero m := ⟨by omega⟩
  have h0_eq : (0 : Fin m) = ⟨0, by omega⟩ := rfl
  have h1_eq : (1 : Fin m) = ⟨1, by omega⟩ := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  let i_a : Fin m := ⟨2, by omega⟩
  let i_b : Fin m := ⟨m - 1, by omega⟩
  have adj_succ (t : ℕ) (ht : t + 1 < m) : (cycleGraph m).Adj ⟨t, by omega⟩ ⟨t + 1, ht⟩ := by
    have hstep : (⟨t, by omega⟩ : Fin m) + 1 = ⟨t + 1, ht⟩ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt ht]
    exact hstep ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨t, by omega⟩
  have adj_last : (cycleGraph m).Adj 0 i_b := by
    have hstep : i_b + 1 = 0 := by
      ext; simp [i_b, Fin.val_add, show m - 1 + 1 = m by omega]
    exact hstep ▸ (TauCeti.cycleGraph_adj_add_one (by omega) i_b).symm
  have not_adj_of_dist {s t : Fin m} (h1 : (s - t).val ≠ 1) (h2 : (t - s).val ≠ 1) :
      ¬ (cycleGraph m).Adj s t := by
    rw [cycleGraph_adj']; tauto
  have hfa_inl : ∃ a : V, f i_a = .inl a := by
    have hadj : B.Adj (f ⟨1, by omega⟩) (f i_a) := f.map_adj_iff.2 (adj_succ 1 (by omega))
    rw [hf1] at hadj
    cases h2 : f i_a with
    | inl a => exact ⟨a, rfl⟩
    | inr _ => rw [h2] at hadj; cases hadj
  have hfb_inr : ∃ b : V, f i_b = .inr b := by
    have hadj : B.Adj (f 0) (f i_b) := f.map_adj_iff.2 adj_last
    rw [h0_eq, hf0] at hadj
    cases hlast : f i_b with
    | inl _ => rw [hlast] at hadj; cases hadj
    | inr b => exact ⟨b, rfl⟩
  obtain ⟨a, hfa⟩ := hfa_inl
  obtain ⟨b, hfb⟩ := hfb_inr
  have ha_ne_x : a ≠ x := fun heq ↦ by
    subst heq
    have hinj := f.injective (hfa.trans hf0.symm)
    have hval := congrArg Fin.val hinj; dsimp [i_a] at hval; omega
  have hb_ne_x : b ≠ x := fun heq ↦ by
    subst heq
    have hinj := f.injective (hfb.trans hf1.symm)
    have hval := congrArg Fin.val hinj; dsimp [i_b] at hval; omega
  have hadj_xa : G.Adj x a := by
    have hadj : B.Adj (f ⟨1, by omega⟩) (f i_a) := f.map_adj_iff.2 (adj_succ 1 (by omega))
    rw [hf1, hfa] at hadj
    rcases (G.mem_closedNeighborSet a x).mp hadj with heq | hadj'
    · exact (ha_ne_x heq.symm).elim
    · exact hadj'.symm
  have hadj_xb : G.Adj x b := by
    have hadj : B.Adj (f 0) (f i_b) := f.map_adj_iff.2 adj_last
    rw [h0_eq, hf0, hfb] at hadj
    exact ((G.mem_closedNeighborSet x b).mp hadj).resolve_left hb_ne_x
  have hnot_ab : b ∉ G.closedNeighborSet a := by
    intro hmem
    have hadjB : B.Adj (f i_a) (f i_b) := by rw [hfa, hfb]; exact hmem
    have hadjC : (cycleGraph m).Adj i_a i_b := f.map_adj_iff.1 hadjB
    refine not_adj_of_dist ?_ ?_ hadjC
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [i_a, i_b]; omega))]
      dsimp [i_a, i_b]; omega
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [i_a, i_b]; omega))]
      dsimp [i_a, i_b]; omega
  have hab_ne : a ≠ b := fun h ↦ hnot_ab (h ▸ G.self_mem_closedNeighborSet a)
  have hnadj_ab : ¬ G.Adj a b := fun h ↦ hnot_ab (.inr h)
  let unsum : V ⊕ V → V := Sum.elim id id
  let C : Set V := {z | x ∉ G.closedNeighborSet z}
  have mem_internal (t : ℕ) (ht2 : 2 ≤ t) (ht_lt : t < m) :
      unsum (f ⟨t, ht_lt⟩) = a ∨ unsum (f ⟨t, ht_lt⟩) = b ∨ unsum (f ⟨t, ht_lt⟩) ∈ C := by
    by_cases ht_two : t = 2
    · subst ht_two
      have : (⟨2, ht_lt⟩ : Fin m) = i_a := rfl
      rw [this, hfa]; exact .inl rfl
    · by_cases ht_last : t = m - 1
      · subst ht_last
        have : (⟨m - 1, ht_lt⟩ : Fin m) = i_b := rfl
        rw [this, hfb]; exact .inr (.inl rfl)
      · refine .inr (.inr fun hx_mem ↦ ?_)
        cases hft : f ⟨t, ht_lt⟩ with
        | inl z =>
          rw [hft] at hx_mem; dsimp [unsum] at hx_mem
          have hadjB : B.Adj (f ⟨t, ht_lt⟩) (f ⟨1, by omega⟩) := by
            rw [hft, hf1]; exact hx_mem
          have hadjC := f.map_adj_iff.1 hadjB
          refine not_adj_of_dist ?_ ?_ hadjC
          · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]; dsimp; omega
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))]; dsimp; omega
        | inr z =>
          rw [hft] at hx_mem; dsimp [unsum] at hx_mem
          have hx_symm : z ∈ G.closedNeighborSet x := by
            rcases (G.mem_closedNeighborSet z x).mp hx_mem with heq | hadj
            · exact .inl heq.symm
            · exact .inr hadj.symm
          have hadjB : B.Adj (f ⟨0, by omega⟩) (f ⟨t, ht_lt⟩) := by
            rw [hf0, hft]; exact hx_symm
          have hadjC := f.map_adj_iff.1 hadjB
          refine not_adj_of_dist ?_ ?_ hadjC
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))]; dsimp; omega
          · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]; dsimp; omega
  have step_B {p q : V ⊕ V} (hp : unsum p = a ∨ unsum p = b ∨ unsum p ∈ C)
      (hq : unsum q = a ∨ unsum q = b ∨ unsum q ∈ C) (hadjB : B.Adj p q) :
      ∃ w : G.Walk (unsum p) (unsum q), ∀ z ∈ w.support, z = a ∨ z = b ∨ z ∈ C := by
    have hmem : unsum q ∈ G.closedNeighborSet (unsum p) := by
      rcases p with u | v <;> rcases q with u' | v'
      · cases hadjB
      · exact hadjB
      · exact ((G.mem_closedNeighborSet u' v).mp hadjB).imp Eq.symm Adj.symm
      · cases hadjB
    rcases (G.mem_closedNeighborSet _ _).mp hmem with heq | hadj
    · refine ⟨Walk.nil.copy rfl heq.symm, fun z hz ↦ ?_⟩
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hp
    · refine ⟨hadj.toWalk, fun z hz ↦ ?_⟩
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hz
      exact hz.elim (· ▸ hp) (· ▸ hq)
  have chain : ∀ t : ℕ, (ht2 : 2 ≤ t) → (ht_lt : t < m) →
      ∃ w : G.Walk a (unsum (f ⟨t, ht_lt⟩)), ∀ z ∈ w.support, z = a ∨ z = b ∨ z ∈ C := by
    intro t
    induction t with
    | zero => intro ht2; omega
    | succ t ih =>
      intro ht2 ht_lt
      by_cases ht_eq2 : t + 1 = 2
      · have h2 : (⟨t + 1, ht_lt⟩ : Fin m) = i_a := by ext; dsimp [i_a]; omega
        have ha_eq : unsum (f ⟨t + 1, ht_lt⟩) = a := by rw [h2, hfa]; rfl
        refine ⟨Walk.nil.copy rfl ha_eq.symm, fun z hz ↦ ?_⟩
        rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz; exact .inl hz
      · obtain ⟨w1, hw1⟩ := ih (by omega) (by omega)
        obtain ⟨w2, hw2⟩ := step_B (mem_internal t (by omega) (by omega))
          (mem_internal (t + 1) ht2 ht_lt) (f.map_adj_iff.2 (adj_succ t ht_lt))
        refine ⟨w1.append w2, fun z hz ↦ ?_⟩
        rw [Walk.mem_support_append_iff] at hz
        exact hz.elim (hw1 z) (hw2 z)
  obtain ⟨w_raw, hw_raw⟩ := chain (m - 1) (by omega) (by omega)
  have hb_end : unsum (f ⟨m - 1, by omega⟩) = b := by
    have : (⟨m - 1, by omega⟩ : Fin m) = i_b := rfl
    rw [this, hfb]; rfl
  let w_ab : G.Walk a b := w_raw.copy rfl hb_end
  have hw_ab : ∀ z ∈ w_ab.support, z = a ∨ z = b ∨ z ∈ C := by
    intro z hz; rw [Walk.support_copy] at hz; exact hw_raw z hz
  obtain ⟨p, hp_path, hp_cl, hp_len, hp_supp⟩ :=
    exists_shortest_walk_internal_mem hab_ne hnadj_ab ⟨w_ab, hw_ab⟩
  have hx_notMem_p : x ∉ p.support := by
    intro hx_p
    rcases hp_supp x hx_p with hxa | hxb | hxC
    · exact ha_ne_x hxa.symm
    · exact hb_ne_x hxb.symm
    · exact hxC (G.self_mem_closedNeighborSet x)
  let q : G.Walk a x := p.concat hadj_xb.symm
  have hq_path : q.IsPath := hp_path.concat hx_notMem_p hadj_xb.symm
  let c : G.Walk x x := Walk.cons hadj_xa q
  have hc_cycle : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq_path, ?_⟩
    simp only [q, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro (hmem_p | heq_edge)
    · exact hx_notMem_p (p.fst_mem_support_of_mem_edges hmem_p)
    · rcases Sym2.eq_iff.mp heq_edge with ⟨_, hab⟩ | ⟨_, hab⟩
      · exact ha_ne_x hab
      · exact hab_ne hab
  have hc_len : 4 ≤ c.length := by
    simp only [c, q, Walk.length_cons, Walk.length_concat]; omega
  refine hG hc_cycle hc_len (Walk.isChordless_iff_forall_mem_edges.mpr fun z₁ z₂ hz1 hz2 hadj ↦ ?_)
  have supp_c {z : V} (hz : z ∈ c.support) : z = x ∨ z ∈ p.support := by
    simp only [c, q, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hzp | rfl
    · exact .inl rfl
    · exact .inr hzp
    · exact .inl rfl
  have edges_sub {e : Sym2 V} (he : e ∈ p.edges) : e ∈ c.edges := by
    simp only [c, q, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    exact .inr (.inl he)
  have edge_xa : s(x, a) ∈ c.edges := by simp [c]
  have edge_xb : s(x, b) ∈ c.edges := by
    simp only [c, q, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    exact .inr (.inr Sym2.eq_swap)
  rcases supp_c hz1 with rfl | hz1p <;> rcases supp_c hz2 with rfl | hz2p
  · exact (hadj.ne rfl).elim
  · rcases hp_supp z₂ hz2p with rfl | rfl | hz2C
    · exact edge_xa
    · exact edge_xb
    · exact (hz2C (.inr hadj.symm)).elim
  · rw [Sym2.eq_swap]
    rcases hp_supp z₁ hz1p with rfl | rfl | hz1C
    · exact edge_xa
    · exact edge_xb
    · exact (hz1C (.inr hadj)).elim
  · exact edges_sub (hp_cl.mem_edges hz1p hz2p hadj)

private lemma cycleGraph_mem_edges_add_one' (n : ℕ) (x : Fin (n + 3)) :
    s(x, x + 1) ∈ (cycleGraph.cycle n).edges := by
  rw [Walk.mk_mem_edges_iff_exists]
  have hget (k : ℕ) (hk : k ≤ n + 3) :
      ((cycleGraph.cycle n).getVert k).val = (n + 3 - k) % (n + 3) := by
    rw [cycleGraph.getVert_cycle hk]
  have h1 : (1 : Fin (n + 3)).val = 1 := by simp
  by_cases hxlast : x.val = n + 2
  · refine ⟨0, by simp, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget 0 (by omega), Fin.val_add, hxlast, h1, show n + 2 + 1 = n + 3 by omega]; rfl
    · rw [hget 1 (by omega), hxlast, show n + 3 - 1 = n + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨n + 2 - x.val, by simp; omega, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget _ (by omega), Fin.val_add, h1, show n + 3 - (n + 2 - x.val) = x.val + 1 by omega]
    · rw [hget _ (by omega), show n + 3 - (n + 2 - x.val + 1) = x.val by omega,
        Nat.mod_eq_of_lt x.isLt]

private lemma isChordalBipartite_closedNeighborBipartite (hG : G.IsStronglyChordal) :
    (closedNeighborBipartite G).IsChordalBipartite := by
  let B := closedNeighborBipartite G
  have hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    closedNeighborBipartite_isBipartiteWith G
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  refine ⟨hbip.isBipartite, fun m hm ↦ ⟨fun f ↦ ?_⟩⟩
  have : NeZero m := ⟨by omega⟩
  have h1_val : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  let transIso (r : Fin m) : cycleGraph m ≃g cycleGraph m :=
    { toEquiv :=
        { toFun := fun i ↦ r + i, invFun := fun i ↦ -r + i
          left_inv := fun i ↦ neg_add_cancel_left r i
          right_inv := fun i ↦ add_neg_cancel_left r i }
      map_rel_iff' := fun {i j} ↦ by
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_left_eq_sub] }
  let reflIso (r : Fin m) : cycleGraph m ≃g cycleGraph m :=
    { toEquiv :=
        { toFun := fun i ↦ r - i, invFun := fun i ↦ r - i
          left_inv := fun i ↦ sub_sub_cancel r i
          right_inv := fun i ↦ sub_sub_cancel r i }
      map_rel_iff' := fun {i j} ↦ by
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', sub_sub_sub_cancel_left, or_comm] }
  by_cases hover : ∃ x : V, Sum.inl x ∈ Set.range f ∧ Sum.inr x ∈ Set.range f
  · obtain ⟨x, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := hover
    have hadjB : B.Adj (f r₁) (f r₂) := by rw [hr₁, hr₂]; exact G.self_mem_closedNeighborSet x
    have h1eq : (⟨1, by omega⟩ : Fin m) = 1 := Fin.ext h1_val.symm
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (f.map_adj_iff.1 hadjB) with h12 | h21
    · let f' : cycleGraph m ↪g B := f.comp (transIso r₁).toEmbedding
      have hf'0 : f' ⟨0, by omega⟩ = .inl x := by change f (r₁ + 0) = .inl x; simpa using hr₁
      have hf'1 : f' ⟨1, by omega⟩ = .inr x := by
        change f (r₁ + ⟨1, by omega⟩) = .inr x; rw [h1eq, ← h12, hr₂]
      exact false_of_pinned_closedNeighborCycle hG.isChordal hm hf'0 hf'1
    · let f' : cycleGraph m ↪g B := f.comp (reflIso r₁).toEmbedding
      have hf'0 : f' ⟨0, by omega⟩ = .inl x := by change f (r₁ - 0) = .inl x; simpa using hr₁
      have hf'1 : f' ⟨1, by omega⟩ = .inr x := by
        change f (r₁ - ⟨1, by omega⟩) = .inr x; rw [h1eq, h21, add_sub_cancel_right, hr₂]
      exact false_of_pinned_closedNeighborCycle hG.isChordal hm hf'0 hf'1
  · let unsum : V ⊕ V → V := Sum.elim id id
    have hunsum_inj : Function.Injective (unsum ∘ f) := fun i j heq ↦ by
      dsimp only [Function.comp_apply, unsum] at heq
      rcases hi : f i with u | v <;> rcases hj : f j with u' | v' <;>
        rw [hi, hj] at heq <;> dsimp at heq <;> subst heq
      · exact f.injective (hi.trans hj.symm)
      · exact (hover ⟨u, ⟨i, hi⟩, ⟨j, hj⟩⟩).elim
      · exact (hover ⟨v, ⟨j, hj⟩, ⟨i, hi⟩⟩).elim
      · exact f.injective (hi.trans hj.symm)
    let gHom : cycleGraph m →g G :=
      { toFun := unsum ∘ f
        map_rel' := by
          intro i j hadjC
          have hadjB := f.map_adj_iff.2 hadjC
          have hne_v : unsum (f i) ≠ unsum (f j) := hunsum_inj.ne hadjC.ne
          change G.Adj (unsum (f i)) (unsum (f j))
          rcases hi : f i with u | v <;> rcases hj : f j with u' | v' <;> rw [hi, hj] at hadjB hne_v
          · cases hadjB
          · exact ((G.mem_closedNeighborSet u v').mp hadjB).resolve_left fun h ↦ hne_v h.symm
          · exact (((G.mem_closedNeighborSet u' v).mp hadjB).resolve_left hne_v).symm
          · cases hadjB }
    have flip {p q : V ⊕ V} (hpq : B.Adj p q) : Sum.isLeft q = !Sum.isLeft p := by
      rcases p with _ | _ <;> rcases q with _ | _ <;> first | rfl | cases hpq
    have hparity : ∀ r : ℕ, (hr : r < m) →
        Sum.isLeft (f ⟨r, hr⟩) = if r % 2 = 0 then Sum.isLeft (f 0) else !Sum.isLeft (f 0) := by
      intro r
      induction r with
      | zero => intro hr; simp [show (⟨0, hr⟩ : Fin m) = 0 from rfl]
      | succ r ih =>
        intro hr
        have hstep : (⟨r, by omega⟩ : Fin m) + 1 = ⟨r + 1, hr⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hr]
        have hadj : B.Adj (f ⟨r, by omega⟩) (f ⟨r + 1, hr⟩) :=
          f.map_adj_iff.2 (hstep ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨r, by omega⟩)
        rw [flip hadj, ih (by omega)]
        by_cases hev : r % 2 = 0
        · have hod : (r + 1) % 2 ≠ 0 := by omega
          simp [hev, hod]
        · have hev1 : (r + 1) % 2 = 0 := by omega
          simp [hev, hev1]
    have hm_even : Even m := by
      have hlast : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
        ext; simp [Fin.val_add, show m - 1 + 1 = m by omega]
      have hadj : B.Adj (f 0) (f ⟨m - 1, by omega⟩) :=
        f.map_adj_iff.2 (hlast ▸ (TauCeti.cycleGraph_adj_add_one (by omega) ⟨m - 1, by omega⟩).symm)
      by_contra hnot_even
      have hm1_ev : (m - 1) % 2 = 0 := by rw [Nat.even_iff] at hnot_even; omega
      have h1 := flip hadj
      rw [hparity (m - 1) (by omega)] at h1
      simp only [hm1_ev, ↓reduceIte] at h1
      cases h0 : Sum.isLeft (f 0) <;> rw [h0] at h1 <;> cases h1
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
    let c₀ := cycleGraph.cycle d
    let c := c₀.map gHom
    have hgHom_inj : Function.Injective gHom := hunsum_inj
    have hc_cyc : c.IsCycle := cycleGraph.isCycle_cycle.map hgHom_inj
    have hc_len : c.length = d + 3 := by simp [c, c₀]
    have hodd := hG.hasOddChord hc_cyc (by rw [hc_len]; exact hm_even) (by omega)
    obtain ⟨p, hp, q, hq, hpar_pq, hadjG, hnotMem⟩ := Walk.hasOddChord_iff_mod_two_ne.mp hodd
    rw [hc_len] at hp hq
    let ap : Fin (d + 3) := c₀.getVert p
    let aq : Fin (d + 3) := c₀.getVert q
    have mod2_vert (t : ℕ) (ht : t < d + 3) :
        (c₀.getVert t).val % 2 = (d + 3 - t) % 2 := by
      obtain ⟨k, hk⟩ := hm_even
      have hv : (c₀.getVert t).val = (d + 3 - t) % (d + 3) :=
        congrArg Fin.val (cycleGraph.getVert_cycle (n := d) (by omega))
      rw [hv]
      by_cases ht0 : t = 0
      · subst ht0; rw [Nat.sub_zero, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (a := d + 3 - t) (b := d + 3) (by omega)]
    have hpar_a : ap.val % 2 ≠ aq.val % 2 := by
      obtain ⟨k, hk⟩ := hm_even
      have hmp := mod2_vert p hp
      have hmq := mod2_vert q hq
      change (c₀.getVert p).val % 2 ≠ (c₀.getVert q).val % 2
      rw [hmp, hmq]; omega
    have hopp_B : Sum.isLeft (f ap) ≠ Sum.isLeft (f aq) := by
      have hp_par := hparity ap.val ap.isLt
      have hq_par := hparity aq.val aq.isLt
      change Sum.isLeft (f ⟨ap.val, ap.isLt⟩) ≠ Sum.isLeft (f ⟨aq.val, aq.isLt⟩)
      rw [hp_par, hq_par]
      by_cases hev_p : ap.val % 2 = 0
      · have hod_q : aq.val % 2 ≠ 0 := by omega
        simp only [hev_p, hod_q, ↓reduceIte]
        cases Sum.isLeft (f 0) <;> simp
      · have hev_q : aq.val % 2 = 0 := by omega
        simp only [hev_p, hev_q, ↓reduceIte]
        cases Sum.isLeft (f 0) <;> simp
    have hcp : c.getVert p = gHom ap := by simp [c, ap]
    have hcq : c.getVert q = gHom aq := by simp [c, aq]
    rw [hcp, hcq] at hadjG hnotMem
    have hadjB : B.Adj (f ap) (f aq) := by
      rcases hfa : f ap with u | v <;> rcases hfb : f aq with u' | v'
      · exact (hopp_B (by simp [hfa, hfb])).elim
      · exact .inr (by simpa [gHom, unsum, hfa, hfb] using hadjG)
      · exact .inr (by simpa [gHom, unsum, hfa, hfb] using hadjG : G.Adj v u').symm
      · exact (hopp_B (by simp [hfa, hfb])).elim
    have hadjC : (cycleGraph (d + 3)).Adj ap aq := f.map_adj_iff.1 hadjB
    have hmem_c0 : s(ap, aq) ∈ c₀.edges := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadjC with h1 | h2
      · rw [h1]; exact cycleGraph_mem_edges_add_one' d ap
      · rw [h2, Sym2.eq_swap]; exact cycleGraph_mem_edges_add_one' d aq
    apply hnotMem
    rw [Walk.edges_map, List.mem_map]
    exact ⟨s(ap, aq), hmem_c0, rfl⟩

/-- **Farber's Simple-Vertex Theorem**: every strongly chordal simple graph on a nonempty finite
vertex type possesses at least one simple vertex. -/
theorem IsStronglyChordal.exists_isSimpleVertex [Finite V] [Nonempty V]
    (hG : G.IsStronglyChordal) : ∃ v : V, G.IsSimpleVertex v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hB : (closedNeighborBipartite G).IsChordalBipartite :=
    isChordalBipartite_closedNeighborBipartite hG
  let A : V → V → Bool := fun u w ↦ decide (w ∈ G.closedNeighborSet u)
  let n := Fintype.card V
  obtain ⟨eR, eC, hDL⟩ := exists_isDoublyLexical_reindex A
  have hn_pos : 0 < n := Fintype.card_pos
  let eR' : Fin n → V ⊕ V := fun i ↦ .inl (eR i)
  let eC' : Fin n → V ⊕ V := fun j ↦ .inr (eC j)
  have heR' : Function.Injective eR' := Sum.inl_injective.comp eR.injective
  have heC' : Function.Injective eC' := Sum.inr_injective.comp eC.injective
  have hdisj : Disjoint (Set.range eR') (Set.range eC') :=
    Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h)
  have hindR : (closedNeighborBipartite G).IsIndepSet (Set.range eR') := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ hadj; cases hadj
  have hindC : (closedNeighborBipartite G).IsIndepSet (Set.range eC') := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ hadj; cases hadj
  let M : Fin n → Fin n → Bool := fun i j ↦ A (eR i) (eC j)
  have hM : ∀ i j, M i j = true ↔ (closedNeighborBipartite G).Adj (eR' i) (eC' j) :=
    fun _ _ ↦ decide_eq_true_iff
  have hnoΓ : ¬ HasGammaSubmatrix M :=
    not_hasGammaSubmatrix_of_isDoublyLexical hB heR' heC' hdisj hindR hindC hM hDL
  let i₀ : Fin n := ⟨0, hn_pos⟩
  refine ⟨eR i₀, isSimpleVertex_iff.mpr fun x y hx hy ↦ ?_⟩
  let j₁ : Fin n := eC.symm x
  let j₂ : Fin n := eC.symm y
  have hx_eq : eC j₁ = x := eC.apply_symm_apply x
  have hy_eq : eC j₂ = y := eC.apply_symm_apply y
  have hm01 : M i₀ j₁ = true := decide_eq_true_iff.mpr (hx_eq ▸ hx)
  have hm02 : M i₀ j₂ = true := decide_eq_true_iff.mpr (hy_eq ▸ hy)
  have sub_of_lt {ja jb : Fin n} (hjj : ja < jb) (h0a : M i₀ ja = true) (h0b : M i₀ jb = true) :
      G.closedNeighborSet (eC ja) ⊆ G.closedNeighborSet (eC jb) := by
    intro z hz
    by_contra hnot
    let iz : Fin n := eR.symm z
    have hiz_eq : eR iz = z := eR.apply_symm_apply z
    have hza : eC ja ∈ G.closedNeighborSet z := by
      rcases (G.mem_closedNeighborSet _ _).mp hz with heq | hadj
      · exact .inl heq.symm
      · exact .inr hadj.symm
    have hzb : eC jb ∉ G.closedNeighborSet z := fun hmem ↦ hnot (by
      rcases (G.mem_closedNeighborSet _ _).mp hmem with heq | hadj
      · exact .inl heq.symm
      · exact .inr hadj.symm)
    have hmia : M iz ja = true := decide_eq_true_iff.mpr (hiz_eq ▸ hza)
    have hmib : M iz jb = false := Bool.eq_false_iff.mpr (fun ht ↦
      hzb (hiz_eq ▸ decide_eq_true_iff.mp ht))
    have hiz_ne : iz ≠ i₀ := fun heq ↦ by rw [heq, h0b] at hmib; cases hmib
    have hiz_gt : i₀ < iz := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hiz_ne (Fin.ext h0))
    exact hnoΓ (hasGammaSubmatrix_iff.mpr ⟨i₀, iz, ja, jb, hiz_gt, hjj, h0a, h0b, hmia, hmib⟩)
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · rw [← hx_eq, ← hy_eq]; exact .inl (sub_of_lt hlt hm01 hm02)
  · rw [← hx_eq, ← hy_eq, heq]; exact .inl Set.Subset.rfl
  · rw [← hx_eq, ← hy_eq]; exact .inr (sub_of_lt hgt hm02 hm01)

private lemma exists_isStrongElimination_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W), Fintype.card W = n →
      H.IsStronglyChordal → ∃ σ : Fin n ≃ W, H.IsStrongElimination σ
  | 0, W, _, _, hn, _ =>
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    ⟨Equiv.equivOfIsEmpty (Fin 0) W, isStrongElimination_iff.mpr fun i ↦ Fin.elim0 i⟩
  | m + 1, W, _, H, hn, hH => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hH.exists_isSimpleVertex
    let U : Set W := {v₀}ᶜ
    have hcardU : Fintype.card U = m := by
      have h1 : Fintype.card U = Fintype.card W - 1 := by
        simpa [U] using Fintype.card_compl_set ({v₀} : Set W)
      omega
    obtain ⟨τ, hτ⟩ := exists_isStrongElimination_aux m (H.induce U) hcardU (hH.induce U)
    let eOpt : Option U ≃ W :=
      { toFun := fun o ↦ o.elim v₀ Subtype.val
        invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
        left_inv := fun | none => by simp | some u => by simp [show u.val ≠ v₀ from u.property]
        right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
    let σ : Fin (m + 1) ≃ W := (finSuccEquiv m).trans ((Equiv.optionCongr τ).trans eOpt)
    have hσ0 : σ 0 = v₀ := by simp [σ, eOpt]
    have hσs (r : Fin m) : σ r.succ = (τ r).val := by simp [σ, eOpt]
    have mem_ind {a b : U} :
        b ∈ (H.induce U).closedNeighborSet a ↔ b.val ∈ H.closedNeighborSet a.val := by
      simp [mem_closedNeighborSet, Subtype.ext_iff]
    refine ⟨σ, isStrongElimination_iff.mpr fun i j k hij hik hj hk ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      rw [hσ0] at hj hk
      rcases (isSimpleVertex_iff.mp hv₀) hj hk with hsub1 | hsub2
      · exact .inl fun l _ hl ↦ hsub1 hl
      · exact .inr fun l _ hl ↦ hsub2 hl
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_le.mpr (Fin.succ_pos i') hij).elim
      | succ j' =>
        cases k using Fin.cases with
        | zero => exact (Fin.not_le.mpr (Fin.succ_pos i') hik).elim
        | succ k' =>
          rw [hσs] at hj hk
          rcases (isStrongElimination_iff.mp hτ) (Fin.succ_le_succ_iff.mp hij)
              (Fin.succ_le_succ_iff.mp hik) (mem_ind.mpr hj) (mem_ind.mpr hk) with h1 | h2
          · left; intro l hil hl
            cases l using Fin.cases with
            | zero => exact (Fin.not_le.mpr (Fin.succ_pos i') hil).elim
            | succ l' =>
              rw [hσs] at hl ⊢
              exact mem_ind.mp (h1 l' (Fin.succ_le_succ_iff.mp hil) (mem_ind.mpr hl))
          · right; intro l hil hl
            cases l using Fin.cases with
            | zero => exact (Fin.not_le.mpr (Fin.succ_pos i') hil).elim
            | succ l' =>
              rw [hσs] at hl ⊢
              exact mem_ind.mp (h2 l' (Fin.succ_le_succ_iff.mp hil) (mem_ind.mpr hl))

/-- **Farber's Strong Elimination Theorem**: every strongly chordal simple graph on a finite vertex
type `V` admits a strong elimination ordering `σ : Fin (Fintype.card V) ≃ V`. -/
theorem IsStronglyChordal.exists_isStrongElimination [Fintype V] (hG : G.IsStronglyChordal) :
    ∃ σ : Fin (Fintype.card V) ≃ V, G.IsStrongElimination σ :=
  exists_isStrongElimination_aux (Fintype.card V) G rfl hG

/-- **Farber's Strong Elimination Characterization**: a simple graph `G` on a finite vertex type
`V` is strongly chordal if and only if `G` admits a strong elimination ordering
`σ : Fin (Fintype.card V) ≃ V`. -/
theorem isStronglyChordal_iff_exists_isStrongElimination [Fintype V] :
    G.IsStronglyChordal ↔ ∃ σ : Fin (Fintype.card V) ≃ V, G.IsStrongElimination σ :=
  ⟨IsStronglyChordal.exists_isStrongElimination, fun ⟨_, hσ⟩ ↦ hσ.isStronglyChordal⟩

end FarberCharacterization

section DominationPackingDuality

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_ge_mem_inter_closedNeighborSet_of_isPerfectElimination {n : ℕ}
    {σ : Fin n ≃ V} (hpeo : G.IsPerfectElimination σ) {i w z : Fin n} (hiw : i ≤ w) (hiz : i ≤ z)
    (hndisj : ¬ Disjoint (G.closedNeighborSet (σ w)) (G.closedNeighborSet (σ z))) :
    ∃ k : Fin n, i ≤ k ∧
      σ k ∈ G.closedNeighborSet (σ w) ∧ σ k ∈ G.closedNeighborSet (σ z) := by
  classical
  obtain ⟨u, huw, huz⟩ := Set.not_disjoint_iff.mp hndisj
  let M : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
    σ k ∈ G.closedNeighborSet (σ w) ∧ σ k ∈ G.closedNeighborSet (σ z)
  have hMne : M.Nonempty := ⟨σ.symm u, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa using huw, by simpa using huz⟩⟩
  let m : Fin n := M.max' hMne
  obtain ⟨hmw, hmz⟩ := (Finset.mem_filter.mp (M.max'_mem hMne)).2
  refine ⟨m, ?_, hmw, hmz⟩
  by_contra hlt
  have hmi : m < i := Fin.not_le.mp hlt
  have hmw_lt : m < w := lt_of_lt_of_le hmi hiw
  have hmz_lt : m < z := lt_of_lt_of_le hmi hiz
  by_cases hwz : w = z
  · subst hwz
    have hwM : w ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      G.self_mem_closedNeighborSet _, G.self_mem_closedNeighborSet _⟩
    exact absurd (M.le_max' w hwM) (not_le_of_gt hmw_lt)
  · have hadj_mw : G.Adj (σ m) (σ w) := by
      rcases (G.mem_closedNeighborSet _ _).mp hmw with heq | hadj
      · exact (ne_of_lt hmw_lt (σ.injective heq)).elim
      · exact hadj.symm
    have hadj_mz : G.Adj (σ m) (σ z) := by
      rcases (G.mem_closedNeighborSet _ _).mp hmz with heq | hadj
      · exact (ne_of_lt hmz_lt (σ.injective heq)).elim
      · exact hadj.symm
    have hadj_wz : G.Adj (σ w) (σ z) :=
      (isPerfectElimination_iff.mp hpeo) hmw_lt hmz_lt hwz hadj_mw hadj_mz
    have hwM : w ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      G.self_mem_closedNeighborSet _, .inr hadj_wz.symm⟩
    exact absurd (M.le_max' w hwM) (not_le_of_gt hmw_lt)

private lemma exists_max_closedNeighbor_of_isStrongElimination {n : ℕ} {σ : Fin n ≃ V}
    (hσ : G.IsStrongElimination σ) :
    ∃ f : Fin n → Fin n, ∀ i : Fin n,
      i ≤ f i ∧ σ (f i) ∈ G.closedNeighborSet (σ i) ∧
        ∀ z : Fin n, i ≤ z →
          ¬ Disjoint (G.closedNeighborSet (σ i)) (G.closedNeighborSet (σ z)) →
            σ z ∈ G.closedNeighborSet (σ (f i)) := by
  classical
  have hpeo := hσ.isPerfectElimination
  have hex : ∀ i : Fin n, ∃ k₀ : Fin n,
      i ≤ k₀ ∧ σ k₀ ∈ G.closedNeighborSet (σ i) ∧
        ∀ z : Fin n, i ≤ z →
          ¬ Disjoint (G.closedNeighborSet (σ i)) (G.closedNeighborSet (σ z)) →
            σ z ∈ G.closedNeighborSet (σ k₀) := by
    intro i
    let Si : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
      i ≤ k ∧ σ k ∈ G.closedNeighborSet (σ i)
    have hSi_ne : Si.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, G.self_mem_closedNeighborSet _⟩⟩
    let Ni (k : Fin n) : Finset (Fin n) := Finset.univ.filter fun l : Fin n ↦
      i ≤ l ∧ σ l ∈ G.closedNeighborSet (σ k)
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Si.exists_max_image (fun k ↦ (Ni k).card) hSi_ne
    obtain ⟨hi_k₀, hk₀_N⟩ := (Finset.mem_filter.mp hk₀_mem).2
    refine ⟨k₀, hi_k₀, hk₀_N, fun z hiz hndisj ↦ ?_⟩
    obtain ⟨k, hik, hki, hkz⟩ :=
      exists_ge_mem_inter_closedNeighborSet_of_isPerfectElimination hpeo le_rfl hiz hndisj
    have hk_Si : k ∈ Si := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hki⟩
    have hcard_le : (Ni k).card ≤ (Ni k₀).card := hk₀_max k hk_Si
    have hsub : Ni k ⊆ Ni k₀ := by
      rcases (isStrongElimination_iff.mp hσ) hik hi_k₀ hki hk₀_N with hsub1 | hsub2
      · intro l hl
        obtain ⟨hil, hlk⟩ := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hsub1 l hil hlk⟩
      · have hsub' : Ni k₀ ⊆ Ni k := fun l hl ↦ by
          obtain ⟨hil, hlk0⟩ := (Finset.mem_filter.mp hl).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hsub2 l hil hlk0⟩
        rw [Finset.eq_of_subset_of_card_le hsub' hcard_le]
    have hz_k : z ∈ Ni k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiz, by
      rcases (G.mem_closedNeighborSet _ _).mp hkz with heq | hadj
      · exact .inl heq.symm
      · exact .inr hadj.symm⟩
    exact (Finset.mem_filter.mp (hsub hz_k)).2.2
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

/-- **Farber's Subset Domination–Packing Duality Theorem**: for every finite strongly chordal
simple graph `G` and every target vertex subset `X ⊆ V`, the subset domination number equals the
subset packing number: `G.subsetDominationNumber X = G.subsetPackingNumber X`. -/
theorem IsStronglyChordal.subsetDominationNumber_eq_subsetPackingNumber [Fintype V]
    (hG : G.IsStronglyChordal) (X : Set V) :
    G.subsetDominationNumber X = G.subsetPackingNumber X := by
  classical
  refine le_antisymm ?_ (G.subsetPackingNumber_le_subsetDominationNumber X)
  obtain ⟨σ, hσ⟩ := hG.exists_isStrongElimination
  obtain ⟨f, hf⟩ := exists_max_closedNeighbor_of_isStrongElimination hσ
  let idxSum (P : Finset V) : ℕ := ∑ v ∈ P, (σ.symm v).val
  let Wset : Set ℕ := {s | ∃ P : Finset V,
    G.IsSubsetTwoPacking X (P : Set V) ∧ P.card = G.subsetPackingNumber X ∧ idxSum P = s}
  obtain ⟨P₀, hP₀, hP₀_card⟩ := G.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber X
  obtain ⟨P, hP_sub, hP_card, hP_eq⟩ := Nat.sInf_mem (s := Wset) ⟨idxSum P₀, P₀, hP₀, hP₀_card, rfl⟩
  have hP_min : ∀ Q : Finset V,
      G.IsSubsetTwoPacking X (Q : Set V) → Q.card = G.subsetPackingNumber X →
        idxSum P ≤ idxSum Q :=
    fun Q hQ hQc ↦ hP_eq ▸ Nat.sInf_le ⟨Q, hQ, hQc, rfl⟩
  let D : Finset V := P.image fun v ↦ σ (f (σ.symm v))
  have hD_card : D.card ≤ G.subsetPackingNumber X := Finset.card_image_le.trans_eq hP_card
  refine (G.subsetDominationNumber_le_of_isSubsetDominatingSet ?_).trans hD_card
  rw [isSubsetDominatingSet_def, setClosedNeighborSet_eq_biUnion_closedNeighborSet]
  intro w hwX
  by_contra hw_nodom
  have hnodom : ∀ d ∈ D, w ∉ G.closedNeighborSet d := fun d hd hmem ↦
    hw_nodom (Set.mem_iUnion₂.mpr ⟨d, hd, hmem⟩)
  let iw := σ.symm w
  have hσ_iw : σ iw = w := σ.apply_symm_apply w
  have hw_notMem_P : w ∉ P := fun hwP ↦ by
    have hdD : σ (f iw) ∈ D := Finset.mem_image_of_mem _ hwP
    have hself : w ∈ G.closedNeighborSet (σ (f iw)) := by
      rcases (G.mem_closedNeighborSet _ _).mp (hf iw).2.1 with heq | hadj
      · exact hσ_iw ▸ heq ▸ G.self_mem_closedNeighborSet _
      · exact .inr (hσ_iw ▸ hadj.symm)
    exact hnodom _ hdD hself
  have hnot_pack : ¬ G.IsTwoPacking ((insert w P : Finset V) : Set V) := by
    intro hpack
    have hsubX : ((insert w P : Finset V) : Set V) ⊆ X := by
      rw [Finset.coe_insert]; exact Set.insert_subset hwX hP_sub.1
    have hle := G.le_subsetPackingNumber_of_isSubsetTwoPacking ⟨hsubX, hpack⟩
    rw [Finset.card_insert_of_notMem hw_notMem_P, hP_card] at hle
    omega
  have hex_conflict : ∃ z ∈ P, ¬ Disjoint (G.closedNeighborSet w) (G.closedNeighborSet z) := by
    by_contra! hall_disj
    apply hnot_pack
    rw [Finset.coe_insert, isTwoPacking_iff]
    intro a ha b hb hne
    rcases Set.mem_insert_iff.mp ha with rfl | haP <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbP
    · exact (hne rfl).elim
    · exact hall_disj b hbP
    · exact (hall_disj a haP).symm
    · exact hP_sub.2 haP hbP hne
  obtain ⟨z, hzP, hz_ndisj⟩ := hex_conflict
  have conflict_prop {u : V} (huP : u ∈ P)
      (hu_ndisj : ¬ Disjoint (G.closedNeighborSet w) (G.closedNeighborSet u)) :
      iw < σ.symm u ∧ σ (f iw) ∈ G.closedNeighborSet u := by
    let iu := σ.symm u
    have hσ_iu : σ iu = u := σ.apply_symm_apply u
    have hlt : iw < iu := by
      by_contra hnot_lt
      have hle : iu ≤ iw := le_of_not_gt hnot_lt
      have hnd' : ¬ Disjoint (G.closedNeighborSet (σ iu)) (G.closedNeighborSet (σ iw)) := by
        rw [hσ_iu, hσ_iw]; exact fun hd ↦ hu_ndisj hd.symm
      have hw_in : w ∈ G.closedNeighborSet (σ (f iu)) := hσ_iw ▸ (hf iu).2.2 iw hle hnd'
      exact hnodom (σ (f iu)) (Finset.mem_image_of_mem _ huP) hw_in
    have hnd'' : ¬ Disjoint (G.closedNeighborSet (σ iw)) (G.closedNeighborSet (σ iu)) := by
      rw [hσ_iw, hσ_iu]; exact hu_ndisj
    have hu_in : u ∈ G.closedNeighborSet (σ (f iw)) := hσ_iu ▸ (hf iw).2.2 iu (le_of_lt hlt) hnd''
    refine ⟨hlt, ?_⟩
    rcases (G.mem_closedNeighborSet _ _).mp hu_in with heq | hadj
    · exact .inl heq.symm
    · exact .inr hadj.symm
  obtain ⟨hiw_lt_iz, hf_in_z⟩ := conflict_prop hzP hz_ndisj
  have herase_disj : ∀ u ∈ P.erase z, Disjoint (G.closedNeighborSet w) (G.closedNeighborSet u) := by
    intro u hu
    obtain ⟨huz, huP⟩ := Finset.mem_erase.mp hu
    by_contra hu_nd
    obtain ⟨-, hf_in_u⟩ := conflict_prop huP hu_nd
    exact Set.disjoint_left.mp (hP_sub.2 hzP huP huz.symm) hf_in_z hf_in_u
  let P' : Finset V := insert w (P.erase z)
  have hw_not_erase : w ∉ P.erase z := fun h ↦ hw_notMem_P (Finset.mem_of_mem_erase h)
  have hP'_subX : (P' : Set V) ⊆ X := by
    rw [Finset.coe_insert, Finset.coe_erase]
    exact Set.insert_subset hwX (Set.sdiff_subset.trans hP_sub.1)
  have hP'_pack : G.IsTwoPacking (P' : Set V) := by
    rw [Finset.coe_insert, isTwoPacking_iff]
    intro a ha b hb hne
    rcases Set.mem_insert_iff.mp ha with rfl | haE <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbE
    · exact (hne rfl).elim
    · exact herase_disj b hbE
    · exact (herase_disj a haE).symm
    · exact hP_sub.2 (Finset.mem_of_mem_erase haE) (Finset.mem_of_mem_erase hbE) hne
  have hP'_card : P'.card = G.subsetPackingNumber X := by
    rw [Finset.card_insert_of_notMem hw_not_erase, Finset.card_erase_add_one hzP, hP_card]
  have hle_sum := hP_min P' ⟨hP'_subX, hP'_pack⟩ hP'_card
  have hsum_P : idxSum P = (σ.symm z).val + ∑ v ∈ P.erase z, (σ.symm v).val :=
    (Finset.add_sum_erase _ _ hzP).symm
  have hsum_P' : idxSum P' = iw.val + ∑ v ∈ P.erase z, (σ.symm v).val :=
    Finset.sum_insert hw_not_erase
  have hlt_val : iw.val < (σ.symm z).val := hiw_lt_iz
  omega

/-- **Farber's Domination–Packing Theorem**: every finite strongly chordal simple graph `G` has
equal domination number and packing number: `G.dominationNumber = G.packingNumber`. -/
theorem IsStronglyChordal.dominationNumber_eq_packingNumber [Fintype V]
    (hG : G.IsStronglyChordal) : G.dominationNumber = G.packingNumber := by
  simpa using hG.subsetDominationNumber_eq_subsetPackingNumber Set.univ

end DominationPackingDuality

section BipartiteSplitAndWitnesses

variable {V : Type*}

/-- Given a simple graph `G` and a vertex subset `A ⊆ V`, `G.bipartiteSplit A` is the simple graph
obtained from `G` by completing `A` into a clique while retaining all edges of `G`. -/
def bipartiteSplit (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ A ∧ v ∈ A)
  symm := ⟨fun _ _ h ↦ h.imp Adj.symm fun ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.elim G.irrefl fun ⟨hne, _, _⟩ ↦ hne rfl⟩

lemma bipartiteSplit_def (G : SimpleGraph V) (A : Set V) :
    (G.bipartiteSplit A).Adj = fun u v ↦ G.Adj u v ∨ (u ≠ v ∧ u ∈ A ∧ v ∈ A) := by rfl

@[simp, grind =]
theorem bipartiteSplit_adj {G : SimpleGraph V} {A : Set V} {u v : V} :
    (G.bipartiteSplit A).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ u ∈ A ∧ v ∈ A) := by rfl

/-- Every simple graph `G` is a spanning subgraph of `G.bipartiteSplit A`. -/
theorem le_bipartiteSplit (G : SimpleGraph V) (A : Set V) : G ≤ G.bipartiteSplit A :=
  fun _ _ h ↦ (bipartiteSplit_adj.mpr (.inl h))

/-- In `G.bipartiteSplit A`, the vertex subset `A` is a clique. -/
theorem isClique_bipartiteSplit (G : SimpleGraph V) (A : Set V) :
    (G.bipartiteSplit A).IsClique A :=
  fun _ hu _ hv hne ↦ bipartiteSplit_adj.mpr (.inr ⟨hne, hu, hv⟩)

/-- Splitting along the empty set leaves `G` unchanged. -/
@[simp]
theorem bipartiteSplit_empty (G : SimpleGraph V) : G.bipartiteSplit ∅ = G := by
  ext u v; simp

/-- When `G` is bipartite with parts `(A, B)`, `B` remains an independent set in
`G.bipartiteSplit A`, making `G.bipartiteSplit A` a split graph on `(A, B)`. -/
theorem IsBipartiteWith.isIndepSet_bipartiteSplit {G : SimpleGraph V} {A B : Set V}
    (hG : G.IsBipartiteWith A B) : (G.bipartiteSplit A).IsIndepSet B := by
  intro u hu v hv _ hadj
  rcases bipartiteSplit_adj.mp hadj with hadjG | ⟨_, huA, _⟩
  · exact Set.disjoint_left.mp hG.symm.disjoint hv (hG.symm.mem_of_mem_adj hu hadjG)
  · exact Set.disjoint_left.mp hG.disjoint huA hu

/-- The `3`-sun (trampoline) graph on `Fin 6`, constructed as `(cycleGraph 6).bipartiteSplit` on
the odd-indexed color class `{1, 3, 5}`. -/
def sunGraphThree : SimpleGraph (Fin 6) :=
  (cycleGraph 6).bipartiteSplit {(1 : Fin 6), 3, 5}

private def sunAdjBool (a b : Fin 6) : Bool :=
  decide ((a - b = 1 ∨ b - a = 1) ∨
    (a ≠ b ∧ (a = 1 ∨ a = 3 ∨ a = 5) ∧ (b = 1 ∨ b = 3 ∨ b = 5)))

private lemma sunGraphThree_adj_iff_bool (a b : Fin 6) :
    sunGraphThree.Adj a b ↔ sunAdjBool a b = true := by
  simp [sunGraphThree, sunAdjBool, cycleGraph_adj]

private def sunOrderFun : Fin 6 → Fin 6
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 5

private def sunOrderInv : Fin 6 → Fin 6
  | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 5

/-- The `3`-sun graph `sunGraphThree` is chordal. -/
theorem isChordal_sunGraphThree : sunGraphThree.IsChordal := by
  rw [isChordal_iff_exists_isPerfectElimination]
  let σ : Fin 6 ≃ Fin 6 :=
    { toFun := sunOrderFun
      invFun := sunOrderInv
      left_inv := by decide
      right_inv := by decide }
  refine ⟨σ, isPerfectElimination_iff.mpr ?_⟩
  have hdec : ∀ i j k : Fin 6, i < j → i < k → j ≠ k →
      sunAdjBool (sunOrderFun i) (sunOrderFun j) = true →
      sunAdjBool (sunOrderFun i) (sunOrderFun k) = true →
      sunAdjBool (sunOrderFun j) (sunOrderFun k) = true := by decide
  intro i j k hij hik hjk hj hk
  exact (sunGraphThree_adj_iff_bool _ _).mpr
    (hdec i j k hij hik hjk ((sunGraphThree_adj_iff_bool _ _).mp hj)
      ((sunGraphThree_adj_iff_bool _ _).mp hk))

private def sunClosedBool (a b : Fin 6) : Bool :=
  decide (b = a) || sunAdjBool a b

private lemma mem_closedNeighborSet_sunGraphThree_iff (a b : Fin 6) :
    b ∈ sunGraphThree.closedNeighborSet a ↔ sunClosedBool a b = true := by
  simp [mem_closedNeighborSet, sunClosedBool, sunGraphThree_adj_iff_bool]

/-- No vertex of the `3`-sun graph `sunGraphThree` is a simple vertex. -/
theorem not_isSimpleVertex_sunGraphThree (v : Fin 6) : ¬ sunGraphThree.IsSimpleVertex v := by
  rw [isSimpleVertex_iff]
  have hdec : ∀ w : Fin 6, ∃ x y : Fin 6,
      sunClosedBool w x = true ∧ sunClosedBool w y = true ∧
      (∃ z₁ : Fin 6, sunClosedBool x z₁ = true ∧ sunClosedBool y z₁ = false) ∧
      (∃ z₂ : Fin 6, sunClosedBool y z₂ = true ∧ sunClosedBool x z₂ = false) := by decide
  intro hall
  obtain ⟨x, y, hx, hy, ⟨z₁, hz1x, hz1y⟩, ⟨z₂, hz2y, hz2x⟩⟩ := hdec v
  rcases hall ((mem_closedNeighborSet_sunGraphThree_iff v x).mpr hx)
      ((mem_closedNeighborSet_sunGraphThree_iff v y).mpr hy) with hxy | hyx
  · have hz := (mem_closedNeighborSet_sunGraphThree_iff y z₁).mp
      (hxy ((mem_closedNeighborSet_sunGraphThree_iff x z₁).mpr hz1x))
    rw [hz1y] at hz; cases hz
  · have hz := (mem_closedNeighborSet_sunGraphThree_iff x z₂).mp
      (hyx ((mem_closedNeighborSet_sunGraphThree_iff y z₂).mpr hz2y))
    rw [hz2x] at hz; cases hz

/-- The `3`-sun graph `sunGraphThree` is chordal but not strongly chordal. -/
theorem not_isStronglyChordal_sunGraphThree : ¬ sunGraphThree.IsStronglyChordal := fun h ↦ by
  obtain ⟨v, hv⟩ := h.exists_isSimpleVertex
  exact not_isSimpleVertex_sunGraphThree v hv

private def diamondClosedBool (a b : Fin 4) : Bool :=
  decide (b = a ∨ (a - b = 1 ∨ b - a = 1) ∨
    (a ≠ b ∧ (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)))

private def diamondOrderFun : Fin 4 → Fin 4
  | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2

private def diamondOrderInv : Fin 4 → Fin 4
  | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1

/-- The `4`-vertex diamond graph `(cycleGraph 4).bipartiteSplit {0, 2}` is strongly chordal. -/
theorem isStronglyChordal_diamond :
    ((cycleGraph 4).bipartiteSplit {(0 : Fin 4), 2}).IsStronglyChordal := by
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := diamondOrderFun
      invFun := diamondOrderInv
      left_inv := by decide
      right_inv := by decide }
  refine IsStrongElimination.isStronglyChordal (σ := σ) (isStrongElimination_iff.mpr ?_)
  have mem_d (a b : Fin 4) :
      b ∈ ((cycleGraph 4).bipartiteSplit {(0 : Fin 4), 2}).closedNeighborSet a ↔
        diamondClosedBool a b = true := by
    simp [mem_closedNeighborSet, cycleGraph_adj, diamondClosedBool]
  have hdec : ∀ i j k : Fin 4, i ≤ j → i ≤ k →
      diamondClosedBool (diamondOrderFun i) (diamondOrderFun j) = true →
      diamondClosedBool (diamondOrderFun i) (diamondOrderFun k) = true →
      (∀ l : Fin 4, i ≤ l →
        diamondClosedBool (diamondOrderFun j) (diamondOrderFun l) = true →
        diamondClosedBool (diamondOrderFun k) (diamondOrderFun l) = true) ∨
      (∀ l : Fin 4, i ≤ l →
        diamondClosedBool (diamondOrderFun k) (diamondOrderFun l) = true →
        diamondClosedBool (diamondOrderFun j) (diamondOrderFun l) = true) := by decide
  intro i j k hij hik hj hk
  rcases hdec i j k hij hik ((mem_d _ _).mp hj) ((mem_d _ _).mp hk) with h1 | h2
  · exact .inl fun l hil hl ↦ (mem_d _ _).mpr (h1 l hil ((mem_d _ _).mp hl))
  · exact .inr fun l hil hl ↦ (mem_d _ _).mpr (h2 l hil ((mem_d _ _).mp hl))

end BipartiteSplitAndWitnesses

end SimpleGraph
