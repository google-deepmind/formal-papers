module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Erdős–Gallai Path Theorem and Bondy–Simonovits Even-Cycle Theorem

This module proves the Erdős–Gallai path theorem in `SimpleGraph.pathGraph`-free form (bridging
directly to `PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques`) and the
Bondy–Simonovits even-cycle theorem bounding `|E(G)|` in a finite `C_{2k}`-free graph for `k ≥ 2`.

The proof of the Bondy–Simonovits bound uses three elementary ingredients:
1. **Max-cut bipartite subgraph**: every finite graph contains a spanning bipartite subgraph with
   at least half as many edges (`SimpleGraph.exists_isBipartite_le_two_mul_card_edgeFinset_ge`).
2. **Vertex peeling**: every finite graph with `d * |V| < |E|` contains a nonempty induced subgraph
   of minimum degree at least `d + 1`
   (`SimpleGraph.exists_induce_minDegree_ge_of_card_edgeFinset_gt`).
3. **BFS layers and bichromatic greedy paths**: in a bipartite graph of minimum degree `≥ d + 1`,
   exponential expansion locates adjacent BFS layers `L_j, L_{j+1}` (`1 ≤ j ≤ k - 1`) with average
   degree `> 4k`. Peeling to minimum degree `≥ 2k + 1`, restricting to a connected component `K_0`,
   coloring `L_j ∩ V(K_0)` by minimal common-ancestor branches in the BFS tree, and extending a
   greedy alternating path of length `2(k - d*)` between differently colored vertices closes up
   with two BFS tree paths into a cycle of length `2k`.

## Main declarations

* `SimpleGraph.pathGraph_isContained_iff_exists_isPath`,
  `SimpleGraph.free_pathGraph_iff_isPathGraphFree`:
  equivalence between `pathGraph r` containment/freeness and simple path walks of length `r - 1`.
* `SimpleGraph.two_mul_card_edgeFinset_le_of_free_pathGraph`,
  `SimpleGraph.card_edgeFinset_le_div_two_of_free_pathGraph`,
  `SimpleGraph.card_edgeFinset_le_of_free_pathGraph`: Erdős–Gallai path theorem (`2 ≤ r`).
* `SimpleGraph.exists_isBipartite_le_two_mul_card_edgeFinset_ge`: max-cut bipartite subgraph.
* `SimpleGraph.exists_induce_minDegree_ge_of_card_edgeFinset_gt`: vertex-peeling core lemma.
* `SimpleGraph.card_edgeFinset_le_of_free_cycleGraph_two_mul`,
  `SimpleGraph.exists_card_edgeFinset_le_of_free_cycleGraph_two_mul`,
  `SimpleGraph.extremalNumber_cycleGraph_two_mul_le`,
  `SimpleGraph.isBigO_extremalNumber_cycleGraph_two_mul`: Bondy–Simonovits even-cycle theorem,
  existential-constant form, extremal-number bound, and asymptotic `IsBigO` bound (`2 ≤ k`).
* `SimpleGraph.free_cycleGraph_four_completeBipartiteGraph_one_three`,
  `SimpleGraph.not_free_cycleGraph_four_completeBipartiteGraph_two_two`,
  `SimpleGraph.exists_free_pathGraph_three_eq_bound_fin_four`,
  `SimpleGraph.not_free_pathGraph_three_top_fin_three`: concrete positive and negative witnesses.
-/

@[expose] public section

open Finset Filter Asymptotics

namespace SimpleGraph

/-! ### Erdős–Gallai path theorem via `pathGraph` -/

section ErdosGallaiPaths

variable {V : Type*} {G : SimpleGraph V}

private def pathGraphWalkAux (r : ℕ) :
    ∀ (k : ℕ) (hk : k < r), (pathGraph r).Walk ⟨k, hk⟩ ⟨0, Nat.zero_lt_of_lt hk⟩
  | 0, _ => .nil
  | k + 1, hk =>
    .cons (by simp [pathGraph_adj]) (pathGraphWalkAux r k (Nat.lt_of_succ_lt hk))

private lemma pathGraphWalkAux_length (r : ℕ) :
    ∀ (k : ℕ) (hk : k < r), (pathGraphWalkAux r k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [pathGraphWalkAux, pathGraphWalkAux_length r k (Nat.lt_of_succ_lt hk)]

private lemma pathGraphWalkAux_support_le (r : ℕ) :
    ∀ (k : ℕ) (hk : k < r) {x : Fin r}, x ∈ (pathGraphWalkAux r k hk).support → x.val ≤ k
  | 0, _, x, hx => by
    simp only [pathGraphWalkAux, Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact le_rfl
  | k + 1, hk, x, hx => by
    simp only [pathGraphWalkAux, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (pathGraphWalkAux_support_le r k (Nat.lt_of_succ_lt hk) hx).trans (Nat.le_succ k)

private lemma pathGraphWalkAux_isPath (r : ℕ) :
    ∀ (k : ℕ) (hk : k < r), (pathGraphWalkAux r k hk).IsPath
  | 0, _ => .nil
  | k + 1, hk =>
    (pathGraphWalkAux_isPath r k (Nat.lt_of_succ_lt hk)).cons fun hmem ↦ by
      have hle := pathGraphWalkAux_support_le r k (Nat.lt_of_succ_lt hk) hmem
      change k + 1 ≤ k at hle
      omega

/-- For `1 ≤ r`, a graph `G` contains a copy of `pathGraph r` if and only if it contains a simple
path walk of length `r - 1`. -/
theorem pathGraph_isContained_iff_exists_isPath {r : ℕ} (hr : 1 ≤ r) :
    pathGraph r ⊑ G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = r - 1 := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨_, _, p, hp, hlen⟩ ↦ ?_⟩
  · let q := pathGraphWalkAux r (r - 1) (by omega)
    exact ⟨f ⟨r - 1, by omega⟩, f ⟨0, by omega⟩, q.map f.toHom,
      (pathGraphWalkAux_isPath r (r - 1) (by omega)).map f.injective,
      by simp [q, pathGraphWalkAux_length]⟩
  · have hp' := hp.isContained_pathGraph
    rwa [show p.length + 1 = r by omega] at hp'

/-- For `1 ≤ r`, `(pathGraph r).Free G` is equivalent to `G.IsPathGraphFree (r - 1)`. -/
theorem free_pathGraph_iff_isPathGraphFree {r : ℕ} (hr : 1 ≤ r) :
    (pathGraph r).Free G ↔ G.IsPathGraphFree (r - 1) := by
  rw [Free, pathGraph_isContained_iff_exists_isPath hr,
    isPathGraphFree_iff_not_exists_isPath_length_eq]

/-- **Erdős–Gallai path theorem** (integer form): for `2 ≤ r`, every finite `pathGraph r`-free
graph `G` satisfies `2 * |E(G)| ≤ (r - 2) * |V(G)|`. -/
theorem two_mul_card_edgeFinset_le_of_free_pathGraph [Fintype V] [Fintype G.edgeSet]
    {r : ℕ} (hr : 2 ≤ r) (hG : (pathGraph r).Free G) :
    2 * G.edgeFinset.card ≤ (r - 2) * Fintype.card V := by
  have hpf : G.IsPathGraphFree (r - 1) := (free_pathGraph_iff_isPathGraphFree (by omega)).mp hG
  simpa [show r - 1 - 1 = r - 2 by omega] using hpf.two_mul_card_edgeFinset_le (by omega)

/-- **Erdős–Gallai path theorem** (natural division form): for `2 ≤ r`, every finite
`pathGraph r`-free graph `G` satisfies `|E(G)| ≤ (r - 2) * |V(G)| / 2`. -/
theorem card_edgeFinset_le_div_two_of_free_pathGraph [Fintype V] [Fintype G.edgeSet]
    {r : ℕ} (hr : 2 ≤ r) (hG : (pathGraph r).Free G) :
    G.edgeFinset.card ≤ (r - 2) * Fintype.card V / 2 := by
  have h := two_mul_card_edgeFinset_le_of_free_pathGraph hr hG
  omega

/-- **Erdős–Gallai path theorem** (real form): for `2 ≤ r`, every finite `pathGraph r`-free graph
`G` has at most `((r - 2) / 2) * |V(G)|` edges. -/
theorem card_edgeFinset_le_of_free_pathGraph [Fintype V] [Fintype G.edgeSet]
    {r : ℕ} (hr : 2 ≤ r) (hG : (pathGraph r).Free G) :
    (G.edgeFinset.card : ℝ) ≤ ((r - 2 : ℝ) / 2) * (Fintype.card V : ℝ) := by
  have hpf : G.IsPathGraphFree (r - 1) := (free_pathGraph_iff_isPathGraphFree (by omega)).mp hG
  have hle := hpf.card_edgeFinset_le (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hle
  linarith

end ErdosGallaiPaths

/-! ### Max-cut bipartite subgraph and vertex peeling -/

section MaxCutAndPeeling

variable {V : Type*}

private lemma edgeFinset_filter_not_mem_eq_of_flip [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    let S' : Finset V := if v ∈ S then S.erase v else insert v S
    (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset.filter (v ∉ ·) =
      (G.between (S' : Set V) (S' : Set V)ᶜ).edgeFinset.filter (v ∉ ·) := by
  classical
  intro S'
  have hmem : ∀ w : V, w ≠ v → (w ∈ S' ↔ w ∈ S) := fun w hw ↦ by
    dsimp only [S']; split_ifs <;> simp [hw]
  ext e
  rcases e with ⟨a, b⟩
  simp only [mem_filter, mem_edgeFinset, mem_edgeSet, between_adj, Set.mem_compl_iff,
    mem_coe, Sym2.mem_iff, not_or]
  constructor <;> rintro ⟨⟨hadj, hside⟩, ha, hb⟩
  · exact ⟨⟨hadj, by simpa only [hmem a (Ne.symm ha), hmem b (Ne.symm hb)] using hside⟩, ha, hb⟩
  · exact ⟨⟨hadj, by simpa only [hmem a (Ne.symm ha), hmem b (Ne.symm hb)] using hside⟩, ha, hb⟩

private lemma degree_flip_add_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    let S' : Finset V := if v ∈ S then S.erase v else insert v S
    (G.between (S : Set V) (S : Set V)ᶜ).degree v +
      (G.between (S' : Set V) (S' : Set V)ᶜ).degree v = G.degree v := by
  classical
  intro S'
  have hv : v ∈ S' ↔ v ∉ S := by dsimp only [S']; by_cases h : v ∈ S <;> simp [h]
  have hw : ∀ w : V, w ≠ v → (w ∈ S' ↔ w ∈ S) := fun w hne ↦ by
    dsimp only [S']; split_ifs <;> simp [hne]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  let A := (G.between (S : Set V) (S : Set V)ᶜ).neighborFinset v
  let B := (G.between (S' : Set V) (S' : Set V)ᶜ).neighborFinset v
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    simp only [A, B, mem_neighborFinset, between_adj, Set.mem_compl_iff, mem_coe] at hwA hwB
    have h2 := hw w hwA.1.ne.symm
    tauto
  have hunion : A ∪ B = G.neighborFinset v := by
    ext w
    simp only [A, B, mem_union, mem_neighborFinset, between_adj, Set.mem_compl_iff, mem_coe]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
    have h2 := hw w hadj.ne.symm
    by_cases hvs : v ∈ S <;> by_cases hws : w ∈ S <;> tauto
  rw [← card_union_of_disjoint hdisj, hunion]

private lemma card_edgeFinset_eq_filter_not_add_degree [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (v : V) :
    K.edgeFinset.card = (K.edgeFinset.filter (v ∉ ·)).card + K.degree v := by
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter,
    add_comm, Finset.card_filter_add_card_filter_not]

/-- **Max-cut bipartite subgraph**: every finite simple graph `G` has a spanning bipartite subgraph
`H ≤ G` with at least half as many edges (`|E(G)| ≤ 2 * |E(H)|`). -/
theorem exists_isBipartite_le_two_mul_card_edgeFinset_ge [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.IsBipartite ∧ G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  classical
  let cut : Finset V → ℕ := fun S ↦ (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset.card
  obtain ⟨S, _, hSmax⟩ := exists_max_image (Finset.univ : Finset (Finset V)) cut ⟨∅, mem_univ _⟩
  let H : SimpleGraph V := G.between (S : Set V) (S : Set V)ᶜ
  have hdeg : ∀ v : V, G.degree v ≤ 2 * H.degree v := by
    intro v
    let S' : Finset V := if v ∈ S then S.erase v else insert v S
    let H' : SimpleGraph V := G.between (S' : Set V) (S' : Set V)ᶜ
    have hle : H'.edgeFinset.card ≤ H.edgeFinset.card := hSmax S' (mem_univ _)
    have hH := card_edgeFinset_eq_filter_not_add_degree H v
    have hH' := card_edgeFinset_eq_filter_not_add_degree H' v
    have heq : H.edgeFinset.filter (v ∉ ·) = H'.edgeFinset.filter (v ∉ ·) :=
      edgeFinset_filter_not_mem_eq_of_flip G S v
    have hsum : H.degree v + H'.degree v = G.degree v := degree_flip_add_eq G S v
    rw [hH, hH', heq] at hle
    omega
  have htwice : 2 * G.edgeFinset.card ≤ 2 * (2 * H.edgeFinset.card) := by
    calc 2 * G.edgeFinset.card
        = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ v : V, 2 * H.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = 2 * ∑ v : V, H.degree v := (Finset.mul_sum _ _ _).symm
      _ = 2 * (2 * H.edgeFinset.card) := by rw [H.sum_degrees_eq_twice_card_edges]
  refine ⟨H, inferInstance, between_le, between_isBipartite disjoint_compl_right, by omega⟩

private lemma card_edgeFinset_induce_erase_add_degree [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  let e : (G.induce ((S.erase x : Finset V) : Set V)) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_mem_erase hy⟩, by
        simpa [Subtype.ext_iff] using ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ ↦ ⟨y, mem_erase.mpr ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 : (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card =
      ((G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S)).edgeFinset.card := e.card_edgeFinset_eq
  have h2 := card_edgeFinset_induce_compl_singleton (G.induce (S : Set V)) ⟨x, hx⟩
  have h3 := card_edgeFinset_deleteIncidenceSet (G.induce (S : Set V)) ⟨x, hx⟩
  have heq_inst : ∀ (H : SimpleGraph ({⟨x, hx⟩}ᶜ : Set S)) (i₁ i₂ : Fintype H.edgeSet),
      (@edgeFinset _ H i₁).card = (@edgeFinset _ H i₂).card := fun _ _ _ ↦
    congrArg Finset.card (by ext a; simp only [mem_edgeFinset])
  have h1' : (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card =
      ((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset.card := by
    rw [h1, ← h2]
    exact heq_inst _ _ _
  rw [h1', h3]
  have hle : (G.induce (S : Set V)).degree ⟨x, hx⟩ ≤ (G.induce (S : Set V)).edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)
  exact Nat.sub_add_cancel hle

private lemma exists_subset_induce_minDegree_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (U : Finset V)
    (h : d * U.card < (G.induce (U : Set V)).edgeFinset.card) :
    ∃ T ⊆ U, T.Nonempty ∧ d + 1 ≤ (G.induce (T : Set V)).minDegree := by
  classical
  induction hn : U.card using Nat.strongRecOn generalizing U with
  | ind n ih =>
    by_cases hU : U.Nonempty
    · by_cases hall : ∀ v : U, d + 1 ≤ (G.induce (U : Set V)).degree v
      · have : Nonempty U := U.nonempty_coe_sort.mpr hU
        exact ⟨U, Subset.rfl, hU, le_minDegree_of_forall_le_degree (G.induce (U : Set V))
          (d + 1) hall⟩
      · push Not at hall
        obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
        have hcard : (U.erase v).card = U.card - 1 := card_erase_of_mem hv
        have hpos : 1 ≤ U.card := card_pos.mpr hU
        have hsplit := card_edgeFinset_induce_erase_add_degree G U hv
        have hstrict : d * (U.erase v).card <
            (G.induce ((U.erase v : Finset V) : Set V)).edgeFinset.card := by
          have : d * U.card = d * (U.erase v).card + d := by
            rw [hcard, ← Nat.mul_add_one, Nat.sub_add_cancel hpos]
          omega
        obtain ⟨T, hTU, hTne, hTmin⟩ := ih (U.erase v).card (by omega) (U.erase v) hstrict rfl
        exact ⟨T, hTU.trans (erase_subset v U), hTne, hTmin⟩
    · rw [not_nonempty_iff_eq_empty] at hU
      subst hU
      have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
        ext e; rcases e with ⟨⟨_, ha⟩, _⟩; simp at ha
      simp [hempty] at h

/-- **Vertex peeling (minimum-degree core)**: if a finite graph `G` has strictly more than
`d * |V|` edges, then it contains a nonempty induced subgraph of minimum degree at least
`d + 1`. -/
theorem exists_induce_minDegree_ge_of_card_edgeFinset_gt [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : d * Fintype.card V < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ d + 1 ≤ (G.induce (S : Set V)).minDegree := by
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h' : d * (Finset.univ : Finset V).card <
      (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card := by
    rw [card_univ, e.card_edgeFinset_eq]
    exact h
  obtain ⟨S, _, hSne, hSmin⟩ := exists_subset_induce_minDegree_ge G Finset.univ h'
  exact ⟨S, hSne, hSmin⟩

end MaxCutAndPeeling

/-! ### BFS layers and bichromatic greedy paths in bipartite graphs -/

section BfsLayersAndEvenCycles

variable {V : Type*}

private lemma coloring_fin_two_walk {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) :
    c v = if p.length % 2 = 0 then c u else c u + 1 := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    have hstep : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
    have hadd : ∀ a : Fin 2, (a + 1) + 1 = a := by decide
    rw [ih, hstep _ _ (c.valid hadj), Walk.length_cons]
    by_cases hpar : q.length % 2 = 0
    · have h1 : (q.length + 1) % 2 ≠ 0 := by omega
      simp [hpar, h1]
    · have h1 : (q.length + 1) % 2 = 0 := by omega
      simp [hpar, h1, hadd]

private lemma not_adj_of_edist_eq {G : SimpleGraph V} (hbip : G.IsBipartite)
    {v₀ u v : V} {r : ℕ} (hu : G.edist v₀ u = (r : ℕ∞)) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ¬ G.Adj u v := by
  obtain ⟨c⟩ := hbip
  obtain ⟨pu, hpu⟩ := exists_walk_of_edist_eq_coe hu
  obtain ⟨pv, hpv⟩ := exists_walk_of_edist_eq_coe hv
  intro hadj
  have hcu := coloring_fin_two_walk c pu
  have hcv := coloring_fin_two_walk c pv
  rw [hpu] at hcu; rw [hpv] at hcv
  exact c.valid hadj (hcu.trans hcv.symm)

private lemma edist_neighbor_cases {G : SimpleGraph V} (hbip : G.IsBipartite)
    {v₀ u v : V} {r : ℕ} (hr : 1 ≤ r) (hu : G.edist v₀ u = (r : ℕ∞)) (hadj : G.Adj u v) :
    G.edist v₀ v = ((r - 1 : ℕ) : ℕ∞) ∨ G.edist v₀ v = ((r + 1 : ℕ) : ℕ∞) := by
  have hle1 : G.edist v₀ v ≤ (r : ℕ∞) + 1 := by
    calc G.edist v₀ v ≤ G.edist v₀ u + G.edist u v := G.edist_triangle
      _ = (r : ℕ∞) + 1 := by rw [hu, edist_eq_one_iff_adj.mpr hadj]
  have hne_top : G.edist v₀ v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist v₀ v = (s : ℕ∞) :=
    ⟨(G.edist v₀ v).toNat, (ENat.natCast_toNat hne_top).symm⟩
  have hle2 : (r : ℕ∞) ≤ (s : ℕ∞) + 1 := by
    calc (r : ℕ∞) = G.edist v₀ u := hu.symm
      _ ≤ G.edist v₀ v + G.edist v u := G.edist_triangle
      _ = (s : ℕ∞) + 1 := by rw [hs, edist_eq_one_iff_adj.mpr hadj.symm]
  have hs1 : s ≤ r + 1 := by rw [hs] at hle1; exact_mod_cast hle1
  have hs2 : r ≤ s + 1 := by exact_mod_cast hle2
  have hsne : s ≠ r := fun hsr ↦ not_adj_of_edist_eq hbip hu (hs.trans (by rw [hsr])) hadj
  rcases (by omega : s = r - 1 ∨ s = r + 1) with rfl | rfl
  · exact Or.inl hs
  · exact Or.inr hs

private lemma degree_induce_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ = (S.filter (G.Adj v)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ mem_filter.mpr ⟨w.property, (mem_neighborFinset (G.induce
        (S : Set V)) ⟨v, hv⟩ w).mp hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_filter.mp hw).1⟩,
      (mem_neighborFinset (G.induce (S : Set V)) ⟨v, hv⟩ _).mpr (mem_filter.mp hw).2, rfl⟩)

private lemma card_edgeFinset_induce_union_eq_sum [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      ∑ v ∈ A, (B.filter (G.Adj v)).card := by
  classical
  let H : SimpleGraph (A ∪ B : Finset V) := G.induce ((A ∪ B : Finset V) : Set V)
  let A' : Finset (A ∪ B : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ A
  let B' : Finset (A ∪ B : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ B
  have hbip : H.IsBipartiteWith (A' : Set (A ∪ B : Finset V)) (B' : Set (A ∪ B : Finset V)) := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun x y hadj ↦ ?_⟩
    · simp only [A', B', mem_coe, mem_filter, mem_univ, true_and] at hxA hxB
      exact Finset.disjoint_left.mp hdisj hxA hxB
    · rcases mem_union.mp x.property with hxA | hxB <;> rcases mem_union.mp y.property with hyA |
        hyB
      · exact False.elim (hA x.val hxA y.val hyA hadj)
      · exact Or.inl ⟨by simp [A', hxA], by simp [B', hyB]⟩
      · exact Or.inr ⟨by simp [B', hxB], by simp [A', hyA]⟩
      · exact False.elim (hB x.val hxB y.val hyB hadj)
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
  refine Finset.sum_bij (fun x _ ↦ x.val)
    (fun x hx ↦ by simpa [A'] using hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, mem_union_left B hv⟩, by simp [A', hv], rfl⟩)
    (fun ⟨v, hv⟩ hx ↦ ?_)
  have hvA : v ∈ A := by simpa [A'] using hx
  change (G.induce ((A ∪ B : Finset V) : Set V)).degree ⟨v, hv⟩ = _
  rw [degree_induce_eq_card_filter G (A ∪ B) hv]
  congr 1; ext w
  simp only [mem_filter, mem_union]
  exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_left fun hwA ↦ hA v hvA w hwA hadj, hadj⟩,
    fun ⟨hw, hadj⟩ ↦ ⟨Or.inr hw, hadj⟩⟩

private lemma exists_parent_of_edist_eq {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∃ p : V, G.Adj v p ∧ G.edist v₀ p = ((r - 1 : ℕ) : ℕ∞) := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hv
  have hwnil : ¬ w.Nil := fun hnil ↦ by have := hnil.length_eq_zero; omega
  refine ⟨w.penultimate, (w.adj_penultimate hwnil).symm, le_antisymm ?_ ?_⟩
  · simpa [Walk.length_dropLast, hw] using (w.dropLast.edist_le : G.edist v₀ w.penultimate ≤ _)
  · have htri : (r : ℕ∞) ≤ G.edist v₀ w.penultimate + 1 := by
      calc (r : ℕ∞) = G.edist v₀ v := hv.symm
        _ ≤ G.edist v₀ w.penultimate + G.edist w.penultimate v := G.edist_triangle
        _ = G.edist v₀ w.penultimate + 1 := by
            rw [edist_eq_one_iff_adj.mpr (w.adj_penultimate hwnil)]
    cases h : G.edist v₀ w.penultimate with
    | top => exact le_top
    | coe s =>
      rw [h] at htri
      have : r ≤ s + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : r - 1 ≤ s)

private lemma exists_bichromatic_pair_of_walk {α : Type*} {G : SimpleGraph V}
    {A₀ B₀ : Finset V} {col : V → α}
    (hstepA : ∀ u ∈ A₀, ∀ w, G.Adj u w → w ∈ B₀)
    (hstepB : ∀ b ∈ B₀, ∀ w, G.Adj b w → w ∈ A₀)
    (hnoA : ∀ u ∈ A₀, ∀ v ∈ A₀, ¬ G.Adj u v)
    {u₁ u₂ : V} (w : G.Walk u₁ u₂) (hu₁ : u₁ ∈ A₀) (hu₂ : u₂ ∈ A₀)
    (hcol : col u₁ ≠ col u₂) :
    ∃ b ∈ B₀, ∃ x ∈ A₀, ∃ y ∈ A₀, G.Adj x b ∧ G.Adj y b ∧ col x ≠ col y := by
  induction hn : w.length using Nat.strongRecOn generalizing u₁ u₂ with
  | ind n ih =>
    match w with
    | .nil => exact False.elim (hcol rfl)
    | .cons h₁ .nil => exact False.elim (hnoA u₁ hu₁ u₂ hu₂ h₁)
    | .cons (v := b) h₁ (.cons (v := u') h₂ w') =>
      have hb : b ∈ B₀ := hstepA u₁ hu₁ b h₁
      have hu' : u' ∈ A₀ := hstepB b hb u' h₂
      by_cases hne : col u₁ ≠ col u'
      · exact ⟨b, hb, u₁, hu₁, u', hu', h₁, h₂.symm, hne⟩
      · push Not at hne
        exact ih w'.length (by simp [← hn]) w' hu' hu₂ (hne ▸ hcol) rfl

private lemma exists_avoiding_path_of_minDegree [Fintype V]
    (K : SimpleGraph V) [DecidableRel K.Adj]
    {A B : Finset V} (hAB : ∀ u ∈ A, ∀ w, K.Adj u w → w ∈ B)
    (hBA : ∀ b ∈ B, ∀ w, K.Adj b w → w ∈ A)
    (hdisj : Disjoint A B)
    {m : ℕ} (hdeg : ∀ v : V, 2 * m + 1 ≤ K.degree v)
    {b₀ x y : V} (hb₀ : b₀ ∈ B) (hx : x ∈ A) (hy : y ∈ A) :
    ∀ ℓ : ℕ, ℓ + 2 < 2 * m + 1 →
      ∃ (w : V) (q : K.Walk b₀ w), q.IsPath ∧ q.length = ℓ ∧
        (∀ z ∈ q.support, z ≠ x ∧ z ≠ y) ∧
        (Even ℓ → w ∈ B) ∧ (Odd ℓ → w ∈ A)
  | 0, _ => by
    have hbx : b₀ ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hb₀)
    have hby : b₀ ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hy (h ▸ hb₀)
    exact ⟨b₀, .nil, .nil, rfl, fun z hz ↦ by
      rw [Walk.mem_support_nil_iff.mp hz]; exact ⟨hbx, hby⟩, fun _ ↦ hb₀,
      fun h ↦ False.elim (Nat.not_odd_zero h)⟩
  | ℓ + 1, hℓ => by
    classical
    obtain ⟨w, q, hq, hqlen, hqav, hEven, hOdd⟩ :=
      exists_avoiding_path_of_minDegree K hAB hBA hdisj hdeg hb₀ hx hy ℓ (by omega)
    let F : Finset V := q.support.toFinset ∪ ({x, y} : Finset V)
    have hFcard : F.card ≤ ℓ + 3 := by
      have h1 : F.card ≤ q.support.toFinset.card + ({x, y} : Finset V).card := card_union_le _ _
      have h2 : q.support.toFinset.card ≤ q.support.length := List.toFinset_card_le _
      have h3 : ({x, y} : Finset V).card ≤ 2 := card_le_two
      have h4 : q.support.length = ℓ + 1 := by rw [Walk.length_support, hqlen]
      omega
    have hne : (K.neighborFinset w \ F).Nonempty := by
      rw [← card_pos]
      have hdegw : 2 * m + 1 ≤ (K.neighborFinset w).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg w
      have hsdiff := Finset.le_card_sdiff F (K.neighborFinset w)
      omega
    obtain ⟨w', hw'⟩ := hne
    rw [Finset.mem_sdiff, mem_neighborFinset] at hw'
    obtain ⟨hadj, hw'F⟩ := hw'
    have hw'q : w' ∉ q.support := fun hm ↦
      hw'F (mem_union_left _ (List.mem_toFinset.mpr hm))
    have hw'x : w' ≠ x := fun h ↦ hw'F (mem_union_right _ (by simp [h]))
    have hw'y : w' ≠ y := fun h ↦ hw'F (mem_union_right _ (by simp [h]))
    refine ⟨w', q.concat hadj, hq.concat hw'q hadj, by simp [Walk.length_concat, hqlen],
      fun z hz ↦ ?_, fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hqav z hz
      · exact ⟨hw'x, hw'y⟩
    · exact hAB w (hOdd (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev))) w' hadj
    · exact hBA w (hEven (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))) w' hadj

private lemma exists_dense_adjacent_layers [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 8 * k ≤ d) (hmin : ∀ v : V, d + 1 ≤ G.degree v)
    (v₀ : V) (hvol : (Fintype.card V : ℝ) < ((d : ℝ) / (8 * (k : ℝ))) ^ (k - 1) * (d : ℝ)) :
    let L : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (r : ℕ∞)
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 1 ∧
      2 * k * (L j ∪ L (j + 1)).card <
        (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card := by
  classical
  intro L
  have hLdisj : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → Disjoint (L r₁) (L r₂) := fun r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      simp only [L, mem_filter, mem_univ, true_and] at hv₁ hv₂
      exact hne (Nat.cast_injective (hv₁.symm.trans hv₂))
  have hL0 : L 0 = {v₀} := by
    ext v
    simp only [L, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
      edist_eq_zero_iff]
    exact eq_comm
  have hL1 : L 1 = G.neighborFinset v₀ := by ext v; simp [L, mem_neighborFinset]
  have hL1_card : d + 1 ≤ (L 1).card := by
    rw [hL1, card_neighborFinset_eq_degree]; exact hmin v₀
  have hno_inner : ∀ r : ℕ, ∀ x ∈ L r, ∀ y ∈ L r, ¬ G.Adj x y := fun r x hx y hy ↦ by
    simp only [L, mem_filter, mem_univ, true_and] at hx hy
    exact not_adj_of_edist_eq hbip hx hy
  let α : ℝ := (d : ℝ) / (8 * (k : ℝ))
  have hα_ge : 1 ≤ α := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (k : ℝ)), one_mul]
    exact_mod_cast hd
  have hexists : ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧ ((L (i + 1)).card : ℝ) < α * ((L i).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ m : ℕ, 1 ≤ m → m ≤ k → α ^ (m - 1) * ((L 1).card : ℝ) ≤ ((L m).card : ℝ) := by
      intro m hm1 hmk
      induction m with
      | zero => omega
      | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0; simp
        · have hprev := ih (by omega) (by omega)
          have hstep := hall t (by omega) (by omega)
          have hαpos : (0 : ℝ) ≤ α := by linarith
          calc α ^ (t + 1 - 1) * ((L 1).card : ℝ)
              = α * (α ^ (t - 1) * ((L 1).card : ℝ)) := by
                rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ]; ring
            _ ≤ α * ((L t).card : ℝ) := mul_le_mul_of_nonneg_left hprev hαpos
            _ ≤ ((L (t + 1)).card : ℝ) := hstep
    have hLk := hgrow k (by omega) le_rfl
    have hLk_le : ((L k).card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (card_le_univ (L k))
    have hL1_gt : (d : ℝ) < ((L 1).card : ℝ) := by
      have : ((d + 1 : ℕ) : ℝ) ≤ ((L 1).card : ℝ) := by exact_mod_cast hL1_card
      push_cast at this; linarith
    have hlt := mul_lt_mul_of_pos_left hL1_gt (by positivity : (0 : ℝ) < α ^ (k - 1))
    linarith
  let i : ℕ := Nat.find hexists
  obtain ⟨hi1, hik, hi_drop⟩ := Nat.find_spec hexists
  have hnondec : ∀ t : ℕ, 1 ≤ t → t < i → ((L t).card : ℝ) ≤ ((L (t + 1)).card : ℝ) := by
    intro t ht1 hti
    have hle : α * ((L t).card : ℝ) ≤ ((L (t + 1)).card : ℝ) := by
      by_contra hlt; push Not at hlt; exact Nat.find_min hexists hti ⟨ht1, by omega, hlt⟩
    have hnonneg : (0 : ℝ) ≤ ((L t).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hLi_pos : 0 < (L i).card := by
    have hmono : ∀ t : ℕ, 1 ≤ t → t ≤ i → ((L 1).card : ℝ) ≤ ((L t).card : ℝ) := by
      intro t ht1 hti
      induction t with
      | zero => omega
      | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0; exact le_rfl
        · exact (ih (by omega) (by omega)).trans (hnondec s (by omega) (by omega))
    have h2 : (0 : ℝ) < ((L 1).card : ℝ) := by exact_mod_cast (by omega : 0 < (L 1).card)
    exact_mod_cast (lt_of_lt_of_le h2 (hmono i hi1 le_rfl))
  let ePrev : ℕ := ∑ v ∈ L i, ((L (i - 1)).filter (G.Adj v)).card
  let eNext : ℕ := ∑ v ∈ L i, ((L (i + 1)).filter (G.Adj v)).card
  have hsum_deg : ePrev + eNext = ∑ v ∈ L i, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_ed : G.edist v₀ v = (i : ℕ∞) := (mem_filter.mp hv).2
    have hd_sub : Disjoint ((L (i - 1)).filter (G.Adj v)) ((L (i + 1)).filter (G.Adj v)) :=
      (hLdisj (i - 1) (i + 1) (by omega)).mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint hd_sub, ← card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [mem_union, mem_filter, mem_neighborFinset]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hadj ↦ ?_⟩
    rcases edist_neighbor_cases hbip hi1 hv_ed hadj with hw | hw
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hadj⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hadj⟩
  have hsum_strict : (d : ℝ) * ((L i).card : ℝ) < (ePrev : ℝ) + (eNext : ℝ) := by
    have hlb : (d + 1) * (L i).card ≤ ePrev + eNext := by
      rw [hsum_deg]
      calc (d + 1) * (L i).card = ∑ _v ∈ L i, (d + 1) := by simp [mul_comm]
        _ ≤ ∑ v ∈ L i, G.degree v := Finset.sum_le_sum fun v _ ↦ hmin v
    have h1 : ((d + 1 : ℕ) : ℝ) * ((L i).card : ℝ) ≤ (ePrev : ℝ) + (eNext : ℝ) := by
      exact_mod_cast hlb
    have h2 : (0 : ℝ) < ((L i).card : ℝ) := by exact_mod_cast hLi_pos
    push_cast at h1; nlinarith
  have hePrev_eq :
      (G.induce ((L (i - 1) ∪ L i : Finset V) : Set V)).edgeFinset.card = ePrev := by
    rw [union_comm]
    exact card_edgeFinset_induce_union_eq_sum G (hLdisj i (i - 1) (by omega))
      (hno_inner i) (hno_inner (i - 1))
  have heNext_eq :
      (G.induce ((L i ∪ L (i + 1) : Finset V) : Set V)).edgeFinset.card = eNext :=
    card_edgeFinset_induce_union_eq_sum G (hLdisj i (i + 1) (by omega))
      (hno_inner i) (hno_inner (i + 1))
  by_cases hcase : (d : ℝ) / 2 * ((L i).card : ℝ) < (ePrev : ℝ)
  · have hi2 : 2 ≤ i := by
      by_contra hlt
      have hi_eq : i = 1 := by omega
      have hbound : ePrev ≤ (L i).card := by
        calc ePrev ≤ ∑ _v ∈ L i, (L (i - 1)).card :=
              Finset.sum_le_sum fun v _ ↦ card_le_card (filter_subset _ _)
          _ = (L i).card * (L (i - 1)).card := by simp
          _ = (L i).card := by simp [hi_eq, hL0]
      have hboundR : (ePrev : ℝ) ≤ ((L i).card : ℝ) := by exact_mod_cast hbound
      have hd16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 16 ≤ d)
      have hposR : (0 : ℝ) < ((L i).card : ℝ) := by exact_mod_cast hLi_pos
      nlinarith
    have hprev_le : ((L (i - 1)).card : ℝ) ≤ ((L i).card : ℝ) := by
      simpa [show i - 1 + 1 = i by omega] using hnondec (i - 1) (by omega) (by omega)
    have hcard_u : ((L (i - 1) ∪ L i).card : ℝ) ≤ 2 * ((L i).card : ℝ) := by
      have hR : ((L (i - 1) ∪ L i).card : ℝ) = ((L (i - 1)).card : ℝ) + ((L i).card : ℝ) := by
        exact_mod_cast (card_union_of_disjoint (hLdisj (i - 1) i (by omega)))
      linarith
    refine ⟨i - 1, by omega, by omega, ?_⟩
    rw [show i - 1 + 1 = i by omega, hePrev_eq]
    have hltR : ((2 * k * (L (i - 1) ∪ L i).card : ℕ) : ℝ) < (ePrev : ℝ) := by
      have hdR : 8 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      push_cast; nlinarith
    exact_mod_cast hltR
  · have hnext_gt : (d : ℝ) / 2 * ((L i).card : ℝ) < (eNext : ℝ) := by linarith
    have hcard_u : ((L i ∪ L (i + 1)).card : ℝ) < 2 * α * ((L i).card : ℝ) := by
      have hR : ((L i ∪ L (i + 1)).card : ℝ) = ((L i).card : ℝ) + ((L (i + 1)).card : ℝ) := by
        exact_mod_cast (card_union_of_disjoint (hLdisj i (i + 1) (by omega)))
      have hposR : (0 : ℝ) < ((L i).card : ℝ) := by exact_mod_cast hLi_pos
      nlinarith
    refine ⟨i, hi1, hik, ?_⟩
    rw [heNext_eq]
    have hltR : ((2 * k * (L i ∪ L (i + 1)).card : ℕ) : ℝ) < (eNext : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hcancel : 2 * (k : ℝ) * (2 * α * ((L i).card : ℝ)) =
          (d : ℝ) / 2 * ((L i).card : ℝ) := by
        dsimp only [α]; field_simp [hk_ne]; ring
      push_cast; nlinarith
    exact_mod_cast hltR

private noncomputable def bfsParent (G : SimpleGraph V) (v₀ v : V) : V := by
  classical
  exact if h : ∃ r : ℕ, 1 ≤ r ∧ G.edist v₀ v = (r : ℕ∞) then
    Classical.choose (exists_parent_of_edist_eq h.choose_spec.1 h.choose_spec.2)
  else v₀

private lemma bfsParent_spec {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    G.Adj v (bfsParent G v₀ v) ∧ G.edist v₀ (bfsParent G v₀ v) = ((r - 1 : ℕ) : ℕ∞) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ G.edist v₀ v = (m : ℕ∞) := ⟨r, hr, hv⟩
  have hdef : bfsParent G v₀ v =
      Classical.choose (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2) := by
    dsimp only [bfsParent]
    split_ifs
    rfl
  have heq : hex.choose = r := Nat.cast_injective (hex.choose_spec.2.symm.trans hv)
  rw [hdef]
  have hspec :=
    Classical.choose_spec (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2)
  exact ⟨hspec.1, hspec.2.trans (by rw [heq])⟩

private lemma iterate_bfsParent_edist {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ t : ℕ, t ≤ r → G.edist v₀ ((bfsParent G v₀)^[t] v) = ((r - t : ℕ) : ℕ∞)
  | 0, _ => by simpa using hv
  | t + 1, ht => by
    rw [Function.iterate_succ_apply']
    have hprev := iterate_bfsParent_edist hv t (by omega)
    simpa [show r - t - 1 = r - (t + 1) by omega] using
      (bfsParent_spec (by omega : 1 ≤ r - t) hprev).2

private lemma iterate_bfsParent_adj {G : SimpleGraph V} {v₀ v : V} {r t : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) (ht : t < r) :
    G.Adj ((bfsParent G v₀)^[t] v) ((bfsParent G v₀)^[t + 1] v) := by
  rw [Function.iterate_succ_apply']
  exact (bfsParent_spec (by omega : 1 ≤ r - t) (iterate_bfsParent_edist hv t (by omega))).1

private noncomputable def bfsTreeWalk {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ), t ≤ r → G.Walk ((bfsParent G v₀)^[t] v) v
  | 0, _ => .nil
  | t + 1, ht =>
    .cons (iterate_bfsParent_adj hv (by omega)).symm (bfsTreeWalk hv t (by omega))

private lemma bfsTreeWalk_length {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by rw [bfsTreeWalk, Walk.length_cons, bfsTreeWalk_length hv t (by omega)]

private lemma mem_bfsTreeWalk_support_iff {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r) (z : V),
      z ∈ (bfsTreeWalk hv t ht).support ↔ ∃ s ≤ t, z = (bfsParent G v₀)^[s] v
  | 0, _, z => by simp [bfsTreeWalk]
  | t + 1, ht, z => by
    simp only [bfsTreeWalk, Walk.support_cons, List.mem_cons,
      mem_bfsTreeWalk_support_iff hv t (by omega)]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨t + 1, le_rfl, rfl⟩
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨s, by omega, rfl⟩

private lemma bfsTreeWalk_isPath {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).IsPath
  | 0, _ => .nil
  | t + 1, ht =>
    (bfsTreeWalk_isPath hv t (by omega)).cons fun hmem ↦ by
      obtain ⟨s, hs, heq⟩ := (mem_bfsTreeWalk_support_iff hv t (by omega) _).mp hmem
      have h1 := iterate_bfsParent_edist hv (t + 1) ht
      have h2 := iterate_bfsParent_edist hv s (by omega)
      rw [heq] at h1
      have : r - (t + 1) = r - s := Nat.cast_injective (h1.symm.trans h2)
      omega

private lemma exists_connected_core_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {d : ℕ}
    (h : d * U.card < (G.induce (U : Set V)).edgeFinset.card) :
    ∃ T₀ ⊆ U, T₀.Nonempty ∧
      (∀ u v : T₀, (G.induce (T₀ : Set V)).Reachable u v) ∧
      (∀ v : T₀, d + 1 ≤ (G.induce (T₀ : Set V)).degree v) := by
  classical
  obtain ⟨T, hTU, ⟨x₀, hx₀⟩, hTmin⟩ := exists_subset_induce_minDegree_ge G U h
  let GT := G.induce (T : Set V)
  let T₀ : Finset V := T.filter fun v ↦ ∃ hv : v ∈ T, GT.Reachable ⟨x₀, hx₀⟩ ⟨v, hv⟩
  have hT₀T : T₀ ⊆ T := filter_subset _ _
  have hx₀_mem : x₀ ∈ T₀ := mem_filter.mpr ⟨hx₀, hx₀, Reachable.rfl⟩
  let K₀ : SimpleGraph T₀ := G.induce (T₀ : Set V)
  refine ⟨T₀, hT₀T.trans hTU, ⟨x₀, hx₀_mem⟩, ?_, ?_⟩
  · have hto : ∀ v : T₀, K₀.Reachable ⟨x₀, hx₀_mem⟩ v := by
      intro ⟨v, hv⟩
      obtain ⟨_, ⟨w⟩⟩ := (mem_filter.mp hv).2
      have hlift : ∀ {a b : T} (p : GT.Walk a b),
          GT.Reachable ⟨x₀, hx₀⟩ a →
          ∃ (ha : a.val ∈ T₀) (hb : b.val ∈ T₀), K₀.Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
        intro a b p
        induction p with
        | @nil a' =>
          intro ha_r
          have ha : a'.val ∈ T₀ := mem_filter.mpr ⟨a'.property, a'.property, ha_r⟩
          exact ⟨ha, ha, Reachable.rfl⟩
        | @cons a' b' c' hadj q ih =>
          intro ha_r
          obtain ⟨hb, hc, hqr⟩ := ih (ha_r.trans hadj.reachable)
          have ha : a'.val ∈ T₀ := mem_filter.mpr ⟨a'.property, a'.property, ha_r⟩
          have hadjK : K₀.Adj ⟨a'.val, ha⟩ ⟨b'.val, hb⟩ := hadj
          exact ⟨ha, hc, hadjK.reachable.trans hqr⟩
      obtain ⟨_, _, hr⟩ := hlift w Reachable.rfl
      exact hr
    exact fun u v ↦ (hto u).symm.trans (hto v)
  · intro ⟨v, hv⟩
    have hvT : v ∈ T := hT₀T hv
    obtain ⟨_, hreach⟩ := (mem_filter.mp hv).2
    have hdegT : d + 1 ≤ (G.induce (T : Set V)).degree ⟨v, hvT⟩ :=
      hTmin.trans ((G.induce (T : Set V)).minDegree_le_degree ⟨v, hvT⟩)
    rw [degree_induce_eq_card_filter G T hvT] at hdegT
    rw [degree_induce_eq_card_filter G T₀ hv]
    refine hdegT.trans (card_le_card fun w hw ↦ ?_)
    rw [mem_filter] at hw ⊢
    exact ⟨mem_filter.mpr ⟨hw.1, hw.1, hreach.trans (Adj.reachable (G := GT) hw.2)⟩, hw.2⟩

private lemma close_bfs_tree_cycle {G : SimpleGraph V} {v₀ rstar u a : V} {j dstar : ℕ}
    (hdstar1 : 1 ≤ dstar) (hdstar_le : dstar ≤ j)
    (hu_ed : G.edist v₀ u = (j : ℕ∞)) (ha_ed : G.edist v₀ a = (j : ℕ∞))
    (hu_anc : (bfsParent G v₀)^[dstar] u = rstar) (ha_anc : (bfsParent G v₀)^[dstar] a = rstar)
    (hcol_ne : (bfsParent G v₀)^[dstar - 1] u ≠ (bfsParent G v₀)^[dstar - 1] a)
    {R : G.Walk u a} (hR_path : R.IsPath)
    (hR_ed : ∀ z ∈ R.support, G.edist v₀ z = (j : ℕ∞) ∨ G.edist v₀ z = ((j + 1 : ℕ) : ℕ∞)) :
    ∃ c : G.Walk rstar rstar, c.IsCycle ∧ c.length = 2 * dstar + R.length := by
  let P : G.Walk rstar a := (bfsTreeWalk ha_ed dstar hdstar_le).copy ha_anc rfl
  let Q : G.Walk rstar u := (bfsTreeWalk hu_ed dstar hdstar_le).copy hu_anc rfl
  have hP_path : P.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (bfsTreeWalk_isPath ha_ed dstar hdstar_le)
  have hQ_path : Q.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (bfsTreeWalk_isPath hu_ed dstar hdstar_le)
  have hP_supp : ∀ z, z ∈ P.support ↔ ∃ s ≤ dstar, z = (bfsParent G v₀)^[s] a := fun z ↦ by
    dsimp only [P]
    rw [Walk.support_copy]
    exact mem_bfsTreeWalk_support_iff ha_ed dstar hdstar_le z
  have hQ_supp : ∀ z, z ∈ Q.support ↔ ∃ s ≤ dstar, z = (bfsParent G v₀)^[s] u := fun z ↦ by
    dsimp only [Q]
    rw [Walk.support_copy]
    exact mem_bfsTreeWalk_support_iff hu_ed dstar hdstar_le z
  have hPQ : ∀ z ∈ P.support, z ∈ Q.support → z = rstar := by
    intro z hzP hzQ
    obtain ⟨s₁, hs₁, rfl⟩ := (hP_supp z).mp hzP
    obtain ⟨s₂, hs₂, heq⟩ := (hQ_supp _).mp hzQ
    have hed1 := iterate_bfsParent_edist ha_ed s₁ (by omega)
    have hed2 := iterate_bfsParent_edist hu_ed s₂ (by omega)
    have hs_eq : s₁ = s₂ := by
      have : j - s₁ = j - s₂ := Nat.cast_injective (hed1.symm.trans (by rw [heq]; exact hed2))
      omega
    subst hs_eq
    rcases eq_or_lt_of_le hs₁ with rfl | hlt
    · exact ha_anc
    · exfalso
      have hsum : (dstar - 1 - s₁) + s₁ = dstar - 1 := by omega
      have hcol_eq : (bfsParent G v₀)^[dstar - 1] a = (bfsParent G v₀)^[dstar - 1] u := by
        rw [← hsum, Function.iterate_add_apply, Function.iterate_add_apply]
        exact congrArg ((bfsParent G v₀)^[dstar - 1 - s₁]) heq
      exact hcol_ne hcol_eq.symm
  have hmeet : ∀ {w : V} (hw : G.edist v₀ w = (j : ℕ∞)) {z : V},
      (∃ s ≤ dstar, z = (bfsParent G v₀)^[s] w) → z ∈ R.support → z = w := by
    rintro w hw z ⟨s, hs, rfl⟩ hzR
    have hed := iterate_bfsParent_edist hw s (by omega)
    rcases hR_ed _ hzR with h1 | h2
    · have : j - s = j := Nat.cast_injective (hed.symm.trans h1)
      simp [show s = 0 by omega]
    · have : j - s = j + 1 := Nat.cast_injective (hed.symm.trans h2)
      omega
  refine ⟨(Q.append R).append P.reverse,
    hP_path.isCycle_append_append_reverse hQ_path hR_path (fun h ↦ hcol_ne (by rw [h])) hPQ
      (fun z hzP hzR ↦ hmeet ha_ed ((hP_supp z).mp hzP) hzR)
      (fun z hzQ hzR ↦ hmeet hu_ed ((hQ_supp z).mp hzQ) hzR), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse, P, Q, Walk.length_copy, bfsTreeWalk_length]
  omega

private lemma exists_cycle_two_mul_of_dense_layers [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (v₀ : V)
    (hdense :
      let L : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (r : ℕ∞)
      2 * k * (L j ∪ L (j + 1)).card <
        (G.induce ((L j ∪ L (j + 1) : Finset V) : Set V)).edgeFinset.card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = 2 * k := by
  classical
  let L : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (r : ℕ∞)
  have hLdisj : Disjoint (L j) (L (j + 1)) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [L, mem_filter, mem_univ, true_and] at hv1 hv2
      exact (by omega : j ≠ j + 1) (Nat.cast_injective (hv1.symm.trans hv2))
  have hnoLj : ∀ u ∈ L j, ∀ v ∈ L j, ¬ G.Adj u v := fun u hu v hv ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have hnoLj1 : ∀ u ∈ L (j + 1), ∀ v ∈ L (j + 1), ¬ G.Adj u v := fun u hu v hv ↦
    not_adj_of_edist_eq hbip (mem_filter.mp hu).2 (mem_filter.mp hv).2
  obtain ⟨T₀, hT₀U, ⟨x₀, hx₀_mem⟩, hK₀_conn, hK₀_deg⟩ :=
    exists_connected_core_subset G hdense
  let K₀ : SimpleGraph T₀ := G.induce (T₀ : Set V)
  let A₀ : Finset V := T₀ ∩ L j
  let B₀ : Finset V := T₀ ∩ L (j + 1)
  have hdisjAB : Disjoint A₀ B₀ := hLdisj.mono inter_subset_right inter_subset_right
  have hA₀_sub : ∀ u ∈ A₀, u ∈ T₀ ∧ G.edist v₀ u = (j : ℕ∞) := fun u hu ↦
    ⟨(mem_inter.mp hu).1, (mem_filter.mp (mem_inter.mp hu).2).2⟩
  have hstepA : ∀ u ∈ A₀, ∀ w ∈ T₀, G.Adj u w → w ∈ B₀ := fun u hu w hw hadj ↦
    mem_inter.mpr ⟨hw, (mem_union.mp (hT₀U hw)).resolve_left fun hwA ↦
      hnoLj u (mem_inter.mp hu).2 w hwA hadj⟩
  have hstepB : ∀ b ∈ B₀, ∀ w ∈ T₀, G.Adj b w → w ∈ A₀ := fun b hb w hw hadj ↦
    mem_inter.mpr ⟨hw, (mem_union.mp (hT₀U hw)).resolve_right fun hwB ↦
      hnoLj1 b (mem_inter.mp hb).2 w hwB hadj⟩
  have hcard_from_A : ∀ u ∈ A₀, 2 * k + 1 ≤ B₀.card := fun u hu ↦ by
    have hdeg := hK₀_deg ⟨u, (hA₀_sub u hu).1⟩
    rw [degree_induce_eq_card_filter G T₀ (hA₀_sub u hu).1] at hdeg
    exact hdeg.trans (card_le_card fun w hw ↦ hstepA u hu w (mem_filter.mp hw).1
      (mem_filter.mp hw).2)
  have hcard_from_B : ∀ b ∈ B₀, 2 * k + 1 ≤ A₀.card := fun b hb ↦ by
    have hbT₀ := (mem_inter.mp hb).1
    have hdeg := hK₀_deg ⟨b, hbT₀⟩
    rw [degree_induce_eq_card_filter G T₀ hbT₀] at hdeg
    exact hdeg.trans (card_le_card fun w hw ↦ hstepB b hb w (mem_filter.mp hw).1
      (mem_filter.mp hw).2)
  have hA₀_card : 2 * k + 1 ≤ A₀.card := by
    rcases mem_union.mp (hT₀U hx₀_mem) with hxA | hxB
    · obtain ⟨b, hb⟩ := card_pos.mp (by
        have := hcard_from_A x₀ (mem_inter.mpr ⟨hx₀_mem, hxA⟩); omega : 0 < B₀.card)
      exact hcard_from_B b hb
    · exact hcard_from_B x₀ (mem_inter.mpr ⟨hx₀_mem, hxB⟩)
  -- Minimal `dstar ≥ 1` where `(bfsParent G v₀)^[dstar]` is constant on `A₀`.
  let P_const : ℕ → Prop := fun t ↦ 1 ≤ t ∧ ∃ r : V, ∀ u ∈ A₀, (bfsParent G v₀)^[t] u = r
  have hPj : P_const j := ⟨hj1, v₀, fun u hu ↦ by
    have hed := iterate_bfsParent_edist (hA₀_sub u hu).2 j le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, edist_eq_zero_iff] at hed
    exact hed.symm⟩
  set dstar : ℕ := Nat.find ⟨j, hPj⟩
  have hdstar_le : dstar ≤ j := Nat.find_min' ⟨j, hPj⟩ hPj
  obtain ⟨hdstar1, rstar, hrstar⟩ := Nat.find_spec ⟨j, hPj⟩
  let col : V → V := fun u ↦ (bfsParent G v₀)^[dstar - 1] u
  have hcol_nonconst : ∃ u₁ ∈ A₀, ∃ u₂ ∈ A₀, col u₁ ≠ col u₂ := by
    rcases eq_or_lt_of_le hdstar1 with hd1 | hd2
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := one_lt_card.mp (by omega : 1 < A₀.card)
      have hd1' : dstar - 1 = 0 := by omega
      exact ⟨u₁, hu₁, u₂, hu₂, by simpa [col, hd1'] using hne⟩
    · obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < A₀.card)
      by_contra hconst; push Not at hconst
      exact Nat.find_min ⟨j, hPj⟩ (show dstar - 1 < dstar by omega)
        ⟨by omega, col u₁, fun u hu ↦ (hconst u₁ hu₁ u hu).symm⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hcol12⟩ := hcol_nonconst
  -- Find `b₀ ∈ B₀` adjacent to `x, y ∈ A₀` with `col x ≠ col y`.
  let A_sub : Finset T₀ := Finset.univ.filter fun z ↦ z.val ∈ A₀
  let B_sub : Finset T₀ := Finset.univ.filter fun z ↦ z.val ∈ B₀
  have hstepA_sub : ∀ u ∈ A_sub, ∀ w : T₀, K₀.Adj u w → w ∈ B_sub := fun u hu w hadj ↦ by
    simp only [A_sub, B_sub, mem_filter, mem_univ, true_and] at hu ⊢
    exact hstepA u.val hu w.val w.property hadj
  have hstepB_sub : ∀ b ∈ B_sub, ∀ w : T₀, K₀.Adj b w → w ∈ A_sub := fun b hb w hadj ↦ by
    simp only [A_sub, B_sub, mem_filter, mem_univ, true_and] at hb ⊢
    exact hstepB b.val hb w.val w.property hadj
  have hdisj_sub : Disjoint A_sub B_sub :=
    Finset.disjoint_left.mpr fun z hzA hzB ↦ by
      simp only [A_sub, B_sub, mem_filter, mem_univ, true_and] at hzA hzB
      exact Finset.disjoint_left.mp hdisjAB hzA hzB
  obtain ⟨w_conn⟩ := hK₀_conn ⟨u₁, (hA₀_sub u₁ hu₁).1⟩ ⟨u₂, (hA₀_sub u₂ hu₂).1⟩
  obtain ⟨b₀, hb₀_sub, x, hx_sub, y, hy_sub, hxb, hyb, hcolxy⟩ :=
    exists_bichromatic_pair_of_walk (col := fun z : T₀ ↦ col z.val) (A₀ := A_sub) (B₀ := B_sub)
      hstepA_sub hstepB_sub
      (fun u hu v hv hadj ↦ by
        have huA : u.val ∈ A₀ := (mem_filter.mp hu).2
        have hvA : v.val ∈ A₀ := (mem_filter.mp hv).2
        exact hnoLj u.val (mem_inter.mp huA).2 v.val (mem_inter.mp hvA).2 hadj)
      w_conn (by simp [A_sub, hu₁]) (by simp [A_sub, hu₂]) hcol12
  -- Greedily grow an alternating path of length `2 * m - 1` from `b₀` avoiding `{x, y}`.
  let m : ℕ := k - dstar
  obtain ⟨a_m, q, hq, hqlen, hqav, _, hqOdd⟩ :=
    exists_avoiding_path_of_minDegree K₀ hstepA_sub hstepB_sub hdisj_sub hK₀_deg
      hb₀_sub hx_sub hy_sub (2 * m - 1) (by omega)
  have ham_A : a_m.val ∈ A₀ := by
    have ham_sub : a_m ∈ A_sub := hqOdd ⟨m - 1, by omega⟩
    simpa [A_sub] using ham_sub
  -- Pick `u ∈ {x, y}` with `col u.1 ≠ col a_m.1`.
  obtain ⟨u, hu_eq, hu_sub, hub, hcol_ua⟩ :
      ∃ u : T₀, (u = x ∨ u = y) ∧ u ∈ A_sub ∧ K₀.Adj u b₀ ∧ col u.val ≠ col a_m.val := by
    by_cases h1 : col x.val ≠ col a_m.val
    · exact ⟨x, Or.inl rfl, hx_sub, hxb, h1⟩
    · push Not at h1
      exact ⟨y, Or.inr rfl, hy_sub, hyb, fun h2 ↦ hcolxy (h1.trans h2.symm)⟩
  have hu_not_q : u ∉ q.support := fun hmem ↦ by
    rcases hu_eq with rfl | rfl
    · exact (hqav u hmem).1 rfl
    · exact (hqav u hmem).2 rfl
  have hu_A : u.val ∈ A₀ := by simpa [A_sub] using hu_sub
  let emb : K₀ →g G := (Embedding.induce (T₀ : Set V)).toHom
  let R₀ : G.Walk (emb u) (emb a_m) := (Walk.cons hub q).map emb
  have hR₀_len : R₀.length = 2 * m := by
    rw [Walk.length_map, Walk.length_cons, hqlen]; omega
  have hR₀_supp : ∀ z ∈ R₀.support, z ∈ L j ∪ L (j + 1) := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨z', _, rfl⟩ := hz
    exact hT₀U z'.property
  have hu_emb : emb u = u.val := rfl
  have ha_emb : emb a_m = a_m.val := rfl
  let R : G.Walk u.val a_m.val := R₀.copy hu_emb ha_emb
  have hR_path : R.IsPath :=
    (Walk.isPath_copy _ _ _).mpr ((hq.cons hu_not_q).map Subtype.val_injective)
  have hR_len : R.length = 2 * m := by
    dsimp only [R]; rw [Walk.length_copy]; exact hR₀_len
  have hR_supp : ∀ z ∈ R.support, z ∈ L j ∪ L (j + 1) := fun z hz ↦ by
    dsimp only [R] at hz; rw [Walk.support_copy] at hz; exact hR₀_supp z hz
  have hR_ed : ∀ z ∈ R.support, G.edist v₀ z = (j : ℕ∞) ∨ G.edist v₀ z = ((j + 1 : ℕ) : ℕ∞) := by
    intro z hz
    rcases mem_union.mp (hR_supp z hz) with h1 | h2
    · exact Or.inl (mem_filter.mp h1).2
    · exact Or.inr (mem_filter.mp h2).2
  obtain ⟨c, hc, hclen⟩ := close_bfs_tree_cycle hdstar1 hdstar_le
    (hA₀_sub u.val hu_A).2 (hA₀_sub a_m.val ham_A).2 (hrstar u.val hu_A) (hrstar a_m.val ham_A)
    hcol_ua hR_path hR_ed
  exact ⟨rstar, c, hc, by omega⟩

end BfsLayersAndEvenCycles

/-! ### Bondy–Simonovits even-cycle theorem -/

section BondySimonovits

private lemma ncard_edgeSet_le_of_free_cycleGraph_two_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hG : (cycleGraph (2 * k)).Free G) :
    (G.edgeSet.ncard : ℝ) ≤ 18 * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  classical
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]
  change (G.edgeFinset.card : ℝ) ≤ _
  by_cases hn0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hE : G.edgeFinset = ∅ := by ext e; rcases e with ⟨a, _⟩; exact isEmptyElim a
    rw [hE, card_empty, hn0, Nat.cast_zero]
    have hexp : (0 : ℝ) < 1 + 1 / (k : ℝ) := by positivity
    rw [Real.zero_rpow hexp.ne', mul_zero]
  have hn1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn0
  set n : ℕ := Fintype.card V
  by_contra hgt
  push Not at hgt
  let d : ℕ := ⌈8 * (k : ℝ) * (n : ℝ) ^ (1 / (k : ℝ))⌉₊
  have hnR_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow hnR_ge (by positivity)
  have hd_lb_real : 8 * (k : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_ge_8k : 8 * k ≤ d := by
    have : (8 * (k : ℝ)) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hd_lt_9k : (d : ℝ) < 9 * (k : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) := by
    have hceil : (d : ℝ) < 8 * (k : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have h2dn_lt : 2 * d * n < G.edgeFinset.card := by
    have hltR : ((2 * d * n : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by
      have hsplit : (n : ℝ) ^ (1 + 1 / (k : ℝ)) = (n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) := by
        rw [Real.rpow_add hnR_pos, Real.rpow_one]
      push_cast
      rw [hsplit] at hgt
      nlinarith
    exact_mod_cast hltR
  obtain ⟨G₁, inst₁, hG₁le, hG₁bip, hG₁card⟩ := exists_isBipartite_le_two_mul_card_edgeFinset_ge G
  have hG₁_edges : d * n < G₁.edgeFinset.card := by
    have hmul : 2 * d * n = 2 * (d * n) := by ring
    omega
  obtain ⟨S, ⟨v₀, hv₀⟩, hSmin⟩ := exists_induce_minDegree_ge_of_card_edgeFinset_gt hG₁_edges
  let G₂ : SimpleGraph S := G₁.induce (S : Set V)
  have hG₂bip : G₂.IsBipartite := by
    obtain ⟨c⟩ := hG₁bip
    exact ⟨c.comp (Embedding.induce (S : Set V)).toHom⟩
  have hG₂min : ∀ v : S, d + 1 ≤ G₂.degree v := fun v ↦ hSmin.trans (G₂.minDegree_le_degree v)
  have hvol : (Fintype.card S : ℝ) < ((d : ℝ) / (8 * (k : ℝ))) ^ (k - 1) * (d : ℝ) := by
    have hpow_lb : (8 * (k : ℝ)) ^ k * (n : ℝ) ≤ (d : ℝ) ^ k := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * (k : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)))
        hd_lb_real k
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (k : ℝ))) k,
        ← Real.rpow_mul hnR_pos.le, one_div_mul_cancel hkR_pos.ne', Real.rpow_one] at hp
      exact hp
    have h8k_pos : (0 : ℝ) < (8 * (k : ℝ)) ^ (k - 1) := by positivity
    have hdiv_eq : ((d : ℝ) / (8 * (k : ℝ))) ^ (k - 1) * (d : ℝ) =
        (d : ℝ) ^ k / (8 * (k : ℝ)) ^ (k - 1) := by
      rw [div_pow, div_mul_eq_mul_div, ← pow_succ, show k - 1 + 1 = k by omega]
    have hbig : 8 * (k : ℝ) * (n : ℝ) ≤ (d : ℝ) ^ k / (8 * (k : ℝ)) ^ (k - 1) := by
      rw [le_div_iff₀ h8k_pos]
      calc 8 * (k : ℝ) * (n : ℝ) * (8 * (k : ℝ)) ^ (k - 1)
          = (8 * (k : ℝ)) ^ k * (n : ℝ) := by
            rw [mul_right_comm, ← pow_succ', show k - 1 + 1 = k by omega]
        _ ≤ (d : ℝ) ^ k := hpow_lb
    have hS_le : (Fintype.card S : ℝ) ≤ (n : ℝ) := by
      rw [Fintype.card_coe]; exact_mod_cast (card_le_univ S)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [hdiv_eq]; nlinarith
  obtain ⟨j, hj1, hjk, hdense⟩ :=
    exists_dense_adjacent_layers G₂ hG₂bip hk hd_ge_8k hG₂min ⟨v₀, hv₀⟩ hvol
  obtain ⟨u, c, hc, hclen⟩ :=
    exists_cycle_two_mul_of_dense_layers G₂ hG₂bip hk hj1 hjk ⟨v₀, hv₀⟩ hdense
  have hcopy₂ : cycleGraph (2 * k) ⊑ G₂ :=
    (cycleGraph_isContained_iff (by omega : 2 < 2 * k)).mpr ⟨u, c, hc, hclen⟩
  exact hG ((hcopy₂.trans ⟨Copy.induce G₁ (S : Set V)⟩).trans (IsContained.of_le hG₁le))

/-- **Bondy–Simonovits even-cycle theorem**: for `k ≥ 2`, every finite `C_{2k}`-free simple graph
`G` satisfies `|E(G)| ≤ 18 * k * |V(G)| ^ (1 + 1 / k)`. -/
theorem card_edgeFinset_le_of_free_cycleGraph_two_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (hG : (cycleGraph (2 * k)).Free G) :
    (G.edgeFinset.card : ℝ) ≤ 18 * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  have hncard : G.edgeFinset.card = G.edgeSet.ncard := by
    classical
    rw [Set.ncard_eq_toFinset_card' G.edgeSet]
    congr 1
  rw [hncard]
  exact ncard_edgeSet_le_of_free_cycleGraph_two_mul hk hG

/-- **Bondy–Simonovits even-cycle theorem** (existential constant form): for every `k ≥ 2`, there
exists `C > 0` such that every finite `C_{2k}`-free simple graph `G` satisfies
`|E(G)| ≤ C * |V(G)| ^ (1 + 1 / k)`. -/
theorem exists_card_edgeFinset_le_of_free_cycleGraph_two_mul.{u} {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
        (cycleGraph (2 * k)).Free G →
        (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) :=
  ⟨18 * (k : ℝ), by positivity, fun _ _ hG ↦ card_edgeFinset_le_of_free_cycleGraph_two_mul hk hG⟩

/-- **Bondy–Simonovits bound on the extremal number**: for `k ≥ 2` and every `n : ℕ`,
`ex(n; C_{2k}) ≤ 18 * k * n ^ (1 + 1 / k)`. -/
theorem extremalNumber_cycleGraph_two_mul_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (extremalNumber n (cycleGraph (2 * k)) : ℝ) ≤
      18 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  have hm : (0 : ℝ) ≤ 18 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by positivity
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg (V := Fin n) (cycleGraph (2 * k)) hm]
  intro G _ hG
  simpa only [Fintype.card_fin] using card_edgeFinset_le_of_free_cycleGraph_two_mul hk hG

/-- **Asymptotic Bondy–Simonovits bound**: for `k ≥ 2`, `ex(n; C_{2k}) = O(n ^ (1 + 1 / k))` as
`n → ∞`. -/
theorem isBigO_extremalNumber_cycleGraph_two_mul {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ (extremalNumber n (cycleGraph (2 * k)) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  refine IsBigO.of_bound (18 * (k : ℝ)) (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact extremalNumber_cycleGraph_two_mul_le hk n

end BondySimonovits

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: the star `K_{1,3}` is nontrivial (`≠ ⊥`) and `C_4`-free. -/
theorem free_cycleGraph_four_completeBipartiteGraph_one_three :
    (cycleGraph 4).Free (completeBipartiteGraph (Fin 1) (Fin 3)) ∧
      completeBipartiteGraph (Fin 1) (Fin 3) ≠ ⊥ := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hstep : ∀ {a b : Fin 1 ⊕ Fin 3},
        (completeBipartiteGraph (Fin 1) (Fin 3)).Adj a b → a.isLeft ≠ b.isLeft := by
      rintro (a | a) (b | b) h <;> simp at h ⊢
    have h01 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
    have h12 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2))
    have h23 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
    have hleft : ∀ {i j : Fin 4}, (f i).isLeft → (f j).isLeft → i = j := by
      intro i j hi hj
      apply f.injective
      cases hfi : f i with
      | inl a =>
        cases hfj : f j with
        | inl b => simp [Subsingleton.elim a b]
        | inr _ => simp_all
      | inr _ => simp_all
    by_cases h0 : (f 0).isLeft
    · have h2 : (f 2).isLeft := by
        cases h1 : (f 1).isLeft <;> cases h2 : (f 2).isLeft <;> simp_all
      exact absurd (hleft h0 h2) (by decide)
    · have h1 : (f 1).isLeft := by cases hb : (f 1).isLeft <;> simp_all
      have h3 : (f 3).isLeft := by
        cases h2 : (f 2).isLeft <;> cases hb : (f 3).isLeft <;> simp_all
      exact absurd (hleft h1 h3) (by decide)
  · have hadj : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inl 0) (.inr 0) := by simp
    rw [h] at hadj; exact hadj

/-- Negative witness: `K_{2,2}` contains a copy of `C_4`. -/
theorem not_free_cycleGraph_four_completeBipartiteGraph_two_two :
    ¬ (cycleGraph 4).Free (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  intro hfree
  let g : Fin 4 → Fin 2 ⊕ Fin 2
    | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  have hg_adj : ∀ {u v : Fin 4}, (cycleGraph 4).Adj u v →
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (g u) (g v) := by
    have hpar : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → (u.val + v.val) % 2 = 1 := by decide
    intro u v huv; have := hpar u v huv; fin_cases u <;> fin_cases v <;> simp_all [g]
  have hg_inj : Function.Injective g := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [g]
  exact hfree ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩

private def matchingFour : SimpleGraph (Fin 4) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

private instance : DecidableRel matchingFour.Adj := fun _ _ ↦ by
  dsimp [matchingFour]; infer_instance

/-- Positive witness for `P_3`: the two-edge matching on `Fin 4` is `pathGraph 3`-free, nonempty
(`≠ ⊥`), and attains equality `2 * |E(G)| = (3 - 2) * |V(G)|` in the Erdős–Gallai bound. -/
theorem exists_free_pathGraph_three_eq_bound_fin_four :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      (pathGraph 3).Free G ∧ G ≠ ⊥ ∧ 2 * G.edgeFinset.card = (3 - 2) * Fintype.card (Fin 4) := by
  refine ⟨matchingFour, inferInstance, ?_, ?_, ?_⟩
  · rintro ⟨f⟩
    have hno : ∀ a b c : Fin 4, matchingFour.Adj a b → matchingFour.Adj b c → a ≠ c → False := by
      decide
    exact hno (f 0) (f 1) (f 2)
      (f.toHom.map_adj (by decide : (pathGraph 3).Adj 0 1))
      (f.toHom.map_adj (by decide : (pathGraph 3).Adj 1 2))
      (fun h ↦ absurd (f.injective h) (by decide))
  · intro hbot; have hadj : matchingFour.Adj 0 1 := by simp [matchingFour]
    rw [hbot] at hadj; exact hadj
  · have hset : matchingFour.edgeFinset = {s((0 : Fin 4), 1), s(2, 3)} := by
      ext ⟨a, b⟩; rw [mem_edgeFinset, mem_edgeSet]; revert a b; decide
    rw [hset]; decide

/-- Negative witness for `P_3`: the complete graph `K_3` contains a copy of `pathGraph 3`. -/
theorem not_free_pathGraph_three_top_fin_three :
    ¬ (pathGraph 3).Free (⊤ : SimpleGraph (Fin 3)) :=
  fun hfree ↦ hfree ⟨⟨⟨id, fun h ↦ h.ne⟩, Function.injective_id⟩⟩

end Witnesses

end SimpleGraph
