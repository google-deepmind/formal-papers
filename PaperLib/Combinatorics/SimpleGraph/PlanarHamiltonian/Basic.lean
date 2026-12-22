module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Topology.Path.Arc

/-!
# Hamiltonian Walks, Bipartite Balance, the Octahedron Witness, and Sharpness

This module develops foundational results under standard Lean axioms for Hamiltonian planar
graph theory on canonical `SimpleGraph` carriers (`namespace SimpleGraph`):

1. **Hamiltonian walk extraction (`SimpleGraph.IsHamiltonian.exists_isHamiltonian_walk`)**:
   every finite Hamiltonian simple graph (`G.IsHamiltonian`) is nonempty and admits endpoints
   `u v : V` and a spanning path `p : G.Walk u v` (`p.IsHamiltonian`), handling both the singleton
   base case (`Walk.nil`) and the nontrivial cycle case (`c.tail`).
2. **Bipartite parity balance and cardinality obstructions
   (`prop:phb_hamiltonian_walk_and_bipartite`)**:
   for a covering bipartition `G.IsBipartiteWith X Y` with `X ∪ Y = Set.univ`, any Hamiltonian
   walk satisfies `X.ncard ≤ Y.ncard + 1` and `Y.ncard ≤ X.ncard + 1` (ruling out Hamiltonian
   walks whenever `X.ncard + 2 ≤ Y.ncard`), and when `2 ≤ Fintype.card V`, unequal part sizes
   `X.ncard ≠ Y.ncard` preclude Hamiltonicity (`¬ G.IsHamiltonian`).
3. **The antipodal regular octahedron witness (`thm:phb_octahedron_witness`)**:
   `SimpleGraph.antipodalOctahedronGraph` on `Fin 6` (complement of the three antipodal edges
   `{0, 3}`, `{1, 4}`, `{2, 5}`), proved unconditionally under standard Lean axioms to be
   `4`-vertex-connected, Hamiltonian (with explicit `6`-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`),
   `3`-colorable, `CliqueFree 4`, Wagner-planar, Kuratowski-planar, straight-line planar, and
   topologically planar.
4. **Complete bipartite connectivity and hypothesis-sharpness counterexamples
   (`prop:phb_sharpness_witnesses`)**:
   - General `k`-vertex-connectivity of `completeBipartiteGraph (Fin m) (Fin n)` when `1 ≤ k`,
     `k ≤ m`, and `k ≤ n` (`isVertexConnected_completeBipartiteGraph`).
   - Planarity cannot be dropped: `K_{4,5}` is `4`-vertex-connected, not Wagner-planar, and not
     Hamiltonian; `K_{4,6}` is `4`-vertex-connected, not Wagner-planar, not Hamiltonian, and has
     no Hamiltonian walk.
   - `4`-vertex-connectivity cannot be relaxed to `2`-vertex-connectivity: `K_{2,4}` is
     straight-line, topologically, Kuratowski-, and Wagner-planar and `2`-vertex-connected (though
     not `3`-vertex-connected), yet is neither Hamiltonian nor traceable by a Hamiltonian walk.

## Main declarations

* `SimpleGraph.IsHamiltonian.exists_isHamiltonian_walk`: spanning path extraction from any finite
  Hamiltonian simple graph.
* `SimpleGraph.IsBipartiteWith.ncard_le_add_one_of_isHamiltonian_walk`,
  `SimpleGraph.IsBipartiteWith.not_isHamiltonian_walk_of_add_two_le_ncard`,
  `SimpleGraph.IsBipartiteWith.ncard_eq_of_isHamiltonianCycle`,
  `SimpleGraph.IsBipartiteWith.not_isHamiltonian_of_ncard_ne`: bipartite parity balance and
  obstructions to Hamiltonian walks and Hamiltonian cycles.
* `SimpleGraph.antipodalOctahedronGraph`, `SimpleGraph.antipodalOctahedronGraph_def`,
  `SimpleGraph.antipodalOctahedronGraph_adj`,
  `SimpleGraph.isVertexConnected_four_antipodalOctahedronGraph`,
  `SimpleGraph.isHamiltonian_antipodalOctahedronGraph`,
  `SimpleGraph.exists_isHamiltonian_walk_antipodalOctahedronGraph`,
  `SimpleGraph.colorable_three_antipodalOctahedronGraph`,
  `SimpleGraph.cliqueFree_four_antipodalOctahedronGraph`,
  `SimpleGraph.isWagnerPlanar_antipodalOctahedronGraph`,
  `SimpleGraph.isKuratowskiPlanar_antipodalOctahedronGraph`,
  `SimpleGraph.isStraightLinePlanar_antipodalOctahedronGraph`,
  `SimpleGraph.isTopologicallyPlanar_antipodalOctahedronGraph`: regular octahedron base-case
  witness under standard Lean axioms.
* `SimpleGraph.isVertexConnected_completeBipartiteGraph`,
  `SimpleGraph.isVertexConnected_four_completeBipartiteGraph_fin4_fin5`,
  `SimpleGraph.not_isWagnerPlanar_completeBipartiteGraph_fin4_fin5`,
  `SimpleGraph.not_isHamiltonian_completeBipartiteGraph_fin4_fin5`,
  `SimpleGraph.isVertexConnected_four_completeBipartiteGraph_fin4_fin6`,
  `SimpleGraph.not_isWagnerPlanar_completeBipartiteGraph_fin4_fin6`,
  `SimpleGraph.not_isHamiltonian_completeBipartiteGraph_fin4_fin6`,
  `SimpleGraph.not_isHamiltonian_walk_completeBipartiteGraph_fin4_fin6`,
  `SimpleGraph.isStraightLinePlanar_completeBipartiteGraph_fin2_fin4`,
  `SimpleGraph.isTopologicallyPlanar_completeBipartiteGraph_fin2_fin4`,
  `SimpleGraph.isKuratowskiPlanar_completeBipartiteGraph_fin2_fin4`,
  `SimpleGraph.isWagnerPlanar_completeBipartiteGraph_fin2_fin4`,
  `SimpleGraph.isVertexConnected_two_completeBipartiteGraph_fin2_fin4`,
  `SimpleGraph.not_isVertexConnected_three_completeBipartiteGraph_fin2_fin4`,
  `SimpleGraph.not_isHamiltonian_completeBipartiteGraph_fin2_fin4`,
  `SimpleGraph.not_isHamiltonian_walk_completeBipartiteGraph_fin2_fin4`: sharpness witnesses under
  standard Lean axioms.

## References

* Renzo Gómez, Juan Gutiérrez, *Path eccentricity of graphs*, arXiv:2202.02599 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Hamiltonian Walk Extraction and Bipartite Cardinality Obstructions -/

section HamiltonianWalkAndBipartite

/-- Every finite Hamiltonian simple graph `G` admits vertices `u v : V` and a Hamiltonian walk
`p : G.Walk u v` (`p.IsHamiltonian`). When `Fintype.card V = 1`, the zero-step walk `.nil`
suffices; otherwise the tail of a Hamiltonian cycle yields a Hamiltonian walk. -/
theorem IsHamiltonian.exists_isHamiltonian_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  by_cases h1 : Fintype.card V = 1
  · obtain ⟨u, -⟩ := Fintype.card_eq_one_iff.mp h1
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨u, u, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  · obtain ⟨u, c, hc⟩ := hG h1
    exact ⟨c.snd, u, c.tail, hc.isHamiltonian_tail⟩

private lemma walk_countP_bipartite_balance {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (pX : V → Bool)
    (hpX : ∀ x, pX x = true ↔ x ∈ X) :
    ∀ {u v : V} (q : G.Walk u v),
      (u ∈ X → v ∈ X →
        q.support.countP pX = q.support.countP (fun x ↦ !pX x) + 1) ∧
      (u ∈ Y → v ∈ Y →
        q.support.countP (fun x ↦ !pX x) = q.support.countP pX + 1) ∧
      (((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) →
        q.support.countP pX = q.support.countP (fun x ↦ !pX x)) := by
  have hpY : ∀ x, (!pX x) = true ↔ x ∈ Y := fun x ↦ by
    have hmem : x ∈ X ∪ Y := hcov ▸ Set.mem_univ x
    have hdisj := Set.disjoint_left.mp hbip.disjoint
    cases h : pX x
    · simp only [Bool.not_false, true_iff]
      have hxX : x ∉ X := fun hx ↦ by rw [(hpX x).mpr hx] at h; cases h
      exact hmem.resolve_left hxX
    · simp only [Bool.not_true]
      exact ⟨fun h' ↦ Bool.noConfusion h', fun hxY ↦ (hdisj ((hpX x).mp h) hxY).elim⟩
  intro u v q
  induction q with
  | nil =>
    rename_i w
    refine ⟨fun hwX _ ↦ ?_, fun hwY _ ↦ ?_, ?_⟩
    · have ht : pX w = true := (hpX w).mpr hwX
      simp [ht]
    · have hf : (!pX w) = true := (hpY w).mpr hwY
      have ht : pX w = false := by cases h : pX w <;> simp_all
      simp [ht]
    · rintro (⟨hwX, hwY⟩ | ⟨hwY, hwX⟩) <;>
        exact (Set.disjoint_left.mp hbip.disjoint hwX hwY).elim
  | @cons a b c hab q' ih =>
    obtain ⟨ihXX, ihYY, ihXY⟩ := ih
    have hdisj := Set.disjoint_left.mp hbip.disjoint
    rcases hbip.mem_of_adj hab with ⟨haX, hbY⟩ | ⟨haY, hbX⟩
    · have hpa : pX a = true := (hpX a).mpr haX
      have haY : a ∉ Y := hdisj haX
      refine ⟨fun _ hcX ↦ ?_, fun haY' _ ↦ (haY haY').elim, ?_⟩
      · have heq := ihXY (Or.inr ⟨hbY, hcX⟩)
        simp [Walk.support_cons, hpa, heq, add_comm]
      · rintro (⟨_, hcY⟩ | ⟨haY', _⟩)
        · have heq := ihYY hbY hcY
          simp [Walk.support_cons, hpa]
          omega
        · exact (haY haY').elim
    · have hpa' : (!pX a) = true := (hpY a).mpr haY
      have hpa : pX a = false := by cases h : pX a <;> simp_all
      have haX : a ∉ X := fun hx ↦ hdisj hx haY
      refine ⟨fun haX' _ ↦ (haX haX').elim, fun _ hcY ↦ ?_, ?_⟩
      · have heq := ihXY (Or.inl ⟨hbX, hcY⟩)
        simp [Walk.support_cons, hpa, heq, add_comm]
      · rintro (⟨haX', _⟩ | ⟨_, hcX⟩)
        · exact (haX haX').elim
        · have heq := ihXX hbX hcX
          simp [Walk.support_cons, hpa]
          omega

private lemma countP_support_eq_ncard_of_isHamiltonian_walk {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsHamiltonian) (S : Set V) (pS : V → Bool)
    (hpS : ∀ x, pS x = true ↔ x ∈ S) :
    p.support.countP pS = S.ncard := by
  have : Finite V := hp.finite
  have hnodup : (p.support.filter pS).Nodup := hp.isPath.support_nodup.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup,
    ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, hp.mem_support, true_and, hpS]

/-- **Bipartite Hamiltonian walk balance**: if `G` admits a covering bipartition `(X, Y)` with
`X ∪ Y = Set.univ` and `p : G.Walk u v` is a Hamiltonian walk, then `X.ncard ≤ Y.ncard + 1` and
`Y.ncard ≤ X.ncard + 1` (and `X.ncard = Y.ncard` whenever `u` and `v` lie in opposite parts). -/
theorem IsBipartiteWith.ncard_le_add_one_of_isHamiltonian_walk {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) :
    X.ncard ≤ Y.ncard + 1 ∧ Y.ncard ≤ X.ncard + 1 ∧
      (((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) → X.ncard = Y.ncard) := by
  classical
  let pX : V → Bool := fun x ↦ decide (x ∈ X)
  have hpX : ∀ x, pX x = true ↔ x ∈ X := fun x ↦ decide_eq_true_iff
  have hpY : ∀ x, (!pX x) = true ↔ x ∈ Y := fun x ↦ by
    have hmem : x ∈ X ∪ Y := hcov ▸ Set.mem_univ x
    have hdisj := Set.disjoint_left.mp hbip.disjoint
    simp only [pX, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hxX ↦ hmem.resolve_left hxX, fun hxY hxX ↦ hdisj hxX hxY⟩
  have hcX := countP_support_eq_ncard_of_isHamiltonian_walk hp X pX hpX
  have hcY := countP_support_eq_ncard_of_isHamiltonian_walk hp Y (fun x ↦ !pX x) hpY
  obtain ⟨hXX, hYY, hXY⟩ := walk_countP_bipartite_balance hbip hcov pX hpX p
  rw [hcX, hcY] at hXX hYY hXY
  have hu : u ∈ X ∨ u ∈ Y := (Set.mem_union u X Y).mp (hcov ▸ Set.mem_univ u)
  have hv : v ∈ X ∨ v ∈ Y := (Set.mem_union v X Y).mp (hcov ▸ Set.mem_univ v)
  refine ⟨?_, ?_, hXY⟩
  · rcases hu with huX | huY <;> rcases hv with hvX | hvY
    · have := hXX huX hvX; omega
    · have := hXY (Or.inl ⟨huX, hvY⟩); omega
    · have := hXY (Or.inr ⟨huY, hvX⟩); omega
    · have := hYY huY hvY; omega
  · rcases hu with huX | huY <;> rcases hv with hvX | hvY
    · have := hXX huX hvX; omega
    · have := hXY (Or.inl ⟨huX, hvY⟩); omega
    · have := hXY (Or.inr ⟨huY, hvX⟩); omega
    · have := hYY huY hvY; omega

/-- **Bipartite Hamiltonian walk obstruction**: if `G.IsBipartiteWith X Y` with `X ∪ Y = Set.univ`
and `X.ncard + 2 ≤ Y.ncard`, then `G` admits no Hamiltonian walk between any pair of vertices. -/
theorem IsBipartiteWith.not_isHamiltonian_walk_of_add_two_le_ncard {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hlen : X.ncard + 2 ≤ Y.ncard)
    {u v : V} (p : G.Walk u v) : ¬ p.IsHamiltonian := fun hp ↦ by
  have hbal := (hbip.ncard_le_add_one_of_isHamiltonian_walk hcov hp).2.1
  omega

/-- Every Hamiltonian cycle in a simple graph with covering bipartition `(X, Y)` forces
`X.ncard = Y.ncard`. -/
theorem IsBipartiteWith.ncard_eq_of_isHamiltonianCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    {u : V} {c : G.Walk u u} (hc : c.IsHamiltonianCycle) :
    X.ncard = Y.ncard := by
  have hadj : G.Adj u c.snd := c.adj_snd hc.not_nil
  have hopp : (c.snd ∈ X ∧ u ∈ Y) ∨ (c.snd ∈ Y ∧ u ∈ X) := by
    rcases hbip.mem_of_adj hadj with ⟨huX, hsY⟩ | ⟨huY, hsX⟩
    · exact Or.inr ⟨hsY, huX⟩
    · exact Or.inl ⟨hsX, huY⟩
  exact (hbip.ncard_le_add_one_of_isHamiltonian_walk hcov hc.isHamiltonian_tail).2.2 hopp

/-- **Bipartite unequal-sides Hamiltonicity obstruction**: if `G.IsBipartiteWith X Y` with
`X ∪ Y = Set.univ`, `2 ≤ Fintype.card V`, and `X.ncard ≠ Y.ncard`, then `¬ G.IsHamiltonian`. -/
theorem IsBipartiteWith.not_isHamiltonian_of_ncard_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hcard : 2 ≤ Fintype.card V) (hne : X.ncard ≠ Y.ncard) :
    ¬ G.IsHamiltonian := by
  intro hG
  have hne1 : Fintype.card V ≠ 1 := by omega
  obtain ⟨u, c, hc⟩ := hG hne1
  exact hne (hbip.ncard_eq_of_isHamiltonianCycle hcov hc)

end HamiltonianWalkAndBipartite

/-! ### 2. The Regular Octahedron Base-Case Witness (`Fin 6`) -/

section AntipodalOctahedron

/-- The $6$-vertex regular octahedron graph on `Fin 6` realized as the complement of the
$3$-edge antipodal perfect matching `{0, 3}`, `{1, 4}`, `{2, 5}`: vertices `i` and `j` are
adjacent if and only if `i ≠ j`, `i.val + 3 ≠ j.val`, and `j.val + 3 ≠ i.val`. -/
def antipodalOctahedronGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val + 3 ≠ j.val ∧ j.val + 3 ≠ i.val
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _, _⟩ ↦ h1 rfl⟩

/-- Definitional expansion of `SimpleGraph.antipodalOctahedronGraph`. -/
theorem antipodalOctahedronGraph_def :
    antipodalOctahedronGraph =
      SimpleGraph.mk (fun i j : Fin 6 ↦ i ≠ j ∧ i.val + 3 ≠ j.val ∧ j.val + 3 ≠ i.val)
        ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
        ⟨fun _ ⟨h1, _, _⟩ ↦ h1 rfl⟩ := rfl

/-- Decidable adjacency instance for `SimpleGraph.antipodalOctahedronGraph`. -/
instance instDecidableRelAntipodalOctahedronGraphAdj :
    DecidableRel antipodalOctahedronGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ i.val + 3 ≠ j.val ∧ j.val + 3 ≠ i.val))

@[simp, grind =]
theorem antipodalOctahedronGraph_adj {i j : Fin 6} :
    antipodalOctahedronGraph.Adj i j ↔ i ≠ j ∧ i.val + 3 ≠ j.val ∧ j.val + 3 ≠ i.val :=
  Iff.rfl

private lemma antipodalOctahedron_exists_common_neighbor_all :
    ∀ (S : Finset (Fin 6)), S.card ≤ 3 →
      ∀ (a b : Fin 6), a ∉ S → b ∉ S → a ≠ b → ¬ antipodalOctahedronGraph.Adj a b →
        ∃ c : Fin 6, c ∉ S ∧ antipodalOctahedronGraph.Adj a c ∧
          antipodalOctahedronGraph.Adj c b := by
  decide

/-- The regular octahedron `antipodalOctahedronGraph` on `Fin 6` is `4`-vertex-connected. -/
theorem isVertexConnected_four_antipodalOctahedronGraph :
    antipodalOctahedronGraph.IsVertexConnected 4 := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨by norm_num, fun {s} hs ↦ ?_⟩
  let S : Finset (Fin 6) := s.toFinset
  have hScard : S.card ≤ 3 := by
    rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs
    have hlt : S.card < 4 := by exact_mod_cast hs
    omega
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  by_cases hab : a = b
  · subst hab; exact .refl _
  · by_cases hadj : antipodalOctahedronGraph.Adj a b
    · exact (induce_adj.mpr hadj).reachable
    · have haS : a ∉ S := by simpa [S] using ha
      have hbS : b ∉ S := by simpa [S] using hb
      obtain ⟨c, hcS, hac, hcb⟩ :=
        antipodalOctahedron_exists_common_neighbor_all S hScard a b haS hbS hab hadj
      have hc : c ∈ sᶜ := by simpa [S] using hcS
      exact (induce_adj.mpr hac :
          (antipodalOctahedronGraph.induce sᶜ).Adj ⟨a, ha⟩ ⟨c, hc⟩).reachable.trans
        (induce_adj.mpr hcb).reachable

private def antipodalOctahedronCycle : antipodalOctahedronGraph.Walk 0 0 :=
  Walk.cons (v := (1 : Fin 6)) (by decide)
    (Walk.cons (v := (2 : Fin 6)) (by decide)
      (Walk.cons (v := (3 : Fin 6)) (by decide)
        (Walk.cons (v := (4 : Fin 6)) (by decide)
          (Walk.cons (v := (5 : Fin 6)) (by decide)
            (Walk.cons (v := (0 : Fin 6)) (by decide) .nil)))))

private lemma isHamiltonianCycle_antipodalOctahedronCycle :
    antipodalOctahedronCycle.IsHamiltonianCycle := by
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, rfl⟩
  rw [antipodalOctahedronCycle, Walk.cons_isCycle_iff]
  exact ⟨by simp [Walk.isPath_def], by decide⟩

/-- The regular octahedron `antipodalOctahedronGraph` on `Fin 6` is Hamiltonian (witnessed by the
explicit `6`-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`). -/
theorem isHamiltonian_antipodalOctahedronGraph : antipodalOctahedronGraph.IsHamiltonian :=
  isHamiltonianCycle_antipodalOctahedronCycle.isHamiltonian

/-- The regular octahedron `antipodalOctahedronGraph` admits a Hamiltonian walk. -/
theorem exists_isHamiltonian_walk_antipodalOctahedronGraph :
    ∃ (u v : Fin 6) (p : antipodalOctahedronGraph.Walk u v), p.IsHamiltonian :=
  isHamiltonian_antipodalOctahedronGraph.exists_isHamiltonian_walk

/-- Proper `3`-colorability of `antipodalOctahedronGraph` via residue modulo `3`
(`i ↦ i.val % 3`), whose color classes are the three antipodal non-edges `{0, 3}`, `{1, 4}`, and
`{2, 5}`. -/
theorem colorable_three_antipodalOctahedronGraph : antipodalOctahedronGraph.Colorable 3 := by
  refine ⟨Coloring.mk (fun i : Fin 6 ↦ ⟨i.val % 3, by omega⟩) ?_⟩
  intro i j hadj
  rw [antipodalOctahedronGraph_adj] at hadj
  simp only [ne_eq, Fin.ext_iff] at hadj ⊢
  omega

/-- The regular octahedron `antipodalOctahedronGraph` is `K_4`-free (`CliqueFree 4`). -/
theorem cliqueFree_four_antipodalOctahedronGraph : antipodalOctahedronGraph.CliqueFree 4 := by
  obtain ⟨c⟩ := colorable_three_antipodalOctahedronGraph
  intro t ht
  have hinj : Set.InjOn c (t : Set (Fin 6)) := fun x hx y hy heq ↦ by
    by_contra hne
    exact c.valid (ht.isClique hx hy hne) heq
  have hcard : t.card ≤ Fintype.card (Fin 3) :=
    (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_univ _)
  rw [ht.card_eq, Fintype.card_fin] at hcard
  omega

private lemma exists_four_singletons_of_five_disjoint_fin6
    (B : Fin 5 → Finset (Fin 6))
    (hne : ∀ i, (B i).Nonempty)
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    ∃ f : Fin 4 ↪ Fin 5, ∀ a : Fin 4, ∃ v : Fin 6, B (f a) = {v} := by
  have hsum : ∑ i : Fin 5, (B i).card ≤ 6 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    exact (Finset.card_le_univ _).trans (by simp)
  have hge1 : ∀ i : Fin 5, 1 ≤ (B i).card := fun i ↦ (hne i).card_pos
  let S1 : Finset (Fin 5) := Finset.univ.filter (fun i ↦ (B i).card = 1)
  have hcard_S1 : 4 ≤ S1.card := by
    by_contra hlt
    have hS1_le : S1.card ≤ 3 := by omega
    have hge2 : ∀ i ∈ S1ᶜ, 2 ≤ (B i).card := fun i hi ↦ by
      simp only [S1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := hge1 i
      omega
    have hsplit : ∑ i : Fin 5, (B i).card =
        ∑ i ∈ S1, (B i).card + ∑ i ∈ S1ᶜ, (B i).card :=
      (Finset.sum_add_sum_compl S1 _).symm
    have h1_bound : ∑ i ∈ S1, 1 ≤ ∑ i ∈ S1, (B i).card :=
      Finset.sum_le_sum fun i _ ↦ hge1 i
    have h2_bound : ∑ i ∈ S1ᶜ, 2 ≤ ∑ i ∈ S1ᶜ, (B i).card :=
      Finset.sum_le_sum hge2
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1_bound h2_bound
    have hcompl : S1.card + S1ᶜ.card = 5 := by
      simp
    omega
  obtain ⟨T, hTS1, hTcard⟩ := Finset.exists_subset_card_eq hcard_S1
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  refine ⟨⟨fun a ↦ (e a).val, fun a b hab ↦ e.injective (Subtype.ext hab)⟩, fun a ↦ ?_⟩
  have hmem : (e a).val ∈ S1 := hTS1 (e a).property
  simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact Finset.card_eq_one.mp hmem

private lemma not_exists_bijection_k33_antipodalOctahedron :
    ¬ ∃ f : Fin 3 ⊕ Fin 3 → Fin 6, Function.Bijective f ∧
      ∀ i j : Fin 3, antipodalOctahedronGraph.Adj (f (Sum.inl i)) (f (Sum.inr j)) := by
  rintro ⟨f, hbij, hadj⟩
  let L : Finset (Fin 6) := Finset.univ.image (fun i : Fin 3 ↦ f (Sum.inl i))
  have hLcard : L.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ Sum.inl.inj (hbij.1 hij)),
      Finset.card_fin]
  have hno_split : ∀ S : Finset (Fin 6), S.card = 3 →
      ∃ x ∈ S, ∃ y ∉ S, ¬ antipodalOctahedronGraph.Adj x y ∧ x ≠ y := by decide
  obtain ⟨x, hxL, y, hyL, hnadj, _⟩ := hno_split L hLcard
  rw [Finset.mem_image] at hxL
  obtain ⟨i, -, rfl⟩ := hxL
  obtain ⟨w, rfl⟩ := hbij.2 y
  rcases w with j | j
  · exact hyL (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  · exact hnadj (hadj i j)

/-- The regular octahedron `antipodalOctahedronGraph` on `Fin 6` is Wagner-planar (excluding both
`K_5` and `K_{3,3}` as connected branch-set minors). -/
theorem isWagnerPlanar_antipodalOctahedronGraph : antipodalOctahedronGraph.IsWagnerPlanar := by
  classical
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · let Bf : Fin 5 → Finset (Fin 6) := fun i ↦ (B i).toFinset
    have hne : ∀ i, (Bf i).Nonempty := fun i ↦ Set.toFinset_nonempty.mpr (hB.nonempty i)
    have hdisj : Pairwise (fun i j ↦ Disjoint (Bf i) (Bf j)) := fun i j hij ↦
      Set.disjoint_toFinset.mpr (hB.disjoint hij)
    obtain ⟨f, hsing⟩ := exists_four_singletons_of_five_disjoint_fin6 Bf hne hdisj
    choose v hv using hsing
    have hv_mem : ∀ a : Fin 4, v a ∈ B (f a) := fun a ↦ by
      have hmem_f : v a ∈ (B (f a)).toFinset := by
        change v a ∈ Bf (f a)
        rw [hv a]
        exact Finset.mem_singleton_self _
      exact Set.mem_toFinset.mp hmem_f
    have hv_eq : ∀ a : Fin 4, ∀ x ∈ B (f a), x = v a := fun a x hx ↦ by
      have hmem_f : x ∈ Bf (f a) := Set.mem_toFinset.mpr hx
      rw [hv a, Finset.mem_singleton] at hmem_f
      exact hmem_f
    have hv_inj : Function.Injective v := fun a b hab ↦ by
      by_contra hne_ab
      exact Set.disjoint_left.mp (hB.disjoint (f.injective.ne hne_ab))
        (hv_mem a) (hab ▸ hv_mem b)
    let C : Finset (Fin 6) := Finset.univ.image v
    refine cliqueFree_four_antipodalOctahedronGraph C ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      have hab : f a ≠ f b := f.injective.ne fun h ↦ hxy (congrArg v h)
      obtain ⟨x', hx', y', hy', hadj⟩ := hB.exists_adj (u := f a) (v := f b) hab
      rwa [hv_eq a x' hx', hv_eq b y' hy'] at hadj
    · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
  · let Bf : Fin 3 ⊕ Fin 3 → Finset (Fin 6) := fun u ↦ (B u).toFinset
    have hge1 : ∀ u : Fin 3 ⊕ Fin 3, 1 ≤ (Bf u).card := fun u ↦
      (Set.toFinset_nonempty.mpr (hB.nonempty u)).card_pos
    have hdisj : Pairwise (fun u v ↦ Disjoint (Bf u) (Bf v)) := fun u v huv ↦
      Set.disjoint_toFinset.mpr (hB.disjoint huv)
    have hsum_le : ∑ u : Fin 3 ⊕ Fin 3, (Bf u).card ≤ 6 := by
      rw [← Finset.card_biUnion (fun u _ v _ huv ↦ hdisj huv)]
      exact (Finset.card_le_univ _).trans (by simp)
    have hcard_eq_one : ∀ u : Fin 3 ⊕ Fin 3, (Bf u).card = 1 := fun u ↦ by
      by_contra hne1
      have hgt1 : 2 ≤ (Bf u).card := by have := hge1 u; omega
      have hlt : ∑ w : Fin 3 ⊕ Fin 3, 1 < ∑ w : Fin 3 ⊕ Fin 3, (Bf w).card :=
        Finset.sum_lt_sum (fun w _ ↦ hge1 w) ⟨u, Finset.mem_univ u, hgt1⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        smul_eq_mul, mul_one] at hlt
      omega
    have hsing : ∀ u : Fin 3 ⊕ Fin 3, ∃ x : Fin 6, Bf u = {x} := fun u ↦
      Finset.card_eq_one.mp (hcard_eq_one u)
    choose f hf using hsing
    have hf_mem : ∀ u, f u ∈ B u := fun u ↦ by
      have hmem_f : f u ∈ (B u).toFinset := by
        change f u ∈ Bf u
        rw [hf u]
        exact Finset.mem_singleton_self _
      exact Set.mem_toFinset.mp hmem_f
    have hf_eq : ∀ u, ∀ x ∈ B u, x = f u := fun u x hx ↦ by
      have hmem_f : x ∈ Bf u := Set.mem_toFinset.mpr hx
      rw [hf u, Finset.mem_singleton] at hmem_f
      exact hmem_f
    have hfinj : Function.Injective f := fun u v huv ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩
    refine not_exists_bijection_k33_antipodalOctahedron ⟨f, hbij, fun i j ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hadj⟩ :=
      hB.exists_adj (u := Sum.inl i) (v := Sum.inr j) (Or.inl ⟨rfl, rfl⟩)
    rwa [hf_eq _ x hx, hf_eq _ y hy] at hadj

/-- The regular octahedron `antipodalOctahedronGraph` on `Fin 6` is Kuratowski-planar. -/
theorem isKuratowskiPlanar_antipodalOctahedronGraph :
    antipodalOctahedronGraph.IsKuratowskiPlanar :=
  isWagnerPlanar_antipodalOctahedronGraph.isKuratowskiPlanar

/-- The regular octahedron `antipodalOctahedronGraph` on `Fin 6` is straight-line planar. -/
theorem isStraightLinePlanar_antipodalOctahedronGraph :
    antipodalOctahedronGraph.IsStraightLinePlanar :=
  isKuratowskiPlanar_antipodalOctahedronGraph.isStraightLinePlanar

/-- The regular octahedron `antipodalOctahedronGraph` on `Fin 6` is topologically planar. -/
theorem isTopologicallyPlanar_antipodalOctahedronGraph :
    antipodalOctahedronGraph.IsTopologicallyPlanar :=
  isStraightLinePlanar_antipodalOctahedronGraph.isTopologicallyPlanar

end AntipodalOctahedron

/-! ### 3. Complete Bipartite Connectivity and Sharpness Counterexamples -/

section SharpnessWitnesses

/-- General `k`-vertex-connectivity of `completeBipartiteGraph (Fin m) (Fin n)`: whenever `1 ≤ k`,
`k ≤ m`, and `k ≤ n`, deleting fewer than `k` vertices leaves surviving vertices on both sides and
preserves connectivity. -/
theorem isVertexConnected_completeBipartiteGraph {k m n : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).IsVertexConnected k := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (by omega : k + 1 ≤ m + n)
  · let S : Finset (Fin m ⊕ Fin n) := s.toFinset
    have hScard : S.card < k := by
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs
      exact_mod_cast hs
    have ⟨i₀, hi₀⟩ : ∃ i : Fin m, Sum.inl i ∉ s := by
      by_contra hall
      push Not at hall
      let SL : Finset (Fin m ⊕ Fin n) := Finset.univ.image Sum.inl
      have hsub : SL ⊆ S := fun x hx ↦ by
        rw [Finset.mem_image] at hx
        obtain ⟨i, -, rfl⟩ := hx
        exact Set.mem_toFinset.mpr (hall i)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin] at hle
      omega
    have ⟨j₀, hj₀⟩ : ∃ j : Fin n, Sum.inr j ∉ s := by
      by_contra hall
      push Not at hall
      let SR : Finset (Fin m ⊕ Fin n) := Finset.univ.image Sum.inr
      have hsub : SR ⊆ S := fun x hx ↦ by
        rw [Finset.mem_image] at hx
        obtain ⟨j, -, rfl⟩ := hx
        exact Set.mem_toFinset.mpr (hall j)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin] at hle
      omega
    have hreach : ∀ (x : ↑(sᶜ : Set (Fin m ⊕ Fin n))),
        ((completeBipartiteGraph (Fin m) (Fin n)).induce sᶜ).Reachable
          ⟨Sum.inl i₀, hi₀⟩ x := by
      rintro ⟨i | j, hx⟩
      · exact (induce_adj.mpr (Or.inl ⟨rfl, rfl⟩) :
            ((completeBipartiteGraph (Fin m) (Fin n)).induce sᶜ).Adj
              ⟨Sum.inl i₀, hi₀⟩ ⟨Sum.inr j₀, hj₀⟩).reachable.trans
          (induce_adj.mpr (Or.inr ⟨rfl, rfl⟩)).reachable
      · exact (induce_adj.mpr (Or.inl ⟨rfl, rfl⟩)).reachable
    exact fun x y ↦ (hreach x).symm.trans (hreach y)

private lemma range_inl_union_range_inr (α β : Type*) :
    (Set.range (Sum.inl : α → α ⊕ β)) ∪ (Set.range (Sum.inr : β → α ⊕ β)) = Set.univ := by
  ext x
  rcases x with a | b <;> simp

private lemma ncard_range_inl_fin (m n : ℕ) :
    (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).ncard = m := by
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

private lemma ncard_range_inr_fin (m n : ℕ) :
    (Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)).ncard = n := by
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

private lemma not_isWagnerPlanar_completeBipartiteGraph_of_three_le {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (completeBipartiteGraph (Fin m) (Fin n)).IsWagnerPlanar := by
  intro hpl
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin m) (Fin n)) := by
    let f : Fin 3 ⊕ Fin 3 → Fin m ⊕ Fin n :=
      Sum.map (Fin.castLE hm) (Fin.castLE hn)
    refine IsMinor.of_injective_of_adj (f := f)
      ((Fin.castLE_injective hm).sumMap (Fin.castLE_injective hn)) ?_
    rintro (i | i) (j | j) hadj
    · simp at hadj
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · simp at hadj
  exact hpl.not_isMinor_completeBipartiteGraph_fin3 hminor

/-- Sharpness witness (`K_{4,5}`): `completeBipartiteGraph (Fin 4) (Fin 5)` is
`4`-vertex-connected. -/
theorem isVertexConnected_four_completeBipartiteGraph_fin4_fin5 :
    (completeBipartiteGraph (Fin 4) (Fin 5)).IsVertexConnected 4 :=
  isVertexConnected_completeBipartiteGraph (by decide) (by decide) (by decide)

/-- Sharpness witness (`K_{4,5}`): `completeBipartiteGraph (Fin 4) (Fin 5)` is not
Wagner-planar. -/
theorem not_isWagnerPlanar_completeBipartiteGraph_fin4_fin5 :
    ¬ (completeBipartiteGraph (Fin 4) (Fin 5)).IsWagnerPlanar :=
  not_isWagnerPlanar_completeBipartiteGraph_of_three_le (by decide) (by decide)

/-- Sharpness witness (`K_{4,5}`): `completeBipartiteGraph (Fin 4) (Fin 5)` is not Hamiltonian,
showing that planarity cannot be omitted from Tutte's `4`-connected Hamiltonian theorem. -/
theorem not_isHamiltonian_completeBipartiteGraph_fin4_fin5 :
    ¬ (completeBipartiteGraph (Fin 4) (Fin 5)).IsHamiltonian := by
  refine (IsBipartiteWith.completeBipartiteGraph (Fin 4) (Fin 5)).not_isHamiltonian_of_ncard_ne
    (range_inl_union_range_inr (Fin 4) (Fin 5)) (by simp) ?_
  rw [ncard_range_inl_fin, ncard_range_inr_fin]
  decide

/-- Sharpness witness (`K_{4,6}`): `completeBipartiteGraph (Fin 4) (Fin 6)` is
`4`-vertex-connected. -/
theorem isVertexConnected_four_completeBipartiteGraph_fin4_fin6 :
    (completeBipartiteGraph (Fin 4) (Fin 6)).IsVertexConnected 4 :=
  isVertexConnected_completeBipartiteGraph (by decide) (by decide) (by decide)

/-- Sharpness witness (`K_{4,6}`): `completeBipartiteGraph (Fin 4) (Fin 6)` is not
Wagner-planar. -/
theorem not_isWagnerPlanar_completeBipartiteGraph_fin4_fin6 :
    ¬ (completeBipartiteGraph (Fin 4) (Fin 6)).IsWagnerPlanar :=
  not_isWagnerPlanar_completeBipartiteGraph_of_three_le (by decide) (by decide)

/-- Sharpness witness (`K_{4,6}`): `completeBipartiteGraph (Fin 4) (Fin 6)` is not Hamiltonian. -/
theorem not_isHamiltonian_completeBipartiteGraph_fin4_fin6 :
    ¬ (completeBipartiteGraph (Fin 4) (Fin 6)).IsHamiltonian := by
  refine (IsBipartiteWith.completeBipartiteGraph (Fin 4) (Fin 6)).not_isHamiltonian_of_ncard_ne
    (range_inl_union_range_inr (Fin 4) (Fin 6)) (by simp) ?_
  rw [ncard_range_inl_fin, ncard_range_inr_fin]
  decide

/-- Sharpness witness (`K_{4,6}`): `completeBipartiteGraph (Fin 4) (Fin 6)` admits no Hamiltonian
walk between any pair of vertices, showing that `4`-vertex-connectivity without planarity does not
even guarantee a Hamiltonian path. -/
theorem not_isHamiltonian_walk_completeBipartiteGraph_fin4_fin6
    (u v : Fin 4 ⊕ Fin 6) (p : (completeBipartiteGraph (Fin 4) (Fin 6)).Walk u v) :
    ¬ p.IsHamiltonian := by
  refine (IsBipartiteWith.completeBipartiteGraph (Fin 4)
    (Fin 6)).not_isHamiltonian_walk_of_add_two_le_ncard
      (range_inl_union_range_inr (Fin 4) (Fin 6)) ?_ p
  rw [ncard_range_inl_fin, ncard_range_inr_fin]

private def k24Vertex : Fin 2 ⊕ Fin 4 → ℂ
  | Sum.inl 0 => -Complex.I
  | Sum.inl 1 => Complex.I
  | Sum.inr j => (j.val : ℂ)

private lemma injective_k24Vertex : Function.Injective k24Vertex := by
  rintro (a | j) (b | k) h
  · fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | (exfalso; have := congrArg Complex.im h; simp [k24Vertex] at this; linarith)
  · exfalso; have := congrArg Complex.im h; fin_cases a <;> simp [k24Vertex] at this
  · exfalso; have := congrArg Complex.im h; fin_cases b <;> simp [k24Vertex] at this
  · congr 1
    have hre := congrArg Complex.re h
    simp only [k24Vertex, Complex.natCast_re] at hre
    exact Fin.ext (Nat.cast_injective (R := ℝ) hre)

private lemma k24_segment_re_im (a : Fin 2) (j : Fin 4) (t : unitInterval) :
    (_root_.Path.segment (k24Vertex (Sum.inl a)) (k24Vertex (Sum.inr j)) t).re =
        (t : ℝ) * (j.val : ℝ) ∧
      (_root_.Path.segment (k24Vertex (Sum.inl a)) (k24Vertex (Sum.inr j)) t).im =
        if a.val = 0 then (t : ℝ) - 1 else 1 - (t : ℝ) := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  fin_cases a <;> simp [k24Vertex]

private lemma k24_orient_segment {x y : Fin 2 ⊕ Fin 4} {z : ℂ}
    (hxy : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj x y)
    (hz : z ∈ _root_.Path.segment (k24Vertex x) (k24Vertex y) '' Set.Ioo 0 1) :
    ∃ (a : Fin 2) (j : Fin 4), s(x, y) = s(Sum.inl a, Sum.inr j) ∧
      ∃ t ∈ Set.Ioo (0 : unitInterval) 1,
        _root_.Path.segment (k24Vertex (Sum.inl a)) (k24Vertex (Sum.inr j)) t = z := by
  rcases x with a | j <;> rcases y with b | k
  · simp at hxy
  · exact ⟨a, k, rfl, hz⟩
  · rcases hz with ⟨t, ht, rfl⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    refine ⟨b, j, Sym2.eq_swap, unitInterval.symm t,
      ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith, by change 1 - (t : ℝ) < (1 : ℝ); linarith⟩, ?_⟩
    rw [← _root_.Path.segment_symm]
    change _root_.Path.segment (k24Vertex (Sum.inr j)) (k24Vertex (Sum.inl b))
        (unitInterval.symm (unitInterval.symm t)) = _
    rw [unitInterval.symm_symm]
  · simp at hxy

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` is straight-line
planar. -/
theorem isStraightLinePlanar_completeBipartiteGraph_fin2_fin4 :
    (completeBipartiteGraph (Fin 2) (Fin 4)).IsStraightLinePlanar := by
  refine ⟨k24Vertex, isPlanarDrawing_iff.mpr ⟨injective_k24Vertex,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (injective_k24Vertex.ne h.ne),
    ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w hw
    obtain ⟨a, j, _, t, ht, htw⟩ := k24_orient_segment huv hw
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    have him := (k24_segment_re_im a j t).2
    rw [htw] at him
    rcases w with b | k
    · fin_cases a <;> fin_cases b <;> simp [k24Vertex] at him <;> linarith
    · fin_cases a <;> simp [k24Vertex] at him <;> linarith
  · intro u v u' v' huv huv' hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨a, j, he1, s, hs, hzs⟩ := k24_orient_segment huv hz₁
    obtain ⟨b, k, he2, t, ht, hzt⟩ := k24_orient_segment huv' hz₂
    have heq := hzs.trans hzt.symm
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rw [(k24_segment_re_im a j s).1, (k24_segment_re_im b k t).1] at hre
    rw [(k24_segment_re_im a j s).2, (k24_segment_re_im b k t).2] at him
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    have hab : a = b ∧ j = k := by
      fin_cases a <;> fin_cases b
      all_goals
        simp only [one_ne_zero, ↓reduceIte] at him
        first
          | (exfalso; linarith)
          | (have hst : (s : ℝ) = (t : ℝ) := by linarith
             rw [hst] at hre
             exact ⟨rfl, Fin.ext (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ ht0.ne' hre))⟩)
    obtain ⟨rfl, rfl⟩ := hab
    exact hne (he1.trans he2.symm)

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` is topologically
planar. -/
theorem isTopologicallyPlanar_completeBipartiteGraph_fin2_fin4 :
    (completeBipartiteGraph (Fin 2) (Fin 4)).IsTopologicallyPlanar :=
  isStraightLinePlanar_completeBipartiteGraph_fin2_fin4.isTopologicallyPlanar

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` is
Kuratowski-planar. -/
theorem isKuratowskiPlanar_completeBipartiteGraph_fin2_fin4 :
    (completeBipartiteGraph (Fin 2) (Fin 4)).IsKuratowskiPlanar :=
  isTopologicallyPlanar_completeBipartiteGraph_fin2_fin4.isKuratowskiPlanar

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` is Wagner-planar. -/
theorem isWagnerPlanar_completeBipartiteGraph_fin2_fin4 :
    (completeBipartiteGraph (Fin 2) (Fin 4)).IsWagnerPlanar :=
  isKuratowskiPlanar_completeBipartiteGraph_fin2_fin4.isWagnerPlanar

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` is
`2`-vertex-connected. -/
theorem isVertexConnected_two_completeBipartiteGraph_fin2_fin4 :
    (completeBipartiteGraph (Fin 2) (Fin 4)).IsVertexConnected 2 :=
  isVertexConnected_completeBipartiteGraph (by decide) (by decide) (by decide)

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` is not
`3`-vertex-connected (deleting the `2`-element left part leaves `4` isolated vertices). -/
theorem not_isVertexConnected_three_completeBipartiteGraph_fin2_fin4 :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).IsVertexConnected 3 := by
  intro h3
  let S : Finset (Fin 2 ⊕ Fin 4) := {Sum.inl 0, Sum.inl 1}
  have hs : (S : Set (Fin 2 ⊕ Fin 4)).encard < (3 : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_pair (by decide)]
    norm_num
  have hconn := (isVertexConnected_iff.mp h3).2 hs
    ⟨Sum.inr 0, by simp [S]⟩ ⟨Sum.inr 1, by simp [S]⟩
  have hbot : (completeBipartiteGraph (Fin 2) (Fin 4)).induce (S : Set (Fin 2 ⊕ Fin 4))ᶜ = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    rcases u with i | _ <;> rcases v with j | _
    · fin_cases i <;> simp [S] at hu
    · fin_cases i <;> simp [S] at hu
    · fin_cases j <;> simp [S] at hv
    · simp
  rw [hbot, reachable_bot] at hconn
  simp at hconn

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` is not Hamiltonian,
showing that `4`-vertex-connectivity cannot be relaxed to `2`-vertex-connectivity in Tutte's
planar Hamiltonian theorem. -/
theorem not_isHamiltonian_completeBipartiteGraph_fin2_fin4 :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).IsHamiltonian := by
  refine (IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 4)).not_isHamiltonian_of_ncard_ne
    (range_inl_union_range_inr (Fin 2) (Fin 4)) (by simp) ?_
  rw [ncard_range_inl_fin, ncard_range_inr_fin]
  decide

/-- Sharpness witness (`K_{2,4}`): `completeBipartiteGraph (Fin 2) (Fin 4)` admits no Hamiltonian
walk between any pair of vertices. -/
theorem not_isHamiltonian_walk_completeBipartiteGraph_fin2_fin4
    (u v : Fin 2 ⊕ Fin 4) (p : (completeBipartiteGraph (Fin 2) (Fin 4)).Walk u v) :
    ¬ p.IsHamiltonian := by
  refine (IsBipartiteWith.completeBipartiteGraph (Fin 2)
    (Fin 4)).not_isHamiltonian_walk_of_add_two_le_ncard
      (range_inl_union_range_inr (Fin 2) (Fin 4)) ?_ p
  rw [ncard_range_inl_fin, ncard_range_inr_fin]

end SharpnessWitnesses

end SimpleGraph
