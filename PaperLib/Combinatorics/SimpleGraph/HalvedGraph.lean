module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Tactic.FinCases

/-!
# Halved Graphs and Halved Hypercubes

This module develops general halved graphs (distance-$2$ induced subgraphs on a vertex subset or
bipartition class) and halved hypercubes $\frac{1}{2} Q_\iota$ and $\frac{1}{2} Q_n$ on top of
`PaperLib.Combinatorics.SimpleGraph.HammingGraph`:

1. **General halved graphs (`halvedGraph`)**: `SimpleGraph.halvedGraph G S` on `S : Set V` with
   adjacency `G.edist u.1 v.1 = 2`, walk length lower bound `G.edist u.1 v.1 ≤ 2 * p.length`,
   evenness of walk lengths and distances within a color class of a $2$-coloring
   `c : G.Coloring (Fin 2)`, connectedness `connected_halvedGraph_bipartite`, and exact
   shortest-path distance formula `(G.halvedGraph {v | c v = b}).dist u v = G.dist u.1 v.1 / 2`.
2. **Halved hypercubes (`halvedCubeGraph`, `halvedCube`)**: `SimpleGraph.halvedCubeGraph ι` on
   even-weight Boolean strings `{u : ι → Bool // Even (hammingDist u (fun _ ↦ false))}`,
   specialization `SimpleGraph.halvedCube n`, canonical isomorphism
   `halvedCubeGraphIsoHalvedGraph` identifying `halvedCubeGraph ι` with the even-weight halved
   graph of `indexedHypercubeGraph ι`, evenness of pairwise Hamming distances
   `even_hammingDist_halvedCubeGraph`, connectedness `connected_halvedCubeGraph`, and exact
   shortest-path distance `dist_halvedCubeGraph` (`hammingDist u.1 v.1 / 2`).
3. **Concrete `[Nontrivial]` witnesses**: isomorphism `halvedCubeThreeIsoTop`
   ($\frac{1}{2} Q_3 \simeq_g K_4$), isomorphism `halvedCubeTwoIsoTop`
   ($\frac{1}{2} Q_2 \simeq_g K_2$), and a non-adjacency / distance-$2$ witness in `halvedCube 4`
   certifying `halvedCube 4 ≠ ⊤`.

## Main declarations

- **General halved graph**: `SimpleGraph.halvedGraph`, `SimpleGraph.halvedGraph_def`,
  `SimpleGraph.halvedGraph_adj`, `SimpleGraph.halvedGraph_adj_iff_dist`,
  `SimpleGraph.edist_le_two_mul_length_halvedGraph`,
  `SimpleGraph.even_length_walk_of_coloring_eq`, `SimpleGraph.even_dist_of_coloring_eq`,
  `SimpleGraph.connected_halvedGraph_bipartite`, `SimpleGraph.edist_halvedGraph_bipartite`,
  `SimpleGraph.dist_halvedGraph_bipartite`.
- **Halved hypercube**: `SimpleGraph.halvedCubeGraph`, `SimpleGraph.halvedCubeGraph_def`,
  `SimpleGraph.halvedCubeGraph_adj`, `SimpleGraph.halvedCube`, `SimpleGraph.halvedCube_def`,
  `SimpleGraph.halvedCube_adj`, `SimpleGraph.halvedCubeGraphIsoHalvedGraph`,
  `SimpleGraph.even_hammingDist_halvedCubeGraph`, `SimpleGraph.connected_halvedCubeGraph`,
  `SimpleGraph.connected_halvedCube`, `SimpleGraph.edist_halvedCubeGraph`,
  `SimpleGraph.dist_halvedCubeGraph`, `SimpleGraph.dist_halvedCube`.
- **Witnesses**: `SimpleGraph.halvedCubeTwoIsoTop`, `SimpleGraph.halvedCubeThreeIsoTop`,
  `SimpleGraph.not_adj_halvedCube_four_witness`, `SimpleGraph.halvedCube_four_ne_top`.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. General Halved Graph on a Vertex Subset and Bipartite Metric -/

section GeneralHalvedGraph

variable {V : Type*}

/-- The **halved graph** (distance-`2` induced subgraph) of `G : SimpleGraph V` on a vertex subset
`S : Set V`: two vertices of `S` are adjacent iff their extended shortest-path distance in `G` is
`2`. -/
def halvedGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph S where
  Adj u v := G.edist u.val v.val = 2
  symm.symm _ _ h := by rwa [edist_comm]
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `SimpleGraph.halvedGraph` adjacency. -/
theorem halvedGraph_def (G : SimpleGraph V) (S : Set V) :
    (G.halvedGraph S).Adj = fun u v ↦ G.edist u.val v.val = 2 := rfl

@[simp, grind =] theorem halvedGraph_adj (G : SimpleGraph V) (S : Set V) (u v : S) :
    (G.halvedGraph S).Adj u v ↔ G.edist u.val v.val = 2 := Iff.rfl

/-- In a connected graph `G`, adjacency in `G.halvedGraph S` is equivalent to
`G.dist u.1 v.1 = 2`. -/
theorem halvedGraph_adj_iff_dist {G : SimpleGraph V} (hG : G.Connected) (S : Set V) (u v : S) :
    (G.halvedGraph S).Adj u v ↔ G.dist u.val v.val = 2 := by
  rw [halvedGraph_adj, ← (hG u.val v.val).coe_dist_eq_edist]
  exact_mod_cast Iff.rfl

/-- Every walk in `G.halvedGraph S` from `u` to `v` satisfies `G.edist u.1 v.1 ≤ 2 * p.length`. -/
theorem edist_le_two_mul_length_halvedGraph {G : SimpleGraph V} {S : Set V} {u v : S}
    (p : (G.halvedGraph S).Walk u v) : G.edist u.val v.val ≤ (2 * p.length : ℕ) := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hxy' : G.edist x.val y.val = 2 := hxy
    calc G.edist x.val z.val ≤ G.edist x.val y.val + G.edist y.val z.val :=
        SimpleGraph.edist_triangle
      _ ≤ 2 + ((2 * q.length : ℕ) : ENat) := add_le_add hxy'.le ih
      _ = ((2 * (Walk.cons hxy q).length : ℕ) : ENat) := by
        simp only [Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_ofNat]
        rw [add_comm]

private lemma coloring_fin_two_parity {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (c u = c v ∧ Even p.length) ∨ (c u ≠ c v ∧ Odd p.length)
  | _, _, .nil => Or.inl ⟨rfl, ⟨0, rfl⟩⟩
  | u, v, .cons (v := y) hxy q => by
    have hne : c u ≠ c y := c.valid hxy
    rcases coloring_fin_two_parity c q with ⟨heq, hev⟩ | ⟨hne', hodd⟩
    · right
      refine ⟨by rwa [← heq], ?_⟩
      simpa [Walk.length_cons] using hev.add_one
    · left
      have hcu : c u = c v := by
        generalize ha : c u = a at hne
        generalize hb : c y = b at hne hne'
        generalize hd : c v = d at hne'
        fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
      refine ⟨hcu, ?_⟩
      simpa [Walk.length_cons] using hodd.add_one

/-- In any $2$-colored graph, every walk between vertices of the same color has even length. -/
theorem even_length_walk_of_coloring_eq {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (huv : c u = c v) (p : G.Walk u v) : Even p.length := by
  rcases coloring_fin_two_parity c p with ⟨_, hev⟩ | ⟨hne, _⟩
  · exact hev
  · exact (hne huv).elim

/-- In a connected $2$-colored graph, any two vertices of the same color lie at even distance. -/
theorem even_dist_of_coloring_eq {G : SimpleGraph V} (hG : G.Connected)
    (c : G.Coloring (Fin 2)) {u v : V} (huv : c u = c v) : Even (G.dist u v) := by
  obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
  exact hp ▸ even_length_walk_of_coloring_eq c huv p

private lemma exists_walk_halvedGraph_of_geodesic {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    (b : Fin 2) :
    ∀ (d : ℕ) {u v : V} (hu : c u = b) (hv : c v = b) (p : G.Walk u v),
      p.length = 2 * d → G.edist u v = (p.length : ENat) →
      ∃ q : (G.halvedGraph {x : V | c x = b}).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length = d
  | 0, _, _, _, _, p, hlen, _ => by
    cases p with
    | nil => exact ⟨.nil, rfl⟩
    | cons _ _ => simp at hlen
  | d + 1, u, v, hu, hv, p, hlen, hgeo => by
    cases p with
    | nil => simp at hlen
    | @cons _ w _ huw p1 =>
      cases p1 with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
      | @cons _ x _ hwx p2 =>
        have hcw : c w ≠ b := by rw [← hu]; exact (c.valid huw).symm
        have hcx : c x = b := by
          have hwx' : c w ≠ c x := c.valid hwx
          generalize ha : c w = a at hcw hwx'
          generalize hd : c x = e at hwx'
          fin_cases a <;> fin_cases b <;> fin_cases e <;> simp_all
        have hlen2 : p2.length = 2 * d := by simp only [Walk.length_cons] at hlen; omega
        have hux_le : G.edist u x ≤ 2 := by
          have h2 : (Walk.cons huw (Walk.cons hwx Walk.nil)).length = 2 := rfl
          exact (edist_le (Walk.cons huw (Walk.cons hwx Walk.nil))).trans_eq (by simp [h2])
        have hxv_le : G.edist x v ≤ (p2.length : ENat) := edist_le p2
        have htri : G.edist u v ≤ G.edist u x + G.edist x v := SimpleGraph.edist_triangle
        have hp_len :
            ((Walk.cons huw (Walk.cons hwx p2)).length : ENat) = 2 + (p2.length : ENat) := by
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring
        have hux_eq : G.edist u x = 2 := by
          refine le_antisymm hux_le ?_
          by_contra hlt
          push Not at hlt
          have hlt' : G.edist u x + G.edist x v < 2 + (p2.length : ENat) :=
            ENat.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hxv_le)
              hlt hxv_le
          rw [← hp_len, ← hgeo] at hlt'
          exact not_le_of_gt hlt' htri
        have hxv_eq : G.edist x v = (p2.length : ENat) := by
          refine le_antisymm hxv_le ?_
          by_contra hlt
          push Not at hlt
          have hlt' : G.edist u x + G.edist x v < 2 + (p2.length : ENat) :=
            ENat.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) hux_le) hux_le hlt
          rw [← hp_len, ← hgeo] at hlt'
          exact not_le_of_gt hlt' htri
        obtain ⟨q', hq'⟩ := exists_walk_halvedGraph_of_geodesic c b d hcx hv p2 hlen2 hxv_eq
        have hadj : (G.halvedGraph {y : V | c y = b}).Adj ⟨u, hu⟩ ⟨x, hcx⟩ := hux_eq
        exact ⟨.cons hadj q', by simp [hq']⟩

/-- The halved graph on any nonempty color class of a connected $2$-colored graph is connected. -/
theorem connected_halvedGraph_bipartite {G : SimpleGraph V} (hG : G.Connected)
    (c : G.Coloring (Fin 2)) (b : Fin 2) (hnon : ∃ v : V, c v = b) :
    (G.halvedGraph {v : V | c v = b}).Connected := by
  refine @Connected.mk _ _ (fun u v ↦ ?_) (let ⟨v₀, hv₀⟩ := hnon; ⟨⟨v₀, hv₀⟩⟩)
  obtain ⟨p, hp⟩ := (hG u.val v.val).exists_walk_length_eq_dist
  obtain ⟨d, hd⟩ := even_dist_of_coloring_eq hG c (u.property.trans v.property.symm)
  have hgeo : G.edist u.val v.val = (p.length : ENat) := by
    rw [hp, (hG u.val v.val).coe_dist_eq_edist]
  obtain ⟨q, -⟩ := exists_walk_halvedGraph_of_geodesic c b d u.property v.property p (by omega) hgeo
  exact ⟨q⟩

/-- Extended shortest-path distance in the halved graph on a color class of a connected
$2$-colored graph: `(G.halvedGraph {v | c v = b}).edist u v = (G.dist u.1 v.1 / 2 : ℕ)`. -/
theorem edist_halvedGraph_bipartite {G : SimpleGraph V} (hG : G.Connected)
    (c : G.Coloring (Fin 2)) (b : Fin 2) (u v : {v : V | c v = b}) :
    (G.halvedGraph {v : V | c v = b}).edist u v = ((G.dist u.val v.val / 2 : ℕ) : ENat) := by
  obtain ⟨p, hp⟩ := (hG u.val v.val).exists_walk_length_eq_dist
  obtain ⟨d, hd⟩ := even_dist_of_coloring_eq hG c (u.property.trans v.property.symm)
  have hhalf : G.dist u.val v.val / 2 = d := by omega
  rw [hhalf]
  refine le_antisymm ?_ (le_iInf fun q ↦ ?_)
  · have hgeo : G.edist u.val v.val = (p.length : ENat) := by
      rw [hp, (hG u.val v.val).coe_dist_eq_edist]
    obtain ⟨q, hq⟩ :=
        exists_walk_halvedGraph_of_geodesic c b d u.property v.property p (by omega) hgeo
    exact (edist_le q).trans_eq (by simp [hq])
  · have hle := edist_le_two_mul_length_halvedGraph q
    rw [← (hG u.val v.val).coe_dist_eq_edist] at hle
    have hle' : G.dist u.val v.val ≤ 2 * q.length := by exact_mod_cast hle
    exact Nat.cast_le.mpr (by omega)

/-- Exact shortest-path distance in the halved graph on a color class of a connected $2$-colored
graph: `(G.halvedGraph {v | c v = b}).dist u v = G.dist u.1 v.1 / 2`. -/
theorem dist_halvedGraph_bipartite {G : SimpleGraph V} (hG : G.Connected)
    (c : G.Coloring (Fin 2)) (b : Fin 2) (u v : {v : V | c v = b}) :
    (G.halvedGraph {v : V | c v = b}).dist u v = G.dist u.val v.val / 2 := by
  rw [SimpleGraph.dist, edist_halvedGraph_bipartite hG c b u v, ENat.toNat_natCast]

end GeneralHalvedGraph

/-! ### 2. Halved Hypercubes -/

section HalvedCube

private lemma hammingDist_add_two_mul_inter {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingDist u v + 2 * (Finset.univ.filter fun i ↦ u i = true ∧ v i = true).card =
      hammingDist u (fun _ ↦ false) + hammingDist v (fun _ ↦ false) := by
  classical
  let A := Finset.univ.filter fun i : ι ↦ u i = true
  let B := Finset.univ.filter fun i : ι ↦ v i = true
  have hA : A.card = hammingDist u (fun _ ↦ false) := by
    rw [hammingDist]; congr 1; ext i; simp [A]
  have hB : B.card = hammingDist v (fun _ ↦ false) := by
    rw [hammingDist]; congr 1; ext i; simp [B]
  have hAB : A ∩ B = Finset.univ.filter fun i : ι ↦ u i = true ∧ v i = true := by
    ext i; simp [A, B]
  have hdiff : Finset.univ.filter (fun i : ι ↦ u i ≠ v i) = (A \ B) ∪ (B \ A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      A, B]
    cases u i <;> cases v i <;> simp
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  rw [hammingDist, hdiff, Finset.card_union_of_disjoint hdisj, ← hAB, ← hA, ← hB]
  omega

/-- The **halved hypercube** $\frac{1}{2} Q_\iota$ on even-weight Boolean strings
`{u : ι → Bool // Even (hammingDist u (fun _ ↦ false))}`, where two vertices are adjacent iff
their Hamming distance is `2`. -/
def halvedCubeGraph (ι : Type*) [Fintype ι] :
    SimpleGraph {u : ι → Bool // Even (hammingDist u (fun _ ↦ false))} where
  Adj u v := hammingDist u.val v.val = 2
  symm.symm _ _ h := by rwa [hammingDist_comm]
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `SimpleGraph.halvedCubeGraph` adjacency. -/
theorem halvedCubeGraph_def (ι : Type*) [Fintype ι] :
    (halvedCubeGraph ι).Adj = fun u v ↦ hammingDist u.val v.val = 2 := rfl

@[simp, grind =] theorem halvedCubeGraph_adj {ι : Type*} [Fintype ι]
    (u v : {u : ι → Bool // Even (hammingDist u (fun _ ↦ false))}) :
    (halvedCubeGraph ι).Adj u v ↔ hammingDist u.val v.val = 2 := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.halvedCubeGraph`. -/
instance instDecidableRelHalvedCubeGraphAdj (ι : Type*) [Fintype ι] :
    DecidableRel (halvedCubeGraph ι).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (hammingDist u.val v.val = 2))

/-- The $n$-dimensional halved cube
$\frac{1}{2} Q_n = \mathrm{halvedCubeGraph}(\mathrm{Fin}\ n)$. -/
def halvedCube (n : ℕ) :
    SimpleGraph {u : Fin n → Bool // Even (hammingDist u (fun _ ↦ false))} :=
  halvedCubeGraph (Fin n)

/-- Definitional unfolding of `SimpleGraph.halvedCube`. -/
theorem halvedCube_def (n : ℕ) : halvedCube n = halvedCubeGraph (Fin n) := rfl

@[simp, grind =] theorem halvedCube_adj (n : ℕ)
    (u v : {u : Fin n → Bool // Even (hammingDist u (fun _ ↦ false))}) :
    (halvedCube n).Adj u v ↔ hammingDist u.val v.val = 2 := Iff.rfl

/-- Canonical isomorphism identifying `halvedCubeGraph ι` with the general halved graph of
`indexedHypercubeGraph ι` on its even-weight bipartition class. -/
def halvedCubeGraphIsoHalvedGraph (ι : Type*) [Fintype ι] :
    halvedCubeGraph ι ≃g
      (indexedHypercubeGraph ι).halvedGraph {u : ι → Bool | Even (hammingDist u (fun _ ↦ false))}
    where
  toEquiv := Equiv.refl _
  map_rel_iff' {u v} := by
    rw [halvedGraph_adj, indexedHypercubeGraph_eq_hammingGraph, edist_hammingGraph,
      halvedCubeGraph_adj]
    exact_mod_cast Iff.rfl

@[simp] theorem halvedCubeGraphIsoHalvedGraph_apply (ι : Type*) [Fintype ι]
    (u : {u : ι → Bool // Even (hammingDist u (fun _ ↦ false))}) :
    halvedCubeGraphIsoHalvedGraph ι u = u := rfl

/-- Any two vertices of `halvedCubeGraph ι` lie at even Hamming distance. -/
theorem even_hammingDist_halvedCubeGraph {ι : Type*} [Fintype ι]
    (u v : {u : ι → Bool // Even (hammingDist u (fun _ ↦ false))}) :
    Even (hammingDist u.val v.val) := by
  have h := hammingDist_add_two_mul_inter u.val v.val
  obtain ⟨a, ha⟩ := u.property
  obtain ⟨b, hb⟩ := v.property
  refine ⟨a + b - (Finset.univ.filter fun i ↦ u.val i = true ∧ v.val i = true).card, ?_⟩
  omega

private def indexedHypercubeParityColoring (ι : Type*) [Fintype ι] :
    (indexedHypercubeGraph ι).Coloring (Fin 2) :=
  Coloring.mk (fun u ↦ ⟨hammingDist u (fun _ ↦ false) % 2, Nat.mod_lt _ (by decide)⟩)
    fun {u v} hadj hcol ↦ by
      have h1 : hammingDist u v = 1 :=
        (hammingGraph_adj_iff_hammingDist_eq_one (ι := ι) (α := Bool)).mp hadj
      have hsum := hammingDist_add_two_mul_inter u v
      have hmod := Fin.mk.inj hcol
      omega

private lemma mem_even_weight_iff_coloring_zero {ι : Type*} [Fintype ι] (u : ι → Bool) :
    Even (hammingDist u (fun _ ↦ false)) ↔ indexedHypercubeParityColoring ι u = 0 := by
  change Even (hammingDist u (fun _ ↦ false)) ↔
    (⟨hammingDist u (fun _ ↦ false) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0
  simp [Fin.ext_iff, Nat.even_iff]

/-- The halved hypercube `halvedCubeGraph ι` is connected for every finite index type `ι`. -/
theorem connected_halvedCubeGraph (ι : Type*) [Fintype ι] : (halvedCubeGraph ι).Connected := by
  have hset : {u : ι → Bool | Even (hammingDist u (fun _ ↦ false))} =
      {u : ι → Bool | indexedHypercubeParityColoring ι u = 0} :=
    Set.ext fun u ↦ mem_even_weight_iff_coloring_zero u
  have hconnH : (indexedHypercubeGraph ι).Connected := connected_hammingGraph
  have hconnB :
      ((indexedHypercubeGraph ι).halvedGraph
        {u : ι → Bool | indexedHypercubeParityColoring ι u = 0}).Connected :=
    connected_halvedGraph_bipartite hconnH (indexedHypercubeParityColoring ι) 0
      ⟨fun _ ↦ false, by rw [← mem_even_weight_iff_coloring_zero]; simp⟩
  have hconnS :
      ((indexedHypercubeGraph ι).halvedGraph
        {u : ι → Bool | Even (hammingDist u (fun _ ↦ false))}).Connected := by
    rw [hset]; exact hconnB
  exact (halvedCubeGraphIsoHalvedGraph ι).connected_iff.mpr hconnS

/-- The $n$-dimensional halved cube `halvedCube n` is connected. -/
theorem connected_halvedCube (n : ℕ) : (halvedCube n).Connected :=
  connected_halvedCubeGraph (Fin n)

/-- Extended shortest-path distance in `halvedCubeGraph ι`:
`(halvedCubeGraph ι).edist u v = (hammingDist u.1 v.1 / 2 : ℕ)`. -/
@[simp] theorem edist_halvedCubeGraph {ι : Type*} [Fintype ι]
    (u v : {u : ι → Bool // Even (hammingDist u (fun _ ↦ false))}) :
    (halvedCubeGraph ι).edist u v = ((hammingDist u.val v.val / 2 : ℕ) : ENat) := by
  let e : halvedCubeGraph ι ≃g
      (indexedHypercubeGraph ι).halvedGraph
        {u : ι → Bool | indexedHypercubeParityColoring ι u = 0} :=
    { toEquiv :=
        { toFun := fun w ↦ ⟨w.val, (mem_even_weight_iff_coloring_zero w.val).mp w.property⟩
          invFun := fun w ↦ ⟨w.val, (mem_even_weight_iff_coloring_zero w.val).mpr w.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {a b} ↦ by
        rw [halvedGraph_adj, halvedCubeGraph_adj]
        have hed : (indexedHypercubeGraph ι).edist a.val b.val = (hammingDist a.val b.val : ENat) :=
          edist_hammingGraph a.val b.val
        change (indexedHypercubeGraph ι).edist a.val b.val = 2 ↔ hammingDist a.val b.val = 2
        rw [hed]
        exact_mod_cast Iff.rfl }
  have hconnH : (indexedHypercubeGraph ι).Connected := connected_hammingGraph
  have hdist : (indexedHypercubeGraph ι).dist u.val v.val = hammingDist u.val v.val :=
    dist_hammingGraph u.val v.val
  rw [← e.edist_eq,
    edist_halvedGraph_bipartite hconnH (indexedHypercubeParityColoring ι) 0 (e u) (e v)]
  change (((indexedHypercubeGraph ι).dist u.val v.val / 2 : ℕ) : ENat) = _
  rw [hdist]

/-- Shortest-path distance in `halvedCubeGraph ι`:
`(halvedCubeGraph ι).dist u v = hammingDist u.1 v.1 / 2`. -/
@[simp] theorem dist_halvedCubeGraph {ι : Type*} [Fintype ι]
    (u v : {u : ι → Bool // Even (hammingDist u (fun _ ↦ false))}) :
    (halvedCubeGraph ι).dist u v = hammingDist u.val v.val / 2 := by
  simp [SimpleGraph.dist]

/-- Shortest-path distance in `halvedCube n`:
`(halvedCube n).dist u v = hammingDist u.1 v.1 / 2`. -/
@[simp] theorem dist_halvedCube (n : ℕ)
    (u v : {u : Fin n → Bool // Even (hammingDist u (fun _ ↦ false))}) :
    (halvedCube n).dist u v = hammingDist u.val v.val / 2 :=
  dist_halvedCubeGraph u v

end HalvedCube

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- At `n = 2`, the halved $2$-cube `halvedCube 2` is isomorphic to $K_2$. -/
def halvedCubeTwoIsoTop : halvedCube 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun u := if u.val 0 then 1 else 0
  invFun p := ⟨fun _ ↦ decide (p = 1), by fin_cases p <;> decide⟩
  left_inv u := by
    apply Subtype.ext
    have hu : u.val = ![u.val 0, u.val 1] := funext fun i ↦ by fin_cases i <;> rfl
    have hev := u.property; rw [hu] at hev
    have h01 : (u.val 0 = false ∧ u.val 1 = false) ∨ (u.val 0 = true ∧ u.val 1 = true) := by
      revert hev; cases u.val 0 <;> cases u.val 1 <;> decide
    funext i
    fin_cases i <;> rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
  right_inv p := by fin_cases p <;> rfl
  map_rel_iff' {u v} := by
    change (if u.val 0 then (1 : Fin 2) else 0) ≠ (if v.val 0 then 1 else 0) ↔
        hammingDist u.val v.val = 2
    have hu : u.val = ![u.val 0, u.val 1] := funext fun i ↦ by fin_cases i <;> rfl
    have hv : v.val = ![v.val 0, v.val 1] := funext fun i ↦ by fin_cases i <;> rfl
    have heu := u.property; have hev := v.property; rw [hu] at heu; rw [hv] at hev
    have h01 : (u.val 0 = false ∧ u.val 1 = false) ∨ (u.val 0 = true ∧ u.val 1 = true) := by
      revert heu; cases u.val 0 <;> cases u.val 1 <;> decide
    have g01 : (v.val 0 = false ∧ v.val 1 = false) ∨ (v.val 0 = true ∧ v.val 1 = true) := by
      revert hev; cases v.val 0 <;> cases v.val 1 <;> decide
    rw [hu, hv]
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases g01 with ⟨g0, g1⟩ | ⟨g0, g1⟩ <;>
      rw [h0, h1, g0, g1] <;> decide

/-- At `n = 3`, the halved $3$-cube `halvedCube 3` is isomorphic to the complete graph $K_4$. -/
def halvedCubeThreeIsoTop : halvedCube 3 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun u := ⟨(if u.val 0 then 2 else 0) + (if u.val 1 then 1 else 0), by split_ifs <;> omega⟩
  invFun p :=
    ⟨![decide (2 ≤ p.val), decide (p.val % 2 = 1),
        xor (decide (2 ≤ p.val)) (decide (p.val % 2 = 1))], by
      fin_cases p <;> decide⟩
  left_inv u := by
    apply Subtype.ext
    have hu : u.val = ![u.val 0, u.val 1, u.val 2] := funext fun i ↦ by fin_cases i <;> rfl
    have hev := u.property; rw [hu] at hev
    have h012 : (u.val 0 = false ∧ u.val 1 = false ∧ u.val 2 = false) ∨
        (u.val 0 = false ∧ u.val 1 = true ∧ u.val 2 = true) ∨
        (u.val 0 = true ∧ u.val 1 = false ∧ u.val 2 = true) ∨
        (u.val 0 = true ∧ u.val 1 = true ∧ u.val 2 = false) := by
      revert hev; cases u.val 0 <;> cases u.val 1 <;> cases u.val 2 <;> decide
    funext i
    fin_cases i <;>
      rcases h012 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [h0, h1, h2]
  right_inv p := by fin_cases p <;> rfl
  map_rel_iff' {u v} := by
    change (⟨(if u.val 0 then 2 else 0) + (if u.val 1 then 1 else 0), _⟩ : Fin 4) ≠
        ⟨(if v.val 0 then 2 else 0) + (if v.val 1 then 1 else 0), _⟩ ↔
      hammingDist u.val v.val = 2
    have hbij : (⟨(if u.val 0 then 2 else 0) + (if u.val 1 then 1 else 0),
        by split_ifs <;> omega⟩ : Fin 4) =
        ⟨(if v.val 0 then 2 else 0) + (if v.val 1 then 1 else 0), by split_ifs <;> omega⟩ ↔
            u = v := by
      constructor
      · intro h
        apply Subtype.ext
        have hu : u.val = ![u.val 0, u.val 1, u.val 2] := funext fun i ↦ by fin_cases i <;> rfl
        have hv : v.val = ![v.val 0, v.val 1, v.val 2] := funext fun i ↦ by fin_cases i <;> rfl
        have heu := u.property; have hev := v.property; rw [hu] at heu; rw [hv] at hev
        have h012 : (u.val 0 = false ∧ u.val 1 = false ∧ u.val 2 = false) ∨
            (u.val 0 = false ∧ u.val 1 = true ∧ u.val 2 = true) ∨
            (u.val 0 = true ∧ u.val 1 = false ∧ u.val 2 = true) ∨
            (u.val 0 = true ∧ u.val 1 = true ∧ u.val 2 = false) := by
          revert heu; cases u.val 0 <;> cases u.val 1 <;> cases u.val 2 <;> decide
        have g012 : (v.val 0 = false ∧ v.val 1 = false ∧ v.val 2 = false) ∨
            (v.val 0 = false ∧ v.val 1 = true ∧ v.val 2 = true) ∨
            (v.val 0 = true ∧ v.val 1 = false ∧ v.val 2 = true) ∨
            (v.val 0 = true ∧ v.val 1 = true ∧ v.val 2 = false) := by
          revert hev; cases v.val 0 <;> cases v.val 1 <;> cases v.val 2 <;> decide
        have hval := congrArg Fin.val h; dsimp at hval
        funext i
        fin_cases i <;>
          rcases h012 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          rcases g012 with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;>
          simp [h0, h1, h2, g0, g1, g2] at hval ⊢
      · rintro rfl; rfl
    rw [ne_eq, hbij]
    refine ⟨fun hne ↦ ?_, fun hd heq ↦ by subst heq; simp at hd⟩
    obtain ⟨d, hd⟩ := even_hammingDist_halvedCubeGraph u v
    have hpos : 0 < hammingDist u.val v.val :=
      hammingDist_pos.mpr fun heq ↦ hne (Subtype.ext heq)
    have hle : hammingDist u.val v.val ≤ 3 :=
      (hammingDist_le_card_fintype (x := u.val) (y := v.val)).trans_eq (Fintype.card_fin 3)
    omega

/-- Non-adjacency witness in `halvedCube 4`: the all-`false` and all-`true` words are distinct
vertices at distance `2` and are not adjacent in `halvedCube 4`. -/
theorem not_adj_halvedCube_four_witness :
    ∃ u v : {u : Fin 4 → Bool // Even (hammingDist u (fun _ ↦ false))},
      u ≠ v ∧ ¬ (halvedCube 4).Adj u v ∧ (halvedCube 4).dist u v = 2 := by
  refine ⟨⟨fun _ ↦ false, by decide⟩, ⟨fun _ ↦ true, by decide⟩, by decide, ?_, ?_⟩
  · rw [halvedCube_adj]; decide
  · rw [dist_halvedCube]; decide

/-- `halvedCube 4` is not a complete graph (certifying sharpness of the $K_4$ isomorphism at
`n = 3`). -/
theorem halvedCube_four_ne_top : halvedCube 4 ≠ ⊤ := by
  rw [ne_top_iff_exists_not_adj]
  obtain ⟨u, v, hne, hnadj, -⟩ := not_adj_halvedCube_four_witness
  exact ⟨u, v, hne, hnadj⟩

end Witnesses

end SimpleGraph
