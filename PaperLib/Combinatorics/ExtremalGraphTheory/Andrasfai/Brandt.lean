module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Brandt's Grötzsch Obstructions, Maximal Triangle-Free Graphs, and Induced 5-Cycles

This module establishes the foundational structural lemmas behind Jin's (1995) and Brandt's
(1999) theorems on dense triangle-free graphs on canonical `Mathlib` `SimpleGraph` carriers,
reusing `SimpleGraph.grotzschGraph` from
`PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted Grötzsch degree obstruction**: every finite triangle-free graph admitting a
   homomorphism from `SimpleGraph.grotzschGraph` satisfies `29 * G.minDegree ≤ 10 * |V|`, proved
   via the `(3,3,3,3,3, 2,2,2,2,2, 4)` vertex weighting of `grotzschGraph`.
2. **Sharpness witness on `Fin 29`**: the `(3,3,3,3,3, 2,2,2,2,2, 4)` blow-up
   `PaperLib.SimpleGraph.weightedGrotzschGraph` is triangle-free, `10`-regular
   (`29 * 10 = 10 * 29`), and not `3`-colorable.
3. **Maximal triangle-free graphs (`PaperLib.SimpleGraph.IsMaximalTriangleFree`)**: edge-maximal
   triangle-free extension of any finite triangle-free graph, and existence of an induced $C_5$
   (`cycleGraph 5 ↪g G`) in any non-bipartite maximal triangle-free graph or any non-bipartite
   triangle-free graph with minimum degree exceeding $|V| / 3$.
4. **Brandt's `3`-independent-set Grötzsch-homomorphism lemma**: every finite maximal
   triangle-free graph with `|V| < 3 * deg v` for all `v` that contains three pairwise distinct
   non-adjacent vertices with no common neighbor admits a homomorphism `grotzschGraph →g G`.

## Main definitions

* `PaperLib.SimpleGraph.grotzschWeight`: canonical `(3,3,3,3,3, 2,2,2,2,2, 4)` vertex weighting
  on `SimpleGraph.grotzschGraph`.
* `PaperLib.SimpleGraph.weightedGrotzschProj`, `PaperLib.SimpleGraph.weightedGrotzschGraph`:
  the $29$-vertex $10$-regular blow-up of `SimpleGraph.grotzschGraph`.
* `PaperLib.SimpleGraph.IsMaximalTriangleFree`: edge-maximal triangle-free predicate on
  `SimpleGraph`.

## Main results

* `PaperLib.SimpleGraph.exists_degree_le_of_hom_grotzschGraph`,
  `PaperLib.SimpleGraph.twentyNine_mul_minDegree_le_ten_mul_card_of_hom_grotzschGraph`,
  `PaperLib.SimpleGraph.isEmpty_hom_grotzschGraph_of_ten_mul_card_lt_twentyNine_mul_degree`:
  weighted Grötzsch degree obstruction.
* `PaperLib.SimpleGraph.cliqueFree_three_weightedGrotzschGraph`,
  `PaperLib.SimpleGraph.degree_weightedGrotzschGraph`,
  `PaperLib.SimpleGraph.minDegree_weightedGrotzschGraph`,
  `PaperLib.SimpleGraph.not_colorable_three_weightedGrotzschGraph`: $29$-vertex $10$-regular
  sharpness witness.
* `PaperLib.SimpleGraph.exists_maximal_cliqueFree_three_le`,
  `PaperLib.SimpleGraph.exists_cycleGraph_five_embedding_of_isMaximalTriangleFree`,
  `PaperLib.SimpleGraph.exists_cycleGraph_five_embedding_of_not_colorable_two`: maximal
  triangle-free extensions and induced $C_5$ embeddings.
* `PaperLib.SimpleGraph.exists_hom_grotzschGraph_of_no_common_neighbor_three`: Brandt's
  `3`-independent-set Grötzsch-homomorphism lemma.

## References

* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Mathematics **8** (1974), 205–218,
  `doi:10.1016/0012-365x(74)90133-2`.
* G. Jin, *Triangle-free four-chromatic graphs*, Discrete Mathematics **145** (1995), 151–170,
  `doi:10.1016/0012-365x(94)00063-o`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
* S. Brandt, *On the Structure of Dense Triangle-Free Graphs*, Combinatorics, Probability and
  Computing **8** (1999), 237–245, `doi:10.1017/s0963548399003831`.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, `doi:10.1007/978-3-642-17364-6`.
* Fábio Botler, Cristina G. Fernandes, Carla N. Lintzmayer, Rui A. Lopes, Suchismita Mishra, et
  al., *Immersions of large cliques in graphs with independence number 2 and bounded maximum
  degree*, arXiv:2506.09768 (2025) (source licensed under CC BY 4.0).

## Tags

triangle-free graphs, Grötzsch graph, Andrásfai–Erdős–Sós theorem, Brandt theorem, induced 5-cycle,
extremal graph theory
-/

public section

open SimpleGraph Finset

namespace PaperLib.SimpleGraph

/-! ### 0. Internal Triangle-Free & Double-Counting Helpers -/

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
  classical
  intro hvw
  apply htf {u, v, w}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact huv | exact huv.symm
      | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw.ne]
    · simp [huv.ne, huw.ne]

private lemma degree_eq_sum_ind {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = ∑ x : V, if G.Adj v x then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext x
  simp [mem_neighborFinset]

private lemma sum_mul_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (f : Fin m → V) (w : Fin m → ℕ) :
    ∑ i : Fin m, w i * G.degree (f i) =
      ∑ x : V, ∑ i : Fin m, if G.Adj (f i) x then w i else 0 := by
  have h1 : ∀ i : Fin m, w i * G.degree (f i) =
      ∑ x : V, if G.Adj (f i) x then w i else 0 := fun i ↦ by
    rw [degree_eq_sum_ind, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h1]
  exact Finset.sum_comm

private lemma adj_ind_add_le_one {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) {u v x : V} (huv : G.Adj u v) :
    (if G.Adj u x then (1 : ℕ) else 0) + (if G.Adj v x then 1 else 0) ≤ 1 := by
  split_ifs with h1 h2
  · exact (not_adj_of_cliqueFree_three htf h1.symm h2.symm huv).elim
  · omega
  · omega
  · omega

/-! ### 1. Weighted Grötzsch Degree Obstruction and 29-Vertex Sharpness Witness -/

/-- Canonical optimal vertex weights `(3,3,3,3,3, 2,2,2,2,2, 4)` on the $11$-vertex Grötzsch graph
`SimpleGraph.grotzschGraph`, summing to `29` with maximum independent-set weight `10`. -/
@[expose]
def grotzschWeight (i : Fin 11) : ℕ :=
  if i.val < 5 then 3 else if i.val < 10 then 2 else 4

/-- Definitional expansion of `PaperLib.SimpleGraph.grotzschWeight`. -/
theorem grotzschWeight_def (i : Fin 11) :
    grotzschWeight i = if i.val < 5 then 3 else if i.val < 10 then 2 else 4 := rfl

@[simp, grind =]
theorem sum_grotzschWeight : ∑ i : Fin 11, grotzschWeight i = 29 := by decide

private lemma cycle_case_bound (xa xb xc xd xe ya yb yc yd ye : ℕ)
    (ha : xa = 1) (hya : ya ≤ 1)
    (eab : xa + xb ≤ 1) (eae : xa + xe ≤ 1) (ecd : xc + xd ≤ 1)
    (eyb : yb + xa ≤ 1) (eye : ye + xa ≤ 1)
    (eyd_c : yd + xc ≤ 1) (eyc_d : yc + xd ≤ 1) :
    3 * (xa + xb + xc + xd + xe) + 2 * (ya + yb + yc + yd + ye) ≤ 10 := by
  have : xb = 0 ∧ xe = 0 ∧ yb = 0 ∧ ye = 0 := by omega
  have : 3 * (xc + xd) + 2 * (yc + yd) ≤ 5 := by omega
  omega

private lemma grotzschWeight_bound_nat
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℕ)
    (h0 : x0 ≤ 1) (h1 : x1 ≤ 1) (h2 : x2 ≤ 1) (h3 : x3 ≤ 1) (h4 : x4 ≤ 1)
    (h5 : x5 ≤ 1) (h6 : x6 ≤ 1) (h7 : x7 ≤ 1) (h8 : x8 ≤ 1) (h9 : x9 ≤ 1) (ha : x10 ≤ 1)
    (e01 : x0 + x1 ≤ 1) (e12 : x1 + x2 ≤ 1) (e23 : x2 + x3 ≤ 1) (e34 : x3 + x4 ≤ 1)
    (e40 : x4 + x0 ≤ 1) (e51 : x5 + x1 ≤ 1) (e54 : x5 + x4 ≤ 1) (e60 : x6 + x0 ≤ 1)
    (e62 : x6 + x2 ≤ 1) (e71 : x7 + x1 ≤ 1) (e73 : x7 + x3 ≤ 1) (e82 : x8 + x2 ≤ 1)
    (e84 : x8 + x4 ≤ 1) (e93 : x9 + x3 ≤ 1) (e90 : x9 + x0 ≤ 1) (ea5 : x10 + x5 ≤ 1)
    (ea6 : x10 + x6 ≤ 1) (ea7 : x10 + x7 ≤ 1) (ea8 : x10 + x8 ≤ 1) (ea9 : x10 + x9 ≤ 1) :
    3 * x0 + (3 * x1 + (3 * x2 + (3 * x3 + (3 * x4 +
      (2 * x5 + (2 * x6 + (2 * x7 + (2 * x8 + (2 * x9 + 4 * x10))))))))) ≤ 10 := by
  have hcyc : x0 + x1 + x2 + x3 + x4 ≤ 2 := by omega
  rcases (by omega : x10 = 1 ∨ x10 = 0) with h10 | h10
  · have : x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 ∧ x9 = 0 := by omega
    omega
  · rcases (by omega : x0 = 1 ∨ x1 = 1 ∨ x2 = 1 ∨ x3 = 1 ∨ x4 = 1 ∨
      (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0)) with
      hc | hc | hc | hc | hc | ⟨_, _, _, _, _⟩
    · have := cycle_case_bound x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hc h5 e01 (by omega) e23
        e60 e90 e82 e73; omega
    · have := cycle_case_bound x1 x2 x3 x4 x0 x6 x7 x8 x9 x5 hc h6 e12 (by omega) e34
        e71 e51 e93 e84; omega
    · have := cycle_case_bound x2 x3 x4 x0 x1 x7 x8 x9 x5 x6 hc h7 e23 (by omega) e40
        e82 e62 e54 e90; omega
    · have := cycle_case_bound x3 x4 x0 x1 x2 x8 x9 x5 x6 x7 hc h8 e34 (by omega) e01
        e93 e73 e60 e51; omega
    · have := cycle_case_bound x4 x0 x1 x2 x3 x9 x5 x6 x7 x8 hc h9 e40 (by omega) e12
        e54 e84 e71 e62; omega
    · omega

private lemma sum_grotzschWeight_le_ten {p : Fin 11 → Prop} [DecidablePred p]
    (hind : ∀ i j : Fin 11, grotzschGraph.Adj i j → ¬ (p i ∧ p j)) :
    ∑ i : Fin 11, (if p i then grotzschWeight i else 0) ≤ 10 := by
  let b : Fin 11 → ℕ := fun i ↦ if p i then 1 else 0
  have hb_le : ∀ i : Fin 11, b i ≤ 1 := fun i ↦ by dsimp [b]; split_ifs <;> omega
  have hedge : ∀ i j : Fin 11, grotzschGraph.Adj i j → b i + b j ≤ 1 := fun i j hij ↦ by
    dsimp [b]
    split_ifs with hi hj
    · exact (hind i j hij ⟨hi, hj⟩).elim
    all_goals omega
  have hterm : ∀ i : Fin 11, (if p i then grotzschWeight i else 0) = grotzschWeight i * b i :=
    fun i ↦ by dsimp [b]; split_ifs <;> simp
  simp_rw [hterm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  exact grotzschWeight_bound_nat (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10)
    (hb_le 0) (hb_le 1) (hb_le 2) (hb_le 3) (hb_le 4) (hb_le 5) (hb_le 6) (hb_le 7)
    (hb_le 8) (hb_le 9) (hb_le 10)
    (hedge 0 1 (by decide)) (hedge 1 2 (by decide)) (hedge 2 3 (by decide))
    (hedge 3 4 (by decide)) (hedge 4 0 (by decide)) (hedge 5 1 (by decide))
    (hedge 5 4 (by decide)) (hedge 6 0 (by decide)) (hedge 6 2 (by decide))
    (hedge 7 1 (by decide)) (hedge 7 3 (by decide)) (hedge 8 2 (by decide))
    (hedge 8 4 (by decide)) (hedge 9 3 (by decide)) (hedge 9 0 (by decide))
    (hedge 10 5 (by decide)) (hedge 10 6 (by decide)) (hedge 10 7 (by decide))
    (hedge 10 8 (by decide)) (hedge 10 9 (by decide))

/-- Every finite triangle-free graph admitting a homomorphism from `SimpleGraph.grotzschGraph`
contains a vertex `v` satisfying `29 * G.degree v ≤ 10 * Fintype.card V`. -/
theorem exists_degree_le_of_hom_grotzschGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (φ : grotzschGraph →g G) : ∃ v : V, 29 * G.degree v ≤ 10 * Fintype.card V := by
  by_contra h
  push Not at h
  have hlow : 10 * Fintype.card V < ∑ i : Fin 11, grotzschWeight i * G.degree (φ i) := by
    have hmul : ∑ i : Fin 11, grotzschWeight i * (10 * Fintype.card V) <
        ∑ i : Fin 11, grotzschWeight i * (29 * G.degree (φ i)) := by
      refine Finset.sum_lt_sum (fun i _ ↦ Nat.mul_le_mul_left _ (le_of_lt (h (φ i)))) ?_
      exact ⟨0, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left (h (φ 0)) (by decide)⟩
    have hlhs : ∑ i : Fin 11, grotzschWeight i * (10 * Fintype.card V) =
        29 * (10 * Fintype.card V) := by
      rw [← Finset.sum_mul, sum_grotzschWeight]
    have hrhs : ∑ i : Fin 11, grotzschWeight i * (29 * G.degree (φ i)) =
        29 * ∑ i : Fin 11, grotzschWeight i * G.degree (φ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlhs, hrhs] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hhigh : ∑ i : Fin 11, grotzschWeight i * G.degree (φ i) ≤ 10 * Fintype.card V := by
    rw [sum_mul_degree_eq G φ grotzschWeight]
    calc ∑ x : V, ∑ i : Fin 11, (if G.Adj (φ i) x then grotzschWeight i else 0)
        ≤ ∑ _x : V, 10 := Finset.sum_le_sum fun x _ ↦
          sum_grotzschWeight_le_ten fun i j hij ⟨hi, hj⟩ ↦
            not_adj_of_cliqueFree_three htf hi.symm hj.symm (φ.map_rel hij)
      _ = 10 * Fintype.card V := by simp [mul_comm]
  omega

/-- Every finite triangle-free graph admitting a homomorphism from `SimpleGraph.grotzschGraph`
satisfies `29 * G.minDegree ≤ 10 * Fintype.card V`. -/
theorem twentyNine_mul_minDegree_le_ten_mul_card_of_hom_grotzschGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (φ : grotzschGraph →g G) : 29 * G.minDegree ≤ 10 * Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_degree_le_of_hom_grotzschGraph htf φ
  exact (Nat.mul_le_mul_left 29 (G.minDegree_le_degree v)).trans hv

/-- A finite triangle-free graph with `10 * |V| < 29 * deg v` for every vertex `v` admits no
homomorphism from `SimpleGraph.grotzschGraph`. -/
theorem isEmpty_hom_grotzschGraph_of_ten_mul_card_lt_twentyNine_mul_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 10 * Fintype.card V < 29 * G.degree v) :
    IsEmpty (grotzschGraph →g G) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_degree_le_of_hom_grotzschGraph htf φ
  exact absurd (hdeg v) (not_lt.mpr hv)

/-- Projection `Fin 29 → Fin 11` defining the `(3,3,3,3,3, 2,2,2,2,2, 4)` blow-up of the Grötzsch
graph: vertices `0..14` map in groups of `3` to `0..4`, `15..24` map in pairs to `5..9`, and
`25..28` map to the apex `10`. -/
@[expose]
def weightedGrotzschProj (v : Fin 29) : Fin 11 :=
  if _ : v.val < 15 then ⟨v.val / 3, by omega⟩
  else if _ : v.val < 25 then ⟨5 + (v.val - 15) / 2, by omega⟩
  else ⟨10, by omega⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.weightedGrotzschProj`. -/
theorem weightedGrotzschProj_def (v : Fin 29) :
    weightedGrotzschProj v =
      if _ : v.val < 15 then ⟨v.val / 3, by omega⟩
      else if _ : v.val < 25 then ⟨5 + (v.val - 15) / 2, by omega⟩
      else ⟨10, by omega⟩ := rfl

/-- The $29$-vertex $10$-regular blow-up of `SimpleGraph.grotzschGraph` with vertex weights
`(3,3,3,3,3, 2,2,2,2,2, 4)`, witnessing sharpness of Jin's `10 / 29` threshold. -/
@[expose]
def weightedGrotzschGraph : SimpleGraph (Fin 29) :=
  grotzschGraph.comap weightedGrotzschProj

/-- Definitional expansion of `PaperLib.SimpleGraph.weightedGrotzschGraph`. -/
theorem weightedGrotzschGraph_def :
    weightedGrotzschGraph = grotzschGraph.comap weightedGrotzschProj := rfl

@[simp, grind =]
theorem weightedGrotzschGraph_adj {u v : Fin 29} :
    weightedGrotzschGraph.Adj u v ↔
      grotzschGraph.Adj (weightedGrotzschProj u) (weightedGrotzschProj v) := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.weightedGrotzschGraph`. -/
instance instDecidableRelWeightedGrotzschGraphAdj : DecidableRel weightedGrotzschGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (grotzschGraph.Adj (weightedGrotzschProj u) (weightedGrotzschProj v)))

/-- The $29$-vertex weighted Grötzsch blow-up is triangle-free. -/
theorem cliqueFree_three_weightedGrotzschGraph : weightedGrotzschGraph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 : grotzschGraph.Adj (weightedGrotzschProj a) (weightedGrotzschProj b) :=
    hs.isClique (by simp) (by simp) hab
  have h2 : grotzschGraph.Adj (weightedGrotzschProj a) (weightedGrotzschProj c) :=
    hs.isClique (by simp) (by simp) hac
  have h3 : grotzschGraph.Adj (weightedGrotzschProj b) (weightedGrotzschProj c) :=
    hs.isClique (by simp) (by simp) hbc
  exact not_adj_of_cliqueFree_three cliqueFree_three_grotzschGraph h1 h2 h3

private lemma card_fiber_weightedGrotzschProj (i : Fin 11) :
    (Finset.univ.filter fun v : Fin 29 ↦ weightedGrotzschProj v = i).card = grotzschWeight i := by
  fin_cases i <;> decide

/-- Every vertex of `PaperLib.SimpleGraph.weightedGrotzschGraph` has degree `10`. -/
theorem degree_weightedGrotzschGraph (v : Fin 29) : weightedGrotzschGraph.degree v = 10 := by
  rw [← card_neighborFinset_eq_degree]
  have hmaps : ∀ w ∈ weightedGrotzschGraph.neighborFinset v,
      weightedGrotzschProj w ∈ grotzschGraph.neighborFinset (weightedGrotzschProj v) := by
    intro w hw
    simpa [mem_neighborFinset] using hw
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ i ∈ grotzschGraph.neighborFinset (weightedGrotzschProj v),
      ((weightedGrotzschGraph.neighborFinset v).filter fun w ↦ weightedGrotzschProj w = i).card =
        grotzschWeight i := by
    intro i hi
    have hadj : grotzschGraph.Adj (weightedGrotzschProj v) i :=
      (mem_neighborFinset _ _ _).mp hi
    rw [← card_fiber_weightedGrotzschProj i]
    congr 1
    ext w
    simp only [Finset.mem_filter, mem_neighborFinset, weightedGrotzschGraph_adj,
      Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hw
    rwa [hw]
  rw [Finset.sum_congr rfl hfib]
  generalize weightedGrotzschProj v = u
  fin_cases u <;> decide

/-- The minimum degree of `PaperLib.SimpleGraph.weightedGrotzschGraph` equals `10`. -/
theorem minDegree_weightedGrotzschGraph : weightedGrotzschGraph.minDegree = 10 := by
  apply le_antisymm
  · exact (weightedGrotzschGraph.minDegree_le_degree 0).trans_eq (degree_weightedGrotzschGraph 0)
  · obtain ⟨v, hv⟩ := weightedGrotzschGraph.exists_minimal_degree_vertex
    rw [hv, degree_weightedGrotzschGraph v]

/-- The $29$-vertex weighted Grötzsch blow-up is not `3`-colorable. -/
theorem not_colorable_three_weightedGrotzschGraph : ¬ weightedGrotzschGraph.Colorable 3 := by
  rintro ⟨c⟩
  apply not_colorable_three_grotzschGraph
  let sec : Fin 11 → Fin 29 := fun i ↦
    if _ : i.val < 5 then ⟨3 * i.val, by omega⟩
    else if _ : i.val < 10 then ⟨15 + 2 * (i.val - 5), by omega⟩
    else ⟨25, by omega⟩
  have hsec : ∀ i : Fin 11, weightedGrotzschProj (sec i) = i := by
    intro i; fin_cases i <;> decide
  refine ⟨Coloring.mk (fun i ↦ c (sec i)) fun {i j} hij ↦ c.valid ?_⟩
  rw [weightedGrotzschGraph_adj, hsec i, hsec j]
  exact hij

/-! ### 2. Maximal Triangle-Free Graphs and Edge-Maximal Extension -/

/-- A simple graph `G` is *maximal triangle-free* if it is triangle-free and every pair of
distinct non-adjacent vertices has a common neighbor (equivalently, adding any edge creates a
triangle). -/
def IsMaximalTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w

/-- Definitional expansion of `PaperLib.SimpleGraph.IsMaximalTriangleFree`. -/
theorem isMaximalTriangleFree_def {V : Type*} (G : SimpleGraph V) :
    IsMaximalTriangleFree G =
      (G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) := by
  rfl

@[grind =]
theorem isMaximalTriangleFree_iff {V : Type*} {G : SimpleGraph V} :
    IsMaximalTriangleFree G ↔
      G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  rfl

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsMaximalTriangleFree`. -/
theorem Iso.isMaximalTriangleFree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMaximalTriangleFree G ↔ IsMaximalTriangleFree H := by
  classical
  constructor
  · rintro ⟨htf, hmax⟩
    refine ⟨?_, fun u v huv hna ↦ ?_⟩
    · intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
      exact not_adj_of_cliqueFree_three htf
        (e.symm.map_rel_iff.mpr (hs.isClique (by simp) (by simp) hab))
        (e.symm.map_rel_iff.mpr (hs.isClique (by simp) (by simp) hac))
        (e.symm.map_rel_iff.mpr (hs.isClique (by simp) (by simp) hbc))
    · obtain ⟨w, hwu, hwv⟩ := hmax (e.symm u) (e.symm v) (e.symm.injective.ne huv)
        (fun h ↦ hna (by simpa using e.map_rel_iff.mpr h))
      exact ⟨e w, by simpa using e.map_rel_iff.mpr hwu, by simpa using e.map_rel_iff.mpr hwv⟩
  · rintro ⟨htf, hmax⟩
    refine ⟨?_, fun u v huv hna ↦ ?_⟩
    · intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
      exact not_adj_of_cliqueFree_three htf
        (e.map_rel_iff.mpr (hs.isClique (by simp) (by simp) hab))
        (e.map_rel_iff.mpr (hs.isClique (by simp) (by simp) hac))
        (e.map_rel_iff.mpr (hs.isClique (by simp) (by simp) hbc))
    · obtain ⟨w, hwu, hwv⟩ := hmax (e u) (e v) (e.injective.ne huv)
        (fun h ↦ hna (e.map_rel_iff.mp h))
      exact ⟨e.symm w, by simpa using e.symm.map_rel_iff.mpr hwu,
        by simpa using e.symm.map_rel_iff.mpr hwv⟩

/-- The $5$-cycle `cycleGraph 5` is maximal triangle-free. -/
theorem isMaximalTriangleFree_cycleGraph_five : IsMaximalTriangleFree (cycleGraph 5) := by
  refine ⟨?_, by decide⟩
  have htf5 : ∀ a b c : Fin 5,
      ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c) := by decide
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  exact htf5 a b c ⟨hs.isClique (by simp) (by simp) hab, hs.isClique (by simp) (by simp) hac,
    hs.isClique (by simp) (by simp) hbc⟩

/-- Positive nontrivial witness for `PaperLib.SimpleGraph.IsMaximalTriangleFree`. -/
theorem exists_nontrivial_isMaximalTriangleFree :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, IsMaximalTriangleFree G :=
  ⟨Fin 5, inferInstance, cycleGraph 5, isMaximalTriangleFree_cycleGraph_five⟩

/-- Negative nontrivial witness for `PaperLib.SimpleGraph.IsMaximalTriangleFree`. -/
theorem exists_nontrivial_not_isMaximalTriangleFree :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, ¬ IsMaximalTriangleFree G := by
  refine ⟨Fin 2, inferInstance, ⊥, fun h ↦ ?_⟩
  obtain ⟨w, hw, -⟩ := h.2 0 1 (by decide) (by simp)
  exact hw

/-- Every finite triangle-free graph `G` extends to a maximal triangle-free supergraph `G' ≥ G`
on the same vertex set. -/
theorem exists_maximal_cliqueFree_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (htf : G.CliqueFree 3) : ∃ G' : SimpleGraph V, G ≤ G' ∧ IsMaximalTriangleFree G' := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let nonEdges : SimpleGraph V → Finset (V × V) := fun H ↦
    Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
  suffices h : ∀ k : ℕ, ∀ H : SimpleGraph V, H.CliqueFree 3 → (nonEdges H).card ≤ k →
      ∃ G' : SimpleGraph V, H ≤ G' ∧ IsMaximalTriangleFree G' from
    h _ G htf le_rfl
  intro k
  induction k with
  | zero =>
    intro H hH hcard
    refine ⟨H, le_rfl, hH, fun u v huv hna ↦ ?_⟩
    have hmem : (u, v) ∈ nonEdges H := by simp [nonEdges, huv, hna]
    have hpos : 0 < (nonEdges H).card := Finset.card_pos.mpr ⟨(u, v), hmem⟩
    omega
  | succ k ih =>
    intro H hH hcard
    by_cases hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w
    · exact ⟨H, le_rfl, hH, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, huv, hna, hno⟩ := hmax
      let H₁ : SimpleGraph V :=
        { Adj := fun x y ↦ H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          symm := ⟨fun _ _ hxy ↦ by rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
          loopless := ⟨fun x hx ↦ by
            rcases hx with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact H.loopless.irrefl x h
            · exact huv rfl
            · exact huv rfl⟩ }
      have hle₁ : H ≤ H₁ := fun _ _ hxy ↦ Or.inl hxy
      have htf₁ : H₁.CliqueFree 3 := by
        intro s hs
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
        have h1 : H₁.Adj a b := hs.isClique (by simp) (by simp) hab
        have h2 : H₁.Adj a c := hs.isClique (by simp) (by simp) hac
        have h3 : H₁.Adj b c := hs.isClique (by simp) (by simp) hbc
        have hstep : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
            ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → H₁.Adj x z → H₁.Adj y z → False := by
          intro x y z _ hxz hyz hpair hxz' hyz'
          have hzx : H.Adj x z := by
            rcases hxz' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · rcases hpair with ⟨-, rfl⟩ | ⟨huv', -⟩
              · exact (hyz rfl).elim
              · exact (huv huv').elim
            · rcases hpair with ⟨hvu', -⟩ | ⟨-, rfl⟩
              · exact (huv hvu'.symm).elim
              · exact (hyz rfl).elim
          have hzy : H.Adj y z := by
            rcases hyz' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · rcases hpair with ⟨-, huv'⟩ | ⟨rfl, -⟩
              · exact (huv huv').elim
              · exact (hxz rfl).elim
            · rcases hpair with ⟨rfl, -⟩ | ⟨-, hvu'⟩
              · exact (hxz rfl).elim
              · exact (huv hvu'.symm).elim
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno z hzx hzy
          · exact hno z hzy hzx
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · rcases h3 with h3 | h3
            · exact not_adj_of_cliqueFree_three hH h1 h2 h3
            · exact hstep b c a hbc hab.symm hac.symm h3 (Or.inl h1.symm) (Or.inl h2.symm)
          · exact hstep a c b hac hab hbc.symm h2 (Or.inl h1) h3.symm
        · exact hstep a b c hab hac hbc h1 h2 h3
      have hsub : nonEdges H₁ ⊂ nonEdges H := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(u, v), by simp [nonEdges, huv, hna], ?_⟩
          simp [nonEdges, H₁]
        · intro p hp
          simp only [nonEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun hadj ↦ hp.2 (hle₁ hadj)⟩
      have hcard₁ : (nonEdges H₁).card ≤ k := by
        have hlt := Finset.card_lt_card hsub
        omega
      obtain ⟨G', hle', hmtf'⟩ := ih H₁ htf₁ hcard₁
      exact ⟨G', hle₁.trans hle', hmtf'⟩

/-! ### 3. Induced 5-Cycles in Non-Bipartite Maximal or Dense Triangle-Free Graphs -/

private lemma exists_min_odd_closed_walk {V : Type*} (G : SimpleGraph V) (hnb : ¬ G.Colorable 2) :
    ∃ (k : ℕ) (c : ℕ → V), k % 2 = 1 ∧ (∀ n, c (n + k) = c n) ∧
      (∀ n, G.Adj (c n) (c (n + 1))) ∧
      (∀ L : ℕ, L % 2 = 1 →
        (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L) := by
  classical
  have h_odd : ∃ m : ℕ, ∃ c : ℕ → V,
      (∀ n, c (n + (2 * m + 1)) = c n) ∧ (∀ n, G.Adj (c n) (c (n + 1))) := by
    by_contra h_no
    let base : V → V := fun u ↦ Classical.choose (show ∃ w, G.Reachable u w from ⟨u, .refl u⟩)
    have hbase_reach : ∀ u, G.Reachable u (base u) := fun u ↦
      Classical.choose_spec (show ∃ w, G.Reachable u w from ⟨u, .refl u⟩)
    have hbase_eq : ∀ {u v : V}, G.Adj u v → base u = base v := by
      intro u v hadj
      have hpred : (fun w ↦ G.Reachable u w) = (fun w ↦ G.Reachable v w) := by
        ext w
        exact ⟨fun h ↦ hadj.symm.reachable.trans h, fun h ↦ hadj.reachable.trans h⟩
      dsimp only [base]
      congr 1
    apply hnb
    refine ⟨Coloring.mk (fun u ↦ ⟨(hbase_reach u).some.length % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro u v hadj hcol
    have hlen_mod : (hbase_reach u).some.length % 2 = (hbase_reach v).some.length % 2 :=
      congrArg Fin.val hcol
    let p : G.Walk u (base u) := (hbase_reach u).some
    let q : G.Walk v (base u) := (hbase_reach v).some.copy rfl (hbase_eq hadj).symm
    have hq_len : q.length = (hbase_reach v).some.length := Walk.length_copy _ _ _
    let w : G.Walk u u := Walk.cons hadj (q.append p.reverse)
    have hw_len : w.length = 1 + (q.length + p.length) := by simp [w]; omega
    have hw_odd : w.length % 2 = 1 := by dsimp only [p] at hw_len; omega
    refine h_no ⟨w.length / 2, fun n ↦ w.getVert (n % w.length), ?_, ?_⟩
    · intro n
      dsimp only
      have hm : 2 * (w.length / 2) + 1 = w.length := by omega
      rw [hm, Nat.add_mod_right]
    · intro n
      dsimp only
      have hlt : n % w.length < w.length := Nat.mod_lt n (by omega)
      have hadj_step := w.adj_getVert_succ hlt
      by_cases hsucc : n % w.length + 1 < w.length
      · have hmod : (n + 1) % w.length = n % w.length + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hsucc]
        rw [hmod]; exact hadj_step
      · have heq_len : n % w.length + 1 = w.length := by omega
        have hmod : (n + 1) % w.length = 0 := by
          rw [← Nat.mod_add_mod, heq_len, Nat.mod_self]
        rw [hmod, Walk.getVert_zero]
        rwa [heq_len, Walk.getVert_length] at hadj_step
  let m₀ := Nat.find h_odd
  obtain ⟨c, hc_per, hc_adj⟩ := Nat.find_spec h_odd
  refine ⟨2 * m₀ + 1, c, by omega, hc_per, hc_adj, fun L hL hEx ↦ ?_⟩
  have hL_eq : 2 * (L / 2) + 1 = L := by omega
  rw [← hL_eq] at hEx
  have hle : m₀ ≤ L / 2 := Nat.find_min' h_odd hEx
  omega

private lemma cycle_five_embedding_of_periodic {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {c : ℕ → V} (hc_per : ∀ n, c (n + 5) = c n)
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1))) : Nonempty (cycleGraph 5 ↪g G) := by
  have h01 : G.Adj (c 0) (c 1) := hc_adj 0
  have h12 : G.Adj (c 1) (c 2) := hc_adj 1
  have h23 : G.Adj (c 2) (c 3) := hc_adj 2
  have h34 : G.Adj (c 3) (c 4) := hc_adj 3
  have h40 : G.Adj (c 4) (c 0) := by
    have h := hc_adj 4
    rwa [show 4 + 1 = 0 + 5 by rfl, hc_per 0] at h
  have hn02 : ¬ G.Adj (c 0) (c 2) := not_adj_of_cliqueFree_three htf h01.symm h12
  have hn13 : ¬ G.Adj (c 1) (c 3) := not_adj_of_cliqueFree_three htf h12.symm h23
  have hn24 : ¬ G.Adj (c 2) (c 4) := not_adj_of_cliqueFree_three htf h23.symm h34
  have hn30 : ¬ G.Adj (c 3) (c 0) := not_adj_of_cliqueFree_three htf h34.symm h40
  have hn41 : ¬ G.Adj (c 4) (c 1) := not_adj_of_cliqueFree_three htf h40.symm h01
  have hne02 : c 0 ≠ c 2 := fun h ↦ hn30 (h ▸ h23.symm)
  have hne13 : c 1 ≠ c 3 := fun h ↦ hn41 (h ▸ h34.symm)
  have hne24 : c 2 ≠ c 4 := fun h ↦ hn02 (h ▸ h40.symm)
  have hne30 : c 3 ≠ c 0 := fun h ↦ hn13 (h ▸ h01.symm)
  have hne41 : c 4 ≠ c 1 := fun h ↦ hn24 (h ▸ h12.symm)
  have hinj : Function.Injective (fun i : Fin 5 ↦ c i.val) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij
    all_goals first
      | rfl
      | exact (h01.ne hij).elim | exact (h01.ne hij.symm).elim
      | exact (h12.ne hij).elim | exact (h12.ne hij.symm).elim
      | exact (h23.ne hij).elim | exact (h23.ne hij.symm).elim
      | exact (h34.ne hij).elim | exact (h34.ne hij.symm).elim
      | exact (h40.ne hij).elim | exact (h40.ne hij.symm).elim
      | exact (hne02 hij).elim | exact (hne02 hij.symm).elim
      | exact (hne13 hij).elim | exact (hne13 hij.symm).elim
      | exact (hne24 hij).elim | exact (hne24 hij.symm).elim
      | exact (hne30 hij).elim | exact (hne30 hij.symm).elim
      | exact (hne41 hij).elim | exact (hne41 hij.symm).elim
  refine ⟨⟨⟨fun i : Fin 5 ↦ c i.val, hinj⟩, ?_⟩⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [cycleGraph_adj, Function.Embedding.coeFn_mk]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true h01 (by decide) | exact iff_of_true h01.symm (by decide)
    | exact iff_of_true h12 (by decide) | exact iff_of_true h12.symm (by decide)
    | exact iff_of_true h23 (by decide) | exact iff_of_true h23.symm (by decide)
    | exact iff_of_true h34 (by decide) | exact iff_of_true h34.symm (by decide)
    | exact iff_of_true h40 (by decide) | exact iff_of_true h40.symm (by decide)
    | exact iff_of_false hn02 (by decide) | exact iff_of_false (fun h ↦ hn02 h.symm) (by decide)
    | exact iff_of_false hn13 (by decide) | exact iff_of_false (fun h ↦ hn13 h.symm) (by decide)
    | exact iff_of_false hn24 (by decide) | exact iff_of_false (fun h ↦ hn24 h.symm) (by decide)
    | exact iff_of_false hn30 (by decide) | exact iff_of_false (fun h ↦ hn30 h.symm) (by decide)
    | exact iff_of_false hn41 (by decide) | exact iff_of_false (fun h ↦ hn41 h.symm) (by decide)

private lemma min_odd_walk_props {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {k : ℕ} {c : ℕ → V}
    (hk_odd : k % 2 = 1) (hk_per : ∀ n, c (n + k) = c n)
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1)))
    (hk_min : ∀ L : ℕ, L % 2 = 1 →
      (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L) :
    5 ≤ k ∧ Function.Injective (fun i : Fin k ↦ c i.val) ∧
      (∀ (u : V) (i j : ℕ), i < j → j < k → G.Adj u (c i) → G.Adj u (c j) →
        ((j - i) % 2 = 1 → k ≤ j - i + 2) ∧ ((j - i) % 2 = 0 → j - i ≤ 2)) := by
  have hk_ge_5 : 5 ≤ k := by
    by_contra hk_lt
    rcases (show k = 1 ∨ k = 3 by omega) with rfl | rfl
    · have h0 : c 1 = c 0 := by simpa using hk_per 0
      exact G.loopless.irrefl (c 0) (h0 ▸ hc_adj 0)
    · have h3 : c 3 = c 0 := by simpa using hk_per 0
      exact not_adj_of_cliqueFree_three htf (hc_adj 0) (h3 ▸ hc_adj 2).symm (hc_adj 1)
  have hshortcut : ∀ (a L : ℕ), 1 ≤ L → c (a + L) = c a →
      ∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1))) := by
    intro a L hL heq
    refine ⟨fun n ↦ c (a + n % L), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
    dsimp only
    have hlt : n % L < L := Nat.mod_lt n (by omega)
    by_cases hs : n % L + 1 < L
    · have hmod : (n + 1) % L = n % L + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hs]
      rw [hmod, ← add_assoc]; exact hc_adj (a + n % L)
    · have heqL : n % L + 1 = L := by omega
      have hmod : (n + 1) % L = 0 := by rw [← Nat.mod_add_mod, heqL, Nat.mod_self]
      have hstep : a + n % L + 1 = a + L := by omega
      rw [hmod, add_zero, ← heq, ← hstep]; exact hc_adj (a + n % L)
  have hinj : Function.Injective (fun i : Fin k ↦ c i.val) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    let d := j.val - i.val
    have h1 : c (i.val + d) = c i.val := by rw [show i.val + d = j.val by omega]; exact hij.symm
    have h2 : c (j.val + (k - d)) = c j.val := by
      rw [show j.val + (k - d) = i.val + k by omega, hk_per i.val]; exact hij
    by_cases hpar : d % 2 = 1
    · have := hk_min d hpar (hshortcut i.val d (by omega) h1); omega
    · have := hk_min (k - d) (by omega) (hshortcut j.val (k - d) (by omega) h2); omega
  have hchord : ∀ (u : V) (a L : ℕ), 1 ≤ L → G.Adj u (c a) → G.Adj u (c (a + L)) →
      ∃ c' : ℕ → V, (∀ n, c' (n + (L + 2)) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1))) := by
    intro u a L hL hu1 hu2
    let f : ℕ → V := fun r ↦ if r = 0 then u else c (a + r - 1)
    refine ⟨fun n ↦ f (n % (L + 2)), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
    dsimp only
    have hlt : n % (L + 2) < L + 2 := Nat.mod_lt n (by omega)
    by_cases hr0 : n % (L + 2) = 0
    · have hmod1 : (n + 1) % (L + 2) = 1 := by
        rw [← Nat.mod_add_mod, hr0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hr0, hmod1]; simpa [f] using hu1
    · by_cases hrL : n % (L + 2) = L + 1
      · have hmod0 : (n + 1) % (L + 2) = 0 := by rw [← Nat.mod_add_mod, hrL, Nat.mod_self]
        rw [hrL, hmod0]; simpa [f] using hu2.symm
      · have hmod : (n + 1) % (L + 2) = n % (L + 2) + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        simp only [f, hr0, show n % (L + 2) + 1 ≠ 0 by omega, ↓reduceIte]
        rw [show a + (n % (L + 2) + 1) - 1 = (a + n % (L + 2) - 1) + 1 by omega]
        exact hc_adj _
  refine ⟨hk_ge_5, hinj, fun u i j hij hjk hui huj ↦ ?_⟩
  refine ⟨fun hodd ↦ hk_min (j - i + 2) (by omega)
    (hchord u i (j - i) (by omega) hui (by rwa [show i + (j - i) = j by omega])),
    fun heven ↦ ?_⟩
  have hmin := hk_min (k - (j - i) + 2) (by omega)
    (hchord u j (k - (j - i)) (by omega) huj
      (by rw [show j + (k - (j - i)) = i + k by omega, hk_per i]; exact hui))
  omega

/-- Every non-bipartite maximal triangle-free graph contains an induced $5$-cycle
(`cycleGraph 5 ↪g G`). -/
theorem exists_cycleGraph_five_embedding_of_isMaximalTriangleFree {V : Type*}
    {G : SimpleGraph V} (hmtf : IsMaximalTriangleFree G) (hnb : ¬ G.Colorable 2) :
    Nonempty (cycleGraph 5 ↪g G) := by
  obtain ⟨k, c, hk_odd, hk_per, hc_adj, hk_min⟩ := exists_min_odd_closed_walk G hnb
  obtain ⟨hk_ge_5, hinj, hpair⟩ := min_odd_walk_props hmtf.1 hk_odd hk_per hc_adj hk_min
  have hk_eq : k = 5 := by
    by_contra hk_ne
    have hk_ge_7 : 7 ≤ k := by omega
    have hne : c 0 ≠ c 3 := fun h ↦ by
      have h03 : (⟨0, by omega⟩ : Fin k) = ⟨3, by omega⟩ := hinj (by simpa using h)
      have := congrArg Fin.val h03
      dsimp only at this
      omega
    have hna : ¬ G.Adj (c 0) (c 3) := by
      intro hadj
      have hmin := hk_min (k - 2) (by omega) ?_
      · omega
      · let f : ℕ → V := fun r ↦ if r = 0 then c 0 else c (r + 2)
        refine ⟨fun n ↦ f (n % (k - 2)), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
        dsimp only
        have hlt : n % (k - 2) < k - 2 := Nat.mod_lt n (by omega)
        by_cases hr0 : n % (k - 2) = 0
        · have hmod1 : (n + 1) % (k - 2) = 1 := by
            rw [← Nat.mod_add_mod, hr0]; exact Nat.mod_eq_of_lt (by omega)
          rw [hr0, hmod1]; simpa [f] using hadj
        · by_cases hrL : n % (k - 2) = k - 3
          · have hmod0 : (n + 1) % (k - 2) = 0 := by
              rw [← Nat.mod_add_mod, hrL, show k - 3 + 1 = k - 2 by omega, Nat.mod_self]
            have hne0 : k - 3 ≠ 0 := by omega
            rw [hrL, hmod0]
            simp only [f, hne0, ↓reduceIte]
            have hstep : k - 3 + 2 + 1 = 0 + k := by omega
            have hlast := hc_adj (k - 3 + 2)
            rwa [hstep, hk_per 0] at hlast
          · have hmod : (n + 1) % (k - 2) = n % (k - 2) + 1 := by
              rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            simp only [f, hr0, show n % (k - 2) + 1 ≠ 0 by omega, ↓reduceIte]
            rw [show n % (k - 2) + 1 + 2 = n % (k - 2) + 2 + 1 by omega]
            exact hc_adj _
    obtain ⟨w, hw0, hw3⟩ := hmtf.2 (c 0) (c 3) hne hna
    have := (hpair w 0 3 (by omega) (by omega) hw0.symm hw3.symm).1 (by omega)
    omega
  subst hk_eq
  exact cycle_five_embedding_of_periodic hmtf.1 hk_per hc_adj

/-- Every finite non-bipartite triangle-free graph with `|V| < 3 * deg v` for all vertices `v`
contains an induced $5$-cycle (`cycleGraph 5 ↪g G`). -/
theorem exists_cycleGraph_five_embedding_of_not_colorable_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v) (hnb : ¬ G.Colorable 2) :
    Nonempty (cycleGraph 5 ↪g G) := by
  classical
  obtain ⟨k, c, hk_odd, hk_per, hc_adj, hk_min⟩ := exists_min_odd_closed_walk G hnb
  obtain ⟨hk_ge_5, -, hpair⟩ := min_odd_walk_props htf hk_odd hk_per hc_adj hk_min
  have hle2 : ∀ u : V, (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card ≤ 2 := by
    intro u
    by_contra hgt
    push Not at hgt
    rw [Finset.two_lt_card] at hgt
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := hgt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
    have htriple : ∀ x y z : ℕ, x < y → y < z → z < k →
        G.Adj u (c x) → G.Adj u (c y) → G.Adj u (c z) → False := fun x y z hxy hyz hzk hx hy hz ↦ by
      have h1 := hpair u x y hxy (by omega) hx hy
      have h2 := hpair u y z hyz hzk hy hz
      have h3 := hpair u x z (by omega) hzk hx hz
      omega
    have hne_ab : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    have hne_ad : a.val ≠ d.val := fun h ↦ had (Fin.ext h)
    have hne_bd : b.val ≠ d.val := fun h ↦ hbd (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_ab with h1 | h1
    · rcases Nat.lt_or_gt_of_ne hne_bd with h2 | h2
      · exact htriple a.val b.val d.val h1 h2 d.isLt ha hb hd
      · rcases Nat.lt_or_gt_of_ne hne_ad with h3 | h3
        · exact htriple a.val d.val b.val h3 h2 b.isLt ha hd hb
        · exact htriple d.val a.val b.val h3 h1 b.isLt hd ha hb
    · rcases Nat.lt_or_gt_of_ne hne_bd with h2 | h2
      · rcases Nat.lt_or_gt_of_ne hne_ad with h3 | h3
        · exact htriple b.val a.val d.val h1 h3 d.isLt hb ha hd
        · exact htriple b.val d.val a.val h2 h3 a.isLt hb hd ha
      · exact htriple d.val b.val a.val h2 h1 a.isLt hd hb ha
  have hsum_low : k * Fintype.card V < 3 * ∑ i : Fin k, G.degree (c i.val) := by
    calc k * Fintype.card V = ∑ _i : Fin k, Fintype.card V := by simp
      _ < ∑ i : Fin k, 3 * G.degree (c i.val) := by
          refine Finset.sum_lt_sum (fun i _ ↦ le_of_lt (hdeg (c i.val))) ?_
          exact ⟨⟨0, by omega⟩, Finset.mem_univ _, hdeg (c 0)⟩
      _ = 3 * ∑ i : Fin k, G.degree (c i.val) := by rw [Finset.mul_sum]
  have hsum_high : ∑ i : Fin k, G.degree (c i.val) ≤ 2 * Fintype.card V := by
    have hdeg_eq : ∑ i : Fin k, G.degree (c i.val) =
        ∑ u : V, ∑ i : Fin k, if G.Adj (c i.val) u then 1 else 0 := by
      simpa using sum_mul_degree_eq G (fun i : Fin k ↦ c i.val) (fun _ ↦ 1)
    rw [hdeg_eq]
    calc ∑ u : V, ∑ i : Fin k, (if G.Adj (c i.val) u then 1 else 0)
        = ∑ u : V, (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ ↦ by simp [G.adj_comm]
      _ ≤ ∑ _u : V, 2 := Finset.sum_le_sum fun u _ ↦ hle2 u
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c 0⟩
  have hk_lt : k < 6 := by nlinarith
  have hk_eq : k = 5 := by omega
  subst hk_eq
  exact cycle_five_embedding_of_periodic htf hk_per hc_adj

/-! ### 4. Brandt's 3-Independent-Set Grötzsch-Homomorphism Lemma -/

private def grotzschEdges : List (Fin 11 × Fin 11) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 5), (4, 8),
   (10, 5), (10, 6), (10, 7), (10, 8), (10, 9)]

private lemma grotzschGraph_adj_mem (i j : Fin 11) (hij : grotzschGraph.Adj i j) :
    (i, j) ∈ grotzschEdges ∨ (j, i) ∈ grotzschEdges := by
  revert i j hij; decide

private lemma grotzschHom_of_config {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ u₁ u₂ u₃ w p₂ p₃ q₂ q₃ : V}
    (hv1u2 : G.Adj v₁ u₂) (hv1u3 : G.Adj v₁ u₃) (hv2u1 : G.Adj v₂ u₁) (hv2u3 : G.Adj v₂ u₃)
    (hv3u1 : G.Adj v₃ u₁) (hv3u2 : G.Adj v₃ u₂) (hwu1 : G.Adj w u₁) (hwu2 : G.Adj w u₂)
    (hwu3 : G.Adj w u₃) (hp2v2 : G.Adj p₂ v₂) (hp2u2 : G.Adj p₂ u₂) (hp3v3 : G.Adj p₃ v₃)
    (hp3u3 : G.Adj p₃ u₃) (hp2p3 : G.Adj p₂ p₃) (hq2v1 : G.Adj q₂ v₁) (hq2u1 : G.Adj q₂ u₁)
    (hq2p2 : G.Adj q₂ p₂) (hq3v1 : G.Adj q₃ v₁) (hq3u1 : G.Adj q₃ u₁) (hq3p3 : G.Adj q₃ p₃) :
    Nonempty (grotzschGraph →g G) := by
  let φ : Fin 11 → V := fun i ↦ match i with
    | 0 => u₂ | 1 => v₁ | 2 => u₃ | 3 => p₃ | 4 => p₂
    | 5 => q₂ | 6 => w | 7 => q₃ | 8 => v₂ | 9 => v₃ | 10 => u₁
  have hdir : ∀ i j : Fin 11, (i, j) ∈ grotzschEdges → G.Adj (φ i) (φ j) := by
    intro i j h
    simp only [grotzschEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact hv1u2.symm | exact hv1u3 | exact hp3u3.symm | exact hp2p3.symm | exact hp2u2
      | exact hwu2.symm | exact hv3u2.symm | exact hq2v1.symm | exact hq3v1.symm | exact hwu3.symm
      | exact hv2u3.symm | exact hq3p3.symm | exact hp3v3 | exact hq2p2.symm | exact hp2v2
      | exact hq2u1.symm | exact hwu1.symm | exact hq3u1.symm | exact hv2u1.symm | exact hv3u1.symm
  refine ⟨⟨φ, fun {i j} hij ↦ ?_⟩⟩
  rcases grotzschGraph_adj_mem i j hij with h | h
  · exact hdir i j h
  · exact (hdir j i h).symm

private lemma sum_six_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a₁ a₂ a₃ a₄ a₅ a₆ : V) :
    G.degree a₁ + G.degree a₂ + G.degree a₃ + G.degree a₄ + G.degree a₅ + G.degree a₆ =
      ∑ x : V, ((if G.Adj a₁ x then 1 else 0) + (if G.Adj a₂ x then 1 else 0) +
        (if G.Adj a₃ x then 1 else 0) + (if G.Adj a₄ x then 1 else 0) +
        (if G.Adj a₅ x then 1 else 0) + (if G.Adj a₆ x then 1 else 0)) := by
  simp only [degree_eq_sum_ind, Finset.sum_add_distrib]

private lemma pair_domination_of_six_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    {v₁ v₂ u₁ u₂ : V} (hv1u2 : G.Adj v₁ u₂) (hv2u1 : G.Adj v₂ u₁) :
    (∀ p₁ : V, G.Adj v₁ p₁ → G.Adj u₁ p₁ →
        ∃ p₂ : V, G.Adj v₂ p₂ ∧ G.Adj u₂ p₂ ∧ G.Adj p₁ p₂) ∨
      (∀ p₂ : V, G.Adj v₂ p₂ → G.Adj u₂ p₂ →
        ∃ p₁ : V, G.Adj v₁ p₁ ∧ G.Adj u₁ p₁ ∧ G.Adj p₁ p₂) := by
  by_contra h
  push Not at h
  obtain ⟨⟨p₁, hp1v1, hp1u1, hno1⟩, ⟨p₂, hp2v2, hp2u2, hno2⟩⟩ := h
  have hlow : 2 * Fintype.card V <
      G.degree v₁ + G.degree v₂ + G.degree u₁ + G.degree u₂ + G.degree p₁ + G.degree p₂ := by
    have d1 := hdeg v₁; have d2 := hdeg v₂; have d3 := hdeg u₁
    have d4 := hdeg u₂; have d5 := hdeg p₁; have d6 := hdeg p₂
    omega
  have hhigh : G.degree v₁ + G.degree v₂ + G.degree u₁ + G.degree u₂ + G.degree p₁ + G.degree p₂ ≤
      2 * Fintype.card V := by
    rw [sum_six_degree_eq]
    calc ∑ x : V, ((if G.Adj v₁ x then 1 else 0) + (if G.Adj v₂ x then 1 else 0) +
            (if G.Adj u₁ x then 1 else 0) + (if G.Adj u₂ x then 1 else 0) +
            (if G.Adj p₁ x then 1 else 0) + (if G.Adj p₂ x then 1 else 0))
        ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ ↦ by
          have h1 := adj_ind_add_le_one htf (x := x) hv1u2
          have h2 := adj_ind_add_le_one htf (x := x) hv2u1
          have h3 := adj_ind_add_le_one htf (x := x) hp1v1
          have h4 := adj_ind_add_le_one htf (x := x) hp2v2
          have h5 := adj_ind_add_le_one htf (x := x) hp1u1
          have h6 := adj_ind_add_le_one htf (x := x) hp2u2
          have h7 : (if G.Adj v₁ x then (1 : ℕ) else 0) + (if G.Adj u₁ x then 1 else 0) +
              (if G.Adj p₂ x then 1 else 0) ≤ 2 := by
            split_ifs with ha hb hc
            · exact (hno2 x ha hb hc.symm).elim
            all_goals omega
          have h8 : (if G.Adj v₂ x then (1 : ℕ) else 0) + (if G.Adj u₂ x then 1 else 0) +
              (if G.Adj p₁ x then 1 else 0) ≤ 2 := by
            split_ifs with ha hb hc
            · exact (hno1 x ha hb hc).elim
            all_goals omega
          omega
      _ = 2 * Fintype.card V := by simp [mul_comm]
  omega

/-- **Brandt's `3`-independent-set Grötzsch-homomorphism lemma.** If `G` is a finite maximal
triangle-free graph with `|V| < 3 * deg v` for every vertex `v`, and `v₁, v₂, v₃` are three
pairwise distinct non-adjacent vertices with no common neighbor, then `G` admits a homomorphism
from `SimpleGraph.grotzschGraph`. -/
theorem exists_hom_grotzschGraph_of_no_common_neighbor_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmtf : IsMaximalTriangleFree G)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (ha12 : ¬ G.Adj v₁ v₂) (ha13 : ¬ G.Adj v₁ v₃) (ha23 : ¬ G.Adj v₂ v₃)
    (hno : ∀ x : V, ¬ (G.Adj v₁ x ∧ G.Adj v₂ x ∧ G.Adj v₃ x)) :
    Nonempty (grotzschGraph →g G) := by
  obtain ⟨u₁, hv2u1, hv3u1⟩ := hmtf.2 v₂ v₃ h23 ha23
  obtain ⟨u₂, hv1u2, hv3u2⟩ := hmtf.2 v₁ v₃ h13 ha13
  obtain ⟨u₃, hv1u3, hv2u3⟩ := hmtf.2 v₁ v₂ h12 ha12
  have hna1 : ¬ G.Adj v₁ u₁ := fun h ↦ hno u₁ ⟨h, hv2u1, hv3u1⟩
  have hna2 : ¬ G.Adj v₂ u₂ := fun h ↦ hno u₂ ⟨hv1u2, h, hv3u2⟩
  have hna3 : ¬ G.Adj v₃ u₃ := fun h ↦ hno u₃ ⟨hv1u3, hv2u3, h⟩
  have hne1 : v₁ ≠ u₁ := fun h ↦ ha12 (h ▸ hv2u1.symm)
  have hne2 : v₂ ≠ u₂ := fun h ↦ ha12 (h ▸ hv1u2)
  have hne3 : v₃ ≠ u₃ := fun h ↦ ha13 (h ▸ hv1u3)
  obtain ⟨p₁₀, hp10v, hp10u⟩ := hmtf.2 v₁ u₁ hne1 hna1
  obtain ⟨p₂₀, hp20v, hp20u⟩ := hmtf.2 v₂ u₂ hne2 hna2
  obtain ⟨p₃₀, hp30v, hp30u⟩ := hmtf.2 v₃ u₃ hne3 hna3
  have hw_ex : ∃ w : V, G.Adj u₁ w ∧ G.Adj u₂ w ∧ G.Adj u₃ w := by
    by_contra hnow
    push Not at hnow
    have hlow : 2 * Fintype.card V <
        G.degree v₁ + G.degree v₂ + G.degree v₃ + G.degree u₁ + G.degree u₂ + G.degree u₃ := by
      have d1 := hdeg v₁; have d2 := hdeg v₂; have d3 := hdeg v₃
      have d4 := hdeg u₁; have d5 := hdeg u₂; have d6 := hdeg u₃
      omega
    have hhigh : G.degree v₁ + G.degree v₂ + G.degree v₃ +
        G.degree u₁ + G.degree u₂ + G.degree u₃ ≤ 2 * Fintype.card V := by
      rw [sum_six_degree_eq]
      calc ∑ x : V, ((if G.Adj v₁ x then 1 else 0) + (if G.Adj v₂ x then 1 else 0) +
              (if G.Adj v₃ x then 1 else 0) + (if G.Adj u₁ x then 1 else 0) +
              (if G.Adj u₂ x then 1 else 0) + (if G.Adj u₃ x then 1 else 0))
          ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ ↦ by
            have h1 := adj_ind_add_le_one hmtf.1 (x := x) hv1u2
            have h2 := adj_ind_add_le_one hmtf.1 (x := x) hv1u3
            have h3 := adj_ind_add_le_one hmtf.1 (x := x) hv2u1
            have h4 := adj_ind_add_le_one hmtf.1 (x := x) hv2u3
            have h5 := adj_ind_add_le_one hmtf.1 (x := x) hv3u1
            have h6 := adj_ind_add_le_one hmtf.1 (x := x) hv3u2
            have hv : (if G.Adj v₁ x then (1 : ℕ) else 0) + (if G.Adj v₂ x then 1 else 0) +
                (if G.Adj v₃ x then 1 else 0) ≤ 2 := by
              split_ifs with ha hb hc
              · exact (hno x ⟨ha, hb, hc⟩).elim
              all_goals omega
            have hu : (if G.Adj u₁ x then (1 : ℕ) else 0) + (if G.Adj u₂ x then 1 else 0) +
                (if G.Adj u₃ x then 1 else 0) ≤ 2 := by
              split_ifs with ha hb hc
              · exact (hnow x ha hb hc).elim
              all_goals omega
            omega
        _ = 2 * Fintype.card V := by simp [mul_comm]
    omega
  obtain ⟨w, hwu1, hwu2, hwu3⟩ := hw_ex
  have h12_dom := pair_domination_of_six_degree hmtf.1 hdeg hv1u2 hv2u1
  have h23_dom := pair_domination_of_six_degree hmtf.1 hdeg hv2u3 hv3u2
  have h31_dom := pair_domination_of_six_degree hmtf.1 hdeg hv3u1 hv1u3
  rcases h12_dom with r12 | r21 <;> rcases h23_dom with r23 | r32 <;>
    rcases h31_dom with r31 | r13
  · obtain ⟨p₂, hp2v, hp2u, h12e⟩ := r12 p₁₀ hp10v hp10u
    obtain ⟨p₃, hp3v, hp3u, h23e⟩ := r23 p₂ hp2v hp2u
    obtain ⟨q₃, hq3v, hq3u, h31e⟩ := r31 p₃ hp3v hp3u
    exact grotzschHom_of_config hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp2v.symm hp2u.symm hp3v.symm hp3u.symm h23e hp10v.symm hp10u.symm h12e
      hq3v.symm hq3u.symm h31e.symm
  · obtain ⟨p₂, hp2v, hp2u, h12e⟩ := r12 p₁₀ hp10v hp10u
    obtain ⟨q₁, hq1v, hq1u, h13e⟩ := r13 p₁₀ hp10v hp10u
    obtain ⟨q₂, hq2v, hq2u, h23e⟩ := r23 p₂ hp2v hp2u
    exact grotzschHom_of_config hv3u1 hv3u2 hv1u3 hv1u2 hv2u3 hv2u1 hwu3.symm hwu1.symm hwu2.symm
      hp10v.symm hp10u.symm hp2v.symm hp2u.symm h12e hq1v.symm hq1u.symm h13e
      hq2v.symm hq2u.symm h23e.symm
  · obtain ⟨p₁, hp1v, hp1u, h31e⟩ := r31 p₃₀ hp30v hp30u
    obtain ⟨q₃, hq3v, hq3u, h32e⟩ := r32 p₃₀ hp30v hp30u
    obtain ⟨q₁, hq1v, hq1u, h12e⟩ := r12 p₁ hp1v hp1u
    exact grotzschHom_of_config hv2u3 hv2u1 hv3u2 hv3u1 hv1u2 hv1u3 hwu2.symm hwu3.symm hwu1.symm
      hp30v.symm hp30u.symm hp1v.symm hp1u.symm h31e hq3v.symm hq3u.symm h32e
      hq1v.symm hq1u.symm h12e.symm
  · obtain ⟨p₃, hp3v, hp3u, h13e⟩ := r13 p₁₀ hp10v hp10u
    obtain ⟨q₁, hq1v, hq1u, h12e⟩ := r12 p₁₀ hp10v hp10u
    obtain ⟨q₃, hq3v, hq3u, h32e⟩ := r32 p₃ hp3v hp3u
    exact grotzschHom_of_config hv2u1 hv2u3 hv1u2 hv1u3 hv3u2 hv3u1 hwu2.symm hwu1.symm hwu3.symm
      hp10v.symm hp10u.symm hp3v.symm hp3u.symm h13e.symm hq1v.symm hq1u.symm h12e.symm
      hq3v.symm hq3u.symm h32e
  · obtain ⟨p₃, hp3v, hp3u, h23e⟩ := r23 p₂₀ hp20v hp20u
    obtain ⟨q₂, hq2v, hq2u, h21e⟩ := r21 p₂₀ hp20v hp20u
    obtain ⟨q₃, hq3v, hq3u, h31e⟩ := r31 p₃ hp3v hp3u
    exact grotzschHom_of_config hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp20v.symm hp20u.symm hp3v.symm hp3u.symm h23e hq2v.symm hq2u.symm h21e
      hq3v.symm hq3u.symm h31e.symm
  · obtain ⟨p₁, hp1v, hp1u, h21e⟩ := r21 p₂₀ hp20v hp20u
    obtain ⟨q₂, hq2v, hq2u, h23e⟩ := r23 p₂₀ hp20v hp20u
    obtain ⟨q₁, hq1v, hq1u, h13e⟩ := r13 p₁ hp1v hp1u
    exact grotzschHom_of_config hv3u2 hv3u1 hv2u3 hv2u1 hv1u3 hv1u2 hwu3.symm hwu2.symm hwu1.symm
      hp20v.symm hp20u.symm hp1v.symm hp1u.symm h21e.symm hq2v.symm hq2u.symm h23e.symm
      hq1v.symm hq1u.symm h13e
  · obtain ⟨p₂, hp2v, hp2u, h32e⟩ := r32 p₃₀ hp30v hp30u
    obtain ⟨q₃, hq3v, hq3u, h31e⟩ := r31 p₃₀ hp30v hp30u
    obtain ⟨q₂, hq2v, hq2u, h21e⟩ := r21 p₂ hp2v hp2u
    exact grotzschHom_of_config hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp2v.symm hp2u.symm hp30v.symm hp30u.symm h32e hq2v.symm hq2u.symm h21e
      hq3v.symm hq3u.symm h31e.symm
  · obtain ⟨p₃, hp3v, hp3u, h13e⟩ := r13 p₁₀ hp10v hp10u
    obtain ⟨p₂, hp2v, hp2u, h32e⟩ := r32 p₃ hp3v hp3u
    obtain ⟨q₂, hq2v, hq2u, h21e⟩ := r21 p₂ hp2v hp2u
    exact grotzschHom_of_config hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp2v.symm hp2u.symm hp3v.symm hp3u.symm h32e hq2v.symm hq2u.symm h21e
      hp10v.symm hp10u.symm h13e.symm

end PaperLib.SimpleGraph
