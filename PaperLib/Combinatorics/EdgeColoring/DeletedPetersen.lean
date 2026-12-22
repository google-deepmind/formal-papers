module

public import PaperLib.Combinatorics.EdgeColoring.Criticality
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

import PaperLib.Combinatorics.EdgeColoring.Multifan

/-!
# The Deleted-Vertex Petersen Graph $P^*$

Constructs the $9$-vertex deleted-vertex Petersen graph `SimpleGraph.deletedPetersenGraph` ($P^*$)
on the Kneser carrier `SimpleGraph.DeletedPetersenVert` of $2$-element subsets of `Fin 5` distinct
from `{3, 4}`, establishes its explicit graph isomorphism with `SimpleGraph.petersenGraph` minus one
vertex, proves that $P^*$ is connected, non-overfull, Class $2$ (`χ'(P^*) = 4`), and `Δ`-critical
(`Δ(P^*) = 3`), and exhibits the explicit proper `3`-edge-coloring of $P^* - e$ and $4$-vertex
non-elementary Kierstead path witnessing sharpness of both parts of the four-vertex Kierstead path
theorem.

## Main declarations

- `SimpleGraph.DeletedPetersenVert`, `SimpleGraph.deletedPetersenGraph`,
  `SimpleGraph.deletedPetersenGraph_adj`, `SimpleGraph.deletedPetersenGraphIsoInducePetersenGraph`:
  the $9$-vertex Kneser carrier, adjacency by set disjointness, and explicit isomorphism with
  `petersenGraph.induce {w : Fin 5 × Bool | w ≠ (1, true)}`.
- `SimpleGraph.deletedPetersenX0`..`SimpleGraph.deletedPetersenX5`,
  `SimpleGraph.deletedPetersenA1`..`SimpleGraph.deletedPetersenA3`: the six degree-$3$ cycle
  vertices and three degree-$2$ vertices of $P^*$.
- `SimpleGraph.card_deletedPetersenVert`, `SimpleGraph.card_edgeFinset_deletedPetersenGraph`,
  `SimpleGraph.maxDegree_deletedPetersenGraph`, `SimpleGraph.not_isOverfull_deletedPetersenGraph`,
  `SimpleGraph.connected_deletedPetersenGraph`: basic invariants ($|V(P^*)| = 9$, $|E(P^*)| = 12$,
  $\Delta(P^*) = 3$, non-overfullness, and connectivity).
- `SimpleGraph.isClassTwo_deletedPetersenGraph`, `SimpleGraph.chromaticIndex_deletedPetersenGraph`:
  algebraic proof via the Parity Lemma and $6$-cycle matching parity that $P^*$ is of Class $2$ with
  $\chi'(P^*) = 4$.
- `SimpleGraph.deletedPetersenSpokeEdge`, `SimpleGraph.deletedPetersenSpokeColoring`,
  `SimpleGraph.isProperEdgeColoring_deletedPetersenSpokeColoring`,
  `SimpleGraph.deletedPetersenSpokeMaxColoring`,
  `SimpleGraph.isProperEdgeColoring_deletedPetersenSpokeMaxColoring`,
  `SimpleGraph.deletedPetersenAut`, `SimpleGraph.isDeltaCritical_deletedPetersenGraph`: explicit
  proper edge coloring on $P^* - \{a_2, x_0\}$, Kneser automorphisms, and $\Delta$-criticality of
  $P^*$.
- `SimpleGraph.nodup_deletedPetersenKiersteadList`,
  `SimpleGraph.exists_get_x0_x1_mem_missingColorSet_deletedPetersenSpokeColoring`,
  `SimpleGraph.exists_get_x1_a3_mem_missingColorSet_deletedPetersenSpokeColoring`,
  `SimpleGraph.nonempty_inter_missingColorSet_deletedPetersenSpokeColoring`,
  `SimpleGraph.not_isElementary_deletedPetersenSpokeColoring`, and their
  `Fin deletedPetersenGraph.maxDegree` counterparts: $4$-vertex Kierstead sharpness witness data
  along `(deletedPetersenA2, deletedPetersenX0, deletedPetersenX1, deletedPetersenA3)`.

## References

* Yan Cao, Guantao Chen, Songling Shan, *An improvement to the vertex-splitting conjecture*,
  arXiv:2103.05171 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Kneser carrier, graph definition, and named vertices -/

/-- The vertex type of the deleted-vertex Petersen graph $P^*$, consisting of all $2$-element
subsets of `Fin 5` distinct from `{3, 4}`. -/
def DeletedPetersenVert : Type :=
  {S : Finset (Fin 5) // S.card = 2 ∧ S ≠ ({3, 4} : Finset (Fin 5))}

lemma deletedPetersenVert_def :
    DeletedPetersenVert = {S : Finset (Fin 5) // S.card = 2 ∧ S ≠ ({3, 4} : Finset (Fin 5))} := rfl

/-- Decidable equality on `SimpleGraph.DeletedPetersenVert`. -/
instance instDecidableEqDeletedPetersenVert : DecidableEq DeletedPetersenVert :=
  inferInstanceAs (DecidableEq {S : Finset (Fin 5) // S.card = 2 ∧ S ≠ ({3, 4} : Finset (Fin 5))})

/-- Finite-type instance on `SimpleGraph.DeletedPetersenVert`. -/
instance instFintypeDeletedPetersenVert : Fintype DeletedPetersenVert :=
  inferInstanceAs (Fintype {S : Finset (Fin 5) // S.card = 2 ∧ S ≠ ({3, 4} : Finset (Fin 5))})

@[ext] theorem DeletedPetersenVert.ext {u v : DeletedPetersenVert} (h : u.val = v.val) : u = v :=
  Subtype.ext h

/-- The *deleted-vertex Petersen graph* $P^*$ on `DeletedPetersenVert`, in which two vertices are
adjacent if and only if their underlying $2$-element subsets of `Fin 5` are disjoint. -/
def deletedPetersenGraph : SimpleGraph DeletedPetersenVert where
  Adj u v := Disjoint u.val v.val
  symm := ⟨fun {_ _} h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    have hemp : u.val = ∅ := disjoint_self.mp h
    have hcard := u.property.1; rw [hemp] at hcard; exact absurd hcard (by decide)⟩

lemma deletedPetersenGraph_def (u v : DeletedPetersenVert) :
    deletedPetersenGraph.Adj u v = Disjoint u.val v.val := rfl

@[simp, grind =] theorem deletedPetersenGraph_adj {u v : DeletedPetersenVert} :
    deletedPetersenGraph.Adj u v ↔ Disjoint u.val v.val := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.deletedPetersenGraph`. -/
instance instDecidableRelDeletedPetersenGraphAdj : DecidableRel deletedPetersenGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (Disjoint u.val v.val))

/-- Cycle vertex `x₀ = {0, 3}` (matching `{1, 4}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenX0 : DeletedPetersenVert := ⟨{0, 3}, by decide⟩

lemma deletedPetersenX0_def : deletedPetersenX0 = ⟨{0, 3}, by decide⟩ := rfl

@[simp] theorem deletedPetersenX0_val : deletedPetersenX0.val = {0, 3} := rfl

/-- Nonemptiness of `SimpleGraph.DeletedPetersenVert`. -/
instance instNonemptyDeletedPetersenVert : Nonempty DeletedPetersenVert := ⟨deletedPetersenX0⟩

/-- Cycle vertex `x₁ = {1, 4}` (matching `{2, 5}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenX1 : DeletedPetersenVert := ⟨{1, 4}, by decide⟩

lemma deletedPetersenX1_def : deletedPetersenX1 = ⟨{1, 4}, by decide⟩ := rfl

@[simp] theorem deletedPetersenX1_val : deletedPetersenX1.val = {1, 4} := rfl

/-- Cycle vertex `x₂ = {2, 3}` (matching `{3, 4}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenX2 : DeletedPetersenVert := ⟨{2, 3}, by decide⟩

lemma deletedPetersenX2_def : deletedPetersenX2 = ⟨{2, 3}, by decide⟩ := rfl

@[simp] theorem deletedPetersenX2_val : deletedPetersenX2.val = {2, 3} := rfl

/-- Cycle vertex `x₃ = {0, 4}` (matching `{1, 5}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenX3 : DeletedPetersenVert := ⟨{0, 4}, by decide⟩

lemma deletedPetersenX3_def : deletedPetersenX3 = ⟨{0, 4}, by decide⟩ := rfl

@[simp] theorem deletedPetersenX3_val : deletedPetersenX3.val = {0, 4} := rfl

/-- Cycle vertex `x₄ = {1, 3}` (matching `{2, 4}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenX4 : DeletedPetersenVert := ⟨{1, 3}, by decide⟩

lemma deletedPetersenX4_def : deletedPetersenX4 = ⟨{1, 3}, by decide⟩ := rfl

@[simp] theorem deletedPetersenX4_val : deletedPetersenX4.val = {1, 3} := rfl

/-- Cycle vertex `x₅ = {2, 4}` (matching `{3, 5}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenX5 : DeletedPetersenVert := ⟨{2, 4}, by decide⟩

lemma deletedPetersenX5_def : deletedPetersenX5 = ⟨{2, 4}, by decide⟩ := rfl

@[simp] theorem deletedPetersenX5_val : deletedPetersenX5.val = {2, 4} := rfl

/-- Degree-$2$ vertex `a₁ = {0, 1}` (matching `{1, 2}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenA1 : DeletedPetersenVert := ⟨{0, 1}, by decide⟩

lemma deletedPetersenA1_def : deletedPetersenA1 = ⟨{0, 1}, by decide⟩ := rfl

@[simp] theorem deletedPetersenA1_val : deletedPetersenA1.val = {0, 1} := rfl

/-- Degree-$2$ vertex `a₂ = {1, 2}` (matching `{2, 3}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenA2 : DeletedPetersenVert := ⟨{1, 2}, by decide⟩

lemma deletedPetersenA2_def : deletedPetersenA2 = ⟨{1, 2}, by decide⟩ := rfl

@[simp] theorem deletedPetersenA2_val : deletedPetersenA2.val = {1, 2} := rfl

/-- Degree-$2$ vertex `a₃ = {0, 2}` (matching `{1, 3}` in $1$-indexed notation) of $P^*$. -/
def deletedPetersenA3 : DeletedPetersenVert := ⟨{0, 2}, by decide⟩

lemma deletedPetersenA3_def : deletedPetersenA3 = ⟨{0, 2}, by decide⟩ := rfl

@[simp] theorem deletedPetersenA3_val : deletedPetersenA3.val = {0, 2} := rfl

private lemma finset_fin5_card_two_cases (S : Finset (Fin 5))
    (h : S.card = 2 ∧ S ≠ ({3, 4} : Finset (Fin 5))) :
    S = {0, 3} ∨ S = {1, 4} ∨ S = {2, 3} ∨ S = {0, 4} ∨ S = {1, 3} ∨ S = {2, 4} ∨
      S = {0, 1} ∨ S = {1, 2} ∨ S = {0, 2} := by
  revert S h; decide

/-- Every vertex of `DeletedPetersenVert` is one of `deletedPetersenX0`..`deletedPetersenX5` or
`deletedPetersenA1`..`deletedPetersenA3`. -/
theorem eq_of_deletedPetersenVert (v : DeletedPetersenVert) :
    v = deletedPetersenX0 ∨ v = deletedPetersenX1 ∨ v = deletedPetersenX2 ∨
      v = deletedPetersenX3 ∨ v = deletedPetersenX4 ∨ v = deletedPetersenX5 ∨
      v = deletedPetersenA1 ∨ v = deletedPetersenA2 ∨ v = deletedPetersenA3 := by
  rcases finset_fin5_card_two_cases v.val v.property with h | h | h | h | h | h | h | h | h <;>
    simp [DeletedPetersenVert.ext_iff, h]

/-- Explicit graph isomorphism identifying `SimpleGraph.deletedPetersenGraph` ($P^*$) with the
induced subgraph of `SimpleGraph.petersenGraph` obtained by deleting vertex `(1, true)`. -/
def deletedPetersenGraphIsoInducePetersenGraph :
    deletedPetersenGraph ≃g petersenGraph.induce {w : Fin 5 × Bool | w ≠ (1, true)} where
  toFun u :=
    if u.val = {1, 4} then ⟨(0, false), by decide⟩
    else if u.val = {0, 2} then ⟨(1, false), by decide⟩
    else if u.val = {1, 3} then ⟨(2, false), by decide⟩
    else if u.val = {2, 4} then ⟨(3, false), by decide⟩
    else if u.val = {0, 3} then ⟨(4, false), by decide⟩
    else if u.val = {2, 3} then ⟨(0, true), by decide⟩
    else if u.val = {0, 4} then ⟨(2, true), by decide⟩
    else if u.val = {0, 1} then ⟨(3, true), by decide⟩
    else ⟨(4, true), by decide⟩
  invFun w :=
    match w.val, w.property with
    | (i, false), _ => ⟨{i + 1, i + 4}, by fin_cases i <;> decide⟩
    | (i, true), hw =>
      ⟨{i + 2, i + 3}, by fin_cases i <;> first | exact absurd rfl hw | decide⟩
  left_inv u := by
    rcases eq_of_deletedPetersenVert u with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  right_inv w := by
    rcases w with ⟨⟨i, b⟩, hw⟩
    fin_cases i <;> cases b <;> decide +revert
  map_rel_iff' {u v} := by
    rcases eq_of_deletedPetersenVert u with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_of_deletedPetersenVert v with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-! ### Basic invariants: order, size, degrees, non-overfullness, and connectivity -/

private def allDeletedPetersenList : List DeletedPetersenVert :=
  [deletedPetersenX0, deletedPetersenX1, deletedPetersenX2, deletedPetersenX3,
   deletedPetersenX4, deletedPetersenX5, deletedPetersenA1, deletedPetersenA2,
   deletedPetersenA3]

private lemma nodup_allDeletedPetersenList : allDeletedPetersenList.Nodup := by decide

private lemma univ_deletedPetersenVert :
    (Finset.univ : Finset DeletedPetersenVert) = allDeletedPetersenList.toFinset := by
  ext v
  simp only [Finset.mem_univ, List.mem_toFinset, allDeletedPetersenList, List.mem_cons,
    List.not_mem_nil, or_false, true_iff]
  exact eq_of_deletedPetersenVert v

/-- The deleted-vertex Petersen graph $P^*$ has exactly $9$ vertices. -/
theorem card_deletedPetersenVert : Fintype.card DeletedPetersenVert = 9 := by
  rw [← Finset.card_univ, univ_deletedPetersenVert,
    List.toFinset_card_of_nodup nodup_allDeletedPetersenList]; rfl

private def cycVert : Fin 6 → DeletedPetersenVert
  | 0 => deletedPetersenX0 | 1 => deletedPetersenX1 | 2 => deletedPetersenX2
  | 3 => deletedPetersenX3 | 4 => deletedPetersenX4 | 5 => deletedPetersenX5

private def spokeVert : Fin 6 → DeletedPetersenVert
  | 0 | 3 => deletedPetersenA2
  | 1 | 4 => deletedPetersenA3
  | 2 | 5 => deletedPetersenA1

private lemma spokeVert_add_three (i : Fin 6) : spokeVert (i + 3) = spokeVert i := by
  fin_cases i <;> rfl

private lemma cycVert_injective : Function.Injective cycVert := by decide

private lemma cycVert_ne_spokeVert (i j : Fin 6) : cycVert i ≠ spokeVert j := by revert i j; decide

private lemma fin6_add_five_add_one (j : Fin 6) : (j + 5) + 1 = j := by revert j; decide

private lemma fin6_add_one_add_three (k : Fin 6) : (k + 1) + 3 = k + 4 := by revert k; decide

private lemma fin6_add_two_add_three (k : Fin 6) : (k + 2) + 3 = k + 5 := by revert k; decide

private lemma fin6_add_one_add_five (k : Fin 6) : (k + 1) + 5 = k := by revert k; decide

private lemma fin6_add_three_add_five (k : Fin 6) : (k + 3) + 5 = k + 2 := by revert k; decide

private lemma fin6_add_four_add_five (k : Fin 6) : (k + 4) + 5 = k + 3 := by revert k; decide

private lemma fin6_ne_add_one_add_one (j : Fin 6) : j ≠ (j + 1) + 1 := by revert j; decide

private lemma adj_cycVert_iff (i : Fin 6) (w : DeletedPetersenVert) :
    deletedPetersenGraph.Adj (cycVert i) w ↔
      w = cycVert (i + 5) ∨ w = cycVert (i + 1) ∨ w = spokeVert i := by
  rcases eq_of_deletedPetersenVert w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (revert i; decide)

private lemma adj_spokeVert_iff (k : Fin 6) (w : DeletedPetersenVert) :
    deletedPetersenGraph.Adj (spokeVert k) w ↔ w = cycVert k ∨ w = cycVert (k + 3) := by
  rcases eq_of_deletedPetersenVert w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (revert k; decide)

private lemma cycVert_adj_succ (i : Fin 6) :
    deletedPetersenGraph.Adj (cycVert i) (cycVert (i + 1)) :=
  (adj_cycVert_iff i (cycVert (i + 1))).mpr (Or.inr (Or.inl rfl))

private lemma cycVert_adj_spokeVert (i : Fin 6) :
    deletedPetersenGraph.Adj (cycVert i) (spokeVert i) :=
  (adj_cycVert_iff i (spokeVert i)).mpr (Or.inr (Or.inr rfl))

private lemma degree_cycVert (i : Fin 6) : deletedPetersenGraph.degree (cycVert i) = 3 := by
  rw [← deletedPetersenGraph.card_neighborFinset_eq_degree]
  have hset : deletedPetersenGraph.neighborFinset (cycVert i) =
      {cycVert (i + 5), cycVert (i + 1), spokeVert i} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact adj_cycVert_iff i w
  have h12 : cycVert (i + 5) ≠ cycVert (i + 1) := fun h ↦ by
    have heq := cycVert_injective h; revert i heq; decide
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [cycVert_ne_spokeVert]
  · simp [h12, cycVert_ne_spokeVert]

private lemma degree_spokeVert (k : Fin 6) : deletedPetersenGraph.degree (spokeVert k) = 2 := by
  rw [← deletedPetersenGraph.card_neighborFinset_eq_degree]
  have hset : deletedPetersenGraph.neighborFinset (spokeVert k) = {cycVert k, cycVert (k + 3)} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact adj_spokeVert_iff k w
  have hne : cycVert k ≠ cycVert (k + 3) := fun h ↦ by
    have heq := cycVert_injective h; revert k heq; decide
  rw [hset, Finset.card_pair hne]

/-- Vertex `deletedPetersenX0` has degree $3$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_x0 :
    deletedPetersenGraph.degree deletedPetersenX0 = 3 := degree_cycVert 0

/-- Vertex `deletedPetersenX1` has degree $3$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_x1 :
    deletedPetersenGraph.degree deletedPetersenX1 = 3 := degree_cycVert 1

/-- Vertex `deletedPetersenX2` has degree $3$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_x2 :
    deletedPetersenGraph.degree deletedPetersenX2 = 3 := degree_cycVert 2

/-- Vertex `deletedPetersenX3` has degree $3$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_x3 :
    deletedPetersenGraph.degree deletedPetersenX3 = 3 := degree_cycVert 3

/-- Vertex `deletedPetersenX4` has degree $3$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_x4 :
    deletedPetersenGraph.degree deletedPetersenX4 = 3 := degree_cycVert 4

/-- Vertex `deletedPetersenX5` has degree $3$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_x5 :
    deletedPetersenGraph.degree deletedPetersenX5 = 3 := degree_cycVert 5

/-- Vertex `deletedPetersenA1` has degree $2$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_a1 :
    deletedPetersenGraph.degree deletedPetersenA1 = 2 := degree_spokeVert 2

/-- Vertex `deletedPetersenA2` has degree $2$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_a2 :
    deletedPetersenGraph.degree deletedPetersenA2 = 2 := degree_spokeVert 0

/-- Vertex `deletedPetersenA3` has degree $2$ in `deletedPetersenGraph`. -/
@[simp] theorem degree_deletedPetersenGraph_a3 :
    deletedPetersenGraph.degree deletedPetersenA3 = 2 := degree_spokeVert 1

/-- The deleted-vertex Petersen graph $P^*$ has exactly $12$ edges. -/
theorem card_edgeFinset_deletedPetersenGraph : deletedPetersenGraph.edgeFinset.card = 12 := by
  have hsum := deletedPetersenGraph.sum_degrees_eq_twice_card_edges
  rw [univ_deletedPetersenVert, List.sum_toFinset _ nodup_allDeletedPetersenList] at hsum
  simp only [allDeletedPetersenList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    degree_deletedPetersenGraph_x0, degree_deletedPetersenGraph_x1,
    degree_deletedPetersenGraph_x2, degree_deletedPetersenGraph_x3,
    degree_deletedPetersenGraph_x4, degree_deletedPetersenGraph_x5,
    degree_deletedPetersenGraph_a1, degree_deletedPetersenGraph_a2,
    degree_deletedPetersenGraph_a3] at hsum
  omega

/-- The deleted-vertex Petersen graph $P^*$ has maximum degree $\Delta(P^*) = 3$. -/
theorem maxDegree_deletedPetersenGraph : deletedPetersenGraph.maxDegree = 3 := by
  refine le_antisymm (deletedPetersenGraph.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_) ?_
  · rcases eq_of_deletedPetersenVert v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · simpa using deletedPetersenGraph.degree_le_maxDegree deletedPetersenX0

/-- The deleted-vertex Petersen graph $P^*$ is not overfull
($|E(P^*)| = 12 = 3 \cdot \lfloor 9 / 2 \rfloor$). -/
theorem not_isOverfull_deletedPetersenGraph : ¬ deletedPetersenGraph.IsOverfull := by
  rw [isOverfull_iff, maxDegree_deletedPetersenGraph, card_deletedPetersenVert,
    card_edgeFinset_deletedPetersenGraph]; omega

/-- Adjacency `deletedPetersenGraph.Adj deletedPetersenA2 deletedPetersenX0`. -/
theorem deletedPetersenGraph_adj_a2_x0 :
    deletedPetersenGraph.Adj deletedPetersenA2 deletedPetersenX0 := (cycVert_adj_spokeVert 0).symm

/-- Adjacency `deletedPetersenGraph.Adj deletedPetersenX0 deletedPetersenX1`. -/
theorem deletedPetersenGraph_adj_x0_x1 :
    deletedPetersenGraph.Adj deletedPetersenX0 deletedPetersenX1 := cycVert_adj_succ 0

/-- Adjacency `deletedPetersenGraph.Adj deletedPetersenX1 deletedPetersenA3`. -/
theorem deletedPetersenGraph_adj_x1_a3 :
    deletedPetersenGraph.Adj deletedPetersenX1 deletedPetersenA3 := cycVert_adj_spokeVert 1

/-- The deleted-vertex Petersen graph $P^*$ is connected. -/
theorem connected_deletedPetersenGraph : deletedPetersenGraph.Connected := by
  refine Connected.mk fun u w ↦ ?_
  have hr : ∀ z : DeletedPetersenVert, deletedPetersenGraph.Reachable deletedPetersenX0 z := by
    intro z
    have hr0 : deletedPetersenGraph.Reachable deletedPetersenX0 deletedPetersenX0 := .refl _
    have hr1 := (cycVert_adj_succ 0).reachable
    have hr2 := hr1.trans (cycVert_adj_succ 1).reachable
    have hr3 := hr2.trans (cycVert_adj_succ 2).reachable
    have hr4 := hr3.trans (cycVert_adj_succ 3).reachable
    have hr5 := hr4.trans (cycVert_adj_succ 4).reachable
    rcases eq_of_deletedPetersenVert z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hr0, hr1, hr2, hr3, hr4, hr5, hr2.trans (cycVert_adj_spokeVert 2).reachable,
      (cycVert_adj_spokeVert 0).reachable, hr1.trans (cycVert_adj_spokeVert 1).reachable]
  exact (hr u).symm.trans (hr w)

/-! ### Algebraic Class 2 proof via the Parity Lemma and $6$-cycle matching parity -/

section ClassTwo

private lemma get_congr {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K)
    {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ := by subst hu; subst hv; rfl

private lemma missingColorSet_cycVert_eq_empty {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)}
    (hψ : deletedPetersenGraph.IsProperEdgeColoring ψ) (i : Fin 6) :
    ψ.missingColorSet (cycVert i) = ∅ := by
  have hnc := hψ.ncard_missingColorSet_eq (cycVert i); rw [degree_cycVert i] at hnc
  exact (Set.ncard_eq_zero (s := ψ.missingColorSet (cycVert i))).mp (by omega)

private lemma exists_spoke_color_of_notMem_missingColorSet
    {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)} {k : Fin 6} {α : Fin 3}
    (hnot : α ∉ ψ.missingColorSet (spokeVert k)) :
    ψ.get (spokeVert k) (cycVert k) ((adj_spokeVert_iff k _).mpr (Or.inl rfl)) = α ∨
      ψ.get (spokeVert k) (cycVert (k + 3)) ((adj_spokeVert_iff k _).mpr (Or.inr rfl)) = α := by
  rw [EdgeLabeling.mem_missingColorSet_iff, Classical.not_not,
    EdgeLabeling.mem_incidentColorSet_iff] at hnot
  obtain ⟨u, hu, hcol⟩ := hnot
  rcases (adj_spokeVert_iff k u).mp hu with rfl | rfl
  exacts [Or.inl hcol, Or.inr hcol]

private lemma cycVert_incident_color_cases {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)}
    (hψ : deletedPetersenGraph.IsProperEdgeColoring ψ) (j : Fin 6) (α : Fin 3) :
    ψ.get (cycVert (j + 5)) (cycVert ((j + 5) + 1)) (cycVert_adj_succ (j + 5)) = α ∨
      ψ.get (cycVert j) (cycVert (j + 1)) (cycVert_adj_succ j) = α ∨
      ψ.get (spokeVert j) (cycVert j) ((cycVert_adj_spokeVert j).symm) = α := by
  have hnot : α ∉ ψ.missingColorSet (cycVert j) := by
    rw [missingColorSet_cycVert_eq_empty hψ j]; exact Set.notMem_empty α
  rw [EdgeLabeling.mem_missingColorSet_iff, Classical.not_not,
    EdgeLabeling.mem_incidentColorSet_iff] at hnot
  obtain ⟨u, hu, hcol⟩ := hnot
  rcases (adj_cycVert_iff j u).mp hu with rfl | rfl | rfl
  · refine Or.inl ?_; rw [← hcol, EdgeLabeling.get_comm]
    exact get_congr ψ (congrArg cycVert (fin6_add_five_add_one j)) rfl
      (cycVert_adj_succ (j + 5)).symm hu
  · exact Or.inr (Or.inl hcol)
  · refine Or.inr (Or.inr ?_); rw [← hcol, EdgeLabeling.get_comm]

private lemma no_cyc_color_of_spoke_color {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)}
    (hψ : deletedPetersenGraph.IsProperEdgeColoring ψ) {j : Fin 6} {α : Fin 3}
    (hsp : ψ.get (spokeVert j) (cycVert j) ((cycVert_adj_spokeVert j).symm) = α) :
    ψ.get (cycVert j) (cycVert (j + 1)) (cycVert_adj_succ j) ≠ α ∧
      ψ.get (cycVert (j + 5)) (cycVert ((j + 5) + 1)) (cycVert_adj_succ (j + 5)) ≠ α := by
  have hproper := isProperEdgeColoring_iff_forall_adj.mp hψ
  have hsp' : ψ.get (cycVert j) (spokeVert j) (cycVert_adj_spokeVert j) = α := by
    rw [EdgeLabeling.get_comm]; exact hsp
  refine ⟨fun hc ↦ cycVert_ne_spokeVert (j + 1) j
    (hproper (cycVert j) (cycVert (j + 1)) (spokeVert j) _ _ (hc.trans hsp'.symm)), fun hc ↦ ?_⟩
  have hadj_j5 : deletedPetersenGraph.Adj (cycVert j) (cycVert (j + 5)) :=
    (adj_cycVert_iff j (cycVert (j + 5))).mpr (Or.inl rfl)
  have hc' : ψ.get (cycVert j) (cycVert (j + 5)) hadj_j5 = α := by
    rw [EdgeLabeling.get_comm, get_congr ψ rfl (congrArg cycVert (fin6_add_five_add_one j).symm)
      hadj_j5.symm (cycVert_adj_succ (j + 5))]
    exact hc
  exact cycVert_ne_spokeVert (j + 5) j
    (hproper (cycVert j) (cycVert (j + 5)) (spokeVert j) _ _ (hc'.trans hsp'.symm))

private lemma ne_succ_cyc_color_of_cyc_color {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)}
    (hψ : deletedPetersenGraph.IsProperEdgeColoring ψ) {j : Fin 6} {α : Fin 3}
    (hc1 : ψ.get (cycVert j) (cycVert (j + 1)) (cycVert_adj_succ j) = α) :
    ψ.get (cycVert (j + 1)) (cycVert ((j + 1) + 1)) (cycVert_adj_succ (j + 1)) ≠ α := by
  intro hc2
  have hc1' : ψ.get (cycVert (j + 1)) (cycVert j) (cycVert_adj_succ j).symm = α := by
    rw [EdgeLabeling.get_comm]; exact hc1
  exact fin6_ne_add_one_add_one j (cycVert_injective (isProperEdgeColoring_iff_forall_adj.mp hψ
    (cycVert (j + 1)) (cycVert j) (cycVert ((j + 1) + 1)) _ _ (hc1'.trans hc2.symm)))

private def cycEdgeInd (ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)) (α : Fin 3)
    (i : Fin 6) : ℕ :=
  if ψ.get (cycVert i) (cycVert (i + 1)) (cycVert_adj_succ i) = α then 1 else 0

private lemma cycEdgeInd_eq_one {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)} {α : Fin 3}
    {i : Fin 6} (h : ψ.get (cycVert i) (cycVert (i + 1)) (cycVert_adj_succ i) = α) :
    cycEdgeInd ψ α i = 1 := by simp [cycEdgeInd, h]

private lemma cycEdgeInd_eq_zero {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)} {α : Fin 3}
    {i : Fin 6} (h : ψ.get (cycVert i) (cycVert (i + 1)) (cycVert_adj_succ i) ≠ α) :
    cycEdgeInd ψ α i = 0 := by simp [cycEdgeInd, h]

private lemma even_sum_cycEdgeInd_of_spoke_missing
    {ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)}
    (hψ : deletedPetersenGraph.IsProperEdgeColoring ψ) {k : Fin 6} {α : Fin 3}
    (hm0 : α ∈ ψ.missingColorSet (spokeVert k))
    (hm1 : α ∉ ψ.missingColorSet (spokeVert (k + 1)))
    (hm2 : α ∉ ψ.missingColorSet (spokeVert (k + 2))) :
    (cycEdgeInd ψ α 0 + cycEdgeInd ψ α 2 + cycEdgeInd ψ α 4) % 2 = 0 := by
  have hsp_k : ψ.get (spokeVert k) (cycVert k) ((cycVert_adj_spokeVert k).symm) ≠ α := fun hc ↦
    EdgeLabeling.mem_missingColorSet_iff.mp hm0
      (hc ▸ ψ.mem_incidentColorSet_of_adj (cycVert_adj_spokeVert k).symm)
  have hsp_k3 : ψ.get (spokeVert (k + 3)) (cycVert (k + 3))
      ((cycVert_adj_spokeVert (k + 3)).symm) ≠ α := fun hc ↦ by
    have hmem : α ∈ ψ.incidentColorSet (spokeVert (k + 3)) :=
      hc ▸ ψ.mem_incidentColorSet_of_adj (cycVert_adj_spokeVert (k + 3)).symm
    rw [spokeVert_add_three k] at hmem; exact EdgeLabeling.mem_missingColorSet_iff.mp hm0 hmem
  have hk13 := fin6_add_one_add_three k; have hk23 := fin6_add_two_add_three k
  have hk15 := fin6_add_one_add_five k; have hk35 := fin6_add_three_add_five k
  have hk45 := fin6_add_four_add_five k
  rcases exists_spoke_color_of_notMem_missingColorSet hm1 with hsp1 | hsp4 <;>
    rcases exists_spoke_color_of_notMem_missingColorSet hm2 with hsp2 | hsp5
  · obtain ⟨hne_k1, hne_k0'⟩ := no_cyc_color_of_spoke_color hψ hsp1
    obtain ⟨hne_k2, _⟩ := no_cyc_color_of_spoke_color hψ hsp2
    have hne_k0 : ψ.get (cycVert k) (cycVert (k + 1)) (cycVert_adj_succ k) ≠ α := by
      rwa [get_congr ψ (congrArg cycVert hk15.symm) (congrArg (fun x ↦ cycVert (x + 1)) hk15.symm)
        (cycVert_adj_succ k) (cycVert_adj_succ ((k + 1) + 5))]
    have hc_k5 : ψ.get (cycVert (k + 5)) (cycVert ((k + 5) + 1)) (cycVert_adj_succ (k + 5)) = α :=
      (cycVert_incident_color_cases hψ k α).elim id
        (fun h ↦ h.elim (fun hc ↦ False.elim (hne_k0 hc)) (fun hc ↦ False.elim (hsp_k hc)))
    have hc_k3 : ψ.get (cycVert (k + 3)) (cycVert ((k + 3) + 1)) (cycVert_adj_succ (k + 3)) = α :=
      (cycVert_incident_color_cases hψ (k + 3) α).elim
        (fun hc ↦ False.elim <| hne_k2 <| by
          rwa [get_congr ψ (congrArg cycVert hk35) (congrArg (fun x ↦ cycVert (x + 1)) hk35)
            (cycVert_adj_succ ((k + 3) + 5)) (cycVert_adj_succ (k + 2))] at hc)
        (fun h ↦ h.elim id (fun hc ↦ False.elim (hsp_k3 hc)))
    have e0 := cycEdgeInd_eq_zero hne_k0; have e1 := cycEdgeInd_eq_zero hne_k1
    have e2 := cycEdgeInd_eq_zero hne_k2; have e3 := cycEdgeInd_eq_one hc_k3
    have e4 := cycEdgeInd_eq_zero (ne_succ_cyc_color_of_cyc_color hψ hc_k3)
    have e5 := cycEdgeInd_eq_one hc_k5
    fin_cases k <;> dsimp at e0 e1 e2 e3 e4 e5 <;> omega
  · have hsp5' : ψ.get (spokeVert (k + 5)) (cycVert (k + 5))
        ((cycVert_adj_spokeVert (k + 5)).symm) = α := by
      rwa [get_congr ψ (by rw [← hk23, spokeVert_add_three]) (congrArg cycVert hk23.symm)
        (cycVert_adj_spokeVert (k + 5)).symm ((adj_spokeVert_iff (k + 2) _).mpr (Or.inr rfl))]
    obtain ⟨_, hne_k0'⟩ := no_cyc_color_of_spoke_color hψ hsp1
    obtain ⟨hne_k5, _⟩ := no_cyc_color_of_spoke_color hψ hsp5'
    have hne_k0 : ψ.get (cycVert k) (cycVert (k + 1)) (cycVert_adj_succ k) ≠ α := by
      rwa [get_congr ψ (congrArg cycVert hk15.symm) (congrArg (fun x ↦ cycVert (x + 1)) hk15.symm)
        (cycVert_adj_succ k) (cycVert_adj_succ ((k + 1) + 5))]
    rcases cycVert_incident_color_cases hψ k α with hc | hc | hc
    exacts [False.elim (hne_k5 hc), False.elim (hne_k0 hc), False.elim (hsp_k hc)]
  · have hsp4' : ψ.get (spokeVert (k + 4)) (cycVert (k + 4))
        ((cycVert_adj_spokeVert (k + 4)).symm) = α := by
      rwa [get_congr ψ (by rw [← hk13, spokeVert_add_three]) (congrArg cycVert hk13.symm)
        (cycVert_adj_spokeVert (k + 4)).symm ((adj_spokeVert_iff (k + 1) _).mpr (Or.inr rfl))]
    obtain ⟨_, hne_k3'⟩ := no_cyc_color_of_spoke_color hψ hsp4'
    obtain ⟨hne_k2, _⟩ := no_cyc_color_of_spoke_color hψ hsp2
    rcases cycVert_incident_color_cases hψ (k + 3) α with hc | hc | hc
    · rw [get_congr ψ (congrArg cycVert hk35) (congrArg (fun x ↦ cycVert (x + 1)) hk35)
        (cycVert_adj_succ ((k + 3) + 5)) (cycVert_adj_succ (k + 2))] at hc
      exact False.elim (hne_k2 hc)
    · rw [get_congr ψ (congrArg cycVert hk45.symm) (congrArg (fun x ↦ cycVert (x + 1)) hk45.symm)
        (cycVert_adj_succ (k + 3)) (cycVert_adj_succ ((k + 4) + 5))] at hc
      exact False.elim (hne_k3' hc)
    · exact False.elim (hsp_k3 hc)
  · have hsp4' : ψ.get (spokeVert (k + 4)) (cycVert (k + 4))
        ((cycVert_adj_spokeVert (k + 4)).symm) = α := by
      rwa [get_congr ψ (by rw [← hk13, spokeVert_add_three]) (congrArg cycVert hk13.symm)
        (cycVert_adj_spokeVert (k + 4)).symm ((adj_spokeVert_iff (k + 1) _).mpr (Or.inr rfl))]
    have hsp5' : ψ.get (spokeVert (k + 5)) (cycVert (k + 5))
        ((cycVert_adj_spokeVert (k + 5)).symm) = α := by
      rwa [get_congr ψ (by rw [← hk23, spokeVert_add_three]) (congrArg cycVert hk23.symm)
        (cycVert_adj_spokeVert (k + 5)).symm ((adj_spokeVert_iff (k + 2) _).mpr (Or.inr rfl))]
    obtain ⟨hne_k4, hne_k3'⟩ := no_cyc_color_of_spoke_color hψ hsp4'
    obtain ⟨hne_k5, _⟩ := no_cyc_color_of_spoke_color hψ hsp5'
    have hne_k3 : ψ.get (cycVert (k + 3)) (cycVert ((k + 3) + 1))
        (cycVert_adj_succ (k + 3)) ≠ α := by
      rwa [get_congr ψ (congrArg cycVert hk45.symm) (congrArg (fun x ↦ cycVert (x + 1)) hk45.symm)
        (cycVert_adj_succ (k + 3)) (cycVert_adj_succ ((k + 4) + 5))]
    have hc_k0 : ψ.get (cycVert k) (cycVert (k + 1)) (cycVert_adj_succ k) = α :=
      (cycVert_incident_color_cases hψ k α).elim (fun hc ↦ False.elim (hne_k5 hc))
        (fun h ↦ h.elim id (fun hc ↦ False.elim (hsp_k hc)))
    have hc_k2 : ψ.get (cycVert (k + 2)) (cycVert ((k + 2) + 1)) (cycVert_adj_succ (k + 2)) = α :=
      (cycVert_incident_color_cases hψ (k + 3) α).elim
        (fun hc ↦ by
          rwa [get_congr ψ (congrArg cycVert hk35) (congrArg (fun x ↦ cycVert (x + 1)) hk35)
            (cycVert_adj_succ ((k + 3) + 5)) (cycVert_adj_succ (k + 2))] at hc)
        (fun h ↦ h.elim (fun hc ↦ False.elim (hne_k3 hc)) (fun hc ↦ False.elim (hsp_k3 hc)))
    have e0 := cycEdgeInd_eq_one hc_k0
    have e1 := cycEdgeInd_eq_zero (ne_succ_cyc_color_of_cyc_color hψ hc_k0)
    have e2 := cycEdgeInd_eq_one hc_k2; have e3 := cycEdgeInd_eq_zero hne_k3
    have e4 := cycEdgeInd_eq_zero hne_k4; have e5 := cycEdgeInd_eq_zero hne_k5
    fin_cases k <;> dsimp at e0 e1 e2 e3 e4 e5 <;> omega

private lemma not_isProperEdgeColoring_deletedPetersenGraph_fin_three
    (ψ : deletedPetersenGraph.EdgeLabeling (Fin 3)) :
    ¬ deletedPetersenGraph.IsProperEdgeColoring ψ := by
  intro hψ
  obtain ⟨c1, hc1⟩ := Set.ncard_eq_one.mp
    (by rw [hψ.ncard_missingColorSet_eq, degree_deletedPetersenGraph_a1])
  obtain ⟨c2, hc2⟩ := Set.ncard_eq_one.mp
    (by rw [hψ.ncard_missingColorSet_eq, degree_deletedPetersenGraph_a2])
  obtain ⟨c3, hc3⟩ := Set.ncard_eq_one.mp
    (by rw [hψ.ncard_missingColorSet_eq, degree_deletedPetersenGraph_a3])
  let c : Fin 3 → Fin 3 := fun r ↦ match r with | 0 => c2 | 1 => c3 | 2 => c1
  have hsurj : Function.Surjective c := fun α ↦ by
    have hmod := hψ.ncard_missingColorSet_modeq_card α
    rw [card_deletedPetersenVert, Nat.ModEq] at hmod
    have hpos : 0 < {v : DeletedPetersenVert | α ∈ ψ.missingColorSet v}.ncard := by omega
    obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    change α ∈ ψ.missingColorSet v at hv
    have hnc : ∀ i : Fin 6, α ∉ ψ.missingColorSet (cycVert i) := fun i hi ↦ by
      rw [missingColorSet_cycVert_eq_empty hψ i] at hi; exact hi
    rcases eq_of_deletedPetersenVert v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [False.elim (hnc 0 hv), False.elim (hnc 1 hv), False.elim (hnc 2 hv),
      False.elim (hnc 3 hv), False.elim (hnc 4 hv), False.elim (hnc 5 hv),
      ⟨2, (Set.mem_singleton_iff.mp (hc1 ▸ hv)).symm⟩,
      ⟨0, (Set.mem_singleton_iff.mp (hc2 ▸ hv)).symm⟩,
      ⟨1, (Set.mem_singleton_iff.mp (hc3 ▸ hv)).symm⟩]
  have hinj : Function.Injective c := Finite.injective_iff_surjective.mpr hsurj
  have hc23 : c2 ≠ c3 := fun h ↦ absurd (@hinj 0 1 h) (by decide)
  have hc21 : c2 ≠ c1 := fun h ↦ absurd (@hinj 0 2 h) (by decide)
  have hc31 : c3 ≠ c1 := fun h ↦ absurd (@hinj 1 2 h) (by decide)
  have heven : ∀ α : Fin 3,
      (cycEdgeInd ψ α 0 + cycEdgeInd ψ α 2 + cycEdgeInd ψ α 4) % 2 = 0 := fun α ↦ by
    obtain ⟨r, rfl⟩ := hsurj α; fin_cases r
    · refine even_sum_cycEdgeInd_of_spoke_missing hψ (k := 0) ?_ ?_ ?_
      · change c2 ∈ ψ.missingColorSet deletedPetersenA2; rw [hc2]; exact Set.mem_singleton c2
      · change c2 ∉ ψ.missingColorSet deletedPetersenA3; rw [hc3, Set.mem_singleton_iff]; exact hc23
      · change c2 ∉ ψ.missingColorSet deletedPetersenA1; rw [hc1, Set.mem_singleton_iff]; exact hc21
    · refine even_sum_cycEdgeInd_of_spoke_missing hψ (k := 1) ?_ ?_ ?_
      · change c3 ∈ ψ.missingColorSet deletedPetersenA3; rw [hc3]; exact Set.mem_singleton c3
      · change c3 ∉ ψ.missingColorSet deletedPetersenA1; rw [hc1, Set.mem_singleton_iff]; exact hc31
      · change c3 ∉ ψ.missingColorSet deletedPetersenA2
        rw [hc2, Set.mem_singleton_iff]; exact hc23.symm
    · refine even_sum_cycEdgeInd_of_spoke_missing hψ (k := 2) ?_ ?_ ?_
      · change c1 ∈ ψ.missingColorSet deletedPetersenA1; rw [hc1]; exact Set.mem_singleton c1
      · change c1 ∉ ψ.missingColorSet deletedPetersenA2
        rw [hc2, Set.mem_singleton_iff]; exact hc21.symm
      · change c1 ∉ ψ.missingColorSet deletedPetersenA3
        rw [hc3, Set.mem_singleton_iff]; exact hc31.symm
  have hcol_one : ∀ i : Fin 6, cycEdgeInd ψ 0 i + cycEdgeInd ψ 1 i + cycEdgeInd ψ 2 i = 1 := by
    intro i; simp only [cycEdgeInd]
    generalize ψ.get (cycVert i) (cycVert (i + 1)) (cycVert_adj_succ i) = col
    fin_cases col <;> decide
  have h0 := heven 0; have h1 := heven 1; have h2 := heven 2
  have he0 := hcol_one 0; have he2 := hcol_one 2; have he4 := hcol_one 4
  omega

/-- The deleted-vertex Petersen graph $P^*$ is of Class $2$. -/
theorem isClassTwo_deletedPetersenGraph : deletedPetersenGraph.IsClassTwo := by
  rw [isClassTwo_iff_not_colorable_lineGraph, maxDegree_deletedPetersenGraph,
    colorable_lineGraph_iff_exists_isProperEdgeColoring]
  exact fun ⟨ψ, hψ⟩ ↦ not_isProperEdgeColoring_deletedPetersenGraph_fin_three ψ hψ

/-- The deleted-vertex Petersen graph $P^*$ has chromatic index $\chi'(P^*) = 4$. -/
theorem chromaticIndex_deletedPetersenGraph : deletedPetersenGraph.chromaticIndex = 4 := by
  rw [isClassTwo_iff.mp isClassTwo_deletedPetersenGraph, maxDegree_deletedPetersenGraph]; rfl

end ClassTwo

/-! ### Explicit proper coloring of $P^* - e$, Kneser automorphisms, and $\Delta$-criticality -/

/-- The distinguished spoke edge `e = s(deletedPetersenA2, deletedPetersenX0)` of $P^*$. -/
def deletedPetersenSpokeEdge : Sym2 DeletedPetersenVert := s(deletedPetersenA2, deletedPetersenX0)

lemma deletedPetersenSpokeEdge_def :
    deletedPetersenSpokeEdge = s(deletedPetersenA2, deletedPetersenX0) := rfl

/-- The spoke edge `deletedPetersenSpokeEdge` belongs to `deletedPetersenGraph.edgeSet`. -/
theorem deletedPetersenSpokeEdge_mem_edgeSet :
    deletedPetersenSpokeEdge ∈ deletedPetersenGraph.edgeSet := deletedPetersenGraph_adj_a2_x0

/-- Symmetric edge-color assignment on `Sym2 DeletedPetersenVert` for $P^* - \{a_2, x_0\}$
(`0, 1, 2 : Fin 3` corresponding to colors `1, 2, 3`). -/
def deletedPetersenSpokeColorFn (e : Sym2 DeletedPetersenVert) : Fin 3 :=
  if e = s(deletedPetersenX1, deletedPetersenX2) ∨ e = s(deletedPetersenX4, deletedPetersenA3) ∨
      e = s(deletedPetersenX5, deletedPetersenA1) ∨ e = s(deletedPetersenX3, deletedPetersenA2)
    then 1
  else if e = s(deletedPetersenX3, deletedPetersenX4) ∨
      e = s(deletedPetersenX5, deletedPetersenX0) ∨ e = s(deletedPetersenX1, deletedPetersenA3) ∨
      e = s(deletedPetersenX2, deletedPetersenA1) then 2 else 0

lemma deletedPetersenSpokeColorFn_def (e : Sym2 DeletedPetersenVert) :
    deletedPetersenSpokeColorFn e =
      if e = s(deletedPetersenX1, deletedPetersenX2) ∨ e = s(deletedPetersenX4, deletedPetersenA3) ∨
          e = s(deletedPetersenX5, deletedPetersenA1) ∨ e = s(deletedPetersenX3, deletedPetersenA2)
        then 1
      else if e = s(deletedPetersenX3, deletedPetersenX4) ∨
          e = s(deletedPetersenX5, deletedPetersenX0) ∨
          e = s(deletedPetersenX1, deletedPetersenA3) ∨ e = s(deletedPetersenX2, deletedPetersenA1)
        then 2 else 0 := rfl

/-- Explicit `Fin 3`-edge-labeling of `deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}`
witnessing index-criticality of `deletedPetersenSpokeEdge` and the $4$-vertex non-elementary
Kierstead path. -/
def deletedPetersenSpokeColoring :
    (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ deletedPetersenSpokeColorFn s(u, v))
    (fun u v _ ↦ by rw [Sym2.eq_swap])

lemma deletedPetersenSpokeColoring_def (u v : DeletedPetersenVert)
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj u v) :
    deletedPetersenSpokeColoring.get u v h = deletedPetersenSpokeColorFn s(u, v) := rfl

/-- Evaluation of `deletedPetersenSpokeColoring.get` via `deletedPetersenSpokeColorFn`. -/
@[grind =] theorem deletedPetersenSpokeColoring_get_eq {u v : DeletedPetersenVert}
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj u v) :
    deletedPetersenSpokeColoring.get u v h = deletedPetersenSpokeColorFn s(u, v) := rfl

@[simp] theorem deletedPetersenSpokeColoring_get_x0_x1
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX0 deletedPetersenX1) :
    deletedPetersenSpokeColoring.get deletedPetersenX0 deletedPetersenX1 h = 0 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x1_x2
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX1 deletedPetersenX2) :
    deletedPetersenSpokeColoring.get deletedPetersenX1 deletedPetersenX2 h = 1 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x2_x3
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX2 deletedPetersenX3) :
    deletedPetersenSpokeColoring.get deletedPetersenX2 deletedPetersenX3 h = 0 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x3_x4
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX3 deletedPetersenX4) :
    deletedPetersenSpokeColoring.get deletedPetersenX3 deletedPetersenX4 h = 2 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x4_x5
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX4 deletedPetersenX5) :
    deletedPetersenSpokeColoring.get deletedPetersenX4 deletedPetersenX5 h = 0 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x5_x0
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX5 deletedPetersenX0) :
    deletedPetersenSpokeColoring.get deletedPetersenX5 deletedPetersenX0 h = 2 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x1_a3
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX1 deletedPetersenA3) :
    deletedPetersenSpokeColoring.get deletedPetersenX1 deletedPetersenA3 h = 2 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x4_a3
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX4 deletedPetersenA3) :
    deletedPetersenSpokeColoring.get deletedPetersenX4 deletedPetersenA3 h = 1 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x2_a1
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX2 deletedPetersenA1) :
    deletedPetersenSpokeColoring.get deletedPetersenX2 deletedPetersenA1 h = 2 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x5_a1
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX5 deletedPetersenA1) :
    deletedPetersenSpokeColoring.get deletedPetersenX5 deletedPetersenA1 h = 1 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

@[simp] theorem deletedPetersenSpokeColoring_get_x3_a2
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX3 deletedPetersenA2) :
    deletedPetersenSpokeColoring.get deletedPetersenX3 deletedPetersenA2 h = 1 := by
  rw [deletedPetersenSpokeColoring_get_eq]; decide

private lemma adj_deleteSpoke {u v : DeletedPetersenVert}
    (hadj : deletedPetersenGraph.Adj u v) (hne : s(u, v) ≠ deletedPetersenSpokeEdge) :
    (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj u v :=
  deleteEdges_adj.mpr ⟨hadj, hne⟩

private lemma spokeColor_proper_cyc (i : Fin 6) (w₁ w₂ : DeletedPetersenVert)
    (ha₁ : deletedPetersenGraph.Adj (cycVert i) w₁)
    (hne₁ : s(cycVert i, w₁) ≠ deletedPetersenSpokeEdge)
    (ha₂ : deletedPetersenGraph.Adj (cycVert i) w₂)
    (hne₂ : s(cycVert i, w₂) ≠ deletedPetersenSpokeEdge)
    (hcol : deletedPetersenSpokeColorFn s(cycVert i, w₁) =
      deletedPetersenSpokeColorFn s(cycVert i, w₂)) : w₁ = w₂ := by
  rcases (adj_cycVert_iff i w₁).mp ha₁ with rfl | rfl | rfl <;>
    rcases (adj_cycVert_iff i w₂).mp ha₂ with rfl | rfl | rfl
  all_goals
    first | rfl | (fin_cases i <;>
      first | (exfalso; revert hne₁; decide)
            | (exfalso; revert hne₂; decide)
            | (exfalso; revert hcol; decide))

private lemma spokeColor_proper_spoke (k : Fin 6) (w₁ w₂ : DeletedPetersenVert)
    (ha₁ : deletedPetersenGraph.Adj (spokeVert k) w₁)
    (ha₂ : deletedPetersenGraph.Adj (spokeVert k) w₂)
    (hcol : deletedPetersenSpokeColorFn s(spokeVert k, w₁) =
      deletedPetersenSpokeColorFn s(spokeVert k, w₂)) : w₁ = w₂ := by
  rcases (adj_spokeVert_iff k w₁).mp ha₁ with rfl | rfl <;>
    rcases (adj_spokeVert_iff k w₂).mp ha₂ with rfl | rfl
  all_goals first | rfl | (fin_cases k <;> (exfalso; revert hcol; decide))

/-- `deletedPetersenSpokeColoring` is a proper `Fin 3`-edge-coloring of
`deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}`. -/
theorem isProperEdgeColoring_deletedPetersenSpokeColoring :
    (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).IsProperEdgeColoring
      deletedPetersenSpokeColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  change deletedPetersenSpokeColorFn s(v, w₁) = deletedPetersenSpokeColorFn s(v, w₂) at hcol
  obtain ⟨ha₁, hne₁⟩ := deleteEdges_adj.mp h₁; obtain ⟨ha₂, hne₂⟩ := deleteEdges_adj.mp h₂
  rw [Set.mem_singleton_iff] at hne₁ hne₂
  rcases eq_of_deletedPetersenVert v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [spokeColor_proper_cyc 0 w₁ w₂ ha₁ hne₁ ha₂ hne₂ hcol,
    spokeColor_proper_cyc 1 w₁ w₂ ha₁ hne₁ ha₂ hne₂ hcol,
    spokeColor_proper_cyc 2 w₁ w₂ ha₁ hne₁ ha₂ hne₂ hcol,
    spokeColor_proper_cyc 3 w₁ w₂ ha₁ hne₁ ha₂ hne₂ hcol,
    spokeColor_proper_cyc 4 w₁ w₂ ha₁ hne₁ ha₂ hne₂ hcol,
    spokeColor_proper_cyc 5 w₁ w₂ ha₁ hne₁ ha₂ hne₂ hcol,
    spokeColor_proper_spoke 2 w₁ w₂ ha₁ ha₂ hcol,
    spokeColor_proper_spoke 0 w₁ w₂ ha₁ ha₂ hcol,
    spokeColor_proper_spoke 1 w₁ w₂ ha₁ ha₂ hcol]

/-- Explicit `Fin deletedPetersenGraph.maxDegree`-edge-coloring of
`deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}` obtained from
`deletedPetersenSpokeColoring` via `finCongr maxDegree_deletedPetersenGraph.symm`. -/
def deletedPetersenSpokeMaxColoring :
    (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).EdgeLabeling
      (Fin deletedPetersenGraph.maxDegree) :=
  deletedPetersenSpokeColoring.compRight (finCongr maxDegree_deletedPetersenGraph.symm)

lemma deletedPetersenSpokeMaxColoring_def :
    deletedPetersenSpokeMaxColoring =
      deletedPetersenSpokeColoring.compRight (finCongr maxDegree_deletedPetersenGraph.symm) := rfl

@[simp, grind =] theorem deletedPetersenSpokeMaxColoring_get {u v : DeletedPetersenVert}
    (h : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj u v) :
    deletedPetersenSpokeMaxColoring.get u v h =
      finCongr maxDegree_deletedPetersenGraph.symm (deletedPetersenSpokeColoring.get u v h) := rfl

/-- `deletedPetersenSpokeMaxColoring` is a proper `Fin deletedPetersenGraph.maxDegree`-edge-coloring
of `deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}`. -/
theorem isProperEdgeColoring_deletedPetersenSpokeMaxColoring :
    (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).IsProperEdgeColoring
      deletedPetersenSpokeMaxColoring :=
  isProperEdgeColoring_deletedPetersenSpokeColoring.compRight_of_injective
    (finCongr maxDegree_deletedPetersenGraph.symm).injective

/-- The spoke edge `deletedPetersenSpokeEdge` is index-critical in `deletedPetersenGraph`. -/
theorem isIndexCriticalEdge_deletedPetersenSpokeEdge :
    deletedPetersenGraph.IsIndexCriticalEdge deletedPetersenSpokeEdge :=
  isClassTwo_deletedPetersenGraph.isIndexCriticalEdge_of_isProperEdgeColoring
    deletedPetersenSpokeEdge_mem_edgeSet isProperEdgeColoring_deletedPetersenSpokeMaxColoring

private lemma mem_missingColorSet_spokeColoring_iff (v : DeletedPetersenVert) (c : Fin 3) :
    c ∈ deletedPetersenSpokeColoring.missingColorSet v ↔
      ∀ i : Fin 6,
        (deletedPetersenGraph.Adj v (cycVert i) ∧ s(v, cycVert i) ≠ deletedPetersenSpokeEdge →
          deletedPetersenSpokeColorFn s(v, cycVert i) ≠ c) ∧
        (deletedPetersenGraph.Adj v (spokeVert i) ∧ s(v, spokeVert i) ≠ deletedPetersenSpokeEdge →
          deletedPetersenSpokeColorFn s(v, spokeVert i) ≠ c) := by
  simp only [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff,
    deletedPetersenSpokeColoring_get_eq, deleteEdges_adj, Set.mem_singleton_iff, not_exists]
  refine ⟨fun h i ↦ ⟨fun hi ↦ h _ hi, fun hi ↦ h _ hi⟩, fun h u hu ↦ ?_⟩
  rcases eq_of_deletedPetersenVert u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(h 0).1 hu, (h 1).1 hu, (h 2).1 hu, (h 3).1 hu, (h 4).1 hu, (h 5).1 hu,
    (h 2).2 hu, (h 0).2 hu, (h 1).2 hu]

/-- Under `deletedPetersenSpokeColoring`, the missing-color set at `deletedPetersenA2` is
`{0, 2}` (colors `{1, 3}` in $1$-indexed notation). -/
@[simp] theorem missingColorSet_deletedPetersenSpokeColoring_a2 :
    deletedPetersenSpokeColoring.missingColorSet deletedPetersenA2 = {0, 2} := by
  ext c; simp only [mem_missingColorSet_spokeColoring_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert c; decide

/-- Under `deletedPetersenSpokeColoring`, the missing-color set at `deletedPetersenX0` is `{1}`
(color `{2}` in $1$-indexed notation). -/
@[simp] theorem missingColorSet_deletedPetersenSpokeColoring_x0 :
    deletedPetersenSpokeColoring.missingColorSet deletedPetersenX0 = {1} := by
  ext c; simp only [mem_missingColorSet_spokeColoring_iff, Set.mem_singleton_iff]; revert c; decide

/-- Under `deletedPetersenSpokeColoring`, the missing-color set at `deletedPetersenX1` is `∅`. -/
@[simp] theorem missingColorSet_deletedPetersenSpokeColoring_x1 :
    deletedPetersenSpokeColoring.missingColorSet deletedPetersenX1 = ∅ := by
  ext c; simp only [mem_missingColorSet_spokeColoring_iff, Set.mem_empty_iff_false]
  revert c; decide

/-- Under `deletedPetersenSpokeColoring`, the missing-color set at `deletedPetersenA3` is `{0}`
(color `{1}` in $1$-indexed notation). -/
@[simp] theorem missingColorSet_deletedPetersenSpokeColoring_a3 :
    deletedPetersenSpokeColoring.missingColorSet deletedPetersenA3 = {0} := by
  ext c; simp only [mem_missingColorSet_spokeColoring_iff, Set.mem_singleton_iff]; revert c; decide

/-- The cycle edge `s(deletedPetersenX0, deletedPetersenX1)` is index-critical in
`deletedPetersenGraph` (obtained via `shiftUncoloredEdge` from `deletedPetersenSpokeColoring`). -/
theorem isIndexCriticalEdge_deletedPetersenCycleEdge :
    deletedPetersenGraph.IsIndexCriticalEdge s(deletedPetersenX0, deletedPetersenX1) := by
  have hac : deletedPetersenA2 ≠ deletedPetersenX1 := by decide
  have hadj01 : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
      deletedPetersenX0 deletedPetersenX1 :=
    adj_deleteEdges_singleton_of_ne deletedPetersenGraph_adj_x0_x1 hac
  have hmem : deletedPetersenSpokeColoring.get deletedPetersenX0 deletedPetersenX1 hadj01 ∈
      deletedPetersenSpokeColoring.missingColorSet deletedPetersenA2 := by
    rw [deletedPetersenSpokeColoring_get_x0_x1 hadj01,
      missingColorSet_deletedPetersenSpokeColoring_a2]; simp
  have hprop := isProperEdgeColoring_deletedPetersenSpokeColoring.shiftUncoloredEdge
    (hbc := deletedPetersenGraph_adj_x0_x1) (hac := hac) hmem
  exact isClassTwo_deletedPetersenGraph.isIndexCriticalEdge_of_isProperEdgeColoring
    deletedPetersenGraph_adj_x0_x1
    (hprop.compRight_of_injective (finCongr maxDegree_deletedPetersenGraph.symm).injective)

/-- Kneser graph automorphism of `deletedPetersenGraph` induced by any permutation
`σ : Equiv.Perm (Fin 5)` preserving `{3, 4}`. -/
def deletedPetersenAut (σ : Equiv.Perm (Fin 5))
    (hσ : ({3, 4} : Finset (Fin 5)).map σ.toEmbedding = {3, 4}) :
    deletedPetersenGraph ≃g deletedPetersenGraph where
  toFun u := ⟨u.val.map σ.toEmbedding, ⟨by simp [u.property.1], fun heq ↦
    u.property.2 (Finset.map_inj.mp (heq.trans hσ.symm))⟩⟩
  invFun u := ⟨u.val.map σ.symm.toEmbedding, ⟨by simp [u.property.1], fun heq ↦ by
    have hσ' : ({3, 4} : Finset (Fin 5)).map σ.symm.toEmbedding = {3, 4} := by
      nth_rw 1 [← hσ]; ext x; simp
    exact u.property.2 (Finset.map_inj.mp (heq.trans hσ'.symm))⟩⟩
  left_inv u := by ext x; simp
  right_inv u := by ext x; simp
  map_rel_iff' := Finset.disjoint_map _

lemma deletedPetersenAut_def (σ : Equiv.Perm (Fin 5))
    (hσ : ({3, 4} : Finset (Fin 5)).map σ.toEmbedding = {3, 4}) (u : DeletedPetersenVert) :
    (deletedPetersenAut σ hσ u).val = u.val.map σ.toEmbedding := rfl

@[simp, grind =] theorem deletedPetersenAut_apply_val (σ : Equiv.Perm (Fin 5))
    (hσ : ({3, 4} : Finset (Fin 5)).map σ.toEmbedding = {3, 4}) (u : DeletedPetersenVert) :
    (deletedPetersenAut σ hσ u).val = u.val.map σ.toEmbedding := rfl

@[simp] theorem deletedPetersenAut_symm_apply_val (σ : Equiv.Perm (Fin 5))
    (hσ : ({3, 4} : Finset (Fin 5)).map σ.toEmbedding = {3, 4}) (u : DeletedPetersenVert) :
    ((deletedPetersenAut σ hσ).symm u).val = u.val.map σ.symm.toEmbedding := rfl

private lemma isIndexCriticalEdge_of_aut_spoke (σ : Equiv.Perm (Fin 5))
    (hσ : ({3, 4} : Finset (Fin 5)).map σ.toEmbedding = {3, 4}) {e : Sym2 DeletedPetersenVert}
    (he : Sym2.map (deletedPetersenAut σ hσ) deletedPetersenSpokeEdge = e) :
    deletedPetersenGraph.IsIndexCriticalEdge e :=
  he ▸ (deletedPetersenAut σ hσ).isIndexCriticalEdge_iff.mp
    isIndexCriticalEdge_deletedPetersenSpokeEdge

private lemma isIndexCriticalEdge_of_aut_cycle (σ : Equiv.Perm (Fin 5))
    (hσ : ({3, 4} : Finset (Fin 5)).map σ.toEmbedding = {3, 4}) {e : Sym2 DeletedPetersenVert}
    (he : Sym2.map (deletedPetersenAut σ hσ) s(deletedPetersenX0, deletedPetersenX1) = e) :
    deletedPetersenGraph.IsIndexCriticalEdge e :=
  he ▸ (deletedPetersenAut σ hσ).isIndexCriticalEdge_iff.mp
    isIndexCriticalEdge_deletedPetersenCycleEdge

private lemma mem_edgeSet_deletedPetersenGraph_cases {e : Sym2 DeletedPetersenVert}
    (he : e ∈ deletedPetersenGraph.edgeSet) :
    e = s(deletedPetersenA2, deletedPetersenX0) ∨ e = s(deletedPetersenA2, deletedPetersenX3) ∨
      e = s(deletedPetersenA3, deletedPetersenX4) ∨ e = s(deletedPetersenA3, deletedPetersenX1) ∨
      e = s(deletedPetersenA1, deletedPetersenX2) ∨ e = s(deletedPetersenA1, deletedPetersenX5) ∨
      e = s(deletedPetersenX0, deletedPetersenX1) ∨ e = s(deletedPetersenX1, deletedPetersenX2) ∨
      e = s(deletedPetersenX2, deletedPetersenX3) ∨ e = s(deletedPetersenX3, deletedPetersenX4) ∨
      e = s(deletedPetersenX4, deletedPetersenX5) ∨
      e = s(deletedPetersenX5, deletedPetersenX0) := by
  let P : Sym2 DeletedPetersenVert → Prop := fun x ↦
    x = s(deletedPetersenA2, deletedPetersenX0) ∨ x = s(deletedPetersenA2, deletedPetersenX3) ∨
      x = s(deletedPetersenA3, deletedPetersenX4) ∨ x = s(deletedPetersenA3, deletedPetersenX1) ∨
      x = s(deletedPetersenA1, deletedPetersenX2) ∨ x = s(deletedPetersenA1, deletedPetersenX5) ∨
      x = s(deletedPetersenX0, deletedPetersenX1) ∨ x = s(deletedPetersenX1, deletedPetersenX2) ∨
      x = s(deletedPetersenX2, deletedPetersenX3) ∨ x = s(deletedPetersenX3, deletedPetersenX4) ∨
      x = s(deletedPetersenX4, deletedPetersenX5) ∨ x = s(deletedPetersenX5, deletedPetersenX0)
  change P e
  induction e using Sym2.ind with
  | _ u v =>
    change deletedPetersenGraph.Adj u v at he
    have hcyc : ∀ i : Fin 6, deletedPetersenGraph.Adj (cycVert i) v → P s(cycVert i, v) :=
      fun i hi ↦ by
        rcases (adj_cycVert_iff i v).mp hi with rfl | rfl | rfl <;>
          (fin_cases i <;> simp [P, cycVert, spokeVert, Sym2.eq_swap])
    rcases eq_of_deletedPetersenVert u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hcyc 0 he, hcyc 1 he, hcyc 2 he, hcyc 3 he, hcyc 4 he, hcyc 5 he,
      by rcases (adj_spokeVert_iff 2 v).mp he with rfl | rfl <;> simp [P, cycVert],
      by rcases (adj_spokeVert_iff 0 v).mp he with rfl | rfl <;> simp [P, cycVert],
      by rcases (adj_spokeVert_iff 1 v).mp he with rfl | rfl <;> simp [P, cycVert]]

/-- The deleted-vertex Petersen graph $P^*$ is $\Delta$-critical. -/
theorem isDeltaCritical_deletedPetersenGraph : deletedPetersenGraph.IsDeltaCritical := by
  rw [connected_deletedPetersenGraph.isDeltaCritical_iff_forall_isIndexCriticalEdge
    isClassTwo_deletedPetersenGraph]
  intro e he
  rcases mem_edgeSet_deletedPetersenGraph_cases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [isIndexCriticalEdge_deletedPetersenSpokeEdge,
    isIndexCriticalEdge_of_aut_spoke (Equiv.swap 3 4) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_spoke (Equiv.swap 0 1) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_spoke (Equiv.swap 0 1 * Equiv.swap 3 4) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_spoke (Equiv.swap 0 2) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_spoke (Equiv.swap 0 2 * Equiv.swap 3 4) (by decide) (by decide),
    isIndexCriticalEdge_deletedPetersenCycleEdge,
    isIndexCriticalEdge_of_aut_cycle (Equiv.swap 0 2) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_cycle (Equiv.swap 0 1 * Equiv.swap 0 2) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_cycle (Equiv.swap 3 4) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_cycle (Equiv.swap 0 2 * Equiv.swap 3 4) (by decide) (by decide),
    isIndexCriticalEdge_of_aut_cycle (Equiv.swap 1 2) (by decide) (by decide)]

/-! ### Non-elementary $4$-vertex Kierstead witness data along `(a₂, x₀, x₁, a₃)` -/

/-- The $4$-vertex Kierstead path tuple `[deletedPetersenA2, deletedPetersenX0, deletedPetersenX1,
deletedPetersenA3]` is duplicate-free. -/
theorem nodup_deletedPetersenKiersteadList :
    ([deletedPetersenA2, deletedPetersenX0, deletedPetersenX1, deletedPetersenA3] :
      List DeletedPetersenVert).Nodup := by decide

/-- First Kierstead step on `Fin 3`: `s(deletedPetersenX0, deletedPetersenX1)` is an edge of
`deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}` whose color under
`deletedPetersenSpokeColoring` belongs to `missingColorSet deletedPetersenA2`. -/
theorem exists_get_x0_x1_mem_missingColorSet_deletedPetersenSpokeColoring :
    ∃ h₀₁ : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
        deletedPetersenX0 deletedPetersenX1,
      deletedPetersenSpokeColoring.get deletedPetersenX0 deletedPetersenX1 h₀₁ ∈
        deletedPetersenSpokeColoring.missingColorSet deletedPetersenA2 := by
  refine ⟨adj_deleteSpoke deletedPetersenGraph_adj_x0_x1 (by decide), ?_⟩
  rw [deletedPetersenSpokeColoring_get_x0_x1, missingColorSet_deletedPetersenSpokeColoring_a2]; simp

/-- Second Kierstead step on `Fin 3`: `s(deletedPetersenX1, deletedPetersenA3)` is an edge of
`deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}` whose color under
`deletedPetersenSpokeColoring` belongs to `missingColorSet deletedPetersenA2`. -/
theorem exists_get_x1_a3_mem_missingColorSet_deletedPetersenSpokeColoring :
    ∃ h₁₃ : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
        deletedPetersenX1 deletedPetersenA3,
      deletedPetersenSpokeColoring.get deletedPetersenX1 deletedPetersenA3 h₁₃ ∈
        deletedPetersenSpokeColoring.missingColorSet deletedPetersenA2 := by
  refine ⟨adj_deleteSpoke deletedPetersenGraph_adj_x1_a3 (by decide), ?_⟩
  rw [deletedPetersenSpokeColoring_get_x1_a3, missingColorSet_deletedPetersenSpokeColoring_a2]; simp

/-- Under `deletedPetersenSpokeColoring`, the endpoints `deletedPetersenA2` and `deletedPetersenA3`
share a common missing color (`0 : Fin 3`). -/
theorem nonempty_inter_missingColorSet_deletedPetersenSpokeColoring :
    (deletedPetersenSpokeColoring.missingColorSet deletedPetersenA2 ∩
      deletedPetersenSpokeColoring.missingColorSet deletedPetersenA3).Nonempty := by
  refine ⟨0, ?_⟩
  rw [missingColorSet_deletedPetersenSpokeColoring_a2,
    missingColorSet_deletedPetersenSpokeColoring_a3]; simp

/-- Under `deletedPetersenSpokeColoring`, the $4$-vertex Kierstead set
`{deletedPetersenA2, deletedPetersenX0, deletedPetersenX1, deletedPetersenA3}` is not elementary. -/
theorem not_isElementary_deletedPetersenSpokeColoring :
    ¬ deletedPetersenSpokeColoring.IsElementary
      ({deletedPetersenA2, deletedPetersenX0, deletedPetersenX1, deletedPetersenA3} :
        Set DeletedPetersenVert) := by
  rw [EdgeLabeling.isElementary_iff]; intro helem
  obtain ⟨c, hc2, hc3⟩ := nonempty_inter_missingColorSet_deletedPetersenSpokeColoring
  have hdisj := helem (by simp : deletedPetersenA2 ∈ _) (by simp : deletedPetersenA3 ∈ _)
    (by decide : deletedPetersenA2 ≠ deletedPetersenA3)
  exact Set.disjoint_left.mp hdisj hc2 hc3

/-- Under `deletedPetersenSpokeColoring`, the intersection of `missingColorSet deletedPetersenA3`
with `missingColorSet deletedPetersenA2 ∪ missingColorSet deletedPetersenX0` has size $1$. -/
theorem ncard_inter_missingColorSet_deletedPetersenSpokeColoring :
    (deletedPetersenSpokeColoring.missingColorSet deletedPetersenA3 ∩
      (deletedPetersenSpokeColoring.missingColorSet deletedPetersenA2 ∪
        deletedPetersenSpokeColoring.missingColorSet deletedPetersenX0)).ncard = 1 := by
  have heq :
      deletedPetersenSpokeColoring.missingColorSet deletedPetersenA3 ∩
        (deletedPetersenSpokeColoring.missingColorSet deletedPetersenA2 ∪
          deletedPetersenSpokeColoring.missingColorSet deletedPetersenX0) = {(0 : Fin 3)} := by
    ext c
    simp only [missingColorSet_deletedPetersenSpokeColoring_a3,
      missingColorSet_deletedPetersenSpokeColoring_a2,
      missingColorSet_deletedPetersenSpokeColoring_x0]
    fin_cases c <;> simp
  rw [heq, Set.ncard_singleton]

private lemma missingColorSet_deletedPetersenSpokeMaxColoring_eq (v : DeletedPetersenVert) :
    deletedPetersenSpokeMaxColoring.missingColorSet v =
      (finCongr maxDegree_deletedPetersenGraph.symm) ''
        deletedPetersenSpokeColoring.missingColorSet v := by
  rw [deletedPetersenSpokeMaxColoring_def, EdgeLabeling.missingColorSet_def,
    EdgeLabeling.missingColorSet_def, EdgeLabeling.incidentColorSet_compRight, ← Equiv.image_compl]

/-- First Kierstead step on `Fin deletedPetersenGraph.maxDegree`: `s(deletedPetersenX0,
deletedPetersenX1)` is an edge of `deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}`
whose color under `deletedPetersenSpokeMaxColoring` belongs to
`missingColorSet deletedPetersenA2`. -/
theorem exists_get_x0_x1_mem_missingColorSet_deletedPetersenSpokeMaxColoring :
    ∃ h₀₁ : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
        deletedPetersenX0 deletedPetersenX1,
      deletedPetersenSpokeMaxColoring.get deletedPetersenX0 deletedPetersenX1 h₀₁ ∈
        deletedPetersenSpokeMaxColoring.missingColorSet deletedPetersenA2 := by
  obtain ⟨h₀₁, hmem⟩ := exists_get_x0_x1_mem_missingColorSet_deletedPetersenSpokeColoring
  refine ⟨h₀₁, ?_⟩
  rw [deletedPetersenSpokeMaxColoring_get, missingColorSet_deletedPetersenSpokeMaxColoring_eq]
  exact Set.mem_image_of_mem _ hmem

/-- Second Kierstead step on `Fin deletedPetersenGraph.maxDegree`: `s(deletedPetersenX1,
deletedPetersenA3)` is an edge of `deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}`
whose color under `deletedPetersenSpokeMaxColoring` belongs to
`missingColorSet deletedPetersenA2`. -/
theorem exists_get_x1_a3_mem_missingColorSet_deletedPetersenSpokeMaxColoring :
    ∃ h₁₃ : (deletedPetersenGraph.deleteEdges {deletedPetersenSpokeEdge}).Adj
        deletedPetersenX1 deletedPetersenA3,
      deletedPetersenSpokeMaxColoring.get deletedPetersenX1 deletedPetersenA3 h₁₃ ∈
        deletedPetersenSpokeMaxColoring.missingColorSet deletedPetersenA2 := by
  obtain ⟨h₁₃, hmem⟩ := exists_get_x1_a3_mem_missingColorSet_deletedPetersenSpokeColoring
  refine ⟨h₁₃, ?_⟩
  rw [deletedPetersenSpokeMaxColoring_get, missingColorSet_deletedPetersenSpokeMaxColoring_eq]
  exact Set.mem_image_of_mem _ hmem

/-- Under `deletedPetersenSpokeMaxColoring`, the endpoints `deletedPetersenA2` and
`deletedPetersenA3` share a common missing color in `Fin deletedPetersenGraph.maxDegree`. -/
theorem nonempty_inter_missingColorSet_deletedPetersenSpokeMaxColoring :
    (deletedPetersenSpokeMaxColoring.missingColorSet deletedPetersenA2 ∩
      deletedPetersenSpokeMaxColoring.missingColorSet deletedPetersenA3).Nonempty := by
  obtain ⟨c, hc2, hc3⟩ := nonempty_inter_missingColorSet_deletedPetersenSpokeColoring
  refine ⟨finCongr maxDegree_deletedPetersenGraph.symm c, ?_⟩
  rw [missingColorSet_deletedPetersenSpokeMaxColoring_eq,
    missingColorSet_deletedPetersenSpokeMaxColoring_eq]
  exact ⟨Set.mem_image_of_mem _ hc2, Set.mem_image_of_mem _ hc3⟩

/-- Under `deletedPetersenSpokeMaxColoring`, the $4$-vertex Kierstead set
`{deletedPetersenA2, deletedPetersenX0, deletedPetersenX1, deletedPetersenA3}` is not elementary. -/
theorem not_isElementary_deletedPetersenSpokeMaxColoring :
    ¬ deletedPetersenSpokeMaxColoring.IsElementary
      ({deletedPetersenA2, deletedPetersenX0, deletedPetersenX1, deletedPetersenA3} :
        Set DeletedPetersenVert) := by
  rw [EdgeLabeling.isElementary_iff]; intro helem
  obtain ⟨c, hc2, hc3⟩ := nonempty_inter_missingColorSet_deletedPetersenSpokeMaxColoring
  have hdisj := helem (by simp : deletedPetersenA2 ∈ _) (by simp : deletedPetersenA3 ∈ _)
    (by decide : deletedPetersenA2 ≠ deletedPetersenA3)
  exact Set.disjoint_left.mp hdisj hc2 hc3

/-- Under `deletedPetersenSpokeMaxColoring`, the intersection of `missingColorSet deletedPetersenA3`
with `missingColorSet deletedPetersenA2 ∪ missingColorSet deletedPetersenX0` has size $1$. -/
theorem ncard_inter_missingColorSet_deletedPetersenSpokeMaxColoring :
    (deletedPetersenSpokeMaxColoring.missingColorSet deletedPetersenA3 ∩
      (deletedPetersenSpokeMaxColoring.missingColorSet deletedPetersenA2 ∪
        deletedPetersenSpokeMaxColoring.missingColorSet deletedPetersenX0)).ncard = 1 := by
  let e := finCongr maxDegree_deletedPetersenGraph.symm
  rw [missingColorSet_deletedPetersenSpokeMaxColoring_eq,
    missingColorSet_deletedPetersenSpokeMaxColoring_eq,
    missingColorSet_deletedPetersenSpokeMaxColoring_eq,
    ← Set.image_union, ← Set.image_inter e.injective,
    Set.ncard_image_of_injective _ e.injective]
  exact ncard_inter_missingColorSet_deletedPetersenSpokeColoring

end SimpleGraph
