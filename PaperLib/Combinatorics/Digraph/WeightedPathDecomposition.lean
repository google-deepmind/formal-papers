module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Weighted Path Decomposition of Nearly Balanced Finite Acyclic Digraphs

This module establishes the finite weighted acyclic digraph path-decomposition theorem (used in
combinatorial optimal-transport and flow-decomposition arguments):

Given a finite vertex type `V`, a nonnegative edge-weight matrix `w : V → V → ℝ` whose positive
support digraph `D(w)` (`D.Adj u v ↔ 0 < w u v`) is acyclic, and a vertex imbalance bound
`ε : V → ℝ` satisfying `∀ v, |∑ u, w u v - ∑ u, w v u| ≤ ε v`, there exists a finite list of
directed paths `P_k` (represented as nonempty vertex lists of length `≥ 2`, each consecutive pair
having positive weight in `w`) with positive weights `μ_k > 0` such that:

1. **Exact edge-weight reconstruction**: for every `(u, v)`, `w u v` equals the sum of `μ_k` over
   all paths `P_k` traversing the directed arc `(u, v)`.
2. **Vertex endpoint bound**: for every vertex `v`, the sum of `μ_k` over all paths starting or
   ending at `v` is at most `ε v`.
3. **Total path-weight bound**: `∑_k μ_k ≤ (1 / 2) * ∑_v ε v`.
4. **Source/sink sign exclusivity**: if `∑ u, w u v ≤ ∑ u, w v u` then `v` is never an endpoint
   `f_k` of any path; if `∑ u, w v u ≤ ∑ u, w u v` then `v` is never a start point `s_k` of any
   path.

In particular, we prove both the sharp non-strict inequalities (`≤ ε v` and `≤ (1/2) ∑ ε v`, which
hold uniformly including on the two-vertex single-edge graph where equality holds) and the strict
inequality upgrade (`Digraph.exists_weightedPath_decomposition_strict`) when
`|∑ u, w u v - ∑ u, w v u| < ε v` with `[Nonempty V]`. We also prove that removing cycles from any
nonnegative weight matrix preserves net vertex balances and strictly reduces the number of positive
edges until an acyclic remainder is obtained (useful for flow cycle-canceling).

## Main declarations

- `Digraph.supportDigraph`: the digraph of positive-weight arcs `0 < w u v`, factored onto
  `Matrix.supportDigraph`.
- `Digraph.WeightedPath`: a weighted simple directed path of length `≥ 1` on `V` (`head`, `tail`,
  `weight`, `vertices`, `arcs`).
- `Digraph.exists_weightedPath_decomposition`: exact weighted path decomposition of any finite
  nonnegative weight matrix with acyclic positive support, with exact endpoint imbalance equality
  `∑_{s_k = v} μ_k = max (out(v) - in(v)) 0` and `∑_{f_k = v} μ_k = max (in(v) - out(v)) 0`.
- `Digraph.exists_weightedPath_decomposition_of_nearlyBalanced`: nearly-balanced decomposition
  corollary with `≤ ε v`, `≤ (1 / 2) * ∑ v, ε v`, and start/end exclusivity.
- `Digraph.exists_weightedPath_decomposition_strict`: strict `<` upgrade when `[Nonempty V]` and
  `|∑ u, w u v - ∑ u, w v u| < ε v` for all `v`, preserving start/end exclusivity.
- `Digraph.exists_acyclic_cycle_peeling`: cycle-canceling lemma decomposing any nonnegative
  finite weight matrix into a finite list of weighted directed cycles plus an acyclic nonnegative
  residual with identical net balances.

## References

* Shiri Artstein-Avidan, Shay Sadovsky, Katarzyna Wyczesany, *A Rockafellar-type theorem for
  non-traditional costs*, arXiv:2011.13263 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Digraph

section SupportAndPaths

variable {V : Type*}

/-- The digraph of strictly positive arcs of a real weight matrix `w : V → V → ℝ`,
factored onto `Matrix.supportDigraph`. -/
abbrev supportDigraph (w : V → V → ℝ) : Digraph V :=
  Matrix.supportDigraph (Matrix.of w)

/-- Definitional unfolding of `Digraph.supportDigraph`. -/
theorem supportDigraph_def (w : V → V → ℝ) :
    supportDigraph w = ⟨fun u v ↦ 0 < w u v⟩ :=
  rfl

/-- Adjacency in `supportDigraph w` is positivity of the weight. -/
theorem supportDigraph_adj (w : V → V → ℝ) (u v : V) :
    (supportDigraph w).Adj u v ↔ 0 < w u v :=
  Matrix.supportDigraph_adj (Matrix.of w) u v

/-- Extract the consecutive pairs (arcs) of a vertex list `v₀ :: v₁ :: ... :: v_m`. -/
@[expose] def listArcs : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: listArcs (v :: rest)

@[simp] theorem listArcs_nil : listArcs ([] : List V) = [] := rfl

@[simp] theorem listArcs_singleton (u : V) : listArcs [u] = [] := rfl

@[simp] theorem listArcs_cons_cons (u v : V) (rest : List V) :
    listArcs (u :: v :: rest) = (u, v) :: listArcs (v :: rest) := rfl

/-- The length of `listArcs (u :: v :: rest)` is `rest.length + 1`. -/
theorem length_listArcs_cons_cons (u v : V) (rest : List V) :
    (listArcs (u :: v :: rest)).length = rest.length + 1 := by
  induction rest generalizing u v with
  | nil => rfl
  | cons w tail ih =>
    rw [listArcs_cons_cons, List.length_cons, ih v w, List.length_cons]

/-- Every arc in `listArcs (u :: rest)` has both endpoints in `u :: rest`. -/
theorem mem_of_mem_listArcs {l : List V} {e : V × V} (he : e ∈ listArcs l) :
    e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp at he
  | cons u tl ih =>
    cases tl with
    | nil => simp at he
    | cons v rest =>
      rw [listArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := ih hrest
        exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

/-- In a nodup vertex list, the arc list `listArcs l` is also nodup. -/
theorem nodup_listArcs_of_nodup {l : List V} (hl : l.Nodup) : (listArcs l).Nodup := by
  induction l with
  | nil => simp
  | cons u tl ih =>
    cases tl with
    | nil => simp
    | cons v rest =>
      rw [listArcs_cons_cons, List.nodup_cons]
      refine ⟨?_, ih hl.of_cons⟩
      intro hmem
      have hu : u ∈ v :: rest := (mem_of_mem_listArcs hmem).1
      exact (List.nodup_cons.1 hl).1 hu

/-- Telescoping balance of a vertex list `u :: v :: rest`: for any vertex `x` and nodup list
`u :: v :: rest`, the difference between outgoing and incoming arc indicator at `x` is `+1` at
`u`, `-1` at the last vertex, and `0` elsewhere. -/
theorem sum_arcs_out_sub_in [DecidableEq V] {u v : V} {rest : List V}
    (hnd : (u :: v :: rest).Nodup) (x : V) :
    (((listArcs (u :: v :: rest)).countP (fun e ↦ e.1 = x) : ℝ) -
      ((listArcs (u :: v :: rest)).countP (fun e ↦ e.2 = x) : ℝ)) =
      (if x = u then (1 : ℝ) else 0) -
        (if x = (u :: v :: rest).getLast (by simp) then (1 : ℝ) else 0) := by
  induction rest generalizing u v with
  | nil =>
    have huv : u ≠ v := fun heq ↦ (List.nodup_cons.1 hnd).1 (by simp [heq])
    simp only [listArcs_cons_cons, listArcs_singleton, List.countP_cons, List.countP_nil,
      List.getLast_cons_cons, List.getLast_singleton]
    by_cases hxu : x = u
    · subst hxu; simp [huv, huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp [Ne.symm hxu, hxu]
      · simp [hxu, hxv, Ne.symm hxu, Ne.symm hxv]
  | cons w tail ih =>
    have hnd' : (v :: w :: tail).Nodup := hnd.of_cons
    have hu_not : u ∉ v :: w :: tail := (List.nodup_cons.1 hnd).1
    have ihx := ih hnd'
    have hlast : (u :: v :: w :: tail).getLast (by simp) = (v :: w :: tail).getLast (by simp) := rfl
    rw [listArcs_cons_cons, List.countP_cons, List.countP_cons, hlast]
    have hhead_v : (v :: w :: tail).getLast (by simp) ≠ u := fun heq ↦
      hu_not (heq ▸ List.getLast_mem (by simp))
    push_cast
    by_cases hxu : x = u
    · subst hxu
      have hxv : x ≠ v := fun h ↦ hu_not (h ▸ by simp)
      have hne_last : x ≠ (v :: w :: tail).getLast (by simp) := hhead_v.symm
      simp only [ite_true, decide_true, hxv, hne_last, decide_eq_false (Ne.symm hxv),
        Bool.false_eq_true, ite_false] at ihx ⊢
      linarith
    · by_cases hxv : x = v
      · subst hxv
        simp only [hxu, ite_false, ite_true, decide_true, decide_eq_false (Ne.symm hxu),
          Bool.false_eq_true] at ihx ⊢
        linarith
      · simp only [hxu, hxv, ite_false, decide_eq_false (Ne.symm hxu),
          decide_eq_false (Ne.symm hxv), Bool.false_eq_true] at ihx ⊢
        linarith

/-- A weighted simple directed path of length `≥ 1` on vertex type `V`. -/
@[ext]
structure WeightedPath (V : Type*) where
  /-- The sequence of vertices along the path, of length at least `2`. -/
  vertices : List V
  /-- The path has at least two vertices (at least one edge). -/
  length_ge_two : 2 ≤ vertices.length
  /-- The vertices along the path are pairwise distinct (simple path). -/
  nodup : vertices.Nodup
  /-- The positive weight carried by each edge of the path. -/
  weight : ℝ
  /-- Positivity of the path weight. -/
  weight_pos : 0 < weight

namespace WeightedPath

/-- The list of vertices of a `WeightedPath` is nonempty. -/
theorem vertices_ne_nil (P : WeightedPath V) : P.vertices ≠ [] := by
  intro h
  have := P.length_ge_two
  simp [h] at this

/-- The starting vertex of a weighted path. -/
@[expose] def startVertex (P : WeightedPath V) : V :=
  P.vertices.head P.vertices_ne_nil

theorem startVertex_def (P : WeightedPath V) :
    P.startVertex = P.vertices.head P.vertices_ne_nil := rfl

/-- The ending vertex of a weighted path. -/
@[expose] def endVertex (P : WeightedPath V) : V :=
  P.vertices.getLast P.vertices_ne_nil

theorem endVertex_def (P : WeightedPath V) :
    P.endVertex = P.vertices.getLast P.vertices_ne_nil := rfl

/-- The starting and ending vertices of a simple path of length `≥ 1` are distinct. -/
theorem startVertex_ne_endVertex (P : WeightedPath V) :
    P.startVertex ≠ P.endVertex := by
  rcases h : P.vertices with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · exfalso; exact P.vertices_ne_nil h
  · exfalso; have := P.length_ge_two; simp [h] at this
  · have hnd : (u :: v :: rest).Nodup := h ▸ P.nodup
    have hu : u ∉ v :: rest := (List.nodup_cons.1 hnd).1
    have hmem : (v :: rest).getLast (by simp) ∈ v :: rest := List.getLast_mem (by simp)
    intro heq
    have hst : P.startVertex = u := by simp [startVertex, h]
    have hend : P.endVertex = (v :: rest).getLast (by simp) := by simp [endVertex, h]
    rw [hst, hend] at heq
    exact hu (heq ▸ hmem)

/-- The list of directed arcs traversed by `P`. -/
@[expose] def arcs (P : WeightedPath V) : List (V × V) :=
  listArcs P.vertices

theorem arcs_def (P : WeightedPath V) : P.arcs = listArcs P.vertices := rfl

/-- The arc list of a `WeightedPath` has no duplicates. -/
theorem arcs_nodup (P : WeightedPath V) : P.arcs.Nodup :=
  nodup_listArcs_of_nodup P.nodup

/-- Every arc of `P` is an arc of a digraph `D`. -/
@[expose] def IsPathIn (P : WeightedPath V) (D : Digraph V) : Prop :=
  ∀ e ∈ P.arcs, D.Adj e.1 e.2

theorem isPathIn_def (P : WeightedPath V) (D : Digraph V) :
    P.IsPathIn D = (∀ e ∈ P.arcs, D.Adj e.1 e.2) := rfl

/-- `P.IsPathIn D` holds if and only if every arc of `P` is an arc of `D`. -/
theorem isPathIn_iff (P : WeightedPath V) (D : Digraph V) :
    P.IsPathIn D ↔ ∀ e ∈ P.arcs, D.Adj e.1 e.2 :=
  Iff.rfl

/-- Contribution of a single weighted path `P` to the arc `(u, v)`. -/
@[expose] def arcWeight [DecidableEq V] (P : WeightedPath V) (u v : V) : ℝ :=
  if (u, v) ∈ P.arcs then P.weight else 0

theorem arcWeight_def [DecidableEq V] (P : WeightedPath V) (u v : V) :
    P.arcWeight u v = if (u, v) ∈ P.arcs then P.weight else 0 := rfl

@[simp]
theorem arcWeight_of_mem [DecidableEq V] (P : WeightedPath V) {u v : V} (h : (u, v) ∈ P.arcs) :
    P.arcWeight u v = P.weight := by
  simp [arcWeight, h]

@[simp]
theorem arcWeight_of_not_mem [DecidableEq V] (P : WeightedPath V) {u v : V}
    (h : (u, v) ∉ P.arcs) :
    P.arcWeight u v = 0 := by
  simp [arcWeight, h]

/-- Every arc weight contributed by `P` is nonnegative. -/
theorem arcWeight_nonneg [DecidableEq V] (P : WeightedPath V) (u v : V) :
    0 ≤ P.arcWeight u v := by
  dsimp [arcWeight]
  split_ifs
  · exact P.weight_pos.le
  · exact le_rfl

/-- Every arc weight contributed by `P` is bounded above by `P.weight`. -/
theorem arcWeight_le_weight [DecidableEq V] (P : WeightedPath V) (u v : V) :
    P.arcWeight u v ≤ P.weight := by
  dsimp [arcWeight]
  split_ifs
  · exact le_rfl
  · exact P.weight_pos.le

/-- The difference between outgoing and incoming weight of `P` at vertex `x`. -/
theorem sum_out_sub_in [Fintype V] [DecidableEq V] (P : WeightedPath V) (x : V) :
    (∑ y : V, P.arcWeight x y) - (∑ y : V, P.arcWeight y x) =
      (if x = P.startVertex then P.weight else 0) -
        (if x = P.endVertex then P.weight else 0) := by
  rcases h : P.vertices with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · exfalso; exact P.vertices_ne_nil h
  · exfalso; have := P.length_ge_two; simp [h] at this
  · have hnd : (u :: v :: rest).Nodup := h ▸ P.nodup
    have harcs : P.arcs = listArcs (u :: v :: rest) := by simp [arcs, h]
    have harcs_nd : (listArcs (u :: v :: rest)).Nodup := nodup_listArcs_of_nodup hnd
    have h1 : ∑ y : V, P.arcWeight x y =
        ((listArcs (u :: v :: rest)).countP (fun e ↦ e.1 = x) : ℝ) * P.weight := by
      have hcard : (Finset.univ.filter fun y : V ↦ (x, y) ∈ listArcs (u :: v :: rest)).card =
          (listArcs (u :: v :: rest)).countP (fun e ↦ e.1 = x) := by
        rw [List.countP_eq_length_filter]
        have hndf : ((listArcs (u :: v :: rest)).filter (fun e ↦ decide (e.1 = x))).Nodup :=
          harcs_nd.filter _
        rw [← List.toFinset_card_of_nodup hndf]
        refine Finset.card_bij (fun y _ ↦ (x, y)) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨hy, trivial⟩
        · intro y₁ _ y₂ _ heq
          exact (Prod.mk.inj heq).2
        · intro e he
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
          refine ⟨e.2, ?_, Prod.ext he.2.symm rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← he.2]
          exact he.1
      simp only [arcWeight, harcs, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, hcard]
    have h2 : ∑ y : V, P.arcWeight y x =
        ((listArcs (u :: v :: rest)).countP (fun e ↦ e.2 = x) : ℝ) * P.weight := by
      have hcard : (Finset.univ.filter fun y : V ↦ (y, x) ∈ listArcs (u :: v :: rest)).card =
          (listArcs (u :: v :: rest)).countP (fun e ↦ e.2 = x) := by
        rw [List.countP_eq_length_filter]
        have hndf : ((listArcs (u :: v :: rest)).filter (fun e ↦ decide (e.2 = x))).Nodup :=
          harcs_nd.filter _
        rw [← List.toFinset_card_of_nodup hndf]
        refine Finset.card_bij (fun y _ ↦ (y, x)) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨hy, trivial⟩
        · intro y₁ _ y₂ _ heq
          exact (Prod.mk.inj heq).1
        · intro e he
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
          refine ⟨e.1, ?_, Prod.ext rfl he.2.symm⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← he.2]
          exact he.1
      simp only [arcWeight, harcs, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, hcard]
    rw [h1, h2, ← sub_mul, sum_arcs_out_sub_in hnd x]
    have hst : P.startVertex = u := by simp [startVertex, h]
    have hend : P.endVertex = (u :: v :: rest).getLast (by simp) := by simp [endVertex, h]
    rw [hst, hend]
    split_ifs <;> ring

end WeightedPath

end SupportAndPaths

section MaximalPath

private theorem reflTransGen_getLast_of_mem {V : Type*} {D : Digraph V} {l : List V} (hne : l ≠ [])
    (harcs : ∀ e ∈ listArcs l, D.Adj e.1 e.2) {v : V} (hv : v ∈ l) :
    Relation.ReflTransGen D.Adj v (l.getLast hne) := by
  induction l generalizing v with
  | nil => exact absurd rfl hne
  | cons u tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hv
      subst hv
      exact Relation.ReflTransGen.refl
    | cons w rest =>
      have huw : D.Adj u w := harcs (u, w) (by simp)
      have hsub : ∀ e ∈ listArcs (w :: rest), D.Adj e.1 e.2 := fun e he ↦ harcs e (by simp [he])
      have hlast : (u :: w :: rest).getLast hne = (w :: rest).getLast (by simp) := rfl
      rw [hlast]
      rcases List.mem_cons.1 hv with rfl | htl
      · exact Relation.ReflTransGen.head huw (ih (by simp) hsub (by simp))
      · exact ih (by simp) hsub htl

private theorem reflTransGen_of_head_of_mem {V : Type*} {D : Digraph V} {l : List V} (hne : l ≠ [])
    (harcs : ∀ e ∈ listArcs l, D.Adj e.1 e.2) {v : V} (hv : v ∈ l) :
    Relation.ReflTransGen D.Adj (l.head hne) v := by
  induction l with
  | nil => exact absurd rfl hne
  | cons u tl ih =>
    simp only [List.head_cons]
    rcases List.mem_cons.1 hv with rfl | htl
    · exact Relation.ReflTransGen.refl
    · cases tl with
      | nil => simp at htl
      | cons w rest =>
        have huw : D.Adj u w := harcs (u, w) (by simp)
        have hsub : ∀ e ∈ listArcs (w :: rest), D.Adj e.1 e.2 := fun e he ↦ harcs e (by simp [he])
        exact Relation.ReflTransGen.head huw (ih (by simp) hsub htl)

private theorem listArcs_append {V : Type*} {l₁ l₂ : List V} (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) :
    listArcs (l₁ ++ l₂) =
      listArcs l₁ ++ [(l₁.getLast hne₁, l₂.head hne₂)] ++ listArcs l₂ := by
  induction l₁ with
  | nil => exact absurd rfl hne₁
  | cons u tl ih =>
    cases tl with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl hne₂
      | cons v rest => simp
    | cons w rest =>
      have hrec := ih (by simp)
      simp only [List.cons_append, listArcs_cons_cons, List.getLast_cons_cons] at hrec ⊢
      rw [hrec]

section FiniteMaximal

variable {V : Type*}

/-- In a finite acyclic digraph `D`, every vertex reaches back to a source (zero incoming arcs). -/
private theorem exists_path_from_source [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (a : V) :
    ∃ (l : List V) (hne : l ≠ []), l.Nodup ∧ l.getLast hne = a ∧
      (∀ e ∈ listArcs l, D.Adj e.1 e.2) ∧
      ∀ z : V, ¬ D.Adj z (l.head hne) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ (k : ℕ) (l : List V), (hne : l ≠ []) → l.Nodup → l.getLast hne = a →
      (∀ e ∈ listArcs l, D.Adj e.1 e.2) → Fintype.card V - l.length ≤ k →
      ∃ (l' : List V) (hne' : l' ≠ []), l'.Nodup ∧ l'.getLast hne' = a ∧
        (∀ e ∈ listArcs l', D.Adj e.1 e.2) ∧ ∀ z : V, ¬ D.Adj z (l'.head hne') by
    exact this (Fintype.card V) [a] (by simp) (List.nodup_singleton a) rfl (by simp) (by omega)
  intro k
  induction k with
  | zero =>
    intro l hne hnd hlast harcs hcard
    by_cases hex : ∃ z : V, D.Adj z (l.head hne)
    · exfalso
      obtain ⟨z, hz⟩ := hex
      have hlen : l.length ≤ Fintype.card V := hnd.length_le_card
      have hz_mem : z ∈ l := by
        have hfull : l.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd]; omega)
        have : z ∈ l.toFinset := hfull ▸ Finset.mem_univ z
        exact List.mem_toFinset.1 this
      have hreach : Relation.ReflTransGen D.Adj (l.head hne) z :=
        reflTransGen_of_head_of_mem hne harcs hz_mem
      exact hD z (Relation.TransGen.head' hz hreach)
    · push Not at hex
      exact ⟨l, hne, hnd, hlast, harcs, hex⟩
  | succ k ih =>
    intro l hne hnd hlast harcs hcard
    by_cases hex : ∃ z : V, D.Adj z (l.head hne)
    · obtain ⟨z, hz⟩ := hex
      have hz_not : z ∉ l := by
        intro hz_mem
        have hreach : Relation.ReflTransGen D.Adj (l.head hne) z :=
          reflTransGen_of_head_of_mem hne harcs hz_mem
        exact hD z (Relation.TransGen.head' hz hreach)
      have hlen_lt : l.length < Fintype.card V := by
        have hnd' : (z :: l).Nodup := List.nodup_cons.2 ⟨hz_not, hnd⟩
        have := hnd'.length_le_card
        simp only [List.length_cons] at this
        omega
      refine ih (z :: l) (by simp) (List.nodup_cons.2 ⟨hz_not, hnd⟩) ?_ ?_ ?_
      · cases l with
        | nil => exact absurd rfl hne
        | cons u tl => simpa using hlast
      · intro e he
        cases l with
        | nil => exact absurd rfl hne
        | cons u tl =>
          rw [listArcs_cons_cons, List.mem_cons] at he
          rcases he with rfl | hrest
          · simpa using hz
          · exact harcs e hrest
      · simp only [List.length_cons]
        omega
    · push Not at hex
      exact ⟨l, hne, hnd, hlast, harcs, hex⟩

/-- In a finite acyclic digraph `D`, every vertex extends forwards to a sink. -/
private theorem exists_path_to_sink [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (b : V) :
    ∃ (l : List V) (hne : l ≠ []), l.Nodup ∧ l.head hne = b ∧
      (∀ e ∈ listArcs l, D.Adj e.1 e.2) ∧
      ∀ z : V, ¬ D.Adj (l.getLast hne) z := by
  have hrev : D.reverse.IsAcyclic := (Digraph.isAcyclic_reverse_iff).2 hD
  obtain ⟨l, hne, hnd, hlast, harcs, hsrc⟩ := exists_path_from_source hrev b
  refine ⟨l.reverse, by simpa using hne, List.nodup_reverse.2 hnd, ?_, ?_, ?_⟩
  · rw [List.head_reverse]
    exact hlast
  · intro e he
    have hmem_rev : (e.2, e.1) ∈ listArcs l := by
      clear hlast harcs hsrc hnd hne hrev hD
      induction l with
      | nil => simp at he
      | cons u tl ih =>
        cases tl with
        | nil => simp at he
        | cons v rest =>
          have hrev_eq : (u :: v :: rest).reverse = (v :: rest).reverse ++ [u] := by simp
          rw [hrev_eq] at he
          have happ : ∀ (m : List V) (y : V) (hm : m ≠ []),
              listArcs (m ++ [y]) = listArcs m ++ [(m.getLast hm, y)] := by
            intro m y hm
            induction m with
            | nil => exact absurd rfl hm
            | cons p q ihq =>
              cases q with
              | nil => simp
              | cons r s =>
                have hrec := ihq (by simp : r :: s ≠ [])
                rw [List.cons_append, List.cons_append, listArcs_cons_cons, ← List.cons_append,
                  hrec]
                rfl
          rw [happ (v :: rest).reverse u (by simp), List.mem_append, List.mem_singleton] at he
          rcases he with h1 | h2
          · exact List.mem_cons_of_mem _ (ih h1)
          · rw [List.getLast_reverse] at h2
            simp only [List.head_cons] at h2
            have he' : e = (v, u) := h2
            rw [he']
            simp
    exact harcs (e.2, e.1) hmem_rev
  · intro z hz
    rw [List.getLast_reverse] at hz
    exact hsrc z hz

/-- Every positive-weight arc `(a, b)` in a finite acyclic digraph extends to a maximal simple
directed path from a source to a sink traversing `(a, b)`. -/
private theorem exists_maximal_path_through_arc [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    {a b : V} (hab : D.Adj a b) :
    ∃ (l : List V) (hne : l ≠ []), 2 ≤ l.length ∧ l.Nodup ∧ (a, b) ∈ listArcs l ∧
      (∀ e ∈ listArcs l, D.Adj e.1 e.2) ∧
      (∀ z : V, ¬ D.Adj z (l.head hne)) ∧
      (∀ z : V, ¬ D.Adj (l.getLast hne) z) := by
  classical
  obtain ⟨l₁, hne₁, hnd₁, hlast₁, harcs₁, hsrc₁⟩ := exists_path_from_source hD a
  obtain ⟨l₂, hne₂, hnd₂, hhead₂, harcs₂, hsink₂⟩ := exists_path_to_sink hD b
  have hdisj : ∀ z ∈ l₁, ∀ y ∈ l₂, z ≠ y := by
    intro z hz₁ y hy₂ rfl
    have h1 : Relation.ReflTransGen D.Adj z a :=
      hlast₁ ▸ reflTransGen_getLast_of_mem hne₁ harcs₁ hz₁
    have h2 : Relation.ReflTransGen D.Adj b z :=
      hhead₂ ▸ reflTransGen_of_head_of_mem hne₂ harcs₂ hy₂
    have h1' : Relation.TransGen D.Adj z b := Relation.TransGen.tail'_iff.2 ⟨a, h1, hab⟩
    rcases Relation.ReflTransGen.cases_head h2 with hbz | ⟨c, hbc, hcx⟩
    · exact hD z (hbz ▸ h1')
    · exact hD z (h1'.trans (Relation.TransGen.head' hbc hcx))
  have happ_ne : l₁ ++ l₂ ≠ [] := by simp [hne₁]
  have happ_nd : (l₁ ++ l₂).Nodup := List.nodup_append.2 ⟨hnd₁, hnd₂, hdisj⟩
  have hlen1 : 1 ≤ l₁.length := List.length_pos_of_ne_nil hne₁
  have hlen2 : 1 ≤ l₂.length := List.length_pos_of_ne_nil hne₂
  have happ_len : 2 ≤ (l₁ ++ l₂).length := by simp; omega
  have harcs_eq : listArcs (l₁ ++ l₂) =
      listArcs l₁ ++ [(l₁.getLast hne₁, l₂.head hne₂)] ++ listArcs l₂ :=
    listArcs_append hne₁ hne₂
  have hab_mem : (a, b) ∈ listArcs (l₁ ++ l₂) := by
    rw [harcs_eq, hlast₁, hhead₂]
    simp
  have harcs_all : ∀ e ∈ listArcs (l₁ ++ l₂), D.Adj e.1 e.2 := by
    intro e he
    rw [harcs_eq] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (h1 | rfl) | h2
    · exact harcs₁ e h1
    · rw [hlast₁, hhead₂]; exact hab
    · exact harcs₂ e h2
  have hhead_eq : (l₁ ++ l₂).head happ_ne = l₁.head hne₁ := List.head_append_of_ne_nil hne₁
  have hlast_eq : (l₁ ++ l₂).getLast happ_ne = l₂.getLast hne₂ := by
    simp [List.getLast_append_of_ne_nil, hne₂]
  refine ⟨l₁ ++ l₂, happ_ne, happ_len, happ_nd, hab_mem, harcs_all, ?_, ?_⟩
  · intro z; rw [hhead_eq]; exact hsrc₁ z
  · intro z; rw [hlast_eq]; exact hsink₂ z

end FiniteMaximal

end MaximalPath

section Decomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of strictly positive arcs in `w : V → V → ℝ`. -/
private noncomputable def posArcCount (w : V → V → ℝ) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun e ↦ 0 < w e.1 e.2).card

/-- Helper: peeling one minimal-weight maximal path `P` preserves nonnegativity, acyclicity,
strictly reduces `posArcCount`, and updates endpoint balances cleanly. -/
private theorem peel_maximal_path_step {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (hacyc : (supportDigraph w).IsAcyclic)
    (hex : ∃ e : V × V, 0 < w e.1 e.2) :
    ∃ (P : WeightedPath V) (w' : V → V → ℝ),
      P.IsPathIn (supportDigraph w) ∧
      (∀ u v, 0 ≤ w' u v) ∧
      (∀ u v, w' u v ≤ w u v) ∧
      (supportDigraph w').IsAcyclic ∧
      posArcCount w' < posArcCount w ∧
      (∀ u v, w u v = w' u v + P.arcWeight u v) ∧
      (∑ x : V, w x P.startVertex = 0) ∧
      (∑ y : V, w P.endVertex y = 0) ∧
      P.weight ≤ ∑ y : V, w P.startVertex y ∧
      P.weight ≤ ∑ x : V, w x P.endVertex ∧
      (∀ v : V, (∑ y : V, w' v y) - (∑ x : V, w' x v) =
        ((∑ y : V, w v y) - (∑ x : V, w x v)) -
          ((if v = P.startVertex then P.weight else 0) -
            (if v = P.endVertex then P.weight else 0))) := by
  let S : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun e ↦ 0 < w e.1 e.2
  have hSne : S.Nonempty := by obtain ⟨e, he⟩ := hex; exact ⟨e, by simp [S, he]⟩
  obtain ⟨e₀, he₀, he₀_min⟩ := S.exists_min_image (fun e ↦ w e.1 e.2) hSne
  have he₀_pos : 0 < w e₀.1 e₀.2 := (Finset.mem_filter.1 he₀).2
  set wstar : ℝ := w e₀.1 e₀.2
  obtain ⟨l, hne, hlen, hnd, he₀_mem, harcs, hsrc, hsink⟩ :=
    exists_maximal_path_through_arc hacyc ((supportDigraph_adj w e₀.1 e₀.2).mpr he₀_pos)
  let P : WeightedPath V :=
    { vertices := l, length_ge_two := hlen, nodup := hnd, weight := wstar, weight_pos := he₀_pos }
  have hP_start : P.startVertex = l.head hne := rfl
  have hP_end : P.endVertex = l.getLast hne := rfl
  let w' : V → V → ℝ := fun u v ↦ w u v - P.arcWeight u v
  have hw'_nonneg : ∀ u v, 0 ≤ w' u v := fun u v ↦ by
    dsimp [w', WeightedPath.arcWeight]
    split_ifs with hmem
    · have hadj : 0 < w u v := (supportDigraph_adj w u v).mp (harcs (u, v) hmem)
      have hmemS : (u, v) ∈ S := by simp [S, hadj]
      linarith [he₀_min (u, v) hmemS]
    · linarith [hw u v]
  have hw'_le : ∀ u v, w' u v ≤ w u v := fun u v ↦ by
    dsimp [w', WeightedPath.arcWeight]
    split_ifs <;> linarith [he₀_pos]
  have hacyc' : (supportDigraph w').IsAcyclic := hacyc.anti fun u v huv ↦ by
    rw [supportDigraph_adj] at huv ⊢
    linarith [hw'_le u v]
  have he₀_zero : w' e₀.1 e₀.2 = 0 := by
    have hm : (e₀.1, e₀.2) ∈ P.arcs := he₀_mem
    simp [w', WeightedPath.arcWeight, hm, P, wstar]
  have hcnt' : posArcCount w' < posArcCount w := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e₀, he₀, by simp [he₀_zero]⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      linarith [hw'_le e.1 e.2]
  have h_in_start : ∑ x : V, w x P.startVertex = 0 := Finset.sum_eq_zero fun x _ ↦ by
    have hnot := hsrc x
    rw [hP_start.symm] at hnot
    have hle : w x P.startVertex ≤ 0 := not_lt.1 (by simpa [supportDigraph_adj] using hnot)
    linarith [hw x P.startVertex]
  have h_out_end : ∑ y : V, w P.endVertex y = 0 := Finset.sum_eq_zero fun y _ ↦ by
    have hnot := hsink y
    rw [hP_end.symm] at hnot
    have hle : w P.endVertex y ≤ 0 := not_lt.1 (by simpa [supportDigraph_adj] using hnot)
    linarith [hw P.endVertex y]
  have h_out_start_ge : P.weight ≤ ∑ y : V, w P.startVertex y := by
    have hbal := P.sum_out_sub_in P.startVertex
    simp only [↓reduceIte, P.startVertex_ne_endVertex] at hbal
    have h_in_P : ∑ y : V, P.arcWeight y P.startVertex = 0 := Finset.sum_eq_zero fun y _ ↦ by
      dsimp [WeightedPath.arcWeight]
      split_ifs with hm
      · exact absurd (by simpa [hP_start] using harcs (y, P.startVertex) hm) (hsrc y)
      · rfl
    rw [h_in_P, sub_zero] at hbal
    have hle_sum : ∑ y : V, P.arcWeight P.startVertex y ≤ ∑ y : V, w P.startVertex y :=
      Finset.sum_le_sum fun y _ ↦ by
        have := hw'_nonneg P.startVertex y; dsimp [w'] at this; linarith
    linarith
  have h_in_end_ge : P.weight ≤ ∑ x : V, w x P.endVertex := by
    have hbal := P.sum_out_sub_in P.endVertex
    simp only [↓reduceIte, P.startVertex_ne_endVertex.symm] at hbal
    have h_out_P : ∑ y : V, P.arcWeight P.endVertex y = 0 := Finset.sum_eq_zero fun y _ ↦ by
      dsimp [WeightedPath.arcWeight]
      split_ifs with hm
      · exact absurd (by simpa [hP_end] using harcs (P.endVertex, y) hm) (hsink y)
      · rfl
    rw [h_out_P, zero_sub] at hbal
    have hle_sum : ∑ x : V, P.arcWeight x P.endVertex ≤ ∑ x : V, w x P.endVertex :=
      Finset.sum_le_sum fun x _ ↦ by
        have := hw'_nonneg x P.endVertex; dsimp [w'] at this; linarith
    linarith
  refine ⟨P, w', harcs, hw'_nonneg, hw'_le, hacyc', hcnt', fun u v ↦ by dsimp [w']; ring,
    h_in_start, h_out_end, h_out_start_ge, h_in_end_ge, fun v ↦ ?_⟩
  have hsub1 : ∑ y : V, w' v y = (∑ y : V, w v y) - ∑ y : V, P.arcWeight v y := by
    simp [w', Finset.sum_sub_distrib]
  have hsub2 : ∑ x : V, w' x v = (∑ x : V, w x v) - ∑ x : V, P.arcWeight x v := by
    simp [w', Finset.sum_sub_distrib]
  linarith [P.sum_out_sub_in v]

/-- Auxiliary strong induction proving weighted path decomposition by number of positive arcs. -/
private theorem exists_weightedPath_decomposition_aux :
    ∀ (k : ℕ) (w : V → V → ℝ),
      (∀ u v, 0 ≤ w u v) → (supportDigraph w).IsAcyclic → posArcCount w ≤ k →
      ∃ paths : List (WeightedPath V),
        (∀ P ∈ paths, P.IsPathIn (supportDigraph w)) ∧
        (∀ u v, w u v = (paths.map fun P ↦ P.arcWeight u v).sum) ∧
        (∀ v : V, ((paths.filter fun P ↦ P.startVertex = v).map WeightedPath.weight).sum =
          max ((∑ y, w v y) - (∑ x, w x v)) 0) ∧
        (∀ v : V, ((paths.filter fun P ↦ P.endVertex = v).map WeightedPath.weight).sum =
          max ((∑ x, w x v) - (∑ y, w v y)) 0) := by
  intro k
  induction k with
  | zero =>
    intro w hw hacyc hcnt
    have hzero : ∀ u v, w u v = 0 := fun u v ↦ by
      have h0 : ¬ 0 < w u v := fun hpos ↦ by
        have : 0 < posArcCount w := Finset.card_pos.2 ⟨(u, v), by simp [hpos]⟩
        omega
      linarith [hw u v]
    exact ⟨[], by simp, fun u v ↦ by simp [hzero u v],
      fun v ↦ by simp [hzero], fun v ↦ by simp [hzero]⟩
  | succ k ih =>
    intro w hw hacyc hcnt
    by_cases hex : ∃ e : V × V, 0 < w e.1 e.2
    · obtain ⟨P, w', hP_valid, hw'_nonneg, hw'_le, hacyc', hcnt', hw_split,
        h_in_start, h_out_end, h_out_start_ge, h_in_end_ge, hbal_w'⟩ :=
        peel_maximal_path_step hw hacyc hex
      obtain ⟨paths', hvalid', hdecomp', hstart', hend'⟩ := ih w' hw'_nonneg hacyc' (by omega)
      refine ⟨P :: paths', ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.1 hQ with rfl | hQ'
        · exact hP_valid
        · exact fun e he ↦ by
            have := hvalid' Q hQ' e he
            rw [supportDigraph_adj] at this ⊢
            linarith [hw'_le e.1 e.2]
      · intro u v
        simp only [List.map_cons, List.sum_cons]
        linarith [hw_split u v, hdecomp' u v]
      · intro v
        have hst := hstart' v
        rw [hbal_w' v] at hst
        by_cases hvs : v = P.startVertex
        · subst hvs
          have hsum_nonneg : 0 ≤ ∑ y : V, w P.startVertex y :=
            Finset.sum_nonneg fun y _ ↦ hw _ _
          rw [List.filter_cons_of_pos (by simp)]
          simp only [ite_true, P.startVertex_ne_endVertex, ite_false, sub_zero, List.map_cons,
            List.sum_cons, h_in_start] at hst ⊢
          rw [max_eq_left (by linarith : (0 : ℝ) ≤ (∑ y, w P.startVertex y) - P.weight)] at hst
          rw [max_eq_left hsum_nonneg]
          linarith
        · by_cases hve : v = P.endVertex
          · subst hve
            have hsum_nonneg : 0 ≤ ∑ x : V, w x P.endVertex :=
              Finset.sum_nonneg fun x _ ↦ hw _ _
            rw [List.filter_cons_of_neg (by simpa using Ne.symm P.startVertex_ne_endVertex.symm)]
            simp only [P.startVertex_ne_endVertex.symm, ite_false, ite_true, zero_sub,
              h_out_end] at hst ⊢
            rw [max_eq_right (by linarith : -(∑ x, w x P.endVertex) - -P.weight ≤ 0)] at hst
            rw [max_eq_right (by linarith : -(∑ x, w x P.endVertex) ≤ 0)]
            exact hst
          · rw [List.filter_cons_of_neg (by simpa using Ne.symm hvs)]
            simp only [hvs, hve, ite_false, sub_zero] at hst ⊢
            exact hst
      · intro v
        have hend := hend' v
        have hbal_neg : (∑ x : V, w' x v) - (∑ y : V, w' v y) =
            ((∑ x : V, w x v) - (∑ y : V, w v y)) +
              ((if v = P.startVertex then P.weight else 0) -
                (if v = P.endVertex then P.weight else 0)) := by linarith [hbal_w' v]
        rw [hbal_neg] at hend
        by_cases hve : v = P.endVertex
        · subst hve
          have hsum_nonneg : 0 ≤ ∑ x : V, w x P.endVertex :=
            Finset.sum_nonneg fun x _ ↦ hw _ _
          rw [List.filter_cons_of_pos (by simp)]
          simp only [P.startVertex_ne_endVertex.symm, ite_false, ite_true, zero_sub, List.map_cons,
            List.sum_cons, h_out_end, sub_zero] at hend ⊢
          rw [show ∑ x, w x P.endVertex + -P.weight = ∑ x, w x P.endVertex - P.weight by ring,
            max_eq_left (by linarith : (0 : ℝ) ≤ ∑ x, w x P.endVertex - P.weight)] at hend
          rw [max_eq_left hsum_nonneg]
          linarith
        · by_cases hvs : v = P.startVertex
          · subst hvs
            have hsum_nonneg : 0 ≤ ∑ y : V, w P.startVertex y :=
              Finset.sum_nonneg fun y _ ↦ hw _ _
            rw [List.filter_cons_of_neg (by simpa using Ne.symm P.startVertex_ne_endVertex)]
            simp only [ite_true, P.startVertex_ne_endVertex, ite_false, sub_zero, h_in_start,
              zero_sub] at hend ⊢
            rw [max_eq_right (by linarith : -(∑ y, w P.startVertex y) + P.weight ≤ 0)] at hend
            rw [max_eq_right (by linarith : -(∑ y, w P.startVertex y) ≤ 0)]
            exact hend
          · rw [List.filter_cons_of_neg (by simpa using Ne.symm hve)]
            simp only [hvs, hve, ite_false, sub_zero, add_zero] at hend ⊢
            exact hend
    · push Not at hex
      have hzero : ∀ u v, w u v = 0 := fun u v ↦ le_antisymm (hex (u, v)) (hw u v)
      exact ⟨[], by simp, fun u v ↦ by simp [hzero u v],
        fun v ↦ by simp [hzero], fun v ↦ by simp [hzero]⟩

/-- **Exact weighted path decomposition of a finite acyclic weighted digraph.** -/
theorem exists_weightedPath_decomposition (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (hacyc : (supportDigraph w).IsAcyclic) :
    ∃ paths : List (WeightedPath V),
      (∀ P ∈ paths, P.IsPathIn (supportDigraph w)) ∧
      (∀ u v, w u v = (paths.map fun P ↦ P.arcWeight u v).sum) ∧
      (∀ v : V, ((paths.filter fun P ↦ P.startVertex = v).map WeightedPath.weight).sum =
        max ((∑ y, w v y) - (∑ x, w x v)) 0) ∧
      (∀ v : V, ((paths.filter fun P ↦ P.endVertex = v).map WeightedPath.weight).sum =
        max ((∑ x, w x v) - (∑ y, w v y)) 0) :=
  exists_weightedPath_decomposition_aux (posArcCount w) w hw hacyc le_rfl

/-- **Nearly-balanced weighted DAG path decomposition with sharp non-strict inequalities
(`≤ ε v` and `≤ (1 / 2) * ∑ ε v`) and start/end exclusivity.** -/
theorem exists_weightedPath_decomposition_of_nearlyBalanced (w : V → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hacyc : (supportDigraph w).IsAcyclic) (ε : V → ℝ)
    (hbal : ∀ v, |∑ x, w x v - ∑ y, w v y| ≤ ε v) :
    ∃ paths : List (WeightedPath V),
      (∀ P ∈ paths, P.IsPathIn (supportDigraph w)) ∧
      (∀ u v, w u v = (paths.map fun P ↦ P.arcWeight u v).sum) ∧
      (paths.map WeightedPath.weight).sum ≤ (1 / 2 : ℝ) * ∑ v, ε v ∧
      (∀ v, ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
        WeightedPath.weight).sum ≤ ε v) ∧
      (∀ v, ∑ x, w x v ≤ ∑ y, w v y → ∀ P ∈ paths, P.endVertex ≠ v) ∧
      (∀ v, ∑ y, w v y ≤ ∑ x, w x v → ∀ P ∈ paths, P.startVertex ≠ v) := by
  obtain ⟨paths, hvalid, hdecomp, hstart, hend⟩ :=
    exists_weightedPath_decomposition w hw hacyc
  have hvertex (v : V) :
      ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
        WeightedPath.weight).sum ≤ ε v := by
    have hsplit :
        ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
          WeightedPath.weight).sum ≤
          ((paths.filter fun P ↦ P.startVertex = v).map WeightedPath.weight).sum +
            ((paths.filter fun P ↦ P.endVertex = v).map WeightedPath.weight).sum := by
      clear hvalid hdecomp hstart hend hbal hacyc hw
      induction paths with
      | nil => simp
      | cons P tl ih =>
        by_cases h1 : P.startVertex = v <;> by_cases h2 : P.endVertex = v
        · exfalso; exact P.startVertex_ne_endVertex (h1.trans h2.symm)
        · simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, or_false, List.map_cons, List.sum_cons]
          linarith
        · simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, false_or, List.map_cons, List.sum_cons]
          linarith
        · simp only [List.filter_cons, h1, h2, or_self, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          exact ih
    rw [hstart v, hend v] at hsplit
    have habs : max ((∑ y, w v y) - (∑ x, w x v)) 0 +
        max ((∑ x, w x v) - (∑ y, w v y)) 0 = |∑ x, w x v - ∑ y, w v y| := by
      rcases le_total (∑ x, w x v) (∑ y, w v y) with h | h
      · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h),
          abs_of_nonpos (sub_nonpos.2 h)]
        ring
      · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h),
          abs_of_nonneg (sub_nonneg.2 h)]
        ring
    linarith [hbal v]
  have hsum_double :
      (2 : ℝ) * (paths.map WeightedPath.weight).sum ≤ ∑ v : V, ε v := by
    have hsum_v :
        (∑ v : V, ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
          WeightedPath.weight).sum) ≤ ∑ v : V, ε v :=
      Finset.sum_le_sum fun v _ ↦ hvertex v
    have hdouble :
        (2 : ℝ) * (paths.map WeightedPath.weight).sum =
          ∑ v : V, ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
            WeightedPath.weight).sum := by
      clear hvertex hsum_v hvalid hdecomp hstart hend hbal hacyc hw
      induction paths with
      | nil => simp
      | cons P tl ih =>
        have hsum_ind :
            (∑ v : V, (if P.startVertex = v ∨ P.endVertex = v then P.weight else 0)) =
              2 * P.weight := by
          have hne : P.startVertex ≠ P.endVertex := P.startVertex_ne_endVertex
          have hset : (∑ v : V, (if P.startVertex = v ∨ P.endVertex = v then P.weight else 0)) =
              (∑ v : V, (if P.startVertex = v then P.weight else 0)) +
                (∑ v : V, (if P.endVertex = v then P.weight else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases h1 : P.startVertex = v <;> by_cases h2 : P.endVertex = v
            · exact absurd (h1.trans h2.symm) hne
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          rw [hset]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        have hstep :
            (∑ v : V, ((List.filter (fun Q ↦ Q.startVertex = v ∨ Q.endVertex = v)
              (P :: tl)).map WeightedPath.weight).sum) =
              (∑ v : V, (if P.startVertex = v ∨ P.endVertex = v then P.weight else 0)) +
                ∑ v : V, ((List.filter (fun Q ↦ Q.startVertex = v ∨ Q.endVertex = v) tl).map
                  WeightedPath.weight).sum := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : P.startVertex = v ∨ P.endVertex = v <;> simp [hv]
        rw [hstep, hsum_ind, ← ih]
        simp only [List.map_cons, List.sum_cons]
        ring
    linarith
  have hno_end (v : V) (hv : ∑ x, w x v ≤ ∑ y, w v y) : ∀ P ∈ paths, P.endVertex ≠ v := by
    have h0 : ((paths.filter fun P ↦ P.endVertex = v).map WeightedPath.weight).sum = 0 := by
      rw [hend v, max_eq_right (sub_nonpos.2 hv)]
    intro P hP heq
    have hmem : P.weight ∈ (paths.filter fun Q ↦ Q.endVertex = v).map WeightedPath.weight :=
      List.mem_map.2 ⟨P, List.mem_filter.2 ⟨hP, decide_eq_true heq⟩, rfl⟩
    have hle : P.weight ≤
        ((paths.filter fun Q ↦ Q.endVertex = v).map WeightedPath.weight).sum :=
      List.single_le_sum (fun x hx ↦ by
        obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hx
        exact Q.weight_pos.le) _ hmem
    linarith [P.weight_pos]
  have hno_start (v : V) (hv : ∑ y, w v y ≤ ∑ x, w x v) : ∀ P ∈ paths, P.startVertex ≠ v := by
    have h0 : ((paths.filter fun P ↦ P.startVertex = v).map WeightedPath.weight).sum = 0 := by
      rw [hstart v, max_eq_right (sub_nonpos.2 hv)]
    intro P hP heq
    have hmem : P.weight ∈ (paths.filter fun Q ↦ Q.startVertex = v).map WeightedPath.weight :=
      List.mem_map.2 ⟨P, List.mem_filter.2 ⟨hP, decide_eq_true heq⟩, rfl⟩
    have hle : P.weight ≤
        ((paths.filter fun Q ↦ Q.startVertex = v).map WeightedPath.weight).sum :=
      List.single_le_sum (fun x hx ↦ by
        obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hx
        exact Q.weight_pos.le) _ hmem
    linarith [P.weight_pos]
  exact ⟨paths, hvalid, hdecomp, by linarith, hvertex, hno_end, hno_start⟩

/-- **Strict `<` variant of nearly-balanced weighted DAG path decomposition** when `V` is
nonempty and the imbalance bound `|∑ x, w x v - ∑ y, w v y| < ε v` holds strictly at every
vertex `v`, preserving start/end sign exclusivity. -/
theorem exists_weightedPath_decomposition_strict [Nonempty V] (w : V → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hacyc : (supportDigraph w).IsAcyclic) (ε : V → ℝ)
    (hbal : ∀ v, |∑ x, w x v - ∑ y, w v y| < ε v) :
    ∃ paths : List (WeightedPath V),
      (∀ P ∈ paths, P.IsPathIn (supportDigraph w)) ∧
      (∀ u v, w u v = (paths.map fun P ↦ P.arcWeight u v).sum) ∧
      (paths.map WeightedPath.weight).sum < (1 / 2 : ℝ) * ∑ v, ε v ∧
      (∀ v, ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
        WeightedPath.weight).sum < ε v) ∧
      (∀ v, ∑ x, w x v ≤ ∑ y, w v y → ∀ P ∈ paths, P.endVertex ≠ v) ∧
      (∀ v, ∑ y, w v y ≤ ∑ x, w x v → ∀ P ∈ paths, P.startVertex ≠ v) := by
  let δ : V → ℝ := fun v ↦ |∑ x, w x v - ∑ y, w v y|
  obtain ⟨paths, hvalid, hdecomp, hsum, hv, hno_end, hno_start⟩ :=
    exists_weightedPath_decomposition_of_nearlyBalanced w hw hacyc δ (fun _ ↦ le_rfl)
  refine ⟨paths, hvalid, hdecomp, ?_, fun v ↦ (hv v).trans_lt (hbal v), hno_end, hno_start⟩
  have hsum_lt : ∑ v : V, δ v < ∑ v : V, ε v :=
    Finset.sum_lt_sum (fun v _ ↦ (hbal v).le) ⟨Classical.arbitrary V, Finset.mem_univ _, hbal _⟩
  linarith

end Decomposition

section CyclePeeling

variable {V : Type*}

/-- A weighted simple directed cycle on `V`: a nonempty list of distinct vertices `u₀ :: rest`
wrapping back from `getLast` to `u₀`, carrying a positive weight. -/
@[ext]
structure WeightedCycle (V : Type*) where
  /-- Distinct vertices of the cycle in order. -/
  vertices : List V
  /-- Nonempty vertex list. -/
  nonempty : vertices ≠ []
  /-- Vertices are pairwise distinct. -/
  nodup : vertices.Nodup
  /-- Positive cycle weight. -/
  weight : ℝ
  /-- Positivity of the weight. -/
  weight_pos : 0 < weight

namespace WeightedCycle

/-- Directed arcs of a simple cycle, including the closing arc from `getLast` to `head`. -/
@[expose] def arcs (C : WeightedCycle V) : List (V × V) :=
  listArcs C.vertices ++ [(C.vertices.getLast C.nonempty, C.vertices.head C.nonempty)]

theorem arcs_def (C : WeightedCycle V) :
    C.arcs =
      listArcs C.vertices ++ [(C.vertices.getLast C.nonempty, C.vertices.head C.nonempty)] := rfl

/-- The arc list of a `WeightedCycle` has no duplicates. -/
theorem arcs_nodup (C : WeightedCycle V) : C.arcs.Nodup := by
  classical
  rcases hl : C.vertices with _ | ⟨v₀, rest⟩
  · exact absurd hl C.nonempty
  · cases rest with
    | nil => rw [arcs_def]; simp [hl]
    | cons v₁ tl =>
      have hnd : (v₀ :: v₁ :: tl).Nodup := hl ▸ C.nodup
      rw [arcs_def]
      simp only [hl]
      refine List.nodup_append.2 ⟨nodup_listArcs_of_nodup hnd, List.nodup_singleton _,
        fun e he b hmem heb ↦ ?_⟩
      rw [List.mem_singleton] at hmem
      rw [heb, hmem] at he
      have hv0_mem : v₀ ∈ v₁ :: tl := by
        rw [listArcs_cons_cons, List.mem_cons] at he
        rcases he with heq | hrest
        · simp only [List.head_cons, Prod.mk.injEq] at heq
          exact heq.2 ▸ List.mem_cons_self
        · exact (mem_of_mem_listArcs hrest).2
      exact (List.nodup_cons.1 hnd).1 hv0_mem

/-- Contribution of `C` to arc `(u, v)`. -/
@[expose] def arcWeight [DecidableEq V] (C : WeightedCycle V) (u v : V) : ℝ :=
  if (u, v) ∈ C.arcs then C.weight else 0

theorem arcWeight_def [DecidableEq V] (C : WeightedCycle V) (u v : V) :
    C.arcWeight u v = if (u, v) ∈ C.arcs then C.weight else 0 := rfl

@[simp]
theorem arcWeight_of_mem [DecidableEq V] (C : WeightedCycle V) {u v : V} (h : (u, v) ∈ C.arcs) :
    C.arcWeight u v = C.weight := by
  simp [arcWeight, h]

@[simp]
theorem arcWeight_of_not_mem [DecidableEq V] (C : WeightedCycle V) {u v : V}
    (h : (u, v) ∉ C.arcs) :
    C.arcWeight u v = 0 := by
  simp [arcWeight, h]

/-- Every arc weight contributed by a cycle `C` is nonnegative. -/
theorem arcWeight_nonneg [DecidableEq V] (C : WeightedCycle V) (u v : V) :
    0 ≤ C.arcWeight u v := by
  dsimp [arcWeight]
  split_ifs
  · exact C.weight_pos.le
  · exact le_rfl

/-- Every weighted cycle is balanced at every vertex (`out-weight = in-weight`). -/
theorem sum_out_eq_sum_in [Fintype V] [DecidableEq V] (C : WeightedCycle V) (x : V) :
    ∑ y : V, C.arcWeight x y = ∑ y : V, C.arcWeight y x := by
  rcases C with ⟨verts, hne, hnd, wt, hwt⟩
  cases verts with
  | nil => exact absurd rfl hne
  | cons u tl =>
    cases tl with
    | nil =>
      let C1 : WeightedCycle V := ⟨[u], hne, hnd, wt, hwt⟩
      have harcs : C1.arcs = [(u, u)] := by simp [C1, arcs]
      change ∑ y : V, C1.arcWeight x y = ∑ y : V, C1.arcWeight y x
      simp only [arcWeight, harcs, List.mem_singleton]
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu]
    | cons v rest =>
      have hlast_not : ((u :: v :: rest).getLast hne, u) ∉ listArcs (u :: v :: rest) := by
        intro hm
        have hu_not : u ∉ v :: rest := (List.nodup_cons.1 hnd).1
        rw [listArcs_cons_cons, List.mem_cons] at hm
        rcases hm with heq | hrest
        · have huv : v = u := (Prod.mk.inj heq).2.symm
          exact hu_not (huv ▸ by simp)
        · exact hu_not (mem_of_mem_listArcs hrest).2
      let C0 : WeightedCycle V := ⟨u :: v :: rest, hne, hnd, wt, hwt⟩
      have harcs_eq : C0.arcs =
          listArcs (u :: v :: rest) ++ [((u :: v :: rest).getLast hne, u)] := rfl
      have harcs_nd : C0.arcs.Nodup := by
        rw [harcs_eq]
        exact (nodup_listArcs_of_nodup hnd).append (List.nodup_singleton _)
          (fun e he₁ he₂ ↦ by simp only [List.mem_singleton] at he₂; exact hlast_not (he₂ ▸ he₁))
      have hcard1 :
          (Finset.univ.filter fun y : V ↦ (x, y) ∈ C0.arcs).card =
            C0.arcs.countP (fun e ↦ e.1 = x) := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (harcs_nd.filter _)]
        refine Finset.card_bij (fun y _ ↦ (x, y))
          (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                         simp [List.mem_toFinset, hy])
          (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)
          (fun e he ↦ by
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
            exact ⟨e.2, by simp [← he.2, he.1], Prod.ext he.2.symm rfl⟩)
      have hcard2 :
          (Finset.univ.filter fun y : V ↦ (y, x) ∈ C0.arcs).card =
            C0.arcs.countP (fun e ↦ e.2 = x) := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (harcs_nd.filter _)]
        refine Finset.card_bij (fun y _ ↦ (y, x))
          (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                         simp [List.mem_toFinset, hy])
          (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1)
          (fun e he ↦ by
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
            exact ⟨e.1, by simp [← he.2, he.1], Prod.ext rfl he.2.symm⟩)
      have h1 : ∑ y : V, C0.arcWeight x y =
          (C0.arcs.countP (fun e ↦ e.1 = x) : ℝ) * wt := by
        simp only [arcWeight, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, hcard1]
        rfl
      have h2 : ∑ y : V, C0.arcWeight y x =
          (C0.arcs.countP (fun e ↦ e.2 = x) : ℝ) * wt := by
        simp only [arcWeight, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, hcard2]
        rfl
      change ∑ y : V, C0.arcWeight x y = ∑ y : V, C0.arcWeight y x
      rw [h1, h2]
      congr 1
      have hbal := sum_arcs_out_sub_in hnd x
      rw [harcs_eq, List.countP_append, List.countP_append, List.countP_singleton,
        List.countP_singleton]
      push_cast
      set last := (u :: v :: rest).getLast hne
      have hne_ul : u ≠ last := fun heq ↦
        (List.nodup_cons.1 hnd).1 (heq ▸ List.getLast_mem (by simp) : u ∈ v :: rest)
      by_cases hxu : x = u <;> by_cases hxl : x = last
      · exact absurd (hxu.symm.trans hxl) hne_ul
      · subst hxu
        simp only [ite_true, hxl, ite_false, decide_true,
          decide_eq_false (Ne.symm hxl), Bool.false_eq_true] at hbal ⊢
        linarith
      · subst hxl
        simp only [hxu, ite_false, ite_true, decide_true,
          decide_eq_false (Ne.symm hxu), Bool.false_eq_true] at hbal ⊢
        linarith
      · simp only [hxu, hxl, ite_false, decide_eq_false (Ne.symm hxu),
          decide_eq_false (Ne.symm hxl), Bool.false_eq_true] at hbal ⊢
        linarith

end WeightedCycle

section CycleAux

/-- Extract a simple directed cycle from a non-acyclic digraph. -/
private theorem exists_simple_cycle_of_not_isAcyclic {D : Digraph V} (hnot : ¬ D.IsAcyclic) :
    ∃ (l : List V) (hne : l ≠ []), l.Nodup ∧
      ∀ e ∈ listArcs l ++ [(l.getLast hne, l.head hne)], D.Adj e.1 e.2 := by
  classical
  rw [Digraph.isAcyclic_iff] at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  have hwalk : ∀ {a b : V}, Relation.TransGen D.Adj a b →
      ∃ (l : List V) (hne : l ≠ []), l.head hne = a ∧ D.Adj (l.getLast hne) b ∧
        ∀ e ∈ listArcs l, D.Adj e.1 e.2 := by
    intro a b hab
    induction hab using Relation.TransGen.head_induction_on with
    | @single a' h => exact ⟨[a'], by simp, rfl, h, by simp⟩
    | @head a' c hac _ ih =>
      obtain ⟨l, hne, hhead, hlast, harcs⟩ := ih
      refine ⟨a' :: l, by simp, rfl, ?_, ?_⟩
      · cases l with
        | nil => exact absurd rfl hne
        | cons u tl => simpa using hlast
      · intro e he
        cases l with
        | nil => exact absurd rfl hne
        | cons u tl =>
          rw [listArcs_cons_cons, List.mem_cons] at he
          rcases he with rfl | hrest
          · simpa [← hhead] using hac
          · exact harcs e hrest
  have hex : ∃ n : ℕ, ∃ (l : List V) (hne : l ≠ []), l.length = n ∧
      (∀ e ∈ listArcs l ++ [(l.getLast hne, l.head hne)], D.Adj e.1 e.2) := by
    obtain ⟨l, hne, hhead, hlast, harcs⟩ := hwalk hv₀
    refine ⟨l.length, l, hne, rfl, fun e he ↦ ?_⟩
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with h1 | rfl
    · exact harcs e h1
    · rwa [hhead]
  let n := Nat.find hex
  obtain ⟨l, hne, hlen, harcs⟩ := Nat.find_spec hex
  refine ⟨l, hne, ?_, harcs⟩
  by_contra hnot_nd
  have hmem_split : ∃ (p q r : List V) (x : V), l = p ++ [x] ++ q ++ [x] ++ r := by
    clear hex hlen harcs hne n
    induction l with
    | nil => simp at hnot_nd
    | cons a tl ih =>
      rw [List.nodup_cons] at hnot_nd
      by_cases ha : a ∈ tl
      · obtain ⟨q, r, hqr⟩ := List.mem_iff_append.1 ha
        exact ⟨[], q, r, a, by simp [hqr]⟩
      · have htl : ¬ tl.Nodup := fun h ↦ hnot_nd ⟨ha, h⟩
        obtain ⟨p, q, r, x, hx⟩ := ih htl
        exact ⟨a :: p, q, r, x, by simp [hx]⟩
  obtain ⟨p, q, r, x, rfl⟩ := hmem_split
  let c := x :: q
  have hc_ne : c ≠ [] := by simp [c]
  have hc_len : c.length < n := by
    change c.length < Nat.find hex
    rw [← hlen]
    simp [c]
    omega
  have hc_arcs : ∀ e ∈ listArcs c ++ [(c.getLast hc_ne, c.head hc_ne)], D.Adj e.1 e.2 := by
    have hsub : listArcs c ⊆ listArcs (p ++ [x] ++ q ++ [x] ++ r) := by
      have h1 : listArcs (x :: q) ⊆ listArcs (c ++ x :: r) := by
        intro e he
        have hxr : x :: r ≠ [] := List.cons_ne_nil x r
        rw [listArcs_append hc_ne hxr]
        exact List.mem_append_left _ (List.mem_append_left _ he)
      intro e he
      have he1 := h1 he
      have h_eq : p ++ [x] ++ q ++ [x] ++ r = p ++ (c ++ x :: r) := by simp [c, List.append_assoc]
      rw [h_eq]
      by_cases hp : p = []
      · simp [hp, he1]
      · have hcxr : c ++ x :: r ≠ [] := by simp [c]
        rw [listArcs_append hp hcxr]
        exact List.mem_append_right _ he1
    have hclose : D.Adj (c.getLast hc_ne) (c.head hc_ne) := by
      have h_eq : p ++ [x] ++ q ++ [x] ++ r = (p ++ c) ++ (x :: r) := by
        simp [c, List.append_assoc]
      have hpc_ne : p ++ c ≠ [] := by simp [c]
      have happ := listArcs_append hpc_ne (List.cons_ne_nil x r)
      have hmem_pair : ((p ++ c).getLast hpc_ne, (x :: r).head (List.cons_ne_nil x r)) ∈
          listArcs (p ++ [x] ++ q ++ [x] ++ r) := by
        rw [h_eq, happ]
        simp
      have hlast_eq : (p ++ c).getLast hpc_ne = c.getLast hc_ne := by
        simp [List.getLast_append_of_ne_nil, hc_ne]
      rw [hlast_eq, List.head_cons] at hmem_pair
      exact harcs _ (List.mem_append_left _ hmem_pair)
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with h1 | rfl
    · exact harcs e (List.mem_append_left _ (hsub h1))
    · exact hclose
  exact Nat.find_min hex hc_len ⟨c, hc_ne, rfl, hc_arcs⟩

/-- Auxiliary strong induction for cycle peeling. -/
private theorem exists_acyclic_cycle_peeling_aux [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (w : V → V → ℝ), (∀ u v, 0 ≤ w u v) → posArcCount w ≤ k →
      ∃ (w' : V → V → ℝ) (cycles : List (WeightedCycle V)),
        (∀ u v, 0 ≤ w' u v) ∧
        (supportDigraph w').IsAcyclic ∧
        (∀ u v, w u v = w' u v + (cycles.map fun C ↦ C.arcWeight u v).sum) ∧
        (∀ v, (∑ y, w' v y) - (∑ x, w' x v) = (∑ y, w v y) - (∑ x, w x v)) := by
  intro k
  induction k with
  | zero =>
    intro w hw hcnt
    have hzero : ∀ u v, w u v = 0 := fun u v ↦ by
      have h0 : ¬ 0 < w u v := fun hpos ↦ by
        have : 0 < posArcCount w := Finset.card_pos.2 ⟨(u, v), by simp [hpos]⟩
        omega
      linarith [hw u v]
    have hacyc : (supportDigraph w).IsAcyclic := fun v h ↦ by
      cases h with
      | single hadj => rw [supportDigraph_adj, hzero] at hadj; linarith
      | tail _ hadj => rw [supportDigraph_adj, hzero] at hadj; linarith
    exact ⟨w, [], hw, hacyc, fun u v ↦ by simp, fun v ↦ rfl⟩
  | succ k ih =>
    intro w hw hcnt
    by_cases hacyc : (supportDigraph w).IsAcyclic
    · exact ⟨w, [], hw, hacyc, fun u v ↦ by simp, fun v ↦ rfl⟩
    · obtain ⟨l, hne, hnd, harcs⟩ := exists_simple_cycle_of_not_isAcyclic hacyc
      let C0 : WeightedCycle V :=
        { vertices := l
          nonempty := hne
          nodup := hnd
          weight := 1
          weight_pos := one_pos }
      let S : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun e ↦ e ∈ C0.arcs
      have hSne : S.Nonempty := ⟨(l.getLast hne, l.head hne), by simp [S, C0, WeightedCycle.arcs]⟩
      obtain ⟨e₀, he₀, he₀_min⟩ := S.exists_min_image (fun e ↦ w e.1 e.2) hSne
      have he₀_mem : e₀ ∈ C0.arcs := (Finset.mem_filter.1 he₀).2
      have he₀_pos : 0 < w e₀.1 e₀.2 :=
        (supportDigraph_adj w e₀.1 e₀.2).mp (harcs e₀ he₀_mem)
      let C : WeightedCycle V :=
        { vertices := l
          nonempty := hne
          nodup := hnd
          weight := w e₀.1 e₀.2
          weight_pos := he₀_pos }
      have hCarcs : C.arcs = C0.arcs := rfl
      let w₁ : V → V → ℝ := fun u v ↦ w u v - C.arcWeight u v
      have hw₁_nonneg : ∀ u v, 0 ≤ w₁ u v := fun u v ↦ by
        dsimp [w₁, WeightedCycle.arcWeight]
        split_ifs with hm
        · have hmS : (u, v) ∈ S := by simp [S, ← hCarcs, hm]
          linarith [he₀_min (u, v) hmS]
        · linarith [hw u v]
      have hw₁_le : ∀ u v, w₁ u v ≤ w u v := fun u v ↦ by
        dsimp [w₁, WeightedCycle.arcWeight]
        split_ifs <;> linarith [C.weight_pos]
      have hcnt₁ : posArcCount w₁ < posArcCount w := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨e₀, ?_, ?_⟩
          · simp [he₀_pos]
          · have hm' : (e₀.1, e₀.2) ∈ C.arcs := hCarcs ▸ he₀_mem
            simp [w₁, WeightedCycle.arcWeight, hm', C]
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          linarith [hw₁_le e.1 e.2]
      obtain ⟨w', cycles, hw', hacyc', hdecomp, hbal⟩ := ih w₁ hw₁_nonneg (by omega)
      refine ⟨w', C :: cycles, hw', hacyc', ?_, ?_⟩
      · intro u v
        have hd := hdecomp u v
        dsimp [w₁] at hd
        simp only [List.map_cons, List.sum_cons]
        linarith
      · intro v
        rw [hbal v]
        have hc_bal := C.sum_out_eq_sum_in v
        dsimp [w₁]
        simp only [Finset.sum_sub_distrib]
        linarith

/-- **Cycle-peeling lemma for nonnegative finite weighted digraphs.** -/
theorem exists_acyclic_cycle_peeling [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) :
    ∃ (w' : V → V → ℝ) (cycles : List (WeightedCycle V)),
      (∀ u v, 0 ≤ w' u v) ∧
      (supportDigraph w').IsAcyclic ∧
      (∀ u v, w u v = w' u v + (cycles.map fun C ↦ C.arcWeight u v).sum) ∧
      (∀ v, (∑ y, w' v y) - (∑ x, w' x v) = (∑ y, w v y) - (∑ x, w x v)) :=
  exists_acyclic_cycle_peeling_aux (posArcCount w) w hw le_rfl

end CycleAux

end CyclePeeling

section Witnesses

/-- Concrete nontrivial witnesses on `Fin 2` and `Fin 3` demonstrating tightness of the
nearly-balanced bounds on `Fin 2` and decomposition on a `Fin 3` DAG. -/
private theorem exists_nontrivial_weightedPath_decomposition_witness :
    (∃ (w : Fin 2 → Fin 2 → ℝ) (ε : Fin 2 → ℝ) (paths : List (WeightedPath (Fin 2))),
      (∀ u v, 0 ≤ w u v) ∧ (supportDigraph w).IsAcyclic ∧
      (∀ v, |∑ x, w x v - ∑ y, w v y| ≤ ε v) ∧
      (∀ u v, w u v = (paths.map fun P ↦ P.arcWeight u v).sum) ∧
      (paths.map WeightedPath.weight).sum = (1 / 2 : ℝ) * ∑ v, ε v ∧
      ((paths.filter fun P ↦ P.startVertex = 0 ∨ P.endVertex = 0).map
        WeightedPath.weight).sum = ε 0) ∧
    (∃ (w : Fin 3 → Fin 3 → ℝ) (ε : Fin 3 → ℝ),
      (∀ u v, 0 ≤ w u v) ∧ (supportDigraph w).IsAcyclic ∧
      (∀ v, |∑ x, w x v - ∑ y, w v y| ≤ ε v) ∧
      ∃ paths : List (WeightedPath (Fin 3)),
        (∀ u v, w u v = (paths.map fun P ↦ P.arcWeight u v).sum) ∧
        (paths.map WeightedPath.weight).sum ≤ (1 / 2 : ℝ) * ∑ v, ε v) := by
  constructor
  · let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0
    let ε : Fin 2 → ℝ := ![1, 1]
    have hw : ∀ u v, 0 ≤ w u v := fun u v ↦ by dsimp [w]; split_ifs <;> norm_num
    have hacyc : (supportDigraph w).IsAcyclic := by
      intro v h
      have hstep : ∀ a b : Fin 2, (supportDigraph w).Adj a b → a = 0 ∧ b = 1 := by
        intro a b hab
        rw [supportDigraph_adj] at hab
        dsimp [w] at hab
        split_ifs at hab with h01
        · exact h01
        · linarith
      have htrans :
          ∀ a b : Fin 2, Relation.TransGen (supportDigraph w).Adj a b → a = 0 ∧ b = 1 := by
        intro a b hab
        induction hab with
        | single h1 => exact hstep _ _ h1
        | tail _ h2 ih =>
          have h01 := hstep _ _ h2
          exact absurd (ih.2.symm.trans h01.1) (by decide)
      have := htrans v v h
      exact absurd (this.1.symm.trans this.2) (by decide)
    let P : WeightedPath (Fin 2) :=
      { vertices := [0, 1]
        length_ge_two := by simp
        nodup := by simp
        weight := 1
        weight_pos := one_pos }
    refine ⟨w, ε, [P], hw, hacyc, ?_, ?_, ?_, ?_⟩
    · intro v
      fin_cases v <;> simp [w, ε]
    · intro u v
      fin_cases u <;> fin_cases v <;>
        simp [w, P, WeightedPath.arcWeight, WeightedPath.arcs, listArcs]
    · simp [P, ε]
      norm_num
    · simp [P, ε, WeightedPath.startVertex, WeightedPath.endVertex]
  · let w : Fin 3 → Fin 3 → ℝ := fun u v ↦
      if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 2 then 3 else 0
    let ε : Fin 3 → ℝ := ![2, 1, 3]
    have hw : ∀ u v, 0 ≤ w u v := fun u v ↦ by dsimp [w]; split_ifs <;> norm_num
    have hacyc : (supportDigraph w).IsAcyclic := by
      intro v h
      have hlt : ∀ a b : Fin 3, (supportDigraph w).Adj a b → a < b := by
        intro a b hab
        rw [supportDigraph_adj] at hab
        dsimp [w] at hab
        split_ifs at hab with h01 h12
        · rw [h01.1, h01.2]; decide
        · rw [h12.1, h12.2]; decide
        · linarith
      have hlt' : ∀ a b : Fin 3, Relation.TransGen (supportDigraph w).Adj a b → a < b := by
        intro a b hab
        induction hab with
        | single h1 => exact hlt _ _ h1
        | tail _ h2 ih => exact lt_trans ih (hlt _ _ h2)
      exact (hlt' v v h).ne rfl
    have hbal : ∀ v, |∑ x, w x v - ∑ y, w v y| ≤ ε v := by
      intro v
      fin_cases v <;> simp [w, ε]
      norm_num
    obtain ⟨paths, _, hdecomp, hsum, _, _, _⟩ :=
      exists_weightedPath_decomposition_of_nearlyBalanced w hw hacyc ε hbal
    exact ⟨w, ε, hw, hacyc, hbal, paths, hdecomp, hsum⟩

/-- Negative `[Nontrivial]` witnesses on `Fin 2`: an invalid path failing `IsPathIn` and a
symmetric 2-cycle weight matrix failing acyclicity whose cycle peeling yields nonempty cycles
and a zero acyclic residual. -/
private theorem exists_nontrivial_weightedPath_negative_witness :
    (∃ (w : Fin 2 → Fin 2 → ℝ) (P : WeightedPath (Fin 2)),
      (∀ u v, 0 ≤ w u v) ∧ ¬ P.IsPathIn (supportDigraph w)) ∧
    (∃ w : Fin 2 → Fin 2 → ℝ,
      (∀ u v, 0 ≤ w u v) ∧ ¬ (supportDigraph w).IsAcyclic ∧
      ∃ (cycles : List (WeightedCycle (Fin 2))) (w' : Fin 2 → Fin 2 → ℝ),
        cycles ≠ [] ∧ (∀ u v, 0 ≤ w' u v) ∧ (supportDigraph w').IsAcyclic ∧
        ∀ u v, w u v = w' u v + (cycles.map fun C ↦ C.arcWeight u v).sum) := by
  constructor
  · let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0
    let P : WeightedPath (Fin 2) :=
      { vertices := [1, 0]
        length_ge_two := by simp
        nodup := by simp
        weight := 1
        weight_pos := one_pos }
    refine ⟨w, P, fun u v ↦ by dsimp [w]; split_ifs <;> norm_num, fun hmem ↦ ?_⟩
    have h10 : (supportDigraph w).Adj 1 0 := hmem (1, 0) (by simp [P, WeightedPath.arcs, listArcs])
    rw [supportDigraph_adj] at h10
    dsimp [w] at h10
    norm_num at h10
  · let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u ≠ v then 1 else 0
    have hw : ∀ u v, 0 ≤ w u v := fun u v ↦ by dsimp [w]; split_ifs <;> norm_num
    have hnot : ¬ (supportDigraph w).IsAcyclic := by
      intro hacyc
      have h01 : (supportDigraph w).Adj 0 1 := by
        rw [supportDigraph_adj]; dsimp [w]; norm_num
      have h10 : (supportDigraph w).Adj 1 0 := by
        rw [supportDigraph_adj]; dsimp [w]; norm_num
      exact hacyc 0 (Relation.TransGen.tail (Relation.TransGen.single h01) h10)
    obtain ⟨w', cycles, hw', hacyc', hdecomp, _⟩ := exists_acyclic_cycle_peeling w hw
    have hne : cycles ≠ [] := by
      intro hnil
      apply hnot
      have hw_eq : w = w' := by
        ext u v
        simpa [hnil] using hdecomp u v
      rwa [hw_eq]
    exact ⟨w, hw, hnot, cycles, w', hne, hw', hacyc', hdecomp⟩

end Witnesses

end Digraph
