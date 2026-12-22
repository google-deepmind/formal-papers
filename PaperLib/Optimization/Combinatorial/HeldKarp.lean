/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# The Held–Karp Dynamic Program for Minimum-Weight Paths and Tours

Reusable combinatorial optimization infrastructure for minimum-weight elementary paths and closed
tours over arbitrary directed arc weights `w : V → V → α` taking values in a linearly ordered
commutative monoid (`[AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]`). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Path arc lists and path weights** (`Optimization.pathArcs`, `Optimization.pathWeight`):
   consecutive directed arc lists `P.zip P.tail`, arc-weight summation along a vertex list,
   append/dropLast/reverse decompositions, and exact weight-comparison lemmas under subpath
   replacement (`Optimization.pathWeight_replace_infix`,
   `Optimization.pathWeight_replace_infix_lt`).
2. **Held–Karp subset dynamic program** (`Optimization.heldKarpDP`):
   well-founded recursion on `M.card` computing the minimum weight of a path from `s` to `t`
   visiting the interior vertex set `M : Finset V` without repeated interior vertices, unifying open
   shortest paths (`s ≠ t`) and closed traveling-salesman tours (`s = t`, `M.Nonempty`).
3. **Exact optimality and TSP-violation characterizations** (`Optimization.IsShortestInteriorPath`,
   `Optimization.heldKarpDP_le_pathWeight`, `Optimization.exists_pathWeight_eq_heldKarpDP`,
   `Optimization.isShortestInteriorPath_iff_pathWeight_eq_heldKarpDP`,
   `Optimization.heldKarpDP_lt_iff_exists_shorter`, `Optimization.heldKarpDP_mono`).
4. **Explicit concrete evaluations** (`Optimization.fin4AsymWeight`):
   `Fin 4` asymmetric cost matrix separating an open path from its Held–Karp optimum, closed-tour
   evaluation, and empty/singleton interior boundary evaluations.

## Main definitions

- `Optimization.pathArcs`, `Optimization.pathWeight`: consecutive directed arc list and total arc
  weight of a vertex sequence.
- `Optimization.heldKarpDP`: Held–Karp subset dynamic programming recursion on `M.card`.
- `Optimization.IsShortestInteriorPath`: predicate characterizing minimum-weight paths with fixed
  endpoints and duplicate-free interior vertex set.
- `Optimization.fin4AsymWeight`: asymmetric 4-vertex cost matrix for explicit TSP evaluations.

## Main results

- `Optimization.pathWeight_append_tail`, `Optimization.pathWeight_append_mid`,
  `Optimization.pathWeight_replace_infix`, `Optimization.pathWeight_replace_infix_lt`: path-weight
  concatenation and subpath-replacement algebra.
- `Optimization.heldKarpDP_le_pathWeight`, `Optimization.exists_pathWeight_eq_heldKarpDP`:
  lower bound and attainment for the Held–Karp dynamic program.
- `Optimization.isShortestInteriorPath_iff_pathWeight_eq_heldKarpDP`,
  `Optimization.heldKarpDP_lt_iff_exists_shorter`, `Optimization.heldKarpDP_mono`: exact
  optimality, strict suboptimality characterization, and weight monotonicity.
- `Optimization.heldKarpDP_fin4_asymmetric_witness`,
  `Optimization.heldKarpDP_empty_and_singleton_witness`: explicit `Fin 4` open-path, closed-tour,
  and boundary evaluations.

## References

- M. Held and R. M. Karp, *A dynamic programming approach to sequencing problems*, J. Soc. Indust.
  Appl. Math. **10** (1962), no. 1, 196–210, `doi:10.1137/0110015`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed., Algorithms
  and Combinatorics **21**, Springer, Berlin, 2012, `doi:10.1007/3-540-29297-7`.
- D. L. Applegate, R. E. Bixby, V. Chvátal, and W. J. Cook, *The Traveling Salesman Problem: A
  Computational Study*, Princeton Series in Applied Mathematics, Princeton University Press,
  Princeton, NJ, 2006, ISBN 978-0-691-12993-8.
* Bart van Rossum, Rui Chen, Andrea Lodi, *Enforcing TSP-Optimality in Fair Vehicle Routing by
  Cutting Planes*, arXiv:2604.23748 (2026) (source licensed under CC BY 4.0).

## Tags

Held-Karp algorithm, dynamic programming, traveling salesman problem, shortest path,
combinatorial optimization
-/

public section

open Finset

namespace Optimization

section PathArcsAndWeight
variable {V : Type*}

/-- The list of consecutive directed arcs `(vᵢ, vᵢ₊₁)` traversed by a vertex list `P`. -/
@[expose] def pathArcs (P : List V) : List (V × V) := P.zip P.tail

/-- Definitional expansion of `Optimization.pathArcs`. -/
lemma pathArcs_def (P : List V) : pathArcs P = P.zip P.tail := rfl

/-- The empty vertex list has no arcs. -/
@[simp] theorem pathArcs_nil : pathArcs ([] : List V) = [] := rfl

/-- A single-vertex list has no arcs. -/
@[simp] theorem pathArcs_singleton (v : V) : pathArcs [v] = [] := rfl

/-- Recursive expansion of `pathArcs` on a list of length at least two. -/
@[simp] theorem pathArcs_cons_cons (u v : V) (t : List V) :
    pathArcs (u :: v :: t) = (u, v) :: pathArcs (v :: t) := rfl

/-- The number of arcs in `pathArcs P` is `P.length - 1`. -/
@[simp] theorem pathArcs_length (P : List V) : (pathArcs P).length = P.length - 1 := by
  cases P with
  | nil => rfl
  | cons a t => simp [pathArcs, List.length_zip]

/-- `pathArcs P` is nonempty if and only if `P` has at least two vertices. -/
theorem pathArcs_ne_nil_iff {P : List V} : pathArcs P ≠ [] ↔ 2 ≤ P.length := by
  rw [← List.length_pos_iff, pathArcs_length]; omega

private lemma pathArcs_getElem {P : List V} {k : ℕ} (hk : k + 1 < P.length) :
    (pathArcs P)[k]'(by rw [pathArcs_length]; omega) = (P[k]'(by omega), P[k + 1]'hk) := by
  simp [pathArcs, List.getElem_zip, List.getElem_tail]

/-- Concatenating two nonempty vertex lists `P` and `Q` whose junction vertex matches
(`P.getLast? = Q.head?`) concatenates their arc lists via `P ++ Q.tail`. -/
theorem pathArcs_append_tail {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ [])
    (hpq : P.getLast? = Q.head?) :
    pathArcs (P ++ Q.tail) = pathArcs P ++ pathArcs Q := by
  induction P with
  | nil => exact absurd rfl hP
  | cons a P' ih =>
    cases P' with
    | nil =>
      cases Q with
      | nil => exact absurd rfl hQ
      | cons q₀ Q' =>
        have hq : a = q₀ := Option.some.inj (by simpa using hpq)
        subst hq
        cases Q' with
        | nil => simp [pathArcs]
        | cons q₁ Q'' => simp [pathArcs]
    | cons b P'' =>
      have hne : b :: P'' ≠ [] := List.cons_ne_nil _ _
      have hpq' : (b :: P'').getLast? = Q.head? := by
        simpa [List.getLast?_cons_cons] using hpq
      cases Q with
      | nil => exact absurd rfl hQ
      | cons q₀ Q' =>
        simp only [List.tail_cons, List.cons_append] at ih ⊢
        rw [pathArcs_cons_cons, pathArcs_cons_cons, List.cons_append, ih hne hpq']

/-- Appending a single vertex `t` to a nonempty vertex list `P` appends the arc
`(P.getLast hP, t)` to `pathArcs P`. -/
theorem pathArcs_append_singleton {P : List V} (hP : P ≠ []) (t : V) :
    pathArcs (P ++ [t]) = pathArcs P ++ [(P.getLast hP, t)] := by
  have hQ : [P.getLast hP, t] ≠ [] := List.cons_ne_nil _ _
  have hpq : P.getLast? = ([P.getLast hP, t] : List V).head? := by
    rw [List.getLast?_eq_some_getLast hP]; rfl
  simpa [pathArcs] using pathArcs_append_tail hP hQ hpq

/-- Mapping `Prod.swap` over the reversed arc list of `P` yields `pathArcs P.reverse`. -/
theorem pathArcs_reverse (P : List V) :
    pathArcs P.reverse = (pathArcs P).reverse.map Prod.swap := by
  induction P with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have hrev : (b :: t').reverse ≠ [] := by simp
      have hlast : (b :: t').reverse.getLast hrev = b := by simp
      rw [pathArcs_cons_cons, List.reverse_cons]
      conv_rhs =>
        rw [List.reverse_cons, List.map_append, List.map_singleton, Prod.swap_prod_mk, ← ih]
      simpa [hlast] using pathArcs_append_singleton hrev a

/-- Characterization of membership `(u, v) ∈ pathArcs P` by consecutive list indices. -/
theorem mem_pathArcs_iff_exists {P : List V} {u v : V} :
    (u, v) ∈ pathArcs P ↔
      ∃ (i : ℕ) (hi : i + 1 < P.length), P[i] = u ∧ P[i + 1] = v := by
  constructor
  · intro hmem
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    rw [pathArcs_length] at hk
    have hk' : k + 1 < P.length := by omega
    refine ⟨k, hk', ?_⟩
    rw [pathArcs_getElem hk'] at hget
    exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    have hk : i < (pathArcs P).length := by rw [pathArcs_length]; omega
    exact pathArcs_getElem hi ▸ List.getElem_mem hk

/-- The source vertex of an arc in `pathArcs P` belongs to `P`. -/
theorem fst_mem_of_mem_pathArcs {P : List V} {a : V × V} (ha : a ∈ pathArcs P) : a.1 ∈ P := by
  obtain ⟨i, hi, h1, _⟩ := mem_pathArcs_iff_exists.mp ha
  exact h1 ▸ List.getElem_mem (by omega)

/-- The target vertex of an arc in `pathArcs P` belongs to `P`. -/
theorem snd_mem_of_mem_pathArcs {P : List V} {a : V × V} (ha : a ∈ pathArcs P) : a.2 ∈ P := by
  obtain ⟨i, hi, _, h2⟩ := mem_pathArcs_iff_exists.mp ha
  exact h2 ▸ List.getElem_mem hi

/-- If `P.dropLast` has no duplicate vertices, then `pathArcs P` has no duplicate arcs. -/
theorem pathArcs_nodup_of_dropLast_nodup {P : List V} (hnd : P.dropLast.Nodup) :
    (pathArcs P).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rw [pathArcs_length] at hi hj
  have hi_dl : i < P.dropLast.length := by rw [List.length_dropLast]; omega
  have hj_dl : j < P.dropLast.length := by rw [List.length_dropLast]; omega
  have hij' : (P[i]'(by omega), P[i + 1]'(by omega)) =
      (P[j]'(by omega), P[j + 1]'(by omega)) := by
    simpa [pathArcs_getElem (by omega : i + 1 < P.length),
      pathArcs_getElem (by omega : j + 1 < P.length)] using hij
  have hdl : P.dropLast[i]'hi_dl = P.dropLast[j]'hj_dl := by
    simpa [List.getElem_dropLast] using congrArg Prod.fst hij'
  have heq : (⟨i, hi_dl⟩ : Fin P.dropLast.length) = ⟨j, hj_dl⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) hdl
  exact Fin.ext (Fin.mk.inj heq)

section PathWeight
variable {α : Type*} [AddCommMonoid α]

/-- Total arc weight of a vertex list `P` with respect to weight matrix `w : V → V → α`. -/
@[expose] def pathWeight (w : V → V → α) (P : List V) : α :=
  ((pathArcs P).map fun a ↦ w a.1 a.2).sum

/-- Definitional expansion of `Optimization.pathWeight`. -/
lemma pathWeight_def (w : V → V → α) (P : List V) :
    pathWeight w P = ((pathArcs P).map fun a ↦ w a.1 a.2).sum := rfl

/-- The empty vertex list has path weight `0`. -/
@[simp] theorem pathWeight_nil (w : V → V → α) : pathWeight w [] = 0 := rfl

/-- A single-vertex list has path weight `0`. -/
@[simp] theorem pathWeight_singleton (w : V → V → α) (v : V) : pathWeight w [v] = 0 := rfl

/-- Recursive expansion of `pathWeight` on a list of length at least two. -/
@[simp] theorem pathWeight_cons_cons (w : V → V → α) (u v : V) (t : List V) :
    pathWeight w (u :: v :: t) = w u v + pathWeight w (v :: t) := by
  simp [pathWeight]

/-- The weight of a two-vertex path `[u, v]` is `w u v`. -/
theorem pathWeight_pair (w : V → V → α) (u v : V) :
    pathWeight w [u, v] = w u v := by
  simp

/-- Weight additivity under overlapping path concatenation `P ++ Q.tail`. -/
theorem pathWeight_append_tail (w : V → V → α) {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ [])
    (hpq : P.getLast? = Q.head?) :
    pathWeight w (P ++ Q.tail) = pathWeight w P + pathWeight w Q := by
  simp only [pathWeight, pathArcs_append_tail hP hQ hpq, List.map_append, List.sum_append]

/-- Appending a single vertex `t` to a nonempty path `P` adds `w (P.getLast hP) t`. -/
theorem pathWeight_append_singleton (w : V → V → α) {P : List V} (hP : P ≠ []) (t : V) :
    pathWeight w (P ++ [t]) = pathWeight w P + w (P.getLast hP) t := by
  simp [pathWeight, pathArcs_append_singleton hP t]

/-- Decomposition of the weight of `pre ++ R ++ suf` into prefix boundary weight, `pathWeight w R`,
and suffix boundary weight. -/
theorem pathWeight_append_mid (w : V → V → α) (pre : List V) {R : List V} (hR : R ≠ [])
    (suf : List V) :
    pathWeight w (pre ++ R ++ suf) =
      pathWeight w (pre ++ [R.head hR]) + pathWeight w R +
        pathWeight w ([R.getLast hR] ++ suf) := by
  have hpre_ne : pre ++ [R.head hR] ≠ [] := List.append_ne_nil_of_right_ne_nil pre (by simp)
  have hpre_last : (pre ++ [R.head hR]).getLast? = R.head? := by
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.head?_eq_some_head hR]; rfl
  have hpre_R : (pre ++ [R.head hR]) ++ R.tail = pre ++ R := by
    cases R with
    | nil => exact absurd rfl hR
    | cons r₀ rs => simp
  have hsuf_ne : [R.getLast hR] ++ suf ≠ [] := by simp
  have hmid_last : (pre ++ R).getLast? = ([R.getLast hR] ++ suf).head? := by
    rw [List.getLast?_append_of_ne_nil _ hR, List.getLast?_eq_some_getLast hR]; rfl
  have hfull : (pre ++ R) ++ ([R.getLast hR] ++ suf).tail = pre ++ R ++ suf := by
    simp [List.append_assoc]
  calc
    pathWeight w (pre ++ R ++ suf)
      = pathWeight w ((pre ++ R) ++ ([R.getLast hR] ++ suf).tail) := by rw [hfull]
    _ = pathWeight w (pre ++ R) + pathWeight w ([R.getLast hR] ++ suf) :=
        pathWeight_append_tail w (by simp [hR]) hsuf_ne hmid_last
    _ = pathWeight w ((pre ++ [R.head hR]) ++ R.tail) +
          pathWeight w ([R.getLast hR] ++ suf) := by rw [hpre_R]
    _ = pathWeight w (pre ++ [R.head hR]) + pathWeight w R +
          pathWeight w ([R.getLast hR] ++ suf) := by
        rw [pathWeight_append_tail w hpre_ne hR hpre_last]

/-- Replacing an infix `R` by any path `R'` with identical first and last vertices preserves the
weight difference across `pre ++ _ ++ suf`. -/
theorem pathWeight_replace_infix (w : V → V → α) (pre : List V) {R R' : List V}
    (hR : R ≠ []) (hR' : R' ≠ []) (hhead : R.head? = R'.head?)
    (hlast : R.getLast? = R'.getLast?) (suf : List V) :
    pathWeight w (pre ++ R ++ suf) + pathWeight w R' =
      pathWeight w (pre ++ R' ++ suf) + pathWeight w R := by
  have hhd : R.head hR = R'.head hR' := Option.some.inj <| by
    rw [← List.head?_eq_some_head hR, ← List.head?_eq_some_head hR', hhead]
  have hlt : R.getLast hR = R'.getLast hR' := Option.some.inj <| by
    rw [← List.getLast?_eq_some_getLast hR, ← List.getLast?_eq_some_getLast hR', hlast]
  rw [pathWeight_append_mid w pre hR suf, pathWeight_append_mid w pre hR' suf, hhd, hlt]
  ac_rfl

/-- Symmetry preserves path weight when the weight matrix is symmetric. -/
theorem pathWeight_reverse_eq (w : V → V → α) (hsym : ∀ u v, w u v = w v u) (P : List V) :
    pathWeight w P.reverse = pathWeight w P := by
  simp only [pathWeight, pathArcs_reverse, List.map_map, Function.comp_def, Prod.swap]
  have hmap : ((pathArcs P).reverse.map fun x ↦ w x.2 x.1) =
      ((pathArcs P).map fun x ↦ w x.1 x.2).reverse := by
    rw [List.map_reverse]
    congr 1
    exact List.map_congr_left fun a _ ↦ hsym a.2 a.1
  rw [hmap, List.sum_reverse]

end PathWeight

section PathWeightOrder
variable {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]

/-- Non-strict monotonicity of `pathWeight` under replacing an infix `R` with `R'` of the same
endpoints (`pathWeight w R' ≤ pathWeight w R`). -/
theorem pathWeight_replace_infix_le (w : V → V → α) (pre : List V) {R R' : List V}
    (hR : R ≠ []) (hR' : R' ≠ []) (hhead : R.head? = R'.head?)
    (hlast : R.getLast? = R'.getLast?) (suf : List V)
    (hle : pathWeight w R' ≤ pathWeight w R) :
    pathWeight w (pre ++ R' ++ suf) ≤ pathWeight w (pre ++ R ++ suf) := by
  have hhd : R.head hR = R'.head hR' := Option.some.inj <| by
    rw [← List.head?_eq_some_head hR, ← List.head?_eq_some_head hR', hhead]
  have hlt : R.getLast hR = R'.getLast hR' := Option.some.inj <| by
    rw [← List.getLast?_eq_some_getLast hR, ← List.getLast?_eq_some_getLast hR', hlast]
  rw [pathWeight_append_mid w pre hR' suf, pathWeight_append_mid w pre hR suf, hhd, hlt]
  exact add_le_add (add_le_add le_rfl hle) le_rfl

/-- Monotonicity of `pathWeight` in the arc weight function `w`. -/
theorem pathWeight_mono {w₁ w₂ : V → V → α} (hle : ∀ u v, w₁ u v ≤ w₂ u v) (P : List V) :
    pathWeight w₁ P ≤ pathWeight w₂ P := by
  induction P with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [pathWeight_cons_cons, pathWeight_cons_cons]
      exact add_le_add (hle a b) ih

end PathWeightOrder

/-- Strict monotonicity of `pathWeight` under replacing an infix `R` with a strictly shorter path
`R'` having the same endpoints, when addition is strictly monotone. -/
theorem pathWeight_replace_infix_lt {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedCancelAddMonoid α] (w : V → V → α) (pre : List V)
    {R R' : List V} (hR : R ≠ []) (hR' : R' ≠ []) (hhead : R.head? = R'.head?)
    (hlast : R.getLast? = R'.getLast?) (suf : List V)
    (hlt_w : pathWeight w R' < pathWeight w R) :
    pathWeight w (pre ++ R' ++ suf) < pathWeight w (pre ++ R ++ suf) := by
  have heq := pathWeight_replace_infix w pre hR hR' hhead hlast suf
  have hlt1 : pathWeight w (pre ++ R' ++ suf) + pathWeight w R' <
      pathWeight w (pre ++ R' ++ suf) + pathWeight w R := add_lt_add_right hlt_w _
  rw [← heq, add_comm (pathWeight w (pre ++ R ++ suf)),
    add_comm (pathWeight w (pre ++ R' ++ suf))] at hlt1
  exact lt_of_add_lt_add_left hlt1

end PathArcsAndWeight

section HeldKarpHelpers
variable {V : Type*}

private lemma dropLast_head?_eq {P : List V} (h : 2 ≤ P.length) :
    P.dropLast.head? = P.head? := by
  cases P with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b t' => simp

private lemma pathInterior_append_singleton {Q : List V} (hQ : 2 ≤ Q.length) (t : V) :
    Digraph.pathInterior (Q ++ [t]) =
      Digraph.pathInterior Q ++ [Q.getLast (List.ne_nil_of_length_pos (by omega))] := by
  cases Q with
  | nil => simp at hQ
  | cons a rest =>
    cases rest with
    | nil => simp at hQ
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [Digraph.pathInterior_def, Digraph.pathInterior_def]
      simp only [List.cons_append, List.tail_cons, List.getLast_cons_cons]
      have happ : b :: (rest' ++ [t]) = (b :: rest') ++ [t] := rfl
      rw [happ, List.dropLast_append_of_ne_nil (by simp : ([t] : List V) ≠ [])]
      simpa [List.dropLast_singleton] using (List.dropLast_append_getLast hne).symm

private lemma dropLast_ge_two {P : List V} (h : 3 ≤ P.length) : 2 ≤ P.dropLast.length := by
  rw [List.length_dropLast]; omega

private lemma peel_last_of_three_le {P : List V} (h : 3 ≤ P.length) :
    ∃ (Q : List V) (y t : V),
      2 ≤ Q.length ∧ P = Q ++ [t] ∧ Q.head? = P.head? ∧
      P.getLast? = some t ∧ Q.getLast? = some y ∧
      Digraph.pathInterior P = Digraph.pathInterior Q ++ [y] := by
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  let t : V := P.getLast hPne
  let Q : List V := P.dropLast
  have hQlen : 2 ≤ Q.length := dropLast_ge_two h
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  let y : V := Q.getLast hQne
  have hPQ : P = Q ++ [t] := (List.dropLast_append_getLast hPne).symm
  have hPhead : Q.head? = P.head? := dropLast_head?_eq (by omega)
  have hPlast : P.getLast? = some t := List.getLast?_eq_some_getLast hPne
  have hQlast : Q.getLast? = some y := List.getLast?_eq_some_getLast hQne
  have hint : Digraph.pathInterior P = Digraph.pathInterior Q ++ [y] := by
    conv_lhs => rw [hPQ]
    exact pathInterior_append_singleton hQlen t
  exact ⟨Q, y, t, hQlen, hPQ, hPhead, hPlast, hQlast, hint⟩

end HeldKarpHelpers

section HeldKarpDef
variable {V α : Type*} [DecidableEq V] [AddCommMonoid α] [LinearOrder α]

/-- Held–Karp subset dynamic program computing the minimum arc-weight sum among all paths from `s`
to `t` whose interior vertex list `Digraph.pathInterior P` has no duplicates and vertex set `M`. -/
@[expose] def heldKarpDP (w : V → V → α) (s : V) (M : Finset V) (t : V) : α :=
  if hM : M.Nonempty then
    M.attach.inf' (Finset.attach_nonempty_iff.mpr hM) fun y ↦
      heldKarpDP w s (M.erase y.val) y.val + w y.val t
  else
    w s t
termination_by M.card
decreasing_by exact Finset.card_erase_lt_of_mem y.property

/-- Base case of `heldKarpDP` for an empty interior vertex set. -/
@[simp] theorem heldKarpDP_empty (w : V → V → α) (s t : V) :
    heldKarpDP w s ∅ t = w s t := by
  rw [heldKarpDP]; simp

/-- Bellman recurrence for `heldKarpDP` when the interior vertex set `M` is nonempty. -/
theorem heldKarpDP_nonempty (w : V → V → α) (s : V) {M : Finset V} (hM : M.Nonempty) (t : V) :
    heldKarpDP w s M t = M.inf' hM fun y ↦ heldKarpDP w s (M.erase y) y + w y t := by
  rw [heldKarpDP]
  split_ifs
  refine le_antisymm (Finset.le_inf' hM _ fun y hy ↦ ?_)
    (Finset.le_inf' (Finset.attach_nonempty_iff.mpr hM) _ fun y _ ↦ ?_)
  · exact Finset.inf'_le (fun z : M ↦ heldKarpDP w s (M.erase z.val) z.val + w z.val t)
      (Finset.mem_attach M ⟨y, hy⟩)
  · exact Finset.inf'_le (fun z ↦ heldKarpDP w s (M.erase z) z + w z t) y.property

/-- Evaluation of `heldKarpDP` on a singleton interior vertex set `{y}`. -/
@[simp] theorem heldKarpDP_singleton (w : V → V → α) (s y t : V) :
    heldKarpDP w s {y} t = w s y + w y t := by
  have hne : ({y} : Finset V).Nonempty := Finset.singleton_nonempty y
  rw [heldKarpDP_nonempty w s hne t, Finset.inf'_singleton, Finset.erase_singleton,
    heldKarpDP_empty]

/-- Single-step upper bound on `heldKarpDP` obtained by fixing a final interior vertex `y ∈ M`. -/
theorem heldKarpDP_le_add_erase (w : V → V → α) (s : V) {M : Finset V} {y t : V} (hy : y ∈ M) :
    heldKarpDP w s M t ≤ heldKarpDP w s (M.erase y) y + w y t := by
  have hM : M.Nonempty := ⟨y, hy⟩
  rw [heldKarpDP_nonempty w s hM t]
  exact Finset.inf'_le (fun z ↦ heldKarpDP w s (M.erase z) z + w z t) hy

/-- A vertex list `P` is a shortest interior path (for arc weights `w`) if `2 ≤ P.length`, its
interior `Digraph.pathInterior P` is duplicate-free, and every path `P'` with matching endpoints
and duplicate-free interior of the same vertex set satisfies `pathWeight w P ≤ pathWeight w P'`.
-/
@[expose] def IsShortestInteriorPath (w : V → V → α) (P : List V) : Prop :=
  2 ≤ P.length ∧ (Digraph.pathInterior P).Nodup ∧
    ∀ P' : List V, 2 ≤ P'.length → P'.head? = P.head? → P'.getLast? = P.getLast? →
      (Digraph.pathInterior P').Nodup →
      (Digraph.pathInterior P').toFinset = (Digraph.pathInterior P).toFinset →
      pathWeight w P ≤ pathWeight w P'

/-- Definitional expansion of `Optimization.IsShortestInteriorPath`. -/
lemma isShortestInteriorPath_def (w : V → V → α) (P : List V) :
    IsShortestInteriorPath w P =
      (2 ≤ P.length ∧ (Digraph.pathInterior P).Nodup ∧
        ∀ P' : List V, 2 ≤ P'.length → P'.head? = P.head? → P'.getLast? = P.getLast? →
          (Digraph.pathInterior P').Nodup →
          (Digraph.pathInterior P').toFinset = (Digraph.pathInterior P).toFinset →
          pathWeight w P ≤ pathWeight w P') := rfl

/-- Existence of an attaining path whose weight equals `heldKarpDP w s M t`. -/
theorem exists_pathWeight_eq_heldKarpDP (w : V → V → α) :
    ∀ (n : ℕ) (M : Finset V) (s t : V), M.card = n →
      ∃ P : List V,
        2 ≤ P.length ∧ P.head? = some s ∧ P.getLast? = some t ∧
        (Digraph.pathInterior P).Nodup ∧ (Digraph.pathInterior P).toFinset = M ∧
        pathWeight w P = heldKarpDP w s M t := by
  intro n
  induction n with
  | zero =>
    intro M s t hcard
    have hM : M = ∅ := Finset.card_eq_zero.mp hcard
    subst hM
    refine ⟨[s, t], by simp, rfl, rfl, by simp, by simp, ?_⟩
    simp
  | succ k ih =>
    intro M s t hcard
    have hM : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hyM, hymin⟩ := M.exists_mem_eq_inf' hM fun z ↦ heldKarpDP w s (M.erase z) z + w z t
    have hQcard : (M.erase y).card = k := by
      have := Finset.card_erase_add_one hyM
      omega
    obtain ⟨Q, hQlen, hQhead, hQlast, hQnd, hQset, hQw⟩ := ih (M.erase y) s y hQcard
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hy_last : Q.getLast hQne = y := (List.getLast_eq_iff_getLast?_eq_some hQne).mpr hQlast
    refine ⟨Q ++ [t], by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hQne, hQhead]
    · simp
    · rw [pathInterior_append_singleton hQlen t, hy_last]
      refine List.nodup_append.mpr ⟨hQnd, List.nodup_singleton y, fun a ha b hb hab ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      have ha_mem : a ∈ (Digraph.pathInterior Q).toFinset := List.mem_toFinset.mpr ha
      rw [hQset] at ha_mem
      exact (Finset.notMem_erase y M) ((hab.trans hb) ▸ ha_mem)
    · rw [pathInterior_append_singleton hQlen t, hy_last, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, hQset, Finset.union_comm,
        ← Finset.insert_eq, Finset.insert_erase hyM]
    · rw [pathWeight_append_singleton w hQne t, hy_last, hQw, heldKarpDP_nonempty w s hM t,
        ← hymin]

/-- Existence of an attaining path for `heldKarpDP w s M t` without explicit cardinality
parameter. -/
theorem exists_pathWeight_eq_heldKarpDP' (w : V → V → α) (s : V) (M : Finset V) (t : V) :
    ∃ P : List V,
      2 ≤ P.length ∧ P.head? = some s ∧ P.getLast? = some t ∧
      (Digraph.pathInterior P).Nodup ∧ (Digraph.pathInterior P).toFinset = M ∧
      pathWeight w P = heldKarpDP w s M t :=
  exists_pathWeight_eq_heldKarpDP w M.card M s t rfl

end HeldKarpDef

section HeldKarpDP
variable {V α : Type*} [DecidableEq V] [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Held–Karp lower bound: for any path `P` from `s` to `t` with duplicate-free interior `M`,
`heldKarpDP w s M t ≤ pathWeight w P`. -/
theorem heldKarpDP_le_pathWeight (w : V → V → α) :
    ∀ (n : ℕ) (M : Finset V) (s t : V) (P : List V),
      M.card = n →
      2 ≤ P.length → P.head? = some s → P.getLast? = some t →
      (Digraph.pathInterior P).Nodup → (Digraph.pathInterior P).toFinset = M →
      heldKarpDP w s M t ≤ pathWeight w P := by
  intro n
  induction n with
  | zero =>
    intro M s t P hcard hlen hs ht _ hset
    have hM : M = ∅ := Finset.card_eq_zero.mp hcard
    subst hM
    rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest''⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · have ha : a = s := Option.some.inj (by simpa using hs)
      have hb : b = t := Option.some.inj (by simpa using ht)
      subst ha; subst hb; simp
    · have hb : b ∈ (∅ : Finset V) := by
        rw [← hset, List.mem_toFinset, Digraph.pathInterior_def]
        simp
      exact False.elim (Finset.notMem_empty b hb)
  | succ k ih =>
    intro M s t P hcard hlen hs ht hnd hset
    -- Step 1: Since `M.card = k + 1`, `P` has length at least `3` and peels as `Q ++ [t]`.
    have h3 : 3 ≤ P.length := by
      by_contra hlt
      rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest''⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · rw [Digraph.pathInterior_pair, List.toFinset_nil] at hset
        rw [← hset] at hcard
        simp at hcard
      · simp at hlt
    obtain ⟨Q, y, t', hQlen, hPQ, hQhead, hPlast, hQlast, hint⟩ := peel_last_of_three_le h3
    have ht_eq : t' = t := Option.some.inj (hPlast.symm.trans ht)
    subst ht_eq
    -- Step 2: Apply the induction hypothesis to the truncated prefix `Q` with interior `M.erase y`.
    have hnd' : (Digraph.pathInterior Q ++ [y]).Nodup := hint ▸ hnd
    have hndQ : (Digraph.pathInterior Q).Nodup := (List.nodup_append.mp hnd').1
    have hy_not : y ∉ Digraph.pathInterior Q := fun hmem ↦
      (List.nodup_append.mp hnd').2.2 y hmem y (List.mem_singleton_self y) rfl
    have hset' : insert y (Digraph.pathInterior Q).toFinset = M := by
      rw [← hset, hint, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.union_comm, ← Finset.insert_eq]
    have hyM : y ∈ M := hset' ▸ Finset.mem_insert_self y _
    have hQset : (Digraph.pathInterior Q).toFinset = M.erase y := by
      rw [← hset', Finset.erase_insert]
      simpa [List.mem_toFinset] using hy_not
    have hQcard : (M.erase y).card = k := by
      have := Finset.card_erase_add_one hyM
      omega
    have hih := ih (M.erase y) s y Q hQcard hQlen (hQhead.trans hs) hQlast hndQ hQset
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hy_last : Q.getLast hQne = y := (List.getLast_eq_iff_getLast?_eq_some hQne).mpr hQlast
    have hwP : pathWeight w P = pathWeight w Q + w y t' := by
      conv_lhs => rw [hPQ]
      rw [pathWeight_append_singleton w hQne t', hy_last]
    calc
      heldKarpDP w s M t' ≤ heldKarpDP w s (M.erase y) y + w y t' :=
        heldKarpDP_le_add_erase w s hyM
      _ ≤ pathWeight w Q + w y t' := add_le_add hih le_rfl
      _ = pathWeight w P := hwP.symm

/-- Lower bound form directly indexed by `P`. -/
theorem heldKarpDP_le_pathWeight' (w : V → V → α) {s t : V} {M : Finset V} {P : List V}
    (hlen : 2 ≤ P.length) (hs : P.head? = some s) (ht : P.getLast? = some t)
    (hnd : (Digraph.pathInterior P).Nodup) (hset : (Digraph.pathInterior P).toFinset = M) :
    heldKarpDP w s M t ≤ pathWeight w P :=
  heldKarpDP_le_pathWeight w M.card M s t P rfl hlen hs ht hnd hset

/-- Exact Held–Karp characterization: `P` is a shortest interior path from `s` to `t` with interior
set `M` if and only if its weight equals `heldKarpDP w s M t`. -/
theorem isShortestInteriorPath_iff_pathWeight_eq_heldKarpDP (w : V → V → α) {s t : V}
    {P : List V} (hlen : 2 ≤ P.length) (hs : P.head? = some s) (ht : P.getLast? = some t)
    (hnd : (Digraph.pathInterior P).Nodup) :
    IsShortestInteriorPath w P ↔
      pathWeight w P = heldKarpDP w s (Digraph.pathInterior P).toFinset t := by
  constructor
  · intro hshort
    have hle1 : heldKarpDP w s (Digraph.pathInterior P).toFinset t ≤ pathWeight w P :=
      heldKarpDP_le_pathWeight' w hlen hs ht hnd rfl
    obtain ⟨P', hP'len, hP'head, hP'last, hP'nd, hP'set, hP'w⟩ :=
      exists_pathWeight_eq_heldKarpDP' w s (Digraph.pathInterior P).toFinset t
    have hle2 : pathWeight w P ≤ pathWeight w P' :=
      hshort.2.2 P' hP'len (hP'head.trans hs.symm) (hP'last.trans ht.symm) hP'nd hP'set
    rw [hP'w] at hle2
    exact le_antisymm hle2 hle1
  · intro heq
    refine ⟨hlen, hnd, fun P' hP'len hP'head hP'last hP'nd hP'set ↦ ?_⟩
    rw [heq]
    exact heldKarpDP_le_pathWeight' w hP'len (hP'head.trans hs) (hP'last.trans ht) hP'nd hP'set

/-- Held–Karp strict suboptimality criterion: `heldKarpDP w s (Digraph.pathInterior P).toFinset t`
is strictly less than `pathWeight w P` if and only if there exists a path `P'` from `s` to `t` with
duplicate-free interior of the same vertex set satisfying `pathWeight w P' < pathWeight w P`. -/
theorem heldKarpDP_lt_iff_exists_shorter (w : V → V → α) (s t : V) (P : List V) :
    heldKarpDP w s (Digraph.pathInterior P).toFinset t < pathWeight w P ↔
      ∃ P' : List V,
        2 ≤ P'.length ∧ P'.head? = some s ∧ P'.getLast? = some t ∧
        (Digraph.pathInterior P').Nodup ∧
        (Digraph.pathInterior P').toFinset = (Digraph.pathInterior P).toFinset ∧
        pathWeight w P' < pathWeight w P := by
  constructor
  · intro hlt
    obtain ⟨P', hP'len, hP'head, hP'last, hP'nd, hP'set, hP'w⟩ :=
      exists_pathWeight_eq_heldKarpDP' w s (Digraph.pathInterior P).toFinset t
    exact ⟨P', hP'len, hP'head, hP'last, hP'nd, hP'set, hP'w.symm ▸ hlt⟩
  · rintro ⟨P', hP'len, hP'head, hP'last, hP'nd, hP'set, hP'lt⟩
    have hle := heldKarpDP_le_pathWeight' w hP'len hP'head hP'last hP'nd hP'set
    exact lt_of_le_of_lt hle hP'lt

/-- When `s ∉ M`, `t ∉ M`, and `s ≠ t`, every path with duplicate-free interior `M` from `s` to `t`
has no duplicate vertices globally (`P.Nodup`) and has `P.toFinset = insert s (insert t M)`. -/
theorem nodup_of_pathInterior_nodup {s t : V} {M : Finset V} {P : List V}
    (hsM : s ∉ M) (htM : t ∉ M) (hst : s ≠ t) (h2 : 2 ≤ P.length)
    (hs : P.head? = some s) (ht : P.getLast? = some t)
    (hnd : (Digraph.pathInterior P).Nodup) (hset : (Digraph.pathInterior P).toFinset = M) :
    P.Nodup ∧ P.toFinset = insert s (insert t M) := by
  cases P with
  | nil => simp at h2
  | cons a rest =>
    cases rest with
    | nil => simp at h2
    | cons b rest' =>
      rcases Option.some.inj (by simpa using hs) with rfl
      have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlast : (b :: rest').getLast hne = t := Option.some.inj <| by
        simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] using ht
      have hsplit : (b :: rest').dropLast ++ [t] = b :: rest' := by
        rw [← hlast]; exact List.dropLast_append_getLast hne
      have hint : Digraph.pathInterior (a :: b :: rest') = (b :: rest').dropLast := by
        rw [Digraph.pathInterior_def]; rfl
      rw [hint] at hnd hset
      have ht_not : t ∉ (b :: rest').dropLast := by
        intro hmem
        exact htM (hset ▸ List.mem_toFinset.mpr hmem)
      have hnd_tail : (b :: rest').Nodup := by
        rw [← hsplit]
        exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton t, fun x hx y hy hxy ↦ by
          simp only [List.mem_singleton] at hy
          exact ht_not (hy ▸ hxy ▸ hx)⟩
      have ha_not_tail : a ∉ b :: rest' := by
        rw [← hsplit, List.mem_append, List.mem_singleton]
        rintro (hmem | hat)
        · exact hsM (hset ▸ List.mem_toFinset.mpr hmem)
        · exact hst hat
      refine ⟨List.nodup_cons.mpr ⟨ha_not_tail, hnd_tail⟩, ?_⟩
      ext v
      have hmem_tail : v ∈ b :: rest' ↔ v ∈ (b :: rest').dropLast ∨ v = t := by
        conv_lhs => rw [← hsplit]
        simp [List.mem_append]
      have hv : v = b ∨ v ∈ rest' ↔ v ∈ (b :: rest').dropLast ∨ v = t := by
        simpa [List.mem_cons] using hmem_tail
      simp only [List.mem_toFinset, List.mem_cons, Finset.mem_insert, ← hset]
      rw [hv]
      tauto

/-- Monotonicity of `heldKarpDP` in the arc weight matrix `w`. -/
theorem heldKarpDP_mono {w₁ w₂ : V → V → α} (hle : ∀ u v, w₁ u v ≤ w₂ u v) (s : V)
    (M : Finset V) (t : V) : heldKarpDP w₁ s M t ≤ heldKarpDP w₂ s M t := by
  obtain ⟨P, hPlen, hPs, hPt, hPnd, hPset, hPw⟩ := exists_pathWeight_eq_heldKarpDP' w₂ s M t
  calc
    heldKarpDP w₁ s M t ≤ pathWeight w₁ P :=
      heldKarpDP_le_pathWeight' w₁ hPlen hPs hPt hPnd hPset
    _ ≤ pathWeight w₂ P := pathWeight_mono hle P
    _ = heldKarpDP w₂ s M t := hPw

end HeldKarpDP

section Witnesses

/-- Asymmetric 4-vertex cost matrix witnessing TSP-suboptimality of `[0, 1, 2, 3]` compared to
`[0, 2, 1, 3]` and strict Held–Karp gap. -/
@[expose] def fin4AsymWeight : Fin 4 → Fin 4 → ℤ
  | 0, 1 => 2
  | 1, 2 => 5
  | 2, 3 => 4
  | 0, 2 => 1
  | 2, 1 => 1
  | 1, 3 => 2
  | 1, 0 => 3
  | 2, 0 => 1
  | _, _ => 10

private lemma heldKarpDP_fin4_pair_one_two (t : Fin 4) :
    heldKarpDP fin4AsymWeight 0 ({1, 2} : Finset (Fin 4)) t =
      min (fin4AsymWeight 0 2 + fin4AsymWeight 2 1 + fin4AsymWeight 1 t)
        (fin4AsymWeight 0 1 + fin4AsymWeight 1 2 + fin4AsymWeight 2 t) := by
  have he1 : ({1, 2} : Finset (Fin 4)).erase 1 = {2} := by decide
  have he2 : ({1, 2} : Finset (Fin 4)).erase 2 = {1} := by decide
  rw [heldKarpDP_nonempty _ _ (by simp)]
  have hinf : ({1, 2} : Finset (Fin 4)).inf' (by simp)
      (fun y ↦ heldKarpDP fin4AsymWeight 0 (({1, 2} : Finset (Fin 4)).erase y) y +
        fin4AsymWeight y t) =
      min (heldKarpDP fin4AsymWeight 0 {2} 1 + fin4AsymWeight 1 t)
        (heldKarpDP fin4AsymWeight 0 {1} 2 + fin4AsymWeight 2 t) := by
    simp [Finset.inf'_insert, he1, he2]
  rw [hinf, heldKarpDP_singleton, heldKarpDP_singleton]

/-- Nontrivial `Fin 4` asymmetric witness: `[0, 2, 1, 3]` attains the Held–Karp optimum `4 < 11`
for open path `[0, 1, 2, 3]`, and `[0, 2, 1, 0]` attains the closed-tour optimum `5 < 8`. -/
theorem heldKarpDP_fin4_asymmetric_witness :
    pathWeight fin4AsymWeight [0, 1, 2, 3] = 11 ∧
      pathWeight fin4AsymWeight [0, 2, 1, 3] = 4 ∧
      heldKarpDP fin4AsymWeight 0 ({1, 2} : Finset (Fin 4)) 3 = 4 ∧
      ¬ IsShortestInteriorPath fin4AsymWeight [0, 1, 2, 3] ∧
      IsShortestInteriorPath fin4AsymWeight [0, 2, 1, 3] ∧
      heldKarpDP fin4AsymWeight 0 ({1, 2} : Finset (Fin 4)) 0 = 5 ∧
      IsShortestInteriorPath fin4AsymWeight [0, 2, 1, 0] := by
  have h1 : pathWeight fin4AsymWeight [0, 1, 2, 3] = 11 := by decide
  have h2 : pathWeight fin4AsymWeight [0, 2, 1, 3] = 4 := by decide
  have hdp_open : heldKarpDP fin4AsymWeight 0 ({1, 2} : Finset (Fin 4)) 3 = 4 := by
    rw [heldKarpDP_fin4_pair_one_two 3]; decide
  have hnot : ¬ IsShortestInteriorPath fin4AsymWeight [0, 1, 2, 3] := by
    rw [isShortestInteriorPath_def]
    intro ⟨_, _, hmin⟩
    have hle := hmin [0, 2, 1, 3] (by simp) rfl rfl (by rw [Digraph.pathInterior_def]; decide)
      (by rw [Digraph.pathInterior_def]; decide)
    rw [h1, h2] at hle
    omega
  have hopt_open : IsShortestInteriorPath fin4AsymWeight [0, 2, 1, 3] := by
    rw [isShortestInteriorPath_iff_pathWeight_eq_heldKarpDP fin4AsymWeight
      (s := (0 : Fin 4)) (t := 3) (by simp) rfl rfl (by rw [Digraph.pathInterior_def]; decide)]
    have hset : (Digraph.pathInterior ([0, 2, 1, 3] : List (Fin 4))).toFinset = {1, 2} := by
      rw [Digraph.pathInterior_def]; decide
    rw [hset, hdp_open, h2]
  have hdp_closed : heldKarpDP fin4AsymWeight 0 ({1, 2} : Finset (Fin 4)) 0 = 5 := by
    rw [heldKarpDP_fin4_pair_one_two 0]; decide
  have hopt_closed : IsShortestInteriorPath fin4AsymWeight [0, 2, 1, 0] := by
    rw [isShortestInteriorPath_iff_pathWeight_eq_heldKarpDP fin4AsymWeight
      (s := (0 : Fin 4)) (t := 0) (by simp) rfl rfl (by rw [Digraph.pathInterior_def]; decide)]
    have hset : (Digraph.pathInterior ([0, 2, 1, 0] : List (Fin 4))).toFinset = {1, 2} := by
      rw [Digraph.pathInterior_def]; decide
    rw [hset, hdp_closed]
    decide
  exact ⟨h1, h2, hdp_open, hnot, hopt_open, hdp_closed, hopt_closed⟩

/-- Boundary evaluation witnesses for empty (`M = ∅`) and singleton (`M = {1}`) interior sets. -/
theorem heldKarpDP_empty_and_singleton_witness :
    heldKarpDP fin4AsymWeight 0 (∅ : Finset (Fin 4)) 3 = 10 ∧
      heldKarpDP fin4AsymWeight 0 ({1} : Finset (Fin 4)) 2 = 7 ∧
      IsShortestInteriorPath fin4AsymWeight [0, 3] ∧
      IsShortestInteriorPath fin4AsymWeight [0, 1, 2] := by
  have h1 : heldKarpDP fin4AsymWeight 0 (∅ : Finset (Fin 4)) 3 = 10 := by
    rw [heldKarpDP_empty]; decide
  have h2 : heldKarpDP fin4AsymWeight 0 ({1} : Finset (Fin 4)) 2 = 7 := by
    rw [heldKarpDP_singleton]; decide
  have h3 : IsShortestInteriorPath fin4AsymWeight [0, 3] := by
    rw [isShortestInteriorPath_iff_pathWeight_eq_heldKarpDP fin4AsymWeight
      (s := (0 : Fin 4)) (t := 3) (by simp) rfl rfl (by rw [Digraph.pathInterior_def]; simp)]
    rw [Digraph.pathInterior_def]
    simp
  have h4 : IsShortestInteriorPath fin4AsymWeight [0, 1, 2] := by
    rw [isShortestInteriorPath_iff_pathWeight_eq_heldKarpDP fin4AsymWeight
      (s := (0 : Fin 4)) (t := 2) (by simp) rfl rfl (by rw [Digraph.pathInterior_def]; decide)]
    have hset : (Digraph.pathInterior ([0, 1, 2] : List (Fin 4))).toFinset = {1} := by
      rw [Digraph.pathInterior_def]; decide
    rw [hset, heldKarpDP_singleton]
    rfl
  exact ⟨h1, h2, h3, h4⟩

end Witnesses

end Optimization
