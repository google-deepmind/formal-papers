module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.Combinatorial.RobustNetworkEncoding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Optimization.Combinatorial.TreeMetricEmbedding

/-!
# Oblivious Tree Routing and Gupta's `O(log |V|)` Single-Component Bound

This module establishes basic oriented-path operations (concatenation, reversal, shortcutting to
length at most `|E|`, and unit path-flow conservation) together with Gupta's (2004) reduction from
probabilistic tree metric embeddings (`PaperLib.Optimization.TreeMetricEmbedding`) to oblivious
static routing on each connected component of a multicommodity network.

Given any optimal dynamic capacity reservation vector `u* ∈ inst.capSet` on a well-formed encoded
linear-cost robust network design instance, the main theorem `component_gupta_routing` constructs,
on any connected component `C`, fixed unit connecting paths for all commodities inside `C` and
edge capacities `u_C` dominating the resulting static edge loads across the entire demand polytope
while incurring linear cost at most `144 * log (max 2 |V|)` times the component cost of `u*`.

## Main definitions

* `PaperLib.RobustNetwork.reverseOrientedPath`: orientation-reversing path reversal.
* `PaperLib.RobustNetwork.pathCost`: linear edge-cost sum along an oriented path.
* `PaperLib.RobustNetwork.pathFwd`, `PaperLib.RobustNetwork.pathBwd`: forward and backward edge
  multiplicities along an oriented path.

## Main results

* `PaperLib.RobustNetwork.exists_short_orientedPath`: shortcutting any oriented path to length at
  most `Fintype.card E` without increasing nonnegative path cost.
* `PaperLib.RobustNetwork.pathFlow_conserve`: unit flow conservation for oriented paths.
* `PaperLib.RobustNetwork.component_gupta_routing`: Gupta's `144 * log (max 2 |V|)` static routing
  existence theorem on a single connected component.

## References

* A. Gupta, *A note on the oblivious routing problem*, manuscript (2004).
* J. Fakcharoenphol, S. Rao, and K. Talwar, *A tight bound on approximating arbitrary metrics by
  tree metrics*, Journal of Computer and System Sciences 69(3) (2004), 485–497.
  DOI: 10.1016/j.jcss.2004.04.011.
* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129. DOI: 10.1145/1324215.1324242.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset
open PaperLib.Optimization.TreeMetricEmbedding

/-! ### 1. Oriented-path operations, shortcutting, and unit path-flow conservation -/

/-- Concatenating an oriented path from `a` to `b` with one from `b` to `c` connects `a` to `c`. -/
theorem orientedPathConnects_append {V E H : Type*} (N : Network V E H)
    {a b c : V} {P Q : List (E × Bool)}
    (hP : OrientedPathConnects N a b P) (hQ : OrientedPathConnects N b c Q) :
    OrientedPathConnects N a c (P ++ Q) := by
  induction P generalizing a with
  | nil =>
      rw [orientedPathConnects_nil] at hP
      subst hP; simpa using hQ
  | cons eb rest ih =>
      rcases eb with ⟨e, dir⟩
      rw [List.cons_append, orientedPathConnects_cons]
      rw [orientedPathConnects_cons] at hP
      exact ⟨hP.1, ih hP.2⟩

/-- Reverse an oriented path `P` connecting `a` to `b` into one connecting `b` to `a`. -/
def reverseOrientedPath {E : Type*} (P : List (E × Bool)) : List (E × Bool) :=
  (P.map fun eb => (eb.1, !eb.2)).reverse

@[simp]
theorem reverseOrientedPath_nil {E : Type*} :
    reverseOrientedPath ([] : List (E × Bool)) = [] := by rfl

theorem orientedPathConnects_reverse {V E H : Type*} (N : Network V E H)
    {a b : V} {P : List (E × Bool)} (hP : OrientedPathConnects N a b P) :
    OrientedPathConnects N b a (reverseOrientedPath P) := by
  induction P generalizing a with
  | nil =>
      rw [orientedPathConnects_nil] at hP
      subst hP; simp [reverseOrientedPath]
  | cons eb rest ih =>
      rcases eb with ⟨e, dir⟩
      rw [orientedPathConnects_cons] at hP
      simp only [reverseOrientedPath, List.map_cons, List.reverse_cons]
      refine orientedPathConnects_append N (ih hP.2) ?_
      rw [orientedPathConnects_cons, orientedPathConnects_nil]
      cases dir <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP ⊢ <;>
        exact ⟨trivial, hP.1⟩

theorem pathEdgeCount_append {E : Type*} [DecidableEq E] (P Q : List (E × Bool)) (e : E) :
    pathEdgeCount (P ++ Q) e = pathEdgeCount P e + pathEdgeCount Q e := by
  induction P with
  | nil => simp
  | cons eb rest ih =>
      simp only [List.cons_append, pathEdgeCount_cons, ih]
      omega

theorem pathEdgeCount_reverse {E : Type*} [DecidableEq E] (P : List (E × Bool)) (e : E) :
    pathEdgeCount (reverseOrientedPath P) e = pathEdgeCount P e := by
  induction P with
  | nil => simp [reverseOrientedPath]
  | cons eb rest ih =>
      unfold reverseOrientedPath at ih ⊢
      rw [List.map_cons, List.reverse_cons, pathEdgeCount_append, ih, pathEdgeCount_cons,
        pathEdgeCount_cons, pathEdgeCount_nil, zero_add]

/-- Total edge cost along an oriented path `P`. -/
def pathCost {E : Type*} (lam : E → ℝ) (P : List (E × Bool)) : ℝ :=
  (P.map fun eb => lam eb.1).sum

@[simp]
theorem pathCost_nil {E : Type*} (lam : E → ℝ) : pathCost lam [] = 0 := by
  simp [pathCost]

@[simp]
theorem pathCost_cons {E : Type*} (lam : E → ℝ) (eb : E × Bool) (rest : List (E × Bool)) :
    pathCost lam (eb :: rest) = lam eb.1 + pathCost lam rest := by
  simp [pathCost]

theorem pathCost_append {E : Type*} (lam : E → ℝ) (P Q : List (E × Bool)) :
    pathCost lam (P ++ Q) = pathCost lam P + pathCost lam Q := by
  simp [pathCost, List.map_append, List.sum_append]

theorem pathCost_reverse {E : Type*} (lam : E → ℝ) (P : List (E × Bool)) :
    pathCost lam (reverseOrientedPath P) = pathCost lam P := by
  simp [reverseOrientedPath, pathCost, List.map_reverse, List.map_map, Function.comp_def,
    List.sum_reverse]

theorem pathCost_nonneg {E : Type*} {lam : E → ℝ} (hlam : ∀ e, 0 ≤ lam e)
    (P : List (E × Bool)) : 0 ≤ pathCost lam P := by
  induction P with
  | nil => simp
  | cons eb rest ih => rw [pathCost_cons]; exact add_nonneg (hlam eb.1) ih

theorem pathCost_eq_sum_pathEdgeCount {E : Type*} [Fintype E] [DecidableEq E]
    (lam : E → ℝ) (P : List (E × Bool)) :
    pathCost lam P = ∑ e : E, lam e * (pathEdgeCount P e : ℝ) := by
  induction P with
  | nil => simp
  | cons eb rest ih =>
      rw [pathCost_cons, ih]
      have hsplit : (∑ e : E, lam e * ((pathEdgeCount (eb :: rest) e : ℕ) : ℝ)) =
          (∑ e : E, lam e * (pathEdgeCount rest e : ℝ)) +
            ∑ e : E, lam e * (if eb.1 = e then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [pathEdgeCount_cons]
        split_ifs <;> push_cast <;> ring
      rw [hsplit]
      have hsingle : (∑ e : E, lam e * (if eb.1 = e then (1 : ℝ) else 0)) = lam eb.1 := by
        rw [Finset.sum_eq_single eb.1]
        · simp
        · intro e _ he; simp [he.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsingle, add_comm]

/-- Split an oriented path at an index `i ≤ P.length`, exposing the intermediate vertex. -/
theorem orientedPathConnects_take_drop {V E H : Type*} (N : Network V E H)
    {a b : V} {P : List (E × Bool)} (hP : OrientedPathConnects N a b P)
    (i : ℕ) (hi : i ≤ P.length) :
    ∃ v : V, OrientedPathConnects N a v (P.take i) ∧ OrientedPathConnects N v b (P.drop i) := by
  induction P generalizing a i with
  | nil =>
      rw [orientedPathConnects_nil] at hP
      subst hP
      exact ⟨a, by simp, by simp⟩
  | cons eb rest ih =>
      rcases eb with ⟨e, dir⟩
      rw [orientedPathConnects_cons] at hP
      cases i with
      | zero => exact ⟨a, by simp, by simp [orientedPathConnects_cons, hP]⟩
      | succ i =>
          simp only [List.length_cons] at hi
          obtain ⟨v, h1, h2⟩ := ih hP.2 i (Nat.le_of_succ_le_succ hi)
          exact ⟨v, by simp [orientedPathConnects_cons, hP.1, h1], by simpa using h2⟩

/-- **Shortcutting lemma**: for any nonnegative edge weights `lam` and any oriented path `P`
connecting `a` to `b`, there exists an oriented path `Q` connecting `a` to `b` of length at most
`Fintype.card E` and cost at most `pathCost lam P`. -/
theorem exists_short_orientedPath {V E H : Type*} [Fintype E] (N : Network V E H)
    {lam : E → ℝ} (hlam : ∀ e, 0 ≤ lam e) {a b : V} {P : List (E × Bool)}
    (hP : OrientedPathConnects N a b P) :
    ∃ Q : List (E × Bool),
      Q.length ≤ Fintype.card E ∧ OrientedPathConnects N a b Q ∧
        pathCost lam Q ≤ pathCost lam P := by
  suffices h : ∀ L : ℕ, ∀ P : List (E × Bool), P.length = L →
      OrientedPathConnects N a b P →
      ∃ Q : List (E × Bool), Q.length ≤ Fintype.card E ∧
        OrientedPathConnects N a b Q ∧ pathCost lam Q ≤ pathCost lam P by
    exact h P.length P rfl hP
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
      intro P hlen hP
      by_cases hle : P.length ≤ Fintype.card E
      · exact ⟨P, hle, hP, le_rfl⟩
      · have hlt : Fintype.card E < Fintype.card (Fin P.length) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨i, j, hij, heq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin P.length => P[idx.val].1) hlt
        wlog hlt_ij : i.val < j.val generalizing i j
        · exact this j i hij.symm heq.symm (by omega)
        obtain ⟨vi, htake_i, hdrop_i⟩ := orientedPathConnects_take_drop N hP i.val i.isLt.le
        obtain ⟨vj, htake_j, hdrop_j⟩ := orientedPathConnects_take_drop N hP j.val j.isLt.le
        have hdrop_i_cons : P.drop i.val = P[i.val] :: P.drop (i.val + 1) :=
            List.drop_eq_getElem_cons i.isLt
        have hdrop_j_cons : P.drop j.val = P[j.val] :: P.drop (j.val + 1) :=
            List.drop_eq_getElem_cons j.isLt
        rw [hdrop_i_cons, orientedPathConnects_cons] at hdrop_i
        rw [hdrop_j_cons, orientedPathConnects_cons] at hdrop_j
        by_cases hdir : P[i.val].2 = P[j.val].2
        · have hveq : vi = vj := by rw [← hdrop_i.1, ← hdrop_j.1, heq, hdir]
          subst hveq
          let P' := P.take i.val ++ P.drop j.val
          have hP'_conn : OrientedPathConnects N a b P' :=
            orientedPathConnects_append N htake_i
              (hdrop_j_cons ▸ (orientedPathConnects_cons _ _ _ _ _ _).mpr hdrop_j)
          have hP'_len : P'.length < L := by
            simp only [P', List.length_append, List.length_take, List.length_drop]; omega
          have hP'_cost : pathCost lam P' ≤ pathCost lam P := by
            have hdecomp : P =
                P.take i.val ++ (P.drop i.val).take (j.val - i.val) ++ P.drop j.val := by
              have h1 : P.take i.val ++ P.drop i.val = P := List.take_append_drop i.val P
              have h2 : (P.drop i.val).take (j.val - i.val) ++ (P.drop i.val).drop (j.val - i.val) =
                  P.drop i.val := List.take_append_drop (j.val - i.val) (P.drop i.val)
              rw [List.drop_drop, show i.val + (j.val - i.val) = j.val by omega] at h2
              rw [List.append_assoc, h2, h1]
            have hmid : 0 ≤ pathCost lam ((P.drop i.val).take (j.val - i.val)) :=
                pathCost_nonneg hlam _
            have hsum : pathCost lam P = pathCost lam (P.take i.val) +
                pathCost lam ((P.drop i.val).take (j.val - i.val)) +
                    pathCost lam (P.drop j.val) := by
              conv_lhs => rw [hdecomp]
              simp only [pathCost_append]
            rw [show pathCost lam P' =
                pathCost lam (P.take i.val) + pathCost lam (P.drop j.val) from
              pathCost_append lam _ _]
            linarith
          obtain ⟨Q, hQlen, hQconn, hQcost⟩ := ih P'.length hP'_len P' rfl hP'_conn
          exact ⟨Q, hQlen, hQconn, hQcost.trans hP'_cost⟩
        · have hveq : (if P[j.val].2 then N.edgeSrc P[j.val].1 else N.edgeDst P[j.val].1) = vi := by
            rw [← hdrop_i.1, heq]
            cases hi_d : P[i.val].2 <;> cases hj_d : P[j.val].2 <;> simp_all
          let P' := P.take i.val ++ P.drop (j.val + 1)
          have hP'_conn : OrientedPathConnects N a b P' :=
            orientedPathConnects_append N htake_i (hveq ▸ hdrop_j.2)
          have hP'_len : P'.length < L := by
            simp only [P', List.length_append, List.length_take, List.length_drop]; omega
          have hP'_cost : pathCost lam P' ≤ pathCost lam P := by
            have hdecomp : P =
                P.take i.val ++ (P.drop i.val).take (j.val + 1 - i.val) ++ P.drop (j.val + 1) := by
              have h1 : P.take i.val ++ P.drop i.val = P := List.take_append_drop i.val P
              have h2 : (P.drop i.val).take (j.val + 1 - i.val) ++ (P.drop i.val).drop (j.val +
                  1 - i.val) =
                  P.drop i.val := List.take_append_drop (j.val + 1 - i.val) (P.drop i.val)
              rw [List.drop_drop, show i.val + (j.val + 1 - i.val) = j.val + 1 by omega] at h2
              rw [List.append_assoc, h2, h1]
            have hmid : 0 ≤ pathCost lam ((P.drop i.val).take (j.val + 1 - i.val)) :=
              pathCost_nonneg hlam _
            have hsum : pathCost lam P = pathCost lam (P.take i.val) +
                pathCost lam ((P.drop i.val).take (j.val + 1 - i.val)) +
                pathCost lam (P.drop (j.val + 1)) := by
              conv_lhs => rw [hdecomp]
              simp only [pathCost_append]
            rw [show pathCost lam P' =
                pathCost lam (P.take i.val) + pathCost lam (P.drop (j.val + 1)) from
              pathCost_append lam _ _]
            linarith
          obtain ⟨Q, hQlen, hQconn, hQcost⟩ := ih P'.length hP'_len P' rfl hP'_conn
          exact ⟨Q, hQlen, hQconn, hQcost.trans hP'_cost⟩

/-- Forward edge multiplicity along an oriented path `P`. -/
def pathFwd {E : Type*} [DecidableEq E] (P : List (E × Bool)) (e : E) : ℝ :=
  (P.countP fun eb => decide (eb.1 = e ∧ eb.2 = false) : ℕ)

/-- Backward edge multiplicity along an oriented path `P`. -/
def pathBwd {E : Type*} [DecidableEq E] (P : List (E × Bool)) (e : E) : ℝ :=
  (P.countP fun eb => decide (eb.1 = e ∧ eb.2 = true) : ℕ)

@[simp]
theorem pathFwd_nil {E : Type*} [DecidableEq E] (e : E) :
    pathFwd ([] : List (E × Bool)) e = 0 := by simp [pathFwd]

@[simp]
theorem pathBwd_nil {E : Type*} [DecidableEq E] (e : E) :
    pathBwd ([] : List (E × Bool)) e = 0 := by simp [pathBwd]

theorem pathFwd_nonneg {E : Type*} [DecidableEq E] (P : List (E × Bool)) (e : E) :
    0 ≤ pathFwd P e := Nat.cast_nonneg _

theorem pathBwd_nonneg {E : Type*} [DecidableEq E] (P : List (E × Bool)) (e : E) :
    0 ≤ pathBwd P e := Nat.cast_nonneg _

private theorem countP_fwd_add_bwd {E : Type*} [DecidableEq E] (P : List (E × Bool)) (e : E) :
    (P.countP fun eb => decide (eb.1 = e ∧ eb.2 = false)) +
    (P.countP fun eb => decide (eb.1 = e ∧ eb.2 = true)) = pathEdgeCount P e := by
  induction P with
  | nil => simp
  | cons eb rest ih =>
      rcases eb with ⟨e', dir⟩
      rw [List.countP_cons, List.countP_cons, pathEdgeCount_cons]
      cases dir <;> by_cases he : e' = e <;>
        simp only [he, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, and_true,
          decide_true, decide_false, ↓reduceIte] <;> omega

theorem pathFwd_add_pathBwd {E : Type*} [DecidableEq E] (P : List (E × Bool)) (e : E) :
    pathFwd P e + pathBwd P e = (pathEdgeCount P e : ℝ) := by
  unfold pathFwd pathBwd
  exact_mod_cast countP_fwd_add_bwd P e

/-- Unit flow conservation for an oriented path `P` connecting `a` to `b`. -/
theorem pathFlow_conserve {V E H : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (N : Network V E H) {a b : V} {P : List (E × Bool)} (hP : OrientedPathConnects N a b P)
    (v : V) :
    (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
      (if N.edgeDst e = v then (1 : ℝ) else 0)) * (pathFwd P e - pathBwd P e)) =
      (if a = v then (1 : ℝ) else 0) - (if b = v then (1 : ℝ) else 0) := by
  induction P generalizing a with
  | nil =>
      rw [orientedPathConnects_nil] at hP; subst hP
      simp
  | cons eb rest ih =>
      rcases eb with ⟨e0, dir⟩
      rw [orientedPathConnects_cons] at hP
      have hrest := ih hP.2
      have hstep : ∀ e : E, pathFwd ((e0, dir) :: rest) e - pathBwd ((e0, dir) :: rest) e =
          (pathFwd rest e - pathBwd rest e) +
            if e0 = e then (if dir then (-1 : ℝ) else 1) else 0 := fun e => by
        simp only [pathFwd, pathBwd, List.countP_cons]
        cases dir <;> by_cases he : e0 = e <;> simp [he] <;> ring
      calc ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then (1 : ℝ) else 0)) *
              (pathFwd ((e0, dir) :: rest) e - pathBwd ((e0, dir) :: rest) e)
          = (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then (1 : ℝ) else 0)) * (pathFwd rest e - pathBwd rest e)) +
            (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then (1 : ℝ) else 0)) *
              (if e0 = e then (if dir then (-1 : ℝ) else 1) else 0)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun e _ => by rw [hstep e, mul_add]
        _ = ((if (if dir then N.edgeSrc e0 else N.edgeDst e0) = v then (1 : ℝ) else 0) -
              (if b = v then (1 : ℝ) else 0)) +
            (((if N.edgeSrc e0 = v then (1 : ℝ) else 0) -
              (if N.edgeDst e0 = v then (1 : ℝ) else 0)) * (if dir then (-1 : ℝ) else 1)) := by
              rw [hrest]
              congr 1
              rw [Finset.sum_eq_single e0]
              · simp
              · intro e _ hne; simp [hne.symm]
              · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        _ = (if a = v then (1 : ℝ) else 0) - (if b = v then (1 : ℝ) else 0) := by
              rw [← hP.1]
              cases dir <;> simp

/-! ### 2. Finite bounded-length paths and hierarchical tree routing -/

private def finPathsAux (m : ℕ) : ℕ → Finset (List (Fin m × Bool))
  | 0 => {[]}
  | L + 1 =>
      finPathsAux m L ∪
        (Finset.univ : Finset (Fin m × Bool)).biUnion fun eb =>
          (finPathsAux m L).image (eb :: ·)

private theorem mem_finPathsAux_iff (m L : ℕ) (P : List (Fin m × Bool)) :
    P ∈ finPathsAux m L ↔ P.length ≤ L := by
  induction L generalizing P with
  | zero =>
      simp only [finPathsAux, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ L ih =>
      simp only [finPathsAux, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, ih]
      cases P with
      | nil => simp
      | cons eb rest =>
          simp only [List.length_cons, Nat.succ_le_succ_iff, List.cons.injEq]
          constructor
          · rintro (h | ⟨eb', rest', hlen, rfl, rfl⟩) <;> omega
          · intro h; exact Or.inr ⟨eb, rest, h, rfl, rfl⟩

private def treeRouteUp {X C E : Type*} [DecidableEq X] (T : HierarchicalTree X) (rep : X → C)
    (seg : C → C → List (E × Bool)) (x y : X) : ℕ → List (E × Bool)
  | 0 => []
  | r + 1 =>
      if hr : r < T.numLevels then
        let i : Fin T.numLevels := ⟨r, hr⟩
        if T.label i.castSucc x = T.label i.castSucc y then
          treeRouteUp T rep seg x y r
        else
          treeRouteUp T rep seg x y r ++
            seg (rep (T.center i.castSucc x)) (rep (T.center i.succ x))
      else treeRouteUp T rep seg x y r

private theorem treeRouteUp_connects {V E H X C : Type*} [DecidableEq X] (N : Network V E H)
    (toV : C → V) (T : HierarchicalTree X) (rep : X → C) (seg : C → C → List (E × Bool))
    (hseg : ∀ a b : C, OrientedPathConnects N (toV a) (toV b) (seg a b))
    (x y : X) (r : ℕ) (hr : r ≤ T.numLevels)
    (hdiff : ∀ j : Fin T.numLevels, j.val < r → T.label j.castSucc x ≠ T.label j.castSucc y) :
    OrientedPathConnects N (toV (rep (T.center ⟨0, Nat.succ_pos _⟩ x)))
      (toV (rep (T.center ⟨r, Nat.lt_succ_of_le hr⟩ x))) (treeRouteUp T rep seg x y r) := by
  induction r with
  | zero => simp [treeRouteUp]
  | succ r ih =>
      have hrlt : r < T.numLevels := hr
      have hlab : T.label (⟨r, hrlt⟩ : Fin T.numLevels).castSucc x ≠
          T.label (⟨r, hrlt⟩ : Fin T.numLevels).castSucc y :=
        hdiff ⟨r, hrlt⟩ (Nat.lt_succ_self r)
      have hprev := ih (Nat.le_of_succ_le hr) fun j hj => hdiff j (Nat.lt_succ_of_lt hj)
      simp only [treeRouteUp, hrlt, ↓reduceDIte, hlab, ↓reduceIte]
      exact orientedPathConnects_append N hprev
        (hseg (rep (T.center ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x))
          (rep (T.center ⟨r + 1, Nat.lt_succ_of_le hr⟩ x)))

private theorem treeRouteUp_const_of_eq {X C E : Type*} [DecidableEq X] (T : HierarchicalTree X)
    (rep : X → C) (seg : C → C → List (E × Bool)) (x y : X) {L r : ℕ} (hLr : L ≤ r)
    (heq : ∀ j : Fin T.numLevels, L ≤ j.val → T.label j.castSucc x = T.label j.castSucc y) :
    treeRouteUp T rep seg x y r = treeRouteUp T rep seg x y L := by
  induction hLr with
  | refl => rfl
  | @step m hm ih =>
      rw [treeRouteUp]
      split_ifs with hlt
      · dsimp only
        split_ifs with hlab
        · exact ih
        · exact (hlab (heq ⟨m, hlt⟩ hm)).elim
      · exact ih

private theorem pathEdgeCount_treeRouteUp {X C E : Type*} [DecidableEq X] [DecidableEq E]
    (T : HierarchicalTree X) (rep : X → C) (seg : C → C → List (E × Bool))
    (x y : X) (e : E) :
    pathEdgeCount (treeRouteUp T rep seg x y T.numLevels) e =
      ∑ i : Fin T.numLevels,
        if T.label i.castSucc x = T.label i.castSucc y then 0
        else pathEdgeCount (seg (rep (T.center i.castSucc x)) (rep (T.center i.succ x))) e := by
  have haux : ∀ r : ℕ, r ≤ T.numLevels →
      pathEdgeCount (treeRouteUp T rep seg x y r) e =
        ∑ i : Fin T.numLevels with i.val < r,
          if T.label i.castSucc x = T.label i.castSucc y then 0
          else pathEdgeCount (seg (rep (T.center i.castSucc x)) (rep (T.center i.succ x))) e := by
    intro r
    induction r with
    | zero => intro _; simp [treeRouteUp]
    | succ r ih =>
        intro hr
        have hrlt : r < T.numLevels := hr
        set idx : Fin T.numLevels := ⟨r, hrlt⟩
        have hsplit : (Finset.univ.filter fun i : Fin T.numLevels => i.val < r + 1) =
            insert idx (Finset.univ.filter fun i : Fin T.numLevels => i.val < r) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          omega
        have hnotmem : idx ∉ Finset.univ.filter fun i : Fin T.numLevels => i.val < r := by
          simp [idx]
        rw [hsplit, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hr)]
        simp only [treeRouteUp, hrlt, ↓reduceDIte]
        by_cases hlab : T.label idx.castSucc x = T.label idx.castSucc y
        · dsimp only [idx] at hlab
          simp only [idx, hlab, ↓reduceIte, zero_add]
        · dsimp only [idx] at hlab
          simp only [idx, hlab, ↓reduceIte, pathEdgeCount_append, add_comm]
  rw [haux T.numLevels le_rfl]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hi i.isLt).elim

private def treePathOf {X C E : Type*} [DecidableEq X] (T : HierarchicalTree X)
    (qMk : C → X) (rep : X → C) (seg : C → C → List (E × Bool)) (a b : C) : List (E × Bool) :=
  seg a (rep (qMk a)) ++
  treeRouteUp T rep seg (qMk a) (qMk b) T.numLevels ++
  reverseOrientedPath (treeRouteUp T rep seg (qMk b) (qMk a) T.numLevels) ++
  seg (rep (qMk b)) b

private theorem treePathOf_connects {V E H X C : Type*} [DecidableEq X] (N : Network V E H)
    (toV : C → V) (T : HierarchicalTree X) (qMk : C → X) (rep : X → C)
    (seg : C → C → List (E × Bool))
    (hseg : ∀ a b : C, OrientedPathConnects N (toV a) (toV b) (seg a b)) (a b : C) :
    OrientedPathConnects N (toV a) (toV b) (treePathOf T qMk rep seg a b) := by
  let x := qMk a
  let y := qMk b
  let diffEq : Finset (Fin (T.numLevels + 1)) :=
    Finset.univ.filter fun l => T.label l x = T.label l y
  have hne_eq : diffEq.Nonempty := ⟨Fin.last T.numLevels, by
    simp only [diffEq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact T.label_top x y⟩
  let L := diffEq.min' hne_eq
  have hL_eq : T.label L x = T.label L y := (Finset.mem_filter.mp (Finset.min'_mem _ hne_eq)).2
  have hL_mono : ∀ (i : Fin (T.numLevels + 1)), L.val ≤ i.val → T.label i x = T.label i y := by
    intro i hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    induction d generalizing i with
    | zero =>
        have hEq : i = L := Fin.ext (by omega)
        exact hEq ▸ hL_eq
    | succ d ih =>
        have hlt : L.val + d < T.numLevels := by have := i.isLt; omega
        let prev : Fin T.numLevels := ⟨L.val + d, hlt⟩
        have hprev := ih prev.castSucc (by dsimp [prev]; omega) (by dsimp [prev])
        have hsucc := HierarchicalTree.label_succ_eq_of_label_eq hprev
        have hi_eq : prev.succ = i := Fin.ext (by dsimp [prev]; omega)
        exact hi_eq ▸ hsucc
  have hL_ge : ∀ j : Fin T.numLevels, L.val ≤ j.val →
      T.label j.castSucc x = T.label j.castSucc y := fun j hj => hL_mono j.castSucc hj
  have hL_lt : ∀ j : Fin T.numLevels, j.val < L.val →
      T.label j.castSucc x ≠ T.label j.castSucc y := fun j hj heq => by
    have hmem : j.castSucc ∈ diffEq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    exact not_lt.mpr (Finset.min'_le diffEq j.castSucc hmem) hj
  have hupX : treeRouteUp T rep seg x y T.numLevels = treeRouteUp T rep seg x y L.val :=
    treeRouteUp_const_of_eq T rep seg x y (Nat.le_of_lt_succ L.isLt) hL_ge
  have hupY : treeRouteUp T rep seg y x T.numLevels = treeRouteUp T rep seg y x L.val :=
    treeRouteUp_const_of_eq T rep seg y x (Nat.le_of_lt_succ L.isLt) fun j hj => (hL_ge j hj).symm
  have hconnX :=
      treeRouteUp_connects N toV T rep seg hseg x y L.val (Nat.le_of_lt_succ L.isLt) hL_lt
  have hconnY := treeRouteUp_connects N toV T rep seg hseg y x L.val (Nat.le_of_lt_succ L.isLt)
    fun j hj h => hL_lt j hj h.symm
  have hcenter_L : T.center ⟨L.val, L.isLt⟩ x = T.center ⟨L.val, L.isLt⟩ y :=
    HierarchicalTree.center_eq_of_label_eq hL_eq
  have h0 : (⟨0, Nat.zero_lt_succ T.numLevels⟩ : Fin (T.numLevels + 1)) = 0 := rfl
  rw [h0, T.center_zero x] at hconnX
  rw [h0, T.center_zero y, ← hcenter_L] at hconnY
  have h1 := orientedPathConnects_append N (hseg a (rep x)) (hupX.symm ▸ hconnX)
  have h2 := orientedPathConnects_append N h1 (orientedPathConnects_reverse N (hupY.symm ▸ hconnY))
  exact orientedPathConnects_append N h2 (hseg (rep y) b)

private theorem cut_indicator_sum_pair {L : Type*} [Fintype L] [DecidableEq L]
    (a b : L) (f : L → ℝ) :
    (∑ ℓ : L, if (a = ℓ ↔ b ≠ ℓ) then f ℓ else 0) = if a = b then 0 else f a + f b := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have hno : ¬(a = ℓ ↔ a ≠ ℓ) := fun h => if h1 : a = ℓ then (h.mp h1) h1 else h1 (h.mpr h1)
    simp only [hno, ↓reduceIte]
  · simp only [hab, ↓reduceIte]
    have hsub : ∀ ℓ ∈ (Finset.univ : Finset L), ℓ ∉ ({a, b} : Finset L) →
        (if (a = ℓ ↔ b ≠ ℓ) then f ℓ else 0) = 0 := by
      intro ℓ _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hno : ¬(a = ℓ ↔ b ≠ ℓ) := fun h => Ne.symm hnot.1 (h.mpr (Ne.symm hnot.2))
      simp only [hno, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset L)) hsub, Finset.sum_pair hab]
    have ha : a = a ↔ b ≠ a := ⟨fun _ => Ne.symm hab, fun _ => rfl⟩
    have hb : a = b ↔ b ≠ b := ⟨fun h => (hab h).elim, fun h => (h rfl).elim⟩
    split_ifs
    rfl

/-! ### 3. Gupta (2004) + FRT single-component `O(log |V|)` oblivious routing -/

private lemma wellFormed_cap_facts {inst : EncodedLinearCostInstance} (hwf : inst.WellFormed)
    {uStar : Fin inst.network.edges.length → ℝ} (huStar : uStar ∈ inst.capSet) :
    ((∀ e ∈ inst.network.edges,
        e.1 < inst.network.numVertices ∧ e.2 < inst.network.numVertices) ∧
      ∀ h ∈ inst.network.commodities,
        h.1 < inst.network.numVertices ∧ h.2 < inst.network.numVertices) ∧
      uStar ∈ dynCapSet inst.network.toNatNetwork inst.demandSet ∧
      (∀ e : Fin inst.network.edges.length, 0 ≤ uStar e) ∧
      (∀ e : Fin inst.network.edges.length, 0 ≤ inst.costVec e) := by
  have hwf' := (EncodedLinearCostInstance.wellFormed_iff inst).mp hwf
  have hv := (EncodedNetwork.validEndpoints_iff inst.network).mp hwf'.1
  have huStar_dyn : uStar ∈ dynCapSet inst.network.toNatNetwork inst.demandSet :=
    EncodedLinearCostInstance.capSet_eq inst ▸ huStar
  exact ⟨hv, huStar_dyn, (mem_dynCapSet_iff.mp huStar_dyn).1,
    EncodedLinearCostInstance.costVec_nonneg hwf⟩

private theorem gupta_demand_bound {inst : EncodedLinearCostInstance}
    (hwf : inst.WellFormed) {uStar : Fin inst.network.edges.length → ℝ}
    (huStar : uStar ∈ inst.capSet) {inC : ℕ → Prop} [DecidablePred inC]
    {X : Type} [Fintype X] [DecidableEq X] [MetricSpace X]
    (qMk : {v : Fin inst.network.numVertices // inC v.val} → X)
    (rep : X → {v : Fin inst.network.numVertices // inC v.val})
    (hrep_eq : ∀ x : X, qMk (rep x) = x)
    (minPath : {v : Fin inst.network.numVertices // inC v.val} →
      {v : Fin inst.network.numVertices // inC v.val} → List (Fin inst.network.edges.length × Bool))
    (hdist : ∀ a b, dist (qMk a) (qMk b) = pathCost inst.costVec (minPath a b))
    {B_D : ℝ} (hBD : ∀ d ∈ inst.demandSet, (∑ h : Fin inst.network.commodities.length, d h) ≤ B_D)
    (T : HierarchicalTree X)
    (cutS : Fin T.numLevels → (Fin (T.numLevels + 1) → X) → Finset ℕ)
    (cutCap : Fin T.numLevels → (Fin (T.numLevels + 1) → X) → ℝ)
    (hcutCap : ∀ i ℓ, cutCap i ℓ =
      ∑ e : Fin inst.network.edges.length with
        (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
          inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ), uStar e)
    (hmem_cutS_C : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X)
      (a : {v : Fin inst.network.numVertices // inC v.val}),
      a.val.val ∈ cutS i ℓ ↔ T.label i.castSucc (qMk a) = ℓ)
    (clusterPath : Fin T.numLevels → (Fin (T.numLevels + 1) → X) →
      List (Fin inst.network.edges.length × Bool))
    (hclusterPath_eq : ∀ (i : Fin T.numLevels) (x : X),
      clusterPath i (T.label i.castSucc x) =
        minPath (rep (T.center i.castSucc x)) (rep (T.center i.succ x)))
    (paths : Fin inst.network.commodities.length → List (Fin inst.network.edges.length × Bool))
    (hpaths : ∀ (h : Fin inst.network.commodities.length)
      (a b : {v : Fin inst.network.numVertices // inC v.val}),
      a.val.val = inst.network.commodities[h.val].1 →
          b.val.val = inst.network.commodities[h.val].2 →
      paths h = treePathOf T qMk rep minPath a b)
    (uC : Fin inst.network.edges.length → ℝ)
    (huC : ∀ e, uC e =
      (if inst.costVec e = 0 then
        B_D * ∑ h : Fin inst.network.commodities.length, (pathEdgeCount (paths h) e : ℝ)
      else 0) +
      ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
        cutCap i ℓ * (pathEdgeCount (clusterPath i ℓ) e : ℝ)) :
    ∀ e : Fin inst.network.edges.length, inC inst.network.edges[e.val].1 →
      ∀ d ∈ inst.demandSet,
        (∑ h : Fin inst.network.commodities.length with
          inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
          d h * (pathEdgeCount (paths h) e : ℝ)) ≤ uC e := by
  classical
  obtain ⟨hv, huStar_dyn, huStar_nn, hlam⟩ := wellFormed_cap_facts hwf huStar
  have hzero_edge : ∀ {P : List (Fin inst.network.edges.length × Bool)}
      {e : Fin inst.network.edges.length},
      pathCost inst.costVec P = 0 → 0 < inst.costVec e → pathEdgeCount P e = 0 := by
    intro P e h0 hpos
    by_contra hne
    have hge : (1 : ℝ) ≤ (pathEdgeCount P e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hsum := pathCost_eq_sum_pathEdgeCount inst.costVec P
    have hsingle : inst.costVec e * (pathEdgeCount P e : ℝ) ≤
        ∑ e' : Fin inst.network.edges.length, inst.costVec e' * (pathEdgeCount P e' : ℝ) :=
      Finset.single_le_sum (fun e' _ => mul_nonneg (hlam e') (Nat.cast_nonneg _))
        (Finset.mem_univ e)
    nlinarith
  intro e _ d hd
  have hd0 : ∀ h, 0 ≤ d h :=
    ((EncodedPolytope.mem_demandSetAt_iff inst.polytope _ d).mp
      (EncodedLinearCostInstance.demandSet_eq inst ▸ hd)).1
  rw [huC e]
  by_cases hlam0 : inst.costVec e = 0
  · simp only [hlam0, ↓reduceIte]
    have h1 : (∑ h : Fin inst.network.commodities.length with
          inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
          d h * (pathEdgeCount (paths h) e : ℝ)) ≤
        B_D * ∑ h : Fin inst.network.commodities.length, (pathEdgeCount (paths h) e : ℝ) := by
      have hdh_le : ∀ h : Fin inst.network.commodities.length, d h ≤ B_D := fun h =>
        (Finset.single_le_sum (fun h' _ => hd0 h') (Finset.mem_univ h)).trans (hBD d hd)
      calc ∑ h : Fin inst.network.commodities.length with
              inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
              d h * (pathEdgeCount (paths h) e : ℝ)
          ≤ ∑ h : Fin inst.network.commodities.length,
              d h * (pathEdgeCount (paths h) e : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun h => mul_nonneg (hd0 h) (Nat.cast_nonneg _)
        _ ≤ ∑ h : Fin inst.network.commodities.length,
              B_D * (pathEdgeCount (paths h) e : ℝ) :=
            Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hdh_le h) (Nat.cast_nonneg _)
        _ = B_D * ∑ h : Fin inst.network.commodities.length,
              (pathEdgeCount (paths h) e : ℝ) := (Finset.mul_sum _ _ _).symm
    have h2 : 0 ≤ ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
        cutCap i ℓ * (pathEdgeCount (clusterPath i ℓ) e : ℝ) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ℓ _ =>
        mul_nonneg (hcutCap i ℓ ▸ Finset.sum_nonneg fun e' _ => huStar_nn e') (Nat.cast_nonneg _)
    linarith
  · simp only [hlam0, ↓reduceIte, zero_add]
    have hlam_pos : 0 < inst.costVec e := lt_of_le_of_ne (hlam e) (Ne.symm hlam0)
    have hcount_h : ∀ (h : Fin inst.network.commodities.length)
        (hs : inC inst.network.commodities[h.val].1) (ht : inC inst.network.commodities[h.val].2),
        (pathEdgeCount (paths h) e : ℝ) =
          ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
            if (inst.network.toNatNetwork.commSrc h ∈ cutS i ℓ ↔
              inst.network.toNatNetwork.commDst h ∉ cutS i ℓ)
            then (pathEdgeCount (clusterPath i ℓ) e : ℝ) else 0 := by
      intro h hs ht
      let a : {v : Fin inst.network.numVertices // inC v.val} :=
        ⟨⟨inst.network.commodities[h.val].1, (hv.2 _ (List.getElem_mem h.isLt)).1⟩, hs⟩
      let b : {v : Fin inst.network.numVertices // inC v.val} :=
        ⟨⟨inst.network.commodities[h.val].2, (hv.2 _ (List.getElem_mem h.isLt)).2⟩, ht⟩
      have h0a : pathEdgeCount (minPath a (rep (qMk a))) e = 0 :=
        hzero_edge (by rw [← hdist, hrep_eq, dist_self]) hlam_pos
      have h0b : pathEdgeCount (minPath (rep (qMk b)) b) e = 0 :=
        hzero_edge (by rw [← hdist, hrep_eq, dist_self]) hlam_pos
      rw [hpaths h a b rfl rfl, treePathOf, pathEdgeCount_append, pathEdgeCount_append,
        pathEdgeCount_append, pathEdgeCount_reverse, h0a, h0b, zero_add, add_zero,
        pathEdgeCount_treeRouteUp, pathEdgeCount_treeRouteUp, Nat.cast_add, Nat.cast_sum,
        Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrhs : (∑ ℓ : Fin (T.numLevels + 1) → X,
          if (inst.network.toNatNetwork.commSrc h ∈ cutS i ℓ ↔
            inst.network.toNatNetwork.commDst h ∉ cutS i ℓ)
          then (pathEdgeCount (clusterPath i ℓ) e : ℝ) else 0) =
          ∑ ℓ : Fin (T.numLevels + 1) → X,
            if (T.label i.castSucc (qMk a) = ℓ ↔ T.label i.castSucc (qMk b) ≠ ℓ)
            then (pathEdgeCount (clusterPath i ℓ) e : ℝ) else 0 :=
        Finset.sum_congr rfl fun ℓ _ => by
          rw [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
          have hA : inst.network.commodities[h.val].1 ∈ cutS i ℓ ↔
              T.label i.castSucc (qMk a) = ℓ := hmem_cutS_C i ℓ a
          have hB : inst.network.commodities[h.val].2 ∈ cutS i ℓ ↔
              T.label i.castSucc (qMk b) = ℓ := hmem_cutS_C i ℓ b
          simp only [hA, hB, ne_eq]
      rw [hrhs, cut_indicator_sum_pair]
      by_cases hlab : T.label i.castSucc (qMk a) = T.label i.castSucc (qMk b)
      · simp only [hlab, ↓reduceIte, Nat.cast_zero, add_zero]
      · have hlab' : T.label i.castSucc (qMk b) ≠ T.label i.castSucc (qMk a) := Ne.symm hlab
        simp only [hlab, hlab', ↓reduceIte, hclusterPath_eq]
    have hrout := (mem_dynCapSet_iff.mp huStar_dyn).2 d hd
    calc ∑ h : Fin inst.network.commodities.length with
            inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
            d h * (pathEdgeCount (paths h) e : ℝ)
        = ∑ h : Fin inst.network.commodities.length with
            inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
            ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
              (if (inst.network.toNatNetwork.commSrc h ∈ cutS i ℓ ↔
                inst.network.toNatNetwork.commDst h ∉ cutS i ℓ)
                then d h else 0) * (pathEdgeCount (clusterPath i ℓ) e : ℝ) := by
            refine Finset.sum_congr rfl fun h hh => ?_
            obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hh).2
            rw [hcount_h h hs ht, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> ring
      _ = ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
            (∑ h : Fin inst.network.commodities.length with
              inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
              if (inst.network.toNatNetwork.commSrc h ∈ cutS i ℓ ↔
                inst.network.toNatNetwork.commDst h ∉ cutS i ℓ)
              then d h else 0) * (pathEdgeCount (clusterPath i ℓ) e : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ℓ _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
            cutCap i ℓ * (pathEdgeCount (clusterPath i ℓ) e : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ℓ _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hcut := hrout.cut_lower_bound (cutS i ℓ)
            rw [hcutCap i ℓ]
            calc ∑ h : Fin inst.network.commodities.length with
                  inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
                  (if (inst.network.toNatNetwork.commSrc h ∈ cutS i ℓ ↔
                    inst.network.toNatNetwork.commDst h ∉ cutS i ℓ)
                    then d h else 0)
                ≤ ∑ h : Fin inst.network.commodities.length,
                    if (inst.network.toNatNetwork.commSrc h ∈ cutS i ℓ ↔
                      inst.network.toNatNetwork.commDst h ∉ cutS i ℓ)
                    then d h else 0 :=
                  Finset.sum_le_univ_sum_of_nonneg fun h => by
                    split_ifs <;> [exact hd0 h; exact le_rfl]
              _ = ∑ h : Fin inst.network.commodities.length with
                    (inst.network.toNatNetwork.commSrc h ∈ cutS i ℓ ↔
                      inst.network.toNatNetwork.commDst h ∉ cutS i ℓ),
                    |d h| := by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_congr rfl fun h _ => (abs_of_nonneg (hd0 h)).symm
              _ ≤ _ := hcut

private theorem gupta_cost_bound {inst : EncodedLinearCostInstance}
    (hwf : inst.WellFormed) {uStar : Fin inst.network.edges.length → ℝ}
    (huStar : uStar ∈ inst.capSet) {inC : ℕ → Prop} [DecidablePred inC]
    {X : Type} [Fintype X] [MetricSpace X]
    (qMk : {v : Fin inst.network.numVertices // inC v.val} → X)
    (minPath : {v : Fin inst.network.numVertices // inC v.val} →
      {v : Fin inst.network.numVertices // inC v.val} → List (Fin inst.network.edges.length × Bool))
    (hminPath_min : ∀ a b P, OrientedPathConnects inst.network.toNatNetwork a.val.val b.val.val P →
      pathCost inst.costVec (minPath a b) ≤ pathCost inst.costVec P)
    (hdist : ∀ a b, dist (qMk a) (qMk b) = pathCost inst.costVec (minPath a b))
    (hcard_ge : 2 ≤ Fintype.card X) (hcard_le : Fintype.card X ≤ inst.network.numVertices)
    (hedge_dst : ∀ e : Fin inst.network.edges.length,
      inC inst.network.edges[e.val].1 → inC inst.network.edges[e.val].2)
    (hedge_src : ∀ e : Fin inst.network.edges.length,
      inC inst.network.edges[e.val].2 → inC inst.network.edges[e.val].1)
    {B_D : ℝ} (T : HierarchicalTree X)
    (w : X → X → ℝ)
    (hw_sum : ∀ F : X → X → ℝ, (∑ p : X, ∑ q : X, w p q * F p q) =
      ∑ e : Fin inst.network.edges.length,
        if he : inC inst.network.edges[e.val].1 then
          uStar e * F
            (qMk ⟨⟨inst.network.edges[e.val].1,
              (((EncodedNetwork.validEndpoints_iff inst.network).mp
                ((EncodedLinearCostInstance.wellFormed_iff inst).mp hwf).1).1 _
                  (List.getElem_mem e.isLt)).1⟩, he⟩)
            (qMk ⟨⟨inst.network.edges[e.val].2,
              (((EncodedNetwork.validEndpoints_iff inst.network).mp
                ((EncodedLinearCostInstance.wellFormed_iff inst).mp hwf).1).1 _
                  (List.getElem_mem e.isLt)).2⟩, hedge_dst e he⟩)
        else 0)
    (hTbound : (∑ p : X, ∑ q : X, w p q * T.treeDist p q) ≤
      144 * Real.log (Fintype.card X : ℝ) * ∑ p : X, ∑ q : X, w p q * dist p q)
    (cutS : Fin T.numLevels → (Fin (T.numLevels + 1) → X) → Finset ℕ)
    (cutCap : Fin T.numLevels → (Fin (T.numLevels + 1) → X) → ℝ)
    (hcutCap : ∀ i ℓ, cutCap i ℓ =
      ∑ e : Fin inst.network.edges.length with
        (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
          inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ), uStar e)
    (hmem_cutS : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X) (v : ℕ),
      v ∈ cutS i ℓ ↔ ∃ c : {v : Fin inst.network.numVertices // inC v.val},
        c.val.val = v ∧ T.label i.castSucc (qMk c) = ℓ)
    (hmem_cutS_C : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X)
      (a : {v : Fin inst.network.numVertices // inC v.val}),
      a.val.val ∈ cutS i ℓ ↔ T.label i.castSucc (qMk a) = ℓ)
    (clusterPath : Fin T.numLevels → (Fin (T.numLevels + 1) → X) →
      List (Fin inst.network.edges.length × Bool))
    (hclusterPath_cost : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X),
      pathCost inst.costVec (clusterPath i ℓ) ≤ T.edgeWeight i)
    (paths : Fin inst.network.commodities.length → List (Fin inst.network.edges.length × Bool))
    (uC : Fin inst.network.edges.length → ℝ)
    (huC : ∀ e, uC e =
      (if inst.costVec e = 0 then
        B_D * ∑ h : Fin inst.network.commodities.length, (pathEdgeCount (paths h) e : ℝ)
      else 0) +
      ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
        cutCap i ℓ * (pathEdgeCount (clusterPath i ℓ) e : ℝ)) :
    (∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
      inst.costVec e * uC e) ≤
      144 * Real.log (max 2 inst.network.numVertices) *
        ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
          inst.costVec e * uStar e := by
  classical
  obtain ⟨hv, huStar_dyn, huStar_nn, hlam⟩ := wellFormed_cap_facts hwf huStar
  let srcC (e : Fin inst.network.edges.length) (he : inC inst.network.edges[e.val].1) :
      {v : Fin inst.network.numVertices // inC v.val} :=
    ⟨⟨inst.network.edges[e.val].1, (hv.1 _ (List.getElem_mem e.isLt)).1⟩, he⟩
  let dstC (e : Fin inst.network.edges.length) (he : inC inst.network.edges[e.val].1) :
      {v : Fin inst.network.numVertices // inC v.val} :=
    ⟨⟨inst.network.edges[e.val].2, (hv.1 _ (List.getElem_mem e.isLt)).2⟩, hedge_dst e he⟩
  have hzero_drop : ∀ e : Fin inst.network.edges.length,
      inst.costVec e * (if inst.costVec e = 0 then
        B_D * ∑ h : Fin inst.network.commodities.length, (pathEdgeCount (paths h) e : ℝ)
      else 0) = 0 := fun e => by split_ifs with h <;> simp [h]
  have hcut_edge : ∀ (i : Fin T.numLevels) (e : Fin inst.network.edges.length)
      (he : inC inst.network.edges[e.val].1),
      (∑ ℓ : Fin (T.numLevels + 1) → X,
        if (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
          inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ)
        then T.edgeWeight i else 0) =
        if T.label i.castSucc (qMk (srcC e he)) = T.label i.castSucc (qMk (dstC e he)) then 0
        else 2 * T.edgeWeight i := by
    intro i e he
    have hrhs : (∑ ℓ : Fin (T.numLevels + 1) → X,
        if (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
          inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ)
        then T.edgeWeight i else 0) =
        ∑ ℓ : Fin (T.numLevels + 1) → X,
          if (T.label i.castSucc (qMk (srcC e he)) = ℓ ↔
            T.label i.castSucc (qMk (dstC e he)) ≠ ℓ)
          then T.edgeWeight i else 0 :=
      Finset.sum_congr rfl fun ℓ _ => by
        rw [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst]
        have hS : inst.network.edges[e.val].1 ∈ cutS i ℓ ↔
            T.label i.castSucc (qMk (srcC e he)) = ℓ := hmem_cutS_C i ℓ (srcC e he)
        have hD : inst.network.edges[e.val].2 ∈ cutS i ℓ ↔
            T.label i.castSucc (qMk (dstC e he)) = ℓ := hmem_cutS_C i ℓ (dstC e he)
        simp only [hS, hD, ne_eq]
    rw [hrhs, cut_indicator_sum_pair]
    split_ifs <;> ring
  have hcut_only_C : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X)
      (e : Fin inst.network.edges.length),
      (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
        inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ) →
      inC inst.network.edges[e.val].1 := by
    intro i ℓ e hsep
    by_cases hs : inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ
    · rw [EncodedNetwork.toNatNetwork_edgeSrc] at hs
      obtain ⟨c, hc, _⟩ := (hmem_cutS i ℓ _).mp hs
      exact hc ▸ c.property
    · have ht : inst.network.toNatNetwork.edgeDst e ∈ cutS i ℓ :=
        by_contra fun hnt => hs (hsep.mpr hnt)
      rw [EncodedNetwork.toNatNetwork_edgeDst] at ht
      obtain ⟨c, hc, _⟩ := (hmem_cutS i ℓ _).mp ht
      exact hedge_src e (hc ▸ c.property)
  have hsum_w_dist : (∑ p : X, ∑ q : X, w p q * dist p q) ≤
      ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
        inst.costVec e * uStar e := by
    rw [hw_sum dist, Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases he : inC inst.network.edges[e.val].1
    · simp only [he, ↓reduceDIte, ↓reduceIte]
      rw [hdist, mul_comm (inst.costVec e)]
      refine mul_le_mul_of_nonneg_left ?_ (huStar_nn e)
      have h1edge : OrientedPathConnects inst.network.toNatNetwork
          (srcC e he).val.val (dstC e he).val.val [(e, false)] := by
        simp [orientedPathConnects_cons, srcC, dstC]
      exact (hminPath_min (srcC e he) (dstC e he) [(e, false)] h1edge).trans_eq
        (by simp [pathCost])
    · simp [he]
  have hlog_le : Real.log (Fintype.card X : ℝ) ≤ Real.log (max 2 inst.network.numVertices) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Fintype.card X by omega))
      ((by exact_mod_cast hcard_le :
        (Fintype.card X : ℝ) ≤ (inst.network.numVertices : ℝ)).trans (le_max_right _ _))
  have hsum_nn : 0 ≤ ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
      inst.costVec e * uStar e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hlam e) (huStar_nn e)
  have hlog_nn : 0 ≤ Real.log (Fintype.card X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card X by omega))
  calc ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
        inst.costVec e * uC e
      = ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
          ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
            cutCap i ℓ * (inst.costVec e * (pathEdgeCount (clusterPath i ℓ) e : ℝ)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [huC e, mul_add, hzero_drop e, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ => by ring
    _ = ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
          cutCap i ℓ * ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
            inst.costVec e * (pathEdgeCount (clusterPath i ℓ) e : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ℓ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
          cutCap i ℓ * T.edgeWeight i := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ℓ _ => ?_
          refine mul_le_mul_of_nonneg_left ?_
            (hcutCap i ℓ ▸ Finset.sum_nonneg fun e' _ => huStar_nn e')
          calc ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
                inst.costVec e * (pathEdgeCount (clusterPath i ℓ) e : ℝ)
              ≤ ∑ e : Fin inst.network.edges.length,
                  inst.costVec e * (pathEdgeCount (clusterPath i ℓ) e : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (hlam e) (Nat.cast_nonneg _)
            _ = pathCost inst.costVec (clusterPath i ℓ) :=
                (pathCost_eq_sum_pathEdgeCount inst.costVec _).symm
            _ ≤ T.edgeWeight i := hclusterPath_cost i ℓ
    _ = ∑ e : Fin inst.network.edges.length,
          if he : inC inst.network.edges[e.val].1 then
            uStar e * T.treeDist (qMk (srcC e he)) (qMk (dstC e he))
          else 0 := by
          have hstep :
              (∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
                cutCap i ℓ * T.edgeWeight i) =
              ∑ e : Fin inst.network.edges.length, uStar e *
                ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
                  if (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
                    inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ)
                  then T.edgeWeight i else 0 := by
            have h1 : ∀ i : Fin T.numLevels,
                (∑ ℓ : Fin (T.numLevels + 1) → X, cutCap i ℓ * T.edgeWeight i) =
                ∑ e : Fin inst.network.edges.length, uStar e *
                  ∑ ℓ : Fin (T.numLevels + 1) → X,
                    if (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
                      inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ)
                    then T.edgeWeight i else 0 := fun i => by
              trans ∑ ℓ : Fin (T.numLevels + 1) → X, ∑ e : Fin inst.network.edges.length, uStar e *
                if (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
                  inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ)
                then T.edgeWeight i else 0
              · refine Finset.sum_congr rfl fun ℓ _ => ?_
                simp only [hcutCap i ℓ, Finset.sum_filter, Finset.sum_mul]
                exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
            simp_rw [h1]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
          rw [hstep]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : inC inst.network.edges[e.val].1
          · simp only [he, ↓reduceDIte]
            congr 1
            rw [HierarchicalTree.treeDist_eq_sum]
            exact Finset.sum_congr rfl fun i _ => hcut_edge i e he
          · simp only [he, ↓reduceDIte]
            have hzero : (∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
                if (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
                  inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ)
                then T.edgeWeight i else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ℓ _ => by
                have hno : ¬(inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
                    inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ) :=
                  fun hs => he (hcut_only_C i ℓ e hs)
                simp only [hno, ↓reduceIte]
            rw [hzero, mul_zero]
    _ = ∑ p : X, ∑ q : X, w p q * T.treeDist p q := (hw_sum T.treeDist).symm
    _ ≤ 144 * Real.log (Fintype.card X : ℝ) * (∑ p : X, ∑ q : X, w p q * dist p q) := hTbound
    _ ≤ 144 * Real.log (max 2 inst.network.numVertices) *
          ∑ e : Fin inst.network.edges.length with inC inst.network.edges[e.val].1,
            inst.costVec e * uStar e :=
        (mul_le_mul_of_nonneg_left hsum_w_dist (mul_nonneg (by norm_num) hlog_nn)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 144)) hsum_nn)

private theorem gupta_nontrivial_component {inst : EncodedLinearCostInstance}
    (hwf : inst.WellFormed) {uStar : Fin inst.network.edges.length → ℝ}
    (huStar : uStar ∈ inst.capSet)
    {inC : ℕ → Prop} [DecidablePred inC] {X : Type} [Fintype X] [MetricSpace X]
    (qMk : {v : Fin inst.network.numVertices // inC v.val} → X)
    (rep : X → {v : Fin inst.network.numVertices // inC v.val})
    (hrep_eq : ∀ x : X, qMk (rep x) = x)
    (minPath : {v : Fin inst.network.numVertices // inC v.val} →
      {v : Fin inst.network.numVertices // inC v.val} → List (Fin inst.network.edges.length × Bool))
    (hminPath_conn : ∀ a b,
      OrientedPathConnects inst.network.toNatNetwork a.val.val b.val.val (minPath a b))
    (hminPath_min : ∀ a b P, OrientedPathConnects inst.network.toNatNetwork a.val.val b.val.val P →
      pathCost inst.costVec (minPath a b) ≤ pathCost inst.costVec P)
    (hdist : ∀ a b, dist (qMk a) (qMk b) = pathCost inst.costVec (minPath a b))
    (hcard_ge : 2 ≤ Fintype.card X) (hcard_le : Fintype.card X ≤ inst.network.numVertices)
    (hedge_dst : ∀ e : Fin inst.network.edges.length,
      inC inst.network.edges[e.val].1 → inC inst.network.edges[e.val].2)
    (hedge_src : ∀ e : Fin inst.network.edges.length,
      inC inst.network.edges[e.val].2 → inC inst.network.edges[e.val].1)
    {B_D : ℝ} (hBD_nn : 0 ≤ B_D)
    (hBD : ∀ d ∈ inst.demandSet, (∑ h : Fin inst.network.commodities.length, d h) ≤ B_D) :
    let m := inst.network.edges.length
    let k := inst.network.commodities.length
    ∃ (paths : Fin k → List (Fin m × Bool)) (uC : Fin m → ℝ),
      (∀ e : Fin m, 0 ≤ uC e) ∧
      (∀ h : Fin k, inC inst.network.commodities[h.val].1 → inC inst.network.commodities[h.val].2 →
        OrientedPathConnects inst.network.toNatNetwork
          inst.network.commodities[h.val].1 inst.network.commodities[h.val].2 (paths h)) ∧
      (∀ e : Fin m, inC inst.network.edges[e.val].1 → ∀ d ∈ inst.demandSet,
        (∑ h : Fin k with
          inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
          d h * (pathEdgeCount (paths h) e : ℝ)) ≤ uC e) ∧
      (∑ e : Fin m with inC inst.network.edges[e.val].1, inst.costVec e * uC e) ≤
        144 * Real.log (max 2 inst.network.numVertices) *
          ∑ e : Fin m with inC inst.network.edges[e.val].1, inst.costVec e * uStar e := by
  classical
  obtain ⟨hv, _, huStar_nn, _⟩ := wellFormed_cap_facts hwf huStar
  let C := {v : Fin inst.network.numVertices // inC v.val}
  let srcC (e : Fin inst.network.edges.length) (he : inC inst.network.edges[e.val].1) : C :=
    ⟨⟨inst.network.edges[e.val].1, (hv.1 _ (List.getElem_mem e.isLt)).1⟩, he⟩
  let dstC (e : Fin inst.network.edges.length) (he : inC inst.network.edges[e.val].1) : C :=
    ⟨⟨inst.network.edges[e.val].2, (hv.1 _ (List.getElem_mem e.isLt)).2⟩, hedge_dst e he⟩
  let w : X → X → ℝ := fun p q =>
    ∑ e : Fin inst.network.edges.length,
      if he : inC inst.network.edges[e.val].1 then
        if qMk (srcC e he) = p ∧ qMk (dstC e he) = q then uStar e else 0
      else 0
  have hw_nn : ∀ p q : X, 0 ≤ w p q := fun p q => Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact huStar_nn e
    · exact le_rfl
    · exact le_rfl
  obtain ⟨T, hTstep, hTbound⟩ := exists_hierarchicalTree_weighted_bound (w := w) hcard_ge hw_nn
  let cutS (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X) : Finset ℕ :=
    (Finset.univ.filter fun c : C => T.label i.castSucc (qMk c) = ℓ).image fun c => c.val.val
  let cutCap (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X) : ℝ :=
    ∑ e : Fin inst.network.edges.length with
      (inst.network.toNatNetwork.edgeSrc e ∈ cutS i ℓ ↔
        inst.network.toNatNetwork.edgeDst e ∉ cutS i ℓ), uStar e
  have hmem_cutS : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X) (v : ℕ),
      v ∈ cutS i ℓ ↔ ∃ c : C, c.val.val = v ∧ T.label i.castSucc (qMk c) = ℓ := by
    intro i ℓ v
    simp only [cutS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc, hv'⟩ => ⟨c, hv', hc⟩, fun ⟨c, hv', hc⟩ => ⟨c, hc, hv'⟩⟩
  have hmem_cutS_C : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X) (a : C),
      a.val.val ∈ cutS i ℓ ↔ T.label i.castSucc (qMk a) = ℓ := fun i ℓ a => by
    rw [hmem_cutS]
    exact ⟨fun ⟨c, hc, hl⟩ => (show c = a from Subtype.ext (Fin.ext hc)) ▸ hl,
      fun hl => ⟨a, rfl, hl⟩⟩
  let clusterPath (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X) :
      List (Fin inst.network.edges.length × Bool) :=
    if h : ∃ x : X, T.label i.castSucc x = ℓ then
      minPath (rep (T.center i.castSucc h.choose)) (rep (T.center i.succ h.choose))
    else []
  have hclusterPath_eq : ∀ (i : Fin T.numLevels) (x : X),
      clusterPath i (T.label i.castSucc x) =
        minPath (rep (T.center i.castSucc x)) (rep (T.center i.succ x)) := by
    intro i x
    have hex : ∃ z : X, T.label i.castSucc z = T.label i.castSucc x := ⟨x, rfl⟩
    simp only [clusterPath, hex, ↓reduceDIte]
    have hlab : T.label i.castSucc hex.choose = T.label i.castSucc x := hex.choose_spec
    rw [HierarchicalTree.center_eq_of_label_eq hlab,
      HierarchicalTree.center_eq_of_label_eq (HierarchicalTree.label_succ_eq_of_label_eq hlab)]
  have hclusterPath_cost : ∀ (i : Fin T.numLevels) (ℓ : Fin (T.numLevels + 1) → X),
      pathCost inst.costVec (clusterPath i ℓ) ≤ T.edgeWeight i := by
    intro i ℓ
    dsimp only [clusterPath]
    split_ifs with h
    · calc pathCost inst.costVec (minPath (rep (T.center i.castSucc h.choose))
              (rep (T.center i.succ h.choose)))
          = dist (qMk (rep (T.center i.castSucc h.choose)))
              (qMk (rep (T.center i.succ h.choose))) := (hdist _ _).symm
        _ = dist (T.center i.castSucc h.choose) (T.center i.succ h.choose) := by
              rw [hrep_eq, hrep_eq]
        _ ≤ T.edgeWeight i := hTstep i h.choose
    · rw [pathCost_nil]; exact T.edgeWeight_nonneg i
  let paths : Fin inst.network.commodities.length → List (Fin inst.network.edges.length × Bool) :=
    fun h =>
      if hs : inC inst.network.commodities[h.val].1 then
        if ht : inC inst.network.commodities[h.val].2 then
          treePathOf T qMk rep minPath
            ⟨⟨inst.network.commodities[h.val].1, (hv.2 _ (List.getElem_mem h.isLt)).1⟩, hs⟩
            ⟨⟨inst.network.commodities[h.val].2, (hv.2 _ (List.getElem_mem h.isLt)).2⟩, ht⟩
        else []
      else []
  let uC : Fin inst.network.edges.length → ℝ := fun e =>
    (if inst.costVec e = 0 then
      B_D * ∑ h : Fin inst.network.commodities.length, (pathEdgeCount (paths h) e : ℝ)
    else 0) +
    ∑ i : Fin T.numLevels, ∑ ℓ : Fin (T.numLevels + 1) → X,
      cutCap i ℓ * (pathEdgeCount (clusterPath i ℓ) e : ℝ)
  have hpaths_eq : ∀ (h : Fin inst.network.commodities.length) (a b : C),
      a.val.val = inst.network.commodities[h.val].1 →
          b.val.val = inst.network.commodities[h.val].2 →
      paths h = treePathOf T qMk rep minPath a b := by
    intro h a b ha hb
    have hs : inC inst.network.commodities[h.val].1 := ha ▸ a.property
    have ht : inC inst.network.commodities[h.val].2 := hb ▸ b.property
    dsimp only [paths]
    simp only [hs, ht, ↓reduceDIte]
    have ha' : (⟨⟨inst.network.commodities[h.val].1, (hv.2 _ (List.getElem_mem h.isLt)).1⟩,
        hs⟩ : C) =
        a := Subtype.ext (Fin.ext ha.symm)
    have hb' : (⟨⟨inst.network.commodities[h.val].2, (hv.2 _ (List.getElem_mem h.isLt)).2⟩,
        ht⟩ : C) =
        b := Subtype.ext (Fin.ext hb.symm)
    rw [ha', hb']
  have hsum_w : ∀ F : X → X → ℝ, (∑ p : X, ∑ q : X, w p q * F p q) =
      ∑ e : Fin inst.network.edges.length,
        if he : inC inst.network.edges[e.val].1 then
          uStar e * F (qMk (srcC e he)) (qMk (dstC e he))
        else 0 := fun F => by
    simp_rw [w, Finset.sum_mul]
    trans ∑ e : Fin inst.network.edges.length, ∑ p : X, ∑ q : X,
      (if he : inC inst.network.edges[e.val].1 then
        if qMk (srcC e he) = p ∧ qMk (dstC e he) = q then uStar e else 0
      else 0) * F p q
    · rw [show (∑ p : X, ∑ q : X, ∑ e : Fin inst.network.edges.length,
          (if he : inC inst.network.edges[e.val].1 then
            if qMk (srcC e he) = p ∧ qMk (dstC e he) = q then uStar e else 0
          else 0) * F p q) =
          ∑ p : X, ∑ e : Fin inst.network.edges.length, ∑ q : X,
            (if he : inC inst.network.edges[e.val].1 then
              if qMk (srcC e he) = p ∧ qMk (dstC e he) = q then uStar e else 0
            else 0) * F p q from Finset.sum_congr rfl fun _ _ => Finset.sum_comm,
        Finset.sum_comm]
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : inC inst.network.edges[e.val].1
      · simp only [he, ↓reduceDIte]
        rw [Finset.sum_eq_single (qMk (srcC e he))]
        · rw [Finset.sum_eq_single (qMk (dstC e he))]
          · simp
          · intro q _ hq; simp [Ne.symm hq]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        · intro p _ hp
          exact Finset.sum_eq_zero fun q _ => by simp [Ne.symm hp]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      · simp [he]
  refine ⟨paths, uC, ?_, ?_, ?_, ?_⟩
  · intro e
    refine add_nonneg (by split_ifs <;> positivity) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ℓ _ =>
      mul_nonneg (Finset.sum_nonneg fun e' _ => huStar_nn e') (Nat.cast_nonneg _)
  · intro h hs ht
    dsimp only [paths]
    simp only [hs, ht, ↓reduceDIte]
    exact treePathOf_connects inst.network.toNatNetwork (fun c : C => c.val.val) T qMk rep minPath
      hminPath_conn
      ⟨⟨inst.network.commodities[h.val].1, (hv.2 _ (List.getElem_mem h.isLt)).1⟩, hs⟩
      ⟨⟨inst.network.commodities[h.val].2, (hv.2 _ (List.getElem_mem h.isLt)).2⟩, ht⟩
  · exact gupta_demand_bound hwf huStar qMk rep hrep_eq minPath hdist hBD T cutS cutCap
      (fun _ _ => rfl) hmem_cutS_C clusterPath hclusterPath_eq paths hpaths_eq uC (fun _ => rfl)
  · exact gupta_cost_bound hwf huStar qMk minPath hminPath_min hdist hcard_ge hcard_le
      hedge_dst hedge_src T w hsum_w hTbound cutS cutCap (fun _ _ => rfl) hmem_cutS hmem_cutS_C
      clusterPath hclusterPath_cost paths uC (fun _ => rfl)

/-- **Gupta (2004) single-component oblivious routing theorem**: on a connected component `C`
(vertices reachable from `root`) of a well-formed encoded linear-cost instance with feasible
dynamic capacity vector `uStar ∈ inst.capSet`, there exist fixed connecting paths `paths h` for
every commodity `h` inside `C` and nonnegative edge capacities `uC` dominating the resulting
static load over all `d ∈ inst.demandSet` whose linear cost on `C` is at most
`144 * log (max 2 |V|)` times the linear cost of `uStar` on `C`. -/
theorem component_gupta_routing {inst : EncodedLinearCostInstance} (hwf : inst.WellFormed)
    {uStar : Fin inst.network.edges.length → ℝ} (huStar : uStar ∈ inst.capSet)
    (root : Fin inst.network.numVertices)
    [DecidablePred fun v : ℕ => ∃ P : List (Fin inst.network.edges.length × Bool),
      OrientedPathConnects inst.network.toNatNetwork root.val v P] :
    let m := inst.network.edges.length
    let k := inst.network.commodities.length
    let inC : ℕ → Prop := fun v =>
      ∃ P : List (Fin m × Bool), OrientedPathConnects inst.network.toNatNetwork root.val v P
    ∃ (paths : Fin k → List (Fin m × Bool)) (uC : Fin m → ℝ),
      (∀ e : Fin m, 0 ≤ uC e) ∧
      (∀ h : Fin k,
        inC inst.network.commodities[h.val].1 →
        inC inst.network.commodities[h.val].2 →
        OrientedPathConnects inst.network.toNatNetwork
          inst.network.commodities[h.val].1 inst.network.commodities[h.val].2 (paths h)) ∧
      (∀ e : Fin m,
        inC inst.network.edges[e.val].1 →
        ∀ d ∈ inst.demandSet,
          (∑ h : Fin k with
            inC inst.network.commodities[h.val].1 ∧ inC inst.network.commodities[h.val].2,
            d h * (pathEdgeCount (paths h) e : ℝ)) ≤ uC e) ∧
      (∑ e : Fin m with inC inst.network.edges[e.val].1, inst.costVec e * uC e) ≤
        144 * Real.log (max 2 inst.network.numVertices) *
          ∑ e : Fin m with inC inst.network.edges[e.val].1, inst.costVec e * uStar e := by
  classical
  obtain ⟨hv, huStar_dyn, huStar_nn, hlam⟩ := wellFormed_cap_facts hwf huStar
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let N := inst.network
  let lam := inst.costVec
  let inC : ℕ → Prop := fun v =>
    ∃ P : List (Fin m × Bool), OrientedPathConnects N.toNatNetwork root.val v P
  let C := {v : Fin N.numVertices // inC v.val}
  have hC_conn : ∀ a b : C, ∃ P : List (Fin m × Bool),
      P.length ≤ m ∧ OrientedPathConnects N.toNatNetwork a.val.val b.val.val P := fun a b => by
    obtain ⟨Pa, hPa⟩ := a.property
    obtain ⟨Pb, hPb⟩ := b.property
    have hab := orientedPathConnects_append N.toNatNetwork
      (orientedPathConnects_reverse N.toNatNetwork hPa) hPb
    obtain ⟨Q, hQlen, hQconn, _⟩ := exists_short_orientedPath N.toNatNetwork hlam hab
    exact ⟨Q, by simpa [Fintype.card_fin] using hQlen, hQconn⟩
  let pathsBetween (a b : C) : Finset (List (Fin m × Bool)) :=
    (finPathsAux m m).filter fun P => OrientedPathConnects N.toNatNetwork a.val.val b.val.val P
  have hpaths_ne : ∀ a b : C, (pathsBetween a b).Nonempty := fun a b => by
    obtain ⟨P, hPlen, hPconn⟩ := hC_conn a b
    exact ⟨P, Finset.mem_filter.mpr ⟨(mem_finPathsAux_iff m m P).mpr hPlen, hPconn⟩⟩
  let minPath (a b : C) : List (Fin m × Bool) :=
    (Finset.exists_min_image (pathsBetween a b) (pathCost lam) (hpaths_ne a b)).choose
  have hminPath_conn : ∀ a b : C,
      OrientedPathConnects N.toNatNetwork a.val.val b.val.val (minPath a b) := fun a b =>
    (Finset.mem_filter.mp
      (Finset.exists_min_image (pathsBetween a b) (pathCost lam) (hpaths_ne a b)).choose_spec.1).2
  have hminPath_min : ∀ (a b : C) (P : List (Fin m × Bool)),
      OrientedPathConnects N.toNatNetwork a.val.val b.val.val P →
      pathCost lam (minPath a b) ≤ pathCost lam P := by
    intro a b P hP
    obtain ⟨Q, hQlen, hQconn, hQcost⟩ := exists_short_orientedPath N.toNatNetwork hlam hP
    have hQmem : Q ∈ pathsBetween a b :=
      Finset.mem_filter.mpr
        ⟨(mem_finPathsAux_iff m m Q).mpr (by simpa [Fintype.card_fin] using hQlen), hQconn⟩
    exact ((Finset.exists_min_image (pathsBetween a b) (pathCost lam)
      (hpaths_ne a b)).choose_spec.2 Q hQmem).trans hQcost
  let compDist (a b : C) : ℝ := pathCost lam (minPath a b)
  have hcd_nn : ∀ a b : C, 0 ≤ compDist a b := fun a b => pathCost_nonneg hlam _
  have hcd_self : ∀ a : C, compDist a a = 0 := fun a =>
    le_antisymm
      ((hminPath_min a a [] ((orientedPathConnects_nil _ _ _).mpr rfl)).trans_eq (pathCost_nil lam))
      (hcd_nn a a)
  have hcd_comm : ∀ a b : C, compDist a b = compDist b a := fun a b =>
    le_antisymm
      ((hminPath_min a b (reverseOrientedPath (minPath b a))
        (orientedPathConnects_reverse N.toNatNetwork (hminPath_conn b a))).trans_eq
        (pathCost_reverse lam _))
      ((hminPath_min b a (reverseOrientedPath (minPath a b))
        (orientedPathConnects_reverse N.toNatNetwork (hminPath_conn a b))).trans_eq
        (pathCost_reverse lam _))
  have hcd_tri : ∀ a b c : C, compDist a c ≤ compDist a b + compDist b c := fun a b c =>
    (hminPath_min a c (minPath a b ++ minPath b c)
      (orientedPathConnects_append N.toNatNetwork (hminPath_conn a b) (hminPath_conn b c))).trans_eq
      (pathCost_append lam _ _)
  let eqRel : Setoid C := {
    r := fun a b => compDist a b = 0
    iseqv := ⟨hcd_self, fun h => hcd_comm _ _ ▸ h, fun hab hbc =>
      le_antisymm ((hcd_tri _ _ _).trans (by linarith)) (hcd_nn _ _)⟩
  }
  let X := Quotient eqRel
  let qMk : C → X := Quotient.mk eqRel
  have hqMk_surj : Function.Surjective qMk := Quotient.mk_surjective
  let _ : Fintype X := Fintype.ofSurjective qMk hqMk_surj
  let rep : X → C := Function.surjInv hqMk_surj
  have hrep_eq : ∀ x : X, qMk (rep x) = x := Function.surjInv_eq hqMk_surj
  let dX : X → X → ℝ := Quotient.lift₂ compDist fun a₁ b₁ a₂ b₂ h₁ h₂ => by
    have h₁0 : compDist a₁ a₂ = 0 := h₁
    have h₂0 : compDist b₁ b₂ = 0 := h₂
    have t1 := hcd_tri a₁ a₂ b₁
    have t2 := hcd_tri a₂ b₂ b₁
    have t3 := hcd_tri a₂ a₁ b₂
    have t4 := hcd_tri a₁ b₁ b₂
    have h₁' : compDist a₂ a₁ = 0 := by rw [hcd_comm]; exact h₁0
    have h₂' : compDist b₂ b₁ = 0 := by rw [hcd_comm]; exact h₂0
    linarith
  let _ : MetricSpace X := {
    dist := dX
    dist_self := Quotient.ind fun a => hcd_self a
    dist_comm := Quotient.ind₂ fun a b => hcd_comm a b
    dist_triangle := fun x y z => Quotient.inductionOn₃ x y z fun a b c => hcd_tri a b c
    eq_of_dist_eq_zero := fun {x y} => Quotient.inductionOn₂ x y fun a b h => Quotient.sound h
  }
  have hB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ d ∈ inst.demandSet, (∑ h : Fin k, d h) ≤ B := by
    obtain ⟨Rbd, hRbd⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)).mp
      ((EncodedLinearCostInstance.wellFormed_iff inst).mp hwf).2.2.2.2.2.2.1
    refine ⟨(k : ℝ) * max 0 Rbd, by positivity, fun d hd => ?_⟩
    have hnorm : ‖d‖ ≤ max 0 Rbd := by
      have h1 : dist d 0 ≤ Rbd := Metric.mem_closedBall.mp (hRbd hd)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_right _ _)
    calc ∑ h : Fin k, d h
        ≤ ∑ _h : Fin k, max 0 Rbd := Finset.sum_le_sum fun h _ =>
            (le_abs_self (d h)).trans ((norm_le_pi_norm d h).trans hnorm)
      _ = (k : ℝ) * max 0 Rbd := by simp
  obtain ⟨B_D, hBD_nn, hBD⟩ := hB_ex
  have hedge_dst : ∀ e : Fin m, inC N.edges[e.val].1 → inC N.edges[e.val].2 := fun e he => by
    obtain ⟨P, hP⟩ := he
    refine ⟨P ++ [(e, false)], orientedPathConnects_append N.toNatNetwork hP ?_⟩
    simp [orientedPathConnects_cons]
  have hedge_src : ∀ e : Fin m, inC N.edges[e.val].2 → inC N.edges[e.val].1 := fun e he => by
    obtain ⟨P, hP⟩ := he
    refine ⟨P ++ [(e, true)], orientedPathConnects_append N.toNatNetwork hP ?_⟩
    simp [orientedPathConnects_cons]
  have hcard_le : Fintype.card X ≤ N.numVertices :=
    (Fintype.card_le_of_surjective qMk hqMk_surj).trans
      (by simpa using Fintype.card_subtype_le (fun v : Fin N.numVertices => inC v.val))
  by_cases hcard : 2 ≤ Fintype.card X
  · exact gupta_nontrivial_component hwf huStar qMk rep hrep_eq minPath hminPath_conn hminPath_min
      (fun _ _ => rfl) hcard hcard_le hedge_dst hedge_src hBD_nn hBD
  · have hX_sub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hcd_zero : ∀ a b : C, compDist a b = 0 := fun a b => by
      change dist (qMk a) (qMk b) = 0
      rw [hX_sub.elim (qMk a) (qMk b), dist_self]
    have hzero_edge : ∀ {P : List (Fin m × Bool)} {e : Fin m},
        pathCost lam P = 0 → 0 < lam e → pathEdgeCount P e = 0 := by
      intro P e h0 hpos
      by_contra hne
      have hge : (1 : ℝ) ≤ (pathEdgeCount P e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hsum := pathCost_eq_sum_pathEdgeCount lam P
      have hsingle : lam e * (pathEdgeCount P e : ℝ) ≤
          ∑ e' : Fin m, lam e' * (pathEdgeCount P e' : ℝ) :=
        Finset.single_le_sum (fun e' _ => mul_nonneg (hlam e') (Nat.cast_nonneg _))
          (Finset.mem_univ e)
      nlinarith
    let paths : Fin k → List (Fin m × Bool) := fun h =>
      if hs : inC N.commodities[h.val].1 then
        if ht : inC N.commodities[h.val].2 then
          minPath ⟨⟨N.commodities[h.val].1, (hv.2 _ (List.getElem_mem h.isLt)).1⟩, hs⟩
            ⟨⟨N.commodities[h.val].2, (hv.2 _ (List.getElem_mem h.isLt)).2⟩, ht⟩
        else []
      else []
    let uC : Fin m → ℝ := fun e =>
      if lam e = 0 then B_D * ∑ h : Fin k, (pathEdgeCount (paths h) e : ℝ) else 0
    refine ⟨paths, uC, fun e => by dsimp only [uC]; split_ifs <;> positivity, ?_, ?_, ?_⟩
    · intro h hs ht
      have hs' : inC N.commodities[h.val].1 := hs
      have ht' : inC N.commodities[h.val].2 := ht
      dsimp only [paths]
      simp only [hs', ht', ↓reduceDIte]
      exact hminPath_conn
        ⟨⟨N.commodities[h.val].1, (hv.2 _ (List.getElem_mem h.isLt)).1⟩, hs'⟩
        ⟨⟨N.commodities[h.val].2, (hv.2 _ (List.getElem_mem h.isLt)).2⟩, ht'⟩
    · intro e _ d hd
      have hd0 : ∀ h, 0 ≤ d h :=
        ((EncodedPolytope.mem_demandSetAt_iff inst.polytope _ d).mp
          (EncodedLinearCostInstance.demandSet_eq inst ▸ hd)).1
      by_cases hlam0 : lam e = 0
      · dsimp only [uC]; simp only [hlam0, ↓reduceIte]
        have hdh_le : ∀ h : Fin k, d h ≤ B_D := fun h =>
          (Finset.single_le_sum (fun h' _ => hd0 h') (Finset.mem_univ h)).trans (hBD d hd)
        calc ∑ h : Fin k with inC N.commodities[h.val].1 ∧ inC N.commodities[h.val].2,
              d h * (pathEdgeCount (paths h) e : ℝ)
            ≤ ∑ h : Fin k, d h * (pathEdgeCount (paths h) e : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun h => mul_nonneg (hd0 h) (Nat.cast_nonneg _)
          _ ≤ ∑ h : Fin k, B_D * (pathEdgeCount (paths h) e : ℝ) :=
              Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hdh_le h) (Nat.cast_nonneg _)
          _ = B_D * ∑ h : Fin k, (pathEdgeCount (paths h) e : ℝ) := (Finset.mul_sum _ _ _).symm
      · have hlam_pos : 0 < lam e := lt_of_le_of_ne (hlam e) (Ne.symm hlam0)
        dsimp only [uC]; simp only [hlam0, ↓reduceIte]
        have hzero : (∑ h : Fin k with inC N.commodities[h.val].1 ∧ inC N.commodities[h.val].2,
            d h * (pathEdgeCount (paths h) e : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun h hh => ?_
          obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hh).2
          have h0 : pathEdgeCount (paths h) e = 0 := by
            have hs' : inC N.commodities[h.val].1 := hs
            have ht' : inC N.commodities[h.val].2 := ht
            dsimp only [paths]
            simp only [hs', ht', ↓reduceDIte]
            exact hzero_edge (hcd_zero _ _) hlam_pos
          simp [h0]
        rw [hzero]
    · have hlhs : (∑ e : Fin m with inC N.edges[e.val].1, lam e * uC e) = 0 :=
        Finset.sum_eq_zero fun e _ => by dsimp only [uC]; split_ifs with h <;> simp [h]
      rw [hlhs]
      have hlog_nn : 0 ≤ Real.log (max 2 N.numVertices) :=
        Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (N.numVertices : ℝ)])
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun e _ => mul_nonneg (hlam e) (huStar_nn e))

end RobustNetwork

end PaperLib
