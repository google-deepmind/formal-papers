/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Vehicle-Routing Neighborhoods and Tour-Cost Calculus

Domain-agnostic combinatorial theory of depot-rooted vehicle routes `r : List V`, closed-tour edge
sequences `tourEdges d₀ r`, directed tour traversal costs `tourCost c d₀ r`, and the six classical
intra-route and inter-route VRP neighborhood operators:

1. **Depot-rooted tour edges and costs (`tourEdges`, `tourCost`)**: directed edge list along a
   depot-rooted cycle `d₀ → v₁ → ⋯ → v_k → d₀`, nonnegativity, append decomposition, and exact
   cost invariance under route reversal for symmetric cost matrices (`tourCost_reverse_of_symm`).
2. **Intra-route operators (`routeReverse`, `routeSwap`, `twoOptSlice`)**: full route reversal,
   two-position swap, and Croes 2-opt contiguous segment reversal, together with `List.Perm`,
   `List.Nodup`, length, involutivity, and exact 2-edge symmetric cost-difference identities.
3. **Inter-route and fleet operators (`removeInsertPair`, `interSwapPair`, `seqExchangePair`,
   `fleetApplyPair`)**: single-vertex relocation, cross-route vertex swap, cross-route contiguous
   segment exchange, and lifted multi-vehicle fleet moves preserving total customer multiset,
   fleet-wide `Nodup`, and total customer count.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 4` symmetric routing instance where
   `twoOptSlice` strictly improves `tourCost` while `routeReverse` leaves cost unchanged.

## Main declarations

- `Optimization.chainEdges`, `Optimization.tourEdges`, `Optimization.tourCost`,
  `Optimization.tourCost_nonneg`, `Optimization.tourCost_reverse_of_symm`,
  `Optimization.tourCost_append_reverse_middle_of_symm`.
- `Optimization.routeReverse`, `Optimization.routeSwap`, `Optimization.routeSwap_perm`,
  `Optimization.routeSwap_nodup_iff`, `Optimization.twoOptSlice`, `Optimization.twoOptSlice_perm`,
  `Optimization.twoOptSlice_nodup_iff`, `Optimization.twoOptSlice_involutive`.
- `Optimization.removeInsertPair`, `Optimization.removeInsertPair_perm`,
  `Optimization.interSwapPair`, `Optimization.interSwapPair_perm`,
  `Optimization.seqExchangePair`, `Optimization.seqExchangePair_perm`,
  `Optimization.fleetApplyPair`, `Optimization.fleetApplyPair_flatten_perm`,
  `Optimization.fleetApplyPair_flatten_nodup`.
- `Optimization.vrpWitnessCost`, `Optimization.exists_twoOpt_strictly_improves_fin4`.

## References

* Venkata Sirimuvva Chirala, Kaarthik Sundar, Saravanan Venkatachalam, Jonathon M. Smereka, Sam
  Kassoumeh, *Heuristics for Multi-Vehicle Routing Problem Considering Human-Robot
  Interactions*, arXiv:2208.09607 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Depot-rooted tour edge sequences and traversal costs -/

section TourEdgesAndCost

variable {V : Type*}

/-- Directed consecutive pairs along a nonempty path: `chainEdges [a, b, c] = [(a, b), (b, c)]`. -/
@[expose]
def chainEdges : List V → List (V × V)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: chainEdges (b :: t)

@[simp, grind =]
theorem chainEdges_nil : chainEdges ([] : List V) = [] := rfl

@[simp, grind =]
theorem chainEdges_singleton (a : V) : chainEdges [a] = [] := rfl

@[simp, grind =]
theorem chainEdges_cons_cons (a b : V) (t : List V) :
    chainEdges (a :: b :: t) = (a, b) :: chainEdges (b :: t) := rfl

/-- Directed edges of a depot-rooted closed tour visiting `r` from depot `d₀`: empty when `r = []`,
and `chainEdges (d₀ :: r ++ [d₀])` otherwise. -/
@[expose]
def tourEdges (d₀ : V) (r : List V) : List (V × V) :=
  match r with
  | [] => []
  | a :: t => chainEdges (d₀ :: a :: t ++ [d₀])

theorem tourEdges_def (d₀ : V) (r : List V) :
    tourEdges d₀ r = match r with
      | [] => []
      | a :: t => chainEdges (d₀ :: a :: t ++ [d₀]) := rfl

@[simp, grind =]
theorem tourEdges_nil (d₀ : V) : tourEdges d₀ [] = [] := rfl

@[simp, grind =]
theorem tourEdges_singleton (d₀ a : V) : tourEdges d₀ [a] = [(d₀, a), (a, d₀)] := rfl

/-- Reversal of directed edges `(u, v) ↦ (v, u)` along a list of edges. -/
private def revEdges (es : List (V × V)) : List (V × V) :=
  (es.map Prod.swap).reverse

private lemma chainEdges_append_right_singleton (a : V) (t : List V) (x : V) :
    chainEdges ((a :: t) ++ [x]) =
      chainEdges (a :: t) ++ [((a :: t).getLast (List.cons_ne_nil a t), x)] := by
  induction t generalizing a with
  | nil => simp [chainEdges]
  | cons b t' ih =>
    simp only [List.cons_append, chainEdges_cons_cons, List.getLast_cons (List.cons_ne_nil b t')]
    exact congrArg ((a, b) :: ·) (ih b)

private lemma chainEdges_reverse (l : List V) :
    chainEdges l.reverse = revEdges (chainEdges l) := by
  induction l with
  | nil => simp [revEdges]
  | @cons a t ih =>
    cases t with
    | nil => simp [revEdges]
    | @cons b t' =>
      rw [List.reverse_cons, chainEdges_cons_cons]
      have hne : (b :: t').reverse ≠ [] := by simp
      obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil hne
      have hlast : (u :: us).getLast (List.cons_ne_nil u us) = b := by
        simpa [hu] using List.getLast_reverse (l := b :: t') (by simp)
      rw [hu, chainEdges_append_right_singleton u us a, hlast, ← hu, ih]
      simp [revEdges]

/-- Total directed traversal cost of a depot-rooted route `r` under cost matrix `c`. -/
@[expose]
def tourCost (c : V → V → ℝ) (d₀ : V) (r : List V) : ℝ :=
  ((tourEdges d₀ r).map (fun e ↦ c e.1 e.2)).sum

theorem tourCost_def (c : V → V → ℝ) (d₀ : V) (r : List V) :
    tourCost c d₀ r = ((tourEdges d₀ r).map (fun e ↦ c e.1 e.2)).sum := rfl

@[simp, grind =]
theorem tourCost_nil (c : V → V → ℝ) (d₀ : V) : tourCost c d₀ [] = 0 := rfl

@[simp, grind =]
theorem tourCost_singleton (c : V → V → ℝ) (d₀ a : V) :
    tourCost c d₀ [a] = c d₀ a + c a d₀ := by
  simp [tourCost_def, add_zero]

/-- If all edge costs are nonnegative, then `tourCost` is nonnegative. -/
theorem tourCost_nonneg {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) (d₀ : V) (r : List V) :
    0 ≤ tourCost c d₀ r := by
  rw [tourCost_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact hc e.1 e.2

private lemma sum_map_revEdges {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (es : List (V × V)) :
    ((revEdges es).map (fun e ↦ c e.1 e.2)).sum = (es.map (fun e ↦ c e.1 e.2)).sum := by
  rw [revEdges, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  exact hsym e.2 e.1

private lemma tourEdges_eq_chainEdges (d₀ : V) {r : List V} (hr : r ≠ []) :
    tourEdges d₀ r = chainEdges (d₀ :: r ++ [d₀]) := by
  cases r with
  | nil => exact absurd rfl hr
  | cons a t => rfl

/-- When the cost matrix `c` is symmetric, reversing a route preserves `tourCost`. -/
theorem tourCost_reverse_of_symm {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (d₀ : V) (r : List V) : tourCost c d₀ r.reverse = tourCost c d₀ r := by
  cases r with
  | nil => simp
  | cons a t =>
    have hne1 : a :: t ≠ [] := List.cons_ne_nil a t
    have hne2 : (a :: t).reverse ≠ [] := by simp
    rw [tourCost_def, tourCost_def, tourEdges_eq_chainEdges d₀ hne1,
      tourEdges_eq_chainEdges d₀ hne2]
    have hrev : d₀ :: (a :: t).reverse ++ [d₀] = (d₀ :: a :: t ++ [d₀]).reverse := by
      simp [List.reverse_append]
    rw [hrev, chainEdges_reverse]
    exact sum_map_revEdges hsym _

private lemma chainEdges_append_cons (l₁ l₂ : List V) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    chainEdges (l₁ ++ l₂) =
      chainEdges l₁ ++ [(l₁.getLast hl₁, l₂.head hl₂)] ++ chainEdges l₂ := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl₁
  induction t generalizing a with
  | nil =>
    obtain ⟨b, s, rfl⟩ := List.exists_cons_of_ne_nil hl₂
    simp [chainEdges]
  | cons x xs ih =>
    simp only [List.cons_append, chainEdges_cons_cons,
      List.getLast_cons (List.cons_ne_nil x xs)]
    exact congrArg ((a, x) :: ·) (ih x (List.cons_ne_nil x xs))

private def chainCost (c : V → V → ℝ) (l : List V) : ℝ :=
  ((chainEdges l).map (fun e ↦ c e.1 e.2)).sum

private lemma chainCost_append (c : V → V → ℝ) (l₁ l₂ : List V) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    chainCost c (l₁ ++ l₂) =
      chainCost c l₁ + c (l₁.getLast hl₁) (l₂.head hl₂) + chainCost c l₂ := by
  simp only [chainCost, chainEdges_append_cons l₁ l₂ hl₁ hl₂, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma chainCost_reverse_of_symm {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (l : List V) : chainCost c l.reverse = chainCost c l := by
  rw [chainCost, chainCost, chainEdges_reverse]
  exact sum_map_revEdges hsym _

private lemma getLast_cons_eq_getLastD (d₀ : V) (l : List V) :
    (d₀ :: l).getLast (List.cons_ne_nil d₀ l) = l.getLast?.getD d₀ := by
  cases l with
  | nil => simp
  | cons x xs =>
    rw [List.getLast_cons (List.cons_ne_nil x xs)]
    have h1 : (x :: xs).getLast? = some ((x :: xs).getLast (List.cons_ne_nil x xs)) :=
      List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)
    rw [h1]
    rfl

/-- Closed-cycle sum formula for `tourCost` on a three-segment decomposition `p₁ ++ p₂ ++ p₃`
bracketed by `d₀`: reversing the nonempty middle block `p₂` alters the symmetric tour cost by
exactly the two swapped bridge edges. -/
theorem tourCost_append_reverse_middle_of_symm {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (d₀ : V) (p₁ p₂ p₃ : List V) (hp₂ : p₂ ≠ []) :
    tourCost c d₀ (p₁ ++ p₂.reverse ++ p₃) +
        c (p₁.getLast?.getD d₀) (p₂.head hp₂) +
        c (p₂.getLast hp₂) (p₃.head?.getD d₀) =
      tourCost c d₀ (p₁ ++ p₂ ++ p₃) +
        c (p₁.getLast?.getD d₀) (p₂.getLast hp₂) +
        c (p₂.head hp₂) (p₃.head?.getD d₀) := by
  have hformula : ∀ (b : List V) (hb : b ≠ []),
      tourCost c d₀ (p₁ ++ b ++ p₃) =
        chainCost c (d₀ :: p₁) + c (p₁.getLast?.getD d₀) (b.head hb) + chainCost c b +
          c (b.getLast hb) (p₃.head?.getD d₀) + chainCost c (p₃ ++ [d₀]) := by
    intro b hb
    have hne_all : p₁ ++ b ++ p₃ ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      have := List.length_pos_of_ne_nil hb
      simp only [List.length_append, List.length_nil] at hlen
      omega
    rw [tourCost_def, tourEdges_eq_chainEdges d₀ hne_all]
    change chainCost c (d₀ :: (p₁ ++ b ++ p₃) ++ [d₀]) = _
    have hlist : d₀ :: (p₁ ++ b ++ p₃) ++ [d₀] = (d₀ :: p₁) ++ (b ++ (p₃ ++ [d₀])) := by
      simp [List.append_assoc]
    rw [hlist]
    have hdp1 : d₀ :: p₁ ≠ [] := List.cons_ne_nil d₀ p₁
    have hp3d : p₃ ++ [d₀] ≠ [] := by simp
    have hbp3 : b ++ (p₃ ++ [d₀]) ≠ [] := List.append_ne_nil_of_left_ne_nil hb _
    rw [chainCost_append c (d₀ :: p₁) (b ++ (p₃ ++ [d₀])) hdp1 hbp3]
    rw [chainCost_append c b (p₃ ++ [d₀]) hb hp3d]
    have hhead1 : (b ++ (p₃ ++ [d₀])).head hbp3 = b.head hb := List.head_append_of_ne_nil hb
    have hlast1 : (d₀ :: p₁).getLast hdp1 = p₁.getLast?.getD d₀ := getLast_cons_eq_getLastD d₀ p₁
    have hhead2 : (p₃ ++ [d₀]).head hp3d = p₃.head?.getD d₀ := by
      cases p₃ with
      | nil => simp
      | cons y ys => simp
    rw [hhead1, hlast1, hhead2]
    ring
  have hp₂rev : p₂.reverse ≠ [] := by simp [hp₂]
  rw [hformula p₂ hp₂, hformula p₂.reverse hp₂rev, chainCost_reverse_of_symm hsym p₂,
    List.head_reverse, List.getLast_reverse]
  ring

end TourEdgesAndCost

/-! ### Intra-route neighborhood operators -/

section IntraRoute

variable {V : Type*}

/-- Reverse the visit order of vertices in a route (full route reversal neighborhood). -/
@[expose]
def routeReverse (r : List V) : List V := r.reverse

theorem routeReverse_def (r : List V) : routeReverse r = r.reverse := rfl

@[simp, grind =]
theorem routeReverse_involutive (r : List V) : routeReverse (routeReverse r) = r :=
  List.reverse_reverse r

theorem routeReverse_perm (r : List V) : (routeReverse r).Perm r := List.reverse_perm r

theorem routeReverse_nodup_iff {r : List V} : (routeReverse r).Nodup ↔ r.Nodup :=
  (routeReverse_perm r).nodup_iff

/-- Swap elements at positions `i` and `j` in a route `r`, returning `r` unchanged if either index
is out of bounds or `i = j` (intra-route two-vertex swap neighborhood). -/
@[expose]
def routeSwap (i j : ℕ) (r : List V) : List V :=
  if hi : i < r.length then
    if hj : j < r.length then
      (r.set i r[j]).set j r[i]
    else r
  else r

theorem routeSwap_def (i j : ℕ) (r : List V) :
    routeSwap i j r =
      if hi : i < r.length then
        if hj : j < r.length then
          (r.set i r[j]).set j r[i]
        else r
      else r := rfl

@[simp, grind =]
theorem routeSwap_self (i : ℕ) (r : List V) : routeSwap i i r = r := by
  rw [routeSwap_def]
  split_ifs with hi
  · simp [List.set_getElem_self hi]
  · rfl

@[simp, grind =]
theorem routeSwap_length (i j : ℕ) (r : List V) : (routeSwap i j r).length = r.length := by
  rw [routeSwap_def]
  split_ifs <;> simp

private lemma take_append_getElem_drop_eq {α : Type*} {i : ℕ} {l : List α} (h : i < l.length) :
    l.take i ++ l[i] :: l.drop (i + 1) = l := by
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

private lemma perm_set_swap_aux {α : Type*} (r : List α) {i j : ℕ} (hi : i < r.length)
    (hj : j < r.length) : ((r.set i r[j]).set j r[i]).Perm r := by
  by_cases hij : i = j
  · subst hij; simp [List.set_getElem_self hi]
  · have hpair : ∀ (a b : ℕ) (ha : a < r.length) (hb : b < r.length) (hab : a < b),
        ((r.set a r[b]).set b r[a]).Perm r := by
      intro a b ha hb hab
      have h1 : r.take a ++ r[a] :: r.drop (a + 1) = r := take_append_getElem_drop_eq ha
      have hb' : b - (a + 1) < (r.drop (a + 1)).length := by
        simp only [List.length_drop]; omega
      have hget : (r.drop (a + 1))[b - (a + 1)] = r[b] := by
        rw [List.getElem_drop]
        congr 1; omega
      have h2 : (r.drop (a + 1)).take (b - (a + 1)) ++
          (r.drop (a + 1))[b - (a + 1)] :: (r.drop (a + 1)).drop (b - (a + 1) + 1) =
          r.drop (a + 1) := take_append_getElem_drop_eq hb'
      let p1 := r.take a
      let mid := (r.drop (a + 1)).take (b - (a + 1))
      let p3 := r.drop (b + 1)
      have hp3 : (r.drop (a + 1)).drop (b - (a + 1) + 1) = p3 := by
        rw [List.drop_drop]
        congr 1; omega
      have hdecomp : r = p1 ++ r[a] :: (mid ++ r[b] :: p3) := by
        calc r = p1 ++ r[a] :: r.drop (a + 1) := h1.symm
          _ = p1 ++ r[a] :: (mid ++ r[b] :: p3) := by rw [← hp3, ← hget, h2]
      have hp1 : p1.length = a := by simp [p1]; omega
      have hmid : mid.length = b - (a + 1) := by
        simp only [mid, List.length_take, List.length_drop]; omega
      have hset1 : r.set a r[b] = p1 ++ r[b] :: (mid ++ r[b] :: p3) := by
        calc r.set a r[b]
            = (p1 ++ r[a] :: (mid ++ r[b] :: p3)).set a r[b] :=
                congrArg (fun l ↦ l.set a r[b]) hdecomp
          _ = p1 ++ r[b] :: (mid ++ r[b] :: p3) := by
              rw [List.set_append_right _ _ (by omega), hp1, Nat.sub_self, List.set_cons_zero]
      have hset2 : (r.set a r[b]).set b r[a] = p1 ++ r[b] :: (mid ++ r[a] :: p3) := by
        have hlen12 : (p1 ++ [r[b]] ++ mid).length = b := by
          simp only [List.length_append, List.length_singleton, hp1, hmid]; omega
        calc (r.set a r[b]).set b r[a]
            = ((p1 ++ [r[b]] ++ mid) ++ r[b] :: p3).set b r[a] := by
                rw [hset1]; simp [List.append_assoc]
          _ = (p1 ++ [r[b]] ++ mid) ++ r[a] :: p3 := by
                rw [List.set_append_right _ _ (by omega), hlen12, Nat.sub_self, List.set_cons_zero]
          _ = p1 ++ r[b] :: (mid ++ r[a] :: p3) := by simp [List.append_assoc]
      rw [hset2]
      conv_rhs => rw [hdecomp]
      refine List.Perm.append_left p1 ?_
      have h1' : (r[b] :: (mid ++ r[a] :: p3)).Perm (r[b] :: r[a] :: (mid ++ p3)) :=
        List.Perm.cons r[b] (List.perm_middle (a := r[a]) (l₁ := mid) (l₂ := p3))
      have h2' : (r[a] :: (mid ++ r[b] :: p3)).Perm (r[a] :: r[b] :: (mid ++ p3)) :=
        List.Perm.cons r[a] (List.perm_middle (a := r[b]) (l₁ := mid) (l₂ := p3))
      exact h1'.trans ((List.Perm.swap r[a] r[b] (mid ++ p3)).trans h2'.symm)
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hpair i j hi hj hlt
    · exact absurd heq hij
    · have hswap := hpair j i hj hi hgt
      have hcomm : (r.set i r[j]).set j r[i] = (r.set j r[i]).set i r[j] :=
        List.set_comm r[j] r[i] hij
      rw [hcomm]; exact hswap

/-- `routeSwap` always produces a permutation of `r`. -/
theorem routeSwap_perm (i j : ℕ) (r : List V) : (routeSwap i j r).Perm r := by
  rw [routeSwap_def]
  split_ifs with hi hj
  · exact perm_set_swap_aux r hi hj
  · exact List.Perm.refl r
  · exact List.Perm.refl r

/-- `routeSwap` preserves `List.Nodup`. -/
theorem routeSwap_nodup_iff (i j : ℕ) (r : List V) : (routeSwap i j r).Nodup ↔ r.Nodup :=
  (routeSwap_perm i j r).nodup_iff

/-- Croes 2-opt segment reversal: reverses the contiguous slice `r[i .. j]`
when `i ≤ j < r.length`, and leaves `r` unchanged otherwise. -/
@[expose]
def twoOptSlice (i j : ℕ) (r : List V) : List V :=
  if _h : i ≤ j ∧ j < r.length then
    r.take i ++ ((r.drop i).take (j - i + 1)).reverse ++ r.drop (j + 1)
  else r

theorem twoOptSlice_def (i j : ℕ) (r : List V) :
    twoOptSlice i j r =
      if _h : i ≤ j ∧ j < r.length then
        r.take i ++ ((r.drop i).take (j - i + 1)).reverse ++ r.drop (j + 1)
      else r := rfl

@[simp, grind =]
theorem twoOptSlice_self (i : ℕ) (r : List V) : twoOptSlice i i r = r := by
  rw [twoOptSlice_def]
  split_ifs with h
  · have hi : i < r.length := h.2
    have hsub : i - i + 1 = 1 := by omega
    rw [hsub, List.take_one_drop_eq_of_lt_length hi, List.reverse_singleton,
      List.append_assoc, List.singleton_append]
    exact take_append_getElem_drop_eq hi
  · rfl

/-- `twoOptSlice` always produces a permutation of `r`. -/
theorem twoOptSlice_perm (i j : ℕ) (r : List V) : (twoOptSlice i j r).Perm r := by
  rw [twoOptSlice_def]
  split_ifs with h
  · have hdecomp : r = r.take i ++ (r.drop i).take (j - i + 1) ++ r.drop (j + 1) := by
      conv_lhs => rw [← List.take_append_drop i r]
      rw [List.append_assoc]
      congr 1
      conv_lhs => rw [← List.take_append_drop (j - i + 1) (r.drop i)]
      rw [List.drop_drop]
      congr 2; omega
    conv_rhs => rw [hdecomp]
    exact ((List.Perm.refl _).append_right _ |>.trans
      (List.Perm.append_left _ (List.reverse_perm _))).append_right _
  · exact List.Perm.refl r

/-- `twoOptSlice` preserves `List.Nodup`. -/
theorem twoOptSlice_nodup_iff (i j : ℕ) (r : List V) : (twoOptSlice i j r).Nodup ↔ r.Nodup :=
  (twoOptSlice_perm i j r).nodup_iff

@[simp, grind =]
theorem twoOptSlice_length (i j : ℕ) (r : List V) : (twoOptSlice i j r).length = r.length :=
  (twoOptSlice_perm i j r).length_eq

/-- Applying `twoOptSlice i j` twice restores the original route `r`. -/
theorem twoOptSlice_involutive (i j : ℕ) (r : List V) :
    twoOptSlice i j (twoOptSlice i j r) = r := by
  by_cases h : i ≤ j ∧ j < r.length
  · have hlen : j < (twoOptSlice i j r).length := by rw [twoOptSlice_length]; exact h.2
    have hp1 : (r.take i).length = i := by simp; omega
    have hp2 : ((r.drop i).take (j - i + 1)).length = j - i + 1 := by
      simp only [List.length_take, List.length_drop]; omega
    have hmid_len : ((r.drop i).take (j - i + 1)).reverse.length = j - i + 1 := by
      simpa using hp2
    have hstep1 : twoOptSlice i j r =
        r.take i ++ ((r.drop i).take (j - i + 1)).reverse ++ r.drop (j + 1) := by
      rw [twoOptSlice_def]; split_ifs; rfl
    have htake : (twoOptSlice i j r).take i = r.take i := by
      rw [hstep1, List.append_assoc, List.take_append_of_le_length (by omega)]
      simp [hp1]
    have hdrop : (twoOptSlice i j r).drop (j + 1) = r.drop (j + 1) := by
      have hlen12 : (r.take i ++ ((r.drop i).take (j - i + 1)).reverse).length = j + 1 := by
        rw [List.length_append, hp1, hmid_len]; omega
      rw [hstep1, List.drop_append_of_le_length (by omega)]
      simp [hlen12]
    have hmid : ((twoOptSlice i j r).drop i).take (j - i + 1) =
        ((r.drop i).take (j - i + 1)).reverse := by
      rw [hstep1, List.append_assoc, List.drop_append_of_le_length hp1.symm.le,
        List.drop_eq_nil_of_le hp1.le, List.nil_append,
        List.take_append_of_le_length hmid_len.symm.le, List.take_of_length_le hmid_len.le]
    rw [twoOptSlice_def]
    split_ifs with h2
    · rw [htake, hmid, hdrop, List.reverse_reverse]
      conv_rhs => rw [← List.take_append_drop i r]
      rw [List.append_assoc]
      congr 1
      conv_rhs => rw [← List.take_append_drop (j - i + 1) (r.drop i)]
      rw [List.drop_drop]
      congr 2; omega
    · exact absurd ⟨h.1, hlen⟩ h2
  · have hbase : twoOptSlice i j r = r := by rw [twoOptSlice_def]; split_ifs; rfl
    rw [hbase, hbase]

end IntraRoute

/-! ### Inter-route and fleet neighborhood operators -/

section InterRoute

variable {V : Type*}

/-- Remove the element at index `i` from `r`, returning `(some r[i], r.eraseIdx i)` when
`i < r.length` and `(none, r)` otherwise. -/
@[expose]
def routeRemoveAt (i : ℕ) (r : List V) : Option V × List V :=
  if h : i < r.length then (some r[i], r.eraseIdx i) else (none, r)

/-- Insert `v` at index `min j r.length` into `r` (appending at the end when `j ≥ r.length`). -/
@[expose]
def routeInsertAt (j : ℕ) (v : V) (r : List V) : List V :=
  r.insertIdx (min j r.length) v

/-- Inter-route single-vertex relocation: removes the vertex at position `i` of `r₁` and inserts
it at position `j` of `r₂` (returning `(r₁, r₂)` unchanged when `i ≥ r₁.length`). -/
@[expose]
def removeInsertPair (i j : ℕ) (r₁ r₂ : List V) : List V × List V :=
  match routeRemoveAt i r₁ with
  | (none, _) => (r₁, r₂)
  | (some v, r₁') => (r₁', routeInsertAt j v r₂)

theorem removeInsertPair_def (i j : ℕ) (r₁ r₂ : List V) :
    removeInsertPair i j r₁ r₂ =
      match routeRemoveAt i r₁ with
      | (none, _) => (r₁, r₂)
      | (some v, r₁') => (r₁', routeInsertAt j v r₂) := rfl

private lemma perm_eraseIdx_cons {α : Type*} {i : ℕ} {r : List α} (h : i < r.length) :
    (r[i] :: r.eraseIdx i).Perm r := by
  have hsplit : r.take i ++ r[i] :: r.drop (i + 1) = r := take_append_getElem_drop_eq h
  have herase : r.eraseIdx i = r.take i ++ r.drop (i + 1) := by
    have hlen : (r.take i).length = i := List.length_take_of_le h.le
    conv_lhs => rw [← hsplit]
    rw [List.eraseIdx_append_of_length_le hlen.le, hlen, Nat.sub_self, List.eraseIdx_cons_zero]
  rw [herase]
  conv_rhs => rw [← hsplit]
  exact List.perm_middle.symm

/-- `removeInsertPair` preserves the combined customer multiset across the pair of routes. -/
theorem removeInsertPair_perm (i j : ℕ) (r₁ r₂ : List V) :
    ((removeInsertPair i j r₁ r₂).1 ++ (removeInsertPair i j r₁ r₂).2).Perm (r₁ ++ r₂) := by
  rw [removeInsertPair_def, routeRemoveAt]
  split_ifs with h
  · dsimp only [routeInsertAt]
    have hins : (r₂.insertIdx (min j r₂.length) r₁[i]).Perm (r₁[i] :: r₂) :=
      List.perm_insertIdx r₁[i] r₂ (Nat.min_le_right j r₂.length)
    have h1 : (r₁.eraseIdx i ++ r₂.insertIdx (min j r₂.length) r₁[i]).Perm
        (r₁[i] :: (r₁.eraseIdx i ++ r₂)) :=
      ((List.Perm.refl _).append hins).trans List.perm_middle
    exact h1.trans (List.Perm.append_right r₂ (perm_eraseIdx_cons h))
  · exact List.Perm.refl _

/-- `removeInsertPair` preserves fleet-wide `Nodup` on `r₁ ++ r₂`. -/
theorem removeInsertPair_nodup_iff (i j : ℕ) (r₁ r₂ : List V) :
    ((removeInsertPair i j r₁ r₂).1 ++ (removeInsertPair i j r₁ r₂).2).Nodup ↔
      (r₁ ++ r₂).Nodup :=
  (removeInsertPair_perm i j r₁ r₂).nodup_iff

/-- Inter-route vertex swap: exchanges the vertex at position `i` of `r₁` with the vertex at
position `j` of `r₂` (leaving `(r₁, r₂)` unchanged if either index is out of bounds). -/
@[expose]
def interSwapPair (i j : ℕ) (r₁ r₂ : List V) : List V × List V :=
  if hi : i < r₁.length then
    if hj : j < r₂.length then
      (r₁.set i r₂[j], r₂.set j r₁[i])
    else (r₁, r₂)
  else (r₁, r₂)

theorem interSwapPair_def (i j : ℕ) (r₁ r₂ : List V) :
    interSwapPair i j r₁ r₂ =
      if hi : i < r₁.length then
        if hj : j < r₂.length then
          (r₁.set i r₂[j], r₂.set j r₁[i])
        else (r₁, r₂)
      else (r₁, r₂) := rfl

@[simp, grind =]
theorem interSwapPair_fst_length (i j : ℕ) (r₁ r₂ : List V) :
    (interSwapPair i j r₁ r₂).1.length = r₁.length := by
  rw [interSwapPair_def]; split_ifs <;> simp

@[simp, grind =]
theorem interSwapPair_snd_length (i j : ℕ) (r₁ r₂ : List V) :
    (interSwapPair i j r₁ r₂).2.length = r₂.length := by
  rw [interSwapPair_def]; split_ifs <;> simp

/-- `interSwapPair` preserves the combined customer multiset across `r₁ ++ r₂`. -/
theorem interSwapPair_perm (i j : ℕ) (r₁ r₂ : List V) :
    ((interSwapPair i j r₁ r₂).1 ++ (interSwapPair i j r₁ r₂).2).Perm (r₁ ++ r₂) := by
  rw [interSwapPair_def]
  split_ifs with hi hj
  · have h1 : i < (r₁ ++ r₂).length := by simp; omega
    have h2 : r₁.length + j < (r₁ ++ r₂).length := by simp; omega
    have hswap := perm_set_swap_aux (r₁ ++ r₂) h1 h2
    have hset1 : (r₁ ++ r₂).set i (r₁ ++ r₂)[r₁.length + j] = r₁.set i r₂[j] ++ r₂ := by
      rw [List.set_append_left i (r₁ ++ r₂)[r₁.length + j] hi, List.getElem_append_right (by omega)]
      simp
    have hset2 : (r₁.set i r₂[j] ++ r₂).set (r₁.length + j) (r₁ ++ r₂)[i] =
        r₁.set i r₂[j] ++ r₂.set j r₁[i] := by
      have hle : (r₁.set i r₂[j]).length ≤ r₁.length + j := by simp
      rw [List.set_append_right (r₁.length + j) (r₁ ++ r₂)[i] hle, List.length_set,
        Nat.add_sub_cancel_left, List.getElem_append_left hi]
    rw [hset1, hset2] at hswap
    exact hswap
  · exact List.Perm.refl _
  · exact List.Perm.refl _

/-- `interSwapPair` preserves fleet-wide `Nodup` on `r₁ ++ r₂`. -/
theorem interSwapPair_nodup_iff (i j : ℕ) (r₁ r₂ : List V) :
    ((interSwapPair i j r₁ r₂).1 ++ (interSwapPair i j r₁ r₂).2).Nodup ↔
      (r₁ ++ r₂).Nodup :=
  (interSwapPair_perm i j r₁ r₂).nodup_iff

/-- Inter-route segment exchange: exchanges the contiguous segment of length `len₁` starting at
`i₁` in `r₁` with the contiguous segment of length `len₂` starting at `i₂` in `r₂` (returning
`(r₁, r₂)` unchanged when either slice exceeds the route length). -/
@[expose]
def seqExchangePair (i₁ len₁ i₂ len₂ : ℕ) (r₁ r₂ : List V) : List V × List V :=
  if _h : i₁ + len₁ ≤ r₁.length ∧ i₂ + len₂ ≤ r₂.length then
    let p₁ := r₁.take i₁
    let s₁ := (r₁.drop i₁).take len₁
    let q₁ := r₁.drop (i₁ + len₁)
    let p₂ := r₂.take i₂
    let s₂ := (r₂.drop i₂).take len₂
    let q₂ := r₂.drop (i₂ + len₂)
    (p₁ ++ s₂ ++ q₁, p₂ ++ s₁ ++ q₂)
  else (r₁, r₂)

theorem seqExchangePair_def (i₁ len₁ i₂ len₂ : ℕ) (r₁ r₂ : List V) :
    seqExchangePair i₁ len₁ i₂ len₂ r₁ r₂ =
      if _h : i₁ + len₁ ≤ r₁.length ∧ i₂ + len₂ ≤ r₂.length then
        let p₁ := r₁.take i₁
        let s₁ := (r₁.drop i₁).take len₁
        let q₁ := r₁.drop (i₁ + len₁)
        let p₂ := r₂.take i₂
        let s₂ := (r₂.drop i₂).take len₂
        let q₂ := r₂.drop (i₂ + len₂)
        (p₁ ++ s₂ ++ q₁, p₂ ++ s₁ ++ q₂)
      else (r₁, r₂) := rfl

private lemma append_slice_decomp {α : Type*} (r : List α) (i len : ℕ) :
    r = r.take i ++ (r.drop i).take len ++ r.drop (i + len) := by
  conv_lhs => rw [← List.take_append_drop i r]
  rw [List.append_assoc]
  congr 1
  conv_lhs => rw [← List.take_append_drop len (r.drop i)]
  rw [List.drop_drop, Nat.add_comm]

/-- `seqExchangePair` preserves the combined customer multiset across `r₁ ++ r₂`. -/
theorem seqExchangePair_perm (i₁ len₁ i₂ len₂ : ℕ) (r₁ r₂ : List V) :
    ((seqExchangePair i₁ len₁ i₂ len₂ r₁ r₂).1 ++
      (seqExchangePair i₁ len₁ i₂ len₂ r₁ r₂).2).Perm (r₁ ++ r₂) := by
  rw [seqExchangePair_def]
  split_ifs with h
  · dsimp only
    classical
    refine List.perm_iff_count.mpr fun x ↦ ?_
    have hr₁ := append_slice_decomp r₁ i₁ len₁
    have hr₂ := append_slice_decomp r₂ i₂ len₂
    conv_rhs => rw [hr₁, hr₂]
    simp only [List.count_append]
    omega
  · exact List.Perm.refl _

/-- `seqExchangePair` preserves fleet-wide `Nodup` on `r₁ ++ r₂`. -/
theorem seqExchangePair_nodup_iff (i₁ len₁ i₂ len₂ : ℕ) (r₁ r₂ : List V) :
    ((seqExchangePair i₁ len₁ i₂ len₂ r₁ r₂).1 ++
      (seqExchangePair i₁ len₁ i₂ len₂ r₁ r₂).2).Nodup ↔ (r₁ ++ r₂).Nodup :=
  (seqExchangePair_perm i₁ len₁ i₂ len₂ r₁ r₂).nodup_iff

/-- Apply a two-route operator `op` to distinct vehicles `a ≠ b` in a fleet `R : Fin m → List V`,
leaving all other vehicle routes unchanged. -/
@[expose]
def fleetApplyPair {m : ℕ} (op : List V → List V → List V × List V)
    (a b : Fin m) (R : Fin m → List V) : Fin m → List V :=
  if a = b then R
  else fun k ↦
    if k = a then (op (R a) (R b)).1
    else if k = b then (op (R a) (R b)).2
    else R k

theorem fleetApplyPair_def {m : ℕ} (op : List V → List V → List V × List V)
    (a b : Fin m) (R : Fin m → List V) :
    fleetApplyPair op a b R =
      if a = b then R
      else fun k ↦
        if k = a then (op (R a) (R b)).1
        else if k = b then (op (R a) (R b)).2
        else R k := rfl

@[simp, grind =]
theorem fleetApplyPair_self {m : ℕ} (op : List V → List V → List V × List V)
    (a : Fin m) (R : Fin m → List V) : fleetApplyPair op a a R = R := by
  simp [fleetApplyPair_def]

private lemma count_flatten_ofFn {α : Type*} [DecidableEq α] (x : α) :
    ∀ {m : ℕ} (f : Fin m → List α), (List.ofFn f).flatten.count x = ∑ k : Fin m, (f k).count x
  | 0, _ => by simp
  | _ + 1, f => by
    rw [List.ofFn_succ, List.flatten_cons, List.count_append, Fin.sum_univ_succ,
      count_flatten_ofFn x (fun k ↦ f k.succ)]

/-- Any two-route operator preserving `(op r₁ r₂).1 ++ (op r₁ r₂).2 ~ r₁ ++ r₂` lifts to a fleet
operator preserving the flattened multiset of all customers across the fleet. -/
theorem fleetApplyPair_flatten_perm {m : ℕ} {op : List V → List V → List V × List V}
    (hop : ∀ r₁ r₂, ((op r₁ r₂).1 ++ (op r₁ r₂).2).Perm (r₁ ++ r₂))
    (a b : Fin m) (R : Fin m → List V) :
    (List.ofFn (fleetApplyPair op a b R)).flatten.Perm (List.ofFn R).flatten := by
  by_cases hab : a = b
  · subst hab; simp
  · classical
    refine List.perm_iff_count.mpr fun x ↦ ?_
    rw [count_flatten_ofFn, count_flatten_ofFn]
    have hsum : ∀ (f : Fin m → ℕ),
        ∑ k : Fin m, f k = f a + f b +
          ∑ k ∈ (Finset.univ.erase a).erase b, f k := by
      intro f
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ a),
        ← Finset.add_sum_erase _ f hb_mem]
      ring
    rw [hsum, hsum]
    have hpair_count :
        ((fleetApplyPair op a b R a).count x + (fleetApplyPair op a b R b).count x) =
          (R a).count x + (R b).count x := by
      simp only [fleetApplyPair_def, hab, ↓reduceIte, Ne.symm hab]
      have hpc := List.perm_iff_count.mp (hop (R a) (R b)) x
      simpa [List.count_append] using hpc
    have hrest :
        ∑ k ∈ (Finset.univ.erase a).erase b, (fleetApplyPair op a b R k).count x =
          ∑ k ∈ (Finset.univ.erase a).erase b, (R k).count x := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
      have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [fleetApplyPair_def, hab, hka, hkb]
    omega

/-- Any multiset-preserving two-route operator preserves fleet-wide `Nodup`. -/
theorem fleetApplyPair_flatten_nodup {m : ℕ} {op : List V → List V → List V × List V}
    (hop : ∀ r₁ r₂, ((op r₁ r₂).1 ++ (op r₁ r₂).2).Perm (r₁ ++ r₂))
    (a b : Fin m) (R : Fin m → List V) :
    (List.ofFn (fleetApplyPair op a b R)).flatten.Nodup ↔ (List.ofFn R).flatten.Nodup :=
  (fleetApplyPair_flatten_perm hop a b R).nodup_iff

end InterRoute

/-! ### Non-vacuity and sharpness witnesses on `Fin 4` -/

section Witnesses

/-- Symmetric unit-square-like cost matrix on `Fin 4` (depot `0` and three customers `1, 2, 3`):
diagonal crossings `(0, 2)` and `(1, 3)` cost `4`, while perimeter edges cost `1`. -/
def vrpWitnessCost : Fin 4 → Fin 4 → ℝ
  | 0, 1 => 1 | 1, 0 => 1
  | 1, 2 => 1 | 2, 1 => 1
  | 2, 3 => 1 | 3, 2 => 1
  | 3, 0 => 1 | 0, 3 => 1
  | 0, 2 => 4 | 2, 0 => 4
  | 1, 3 => 4 | 3, 1 => 4
  | _, _ => 0

/-- `vrpWitnessCost` is symmetric. -/
theorem vrpWitnessCost_symm (u v : Fin 4) : vrpWitnessCost u v = vrpWitnessCost v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- On the crossing route `[2, 1, 3]`, `routeReverse` leaves `tourCost` unchanged at `10`, while
`twoOptSlice 0 1` uncrosses `[2, 1, 3]` to `[1, 2, 3]`, strictly reducing `tourCost` from `10`
to `4`. -/
theorem exists_twoOpt_strictly_improves_fin4 :
    let r : List (Fin 4) := [2, 1, 3]
    tourCost vrpWitnessCost 0 (routeReverse r) = tourCost vrpWitnessCost 0 r ∧
    tourCost vrpWitnessCost 0 (twoOptSlice 0 1 r) < tourCost vrpWitnessCost 0 r ∧
    (twoOptSlice 0 1 r).Nodup ∧
    (twoOptSlice 0 1 r).Perm r := by
  dsimp only
  refine ⟨tourCost_reverse_of_symm vrpWitnessCost_symm 0 [2, 1, 3], ?_, ?_,
    twoOptSlice_perm 0 1 [2, 1, 3]⟩
  · have hbefore : tourCost vrpWitnessCost 0 [2, 1, 3] = 10 := by
      simp [tourCost_def, tourEdges_def, chainEdges, vrpWitnessCost]; norm_num
    have hafter : tourCost vrpWitnessCost 0 (twoOptSlice 0 1 [2, 1, 3]) = 4 := by
      have hslice : twoOptSlice 0 1 ([2, 1, 3] : List (Fin 4)) = [1, 2, 3] := by decide
      rw [hslice]
      simp [tourCost_def, tourEdges_def, chainEdges, vrpWitnessCost]; norm_num
    linarith
  · rw [twoOptSlice_nodup_iff]; decide

end Witnesses

end Optimization
