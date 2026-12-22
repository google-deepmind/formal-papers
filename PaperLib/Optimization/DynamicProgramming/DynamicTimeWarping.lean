module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Dynamic Time Warping and Bellman Optimality

This module develops the discrete mathematical theory of Dynamic Time Warping (DTW)
alignment paths, Bellman dynamic-programming recurrences, optimal traceback paths,
and multi-sequence DTW barycenter objectives over ordered additive monoids, proved
under standard Lean axioms.

## Main definitions

* `PaperLib.DynamicTimeWarping.IsWarpingStep`: single-step continuity and monotonicity
  relation `(i', j') ∈ {(i + 1, j + 1), (i + 1, j), (i, j + 1)}` on grid coordinates.
* `PaperLib.DynamicTimeWarping.IsWarpingPathTo`: inductive generation of valid DTW
  warping paths from `(0, 0)` to `(m, n)`.
* `PaperLib.DynamicTimeWarping.IsWarpingPath`: boundary-and-chain characterization of
  valid DTW warping paths from `(0, 0)` to `(m, n)`.
* `PaperLib.DynamicTimeWarping.warpingPathCost`: cumulative local dissimilarity along a
  warping path.
* `PaperLib.DynamicTimeWarping.dtwPrefix`: Bellman dynamic-programming prefix table for
  DTW alignment cost.
* `PaperLib.DynamicTimeWarping.optWarpingPath`: optimal DTW warping path recovered from
  the Bellman table.
* `PaperLib.DynamicTimeWarping.dtwFin`: DTW distance between nonempty finite sequences
  `Fin (m + 1) → α` and `Fin (n + 1) → β`, with finite-index path predicate
  `IsFinWarpingPath` and cost `finWarpingPathCost`.
* `PaperLib.DynamicTimeWarping.dtwList`: recursive suffix dynamic-programming
  formulation of DTW on `List α` valued in `WithTop R`.
* `PaperLib.DynamicTimeWarping.dtwBarycenterCost`: multi-sequence DTW barycenter
  objective summing pairwise DTW costs to a candidate centroid sequence.

## Main results

* `PaperLib.DynamicTimeWarping.isWarpingPathTo_iff`: equivalence between inductive
  warping-path construction and the boundary/continuity/monotonicity chain specification.
* `PaperLib.DynamicTimeWarping.length_bounds_of_isWarpingPath`: every valid warping path
  from `(0, 0)` to `(m, n)` has length between `max m n + 1` and `m + n + 1`.
* `PaperLib.DynamicTimeWarping.isLeast_dtwPrefix`: `dtwPrefix c x y m n` is the least
  cost over all valid DTW warping paths from `(0, 0)` to `(m, n)`.
* `PaperLib.DynamicTimeWarping.isLeast_dtwFin`: `dtwFin c x y` is the least cost over
  all valid `Fin (m + 1) × Fin (n + 1)` DTW warping paths.
* `PaperLib.DynamicTimeWarping.dtwList_reverse_ofFn_eq`: exact agreement between the
  recursive list table `dtwList` and `dtwFin`.

## References

* R. Bellman, *Dynamic Programming*, Princeton University Press, 1957,
  ISBN 978-0-691-07951-6.
* H. Sakoe and S. Chiba, "Dynamic programming algorithm optimization for spoken word
  recognition", *IEEE Transactions on Acoustics, Speech, and Signal Processing* 26(1)
  (1978), 43–49, `doi:10.1109/TASSP.1978.1163055`.
* F. Petitjean, A. Ketterlin, and P. Gançarski, "A global averaging method for dynamic
  time warping, with applications to clustering", *Pattern Recognition* 44(3) (2011),
  678–693, `doi:10.1016/j.patcog.2010.09.013`.
-/

public section

namespace PaperLib.DynamicTimeWarping

section WarpingPaths

/-- Single-step monotonicity and continuity condition for Dynamic Time Warping on
`ℕ × ℕ`: a transition from `(i, j)` advances either diagonally to `(i + 1, j + 1)`,
vertically to `(i + 1, j)`, or horizontally to `(i, j + 1)`. -/
def IsWarpingStep (uv u'v' : ℕ × ℕ) : Prop :=
  u'v' = (uv.1 + 1, uv.2 + 1) ∨ u'v' = (uv.1 + 1, uv.2) ∨ u'v' = (uv.1, uv.2 + 1)

/-- Inductive construction of valid DTW warping paths starting at `(0, 0)` and ending
at `(m, n)` via diagonal, vertical, and horizontal unit steps. -/
inductive IsWarpingPathTo : ℕ → ℕ → List (ℕ × ℕ) → Prop
  /-- The trivial one-point warping path at the origin `(0, 0)`. -/
  | start : IsWarpingPathTo 0 0 [(0, 0)]
  /-- Extend a warping path to `(i, j)` diagonally to `(i + 1, j + 1)`. -/
  | diag {i j : ℕ} {p : List (ℕ × ℕ)} :
      IsWarpingPathTo i j p → IsWarpingPathTo (i + 1) (j + 1) (p ++ [(i + 1, j + 1)])
  /-- Extend a warping path to `(i, j)` vertically to `(i + 1, j)`. -/
  | vert {i j : ℕ} {p : List (ℕ × ℕ)} :
      IsWarpingPathTo i j p → IsWarpingPathTo (i + 1) j (p ++ [(i + 1, j)])
  /-- Extend a warping path to `(i, j)` horizontally to `(i, j + 1)`. -/
  | horiz {i j : ℕ} {p : List (ℕ × ℕ)} :
      IsWarpingPathTo i j p → IsWarpingPathTo i (j + 1) (p ++ [(i, j + 1)])

/-- Declarative specification of a valid DTW warping path from `(0, 0)` to `(m, n)`:
boundary anchoring at `(0, 0)` and `(m, n)` together with 1-step monotone continuity
along consecutive pairs. -/
def IsWarpingPath (m n : ℕ) (p : List (ℕ × ℕ)) : Prop :=
  p.head? = some (0, 0) ∧ p.getLast? = some (m, n) ∧ p.IsChain IsWarpingStep

private lemma ne_nil_of_isWarpingPathTo {m n : ℕ} {p : List (ℕ × ℕ)}
    (h : IsWarpingPathTo m n p) : p ≠ [] := by
  cases h <;> simp

private lemma head?_of_isWarpingPathTo {m n : ℕ} {p : List (ℕ × ℕ)}
    (h : IsWarpingPathTo m n p) : p.head? = some (0, 0) := by
  induction h with
  | start => rfl
  | diag hp ih | vert hp ih | horiz hp ih =>
    rw [List.head?_append_of_ne_nil _ (ne_nil_of_isWarpingPathTo hp)]
    exact ih

private lemma getLast?_of_isWarpingPathTo {m n : ℕ} {p : List (ℕ × ℕ)}
    (h : IsWarpingPathTo m n p) : p.getLast? = some (m, n) := by
  cases h <;> simp

private lemma isChain_snoc_step {p : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hp : p.IsChain IsWarpingStep) (hlast : p.getLast? = some a)
    (hab : IsWarpingStep a b) : (p ++ [b]).IsChain IsWarpingStep := by
  rw [List.isChain_append]
  refine ⟨hp, List.isChain_singleton b, ?_⟩
  intro x hx y hy
  rw [hlast] at hx
  injection hx with hx'
  injection hy with hy'
  subst hx' hy'
  exact hab

private lemma isChain_of_isWarpingPathTo {m n : ℕ} {p : List (ℕ × ℕ)}
    (h : IsWarpingPathTo m n p) : p.IsChain IsWarpingStep := by
  induction h with
  | start => exact List.isChain_singleton (0, 0)
  | diag hp ih =>
    exact isChain_snoc_step ih (getLast?_of_isWarpingPathTo hp) (Or.inl rfl)
  | vert hp ih =>
    exact isChain_snoc_step ih (getLast?_of_isWarpingPathTo hp) (Or.inr (Or.inl rfl))
  | horiz hp ih =>
    exact isChain_snoc_step ih (getLast?_of_isWarpingPathTo hp) (Or.inr (Or.inr rfl))

/-- Equivalence between inductive warping-path generation `IsWarpingPathTo` and the
declarative DTW boundary, monotonicity, and step-continuity predicate `IsWarpingPath`. -/
theorem isWarpingPathTo_iff (m n : ℕ) (p : List (ℕ × ℕ)) :
    IsWarpingPathTo m n p ↔ IsWarpingPath m n p := by
  constructor
  · intro h
    exact ⟨head?_of_isWarpingPathTo h, getLast?_of_isWarpingPathTo h,
      isChain_of_isWarpingPathTo h⟩
  · revert m n
    induction p using List.reverseRecOn with
    | nil =>
      rintro m n ⟨hhead, _, _⟩
      simp at hhead
    | append_singleton p' last ih =>
      rintro m n ⟨hhead, hlast, hchain⟩
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []),
        List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      rcases p' with _ | ⟨hd, tl⟩
      · simp only [List.nil_append, List.head?_singleton, Option.some.injEq,
          Prod.mk.injEq] at hhead
        rcases hhead with ⟨rfl, rfl⟩
        exact IsWarpingPathTo.start
      · have hne : hd :: tl ≠ [] := List.cons_ne_nil hd tl
        rw [List.head?_append_of_ne_nil _ hne] at hhead
        rw [List.isChain_append] at hchain
        rcases hchain with ⟨hchain', _, hlink⟩
        let prev := (hd :: tl).getLast hne
        have hprev_opt : (hd :: tl).getLast? = some prev := List.getLast?_eq_some_getLast hne
        have hstep : IsWarpingStep prev (m, n) :=
          hlink prev hprev_opt (m, n) (by simp)
        have hp' : IsWarpingPathTo prev.1 prev.2 (hd :: tl) :=
          ih prev.1 prev.2 ⟨hhead, by simpa using hprev_opt, hchain'⟩
        rcases prev with ⟨i, j⟩
        rcases hstep with h1 | h2 | h3
        · injection h1 with hi hj
          subst hi hj
          exact IsWarpingPathTo.diag hp'
        · injection h2 with hi hj
          subst hi hj
          exact IsWarpingPathTo.vert hp'
        · injection h3 with hi hj
          subst hi hj
          exact IsWarpingPathTo.horiz hp'

/-- Every grid coordinate visited by a valid DTW warping path to `(m, n)` lies within
the rectangle `[0, m] × [0, n]`. -/
theorem mem_bounds_of_isWarpingPath {m n : ℕ} {p : List (ℕ × ℕ)}
    (hp : IsWarpingPath m n p) {uv : ℕ × ℕ} (huv : uv ∈ p) :
    uv.1 ≤ m ∧ uv.2 ≤ n := by
  have hto : IsWarpingPathTo m n p := (isWarpingPathTo_iff m n p).mpr hp
  clear hp
  induction hto with
  | start =>
    simp only [List.mem_singleton] at huv
    subst huv
    exact ⟨le_rfl, le_rfl⟩
  | diag _ ih =>
    simp only [List.mem_append, List.mem_singleton] at huv
    rcases huv with hmem | rfl
    · exact ⟨(ih hmem).1.trans (Nat.le_succ _), (ih hmem).2.trans (Nat.le_succ _)⟩
    · exact ⟨le_rfl, le_rfl⟩
  | vert _ ih =>
    simp only [List.mem_append, List.mem_singleton] at huv
    rcases huv with hmem | rfl
    · exact ⟨(ih hmem).1.trans (Nat.le_succ _), (ih hmem).2⟩
    · exact ⟨le_rfl, le_rfl⟩
  | horiz _ ih =>
    simp only [List.mem_append, List.mem_singleton] at huv
    rcases huv with hmem | rfl
    · exact ⟨(ih hmem).1, (ih hmem).2.trans (Nat.le_succ _)⟩
    · exact ⟨le_rfl, le_rfl⟩

/-- Every valid DTW warping path from `(0, 0)` to `(m, n)` has length bounded below by
`max m n + 1` and above by `m + n + 1`. -/
theorem length_bounds_of_isWarpingPath {m n : ℕ} {p : List (ℕ × ℕ)}
    (hp : IsWarpingPath m n p) :
    max m n + 1 ≤ p.length ∧ p.length ≤ m + n + 1 := by
  have hto : IsWarpingPathTo m n p := (isWarpingPathTo_iff m n p).mpr hp
  clear hp
  induction hto with
  | start => simp
  | diag _ ih =>
    simp only [List.length_append, List.length_singleton]
    omega
  | vert _ ih =>
    simp only [List.length_append, List.length_singleton]
    omega
  | horiz _ ih =>
    simp only [List.length_append, List.length_singleton]
    omega

/-- Swapping coordinates reverses the role of the two sequences in a DTW warping path. -/
theorem isWarpingPath_map_swap {m n : ℕ} {p : List (ℕ × ℕ)}
    (hp : IsWarpingPath m n p) : IsWarpingPath n m (p.map Prod.swap) := by
  have hto : IsWarpingPathTo m n p := (isWarpingPathTo_iff m n p).mpr hp
  clear hp
  rw [← isWarpingPathTo_iff]
  induction hto with
  | start => exact IsWarpingPathTo.start
  | diag _ ih =>
    simpa only [List.map_append, List.map_singleton, Prod.swap_prod_mk] using
      IsWarpingPathTo.diag ih
  | vert _ ih =>
    simpa only [List.map_append, List.map_singleton, Prod.swap_prod_mk] using
      IsWarpingPathTo.horiz ih
  | horiz _ ih =>
    simpa only [List.map_append, List.map_singleton, Prod.swap_prod_mk] using
      IsWarpingPathTo.vert ih

end WarpingPaths

section BellmanDP

variable {α β R : Type*}

/-- Cumulative local cost of a warping path `p` aligning indexed sequences `x` and `y`
under local dissimilarity `c`. -/
def warpingPathCost [AddCommMonoid R] (c : α → β → R) (x : ℕ → α) (y : ℕ → β)
    (p : List (ℕ × ℕ)) : R :=
  (p.map fun uv ↦ c (x uv.1) (y uv.2)).sum

@[simp]
theorem warpingPathCost_nil [AddCommMonoid R] (c : α → β → R) (x : ℕ → α) (y : ℕ → β) :
    warpingPathCost c x y [] = 0 := by
  simp only [warpingPathCost, List.map_nil, List.sum_nil]

@[simp]
theorem warpingPathCost_singleton [AddCommMonoid R] (c : α → β → R) (x : ℕ → α) (y : ℕ → β)
    (uv : ℕ × ℕ) :
    warpingPathCost c x y [uv] = c (x uv.1) (y uv.2) := by
  simp only [warpingPathCost, List.map_singleton, List.sum_singleton]

theorem warpingPathCost_append [AddCommMonoid R] (c : α → β → R) (x : ℕ → α) (y : ℕ → β)
    (p q : List (ℕ × ℕ)) :
    warpingPathCost c x y (p ++ q) = warpingPathCost c x y p + warpingPathCost c x y q := by
  simp only [warpingPathCost, List.map_append, List.sum_append]

/-- Bellman dynamic-programming prefix table for Dynamic Time Warping:
`dtwPrefix c x y i j` computes the optimal alignment cost of prefixes `x[0..i]` and
`y[0..j]` under local cost `c`. -/
def dtwPrefix [AddCommMonoid R] [LinearOrder R] (c : α → β → R) (x : ℕ → α) (y : ℕ → β) :
    ℕ → ℕ → R
  | 0, 0 => c (x 0) (y 0)
  | i + 1, 0 => dtwPrefix c x y i 0 + c (x (i + 1)) (y 0)
  | 0, j + 1 => dtwPrefix c x y 0 j + c (x 0) (y (j + 1))
  | i + 1, j + 1 =>
      min (dtwPrefix c x y i j) (min (dtwPrefix c x y i (j + 1)) (dtwPrefix c x y (i + 1) j)) +
        c (x (i + 1)) (y (j + 1))

@[simp]
theorem dtwPrefix_zero_zero [AddCommMonoid R] [LinearOrder R] (c : α → β → R)
    (x : ℕ → α) (y : ℕ → β) :
    dtwPrefix c x y 0 0 = c (x 0) (y 0) := by
  rw [dtwPrefix]

@[simp]
theorem dtwPrefix_succ_zero [AddCommMonoid R] [LinearOrder R] (c : α → β → R)
    (x : ℕ → α) (y : ℕ → β) (i : ℕ) :
    dtwPrefix c x y (i + 1) 0 = dtwPrefix c x y i 0 + c (x (i + 1)) (y 0) := by
  rw [dtwPrefix]

@[simp]
theorem dtwPrefix_zero_succ [AddCommMonoid R] [LinearOrder R] (c : α → β → R)
    (x : ℕ → α) (y : ℕ → β) (j : ℕ) :
    dtwPrefix c x y 0 (j + 1) = dtwPrefix c x y 0 j + c (x 0) (y (j + 1)) := by
  rw [dtwPrefix]

theorem dtwPrefix_succ_succ [AddCommMonoid R] [LinearOrder R] (c : α → β → R)
    (x : ℕ → α) (y : ℕ → β) (i j : ℕ) :
    dtwPrefix c x y (i + 1) (j + 1) =
      min (dtwPrefix c x y i j) (min (dtwPrefix c x y i (j + 1)) (dtwPrefix c x y (i + 1) j)) +
        c (x (i + 1)) (y (j + 1)) := by
  rw [dtwPrefix]

/-- Optimal DTW warping path from `(0, 0)` to `(i, j)` extracted by Bellman traceback
with tie-breaking preference diagonal, then vertical, then horizontal. -/
def optWarpingPath [AddCommMonoid R] [LinearOrder R] (c : α → β → R)
    (x : ℕ → α) (y : ℕ → β) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, 0 => [(0, 0)]
  | i + 1, 0 => optWarpingPath c x y i 0 ++ [(i + 1, 0)]
  | 0, j + 1 => optWarpingPath c x y 0 j ++ [(0, j + 1)]
  | i + 1, j + 1 =>
      let d := dtwPrefix c x y i j
      let u := dtwPrefix c x y i (j + 1)
      let l := dtwPrefix c x y (i + 1) j
      if d ≤ min u l then optWarpingPath c x y i j ++ [(i + 1, j + 1)]
      else if u ≤ l then optWarpingPath c x y i (j + 1) ++ [(i + 1, j + 1)]
      else optWarpingPath c x y (i + 1) j ++ [(i + 1, j + 1)]

private lemma optWarpingPath_spec [AddCommMonoid R] [LinearOrder R]
    (c : α → β → R) (x : ℕ → α) (y : ℕ → β) :
    ∀ i j : ℕ, IsWarpingPathTo i j (optWarpingPath c x y i j) ∧
      warpingPathCost c x y (optWarpingPath c x y i j) = dtwPrefix c x y i j
  | 0, 0 => by
    rw [optWarpingPath]
    exact ⟨IsWarpingPathTo.start, by simp⟩
  | i + 1, 0 => by
    obtain ⟨hp, hc⟩ := optWarpingPath_spec c x y i 0
    rw [optWarpingPath]
    refine ⟨IsWarpingPathTo.vert hp, ?_⟩
    rw [warpingPathCost_append, warpingPathCost_singleton, hc, dtwPrefix_succ_zero]
  | 0, j + 1 => by
    obtain ⟨hp, hc⟩ := optWarpingPath_spec c x y 0 j
    rw [optWarpingPath]
    refine ⟨IsWarpingPathTo.horiz hp, ?_⟩
    rw [warpingPathCost_append, warpingPathCost_singleton, hc, dtwPrefix_zero_succ]
  | i + 1, j + 1 => by
    obtain ⟨hpd, hcd⟩ := optWarpingPath_spec c x y i j
    obtain ⟨hpu, hcu⟩ := optWarpingPath_spec c x y i (j + 1)
    obtain ⟨hpl, hcl⟩ := optWarpingPath_spec c x y (i + 1) j
    rw [optWarpingPath, dtwPrefix_succ_succ]
    dsimp only
    split_ifs with h1 h2
    · refine ⟨IsWarpingPathTo.diag hpd, ?_⟩
      rw [warpingPathCost_append, warpingPathCost_singleton, hcd, min_eq_left h1]
    · refine ⟨IsWarpingPathTo.vert hpu, ?_⟩
      have hmin : min (dtwPrefix c x y i j)
          (min (dtwPrefix c x y i (j + 1)) (dtwPrefix c x y (i + 1) j)) =
          dtwPrefix c x y i (j + 1) := by
        rw [min_eq_right (le_of_not_ge h1), min_eq_left h2]
      rw [warpingPathCost_append, warpingPathCost_singleton, hcu, hmin]
    · refine ⟨IsWarpingPathTo.horiz hpl, ?_⟩
      have hmin : min (dtwPrefix c x y i j)
          (min (dtwPrefix c x y i (j + 1)) (dtwPrefix c x y (i + 1) j)) =
          dtwPrefix c x y (i + 1) j := by
        rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
      rw [warpingPathCost_append, warpingPathCost_singleton, hcl, hmin]

/-- The Bellman traceback path `optWarpingPath c x y m n` is a valid DTW warping path
from `(0, 0)` to `(m, n)`. -/
theorem isWarpingPath_optWarpingPath [AddCommMonoid R] [LinearOrder R]
    (c : α → β → R) (x : ℕ → α) (y : ℕ → β) (m n : ℕ) :
    IsWarpingPath m n (optWarpingPath c x y m n) :=
  (isWarpingPathTo_iff m n _).mp (optWarpingPath_spec c x y m n).1

/-- The Bellman traceback path `optWarpingPath c x y m n` achieves exact cost
`dtwPrefix c x y m n`. -/
theorem warpingPathCost_optWarpingPath [AddCommMonoid R] [LinearOrder R]
    (c : α → β → R) (x : ℕ → α) (y : ℕ → β) (m n : ℕ) :
    warpingPathCost c x y (optWarpingPath c x y m n) = dtwPrefix c x y m n :=
  (optWarpingPath_spec c x y m n).2

section OrderedMonoid

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma dtwPrefix_le_diag (c : α → β → R) (x : ℕ → α) (y : ℕ → β) (i j : ℕ) :
    dtwPrefix c x y (i + 1) (j + 1) ≤ dtwPrefix c x y i j + c (x (i + 1)) (y (j + 1)) := by
  rw [dtwPrefix_succ_succ]
  exact add_le_add_left (min_le_left _ _) _

private lemma dtwPrefix_le_vert (c : α → β → R) (x : ℕ → α) (y : ℕ → β) (i : ℕ) :
    ∀ j : ℕ, dtwPrefix c x y (i + 1) j ≤ dtwPrefix c x y i j + c (x (i + 1)) (y j)
  | 0 => by rw [dtwPrefix_succ_zero]
  | j + 1 => by
    rw [dtwPrefix_succ_succ]
    exact add_le_add_left ((min_le_right _ _).trans (min_le_left _ _)) _

private lemma dtwPrefix_le_horiz (c : α → β → R) (x : ℕ → α) (y : ℕ → β) (j : ℕ) :
    ∀ i : ℕ, dtwPrefix c x y i (j + 1) ≤ dtwPrefix c x y i j + c (x i) (y (j + 1))
  | 0 => by rw [dtwPrefix_zero_succ]
  | i + 1 => by
    rw [dtwPrefix_succ_succ]
    exact add_le_add_left ((min_le_right _ _).trans (min_le_right _ _)) _

/-- Every valid DTW warping path from `(0, 0)` to `(m, n)` has cumulative cost at least
`dtwPrefix c x y m n`. -/
theorem dtwPrefix_le_warpingPathCost (c : α → β → R) (x : ℕ → α) (y : ℕ → β)
    {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) :
    dtwPrefix c x y m n ≤ warpingPathCost c x y p := by
  have hto : IsWarpingPathTo m n p := (isWarpingPathTo_iff m n p).mpr hp
  clear hp
  induction hto with
  | start => simp
  | @diag i j p' _ ih =>
    rw [warpingPathCost_append, warpingPathCost_singleton]
    exact (dtwPrefix_le_diag c x y i j).trans (add_le_add_left ih _)
  | @vert i j p' _ ih =>
    rw [warpingPathCost_append, warpingPathCost_singleton]
    exact (dtwPrefix_le_vert c x y i j).trans (add_le_add_left ih _)
  | @horiz i j p' _ ih =>
    rw [warpingPathCost_append, warpingPathCost_singleton]
    exact (dtwPrefix_le_horiz c x y j i).trans (add_le_add_left ih _)

/-- **Bellman optimality of Dynamic Time Warping**: `dtwPrefix c x y m n` is the least
cost among all valid DTW warping paths from `(0, 0)` to `(m, n)`. -/
theorem isLeast_dtwPrefix (c : α → β → R) (x : ℕ → α) (y : ℕ → β) (m n : ℕ) :
    IsLeast {r : R | ∃ p, IsWarpingPath m n p ∧ warpingPathCost c x y p = r}
      (dtwPrefix c x y m n) := by
  refine ⟨⟨optWarpingPath c x y m n, isWarpingPath_optWarpingPath c x y m n,
    warpingPathCost_optWarpingPath c x y m n⟩, ?_⟩
  rintro r ⟨p, hp, rfl⟩
  exact dtwPrefix_le_warpingPathCost c x y hp

omit [IsOrderedAddMonoid R] in
/-- Prefix-invariance of `dtwPrefix`: `dtwPrefix c x y m n` depends only on `x 0, ..., x m`
and `y 0, ..., y n`. -/
theorem dtwPrefix_congr (c : α → β → R) {x x' : ℕ → α} {y y' : ℕ → β} {m n : ℕ}
    (hx : ∀ i ≤ m, x i = x' i) (hy : ∀ j ≤ n, y j = y' j) :
    dtwPrefix c x y m n = dtwPrefix c x' y' m n := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simp [hx 0 le_rfl, hy 0 le_rfl]
    | succ j ihj =>
      rw [dtwPrefix_zero_succ, dtwPrefix_zero_succ,
        ihj (fun k hk ↦ hy k (hk.trans (Nat.le_succ j))),
        hx 0 le_rfl, hy (j + 1) le_rfl]
  | succ i ihi =>
    induction n with
    | zero =>
      rw [dtwPrefix_succ_zero, dtwPrefix_succ_zero,
        ihi (fun k hk ↦ hx k (hk.trans (Nat.le_succ i))) hy,
        hx (i + 1) le_rfl, hy 0 le_rfl]
    | succ j ihj =>
      rw [dtwPrefix_succ_succ, dtwPrefix_succ_succ,
        ihi (fun k hk ↦ hx k (hk.trans (Nat.le_succ i)))
          (fun k hk ↦ hy k (hk.trans (Nat.le_succ j))),
        ihi (fun k hk ↦ hx k (hk.trans (Nat.le_succ i))) hy,
        ihj (fun k hk ↦ hy k (hk.trans (Nat.le_succ j))),
        hx (i + 1) le_rfl, hy (j + 1) le_rfl]

omit [IsOrderedAddMonoid R] in
/-- Symmetry of DTW prefix cost under swapped arguments and transposed local cost. -/
theorem dtwPrefix_swap (c : α → β → R) (x : ℕ → α) (y : ℕ → β) :
    ∀ m n : ℕ, dtwPrefix (fun b a ↦ c a b) y x n m = dtwPrefix c x y m n
  | 0, 0 => by simp
  | i + 1, 0 => by
    rw [dtwPrefix_zero_succ, dtwPrefix_succ_zero, dtwPrefix_swap c x y i 0]
  | 0, j + 1 => by
    rw [dtwPrefix_succ_zero, dtwPrefix_zero_succ, dtwPrefix_swap c x y 0 j]
  | i + 1, j + 1 => by
    rw [dtwPrefix_succ_succ, dtwPrefix_succ_succ, dtwPrefix_swap c x y i j,
      dtwPrefix_swap c x y i (j + 1), dtwPrefix_swap c x y (i + 1) j,
      min_comm (dtwPrefix c x y (i + 1) j) (dtwPrefix c x y i (j + 1))]

/-- Nonnegativity of `dtwPrefix` whenever all local dissimilarities are nonnegative. -/
theorem dtwPrefix_nonneg {c : α → β → R} (hc : ∀ a b, 0 ≤ c a b)
    (x : ℕ → α) (y : ℕ → β) (m n : ℕ) : 0 ≤ dtwPrefix c x y m n := by
  have hcost : 0 ≤ warpingPathCost c x y (optWarpingPath c x y m n) :=
    List.sum_nonneg (by
      intro r hr
      rcases List.mem_map.mp hr with ⟨uv, _, rfl⟩
      exact hc _ _)
  rwa [warpingPathCost_optWarpingPath] at hcost

/-- Diagonal-alignment upper bound: for equal prefix index `m`, `dtwPrefix c x y m m`
is bounded above by the sample-by-sample sum `∑ k ∈ Finset.range (m + 1), c (x k) (y k)`. -/
theorem dtwPrefix_le_sum_diag (c : α → β → R) (x : ℕ → α) (y : ℕ → β) :
    ∀ m : ℕ, dtwPrefix c x y m m ≤ ∑ k ∈ Finset.range (m + 1), c (x k) (y k)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    exact (dtwPrefix_le_diag c x y m m).trans (add_le_add_left (dtwPrefix_le_sum_diag c x y m) _)

/-- Self-alignment has zero DTW cost whenever local dissimilarity is nonnegative and
vanishes on identical elements. -/
theorem dtwPrefix_self_eq_zero {c : α → α → R} (hnn : ∀ a b, 0 ≤ c a b)
    (hdiag : ∀ a, c a a = 0) (x : ℕ → α) (m : ℕ) :
    dtwPrefix c x x m m = 0 := by
  refine le_antisymm ?_ (dtwPrefix_nonneg hnn x x m m)
  refine (dtwPrefix_le_sum_diag c x x m).trans ?_
  simp only [hdiag, Finset.sum_const_zero, le_rfl]

end OrderedMonoid

end BellmanDP

section FiniteSequences

variable {α β R : Type*}

/-- Canonical clamp-extension of a nonempty finite sequence `Fin (m + 1) → α` to `ℕ → α`. -/
def finSeqExtend {m : ℕ} (x : Fin (m + 1) → α) (i : ℕ) : α :=
  if h : i < m + 1 then x ⟨i, h⟩ else x (Fin.last m)

@[simp]
theorem finSeqExtend_coe {m : ℕ} (x : Fin (m + 1) → α) (i : Fin (m + 1)) :
    finSeqExtend x i.val = x i := by
  simp only [finSeqExtend, i.isLt, ↓reduceDIte]

/-- Dynamic Time Warping distance between nonempty finite sequences `x : Fin (m + 1) → α`
and `y : Fin (n + 1) → β` under local dissimilarity `c`. -/
def dtwFin [AddCommMonoid R] [LinearOrder R] (c : α → β → R) {m n : ℕ}
    (x : Fin (m + 1) → α) (y : Fin (n + 1) → β) : R :=
  dtwPrefix c (finSeqExtend x) (finSeqExtend y) m n

/-- Single-step monotonicity and 1-step continuity on `Fin (m + 1) × Fin (n + 1)`. -/
def IsFinWarpingStep {m n : ℕ} (uv u'v' : Fin (m + 1) × Fin (n + 1)) : Prop :=
  IsWarpingStep (uv.1.val, uv.2.val) (u'v'.1.val, u'v'.2.val)

/-- Valid DTW warping path on `Fin (m + 1) × Fin (n + 1)`: anchored at `(0, 0)` and
`(Fin.last m, Fin.last n)` with 1-step monotone transitions. -/
def IsFinWarpingPath {m n : ℕ} (p : List (Fin (m + 1) × Fin (n + 1))) : Prop :=
  p.head? = some (0, 0) ∧ p.getLast? = some (Fin.last m, Fin.last n) ∧
    p.IsChain IsFinWarpingStep

/-- Cumulative alignment cost of a `Fin (m + 1) × Fin (n + 1)` warping path. -/
def finWarpingPathCost [AddCommMonoid R] (c : α → β → R) {m n : ℕ}
    (x : Fin (m + 1) → α) (y : Fin (n + 1) → β)
    (p : List (Fin (m + 1) × Fin (n + 1))) : R :=
  (p.map fun uv ↦ c (x uv.1) (y uv.2)).sum

private lemma isWarpingPath_map_val {m n : ℕ} {p : List (Fin (m + 1) × Fin (n + 1))}
    (hp : IsFinWarpingPath p) :
    IsWarpingPath m n (p.map fun uv ↦ (uv.1.val, uv.2.val)) := by
  rcases hp with ⟨hhead, hlast, hchain⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.head?_map, hhead]
    rfl
  · rw [List.getLast?_map, hlast]
    rfl
  · rw [List.isChain_map]
    exact hchain

private def liftWarpingPath {m n : ℕ} :
    ∀ (p : List (ℕ × ℕ)), (∀ uv ∈ p, uv.1 ≤ m ∧ uv.2 ≤ n) →
      List (Fin (m + 1) × Fin (n + 1))
  | [], _ => []
  | uv :: tl, h =>
      have huv : uv.1 ≤ m ∧ uv.2 ≤ n := h uv (List.mem_cons_self ..)
      (⟨uv.1, Nat.lt_succ_of_le huv.1⟩, ⟨uv.2, Nat.lt_succ_of_le huv.2⟩) ::
        liftWarpingPath tl (fun w hw ↦ h w (List.mem_cons_of_mem uv hw))

private lemma map_val_liftWarpingPath {m n : ℕ} (p : List (ℕ × ℕ))
    (h : ∀ uv ∈ p, uv.1 ≤ m ∧ uv.2 ≤ n) :
    (liftWarpingPath p h).map (fun uv ↦ (uv.1.val, uv.2.val)) = p := by
  induction p with
  | nil => rfl
  | cons uv tl ih =>
    simp only [liftWarpingPath, List.map_cons, ih]

private lemma isFinWarpingPath_liftWarpingPath {m n : ℕ} {p : List (ℕ × ℕ)}
    (hp : IsWarpingPath m n p) :
    IsFinWarpingPath (liftWarpingPath p (fun _ huv ↦ mem_bounds_of_isWarpingPath hp huv)) := by
  set q := liftWarpingPath p (fun _ huv ↦ mem_bounds_of_isWarpingPath hp huv)
  have hmap : q.map (fun uv ↦ (uv.1.val, uv.2.val)) = p :=
    map_val_liftWarpingPath p _
  rcases hp with ⟨hhead, hlast, hchain⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmap, List.head?_map] at hhead
    cases hq : q.head? with
    | none => simp [hq] at hhead
    | some uv =>
      simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hhead
      congr 1
      exact Prod.ext (Fin.ext hhead.1) (Fin.ext hhead.2)
  · rw [← hmap, List.getLast?_map] at hlast
    cases hq : q.getLast? with
    | none => simp [hq] at hlast
    | some uv =>
      simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlast
      congr 1
      exact Prod.ext (Fin.ext hlast.1) (Fin.ext hlast.2)
  · rw [← hmap, List.isChain_map] at hchain
    exact hchain

/-- **Bellman optimality on finite sequences**: `dtwFin c x y` is the least cost among
all valid DTW warping paths on `Fin (m + 1) × Fin (n + 1)`. -/
theorem isLeast_dtwFin [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (c : α → β → R) {m n : ℕ} (x : Fin (m + 1) → α) (y : Fin (n + 1) → β) :
    IsLeast {r : R | ∃ p, IsFinWarpingPath p ∧ finWarpingPathCost c x y p = r}
      (dtwFin c x y) := by
  let p₀ := optWarpingPath c (finSeqExtend x) (finSeqExtend y) m n
  have hp₀ : IsWarpingPath m n p₀ := isWarpingPath_optWarpingPath _ _ _ m n
  let q₀ := liftWarpingPath p₀ (fun _ huv ↦ mem_bounds_of_isWarpingPath hp₀ huv)
  have hmap₀ : q₀.map (fun uv ↦ (uv.1.val, uv.2.val)) = p₀ := map_val_liftWarpingPath p₀ _
  have hcost_eq : ∀ q : List (Fin (m + 1) × Fin (n + 1)),
      finWarpingPathCost c x y q =
        warpingPathCost c (finSeqExtend x) (finSeqExtend y)
          (q.map fun uv ↦ (uv.1.val, uv.2.val)) := by
    intro q
    simp only [finWarpingPathCost, warpingPathCost, List.map_map, Function.comp_def,
      finSeqExtend_coe]
  refine ⟨⟨q₀, isFinWarpingPath_liftWarpingPath hp₀, ?_⟩, ?_⟩
  · rw [hcost_eq q₀, hmap₀, dtwFin, warpingPathCost_optWarpingPath]
  · rintro r ⟨q, hq, rfl⟩
    rw [hcost_eq q, dtwFin]
    exact dtwPrefix_le_warpingPathCost _ _ _ (isWarpingPath_map_val hq)

/-- Symmetry of `dtwFin` when the local cost `c : α → α → R` is symmetric. -/
theorem dtwFin_comm [AddCommMonoid R] [LinearOrder R]
    {c : α → α → R} (hc : ∀ a b, c a b = c b a) {m n : ℕ}
    (x : Fin (m + 1) → α) (y : Fin (n + 1) → α) :
    dtwFin c x y = dtwFin c y x := by
  rw [dtwFin, dtwFin, ← dtwPrefix_swap c (finSeqExtend x) (finSeqExtend y) m n]
  have hfun : (fun b a ↦ c a b) = c := funext fun b ↦ funext fun a ↦ hc a b
  rw [hfun]

/-- Nonnegativity of `dtwFin` under a nonnegative local cost. -/
theorem dtwFin_nonneg [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {c : α → β → R} (hc : ∀ a b, 0 ≤ c a b) {m n : ℕ}
    (x : Fin (m + 1) → α) (y : Fin (n + 1) → β) :
    0 ≤ dtwFin c x y :=
  dtwPrefix_nonneg hc _ _ m n

/-- Diagonal upper bound for equal-length sequences: `dtwFin c x y` is at most the
sample-by-sample distance `∑ k : Fin (m + 1), c (x k) (y k)`. -/
theorem dtwFin_le_sum_diag [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (c : α → β → R) {m : ℕ} (x : Fin (m + 1) → α) (y : Fin (m + 1) → β) :
    dtwFin c x y ≤ ∑ k : Fin (m + 1), c (x k) (y k) := by
  refine (dtwPrefix_le_sum_diag c (finSeqExtend x) (finSeqExtend y) m).trans ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun k ↦ c (finSeqExtend x k) (finSeqExtend y k)) (m + 1)]
  simp only [finSeqExtend_coe, le_rfl]

/-- Zero self-distance of `dtwFin` under nonnegative reflexive-zero local costs. -/
theorem dtwFin_self_eq_zero [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {c : α → α → R} (hnn : ∀ a b, 0 ≤ c a b) (hdiag : ∀ a, c a a = 0)
    {m : ℕ} (x : Fin (m + 1) → α) :
    dtwFin c x x = 0 :=
  dtwPrefix_self_eq_zero hnn hdiag (finSeqExtend x) m

/-- Multi-sequence Dynamic Time Warping barycenter objective: total DTW distance from a
finite family of sequences `X` to a candidate average sequence `y`. -/
@[expose] def dtwBarycenterCost {ι : Type*} [Fintype ι] [AddCommMonoid R] [LinearOrder R]
    (c : α → α → R) {m n : ℕ} (X : ι → Fin (m + 1) → α) (y : Fin (n + 1) → α) : R :=
  ∑ k : ι, dtwFin c (X k) y

/-- Nonnegativity of `dtwBarycenterCost` under a nonnegative local cost. -/
theorem dtwBarycenterCost_nonneg {ι : Type*} [Fintype ι] [AddCommMonoid R]
    [LinearOrder R] [IsOrderedAddMonoid R] {c : α → α → R} (hc : ∀ a b, 0 ≤ c a b)
    {m n : ℕ} (X : ι → Fin (m + 1) → α) (y : Fin (n + 1) → α) :
    0 ≤ dtwBarycenterCost c X y :=
  Finset.sum_nonneg fun k _ ↦ dtwFin_nonneg hc (X k) y

end FiniteSequences

section GridDPBridge

variable {α R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Dynamic Time Warping distance on `List α` computed by suffix dynamic programming:
`0` on `([], [])`, `⊤` when exactly one list is empty, and finite optimal DTW cost when
both lists are nonempty. -/
def dtwList (c : α → α → R) : List α → List α → WithTop R
  | [], [] => 0
  | _ :: _, [] => ⊤
  | [], _ :: _ => ⊤
  | a :: x, b :: y =>
      (c a b : WithTop R) +
        min (dtwList c x y) (min (dtwList c x (b :: y)) (dtwList c (a :: x) y))

@[simp]
theorem dtwList_nil_nil (c : α → α → R) : dtwList c [] [] = 0 := by simp [dtwList]

@[simp]
theorem dtwList_cons_nil (c : α → α → R) (a : α) (x : List α) :
    dtwList c (a :: x) [] = ⊤ := by simp [dtwList]

@[simp]
theorem dtwList_nil_cons (c : α → α → R) (b : α) (y : List α) :
    dtwList c [] (b :: y) = ⊤ := by simp [dtwList]

theorem dtwList_cons_cons (c : α → α → R) (a b : α) (x y : List α) :
    dtwList c (a :: x) (b :: y) =
      (c a b : WithTop R) +
        min (dtwList c x y) (min (dtwList c x (b :: y)) (dtwList c (a :: x) y)) := by
  simp [dtwList]

private def revPrefixList (x : ℕ → α) : ℕ → List α
  | 0 => [x 0]
  | i + 1 => x (i + 1) :: revPrefixList x i

private lemma dtwList_revPrefix_eq [IsOrderedAddMonoid R] (c : α → α → R)
    (x y : ℕ → α) :
    ∀ i j : ℕ,
      dtwList c (revPrefixList x i) (revPrefixList y j) =
        ((dtwPrefix c x y i j : R) : WithTop R)
  | 0, 0 => by
    simp only [revPrefixList, dtwList_cons_cons, dtwList_nil_nil, dtwList_nil_cons,
      dtwList_cons_nil, min_top_right, add_zero, dtwPrefix_zero_zero]
  | i + 1, 0 => by
    have hprev := dtwList_revPrefix_eq c x y i 0
    have hne : revPrefixList x i ≠ [] := by cases i <;> simp [revPrefixList]
    have htop : dtwList c (revPrefixList x i) [] = ⊤ := by
      cases h : revPrefixList x i with
      | nil => exact absurd h hne
      | cons hd tl => simp only [dtwList_cons_nil]
    conv_lhs => rw [revPrefixList, revPrefixList, dtwList_cons_cons]
    have hprev' : dtwList c (revPrefixList x i) [y 0] =
        ((dtwPrefix c x y i 0 : R) : WithTop R) := by
      simpa only [revPrefixList] using hprev
    rw [htop, hprev', dtwList_cons_nil, min_top_right, min_top_left, dtwPrefix_succ_zero,
      WithTop.coe_add, add_comm]
  | 0, j + 1 => by
    have hprev := dtwList_revPrefix_eq c x y 0 j
    have hne : revPrefixList y j ≠ [] := by cases j <;> simp [revPrefixList]
    have htop : dtwList c [] (revPrefixList y j) = ⊤ := by
      cases h : revPrefixList y j with
      | nil => exact absurd h hne
      | cons hd tl => simp only [dtwList_nil_cons]
    conv_lhs => rw [revPrefixList, revPrefixList, dtwList_cons_cons]
    have hprev' : dtwList c [x 0] (revPrefixList y j) =
        ((dtwPrefix c x y 0 j : R) : WithTop R) := by
      simpa only [revPrefixList] using hprev
    rw [htop, dtwList_nil_cons, hprev', min_top_left, min_top_left, dtwPrefix_zero_succ,
      WithTop.coe_add, add_comm]
  | i + 1, j + 1 => by
    have hd := dtwList_revPrefix_eq c x y i j
    have hu := dtwList_revPrefix_eq c x y i (j + 1)
    have hl := dtwList_revPrefix_eq c x y (i + 1) j
    conv_lhs => rw [revPrefixList, revPrefixList, dtwList_cons_cons]
    have hu' : dtwList c (revPrefixList x i) (y (j + 1) :: revPrefixList y j) =
        ((dtwPrefix c x y i (j + 1) : R) : WithTop R) := by
      simpa only [revPrefixList] using hu
    have hl' : dtwList c (x (i + 1) :: revPrefixList x i) (revPrefixList y j) =
        ((dtwPrefix c x y (i + 1) j : R) : WithTop R) := by
      simpa only [revPrefixList] using hl
    rw [hd, hu', hl', ← WithTop.coe_min, ← WithTop.coe_min, dtwPrefix_succ_succ,
      WithTop.coe_add, add_comm]

private lemma reverse_ofFn_eq_revPrefixList {m : ℕ} (x : Fin (m + 1) → α) :
    (List.ofFn x).reverse = revPrefixList (finSeqExtend x) m := by
  induction m with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, revPrefixList]
    have hx0 : finSeqExtend x 0 = x 0 := finSeqExtend_coe x 0
    rw [hx0]
  | succ m ihm =>
    have hinit : List.ofFn x =
        List.ofFn (fun i : Fin (m + 1) ↦ x i.castSucc) ++ [x (Fin.last (m + 1))] := by
      ext k a
      simp only [List.getElem?_ofFn]
      by_cases hk : k < m + 1
      · have hk' : k < m + 2 := Nat.lt_succ_of_lt hk
        simp only [hk', ↓reduceDIte]
        rw [List.getElem?_append_left (by simp [hk]), List.getElem?_ofFn]
        simp only [hk, ↓reduceDIte]
        rfl
      · by_cases hk2 : k = m + 1
        · subst hk2
          have hk' : m + 1 < m + 2 := Nat.lt_succ_self (m + 1)
          simp only [hk', ↓reduceDIte]
          rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self]
          rfl
        · have hk' : ¬ k < m + 2 := by omega
          simp only [hk', ↓reduceDIte]
          rw [List.getElem?_eq_none]
          simp only [List.length_append, List.length_ofFn, List.length_singleton]
          omega
    rw [hinit, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ihm (fun i ↦ x i.castSucc), revPrefixList]
    congr 1
    · have hlast : finSeqExtend x (m + 1) = x (Fin.last (m + 1)) :=
        finSeqExtend_coe x (Fin.last (m + 1))
      exact hlast.symm
    · clear hinit ihm
      have hcongr : ∀ k ≤ m,
          revPrefixList (finSeqExtend (fun i : Fin (m + 1) ↦ x i.castSucc)) k =
            revPrefixList (finSeqExtend x) k := by
        intro k hk
        induction k with
        | zero =>
          simp only [revPrefixList, finSeqExtend, Nat.zero_lt_succ, ↓reduceDIte]
          rfl
        | succ k ihk =>
          simp only [revPrefixList, ihk (Nat.le_of_succ_le hk), finSeqExtend,
            Nat.lt_succ_of_le hk, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hk), ↓reduceDIte]
          rfl
      exact hcongr m le_rfl

/-- Exact bridge between the recursive list table `dtwList` and `dtwFin`:
evaluating `dtwList` on the reversed `List.ofFn` sequences yields `(dtwFin c x y : WithTop R)`. -/
theorem dtwList_reverse_ofFn_eq [IsOrderedAddMonoid R] (c : α → α → R) {m n : ℕ}
    (x : Fin (m + 1) → α) (y : Fin (n + 1) → α) :
    dtwList c (List.ofFn x).reverse (List.ofFn y).reverse =
      ((dtwFin c x y : R) : WithTop R) := by
  rw [reverse_ofFn_eq_revPrefixList x, reverse_ofFn_eq_revPrefixList y,
    dtwList_revPrefix_eq, dtwFin]

end GridDPBridge

-- Non-vacuity and sharpness sanity check on non-equal sequences of different lengths:
-- x = [0, 3, 3], y = [0, 3] under absolute difference has dtwFin = 0 (strictly less than
-- misaligned step cost 3).
example :
    let c : ℤ → ℤ → ℕ := fun a b ↦ (a - b).natAbs
    let x : Fin 3 → ℤ := fun i ↦ if i.val = 0 then 0 else 3
    let y : Fin 2 → ℤ := fun j ↦ if j.val = 0 then 0 else 3
    dtwFin c x y = 0 ∧ c (x 1) (y 0) = 3 := by
  dsimp only
  constructor
  · simp [dtwFin, dtwPrefix, finSeqExtend]
  · decide

end PaperLib.DynamicTimeWarping
