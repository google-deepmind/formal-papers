/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.RouteNeighborhoods
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nearest-Neighbor Traveling Salesperson Heuristic and Logarithmic Approximation Bound

Combinatorial formalization of cyclic tours, greedy nearest-neighbor tours, path-shortcut and
sub-cycle triangle inequalities, and Theorem 1 of Rosenkrantz, Stearns, and Lewis (1974),
establishing the logarithmic worst-case approximation ratio
`cyclicTourCost c τ ≤ ((1 / 2) * ⌈log₂ m⌉ + 1 / 2) * cyclicTourCost c σ` for any nearest-neighbor
tour `τ` and any Hamiltonian tour `σ` on `m ≥ 2` vertices under a symmetric metric cost function.

## Main declarations

- `Optimization.cyclicNext`, `Optimization.tourStepCost`, `Optimization.cyclicTourCost`,
  `Optimization.cyclicTourCost_nonneg`, `Optimization.cyclicTourCost_succ_eq_tourCost`.
- `Optimization.subcycle_cost_le_cyclicTourCost`, `Optimization.two_mul_cost_le_cyclicTourCost`,
  `Optimization.tourStepCost_le_half_cyclicTourCost`.
- `Optimization.IsNearestNeighborTour`, `Optimization.exists_isNearestNeighborTour`.
- `Optimization.nearestNeighbor_subset_double_bound`,
  `Optimization.nearestNeighbor_even_split_block_bound`,
  `Optimization.rosenkrantz_stearns_lewis_nearestNeighbor_bound`,
  `Optimization.ceil_logb_two_eq_clog_two`,
  `Optimization.rosenkrantz_stearns_lewis_nearestNeighbor_bound_ceil_logb`.
- `Optimization.nnWitnessPos`, `Optimization.nnWitnessCost`, `Optimization.nnWitnessOptTour`,
  `Optimization.exists_nearestNeighborTour_strictly_suboptimal_fin4`.

## References

* Nicholas Rios, Jie Xu, *Experimental Designs for Optimizing Last-Mile Delivery*,
  arXiv:2410.17392 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Cyclic tours, step costs, and bridge to depot-rooted `tourCost` -/

section CyclicTours

variable {V : Type*}

/-- Cyclic successor on `Fin m`, mapping `i` to `(i + 1) mod m`. -/
def cyclicNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩

theorem cyclicNext_def {m : ℕ} (i : Fin m) :
    cyclicNext i = ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ := rfl

@[simp, grind =]
theorem cyclicNext_coe_of_lt {m : ℕ} {i : Fin m} (h : i.val + 1 < m) :
    (cyclicNext i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h

@[simp, grind =]
theorem cyclicNext_coe_of_eq {m : ℕ} {i : Fin m} (h : i.val + 1 = m) :
    (cyclicNext i).val = 0 := by
  simp [cyclicNext, h]

/-- Cyclic predecessor on `Fin m`, mapping `i` to `(i + m - 1) mod m`. -/
private def cyclicPrev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (Fin.pos i)⟩

private lemma cyclicNext_cyclicPrev {m : ℕ} (i : Fin m) :
    cyclicNext (cyclicPrev i) = i := by
  have hm : 0 < m := Fin.pos i
  ext
  dsimp [cyclicNext, cyclicPrev]
  have h1 : i.val + m - 1 + 1 = i.val + m := by omega
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma cyclicPrev_cyclicNext {m : ℕ} (i : Fin m) :
    cyclicPrev (cyclicNext i) = i := by
  have hm : 0 < m := Fin.pos i
  ext
  dsimp [cyclicNext, cyclicPrev]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    have h2 : i.val + 1 + m - 1 = i.val + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self]
    have h2 : 0 + m - 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

private lemma cyclicNext_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cyclicNext i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [cyclicNext] at hval
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self] at hval
    omega

/-- Directed step cost `c (σ i) (σ (cyclicNext i))` at position `i` of a cyclic tour `σ`. -/
def tourStepCost {m : ℕ} (c : V → V → ℝ) (σ : Fin m → V) (i : Fin m) : ℝ :=
  c (σ i) (σ (cyclicNext i))

@[simp, grind =]
theorem tourStepCost_def {m : ℕ} (c : V → V → ℝ) (σ : Fin m → V) (i : Fin m) :
    tourStepCost c σ i = c (σ i) (σ (cyclicNext i)) := rfl

/-- Total directed traversal cost of a cyclic tour `σ : Fin m → V` under cost function `c`. -/
def cyclicTourCost {m : ℕ} (c : V → V → ℝ) (σ : Fin m → V) : ℝ :=
  ∑ i : Fin m, tourStepCost c σ i

theorem cyclicTourCost_def {m : ℕ} (c : V → V → ℝ) (σ : Fin m → V) :
    cyclicTourCost c σ = ∑ i : Fin m, tourStepCost c σ i := rfl

/-- If all edge costs are nonnegative, then `cyclicTourCost` is nonnegative. -/
theorem cyclicTourCost_nonneg {m : ℕ} {c : V → V → ℝ} (h_nonneg : ∀ u v, 0 ≤ c u v)
    (σ : Fin m → V) : 0 ≤ cyclicTourCost c σ :=
  Finset.sum_nonneg fun i _ ↦ h_nonneg (σ i) (σ (cyclicNext i))

private lemma chainEdges_ofFn_append_Cost (c : V → V → ℝ) (d₀ : V) :
    ∀ (m : ℕ) (f : Fin (m + 1) → V),
      ((chainEdges ((List.ofFn f) ++ [d₀])).map (fun e ↦ c e.1 e.2)).sum =
        (∑ i : Fin m, c (f i.castSucc) (f i.succ)) + c (f (Fin.last m)) d₀
  | 0, f => by
    simp [chainEdges]
  | m + 1, f => by
    rw [List.ofFn_succ, List.cons_append]
    have hhead : List.ofFn (fun i : Fin (m + 1) ↦ f i.succ) ++ [d₀] =
        f (Fin.succ 0) :: (List.ofFn (fun i : Fin m ↦ f i.succ.succ) ++ [d₀]) := by
      rw [List.ofFn_succ, List.cons_append]
    rw [hhead, chainEdges_cons_cons, ← hhead, List.map_cons, List.sum_cons]
    rw [chainEdges_ofFn_append_Cost c d₀ m (fun i : Fin (m + 1) ↦ f i.succ)]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_last, add_assoc]

/-- For `m ≥ 1`, the cyclic tour cost of `σ : Fin (m + 1) → V` coincides with the depot-rooted
`tourCost` from `σ 0` along the customer visit sequence `[σ 1, …, σ m]`. -/
theorem cyclicTourCost_succ_eq_tourCost {m : ℕ} (hm : 0 < m) (c : V → V → ℝ)
    (σ : Fin (m + 1) → V) :
    cyclicTourCost c σ = tourCost c (σ 0) (List.ofFn (fun i : Fin m ↦ σ i.succ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [tourCost_def, tourEdges_def, List.ofFn_succ]
  dsimp only
  have hlist :
      (σ 0 :: σ (Fin.succ 0) :: List.ofFn (fun i : Fin k ↦ σ i.succ.succ)) = List.ofFn σ := by
    simp [List.ofFn_succ]
  rw [hlist, chainEdges_ofFn_append_Cost c (σ 0) (k + 1) σ]
  rw [cyclicTourCost_def, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tourStepCost_def]
    have hlt : (i.castSucc).val + 1 < k + 2 := by
      have := i.isLt
      simp only [Fin.val_castSucc]
      omega
    have hnext : cyclicNext i.castSucc = i.succ := by
      ext
      rw [cyclicNext_coe_of_lt hlt, Fin.val_castSucc, Fin.val_succ]
    rw [hnext]
  · rw [tourStepCost_def]
    have heq : (Fin.last (k + 1)).val + 1 = k + 2 := by
      simp [Fin.last]
    have hnext : cyclicNext (Fin.last (k + 1)) = 0 := by
      ext
      rw [cyclicNext_coe_of_eq heq, Fin.val_zero]
    rw [hnext]

end CyclicTours

/-! ### Path-shortcut and sub-cycle triangle inequality along a cyclic tour -/

section SubcycleShortcut

variable {V : Type*}

private lemma cost_le_sum_Ico {c : V → V → ℝ} (h_self : ∀ v, c v v = 0)
    (h_tri : ∀ u v w, c u w ≤ c u v + c v w) (f : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    c (f a) (f b) ≤ ∑ t ∈ Finset.Ico a b, c (f t) (f (t + 1)) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp [h_self]
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h]
      have h1 := h_tri (f a) (f b) (f (b + 1))
      have h2 := ih h
      linarith
    · have heq : a = b + 1 := by omega
      subst heq
      simp [h_self]

private def modFin {m : ℕ} (hm : 0 < m) (t : ℕ) : Fin m :=
  ⟨t % m, Nat.mod_lt t hm⟩

private lemma modFin_succ {m : ℕ} (hm : 0 < m) (t : ℕ) :
    modFin hm (t + 1) = cyclicNext (modFin hm t) := by
  ext
  dsimp [modFin, cyclicNext]
  rw [Nat.add_mod (t % m) 1 m, Nat.mod_mod, ← Nat.add_mod]

private lemma modFin_add_self {m : ℕ} (hm : 0 < m) (t : ℕ) :
    modFin hm (t + m) = modFin hm t := by
  ext
  dsimp [modFin]
  rw [Nat.add_mod_right]

private lemma modFin_eq_of_lt {m : ℕ} (hm : 0 < m) (i : Fin m) :
    modFin hm i.val = i := by
  ext
  dsimp [modFin]
  exact Nat.mod_eq_of_lt i.isLt

private lemma sum_Ico_modFin_eq_cyclicTourCost {m : ℕ} (hm : 0 < m) (c : V → V → ℝ)
    (σ : Fin m → V) {a : ℕ} (ha : a ≤ m) :
    (∑ t ∈ Finset.Ico a (a + m), tourStepCost c σ (modFin hm t)) = cyclicTourCost c σ := by
  have hsplit :
      (∑ t ∈ Finset.Ico a (a + m), tourStepCost c σ (modFin hm t)) =
        (∑ t ∈ Finset.Ico a m, tourStepCost c σ (modFin hm t)) +
          (∑ t ∈ Finset.Ico m (a + m), tourStepCost c σ (modFin hm t)) :=
    (Finset.sum_Ico_consecutive (fun t ↦ tourStepCost c σ (modFin hm t)) ha (by omega)).symm
  have hshift :
      (∑ t ∈ Finset.Ico m (a + m), tourStepCost c σ (modFin hm t)) =
        ∑ t ∈ Finset.Ico 0 a, tourStepCost c σ (modFin hm t) := by
    have h1 := Finset.sum_Ico_add' (fun t ↦ tourStepCost c σ (modFin hm t)) 0 a m
    rw [zero_add] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [modFin_add_self]
  have hfull :
      (∑ t ∈ Finset.Ico 0 m, tourStepCost c σ (modFin hm t)) = cyclicTourCost c σ := by
    rw [Nat.Ico_zero_eq_range, cyclicTourCost_def, ← Fin.sum_univ_eq_sum_range
      (fun t ↦ tourStepCost c σ (modFin hm t))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [modFin_eq_of_lt hm i]
  rw [hsplit, hshift, add_comm,
    Finset.sum_Ico_consecutive (fun t ↦ tourStepCost c σ (modFin hm t)) (Nat.zero_le a) ha,
    hfull]

private def subcycleBoundary {m k : ℕ} (hk : 0 < k) (p : Fin k → Fin m) (r : ℕ) : ℕ :=
  if h : r < k then (p ⟨r, h⟩).val else (p ⟨0, hk⟩).val + m

private lemma subcycleBoundary_le_succ {m k : ℕ} (hk : 0 < k) {p : Fin k → Fin m}
    (hp : StrictMono p) {r : ℕ} (hr : r < k) :
    subcycleBoundary hk p r ≤ subcycleBoundary hk p (r + 1) := by
  simp only [subcycleBoundary, hr, ↓reduceDIte]
  split_ifs with hr1
  · exact le_of_lt (hp (Nat.lt_succ_self r))
  · have := (p ⟨r, hr⟩).isLt
    omega

private lemma subcycleBoundary_zero_le {m k : ℕ} (hk : 0 < k) {p : Fin k → Fin m}
    (hp : StrictMono p) {r : ℕ} (hr : r ≤ k) :
    subcycleBoundary hk p 0 ≤ subcycleBoundary hk p r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hr' : r < k := Nat.lt_of_succ_le hr
    exact (ih (le_of_lt hr')).trans (subcycleBoundary_le_succ hk hp hr')

private lemma sum_range_subcycleBoundary {m k : ℕ} (hk : 0 < k) {p : Fin k → Fin m}
    (hp : StrictMono p) (g : ℕ → ℝ) :
    ∀ r ≤ k,
      (∑ j ∈ Finset.range r, ∑ t ∈ Finset.Ico (subcycleBoundary hk p j)
        (subcycleBoundary hk p (j + 1)), g t) =
        ∑ t ∈ Finset.Ico (subcycleBoundary hk p 0) (subcycleBoundary hk p r), g t
  | 0, _ => by simp
  | r + 1, hr => by
    have hr' : r < k := Nat.lt_of_succ_le hr
    rw [Finset.sum_range_succ, sum_range_subcycleBoundary hk hp g r (le_of_lt hr')]
    exact Finset.sum_Ico_consecutive g (subcycleBoundary_zero_le hk hp (le_of_lt hr'))
      (subcycleBoundary_le_succ hk hp hr')

/-- **Sub-Cycle Triangle Inequality Along a Tour**: if `c` vanishes on the diagonal and satisfies
the triangle inequality, then for any nonempty strictly increasing sequence of tour positions
`p : Fin k → Fin m` (`0 < k`), the induced cyclic tour cost on the subsequence `σ ∘ p` is at most
`cyclicTourCost c σ`. -/
theorem subcycle_cost_le_cyclicTourCost {m k : ℕ} (hk : 0 < k) {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    (σ : Fin m → V) {p : Fin k → Fin m} (hp : StrictMono p) :
    (∑ j : Fin k, c (σ (p j)) (σ (p (cyclicNext j)))) ≤ cyclicTourCost c σ := by
  have hm : 0 < m := Fin.pos (p ⟨0, hk⟩)
  let f : ℕ → V := fun t ↦ σ (modFin hm t)
  have hstep : ∀ t : ℕ, c (f t) (f (t + 1)) = tourStepCost c σ (modFin hm t) := by
    intro t
    dsimp [f, tourStepCost]
    rw [modFin_succ]
  have hchord : ∀ j : Fin k,
      c (σ (p j)) (σ (p (cyclicNext j))) ≤
        ∑ t ∈ Finset.Ico (subcycleBoundary hk p j.val) (subcycleBoundary hk p (j.val + 1)),
          tourStepCost c σ (modFin hm t) := by
    intro j
    have hleft : f (subcycleBoundary hk p j.val) = σ (p j) := by
      simp [f, subcycleBoundary, j.isLt, modFin_eq_of_lt hm (p j)]
    have hright : f (subcycleBoundary hk p (j.val + 1)) = σ (p (cyclicNext j)) := by
      by_cases hj : j.val + 1 < k
      · have hnext : cyclicNext j = ⟨j.val + 1, hj⟩ := by
          ext; exact cyclicNext_coe_of_lt hj
        simp [f, subcycleBoundary, hj, hnext, modFin_eq_of_lt hm]
      · have heq : j.val + 1 = k := by omega
        have hnext : cyclicNext j = ⟨0, hk⟩ := by
          ext; exact cyclicNext_coe_of_eq heq
        simp [f, subcycleBoundary, hj, hnext, modFin_add_self hm, modFin_eq_of_lt hm]
    rw [← hleft, ← hright]
    refine (cost_le_sum_Ico h_self h_tri f (subcycleBoundary_le_succ hk hp j.isLt)).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun t _ ↦ hstep t)
  have hsum_le :
      (∑ j : Fin k, c (σ (p j)) (σ (p (cyclicNext j)))) ≤
        ∑ j : Fin k,
          ∑ t ∈ Finset.Ico (subcycleBoundary hk p j.val) (subcycleBoundary hk p (j.val + 1)),
            tourStepCost c σ (modFin hm t) :=
    Finset.sum_le_sum fun j _ ↦ hchord j
  refine hsum_le.trans ?_
  rw [Fin.sum_univ_eq_sum_range
    (fun r ↦ ∑ t ∈ Finset.Ico (subcycleBoundary hk p r) (subcycleBoundary hk p (r + 1)),
      tourStepCost c σ (modFin hm t))]
  rw [sum_range_subcycleBoundary hk hp (fun t ↦ tourStepCost c σ (modFin hm t)) k le_rfl]
  have h0 : subcycleBoundary hk p 0 = (p ⟨0, hk⟩).val := by
    simp [subcycleBoundary, hk]
  have hk_end : subcycleBoundary hk p k = (p ⟨0, hk⟩).val + m := by
    simp [subcycleBoundary]
  rw [h0, hk_end,
    sum_Ico_modFin_eq_cyclicTourCost hm c σ (le_of_lt (p ⟨0, hk⟩).isLt)]

/-- Under a symmetric metric cost function `c`, twice the distance between any two vertices visited
by a cyclic tour `σ` is at most `cyclicTourCost c σ`. -/
theorem two_mul_cost_le_cyclicTourCost {m : ℕ} {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_symm : ∀ u v, c u v = c v u)
    (h_tri : ∀ u v w, c u w ≤ c u v + c v w) (σ : Fin m → V) (i j : Fin m) :
    2 * c (σ i) (σ j) ≤ cyclicTourCost c σ := by
  have h_nonneg : ∀ u v, 0 ≤ c u v := by
    intro u v
    have h0 : 0 ≤ c u v + c v u := by
      rw [← h_self u]
      exact h_tri u v u
    rw [h_symm v u] at h0
    linarith
  rcases lt_trichotomy i j with hij | rfl | hji
  · let p : Fin 2 → Fin m := ![i, j]
    have hp : StrictMono p := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl (ne_of_lt hab)
      · exact hij
      · exact absurd hab (by decide)
      · exact absurd rfl (ne_of_lt hab)
    have hsub := subcycle_cost_le_cyclicTourCost (by decide : 0 < 2) h_self h_tri σ hp
    rw [Fin.sum_univ_two] at hsub
    have hnext0 : cyclicNext (0 : Fin 2) = 1 := rfl
    have hnext1 : cyclicNext (1 : Fin 2) = 0 := rfl
    rw [hnext0, hnext1] at hsub
    dsimp [p] at hsub
    rw [h_symm (σ j) (σ i)] at hsub
    linarith
  · rw [h_self, mul_zero]
    exact cyclicTourCost_nonneg h_nonneg σ
  · let p : Fin 2 → Fin m := ![j, i]
    have hp : StrictMono p := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl (ne_of_lt hab)
      · exact hji
      · exact absurd hab (by decide)
      · exact absurd rfl (ne_of_lt hab)
    have hsub := subcycle_cost_le_cyclicTourCost (by decide : 0 < 2) h_self h_tri σ hp
    rw [Fin.sum_univ_two] at hsub
    have hnext0 : cyclicNext (0 : Fin 2) = 1 := rfl
    have hnext1 : cyclicNext (1 : Fin 2) = 0 := rfl
    rw [hnext0, hnext1] at hsub
    dsimp [p] at hsub
    rw [h_symm (σ j) (σ i)] at hsub
    linarith

/-- Every single step of any tour `τ` has cost at most `(1 / 2) * cyclicTourCost c σ` for any
surjective tour `σ : Fin m → V` under a symmetric metric cost function `c`. -/
theorem tourStepCost_le_half_cyclicTourCost {m : ℕ} {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_symm : ∀ u v, c u v = c v u)
    (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    (τ : Fin m → V) {σ : Fin m → V} (hσ : Function.Surjective σ) (i : Fin m) :
    tourStepCost c τ i ≤ (1 / 2 : ℝ) * cyclicTourCost c σ := by
  obtain ⟨a, ha⟩ := hσ (τ i)
  obtain ⟨b, hb⟩ := hσ (τ (cyclicNext i))
  rw [tourStepCost_def, ← ha, ← hb]
  have h2 := two_mul_cost_le_cyclicTourCost h_self h_symm h_tri σ a b
  linarith

end SubcycleShortcut

/-! ### Greedy nearest-neighbor tours and constructive existence -/

section NearestNeighborTours

variable {V : Type*}

/-- A tour `τ : Fin m → V` is a **nearest-neighbor tour** under cost matrix `c` if `τ` is bijective
and at every non-final step `i` (`i + 1 < m`), the next visited vertex `τ (cyclicNext i)` minimizes
`c (τ i) (τ j)` over all remaining unvisited positions `j > i`. -/
def IsNearestNeighborTour {m : ℕ} (c : V → V → ℝ) (τ : Fin m → V) : Prop :=
  Function.Bijective τ ∧
    ∀ i j : Fin m, i.val + 1 < m → i < j → tourStepCost c τ i ≤ c (τ i) (τ j)

theorem isNearestNeighborTour_def {m : ℕ} (c : V → V → ℝ) (τ : Fin m → V) :
    IsNearestNeighborTour c τ ↔
      Function.Bijective τ ∧
        ∀ i j : Fin m, i.val + 1 < m → i < j → tourStepCost c τ i ≤ c (τ i) (τ j) :=
  Iff.rfl

private lemma exists_partial_nearestNeighborTour {m : ℕ} (hm : 0 < m)
    (c : Fin m → Fin m → ℝ) (v₀ : Fin m) :
    ∀ n < m, ∃ τ : Fin m → Fin m,
      τ ⟨0, hm⟩ = v₀ ∧
      Function.Bijective τ ∧
      ∀ i j : Fin m, i.val < n → i < j → tourStepCost c τ i ≤ c (τ i) (τ j)
  | 0, _ => by
    refine ⟨Equiv.swap ⟨0, hm⟩ v₀, Equiv.swap_apply_left ⟨0, hm⟩ v₀,
      (Equiv.swap ⟨0, hm⟩ v₀).bijective, ?_⟩
    intro i _ hi
    exact absurd hi (Nat.not_lt_zero i.val)
  | n + 1, hn => by
    obtain ⟨τ, hτ0, hτbij, hτrec⟩ :=
      exists_partial_nearestNeighborTour hm c v₀ n (Nat.lt_of_succ_lt hn)
    let in_fin : Fin m := ⟨n, Nat.lt_of_succ_lt hn⟩
    let in1_fin : Fin m := ⟨n + 1, hn⟩
    let U : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ n < j.val)
    have hU : U.Nonempty := ⟨in1_fin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self n⟩⟩
    obtain ⟨jstar, hjstarU, hjstar_min⟩ :=
      Finset.exists_min_image U (fun j ↦ c (τ in_fin) (τ j)) hU
    have hjstar_gt : n < jstar.val := (Finset.mem_filter.mp hjstarU).2
    let sw : Equiv.Perm (Fin m) := Equiv.swap in1_fin jstar
    have hsw_fix : ∀ k : Fin m, k.val ≤ n → sw k = k := by
      intro k hk
      have hk1 : k ≠ in1_fin := by
        intro h; have := congrArg Fin.val h; dsimp [in1_fin] at this; omega
      have hk2 : k ≠ jstar := by
        intro h; have := congrArg Fin.val h; omega
      exact Equiv.swap_apply_of_ne_of_ne hk1 hk2
    have hsw_gt : ∀ k : Fin m, n < k.val → n < (sw k).val := by
      intro k hk
      by_cases h1 : k = in1_fin
      · subst h1; dsimp [sw]; rw [Equiv.swap_apply_left]; exact hjstar_gt
      · by_cases h2 : k = jstar
        · subst h2; dsimp [sw]; rw [Equiv.swap_apply_right]; exact Nat.lt_succ_self n
        · dsimp [sw]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hk
    refine ⟨τ ∘ sw, ?_, hτbij.comp sw.bijective, ?_⟩
    · simp [Function.comp_apply, hsw_fix ⟨0, hm⟩ (Nat.zero_le n), hτ0]
    · intro i j hi hij
      have hi_lt_m : i.val + 1 < m := by omega
      have hnext : cyclicNext i = ⟨i.val + 1, hi_lt_m⟩ := by
        ext; exact cyclicNext_coe_of_lt hi_lt_m
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hilt | hieq
      · have hsw_i : sw i = i := hsw_fix i (le_of_lt hilt)
        have hsw_next : sw (cyclicNext i) = cyclicNext i := by
          rw [hnext]; exact hsw_fix ⟨i.val + 1, hi_lt_m⟩ hilt
        have hij' : i < sw j := by
          by_cases hj_le : j.val ≤ n
          · rw [hsw_fix j hj_le]; exact hij
          · exact Fin.lt_def.mpr (lt_trans hilt (hsw_gt j (Nat.lt_of_not_le hj_le)))
        have hstep := hτrec i (sw j) hilt hij'
        simpa [tourStepCost_def, Function.comp_apply, hsw_i, hsw_next] using hstep
      · have hi_eq : i = in_fin := by ext; exact hieq
        have hnext_eq : cyclicNext i = in1_fin := by
          rw [hnext]; ext; dsimp [in1_fin]; omega
        have hsw_i : sw i = in_fin := by
          rw [hi_eq]; exact hsw_fix in_fin le_rfl
        have hsw_next : sw (cyclicNext i) = jstar := by
          rw [hnext_eq]; exact Equiv.swap_apply_left in1_fin jstar
        have hj_gt : n < j.val := by
          have : i.val < j.val := hij
          omega
        have hsw_j_mem : sw j ∈ U :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw_gt j hj_gt⟩
        have hmin := hjstar_min (sw j) hsw_j_mem
        simpa [tourStepCost_def, Function.comp_apply, hsw_i, hsw_next] using hmin

/-- For every `m ≥ 1`, any cost matrix `c : Fin m → Fin m → ℝ`, and any starting vertex
`v₀ : Fin m`, there exists a greedy nearest-neighbor tour `τ : Fin m → Fin m` starting at `v₀`. -/
theorem exists_isNearestNeighborTour {m : ℕ} (hm : 0 < m) (c : Fin m → Fin m → ℝ) (v₀ : Fin m) :
    ∃ τ : Fin m → Fin m, τ ⟨0, hm⟩ = v₀ ∧ IsNearestNeighborTour c τ := by
  obtain ⟨τ, hτ0, hτbij, hτrec⟩ :=
    exists_partial_nearestNeighborTour hm c v₀ (m - 1) (Nat.sub_lt hm Nat.one_pos)
  refine ⟨τ, hτ0, hτbij, ?_⟩
  intro i j hi hij
  exact hτrec i j (by omega) hij

end NearestNeighborTours

/-! ### Rosenkrantz–Stearns–Lewis subset double-counting and logarithmic bound -/

section RosenkrantzStearnsLewis

variable {V : Type*}

/-- **Subset Double-Counting Lemma (Rosenkrantz, Stearns, and Lewis 1974)**: for any subset of
tour positions `S : Finset (Fin m)` of cardinality `k = S.card ≥ 2`, ordering the vertices `τ '' S`
according to their appearance along a reference tour `σ` and bounding each chord by the greedy step
at the earlier position `min (w j) (w (cyclicNext j))` yields a map `a : Fin k → Fin m` into `S`
whose fibers have size at most `2` and whose step-cost sum is at most `cyclicTourCost c σ`. -/
theorem nearestNeighbor_subset_double_bound {m : ℕ} {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_symm : ∀ u v, c u v = c v u)
    (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ σ : Fin m → V} (hτ : IsNearestNeighborTour c τ) (hσ : Function.Bijective σ)
    (S : Finset (Fin m)) (hS : 2 ≤ S.card) :
    ∃ a : Fin S.card → Fin m,
      (∀ j : Fin S.card, a j ∈ S) ∧
      (∀ s ∈ S, (Finset.univ.filter (fun j : Fin S.card ↦ a j = s)).card ≤ 2) ∧
      (∑ j : Fin S.card, tourStepCost c τ (a j)) ≤ cyclicTourCost c σ := by
  classical
  let eτ : Fin m ≃ V := Equiv.ofBijective τ hτ.1
  let eσ : Fin m ≃ V := Equiv.ofBijective σ hσ
  let e : Fin m ≃ Fin m := eτ.trans eσ.symm
  have hσe : ∀ x : Fin m, σ (e x) = τ x := fun x ↦ Equiv.apply_symm_apply eσ (τ x)
  let T : Finset (Fin m) := S.map e.toEmbedding
  have hTcard : T.card = S.card := Finset.card_map e.toEmbedding
  let p : Fin S.card ↪o Fin m := T.orderEmbOfFin hTcard
  let w : Fin S.card → Fin m := fun j ↦ e.symm (p j)
  have hw_inj : Function.Injective w := e.symm.injective.comp p.injective
  have hw_mem : ∀ j : Fin S.card, w j ∈ S := by
    intro j
    have hpj : p j ∈ T := Finset.orderEmbOfFin_mem T hTcard j
    rcases Finset.mem_map.mp hpj with ⟨s, hsS, hes⟩
    have : w j = s := by
      dsimp [w]
      rw [← hes]
      exact e.symm_apply_apply s
    rwa [this]
  have hτw : ∀ j : Fin S.card, τ (w j) = σ (p j) := by
    intro j
    dsimp [w]
    rw [← hσe (e.symm (p j)), e.apply_symm_apply]
  let a : Fin S.card → Fin m := fun j ↦ min (w j) (w (cyclicNext j))
  refine ⟨a, ?_, ?_, ?_⟩
  · intro j
    dsimp [a]
    rcases min_choice (w j) (w (cyclicNext j)) with hmin | hmin <;>
      rw [hmin] <;> exact hw_mem _
  · intro s hs
    have hes : e s ∈ T := Finset.mem_map.mpr ⟨s, hs, rfl⟩
    have hrange : Set.range p = (T : Set (Fin m)) := Finset.range_orderEmbOfFin T hTcard
    have hes_range : e s ∈ Set.range p := by rwa [hrange]
    rcases hes_range with ⟨j₀, hj₀⟩
    have hwj₀ : w j₀ = s := by
      dsimp [w]
      rw [hj₀, e.symm_apply_apply]
    have hsub :
        Finset.univ.filter (fun j : Fin S.card ↦ a j = s) ⊆ {j₀, cyclicPrev j₀} := by
      intro j hj
      have haj : a j = s := (Finset.mem_filter.mp hj).2
      dsimp [a] at haj
      rcases min_choice (w j) (w (cyclicNext j)) with hmin | hmin
      · rw [hmin, ← hwj₀] at haj
        have hjeq : j = j₀ := hw_inj haj
        exact Finset.mem_insert.mpr (Or.inl hjeq)
      · rw [hmin, ← hwj₀] at haj
        have hnext_eq : cyclicNext j = j₀ := hw_inj haj
        have hjeq : j = cyclicPrev j₀ := by
          rw [← hnext_eq, cyclicPrev_cyclicNext]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hjeq))
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · have hstep_le : ∀ j : Fin S.card,
        tourStepCost c τ (a j) ≤ c (σ (p j)) (σ (p (cyclicNext j))) := by
      intro j
      have hne : w j ≠ w (cyclicNext j) :=
        hw_inj.ne (cyclicNext_ne_self hS j).symm
      rw [← hτw j, ← hτw (cyclicNext j)]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmin : a j = w j := min_eq_left (le_of_lt hlt)
        have hlt_m : (w j).val + 1 < m := by
          have : (w j).val < (w (cyclicNext j)).val := hlt
          have := (w (cyclicNext j)).isLt
          omega
        rw [hmin]
        exact hτ.2 (w j) (w (cyclicNext j)) hlt_m hlt
      · have hmin : a j = w (cyclicNext j) := min_eq_right (le_of_lt hgt)
        have hlt_m : (w (cyclicNext j)).val + 1 < m := by
          have : (w (cyclicNext j)).val < (w j).val := hgt
          have := (w j).isLt
          omega
        rw [hmin, h_symm (τ (w j)) (τ (w (cyclicNext j)))]
        exact hτ.2 (w (cyclicNext j)) (w j) hlt_m hgt
    exact (Finset.sum_le_sum fun j _ ↦ hstep_le j).trans
      (subcycle_cost_le_cyclicTourCost (by omega : 0 < S.card) h_self h_tri σ p.strictMono)

/-- **Even-Split Block Inequality**: for any disjoint subsets `S₁, S₂ : Finset (Fin m)` of equal
cardinality `S₁.card = S₂.card` with `1 ≤ S₂.card` and a separation threshold `M : ℝ` such that
`M ≤ tourStepCost c τ s` on `S₁` and `tourStepCost c τ s ≤ M` on `S₂`, twice the step-cost sum over
`S₂` is at most `cyclicTourCost c σ`. -/
theorem nearestNeighbor_even_split_block_bound {m : ℕ} {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_symm : ∀ u v, c u v = c v u)
    (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ σ : Fin m → V} (hτ : IsNearestNeighborTour c τ) (hσ : Function.Bijective σ)
    {S₁ S₂ : Finset (Fin m)} (hdisj : Disjoint S₁ S₂)
    (hcard : S₁.card = S₂.card) (hpos : 1 ≤ S₂.card)
    (M : ℝ) (hS₁ : ∀ s ∈ S₁, M ≤ tourStepCost c τ s)
    (hS₂ : ∀ s ∈ S₂, tourStepCost c τ s ≤ M) :
    2 * (∑ s ∈ S₂, tourStepCost c τ s) ≤ cyclicTourCost c σ := by
  classical
  let S := S₁ ∪ S₂
  have hScard : S.card = 2 * S₂.card := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, hcard, two_mul]
  have hS_ge : 2 ≤ S.card := by omega
  obtain ⟨a, ha_mem, ha_mult, ha_sum⟩ :=
    nearestNeighbor_subset_double_bound h_self h_symm h_tri hτ hσ S hS_ge
  let f : Fin m → ℝ := tourStepCost c τ
  let mult : Fin m → ℕ := fun s ↦ (Finset.univ.filter (fun j : Fin S.card ↦ a j = s)).card
  have hfiber_sum :
      (∑ s ∈ S, (mult s : ℝ) * f s) = ∑ j : Fin S.card, f (a j) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
      (g := a) (f := fun j ↦ f (a j)) (fun j _ ↦ ha_mem j)
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst :
        (∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ a j = s), f (a j)) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin S.card ↦ a j = s), f s :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hmult_total : (∑ s ∈ S, (mult s : ℝ)) = 2 * (S₂.card : ℝ) := by
    have hnat : (∑ s ∈ S, mult s) = S.card := by
      have h2 := Finset.card_eq_sum_card_fiberwise
        (f := a) (s := Finset.univ) (t := S) (fun j _ ↦ ha_mem j)
      simpa [mult] using h2.symm
    have hcast : (∑ s ∈ S, (mult s : ℝ)) = ((∑ s ∈ S, mult s : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hnat, hScard]
    push_cast; ring
  have hmult_split :
      (∑ s ∈ S₁, (mult s : ℝ)) + (∑ s ∈ S₂, (mult s : ℝ)) = 2 * (S₂.card : ℝ) := by
    rw [← Finset.sum_union hdisj]
    exact hmult_total
  have hbound₁ : (∑ s ∈ S₁, (mult s : ℝ) * M) ≤ ∑ s ∈ S₁, (mult s : ℝ) * f s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (hS₁ s hs) (Nat.cast_nonneg _)
  have hbound₂ :
      (∑ s ∈ S₂, (2 * f s - (2 - (mult s : ℝ)) * M)) ≤ ∑ s ∈ S₂, (mult s : ℝ) * f s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hm_le : (mult s : ℝ) ≤ 2 := by
      exact_mod_cast ha_mult s (Finset.mem_union_right S₁ hs)
    have hsub_nonneg : 0 ≤ 2 - (mult s : ℝ) := by linarith
    have hmul : (2 - (mult s : ℝ)) * f s ≤ (2 - (mult s : ℝ)) * M :=
      mul_le_mul_of_nonneg_left (hS₂ s hs) hsub_nonneg
    linarith
  have hsum_S₁ : (∑ s ∈ S₁, (mult s : ℝ) * M) = (∑ s ∈ S₁, (mult s : ℝ)) * M := by
    rw [← Finset.sum_mul]
  have hsum_S₂ :
      (∑ s ∈ S₂, (2 * f s - (2 - (mult s : ℝ)) * M)) =
        2 * (∑ s ∈ S₂, f s) + (∑ s ∈ S₂, (mult s : ℝ)) * M - 2 * (S₂.card : ℝ) * M := by
    have hsub :
        (∑ s ∈ S₂, (2 - (mult s : ℝ)) * M) =
          2 * (S₂.card : ℝ) * M - (∑ s ∈ S₂, (mult s : ℝ)) * M := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsub]
    ring
  have hmult_M :
      (∑ s ∈ S₁, (mult s : ℝ)) * M + (∑ s ∈ S₂, (mult s : ℝ)) * M =
        2 * (S₂.card : ℝ) * M := by
    rw [← add_mul, hmult_split]
  rw [hsum_S₁] at hbound₁
  rw [hsum_S₂] at hbound₂
  have htotal_le : 2 * (∑ s ∈ S₂, f s) ≤ ∑ s ∈ S, (mult s : ℝ) * f s := by
    rw [Finset.sum_union hdisj]
    linarith
  exact htotal_le.trans (hfiber_sum.le.trans ha_sum)

private lemma card_filter_lt_fin {m : ℕ} {t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.val < t)).card = t := by
  let emb : Fin t ↪ Fin m :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt ht⟩, fun a b h ↦ by
      have := congrArg Fin.val h
      exact Fin.ext this⟩
  have heq : Finset.univ.filter (fun i : Fin m ↦ i.val < t) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_filter_Ico_fin {m : ℕ} {r t : ℕ} (hrt : r + t ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ r ≤ i.val ∧ i.val < r + t)).card = t := by
  let emb : Fin t ↪ Fin m :=
    ⟨fun i ↦ ⟨r + i.val, by omega⟩, fun a b h ↦ by
      have := congrArg Fin.val h
      ext; dsimp at this; omega⟩
  have heq :
      Finset.univ.filter (fun i : Fin m ↦ r ≤ i.val ∧ i.val < r + t) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨i.val - r, by omega⟩, ?_⟩
      ext
      exact Nat.add_sub_of_le h1
    · rintro ⟨j, rfl⟩
      exact ⟨Nat.le_add_right r j.val, Nat.add_lt_add_left j.isLt r⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma sum_dyadic_blocks_eq_filter_lt_pow {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) :
    ∀ L : ℕ,
      g ⟨0, hm⟩ +
          (∑ s ∈ Finset.range L,
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 2 ^ s ≤ i.val ∧ i.val < 2 ^ (s + 1)), g i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < 2 ^ L), g i
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero]
    have h0 : Finset.univ.filter (fun i : Fin m ↦ i.val < 1) = {⟨0, hm⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [h0, Finset.sum_singleton]
  | L + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, sum_dyadic_blocks_eq_filter_lt_pow hm g L]
    have hdisj :
        Disjoint (Finset.univ.filter (fun i : Fin m ↦ i.val < 2 ^ L))
          (Finset.univ.filter (fun i : Fin m ↦ 2 ^ L ≤ i.val ∧ i.val < 2 ^ (L + 1))) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    have hunion :
        Finset.univ.filter (fun i : Fin m ↦ i.val < 2 ^ L) ∪
            Finset.univ.filter (fun i : Fin m ↦ 2 ^ L ≤ i.val ∧ i.val < 2 ^ (L + 1)) =
          Finset.univ.filter (fun i : Fin m ↦ i.val < 2 ^ (L + 1)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpow : 2 ^ L ≤ 2 ^ (L + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ L)
      omega
    rw [← Finset.sum_union hdisj, hunion]

/-- **Rosenkrantz–Stearns–Lewis Nearest-Neighbor TSP Approximation Theorem (1974, Theorem 1)**:
on `m ≥ 2` vertices with a nonnegative symmetric metric cost function `c`, every greedy
nearest-neighbor tour `τ : Fin m → V` and every Hamiltonian tour `σ : Fin m → V` satisfy
`cyclicTourCost c τ ≤ ((1 / 2) * Nat.clog 2 m + 1 / 2) * cyclicTourCost c σ`. -/
theorem rosenkrantz_stearns_lewis_nearestNeighbor_bound {m : ℕ} (hm : 2 ≤ m)
    {c : V → V → ℝ} (h_self : ∀ v, c v v = 0) (h_nonneg : ∀ u v, 0 ≤ c u v)
    (h_symm : ∀ u v, c u v = c v u) (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ σ : Fin m → V} (hτ : IsNearestNeighborTour c τ) (hσ : Function.Bijective σ) :
    cyclicTourCost c τ ≤
      ((1 / 2 : ℝ) * (Nat.clog 2 m : ℝ) + (1 / 2 : ℝ)) * cyclicTourCost c σ := by
  classical
  have hm_pos : 0 < m := by omega
  let f : Fin m → ℝ := tourStepCost c τ
  let π : Equiv.Perm (Fin m) := Tuple.sort (fun i ↦ -f i)
  have hπ_anti : ∀ {i j : Fin m}, i ≤ j → f (π j) ≤ f (π i) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k ↦ -f k) hij)
  have h0_bound : f (π ⟨0, hm_pos⟩) ≤ (1 / 2 : ℝ) * cyclicTourCost c σ :=
    tourStepCost_le_half_cyclicTourCost h_self h_symm h_tri τ hσ.2 (π ⟨0, hm_pos⟩)
  have hblock_bound : ∀ s : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 2 ^ s ≤ i.val ∧ i.val < 2 ^ (s + 1)), f (π i)) ≤
        (1 / 2 : ℝ) * cyclicTourCost c σ := by
    intro s
    let r : ℕ := 2 ^ s
    let t : ℕ := min (2 ^ (s + 1)) m - 2 ^ s
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · have hempty :
          Finset.univ.filter (fun i : Fin m ↦ 2 ^ s ≤ i.val ∧ i.val < 2 ^ (s + 1)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hi := i.isLt
        have hmin : min (2 ^ (s + 1)) m ≤ 2 ^ s := Nat.sub_eq_zero_iff_le.mp ht0
        omega
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (cyclicTourCost_nonneg h_nonneg σ)
    · have hr_le_min : r ≤ min (2 ^ (s + 1)) m := by omega
      have hrt_eq : r + t = min (2 ^ (s + 1)) m := Nat.add_sub_of_le hr_le_min
      have hrt_le_m : r + t ≤ m := by
        rw [hrt_eq]; exact Nat.min_le_right _ _
      have ht_le_r : t ≤ r := by
        have h1 : r + t ≤ 2 ^ (s + 1) := by
          rw [hrt_eq]; exact Nat.min_le_left _ _
        have h2 : 2 ^ (s + 1) = r + r := by
          dsimp [r]; rw [pow_succ, mul_two]
        omega
      let I₁ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.val < t)
      let I₂ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ r ≤ i.val ∧ i.val < r + t)
      have hI₂_eq :
          Finset.univ.filter (fun i : Fin m ↦ 2 ^ s ≤ i.val ∧ i.val < 2 ^ (s + 1)) = I₂ := by
        ext i
        simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, hrt_eq, lt_min_iff]
        have hi := i.isLt
        dsimp [r]
        tauto
      have hI_disj : Disjoint I₁ I₂ := by
        rw [Finset.disjoint_filter]
        intro i _ hi1 hi2
        omega
      have hI₁_card : I₁.card = t := card_filter_lt_fin (by omega)
      have hI₂_card : I₂.card = t := card_filter_Ico_fin hrt_le_m
      let S₁ : Finset (Fin m) := I₁.map π.toEmbedding
      let S₂ : Finset (Fin m) := I₂.map π.toEmbedding
      have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_map π.toEmbedding |>.mpr hI_disj
      have hS_card : S₁.card = S₂.card := by
        rw [Finset.card_map, Finset.card_map, hI₁_card, hI₂_card]
      have hS₂_pos : 1 ≤ S₂.card := by
        rw [Finset.card_map, hI₂_card]; exact ht_pos
      have hr_lt_m : r < m := by omega
      let r_fin : Fin m := ⟨r, hr_lt_m⟩
      let M : ℝ := f (π r_fin)
      have hM_S₁ : ∀ x ∈ S₁, M ≤ f x := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hiI₁, rfl⟩
        have hi_lt : i.val < t := (Finset.mem_filter.mp hiI₁).2
        have hi_le_r : i ≤ r_fin := Fin.le_def.mpr (le_trans (le_of_lt hi_lt) ht_le_r)
        exact hπ_anti hi_le_r
      have hM_S₂ : ∀ x ∈ S₂, f x ≤ M := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hiI₂, rfl⟩
        have hr_le_i : r_fin ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hiI₂).2.1
        exact hπ_anti hr_le_i
      have h2 := nearestNeighbor_even_split_block_bound h_self h_symm h_tri hτ hσ
        hS_disj hS_card hS₂_pos M hM_S₁ hM_S₂
      rw [Finset.sum_map] at h2
      rw [hI₂_eq]
      change 2 * (∑ i ∈ I₂, f (π i)) ≤ cyclicTourCost c σ at h2
      linarith
  let L : ℕ := Nat.clog 2 m
  have hsum_all :
      f (π ⟨0, hm_pos⟩) +
          (∑ s ∈ Finset.range L,
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 2 ^ s ≤ i.val ∧ i.val < 2 ^ (s + 1)),
              f (π i)) =
        cyclicTourCost c τ := by
    rw [sum_dyadic_blocks_eq_filter_lt_pow hm_pos (fun i ↦ f (π i)) L]
    have hpow : m ≤ 2 ^ L := Nat.le_pow_clog (by decide) m
    have huniv : Finset.univ.filter (fun i : Fin m ↦ i.val < 2 ^ L) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le i.isLt hpow
    rw [huniv]
    exact Equiv.sum_comp π f
  have hrange_bound :
      (∑ s ∈ Finset.range L,
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 2 ^ s ≤ i.val ∧ i.val < 2 ^ (s + 1)),
            f (π i)) ≤
        (L : ℝ) * ((1 / 2 : ℝ) * cyclicTourCost c σ) := by
    refine (Finset.sum_le_sum fun s _ ↦ hblock_bound s).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- For every `m ≥ 1`, the integer ceiling `⌈Real.logb 2 m⌉` equals `Nat.clog 2 m`. -/
theorem ceil_logb_two_eq_clog_two {m : ℕ} (hm : 1 ≤ m) :
    ⌈Real.logb 2 (m : ℝ)⌉ = (Nat.clog 2 m : ℤ) := by
  let k := Nat.clog 2 m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  apply le_antisymm
  · rw [Int.ceil_le, Int.cast_natCast]
    have hle : (m : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hm_pos, Real.rpow_natCast]
    exact hle
  · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hm1 : m = 1 := by
        have hle : m ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) m
        rw [hk0, pow_zero] at hle
        omega
      change (k : ℤ) ≤ ⌈Real.logb 2 (m : ℝ)⌉
      rw [hk0, hm1]
      simp
    · have hgt : 2 ^ (k - 1) < m :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hk_pos Nat.one_pos)
      have hgt_real : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) < (m : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hgt
      have hlt_log : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) :=
        (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hm_pos).mpr hgt_real
      have hlt_ceil : ((k - 1 : ℕ) : ℤ) < ⌈Real.logb 2 (m : ℝ)⌉ :=
        Int.lt_ceil.mpr (by exact_mod_cast hlt_log)
      change (k : ℤ) ≤ ⌈Real.logb 2 (m : ℝ)⌉
      omega

/-- **Rosenkrantz–Stearns–Lewis Nearest-Neighbor TSP Approximation Theorem (`Real.logb 2` Form)**:
on `m ≥ 2` vertices with a nonnegative symmetric metric cost function `c`, every greedy
nearest-neighbor tour `τ : Fin m → V` and every Hamiltonian tour `σ : Fin m → V` satisfy
`cyclicTourCost c τ ≤ ((1 / 2) * ⌈Real.logb 2 m⌉ + 1 / 2) * cyclicTourCost c σ`. -/
theorem rosenkrantz_stearns_lewis_nearestNeighbor_bound_ceil_logb {m : ℕ} (hm : 2 ≤ m)
    {c : V → V → ℝ} (h_self : ∀ v, c v v = 0) (h_nonneg : ∀ u v, 0 ≤ c u v)
    (h_symm : ∀ u v, c u v = c v u) (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ σ : Fin m → V} (hτ : IsNearestNeighborTour c τ) (hσ : Function.Bijective σ) :
    cyclicTourCost c τ ≤
      ((1 / 2 : ℝ) * (⌈Real.logb 2 (m : ℝ)⌉ : ℝ) + (1 / 2 : ℝ)) * cyclicTourCost c σ := by
  have hceil : (⌈Real.logb 2 (m : ℝ)⌉ : ℝ) = (Nat.clog 2 m : ℝ) := by
    rw [ceil_logb_two_eq_clog_two (by omega : 1 ≤ m), Int.cast_natCast]
  rw [hceil]
  exact rosenkrantz_stearns_lewis_nearestNeighbor_bound hm h_self h_nonneg h_symm h_tri hτ hσ

end RosenkrantzStearnsLewis

/-! ### Non-vacuity and strict suboptimality witness on `Fin 4` -/

section Witnesses

/-- Embedding of `Fin 4` onto the real line `0, 1, -2, 5` for the strict suboptimality witness
of the greedy nearest-neighbor TSP heuristic. -/
def nnWitnessPos : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -2
  | 3 => 5

/-- One-dimensional metric cost `|nnWitnessPos u - nnWitnessPos v|` on `Fin 4`. -/
def nnWitnessCost (u v : Fin 4) : ℝ :=
  |nnWitnessPos u - nnWitnessPos v|

/-- Optimal Hamiltonian tour `0 → 2 → 1 → 3 → 0` on `Fin 4` under `nnWitnessCost`. -/
def nnWitnessOptTour : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

/-- On `Fin 4` equipped with the metric `nnWitnessCost`, the identity tour `id`
(`0 → 1 → 2 → 3 → 0`) is a greedy nearest-neighbor tour of cost `16`, whereas the optimal tour
`nnWitnessOptTour` (`0 → 2 → 1 → 3 → 0`) has strictly smaller cost `14`, and both satisfy the
Rosenkrantz–Stearns–Lewis upper bound `16 ≤ ((1 / 2) * Nat.clog 2 4 + 1 / 2) * 14 = 21`. -/
theorem exists_nearestNeighborTour_strictly_suboptimal_fin4 :
    IsNearestNeighborTour nnWitnessCost (id : Fin 4 → Fin 4) ∧
    Function.Bijective nnWitnessOptTour ∧
    cyclicTourCost nnWitnessCost nnWitnessOptTour <
      cyclicTourCost nnWitnessCost (id : Fin 4 → Fin 4) ∧
    cyclicTourCost nnWitnessCost (id : Fin 4 → Fin 4) ≤
      ((1 / 2 : ℝ) * (Nat.clog 2 4 : ℝ) + (1 / 2 : ℝ)) *
        cyclicTourCost nnWitnessCost nnWitnessOptTour := by
  have hnn : IsNearestNeighborTour nnWitnessCost (id : Fin 4 → Fin 4) := by
    refine ⟨Function.bijective_id, ?_⟩
    intro i j hi hij
    (fin_cases i <;> fin_cases j <;>
      simp [tourStepCost, cyclicNext, nnWitnessCost, nnWitnessPos] at hi hij ⊢); norm_num
  have hbij : Function.Bijective nnWitnessOptTour := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hcost_nn : cyclicTourCost nnWitnessCost (id : Fin 4 → Fin 4) = 16 := by
    simp [cyclicTourCost, Fin.sum_univ_four, tourStepCost, cyclicNext, nnWitnessCost, nnWitnessPos]
    norm_num
  have hcost_opt : cyclicTourCost nnWitnessCost nnWitnessOptTour = 14 := by
    simp [cyclicTourCost, Fin.sum_univ_four, tourStepCost, cyclicNext, nnWitnessCost,
      nnWitnessPos, nnWitnessOptTour]
    norm_num
  refine ⟨hnn, hbij, by linarith, ?_⟩
  exact rosenkrantz_stearns_lewis_nearestNeighbor_bound (c := nnWitnessCost) (by decide : 2 ≤ 4)
    (fun v ↦ by simp [nnWitnessCost])
    (fun u v ↦ abs_nonneg _)
    (fun u v ↦ abs_sub_comm _ _)
    (fun u v w ↦ abs_sub_le _ _ _)
    hnn hbij

end Witnesses

end Optimization
