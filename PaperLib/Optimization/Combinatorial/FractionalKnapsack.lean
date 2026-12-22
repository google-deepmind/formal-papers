/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.PiecewiseLinear.BoxMinCost

/-!
# Bounded Fractional Knapsack and Greedy Budget Allocation

Reusable optimization infrastructure for the bounded fractional knapsack problem and greedy
budget allocation over arbitrary finite index sets `ι`:

1. **Bounded fractional knapsack feasibility (`PaperLib.Optimization.IsFracKnapsackFeasible`)**:
   box bounds `0 ≤ b a ≤ u a` and weighted budget constraint `∑ a ∈ s, w a * b a ≤ B`,
   unit-weight reduction, and exact feasibility criterion under nonnegative weights and
   capacities.
2. **Greedy budget-depleting scan (`PaperLib.Optimization.greedyBudgetAlloc`)**: sequential
   allocation assigning `min (B / w a) (u a)` along a list `L`, proving nonnegativity, capacity
   upper bounds, exact consumed weight `min B (∑ x ∈ s, w x * u x)`, and feasibility.
3. **Value-guarded greedy fractional knapsack scan
   (`PaperLib.Optimization.greedyKnapsackAlloc`)**: skips nonpositive-profit items (`v a ≤ 0`)
   while greedily filling positive-profit items, establishing critical-threshold complementary
   slackness (`PaperLib.Optimization.exists_threshold_greedyKnapsackAlloc`) and Dantzig's greedy
   optimality theorem (`PaperLib.Optimization.sum_mul_le_greedyKnapsackAlloc`) for items sorted by
   nonincreasing value-to-weight density `v a / w a`.
4. **Unit-weight / nonnegative-value corollary
   (`PaperLib.Optimization.sum_mul_le_greedyBudgetAlloc`)**: when `w ≡ 1` and
   `∀ a ∈ s, 0 ≤ v a`, the unguarded scan `greedyBudgetAlloc` is both feasible and globally
   optimal.
5. **Canonical sorted greedy operator and `BoxMinCost` duality bridge**: merge-sorted index
   enumeration `PaperLib.Optimization.knapsackSortedList`, canonical operator
   `PaperLib.Optimization.greedyFractionalKnapsack` with global optimality, and exact sign-flipped
   identity connecting `greedyBudgetAlloc` to `- boxMinCost`
   (`PaperLib.Optimization.sum_mul_greedyBudgetAlloc_eq_neg_boxMinCost`).
6. **Concrete `Fin 3` / `Fin 2` witnesses**: fractional split optimality strictly beating all
   `{0, u a}` corner allocations, strict suboptimality of ascending order, and failure of
   unguarded `greedyBudgetAlloc` when a negative-profit item is present (private witnesses).

## Main declarations

- **Feasibility**: `PaperLib.Optimization.IsFracKnapsackFeasible`,
  `PaperLib.Optimization.isFracKnapsackFeasible_def`,
  `PaperLib.Optimization.isFracKnapsackFeasible_iff`,
  `PaperLib.Optimization.IsFracKnapsackFeasible.nonneg`,
  `PaperLib.Optimization.IsFracKnapsackFeasible.le_cap`,
  `PaperLib.Optimization.IsFracKnapsackFeasible.budget_le`,
  `PaperLib.Optimization.IsFracKnapsackFeasible.congr`,
  `PaperLib.Optimization.isFracKnapsackFeasible_zero`,
  `PaperLib.Optimization.isFracKnapsackFeasible_unit_iff`,
  `PaperLib.Optimization.isFracKnapsackFeasible_unit_iff_exists_isBoxSumFeasible`,
  `PaperLib.Optimization.exists_isFracKnapsackFeasible_iff`.
- **Greedy budget scan**: `PaperLib.Optimization.greedyBudgetAlloc`,
  `PaperLib.Optimization.greedyBudgetAlloc_def`,
  `PaperLib.Optimization.greedyBudgetAlloc_nil`,
  `PaperLib.Optimization.greedyBudgetAlloc_cons_self`,
  `PaperLib.Optimization.greedyBudgetAlloc_cons_of_ne`,
  `PaperLib.Optimization.greedyBudgetAlloc_eq_zero_of_notMem`,
  `PaperLib.Optimization.greedyBudgetAlloc_nonneg`,
  `PaperLib.Optimization.greedyBudgetAlloc_le_cap`,
  `PaperLib.Optimization.greedyBudgetAlloc_listSum_eq_min`,
  `PaperLib.Optimization.greedyBudgetAlloc_sum_eq_min`,
  `PaperLib.Optimization.greedyBudgetAlloc_feasible`.
- **Value-guarded greedy knapsack & Dantzig optimality**:
  `PaperLib.Optimization.greedyKnapsackAlloc`,
  `PaperLib.Optimization.greedyKnapsackAlloc_def`,
  `PaperLib.Optimization.greedyKnapsackAlloc_nil`,
  `PaperLib.Optimization.greedyKnapsackAlloc_cons_nonpos`,
  `PaperLib.Optimization.greedyKnapsackAlloc_cons_nonpos_self`,
  `PaperLib.Optimization.greedyKnapsackAlloc_cons_nonpos_of_ne`,
  `PaperLib.Optimization.greedyKnapsackAlloc_cons_pos`,
  `PaperLib.Optimization.greedyKnapsackAlloc_cons_pos_self`,
  `PaperLib.Optimization.greedyKnapsackAlloc_cons_pos_of_ne`,
  `PaperLib.Optimization.greedyKnapsackAlloc_eq_zero_of_notMem`,
  `PaperLib.Optimization.greedyKnapsackAlloc_nonneg`,
  `PaperLib.Optimization.greedyKnapsackAlloc_le_cap`,
  `PaperLib.Optimization.greedyKnapsackAlloc_feasible`,
  `PaperLib.Optimization.exists_threshold_greedyKnapsackAlloc`,
  `PaperLib.Optimization.sum_mul_le_greedyKnapsackAlloc`.
- **Unit-weight corollary**: `PaperLib.Optimization.greedyBudgetAlloc_unit_feasible`,
  `PaperLib.Optimization.sum_mul_greedyBudgetAlloc_eq_greedyKnapsackAlloc`,
  `PaperLib.Optimization.sum_mul_le_greedyBudgetAlloc`.
- **Canonical sorted operator & `BoxMinCost` bridge**:
  `PaperLib.Optimization.knapsackSortedList`,
  `PaperLib.Optimization.knapsackSortedList_def`,
  `PaperLib.Optimization.knapsackSortedList_perm`,
  `PaperLib.Optimization.knapsackSortedList_nodup`,
  `PaperLib.Optimization.mem_knapsackSortedList`,
  `PaperLib.Optimization.pairwise_knapsackSortedList`,
  `PaperLib.Optimization.greedyFractionalKnapsack`,
  `PaperLib.Optimization.greedyFractionalKnapsack_def`,
  `PaperLib.Optimization.greedyFractionalKnapsack_eq_zero_of_notMem`,
  `PaperLib.Optimization.greedyFractionalKnapsack_feasible`,
  `PaperLib.Optimization.sum_mul_le_greedyFractionalKnapsack`,
  `PaperLib.Optimization.sum_mul_greedyBudgetAlloc_eq_neg_boxMinCost`,
  `PaperLib.Optimization.sum_mul_greedyFractionalKnapsack_unit_eq_neg_boxMinCost`.

## References

* Sergio Salazar, Abraham Duarte, Mauricio G. C. Resende, J. Manuel Colmenar, *Metaheuristic
  algorithms for the induced P-median problem with upgrades*, arXiv:2602.16170 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Optimization

namespace PaperLib.Optimization

private lemma finset_sum_eq_list_map_sum {ι : Type*} {s : Finset ι} {L : List ι}
    (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s) (f : ι → ℝ) :
    ∑ a ∈ s, f a = (L.map f).sum := by
  have hs_eq : s = ⟨(L : Multiset ι), hL⟩ := by
    ext a
    exact (hs a).symm
  rw [hs_eq]
  rfl

/-! ### Bounded fractional knapsack feasibility -/

section FracKnapsackFeasible

variable {ι : Type*}

/-- Feasibility predicate for bounded fractional knapsack over a finite index set `s` with
weights `w`, item capacities `u`, and total budget `B`: every item `a ∈ s` satisfies
`0 ≤ b a ≤ u a`, and the total consumed weight satisfies `∑ a ∈ s, w a * b a ≤ B`. -/
@[expose]
def IsFracKnapsackFeasible (s : Finset ι) (w u : ι → ℝ) (B : ℝ) (b : ι → ℝ) : Prop :=
  (∀ a ∈ s, 0 ≤ b a ∧ b a ≤ u a) ∧ ∑ a ∈ s, w a * b a ≤ B

/-- Definitional equality for `IsFracKnapsackFeasible`. -/
theorem isFracKnapsackFeasible_def (s : Finset ι) (w u : ι → ℝ) (B : ℝ) (b : ι → ℝ) :
    IsFracKnapsackFeasible s w u B b =
      ((∀ a ∈ s, 0 ≤ b a ∧ b a ≤ u a) ∧ ∑ a ∈ s, w a * b a ≤ B) := rfl

/-- Logical equivalence unfolding `IsFracKnapsackFeasible`. -/
@[grind =]
theorem isFracKnapsackFeasible_iff (s : Finset ι) (w u : ι → ℝ) (B : ℝ) (b : ι → ℝ) :
    IsFracKnapsackFeasible s w u B b ↔
      (∀ a ∈ s, 0 ≤ b a ∧ b a ≤ u a) ∧ ∑ a ∈ s, w a * b a ≤ B := Iff.rfl

/-- Every coordinate `a ∈ s` of a feasible fractional knapsack allocation is nonnegative. -/
theorem IsFracKnapsackFeasible.nonneg {s : Finset ι} {w u : ι → ℝ} {B : ℝ} {b : ι → ℝ}
    (h : IsFracKnapsackFeasible s w u B b) {a : ι} (ha : a ∈ s) : 0 ≤ b a :=
  (h.1 a ha).1

/-- Every coordinate `a ∈ s` of a feasible fractional knapsack allocation is bounded above by
`u a`. -/
theorem IsFracKnapsackFeasible.le_cap {s : Finset ι} {w u : ι → ℝ} {B : ℝ} {b : ι → ℝ}
    (h : IsFracKnapsackFeasible s w u B b) {a : ι} (ha : a ∈ s) : b a ≤ u a :=
  (h.1 a ha).2

/-- The weighted total allocation of a feasible fractional knapsack allocation does not exceed the
budget `B`. -/
theorem IsFracKnapsackFeasible.budget_le {s : Finset ι} {w u : ι → ℝ} {B : ℝ} {b : ι → ℝ}
    (h : IsFracKnapsackFeasible s w u B b) : ∑ a ∈ s, w a * b a ≤ B :=
  h.2

/-- Congruence: `IsFracKnapsackFeasible` depends on `w`, `u`, and `b` only through their values
on `s`. -/
theorem IsFracKnapsackFeasible.congr {s : Finset ι} {w₁ w₂ u₁ u₂ b₁ b₂ : ι → ℝ} {B : ℝ}
    (hw : ∀ a ∈ s, w₁ a = w₂ a) (hu : ∀ a ∈ s, u₁ a = u₂ a) (hb : ∀ a ∈ s, b₁ a = b₂ a) :
    IsFracKnapsackFeasible s w₁ u₁ B b₁ ↔ IsFracKnapsackFeasible s w₂ u₂ B b₂ := by
  simp only [isFracKnapsackFeasible_iff]
  refine and_congr ?_ ?_
  · exact forall₂_congr fun a ha ↦ by rw [hu a ha, hb a ha]
  · have hsum : ∑ a ∈ s, w₁ a * b₁ a = ∑ a ∈ s, w₂ a * b₂ a :=
      Finset.sum_congr rfl fun a ha ↦ by rw [hw a ha, hb a ha]
    rw [hsum]

/-- The zero allocation is feasible whenever all capacities on `s` and the budget `B` are
nonnegative. -/
theorem isFracKnapsackFeasible_zero {s : Finset ι} {w u : ι → ℝ} {B : ℝ}
    (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B) :
    IsFracKnapsackFeasible s w u B (fun _ ↦ 0) :=
  ⟨fun a ha ↦ ⟨le_rfl, hu a ha⟩, by simpa using hB⟩

/-- Unit-weight specialization of `IsFracKnapsackFeasible` when `w = fun _ ↦ 1`. -/
theorem isFracKnapsackFeasible_unit_iff (s : Finset ι) (u : ι → ℝ) (B : ℝ) (b : ι → ℝ) :
    IsFracKnapsackFeasible s (fun _ ↦ 1) u B b ↔
      (∀ a ∈ s, 0 ≤ b a ∧ b a ≤ u a) ∧ ∑ a ∈ s, b a ≤ B := by
  simp [isFracKnapsackFeasible_iff]

/-- Unit-weight knapsack feasibility is equivalent to `IsBoxSumFeasible` at some load `o ≤ B`. -/
theorem isFracKnapsackFeasible_unit_iff_exists_isBoxSumFeasible
    (s : Finset ι) (u : ι → ℝ) (B : ℝ) (b : ι → ℝ) :
    IsFracKnapsackFeasible s (fun _ ↦ 1) u B b ↔
      ∃ o ≤ B, IsBoxSumFeasible s u o b := by
  rw [isFracKnapsackFeasible_unit_iff]
  constructor
  · rintro ⟨hbox, hsum⟩
    exact ⟨∑ a ∈ s, b a, hsum, (isBoxSumFeasible_iff s u _ b).mpr ⟨hbox, rfl⟩⟩
  · rintro ⟨o, hoB, hbox⟩
    exact ⟨fun a ha ↦ ⟨hbox.nonneg ha, hbox.le_cap ha⟩, hbox.sum_eq.symm ▸ hoB⟩

/-- Exact feasibility criterion: under nonnegative weights and capacities on `s`, a feasible
fractional knapsack allocation exists if and only if `0 ≤ B`. -/
theorem exists_isFracKnapsackFeasible_iff {s : Finset ι} {w u : ι → ℝ}
    (hw : ∀ a ∈ s, 0 ≤ w a) (hu : ∀ a ∈ s, 0 ≤ u a) (B : ℝ) :
    (∃ b, IsFracKnapsackFeasible s w u B b) ↔ 0 ≤ B := by
  constructor
  · rintro ⟨b, hb⟩
    exact le_trans
      (Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) (hb.nonneg ha))
      hb.budget_le
  · intro hB
    exact ⟨fun _ ↦ 0, isFracKnapsackFeasible_zero hu hB⟩

end FracKnapsackFeasible

/-! ### Greedy budget-depleting scan -/

section GreedyBudgetAlloc

variable {ι : Type*}

/-- Greedy budget-depleting allocation along an ordered item list `L`: at each step `a :: rest`,
assigns `ba = min (B / w a) (u a)` to `a` and recurses on `rest` with residual budget
`B - w a * ba`. -/
@[expose]
noncomputable def greedyBudgetAlloc (w u : ι → ℝ) (B : ℝ) : List ι → ι → ℝ
  | [] => fun _ ↦ 0
  | a :: rest =>
    let ba := min (B / w a) (u a)
    let brest := greedyBudgetAlloc w u (B - w a * ba) rest
    fun x ↦ @ite _ (x = a) (Classical.propDecidable _) ba (brest x)

/-- Definitional unfolding lemma for `greedyBudgetAlloc`. -/
theorem greedyBudgetAlloc_def (w u : ι → ℝ) (B : ℝ) (L : List ι) :
    greedyBudgetAlloc w u B L = match L with
      | [] => fun _ ↦ 0
      | a :: rest =>
        let ba := min (B / w a) (u a)
        let brest := greedyBudgetAlloc w u (B - w a * ba) rest
        fun x ↦ @ite _ (x = a) (Classical.propDecidable _) ba (brest x) := by
  cases L <;> rfl

/-- Over the empty list, `greedyBudgetAlloc` vanishes everywhere. -/
@[simp, grind =]
theorem greedyBudgetAlloc_nil (w u : ι → ℝ) (B : ℝ) (x : ι) :
    greedyBudgetAlloc w u B [] x = 0 := rfl

/-- At the head item `a` of `a :: rest`, `greedyBudgetAlloc` assigns `min (B / w a) (u a)`. -/
@[simp, grind =]
theorem greedyBudgetAlloc_cons_self (w u : ι → ℝ) (B : ℝ) (a : ι) (rest : List ι) :
    greedyBudgetAlloc w u B (a :: rest) a = min (B / w a) (u a) := by
  classical
  change @ite _ (a = a) (Classical.propDecidable _) _ _ = _
  simp

/-- At any item `x ≠ a`, `greedyBudgetAlloc` on `a :: rest` delegates to `rest` with the
depleted budget `B - w a * min (B / w a) (u a)`. -/
@[simp]
theorem greedyBudgetAlloc_cons_of_ne {w u : ι → ℝ} {B : ℝ} {a x : ι} (rest : List ι)
    (hx : x ≠ a) :
    greedyBudgetAlloc w u B (a :: rest) x =
      greedyBudgetAlloc w u (B - w a * min (B / w a) (u a)) rest x := by
  classical
  change @ite _ (x = a) (Classical.propDecidable _) _ _ = _
  simp [hx]

/-- Items absent from the scan list `L` receive zero allocation under `greedyBudgetAlloc`. -/
theorem greedyBudgetAlloc_eq_zero_of_notMem {w u : ι → ℝ} {B : ℝ} {L : List ι} {x : ι}
    (hx : x ∉ L) : greedyBudgetAlloc w u B L x = 0 := by
  induction L generalizing B with
  | nil => simp
  | cons a rest ih =>
    have hxa : x ≠ a := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxrest : x ∉ rest := fun h ↦ hx (List.mem_cons_of_mem a h)
    rw [greedyBudgetAlloc_cons_of_ne rest hxa]
    exact ih hxrest

private lemma residual_budget_nonneg {B w_a u_a : ℝ} (hw : 0 ≤ w_a) (hB : 0 ≤ B) :
    0 ≤ B - w_a * min (B / w_a) u_a := by
  rcases eq_or_lt_of_le hw with rfl | hwpos
  · simpa using hB
  · have hle : min (B / w_a) u_a ≤ B / w_a := min_le_left _ _
    have hmul : w_a * min (B / w_a) u_a ≤ B := by
      calc w_a * min (B / w_a) u_a ≤ w_a * (B / w_a) := mul_le_mul_of_nonneg_left hle hwpos.le
        _ = B := mul_div_cancel₀ B hwpos.ne'
    exact sub_nonneg.mpr hmul

/-- Nonnegativity of `greedyBudgetAlloc`: when weights and capacities along `L` and the budget
`B` are nonnegative, every coordinate `x : ι` receives a nonnegative allocation. -/
theorem greedyBudgetAlloc_nonneg {w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hw : ∀ a ∈ L, 0 ≤ w a) (hu : ∀ a ∈ L, 0 ≤ u a) (hB : 0 ≤ B) (x : ι) :
    0 ≤ greedyBudgetAlloc w u B L x := by
  induction L generalizing B with
  | nil => simp
  | cons a rest ih =>
    have hwa : 0 ≤ w a := hw a List.mem_cons_self
    have hua : 0 ≤ u a := hu a List.mem_cons_self
    by_cases hxa : x = a
    · subst hxa
      rw [greedyBudgetAlloc_cons_self]
      exact le_min (div_nonneg hB hwa) hua
    · rw [greedyBudgetAlloc_cons_of_ne rest hxa]
      exact ih
        (fun y hy ↦ hw y (List.mem_cons_of_mem a hy))
        (fun y hy ↦ hu y (List.mem_cons_of_mem a hy))
        (residual_budget_nonneg hwa hB)

/-- Capacity upper bound of `greedyBudgetAlloc` on every member `x ∈ L`. -/
theorem greedyBudgetAlloc_le_cap {w u : ι → ℝ} {B : ℝ} {L : List ι} {x : ι} (hx : x ∈ L) :
    greedyBudgetAlloc w u B L x ≤ u x := by
  induction L generalizing B with
  | nil => simp at hx
  | cons a rest ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [greedyBudgetAlloc_cons_self]
      exact min_le_right _ _
    · rw [greedyBudgetAlloc_cons_of_ne rest hxa]
      exact ih ((List.mem_cons.mp hx).resolve_left hxa)

private lemma min_add_min_sub_min {B X R : ℝ} (hR : 0 ≤ R) :
    min B X + min (B - min B X) R = min B (X + R) := by
  rcases le_total B X with hBX | hXB
  · rw [min_eq_left hBX, sub_self, min_eq_left hR, add_zero,
      min_eq_left (le_add_of_le_of_nonneg hBX hR)]
  · rw [min_eq_right hXB]
    rcases le_total (B - X) R with hBR | hRB
    · rw [min_eq_left hBR, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right hRB, min_eq_right (by linarith)]

private lemma map_greedyBudgetAlloc_cons_tail (w u : ι → ℝ) (B : ℝ) {a : ι}
    {rest : List ι} (ha : a ∉ rest) (f : ι → ℝ → ℝ) :
    rest.map (fun x ↦ f x (greedyBudgetAlloc w u B (a :: rest) x)) =
      rest.map (fun x ↦ f x (greedyBudgetAlloc w u (B - w a * min (B / w a) (u a)) rest x)) :=
  List.map_congr_left fun x hx ↦ by
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    rw [greedyBudgetAlloc_cons_of_ne rest hxa]

/-- Exact consumed weight along a duplicate-free list `L` under positive weights, nonnegative
capacities, and nonnegative budget: the total weight allocated equals `min B (total capacity)`. -/
theorem greedyBudgetAlloc_listSum_eq_min {w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hw : ∀ a ∈ L, 0 < w a) (hu : ∀ a ∈ L, 0 ≤ u a) (hB : 0 ≤ B) :
    (L.map (fun x ↦ w x * greedyBudgetAlloc w u B L x)).sum =
      min B (L.map (fun x ↦ w x * u x)).sum := by
  induction L generalizing B with
  | nil => simp [min_eq_right hB]
  | cons a rest ih =>
    obtain ⟨ha_not, hrest_nodup⟩ := List.nodup_cons.mp hL
    have hwa : 0 < w a := hw a List.mem_cons_self
    have hw_rest : ∀ y ∈ rest, 0 < w y := fun y hy ↦ hw y (List.mem_cons_of_mem a hy)
    have hu_rest : ∀ y ∈ rest, 0 ≤ u y := fun y hy ↦ hu y (List.mem_cons_of_mem a hy)
    have hB' := residual_budget_nonneg hwa.le hB (u_a := u a)
    have hR : 0 ≤ (rest.map (fun x ↦ w x * u x)).sum := List.sum_nonneg fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (hw_rest y hy).le (hu_rest y hy)
    have hwba : w a * min (B / w a) (u a) = min B (w a * u a) := by
      rw [mul_min_of_nonneg _ _ hwa.le, mul_div_cancel₀ B hwa.ne']
    rw [List.map_cons, List.sum_cons, greedyBudgetAlloc_cons_self,
      map_greedyBudgetAlloc_cons_tail w u B ha_not (fun x v ↦ w x * v),
      ih hrest_nodup hw_rest hu_rest hB', List.map_cons, List.sum_cons, hwba]
    exact min_add_min_sub_min hR

/-- Exact consumed weight over `s : Finset ι` for a duplicate-free enumeration `L` of `s`:
`∑ x ∈ s, w x * greedyBudgetAlloc w u B L x = min B (∑ x ∈ s, w x * u x)`. -/
theorem greedyBudgetAlloc_sum_eq_min {s : Finset ι} {w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hw : ∀ a ∈ s, 0 < w a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B) :
    ∑ x ∈ s, w x * greedyBudgetAlloc w u B L x = min B (∑ x ∈ s, w x * u x) := by
  rw [finset_sum_eq_list_map_sum hL hs, finset_sum_eq_list_map_sum hL hs]
  exact greedyBudgetAlloc_listSum_eq_min hL
    (fun a ha ↦ hw a ((hs a).mp ha))
    (fun a ha ↦ hu a ((hs a).mp ha))
    hB

/-- Feasibility of `greedyBudgetAlloc`: for any duplicate-free enumeration `L` of `s` with
positive weights, nonnegative capacities, and nonnegative budget, `greedyBudgetAlloc w u B L` is
bounded fractional knapsack feasible. -/
theorem greedyBudgetAlloc_feasible {s : Finset ι} {w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hw : ∀ a ∈ s, 0 < w a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B) :
    IsFracKnapsackFeasible s w u B (greedyBudgetAlloc w u B L) := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · exact ⟨greedyBudgetAlloc_nonneg
      (fun x hx ↦ (hw x ((hs x).mp hx)).le)
      (fun x hx ↦ hu x ((hs x).mp hx)) hB a,
      greedyBudgetAlloc_le_cap ((hs a).mpr ha)⟩
  · rw [greedyBudgetAlloc_sum_eq_min hL hs hw hu hB]
    exact min_le_left _ _

end GreedyBudgetAlloc

/-! ### Value-guarded greedy fractional knapsack and Dantzig optimality -/

section GreedyKnapsackAlloc

variable {ι : Type*}

/-- Value-guarded greedy fractional knapsack scan along `L`: items with `v a ≤ 0` are skipped
(assigned `0` without consuming budget), while items with `0 < v a` receive
`min (B / w a) (u a)` and deplete the remaining budget by `w a * min (B / w a) (u a)`. -/
@[expose]
noncomputable def greedyKnapsackAlloc (v w u : ι → ℝ) (B : ℝ) : List ι → ι → ℝ
  | [] => fun _ ↦ 0
  | a :: rest =>
    @ite (ι → ℝ) (v a ≤ 0) (Classical.propDecidable _)
      (let brest := greedyKnapsackAlloc v w u B rest
       fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) 0 (brest x))
      (let ba := min (B / w a) (u a)
       let brest := greedyKnapsackAlloc v w u (B - w a * ba) rest
       fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) ba (brest x))

/-- Definitional unfolding lemma for `greedyKnapsackAlloc`. -/
theorem greedyKnapsackAlloc_def (v w u : ι → ℝ) (B : ℝ) (L : List ι) :
    greedyKnapsackAlloc v w u B L = match L with
      | [] => fun _ ↦ 0
      | a :: rest =>
        @ite (ι → ℝ) (v a ≤ 0) (Classical.propDecidable _)
          (let brest := greedyKnapsackAlloc v w u B rest
           fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) 0 (brest x))
          (let ba := min (B / w a) (u a)
           let brest := greedyKnapsackAlloc v w u (B - w a * ba) rest
           fun x ↦ @ite ℝ (x = a) (Classical.propDecidable _) ba (brest x)) := by
  cases L <;> rfl

/-- Over the empty list, `greedyKnapsackAlloc` vanishes everywhere. -/
@[simp, grind =]
theorem greedyKnapsackAlloc_nil (v w u : ι → ℝ) (B : ℝ) (x : ι) :
    greedyKnapsackAlloc v w u B [] x = 0 := rfl

/-- Cons step of `greedyKnapsackAlloc` when the head item has nonpositive value (`v a ≤ 0`). -/
theorem greedyKnapsackAlloc_cons_nonpos {v : ι → ℝ} (w u : ι → ℝ) (B : ℝ)
    {a : ι} (rest : List ι) (hv : v a ≤ 0) (x : ι) :
    greedyKnapsackAlloc v w u B (a :: rest) x =
      @ite ℝ (x = a) (Classical.propDecidable _) 0 (greedyKnapsackAlloc v w u B rest x) := by
  change @ite (ι → ℝ) (v a ≤ 0) (Classical.propDecidable _) _ _ x = _
  rw [ite_eq_left hv]

/-- At the head item `a` with `v a ≤ 0`, `greedyKnapsackAlloc` assigns `0`. -/
@[simp]
theorem greedyKnapsackAlloc_cons_nonpos_self {v : ι → ℝ} (w u : ι → ℝ) (B : ℝ)
    {a : ι} (rest : List ι) (hv : v a ≤ 0) :
    greedyKnapsackAlloc v w u B (a :: rest) a = 0 := by
  classical
  rw [greedyKnapsackAlloc_cons_nonpos w u B rest hv a]
  simp

/-- At `x ≠ a` when `v a ≤ 0`, `greedyKnapsackAlloc` preserves the budget `B` on `rest`. -/
@[simp]
theorem greedyKnapsackAlloc_cons_nonpos_of_ne {v : ι → ℝ} (w u : ι → ℝ) (B : ℝ)
    {a x : ι} (rest : List ι) (hv : v a ≤ 0) (hx : x ≠ a) :
    greedyKnapsackAlloc v w u B (a :: rest) x = greedyKnapsackAlloc v w u B rest x := by
  classical
  rw [greedyKnapsackAlloc_cons_nonpos w u B rest hv x]
  simp [hx]

/-- Cons step of `greedyKnapsackAlloc` when the head item has positive value (`0 < v a`). -/
theorem greedyKnapsackAlloc_cons_pos {v : ι → ℝ} (w u : ι → ℝ) (B : ℝ)
    {a : ι} (rest : List ι) (hv : 0 < v a) (x : ι) :
    greedyKnapsackAlloc v w u B (a :: rest) x =
      @ite ℝ (x = a) (Classical.propDecidable _) (min (B / w a) (u a))
        (greedyKnapsackAlloc v w u (B - w a * min (B / w a) (u a)) rest x) := by
  change @ite (ι → ℝ) (v a ≤ 0) (Classical.propDecidable _) _ _ x = _
  rw [ite_eq_right (not_le.mpr hv)]

/-- At the head item `a` with `0 < v a`, `greedyKnapsackAlloc` assigns `min (B / w a) (u a)`. -/
@[simp]
theorem greedyKnapsackAlloc_cons_pos_self {v : ι → ℝ} (w u : ι → ℝ) (B : ℝ)
    {a : ι} (rest : List ι) (hv : 0 < v a) :
    greedyKnapsackAlloc v w u B (a :: rest) a = min (B / w a) (u a) := by
  classical
  rw [greedyKnapsackAlloc_cons_pos w u B rest hv a]
  simp

/-- At `x ≠ a` when `0 < v a`, `greedyKnapsackAlloc` recurses on `rest` with depleted budget. -/
@[simp]
theorem greedyKnapsackAlloc_cons_pos_of_ne {v : ι → ℝ} (w u : ι → ℝ) (B : ℝ)
    {a x : ι} (rest : List ι) (hv : 0 < v a) (hx : x ≠ a) :
    greedyKnapsackAlloc v w u B (a :: rest) x =
      greedyKnapsackAlloc v w u (B - w a * min (B / w a) (u a)) rest x := by
  classical
  rw [greedyKnapsackAlloc_cons_pos w u B rest hv x]
  simp [hx]

/-- Items absent from `L` receive zero allocation under `greedyKnapsackAlloc`. -/
theorem greedyKnapsackAlloc_eq_zero_of_notMem {v w u : ι → ℝ} {B : ℝ} {L : List ι} {x : ι}
    (hx : x ∉ L) : greedyKnapsackAlloc v w u B L x = 0 := by
  induction L generalizing B with
  | nil => simp
  | cons a rest ih =>
    have hxa : x ≠ a := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxrest : x ∉ rest := fun h ↦ hx (List.mem_cons_of_mem a h)
    rcases le_or_gt (v a) 0 with hva | hva
    · rw [greedyKnapsackAlloc_cons_nonpos_of_ne w u B rest hva hxa]
      exact ih hxrest
    · rw [greedyKnapsackAlloc_cons_pos_of_ne w u B rest hva hxa]
      exact ih hxrest

/-- Nonnegativity of `greedyKnapsackAlloc` under nonnegative weights, capacities, and budget. -/
theorem greedyKnapsackAlloc_nonneg {v w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hw : ∀ a ∈ L, 0 ≤ w a) (hu : ∀ a ∈ L, 0 ≤ u a) (hB : 0 ≤ B) (x : ι) :
    0 ≤ greedyKnapsackAlloc v w u B L x := by
  induction L generalizing B with
  | nil => simp
  | cons a rest ih =>
    have hwa : 0 ≤ w a := hw a List.mem_cons_self
    have hua : 0 ≤ u a := hu a List.mem_cons_self
    have hw_rest : ∀ y ∈ rest, 0 ≤ w y := fun y hy ↦ hw y (List.mem_cons_of_mem a hy)
    have hu_rest : ∀ y ∈ rest, 0 ≤ u y := fun y hy ↦ hu y (List.mem_cons_of_mem a hy)
    rcases le_or_gt (v a) 0 with hva | hva
    · by_cases hxa : x = a
      · subst hxa
        rw [greedyKnapsackAlloc_cons_nonpos_self w u B rest hva]
      · rw [greedyKnapsackAlloc_cons_nonpos_of_ne w u B rest hva hxa]
        exact ih hw_rest hu_rest hB
    · by_cases hxa : x = a
      · subst hxa
        rw [greedyKnapsackAlloc_cons_pos_self w u B rest hva]
        exact le_min (div_nonneg hB hwa) hua
      · rw [greedyKnapsackAlloc_cons_pos_of_ne w u B rest hva hxa]
        exact ih hw_rest hu_rest (residual_budget_nonneg hwa hB)

/-- Capacity upper bound of `greedyKnapsackAlloc` on `x ∈ L` under nonnegative capacities. -/
theorem greedyKnapsackAlloc_le_cap {v w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hu : ∀ a ∈ L, 0 ≤ u a) {x : ι} (hx : x ∈ L) :
    greedyKnapsackAlloc v w u B L x ≤ u x := by
  induction L generalizing B with
  | nil => simp at hx
  | cons a rest ih =>
    have hu_rest : ∀ y ∈ rest, 0 ≤ u y := fun y hy ↦ hu y (List.mem_cons_of_mem a hy)
    rcases le_or_gt (v a) 0 with hva | hva
    · by_cases hxa : x = a
      · subst hxa
        rw [greedyKnapsackAlloc_cons_nonpos_self w u B rest hva]
        exact hu x List.mem_cons_self
      · rw [greedyKnapsackAlloc_cons_nonpos_of_ne w u B rest hva hxa]
        exact ih hu_rest ((List.mem_cons.mp hx).resolve_left hxa)
    · by_cases hxa : x = a
      · subst hxa
        rw [greedyKnapsackAlloc_cons_pos_self w u B rest hva]
        exact min_le_right _ _
      · rw [greedyKnapsackAlloc_cons_pos_of_ne w u B rest hva hxa]
        exact ih hu_rest ((List.mem_cons.mp hx).resolve_left hxa)

private lemma map_greedyKnapsackAlloc_cons_nonpos_tail (v w u : ι → ℝ) (B : ℝ)
    {a : ι} {rest : List ι} (hv : v a ≤ 0) (ha : a ∉ rest) (f : ι → ℝ → ℝ) :
    rest.map (fun x ↦ f x (greedyKnapsackAlloc v w u B (a :: rest) x)) =
      rest.map (fun x ↦ f x (greedyKnapsackAlloc v w u B rest x)) :=
  List.map_congr_left fun x hx ↦ by
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    rw [greedyKnapsackAlloc_cons_nonpos_of_ne w u B rest hv hxa]

private lemma map_greedyKnapsackAlloc_cons_pos_tail (v w u : ι → ℝ) (B : ℝ)
    {a : ι} {rest : List ι} (hv : 0 < v a) (ha : a ∉ rest) (f : ι → ℝ → ℝ) :
    rest.map (fun x ↦ f x (greedyKnapsackAlloc v w u B (a :: rest) x)) =
      rest.map (fun x ↦ f x
        (greedyKnapsackAlloc v w u (B - w a * min (B / w a) (u a)) rest x)) :=
  List.map_congr_left fun x hx ↦ by
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    rw [greedyKnapsackAlloc_cons_pos_of_ne w u B rest hv hxa]

private lemma greedyKnapsackAlloc_listSum_le {v w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hw : ∀ a ∈ L, 0 < w a) (hB : 0 ≤ B) :
    (L.map (fun x ↦ w x * greedyKnapsackAlloc v w u B L x)).sum ≤ B := by
  induction L generalizing B with
  | nil => simpa using hB
  | cons a rest ih =>
    obtain ⟨ha_not, hrest_nodup⟩ := List.nodup_cons.mp hL
    have hwa : 0 < w a := hw a List.mem_cons_self
    have hw_rest : ∀ y ∈ rest, 0 < w y := fun y hy ↦ hw y (List.mem_cons_of_mem a hy)
    rcases le_or_gt (v a) 0 with hva | hva
    · rw [List.map_cons, List.sum_cons, greedyKnapsackAlloc_cons_nonpos_self w u B rest hva,
        mul_zero, zero_add,
        map_greedyKnapsackAlloc_cons_nonpos_tail v w u B hva ha_not (fun x c ↦ w x * c)]
      exact ih hrest_nodup hw_rest hB
    · have hB' := residual_budget_nonneg hwa.le hB (u_a := u a)
      rw [List.map_cons, List.sum_cons, greedyKnapsackAlloc_cons_pos_self w u B rest hva,
        map_greedyKnapsackAlloc_cons_pos_tail v w u B hva ha_not (fun x c ↦ w x * c)]
      linarith [ih hrest_nodup hw_rest hB']

/-- Feasibility of `greedyKnapsackAlloc` for any duplicate-free enumeration `L` of `s` under
positive weights, nonnegative capacities, and nonnegative budget. -/
theorem greedyKnapsackAlloc_feasible {s : Finset ι} {v w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hw : ∀ a ∈ s, 0 < w a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B) :
    IsFracKnapsackFeasible s w u B (greedyKnapsackAlloc v w u B L) := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · exact ⟨greedyKnapsackAlloc_nonneg
      (fun x hx ↦ (hw x ((hs x).mp hx)).le)
      (fun x hx ↦ hu x ((hs x).mp hx)) hB a,
      greedyKnapsackAlloc_le_cap (fun x hx ↦ hu x ((hs x).mp hx)) ((hs a).mpr ha)⟩
  · rw [finset_sum_eq_list_map_sum hL hs]
    exact greedyKnapsackAlloc_listSum_le hL (fun a ha ↦ hw a ((hs a).mp ha)) hB

private lemma greedyKnapsackAlloc_zero_budget_eq_zero {v w u : ι → ℝ} {L : List ι}
    (hw : ∀ a ∈ L, 0 < w a) (hu : ∀ a ∈ L, 0 ≤ u a) (x : ι) :
    greedyKnapsackAlloc v w u 0 L x = 0 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have hw_rest : ∀ y ∈ rest, 0 < w y := fun y hy ↦ hw y (List.mem_cons_of_mem a hy)
    have hu_rest : ∀ y ∈ rest, 0 ≤ u y := fun y hy ↦ hu y (List.mem_cons_of_mem a hy)
    rcases le_or_gt (v a) 0 with hva | hva
    · by_cases hxa : x = a
      · subst hxa; exact greedyKnapsackAlloc_cons_nonpos_self w u 0 rest hva
      · rw [greedyKnapsackAlloc_cons_nonpos_of_ne w u 0 rest hva hxa]
        exact ih hw_rest hu_rest
    · have hba : min ((0 : ℝ) / w a) (u a) = 0 := by
        rw [zero_div, min_eq_left (hu a List.mem_cons_self)]
      by_cases hxa : x = a
      · subst hxa; rw [greedyKnapsackAlloc_cons_pos_self w u 0 rest hva, hba]
      · rw [greedyKnapsackAlloc_cons_pos_of_ne w u 0 rest hva hxa, hba, mul_zero, sub_zero]
        exact ih hw_rest hu_rest

private lemma greedyKnapsackAlloc_eq_zero_of_forall_nonpos {v w u : ι → ℝ} {B : ℝ}
    {L : List ι} (hnonpos : ∀ a ∈ L, v a ≤ 0) (x : ι) :
    greedyKnapsackAlloc v w u B L x = 0 := by
  induction L generalizing B with
  | nil => simp
  | cons a rest ih =>
    have hva : v a ≤ 0 := hnonpos a List.mem_cons_self
    by_cases hxa : x = a
    · subst hxa; exact greedyKnapsackAlloc_cons_nonpos_self w u B rest hva
    · rw [greedyKnapsackAlloc_cons_nonpos_of_ne w u B rest hva hxa]
      exact ih fun y hy ↦ hnonpos y (List.mem_cons_of_mem a hy)

private lemma exists_threshold_greedyKnapsackAlloc_list {v w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hw : ∀ a ∈ L, 0 < w a) (hu : ∀ a ∈ L, 0 ≤ u a) (hB : 0 ≤ B)
    (hsort : L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a)) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      (τ = 0 ∨ ∃ a ∈ L, 0 < v a ∧ τ = v a / w a) ∧
      τ * (B - (L.map (fun a ↦ w a * greedyKnapsackAlloc v w u B L a)).sum) = 0 ∧
      (∀ a ∈ L, τ < v a / w a → greedyKnapsackAlloc v w u B L a = u a) ∧
      (∀ a ∈ L, v a / w a < τ → greedyKnapsackAlloc v w u B L a = 0) := by
  induction L generalizing B with
  | nil =>
    refine ⟨0, le_rfl, Or.inl rfl, by simp, fun _ ha ↦ by simp at ha, fun _ ha ↦ by simp at ha⟩
  | cons a rest ih =>
    obtain ⟨ha_not, hrest_nodup⟩ := List.nodup_cons.mp hL
    obtain ⟨ha_ge, hrest_sort⟩ := List.pairwise_cons.mp hsort
    have hwa : 0 < w a := hw a List.mem_cons_self
    have hw_rest : ∀ y ∈ rest, 0 < w y := fun y hy ↦ hw y (List.mem_cons_of_mem a hy)
    have hu_rest : ∀ y ∈ rest, 0 ≤ u y := fun y hy ↦ hu y (List.mem_cons_of_mem a hy)
    rcases le_or_gt (v a) 0 with hva | hva
    · have hrest_nonpos : ∀ y ∈ rest, v y ≤ 0 := fun y hy ↦
        nonpos_of_mul_nonpos_left
          (by simpa [div_eq_mul_inv] using
            le_trans (ha_ge y hy) (div_nonpos_of_nonpos_of_nonneg hva hwa.le))
          (inv_pos.mpr (hw_rest y hy))
      have hall_zero : ∀ y, greedyKnapsackAlloc v w u B (a :: rest) y = 0 :=
        greedyKnapsackAlloc_eq_zero_of_forall_nonpos fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hva) (hrest_nonpos y)
      refine ⟨0, le_rfl, Or.inl rfl, by simp [hall_zero], ?_, fun y _ _ ↦ hall_zero y⟩
      intro y hy hlt
      rcases List.mem_cons.mp hy with rfl | hyrest
      · exact absurd hlt (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hva hwa.le))
      · exact absurd hlt (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
          (hrest_nonpos y hyrest) (hw_rest y hyrest).le))
    · set ba := min (B / w a) (u a)
      set B' := B - w a * ba
      have hB' : 0 ≤ B' := residual_budget_nonneg hwa.le hB
      by_cases hsplit : B / w a < u a
      · have hba_eq : ba = B / w a := min_eq_left hsplit.le
        have hB'_zero : B' = 0 := by
          dsimp [B']; rw [hba_eq, mul_div_cancel₀ B hwa.ne', sub_self]
        have hrest_zero : ∀ y ∈ rest, greedyKnapsackAlloc v w u B (a :: rest) y = 0 := by
          intro y hy
          rw [greedyKnapsackAlloc_cons_pos_of_ne w u B rest hva (fun h ↦ ha_not (h ▸ hy))]
          change greedyKnapsackAlloc v w u B' rest y = 0
          rw [hB'_zero]
          exact greedyKnapsackAlloc_zero_budget_eq_zero hw_rest hu_rest y
        have hsum_eq :
            (List.map (fun x ↦ w x * greedyKnapsackAlloc v w u B (a :: rest) x)
              (a :: rest)).sum = B := by
          rw [List.map_cons, List.sum_cons, greedyKnapsackAlloc_cons_pos_self w u B rest hva,
            List.map_congr_left (fun y hy ↦ by rw [hrest_zero y hy, mul_zero]),
            List.sum_map_zero, add_zero]
          change w a * ba = B
          rw [hba_eq, mul_div_cancel₀ B hwa.ne']
        refine ⟨v a / w a, div_nonneg hva.le hwa.le, Or.inr ⟨a, List.mem_cons_self, hva, rfl⟩,
          by rw [hsum_eq, sub_self, mul_zero], ?_, ?_⟩
        · intro y hy hlt
          rcases List.mem_cons.mp hy with rfl | hyrest
          · exact absurd hlt (lt_irrefl _)
          · exact absurd hlt (not_lt.mpr (ha_ge y hyrest))
        · intro y hy hlt
          rcases List.mem_cons.mp hy with rfl | hyrest
          · exact absurd hlt (lt_irrefl _)
          · exact hrest_zero y hyrest
      · push Not at hsplit
        have hba_eq : ba = u a := min_eq_right hsplit
        obtain ⟨τ, hτ0, hτsrc, hτslack, hτhi, hτlo⟩ :=
          ih hrest_nodup hw_rest hu_rest hB' hrest_sort
        have hτ_le : τ ≤ v a / w a := by
          rcases hτsrc with rfl | ⟨y, hy, _, rfl⟩
          · exact div_nonneg hva.le hwa.le
          · exact ha_ge y hy
        have hslack' :
            τ * (B - (List.map (fun x ↦ w x * greedyKnapsackAlloc v w u B (a :: rest) x)
              (a :: rest)).sum) = 0 := by
          rw [List.map_cons, List.sum_cons, greedyKnapsackAlloc_cons_pos_self w u B rest hva,
            map_greedyKnapsackAlloc_cons_pos_tail v w u B hva ha_not (fun x c ↦ w x * c)]
          simpa [B', ba, sub_sub] using hτslack
        refine ⟨τ, hτ0, ?_, hslack', ?_, ?_⟩
        · exact hτsrc.elim Or.inl fun ⟨y, hy, hyv, hyeq⟩ ↦
            Or.inr ⟨y, List.mem_cons_of_mem a hy, hyv, hyeq⟩
        · intro y hy hlt
          rcases List.mem_cons.mp hy with rfl | hyrest
          · rw [greedyKnapsackAlloc_cons_pos_self w u B rest hva]; exact hba_eq
          · rw [greedyKnapsackAlloc_cons_pos_of_ne w u B rest hva (fun h ↦ ha_not (h ▸ hyrest))]
            exact hτhi y hyrest hlt
        · intro y hy hlt
          rcases List.mem_cons.mp hy with rfl | hyrest
          · exact absurd hlt (not_lt.mpr hτ_le)
          · rw [greedyKnapsackAlloc_cons_pos_of_ne w u B rest hva (fun h ↦ ha_not (h ▸ hyrest))]
            exact hτlo y hyrest hlt

/-- Critical-threshold complementary slackness for `greedyKnapsackAlloc`: when `L` is a
duplicate-free enumeration of `s` sorted by nonincreasing value-to-weight density
`v a / w a`, there exists a shadow threshold `τ ≥ 0` (either `0` or the density `v a / w a` of
some positive-value item `a ∈ s`) satisfying budget complementary slackness and strict-ratio
saturation/zeroing on `s`. -/
theorem exists_threshold_greedyKnapsackAlloc {s : Finset ι} {v w u : ι → ℝ} {B : ℝ}
    {L : List ι} (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hw : ∀ a ∈ s, 0 < w a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B)
    (hsort : L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a)) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      (τ = 0 ∨ ∃ a ∈ s, 0 < v a ∧ τ = v a / w a) ∧
      τ * (B - ∑ a ∈ s, w a * greedyKnapsackAlloc v w u B L a) = 0 ∧
      (∀ a ∈ s, τ < v a / w a → greedyKnapsackAlloc v w u B L a = u a) ∧
      (∀ a ∈ s, v a / w a < τ → greedyKnapsackAlloc v w u B L a = 0) := by
  obtain ⟨τ, hτ0, hτsrc, hslack, hhi, hlo⟩ := exists_threshold_greedyKnapsackAlloc_list
    hL (fun a ha ↦ hw a ((hs a).mp ha)) (fun a ha ↦ hu a ((hs a).mp ha)) hB hsort
  refine ⟨τ, hτ0, ?_, ?_, ?_, ?_⟩
  · rcases hτsrc with rfl | ⟨a, ha, hva, hτa⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, (hs a).mp ha, hva, hτa⟩
  · rwa [finset_sum_eq_list_map_sum hL hs]
  · intro a ha hlt
    exact hhi a ((hs a).mpr ha) hlt
  · intro a ha hlt
    exact hlo a ((hs a).mpr ha) hlt

/-- Dantzig Greedy Optimality Theorem: for any duplicate-free enumeration `L` of `s` sorted in
nonincreasing order of value-to-weight density `v a / w a`, the value-guarded greedy allocation
`greedyKnapsackAlloc v w u B L` maximizes `∑ a ∈ s, v a * b' a` over all bounded fractional
knapsack feasible allocations `b'`. -/
theorem sum_mul_le_greedyKnapsackAlloc {s : Finset ι} {v w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hw : ∀ a ∈ s, 0 < w a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B)
    (hsort : L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a))
    {b' : ι → ℝ} (hb' : IsFracKnapsackFeasible s w u B b') :
    ∑ a ∈ s, v a * b' a ≤ ∑ a ∈ s, v a * greedyKnapsackAlloc v w u B L a := by
  set b := greedyKnapsackAlloc v w u B L
  obtain ⟨τ, hτ0, _, hslack, hhi, hlo⟩ :=
    exists_threshold_greedyKnapsackAlloc hL hs hw hu hB hsort
  have hterm : ∀ a ∈ s, 0 ≤ (v a - τ * w a) * (b a - b' a) := by
    intro a ha
    have hwa : 0 < w a := hw a ha
    rcases lt_trichotomy (v a / w a) τ with hlt | heq | hgt
    · have hneg : v a - τ * w a ≤ 0 :=
        sub_nonpos.mpr ((div_lt_iff₀ hwa).mp hlt |>.le)
      have hb0 : b a = 0 := hlo a ha hlt
      have hdiff : b a - b' a ≤ 0 := by rw [hb0]; linarith [hb'.nonneg ha]
      exact mul_nonneg_of_nonpos_of_nonpos hneg hdiff
    · have hzero : v a - τ * w a = 0 := by
        rw [← heq, div_mul_cancel₀ (v a) hwa.ne', sub_self]
      rw [hzero, zero_mul]
    · have hpos : 0 ≤ v a - τ * w a :=
        sub_nonneg.mpr ((lt_div_iff₀ hwa).mp hgt |>.le)
      have hbu : b a = u a := hhi a ha hgt
      have hdiff : 0 ≤ b a - b' a := by rw [hbu]; linarith [hb'.le_cap ha]
      exact mul_nonneg hpos hdiff
  have hsum_term : 0 ≤ ∑ a ∈ s, (v a - τ * w a) * (b a - b' a) := Finset.sum_nonneg hterm
  have hid :
      ∑ a ∈ s, v a * b a - ∑ a ∈ s, v a * b' a =
        ∑ a ∈ s, (v a - τ * w a) * (b a - b' a) +
          (τ * (B - ∑ a ∈ s, w a * b' a) - τ * (B - ∑ a ∈ s, w a * b a)) := by
    simp only [sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hbudget : 0 ≤ τ * (B - ∑ a ∈ s, w a * b' a) :=
    mul_nonneg hτ0 (sub_nonneg.mpr hb'.budget_le)
  linarith [hid, hsum_term, hslack, hbudget]

end GreedyKnapsackAlloc

/-! ### Unit-weight and nonnegative-value corollary -/

section UnitWeightCorollary

variable {ι : Type*}

/-- Feasibility of unit-weight `greedyBudgetAlloc`: for any duplicate-free enumeration `L` of `s`
with nonnegative capacities and budget, `greedyBudgetAlloc (fun _ ↦ 1) u B L` is feasible. -/
theorem greedyBudgetAlloc_unit_feasible {s : Finset ι} {u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B) :
    IsFracKnapsackFeasible s (fun _ ↦ 1) u B (greedyBudgetAlloc (fun _ ↦ 1) u B L) :=
  greedyBudgetAlloc_feasible hL hs (fun _ _ ↦ zero_lt_one) hu hB

private lemma sum_mul_greedyBudgetAlloc_eq_knapsack_list {v w u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hv : ∀ a ∈ L, 0 ≤ v a) (hw : ∀ a ∈ L, 0 < w a)
    (hsort : L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a)) :
    (L.map (fun a ↦ v a * greedyBudgetAlloc w u B L a)).sum =
      (L.map (fun a ↦ v a * greedyKnapsackAlloc v w u B L a)).sum := by
  induction L generalizing B with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha_not, hrest_nodup⟩ := List.nodup_cons.mp hL
    obtain ⟨ha_ge, hrest_sort⟩ := List.pairwise_cons.mp hsort
    have hva : 0 ≤ v a := hv a List.mem_cons_self
    have hv_rest : ∀ y ∈ rest, 0 ≤ v y := fun y hy ↦ hv y (List.mem_cons_of_mem a hy)
    have hw_rest : ∀ y ∈ rest, 0 < w y := fun y hy ↦ hw y (List.mem_cons_of_mem a hy)
    rcases eq_or_lt_of_le hva with hva0 | hvapos
    · have hzero : ∀ y ∈ a :: rest, v y = 0 := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyrest
        · exact hva0.symm
        · have hy_div : v y / w y ≤ 0 := by simpa [← hva0] using ha_ge y hyrest
          exact le_antisymm
            (nonpos_of_mul_nonpos_left (by simpa [div_eq_mul_inv] using hy_div)
              (inv_pos.mpr (hw_rest y hyrest)))
            (hv_rest y hyrest)
      have hmap0 : ∀ g : ι → ℝ,
          List.map (fun x ↦ v x * g x) (a :: rest) = List.map (fun _ ↦ (0 : ℝ)) (a :: rest) :=
        fun g ↦ List.map_congr_left fun y hy ↦ by rw [hzero y hy, zero_mul]
      rw [hmap0 _, hmap0 _]
    · rw [List.map_cons, List.sum_cons, greedyBudgetAlloc_cons_self,
        map_greedyBudgetAlloc_cons_tail w u B ha_not (fun x c ↦ v x * c),
        ih hrest_nodup hv_rest hw_rest hrest_sort, List.map_cons, List.sum_cons,
        greedyKnapsackAlloc_cons_pos_self w u B rest hvapos,
        map_greedyKnapsackAlloc_cons_pos_tail v w u B hvapos ha_not (fun x c ↦ v x * c)]

/-- When all item profits on `s` are nonnegative and `L` is sorted by nonincreasing density
`v a / w a`, the unguarded scan `greedyBudgetAlloc` achieves the same objective value as
`greedyKnapsackAlloc`. -/
theorem sum_mul_greedyBudgetAlloc_eq_greedyKnapsackAlloc {s : Finset ι} {v w u : ι → ℝ}
    {B : ℝ} {L : List ι} (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hv : ∀ a ∈ s, 0 ≤ v a) (hw : ∀ a ∈ s, 0 < w a)
    (hsort : L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a)) :
    ∑ a ∈ s, v a * greedyBudgetAlloc w u B L a =
      ∑ a ∈ s, v a * greedyKnapsackAlloc v w u B L a := by
  rw [finset_sum_eq_list_map_sum hL hs, finset_sum_eq_list_map_sum hL hs]
  exact sum_mul_greedyBudgetAlloc_eq_knapsack_list hL
    (fun a ha ↦ hv a ((hs a).mp ha))
    (fun a ha ↦ hw a ((hs a).mp ha))
    hsort

/-- Unit-weight / nonnegative-value optimality of `greedyBudgetAlloc`: when `w ≡ 1`,
`∀ a ∈ s, 0 ≤ v a`, `∀ a ∈ s, 0 ≤ u a`, `0 ≤ B`, and `L` is a duplicate-free enumeration of `s`
sorted by nonincreasing profit `v b ≤ v a`, `greedyBudgetAlloc (fun _ ↦ 1) u B L` maximizes
`∑ a ∈ s, v a * b' a` over all unit-weight feasible allocations `b'`. -/
theorem sum_mul_le_greedyBudgetAlloc {s : Finset ι} {v u : ι → ℝ} {B : ℝ} {L : List ι}
    (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hv : ∀ a ∈ s, 0 ≤ v a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B)
    (hsort : L.Pairwise (fun a b ↦ v b ≤ v a))
    {b' : ι → ℝ} (hb' : IsFracKnapsackFeasible s (fun _ ↦ 1) u B b') :
    ∑ a ∈ s, v a * b' a ≤ ∑ a ∈ s, v a * greedyBudgetAlloc (fun _ ↦ 1) u B L a := by
  have hsort' : L.Pairwise (fun a b ↦ v b / 1 ≤ v a / 1) := by
    simpa only [div_one] using hsort
  rw [sum_mul_greedyBudgetAlloc_eq_greedyKnapsackAlloc hL hs hv (fun _ _ ↦ zero_lt_one) hsort']
  exact sum_mul_le_greedyKnapsackAlloc hL hs (fun _ _ ↦ zero_lt_one) hu hB hsort' hb'

end UnitWeightCorollary

/-! ### Canonical sorted greedy operator and `BoxMinCost` bridge -/

section CanonicalAndBoxBridge

variable {ι : Type*}

/-- Canonical index enumeration of `s : Finset ι` sorted by nonincreasing value-to-weight density
`v a / w a` via `List.mergeSort`. -/
@[expose]
noncomputable def knapsackSortedList (s : Finset ι) (v w : ι → ℝ) : List ι :=
  s.toList.mergeSort (fun a b ↦ @decide (v b / w b ≤ v a / w a) (Classical.propDecidable _))

/-- Definitional unfolding lemma for `knapsackSortedList`. -/
theorem knapsackSortedList_def (s : Finset ι) (v w : ι → ℝ) :
    knapsackSortedList s v w =
      s.toList.mergeSort
        (fun a b ↦ @decide (v b / w b ≤ v a / w a) (Classical.propDecidable _)) := rfl

/-- `knapsackSortedList s v w` is a permutation of `s.toList`. -/
theorem knapsackSortedList_perm (s : Finset ι) (v w : ι → ℝ) :
    (knapsackSortedList s v w).Perm s.toList :=
  List.mergeSort_perm _ _

/-- `knapsackSortedList s v w` is duplicate-free. -/
theorem knapsackSortedList_nodup (s : Finset ι) (v w : ι → ℝ) :
    (knapsackSortedList s v w).Nodup :=
  (knapsackSortedList_perm s v w).nodup_iff.mpr s.nodup_toList

/-- Membership characterization of `knapsackSortedList s v w`. -/
@[simp]
theorem mem_knapsackSortedList {s : Finset ι} {v w : ι → ℝ} {a : ι} :
    a ∈ knapsackSortedList s v w ↔ a ∈ s :=
  (knapsackSortedList_perm s v w).mem_iff.trans Finset.mem_toList

/-- `knapsackSortedList s v w` is pairwise sorted in nonincreasing order of `v a / w a`. -/
theorem pairwise_knapsackSortedList (s : Finset ι) (v w : ι → ℝ) :
    (knapsackSortedList s v w).Pairwise (fun a b ↦ v b / w b ≤ v a / w a) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun a b ↦ @decide (v b / w b ≤ v a / w a) (Classical.propDecidable _))
    (fun _ _ _ hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (v b / w b) (v a / w a))
    s.toList
  exact h.imp fun {a b} hab ↦ by simpa [decide_eq_true_eq] using hab

/-- Canonical bounded fractional knapsack solution over `s : Finset ι`, constructed by running
the value-guarded greedy scan `greedyKnapsackAlloc` along `knapsackSortedList s v w`. -/
@[expose]
noncomputable def greedyFractionalKnapsack (s : Finset ι) (v w u : ι → ℝ) (B : ℝ) : ι → ℝ :=
  greedyKnapsackAlloc v w u B (knapsackSortedList s v w)

/-- Definitional unfolding lemma for `greedyFractionalKnapsack`. -/
theorem greedyFractionalKnapsack_def (s : Finset ι) (v w u : ι → ℝ) (B : ℝ) :
    greedyFractionalKnapsack s v w u B =
      greedyKnapsackAlloc v w u B (knapsackSortedList s v w) := rfl

/-- Items outside `s` receive zero allocation under `greedyFractionalKnapsack`. -/
theorem greedyFractionalKnapsack_eq_zero_of_notMem {s : Finset ι} {v w u : ι → ℝ} {B : ℝ}
    {a : ι} (ha : a ∉ s) : greedyFractionalKnapsack s v w u B a = 0 :=
  greedyKnapsackAlloc_eq_zero_of_notMem fun hmem ↦ ha (mem_knapsackSortedList.mp hmem)

/-- Feasibility of `greedyFractionalKnapsack` under positive weights, nonnegative capacities, and
nonnegative budget. -/
theorem greedyFractionalKnapsack_feasible {s : Finset ι} {v w u : ι → ℝ} {B : ℝ}
    (hw : ∀ a ∈ s, 0 < w a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B) :
    IsFracKnapsackFeasible s w u B (greedyFractionalKnapsack s v w u B) :=
  greedyKnapsackAlloc_feasible (knapsackSortedList_nodup s v w)
    (fun _ ↦ mem_knapsackSortedList) hw hu hB

/-- Global optimality of `greedyFractionalKnapsack`: for positive weights, nonnegative capacities,
and nonnegative budget, `greedyFractionalKnapsack s v w u B` maximizes `∑ a ∈ s, v a * b' a` over
all feasible allocations `b'`. -/
theorem sum_mul_le_greedyFractionalKnapsack {s : Finset ι} {v w u : ι → ℝ} {B : ℝ}
    (hw : ∀ a ∈ s, 0 < w a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B)
    {b' : ι → ℝ} (hb' : IsFracKnapsackFeasible s w u B b') :
    ∑ a ∈ s, v a * b' a ≤ ∑ a ∈ s, v a * greedyFractionalKnapsack s v w u B a :=
  sum_mul_le_greedyKnapsackAlloc (knapsackSortedList_nodup s v w)
    (fun _ ↦ mem_knapsackSortedList) hw hu hB (pairwise_knapsackSortedList s v w) hb'

/-- Duality bridge to `BoxMinCost`: under nonnegative profits `0 ≤ v a`, nonnegative capacities
`0 ≤ u a`, and `0 ≤ B`, the greedy unit-weight knapsack profit equals
`- boxMinCost s (fun a ↦ -v a) u (min B (∑ a ∈ s, u a))`. -/
theorem sum_mul_greedyBudgetAlloc_eq_neg_boxMinCost {s : Finset ι} {v u : ι → ℝ} {B : ℝ}
    {L : List ι} (hL : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hv : ∀ a ∈ s, 0 ≤ v a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B)
    (hsort : L.Pairwise (fun a b ↦ v b ≤ v a)) :
    ∑ a ∈ s, v a * greedyBudgetAlloc (fun _ ↦ 1) u B L a =
      - boxMinCost s (fun a ↦ -v a) u (min B (∑ a ∈ s, u a)) := by
  set b := greedyBudgetAlloc (fun _ ↦ 1) u B L
  set o := min B (∑ a ∈ s, u a)
  have hb_feas : IsFracKnapsackFeasible s (fun _ ↦ 1) u B b :=
    greedyBudgetAlloc_unit_feasible hL hs hu hB
  have hb_sum : ∑ a ∈ s, b a = o := by
    simpa only [one_mul] using
      greedyBudgetAlloc_sum_eq_min hL hs (fun _ _ ↦ zero_lt_one) hu hB
  have hb_box : IsBoxSumFeasible s u o b :=
    (isBoxSumFeasible_iff s u o b).mpr ⟨fun a ha ↦ ⟨hb_feas.nonneg ha, hb_feas.le_cap ha⟩, hb_sum⟩
  have hle : ∑ a ∈ s, v a * b a ≤ - boxMinCost s (fun a ↦ -v a) u o := by
    have hweak := boxMinCost_le_sum_mul (c := fun a ↦ -v a) hb_box
    have hneg : ∑ a ∈ s, (-v a) * b a = - ∑ a ∈ s, v a * b a := by
      simp [neg_mul, Finset.sum_neg_distrib]
    linarith
  have ho0 : 0 ≤ o := le_min hB (Finset.sum_nonneg hu)
  have ho1 : o ≤ ∑ a ∈ s, u a := min_le_right _ _
  obtain ⟨φ, hφ_box, hφ_cost⟩ :=
    exists_isBoxSumFeasible_cost_eq_boxMinCost (c := fun a ↦ -v a) hu ho0 ho1
  have hφ_feas : IsFracKnapsackFeasible s (fun _ ↦ 1) u B φ :=
    (isFracKnapsackFeasible_unit_iff s u B φ).mpr
      ⟨fun a ha ↦ ⟨hφ_box.nonneg ha, hφ_box.le_cap ha⟩,
        hφ_box.sum_eq.symm ▸ min_le_left _ _⟩
  have hge : - boxMinCost s (fun a ↦ -v a) u o ≤ ∑ a ∈ s, v a * b a := by
    have hopt := sum_mul_le_greedyBudgetAlloc hL hs hv hu hB hsort hφ_feas
    have hneg : ∑ a ∈ s, (-v a) * φ a = - ∑ a ∈ s, v a * φ a := by
      simp [neg_mul, Finset.sum_neg_distrib]
    linarith
  exact le_antisymm hle hge

/-- Canonical-operator specialization of `sum_mul_greedyBudgetAlloc_eq_neg_boxMinCost`. -/
theorem sum_mul_greedyFractionalKnapsack_unit_eq_neg_boxMinCost {s : Finset ι} {v u : ι → ℝ}
    {B : ℝ} (hv : ∀ a ∈ s, 0 ≤ v a) (hu : ∀ a ∈ s, 0 ≤ u a) (hB : 0 ≤ B) :
    ∑ a ∈ s, v a * greedyFractionalKnapsack s v (fun _ ↦ 1) u B a =
      - boxMinCost s (fun a ↦ -v a) u (min B (∑ a ∈ s, u a)) := by
  have hsort : (knapsackSortedList s v (fun _ ↦ 1)).Pairwise (fun a b ↦ v b ≤ v a) := by
    simpa only [div_one] using pairwise_knapsackSortedList s v (fun _ ↦ 1)
  have heq := sum_mul_greedyBudgetAlloc_eq_greedyKnapsackAlloc (u := u) (B := B)
    (knapsackSortedList_nodup s v (fun _ ↦ 1))
    (fun _ ↦ mem_knapsackSortedList)
    hv (fun _ _ ↦ zero_lt_one) (pairwise_knapsackSortedList s v (fun _ ↦ 1))
  rw [greedyFractionalKnapsack_def, ← heq]
  exact sum_mul_greedyBudgetAlloc_eq_neg_boxMinCost
    (knapsackSortedList_nodup s v (fun _ ↦ 1))
    (fun _ ↦ mem_knapsackSortedList) hv hu hB hsort

end CanonicalAndBoxBridge

/-! ### Concrete `Fin 3` / `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 3` split-item witness with profits `(12, 10, 6)`, weights `(2, 5, 6)`, unit
capacities `(1, 1, 1)`, and budget `5`: the greedy solution allocates `(1, 3/5, 0)` with total
profit `18`, strictly outperforming every feasible `{0, u a}` corner allocation (which achieves at
most `12 < 18`). -/
private theorem fracKnapsack_fin3_witness :
    let v : Fin 3 → ℝ := ![12, 10, 6]
    let w : Fin 3 → ℝ := ![2, 5, 6]
    let u : Fin 3 → ℝ := ![1, 1, 1]
    let bStar : Fin 3 → ℝ := greedyFractionalKnapsack Finset.univ v w u 5
    IsFracKnapsackFeasible Finset.univ w u 5 bStar ∧
      ∑ i : Fin 3, v i * bStar i = 18 ∧
      greedyKnapsackAlloc v w u 5 [0, 1, 2] 0 = 1 ∧
      greedyKnapsackAlloc v w u 5 [0, 1, 2] 1 = 3 / 5 ∧
      greedyKnapsackAlloc v w u 5 [0, 1, 2] 2 = 0 ∧
      ∀ b : Fin 3 → ℝ, IsFracKnapsackFeasible Finset.univ w u 5 b →
        (∀ i : Fin 3, b i = 0 ∨ b i = u i) →
        ∑ i : Fin 3, v i * b i ≤ 12 ∧
          ∑ i : Fin 3, v i * b i < ∑ i : Fin 3, v i * bStar i := by
  intro v w u bStar
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 < w i := fun i _ ↦ by
    fin_cases i <;> norm_num [w]
  have hu : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u i := fun i _ ↦ by
    fin_cases i <;> norm_num [u]
  have hfeas : IsFracKnapsackFeasible Finset.univ w u 5 bStar :=
    greedyFractionalKnapsack_feasible hw hu (by norm_num)
  let L : List (Fin 3) := [0, 1, 2]
  have hs : ∀ i, i ∈ L ↔ i ∈ (Finset.univ : Finset (Fin 3)) := fun i ↦ by
    fin_cases i <;> simp [L]
  have hsort : L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a) := by
    simp only [L, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num [v, w]
  have hv0 : (0 : ℝ) < v 0 := by norm_num [v]
  have hv1 : (0 : ℝ) < v 1 := by norm_num [v]
  have hv2 : (0 : ℝ) < v 2 := by norm_num [v]
  have hb0 : greedyKnapsackAlloc v w u 5 L 0 = 1 := by
    rw [greedyKnapsackAlloc_cons_pos_self w u 5 [1, 2] hv0]; norm_num [w, u]
  have hb1 : greedyKnapsackAlloc v w u 5 L 1 = 3 / 5 := by
    rw [greedyKnapsackAlloc_cons_pos_of_ne w u 5 [1, 2] hv0 (by decide),
      show (5 : ℝ) - w 0 * min (5 / w 0) (u 0) = 3 by norm_num [w, u],
      greedyKnapsackAlloc_cons_pos_self w u 3 [2] hv1]
    norm_num [w, u]
  have hb2 : greedyKnapsackAlloc v w u 5 L 2 = 0 := by
    rw [greedyKnapsackAlloc_cons_pos_of_ne w u 5 [1, 2] hv0 (by decide),
      show (5 : ℝ) - w 0 * min (5 / w 0) (u 0) = 3 by norm_num [w, u],
      greedyKnapsackAlloc_cons_pos_of_ne w u 3 [2] hv1 (by decide),
      show (3 : ℝ) - w 1 * min (3 / w 1) (u 1) = 0 by norm_num [w, u],
      greedyKnapsackAlloc_cons_pos_self w u 0 [] hv2]
    norm_num [w, u]
  have hLsum : ∑ i : Fin 3, v i * greedyKnapsackAlloc v w u 5 L i = 18 := by
    rw [Fin.sum_univ_three, hb0, hb1, hb2]; norm_num [v]
  have hLfeas : IsFracKnapsackFeasible Finset.univ w u 5 (greedyKnapsackAlloc v w u 5 L) :=
    greedyKnapsackAlloc_feasible (by decide) hs hw hu (by norm_num)
  have hbStar_val : ∑ i : Fin 3, v i * bStar i = 18 := by
    have h1 := sum_mul_le_greedyFractionalKnapsack (v := v) hw hu (by norm_num) hLfeas
    have h2 := sum_mul_le_greedyKnapsackAlloc (by decide) hs hw hu (by norm_num) hsort hfeas
    linarith [hLsum]
  refine ⟨hfeas, hbStar_val, hb0, hb1, hb2, fun b hb hcorner ↦ ?_⟩
  have hwt : 2 * b 0 + 5 * b 1 + 6 * b 2 ≤ 5 := by
    have hble := hb.budget_le; rw [Fin.sum_univ_three] at hble; simpa [w] using hble
  have hobj : ∑ i : Fin 3, v i * b i = 12 * b 0 + 10 * b 1 + 6 * b 2 := by
    rw [Fin.sum_univ_three]; simp [v]
  have hle12 : ∑ i : Fin 3, v i * b i ≤ 12 := by
    rcases by simpa [u] using hcorner 0 with h0 | h0 <;>
      rcases by simpa [u] using hcorner 1 with h1 | h1 <;>
      rcases by simpa [u] using hcorner 2 with h2 | h2 <;>
      simp only [hobj, h0, h1, h2] at hwt ⊢ <;> linarith
  exact ⟨hle12, by linarith [hbStar_val]⟩

/-- Suboptimality witness for non-descending item order: on `Fin 2` with profits `(1, 6)`,
weights `(1, 2)`, capacities `(2, 2)`, and budget `2`, scanning in ascending density order `[0, 1]`
produces `(2, 0)` with profit `2`, strictly less than the descending-order optimum `6`. -/
private theorem fracKnapsack_wrongOrder_witness :
    let v : Fin 2 → ℝ := ![1, 6]
    let w : Fin 2 → ℝ := ![1, 2]
    let u : Fin 2 → ℝ := ![2, 2]
    let bAsc : Fin 2 → ℝ := greedyKnapsackAlloc v w u 2 [0, 1]
    IsFracKnapsackFeasible Finset.univ w u 2 bAsc ∧
      bAsc 0 = 2 ∧
      bAsc 1 = 0 ∧
      ∑ i : Fin 2, v i * bAsc i = 2 ∧
      ∑ i : Fin 2, v i * greedyFractionalKnapsack Finset.univ v w u 2 i = 6 ∧
      ∑ i : Fin 2, v i * bAsc i <
        ∑ i : Fin 2, v i * greedyFractionalKnapsack Finset.univ v w u 2 i := by
  intro v w u bAsc
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i := fun i _ ↦ by
    fin_cases i <;> norm_num [w]
  have hu : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ u i := fun i _ ↦ by
    fin_cases i <;> norm_num [u]
  have hsAsc : ∀ i, i ∈ ([0, 1] : List (Fin 2)) ↔ i ∈ (Finset.univ : Finset (Fin 2)) :=
    fun i ↦ by fin_cases i <;> simp
  have hfeas : IsFracKnapsackFeasible Finset.univ w u 2 bAsc :=
    greedyKnapsackAlloc_feasible (by decide) hsAsc hw hu (by norm_num)
  have hv0 : (0 : ℝ) < v 0 := by norm_num [v]
  have hv1 : (0 : ℝ) < v 1 := by norm_num [v]
  have ha0 : bAsc 0 = 2 := by
    dsimp [bAsc]; rw [greedyKnapsackAlloc_cons_pos_self w u 2 [1] hv0]; norm_num [w, u]
  have ha1 : bAsc 1 = 0 := by
    dsimp [bAsc]
    rw [greedyKnapsackAlloc_cons_pos_of_ne w u 2 [1] hv0 (by decide),
      show (2 : ℝ) - w 0 * min (2 / w 0) (u 0) = 0 by norm_num [w, u],
      greedyKnapsackAlloc_cons_pos_self w u 0 [] hv1]
    norm_num [w, u]
  have hAscSum : ∑ i : Fin 2, v i * bAsc i = 2 := by
    rw [Fin.sum_univ_two, ha0, ha1]; norm_num [v]
  let bDesc : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hDescFeas : IsFracKnapsackFeasible Finset.univ w u 2 bDesc :=
    ⟨fun i _ ↦ by fin_cases i <;> norm_num [bDesc, u],
      by rw [Fin.sum_univ_two]; norm_num [bDesc, w]⟩
  have hDescSum : ∑ i : Fin 2, v i * bDesc i = 6 := by
    rw [Fin.sum_univ_two]; norm_num [bDesc, v]
  have hopt_ge := sum_mul_le_greedyFractionalKnapsack (v := v) hw hu (by norm_num) hDescFeas
  have hopt_feas : IsFracKnapsackFeasible Finset.univ w u 2
      (greedyFractionalKnapsack Finset.univ v w u 2) :=
    greedyFractionalKnapsack_feasible hw hu (by norm_num)
  have hopt_le : ∑ i : Fin 2, v i * greedyFractionalKnapsack Finset.univ v w u 2 i ≤ 6 := by
    have hbud := hopt_feas.budget_le
    have h0_nn := hopt_feas.nonneg (Finset.mem_univ (0 : Fin 2))
    rw [Fin.sum_univ_two] at hbud ⊢
    simp only [v, w, Matrix.cons_val_zero, Matrix.cons_val_one] at hbud ⊢
    linarith
  have hopt_eq : ∑ i : Fin 2, v i * greedyFractionalKnapsack Finset.univ v w u 2 i = 6 :=
    le_antisymm hopt_le (hDescSum ▸ hopt_ge)
  exact ⟨hfeas, ha0, ha1, hAscSum, hopt_eq, by linarith⟩

/-- Sharpness witness for the nonnegative-profit hypothesis in `sum_mul_le_greedyBudgetAlloc`: on
`Fin 2` with profits `(5, -1)`, unit weights `(1, 1)`, capacities `(1, 2)`, and budget `2`, even
in the sorted order `[0, 1]`, the unguarded `greedyBudgetAlloc` allocates `(1, 1)` with profit `4`,
whereas `greedyKnapsackAlloc` skips item `1` to allocate `(1, 0)` and achieves the global optimum
`5`. -/
private theorem greedyBudgetAlloc_negProfit_witness :
    let v : Fin 2 → ℝ := ![5, -1]
    let w : Fin 2 → ℝ := ![1, 1]
    let u : Fin 2 → ℝ := ![1, 2]
    let L : List (Fin 2) := [0, 1]
    L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a) ∧
      IsFracKnapsackFeasible Finset.univ w u 2 (greedyBudgetAlloc w u 2 L) ∧
      greedyBudgetAlloc w u 2 L 0 = 1 ∧
      greedyBudgetAlloc w u 2 L 1 = 1 ∧
      ∑ i : Fin 2, v i * greedyBudgetAlloc w u 2 L i = 4 ∧
      greedyKnapsackAlloc v w u 2 L 0 = 1 ∧
      greedyKnapsackAlloc v w u 2 L 1 = 0 ∧
      ∑ i : Fin 2, v i * greedyKnapsackAlloc v w u 2 L i = 5 ∧
      (∀ b' : Fin 2 → ℝ, IsFracKnapsackFeasible Finset.univ w u 2 b' →
        ∑ i : Fin 2, v i * b' i ≤ 5) ∧
      ∑ i : Fin 2, v i * greedyBudgetAlloc w u 2 L i <
        ∑ i : Fin 2, v i * greedyKnapsackAlloc v w u 2 L i := by
  intro v w u L
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i := fun i _ ↦ by
    fin_cases i <;> norm_num [w]
  have hu : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ u i := fun i _ ↦ by
    fin_cases i <;> norm_num [u]
  have hs : ∀ i, i ∈ L ↔ i ∈ (Finset.univ : Finset (Fin 2)) := fun i ↦ by
    fin_cases i <;> simp [L]
  have hsort : L.Pairwise (fun a b ↦ v b / w b ≤ v a / w a) := by
    simp only [L, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true]
    norm_num [v, w]
  have hfeas : IsFracKnapsackFeasible Finset.univ w u 2 (greedyBudgetAlloc w u 2 L) :=
    greedyBudgetAlloc_feasible (by decide) hs hw hu (by norm_num)
  have hb0 : greedyBudgetAlloc w u 2 L 0 = 1 := by
    dsimp [L]; rw [greedyBudgetAlloc_cons_self]; norm_num [w, u]
  have hb1 : greedyBudgetAlloc w u 2 L 1 = 1 := by
    dsimp [L]
    rw [greedyBudgetAlloc_cons_of_ne [1] (by decide),
      show (2 : ℝ) - w 0 * min (2 / w 0) (u 0) = 1 by norm_num [w, u], greedyBudgetAlloc_cons_self]
    norm_num [w, u]
  have hv0 : (0 : ℝ) < v 0 := by norm_num [v]
  have hv1 : v 1 ≤ 0 := by norm_num [v]
  have hk0 : greedyKnapsackAlloc v w u 2 L 0 = 1 := by
    dsimp [L]; rw [greedyKnapsackAlloc_cons_pos_self w u 2 [1] hv0]; norm_num [w, u]
  have hk1 : greedyKnapsackAlloc v w u 2 L 1 = 0 := by
    dsimp [L]
    rw [greedyKnapsackAlloc_cons_pos_of_ne w u 2 [1] hv0 (by decide),
      show (2 : ℝ) - w 0 * min (2 / w 0) (u 0) = 1 by norm_num [w, u],
      greedyKnapsackAlloc_cons_nonpos_self w u 1 [] hv1]
  have hBsum : ∑ i : Fin 2, v i * greedyBudgetAlloc w u 2 L i = 4 := by
    rw [Fin.sum_univ_two, hb0, hb1]; norm_num [v]
  have hKsum : ∑ i : Fin 2, v i * greedyKnapsackAlloc v w u 2 L i = 5 := by
    rw [Fin.sum_univ_two, hk0, hk1]; norm_num [v]
  have hglob : ∀ b' : Fin 2 → ℝ, IsFracKnapsackFeasible Finset.univ w u 2 b' →
      ∑ i : Fin 2, v i * b' i ≤ 5 := fun b' hb' ↦
    hKsum ▸ sum_mul_le_greedyKnapsackAlloc (by decide) hs hw hu (by norm_num) hsort hb'
  exact ⟨hsort, hfeas, hb0, hb1, hBsum, hk0, hk1, hKsum, hglob, by linarith⟩

end Witnesses

end PaperLib.Optimization
