module

public import PaperLib.Combinatorics.Enumerative.Delannoy

import Mathlib.Tactic.FieldSimp

/-!
# Order-`l` Schröder Paths and Super-Slope Delannoy Enumeration

This module formalizes order-`l` Schröder paths (Delannoy lattice paths from `(0, 0)` to `(n, m)`
using East `(1, 0)`, North `(0, 1)`, and North-East `(1, 1)` steps that never go below the line
`y = l * x`), enumerates them by the number `j` of East steps, and derives the total count under
standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.IsSuperSlopeDelannoy`: super-slope Delannoy prefix predicate.
- `PaperLib.Combinatorics.schroderOrderPaths`: finite set of order-`l` Schröder paths from
  `(0, 0)` to `(n, m)` having `j` East steps.
- `PaperLib.Combinatorics.schroderOrderTotalPaths`: finite set of all order-`l` Schröder paths
  from `(0, 0)` to `(n, m)`.

## Main results

- `PaperLib.Combinatorics.isSuperSlopeDelannoy_def`,
  `PaperLib.Combinatorics.instDecidableIsSuperSlopeDelannoy`,
  `PaperLib.Combinatorics.isSuperSlopeDelannoy_nil`,
  `PaperLib.Combinatorics.isSuperSlopeDelannoy_replicate_north`,
  `PaperLib.Combinatorics.isSuperSlopeDelannoy_append_singleton`: decidability and structural
  prefix laws for `PaperLib.Combinatorics.IsSuperSlopeDelannoy`.
- `PaperLib.Combinatorics.mem_schroderOrderPaths`,
  `PaperLib.Combinatorics.mem_schroderOrderTotalPaths`,
  `PaperLib.Combinatorics.schroderOrderPaths_eq_empty_of_lt`,
  `PaperLib.Combinatorics.schroderOrderPaths_eq_empty_of_slope_lt`,
  `PaperLib.Combinatorics.card_schroderOrderTotalPaths_eq_sum_card_schroderOrderPaths`,
  `PaperLib.Combinatorics.schroderOrderPaths_zero_left`,
  `PaperLib.Combinatorics.card_schroderOrderPaths_zero_left`: membership, vanishing conditions,
  East-step partition, and `n = 0` evaluation.
- `PaperLib.Combinatorics.card_schroderOrderPaths_recurrence`,
  `PaperLib.Combinatorics.card_schroderOrderPaths_one_left`: last-step decomposition recurrence and
  `n = 1` evaluation.
- `PaperLib.Combinatorics.mul_card_schroderOrderPaths`,
  `PaperLib.Combinatorics.dvd_schroderOrderPaths_num`,
  `PaperLib.Combinatorics.card_schroderOrderPaths_eq_div`,
  `PaperLib.Combinatorics.cast_card_schroderOrderPaths_eq_rat`,
  `PaperLib.Combinatorics.mul_card_schroderOrderTotalPaths`,
  `PaperLib.Combinatorics.cast_card_schroderOrderTotalPaths_eq_rat`: closed-form order-`l` Schröder
  enumeration formulas over `ℕ` and `ℚ`, plus concrete evaluation witnesses.

## References

- Sheng-Liang Yang and Mei-yang Jiang, *The m-Schröder paths and m-Schröder numbers*, Discrete
  Mathematics **344** (2020), no. 2, 112209, `doi:10.1016/j.disc.2020.112209`.
- Joseph Bonin, Louis Shapiro, and Rodica Simion, *Some q-analogues of the Schröder numbers arising
  from combinatorial statistics on lattice paths*, Journal of Statistical Planning and Inference
  **34** (1993), no. 1, 35–55, `doi:10.1016/0378-3758(93)90032-2`.
- Robert A. Sulanke, *Bijective recurrences concerning Schröder paths*, The Electronic Journal of
  Combinatorics **5** (1998), no. 1, `doi:10.37236/1385`.
- Richard P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  `ISBN 9780521560696`, `doi:10.1017/cbo9780511609589`.
- Richard P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, `ISBN 9781107075092`,
  `doi:10.1017/cbo9781139871495`.
* Jovan Mikić, *On a New Congruence in the Catalan Triangle*, arXiv:2503.05013 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-- A list of Delannoy steps satisfies the order-`l` super-slope condition if every prefix has
vertical displacement `#north + #northEast` at least `l` times its horizontal displacement
`#east + #northEast` (i.e., the path never drops below `y = l * x`). -/
def IsSuperSlopeDelannoy (l : ℕ) (p : List DelannoyStep) : Prop :=
  ∀ i ≤ p.length,
    l * ((p.take i).count .east + (p.take i).count .northEast) ≤
      (p.take i).count .north + (p.take i).count .northEast

/-- Definitional characterization of `PaperLib.Combinatorics.IsSuperSlopeDelannoy`. -/
theorem isSuperSlopeDelannoy_def (l : ℕ) (p : List DelannoyStep) :
    IsSuperSlopeDelannoy l p ↔
      ∀ i ≤ p.length,
        l * ((p.take i).count .east + (p.take i).count .northEast) ≤
          (p.take i).count .north + (p.take i).count .northEast :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsSuperSlopeDelannoy`. -/
instance instDecidableIsSuperSlopeDelannoy (l : ℕ) (p : List DelannoyStep) :
    Decidable (IsSuperSlopeDelannoy l p) :=
  decidable_of_iff
    (∀ i ≤ p.length,
      l * ((p.take i).count .east + (p.take i).count .northEast) ≤
        (p.take i).count .north + (p.take i).count .northEast)
    (isSuperSlopeDelannoy_def l p).symm

/-- The empty path satisfies `IsSuperSlopeDelannoy l` for every `l`. -/
@[simp]
theorem isSuperSlopeDelannoy_nil (l : ℕ) : IsSuperSlopeDelannoy l [] := by
  intro i hi
  have : i = 0 := Nat.eq_zero_of_le_zero hi
  subst this
  simp

/-- A path consisting solely of North steps satisfies `IsSuperSlopeDelannoy l` for every `l`. -/
@[simp]
theorem isSuperSlopeDelannoy_replicate_north (l m : ℕ) :
    IsSuperSlopeDelannoy l (List.replicate m .north) := by
  intro i _
  rw [List.take_replicate]
  simp [List.count_replicate]

/-- Appending a single step `s` to `q` preserves `IsSuperSlopeDelannoy l` if and only if `q`
satisfies `IsSuperSlopeDelannoy l` and the endpoint of `q ++ [s]` lies on or above `y = l * x`. -/
theorem isSuperSlopeDelannoy_append_singleton (l : ℕ) (q : List DelannoyStep)
    (s : DelannoyStep) :
    IsSuperSlopeDelannoy l (q ++ [s]) ↔
      IsSuperSlopeDelannoy l q ∧
        l * ((q ++ [s]).count .east + (q ++ [s]).count .northEast) ≤
          (q ++ [s]).count .north + (q ++ [s]).count .northEast := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : i ≤ (q ++ [s]).length := by simp; omega
      have htake : (q ++ [s]).take i = q.take i := List.take_append_of_le_length hi
      simpa [htake] using h i hi'
    · have hlen := h (q ++ [s]).length le_rfl
      rwa [List.take_length] at hlen
  · rintro ⟨hq, hend⟩ i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rwa [List.take_length]
    · have hi' : i ≤ q.length := by
        rw [List.length_append, List.length_singleton] at hlt
        omega
      have htake : (q ++ [s]).take i = q.take i := List.take_append_of_le_length hi'
      simpa [htake] using hq i hi'

/-- The finite set of order-`l` Schröder paths from `(0, 0)` to `(n, m)` having exactly `j` East
steps. -/
@[expose]
def schroderOrderPaths (n m j l : ℕ) : Finset (List DelannoyStep) :=
  (delannoyPaths m n).filter fun p ↦ IsSuperSlopeDelannoy l p ∧ p.count .east = j

/-- The finite set of all order-`l` Schröder paths from `(0, 0)` to `(n, m)`. -/
@[expose]
def schroderOrderTotalPaths (n m l : ℕ) : Finset (List DelannoyStep) :=
  (delannoyPaths m n).filter fun p ↦ IsSuperSlopeDelannoy l p

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.schroderOrderPaths`. -/
theorem schroderOrderPaths_def (n m j l : ℕ) :
    schroderOrderPaths n m j l =
      (delannoyPaths m n).filter fun p ↦ IsSuperSlopeDelannoy l p ∧ p.count .east = j :=
  rfl

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.schroderOrderTotalPaths`. -/
theorem schroderOrderTotalPaths_def (n m l : ℕ) :
    schroderOrderTotalPaths n m l =
      (delannoyPaths m n).filter fun p ↦ IsSuperSlopeDelannoy l p :=
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.schroderOrderPaths`. -/
@[simp, grind =]
theorem mem_schroderOrderPaths {n m j l : ℕ} {p : List DelannoyStep} :
    p ∈ schroderOrderPaths n m j l ↔
      p.count .north + p.count .northEast = m ∧
        p.count .east + p.count .northEast = n ∧
        IsSuperSlopeDelannoy l p ∧ p.count .east = j := by
  rw [schroderOrderPaths_def, Finset.mem_filter, mem_delannoyPaths, and_assoc]

/-- Membership characterization for `PaperLib.Combinatorics.schroderOrderTotalPaths`. -/
@[simp, grind =]
theorem mem_schroderOrderTotalPaths {n m l : ℕ} {p : List DelannoyStep} :
    p ∈ schroderOrderTotalPaths n m l ↔
      p.count .north + p.count .northEast = m ∧
        p.count .east + p.count .northEast = n ∧
        IsSuperSlopeDelannoy l p := by
  rw [schroderOrderTotalPaths_def, Finset.mem_filter, mem_delannoyPaths, and_assoc]

/-- There are no order-`l` Schröder paths to `(n, m)` with more than `n` East steps. -/
theorem schroderOrderPaths_eq_empty_of_lt {n m j l : ℕ} (h : n < j) :
    schroderOrderPaths n m j l = ∅ := by
  ext p
  simp only [mem_schroderOrderPaths, Finset.notMem_empty, iff_false]
  rintro ⟨_, hE, _, hj⟩
  omega

/-- There are no order-`l` Schröder paths to `(n, m)` when the endpoint `(n, m)` lies strictly
below `y = l * x`. -/
theorem schroderOrderPaths_eq_empty_of_slope_lt {n m j l : ℕ} (h : m < l * n) :
    schroderOrderPaths n m j l = ∅ := by
  ext p
  simp only [mem_schroderOrderPaths, Finset.notMem_empty, iff_false]
  rintro ⟨hN, hE, hsl, _⟩
  have hend := hsl p.length le_rfl
  rw [List.take_length, hN, hE] at hend
  omega

/-- Total order-`l` Schröder paths partition by their number `j ∈ {0, ..., n}` of East steps. -/
theorem card_schroderOrderTotalPaths_eq_sum_card_schroderOrderPaths (n m l : ℕ) :
    (schroderOrderTotalPaths n m l).card =
      ∑ j ∈ Finset.range (n + 1), (schroderOrderPaths n m j l).card := by
  have hfiber := Finset.card_eq_sum_card_fiberwise (f := fun p : List DelannoyStep ↦ p.count .east)
    (s := schroderOrderTotalPaths n m l) (t := Finset.range (n + 1)) (fun p hp ↦ by
      rw [Finset.mem_coe, mem_schroderOrderTotalPaths] at hp
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega)
  rw [hfiber]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_schroderOrderTotalPaths, mem_schroderOrderPaths]
  tauto

/-- For `n = 0`, the unique order-`l` Schröder path to `(0, m)` consists of `m` North steps (and
exists only for `j = 0`). -/
theorem schroderOrderPaths_zero_left (m j l : ℕ) :
    schroderOrderPaths 0 m j l = if j = 0 then {List.replicate m .north} else ∅ := by
  ext p
  split_ifs with hj
  · subst hj
    simp only [mem_schroderOrderPaths, Finset.mem_singleton]
    constructor
    · rintro ⟨hN, hE, _, _⟩
      have hmem : p ∈ delannoyPaths m 0 := mem_delannoyPaths.mpr ⟨hN, hE⟩
      rw [delannoyPaths_zero_right, Finset.mem_singleton] at hmem
      exact hmem
    · rintro rfl
      refine ⟨?_, ?_, isSuperSlopeDelannoy_replicate_north l m, ?_⟩ <;>
        simp [List.count_replicate]
  · simp only [mem_schroderOrderPaths, Finset.notMem_empty, iff_false]
    rintro ⟨_, hE, _, hcnt⟩
    omega

/-- Cardinality of `schroderOrderPaths 0 m j l`. -/
@[simp, grind =]
theorem card_schroderOrderPaths_zero_left (m j l : ℕ) :
    (schroderOrderPaths 0 m j l).card = if j = 0 then 1 else 0 := by
  rw [schroderOrderPaths_zero_left]
  split_ifs <;> simp

private lemma count_append_singleton_east (q : List DelannoyStep) (s : DelannoyStep) :
    (q ++ [s]).count .east = q.count .east + if s = .east then 1 else 0 := by
  rw [List.count_append, List.count_singleton]
  split_ifs <;> simp_all

private lemma count_append_singleton_north (q : List DelannoyStep) (s : DelannoyStep) :
    (q ++ [s]).count .north = q.count .north + if s = .north then 1 else 0 := by
  rw [List.count_append, List.count_singleton]
  split_ifs <;> simp_all

private lemma count_append_singleton_northEast (q : List DelannoyStep) (s : DelannoyStep) :
    (q ++ [s]).count .northEast = q.count .northEast + if s = .northEast then 1 else 0 := by
  rw [List.count_append, List.count_singleton]
  split_ifs <;> simp_all

private lemma append_singleton_eq_iff {α : Type*} {q₁ q₂ : List α} {s₁ s₂ : α} :
    q₁ ++ [s₁] = q₂ ++ [s₂] ↔ q₁ = q₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    have h1 := List.append_inj_left' h rfl
    have h2 := List.append_inj_right' h rfl
    exact ⟨h1, List.singleton_inj.mp h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Last-step decomposition recurrence for order-`l` Schröder paths. -/
theorem card_schroderOrderPaths_recurrence {n m j l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hm : l * n ≤ m) :
    (schroderOrderPaths n m j l).card =
      (if j = 0 then 0 else (schroderOrderPaths (n - 1) m (j - 1) l).card) +
        (schroderOrderPaths (n - 1) (m - 1) j l).card +
        (schroderOrderPaths n (m - 1) j l).card := by
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ l * n := Nat.mul_pos hl hn
    omega
  let sE : Finset (List DelannoyStep) :=
    if j = 0 then ∅ else (schroderOrderPaths (n - 1) m (j - 1) l).image (· ++ [.east])
  let sNE : Finset (List DelannoyStep) :=
    (schroderOrderPaths (n - 1) (m - 1) j l).image (· ++ [.northEast])
  let sN : Finset (List DelannoyStep) :=
    (schroderOrderPaths n (m - 1) j l).image (· ++ [.north])
  have hunion : schroderOrderPaths n m j l = (sE ∪ sNE) ∪ sN := by
    ext p
    rw [Finset.mem_union, Finset.mem_union, mem_schroderOrderPaths]
    cases p using List.reverseRecOn with
    | nil =>
      simp only [List.count_nil, zero_add, sE, sNE, sN]
      have hnotE : ([] : List DelannoyStep) ∉ sE := by
        dsimp [sE]
        split_ifs <;> simp
      have hnotNE : ([] : List DelannoyStep) ∉ sNE := by simp [sNE]
      have hnotN : ([] : List DelannoyStep) ∉ sN := by simp [sN]
      constructor
      · intro ⟨_, _hE, _⟩; omega
      · intro h
        rcases h with (h | h) | h <;> contradiction
    | append_singleton q s =>
      rw [isSuperSlopeDelannoy_append_singleton]
      have hmemE : q ++ [s] ∈ sE ↔
          s = .east ∧ j ≠ 0 ∧ q ∈ schroderOrderPaths (n - 1) m (j - 1) l := by
        dsimp [sE]
        split_ifs with hj
        · simp only [Finset.notMem_empty, false_iff, not_and]
          intro _ hne
          exact absurd hj hne
        · simp only [Finset.mem_image]
          constructor
          · rintro ⟨q', hq', hEq⟩
            obtain ⟨rfl, hs⟩ := append_singleton_eq_iff.mp hEq
            exact ⟨hs.symm, hj, hq'⟩
          · rintro ⟨rfl, _, hq'⟩
            exact ⟨q, hq', rfl⟩
      have hmemNE : q ++ [s] ∈ sNE ↔
          s = .northEast ∧ q ∈ schroderOrderPaths (n - 1) (m - 1) j l := by
        dsimp [sNE]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨q', hq', hEq⟩
          obtain ⟨rfl, hs⟩ := append_singleton_eq_iff.mp hEq
          exact ⟨hs.symm, hq'⟩
        · rintro ⟨rfl, hq'⟩
          exact ⟨q, hq', rfl⟩
      have hmemN : q ++ [s] ∈ sN ↔
          s = .north ∧ q ∈ schroderOrderPaths n (m - 1) j l := by
        dsimp [sN]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨q', hq', hEq⟩
          obtain ⟨rfl, hs⟩ := append_singleton_eq_iff.mp hEq
          exact ⟨hs.symm, hq'⟩
        · rintro ⟨rfl, hq'⟩
          exact ⟨q, hq', rfl⟩
      rw [hmemE, hmemNE, hmemN]
      simp only [mem_schroderOrderPaths, count_append_singleton_east,
        count_append_singleton_north, count_append_singleton_northEast]
      cases s with
      | east =>
        simp only [↓reduceIte, reduceCtorEq, false_and, or_false, true_and]
        constructor
        · rintro ⟨hN, hE, ⟨hsl, _⟩, hj⟩
          exact ⟨by omega, by omega, by omega, hsl, by omega⟩
        · rintro ⟨hj0, hN, hE, hsl, hqE⟩
          refine ⟨by omega, by omega, ⟨hsl, ?_⟩, by omega⟩
          have h1 : q.count .north + 0 + (q.count .northEast + 0) = m := by omega
          have h2 : q.count .east + 1 + (q.count .northEast + 0) = n := by omega
          rw [h1, h2]
          exact hm
      | northEast =>
        simp only [↓reduceIte, reduceCtorEq, false_and, false_or, or_false, true_and]
        constructor
        · rintro ⟨hN, hE, ⟨hsl, _⟩, hj⟩
          exact ⟨by omega, by omega, hsl, by omega⟩
        · rintro ⟨hN, hE, hsl, hqE⟩
          refine ⟨by omega, by omega, ⟨hsl, ?_⟩, by omega⟩
          have h1 : q.count .north + 0 + (q.count .northEast + 1) = m := by omega
          have h2 : q.count .east + 0 + (q.count .northEast + 1) = n := by omega
          rw [h1, h2]
          exact hm
      | north =>
        simp only [↓reduceIte, reduceCtorEq, false_and, or_self, false_or, true_and]
        constructor
        · rintro ⟨hN, hE, ⟨hsl, _⟩, hj⟩
          exact ⟨by omega, by omega, hsl, by omega⟩
        · rintro ⟨hN, hE, hsl, hqE⟩
          refine ⟨by omega, by omega, ⟨hsl, ?_⟩, by omega⟩
          have h1 : q.count .north + 1 + (q.count .northEast + 0) = m := by omega
          have h2 : q.count .east + 0 + (q.count .northEast + 0) = n := by omega
          rw [h1, h2]
          exact hm
  have hdENE : Disjoint sE sNE := by
    rw [Finset.disjoint_left]
    intro p hpE hpNE
    dsimp [sE] at hpE
    split_ifs at hpE
    · simp at hpE
    · rcases Finset.mem_image.mp hpE with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hpNE with ⟨q₂, _, hEq⟩
      have hs := (append_singleton_eq_iff.mp hEq).2
      cases hs
  have hdEN : Disjoint (sE ∪ sNE) sN := by
    rw [Finset.disjoint_left]
    intro p hp hpN
    rcases Finset.mem_image.mp hpN with ⟨q₂, _, rfl⟩
    rcases Finset.mem_union.mp hp with hpE | hpNE
    · dsimp [sE] at hpE
      split_ifs at hpE
      · simp at hpE
      · rcases Finset.mem_image.mp hpE with ⟨q₁, _, hEq⟩
        have hs := (append_singleton_eq_iff.mp hEq).2
        cases hs
    · rcases Finset.mem_image.mp hpNE with ⟨q₁, _, hEq⟩
      have hs := (append_singleton_eq_iff.mp hEq).2
      cases hs
  have hinj : ∀ s : DelannoyStep, Function.Injective (fun q : List DelannoyStep ↦ q ++ [s]) :=
    fun _ _ _ h ↦ List.append_cancel_right h
  rw [hunion, Finset.card_union_of_disjoint hdEN, Finset.card_union_of_disjoint hdENE]
  have hcE : sE.card = if j = 0 then 0 else (schroderOrderPaths (n - 1) m (j - 1) l).card := by
    dsimp [sE]
    split_ifs
    · rfl
    · exact Finset.card_image_of_injective _ (hinj .east)
  have hcNE : sNE.card = (schroderOrderPaths (n - 1) (m - 1) j l).card :=
    Finset.card_image_of_injective _ (hinj .northEast)
  have hcN : sN.card = (schroderOrderPaths n (m - 1) j l).card :=
    Finset.card_image_of_injective _ (hinj .north)
  rw [hcE, hcNE, hcN]

/-- Base case `n = 1`: for `1 ≤ l ≤ m` and `j ≤ 1`, there are `m - l + 1` order-`l` Schröder
paths to `(1, m)` with `j` East steps. -/
theorem card_schroderOrderPaths_one_left {m j l : ℕ} (hl : 1 ≤ l) (hm : l ≤ m) (hj : j ≤ 1) :
    (schroderOrderPaths 1 m j l).card = m - l + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    rw [add_zero, card_schroderOrderPaths_recurrence (n := 1) (m := l) (j := j) (l := l)
      le_rfl hl (by omega)]
    have hemp : schroderOrderPaths 1 (l - 1) j l = ∅ :=
      schroderOrderPaths_eq_empty_of_slope_lt (by omega)
    rw [hemp, Finset.card_empty]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp
  | succ d ih =>
    rw [card_schroderOrderPaths_recurrence (n := 1) (m := l + (d + 1)) (j := j) (l := l)
      le_rfl hl (by omega)]
    have hsub : l + (d + 1) - 1 = l + d := by omega
    rw [hsub, ih (by omega)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp only [↓reduceIte, Nat.sub_self, card_schroderOrderPaths_zero_left, zero_add]
      omega
    · simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, card_schroderOrderPaths_zero_left,
        add_zero]
      omega

private lemma succ_mul_choose_pred_eq_mul_choose {n j : ℕ} (hj : 1 ≤ j) :
    (n + 1) * n.choose (j - 1) = j * (n + 1).choose j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_comm k 1, Nat.add_sub_cancel_left, Nat.add_comm 1 k,
    Nat.add_one_mul_choose_eq n k, mul_comm]

private lemma succ_mul_choose_eq_sub_mul_choose {n j : ℕ} (hj : j ≤ n + 1) :
    (n + 1) * n.choose j = (n + 1 - j) * (n + 1).choose j := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp
  · have h1 := Nat.add_one_mul_choose_eq n j
    have h2 := Nat.choose_succ_right_eq (n + 1) j
    have hsub : n + 1 - j = n - j + 1 := by omega
    rw [hsub]
    calc
      (n + 1) * n.choose j = (n + 1).choose (j + 1) * (j + 1) := h1
      _ = (n + 1).choose j * (n + 1 - j) := h2
      _ = (n + 1 - j) * (n + 1).choose j := mul_comm _ _
      _ = (n - j + 1) * (n + 1).choose j := by rw [hsub]

private lemma mul_choose_eq_sub_mul_choose_pred {A n : ℕ} (hn : 1 ≤ n) (hAn : n ≤ A + 1) :
    n * A.choose n = (A + 1 - n) * A.choose (n - 1) := by
  rcases eq_or_lt_of_le hAn with rfl | hlt
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := Nat.choose_succ_right_eq A k
    have hk : k + 1 - 1 = k := by omega
    have hsub : A + 1 - (k + 1) = A - k := by omega
    rw [hk, hsub]
    linarith

private lemma mul_choose_succ_eq_succ_mul_choose_pred {A n : ℕ} (hn : 1 ≤ n) :
    n * (A + 1).choose n = (A + 1) * A.choose (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, mul_comm, ← Nat.add_one_mul_choose_eq A k]

private lemma mul_card_schroderOrderPaths_base {N j l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l)
    (hj : j ≤ N + 1)
    (ih : ∀ {m j : ℕ}, 1 ≤ N → l * N ≤ m → j ≤ N →
      N * (schroderOrderPaths N m j l).card =
        (m - l * N + 1) * N.choose j * (m + j).choose (N - 1)) :
    (N + 1) * (schroderOrderPaths (N + 1) (l * (N + 1)) j l).card =
      (l * (N + 1) - l * (N + 1) + 1) * (N + 1).choose j *
        (l * (N + 1) + j).choose (N + 1 - 1) := by
  have hcard := card_schroderOrderPaths_recurrence (n := N + 1) (m := l * (N + 1)) (j := j)
    (l := l) (by omega) hl le_rfl
  have hNsub : N + 1 - 1 = N := by omega
  have hm_sub : l * (N + 1) - 1 < l * (N + 1) := by
    have : 1 ≤ l * (N + 1) := Nat.mul_pos hl (by omega)
    omega
  have hempN : schroderOrderPaths (N + 1) (l * (N + 1) - 1) j l = ∅ :=
    schroderOrderPaths_eq_empty_of_slope_lt hm_sub
  rw [hempN, Finset.card_empty, add_zero, hNsub] at hcard
  have hm1 : l * N ≤ l * (N + 1) := by nlinarith
  have hm2 : l * N ≤ l * (N + 1) - 1 := by
    have : l * (N + 1) = l * N + l := by ring
    omega
  have hterm1 : N * (if j = 0 then 0 else (schroderOrderPaths N (l * (N + 1)) (j - 1) l).card) =
      if j = 0 then 0 else
        (l + 1) * N.choose (j - 1) * (l * (N + 1) + j - 1).choose (N - 1) := by
    split_ifs with hj0
    · simp
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rw [ih hN hm1 (by omega)]
      have hsub1 : l * (N + 1) - l * N + 1 = l + 1 := by
        have : l * (N + 1) = l * N + l := by ring
        omega
      have hsub2 : l * (N + 1) + (j - 1) = l * (N + 1) + j - 1 := by omega
      rw [hsub1, hsub2]
  have hterm2 : N * (schroderOrderPaths N (l * (N + 1) - 1) j l).card =
      l * N.choose j * (l * (N + 1) + j - 1).choose (N - 1) := by
    by_cases hjtop : j = N + 1
    · subst hjtop
      have hemp : schroderOrderPaths N (l * (N + 1) - 1) (N + 1) l = ∅ :=
        schroderOrderPaths_eq_empty_of_lt (by omega)
      rw [hemp, Finset.card_empty, mul_zero, Nat.choose_eq_zero_of_lt (by omega), mul_zero,
        zero_mul]
    · rw [ih hN hm2 (by omega)]
      have hsub1 : l * (N + 1) - 1 - l * N + 1 = l := by
        have : l * (N + 1) = l * N + l := by ring
        omega
      have hsub2 : l * (N + 1) - 1 + j = l * (N + 1) + j - 1 := by omega
      rw [hsub1, hsub2]
  have hmul : N * ((N + 1) * (schroderOrderPaths (N + 1) (l * (N + 1)) j l).card) =
      (N + 1) * (N * (if j = 0 then 0 else
        (schroderOrderPaths N (l * (N + 1)) (j - 1) l).card)) +
      (N + 1) * (N * (schroderOrderPaths N (l * (N + 1) - 1) j l).card) := by
    rw [hcard]
    ring
  rw [hterm1, hterm2] at hmul
  have hC1 : (N + 1) * (if j = 0 then 0 else
      (l + 1) * N.choose (j - 1) * (l * (N + 1) + j - 1).choose (N - 1)) =
      (l + 1) * (j * (N + 1).choose j) * (l * (N + 1) + j - 1).choose (N - 1) := by
    split_ifs with hj0
    · subst hj0; simp
    · rw [← succ_mul_choose_pred_eq_mul_choose (Nat.pos_of_ne_zero hj0)]
      ring
  have hC2 : (N + 1) * N.choose j = (N + 1 - j) * (N + 1).choose j :=
    succ_mul_choose_eq_sub_mul_choose hj
  have hC3 : N * (l * (N + 1) + j).choose N =
      (l * (N + 1) + j) * (l * (N + 1) + j - 1).choose (N - 1) := by
    have hpos : 1 ≤ l * (N + 1) + j := by
      have : 1 ≤ l * (N + 1) := Nat.mul_pos hl (by omega)
      omega
    have h := mul_choose_succ_eq_succ_mul_choose_pred (A := l * (N + 1) + j - 1) hN
    have hsub : l * (N + 1) + j - 1 + 1 = l * (N + 1) + j := by omega
    rwa [hsub] at h
  have hmain : N * ((N + 1) * (schroderOrderPaths (N + 1) (l * (N + 1)) j l).card) =
      N * ((l * (N + 1) - l * (N + 1) + 1) * (N + 1).choose j *
        (l * (N + 1) + j).choose (N + 1 - 1)) := by
    have hsub0 : l * (N + 1) - l * (N + 1) + 1 = 1 := by omega
    rw [hsub0, hNsub, one_mul]
    calc
      N * ((N + 1) * (schroderOrderPaths (N + 1) (l * (N + 1)) j l).card)
        = (l + 1) * (j * (N + 1).choose j) * (l * (N + 1) + j - 1).choose (N - 1) +
          l * ((N + 1) * N.choose j) * (l * (N + 1) + j - 1).choose (N - 1) := by
            rw [hmul, hC1]; ring
      _ = (l + 1) * (j * (N + 1).choose j) * (l * (N + 1) + j - 1).choose (N - 1) +
          l * ((N + 1 - j) * (N + 1).choose j) * (l * (N + 1) + j - 1).choose (N - 1) := by
            rw [hC2]
      _ = ((l + 1) * j + l * (N + 1 - j)) * (N + 1).choose j *
            (l * (N + 1) + j - 1).choose (N - 1) := by ring
      _ = (l * (N + 1) + j) * (N + 1).choose j * (l * (N + 1) + j - 1).choose (N - 1) := by
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hj
            have hr' : N + 1 - j = r := by omega
            have hjr : j + r = N + 1 := by omega
            rw [hr']
            congr 2
            calc
              (l + 1) * j + l * r = l * (j + r) + j := by ring
              _ = l * (N + 1) + j := by rw [hjr]
      _ = (N + 1).choose j * ((l * (N + 1) + j) * (l * (N + 1) + j - 1).choose (N - 1)) := by
            ring
      _ = (N + 1).choose j * (N * (l * (N + 1) + j).choose N) := by rw [hC3]
      _ = N * ((N + 1).choose j * (l * (N + 1) + j).choose N) := by ring
  exact Nat.eq_of_mul_eq_mul_left hN hmain

private lemma mul_card_schroderOrderPaths_step {N m j l d : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l)
    (hm : l * (N + 1) ≤ m) (hj : j ≤ N + 1) (hd : m = l * (N + 1) + (d + 1))
    (ih : ∀ {m j : ℕ}, 1 ≤ N → l * N ≤ m → j ≤ N →
      N * (schroderOrderPaths N m j l).card =
        (m - l * N + 1) * N.choose j * (m + j).choose (N - 1))
    (ihd : (N + 1) * (schroderOrderPaths (N + 1) (m - 1) j l).card =
      ((m - 1) - l * (N + 1) + 1) * (N + 1).choose j * ((m - 1) + j).choose (N + 1 - 1)) :
    (N + 1) * (schroderOrderPaths (N + 1) m j l).card =
      (m - l * (N + 1) + 1) * (N + 1).choose j * (m + j).choose (N + 1 - 1) := by
  have hcard := card_schroderOrderPaths_recurrence (n := N + 1) (m := m) (j := j) (l := l)
    (by omega) hl hm
  have hNsub : N + 1 - 1 = N := by omega
  rw [hNsub] at hcard
  have hm1 : l * N ≤ m := by nlinarith
  have hm2 : l * N ≤ m - 1 := by
    have : l * (N + 1) = l * N + l := by ring
    omega
  have hterm1 : N * (if j = 0 then 0 else (schroderOrderPaths N m (j - 1) l).card) =
      if j = 0 then 0 else
        (l + d + 2) * N.choose (j - 1) * (m + j - 1).choose (N - 1) := by
    split_ifs with hj0
    · simp
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rw [ih hN hm1 (by omega)]
      have hsub1 : m - l * N + 1 = l + d + 2 := by
        have : l * (N + 1) = l * N + l := by ring
        omega
      have hsub2 : m + (j - 1) = m + j - 1 := by omega
      rw [hsub1, hsub2]
  have hterm2 : N * (schroderOrderPaths N (m - 1) j l).card =
      (l + d + 1) * N.choose j * (m + j - 1).choose (N - 1) := by
    by_cases hjtop : j = N + 1
    · subst hjtop
      have hemp : schroderOrderPaths N (m - 1) (N + 1) l = ∅ :=
        schroderOrderPaths_eq_empty_of_lt (by omega)
      rw [hemp, Finset.card_empty, mul_zero, Nat.choose_eq_zero_of_lt (by omega), mul_zero,
        zero_mul]
    · rw [ih hN hm2 (by omega)]
      have hsub1 : m - 1 - l * N + 1 = l + d + 1 := by
        have : l * (N + 1) = l * N + l := by ring
        omega
      have hsub2 : m - 1 + j = m + j - 1 := by omega
      rw [hsub1, hsub2]
  have hterm3 : (N + 1) * (schroderOrderPaths (N + 1) (m - 1) j l).card =
      (d + 1) * (N + 1).choose j * (m + j - 1).choose N := by
    rw [ihd]
    have hsub1 : m - 1 - l * (N + 1) + 1 = d + 1 := by omega
    have hsub2 : m - 1 + j = m + j - 1 := by omega
    rw [hsub1, hsub2, hNsub]
  have hmul : N * ((N + 1) * (schroderOrderPaths (N + 1) m j l).card) =
      (N + 1) * (N * (if j = 0 then 0 else (schroderOrderPaths N m (j - 1) l).card)) +
      (N + 1) * (N * (schroderOrderPaths N (m - 1) j l).card) +
      N * ((N + 1) * (schroderOrderPaths (N + 1) (m - 1) j l).card) := by
    rw [hcard]
    ring
  rw [hterm1, hterm2, hterm3] at hmul
  have hC2 : (N + 1) * N.choose j = (N + 1 - j) * (N + 1).choose j :=
    succ_mul_choose_eq_sub_mul_choose hj
  have hC3a : N * (m + j - 1).choose N = (m + j - N) * (m + j - 1).choose (N - 1) := by
    have hle : N ≤ (m + j - 1) + 1 := by
      have : N ≤ l * (N + 1) := by nlinarith
      omega
    have h := mul_choose_eq_sub_mul_choose_pred (A := m + j - 1) hN hle
    have hsub : m + j - 1 + 1 - N = m + j - N := by omega
    rwa [hsub] at h
  have hC3b : N * (m + j).choose N = (m + j) * (m + j - 1).choose (N - 1) := by
    have h := mul_choose_succ_eq_succ_mul_choose_pred (A := m + j - 1) hN
    have hsub : m + j - 1 + 1 = m + j := by omega
    rwa [hsub] at h
  have hC1' : (N + 1) * (if j = 0 then 0 else
      (l + d + 2) * N.choose (j - 1) * (m + j - 1).choose (N - 1)) =
      (l + d + 2) * (j * (N + 1).choose j) * (m + j - 1).choose (N - 1) := by
    split_ifs with hj0
    · subst hj0; simp
    · rw [← succ_mul_choose_pred_eq_mul_choose (Nat.pos_of_ne_zero hj0)]; ring
  have hsub0 : m - l * (N + 1) + 1 = d + 2 := by omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hj
  have hr' : N + 1 - j = r := by omega
  have hNmj : N ≤ m + j := by
    have : N ≤ l * (N + 1) := by nlinarith
    omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hNmj
  have hs' : m + j - N = s := by omega
  have hcoeff :
      (l + d + 2) * j + (l + d + 1) * r + (d + 1) * s = (d + 2) * (m + j) := by
    zify
    have h1 : (r : ℤ) = (N : ℤ) + 1 - (j : ℤ) := by omega
    have h2 : (s : ℤ) = (m : ℤ) + (j : ℤ) - (N : ℤ) := by omega
    have h3 : (m : ℤ) = (l : ℤ) * ((N : ℤ) + 1) + ((d : ℤ) + 1) := by exact_mod_cast hd
    rw [h1, h2, h3]
    ring
  have hmain : N * ((N + 1) * (schroderOrderPaths (N + 1) m j l).card) =
      N * ((m - l * (N + 1) + 1) * (N + 1).choose j * (m + j).choose (N + 1 - 1)) := by
    rw [hsub0, hNsub]
    calc
      N * ((N + 1) * (schroderOrderPaths (N + 1) m j l).card)
        = (l + d + 2) * (j * (N + 1).choose j) * (m + j - 1).choose (N - 1) +
            (N + 1) * ((l + d + 1) * N.choose j * (m + j - 1).choose (N - 1)) +
            N * ((d + 1) * (N + 1).choose j * (m + j - 1).choose N) := by
              rw [hmul, hC1']
      _ = (l + d + 2) * j * (N + 1).choose j * (m + j - 1).choose (N - 1) +
            (l + d + 1) * ((N + 1) * N.choose j) * (m + j - 1).choose (N - 1) +
            (d + 1) * (N + 1).choose j * (N * (m + j - 1).choose N) := by ring
      _ = (l + d + 2) * j * (N + 1).choose j * (m + j - 1).choose (N - 1) +
            (l + d + 1) * (r * (N + 1).choose j) * (m + j - 1).choose (N - 1) +
            (d + 1) * (N + 1).choose j * (s * (m + j - 1).choose (N - 1)) := by
              rw [hC2, hC3a, hr', hs']
      _ = ((l + d + 2) * j + (l + d + 1) * r + (d + 1) * s) *
            (N + 1).choose j * (m + j - 1).choose (N - 1) := by ring
      _ = (d + 2) * (m + j) * (N + 1).choose j * (m + j - 1).choose (N - 1) := by
            rw [hcoeff]
      _ = (d + 2) * (N + 1).choose j * ((m + j) * (m + j - 1).choose (N - 1)) := by ring
      _ = (d + 2) * (N + 1).choose j * (N * (m + j).choose N) := by rw [hC3b]
      _ = N * ((d + 2) * (N + 1).choose j * (m + j).choose N) := by ring
  exact Nat.eq_of_mul_eq_mul_left hN hmain

/-- Multiplicative form of the order-`l` Schröder enumeration theorem:
`n * |schroderOrderPaths n m j l| = (m - l * n + 1) * C(n, j) * C(m + j, n - 1)`. -/
theorem mul_card_schroderOrderPaths {n m j l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hm : l * n ≤ m)
    (hj : j ≤ n) :
    n * (schroderOrderPaths n m j l).card =
      (m - l * n + 1) * n.choose j * (m + j).choose (n - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction n' generalizing m j with
  | zero =>
    simp only [Nat.zero_add, one_mul, Nat.choose_zero_right, mul_one, Nat.sub_self]
    have hm1 : l ≤ m := by simpa using hm
    rw [card_schroderOrderPaths_one_left hl hm1 hj]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    induction d generalizing m with
    | zero =>
      rw [add_zero] at hd
      subst hd
      exact mul_card_schroderOrderPaths_base (Nat.succ_pos n) hl hj @ih
    | succ d ihd =>
      have hm' : l * (n + 1 + 1) ≤ m - 1 := by omega
      have hd' : m - 1 = l * (n + 1 + 1) + d := by omega
      exact mul_card_schroderOrderPaths_step (Nat.succ_pos n) hl hm hj hd @ih (ihd hm' hd')

/-- Divisibility of the numerator of the order-`l` Schröder formula by `n`. -/
theorem dvd_schroderOrderPaths_num {n m j l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hm : l * n ≤ m)
    (hj : j ≤ n) :
    n ∣ (m - l * n + 1) * n.choose j * (m + j).choose (n - 1) :=
  ⟨(schroderOrderPaths n m j l).card, (mul_card_schroderOrderPaths hn hl hm hj).symm⟩

/-- Exact natural-number division formula for the cardinality of `schroderOrderPaths n m j l`. -/
theorem card_schroderOrderPaths_eq_div {n m j l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hm : l * n ≤ m)
    (hj : j ≤ n) :
    (schroderOrderPaths n m j l).card =
      (m - l * n + 1) * n.choose j * (m + j).choose (n - 1) / n := by
  rw [← mul_card_schroderOrderPaths hn hl hm hj, Nat.mul_div_cancel_left _ hn]

/-- Rational closed-form formula for `(schroderOrderPaths n m j l).card`. -/
theorem cast_card_schroderOrderPaths_eq_rat {n m j l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hm : l * n ≤ m) (hj : j ≤ n) :
    ((schroderOrderPaths n m j l).card : ℚ) =
      ((m : ℚ) - (l : ℚ) * n + 1) / n * (n.choose j : ℚ) * ((m + j).choose (n - 1) : ℚ) := by
  have hmul : ((n * (schroderOrderPaths n m j l).card : ℕ) : ℚ) =
      (((m - l * n + 1) * n.choose j * (m + j).choose (n - 1) : ℕ) : ℚ) := by
    exact_mod_cast mul_card_schroderOrderPaths hn hl hm hj
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast [hm] at hmul
  field_simp [hn0]
  linarith

/-- Multiplicative form of the total order-`l` Schröder enumeration formula:
`n * |schroderOrderTotalPaths n m l| = (m - l * n + 1) * ∑ j ≤ n, C(n, j) * C(m + j, n - 1)`. -/
theorem mul_card_schroderOrderTotalPaths {n m l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hm : l * n ≤ m) :
    n * (schroderOrderTotalPaths n m l).card =
      (m - l * n + 1) * ∑ j ∈ Finset.range (n + 1), n.choose j * (m + j).choose (n - 1) := by
  rw [card_schroderOrderTotalPaths_eq_sum_card_schroderOrderPaths, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [mul_card_schroderOrderPaths hn hl hm (by omega)]
  ring

/-- Rational closed-form formula for `(schroderOrderTotalPaths n m l).card`. -/
theorem cast_card_schroderOrderTotalPaths_eq_rat {n m l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hm : l * n ≤ m) :
    ((schroderOrderTotalPaths n m l).card : ℚ) =
      ((m : ℚ) - (l : ℚ) * n + 1) / n *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * ((m + j).choose (n - 1) : ℚ) := by
  have hmul : ((n * (schroderOrderTotalPaths n m l).card : ℕ) : ℚ) =
      (((m - l * n + 1) * ∑ j ∈ Finset.range (n + 1),
        n.choose j * (m + j).choose (n - 1) : ℕ) : ℚ) := by
    exact_mod_cast mul_card_schroderOrderTotalPaths hn hl hm
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast [hm] at hmul
  field_simp [hn0]
  linarith

/-- Concrete evaluation witness: there are `5` order-`2` Schröder paths from `(0, 0)` to `(2, 4)`
with `1` East step. -/
theorem card_schroderOrderPaths_two_four_one_two :
    (schroderOrderPaths 2 4 1 2).card = 5 := by
  rw [card_schroderOrderPaths_eq_div (by omega) (by omega) (by omega) (by omega)]
  decide

/-- Concrete evaluation witness: there are `10` order-`2` Schröder paths from `(0, 0)` to `(2, 4)`
in total. -/
theorem card_schroderOrderTotalPaths_two_four_two :
    (schroderOrderTotalPaths 2 4 2).card = 10 := by
  have h := mul_card_schroderOrderTotalPaths (n := 2) (m := 4) (l := 2)
    (by omega) (by omega) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hval : (4 - 2 * 2 + 1) *
      (Nat.choose 2 0 * Nat.choose (4 + 0) (2 - 1) +
       Nat.choose 2 1 * Nat.choose (4 + 1) (2 - 1) +
       Nat.choose 2 2 * Nat.choose (4 + 2) (2 - 1)) = 20 := by
    decide
  omega

end PaperLib.Combinatorics

end
