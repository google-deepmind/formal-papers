module

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motzkin Numbers, Motzkin Meanders, and Bounded King Lattice Paths

This module reuses the canonical Motzkin numbers `Nat.motzkin` (OEIS A001006) from
`PaperLib.Combinatorics.Enumerative.Motzkin` (via the reducible abbreviation
`PaperLib.BoundedKingPath.motzkin`), proves that they enumerate Motzkin lattice paths of length `k`
(step sequences in `{-1, 0, 1}` with nonnegative partial sums ending at height `0`), establishes the
meander recurrence `a_{k+1} + M_k = 3 a_k` and closed-form sum for Motzkin meanders (step sequences
in `{-1, 0, 1}` with nonnegative partial sums), and proves the exact formula for the number of
length-`n` bounded king paths in an `n × n` grid `c : Fin n → Fin n` satisfying
`|c(r + 1) - c(r)| ≤ 1`, all under standard Lean axioms.

## Main definitions

* `PaperLib.BoundedKingPath.motzkin`: reducible abbreviation for `Nat.motzkin`, the `k`-th Motzkin
  number `M_k`.
* `PaperLib.BoundedKingPath.IsMotzkinMeander`: predicate that a step sequence `Fin k → ℤ` uses
  steps in `{-1, 0, 1}` and has nonnegative prefix sums.
* `PaperLib.BoundedKingPath.IsMotzkinPath`: predicate that a Motzkin meander has total sum `0`.
* `PaperLib.BoundedKingPath.boundedKingPaths`: finite set of trajectories `c : Fin n → Fin n` with
  step size at most `1` in each step.

## Main results

* `PaperLib.BoundedKingPath.card_motzkinPaths`: the number of Motzkin paths of length `k` equals
  `motzkin k`.
* `PaperLib.BoundedKingPath.card_motzkinMeanders_succ`:
  `card (meanders (k + 1)) + motzkin k = 3 * card (meanders k)`.
* `PaperLib.BoundedKingPath.card_motzkinMeanders_add_sum`:
  `card (meanders t) + ∑ k ∈ range t, motzkin k * 3 ^ (t - 1 - k) = 3 ^ t`.
* `PaperLib.BoundedKingPath.card_boundedKingPaths_eq_motzkin_sum`: for `2 ≤ n`,
  `(boundedKingPaths n).card = (n + 2) * 3 ^ (n - 2)`
  `+ 2 * ∑ k ∈ range (n - 2), motzkin k * (n - k - 2) * 3 ^ (n - k - 3)`.

## References

* R. Donaghey and L. W. Shapiro, "Motzkin numbers", *Journal of Combinatorial Theory, Series A*
  **23** (1977), no. 3, 291–301, doi:10.1016/0097-3165(77)90020-6.
* S. Mertens and C. Moore, "Exact site percolation thresholds using commuting transfer matrices",
  *Physical Review E* **106** (2022), 024110, doi:10.1103/PhysRevE.106.024110.
* Daniel García Solla, *On the time complexity analysis of numerical percolation threshold
  estimation*, arXiv:2410.11874 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.BoundedKingPath

open Finset

/-- The `k`-th Motzkin number `M_k` (OEIS A001006), reusing the canonical `Nat.motzkin` from
`PaperLib.Combinatorics.Enumerative.Motzkin`. -/
abbrev motzkin : ℕ → ℕ := Nat.motzkin

/-- The zeroth Motzkin number is `1`. -/
theorem motzkin_zero : motzkin 0 = 1 :=
  Nat.motzkin_zero

/-- First-return recurrence for Motzkin numbers:
`motzkin (n + 1) = motzkin n + ∑ i ∈ range n, motzkin i * motzkin (n - 1 - i)`. -/
theorem motzkin_succ (n : ℕ) :
    motzkin (n + 1) = motzkin n + ∑ i ∈ range n, motzkin i * motzkin (n - 1 - i) :=
  Nat.motzkin_succ n

/-- The first Motzkin number is `1`. -/
theorem motzkin_one : motzkin 1 = 1 :=
  Nat.motzkin_one

/-- The second Motzkin number is `2`. -/
@[simp]
theorem motzkin_two : motzkin 2 = 2 :=
  Nat.motzkin_two

/-- The third Motzkin number is `4`. -/
@[simp]
theorem motzkin_three : motzkin 3 = 4 :=
  Nat.motzkin_three

/-- Prefix sum of the first `t` steps of a step sequence `d : Fin k → ℤ`. -/
@[expose]
def stepPrefixSum {k : ℕ} (d : Fin k → ℤ) (t : ℕ) : ℤ :=
  ∑ i : Fin k, if (i : ℕ) < t then d i else 0

@[simp]
theorem stepPrefixSum_zero {k : ℕ} (d : Fin k → ℤ) : stepPrefixSum d 0 = 0 := by
  simp [stepPrefixSum]

theorem stepPrefixSum_self {k : ℕ} (d : Fin k → ℤ) :
    stepPrefixSum d k = ∑ i : Fin k, d i := by
  simp [stepPrefixSum]

theorem stepPrefixSum_succ {k : ℕ} (d : Fin k → ℤ) {t : ℕ} (ht : t < k) :
    stepPrefixSum d (t + 1) = stepPrefixSum d t + d ⟨t, ht⟩ := by
  simp only [stepPrefixSum]
  rw [← Fintype.sum_ite_eq' ⟨t, ht⟩ (fun i ↦ d i), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : (i : ℕ) < t
  · have hne : i ≠ ⟨t, ht⟩ := fun heq ↦ by simp [heq] at hlt
    simp [hlt, _root_.Nat.lt_succ_of_lt hlt, hne]
  · by_cases heq : i = ⟨t, ht⟩
    · subst heq; simp
    · have hne_val : (i : ℕ) ≠ t := fun hv ↦ heq (Fin.ext hv)
      have hnlt : ¬ (i : ℕ) < t + 1 := by omega
      simp [hlt, hnlt, heq]

/-- A sequence `d : Fin k → ℤ` is a Motzkin meander if every step lies in `{-1, 0, 1}` and every
prefix sum is nonnegative. -/
@[expose]
def IsMotzkinMeander {k : ℕ} (d : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, d i ∈ Icc (-1 : ℤ) 1) ∧ ∀ t ≤ k, 0 ≤ stepPrefixSum d t

/-- A sequence `d : Fin k → ℤ` is a Motzkin path if it is a Motzkin meander ending at height `0`. -/
@[expose]
def IsMotzkinPath {k : ℕ} (d : Fin k → ℤ) : Prop :=
  IsMotzkinMeander d ∧ stepPrefixSum d k = 0

/-- The finite set of all ternary step sequences `Fin k → Icc (-1 : ℤ) 1` whose underlying integer
sequence is a Motzkin meander. -/
@[expose]
def motzkinMeanders (k : ℕ) : Finset (Fin k → Icc (-1 : ℤ) 1) :=
  univ.filter fun d ↦ ∀ t ≤ k, 0 ≤ stepPrefixSum (fun i ↦ (d i : ℤ)) t

/-- The finite set of all ternary step sequences `Fin k → Icc (-1 : ℤ) 1` whose underlying integer
sequence is a Motzkin path. -/
@[expose]
def motzkinPaths (k : ℕ) : Finset (Fin k → Icc (-1 : ℤ) 1) :=
  (motzkinMeanders k).filter fun d ↦ stepPrefixSum (fun i ↦ (d i : ℤ)) k = 0

theorem mem_motzkinMeanders {k : ℕ} {d : Fin k → Icc (-1 : ℤ) 1} :
    d ∈ motzkinMeanders k ↔ IsMotzkinMeander (fun i ↦ (d i : ℤ)) := by
  simp only [motzkinMeanders, IsMotzkinMeander, mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ ⟨fun i ↦ (d i).property, h⟩, And.right⟩

theorem mem_motzkinPaths {k : ℕ} {d : Fin k → Icc (-1 : ℤ) 1} :
    d ∈ motzkinPaths k ↔ IsMotzkinPath (fun i ↦ (d i : ℤ)) := by
  simp only [motzkinPaths, IsMotzkinPath, mem_filter, mem_motzkinMeanders]

private lemma card_Icc_neg_one_one : Fintype.card (Icc (-1 : ℤ) 1) = 3 := by
  simp

private lemma stepPrefixSum_cons {k : ℕ} (a : ℤ) (d : Fin k → ℤ) (t : ℕ) :
    stepPrefixSum (Fin.cons a d) (t + 1) = a + stepPrefixSum d t := by
  simp only [stepPrefixSum, Fin.sum_univ_succ, Fin.val_zero, _root_.Nat.zero_lt_succ, ↓reduceIte,
    Fin.cons_zero, Fin.val_succ, _root_.Nat.succ_lt_succ_iff, Fin.cons_succ]

private lemma stepPrefixSum_snoc {k : ℕ} (d : Fin k → ℤ) (a : ℤ) {t : ℕ} (ht : t ≤ k) :
    stepPrefixSum (Fin.snoc d a) t = stepPrefixSum d t := by
  simp only [stepPrefixSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  have hnlt : ¬ k < t := by omega
  simp [hnlt, Fin.snoc_castSucc]

private lemma stepPrefixSum_snoc_self {k : ℕ} (d : Fin k → ℤ) (a : ℤ) :
    stepPrefixSum (Fin.snoc d a) (k + 1) = stepPrefixSum d k + a := by
  rw [stepPrefixSum_succ _ (_root_.Nat.lt_succ_self k), stepPrefixSum_snoc _ _ le_rfl]
  have hlast : (⟨k, _root_.Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast, Fin.snoc_last]

private lemma step_val_bounds (s : Icc (-1 : ℤ) 1) : -1 ≤ (s : ℤ) ∧ (s : ℤ) ≤ 1 :=
  mem_Icc.mp s.property

/-- The number of Motzkin paths of length `k` equals `motzkin k`. -/
theorem card_motzkinPaths (k : ℕ) : (motzkinPaths k).card = motzkin k := by
  induction k using _root_.Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | n
    · simp [motzkinPaths, motzkinMeanders]
    · rw [motzkin_succ]
      -- Partition `motzkinPaths (n + 1)` into `d 0 = 0` and `d 0 = 1` (since `d 0 = -1` impossible)
      set P0 := (motzkinPaths (n + 1)).filter fun d ↦ (d 0 : ℤ) = 0
      set P1 := (motzkinPaths (n + 1)).filter fun d ↦ (d 0 : ℤ) = 1
      have hsplit : motzkinPaths (n + 1) = P0 ∪ P1 := by
        ext d
        simp only [P0, P1, mem_union, mem_filter]
        refine ⟨fun hd ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        have h1 : 0 ≤ (d 0 : ℤ) := by
          have := (mem_filter.mp (mem_filter.mp hd).1).2 1 (by omega)
          rwa [stepPrefixSum_succ _ (by omega), stepPrefixSum_zero, zero_add] at this
        have hb := step_val_bounds (d 0)
        rcases (show (d 0 : ℤ) = 0 ∨ (d 0 : ℤ) = 1 by omega) with h0 | h1'
        · exact Or.inl ⟨hd, h0⟩
        · exact Or.inr ⟨hd, h1'⟩
      have hdisj : Disjoint P0 P1 := by
        rw [disjoint_filter]
        intro d _ h0 h1
        omega
      rw [hsplit, card_union_of_disjoint hdisj]
      congr 1
      · -- Bijection between `P0` and `motzkinPaths n` via `Fin.tail`
        rw [← ih n (_root_.Nat.lt_succ_self n)]
        let s0 : Icc (-1 : ℤ) 1 := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
        refine card_bij (fun d _ ↦ Fin.tail d) ?_ ?_ ?_
        · intro d hd
          rcases mem_filter.mp hd with ⟨hdp, hd0⟩
          rcases mem_filter.mp hdp with ⟨hdm, hdend⟩
          have hm' := (mem_filter.mp hdm).2
          have hcons : (fun i ↦ (d i : ℤ)) = Fin.cons 0 (fun i ↦ (Fin.tail d i : ℤ)) := by
            ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; simpa using hd0
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩, ?_⟩
          · have := hm' (t + 1) (by omega)
            rwa [hcons, stepPrefixSum_cons, zero_add] at this
          · rwa [hcons, stepPrefixSum_cons, zero_add] at hdend
        · intro d₁ hd₁ d₂ hd₂ htail
          have h0 : d₁ 0 = d₂ 0 :=
            Subtype.ext ((mem_filter.mp hd₁).2.trans (mem_filter.mp hd₂).2.symm)
          exact funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun htail j) i
        · intro e he
          rcases mem_filter.mp he with ⟨hem, heend⟩
          have hm' := (mem_filter.mp hem).2
          let ec : Fin (n + 1) → Icc (-1 : ℤ) 1 := Fin.cons s0 e
          have hfn : (fun i : Fin (n + 1) ↦ (ec i : ℤ)) =
              Fin.cons 0 (fun i : Fin n ↦ (e i : ℤ)) :=
            funext fun i ↦ Fin.cases (by simp [ec, s0]) (fun _ ↦ by simp [ec]) i
          refine ⟨ec, ?_, by simp [ec]⟩
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, rfl⟩
          · intro t ht
            rcases t with _ | t'
            · simp
            · rw [hfn, stepPrefixSum_cons, zero_add]
              exact hm' t' (by omega)
          · rw [hfn, stepPrefixSum_cons, zero_add, heend]
      · -- First-return decomposition of `P1` indexed by `i ∈ range n` (return at step `i + 2`)
        have hret : ∀ d ∈ P1, ∃ i < n,
            stepPrefixSum (fun j ↦ (d j : ℤ)) (i + 2) = 0 ∧
              ∀ t, 1 ≤ t → t < i + 2 → 1 ≤ stepPrefixSum (fun j ↦ (d j : ℤ)) t := by
          classical
          intro d hd
          rcases mem_filter.mp hd with ⟨hdp, hd0⟩
          rcases mem_filter.mp hdp with ⟨hdm, hdend⟩
          have hex : ∃ r, 1 ≤ r ∧ r ≤ n + 1 ∧ stepPrefixSum (fun j ↦ (d j : ℤ)) r = 0 :=
            ⟨n + 1, by omega, le_rfl, hdend⟩
          set r := _root_.Nat.find hex
          have hr_spec : 1 ≤ r ∧ r ≤ n + 1 ∧ stepPrefixSum (fun j ↦ (d j : ℤ)) r = 0 :=
            _root_.Nat.find_spec hex
          have hr_ne1 : r ≠ 1 := by
            intro h1
            have hps : stepPrefixSum (fun j ↦ (d j : ℤ)) 1 = 1 := by
              rw [stepPrefixSum_succ _ (by omega), stepPrefixSum_zero, zero_add]
              exact hd0
            rw [h1, hps] at hr_spec
            omega
          have hr_ge2 : 2 ≤ r := by omega
          have hr_eq : r - 2 + 2 = r := by omega
          refine ⟨r - 2, by omega, by rw [hr_eq]; exact hr_spec.2.2, fun t ht1 htr ↦ ?_⟩
          have hlt_r : t < r := by omega
          have hge0 := (mem_filter.mp hdm).2 t (by omega)
          have hne0 : stepPrefixSum (fun j ↦ (d j : ℤ)) t ≠ 0 := fun h0 ↦
            _root_.Nat.find_min hex hlt_r ⟨ht1, by omega, h0⟩
          omega
        let sPos : Icc (-1 : ℤ) 1 := ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
        let sNeg : Icc (-1 : ℤ) 1 := ⟨-1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
        let stitch (i : ℕ) (hi : i < n)
            (u : Fin i → Icc (-1 : ℤ) 1) (v : Fin (n - 1 - i) → Icc (-1 : ℤ) 1) :
            Fin (n + 1) → Icc (-1 : ℤ) 1 := fun j ↦
          if h0 : (j : ℕ) = 0 then sPos
          else if h1 : (j : ℕ) ≤ i then u ⟨(j : ℕ) - 1, by omega⟩
          else if h2 : (j : ℕ) = i + 1 then sNeg
          else v ⟨(j : ℕ) - (i + 2), by omega⟩
        have hstitch_prefix : ∀ (i : ℕ) (hi : i < n)
            (u : Fin i → Icc (-1 : ℤ) 1) (v : Fin (n - 1 - i) → Icc (-1 : ℤ) 1) (t : ℕ),
            t ≤ n + 1 →
            stepPrefixSum (fun j ↦ (stitch i hi u v j : ℤ)) t =
              if t = 0 then 0
              else if t ≤ i + 1 then 1 + stepPrefixSum (fun j ↦ (u j : ℤ)) (t - 1)
              else stepPrefixSum (fun j ↦ (u j : ℤ)) i +
                stepPrefixSum (fun j ↦ (v j : ℤ)) (t - (i + 2)) := by
          intro i hi u v t ht
          induction t with
          | zero => simp
          | succ s ihs =>
            rw [stepPrefixSum_succ _ (by omega), ihs (by omega)]
            by_cases hs0 : s = 0
            · subst hs0; simp [stitch, sPos]
            · by_cases hs1 : s ≤ i
              · have hst : (stitch i hi u v ⟨s, by omega⟩ : ℤ) = (u ⟨s - 1, by omega⟩ : ℤ) := by
                  simp [stitch, hs0, hs1]
                have hle1 : s ≤ i + 1 := by omega
                have hle2 : s + 1 ≤ i + 1 := by omega
                have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
                rw [ite_eq_right hs0, ite_eq_left hle1, ite_eq_right (_root_.Nat.succ_ne_zero s),
                  ite_eq_left hle2, hst, hsub, stepPrefixSum_succ _ (by omega)]
                ring
              · by_cases hs2 : s = i + 1
                · subst hs2
                  have hst : (stitch i hi u v ⟨i + 1, by omega⟩ : ℤ) = -1 := by
                    simp [stitch, sNeg]
                  have hnle : ¬ i + 1 + 1 ≤ i + 1 := by omega
                  rw [ite_eq_right hs0, ite_eq_left le_rfl,
                    ite_eq_right (_root_.Nat.succ_ne_zero _), ite_eq_right hnle, hst,
                    _root_.Nat.add_sub_cancel, _root_.Nat.sub_self, stepPrefixSum_zero]
                  ring
                · have hgt : i + 1 < s := by omega
                  have hnle1 : ¬ s ≤ i + 1 := by omega
                  have hnle2 : ¬ s + 1 ≤ i + 1 := by omega
                  have hst : (stitch i hi u v ⟨s, by omega⟩ : ℤ) =
                      (v ⟨s - (i + 2), by omega⟩ : ℤ) := by
                    simp [stitch, hs0, hs1, hs2]
                  have hsub : s + 1 - (i + 2) = (s - (i + 2)) + 1 := by omega
                  rw [ite_eq_right hs0, ite_eq_right hnle1,
                    ite_eq_right (_root_.Nat.succ_ne_zero s), ite_eq_right hnle2, hst, hsub,
                    stepPrefixSum_succ _ (by omega)]
                  ring
        let part (i : ℕ) : Finset (Fin (n + 1) → Icc (-1 : ℤ) 1) :=
          P1.filter fun d ↦ stepPrefixSum (fun j ↦ (d j : ℤ)) (i + 2) = 0 ∧
            ∀ t ≤ i + 1, t = 0 ∨ 1 ≤ stepPrefixSum (fun j ↦ (d j : ℤ)) t
        have hbi : P1 = (range n).biUnion part := by
          ext d
          simp only [part, mem_biUnion, mem_range, mem_filter]
          refine ⟨fun hd ↦ ?_, fun ⟨_, _, hd, _⟩ ↦ hd⟩
          rcases hret d hd with ⟨i, hi, h0, hpos⟩
          refine ⟨i, hi, hd, h0, fun t hle ↦ ?_⟩
          rcases eq_or_ne t 0 with rfl | hne
          · exact Or.inl rfl
          · exact Or.inr (hpos t (by omega) (by omega))
        have hpdisj : (range n : Set ℕ).PairwiseDisjoint part := by
          intro i₁ _ i₂ _ hne
          refine Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦ ?_
          rcases (mem_filter.mp hd₁).2 with ⟨hz₁, hp₁⟩
          rcases (mem_filter.mp hd₂).2 with ⟨hz₂, hp₂⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rcases hp₂ (i₁ + 2) (by omega) with h0 | h1 <;> omega
          · rcases hp₁ (i₂ + 2) (by omega) with h0 | h1 <;> omega
        rw [hbi, card_biUnion hpdisj]
        refine sum_congr rfl fun i hi_mem ↦ ?_
        have hi : i < n := mem_range.mp hi_mem
        rw [← ih i (by omega), ← ih (n - 1 - i) (by omega), ← card_product]
        refine (card_bij (fun (p : (Fin i → Icc (-1 : ℤ) 1) × (Fin (n - 1 - i) → Icc (-1 : ℤ) 1))
            _ ↦ stitch i hi p.1 p.2) ?_ ?_ ?_).symm
        · intro ⟨u, v⟩ hp
          rcases mem_product.mp hp with ⟨hu, hv⟩
          rcases mem_filter.mp hu with ⟨hum, hu0⟩
          rcases mem_filter.mp hv with ⟨hvm, hv0⟩
          have hum' := (mem_filter.mp hum).2
          have hvm' := (mem_filter.mp hvm).2
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩, ?_⟩, ?_⟩, ?_, fun t hle ↦ ?_⟩
          · rw [hstitch_prefix i hi u v t ht]
            split_ifs with h0 h1
            · omega
            · linarith [hum' (t - 1) (by omega)]
            · rw [hu0, zero_add]; exact hvm' (t - (i + 2)) (by omega)
          · rw [hstitch_prefix i hi u v (n + 1) le_rfl, ite_eq_right (by omega),
              ite_eq_right (by omega), hu0, zero_add,
              show n + 1 - (i + 2) = n - 1 - i by omega, hv0]
          · simp [stitch, sPos]
          · rw [hstitch_prefix i hi u v (i + 2) (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), hu0, _root_.Nat.sub_self, stepPrefixSum_zero, add_zero]
          · rcases eq_or_ne t 0 with rfl | hne
            · exact Or.inl rfl
            · right
              rw [hstitch_prefix i hi u v t (by omega), ite_eq_right hne, ite_eq_left hle]
              linarith [hum' (t - 1) (by omega)]
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
          refine Prod.ext (funext fun a ↦ ?_) (funext fun b ↦ ?_)
          · have h := congrFun heq ⟨(a : ℕ) + 1, by omega⟩
            have hle : (a : ℕ) + 1 ≤ i := by omega
            simpa [stitch, hle] using h
          · have h := congrFun heq ⟨(b : ℕ) + (i + 2), by omega⟩
            have hnle : ¬ (b : ℕ) + (i + 2) ≤ i := by omega
            have hne : (b : ℕ) + (i + 2) ≠ i + 1 := by omega
            simpa [stitch, hnle, hne] using h
        · intro d hd
          rcases mem_filter.mp hd with ⟨hd1, hz_ret, hpos_ret⟩
          rcases mem_filter.mp hd1 with ⟨hdp, hd0⟩
          rcases mem_filter.mp hdp with ⟨hdm, hdend⟩
          have hdm' := (mem_filter.mp hdm).2
          have hpos' : ∀ t, 1 ≤ t → t ≤ i + 1 → 1 ≤ stepPrefixSum (fun j ↦ (d j : ℤ)) t :=
            fun t ht1 hle ↦ (hpos_ret t hle).resolve_left (by omega)
          have hdi1 : (d ⟨i + 1, by omega⟩ : ℤ) = -1 := by
            have hpre := hpos' (i + 1) (by omega) le_rfl
            have hstep := stepPrefixSum_succ (fun j ↦ (d j : ℤ)) (t := i + 1) (by omega)
            have hb := step_val_bounds (d ⟨i + 1, by omega⟩)
            linarith
          let u : Fin i → Icc (-1 : ℤ) 1 := fun a ↦ d ⟨(a : ℕ) + 1, by omega⟩
          let v : Fin (n - 1 - i) → Icc (-1 : ℤ) 1 := fun b ↦ d ⟨(b : ℕ) + (i + 2), by omega⟩
          have hst_eq : stitch i hi u v = d := by
            funext j
            by_cases h0 : (j : ℕ) = 0
            · have hj : j = 0 := Fin.ext h0
              rw [hj]; exact Subtype.ext (by simpa [stitch, sPos] using hd0.symm)
            · by_cases h1 : (j : ℕ) ≤ i
              · simp only [stitch, h0, ↓reduceDIte, h1, u]
                congr 1; exact Fin.ext (by simp; omega)
              · by_cases h2 : (j : ℕ) = i + 1
                · have hj : j = ⟨i + 1, by omega⟩ := Fin.ext h2
                  have hnle : ¬ i + 1 ≤ i := by omega
                  rw [hj]; exact Subtype.ext (by simp [stitch, hnle, sNeg, hdi1])
                · simp only [stitch, h0, h1, h2, ↓reduceDIte, v]
                  congr 1; exact Fin.ext (by simp; omega)
          have hu0 : stepPrefixSum (fun a ↦ (u a : ℤ)) i = 0 := by
            have h := hstitch_prefix i hi u v (i + 2) (by omega)
            rw [hst_eq, hz_ret, ite_eq_right (by omega), ite_eq_right (by omega),
              _root_.Nat.sub_self, stepPrefixSum_zero, add_zero] at h
            exact h.symm
          have hu_mem : u ∈ motzkinPaths i := by
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩, hu0⟩
            have hp := hpos' (t + 1) (by omega) (by omega)
            have h := hstitch_prefix i hi u v (t + 1) (by omega)
            rw [hst_eq, ite_eq_right (by omega), ite_eq_left (by omega),
              _root_.Nat.add_sub_cancel] at h
            linarith
          have hv_mem : v ∈ motzkinPaths (n - 1 - i) := by
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩, ?_⟩
            · have hm := hdm' (t + (i + 2)) (by omega)
              have h := hstitch_prefix i hi u v (t + (i + 2)) (by omega)
              rw [hst_eq, ite_eq_right (by omega), ite_eq_right (by omega), hu0, zero_add,
                _root_.Nat.add_sub_cancel] at h
              omega
            · have h := hstitch_prefix i hi u v (n + 1) le_rfl
              rw [hst_eq, hdend, ite_eq_right (by omega), ite_eq_right (by omega), hu0, zero_add,
                show n + 1 - (i + 2) = n - 1 - i by omega] at h
              exact h.symm
          exact ⟨(u, v), mem_product.mpr ⟨hu_mem, hv_mem⟩, hst_eq⟩

/-- Meander recurrence: appending a step in `{-1, 0, 1}` to a length-`k` Motzkin meander yields a
length-`(k + 1)` Motzkin meander except when the meander is a Motzkin path and the appended step is
`-1`. -/
theorem card_motzkinMeanders_succ (k : ℕ) :
    (motzkinMeanders (k + 1)).card + motzkin k = 3 * (motzkinMeanders k).card := by
  rw [← card_motzkinPaths k]
  set T : Finset ((Fin k → Icc (-1 : ℤ) 1) × Icc (-1 : ℤ) 1) := motzkinMeanders k ×ˢ univ
  have hcardT : T.card = 3 * (motzkinMeanders k).card := by
    rw [card_product, card_univ, card_Icc_neg_one_one, mul_comm]
  rw [← hcardT]
  let sNeg : Icc (-1 : ℤ) 1 := ⟨-1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set bad := T.filter fun p ↦ stepPrefixSum (fun i ↦ (p.1 i : ℤ)) k = 0 ∧ p.2 = sNeg
  set good := T.filter fun p ↦ ¬ (stepPrefixSum (fun i ↦ (p.1 i : ℤ)) k = 0 ∧ p.2 = sNeg)
  have hpart : good.card + bad.card = T.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not _
  rw [← hpart]
  congr 1
  · -- Bijection between `good` and `motzkinMeanders (k + 1)` via `Fin.snoc`
    refine (card_bij (fun p _ ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_).symm
    · intro ⟨d, a⟩ hp
      rcases mem_filter.mp hp with ⟨hT, hnot⟩
      have hdm := (mem_filter.mp (mem_product.mp hT).1).2
      refine mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩
      let e : Fin (k + 1) → Icc (-1 : ℤ) 1 := Fin.snoc d a
      have hfn : (fun i : Fin (k + 1) ↦ (e i : ℤ)) = Fin.snoc (fun i : Fin k ↦ (d i : ℤ)) (a : ℤ) :=
        funext fun i ↦ Fin.lastCases (by simp [e]) (fun _ ↦ by simp [e]) i
      change 0 ≤ stepPrefixSum (fun i : Fin (k + 1) ↦ (e i : ℤ)) t
      rw [hfn]
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [stepPrefixSum_snoc _ _ (by omega)]; exact hdm t (by omega)
      · rw [stepPrefixSum_snoc_self]
        have hdk := hdm k le_rfl
        have ha := step_val_bounds a
        by_cases ha_neg : (a : ℤ) = -1
        · have hne0 : stepPrefixSum (fun i ↦ (d i : ℤ)) k ≠ 0 := fun h0 ↦
            hnot ⟨h0, Subtype.ext ha_neg⟩
          have hgt : 0 < stepPrefixSum (fun i ↦ (d i : ℤ)) k := lt_of_le_of_ne hdk hne0.symm
          linarith
        · have hnonneg : 0 ≤ (a : ℤ) := lt_of_le_of_ne ha.1 (Ne.symm ha_neg)
          linarith
    · intro ⟨d₁, a₁⟩ _ ⟨d₂, a₂⟩ _ heq
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · simpa using congrFun heq i.castSucc
      · simpa using congrFun heq (Fin.last k)
    · intro e he
      have hem := (mem_filter.mp he).2
      let d : Fin k → Icc (-1 : ℤ) 1 := Fin.init e
      let a : Icc (-1 : ℤ) 1 := e (Fin.last k)
      have hsnoc : Fin.snoc d a = e := Fin.snoc_init_self e
      have hfn : (fun i ↦ (e i : ℤ)) = Fin.snoc (fun i ↦ (d i : ℤ)) (a : ℤ) := by
        rw [← hsnoc]; ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
      have hd_mem : d ∈ motzkinMeanders k := by
        refine mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩
        have := hem t (by omega)
        rwa [hfn, stepPrefixSum_snoc _ _ ht] at this
      refine ⟨(d, a), mem_filter.mpr ⟨mem_product.mpr ⟨hd_mem, mem_univ _⟩, ?_⟩, hsnoc⟩
      rintro ⟨h0, ha_eq⟩
      have := hem (k + 1) le_rfl
      rw [hfn, stepPrefixSum_snoc_self, h0, show a = sNeg from ha_eq] at this
      simp [sNeg] at this
  · -- Bijection between `bad` and `motzkinPaths k`
    refine (card_bij (fun p _ ↦ p.1) ?_ ?_ ?_).symm
    · intro ⟨d, a⟩ hp
      rcases mem_filter.mp hp with ⟨hT, h0, _⟩
      exact mem_filter.mpr ⟨(mem_product.mp hT).1, h0⟩
    · intro ⟨d₁, a₁⟩ hp₁ ⟨d₂, a₂⟩ hp₂ hd
      exact Prod.ext hd ((mem_filter.mp hp₁).2.2.trans (mem_filter.mp hp₂).2.2.symm)
    · intro d hd
      rcases mem_filter.mp hd with ⟨hdm, h0⟩
      exact ⟨(d, sNeg), mem_filter.mpr ⟨mem_product.mpr ⟨hdm, mem_univ _⟩, h0, rfl⟩, rfl⟩

/-- Closed-form identity linking Motzkin meanders of length `t` to Motzkin numbers:
`(motzkinMeanders t).card + ∑ k ∈ range t, motzkin k * 3 ^ (t - 1 - k) = 3 ^ t`. -/
theorem card_motzkinMeanders_add_sum (t : ℕ) :
    (motzkinMeanders t).card + ∑ k ∈ range t, motzkin k * 3 ^ (t - 1 - k) = 3 ^ t := by
  induction t with
  | zero => simp [motzkinMeanders]
  | succ s ih =>
    have hsum : ∑ k ∈ range (s + 1), motzkin k * 3 ^ (s - k) =
        3 * (∑ k ∈ range s, motzkin k * 3 ^ (s - 1 - k)) + motzkin s := by
      rw [sum_range_succ, _root_.Nat.sub_self, pow_zero, mul_one, mul_sum]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have hlt : k < s := mem_range.mp hk
      have hexp : s - k = (s - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [_root_.Nat.add_sub_cancel, hsum, ← add_assoc, add_right_comm, card_motzkinMeanders_succ,
      ← mul_add, ih, pow_succ']

/-- The finite set of bounded king paths of length `n` on `Fin n`: trajectories `c : Fin n → Fin n`
that change by at most `1` between consecutive rows. -/
@[expose]
def boundedKingPaths (n : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter fun c ↦ ∀ (r : Fin n) (hr : (r : ℕ) + 1 < n),
    |(c ⟨(r : ℕ) + 1, hr⟩ : ℤ) - (c r : ℤ)| ≤ 1

theorem mem_boundedKingPaths {n : ℕ} {c : Fin n → Fin n} :
    c ∈ boundedKingPaths n ↔
      ∀ (r : Fin n) (hr : (r : ℕ) + 1 < n), |(c ⟨(r : ℕ) + 1, hr⟩ : ℤ) - (c r : ℤ)| ≤ 1 := by
  simp [boundedKingPaths]

/-- Unconstrained trajectory position at step `t` starting at `c₀` with ternary steps `d`. -/
private def trajPos {m : ℕ} (c₀ : ℕ) (d : Fin m → Icc (-1 : ℤ) 1) (t : ℕ) : ℤ :=
  (c₀ : ℤ) + stepPrefixSum (fun i ↦ (d i : ℤ)) t

private lemma stepPrefixSum_rev {t : ℕ} (e : Fin t → ℤ) {s : ℕ} (hs : s ≤ t) :
    stepPrefixSum (fun j : Fin t ↦ -e (Fin.rev j)) s =
      stepPrefixSum e (t - s) - stepPrefixSum e t := by
  induction s with
  | zero => simp
  | succ r ihr =>
    have hr : r < t := by omega
    rw [stepPrefixSum_succ _ hr, ihr (by omega)]
    have hsub : t - r = (t - (r + 1)) + 1 := by omega
    have hstep := stepPrefixSum_succ e (t := t - (r + 1)) (by omega)
    have hrev : Fin.rev (⟨r, hr⟩ : Fin t) = ⟨t - (r + 1), by omega⟩ := by
      ext; simp [Fin.rev]
    rw [hrev, hsub, hstep]
    ring

/-- **Mertens' bounded king-path formula**: for every `n ≥ 2`, the number of bounded king paths
`c : Fin n → Fin n` equals
`(n + 2) * 3 ^ (n - 2) + 2 * ∑ k ∈ range (n - 2), motzkin k * (n - k - 2) * 3 ^ (n - k - 3)`. -/
theorem card_boundedKingPaths_eq_motzkin_sum {n : ℕ} (hn : 2 ≤ n) :
    (boundedKingPaths n).card =
      (n + 2) * 3 ^ (n - 2) +
        2 * ∑ k ∈ range (n - 2), motzkin k * (n - k - 2) * 3 ^ (n - k - 3) := by
  set m := n - 1
  have hn_eq : n = m + 1 := by omega
  -- Consider all pairs `(c₀, d) : Fin n × (Fin m → Icc (-1 : ℤ) 1)` of cardinality `n * 3 ^ m`.
  let U : Finset (Fin n × (Fin m → Icc (-1 : ℤ) 1)) := univ
  have hU_card : U.card = n * 3 ^ m := by
    simp [U]
  let inRange (p : Fin n × (Fin m → Icc (-1 : ℤ) 1)) (t : ℕ) : Prop :=
    0 ≤ trajPos (p.1 : ℕ) p.2 t ∧ trajPos (p.1 : ℕ) p.2 t < (n : ℤ)
  classical
  set valid := U.filter fun p ↦ ∀ t ≤ m, inRange p t
  let exitLow (t : ℕ) := U.filter fun p ↦
    (∀ s ≤ t, inRange p s) ∧ trajPos (p.1 : ℕ) p.2 (t + 1) < 0
  let exitHigh (t : ℕ) := U.filter fun p ↦
    (∀ s ≤ t, inRange p s) ∧ (n : ℤ) ≤ trajPos (p.1 : ℕ) p.2 (t + 1)
  -- Step 1: `(boundedKingPaths n).card = valid.card`
  have hvalid_card : (boundedKingPaths n).card = valid.card := by
    refine (card_bij (fun (p : Fin n × (Fin m → Icc (-1 : ℤ) 1)) hp ↦ fun r : Fin n ↦
        ⟨(trajPos (p.1 : ℕ) p.2 (r : ℕ)).toNat, by
          have hr := (mem_filter.mp hp).2 (r : ℕ) (by omega)
          omega⟩) ?_ ?_ ?_).symm
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, fun r hr ↦ ?_⟩
      have h1 := hp' (r : ℕ) (by omega)
      have h2 := hp' ((r : ℕ) + 1) (by omega)
      have hval1 : ((trajPos (p.1 : ℕ) p.2 (r : ℕ)).toNat : ℤ) = trajPos (p.1 : ℕ) p.2 (r : ℕ) :=
        Int.toNat_of_nonneg h1.1
      have hval2 : ((trajPos (p.1 : ℕ) p.2 ((r : ℕ) + 1)).toNat : ℤ) =
          trajPos (p.1 : ℕ) p.2 ((r : ℕ) + 1) :=
        Int.toNat_of_nonneg h2.1
      rw [hval1, hval2]
      have hdiff : trajPos (p.1 : ℕ) p.2 ((r : ℕ) + 1) - trajPos (p.1 : ℕ) p.2 (r : ℕ) =
          (p.2 ⟨(r : ℕ), by omega⟩ : ℤ) := by
        simp [trajPos, stepPrefixSum_succ _ (by omega : (r : ℕ) < m)]
      rw [hdiff, abs_le]
      exact step_val_bounds (p.2 ⟨(r : ℕ), by omega⟩)
    · intro ⟨c₁, d₁⟩ hp₁ ⟨c₂, d₂⟩ hp₂ heq
      have hc : c₁ = c₂ := by
        have h0 := congrArg (fun f : Fin n → Fin n ↦ (f ⟨0, by omega⟩ : ℕ)) heq
        simp only [trajPos, stepPrefixSum_zero, add_zero, Int.toNat_natCast] at h0
        exact Fin.ext h0
      subst hc
      refine Prod.ext rfl (funext fun i ↦ Subtype.ext ?_)
      have hi1 := (mem_filter.mp hp₁).2 (i : ℕ) (by omega)
      have hi1' := (mem_filter.mp hp₁).2 ((i : ℕ) + 1) (by omega)
      have hi2 := (mem_filter.mp hp₂).2 (i : ℕ) (by omega)
      have hi2' := (mem_filter.mp hp₂).2 ((i : ℕ) + 1) (by omega)
      have hr := congrArg (fun f : Fin n → Fin n ↦ (f ⟨(i : ℕ), by omega⟩ : ℤ)) heq
      have hr' := congrArg (fun f : Fin n → Fin n ↦ (f ⟨(i : ℕ) + 1, by omega⟩ : ℤ)) heq
      simp only [Int.toNat_of_nonneg hi1.1, Int.toNat_of_nonneg hi1'.1,
        Int.toNat_of_nonneg hi2.1, Int.toNat_of_nonneg hi2'.1] at hr hr'
      have hs1 := stepPrefixSum_succ (fun j ↦ (d₁ j : ℤ)) i.isLt
      have hs2 := stepPrefixSum_succ (fun j ↦ (d₂ j : ℤ)) i.isLt
      simp only [trajPos] at hr hr'
      linarith
    · intro c hc
      have hstep := (mem_filter.mp hc).2
      let d : Fin m → Icc (-1 : ℤ) 1 := fun i ↦
        ⟨(c ⟨(i : ℕ) + 1, by omega⟩ : ℤ) - (c ⟨(i : ℕ), by omega⟩ : ℤ),
          mem_Icc.mpr (abs_le.mp (hstep ⟨(i : ℕ), by omega⟩ (by dsimp; omega)))⟩
      have htraj : ∀ t (ht : t < n), trajPos (c ⟨0, by omega⟩ : ℕ) d t = (c ⟨t, ht⟩ : ℤ) := by
        intro t ht
        induction t with
        | zero => simp [trajPos]
        | succ r ihr =>
          simp only [trajPos, stepPrefixSum_succ _ (by omega : r < m)]
          have := ihr (by omega)
          simp only [trajPos] at this
          simp only [d]
          linarith
      refine ⟨(c ⟨0, by omega⟩, d), mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩, funext fun r ↦ ?_⟩
      · dsimp only [inRange]
        rw [htraj t (by omega)]
        exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (c ⟨t, by omega⟩).isLt⟩
      · ext
        simp [htraj (r : ℕ) r.isLt]
  -- Step 2: reflection symmetry `(exitHigh t).card = (exitLow t).card`
  have hsymm : ∀ t < m, (exitHigh t).card = (exitLow t).card := by
    intro t _
    let flip (p : Fin n × (Fin m → Icc (-1 : ℤ) 1)) : Fin n × (Fin m → Icc (-1 : ℤ) 1) :=
      (⟨n - 1 - (p.1 : ℕ), by omega⟩,
        fun i ↦ ⟨-(p.2 i : ℤ), mem_Icc.mpr ⟨by linarith [(step_val_bounds (p.2 i)).2],
          by linarith [(step_val_bounds (p.2 i)).1]⟩⟩)
    have hflip_traj : ∀ p s, trajPos ((flip p).1 : ℕ) (flip p).2 s =
        (n - 1 : ℤ) - trajPos (p.1 : ℕ) p.2 s := by
      intro p s
      have hc : (((n - 1 - (p.1 : ℕ) : ℕ) : ℤ)) = (n : ℤ) - 1 - (p.1 : ℕ) := by
        have := p.1.isLt; omega
      have hs : stepPrefixSum (fun i ↦ ((flip p).2 i : ℤ)) s =
          -stepPrefixSum (fun i ↦ (p.2 i : ℤ)) s := by
        simp only [stepPrefixSum, flip, ← sum_neg_distrib]
        refine sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      simp only [trajPos, flip, hc, hs]
      ring
    refine card_bij (fun p _ ↦ flip p) ?_ ?_ ?_
    · intro p hp
      rcases (mem_filter.mp hp).2 with ⟨hin, hout⟩
      refine mem_filter.mpr ⟨mem_univ _, fun s hs ↦ ?_, ?_⟩
      · have := hin s hs; simp only [inRange, hflip_traj] at this ⊢; omega
      · rw [hflip_traj]; omega
    · intro ⟨c₁, d₁⟩ _ ⟨c₂, d₂⟩ _ heq
      have hc : c₁ = c₂ := by
        have h1 := congrArg (fun q ↦ (q.1 : ℕ)) heq
        dsimp [flip] at h1
        have := c₁.isLt; have := c₂.isLt; exact Fin.ext (by omega)
      refine Prod.ext hc (funext fun i ↦ Subtype.ext ?_)
      have hi := congrArg (fun q : Fin n × (Fin m → Icc (-1 : ℤ) 1) ↦ (q.2 i : ℤ)) heq
      simp only [flip] at hi; linarith
    · intro p hp
      rcases (mem_filter.mp hp).2 with ⟨hin, hout⟩
      refine ⟨flip p, mem_filter.mpr ⟨mem_univ _, fun s hs ↦ ?_, ?_⟩, ?_⟩
      · have := hin s hs; simp only [inRange, hflip_traj] at this ⊢; omega
      · rw [hflip_traj]; omega
      · rcases p with ⟨c, d⟩
        refine Prod.ext (Fin.ext (by dsimp [flip]; have := c.isLt; omega))
          (funext fun i ↦ Subtype.ext (by simp [flip]))
  -- Step 3: `(exitLow t).card = (motzkinMeanders t).card * 3 ^ (m - 1 - t)` for `t < m`
  have hexitLow_card : ∀ t < m,
      (exitLow t).card = (motzkinMeanders t).card * 3 ^ (m - 1 - t) := by
    intro t ht
    let tailSet : Finset (Fin (m - 1 - t) → Icc (-1 : ℤ) 1) := univ
    have htail : tailSet.card = 3 ^ (m - 1 - t) := by
      simp [tailSet]
    rw [← htail, ← card_product]
    let sNeg : Icc (-1 : ℤ) 1 := ⟨-1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let build (q : (Fin t → Icc (-1 : ℤ) 1) × (Fin (m - 1 - t) → Icc (-1 : ℤ) 1))
        (hq : q ∈ motzkinMeanders t ×ˢ tailSet) :
        Fin n × (Fin m → Icc (-1 : ℤ) 1) :=
      let e := q.1
      let w := q.2
      have he_nonneg : 0 ≤ stepPrefixSum (fun i ↦ (e i : ℤ)) t :=
        (mem_filter.mp (mem_product.mp hq).1).2 t le_rfl
      have he_le : stepPrefixSum (fun i ↦ (e i : ℤ)) t ≤ (t : ℤ) := by
        rw [stepPrefixSum_self]
        calc ∑ i : Fin t, (e i : ℤ) ≤ ∑ _i : Fin t, (1 : ℤ) :=
              sum_le_sum fun i _ ↦ (step_val_bounds (e i)).2
          _ = (t : ℤ) := by simp
      (⟨(stepPrefixSum (fun i ↦ (e i : ℤ)) t).toNat, by omega⟩,
        fun j : Fin m ↦
          if h1 : (j : ℕ) < t then
            ⟨-(e (Fin.rev ⟨(j : ℕ), h1⟩) : ℤ),
              mem_Icc.mpr ⟨by linarith [(step_val_bounds (e (Fin.rev ⟨(j : ℕ), h1⟩))).2],
                by linarith [(step_val_bounds (e (Fin.rev ⟨(j : ℕ), h1⟩))).1]⟩⟩
          else if h2 : (j : ℕ) = t then sNeg
          else w ⟨(j : ℕ) - (t + 1), by omega⟩)
    have hbuild_traj : ∀ q hq s, s ≤ t →
        trajPos ((build q hq).1 : ℕ) (build q hq).2 s =
          stepPrefixSum (fun i ↦ (q.1 i : ℤ)) (t - s) := by
      intro q hq s hs
      have he0 : 0 ≤ stepPrefixSum (fun i ↦ (q.1 i : ℤ)) t :=
        (mem_filter.mp (mem_product.mp hq).1).2 t le_rfl
      have hc0 : (((build q hq).1 : ℕ) : ℤ) = stepPrefixSum (fun i ↦ (q.1 i : ℤ)) t :=
        Int.toNat_of_nonneg he0
      have hps : stepPrefixSum (fun j ↦ ((build q hq).2 j : ℤ)) s =
          stepPrefixSum (fun j : Fin t ↦ -(q.1 (Fin.rev j) : ℤ)) s := by
        induction s with
        | zero => simp
        | succ r ihr =>
          rw [stepPrefixSum_succ _ (by omega), stepPrefixSum_succ _ (by omega), ihr (by omega)]
          have hr : r < t := by omega
          simp [build, hr]
      rw [trajPos, hc0, hps, stepPrefixSum_rev (fun i : Fin t ↦ (q.1 i : ℤ)) hs]
      ring
    refine (card_bij build ?_ ?_ ?_).symm
    · intro q hq
      have hem := (mem_filter.mp (mem_product.mp hq).1).2
      refine mem_filter.mpr ⟨mem_univ _, fun s hs ↦ ?_, ?_⟩
      · dsimp only [inRange]
        rw [hbuild_traj q hq s hs]
        have hle' : stepPrefixSum (fun i ↦ (q.1 i : ℤ)) (t - s) ≤ (t : ℤ) := by
          calc ∑ i : Fin t, (if (i : ℕ) < t - s then (q.1 i : ℤ) else 0)
              ≤ ∑ _i : Fin t, (1 : ℤ) := sum_le_sum fun i _ ↦ by
                split_ifs
                · exact (step_val_bounds (q.1 i)).2
                · omega
            _ = (t : ℤ) := by simp
        exact ⟨hem (t - s) (by omega), by omega⟩
      · rw [trajPos, stepPrefixSum_succ _ ht]
        have := hbuild_traj q hq t le_rfl
        rw [trajPos, _root_.Nat.sub_self, stepPrefixSum_zero] at this
        have hbt : ((build q hq).2 ⟨t, ht⟩ : ℤ) = -1 := by simp [build, sNeg]
        omega
    · intro ⟨e₁, w₁⟩ hq₁ ⟨e₂, w₂⟩ hq₂ heq
      refine Prod.ext (funext fun a ↦ Subtype.ext ?_) (funext fun b ↦ Subtype.ext ?_)
      · have hj := congrArg (fun p : Fin n × (Fin m → Icc (-1 : ℤ) 1) ↦
            (p.2 ⟨(Fin.rev a : ℕ), by omega⟩ : ℤ)) heq
        have hlt : (Fin.rev a : ℕ) < t := (Fin.rev a).isLt
        simp only [build, hlt, ↓reduceDIte] at hj
        have hrev : Fin.rev (⟨(Fin.rev a : ℕ), hlt⟩ : Fin t) = a := Fin.rev_rev a
        rw [hrev] at hj
        linarith
      · have hj := congrArg (fun p ↦ (p.2 ⟨(b : ℕ) + (t + 1), by omega⟩ : ℤ)) heq
        have hnlt : ¬ (b : ℕ) + (t + 1) < t := by omega
        have hne : (b : ℕ) + (t + 1) ≠ t := by omega
        simpa [build, hnlt, hne] using hj
    · intro ⟨c₀, d⟩ hp
      rcases (mem_filter.mp hp).2 with ⟨hin, hout⟩
      have hstep : trajPos (c₀ : ℕ) d (t + 1) = trajPos (c₀ : ℕ) d t + (d ⟨t, ht⟩ : ℤ) := by
        simp only [trajPos]
        rw [stepPrefixSum_succ _ ht]
        ring
      have hb := step_val_bounds (d ⟨t, ht⟩)
      have hzt : trajPos (c₀ : ℕ) d t = 0 := by
        have ht0 := (hin t le_rfl).1
        linarith
      have hdt : (d ⟨t, ht⟩ : ℤ) = -1 := by
        linarith
      let e : Fin t → Icc (-1 : ℤ) 1 := fun a ↦
        let idx : Fin m := ⟨(Fin.rev a : ℕ), by omega⟩
        ⟨-(d idx : ℤ), mem_Icc.mpr ⟨by linarith [(step_val_bounds (d idx)).2],
          by linarith [(step_val_bounds (d idx)).1]⟩⟩
      let w : Fin (m - 1 - t) → Icc (-1 : ℤ) 1 := fun b ↦ d ⟨(b : ℕ) + (t + 1), by omega⟩
      have he_ps : ∀ s ≤ t, stepPrefixSum (fun i ↦ (e i : ℤ)) s =
          trajPos (c₀ : ℕ) d (t - s) := by
        intro s hs
        have hrev_eq := stepPrefixSum_rev (fun i : Fin t ↦ (d ⟨(i : ℕ), by omega⟩ : ℤ)) hs
        have hsub_ps : ∀ u ≤ t,
            stepPrefixSum (fun i : Fin t ↦ (d ⟨(i : ℕ), by omega⟩ : ℤ)) u =
              stepPrefixSum (fun j : Fin m ↦ (d j : ℤ)) u := by
          intro u hu
          induction u with
          | zero => simp
          | succ r ihr =>
            rw [stepPrefixSum_succ _ (by omega), stepPrefixSum_succ _ (by omega), ihr (by omega)]
        have he_eq : (fun i : Fin t ↦ (e i : ℤ)) =
            (fun i : Fin t ↦ -(d ⟨(Fin.rev i : ℕ), by omega⟩ : ℤ)) := rfl
        rw [he_eq, hrev_eq, hsub_ps _ (by omega), hsub_ps _ le_rfl]
        simp only [trajPos] at hzt ⊢
        linarith
      have hq_mem : (e, w) ∈ motzkinMeanders t ×ˢ tailSet :=
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun s hs ↦ by
          rw [he_ps s hs]; exact (hin (t - s) (by omega)).1⟩, mem_univ _⟩
      refine ⟨(e, w), hq_mem, Prod.ext ?_ (funext fun j ↦ Subtype.ext ?_)⟩
      · ext
        dsimp [build]
        rw [he_ps t le_rfl, _root_.Nat.sub_self]
        simp [trajPos]
      · dsimp [build]
        by_cases h1 : (j : ℕ) < t
        · simp [h1, e]
        · by_cases h2 : (j : ℕ) = t
          · have hj : j = ⟨t, ht⟩ := Fin.ext h2
            subst hj; simp [sNeg, hdt]
          · simp only [h1, h2, ↓reduceDIte, w]
            congr 2; exact Fin.ext (by dsimp; omega)
  -- Step 4: Partition `U = valid ⊔ ⊔_{t < m} exitLow t ⊔ ⊔_{t < m} exitHigh t`
  set allLow := (range m).biUnion exitLow
  set allHigh := (range m).biUnion exitHigh
  have hpartU : U = valid ∪ (allLow ∪ allHigh) := by
    ext p
    simp only [U, valid, allLow, allHigh, exitLow, exitHigh, mem_univ, mem_union, mem_biUnion,
      mem_range, mem_filter, true_and, true_iff]
    by_cases hv : ∀ t ≤ m, inRange p t
    · exact Or.inl hv
    · right
      push Not at hv
      have hex : ∃ r ≤ m, ¬ inRange p r := hv
      set r := _root_.Nat.find hex
      have hr : r ≤ m ∧ ¬ inRange p r := _root_.Nat.find_spec hex
      have hr0 : r ≠ 0 := by
        intro h0; apply hr.2
        dsimp only [inRange]; rw [h0]; exact ⟨by simp [trajPos], by simp [trajPos, p.1.isLt]⟩
      have hprev : ∀ s ≤ r - 1, inRange p s := fun s hs ↦
        of_not_not fun hn ↦ _root_.Nat.find_min hex (by omega) ⟨by omega, hn⟩
      have hnot : ¬ inRange p ((r - 1) + 1) := by
        have heq_r : r - 1 + 1 = r := by omega
        rw [heq_r]; exact hr.2
      simp only [inRange, not_and_or, not_le, not_lt] at hnot
      rcases hnot with hlow | hhigh
      · exact Or.inl ⟨r - 1, by omega, hprev, hlow⟩
      · exact Or.inr ⟨r - 1, by omega, hprev, hhigh⟩
  have hdisj_low : (range m : Set ℕ).PairwiseDisjoint exitLow := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases (mem_filter.mp hp₁).2 with ⟨hin₁, hout₁⟩
    rcases (mem_filter.mp hp₂).2 with ⟨hin₂, hout₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hin₂ (t₁ + 1) (by omega)).1; omega
    · have := (hin₁ (t₂ + 1) (by omega)).1; omega
  have hdisj_high : (range m : Set ℕ).PairwiseDisjoint exitHigh := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases (mem_filter.mp hp₁).2 with ⟨hin₁, hout₁⟩
    rcases (mem_filter.mp hp₂).2 with ⟨hin₂, hout₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hin₂ (t₁ + 1) (by omega)).2; omega
    · have := (hin₁ (t₂ + 1) (by omega)).2; omega
  have hdisj_lh : Disjoint allLow allHigh := by
    rw [disjoint_left]
    intro p h₁ h₂
    rcases mem_biUnion.mp h₁ with ⟨t₁, _, hp₁⟩
    rcases mem_biUnion.mp h₂ with ⟨t₂, _, hp₂⟩
    rcases (mem_filter.mp hp₁).2 with ⟨hin₁, hout₁⟩
    rcases (mem_filter.mp hp₂).2 with ⟨hin₂, hout₂⟩
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have := (hin₂ (t₁ + 1) (by omega)).1; omega
    · omega
    · have := (hin₁ (t₂ + 1) (by omega)).2; omega
  have hdisj_v : Disjoint valid (allLow ∪ allHigh) := by
    rw [disjoint_left]
    intro p hv h
    have hv' := (mem_filter.mp hv).2
    rcases mem_union.mp h with hl | hh
    · rcases mem_biUnion.mp hl with ⟨t, ht, hp⟩
      have := (hv' (t + 1) (by have := mem_range.mp ht; omega)).1
      have := (mem_filter.mp hp).2.2; omega
    · rcases mem_biUnion.mp hh with ⟨t, ht, hp⟩
      have := (hv' (t + 1) (by have := mem_range.mp ht; omega)).2
      have := (mem_filter.mp hp).2.2; omega
  have htotal : n * 3 ^ m =
      valid.card + 2 * ∑ t ∈ range m, (motzkinMeanders t).card * 3 ^ (m - 1 - t) := by
    rw [← hU_card, hpartU, card_union_of_disjoint hdisj_v, card_union_of_disjoint hdisj_lh,
      card_biUnion hdisj_low, card_biUnion hdisj_high]
    have heq_hl : ∑ t ∈ range m, (exitHigh t).card = ∑ t ∈ range m, (exitLow t).card :=
      sum_congr rfl fun t ht ↦ hsymm t (mem_range.mp ht)
    have heq_low : ∑ t ∈ range m, (exitLow t).card =
        ∑ t ∈ range m, (motzkinMeanders t).card * 3 ^ (m - 1 - t) :=
      sum_congr rfl fun t ht ↦ hexitLow_card t (mem_range.mp ht)
    rw [heq_hl, heq_low, two_mul]
  -- Step 5: Substitute `(motzkinMeanders t).card + ∑_{k<t} M_k 3^{t-1-k} = 3^t` and swap sums!
  have hmeander_sum :
      (∑ t ∈ range m, (motzkinMeanders t).card * 3 ^ (m - 1 - t)) +
        ∑ k ∈ range (m - 1), motzkin k * (m - 1 - k) * 3 ^ (m - 2 - k) =
      m * 3 ^ (m - 1) := by
    have h1 : ∑ t ∈ range m,
        ((motzkinMeanders t).card + ∑ k ∈ range t, motzkin k * 3 ^ (t - 1 - k)) *
          3 ^ (m - 1 - t) = m * 3 ^ (m - 1) := by
      calc ∑ t ∈ range m,
            ((motzkinMeanders t).card + ∑ k ∈ range t, motzkin k * 3 ^ (t - 1 - k)) *
              3 ^ (m - 1 - t)
          = ∑ t ∈ range m, 3 ^ t * 3 ^ (m - 1 - t) :=
            sum_congr rfl fun t _ ↦ by rw [card_motzkinMeanders_add_sum]
        _ = ∑ t ∈ range m, 3 ^ (m - 1) := sum_congr rfl fun t ht ↦ by
            rw [← pow_add]; congr 1; have := mem_range.mp ht; omega
        _ = m * 3 ^ (m - 1) := by simp
    simp_rw [add_mul, sum_mul] at h1
    rw [sum_add_distrib] at h1
    rw [← h1]
    congr 1
    -- Double sum identity: `∑_{t < m} ∑_{k < t} M_k * 3^(m - 2 - k) = ∑_{k < m - 1} M_k * (m - 1 -
    -- k) * 3^(m - 2 - k)`
    have hinner : ∑ t ∈ range m, ∑ k ∈ range t, motzkin k * 3 ^ (t - 1 - k) * 3 ^ (m - 1 - t) =
        ∑ t ∈ range m, ∑ k ∈ range t, motzkin k * 3 ^ (m - 2 - k) :=
      sum_congr rfl fun t ht ↦ sum_congr rfl fun k hk ↦ by
        rw [mul_assoc, ← pow_add]; congr 2
        have := mem_range.mp ht; have := mem_range.mp hk; omega
    rw [hinner]
    have hdsum : ∀ r : ℕ,
        ∑ k ∈ range r, motzkin k * (r - k) * 3 ^ (r - 1 - k) =
          ∑ t ∈ range (r + 1), ∑ k ∈ range t, motzkin k * 3 ^ (r - 1 - k) := by
      intro r
      induction r with
      | zero => simp
      | succ q ihq =>
        simp only [_root_.Nat.add_sub_cancel]
        rw [sum_range_succ (fun t ↦ ∑ k ∈ range t, motzkin k * 3 ^ (q - k)) (q + 1)]
        have hprev : ∑ t ∈ range (q + 1), ∑ k ∈ range t, motzkin k * 3 ^ (q - k) =
            3 * ∑ t ∈ range (q + 1), ∑ k ∈ range t, motzkin k * 3 ^ (q - 1 - k) := by
          rw [mul_sum]
          refine sum_congr rfl fun t ht ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          have h1 := mem_range.mp ht
          have h2 := mem_range.mp hk
          have hexp : q - k = (q - 1 - k) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hprev, ← ihq, sum_range_succ (fun k ↦ motzkin k * (q + 1 - k) * 3 ^ (q - k)) q,
          sum_range_succ (fun k ↦ motzkin k * 3 ^ (q - k)) q, mul_sum, ← add_assoc,
          ← sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun k hk ↦ ?_
          have hlt : k < q := mem_range.mp hk
          have hexp : q - k = (q - 1 - k) + 1 := by omega
          have hcoef : q + 1 - k = (q - k) + 1 := by omega
          calc motzkin k * (q + 1 - k) * 3 ^ (q - k)
              = motzkin k * (q - k) * 3 ^ (q - k) + motzkin k * 3 ^ (q - k) := by
                rw [hcoef]; ring
            _ = 3 * (motzkin k * (q - k) * 3 ^ (q - 1 - k)) + motzkin k * 3 ^ (q - k) := by
                congr 1; rw [hexp, pow_succ]; ring
        · rw [show q + 1 - q = 1 by omega, mul_one]
    have hmr := hdsum (m - 1)
    rw [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at hmr
    exact hmr
  -- Combine `htotal` and `hmeander_sum`
  rw [hvalid_card]
  have hm1 : m - 1 = n - 2 := by omega
  have h3m : n * 3 ^ m = 3 * n * 3 ^ (n - 2) := by
    have hexp : m = (n - 2) + 1 := by omega
    rw [hexp, pow_succ]; ring
  have hsub_eq : ∑ k ∈ range (m - 1), motzkin k * (m - 1 - k) * 3 ^ (m - 2 - k) =
      ∑ k ∈ range (n - 2), motzkin k * (n - k - 2) * 3 ^ (n - k - 3) := by
    rw [hm1]
    refine sum_congr rfl fun k _ ↦ by
      rw [show n - 2 - k = n - k - 2 by omega, show m - 2 - k = n - k - 3 by omega]
  have hm_val : m = n - 1 := rfl
  have hsum_m : ∑ t ∈ range m, (motzkinMeanders t).card * 3 ^ (m - 1 - t) =
      ∑ t ∈ range (n - 1), (motzkinMeanders t).card * 3 ^ (n - 2 - t) := by
    rw [hm1, hm_val]
  rw [h3m, hsum_m] at htotal
  rw [hsub_eq, hm1, hm_val] at hmeander_sum
  have hlin : (n + 2) * 3 ^ (n - 2) + 2 * ((n - 1) * 3 ^ (n - 2)) = 3 * n * 3 ^ (n - 2) := by
    rw [← mul_assoc, ← add_mul, show n + 2 + 2 * (n - 1) = 3 * n by omega]
  omega

example : (boundedKingPaths 3).card = 17 := by
  rw [card_boundedKingPaths_eq_motzkin_sum (by omega)]
  simp

end PaperLib.BoundedKingPath
