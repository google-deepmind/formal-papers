module

public import PaperLib.Combinatorics.Enumerative.TreeLukasiewicz.OrderedTree
public import PaperLib.Combinatorics.Enumerative.LukasiewiczSeries

import Mathlib.Tactic.FinCases

/-!
# Pre-Order Bijection Between Rooted Ordered Trees and Łukasiewicz Paths

This module establishes the explicit computable pre-order traversal bijection between finite
rooted ordered Ulam–Harris trees on $n + 1$ vertices (`ProbabilityTheory.IsRootedOrderedTree`) and
Łukasiewicz lattice paths of length $n$ (`LukasiewiczPath n`), together with Catalan enumeration,
stepwise outdegree correspondence, and multiplicative path-weight bridge identities:

1. **First-passage Łukasiewicz decompositions**:
   recursive decompositions of `LukasiewiczPath (m + 1)` by initial step `steps 0 = 0` or
   `steps 0 = k + 1` via first drop below height `k + 1`.
2. **Pre-order bijection and Catalan enumeration**:
   `Combinatorics.orderedTreeEquivLukasiewiczPath` and
   `ProbabilityTheory.card_finsetRootedOrderedTrees`.
3. **Outdegree preservation and weight bridges**:
   `Combinatorics.steps_orderedTreeEquivLukasiewiczPath`,
   `Combinatorics.treeOffspringCount_treePreOrder_last`,
   `Combinatorics.card_filter_treeOffspringCount_succ`,
   `Combinatorics.card_filter_treeOffspringCount_zero`,
   `Combinatorics.orderedTreeWeight_eq_pow_totalDownCount_mul_upWeight`, and
   `Combinatorics.orderedTreeWeight_eq_mul_weight`.

## Main declarations

- `Combinatorics.orderedTreeEquivLukasiewiczPath`
- `Combinatorics.steps_orderedTreeEquivLukasiewiczPath`
- `Combinatorics.treeOffspringCount_treePreOrder_last`
- `Combinatorics.card_filter_treeOffspringCount_succ`
- `Combinatorics.card_filter_treeOffspringCount_zero`
- `Combinatorics.orderedTreeWeight_eq_pow_totalDownCount_mul_upWeight`
- `Combinatorics.orderedTreeWeight_eq_mul_weight`
- `ProbabilityTheory.card_finsetRootedOrderedTrees`

## References

* Víctor J. Maciá, *Galton-Watson processes, simple varieties of trees and Khinchin families*,
  arXiv:2506.18370 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Combinatorics

open ProbabilityTheory

section PathFirstPassage

private def pathHeadZeroEquiv (m : ℕ) :
    { p : LukasiewiczPath (m + 1) // p.steps 0 = 0 } ≃ LukasiewiczPath m where
  toFun p :=
    have hp1 : p.val.prefixHeight 1 = 0 := by
      have h := p.val.intCast_prefixHeight_succ (Nat.succ_pos m)
      change (p.val.prefixHeight 1 : ℤ) = (p.val.prefixHeight 0 : ℤ) + p.val.steps 0 at h
      rw [LukasiewiczPath.prefixHeight_zero, Nat.cast_zero, zero_add, p.property] at h; omega
    (p.val.drop 1 (Nat.succ_le_succ (Nat.zero_le m)) hp1).cast (by omega)
  invFun q := ⟨(LukasiewiczPath.horizOne.append q).cast (Nat.add_comm 1 m), by
    rw [LukasiewiczPath.cast_steps, show (0 : Fin (m + 1)).cast (Nat.add_comm 1 m).symm =
        Fin.castAdd m 0 from rfl, LukasiewiczPath.steps_append_castAdd,
      LukasiewiczPath.horizOne_steps]⟩
  left_inv p := Subtype.ext <| by
    ext i; rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · rw [LukasiewiczPath.cast_steps, show i.cast (Nat.add_comm 1 m).symm = Fin.castAdd m 0 from
        Fin.ext (by simp [hi0]), LukasiewiczPath.steps_append_castAdd,
        LukasiewiczPath.horizOne_steps, show i = 0 from Fin.ext hi0, p.property]
    · rw [LukasiewiczPath.cast_steps, show i.cast (Nat.add_comm 1 m).symm =
        Fin.natAdd 1 ⟨i.val - 1, by omega⟩ from Fin.ext (by simp; omega),
        LukasiewiczPath.steps_append_natAdd, LukasiewiczPath.cast_steps, LukasiewiczPath.steps_drop]
      exact congrArg p.val.steps (Fin.ext (by dsimp; omega))
  right_inv q := by
    ext i; rw [LukasiewiczPath.cast_steps, LukasiewiczPath.steps_drop, LukasiewiczPath.cast_steps,
      show (⟨1 + (i.cast _).val, _⟩ : Fin (m + 1)).cast (Nat.add_comm 1 m).symm =
        Fin.natAdd 1 i from Fin.ext (by simp)]
    exact LukasiewiczPath.steps_append_natAdd LukasiewiczPath.horizOne q i

private lemma pathHeadZeroEquiv_symm_steps_zero {m : ℕ} (q : LukasiewiczPath m) :
    ((pathHeadZeroEquiv m).symm q).val.steps 0 = 0 := ((pathHeadZeroEquiv m).symm q).property

private lemma pathHeadZeroEquiv_symm_steps_succ {m : ℕ} (q : LukasiewiczPath m) (i : Fin m) :
    ((pathHeadZeroEquiv m).symm q).val.steps i.succ = q.steps i := by
  change ((LukasiewiczPath.horizOne.append q).cast (Nat.add_comm 1 m)).steps i.succ = q.steps i
  rw [LukasiewiczPath.cast_steps, show i.succ.cast (Nat.add_comm 1 m).symm = Fin.natAdd 1 i from
    Fin.ext (by simp; omega), LukasiewiczPath.steps_append_natAdd]

private lemma sum_ite_lt_succ {n t : ℕ} (ht : t < n) (g : Fin n → ℤ) :
    (∑ i : Fin n, if i.val < t + 1 then g i else 0) =
      (∑ i : Fin n, if i.val < t then g i else 0) + g ⟨t, ht⟩ := by
  have hsingle : g ⟨t, ht⟩ = ∑ i : Fin n, if i = ⟨t, ht⟩ then g i else 0 := by simp
  conv_rhs => rw [hsingle]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy i.val t with h1 | h2 | h3
  · simp [h1, show i.val < t + 1 by omega, Fin.ext_iff, Nat.ne_of_lt h1]
  · simp [h2, Fin.ext_iff]
  · simp [show ¬i.val < t by omega, show ¬i.val < t + 1 by omega, Fin.ext_iff, Nat.ne_of_gt h3]

private def pathAssembleSteps (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : LukasiewiczPath (m - r.val)) (i : Fin (m + 1)) : ℤ :=
  if _ : i.val = 0 then (k + 1 : ℤ)
  else if _ : i.val ≤ r.val then q₁.steps ⟨i.val - 1, by omega⟩
  else if _ : i.val = r.val + 1 then -1 else q₂.steps ⟨i.val - (r.val + 1), by omega⟩

private lemma sum_pathAssembleSteps_left (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : LukasiewiczPath (m - r.val)) {u : ℕ} (hu : u ≤ r.val) :
    (∑ i : Fin (m + 1), if i.val < u + 1 then pathAssembleSteps k r q₁ q₂ i else 0) =
      (k + 1 : ℤ) + (q₁.prefixHeight u : ℤ) := by
  induction u with
  | zero => rw [sum_ite_lt_succ (Nat.succ_pos m)]; simp [pathAssembleSteps]
  | succ u ih =>
    rw [sum_ite_lt_succ (by have := r.isLt; omega), ih (by omega),
      q₁.intCast_prefixHeight_succ (by omega : u < r.val)]
    simp only [pathAssembleSteps, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hu,
      Nat.add_sub_cancel]; ring

private lemma sum_pathAssembleSteps_right (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : LukasiewiczPath (m - r.val)) (hq₂ : q₂.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ))
    {v : ℕ} (hv : v ≤ m - 1 - r.val) :
    (∑ i : Fin (m + 1), if i.val < r.val + 2 + v then pathAssembleSteps k r q₁ q₂ i else 0) =
      (q₂.prefixHeight (v + 1) : ℤ) := by
  induction v with
  | zero =>
    have hq₂1 := q₂.intCast_prefixHeight_succ (k := 0) (by have := r.isLt; omega)
    rw [LukasiewiczPath.prefixHeight_zero, Nat.cast_zero, zero_add, hq₂] at hq₂1
    change (∑ i : Fin (m + 1),
        if i.val < (r.val + 1) + 1 then pathAssembleSteps k r q₁ q₂ i else 0) =
      (q₂.prefixHeight 1 : ℤ)
    rw [sum_ite_lt_succ (by have := r.isLt; omega), sum_pathAssembleSteps_left k r q₁ q₂ le_rfl,
      q₁.prefixHeight_self, Nat.cast_zero, add_zero, hq₂1]; simp [pathAssembleSteps]
  | succ v ih =>
    change (∑ i : Fin (m + 1),
        if i.val < (r.val + 2 + v) + 1 then pathAssembleSteps k r q₁ q₂ i else 0) = _
    rw [sum_ite_lt_succ (by have := r.isLt; omega), ih (by omega),
      q₂.intCast_prefixHeight_succ (k := v + 1) (by have := r.isLt; omega)]
    simp only [pathAssembleSteps, show r.val + 2 + v ≠ 0 by omega, ↓reduceDIte,
      show ¬r.val + 2 + v ≤ r.val by omega, show r.val + 2 + v ≠ r.val + 1 by omega]
    congr 2; ext; dsimp; omega

private def pathAssembleHeadSucc (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : { q : LukasiewiczPath (m - r.val) //
      q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) }) :
    { p : LukasiewiczPath (m + 1) // p.steps 0 = (k + 1 : ℤ) } :=
  ⟨{ steps := pathAssembleSteps k r q₁ q₂.val
     step_ge i := by
       simp only [pathAssembleSteps]
       split_ifs <;> [omega; exact q₁.step_ge _; omega; exact q₂.val.step_ge _]
     prefix_nonneg t ht := by
       rcases Nat.eq_zero_or_pos t with rfl | htpos
       · simp
       · by_cases hle : t ≤ r.val + 1
         · have h := sum_pathAssembleSteps_left k r q₁ q₂.val (u := t - 1) (by omega)
           rw [show t - 1 + 1 = t by omega] at h; rw [h]; omega
         · have h := sum_pathAssembleSteps_right k r q₁ q₂.val q₂.property
             (v := t - (r.val + 2)) (by omega)
           rw [show r.val + 2 + (t - (r.val + 2)) = t by omega] at h; rw [h]; omega
     final_zero := by
       have hall : (∑ i : Fin (m + 1), pathAssembleSteps k r q₁ q₂.val i) =
           ∑ i : Fin (m + 1), if i.val < m + 1 then pathAssembleSteps k r q₁ q₂.val i else 0 :=
         Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
       have hs := sum_pathAssembleSteps_right k r q₁ q₂.val q₂.property
         (v := m - 1 - r.val) le_rfl
       rw [show r.val + 2 + (m - 1 - r.val) = m + 1 by have := r.isLt; omega,
         show m - 1 - r.val + 1 = m - r.val by have := r.isLt; omega,
         q₂.val.prefixHeight_self] at hs
       exact hall.trans hs },
   by simp [pathAssembleSteps]⟩

private def pathFirstDropIdx (k : ℕ) {m : ℕ} (hm : 0 < m) (p : LukasiewiczPath (m + 1)) : Fin m :=
  (Finset.univ.filter fun r : Fin m ↦ p.prefixHeight (r.val + 2) ≤ k).min'
    ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [show m - 1 + 2 = m + 1 by omega, p.prefixHeight_self]; exact Nat.zero_le k⟩⟩

private lemma pathFirstDropIdx_spec (k : ℕ) {m : ℕ} (hm : 0 < m) (p : LukasiewiczPath (m + 1)) :
    p.prefixHeight ((pathFirstDropIdx k hm p).val + 2) ≤ k :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun r : Fin m ↦ p.prefixHeight (r.val + 2) ≤ k) _)).2

private lemma pathFirstDropIdx_le (k : ℕ) {m : ℕ} (hm : 0 < m) (p : LukasiewiczPath (m + 1))
    {j : Fin m} (hj : p.prefixHeight (j.val + 2) ≤ k) : pathFirstDropIdx k hm p ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

private lemma prefixHeight_ge_before_pathFirstDropIdx (k : ℕ) {m : ℕ} (hm : 0 < m)
    (p : LukasiewiczPath (m + 1)) (hp0 : p.steps 0 = (k + 1 : ℤ)) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ (pathFirstDropIdx k hm p).val + 1) : k + 1 ≤ p.prefixHeight t := by
  rcases eq_or_lt_of_le ht1 with rfl | htgt
  · have h1 := p.intCast_prefixHeight_succ (Nat.succ_pos m)
    change (p.prefixHeight 1 : ℤ) = (p.prefixHeight 0 : ℤ) + p.steps 0 at h1
    rw [LukasiewiczPath.prefixHeight_zero, Nat.cast_zero, zero_add, hp0] at h1; omega
  · by_contra hlt
    have hmin : (pathFirstDropIdx k hm p).val ≤ t - 2 := Fin.le_iff_val_le_val.mp <|
      pathFirstDropIdx_le k hm p (j := ⟨t - 2, by have := (pathFirstDropIdx k hm p).isLt; omega⟩)
        (by rw [show t - 2 + 2 = t by omega]; omega)
    omega

private lemma pathFirstDropIdx_exact (k : ℕ) {m : ℕ} (hm : 0 < m)
    (p : LukasiewiczPath (m + 1)) (hp0 : p.steps 0 = (k + 1 : ℤ)) :
    p.prefixHeight ((pathFirstDropIdx k hm p).val + 1) = k + 1 ∧
      p.steps ⟨(pathFirstDropIdx k hm p).val + 1,
        by have := (pathFirstDropIdx k hm p).isLt; omega⟩ = -1 ∧
      p.prefixHeight ((pathFirstDropIdx k hm p).val + 2) = k := by
  have hge := prefixHeight_ge_before_pathFirstDropIdx k hm p hp0 (by omega) le_rfl
  have hle := pathFirstDropIdx_spec k hm p
  have hlt : (pathFirstDropIdx k hm p).val + 1 < m + 1 := by
    have := (pathFirstDropIdx k hm p).isLt; omega
  have hstep := p.step_ge ⟨(pathFirstDropIdx k hm p).val + 1, hlt⟩
  have hsucc := p.intCast_prefixHeight_succ (k := (pathFirstDropIdx k hm p).val + 1) hlt
  rw [show (pathFirstDropIdx k hm p).val + 1 + 1 =
      (pathFirstDropIdx k hm p).val + 2 by omega] at hsucc
  omega

private lemma sum_shift_interior {m : ℕ} (p : LukasiewiczPath (m + 1)) {r u : ℕ}
    (hr : r < m) (hu : u ≤ r) :
    (p.prefixHeight (u + 1) : ℤ) =
      p.steps 0 + ∑ i : Fin r, if i.val < u then p.steps ⟨i.val + 1, by omega⟩ else 0 := by
  induction u with
  | zero => have h1 := p.intCast_prefixHeight_succ (Nat.succ_pos m)
            change (p.prefixHeight 1 : ℤ) = (p.prefixHeight 0 : ℤ) + p.steps 0 at h1; simp [h1]
  | succ u ih => rw [p.intCast_prefixHeight_succ (by omega : u + 1 < m + 1), ih (by omega),
      sum_ite_lt_succ (by omega : u < r), add_assoc]

private lemma sum_shift_tail (k : ℕ) {m : ℕ} (p : LukasiewiczPath (m + 1)) {r t : ℕ}
    (hr : r < m) (hht : p.prefixHeight (r + 2) = k) (ht : t ≤ m - r) :
    (∑ i : Fin (m - r), if i.val < t then
        (if i.val = 0 then (k : ℤ) else p.steps ⟨r + 1 + i.val, by omega⟩) else 0) =
      if t = 0 then 0 else (p.prefixHeight (r + 1 + t) : ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_ite_lt_succ (by omega : t < m - r), ih (by omega)]
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [hht]
    · simp only [Nat.ne_of_gt htpos, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [show r + 1 + (t + 1) = (r + 1 + t) + 1 by omega,
        p.intCast_prefixHeight_succ (by omega : r + 1 + t < m + 1)]

private def mkPathHeadSuccSplit (k : ℕ) {m : ℕ} (r : Fin m) (p : LukasiewiczPath (m + 1))
    (hp0 : p.steps 0 = (k + 1 : ℤ)) (hbef : ∀ u ≤ r.val, k + 1 ≤ p.prefixHeight (u + 1))
    (hex1 : p.prefixHeight (r.val + 1) = k + 1) (hex2 : p.prefixHeight (r.val + 2) = k) :
    Σ j : Fin m, LukasiewiczPath j.val ×
      { q : LukasiewiczPath (m - j.val) // q.steps ⟨0, by have := j.isLt; omega⟩ = (k : ℤ) } :=
  ⟨r,
   { steps i := p.steps ⟨i.val + 1, by have := r.isLt; omega⟩
     step_ge _ := p.step_ge _
     prefix_nonneg u hu := by
       have hs := sum_shift_interior p r.isLt hu; have := hbef u hu; rw [hp0] at hs; omega
     final_zero := by
       have hs := sum_shift_interior p r.isLt le_rfl
       have hall : (∑ i : Fin r.val, p.steps ⟨i.val + 1, by have := r.isLt; omega⟩) =
           ∑ i : Fin r.val,
             if i.val < r.val then p.steps ⟨i.val + 1, by have := r.isLt; omega⟩ else 0 :=
         Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
       rw [← hall, hp0, hex1] at hs; omega },
   ⟨{ steps i :=
        if i.val = 0 then (k : ℤ) else p.steps ⟨r.val + 1 + i.val, by have := r.isLt; omega⟩
      step_ge i := by split_ifs <;> [omega; exact p.step_ge _]
      prefix_nonneg t ht := by rw [sum_shift_tail k p r.isLt hex2 ht]; split_ifs <;> omega
      final_zero := by
        have hall : (∑ i : Fin (m - r.val), if i.val = 0 then (k : ℤ)
            else p.steps ⟨r.val + 1 + i.val, by have := r.isLt; omega⟩) =
            ∑ i : Fin (m - r.val), if i.val < m - r.val then (if i.val = 0 then (k : ℤ)
              else p.steps ⟨r.val + 1 + i.val, by have := r.isLt; omega⟩) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
        rw [hall, sum_shift_tail k p r.isLt hex2 le_rfl,
          ite_eq_right (by have := r.isLt; omega),
          show r.val + 1 + (m - r.val) = m + 1 by have := r.isLt; omega,
          p.prefixHeight_self]; rfl },
    by simp⟩⟩

private def pathHeadSuccEquiv (k m : ℕ) :
    { p : LukasiewiczPath (m + 1) // p.steps 0 = (k + 1 : ℤ) } ≃
      Σ r : Fin m, LukasiewiczPath r.val ×
        { q : LukasiewiczPath (m - r.val) //
          q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) } where
  toFun p :=
    have hm : 0 < m := by
      have hle := p.val.steps_le_sub_one_sub 0; rw [p.property] at hle; simp at hle; omega
    have hex := pathFirstDropIdx_exact k hm p.val p.property
    mkPathHeadSuccSplit k (pathFirstDropIdx k hm p.val) p.val p.property
      (fun u hu ↦ prefixHeight_ge_before_pathFirstDropIdx k hm p.val p.property
        (t := u + 1) (by omega) (by omega)) hex.1 hex.2.2
  invFun x := pathAssembleHeadSucc k x.1 x.2.1 x.2.2
  left_inv p := Subtype.ext <| by
    have hm : 0 < m := by
      have hle := p.val.steps_le_sub_one_sub 0; rw [p.property] at hle; simp at hle; omega
    have hex := pathFirstDropIdx_exact k hm p.val p.property
    ext i; dsimp only [pathAssembleHeadSucc, pathAssembleSteps, mkPathHeadSuccSplit]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; rw [show i = 0 from Fin.ext h0, p.property]
    · by_cases h1 : i.val ≤ (pathFirstDropIdx k hm p.val).val
      · simp only [h0, h1, ↓reduceDIte]; exact congrArg p.val.steps (Fin.ext (by dsimp; omega))
      · by_cases h2 : i.val = (pathFirstDropIdx k hm p.val).val + 1
        · have hi : i = ⟨(pathFirstDropIdx k hm p.val).val + 1, by omega⟩ := Fin.ext h2
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_left_of_eq_true (eq_true h2), hi, hex.2.1]
        · simp only [h0, h1, h2, ↓reduceDIte,
            show i.val - ((pathFirstDropIdx k hm p.val).val + 1) ≠ 0 by omega, ↓reduceIte]
          exact congrArg p.val.steps (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨r, q₁, q₂⟩ ↦ by
    have hm : 0 < m := Nat.zero_lt_of_lt r.isLt; let p := pathAssembleHeadSucc k r q₁ q₂
    have hr_eq : pathFirstDropIdx k hm p.val = r := by
      refine le_antisymm (pathFirstDropIdx_le k hm p.val ?_) ?_
      · have hs := sum_pathAssembleSteps_right k r q₁ q₂.val q₂.property (v := 0) (by omega)
        have hp_ht := p.val.intCast_prefixHeight (r.val + 2)
        have hq₂1 := q₂.val.intCast_prefixHeight_succ (k := 0) (by have := r.isLt; omega)
        rw [LukasiewiczPath.prefixHeight_zero, Nat.cast_zero, zero_add, q₂.property] at hq₂1
        change (p.val.prefixHeight (r.val + 2) : ℤ) =
          ∑ i : Fin (m + 1),
            if i.val < r.val + 2 then pathAssembleSteps k r q₁ q₂.val i else 0 at hp_ht
        change (∑ i : Fin (m + 1),
            if i.val < r.val + 2 then pathAssembleSteps k r q₁ q₂.val i else 0) =
          (q₂.val.prefixHeight 1 : ℤ) at hs; omega
      · by_contra hlt; let r' := pathFirstDropIdx k hm p.val
        have hr'lt : r'.val < r.val := not_le.mp hlt
        have hspec : p.val.prefixHeight (r'.val + 2) ≤ k := pathFirstDropIdx_spec k hm p.val
        have hs := sum_pathAssembleSteps_left k r q₁ q₂.val (u := r'.val + 1) (by omega)
        have hp_ht := p.val.intCast_prefixHeight (r'.val + 2)
        change (p.val.prefixHeight (r'.val + 2) : ℤ) =
          ∑ i : Fin (m + 1),
            if i.val < r'.val + 2 then pathAssembleSteps k r q₁ q₂.val i else 0 at hp_ht
        change (∑ i : Fin (m + 1),
            if i.val < r'.val + 2 then pathAssembleSteps k r q₁ q₂.val i else 0) =
          (k + 1 : ℤ) + (q₁.prefixHeight (r'.val + 1) : ℤ) at hs; omega
    dsimp only; suffices ∀ (r' : Fin m) (_ : r' = r) (hbef hex1 hex2),
        mkPathHeadSuccSplit k r' p.val p.property hbef hex1 hex2 = ⟨r, q₁, q₂⟩ from
      this _ hr_eq _ _ _
    rintro r' rfl _ _ _; dsimp only [mkPathHeadSuccSplit]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Subtype.ext ?_)))
    · ext i; change pathAssembleSteps k r' q₁ q₂.val ⟨i.val + 1, _⟩ = q₁.steps i
      simp [pathAssembleSteps, Nat.succ_le_of_lt i.isLt]
    · ext i; rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · simp only [hi0, ↓reduceIte]
        rw [show i = ⟨0, by have := r'.isLt; omega⟩ from Fin.ext hi0, q₂.property]
      · simp only [Nat.ne_of_gt hipos, ↓reduceIte]
        change pathAssembleSteps k r' q₁ q₂.val ⟨r'.val + 1 + i.val, _⟩ = q₂.val.steps i
        simp only [pathAssembleSteps, show r'.val + 1 + i.val ≠ 0 by omega, ↓reduceDIte,
          show ¬r'.val + 1 + i.val ≤ r'.val by omega,
          show r'.val + 1 + i.val ≠ r'.val + 1 by omega]
        exact congrArg q₂.val.steps (Fin.ext (by dsimp; omega))

private lemma pathHeadSuccEquiv_symm_steps (k m : ℕ) (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : { q : LukasiewiczPath (m - r.val) //
      q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) }) (i : Fin (m + 1)) :
    ((pathHeadSuccEquiv k m).symm ⟨r, q₁, q₂⟩).val.steps i =
      if _ : i.val = 0 then (k + 1 : ℤ)
      else if _ : i.val ≤ r.val then q₁.steps ⟨i.val - 1, by omega⟩
      else if _ : i.val = r.val + 1 then -1 else q₂.val.steps ⟨i.val - (r.val + 1), by omega⟩ :=
  rfl

end PathFirstPassage

section TreeBranchEquivs

private def treeBranchOneEquiv (m : ℕ) :
    { V : Finset (List ℕ) //
      IsRootedOrderedTree V ∧ V.card = m + 2 ∧ treeOffspringCount V [] = 1 } ≃
      { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = m + 1 } where
  toFun V :=
    have hmem0 : ([0] : List ℕ) ∈ V.val :=
      V.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr
        (by rw [V.property.2.2]; exact Nat.zero_lt_one)
    have hcard : (treeSubtree V.val [0]).card = m + 1 := by
      have hc := (root_subtrees_props V.property.1).2.1
      rw [V.property.2.1, V.property.2.2, Fin.sum_univ_one] at hc
      change m + 2 = 1 + (treeSubtree V.val [0]).card at hc; omega
    ⟨treeSubtree V.val [0], V.property.1.treeSubtree hmem0, hcard⟩
  invFun T := ⟨treeBranch 1 (fun _ ↦ T.val), IsRootedOrderedTree.treeBranch fun _ ↦ T.property.1,
    by rw [card_treeBranch, Fin.sum_univ_one, T.property.2]; omega,
    treeOffspringCount_treeBranch_nil fun _ ↦ T.property.1⟩
  left_inv V := Subtype.ext <| by
    dsimp only; conv_rhs => rw [eq_treeBranch_of_deg V.property.1 V.property.2.2]
    congr 1; funext i; fin_cases i; rfl
  right_inv T := Subtype.ext <| by
    dsimp only; exact treeSubtree_singleton_treeBranch (fun _ ↦ T.property.1) 0

private lemma sigma_prod_subtype_ext {m k : ℕ} {r₁ r₂ : Fin m} (hr : r₁ = r₂)
    {a₁ : { T₁ : Finset (List ℕ) // IsRootedOrderedTree T₁ ∧ T₁.card = r₁.val + 1 }}
    {a₂ : { T₁ : Finset (List ℕ) // IsRootedOrderedTree T₁ ∧ T₁.card = r₂.val + 1 }}
    (ha : a₁.val = a₂.val)
    {b₁ : { T₂ : Finset (List ℕ) // IsRootedOrderedTree T₂ ∧
      T₂.card = (m - r₁.val) + 1 ∧ treeOffspringCount T₂ [] = k + 1 }}
    {b₂ : { T₂ : Finset (List ℕ) // IsRootedOrderedTree T₂ ∧
      T₂.card = (m - r₂.val) + 1 ∧ treeOffspringCount T₂ [] = k + 1 }} (hb : b₁.val = b₂.val) :
    (⟨r₁, (a₁, b₁)⟩ : Σ j : Fin m,
        { T₁ : Finset (List ℕ) // IsRootedOrderedTree T₁ ∧ T₁.card = j.val + 1 } ×
        { T₂ : Finset (List ℕ) // IsRootedOrderedTree T₂ ∧
          T₂.card = (m - j.val) + 1 ∧ treeOffspringCount T₂ [] = k + 1 }) = ⟨r₂, (a₂, b₂)⟩ := by
  subst hr; exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb)))

private def treeBranchSuccEquiv (k m : ℕ) :
    { V : Finset (List ℕ) //
      IsRootedOrderedTree V ∧ V.card = m + 2 ∧ treeOffspringCount V [] = k + 2 } ≃
      Σ r : Fin m,
        { T₁ : Finset (List ℕ) // IsRootedOrderedTree T₁ ∧ T₁.card = r.val + 1 } ×
        { T₂ : Finset (List ℕ) // IsRootedOrderedTree T₂ ∧
          T₂.card = (m - r.val) + 1 ∧ treeOffspringCount T₂ [] = k + 1 } where
  toFun V :=
    have hk := V.property.2.2
    let F : Fin (k + 2) → Finset (List ℕ) := fun i ↦ treeSubtree V.val [(i : ℕ)]
    have hF : ∀ i, IsRootedOrderedTree (F i) := fun i ↦
      V.property.1.treeSubtree
        (V.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr (by rw [hk]; exact i.isLt))
    have hcard : 1 + ∑ i : Fin (k + 2), (F i).card = m + 2 := by
      conv_rhs => rw [← V.property.2.1]
      rw [eq_treeBranch_of_deg V.property.1 hk, card_treeBranch]
    have hF_ge : ∀ i, 1 ≤ (F i).card := fun i ↦ one_le_card_of_isRootedOrderedTree (hF i)
    have htail_ge : 1 ≤ ∑ j : Fin (k + 1), (F j.succ).card :=
      (hF_ge (Fin.succ 0)).trans (single_le_sum (f := fun j : Fin (k + 1) ↦ (F j.succ).card)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ 0))
    have hsplit : (F 0).card + ∑ j : Fin (k + 1), (F j.succ).card = m + 1 := by
      rw [Fin.sum_univ_succ] at hcard; omega
    let r : Fin m := ⟨(F 0).card - 1, by have := hF_ge 0; omega⟩
    let T₂ := treeBranch (k + 1) (fun j ↦ F j.succ)
    ⟨r, ⟨F 0, hF 0, by dsimp [r]; have := hF_ge 0; omega⟩,
      ⟨T₂, IsRootedOrderedTree.treeBranch fun j ↦ hF j.succ,
        by rw [card_treeBranch]; dsimp [r]; have := hF_ge 0; omega,
        treeOffspringCount_treeBranch_nil fun j ↦ hF j.succ⟩⟩
  invFun x :=
    let r := x.1; let T₁ := x.2.1; let T₂ := x.2.2
    let G : Fin (k + 1) → Finset (List ℕ) := fun j ↦ treeSubtree T₂.val [(j : ℕ)]
    have hG : ∀ j, IsRootedOrderedTree (G j) := fun j ↦ T₂.property.1.treeSubtree
      (T₂.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr (by rw [T₂.property.2.2]; exact j.isLt))
    have hG_sum : ∑ j : Fin (k + 1), (G j).card = m - r.val := by
      have hc : T₂.val.card = 1 + ∑ j : Fin (k + 1), (G j).card := by
        conv_lhs => rw [eq_treeBranch_of_deg T₂.property.1 T₂.property.2.2, card_treeBranch]
      rw [T₂.property.2.1] at hc; omega
    let F : Fin (k + 2) → Finset (List ℕ) := Fin.cons T₁.val G
    have hF : ∀ i : Fin (k + 2), IsRootedOrderedTree (F i) := Fin.cases T₁.property.1 hG
    have hV_card : (treeBranch (k + 2) F).card = m + 2 := by
      rw [card_treeBranch, Fin.sum_univ_succ]; simp only [F, Fin.cons_zero, Fin.cons_succ]
      rw [T₁.property.2, hG_sum]; have := r.isLt; omega
    ⟨treeBranch (k + 2) F, IsRootedOrderedTree.treeBranch hF, hV_card,
      treeOffspringCount_treeBranch_nil hF⟩
  left_inv V := Subtype.ext <| by
    dsimp only; have hk := V.property.2.2
    let F : Fin (k + 2) → Finset (List ℕ) := fun i ↦ treeSubtree V.val [(i : ℕ)]
    have hF : ∀ i, IsRootedOrderedTree (F i) := fun i ↦
      V.property.1.treeSubtree
        (V.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr (by rw [hk]; exact i.isLt))
    conv_rhs => rw [eq_treeBranch_of_deg V.property.1 hk]
    congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; simp only [Fin.cons_succ]
    exact treeSubtree_singleton_treeBranch (fun a ↦ hF a.succ) j
  right_inv := fun ⟨r, T₁, T₂⟩ ↦ by
    dsimp only; let G : Fin (k + 1) → Finset (List ℕ) := fun j ↦ treeSubtree T₂.val [(j : ℕ)]
    have hG : ∀ j, IsRootedOrderedTree (G j) := fun j ↦ T₂.property.1.treeSubtree
      (T₂.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr (by rw [T₂.property.2.2]; exact j.isLt))
    let F : Fin (k + 2) → Finset (List ℕ) := Fin.cons T₁.val G
    have hF : ∀ i, IsRootedOrderedTree (F i) := Fin.cases T₁.property.1 hG
    let V := treeBranch (k + 2) F
    have hsub0 : treeSubtree V [(0 : Fin (k + 2)).val] = T₁.val := by
      simpa [V, F] using treeSubtree_singleton_treeBranch hF 0
    have hr_eq : (⟨(treeSubtree V [(0 : Fin (k + 2)).val]).card - 1,
        by rw [hsub0, T₁.property.2]; simp⟩ : Fin m) = r := by
      apply Fin.ext; dsimp only; rw [hsub0, T₁.property.2]; simp
    have hT₂_rec : treeBranch (k + 1) (fun j ↦ treeSubtree V [(j.succ : ℕ)]) = T₂.val := by
      conv_rhs => rw [eq_treeBranch_of_deg T₂.property.1 T₂.property.2.2]
      congr 1; funext j; simpa [V, F] using treeSubtree_singleton_treeBranch hF j.succ
    exact sigma_prod_subtype_ext hr_eq hsub0 hT₂_rec

end TreeBranchEquivs

section Bijection

private lemma one_le_treeOffspringCount_root {m : ℕ} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hcard : V.card = m + 2) : 1 ≤ treeOffspringCount V [] := by
  by_contra h0; have hz : treeOffspringCount V [] = 0 := by omega
  have hc := (root_subtrees_props hV).2.1; rw [hz, hcard] at hc; simp at hc

private def subtypeEquivOfFiber {α : Type*} {p q : α → Prop} (h : ∀ a, p a ↔ q a) :
    { a : α // p a } ≃ { a : α // q a } where
  toFun x := ⟨x.val, (h x.val).mp x.property⟩; invFun y := ⟨y.val, (h y.val).mpr y.property⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext rfl

private def treeFiberEquiv (m : ℕ)
    (ih : ∀ j < m + 1,
      { e : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = j + 1 } ≃ LukasiewiczPath j //
        ∀ (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = j + 1 }) (hpos : 0 < j),
          (e V).steps ⟨0, hpos⟩ = (treeOffspringCount V.val [] : ℤ) - 1 }) :
    ∀ k : ℕ,
      { V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = m + 2 } //
        treeOffspringCount V.val [] - 1 = k } ≃
      { p : LukasiewiczPath (m + 1) // (p.steps 0).toNat = k }
  | 0 =>
    let e₁ : { V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = m + 2 } //
        treeOffspringCount V.val [] - 1 = 0 } ≃ { V : Finset (List ℕ) //
          IsRootedOrderedTree V ∧ V.card = m + 2 ∧ treeOffspringCount V [] = 1 } :=
      { toFun V := ⟨V.val.val, V.val.property.1, V.val.property.2, by
          have := one_le_treeOffspringCount_root V.val.property.1 V.val.property.2
          have := V.property; omega⟩
        invFun V := ⟨⟨V.val, V.property.1, V.property.2.1⟩, by rw [V.property.2.2]⟩
        left_inv _ := Subtype.ext (Subtype.ext rfl), right_inv _ := Subtype.ext rfl }
    let e₂ : { p : LukasiewiczPath (m + 1) // p.steps 0 = 0 } ≃
        { p : LukasiewiczPath (m + 1) // (p.steps 0).toNat = 0 } :=
      subtypeEquivOfFiber fun p ↦ by have := p.steps_zero_nonneg; omega
    e₁.trans ((treeBranchOneEquiv m).trans ((ih m (Nat.lt_succ_self m)).val.trans
      ((pathHeadZeroEquiv m).symm.trans e₂)))
  | k + 1 =>
    let e₁ : { V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = m + 2 } //
        treeOffspringCount V.val [] - 1 = k + 1 } ≃ { V : Finset (List ℕ) //
          IsRootedOrderedTree V ∧ V.card = m + 2 ∧ treeOffspringCount V [] = k + 2 } :=
      { toFun V := ⟨V.val.val, V.val.property.1, V.val.property.2, by
          have := one_le_treeOffspringCount_root V.val.property.1 V.val.property.2
          have := V.property; omega⟩
        invFun V := ⟨⟨V.val, V.property.1, V.property.2.1⟩, by rw [V.property.2.2]; omega⟩
        left_inv _ := Subtype.ext (Subtype.ext rfl), right_inv _ := Subtype.ext rfl }
    let eMid : (Σ r : Fin m,
        { T₁ : Finset (List ℕ) // IsRootedOrderedTree T₁ ∧ T₁.card = r.val + 1 } ×
        { T₂ : Finset (List ℕ) // IsRootedOrderedTree T₂ ∧
          T₂.card = (m - r.val) + 1 ∧ treeOffspringCount T₂ [] = k + 1 }) ≃
        Σ r : Fin m, LukasiewiczPath r.val × { q : LukasiewiczPath (m - r.val) //
          q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) } :=
      Equiv.sigmaCongrRight fun r ↦
        let hr1 : r.val < m + 1 := Nat.lt_trans r.isLt (Nat.lt_succ_self m)
        let hr2 : m - r.val < m + 1 := by omega
        let hpos : 0 < m - r.val := by have := r.isLt; omega
        let eT₂ : { T₂ : Finset (List ℕ) // IsRootedOrderedTree T₂ ∧
            T₂.card = (m - r.val) + 1 ∧ treeOffspringCount T₂ [] = k + 1 } ≃
            { q : LukasiewiczPath (m - r.val) // q.steps ⟨0, hpos⟩ = (k : ℤ) } :=
          { toFun T := ⟨(ih (m - r.val) hr2).val ⟨T.val, T.property.1, T.property.2.1⟩, by
              rw [(ih (m - r.val) hr2).property ⟨T.val, T.property.1, T.property.2.1⟩ hpos,
                T.property.2.2]; omega⟩
            invFun q := ⟨((ih (m - r.val) hr2).val.symm q.val).val,
              ((ih (m - r.val) hr2).val.symm q.val).property.1,
              ((ih (m - r.val) hr2).val.symm q.val).property.2, by
              have hs := (ih (m - r.val) hr2).property ((ih (m - r.val) hr2).val.symm q.val) hpos
              rw [Equiv.apply_symm_apply, q.property] at hs; omega⟩
            left_inv T := Subtype.ext <| congrArg (fun x : { V : Finset (List ℕ) //
              IsRootedOrderedTree V ∧ V.card = (m - r.val) + 1 } ↦ x.val)
              ((ih (m - r.val) hr2).val.symm_apply_apply ⟨T.val, T.property.1, T.property.2.1⟩)
            right_inv q := Subtype.ext <| (ih (m - r.val) hr2).val.apply_symm_apply q.val }
        Equiv.prodCongr (ih r.val hr1).val eT₂
    let e₂ : { p : LukasiewiczPath (m + 1) // p.steps 0 = (k + 1 : ℤ) } ≃
        { p : LukasiewiczPath (m + 1) // (p.steps 0).toNat = k + 1 } :=
      subtypeEquivOfFiber fun p ↦ by have := p.steps_zero_nonneg; omega
    e₁.trans ((treeBranchSuccEquiv k m).trans (eMid.trans ((pathHeadSuccEquiv k m).symm.trans e₂)))

private def orderedTreeEquivAux :
    ∀ n : ℕ,
      { e : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 } ≃ LukasiewiczPath n //
        ∀ (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) (hpos : 0 < n),
          (e V).steps ⟨0, hpos⟩ = (treeOffspringCount V.val [] : ℤ) - 1 }
  | 0 =>
    ⟨{ toFun _ := LukasiewiczPath.empty
       invFun _ := ⟨{[]}, isRootedOrderedTree_singleton_nil, card_singleton _⟩
       left_inv V := Subtype.ext <| by
         have h := mem_finsetRootedOrderedTrees_iff.mpr V.property
         rw [finsetRootedOrderedTrees_one, mem_singleton] at h; exact h.symm
       right_inv _ := Subsingleton.elim _ _ }, fun _ hpos ↦ False.elim (Nat.lt_irrefl 0 hpos)⟩
  | m + 1 =>
    let ih := fun j (_ : j < m + 1) ↦ orderedTreeEquivAux j
    let fT : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = m + 2 } → ℕ :=
      fun V ↦ treeOffspringCount V.val [] - 1
    let fP : LukasiewiczPath (m + 1) → ℕ := fun p ↦ (p.steps 0).toNat
    let e : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = m + 2 } ≃
        LukasiewiczPath (m + 1) := (Equiv.sigmaFiberEquiv fT).symm.trans
      ((Equiv.sigmaCongrRight (treeFiberEquiv m ih)).trans (Equiv.sigmaFiberEquiv fP))
    ⟨e, fun V hpos ↦ by
      have h1 := one_le_treeOffspringCount_root V.property.1 V.property.2
      have hfib : fP (e V) = fT V := (treeFiberEquiv m ih (fT V) ⟨V, rfl⟩).property
      have h0 : 0 ≤ (e V).steps ⟨0, hpos⟩ := (e V).steps_zero_nonneg
      change ((e V).steps ⟨0, hpos⟩).toNat = treeOffspringCount V.val [] - 1 at hfib; omega⟩
termination_by n => n

/-- Explicit computable pre-order traversal bijection between rooted ordered trees on `n + 1`
vertices and Łukasiewicz paths of length `n`. -/
def orderedTreeEquivLukasiewiczPath (n : ℕ) :
    { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 } ≃ LukasiewiczPath n :=
  (orderedTreeEquivAux n).val

private lemma orderedTreeEquivLukasiewiczPath_steps_zero {n : ℕ}
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) (hpos : 0 < n) :
    (orderedTreeEquivLukasiewiczPath n V).steps ⟨0, hpos⟩ =
      (treeOffspringCount V.val [] : ℤ) - 1 := (orderedTreeEquivAux n).property V hpos

private lemma orderedTreeEquivLukasiewiczPath_of_root_one {m : ℕ}
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = (m + 1) + 1 })
    (h1 : treeOffspringCount V.val [] = 1) :
    let hmem0 : ([0] : List ℕ) ∈ V.val :=
      V.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr (by rw [h1]; exact Nat.zero_lt_one)
    let T : { T : Finset (List ℕ) // IsRootedOrderedTree T ∧ T.card = m + 1 } :=
      ⟨treeSubtree V.val [0], V.property.1.treeSubtree hmem0, by
        have hc := (root_subtrees_props V.property.1).2.1
        rw [V.property.2, h1, Fin.sum_univ_one] at hc
        change m + 2 = 1 + (treeSubtree V.val [0]).card at hc; omega⟩
    orderedTreeEquivLukasiewiczPath (m + 1) V =
      ((pathHeadZeroEquiv m).symm (orderedTreeEquivLukasiewiczPath m T)).val := by
  intro hmem0 T; rw [orderedTreeEquivLukasiewiczPath, orderedTreeEquivAux]
  dsimp only [Equiv.trans_apply, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  have hfib : treeOffspringCount V.val [] - 1 = 0 := by omega
  suffices ∀ (k : ℕ) (hk : k = 0) (hkV : treeOffspringCount V.val [] - 1 = k),
      (treeFiberEquiv m (fun j _ ↦ orderedTreeEquivAux j) k ⟨V, hkV⟩).val =
        ((pathHeadZeroEquiv m).symm (orderedTreeEquivLukasiewiczPath m T)).val from
    this _ hfib rfl
  rintro k rfl _; dsimp only [treeFiberEquiv, subtypeEquivOfFiber, Equiv.trans_apply,
    treeBranchOneEquiv, orderedTreeEquivLukasiewiczPath]; rfl

private lemma orderedTreeEquivLukasiewiczPath_of_root_succ {k m : ℕ}
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = (m + 1) + 1 })
    (hk : treeOffspringCount V.val [] = k + 2) :
    let sp := treeBranchSuccEquiv k m ⟨V.val, V.property.1, V.property.2, hk⟩
    orderedTreeEquivLukasiewiczPath (m + 1) V =
      ((pathHeadSuccEquiv k m).symm ⟨sp.1, orderedTreeEquivLukasiewiczPath sp.1.val sp.2.1,
        ⟨orderedTreeEquivLukasiewiczPath (m - sp.1.val)
            ⟨sp.2.2.val, sp.2.2.property.1, sp.2.2.property.2.1⟩,
          by rw [orderedTreeEquivLukasiewiczPath_steps_zero _ (by have := sp.1.isLt; omega),
              sp.2.2.property.2.2]; omega⟩⟩).val := by
  intro sp; rw [orderedTreeEquivLukasiewiczPath, orderedTreeEquivAux]
  dsimp only [Equiv.trans_apply, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  have hfib : treeOffspringCount V.val [] - 1 = k + 1 := by omega
  suffices ∀ (d : ℕ) (hd : d = k + 1) (hdV : treeOffspringCount V.val [] - 1 = d),
      (treeFiberEquiv m (fun j _ ↦ orderedTreeEquivAux j) d ⟨V, hdV⟩).val =
        ((pathHeadSuccEquiv k m).symm ⟨sp.1, orderedTreeEquivLukasiewiczPath sp.1.val sp.2.1,
          ⟨orderedTreeEquivLukasiewiczPath (m - sp.1.val)
              ⟨sp.2.2.val, sp.2.2.property.1, sp.2.2.property.2.1⟩,
            by rw [orderedTreeEquivLukasiewiczPath_steps_zero _ (by have := sp.1.isLt; omega),
                sp.2.2.property.2.2]; omega⟩⟩).val from
    this _ hfib rfl
  rintro d rfl _; dsimp only [treeFiberEquiv, subtypeEquivOfFiber, Equiv.trans_apply,
    Equiv.sigmaCongrRight, Equiv.prodCongr_apply, Equiv.coe_fn_mk,
    orderedTreeEquivLukasiewiczPath]; rfl

private def treeStepSeq (V : Finset (List ℕ)) : List ℤ :=
  (treePreOrder V).map (fun u ↦ (treeOffspringCount V u : ℤ) - 1)

private lemma treeStepSeq_treeBranch {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    treeStepSeq (treeBranch k F) =
      ((k : ℤ) - 1) :: ((List.finRange k).map fun i ↦ treeStepSeq (F i)).flatten := by
  rw [treeStepSeq, treePreOrder_treeBranch, List.map_cons, treeOffspringCount_treeBranch_nil hF,
    List.map_flatten, List.map_map]
  congr 2; refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_def, List.map_map, treeStepSeq]
  exact List.map_congr_left fun w _ ↦ by rw [treeOffspringCount_treeBranch_cons]

private lemma ofFn_pathHeadZeroEquiv_symm {m : ℕ} (q : LukasiewiczPath m) :
    List.ofFn ((pathHeadZeroEquiv m).symm q).val.steps = 0 :: List.ofFn q.steps := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  cases i with | zero => simp [pathHeadZeroEquiv_symm_steps_zero] | succ j =>
    have hj : j < m := by simp at hi1; omega
    simpa using pathHeadZeroEquiv_symm_steps_succ q ⟨j, hj⟩

private lemma ofFn_pathHeadSuccEquiv_symm (k m : ℕ) (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : { q : LukasiewiczPath (m - r.val) //
      q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) }) :
    List.ofFn ((pathHeadSuccEquiv k m).symm ⟨r, q₁, q₂⟩).val.steps =
      (k + 1 : ℤ) :: (List.ofFn q₁.steps ++ [-1] ++ (List.ofFn q₂.val.steps).tail) := by
  have hlen_tail : (List.ofFn q₂.val.steps).tail.length = m - r.val - 1 := by
    simp [List.length_tail]
  refine List.ext_getElem (by simp [hlen_tail]; have := r.isLt; omega) fun i hi1 hi2 ↦ ?_
  cases i with | zero => simp [pathHeadSuccEquiv_symm_steps] | succ t =>
  simp only [List.getElem_ofFn, List.getElem_cons_succ, pathHeadSuccEquiv_symm_steps,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  by_cases ht1 : t + 1 ≤ r.val
  · simp only [ht1, ↓reduceDIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_ofFn]; exact congrArg q₁.steps (Fin.ext (by simp))
  · by_cases ht2 : t + 1 = r.val + 1
    · rw [dite_eq_right_of_eq_false (eq_false ht1), dite_eq_left_of_eq_true (eq_true ht2),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
    · rw [dite_eq_right_of_eq_false (eq_false ht1), dite_eq_right_of_eq_false (eq_false ht2),
        List.getElem_append_right (by simp; omega), List.getElem_tail, List.getElem_ofFn]
      exact congrArg q₂.val.steps (Fin.ext (by simp; omega))

private lemma treeStepSeq_eq_ofFn (n : ℕ) :
    ∀ V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 },
      treeStepSeq V.val = List.ofFn (orderedTreeEquivLukasiewiczPath n V).steps ++ [-1] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V; cases n with
    | zero =>
      have hV : V.val = {[]} := by
        have h := mem_finsetRootedOrderedTrees_iff.mpr V.property
        rw [finsetRootedOrderedTrees_one, mem_singleton] at h; exact h
      rw [treeStepSeq, hV, treePreOrder_singleton_nil, List.map_singleton,
        treeOffspringCount_singleton_nil]; simp
    | succ m =>
      have h1 := one_le_treeOffspringCount_root V.property.1 V.property.2
      rcases eq_or_lt_of_le h1 with hdeg1 | hdeg2
      · have hsub1 : (fun i : Fin 1 ↦ treeSubtree V.val [(i : ℕ)]) =
            fun _ ↦ treeSubtree V.val [0] := funext fun i ↦ by fin_cases i; rfl
        have hV_eq : V.val = treeBranch 1 (fun _ ↦ treeSubtree V.val [0]) := by
          conv_lhs => rw [eq_treeBranch_of_deg V.property.1 hdeg1.symm, hsub1]
        have hmem0 : ([0] : List ℕ) ∈ V.val :=
          V.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr
            (by rw [← hdeg1]; exact Nat.zero_lt_one)
        let T : { T : Finset (List ℕ) // IsRootedOrderedTree T ∧ T.card = m + 1 } :=
          ⟨treeSubtree V.val [0], V.property.1.treeSubtree hmem0, by
            have hc : V.val.card = 1 + ∑ i : Fin 1, (treeSubtree V.val [0]).card := by
              conv_lhs => rw [hV_eq, card_treeBranch]
            rw [V.property.2, Fin.sum_univ_one] at hc; omega⟩
        have ihT := ih m (Nat.lt_succ_self m) T
        rw [orderedTreeEquivLukasiewiczPath_of_root_one V hdeg1.symm, ofFn_pathHeadZeroEquiv_symm]
        conv_lhs => rw [hV_eq, treeStepSeq_treeBranch (fun _ ↦ T.property.1)]
        have hfr1 : List.finRange 1 = [0] := rfl
        rw [hfr1]; change (1 - 1 : ℤ) :: (treeStepSeq T.val ++ []) =
          0 :: (List.ofFn (orderedTreeEquivLukasiewiczPath m T).steps ++ [-1])
        rw [List.append_nil, sub_self, ihT]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ treeOffspringCount V.val [])
        let F : Fin (k + 2) → Finset (List ℕ) := fun i ↦ treeSubtree V.val [(i : ℕ)]
        have hF : ∀ i, IsRootedOrderedTree (F i) := fun i ↦ V.property.1.treeSubtree
          (V.property.1.snoc_mem_iff_lt_treeOffspringCount.mpr (by rw [hk]; exact i.isLt))
        have hV_eq : V.val = treeBranch (k + 2) F := eq_treeBranch_of_deg V.property.1 hk
        let sp := treeBranchSuccEquiv k m ⟨V.val, V.property.1, V.property.2, hk⟩
        let r := sp.1; let T₁ := sp.2.1
        let T₂ : { T : Finset (List ℕ) // IsRootedOrderedTree T ∧ T.card = (m - r.val) + 1 } :=
          ⟨sp.2.2.val, sp.2.2.property.1, sp.2.2.property.2.1⟩
        have ih₁ := ih r.val (Nat.lt_trans r.isLt (Nat.lt_succ_self m)) T₁
        have ih₂ := ih (m - r.val) (by omega) T₂
        have hT₁_eq : T₁.val = F 0 := rfl
        have hT₂_eq : T₂.val = treeBranch (k + 1) (fun j ↦ F j.succ) := rfl
        have hT₂_tail : (treeStepSeq T₂.val).tail =
            ((List.finRange (k + 1)).map fun j ↦ treeStepSeq (F j.succ)).flatten := by
          conv_lhs => rw [hT₂_eq, treeStepSeq_treeBranch (fun j ↦ hF j.succ)]; simp
        have hT₂_tail_rhs : (treeStepSeq T₂.val).tail =
            (List.ofFn (orderedTreeEquivLukasiewiczPath (m - r.val) T₂).steps).tail ++ [-1] := by
          rw [ih₂]; cases h : List.ofFn (orderedTreeEquivLukasiewiczPath (m - r.val) T₂).steps with
          | nil => have hlen := congrArg List.length h
                   simp only [List.length_ofFn, List.length_nil] at hlen; have := r.isLt; omega
          | cons a t => simp
        have heq := orderedTreeEquivLukasiewiczPath_of_root_succ V hk
        dsimp only at heq; rw [heq, ofFn_pathHeadSuccEquiv_symm]
        conv_lhs => rw [hV_eq, treeStepSeq_treeBranch hF]
        rw [List.finRange_succ, List.map_cons, List.flatten_cons, List.map_map]
        simp only [Function.comp_def, ← hT₁_eq, ← hT₂_tail, Nat.cast_add, Nat.cast_ofNat]
        rw [show ((k : ℤ) + 2 - 1) = (k : ℤ) + 1 by ring, ih₁, hT₂_tail_rhs]
        simp only [List.cons_append, List.append_assoc]; rfl

/-- Explicit pre-order formula for `Combinatorics.orderedTreeEquivLukasiewiczPath`: for `0 ≤ i < n`,
step `i` equals `treeOffspringCount V.val (treePreOrder V.val)[i] - 1`. -/
theorem steps_orderedTreeEquivLukasiewiczPath (n : ℕ)
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) (i : Fin n) :
    (orderedTreeEquivLukasiewiczPath n V).steps i =
      (treeOffspringCount V.val
        ((treePreOrder V.val)[i.val]'(by rw [length_treePreOrder, V.property.2]; omega)) : ℤ) -
        1 := by
  have h := congrArg (fun L : List ℤ ↦ L[i.val]?) (treeStepSeq_eq_ofFn n V)
  have hi1 : i.val < (treePreOrder V.val).length := by rw [length_treePreOrder, V.property.2]; omega
  have hi2 : i.val < (List.ofFn (orderedTreeEquivLukasiewiczPath n V).steps).length := by simp
  simp only [treeStepSeq, List.getElem?_map, List.getElem?_eq_getElem hi1,
    List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, List.getElem_ofFn,
    Option.map_some, Option.some.injEq] at h; exact h.symm

/-- The last vertex in the pre-order traversal of a rooted ordered tree on `n + 1` vertices is a
leaf (`treeOffspringCount = 0`). -/
theorem treeOffspringCount_treePreOrder_last (n : ℕ)
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) :
    treeOffspringCount V.val
      ((treePreOrder V.val)[n]'(by rw [length_treePreOrder, V.property.2]; omega)) = 0 := by
  have h := congrArg (fun L : List ℤ ↦ L[n]?) (treeStepSeq_eq_ofFn n V)
  have hn1 : n < (treePreOrder V.val).length := by rw [length_treePreOrder, V.property.2]; omega
  have hlen : (List.ofFn (orderedTreeEquivLukasiewiczPath n V).steps).length = n := by simp
  rw [treeStepSeq, List.getElem?_map, List.getElem?_eq_getElem hn1,
    List.getElem?_append_right (by omega), hlen, Nat.sub_self] at h
  simp only [Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at h; omega

private lemma card_filter_eq_sum_treePreOrder {n : ℕ}
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 })
    (P : List ℕ → Prop) [DecidablePred P] :
    (V.val.filter P).card = ∑ k : Fin (n + 1),
      if P ((treePreOrder V.val)[k.val]'(by rw [length_treePreOrder, V.property.2]; omega)) then 1
      else 0 := by
  rw [Finset.card_filter]
  refine (Finset.sum_bij (fun k _ ↦
    (treePreOrder V.val)[k.val]'(by rw [length_treePreOrder, V.property.2]; omega))
    (fun k _ ↦ mem_treePreOrder_iff.mp (List.getElem_mem _))
    (fun _ _ _ _ heq ↦ Fin.ext (((nodup_treePreOrder V.val).getElem_inj_iff).mp heq))
    (fun u hu ↦ by
      obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp (mem_treePreOrder_iff.mpr hu)
      exact ⟨⟨k, by rw [length_treePreOrder, V.property.2] at hk; exact hk⟩,
        Finset.mem_univ _, hku⟩)
    (fun _ _ ↦ rfl)).symm

/-- Outdegree preservation for non-leaves (`j + 1` children): the number of vertices of `V` with
`j + 1` children equals `upCount j` of the corresponding Łukasiewicz path. -/
theorem card_filter_treeOffspringCount_succ (n : ℕ)
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) (j : ℕ) :
    (V.val.filter fun u ↦ treeOffspringCount V.val u = j + 1).card =
      (orderedTreeEquivLukasiewiczPath n V).upCount j := by
  rw [card_filter_eq_sum_treePreOrder, Fin.sum_univ_castSucc]
  have hlast := treeOffspringCount_treePreOrder_last n V
  simp only [Fin.val_last, hlast, show (0 : ℕ) ≠ j + 1 by omega, ↓reduceIte, add_zero,
    LukasiewiczPath.upCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := steps_orderedTreeEquivLukasiewiczPath n V i; simp only [Fin.val_castSucc]
  have hiff : treeOffspringCount V.val
      ((treePreOrder V.val)[i.val]'(by rw [length_treePreOrder, V.property.2]; omega)) = j + 1 ↔
      (orderedTreeEquivLukasiewiczPath n V).steps i = (j : ℤ) := by omega
  simp only [hiff]

/-- Leaf-count preservation: the number of leaves (`0` children) of `V` equals `totalDownCount + 1`
of the corresponding Łukasiewicz path. -/
theorem card_filter_treeOffspringCount_zero (n : ℕ)
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) :
    (V.val.filter fun u ↦ treeOffspringCount V.val u = 0).card =
      (orderedTreeEquivLukasiewiczPath n V).totalDownCount + 1 := by
  rw [card_filter_eq_sum_treePreOrder, Fin.sum_univ_castSucc]
  have hlast := treeOffspringCount_treePreOrder_last n V
  simp only [Fin.val_last, hlast, ↓reduceIte, LukasiewiczPath.totalDownCount_def,
    Finset.card_filter]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := steps_orderedTreeEquivLukasiewiczPath n V i; simp only [Fin.val_castSucc]
  have hiff : treeOffspringCount V.val
      ((treePreOrder V.val)[i.val]'(by rw [length_treePreOrder, V.property.2]; omega)) = 0 ↔
      (orderedTreeEquivLukasiewiczPath n V).steps i = -1 := by omega
  simp only [hiff]

/-- Factorization of `orderedTreeWeight b V` into leaf weights `b 0 ^ (totalDownCount + 1)` and
the `upWeight` of `orderedTreeEquivLukasiewiczPath n V` with shifted weights `j ↦ b (j + 1)`. -/
theorem orderedTreeWeight_eq_pow_totalDownCount_mul_upWeight {R : Type*} [CommSemiring R]
    (b : ℕ → R) (n : ℕ)
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) :
    orderedTreeWeight b V.val =
      b 0 ^ ((orderedTreeEquivLukasiewiczPath n V).totalDownCount + 1) *
        (orderedTreeEquivLukasiewiczPath n V).upWeight (fun j ↦ b (j + 1)) := by
  rw [orderedTreeWeight_eq_prod_range, V.property.2, Finset.prod_range_succ',
    card_filter_treeOffspringCount_zero, LukasiewiczPath.upWeight_def, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [card_filter_treeOffspringCount_succ]

/-- Bridge between `ProbabilityTheory.orderedTreeWeight` and the height-sensitive path weight
`LukasiewiczPath.weight`. -/
theorem orderedTreeWeight_eq_mul_weight {R : Type*} [CommSemiring R] (b : ℕ → R) (n : ℕ)
    (V : { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 }) :
    orderedTreeWeight b V.val =
      b 0 * (orderedTreeEquivLukasiewiczPath n V).weight
        (fun _ ↦ b 1) (fun j ↦ b (j + 1)) (fun _ ↦ b 0) := by
  let p := orderedTreeEquivLukasiewiczPath n V
  rw [orderedTreeWeight_eq_pow_totalDownCount_mul_upWeight, pow_succ', mul_assoc]; congr 1
  rw [LukasiewiczPath.weight_def, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    p.sum_horizCountAt, p.sum_downCountFrom, p.totalHorizCount_eq_upCount_zero,
    LukasiewiczPath.upWeight_def]
  cases n with
  | zero => have hp : orderedTreeEquivLukasiewiczPath 0 V = LukasiewiczPath.empty :=
              Subsingleton.elim _ _
            dsimp only [p]; rw [hp]; simp
  | succ m =>
    have hIcc : (∏ j ∈ Finset.Icc 1 (m + 1), b (j + 1) ^ p.upCount j) =
        ∏ j ∈ Finset.Ico 1 (m + 1), b (j + 1) ^ p.upCount j := by
      refine (Finset.prod_subset (fun x hx ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega) fun x hx hnot ↦ ?_).symm
      simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_lt] at hx hnot
      obtain rfl : x = m + 1 := by omega
      rw [p.upCount_eq_zero_of_le le_rfl, pow_zero]
    have hr : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, hr, Finset.prod_insert (by simp)]; ring

end Bijection

end Combinatorics

namespace ProbabilityTheory

open Combinatorics

/-- **Catalan enumeration of rooted ordered trees.** The number of rooted ordered trees on `n + 1`
vertices equals the `n`-th Catalan number `catalan n`. -/
theorem card_finsetRootedOrderedTrees (n : ℕ) :
    (finsetRootedOrderedTrees (n + 1)).card = catalan n := by
  let e : { V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees (n + 1) } ≃
      { V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n + 1 } :=
    { toFun V := ⟨V.val, mem_finsetRootedOrderedTrees_iff.mp V.property⟩
      invFun V := ⟨V.val, mem_finsetRootedOrderedTrees_iff.mpr V.property⟩
      left_inv _ := Subtype.ext rfl, right_inv _ := Subtype.ext rfl }
  rw [← Fintype.card_coe (finsetRootedOrderedTrees (n + 1)),
    Fintype.card_congr (e.trans (orderedTreeEquivLukasiewiczPath n)), card_lukasiewiczPath]

end ProbabilityTheory

end
