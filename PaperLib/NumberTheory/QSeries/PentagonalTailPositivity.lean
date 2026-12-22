module

public import PaperLib.NumberTheory.QSeries.PentagonalTail

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positivity of the `(1, 4, 5)` Pentagonal Tail Quotient

Proof of Ji-Cai Liu's positivity theorem (*Journal of Algebraic Combinatorics* 62(3),
Paper No. 46, 2025, Corollary 2.3) for the `(1, 4, 5)` pentagonal-tail quotient series
`PowerSeries.pentagonalTailQuot145`:

- Exact `40 * b_k(n)` decomposition into quadratic main sum `Q_k(n)` and period-`40` remainder
  `D_k(n)` via `Nat.Partition.forty_mul_countParts145`.
- Period-`40` cancellation and amplitude bound `|D_k(n)| ≤ 138`.
- Quadratic telescoping via `F_n(m) = m * (2n + 12 - 3m^2)` and asymptotic lower bound
  `Q_k(n) > 138` outside `k ≤ 3, n ≤ 221`.
- Finite recurrence verification for `k ∈ {1, 2, 3}`, `n ≤ 221`, establishing
  `0 ≤ (pentagonalTailQuot145 ℤ k).coeff n` (`PowerSeries.coeff_pentagonalTailQuot145_nonneg`) and
  canonical natural-number coefficient lifting (`PowerSeries.pentagonalTailQuot145_eq_mk_natCast`).

## Main declarations

- `PowerSeries.coeff_pentagonalTailQuot145_nonneg`,
  `PowerSeries.pentagonalTailQuot145_eq_mk_natCast`.

## References

* Manjil P. Saikia, Abhishek Sarma, *On the positivity of truncated pentagonal number series and
  some conjectures of Merca*, arXiv:2609.25739 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped Finset

namespace PowerSeries

open Nat.Partition

private lemma coeff_pentagonalTail_mem_tail_cases {k : ℕ} {r : ℤ}
    (hr : r ∉ Finset.Icc (1 - (k : ℤ)) k) :
    (∃ m : ℕ, k ≤ m ∧ r = -(m : ℤ)) ∨ (∃ m : ℕ, k ≤ m ∧ r = (m : ℤ) + 1) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
  rcases hr with hlt | hgt
  · refine Or.inl ⟨(-r).toNat, ?_, ?_⟩ <;> omega
  · refine Or.inr ⟨(r - 1).toNat, ?_, ?_⟩ <;> omega

private lemma coeff_pentagonalTail_eq_sum_Icc (k n : ℕ) :
    (pentagonalTail ℤ k).coeff n =
      ∑ m ∈ Finset.Icc k n,
        ((-1 : ℤ) ^ (m - k) * (if genPentagonal m = n then 1 else 0) -
          (-1 : ℤ) ^ (m - k) * (if vPentagonal m = n then 1 else 0)) := by
  have hsum_split :
      (∑ m ∈ Finset.Icc k n,
        ((-1 : ℤ) ^ (m - k) * (if genPentagonal m = n then 1 else 0) -
          (-1 : ℤ) ^ (m - k) * (if vPentagonal m = n then 1 else 0))) =
      (∑ m ∈ Finset.Icc k n, if genPentagonal m = n then (-1 : ℤ) ^ (m - k) else 0) -
        (∑ m ∈ Finset.Icc k n, if vPentagonal m = n then (-1 : ℤ) ^ (m - k) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_split]
  by_cases hmem : n ∈ Set.range pentagonal
  · obtain ⟨r, rfl⟩ := hmem
    by_cases hr : r ∈ Finset.Icc (1 - (k : ℤ)) k
    · rw [coeff_pentagonalTail_pentagonal, ite_eq_left hr]
      have hno1 : ∀ m ∈ Finset.Icc k (pentagonal r), genPentagonal m ≠ pentagonal r := by
        intro m hm heq
        rw [Finset.mem_Icc] at hm hr
        rw [← pentagonal_neg_natCast] at heq
        have := pentagonal_injective heq
        omega
      have hno2 : ∀ m ∈ Finset.Icc k (pentagonal r), vPentagonal m ≠ pentagonal r := by
        intro m hm heq
        rw [Finset.mem_Icc] at hm hr
        rw [← pentagonal_natCast_succ] at heq
        have := pentagonal_injective heq
        omega
      rw [Finset.sum_eq_zero (fun m hm ↦ ite_eq_right (hno1 m hm)),
        Finset.sum_eq_zero (fun m hm ↦ ite_eq_right (hno2 m hm)), sub_self]
    · rcases coeff_pentagonalTail_mem_tail_cases hr with ⟨m, hkm, rfl⟩ | ⟨m, hkm, rfl⟩
      · rw [pentagonal_neg_natCast, coeff_pentagonalTail_genPentagonal_ge ℤ hkm]
        have hm_in : m ∈ Finset.Icc k (genPentagonal m) :=
          Finset.mem_Icc.mpr ⟨hkm, self_le_genPentagonal m⟩
        have h1 : (∑ m' ∈ Finset.Icc k (genPentagonal m),
            if genPentagonal m' = genPentagonal m then (-1 : ℤ) ^ (m' - k) else 0) =
            (-1 : ℤ) ^ (m - k) := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro m' _ hmne
            exact ite_eq_right (fun h ↦ hmne (strictMono_genPentagonal.injective h))
          · intro hnot; exact absurd hm_in hnot
        have h2 : (∑ m' ∈ Finset.Icc k (genPentagonal m),
            if vPentagonal m' = genPentagonal m then (-1 : ℤ) ^ (m' - k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m' _ ↦ ite_eq_right fun heq ↦ ?_
          rw [← pentagonal_natCast_succ, ← pentagonal_neg_natCast] at heq
          have := pentagonal_injective heq
          omega
        rw [h1, h2, sub_zero]
      · rw [pentagonal_natCast_succ, coeff_pentagonalTail_vPentagonal_ge ℤ hkm]
        have hm_in : m ∈ Finset.Icc k (vPentagonal m) :=
          Finset.mem_Icc.mpr ⟨hkm, (Nat.le_succ m).trans (succ_le_vPentagonal m)⟩
        have h1 : (∑ m' ∈ Finset.Icc k (vPentagonal m),
            if genPentagonal m' = vPentagonal m then (-1 : ℤ) ^ (m' - k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m' _ ↦ ite_eq_right fun heq ↦ ?_
          rw [← pentagonal_natCast_succ, ← pentagonal_neg_natCast] at heq
          have := pentagonal_injective heq
          omega
        have h2 : (∑ m' ∈ Finset.Icc k (vPentagonal m),
            if vPentagonal m' = vPentagonal m then (-1 : ℤ) ^ (m' - k) else 0) =
            (-1 : ℤ) ^ (m - k) := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro m' _ hmne
            exact ite_eq_right (fun h ↦ hmne (strictMono_vPentagonal.injective h))
          · intro hnot; exact absurd hm_in hnot
        rw [h1, h2, zero_sub]
  · rw [coeff_pentagonalTail_eq_zero_of_not_mem ℤ k hmem]
    have hno1 : ∀ m ∈ Finset.Icc k n, genPentagonal m ≠ n := fun m _ h ↦
      hmem ⟨-(m : ℤ), by rw [pentagonal_neg_natCast, h]⟩
    have hno2 : ∀ m ∈ Finset.Icc k n, vPentagonal m ≠ n := fun m _ h ↦
      hmem ⟨(m : ℤ) + 1, by rw [pentagonal_natCast_succ, h]⟩
    rw [Finset.sum_eq_zero (fun m hm ↦ ite_eq_right (hno1 m hm)),
      Finset.sum_eq_zero (fun m hm ↦ ite_eq_right (hno2 m hm)), sub_self]

private lemma forty_mul_coeff_pentagonalTailQuot145 (k n : ℕ) :
    40 * (pentagonalTailQuot145 ℤ k).coeff n =
      (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2) -
      (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2) +
      ((∑ m ∈ (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20)) -
      (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20))) := by
  rw [pentagonalTailQuot145_def, PowerSeries.coeff_mul]
  have hsum_tail :
      ∑ xy ∈ Finset.antidiagonal n,
        (pentagonalTail ℤ k).coeff xy.1 * (inv145Series ℤ).coeff xy.2 =
      (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * (countParts145 (n - genPentagonal m) : ℤ)) -
      (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * (countParts145 (n - vPentagonal m) : ℤ)) := by
    have hcoeff : ∀ xy ∈ Finset.antidiagonal n,
        (pentagonalTail ℤ k).coeff xy.1 * (inv145Series ℤ).coeff xy.2 =
          ∑ m ∈ Finset.Icc k n,
            ((if genPentagonal m = xy.1 then
                (-1 : ℤ) ^ (m - k) * (countParts145 xy.2 : ℤ) else 0) -
              (if vPentagonal m = xy.1 then
                (-1 : ℤ) ^ (m - k) * (countParts145 xy.2 : ℤ) else 0)) := by
      intro xy hxy
      have hxy1 : xy.1 ≤ n := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2
      rw [coeff_inv145Series, coeff_pentagonalTail_eq_sum_Icc k xy.1]
      have hsub : Finset.Icc k xy.1 ⊆ Finset.Icc k n := Finset.Icc_subset_Icc_right hxy1
      rw [← Finset.sum_subset hsub (fun m hm_Icc hm ↦ by
        rw [Finset.mem_Icc] at hm hm_Icc
        have hmgt : xy.1 < m := by omega
        have hm1 : xy.1 < genPentagonal m := lt_of_lt_of_le hmgt (self_le_genPentagonal m)
        have hm2 : xy.1 < vPentagonal m := hm1.trans (genPentagonal_lt_vPentagonal m)
        simp [hm1.ne', hm2.ne'])]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_comm]
    have hsplit_main :
        (∑ x ∈ Finset.Icc k n, ∑ xy ∈ Finset.antidiagonal n,
          ((if genPentagonal x = xy.1 then
              (-1 : ℤ) ^ (x - k) * (countParts145 xy.2 : ℤ) else 0) -
            (if vPentagonal x = xy.1 then
              (-1 : ℤ) ^ (x - k) * (countParts145 xy.2 : ℤ) else 0))) =
        (∑ x ∈ Finset.Icc k n, ∑ xy ∈ Finset.antidiagonal n,
          if genPentagonal x = xy.1 then
            (-1 : ℤ) ^ (x - k) * (countParts145 xy.2 : ℤ) else 0) -
          (∑ x ∈ Finset.Icc k n, ∑ xy ∈ Finset.antidiagonal n,
          if vPentagonal x = xy.1 then
            (-1 : ℤ) ^ (x - k) * (countParts145 xy.2 : ℤ) else 0) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsplit_main]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : genPentagonal m ≤ n
      · rw [ite_eq_left hm, Finset.sum_eq_single (genPentagonal m, n - genPentagonal m)]
        · simp
        · intro xy hxy hne
          have hsum := Finset.mem_antidiagonal.mp hxy
          exact ite_eq_right fun heq ↦ hne (Prod.ext heq.symm (by omega))
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' hm)) hnot
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun xy hxy ↦ ite_eq_right fun heq ↦ ?_
        have hxy1 : xy.1 ≤ n := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2
        omega
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : vPentagonal m ≤ n
      · rw [ite_eq_left hm, Finset.sum_eq_single (vPentagonal m, n - vPentagonal m)]
        · simp
        · intro xy hxy hne
          have hsum := Finset.mem_antidiagonal.mp hxy
          exact ite_eq_right fun heq ↦ hne (Prod.ext heq.symm (by omega))
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' hm)) hnot
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun xy hxy ↦ ite_eq_right fun heq ↦ ?_
        have hxy1 : xy.1 ≤ n := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2
        omega
  rw [hsum_tail, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have hU :
      ∑ m ∈ (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n),
        40 * ((-1 : ℤ) ^ (m - k) * (countParts145 (n - genPentagonal m) : ℤ)) =
      ∑ m ∈ (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n),
        ((-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2 +
          (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : genPentagonal m ≤ n := (Finset.mem_filter.mp hm).2
    have h40 := forty_mul_countParts145 (n - genPentagonal m)
    have hcast : ((n - genPentagonal m : ℕ) : ℤ) + 5 =
        (n : ℤ) + 5 - (genPentagonal m : ℤ) := by
      omega
    rw [hcast] at h40
    calc 40 * ((-1 : ℤ) ^ (m - k) * (countParts145 (n - genPentagonal m) : ℤ))
        = (-1 : ℤ) ^ (m - k) * (40 * (countParts145 (n - genPentagonal m) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (m - k) * (((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2 +
            delta145 ((n - genPentagonal m) % 20)) := by rw [h40]
      _ = _ := by ring
  have hV :
      ∑ m ∈ (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n),
        40 * ((-1 : ℤ) ^ (m - k) * (countParts145 (n - vPentagonal m) : ℤ)) =
      ∑ m ∈ (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n),
        ((-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2 +
          (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : vPentagonal m ≤ n := (Finset.mem_filter.mp hm).2
    have h40 := forty_mul_countParts145 (n - vPentagonal m)
    have hcast : ((n - vPentagonal m : ℕ) : ℤ) + 5 =
        (n : ℤ) + 5 - (vPentagonal m : ℤ) := by
      omega
    rw [hcast] at h40
    calc 40 * ((-1 : ℤ) ^ (m - k) * (countParts145 (n - vPentagonal m) : ℤ))
        = (-1 : ℤ) ^ (m - k) * (40 * (countParts145 (n - vPentagonal m) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (m - k) * (((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2 +
            delta145 ((n - vPentagonal m) % 20)) := by rw [h40]
      _ = _ := by ring
  rw [hU, hV, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

private def termU (n0 m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * delta145 ((n0 + 20 - genPentagonal m % 20) % 20)

private def termV (n0 m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * delta145 ((n0 + 20 - vPentagonal m % 20) % 20)

private def prefU (n0 r : ℕ) : ℤ :=
  ∑ m ∈ Finset.range r, termU n0 m

private def prefV (n0 r : ℕ) : ℤ :=
  ∑ m ∈ Finset.range r, termV n0 m

private lemma genPentagonal_add_forty_mod (m : ℕ) :
    genPentagonal (m + 40) % 20 = genPentagonal m % 20 := by
  have h1 := two_mul_genPentagonal m
  have h2 := two_mul_genPentagonal (m + 40)
  have hadd : genPentagonal (m + 40) = genPentagonal m + 20 * (6 * m + 121) := by nlinarith
  omega

private lemma vPentagonal_add_forty_mod (m : ℕ) :
    vPentagonal (m + 40) % 20 = vPentagonal m % 20 := by
  have h1 := two_mul_vPentagonal m
  have h2 := two_mul_vPentagonal (m + 40)
  have hadd : vPentagonal (m + 40) = vPentagonal m + 20 * (6 * m + 125) := by nlinarith
  omega

private lemma termU_add_forty (n0 m : ℕ) : termU n0 (m + 40) = termU n0 m := by
  simp only [termU, pow_add, show (-1 : ℤ) ^ 40 = 1 by decide, mul_one,
    genPentagonal_add_forty_mod]

private lemma termV_add_forty (n0 m : ℕ) : termV n0 (m + 40) = termV n0 m := by
  simp only [termV, pow_add, show (-1 : ℤ) ^ 40 = 1 by decide, mul_one,
    vPentagonal_add_forty_mod]

private lemma prefU_forty (n0 : Fin 20) : prefU n0.val 40 = 0 := by
  revert n0
  decide

private lemma prefV_forty (n0 : Fin 20) : prefV n0.val 40 = 0 := by
  revert n0
  decide

private lemma prefU_mod_forty (n0 : Fin 20) (r : ℕ) : prefU n0.val r = prefU n0.val (r % 40) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr : r < 40
    · rw [Nat.mod_eq_of_lt hr]
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 40 := ⟨r - 40, by omega⟩
      have hsplit : prefU n0.val (r' + 40) =
          prefU n0.val 40 + ∑ m ∈ Finset.range r', termU n0.val (m + 40) := by
        rw [prefU, prefU, add_comm r' 40, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [add_comm 40 m]
      rw [hsplit, prefU_forty n0, zero_add]
      simp_rw [termU_add_forty]
      change prefU n0.val r' = prefU n0.val ((r' + 40) % 40)
      rw [ih r' (by omega), Nat.add_mod_right]

private lemma prefV_mod_forty (n0 : Fin 20) (r : ℕ) : prefV n0.val r = prefV n0.val (r % 40) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr : r < 40
    · rw [Nat.mod_eq_of_lt hr]
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 40 := ⟨r - 40, by omega⟩
      have hsplit : prefV n0.val (r' + 40) =
          prefV n0.val 40 + ∑ m ∈ Finset.range r', termV n0.val (m + 40) := by
        rw [prefV, prefV, add_comm r' 40, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [add_comm 40 m]
      rw [hsplit, prefV_forty n0, zero_add]
      simp_rw [termV_add_forty]
      change prefV n0.val r' = prefV n0.val ((r' + 40) % 40)
      rw [ih r' (by omega), Nat.add_mod_right]

private def deltaFast (r : ℕ) : ℤ :=
  match r with
  | 0 => 15 | 1 => 4 | 2 => -9 | 3 => -24 | 4 => -1
  | 5 => 20 | 6 => -1 | 7 => -24 | 8 => -9 | 9 => 4
  | 10 => 15 | 11 => -16 | 12 => -9 | 13 => -4 | 14 => -1
  | 15 => 0 | 16 => -1 | 17 => -4 | 18 => -9 | 19 => -16
  | _ => 0

private lemma deltaFast_eq (r : ℕ) (hr : r < 20) : deltaFast r = delta145 r := by
  have h : ∀ z : Fin 20, deltaFast z.val = delta145 z.val := by decide
  exact h ⟨r, hr⟩

private lemma neg_one_pow_eq_ite_mod (d : ℕ) :
    (-1 : ℤ) ^ d = if d % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : (k + k) % 2 = 0 := by omega
    rw [h2, ite_eq_left rfl, show k + k = 2 * k by omega, pow_mul]
    simp
  · have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right h2, pow_add, pow_mul]
    simp

private def termU' (n0 m : ℕ) : ℤ :=
  (if m % 2 = 0 then 1 else -1) *
    deltaFast ((n0 + 20 - (m * (3 * m + 1) / 2) % 20) % 20)

private def termV' (n0 m : ℕ) : ℤ :=
  (if m % 2 = 0 then 1 else -1) *
    deltaFast ((n0 + 20 - ((m + 1) * (3 * m + 2) / 2) % 20) % 20)

private lemma termU'_eq (n0 m : ℕ) : termU' n0 m = termU n0 m := by
  rw [termU', termU, neg_one_pow_eq_ite_mod, genPentagonal_def,
    deltaFast_eq _ (Nat.mod_lt _ (by decide))]

private lemma termV'_eq (n0 m : ℕ) : termV' n0 m = termV n0 m := by
  rw [termV', termV, neg_one_pow_eq_ite_mod, vPentagonal_def,
    deltaFast_eq _ (Nat.mod_lt _ (by decide))]

private def ampLo (n0 : ℕ) : ℤ :=
  match n0 with
  | 0 => -40 | 1 => -1 | 2 => -24 | 3 => -29 | 4 => -32
  | 5 => -25 | 6 => -16 | 7 => -44 | 8 => -24 | 9 => -17
  | 10 => -40 | 11 => -21 | 12 => -24 | 13 => -9 | 14 => -32
  | 15 => -45 | 16 => -16 | 17 => -24 | 18 => -24 | 19 => -37
  | _ => 0

private def ampHi (n0 : ℕ) : ℤ :=
  match n0 with
  | 0 => 24 | 1 => 36 | 2 => 28 | 3 => 0 | 4 => 8
  | 5 => 44 | 6 => 20 | 7 => 23 | 8 => 4 | 9 => 28
  | 10 => 24 | 11 => 16 | 12 => 28 | 13 => 20 | 14 => 8
  | 15 => 24 | 16 => 20 | 17 => 43 | 18 => 4 | 19 => 8
  | _ => 0

private def checkPref (t : ℕ → ℤ) (lo hi : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | rem + 1, m, s =>
    decide (lo ≤ s ∧ s ≤ hi) && checkPref t lo hi rem (m + 1) (s + t m)

private lemma checkPref_spec (t : ℕ → ℤ) (lo hi : ℤ) (rem m : ℕ) (s : ℤ)
    (hs : s = ∑ i ∈ Finset.range m, t i)
    (hprev : ∀ i < m, lo ≤ ∑ j ∈ Finset.range i, t j ∧ ∑ j ∈ Finset.range i, t j ≤ hi)
    (hok : checkPref t lo hi rem m s = true) :
    ∀ i < m + rem, lo ≤ ∑ j ∈ Finset.range i, t j ∧ ∑ j ∈ Finset.range i, t j ≤ hi := by
  induction rem generalizing m s with
  | zero => exact hprev
  | succ rem ih =>
    simp only [checkPref, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hs' : s + t m = ∑ j ∈ Finset.range (m + 1), t j := by
      rw [hs, Finset.sum_range_succ]
    have hprev' : ∀ i < m + 1,
        lo ≤ ∑ j ∈ Finset.range i, t j ∧ ∑ j ∈ Finset.range i, t j ≤ hi := by
      intro i hi_lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | rfl
      · exact hprev i hlt
      · rw [← hs]
        exact hok.1
    intro i hi_lt
    exact ih (m + 1) (s + t m) hs' hprev' hok.2 i (by omega)

private lemma checkPref_U_ok :
    ∀ z : Fin 20, checkPref (termU' z.val) (ampLo z.val) (ampHi z.val) 40 0 0 = true := by
  decide

private lemma checkPref_V_ok :
    ∀ z : Fin 20, checkPref (termV' z.val) (ampLo z.val) (ampHi z.val) 40 0 0 = true := by
  decide

private lemma ampHi_sub_ampLo_le : ∀ z : Fin 20, ampHi z.val - ampLo z.val ≤ 69 := by
  decide

private lemma prefU_sub_le_69 (n0 : Fin 20) (r1 r2 : ℕ) :
    |prefU n0.val r2 - prefU n0.val r1| ≤ 69 := by
  rw [prefU_mod_forty n0 r1, prefU_mod_forty n0 r2]
  have hspec := checkPref_spec (termU' n0.val) (ampLo n0.val) (ampHi n0.val) 40 0 0
    (by simp) (fun i hi ↦ by omega) (checkPref_U_ok n0)
  have heq : ∀ r, prefU n0.val r = ∑ j ∈ Finset.range r, termU' n0.val j := fun r ↦ by
    simp only [prefU, termU'_eq]
  have h1 := hspec (r1 % 40) (Nat.mod_lt r1 (by decide))
  have h2 := hspec (r2 % 40) (Nat.mod_lt r2 (by decide))
  rw [← heq] at h1 h2
  have hdiff := ampHi_sub_ampLo_le n0
  rw [abs_le]
  omega

private lemma prefV_sub_le_69 (n0 : Fin 20) (r1 r2 : ℕ) :
    |prefV n0.val r2 - prefV n0.val r1| ≤ 69 := by
  rw [prefV_mod_forty n0 r1, prefV_mod_forty n0 r2]
  have hspec := checkPref_spec (termV' n0.val) (ampLo n0.val) (ampHi n0.val) 40 0 0
    (by simp) (fun i hi ↦ by omega) (checkPref_V_ok n0)
  have heq : ∀ r, prefV n0.val r = ∑ j ∈ Finset.range r, termV' n0.val j := fun r ↦ by
    simp only [prefV, termV'_eq]
  have h1 := hspec (r1 % 40) (Nat.mod_lt r1 (by decide))
  have h2 := hspec (r2 % 40) (Nat.mod_lt r2 (by decide))
  rw [← heq] at h1 h2
  have hdiff := ampHi_sub_ampLo_le n0
  rw [abs_le]
  omega

private lemma sum_Ico_negOnePow_mul_eq {k R : ℕ} (hkR : k ≤ R) (f : ℕ → ℤ) :
    ∑ m ∈ Finset.Ico k R, (-1 : ℤ) ^ (m - k) * f m =
      (-1 : ℤ) ^ k * (∑ m ∈ Finset.range R, (-1 : ℤ) ^ m * f m -
        ∑ m ∈ Finset.range k, (-1 : ℤ) ^ m * f m) := by
  have hsplit : Finset.Ico 0 k ∪ Finset.Ico k R = Finset.Ico 0 R :=
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) hkR
  have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Ico k R) :=
    Finset.Ico_disjoint_Ico_consecutive 0 k R
  have hadd := Finset.sum_union (f := fun m ↦ (-1 : ℤ) ^ m * f m) hdisj
  rw [hsplit] at hadd
  simp only [Nat.Ico_zero_eq_range] at hadd
  have hsub :
      ∑ m ∈ Finset.Ico k R, (-1 : ℤ) ^ m * f m =
        ∑ m ∈ Finset.range R, (-1 : ℤ) ^ m * f m - ∑ m ∈ Finset.range k, (-1 : ℤ) ^ m * f m := by
    omega
  rw [← hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  have hpow : (-1 : ℤ) ^ (m - k) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ m := by
    calc (-1 : ℤ) ^ (m - k)
        = (-1 : ℤ) ^ (2 * k) * (-1 : ℤ) ^ (m - k) := by
          rw [pow_mul, show ((-1 : ℤ) ^ 2) = 1 by decide, one_pow, one_mul]
      _ = (-1 : ℤ) ^ (k + (k + (m - k))) := by rw [← pow_add]; ring_nf
      _ = (-1 : ℤ) ^ (k + m) := by rw [Nat.add_sub_cancel' hm.1]
      _ = (-1 : ℤ) ^ k * (-1 : ℤ) ^ m := pow_add _ _ _
  rw [hpow]
  ring

private lemma mod20_sub_eq {n x : ℕ} (hx : x ≤ n) :
    (n - x) % 20 = (n % 20 + 20 - x % 20) % 20 := by
  omega

private lemma remainder_abs_le_138 {k n R1 R2 : ℕ} (hkR1 : k ≤ R1) (hkR2 : k ≤ R2)
    (hU : ∀ m ∈ Finset.Ico k R1, genPentagonal m ≤ n)
    (hV : ∀ m ∈ Finset.Ico k R2, vPentagonal m ≤ n) :
    |(∑ m ∈ Finset.Ico k R1, (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20)) -
      (∑ m ∈ Finset.Ico k R2, (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20))| ≤ 138 := by
  let n0 : Fin 20 := ⟨n % 20, Nat.mod_lt n (by decide)⟩
  have h1 :
      ∑ m ∈ Finset.Ico k R1, (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20) =
        (-1 : ℤ) ^ k * (prefU n0.val R1 - prefU n0.val k) := by
    have hcongr :
        ∑ m ∈ Finset.Ico k R1, (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20) =
          ∑ m ∈ Finset.Ico k R1,
            (-1 : ℤ) ^ (m - k) * delta145 ((n0.val + 20 - genPentagonal m % 20) % 20) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [mod20_sub_eq (hU m hm)]
    rw [hcongr, sum_Ico_negOnePow_mul_eq hkR1]
    rfl
  have h2 :
      ∑ m ∈ Finset.Ico k R2, (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20) =
        (-1 : ℤ) ^ k * (prefV n0.val R2 - prefV n0.val k) := by
    have hcongr :
        ∑ m ∈ Finset.Ico k R2, (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20) =
          ∑ m ∈ Finset.Ico k R2,
            (-1 : ℤ) ^ (m - k) * delta145 ((n0.val + 20 - vPentagonal m % 20) % 20) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [mod20_sub_eq (hV m hm)]
    rw [hcongr, sum_Ico_negOnePow_mul_eq hkR2]
    rfl
  rw [h1, h2]
  have habs1 : |(-1 : ℤ) ^ k * (prefU n0.val R1 - prefU n0.val k)| ≤ 69 := by
    rw [abs_mul, abs_neg_one_pow, one_mul]
    exact prefU_sub_le_69 n0 k R1
  have habs2 : |(-1 : ℤ) ^ k * (prefV n0.val R2 - prefV n0.val k)| ≤ 69 := by
    rw [abs_mul, abs_neg_one_pow, one_mul]
    exact prefV_sub_le_69 n0 k R2
  exact (abs_sub _ _).trans (by linarith)

private def quadFn (n m : ℤ) : ℤ :=
  m * (2 * n + 12 - 3 * m ^ 2)

private lemma quadFn_add_succ (n : ℤ) (m : ℕ) :
    quadFn n m + quadFn n (m + 1) =
      (n + 5 - (genPentagonal m : ℤ)) ^ 2 - (n + 5 - (vPentagonal m : ℤ)) ^ 2 := by
  have h1 := two_mul_genPentagonal m
  have h2 := two_mul_vPentagonal m
  have h1z : (2 : ℤ) * (genPentagonal m : ℤ) = (m : ℤ) * (3 * (m : ℤ) + 1) := by exact_mod_cast h1
  have h2z : (2 : ℤ) * (vPentagonal m : ℤ) = ((m : ℤ) + 1) * (3 * (m : ℤ) + 2) := by
    exact_mod_cast h2
  have hsq :
      4 * ((n + 5 - (genPentagonal m : ℤ)) ^ 2 - (n + 5 - (vPentagonal m : ℤ)) ^ 2) =
        (2 * (n + 5) - 2 * (genPentagonal m : ℤ)) ^ 2 -
          (2 * (n + 5) - 2 * (vPentagonal m : ℤ)) ^ 2 := by ring
  rw [h1z, h2z] at hsq
  have hid : 4 * (quadFn n m + quadFn n (m + 1)) =
      (2 * (n + 5) - (m : ℤ) * (3 * (m : ℤ) + 1)) ^ 2 -
        (2 * (n + 5) - ((m : ℤ) + 1) * (3 * (m : ℤ) + 2)) ^ 2 := by
    simp only [quadFn]
    ring
  linarith

private lemma quad_telescoping (n : ℤ) (k R : ℕ) (hkR : k ≤ R) :
    ∑ m ∈ Finset.Ico k R,
        (-1 : ℤ) ^ (m - k) *
          ((n + 5 - (genPentagonal m : ℤ)) ^ 2 - (n + 5 - (vPentagonal m : ℤ)) ^ 2) =
      quadFn n k - (-1 : ℤ) ^ (R - k) * quadFn n R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkR
  induction d with
  | zero => simp
  | succ d ih =>
    have hIco : Finset.Ico k (k + (d + 1)) = insert (k + d) (Finset.Ico k (k + d)) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k + d ∉ Finset.Ico k (k + d) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert hnot, ih (Nat.le_add_right k d)]
    rw [← quadFn_add_succ n (k + d)]
    have hsub1 : k + d - k = d := by omega
    have hsub2 : k + (d + 1) - k = d + 1 := by omega
    rw [hsub1, hsub2, pow_succ]
    push_cast
    rw [show (k : ℤ) + ((d : ℤ) + 1) = (k : ℤ) + (d : ℤ) + 1 by ring]
    ring

private lemma filter_Icc_genPentagonal_eq_Ico {k n M : ℕ} (hg : genPentagonal M ≤ n)
    (hlt : n < genPentagonal (M + 1)) :
    (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n) = Finset.Ico k (M + 1) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hm1, _⟩, hm2⟩
    refine ⟨hm1, ?_⟩
    by_contra hge
    have hle : M + 1 ≤ m := by omega
    have hgm : genPentagonal (M + 1) ≤ genPentagonal m := strictMono_genPentagonal.monotone hle
    omega
  · rintro ⟨hm1, hm2⟩
    have hgm : genPentagonal m ≤ genPentagonal M := strictMono_genPentagonal.monotone (by omega)
    have hm_le : genPentagonal m ≤ n := hgm.trans hg
    exact ⟨⟨hm1, (self_le_genPentagonal m).trans hm_le⟩, hm_le⟩

private lemma filter_Icc_vPentagonal_eq_Ico_succ {k n M : ℕ} (hv : vPentagonal M ≤ n)
    (hlt : n < genPentagonal (M + 1)) :
    (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n) = Finset.Ico k (M + 1) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hm1, _⟩, hm2⟩
    refine ⟨hm1, ?_⟩
    by_contra hge
    have hle : M + 1 ≤ m := by omega
    have hvm : vPentagonal (M + 1) ≤ vPentagonal m := strictMono_vPentagonal.monotone hle
    have hlt2 : genPentagonal (M + 1) < vPentagonal (M + 1) := genPentagonal_lt_vPentagonal (M + 1)
    omega
  · rintro ⟨hm1, hm2⟩
    have hvm : vPentagonal m ≤ vPentagonal M := strictMono_vPentagonal.monotone (by omega)
    have hm_le : vPentagonal m ≤ n := hvm.trans hv
    exact ⟨⟨hm1, (Nat.le_succ m).trans ((succ_le_vPentagonal m).trans hm_le)⟩, hm_le⟩

private lemma filter_Icc_vPentagonal_eq_Ico {k n M : ℕ} (hg : genPentagonal M ≤ n)
    (hlt : n < vPentagonal M) :
    (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n) = Finset.Ico k M := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hm1, _⟩, hm2⟩
    refine ⟨hm1, ?_⟩
    by_contra hge
    have hvm : vPentagonal M ≤ vPentagonal m := strictMono_vPentagonal.monotone (by omega)
    omega
  · rintro ⟨hm1, hm2⟩
    have hvm : vPentagonal m ≤ n :=
      ((vPentagonal_lt_genPentagonal_succ m).le.trans
        (strictMono_genPentagonal.monotone (by omega))).trans hg
    exact ⟨⟨hm1, (Nat.le_succ m).trans ((succ_le_vPentagonal m).trans hvm)⟩, hvm⟩

private lemma quad_sum_case1 (k n M : ℕ) (hkM : k ≤ M) (hv : vPentagonal M ≤ n)
    (hlt : n < genPentagonal (M + 1)) :
    (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2) -
      (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2) =
      quadFn n k + (-1 : ℤ) ^ (M - k) * quadFn n ((M + 1 : ℕ) : ℤ) := by
  have hg : genPentagonal M ≤ n := (genPentagonal_lt_vPentagonal M).le.trans hv
  rw [filter_Icc_genPentagonal_eq_Ico hg hlt, filter_Icc_vPentagonal_eq_Ico_succ hv hlt,
    ← Finset.sum_sub_distrib]
  have hcongr :
      ∑ m ∈ Finset.Ico k (M + 1),
        ((-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2 -
          (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2) =
      ∑ m ∈ Finset.Ico k (M + 1),
        (-1 : ℤ) ^ (m - k) * (((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2 -
          ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2) :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hcongr, quad_telescoping n k (M + 1) (by omega), show M + 1 - k = (M - k) + 1 by omega,
    pow_succ]
  ring

private lemma quad_sum_case2 (k n M : ℕ) (hkM : k < M) (hg : genPentagonal M ≤ n)
    (hlt : n < vPentagonal M) :
    (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2) -
      (∑ m ∈ (Finset.Icc k n).filter (fun m ↦ vPentagonal m ≤ n),
        (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2) =
      quadFn n k +
        (-1 : ℤ) ^ (M - 1 - k) * (quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2) := by
  have hU_eq :
      (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n) = insert M (Finset.Ico k M) := by
    rw [filter_Icc_genPentagonal_eq_Ico hg (hlt.trans (vPentagonal_lt_genPentagonal_succ M))]
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotM : M ∉ Finset.Ico k M := by simp
  rw [hU_eq, filter_Icc_vPentagonal_eq_Ico hg hlt, Finset.sum_insert hnotM]
  set A : ℤ := (-1 : ℤ) ^ (M - k) * ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2
  set B : ℤ := ∑ m ∈ Finset.Ico k M,
    (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2
  set C : ℤ := ∑ m ∈ Finset.Ico k M,
    (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2
  have hsub : (A + B) - C = (B - C) + A := by ring
  have hdiff :
      B - C = ∑ m ∈ Finset.Ico k M, (-1 : ℤ) ^ (m - k) *
        (((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2 -
          ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2) := by
    dsimp only [B, C]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsub, hdiff, quad_telescoping n k M hkM.le]
  dsimp only [A]
  rw [show M - k = (M - 1 - k) + 1 by omega, pow_succ]
  ring

private lemma quad_gt_138_case1_poly {k d : ℤ} (hk1 : 1 ≤ k) (hd1 : 1 ≤ d)
    (hbig : 4 ≤ k ∨ 12 ≤ k + d) :
    138 < (6 * d + 4) * k ^ 2 + (3 * d ^ 2 + 3 * d + 2) * k - (d ^ 2 + 12 * d + 11) := by
  rcases hbig with hk4 | hM12
  · obtain ⟨k0, rfl⟩ : ∃ k0 : ℤ, k = k0 + 4 := ⟨k - 4, by omega⟩
    obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 1 := ⟨d - 1, by omega⟩
    have hk0 : 0 ≤ k0 := by omega
    have hd0 : 0 ≤ d0 := by omega
    have hid :
        (6 * (d0 + 1) + 4) * (k0 + 4) ^ 2 + (3 * (d0 + 1) ^ 2 + 3 * (d0 + 1) + 2) * (k0 + 4) -
          ((d0 + 1) ^ 2 + 12 * (d0 + 1) + 11) =
        168 + 88 * k0 + 10 * k0 ^ 2 + 118 * d0 + 57 * k0 * d0 + 6 * k0 ^ 2 * d0 +
          11 * d0 ^ 2 + 3 * k0 * d0 ^ 2 := by ring
    rw [hid]
    nlinarith [mul_nonneg hk0 hd0, mul_nonneg (sq_nonneg k0) hd0, mul_nonneg hk0 (sq_nonneg d0)]
  · by_cases hk4 : 4 ≤ k
    · obtain ⟨k0, rfl⟩ : ∃ k0 : ℤ, k = k0 + 4 := ⟨k - 4, by omega⟩
      obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 1 := ⟨d - 1, by omega⟩
      have hk0 : 0 ≤ k0 := by omega
      have hd0 : 0 ≤ d0 := by omega
      have hid :
          (6 * (d0 + 1) + 4) * (k0 + 4) ^ 2 +
              (3 * (d0 + 1) ^ 2 + 3 * (d0 + 1) + 2) * (k0 + 4) -
            ((d0 + 1) ^ 2 + 12 * (d0 + 1) + 11) =
          168 + 88 * k0 + 10 * k0 ^ 2 + 118 * d0 + 57 * k0 * d0 + 6 * k0 ^ 2 * d0 +
            11 * d0 ^ 2 + 3 * k0 * d0 ^ 2 := by ring
      rw [hid]
      nlinarith [mul_nonneg hk0 hd0, mul_nonneg (sq_nonneg k0) hd0, mul_nonneg hk0 (sq_nonneg d0)]
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 11 := ⟨d - 11, by omega⟩
        have hd0 : 0 ≤ d0 := by omega
        nlinarith [sq_nonneg d0]
      · obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 10 := ⟨d - 10, by omega⟩
        have hd0 : 0 ≤ d0 := by omega
        nlinarith [sq_nonneg d0]
      · obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 9 := ⟨d - 9, by omega⟩
        have hd0 : 0 ≤ d0 := by omega
        nlinarith [sq_nonneg d0]

private lemma quad_gt_138_case2_poly {k d : ℤ} (hk1 : 1 ≤ k) (hd2 : 2 ≤ d)
    (hbig : 4 ≤ k ∨ 12 ≤ k + d) :
    138 < (6 * d - 1) * k ^ 2 + (3 * d ^ 2 - 3 * d + 10) * k - (2 * d ^ 2 + 2 * d) := by
  rcases hbig with hk4 | hM12
  · obtain ⟨k0, rfl⟩ : ∃ k0 : ℤ, k = k0 + 4 := ⟨k - 4, by omega⟩
    obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 2 := ⟨d - 2, by omega⟩
    have hk0 : 0 ≤ k0 := by omega
    have hd0 : 0 ≤ d0 := by omega
    have hid :
        (6 * (d0 + 2) - 1) * (k0 + 4) ^ 2 + (3 * (d0 + 2) ^ 2 - 3 * (d0 + 2) + 10) * (k0 + 4) -
          (2 * (d0 + 2) ^ 2 + 2 * (d0 + 2)) =
        228 + 104 * k0 + 11 * k0 ^ 2 + 122 * d0 + 57 * k0 * d0 + 6 * k0 ^ 2 * d0 +
          10 * d0 ^ 2 + 3 * k0 * d0 ^ 2 := by ring
    rw [hid]
    nlinarith [mul_nonneg hk0 hd0, mul_nonneg (sq_nonneg k0) hd0, mul_nonneg hk0 (sq_nonneg d0)]
  · by_cases hk4 : 4 ≤ k
    · obtain ⟨k0, rfl⟩ : ∃ k0 : ℤ, k = k0 + 4 := ⟨k - 4, by omega⟩
      obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 2 := ⟨d - 2, by omega⟩
      have hk0 : 0 ≤ k0 := by omega
      have hd0 : 0 ≤ d0 := by omega
      have hid :
          (6 * (d0 + 2) - 1) * (k0 + 4) ^ 2 +
              (3 * (d0 + 2) ^ 2 - 3 * (d0 + 2) + 10) * (k0 + 4) -
            (2 * (d0 + 2) ^ 2 + 2 * (d0 + 2)) =
          228 + 104 * k0 + 11 * k0 ^ 2 + 122 * d0 + 57 * k0 * d0 + 6 * k0 ^ 2 * d0 +
            10 * d0 ^ 2 + 3 * k0 * d0 ^ 2 := by ring
      rw [hid]
      nlinarith [mul_nonneg hk0 hd0, mul_nonneg (sq_nonneg k0) hd0, mul_nonneg hk0 (sq_nonneg d0)]
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 11 := ⟨d - 11, by omega⟩
        have hd0 : 0 ≤ d0 := by omega
        nlinarith [sq_nonneg d0]
      · obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 10 := ⟨d - 10, by omega⟩
        have hd0 : 0 ≤ d0 := by omega
        nlinarith [sq_nonneg d0]
      · obtain ⟨d0, rfl⟩ : ∃ d0 : ℤ, d = d0 + 9 := ⟨d - 9, by omega⟩
        have hd0 : 0 ≤ d0 := by omega
        nlinarith [sq_nonneg d0]

private lemma quad_gt_138_case1 (k M n : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M)
    (hbig : 4 ≤ k ∨ 12 ≤ M) (hv : vPentagonal M ≤ n) (hlt : n < genPentagonal (M + 1)) :
    138 < quadFn n k + (-1 : ℤ) ^ (M - k) * quadFn n ((M : ℤ) + 1) := by
  let d : ℕ := M - k
  have hM : M = k + d := by omega
  let t : ℕ := n - vPentagonal M
  have ht_max : t ≤ M := by
    have hstep := genPentagonal_succ_eq M
    omega
  have hn_eq : (n : ℤ) = (vPentagonal M : ℤ) + (t : ℤ) := by omega
  have h2v := two_mul_vPentagonal M
  have h2vz : (2 : ℤ) * (vPentagonal M : ℤ) = ((M : ℤ) + 1) * (3 * (M : ℤ) + 2) := by
    exact_mod_cast h2v
  have hFk : quadFn n k =
      (k : ℤ) * (((M : ℤ) + 1) * (3 * (M : ℤ) + 2) + 2 * (t : ℤ) + 12 - 3 * (k : ℤ) ^ 2) := by
    rw [quadFn, hn_eq]
    linear_combination (k : ℤ) * h2vz
  have hFM : quadFn n ((M : ℤ) + 1) = ((M : ℤ) + 1) * (2 * (t : ℤ) + 11 - (M : ℤ)) := by
    rw [quadFn, hn_eq]
    linear_combination ((M : ℤ) + 1) * h2vz
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hkM_eq : M = k := by omega
    rw [hkM_eq, Nat.sub_self, pow_zero, one_mul, hFk]
    have hFM' : quadFn n ((k : ℤ) + 1) = ((k : ℤ) + 1) * (2 * (t : ℤ) + 11 - (k : ℤ)) := by
      have hkMz : (M : ℤ) = (k : ℤ) := by exact_mod_cast hkM_eq
      simpa [hkMz] using hFM
    have hkMz : (M : ℤ) = (k : ℤ) := by exact_mod_cast hkM_eq
    rw [hkMz]
    rw [hFM']
    have ht_le_k : t ≤ k := by omega
    have h4 : 4 ≤ k := by omega
    nlinarith [show (0 : ℤ) ≤ t from Int.natCast_nonneg t,
      show (t : ℤ) ≤ k from by exact_mod_cast ht_le_k,
      show (4 : ℤ) ≤ k from by exact_mod_cast h4]
  · have habs : |quadFn n ((M : ℤ) + 1)| ≤ ((M : ℤ) + 1) * ((M : ℤ) + 11) := by
      rw [hFM, abs_mul, abs_of_nonneg (by positivity)]
      have ht_lo : (0 : ℤ) ≤ t := Int.natCast_nonneg t
      have ht_hi : (t : ℤ) ≤ M := by exact_mod_cast ht_max
      have hlin : |2 * (t : ℤ) + 11 - (M : ℤ)| ≤ (M : ℤ) + 11 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_left hlin (by positivity)
    have hlower :
        (-1 : ℤ) ^ (M - k) * quadFn n ((M : ℤ) + 1) ≥ -(((M : ℤ) + 1) * ((M : ℤ) + 11)) := by
      have h1 := neg_abs_le ((-1 : ℤ) ^ (M - k) * quadFn n ((M : ℤ) + 1))
      rw [abs_mul, abs_neg_one_pow, one_mul] at h1
      linarith
    have hFk_ge :
        quadFn n k ≥ (k : ℤ) * (((M : ℤ) + 1) * (3 * (M : ℤ) + 2) + 12 - 3 * (k : ℤ) ^ 2) := by
      rw [hFk]
      nlinarith [show (0 : ℤ) ≤ t from Int.natCast_nonneg t]
    have hpoly :
        (k : ℤ) * (((M : ℤ) + 1) * (3 * (M : ℤ) + 2) + 12 - 3 * (k : ℤ) ^ 2) -
          ((M : ℤ) + 1) * ((M : ℤ) + 11) =
        (6 * (d : ℤ) + 4) * (k : ℤ) ^ 2 + (3 * (d : ℤ) ^ 2 + 3 * (d : ℤ) + 2) * (k : ℤ) -
          ((d : ℤ) ^ 2 + 12 * (d : ℤ) + 11) := by
      have hMz : (M : ℤ) = (k : ℤ) + (d : ℤ) := by exact_mod_cast hM
      rw [hMz]
      ring
    have hbigz : (4 : ℤ) ≤ k ∨ (12 : ℤ) ≤ k + d := by
      rcases hbig with hk4 | hM12
      · exact Or.inl (by exact_mod_cast hk4)
      · exact Or.inr (by exact_mod_cast (by omega : 12 ≤ k + d))
    have hkd := quad_gt_138_case1_poly (by exact_mod_cast hk) (by exact_mod_cast hdpos) hbigz
    linarith

private lemma quad_gt_138_case2 (k M n : ℕ) (hk : 1 ≤ k) (hkM : k < M)
    (hbig : 4 ≤ k ∨ 12 ≤ M) (hg : genPentagonal M ≤ n) (hlt : n < vPentagonal M) :
    138 < quadFn n k +
      (-1 : ℤ) ^ (M - 1 - k) * (quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2) := by
  let d : ℕ := M - k
  have hdpos : 1 ≤ d := by omega
  have hM : M = k + d := by omega
  let t : ℕ := n - genPentagonal M
  have ht_max : t ≤ 2 * M := by
    have hstep := vPentagonal_eq M
    omega
  have hn_eq : (n : ℤ) = (genPentagonal M : ℤ) + (t : ℤ) := by omega
  have h2g := two_mul_genPentagonal M
  have h2gz : (2 : ℤ) * (genPentagonal M : ℤ) = (M : ℤ) * (3 * (M : ℤ) + 1) := by exact_mod_cast h2g
  have hFk : quadFn n k =
      (k : ℤ) * ((M : ℤ) * (3 * (M : ℤ) + 1) + 2 * (t : ℤ) + 12 - 3 * (k : ℤ) ^ 2) := by
    rw [quadFn, hn_eq]
    linear_combination (k : ℤ) * h2gz
  have hRem :
      quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2 =
        2 * (M : ℤ) ^ 2 + 2 * (M : ℤ) - ((M : ℤ) - 5 - (t : ℤ)) ^ 2 := by
    rw [quadFn, hn_eq]
    linear_combination (M : ℤ) * h2gz
  have hM_ge2 : 2 ≤ M := by omega
  have hRem_lo : -41 ≤ quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2 := by
    rw [hRem]
    have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg t
    have ht_hi : (t : ℤ) ≤ 2 * (M : ℤ) := by exact_mod_cast ht_max
    have hsq_le : ((M : ℤ) - 5 - (t : ℤ)) ^ 2 ≤ ((M : ℤ) + 5) ^ 2 := by
      have h1 : -((M : ℤ) + 5) ≤ (M : ℤ) - 5 - (t : ℤ) := by linarith
      have h2 : (M : ℤ) - 5 - (t : ℤ) ≤ (M : ℤ) + 5 := by linarith
      nlinarith
    have hquad :
        2 * (M : ℤ) ^ 2 + 2 * (M : ℤ) - ((M : ℤ) + 5) ^ 2 = ((M : ℤ) - 4) ^ 2 - 41 := by ring
    have hsq0 : 0 ≤ ((M : ℤ) - 4) ^ 2 := sq_nonneg _
    linarith
  have hRem_hi :
      quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2 ≤ 2 * (M : ℤ) ^ 2 + 2 * (M : ℤ) := by
    rw [hRem]
    have hsq0 : 0 ≤ ((M : ℤ) - 5 - (t : ℤ)) ^ 2 := sq_nonneg _
    linarith
  have hFk_ge : quadFn n k ≥ (k : ℤ) * ((M : ℤ) * (3 * (M : ℤ) + 1) + 12 - 3 * (k : ℤ) ^ 2) := by
    rw [hFk]
    nlinarith [show (0 : ℤ) ≤ t from Int.natCast_nonneg t]
  rcases eq_or_lt_of_le hdpos with hd1 | hd2
  · have hkM_eq : M = k + 1 := by omega
    have hpow : (-1 : ℤ) ^ (M - 1 - k) = 1 := by
      rw [show M - 1 - k = 0 by omega, pow_zero]
    rw [hpow, one_mul]
    have h4 : 4 ≤ k := by omega
    rcases eq_or_lt_of_le h4 with rfl | hk5
    · have hM5 : (M : ℤ) = 5 := by exact_mod_cast (by omega : M = 5)
      rw [hFk, hRem, hM5]
      push_cast
      have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg t
      have ht10 : (t : ℤ) ≤ 10 := by exact_mod_cast (by omega : t ≤ 10)
      have hsq : ((t : ℤ) - 4) ^ 2 ≤ 36 := by
        have h := sq_le_sq' (a := (t : ℤ) - 4) (b := 6) (by linarith) (by linarith)
        norm_num at h
        exact h
      have hid :
          (4 : ℤ) * (5 * (3 * 5 + 1) + 2 * (t : ℤ) + 12 - 3 * 4 ^ 2) +
            (2 * 5 ^ 2 + 2 * 5 - (5 - 5 - (t : ℤ)) ^ 2) = 252 - ((t : ℤ) - 4) ^ 2 := by ring
      linarith
    · have hk5z : (5 : ℤ) ≤ k := by exact_mod_cast hk5
      have hM_eq : (M : ℤ) = (k : ℤ) + 1 := by exact_mod_cast hkM_eq
      rw [hM_eq] at hFk_ge
      have hpoly :
          (k : ℤ) * (((k : ℤ) + 1) * (3 * ((k : ℤ) + 1) + 1) + 12 - 3 * (k : ℤ) ^ 2) - 41 =
            214 + 86 * ((k : ℤ) - 5) + 7 * ((k : ℤ) - 5) ^ 2 := by ring
      have hk0 : 0 ≤ (k : ℤ) - 5 := by linarith
      have hsq : 0 ≤ ((k : ℤ) - 5) ^ 2 := sq_nonneg _
      linarith
  · have hM5 : (5 : ℤ) ≤ M := by exact_mod_cast (by omega : 5 ≤ M)
    have hRem_abs :
        |quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2| ≤
          2 * (M : ℤ) ^ 2 + 2 * (M : ℤ) := by
      rw [abs_le]
      constructor
      · nlinarith
      · exact hRem_hi
    have hlower :
        (-1 : ℤ) ^ (M - 1 - k) * (quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2) ≥
          -(2 * (M : ℤ) ^ 2 + 2 * (M : ℤ)) := by
      have h1 := neg_abs_le
        ((-1 : ℤ) ^ (M - 1 - k) * (quadFn n M - ((n : ℤ) + 5 - (genPentagonal M : ℤ)) ^ 2))
      rw [abs_mul, abs_neg_one_pow, one_mul] at h1
      linarith
    have hpoly :
        (k : ℤ) * ((M : ℤ) * (3 * (M : ℤ) + 1) + 12 - 3 * (k : ℤ) ^ 2) -
          (2 * (M : ℤ) ^ 2 + 2 * (M : ℤ)) =
        (6 * (d : ℤ) - 1) * (k : ℤ) ^ 2 + (3 * (d : ℤ) ^ 2 - 3 * (d : ℤ) + 10) * (k : ℤ) -
          (2 * (d : ℤ) ^ 2 + 2 * (d : ℤ)) := by
      have hMz : (M : ℤ) = (k : ℤ) + (d : ℤ) := by exact_mod_cast hM
      rw [hMz]
      ring
    have hbigz : (4 : ℤ) ≤ k ∨ (12 : ℤ) ≤ k + d := by
      rcases hbig with hk4 | hM12
      · exact Or.inl (by exact_mod_cast hk4)
      · exact Or.inr (by exact_mod_cast (by omega : 12 ≤ k + d))
    have hkd := quad_gt_138_case2_poly (by exact_mod_cast hk) (by exact_mod_cast hd2) hbigz
    linarith

private lemma coeff_pentagonalTailQuot145_nonneg_of_large (k n : ℕ) (hk : 1 ≤ k)
    (hn : genPentagonal k + 2 * k + 1 ≤ n) (hbig : 4 ≤ k ∨ 222 ≤ n) :
    0 ≤ (pentagonalTailQuot145 ℤ k).coeff n := by
  let S := (Finset.Icc k n).filter (fun m ↦ genPentagonal m ≤ n)
  have hk_in : k ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, (self_le_genPentagonal k).trans (by omega)⟩, by omega⟩
  have hSne : S.Nonempty := ⟨k, hk_in⟩
  let M : ℕ := S.max' hSne
  have hM_mem : M ∈ S := Finset.max'_mem S hSne
  have hkM : k ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).1
  have hMg : genPentagonal M ≤ n := (Finset.mem_filter.mp hM_mem).2
  have hn_lt_succ : n < genPentagonal (M + 1) := by
    by_contra hge
    have hle : genPentagonal (M + 1) ≤ n := not_lt.mp hge
    have hsucc_mem : M + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, (self_le_genPentagonal (M + 1)).trans hle⟩, hle⟩
    have hleM : M + 1 ≤ M := Finset.le_max' S (M + 1) hsucc_mem
    omega
  have hMbig : 4 ≤ k ∨ 12 ≤ M := by
    rcases hbig with hk4 | hn222
    · exact Or.inl hk4
    · refine Or.inr ?_
      by_contra hM11
      have hM12 : M + 1 ≤ 12 := by omega
      have h12 : genPentagonal (M + 1) ≤ genPentagonal 12 := strictMono_genPentagonal.monotone hM12
      have hg12 : genPentagonal 12 = 222 := by decide
      omega
  have h40 := forty_mul_coeff_pentagonalTailQuot145 k n
  have hk40 : 0 < 40 * (pentagonalTailQuot145 ℤ k).coeff n := by
    by_cases hv : vPentagonal M ≤ n
    · have hQ := quad_sum_case1 k n M hkM hv hn_lt_succ
      have hQ_gt := quad_gt_138_case1 k M n hk hkM hMbig hv hn_lt_succ
      have hD := remainder_abs_le_138 (k := k) (n := n) (R1 := M + 1) (R2 := M + 1) (by omega)
        (by omega)
        (fun m hm ↦ (strictMono_genPentagonal.monotone
          (Nat.le_of_lt_succ (Finset.mem_Ico.mp hm).2)).trans hMg)
        (fun m hm ↦ (strictMono_vPentagonal.monotone
          (Nat.le_of_lt_succ (Finset.mem_Ico.mp hm).2)).trans hv)
      rw [hQ, filter_Icc_genPentagonal_eq_Ico hMg hn_lt_succ,
        filter_Icc_vPentagonal_eq_Ico_succ hv hn_lt_succ] at h40
      push_cast at h40
      have hD_lo : -138 ≤
          (∑ m ∈ Finset.Ico k (M + 1), (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20)) -
            (∑ m ∈ Finset.Ico k (M + 1),
              (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20)) :=
        (abs_le.mp hD).1
      linarith
    · have hltv : n < vPentagonal M := not_le.mp hv
      have hkMlt : k < M := by
        by_contra hle
        have heq : M = k := by omega
        rw [heq] at hltv
        have hv_eq := vPentagonal_eq k
        omega
      have hQ := quad_sum_case2 k n M hkMlt hMg hltv
      have hQ_gt := quad_gt_138_case2 k M n hk hkMlt hMbig hMg hltv
      have hU_eq := filter_Icc_genPentagonal_eq_Ico (k := k) hMg hn_lt_succ
      have hV_eq := filter_Icc_vPentagonal_eq_Ico (k := k) hMg hltv
      have hD := remainder_abs_le_138 (k := k) (n := n) (R1 := M + 1) (R2 := M) (by omega)
        (by omega)
        (fun m hm ↦ (strictMono_genPentagonal.monotone
          (Nat.le_of_lt_succ (Finset.mem_Ico.mp hm).2)).trans hMg)
        (fun m hm ↦ ((vPentagonal_lt_genPentagonal_succ m).le.trans
          (strictMono_genPentagonal.monotone
            (by have := (Finset.mem_Ico.mp hm).2; omega))).trans hMg)
      rw [hQ, hU_eq, hV_eq] at h40
      have hD_lo : -138 ≤
          (∑ m ∈ Finset.Ico k (M + 1), (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20)) -
            (∑ m ∈ Finset.Ico k M, (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20)) :=
        (abs_le.mp hD).1
      linarith
  linarith

private def fortyAlphaFast (t : ℕ) : ℤ :=
  ((t : ℤ) + 5) ^ 2 + deltaFast (t % 20)

private lemma fortyAlphaFast_eq (n x : ℕ) (hx : x ≤ n) :
    fortyAlphaFast (n - x) =
      ((n : ℤ) + 5 - (x : ℤ)) ^ 2 + delta145 ((n - x) % 20) := by
  rw [fortyAlphaFast, deltaFast_eq _ (Nat.mod_lt _ (by decide))]
  have hcast : ((n - x : ℕ) : ℤ) + 5 = (n : ℤ) + 5 - (x : ℤ) := by omega
  rw [hcast]

private def fast40BTerm (k n m : ℕ) : ℤ :=
  let sgn : ℤ := if (m - k) % 2 = 0 then 1 else -1
  let g := m * (3 * m + 1) / 2
  let v := (m + 1) * (3 * m + 2) / 2
  let t1 : ℤ := if g ≤ n then fortyAlphaFast (n - g) else 0
  let t2 : ℤ := if v ≤ n then fortyAlphaFast (n - v) else 0
  sgn * (t1 - t2)

private lemma fast40BTerm_eq (k n m : ℕ) :
    fast40BTerm k n m =
      (-1 : ℤ) ^ (m - k) *
          (if genPentagonal m ≤ n then
            ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2 + delta145 ((n - genPentagonal m) % 20)
          else 0) -
        (-1 : ℤ) ^ (m - k) *
          (if vPentagonal m ≤ n then
            ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2 + delta145 ((n - vPentagonal m) % 20)
          else 0) := by
  simp only [fast40BTerm]
  rw [← genPentagonal_def m, ← vPentagonal_def m, ← neg_one_pow_eq_ite_mod (m - k)]
  by_cases hg : genPentagonal m ≤ n <;> by_cases hv : vPentagonal m ≤ n
  · simp only [hg, hv, ↓reduceIte]
    rw [fortyAlphaFast_eq n (genPentagonal m) hg, fortyAlphaFast_eq n (vPentagonal m) hv]
    ring
  · simp only [hg, hv, ↓reduceIte]
    rw [fortyAlphaFast_eq n (genPentagonal m) hg]
    ring
  · simp only [hg, hv, ↓reduceIte]
    rw [fortyAlphaFast_eq n (vPentagonal m) hv]
    ring
  · simp only [hg, hv, ↓reduceIte]
    ring

private def fast40BLoop (k n : ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => fast40BLoop k n m + (if k ≤ m then fast40BTerm k n m else 0)

private lemma fast40BLoop_eq_sum_range (k n M : ℕ) :
    fast40BLoop k n M =
      ∑ m ∈ Finset.range M, (if k ≤ m then fast40BTerm k n m else 0) := by
  induction M with
  | zero => simp [fast40BLoop]
  | succ m ih => rw [fast40BLoop, ih, Finset.sum_range_succ]

private lemma fast40BLoop_twelve_eq (k n : ℕ) (hn : n ≤ 221) :
    fast40BLoop k n 12 = 40 * (pentagonalTailQuot145 ℤ k).coeff n := by
  rw [fast40BLoop_eq_sum_range, forty_mul_coeff_pentagonalTailQuot145]
  simp only [Finset.sum_filter]
  have hcomb :
      (∑ m ∈ Finset.Icc k n,
          (if genPentagonal m ≤ n then
            (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (genPentagonal m : ℤ)) ^ 2
          else 0)) -
        (∑ m ∈ Finset.Icc k n,
          (if vPentagonal m ≤ n then
            (-1 : ℤ) ^ (m - k) * ((n : ℤ) + 5 - (vPentagonal m : ℤ)) ^ 2
          else 0)) +
        ((∑ m ∈ Finset.Icc k n,
            (if genPentagonal m ≤ n then
              (-1 : ℤ) ^ (m - k) * delta145 ((n - genPentagonal m) % 20)
            else 0)) -
          (∑ m ∈ Finset.Icc k n,
            (if vPentagonal m ≤ n then
              (-1 : ℤ) ^ (m - k) * delta145 ((n - vPentagonal m) % 20)
            else 0))) =
      ∑ m ∈ Finset.Icc k n, fast40BTerm k n m := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fast40BTerm_eq]
    split_ifs <;> ring
  rw [hcomb]
  have hsub1 : Finset.Icc k (min n 11) ⊆ Finset.Icc k n :=
    Finset.Icc_subset_Icc_right (min_le_left n 11)
  have hU_eq_Icc : ∑ m ∈ Finset.Icc k (min n 11), fast40BTerm k n m =
      ∑ m ∈ Finset.Icc k n, fast40BTerm k n m := by
    refine Finset.sum_subset hsub1 fun m hm_Icc hm_not ↦ ?_
    rw [Finset.mem_Icc] at hm_Icc hm_not
    have hm12 : 12 ≤ m := by omega
    have hg12 : genPentagonal 12 ≤ genPentagonal m := strictMono_genPentagonal.monotone hm12
    have hg12_val : genPentagonal 12 = 222 := by decide
    have hv := genPentagonal_lt_vPentagonal m
    have hng : ¬ genPentagonal m ≤ n := by omega
    have hnv : ¬ vPentagonal m ≤ n := by omega
    rw [fast40BTerm_eq, ite_eq_right hng, ite_eq_right hnv]
    ring
  have hsub2 : Finset.Icc k (min n 11) ⊆ Finset.range 12 := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  have hU_eq_range : ∑ m ∈ Finset.Icc k (min n 11), fast40BTerm k n m =
      ∑ m ∈ Finset.range 12, (if k ≤ m then fast40BTerm k n m else 0) := by
    have hcongr : ∑ m ∈ Finset.Icc k (min n 11), fast40BTerm k n m =
        ∑ m ∈ Finset.Icc k (min n 11), (if k ≤ m then fast40BTerm k n m else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left (Finset.mem_Icc.mp hm).1]
    rw [hcongr]
    refine Finset.sum_subset hsub2 fun m hm_r hm_not ↦ ?_
    rw [Finset.mem_range] at hm_r
    rw [Finset.mem_Icc] at hm_not
    by_cases hkm : k ≤ m
    · have hnm : n < m := by omega
      have hng : ¬ genPentagonal m ≤ n := by
        have := self_le_genPentagonal m
        omega
      have hnv : ¬ vPentagonal m ≤ n := by
        have := (self_le_genPentagonal m).trans (genPentagonal_lt_vPentagonal m).le
        omega
      rw [ite_eq_left hkm, fast40BTerm_eq, ite_eq_right hng, ite_eq_right hnv]
      ring
    · rw [ite_eq_right hkm]
  rw [← hU_eq_range, hU_eq_Icc]

private lemma fast40BLoop_one_nonneg :
    ∀ q : Fin 12, ∀ r : Fin 20, 0 ≤ fast40BLoop 1 (20 * q.val + r.val) 12 := by
  decide

private lemma fast40BLoop_two_nonneg :
    ∀ q : Fin 12, ∀ r : Fin 20, 0 ≤ fast40BLoop 2 (20 * q.val + r.val) 12 := by
  decide

private lemma fast40BLoop_three_nonneg :
    ∀ q : Fin 12, ∀ r : Fin 20, 0 ≤ fast40BLoop 3 (20 * q.val + r.val) 12 := by
  decide

private lemma coeff_pentagonalTailQuot145_of_mem_base (k : ℕ) (hk1 : k = 1 ∨ k = 2 ∨ k = 3)
    (n : ℕ) (hn : n ≤ 221) :
    0 ≤ (pentagonalTailQuot145 ℤ k).coeff n := by
  let q : Fin 12 := ⟨n / 20, by omega⟩
  let r : Fin 20 := ⟨n % 20, Nat.mod_lt n (by decide)⟩
  have hdiv : 20 * q.val + r.val = n := by dsimp only [q, r]; omega
  have h40 : 0 ≤ 40 * (pentagonalTailQuot145 ℤ k).coeff n := by
    rw [← fast40BLoop_twelve_eq k n hn, ← hdiv]
    rcases hk1 with rfl | rfl | rfl
    · exact fast40BLoop_one_nonneg q r
    · exact fast40BLoop_two_nonneg q r
    · exact fast40BLoop_three_nonneg q r
  linarith

/-- **Liu's positivity theorem for the `(1, 4, 5)` pentagonal tail quotient**:
for every `k ≥ 1` and every `n : ℕ`, `0 ≤ (pentagonalTailQuot145 ℤ k).coeff n`. -/
theorem coeff_pentagonalTailQuot145_nonneg {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ (pentagonalTailQuot145 ℤ k).coeff n := by
  by_cases hn_lo : n < genPentagonal k
  · rw [coeff_pentagonalTailQuot145_eq_zero_of_lt ℤ k hn_lo]
  · by_cases hn_mid : n < genPentagonal k + 2 * k + 1
    · obtain ⟨t, rfl⟩ : ∃ t, n = genPentagonal k + t := ⟨n - genPentagonal k, by omega⟩
      rw [coeff_pentagonalTailQuot145_add_of_lt ℤ k (by omega)]
      exact Int.natCast_nonneg _
    · by_cases hbig : 4 ≤ k ∨ 222 ≤ n
      · exact coeff_pentagonalTailQuot145_nonneg_of_large k n hk (by omega) hbig
      · have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        have hn221 : n ≤ 221 := by omega
        exact coeff_pentagonalTailQuot145_of_mem_base k hk123 n hn221

/-- Every `(1, 4, 5)` pentagonal tail quotient `pentagonalTailQuot145 R k` (`k ≥ 1`) equals
the image of a formal power series with canonical nonnegative natural-number coefficients
`(pentagonalTailQuot145 ℤ k).coeff n`. -/
theorem pentagonalTailQuot145_eq_mk_natCast (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    pentagonalTailQuot145 R k =
      PowerSeries.mk fun n ↦ (((pentagonalTailQuot145 ℤ k).coeff n).toNat : R) := by
  have hcast :
      pentagonalTailQuot145 R k =
        PowerSeries.map (Int.castRingHom R) (pentagonalTailQuot145 ℤ k) := by
    rw [map_pentagonalTailQuot145]
  rw [hcast]
  ext n
  rw [coeff_map, coeff_mk]
  have hnn := coeff_pentagonalTailQuot145_nonneg hk n
  have htoNat :
      (((pentagonalTailQuot145 ℤ k).coeff n).toNat : ℤ) = (pentagonalTailQuot145 ℤ k).coeff n :=
    Int.toNat_of_nonneg hnn
  have hcast_eq := congrArg (Int.castRingHom R) htoNat
  simpa only [map_natCast] using hcast_eq.symm

end PowerSeries
