module

public import PaperLib.Combinatorics.HeffterArray.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions for Integer Relative Heffter Arrays

Parity and modular divisibility obstructions for integer relative Heffter arrays `H_t(n; k)` and
their diagonal specialization `t = k`:
- Parity of the sum of `allowedSupport n k t`
  (`even_sum_allowedSupport_of_isIntRelativeHeffterArrayInt`) and closed-form identity for
  `2 * ∑ m ∈ allowedSupport n k t, m` (`two_mul_sum_allowedSupport`).
- The three necessary conditions of Costa–Morini–Pasotti–Pellegrini (2020) for
  `IsIntRelativeHeffterArrayInt` and `IsIntRelativeHeffterArray`:
  1. When `t ∣ n * k`, either `4 ∣ n * k`, or `4 ∣ n * k + t` with `t % 4 = 1 ∨ t % 4 = 3`.
  2. When `t = 2 * n * k`, `Even k`.
  3. When `t ≠ 2 * n * k` and `¬ t ∣ n * k`, `8 ∣ t + 2 * n * k`.
- Diagonal specialization `t = k` for `3 ≤ k ≤ n` (`IsIntRelativeHeffterArray.diag_necessity`)
  and nonexistence of integer `H_5(n; 5)` for `n % 4 = 1 ∨ n % 4 = 2`.

## Main declarations

- `HeffterArray.even_sum_allowedSupport_of_isIntRelativeHeffterArrayInt`,
  `HeffterArray.two_mul_sum_allowedSupport`.
- `HeffterArray.IsIntRelativeHeffterArrayInt.nec_of_dvd`,
  `HeffterArray.IsIntRelativeHeffterArrayInt.even_of_eq_two_mul`,
  `HeffterArray.IsIntRelativeHeffterArrayInt.eight_dvd_of_not_dvd`.
- `HeffterArray.IsIntRelativeHeffterArray.nec_of_dvd`,
  `HeffterArray.IsIntRelativeHeffterArray.even_of_eq_two_mul`,
  `HeffterArray.IsIntRelativeHeffterArray.eight_dvd_of_not_dvd`.
- `HeffterArray.IsIntRelativeHeffterArray.diag_necessity`,
  `HeffterArray.not_exists_intRelativeHeffterArray_five_of_mod_four_eq_one_or_two`.

## References

* Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
  $\mathrm{H}_k(n;k)$*, arXiv:2609.24399 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace HeffterArray
open scoped Finset

private lemma card_filled_eq_sum_rowCount {n : ℕ} {α : Type*}
    (A : Fin n → Fin n → Option α) :
    #((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ (A p.1 p.2).isSome) =
      ∑ i : Fin n, rowCount A i := by
  simp only [rowCount_def]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n ↦ p.1)
    (t := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.card_bij (fun p _ ↦ p.2)
    (fun ⟨_, _⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2 ▸ hp.1)
    (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ (rfl : _ = _) ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) rfl)
    (fun j hj ↦ ⟨(i, j), by simp_all, rfl⟩)

private lemma two_mul_sum_Icc_one (N : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 N, i = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert (by simp), mul_add, ih]
    ring

private lemma two_mul_sum_allowedSupport_add {n k t : ℕ} (ht : 0 < t)
    (hdvd : t ∣ 2 * n * k) :
    2 * ∑ m ∈ allowedSupport n k t, m +
        relativeStep n k t * ((t - 1) / 2 * ((t - 1) / 2 + 1)) =
      (n * k + (t - 1) / 2) * (n * k + (t - 1) / 2 + 1) := by
  set q := (t - 1) / 2
  set d := relativeStep n k t
  have hd_pos : 0 < d := relativeStep_pos ht
  have hd_mul : d * t = 2 * n * k + t := relativeStep_mul hdvd
  let S := Finset.Icc 1 (n * k + q)
  let M := (Finset.Icc 1 q).image (d * ·)
  have hM_sub : M ⊆ S := by
    intro m hm
    simp only [M, Finset.mem_image, Finset.mem_Icc] at hm
    rcases hm with ⟨j, ⟨hj1, hjq⟩, rfl⟩
    have h2j : 2 * (d * j) ≤ d * (t - 1) := by
      calc 2 * (d * j) = d * (2 * j) := by ring
        _ ≤ d * (2 * q) := Nat.mul_le_mul_left d (by omega)
        _ ≤ d * (t - 1) := Nat.mul_le_mul_left d (by omega)
    have hdt : d * (t - 1) + d = 2 * n * k + t := by
      calc d * (t - 1) + d = d * ((t - 1) + 1) := by ring
        _ = d * t := by rw [Nat.sub_add_cancel ht]
        _ = 2 * n * k + t := hd_mul
    have hbound : 2 * (d * j) ≤ 2 * (n * k) + t - 1 := by
      rw [← mul_assoc 2 n k]; omega
    simp only [S, Finset.mem_Icc]
    exact ⟨Nat.mul_pos hd_pos hj1, by omega⟩
  have hsupp_eq : allowedSupport n k t = S \ M := by
    ext m
    simp only [mem_allowedSupport, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image, S, M]
    rw [mul_assoc 2 n k]
    constructor
    · rintro ⟨hm1, hm2, hndvd⟩
      refine ⟨⟨hm1, ?_⟩, ?_⟩
      · by_contra hgt
        have ht2 : t % 2 = 0 ∧ m = n * k + q + 1 ∧ 2 * m = 2 * (n * k) + t := by omega
        have hm_mul : m = d * (q + 1) := by
          have h2m : 2 * m = 2 * (d * (q + 1)) := by
            calc 2 * m = 2 * (n * k) + t := ht2.2.2
              _ = 2 * n * k + t := by ring
              _ = d * t := hd_mul.symm
              _ = d * (2 * (q + 1)) := by congr 1; omega
              _ = 2 * (d * (q + 1)) := by ring
          omega
        exact hndvd ⟨q + 1, hm_mul⟩
      · rintro ⟨j, _, rfl⟩
        exact hndvd ⟨j, rfl⟩
    · rintro ⟨⟨hm1, hm2⟩, hno⟩
      refine ⟨hm1, by omega, ?_⟩
      rintro ⟨j, rfl⟩
      have hj1 : 1 ≤ j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        subst hjz
        simp at hm1
      have h2j : d * (2 * j) < d * t := by
        calc d * (2 * j) = 2 * (d * j) := by ring
          _ ≤ 2 * (n * k + q) := Nat.mul_le_mul_left 2 hm2
          _ < 2 * n * k + t := by rw [mul_assoc 2 n k]; omega
          _ = d * t := hd_mul.symm
      have hjlt : 2 * j < t := Nat.lt_of_mul_lt_mul_left h2j
      exact hno ⟨j, ⟨hj1, by omega⟩, rfl⟩
  have hadd : ∑ m ∈ allowedSupport n k t, m + ∑ m ∈ M, m = ∑ m ∈ S, m := by
    rw [hsupp_eq]
    exact Finset.sum_sdiff hM_sub
  have hM_sum : ∑ m ∈ M, m = d * ∑ j ∈ Finset.Icc 1 q, j := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hd_pos.ne' hab), ← Finset.mul_sum]
  calc 2 * ∑ m ∈ allowedSupport n k t, m + d * (q * (q + 1))
      = 2 * ∑ m ∈ allowedSupport n k t, m + d * (2 * ∑ j ∈ Finset.Icc 1 q, j) := by
          rw [two_mul_sum_Icc_one]
    _ = 2 * (∑ m ∈ allowedSupport n k t, m + ∑ m ∈ M, m) := by rw [hM_sum]; ring
    _ = 2 * ∑ m ∈ S, m := by rw [hadd]
    _ = (n * k + q) * (n * k + q + 1) := two_mul_sum_Icc_one _

/-- For any integer relative Heffter array `B : H_t(n; k)`, the sum of elements in
`allowedSupport n k t` is even. -/
theorem even_sum_allowedSupport_of_isIntRelativeHeffterArrayInt {n k t : ℕ}
    {B : Fin n → Fin n → Option ℤ} (hB : IsIntRelativeHeffterArrayInt n k t B) :
    2 ∣ ∑ m ∈ allowedSupport n k t, m := by
  rcases isIntRelativeHeffterArrayInt_iff.mp hB with
    ⟨ht, hdvd, hrow, _, _, hsupp, hrowSum, _⟩
  let cells : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ (B p.1 p.2).isSome
  let f : Fin n × Fin n → ℕ := fun p ↦ ((B p.1 p.2).getD 0).natAbs
  have himage : cells.image f = allowedSupport n k t := by
    rw [← hsupp]
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_supportFinset, cells, f]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hij
      exact ⟨i, j, z, hz, by simp [hz]⟩
    · rintro ⟨i, j, z, hz, rfl⟩
      exact ⟨(i, j), by simp [hz], by simp [hz]⟩
  have hinj : Set.InjOn f cells := by
    rw [← Finset.card_image_iff, himage, card_filled_eq_sum_rowCount,
      card_allowedSupport ht hdvd]
    simp [hrow]
  have hsum_eq : ∑ m ∈ allowedSupport n k t, m = ∑ p ∈ cells, f p := by
    rw [← himage, Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
  have hsum_cells_zero : ∑ p ∈ cells, (B p.1 p.2).getD 0 = 0 := by
    have hsub : ∑ p ∈ cells, (B p.1 p.2).getD 0 = ∑ p : Fin n × Fin n, (B p.1 p.2).getD 0 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      cases h : B p.1 p.2 with
      | none => simp
      | some z => simp [cells, h] at hp
    rw [hsub, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa [rowSum_def] using hrowSum i
  have hpar : ∀ z : ℤ, (2 : ℤ) ∣ (z.natAbs : ℤ) - z := fun z ↦ by
    rcases Int.natAbs_eq z with h | h <;> [exact ⟨0, by omega⟩; exact ⟨-z, by omega⟩]
  have hdvd_diff :
      (2 : ℤ) ∣ ∑ p ∈ cells, (f p : ℤ) - ∑ p ∈ cells, (B p.1 p.2).getD 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun p _ ↦ hpar ((B p.1 p.2).getD 0)
  rw [hsum_cells_zero, sub_zero] at hdvd_diff
  have hcast : ((∑ m ∈ allowedSupport n k t, m : ℕ) : ℤ) = ∑ p ∈ cells, (f p : ℤ) := by
    rw [hsum_eq, Nat.cast_sum]
  rw [← hcast] at hdvd_diff
  exact Int.natCast_dvd_natCast.mp hdvd_diff

/-- When `0 < t` and `t ∣ 2 * n * k`, twice the sum of `allowedSupport n k t` equals
`(n * k + q) * (n * k + q + 1) - relativeStep n k t * (q * (q + 1))`, where `q = (t - 1) / 2`. -/
theorem two_mul_sum_allowedSupport {n k t : ℕ} (ht : 0 < t) (hdvd : t ∣ 2 * n * k) :
    2 * ∑ m ∈ allowedSupport n k t, m =
      (n * k + (t - 1) / 2) * (n * k + (t - 1) / 2 + 1) -
        relativeStep n k t * ((t - 1) / 2 * ((t - 1) / 2 + 1)) :=
  Nat.eq_sub_of_add_eq (two_mul_sum_allowedSupport_add ht hdvd)

/-- First necessary condition for an integer relative Heffter array `H_t(n; k)`: if `t ∣ n * k`,
then either `4 ∣ n * k`, or `4 ∣ n * k + t` with `t % 4 = 1 ∨ t % 4 = 3`. -/
theorem IsIntRelativeHeffterArrayInt.nec_of_dvd {n k t : ℕ} {B : Fin n → Fin n → Option ℤ}
    (hB : IsIntRelativeHeffterArrayInt n k t B) (hdvd : t ∣ n * k) :
    4 ∣ n * k ∨ (4 ∣ n * k + t ∧ (t % 4 = 1 ∨ t % 4 = 3)) := by
  have ht : 0 < t := hB.1
  have hdvd2 : t ∣ 2 * n * k := hB.2.1
  obtain ⟨s, hs⟩ := even_sum_allowedSupport_of_isIntRelativeHeffterArrayInt hB
  have hadd := two_mul_sum_allowedSupport_add ht hdvd2
  rw [hs] at hadd
  obtain ⟨m, hm⟩ := hdvd
  have hd : relativeStep n k t = 2 * m + 1 := by
    have hmul := relativeStep_mul hdvd2
    rw [mul_assoc 2 n k, hm] at hmul
    exact Nat.mul_right_cancel ht (by linarith)
  rw [hd] at hadd
  set q := (t - 1) / 2
  have hzmod : ((2 * (2 * s) + (2 * m + 1) * (q * (q + 1)) : ℕ) : ZMod 4) =
      (((n * k + q) * (n * k + q + 1) : ℕ) : ZMod 4) := congr_arg Nat.cast hadd
  have h4s : ((2 * (2 * s) : ℕ) : ZMod 4) = 0 := by
    have hmul4 : 2 * (2 * s) = 4 * s := by ring
    rw [hmul4, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rcases Nat.mod_two_eq_zero_or_one t with ht2 | ht2
  · have htq : t = 2 * q + 2 := by omega
    have hnk : n * k = (2 * q + 2) * m := by rw [hm, htq]
    have hzm : (2 * (m : ZMod 4) + 1) * ((q : ZMod 4) * ((q : ZMod 4) + 1)) =
        ((2 * (q : ZMod 4) + 2) * (m : ZMod 4) + (q : ZMod 4)) *
          ((2 * (q : ZMod 4) + 2) * (m : ZMod 4) + (q : ZMod 4) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul, h4s, hnk] using hzmod
    have hdec : ∀ mz qz : ZMod 4,
        (2 * mz + 1) * (qz * (qz + 1)) =
          ((2 * qz + 2) * mz + qz) * ((2 * qz + 2) * mz + qz + 1) →
        (2 * qz + 2) * mz = 0 := by decide
    have h0 := hdec (m : ZMod 4) (q : ZMod 4) hzm
    have hnk0 : ((n * k : ℕ) : ZMod 4) = 0 := by
      simpa [hnk, Nat.cast_add, Nat.cast_mul] using h0
    exact Or.inl ((ZMod.natCast_eq_zero_iff (n * k) 4).mp hnk0)
  · have htq : t = 2 * q + 1 := by omega
    have hnk : n * k = (2 * q + 1) * m := by rw [hm, htq]
    have hzm : (2 * (m : ZMod 4) + 1) * ((q : ZMod 4) * ((q : ZMod 4) + 1)) =
        ((2 * (q : ZMod 4) + 1) * (m : ZMod 4) + (q : ZMod 4)) *
          ((2 * (q : ZMod 4) + 1) * (m : ZMod 4) + (q : ZMod 4) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul, h4s, hnk] using hzmod
    have hdec : ∀ mz qz : ZMod 4,
        (2 * mz + 1) * (qz * (qz + 1)) =
          ((2 * qz + 1) * mz + qz) * ((2 * qz + 1) * mz + qz + 1) →
        (2 * qz + 1) * mz = 0 ∨
          ((2 * qz + 1) * mz + (2 * qz + 1) = 0 ∧
            (2 * qz + 1 = 1 ∨ 2 * qz + 1 = 3)) := by decide
    rcases hdec (m : ZMod 4) (q : ZMod 4) hzm with h0 | ⟨h0, htmod⟩
    · have hnk0 : ((n * k : ℕ) : ZMod 4) = 0 := by
        simpa [hnk, Nat.cast_add, Nat.cast_mul] using h0
      exact Or.inl ((ZMod.natCast_eq_zero_iff (n * k) 4).mp hnk0)
    · refine Or.inr ⟨(ZMod.natCast_eq_zero_iff (n * k + t) 4).mp ?_, ?_⟩
      · simpa [hnk, htq, Nat.cast_add, Nat.cast_mul] using h0
      · have htc : ((t : ℕ) : ZMod 4) = 2 * (q : ZMod 4) + 1 := by
          simp [htq, Nat.cast_add, Nat.cast_mul]
        rw [← htc] at htmod
        rcases htmod with h1 | h3
        · left
          exact (ZMod.val_natCast (n := 4) t).symm.trans (congr_arg ZMod.val h1)
        · right
          exact (ZMod.val_natCast (n := 4) t).symm.trans (congr_arg ZMod.val h3)

/-- Second necessary condition for an integer relative Heffter array `H_t(n; k)`: if
`t = 2 * n * k`, then `k` is even. -/
theorem IsIntRelativeHeffterArrayInt.even_of_eq_two_mul {n k t : ℕ}
    {B : Fin n → Fin n → Option ℤ} (hB : IsIntRelativeHeffterArrayInt n k t B)
    (hteq : t = 2 * n * k) : Even k := by
  rcases isIntRelativeHeffterArrayInt_iff.mp hB with
    ⟨ht, hdvd, hrow, _, _, hsupp, hrowSum, _⟩
  have hn : 0 < n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    subst hnz
    simp at hteq
    omega
  have hd2 : relativeStep n k t = 2 := by
    have hmul := relativeStep_mul hdvd
    rw [← hteq] at hmul
    exact Nat.mul_right_cancel ht (by simpa [two_mul] using hmul)
  let i₀ : Fin n := ⟨0, hn⟩
  let S₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ (B i₀ j).isSome
  have hcard : #S₀ = k := by simpa [rowCount_def, S₀] using hrow i₀
  have hsum_zero : ∑ j : Fin n, (((B i₀ j).getD 0 : ℤ) : ZMod 2) = 0 := by
    have h0 := congr_arg (Int.cast : ℤ → ZMod 2) (hrowSum i₀)
    simpa [rowSum_def, Int.cast_sum] using h0
  have hentry : ∀ j ∈ S₀, (((B i₀ j).getD 0 : ℤ) : ZMod 2) = 1 := by
    intro j hj
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hj
    have hmem : z.natAbs ∈ allowedSupport n k t :=
      hsupp ▸ mem_supportFinset.mpr ⟨i₀, j, z, hz, rfl⟩
    have hndvd : ¬ 2 ∣ z.natAbs := by
      rw [← hd2]
      exact (mem_allowedSupport.mp hmem).2.2
    have hne0 : ((z : ℤ) : ZMod 2) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact hndvd (Int.natCast_dvd.mp h0)
    have hval : ((z : ℤ) : ZMod 2).val < 2 := ZMod.val_lt _
    have hval0 : ((z : ℤ) : ZMod 2).val ≠ 0 := by
      intro hv
      exact hne0 (ZMod.val_injective 2 (by simp [hv]))
    have hval1 : ((z : ℤ) : ZMod 2).val = 1 := by omega
    simpa [hz] using ZMod.val_injective 2 (by simpa [ZMod.val_one] using hval1)
  have hsum_sub :
      ∑ j ∈ S₀, (((B i₀ j).getD 0 : ℤ) : ZMod 2) =
        ∑ j : Fin n, (((B i₀ j).getD 0 : ℤ) : ZMod 2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    cases h : B i₀ j with
    | none => simp
    | some z => simp [S₀, h] at hj
  have hk0 : (k : ZMod 2) = 0 := by
    calc (k : ZMod 2) = (#S₀ : ZMod 2) := by rw [hcard]
      _ = ∑ _j ∈ S₀, (1 : ZMod 2) := by simp
      _ = ∑ j ∈ S₀, (((B i₀ j).getD 0 : ℤ) : ZMod 2) :=
          Finset.sum_congr rfl fun j hj ↦ (hentry j hj).symm
      _ = 0 := hsum_sub.trans hsum_zero
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff k 2).mp hk0)

/-- Third necessary condition for an integer relative Heffter array `H_t(n; k)`: if `t ≠ 2 * n * k`
and `¬ t ∣ n * k`, then `8 ∣ t + 2 * n * k`. -/
theorem IsIntRelativeHeffterArrayInt.eight_dvd_of_not_dvd {n k t : ℕ}
    {B : Fin n → Fin n → Option ℤ} (hB : IsIntRelativeHeffterArrayInt n k t B)
    (htne : t ≠ 2 * n * k) (hndvd : ¬ t ∣ n * k) : 8 ∣ t + 2 * n * k := by
  have ht : 0 < t := hB.1
  have hdvd2 : t ∣ 2 * n * k := hB.2.1
  have ht_even : 2 ∣ t := by
    by_contra hodd
    have hcop : Nat.Coprime t 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
    exact hndvd (hcop.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hdvd2))
  obtain ⟨s, rfl⟩ := ht_even
  have hs_pos : 0 < s := by omega
  obtain ⟨s₁, rfl⟩ : ∃ s₁, s = s₁ + 1 := ⟨s - 1, by omega⟩
  have hs_dvd : s₁ + 1 ∣ n * k :=
    Nat.dvd_of_mul_dvd_mul_left zero_lt_two (by simpa [mul_assoc] using hdvd2)
  obtain ⟨m, hm⟩ := hs_dvd
  have hm_odd : ¬ 2 ∣ m := by
    rintro ⟨u, rfl⟩
    apply hndvd
    refine ⟨u, ?_⟩
    rw [hm]
    ring
  obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 3 := by
    have hm1 : m ≠ 1 := by
      rintro rfl
      apply htne
      rw [mul_assoc 2 n k, hm]
      ring
    exact ⟨(m - 3) / 2, by omega⟩
  have hd_eq : relativeStep n k (2 * (s₁ + 1)) = 2 * a + 4 := by
    have hmul := relativeStep_mul hdvd2
    rw [mul_assoc 2 n k, hm] at hmul
    exact Nat.mul_right_cancel ht (by linarith)
  obtain ⟨S, hS⟩ := even_sum_allowedSupport_of_isIntRelativeHeffterArrayInt hB
  have hadd := two_mul_sum_allowedSupport_add ht hdvd2
  have hq : (2 * (s₁ + 1) - 1) / 2 = s₁ := by omega
  rw [hS, hd_eq, hq, hm] at hadd
  have h4S : 2 * (2 * S) = 2 * ((a + 2) * (2 * a + 3) * (s₁ + 1) ^ 2) := by
    have hpoly :
        ((s₁ + 1) * (2 * a + 3) + s₁) * ((s₁ + 1) * (2 * a + 3) + s₁ + 1) =
          (2 * a + 4) * (s₁ * (s₁ + 1)) + 2 * ((a + 2) * (2 * a + 3) * (s₁ + 1) ^ 2) := by
      ring
    linarith
  have h2S : 2 * S = (a + 2) * (2 * a + 3) * (s₁ + 1) ^ 2 := by omega
  have hdvd_prod : 2 ∣ (a + 2) * (2 * a + 3) * (s₁ + 1) ^ 2 := ⟨S, h2S.symm⟩
  have hcase : 2 ∣ a + 2 ∨ 2 ∣ s₁ + 1 := by
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hdvd_prod with h12 | h3
    · rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h12 with h1 | h2
      · exact Or.inl h1
      · exfalso
        omega
    · rw [sq] at h3
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h3 with h3a | h3b
      · exact Or.inr h3a
      · exact Or.inr h3b
  have htot : 2 * (s₁ + 1) + 2 * n * k = 4 * (a + 2) * (s₁ + 1) := by
    rw [mul_assoc 2 n k, hm]
    ring
  rw [htot]
  rcases hcase with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact ⟨u * (s₁ + 1), by rw [hu]; ring⟩
  · exact ⟨(a + 2) * u, by rw [hu]; ring⟩

/-- First necessary condition for an integer relative Heffter array `H_t(n; k)` over
`ZMod (2 * n * k + t)`: if `t ∣ n * k`, then either `4 ∣ n * k`, or `4 ∣ n * k + t` with
`t % 4 = 1 ∨ t % 4 = 3`. -/
theorem IsIntRelativeHeffterArray.nec_of_dvd {n k t : ℕ}
    {A : Fin n → Fin n → Option (ZMod (2 * n * k + t))}
    (hA : IsIntRelativeHeffterArray n k t A) (hdvd : t ∣ n * k) :
    4 ∣ n * k ∨ (4 ∣ n * k + t ∧ (t % 4 = 1 ∨ t % 4 = 3)) :=
  hA.toIsIntRelativeHeffterArrayInt.nec_of_dvd hdvd

/-- Second necessary condition for an integer relative Heffter array `H_t(n; k)` over
`ZMod (2 * n * k + t)`: if `t = 2 * n * k`, then `k` is even. -/
theorem IsIntRelativeHeffterArray.even_of_eq_two_mul {n k t : ℕ}
    {A : Fin n → Fin n → Option (ZMod (2 * n * k + t))}
    (hA : IsIntRelativeHeffterArray n k t A) (hteq : t = 2 * n * k) : Even k :=
  hA.toIsIntRelativeHeffterArrayInt.even_of_eq_two_mul hteq

/-- Third necessary condition for an integer relative Heffter array `H_t(n; k)` over
`ZMod (2 * n * k + t)`: if `t ≠ 2 * n * k` and `¬ t ∣ n * k`, then `8 ∣ t + 2 * n * k`. -/
theorem IsIntRelativeHeffterArray.eight_dvd_of_not_dvd {n k t : ℕ}
    {A : Fin n → Fin n → Option (ZMod (2 * n * k + t))}
    (hA : IsIntRelativeHeffterArray n k t A) (htne : t ≠ 2 * n * k) (hndvd : ¬ t ∣ n * k) :
    8 ∣ t + 2 * n * k :=
  hA.toIsIntRelativeHeffterArrayInt.eight_dvd_of_not_dvd htne hndvd

/-- Necessary conditions for a diagonal integer relative Heffter array `H_k(n; k)` with
`3 ≤ k ≤ n`. -/
theorem IsIntRelativeHeffterArray.diag_necessity {n k : ℕ}
    {A : Fin n → Fin n → Option (ZMod (2 * n * k + k))}
    (hA : IsIntRelativeHeffterArray n k k A) (hk : 3 ≤ k) (hkn : k ≤ n) :
    (Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hr : r % 4 < 4 := Nat.mod_lt r (by decide)
  have hs : s % 4 < 4 := Nat.mod_lt s (by decide)
  have hr2 : (3 + r) % 2 = (3 + r % 4) % 2 := by omega
  have hns2 : (3 + r + s) % 2 = (3 + r % 4 + s % 4) % 2 := by omega
  have hr4 : (3 + r) % 4 = (3 + r % 4) % 4 := by omega
  have hns4 : (3 + r + s) % 4 = (3 + r % 4 + s % 4) % 4 := by omega
  have hnec := hA.nec_of_dvd (dvd_mul_left (3 + r) (3 + r + s))
  rw [Nat.odd_iff, Nat.even_iff, hr2, hns2, hr4, hns4]
  rcases hnec with h4 | ⟨h4, hmod⟩
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hr4, hns4] at h4
    interval_cases hr0 : r % 4 <;> interval_cases hs0 : s % 4 <;> simp_all
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hr4, hns4] at h4
    rw [hr4] at hmod
    interval_cases hr0 : r % 4 <;> interval_cases hs0 : s % 4 <;> simp_all

/-- No integer relative Heffter array `H_5(n; 5)` exists when `n % 4 = 1` or `n % 4 = 2`. -/
theorem not_exists_intRelativeHeffterArray_five_of_mod_four_eq_one_or_two {n : ℕ}
    (hn : n % 4 = 1 ∨ n % 4 = 2) : ¬ ∃ A, IsIntRelativeHeffterArray n 5 5 A := by
  rintro ⟨A, hA⟩
  rcases hA.nec_of_dvd (dvd_mul_left 5 n) with h4 | ⟨h4, _⟩
  · rw [Nat.dvd_iff_mod_eq_zero] at h4; omega
  · rw [Nat.dvd_iff_mod_eq_zero] at h4; omega

end HeffterArray
