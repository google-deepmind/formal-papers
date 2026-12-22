module

public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq

/-!
# Exponential GCD Laws for `a ^ m ± 1` and `a ^ n ± 1`

This module complements `Nat.pow_sub_one_gcd_pow_sub_one` from `Mathlib.Data.Nat.GCD.Basic` with
complete closed-form greatest common divisor identities for `a ^ m + 1` with `a ^ n + 1` and for
`a ^ m - 1` with `a ^ n + 1`, together with odd/even-multiple divisibility and even-base
coprimality corollaries.

Writing `h := Nat.gcd m n`, `m' := m / h`, and `n' := n / h`, coprimality of `m'` and `n'` (when
`0 < h`) implies that at most one of `m'` and `n'` is even, yielding complete parity dichotomies:
* `Nat.gcd (a ^ m + 1) (a ^ n + 1)` equals `a ^ h + 1` when both `m'` and `n'` are odd, and equals
  `if Even a then 1 else 2` when one of `m'` and `n'` is even (covering all `m, n : ℕ` with
  `0 < Nat.gcd m n`).
* `Nat.gcd (a ^ m - 1) (a ^ n + 1)` equals `a ^ h + 1` whenever `m'` is even (for all `a : ℕ`),
  and equals `if Even a then 1 else 2` whenever `0 < a` and `m'` is odd (in particular whenever
  `0 < a` and `Odd m`).

## Main declarations

* `Nat.pow_add_one_dvd_pow_add_one_of_odd_mul`, `Nat.pow_add_one_dvd_pow_sub_one_of_even_mul`:
  divisibility of `a ^ (h * k) + 1` (for `Odd k`) and `a ^ (h * k) - 1` (for `Even k`) by
  `a ^ h + 1`.
* `Nat.gcd_pow_add_one_pow_add_one_of_odd_of_odd`,
  `Nat.gcd_pow_add_one_pow_add_one_of_odd_of_even`,
  `Nat.gcd_pow_add_one_pow_add_one_of_even_of_odd`, `Nat.gcd_pow_add_one_pow_add_one_eq`,
  `Nat.gcd_pow_add_one_pow_add_one`: closed-form GCD formulas for `a ^ m + 1` and `a ^ n + 1`.
* `Nat.gcd_pow_sub_one_pow_add_one_of_odd_div`, `Nat.gcd_pow_sub_one_pow_add_one_of_odd`,
  `Nat.gcd_pow_sub_one_pow_add_one_of_even_div`, `Nat.gcd_pow_sub_one_pow_add_one`: closed-form
  GCD formulas for `a ^ m - 1` and `a ^ n + 1`.
* `Nat.coprime_pow_sub_one_pow_add_one_of_even`,
  `Nat.coprime_pow_sub_one_pow_add_one_of_even_of_odd`,
  `Nat.coprime_pow_add_one_pow_add_one_of_even`: even-base coprimality corollaries.
* `Nat.gcd_pow_add_one_two_six_three_witness`, `Nat.gcd_pow_add_one_two_nine_three_witness`,
  `Nat.gcd_pow_add_one_three_six_three_witness`,
  `Nat.gcd_pow_sub_one_pow_add_one_two_six_three_witness`,
  `Nat.gcd_pow_sub_one_pow_add_one_three_three_four_witness`,
  `Nat.gcd_pow_add_one_zero_exp_sharpness_witness`,
  `Nat.gcd_pow_sub_one_pow_add_one_zero_base_sharpness_witness`: concrete numerical evaluations
  and boundary-sharpness witnesses.

## References

* Vishnuram Arumugam, *Large Ree groups acting point and line-primitively on finite generalised
  quadrangles*, arXiv:2610.39690 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Private divisibility, parity, and congruence helpers -/

private lemma add_one_dvd_sq_sub_one (x : ℕ) : x + 1 ∣ x ^ 2 - 1 :=
  ⟨x - 1, by simpa only [one_pow] using Nat.sq_sub_sq x 1⟩

private lemma modEq_one_of_dvd_sub_one {d y : ℕ} (hy : 1 ≤ y) (h : d ∣ y - 1) :
    y ≡ 1 [MOD d] := by
  obtain ⟨c, hc⟩ := h
  have hy' : y = 1 + d * c := by omega
  rw [Nat.ModEq, hy', Nat.add_mul_mod_self_left]

private lemma dvd_of_dvd_of_modEq {d x y : ℕ} (hdx : d ∣ x) (hxy : x ≡ y [MOD d]) : d ∣ y :=
  (Nat.ModEq.dvd_iff hxy dvd_rfl).mp hdx

private lemma pow_modEq_self_of_sq_modEq_one {d x k : ℕ} (hsq : x ^ 2 ≡ 1 [MOD d]) (hk : Odd k) :
    x ^ k ≡ x [MOD d] := by
  obtain ⟨j, rfl⟩ := hk
  rw [pow_add, pow_mul, pow_one]
  simpa only [one_pow, one_mul] using (hsq.pow j).mul_right x

private lemma pow_modEq_one_of_sq_modEq_one {d x k : ℕ} (hsq : x ^ 2 ≡ 1 [MOD d]) (hk : Even k) :
    x ^ k ≡ 1 [MOD d] := by
  obtain ⟨j, rfl⟩ := hk
  rw [← two_mul, pow_mul]
  simpa only [one_pow] using hsq.pow j

private lemma sq_modEq_one_of_dvd_pow_add_one {d x m' n' : ℕ} (hx : 0 < x)
    (hcop : Nat.Coprime m' n') (hm : d ∣ x ^ m' + 1) (hn : d ∣ x ^ n' + 1) :
    x ^ 2 ≡ 1 [MOD d] := by
  refine modEq_one_of_dvd_sub_one (Nat.one_le_pow 2 x hx) ?_
  have h1 : d ∣ x ^ (2 * m') - 1 := by
    rw [mul_comm, pow_mul]
    exact hm.trans (add_one_dvd_sq_sub_one (x ^ m'))
  have h2 : d ∣ x ^ (2 * n') - 1 := by
    rw [mul_comm, pow_mul]
    exact hn.trans (add_one_dvd_sq_sub_one (x ^ n'))
  have hg : d ∣ Nat.gcd (x ^ (2 * m') - 1) (x ^ (2 * n') - 1) := Nat.dvd_gcd h1 h2
  rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hg

private lemma eq_ite_of_dvd_two {d : ℕ} {P : Prop} [Decidable P] (hd2 : d ∣ 2)
    (hpos : P → ¬ 2 ∣ d) (hneg : ¬ P → 2 ∣ d) : d = if P then 1 else 2 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd2 (by decide)
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  split_ifs with h
  · have hnd := hpos h
    omega
  · exact Nat.dvd_antisymm hd2 (hneg h)

private lemma gcd_pow_add_one_two (a : ℕ) {h : ℕ} (hh : 0 < h) :
    Nat.gcd (a ^ h + 1) 2 = if Even a then 1 else 2 := by
  refine eq_ite_of_dvd_two (Nat.gcd_dvd_right _ _) (fun ha h2 ↦ ?_) (fun ha ↦ ?_)
  · have h2a : 2 ∣ a ^ h := dvd_pow (even_iff_two_dvd.mp ha) hh.ne'
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp (h2.trans (Nat.gcd_dvd_left _ _))
    omega
  · have h2s : 2 ∣ a ^ h + 1 :=
      even_iff_two_dvd.mp ((Nat.not_even_iff_odd.mp ha).pow.add_odd odd_one)
    exact Nat.dvd_gcd h2s dvd_rfl

private lemma gcd_pow_sub_one_two {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    Nat.gcd (a ^ m - 1) 2 = if Even a then 1 else 2 := by
  have h1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
  refine eq_ite_of_dvd_two (Nat.gcd_dvd_right _ _) (fun hae h2 ↦ ?_) (fun hao ↦ ?_)
  · obtain ⟨u, hu⟩ := dvd_pow (even_iff_two_dvd.mp hae) hm.ne'
    obtain ⟨v, hv⟩ := h2.trans (Nat.gcd_dvd_left _ _)
    omega
  · obtain ⟨k, hk⟩ := (Nat.not_even_iff_odd.mp hao).pow (n := m)
    exact Nat.dvd_gcd ⟨k, by omega⟩ dvd_rfl

private lemma odd_of_coprime_of_even {m n : ℕ} (hcop : Nat.Coprime m n) (hm : Even m) : Odd n := by
  refine Nat.not_even_iff_odd.mp fun hn ↦ ?_
  have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (even_iff_two_dvd.mp hm) (even_iff_two_dvd.mp hn)
  rw [hcop.gcd_eq_one] at h2
  omega

private lemma pos_of_odd_div_gcd {m n : ℕ} (hmo : Odd (m / Nat.gcd m n)) : 0 < m := by
  rcases eq_zero_or_pos m with rfl | hm
  · simp at hmo
  · exact hm

private lemma gcd_pow_add_one_dvd_of_coprime_odd {x m' n' : ℕ} (hx : 0 < x)
    (hcop : Nat.Coprime m' n') (hmo : Odd m') :
    Nat.gcd (x ^ m' + 1) (x ^ n' + 1) ∣ x + 1 := by
  have hsq := sq_modEq_one_of_dvd_pow_add_one hx hcop (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  exact dvd_of_dvd_of_modEq (Nat.gcd_dvd_left _ _)
    ((pow_modEq_self_of_sq_modEq_one hsq hmo).add_right 1)

private lemma gcd_pow_add_one_eq_gcd_two_of_coprime_odd_even {x m' n' : ℕ} (hx : 0 < x)
    (hcop : Nat.Coprime m' n') (hmo : Odd m') (hne : Even n') :
    Nat.gcd (x ^ m' + 1) (x ^ n' + 1) = Nat.gcd (x + 1) 2 := by
  have hsq := sq_modEq_one_of_dvd_pow_add_one hx hcop (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hd_x : Nat.gcd (x ^ m' + 1) (x ^ n' + 1) ∣ x + 1 :=
    dvd_of_dvd_of_modEq (Nat.gcd_dvd_left _ _)
      ((pow_modEq_self_of_sq_modEq_one hsq hmo).add_right 1)
  have hd_two : Nat.gcd (x ^ m' + 1) (x ^ n' + 1) ∣ 2 :=
    dvd_of_dvd_of_modEq (Nat.gcd_dvd_right _ _)
      ((pow_modEq_one_of_sq_modEq_one hsq hne).add_right 1)
  have hg_left : Nat.gcd (x + 1) 2 ∣ x ^ m' + 1 := by
    have h1 : x + 1 ∣ x ^ m' + 1 := by
      simpa only [one_pow] using hmo.nat_add_dvd_pow_add_pow (x := x) (y := 1)
    exact (Nat.gcd_dvd_left _ _).trans h1
  have hg_right : Nat.gcd (x + 1) 2 ∣ x ^ n' + 1 := by
    have hg_sq : x ^ 2 ≡ 1 [MOD Nat.gcd (x + 1) 2] :=
      modEq_one_of_dvd_sub_one (Nat.one_le_pow 2 x hx)
        ((Nat.gcd_dvd_left _ _).trans (add_one_dvd_sq_sub_one x))
    exact dvd_of_dvd_of_modEq (Nat.gcd_dvd_right _ _)
      ((pow_modEq_one_of_sq_modEq_one hg_sq hne).add_right 1).symm
  exact Nat.dvd_antisymm (Nat.dvd_gcd hd_x hd_two) (Nat.dvd_gcd hg_left hg_right)

private lemma gcd_pow_sub_one_pow_add_one_dvd_two_of_coprime_odd {x m' n' : ℕ} (hx : 0 < x)
    (hcop : Nat.Coprime m' n') (hmo : Odd m') :
    Nat.gcd (x ^ m' - 1) (x ^ n' + 1) ∣ 2 := by
  have hcop2 : Nat.Coprime m' (2 * n') := by
    refine Nat.Coprime.mul_right ?_ hcop
    refine Nat.dvd_antisymm ?_ (one_dvd _)
    have h2 : Nat.gcd m' 2 ∣ 2 := Nat.gcd_dvd_right _ _
    have hnd : ¬ 2 ∣ m' := fun h2m ↦ Nat.not_even_iff_odd.mpr hmo (even_iff_two_dvd.mpr h2m)
    have hle : Nat.gcd m' 2 ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hpos : 0 < Nat.gcd m' 2 := Nat.pos_of_dvd_of_pos h2 (by decide)
    have hne2 : Nat.gcd m' 2 ≠ 2 := fun heq ↦ hnd (heq ▸ Nat.gcd_dvd_left m' 2)
    have h1 : Nat.gcd m' 2 = 1 := by omega
    exact h1 ▸ dvd_rfl
  have hd_x : Nat.gcd (x ^ m' - 1) (x ^ n' + 1) ∣ x - 1 := by
    have h2 : Nat.gcd (x ^ m' - 1) (x ^ n' + 1) ∣ x ^ (2 * n') - 1 := by
      rw [mul_comm, pow_mul]
      exact (Nat.gcd_dvd_right _ _).trans (add_one_dvd_sq_sub_one (x ^ n'))
    have hg := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h2
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, hcop2.gcd_eq_one, pow_one] at hg
  have hx_mod : x ≡ 1 [MOD Nat.gcd (x ^ m' - 1) (x ^ n' + 1)] :=
    modEq_one_of_dvd_sub_one hx hd_x
  have hxn_mod : x ^ n' + 1 ≡ 2 [MOD Nat.gcd (x ^ m' - 1) (x ^ n' + 1)] := by
    simpa only [one_pow] using (hx_mod.pow n').add_right 1
  exact dvd_of_dvd_of_modEq (Nat.gcd_dvd_right _ _) hxn_mod

private lemma gcd_pow_sub_one_pow_add_one_dvd_of_coprime_even {x m' n' : ℕ} (hx : 0 < x)
    (hcop : Nat.Coprime m' n') (hme : Even m') :
    Nat.gcd (x ^ m' - 1) (x ^ n' + 1) ∣ x + 1 := by
  have hno : Odd n' := odd_of_coprime_of_even hcop hme
  have hgcd2 : Nat.gcd m' (2 * n') = 2 := by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hme
    have hcop_k : Nat.Coprime k n' := (Nat.coprime_mul_iff_left.mp (hk ▸ hcop)).2
    rw [hk, Nat.gcd_mul_left, hcop_k.gcd_eq_one, mul_one]
  have hd_sq : Nat.gcd (x ^ m' - 1) (x ^ n' + 1) ∣ x ^ 2 - 1 := by
    have h2 : Nat.gcd (x ^ m' - 1) (x ^ n' + 1) ∣ x ^ (2 * n') - 1 := by
      rw [mul_comm, pow_mul]
      exact (Nat.gcd_dvd_right _ _).trans (add_one_dvd_sq_sub_one (x ^ n'))
    have hg := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h2
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, hgcd2] at hg
  have hsq : x ^ 2 ≡ 1 [MOD Nat.gcd (x ^ m' - 1) (x ^ n' + 1)] :=
    modEq_one_of_dvd_sub_one (Nat.one_le_pow 2 x hx) hd_sq
  exact dvd_of_dvd_of_modEq (Nat.gcd_dvd_right _ _)
    ((pow_modEq_self_of_sq_modEq_one hsq hno).add_right 1)

private lemma pow_eq_pow_gcd_mul_div_left (a m n : ℕ) :
    a ^ m = (a ^ Nat.gcd m n) ^ (m / Nat.gcd m n) := by
  rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]

private lemma pow_eq_pow_gcd_mul_div_right (a m n : ℕ) :
    a ^ n = (a ^ Nat.gcd m n) ^ (n / Nat.gcd m n) := by
  rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]

/-! ### Divisibility by `a ^ h + 1` -/

/-- If `k` is odd, then `a ^ h + 1` divides `a ^ (h * k) + 1`. -/
theorem pow_add_one_dvd_pow_add_one_of_odd_mul (a h : ℕ) {k : ℕ} (hk : Odd k) :
    a ^ h + 1 ∣ a ^ (h * k) + 1 := by
  rw [pow_mul]
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (x := a ^ h) (y := 1)

/-- If `k` is even, then `a ^ h + 1` divides `a ^ (h * k) - 1`. -/
theorem pow_add_one_dvd_pow_sub_one_of_even_mul (a h : ℕ) {k : ℕ} (hk : Even k) :
    a ^ h + 1 ∣ a ^ (h * k) - 1 := by
  rw [pow_mul]
  exact (add_one_dvd_sq_sub_one (a ^ h)).trans
    (Nat.pow_sub_one_dvd_pow_sub_one (a ^ h) (even_iff_two_dvd.mp hk))

/-! ### Exact GCD of `a ^ m + 1` and `a ^ n + 1` -/

/-- If `m / gcd m n` and `n / gcd m n` are both odd, then
`gcd (a ^ m + 1) (a ^ n + 1) = a ^ gcd m n + 1`. -/
theorem gcd_pow_add_one_pow_add_one_of_odd_of_odd (a : ℕ) {m n : ℕ}
    (hmo : Odd (m / Nat.gcd m n)) (hno : Odd (n / Nat.gcd m n)) :
    Nat.gcd (a ^ m + 1) (a ^ n + 1) = a ^ Nat.gcd m n + 1 := by
  have hm : 0 < m := pos_of_odd_div_gcd hmo
  have hn : 0 < n := pos_of_odd_div_gcd (by rwa [Nat.gcd_comm])
  have hh : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  rcases eq_zero_or_pos a with rfl | ha
  · simp [zero_pow hm.ne', zero_pow hn.ne', zero_pow hh.ne']
  rw [pow_eq_pow_gcd_mul_div_left a m n, pow_eq_pow_gcd_mul_div_right a m n]
  refine Nat.dvd_antisymm
    (gcd_pow_add_one_dvd_of_coprime_odd (Nat.pow_pos ha) (Nat.coprime_div_gcd_div_gcd hh) hmo)
    (Nat.dvd_gcd ?_ ?_)
  · simpa only [pow_mul] using pow_add_one_dvd_pow_add_one_of_odd_mul a (Nat.gcd m n) hmo
  · simpa only [pow_mul] using pow_add_one_dvd_pow_add_one_of_odd_mul a (Nat.gcd m n) hno

/-- If `m / gcd m n` is odd and `n / gcd m n` is even, then
`gcd (a ^ m + 1) (a ^ n + 1)` equals `1` if `a` is even and `2` if `a` is odd. -/
theorem gcd_pow_add_one_pow_add_one_of_odd_of_even (a : ℕ) {m n : ℕ}
    (hmo : Odd (m / Nat.gcd m n)) (hne : Even (n / Nat.gcd m n)) :
    Nat.gcd (a ^ m + 1) (a ^ n + 1) = if Even a then 1 else 2 := by
  have hm : 0 < m := pos_of_odd_div_gcd hmo
  have hh : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  rw [← gcd_pow_add_one_two a hh]
  rcases eq_zero_or_pos a with rfl | ha
  · rcases eq_zero_or_pos n with rfl | hn
    · simp [zero_pow hm.ne']
    · simp [zero_pow hm.ne', zero_pow hn.ne', zero_pow hh.ne']
  rw [pow_eq_pow_gcd_mul_div_left a m n, pow_eq_pow_gcd_mul_div_right a m n]
  exact gcd_pow_add_one_eq_gcd_two_of_coprime_odd_even (Nat.pow_pos ha)
    (Nat.coprime_div_gcd_div_gcd hh) hmo hne

/-- If `m / gcd m n` is even and `n / gcd m n` is odd, then
`gcd (a ^ m + 1) (a ^ n + 1)` equals `1` if `a` is even and `2` if `a` is odd. -/
theorem gcd_pow_add_one_pow_add_one_of_even_of_odd (a : ℕ) {m n : ℕ}
    (hme : Even (m / Nat.gcd m n)) (hno : Odd (n / Nat.gcd m n)) :
    Nat.gcd (a ^ m + 1) (a ^ n + 1) = if Even a then 1 else 2 := by
  rw [Nat.gcd_comm]
  exact gcd_pow_add_one_pow_add_one_of_odd_of_even a (by rwa [Nat.gcd_comm])
    (by rwa [Nat.gcd_comm])

/-- Unified formula for `gcd (a ^ m + 1) (a ^ n + 1)` when `m / gcd m n` is odd. -/
theorem gcd_pow_add_one_pow_add_one_eq (a : ℕ) {m n : ℕ} (hmo : Odd (m / Nat.gcd m n)) :
    Nat.gcd (a ^ m + 1) (a ^ n + 1) =
      Nat.gcd (a ^ Nat.gcd m n + 1) (if Even (n / Nat.gcd m n) then 2 else 0) := by
  have hh : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n (pos_of_odd_div_gcd hmo)
  by_cases hne : Even (n / Nat.gcd m n)
  · simp only [hne, ↓reduceIte, gcd_pow_add_one_pow_add_one_of_odd_of_even a hmo hne,
      gcd_pow_add_one_two a hh]
  · simp only [hne, ↓reduceIte, Nat.gcd_zero_right]
    exact gcd_pow_add_one_pow_add_one_of_odd_of_odd a hmo (Nat.not_even_iff_odd.mp hne)

/-- Symmetric closed form for `gcd (a ^ m + 1) (a ^ n + 1)` whenever `0 < gcd m n` (that is, `m`
and `n` are not both zero). -/
theorem gcd_pow_add_one_pow_add_one (a : ℕ) {m n : ℕ} (hg : 0 < Nat.gcd m n) :
    Nat.gcd (a ^ m + 1) (a ^ n + 1) =
      if Odd (m / Nat.gcd m n) ∧ Odd (n / Nat.gcd m n) then a ^ Nat.gcd m n + 1
      else if Even a then 1 else 2 := by
  by_cases h : Odd (m / Nat.gcd m n) ∧ Odd (n / Nat.gcd m n)
  · simp only [h, and_self, ↓reduceIte]
    exact gcd_pow_add_one_pow_add_one_of_odd_of_odd a h.1 h.2
  · simp only [h, ↓reduceIte]
    rcases Nat.even_or_odd (m / Nat.gcd m n) with hme | hmo
    · exact gcd_pow_add_one_pow_add_one_of_even_of_odd a hme
        (odd_of_coprime_of_even (Nat.coprime_div_gcd_div_gcd hg) hme)
    · exact gcd_pow_add_one_pow_add_one_of_odd_of_even a hmo
        (Nat.not_odd_iff_even.mp fun hno ↦ h ⟨hmo, hno⟩)

/-! ### Exact GCD of `a ^ m - 1` and `a ^ n + 1` -/

/-- If `0 < a` and `m / gcd m n` is odd, then `gcd (a ^ m - 1) (a ^ n + 1)` equals `1` if `a` is
even and `2` if `a` is odd. -/
theorem gcd_pow_sub_one_pow_add_one_of_odd_div {a m n : ℕ} (ha : 0 < a)
    (hmo : Odd (m / Nat.gcd m n)) :
    Nat.gcd (a ^ m - 1) (a ^ n + 1) = if Even a then 1 else 2 := by
  have hm : 0 < m := pos_of_odd_div_gcd hmo
  have hh : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have hd_two : Nat.gcd (a ^ m - 1) (a ^ n + 1) ∣ 2 := by
    rw [pow_eq_pow_gcd_mul_div_left a m n, pow_eq_pow_gcd_mul_div_right a m n]
    exact gcd_pow_sub_one_pow_add_one_dvd_two_of_coprime_odd (Nat.pow_pos ha)
      (Nat.coprime_div_gcd_div_gcd hh) hmo
  rw [← gcd_pow_sub_one_two ha hm]
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd_two)
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
  rcases Nat.even_or_odd a with hae | hao
  · have hg1 : Nat.gcd (a ^ m - 1) 2 = 1 := by
      simp only [gcd_pow_sub_one_two ha hm, hae, ↓reduceIte]
    rw [hg1]
    exact one_dvd _
  · have h2n : 2 ∣ a ^ n + 1 := even_iff_two_dvd.mp (hao.pow.add_odd odd_one)
    exact (Nat.gcd_dvd_right _ _).trans h2n

/-- If `0 < a` and `m` is odd, then `gcd (a ^ m - 1) (a ^ n + 1)` equals `1` if `a` is even and
`2` if `a` is odd. -/
theorem gcd_pow_sub_one_pow_add_one_of_odd {a m : ℕ} (ha : 0 < a) (hm : Odd m) (n : ℕ) :
    Nat.gcd (a ^ m - 1) (a ^ n + 1) = if Even a then 1 else 2 := by
  have hmul : Odd (Nat.gcd m n * (m / Nat.gcd m n)) := by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
  exact gcd_pow_sub_one_pow_add_one_of_odd_div ha (Nat.odd_mul.mp hmul).2

/-- If `m / gcd m n` is even, then `gcd (a ^ m - 1) (a ^ n + 1) = a ^ gcd m n + 1`. -/
theorem gcd_pow_sub_one_pow_add_one_of_even_div (a : ℕ) {m n : ℕ}
    (hme : Even (m / Nat.gcd m n)) :
    Nat.gcd (a ^ m - 1) (a ^ n + 1) = a ^ Nat.gcd m n + 1 := by
  rcases eq_zero_or_pos m with rfl | hm
  · simp
  have hh : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  rcases eq_zero_or_pos a with rfl | ha
  · rcases eq_zero_or_pos n with rfl | hn
    · have hdiv : m / Nat.gcd m 0 = 1 := by
        simpa only [Nat.gcd_zero_right] using Nat.div_self hm
      rw [hdiv] at hme
      exact absurd hme (by decide)
    · simp [zero_pow hm.ne', zero_pow hn.ne', zero_pow hh.ne']
  have hno : Odd (n / Nat.gcd m n) :=
    odd_of_coprime_of_even (Nat.coprime_div_gcd_div_gcd hh) hme
  rw [pow_eq_pow_gcd_mul_div_left a m n, pow_eq_pow_gcd_mul_div_right a m n]
  refine Nat.dvd_antisymm
    (gcd_pow_sub_one_pow_add_one_dvd_of_coprime_even (Nat.pow_pos ha)
      (Nat.coprime_div_gcd_div_gcd hh) hme)
    (Nat.dvd_gcd ?_ ?_)
  · simpa only [pow_mul] using pow_add_one_dvd_pow_sub_one_of_even_mul a (Nat.gcd m n) hme
  · simpa only [pow_mul] using pow_add_one_dvd_pow_add_one_of_odd_mul a (Nat.gcd m n) hno

/-- Unified closed form for `gcd (a ^ m - 1) (a ^ n + 1)` for all `0 < a` and `m, n : ℕ`. -/
theorem gcd_pow_sub_one_pow_add_one {a : ℕ} (ha : 0 < a) (m n : ℕ) :
    Nat.gcd (a ^ m - 1) (a ^ n + 1) =
      if Even (m / Nat.gcd m n) then a ^ Nat.gcd m n + 1
      else if Even a then 1 else 2 := by
  by_cases hme : Even (m / Nat.gcd m n)
  · simp only [hme, ↓reduceIte]
    exact gcd_pow_sub_one_pow_add_one_of_even_div a hme
  · simp only [hme, ↓reduceIte]
    exact gcd_pow_sub_one_pow_add_one_of_odd_div ha (Nat.not_even_iff_odd.mp hme)

/-! ### Even-base coprimality corollaries -/

/-- If `a` is positive and even and `m / gcd m n` is odd, then `a ^ m - 1` and `a ^ n + 1` are
coprime. -/
theorem coprime_pow_sub_one_pow_add_one_of_even {a m n : ℕ} (ha : 0 < a) (hae : Even a)
    (hmo : Odd (m / Nat.gcd m n)) : Nat.Coprime (a ^ m - 1) (a ^ n + 1) := by
  simp only [Nat.Coprime, gcd_pow_sub_one_pow_add_one_of_odd_div ha hmo, hae, ↓reduceIte]

/-- If `a` is positive and even and `m` is odd, then `a ^ m - 1` and `a ^ n + 1` are coprime for
every `n : ℕ`. -/
theorem coprime_pow_sub_one_pow_add_one_of_even_of_odd {a m : ℕ} (ha : 0 < a) (hae : Even a)
    (hm : Odd m) (n : ℕ) : Nat.Coprime (a ^ m - 1) (a ^ n + 1) := by
  simp only [Nat.Coprime, gcd_pow_sub_one_pow_add_one_of_odd ha hm n, hae, ↓reduceIte]

/-- If `a` is even, `0 < gcd m n`, and at least one of `m / gcd m n` or `n / gcd m n` is even,
then `a ^ m + 1` and `a ^ n + 1` are coprime. -/
theorem coprime_pow_add_one_pow_add_one_of_even {a m n : ℕ} (hae : Even a) (hg : 0 < Nat.gcd m n)
    (h : Even (m / Nat.gcd m n) ∨ Even (n / Nat.gcd m n)) :
    Nat.Coprime (a ^ m + 1) (a ^ n + 1) := by
  have hnot : ¬ (Odd (m / Nat.gcd m n) ∧ Odd (n / Nat.gcd m n)) := by
    rintro ⟨hmo, hno⟩
    rcases h with hme | hne
    · exact Nat.not_odd_iff_even.mpr hme hmo
    · exact Nat.not_odd_iff_even.mpr hne hno
  simp only [Nat.Coprime, gcd_pow_add_one_pow_add_one a hg, hnot, hae, ↓reduceIte]

/-! ### Concrete witnesses and boundary-sharpness non-examples -/

/-- Concrete witness for `gcd_pow_add_one_pow_add_one_of_even_of_odd` with even base:
`gcd (2 ^ 6 + 1) (2 ^ 3 + 1) = 1`. -/
theorem gcd_pow_add_one_two_six_three_witness : Nat.gcd (2 ^ 6 + 1) (2 ^ 3 + 1) = 1 := by
  decide

/-- Concrete witness for `gcd_pow_add_one_pow_add_one_of_odd_of_odd`:
`gcd (2 ^ 9 + 1) (2 ^ 3 + 1) = 9`. -/
theorem gcd_pow_add_one_two_nine_three_witness : Nat.gcd (2 ^ 9 + 1) (2 ^ 3 + 1) = 9 := by
  decide

/-- Concrete witness for `gcd_pow_add_one_pow_add_one_of_even_of_odd` with odd base:
`gcd (3 ^ 6 + 1) (3 ^ 3 + 1) = 2`. -/
theorem gcd_pow_add_one_three_six_three_witness : Nat.gcd (3 ^ 6 + 1) (3 ^ 3 + 1) = 2 := by
  decide

/-- Concrete witness for `gcd_pow_sub_one_pow_add_one_of_even_div`:
`gcd (2 ^ 6 - 1) (2 ^ 3 + 1) = 9`. -/
theorem gcd_pow_sub_one_pow_add_one_two_six_three_witness :
    Nat.gcd (2 ^ 6 - 1) (2 ^ 3 + 1) = 9 := by
  decide

/-- Concrete witness for `gcd_pow_sub_one_pow_add_one_of_odd`:
`gcd (3 ^ 3 - 1) (3 ^ 4 + 1) = 2`. -/
theorem gcd_pow_sub_one_pow_add_one_three_three_four_witness :
    Nat.gcd (3 ^ 3 - 1) (3 ^ 4 + 1) = 2 := by
  decide

/-- Sharpness witness for `0 < Nat.gcd m n` in `gcd_pow_add_one_pow_add_one`: at `a = 2`,
`m = n = 0`, `gcd (2 ^ 0 + 1) (2 ^ 0 + 1) = 2 ≠ 1`. -/
theorem gcd_pow_add_one_zero_exp_sharpness_witness :
    Nat.gcd (2 ^ 0 + 1) (2 ^ 0 + 1) ≠
      (if Odd (0 / Nat.gcd 0 0) ∧ Odd (0 / Nat.gcd 0 0) then 2 ^ Nat.gcd 0 0 + 1
      else if Even (2 : ℕ) then 1 else 2) := by
  decide

/-- Sharpness witness for `0 < a` in `gcd_pow_sub_one_pow_add_one_of_odd` and
`gcd_pow_sub_one_pow_add_one`: at `a = 0`, `m = 1`, `n = 0`, clamping subtraction on `ℕ` gives
`gcd (0 ^ 1 - 1) (0 ^ 0 + 1) = 2 ≠ 1`. -/
theorem gcd_pow_sub_one_pow_add_one_zero_base_sharpness_witness :
    Nat.gcd (0 ^ 1 - 1) (0 ^ 0 + 1) ≠ if Even (0 : ℕ) then 1 else 2 := by
  decide

end Nat
