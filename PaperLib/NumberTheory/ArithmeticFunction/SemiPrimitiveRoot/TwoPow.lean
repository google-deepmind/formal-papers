module

public import PaperLib.NumberTheory.ArithmeticFunction.SemiPrimitiveRoot.Basic
public import TauCeti.RingTheory.ZMod.UnitsTwoPow

import TauCeti.Data.ZMod.Pow

/-!
# Semi-Primitive Roots and Signed Discrete Logarithms Modulo `2 ^ k`

For `3 ≤ k`, the unit group `(ZMod (2 ^ k))ˣ` has order `φ(2 ^ k) = 2 ^ (k - 1)` and exponent
`2 ^ (k - 2)`, so semi-primitive roots are precisely the units of maximal order `2 ^ (k - 2)`.
This module develops the complete `2`-adic theory of semi-primitive roots and signed discrete
logarithms modulo `2 ^ k`:

1. **Canonical bases `3` and `5`**: defines `PaperLib.ZMod.unitThree`, proves `orderOf_unitThree`
   (`= 2 ^ (n - 2)` for `3 ≤ n`) and `neg_one_notMem_zpowers_unitThree`, and establishes that both
   `unitThree` and `unitFive` (and the integers `3` and `5`) are semi-primitive roots modulo
   `2 ^ k` distinct from `-1` for `3 ≤ k`.
2. **Complete classification and `k = 3` vs `k ≥ 4` dichotomy**: proves that for `3 ≤ k`, a unit
   `h : (ZMod (2 ^ k))ˣ` is a semi-primitive root distinct from `-1` iff `h = ± unitThree ^ i` for
   some odd `i < 2 ^ (k - 2)`, iff `(h : ZMod (2 ^ k)).val % 8 ∈ {3, 5}`; proves equivalence of
   `-1 ∉ Subgroup.zpowers h` and `h ≠ -1` for every semi-primitive root (`3 ≤ k`); and shows that
   `h ≠ -1` holds automatically when `3 < k`.
3. **Half-period power and tower reduction stability**: proves the base-independent half-period
   identity `h ^ (2 ^ (k - 3)) = 2 ^ (k - 1) + 1` in `ZMod (2 ^ k)` for `3 < k`, and proves that
   semi-primitive roots avoiding `-1` are preserved under modular reduction `2 ^ i ∣ 2 ^ k` for
   `3 ≤ i ≤ k`.
4. **Signed discrete logarithm isomorphism**: constructs `unitsTwoPowSemiPrimitiveEquiv`
   (`(ZMod (2 ^ k))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (k - 2)))`) for any semi-primitive root
   `h ≠ -1` (`3 ≤ k`), and deduces unique `(s, e)`-factorization `existsUnique_sign_exp_two_pow`.

## Main declarations

- `PaperLib.ZMod.unitThree`, `PaperLib.ZMod.unitThree_def`, `PaperLib.ZMod.coe_unitThree`,
  `PaperLib.ZMod.unitsMap_unitThree`, `PaperLib.ZMod.orderOf_unitThree`,
  `PaperLib.ZMod.neg_one_notMem_zpowers_unitThree`.
- `PaperLib.ZMod.isSemiPrimitiveRoot_unitFive`, `PaperLib.ZMod.isSemiPrimitiveRootMod_five`,
  `PaperLib.ZMod.isSemiPrimitiveRoot_unitThree`, `PaperLib.ZMod.isSemiPrimitiveRootMod_three`,
  `PaperLib.ZMod.unitFive_ne_neg_one`, `PaperLib.ZMod.unitThree_ne_neg_one`.
- `PaperLib.ZMod.isSemiPrimitiveRoot_and_ne_neg_one_iff_exists_odd_pow_unitThree`,
  `PaperLib.ZMod.isSemiPrimitiveRoot_and_ne_neg_one_iff_val_mod_eight`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.neg_one_notMem_zpowers_iff_ne_neg_one`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.ne_neg_one_iff_val_mod_eight`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.ne_neg_one_of_three_lt`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.neg_one_notMem_zpowers_of_three_lt`,
  `PaperLib.ZMod.isSemiPrimitiveRoot_two_pow_iff_val_mod_eight`.
- `PaperLib.ZMod.IsSemiPrimitiveRoot.pow_two_pow_sub_three`,
  `PaperLib.ZMod.IsSemiPrimitiveRootMod.pow_two_pow_sub_three`,
  `PaperLib.ZMod.IsSemiPrimitiveRoot.unitsMap_two_pow`,
  `PaperLib.ZMod.IsSemiPrimitiveRootMod.of_le`, `PaperLib.ZMod.IsSemiPrimitiveRootMod.of_lt`.
- `PaperLib.ZMod.unitsTwoPowSemiPrimitiveEquiv`, `PaperLib.ZMod.existsUnique_sign_exp_two_pow`.

## References

- C. F. Gauss, *Disquisitiones Arithmeticae*, Arts. 90–91.
- M. B. Nathanson, *Elementary Methods in Number Theory*, Section 3.2.
- A. Fit-Florea and D. W. Matula, *Modular Multiplicative Inverse and Discrete Logarithm Modulo
  `2 ^ k`*, IEEE ARITH (2004).
* Bianca Sosnovski, *Semi-primitive roots and the discrete logarithm module $2^k$*,
  arXiv:2211.09163 (2022) (source licensed under CC BY 4.0).
-/

public section

open ZMod
open Multiplicative

namespace PaperLib.ZMod

/-! ### 1. The Canonical Semi-Primitive Roots `3` and `5` Modulo `2 ^ k` -/

/-- The unit `3` of `ZMod (2 ^ n)`. -/
def unitThree {n : ℕ} : (ZMod (2 ^ n))ˣ :=
  unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right n)

theorem unitThree_def {n : ℕ} :
    (unitThree : (ZMod (2 ^ n))ˣ) =
      unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right n) := by
  rfl

@[simp, grind =]
theorem coe_unitThree {n : ℕ} : ((unitThree : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 3 := by
  rfl

/-- Reduction along `2 ^ m ∣ 2 ^ n` maps `unitThree` to `unitThree`. -/
theorem unitsMap_unitThree {m n : ℕ} (h : 2 ^ m ∣ 2 ^ n) :
    unitsMap h (unitThree (n := n)) = unitThree (n := m) := by
  ext
  rw [unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, coe_unitThree, coe_unitThree, map_ofNat]

/-- For `3 ≤ n`, the unit `3` in `(ZMod (2 ^ n))ˣ` has multiplicative order `2 ^ (n - 2)`. -/
theorem orderOf_unitThree {n : ℕ} (hn : 3 ≤ n) :
    orderOf (unitThree (n := n)) = 2 ^ (n - 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 3 := ⟨n - 3, by omega⟩
  have hord_sq : orderOf ((unitThree (n := e + 3)) ^ 2) = 2 ^ e := by
    have h := orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by decide) 1 (by decide) e
    norm_num at h
    rwa [← orderOf_units, Units.val_pow_eq_pow_val, coe_unitThree,
      show (3 : ZMod (2 ^ (e + 3))) ^ 2 = 9 by norm_num]
  have hdvd_pow : orderOf (unitThree (n := e + 3)) ∣ 2 ^ (e + 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [show 2 ^ (e + 1) = 2 * 2 ^ e by rw [pow_succ'], pow_mul, ← hord_sq, pow_orderOf_eq_one])
  have hndvd : ¬ orderOf (unitThree (n := e + 3)) ∣ 2 ^ e := fun h ↦ by
    have h1 : (unitThree (n := e + 3)) ^ (2 ^ e) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    cases e with
    | zero =>
      simp only [pow_zero, pow_one] at h1
      exact (by decide : (unitThree (n := 3)) ≠ 1) h1
    | succ e' =>
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr
        (show ((unitThree (n := e' + 1 + 3)) ^ 2) ^ (2 ^ e') = 1 by
          rwa [← pow_mul, ← pow_succ'])
      rw [hord_sq] at hdvd
      have hle := Nat.le_of_dvd (Nat.two_pow_pos e') hdvd
      have hlt : 2 ^ e' < 2 ^ (e' + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
  have hk_eq : k = e + 1 := by
    by_contra hne
    exact hndvd (hk ▸ pow_dvd_pow 2 (by omega))
  rw [hk, hk_eq]
  congr 1

/-- For `3 ≤ n`, `-1` does not belong to the cyclic subgroup generated by `unitThree`. -/
theorem neg_one_notMem_zpowers_unitThree {n : ℕ} (hn : 3 ≤ n) :
    (-1 : (ZMod (2 ^ n))ˣ) ∉ Subgroup.zpowers (unitThree (n := n)) := by
  intro hmem
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  have h8 : 2 ^ 3 ∣ 2 ^ n := pow_dvd_pow 2 hn
  have hmap := congrArg (unitsMap h8) hk
  rw [map_zpow, unitsMap_unitThree h8, unitsMap_def, Units.map_neg_one] at hmap
  have h3sq : (unitThree (n := 3)) ^ 2 = 1 := by decide
  have hk_pow :
      (unitThree (n := 3)) ^ k = 1 ∨ (unitThree (n := 3)) ^ k = unitThree (n := 3) := by
    rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul, zpow_ofNat, h3sq,
      one_zpow, one_mul]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  rw [hmap] at hk_pow
  rcases hk_pow with h1 | h3
  · exact (by decide : (-1 : (ZMod (2 ^ 3))ˣ) ≠ 1) h1
  · exact (by decide : (-1 : (ZMod (2 ^ 3))ˣ) ≠ unitThree (n := 3)) h3

private lemma totient_two_pow_eq {k : ℕ} (hk : 3 ≤ k) :
    (2 ^ k).totient = 2 * 2 ^ (k - 2) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 3 := ⟨k - 3, by omega⟩
  simp [pow_succ']

private lemma totient_two_pow_div_two {k : ℕ} (hk : 3 ≤ k) :
    (2 ^ k).totient / 2 = 2 ^ (k - 2) := by
  rw [totient_two_pow_eq hk]
  omega

/-- For `3 ≤ k`, `unitFive` is a semi-primitive root in `(ZMod (2 ^ k))ˣ`. -/
theorem isSemiPrimitiveRoot_unitFive {k : ℕ} (hk : 3 ≤ k) :
    IsSemiPrimitiveRoot (unitFive (n := k)) := by
  rw [isSemiPrimitiveRoot_def, orderOf_unitFive, totient_two_pow_eq hk]

/-- For `3 ≤ k`, `5` is a semi-primitive root modulo `2 ^ k`. -/
theorem isSemiPrimitiveRootMod_five {k : ℕ} (hk : 3 ≤ k) :
    IsSemiPrimitiveRootMod 5 (2 ^ k) :=
  (isSemiPrimitiveRootMod_iff_of_coe_eq (u := unitFive (n := k)) (by simp)).mpr
    (isSemiPrimitiveRoot_unitFive hk)

/-- For `3 ≤ k`, `unitThree` is a semi-primitive root in `(ZMod (2 ^ k))ˣ`. -/
theorem isSemiPrimitiveRoot_unitThree {k : ℕ} (hk : 3 ≤ k) :
    IsSemiPrimitiveRoot (unitThree (n := k)) := by
  rw [isSemiPrimitiveRoot_def, orderOf_unitThree hk, totient_two_pow_eq hk]

/-- For `3 ≤ k`, `3` is a semi-primitive root modulo `2 ^ k`. -/
theorem isSemiPrimitiveRootMod_three {k : ℕ} (hk : 3 ≤ k) :
    IsSemiPrimitiveRootMod 3 (2 ^ k) :=
  (isSemiPrimitiveRootMod_iff_of_coe_eq (u := unitThree (n := k)) (by simp)).mpr
    (isSemiPrimitiveRoot_unitThree hk)

/-- For `3 ≤ k`, `unitFive` is distinct from `-1` in `(ZMod (2 ^ k))ˣ`. -/
theorem unitFive_ne_neg_one {k : ℕ} (hk : 3 ≤ k) : (unitFive (n := k)) ≠ -1 := by
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 3 := ⟨k - 3, by omega⟩
  intro heq
  apply TauCeti.ZMod.neg_one_notMem_zpowers_unitFive (e + 1)
  simp [heq]

/-- For `3 ≤ k`, `unitThree` is distinct from `-1` in `(ZMod (2 ^ k))ˣ`. -/
theorem unitThree_ne_neg_one {k : ℕ} (hk : 3 ≤ k) : (unitThree (n := k)) ≠ -1 := by
  intro heq
  apply neg_one_notMem_zpowers_unitThree hk
  simp [heq]

/-! ### 2. Odd-Power of `3` and Modulo-`8` Characterizations -/

private lemma orderOf_neg_one_two_pow {k : ℕ} (hk : 2 ≤ k) :
    orderOf (-1 : (ZMod (2 ^ k))ˣ) = 2 := by
  have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have : Nontrivial (ZMod (2 ^ k)) := nontrivial_iff.mpr (by omega)
  rw [Units.orderOf_neg_one, ringChar_zmod_n, ite_eq_right (by omega)]

/-- For `3 ≤ k`, a unit `h : (ZMod (2 ^ k))ˣ` is a semi-primitive root distinct from `-1` if and
only if `h = unitThree ^ i` or `h = -(unitThree ^ i)` for some odd `i < 2 ^ (k - 2)`. -/
theorem isSemiPrimitiveRoot_and_ne_neg_one_iff_exists_odd_pow_unitThree {k : ℕ} (hk : 3 ≤ k)
    (h : (ZMod (2 ^ k))ˣ) :
    (IsSemiPrimitiveRoot h ∧ h ≠ -1) ↔
      ∃ i < 2 ^ (k - 2), Odd i ∧ (h = unitThree ^ i ∨ h = -(unitThree ^ i)) := by
  have h8_le : 3 ≤ 2 ^ k := le_trans (by decide : 3 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  have htot_div : (2 ^ k).totient / 2 = 2 ^ (k - 2) := totient_two_pow_div_two hk
  have h3_pow : (unitThree (n := k)) ^ (2 ^ (k - 2)) = 1 := by
    rw [← orderOf_unitThree hk, pow_orderOf_eq_one]
  constructor
  · rintro ⟨hh, hne⟩
    obtain ⟨i, hi_lt, hi_eq⟩ :=
      (isSemiPrimitiveRoot_unitThree hk).exists_pow_eq_or_neg_eq
        (neg_one_notMem_zpowers_unitThree hk) h
    rw [htot_div] at hi_lt
    refine ⟨i, hi_lt, ?_, hi_eq⟩
    rw [← Nat.not_even_iff_odd]
    rintro ⟨r, rfl⟩
    have hord_h : orderOf h = 2 ^ (k - 2) := by
      rw [hh.orderOf_eq, htot_div]
    by_cases hk3 : k = 3
    · subst hk3
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.add_zero, pow_zero] at hi_eq
      rcases hi_eq with rfl | rfl
      · simp at hord_h
      · exact hne rfl
    · have hk4 : 4 ≤ k := by omega
      have hpow_half : h ^ (2 ^ (k - 3)) = 1 := by
        have hev_exp : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by
          rw [mul_comm, ← pow_succ, show k - 4 + 1 = k - 3 by omega]
        have h3_even : (unitThree (n := k) ^ (r + r)) ^ (2 ^ (k - 3)) = 1 := by
          rw [← two_mul, ← pow_mul, mul_right_comm,
            show 2 * 2 ^ (k - 3) = 2 ^ (k - 2) by
              rw [mul_comm, ← pow_succ, show k - 3 + 1 = k - 2 by omega],
            pow_mul, h3_pow, one_pow]
        rcases hi_eq with rfl | rfl
        · exact h3_even
        · rw [neg_eq_neg_one_mul, mul_pow, h3_even, mul_one, hev_exp, pow_mul, neg_one_sq,
            one_pow]
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow_half
      rw [hord_h] at hdvd
      have hle := Nat.le_of_dvd (Nat.two_pow_pos (k - 3)) hdvd
      have hlt : 2 ^ (k - 3) < 2 ^ (k - 2) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega
  · rintro ⟨i, hi_lt, hi_odd, hi_eq⟩
    by_cases hk3 : k = 3
    · subst hk3
      obtain ⟨j, hj⟩ := hi_odd
      have hi1 : i = 1 := by omega
      subst hi1
      simp only [pow_one] at hi_eq
      rcases hi_eq with rfl | rfl
      · exact ⟨isSemiPrimitiveRoot_unitThree (by decide), by decide⟩
      · refine ⟨?_, by decide⟩
        rw [isSemiPrimitiveRoot_iff_orderOf_eq (by decide),
          show orderOf (-unitThree (n := 3)) = 2 from orderOf_eq_prime (by decide) (by decide)]
        decide
    · have hk4 : 4 ≤ k := by omega
      have hev_full : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
        rw [mul_comm, ← pow_succ, show k - 3 + 1 = k - 2 by omega]
      have hev_half : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by
        rw [mul_comm, ← pow_succ, show k - 4 + 1 = k - 3 by omega]
      have hpow_one : h ^ (2 ^ (k - 2)) = 1 := by
        have h3i : (unitThree (n := k) ^ i) ^ (2 ^ (k - 2)) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, h3_pow, one_pow]
        rcases hi_eq with rfl | rfl
        · exact h3i
        · rw [neg_eq_neg_one_mul, mul_pow, h3i, mul_one, hev_full, pow_mul, neg_one_sq, one_pow]
      have hdvd : orderOf h ∣ 2 ^ (k - 2) := orderOf_dvd_iff_pow_eq_one.mpr hpow_one
      have hndvd : ¬ orderOf h ∣ 2 ^ (k - 3) := fun hh_dvd ↦ by
        have hh_half : h ^ (2 ^ (k - 3)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hh_dvd
        have h3i_half : (unitThree (n := k)) ^ (i * 2 ^ (k - 3)) = 1 := by
          rw [pow_mul]
          rcases hi_eq with rfl | rfl
          · exact hh_half
          · rw [neg_eq_neg_one_mul, mul_pow, hev_half, pow_mul, neg_one_sq, one_pow,
              one_mul, ← hev_half] at hh_half
            exact hh_half
        have h3_dvd := orderOf_dvd_iff_pow_eq_one.mpr h3i_half
        rw [orderOf_unitThree hk, hev_full] at h3_dvd
        have h2i : 2 ∣ i :=
          (Nat.mul_dvd_mul_iff_right (Nat.two_pow_pos (k - 3))).mp
            (show 2 * 2 ^ (k - 3) ∣ i * 2 ^ (k - 3) by simpa [mul_comm] using h3_dvd)
        exact (Nat.not_even_iff_odd.mpr hi_odd) (even_iff_two_dvd.mpr h2i)
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hr : r = k - 2 := by
        by_contra hne_r
        exact hndvd (hr_eq ▸ pow_dvd_pow 2 (by omega))
      have hord_h : orderOf h = 2 ^ (k - 2) := by rw [hr_eq, hr]
      refine ⟨(isSemiPrimitiveRoot_iff_orderOf_eq h8_le).mpr (by rw [hord_h, htot_div]), ?_⟩
      intro hneg1
      rw [hneg1, orderOf_neg_one_two_pow (by omega)] at hord_h
      have h4_le : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

private lemma val_unitsMap_two_pow_mod_eight {k : ℕ} (hk : 3 ≤ k) (u : (ZMod (2 ^ k))ˣ) :
    (unitsMap (pow_dvd_pow 2 hk) u : ZMod (2 ^ 3)).val = (u : ZMod (2 ^ k)).val % 8 := by
  rw [unitsMap_val, cast_eq_val, val_natCast]
  rfl

/-- For `3 ≤ k`, a unit `h : (ZMod (2 ^ k))ˣ` is a semi-primitive root distinct from `-1` if and
only if its canonical representative modulo `8` equals `3` or `5`. -/
theorem isSemiPrimitiveRoot_and_ne_neg_one_iff_val_mod_eight {k : ℕ} (hk : 3 ≤ k)
    (h : (ZMod (2 ^ k))ˣ) :
    (IsSemiPrimitiveRoot h ∧ h ≠ -1) ↔
      (h : ZMod (2 ^ k)).val % 8 = 3 ∨ (h : ZMod (2 ^ k)).val % 8 = 5 := by
  rw [isSemiPrimitiveRoot_and_ne_neg_one_iff_exists_odd_pow_unitThree hk]
  have h8 : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk
  have h3sq : (unitThree (n := 3)) ^ 2 = 1 := by decide
  constructor
  · rintro ⟨i, -, ⟨j, rfl⟩, hi_eq⟩
    rw [← val_unitsMap_two_pow_mod_eight hk h]
    have hpow3 : (unitThree (n := 3)) ^ (2 * j + 1) = unitThree (n := 3) := by
      rw [pow_add, pow_mul, h3sq, one_pow, one_mul, pow_one]
    rcases hi_eq with rfl | rfl
    · left
      rw [map_pow, unitsMap_unitThree h8, hpow3]
      decide
    · right
      rw [show -(unitThree (n := k) ^ (2 * j + 1)) = (-1) * unitThree (n := k) ^ (2 * j + 1) by
          simp,
        map_mul, map_pow, unitsMap_unitThree h8, hpow3, unitsMap_def, Units.map_neg_one]
      decide
  · intro hmod8
    obtain ⟨i, hi_lt, hi_eq⟩ :=
      (isSemiPrimitiveRoot_unitThree hk).exists_pow_eq_or_neg_eq
        (neg_one_notMem_zpowers_unitThree hk) h
    rw [totient_two_pow_div_two hk] at hi_lt
    refine ⟨i, hi_lt, ?_, hi_eq⟩
    rw [← Nat.not_even_iff_odd]
    rintro ⟨j, rfl⟩
    rw [← val_unitsMap_two_pow_mod_eight hk h] at hmod8
    have hpow3 : (unitThree (n := 3)) ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul, h3sq, one_pow]
    rcases hi_eq with rfl | rfl
    · rw [map_pow, unitsMap_unitThree h8, hpow3] at hmod8
      revert hmod8; decide
    · rw [show -(unitThree (n := k) ^ (j + j)) = (-1) * unitThree (n := k) ^ (j + j) by simp,
        map_mul, map_pow, unitsMap_unitThree h8, hpow3, mul_one, unitsMap_def,
        Units.map_neg_one] at hmod8
      revert hmod8; decide

/-- For `3 ≤ k` and a semi-primitive root `h : (ZMod (2 ^ k))ˣ`, `h ≠ -1` holds if and only if
`(h : ZMod (2 ^ k)).val % 8` equals `3` or `5`. -/
theorem IsSemiPrimitiveRoot.ne_neg_one_iff_val_mod_eight {k : ℕ} {h : (ZMod (2 ^ k))ˣ}
    (hk : 3 ≤ k) (hh : IsSemiPrimitiveRoot h) :
    h ≠ -1 ↔ (h : ZMod (2 ^ k)).val % 8 = 3 ∨ (h : ZMod (2 ^ k)).val % 8 = 5 := by
  simpa [hh] using isSemiPrimitiveRoot_and_ne_neg_one_iff_val_mod_eight hk h

/-- For `3 ≤ k` and a semi-primitive root `h : (ZMod (2 ^ k))ˣ`, `-1 ∉ Subgroup.zpowers h` is
equivalent to `h ≠ -1`. -/
theorem IsSemiPrimitiveRoot.neg_one_notMem_zpowers_iff_ne_neg_one {k : ℕ} {h : (ZMod (2 ^ k))ˣ}
    (hk : 3 ≤ k) (hh : IsSemiPrimitiveRoot h) :
    -1 ∉ Subgroup.zpowers h ↔ h ≠ -1 := by
  refine ⟨fun hnot heq ↦ hnot (by simp [heq]), fun hne hmem ↦ ?_⟩
  have hmod8 := (hh.ne_neg_one_iff_val_mod_eight hk).mp hne
  rw [← val_unitsMap_two_pow_mod_eight hk h] at hmod8
  have h8 : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk
  set u8 : (ZMod (2 ^ 3))ˣ := unitsMap h8 h
  have hu8_sq : u8 ^ 2 = 1 := (by decide : ∀ v : (ZMod (2 ^ 3))ˣ, v ^ 2 = 1) u8
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨m, hm⟩ := hmem
  have hmap := congrArg (unitsMap h8) hm
  rw [map_zpow, show unitsMap h8 (-1) = -1 by rw [unitsMap_def, Units.map_neg_one]] at hmap
  have hm_pow : u8 ^ m = 1 ∨ u8 ^ m = u8 := by
    rw [show m = 2 * (m / 2) + m % 2 by omega, zpow_add, zpow_mul, zpow_ofNat, hu8_sq,
      one_zpow, one_mul]
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  rw [hmap] at hm_pow
  rcases hm_pow with h1 | hu8
  · exact (by decide : (-1 : (ZMod (2 ^ 3))ˣ) ≠ 1) h1
  · rw [← hu8] at hmod8
    revert hmod8; decide

/-- For `3 < k` (`k ≥ 4`), every semi-primitive root `h : (ZMod (2 ^ k))ˣ` automatically satisfies
`h ≠ -1`. -/
theorem IsSemiPrimitiveRoot.ne_neg_one_of_three_lt {k : ℕ} {h : (ZMod (2 ^ k))ˣ}
    (hk : 3 < k) (hh : IsSemiPrimitiveRoot h) : h ≠ -1 := by
  intro heq
  have hord : orderOf h = 2 ^ (k - 2) := by
    rw [hh.orderOf_eq, totient_two_pow_div_two (by omega)]
  rw [heq, orderOf_neg_one_two_pow (by omega)] at hord
  have h4_le : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- For `3 < k` (`k ≥ 4`), every semi-primitive root `h : (ZMod (2 ^ k))ˣ` automatically avoids
`-1` in `Subgroup.zpowers h`. -/
theorem IsSemiPrimitiveRoot.neg_one_notMem_zpowers_of_three_lt {k : ℕ} {h : (ZMod (2 ^ k))ˣ}
    (hk : 3 < k) (hh : IsSemiPrimitiveRoot h) : -1 ∉ Subgroup.zpowers h :=
  (hh.neg_one_notMem_zpowers_iff_ne_neg_one (by omega)).mpr (hh.ne_neg_one_of_three_lt hk)

/-- For `3 < k` (`k ≥ 4`), an arbitrary unit `h : (ZMod (2 ^ k))ˣ` is a semi-primitive root if and
only if `(h : ZMod (2 ^ k)).val % 8` equals `3` or `5`. -/
theorem isSemiPrimitiveRoot_two_pow_iff_val_mod_eight {k : ℕ} (hk : 3 < k)
    (h : (ZMod (2 ^ k))ˣ) :
    IsSemiPrimitiveRoot h ↔
      (h : ZMod (2 ^ k)).val % 8 = 3 ∨ (h : ZMod (2 ^ k)).val % 8 = 5 := by
  rw [← isSemiPrimitiveRoot_and_ne_neg_one_iff_val_mod_eight (by omega) h]
  exact ⟨fun hh ↦ ⟨hh, hh.ne_neg_one_of_three_lt hk⟩, fun hh ↦ hh.1⟩

/-! ### 3. Universal Half-Period Formula and Tower Reduction Stability -/

private lemma coe_unitThree_pow_two_pow_sub_three {k : ℕ} (hk : 3 < k) :
    ((unitThree ^ (2 ^ (k - 3)) : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) = 2 ^ (k - 1) + 1 := by
  set e := k - 4
  have hk_eq : k = e + 4 := by omega
  obtain ⟨y, hy⟩ := exists_one_add_mul_pow_prime_pow_eq (R := ZMod (2 ^ k))
    (u := (8 : ZMod (2 ^ k))) (v := (2 : ZMod (2 ^ k))) Nat.prime_two
    ⟨4, by norm_num⟩ ⟨2, by norm_num⟩ 1 e
  have hlhs : ((unitThree ^ (2 ^ (k - 3)) : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) =
      (1 + (8 : ZMod (2 ^ k)) * 1) ^ (2 ^ e) := by
    rw [Units.val_pow_eq_pow_val, coe_unitThree, show k - 3 = e + 1 by omega, pow_succ', pow_mul]
    congr 1
    norm_num
  have h2k0 : ((2 : ZMod (2 ^ k)) ^ (e + 4)) = 0 := by
    simpa using natCast_pow_eq_zero_of_le 2 (by omega : k ≤ e + 4)
  have hrhs : (1 : ZMod (2 ^ k)) + (2 : ℕ) ^ e * (8 : ZMod (2 ^ k)) * (1 + 2 * y) =
      2 ^ (k - 1) + 1 := by
    have hsplit : (1 : ZMod (2 ^ k)) + (2 : ℕ) ^ e * (8 : ZMod (2 ^ k)) * (1 + 2 * y) =
        2 ^ (e + 3) + 1 + 2 ^ (e + 4) * y := by
      push_cast
      ring
    rw [hsplit, show e + 3 = k - 1 by omega, h2k0, zero_mul, add_zero]
  exact hlhs.trans (hy.trans hrhs)

/-- **Universal half-period power formula**: for `3 < k`, every semi-primitive root
`h : (ZMod (2 ^ k))ˣ` satisfies `(h ^ (2 ^ (k - 3)) : ZMod (2 ^ k)) = 2 ^ (k - 1) + 1`. -/
theorem IsSemiPrimitiveRoot.pow_two_pow_sub_three {k : ℕ} {h : (ZMod (2 ^ k))ˣ}
    (hk : 3 < k) (hh : IsSemiPrimitiveRoot h) :
    ((h ^ (2 ^ (k - 3)) : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) = 2 ^ (k - 1) + 1 := by
  obtain ⟨i, -, ⟨j, rfl⟩, hi_eq⟩ :=
    (isSemiPrimitiveRoot_and_ne_neg_one_iff_exists_odd_pow_unitThree (by omega) h).mp
      ⟨hh, hh.ne_neg_one_of_three_lt hk⟩
  have hev_half : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by
    rw [mul_comm, ← pow_succ, show k - 4 + 1 = k - 3 by omega]
  have hh_pow : h ^ (2 ^ (k - 3)) = (unitThree (n := k) ^ (2 ^ (k - 3))) ^ (2 * j + 1) := by
    rcases hi_eq with rfl | rfl
    · rw [← pow_mul, mul_comm, pow_mul]
    · rw [neg_eq_neg_one_mul, mul_pow, hev_half, pow_mul, neg_one_sq, one_pow, one_mul,
        ← hev_half, ← pow_mul, mul_comm, pow_mul]
  rw [hh_pow, Units.val_pow_eq_pow_val, coe_unitThree_pow_two_pow_sub_three hk]
  have hsq : ((2 : ZMod (2 ^ k)) ^ (k - 1) + 1) ^ 2 = 1 := by
    have h2pow0 : ((2 : ZMod (2 ^ k)) ^ ((k - 1) * 2)) = 0 := by
      simpa using natCast_pow_eq_zero_of_le 2 (by omega : k ≤ (k - 1) * 2)
    have h2k0 : ((2 : ZMod (2 ^ k)) ^ (k - 1 + 1)) = 0 := by
      simpa using natCast_pow_eq_zero_of_le 2 (by omega : k ≤ k - 1 + 1)
    rw [add_sq, ← pow_mul, h2pow0, mul_one, ← pow_succ', h2k0, one_pow, add_zero, zero_add]
  rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]

/-- Integer form of the half-period power formula: for `3 < k` and
`IsSemiPrimitiveRootMod h (2 ^ k)`, `(h : ZMod (2 ^ k)) ^ (2 ^ (k - 3)) = 2 ^ (k - 1) + 1`. -/
theorem IsSemiPrimitiveRootMod.pow_two_pow_sub_three {k : ℕ} {h : ℤ}
    (hk : 3 < k) (hh : IsSemiPrimitiveRootMod h (2 ^ k)) :
    (h : ZMod (2 ^ k)) ^ (2 ^ (k - 3)) = 2 ^ (k - 1) + 1 := by
  have hcoe : ((hh.unit ^ (2 ^ (k - 3)) : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) =
      (h : ZMod (2 ^ k)) ^ (2 ^ (k - 3)) := by
    rw [Units.val_pow_eq_pow_val, hh.coe_unit]
  rw [← hcoe]
  exact hh.isSemiPrimitiveRoot_unit.pow_two_pow_sub_three hk

/-- **Reduction stability on units**: for `3 ≤ i` and `2 ^ i ∣ 2 ^ k`, `ZMod.unitsMap` maps any
semi-primitive root `h ≠ -1` in `(ZMod (2 ^ k))ˣ` to a semi-primitive root distinct from `-1` in
`(ZMod (2 ^ i))ˣ`. -/
theorem IsSemiPrimitiveRoot.unitsMap_two_pow {k i : ℕ} {h : (ZMod (2 ^ k))ˣ}
    (hi : 3 ≤ i) (hik : 2 ^ i ∣ 2 ^ k) (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) :
    IsSemiPrimitiveRoot (unitsMap hik h) ∧ unitsMap hik h ≠ -1 := by
  have hik_le : i ≤ k := (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hik
  have hk : 3 ≤ k := le_trans hi hik_le
  rw [isSemiPrimitiveRoot_and_ne_neg_one_iff_val_mod_eight hi]
  have hval_mod : (unitsMap hik h : ZMod (2 ^ i)).val % 8 = (h : ZMod (2 ^ k)).val % 8 := by
    have h8i : 8 ∣ 2 ^ i := by
      change 2 ^ 3 ∣ 2 ^ i
      exact pow_dvd_pow 2 hi
    rw [unitsMap_val, cast_eq_val, val_natCast, Nat.mod_mod_of_dvd _ h8i]
  rw [hval_mod]
  exact (hh.ne_neg_one_iff_val_mod_eight hk).mp hne

/-- **Reduction stability on integers (`3 ≤ i ≤ k`)**: if `h : ℤ` is a semi-primitive root modulo
`2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, then `h` is a semi-primitive root modulo `2 ^ i` with
`(h : ZMod (2 ^ i)) ≠ -1`. -/
theorem IsSemiPrimitiveRootMod.of_le {k i : ℕ} {h : ℤ} (hi : 3 ≤ i) (hik : i ≤ k)
    (hh : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    IsSemiPrimitiveRootMod h (2 ^ i) ∧ (h : ZMod (2 ^ i)) ≠ -1 := by
  have hdvd : 2 ^ i ∣ 2 ^ k := pow_dvd_pow 2 hik
  have hu_ne : hh.unit ≠ -1 := fun heq ↦ hne (by simpa using congrArg Units.val heq)
  obtain ⟨hspr_i, hne_i⟩ :=
    hh.isSemiPrimitiveRoot_unit.unitsMap_two_pow hi hdvd hu_ne
  have hcoe_i : ((unitsMap hdvd hh.unit : (ZMod (2 ^ i))ˣ) : ZMod (2 ^ i)) = h := by
    rw [unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, hh.coe_unit, map_intCast]
  refine ⟨(isSemiPrimitiveRootMod_iff_of_coe_eq hcoe_i).mpr hspr_i, fun hh_neg ↦ hne_i ?_⟩
  apply Units.ext
  rw [hcoe_i, hh_neg, Units.val_neg, Units.val_one]

/-- **Unconditional reduction stability for `3 < k`**: when `3 < k` and `3 ≤ i ≤ k`, any integer
semi-primitive root modulo `2 ^ k` reduces to a semi-primitive root modulo `2 ^ i` distinct from
`-1` (no `hne` assumption needed). -/
theorem IsSemiPrimitiveRootMod.of_lt {k i : ℕ} {h : ℤ} (hi : 3 ≤ i) (hik : i ≤ k) (hk : 3 < k)
    (hh : IsSemiPrimitiveRootMod h (2 ^ k)) :
    IsSemiPrimitiveRootMod h (2 ^ i) ∧ (h : ZMod (2 ^ i)) ≠ -1 := by
  refine hh.of_le hi hik fun hneg ↦ ?_
  have hu_eq : hh.unit = -1 := by
    apply Units.ext
    rw [hh.coe_unit, hneg, Units.val_neg, Units.val_one]
  exact hh.isSemiPrimitiveRoot_unit.ne_neg_one_of_three_lt hk hu_eq

/-! ### 4. Signed Discrete Logarithm Isomorphism Modulo `2 ^ k` -/

private noncomputable def unitsTwoPowSemiPrimitiveHom {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) :
    Multiplicative (ZMod 2 × ZMod (2 ^ (k - 2))) →* (ZMod (2 ^ k))ˣ :=
  AddMonoidHom.toMultiplicativeLeft <|
    (ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul (-1)), by simp [← ofMul_zpow]⟩).coprod
    (ZMod.lift (2 ^ (k - 2)) ⟨zmultiplesHom _ (Additive.ofMul h), by
      have hpow : h ^ (2 ^ (k - 2)) = 1 := by
        rw [← totient_two_pow_div_two hk]
        exact hh.pow_totient_div_two
      simp only [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, hpow, ofMul_one]⟩)

private theorem unitsTwoPowSemiPrimitiveHom_apply {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (x : ZMod 2 × ZMod (2 ^ (k - 2))) :
    unitsTwoPowSemiPrimitiveHom hk hh (ofAdd x) = (-1) ^ x.1.val * h ^ x.2.val := by
  obtain ⟨s, m⟩ := x
  have hs : s = ((s.val : ℤ) : ZMod 2) := by simp
  have hm : m = ((m.val : ℤ) : ZMod (2 ^ (k - 2))) := by simp
  conv_lhs => rw [hs, hm]
  simp only [unitsTwoPowSemiPrimitiveHom, AddMonoidHom.toMultiplicativeLeft_apply_apply,
    toAdd_ofAdd, AddMonoidHom.coprod_apply, ZMod.lift_coe, zmultiplesHom_apply]
  simp [-ZMod.natCast_val]

private theorem unitsTwoPowSemiPrimitiveHom_bijective {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) :
    Function.Bijective (unitsTwoPowSemiPrimitiveHom hk hh) := by
  have hneg : -1 ∉ Subgroup.zpowers h :=
    (hh.neg_one_notMem_zpowers_iff_ne_neg_one hk).mpr hne
  have hinj : Function.Injective (unitsTwoPowSemiPrimitiveHom hk hh) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨⟨s, m⟩, rfl⟩ : ∃ y, ofAdd y = x := ⟨x.toAdd, rfl⟩
    rw [unitsTwoPowSemiPrimitiveHom_apply] at hx
    obtain rfl | rfl := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) s
    · simp only [val_zero, pow_zero, one_mul] at hx
      rw [← orderOf_dvd_iff_pow_eq_one, hh.orderOf_eq, totient_two_pow_div_two hk] at hx
      simpa [← natCast_eq_zero_iff] using hx
    · rw [val_one'' (by decide), pow_one] at hx
      refine absurd ?_ hneg
      rw [eq_inv_of_mul_eq_one_left hx]
      exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod (2 ^ (k - 2)))) =
      2 * 2 ^ (k - 2) := by simp [ZMod.card]
  rw [hcard, card_units_eq_totient, totient_two_pow_eq hk]

/-- **Signed discrete logarithm group isomorphism modulo `2 ^ k`**: for `3 ≤ k` and any
semi-primitive root `h : (ZMod (2 ^ k))ˣ` with `h ≠ -1`, `(ZMod (2 ^ k))ˣ` is isomorphic to
`Multiplicative (ZMod 2 × ZMod (2 ^ (k - 2)))`, sending `-1` to `(1, 0)` and `h` to `(0, 1)`. -/
noncomputable def unitsTwoPowSemiPrimitiveEquiv {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) :
    (ZMod (2 ^ k))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (k - 2))) :=
  (MulEquiv.ofBijective _ (unitsTwoPowSemiPrimitiveHom_bijective hk hh hne)).symm

@[simp, grind =]
theorem unitsTwoPowSemiPrimitiveEquiv_symm_apply {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) (x : ZMod 2 × ZMod (2 ^ (k - 2))) :
    (unitsTwoPowSemiPrimitiveEquiv hk hh hne).symm (ofAdd x) = (-1) ^ x.1.val * h ^ x.2.val := by
  rw [unitsTwoPowSemiPrimitiveEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply,
    unitsTwoPowSemiPrimitiveHom_apply]

/-- The inverse of `unitsTwoPowSemiPrimitiveEquiv` sends natural-number residue classes `(s, m)`
to `(-1) ^ s * h ^ m`. -/
theorem unitsTwoPowSemiPrimitiveEquiv_symm_ofAdd_natCast {k : ℕ} (hk : 3 ≤ k)
    {h : (ZMod (2 ^ k))ˣ} (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) (s m : ℕ) :
    (unitsTwoPowSemiPrimitiveEquiv hk hh hne).symm
        (ofAdd ((s : ZMod 2), (m : ZMod (2 ^ (k - 2))))) =
      (-1) ^ s * h ^ m := by
  have hpow : h ^ (2 ^ (k - 2)) = 1 := by
    rw [← totient_two_pow_div_two hk]
    exact hh.pow_totient_div_two
  rw [unitsTwoPowSemiPrimitiveEquiv_symm_apply, TauCeti.pow_val_natCast neg_one_sq,
    TauCeti.pow_val_natCast hpow]

@[simp, grind =]
theorem unitsTwoPowSemiPrimitiveEquiv_neg_one {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) :
    unitsTwoPowSemiPrimitiveEquiv hk hh hne (-1) = ofAdd (1, 0) := by
  rw [← MulEquiv.eq_symm_apply, unitsTwoPowSemiPrimitiveEquiv_symm_apply, val_one'' (by decide)]
  simp

@[simp, grind =]
theorem unitsTwoPowSemiPrimitiveEquiv_self {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) :
    unitsTwoPowSemiPrimitiveEquiv hk hh hne h = ofAdd (0, 1) := by
  rw [← MulEquiv.eq_symm_apply, ← Nat.cast_zero, ← Nat.cast_one (R := ZMod (2 ^ (k - 2))),
    unitsTwoPowSemiPrimitiveEquiv_symm_ofAdd_natCast]
  simp

/-- **Existence and uniqueness of signed discrete logarithms modulo `2 ^ k`**: for `3 ≤ k` and any
semi-primitive root `h : (ZMod (2 ^ k))ˣ` with `h ≠ -1`, every unit `u : (ZMod (2 ^ k))ˣ` admits a
unique `(s, e) : Fin 2 × Fin (2 ^ (k - 2))` such that `u = (-1) ^ s.val * h ^ e.val`. -/
theorem existsUnique_sign_exp_two_pow {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) (u : (ZMod (2 ^ k))ˣ) :
    ∃! p : Fin 2 × Fin (2 ^ (k - 2)), u = (-1) ^ p.1.val * h ^ p.2.val := by
  set ψ := unitsTwoPowSemiPrimitiveEquiv hk hh hne
  set x : ZMod 2 × ZMod (2 ^ (k - 2)) := (ψ u).toAdd
  refine ⟨(⟨x.1.val, val_lt x.1⟩, ⟨x.2.val, val_lt x.2⟩), ?_, fun q hq ↦ ?_⟩
  · simpa [ψ, x] using unitsTwoPowSemiPrimitiveEquiv_symm_apply hk hh hne x
  · have hsymm : ψ.symm (ofAdd ((q.1.val : ZMod 2), (q.2.val : ZMod (2 ^ (k - 2))))) =
        ψ.symm (ofAdd x) := by
      rw [unitsTwoPowSemiPrimitiveEquiv_symm_ofAdd_natCast, ← hq]
      simp [x]
    have hprod := Prod.mk.inj (toAdd.injective (ψ.symm.injective hsymm))
    have hq1 : q.1.val = x.1.val := by
      have hv := congrArg ZMod.val hprod.1
      rwa [val_natCast_of_lt q.1.isLt] at hv
    have hq2 : q.2.val = x.2.val := by
      have hv := congrArg ZMod.val hprod.2
      rwa [val_natCast_of_lt q.2.isLt] at hv
    exact Prod.ext (Fin.ext hq1) (Fin.ext hq2)

end PaperLib.ZMod
