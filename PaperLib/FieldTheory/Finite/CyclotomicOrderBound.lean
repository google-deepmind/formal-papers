module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.OrderOf

/-!
# Lifting-the-Exponent Union Bound for Cyclotomic Factor Degrees

This module proves the arithmetic union-bound inequality used in the Blessenohl--Johnsen
non-characteristic prime-power construction: for a prime $\ell$, integer $q \ge 2$ with
$\ell \nmid q$, and exponent $c \ge 0$, setting
$d_b = \mathrm{ord}_{\mathbb{Z} / \ell^{c - b}\mathbb{Z}}(q^{\ell^b})$, one has
$$
  \sum_{b = 0}^{c - 1} \frac{\ell^{c - b - 1}(\ell - 1)}{d_b \, q^{\ell^b d_b}} < 1.
$$
The proof analyzes the $\ell$-adic valuation $v$ of $x - 1$ for $x = q^{\mathrm{ord}_\ell(q)}$ (or
$x = q^2$ when $\ell = 2$ and $q \equiv 3 \pmod 4$) via Lifting the Exponent (LTE) in both the odd
prime and $\ell = 2$ cases, bounding each summand by geometric tail terms after separating the
low-exponent regime $c \le v$.

## Main declarations

- `FiniteField.sum_cyclotomic_unionBound_lt_one`: the rational union-bound inequality
  $\sum_{b = 0}^{c - 1} \frac{\ell^{c - b - 1}(\ell - 1)}{d_b \, q^{\ell^b d_b}} < 1$.

## References

* Patrik Lundström, *An infinite completely normal basis theorem*, arXiv:2610.22247 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace FiniteField

private lemma orderOf_zmod_pow_pos {ℓ q m k : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ q) :
    0 < orderOf ((q : ZMod (ℓ ^ k)) ^ m) := by
  have _ : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
  have hcop : q.Coprime (ℓ ^ k) := (hℓ.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  let u : (ZMod (ℓ ^ k))ˣ := ZMod.unitOfCoprime q hcop ^ m
  have hu : (u : ZMod (ℓ ^ k)) = (q : ZMod (ℓ ^ k)) ^ m := by simp [u]
  rw [← hu, orderOf_units]
  exact orderOf_pos u

private lemma pow_dvd_pow_sub_one_of_orderOf {ℓ q m k : ℕ} (hq : 1 ≤ q) :
    ℓ ^ k ∣ q ^ (m * orderOf ((q : ZMod (ℓ ^ k)) ^ m)) - 1 := by
  set d := orderOf ((q : ZMod (ℓ ^ k)) ^ m)
  have hpow : (q : ZMod (ℓ ^ k)) ^ (m * d) = 1 := by rw [pow_mul, pow_orderOf_eq_one]
  have hsub : ((q ^ (m * d) - 1 : ℕ) : ZMod (ℓ ^ k)) = 0 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow, hpow, Nat.cast_one, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsub

private lemma sum_range_prime_pow_sub_one (ℓ c : ℕ) :
    ∑ b ∈ Finset.range c, (ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1) = (ℓ : ℚ) ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    ring

private lemma sum_Ico_inv_two_pow_lt {s c : ℕ} (hsc : s ≤ c) :
    ∑ b ∈ Finset.Ico s c, (1 / 2 : ℚ) ^ (b + 1) < (1 / 2 : ℚ) ^ s := by
  have hterm : ∀ b : ℕ, (1 / 2 : ℚ) ^ (b + 1) = (1 / 2 : ℚ) ^ b - (1 / 2 : ℚ) ^ (b + 1) :=
    fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_Ico_eq_sub _ hsc,
    Finset.sum_range_sub', Finset.sum_range_sub']
  have : (0 : ℚ) < (1 / 2 : ℚ) ^ c := by positivity
  linarith

private lemma Nat.multiplicity_pow_two_sub_one_ge (m : ℕ) : m ≤ 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => have := Nat.one_le_pow m 2 (by omega); omega

private lemma three_pow_ge_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) : 2 * m + 1 ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

private lemma two_pow_succ_le_three_pow {b : ℕ} (hb : 2 ≤ b) : 2 ^ (b + 1) ≤ 3 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b _ ih => rw [pow_succ, pow_succ]; omega

private lemma lte_pow_dvd_exponent {ℓ x k t : ℕ} (hℓ : ℓ.Prime) (hx : 2 ≤ x) (hℓx : ¬ ℓ ∣ x)
    (hdiv : ℓ ∣ x - 1) (h4 : ℓ = 2 → 4 ∣ x - 1) (ht : 0 < t) (hdvd : ℓ ^ k ∣ x ^ t - 1) :
    ℓ ^ (k - multiplicity ℓ (x - 1)) ∣ t := by
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hmult : multiplicity ℓ (x ^ t - 1) = multiplicity ℓ (x - 1) + multiplicity ℓ t := by
    rcases hℓ.eq_two_or_odd' with rfl | hodd
    · have h4' := h4 rfl
      have hplus : multiplicity 2 (x + 1) = 1 := by
        refine le_antisymm ?_ (one_le_multiplicity_of_dvd (by omega) (by omega))
        by_contra hgt
        have : 2 ^ 2 ∣ x + 1 := (multiplicity_dvd_iff_le (by omega)).mpr (by omega)
        omega
      by_cases hev : Even t
      · have h := Nat.multiplicity_pow_two_sub_one (by omega : 1 < x) hℓx ht.ne' hev
        rw [hplus] at h; omega
      · have h2t : ¬ 2 ∣ t := fun h ↦ hev (even_iff_two_dvd.mpr h)
        have hv_pos : 0 < padicValNat 2 (x - 1) := by
          rw [Nat.padicValNat_def]; exact one_le_multiplicity_of_dvd (by omega) hdiv
        have hpv := Nat.padicValNat_pow_sub_one_of_not_dvd Nat.prime_two hv_pos rfl h2t
        rw [Nat.padicValNat_def, Nat.padicValNat_def] at hpv
        simpa [multiplicity_eq_zero_of_not_dvd h2t] using hpv
    · have h := Nat.multiplicity_pow_sub_pow hodd (by omega : 1 < x) hdiv hℓx ht.ne'
      rwa [one_pow] at h
  have h1 := (multiplicity_dvd_iff_le (Nat.sub_ne_zero_of_lt
    (Nat.one_lt_pow ht.ne' (by omega : 1 < x)))).mp hdvd
  rw [hmult] at h1
  exact (multiplicity_dvd_iff_le ht.ne').mpr (by omega)

private lemma pow_max_le_of_le {a u v w : ℕ} (h1 : a ^ u ≤ w) (h2 : a ^ v ≤ w) :
    a ^ max u v ≤ w := by
  rcases le_total u v with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]]

private lemma lte_setup_exists {ℓ q c : ℕ} (hℓ : ℓ.Prime) (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q)
    (hc2 : 2 ≤ c) :
    ∃ (E δ v : ℕ), 1 ≤ E ∧ δ ≤ 1 ∧ (ℓ ≠ 2 → δ = 0) ∧ (ℓ = 2 → 2 + δ ≤ v) ∧ 1 ≤ v ∧
      ℓ ^ v + 1 ≤ q ^ E ∧
      (∀ b ∈ Finset.range c, ∃ t : ℕ,
        ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) = E * t ∧
        ℓ ^ max (b - δ) (c - b - v) ≤ t) ∧
      (v < c → ℓ ^ (c - v) ≤ orderOf (q : ZMod (ℓ ^ c))) := by
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hpow_dvd : ∀ b ∈ Finset.range c,
      ℓ ^ (c - b) ∣ q ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)) - 1 :=
    fun _ _ ↦ pow_dvd_pow_sub_one_of_orderOf (by omega)
  have hd_pos : ∀ b ∈ Finset.range c, 0 < orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) :=
    fun _ _ ↦ orderOf_zmod_pow_pos hℓ hndvd
  have hd0_pos : 0 < orderOf (q : ZMod (ℓ ^ c)) := by
    have h := orderOf_zmod_pow_pos (ℓ := ℓ) (q := q) (m := 1) (k := c) hℓ hndvd
    rwa [pow_one] at h
  have hd0_dvd : ℓ ^ c ∣ q ^ orderOf (q : ZMod (ℓ ^ c)) - 1 := by
    have h := pow_dvd_pow_sub_one_of_orderOf (ℓ := ℓ) (q := q) (m := 1) (k := c) (by omega)
    rwa [pow_one, one_mul] at h
  rcases hℓ.eq_two_or_odd' with rfl | hodd
  · have hq3 : 3 ≤ q := by omega
    have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by
      have : q % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases hq_mod with hq4 | hq4
    · let v := multiplicity 2 (q - 1)
      have hv2 : 2 ≤ v := (multiplicity_dvd_iff_le (by omega)).mp (by omega : 2 ^ 2 ∣ q - 1)
      have hq_ge : 2 ^ v + 1 ≤ q ^ 1 := by
        rw [pow_one]
        have := Nat.le_of_dvd (by omega) ((multiplicity_dvd_iff_le (by omega)).mpr (le_refl v))
        omega
      refine ⟨1, 0, v, le_rfl, by omega, fun _ ↦ rfl, fun _ ↦ hv2, by omega, hq_ge,
        fun b hb ↦ ?_, fun _ ↦ ?_⟩
      · set db := orderOf ((q : ZMod (2 ^ (c - b))) ^ 2 ^ b)
        have hm_pos : 0 < 2 ^ b * db := Nat.mul_pos (pow_pos (by omega) b) (hd_pos b hb)
        refine ⟨2 ^ b * db, (one_mul _).symm, pow_max_le_of_le ?_ ?_⟩
        · simpa using Nat.le_mul_of_pos_right (2 ^ b) (hd_pos b hb)
        · exact Nat.le_of_dvd hm_pos (lte_pow_dvd_exponent Nat.prime_two (by omega) hndvd
            (by omega) (fun _ ↦ by omega) hm_pos (hpow_dvd b hb))
      · exact Nat.le_of_dvd hd0_pos (lte_pow_dvd_exponent Nat.prime_two (by omega) hndvd
          (by omega) (fun _ ↦ by omega) hd0_pos hd0_dvd)
    · set x := q ^ 2
      have hx9 : 9 ≤ x := by change 9 ≤ q ^ 2; nlinarith
      have h8 : 8 ∣ x - 1 := by
        have : q % 8 = 3 ∨ q % 8 = 7 := by omega
        rcases this with h | h <;>
          have : (q ^ 2) % 8 = 1 := by rw [pow_two, Nat.mul_mod, h]
        all_goals omega
      have hx_odd : ¬ 2 ∣ x := fun h ↦ hndvd (Nat.prime_two.dvd_of_dvd_pow h)
      let v := multiplicity 2 (x - 1)
      have hv3 : 3 ≤ v := (multiplicity_dvd_iff_le (by omega)).mp (by omega : 2 ^ 3 ∣ x - 1)
      have hx_ge : 2 ^ v + 1 ≤ x := by
        have := Nat.le_of_dvd (by omega) ((multiplicity_dvd_iff_le (by omega)).mpr (le_refl v))
        omega
      have hd0_even : 2 ∣ orderOf (q : ZMod (2 ^ c)) := by
        have hdvd4 : 4 ∣ q ^ orderOf (q : ZMod (2 ^ c)) - 1 := (pow_dvd_pow 2 hc2).trans hd0_dvd
        by_contra h2
        obtain ⟨t, ht⟩ : Odd (orderOf (q : ZMod (2 ^ c))) :=
          Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
        have hq2 : q ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, hq4]
        have hmod : q ^ (2 * t + 1) % 4 = 3 := by
          rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hq2, hq4]; norm_num
        have := Nat.one_le_pow (2 * t + 1) q (by omega)
        rw [ht] at hdvd4; omega
      refine ⟨2, 1, v, by omega, le_rfl, fun h ↦ (h rfl).elim, fun _ ↦ hv3, by omega, hx_ge,
        fun b hb ↦ ?_, fun _ ↦ ?_⟩
      · set db := orderOf ((q : ZMod (2 ^ (c - b))) ^ 2 ^ b)
        have h2_dvd : 2 ∣ 2 ^ b * db := by
          rcases eq_or_ne b 0 with rfl | hb0
          · simpa [db] using hd0_even
          · exact (dvd_pow_self 2 hb0).trans (dvd_mul_right _ _)
        obtain ⟨t, ht⟩ := h2_dvd
        have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at ht
          exact (Nat.mul_pos (pow_pos (by omega) b) (hd_pos b hb)).ne' ht
        have hdvd_x : 2 ^ (c - b) ∣ x ^ t - 1 := by
          have h := hpow_dvd b hb; change 2 ^ (c - b) ∣ q ^ (2 ^ b * db) - 1 at h
          rwa [ht, pow_mul] at h
        refine ⟨t, ht, pow_max_le_of_le ?_ ?_⟩
        · rcases eq_or_ne b 0 with rfl | hb0
          · simp; omega
          · exact Nat.le_of_dvd ht_pos (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2)
              (by rw [← pow_succ', show b - 1 + 1 = b by omega, ← ht]; exact dvd_mul_right _ _))
        · exact Nat.le_of_dvd ht_pos (lte_pow_dvd_exponent Nat.prime_two (by omega) hx_odd
            (by omega) (fun _ ↦ by omega) ht_pos hdvd_x)
      · obtain ⟨t, ht⟩ := hd0_even
        have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at ht; exact hd0_pos.ne' ht
        have hdvd_x : 2 ^ c ∣ x ^ t - 1 := by rwa [ht, pow_mul] at hd0_dvd
        have ht_ge : 2 ^ (c - v) ≤ t := Nat.le_of_dvd ht_pos
          (lte_pow_dvd_exponent Nat.prime_two (by omega) hx_odd (by omega) (fun _ ↦ by omega)
            ht_pos hdvd_x)
        omega
  · let r := orderOf (q : ZMod ℓ)
    have hq_ne0 : (q : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q ℓ).mp hndvd
    have hr_pos : 0 < r := by
      have : IsUnit (q : ZMod ℓ) := hq_ne0.isUnit
      rcases this with ⟨u, hu⟩
      rw [show r = orderOf (u : ZMod ℓ) by rw [hu], orderOf_units]
      exact orderOf_pos u
    have hr_dvd_sub : r ∣ ℓ - 1 := ZMod.orderOf_dvd_card_sub_one hq_ne0
    have hr_not_dvd : ¬ ℓ ∣ r := fun h ↦ by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.one_lt) (h.trans hr_dvd_sub)
      have := hℓ.two_le; omega
    set x := q ^ r
    have hx2 : 2 ≤ x := Nat.one_lt_pow hr_pos.ne' (by omega)
    have hℓx_sub : ℓ ∣ x - 1 := by
      have h1 : ((x - 1 : ℕ) : ZMod ℓ) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, pow_orderOf_eq_one,
          Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hx_not_dvd : ¬ ℓ ∣ x := fun h ↦ by
      have hsub := Nat.dvd_sub h hℓx_sub
      rw [Nat.sub_sub_self (by omega)] at hsub; exact hℓ.not_dvd_one hsub
    let v := multiplicity ℓ (x - 1)
    have hv1 : 1 ≤ v := one_le_multiplicity_of_dvd (by omega) hℓx_sub
    have hx_ge : ℓ ^ v + 1 ≤ x := by
      have := Nat.le_of_dvd (by omega) ((multiplicity_dvd_iff_le (by omega)).mpr (le_refl v))
      omega
    have hr_dvd_d : ∀ b ∈ Finset.range c, r ∣ orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) := by
      intro b hb
      have h1 : ℓ ∣ q ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)) - 1 :=
        (pow_one ℓ ▸ pow_dvd_pow ℓ (Nat.sub_pos_of_lt (Finset.mem_range.mp hb))).trans
          (hpow_dvd b hb)
      have h2 := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega) _).mp h1
      exact ((hℓ.coprime_iff_not_dvd.mpr hr_not_dvd).symm.pow_right b).dvd_of_dvd_mul_left h2
    have hℓne2 : ℓ ≠ 2 := fun h2 ↦ absurd (h2 ▸ hodd) (by decide)
    refine ⟨r, 0, v, hr_pos, by omega, fun _ ↦ rfl, fun h2 ↦ (hℓne2 h2).elim, hv1, hx_ge,
      fun b hb ↦ ?_, fun _ ↦ ?_⟩
    · set db := orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)
      obtain ⟨s, hs⟩ := hr_dvd_d b hb; change db = r * s at hs
      have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hs; exact (hd_pos b hb).ne' hs
      have ht_pos : 0 < ℓ ^ b * s := Nat.mul_pos (pow_pos hℓ.pos b) hs_pos
      have hdvd_x : ℓ ^ (c - b) ∣ x ^ (ℓ ^ b * s) - 1 := by
        have h := hpow_dvd b hb; change ℓ ^ (c - b) ∣ q ^ (ℓ ^ b * db) - 1 at h
        rwa [show ℓ ^ b * db = r * (ℓ ^ b * s) by rw [hs]; ring, pow_mul] at h
      refine ⟨ℓ ^ b * s, by rw [hs]; ring, pow_max_le_of_le ?_ ?_⟩
      · simpa using Nat.le_mul_of_pos_right (ℓ ^ b) hs_pos
      · exact Nat.le_of_dvd ht_pos (lte_pow_dvd_exponent hℓ hx2 hx_not_dvd hℓx_sub
          (fun h2 ↦ (hℓne2 h2).elim) ht_pos hdvd_x)
    · have hr_dvd0 : r ∣ orderOf (q : ZMod (ℓ ^ c)) := by
        have h := hr_dvd_d 0 (Finset.mem_range.mpr (by omega)); simpa using h
      obtain ⟨s, hs⟩ := hr_dvd0
      have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hs; exact hd0_pos.ne' hs
      have hdvd_x : ℓ ^ c ∣ x ^ s - 1 := by rwa [hs, pow_mul] at hd0_dvd
      have hs_ge : ℓ ^ (c - v) ≤ s := Nat.le_of_dvd hs_pos
        (lte_pow_dvd_exponent hℓ hx2 hx_not_dvd hℓx_sub (fun h2 ↦ (hℓne2 h2).elim) hs_pos hdvd_x)
      exact hs_ge.trans (hs ▸ Nat.le_mul_of_pos_left s hr_pos)

/-- Arithmetic union-bound inequality used in the non-characteristic prime-power construction:
for a prime $\ell$, $q \ge 2$ with $\ell \nmid q$, and $c \ge 0$, setting
$d_b = \mathrm{ord}_{\mathbb{Z}/\ell^{c - b}\mathbb{Z}}(q^{\ell^b})$, one has
$\sum_{b = 0}^{c - 1} \frac{\ell^{c - b - 1}(\ell - 1)}{d_b \, q^{\ell^b d_b}} < 1$. -/
theorem sum_cyclotomic_unionBound_lt_one {ℓ q c : ℕ} (hℓ : ℓ.Prime) (hq : 2 ≤ q)
    (hndvd : ¬ ℓ ∣ q) :
    ∑ b ∈ Finset.range c,
        (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) /
          ((orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) : ℚ) *
            (q : ℚ) ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)))) < 1 := by
  rcases Nat.lt_trichotomy c 1 with hc0 | rfl | hc2
  · obtain rfl : c = 0 := by omega
    simp
  · rw [Finset.sum_range_one]
    set d := orderOf ((q : ZMod (ℓ ^ (1 - 0))) ^ ℓ ^ 0)
    have hd_pos : 0 < d := orderOf_zmod_pow_pos hℓ hndvd
    have hdvd : ℓ ^ (1 - 0) ∣ q ^ (ℓ ^ 0 * d) - 1 := pow_dvd_pow_sub_one_of_orderOf (by omega)
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, pow_one] at hdvd ⊢
    have hℓ_lt : ℓ < q ^ d := by
      have hpow : 1 < q ^ d := Nat.one_lt_pow hd_pos.ne' (by omega)
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hpow) hdvd
      omega
    have hden_pos : (0 : ℚ) < (d : ℚ) * (q : ℚ) ^ d :=
      mul_pos (by exact_mod_cast hd_pos) (by positivity)
    rw [div_lt_one hden_pos]
    have hℓq : (ℓ : ℚ) < (q : ℚ) ^ d := by exact_mod_cast hℓ_lt
    have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hd_pos
    have := (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hdq (by positivity : (0 : ℚ) ≤ (q : ℚ) ^ d))
    linarith
  · obtain ⟨E, δ, v, hE1, hδ1, hδ_odd, hv_two, hv1, hx_ge, htb, hd0_lb⟩ :=
      lte_setup_exists hℓ hq hndvd hc2
    by_cases hcv : c ≤ v
    · have hterm : ∀ b ∈ Finset.range c,
          (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) /
            ((orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) : ℚ) *
              (q : ℚ) ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)))) ≤
            ((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) / ((ℓ : ℚ) ^ c + 1) := by
        intro b hb
        set db := orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)
        have hdb_pos : 0 < db := orderOf_zmod_pow_pos hℓ hndvd
        obtain ⟨t, ht_eq, ht_lb⟩ := htb b hb
        have ht1 : 1 ≤ t := (Nat.one_le_pow _ ℓ hℓ.pos).trans ht_lb
        have hq_big : ℓ ^ c + 1 ≤ q ^ (ℓ ^ b * db) :=
          calc ℓ ^ c + 1 ≤ ℓ ^ v + 1 := Nat.add_le_add_right (Nat.pow_le_pow_right hℓ.pos hcv) 1
            _ ≤ q ^ E := hx_ge
            _ ≤ (q ^ E) ^ t := Nat.le_self_pow (by omega) _
            _ = q ^ (ℓ ^ b * db) := by rw [← pow_mul, ← ht_eq]
        have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.pos
        have hnum_nn : (0 : ℚ) ≤ (ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1) :=
          mul_nonneg (by positivity) (by linarith)
        refine div_le_div_of_nonneg_left hnum_nn (by positivity) ?_
        have h1 : (1 : ℚ) ≤ db := by exact_mod_cast hdb_pos
        have h2 : (ℓ : ℚ) ^ c + 1 ≤ (q : ℚ) ^ (ℓ ^ b * db) := by exact_mod_cast hq_big
        exact (one_mul _).symm.trans_le (mul_le_mul h1 h2 (by positivity) (by positivity))
      calc ∑ b ∈ Finset.range c, _
          ≤ ∑ b ∈ Finset.range c, ((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) / ((ℓ : ℚ) ^ c + 1) :=
            Finset.sum_le_sum hterm
        _ = ((ℓ : ℚ) ^ c - 1) / ((ℓ : ℚ) ^ c + 1) := by
            rw [← Finset.sum_div, sum_range_prime_pow_sub_one]
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    · have hvc : v < c := Nat.lt_of_not_ge hcv
      have hq_pow : ∀ b ∈ Finset.range c,
          ℓ ^ (v * ℓ ^ max (b - δ) (c - b - v)) <
            q ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)) := by
        intro b hb
        obtain ⟨t, ht_eq, ht_lb⟩ := htb b hb
        set m := max (b - δ) (c - b - v)
        calc ℓ ^ (v * ℓ ^ m) = (ℓ ^ v) ^ (ℓ ^ m) := pow_mul ℓ v _
          _ < (ℓ ^ v + 1) ^ (ℓ ^ m) := Nat.pow_lt_pow_left (by omega) (pow_ne_zero m hℓ.ne_zero)
          _ ≤ (q ^ E) ^ (ℓ ^ m) := Nat.pow_le_pow_left hx_ge _
          _ ≤ (q ^ E) ^ t := Nat.pow_le_pow_right (Nat.one_le_pow E q (by omega)) ht_lb
          _ = q ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)) := by rw [← pow_mul, ← ht_eq]
      have hterm_nat_lt : ∀ (b K : ℕ), b ∈ Finset.range c → 0 < K →
          K * (ℓ ^ (c - b - 1) * (ℓ - 1)) <
            orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) *
              q ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)) →
          (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) /
            ((orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) : ℚ) *
              (q : ℚ) ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)))) < 1 / (K : ℚ) := by
        intro b K _ hK hnat
        set db := orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)
        have hdb_pos : 0 < db := orderOf_zmod_pow_pos hℓ hndvd
        have hden_pos : (0 : ℚ) < (db : ℚ) * (q : ℚ) ^ (ℓ ^ b * db) :=
          mul_pos (by exact_mod_cast hdb_pos) (by positivity)
        rw [div_lt_div_iff₀ hden_pos (by exact_mod_cast hK)]
        have hrat : (K : ℚ) * ((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) <
            (db : ℚ) * (q : ℚ) ^ (ℓ ^ b * db) := by
          have hcast : ((K * (ℓ ^ (c - b - 1) * (ℓ - 1)) : ℕ) : ℚ) =
              (K : ℚ) * ((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hℓ.pos, Nat.cast_one]
          rw [← hcast]; exact_mod_cast hnat
        linarith
      have hT0 : ((ℓ : ℚ) ^ (c - 0 - 1) * ((ℓ : ℚ) - 1)) /
          ((orderOf ((q : ZMod (ℓ ^ (c - 0))) ^ ℓ ^ 0) : ℚ) *
            (q : ℚ) ^ (ℓ ^ 0 * orderOf ((q : ZMod (ℓ ^ (c - 0))) ^ ℓ ^ 0))) < 1 / 4 := by
        have h := hterm_nat_lt 0 4 (Finset.mem_range.mpr (by omega)) (by omega) ?_
        · simpa using h
        · set d₀ := orderOf ((q : ZMod (ℓ ^ (c - 0))) ^ ℓ ^ 0)
          have hd₀_ge : ℓ ^ (c - v) ≤ d₀ := by simpa [d₀] using hd0_lb hvc
          have hq0 := hq_pow 0 (Finset.mem_range.mpr (by omega))
          simp only [Nat.zero_sub, Nat.sub_zero, max_eq_right (Nat.zero_le _)] at hq0
          have hexp : c + 2 ≤ (c - v) + v * ℓ ^ (c - v) := by
            rcases hℓ.eq_two_or_odd' with rfl | hodd
            · have h2 : 2 ≤ 2 ^ (c - v) := Nat.le_self_pow (by omega) 2
              have hv2 : 2 ≤ v := by have := hv_two rfl; omega
              have hmul : 2 * v ≤ v * 2 ^ (c - v) := by
                rw [mul_comm 2 v]; exact Nat.mul_le_mul_left v h2
              omega
            · have hℓ3 : 3 ≤ ℓ := by
                have := hℓ.two_le; rcases eq_or_ne ℓ 2 with rfl | _
                · exact absurd hodd (by decide)
                · omega
              have h3 : 3 ≤ ℓ ^ (c - v) := hℓ3.trans (Nat.le_self_pow (by omega) ℓ)
              have hmul : 3 * v ≤ v * ℓ ^ (c - v) := by
                rw [mul_comm 3 v]; exact Nat.mul_le_mul_left v h3
              omega
          have h4_le : 4 * (ℓ ^ (c - 0 - 1) * (ℓ - 1)) ≤ ℓ ^ (c + 2) := by
            have h4 : 4 ≤ ℓ ^ 2 := by nlinarith [hℓ.two_le]
            calc 4 * (ℓ ^ (c - 0 - 1) * (ℓ - 1)) ≤ ℓ ^ 2 * (ℓ ^ (c - 1) * ℓ) :=
                  Nat.mul_le_mul h4 (Nat.mul_le_mul_left _ (Nat.sub_le ℓ 1))
              _ = ℓ ^ (c + 2) := by
                  rw [← pow_succ, ← pow_add]; congr 1; omega
          exact h4_le.trans_lt ((Nat.pow_le_pow_right hℓ.pos hexp).trans_lt
            (by rw [pow_add]; exact (Nat.mul_lt_mul_of_pos_left hq0
              (pow_pos hℓ.pos _)).trans_le (Nat.mul_le_mul_right _ hd₀_ge)))
      have hTb : ∀ b ∈ Finset.Ico 1 c,
          (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) /
            ((orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) : ℚ) *
              (q : ℚ) ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)))) <
            (1 / 2 : ℚ) ^ (if b = 1 then 1 else b + 1) := by
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
        have hbc : b < c := (Finset.mem_Ico.mp hb).2
        set k := if b = 1 then 1 else b + 1
        have h := hterm_nat_lt b (2 ^ k) (Finset.mem_range.mpr hbc) (pow_pos (by omega) k) ?_
        · simpa [div_pow] using h
        · refine (?_ : 2 ^ k * (ℓ ^ (c - b - 1) * (ℓ - 1)) ≤
              ℓ ^ (v * ℓ ^ max (b - δ) (c - b - v))).trans_lt
            ((hq_pow b (Finset.mem_range.mpr hbc)).trans_le
              (Nat.le_mul_of_pos_left _ (orderOf_zmod_pow_pos hℓ hndvd)))
          set m := max (b - δ) (c - b - v)
          have hmb : b - δ ≤ m := le_max_left _ _
          have hmc : c - b - v ≤ m := le_max_right _ _
          rcases hℓ.eq_two_or_odd' with rfl | hodd
          · have hv_lb : 2 + δ ≤ v := hv_two rfl
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            have heq : v * 2 ^ m = v + v * (2 ^ m - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one,
                Nat.add_sub_cancel' (Nat.le_mul_of_pos_right v h1)]
            have hmul : (2 + δ) * m ≤ v * (2 ^ m - 1) :=
              (Nat.mul_le_mul_left (2 + δ) (Nat.multiplicity_pow_two_sub_one_ge m)).trans
                (Nat.mul_le_mul_right _ hv_lb)
            have hkb : k + (c - b - 1) ≤ v * 2 ^ m := by
              have h2m : 2 * m + δ * m ≤ v * (2 ^ m - 1) := by rwa [add_mul] at hmul
              by_cases h1b : b = 1
              · subst h1b; simp only [k, ite_true]; omega
              · simp only [k, h1b, ite_false]
                have hm1 : 1 ≤ m := by omega
                have hδm : δ ≤ δ * m := Nat.le_mul_of_pos_right δ hm1
                omega
            calc 2 ^ k * (2 ^ (c - b - 1) * (2 - 1)) = 2 ^ (k + (c - b - 1)) := by
                  rw [show (2 - 1 : ℕ) = 1 by rfl, mul_one, ← pow_add]
              _ ≤ 2 ^ (v * 2 ^ m) := Nat.pow_le_pow_right (by omega) hkb
          · have hℓ3 : 3 ≤ ℓ := by
              have := hℓ.two_le; rcases eq_or_ne ℓ 2 with rfl | _
              · exact absurd hodd (by decide)
              · omega
            have hδ0 : δ = 0 := hδ_odd (by omega)
            have hm1 : 1 ≤ m := by omega
            have hvm : c ≤ v * ℓ ^ m := by
              have h3m := (three_pow_ge_two_mul_add_one hm1).trans (Nat.pow_le_pow_left hℓ3 m)
              have h1 : 1 ≤ ℓ ^ m := Nat.one_le_pow m ℓ hℓ.pos
              have heq : v * ℓ ^ m = v + v * (ℓ ^ m - 1) := by
                rw [Nat.mul_sub_left_distrib, mul_one,
                  Nat.add_sub_cancel' (Nat.le_mul_of_pos_right v h1)]
              have hmul : ℓ ^ m - 1 ≤ v * (ℓ ^ m - 1) := Nat.le_mul_of_pos_left _ hv1
              omega
            have h2k : 2 ^ k ≤ ℓ ^ b := by
              by_cases h1b : b = 1
              · subst h1b; simp only [k, ite_true, pow_one]; omega
              · simp only [k, h1b, ite_false]
                exact (two_pow_succ_le_three_pow (by omega)).trans (Nat.pow_le_pow_left hℓ3 b)
            calc 2 ^ k * (ℓ ^ (c - b - 1) * (ℓ - 1)) ≤ ℓ ^ b * (ℓ ^ (c - b - 1) * ℓ) :=
                  Nat.mul_le_mul h2k (Nat.mul_le_mul_left _ (Nat.sub_le ℓ 1))
              _ = ℓ ^ c := by rw [← pow_succ, ← pow_add]; congr 1; omega
              _ ≤ ℓ ^ (v * ℓ ^ m) := Nat.pow_le_pow_right hℓ.pos hvm
      have hsplit : Finset.range c = insert 0 (insert 1 (Finset.Ico 2 c)) := by
        ext b; simp [Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hT1 : ((ℓ : ℚ) ^ (c - 1 - 1) * ((ℓ : ℚ) - 1)) /
          ((orderOf ((q : ZMod (ℓ ^ (c - 1))) ^ ℓ ^ 1) : ℚ) *
            (q : ℚ) ^ (ℓ ^ 1 * orderOf ((q : ZMod (ℓ ^ (c - 1))) ^ ℓ ^ 1))) < 1 / 2 := by
        have h := hTb 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
        simpa only [ite_true, pow_one] using h
      have hsum2 : ∑ b ∈ Finset.Ico 2 c,
          (((ℓ : ℚ) ^ (c - b - 1) * ((ℓ : ℚ) - 1)) /
            ((orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b) : ℚ) *
              (q : ℚ) ^ (ℓ ^ b * orderOf ((q : ZMod (ℓ ^ (c - b))) ^ ℓ ^ b)))) ≤
          ∑ b ∈ Finset.Ico 2 c, (1 / 2 : ℚ) ^ (b + 1) :=
        Finset.sum_le_sum fun b hb ↦ by
          have hb1 : 2 ≤ b := (Finset.mem_Ico.mp hb).1
          have hne1 : b ≠ 1 := by omega
          have h := hTb b (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hb).2⟩)
          simpa [hne1] using h.le
      have hico2 := sum_Ico_inv_two_pow_lt (s := 2) (c := c) hc2
      linarith [show (1 / 2 : ℚ) ^ 2 = 1 / 4 by norm_num]

end FiniteField
