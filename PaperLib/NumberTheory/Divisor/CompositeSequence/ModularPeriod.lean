module

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Power Periodicity, Quotient Certificates, and Composite Floor Quotients

This module develops reusable machinery for modular power periodicity
(`PaperLib.Nat.HasPowModPeriod`), fast fuel-bounded binary modular exponentiation
(`PaperLib.Nat.fastPowMod`) with exact quotient-modulus reduction, binomial-coefficient periodicity
criteria (`PaperLib.Nat.checkPowModPeriod`), exponent-divisibility inheritance for floor-quotient
sequences (`PaperLib.Nat.IsEventuallyPrimeFree.of_pow_div_dvd`), bounded power-remainder
compositeness criteria (`PaperLib.Nat.isComposite_pow_div_of_modEq_pow_dvd`), and certified finite
residue-class reduction (`PaperLib.Nat.isEventuallyPrimeFree_pow_div_of_cert`).

## Main declarations

- `PaperLib.Nat.HasPowModPeriod`,
  `PaperLib.Nat.hasPowModPeriod_iff`, `PaperLib.Nat.HasPowModPeriod.pos`,
  `PaperLib.Nat.HasPowModPeriod.add_period`, `PaperLib.Nat.HasPowModPeriod.add_mul_period`,
  `PaperLib.Nat.HasPowModPeriod.pow_mod_eq_mod`, `PaperLib.Nat.hasPowModPeriod_self`,
  `PaperLib.Nat.hasPowModPeriod_of_dvd_right`, `PaperLib.Nat.hasPowModPeriod_of_dvd_period`,
  `PaperLib.Nat.hasPowModPeriod_of_dvd_choose`, `PaperLib.Nat.HasPowModPeriod.pow_div_mod_eq`,
  `PaperLib.Nat.HasPowModPeriod.dvd_pow_div_iff`, and witnesses.
- `PaperLib.Nat.fastPowMod`, `PaperLib.Nat.fastPowMod_eq_pow_mod`,
  `PaperLib.Nat.pow_div_mod_eq_fastPowMod_div`, `PaperLib.Nat.checkPowModPeriod`,
  `PaperLib.Nat.hasPowModPeriod_of_checkPowModPeriod`: structurally recursive binary modular
  exponentiation and decidable binomial periodicity certification.
- `PaperLib.Nat.sub_mul_sum_geom_eq_sub_pow`, `PaperLib.Nat.isComposite_pow_div_of_modEq_pow`,
  `PaperLib.Nat.isComposite_pow_div_of_modEq_pow_dvd`, `PaperLib.Nat.isComposite_pow_div_of_sq_mod`,
  `PaperLib.Nat.isComposite_pow_div_of_cube_mod`, `PaperLib.Nat.isComposite_pow_div_of_dvd_mod`,
  `PaperLib.Int.isComposite_pow_ediv_of_modEq_pow`: difference-of-powers floor-quotient identities
  and compositeness criteria in `ℕ` and `ℤ`.
- `PaperLib.Nat.IsEventuallyPrimeFree.of_pow_div_dvd`,
  `PaperLib.Nat.finite_prime_pow_div_of_dvd`: exponent-divisibility inheritance for `n ↦ n ^ t / d`.
- `PaperLib.Nat.isqrt`, `PaperLib.Nat.isSquareBool`, `PaperLib.Nat.isSquareBool_eq_true_iff`,
  `PaperLib.Nat.cbrt`, `PaperLib.Nat.isCubeBool`, `PaperLib.Nat.isCubeBool_eq_true_iff`,
  `PaperLib.Nat.checkPowDivResidue`, `PaperLib.Nat.checkPowDivRange`,
  `PaperLib.Nat.checkPowDivRange_spec`,
  `PaperLib.Nat.isEventuallyPrimeFree_pow_div_of_all_residues`,
  `PaperLib.Nat.isEventuallyPrimeFree_pow_div_of_cert`: fast certified residue-class reduction with
  concrete test witnesses `(t, d) = (6, 56)` and `(18, 252)`.

## References

* Dan Ismailescu, Yunkyu James Lee, *Polynomially growing integer sequences all whose terms are
  composite*, arXiv:2501.04851 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Nat

private lemma div_mod_eq_mod_mul_div (a d m : ℕ) : (a / d) % m = (a % (d * m)) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  set q := a / (d * m)
  set r := a % (d * m)
  have hr : r < d * m := Nat.mod_lt a (Nat.mul_pos hd0 hm0)
  have ha : a = r + d * (m * q) :=
    calc a = d * m * q + r := (Nat.div_add_mod a (d * m)).symm
      _ = r + d * (m * q) := by ring
  have hr_div : r / d < m := (Nat.div_lt_iff_lt_mul hd0).mpr (by simpa [mul_comm] using hr)
  conv_lhs => rw [ha]
  rw [Nat.add_mul_div_left r (m * q) hd0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_div]

/-! ### 1. Modular Power Periodicity -/

/-- A positive integer `B` is a *modular power period* for `(t, d)` if `(n + B) ^ t % d = n ^ t % d`
for every `n : ℕ`. -/
@[expose] def HasPowModPeriod (t d B : ℕ) : Prop :=
  0 < B ∧ ∀ n : ℕ, (n + B) ^ t % d = n ^ t % d

/-- Unfolding characterization of `PaperLib.Nat.HasPowModPeriod`. -/
@[grind =]
theorem hasPowModPeriod_iff {t d B : ℕ} :
    HasPowModPeriod t d B ↔ 0 < B ∧ ∀ n : ℕ, (n + B) ^ t % d = n ^ t % d :=
  Iff.rfl

theorem HasPowModPeriod.pos {t d B : ℕ} (h : HasPowModPeriod t d B) : 0 < B :=
  h.1

theorem HasPowModPeriod.add_period {t d B : ℕ} (h : HasPowModPeriod t d B) (n : ℕ) :
    (n + B) ^ t % d = n ^ t % d :=
  h.2 n

theorem HasPowModPeriod.add_mul_period {t d B : ℕ} (h : HasPowModPeriod t d B) (q r : ℕ) :
    (q * B + r) ^ t % d = r ^ t % d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_right_comm, h.add_period (q * B + r), ih]

/-- Reduction of `n ^ t % d` to `(n % B) ^ t % d` under `HasPowModPeriod t d B`. -/
theorem HasPowModPeriod.pow_mod_eq_mod {t d B : ℕ} (h : HasPowModPeriod t d B) (n : ℕ) :
    n ^ t % d = (n % B) ^ t % d := by
  conv_lhs => rw [← Nat.div_add_mod n B, mul_comm B (n / B)]
  exact h.add_mul_period (n / B) (n % B)

/-- Every modulus `d > 0` is itself a modular power period for `(t, d)`. -/
theorem hasPowModPeriod_self {t d : ℕ} (hd : 0 < d) : HasPowModPeriod t d d :=
  ⟨hd, fun n ↦ by
    change (n + d) ^ t ≡ n ^ t [MOD d]
    exact Nat.ModEq.pow t (by simp [Nat.ModEq])⟩

/-- Modular power periodicity passes to divisors of the modulus. -/
theorem hasPowModPeriod_of_dvd_right {t d₁ d₂ B : ℕ} (hd : d₁ ∣ d₂)
    (h : HasPowModPeriod t d₂ B) : HasPowModPeriod t d₁ B :=
  ⟨h.pos, fun n ↦ Nat.ModEq.of_dvd hd (h.add_period n)⟩

/-- Modular power periodicity passes to positive multiples of the period. -/
theorem hasPowModPeriod_of_dvd_period {t d B₁ B₂ : ℕ} (hB₂ : 0 < B₂) (hdvd : B₁ ∣ B₂)
    (h : HasPowModPeriod t d B₁) : HasPowModPeriod t d B₂ := by
  rcases hdvd with ⟨k, rfl⟩
  refine ⟨hB₂, fun n ↦ ?_⟩
  rw [add_comm n (B₁ * k), mul_comm B₁ k]
  exact h.add_mul_period k n

/-- Binomial-coefficient criterion for modular power periodicity: if `B > 0` and
`d ∣ t.choose j * B ^ j` for all `1 ≤ j ≤ t`, then `HasPowModPeriod t d B`. -/
theorem hasPowModPeriod_of_dvd_choose {t d B : ℕ} (hB : 0 < B)
    (h : ∀ j ∈ Finset.Icc 1 t, d ∣ t.choose j * B ^ j) : HasPowModPeriod t d B := by
  refine ⟨hB, fun n ↦ ?_⟩
  change (n + B) ^ t ≡ n ^ t [MOD d]
  rw [add_comm n B, add_pow]
  rcases t with _ | t
  · simp [Nat.ModEq]
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_id, pow_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul, mul_one]
    have hsum :
        d ∣ ∑ k ∈ Finset.range (t + 1),
          B ^ (k + 1) * n ^ (t + 1 - (k + 1)) * (t + 1).choose (k + 1) := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hk_lt : k < t + 1 := Finset.mem_range.mp hk
      have hk1 : k + 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc d ∣ (t + 1).choose (k + 1) * B ^ (k + 1) := h (k + 1) hk1
        _ ∣ n ^ (t + 1 - (k + 1)) * ((t + 1).choose (k + 1) * B ^ (k + 1)) := dvd_mul_left _ _
        _ = B ^ (k + 1) * n ^ (t + 1 - (k + 1)) * (t + 1).choose (k + 1) := by ring
    rcases hsum with ⟨q, hq⟩
    rw [hq, Nat.ModEq, Nat.mul_add_mod]

/-- Exact quotient-modulus reduction: under `HasPowModPeriod t (d * m) B`, `(n ^ t / d) % m`
depends only on `n % B`. -/
theorem HasPowModPeriod.pow_div_mod_eq {t d m B : ℕ}
    (h : HasPowModPeriod t (d * m) B) (n : ℕ) :
    (n ^ t / d) % m = ((n % B) ^ t / d) % m := by
  rw [div_mod_eq_mod_mul_div, div_mod_eq_mod_mul_div, h.pow_mod_eq_mod n]

/-- Divisibility of `n ^ t / d` by `m` depends only on `n % B` under
`HasPowModPeriod t (d * m) B`. -/
theorem HasPowModPeriod.dvd_pow_div_iff {t d m B : ℕ}
    (h : HasPowModPeriod t (d * m) B) (n : ℕ) :
    m ∣ n ^ t / d ↔ m ∣ (n % B) ^ t / d := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h.pow_div_mod_eq n]

/-- Positive witness: `B = 2` is a modular power period for `(t = 2, d = 4)`. -/
theorem hasPowModPeriod_sq_four_two : HasPowModPeriod 2 4 2 :=
  hasPowModPeriod_of_dvd_choose (by decide) fun j hj ↦ by
    have hj_cases : j = 1 ∨ j = 2 := by
      have := Finset.mem_Icc.mp hj
      omega
    rcases hj_cases with rfl | rfl <;> decide

/-- Negative witness: `B = 2` is not a modular power period for `(t = 2, d = 5)` since
`2 ^ 2 % 5 = 4 ≠ 0 = 0 ^ 2 % 5`. -/
theorem not_hasPowModPeriod_sq_five_two : ¬ HasPowModPeriod 2 5 2 := by
  intro h
  have h0 := h.add_period 0
  simp at h0

/-! ### 2. Structurally Recursive Binary Modular Exponentiation and Decidable Period Checker -/

/-- Fuel-bounded structurally recursive binary modular exponentiation computing
`(acc * base ^ e) % m` whenever `e ≤ fuel` (`O(log e)` steps, kernel-transparent under `decide`). -/
@[expose] def fastPowModFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, base, e, m, acc => (acc * base ^ e) % m
  | fuel + 1, base, e, m, acc =>
      if e = 0 then acc % m
      else
        fastPowModFuel fuel ((base * base) % m) (e / 2) m
          (if e % 2 = 1 then (acc * (base % m)) % m else acc % m)

/-- Fast binary modular exponentiation `a ^ e % m` suitable for kernel `decide` evaluation even
for large exponents. -/
@[expose] def fastPowMod (a e m : ℕ) : ℕ :=
  fastPowModFuel e (a % m) e m (1 % m)

private lemma fastPowModFuel_eq (fuel base e m acc : ℕ) :
    fastPowModFuel fuel base e m acc = (acc * base ^ e) % m := by
  induction fuel generalizing base e acc with
  | zero => rfl
  | succ fuel ih =>
    unfold fastPowModFuel
    split_ifs with he0 he1
    · subst he0
      simp
    · rw [ih]
      have hed : e = 2 * (e / 2) + 1 := by omega
      have hsq : base * base = base ^ 2 := (sq base).symm
      have h1 :
          ((acc * (base % m)) % m * ((base * base % m) ^ (e / 2))) % m =
            ((acc * (base % m)) * ((base * base % m) ^ (e / 2))) % m :=
        Nat.mod_mul_mod (acc * (base % m)) _ m
      have h2 :
          ((acc * (base % m)) * ((base * base % m) ^ (e / 2))) % m =
            ((acc * (base % m)) * ((base * base) ^ (e / 2))) % m := by
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have h3 :
          ((acc * (base % m)) * ((base * base) ^ (e / 2))) % m =
            (acc * base * ((base * base) ^ (e / 2))) % m := by
        rw [Nat.mul_mod, Nat.mul_mod acc (base % m), Nat.mod_mod_of_dvd _ (dvd_refl m),
          ← Nat.mul_mod acc base, ← Nat.mul_mod]
      have h4 : acc * base * (base * base) ^ (e / 2) = acc * base ^ e := by
        conv_rhs => rw [hed, pow_add, pow_one, pow_mul, ← hsq]
        ring
      rw [h1, h2, h3, h4]
    · rw [ih]
      have hed : e = 2 * (e / 2) := by omega
      have hsq : base * base = base ^ 2 := (sq base).symm
      have h1 :
          ((acc % m) * ((base * base % m) ^ (e / 2))) % m =
            (acc * ((base * base % m) ^ (e / 2))) % m :=
        Nat.mod_mul_mod acc _ m
      have h2 :
          (acc * ((base * base % m) ^ (e / 2))) % m =
            (acc * ((base * base) ^ (e / 2))) % m := by
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        conv_rhs => rw [hed, pow_mul, ← hsq]
      rw [h1, h2, h3]

/-- Correctness of `PaperLib.Nat.fastPowMod`: `fastPowMod a e m = a ^ e % m` for every `m : ℕ`. -/
theorem fastPowMod_eq_pow_mod (a e m : ℕ) :
    fastPowMod a e m = a ^ e % m := by
  rw [fastPowMod, fastPowModFuel_eq]
  rw [Nat.mod_mul_mod, one_mul, ← Nat.pow_mod]

/-- Exact quotient-modulus identity: `(a ^ e / d) % m = fastPowMod a e (d * m) / d`. -/
theorem pow_div_mod_eq_fastPowMod_div (a e d m : ℕ) :
    (a ^ e / d) % m = fastPowMod a e (d * m) / d := by
  rw [fastPowMod_eq_pow_mod, div_mod_eq_mod_mul_div]

/-- Fast decidable check for the binomial criterion `∀ j ∈ [1, t], d ∣ t.choose j * B ^ j` using
`PaperLib.Nat.fastPowMod` so intermediate powers stay bounded below `d ^ 2`. -/
@[expose] def checkPowModPeriod (t d B : ℕ) : Bool :=
  decide (0 < B ∧ 0 < d) &&
    (List.range t).all fun i ↦
      let j := i + 1
      ((t.choose j % d) * fastPowMod B j d) % d == 0

/-- Soundness of `PaperLib.Nat.checkPowModPeriod`: a `true` certificate yields
`HasPowModPeriod t d B`. -/
theorem hasPowModPeriod_of_checkPowModPeriod {t d B : ℕ}
    (h : checkPowModPeriod t d B = true) : HasPowModPeriod t d B := by
  simp only [checkPowModPeriod, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  rcases h with ⟨⟨hB, _⟩, hall⟩
  refine hasPowModPeriod_of_dvd_choose hB fun j hj ↦ ?_
  have hj_bounds := Finset.mem_Icc.mp hj
  have hj_eq := hall (j - 1) (by omega)
  have hj1 : j - 1 + 1 = j := by omega
  rw [hj1, fastPowMod_eq_pow_mod, ← Nat.mul_mod] at hj_eq
  exact Nat.dvd_of_mod_eq_zero hj_eq

/-! ### 3. Difference of Powers and Compositeness Criteria -/

/-- Exact geometric-series factorization of `a ^ t - b ^ t` in `ℕ` for `b ≤ a` and `t : ℕ`. -/
theorem sub_mul_sum_geom_eq_sub_pow {a b : ℕ} (hab : b ≤ a) (t : ℕ) :
    (a - b) * (∑ k ∈ Finset.range t, a ^ (t - 1 - k) * b ^ k) = a ^ t - b ^ t := by
  zify [hab, Nat.pow_le_pow_left hab t]
  have hsum : ∀ k ∈ Finset.range t,
      ((a : ℤ) ^ (t - 1 - k) * (b : ℤ) ^ k) * ((a : ℤ) - (b : ℤ)) =
        ((a : ℤ) ^ (t - k) * (b : ℤ) ^ k - (a : ℤ) ^ (t - (k + 1)) * (b : ℤ) ^ (k + 1)) := by
    intro k hk
    have hkt : k < t := Finset.mem_range.mp hk
    have hexp : t - k = (t - 1 - k) + 1 := by omega
    have hsub : t - (k + 1) = t - 1 - k := by omega
    rw [hsub, hexp, pow_succ]
    ring
  calc ((a : ℤ) - (b : ℤ)) * ∑ k ∈ Finset.range t, (a : ℤ) ^ (t - 1 - k) * (b : ℤ) ^ k
      = ∑ k ∈ Finset.range t, ((a : ℤ) ^ (t - 1 - k) * (b : ℤ) ^ k * ((a : ℤ) - (b : ℤ))) := by
          rw [mul_comm, Finset.sum_mul]
    _ = ∑ k ∈ Finset.range t,
          ((a : ℤ) ^ (t - k) * (b : ℤ) ^ k - (a : ℤ) ^ (t - (k + 1)) * (b : ℤ) ^ (k + 1)) :=
          Finset.sum_congr rfl hsum
    _ = (a : ℤ) ^ t - (b : ℤ) ^ t := by
          rw [Finset.sum_range_sub' (fun k ↦ (a : ℤ) ^ (t - k) * (b : ℤ) ^ k) t]
          simp

/-- Divisor-exponent power-remainder compositeness criterion:
if `e ≥ 2`, `k ≥ 1`, `d ≥ 2`, `n ≥ 2 * d`, and `n ^ (e * k) % d = r ^ e` with `r ^ e < d`, then
`n ^ (e * k) / d` is composite. -/
theorem isComposite_pow_div_of_modEq_pow_dvd {e k d n r : ℕ} (he : 2 ≤ e) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (hn : 2 * d ≤ n) (hr : r ^ e < d) (hmod : n ^ (e * k) % d = r ^ e) :
    IsComposite (n ^ (e * k) / d) := by
  have hd0 : 0 < d := by omega
  set A : ℕ := n ^ k
  have hA_pow : A ^ e = n ^ (e * k) := by
    dsimp only [A]
    rw [← pow_mul, mul_comm]
  have hAn : n ≤ A := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  have hr_lt_d : r < d := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ e := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr0) (by omega)
      _ < d := hr
  have hr_le_A : r ≤ A := by omega
  have hdiv_rem : d * (n ^ (e * k) / d) = A ^ e - r ^ e := by
    have hdm := Nat.div_add_mod (n ^ (e * k)) d
    rw [hmod] at hdm
    omega
  set S : ℕ := ∑ j ∈ Finset.range e, A ^ (e - 1 - j) * r ^ j
  have hfac : (A - r) * S = d * (n ^ (e * k) / d) := by
    rw [hdiv_rem]
    exact sub_mul_sum_geom_eq_sub_pow hr_le_A e
  have hdvd : d ∣ (A - r) * S := ⟨n ^ (e * k) / d, hfac⟩
  have hquot : n ^ (e * k) / d = (A - r) * S / d := by
    rw [hfac, Nat.mul_div_right _ hd0]
  have hAr_gt : d < A - r := by omega
  have hS_gt : d < S := by
    have hmem : 0 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
    have hterm : A ^ (e - 1) ≤ S := by
      have h0 := Finset.single_le_sum (f := fun j ↦ A ^ (e - 1 - j) * r ^ j)
        (fun _ _ ↦ Nat.zero_le _) hmem
      simpa using h0
    have hA1 : n ≤ A ^ (e - 1) := by
      calc n ≤ A := hAn
        _ = A ^ 1 := (pow_one A).symm
        _ ≤ A ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [hquot]
  exact isComposite_div_of_dvd_mul_of_lt hd0 hdvd hAr_gt hS_gt

/-- Direct power-remainder compositeness criterion (`k = 1`): if `t ≥ 2`, `d ≥ 2`, `n ≥ 2 * d`,
and `n ^ t % d = r ^ t` with `r ^ t < d`, then `n ^ t / d` is composite. -/
theorem isComposite_pow_div_of_modEq_pow {t d n r : ℕ} (ht : 2 ≤ t) (hd : 2 ≤ d)
    (hn : 2 * d ≤ n) (hr : r ^ t < d) (hmod : n ^ t % d = r ^ t) :
    IsComposite (n ^ t / d) := by
  simpa using isComposite_pow_div_of_modEq_pow_dvd ht le_rfl hd hn hr (by simpa using hmod)

/-- Square-remainder compositeness criterion (`2 ∣ t`): if `2 ∣ t`, `t ≥ 2`, `d ≥ 2`, `n ≥ 2 * d`,
and `n ^ t % d = r ^ 2` with `r ^ 2 < d`, then `n ^ t / d` is composite. -/
theorem isComposite_pow_div_of_sq_mod {t d n r : ℕ} (ht2 : 2 ∣ t) (ht : 2 ≤ t) (hd : 2 ≤ d)
    (hn : 2 * d ≤ n) (hr : r ^ 2 < d) (hmod : n ^ t % d = r ^ 2) :
    IsComposite (n ^ t / d) := by
  rcases ht2 with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  exact isComposite_pow_div_of_modEq_pow_dvd le_rfl hk hd hn hr hmod

/-- Cube-remainder compositeness criterion (`3 ∣ t`): if `3 ∣ t`, `t ≥ 3`, `d ≥ 2`, `n ≥ 2 * d`,
and `n ^ t % d = r ^ 3` with `r ^ 3 < d`, then `n ^ t / d` is composite. -/
theorem isComposite_pow_div_of_cube_mod {t d n r : ℕ} (ht3 : 3 ∣ t) (ht : 3 ≤ t) (hd : 2 ≤ d)
    (hn : 2 * d ≤ n) (hr : r ^ 3 < d) (hmod : n ^ t % d = r ^ 3) :
    IsComposite (n ^ t / d) := by
  rcases ht3 with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  exact isComposite_pow_div_of_modEq_pow_dvd (by decide) hk hd hn hr hmod

/-- Divisor compositeness criterion for `n ^ t / d`: if `p > 1` divides `n ^ t / d` and
`n ≥ max (2 * d) (p + 1)` with `t ≥ 2`, `d ≥ 1`, then `n ^ t / d` is composite. -/
theorem isComposite_pow_div_of_dvd_mod {t d n p : ℕ} (ht : 2 ≤ t) (hd : 1 ≤ d) (hp : 1 < p)
    (hn : max (2 * d) (p + 1) ≤ n) (hdvd : p ∣ n ^ t / d) :
    IsComposite (n ^ t / d) := by
  have hn2d : 2 * d ≤ n := le_trans (le_max_left _ _) hn
  have hnp : p + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hlt : p < n ^ t / d := by
    change p + 1 ≤ n ^ t / d
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hpow : n ^ 2 ≤ n ^ t := Nat.pow_le_pow_right (by omega) ht
    have h2 : (p + 1) * d ≤ n * n := by nlinarith
    nlinarith [sq n]
  exact isComposite_of_dvd_of_lt hp hlt hdvd

end Nat

namespace Int

/-- Signed integer power-remainder compositeness criterion: if `e ≥ 2`, `k ≥ 1`, `d ≥ 2`,
`n ≥ 2 * d`, and `(n : ℤ) ^ (e * k) % (d : ℤ) = r ^ e` with `0 ≤ r ^ e < d` (allowing negative `r`
for even `e`), then `n ^ (e * k) / d` is composite. -/
theorem isComposite_pow_ediv_of_modEq_pow {e k d n : ℕ} {r : ℤ} (he : 2 ≤ e)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hn : 2 * d ≤ n) (hr0 : 0 ≤ r ^ e) (hrd : r ^ e < (d : ℤ))
    (hmod : (n : ℤ) ^ (e * k) % (d : ℤ) = r ^ e) :
    PaperLib.Nat.IsComposite (n ^ (e * k) / d) := by
  set m : ℕ := r.natAbs
  have hm_eq : (m : ℤ) ^ e = r ^ e := by
    rcases Nat.even_or_odd e with ⟨s, hs⟩ | hodd
    · have hm2 : (m : ℤ) ^ 2 = r ^ 2 := by simp [m, sq_abs]
      calc (m : ℤ) ^ e = ((m : ℤ) ^ 2) ^ s := by rw [show e = 2 * s by omega, pow_mul]
        _ = (r ^ 2) ^ s := by rw [hm2]
        _ = r ^ e := by rw [← pow_mul, show e = 2 * s by omega]
    · have hrnn : 0 ≤ r := by
        by_contra hlt
        have hneg : r ^ e < 0 := hodd.pow_neg (by omega)
        linarith
      dsimp only [m]
      rw [Int.natAbs_of_nonneg hrnn]
  have hr_nat : m ^ e < d := by
    have hltZ : ((m ^ e : ℕ) : ℤ) < (d : ℤ) := by
      push_cast
      rwa [hm_eq]
    exact Int.ofNat_lt.mp hltZ
  have hmod_nat : n ^ (e * k) % d = m ^ e := by
    have hZ : ((n ^ (e * k) % d : ℕ) : ℤ) = ((m ^ e : ℕ) : ℤ) := by
      push_cast
      simpa [hm_eq] using hmod
    exact Int.ofNat.inj hZ
  exact PaperLib.Nat.isComposite_pow_div_of_modEq_pow_dvd he hk hd hn hr_nat hmod_nat

end Int

namespace Nat

/-- Exponent-divisibility inheritance for eventual prime-freeness:
if `s ∣ t` with `t ≥ 1` and `n ↦ n ^ s / d` is eventually prime-free, then
`n ↦ n ^ t / d` is also eventually prime-free. -/
theorem IsEventuallyPrimeFree.of_pow_div_dvd {s t d : ℕ} (ht : 1 ≤ t) (hdvd : s ∣ t)
    (h : IsEventuallyPrimeFree (fun n ↦ n ^ s / d)) :
    IsEventuallyPrimeFree (fun n ↦ n ^ t / d) := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  obtain ⟨n₀, _, hn₀⟩ := h
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn_n₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hpow_ge : n ≤ n ^ k := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right h1 hk
  have heq : n ^ (s * k) / d = (n ^ k) ^ s / d := by
    rw [mul_comm s k, pow_mul]
  change IsComposite (n ^ (s * k) / d)
  rw [heq]
  exact hn₀ (n ^ k) (le_trans hn_n₀ hpow_ge)

/-- Exponent-divisibility inheritance formulated via finiteness of prime values. -/
theorem finite_prime_pow_div_of_dvd {s t d : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (hdvd : s ∣ t) (h : {n : ℕ | (n ^ s / d).Prime}.Finite) :
    {n : ℕ | (n ^ t / d).Prime}.Finite := by
  have hepf : IsEventuallyPrimeFree (fun n ↦ n ^ s / d) :=
    (isEventuallyPrimeFree_pow_div_iff_finite_prime hs hd).mpr h
  exact (hepf.of_pow_div_dvd ht hdvd).finite_prime

/-! ### 4. Structurally Recursive `fastPowMod`-Based Residue-Class Certificate Engine -/

/-- Fuel-bounded structurally recursive binary-search integer square root `isqrtFuel fuel x lo hi`.
Runs in `O(min fuel (log (hi - lo)))` steps and unfolds directly in the Lean kernel under
`decide`. -/
@[expose] def isqrtFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, x, lo, hi =>
      if hi ≤ lo + 1 then lo
      else if ((lo + hi) / 2) * ((lo + hi) / 2) ≤ x then isqrtFuel fuel x ((lo + hi) / 2) hi
      else isqrtFuel fuel x lo ((lo + hi) / 2)

/-- Floor integer square root `⌊√x⌋` computed via `O(log x)` structurally recursive binary search
(`≤ 32` bisection steps for all `x < 2 ^ 32`, falling back to `x + 1` above `2 ^ 32`). -/
@[expose] def isqrt (x : ℕ) : ℕ :=
  if x < 4294967296 then isqrtFuel 32 x 0 (x + 1)
  else isqrtFuel (x + 1) x 0 (x + 1)

private lemma isqrtFuel_spec (fuel x lo hi : ℕ) (hfuel : hi - lo ≤ 2 ^ fuel)
    (hlo : lo ^ 2 ≤ x) (hhi : x < hi ^ 2) (hle : lo < hi) :
    (isqrtFuel fuel x lo hi) ^ 2 ≤ x ∧ x < (isqrtFuel fuel x lo hi + 1) ^ 2 := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold isqrtFuel
    have _h1 : 2 ^ 0 = 1 := rfl
    have hhi_eq : hi = lo + 1 := by omega
    refine ⟨hlo, ?_⟩
    rwa [← hhi_eq]
  | succ fuel ih =>
    unfold isqrtFuel
    have _hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    split_ifs with hstop hmid
    · refine ⟨hlo, ?_⟩
      have hhi_eq : hi = lo + 1 := by omega
      rwa [← hhi_eq]
    · have hmid_hi : (lo + hi) / 2 < hi := by omega
      have hm2 : ((lo + hi) / 2) ^ 2 ≤ x := by simpa [sq] using hmid
      exact ih ((lo + hi) / 2) hi (by omega) hm2 hhi hmid_hi
    · have hlo_mid : lo < (lo + hi) / 2 := by omega
      have hm2 : x < ((lo + hi) / 2) ^ 2 := by
        have hsq : ((lo + hi) / 2) ^ 2 = ((lo + hi) / 2) * ((lo + hi) / 2) := sq _
        omega
      exact ih lo ((lo + hi) / 2) (by omega) hlo hm2 hlo_mid

private lemma lt_two_pow_self_succ (n : ℕ) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have _hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega

/-- Decidable `O(log x)` test checking whether `x : ℕ` is a perfect square. -/
@[expose] def isSquareBool (x : ℕ) : Bool :=
  let s := isqrt x
  s * s == x

/-- Correctness of `PaperLib.Nat.isSquareBool`. -/
theorem isSquareBool_eq_true_iff {x : ℕ} :
    isSquareBool x = true ↔ ∃ r : ℕ, r ^ 2 = x := by
  have hspec : (isqrt x) ^ 2 ≤ x ∧ x < (isqrt x + 1) ^ 2 := by
    have hhi : x < (x + 1) ^ 2 := by
      have _hpow : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
      nlinarith
    unfold isqrt
    split_ifs with hlt
    · exact isqrtFuel_spec 32 x 0 (x + 1) (by omega) (by simp) hhi (by omega)
    · exact isqrtFuel_spec (x + 1) x 0 (x + 1)
        (by simpa using lt_two_pow_self_succ x) (by simp) hhi (by omega)
  simp only [isSquareBool, beq_iff_eq]
  constructor
  · intro h
    exact ⟨isqrt x, by simpa [sq] using h⟩
  · rintro ⟨r, rfl⟩
    have hle : isqrt (r ^ 2) ≤ r := by
      by_contra hgt
      have h1 : (r + 1) ^ 2 ≤ (isqrt (r ^ 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hrlt : r ^ 2 < (r + 1) ^ 2 := by
        have hpow : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
        omega
      omega
    have hge : r ≤ isqrt (r ^ 2) := by
      by_contra hlt
      have h1 : (isqrt (r ^ 2) + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have heq : isqrt (r ^ 2) = r := by omega
    rw [heq, sq]

/-- Fuel-bounded structurally recursive integer cube root `cbrtFuel fuel x lo hi`. -/
@[expose] def cbrtFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, x, lo, hi =>
      if hi ≤ lo + 1 then lo
      else if ((lo + hi) / 2) * ((lo + hi) / 2) * ((lo + hi) / 2) ≤ x then
        cbrtFuel fuel x ((lo + hi) / 2) hi
      else cbrtFuel fuel x lo ((lo + hi) / 2)

/-- Floor integer cube root `⌊x ^ (1/3)⌋` computed via `O(log x)` structurally recursive binary
search (`≤ 32` bisection steps for all `x < 2 ^ 32`). -/
@[expose] def cbrt (x : ℕ) : ℕ :=
  if x < 4294967296 then cbrtFuel 32 x 0 (x + 1)
  else cbrtFuel (x + 1) x 0 (x + 1)

private lemma cbrtFuel_spec (fuel x lo hi : ℕ) (hfuel : hi - lo ≤ 2 ^ fuel)
    (hlo : lo ^ 3 ≤ x) (hhi : x < hi ^ 3) (hle : lo < hi) :
    (cbrtFuel fuel x lo hi) ^ 3 ≤ x ∧ x < (cbrtFuel fuel x lo hi + 1) ^ 3 := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold cbrtFuel
    have _h1 : 2 ^ 0 = 1 := rfl
    have hhi_eq : hi = lo + 1 := by omega
    refine ⟨hlo, ?_⟩
    rwa [← hhi_eq]
  | succ fuel ih =>
    unfold cbrtFuel
    have _hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    split_ifs with hstop hmid
    · refine ⟨hlo, ?_⟩
      have hhi_eq : hi = lo + 1 := by omega
      rwa [← hhi_eq]
    · have hmid_hi : (lo + hi) / 2 < hi := by omega
      have hm3 : ((lo + hi) / 2) ^ 3 ≤ x := by simpa [pow_succ, mul_assoc] using hmid
      exact ih ((lo + hi) / 2) hi (by omega) hm3 hhi hmid_hi
    · have hlo_mid : lo < (lo + hi) / 2 := by omega
      have hm3 : x < ((lo + hi) / 2) ^ 3 := by
        have hcb : ((lo + hi) / 2) ^ 3 =
            ((lo + hi) / 2) * ((lo + hi) / 2) * ((lo + hi) / 2) := by ring
        omega
      exact ih lo ((lo + hi) / 2) (by omega) hlo hm3 hlo_mid

/-- Decidable `O(log x)` test checking whether `x : ℕ` is a perfect cube. -/
@[expose] def isCubeBool (x : ℕ) : Bool :=
  let c := cbrt x
  c * c * c == x

/-- Correctness of `PaperLib.Nat.isCubeBool`. -/
theorem isCubeBool_eq_true_iff {x : ℕ} :
    isCubeBool x = true ↔ ∃ r : ℕ, r ^ 3 = x := by
  have hspec : (cbrt x) ^ 3 ≤ x ∧ x < (cbrt x + 1) ^ 3 := by
    have hhi : x < (x + 1) ^ 3 := by
      have _hpow : (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 := by ring
      nlinarith [sq x]
    unfold cbrt
    split_ifs with hlt
    · exact cbrtFuel_spec 32 x 0 (x + 1) (by omega) (by simp) hhi (by omega)
    · exact cbrtFuel_spec (x + 1) x 0 (x + 1)
        (by simpa using lt_two_pow_self_succ x) (by simp) hhi (by omega)
  simp only [isCubeBool, beq_iff_eq]
  constructor
  · intro h
    exact ⟨cbrt x, by simpa [pow_succ, mul_assoc] using h⟩
  · rintro ⟨r, rfl⟩
    have hle : cbrt (r ^ 3) ≤ r := by
      by_contra hgt
      have h1 : (r + 1) ^ 3 ≤ (cbrt (r ^ 3)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hrlt : r ^ 3 < (r + 1) ^ 3 := by
        have hpow : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
        omega
      omega
    have hge : r ≤ cbrt (r ^ 3) := by
      by_contra hlt
      have h1 : (cbrt (r ^ 3) + 1) ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have heq : cbrt (r ^ 3) = r := by omega
    rw [heq]
    ring

/-- Fast residue-class compositeness certificate check at residue `r`:
accepts if `t` is even and `r ^ t % d` is a square, or `3 ∣ t` and `r ^ t % d` is a cube, or some
prime `p ∈ primes` with `1 < p` and `p ∣ M` divides `(r ^ t % (d * M)) / d`. -/
@[expose] def checkPowDivResidue (t d M : ℕ) (primes : List ℕ) (r : ℕ) : Bool :=
  (decide (t % 2 = 0) && isSquareBool (fastPowMod r t d)) ||
    (decide (t % 3 = 0) && isCubeBool (fastPowMod r t d)) ||
    (let q := fastPowMod r t (d * M) / d;
      primes.any fun p ↦ decide (1 < p) && decide (M % p = 0) && decide (q % p = 0))

/-- Evaluates `checkPowDivResidue t d M primes` over the residue range `[lo, lo + len)` by direct
structural recursion on `len` (zero intermediate list allocation). -/
@[expose] def checkPowDivRange (t d M : ℕ) (primes : List ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
      checkPowDivResidue t d M primes lo && checkPowDivRange t d M primes (lo + 1) len

/-- Correctness of `PaperLib.Nat.checkPowDivRange`: if `true`, every integer `r ∈ [lo, lo + len)`
passes. -/
theorem checkPowDivRange_spec {t d M lo len : ℕ} {primes : List ℕ}
    (h : checkPowDivRange t d M primes lo len = true) :
    ∀ r : ℕ, lo ≤ r → r < lo + len → checkPowDivResidue t d M primes r = true := by
  induction len generalizing lo with
  | zero =>
    intro r hlo hhi
    omega
  | succ len ih =>
    simp only [checkPowDivRange, Bool.and_eq_true] at h
    intro r hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact h.1
    · exact ih h.2 r (by omega) (by omega)

private lemma checkPowDivResidue_sound {t d M r : ℕ} {primes : List ℕ}
    (hchk : checkPowDivResidue t d M primes r = true) :
    (t % 2 = 0 ∧ ∃ s : ℕ, r ^ t % d = s ^ 2) ∨
      (t % 3 = 0 ∧ ∃ c : ℕ, r ^ t % d = c ^ 3) ∨
      ∃ p ∈ primes, 1 < p ∧ p ∣ M ∧ p ∣ (r ^ t % (d * M)) / d := by
  simp only [checkPowDivResidue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (⟨h2, hsq⟩ | ⟨h3, hcu⟩) | hany
  · left
    refine ⟨h2, ?_⟩
    obtain ⟨s, hs⟩ := isSquareBool_eq_true_iff.mp hsq
    rw [fastPowMod_eq_pow_mod] at hs
    exact ⟨s, hs.symm⟩
  · right; left
    refine ⟨h3, ?_⟩
    obtain ⟨c, hc⟩ := isCubeBool_eq_true_iff.mp hcu
    rw [fastPowMod_eq_pow_mod] at hc
    exact ⟨c, hc.symm⟩
  · right; right
    rw [List.any_eq_true] at hany
    rcases hany with ⟨p, hp_mem, hp_cond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
    rcases hp_cond with ⟨⟨hp1, hMp⟩, hqp⟩
    refine ⟨p, hp_mem, hp1, Nat.dvd_of_mod_eq_zero hMp, ?_⟩
    rw [fastPowMod_eq_pow_mod] at hqp
    exact Nat.dvd_of_mod_eq_zero hqp

/-- **Certified Residue-Class Reduction (Chunked Form)**:
if `t ≥ 2`, `d ≥ 2`, `HasPowModPeriod t (d * M) B`, and every residue `r < B` passes
`checkPowDivResidue t d M primes r`, then `n ↦ n ^ t / d` is eventually prime-free. -/
theorem isEventuallyPrimeFree_pow_div_of_all_residues {t d M B : ℕ} {primes : List ℕ}
    (ht : 2 ≤ t) (hd : 2 ≤ d) (hper : HasPowModPeriod t (d * M) B)
    (hchk : ∀ r : ℕ, r < B → checkPowDivResidue t d M primes r = true) :
    IsEventuallyPrimeFree (fun n ↦ n ^ t / d) := by
  have hd0 : 0 < d := by omega
  have hper_d : HasPowModPeriod t d B := hasPowModPeriod_of_dvd_right (dvd_mul_right d M) hper
  set Pmax : ℕ := primes.foldr max 0
  have hp_le_Pmax : ∀ p ∈ primes, p ≤ Pmax := by
    intro p hp
    clear hchk hper hper_d
    induction primes with
    | nil => simp at hp
    | cons a l ih =>
      simp only [List.mem_cons] at hp
      change p ≤ max a (l.foldr max 0)
      rcases hp with rfl | hp
      · exact le_max_left _ _
      · exact le_trans (ih hp) (le_max_right _ _)
  refine ⟨max (2 * d) (Pmax + 1), by omega, fun n hn ↦ ?_⟩
  have hn2d : 2 * d ≤ n := le_trans (le_max_left _ _) hn
  have hmod_r : n % B < B := Nat.mod_lt n hper.pos
  rcases checkPowDivResidue_sound (hchk (n % B) hmod_r) with
      ⟨ht2, s, hs⟩ | ⟨ht3, c, hc⟩ | ⟨p, hp_mem, hp1, hpM, hpdvd⟩
  · have hmod_n : n ^ t % d = s ^ 2 := by
      rw [hper_d.pow_mod_eq_mod n, hs]
    have hlt_s : s ^ 2 < d := by
      rw [← hs]
      exact Nat.mod_lt _ hd0
    exact isComposite_pow_div_of_sq_mod (Nat.dvd_of_mod_eq_zero ht2) ht hd hn2d hlt_s hmod_n
  · have ht3_dvd : 3 ∣ t := Nat.dvd_of_mod_eq_zero ht3
    have ht3_le : 3 ≤ t := Nat.le_of_dvd (by omega) ht3_dvd
    have hmod_n : n ^ t % d = c ^ 3 := by
      rw [hper_d.pow_mod_eq_mod n, hc]
    have hlt_c : c ^ 3 < d := by
      rw [← hc]
      exact Nat.mod_lt _ hd0
    exact isComposite_pow_div_of_cube_mod ht3_dvd ht3_le hd hn2d hlt_c hmod_n
  · have hper_dp : HasPowModPeriod t (d * p) B :=
      hasPowModPeriod_of_dvd_right (mul_dvd_mul_left d hpM) hper
    have hdvd_r : p ∣ (n % B) ^ t / d := by
      have hpM_dvd : d * p ∣ d * M := mul_dvd_mul_left d hpM
      have h1 : (n % B) ^ t / d % p = (n % B) ^ t % (d * p) / d :=
        div_mod_eq_mod_mul_div _ d p
      have h2 : ((n % B) ^ t % (d * M)) / d % p = ((n % B) ^ t % (d * M)) % (d * p) / d :=
        div_mod_eq_mod_mul_div _ d p
      have h3 : ((n % B) ^ t % (d * M)) % (d * p) = (n % B) ^ t % (d * p) :=
        Nat.mod_mod_of_dvd _ hpM_dvd
      rw [Nat.dvd_iff_mod_eq_zero, h1, ← h3, ← h2, ← Nat.dvd_iff_mod_eq_zero]
      exact hpdvd
    have hdvd_n : p ∣ n ^ t / d := (hper_dp.dvd_pow_div_iff n).mpr hdvd_r
    have hp_le : p ≤ Pmax := hp_le_Pmax p hp_mem
    have hnp : max (2 * d) (p + 1) ≤ n := by
      have hnP : Pmax + 1 ≤ n := le_trans (le_max_right _ _) hn
      exact max_le hn2d (by omega)
    exact isComposite_pow_div_of_dvd_mod ht (by omega) hp1 hnp hdvd_n

/-- **Single-Call Certified Residue-Class Reduction**:
checks both `checkPowModPeriod t (d * M) B = true` and
`checkPowDivRange t d M primes 0 B = true`. -/
theorem isEventuallyPrimeFree_pow_div_of_cert {t d M B : ℕ} {primes : List ℕ}
    (ht : 2 ≤ t) (hd : 2 ≤ d)
    (hper : checkPowModPeriod t (d * M) B = true)
    (hchk : checkPowDivRange t d M primes 0 B = true) :
    IsEventuallyPrimeFree (fun n ↦ n ^ t / d) :=
  isEventuallyPrimeFree_pow_div_of_all_residues ht hd
    (hasPowModPeriod_of_checkPowModPeriod hper)
    (fun r hr ↦ checkPowDivRange_spec hchk r (Nat.zero_le r) (by omega))

/-- Witness exercising square + cube branches (`r ^ 6 % 56 ∈ {0, 1, 8 = 2^3, 49 = 7^2}`). -/
theorem isEventuallyPrimeFree_pow_six_div_56 :
    IsEventuallyPrimeFree (fun n ↦ n ^ 6 / 56) :=
  isEventuallyPrimeFree_pow_div_of_cert (M := 1) (B := 28) (primes := [])
    (by decide) (by decide) (by decide) (by decide)

/-- Witness exercising mixed square + prime-divisor (`2` and `3`) branches at `(18, 252)`. -/
theorem isEventuallyPrimeFree_pow_18_div_252 :
    IsEventuallyPrimeFree (fun n ↦ n ^ 18 / 252) :=
  isEventuallyPrimeFree_pow_div_of_cert (M := 6) (B := 84) (primes := [2, 3])
    (by decide) (by decide) (by decide) (by decide)

end Nat

end PaperLib
