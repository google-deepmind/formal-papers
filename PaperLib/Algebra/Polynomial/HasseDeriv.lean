module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Hasse--Schmidt Monomial Power Rules and Characteristic-`p` Leibniz Identities

This module develops polynomial Hasse--Schmidt higher-derivation identities over arbitrary
commutative semirings and in prime characteristic `p`, complementing
`TauCeti.Algebra.Polynomial.HasseDeriv` and `TauCeti.Algebra.Polynomial.PowChar`:

1. Monomial differentiation `hasseDeriv r (X ^ m) = C (m.choose r) * X ^ (m - r)`, the
   second-order product rule `hasseDeriv 2 (f * g)`, and first- and second-order power rules
   `hasseDeriv 1 (f ^ m)` and `hasseDeriv 2 (f ^ m)` on `R[X]` over any semiring or commutative
   semiring `R`.
2. Lucas binomial congruences modulo `p`, Hasse--Schmidt differentiation of `p`-expanded
   polynomials, `p ^ s`-power vanishing for `¬ p ^ s ∣ r`, Frobenius-semilinearity
   `hasseDeriv (p ^ s * k) (f ^ p ^ s) = (hasseDeriv k f) ^ p ^ s`, and the characteristic-`p`
   Hasse--Schmidt `p ^ e`-power Leibniz expansion on `R[X]`.

## Main declarations

* `Polynomial.hasseDeriv_X_pow`, `Polynomial.hasseDeriv_two_mul`,
  `Polynomial.hasseDeriv_one_pow`, `Polynomial.hasseDeriv_two_pow`: monomial differentiation and
  first- and second-order product and power formulas for `Polynomial.hasseDeriv`.
* `Polynomial.natCast_choose_mul_eq_zero_of_not_dvd`,
  `Polynomial.hasseDeriv_expand_eq_zero_of_not_dvd`, `Polynomial.hasseDeriv_mul_expand`: Lucas
  vanishing and `p`-expansion commutation laws for `Polynomial.hasseDeriv` in characteristic `p`.
* `Polynomial.hasseDeriv_pow_char_eq_zero_of_not_dvd`, `Polynomial.hasseDeriv_mul_pow_char`,
  `Polynomial.hasseDeriv_pow_char_pow_eq_zero_of_not_dvd`, `Polynomial.hasseDeriv_mul_pow_char_pow`:
  Frobenius vanishing and `p ^ s`-power commutation identities for `Polynomial.hasseDeriv`.
* `Polynomial.hasseDeriv_mul_pow_char_pow_general`, `Polynomial.hasseDeriv_mul_pow_char_pow_of_lt`,
  `Polynomial.hasseDeriv_pow_char_pow_mul_of_lt`: characteristic-`p` `p ^ e`-power Leibniz
  expansion and sub-Frobenius linearity.

## References

* Guanzhong Li, Lvzhou Li, *Unbounded quantum-classical separation in sample complexity for
  sphere center finding*, arXiv:2401.14932 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Over any semiring `R`, the `r`-th Hasse--Schmidt derivative of `X ^ m ∈ R[X]` equals
`C (m.choose r) * X ^ (m - r)`. -/
@[simp]
theorem hasseDeriv_X_pow (r m : ℕ) :
    hasseDeriv r ((X : R[X]) ^ m) = C (m.choose r : R) * X ^ (m - r) := by
  rw [← one_mul ((X : R[X]) ^ m), ← C_1, C_mul_X_pow_eq_monomial, hasseDeriv_monomial,
    mul_one, ← C_mul_X_pow_eq_monomial]

/-- Second-order Hasse--Schmidt product rule on `R[X]` over any semiring `R`:
`D^(2)(f * g) = D^(2)(f) * g + D^(1)(f) * D^(1)(g) + f * D^(2)(g)`. -/
theorem hasseDeriv_two_mul (f g : R[X]) :
    hasseDeriv 2 (f * g) =
      hasseDeriv 2 f * g + hasseDeriv 1 f * hasseDeriv 1 g + f * hasseDeriv 2 g := by
  have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hasseDeriv_mul, hant, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [hasseDeriv_zero']
  abel

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- First-order Hasse--Schmidt power rule on `R[X]` over any commutative semiring `R`:
`D^(1)(f ^ m) = m * f ^ (m - 1) * D^(1)(f)`. -/
theorem hasseDeriv_one_pow (f : R[X]) (m : ℕ) :
    hasseDeriv 1 (f ^ m) = (m : R[X]) * f ^ (m - 1) * hasseDeriv 1 f := by
  rw [hasseDeriv_one', hasseDeriv_one', derivative_pow, C_eq_natCast]

/-- Second-order Hasse--Schmidt power rule on `R[X]` over any commutative semiring `R`:
`D^(2)(f ^ m) = m.choose 2 * f ^ (m - 2) * (D^(1)(f)) ^ 2 + m * f ^ (m - 1) * D^(2)(f)`. -/
theorem hasseDeriv_two_pow (f : R[X]) (m : ℕ) :
    hasseDeriv 2 (f ^ m) =
      (m.choose 2 : R[X]) * f ^ (m - 2) * (hasseDeriv 1 f) ^ 2 +
        (m : R[X]) * f ^ (m - 1) * hasseDeriv 2 f := by
  induction m with
  | zero => simp [hasseDeriv_apply_one 2 (by decide)]
  | succ m ih =>
    rcases m with _ | _ | m
    · simp
    · rw [sq, hasseDeriv_two_mul]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
        Nat.add_sub_cancel]
      ring
    · rw [pow_succ f (m + 2), hasseDeriv_two_mul, ih, hasseDeriv_one_pow,
        Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right, (rfl : m + 2 - 2 = m),
        (rfl : m + 2 - 1 = m + 1), (rfl : m + 2 + 1 - 2 = m + 1),
        (rfl : m + 2 + 1 - 1 = m + 2), pow_succ f (m + 1), pow_succ f m]
      push_cast
      ring

end CommSemiring

section CharP

variable {R : Type*} [CommSemiring R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- Over a commutative semiring `R` of prime characteristic `p`, if `¬ p ∣ r`, then
`((p * m).choose r : R) = 0` for every `m : ℕ`. -/
theorem natCast_choose_mul_eq_zero_of_not_dvd {m r : ℕ} (hr : ¬ p ∣ r) :
    (((p * m).choose r : ℕ) : R) = 0 := by
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * m) (k := r) (p := p)
  have h0 : (0 : ℕ).choose (r % p) = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hr))
  rw [Nat.mul_mod_right p m, h0, zero_mul] at hmod
  simpa using CharP.natCast_eq_natCast' R p hmod

/-- Over a commutative semiring `R` of prime characteristic `p`, if `¬ p ∣ r`, the `r`-th
Hasse--Schmidt derivative annihilates `expand R p f` for every `f : R[X]`. -/
theorem hasseDeriv_expand_eq_zero_of_not_dvd (f : R[X]) {r : ℕ} (hr : ¬ p ∣ r) :
    hasseDeriv r (expand R p f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial m a =>
    rw [expand_monomial, hasseDeriv_monomial, mul_comm m p,
      natCast_choose_mul_eq_zero_of_not_dvd hr, zero_mul, monomial_zero_right]

/-- Over a commutative semiring `R` of prime characteristic `p`,
`hasseDeriv (p * k) (expand R p f) = expand R p (hasseDeriv k f)` for all `f : R[X]` and `k : ℕ`. -/
@[simp]
theorem hasseDeriv_mul_expand (f : R[X]) (k : ℕ) :
    hasseDeriv (p * k) (expand R p f) = expand R p (hasseDeriv k f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial m a =>
    rw [expand_monomial, hasseDeriv_monomial, hasseDeriv_monomial, expand_monomial,
      mul_comm m p, ← Nat.mul_sub_left_distrib, mul_comm p (m - k),
      CharP.natCast_eq_natCast' R p Choose.choose_mul_mul_modEq_choose_nat]

/-- Over a commutative semiring `R` of prime characteristic `p`, if `¬ p ∣ r`, then
`hasseDeriv r (f ^ p) = 0` for every `f : R[X]`. -/
theorem hasseDeriv_pow_char_eq_zero_of_not_dvd (f : R[X]) {r : ℕ} (hr : ¬ p ∣ r) :
    hasseDeriv r (f ^ p) = 0 := by
  have : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  rw [← map_frobenius_expand p f, hasseDeriv_map, hasseDeriv_expand_eq_zero_of_not_dvd f hr,
    Polynomial.map_zero]

/-- Over a commutative semiring `R` of prime characteristic `p`,
`hasseDeriv (p * k) (f ^ p) = (hasseDeriv k f) ^ p` for every `f : R[X]` and `k : ℕ`. -/
@[simp]
theorem hasseDeriv_mul_pow_char (f : R[X]) (k : ℕ) :
    hasseDeriv (p * k) (f ^ p) = (hasseDeriv k f) ^ p := by
  have : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  rw [← map_frobenius_expand p f, hasseDeriv_map, hasseDeriv_mul_expand, map_frobenius_expand]

/-- Over a commutative semiring `R` of prime characteristic `p`, if `¬ p ^ s ∣ r`, then
`hasseDeriv r (f ^ p ^ s) = 0` for every `f : R[X]`. -/
theorem hasseDeriv_pow_char_pow_eq_zero_of_not_dvd (f : R[X]) {s r : ℕ} (hr : ¬ p ^ s ∣ r) :
    hasseDeriv r (f ^ (p ^ s)) = 0 := by
  induction s generalizing r with
  | zero => simp at hr
  | succ s ih =>
    rw [pow_succ, pow_mul]
    by_cases hpr : p ∣ r
    · rcases hpr with ⟨k, rfl⟩
      have hndvd : ¬ p ^ s ∣ k := fun hdiv ↦ hr (pow_succ' p s ▸ mul_dvd_mul_left p hdiv)
      rw [hasseDeriv_mul_pow_char, ih hndvd, zero_pow (Fact.out : p.Prime).ne_zero]
    · exact hasseDeriv_pow_char_eq_zero_of_not_dvd (f ^ p ^ s) hpr

/-- Over a commutative semiring `R` of prime characteristic `p`,
`hasseDeriv (p ^ s * k) (f ^ p ^ s) = (hasseDeriv k f) ^ p ^ s` for all `f : R[X]` and `s k : ℕ`. -/
@[simp]
theorem hasseDeriv_mul_pow_char_pow (f : R[X]) (s k : ℕ) :
    hasseDeriv (p ^ s * k) (f ^ (p ^ s)) = (hasseDeriv k f) ^ (p ^ s) := by
  induction s generalizing k with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, pow_mul' f, hasseDeriv_mul_pow_char, ih, ← pow_mul']

/-- Characteristic-`p` Hasse--Schmidt `p ^ e`-power Leibniz expansion on `R[X]`:
`hasseDeriv k (f * g ^ p ^ e) =
  ∑ j ∈ range (k / p ^ e + 1), hasseDeriv (k - j * p ^ e) f * (hasseDeriv j g) ^ p ^ e`. -/
theorem hasseDeriv_mul_pow_char_pow_general (f g : R[X]) (e k : ℕ) :
    hasseDeriv k (f * g ^ (p ^ e)) =
      ∑ j ∈ Finset.range (k / p ^ e + 1),
        hasseDeriv (k - j * p ^ e) f * (hasseDeriv j g) ^ (p ^ e) := by
  have hp_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let emb : ℕ ↪ ℕ × ℕ :=
    ⟨fun j ↦ (k - j * p ^ e, j * p ^ e),
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hp_pos (congr_arg Prod.snd h) :
        Function.Injective _)⟩
  have hemb (j : ℕ) : emb j = (k - j * p ^ e, j * p ^ e) := rfl
  rw [hasseDeriv_mul, ← Finset.sum_subset (s₁ := (Finset.range (k / p ^ e + 1)).map emb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hemb, mul_comm j (p ^ e), hasseDeriv_mul_pow_char_pow, mul_comm (p ^ e) j]
  · intro ab hab
    rcases Finset.mem_map.mp hab with ⟨j, hj, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp_pos] at hj
    rw [Finset.mem_antidiagonal, hemb]
    omega
  · intro ab hab hnotmem
    by_cases hdvd : p ^ e ∣ ab.2
    · rcases hdvd with ⟨j, hj⟩
      rw [mul_comm] at hj
      exfalso
      apply hnotmem
      rw [Finset.mem_map]
      rw [Finset.mem_antidiagonal] at hab
      refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp_pos]
        omega
      · rw [hemb]
        ext <;> omega
    · rw [hasseDeriv_pow_char_pow_eq_zero_of_not_dvd g hdvd, mul_zero]

/-- Over a commutative semiring `R` of prime characteristic `p`,
`hasseDeriv k (f * g ^ p ^ e) = hasseDeriv k f * g ^ p ^ e` whenever `k < p ^ e`. -/
theorem hasseDeriv_mul_pow_char_pow_of_lt (f g : R[X]) {e k : ℕ} (hk : k < p ^ e) :
    hasseDeriv k (f * g ^ (p ^ e)) = hasseDeriv k f * g ^ (p ^ e) := by
  rw [hasseDeriv_mul_pow_char_pow_general, Nat.div_eq_zero_iff.mpr (Or.inr hk)]
  simp

/-- Over a commutative semiring `R` of prime characteristic `p`,
`hasseDeriv r (a ^ p ^ s * f) = a ^ p ^ s * hasseDeriv r f` whenever `r < p ^ s`. -/
theorem hasseDeriv_pow_char_pow_mul_of_lt (a f : R[X]) {s r : ℕ} (hr : r < p ^ s) :
    hasseDeriv r (a ^ (p ^ s) * f) = a ^ (p ^ s) * hasseDeriv r f := by
  rw [mul_comm, hasseDeriv_mul_pow_char_pow_of_lt f a hr, mul_comm]

end CharP

end Polynomial
