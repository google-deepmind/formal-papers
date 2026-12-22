module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

/-!
# The Ramanujan–Nagell Theorem and Triangular Mersenne Numbers

This module gives an unconditional proof of the **Ramanujan–Nagell theorem**: the only solutions
to $2^n - 7 = x^2$ in natural numbers $n \in \mathbb{N}$ and integers $x \in \mathbb{Z}$ are
$(n, |x|) \in \{(3, 1), (4, 3), (5, 5), (7, 11), (15, 181)\}$.

The proof follows Nagell's (1948) $7$-adic method:
1. Small exponents $n \le 4$ are checked directly and even exponents $n = 2k \ge 6$ factor in
   $\mathbb{Z}$ as $(2^k - x)(2^k + x) = 7$, which is impossible for $2^k \ge 8$.
2. For odd $n \ge 5$, write $M = n - 2 \ge 3$ (odd) and factor $\frac{x^2 + 7}{4} = 2^M$ inside the
   ring of integers $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})} \cong \mathbb{Z}[\frac{1 + \sqrt{-7}}{2}]$
   (`QuadraticAlgebra ℤ (-2) 1`), which is a UFD by Minkowski's class-number-one certificate
   (`QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine`) with unit group
   $\{\pm 1\}$. Coprime factorization and reduction modulo $\omega^2$ yield
   $\omega^M - \bar{\omega}^M = -(2\omega - 1)$.
3. Expanding $(1 + \sqrt{-7})^M - (1 - \sqrt{-7})^M = -2^M \sqrt{-7}$ gives the integer binomial
   identity $\sum_{j=0}^{(M-1)/2} \binom{M}{2j+1}(-7)^j = -2^{M-1}$. Modulo $7$, this forces
   $M \equiv M_0 \pmod{42}$ for a unique $M_0 \in \{3, 5, 13\}$, and a $7$-adic valuation
   comparison modulo $7^{v_7(M - M_0) + 1}$ using Vandermonde's identity forces $M = M_0$.
4. Completing the square $8(2^n - 1) + 1 = 2^{n+3} - 7 = (2m - 1)^2$ yields the complete
   classification of triangular Mersenne numbers $2^n - 1 = \binom{m}{2}$, whose sole values are
   $0, 1, 3, 15, 4095$.

## Main declarations

- `Nat.two_pow_sub_seven_eq_sq_iff`: complete classification of natural-number solutions to
  $2^n = x^2 + 7$.
- `Int.two_pow_sub_seven_eq_sq_iff`: complete classification of integer solutions to
  $2^n - 7 = x^2$.
- `Nat.mersenne_eq_choose_two_iff`: complete classification of pairs $(n, m) \in \mathbb{N}^2$ with
  $2^n - 1 = \binom{m}{2}$.
- `Nat.exists_mersenne_eq_choose_two_iff`: the triangular Mersenne numbers are precisely
  $0, 1, 3, 15, 4095$.
-/

public section

namespace Nat

section NagellProof

/-- The ring of integers $\mathbb{Z}[\frac{1 + \sqrt{-7}}{2}]$ of $\mathbb{Q}(\sqrt{-7})$. -/
private abbrev RingSeven := QuadraticAlgebra ℤ (-2) 1

/-- The integral generator $\omega = \frac{1 + \sqrt{-7}}{2}$ of `RingSeven`. -/
private def omega7 : RingSeven := ⟨0, 1⟩

private lemma fact_not_isSquare_neg_seven : Fact (¬ IsSquare (-7 : ℤ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩

private lemma fact_not_isSquare_discr_ringSeven :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (-2 : ℤ) 1)) :=
  ⟨fun ⟨r, hr⟩ ↦ by rw [QuadraticAlgebra.discr_def] at hr; nlinarith [mul_self_nonneg r]⟩

private lemma ufd_ringSeven : UniqueFactorizationMonoid RingSeven := by
  have : Fact (¬ IsSquare (-7 : ℤ)) := fact_not_isSquare_neg_seven
  have hsf : Squarefree (-7 : ℤ) :=
    Int.squarefree_natAbs.mp (show Squarefree 7 from (by decide : Nat.Prime 7).squarefree)
  have hcl := QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
    (d := -7) (by decide) (by decide)
  exact (QuadraticAlgebra.classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_eq_one
    (d := -7) hsf (by decide)).mp hcl

private lemma norm_ringSeven_eq (z : RingSeven) :
    z.norm = z.re ^ 2 + z.re * z.im + 2 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private lemma norm_ringSeven_nonneg (z : RingSeven) : 0 ≤ z.norm := by
  rw [norm_ringSeven_eq]
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

private lemma ringSeven_eq_one_or_neg_one_of_norm_eq_one {z : RingSeven} (hz : z.norm = 1) :
    z = 1 ∨ z = -1 := by
  rw [norm_ringSeven_eq] at hz
  have him : z.im = 0 := by
    have h4 : (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 = 4 := by linarith
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have hre : z.re ^ 2 = 1 := by rw [him] at hz; linarith
  rcases sq_eq_one_iff.mp hre with h1 | h1
  · left
    refine QuadraticAlgebra.ext h1 him
  · right
    refine QuadraticAlgebra.ext h1 (by simp [him]; rfl)

private lemma ringSeven_prime_omega7 : _root_.Prime omega7 := by
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (-2 : ℤ) 1)) := fact_not_isSquare_discr_ringSeven
  have : UniqueFactorizationMonoid RingSeven := ufd_ringSeven
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  have hnorm_w : omega7.norm = 2 := by
    rw [norm_ringSeven_eq]; simp [omega7]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu)
    omega
  · have hmul : a.norm * b.norm = 2 := by
      rw [← map_mul, ← hab, hnorm_w]
    have ha0 : 0 ≤ a.norm := norm_ringSeven_nonneg a
    have hb0 : 0 ≤ b.norm := norm_ringSeven_nonneg b
    have hcases : a.norm = 1 ∨ b.norm = 1 := by
      by_contra h
      push Not at h
      have ha2 : 2 ≤ a.norm := by
        have ha1 : a.norm ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
        omega
      have hb2 : 2 ≤ b.norm := by
        have hb1 : b.norm ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
        omega
      nlinarith
    rcases hcases with ha1 | hb1
    · exact Or.inl (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [ha1]; exact isUnit_one))
    · exact Or.inr (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hb1]; exact isUnit_one))

private lemma prime_pow_dvd_of_dvd_mul {R : Type*} [CommRing R] [IsDomain R] {p a b : R}
    (hp : _root_.Prime p) (hpb : ¬ p ∣ b) : ∀ {k : ℕ}, p ^ k ∣ a * b → p ^ k ∣ a
  | 0, _ => by rw [pow_zero]; exact one_dvd a
  | k + 1, hd => by
    have hp_dvd : p ∣ a * b := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hd
    have hpa : p ∣ a := (hp.dvd_or_dvd hp_dvd).resolve_right hpb
    rcases hpa with ⟨a', rfl⟩
    rw [_root_.pow_succ' p k, mul_assoc] at hd
    have hd' : p ^ k ∣ a' * b := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
    rw [_root_.pow_succ' p k]
    exact mul_dvd_mul_left p (prime_pow_dvd_of_dvd_mul hp hpb hd')

private lemma sq_dvd_one_sub_pow (m : ℕ) :
    omega7 ^ 2 ∣ (1 - omega7) ^ m - (1 - (m : RingSeven) * omega7) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(1 - omega7) * q + (m : RingSeven), ?_⟩
    push_cast
    calc
      (1 - omega7) ^ (m + 1) - (1 - ((m : RingSeven) + 1) * omega7)
        = (1 - omega7) * ((1 - omega7) ^ m - (1 - (m : RingSeven) * omega7)) +
          omega7 ^ 2 * (m : RingSeven) := by ring
      _ = omega7 ^ 2 * ((1 - omega7) * q + (m : RingSeven)) := by rw [hq]; ring

private lemma omega7_pow_sub_star_eq_neg_sqrt_neg_seven {M x : ℕ} (hM3 : 3 ≤ M) (hModd : Odd M)
    (hx_odd : Odd x) (heq : 2 ^ (M + 2) = x ^ 2 + 7) :
    omega7 ^ M - (star omega7) ^ M = -(2 * omega7 - 1) := by
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (-2 : ℤ) 1)) := fact_not_isSquare_discr_ringSeven
  have hp_w : _root_.Prime omega7 := ringSeven_prime_omega7
  have hw_add : omega7 + star omega7 = 1 := by ext <;> decide
  have hw_mul : omega7 * star omega7 = 2 := by ext <;> decide
  have hw_star_eq : star omega7 = 1 - omega7 := eq_sub_of_add_eq' hw_add
  obtain ⟨k, rfl⟩ := hx_odd
  set α : RingSeven := ⟨(k : ℤ), 1⟩ with hα
  have hα_add : α + star α = ((2 * k + 1 : ℕ) : RingSeven) := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change (k : ℤ) + ((k : ℤ) + 1 * 1) = (2 * k + 1 : ℕ); push_cast; ring
    · change (1 : ℤ) + -1 = 0; ring
  have hα_sub : α - star α = 2 * omega7 - 1 := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change (k : ℤ) - ((k : ℤ) + 1 * 1) = (2 * omega7 - 1).re
      have : (2 * omega7 - 1).re = -1 := by decide
      linarith
    · change (1 : ℤ) - -1 = (2 * omega7 - 1).im
      have : (2 * omega7 - 1).im = 2 := by decide
      linarith
  have hα_norm : α.norm = (2 : ℤ) ^ M := by
    rw [norm_ringSeven_eq]
    have heqZ : (2 : ℤ) ^ (M + 2) = ((2 * k + 1 : ℤ)) ^ 2 + 7 := by exact_mod_cast heq
    have : 4 * (2 : ℤ) ^ M = (2 : ℤ) ^ (M + 2) := by rw [pow_add]; ring
    simp only [hα]
    linarith
  have hα_prod : α * star α = omega7 ^ M * (star omega7) ^ M := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hα_norm, ← mul_pow, hw_mul]
    simp [RingSeven]
  have hcop : IsCoprime α (star α) := by
    have hcopZ : IsCoprime ((2 * k + 1 : ℕ) : ℤ) ((2 : ℤ) ^ M) := by
      refine (Int.isCoprime_two_right.mpr ?_).pow_right
      exact ⟨k, by push_cast; ring⟩
    obtain ⟨u, v, huv⟩ := hcopZ
    refine ⟨(u : RingSeven) + (v : RingSeven) * star α, (u : RingSeven), ?_⟩
    have huvR : (u : RingSeven) * ((2 * k + 1 : ℕ) : RingSeven) +
        (v : RingSeven) * (2 : RingSeven) ^ M = 1 := by
      have := congrArg (Int.cast (R := RingSeven)) huv
      simpa using this
    have hα_prod2 : α * star α = (2 : RingSeven) ^ M := by
      rw [hα_prod, ← mul_pow, hw_mul]
    rw [← hα_add, ← hα_prod2] at huvR
    linear_combination huvR
  have hw_dvd_prod : omega7 ∣ α * star α := by
    rw [hα_prod]
    exact dvd_mul_of_dvd_left (dvd_pow_self omega7 (by omega)) _
  have hw2 : omega7.norm = 2 := by rw [norm_ringSeven_eq]; simp [omega7]
  have hsign : omega7 ^ M - (star omega7) ^ M = 2 * omega7 - 1 ∨
      omega7 ^ M - (star omega7) ^ M = -(2 * omega7 - 1) := by
    rcases hp_w.dvd_or_dvd hw_dvd_prod with hwa | hwas
    · have hnot : ¬ omega7 ∣ star α := fun hws ↦ hp_w.not_isUnit (hcop.isUnit_of_dvd' hwa hws)
      have hdvdM : omega7 ^ M ∣ α := prime_pow_dvd_of_dvd_mul hp_w hnot
        (hα_prod ▸ dvd_mul_right (omega7 ^ M) ((star omega7) ^ M))
      rcases hdvdM with ⟨c, hc⟩
      have hc_norm : c.norm = 1 := by
        have h1 : α.norm = (omega7.norm) ^ M * c.norm := by rw [hc, map_mul, map_pow]
        rw [hα_norm, hw2] at h1
        have h2pos : (2 : ℤ) ^ M ≠ 0 := by positivity
        exact mul_left_cancel₀ h2pos (by linarith)
      rcases ringSeven_eq_one_or_neg_one_of_norm_eq_one hc_norm with rfl | rfl
      · left
        rw [mul_one] at hc
        rw [hc, star_pow] at hα_sub
        exact hα_sub
      · right
        have hαeq : α = -omega7 ^ M := by simpa using hc
        have hst : star α = -(star omega7) ^ M := by rw [hαeq, star_neg, star_pow]
        linear_combination -hα_sub + hαeq - hst
    · have hnot : ¬ omega7 ∣ α := fun hwa ↦ hp_w.not_isUnit (hcop.isUnit_of_dvd' hwa hwas)
      have hdvdM : omega7 ^ M ∣ star α := prime_pow_dvd_of_dvd_mul hp_w hnot
        (by rw [mul_comm, hα_prod]; exact dvd_mul_right (omega7 ^ M) ((star omega7) ^ M))
      rcases hdvdM with ⟨c, hc⟩
      have hc_norm : c.norm = 1 := by
        have h1 : (star α).norm = (omega7.norm) ^ M * c.norm := by rw [hc, map_mul, map_pow]
        rw [QuadraticAlgebra.norm_star, hα_norm, hw2] at h1
        have h2pos : (2 : ℤ) ^ M ≠ 0 := by positivity
        exact mul_left_cancel₀ h2pos (by linarith)
      rcases ringSeven_eq_one_or_neg_one_of_norm_eq_one hc_norm with rfl | rfl
      · right
        have hst : star α = omega7 ^ M := by simpa using hc
        have hαeq : α = (star omega7) ^ M := by
          have := congrArg star hst; simpa [star_pow] using this
        linear_combination -hα_sub + hαeq - hst
      · left
        have hst : star α = -omega7 ^ M := by simpa using hc
        have hαeq : α = -(star omega7) ^ M := by
          have := congrArg star hst; simpa [star_neg, star_pow] using this
        linear_combination hα_sub - hαeq + hst
  rcases hsign with hpos | hneg
  · exfalso
    have hd1 : omega7 ^ 2 ∣ (star omega7) ^ M - (1 - (M : RingSeven) * omega7) := by
      rw [hw_star_eq]; exact sq_dvd_one_sub_pow M
    have hd2 : omega7 ^ 2 ∣ omega7 ^ M := pow_dvd_pow omega7 (by omega)
    have hd3 : omega7 ^ 2 ∣ 2 * omega7 := ⟨star omega7, by rw [← hw_mul]; ring⟩
    have hdM : omega7 ^ 2 ∣ (M : RingSeven) * omega7 := by
      have hid : (M : RingSeven) * omega7 =
          2 * omega7 - omega7 ^ M + ((star omega7) ^ M - (1 - (M : RingSeven) * omega7)) := by
        linear_combination hpos
      rw [hid]
      exact dvd_add (_root_.dvd_sub hd3 hd2) hd1
    have hw_dvd_M : omega7 ∣ (M : RingSeven) := by
      rcases hdM with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hq' : (M : RingSeven) * omega7 = (omega7 * q) * omega7 := by linear_combination hq
      exact mul_right_cancel₀ hp_w.ne_zero hq'
    rcases hw_dvd_M with ⟨q, hq⟩
    have hnormM : (M : ℤ) ^ 2 = 2 * q.norm := by
      have h1 := congrArg QuadraticAlgebra.norm hq
      rw [QuadraticAlgebra.norm_natCast, map_mul, hw2] at h1
      exact h1
    have h2M : (2 : ℤ) ∣ (M : ℤ) ^ 2 := ⟨q.norm, hnormM⟩
    have h2M' : 2 ∣ M ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using h2M)
    have h2dvdM : 2 ∣ M := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2M'
    rcases hModd with ⟨t, rfl⟩
    omega
  · exact hneg

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ K, ∑ k ∈ Finset.range (2 * K), f k = ∑ j ∈ Finset.range K, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | K + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f K, add_assoc]

/-- The Nagell binomial sum $S(M) = \sum_{j=0}^{\lfloor (M-1)/2 \rfloor} \binom{M}{2j+1} (-7)^j$. -/
private def nagellSum (M : ℕ) : ℤ :=
  ∑ j ∈ Finset.range ((M + 1) / 2), (M.choose (2 * j + 1) : ℤ) * (-7) ^ j

private lemma nagellSum_eq_neg_two_pow {M : ℕ} (hModd : Odd M)
    (hω : omega7 ^ M - (star omega7) ^ M = -(2 * omega7 - 1)) :
    nagellSum M = -((2 : ℤ) ^ (M - 1)) := by
  set s : RingSeven := 2 * omega7 - 1
  have hs_sq : s ^ 2 = (-7 : ℤ) := by ext <;> decide
  have h2w : 2 * omega7 = 1 + s := by ring
  have h2sw : 2 * star omega7 = 1 - s := by
    have hw_add : omega7 + star omega7 = 1 := by ext <;> decide
    linear_combination 2 * hw_add
  have hpow : (1 + s) ^ M - (1 - s) ^ M = -((2 : RingSeven) ^ M * s) := by
    calc
      (1 + s) ^ M - (1 - s) ^ M = (2 * omega7) ^ M - (2 * star omega7) ^ M := by rw [h2w, h2sw]
      _ = (2 : RingSeven) ^ M * (omega7 ^ M - (star omega7) ^ M) := by rw [mul_pow, mul_pow]; ring
      _ = -((2 : RingSeven) ^ M * s) := by rw [hω]; ring
  rcases hModd with ⟨m, rfl⟩
  have hrange : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
  have hhalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hexp : (1 + s) ^ (2 * m + 1) - (1 - s) ^ (2 * m + 1) =
      (nagellSum (2 * m + 1) : RingSeven) * (2 * s) := by
    rw [sub_eq_add_neg 1 s, add_comm 1 s, add_comm 1 (-s), add_pow, add_pow]
    simp only [one_pow, mul_one, ← Finset.sum_sub_distrib, hrange]
    rw [sum_range_two_mul]
    have hterm : ∀ j : ℕ,
        ((s ^ (2 * j) * ((2 * m + 1).choose (2 * j) : RingSeven) -
          (-s) ^ (2 * j) * ((2 * m + 1).choose (2 * j) : RingSeven)) +
        (s ^ (2 * j + 1) * ((2 * m + 1).choose (2 * j + 1) : RingSeven) -
          (-s) ^ (2 * j + 1) * ((2 * m + 1).choose (2 * j + 1) : RingSeven))) =
        ((((2 * m + 1).choose (2 * j + 1) : ℤ) * (-7) ^ j : ℤ) : RingSeven) * (2 * s) := by
      intro j
      have heven : (-s) ^ (2 * j) = s ^ (2 * j) := by
        rw [neg_pow, Even.neg_one_pow ⟨j, by omega⟩, one_mul]
      have hodd : (-s) ^ (2 * j + 1) = -(s ^ (2 * j + 1)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨j, rfl⟩]; ring
      have hsodd : s ^ (2 * j + 1) = ((-7 : ℤ) : RingSeven) ^ j * s := by
        rw [pow_succ, pow_mul, hs_sq]
      rw [heven, hodd, sub_self, zero_add, neg_mul, sub_neg_eq_add, hsodd]
      push_cast
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [nagellSum, hhalf]
    push_cast
    rfl
  have hcomb : (nagellSum (2 * m + 1) : RingSeven) * (2 * s) =
      -((2 : RingSeven) ^ (2 * m + 1) * s) := by
    rw [← hexp, hpow]
  have him := congrArg QuadraticAlgebra.im hcomb
  have hs_im : s.im = 2 := by decide
  have hs_re : s.re = -1 := by decide
  have h2pow_cast : (2 : RingSeven) ^ (2 * m + 1) = (((2 : ℤ) ^ (2 * m + 1) : ℤ) : RingSeven) := by
    push_cast; rfl
  have h2s_re : (2 * s).re = -2 := by decide
  have h2s_im : (2 * s).im = 4 := by decide
  rw [h2pow_cast] at him
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, Int.cast_id, hs_re, hs_im, h2s_re, h2s_im, mul_zero, zero_mul,
    add_zero] at him
  have hpow2 : (2 : ℤ) ^ (2 * m + 1) * 2 = 4 * (2 : ℤ) ^ (2 * m) := by
    rw [pow_succ]; ring
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub]
  linarith

private lemma seven_pow_succ_dvd_choose_mul_seven_pow {a t j r : ℕ} (ht : 1 ≤ t) (htlt : t < 7 ^ j)
    (ha : 7 ^ r ∣ a) : 7 ^ (r + 1) ∣ a.choose t * 7 ^ j := by
  have h7p : Nat.Prime 7 := by decide
  have ht0 : t ≠ 0 := by omega
  set s := t.factorization 7
  set u := ordCompl[7] t
  have htu : 7 ^ s * u = t := Nat.ordProj_mul_ordCompl_eq_self t 7
  have hcop : Nat.Coprime (7 ^ (r + 1)) u :=
    (Nat.coprime_ordCompl h7p ht0).pow_left (r + 1)
  have hslt : s < j := by
    have h7sle : 7 ^ s ≤ t := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd t 7)
    have h7slt : 7 ^ s < 7 ^ j := lt_of_le_of_lt h7sle htlt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp h7slt
  have hmul_choose : t * a.choose t = a * (a - 1).choose (t - 1) := by
    rcases a with _ | a
    · rcases t with _ | t
      · omega
      · simp [Nat.choose_zero_succ]
    · rcases t with _ | t
      · omega
      · simpa [mul_comm] using (Nat.add_one_mul_choose_eq a t).symm
  have hmul : u * (a.choose t * 7 ^ j) = a * (a - 1).choose (t - 1) * 7 ^ (j - s) := by
    calc
      u * (a.choose t * 7 ^ j) = u * (a.choose t * (7 ^ s * 7 ^ (j - s))) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hslt)]
      _ = (7 ^ s * u) * a.choose t * 7 ^ (j - s) := by ring
      _ = t * a.choose t * 7 ^ (j - s) := by rw [htu]
      _ = a * (a - 1).choose (t - 1) * 7 ^ (j - s) := by rw [hmul_choose]
  have hdvd_rhs : 7 ^ (r + 1) ∣ u * (a.choose t * 7 ^ j) := by
    rw [hmul, pow_succ]
    have h7js : 7 ∣ 7 ^ (j - s) := dvd_pow_self 7 (by omega)
    have h1 : 7 ^ r * 7 ∣ a * 7 ^ (j - s) := mul_dvd_mul ha h7js
    exact dvd_trans h1 ⟨(a - 1).choose (t - 1), by ring⟩
  exact hcop.dvd_of_dvd_mul_left hdvd_rhs

private lemma two_mul_add_one_lt_seven_pow {j : ℕ} (hj : 1 ≤ j) : 2 * j + 1 < 7 ^ j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have hk := ih (by omega)
      rw [pow_succ]
      omega

private lemma lt_seven_pow_self {t : ℕ} (ht : 1 ≤ t) : t < 7 ^ t := by
  have := two_mul_add_one_lt_seven_pow ht
  omega

private lemma nagellSum_mod_seven {M : ℕ} (hM : 1 ≤ M) :
    nagellSum M ≡ (M : ℤ) [ZMOD 7] := by
  rw [nagellSum]
  have hpos : 0 < (M + 1) / 2 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk, Finset.sum_range_succ']
  simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one]
  rw [Int.modEq_iff_dvd]
  have hsub : (M : ℤ) - ((∑ j ∈ Finset.range k,
      (M.choose (2 * (j + 1) + 1) : ℤ) * (-7) ^ (j + 1)) + (M : ℤ)) =
      -(∑ j ∈ Finset.range k, (M.choose (2 * (j + 1) + 1) : ℤ) * (-7) ^ (j + 1)) := by ring
  rw [hsub, dvd_neg]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rw [pow_succ]
  exact ⟨-(M.choose (2 * (j + 1) + 1) : ℤ) * (-7) ^ j, by ring⟩

private lemma mod_forty_two_cases :
    ∀ r : Fin 42, r.val % 2 = 1 → (r.val + 2 ^ (r.val - 1)) % 7 = 0 →
      r.val = 3 ∨ r.val = 5 ∨ r.val = 13 := by
  decide

private lemma mod_forty_two_of_nagell {M : ℕ} (hM3 : 3 ≤ M) (hModd : Odd M)
    (hsum : nagellSum M = -((2 : ℤ) ^ (M - 1))) :
    M % 42 = 3 ∨ M % 42 = 5 ∨ M % 42 = 13 := by
  have hmod7 : (M : ℤ) + (2 : ℤ) ^ (M - 1) ≡ 0 [ZMOD 7] := by
    have h1 := nagellSum_mod_seven (by omega : 1 ≤ M)
    rw [hsum] at h1
    have := h1.symm.add_right ((2 : ℤ) ^ (M - 1))
    simpa using this
  set r := M % 42
  set q := M / 42
  have hM_eq : M = 42 * q + r := (Nat.div_add_mod M 42).symm
  have hr_lt : r < 42 := Nat.mod_lt M (by decide)
  have hr_odd : r % 2 = 1 := by rcases hModd with ⟨t, ht⟩; omega
  have hr_pos : 1 ≤ r := by omega
  have h2pow42 : (2 : ℤ) ^ 42 ≡ 1 [ZMOD 7] := by decide
  have h2M : (2 : ℤ) ^ (M - 1) ≡ (2 : ℤ) ^ (r - 1) [ZMOD 7] := by
    have hsub : M - 1 = 42 * q + (r - 1) := by omega
    rw [hsub, pow_add, pow_mul]
    simpa using (h2pow42.pow q).mul_right ((2 : ℤ) ^ (r - 1))
  have hMr : (M : ℤ) ≡ (r : ℤ) [ZMOD 7] := by
    rw [hM_eq, Int.modEq_iff_dvd]
    exact ⟨-6 * q, by push_cast; ring⟩
  have hr_mod7 : (r : ℤ) + (2 : ℤ) ^ (r - 1) ≡ 0 [ZMOD 7] :=
    (hMr.symm.add h2M.symm).trans hmod7
  have hr_nat : (r + 2 ^ (r - 1)) % 7 = 0 := by
    have hd : (7 : ℤ) ∣ (r : ℤ) + (2 : ℤ) ^ (r - 1) :=
      Int.modEq_zero_iff_dvd.mp hr_mod7
    have hdN : 7 ∣ r + 2 ^ (r - 1) := Int.natCast_dvd_natCast.mp (by simpa using hd)
    exact Nat.mod_eq_zero_of_dvd hdN
  exact mod_forty_two_cases ⟨r, hr_lt⟩ hr_odd hr_nat

private lemma nagellSum_eq_of_eq_or_contradiction {M : ℕ} (hM3 : 3 ≤ M) (hModd : Odd M)
    (hsum : nagellSum M = -((2 : ℤ) ^ (M - 1))) :
    M = 3 ∨ M = 5 ∨ M = 13 := by
  have hmod := mod_forty_two_of_nagell hM3 hModd hsum
  set M₀ := M % 42
  have hM₀_cases : M₀ = 3 ∨ M₀ = 5 ∨ M₀ = 13 := hmod
  have hM₀_le : M₀ ≤ M := Nat.mod_le M 42
  have hM₀_odd : Odd M₀ := by
    rcases hM₀_cases with h | h | h <;> rw [h] <;> decide
  have hS0 : nagellSum M₀ = -((2 : ℤ) ^ (M₀ - 1)) := by
    rcases hM₀_cases with h | h | h <;> rw [h] <;> decide
  by_cases hEq : M = M₀
  · rwa [hEq]
  exfalso
  set d := M - M₀
  have hd_pos : 0 < d := by omega
  have hM_eq : M = M₀ + d := by omega
  have h42d : 42 ∣ d := by
    refine ⟨M / 42, ?_⟩
    have := Nat.div_add_mod M 42
    omega
  have h7p : Nat.Prime 7 := by decide
  set r := d.factorization 7
  have h7r_dvd : 7 ^ r ∣ d := Nat.ordProj_dvd d 7
  have h7r_not_dvd : ¬ 7 ^ (r + 1) ∣ d := Nat.pow_succ_factorization_not_dvd hd_pos.ne' h7p
  -- Step 1: RHS congruence modulo 7^(r+1)
  have h3d : 3 ∣ d := dvd_trans (by decide : 3 ∣ 42) h42d
  obtain ⟨k, hk⟩ := h3d
  have h7r_dvd_k : 7 ^ r ∣ k := by
    have hcop3 : Nat.Coprime (7 ^ r) 3 := (by decide : Nat.Coprime 7 3).pow_left r
    exact hcop3.dvd_of_dvd_mul_left (hk ▸ h7r_dvd)
  have h2d_mod : (7 : ℤ) ^ (r + 1) ∣ (2 : ℤ) ^ d - 1 := by
    have h2d_eq : (2 : ℤ) ^ d = (7 + 1 : ℤ) ^ k := by
      rw [hk, pow_mul]; norm_num
    rw [h2d_eq, add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun t _ ↦ ?_
    have hdN : 7 ^ (r + 1) ∣ k.choose (t + 1) * 7 ^ (t + 1) :=
      seven_pow_succ_dvd_choose_mul_seven_pow (by omega) (lt_seven_pow_self (by omega)) h7r_dvd_k
    have hdZ : (7 : ℤ) ^ (r + 1) ∣ (k.choose (t + 1) : ℤ) * (7 : ℤ) ^ (t + 1) := by
      exact_mod_cast hdN
    simpa [mul_comm] using hdZ
  have hrhs_dvd : (7 : ℤ) ^ (r + 1) ∣ nagellSum M - nagellSum M₀ := by
    rw [hsum, hS0]
    have hMsub : M - 1 = (M₀ - 1) + d := by
      rcases hM₀_cases with h | h | h <;> omega
    have hdiff : -((2 : ℤ) ^ (M - 1)) - -((2 : ℤ) ^ (M₀ - 1)) =
        -((2 : ℤ) ^ (M₀ - 1)) * ((2 : ℤ) ^ d - 1) := by
      rw [hMsub, pow_add]; ring
    rw [hdiff]
    exact dvd_mul_of_dvd_right h2d_mod _
  -- Step 2: LHS congruence modulo 7^(r+1)
  have hS0_pad : nagellSum M₀ =
      ∑ j ∈ Finset.range ((M + 1) / 2), (M₀.choose (2 * j + 1) : ℤ) * (-7) ^ j := by
    rw [nagellSum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_
    rw [Finset.mem_range, not_lt] at hj_not
    have hgt : M₀ < 2 * j + 1 := by rcases hM₀_odd with ⟨m₀, hm₀⟩; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  have hM_half_pos : 0 < (M + 1) / 2 := by omega
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hM_half_pos.ne'
  have hlhs_dvd : (7 : ℤ) ^ (r + 1) ∣ (nagellSum M - nagellSum M₀) - (d : ℤ) := by
    rw [nagellSum, hS0_pad, ← Finset.sum_sub_distrib, hK, Finset.sum_range_succ']
    simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one]
    have hhead : ((M : ℤ) - (M₀ : ℤ)) = (d : ℤ) := by omega
    rw [hhead, add_sub_cancel_right]
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hsub_choose : ((M.choose (2 * (j + 1) + 1) : ℤ) - (M₀.choose (2 * (j + 1) + 1) : ℤ)) =
        ∑ t ∈ Finset.range (2 * (j + 1) + 1),
          (M₀.choose (2 * (j + 1) - t) : ℤ) * (d.choose (t + 1) : ℤ) := by
      have hv2 : M.choose (2 * (j + 1) + 1) =
          ∑ t ∈ Finset.range (2 * (j + 1) + 2),
            d.choose t * M₀.choose (2 * (j + 1) + 1 - t) := by
        rw [hM_eq, add_comm, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [hv2, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_sum,
        Nat.cast_mul, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Nat.add_sub_add_right, mul_comm]
    rw [← sub_mul, hsub_choose, Finset.sum_mul]
    refine Finset.dvd_sum fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    have htlt : t + 1 < 7 ^ (j + 1) :=
      lt_of_le_of_lt (by omega : t + 1 ≤ 2 * (j + 1) + 1) (two_mul_add_one_lt_seven_pow (by omega))
    have hdN : 7 ^ (r + 1) ∣ d.choose (t + 1) * 7 ^ (j + 1) :=
      seven_pow_succ_dvd_choose_mul_seven_pow (by omega) htlt h7r_dvd
    have hdZ : (7 : ℤ) ^ (r + 1) ∣ (d.choose (t + 1) : ℤ) * (7 : ℤ) ^ (j + 1) := by
      exact_mod_cast hdN
    have hsign7 : (-7 : ℤ) ^ (j + 1) = (-1 : ℤ) ^ (j + 1) * (7 : ℤ) ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    rw [hsign7]
    have hrearr : (M₀.choose (2 * (j + 1) - t) : ℤ) * (d.choose (t + 1) : ℤ) *
        ((-1 : ℤ) ^ (j + 1) * (7 : ℤ) ^ (j + 1)) =
        ((M₀.choose (2 * (j + 1) - t) : ℤ) * (-1 : ℤ) ^ (j + 1)) *
        ((d.choose (t + 1) : ℤ) * (7 : ℤ) ^ (j + 1)) := by ring
    rw [hrearr]
    exact dvd_mul_of_dvd_right hdZ _
  have hd_dvdZ : (7 : ℤ) ^ (r + 1) ∣ (d : ℤ) := by
    have := _root_.dvd_sub hrhs_dvd hlhs_dvd
    simpa using this
  have hd_dvdN : 7 ^ (r + 1) ∣ d := Int.natCast_dvd_natCast.mp (by simpa using hd_dvdZ)
  exact h7r_not_dvd hd_dvdN

end NagellProof

/-- **The Ramanujan–Nagell theorem** over $\mathbb{N}$: the natural-number solutions to
$2^n = x^2 + 7$ are precisely $(n, x) \in \{(3, 1), (4, 3), (5, 5), (7, 11), (15, 181)\}$. -/
theorem two_pow_sub_seven_eq_sq_iff {n x : ℕ} :
    2 ^ n = x ^ 2 + 7 ↔
      (n = 3 ∧ x = 1) ∨ (n = 4 ∧ x = 3) ∨ (n = 5 ∧ x = 5) ∨
        (n = 7 ∧ x = 11) ∨ (n = 15 ∧ x = 181) := by
  constructor
  · intro h
    by_cases hn4 : n ≤ 4
    · interval_cases n
      · omega
      · omega
      · omega
      · have hx : x ^ 2 = 1 := by omega
        exact Or.inl ⟨rfl, by nlinarith⟩
      · have hx : x ^ 2 = 9 := by omega
        exact Or.inr (Or.inl ⟨rfl, by nlinarith⟩)
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn_odd
      · exfalso
        have hk : 3 ≤ k := by omega
        have hfac : (2 ^ k - x) * (2 ^ k + x) = 7 := by
          have hle : x ≤ 2 ^ k := by
            have hsq : x ^ 2 ≤ (2 ^ k) ^ 2 := by rw [← pow_mul, mul_two]; omega
            rw [sq, sq] at hsq
            by_contra hlt
            push Not at hlt
            have : 2 ^ k * 2 ^ k < x * x := Nat.mul_lt_mul'' hlt hlt
            omega
          zify [hle]
          have hZ : (2 : ℤ) ^ (k + k) = (x : ℤ) ^ 2 + 7 := by exact_mod_cast h
          have hpow : ((2 : ℤ) ^ k) ^ 2 = (2 : ℤ) ^ (k + k) := by rw [sq, ← pow_add]
          linarith
        have h2k : 8 ≤ 2 ^ k :=
          le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
        have hpos : 0 < 2 ^ k - x := by
          by_contra h0
          have : 2 ^ k - x = 0 := by omega
          rw [this, zero_mul] at hfac; omega
        have hsum_le : 2 ^ k + x ≤ 7 := by nlinarith
        omega
      · set M := n - 2
        have hM3 : 3 ≤ M := by omega
        have hModd : Odd M := by rcases hn_odd with ⟨t, rfl⟩; exact ⟨t - 1, by omega⟩
        have hMadd : M + 2 = n := by omega
        have hx_odd : Odd x := by
          by_contra hx_even
          rw [Nat.not_odd_iff_even] at hx_even
          rcases hx_even with ⟨t, rfl⟩
          obtain ⟨q, hq⟩ : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
          have : (t + t) ^ 2 = 4 * t ^ 2 := by ring
          omega
        have hω := omega7_pow_sub_star_eq_neg_sqrt_neg_seven hM3 hModd hx_odd (hMadd.symm ▸ h)
        have hsum := nagellSum_eq_neg_two_pow hModd hω
        rcases nagellSum_eq_of_eq_or_contradiction hM3 hModd hsum with hM | hM | hM
        · have hn5 : n = 5 := by omega
          subst hn5
          exact Or.inr (Or.inr (Or.inl ⟨rfl, by nlinarith⟩))
        · have hn7 : n = 7 := by omega
          subst hn7
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by nlinarith⟩)))
        · have hn15 : n = 15 := by omega
          subst hn15
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by nlinarith⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Triangular Mersenne numbers**: a Mersenne number $2^n - 1$ equals a triangular number
$\binom{m}{2}$ if and only if $(n, m) \in \{(0, 0), (0, 1), (1, 2), (2, 3), (4, 6), (12, 91)\}$. -/
theorem mersenne_eq_choose_two_iff {n m : ℕ} :
    2 ^ n - 1 = m.choose 2 ↔
      (n = 0 ∧ (m = 0 ∨ m = 1)) ∨ (n = 1 ∧ m = 2) ∨ (n = 2 ∧ m = 3) ∨
        (n = 4 ∧ m = 6) ∨ (n = 12 ∧ m = 91) := by
  constructor
  · intro h
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.choose_zero_succ] at h
      have hn0 : n = 0 := by
        by_contra hn
        have : 2 ≤ 2 ^ n :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      exact Or.inl ⟨hn0, Or.inl rfl⟩
    · have h2dvd : 2 ∣ m * (m - 1) := by
        rcases m with _ | k
        · exact absurd rfl hm0
        · simpa [Nat.add_sub_cancel, mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have hchoose : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' h2dvd]
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hrn : 2 ^ (n + 3) = (2 * m - 1) ^ 2 + 7 := by
        have hZ : (2 : ℤ) ^ (n + 3) = ((2 * m - 1 : ℕ) : ℤ) ^ 2 + 7 := by
          have h1 : (8 : ℤ) * ((2 ^ n - 1 : ℕ) : ℤ) + 1 = (2 : ℤ) ^ (n + 3) - 7 := by
            rw [Nat.cast_sub h1le, pow_add]; push_cast; ring
          have h2 : (8 : ℤ) * (m.choose 2 : ℤ) + 1 = ((2 * m - 1 : ℕ) : ℤ) ^ 2 := by
            have hcZ : (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m - 1 : ℕ) : ℤ) := by
              exact_mod_cast hchoose
            rw [Nat.cast_sub (by omega : 1 ≤ m)] at hcZ
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
            push_cast at hcZ ⊢
            nlinarith
          have heqZ : ((2 ^ n - 1 : ℕ) : ℤ) = (m.choose 2 : ℤ) := by exact_mod_cast h
          linarith
        exact_mod_cast hZ
      rcases two_pow_sub_seven_eq_sq_iff.mp hrn with
        ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩
      · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- The natural numbers that are simultaneously Mersenne numbers $2^n - 1$ and triangular numbers
$\binom{m}{2}$ are precisely $0, 1, 3, 15, 4095$. -/
theorem exists_mersenne_eq_choose_two_iff {a : ℕ} :
    (∃ n m : ℕ, a = 2 ^ n - 1 ∧ a = m.choose 2) ↔
      a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 15 ∨ a = 4095 := by
  constructor
  · rintro ⟨n, m, rfl, h⟩
    rcases mersenne_eq_choose_two_iff.mp h with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide⟩
    · exact ⟨2, 3, by decide, by decide⟩
    · exact ⟨4, 6, by decide, by decide⟩
    · exact ⟨12, 91, by decide, by decide⟩

end Nat

namespace Int

/-- **The Ramanujan–Nagell theorem** over $\mathbb{Z}$: for $n \in \mathbb{N}$ and
$x \in \mathbb{Z}$, we have $2^n - 7 = x^2$ if and only if
$(n, |x|) \in \{(3, 1), (4, 3), (5, 5), (7, 11), (15, 181)\}$. -/
theorem two_pow_sub_seven_eq_sq_iff {n : ℕ} {x : ℤ} :
    (2 : ℤ) ^ n - 7 = x ^ 2 ↔
      (n = 3 ∧ |x| = 1) ∨ (n = 4 ∧ |x| = 3) ∨ (n = 5 ∧ |x| = 5) ∨
        (n = 7 ∧ |x| = 11) ∨ (n = 15 ∧ |x| = 181) := by
  have hnat : (2 : ℤ) ^ n - 7 = x ^ 2 ↔ 2 ^ n = x.natAbs ^ 2 + 7 := by
    constructor
    · intro h
      have : ((2 ^ n : ℕ) : ℤ) = ((x.natAbs ^ 2 + 7 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; linarith
      exact_mod_cast this
    · intro h
      have hZ : (2 : ℤ) ^ n = (x.natAbs : ℤ) ^ 2 + 7 := by exact_mod_cast h
      rw [Int.natCast_natAbs, sq_abs] at hZ
      linarith
  rw [hnat, Nat.two_pow_sub_seven_eq_sq_iff, ← Int.natCast_natAbs]
  norm_cast

end Int
