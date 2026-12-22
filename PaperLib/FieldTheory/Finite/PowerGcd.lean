/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Finite-Field Power-GCD Identities and Modular Linear Congruences

This module develops elementary number-theoretic and finite-field tools governing greatest common
divisors of shifted prime powers $p^k \pm 1$, linear modular congruences, and bijectivity of
monomial power maps over finite fields, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Power-GCD identities (`Nat`)**:
   - `Nat.gcd_pow_add_one_pow_sub_one`: exact evaluation of $\gcd(p^k + 1, p^m - 1)$ for every
     prime $p$ and positive integers $k, m \ge 1$, governed by the $2$-adic valuations $v_2(k)$
     and $v_2(m)$, together with the specialization `Nat.gcd_two_pow_add_one_two_pow_sub_one` at
     $p = 2$.
   - `Nat.gcd_pow_add_one_div_two_pow_sub_one`,
     `Nat.gcd_pow_sub_one_pow_add_one_of_padicValNat_eq`,
     `Nat.gcd_pow_sub_one_div_two_pow_add_one_of_padicValNat_eq`,
     `Nat.gcd_two_mul_pow_sub_one_pow_add_one_of_modEq_three`, and
     `Nat.gcd_pow_sub_one_mul_pow_sub_one_pow_add_one_of_modEq_three`: companion GCD identities
     for odd primes $p \neq 2$ involving $(p^k \pm 1) / 2$, $2(p^k - 1)$, and
     $(p^k - 1)(p^m - 1)$.
2. **Modular linear congruence solvability (`Int`, `Nat`)**:
   - `Int.exists_mul_modEq_iff_gcd_dvd`: Bézout solvability criterion
     $(\exists x \in \mathbb{Z},\; a x \equiv b \pmod{n}) \iff \gcd(a, n) \mid b$.
   - `Nat.exists_mul_modEq_one_iff_isCoprime`: existence of a positive modular inverse
     $(\exists x > 0,\; a x \equiv 1 \pmod{n}) \iff \gcd(a, n) = 1$ for $n > 0$.
3. **Finite-field power-map bijectivity (`FiniteField`)**:
   - `FiniteField.bijective_pow_iff_isCoprime`, `FiniteField.injective_pow_iff_isCoprime`, and
     `FiniteField.surjective_pow_iff_isCoprime`: equivalence between bijectivity (or injectivity,
     or surjectivity) of $x \mapsto x^d$ ($d > 0$) on a finite field $K$ and
     $\gcd(d, |K| - 1) = 1$.

## Main results

- `Nat.gcd_pow_add_one_pow_sub_one`, `Nat.gcd_two_pow_add_one_two_pow_sub_one`,
  `Nat.gcd_two_pow_add_one_two_pow_sub_one_eq_div`: exact formulas for $\gcd(p^k + 1, p^m - 1)$.
- `Nat.gcd_pow_add_one_div_two_pow_sub_one`,
  `Nat.gcd_pow_add_one_div_two_pow_sub_one_of_not_four_dvd`,
  `Nat.gcd_pow_add_one_div_two_pow_sub_one_of_modEq_one`,
  `Nat.gcd_pow_sub_one_pow_add_one_of_padicValNat_eq`,
  `Nat.gcd_pow_sub_one_div_two_pow_add_one_of_padicValNat_eq`,
  `Nat.gcd_two_mul_pow_sub_one_pow_add_one_of_modEq_three`,
  `Nat.gcd_pow_sub_one_mul_pow_sub_one_pow_add_one_of_modEq_three`: odd-prime shifted power-GCD
  identities.
- `Int.exists_mul_modEq_iff_gcd_dvd`, `Nat.exists_mul_modEq_one_iff_isCoprime`: linear modular
  congruence solvability criteria.
- `FiniteField.bijective_pow_iff_isCoprime`, `FiniteField.injective_pow_iff_isCoprime`,
  `FiniteField.surjective_pow_iff_isCoprime`: bijectivity of power maps over finite fields.

## References

- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, 6th ed., Oxford University Press, 2008,
  `doi:10.1093/oso/9780199219858.001.0001`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer-Verlag, New York, 1990, `doi:10.1007/978-1-4757-2103-4`,
  ISBN `0-387-97329-X`.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and Its
  Applications **20**, Cambridge University Press, 1997, `doi:10.1017/cbo9780511525926`.
* Xiaoqiang Wang, Dabin Zheng, *Several classes of PcN power functions over finite fields*,
  arXiv:2104.12942 (2021) (source licensed under CC BY 4.0).

## Tags

finite fields, greatest common divisor, modular arithmetic, permutation polynomials
-/

public section

namespace Nat

section PowerGcdHelpers

private lemma pow_two_mul_sub_one (a d : ℕ) :
    a ^ (2 * d) - 1 = (a ^ d + 1) * (a ^ d - 1) := by
  rw [mul_comm 2 d, pow_mul]
  simpa using Nat.sq_sub_sq (a ^ d) 1

private lemma exists_pow_mul_odd_add_one_eq {a : ℕ} (ha : 1 ≤ a) (d r : ℕ) :
    ∃ M : ℕ, a ^ (d * (2 * r + 1)) + 1 = (a ^ d + 1) * M ∧ (Odd a → Odd M) := by
  induction r with
  | zero =>
    refine ⟨1, by simp, fun _ ↦ odd_one⟩
  | succ r ih =>
    obtain ⟨M, hM_eq, hM_odd⟩ := ih
    set x := a ^ d
    have hx_pos : 1 ≤ x := Nat.one_le_pow d a ha
    have hM_pos : 1 ≤ M := by
      rcases eq_or_ne M 0 with rfl | hM0
      · simp at hM_eq
      · exact Nat.one_le_iff_ne_zero.mpr hM0
    have hx_le : x ≤ x ^ 2 * M + 1 := by
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have hx2M : x ^ 2 ≤ x ^ 2 * M := Nat.le_mul_of_pos_right _ hM_pos
      omega
    refine ⟨x ^ 2 * M + 1 - x, ?_, fun ha_odd ↦ ?_⟩
    · have hexp : d * (2 * (r + 1) + 1) = d * (2 * r + 1) + 2 * d := by ring
      have h2d : a ^ (2 * d) = x ^ 2 := by rw [mul_comm 2 d, pow_mul]
      have hM_z : (a ^ (d * (2 * r + 1)) : ℤ) = (x + 1 : ℤ) * M - 1 := by
        have := congrArg (Nat.cast (R := ℤ)) hM_eq
        push_cast at this
        linarith
      rw [hexp, pow_add, h2d]
      zify [hx_le]
      rw [hM_z]
      ring
    · have hx_odd : Odd x := ha_odd.pow
      have hx2M_odd : Odd (x ^ 2 * M) := hx_odd.pow.mul (hM_odd ha_odd)
      rcases hx2M_odd with ⟨u, hu⟩
      rcases hx_odd with ⟨v, hv⟩
      exact ⟨u - v, by omega⟩

private lemma pow_add_one_dvd_pow_mul_even_sub_one (a d s : ℕ) :
    a ^ d + 1 ∣ a ^ (d * (2 * s)) - 1 := by
  have hd1 : a ^ d + 1 ∣ a ^ (2 * d) - 1 := ⟨a ^ d - 1, pow_two_mul_sub_one a d⟩
  have hd2 : a ^ (2 * d) - 1 ∣ a ^ (d * (2 * s)) - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one a ⟨s, by ring⟩
  exact dvd_trans hd1 hd2

private lemma pow_padicValNat_two_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [padicValNat_def]
  exact pow_multiplicity_dvd 2 n

private lemma not_pow_succ_padicValNat_two_dvd {n : ℕ} (hn : 0 < n) :
    ¬ 2 ^ (padicValNat 2 n + 1) ∣ n := by
  rw [padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne']
  omega

private lemma gcd_two_mul_left_eq_of_padicValNat_le {k m : ℕ} (hm : 0 < m)
    (hle : padicValNat 2 m ≤ padicValNat 2 k) :
    Nat.gcd (2 * k) m = Nat.gcd k m := by
  apply Nat.dvd_antisymm _ (Nat.gcd_dvd_gcd_mul_left_left k m 2)
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (2 * k) m)
  set g := Nat.gcd (2 * k) m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * k) hm
  set w := padicValNat 2 g
  set u := padicValNat 2 k
  have hw_le_u : w ≤ u := by
    have h2w_m : 2 ^ w ∣ m :=
      dvd_trans (pow_padicValNat_two_dvd g) (Nat.gcd_dvd_right (2 * k) m)
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hm.ne', ← padicValNat_def] at h2w_m
    exact h2w_m.trans hle
  set g0 := g.divMaxPow 2
  set k0 := k.divMaxPow 2
  have hg_fac : g0 * 2 ^ w = g := divMaxPow_mul_pow_padicValNat 2 g
  have hk_fac : k0 * 2 ^ u = k := divMaxPow_mul_pow_padicValNat 2 k
  have hg0_cop_two : Nat.Coprime g0 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (not_dvd_divMaxPow (by decide) hg_pos.ne')).symm
  have hg0_dvd_k0 : g0 ∣ k0 := by
    have hdvd1 : g0 ∣ 2 ^ (u + 1) * k0 := by
      refine dvd_trans ⟨2 ^ w, hg_fac.symm⟩ ?_
      have h2k : 2 * k = 2 ^ (u + 1) * k0 := by
        rw [← hk_fac, pow_succ']; ring
      rw [← h2k]
      exact Nat.gcd_dvd_left (2 * k) m
    exact (hg0_cop_two.pow_right (u + 1)).dvd_of_dvd_mul_left hdvd1
  rw [← hg_fac, ← hk_fac]
  exact Nat.mul_dvd_mul hg0_dvd_k0 (Nat.pow_dvd_pow 2 hw_le_u)

private lemma gcd_two_mul_left_spec_of_padicValNat_lt {k m : ℕ} (hk : 0 < k)
    (hlt : padicValNat 2 k < padicValNat 2 m) :
    Nat.gcd (2 * k) m = 2 * Nat.gcd k m ∧
      (∃ r : ℕ, k = Nat.gcd k m * (2 * r + 1)) ∧
      (∃ s : ℕ, m = Nat.gcd k m * (2 * s)) := by
  set d := Nat.gcd k m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk
  set u := padicValNat 2 k
  have h2u_d : 2 ^ u ∣ d :=
    Nat.dvd_gcd (pow_padicValNat_two_dvd k)
      (dvd_trans (Nat.pow_dvd_pow 2 hlt.le) (pow_padicValNat_two_dvd m))
  have hnot_2u1_d : ¬ 2 ^ (u + 1) ∣ d := fun h ↦
    not_pow_succ_padicValNat_two_dvd hk (dvd_trans h (Nat.gcd_dvd_left k m))
  set qk := k / d
  set qm := m / d
  have hkq : d * qk = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
  have hmq : d * qm = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have hcop_q : Nat.Coprime qk qm := Nat.coprime_div_gcd_div_gcd hd_pos
  have hnot_2_qk : ¬ 2 ∣ qk := by
    intro h2
    have h2u1_k : 2 ^ (u + 1) ∣ k := by
      rw [← hkq, pow_succ]
      exact Nat.mul_dvd_mul h2u_d h2
    exact not_pow_succ_padicValNat_two_dvd hk h2u1_k
  have h2_qm : 2 ∣ qm := by
    obtain ⟨d0, hd0⟩ := h2u_d
    have hd0_odd : ¬ 2 ∣ d0 := by
      intro h2
      apply hnot_2u1_d
      rw [hd0, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ u) h2
    have h2u1_m : 2 ^ (u + 1) ∣ m :=
      dvd_trans (Nat.pow_dvd_pow 2 hlt) (pow_padicValNat_two_dvd m)
    rw [← hmq, hd0, pow_succ, mul_assoc,
      Nat.mul_dvd_mul_iff_left (pow_pos two_pos u)] at h2u1_m
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hd0_odd).dvd_of_dvd_mul_left h2u1_m
  obtain ⟨r, hr⟩ : ∃ r, qk = 2 * r + 1 := by
    rcases Nat.mod_two_eq_zero_or_one qk with h0 | h1
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnot_2_qk
    · exact ⟨qk / 2, by omega⟩
  obtain ⟨s, hs⟩ := h2_qm
  have hgcd2 : Nat.gcd (2 * k) m = 2 * d := by
    have hcop_qk_s : Nat.Coprime qk s := by
      rw [hs] at hcop_q
      exact hcop_q.of_dvd_right (dvd_mul_left s 2)
    calc Nat.gcd (2 * k) m
        = Nat.gcd ((2 * d) * qk) ((2 * d) * s) := by
          rw [← hkq, ← hmq, hs]
          rw [show 2 * (d * qk) = 2 * d * qk by ring, show d * (2 * s) = 2 * d * s by ring]
      _ = (2 * d) * Nat.gcd qk s := Nat.gcd_mul_left (2 * d) qk s
      _ = 2 * d := by rw [hcop_qk_s.gcd_eq_one, mul_one]
  exact ⟨hgcd2, ⟨r, by rw [← hkq, hr]⟩, ⟨s, by rw [← hmq, hs]⟩⟩

private lemma gcd_pow_sub_one_pow_add_one_self_of_odd {a k : ℕ} (ha : Odd a) :
    Nat.gcd (a ^ k - 1) (a ^ k + 1) = 2 := by
  have hak_odd : Odd (a ^ k) := ha.pow
  have h2_sub : 2 ∣ a ^ k - 1 := by rcases hak_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have h2_add : 2 ∣ a ^ k + 1 := by rcases hak_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd h2_sub h2_add)
  have hdvd : Nat.gcd (a ^ k - 1) (a ^ k + 1) ∣ (a ^ k + 1) - (a ^ k - 1) :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hdiff : (a ^ k + 1) - (a ^ k - 1) = 2 := by
    have : 1 ≤ a ^ k := Nat.one_le_pow k a ha.pos
    omega
  rwa [hdiff] at hdvd

private lemma gcd_two_pow_sub_one_two_pow_add_one {k : ℕ} (hk : 0 < k) :
    Nat.gcd (2 ^ k - 1) (2 ^ k + 1) = 1 := by
  have hdvd : Nat.gcd (2 ^ k - 1) (2 ^ k + 1) ∣ (2 ^ k + 1) - (2 ^ k - 1) :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hdiff : (2 ^ k + 1) - (2 ^ k - 1) = 2 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  rw [hdiff] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact h1
  · exfalso
    have h2_sub := Nat.gcd_dvd_left (2 ^ k - 1) (2 ^ k + 1)
    rw [h2] at h2_sub
    have h1_le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2_pow : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    omega

end PowerGcdHelpers

/-!
### 1. Exact formulas for $\gcd(p^k + 1, p^m - 1)$
-/

section GcdPowAddOnePowSubOne

/-- Exact evaluation of $\gcd(p^k + 1, p^m - 1)$ for every prime $p$ and positive integers
$k, m \ge 1$. -/
theorem gcd_pow_add_one_pow_sub_one {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : 0 < m) :
    Nat.gcd (p ^ k + 1) (p ^ m - 1) =
      if p = 2 then (2 ^ Nat.gcd (2 * k) m - 1) / (2 ^ Nat.gcd k m - 1)
      else if padicValNat 2 m ≤ padicValNat 2 k then 2
      else p ^ Nat.gcd k m + 1 := by
  set g := Nat.gcd (p ^ k + 1) (p ^ m - 1)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg_dvd_gcd2 : g ∣ p ^ Nat.gcd (2 * k) m - 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one p (2 * k) m]
    exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left _ _) ⟨p ^ k - 1, pow_two_mul_sub_one p k⟩)
      (Nat.gcd_dvd_right _ _)
  by_cases hle : padicValNat 2 m ≤ padicValNat 2 k
  · -- Step 1: When `v_2(m) ≤ v_2(k)`, `gcd (2 * k) m = gcd k m` forces `g ∣ gcd (p^k - 1) _`.
    have hgcd_eq : Nat.gcd (2 * k) m = Nat.gcd k m :=
      gcd_two_mul_left_eq_of_padicValNat_le hm hle
    have hg_dvd_sub : g ∣ p ^ k - 1 := by
      rw [hgcd_eq] at hg_dvd_gcd2
      exact dvd_trans hg_dvd_gcd2 (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_left k m))
    have hg_dvd_pair : g ∣ Nat.gcd (p ^ k - 1) (p ^ k + 1) :=
      Nat.dvd_gcd hg_dvd_sub (Nat.gcd_dvd_left _ _)
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      rw [hgcd_eq, Nat.div_self (Nat.sub_pos_of_lt
        (Nat.one_lt_pow (Nat.gcd_pos_of_pos_left m hk).ne' (by decide)))]
      rw [gcd_two_pow_sub_one_two_pow_add_one hk] at hg_dvd_pair
      exact Nat.dvd_one.mp hg_dvd_pair
    · simp only [hp2, ↓reduceIte, hle]
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      rw [gcd_pow_sub_one_pow_add_one_self_of_odd hp_odd] at hg_dvd_pair
      refine Nat.dvd_antisymm hg_dvd_pair (Nat.dvd_gcd ?_ ?_)
      · rcases hp_odd.pow (n := k) with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      · rcases hp_odd.pow (n := m) with ⟨t, ht⟩; exact ⟨t, by omega⟩
  · -- Step 2: When `v_2(k) < v_2(m)`, `p^d + 1` divides `g` with quotient `q = 1`.
    push Not at hle
    obtain ⟨hgcd2, ⟨r, hr⟩, ⟨s, hs⟩⟩ := gcd_two_mul_left_spec_of_padicValNat_lt hk hle
    set d := Nat.gcd k m
    obtain ⟨M, hM_eq, hM_odd⟩ := exists_pow_mul_odd_add_one_eq hp1 d r
    have hd_add_k : p ^ d + 1 ∣ p ^ k + 1 := ⟨M, by rw [hr, hM_eq]⟩
    have hd_add_m : p ^ d + 1 ∣ p ^ m - 1 := by
      rw [hs]; exact pow_add_one_dvd_pow_mul_even_sub_one p d s
    obtain ⟨q, hq⟩ := Nat.dvd_gcd hd_add_k hd_add_m
    have hq' : g = (p ^ d + 1) * q := hq
    have hpd_pos : 0 < p ^ d + 1 := Nat.succ_pos _
    have hq_dvd_sub : q ∣ p ^ d - 1 := by
      rw [hgcd2, pow_two_mul_sub_one p d, hq'] at hg_dvd_gcd2
      exact (Nat.mul_dvd_mul_iff_left hpd_pos).mp hg_dvd_gcd2
    have hq_dvd_pair : q ∣ Nat.gcd (p ^ k - 1) (p ^ k + 1) :=
      Nat.dvd_gcd
        (dvd_trans hq_dvd_sub (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_left k m)))
        (dvd_trans ⟨p ^ d + 1, hq'.trans (mul_comm _ _)⟩ (Nat.gcd_dvd_left _ _))
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      rw [hgcd2, pow_two_mul_sub_one 2 d,
        Nat.mul_div_cancel _ (Nat.sub_pos_of_lt
          (Nat.one_lt_pow (Nat.gcd_pos_of_pos_left m hk).ne' (by decide)))]
      rw [gcd_two_pow_sub_one_two_pow_add_one hk] at hq_dvd_pair
      rw [hq', Nat.dvd_one.mp hq_dvd_pair, mul_one]
    · simp only [hp2, ↓reduceIte, not_le.mpr hle]
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      rw [gcd_pow_sub_one_pow_add_one_self_of_odd hp_odd] at hq_dvd_pair
      have hq_dvd_M : q ∣ M := by
        have hdvd_k : (p ^ d + 1) * q ∣ (p ^ d + 1) * M := by
          rw [← hq', ← hM_eq, ← hr]
          exact Nat.gcd_dvd_left _ _
        exact (Nat.mul_dvd_mul_iff_left hpd_pos).mp hdvd_k
      have hq1 : q = 1 :=
        Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr (hM_odd hp_odd)) hq_dvd_pair hq_dvd_M
      rw [hq', hq1, mul_one]

/-- Specialization of `Nat.gcd_pow_add_one_pow_sub_one` at $p = 2$ in piecewise form. -/
theorem gcd_two_pow_add_one_two_pow_sub_one {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Nat.gcd (2 ^ k + 1) (2 ^ m - 1) =
      if padicValNat 2 m ≤ padicValNat 2 k then 1 else 2 ^ Nat.gcd k m + 1 := by
  rw [gcd_pow_add_one_pow_sub_one Nat.prime_two hk hm]
  simp only [↓reduceIte]
  split_ifs with hle
  · rw [gcd_two_mul_left_eq_of_padicValNat_le hm hle,
      Nat.div_self (Nat.sub_pos_of_lt
        (Nat.one_lt_pow (Nat.gcd_pos_of_pos_left m hk).ne' (by decide)))]
  · push Not at hle
    obtain ⟨hgcd2, -, -⟩ := gcd_two_mul_left_spec_of_padicValNat_lt hk hle
    rw [hgcd2, pow_two_mul_sub_one 2 (Nat.gcd k m),
      Nat.mul_div_cancel _ (Nat.sub_pos_of_lt
        (Nat.one_lt_pow (Nat.gcd_pos_of_pos_left m hk).ne' (by decide)))]

/-- Specialization of `Nat.gcd_pow_add_one_pow_sub_one` at $p = 2$ in quotient form. -/
theorem gcd_two_pow_add_one_two_pow_sub_one_eq_div {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Nat.gcd (2 ^ k + 1) (2 ^ m - 1) =
      (2 ^ Nat.gcd (2 * k) m - 1) / (2 ^ Nat.gcd k m - 1) := by
  rw [gcd_pow_add_one_pow_sub_one Nat.prime_two hk hm]
  simp only [↓reduceIte]

end GcdPowAddOnePowSubOne

/-!
### 2. Companion power-GCD identities for odd primes
-/

section OddPrimeCompanions

private lemma two_dvd_pow_add_one_of_odd {p : ℕ} (hp : Odd p) (k : ℕ) : 2 ∣ p ^ k + 1 := by
  rcases hp.pow (n := k) with ⟨t, ht⟩
  exact ⟨t + 1, by omega⟩

private lemma two_dvd_pow_sub_one_of_odd {p : ℕ} (hp : Odd p) (k : ℕ) : 2 ∣ p ^ k - 1 := by
  rcases hp.pow (n := k) with ⟨t, ht⟩
  exact ⟨t, by omega⟩

private lemma odd_pow_mod_four {x n : ℕ} (hx : Odd x) (hn : Odd n) : x ^ n % 4 = x % 4 := by
  rcases hx with ⟨t, rfl⟩
  rcases hn with ⟨r, rfl⟩
  have hsq_mod : ((2 * t + 1) ^ 2) % 4 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
    omega
  rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq_mod, one_pow, Nat.one_mod,
    one_mul, Nat.mod_mod]

private lemma coprime_half_of_gcd_two_mul_four_mul {a b : ℕ}
    (h : Nat.gcd (2 * a) (4 * b) = 2) : Nat.Coprime a b := by
  have h1 : 2 * Nat.gcd a (2 * b) = 2 := by
    calc 2 * Nat.gcd a (2 * b)
        = Nat.gcd (2 * a) (2 * (2 * b)) := (Nat.gcd_mul_left 2 a (2 * b)).symm
      _ = Nat.gcd (2 * a) (4 * b) := by rw [show 2 * (2 * b) = 4 * b by ring]
      _ = 2 := h
  have hcop : Nat.Coprime a (2 * b) := Nat.eq_of_mul_eq_mul_left (by decide) h1
  exact hcop.of_dvd_right (dvd_mul_left b 2)

/-- Exact formula for $\gcd((p^k + 1)/2, p^m - 1)$ for every odd prime $p$ and $k, m \ge 1$.
When $v_2(m) \le v_2(k)$, the GCD equals $2$ if $4 \mid (p^k + 1)$ (i.e. $p \equiv 3 \pmod{4}$
and $k$ is odd) and $1$ otherwise; when $v_2(k) < v_2(m)$, it equals $(p^{\gcd(k, m)} + 1)/2$. -/
theorem gcd_pow_add_one_div_two_pow_sub_one {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) :
    Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) =
      if padicValNat 2 m ≤ padicValNat 2 k then
        if 4 ∣ p ^ k + 1 then 2 else 1
      else (p ^ Nat.gcd k m + 1) / 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h2_add_k : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 :=
    Nat.mul_div_cancel' (two_dvd_pow_add_one_of_odd hp_odd k)
  have h2_sub_m : 2 ∣ p ^ m - 1 := two_dvd_pow_sub_one_of_odd hp_odd m
  have hg_dvd_full : Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) ∣
      Nat.gcd (p ^ k + 1) (p ^ m - 1) := by
    conv_rhs => rw [← h2_add_k]
    exact Nat.gcd_dvd_gcd_mul_left_left ((p ^ k + 1) / 2) (p ^ m - 1) 2
  rw [gcd_pow_add_one_pow_sub_one hp hk hm] at hg_dvd_full
  simp only [hp2, ↓reduceIte] at hg_dvd_full
  split_ifs at hg_dvd_full with hle
  · -- Step 1: When `v_2(m) ≤ v_2(k)`, the GCD divides `2` and equals `2` iff `4 ∣ p^k + 1`.
    split_ifs with h4
    · refine Nat.dvd_antisymm hg_dvd_full (Nat.dvd_gcd ?_ h2_sub_m)
      obtain ⟨t, ht⟩ := h4
      exact ⟨t, by omega⟩
    · rcases (Nat.dvd_prime Nat.prime_two).mp hg_dvd_full with h1 | h2
      · exact h1
      · exfalso
        apply h4
        have h2_half := Nat.gcd_dvd_left ((p ^ k + 1) / 2) (p ^ m - 1)
        rw [h2] at h2_half
        obtain ⟨t, ht⟩ := h2_half
        exact ⟨t, by omega⟩
  · -- Step 2: When `v_2(k) < v_2(m)`, `(p^d + 1) / 2` divides the GCD with odd cofactor `q = 1`.
    push Not at hle
    simp only [not_le.mpr hle, ↓reduceIte]
    set d := Nat.gcd k m
    obtain ⟨-, ⟨r, hr⟩, ⟨s, hs⟩⟩ := gcd_two_mul_left_spec_of_padicValNat_lt hk hle
    obtain ⟨M, hM_eq, hM_odd⟩ := exists_pow_mul_odd_add_one_eq hp.one_lt.le d r
    have h2_add_d : 2 * ((p ^ d + 1) / 2) = p ^ d + 1 :=
      Nat.mul_div_cancel' (two_dvd_pow_add_one_of_odd hp_odd d)
    have hhalf_eq : (p ^ k + 1) / 2 = ((p ^ d + 1) / 2) * M := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := h2_add_k
        _ = (p ^ d + 1) * M := by rw [hr, hM_eq]
        _ = 2 * (((p ^ d + 1) / 2) * M) := by rw [← mul_assoc, h2_add_d]
    have hhalf_dvd_k : (p ^ d + 1) / 2 ∣ (p ^ k + 1) / 2 := ⟨M, hhalf_eq⟩
    have hhalf_dvd_m : (p ^ d + 1) / 2 ∣ p ^ m - 1 :=
      dvd_trans ⟨2, h2_add_d.symm.trans (mul_comm _ _)⟩
        (hs ▸ pow_add_one_dvd_pow_mul_even_sub_one p d s)
    obtain ⟨q, hq⟩ := Nat.dvd_gcd hhalf_dvd_k hhalf_dvd_m
    have hhalf_pos : 0 < (p ^ d + 1) / 2 := by
      have : 2 ≤ p ^ d + 1 := by
        have := Nat.one_le_pow d p hp.one_lt.le
        omega
      omega
    have hq_dvd_two : q ∣ 2 := by
      have hdvd2 : ((p ^ d + 1) / 2) * q ∣ ((p ^ d + 1) / 2) * 2 := by
        rw [← hq, mul_comm _ 2, h2_add_d]
        exact hg_dvd_full
      exact (Nat.mul_dvd_mul_iff_left hhalf_pos).mp hdvd2
    have hq_dvd_M : q ∣ M := by
      have hdvdM : ((p ^ d + 1) / 2) * q ∣ ((p ^ d + 1) / 2) * M := by
        rw [← hq, ← hhalf_eq]
        exact Nat.gcd_dvd_left _ _
      exact (Nat.mul_dvd_mul_iff_left hhalf_pos).mp hdvdM
    have hq1 : q = 1 :=
      Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr (hM_odd hp_odd)) hq_dvd_two hq_dvd_M
    rw [hq, hq1, mul_one]

/-- Simplified form of `Nat.gcd_pow_add_one_div_two_pow_sub_one` when $4 \nmid (p^k + 1)$. -/
theorem gcd_pow_add_one_div_two_pow_sub_one_of_not_four_dvd {p k m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hm : 0 < m) (h4 : ¬ 4 ∣ p ^ k + 1) :
    Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) =
      if padicValNat 2 m ≤ padicValNat 2 k then 1 else (p ^ Nat.gcd k m + 1) / 2 := by
  rw [gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm]
  simp only [h4, ↓reduceIte]

/-- Simplified form of `Nat.gcd_pow_add_one_div_two_pow_sub_one` when $p^k \equiv 1 \pmod{4}$. -/
theorem gcd_pow_add_one_div_two_pow_sub_one_of_modEq_one {p k m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hm : 0 < m) (hmod : p ^ k ≡ 1 [MOD 4]) :
    Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) =
      if padicValNat 2 m ≤ padicValNat 2 k then 1 else (p ^ Nat.gcd k m + 1) / 2 := by
  refine gcd_pow_add_one_div_two_pow_sub_one_of_not_four_dvd hp hp2 hk hm fun h4 ↦ ?_
  have hmod_val : p ^ k % 4 = 1 := hmod
  omega

/-- For an odd prime $p$ and $k, m \ge 1$ with $v_2(k) = v_2(m)$, $\gcd(p^k - 1, p^m + 1) = 2$. -/
theorem gcd_pow_sub_one_pow_add_one_of_padicValNat_eq {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hv : padicValNat 2 k = padicValNat 2 m) :
    Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 := by
  rw [Nat.gcd_comm, gcd_pow_add_one_pow_sub_one hp hm hk]
  simp only [hp2, ↓reduceIte, hv.le]

/-- For an odd prime $p$ and $k, m \ge 1$ with $v_2(k) = v_2(m)$ and $p^m \equiv 1 \pmod{4}$,
$\gcd((p^k - 1)/2, p^m + 1) = 2$. -/
theorem gcd_pow_sub_one_div_two_pow_add_one_of_padicValNat_eq {p k m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hm : 0 < m) (hv : padicValNat 2 k = padicValNat 2 m)
    (hmod : p ^ m ≡ 1 [MOD 4]) :
    Nat.gcd ((p ^ k - 1) / 2) (p ^ m + 1) = 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h4_sub_k : 4 ∣ p ^ k - 1 := by
    by_cases hk_even : Even k
    · rcases hk_even with ⟨r, rfl⟩
      rcases hp_odd.pow (n := r) with ⟨u, hu⟩
      have hsq : p ^ (r + r) = (2 * u + 1) ^ 2 := by
        rw [← two_mul, mul_comm 2 r, pow_mul, hu]
      refine ⟨u ^ 2 + u, ?_⟩
      have : (2 * u + 1) ^ 2 = 4 * (u ^ 2 + u) + 1 := by ring
      omega
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
      have hm_odd : Odd m := by
        refine Nat.not_even_iff_odd.mp fun hm_even ↦ hk_even ?_
        have h2m : 2 ^ 1 ∣ m := pow_one 2 ▸ even_iff_two_dvd.mp hm_even
        rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hm.ne', ← padicValNat_def, ← hv,
          padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne', pow_one] at h2m
        exact even_iff_two_dvd.mpr h2m
      have hpow_m : p ^ m % 4 = p % 4 := odd_pow_mod_four hp_odd hm_odd
      have hpow_k : p ^ k % 4 = p % 4 := odd_pow_mod_four hp_odd hk_odd
      have hmod_val : p ^ m % 4 = 1 := hmod
      exact ⟨(p ^ k - 1) / 4, by omega⟩
  have h2_half : 2 ∣ (p ^ k - 1) / 2 := by
    obtain ⟨t, ht⟩ := h4_sub_k
    exact ⟨t, by omega⟩
  have hgcd2 : Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 :=
    gcd_pow_sub_one_pow_add_one_of_padicValNat_eq hp hp2 hk hm hv
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd h2_half (two_dvd_pow_add_one_of_odd hp_odd m))
  conv_rhs =>
    rw [← hgcd2, ← Nat.mul_div_cancel' (two_dvd_pow_sub_one_of_odd hp_odd k)]
  exact Nat.gcd_dvd_gcd_mul_left_left ((p ^ k - 1) / 2) (p ^ m + 1) 2

private lemma padicValNat_two_eq_zero_of_modEq_three {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hmod : p ^ k ≡ 3 [MOD 4]) :
    padicValNat 2 k = 0 := by
  by_contra hne
  have h2_k : 2 ∣ k := by
    have hle : 1 ≤ padicValNat 2 k := Nat.one_le_iff_ne_zero.mpr hne
    rw [padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne', pow_one] at hle
    exact hle
  obtain ⟨r, rfl⟩ := h2_k
  rcases hp.odd_of_ne_two hp2 |>.pow (n := r) with ⟨u, hu⟩
  have hmod_val : p ^ (2 * r) % 4 = 3 := hmod
  rw [mul_comm 2 r, pow_mul, hu] at hmod_val
  have hsq : (2 * u + 1) ^ 2 = 4 * (u ^ 2 + u) + 1 := by ring
  omega

/-- For an odd prime $p$ and $k, m \ge 1$ with $p^k \equiv 3 \pmod{4}$ and
$p^m \equiv 3 \pmod{4}$, $\gcd(2(p^k - 1), p^m + 1) = 4$. -/
theorem gcd_two_mul_pow_sub_one_pow_add_one_of_modEq_three {p k m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hm : 0 < m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) :
    Nat.gcd (2 * (p ^ k - 1)) (p ^ m + 1) = 4 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hvk : padicValNat 2 k = 0 := padicValNat_two_eq_zero_of_modEq_three hp hp2 hk hk3
  have hvm : padicValNat 2 m = 0 := padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
  have hgcd2 : Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 :=
    gcd_pow_sub_one_pow_add_one_of_padicValNat_eq hp hp2 hk hm (hvk.trans hvm.symm)
  set a := (p ^ k - 1) / 2
  have ha_eq : p ^ k - 1 = 2 * a :=
    (Nat.mul_div_cancel' (two_dvd_pow_sub_one_of_odd hp_odd k)).symm
  have h4_pm1 : 4 ∣ p ^ m + 1 := by
    have hm_val : p ^ m % 4 = 3 := hm3
    exact ⟨(p ^ m + 1) / 4, by omega⟩
  obtain ⟨b, hb⟩ := h4_pm1
  have hcop_ab : Nat.Coprime a b := coprime_half_of_gcd_two_mul_four_mul (ha_eq ▸ hb ▸ hgcd2)
  calc Nat.gcd (2 * (p ^ k - 1)) (p ^ m + 1)
      = Nat.gcd (4 * a) (4 * b) := by rw [ha_eq, hb, show 2 * (2 * a) = 4 * a by ring]
    _ = 4 * Nat.gcd a b := Nat.gcd_mul_left 4 a b
    _ = 4 := by rw [hcop_ab.gcd_eq_one, mul_one]

/-- For an odd prime $p$ and $k, m \ge 1$ with $p^k \equiv 3 \pmod{4}$ and
$p^m \equiv 3 \pmod{4}$, $\gcd((p^k - 1)(p^m - 1), p^m + 1) = 4$. -/
theorem gcd_pow_sub_one_mul_pow_sub_one_pow_add_one_of_modEq_three {p k m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hm : 0 < m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) :
    Nat.gcd ((p ^ k - 1) * (p ^ m - 1)) (p ^ m + 1) = 4 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hvk : padicValNat 2 k = 0 := padicValNat_two_eq_zero_of_modEq_three hp hp2 hk hk3
  have hvm : padicValNat 2 m = 0 := padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
  have hgcd_k : Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 :=
    gcd_pow_sub_one_pow_add_one_of_padicValNat_eq hp hp2 hk hm (hvk.trans hvm.symm)
  have hgcd_m : Nat.gcd (p ^ m - 1) (p ^ m + 1) = 2 :=
    gcd_pow_sub_one_pow_add_one_self_of_odd (k := m) hp_odd
  set a := (p ^ k - 1) / 2
  set c := (p ^ m - 1) / 2
  have ha_eq : p ^ k - 1 = 2 * a :=
    (Nat.mul_div_cancel' (two_dvd_pow_sub_one_of_odd hp_odd k)).symm
  have hc_eq : p ^ m - 1 = 2 * c :=
    (Nat.mul_div_cancel' (two_dvd_pow_sub_one_of_odd hp_odd m)).symm
  have h4_pm1 : 4 ∣ p ^ m + 1 := by
    have hm_val : p ^ m % 4 = 3 := hm3
    exact ⟨(p ^ m + 1) / 4, by omega⟩
  obtain ⟨b, hb⟩ := h4_pm1
  have hcop_ab : Nat.Coprime a b := coprime_half_of_gcd_two_mul_four_mul (ha_eq ▸ hb ▸ hgcd_k)
  have hcop_cb : Nat.Coprime c b := coprime_half_of_gcd_two_mul_four_mul (hc_eq ▸ hb ▸ hgcd_m)
  have hcop_acb : Nat.Coprime (a * c) b := hcop_ab.mul_left hcop_cb
  calc Nat.gcd ((p ^ k - 1) * (p ^ m - 1)) (p ^ m + 1)
      = Nat.gcd (4 * (a * c)) (4 * b) := by
        rw [ha_eq, hc_eq, hb, show 2 * a * (2 * c) = 4 * (a * c) by ring]
    _ = 4 * Nat.gcd (a * c) b := Nat.gcd_mul_left 4 (a * c) b
    _ = 4 := by rw [hcop_acb.gcd_eq_one, mul_one]

end OddPrimeCompanions

end Nat

/-!
### 3. Modular linear congruence solvability
-/

section LinearModEq

/-- A linear congruence $a x \equiv b \pmod{n}$ over $\mathbb{Z}$ admits an integer solution $x$
if and only if $\gcd(a, n)$ divides $b$. -/
theorem Int.exists_mul_modEq_iff_gcd_dvd (a b : ℤ) (n : ℕ) :
    (∃ x : ℤ, a * x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b := by
  simp_rw [Int.modEq_iff_add_fac]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a n))
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a n))
  · rintro ⟨q, rfl⟩
    refine ⟨Int.gcdA a n * q, Int.gcdB a n * q, ?_⟩
    have hbez : (Int.gcd a n : ℤ) = a * Int.gcdA a n + (n : ℤ) * Int.gcdB a n :=
      Int.gcd_eq_gcd_ab a n
    calc (Int.gcd a n : ℤ) * q
        = (a * Int.gcdA a n + (n : ℤ) * Int.gcdB a n) * q := by rw [hbez]
      _ = a * (Int.gcdA a n * q) + (n : ℤ) * (Int.gcdB a n * q) := by ring

/-- For a positive modulus $n > 0$, a natural number $a$ admits a positive modular inverse
$x > 0$ with $a x \equiv 1 \pmod{n}$ if and only if $\gcd(a, n) = 1$. -/
theorem Nat.exists_mul_modEq_one_iff_isCoprime {a n : ℕ} (hn : 0 < n) :
    (∃ x : ℕ, 0 < x ∧ a * x ≡ 1 [MOD n]) ↔ Nat.Coprime a n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, -, hx⟩
    have hz : (a : ℤ) * (x : ℤ) ≡ (1 : ℤ) [ZMOD n] := by exact_mod_cast hx
    have hdvd : (Int.gcd (a : ℤ) n : ℤ) ∣ 1 :=
      (Int.exists_mul_modEq_iff_gcd_dvd (a : ℤ) 1 n).mp ⟨(x : ℤ), hz⟩
    rw [Int.gcd_natCast_natCast, Int.ofNat_dvd_left] at hdvd
    exact Nat.dvd_one.mp hdvd
  · intro hcop
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.ne') with rfl | hn1
    · exact ⟨1, one_pos, by simp [Nat.ModEq, Nat.mod_one]⟩
    · obtain ⟨x, -, hx_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn1
      have hx_pos : 0 < x := by
        rcases eq_or_ne x 0 with rfl | hx0
        · simp at hx_mod
        · exact Nat.one_le_iff_ne_zero.mpr hx0
      refine ⟨x, hx_pos, ?_⟩
      change (a * x) % n = 1 % n
      rw [hx_mod, Nat.mod_eq_of_lt hn1]

end LinearModEq

/-!
### 4. Bijectivity of power maps over finite fields
-/

section FiniteFieldPowerBijective

namespace FiniteField

/-- Over a finite field $K$, the power map $x \mapsto x^d$ ($d > 0$) is bijective if and only if
$\gcd(d, |K| - 1) = 1$. -/
theorem bijective_pow_iff_isCoprime {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 0 < d) :
    Function.Bijective (fun x : K ↦ x ^ d) ↔ Nat.Coprime d (Nat.card K - 1) := by
  have hfn : (fun x : K ↦ x ^ d) = (fun x : K ↦ (Polynomial.X ^ d : Polynomial K).eval x) := by
    ext x
    simp
  rw [hfn, ← Polynomial.isPermutation_iff, isPermutation_X_pow_iff hd]

/-- Over a finite field $K$, the power map $x \mapsto x^d$ ($d > 0$) is injective if and only if
$\gcd(d, |K| - 1) = 1$. -/
theorem injective_pow_iff_isCoprime {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun x : K ↦ x ^ d) ↔ Nat.Coprime d (Nat.card K - 1) :=
  Finite.injective_iff_bijective.trans (bijective_pow_iff_isCoprime hd)

/-- Over a finite field $K$, the power map $x \mapsto x^d$ ($d > 0$) is surjective if and only if
$\gcd(d, |K| - 1) = 1$. -/
theorem surjective_pow_iff_isCoprime {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 0 < d) :
    Function.Surjective (fun x : K ↦ x ^ d) ↔ Nat.Coprime d (Nat.card K - 1) :=
  Finite.surjective_iff_bijective.trans (bijective_pow_iff_isCoprime hd)

end FiniteField

end FiniteFieldPowerBijective

end
