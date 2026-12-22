/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Padics.MoritaProduct

import Mathlib.NumberTheory.Wilson
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Morita's $p$-adic Gamma Modulo-$p^2$ Shift Linearity and Reflection Congruences

For every odd prime $p$, this module establishes Morita's modulo-$p^2$ shift invariance and
linearity congruences for `PadicInt.moritaSeq` and `PadicInt.moritaGamma` (following Y. Morita,
*A $p$-adic analogue of the $\Gamma$-function*, J. Fac. Sci. Univ. Tokyo 22 (1975)), together
with the resulting reflection-shift compatibility and shifted power congruences in $\mathbb{Z}_p$.

## Main declarations

* `PadicInt.moritaSeq_add_prime_modEq_sq`: modulo-$p^2$ cross-ratio shift invariance
  $g_p(n + p)\,g_p(m) \equiv g_p(n)\,g_p(m + p) \pmod{p^2}$ whenever $n \equiv m \pmod{p}$.
* `PadicInt.moritaSeq_add_mul_prime_modEq_sq`: discrete modulo-$p^2$ shift linearity
  $g_p(n + c p) - g_p(n) \equiv c\,(g_p(n + p) - g_p(n)) \pmod{p^2}$.
* `PadicInt.moritaGamma_add_mul_prime_modEq_sq`: $p$-adic shift linearity
  $\Gamma_p(x + c p) - \Gamma_p(x) \equiv
  c\,(\Gamma_p(x + p) - \Gamma_p(x)) \pmod{p^2\mathbb{Z}_p}$.
* `PadicInt.moritaGamma_mul_one_sub_shift_modEq_sq`: reflection-shift compatibility
  $\Gamma_p(1 - x)\,(\Gamma_p(x + p) - \Gamma_p(x)) \equiv
  \Gamma_p(x)\,(\Gamma_p(1 - x + p) - \Gamma_p(1 - x)) \pmod{p^2\mathbb{Z}_p}$.
* `PadicInt.moritaGamma_shift_pow_modEq_sq`: shifted power reflection congruence modulo $p^2$ for
  every $d \ge 1$.
* `PadicInt.moritaSeq_add_mul_prime_modEq_sq_five_witness`,
  `PadicInt.moritaSeq_two_add_prime_counterexample`: concrete `p = 5` non-vacuity witness and
  `p = 2` counterexample showing oddness `p ≠ 2` is essential.

## References

* Haihong He, Xiaoxia Wang, *Two curious q-supercongruences and their extensions*,
  arXiv:2304.00960 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PadicInt

section MoritaSeqCongruence

private lemma prod_add_mul_sq_zero {ι R : Type*} [DecidableEq ι] [CommRing R] {P : R}
    (hP : P ^ 2 = 0) (s : Finset ι) (f g : ι → R) :
    ∏ k ∈ s, (f k + P * g k) =
      ∏ k ∈ s, f k + P * ∑ k ∈ s, g k * ∏ i ∈ s.erase k, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hsum : ∑ k ∈ s, g k * ∏ i ∈ (insert a s).erase k, f i =
        f a * ∑ k ∈ s, g k * ∏ i ∈ s.erase k, f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ a := fun h ↦ ha (h ▸ hk)
      have her : (insert a s).erase k = insert a (s.erase k) := by
        ext i
        by_cases hia : i = a
        · simp [hia, hne.symm]
        · simp [Finset.mem_erase, Finset.mem_insert, hia]
      rw [her, Finset.prod_insert fun h ↦ ha (Finset.erase_subset _ _ h)]
      ring
    rw [hsum]
    linear_combination (g a * ∑ k ∈ s, g k * ∏ i ∈ s.erase k, f i) * hP

private lemma zmod_sum_inv_Ico {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ = 0 := by
  have hsum : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ =
      -∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ p - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk ⊢; omega
    · rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · rw [Finset.mem_Ico] at hk
      exact ⟨p - k, Finset.mem_Ico.mpr (by omega), by omega⟩
    · rw [Finset.mem_Ico] at hk
      rw [Nat.cast_sub hk.2.le, ZMod.natCast_self, zero_sub, inv_neg, neg_neg]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast, ZMod.natCast_eq_zero_iff] at h
    exact ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.out.ne_one hp2
  have hmul : (2 : ZMod p) * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp hmul).resolve_left h2

private lemma prime_dvd_sum_prod_erase {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ ∑ k ∈ Finset.Ico 1 p, ∏ i ∈ (Finset.Ico 1 p).erase k, i := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  let W : ZMod p := ∏ i ∈ Finset.Ico 1 p, (i : ZMod p)
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      ((∏ i ∈ (Finset.Ico 1 p).erase k, i : ℕ) : ZMod p) = W * ((k : ZMod p))⁻¹ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hknz : (k : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2
    have hmul : (k : ZMod p) * ((∏ i ∈ (Finset.Ico 1 p).erase k, i : ℕ) : ZMod p) = W := by
      rw [Nat.cast_prod]
      exact Finset.mul_prod_erase (Finset.Ico 1 p) (fun i ↦ (i : ZMod p))
        (Finset.mem_Ico.mpr hk)
    refine mul_left_cancel₀ hknz ?_
    rw [hmul, mul_left_comm, mul_inv_cancel₀ hknz, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, zmod_sum_inv_Ico hp2, mul_zero]

private lemma prod_Ico_shift_eq {M : Type*} [CommMonoid M] {p : ℕ} (hp : p.Prime)
    (n : ℕ) (f : ℕ → M) :
    ∏ j ∈ (Finset.Ico n (n + p)).filter (fun j ↦ ¬ p ∣ j), f j =
      ∏ k ∈ Finset.Ico 1 p, f (k + p * (if k < n % p then n / p + 1 else n / p)) := by
  let a := n / p
  let b := n % p
  have hn : a * p + b = n := Nat.div_add_mod' n p
  have hb : b < p := Nat.mod_lt n hp.pos
  let c : ℕ → ℕ := fun k ↦ if k < b then a + 1 else a
  symm
  refine Finset.prod_bij (fun k _ ↦ k + p * c k) (fun k hk ↦ ?_)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [c]; split_ifs with hkb <;> rw [← hn] <;> nlinarith
    · dsimp [c]; split_ifs with hkb <;> rw [← hn] <;> nlinarith
    · rw [Nat.dvd_add_left (dvd_mul_right p _)]
      exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2
  · rw [Finset.mem_Ico] at hk₁ hk₂
    have hmod := congrArg (· % p) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hk₁.2, Nat.mod_eq_of_lt hk₂.2] at hmod
    exact hmod
  · rw [Finset.mem_filter, Finset.mem_Ico] at hj
    let q := j / p
    let k := j % p
    have hj_eq : q * p + k = j := Nat.div_add_mod' j p
    have hk_lt : k < p := Nat.mod_lt j hp.pos
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ hj.2 (Nat.dvd_of_mod_eq_zero h0)
    have hq_eq : c k = q := by
      dsimp [c]
      split_ifs with hkb
      · have h1 : a + 1 ≤ q := by_contra fun h ↦ by
          have := Nat.mul_le_mul_right p (show q ≤ a by omega); omega
        have h2 : q ≤ a + 1 := by_contra fun h ↦ by
          have := Nat.mul_le_mul_right p (show a + 2 ≤ q by omega); nlinarith
        omega
      · have h1 : a ≤ q := by_contra fun h ↦ by
          have := Nat.mul_le_mul_right p (show q + 1 ≤ a by omega); nlinarith
        have h2 : q ≤ a := by_contra fun h ↦ by
          have := Nat.mul_le_mul_right p (show a + 1 ≤ q by omega); nlinarith
        omega
    refine ⟨k, Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩, ?_⟩
    rw [hq_eq]
    nlinarith

private lemma prod_Ico_add_prime_zmod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    (∏ j ∈ (Finset.Ico n (n + p)).filter (fun j ↦ ¬ p ∣ j), (j : ZMod (p ^ 2))) =
      ∏ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * ∑ k ∈ Finset.Ico 1 p,
          (if k < n % p then (1 : ZMod (p ^ 2)) else 0) *
            ∏ i ∈ (Finset.Ico 1 p).erase k, (i : ZMod (p ^ 2)) := by
  rw [prod_Ico_shift_eq hp n (fun j ↦ (j : ZMod (p ^ 2)))]
  have hcast : ∀ k ∈ Finset.Ico 1 p,
      ((k + p * (if k < n % p then n / p + 1 else n / p) : ℕ) : ZMod (p ^ 2)) =
        (k : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) *
          ((n / p : ZMod (p ^ 2)) + if k < n % p then (1 : ZMod (p ^ 2)) else 0) := by
    intro k _
    split_ifs <;> push_cast <;> ring
  rw [Finset.prod_congr rfl hcast]
  have hp_sq : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [prod_add_mul_sq_zero hp_sq]
  have hsplit :
      ∑ k ∈ Finset.Ico 1 p,
          ((n / p : ZMod (p ^ 2)) + if k < n % p then (1 : ZMod (p ^ 2)) else 0) *
            ∏ i ∈ (Finset.Ico 1 p).erase k, (i : ZMod (p ^ 2)) =
        (n / p : ZMod (p ^ 2)) *
            ((∑ k ∈ Finset.Ico 1 p, ∏ i ∈ (Finset.Ico 1 p).erase k, i : ℕ) : ZMod (p ^ 2)) +
          ∑ k ∈ Finset.Ico 1 p,
            (if k < n % p then (1 : ZMod (p ^ 2)) else 0) *
              ∏ i ∈ (Finset.Ico 1 p).erase k, (i : ZMod (p ^ 2)) := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hsplit, mul_add]
  obtain ⟨t, ht⟩ := prime_dvd_sum_prod_erase hp hp2
  have hzero : (p : ZMod (p ^ 2)) *
      ((n / p : ZMod (p ^ 2)) *
        ((∑ k ∈ Finset.Ico 1 p, ∏ i ∈ (Finset.Ico 1 p).erase k, i : ℕ) : ZMod (p ^ 2))) = 0 := by
    rw [ht]
    calc
      (p : ZMod (p ^ 2)) * ((n / p : ZMod (p ^ 2)) * ((p * t : ℕ) : ZMod (p ^ 2)))
        = (n / p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) ^ 2 := by
          push_cast; ring
      _ = 0 := by rw [hp_sq, mul_zero]
  rw [hzero, zero_add]

private lemma prod_Ico_add_prime_zmod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∏ j ∈ (Finset.Ico n (n + p)).filter (fun j ↦ ¬ p ∣ j), (j : ZMod p)) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [prod_Ico_shift_eq hp n (fun j ↦ (j : ZMod p))]
  have hcast : ∀ k ∈ Finset.Ico 1 p,
      ((k + p * (if k < n % p then n / p + 1 else n / p) : ℕ) : ZMod p) = (k : ZMod p) := by
    intro k _
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [Finset.prod_congr rfl hcast, ← Nat.cast_prod]
  have hfact : ∏ k ∈ Finset.Ico 1 p, k = (p - 1).factorial := by
    rw [← Nat.sub_add_cancel hp.pos, Finset.prod_Ico_id_eq_factorial]
    simp
  rw [hfact, ZMod.wilsons_lemma]

/-- **Morita's modulo-`p^2` cross-ratio shift invariance**: for any odd prime `p` and natural
numbers `n, m` with `n % p = m % p`,
`moritaSeq p (n + p) * moritaSeq p m ≡ moritaSeq p n * moritaSeq p (m + p) [ZMOD p ^ 2]`. -/
theorem moritaSeq_add_prime_modEq_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n m : ℕ}
    (hnm : n % p = m % p) :
    moritaSeq p (n + p) * moritaSeq p m ≡
      moritaSeq p n * moritaSeq p (m + p) [ZMOD (p ^ 2 : ℤ)] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_mul,
    moritaSeq_add p n p, moritaSeq_add p m p]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod,
    Int.cast_natCast]
  rw [prod_Ico_add_prime_zmod_sq hp hp2 n, prod_Ico_add_prime_zmod_sq hp hp2 m, hnm]
  ring

/-- **Morita's modulo-`p^2` discrete shift linearity**: for any odd prime `p` and natural numbers
`n, c`, `(p ^ 2 : ℤ)` divides
`moritaSeq p (n + c * p) - moritaSeq p n - c * (moritaSeq p (n + p) - moritaSeq p n)`. -/
theorem moritaSeq_add_mul_prime_modEq_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n c : ℕ) :
    (p ^ 2 : ℤ) ∣
      moritaSeq p (n + c * p) - moritaSeq p n -
        (c : ℤ) * (moritaSeq p (n + p) - moritaSeq p n) := by
  let P : ℕ → ℤ := fun k ↦ ∏ j ∈ (Finset.Ico k (k + p)).filter (fun j ↦ ¬ p ∣ j), (j : ℤ)
  let Q : ℤ := (-1 : ℤ) ^ p * P n
  have hQ_step : moritaSeq p (n + p) = Q * moritaSeq p n := moritaSeq_add p n p
  have hQ_step_mod :
      (moritaSeq p (n + p) : ZMod (p ^ 2)) =
        (Q : ZMod (p ^ 2)) * (moritaSeq p n : ZMod (p ^ 2)) := by
    rw [hQ_step, Int.cast_mul]
  have hP_mod (j : ℕ) : (P (n + j * p) : ZMod (p ^ 2)) = (P n : ZMod (p ^ 2)) := by
    dsimp [P]
    simp only [Int.cast_prod, Int.cast_natCast]
    rw [prod_Ico_add_prime_zmod_sq hp hp2 (n + j * p), prod_Ico_add_prime_zmod_sq hp hp2 n,
      Nat.add_mul_mod_self_right]
  have hpow (k : ℕ) :
      (moritaSeq p (n + k * p) : ZMod (p ^ 2)) =
        (Q : ZMod (p ^ 2)) ^ k * (moritaSeq p n : ZMod (p ^ 2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) * p = (n + k * p) + p by ring, moritaSeq_add p (n + k * p) p]
      change (((-1 : ℤ) ^ p * P (n + k * p) * moritaSeq p (n + k * p) : ℤ) : ZMod (p ^ 2)) = _
      rw [Int.cast_mul, Int.cast_mul, hP_mod k, ih]
      dsimp [Q]
      rw [Int.cast_mul, pow_succ']
      ring
  have hQ_mod_p : ((Q - 1 : ℤ) : ZMod p) = 0 := by
    dsimp [Q, P]
    rw [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_prod]
    simp only [Int.cast_natCast]
    rw [prod_Ico_add_prime_zmod hp n, (hp.eq_two_or_odd'.resolve_left hp2).neg_one_pow]
    ring
  have hp_dvd : (p : ℤ) ∣ Q - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q - 1) p).mp hQ_mod_p
  let d : ZMod (p ^ 2) := ((Q - 1 : ℤ) : ZMod (p ^ 2))
  have hd_sq : d ^ 2 = 0 := by
    dsimp [d]
    rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast pow_dvd_pow_of_dvd hp_dvd 2
  have hQ_eq : (Q : ZMod (p ^ 2)) = 1 + d := by
    dsimp [d]
    rw [Int.cast_sub, Int.cast_one, add_sub_cancel]
  have hQc : (Q : ZMod (p ^ 2)) ^ c = 1 + (c : ZMod (p ^ 2)) * d := by
    rw [hQ_eq]
    induction c with
    | zero => simp
    | succ c ih =>
      simp only [pow_succ, ih, Nat.cast_add, Nat.cast_one]
      linear_combination (c : ZMod (p ^ 2)) * hd_sq
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast, Int.cast_sub, hpow c, hQ_step_mod, hQc, hQ_eq]
  ring

end MoritaSeqCongruence

section MoritaGammaCongruence

private lemma pow_dvd_moritaGamma_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {x y : ℤ_[p]} (h : (p : ℤ_[p]) ^ m ∣ x - y) :
    (p : ℤ_[p]) ^ m ∣ moritaGamma x - moritaGamma y := by
  rw [← Ideal.mem_span_singleton, ← norm_le_pow_iff_mem_span_pow] at h ⊢
  exact (norm_moritaGamma_sub_le hp2 x y).trans h

private lemma appr_add_p_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    (x + (p : ℤ_[p])).appr 1 = x.appr 1 := by
  have hp : p.Prime := Fact.out
  have hmod := appr_add_modEq x (p : ℤ_[p]) 1
  have h0 : ((p : ℤ_[p])).appr 1 = 0 := by
    simpa only [pow_one] using appr_natCast_pow_of_le (p := p) (m := 1) (n := 1) le_rfl
  rw [pow_one, h0, add_zero] at hmod
  have h1 : (x + (p : ℤ_[p])).appr 1 < p := ((x + (p : ℤ_[p])).appr_lt 1).trans_eq (pow_one p)
  have h2 : x.appr 1 < p := (x.appr_lt 1).trans_eq (pow_one p)
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact hmod

private lemma moritaReflectionRep_add_p {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    moritaReflectionRep (x + (p : ℤ_[p])) = moritaReflectionRep x := by
  rw [moritaReflectionRep_def, moritaReflectionRep_def, appr_add_p_one]

private lemma pow_succ_add_dvd_sq {p : ℕ} [Fact p.Prime] (a b : ℤ_[p])
    (hb : (p : ℤ_[p]) ∣ b) (k : ℕ) :
    (p : ℤ_[p]) ^ 2 ∣
      (a + b) ^ (k + 1) - (a ^ (k + 1) + ((k + 1 : ℕ) : ℤ_[p]) * a ^ k * b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb2 : (p : ℤ_[p]) ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hb 2
    have hid :
        (a + b) ^ (k + 2) - (a ^ (k + 2) + ((k + 2 : ℕ) : ℤ_[p]) * a ^ (k + 1) * b) =
          ((a + b) ^ (k + 1) - (a ^ (k + 1) + ((k + 1 : ℕ) : ℤ_[p]) * a ^ k * b)) * (a + b) +
            ((k + 1 : ℕ) : ℤ_[p]) * a ^ k * b ^ 2 := by
      push_cast
      ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hb2 _)

/-- **Morita's modulo-`p^2` shift linearity in `ℤ_[p]`**: for every odd prime `p` and all
`x, c : ℤ_[p]`,
`(p : ℤ_[p]) ^ 2 ∣ moritaGamma (x + c * p) - moritaGamma x - c * (moritaGamma (x + p) - Γ_p x)`.
-/
theorem moritaGamma_add_mul_prime_modEq_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x c : ℤ_[p]) :
    (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma x -
        c * (moritaGamma (x + (p : ℤ_[p])) - moritaGamma x) := by
  have hp : p.Prime := Fact.out
  let n : ℕ := x.appr 2
  let k : ℕ := c.appr 2
  have hx : (p : ℤ_[p]) ^ 2 ∣ x - (n : ℤ_[p]) := dvd_sub_appr x 2
  have hc : (p : ℤ_[p]) ^ 2 ∣ c - (k : ℤ_[p]) := dvd_sub_appr c 2
  have h1 : (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma ((n + k * p : ℕ) : ℤ_[p]) := by
    refine pow_dvd_moritaGamma_sub hp2 ?_
    rw [show x + c * (p : ℤ_[p]) - ((n + k * p : ℕ) : ℤ_[p]) =
        (x - (n : ℤ_[p])) + (c - (k : ℤ_[p])) * (p : ℤ_[p]) by push_cast; ring]
    exact dvd_add hx (dvd_mul_of_dvd_left hc _)
  have h2 : (p : ℤ_[p]) ^ 2 ∣ moritaGamma x - moritaGamma (n : ℤ_[p]) :=
    pow_dvd_moritaGamma_sub hp2 hx
  have h3 : (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (x + (p : ℤ_[p])) - moritaGamma ((n + p : ℕ) : ℤ_[p]) := by
    refine pow_dvd_moritaGamma_sub hp2 ?_
    rw [show x + (p : ℤ_[p]) - ((n + p : ℕ) : ℤ_[p]) = x - (n : ℤ_[p]) by push_cast; ring]
    exact hx
  have hnat : (p : ℤ_[p]) ^ 2 ∣
      moritaGamma ((n + k * p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p]) -
        (k : ℤ_[p]) * (moritaGamma ((n + p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p])) := by
    have hz := (pow_p_dvd_int_iff (p := p) 2 _).mpr (moritaSeq_add_mul_prime_modEq_sq hp hp2 n k)
    simpa only [moritaGamma_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hz
  have hid :
      moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma x -
          c * (moritaGamma (x + (p : ℤ_[p])) - moritaGamma x) =
        (moritaGamma (x + c * (p : ℤ_[p])) - moritaGamma ((n + k * p : ℕ) : ℤ_[p])) -
          (moritaGamma x - moritaGamma (n : ℤ_[p])) -
          (c - (k : ℤ_[p])) * (moritaGamma (x + (p : ℤ_[p])) - moritaGamma x) -
          (k : ℤ_[p]) *
            ((moritaGamma (x + (p : ℤ_[p])) - moritaGamma ((n + p : ℕ) : ℤ_[p])) -
              (moritaGamma x - moritaGamma (n : ℤ_[p]))) +
          (moritaGamma ((n + k * p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p]) -
            (k : ℤ_[p]) * (moritaGamma ((n + p : ℕ) : ℤ_[p]) - moritaGamma (n : ℤ_[p]))) := by
    ring
  rw [hid]
  exact dvd_add
    (dvd_sub (dvd_sub (dvd_sub h1 h2) (dvd_mul_of_dvd_left hc _))
      (dvd_mul_of_dvd_right (dvd_sub h3 h2) _))
    hnat

/-- **Morita's modulo-`p^2` reflection-shift compatibility**: for every odd prime `p` and
`x : ℤ_[p]`,
`(p : ℤ_[p]) ^ 2 ∣ Γ_p(1 - x) (Γ_p(x + p) - Γ_p(x)) - Γ_p(x) (Γ_p(1 - x + p) - Γ_p(1 - x))`. -/
theorem moritaGamma_mul_one_sub_shift_modEq_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (1 - x) * (moritaGamma (x + (p : ℤ_[p])) - moritaGamma x) -
        moritaGamma x * (moritaGamma (1 - x + (p : ℤ_[p])) - moritaGamma (1 - x)) := by
  let g := moritaGamma x
  let h := moritaGamma (1 - x)
  let dg := moritaGamma (x + (p : ℤ_[p])) - g
  let dh := moritaGamma (1 - x + (p : ℤ_[p])) - h
  have href : moritaGamma (x + (p : ℤ_[p])) * moritaGamma (1 - (x + (p : ℤ_[p]))) = g * h := by
    rw [moritaGamma_mul_one_sub hp2 (x + (p : ℤ_[p])), moritaReflectionRep_add_p,
      ← moritaGamma_mul_one_sub hp2 x]
  have hshift : (p : ℤ_[p]) ^ 2 ∣ moritaGamma (1 - (x + (p : ℤ_[p]))) - (h - dh) := by
    have h0 := moritaGamma_add_mul_prime_modEq_sq hp2 (1 - x) (-1)
    rw [show (1 - x) + (-1 : ℤ_[p]) * (p : ℤ_[p]) = 1 - (x + (p : ℤ_[p])) by ring] at h0
    rwa [show moritaGamma (1 - (x + (p : ℤ_[p]))) - moritaGamma (1 - x) -
        (-1 : ℤ_[p]) * (moritaGamma (1 - x + (p : ℤ_[p])) - moritaGamma (1 - x)) =
      moritaGamma (1 - (x + (p : ℤ_[p]))) - (h - dh) by dsimp [h, dh]; ring] at h0
  have hdg : (p : ℤ_[p]) ∣ dg := by
    simpa only [pow_one] using
      pow_dvd_moritaGamma_sub hp2 (m := 1) (show (p : ℤ_[p]) ^ 1 ∣ (x + (p : ℤ_[p])) - x by
        rw [pow_one, add_sub_cancel_left])
  have hdh : (p : ℤ_[p]) ∣ dh := by
    simpa only [pow_one] using
      pow_dvd_moritaGamma_sub hp2 (m := 1)
        (show (p : ℤ_[p]) ^ 1 ∣ (1 - x + (p : ℤ_[p])) - (1 - x) by
          rw [pow_one, add_sub_cancel_left])
  have hdvd_prod : (p : ℤ_[p]) ^ 2 ∣ dg * dh := by
    rw [sq]
    exact mul_dvd_mul hdg hdh
  have hid :
      h * dg - g * dh =
        moritaGamma (x + (p : ℤ_[p])) * ((h - dh) - moritaGamma (1 - (x + (p : ℤ_[p])))) +
          dg * dh := by
    calc
      h * dg - g * dh
        = (g + dg) * (h - dh) - g * h + dg * dh := by ring
      _ = moritaGamma (x + (p : ℤ_[p])) * (h - dh) -
            moritaGamma (x + (p : ℤ_[p])) * moritaGamma (1 - (x + (p : ℤ_[p]))) + dg * dh := by
          rw [href]; dsimp [dg]; ring
      _ = moritaGamma (x + (p : ℤ_[p])) * ((h - dh) - moritaGamma (1 - (x + (p : ℤ_[p])))) +
            dg * dh := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_neg.mp (by simpa only [neg_sub] using hshift)) _)
    hdvd_prod

/-- **Morita's modulo-`p^2` shifted power reflection congruence**: for every odd prime `p`,
integer `d ≥ 1`, and `x, c : ℤ_[p]`,
`(p : ℤ_[p]) ^ 2 ∣ Γ_p(x + (d - 1) c p) (-1) ^ ((d - 1) R_p(x)) -`
`Γ_p(x)^d Γ_p(1 - x + c p)^(d - 1)`. -/
theorem moritaGamma_shift_pow_modEq_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    (x c : ℤ_[p]) :
    (p : ℤ_[p]) ^ 2 ∣
      moritaGamma (x + ((d - 1 : ℕ) : ℤ_[p]) * c * (p : ℤ_[p])) *
          (-1 : ℤ_[p]) ^ ((d - 1) * moritaReflectionRep x) -
        moritaGamma x ^ d * moritaGamma (1 - x + c * (p : ℤ_[p])) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rcases m with _ | k
  · simp
  · rw [show 1 + (k + 1) - 1 = k + 1 by omega]
    let g := moritaGamma x
    let h := moritaGamma (1 - x)
    let dg := moritaGamma (x + (p : ℤ_[p])) - g
    let dh := moritaGamma (1 - x + (p : ℤ_[p])) - h
    have hg_lin : (p : ℤ_[p]) ^ 2 ∣
        moritaGamma (x + ((k + 1 : ℕ) : ℤ_[p]) * c * (p : ℤ_[p])) -
          (g + ((k + 1 : ℕ) : ℤ_[p]) * c * dg) := by
      have h0 := moritaGamma_add_mul_prime_modEq_sq hp2 x (((k + 1 : ℕ) : ℤ_[p]) * c)
      rwa [sub_sub] at h0
    have hpow_ref :
        (-1 : ℤ_[p]) ^ ((k + 1) * moritaReflectionRep x) = g ^ (k + 1) * h ^ (k + 1) := by
      rw [mul_comm, pow_mul, ← moritaGamma_mul_one_sub hp2 x, mul_pow]
    have hh_lin : (p : ℤ_[p]) ^ 2 ∣
        moritaGamma (1 - x + c * (p : ℤ_[p])) - (h + c * dh) := by
      have h0 := moritaGamma_add_mul_prime_modEq_sq hp2 (1 - x) c
      rwa [sub_sub] at h0
    have hh_pow_lin : (p : ℤ_[p]) ^ 2 ∣
        moritaGamma (1 - x + c * (p : ℤ_[p])) ^ (k + 1) - (h + c * dh) ^ (k + 1) :=
      hh_lin.trans (sub_dvd_pow_sub_pow _ _ (k + 1))
    have hdh : (p : ℤ_[p]) ∣ c * dh := by
      refine dvd_mul_of_dvd_right ?_ c
      simpa only [pow_one] using
        pow_dvd_moritaGamma_sub hp2 (m := 1)
          (show (p : ℤ_[p]) ^ 1 ∣ (1 - x + (p : ℤ_[p])) - (1 - x) by
            rw [pow_one, add_sub_cancel_left])
    have hh_binom : (p : ℤ_[p]) ^ 2 ∣
        (h + c * dh) ^ (k + 1) - (h ^ (k + 1) + ((k + 1 : ℕ) : ℤ_[p]) * h ^ k * (c * dh)) :=
      pow_succ_add_dvd_sq h (c * dh) hdh k
    have hh_pow : (p : ℤ_[p]) ^ 2 ∣
        moritaGamma (1 - x + c * (p : ℤ_[p])) ^ (k + 1) -
          (h ^ (k + 1) + ((k + 1 : ℕ) : ℤ_[p]) * h ^ k * (c * dh)) := by
      simpa only [sub_add_sub_cancel] using dvd_add hh_pow_lin hh_binom
    have hcompat : (p : ℤ_[p]) ^ 2 ∣ h * dg - g * dh :=
      moritaGamma_mul_one_sub_shift_modEq_sq hp2 x
    rw [hpow_ref]
    have hid :
        moritaGamma (x + ((k + 1 : ℕ) : ℤ_[p]) * c * (p : ℤ_[p])) * (g ^ (k + 1) * h ^ (k + 1)) -
            g ^ (1 + (k + 1)) * moritaGamma (1 - x + c * (p : ℤ_[p])) ^ (k + 1) =
          (moritaGamma (x + ((k + 1 : ℕ) : ℤ_[p]) * c * (p : ℤ_[p])) -
              (g + ((k + 1 : ℕ) : ℤ_[p]) * c * dg)) * (g ^ (k + 1) * h ^ (k + 1)) -
            g ^ (1 + (k + 1)) *
              (moritaGamma (1 - x + c * (p : ℤ_[p])) ^ (k + 1) -
                (h ^ (k + 1) + ((k + 1 : ℕ) : ℤ_[p]) * h ^ k * (c * dh))) +
            ((k + 1 : ℕ) : ℤ_[p]) * c * g ^ (k + 1) * h ^ k * (h * dg - g * dh) := by
      rw [show (1 + (k + 1) : ℕ) = k + 2 by omega]
      ring
    rw [hid]
    exact dvd_add
      (dvd_sub (dvd_mul_of_dvd_left hg_lin _) (dvd_mul_of_dvd_right hh_pow _))
      (dvd_mul_of_dvd_right hcompat _)

end MoritaGammaCongruence

section Witnesses

local instance instMoritaCongruenceFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instMoritaCongruenceFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma moritaSeq_five_two : moritaSeq 5 2 = 1 := moritaSeq_two

private lemma moritaSeq_five_seven : moritaSeq 5 7 = -144 := by
  have h3 : moritaSeq 5 3 = -2 := by
    rw [moritaSeq_succ_of_not_dvd (by decide), moritaSeq_five_two]; norm_num
  have h4 : moritaSeq 5 4 = 6 := by
    rw [moritaSeq_succ_of_not_dvd (by decide), h3]; norm_num
  have h5 : moritaSeq 5 5 = -24 := by
    rw [moritaSeq_succ_of_not_dvd (by decide), h4]; norm_num
  have h6 : moritaSeq 5 6 = 24 := by
    rw [moritaSeq_succ_of_dvd (by decide), h5]; norm_num
  rw [moritaSeq_succ_of_not_dvd (by decide), h6]; norm_num

private lemma moritaSeq_two_vals :
    moritaSeq 2 1 = -1 ∧ moritaSeq 2 3 = -1 ∧ moritaSeq 2 5 = -3 := by
  have h1 : moritaSeq 2 1 = -1 := moritaSeq_one 2
  have h2 : moritaSeq 2 2 = 1 := moritaSeq_two
  have h3 : moritaSeq 2 3 = -1 := by
    rw [moritaSeq_succ_of_dvd (by decide), h2]
  have h4 : moritaSeq 2 4 = 3 := by
    rw [moritaSeq_succ_of_not_dvd (by decide), h3]; norm_num
  have h5 : moritaSeq 2 5 = -3 := by
    rw [moritaSeq_succ_of_dvd (by decide), h4]
  exact ⟨h1, h3, h5⟩

/-- Concrete non-vacuity and nontriviality witness at `p = 5`:
exhibits nontrivial shift `¬ (25 : ℤ) ∣ moritaSeq 5 (2 + 5) - moritaSeq 5 2`, together with
concrete instances of all five modulo-`p^2` congruences on `ℤ` and `ℤ_[5]`. -/
theorem moritaSeq_add_mul_prime_modEq_sq_five_witness :
    ¬ (5 ^ 2 : ℤ) ∣ moritaSeq 5 (2 + 5) - moritaSeq 5 2 ∧
    (5 ^ 2 : ℤ) ∣
      moritaSeq 5 (2 + 2 * 5) - moritaSeq 5 2 - (2 : ℤ) * (moritaSeq 5 (2 + 5) - moritaSeq 5 2) ∧
    moritaSeq 5 (2 + 5) * moritaSeq 5 7 ≡ moritaSeq 5 2 * moritaSeq 5 (7 + 5) [ZMOD (5 ^ 2 : ℤ)] ∧
    (5 : ℤ_[5]) ^ 2 ∣
      moritaGamma (2 + (2 : ℤ_[5]) * 5) - moritaGamma 2 -
        2 * (moritaGamma (2 + 5) - moritaGamma 2) ∧
    (5 : ℤ_[5]) ^ 2 ∣
      moritaGamma (1 - (2 : ℤ_[5])) * (moritaGamma ((2 : ℤ_[5]) + 5) - moritaGamma 2) -
        moritaGamma (2 : ℤ_[5]) * (moritaGamma (1 - 2 + 5) - moritaGamma (1 - 2)) ∧
    (5 : ℤ_[5]) ^ 2 ∣
      moritaGamma (2 + ((3 - 1 : ℕ) : ℤ_[5]) * 2 * 5) *
          (-1 : ℤ_[5]) ^ ((3 - 1) * moritaReflectionRep (2 : ℤ_[5])) -
        moritaGamma (2 : ℤ_[5]) ^ 3 * moritaGamma (1 - 2 + 2 * 5) ^ (3 - 1) := by
  refine ⟨?_, moritaSeq_add_mul_prime_modEq_sq (by decide) (by decide) 2 2,
    moritaSeq_add_prime_modEq_sq (by decide) (by decide) (by decide),
    moritaGamma_add_mul_prime_modEq_sq (p := 5) (by decide) 2 2,
    moritaGamma_mul_one_sub_shift_modEq_sq (p := 5) (by decide) 2,
    moritaGamma_shift_pow_modEq_sq (p := 5) (by decide) (by decide : 1 ≤ 3) 2 2⟩
  rw [show 2 + 5 = 7 by rfl, moritaSeq_five_seven, moritaSeq_five_two]
  decide

/-- Concrete `p = 2` counterexample showing the odd-prime hypothesis `p ≠ 2` is genuinely
necessary for both cross-ratio invariance and modulo-`p^2` shift linearity on `moritaSeq` and
`moritaGamma`. -/
theorem moritaSeq_two_add_prime_counterexample :
    ¬ (moritaSeq 2 (1 + 2) * moritaSeq 2 3 ≡
        moritaSeq 2 1 * moritaSeq 2 (3 + 2) [ZMOD (2 ^ 2 : ℤ)]) ∧
    ¬ ((2 ^ 2 : ℤ) ∣
        moritaSeq 2 (1 + 2 * 2) - moritaSeq 2 1 -
          (2 : ℤ) * (moritaSeq 2 (1 + 2) - moritaSeq 2 1)) ∧
    ¬ ((2 : ℤ_[2]) ^ 2 ∣
        moritaGamma (p := 2) (1 + 2 * 2) - moritaGamma (p := 2) 1 -
          2 * (moritaGamma (p := 2) (1 + 2) - moritaGamma (p := 2) 1)) := by
  obtain ⟨h1, h3, h5⟩ := moritaSeq_two_vals
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1 + 2 = 3 by rfl, show 3 + 2 = 5 by rfl, h1, h3, h5]
    decide
  · rw [show 1 + 2 * 2 = 5 by rfl, show 1 + 2 = 3 by rfl, h1, h3, h5]
    decide
  · intro hdvd
    have hnat : ((2 : ℕ) : ℤ_[2]) ^ 2 ∣
        (((moritaSeq 2 (1 + 2 * 2) - moritaSeq 2 1 -
          (2 : ℤ) * (moritaSeq 2 (1 + 2) - moritaSeq 2 1) : ℤ) : ℤ_[2])) := by
      simpa only [← moritaGamma_natCast (p := 2), Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using hdvd
    rw [pow_p_dvd_int_iff (p := 2) 2, show 1 + 2 * 2 = 5 by rfl, show 1 + 2 = 3 by rfl,
      h1, h3, h5] at hnat
    revert hnat
    decide

end Witnesses

end PadicInt
