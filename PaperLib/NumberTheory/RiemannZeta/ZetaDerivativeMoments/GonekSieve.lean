/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.SelbergSieve

/-!
# Short-Interval Weak Brun–Titchmarsh Prime Upper Bound via Selberg's Sieve

This module establishes the weak Brun–Titchmarsh prime upper bound in short intervals
`(a, a + L]` (`L ≥ 2`) under standard Lean axioms, proved directly from Mathlib's
`BoundingSieve` / Selberg `Λ²` sieve.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.exists_card_primes_Ioc_le`: weak Brun–Titchmarsh prime upper
  bound `π(a + L) - π(a) ≤ C * L / log L` uniformly for `a : ℕ` and `L ≥ 2`.

## References

* A. Selberg, *On an elementary method in the theory of primes*, Norske Vid. Selsk. Forh.
  Trondhjem **19** (1947), 64–67.
* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemporary Mathematics **143** (1993), 395–413, Theorem 1.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Real Filter Set Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 1: Weak Brun–Titchmarsh Upper Bound via Selberg's Sieve -/

/-- The multiplicative arithmetic function `d ↦ 1 / d` (with `0 ↦ 0`) used as the local density
`ν(d)` in the Selberg sieve on integer intervals. -/
private noncomputable def invNatArith : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if d = 0 then 0 else (1 : ℝ) / (d : ℝ), by simp⟩

private lemma invNatArith_isMultiplicative : invNatArith.IsMultiplicative := by
  refine ⟨by simp [invNatArith], fun {m n} _ ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [invNatArith]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [invNatArith]
  simp only [invNatArith, ArithmeticFunction.coe_mk, mul_eq_zero, hm, hn, or_self, ↓reduceIte,
    Nat.cast_mul]
  ring

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) :
    ∀ {s : Finset ℕ}, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [hp.not_dvd_one]
  | cons a t ha ih =>
    rw [Finset.prod_cons]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_cons_self a t, h⟩
    · obtain ⟨q, hq, hpq⟩ := ih h
      exact ⟨q, Finset.mem_cons_of_mem hq, hpq⟩

private lemma prod_primes_squarefree (z : ℕ) :
    Squarefree (∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, p) := by
  have hdisj :
      ((Finset.Icc 2 z).filter Nat.Prime : Set ℕ).Pairwise fun p q ↦ Nat.Coprime p q := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hdvd : p ∣ ∏ q ∈ (Finset.Icc 2 z).filter Nat.Prime, q :=
    (dvd_mul_right p p).trans hsq
  have hp_mem : p ∈ (Finset.Icc 2 z).filter Nat.Prime := by
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
    have hq_prime := (Finset.mem_filter.mp hq).2
    have heq : p = q := ((Nat.dvd_prime hq_prime).mp hpq).resolve_left hp.ne_one
    exact heq ▸ hq
  rw [← Finset.mul_prod_erase _ _ hp_mem] at hsq
  have h1 : p ∣ ∏ q ∈ ((Finset.Icc 2 z).filter Nat.Prime).erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp h1
  have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hq_prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  exact hq_ne (((Nat.dvd_prime hq_prime).mp hpq).resolve_left hp.ne_one).symm

/-- Build the Selberg `BoundingSieve` for the interval `(a, a + L]` sifted by all primes `≤ z`. -/
private noncomputable def intervalSieve (a L z : ℕ) : BoundingSieve where
  support := Finset.Ioc a (a + L)
  prodPrimes := ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, p
  prodPrimes_squarefree := prod_primes_squarefree z
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := (L : ℝ)
  nu := invNatArith
  nu_mult := invNatArith_isMultiplicative
  nu_pos_of_prime := fun p hp _ ↦ by
    simp only [invNatArith, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    positivity
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [invNatArith, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    rw [div_lt_one (Nat.cast_pos.mpr hp.pos)]
    exact_mod_cast hp.one_lt

private lemma card_dvd_Ioc_eq_sub_div (a L d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc a (a + L)).filter (d ∣ ·)).card = (a + L) / d - a / d := by
  have hbij : ((Finset.Ioc a (a + L)).filter (d ∣ ·)).card =
      (Finset.Ioc (a / d) ((a + L) / d)).card := by
    refine Finset.card_bij (fun n _ ↦ n / d) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hIoc, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hhi⟩
      have hlt : d * (a / d) < d * (n / d) := by
        rw [Nat.mul_div_cancel' hdn]
        exact lt_of_le_of_lt (Nat.mul_div_le a d) hlo
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_filter.mp hn₁).2
      have h2 := (Finset.mem_filter.mp hn₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro k hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k hd⟩
      · have h1 : a < d * (a / d + 1) := by
          have := Nat.lt_div_mul_add (a := a) hd
          nlinarith
        have h2 : a / d + 1 ≤ k := hlo
        nlinarith
      · calc d * k ≤ d * ((a + L) / d) := Nat.mul_le_mul_left d hhi
          _ ≤ a + L := Nat.mul_div_le (a + L) d
  rw [hbij, Nat.card_Ioc]

private lemma abs_rem_intervalSieve_le_one (a L z d : ℕ) (hd : 0 < d) :
    |(intervalSieve a L z).rem d| ≤ 1 := by
  simp only [BoundingSieve.rem, BoundingSieve.multSum, intervalSieve, invNatArith,
    ArithmeticFunction.coe_mk, hd.ne', ↓reduceIte]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_dvd_Ioc_eq_sub_div a L d hd]
  have hle : a / d ≤ (a + L) / d := Nat.div_le_div_right (Nat.le_add_right a L)
  rw [Nat.cast_sub hle]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (a : ℝ) - (d : ℝ) < ((a / d : ℕ) : ℝ) * (d : ℝ) := by
    have := Nat.lt_div_mul_add (a := a) hd
    have hcast : (a : ℝ) < ((a / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast this
    linarith
  have h2 : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self a d
  have h3 : (a : ℝ) + (L : ℝ) - (d : ℝ) < (((a + L) / d : ℕ) : ℝ) * (d : ℝ) := by
    have := Nat.lt_div_mul_add (a := a + L) hd
    have hcast : ((a + L : ℕ) : ℝ) < (((a + L) / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
      exact_mod_cast this
    push_cast at hcast; linarith
  have h4 : (((a + L) / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) + (L : ℝ) := by
    have : ((a + L) / d) * d ≤ a + L := Nat.div_mul_le_self (a + L) d
    have hcast : (((a + L) / d : ℕ) : ℝ) * (d : ℝ) ≤ ((a + L : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; exact hcast
  rw [abs_le]
  have hmul_eq : (1 : ℝ) / (d : ℝ) * (L : ℝ) = (L : ℝ) / (d : ℝ) := by ring
  rw [hmul_eq]
  constructor
  · have : -1 * (d : ℝ) ≤ ((((a + L) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) *
        (d : ℝ) := by
      have : ((((a + L) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) * (d : ℝ) =
          (((a + L) / d : ℕ) : ℝ) * (d : ℝ) - ((a / d : ℕ) : ℝ) * (d : ℝ) - (L : ℝ) := by
        field_simp [hd_pos.ne']
      linarith
    exact le_of_mul_le_mul_right this hd_pos
  · have : ((((a + L) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) * (d : ℝ) ≤
        1 * (d : ℝ) := by
      have : ((((a + L) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) * (d : ℝ) =
          (((a + L) / d : ℕ) : ℝ) * (d : ℝ) - ((a / d : ℕ) : ℝ) * (d : ℝ) - (L : ℝ) := by
        field_simp [hd_pos.ne']
      linarith
    exact le_of_mul_le_mul_right this hd_pos

private lemma selbergTerms_intervalSieve_eq (a L z l : ℕ)
    (hl : l ∣ (intervalSieve a L z).prodPrimes) :
    (intervalSieve a L z).selbergTerms l = ∏ p ∈ l.primeFactors, ((p : ℝ) - 1)⁻¹ := by
  have hsq : Squarefree l := (intervalSieve a L z).squarefree_of_dvd_prodPrimes hl
  rw [BoundingSieve.selbergTerms_apply, ← (intervalSieve a L z).prod_primeFactors_nu hl,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    linarith
  simp only [intervalSieve, invNatArith, ArithmeticFunction.coe_mk, hp_prime.ne_zero, ↓reduceIte]
  field_simp [hp_ne, hp1_ne]

private lemma harmonic_ge_log (z : ℕ) (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤ ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) := by
  induction z, hz using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
      rw [← Real.log_div (by positivity) hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
        hk_pos)
      have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hstep : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) + (1 : ℝ) / (k : ℝ) := by linarith
    -- Better: use `log((k+1)/k) ≤ 1/k` via telescoping from `1` to `k`.
    -- Actually `log(k+1) - log k = -log(k/(k+1))` gives `1/(k+1)` is TOO SMALL!
    -- Wait: `log(k + 1) ≤ ∑_{m=1}^k 1/m ≤ ∑_{m=1}^{k+1} 1/m`!
    -- Let's prove the stronger `Real.log (z + 1 : ℝ) ≤ ∑ m ∈ Icc 1 z, 1 / m` directly!
    have hstrong : ∀ n : ℕ,
        Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ j ihj =>
        have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hlogd : Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ≤
            (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) hj1_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (by positivity : (0 : ℝ) < ((j + 2 : ℕ) : ℝ)) hj1_pos)
          have hsub : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 =
              (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hj1_pos.ne']; ring
          linarith
        linarith
    have hlt : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hs := hstrong (k + 1)
    rw [hIcc, Finset.sum_insert hnot] at hs
    exact hlt.trans hs

private lemma sum_selbergTerms_ge_log (a L z : ℕ) (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤
      ∑ l ∈ (intervalSieve a L z).prodPrimes.divisors.filter (· ≤ z),
        (intervalSieve a L z).selbergTerms l := by
  set s := intervalSieve a L z
  set P := s.prodPrimes
  -- Radical map `m ↦ ∏ p ∈ m.primeFactors, p` sends `Icc 1 z` into `P.divisors.filter (· ≤ z)`.
  let rad : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors, p
  have hrad_mem : ∀ m ∈ Finset.Icc 1 z, rad m ∈ P.divisors.filter (· ≤ z) := by
    intro m hm
    obtain ⟨hm1, hmz⟩ := Finset.mem_Icc.mp hm
    have hm0 : m ≠ 0 := by omega
    have hrad_dvd_m : rad m ∣ m := Nat.prod_primeFactors_dvd m
    have hrad_le : rad m ≤ z := (Nat.le_of_dvd (by omega) hrad_dvd_m).trans hmz
    have hsub : m.primeFactors ⊆ (Finset.Icc 2 z).filter Nat.Prime := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ z := (Nat.le_of_dvd (by omega) hp_dvd).trans hmz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime⟩
    have hrad_dvd_P : rad m ∣ P := Finset.prod_dvd_prod_of_subset _ _ id hsub
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, s.prodPrimes_ne_zero⟩, hrad_le⟩
  have hgroup : ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) =
      ∑ l ∈ P.divisors.filter (· ≤ z),
        ∑ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l), (1 : ℝ) / (m : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  have hfiber : ∀ l ∈ P.divisors.filter (· ≤ z),
      ∑ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l), (1 : ℝ) / (m : ℝ) ≤
        s.selbergTerms l := by
    intro l hl
    have hl_dvd : l ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
    have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl_dvd
    have hl_pf : ∀ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l),
        m.primeFactors = l.primeFactors := by
      intro m hm
      have hrad_eq : rad m = l := (Finset.mem_filter.mp hm).2
      ext p
      rw [← hrad_eq]
      have hsq_rad : Squarefree (rad m) := hrad_eq ▸ hl_sq
      simp only [Nat.mem_primeFactors, ne_eq, hsq_rad.ne_zero, not_false_eq_true, and_true]
      constructor
      · intro hp
        exact ⟨hp.1, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr hp)⟩
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
        have hq_prime := Nat.prime_of_mem_primeFactors hq
        have heq : p = q := ((Nat.dvd_prime hq_prime).mp hpq).resolve_left hp.ne_one
        exact Nat.mem_primeFactors.mp (heq ▸ hq)
    -- Map each `m` in the fiber to its exponent tuple `e : (p : ℕ) → p ∈ l.primeFactors → ℕ`.
    let B : Finset ((p : ℕ) → p ∈ l.primeFactors → ℕ) :=
      Finset.pi l.primeFactors (fun _ ↦ Finset.Icc 1 z)
    have hsum_le_pi :
        ∑ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l), (1 : ℝ) / (m : ℝ) ≤
          ∑ e ∈ B, ∏ p ∈ l.primeFactors.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (e p.val p.property) := by
      -- Direct injection from fiber into `B` preserving term values.
      let φ : ℕ → ((p : ℕ) → p ∈ l.primeFactors → ℕ) := fun m p _ ↦ m.factorization p
      have hφ_mem : ∀ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l), φ m ∈ B := by
        intro m hm
        obtain ⟨hm_Icc, _⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmz⟩ := Finset.mem_Icc.mp hm_Icc
        have hm0 : m ≠ 0 := by omega
        refine Finset.mem_pi.mpr fun p hp ↦ ?_
        have hp_m : p ∈ m.primeFactors := (hl_pf m hm).symm ▸ hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp_m
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_m
        have hpos : 1 ≤ m.factorization p := hp_prime.factorization_pos_of_dvd hm0 hp_dvd
        have hpow_le : p ^ (m.factorization p) ≤ m :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
        have hlt : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_pow_self one_lt_two
        have h2p : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        exact Finset.mem_Icc.mpr ⟨hpos, by dsimp only [φ]; omega⟩
      have hφ_inj : Set.InjOn φ ((Finset.Icc 1 z).filter (fun m ↦ rad m = l) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hm₁0 : m₁ ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1; omega
        have hm₂0 : m₂ ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1; omega
        have hpf1 := hl_pf m₁ hm₁
        have hpf2 := hl_pf m₂ hm₂
        rw [← Nat.prod_factorization_pow_eq_self hm₁0, ← Nat.prod_factorization_pow_eq_self hm₂0,
          Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization,
          hpf1, hpf2]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hval := congrFun (congrFun heq p) hp
        simpa [φ] using congrArg (p ^ ·) hval
      have hval_eq : ∀ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l),
          (1 : ℝ) / (m : ℝ) =
            ∏ p ∈ l.primeFactors.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (φ m p.val p.property) := by
        intro m hm
        have hm0 : m ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
        have hprod := Nat.prod_factorization_pow_eq_self hm0
        rw [Finsupp.prod, Nat.support_factorization, hl_pf m hm] at hprod
        have hcast : (m : ℝ) = ∏ p ∈ l.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by
          conv_lhs => rw [← hprod]
          push_cast; rfl
        rw [hcast, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_attach l.primeFactors]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        simp [φ, inv_pow, one_div]
      calc ∑ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l), (1 : ℝ) / (m : ℝ)
          = ∑ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l),
              ∏ p ∈ l.primeFactors.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (φ m p.val p.property) :=
            Finset.sum_congr rfl hval_eq
        _ = ∑ e ∈ ((Finset.Icc 1 z).filter (fun m ↦ rad m = l)).image φ,
              ∏ p ∈ l.primeFactors.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (e p.val p.property) :=
            (Finset.sum_image (f := fun e ↦ ∏ p ∈ l.primeFactors.attach,
              ((1 : ℝ) / (p.val : ℝ)) ^ (e p.val p.property))
                (fun x hx y hy hxy ↦ hφ_inj hx hy hxy)).symm
        _ ≤ ∑ e ∈ B, ∏ p ∈ l.primeFactors.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (e p.val p.property) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hφ_mem)
              (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    have hpi_eq :
        (∑ e ∈ B, ∏ p ∈ l.primeFactors.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (e p.val p.property)) =
          ∏ p ∈ l.primeFactors, ∑ k ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ k := by
      simpa [B] using (Finset.prod_sum l.primeFactors (fun _ ↦ Finset.Icc 1 z)
        (fun p k ↦ ((1 : ℝ) / (p : ℝ)) ^ k)).symm
    have hgeom : ∀ p ∈ l.primeFactors,
        ∑ k ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ k ≤ ((p : ℝ) - 1)⁻¹ := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hr_pos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := by positivity
      have hr_lt1 : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hbij : ∑ k ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ k =
          ((1 : ℝ) / (p : ℝ)) * ∑ j ∈ Finset.range z, ((1 : ℝ) / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_Icc.mp hk₁).1; have h2 := (Finset.mem_Icc.mp hk₂).1; omega
        · intro j hj; refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hj; omega⟩, by omega⟩
        · intro k hk
          have h1 := (Finset.mem_Icc.mp hk).1
          rw [← pow_succ', Nat.sub_add_cancel h1]
      rw [hbij, geom_sum_eq hr_lt1.ne]
      have h1sub : (1 : ℝ) - (1 : ℝ) / (p : ℝ) > 0 := by linarith
      have hnum : ((1 : ℝ) / (p : ℝ)) ^ z - 1 ≤ 0 := by
        have : ((1 : ℝ) / (p : ℝ)) ^ z ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
        linarith
      have hdiv : (((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1) ≤
          (1 : ℝ) / (1 - (1 : ℝ) / (p : ℝ)) := by
        rw [show (((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
            (1 - ((1 : ℝ) / (p : ℝ)) ^ z) / (1 - (1 : ℝ) / (p : ℝ)) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le z]) h1sub.le
      calc ((1 : ℝ) / (p : ℝ)) * ((((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1))
          ≤ ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (1 - (1 : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv hr_pos.le
        _ = ((p : ℝ) - 1)⁻¹ := by
            field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
    calc ∑ m ∈ (Finset.Icc 1 z).filter (fun m ↦ rad m = l), (1 : ℝ) / (m : ℝ)
        ≤ ∏ p ∈ l.primeFactors, ∑ k ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ k :=
          hsum_le_pi.trans_eq hpi_eq
      _ ≤ ∏ p ∈ l.primeFactors, ((p : ℝ) - 1)⁻¹ := by
          gcongr with p hp
          exact hgeom p hp
      _ = s.selbergTerms l := (selbergTerms_intervalSieve_eq a L z l hl_dvd).symm
  exact (harmonic_ge_log z hz).trans (hgroup ▸ Finset.sum_le_sum hfiber)

/-- **Weak Brun–Titchmarsh prime upper bound in short intervals**: there exists an absolute
constant `C > 0` such that for every `a : ℕ` and every `L ≥ 2`, the number of primes in
`(a, a + L]` is at most `C * L / log L`. -/
theorem exists_card_primes_Ioc_le :
    ∃ C > 0, ∀ (a L : ℕ), 2 ≤ L →
      (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤ C * (L : ℝ) / Real.log (L : ℝ) := by
  refine ⟨max (Real.log 256) 14, lt_max_of_lt_right (by norm_num), fun a L hL ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  by_cases hL256 : L < 256
  · have hcard : (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤ (L : ℝ) := by
      have hle : ((Finset.Ioc a (a + L)).filter Nat.Prime).card ≤ (Finset.Ioc a (a + L)).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hle
      exact_mod_cast hle
    have hlog_le : Real.log (L : ℝ) ≤ Real.log 256 :=
      Real.log_le_log hL_pos (by exact_mod_cast hL256.le)
    have hdiv : (L : ℝ) ≤ Real.log 256 * (L : ℝ) / Real.log (L : ℝ) := by
      rw [le_div_iff₀ hlogL_pos]; nlinarith
    exact hcard.trans (hdiv.trans (by gcongr; exact le_max_left _ _))
  push Not at hL256
  -- Main regime `L ≥ 256`: run Selberg's `Λ²` sieve with `z = ⌊L^(1/4)⌋₊`.
  set z : ℕ := Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ))
  have hL14_ge4 : (4 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
    have h256 : (256 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL256
    have h4eq : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    conv_lhs => rw [h4eq]
    exact Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
  have hz4 : 4 ≤ z := Nat.le_floor hL14_ge4
  have hz1 : 1 ≤ z := by omega
  have hz_le : (z : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hz_sq_le : ((z : ℝ)) ^ 2 ≤ Real.sqrt (L : ℝ) := by
    calc (z : ℝ) ^ 2 ≤ ((L : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
      _ = (L : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      _ = Real.sqrt (L : ℝ) := by rw [Real.sqrt_eq_rpow]; norm_num
  have hz_ge_L18 : (L : ℝ) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := by
    have h18_ge2 : (2 : ℝ) ≤ (L : ℝ) ^ (1 / 8 : ℝ) := by
      have h256 : (256 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL256
      have h2eq : (2 : ℝ) = (256 : ℝ) ^ (1 / 8 : ℝ) := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      conv_lhs => rw [h2eq]
      exact Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
    have hsq18 : ((L : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (L : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    have hlt : (L : ℝ) ^ (1 / 4 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2mul : 2 * (L : ℝ) ^ (1 / 8 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← hsq18, sq]; nlinarith
    have hge_half : (L : ℝ) ^ (1 / 8 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) - 1 := by linarith
    linarith
  have hlogz_ge : Real.log (L : ℝ) / 8 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hL_pos _) hz_ge_L18
    rw [Real.log_rpow hL_pos] at h1
    linarith
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  -- Build the Selberg sieve `s = intervalSieve a L z`.
  set s := intervalSieve a L z
  set P := s.prodPrimes
  set D_z : Finset ℕ := P.divisors.filter (· ≤ z)
  set G : ℝ := ∑ l ∈ D_z, s.selbergTerms l
  have hG_ge : Real.log (z : ℝ) ≤ G := sum_selbergTerms_ge_log a L z hz1
  have hG_pos : 0 < G := hlogz_pos.trans_le hG_ge
  -- Define optimal Selberg weights `w`.
  let w : ℕ → ℝ := fun d ↦
    if d ∣ P ∧ d ≤ z then
      ((μ d : ℝ) / (G * s.nu d)) * ∑ l ∈ D_z, if d ∣ l then s.selbergTerms l else 0
    else 0
  have hw1 : w 1 = 1 := by
    simp only [w, one_dvd, hz1, and_self, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, s.nu_mult.map_one, mul_one, one_div]
    have hsum : (∑ l ∈ D_z, s.selbergTerms l) = G := rfl
    rw [hsum, inv_mul_cancel₀ hG_pos.ne']
  -- Step A: Diagonalized main sum `s.mainSum (lambdaSquared w) = 1 / G`.
  have hinner : ∀ l ∈ P.divisors,
      (∑ d ∈ P.divisors, if l ∣ d then s.nu d * w d else 0) =
        if l ≤ z then (μ l : ℝ) * s.selbergTerms l / G else 0 := by
    intro l hl
    have hl_dvd : l ∣ P := (Nat.mem_divisors.mp hl).1
    have hrewrite :
        (∑ d ∈ P.divisors, if l ∣ d then s.nu d * w d else 0) =
          ∑ d ∈ D_z, if l ∣ d then
            ((μ d : ℝ) / G) * ∑ m ∈ D_z, if d ∣ m then s.selbergTerms m else 0
          else 0 := by
      rw [show D_z = P.divisors.filter (· ≤ z) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ P := (Nat.mem_divisors.mp hd).1
      have hnu_ne : s.nu d ≠ 0 := s.nu_ne_zero hd_dvd
      by_cases hdz : d ≤ z
      · simp only [w, hd_dvd, hdz, and_self, ↓reduceIte]
        split_ifs
        · field_simp [hnu_ne, hG_pos.ne']; ring
        · rfl
      · simp only [w, hd_dvd, hdz, and_false, ↓reduceIte, mul_zero, ite_self]
    rw [hrewrite]
    have hswap :
        (∑ d ∈ D_z, if l ∣ d then
            ((μ d : ℝ) / G) * ∑ m ∈ D_z, if d ∣ m then s.selbergTerms m else 0
          else 0) =
          ∑ m ∈ D_z, (s.selbergTerms m / G) *
            ∑ d ∈ D_z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0 := by
      calc _ = ∑ d ∈ D_z, ∑ m ∈ D_z,
              if l ∣ d ∧ d ∣ m then ((μ d : ℝ) / G) * s.selbergTerms m else 0 := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            by_cases hld : l ∣ d
            · simp only [hld, true_and, ↓reduceIte, Finset.mul_sum, mul_ite, mul_zero]
            · simp only [hld, false_and, ↓reduceIte, Finset.sum_const_zero]
        _ = ∑ m ∈ D_z, ∑ d ∈ D_z,
              if l ∣ d ∧ d ∣ m then ((μ d : ℝ) / G) * s.selbergTerms m else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            split_ifs <;> ring
    rw [hswap]
    -- Inner Möbius sum over `l ∣ d ∣ m` vanishes unless `m = l`.
    have hmob : ∀ m ∈ D_z,
        (∑ d ∈ D_z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
          if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hm_dvd : m ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
      have hm_le : m ≤ z := (Finset.mem_filter.mp hm).2
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hm_dvd)
      by_cases hlm : l ∣ m
      · have hquot_pos : 0 < m / l := Nat.div_pos (Nat.le_of_dvd hm_pos hlm)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl_dvd))
        have hsum_eq : (∑ d ∈ D_z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
            (μ l : ℝ) * ∑ k ∈ (m / l).divisors, (μ k : ℝ) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun d _ ↦ d / l) ?_ ?_ ?_ ?_
          · intro d hd
            obtain ⟨_, hld, hdm⟩ := Finset.mem_filter.mp hd
            refine Nat.mem_divisors.mpr ⟨?_, hquot_pos.ne'⟩
            have hl_pos : 0 < l :=
              Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl_dvd)
            have hdm' : l * (d / l) ∣ l * (m / l) := by
              rwa [Nat.mul_div_cancel' hld, Nat.mul_div_cancel' hlm]
            exact (Nat.mul_dvd_mul_iff_left hl_pos).mp hdm'
          · intro d₁ hd₁ d₂ hd₂ heq
            have h1 := (Finset.mem_filter.mp hd₁).2.1
            have h2 := (Finset.mem_filter.mp hd₂).2.1
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
          · intro k hk
            obtain ⟨hk_dvd, _⟩ := Nat.mem_divisors.mp hk
            have hlk_dvd_m : l * k ∣ m := by
              rw [← Nat.mul_div_cancel' hlm]
              exact Nat.mul_dvd_mul_left l hk_dvd
            have hlk_mem : l * k ∈ D_z := Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨hlk_dvd_m.trans hm_dvd, s.prodPrimes_ne_zero⟩,
                (Nat.le_of_dvd hm_pos hlk_dvd_m).trans hm_le⟩
            refine ⟨l * k, Finset.mem_filter.mpr ⟨hlk_mem, dvd_mul_right l k, hlk_dvd_m⟩,
              Nat.mul_div_cancel_left k
                (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl_dvd))⟩
          · intro d hd
            obtain ⟨_, hld, hdm⟩ := Finset.mem_filter.mp hd
            have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes (hdm.trans hm_dvd)
            have hcop : Nat.Coprime l (d / l) :=
              Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hld).symm ▸ hd_sq)
            have hmul : μ d = μ l * μ (d / l) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hld]
              exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
            rw [hmul, Int.cast_mul]
        rw [hsum_eq]
        have hmob_id : (∑ k ∈ (m / l).divisors, (μ k : ℝ)) = if m / l = 1 then 1 else 0 := by
          have h1 : (∑ k ∈ (m / l).divisors, μ k) = if m / l = 1 then 1 else 0 := by
            have heval := congrArg (fun f : ArithmeticFunction ℤ ↦ f (m / l))
              ArithmeticFunction.moebius_mul_coe_zeta
            rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at heval
            exact heval
          have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h1
          simpa [Int.cast_sum] using h2
        rw [hmob_id]
        by_cases hml : m = l
        · subst hml
          rw [Nat.div_self hm_pos]; simp
        · have hne1 : m / l ≠ 1 := fun h1 ↦ hml (by
            have := Nat.mul_div_cancel' hlm; rw [h1, mul_one] at this; exact this.symm)
          simp [hml, hne1]
      · have hne : m ≠ l := fun h ↦ hlm (h ▸ dvd_rfl)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        split_ifs with h
        · exact (hlm (h.1.trans h.2)).elim
        · rfl
    have hsum_m : (∑ m ∈ D_z, (s.selbergTerms m / G) *
        ∑ d ∈ D_z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
        ∑ m ∈ D_z, if m = l then (μ l : ℝ) * s.selbergTerms l / G else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hmob m hm]
      split_ifs with hml
      · subst hml; ring
      · ring
    rw [hsum_m, Finset.sum_ite_eq']
    by_cases hlz : l ≤ z
    · have hl_mem : l ∈ D_z := Finset.mem_filter.mpr ⟨hl, hlz⟩
      simp [hl_mem, hlz]
    · have hl_not : l ∉ D_z := fun h ↦ hlz (Finset.mem_filter.mp h).2
      simp [hl_not, hlz]
  have hmain_eq : s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hcongr : (∑ l ∈ P.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ P.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2) =
        ∑ l ∈ D_z, s.selbergTerms l / G ^ 2 := by
      rw [show D_z = P.divisors.filter (· ≤ z) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hinner l hl]
      split_ifs with hlz
      · have hl_dvd : l ∣ P := (Nat.mem_divisors.mp hl).1
        have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl_dvd
        have hμ_sq : ((μ l : ℝ)) ^ 2 = 1 := by
          have : (μ l) ^ 2 = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_mul, mul_comm, pow_mul]
            norm_num
          exact_mod_cast this
        have hg_ne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hl_dvd).ne'
        rw [div_pow, mul_pow, hμ_sq, one_mul]
        field_simp [hg_ne, hG_pos.ne']
      · simp
    have hsum_div : (∑ l ∈ D_z, s.selbergTerms l / G ^ 2) = G / G ^ 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; rfl
    rw [hcongr, hsum_div]
    field_simp [hG_pos.ne']
  -- Step B: Pointwise bound `|w d| ≤ 1` for all `d`.
  have hw_abs : ∀ d : ℕ, |w d| ≤ 1 := by
    intro d
    dsimp only [w]
    split_ifs with hcond
    · obtain ⟨hd_dvd, hdz⟩ := hcond
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd_dvd)
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd_dvd
      have hμ_le : |(μ d : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.moebius_apply_of_squarefree
          (s.squarefree_of_dvd_prodPrimes hd_dvd)
        rw [this]; simp [abs_pow]
      have hsum_nn : 0 ≤ ∑ l ∈ D_z, if d ∣ l then s.selbergTerms l else 0 :=
        Finset.sum_nonneg fun l hl ↦ by
          split_ifs
          · exact (s.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1).le
          · exact le_rfl
      -- Factor `l = d * k` and expand `g(d) / ν(d) = ∑_{r ∣ d} g(r)`.
      let K : Finset ℕ := P.divisors.filter fun k ↦ Nat.Coprime d k ∧ d * k ≤ z
      have hsum_factor :
          (∑ l ∈ D_z, if d ∣ l then s.selbergTerms l else 0) =
            s.selbergTerms d * ∑ k ∈ K, s.selbergTerms k := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun l _ ↦ l / d) ?_ ?_ ?_ ?_
        · intro l hl
          obtain ⟨hl_Dz, hdl⟩ := Finset.mem_filter.mp hl
          obtain ⟨hl_P, hl_z⟩ := Finset.mem_filter.mp hl_Dz
          have hl_dvd : l ∣ P := (Nat.mem_divisors.mp hl_P).1
          have hsq_l : Squarefree l := s.squarefree_of_dvd_prodPrimes hl_dvd
          have hcop : Nat.Coprime d (l / d) :=
            Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdl).symm ▸ hsq_l)
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨(Nat.div_dvd_of_dvd hdl).trans hl_dvd, s.prodPrimes_ne_zero⟩,
            hcop, by rwa [Nat.mul_div_cancel' hdl]⟩
        · intro l₁ hl₁ l₂ hl₂ heq
          have h1 := (Finset.mem_filter.mp hl₁).2
          have h2 := (Finset.mem_filter.mp hl₂).2
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        · intro k hk
          obtain ⟨hk_P, hcop, hdk_z⟩ := Finset.mem_filter.mp hk
          have hk_dvd : k ∣ P := (Nat.mem_divisors.mp hk_P).1
          have hdk_dvd : d * k ∣ P := hcop.mul_dvd_of_dvd_of_dvd hd_dvd hk_dvd
          refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hdk_dvd, s.prodPrimes_ne_zero⟩, hdk_z⟩,
            dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd_pos⟩
        · intro l hl
          obtain ⟨hl_Dz, hdl⟩ := Finset.mem_filter.mp hl
          have hl_dvd : l ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl_Dz).1).1
          have hsq_l : Squarefree l := s.squarefree_of_dvd_prodPrimes hl_dvd
          have hcop : Nat.Coprime d (l / d) :=
            Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdl).symm ▸ hsq_l)
          conv_lhs => rw [← Nat.mul_div_cancel' hdl]
          exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
      have hprod_le_G :
          (s.selbergTerms d * (s.nu d)⁻¹) * ∑ k ∈ K, s.selbergTerms k ≤ G := by
        rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd_dvd, ← Finset.sum_filter,
          Finset.sum_mul]
        have hstep :
            (∑ r ∈ P.divisors.filter (· ∣ d), s.selbergTerms r * ∑ k ∈ K, s.selbergTerms k) =
              ∑ rk ∈ (P.divisors.filter (· ∣ d)) ×ˢ K, s.selbergTerms (rk.1 * rk.2) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hrd : r ∣ d := (Finset.mem_filter.mp hr).2
          have hcop_dk : Nat.Coprime d k := (Finset.mem_filter.mp hk).2.1
          have hcop_rk : Nat.Coprime r k := hcop_dk.coprime_dvd_left hrd
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_rk).symm
        rw [hstep]
        -- Injection `(r, k) ↦ r * k` into `D_z`: recover `r = gcd (r * k) d`!
        have hinj : Set.InjOn (fun rk : ℕ × ℕ ↦ rk.1 * rk.2)
            (((P.divisors.filter (· ∣ d)) ×ˢ K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro rk₁ hrk₁ rk₂ hrk₂ heq
          obtain ⟨hr₁, hk₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hrk₁)
          obtain ⟨hr₂, hk₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hrk₂)
          have hrd₁ : rk₁.1 ∣ d := (Finset.mem_filter.mp hr₁).2
          have hrd₂ : rk₂.1 ∣ d := (Finset.mem_filter.mp hr₂).2
          have hcop₁ : Nat.Coprime d rk₁.2 := (Finset.mem_filter.mp hk₁).2.1
          have hcop₂ : Nat.Coprime d rk₂.2 := (Finset.mem_filter.mp hk₂).2.1
          dsimp only at heq
          have hg₁ : Nat.gcd (rk₁.1 * rk₁.2) d = rk₁.1 := by
            rw [mul_comm rk₁.1, hcop₁.symm.gcd_mul_left_cancel, Nat.gcd_eq_left hrd₁]
          have hg₂ : Nat.gcd (rk₂.1 * rk₂.2) d = rk₂.1 := by
            rw [mul_comm rk₂.1, hcop₂.symm.gcd_mul_left_cancel, Nat.gcd_eq_left hrd₂]
          have hr_eq : rk₁.1 = rk₂.1 := by rw [← hg₁, heq, hg₂]
          have hr1_pos : 0 < rk₁.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_pos.ne' hrd₁)
          have hk_eq : rk₁.2 = rk₂.2 := Nat.eq_of_mul_eq_mul_left hr1_pos (hr_eq ▸ heq)
          exact Prod.ext hr_eq hk_eq
        have hmaps : ∀ rk ∈ (P.divisors.filter (· ∣ d)) ×ˢ K, rk.1 * rk.2 ∈ D_z := by
          intro rk hrk
          obtain ⟨hr, hk⟩ := Finset.mem_product.mp hrk
          have hr_dvd : rk.1 ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
          have hrd : rk.1 ∣ d := (Finset.mem_filter.mp hr).2
          have hk_dvd : rk.2 ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1
          have hcop : Nat.Coprime d rk.2 := (Finset.mem_filter.mp hk).2.1
          have hdk_z : d * rk.2 ≤ z := (Finset.mem_filter.mp hk).2.2
          have hcop_rk : Nat.Coprime rk.1 rk.2 := hcop.coprime_dvd_left hrd
          have hr_le : rk.1 ≤ d := Nat.le_of_dvd hd_pos hrd
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hcop_rk.mul_dvd_of_dvd_of_dvd hr_dvd hk_dvd,
              s.prodPrimes_ne_zero⟩,
              (Nat.mul_le_mul_right rk.2 hr_le).trans hdk_z⟩
        calc ∑ rk ∈ (P.divisors.filter (· ∣ d)) ×ˢ K, s.selbergTerms (rk.1 * rk.2)
            = ∑ m ∈ ((P.divisors.filter (· ∣ d)) ×ˢ K).image (fun rk ↦ rk.1 * rk.2),
                s.selbergTerms m := (Finset.sum_image (by simpa [Set.InjOn] using hinj)).symm
          _ ≤ ∑ m ∈ D_z, s.selbergTerms m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                (fun m hm _ ↦ (s.selbergTerms_pos
                  (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1).le)
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hG_pos hnu_pos), abs_of_nonneg hsum_nn]
      have hfactor : |(μ d : ℝ)| / (G * s.nu d) *
          (∑ l ∈ D_z, if d ∣ l then s.selbergTerms l else 0) ≤
          (s.selbergTerms d * (s.nu d)⁻¹ * ∑ k ∈ K, s.selbergTerms k) / G := by
        rw [hsum_factor]
        calc |(μ d : ℝ)| / (G * s.nu d) * (s.selbergTerms d * ∑ k ∈ K, s.selbergTerms k)
            ≤ 1 / (G * s.nu d) * (s.selbergTerms d * ∑ k ∈ K, s.selbergTerms k) := by
              gcongr
              exact mul_nonneg (s.selbergTerms_pos hd_dvd).le
                (Finset.sum_nonneg fun k hk ↦
                  (s.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1).le)
          _ = (s.selbergTerms d * (s.nu d)⁻¹ * ∑ k ∈ K, s.selbergTerms k) / G := by
              field_simp [hG_pos.ne', hnu_pos.ne']
      exact hfactor.trans ((div_le_one hG_pos).mpr hprod_le_G)
    · simp
  -- Step C: Error sum bound `s.errSum (lambdaSquared w) ≤ z ^ 2`.
  have herr_le : s.errSum (BoundingSieve.lambdaSquared w) ≤ (z : ℝ) ^ 2 := by
    rw [BoundingSieve.errSum]
    have hrem1 : ∀ d ∈ P.divisors,
        |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤ |BoundingSieve.lambdaSquared w d| := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (Nat.pos_of_mem_divisors hd).ne'
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_rem_intervalSieve_le_one a L z d hd_pos)
    have hlam_abs : ∀ d ∈ P.divisors,
        |BoundingSieve.lambdaSquared w d| ≤
          ∑ d1 ∈ D_z, ∑ d2 ∈ D_z, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
      intro d hd
      rw [BoundingSieve.lambdaSquared]
      have h1 : |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ ↦ ?_)
        split_ifs
        · rw [abs_mul]
        · simp
      refine h1.trans ?_
      have hd_dvd : d ∣ P := (Nat.mem_divisors.mp hd).1
      have hsub : d.divisors ⊆ P.divisors := Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero hd_dvd
      have h2 : (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) ≤
          ∑ d1 ∈ P.divisors, ∑ d2 ∈ P.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ by split_ifs <;> positivity)
      refine h2.trans ?_
      have hw_zero : ∀ k : ℕ, z < k → w k = 0 := fun k hk ↦ by
        simp only [w, ite_eq_right_iff]; intro h; omega
      have h3 : (∑ d1 ∈ P.divisors, ∑ d2 ∈ P.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) =
          ∑ d1 ∈ D_z, ∑ d2 ∈ D_z, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        rw [show D_z = P.divisors.filter (· ≤ z) from rfl, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d1 _ ↦ ?_
        by_cases h1z : d1 ≤ z
        · simp only [h1z, ↓reduceIte, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d2 _ ↦ ?_
          by_cases h2z : d2 ≤ z
          · simp [h2z]
          · simp [h2z, hw_zero d2 (by omega)]
        · simp only [h1z, ↓reduceIte]
          refine Finset.sum_eq_zero fun d2 _ ↦ ?_
          simp [hw_zero d1 (by omega)]
      rw [h3]
      refine Finset.sum_le_sum fun d1 _ ↦ Finset.sum_le_sum fun d2 _ ↦ ?_
      split_ifs
      · calc |w d1| * |w d2| ≤ 1 * 1 :=
            mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · exact le_rfl
    have hD_card : (D_z.card : ℝ) ≤ (z : ℝ) := by
      have hsub : D_z ⊆ Finset.Icc 1 z := fun d hd ↦ by
        obtain ⟨hdP, hdz⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      exact_mod_cast (by omega : D_z.card ≤ z)
    calc ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| := Finset.sum_le_sum hrem1
      _ ≤ ∑ d ∈ P.divisors, ∑ d1 ∈ D_z, ∑ d2 ∈ D_z,
            if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := Finset.sum_le_sum hlam_abs
      _ = ∑ d1 ∈ D_z, ∑ d2 ∈ D_z, ∑ d ∈ P.divisors,
            if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ _d1 ∈ D_z, ∑ _d2 ∈ D_z, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d1 _ ↦ Finset.sum_le_sum fun d2 _ ↦ ?_
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      _ = (D_z.card : ℝ) ^ 2 := by simp [sq]
      _ ≤ (z : ℝ) ^ 2 := by gcongr
  -- Step D: Combine sieve bound with primes `≤ z`.
  have hsift_bd : s.siftedSum ≤ (L : ℝ) / G + (z : ℝ) ^ 2 := by
    have h1 := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
      (BoundingSieve.upperMoebius_lambdaSquared w hw1)
    rw [hmain_eq] at h1
    have hmass : s.totalMass * (1 / G) = (L : ℝ) / G := by dsimp only [s, intervalSieve]; ring
    linarith
  have hprimes_le : (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤
      (z : ℝ) + s.siftedSum := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.Ioc a (a + L)).filter Nat.Prime) (· ≤ z)
    have hsmall : (((Finset.Ioc a (a + L)).filter Nat.Prime).filter (· ≤ z)).card ≤ z := by
      have hsub : ((Finset.Ioc a (a + L)).filter Nat.Prime).filter (· ≤ z) ⊆ Finset.Icc 1 z := by
        intro p hp
        obtain ⟨hp', hpz⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp').2.pos, hpz⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle; omega
    have hbig : ((((Finset.Ioc a (a + L)).filter Nat.Prime).filter (fun p ↦ ¬ p ≤ z)).card : ℝ) ≤
        s.siftedSum := by
      rw [BoundingSieve.siftedSum]
      have hsub : ((Finset.Ioc a (a + L)).filter Nat.Prime).filter (fun p ↦ ¬ p ≤ z) ⊆
          (Finset.Ioc a (a + L)).filter (Nat.Coprime P) := by
        intro p hp
        obtain ⟨hp', hpz⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_Ioc, hp_prime⟩ := Finset.mem_filter.mp hp'
        refine Finset.mem_filter.mpr ⟨hp_Ioc, ?_⟩
        rw [Nat.coprime_comm]
        refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        change p ∣ ∏ q ∈ (Finset.Icc 2 z).filter Nat.Prime, q at hdvd
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_prime hdvd
        obtain ⟨hq_Icc, hq_prime⟩ := Finset.mem_filter.mp hq
        have heq : p = q := ((Nat.dvd_prime hq_prime).mp hpq).resolve_left hp_prime.ne_one
        exact hpz (heq ▸ (Finset.mem_Icc.mp hq_Icc).2)
      calc ((((Finset.Ioc a (a + L)).filter Nat.Prime).filter (fun p ↦ ¬ p ≤ z)).card : ℝ)
          ≤ (((Finset.Ioc a (a + L)).filter (Nat.Coprime P)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = ∑ n ∈ Finset.Ioc a (a + L), if Nat.Coprime P n then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcast : (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) =
        ((((Finset.Ioc a (a + L)).filter Nat.Prime).filter (· ≤ z)).card : ℝ) +
        ((((Finset.Ioc a (a + L)).filter Nat.Prime).filter (fun p ↦ ¬ p ≤ z)).card : ℝ) := by
      exact_mod_cast hsplit.symm
    have hsmall_r :
        ((((Finset.Ioc a (a + L)).filter Nat.Prime).filter (· ≤ z)).card : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast hsmall
    linarith
  -- Elementary comparison: `L / G ≤ 8 L / log L`, `z ≤ z^2 ≤ √L ≤ 2 L / log L`.
  have hLG : (L : ℝ) / G ≤ 8 * (L : ℝ) / Real.log (L : ℝ) := by
    calc (L : ℝ) / G ≤ (L : ℝ) / Real.log (z : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hlogz_pos hG_ge
      _ ≤ (L : ℝ) / (Real.log (L : ℝ) / 8) :=
          div_le_div_of_nonneg_left hL_pos.le (by positivity) hlogz_ge
      _ = 8 * (L : ℝ) / Real.log (L : ℝ) := by ring
  have hsqrt_le : Real.sqrt (L : ℝ) ≤ 2 * (L : ℝ) / Real.log (L : ℝ) := by
    have hlog_le : Real.log (L : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
      have h1 : Real.log (L : ℝ) = 2 * Real.log (Real.sqrt (L : ℝ)) := by
        rw [Real.log_sqrt hL_pos.le]; ring
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)]
    rw [le_div_iff₀ hlogL_pos]
    calc Real.sqrt (L : ℝ) * Real.log (L : ℝ)
        ≤ Real.sqrt (L : ℝ) * (2 * Real.sqrt (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
      _ = 2 * (L : ℝ) := by rw [Real.mul_self_sqrt hL_pos.le]
  have hz_le_sq : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    nlinarith
  have htot : (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤
      12 * (L : ℝ) / Real.log (L : ℝ) := by
    have h12eq : 8 * (L : ℝ) / Real.log (L : ℝ) + 2 * (L : ℝ) / Real.log (L : ℝ) +
        2 * (L : ℝ) / Real.log (L : ℝ) = 12 * (L : ℝ) / Real.log (L : ℝ) := by ring
    linarith
  have h12 : (12 : ℝ) ≤ max (Real.log 256) 14 := le_trans (by norm_num) (le_max_right _ _)
  exact htot.trans (by gcongr)


end PaperLib.ZetaDerivativeMoments
