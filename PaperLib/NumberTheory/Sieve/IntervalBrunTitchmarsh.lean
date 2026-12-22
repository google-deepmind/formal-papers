/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import PaperLib.NumberTheory.Sieve.LinearFormSieve

/-!
# Interval Brun–Titchmarsh Inequality in Arithmetic Progressions

Unconditional Brun–Titchmarsh upper bounds for the number of primes in an arbitrary half-open
interval $(x, z]$ ($x \ge 0$, $z - x > q \ge 1$) lying in a fixed residue class modulo $q$,
together with the difference-of-counts bound $\pi(x + y; q, a) - \pi(x; q, a)$ and the
coprime-multiplier progression variant $p a \equiv b \pmod q$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Nat.card_filter_Icc_prime_modEq_interval_le`: unconditional interval Brun–Titchmarsh upper
  bound
  $\#\{p \in \{1, \dots, \lfloor z \rfloor_+\} : x < p,\, p\text{ prime},\,
  p \equiv a \pmod q\} \le 9\,(z - x) / (\varphi(q) \log((z - x) / q))$ for $x \ge 0$ and
  $z - x > q \ge 1$.
* `Nat.primeCountingMod_sub_le`: difference-of-counts form
  $\pi(x + y; q, a) - \pi(x; q, a) \le 9\,y / (\varphi(q) \log(y / q))$ for $x \ge 0$ and
  $y > q \ge 1$.
* `Nat.card_filter_Icc_prime_mul_modEq_interval_le`: coprime-multiplier interval Brun–Titchmarsh
  bound for primes $p \in (x, z]$ satisfying $p a \equiv b \pmod q$ with $\gcd(a, q) = 1$.

## References

* H. Halberstam and H.-E. Richert, *Sieve Methods* (1974), London Math. Soc. Monogr. **4**,
  Academic Press, London--New York, ISBN 0-12-318250-6, Chapter 3 (Brun--Titchmarsh inequality).
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), Amer. Math. Soc. Colloq. Publ.
  **53**, Amer. Math. Soc., Providence, RI, ISBN 978-0-8218-3633-0, Chapter 6 (Sieve Methods).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2007),
  Cambridge Stud. Adv. Math. **97**, Cambridge Univ. Press, Cambridge, ISBN 978-0-521-84903-6,
  Chapter 3 (Sieve Methods).
* Seth Hardy, *Bounds for Exponential Sums With Random Multiplicative Coefficients*,
  arXiv:2401.16256 (2024) (source licensed under CC BY 4.0).

## Tags

Brun-Titchmarsh inequality, sieve theory, primes in arithmetic progressions, short intervals
-/

public section

namespace Nat

private lemma interval_quotient_eq {q : ℕ} (hq : 1 ≤ q) {b₀ : ℤ} {p : ℕ}
    (hb₀_lt : b₀ < (p : ℤ) + (q : ℤ)) (hmod : b₀ ≡ (p : ℤ) [ZMOD (q : ℤ)]) :
    (q : ℤ) * ((((p : ℤ) - b₀) / (q : ℤ)).toNat : ℤ) + b₀ = (p : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
  have ht_nn : 0 ≤ t := by
    have hgt : -(q : ℤ) < (p : ℤ) - b₀ := by omega
    by_contra! ht0
    have hle : (q : ℤ) * t ≤ -(q : ℤ) := by nlinarith
    linarith [hgt, hle]
  have hdiv : ((p : ℤ) - b₀) / (q : ℤ) = t := by
    rw [ht, Int.mul_ediv_cancel_left t hqZ.ne']
  rw [hdiv, Int.toNat_of_nonneg ht_nn]
  linarith

private lemma card_filter_Icc_prime_modEq_interval_le_add_linearFormsPrimeCount
    {q : ℕ} (hq : 1 ≤ q) {a b₀ : ℤ} {x z : ℝ} (hx : 0 ≤ x) (hz : (q : ℝ) < z - x)
    (hb₀_lt : b₀ < ((⌊x⌋₊ : ℤ) + 1) + (q : ℤ)) (hx_lt_b₀ : x < (b₀ : ℝ))
    (hb₀_mod : b₀ ≡ a [ZMOD (q : ℤ)]) :
    ((Finset.Icc 1 ⌊z⌋₊).filter
      (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card ≤
      1 + Int.linearFormsPrimeCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ b₀) ((z - x) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hz_pos : 0 < z := by linarith
  have hzx_pos : 0 < (z - x) / (q : ℝ) := _root_.div_pos (hq_pos.trans hz) hq_pos
  let S := (Finset.Icc 1 ⌊z⌋₊).filter
    (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])
  rw [Int.linearFormsPrimeCount_def]
  have hS_sub : S ⊆ S.filter (fun p ↦ (p : ℤ) = b₀) ∪ S.filter (fun p ↦ (p : ℤ) ≠ b₀) :=
    fun p hp ↦ if h0 : (p : ℤ) = b₀
      then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
      else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
  have h_param : ∀ p ∈ S, (q : ℤ) * ((((p : ℤ) - b₀) / (q : ℤ)).toNat : ℤ) + b₀ = (p : ℤ) :=
    fun p hp ↦ by
      have hp_mem := Finset.mem_filter.mp hp
      have hn₀_le_p : (⌊x⌋₊ : ℤ) + 1 ≤ (p : ℤ) := by
        have hp_gt_fl : ⌊x⌋₊ < p := (Nat.floor_lt hx).mpr hp_mem.2.1
        omega
      exact interval_quotient_eq hq (by omega) (hb₀_mod.trans hp_mem.2.2.2.symm)
  refine (Finset.card_le_card hS_sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
      Int.ofNat.inj ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
  · refine Finset.card_le_card_of_injOn (fun p ↦ (((p : ℤ) - b₀) / (q : ℤ)).toNat)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Int.mem_linearFormsPrimeFinset_iff] at hp ⊢
      rcases hp with ⟨hpS, hp_ne⟩
      have hp_mem := Finset.mem_filter.mp hpS
      have hp_le_z : (p : ℝ) ≤ z := (Nat.le_floor_iff hz_pos.le).mp (Finset.mem_Icc.mp hp_mem.1).2
      have hlin_eq := h_param p hpS
      have hk_pos : 1 ≤ (((p : ℤ) - b₀) / (q : ℤ)).toNat := by
        by_contra! hk0
        have hk_eq0 : (((p : ℤ) - b₀) / (q : ℤ)).toNat = 0 := by omega
        rw [hk_eq0, Nat.cast_zero, mul_zero, zero_add] at hlin_eq
        exact hp_ne hlin_eq.symm
      have hk_le : (((((p : ℤ) - b₀) / (q : ℤ)).toNat : ℕ) : ℝ) ≤ (z - x) / (q : ℝ) := by
        rw [le_div_iff₀' hq_pos]
        have hR : (q : ℝ) * (((((p : ℤ) - b₀) / (q : ℤ)).toNat : ℕ) : ℝ) + (b₀ : ℝ) =
            (p : ℝ) := by exact_mod_cast hlin_eq
        linarith
      exact ⟨⟨hk_pos, (Nat.le_floor_iff hzx_pos.le).mpr hk_le⟩,
        fun _ ↦ ⟨p, hp_mem.2.2.1, hlin_eq⟩⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have heqZ : ((((p₁ : ℤ) - b₀) / (q : ℤ)).toNat : ℤ) =
          ((((p₂ : ℤ) - b₀) / (q : ℤ)).toNat : ℤ) := congrArg Int.ofNat heq
      have hp₁_eq := h_param p₁ hp₁.1
      have hp₂_eq := h_param p₂ hp₂.1
      exact Int.natCast_inj.mp (by rw [← hp₁_eq, ← hp₂_eq, heqZ])

/-- **Interval Brun–Titchmarsh inequality**: for every modulus $q \ge 1$, integer residue
$a \in \mathbb{Z}$, and real endpoints $x \ge 0$ and $z$ satisfying $z - x > q$, the number of
primes $p \in (x, z]$ with $p \equiv a \pmod q$ is at most
$9\,(z - x) / (\varphi(q) \log((z - x) / q))$. -/
theorem card_filter_Icc_prime_modEq_interval_le {q : ℕ} (hq : 1 ≤ q) (a : ℤ) {x z : ℝ}
    (hx : 0 ≤ x) (hz : (q : ℝ) < z - x) :
    (((Finset.Icc 1 ⌊z⌋₊).filter
      (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) ≤
      9 * ((z - x) / ((q.totient : ℝ) * Real.log ((z - x) / (q : ℝ)))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hy : 1 < (z - x) / (q : ℝ) := (one_lt_div hq_pos).mpr hz
  have hlog_pos : 0 < Real.log ((z - x) / (q : ℝ)) := Real.log_pos hy
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  -- Step 1: Shift `n₀ = ⌊x⌋₊ + 1` into the target residue class `a (mod q)` inside `(x, x + q]`.
  let n₀ : ℤ := (⌊x⌋₊ : ℤ) + 1
  let b₀ : ℤ := n₀ + ((a - n₀) % (q : ℤ))
  have hrem_nn : 0 ≤ (a - n₀) % (q : ℤ) := Int.emod_nonneg (a - n₀) hqZ.ne'
  have hrem_lt : (a - n₀) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos (a - n₀) hqZ
  have hn₀_le_b₀ : n₀ ≤ b₀ := by dsimp [b₀]; omega
  have hb₀_lt : b₀ < n₀ + (q : ℤ) := by dsimp [b₀]; omega
  have hx_lt_n₀ : x < (n₀ : ℝ) := by dsimp [n₀]; push_cast; exact Nat.lt_floor_add_one x
  have hx_lt_b₀ : x < (b₀ : ℝ) := lt_of_lt_of_le hx_lt_n₀ (by exact_mod_cast hn₀_le_b₀)
  have hb₀_mod : b₀ ≡ a [ZMOD (q : ℤ)] := by
    dsimp [b₀]
    rw [Int.ModEq, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel]
  -- Step 2: Reduce the interval prime count to the single-linear-form count at scale `(z - x)/q`.
  have hstep : (((Finset.Icc 1 ⌊z⌋₊).filter
      (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) ≤ 1 +
      (Int.linearFormsPrimeCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ b₀) ((z - x) / (q : ℝ)) : ℝ) := by
    exact_mod_cast card_filter_Icc_prime_modEq_interval_le_add_linearFormsPrimeCount
      hq hx hz hb₀_lt hx_lt_b₀ hb₀_mod
  -- Step 3: Apply the linear-form Brun–Titchmarsh bound and absorb the `+ 1` term into `9`.
  have hone : 1 ≤ (z - x) / ((q.totient : ℝ) * Real.log ((z - x) / (q : ℝ))) := by
    rw [one_le_div (mul_pos htot_pos hlog_pos)]
    have hlog_le : Real.log ((z - x) / (q : ℝ)) ≤ (z - x) / (q : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hy)]
    exact (mul_le_mul htot_le hlog_le hlog_pos.le hq_pos.le).trans_eq
      (mul_div_cancel₀ (z - x) hq_pos.ne')
  have hbt := Int.linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log hq b₀ hy
  have hsimp : 8 * ((q : ℝ) / (q.totient : ℝ)) *
        (((z - x) / (q : ℝ)) / Real.log ((z - x) / (q : ℝ))) =
      8 * ((z - x) / ((q.totient : ℝ) * Real.log ((z - x) / (q : ℝ)))) := by
    field_simp [hq_pos.ne', htot_pos.ne', hlog_pos.ne']
  linarith

/-- **Interval Brun–Titchmarsh inequality in difference-of-counts form**: for every modulus
$q \ge 1$, integer residue $a \in \mathbb{Z}$, $x \ge 0$, and $y > q$,
$\pi(x + y; q, a) - \pi(x; q, a) \le 9\,y / (\varphi(q) \log(y / q))$. -/
theorem primeCountingMod_sub_le {q : ℕ} (hq : 1 ≤ q) (a : ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : (q : ℝ) < y) :
    ((Nat.primeCountingMod (x + y) q a : ℝ) - (Nat.primeCountingMod x q a : ℝ)) ≤
      9 * (y / ((q.totient : ℝ) * Real.log (y / (q : ℝ)))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let S₁ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])
  let S₂ := (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])
  have hsub : S₁ ⊆ S₂ := Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
  have hsdiff : S₂ \ S₁ = (Finset.Icc 1 ⌊x + y⌋₊).filter
      (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) := by
    ext p
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp_icc, hp_prime, hp_mod⟩, hp_not⟩
      refine ⟨hp_icc, ?_, hp_prime, hp_mod⟩
      have hnot_le : ¬ p ≤ ⌊x⌋₊ := fun hle ↦ hp_not ⟨⟨hp_icc.1, hle⟩, hp_prime, hp_mod⟩
      exact (Nat.floor_lt hx).mp (lt_of_not_ge hnot_le)
    · rintro ⟨hp_icc, hx_lt_p, hp_prime, hp_mod⟩
      refine ⟨⟨hp_icc, hp_prime, hp_mod⟩, fun ⟨⟨_, hle⟩, _, _⟩ ↦ ?_⟩
      exact absurd ((Nat.floor_lt hx).mpr hx_lt_p) (not_lt_of_ge hle)
  have hdiff_eq : (Nat.primeCountingMod (x + y) q a : ℝ) - (Nat.primeCountingMod x q a : ℝ) =
      ((S₂ \ S₁).card : ℝ) := by
    rw [primeCountingMod_def, primeCountingMod_def,
      ← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
  rw [hdiff_eq, hsdiff]
  simpa only [add_sub_cancel_left] using
    card_filter_Icc_prime_modEq_interval_le hq a hx (by linarith : (q : ℝ) < (x + y) - x)

/-- **Interval Brun–Titchmarsh inequality with a coprime multiplier**: for every modulus $q \ge 1$,
coprime multiplier $a \in \mathbb{N}$ ($\gcd(a, q) = 1$), $b \in \mathbb{N}$, and $x \ge 0$ with
$z - x > q$, the number of primes $p \in (x, z]$ satisfying $p a \equiv b \pmod q$ is at most
$9\,(z - x) / (\varphi(q) \log((z - x) / q))$. -/
theorem card_filter_Icc_prime_mul_modEq_interval_le {q a : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a q) (b : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : (q : ℝ) < z - x) :
    (((Finset.Icc 1 ⌊z⌋₊).filter
      (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ p * a ≡ b [MOD q])).card : ℝ) ≤
      9 * ((z - x) / ((q.totient : ℝ) * Real.log ((z - x) / (q : ℝ)))) := by
  let invA : ℤ := Nat.gcdA a q
  have hbez : (1 : ℤ) = (a : ℤ) * invA + (q : ℤ) * Nat.gcdB a q := by
    have h := Nat.gcd_eq_gcd_ab a q
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  have hinv : (a : ℤ) * invA ≡ 1 [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdB a q, by linarith⟩
  have hsub : (Finset.Icc 1 ⌊z⌋₊).filter
        (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ p * a ≡ b [MOD q]) ⊆
      (Finset.Icc 1 ⌊z⌋₊).filter
        (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) * invA [ZMOD (q : ℤ)]) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, hx_lt, hp_prime, hp_mul⟩
    refine Finset.mem_filter.mpr ⟨hp_icc, hx_lt, hp_prime, ?_⟩
    have hpZ : (p : ℤ) * (a : ℤ) ≡ (b : ℤ) [ZMOD (q : ℤ)] := by
      simpa only [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hp_mul
    have hp1 : (p : ℤ) ≡ (p : ℤ) * (a : ℤ) * invA [ZMOD (q : ℤ)] := by
      simpa only [mul_one, mul_assoc] using (hinv.mul_left (p : ℤ)).symm
    exact hp1.trans (hpZ.mul_right invA)
  have hcard_le : (((Finset.Icc 1 ⌊z⌋₊).filter
        (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ p * a ≡ b [MOD q])).card : ℝ) ≤
      (((Finset.Icc 1 ⌊z⌋₊).filter
        (fun p : ℕ ↦ x < (p : ℝ) ∧ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) * invA [ZMOD (q : ℤ)])).card :
          ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard_le.trans (card_filter_Icc_prime_modEq_interval_le hq ((b : ℤ) * invA) hx hz)

end Nat
