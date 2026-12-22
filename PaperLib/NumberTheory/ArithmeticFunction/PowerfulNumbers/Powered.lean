module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.RingTheory.Radical.NatInt

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Squarefree–Powerful Factorization and Powered Integers

This module (`PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Powered`) develops the
canonical squarefree–powerful decomposition of natural numbers, counting and reciprocal-tail
bounds for squarefull numbers via $u^2 v^3$ representations, and Mazur's scale of $k$-powered
integers:
* `PaperLib.Nat.squarefreePart` and `PaperLib.Nat.powerfulPart`: decomposition
  $n = \mathrm{sf}(n)\,\mathrm{pw}(n)$ into a squarefree part $\mathrm{sf}(n)$ and a coprime
  squarefull ($2$-full) part $\mathrm{pw}(n)$, with uniqueness
  (`PaperLib.Nat.eq_squarefreePart_and_powerfulPart_of_mul_eq`) and prime-factor /
  largest-prime-factor compatibility with `n / UniqueFactorizationMonoid.radical n`
  (`PaperLib.Nat.primeFactors_div_radical_eq_primeFactors_powerfulPart`,
  `PaperLib.Nat.maxPrimeFac_div_radical_eq`,
  `PaperLib.Nat.maxPrimeFac_le_iff_forall_primeFactors`);
* `PaperLib.Nat.exists_sq_mul_cube_of_isRFull_two`: representation $b = u^2 v^3$ ($v$ squarefree)
  for every positive squarefull integer, yielding the counting bound
  `PaperLib.Nat.card_filter_isRFull_two_Icc_le` ($\le 3\sqrt{X}$), total reciprocal bound
  `PaperLib.Nat.sum_inv_isRFull_two_le` ($\le 4$), and tail reciprocal bound
  `PaperLib.Nat.sum_inv_isRFull_two_gt_le` ($\le 14/\sqrt{Z}$);
* `PaperLib.Nat.IsPowered`: Mazur's predicate requiring $n > 0$ and $\mathrm{rad}(n) \le n^{1/k}$,
  together with exponential/logarithmic characterizations (`PaperLib.Nat.isPowered_iff_rpow_le`,
  `PaperLib.Nat.isPowered_iff_le_log_div_log`), antitonicity in $k$ (`PaperLib.Nat.IsPowered.anti`),
  coprime multiplicativity (`PaperLib.Nat.IsPowered.mul_of_coprime`), the $r$-full bridge
  (`PaperLib.Nat.IsRFull.isPowered`), squarefree obstruction
  (`PaperLib.Nat.not_isPowered_of_squarefree`), and concrete witnesses.

## Main declarations

- `PaperLib.Nat.squarefreePart`, `PaperLib.Nat.squarefreePart_def`,
  `PaperLib.Nat.squarefreePart_zero`, `PaperLib.Nat.squarefreePart_one`,
  `PaperLib.Nat.squarefreePart_pos`, `PaperLib.Nat.squarefree_squarefreePart`,
  `PaperLib.Nat.isRFree_two_squarefreePart`, `PaperLib.Nat.squarefreePart_dvd`,
  `PaperLib.Nat.prime_dvd_squarefreePart_iff`,
  `PaperLib.Nat.mem_primeFactors_squarefreePart_iff`,
  `PaperLib.Nat.squarefreePart_eq_one_iff_isRFull_two`,
  `PaperLib.Nat.squarefreePart_eq_self_of_squarefree`,
  `PaperLib.Nat.factorization_squarefreePart`,
  `PaperLib.Nat.squarefreePart_eq_prod_factorization_eq_one`: the squarefree part of a natural
  number
- `PaperLib.Nat.powerfulPart`, `PaperLib.Nat.powerfulPart_def`,
  `PaperLib.Nat.powerfulPart_zero`, `PaperLib.Nat.powerfulPart_one`,
  `PaperLib.Nat.squarefreePart_mul_powerfulPart`,
  `PaperLib.Nat.powerfulPart_mul_squarefreePart`, `PaperLib.Nat.powerfulPart_pos`,
  `PaperLib.Nat.powerfulPart_dvd`, `PaperLib.Nat.factorization_powerfulPart`,
  `PaperLib.Nat.powerfulPart_eq_prod_factorization_ge_two`,
  `PaperLib.Nat.isRFull_two_powerfulPart`, `PaperLib.Nat.powerfulPart_eq_self_of_isRFull_two`,
  `PaperLib.Nat.powerfulPart_eq_one_iff`, `PaperLib.Nat.coprime_squarefreePart_powerfulPart`,
  `PaperLib.Nat.eq_squarefreePart_and_powerfulPart_of_mul_eq`: the powerful part and unique
  squarefree–powerful factorization
- `PaperLib.Nat.primeFactors_div_radical_eq_primeFactors_powerfulPart`,
  `PaperLib.Nat.maxPrimeFac_div_radical_eq`,
  `PaperLib.Nat.maxPrimeFac_le_iff_forall_primeFactors`: prime-factor and greatest-prime-factor
  bridges to `n / UniqueFactorizationMonoid.radical n`
- `PaperLib.Nat.exists_sq_mul_cube_of_isRFull_two`,
  `PaperLib.Nat.card_filter_isRFull_two_Icc_le`, `PaperLib.Nat.sum_inv_isRFull_two_le`,
  `PaperLib.Nat.sum_inv_isRFull_two_gt_le`: $u^2 v^3$ decomposition, counting, and
  reciprocal-tail bounds for squarefull integers
- `PaperLib.Nat.IsPowered`, `PaperLib.Nat.isPowered_def`, `PaperLib.Nat.isPowered_iff`,
  `PaperLib.Nat.not_isPowered_zero`, `PaperLib.Nat.isPowered_one`, `PaperLib.Nat.IsPowered.pos`,
  `PaperLib.Nat.isPowered_iff_rpow_le`, `PaperLib.Nat.isPowered_iff_le_log_div_log`,
  `PaperLib.Nat.IsPowered.anti`, `PaperLib.Nat.IsPowered.mul_of_coprime`,
  `PaperLib.Nat.IsRFull.isPowered`, `PaperLib.Nat.not_isPowered_of_squarefree`: Mazur's
  $k$-powered integers
- `PaperLib.Nat.squarefreePart_72`, `PaperLib.Nat.powerfulPart_72`,
  `PaperLib.Nat.squarefreePart_360`, `PaperLib.Nat.powerfulPart_360`,
  `PaperLib.Nat.isPowered_three_648`, `PaperLib.Nat.isPowered_log_div_648`,
  `PaperLib.Nat.not_isPowered_two_30`: concrete positive and negative witnesses

## References

* Tsz Ho Chan, *Powered numbers in short intervals II*, arXiv:2406.10014 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-! ### Squarefree and Powerful Parts -/

section SquarefreePowerfulPart

/-- The squarefree part of a natural number `n`, defined as the product of primes dividing `n`
to exact multiplicity `1`. -/
@[expose] def squarefreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ^ 2 ∣ n), p

/-- Explicit definition of `PaperLib.Nat.squarefreePart`. -/
theorem squarefreePart_def (n : ℕ) :
    squarefreePart n = ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ^ 2 ∣ n), p :=
  rfl

/-- The squarefree part of `0` is `1`. -/
@[simp, grind =]
theorem squarefreePart_zero : squarefreePart 0 = 1 := by
  simp [squarefreePart_def]

/-- The squarefree part of `1` is `1`. -/
@[simp, grind =]
theorem squarefreePart_one : squarefreePart 1 = 1 := by
  simp [squarefreePart_def]

/-- The squarefree part of every natural number `n` is strictly positive. -/
theorem squarefreePart_pos (n : ℕ) : 0 < squarefreePart n :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- The squarefree part of any natural number `n` is `Squarefree`. -/
theorem squarefree_squarefreePart (n : ℕ) : Squarefree (squarefreePart n) :=
  (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))

/-- The squarefree part of any natural number `n` is `2`-free. -/
theorem isRFree_two_squarefreePart (n : ℕ) : IsRFree 2 (squarefreePart n) :=
  isRFree_two_iff_squarefree.mpr (squarefree_squarefreePart n)

/-- The squarefree part of `n` divides `n`. -/
theorem squarefreePart_dvd (n : ℕ) : squarefreePart n ∣ n := by
  rw [squarefreePart_def]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n)

/-- The prime factors of `squarefreePart n` are precisely the prime factors `p` of `n` such that
`¬ p ^ 2 ∣ n`. -/
theorem mem_primeFactors_squarefreePart_iff {n p : ℕ} :
    p ∈ (squarefreePart n).primeFactors ↔ p ∈ n.primeFactors ∧ ¬ p ^ 2 ∣ n := by
  rw [squarefreePart_def, Nat.primeFactors_prod
    (fun _ hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1), Finset.mem_filter]

/-- For `n ≠ 0` and prime `p`, `p ∣ squarefreePart n` if and only if `p ∣ n` and
`¬ p ^ 2 ∣ n`. -/
theorem prime_dvd_squarefreePart_iff {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ squarefreePart n ↔ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
  have hmem := Nat.mem_primeFactors_of_ne_zero (squarefreePart_pos n).ne' (p := p)
  rw [mem_primeFactors_squarefreePart_iff, Nat.mem_primeFactors_of_ne_zero hn] at hmem
  simpa [hp] using hmem.symm

/-- A natural number `n` has `squarefreePart n = 1` if and only if `n` is `2`-full
(squarefull). -/
theorem squarefreePart_eq_one_iff_isRFull_two {n : ℕ} : squarefreePart n = 1 ↔ IsRFull 2 n := by
  rw [isRFull_iff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hne : squarefreePart n ≠ 0 := (squarefreePart_pos n).ne'
    have hiff : squarefreePart n = 1 ↔ (squarefreePart n).primeFactors = ∅ := by
      rw [Nat.primeFactors_eq_empty]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hne⟩
    rw [hiff, Finset.eq_empty_iff_forall_notMem]
    simp only [mem_primeFactors_squarefreePart_iff, Nat.mem_primeFactors_of_ne_zero hn,
      not_and, not_not]
    exact ⟨fun h p hp hpn ↦ h p ⟨hp, hpn⟩, fun h p ⟨hp, hpn⟩ ↦ h p hp hpn⟩

/-- If `n` is `Squarefree`, then `squarefreePart n = n`. -/
theorem squarefreePart_eq_self_of_squarefree {n : ℕ} (hn : Squarefree n) :
    squarefreePart n = n := by
  have hfilt : n.primeFactors.filter (fun p ↦ ¬ p ^ 2 ∣ n) = n.primeFactors := by
    rw [Finset.filter_eq_self]
    intro p hp
    exact (isRFree_iff.mp (isRFree_two_iff_squarefree.mpr hn)) p (Nat.prime_of_mem_primeFactors hp)
  rw [squarefreePart_def, hfilt, Nat.prod_primeFactors_of_squarefree hn]

/-- Prime factorization of `squarefreePart n`: multiplicity `1` at primes with
`n.factorization p = 1`, and `0` otherwise. -/
theorem factorization_squarefreePart (n p : ℕ) :
    (squarefreePart n).factorization p = if n.factorization p = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases h1 : n.factorization p = 1
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors
      (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega))
    have hpn : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr (by omega)
    have hnot2 : ¬ p ^ 2 ∣ n := fun hsq ↦ by
      have hle := (hp.pow_dvd_iff_le_factorization hn).mp hsq
      omega
    have hpsf : p ∣ squarefreePart n := (prime_dvd_squarefreePart_iff hn hp).mpr ⟨hpn, hnot2⟩
    simp only [h1, ↓reduceIte]
    exact Nat.factorization_eq_one_of_squarefree (squarefree_squarefreePart n) hp hpsf
  · simp only [h1, ↓reduceIte]
    by_cases hp : p.Prime
    · refine Nat.factorization_eq_zero_of_not_dvd fun hpsf ↦ ?_
      obtain ⟨hpn, hnot2⟩ := (prime_dvd_squarefreePart_iff hn hp).mp hpsf
      have hge1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn).mp hpn
      have hlt2 : n.factorization p < 2 := by
        by_contra! h2
        exact hnot2 ((hp.pow_dvd_iff_le_factorization hn).mpr h2)
      omega
    · exact Nat.factorization_eq_zero_of_not_prime _ hp

/-- Prime-factorization product formula for `squarefreePart n`:
`squarefreePart n = ∏ p ∈ n.primeFactors with n.factorization p = 1, p`. -/
theorem squarefreePart_eq_prod_factorization_eq_one (n : ℕ) :
    squarefreePart n = ∏ p ∈ n.primeFactors.filter (fun p ↦ n.factorization p = 1), p := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [squarefreePart_def]
  refine Finset.prod_congr (Finset.filter_congr fun p hp ↦ ?_) fun _ _ ↦ rfl
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  rw [hpr.pow_dvd_iff_le_factorization hn]
  omega

/-- The powerful (squarefull) part of a natural number `n`, defined as `n / squarefreePart n`. -/
@[expose] def powerfulPart (n : ℕ) : ℕ :=
  n / squarefreePart n

/-- Explicit definition of `PaperLib.Nat.powerfulPart`. -/
theorem powerfulPart_def (n : ℕ) : powerfulPart n = n / squarefreePart n :=
  rfl

/-- The powerful part of `0` is `0`. -/
@[simp, grind =]
theorem powerfulPart_zero : powerfulPart 0 = 0 := by
  simp [powerfulPart_def]

/-- The powerful part of `1` is `1`. -/
@[simp, grind =]
theorem powerfulPart_one : powerfulPart 1 = 1 := by
  simp [powerfulPart_def]

/-- Canonical factorization identity: `squarefreePart n * powerfulPart n = n`. -/
@[simp, grind =]
theorem squarefreePart_mul_powerfulPart (n : ℕ) : squarefreePart n * powerfulPart n = n := by
  rw [powerfulPart_def]
  exact Nat.mul_div_cancel' (squarefreePart_dvd n)

/-- Canonical factorization identity: `powerfulPart n * squarefreePart n = n`. -/
theorem powerfulPart_mul_squarefreePart (n : ℕ) : powerfulPart n * squarefreePart n = n := by
  rw [mul_comm, squarefreePart_mul_powerfulPart]

/-- For `0 < n`, `0 < powerfulPart n`. -/
theorem powerfulPart_pos {n : ℕ} (hn : 0 < n) : 0 < powerfulPart n :=
  Nat.pos_of_ne_zero fun h ↦ by
    have hmul := squarefreePart_mul_powerfulPart n
    rw [h, mul_zero] at hmul
    omega

/-- The powerful part of `n` divides `n`. -/
theorem powerfulPart_dvd (n : ℕ) : powerfulPart n ∣ n :=
  ⟨squarefreePart n, (powerfulPart_mul_squarefreePart n).symm⟩

/-- Prime factorization of `powerfulPart n`: equals `n.factorization p` whenever
`2 ≤ n.factorization p`, and `0` otherwise. -/
theorem factorization_powerfulPart (n p : ℕ) :
    (powerfulPart n).factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hdiv := Nat.factorization_div (squarefreePart_dvd n)
  rw [← powerfulPart_def] at hdiv
  rw [hdiv, Finsupp.tsub_apply, factorization_squarefreePart]
  split_ifs <;> omega

/-- Prime-factorization product formula for `powerfulPart n` when `n ≠ 0`:
`powerfulPart n = ∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p`. -/
theorem powerfulPart_eq_prod_factorization_ge_two {n : ℕ} (hn : n ≠ 0) :
    powerfulPart n =
      ∏ p ∈ n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p), p ^ n.factorization p := by
  have hpw0 : powerfulPart n ≠ 0 := (powerfulPart_pos (Nat.pos_of_ne_zero hn)).ne'
  have hsupp : (powerfulPart n).primeFactors =
      n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p) := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_powerfulPart,
      Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
    split_ifs <;> omega
  calc
    powerfulPart n = ∏ p ∈ (powerfulPart n).primeFactors, p ^ (powerfulPart n).factorization p :=
      Nat.prod_primeFactors_pow_factorization hpw0
    _ = ∏ p ∈ n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p), p ^ n.factorization p := by
      refine Finset.prod_congr hsupp fun p hp ↦ ?_
      simp only [factorization_powerfulPart, (Finset.mem_filter.mp hp).2, ↓reduceIte]

/-- The powerful part of any natural number `n` is `2`-full (squarefull). -/
theorem isRFull_two_powerfulPart (n : ℕ) : IsRFull 2 (powerfulPart n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [powerfulPart_zero]
    exact isRFull_zero_right 2
  have hpw_ne : powerfulPart n ≠ 0 := (powerfulPart_pos (Nat.pos_of_ne_zero hn)).ne'
  rw [isRFull_iff_le_factorization hpw_ne]
  intro p hp hpdvd
  have hpw_pos : 1 ≤ (powerfulPart n).factorization p :=
    (hp.dvd_iff_one_le_factorization hpw_ne).mp hpdvd
  rw [factorization_powerfulPart] at hpw_pos ⊢
  split_ifs at hpw_pos ⊢ with h2
  · exact h2
  · omega

/-- If `n` is `2`-full (squarefull), then `powerfulPart n = n`. -/
theorem powerfulPart_eq_self_of_isRFull_two {n : ℕ} (hn : IsRFull 2 n) :
    powerfulPart n = n := by
  have h := squarefreePart_mul_powerfulPart n
  rwa [squarefreePart_eq_one_iff_isRFull_two.mpr hn, one_mul] at h

/-- A natural number `n` satisfies `powerfulPart n = 1` if and only if `n` is `Squarefree`. -/
theorem powerfulPart_eq_one_iff {n : ℕ} : powerfulPart n = 1 ↔ Squarefree n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [not_squarefree_zero]
  refine ⟨fun h ↦ ?_, fun hsf ↦ ?_⟩
  · have hmul := squarefreePart_mul_powerfulPart n
    rw [h, mul_one] at hmul
    rw [← hmul]
    exact squarefree_squarefreePart n
  · have hmul := squarefreePart_mul_powerfulPart n
    rw [squarefreePart_eq_self_of_squarefree hsf] at hmul
    have hmul' : n * powerfulPart n = n * 1 := hmul.trans (mul_one n).symm
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) hmul'

/-- The squarefree part and powerful part of any natural number `n` are coprime. -/
theorem coprime_squarefreePart_powerfulPart (n : ℕ) :
    (squarefreePart n).Coprime (powerfulPart n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne
  have hpsf : p ∣ squarefreePart n := hpgcd.trans (Nat.gcd_dvd_left _ _)
  have hppw : p ∣ powerfulPart n := hpgcd.trans (Nat.gcd_dvd_right _ _)
  have hnot2 : ¬ p ^ 2 ∣ n := ((prime_dvd_squarefreePart_iff hn hp).mp hpsf).2
  have h2 : p ^ 2 ∣ powerfulPart n := (isRFull_iff.mp (isRFull_two_powerfulPart n)) p hp hppw
  exact hnot2 (h2.trans (powerfulPart_dvd n))

/-- Uniqueness of the squarefree–powerful factorization: if `a` is squarefree, `b` is squarefull,
`a.Coprime b`, and `a * b = n`, then `a = squarefreePart n` and `b = powerfulPart n`. -/
theorem eq_squarefreePart_and_powerfulPart_of_mul_eq {a b n : ℕ} (ha : Squarefree a)
    (hb : IsRFull 2 b) (hcop : a.Coprime b) (hab : a * b = n) :
    a = squarefreePart n ∧ b = powerfulPart n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have ha0 : a ≠ 0 := ha.ne_zero
    have hb0 : b = 0 := (mul_eq_zero.mp hab).resolve_left ha0
    subst hb0
    rw [Nat.coprime_zero_right] at hcop
    subst hcop
    simp
  have ha_eq : a = squarefreePart n := by
    refine (Nat.Squarefree.ext_iff ha (squarefree_squarefreePart n)).mpr fun p hp ↦ ?_
    rw [prime_dvd_squarefreePart_iff hn hp, ← hab]
    constructor
    · intro hpa
      refine ⟨hpa.trans (dvd_mul_right a b), fun hp2 ↦ ?_⟩
      have hp_not_b : ¬ p ∣ b := fun hpb ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      have hcop_p2_b : (p ^ 2).Coprime b := (hp.coprime_iff_not_dvd.mpr hp_not_b).pow_left 2
      have hp2a : p ^ 2 ∣ a := hcop_p2_b.dvd_of_dvd_mul_right (mul_comm a b ▸ hp2)
      exact (isRFree_iff.mp (isRFree_two_iff_squarefree.mpr ha)) p hp hp2a
    · rintro ⟨hpab, hnot2⟩
      rcases hp.dvd_mul.mp hpab with hpa | hpb
      · exact hpa
      · exact absurd ((isRFull_iff.mp hb p hp hpb).trans (dvd_mul_left b a)) hnot2
  refine ⟨ha_eq, ?_⟩
  have hmul : squarefreePart n * b = squarefreePart n * powerfulPart n := by
    calc
      squarefreePart n * b = a * b := by rw [← ha_eq]
      _ = n := hab
      _ = squarefreePart n * powerfulPart n := (squarefreePart_mul_powerfulPart n).symm
  exact Nat.mul_left_cancel (squarefreePart_pos n) hmul

/-- The quotient `n / UniqueFactorizationMonoid.radical n` has the exact same prime factors as
`powerfulPart n`. -/
theorem primeFactors_div_radical_eq_primeFactors_powerfulPart (n : ℕ) :
    (n / UniqueFactorizationMonoid.radical n).primeFactors = (powerfulPart n).primeFactors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hrad_dvd : UniqueFactorizationMonoid.radical n ∣ n :=
    UniqueFactorizationMonoid.radical_dvd_self
  have hrad_pos : 0 < UniqueFactorizationMonoid.radical n := Nat.radical_pos n
  have hq_ne : n / UniqueFactorizationMonoid.radical n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hrad_dvd) hrad_pos).ne'
  have hpw_ne : powerfulPart n ≠ 0 := (powerfulPart_pos (Nat.pos_of_ne_zero hn)).ne'
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hq_ne, Nat.mem_primeFactors_of_ne_zero hpw_ne]
  constructor
  · rintro ⟨hp, hpq⟩
    refine ⟨hp, ?_⟩
    have h1 : 1 ≤ (n / UniqueFactorizationMonoid.radical n).factorization p :=
      (hp.dvd_iff_one_le_factorization hq_ne).mp hpq
    rw [Nat.factorization_div hrad_dvd, Finsupp.tsub_apply] at h1
    have hpn : p ∣ n := hpq.trans (Nat.div_dvd_of_dvd hrad_dvd)
    have hrad1 : (UniqueFactorizationMonoid.radical n).factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree UniqueFactorizationMonoid.squarefree_radical hp
        ((UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp hn).mpr hpn)
    have hn2 : 2 ≤ n.factorization p := by omega
    have hp2 : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr hn2
    have hnot_sf : ¬ p ∣ squarefreePart n := fun hpsf ↦
      ((prime_dvd_squarefreePart_iff hn hp).mp hpsf).2 hp2
    have hmul : p ∣ squarefreePart n * powerfulPart n := by
      rw [squarefreePart_mul_powerfulPart]
      exact hpn
    exact (hp.dvd_mul.mp hmul).resolve_left hnot_sf
  · rintro ⟨hp, hppw⟩
    refine ⟨hp, ?_⟩
    have hp2pw : p ^ 2 ∣ powerfulPart n :=
      (isRFull_iff.mp (isRFull_two_powerfulPart n)) p hp hppw
    have hp2n : p ^ 2 ∣ n := hp2pw.trans (powerfulPart_dvd n)
    have hn2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hp2n
    have hrad_le : (UniqueFactorizationMonoid.radical n).factorization p ≤ 1 :=
      UniqueFactorizationMonoid.squarefree_radical.natFactorization_le_one p
    refine (hp.dvd_iff_one_le_factorization hq_ne).mpr ?_
    rw [Nat.factorization_div hrad_dvd, Finsupp.tsub_apply]
    omega

/-- The greatest prime factor of `n / UniqueFactorizationMonoid.radical n` equals the greatest
prime factor of `powerfulPart n`. -/
theorem maxPrimeFac_div_radical_eq (n : ℕ) :
    (n / UniqueFactorizationMonoid.radical n).maxPrimeFac = (powerfulPart n).maxPrimeFac := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hrad_dvd : UniqueFactorizationMonoid.radical n ∣ n :=
    UniqueFactorizationMonoid.radical_dvd_self
  have hrad_pos : 0 < UniqueFactorizationMonoid.radical n := Nat.radical_pos n
  have hq_pos : 0 < n / UniqueFactorizationMonoid.radical n :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hrad_dvd) hrad_pos
  have hpw_pos : 0 < powerfulPart n := powerfulPart_pos (Nat.pos_of_ne_zero hn)
  have hq_eq_one_iff : n / UniqueFactorizationMonoid.radical n = 1 ↔ Squarefree n := by
    have hdiv_one : n / UniqueFactorizationMonoid.radical n = 1 ↔
        UniqueFactorizationMonoid.radical n = n := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.div_self (Nat.pos_of_ne_zero hn)]⟩
      have hmul := Nat.mul_div_cancel' hrad_dvd
      rwa [h, mul_one] at hmul
    rw [hdiv_one]
    exact ⟨fun h ↦ h ▸ UniqueFactorizationMonoid.squarefree_radical, fun hsf ↦ by
      rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hsf]⟩
  by_cases hsf : Squarefree n
  · rw [hq_eq_one_iff.mpr hsf, powerfulPart_eq_one_iff.mpr hsf]
  · have hq1 : 1 < n / UniqueFactorizationMonoid.radical n := by
      have hne : n / UniqueFactorizationMonoid.radical n ≠ 1 := mt hq_eq_one_iff.mp hsf
      omega
    have hpw1 : 1 < powerfulPart n := by
      have hne : powerfulPart n ≠ 1 := mt powerfulPart_eq_one_iff.mp hsf
      omega
    have hpf := primeFactors_div_radical_eq_primeFactors_powerfulPart n
    refine le_antisymm ?_ ?_
    · have hp_mem : (n / UniqueFactorizationMonoid.radical n).maxPrimeFac ∈
          (n / UniqueFactorizationMonoid.radical n).primeFactors :=
        Nat.mem_primeFactors_of_ne_zero hq_pos.ne' |>.mpr
          ⟨Nat.prime_maxPrimeFac_of_one_lt hq1, Nat.maxPrimeFac_dvd⟩
      rw [hpf, Nat.mem_primeFactors_of_ne_zero hpw_pos.ne'] at hp_mem
      exact Nat.le_maxPrimeFac hpw_pos.ne' hp_mem.1 hp_mem.2
    · have hp_mem : (powerfulPart n).maxPrimeFac ∈ (powerfulPart n).primeFactors :=
        Nat.mem_primeFactors_of_ne_zero hpw_pos.ne' |>.mpr
          ⟨Nat.prime_maxPrimeFac_of_one_lt hpw1, Nat.maxPrimeFac_dvd⟩
      rw [← hpf, Nat.mem_primeFactors_of_ne_zero hq_pos.ne'] at hp_mem
      exact Nat.le_maxPrimeFac hq_pos.ne' hp_mem.1 hp_mem.2

/-- For `1 ≤ m` and `1 ≤ B`, the greatest prime factor of `m` is at most `B` if and only if
every prime factor `p ∈ m.primeFactors` satisfies `(p : ℝ) ≤ B`. -/
theorem maxPrimeFac_le_iff_forall_primeFactors {m : ℕ} {B : ℝ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    (m.maxPrimeFac : ℝ) ≤ B ↔ ∀ p ∈ m.primeFactors, (p : ℝ) ≤ B := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · simp [hB]
  have hm0 : m ≠ 0 := by omega
  constructor
  · intro hmax p hp
    have hp_mem := (Nat.mem_primeFactors_of_ne_zero hm0).mp hp
    have hle : (p : ℝ) ≤ (m.maxPrimeFac : ℝ) := by
      exact_mod_cast Nat.le_maxPrimeFac hm0 hp_mem.1 hp_mem.2
    exact hle.trans hmax
  · intro hall
    have hmp : m.maxPrimeFac ∈ m.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hm0).mpr
        ⟨Nat.prime_maxPrimeFac_of_one_lt hm1, Nat.maxPrimeFac_dvd⟩
    exact hall m.maxPrimeFac hmp

end SquarefreePowerfulPart

/-! ### Squarefull Decomposition, Counting, and Reciprocal-Tail Bounds -/

section SquarefullCountingTail

/-- Every positive `2`-full (squarefull) integer `b` decomposes as `b = u ^ 2 * v ^ 3` with
`1 ≤ u`, `1 ≤ v`, and `Squarefree v`. -/
theorem exists_sq_mul_cube_of_isRFull_two {b : ℕ} (hb0 : 0 < b) (hb : IsRFull 2 b) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ Squarefree v ∧ b = u ^ 2 * v ^ 3 := by
  let v : ℕ := ∏ p ∈ b.primeFactors.filter (fun p ↦ b.factorization p % 2 = 1), p
  let u : ℕ := ∏ p ∈ b.primeFactors, p ^ ((b.factorization p - 3 * (b.factorization p % 2)) / 2)
  have hu1 : 1 ≤ u :=
    Finset.prod_pos fun p hp ↦ Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have hv1 : 1 ≤ v :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hvsf : Squarefree v :=
    (Nat.squarefree_prod_primeFactors b).squarefree_of_dvd
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hv_eq : v = ∏ p ∈ b.primeFactors, p ^ (b.factorization p % 2) := by
    dsimp [v]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one (b.factorization p) with hmod | hmod
    · simp [hmod]
    · simp [hmod]
  have hfac : ∀ p ∈ b.primeFactors, 2 ≤ b.factorization p := by
    intro p hp
    have hp_mem := (Nat.mem_primeFactors_of_ne_zero hb0.ne').mp hp
    exact (isRFull_iff_le_factorization hb0.ne').mp hb p hp_mem.1 hp_mem.2
  have hprod : u ^ 2 * v ^ 3 = b := by
    rw [hv_eq]
    dsimp [u]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hcongr :
        ∏ p ∈ b.primeFactors,
          (p ^ ((b.factorization p - 3 * (b.factorization p % 2)) / 2)) ^ 2 *
            (p ^ (b.factorization p % 2)) ^ 3 =
          ∏ p ∈ b.primeFactors, p ^ b.factorization p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have he := hfac p hp
      omega
    rw [hcongr]
    exact (Nat.prod_primeFactors_pow_factorization hb0.ne').symm
  exact ⟨u, v, hu1, hv1, hvsf, hprod.symm⟩

/-- Counting upper bound on squarefull integers: for every `X ≥ 0`, the number of `2`-full
integers in `[1, ⌊X⌋₊]` is at most `3 * Real.sqrt X`. -/
theorem card_filter_isRFull_two_Icc_le {X : ℝ} (hX : 0 ≤ X) :
    ((@Finset.filter _ (IsRFull 2) (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)).card : ℝ) ≤
      3 * Real.sqrt X := by
  classical
  let M : ℕ := ⌊X⌋₊
  let U : ℕ → ℕ := fun v ↦ ⌊Real.sqrt X / ((v : ℝ) * Real.sqrt v)⌋₊
  let cover : Finset ℕ :=
    (Finset.Icc 1 M).biUnion fun v ↦ (Finset.Icc 1 (U v)).image fun u ↦ u ^ 2 * v ^ 3
  have hsub : (Finset.Icc 1 M).filter (IsRFull 2) ⊆ cover := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hbM⟩, hfull⟩ := hb
    obtain ⟨u, v, hu1, hv1, _, rfl⟩ := exists_sq_mul_cube_of_isRFull_two hb1 hfull
    have hv_le_v3 : v ≤ v ^ 3 := Nat.le_self_pow (by decide) v
    have hv3_le_b : v ^ 3 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    have hv_mem : v ∈ Finset.Icc 1 M :=
      Finset.mem_Icc.mpr ⟨hv1, hv_le_v3.trans (hv3_le_b.trans hbM)⟩
    have hb_real : (u : ℝ) ^ 2 * (v : ℝ) ^ 3 ≤ X := by
      have h1 : ((u ^ 2 * v ^ 3 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hbM
      push_cast at h1
      exact h1.trans (Nat.floor_le hX)
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv1
    have hsqrt_v_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hsq_le : ((u : ℝ) * ((v : ℝ) * Real.sqrt v)) ^ 2 ≤ X := by
      have hsq : ((v : ℝ) * Real.sqrt v) ^ 2 = (v : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt hv_pos.le]
        ring
      rw [mul_pow, hsq]
      exact hb_real
    have hmul_le : (u : ℝ) * ((v : ℝ) * Real.sqrt v) ≤ Real.sqrt X :=
      Real.le_sqrt_of_sq_le hsq_le
    have hu_le : (u : ℝ) ≤ Real.sqrt X / ((v : ℝ) * Real.sqrt v) :=
      (le_div_iff₀ (mul_pos hv_pos hsqrt_v_pos)).mpr hmul_le
    have huU : u ≤ U v := Nat.le_floor hu_le
    refine Finset.mem_biUnion.mpr ⟨v, hv_mem, Finset.mem_image.mpr ?_⟩
    exact ⟨u, Finset.mem_Icc.mpr ⟨hu1, huU⟩, rfl⟩
  have hcard_le : ((Finset.Icc 1 M).filter (IsRFull 2)).card ≤
      ∑ v ∈ Finset.Icc 1 M, U v := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact Finset.card_image_le.trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  calc
    ((@Finset.filter _ (IsRFull 2) (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)).card : ℝ)
      ≤ ∑ v ∈ Finset.Icc 1 M, (U v : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ v ∈ Finset.Icc 1 M, Real.sqrt X / ((v : ℝ) * Real.sqrt v) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        exact Nat.floor_le (by positivity)
    _ = Real.sqrt X * ∑ v ∈ Finset.Icc 1 M, 1 / ((v : ℝ) * Real.sqrt v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ ≤ Real.sqrt X * 3 :=
        mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le M) (Real.sqrt_nonneg X)
    _ = 3 * Real.sqrt X := by ring

/-- Telescoping tail bound for the reciprocal square series: for `1 ≤ k`,
`∑ u ∈ Finset.Icc (k + 1) M, 1 / (u : ℝ) ^ 2 ≤ 1 / (k : ℝ)`. -/
private lemma sum_Icc_succ_inv_sq_le {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∑ u ∈ Finset.Icc (k + 1) M, 1 / (u : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hMk : M ≤ k
  · have hemp : Finset.Icc (k + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  have hklt : k < M := Nat.lt_of_not_ge hMk
  have hsub : Finset.Icc (k + 1) M =
      (Finset.range (M - k)).map ⟨(· + (k + 1)), add_left_injective (k + 1)⟩ := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hu1, hu2⟩
      exact ⟨u - (k + 1), by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hsub, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have htele : ∑ j ∈ Finset.range (M - k),
      (1 / (((j + k : ℕ) : ℝ)) - 1 / (((j + 1 + k : ℕ) : ℝ))) =
      1 / (k : ℝ) - 1 / ((M : ℝ)) := by
    rw [Finset.sum_range_sub' (fun j ↦ 1 / (((j + k : ℕ) : ℝ))) (M - k)]
    simp only [zero_add]
    have hMk_eq : M - k + k = M := Nat.sub_add_cancel hklt.le
    rw [hMk_eq]
  have hle : ∑ j ∈ Finset.range (M - k), 1 / (((j + (k + 1) : ℕ) : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range (M - k),
        (1 / (((j + k : ℕ) : ℝ)) - 1 / (((j + 1 + k : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj0 : (0 : ℝ) < ((j + k : ℕ) : ℝ) := by positivity
    have hj1 : (0 : ℝ) < ((j + (k + 1) : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((j + k : ℕ) : ℝ) - 1 / ((j + 1 + k : ℕ) : ℝ) =
        1 / (((j + k : ℕ) : ℝ) * ((j + (k + 1) : ℕ) : ℝ)) := by
      have hidx : j + 1 + k = j + (k + 1) := by omega
      have hstep : ((j + (k + 1) : ℕ) : ℝ) = ((j + k : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hidx, hstep]
      field_simp [hj0.ne', (by linarith : ((j + k : ℕ) : ℝ) + 1 ≠ 0)]
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hj0 hj1) ?_
    have hmul : ((j + k : ℕ) : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + k ≤ j + (k + 1))
    nlinarith
  have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith [htele, hle, hM_nn]

/-- Upper bound `≤ 2` on the partial reciprocal square sum `∑ u ∈ Finset.Icc 1 M, 1 / u ^ 2`. -/
private lemma sum_Icc_one_inv_sq_le (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htail := sum_Icc_succ_inv_sq_le (k := 1) le_rfl M
  simp only [Nat.cast_one, one_pow, div_one] at htail ⊢
  linarith

/-- Total reciprocal sum bound for squarefull integers: for every `M : ℕ`,
`∑ b ∈ (Finset.Icc 1 M).filter (IsRFull 2), 1 / (b : ℝ) ≤ 4`. -/
theorem sum_inv_isRFull_two_le (M : ℕ) :
    ∑ b ∈ @Finset.filter _ (IsRFull 2) (Classical.decPred _) (Finset.Icc 1 M),
      1 / (b : ℝ) ≤ 4 := by
  classical
  let F : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ 2 * p.2 ^ 3
  have hsub : (Finset.Icc 1 M).filter (IsRFull 2) ⊆ F.image f := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hbM⟩, hfull⟩ := hb
    obtain ⟨u, v, hu1, hv1, _, rfl⟩ := exists_sq_mul_cube_of_isRFull_two hb1 hfull
    have hu_le : u ≤ u ^ 2 * v ^ 3 :=
      (Nat.le_self_pow (by decide) u).trans (Nat.le_mul_of_pos_right _ (pow_pos hv1 3))
    have hv_le : v ≤ u ^ 2 * v ^ 3 :=
      (Nat.le_self_pow (by decide) v).trans (Nat.le_mul_of_pos_left _ (pow_pos hu1 2))
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨hu1, hu_le.trans hbM⟩
    · exact Finset.mem_Icc.mpr ⟨hv1, hv_le.trans hbM⟩
  have h1 : ∑ b ∈ (Finset.Icc 1 M).filter (IsRFull 2), 1 / (b : ℝ) ≤
      ∑ p ∈ F, 1 / ((f p : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    exact Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
  have hprod_sum : ∑ p ∈ F, 1 / ((f p : ℕ) : ℝ) =
      (∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) ^ 2) * (∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) ^ 3) := by
    dsimp [F, f]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    push_cast
    ring
  have hv_sum : ∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) ^ 3 ≤ 2 := by
    calc
      ∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) ^ 3
        ≤ ∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          exact one_div_le_one_div_of_le (pow_pos (by positivity : (0 : ℝ) < v) 2)
            (pow_le_pow_right₀ hv1 (by decide))
      _ ≤ 2 := sum_Icc_one_inv_sq_le M
  calc
    ∑ b ∈ @Finset.filter _ (IsRFull 2) (Classical.decPred _) (Finset.Icc 1 M), 1 / (b : ℝ)
      ≤ (∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) ^ 2) * (∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) ^ 3) :=
        h1.trans_eq hprod_sum
    _ ≤ 2 * 2 := mul_le_mul (sum_Icc_one_inv_sq_le M) hv_sum
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
    _ = 4 := by norm_num

/-- Tail reciprocal sum bound for squarefull integers strictly exceeding `Z ≥ 1`:
`∑ b ∈ (Finset.Icc 1 M).filter (fun b ↦ IsRFull 2 b ∧ Z < (b : ℝ)), 1 / (b : ℝ)` is at most
`14 / Real.sqrt Z`. -/
theorem sum_inv_isRFull_two_gt_le {Z : ℝ} (hZ : 1 ≤ Z) (M : ℕ) :
    ∑ b ∈ @Finset.filter _ (fun b ↦ IsRFull 2 b ∧ Z < (b : ℝ)) (Classical.decPred _)
        (Finset.Icc 1 M), 1 / (b : ℝ) ≤ 14 / Real.sqrt Z := by
  classical
  let F : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ Z < (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3)
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ 2 * p.2 ^ 3
  have hsub : (Finset.Icc 1 M).filter (fun b ↦ IsRFull 2 b ∧ Z < (b : ℝ)) ⊆ F.image f := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hbM⟩, hfull, hbZ⟩ := hb
    obtain ⟨u, v, hu1, hv1, _, rfl⟩ := exists_sq_mul_cube_of_isRFull_two hb1 hfull
    have hu_le : u ≤ u ^ 2 * v ^ 3 :=
      (Nat.le_self_pow (by decide) u).trans (Nat.le_mul_of_pos_right _ (pow_pos hv1 3))
    have hv_le : v ≤ u ^ 2 * v ^ 3 :=
      (Nat.le_self_pow (by decide) v).trans (Nat.le_mul_of_pos_left _ (pow_pos hu1 2))
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu1, hu_le.trans hbM⟩, Finset.mem_Icc.mpr ⟨hv1, hv_le.trans hbM⟩⟩
    · exact_mod_cast hbZ
  have h1 : ∑ b ∈ (Finset.Icc 1 M).filter (fun b ↦ IsRFull 2 b ∧ Z < (b : ℝ)), 1 / (b : ℝ) ≤
      ∑ p ∈ F, 1 / ((f p : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    exact Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
  let g : ℕ → ℕ → ℝ := fun u v ↦
    if Z < (u : ℝ) ^ 2 * (v : ℝ) ^ 3 then 1 / ((u : ℝ) ^ 2 * (v : ℝ) ^ 3) else 0
  have h2 : ∑ p ∈ F, 1 / ((f p : ℕ) : ℝ) =
      ∑ v ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc 1 M, g u v := by
    dsimp [F, f]
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [g]
    split_ifs <;> simp [Nat.cast_mul, Nat.cast_pow]
  have hZ_pos : 0 < Z := by linarith
  have hsqrtZ_pos : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ_pos
  have hinner : ∀ v ∈ Finset.Icc 1 M,
      ∑ u ∈ Finset.Icc 1 M, g u v ≤ (2 / Real.sqrt Z) * (1 / ((v : ℝ) * Real.sqrt v)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv1
    have hsqrt_v_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hsqrt_v3 : Real.sqrt ((v : ℝ) ^ 3) = (v : ℝ) * Real.sqrt v := by
      have h3 : (v : ℝ) ^ 3 = (v : ℝ) ^ 2 * (v : ℝ) := by ring
      rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv_pos.le]
    by_cases hvZ : (v : ℝ) ^ 3 ≤ Z
    · let A : ℝ := Real.sqrt (Z / (v : ℝ) ^ 3)
      let k : ℕ := ⌊A⌋₊
      have hA1 : 1 ≤ A := by
        dsimp [A]
        exact Real.one_le_sqrt.mpr ((one_le_div (pow_pos hv_pos 3)).mpr hvZ)
      have hk1 : 1 ≤ k := (Nat.one_le_floor_iff A).mpr hA1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hsub_u :
          (Finset.Icc 1 M).filter (fun u : ℕ ↦ Z < (u : ℝ) ^ 2 * (v : ℝ) ^ 3) ⊆
            Finset.Icc (k + 1) M := by
        intro u hu
        rw [Finset.mem_filter, Finset.mem_Icc] at hu
        rcases hu with ⟨⟨hu1, huM⟩, huZ⟩
        have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu1
        have hlt_sq : Z / (v : ℝ) ^ 3 < (u : ℝ) ^ 2 :=
          (div_lt_iff₀ (pow_pos hv_pos 3)).mpr huZ
        have hA_lt_u : A < (u : ℝ) := (Real.sqrt_lt' hu_pos).mpr hlt_sq
        have hk_lt_u : (k : ℝ) < (u : ℝ) := (Nat.floor_le (by positivity)).trans_lt hA_lt_u
        have hk_nat : k < u := by exact_mod_cast hk_lt_u
        exact Finset.mem_Icc.mpr ⟨by omega, huM⟩
      have hsum_u : ∑ u ∈ Finset.Icc 1 M, g u v ≤
          (1 / (v : ℝ) ^ 3) * ∑ u ∈ Finset.Icc (k + 1) M, 1 / (u : ℝ) ^ 2 := by
        have hg_eq : ∑ u ∈ Finset.Icc 1 M, g u v =
            ∑ u ∈ (Finset.Icc 1 M).filter (fun u : ℕ ↦ Z < (u : ℝ) ^ 2 * (v : ℝ) ^ 3),
              1 / ((u : ℝ) ^ 2 * (v : ℝ) ^ 3) :=
          (Finset.sum_filter _ _).symm
        have hsub_sum :
            ∑ u ∈ (Finset.Icc 1 M).filter (fun u : ℕ ↦ Z < (u : ℝ) ^ 2 * (v : ℝ) ^ 3),
              (1 / (v : ℝ) ^ 3) * (1 / (u : ℝ) ^ 2) ≤
              ∑ u ∈ Finset.Icc (k + 1) M, (1 / (v : ℝ) ^ 3) * (1 / (u : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ by positivity
        rw [hg_eq, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun u _ ↦ by ring).trans_le hsub_sum
      have htele := sum_Icc_succ_inv_sq_le hk1 M
      have hA_lt_k1 : A < (k : ℝ) + 1 := Nat.lt_floor_add_one A
      have hA_le_2k : A ≤ 2 * (k : ℝ) := by
        have hk_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      have hk_inv_le : 1 / (k : ℝ) ≤ 2 / A := by
        have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
        rw [div_le_div_iff₀ hk_pos hA_pos]
        linarith
      have hA_eq : A = Real.sqrt Z / ((v : ℝ) * Real.sqrt v) := by
        dsimp [A]
        rw [Real.sqrt_div hZ_pos.le, hsqrt_v3]
      calc
        ∑ u ∈ Finset.Icc 1 M, g u v
          ≤ (1 / (v : ℝ) ^ 3) * ∑ u ∈ Finset.Icc (k + 1) M, 1 / (u : ℝ) ^ 2 := hsum_u
        _ ≤ (1 / (v : ℝ) ^ 3) * (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left htele (by positivity)
        _ ≤ (1 / (v : ℝ) ^ 3) * (2 / A) :=
            mul_le_mul_of_nonneg_left hk_inv_le (by positivity)
        _ = (2 / Real.sqrt Z) * (1 / ((v : ℝ) * Real.sqrt v)) := by
            rw [hA_eq]
            have hvr_ne : (v : ℝ) * Real.sqrt v ≠ 0 := (mul_pos hv_pos hsqrt_v_pos).ne'
            field_simp [hsqrtZ_pos.ne', hv_pos.ne', hvr_ne]
            exact Real.sq_sqrt hv_pos.le
    · have hvZ_gt : Z < (v : ℝ) ^ 3 := lt_of_not_ge hvZ
      have hsum_u : ∑ u ∈ Finset.Icc 1 M, g u v ≤
          (1 / (v : ℝ) ^ 3) * ∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        dsimp [g]
        split_ifs
        · exact le_of_eq (by ring)
        · positivity
      have hsqrt_le : Real.sqrt Z ≤ (v : ℝ) * Real.sqrt v := by
        rw [← hsqrt_v3]
        exact Real.sqrt_le_sqrt hvZ_gt.le
      have hv3_eq : (v : ℝ) ^ 3 = ((v : ℝ) * Real.sqrt v) * ((v : ℝ) * Real.sqrt v) := by
        nlinarith [Real.mul_self_sqrt hv_pos.le]
      calc
        ∑ u ∈ Finset.Icc 1 M, g u v
          ≤ (1 / (v : ℝ) ^ 3) * ∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) ^ 2 := hsum_u
        _ ≤ (1 / (v : ℝ) ^ 3) * 2 :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sq_le M) (by positivity)
        _ = 2 / (((v : ℝ) * Real.sqrt v) * ((v : ℝ) * Real.sqrt v)) := by
            rw [← hv3_eq]; ring
        _ ≤ 2 / (Real.sqrt Z * ((v : ℝ) * Real.sqrt v)) := by
            gcongr
        _ = (2 / Real.sqrt Z) * (1 / ((v : ℝ) * Real.sqrt v)) := by ring
  calc
    ∑ b ∈ @Finset.filter _ (fun b ↦ IsRFull 2 b ∧ Z < (b : ℝ)) (Classical.decPred _)
        (Finset.Icc 1 M), 1 / (b : ℝ)
      ≤ ∑ v ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc 1 M, g u v := by convert h1.trans_eq h2
    _ ≤ ∑ v ∈ Finset.Icc 1 M, (2 / Real.sqrt Z) * (1 / ((v : ℝ) * Real.sqrt v)) :=
        Finset.sum_le_sum hinner
    _ = (2 / Real.sqrt Z) * ∑ v ∈ Finset.Icc 1 M, 1 / ((v : ℝ) * Real.sqrt v) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / Real.sqrt Z) * 3 :=
        mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le M) (by positivity)
    _ = 6 / Real.sqrt Z := by ring
    _ ≤ 14 / Real.sqrt Z := by gcongr; norm_num

end SquarefullCountingTail

/-! ### Mazur's `k`-Powered Integers -/

section IsPowered

/-- A natural number `n` is `k`-*powered* (`PaperLib.Nat.IsPowered k n`, in the sense of Mazur)
if `0 < n` and `(UniqueFactorizationMonoid.radical n : ℝ) ≤ (n : ℝ) ^ (1 / k)`. -/
@[expose] def IsPowered (k : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / k)

/-- Explicit definition of `PaperLib.Nat.IsPowered`. -/
theorem isPowered_def (k : ℝ) (n : ℕ) :
    IsPowered k n = (0 < n ∧ ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / k)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Nat.IsPowered`. -/
@[simp low, grind =]
theorem isPowered_iff {k : ℝ} {n : ℕ} :
    IsPowered k n ↔
      0 < n ∧ ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / k) :=
  Iff.rfl

/-- `0` is never `k`-powered. -/
@[simp]
theorem not_isPowered_zero (k : ℝ) : ¬ IsPowered k 0 := by
  simp [isPowered_iff]

/-- `1` is `k`-powered for every `k : ℝ`. -/
@[simp]
theorem isPowered_one (k : ℝ) : IsPowered k 1 := by
  simp [isPowered_iff]

/-- Any `k`-powered natural number is strictly positive. -/
theorem IsPowered.pos {k : ℝ} {n : ℕ} (h : IsPowered k n) : 0 < n :=
  (isPowered_iff.mp h).1

/-- For `0 < k`, `n` is `k`-powered if and only if `0 < n` and
`((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ^ k ≤ (n : ℝ)`. -/
theorem isPowered_iff_rpow_le {k : ℝ} {n : ℕ} (hk : 0 < k) :
    IsPowered k n ↔ 0 < n ∧ ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ^ k ≤ (n : ℝ) := by
  rw [isPowered_iff]
  refine and_congr_right fun _ ↦ ?_
  have hr_nn : (0 : ℝ) ≤ ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor
  · intro h
    calc
      ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ^ k
        ≤ ((n : ℝ) ^ (1 / k)) ^ k := Real.rpow_le_rpow hr_nn h hk.le
      _ = (n : ℝ) := by
          rw [← Real.rpow_mul hn_nn, one_div_mul_cancel hk.ne', Real.rpow_one]
  · intro h
    calc
      ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ)
        = (((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ^ k) ^ (1 / k) := by
          rw [← Real.rpow_mul hr_nn, mul_one_div_cancel hk.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / k) := Real.rpow_le_rpow (Real.rpow_nonneg hr_nn k) h (by positivity)

/-- For `0 < k` and `1 < n`, `n` is `k`-powered if and only if
`k ≤ Real.log (n : ℝ) / Real.log ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ)`. -/
theorem isPowered_iff_le_log_div_log {k : ℝ} {n : ℕ} (hk : 0 < k) (hn : 1 < n) :
    IsPowered k n ↔
      k ≤ Real.log (n : ℝ) / Real.log ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := by
  rw [isPowered_iff_rpow_le hk, and_iff_right (Nat.zero_lt_of_lt hn)]
  have hrad2 : 2 ≤ UniqueFactorizationMonoid.radical n := Nat.two_le_radical_iff.mpr hn
  have hr1 : (1 : ℝ) < ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < UniqueFactorizationMonoid.radical n)
  have hlog_pos : 0 < Real.log ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) :=
    Real.log_pos hr1
  have hr_pos : (0 : ℝ) < ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hr_pos k) hn_pos, Real.log_rpow hr_pos,
    le_div_iff₀ hlog_pos]

/-- Antitonicity in the exponent: if `0 < k₁ ≤ k₂` and `n` is `k₂`-powered, then `n` is
`k₁`-powered. -/
theorem IsPowered.anti {k₁ k₂ : ℝ} {n : ℕ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) (h : IsPowered k₂ n) :
    IsPowered k₁ n := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hle
  rw [isPowered_iff_rpow_le hk₁]
  obtain ⟨hn0, hr⟩ := (isPowered_iff_rpow_le hk₂).mp h
  refine ⟨hn0, ?_⟩
  have hrad1 : (1 : ℝ) ≤ ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos n
  exact (Real.rpow_le_rpow_of_exponent_le hrad1 hle).trans hr

/-- Coprime multiplicativity: for `0 < k`, if `m` and `n` are coprime and both `k`-powered, then
`m * n` is `k`-powered. -/
theorem IsPowered.mul_of_coprime {k : ℝ} {m n : ℕ} (hk : 0 < k) (hcop : m.Coprime n)
    (hm : IsPowered k m) (hn : IsPowered k n) : IsPowered k (m * n) := by
  rw [isPowered_iff_rpow_le hk]
  obtain ⟨hm0, hrm⟩ := (isPowered_iff_rpow_le hk).mp hm
  obtain ⟨hn0, hrn⟩ := (isPowered_iff_rpow_le hk).mp hn
  refine ⟨Nat.mul_pos hm0 hn0, ?_⟩
  rw [UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hcop), Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast mul_le_mul hrm hrn (Real.rpow_nonneg (Nat.cast_nonneg _) k) (by positivity)

/-- Every positive `r`-full integer with `1 ≤ r` is `r`-powered. -/
theorem IsRFull.isPowered {r n : ℕ} (hr : 1 ≤ r) (hn0 : 0 < n) (hfull : IsRFull r n) :
    IsPowered (r : ℝ) n := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [isPowered_iff_rpow_le hr_pos]
  refine ⟨hn0, ?_⟩
  have hdvd : UniqueFactorizationMonoid.radical n ^ r ∣ n := by
    refine (Nat.factorization_le_iff_dvd
      (pow_ne_zero r UniqueFactorizationMonoid.radical_ne_zero) hn0.ne').mp fun p ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    by_cases hp : p.Prime
    · by_cases hpn : p ∣ n
      · have hrad_le : (UniqueFactorizationMonoid.radical n).factorization p ≤ 1 :=
          UniqueFactorizationMonoid.squarefree_radical.natFactorization_le_one p
        have hn_le : r ≤ n.factorization p :=
          (isRFull_iff_le_factorization hn0.ne').mp hfull p hp hpn
        nlinarith
      · have hnot_rad : ¬ p ∣ UniqueFactorizationMonoid.radical n := fun h ↦
          hpn (h.trans UniqueFactorizationMonoid.radical_dvd_self)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot_rad, mul_zero]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, mul_zero]
      exact Nat.zero_le _
  have hle : UniqueFactorizationMonoid.radical n ^ r ≤ n := Nat.le_of_dvd hn0 hdvd
  rw [Real.rpow_natCast]
  exact_mod_cast hle

/-- No squarefree integer `n > 1` is `k`-powered for `1 < k`. -/
theorem not_isPowered_of_squarefree {k : ℝ} {n : ℕ} (hk : 1 < k) (hn1 : 1 < n)
    (hsf : Squarefree n) : ¬ IsPowered k n := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  rw [isPowered_iff_rpow_le hk0]
  rintro ⟨_, hle⟩
  have hrad : UniqueFactorizationMonoid.radical n = n := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hsf]
  rw [hrad] at hle
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hstrict : (n : ℝ) < (n : ℝ) ^ k := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hk
  linarith

end IsPowered

/-! ### Concrete Witnesses -/

section Witnesses

/-- Witness: `squarefreePart 72 = 1` because `72` is squarefull. -/
theorem squarefreePart_72 : squarefreePart 72 = 1 :=
  squarefreePart_eq_one_iff_isRFull_two.mpr isRFull_two_seventyTwo

/-- Witness: `powerfulPart 72 = 72`. -/
theorem powerfulPart_72 : powerfulPart 72 = 72 := by
  have h := squarefreePart_mul_powerfulPart 72
  rwa [squarefreePart_72, one_mul] at h

/-- Witness: `squarefreePart 360 = 5`. -/
theorem squarefreePart_360 : squarefreePart 360 = 5 := by
  have hcop : Nat.Coprime 5 72 := Nat.prime_five.coprime_iff_not_dvd.mpr (by decide)
  exact (eq_squarefreePart_and_powerfulPart_of_mul_eq Nat.prime_five.squarefree
    isRFull_two_seventyTwo hcop (by norm_num)).1.symm

/-- Witness: `powerfulPart 360 = 72`. -/
theorem powerfulPart_360 : powerfulPart 360 = 72 := by
  have hcop : Nat.Coprime 5 72 := Nat.prime_five.coprime_iff_not_dvd.mpr (by decide)
  exact (eq_squarefreePart_and_powerfulPart_of_mul_eq Nat.prime_five.squarefree
    isRFull_two_seventyTwo hcop (by norm_num)).2.symm

/-- Witness: `648 = 2 ^ 3 * 3 ^ 4` is `3`-powered. -/
theorem isPowered_three_648 : IsPowered 3 648 := by
  have h648 : (648 : ℕ) = 2 ^ 3 * 3 ^ 4 := rfl
  have hfull : IsRFull 3 648 := by
    rw [h648]
    exact isRFull_mul (isRFull_prime_pow Nat.prime_two (by decide))
      (isRFull_prime_pow Nat.prime_three (by decide))
  exact_mod_cast IsRFull.isPowered (by decide : 1 ≤ 3) (by decide : 0 < 648) hfull

/-- Witness: `648` is `(Real.log 648 / Real.log 6)`-powered. -/
theorem isPowered_log_div_648 : IsPowered (Real.log 648 / Real.log 6) 648 := by
  have h648 : (648 : ℕ) = 2 ^ 3 * 3 ^ 4 := rfl
  have hcop : Nat.Coprime (2 ^ 3) (3 ^ 4) :=
    ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow 3 4
  have hrad : UniqueFactorizationMonoid.radical 648 = 6 := by
    rw [h648, UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hcop),
      UniqueFactorizationMonoid.radical_pow_of_prime Nat.prime_two.prime (by decide),
      UniqueFactorizationMonoid.radical_pow_of_prime Nat.prime_three.prime (by decide)]
    norm_num
  have hk_pos : 0 < Real.log 648 / Real.log 6 :=
    _root_.div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 648))
      (Real.log_pos (by norm_num : (1 : ℝ) < 6))
  rw [isPowered_iff_le_log_div_log hk_pos (by decide : 1 < 648), hrad]
  norm_num

/-- Witness: `30 = 2 * 3 * 5` is not `2`-powered. -/
theorem not_isPowered_two_30 : ¬ IsPowered 2 30 := by
  have h30 : (30 : ℕ) = 2 * (3 * 5) := rfl
  have hsf : Squarefree 30 := by
    rw [h30, Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩
  exact not_isPowered_of_squarefree (by norm_num : (1 : ℝ) < 2) (by decide : 1 < 30) hsf

end Witnesses

end PaperLib.Nat
