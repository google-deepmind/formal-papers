module

public import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
public import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic

import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Logarithmic-Integral Bombieri–Vinogradov Equidistribution and the Elliott–Halberstam Conjecture

This module extends the full-moduli Bombieri–Vinogradov theory for Chebyshev's $\psi(y; q, a)$ in
`PaperLib.NumberTheory.Sieve.FullBombieriVinogradov` and the Abel summation machinery in
`PaperLib.NumberTheory.Sieve.ProgressionAsymptotic` to the progression prime-counting function
`Nat.primeCountingMod` measured against the logarithmic-integral main term
`TauCeti.Real.logIntegral y / q.totient`, and defines the canonical Elliott–Halberstam conjecture
predicate under standard Lean axioms.

## Main declarations

- `Nat.maxPrimeCountingLiModErrorInterval`: interval-supremum coprime progression error
  $E_\pi^*(x; q) = \max_{\gcd(a, q) = 1} \sup_{2 \le y \le x}
  |\pi(y; q, a) - \mathrm{li}(y) / \varphi(q)|$
  (extended by $0$ when $x < 2$ or $q = 0$), with `_def`, `_zero_right`, `_of_lt_two`, `_nonneg`,
  `bddAbove_abs_primeCountingMod_sub_logIntegral_Icc`,
  `maxPrimeCountingLiModErrorInterval_le_iff`, `maxPrimeCountingLiModErrorInterval_le`,
  `maxPrimeCountingLiModErrorInterval_mono_left`,
  `abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval`, and concrete
  evaluation witness `Nat.maxPrimeCountingLiModErrorInterval_two_one`.
- `Nat.maxPrimeCountingLiModErrorInterval_le_three_mul_maxPsiModErrorInterval_add`: pointwise
  Abel summation transfer from `Chebyshev.maxPsiModErrorInterval` to
  `Nat.maxPrimeCountingLiModErrorInterval` for all $x \ge 2$ and $q \ge 1$.
- `Nat.exists_bombieri_vinogradov_primeCountingMod`: unconditional full-moduli
  Bombieri–Vinogradov theorem for `Nat.primeCountingMod` relative to
  `TauCeti.Real.logIntegral y / q.totient` up to $Q \le \sqrt{x} / (\log x)^B$.
- `Nat.ElliottHalberstamAt` and `Nat.ElliottHalberstamConjecture`: canonical open-conjecture
  predicates (Elliott and Halberstam, 1968), with `_def` and `_iff` APIs, monotonicity
  `Nat.ElliottHalberstamAt.mono`, `Q \le x^\vartheta / (\log x)^B` corollary
  `Nat.ElliottHalberstamAt.sum_le_of_le_div_rpow_log`, unconditional base case
  `Nat.elliottHalberstamAt_of_lt_half` ($\vartheta < 1 / 2$), and sharpness refutation
  `Nat.not_elliottHalberstamAt_of_one_le` ($\vartheta \ge 1$).

## References

* Benoit Cloitre, *Primes in LCM recurrences*, arXiv:2510.18891 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Nat

open Finset MeasureTheory

/-! ### Interval-supremum logarithmic-integral progression error -/

/-- Maximum coprime logarithmic-integral progression error over the interval $y \in [2, x]$:
$E_\pi^*(x; q) = \max_{0 \le a < q,\, \gcd(a, q) = 1} \sup_{2 \le y \le x}
|\pi(y; q, a) - \mathrm{li}(y) / \varphi(q)|$ when $x \ge 2$ and $q \ge 1$, and $0$ otherwise. -/
noncomputable def maxPrimeCountingLiModErrorInterval (x : ℝ) (q : ℕ) : ℝ :=
  if 2 ≤ x ∧ 1 ≤ q then
    ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
      Real.toNNReal (sSup ((fun y ↦ |(primeCountingMod y q a : ℝ) -
        TauCeti.Real.logIntegral y / q.totient|) '' Set.Icc 2 x)) : NNReal) : ℝ)
  else 0

/-- Definitional formula for `Nat.maxPrimeCountingLiModErrorInterval`. -/
theorem maxPrimeCountingLiModErrorInterval_def (x : ℝ) (q : ℕ) :
    maxPrimeCountingLiModErrorInterval x q =
      if 2 ≤ x ∧ 1 ≤ q then
        ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
          Real.toNNReal (sSup ((fun y ↦ |(primeCountingMod y q a : ℝ) -
            TauCeti.Real.logIntegral y / q.totient|) '' Set.Icc 2 x)) : NNReal) : ℝ)
      else 0 := by rfl

/-- At modulus $q = 0$, `Nat.maxPrimeCountingLiModErrorInterval` vanishes. -/
@[simp, grind =]
theorem maxPrimeCountingLiModErrorInterval_zero_right (x : ℝ) :
    maxPrimeCountingLiModErrorInterval x 0 = 0 := by
  simp [maxPrimeCountingLiModErrorInterval_def]

/-- For $x < 2$, `Nat.maxPrimeCountingLiModErrorInterval` vanishes. -/
@[simp, grind =]
theorem maxPrimeCountingLiModErrorInterval_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) :
    maxPrimeCountingLiModErrorInterval x q = 0 := by
  simp [maxPrimeCountingLiModErrorInterval_def, not_le.mpr hx]

/-- Nonnegativity of `Nat.maxPrimeCountingLiModErrorInterval`. -/
@[simp]
theorem maxPrimeCountingLiModErrorInterval_nonneg (x : ℝ) (q : ℕ) :
    0 ≤ maxPrimeCountingLiModErrorInterval x q := by
  rw [maxPrimeCountingLiModErrorInterval_def]
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

private lemma abs_primeCountingMod_sub_logIntegral_le_two_mul {x : ℝ} (hx : 2 ≤ x) (q : ℕ)
    (b : ℤ) :
    |(primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤ 2 * x := by
  have hpi_nn : 0 ≤ (primeCountingMod x q b : ℝ) := Nat.cast_nonneg _
  have hpi_le : (primeCountingMod x q b : ℝ) ≤ x := by
    rw [primeCountingMod_def]
    have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ b [ZMOD (q : ℤ)])).card ≤ ⌊x⌋₊ :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral x / (q.totient : ℝ) :=
    div_nonneg (TauCeti.Real.logIntegral_nonneg hx) (Nat.cast_nonneg _)
  have hli_le : TauCeti.Real.logIntegral x / (q.totient : ℝ) ≤ 2 * x := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [Nat.totient_zero, Nat.cast_zero, div_zero]; linarith
    · have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
      have h1 : TauCeti.Real.logIntegral x ≤ (x - 2) / Real.log 2 := by
        rw [TauCeti.Real.logIntegral_def]
        simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hx
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := Real.half_le_log_two
      have h2 : (x - 2) / Real.log 2 ≤ 2 * x := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact (_root_.div_le_self (TauCeti.Real.logIntegral_nonneg hx) htot1).trans (h1.trans h2)
  rw [abs_le]; constructor <;> linarith

/-- On $y \in [2, x]$, the discrepancy $|\pi(y; q, a) - \mathrm{li}(y) / \varphi(q)|$ is bounded
above. -/
theorem bddAbove_abs_primeCountingMod_sub_logIntegral_Icc (x : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y ↦ |(primeCountingMod y q a : ℝ) -
      TauCeti.Real.logIntegral y / q.totient|) '' Set.Icc 2 x) := by
  refine ⟨2 * x, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  exact (abs_primeCountingMod_sub_logIntegral_le_two_mul hy2 q a).trans (by linarith)

private lemma filter_range_coprime_nonempty {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.range q).filter (·.Coprime q)).Nonempty :=
  let ⟨r, hr, _⟩ := Chebyshev.exists_mem_range_coprime_modEq hq isCoprime_one_left
  ⟨r, hr⟩

/-- Equivalence characterizing `Nat.maxPrimeCountingLiModErrorInterval x q ≤ B` when $x \ge 2$
and $q \ge 1$. -/
theorem maxPrimeCountingLiModErrorInterval_le_iff {x B : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    maxPrimeCountingLiModErrorInterval x q ≤ B ↔
      ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
        |(primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / q.totient| ≤ B := by
  rw [maxPrimeCountingLiModErrorInterval_def, ite_eq_left ⟨hx, hq⟩]
  have hne_cop := filter_range_coprime_nonempty hq
  have hne_y : (Set.Icc (2 : ℝ) x).Nonempty := Set.nonempty_Icc.mpr hx
  constructor
  · intro h a ha y hy
    have h1 := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun b : ℕ ↦ Real.toNNReal
      (sSup ((fun t ↦ |(primeCountingMod t q b : ℝ) -
        TauCeti.Real.logIntegral t / q.totient|) '' Set.Icc 2 x))) ha)
    have hsup_nn : 0 ≤ sSup ((fun t ↦ |(primeCountingMod t q a : ℝ) -
        TauCeti.Real.logIntegral t / q.totient|) '' Set.Icc 2 x) :=
      (abs_nonneg _).trans
        (le_csSup (bddAbove_abs_primeCountingMod_sub_logIntegral_Icc x q a)
          ⟨2, ⟨le_rfl, hx⟩, rfl⟩)
    rw [Real.coe_toNNReal _ hsup_nn] at h1
    exact (le_csSup (bddAbove_abs_primeCountingMod_sub_logIntegral_Icc x q a)
      ⟨y, hy, rfl⟩).trans (h1.trans h)
  · intro h
    obtain ⟨a₀, ha₀⟩ := hne_cop
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (h a₀ ha₀ 2 ⟨le_rfl, hx⟩)
    rw [← Real.coe_toNNReal B hB_nn, NNReal.coe_le_coe]
    refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
    refine csSup_le (hne_y.image _) ?_
    rintro _ ⟨y, hy, rfl⟩; exact h a ha y hy

/-- Upper-bound criterion for `Nat.maxPrimeCountingLiModErrorInterval`. -/
theorem maxPrimeCountingLiModErrorInterval_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
      |(primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / q.totient| ≤ B) :
    maxPrimeCountingLiModErrorInterval x q ≤ B := by
  by_cases hcond : 2 ≤ x ∧ 1 ≤ q
  · exact (maxPrimeCountingLiModErrorInterval_le_iff hcond.1 hcond.2).mpr h
  · rw [maxPrimeCountingLiModErrorInterval_def, ite_eq_right hcond]; exact hB

/-- Left monotonicity of `Nat.maxPrimeCountingLiModErrorInterval` in the cutoff $x$. -/
theorem maxPrimeCountingLiModErrorInterval_mono_left {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (q : ℕ) :
    maxPrimeCountingLiModErrorInterval x₁ q ≤ maxPrimeCountingLiModErrorInterval x₂ q := by
  by_cases hcond : 2 ≤ x₁ ∧ 1 ≤ q
  · have hx₂ : 2 ≤ x₂ := hcond.1.trans hx
    refine (maxPrimeCountingLiModErrorInterval_le_iff hcond.1 hcond.2).mpr fun a ha y hy ↦ ?_
    exact (maxPrimeCountingLiModErrorInterval_le_iff hx₂ hcond.2).mp le_rfl a ha y
      ⟨hy.1, hy.2.trans hx⟩
  · rw [maxPrimeCountingLiModErrorInterval_def, ite_eq_right hcond]
    exact maxPrimeCountingLiModErrorInterval_nonneg x₂ q

/-- Pointwise progression error bound for `Nat.primeCountingMod` relative to
`TauCeti.Real.logIntegral` on $2 \le y \le x$ and coprime classes modulo $q \ge 1$. -/
theorem abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    {x y : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) :
    |(primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / q.totient| ≤
      maxPrimeCountingLiModErrorInterval x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := Chebyshev.exists_mem_range_coprime_modEq hq hc
  rw [← primeCountingMod_congr y q hr_mod]
  exact (maxPrimeCountingLiModErrorInterval_le_iff (hy2.trans hyx) hq).mp le_rfl r hr_mem y
    ⟨hy2, hyx⟩

/-- Concrete evaluation witness: $E_\pi^*(2; 1) = 1$, since $\pi(2; 1, 0) = 1$ and
$\mathrm{li}(2) = 0$. -/
theorem maxPrimeCountingLiModErrorInterval_two_one :
    maxPrimeCountingLiModErrorInterval 2 1 = 1 := by
  have hfilter : (Finset.range 1).filter (·.Coprime 1) = {0} := by decide
  have hpi : primeCountingMod 2 1 0 = 1 := by
    rw [primeCountingMod_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    decide
  have hIcc : Set.Icc (2 : ℝ) 2 = {2} := Set.Icc_self 2
  rw [maxPrimeCountingLiModErrorInterval_def, ite_eq_left ⟨le_rfl, le_rfl⟩, hfilter,
    Finset.sup_singleton, hIcc, Set.image_singleton, csSup_singleton, Nat.cast_zero, hpi,
    TauCeti.Real.logIntegral_two, Nat.totient_one]
  norm_num

private lemma maxPrimeCountingLiModErrorInterval_le_two_mul {x : ℝ} (hx : 2 ≤ x) (q : ℕ) :
    maxPrimeCountingLiModErrorInterval x q ≤ 2 * x :=
  maxPrimeCountingLiModErrorInterval_le (by linarith) fun a _ y ⟨hy2, hyx⟩ ↦
    (abs_primeCountingMod_sub_logIntegral_le_two_mul hy2 q a).trans (by linarith)

/-! ### Pointwise transfer from Chebyshev's $\psi(y; q, a)$ error -/

private lemma monotone_thetaIntMod (q : ℕ) (b : ℤ) :
    Monotone (fun t : ℝ ↦ Chebyshev.thetaIntMod t q b) := fun t₁ t₂ ht ↦ by
  dsimp only
  rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono ht)))
    fun p _ _ ↦ Real.log_natCast_nonneg p

private lemma primeCountingMod_sub_logIntegral_eq {y : ℝ} (hy : 2 ≤ y) {q : ℕ} (hq : 1 ≤ q)
    (b : ℤ) :
    (primeCountingMod y q b : ℝ) - TauCeti.Real.logIntegral y / (q.totient : ℝ) =
      (Chebyshev.thetaIntMod y q b - y / (q.totient : ℝ)) / Real.log y +
        (2 / Real.log 2) / (q.totient : ℝ) +
        ∫ t in (2 : ℝ)..y,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2) := by
  have hint1 : IntervalIntegrable
      (fun t ↦ Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) volume 2 y :=
    TauCeti.Real.intervalIntegrable_div_mul_log_sq one_lt_two (by linarith)
      ((monotone_thetaIntMod q b).intervalIntegrable)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / (q.totient : ℝ))
      volume 2 y :=
    (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).div_const _
  rw [primeCountingMod_eq_thetaIntMod_div_log_add_integral hy q b,
    TauCeti.Real.logIntegral_eq_div_log_sub_add hy, ← intervalIntegral.integral_of_le hy]
  have hsub_int : (∫ t in (2 : ℝ)..y, Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) -
      (∫ t in (2 : ℝ)..y, (Real.log t ^ 2)⁻¹) / (q.totient : ℝ) =
      ∫ t in (2 : ℝ)..y,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hq0 : (q.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)).ne'
    field_simp
  have hdiv_comm : (y / Real.log y) / (q.totient : ℝ) =
      (y / (q.totient : ℝ)) / Real.log y := div_right_comm _ _ _
  rw [add_div, sub_div, hdiv_comm, sub_div]
  linarith

/-- Pointwise Abel summation transfer from `Chebyshev.maxPsiModErrorInterval` to
`Nat.maxPrimeCountingLiModErrorInterval`: for all $x \ge 2$ and $q \ge 1$,
$E_\pi^*(x; q) \le 3 E_\psi^*(x; q) + 12 \sqrt{x} \log x + 4 / \varphi(q)$. -/
theorem maxPrimeCountingLiModErrorInterval_le_three_mul_maxPsiModErrorInterval_add
    {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    maxPrimeCountingLiModErrorInterval x q ≤
      3 * Chebyshev.maxPsiModErrorInterval x q + 12 * Real.sqrt x * Real.log x +
        4 / (q.totient : ℝ) := by
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let E : ℝ := Chebyshev.maxPsiModErrorInterval x q
  have hE_nn : 0 ≤ E := Chebyshev.maxPsiModErrorInterval_nonneg x q
  have hRHS_nn : 0 ≤ 3 * E + 12 * Real.sqrt x * Real.log x + 4 / (q.totient : ℝ) := by
    positivity
  have hlog2_23 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (Real.log_pos one_lt_two) two_pos]
    linarith [Real.half_le_log_two]
  refine maxPrimeCountingLiModErrorInterval_le hRHS_nn fun a ha y ⟨hy2, hyx⟩ ↦ ?_
  have ha_cop : IsCoprime (a : ℤ) (q : ℤ) := (Finset.mem_filter.mp ha).2.isCoprime
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have htheta_bd : ∀ t ∈ Set.Icc (2 : ℝ) y,
      |Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)| ≤ E + 2 * Real.sqrt t * Real.log t :=
    fun t ⟨ht2, hty⟩ ↦ by
      have hpsi_bd : |Chebyshev.psiIntMod t q a - t / (q.totient : ℝ)| ≤ E :=
        Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval ht2 (hty.trans hyx) hq ha_cop
      have hdiff_nn : 0 ≤ Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a :=
        sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod t q a)
      have hdiff_bd : Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a ≤
          2 * Real.sqrt t * Real.log t :=
        (Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta t q a).trans
          (Chebyshev.psi_sub_theta_le (by linarith))
      have htri : |Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)| ≤
          |Chebyshev.psiIntMod t q a - t / (q.totient : ℝ)| +
            |Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a| := by
        simpa [sub_sub_sub_cancel_left] using abs_sub
          (Chebyshev.psiIntMod t q a - t / (q.totient : ℝ))
          (Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a)
      rw [abs_of_nonneg hdiff_nn] at htri
      linarith
  have hterm1 : |(Chebyshev.thetaIntMod y q a - y / (q.totient : ℝ)) / Real.log y| ≤
      E * (Real.log y)⁻¹ + 2 * Real.sqrt y := by
    rw [abs_div, abs_of_pos hlogy_pos, div_le_iff₀ hlogy_pos]
    have hbd := htheta_bd y ⟨hy2, le_rfl⟩
    calc |Chebyshev.thetaIntMod y q a - y / (q.totient : ℝ)|
        ≤ E + 2 * Real.sqrt y * Real.log y := hbd
      _ = (E * (Real.log y)⁻¹ + 2 * Real.sqrt y) * Real.log y := by
          field_simp [hlogy_pos.ne']
  have hterm2 : (2 / Real.log 2) / (q.totient : ℝ) ≤ 4 / (q.totient : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ htot_pos.le
    rw [div_eq_mul_inv]; linarith
  have hint_theta : IntervalIntegrable
      (fun t ↦ (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
      volume 2 y := by
    have hsub_mono : IntervalIntegrable
        (fun t : ℝ ↦ Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) volume 2 y :=
      (monotone_thetaIntMod q a).intervalIntegrable.sub
        ((continuous_id.div_const (q.totient : ℝ)).intervalIntegrable 2 y)
    exact TauCeti.Real.intervalIntegrable_div_mul_log_sq one_lt_two (by linarith) hsub_mono
  let g : ℝ → ℝ := fun t ↦ E * (t * Real.log t ^ 2)⁻¹ + 3 * (Real.sqrt t)⁻¹
  have hg_cont : ContinuousOn g (Set.uIcc 2 y) := by
    intro t ht
    rw [Set.uIcc_of_le hy2] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 hlog2
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
    exact ((continuousAt_const.mul
      ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden)).add
      (continuousAt_const.mul
        ((Real.continuous_sqrt.continuousAt).inv₀ hsqrt_ne))).continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.uIcc (2 : ℝ) y,
      HasDerivAt (fun u : ℝ ↦ -(E * (Real.log u)⁻¹) + 6 * Real.sqrt u) (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hy2] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : t ≠ 1 := by linarith [ht.1]
    have htm1 : t ≠ -1 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(E * (Real.log u)⁻¹)) (E * (t * Real.log t ^ 2)⁻¹) t := by
      refine ((Real.hasDerivAt_inv_log ht0 ht1 htm1).const_mul E).neg.congr_deriv ?_
      field_simp
    have hd2 : HasDerivAt (fun u : ℝ ↦ 6 * Real.sqrt u) (3 * (Real.sqrt t)⁻¹) t := by
      refine ((Real.hasDerivAt_sqrt ht0).const_mul 6).congr_deriv ?_
      ring
    exact hd1.add hd2
  have hterm3 : |∫ t in (2 : ℝ)..y,
        (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
      E * (Real.log 2)⁻¹ - E * (Real.log y)⁻¹ + 6 * Real.sqrt y - 6 * Real.sqrt 2 := by
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) y,
        |(Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤ g t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hlogt_gt : (2 / 3 : ℝ) < Real.log t :=
        hlog2_23.trans_le (Real.log_le_log zero_lt_two ht.1)
      have hden_pos : 0 < t * Real.log t ^ 2 := mul_pos ht_pos (pow_pos hlogt_pos 2)
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      have hinv_t : (Real.sqrt t)⁻¹ * t = Real.sqrt t := by
        calc (Real.sqrt t)⁻¹ * t = (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t) := by rw [hsqt]
          _ = Real.sqrt t := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have hrat : 2 * Real.sqrt t * Real.log t ≤ (3 * (Real.sqrt t)⁻¹) * (t * Real.log t ^ 2) := by
        calc 2 * Real.sqrt t * Real.log t
            ≤ (3 * Real.log t) * Real.sqrt t * Real.log t := by
              have h23 : 2 ≤ 3 * Real.log t := by linarith
              nlinarith [mul_nonneg hsqrt_pos.le hlogt_pos.le]
          _ = 3 * ((Real.sqrt t)⁻¹ * t) * Real.log t ^ 2 := by rw [hinv_t]; ring
          _ = (3 * (Real.sqrt t)⁻¹) * (t * Real.log t ^ 2) := by ring
      calc |Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)|
          ≤ E + 2 * Real.sqrt t * Real.log t := htheta_bd t ht
        _ ≤ E * ((t * Real.log t ^ 2)⁻¹ * (t * Real.log t ^ 2)) +
              (3 * (Real.sqrt t)⁻¹) * (t * Real.log t ^ 2) := by
            rw [inv_mul_cancel₀ hden_pos.ne', mul_one]
            exact _root_.add_le_add le_rfl hrat
        _ = g t * (t * Real.log t ^ 2) := by dsimp [g]; ring
    calc |∫ t in (2 : ℝ)..y,
          (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)|
        ≤ ∫ t in (2 : ℝ)..y,
            |(Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hy2
      _ ≤ ∫ t in (2 : ℝ)..y, g t :=
          intervalIntegral.integral_mono_on hy2 hint_theta.abs hg_cont.intervalIntegrable hpt
      _ = (-(E * (Real.log y)⁻¹) + 6 * Real.sqrt y) -
            (-(E * (Real.log 2)⁻¹) + 6 * Real.sqrt 2) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable
      _ = E * (Real.log 2)⁻¹ - E * (Real.log y)⁻¹ + 6 * Real.sqrt y - 6 * Real.sqrt 2 := by ring
  rw [primeCountingMod_sub_logIntegral_eq hy2 hq a]
  have htri1 := abs_add_le
    ((Chebyshev.thetaIntMod y q a - y / (q.totient : ℝ)) / Real.log y +
      (2 / Real.log 2) / (q.totient : ℝ))
    (∫ t in (2 : ℝ)..y,
      (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
  have htri2 := abs_add_le
    ((Chebyshev.thetaIntMod y q a - y / (q.totient : ℝ)) / Real.log y)
    ((2 / Real.log 2) / (q.totient : ℝ))
  have hpos2 : |(2 / Real.log 2) / (q.totient : ℝ)| = (2 / Real.log 2) / (q.totient : ℝ) :=
    abs_of_nonneg (by positivity)
  have hE_le : E * (Real.log 2)⁻¹ ≤ 3 * E := by
    calc E * (Real.log 2)⁻¹ ≤ E * 2 := mul_le_mul_of_nonneg_left hlog2_inv hE_nn
      _ ≤ 3 * E := by linarith
  have hsqrt_le : 8 * Real.sqrt y ≤ 12 * Real.sqrt x * Real.log x := by
    have hlogx_23 : 2 / 3 ≤ Real.log x :=
      hlog2_23.le.trans (Real.log_le_log zero_lt_two hx)
    have h1 : 8 * Real.sqrt y ≤ 8 * Real.sqrt x :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyx) (by norm_num)
    have h2 : 8 * Real.sqrt x ≤ 12 * Real.sqrt x * Real.log x := by
      have hmul := mul_le_mul_of_nonneg_left hlogx_23 (Real.sqrt_nonneg x)
      linarith
    exact h1.trans h2
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith

/-! ### Full-moduli Bombieri–Vinogradov theorem for `Nat.primeCountingMod` -/

/-- **Full-moduli Bombieri–Vinogradov theorem for `Nat.primeCountingMod`**: for every $A > 0$,
there exist constants $B > 0$ and $C > 0$ such that for all $x \ge 2$ and
$Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^{\lfloor Q \rfloor_+} E_\pi^*(x; q) \le C \frac{x}{(\log x)^A}$. -/
theorem exists_bombieri_vinogradov_primeCountingMod (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨B₀, hB₀, C₀, hC₀, hBV⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod A hA
  obtain ⟨X₀, hX₀, hlog_sqrt⟩ := Real.exists_threshold_rpow_log_le (A + 1) (1 / 2) (by norm_num)
  let B : ℝ := max B₀ (A + 1)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < A + 1) (le_max_right _ _)
  have hX₀_ge2 : 2 ≤ X₀ :=
    (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20))).trans hX₀
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_big : ℝ := 3 * C₀ + 108
  let C_small : ℝ := ((Real.log X₀) ^ A / 2) * (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀) + 1
  refine ⟨B, hB, max C_big C_small, lt_max_of_lt_left (by positivity), fun x hx Q hQ ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt Q 0 with hQ0 | hQ_pos
  · rw [Nat.floor_of_nonpos hQ0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    positivity
  have hQ_fl : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
  by_cases hbig : X₀ ≤ x
  · have hx20 : Real.exp 20 ≤ x := hX₀.trans hbig
    have hlogx_ge20 : 20 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
    have hlogx1 : 1 ≤ Real.log x := by linarith
    have hQ_B₀ : Q ≤ Real.sqrt x / (Real.log x) ^ B₀ := hQ.trans (div_le_div_of_nonneg_left
      (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos hlogx_pos _)
      (Real.rpow_le_rpow_of_exponent_le hlogx1 (le_max_left _ _)))
    have hQ_A1 : Q ≤ Real.sqrt x / (Real.log x) ^ (A + 1) := hQ.trans (div_le_div_of_nonneg_left
      (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos hlogx_pos _)
      (Real.rpow_le_rpow_of_exponent_le hlogx1 (le_max_right _ _)))
    have hQ_sqrt : Q ≤ Real.sqrt x := hQ_A1.trans (_root_.div_le_self (Real.sqrt_nonneg x)
      (Real.one_le_rpow hlogx1 (by positivity)))
    have hsum_pt : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
        (3 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModErrorInterval x q) +
          ((⌊Q⌋₊ : ℝ) * (12 * Real.sqrt x * Real.log x)) +
          (4 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) := by
      have h1 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (3 * Chebyshev.maxPsiModErrorInterval x q +
            12 * Real.sqrt x * Real.log x + 4 * (q.totient : ℝ)⁻¹) :=
        Finset.sum_le_sum fun q hq ↦ by
          simpa only [div_eq_mul_inv] using
            maxPrimeCountingLiModErrorInterval_le_three_mul_maxPsiModErrorInterval_add hx
              (Finset.mem_Icc.mp hq).1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      exact h1
    have ht1 : 3 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModErrorInterval x q ≤
        3 * C₀ * x / (Real.log x) ^ A := by
      have h := mul_le_mul_of_nonneg_left (hBV x hx Q hQ_B₀) (by norm_num : (0 : ℝ) ≤ 3)
      linarith [show 3 * (C₀ * x / (Real.log x) ^ A) = 3 * C₀ * x / (Real.log x) ^ A by ring]
    have ht2 : (⌊Q⌋₊ : ℝ) * (12 * Real.sqrt x * Real.log x) ≤ 12 * x / (Real.log x) ^ A := by
      have hpow : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_one]
      calc (⌊Q⌋₊ : ℝ) * (12 * Real.sqrt x * Real.log x)
          ≤ (Real.sqrt x / (Real.log x) ^ (A + 1)) * (12 * Real.sqrt x * Real.log x) :=
            mul_le_mul_of_nonneg_right (hQ_fl.trans hQ_A1) (by positivity)
        _ = 12 * x / (Real.log x) ^ A := by
            rw [hpow]
            field_simp [hlogx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos A).ne']
            rw [Real.sq_sqrt (by linarith)]
    have ht3 : 4 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ ≤ 96 * x / (Real.log x) ^ A := by
      have hinv := mul_le_mul_of_nonneg_left (sum_Icc_inv_totient_le ⌊Q⌋₊)
        (by norm_num : (0 : ℝ) ≤ 4)
      have hlog_fl : Real.log (⌊Q⌋₊ : ℝ) + 1 ≤ 2 * Real.log x := by
        rcases Nat.eq_zero_or_pos ⌊Q⌋₊ with h0 | hfl_pos
        · simp [h0]; linarith
        · have hfl_le_x : (⌊Q⌋₊ : ℝ) ≤ x := hQ_fl.trans (hQ_sqrt.trans
            (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩))
          linarith [Real.log_le_log (Nat.cast_pos.mpr hfl_pos) hfl_le_x]
      have hlog_le : Real.log x ≤ x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
        have hsqrt_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        have hthr : (Real.log x) ^ (A + 1) ≤ Real.sqrt x := by
          simpa [Real.sqrt_eq_rpow] using hlog_sqrt x hbig
        calc Real.log x * (Real.log x) ^ A = (Real.log x) ^ (A + 1) := by
              rw [Real.rpow_add hlogx_pos, Real.rpow_one, mul_comm]
          _ ≤ Real.sqrt x := hthr
          _ ≤ x := hsqrt_le_x
      calc 4 * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹
          ≤ 4 * (12 * (Real.log (⌊Q⌋₊ : ℝ) + 1)) := hinv
        _ ≤ 4 * (12 * (2 * Real.log x)) := by linarith
        _ = 96 * Real.log x := by ring
        _ ≤ 96 * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
        _ = 96 * x / (Real.log x) ^ A := by ring
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q
        ≤ C_big * x / (Real.log x) ^ A := by
          dsimp [C_big]
          linarith [show (3 * C₀ + 108) * x / (Real.log x) ^ A =
            3 * C₀ * x / (Real.log x) ^ A + 12 * x / (Real.log x) ^ A +
              96 * x / (Real.log x) ^ A by ring]
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (by positivity)
  · have hx_lt : x < X₀ := not_le.mp hbig
    have hlog_le : (Real.log 2) ^ B ≤ (Real.log x) ^ B :=
      Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hx) hB.le
    have hQ_ub : (⌊Q⌋₊ : ℝ) ≤ Real.sqrt X₀ / (Real.log 2) ^ B :=
      hQ_fl.trans (hQ.trans (div_le_div₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt hx_lt.le) (Real.rpow_pos_of_pos hlog2_pos _) hlog_le))
    have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q ≤ 2 * X₀ :=
      fun q _ ↦ (maxPrimeCountingLiModErrorInterval_le_two_mul hx q).trans (by linarith)
    have hcard_le : ((Finset.Icc 1 ⌊Q⌋₊).card : ℝ) ≤ Real.sqrt X₀ / (Real.log 2) ^ B := by
      simpa using hQ_ub
    have hrhs_lb : C_small * (2 / (Real.log X₀) ^ A) ≤
        max C_big C_small * x / (Real.log x) ^ A := by
      have hx_div : 2 / (Real.log X₀) ^ A ≤ x / (Real.log x) ^ A :=
        div_le_div₀ (by positivity) hx (Real.rpow_pos_of_pos hlogx_pos _)
          (Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hx_lt.le) hA.le)
      calc C_small * (2 / (Real.log X₀) ^ A)
          ≤ max C_big C_small * (x / (Real.log x) ^ A) :=
            mul_le_mul (le_max_right _ _) hx_div (by positivity) (by positivity)
        _ = max C_big C_small * x / (Real.log x) ^ A := mul_div_assoc' _ _ _
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q
        ≤ ((Finset.Icc 1 ⌊Q⌋₊).card : ℝ) * (2 * X₀) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ C_small * (2 / (Real.log X₀) ^ A) := by
          dsimp [C_small]
          have heq : (((Real.log X₀) ^ A / 2) * (Real.sqrt X₀ / (Real.log 2) ^ B) *
              (2 * X₀)) * (2 / (Real.log X₀) ^ A) =
              (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀) := by
            field_simp [(Real.rpow_pos_of_pos hlogX₀_pos A).ne']
          linarith [show (0 : ℝ) ≤ 2 / (Real.log X₀) ^ A by positivity]
      _ ≤ max C_big C_small * x / (Real.log x) ^ A := hrhs_lb

/-! ### Canonical Elliott–Halberstam Conjecture -/

/-- **Elliott–Halberstam level-$\vartheta$ distribution hypothesis**
(P. D. T. A. Elliott and H. Halberstam, *A conjecture in prime number theory*,
Symposia Mathematica **4** (1968), 59–72): for every $A > 0$, there exists $C > 0$ such that
$\sum_{q=1}^{\lfloor x^\vartheta \rfloor_+} E_\pi^*(x; q) \le C x / (\log x)^A$ for all
$x \ge 2$. -/
def ElliottHalberstamAt (ϑ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
      C * x / (Real.log x) ^ A

/-- Definitional unfolding of `Nat.ElliottHalberstamAt`. -/
theorem elliottHalberstamAt_def (ϑ : ℝ) :
    ElliottHalberstamAt ϑ =
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
          C * x / (Real.log x) ^ A) := by rfl

/-- Characterization of `Nat.ElliottHalberstamAt`. -/
@[simp, grind =]
theorem elliottHalberstamAt_iff (ϑ : ℝ) :
    ElliottHalberstamAt ϑ ↔
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
          C * x / (Real.log x) ^ A := by rfl

/-- **The Elliott–Halberstam Conjecture** (P. D. T. A. Elliott and H. Halberstam,
*A conjecture in prime number theory*, Symposia Mathematica **4** (1968), 59–72):
the primes have level of distribution $\vartheta$ for every $\vartheta \in (0, 1)$, i.e.
`Nat.ElliottHalberstamAt ϑ` holds for all $\vartheta \in (0, 1)$. -/
def ElliottHalberstamConjecture : Prop :=
  ∀ ϑ ∈ Set.Ioo (0 : ℝ) 1, ElliottHalberstamAt ϑ

/-- Definitional unfolding of `Nat.ElliottHalberstamConjecture`. -/
theorem elliottHalberstamConjecture_def :
    ElliottHalberstamConjecture =
      (∀ ϑ ∈ Set.Ioo (0 : ℝ) 1, ElliottHalberstamAt ϑ) := by rfl

/-- Characterization of `Nat.ElliottHalberstamConjecture` in expanded form. -/
@[simp, grind =]
theorem elliottHalberstamConjecture_iff :
    ElliottHalberstamConjecture ↔
      ∀ ϑ : ℝ, 0 < ϑ → ϑ < 1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
          C * x / (Real.log x) ^ A := by
  simp only [elliottHalberstamConjecture_def, Set.mem_Ioo, and_imp, elliottHalberstamAt_iff]

/-- Levelwise characterization of `Nat.ElliottHalberstamConjecture`. -/
theorem elliottHalberstamConjecture_iff_forall :
    ElliottHalberstamConjecture ↔ ∀ ϑ ∈ Set.Ioo (0 : ℝ) 1, ElliottHalberstamAt ϑ :=
  Iff.rfl

/-- Projection from `Nat.ElliottHalberstamConjecture` to `Nat.ElliottHalberstamAt ϑ` for
$\vartheta \in (0, 1)$. -/
theorem ElliottHalberstamConjecture.elliottHalberstamAt (h : ElliottHalberstamConjecture)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1) : ElliottHalberstamAt ϑ :=
  h ϑ hϑ

/-- Monotonicity of `Nat.ElliottHalberstamAt`: if level $\vartheta_2$ holds and
$\vartheta_1 \le \vartheta_2$, then level $\vartheta_1$ holds. -/
theorem ElliottHalberstamAt.mono {ϑ₁ ϑ₂ : ℝ} (h : ϑ₁ ≤ ϑ₂) (h₂ : ElliottHalberstamAt ϑ₂) :
    ElliottHalberstamAt ϑ₁ := by
  intro A hA
  obtain ⟨C, hC, hbound⟩ := h₂ A hA
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hpow : x ^ ϑ₁ ≤ x ^ ϑ₂ := Real.rpow_le_rpow_of_exponent_le (by linarith) h
  have hsub : Finset.Icc 1 ⌊x ^ ϑ₁⌋₊ ⊆ Finset.Icc 1 ⌊x ^ ϑ₂⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hpow)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    maxPrimeCountingLiModErrorInterval_nonneg x _).trans (hbound x hx)

/-- Polylogarithmic-cutoff corollary of `Nat.ElliottHalberstamAt ϑ`: for every $A > 0$ and
$B \ge 0$, $\sum_{q=1}^{\lfloor Q \rfloor_+} E_\pi^*(x; q) \le C x / (\log x)^A$ holds
uniformly for all $x \ge 2$ and $Q \le x^\vartheta / (\log x)^B$. -/
theorem ElliottHalberstamAt.sum_le_of_le_div_rpow_log {ϑ : ℝ} (hϑ : ElliottHalberstamAt ϑ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, Q ≤ x ^ ϑ / (Real.log x) ^ B →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨C₀, hC₀, hbound⟩ := hϑ A hA
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_small : ℝ := 3 * ((3 : ℝ) ^ max ϑ 0 / (Real.log 2) ^ B) + 1
  refine ⟨max C₀ C_small, lt_max_of_lt_left hC₀, fun x hx Q hQ ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hexp : Real.exp 1 ≤ x
  · have hlogx1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hQ_le : Q ≤ x ^ ϑ := hQ.trans (_root_.div_le_self (Real.rpow_nonneg (by linarith) _)
      (Real.one_le_rpow hlogx1 hB))
    have hsub : Finset.Icc 1 ⌊Q⌋₊ ⊆ Finset.Icc 1 ⌊x ^ ϑ⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hQ_le)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      maxPrimeCountingLiModErrorInterval_nonneg x _).trans ?_
    exact (hbound x hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))
  · have hx_lt : x < Real.exp 1 := not_le.mp hexp
    have hx3 : x ≤ 3 := hx_lt.le.trans Real.exp_one_lt_three.le
    have hlogx_le1 : Real.log x ≤ 1 := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) hx_lt.le
    rcases le_or_gt Q 0 with hQ0 | hQ_pos
    · rw [Nat.floor_of_nonpos hQ0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
      positivity
    have hpow_le : x ^ ϑ ≤ (3 : ℝ) ^ max ϑ 0 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by linarith) hx3 (le_max_right _ _))
    have hlog_le : (Real.log 2) ^ B ≤ (Real.log x) ^ B :=
      Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hx) hB
    have hQ_ub : (⌊Q⌋₊ : ℝ) ≤ (3 : ℝ) ^ max ϑ 0 / (Real.log 2) ^ B :=
      (Nat.floor_le hQ_pos.le).trans (hQ.trans (div_le_div₀ (by positivity) hpow_le
        (Real.rpow_pos_of_pos hlog2_pos _) hlog_le))
    have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q ≤ 6 :=
      fun q _ ↦ (maxPrimeCountingLiModErrorInterval_le_two_mul hx q).trans (by linarith)
    have hlogA_le1 : (Real.log x) ^ A ≤ 1 := Real.rpow_le_one hlogx_pos.le hlogx_le1 hA.le
    have hdiv_ge2 : 2 ≤ x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
      nlinarith
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPrimeCountingLiModErrorInterval x q
        ≤ ((Finset.Icc 1 ⌊Q⌋₊).card : ℝ) * 6 :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((3 : ℝ) ^ max ϑ 0 / (Real.log 2) ^ B) * 6 := by
          simpa using mul_le_mul_of_nonneg_right hQ_ub (by norm_num : (0 : ℝ) ≤ 6)
      _ ≤ C_small * 2 := by dsimp [C_small]; linarith
      _ ≤ max C₀ C_small * (x / (Real.log x) ^ A) :=
          mul_le_mul (le_max_right _ _) hdiv_ge2 (by norm_num) (by positivity)
      _ = max C₀ C_small * x / (Real.log x) ^ A := mul_div_assoc' _ _ _

/-- **Unconditional Bombieri–Vinogradov base case ($\vartheta < 1 / 2$)**:
`Nat.ElliottHalberstamAt ϑ` holds unconditionally under standard Lean axioms for every
$\vartheta < 1 / 2$. -/
theorem elliottHalberstamAt_of_lt_half {ϑ : ℝ} (hϑ : ϑ < 1 / 2) : ElliottHalberstamAt ϑ := by
  intro A hA
  obtain ⟨B, _, C₀, hC₀, hBV⟩ := exists_bombieri_vinogradov_primeCountingMod A hA
  obtain ⟨X₀, hX₀, hthr⟩ := Real.exists_threshold_rpow_log_le B (1 / 2 - ϑ) (by linarith)
  have hX₀_ge2 : 2 ≤ X₀ :=
    (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20))).trans hX₀
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  let C_small : ℝ := ((Real.log X₀) ^ A / 2) * ((X₀ ^ max ϑ 0) * (2 * X₀)) + 1
  refine ⟨max C₀ C_small, lt_max_of_lt_left hC₀, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : X₀ ≤ x
  · have hx_pos : 0 < x := by linarith
    have hlogB_pos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hlogx_pos B
    have hQ : x ^ ϑ ≤ Real.sqrt x / (Real.log x) ^ B := by
      rw [le_div_iff₀ hlogB_pos, Real.sqrt_eq_rpow]
      calc x ^ ϑ * (Real.log x) ^ B ≤ x ^ ϑ * x ^ (1 / 2 - ϑ) :=
            mul_le_mul_of_nonneg_left (hthr x hbig) (by positivity)
        _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    refine (hBV x hx (x ^ ϑ) hQ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))
  · have hx_lt : x < X₀ := not_le.mp hbig
    have hpow_le : x ^ ϑ ≤ X₀ ^ max ϑ 0 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by linarith) hx_lt.le (le_max_right _ _))
    have hfl_le : (⌊x ^ ϑ⌋₊ : ℝ) ≤ X₀ ^ max ϑ 0 :=
      (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans hpow_le
    have hpt : ∀ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q ≤ 2 * X₀ :=
      fun q _ ↦ (maxPrimeCountingLiModErrorInterval_le_two_mul hx q).trans (by linarith)
    have hcard_le : ((Finset.Icc 1 ⌊x ^ ϑ⌋₊).card : ℝ) ≤ X₀ ^ max ϑ 0 := by simpa using hfl_le
    have hrhs_lb : C_small * (2 / (Real.log X₀) ^ A) ≤
        max C₀ C_small * x / (Real.log x) ^ A := by
      have hx_div : 2 / (Real.log X₀) ^ A ≤ x / (Real.log x) ^ A :=
        div_le_div₀ (by positivity) hx (Real.rpow_pos_of_pos hlogx_pos _)
          (Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hx_lt.le) hA.le)
      calc C_small * (2 / (Real.log X₀) ^ A)
          ≤ max C₀ C_small * (x / (Real.log x) ^ A) :=
            mul_le_mul (le_max_right _ _) hx_div (by positivity) (by positivity)
        _ = max C₀ C_small * x / (Real.log x) ^ A := mul_div_assoc' _ _ _
    calc ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q
        ≤ ((Finset.Icc 1 ⌊x ^ ϑ⌋₊).card : ℝ) * (2 * X₀) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ X₀ ^ max ϑ 0 * (2 * X₀) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ C_small * (2 / (Real.log X₀) ^ A) := by
          dsimp [C_small]
          have heq : (((Real.log X₀) ^ A / 2) * (X₀ ^ max ϑ 0 * (2 * X₀))) *
              (2 / (Real.log X₀) ^ A) = X₀ ^ max ϑ 0 * (2 * X₀) := by
            field_simp [(Real.rpow_pos_of_pos hlogX₀_pos A).ne']
          linarith [show (0 : ℝ) ≤ 2 / (Real.log X₀) ^ A by positivity]
      _ ≤ max C₀ C_small * x / (Real.log x) ^ A := hrhs_lb

/-- **Sharpness refutation ($\vartheta \ge 1$)**: `Nat.ElliottHalberstamAt ϑ` fails for every
$\vartheta \ge 1$. For any odd $q \in (x / 2 + 1, x]$ ($q \ge 5$), the residue class
$q - 1 \pmod q$ contains no prime $\le x$, forcing $E_\pi^*(x; q) \ge \mathrm{li}(x) / q
\ge 1 / (2 \log x)$ across $\ge x / 8$ moduli. -/
theorem not_elliottHalberstamAt_of_one_le {ϑ : ℝ} (hϑ : 1 ≤ ϑ) : ¬ ElliottHalberstamAt ϑ := by
  intro hEH
  obtain ⟨C, hC, hbound⟩ := hEH 2 (by norm_num)
  let N : ℕ := Nat.ceil (Real.exp (16 * C + 1)) + 4
  have hN4 : 4 ≤ N := Nat.le_add_left 4 _
  let x : ℝ := (4 * N : ℕ)
  have hx16 : 16 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 16 ≤ 4 * N)
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_gt : 16 * C < Real.log x := by
    have h1 : Real.exp (16 * C + 1) ≤ x := by
      have hceil : Real.exp (16 * C + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 4)
      dsimp [x]; push_cast; linarith [Real.exp_pos (16 * C + 1)]
    have h2 : 16 * C + 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    linarith
  have hx_le_rpow : x ≤ x ^ ϑ := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hϑ
  let S : Finset ℕ := (Finset.Icc (2 * N + 3) (4 * N)).filter Odd
  have hS_sub : S ⊆ Finset.Icc 1 ⌊x ^ ϑ⌋₊ := fun q hq ↦ by
    have hq_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hqx : (q : ℝ) ≤ x ^ ϑ :=
      (by dsimp [x]; exact_mod_cast hq_mem.2 : (q : ℝ) ≤ x).trans hx_le_rpow
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hqx⟩
  have hli_lb : x / (2 * Real.log x) ≤ TauCeti.Real.logIntegral x := calc
    x / (2 * Real.log x) = (x / 2) / Real.log x := by ring
    _ ≤ (x - 2) / Real.log x := div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
    _ ≤ TauCeti.Real.logIntegral x := TauCeti.Real.le_logIntegral hx2
  have hS_pt : ∀ q ∈ S, 1 / (2 * Real.log x) ≤ maxPrimeCountingLiModErrorInterval x q := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hq_odd⟩
    rcases Finset.mem_Icc.mp hqI with ⟨hq_lo, hq_hi⟩
    have hq5 : 5 ≤ q := by omega
    have hcop : IsCoprime ((q - 1 : ℕ) : ℤ) (q : ℤ) :=
      ⟨-1, 1, by zify [show 1 ≤ q by omega]; ring⟩
    have hpi0 : primeCountingMod x q ((q - 1 : ℕ) : ℤ) = 0 := by
      rw [primeCountingMod_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr, hmod⟩
      have hfl : ⌊x⌋₊ = 4 * N := by dsimp [x]; exact Nat.floor_natCast (4 * N)
      rw [hfl, Finset.mem_Icc] at hpI
      have hdvd : q ∣ p + 1 := by
        have hzdvd : (q : ℤ) ∣ (p : ℤ) + 1 := by
          have hd : (q : ℤ) ∣ (p : ℤ) - ((q - 1 : ℕ) : ℤ) :=
            Int.ModEq.dvd hmod.symm
          rcases hd with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          zify [show 1 ≤ q by omega] at hk ⊢
          linarith
        exact_mod_cast hzdvd
      rcases hdvd with ⟨k, hk⟩
      have hk_ne0 : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; omega
      have hk_lt2 : k < 2 := by
        by_contra! hk2
        have : q * 2 ≤ q * k := Nat.mul_le_mul_left q hk2
        omega
      have hk1 : k = 1 := by omega
      subst hk1; rw [mul_one] at hk
      have hp_eq : p = q - 1 := by omega
      have hp_even : 2 ∣ p := by
        rcases hq_odd with ⟨m, rfl⟩
        rw [hp_eq]; exact ⟨m, by omega⟩
      have hp2 : p = 2 := ((hpr.eq_one_or_self_of_dvd 2 hp_even).resolve_left (by decide)).symm
      omega
    have herr := abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
      hx2 le_rfl (by omega : 1 ≤ q) hcop
    rw [hpi0, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (TauCeti.Real.logIntegral_nonneg hx2) (Nat.cast_nonneg _))] at herr
    have htot_le : (q.totient : ℝ) ≤ x := by
      dsimp [x]; exact_mod_cast (Nat.totient_le q).trans hq_hi
    have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    calc 1 / (2 * Real.log x) = (x / (2 * Real.log x)) / x := by
          field_simp [hx_pos.ne']
      _ ≤ TauCeti.Real.logIntegral x / (q.totient : ℝ) :=
          div_le_div₀ (TauCeti.Real.logIntegral_nonneg hx2) hli_lb htot_pos htot_le
      _ ≤ maxPrimeCountingLiModErrorInterval x q := herr
  have hS_card : x / 8 ≤ (S.card : ℝ) := by
    let I : Finset ℕ := Finset.Icc (N + 1) (2 * N - 1)
    have himg : I.image (fun k ↦ 2 * k + 1) ⊆ S := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    have hinj : Set.InjOn (fun k : ℕ ↦ 2 * k + 1) I := fun k₁ _ k₂ _ h ↦ by dsimp at h; omega
    have hcard_le : I.card ≤ S.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    have hI_card : I.card = N - 1 := by
      dsimp [I]; rw [Nat.card_Icc]; omega
    have hx8 : x ≤ 8 * ((N - 1 : ℕ) : ℝ) := by
      dsimp [x]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      linarith [show (4 : ℝ) ≤ N by exact_mod_cast hN4]
    have hcast : ((N - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hI_card ▸ hcard_le
    linarith
  have hsum_lb : x / (16 * Real.log x) ≤
      ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q := by
    calc x / (16 * Real.log x)
        = (x / 8) * (1 / (2 * Real.log x)) := by ring
      _ ≤ (S.card : ℝ) * (1 / (2 * Real.log x)) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = ∑ _q ∈ S, (1 / (2 * Real.log x)) := by simp
      _ ≤ ∑ q ∈ S, maxPrimeCountingLiModErrorInterval x q := Finset.sum_le_sum hS_pt
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊x ^ ϑ⌋₊, maxPrimeCountingLiModErrorInterval x q :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦
            maxPrimeCountingLiModErrorInterval_nonneg x _
  have hsum_ub := hbound x hx2
  have hcomb : x / (16 * Real.log x) ≤ C * x / (Real.log x) ^ 2 := by
    simpa [Real.rpow_natCast] using hsum_lb.trans hsum_ub
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (div_nonneg (sq_nonneg (Real.log x)) hx_pos.le)
  have hLHS : (x / (16 * Real.log x)) * ((Real.log x) ^ 2 / x) = Real.log x / 16 := by
    field_simp [hx_pos.ne', hlogx_pos.ne']
  have hRHS : (C * x / (Real.log x) ^ 2) * ((Real.log x) ^ 2 / x) = C := by
    field_simp [hx_pos.ne', hlogx_pos.ne']
  rw [hLHS, hRHS] at hmul
  linarith

end Nat
