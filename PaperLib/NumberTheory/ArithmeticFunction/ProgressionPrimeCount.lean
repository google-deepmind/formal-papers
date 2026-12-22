module

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic

import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Bombieri–Vinogradov Transfer for Progression Prime Counts

This module establishes the full-moduli Bombieri–Vinogradov equidistribution theorem for the
progression prime-counting function `Nat.primeCountingMod` relative to
`TauCeti.Real.logIntegral y / q.totient` uniformly over the interval $y \in [2, x]$.

Starting from the interval-supremum Chebyshev progression error `Chebyshev.maxPsiModErrorInterval`
in `PaperLib.NumberTheory.Sieve.FullBombieriVinogradov`, we define the analogous progression
prime-count discrepancy `ArithmeticFunction.maxPiModError`, prove a pointwise Abel-summation
transfer bound, and deduce level-of-distribution $1 / 2$ equidistribution on average over all
moduli $1 \le q \le Q \le \sqrt{x} / (\log x)^B$ under standard Lean axioms.

## Main declarations

- `ArithmeticFunction.maxPiModError`, `ArithmeticFunction.maxPiModError_def`,
  `ArithmeticFunction.maxPiModError_zero_right`, `ArithmeticFunction.maxPiModError_of_lt_two`,
  `ArithmeticFunction.maxPiModError_nonneg`,
  `ArithmeticFunction.bddAbove_abs_primeCountingMod_sub_logIntegral_image_Icc`,
  `ArithmeticFunction.maxPiModError_le_iff`, `ArithmeticFunction.maxPiModError_le`,
  `ArithmeticFunction.abs_primeCountingMod_sub_logIntegral_le_maxPiModError`,
  `ArithmeticFunction.maxPiModError_two_one`.
- `ArithmeticFunction.maxPiModError_le_four_mul_maxPsiModErrorInterval_add`.
- `ArithmeticFunction.exists_bombieri_vinogradov_maxPiModError`,
  `ArithmeticFunction.exists_bombieri_vinogradov_primeCountingMod`.

## References

* Sudhir Pujahari, Punya Plaban Satpathy, *Erdős-Kac type theorem for the number of scattering
  geodesics on modular surface*, arXiv:2506.07474 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory

namespace ArithmeticFunction

private lemma logIntegral_le_two_mul {x : ℝ} (hx : 2 ≤ x) :
    TauCeti.Real.logIntegral x ≤ 2 * x := by
  rw [TauCeti.Real.logIntegral_def]
  refine (by simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hx :
    _ ≤ (x - 2) / Real.log 2).trans ?_
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith [Real.log_two_gt_d9]

private lemma abs_primeCountingMod_sub_logIntegral_le_two_mul {x : ℝ} (hx : 2 ≤ x) {q : ℕ}
    (hq : 1 ≤ q) (a : ℤ) :
    |(Nat.primeCountingMod x q a : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
      2 * x := by
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  have hpi_le : (Nat.primeCountingMod x q a : ℝ) ≤ x := by
    rw [Nat.primeCountingMod_def]
    exact ((Nat.cast_le (α := ℝ)).mpr ((Finset.card_filter_le _ _).trans_eq (by simp))).trans
      (Nat.floor_le (by linarith))
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral x / (q.totient : ℝ) :=
    div_nonneg (TauCeti.Real.logIntegral_nonneg hx) (by positivity)
  have hli_le : TauCeti.Real.logIntegral x / (q.totient : ℝ) ≤ 2 * x :=
    (div_le_self (TauCeti.Real.logIntegral_nonneg hx) htot1).trans (logIntegral_le_two_mul hx)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nat.primeCountingMod x q a)]

private lemma filter_range_coprime_nonempty {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.range q).filter (·.Coprime q)).Nonempty := by
  refine ⟨1 % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 hq), ?_⟩⟩
  rcases eq_or_lt_of_le hq with rfl | hq2
  · decide
  · rw [Nat.mod_eq_of_lt hq2]
    exact Nat.coprime_one_left q

private noncomputable def thetaCoeff (q : ℕ) (a : ℤ) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] then Real.log n else 0

private lemma integrableOn_thetaIntMod_div_id_mul_log_sq (x : ℝ) (q : ℕ) (a : ℤ) :
    IntegrableOn (fun t ↦ Chebyshev.thetaIntMod t q a / (t * Real.log t ^ 2)) (Set.Icc 2 x)
      volume := by
  have hsum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, thetaCoeff q a k = Chebyshev.thetaIntMod t q a :=
    fun t ↦ by
      rw [Chebyshev.thetaIntMod_def, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
      simp [thetaCoeff, Nat.not_prime_zero, Finset.sum_filter]
  have heq : (fun t ↦ Chebyshev.thetaIntMod t q a / (t * Real.log t ^ 2)) =
      fun t ↦ (t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, thetaCoeff q a k := by
    ext t
    rw [hsum, div_eq_mul_inv, mul_comm]
  rw [heq]
  refine integrableOn_mul_sum_Icc (thetaCoeff q a) zero_le_two
    (ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_)
  have ht0 : t ≠ 0 := by linarith [ht.1]
  exact (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
    (mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'))

private lemma primeCountingMod_sub_logIntegral_eq {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ) :
    (Nat.primeCountingMod x q a : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ) =
      (Chebyshev.thetaIntMod x q a - x / (q.totient : ℝ)) / Real.log x +
        (2 / Real.log 2) / (q.totient : ℝ) +
        ∫ t in (2 : ℝ)..x,
          (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2) := by
  have hint1 : IntervalIntegrable
      (fun t ↦ Chebyshev.thetaIntMod t q a / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (integrableOn_thetaIntMod_div_id_mul_log_sq x q a)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / (q.totient : ℝ)) volume 2 x :=
    (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).div_const _
  rw [Nat.primeCountingMod_eq_thetaIntMod_div_log_add_integral hx q a,
    TauCeti.Real.logIntegral_eq_div_log_sub_add hx, ← intervalIntegral.integral_of_le hx]
  have hsub : (∫ t in (2 : ℝ)..x, Chebyshev.thetaIntMod t q a / (t * Real.log t ^ 2)) -
      (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) / (q.totient : ℝ) =
      ∫ t in (2 : ℝ)..x,
        (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hq0 : (q.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)).ne'
    field_simp
  rw [add_div, sub_div, div_right_comm x (Real.log x) (q.totient : ℝ), sub_div]
  linarith

private lemma intervalIntegral_inv_mul_log_sq_le {b : ℝ} (hb : 2 ≤ b) :
    ∫ t in (2 : ℝ)..b, (t * Real.log t ^ 2)⁻¹ ≤ 2 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 b) := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
      (mul_ne_zero ht0
        (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'))).continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) b,
      HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (t * Real.log t ^ 2)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    exact (Real.hasDerivAt_inv_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1])).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (Real.log_pos one_lt_two) two_pos]
    linarith [Real.log_two_gt_d9]
  linarith [inv_nonneg.mpr (Real.log_nonneg (by linarith : (1 : ℝ) ≤ b))]

/-- Maximum coprime progression prime-count discrepancy over the interval $y \in [2, x]$:
$E_\pi^*(x; q) = \max_{0 \le a < q,\, \gcd(a, q) = 1} \sup_{2 \le y \le x}
|\pi(y; q, a) - \mathrm{li}(y) / \varphi(q)|$ when $x \ge 2$ and $q \ge 1$, and $0$ otherwise. -/
noncomputable def maxPiModError (x : ℝ) (q : ℕ) : ℝ :=
  if 2 ≤ x ∧ 1 ≤ q then
    ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
      Real.toNNReal (sSup ((fun y ↦ |(Nat.primeCountingMod y q a : ℝ) -
        TauCeti.Real.logIntegral y / (q.totient : ℝ)|) '' Set.Icc 2 x)) : NNReal) : ℝ)
  else 0

/-- Definitional formula for `ArithmeticFunction.maxPiModError`. -/
theorem maxPiModError_def (x : ℝ) (q : ℕ) :
    maxPiModError x q =
      if 2 ≤ x ∧ 1 ≤ q then
        ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
          Real.toNNReal (sSup ((fun y ↦ |(Nat.primeCountingMod y q a : ℝ) -
            TauCeti.Real.logIntegral y / (q.totient : ℝ)|) '' Set.Icc 2 x)) : NNReal) : ℝ)
      else 0 := by rfl

/-- At modulus $q = 0$, `ArithmeticFunction.maxPiModError` vanishes. -/
@[simp, grind =]
theorem maxPiModError_zero_right (x : ℝ) : maxPiModError x 0 = 0 := by simp [maxPiModError_def]

/-- For $x < 2$, `ArithmeticFunction.maxPiModError` vanishes. -/
@[simp, grind =]
theorem maxPiModError_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) : maxPiModError x q = 0 := by
  simp [maxPiModError_def, not_le.mpr hx]

/-- Nonnegativity of `ArithmeticFunction.maxPiModError`. -/
@[simp]
theorem maxPiModError_nonneg (x : ℝ) (q : ℕ) : 0 ≤ maxPiModError x q := by
  rw [maxPiModError_def]
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- On $y \in [2, x]$, the discrepancy $|\pi(y; q, a) - \mathrm{li}(y) / \varphi(q)|$ is bounded
above. -/
theorem bddAbove_abs_primeCountingMod_sub_logIntegral_image_Icc (x : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y ↦ |(Nat.primeCountingMod y q a : ℝ) -
      TauCeti.Real.logIntegral y / (q.totient : ℝ)|) '' Set.Icc 2 x) := by
  refine ⟨2 * max x 0, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · dsimp only
    rw [Nat.primeCountingMod_def]
    simp only [Nat.totient_zero, Nat.cast_zero, div_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    refine (((Nat.cast_le (α := ℝ)).mpr ((Finset.card_filter_le _ _).trans_eq (by simp))).trans
      (Nat.floor_le (by linarith : 0 ≤ y))).trans ?_
    linarith [le_max_left x 0, le_max_right x 0]
  · exact (abs_primeCountingMod_sub_logIntegral_le_two_mul hy2 hq a).trans
      (by linarith [le_max_left x 0])

/-- Equivalence characterizing `ArithmeticFunction.maxPiModError x q ≤ B` when $x \ge 2$ and
$q \ge 1$. -/
theorem maxPiModError_le_iff {x B : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    maxPiModError x q ≤ B ↔
      ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
        |(Nat.primeCountingMod y q a : ℝ) -
          TauCeti.Real.logIntegral y / (q.totient : ℝ)| ≤ B := by
  rw [maxPiModError_def, ite_eq_left ⟨hx, hq⟩]
  have hne_y : (Set.Icc (2 : ℝ) x).Nonempty := Set.nonempty_Icc.mpr hx
  constructor
  · intro h a ha y hy
    have h1 := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun b : ℕ ↦ Real.toNNReal (sSup ((fun t ↦ |(Nat.primeCountingMod t q b : ℝ) -
        TauCeti.Real.logIntegral t / (q.totient : ℝ)|) '' Set.Icc 2 x))) ha)
    have hnn : 0 ≤ sSup ((fun t ↦ |(Nat.primeCountingMod t q a : ℝ) -
        TauCeti.Real.logIntegral t / (q.totient : ℝ)|) '' Set.Icc 2 x) :=
      (abs_nonneg _).trans (le_csSup
        (bddAbove_abs_primeCountingMod_sub_logIntegral_image_Icc x q a) ⟨2, ⟨le_rfl, hx⟩, rfl⟩)
    rw [Real.coe_toNNReal _ hnn] at h1
    exact (le_csSup (bddAbove_abs_primeCountingMod_sub_logIntegral_image_Icc x q a)
      ⟨y, hy, rfl⟩).trans (h1.trans h)
  · intro h
    obtain ⟨a₀, ha₀⟩ := filter_range_coprime_nonempty hq
    rw [← Real.coe_toNNReal B ((abs_nonneg _).trans (h a₀ ha₀ 2 ⟨le_rfl, hx⟩)), NNReal.coe_le_coe]
    refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (csSup_le (hne_y.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact h a ha y hy

/-- Upper-bound criterion for `ArithmeticFunction.maxPiModError`. -/
theorem maxPiModError_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
      |(Nat.primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / (q.totient : ℝ)| ≤ B) :
    maxPiModError x q ≤ B := by
  by_cases hc : 2 ≤ x ∧ 1 ≤ q
  · exact (maxPiModError_le_iff hc.1 hc.2).mpr h
  · rw [maxPiModError_def, ite_eq_right hc]
    exact hB

/-- Pointwise progression prime-count error bound on $2 \le y \le x$ and coprime classes modulo
$q \ge 1$. -/
theorem abs_primeCountingMod_sub_logIntegral_le_maxPiModError {x y : ℝ} (hy2 : 2 ≤ y)
    (hyx : y ≤ x) {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    |(Nat.primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / (q.totient : ℝ)| ≤
      maxPiModError x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := Chebyshev.exists_mem_range_coprime_modEq hq hc
  rw [← Nat.primeCountingMod_congr y q hr_mod]
  exact (maxPiModError_le_iff (hy2.trans hyx) hq).mp le_rfl r hr_mem y ⟨hy2, hyx⟩

/-- Concrete evaluation witness: at $x = 2$ and $q = 1$, `maxPiModError 2 1 = 1`. -/
theorem maxPiModError_two_one : maxPiModError 2 1 = 1 := by
  refine le_antisymm (maxPiModError_le zero_le_one fun a _ y hy ↦ ?_) ?_
  · obtain rfl : y = 2 := le_antisymm hy.2 hy.1
    have hpi : Nat.primeCountingMod 2 1 a = 1 := by
      rw [Nat.primeCountingMod_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, Nat.cast_one]
      have hset : (Finset.Icc 1 2).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD 1]) = {2} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Int.modEq_one,
          and_true]
        refine ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ by have := hp.two_le; omega, ?_⟩
        rintro rfl
        exact ⟨⟨by norm_num, le_rfl⟩, Nat.prime_two⟩
      rw [hset, Finset.card_singleton]
    rw [hpi, TauCeti.Real.logIntegral_two]
    norm_num
  · have h1 := abs_primeCountingMod_sub_logIntegral_le_maxPiModError (x := 2) (y := 2)
      le_rfl le_rfl le_rfl (a := 1) isCoprime_one_left
    have hpi : Nat.primeCountingMod 2 1 1 = 1 := by
      rw [Nat.primeCountingMod_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      decide
    rw [hpi, TauCeti.Real.logIntegral_two] at h1
    norm_num at h1
    exact h1

/-- Pointwise Abel-summation transfer from `Chebyshev.maxPsiModErrorInterval` to
`ArithmeticFunction.maxPiModError` for all $x \ge 2$ and $q \ge 1$. -/
theorem maxPiModError_le_four_mul_maxPsiModErrorInterval_add {x : ℝ} (hx : 2 ≤ x) {q : ℕ}
    (hq : 1 ≤ q) :
    maxPiModError x q ≤
      4 * Chebyshev.maxPsiModErrorInterval x q + 8 * Real.sqrt x * Real.log x +
        4 / (q.totient : ℝ) := by
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let Eθ : ℝ := Chebyshev.maxPsiModErrorInterval x q + 2 * Real.sqrt x * Real.log x
  have hEθ_nn : 0 ≤ Eθ := add_nonneg (Chebyshev.maxPsiModErrorInterval_nonneg x q) (by positivity)
  have hB_nn : 0 ≤ 4 * Chebyshev.maxPsiModErrorInterval x q + 8 * Real.sqrt x * Real.log x +
      4 / (q.totient : ℝ) := by
    have : 0 ≤ 8 * Real.sqrt x * Real.log x + 4 / (q.totient : ℝ) := by positivity
    linarith [Chebyshev.maxPsiModErrorInterval_nonneg x q]
  refine maxPiModError_le hB_nn fun a ha y ⟨hy2, hyx⟩ ↦ ?_
  have hcop : IsCoprime (a : ℤ) (q : ℤ) := (Finset.mem_filter.mp ha).2.isCoprime
  have hθ_bd :
      ∀ t ∈ Set.Icc (2 : ℝ) x, |Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)| ≤ Eθ :=
    fun t ⟨ht2, htx⟩ ↦ by
      have hψ := Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval ht2 htx hq hcop
      have hdiff_nn : 0 ≤ Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a :=
        sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod t q a)
      have hdiff_le : Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a ≤
          2 * Real.sqrt x * Real.log x :=
        ((Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta t q a).trans
          (Chebyshev.psi_sub_theta_le (by linarith))).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htx) zero_le_two)
            (Real.log_le_log (by linarith) htx) (Real.log_nonneg (by linarith)) (by positivity))
      have htri := abs_sub (Chebyshev.psiIntMod t q a - t / (q.totient : ℝ))
        (Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a)
      rw [sub_sub_sub_cancel_left, abs_of_nonneg hdiff_nn] at htri
      dsimp only [Eθ]
      linarith
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht1 : |(Chebyshev.thetaIntMod y q a - y / (q.totient : ℝ)) / Real.log y| ≤ 2 * Eθ := by
    have hlogy : (1 / 2 : ℝ) ≤ Real.log y := hlog2_half.trans (Real.log_le_log zero_lt_two hy2)
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.log y), div_le_iff₀ (by linarith)]
    exact (hθ_bd y ⟨hy2, hyx⟩).trans (by nlinarith)
  have ht2 : |(2 / Real.log 2) / (q.totient : ℝ)| ≤ 4 / (q.totient : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith))
      htot_pos.le
  have hint_diff : IntervalIntegrable
      (fun t ↦ (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
      volume 2 y := by
    have h1 : IntervalIntegrable
        (fun t ↦ Chebyshev.thetaIntMod t q a / (t * Real.log t ^ 2)) volume 2 y :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hy2).mpr
        (integrableOn_thetaIntMod_div_id_mul_log_sq y q a)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / (q.totient : ℝ)) volume 2 y :=
      (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).div_const _
    refine (h1.sub h2).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hy2] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hq0 : (q.totient : ℝ) ≠ 0 := htot_pos.ne'
    field_simp
  have hcont : ContinuousOn (fun t : ℝ ↦ Eθ * (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 y) := by
    intro t ht
    rw [Set.uIcc_of_le hy2] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_const.mul ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
      (mul_ne_zero ht0
        (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')))).continuousWithinAt
  have ht3 : |∫ t in (2 : ℝ)..y,
      (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤ 2 * Eθ := by
    refine (intervalIntegral.abs_integral_le_integral_abs hy2).trans ?_
    calc ∫ t in (2 : ℝ)..y,
            |(Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)|
        ≤ ∫ t in (2 : ℝ)..y, Eθ * (t * Real.log t ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hy2 hint_diff.abs hcont.intervalIntegrable
            fun t ht ↦ by
              have hden : 0 < t * Real.log t ^ 2 :=
                mul_pos (by linarith [ht.1]) (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
              rw [abs_div, abs_of_pos hden, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (hθ_bd t ⟨ht.1, ht.2.trans hyx⟩) (by positivity)
      _ = Eθ * ∫ t in (2 : ℝ)..y, (t * Real.log t ^ 2)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Eθ * 2 := mul_le_mul_of_nonneg_left (intervalIntegral_inv_mul_log_sq_le hy2) hEθ_nn
      _ = 2 * Eθ := mul_comm _ _
  rw [primeCountingMod_sub_logIntegral_eq hy2 hq a]
  have h1 := abs_add_le
    ((Chebyshev.thetaIntMod y q a - y / (q.totient : ℝ)) / Real.log y +
      (2 / Real.log 2) / (q.totient : ℝ))
    (∫ t in (2 : ℝ)..y,
      (Chebyshev.thetaIntMod t q a - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
  have h2 := abs_add_le
    ((Chebyshev.thetaIntMod y q a - y / (q.totient : ℝ)) / Real.log y)
    ((2 / Real.log 2) / (q.totient : ℝ))
  dsimp only [Eθ] at ht1 ht3
  linarith

/-- **Full-moduli Bombieri–Vinogradov theorem for `ArithmeticFunction.maxPiModError`**: for every
$A > 0$, there exist $B > 0$ and $C > 0$ such that for all $x \ge 2$ and
$Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q = 1}^{\lfloor Q \rfloor_+} E_\pi^*(x; q) \le C x / (\log x)^A$. -/
theorem exists_bombieri_vinogradov_maxPiModError (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPiModError x q) ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨B₀, hB₀, C₀, hC₀, hBV⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod A hA
  obtain ⟨X₀, hX₀, hlog_le⟩ := Real.exists_threshold_rpow_log_le (A + 1) 1 zero_lt_one
  let B : ℝ := max B₀ (A + 1)
  have hB : 0 < B := lt_max_of_lt_left hB₀
  have hX₀2 : 2 ≤ X₀ :=
    (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num))).trans hX₀
  let C_big : ℝ := 4 * C₀ + 104
  let C_sm : ℝ := ((Real.log X₀) ^ A / 2) * (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  refine ⟨B, hB, max C_big C_sm, by positivity, fun x hx Q hQ ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : X₀ ≤ x
  · have hlog20 : 20 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) (hX₀.trans hbig)
    have hlog1 : 1 ≤ Real.log x := by linarith
    have hQ_B₀ : Q ≤ Real.sqrt x / (Real.log x) ^ B₀ :=
      hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
        (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)))
    have hQ_A1 : Q ≤ Real.sqrt x / (Real.log x) ^ (A + 1) :=
      hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
        (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)))
    have hflQ : (⌊Q⌋₊ : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (A + 1) := by
      rcases le_or_gt Q 0 with hQ0 | hQpos
      · rw [Nat.floor_of_nonpos hQ0, Nat.cast_zero]
        positivity
      · exact (Nat.floor_le hQpos.le).trans hQ_A1
    have hpt : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPiModError x q) ≤
        4 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModErrorInterval x q) +
        (⌊Q⌋₊ : ℝ) * (8 * Real.sqrt x * Real.log x) +
        4 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) := by
      have hcard : (⌊Q⌋₊ : ℝ) * (8 * Real.sqrt x * Real.log x) =
          ∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, 8 * Real.sqrt x * Real.log x := by simp
      rw [hcard, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact Finset.sum_le_sum fun q hq ↦ by
        simpa [div_eq_mul_inv] using
          maxPiModError_le_four_mul_maxPsiModErrorInterval_add hx (Finset.mem_Icc.mp hq).1
    have ht1 : 4 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModErrorInterval x q) ≤
        4 * C₀ * x / (Real.log x) ^ A :=
      (mul_le_mul_of_nonneg_left (hBV x hx Q hQ_B₀) (by norm_num)).trans_eq (by ring)
    have ht2 : (⌊Q⌋₊ : ℝ) * (8 * Real.sqrt x * Real.log x) ≤ 8 * x / (Real.log x) ^ A := calc
      (⌊Q⌋₊ : ℝ) * (8 * Real.sqrt x * Real.log x)
          ≤ (Real.sqrt x / (Real.log x) ^ (A + 1)) * (8 * Real.sqrt x * Real.log x) :=
            mul_le_mul_of_nonneg_right hflQ (by positivity)
      _ = 8 * (Real.sqrt x * Real.sqrt x) * Real.log x / ((Real.log x) ^ A * Real.log x) := by
            rw [Real.rpow_add hlogx_pos, Real.rpow_one]
            ring
      _ = 8 * x / (Real.log x) ^ A := by
            rw [Real.mul_self_sqrt (by linarith), mul_div_mul_right _ _ hlogx_pos.ne']
    have ht3 : 4 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ≤ 96 * x / (Real.log x) ^ A := by
      have hlogQ : Real.log (⌊Q⌋₊ : ℝ) ≤ Real.log x := by
        rcases Nat.eq_zero_or_pos ⌊Q⌋₊ with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]
          linarith
        · refine Real.log_le_log (Nat.cast_pos.mpr hpos) (hflQ.trans ?_)
          exact (div_le_self (Real.sqrt_nonneg x) (Real.one_le_rpow hlog1 (by positivity))).trans
            (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
      have hlogx_div : Real.log x ≤ x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _), mul_comm,
          ← Real.rpow_add_one hlogx_pos.ne']
        simpa [Real.rpow_one] using hlog_le x hbig
      have h96 : 4 * (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ≤ 96 * Real.log x := by
        linarith [Nat.sum_Icc_inv_totient_le ⌊Q⌋₊]
      exact h96.trans ((mul_le_mul_of_nonneg_left hlogx_div (by norm_num)).trans_eq
        (mul_div_assoc _ _ _).symm)
    have hcomb : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPiModError x q) ≤ C_big * x / (Real.log x) ^ A := by
      have : 4 * C₀ * x / (Real.log x) ^ A + 8 * x / (Real.log x) ^ A +
          96 * x / (Real.log x) ^ A = C_big * x / (Real.log x) ^ A := by
        dsimp only [C_big]
        ring
      linarith
    exact hcomb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))
  · have hx_lt : x < X₀ := not_le.mp hbig
    have hQ_ub : (⌊Q⌋₊ : ℝ) ≤ Real.sqrt X₀ / (Real.log 2) ^ B := by
      rcases le_or_gt Q 0 with hQ0 | hQpos
      · rw [Nat.floor_of_nonpos hQ0, Nat.cast_zero]
        positivity
      · exact (Nat.floor_le hQpos.le).trans (hQ.trans (div_le_div₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt hx_lt.le) (Real.rpow_pos_of_pos hlog2_pos _)
          (Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hx) hB.le)))
    have hsum_le : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPiModError x q) ≤
        (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀) := by
      have hterm : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPiModError x q ≤ 2 * X₀ := fun q hq ↦
        maxPiModError_le (by positivity) fun a _ y hy ↦
          (abs_primeCountingMod_sub_logIntegral_le_two_mul hy.1 (Finset.mem_Icc.mp hq).1 a).trans
            (by linarith [hy.2])
      calc (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPiModError x q)
          ≤ ∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, 2 * X₀ := Finset.sum_le_sum hterm
        _ = (⌊Q⌋₊ : ℝ) * (2 * X₀) := by simp
        _ ≤ (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀) :=
            mul_le_mul_of_nonneg_right hQ_ub (by positivity)
    have hrhs_lb : C_sm * (2 / (Real.log X₀) ^ A) ≤ max C_big C_sm * x / (Real.log x) ^ A := by
      have hx_div : 2 / (Real.log X₀) ^ A ≤ x / (Real.log x) ^ A :=
        div_le_div₀ (by positivity) hx (Real.rpow_pos_of_pos hlogx_pos _)
          (Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hx_lt.le) hA.le)
      exact (mul_le_mul (le_max_right C_big C_sm) hx_div (by positivity) (by positivity)).trans_eq
        (mul_div_assoc' _ _ _)
    refine hsum_le.trans ((?_ : _ ≤ C_sm * (2 / (Real.log X₀) ^ A)).trans hrhs_lb)
    dsimp only [C_sm]
    have heq : (((Real.log X₀) ^ A / 2) * (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀)) *
        (2 / (Real.log X₀) ^ A) = (Real.sqrt X₀ / (Real.log 2) ^ B) * (2 * X₀) := by
      field_simp [(Real.rpow_pos_of_pos hlogX_pos A).ne']
    linarith [show (0 : ℝ) ≤ 2 / (Real.log X₀) ^ A by positivity]

/-- **Bombieri–Vinogradov theorem for `Nat.primeCountingMod y q 1`**: for every $A > 0$, there
exist $B > 0$ and $C > 0$ such that for all $x \ge 2$ and $Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^{\lfloor Q \rfloor_+} \sup_{2 \le y \le x} |\pi(y; q, 1) - \mathrm{li}(y)/\varphi(q)|
\le C x / (\log x)^A$. -/
theorem exists_bombieri_vinogradov_primeCountingMod (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        sSup ((fun y ↦ |(Nat.primeCountingMod y q 1 : ℝ) -
          TauCeti.Real.logIntegral y / (q.totient : ℝ)|) '' Set.Icc 2 x)) ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨B, hB, C, hC, hBV⟩ := exists_bombieri_vinogradov_maxPiModError A hA
  refine ⟨B, hB, C, hC, fun x hx Q hQ ↦ (Finset.sum_le_sum fun q hq ↦ ?_).trans (hBV x hx Q hQ)⟩
  refine csSup_le ((Set.nonempty_Icc.mpr hx).image _) ?_
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  exact abs_primeCountingMod_sub_logIntegral_le_maxPiModError hy2 hyx (Finset.mem_Icc.mp hq).1
    isCoprime_one_left

end ArithmeticFunction
