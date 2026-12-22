/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.HilbertInequality
public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Discrete Zeta Derivative Moments and Kirila Dirichlet Polynomial Definitions

This module defines the discrete moments of the derivative of the Riemann zeta function at
nontrivial zeros, the asymmetric functional equation factor $\chi(s)$, the second von Mangoldt
function $\Lambda_2(n)$, real truncated exponential polynomials, and the dyadic block parameters,
weights, and Dirichlet polynomials used in Kirila's upper bounds for discrete moments of
$\zeta'(\rho)$, under standard Lean axioms.

## Main declarations

* `RiemannZeta.DerivativeMoments.zetaDerivMomentSum`,
  `RiemannZeta.DerivativeMoments.zetaDerivMoment`: multiplicity-weighted $2k$-th moment sum and
  normalized moment of $\zeta'(\rho)$ over zeros `0 < Im ρ ≤ T`.
* `RiemannZeta.DerivativeMoments.zetaChi`: asymmetric functional equation factor
  $\chi(s) = 2^s \pi^{s-1} \Gamma(1 - s) \sin(\pi s / 2)$ with reflection and functional equation
  identities.
* `RiemannZeta.DerivativeMoments.vonMangoldtTwo`,
  `RiemannZeta.DerivativeMoments.vonMangoldtReal`: second von Mangoldt function
  $\Lambda_2(n) = \sum_{d \mid n} \mu(d) (\log(n / d))^2$ and real-argument extension of
  $\Lambda$, with convolution identity, prime-power evaluations, and global upper bounds.
* `RiemannZeta.DerivativeMoments.truncExpReal`: real truncated exponential polynomials
  $E_r(x) = \sum_{k=0}^r x^k / k!$.
* `RiemannZeta.DerivativeMoments.kirilaAlpha`, `RiemannZeta.DerivativeMoments.kirilaJ`,
  `RiemannZeta.DerivativeMoments.kirilaLambda`, `RiemannZeta.DerivativeMoments.kirilaWeight`,
  `RiemannZeta.DerivativeMoments.kirilaDirichletSum`: dyadic block scales, cutoff index,
  prime/prime-square weights, and real Dirichlet polynomials with cosine and prime-power pair
  decompositions.

## Source correspondence

* S. M. Gonek (1984), *Invent. Math.* **75**, 123–141; K. Soundararajan (2009),
  *Ann. of Math.* (2) **170**, 981–993; S. Kirila (2020), *Mathematika* **66**, 475–497.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Discrete Moments of `deriv riemannZeta` -/

/-- Multiplicity-weighted `2k`-th moment sum of `‖deriv riemannZeta ρ‖` over critical-strip zeros
`0 < Im ρ ≤ T`. -/
noncomputable def zetaDerivMomentSum (k T : ℝ) : ℝ :=
  ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
    (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k)

/-- Definitional unfolding of `zetaDerivMomentSum`. -/
theorem zetaDerivMomentSum_def (k T : ℝ) :
    zetaDerivMomentSum k T =
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k) :=
  rfl

/-- At `k = 0`, `zetaDerivMomentSum 0 T` reduces to `zeroCount T`. -/
@[simp, grind =]
theorem zetaDerivMomentSum_zero_left (T : ℝ) :
    zetaDerivMomentSum 0 T = RiemannZeta.PairCorrelation.zeroCount T := by
  simp [zetaDerivMomentSum_def, RiemannZeta.PairCorrelation.zeroCount_def]

/-- For `T ≤ 0`, `zetaDerivMomentSum k T` vanishes. -/
theorem zetaDerivMomentSum_eq_zero_of_nonpos (k : ℝ) {T : ℝ} (hT : T ≤ 0) :
    zetaDerivMomentSum k T = 0 := by
  simp [zetaDerivMomentSum_def, RiemannZeta.PairCorrelation.zetaZerosIoc_eq_empty_of_nonpos hT]

/-- At `T = 0`, `zetaDerivMomentSum k 0 = 0`. -/
@[simp, grind =]
theorem zetaDerivMomentSum_zero_right (k : ℝ) : zetaDerivMomentSum k 0 = 0 :=
  zetaDerivMomentSum_eq_zero_of_nonpos k le_rfl

/-- `zetaDerivMomentSum k T` is nonnegative for all `k` and `T`. -/
theorem zetaDerivMomentSum_nonneg (k T : ℝ) : 0 ≤ zetaDerivMomentSum k T :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)

/-- Normalized discrete `2k`-th moment of `deriv riemannZeta` over zeros `0 < Im ρ ≤ T`. -/
noncomputable def zetaDerivMoment (k T : ℝ) : ℝ :=
  zetaDerivMomentSum k T / RiemannZeta.PairCorrelation.zeroCount T

/-- Definitional unfolding of `zetaDerivMoment`. -/
theorem zetaDerivMoment_def (k T : ℝ) :
    zetaDerivMoment k T = zetaDerivMomentSum k T / RiemannZeta.PairCorrelation.zeroCount T :=
  rfl

/-- For `T ≤ 0`, `zetaDerivMoment k T = 0`. -/
theorem zetaDerivMoment_eq_zero_of_nonpos (k : ℝ) {T : ℝ} (hT : T ≤ 0) :
    zetaDerivMoment k T = 0 := by
  simp [zetaDerivMoment_def, zetaDerivMomentSum_eq_zero_of_nonpos k hT,
    RiemannZeta.PairCorrelation.zeroCount_eq_zero_of_nonpos hT]

/-- At `T = 0`, `zetaDerivMoment k 0 = 0`. -/
@[simp, grind =]
theorem zetaDerivMoment_zero_right (k : ℝ) : zetaDerivMoment k 0 = 0 :=
  zetaDerivMoment_eq_zero_of_nonpos k le_rfl

/-- `zetaDerivMoment k T` is nonnegative for all `k` and `T`. -/
theorem zetaDerivMoment_nonneg (k T : ℝ) : 0 ≤ zetaDerivMoment k T :=
  div_nonneg (zetaDerivMomentSum_nonneg k T) (RiemannZeta.PairCorrelation.zeroCount_nonneg T)

/-- Whenever `0 < zeroCount T`, the `0`-th discrete moment `zetaDerivMoment 0 T` equals `1`. -/
theorem zetaDerivMoment_zero_left {T : ℝ} (hT : 0 < RiemannZeta.PairCorrelation.zeroCount T) :
    zetaDerivMoment 0 T = 1 := by
  rw [zetaDerivMoment_def, zetaDerivMomentSum_zero_left, div_self hT.ne']

/-- Eventually as `T → +∞`, `zetaDerivMoment 0 T = 1`. -/
theorem eventually_zetaDerivMoment_zero_left :
    ∀ᶠ T in Filter.atTop, zetaDerivMoment 0 T = 1 :=
  RiemannZeta.PairCorrelation.eventually_zeroCount_pos.mono fun _ hT ↦
    zetaDerivMoment_zero_left hT

/-! ## Section 2: Functional Equation Factor `zetaChi` -/

/-- Asymmetric functional equation factor `χ(s) = 2^s π^{s - 1} Γ(1 - s) sin(π s / 2)` for
`riemannZeta`. -/
noncomputable def zetaChi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
    Complex.sin ((Real.pi : ℂ) * s / 2)

/-- Definitional unfolding of `zetaChi`. -/
theorem zetaChi_def (s : ℂ) :
    zetaChi s =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
        Complex.sin ((Real.pi : ℂ) * s / 2) :=
  rfl

/-- At `s = 0`, `zetaChi 0 = 0`. -/
@[simp, grind =]
theorem zetaChi_zero : zetaChi 0 = 0 := by simp [zetaChi_def]

/-- Reflection formula for `zetaChi (1 - s)`:
`χ(1 - s) = 2 * (2 * π) ^ (-s) * Γ(s) * cos(π * s / 2)`. -/
theorem zetaChi_one_sub (s : ℂ) :
    zetaChi (1 - s) =
      (2 : ℂ) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) := by
  rw [zetaChi_def]
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hpi : (Real.pi : ℂ) ^ (1 - s - 1) = (Real.pi : ℂ) ^ (-s) := by congr 1; ring
  have hgam : Complex.Gamma (1 - (1 - s)) = Complex.Gamma s := by congr 1; ring
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 - s) / 2) =
      Complex.cos ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
      Complex.sin_pi_div_two_sub]
  have hmul : (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) = (2 * Real.pi : ℂ) ^ (-s) := by
    simpa only [Complex.ofReal_ofNat] using
      (Complex.ofReal_mul_cpow two_pos.le (Real.pi : ℂ) (-s)).symm
  rw [h2, hpi, hgam, hsin, mul_assoc (2 : ℂ) ((2 : ℂ) ^ (-s)) ((Real.pi : ℂ) ^ (-s)), hmul]

/-- Product identity `χ(s) * χ(1 - s) = 1` away from integers. -/
theorem zetaChi_mul_zetaChi_one_sub {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    zetaChi s * zetaChi (1 - s) = 1 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := fun hsin0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin0
    exact hs k (mul_left_cancel₀ hpi_ne (by rw [hk, mul_comm]))
  rw [zetaChi_def, zetaChi_one_sub]
  have h2pow : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
  have h2pipow : (Real.pi : ℂ) ^ (s - 1) * (2 * Real.pi : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * (Real.pi : ℂ)⁻¹ := by
    have hmul : (2 * Real.pi : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      simpa only [Complex.ofReal_ofNat] using
        Complex.ofReal_mul_cpow two_pos.le (Real.pi : ℂ) (-s)
    rw [hmul, mul_left_comm, ← Complex.cpow_add _ _ hpi_ne,
      show s - 1 + -s = (-1 : ℂ) by ring, Complex.cpow_neg_one]
  have htrig : Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.sin ((Real.pi : ℂ) * s) / 2 := by
    have h2sin := Complex.sin_two_mul ((Real.pi : ℂ) * s / 2)
    rw [show 2 * ((Real.pi : ℂ) * s / 2) = (Real.pi : ℂ) * s by ring] at h2sin; rw [h2sin]; ring
  have hgam : Complex.Gamma (1 - s) * Complex.Gamma s =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    rw [mul_comm, Complex.Gamma_mul_Gamma_one_sub]
  calc
    (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
        Complex.sin ((Real.pi : ℂ) * s / 2) *
      (2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2))
      = 2 * ((Real.pi : ℂ) ^ (s - 1) * (2 * Real.pi : ℂ) ^ (-s)) * (2 : ℂ) ^ s *
          (Complex.Gamma (1 - s) * Complex.Gamma s) *
          (Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2)) := by ring
    _ = 2 * ((2 : ℂ) ^ s * (2 : ℂ) ^ (-s)) * ((Real.pi : ℂ)⁻¹ * (Real.pi : ℂ)) *
          (Complex.sin ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)) / 2 := by
        rw [h2pipow, hgam, htrig]; ring
    _ = 1 := by rw [h2pow, inv_mul_cancel₀ hpi_ne, div_self hsin_ne]; norm_num

/-- Functional equation `ζ(1 - s) = χ(1 - s) * ζ(s)` for `s ∉ -ℕ` and `s ≠ 1`. -/
theorem riemannZeta_one_sub_eq_zetaChi {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) :
    riemannZeta (1 - s) = zetaChi (1 - s) * riemannZeta s := by
  rw [riemannZeta_one_sub hs hs', zetaChi_one_sub]

/-- Functional equation `ζ(s) = χ(s) * ζ(1 - s)` for `s ≠ 0` and `1 - s ∉ -ℕ`
(which in particular implies `s ≠ 1` at `n = 0`). -/
theorem riemannZeta_eq_zetaChi_mul {s : ℂ} (hs₀ : s ≠ 0) (hs : ∀ n : ℕ, 1 - s ≠ -n) :
    riemannZeta s = zetaChi s * riemannZeta (1 - s) := by
  have hs' : 1 - s ≠ 1 := fun h ↦ hs₀ (by linear_combination -h)
  simpa only [sub_sub_cancel] using riemannZeta_one_sub_eq_zetaChi hs hs'

/-! ## Section 3: Second von Mangoldt Function `vonMangoldtTwo` and `vonMangoldtReal` -/

/-- The second von Mangoldt function `Λ₂(n) = ∑_{d ∣ n} μ(d) (log(n / d))^2`. -/
noncomputable def vonMangoldtTwo (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2

/-- Definitional unfolding of `vonMangoldtTwo`. -/
theorem vonMangoldtTwo_def (n : ℕ) :
    vonMangoldtTwo n =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2 :=
  rfl

/-- At `n = 0`, `vonMangoldtTwo 0 = 0`. -/
@[simp, grind =]
theorem vonMangoldtTwo_zero : vonMangoldtTwo 0 = 0 := by simp [vonMangoldtTwo_def]

/-- At `n = 1`, `vonMangoldtTwo 1 = 0`. -/
@[simp, grind =]
theorem vonMangoldtTwo_one : vonMangoldtTwo 1 = 0 := by simp [vonMangoldtTwo_def]

private noncomputable def arithLogSq : ArithmeticFunction ℝ := ⟨fun n ↦ (Real.log n) ^ 2, by simp⟩

private noncomputable def arithVonMangoldtMulLog : ArithmeticFunction ℝ :=
  ⟨fun n ↦ Λ n * Real.log n, by simp⟩

private lemma vonMangoldt_mul_log_eq :
    (Λ : ArithmeticFunction ℝ) * ArithmeticFunction.log =
      arithLogSq - arithVonMangoldtMulLog * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  change (Λ * ArithmeticFunction.log) n =
    arithLogSq n - (arithVonMangoldtMulLog * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.coe_mul_zeta_apply]
  change (∑ x ∈ Nat.divisorsAntidiagonal n, Λ x.fst * Real.log x.snd) =
    (Real.log n) ^ 2 - ∑ d ∈ n.divisors, Λ d * Real.log d
  have hsum : (∑ x ∈ Nat.divisorsAntidiagonal n, Λ x.fst * Real.log x.snd) =
      ∑ x ∈ Nat.divisorsAntidiagonal n, (Λ x.fst * Real.log n - Λ x.fst * Real.log x.fst) :=
    Finset.sum_congr rfl fun x hx ↦ by
      obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have ha0 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (hmul.symm ▸ hn0))
      have hb0 : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hmul.symm ▸ hn0))
      have hlog : Real.log n = Real.log x.1 + Real.log x.2 := by
        rw [← hmul, Nat.cast_mul, Real.log_mul ha0 hb0]
      rw [show Real.log x.2 = Real.log n - Real.log x.1 by linarith]; ring
  rw [hsum, Finset.sum_sub_distrib, Nat.sum_divisorsAntidiagonal (fun a _ ↦ Λ a * Real.log n),
    Nat.sum_divisorsAntidiagonal (fun a _ ↦ Λ a * Real.log a), ← Finset.sum_mul,
    ArithmeticFunction.vonMangoldt_sum, sq]

/-- Exact convolution identity:
`Λ₂(n) = ∑_{d ∣ n} Λ(d) Λ(n / d) + Λ(n) log n`. -/
theorem vonMangoldtTwo_eq_add (n : ℕ) :
    vonMangoldtTwo n = ∑ d ∈ n.divisors, Λ d * Λ (n / d) + Λ n * Real.log n := by
  let mu : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have hconv : mu * ((Λ : ArithmeticFunction ℝ) * ArithmeticFunction.log) =
      mu * (arithLogSq - arithVonMangoldtMulLog *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by rw [vonMangoldt_mul_log_eq]
  have hlhs : mu * ((Λ : ArithmeticFunction ℝ) * ArithmeticFunction.log) =
      (Λ : ArithmeticFunction ℝ) * Λ := by
    rw [← mul_assoc, mul_comm mu Λ, mul_assoc, ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  have hrhs : mu * (arithLogSq - arithVonMangoldtMulLog *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) =
      mu * arithLogSq - arithVonMangoldtMulLog := by
    rw [mul_sub, mul_comm mu (arithVonMangoldtMulLog * _), mul_assoc,
      ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
  have heq : mu * arithLogSq = (Λ : ArithmeticFunction ℝ) * Λ + arithVonMangoldtMulLog := by
    linear_combination -hconv + hlhs - hrhs
  have heval := ArithmeticFunction.ext_iff.mp heq n
  change (mu * arithLogSq) n =
    ((Λ : ArithmeticFunction ℝ) * Λ) n + arithVonMangoldtMulLog n at heval
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply] at heval
  change (∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℝ) * (Real.log x.2) ^ 2) =
    (∑ x ∈ n.divisorsAntidiagonal, Λ x.1 * Λ x.2) + Λ n * Real.log n at heval
  rwa [Nat.sum_divisorsAntidiagonal
      (fun d q ↦ (ArithmeticFunction.moebius d : ℝ) * (Real.log q) ^ 2),
    Nat.sum_divisorsAntidiagonal (fun d q ↦ Λ d * Λ q)] at heval

/-- `vonMangoldtTwo n` is nonnegative for every `n : ℕ`. -/
theorem vonMangoldtTwo_nonneg (n : ℕ) : 0 ≤ vonMangoldtTwo n := by
  rw [vonMangoldtTwo_eq_add]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)

/-- Exact evaluation of `vonMangoldtTwo` on a prime power `p ^ k` (`k ≥ 1`):
`Λ₂(p ^ k) = (2 * k - 1) * (log p) ^ 2`. -/
theorem vonMangoldtTwo_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    vonMangoldtTwo (p ^ k) = (2 * (k : ℝ) - 1) * (Real.log p) ^ 2 := by
  rw [vonMangoldtTwo_eq_add, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Nat.pow_zero,
    ArithmeticFunction.vonMangoldt_apply_one, zero_mul, add_zero,
    ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ, Nat.pow_div le_rfl hp.pos, Nat.sub_self, Nat.pow_zero,
    ArithmeticFunction.vonMangoldt_apply_one, mul_zero, add_zero]
  have hcongr : (∑ x ∈ Finset.range m, Λ (p ^ (x + 1)) * Λ (p ^ (m + 1) / p ^ (x + 1))) =
      ∑ _ ∈ Finset.range m, (Real.log p) ^ 2 := Finset.sum_congr rfl fun x hx ↦ by
    have hxlt : x < m := Finset.mem_range.mp hx
    rw [Nat.pow_div (by omega) hp.pos, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp, sq]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- At a prime `p`, `vonMangoldtTwo p = (Real.log p) ^ 2`. -/
@[simp, grind =]
theorem vonMangoldtTwo_prime {p : ℕ} (hp : p.Prime) :
    vonMangoldtTwo p = (Real.log p) ^ 2 := by
  rw [← pow_one p, vonMangoldtTwo_prime_pow hp le_rfl]; norm_num

private lemma prime_eq_of_dvd_pow {r p k : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r ∣ p ^ k) :
    r = p :=
  ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one

private lemma prime_pow_eq_of_dvd_mul {r p q k a b : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hb : 1 ≤ b) (hd : r ^ k ∣ p ^ a * q ^ b)
    (hd2 : IsPrimePow (p ^ a * q ^ b / r ^ k)) (hrp : r = p) : r ^ k = p ^ a := by
  subst hrp
  have hcop : Nat.Coprime (r ^ k) (q ^ b) :=
    (hr.coprime_iff_not_dvd.mpr fun h ↦ hpq (((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one)).pow
      k b
  have hka : k ≤ a := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp (hcop.dvd_of_dvd_mul_right hd)
  rcases eq_or_lt_of_le hka with rfl | hlt
  · rfl
  · obtain ⟨s, _, hs, _, heq⟩ := (isPrimePow_nat_iff _).1 hd2
    have hdiv : r ^ a * q ^ b / r ^ k = r ^ (a - k) * q ^ b := by
      rw [Nat.mul_div_right_comm (Nat.pow_dvd_pow r hlt.le), Nat.pow_div hlt.le hr.pos]
    exact False.elim (hpq ((prime_eq_of_dvd_pow hr hs
      (heq ▸ hdiv ▸ dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) _)).trans
      (prime_eq_of_dvd_pow hq hs
        (heq ▸ hdiv ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)).symm))

/-- Exact evaluation of `vonMangoldtTwo` on a product of two distinct prime powers `p ^ a * q ^ b`
(`a ≥ 1`, `b ≥ 1`): `Λ₂(p ^ a * q ^ b) = 2 * log p * log q`. -/
theorem vonMangoldtTwo_prime_pow_mul_prime_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vonMangoldtTwo (p ^ a * q ^ b) = 2 * Real.log p * Real.log q := by
  have hnpp : ¬ IsPrimePow (p ^ a * q ^ b) := fun hpp ↦ by
    obtain ⟨r, _, hr, _, heq⟩ := (isPrimePow_nat_iff _).1 hpp
    exact hpq ((prime_eq_of_dvd_pow hp hr
      (heq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)).trans
      (prime_eq_of_dvd_pow hq hr
        (heq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)).symm)
  rw [vonMangoldtTwo_eq_add, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp,
    zero_mul, add_zero]
  set N := p ^ a * q ^ b
  have hN_pos : 0 < N := mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have hsub : ({p ^ a, q ^ b} : Finset ℕ) ⊆ N.divisors := fun d hd ↦ by
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hN_pos.ne'⟩
    · rw [Finset.mem_singleton.mp hd]; exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hN_pos.ne'⟩
  have hsum_eq : (∑ d ∈ N.divisors, Λ d * Λ (N / d)) =
      ∑ d ∈ ({p ^ a, q ^ b} : Finset ℕ), Λ d * Λ (N / d) := by
    refine (Finset.sum_subset hsub fun d hd hnot ↦ ?_).symm
    by_contra hne0
    have hmul_ne := mul_ne_zero_iff.mp hne0
    obtain ⟨r, k, hr, hk, rfl⟩ :=
      (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hmul_ne.1)
    have hd2 : IsPrimePow (p ^ a * q ^ b / r ^ k) :=
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hmul_ne.2
    have hdvd : r ^ k ∣ p ^ a * q ^ b := Nat.dvd_of_mem_divisors hd
    rcases hr.dvd_mul.mp ((dvd_pow_self r hk.ne').trans hdvd) with hrp | hrq
    · simp [prime_pow_eq_of_dvd_mul hr hp hq hpq hb hdvd hd2 (prime_eq_of_dvd_pow hr hp hrp)]
        at hnot
    · have heq := prime_pow_eq_of_dvd_mul hr hq hp hpq.symm ha
        (mul_comm (p ^ a) (q ^ b) ▸ hdvd) (mul_comm (p ^ a) (q ^ b) ▸ hd2)
        (prime_eq_of_dvd_pow hr hq hrq)
      simp [heq] at hnot
  have hne_pq : p ^ a ≠ q ^ b := fun heq ↦
    hpq (prime_eq_of_dvd_pow hp hq (heq ▸ dvd_pow_self p (by omega)))
  rw [hsum_eq, Finset.sum_pair hne_pq, Nat.mul_div_cancel_left _ (pow_pos hp.pos a),
    Nat.mul_div_cancel _ (pow_pos hq.pos b), ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp, ArithmeticFunction.vonMangoldt_apply_prime hq]
  ring

/-- `vonMangoldtTwo n = 0` whenever `n` has at least `3` distinct prime factors. -/
theorem vonMangoldtTwo_eq_zero_of_two_lt_card_primeFactors {n : ℕ}
    (hn : 2 < n.primeFactors.card) : vonMangoldtTwo n = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hcard_one : ∀ m : ℕ, IsPrimePow m → m.primeFactors.card = 1 := fun m hm ↦ by
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hm
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.card_singleton]
  rw [vonMangoldtTwo_eq_add,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun h ↦ by linarith [hcard_one n h]),
    zero_mul, add_zero]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hd_dvd
  have hq0 : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hd_dvd).mpr ⟨hn0, hd0⟩
  have hcard_le : n.primeFactors.card ≤ d.primeFactors.card + (n / d).primeFactors.card := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd, Nat.primeFactors_mul hd0 hq0]
    exact Finset.card_union_le _ _
  by_cases hdp : IsPrimePow d
  · have hqp : ¬ IsPrimePow (n / d) := fun h ↦ by
      have := hcard_one d hdp; have := hcard_one (n / d) h; omega
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hqp, mul_zero]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hdp, zero_mul]

/-- Upper bound `Λ₂(p ^ k) ≤ 2 * log p * log (p ^ k)` for a prime `p`. -/
theorem vonMangoldtTwo_prime_pow_le {p k : ℕ} (hp : p.Prime) :
    vonMangoldtTwo (p ^ k) ≤ 2 * Real.log p * Real.log (p ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [vonMangoldtTwo_prime_pow hp (Nat.pos_of_ne_zero hk), Real.log_pow]
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  nlinarith [sq_nonneg (Real.log p)]

/-- Upper bound `Λ₂(p ^ a * q ^ b) ≤ 2 * log (p ^ a) * log (q ^ b)` for distinct primes `p ≠ q`
and `a, b ≥ 1`. -/
theorem vonMangoldtTwo_prime_pow_mul_le {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vonMangoldtTwo (p ^ a * q ^ b) ≤ 2 * Real.log (p ^ a) * Real.log (q ^ b) := by
  rw [vonMangoldtTwo_prime_pow_mul_prime_pow hp hq hpq ha hb, Real.log_pow, Real.log_pow]
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hlogq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  calc
    2 * Real.log p * Real.log q = 2 * (Real.log p * Real.log q) * 1 := by ring
    _ ≤ 2 * (Real.log p * Real.log q) * ((a : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = 2 * ((a : ℝ) * Real.log p) * ((b : ℝ) * Real.log q) := by ring

/-- Global upper bound `vonMangoldtTwo n ≤ (Real.log n) ^ 2` for all `n : ℕ`. -/
theorem vonMangoldtTwo_le_log_sq (n : ℕ) : vonMangoldtTwo n ≤ (Real.log n) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rcases Nat.lt_trichotomy n.primeFactors.card 2 with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos n.primeFactors.card with h0 | h1
    · have hn1 : n = 1 := by
        by_contra hne1
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne1
        exact absurd (Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hn0⟩⟩)
          (by omega)
      subst hn1; simp
    · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
      have hp_mem : p ∈ n.primeFactors := hp_set ▸ Finset.mem_singleton_self p
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hn_eq : n = p ^ (n.factorization p) := by
        nth_rw 1 [← hprod]
        rw [Finsupp.prod, Nat.support_factorization, hp_set, Finset.prod_singleton]
      have hk1 : 1 ≤ n.factorization p :=
        hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
      rw [hn_eq, vonMangoldtTwo_prime_pow hp hk1, Nat.cast_pow, Real.log_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg ((n.factorization p : ℝ) - 1)]) (sq_nonneg _)
  · obtain ⟨p, q, hpq, hpq_set⟩ := Finset.card_eq_two.mp heq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpq_set ▸ Finset.mem_insert_self p {q})
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (hpq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have ha : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors (hpq_set ▸ Finset.mem_insert_self p {q}))
    have hb : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors
        (hpq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    have hn_eq : n = p ^ (n.factorization p) * q ^ (n.factorization q) := by
      nth_rw 1 [← hprod]
      rw [Finsupp.prod, Nat.support_factorization, hpq_set, Finset.prod_pair hpq]
    have hp_ne : ((p ^ n.factorization p : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hq_ne : ((q ^ n.factorization q : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
    rw [hn_eq, Nat.cast_mul, Real.log_mul hp_ne hq_ne]
    have h1 := vonMangoldtTwo_prime_pow_mul_le hp hq hpq ha hb
    push_cast at h1 ⊢
    exact h1.trans (by
      nlinarith [sq_nonneg
        (Real.log ((p : ℝ) ^ n.factorization p) - Real.log ((q : ℝ) ^ n.factorization q))])
  · rw [vonMangoldtTwo_eq_zero_of_two_lt_card_primeFactors hgt]; exact sq_nonneg _

/-- Real-argument extension of `ArithmeticFunction.vonMangoldt`, equal to `Λ n` when `x = n : ℕ`
and `0` otherwise. -/
noncomputable def vonMangoldtReal (x : ℝ) : ℝ := by
  classical
  exact if ∃ n : ℕ, (n : ℝ) = x then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0

/-- Definitional unfolding of `vonMangoldtReal`. -/
theorem vonMangoldtReal_def (x : ℝ) :
    vonMangoldtReal x = by
      classical
      exact if ∃ n : ℕ, (n : ℝ) = x then ArithmeticFunction.vonMangoldt (Nat.floor x) else 0 :=
  rfl

/-- At natural numbers, `vonMangoldtReal (n : ℝ) = Λ n`. -/
@[simp, grind =]
theorem vonMangoldtReal_natCast (n : ℕ) :
    vonMangoldtReal (n : ℝ) = ArithmeticFunction.vonMangoldt n := by
  rw [vonMangoldtReal_def]
  split_ifs with h
  · simp
  · exfalso; exact h ⟨n, rfl⟩

/-- At `0`, `vonMangoldtReal 0 = 0`. -/
@[simp, grind =]
theorem vonMangoldtReal_zero : vonMangoldtReal 0 = 0 := by
  simpa using vonMangoldtReal_natCast 0

/-- At `1`, `vonMangoldtReal 1 = 0`. -/
@[simp, grind =]
theorem vonMangoldtReal_one : vonMangoldtReal 1 = 0 := by
  simpa using vonMangoldtReal_natCast 1

/-- Off the natural numbers, `vonMangoldtReal x = 0`. -/
theorem vonMangoldtReal_of_not_exists_natCast {x : ℝ} (hx : ¬ ∃ n : ℕ, (n : ℝ) = x) :
    vonMangoldtReal x = 0 := by
  simp only [vonMangoldtReal_def, ite_eq_right_iff]
  exact fun h ↦ False.elim (hx h)

/-- `vonMangoldtReal x` is nonnegative for all `x : ℝ`. -/
theorem vonMangoldtReal_nonneg (x : ℝ) : 0 ≤ vonMangoldtReal x := by
  rw [vonMangoldtReal_def]
  split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]

/-! ## Section 4: Truncated Exponential Polynomials and Kirila Dyadic Objects -/

/-- Real truncated exponential polynomial `E_r(x) = ∑_{k = 0}^r x ^ k / k!`. -/
noncomputable def truncExpReal (r : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), x ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `truncExpReal`. -/
theorem truncExpReal_def (r : ℕ) (x : ℝ) :
    truncExpReal r x = ∑ k ∈ Finset.range (r + 1), x ^ k / (k.factorial : ℝ) :=
  rfl

/-- At `r = 0`, `truncExpReal 0 x = 1`. -/
@[simp, grind =]
theorem truncExpReal_zero_left (x : ℝ) : truncExpReal 0 x = 1 := by simp [truncExpReal_def]

/-- At `x = 0`, `truncExpReal r 0 = 1`. -/
@[simp, grind =]
theorem truncExpReal_zero_right (r : ℕ) : truncExpReal r 0 = 1 := by
  rw [truncExpReal_def, Finset.sum_range_succ']; simp

/-- Successor recurrence for `truncExpReal`. -/
theorem truncExpReal_succ (r : ℕ) (x : ℝ) :
    truncExpReal (r + 1) x = truncExpReal r x + x ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  rw [truncExpReal_def, Finset.sum_range_succ, truncExpReal_def]

/-- Dyadic block exponent `α_j(T) = 20^{j - 1} / (log (log T))^2` for `j ≥ 1`, and `0` for
`j = 0`. -/
noncomputable def kirilaAlpha (j : ℕ) (T : ℝ) : ℝ :=
  if j = 0 then 0 else (20 : ℝ) ^ (j - 1) / (Real.log (Real.log T)) ^ 2

/-- Definitional unfolding of `kirilaAlpha`. -/
theorem kirilaAlpha_def (j : ℕ) (T : ℝ) :
    kirilaAlpha j T = if j = 0 then 0 else (20 : ℝ) ^ (j - 1) / (Real.log (Real.log T)) ^ 2 :=
  rfl

/-- At `j = 0`, `kirilaAlpha 0 T = 0`. -/
@[simp, grind =]
theorem kirilaAlpha_zero_left (T : ℝ) : kirilaAlpha 0 T = 0 := by simp [kirilaAlpha_def]

lemma kirilaAlpha_of_pos {j : ℕ} (hj : 1 ≤ j) (T : ℝ) :
    kirilaAlpha j T = (20 : ℝ) ^ (j - 1) / (Real.log (Real.log T)) ^ 2 := by
  rw [kirilaAlpha_def]
  split_ifs with h
  · omega
  · rfl

/-- Successor scaling `kirilaAlpha (j + 1) T = 20 * kirilaAlpha j T` for `1 ≤ j`. -/
theorem kirilaAlpha_succ {j : ℕ} (hj : 1 ≤ j) (T : ℝ) :
    kirilaAlpha (j + 1) T = 20 * kirilaAlpha j T := by
  have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [kirilaAlpha_of_pos (by omega) T, kirilaAlpha_of_pos hj T, hj1, pow_succ']
  ring

/-- `kirilaAlpha j T` is nonnegative for all `j` and `T`. -/
theorem kirilaAlpha_nonneg (j : ℕ) (T : ℝ) : 0 ≤ kirilaAlpha j T := by
  rw [kirilaAlpha_def]; split_ifs <;> positivity

/-- `kirilaAlpha j T` is monotone increasing in `j : ℕ`. -/
theorem kirilaAlpha_mono {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (T : ℝ) :
    kirilaAlpha j₁ T ≤ kirilaAlpha j₂ T := by
  rcases eq_or_ne j₁ 0 with rfl | hj1
  · simp [kirilaAlpha_nonneg]
  rw [kirilaAlpha_of_pos (Nat.pos_of_ne_zero hj1) T, kirilaAlpha_of_pos (by omega) T]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hj 1)) (sq_nonneg _)

/-- Positivity of `kirilaAlpha j T` for `1 ≤ j` and `exp 1 < T`. -/
theorem kirilaAlpha_pos {j : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : Real.exp 1 < T) :
    0 < kirilaAlpha j T := by
  have hlogT : 1 < Real.log T := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hT
  have hllT : 0 < Real.log (Real.log T) := Real.log_pos hlogT
  rw [kirilaAlpha_of_pos hj T]
  positivity

/-- Cutoff index `J = 1 + sup {j ≥ 1 | α_j(T) ≤ 10^{-M}}`. -/
noncomputable def kirilaJ (M : ℕ) (T : ℝ) : ℕ :=
  1 + sSup {j : ℕ | 1 ≤ j ∧ kirilaAlpha j T ≤ (10 : ℝ) ^ (-(M : ℤ))}

/-- Definitional unfolding of `kirilaJ`. -/
theorem kirilaJ_def (M : ℕ) (T : ℝ) :
    kirilaJ M T = 1 + sSup {j : ℕ | 1 ≤ j ∧ kirilaAlpha j T ≤ (10 : ℝ) ^ (-(M : ℤ))} :=
  rfl

/-- Prime and prime-square restricted von Mangoldt function `kirilaLambda Y n`. -/
noncomputable def kirilaLambda (Y : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 ∧ (n : ℝ) ≤ Y then
    ArithmeticFunction.vonMangoldt n
  else 0

/-- Definitional unfolding of `kirilaLambda`. -/
theorem kirilaLambda_def (Y : ℝ) (n : ℕ) :
    kirilaLambda Y n = by
      classical
      exact if n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 ∧ (n : ℝ) ≤ Y then
        ArithmeticFunction.vonMangoldt n
      else 0 :=
  rfl

/-- At `n = 0`, `kirilaLambda Y 0 = 0`. -/
@[simp, grind =]
theorem kirilaLambda_zero (Y : ℝ) : kirilaLambda Y 0 = 0 := by
  rw [kirilaLambda_def]; split_ifs <;> simp

/-- At `n = 1`, `kirilaLambda Y 1 = 0`. -/
@[simp, grind =]
theorem kirilaLambda_one (Y : ℝ) : kirilaLambda Y 1 = 0 := by
  rw [kirilaLambda_def]; split_ifs <;> simp

/-- `kirilaLambda Y n` is nonnegative for all `Y` and `n`. -/
theorem kirilaLambda_nonneg (Y : ℝ) (n : ℕ) : 0 ≤ kirilaLambda Y n := by
  rw [kirilaLambda_def]
  split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]

/-- On primes `p`, `kirilaLambda Y p = log p`. -/
theorem kirilaLambda_prime {Y : ℝ} {p : ℕ} (hp : p.Prime) :
    kirilaLambda Y p = Real.log p := by
  rw [kirilaLambda_def]
  split_ifs with h
  · exact ArithmeticFunction.vonMangoldt_apply_prime hp
  · exact False.elim (h (Or.inl hp))

private lemma not_prime_sq {p : ℕ} (hp : p.Prime) : ¬ (p ^ 2).Prime := fun hp2 ↦ by
  rcases hp2.eq_one_or_self_of_dvd p (dvd_pow_self p (by norm_num)) with h1 | hself
  · exact hp.ne_one h1
  · have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
    omega

/-- On prime squares `p ^ 2`, `kirilaLambda Y (p ^ 2)` equals `log p` if `(p ^ 2 : ℝ) ≤ Y` and `0`
otherwise. -/
theorem kirilaLambda_prime_sq {Y : ℝ} {p : ℕ} (hp : p.Prime) :
    kirilaLambda Y (p ^ 2) = if ((p ^ 2 : ℕ) : ℝ) ≤ Y then Real.log p else 0 := by
  rw [kirilaLambda_def]
  split_ifs with hcond hle hle
  · rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exfalso
    rcases hcond with hp2 | ⟨q, _, hsq, hqle⟩
    · exact not_prime_sq hp hp2
    · obtain rfl := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
      exact hle hqle
  · exact False.elim (hcond (Or.inr ⟨p, hp, rfl, hle⟩))
  · rfl

/-- Kirila logarithmic smoothing weight `w_j(n)`. -/
noncomputable def kirilaWeight (Y : ℝ) (j : ℕ) (T : ℝ) (n : ℕ) : ℝ :=
  kirilaLambda Y n / ((n : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)) * Real.log n) *
    (Real.log (T ^ kirilaAlpha j T / n) / Real.log (T ^ kirilaAlpha j T))

/-- Definitional unfolding of `kirilaWeight`. -/
theorem kirilaWeight_def (Y : ℝ) (j : ℕ) (T : ℝ) (n : ℕ) :
    kirilaWeight Y j T n =
      kirilaLambda Y n / ((n : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)) * Real.log n) *
        (Real.log (T ^ kirilaAlpha j T / n) / Real.log (T ^ kirilaAlpha j T)) :=
  rfl

/-- At `n = 0`, `kirilaWeight Y j T 0 = 0`. -/
@[simp, grind =]
theorem kirilaWeight_zero_right (Y : ℝ) (j : ℕ) (T : ℝ) : kirilaWeight Y j T 0 = 0 := by
  simp [kirilaWeight_def]

/-- At `n = 1`, `kirilaWeight Y j T 1 = 0`. -/
@[simp, grind =]
theorem kirilaWeight_one_right (Y : ℝ) (j : ℕ) (T : ℝ) : kirilaWeight Y j T 1 = 0 := by
  simp [kirilaWeight_def]

/-- Nonnegativity of `kirilaWeight Y j T n` for `1 < T` and `n ≤ T ^ kirilaAlpha j T`. -/
theorem kirilaWeight_nonneg {Y : ℝ} {j : ℕ} {T : ℝ} (hT : 1 < T) {n : ℕ}
    (hn : (n : ℝ) ≤ T ^ kirilaAlpha j T) :
    0 ≤ kirilaWeight Y j T n := by
  rcases le_or_gt n 1 with hn1 | hn2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogTa_nn : 0 ≤ Real.log (T ^ kirilaAlpha j T) := by
    rw [Real.log_rpow (by linarith)]
    exact mul_nonneg (kirilaAlpha_nonneg j T) (Real.log_pos hT).le
  have hlog_div_nn : 0 ≤ Real.log (T ^ kirilaAlpha j T / n) :=
    Real.log_nonneg ((one_le_div hn_pos).mpr hn)
  rw [kirilaWeight_def]
  exact mul_nonneg
    (div_nonneg (kirilaLambda_nonneg Y n)
      (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.log_natCast_nonneg n)))
    (div_nonneg hlog_div_nn hlogTa_nn)

/-- Kirila dyadic real Dirichlet polynomial `P_{l, j}(t)` over `(T^{α_{l-1}}, T^{α_l}]`. -/
noncomputable def kirilaDirichletSum (Y : ℝ) (l j : ℕ) (T t : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊,
    ((kirilaWeight Y j T n / Real.sqrt n : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)).re

/-- Definitional unfolding of `kirilaDirichletSum`. -/
theorem kirilaDirichletSum_def (Y : ℝ) (l j : ℕ) (T t : ℝ) :
    kirilaDirichletSum Y l j T t =
      (∑ n ∈ Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊,
        ((kirilaWeight Y j T n / Real.sqrt n : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)).re :=
  rfl

/-- At `l = 0`, `kirilaDirichletSum Y 0 j T t = 0`. -/
@[simp, grind =]
theorem kirilaDirichletSum_zero_left (Y : ℝ) (j : ℕ) (T t : ℝ) :
    kirilaDirichletSum Y 0 j T t = 0 := by
  simp [kirilaDirichletSum_def]

/-- Cosine expansion of `kirilaDirichletSum Y l j T t` for `1 < T`. -/
theorem kirilaDirichletSum_eq_sum_cos (Y : ℝ) (l j : ℕ) {T : ℝ} (hT : 1 < T) (t : ℝ) :
    kirilaDirichletSum Y l j T t =
      ∑ n ∈ Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊,
        (kirilaWeight Y j T n / Real.sqrt n) * Real.cos (t * Real.log n) := by
  rw [kirilaDirichletSum_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have h1_le_fl : 1 ≤ ⌊T ^ kirilaAlpha (l - 1) T⌋₊ :=
    Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT.le (kirilaAlpha_nonneg (l - 1) T))
  have hn_pos : 0 < n :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans h1_le_fl (Finset.mem_Ioc.mp hn).1.le)
  have hcpow : (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne'), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg n)]
    congr 1; push_cast; ring
  rw [hcpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Decomposition of `kirilaDirichletSum Y l j T t` into prime and prime-square sums. -/
theorem kirilaDirichletSum_eq_sum_prime_add_sum_prime_sq (Y : ℝ) (l j : ℕ)
    {T : ℝ} (hT : 1 < T) (t : ℝ) :
    kirilaDirichletSum Y l j T t =
      (∑ p ∈ (Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊).filter Nat.Prime,
        (kirilaWeight Y j T p / Real.sqrt p) * Real.cos (t * Real.log p)) +
      ∑ p ∈ (Finset.Iic ⌊T ^ kirilaAlpha l T⌋₊).filter
          (fun p ↦ p.Prime ∧
            p ^ 2 ∈ Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊ ∧
            ((p ^ 2 : ℕ) : ℝ) ≤ Y),
        (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) * Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ)) := by
  rw [kirilaDirichletSum_eq_sum_cos Y l j hT t]
  set A := ⌊T ^ kirilaAlpha (l - 1) T⌋₊
  set B := ⌊T ^ kirilaAlpha l T⌋₊
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc A B) Nat.Prime]
  congr 1
  set S_sq := (Finset.Iic B).filter
    (fun p ↦ p.Prime ∧ p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y)
  set S_np := (Finset.Ioc A B).filter (fun n ↦ ¬ n.Prime)
  have hbij : ∑ n ∈ S_np, (kirilaWeight Y j T n / Real.sqrt n) * Real.cos (t * Real.log n) =
      ∑ p ∈ S_sq, (kirilaWeight Y j T (p ^ 2) / Real.sqrt (p ^ 2)) *
        Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ)) := by
    refine (Finset.sum_bij_ne_zero (fun p _ _ ↦ p ^ 2) ?_ ?_ ?_ ?_).symm
    · intro p hp _
      simp only [S_sq, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨hp.2.2.1, not_prime_sq hp.2.1⟩
    · intro p₁ _ _ p₂ _ _ heq
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) heq
    · intro n hn hne0
      simp only [S_np, Finset.mem_filter] at hn
      have hlam_ne : kirilaLambda Y n ≠ 0 := fun h0 ↦ by simp [kirilaWeight_def, h0] at hne0
      rw [kirilaLambda_def] at hlam_ne
      split_ifs at hlam_ne with hcond
      · rcases hcond with hp | ⟨p, hp, rfl, hleY⟩
        · exact False.elim (hn.2 hp)
        · have hp_le_B : p ≤ B := (Nat.le_self_pow (by norm_num) p).trans (Finset.mem_Ioc.mp hn.1).2
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hp_le_B, hp, hn.1, hleY⟩,
            by simpa using hne0, rfl⟩
      · exact False.elim (hlam_ne rfl)
    · intro p _ _; simp
  rw [hbij]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]

/-- Pair decomposition of `kirilaDirichletSum Y l j T t` over prime-exponent pairs
`(p, k) ∈ ((Iic ⌊T ^ α_l(T)⌋₊).filter Nat.Prime) ×ˢ {1, 2}`. -/
theorem kirilaDirichletSum_eq_sum_pairs (Y : ℝ) (l j : ℕ) {T : ℝ} (hT : 1 < T) (t : ℝ) :
    kirilaDirichletSum Y l j T t =
      ∑ pk ∈ ((Finset.Iic ⌊T ^ kirilaAlpha l T⌋₊).filter Nat.Prime ×ˢ ({1, 2} : Finset ℕ)).filter
          (fun pk ↦
            pk.1 ^ pk.2 ∈ Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊ ∧
            (pk.2 = 2 → ((pk.1 ^ 2 : ℕ) : ℝ) ≤ Y)),
        (kirilaWeight Y j T (pk.1 ^ pk.2) / Real.sqrt (pk.1 ^ pk.2)) *
          Real.cos (t * Real.log (pk.1 ^ pk.2)) := by
  rw [kirilaDirichletSum_eq_sum_prime_add_sum_prime_sq Y l j hT t]
  set A := ⌊T ^ kirilaAlpha (l - 1) T⌋₊
  set B := ⌊T ^ kirilaAlpha l T⌋₊
  set P := (Finset.Iic B).filter Nat.Prime
  let f : ℕ → ℕ → ℝ := fun p k ↦
    (kirilaWeight Y j T (p ^ k) / Real.sqrt (p ^ k)) * Real.cos (t * Real.log (p ^ k))
  conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
  have hpair : ∀ p ∈ P,
      (∑ k ∈ ({1, 2} : Finset ℕ),
        if p ^ k ∈ Finset.Ioc A B ∧ (k = 2 → ((p ^ 2 : ℕ) : ℝ) ≤ Y) then f p k else 0) =
      (if p ∈ Finset.Ioc A B then f p 1 else 0) +
        (if p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y then f p 2 else 0) := by
    intro p _
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [pow_one, OfNat.one_ne_ofNat, false_implies, true_implies, and_true]
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib]
  have hsum1 : (∑ p ∈ P, if p ∈ Finset.Ioc A B then f p 1 else 0) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        (kirilaWeight Y j T p / Real.sqrt p) * Real.cos (t * Real.log p) := by
    rw [← Finset.sum_filter]
    have hset : P.filter (fun p ↦ p ∈ Finset.Ioc A B) = (Finset.Ioc A B).filter Nat.Prime := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨_, hp⟩, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h2, hp⟩, h1, h2⟩⟩
    rw [hset]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [f]
  have hsum2 : (∑ p ∈ P, if p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y then f p 2 else 0) =
      ∑ p ∈ (Finset.Iic B).filter
          (fun p ↦ p.Prime ∧ p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y),
        (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) * Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter]
    have hset : P.filter (fun p ↦ p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y) =
        (Finset.Iic B).filter
          (fun p ↦ p.Prime ∧ p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y) := by
      ext p; simp only [P, Finset.mem_filter, and_assoc]
    rw [hset]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [f, Real.sqrt_sq (Nat.cast_nonneg p)]
  rw [hsum1, hsum2]

end RiemannZeta.DerivativeMoments
