module

public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cooley–Tukey Radix-2 FFT and O(n log n) Polynomial Multiplication

This module formalizes the Cooley–Tukey decimation-in-time radix-2 Fast Fourier Transform (FFT),
inverse FFT, cyclic convolution circuits, and zero-padded degree-`n` polynomial multiplication
circuits over `ℂ` and `ℝ` with `O(n log n)` real arithmetic circuit complexity:

1. **Primitive `2 ^ k`-th roots of unity and discrete orthogonality**:
   `NumericalAnalysis.stdRootOfUnity`, `NumericalAnalysis.invRootOfUnity`, power and squaring
   identities, and discrete orthogonality sums over `Fin (2 ^ k)` (`sum_pow_two_pow_eq`,
   `sum_stdRootOfUnity_mul_invRootOfUnity`, `sum_stdRootOfUnity_conv_orthog`).
2. **Cooley–Tukey radix-2 butterfly FFT and inverse FFT circuits**:
   `NumericalAnalysis.butterflyPairCircuit`, `NumericalAnalysis.butterflyLayer`,
   `NumericalAnalysis.fftRadix2` of size `3 * k * 2 ^ (k - 1) ≤ 3 * k * 2 ^ k`,
   `NumericalAnalysis.fftRadix2_eval` over arbitrary fields `K` (specialized to
   `fftRadix2_eval_std` and `fftRadix2_eval_inv`), and `NumericalAnalysis.ifftRadix2` of size
   `≤ (3 * k + 1) * 2 ^ k` with two-sided inversion (`ifftRadix2_fftRadix2`,
   `fftRadix2_ifftRadix2`).
3. **Cyclic convolution circuits**:
   `NumericalAnalysis.cyclicConvWithHatCircuit` of size `≤ (6 * k + 2) * 2 ^ k` and
   `NumericalAnalysis.cyclicConvCircuit` of size `≤ (9 * k + 2) * 2 ^ k`, together with exact
   cyclic convolution evaluation identities.
4. **Zero-padded polynomial multiplication and `O(n log n)` complexity**:
   `NumericalAnalysis.fftPolyMulOrder`, `NumericalAnalysis.polyMulComplexCircuit`,
   `NumericalAnalysis.polyMulRealCircuit`, zero-aliasing coefficient recovery
   (`polyMulRealCircuit_eval`, `polyMulRealCircuit_eval_eq_sum`), explicit logarithmic bounds
   (`polyMulRealCircuit_size_bound_all`, `polyMulRealCircuit_size_bound`), and asymptotic
   `Asymptotics.IsBigO` complexity `polyMulRealCircuit_isBigO`.
5. **Non-vacuity and aliasing boundary witnesses**:
   `NumericalAnalysis.polyMulRealCircuit_witness_deg1` and
   `NumericalAnalysis.cyclicConv_aliasing_witness`.

## Main declarations

- **Roots of unity & orthogonality**:
  `NumericalAnalysis.stdRootOfUnity`, `NumericalAnalysis.stdRootOfUnity_def`,
  `NumericalAnalysis.invRootOfUnity`, `NumericalAnalysis.invRootOfUnity_def`,
  `NumericalAnalysis.stdRootOfUnity_two_pow_sq`, `NumericalAnalysis.stdRootOfUnity_two_pow_half`,
  `NumericalAnalysis.stdRootOfUnity_two_pow_self`,
  `NumericalAnalysis.invRootOfUnity_two_pow_sq`, `NumericalAnalysis.invRootOfUnity_two_pow_half`,
  `NumericalAnalysis.invRootOfUnity_two_pow_self`,
  `NumericalAnalysis.stdRootOfUnity_mul_invRootOfUnity`,
  `NumericalAnalysis.invRootOfUnity_mul_stdRootOfUnity`,
  `NumericalAnalysis.invRootOfUnity_eq_inv`, `NumericalAnalysis.sum_pow_two_pow_eq`,
  `NumericalAnalysis.sum_stdRootOfUnity_mul_invRootOfUnity`,
  `NumericalAnalysis.sum_stdRootOfUnity_conv_orthog`.
- **Radix-2 FFT & Inverse FFT**:
  `NumericalAnalysis.butterflyPairCircuit`, `NumericalAnalysis.butterflyLayer`,
  `NumericalAnalysis.fftRadix2`, `NumericalAnalysis.fftRadix2_size`,
  `NumericalAnalysis.fftRadix2_size_le`, `NumericalAnalysis.fftRadix2_eval`,
  `NumericalAnalysis.fftRadix2_eval_std`, `NumericalAnalysis.fftRadix2_eval_inv`,
  `NumericalAnalysis.scaleVecCircuit`, `NumericalAnalysis.ifftRadix2`,
  `NumericalAnalysis.ifftRadix2_size_eq`, `NumericalAnalysis.ifftRadix2_size`,
  `NumericalAnalysis.ifftRadix2_eval`, `NumericalAnalysis.ifftRadix2_fftRadix2`,
  `NumericalAnalysis.fftRadix2_ifftRadix2`.
- **Cyclic Convolution**:
  `NumericalAnalysis.pointwiseMulCircuit`, `NumericalAnalysis.cyclicConvWithHatCircuit`,
  `NumericalAnalysis.cyclicConvWithHatCircuit_size`,
  `NumericalAnalysis.cyclicConvWithHatCircuit_eval`,
  `NumericalAnalysis.cyclicConvCircuit`, `NumericalAnalysis.cyclicConvCircuit_size`,
  `NumericalAnalysis.cyclicConvCircuit_eval`.
- **Polynomial Multiplication & Complexity**:
  `NumericalAnalysis.fftPolyMulOrder`, `NumericalAnalysis.lt_two_pow_fftPolyMulOrder`,
  `NumericalAnalysis.two_pow_fftPolyMulOrder_lt`,
  `NumericalAnalysis.zeroPadCircuit`, `NumericalAnalysis.truncCircuit`,
  `NumericalAnalysis.polyMulComplexCircuit`, `NumericalAnalysis.polyMulComplexCircuit_size_le`,
  `NumericalAnalysis.polyMulComplexCircuit_eval_eq_sum`,
  `NumericalAnalysis.polyMulComplexCircuit_eval`,
  `NumericalAnalysis.polyMulRealCircuit`, `NumericalAnalysis.polyMulRealCircuit_def`,
  `NumericalAnalysis.polyMulRealCircuit_size_le`,
  `NumericalAnalysis.polyMulRealCircuit_eval_eq_sum`,
  `NumericalAnalysis.polyMulRealCircuit_eval`,
  `NumericalAnalysis.polyMulRealCircuit_size_bound_all`,
  `NumericalAnalysis.polyMulRealCircuit_size_bound`,
  `NumericalAnalysis.polyMulRealCircuit_isBigO`.
- **Witnesses**:
  `NumericalAnalysis.polyMulRealCircuit_witness_deg1`,
  `NumericalAnalysis.cyclicConv_aliasing_witness`,
  `NumericalAnalysis.cyclicConv_aliasing_general`.

## References

* Paweł Woźny, Filip Chudy, *Fast subdivision of Bézier curves*, arXiv:2509.15691 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### Primitive Roots of Unity and Discrete Orthogonality -/

/-- Standard primitive `N`-th root of unity `exp (-2 * π * I / N)` over `ℂ`. -/
noncomputable def stdRootOfUnity (N : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

/-- Unfolding equation for `stdRootOfUnity`. -/
theorem stdRootOfUnity_def (N : ℕ) :
    stdRootOfUnity N = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) :=
  rfl

/-- Inverse primitive `N`-th root of unity `exp (2 * π * I / N)` over `ℂ`. -/
noncomputable def invRootOfUnity (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

/-- Unfolding equation for `invRootOfUnity`. -/
theorem invRootOfUnity_def (N : ℕ) :
    invRootOfUnity N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) :=
  rfl

private theorem two_pow_cast_ne_zero (k : ℕ) : ((2 ^ k : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.two_pow_pos k).ne'

/-- Squaring `stdRootOfUnity (2 ^ (k + 1))` yields `stdRootOfUnity (2 ^ k)`. -/
@[simp, grind =]
theorem stdRootOfUnity_two_pow_sq (k : ℕ) :
    (stdRootOfUnity (2 ^ (k + 1))) ^ 2 = stdRootOfUnity (2 ^ k) := by
  rw [stdRootOfUnity_def, stdRootOfUnity_def, ← Complex.exp_natCast_mul]
  congr 1
  have hN : ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * ((2 ^ k : ℕ) : ℂ) := by push_cast; ring
  have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := two_pow_cast_ne_zero k
  rw [hN]
  field_simp [hne]
  norm_num

/-- Raising `stdRootOfUnity (2 ^ (k + 1))` to `2 ^ k` yields `-1`. -/
theorem stdRootOfUnity_two_pow_half (k : ℕ) :
    (stdRootOfUnity (2 ^ (k + 1))) ^ (2 ^ k) = -1 := by
  rw [stdRootOfUnity_def, ← Complex.exp_natCast_mul]
  have hN : ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * ((2 ^ k : ℕ) : ℂ) := by push_cast; ring
  have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := two_pow_cast_ne_zero k
  have hexp : ((2 ^ k : ℕ) : ℂ) * (-2 * Real.pi * Complex.I / ((2 ^ (k + 1) : ℕ) : ℂ)) =
      -(Real.pi * Complex.I) := by
    rw [hN]
    field_simp [hne]
  rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Raising `stdRootOfUnity (2 ^ k)` to `2 ^ k` yields `1`. -/
@[simp, grind =]
theorem stdRootOfUnity_two_pow_self (k : ℕ) :
    (stdRootOfUnity (2 ^ k)) ^ (2 ^ k) = 1 := by
  rw [stdRootOfUnity_def, ← Complex.exp_natCast_mul]
  have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := two_pow_cast_ne_zero k
  have hexp : ((2 ^ k : ℕ) : ℂ) * (-2 * Real.pi * Complex.I / ((2 ^ k : ℕ) : ℂ)) =
      -(2 * Real.pi * Complex.I) := by
    field_simp [hne]
  rw [hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- Squaring `invRootOfUnity (2 ^ (k + 1))` yields `invRootOfUnity (2 ^ k)`. -/
@[simp, grind =]
theorem invRootOfUnity_two_pow_sq (k : ℕ) :
    (invRootOfUnity (2 ^ (k + 1))) ^ 2 = invRootOfUnity (2 ^ k) := by
  rw [invRootOfUnity_def, invRootOfUnity_def, ← Complex.exp_natCast_mul]
  congr 1
  have hN : ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * ((2 ^ k : ℕ) : ℂ) := by push_cast; ring
  have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := two_pow_cast_ne_zero k
  rw [hN]
  field_simp [hne]
  norm_num

/-- Raising `invRootOfUnity (2 ^ (k + 1))` to `2 ^ k` yields `-1`. -/
theorem invRootOfUnity_two_pow_half (k : ℕ) :
    (invRootOfUnity (2 ^ (k + 1))) ^ (2 ^ k) = -1 := by
  rw [invRootOfUnity_def, ← Complex.exp_natCast_mul]
  have hN : ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * ((2 ^ k : ℕ) : ℂ) := by push_cast; ring
  have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := two_pow_cast_ne_zero k
  have hexp : ((2 ^ k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 ^ (k + 1) : ℕ) : ℂ)) =
      Real.pi * Complex.I := by
    rw [hN]
    field_simp [hne]
  rw [hexp, Complex.exp_pi_mul_I]

/-- Raising `invRootOfUnity (2 ^ k)` to `2 ^ k` yields `1`. -/
@[simp, grind =]
theorem invRootOfUnity_two_pow_self (k : ℕ) :
    (invRootOfUnity (2 ^ k)) ^ (2 ^ k) = 1 := by
  rw [invRootOfUnity_def, ← Complex.exp_natCast_mul]
  have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := two_pow_cast_ne_zero k
  have hexp : ((2 ^ k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 ^ k : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I := by
    field_simp [hne]
  rw [hexp, Complex.exp_two_pi_mul_I]

/-- Product of `stdRootOfUnity N` and `invRootOfUnity N` equals `1`. -/
@[simp, grind =]
theorem stdRootOfUnity_mul_invRootOfUnity (N : ℕ) :
    stdRootOfUnity N * invRootOfUnity N = 1 := by
  rw [stdRootOfUnity_def, invRootOfUnity_def, ← Complex.exp_add]
  have hexp : -2 * Real.pi * Complex.I / (N : ℂ) + 2 * Real.pi * Complex.I / (N : ℂ) = 0 := by
    ring
  rw [hexp, Complex.exp_zero]

/-- Product of `invRootOfUnity N` and `stdRootOfUnity N` equals `1`. -/
@[simp, grind =]
theorem invRootOfUnity_mul_stdRootOfUnity (N : ℕ) :
    invRootOfUnity N * stdRootOfUnity N = 1 := by
  rw [mul_comm, stdRootOfUnity_mul_invRootOfUnity]

/-- `invRootOfUnity N` is the multiplicative inverse of `stdRootOfUnity N`. -/
theorem invRootOfUnity_eq_inv (N : ℕ) :
    invRootOfUnity N = (stdRootOfUnity N)⁻¹ := by
  rw [invRootOfUnity_def, stdRootOfUnity_def, ← Complex.exp_neg]
  congr 1
  ring

private theorem pow_ne_one_of_two_pow {K : Type*} [Field K] [NeZero (2 : K)] :
    ∀ {k : ℕ} {ω : K}, ω ^ (2 ^ k) = 1 → (∀ m : ℕ, k = m + 1 → ω ^ (2 ^ m) = -1) →
      ∀ r : ℕ, 0 < r → r < 2 ^ k → ω ^ r ≠ 1
  | 0, _, _, _, r, hr0, hrlt => by omega
  | k + 1, ω, hpow, hhalf, r, hr0, hrlt => by
    intro hωr
    have hk : ω ^ (2 ^ k) = -1 := hhalf k rfl
    rcases Nat.even_or_odd r with ⟨s, rfl⟩ | hodd
    · have hpow2 : (ω ^ 2) ^ (2 ^ k) = 1 := by
        rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) from by ring, hpow]
      have hhalf2 : ∀ m : ℕ, k = m + 1 → (ω ^ 2) ^ (2 ^ m) = -1 := by
        intro m hm
        rw [← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) from by ring, ← hm, hk]
      have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hω2s : (ω ^ 2) ^ s = 1 := by
        rw [← pow_mul, show 2 * s = s + s from by ring, hωr]
      exact pow_ne_one_of_two_pow hpow2 hhalf2 s (by omega) (by omega) hω2s
    · have h1 : (ω ^ (2 ^ k)) ^ r = -1 := by rw [hk, Odd.neg_one_pow hodd]
      have h2 : (ω ^ (2 ^ k)) ^ r = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hωr, one_pow]
      have h2zero : (2 : K) = 0 := by
        have hneg : (-1 : K) = 1 := h1.symm.trans h2
        calc
          (2 : K) = 1 + 1 := by norm_num
          _ = 1 + -1 := by rw [hneg]
          _ = 0 := add_neg_cancel 1
      exact NeZero.ne (2 : K) h2zero

/-- Discrete orthogonality sum for primitive `2 ^ k`-th roots of unity over any field `K` with
`(2 : K) ≠ 0`. -/
theorem sum_pow_two_pow_eq {K : Type*} [Field K] [NeZero (2 : K)]
    {k : ℕ} {ω : K} (hpow : ω ^ (2 ^ k) = 1)
    (hhalf : ∀ m : ℕ, k = m + 1 → ω ^ (2 ^ m) = -1) (d : ℤ) :
    ∑ m : Fin (2 ^ k), ω ^ (d * (m.val : ℤ)) =
      if ((2 ^ k : ℕ) : ℤ) ∣ d then (2 ^ k : K) else 0 := by
  have hN : 0 < 2 ^ k := Nat.two_pow_pos k
  have hω : ω ≠ 0 := by
    intro h
    have h0 : (0 : K) ^ (2 ^ k) = 1 := h ▸ hpow
    rw [zero_pow hN.ne'] at h0
    exact zero_ne_one h0
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hterm : ∀ m : Fin (2 ^ k), ω ^ (((2 ^ k : ℕ) : ℤ) * q * (m.val : ℤ)) = 1 := by
      intro m
      rw [show ((2 ^ k : ℕ) : ℤ) * q * (m.val : ℤ) = ((2 ^ k : ℕ) : ℤ) * (q * (m.val : ℤ))
        from by ring, zpow_mul, zpow_natCast, hpow, one_zpow]
    simp_rw [hterm]
    simp
  · set N : ℕ := 2 ^ k
    have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    have hmod_nonneg : 0 ≤ d % (N : ℤ) := Int.emod_nonneg d hNpos.ne'
    have hmod_lt : d % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos d hNpos
    have hmod_ne : d % (N : ℤ) ≠ 0 := fun h ↦ hd (Int.dvd_of_emod_eq_zero h)
    set r : ℕ := (d % (N : ℤ)).toNat
    have hr_cast : (r : ℤ) = d % (N : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hr0 : 0 < r := by omega
    have hrlt : r < N := by omega
    have hd_decomp : d = (N : ℤ) * (d / (N : ℤ)) + (r : ℤ) := by
      rw [hr_cast]
      exact (Int.mul_ediv_add_emod d (N : ℤ)).symm
    have hωd : ω ^ d ≠ 1 := by
      have hpow_eq : ω ^ d = ω ^ r := by
        rw [hd_decomp, zpow_add₀ hω, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul, zpow_natCast]
      rw [hpow_eq]
      exact pow_ne_one_of_two_pow hpow hhalf r hr0 hrlt
    have hωdN : (ω ^ d) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow, one_zpow]
    have hgeom : ∑ m : Fin N, ω ^ (d * (m.val : ℤ)) = ∑ m ∈ Finset.range N, (ω ^ d) ^ m := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← zpow_natCast, ← zpow_mul]
    rw [hgeom, geom_sum_eq hωd N, hωdN, sub_self, zero_div]

/-- Discrete orthogonality of `stdRootOfUnity (2 ^ k)` and `invRootOfUnity (2 ^ k)` on
`Fin (2 ^ k)`. -/
theorem sum_stdRootOfUnity_mul_invRootOfUnity (k : ℕ) (r s : Fin (2 ^ k)) :
    ∑ m : Fin (2 ^ k),
      (stdRootOfUnity (2 ^ k)) ^ (r.val * m.val) *
        (invRootOfUnity (2 ^ k)) ^ (m.val * s.val) =
      if r = s then (2 ^ k : ℂ) else 0 := by
  set ω : ℂ := stdRootOfUnity (2 ^ k)
  have hω : ω ≠ 0 := Complex.exp_ne_zero _
  have hinv : invRootOfUnity (2 ^ k) = ω⁻¹ := invRootOfUnity_eq_inv (2 ^ k)
  have hrewrite :
      ∑ m : Fin (2 ^ k), ω ^ (r.val * m.val) * (invRootOfUnity (2 ^ k)) ^ (m.val * s.val) =
        ∑ m : Fin (2 ^ k), ω ^ (((r.val : ℤ) - (s.val : ℤ)) * (m.val : ℤ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hinv, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hω]
    congr 1
    push_cast
    ring
  rw [hrewrite, sum_pow_two_pow_eq (stdRootOfUnity_two_pow_self k)
    (fun m hm ↦ hm ▸ stdRootOfUnity_two_pow_half m)]
  have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ (r.val : ℤ) - (s.val : ℤ) ↔ r = s := by
    have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
    have hs0 : (0 : ℤ) ≤ s.val := Int.natCast_nonneg _
    have hrlt : (r.val : ℤ) < ((2 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr r.isLt
    have hslt : (s.val : ℤ) < ((2 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr s.isLt
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      simp only [mul_zero] at hq
      have hval : r.val = s.val := by omega
      exact Fin.ext hval
    · rintro rfl
      simp
  simp_rw [hdvd]

/-- Discrete orthogonality identity for length-`2 ^ k` cyclic convolution. -/
theorem sum_stdRootOfUnity_conv_orthog (k : ℕ) (u v r : Fin (2 ^ k)) :
    ∑ m : Fin (2 ^ k),
      (stdRootOfUnity (2 ^ k)) ^ (u.val * m.val) *
        (stdRootOfUnity (2 ^ k)) ^ (v.val * m.val) *
        (invRootOfUnity (2 ^ k)) ^ (m.val * r.val) =
      if (u.val + v.val) % 2 ^ k = r.val then (2 ^ k : ℂ) else 0 := by
  set ω : ℂ := stdRootOfUnity (2 ^ k)
  have hω : ω ≠ 0 := Complex.exp_ne_zero _
  have hinv : invRootOfUnity (2 ^ k) = ω⁻¹ := invRootOfUnity_eq_inv (2 ^ k)
  have hrewrite :
      ∑ m : Fin (2 ^ k),
        ω ^ (u.val * m.val) * ω ^ (v.val * m.val) * (invRootOfUnity (2 ^ k)) ^ (m.val * r.val) =
        ∑ m : Fin (2 ^ k), ω ^ (((u.val : ℤ) + (v.val : ℤ) - (r.val : ℤ)) * (m.val : ℤ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hinv, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hω, ← zpow_add₀ hω]
    congr 1
    push_cast
    ring
  rw [hrewrite, sum_pow_two_pow_eq (stdRootOfUnity_two_pow_self k)
    (fun m hm ↦ hm ▸ stdRootOfUnity_two_pow_half m)]
  have hdvd :
      ((2 ^ k : ℕ) : ℤ) ∣ (u.val : ℤ) + (v.val : ℤ) - (r.val : ℤ) ↔
        (u.val + v.val) % 2 ^ k = r.val := by
    have hu : u.val < 2 ^ k := u.isLt
    have hv : v.val < 2 ^ k := v.isLt
    have hr : r.val < 2 ^ k := r.isLt
    have hu0 : (0 : ℤ) ≤ u.val := Int.natCast_nonneg _
    have hv0 : (0 : ℤ) ≤ v.val := Int.natCast_nonneg _
    have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
    have huZ : (u.val : ℤ) < ((2 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr hu
    have hvZ : (v.val : ℤ) < ((2 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr hv
    have hrZ : (r.val : ℤ) < ((2 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr hr
    constructor
    · rintro ⟨q, hq⟩
      have hq_ge : 0 ≤ q := by nlinarith
      have hq_le : q ≤ 1 := by nlinarith
      have hq_cases : q = 0 ∨ q = 1 := by omega
      rcases hq_cases with rfl | rfl
      · simp only [mul_zero] at hq
        have huv : u.val + v.val = r.val := by omega
        rw [huv, Nat.mod_eq_of_lt hr]
      · simp only [mul_one] at hq
        have huv : u.val + v.val = r.val + 2 ^ k := by omega
        rw [huv, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · intro hmod
      have hdiv : u.val + v.val = 2 ^ k * ((u.val + v.val) / 2 ^ k) + r.val := by
        rw [← hmod]
        exact (Nat.div_add_mod (u.val + v.val) (2 ^ k)).symm
      have hdivZ :
          ((u.val : ℤ) + (v.val : ℤ)) =
            ((2 ^ k : ℕ) : ℤ) * (((u.val + v.val) / 2 ^ k : ℕ) : ℤ) + (r.val : ℤ) := by
        exact_mod_cast hdiv
      refine ⟨((u.val + v.val) / 2 ^ k : ℕ), ?_⟩
      rw [hdivZ]
      ring
  simp_rw [hdvd]

/-! ### Cooley–Tukey Radix-2 Butterfly and Inverse FFT Circuits -/

/-- Elementary 3-gate radix-2 butterfly gadget computing
`(E j + ζ * O j, E j - ζ * O j)` from `(E, O)`. -/
def butterflyPairCircuit {K : Type*} (k : ℕ) (j : Fin (2 ^ k)) (ζ : K) :
    ArithmeticCircuit K (Fin (2 ^ k) ⊕ Fin (2 ^ k)) (Fin 2) where
  size := 3
  gates g :=
    if h0 : g.val = 0 then ⟨.mul, .const ζ, .input (.inr j)⟩
    else if h1 : g.val = 1 then ⟨.add, .input (.inl j), .gate ⟨0, by omega⟩⟩
    else ⟨.sub, .input (.inl j), .gate ⟨0, by omega⟩⟩
  outputs b :=
    if b.val = 0 then
      .gate ⟨1, Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)⟩
    else
      .gate ⟨2, Nat.lt_succ_self 2⟩

/-- Gate count of `butterflyPairCircuit` is `3`. -/
@[simp, grind =]
theorem butterflyPairCircuit_size {K : Type*} (k : ℕ) (j : Fin (2 ^ k)) (ζ : K) :
    (butterflyPairCircuit k j ζ).size = 3 :=
  rfl

private theorem butterflyPairCircuit_gate0 {K : Type*} [Field K] (k : ℕ) (j : Fin (2 ^ k))
    (ζ : K) (env : Fin (2 ^ k) ⊕ Fin (2 ^ k) → K) :
    (butterflyPairCircuit k j ζ).gateVal env ⟨0, Nat.zero_lt_succ 2⟩ = ζ * env (.inr j) := by
  rw [ArithmeticCircuit.gateVal_eq_wireVal]
  rfl

/-- First output of `butterflyPairCircuit` evaluates to `E j + ζ * O j`. -/
@[simp, grind =]
theorem butterflyPairCircuit_eval_zero {K : Type*} [Field K] (k : ℕ) (j : Fin (2 ^ k))
    (ζ : K) (E O : Fin (2 ^ k) → K) :
    (butterflyPairCircuit k j ζ).eval (Sum.elim E O) 0 = E j + ζ * O j := by
  rw [ArithmeticCircuit.eval_def]
  change (butterflyPairCircuit k j ζ).wireVal (Sum.elim E O) le_rfl
    (.gate ⟨1, Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)⟩) = _
  rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]
  change Sum.elim E O (.inl j) +
    (butterflyPairCircuit k j ζ).gateVal (Sum.elim E O) ⟨0, Nat.zero_lt_succ 2⟩ = _
  rw [butterflyPairCircuit_gate0]
  rfl

/-- Second output of `butterflyPairCircuit` evaluates to `E j - ζ * O j`. -/
@[simp, grind =]
theorem butterflyPairCircuit_eval_one {K : Type*} [Field K] (k : ℕ) (j : Fin (2 ^ k))
    (ζ : K) (E O : Fin (2 ^ k) → K) :
    (butterflyPairCircuit k j ζ).eval (Sum.elim E O) 1 = E j - ζ * O j := by
  rw [ArithmeticCircuit.eval_def]
  change (butterflyPairCircuit k j ζ).wireVal (Sum.elim E O) le_rfl
    (.gate ⟨2, Nat.lt_succ_self 2⟩) = _
  rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]
  change Sum.elim E O (.inl j) -
    (butterflyPairCircuit k j ζ).gateVal (Sum.elim E O) ⟨0, Nat.zero_lt_succ 2⟩ = _
  rw [butterflyPairCircuit_gate0]
  rfl

/-- Radix-2 butterfly combination layer of `3 * 2 ^ k` gates mapping `(E, O)` to
`E j + ω ^ j * O j` on the lower half and `E j - ω ^ j * O j` on the upper half. -/
def butterflyLayer {K : Type*} [Field K] (k : ℕ) (ω : K) :
    ArithmeticCircuit K (Fin (2 ^ k) ⊕ Fin (2 ^ k)) (Fin (2 ^ (k + 1))) :=
  (ArithmeticCircuit.finPi (2 ^ k) (fun j ↦ butterflyPairCircuit k j (ω ^ j.val))).reindexOutput
    (fun m ↦
      if hm : m.val < 2 ^ k then (⟨m.val, hm⟩, 0)
      else
        (⟨m.val - 2 ^ k, by
            have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            omega⟩,
          1))

/-- Gate count of `butterflyLayer k ω` is `3 * 2 ^ k`. -/
@[simp, grind =]
theorem butterflyLayer_size {K : Type*} [Field K] (k : ℕ) (ω : K) :
    (butterflyLayer k ω).size = 3 * 2 ^ k := by
  rw [butterflyLayer, ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.finPi_size]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Evaluation of `butterflyLayer k ω` on `(E, O)` at index `m : Fin (2 ^ (k + 1))`. -/
theorem butterflyLayer_eval {K : Type*} [Field K] (k : ℕ) (ω : K)
    (E O : Fin (2 ^ k) → K) (m : Fin (2 ^ (k + 1))) :
    (butterflyLayer k ω).eval (Sum.elim E O) m =
      if hm : m.val < 2 ^ k then
        E ⟨m.val, hm⟩ + ω ^ m.val * O ⟨m.val, hm⟩
      else
        let j : Fin (2 ^ k) :=
          ⟨m.val - 2 ^ k, by
            have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            omega⟩
        E j - ω ^ j.val * O j := by
  rw [butterflyLayer, ArithmeticCircuit.eval_reindexOutput]
  split_ifs with hm
  · rw [ArithmeticCircuit.eval_finPi]
    exact butterflyPairCircuit_eval_zero k ⟨m.val, hm⟩ (ω ^ m.val) E O
  · rw [ArithmeticCircuit.eval_finPi]
    exact butterflyPairCircuit_eval_one k _ _ E O

/-- Recursive Cooley–Tukey decimation-in-time radix-2 FFT circuit over a field `K` at twiddle
factor `ω : K`, with `2 ^ k` inputs, `2 ^ k` outputs, and `3 * k * 2 ^ (k - 1)` gates. -/
def fftRadix2 {K : Type*} [Field K] :
    (k : ℕ) → K → ArithmeticCircuit K (Fin (2 ^ k)) (Fin (2 ^ k))
  | 0, _ => ArithmeticCircuit.id K (Fin (2 ^ 0))
  | k + 1, ω =>
    let evenSub : ArithmeticCircuit K (Fin (2 ^ (k + 1))) (Fin (2 ^ k)) :=
      (fftRadix2 k (ω ^ 2)).mapInput
        (fun s : Fin (2 ^ k) ↦
          ⟨2 * s.val, by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega⟩)
    let oddSub : ArithmeticCircuit K (Fin (2 ^ (k + 1))) (Fin (2 ^ k)) :=
      (fftRadix2 k (ω ^ 2)).mapInput
        (fun s : Fin (2 ^ k) ↦
          ⟨2 * s.val + 1, by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega⟩)
    (butterflyLayer k ω).comp (evenSub.prod oddSub)

/-- Exact gate count of `fftRadix2 k ω` is `3 * k * 2 ^ (k - 1)`. -/
@[simp, grind =]
theorem fftRadix2_size {K : Type*} [Field K] (k : ℕ) (ω : K) :
    (fftRadix2 k ω).size = 3 * k * 2 ^ (k - 1) := by
  induction k generalizing ω with
  | zero => rfl
  | succ k ih =>
    change (fftRadix2 k (ω ^ 2)).size + (fftRadix2 k (ω ^ 2)).size + (butterflyLayer k ω).size = _
    rw [ih (ω ^ 2), butterflyLayer_size]
    cases k with
    | zero => simp
    | succ m =>
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      simp only [Nat.add_one_sub_one]
      rw [hpow]
      ring

/-- Upper bound `(fftRadix2 k ω).size ≤ 3 * k * 2 ^ k` on the Cooley–Tukey FFT gate count. -/
theorem fftRadix2_size_le {K : Type*} [Field K] (k : ℕ) (ω : K) :
    (fftRadix2 k ω).size ≤ 3 * k * 2 ^ k := by
  rw [fftRadix2_size]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))

private def finTwoPowSuccTo (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) → Fin (2 ^ (k + 1))
  | .inl s => ⟨2 * s.val, by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega⟩
  | .inr s => ⟨2 * s.val + 1, by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega⟩

private def finTwoPowSuccInv (k : ℕ) (r : Fin (2 ^ (k + 1))) : Fin (2 ^ k) ⊕ Fin (2 ^ k) :=
  if r.val % 2 = 0 then
    .inl ⟨r.val / 2, by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega⟩
  else
    .inr ⟨r.val / 2, by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega⟩

private def finTwoPowSuccEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun := finTwoPowSuccTo k
  invFun := finTwoPowSuccInv k
  left_inv x := by
    rcases x with s | s
    · rw [finTwoPowSuccTo, finTwoPowSuccInv]
      split_ifs with h
      · congr 1
        apply Fin.ext
        dsimp
        omega
      · dsimp at h
        omega
    · rw [finTwoPowSuccTo, finTwoPowSuccInv]
      split_ifs with h
      · dsimp at h
        omega
      · congr 1
        apply Fin.ext
        dsimp
        omega
  right_inv r := by
    rw [finTwoPowSuccInv]
    split_ifs
    · rw [finTwoPowSuccTo]
      apply Fin.ext
      dsimp
      omega
    · rw [finTwoPowSuccTo]
      apply Fin.ext
      dsimp
      omega

private theorem sum_fin_two_pow_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : Fin (2 ^ (k + 1)) → M) :
    ∑ r : Fin (2 ^ (k + 1)), f r =
      ∑ s : Fin (2 ^ k),
        f ⟨2 * s.val, by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega⟩ +
      ∑ s : Fin (2 ^ k),
        f ⟨2 * s.val + 1, by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega⟩ := by
  rw [← Fintype.sum_equiv (finTwoPowSuccEquiv k)
    (Sum.elim
      (fun s : Fin (2 ^ k) ↦ f ⟨2 * s.val, by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega⟩)
      (fun s : Fin (2 ^ k) ↦ f ⟨2 * s.val + 1, by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega⟩))
    f (fun x ↦ by rcases x with s | s <;> rfl)]
  exact Fintype.sum_sum_type _

/-- Correctness of the Cooley–Tukey radix-2 FFT circuit `fftRadix2 k ω` over an arbitrary field `K`
whenever `ω ^ (2 ^ k) = 1` and `ω ^ (2 ^ m) = -1` for `k = m + 1`. -/
theorem fftRadix2_eval {K : Type*} [Field K] {k : ℕ} {ω : K}
    (hpow : ω ^ (2 ^ k) = 1) (hhalf : ∀ m : ℕ, k = m + 1 → ω ^ (2 ^ m) = -1)
    (x : Fin (2 ^ k) → K) (m : Fin (2 ^ k)) :
    (fftRadix2 k ω).eval x m = ∑ r : Fin (2 ^ k), x r * ω ^ (r.val * m.val) := by
  induction k generalizing ω with
  | zero =>
    have hm0 : m = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hm0
    simp [fftRadix2]
  | succ k ih =>
    have hk : ω ^ (2 ^ k) = -1 := hhalf k rfl
    have hpow2 : (ω ^ 2) ^ (2 ^ k) = 1 := by
      rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) from by ring, hpow]
    have hhalf2 : ∀ m' : ℕ, k = m' + 1 → (ω ^ 2) ^ (2 ^ m') = -1 := by
      intro m' hm'
      rw [← pow_mul, show 2 * 2 ^ m' = 2 ^ (m' + 1) from by ring, ← hm', hk]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    let xEven : Fin (2 ^ k) → K := fun s ↦ x ⟨2 * s.val, by omega⟩
    let xOdd : Fin (2 ^ k) → K := fun s ↦ x ⟨2 * s.val + 1, by omega⟩
    let E : Fin (2 ^ k) → K := fun j ↦ ∑ s : Fin (2 ^ k), xEven s * (ω ^ 2) ^ (s.val * j.val)
    let O : Fin (2 ^ k) → K := fun j ↦ ∑ s : Fin (2 ^ k), xOdd s * (ω ^ 2) ^ (s.val * j.val)
    have hsub : ∀ p : Fin (2 ^ k) ⊕ Fin (2 ^ k),
        (((fftRadix2 k (ω ^ 2)).mapInput
          (fun s : Fin (2 ^ k) ↦ ⟨2 * s.val, by omega⟩)).prod
          ((fftRadix2 k (ω ^ 2)).mapInput
            (fun s : Fin (2 ^ k) ↦ ⟨2 * s.val + 1, by omega⟩))).eval x p =
          Sum.elim E O p := by
      rintro (j | j)
      · rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput]
        exact ih hpow2 hhalf2 xEven j
      · rw [ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_mapInput]
        exact ih hpow2 hhalf2 xOdd j
    change ((butterflyLayer k ω).comp _).eval x m = _
    rw [ArithmeticCircuit.eval_comp, ArithmeticCircuit.eval_congr_env _ hsub, butterflyLayer_eval]
    rw [sum_fin_two_pow_succ]
    split_ifs with hm
    · set j : Fin (2 ^ k) := ⟨m.val, hm⟩
      change E j + ω ^ j.val * O j = _
      congr 1
      · symm
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hj : j.val = m.val := rfl
        calc
          x ⟨2 * s.val, _⟩ * ω ^ ((⟨2 * s.val, _⟩ : Fin (2 ^ (k + 1))).val * m.val)
            = xEven s * ω ^ (2 * (s.val * j.val)) := by
              congr 1
              congr 1
              rw [← hj]
              ring
          _ = xEven s * (ω ^ 2) ^ (s.val * j.val) := by rw [pow_mul]
      · symm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hj : j.val = m.val := rfl
        calc
          x ⟨2 * s.val + 1, _⟩ * ω ^ ((⟨2 * s.val + 1, _⟩ : Fin (2 ^ (k + 1))).val * m.val)
            = xOdd s * ω ^ (j.val + 2 * (s.val * j.val)) := by
              congr 1
              congr 1
              rw [← hj]
              ring
          _ = ω ^ j.val * (xOdd s * (ω ^ 2) ^ (s.val * j.val)) := by
              rw [pow_add, pow_mul]
              ring
    · set j : Fin (2 ^ k) :=
        ⟨m.val - 2 ^ k, by
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega⟩
      have hm_eq : m.val = j.val + 2 ^ k := by
        dsimp [j]
        omega
      change E j - ω ^ j.val * O j = _
      rw [sub_eq_add_neg]
      congr 1
      · symm
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc
          x ⟨2 * s.val, _⟩ * ω ^ ((⟨2 * s.val, _⟩ : Fin (2 ^ (k + 1))).val * m.val)
            = xEven s * ω ^ (2 * (s.val * j.val) + 2 ^ (k + 1) * s.val) := by
              congr 1
              congr 1
              rw [hm_eq]
              ring
          _ = xEven s * (ω ^ 2) ^ (s.val * j.val) := by
              rw [pow_add, pow_mul ω 2, pow_mul ω (2 ^ (k + 1)), hpow, one_pow, mul_one]
      · symm
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc
          x ⟨2 * s.val + 1, _⟩ * ω ^ ((⟨2 * s.val + 1, _⟩ : Fin (2 ^ (k + 1))).val * m.val)
            = xOdd s * ω ^ (j.val + 2 * (s.val * j.val) + 2 ^ k + 2 ^ (k + 1) * s.val) := by
              congr 1
              congr 1
              rw [hm_eq]
              ring
          _ = -(ω ^ j.val * (xOdd s * (ω ^ 2) ^ (s.val * j.val))) := by
              rw [pow_add, pow_add, pow_add, pow_mul ω 2, pow_mul ω (2 ^ (k + 1)),
                hk, hpow, one_pow]
              ring

/-- Forward radix-2 FFT evaluation identity over `ℂ` at `stdRootOfUnity (2 ^ k)`. -/
theorem fftRadix2_eval_std (k : ℕ) (x : Fin (2 ^ k) → ℂ) (m : Fin (2 ^ k)) :
    (fftRadix2 k (stdRootOfUnity (2 ^ k))).eval x m =
      ∑ r : Fin (2 ^ k), x r * (stdRootOfUnity (2 ^ k)) ^ (r.val * m.val) :=
  fftRadix2_eval (stdRootOfUnity_two_pow_self k)
    (fun m' hm' ↦ hm' ▸ stdRootOfUnity_two_pow_half m') x m

/-- Inverse-twiddle radix-2 FFT evaluation identity over `ℂ` at `invRootOfUnity (2 ^ k)`. -/
theorem fftRadix2_eval_inv (k : ℕ) (x : Fin (2 ^ k) → ℂ) (m : Fin (2 ^ k)) :
    (fftRadix2 k (invRootOfUnity (2 ^ k))).eval x m =
      ∑ r : Fin (2 ^ k), x r * (invRootOfUnity (2 ^ k)) ^ (r.val * m.val) :=
  fftRadix2_eval (invRootOfUnity_two_pow_self k)
    (fun m' hm' ↦ hm' ▸ invRootOfUnity_two_pow_half m') x m

/-- `N`-gate circuit scaling every coordinate of a length-`N` vector by scalar `c`. -/
def scaleVecCircuit {K : Type*} (N : ℕ) (c : K) :
    ArithmeticCircuit K (Fin N) (Fin N) :=
  (ArithmeticCircuit.finPi N (fun i : Fin N ↦
    { size := 1
      gates := fun _ ↦ ⟨.mul, .const c, .input i⟩
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_succ 0⟩ })).reindexOutput
    (fun i : Fin N ↦ (i, ()))

/-- Gate count of `scaleVecCircuit N c` is `N`. -/
@[simp, grind =]
theorem scaleVecCircuit_size {K : Type*} (N : ℕ) (c : K) :
    (scaleVecCircuit N c).size = N := by
  rw [scaleVecCircuit, ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.finPi_size]
  change ∑ _ : Fin N, 1 = N
  simp

/-- Evaluation of `scaleVecCircuit N c` scales each coordinate by `c`. -/
@[simp, grind =]
theorem scaleVecCircuit_eval {K : Type*} [Field K] (N : ℕ) (c : K) (x : Fin N → K) (i : Fin N) :
    (scaleVecCircuit N c).eval x i = c * x i := by
  rw [scaleVecCircuit, ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_finPi,
    ArithmeticCircuit.eval_def]
  rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]
  rfl

/-- Inverse radix-2 FFT circuit of size `3 * k * 2 ^ (k - 1) + 2 ^ k ≤ (3 * k + 1) * 2 ^ k`
computing `(2 ^ k)⁻¹ * ∑ m, X m * (invRootOfUnity (2 ^ k)) ^ (m * r)`. -/
noncomputable def ifftRadix2 (k : ℕ) : ArithmeticCircuit ℂ (Fin (2 ^ k)) (Fin (2 ^ k)) :=
  (scaleVecCircuit (2 ^ k) (2 ^ k : ℂ)⁻¹).comp (fftRadix2 k (invRootOfUnity (2 ^ k)))

/-- Exact gate count of `ifftRadix2 k` is `3 * k * 2 ^ (k - 1) + 2 ^ k`. -/
theorem ifftRadix2_size_eq (k : ℕ) :
    (ifftRadix2 k).size = 3 * k * 2 ^ (k - 1) + 2 ^ k := by
  rw [ifftRadix2, ArithmeticCircuit.comp_size, fftRadix2_size, scaleVecCircuit_size]

/-- Upper bound `(ifftRadix2 k).size ≤ (3 * k + 1) * 2 ^ k` on the inverse FFT gate count. -/
theorem ifftRadix2_size (k : ℕ) :
    (ifftRadix2 k).size ≤ (3 * k + 1) * 2 ^ k := by
  rw [ifftRadix2_size_eq, add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))) _

/-- Evaluation formula for `ifftRadix2 k`. -/
theorem ifftRadix2_eval (k : ℕ) (X : Fin (2 ^ k) → ℂ) (r : Fin (2 ^ k)) :
    (ifftRadix2 k).eval X r =
      (2 ^ k : ℂ)⁻¹ * ∑ m : Fin (2 ^ k), X m * (invRootOfUnity (2 ^ k)) ^ (m.val * r.val) := by
  rw [ifftRadix2, ArithmeticCircuit.eval_comp, scaleVecCircuit_eval, fftRadix2_eval_inv]

/-- Left-inverse property of `ifftRadix2 k` on `fftRadix2 k (stdRootOfUnity (2 ^ k))`. -/
theorem ifftRadix2_fftRadix2 (k : ℕ) (x : Fin (2 ^ k) → ℂ) (r : Fin (2 ^ k)) :
    (ifftRadix2 k).eval ((fftRadix2 k (stdRootOfUnity (2 ^ k))).eval x) r = x r := by
  rw [ifftRadix2_eval]
  simp_rw [fftRadix2_eval_std, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin (2 ^ k),
      (∑ m : Fin (2 ^ k),
        x s * (stdRootOfUnity (2 ^ k)) ^ (s.val * m.val) *
          (invRootOfUnity (2 ^ k)) ^ (m.val * r.val)) =
        if s = r then x r * (2 ^ k : ℂ) else 0 := by
    intro s
    have hmul :
        (∑ m : Fin (2 ^ k),
          x s * (stdRootOfUnity (2 ^ k)) ^ (s.val * m.val) *
            (invRootOfUnity (2 ^ k)) ^ (m.val * r.val)) =
          x s * ∑ m : Fin (2 ^ k),
            (stdRootOfUnity (2 ^ k)) ^ (s.val * m.val) *
              (invRootOfUnity (2 ^ k)) ^ (m.val * r.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hmul, sum_stdRootOfUnity_mul_invRootOfUnity]
    split_ifs with h
    · subst h; rfl
    · ring
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp

/-- Right-inverse property of `ifftRadix2 k` on `fftRadix2 k (stdRootOfUnity (2 ^ k))`. -/
theorem fftRadix2_ifftRadix2 (k : ℕ) (X : Fin (2 ^ k) → ℂ) (m : Fin (2 ^ k)) :
    (fftRadix2 k (stdRootOfUnity (2 ^ k))).eval ((ifftRadix2 k).eval X) m = X m := by
  rw [fftRadix2_eval_std]
  simp_rw [ifftRadix2_eval, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin (2 ^ k),
      (∑ r : Fin (2 ^ k),
        (2 ^ k : ℂ)⁻¹ * (X s * (invRootOfUnity (2 ^ k)) ^ (s.val * r.val)) *
          (stdRootOfUnity (2 ^ k)) ^ (r.val * m.val)) =
        if m = s then X m else 0 := by
    intro s
    have hne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (by norm_num)
    have hmul :
        (∑ r : Fin (2 ^ k),
          (2 ^ k : ℂ)⁻¹ * (X s * (invRootOfUnity (2 ^ k)) ^ (s.val * r.val)) *
            (stdRootOfUnity (2 ^ k)) ^ (r.val * m.val)) =
          (2 ^ k : ℂ)⁻¹ * X s * ∑ r : Fin (2 ^ k),
            (stdRootOfUnity (2 ^ k)) ^ (m.val * r.val) *
              (invRootOfUnity (2 ^ k)) ^ (r.val * s.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm s.val r.val, mul_comm r.val m.val]
      ring
    rw [hmul, sum_stdRootOfUnity_mul_invRootOfUnity]
    split_ifs with h
    · subst h
      field_simp
    · ring
  simp_rw [hterm]
  simp

/-! ### Cyclic Convolution Circuits -/

/-- `N`-gate circuit computing the pointwise Hadamard product of two length-`N` complex vectors. -/
def pointwiseMulCircuit (N : ℕ) : ArithmeticCircuit ℂ (Fin N ⊕ Fin N) (Fin N) :=
  (ArithmeticCircuit.finPi N (fun m : Fin N ↦
    { size := 1
      gates := fun _ ↦ ⟨.mul, .input (.inl m), .input (.inr m)⟩
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_succ 0⟩ })).reindexOutput
    (fun m : Fin N ↦ (m, ()))

/-- Gate count of `pointwiseMulCircuit N` is `N`. -/
@[simp, grind =]
theorem pointwiseMulCircuit_size (N : ℕ) :
    (pointwiseMulCircuit N).size = N := by
  rw [pointwiseMulCircuit, ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.finPi_size]
  change ∑ _ : Fin N, 1 = N
  simp

/-- Evaluation of `pointwiseMulCircuit N` multiplies matching coordinates. -/
@[simp, grind =]
theorem pointwiseMulCircuit_eval (N : ℕ) (a b : Fin N → ℂ) (m : Fin N) :
    (pointwiseMulCircuit N).eval (Sum.elim a b) m = a m * b m := by
  rw [pointwiseMulCircuit, ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_finPi,
    ArithmeticCircuit.eval_def]
  rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]
  rfl

/-- Precomputed-factor length-`2 ^ k` cyclic convolution circuit taking `(a, bHat)` where `bHat` is
the forward FFT of `b`, running `fftRadix2 k` on `a`, `2 ^ k` pointwise multiplications, and
`ifftRadix2 k` (total gate count `≤ (6 * k + 2) * 2 ^ k`). -/
noncomputable def cyclicConvWithHatCircuit (k : ℕ) :
    ArithmeticCircuit ℂ (Fin (2 ^ k) ⊕ Fin (2 ^ k)) (Fin (2 ^ k)) :=
  let lhsFFT := (fftRadix2 k (stdRootOfUnity (2 ^ k))).mapInput
    (Sum.inl : Fin (2 ^ k) → Fin (2 ^ k) ⊕ Fin (2 ^ k))
  let rhsId := (ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput
    (Sum.inr : Fin (2 ^ k) → Fin (2 ^ k) ⊕ Fin (2 ^ k))
  (ifftRadix2 k).comp ((pointwiseMulCircuit (2 ^ k)).comp (lhsFFT.prod rhsId))

/-- Upper bound `(cyclicConvWithHatCircuit k).size ≤ (6 * k + 2) * 2 ^ k` on the gate count of
`cyclicConvWithHatCircuit k`. -/
theorem cyclicConvWithHatCircuit_size (k : ℕ) :
    (cyclicConvWithHatCircuit k).size ≤ (6 * k + 2) * 2 ^ k := by
  rw [cyclicConvWithHatCircuit, ArithmeticCircuit.comp_size, ArithmeticCircuit.comp_size,
    ArithmeticCircuit.prod_size, ArithmeticCircuit.mapInput_size, ArithmeticCircuit.mapInput_size,
    ArithmeticCircuit.id_size, add_zero, pointwiseMulCircuit_size]
  have h1 : (fftRadix2 k (stdRootOfUnity (2 ^ k))).size ≤ 3 * k * 2 ^ k :=
    fftRadix2_size_le k _
  have h2 : (ifftRadix2 k).size ≤ (3 * k + 1) * 2 ^ k := ifftRadix2_size k
  calc
    (fftRadix2 k (stdRootOfUnity (2 ^ k))).size + 2 ^ k + (ifftRadix2 k).size
      ≤ 3 * k * 2 ^ k + 2 ^ k + (3 * k + 1) * 2 ^ k := by omega
    _ = (6 * k + 2) * 2 ^ k := by ring

private theorem mod_add_sub_eq_iff (N u v r : ℕ) (hu : u < N) (hv : v < N) (hr : r < N) :
    (u + v) % N = r ↔ v = (r + N - u) % N := by
  by_cases hur : u ≤ r
  · have h1 : (r + N - u) % N = r - u := by
      rw [show r + N - u = (r - u) + N from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    constructor
    · intro hmod
      by_cases huv : u + v < N
      · rw [Nat.mod_eq_of_lt huv] at hmod
        omega
      · have h2 : (u + v) % N = u + v - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hmod
        omega
    · rintro rfl
      rw [show u + (r - u) = r from by omega, Nat.mod_eq_of_lt hr]
  · have h1 : (r + N - u) % N = r + N - u := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    constructor
    · intro hmod
      by_cases huv : u + v < N
      · rw [Nat.mod_eq_of_lt huv] at hmod
        omega
      · have h2 : (u + v) % N = u + v - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hmod
        omega
    · rintro rfl
      rw [show u + (r + N - u) = r + N from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Evaluation of `cyclicConvWithHatCircuit k` on `(a, fftRadix2 k (stdRootOfUnity (2 ^ k)) b)`
computes the length-`2 ^ k` cyclic convolution of `a` and `b`. -/
theorem cyclicConvWithHatCircuit_eval (k : ℕ) (a b : Fin (2 ^ k) → ℂ) (r : Fin (2 ^ k)) :
    (cyclicConvWithHatCircuit k).eval
        (Sum.elim a ((fftRadix2 k (stdRootOfUnity (2 ^ k))).eval b)) r =
      ∑ i : Fin (2 ^ k), a i * b ⟨(r.val + 2 ^ k - i.val) % 2 ^ k,
        Nat.mod_lt _ (Nat.two_pow_pos k)⟩ := by
  let env : Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℂ :=
    Sum.elim a ((fftRadix2 k (stdRootOfUnity (2 ^ k))).eval b)
  have hmid : ∀ m : Fin (2 ^ k),
      ((pointwiseMulCircuit (2 ^ k)).comp
        (((fftRadix2 k (stdRootOfUnity (2 ^ k))).mapInput Sum.inl).prod
          ((ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput Sum.inr))).eval env m =
        (fftRadix2 k (stdRootOfUnity (2 ^ k))).eval a m *
          (fftRadix2 k (stdRootOfUnity (2 ^ k))).eval b m := by
    intro m
    rw [ArithmeticCircuit.eval_comp]
    have hpair :
        (((fftRadix2 k (stdRootOfUnity (2 ^ k))).mapInput Sum.inl).prod
          ((ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput Sum.inr)).eval env =
          Sum.elim ((fftRadix2 k (stdRootOfUnity (2 ^ k))).eval a)
            ((fftRadix2 k (stdRootOfUnity (2 ^ k))).eval b) := by
      ext (j | j)
      · rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput]
        rfl
      · rw [ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_mapInput,
          ArithmeticCircuit.eval_id]
        rfl
    rw [hpair, pointwiseMulCircuit_eval]
  change ((ifftRadix2 k).comp _).eval env r = _
  rw [ArithmeticCircuit.eval_comp, ArithmeticCircuit.eval_congr_env _ hmid, ifftRadix2_eval]
  simp_rw [fftRadix2_eval_std]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ m : Fin (2 ^ k), ∑ x : Fin (2 ^ k), ∑ y : Fin (2 ^ k),
        (2 ^ k : ℂ)⁻¹ * (a x * (stdRootOfUnity (2 ^ k)) ^ (x.val * m.val) *
          (b y * (stdRootOfUnity (2 ^ k)) ^ (y.val * m.val)) *
          (invRootOfUnity (2 ^ k)) ^ (m.val * r.val))) =
        ∑ x : Fin (2 ^ k), ∑ y : Fin (2 ^ k),
          (2 ^ k : ℂ)⁻¹ * (a x * b y) *
            ∑ m : Fin (2 ^ k),
              (stdRootOfUnity (2 ^ k)) ^ (x.val * m.val) *
                (stdRootOfUnity (2 ^ k)) ^ (y.val * m.val) *
                (invRootOfUnity (2 ^ k)) ^ (m.val * r.val) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set j₀ : Fin (2 ^ k) := ⟨(r.val + 2 ^ k - i.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  have hne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (by norm_num)
  have hinner : ∀ j : Fin (2 ^ k),
      (2 ^ k : ℂ)⁻¹ * (a i * b j) *
        (∑ m : Fin (2 ^ k),
          (stdRootOfUnity (2 ^ k)) ^ (i.val * m.val) *
            (stdRootOfUnity (2 ^ k)) ^ (j.val * m.val) *
            (invRootOfUnity (2 ^ k)) ^ (m.val * r.val)) =
        if j = j₀ then a i * b j else 0 := by
    intro j
    rw [sum_stdRootOfUnity_conv_orthog]
    have hiff : (i.val + j.val) % 2 ^ k = r.val ↔ j = j₀ := by
      rw [Fin.ext_iff]
      exact mod_add_sub_eq_iff (2 ^ k) i.val j.val r.val i.isLt j.isLt r.isLt
    simp_rw [hiff]
    split_ifs with h
    · field_simp
    · ring
  simp_rw [hinner]
  simp

/-- Length-`2 ^ k` cyclic convolution circuit over `ℂ` of gate count `≤ (9 * k + 2) * 2 ^ k`. -/
noncomputable def cyclicConvCircuit (k : ℕ) :
    ArithmeticCircuit ℂ (Fin (2 ^ k) ⊕ Fin (2 ^ k)) (Fin (2 ^ k)) :=
  let lhsId := (ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput
    (Sum.inl : Fin (2 ^ k) → Fin (2 ^ k) ⊕ Fin (2 ^ k))
  let rhsFFT := (fftRadix2 k (stdRootOfUnity (2 ^ k))).mapInput
    (Sum.inr : Fin (2 ^ k) → Fin (2 ^ k) ⊕ Fin (2 ^ k))
  (cyclicConvWithHatCircuit k).comp (lhsId.prod rhsFFT)

/-- Upper bound `(cyclicConvCircuit k).size ≤ (9 * k + 2) * 2 ^ k` on the cyclic convolution
circuit size. -/
theorem cyclicConvCircuit_size (k : ℕ) :
    (cyclicConvCircuit k).size ≤ (9 * k + 2) * 2 ^ k := by
  rw [cyclicConvCircuit, ArithmeticCircuit.comp_size, ArithmeticCircuit.prod_size,
    ArithmeticCircuit.mapInput_size, ArithmeticCircuit.mapInput_size, ArithmeticCircuit.id_size,
    zero_add]
  have h1 : (fftRadix2 k (stdRootOfUnity (2 ^ k))).size ≤ 3 * k * 2 ^ k :=
    fftRadix2_size_le k _
  have h2 : (cyclicConvWithHatCircuit k).size ≤ (6 * k + 2) * 2 ^ k :=
    cyclicConvWithHatCircuit_size k
  calc
    (fftRadix2 k (stdRootOfUnity (2 ^ k))).size + (cyclicConvWithHatCircuit k).size
      ≤ 3 * k * 2 ^ k + (6 * k + 2) * 2 ^ k := Nat.add_le_add h1 h2
    _ = (9 * k + 2) * 2 ^ k := by ring

/-- Evaluation of `cyclicConvCircuit k` on `(a, b)` computes length-`2 ^ k` cyclic convolution. -/
theorem cyclicConvCircuit_eval (k : ℕ) (a b : Fin (2 ^ k) → ℂ) (r : Fin (2 ^ k)) :
    (cyclicConvCircuit k).eval (Sum.elim a b) r =
      ∑ i : Fin (2 ^ k), a i * b ⟨(r.val + 2 ^ k - i.val) % 2 ^ k,
        Nat.mod_lt _ (Nat.two_pow_pos k)⟩ := by
  rw [cyclicConvCircuit, ArithmeticCircuit.eval_comp]
  have hprep :
      (((ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput Sum.inl).prod
        ((fftRadix2 k (stdRootOfUnity (2 ^ k))).mapInput Sum.inr)).eval (Sum.elim a b) =
        Sum.elim a ((fftRadix2 k (stdRootOfUnity (2 ^ k))).eval b) := by
    ext (j | j)
    · rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput,
        ArithmeticCircuit.eval_id]
      rfl
    · rw [ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_mapInput]
      rfl
  rw [hprep]
  exact cyclicConvWithHatCircuit_eval k a b r

/-! ### Zero-Padded Degree-n Polynomial Multiplication and O(n log n) Bounds -/

/-- Radix-2 transform order `Nat.clog 2 (2 * n + 2)` for zero-padded degree-`n` polynomial
multiplication. -/
def fftPolyMulOrder (n : ℕ) : ℕ :=
  Nat.clog 2 (2 * n + 2)

/-- Lower bound `2 * n + 1 < 2 ^ fftPolyMulOrder n` ensuring zero wrap-around aliasing. -/
theorem lt_two_pow_fftPolyMulOrder (n : ℕ) :
    2 * n + 1 < 2 ^ fftPolyMulOrder n := by
  have hle : 2 * n + 2 ≤ 2 ^ Nat.clog 2 (2 * n + 2) := Nat.le_pow_clog (by norm_num) (2 * n + 2)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle

/-- Strict upper bound `2 ^ fftPolyMulOrder n < 4 * (n + 1)` on the transform length. -/
theorem two_pow_fftPolyMulOrder_lt (n : ℕ) :
    2 ^ fftPolyMulOrder n < 4 * (n + 1) := by
  have hkpos : 0 < fftPolyMulOrder n := by
    rw [fftPolyMulOrder]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2 ^ (fftPolyMulOrder n - 1) < 2 * n + 2 := by
    by_contra hle
    push Not at hle
    have hclog : fftPolyMulOrder n ≤ fftPolyMulOrder n - 1 :=
      Nat.clog_le_of_le_pow hle
    omega
  have hpow : 2 ^ fftPolyMulOrder n = 2 * 2 ^ (fftPolyMulOrder n - 1) := by
    conv_lhs => rw [show fftPolyMulOrder n = (fftPolyMulOrder n - 1) + 1 from by omega]
    ring
  omega

/-- Zero-gate rewiring circuit padding a length-`n + 1` complex vector with `0`s to length `N`. -/
def zeroPadCircuit (n N : ℕ) : ArithmeticCircuit ℂ (Fin (n + 1)) (Fin N) :=
  ArithmeticCircuit.wireMap ℂ (Fin (n + 1)) (Fin N)
    (fun u ↦ if hu : u.val < n + 1 then .inr ⟨u.val, hu⟩ else .inl 0)

/-- Gate count of `zeroPadCircuit n N` is `0`. -/
@[simp, grind =]
theorem zeroPadCircuit_size (n N : ℕ) :
    (zeroPadCircuit n N).size = 0 :=
  rfl

/-- Evaluation of `zeroPadCircuit n N` preserves indices `< n + 1` and pads with `0` beyond. -/
@[simp, grind =]
theorem zeroPadCircuit_eval (n N : ℕ) (a : Fin (n + 1) → ℂ) (u : Fin N) :
    (zeroPadCircuit n N).eval a u = if hu : u.val < n + 1 then a ⟨u.val, hu⟩ else 0 := by
  rw [zeroPadCircuit, ArithmeticCircuit.eval_wireMap]
  split_ifs <;> rfl

/-- Zero-gate rewiring circuit truncating a length-`N` complex vector to its first `M ≤ N`
entries. -/
def truncCircuit (N M : ℕ) (hMN : M ≤ N) : ArithmeticCircuit ℂ (Fin N) (Fin M) :=
  ArithmeticCircuit.wireMap ℂ (Fin N) (Fin M) (fun r ↦ .inr ⟨r.val, lt_of_lt_of_le r.isLt hMN⟩)

/-- Gate count of `truncCircuit N M hMN` is `0`. -/
@[simp, grind =]
theorem truncCircuit_size (N M : ℕ) (hMN : M ≤ N) :
    (truncCircuit N M hMN).size = 0 :=
  rfl

/-- Evaluation of `truncCircuit N M hMN` extracts the prefix coordinate `⟨r.val, _⟩`. -/
@[simp, grind =]
theorem truncCircuit_eval (N M : ℕ) (hMN : M ≤ N) (x : Fin N → ℂ) (r : Fin M) :
    (truncCircuit N M hMN).eval x r = x ⟨r.val, lt_of_lt_of_le r.isLt hMN⟩ :=
  rfl

/-- Complex degree-`n` polynomial multiplication circuit via zero-padded length-`2 ^ k`
(`k = fftPolyMulOrder n`) radix-2 cyclic convolution. -/
noncomputable def polyMulComplexCircuit (n : ℕ) :
    ArithmeticCircuit ℂ (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (2 * n + 1)) :=
  let k := fftPolyMulOrder n
  let padL := (zeroPadCircuit n (2 ^ k)).mapInput
    (Sum.inl : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1))
  let padR := (zeroPadCircuit n (2 ^ k)).mapInput
    (Sum.inr : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1))
  let trunc := truncCircuit (2 ^ k) (2 * n + 1) (le_of_lt (lt_two_pow_fftPolyMulOrder n))
  trunc.comp ((cyclicConvCircuit k).comp (padL.prod padR))

/-- Upper bound `(polyMulComplexCircuit n).size ≤ 11 * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n`
on the complex polynomial multiplication circuit size. -/
theorem polyMulComplexCircuit_size_le (n : ℕ) :
    (polyMulComplexCircuit n).size ≤ 11 * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n := by
  rw [polyMulComplexCircuit, ArithmeticCircuit.comp_size, ArithmeticCircuit.comp_size,
    ArithmeticCircuit.prod_size, ArithmeticCircuit.mapInput_size, ArithmeticCircuit.mapInput_size,
    zeroPadCircuit_size, truncCircuit_size, zero_add, zero_add, add_zero]
  set k := fftPolyMulOrder n
  have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
  have hconv : (cyclicConvCircuit k).size ≤ (9 * k + 2) * 2 ^ k := cyclicConvCircuit_size k
  have hmul : (9 * k + 2) * 2 ^ k ≤ 11 * k * 2 ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans hconv hmul

private theorem zeroPad_cyclicConv_eq_range_sum {K : Type*} [CommRing K]
    (n N : ℕ) (h2nN : 2 * n + 1 < N) (a b : Fin (n + 1) → K) (r : Fin (2 * n + 1)) :
    (∑ u : Fin N,
      (if hu : u.val < n + 1 then a ⟨u.val, hu⟩ else 0) *
      (if hv : ((r.val + N - u.val) % N) < n + 1 then
        b ⟨(r.val + N - u.val) % N, hv⟩ else 0)) =
      ∑ i ∈ Finset.range (r.val + 1),
        (if hi : i ≤ n then a ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r.val - i ≤ n then b ⟨r.val - i, Nat.lt_succ_of_le hj⟩ else 0) := by
  have hrN : r.val + 1 ≤ N := by omega
  have hterm : ∀ u : Fin N,
      (if hu : u.val < n + 1 then a ⟨u.val, hu⟩ else 0) *
      (if hv : ((r.val + N - u.val) % N) < n + 1 then
        b ⟨(r.val + N - u.val) % N, hv⟩ else 0) =
      if u.val < r.val + 1 then
        (if hi : u.val ≤ n then a ⟨u.val, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r.val - u.val ≤ n then b ⟨r.val - u.val, Nat.lt_succ_of_le hj⟩ else 0)
      else 0 := by
    intro u
    by_cases hur : u.val < r.val + 1
    · have hmod : (r.val + N - u.val) % N = r.val - u.val := by
        rw [show r.val + N - u.val = (r.val - u.val) + N from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp_rw [hmod]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hur h))]
      have hmod : (r.val + N - u.val) % N = r.val + N - u.val :=
        Nat.mod_eq_of_lt (by omega)
      simp_rw [hmod]
      by_cases hun : u.val < n + 1
      · have hnot : ¬ (r.val + N - u.val < n + 1) := by omega
        rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), mul_zero]
      · rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hun h)), zero_mul]
  simp_rw [hterm]
  have huniv :
      (∑ u : Fin N,
        if u.val < r.val + 1 then
          (if hi : u.val ≤ n then a ⟨u.val, Nat.lt_succ_of_le hi⟩ else 0) *
          (if hj : r.val - u.val ≤ n then b ⟨r.val - u.val, Nat.lt_succ_of_le hj⟩ else 0)
        else 0) =
      ∑ u ∈ Finset.range N,
        if u < r.val + 1 then
          (if hi : u ≤ n then a ⟨u, Nat.lt_succ_of_le hi⟩ else 0) *
          (if hj : r.val - u ≤ n then b ⟨r.val - u, Nat.lt_succ_of_le hj⟩ else 0)
        else 0 :=
    Fin.sum_univ_eq_sum_range
      (fun u ↦ if u < r.val + 1 then
        (if hi : u ≤ n then a ⟨u, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r.val - u ≤ n then b ⟨r.val - u, Nat.lt_succ_of_le hj⟩ else 0)
      else 0) N
  rw [huniv, ← Finset.sum_range_add_sum_Ico _ hrN]
  have h1 :
      (∑ u ∈ Finset.range (r.val + 1),
        if u < r.val + 1 then
          (if hi : u ≤ n then a ⟨u, Nat.lt_succ_of_le hi⟩ else 0) *
          (if hj : r.val - u ≤ n then b ⟨r.val - u, Nat.lt_succ_of_le hj⟩ else 0)
        else 0) =
      ∑ i ∈ Finset.range (r.val + 1),
        (if hi : i ≤ n then a ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r.val - i ≤ n then b ⟨r.val - i, Nat.lt_succ_of_le hj⟩ else 0) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.mp hu)))]
  have h2 :
      (∑ u ∈ Finset.Ico (r.val + 1) N,
        if u < r.val + 1 then
          (if hi : u ≤ n then a ⟨u, Nat.lt_succ_of_le hi⟩ else 0) *
          (if hj : r.val - u ≤ n then b ⟨r.val - u, Nat.lt_succ_of_le hj⟩ else 0)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hge : r.val + 1 ≤ u := (Finset.mem_Ico.mp hu).1
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [h1, h2, add_zero]

private theorem poly_mul_coeff_eq_range_sum {K : Type*} [CommRing K]
    (n : ℕ) (a b : Fin (n + 1) → K) (m : ℕ) :
    ((∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ i.val) *
      (∑ j : Fin (n + 1), Polynomial.C (b j) * Polynomial.X ^ j.val)).coeff m =
      ∑ i ∈ Finset.range (m + 1),
        (if hi : i ≤ n then a ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : m - i ≤ n then b ⟨m - i, Nat.lt_succ_of_le hj⟩ else 0) := by
  have hcoeff : ∀ (c : Fin (n + 1) → K) (k : ℕ),
      (∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ i.val).coeff k =
        if hk : k ≤ n then c ⟨k, Nat.lt_succ_of_le hk⟩ else 0 := by
    intro c k
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ n
    · have hite : ∀ i : Fin (n + 1),
          (if k = i.val then c i else 0) =
            if i = ⟨k, Nat.lt_succ_of_le hk⟩ then c i else 0 := by
        intro i
        congr 1
        exact propext ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (Fin.ext_iff.mp h).symm⟩
      simp_rw [hite]
      simp [hk]
    · rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hk h))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right_iff]
      intro h
      exact False.elim (hk (h ▸ Nat.lt_succ_iff.mp i.isLt))
  let P : Polynomial K := ∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ i.val
  let Q : Polynomial K := ∑ j : Fin (n + 1), Polynomial.C (b j) * Polynomial.X ^ j.val
  change (P * Q).coeff m = _
  rw [Polynomial.coeff_mul]
  trans ∑ i ∈ Finset.range (m + 1), P.coeff i * Q.coeff (m - i)
  · exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * Q.coeff j) m
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff a i, hcoeff b (m - i)]

/-- Evaluation of `polyMulComplexCircuit n` as an explicit convolution sum over
`Finset.range (r.val + 1)`. -/
theorem polyMulComplexCircuit_eval_eq_sum (n : ℕ) (a b : Fin (n + 1) → ℂ)
    (r : Fin (2 * n + 1)) :
    (polyMulComplexCircuit n).eval (Sum.elim a b) r =
      ∑ i ∈ Finset.range (r.val + 1),
        (if hi : i ≤ n then a ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r.val - i ≤ n then b ⟨r.val - i, Nat.lt_succ_of_le hj⟩ else 0) := by
  set k := fftPolyMulOrder n
  rw [polyMulComplexCircuit, ArithmeticCircuit.eval_comp, truncCircuit_eval,
    ArithmeticCircuit.eval_comp]
  have hpad :
      (((zeroPadCircuit n (2 ^ k)).mapInput Sum.inl).prod
        ((zeroPadCircuit n (2 ^ k)).mapInput Sum.inr)).eval (Sum.elim a b) =
        Sum.elim ((zeroPadCircuit n (2 ^ k)).eval a) ((zeroPadCircuit n (2 ^ k)).eval b) := by
    ext (u | u)
    · rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput]
      rfl
    · rw [ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_mapInput]
      rfl
  rw [hpad, cyclicConvCircuit_eval]
  simp_rw [zeroPadCircuit_eval]
  exact zeroPad_cyclicConv_eq_range_sum n (2 ^ k) (lt_two_pow_fftPolyMulOrder n) a b r

/-- Evaluation of `polyMulComplexCircuit n` equals the `r`-th coefficient of the product of the
two degree-`n` polynomials over `ℂ`. -/
theorem polyMulComplexCircuit_eval (n : ℕ) (a b : Fin (n + 1) → ℂ) (r : Fin (2 * n + 1)) :
    (polyMulComplexCircuit n).eval (Sum.elim a b) r =
      ((∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ i.val) *
        (∑ j : Fin (n + 1), Polynomial.C (b j) * Polynomial.X ^ j.val)).coeff r.val := by
  rw [polyMulComplexCircuit_eval_eq_sum, poly_mul_coeff_eq_range_sum]

/-- Real degree-`n` polynomial multiplication circuit obtained via unconditional complex-to-real
compilation `(polyMulComplexCircuit n).toReal`. -/
noncomputable def polyMulRealCircuit (n : ℕ) :
    ArithmeticCircuit ℝ (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (2 * n + 1)) :=
  (polyMulComplexCircuit n).toReal

/-- Unfolding equation for `polyMulRealCircuit`. -/
theorem polyMulRealCircuit_def (n : ℕ) :
    polyMulRealCircuit n = (polyMulComplexCircuit n).toReal :=
  rfl

/-- Upper bound `(polyMulRealCircuit n).size ≤ 121 * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n`
on the real polynomial multiplication circuit size. -/
theorem polyMulRealCircuit_size_le (n : ℕ) :
    (polyMulRealCircuit n).size ≤ 121 * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n := by
  rw [polyMulRealCircuit_def, ArithmeticCircuit.toReal_size]
  have h := Nat.mul_le_mul_left 11 (polyMulComplexCircuit_size_le n)
  calc
    11 * (polyMulComplexCircuit n).size
      ≤ 11 * (11 * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n) := h
    _ = 121 * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n := by ring

/-- Evaluation of `polyMulRealCircuit n` as an explicit convolution sum over
`Finset.range (r.val + 1)`. -/
theorem polyMulRealCircuit_eval_eq_sum (n : ℕ) (a b : Fin (n + 1) → ℝ)
    (r : Fin (2 * n + 1)) :
    (polyMulRealCircuit n).eval (Sum.elim a b) r =
      ∑ i ∈ Finset.range (r.val + 1),
        (if hi : i ≤ n then a ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r.val - i ≤ n then b ⟨r.val - i, Nat.lt_succ_of_le hj⟩ else 0) := by
  rw [polyMulRealCircuit_def, ArithmeticCircuit.eval_toReal]
  let aC : Fin (n + 1) → ℂ := fun i ↦ (a i : ℂ)
  let bC : Fin (n + 1) → ℂ := fun j ↦ (b j : ℂ)
  have henv :
      (fun x : Fin (n + 1) ⊕ Fin (n + 1) ↦ ((Sum.elim a b x : ℝ) : ℂ)) = Sum.elim aC bC := by
    ext x
    rcases x with i | j <;> rfl
  rw [ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun henv x),
    polyMulComplexCircuit_eval_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ≤ n <;> by_cases hj : r.val - i ≤ n <;> simp [hi, hj, aC, bC]

/-- Exact zero-aliasing evaluation of `polyMulRealCircuit n`: for any real degree-`n` coefficient
vectors `a, b : Fin (n + 1) → ℝ`, the `r`-th output equals the `r`-th coefficient of the exact
polynomial product over `ℝ`. -/
theorem polyMulRealCircuit_eval (n : ℕ) (a b : Fin (n + 1) → ℝ) (r : Fin (2 * n + 1)) :
    (polyMulRealCircuit n).eval (Sum.elim a b) r =
      ((∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ i.val) *
        (∑ j : Fin (n + 1), Polynomial.C (b j) * Polynomial.X ^ j.val)).coeff r.val := by
  rw [polyMulRealCircuit_eval_eq_sum, poly_mul_coeff_eq_range_sum]

/-- Explicit `O((n + 2) log (n + 2))` circuit size bound valid for all `n : ℕ`. -/
theorem polyMulRealCircuit_size_bound_all :
    ∃ C > 0, ∀ n : ℕ,
      ((polyMulRealCircuit n).size : ℝ) ≤ C * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1452 / Real.log 2, by positivity, fun n ↦ ?_⟩
  set k := fftPolyMulOrder n
  have hsize_nat : (polyMulRealCircuit n).size ≤ 121 * k * 2 ^ k := polyMulRealCircuit_size_le n
  have hsize_real : ((polyMulRealCircuit n).size : ℝ) ≤ 121 * (k : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast hsize_nat
  have h2pow_nat : 2 ^ k < 4 * (n + 2) :=
    lt_of_lt_of_le (two_pow_fftPolyMulOrder_lt n) (by omega)
  have h2pow_real : (2 : ℝ) ^ k ≤ 4 * ((n : ℝ) + 2) := by
    exact_mod_cast le_of_lt h2pow_nat
  have hlog_pow : (k : ℝ) * Real.log 2 ≤ 3 * Real.log ((n : ℝ) + 2) := by
    have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log (4 * ((n : ℝ) + 2)) :=
      Real.log_le_log (by positivity) h2pow_real
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 from by norm_num, Real.log_pow]
      norm_num
    have hlog_le : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hk_real : (k : ℝ) ≤ (3 / Real.log 2) * Real.log ((n : ℝ) + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact hlog_pow
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlogn_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  calc
    ((polyMulRealCircuit n).size : ℝ)
      ≤ 121 * (k : ℝ) * (2 : ℝ) ^ k := hsize_real
    _ ≤ 121 * ((3 / Real.log 2) * Real.log ((n : ℝ) + 2)) * (4 * ((n : ℝ) + 2)) := by
      gcongr
    _ = (1452 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring

/-- Explicit `O(n log n)` circuit size bound valid for all `n ≥ 2`. -/
theorem polyMulRealCircuit_size_bound :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ((polyMulRealCircuit n).size : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C, hC, hall⟩ := polyMulRealCircuit_size_bound_all
  refine ⟨4 * C, by positivity, fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlin : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by linarith
  have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h1
    simpa using h1
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogn2_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  calc
    ((polyMulRealCircuit n).size : ℝ)
      ≤ C * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := hall n
    _ ≤ C * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) := by gcongr
    _ = (4 * C) * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Asymptotic `O(n log n)` real gate complexity of `polyMulRealCircuit n`. -/
theorem polyMulRealCircuit_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((polyMulRealCircuit n).size : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := polyMulRealCircuit_size_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnonneg1 : (0 : ℝ) ≤ ((polyMulRealCircuit n).size : ℝ) := Nat.cast_nonneg _
  have hnonneg2 : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2, ← mul_assoc]
  exact hbound n hn

/-! ### Non-Vacuity and Aliasing Boundary Witnesses -/

/-- Non-vacuity witness for `polyMulRealCircuit`: evaluating `polyMulRealCircuit 1` on
`(1 + 2 * X)` and `(3 + 4 * X)` produces `(3, 10, 8)`, matching
`(1 + 2 * X) * (3 + 4 * X) = 3 + 10 * X + 8 * X ^ 2`. -/
theorem polyMulRealCircuit_witness_deg1 :
    let a : Fin 2 → ℝ := ![1, 2]
    let b : Fin 2 → ℝ := ![3, 4]
    let p : Polynomial ℝ := ∑ i : Fin 2, Polynomial.C (a i) * Polynomial.X ^ i.val
    let q : Polynomial ℝ := ∑ j : Fin 2, Polynomial.C (b j) * Polynomial.X ^ j.val
    (fun r : Fin 3 ↦ (polyMulRealCircuit 1).eval (Sum.elim a b) r) = ![3, 10, 8] ∧
      p * q =
        Polynomial.C 3 + Polynomial.C 10 * Polynomial.X + Polynomial.C 8 * Polynomial.X ^ 2 := by
  intro a b p q
  refine ⟨?_, ?_⟩
  · ext r
    rw [polyMulRealCircuit_eval_eq_sum]
    fin_cases r <;> simp [a, b, Finset.sum_range_succ] <;> norm_num
  · have hp : p = Polynomial.C 1 + Polynomial.C 2 * Polynomial.X := by
      simp [p, Fin.sum_univ_two, a]
    have hq : q = Polynomial.C 3 + Polynomial.C 4 * Polynomial.X := by
      simp [q, Fin.sum_univ_two, b]
    calc
      p * q = (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X) *
          (Polynomial.C 3 + Polynomial.C 4 * Polynomial.X) := by rw [hp, hq]
      _ = Polynomial.C (1 * 3) + Polynomial.C (1 * 4 + 2 * 3) * Polynomial.X +
          Polynomial.C (2 * 4) * Polynomial.X ^ 2 := by
        simp only [Polynomial.C_mul, Polynomial.C_add]
        ring
      _ = Polynomial.C 3 + Polynomial.C 10 * Polynomial.X + Polynomial.C 8 * Polynomial.X ^ 2 := by
        norm_num

/-- Aliasing boundary witness at `n = 1, k = 1` (`2 ^ 1 = 2 ≤ 2 * 1`): length-`2` cyclic
convolution of `(1, 2)` and `(3, 4)` wraps the degree-`2` term `8 * X ^ 2` onto index `0`,
producing `3 + 8 = 11 ≠ 3`, demonstrating that `2 * n + 1 ≤ 2 ^ k` is sharp. -/
theorem cyclicConv_aliasing_witness :
    let a : Fin 2 → ℂ := ![1, 2]
    let b : Fin 2 → ℂ := ![3, 4]
    let p : Polynomial ℂ := ∑ i : Fin 2, Polynomial.C (a i) * Polynomial.X ^ i.val
    let q : Polynomial ℂ := ∑ j : Fin 2, Polynomial.C (b j) * Polynomial.X ^ j.val
    (cyclicConvCircuit 1).eval (Sum.elim a b) ⟨0, Nat.zero_lt_succ 1⟩ = 11 ∧
      (p * q).coeff 0 = 3 ∧
      (cyclicConvCircuit 1).eval (Sum.elim a b) ⟨0, Nat.zero_lt_succ 1⟩ ≠ (p * q).coeff 0 := by
  intro a b p q
  have heval : (cyclicConvCircuit 1).eval (Sum.elim a b) ⟨0, Nat.zero_lt_succ 1⟩ = 11 := by
    rw [cyclicConvCircuit_eval]
    simp [a, b, Fin.sum_univ_two]
    norm_num
  have hcoeff : (p * q).coeff 0 = 3 := by
    rw [poly_mul_coeff_eq_range_sum]
    simp [a, b]
  refine ⟨heval, hcoeff, ?_⟩
  rw [heval, hcoeff]
  norm_num

/-- General aliasing sharpness theorem across all degrees `n ≥ 1` and transform orders `k` with
`n + 1 ≤ 2 ^ k ≤ 2 * n`: zero-padded length-`2 ^ k` cyclic convolution of `X ^ n` with `X ^ n`
aliases onto index `r₀ = 2 * n - 2 ^ k < n`, yielding `1 ≠ 0`. -/
theorem cyclicConv_aliasing_general (n k : ℕ)
    (hlo : n + 1 ≤ 2 ^ k) (hhi : 2 ^ k ≤ 2 * n) :
    let aPad : Fin (2 ^ k) → ℂ := fun u ↦ if u.val = n then 1 else 0
    let r₀ : Fin (2 ^ k) := ⟨2 * n - 2 ^ k, by omega⟩
    (cyclicConvCircuit k).eval (Sum.elim aPad aPad) r₀ = 1 := by
  intro aPad r₀
  rw [cyclicConvCircuit_eval]
  have hnlt : n < 2 ^ k := by omega
  have hterm : ∀ i : Fin (2 ^ k),
      aPad i * aPad ⟨(r₀.val + 2 ^ k - i.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ =
        if i = ⟨n, hnlt⟩ then 1 else 0 := by
    intro i
    by_cases hi : i = ⟨n, hnlt⟩
    · subst hi
      have hmod : (r₀.val + 2 ^ k - n) % 2 ^ k = n := by
        have h1 : r₀.val + 2 ^ k - n = n := by dsimp [r₀]; omega
        rw [h1, Nat.mod_eq_of_lt hnlt]
      simp [aPad, hmod]
    · have hine : i.val ≠ n := fun h ↦ hi (Fin.ext h)
      simp [aPad, hi, hine]
  simp_rw [hterm]
  simp

end NumericalAnalysis
