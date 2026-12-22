module

public import PaperLib.Analysis.OrthogonalPolynomials.FavardZeros
public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczek

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Real Simple Roots and Zero Enumeration for Meixner–Pollaczek Polynomials

This module develops the real-polynomial and root theory for the classical Meixner–Pollaczek
polynomials `Polynomial.meixnerPollaczek` via Favard's theorem (`FavardZeros`):

1. **Real Meixner–Pollaczek polynomials**: we define `Polynomial.meixnerPollaczekReal lam phi n`
   in `ℝ[X]` by its pole-free three-term recurrence, identify its complexification under
   `algebraMap ℝ ℂ` with `Polynomial.meixnerPollaczek (lam : ℂ) (phi : ℂ) n`, and deduce exact
   degree `n` whenever `Real.sin phi ≠ 0`.
2. **Monic three-term normalization**: we define the monic recurrence coefficients
   `Polynomial.meixnerPollaczekAlpha` and `Polynomial.meixnerPollaczekBeta`, prove strict
   positivity `0 < meixnerPollaczekBeta lam phi (k + 1)` for `0 < lam` and `Real.sin phi ≠ 0`,
   and identify `Polynomial.meixnerPollaczekMonic` with `PaperLib.Polynomial.monicThreeTerm`.
3. **Real simple roots and complex zero exclusion**: for `0 < lam` and `Real.sin phi ≠ 0`,
   `meixnerPollaczekReal lam phi n` splits completely over `ℝ`, is separable, has `n` simple real
   roots enumerated in strictly ascending order by `Polynomial.meixnerPollaczekZero lam phi n`,
   and its complexification `meixnerPollaczek (lam : ℂ) (phi : ℂ) n` is separable with `n` simple
   roots, all strictly real (`z.im = 0`).
4. **Non-vacuity and sharpness witnesses**: concrete degree-two witnesses at
   `lam = 1, phi = π / 2` (splitting into two simple real zeros) and `lam = -1 / 2, phi = π / 2`
   (irreducible over `ℝ` with non-real complex root `I / 2`).

## Main declarations

* `Polynomial.meixnerPollaczekReal`, `Polynomial.meixnerPollaczekReal_def`,
  `Polynomial.meixnerPollaczekReal_zero`, `Polynomial.meixnerPollaczekReal_one`,
  `Polynomial.meixnerPollaczekReal_add_two`, `Polynomial.map_meixnerPollaczekReal`,
  `Polynomial.eval_meixnerPollaczekReal`, `Polynomial.natDegree_meixnerPollaczekReal`,
  `Polynomial.meixnerPollaczekReal_ne_zero`: real Meixner–Pollaczek polynomials,
  complexification, exact degree, and nonvanishing.
* `Polynomial.meixnerPollaczekAlpha`, `Polynomial.meixnerPollaczekAlpha_def`,
  `Polynomial.meixnerPollaczekAlpha_apply`, `Polynomial.meixnerPollaczekBeta`,
  `Polynomial.meixnerPollaczekBeta_def`, `Polynomial.meixnerPollaczekBeta_apply`,
  `Polynomial.meixnerPollaczekBeta_pos`, `Polynomial.meixnerPollaczekMonic`,
  `Polynomial.meixnerPollaczekMonic_def`, `Polynomial.meixnerPollaczekMonic_apply`,
  `Polynomial.meixnerPollaczekMonic_eq_monicThreeTerm`,
  `Polynomial.meixnerPollaczekReal_eq_C_mul_monicThreeTerm`: monic three-term recurrence
  identification and strict positivity of off-diagonal coefficients.
* `Polynomial.splits_meixnerPollaczekReal`, `Polynomial.nodup_roots_meixnerPollaczekReal`,
  `Polynomial.separable_meixnerPollaczekReal`, `Polynomial.card_roots_meixnerPollaczekReal`,
  `Polynomial.card_roots_toFinset_meixnerPollaczekReal`, `Polynomial.meixnerPollaczekZero`,
  `Polynomial.meixnerPollaczekZero_def`, `Polynomial.meixnerPollaczekZero_apply`,
  `Polynomial.strictMono_meixnerPollaczekZero`, `Polynomial.meixnerPollaczekZero_mem_roots`,
  `Polynomial.eval_meixnerPollaczekReal_zero`,
  `Polynomial.mem_roots_meixnerPollaczekReal_iff_exists_meixnerPollaczekZero`: real splitting,
  simplicity, separability, and strictly ascending zero enumeration.
* `Polynomial.im_eq_zero_of_eval_meixnerPollaczek_eq_zero`,
  `Polynomial.separable_meixnerPollaczek`, `Polynomial.nodup_roots_meixnerPollaczek`,
  `Polynomial.card_roots_meixnerPollaczek`, `Polynomial.eval_meixnerPollaczek_zero`,
  `Polynomial.mem_roots_meixnerPollaczek_iff_exists_meixnerPollaczekZero`: complex root reality,
  simplicity, and complete root characterization.
* `Polynomial.meixnerPollaczekZeros_witness_pos`,
  `Polynomial.meixnerPollaczekZeros_witness_sharpness`: positive and sharpness witnesses.

## References

* Luc Vinet, Alexei Zhedanov, *Morse momentum wavefunctions and rational functions*,
  arXiv:2606.24401 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Section 1: Real Meixner–Pollaczek Polynomials and Complexification -/

/-- The `n`-th real Meixner–Pollaczek polynomial in `ℝ[X]`, defined by the pole-free three-term
recurrence for arbitrary real parameters `lam phi : ℝ`. -/
def meixnerPollaczekReal (lam phi : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (2 * lam * Real.cos phi) + C (2 * Real.sin phi) * X
  | n + 2 =>
      C (((n : ℝ) + 2)⁻¹) *
        (C 2 * (C (Real.sin phi) * X + C (((n : ℝ) + 1 + lam) * Real.cos phi)) *
          meixnerPollaczekReal lam phi (n + 1) -
          C ((n : ℝ) + 2 * lam) * meixnerPollaczekReal lam phi n)

/-- Definitional recurrence characterization of `Polynomial.meixnerPollaczekReal`. -/
theorem meixnerPollaczekReal_def (lam phi : ℝ) (n : ℕ) :
    meixnerPollaczekReal lam phi n = match n with
      | 0 => 1
      | 1 => C (2 * lam * Real.cos phi) + C (2 * Real.sin phi) * X
      | m + 2 =>
          C (((m : ℝ) + 2)⁻¹) *
            (C 2 * (C (Real.sin phi) * X + C (((m : ℝ) + 1 + lam) * Real.cos phi)) *
              meixnerPollaczekReal lam phi (m + 1) -
              C ((m : ℝ) + 2 * lam) * meixnerPollaczekReal lam phi m) := by
  match n with | 0 => rfl | 1 => rfl | _ + 2 => rfl

/-- The degree-`0` real Meixner–Pollaczek polynomial is `1`. -/
@[simp]
theorem meixnerPollaczekReal_zero (lam phi : ℝ) : meixnerPollaczekReal lam phi 0 = 1 := by rfl

/-- The degree-`1` real Meixner–Pollaczek polynomial is
`C (2 * lam * Real.cos phi) + C (2 * Real.sin phi) * X`. -/
@[simp]
theorem meixnerPollaczekReal_one (lam phi : ℝ) :
    meixnerPollaczekReal lam phi 1 = C (2 * lam * Real.cos phi) + C (2 * Real.sin phi) * X := by
  rfl

/-- The recurrence step defining `meixnerPollaczekReal lam phi (n + 2)`. -/
@[simp]
theorem meixnerPollaczekReal_add_two (lam phi : ℝ) (n : ℕ) :
    meixnerPollaczekReal lam phi (n + 2) =
      C (((n : ℝ) + 2)⁻¹) *
        (C 2 * (C (Real.sin phi) * X + C (((n : ℝ) + 1 + lam) * Real.cos phi)) *
          meixnerPollaczekReal lam phi (n + 1) -
          C ((n : ℝ) + 2 * lam) * meixnerPollaczekReal lam phi n) := by
  rfl

/-- Complexifying `meixnerPollaczekReal lam phi n` via `algebraMap ℝ ℂ` yields the complex
Meixner–Pollaczek polynomial `meixnerPollaczek (lam : ℂ) (phi : ℂ) n`. -/
theorem map_meixnerPollaczekReal (lam phi : ℝ) (n : ℕ) :
    (meixnerPollaczekReal lam phi n).map (algebraMap ℝ ℂ) =
      meixnerPollaczek (lam : ℂ) (phi : ℂ) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [meixnerPollaczekReal_one, meixnerPollaczek_one]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  | more m ih0 ih1 =>
    rw [meixnerPollaczekReal_add_two]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_sin,
      Complex.ofReal_cos, ih0, ih1]
    have hm2 : ((m : ℂ) + 2) ≠ 0 := by
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      exact_mod_cast hpos.ne'
    have hC2 : C ((m : ℂ) + 2) ≠ 0 := C_ne_zero.mpr hm2
    apply mul_left_cancel₀ hC2
    have hinv : C ((m : ℂ) + 2) * C (((m : ℂ) + 2)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hm2, C_1]
    have hrec := meixnerPollaczek_add_two (lam : ℂ) (phi : ℂ) m
    rw [← mul_assoc, hinv, one_mul]
    linear_combination -hrec

/-- Real and complex Meixner–Pollaczek polynomial evaluations agree on `x : ℝ`. -/
@[simp]
theorem eval_meixnerPollaczekReal (lam phi x : ℝ) (n : ℕ) :
    (((meixnerPollaczekReal lam phi n).eval x : ℝ) : ℂ) =
      (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) := by
  rw [← Complex.coe_algebraMap, ← eval_map_apply (algebraMap ℝ ℂ) x, map_meixnerPollaczekReal,
    Complex.coe_algebraMap]

/-- When `Real.sin phi ≠ 0`, `meixnerPollaczekReal lam phi n` has exact `natDegree` equal to
`n`. -/
theorem natDegree_meixnerPollaczekReal (lam : ℝ) {phi : ℝ} (hphi : Real.sin phi ≠ 0) (n : ℕ) :
    (meixnerPollaczekReal lam phi n).natDegree = n := by
  have hinj : Function.Injective (algebraMap ℝ ℂ) := by
    rw [Complex.coe_algebraMap]
    exact Complex.ofReal_injective
  rw [← natDegree_map_eq_of_injective hinj, map_meixnerPollaczekReal]
  refine natDegree_meixnerPollaczek (lam : ℂ) ?_ n
  rwa [← Complex.ofReal_sin, Complex.ofReal_ne_zero]

private lemma meixnerPollaczek_real_scale_ne_zero {phi : ℝ} (hphi : Real.sin phi ≠ 0) (n : ℕ) :
    (2 * Real.sin phi) ^ n / (n ! : ℝ) ≠ 0 :=
  div_ne_zero (pow_ne_zero n (mul_ne_zero two_ne_zero hphi))
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- When `Real.sin phi ≠ 0`, `meixnerPollaczekReal lam phi n` is nonzero. -/
theorem meixnerPollaczekReal_ne_zero (lam : ℝ) {phi : ℝ} (hphi : Real.sin phi ≠ 0) (n : ℕ) :
    meixnerPollaczekReal lam phi n ≠ 0 := by
  intro h0
  have hlc : (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).leadingCoeff = 0 := by
    rw [← map_meixnerPollaczekReal, h0, Polynomial.map_zero, leadingCoeff_zero]
  have hsin : Complex.sin (phi : ℂ) ≠ 0 := by
    rwa [← Complex.ofReal_sin, Complex.ofReal_ne_zero]
  rw [leadingCoeff_meixnerPollaczek (lam : ℂ) hsin n] at hlc
  exact div_ne_zero (pow_ne_zero n (mul_ne_zero two_ne_zero hsin))
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hlc

/-! ### Section 2: Monic Recurrence Coefficients and Normalization -/

/-- Diagonal three-term recurrence coefficient `α_k` for monic Meixner–Pollaczek polynomials. -/
def meixnerPollaczekAlpha (lam phi : ℝ) (k : ℕ) : ℝ :=
  -(((k : ℝ) + lam) * Real.cos phi / Real.sin phi)

/-- Definitional characterization of `Polynomial.meixnerPollaczekAlpha` as a sequence. -/
theorem meixnerPollaczekAlpha_def (lam phi : ℝ) :
    meixnerPollaczekAlpha lam phi =
      fun k : ℕ ↦ -(((k : ℝ) + lam) * Real.cos phi / Real.sin phi) := by
  rfl

/-- Pointwise evaluation characterization of `Polynomial.meixnerPollaczekAlpha`. -/
@[simp]
theorem meixnerPollaczekAlpha_apply (lam phi : ℝ) (k : ℕ) :
    meixnerPollaczekAlpha lam phi k = -(((k : ℝ) + lam) * Real.cos phi / Real.sin phi) := by
  rfl

/-- Off-diagonal three-term recurrence coefficient `β_k` for monic Meixner–Pollaczek
polynomials. -/
def meixnerPollaczekBeta (lam phi : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1 + 2 * lam) / (4 * Real.sin phi ^ 2)

/-- Definitional characterization of `Polynomial.meixnerPollaczekBeta` as a sequence. -/
theorem meixnerPollaczekBeta_def (lam phi : ℝ) :
    meixnerPollaczekBeta lam phi =
      fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1 + 2 * lam) / (4 * Real.sin phi ^ 2) := by
  rfl

/-- Pointwise evaluation characterization of `Polynomial.meixnerPollaczekBeta`. -/
@[simp]
theorem meixnerPollaczekBeta_apply (lam phi : ℝ) (k : ℕ) :
    meixnerPollaczekBeta lam phi k =
      (k : ℝ) * ((k : ℝ) - 1 + 2 * lam) / (4 * Real.sin phi ^ 2) := by
  rfl

/-- Strict positivity of `meixnerPollaczekBeta lam phi (k + 1)` whenever `0 < lam` and
`Real.sin phi ≠ 0`. -/
theorem meixnerPollaczekBeta_pos {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (k : ℕ) : 0 < meixnerPollaczekBeta lam phi (k + 1) := by
  rw [meixnerPollaczekBeta_apply]
  push_cast
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 1 - 1 + 2 * lam := by linarith
  have h3 : (0 : ℝ) < 4 * Real.sin phi ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hphi)
  exact div_pos (mul_pos h1 h2) h3

/-- Monic normalization of the real Meixner–Pollaczek polynomial `meixnerPollaczekReal lam phi n`
when `Real.sin phi ≠ 0`. -/
def meixnerPollaczekMonic (lam phi : ℝ) (n : ℕ) : ℝ[X] :=
  C (((2 * Real.sin phi) ^ n / (n ! : ℝ))⁻¹) * meixnerPollaczekReal lam phi n

/-- Definitional characterization of `Polynomial.meixnerPollaczekMonic` as a sequence. -/
theorem meixnerPollaczekMonic_def (lam phi : ℝ) :
    meixnerPollaczekMonic lam phi = fun n : ℕ ↦
      C (((2 * Real.sin phi) ^ n / (n ! : ℝ))⁻¹) * meixnerPollaczekReal lam phi n := by
  rfl

/-- Pointwise evaluation characterization of `Polynomial.meixnerPollaczekMonic`. -/
@[simp]
theorem meixnerPollaczekMonic_apply (lam phi : ℝ) (n : ℕ) :
    meixnerPollaczekMonic lam phi n =
      C (((2 * Real.sin phi) ^ n / (n ! : ℝ))⁻¹) * meixnerPollaczekReal lam phi n := by
  rfl

/-- Identification of `meixnerPollaczekMonic lam phi n` with the Favard monic three-term sequence
`monicThreeTerm (meixnerPollaczekAlpha lam phi) (meixnerPollaczekBeta lam phi) n` whenever
`Real.sin phi ≠ 0`. -/
theorem meixnerPollaczekMonic_eq_monicThreeTerm (lam : ℝ) {phi : ℝ} (hphi : Real.sin phi ≠ 0)
    (n : ℕ) :
    meixnerPollaczekMonic lam phi n =
      monicThreeTerm (meixnerPollaczekAlpha lam phi) (meixnerPollaczekBeta lam phi) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    refine Polynomial.funext fun x ↦ ?_
    simp only [meixnerPollaczekMonic_apply, meixnerPollaczekReal_one, monicThreeTerm_one,
      meixnerPollaczekAlpha_apply, Nat.cast_zero, zero_add, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one, eval_mul, eval_C, eval_add, eval_X, eval_sub]
    field_simp [hphi]
    ring
  | more m ih0 ih1 =>
    refine Polynomial.funext fun x ↦ ?_
    have hm_eval := congrArg (eval x) ih0
    have hm1_eval := congrArg (eval x) ih1
    simp only [meixnerPollaczekMonic_apply, eval_mul, eval_C] at hm_eval hm1_eval
    rw [meixnerPollaczekMonic_apply, meixnerPollaczekReal_add_two, monicThreeTerm_add_two,
      ← ih0, ← ih1]
    simp only [meixnerPollaczekMonic_apply, meixnerPollaczekAlpha_apply,
      meixnerPollaczekBeta_apply, eval_mul, eval_C, eval_sub, eval_add, eval_X]
    have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    have hpow : (2 * Real.sin phi) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero two_ne_zero hphi)
    have hfac1 : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : (((m + 2)! : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpow1 : (2 * Real.sin phi) ^ (m + 1) = (2 * Real.sin phi) ^ m * (2 * Real.sin phi) :=
      pow_succ _ m
    have hpow2 :
        (2 * Real.sin phi) ^ (m + 2) = (2 * Real.sin phi) ^ m * (2 * Real.sin phi) ^ 2 := by
      rw [pow_add]
    rw [hfac1, hfac2, hpow1, hpow2]
    push_cast
    field_simp [hphi, hm_fac, hm1_ne, hm2_ne, hpow]
    ring

/-- Scalar-multiple representation of `meixnerPollaczekReal lam phi n` in terms of
`monicThreeTerm (meixnerPollaczekAlpha lam phi) (meixnerPollaczekBeta lam phi) n` when
`Real.sin phi ≠ 0`. -/
theorem meixnerPollaczekReal_eq_C_mul_monicThreeTerm (lam : ℝ) {phi : ℝ} (hphi : Real.sin phi ≠ 0)
    (n : ℕ) :
    meixnerPollaczekReal lam phi n =
      C ((2 * Real.sin phi) ^ n / (n ! : ℝ)) *
        monicThreeTerm (meixnerPollaczekAlpha lam phi) (meixnerPollaczekBeta lam phi) n := by
  rw [← meixnerPollaczekMonic_eq_monicThreeTerm lam hphi n, meixnerPollaczekMonic_apply,
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ (meixnerPollaczek_real_scale_ne_zero hphi n),
    C_1, one_mul]

/-! ### Section 3: Real Splitting, Simple Zeros, and Complex Zero Characterization -/

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczekReal lam phi n` splits over `ℝ`. -/
theorem splits_meixnerPollaczekReal {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : (meixnerPollaczekReal lam phi n).Splits :=
  splits_of_eq_C_mul_monicThreeTerm (meixnerPollaczekBeta_pos hlam hphi)
    (meixnerPollaczek_real_scale_ne_zero hphi n)
    (meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n)

/-- For `0 < lam` and `Real.sin phi ≠ 0`, all real roots of `meixnerPollaczekReal lam phi n` are
simple (`Nodup`). -/
theorem nodup_roots_meixnerPollaczekReal {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : (meixnerPollaczekReal lam phi n).roots.Nodup :=
  nodup_roots_of_eq_C_mul_monicThreeTerm (meixnerPollaczekBeta_pos hlam hphi)
    (meixnerPollaczek_real_scale_ne_zero hphi n)
    (meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n)

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczekReal lam phi n` is separable over
`ℝ`. -/
theorem separable_meixnerPollaczekReal {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : (meixnerPollaczekReal lam phi n).Separable :=
  separable_of_eq_C_mul_monicThreeTerm (meixnerPollaczekBeta_pos hlam hphi)
    (meixnerPollaczek_real_scale_ne_zero hphi n)
    (meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n)

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczekReal lam phi n` has `n` real roots
counted with multiplicity. -/
theorem card_roots_meixnerPollaczekReal {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : (meixnerPollaczekReal lam phi n).roots.card = n :=
  card_roots_of_eq_C_mul_monicThreeTerm (meixnerPollaczekBeta_pos hlam hphi)
    (meixnerPollaczek_real_scale_ne_zero hphi n)
    (meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n)

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczekReal lam phi n` has `n` distinct real
roots. -/
theorem card_roots_toFinset_meixnerPollaczekReal {lam phi : ℝ} (hlam : 0 < lam)
    (hphi : Real.sin phi ≠ 0) (n : ℕ) :
    (meixnerPollaczekReal lam phi n).roots.toFinset.card = n := by
  classical
  rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr (nodup_roots_meixnerPollaczekReal hlam hphi n),
    card_roots_meixnerPollaczekReal hlam hphi n]

/-- The `k`-th smallest real zero of `meixnerPollaczekReal lam phi n` for `k : Fin n` (defaulting
to `0` when the distinct root set does not have cardinality `n`). -/
def meixnerPollaczekZero (lam phi : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  favardZero (meixnerPollaczekAlpha lam phi) (meixnerPollaczekBeta lam phi) n k

/-- Definitional characterization of `Polynomial.meixnerPollaczekZero` as a function on
`Fin n`. -/
theorem meixnerPollaczekZero_def (lam phi : ℝ) (n : ℕ) :
    meixnerPollaczekZero lam phi n =
      fun k : Fin n ↦
        favardZero (meixnerPollaczekAlpha lam phi) (meixnerPollaczekBeta lam phi) n k := by
  rfl

/-- Pointwise evaluation characterization of `Polynomial.meixnerPollaczekZero`. -/
theorem meixnerPollaczekZero_apply (lam phi : ℝ) (n : ℕ) (k : Fin n) :
    meixnerPollaczekZero lam phi n k =
      favardZero (meixnerPollaczekAlpha lam phi) (meixnerPollaczekBeta lam phi) n k := by
  rfl

/-- For `0 < lam` and `Real.sin phi ≠ 0`, the zeros `meixnerPollaczekZero lam phi n` are strictly
increasing in `k : Fin n`. -/
theorem strictMono_meixnerPollaczekZero {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : StrictMono (meixnerPollaczekZero lam phi n) := by
  rw [meixnerPollaczekZero_def]
  exact strictMono_favardZero (meixnerPollaczekBeta_pos hlam hphi) n

/-- For `0 < lam` and `Real.sin phi ≠ 0`, every `meixnerPollaczekZero lam phi n k` lies in
`(meixnerPollaczekReal lam phi n).roots`. -/
theorem meixnerPollaczekZero_mem_roots {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) (k : Fin n) :
    meixnerPollaczekZero lam phi n k ∈ (meixnerPollaczekReal lam phi n).roots := by
  rw [meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n,
    roots_C_mul _ (meixnerPollaczek_real_scale_ne_zero hphi n), meixnerPollaczekZero_apply]
  exact favardZero_mem_roots (meixnerPollaczekBeta_pos hlam hphi) n k

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczekReal lam phi n` vanishes at
`meixnerPollaczekZero lam phi n k`. -/
@[simp]
theorem eval_meixnerPollaczekReal_zero {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) (k : Fin n) :
    (meixnerPollaczekReal lam phi n).eval (meixnerPollaczekZero lam phi n k) = 0 := by
  rw [meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n, eval_mul,
    meixnerPollaczekZero_apply, eval_favardZero (meixnerPollaczekBeta_pos hlam hphi), mul_zero]

/-- For `0 < lam` and `Real.sin phi ≠ 0`, membership in `(meixnerPollaczekReal lam phi n).roots`
is equivalent to being `meixnerPollaczekZero lam phi n k` for some `k : Fin n`. -/
theorem mem_roots_meixnerPollaczekReal_iff_exists_meixnerPollaczekZero {lam phi : ℝ}
    (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0) (n : ℕ) {x : ℝ} :
    x ∈ (meixnerPollaczekReal lam phi n).roots ↔
      ∃ k : Fin n, meixnerPollaczekZero lam phi n k = x := by
  rw [meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n,
    roots_C_mul _ (meixnerPollaczek_real_scale_ne_zero hphi n)]
  simp_rw [meixnerPollaczekZero_apply]
  exact mem_roots_monicThreeTerm_iff_exists_favardZero (meixnerPollaczekBeta_pos hlam hphi) n

/-- Every complex root of `meixnerPollaczek (lam : ℂ) (phi : ℂ) n` is purely real (`z.im = 0`)
whenever `0 < lam` and `Real.sin phi ≠ 0`. -/
theorem im_eq_zero_of_eval_meixnerPollaczek_eq_zero {lam phi : ℝ} (hlam : 0 < lam)
    (hphi : Real.sin phi ≠ 0) (n : ℕ) {z : ℂ}
    (hz : (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval z = 0) : z.im = 0 := by
  rw [← map_meixnerPollaczekReal] at hz
  exact im_eq_zero_of_eval_map_eq_C_mul_monicThreeTerm (meixnerPollaczekBeta_pos hlam hphi)
    (meixnerPollaczek_real_scale_ne_zero hphi n)
    (meixnerPollaczekReal_eq_C_mul_monicThreeTerm lam hphi n) hz

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczek (lam : ℂ) (phi : ℂ) n` is separable
over `ℂ`. -/
theorem separable_meixnerPollaczek {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).Separable := by
  rw [← map_meixnerPollaczekReal]
  exact (separable_meixnerPollaczekReal hlam hphi n).map

/-- For `0 < lam` and `Real.sin phi ≠ 0`, all complex roots of
`meixnerPollaczek (lam : ℂ) (phi : ℂ) n` are simple (`Nodup`). -/
theorem nodup_roots_meixnerPollaczek {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).roots.Nodup := by
  rw [← map_meixnerPollaczekReal,
    (splits_meixnerPollaczekReal hlam hphi n).roots_map (algebraMap ℝ ℂ),
    Complex.coe_algebraMap]
  exact (nodup_roots_meixnerPollaczekReal hlam hphi n).map Complex.ofReal_injective

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczek (lam : ℂ) (phi : ℂ) n` has `n` roots
in `ℂ` counted with multiplicity. -/
theorem card_roots_meixnerPollaczek {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) : (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).roots.card = n := by
  rw [← map_meixnerPollaczekReal,
    (splits_meixnerPollaczekReal hlam hphi n).roots_map (algebraMap ℝ ℂ), Multiset.card_map,
    card_roots_meixnerPollaczekReal hlam hphi n]

/-- For `0 < lam` and `Real.sin phi ≠ 0`, `meixnerPollaczek (lam : ℂ) (phi : ℂ) n` vanishes at
`(meixnerPollaczekZero lam phi n k : ℂ)`. -/
@[simp]
theorem eval_meixnerPollaczek_zero {lam phi : ℝ} (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0)
    (n : ℕ) (k : Fin n) :
    (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (meixnerPollaczekZero lam phi n k : ℂ) = 0 := by
  rw [← eval_meixnerPollaczekReal, eval_meixnerPollaczekReal_zero hlam hphi n k,
    Complex.ofReal_zero]

/-- For `0 < lam` and `Real.sin phi ≠ 0`, membership in
`(meixnerPollaczek (lam : ℂ) (phi : ℂ) n).roots` is equivalent to being
`(meixnerPollaczekZero lam phi n k : ℂ)` for some `k : Fin n`. -/
theorem mem_roots_meixnerPollaczek_iff_exists_meixnerPollaczekZero {lam phi : ℝ}
    (hlam : 0 < lam) (hphi : Real.sin phi ≠ 0) (n : ℕ) {z : ℂ} :
    z ∈ (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).roots ↔
      ∃ k : Fin n, (meixnerPollaczekZero lam phi n k : ℂ) = z := by
  rw [← map_meixnerPollaczekReal,
    (splits_meixnerPollaczekReal hlam hphi n).roots_map (algebraMap ℝ ℂ), Complex.coe_algebraMap,
    Multiset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ :=
      (mem_roots_meixnerPollaczekReal_iff_exists_meixnerPollaczekZero hlam hphi n).mp hx
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨meixnerPollaczekZero lam phi n k, meixnerPollaczekZero_mem_roots hlam hphi n k, rfl⟩

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

/-- Positive non-vacuity witness at `lam = 1`, `phi = π / 2`, `n = 2`:
`meixnerPollaczekReal 1 (π / 2) 2 = C 2 * X ^ 2 - 1` splits and is separable over `ℝ`, has `2`
simple real roots, and has ordered zeros `-1 / Real.sqrt 2 < 1 / Real.sqrt 2`. -/
theorem meixnerPollaczekZeros_witness_pos :
    meixnerPollaczekReal 1 (Real.pi / 2) 2 = C 2 * X ^ 2 - 1 ∧
      (meixnerPollaczekReal 1 (Real.pi / 2) 2).Splits ∧
      (meixnerPollaczekReal 1 (Real.pi / 2) 2).Separable ∧
      (meixnerPollaczekReal 1 (Real.pi / 2) 2).roots.Nodup ∧
      (meixnerPollaczekReal 1 (Real.pi / 2) 2).roots.card = 2 ∧
      meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨0, by decide⟩ = -1 / Real.sqrt 2 ∧
      meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨1, by decide⟩ = 1 / Real.sqrt 2 := by
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hphi : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  have hpoly : meixnerPollaczekReal 1 (Real.pi / 2) 2 = C 2 * X ^ 2 - 1 := by
    refine Polynomial.funext fun x ↦ ?_
    rw [show (2 : ℕ) = 0 + 2 from rfl, meixnerPollaczekReal_add_two,
      show (0 + 1 : ℕ) = 1 from rfl, meixnerPollaczekReal_one, meixnerPollaczekReal_zero]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  refine ⟨hpoly, splits_meixnerPollaczekReal hlam hphi 2,
    separable_meixnerPollaczekReal hlam hphi 2,
    nodup_roots_meixnerPollaczekReal hlam hphi 2,
    card_roots_meixnerPollaczekReal hlam hphi 2, ?_⟩
  let f : Fin 2 → ℝ := fun k ↦ if k = 0 then -1 / Real.sqrt 2 else 1 / Real.sqrt 2
  have hne : meixnerPollaczekReal 1 (Real.pi / 2) 2 ≠ 0 :=
    meixnerPollaczekReal_ne_zero 1 hphi 2
  have hf_mem : ∀ k : Fin 2,
      f k ∈ (monicThreeTerm (meixnerPollaczekAlpha 1 (Real.pi / 2))
        (meixnerPollaczekBeta 1 (Real.pi / 2)) 2).roots.toFinset := by
    intro k
    have hroots :
        (monicThreeTerm (meixnerPollaczekAlpha 1 (Real.pi / 2))
          (meixnerPollaczekBeta 1 (Real.pi / 2)) 2).roots =
        (meixnerPollaczekReal 1 (Real.pi / 2) 2).roots := by
      rw [meixnerPollaczekReal_eq_C_mul_monicThreeTerm 1 hphi 2,
        roots_C_mul _ (meixnerPollaczek_real_scale_ne_zero hphi 2)]
    rw [hroots, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hpoly]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases k
    · dsimp [f]
      rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, div_pow, neg_sq, one_pow, hsq]
      norm_num
    · dsimp [f]
      rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, div_pow, one_pow, hsq]
      norm_num
  have hf_mono : StrictMono f := by
    intro i j hij
    have hpos : 0 < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (dsimp [f]; rw [neg_div]; linarith)
  have hcard :
      (monicThreeTerm (meixnerPollaczekAlpha 1 (Real.pi / 2))
        (meixnerPollaczekBeta 1 (Real.pi / 2)) 2).roots.toFinset.card = 2 :=
    card_roots_toFinset_monicThreeTerm (meixnerPollaczekBeta_pos hlam hphi) 2
  have huniq := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have h0 : meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨0, by decide⟩ = -1 / Real.sqrt 2 := by
    rw [meixnerPollaczekZero_apply, favardZero_apply]
    simp only [hcard, ↓reduceDIte]
    simpa [f] using (congrFun huniq ⟨0, by decide⟩).symm
  have h1 : meixnerPollaczekZero 1 (Real.pi / 2) 2 ⟨1, by decide⟩ = 1 / Real.sqrt 2 := by
    rw [meixnerPollaczekZero_apply, favardZero_apply]
    simp only [hcard, ↓reduceDIte]
    simpa [f] using (congrFun huniq ⟨1, by decide⟩).symm
  exact ⟨h0, h1⟩

/-- Sharpness witness at `lam = -1 / 2`, `phi = π / 2`, `n = 2`: when `0 < lam` is violated,
`meixnerPollaczek (-1 / 2) (π / 2) 2 = C 2 * X ^ 2 + C (1 / 2)` has the non-real complex root
`Complex.I / 2` (`(Complex.I / 2).im ≠ 0`), while
`meixnerPollaczekReal (-1 / 2) (π / 2) 2 = C 2 * X ^ 2 + C (1 / 2)` has no real roots. -/
theorem meixnerPollaczekZeros_witness_sharpness :
    meixnerPollaczek (-1 / 2 : ℂ) ((Real.pi : ℂ) / 2) 2 = C 2 * X ^ 2 + C (1 / 2) ∧
      (meixnerPollaczek (-1 / 2 : ℂ) ((Real.pi : ℂ) / 2) 2).eval (Complex.I / 2) = 0 ∧
      (Complex.I / 2).im ≠ 0 ∧
      meixnerPollaczekReal (-1 / 2) (Real.pi / 2) 2 = C 2 * X ^ 2 + C (1 / 2) ∧
      (meixnerPollaczekReal (-1 / 2) (Real.pi / 2) 2).roots = 0 := by
  have hcpoly :
      meixnerPollaczek (-1 / 2 : ℂ) ((Real.pi : ℂ) / 2) 2 = C 2 * X ^ 2 + C (1 / 2) := by
    rw [meixnerPollaczek_two, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    norm_num
    ring
  have hceval :
      (meixnerPollaczek (-1 / 2 : ℂ) ((Real.pi : ℂ) / 2) 2).eval (Complex.I / 2) = 0 := by
    rw [hcpoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  have him : (Complex.I / 2).im ≠ 0 := by
    simp
  have hrpoly :
      meixnerPollaczekReal (-1 / 2) (Real.pi / 2) 2 = C 2 * X ^ 2 + C (1 / 2) := by
    refine Polynomial.funext fun x ↦ ?_
    rw [show (2 : ℕ) = 0 + 2 from rfl, meixnerPollaczekReal_add_two,
      show (0 + 1 : ℕ) = 1 from rfl, meixnerPollaczekReal_one, meixnerPollaczekReal_zero]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hroots : (meixnerPollaczekReal (-1 / 2) (Real.pi / 2) 2).roots = 0 := by
    rw [hrpoly, Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hne : (C 2 * X ^ 2 + C (1 / 2 : ℝ) : ℝ[X]) ≠ 0 := ne_of_apply_ne (eval 0) (by simp)
    have hx' : (C 2 * X ^ 2 + C (1 / 2 : ℝ) : ℝ[X]).eval x = 0 := by
      simpa [IsRoot.def] using (mem_roots hne).mp hx
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx'
    nlinarith [sq_nonneg x]
  exact ⟨hcpoly, hceval, him, hrpoly, hroots⟩

end Polynomial

end
