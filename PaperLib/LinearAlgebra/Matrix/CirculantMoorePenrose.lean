/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Moore–Penrose Pseudoinverses of Circulant Matrices

This module formalizes the explicit spectral formula of Cline, Plemmons, and Worm (1974) for
the Moore–Penrose pseudoinverse of `k = 1` circulant matrices (`Matrix.rowCirculant`) over
arbitrary `*`-fields with primitive `n`-th roots of unity, together with specializations to
`ℂ` and `ℝ` via the canonical primitive root `exp (2 * π * I / n)` and concrete singular
witnesses.

Reference: R. E. Cline, R. J. Plemmons, and G. Worm, *Generalized inverses of certain Toeplitz
matrices*, Linear Algebra Appl. **8** (1974), 25–33.

## Main declarations

1. **First-row formula for the circulant Moore–Penrose pseudoinverse**:
   - `Matrix.circulantPinvFirstRow`: explicit inverse-Fourier formula for the first row of the
     Moore–Penrose pseudoinverse of `Matrix.rowCirculant a`, together with
     `Matrix.circulantPinvFirstRow_def`, `Matrix.circulantPinvFirstRow_apply`,
     `Matrix.circulantPinvFirstRow_apply_eq_inv`, and `Matrix.circulantPinvFirstRow_zero`.
2. **General `*`-field and star-ordered field theorems**:
   - `Matrix.isMoorePenroseInverse_rowCirculant_of_primitiveRoot`: over any `*`-field `K` with
     `(n : K) ≠ 0`, a primitive `n`-th root of unity `ω` satisfying `star ω = ω⁻¹`, and a root
     `lam` satisfying `lam ^ n = 1` and `star lam = lam⁻¹`,
     `rowCirculant (circulantPinvFirstRow a ω lam)` is a Moore–Penrose inverse of
     `rowCirculant a`.
   - `Matrix.pinv_rowCirculant_eq_of_primitiveRoot`: over any star-ordered field `K`,
     `(rowCirculant a).pinv = rowCirculant (circulantPinvFirstRow a ω lam)`.
3. **Complex and real Fourier specializations**:
   - `Matrix.pinv_rowCirculant_complex`, `Matrix.pinv_rowCirculant_complex_of_root`: explicit
     complex formulas using `Complex.exp (2 * Real.pi * Complex.I / n)`.
   - `Matrix.pinv_rowCirculant_real`, `Matrix.ofReal_pinv_rowCirculant_zero`,
     `Matrix.pinv_rowCirculant_real_exp`, `Matrix.ofReal_pinv_rowCirculant_zero_exp`: real-part
     and complexified-first-row formulas for real circulants.
4. **Concrete singular witnesses**:
   - `Matrix.pinv_rowCirculant_fin3_laplacian_witness`: rank-2 `3 × 3` real Laplacian
     `rowCirculant ![2, -1, -1]` with pseudoinverse `rowCirculant ![2 / 9, -1 / 9, -1 / 9]`.
   - `Matrix.pinv_rowCirculant_fin2_ones_witness`: rank-1 `2 × 2` complex singular circulant
     `rowCirculant ![1, 1]` with pseudoinverse `rowCirculant ![1 / 4, 1 / 4]`.

## References

* Krisztián Dsupin, Szabolcs Tengely, *Discrete logarithm problem in some families of sandpile
  groups*, arXiv:2011.08296 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexOrder Matrix Polynomial

namespace Matrix

/-! ### 1. First-row spectral formula -/

section CirculantPinvFirstRow

/-- Explicit first-row spectral formula (Cline–Plemmons–Worm) for the Moore–Penrose pseudoinverse
of a `k = 1` circulant matrix `Matrix.rowCirculant a` over a field `K` using an `n`-th root of
unity `ω` and phase shift `lam`. -/
noncomputable def circulantPinvFirstRow {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (ω lam : K) : Fin n → K :=
  fun (i : Fin n) ↦
    (n : K)⁻¹ * ∑ j : Fin n,
      (let μ := (circulantPoly a).eval (lam * ω ^ (j : ℕ))
       @ite _ (μ = 0) (Classical.propDecidable _) 0 μ⁻¹) * ((lam * ω ^ (j : ℕ))⁻¹) ^ (i : ℕ)

/-- Definitional unfolding of `Matrix.circulantPinvFirstRow`. -/
theorem circulantPinvFirstRow_def {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (ω lam : K) :
    circulantPinvFirstRow a ω lam = fun (i : Fin n) ↦
      (n : K)⁻¹ * ∑ j : Fin n,
        (let μ := (circulantPoly a).eval (lam * ω ^ (j : ℕ))
         @ite _ (μ = 0) (Classical.propDecidable _) 0 μ⁻¹) *
          ((lam * ω ^ (j : ℕ))⁻¹) ^ (i : ℕ) := by
  rfl

/-- Entrywise evaluation of `Matrix.circulantPinvFirstRow` in `simp`-normal form. -/
@[simp, grind =]
theorem circulantPinvFirstRow_apply {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (ω lam : K) (i : Fin n) :
    circulantPinvFirstRow a ω lam i =
      (n : K)⁻¹ * ∑ j : Fin n,
        (@ite _ ((circulantPoly a).eval (lam * ω ^ (j : ℕ)) = 0)
          (Classical.propDecidable _) 0
          ((∑ k : Fin n, a k * (lam * ω ^ (j : ℕ)) ^ (k : ℕ))⁻¹ *
            ((ω ^ (j : ℕ))⁻¹ * lam⁻¹) ^ (i : ℕ))) := by
  rw [circulantPinvFirstRow_def]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_circulantPoly, _root_.mul_inv_rev, ite_mul, zero_mul]

/-- Equivalent entrywise formula using field totalization `0⁻¹ = 0`. -/
theorem circulantPinvFirstRow_apply_eq_inv {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (ω lam : K) (i : Fin n) :
    circulantPinvFirstRow a ω lam i =
      (n : K)⁻¹ * ∑ j : Fin n,
        ((circulantPoly a).eval (lam * ω ^ (j : ℕ)))⁻¹ *
          ((lam * ω ^ (j : ℕ))⁻¹) ^ (i : ℕ) := by
  rw [circulantPinvFirstRow_def]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · simp [h]
  · rfl

/-- The spectral pseudoinverse first row of the zero vector is zero. -/
@[simp, grind =]
theorem circulantPinvFirstRow_zero {K : Type*} [Field K] {n : ℕ} (ω lam : K) :
    circulantPinvFirstRow (0 : Fin n → K) ω lam = 0 := by
  ext i
  simp [circulantPinvFirstRow_apply]

end CirculantPinvFirstRow

/-! ### 2. General `*`-field and star-ordered field theorems -/

section GeneralFieldMoorePenrose

private lemma pow_eq_pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {r : M} {n : ℕ}
    (hr : r ^ n = 1) (m : ℕ) : r ^ m = r ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hr, one_pow, one_mul]

private lemma pow_add_fin_of_pow_eq_one {M : Type*} [Monoid M] {r : M} {n : ℕ}
    (hr : r ^ n = 1) (i j : Fin n) :
    r ^ ((i + j : Fin n) : ℕ) = r ^ (i : ℕ) * r ^ (j : ℕ) := by
  rw [Fin.val_add, ← pow_eq_pow_mod_of_pow_eq_one hr, pow_add]

private lemma mul_pow_inv_fin_sub_eq {K : Type*} [Field K] {n : ℕ} [NeZero n] {r : K}
    (hr : r ≠ 0) (hrn : r ^ n = 1) (s t : Fin n) :
    r ^ (s : ℕ) * (r⁻¹) ^ (t : ℕ) = (r⁻¹) ^ ((t - s : Fin n) : ℕ) := by
  have hinvn : (r⁻¹) ^ n = 1 := by rw [inv_pow, hrn, inv_one]
  have ht : t = s + (t - s) := (add_sub_cancel s t).symm
  conv_lhs => rhs; rw [ht, pow_add_fin_of_pow_eq_one hinvn]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul]

private lemma inv_pow_mul_pow_fin_sub_eq {K : Type*} [Field K] {n : ℕ} [NeZero n] {r : K}
    (hr : r ≠ 0) (hrn : r ^ n = 1) (s t : Fin n) :
    (r⁻¹) ^ (s : ℕ) * r ^ (t : ℕ) = r ^ ((t - s : Fin n) : ℕ) := by
  have ht : t = s + (t - s) := (add_sub_cancel s t).symm
  conv_lhs => rhs; rw [ht, pow_add_fin_of_pow_eq_one hrn]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr, one_pow, one_mul]

private lemma sum_pow_fin_eq_zero_of_ne_one {K : Type*} [Field K] {n : ℕ} {ζ : K}
    (hζn : ζ ^ n = 1) (hζ : ζ ≠ 1) :
    ∑ k : Fin n, ζ ^ (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) n, geom_sum_eq hζ n, hζn, sub_self, zero_div]

/-- **Cline–Plemmons–Worm theorem over arbitrary `*`-fields**: if `K` is a `*`-field with
`(n : K) ≠ 0`, `ω` is a primitive `n`-th root of unity with `star ω = ω⁻¹`, and `lam` satisfies
`lam ^ n = 1` and `star lam = lam⁻¹`, then `rowCirculant (circulantPinvFirstRow a ω lam)` is a
Moore–Penrose `{1,2,3,4}`-inverse of `rowCirculant a`. -/
theorem isMoorePenroseInverse_rowCirculant_of_primitiveRoot
    {K : Type*} [Field K] [StarRing K] {n : ℕ} [NeZero n] (hn : (n : K) ≠ 0)
    {ω lam : K} (hω : IsPrimitiveRoot ω n) (hlam : lam ^ n = 1)
    (hωs : star ω = ω⁻¹) (hlams : star lam = lam⁻¹) (a : Fin n → K) :
    IsMoorePenroseInverse (rowCirculant a)
      (rowCirculant (circulantPinvFirstRow a ω lam)) := by
  classical
  let r : Fin n → K := fun j ↦ lam * ω ^ (j : ℕ)
  have hω_ne : ω ≠ 0 := hω.ne_zero (NeZero.ne n)
  have hlam_ne : lam ≠ 0 := fun h ↦ by
    simp [h, NeZero.ne n] at hlam
  have hr_ne : ∀ j : Fin n, r j ≠ 0 := fun j ↦
    mul_ne_zero hlam_ne (pow_ne_zero _ hω_ne)
  have hr_pow : ∀ j : Fin n, (r j) ^ n = 1 := fun j ↦ by
    dsimp only [r]
    rw [mul_pow, hlam, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, hω.pow_eq_one, one_pow, mul_one]
  have hr_star : ∀ j : Fin n, star (r j) = (r j)⁻¹ := fun j ↦ by
    dsimp only [r]
    rw [star_mul, star_pow, hωs, hlams, inv_pow, mul_comm, mul_inv]
  let W : Matrix (Fin n) (Fin n) K := Matrix.of fun k j ↦ (r j) ^ (k : ℕ)
  have hWhW : Wᴴ * W = (n : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    ext j m
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hprod : star (r j) * r m = ω ^ ((m - j : Fin n) : ℕ) := by
      rw [hr_star j]
      dsimp only [r]
      rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hlam_ne, one_mul, ← inv_pow]
      exact inv_pow_mul_pow_fin_sub_eq hω_ne hω.pow_eq_one j m
    have hsum : ∑ k : Fin n, Wᴴ j k * W k m =
        ∑ k : Fin n, (ω ^ ((m - j : Fin n) : ℕ)) ^ (k : ℕ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, star_pow, ← mul_pow, hprod]
    rw [hsum]
    by_cases hjm : j = m
    · subst hjm
      simp
    · rw [ite_eq_right hjm, mul_zero]
      set d : ℕ := ((m - j : Fin n) : ℕ)
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
        hjm (sub_eq_zero.mp (Fin.ext hd0)).symm
      have hd_lt : d < n := (m - j).isLt
      have hζn : (ω ^ d) ^ n = 1 := by
        rw [← pow_mul, mul_comm d n, pow_mul, hω.pow_eq_one, one_pow]
      have hζne : ω ^ d ≠ 1 := fun h1 ↦
        Nat.not_dvd_of_pos_of_lt hd_pos hd_lt ((hω.pow_eq_one_iff_dvd d).mp h1)
      exact sum_pow_fin_eq_zero_of_ne_one hζn hζne
  let U_inv : Matrix (Fin n) (Fin n) K := (n : K)⁻¹ • Wᴴ
  have hUW : U_inv * W = 1 := by
    rw [Matrix.smul_mul, hWhW, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hWU : W * U_inv = 1 := by
    have hdet : IsUnit W.det := isUnit_iff_exists_inv.mpr
      ⟨U_inv.det, by rw [mul_comm, ← Matrix.det_mul, hUW, Matrix.det_one]⟩
    have hUeq : U_inv = W⁻¹ := by
      calc U_inv = U_inv * (W * W⁻¹) := by rw [Matrix.mul_nonsing_inv W hdet, Matrix.mul_one]
        _ = (U_inv * W) * W⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = W⁻¹ := by rw [hUW, Matrix.one_mul]
    rw [hUeq, Matrix.mul_nonsing_inv W hdet]
  let μ : Fin n → K := fun j ↦ (circulantPoly a).eval (r j)
  let β : Fin n → K := fun j ↦ if μ j = 0 then 0 else (μ j)⁻¹
  have hAW : rowCirculant a * W = W * Matrix.diagonal μ := by
    ext i j
    have heig := congrFun (rowCirculant_mulVec_pow (hr_pow j) a) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    change ∑ k : Fin n, rowCirculant a i k * (r j) ^ (k : ℕ) = (r j) ^ (i : ℕ) * μ j
    rw [heig, mul_comm]
  have hA_eq : rowCirculant a = W * Matrix.diagonal μ * U_inv := by
    calc rowCirculant a = rowCirculant a * (W * U_inv) := by rw [hWU, Matrix.mul_one]
      _ = (rowCirculant a * W) * U_inv := (Matrix.mul_assoc _ _ _).symm
      _ = W * Matrix.diagonal μ * U_inv := by rw [hAW]
  have hP_eq : rowCirculant (circulantPinvFirstRow a ω lam) = W * Matrix.diagonal β * U_inv := by
    ext s t
    rw [rowCirculant_apply, circulantPinvFirstRow_def]
    change (n : K)⁻¹ * ∑ j : Fin n, β j * ((r j)⁻¹) ^ ((t - s : Fin n) : ℕ) =
      (W * Matrix.diagonal β * ((n : K)⁻¹ • Wᴴ)) s t
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, W, Matrix.of_apply, star_pow,
      hr_star j]
    rw [← mul_pow_inv_fin_sub_eq (hr_ne j) (hr_pow j) s t]
    ring
  have hmul_diag : ∀ d₁ d₂ : Fin n → K,
      (W * Matrix.diagonal d₁ * U_inv) * (W * Matrix.diagonal d₂ * U_inv) =
        W * Matrix.diagonal (d₁ * d₂) * U_inv := fun d₁ d₂ ↦ by
    calc (W * Matrix.diagonal d₁ * U_inv) * (W * Matrix.diagonal d₂ * U_inv)
        = W * Matrix.diagonal d₁ * (U_inv * W) * Matrix.diagonal d₂ * U_inv := by
          simp only [Matrix.mul_assoc]
      _ = W * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * U_inv := by
          rw [hUW, Matrix.mul_one, ← Matrix.mul_assoc W (Matrix.diagonal d₁)]
      _ = W * Matrix.diagonal (d₁ * d₂) * U_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          rfl
  have hherm_diag : ∀ d : Fin n → K, (∀ j, star (d j) = d j) →
      (W * Matrix.diagonal d * U_inv).IsHermitian := fun d hd ↦ by
    change (W * Matrix.diagonal d * ((n : K)⁻¹ • Wᴴ))ᴴ =
      W * Matrix.diagonal d * ((n : K)⁻¹ • Wᴴ)
    have hdiagH : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hd]
      · simp [Matrix.conjTranspose_apply, hij, eq_comm]
    have hn_star : star ((n : K)⁻¹) = (n : K)⁻¹ := by simp
    rw [Matrix.mul_smul, Matrix.conjTranspose_smul, hn_star, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiagH, Matrix.mul_assoc,
      ← Matrix.mul_smul]
  have hμβμ : μ * β * μ = μ := by
    ext j; dsimp only [Pi.mul_apply, β]; by_cases h : μ j = 0 <;> simp [h]
  have hβμβ : β * μ * β = β := by
    ext j; dsimp only [Pi.mul_apply, β]; by_cases h : μ j = 0 <;> simp [h]
  have hstar_μβ : ∀ j, star ((μ * β) j) = (μ * β) j := fun j ↦ by
    dsimp only [Pi.mul_apply, β]; by_cases h : μ j = 0 <;> simp [h]
  have hstar_βμ : ∀ j, star ((β * μ) j) = (β * μ) j := fun j ↦ by
    dsimp only [Pi.mul_apply, β]; by_cases h : μ j = 0 <;> simp [h]
  rw [isMoorePenroseInverse_iff, hA_eq, hP_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul_diag, hmul_diag, hμβμ]
  · rw [hmul_diag, hmul_diag, hβμβ]
  · rw [hmul_diag]
    exact hherm_diag (μ * β) hstar_μβ
  · rw [hmul_diag]
    exact hherm_diag (β * μ) hstar_βμ

private lemma natCast_ne_zero_of_starOrderedField {K : Type*} [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] (n : ℕ) [NeZero n] : (n : K) ≠ 0 := by
  have h1 : (0 : K) < 1 := lt_of_le_of_ne (by simp) zero_ne_one
  have hpos : ∀ m : ℕ, (0 : K) < ((m + 1 : ℕ) : K) := fun m ↦ by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one]
      exact add_pos ih h1
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  exact (hpos m).ne'

/-- **Cline–Plemmons–Worm theorem over star-ordered fields**: over any star-ordered field `K`
containing a primitive `n`-th root of unity `ω` with `star ω = ω⁻¹` and any `lam` satisfying
`lam ^ n = 1` and `star lam = lam⁻¹`, the canonical Moore–Penrose pseudoinverse of `rowCirculant a`
is `rowCirculant (circulantPinvFirstRow a ω lam)`. -/
theorem pinv_rowCirculant_eq_of_primitiveRoot
    {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]
    {n : ℕ} [NeZero n] {ω lam : K} (hω : IsPrimitiveRoot ω n) (hlam : lam ^ n = 1)
    (hωs : star ω = ω⁻¹) (hlams : star lam = lam⁻¹) (a : Fin n → K) :
    (rowCirculant a).pinv = rowCirculant (circulantPinvFirstRow a ω lam) :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_rowCirculant_of_primitiveRoot
      (natCast_ne_zero_of_starOrderedField n) hω hlam hωs hlams a)

end GeneralFieldMoorePenrose

/-! ### 3. Complex and real Fourier specializations -/

section ComplexAndReal

private lemma star_exp_two_pi_I_div (n : ℕ) :
    star (Complex.exp (2 * Real.pi * Complex.I / n)) =
      (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Explicit Moore–Penrose pseudoinverse of a complex `n × n` row-circulant matrix using
`ω = exp (2 * π * I / n)` and an arbitrary unitary `n`-th root shift `lam`. -/
theorem pinv_rowCirculant_complex_of_root {n : ℕ} [NeZero n] (a : Fin n → ℂ)
    {lam : ℂ} (hlam : lam ^ n = 1) (hlams : star lam = lam⁻¹) :
    (rowCirculant a).pinv =
      rowCirculant (circulantPinvFirstRow a (Complex.exp (2 * Real.pi * Complex.I / n)) lam) :=
  pinv_rowCirculant_eq_of_primitiveRoot
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)) hlam (star_exp_two_pi_I_div n) hlams a

/-- Explicit Moore–Penrose pseudoinverse of a complex `n × n` row-circulant matrix using
`ω = exp (2 * π * I / n)` and `lam = 1`. -/
theorem pinv_rowCirculant_complex {n : ℕ} [NeZero n] (a : Fin n → ℂ) :
    (rowCirculant a).pinv =
      rowCirculant (circulantPinvFirstRow a (Complex.exp (2 * Real.pi * Complex.I / n)) 1) :=
  pinv_rowCirculant_complex_of_root a (one_pow n) (by simp)

private lemma map_ofReal_mul {m p q : Type*} [Fintype p]
    (A : Matrix m p ℝ) (B : Matrix p q ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_conjTranspose {m p : Type*} (A : Matrix m p ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᴴ.map Complex.ofReal := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private lemma isMoorePenroseInverse_map_ofReal {m p : Type*} [Fintype m] [Fintype p]
    {A : Matrix m p ℝ} {G : Matrix p m ℝ} (h : IsMoorePenroseInverse A G) :
    IsMoorePenroseInverse (A.map Complex.ofReal) (G.map Complex.ofReal) := by
  rw [isMoorePenroseInverse_iff] at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_ofReal_mul, ← map_ofReal_mul, h.1]
  · rw [← map_ofReal_mul, ← map_ofReal_mul, h.2.1]
  · rw [← map_ofReal_mul, IsHermitian, map_ofReal_conjTranspose, h.2.2.1.eq]
  · rw [← map_ofReal_mul, IsHermitian, map_ofReal_conjTranspose, h.2.2.2.eq]

private lemma pinv_rowCirculant_map_complex {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {ω lam : ℂ} (hω : IsPrimitiveRoot ω n) (hlam : lam ^ n = 1)
    (hωs : star ω = ω⁻¹) (hlams : star lam = lam⁻¹) :
    (rowCirculant a).pinv.map Complex.ofReal =
      rowCirculant (circulantPinvFirstRow (Complex.ofReal ∘ a) ω lam) := by
  have hMP := isMoorePenroseInverse_map_ofReal (isMoorePenroseInverse_pinv (rowCirculant a))
  have hmap : (rowCirculant a).map Complex.ofReal = rowCirculant (Complex.ofReal ∘ a) :=
    map_rowCirculant a Complex.ofReal
  rw [hmap] at hMP
  rw [hMP.eq_pinv, pinv_rowCirculant_eq_of_primitiveRoot hω hlam hωs hlams]

/-- Explicit real Moore–Penrose pseudoinverse formula for a real `n × n` row-circulant matrix
with respect to any complex primitive `n`-th root of unity `ω` and unitary `n`-th root `lam`. -/
theorem pinv_rowCirculant_real {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {ω lam : ℂ} (hω : IsPrimitiveRoot ω n) (hlam : lam ^ n = 1)
    (hωs : star ω = ω⁻¹) (hlams : star lam = lam⁻¹) :
    (rowCirculant a).pinv =
      rowCirculant (fun i ↦ (circulantPinvFirstRow (Complex.ofReal ∘ a) ω lam i).re) := by
  have hC := pinv_rowCirculant_map_complex a hω hlam hωs hlams
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i j).re) hC
  simpa only [Matrix.map_apply, Complex.ofReal_re, rowCirculant_apply] using hij

/-- Complexified first-row equality `(rowCirculant a).pinv 0 i = circulantPinvFirstRow ...` for
a real `n × n` row-circulant matrix. -/
theorem ofReal_pinv_rowCirculant_zero {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {ω lam : ℂ} (hω : IsPrimitiveRoot ω n) (hlam : lam ^ n = 1)
    (hωs : star ω = ω⁻¹) (hlams : star lam = lam⁻¹) (i : Fin n) :
    ((rowCirculant a).pinv 0 i : ℂ) = circulantPinvFirstRow (Complex.ofReal ∘ a) ω lam i := by
  have hC := pinv_rowCirculant_map_complex a hω hlam hωs hlams
  have h0i := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M 0 i) hC
  simpa only [Matrix.map_apply, rowCirculant_row_zero] using h0i

/-- Specialization of `Matrix.pinv_rowCirculant_real` to `ω = exp (2 * π * I / n)` and
`lam = 1`. -/
theorem pinv_rowCirculant_real_exp {n : ℕ} [NeZero n] (a : Fin n → ℝ) :
    (rowCirculant a).pinv =
      rowCirculant (fun i ↦
        (circulantPinvFirstRow (Complex.ofReal ∘ a)
          (Complex.exp (2 * Real.pi * Complex.I / n)) 1 i).re) :=
  pinv_rowCirculant_real a (Complex.isPrimitiveRoot_exp n (NeZero.ne n)) (one_pow n)
    (star_exp_two_pi_I_div n) (by simp)

/-- Specialization of `Matrix.ofReal_pinv_rowCirculant_zero` to `ω = exp (2 * π * I / n)` and
`lam = 1`. -/
theorem ofReal_pinv_rowCirculant_zero_exp {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i : Fin n) :
    ((rowCirculant a).pinv 0 i : ℂ) =
      circulantPinvFirstRow (Complex.ofReal ∘ a)
        (Complex.exp (2 * Real.pi * Complex.I / n)) 1 i :=
  ofReal_pinv_rowCirculant_zero a (Complex.isPrimitiveRoot_exp n (NeZero.ne n)) (one_pow n)
    (star_exp_two_pi_I_div n) (by simp) i

end ComplexAndReal

/-! ### 4. Concrete singular witnesses -/

section Witnesses

/-- Concrete witness: the rank-`2` singular `3 × 3` real circulant Laplacian
`rowCirculant ![2, -1, -1]` has Moore–Penrose pseudoinverse `rowCirculant ![2 / 9, -1 / 9, -1 / 9]`.
-/
theorem pinv_rowCirculant_fin3_laplacian_witness :
    let a : Fin 3 → ℝ := ![2, -1, -1]
    let p : Fin 3 → ℝ := ![2 / 9, -1 / 9, -1 / 9]
    (rowCirculant a).det = 0 ∧ (rowCirculant a).rank = 2 ∧
      (rowCirculant a).pinv = rowCirculant p := by
  intro a p
  have hap : rowCirculant a * rowCirculant p = rowCirculant ![(2 / 3 : ℝ), -1 / 3, -1 / 3] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [a, p, rowCirculant_apply] <;> norm_num
  have hpa : rowCirculant p * rowCirculant a = rowCirculant ![(2 / 3 : ℝ), -1 / 3, -1 / 3] := by
    rw [rowCirculant_mul_comm]
    exact hap
  have hsymm : (rowCirculant ![(2 / 3 : ℝ), -1 / 3, -1 / 3]).IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [rowCirculant_apply]
  have hMP : IsMoorePenroseInverse (rowCirculant a) (rowCirculant p) := by
    rw [isMoorePenroseInverse_iff, hap, hpa]
    refine ⟨?_, ?_, hsymm, hsymm⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [a, rowCirculant_apply] <;> norm_num
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [p, rowCirculant_apply] <;> norm_num
  have hpinv : (rowCirculant a).pinv = rowCirculant p :=
    pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  have hdet : (rowCirculant a).det = 0 := by
    have hmul : rowCirculant a *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
      ext i
      rw [mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp [a, rowCirculant_apply] <;> norm_num
    by_contra hne
    have h1 : (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
      calc (fun _ : Fin 3 ↦ (1 : ℝ))
          = (rowCirculant a)⁻¹ *ᵥ (rowCirculant a *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ))) := by
            rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne), one_mulVec]
        _ = 0 := by rw [hmul, mulVec_zero]
    have h0 := congrFun h1 0
    norm_num at h0
  have hrank : (rowCirculant a).rank = 2 := by
    classical
    have hmul : rowCirculant a *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
      ext i
      rw [mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp [a, rowCirculant_apply] <;> norm_num
    have hle : (rowCirculant a).rank ≤ 2 := by
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (rowCirculant a).mulVecLin) := by
        by_contra h0
        have hzero : Module.finrank ℝ (LinearMap.ker (rowCirculant a).mulVecLin) = 0 :=
          Nat.eq_zero_of_not_pos h0
        have hbot : LinearMap.ker (rowCirculant a).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp hzero
        have hmem : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ LinearMap.ker (rowCirculant a).mulVecLin := hmul
        rw [hbot, Submodule.mem_bot] at hmem
        have hval := congrFun hmem 0
        norm_num at hval
      have hrn := LinearMap.finrank_range_add_finrank_ker (rowCirculant a).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      omega
    have hge : 2 ≤ (rowCirculant a).rank := by
      have hsub : (rowCirculant a).submatrix (Fin.castLE (by decide) : Fin 2 → Fin 3)
          (Fin.castLE (by decide) : Fin 2 → Fin 3) = Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a, rowCirculant_apply]
      have hsub_det : (Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]).det ≠ 0 := by
        rw [Matrix.det_fin_two]
        norm_num
      have hsub_unit : IsUnit (Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hsub_det)
      have hsub_rank : (Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]).rank = 2 := by
        rw [Matrix.rank_of_isUnit _ hsub_unit, Fintype.card_fin]
      calc 2 = (Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]).rank := hsub_rank.symm
        _ = ((rowCirculant a).submatrix (Fin.castLE (by decide) : Fin 2 → Fin 3)
            (Fin.castLE (by decide) : Fin 2 → Fin 3)).rank := by rw [hsub]
        _ ≤ (rowCirculant a).rank := Matrix.rank_submatrix_le _ _ _
    omega
  exact ⟨hdet, hrank, hpinv⟩

/-- Concrete witness: the nonzero singular `2 × 2` complex circulant matrix `rowCirculant ![1, 1]`
has `circulantPinvFirstRow (![1, 1] : Fin 2 → ℂ) (-1) 1 = ![1 / 4, 1 / 4]` and
Moore–Penrose pseudoinverse `rowCirculant ![1 / 4, 1 / 4]`. -/
theorem pinv_rowCirculant_fin2_ones_witness :
    let a : Fin 2 → ℂ := ![1, 1]
    let p : Fin 2 → ℂ := ![1 / 4, 1 / 4]
    rowCirculant a ≠ 0 ∧ (rowCirculant a).det = 0 ∧ (rowCirculant a).rank = 1 ∧
      circulantPinvFirstRow a (-1) 1 = p ∧ (rowCirculant a).pinv = rowCirculant p := by
  intro a p
  have hω : IsPrimitiveRoot (-1 : ℂ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso
      have hneg : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hneg] at hl
      norm_num at hl
  have hfirst : circulantPinvFirstRow a (-1) 1 = p := by
    ext i
    rw [circulantPinvFirstRow_def]
    dsimp only
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [a, p, eval_circulantPoly, Fin.sum_univ_two] <;> norm_num
  have hpinv : (rowCirculant a).pinv = rowCirculant p := by
    rw [← hfirst]
    exact pinv_rowCirculant_eq_of_primitiveRoot hω (one_pow 2) (by simp) (by simp) a
  have hne : rowCirculant a ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp [a, rowCirculant_apply] at h00
  have hdet : (rowCirculant a).det = 0 := by
    rw [det_rowCirculant, Matrix.det_fin_two]
    simp [a, Matrix.circulant_apply]
  have hrank : (rowCirculant a).rank = 1 := by
    classical
    have h1 : (circulantPoly a).natDegree = 1 := by
      have hpoly : circulantPoly a = Polynomial.X + 1 := by
        rw [circulantPoly_def, Fin.sum_univ_two]
        simp [a]
        ring
      rw [hpoly]
      compute_degree!
    have hdvd : circulantPoly a ∣ (Polynomial.X ^ 2 - 1 : ℂ[X]) := by
      have hpoly : circulantPoly a = Polynomial.X + 1 := by
        rw [circulantPoly_def, Fin.sum_univ_two]
        simp [a]
        ring
      rw [hpoly]
      exact ⟨Polynomial.X - 1, by ring⟩
    have hgcd_deg :
        (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ 2 - 1)).natDegree = 1 := by
      have hne_poly : circulantPoly a ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at h1; omega
      have h1d : EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ 2 - 1) ∣ circulantPoly a :=
        EuclideanDomain.gcd_dvd_left _ _
      have h2d : circulantPoly a ∣ EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ 2 - 1) :=
        EuclideanDomain.dvd_gcd dvd_rfl hdvd
      have hne_gcd : EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ 2 - 1) ≠ 0 :=
        fun h0 ↦ hne_poly (zero_dvd_iff.mp (h0 ▸ h1d))
      have hle1 := Polynomial.natDegree_le_of_dvd h1d hne_poly
      have hle2 := Polynomial.natDegree_le_of_dvd h2d hne_gcd
      omega
    rw [rank_rowCirculant_eq_sub_natDegree_gcd, hgcd_deg]
  exact ⟨hne, hdet, hrank, hfirst, hpinv⟩

end Witnesses

end Matrix
