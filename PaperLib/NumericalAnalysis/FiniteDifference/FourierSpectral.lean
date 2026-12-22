module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Order.Star.Real

/-!
# Periodic Fourier Spectral Differentiation Matrices and Plancherel Norm Bounds

Periodic pseudospectral differentiation operators on `ZMod N` uniformly for `N : ℕ` with
`[NeZero N]`, built on `ZMod.dft`, `ZMod.stdAddChar`, and the cyclic Parseval–Plancherel theory
in `PaperLib.Analysis.Fourier.CyclicPlancherel`:

1. **Centered Fourier wavenumbers (`Matrix.fourierSignedFreq1`, `Matrix.fourierSignedFreq2`)**:
   parity laws, `≤ N / 2` bounds, and exact integer-mode recovery.
2. **Physical-space Fourier multiplier matrices (`Matrix.fourierMultiplierMatrix`,
   `Matrix.realFourierMultiplierMatrix`)**: exact `ZMod.dft` diagonalization, multiplicative law,
   transpose/adjoint laws, conjugate-symmetry reality, and Plancherel `ℓ²` operator-norm bounds.
3. **Canonical spectral differentiation matrices (`Matrix.fourierDiffMatrix1`,
   `Matrix.fourierDiffMatrix2`)**: real DFT diagonalization, skew-symmetry of $D_x$, symmetry,
   negative semidefiniteness, Plancherel energy, and constant kernel of $D_{xx}$, odd-$N$ squaring
   $D_x^2 = D_{xx}$, and exact differentiation of `Matrix.gridCos` and `Matrix.gridSin`.
4. **Euclidean operators, dissipativity, spectral norms, and witnesses**:
   `Matrix.fourierDiffCLM1`, `Matrix.fourierDiffCLM2`, dissipativity, Plancherel norm bounds
   (`≤ N / 2`, `≤ (N / 2)^2`), exact even-`N` Nyquist attainment via `Matrix.nyquistVec`, and
   concrete `N = 2, 3, 4` witnesses.

## Main declarations

* `Matrix.fourierSignedFreq1`, `Matrix.fourierSignedFreq1_neg`, `Matrix.abs_fourierSignedFreq1_le`,
  `Matrix.fourierSignedFreq1_intCast`, `Matrix.fourierSignedFreq2`,
  `Matrix.sq_fourierSignedFreq2_neg`, `Matrix.abs_fourierSignedFreq2_le`,
  `Matrix.sq_fourierSignedFreq2_intCast`, `Matrix.fourierMultiplierMatrix`,
  `Matrix.dft_fourierMultiplierMatrix_mulVec`, `Matrix.fourierMultiplierMatrix_mul`,
  `Matrix.fourierMultiplierMatrix_im_eq_zero`, `Matrix.realFourierMultiplierMatrix`,
  `Matrix.realFourierMultiplierMatrix_map_ofReal`, `Matrix.dft_realFourierMultiplierMatrix_mulVec`,
  `Matrix.norm_toEuclideanCLM_realFourierMultiplierMatrix_le`.
* `Matrix.fourierDiffMatrix1`, `Matrix.fourierDiffMatrix2`, `Matrix.dft_fourierDiffMatrix1_mulVec`,
  `Matrix.dft_fourierDiffMatrix2_mulVec`, `Matrix.transpose_fourierDiffMatrix1`,
  `Matrix.dotProduct_fourierDiffMatrix1_mulVec`, `Matrix.isSymm_fourierDiffMatrix2`,
  `Matrix.dotProduct_fourierDiffMatrix2_mulVec_eq_sum_dft`,
  `Matrix.dotProduct_fourierDiffMatrix2_mulVec_nonpos`, `Matrix.posSemidef_neg_fourierDiffMatrix2`,
  `Matrix.fourierDiffMatrix2_mulVec_eq_zero_iff`, `Matrix.gridCos`, `Matrix.gridSin`,
  `Matrix.fourierDiffMatrix1_mulVec_gridSin`, `Matrix.fourierDiffMatrix1_mulVec_gridCos`,
  `Matrix.fourierDiffMatrix2_mulVec_gridCos`, `Matrix.fourierDiffMatrix2_mulVec_gridSin`.
* `Matrix.fourierDiffCLM1`, `Matrix.fourierDiffCLM2`, `Matrix.inner_neg_fourierDiffCLM1_self`,
  `Matrix.inner_fourierDiffCLM2_self_nonpos`, `Matrix.norm_fourierDiffCLM1_le`,
  `Matrix.norm_fourierDiffCLM2_le`, `Matrix.nyquistVec`,
  `Matrix.fourierDiffMatrix2_mulVec_nyquistVec`, `Matrix.le_norm_fourierDiffCLM2_of_even`,
  `Matrix.norm_fourierDiffCLM2_of_even`, `Matrix.fourierSpectral_two_witness`,
  `Matrix.fourierSpectral_three_witness`, `Matrix.fourierSpectral_four_witness`.

## References

* César Herrera, John Driscoll, Sigal Gottlieb, Zachary J. Grant, Tej Sai Kakumanu, et al.,
  *Performance Evaluation of Stabilized Corrections for Mixed Precision Runge--Kutta Methods*,
  arXiv:2607.10967 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ZMod

namespace Matrix

/-! ### 1. Centered Fourier Wavenumbers on `ZMod N` -/

section CenteredFrequencies

/-- Centered first-order Fourier wavenumber on `ZMod N`: maps `k` to `k.val` when `2 * k.val < N`,
to `0` at the even Nyquist mode `2 * k.val = N`, and to `k.val - N` when `2 * k.val > N`. -/
def fourierSignedFreq1 (N : ℕ) (k : ZMod N) : ℤ :=
  if 2 * k.val < N then (k.val : ℤ) else if 2 * k.val = N then 0 else (k.val : ℤ) - N

theorem fourierSignedFreq1_def (N : ℕ) : fourierSignedFreq1 N = fun k : ZMod N ↦
    if 2 * k.val < N then (k.val : ℤ) else if 2 * k.val = N then 0 else (k.val : ℤ) - N := rfl

@[simp]
theorem fourierSignedFreq1_zero (N : ℕ) [NeZero N] : fourierSignedFreq1 N 0 = 0 := by
  simp [fourierSignedFreq1_def, NeZero.pos N]

/-- Odd parity of `Matrix.fourierSignedFreq1`:
`fourierSignedFreq1 N (-k) = -fourierSignedFreq1 N k`. -/
@[simp, grind =]
theorem fourierSignedFreq1_neg (N : ℕ) [NeZero N] (k : ZMod N) :
    fourierSignedFreq1 N (-k) = -fourierSignedFreq1 N k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hlt : k.val < N := ZMod.val_lt k
    have hneg : (-k).val = N - k.val := by rw [ZMod.neg_val, ite_eq_right hk]
    rw [fourierSignedFreq1_def]; dsimp only; rw [hneg]; split_ifs <;> omega

/-- Zero-value characterization of `Matrix.fourierSignedFreq1`. -/
theorem fourierSignedFreq1_eq_zero_iff (N : ℕ) [NeZero N] (k : ZMod N) :
    fourierSignedFreq1 N k = 0 ↔ k = 0 ∨ 2 * k.val = N := by
  have hN : 0 < N := NeZero.pos N; have hlt : k.val < N := ZMod.val_lt k
  rw [← ZMod.val_eq_zero k, fourierSignedFreq1_def]; dsimp only; split_ifs <;> omega

private lemma two_mul_abs_fourierSignedFreq1_lt (N : ℕ) [NeZero N] (k : ZMod N) :
    2 * |fourierSignedFreq1 N k| < (N : ℤ) := by
  have hlt : k.val < N := ZMod.val_lt k; have hN : 0 < N := NeZero.pos N
  rw [fourierSignedFreq1_def]; dsimp only; split_ifs
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
  · rw [abs_zero]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Integer half-grid bound for `Matrix.fourierSignedFreq1`: `|κ₁(k)| ≤ N / 2`. -/
theorem abs_fourierSignedFreq1_le (N : ℕ) [NeZero N] (k : ZMod N) :
    |fourierSignedFreq1 N k| ≤ (N : ℤ) / 2 := by
  have := two_mul_abs_fourierSignedFreq1_lt N k; omega

/-- Exact recovery of integer wavenumbers strictly below Nyquist:
`2 * |m| < N → fourierSignedFreq1 N (m : ZMod N) = m`. -/
theorem fourierSignedFreq1_intCast (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| < (N : ℤ)) :
    fourierSignedFreq1 N (m : ZMod N) = m := by
  have hnat (n : ℤ) (hn0 : 0 ≤ n) (hn : 2 * n < (N : ℤ)) : fourierSignedFreq1 N (n : ZMod N) = n :=
    by obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
       rw [fourierSignedFreq1_def]; dsimp only
       rw [Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]; split_ifs <;> omega
  by_cases hm0 : 0 ≤ m
  · exact hnat m hm0 (by rwa [abs_of_nonneg hm0] at hm)
  · rw [abs_of_neg (by omega)] at hm
    have h := hnat (-m) (by omega) hm; rw [Int.cast_neg, fourierSignedFreq1_neg] at h; omega

/-- Centered second-order Fourier wavenumber on `ZMod N`: maps `k` to `k.val` when `2 * k.val ≤ N`,
retaining the positive Nyquist mode `+N/2`, and to `k.val - N` when `2 * k.val > N`. -/
def fourierSignedFreq2 (N : ℕ) (k : ZMod N) : ℤ :=
  if 2 * k.val ≤ N then (k.val : ℤ) else (k.val : ℤ) - N

theorem fourierSignedFreq2_def (N : ℕ) : fourierSignedFreq2 N = fun k : ZMod N ↦
    if 2 * k.val ≤ N then (k.val : ℤ) else (k.val : ℤ) - N := rfl

@[simp]
theorem fourierSignedFreq2_zero (N : ℕ) : fourierSignedFreq2 N 0 = 0 := by
  simp [fourierSignedFreq2_def]

/-- Even parity of `(fourierSignedFreq2 N k) ^ 2`. -/
@[simp, grind =]
theorem sq_fourierSignedFreq2_neg (N : ℕ) [NeZero N] (k : ZMod N) :
    (fourierSignedFreq2 N (-k)) ^ 2 = (fourierSignedFreq2 N k) ^ 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hlt : k.val < N := ZMod.val_lt k
    have hneg : (-k).val = N - k.val := by rw [ZMod.neg_val, ite_eq_right hk]
    rw [fourierSignedFreq2_def]; dsimp only; rw [hneg]; split_ifs
    · rw [show N - k.val = k.val by omega]
    · rw [Nat.cast_sub hlt.le]; ring
    · rw [Nat.cast_sub hlt.le]; ring
    · omega

/-- Zero-value characterization of `Matrix.fourierSignedFreq2`. -/
theorem fourierSignedFreq2_eq_zero_iff (N : ℕ) [NeZero N] (k : ZMod N) :
    fourierSignedFreq2 N k = 0 ↔ k = 0 := by
  have hlt : k.val < N := ZMod.val_lt k
  rw [← ZMod.val_eq_zero k, fourierSignedFreq2_def]; dsimp only; split_ifs <;> omega

private lemma two_mul_abs_fourierSignedFreq2_le (N : ℕ) [NeZero N] (k : ZMod N) :
    2 * |fourierSignedFreq2 N k| ≤ (N : ℤ) := by
  have hlt : k.val < N := ZMod.val_lt k
  rw [fourierSignedFreq2_def]; dsimp only; split_ifs
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Integer half-grid bound for `Matrix.fourierSignedFreq2`: `|κ₂(k)| ≤ N / 2`. -/
theorem abs_fourierSignedFreq2_le (N : ℕ) [NeZero N] (k : ZMod N) :
    |fourierSignedFreq2 N k| ≤ (N : ℤ) / 2 := by
  have := two_mul_abs_fourierSignedFreq2_le N k; omega

/-- Exact squared recovery of integer wavenumbers up to Nyquist:
`2 * |m| ≤ N → (fourierSignedFreq2 N (m : ZMod N)) ^ 2 = m ^ 2`. -/
theorem sq_fourierSignedFreq2_intCast (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| ≤ (N : ℤ)) :
    (fourierSignedFreq2 N (m : ZMod N)) ^ 2 = m ^ 2 := by
  have hN : 0 < N := NeZero.pos N
  have hnat (n : ℤ) (hn0 : 0 ≤ n) (hn : 2 * n ≤ (N : ℤ)) : fourierSignedFreq2 N (n : ZMod N) = n :=
    by obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
       rw [fourierSignedFreq2_def]; dsimp only
       rw [Int.cast_natCast, ZMod.val_natCast_of_lt (by omega), ite_eq_left (by omega)]
  by_cases hm0 : 0 ≤ m
  · rw [hnat m hm0 (by rwa [abs_of_nonneg hm0] at hm)]
  · rw [abs_of_neg (by omega)] at hm
    have h := hnat (-m) (by omega) hm; rw [Int.cast_neg] at h
    rw [← sq_fourierSignedFreq2_neg, h]; ring

/-- For odd `N`, the first- and second-order centered wavenumbers coincide pointwise. -/
theorem fourierSignedFreq1_eq_fourierSignedFreq2_of_odd {N : ℕ} [NeZero N] (hodd : Odd N)
    (k : ZMod N) : fourierSignedFreq1 N k = fourierSignedFreq2 N k := by
  rw [fourierSignedFreq1_def, fourierSignedFreq2_def]; dsimp only
  rcases hodd with ⟨m, rfl⟩; split_ifs <;> omega

end CenteredFrequencies

/-! ### 2. Physical-Space Fourier Multiplier Matrices -/

section FourierMultipliers

/-- Complex physical-space Fourier multiplier matrix on `ZMod N` with symbol `σ : ZMod N → ℂ`,
defined entrywise by `(i, j) ↦ N⁻¹ * ∑ k, ZMod.stdAddChar ((i - j) * k) * σ k`. -/
noncomputable def fourierMultiplierMatrix (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j ↦ (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar ((i - j) * k) * σ k

theorem fourierMultiplierMatrix_def (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) :
    fourierMultiplierMatrix N σ =
      Matrix.of fun i j ↦ (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar ((i - j) * k) * σ k := rfl

@[simp, grind =]
theorem fourierMultiplierMatrix_apply (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) (i j : ZMod N) :
    fourierMultiplierMatrix N σ i j =
      (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar ((i - j) * k) * σ k := rfl

/-- Action of `Matrix.fourierMultiplierMatrix N σ` as inverse DFT:
`M_N(σ) *ᵥ z = 𝓕⁻ (fun k ↦ σ k * 𝓕 z k)`. -/
theorem fourierMultiplierMatrix_mulVec_eq_invDFT (N : ℕ) [NeZero N] (σ : ZMod N → ℂ)
    (z : ZMod N → ℂ) :
    fourierMultiplierMatrix N σ *ᵥ z = ZMod.dft.symm (fun k ↦ σ k * ZMod.dft z k) := by
  ext i; rw [mulVec, dotProduct, ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
  simp_rw [fourierMultiplierMatrix_apply, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ZMod.stdAddChar ((i - j) * k) = ZMod.stdAddChar (k * i) * ZMod.stdAddChar (-(j * k)) by
    rw [← AddChar.map_add_eq_mul, sub_mul, mul_comm k i, sub_eq_add_neg]]; ring

/-- **Exact DFT diagonalization of `Matrix.fourierMultiplierMatrix`**:
`ZMod.dft (fourierMultiplierMatrix N σ *ᵥ z) k = σ k * ZMod.dft z k`. -/
theorem dft_fourierMultiplierMatrix_mulVec (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) (z : ZMod N → ℂ)
    (k : ZMod N) : ZMod.dft (fourierMultiplierMatrix N σ *ᵥ z) k = σ k * ZMod.dft z k := by
  rw [fourierMultiplierMatrix_mulVec_eq_invDFT, ZMod.dft.apply_symm_apply]

/-- DFT of a discrete exponential mode `j ↦ ZMod.stdAddChar (a * j)`. -/
theorem dft_stdAddChar_mul (N : ℕ) [NeZero N] (a k : ZMod N) :
    ZMod.dft (fun j ↦ ZMod.stdAddChar (a * j)) k = if k = a then (N : ℂ) else 0 := by
  rw [ZMod.dft_apply]
  simp_rw [smul_eq_mul, ← AddChar.map_add_eq_mul,
    show ∀ j : ZMod N, -(j * k) + a * j = (a - k) * j by intro j; ring]
  by_cases hka : k = a
  · subst hka; simp
  · have hsum : ∑ j : ZMod N, ZMod.stdAddChar ((a - k) * j) = 0 := by
      simpa only [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm hka)))
    rw [hsum, ite_eq_right hka]

/-- Exact eigenmode action of `Matrix.fourierMultiplierMatrix N σ`. -/
theorem fourierMultiplierMatrix_mulVec_stdAddChar (N : ℕ) [NeZero N] (σ : ZMod N → ℂ)
    (a : ZMod N) :
    fourierMultiplierMatrix N σ *ᵥ (fun j ↦ ZMod.stdAddChar (a * j)) =
      fun j ↦ σ a * ZMod.stdAddChar (a * j) := by
  apply ZMod.dft.injective; ext k
  have hsmul : (fun j ↦ σ a * ZMod.stdAddChar (a * j)) = σ a • (fun j ↦ ZMod.stdAddChar (a * j)) :=
    rfl
  rw [dft_fourierMultiplierMatrix_mulVec, hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul,
    dft_stdAddChar_mul]
  split_ifs with h <;> simp [h]

private lemma matrix_eq_of_mulVec_eq {N : ℕ} [NeZero N] (A B : Matrix (ZMod N) (ZMod N) ℂ)
    (h : ∀ z : ZMod N → ℂ, A *ᵥ z = B *ᵥ z) : A = B := by
  ext i j; simpa only [mulVec_single_one, col_apply] using congrFun (h (Pi.single j (1 : ℂ))) i

/-- Matrix multiplication law for `Matrix.fourierMultiplierMatrix`. -/
theorem fourierMultiplierMatrix_mul (N : ℕ) [NeZero N] (σ₁ σ₂ : ZMod N → ℂ) :
    fourierMultiplierMatrix N σ₁ * fourierMultiplierMatrix N σ₂ =
      fourierMultiplierMatrix N (fun k ↦ σ₁ k * σ₂ k) := by
  refine matrix_eq_of_mulVec_eq _ _ fun z ↦ ZMod.dft.injective ?_; ext k
  rw [← mulVec_mulVec, dft_fourierMultiplierMatrix_mulVec, dft_fourierMultiplierMatrix_mulVec,
    dft_fourierMultiplierMatrix_mulVec, mul_assoc]

@[simp]
theorem fourierMultiplierMatrix_zero (N : ℕ) [NeZero N] : fourierMultiplierMatrix N 0 = 0 := by
  ext i j; simp

@[simp]
theorem fourierMultiplierMatrix_one (N : ℕ) [NeZero N] : fourierMultiplierMatrix N 1 = 1 := by
  refine matrix_eq_of_mulVec_eq _ _ fun z ↦ ZMod.dft.injective ?_; ext k
  rw [dft_fourierMultiplierMatrix_mulVec, Pi.one_apply, one_mul, one_mulVec]

/-- Additivity of `Matrix.fourierMultiplierMatrix` in the symbol. -/
theorem fourierMultiplierMatrix_add (N : ℕ) [NeZero N] (σ₁ σ₂ : ZMod N → ℂ) :
    fourierMultiplierMatrix N (σ₁ + σ₂) =
      fourierMultiplierMatrix N σ₁ + fourierMultiplierMatrix N σ₂ := by
  ext i j; simp only [Matrix.add_apply, fourierMultiplierMatrix_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.fourierMultiplierMatrix` in the symbol. -/
theorem fourierMultiplierMatrix_smul (N : ℕ) [NeZero N] (c : ℂ) (σ : ZMod N → ℂ) :
    fourierMultiplierMatrix N (c • σ) = c • fourierMultiplierMatrix N σ := by
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, fourierMultiplierMatrix_apply, Pi.smul_apply,
    mul_left_comm _ c, ← Finset.mul_sum]

/-- Transpose of `Matrix.fourierMultiplierMatrix N σ` reverses frequency signs. -/
theorem fourierMultiplierMatrix_transpose (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) :
    (fourierMultiplierMatrix N σ)ᵀ = fourierMultiplierMatrix N (fun k ↦ σ (-k)) := by
  ext i j; rw [transpose_apply, fourierMultiplierMatrix_apply, fourierMultiplierMatrix_apply]
  congr 1; refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun k ↦ ?_
  rw [Equiv.neg_apply, show (j - i) * k = (i - j) * (-k) by ring, neg_neg]

private lemma star_stdAddChar (N : ℕ) [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

/-- Conjugate transpose of `Matrix.fourierMultiplierMatrix N σ` conjugates the symbol pointwise.
-/
theorem fourierMultiplierMatrix_conjTranspose (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) :
    (fourierMultiplierMatrix N σ)ᴴ = fourierMultiplierMatrix N (fun k ↦ star (σ k)) := by
  ext i j; rw [conjTranspose_apply, fourierMultiplierMatrix_apply, fourierMultiplierMatrix_apply]
  simp only [Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.star_def, star_stdAddChar, show -((j - i) * k) = (i - j) * k by ring,
    Complex.star_def]

/-- **Conjugate-symmetry reality theorem**: whenever `∀ k, star (σ (-k)) = σ k`, every entry of
`Matrix.fourierMultiplierMatrix N σ` has zero imaginary part. -/
theorem fourierMultiplierMatrix_im_eq_zero {N : ℕ} [NeZero N] {σ : ZMod N → ℂ}
    (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) (i j : ZMod N) :
    (fourierMultiplierMatrix N σ i j).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  have h1 := congrFun (congrFun (fourierMultiplierMatrix_conjTranspose N σ) j) i
  rw [conjTranspose_apply, Complex.star_def] at h1
  rw [h1, fourierMultiplierMatrix_apply, fourierMultiplierMatrix_apply]
  congr 1; refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun k ↦ ?_
  have hk : starRingEnd ℂ (σ k) = σ (-k) := by simpa only [Complex.star_def, neg_neg] using hσ (-k)
  rw [Equiv.neg_apply, show (j - i) * k = (i - j) * (-k) by ring, hk]

/-- Real physical-space Fourier multiplier matrix on `ZMod N`. -/
noncomputable def realFourierMultiplierMatrix (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ (fourierMultiplierMatrix N σ i j).re

theorem realFourierMultiplierMatrix_def (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) :
    realFourierMultiplierMatrix N σ = Matrix.of fun i j ↦ (fourierMultiplierMatrix N σ i j).re :=
  rfl

@[simp, grind =]
theorem realFourierMultiplierMatrix_apply (N : ℕ) [NeZero N] (σ : ZMod N → ℂ) (i j : ZMod N) :
    realFourierMultiplierMatrix N σ i j = (fourierMultiplierMatrix N σ i j).re := rfl

/-- Complex embedding of `Matrix.realFourierMultiplierMatrix` under conjugate symmetry. -/
theorem realFourierMultiplierMatrix_map_ofReal {N : ℕ} [NeZero N] {σ : ZMod N → ℂ}
    (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) :
    (realFourierMultiplierMatrix N σ).map Complex.ofReal = fourierMultiplierMatrix N σ := by
  ext i j; rw [Matrix.map_apply, realFourierMultiplierMatrix_apply]
  exact Complex.ext rfl (by simp only [Complex.ofReal_im, fourierMultiplierMatrix_im_eq_zero hσ])

private lemma map_ofReal_mulVec_real (N : ℕ) [NeZero N] (A : Matrix (ZMod N) (ZMod N) ℝ)
    (x : ZMod N → ℝ) :
    (fun i ↦ ((A *ᵥ x) i : ℂ)) = A.map Complex.ofReal *ᵥ (fun j ↦ (x j : ℂ)) := by
  ext i; simp [mulVec, dotProduct]

/-- **Real DFT diagonalization of `Matrix.realFourierMultiplierMatrix`**. -/
theorem dft_realFourierMultiplierMatrix_mulVec {N : ℕ} [NeZero N] {σ : ZMod N → ℂ}
    (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) (x : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun i ↦ ((realFourierMultiplierMatrix N σ *ᵥ x) i : ℂ)) k =
      σ k * ZMod.dft (fun i ↦ (x i : ℂ)) k := by
  rw [map_ofReal_mulVec_real, realFourierMultiplierMatrix_map_ofReal hσ,
    dft_fourierMultiplierMatrix_mulVec]

/-- Real multiplier matrix multiplication under conjugate symmetry. -/
theorem realFourierMultiplierMatrix_mul {N : ℕ} [NeZero N] {σ₁ σ₂ : ZMod N → ℂ}
    (hσ₁ : ∀ k : ZMod N, star (σ₁ (-k)) = σ₁ k)
    (hσ₂ : ∀ k : ZMod N, star (σ₂ (-k)) = σ₂ k) :
    realFourierMultiplierMatrix N σ₁ * realFourierMultiplierMatrix N σ₂ =
      realFourierMultiplierMatrix N (fun k ↦ σ₁ k * σ₂ k) := by
  have hσ₁₂ : ∀ k : ZMod N, star (σ₁ (-k) * σ₂ (-k)) = σ₁ k * σ₂ k := fun k ↦ by
    rw [star_mul, hσ₁ k, hσ₂ k, mul_comm]
  ext i j; apply Complex.ofReal_injective
  calc (((realFourierMultiplierMatrix N σ₁ * realFourierMultiplierMatrix N σ₂) i j : ℝ) : ℂ)
      = ∑ t : ZMod N, ((realFourierMultiplierMatrix N σ₁).map Complex.ofReal i t) *
          ((realFourierMultiplierMatrix N σ₂).map Complex.ofReal t j) := by
        rw [Matrix.mul_apply]; push_cast; rfl
    _ = ((realFourierMultiplierMatrix N (fun k ↦ σ₁ k * σ₂ k)).map Complex.ofReal) i j := by
        rw [realFourierMultiplierMatrix_map_ofReal hσ₁, realFourierMultiplierMatrix_map_ofReal hσ₂,
          ← Matrix.mul_apply, fourierMultiplierMatrix_mul,
          realFourierMultiplierMatrix_map_ofReal hσ₁₂]

private lemma realFourierMultiplierMatrix_transpose {N : ℕ} [NeZero N] {σ : ZMod N → ℂ}
    (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) :
    (realFourierMultiplierMatrix N σ)ᵀ = realFourierMultiplierMatrix N (fun k ↦ σ (-k)) := by
  ext i j; apply Complex.ofReal_injective
  have ht : fourierMultiplierMatrix N σ j i = (fourierMultiplierMatrix N σ)ᵀ i j := rfl
  calc (((realFourierMultiplierMatrix N σ)ᵀ i j : ℝ) : ℂ)
      = ((realFourierMultiplierMatrix N σ).map Complex.ofReal) j i := rfl
    _ = ((realFourierMultiplierMatrix N (fun k ↦ σ (-k))).map Complex.ofReal) i j := by
        rw [realFourierMultiplierMatrix_map_ofReal hσ, ht, fourierMultiplierMatrix_transpose,
          realFourierMultiplierMatrix_map_ofReal fun k ↦ hσ (-k)]

private lemma sum_norm_ofReal_sq {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    ∑ j : ZMod N, ‖(x j : ℂ)‖ ^ 2 = ∑ j : ZMod N, x j ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Plancherel `ℓ²` norm-squared identity for `Matrix.realFourierMultiplierMatrix`. -/
theorem sum_sq_realFourierMultiplierMatrix_mulVec {N : ℕ} [NeZero N] {σ : ZMod N → ℂ}
    (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) (x : ZMod N → ℝ) :
    (N : ℝ) * ∑ i : ZMod N, (realFourierMultiplierMatrix N σ *ᵥ x) i ^ 2 =
      ∑ k : ZMod N, ‖σ k‖ ^ 2 * ‖ZMod.dft (fun i ↦ (x i : ℂ)) k‖ ^ 2 := by
  have hpl := ZMod.sum_norm_dft_sq_eq (fun i ↦ ((realFourierMultiplierMatrix N σ *ᵥ x) i : ℂ))
  rw [sum_norm_ofReal_sq] at hpl; rw [← hpl]
  refine Finset.sum_congr rfl fun k _ ↦ by
    rw [dft_realFourierMultiplierMatrix_mulVec hσ, norm_mul, mul_pow]

/-- General Plancherel Euclidean operator-norm bound for `Matrix.realFourierMultiplierMatrix`. -/
theorem norm_toEuclideanCLM_realFourierMultiplierMatrix_le {N : ℕ} [NeZero N] {σ : ZMod N → ℂ}
    (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k : ZMod N, ‖σ k‖ ≤ C) :
    ‖toEuclideanCLM (𝕜 := ℝ) (realFourierMultiplierMatrix N σ)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (le_of_mul_le_mul_left ?_ hN)
  have hnorm_out : ‖toEuclideanCLM (𝕜 := ℝ) (realFourierMultiplierMatrix N σ) u‖ ^ 2 =
      ∑ i : ZMod N, (realFourierMultiplierMatrix N σ *ᵥ u.ofLp) i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ofLp_toEuclideanCLM]
  have hnorm_in : (N : ℝ) * ‖u‖ ^ 2 = ∑ k : ZMod N, ‖ZMod.dft (fun i ↦ (u i : ℂ)) k‖ ^ 2 := by
    rw [ZMod.sum_norm_dft_sq_eq, sum_norm_ofReal_sq, ← EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_out, sum_sq_realFourierMultiplierMatrix_mulVec hσ u.ofLp, mul_pow, ← mul_assoc,
    mul_comm (N : ℝ) (C ^ 2), mul_assoc, hnorm_in, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb k) 2) (sq_nonneg _)

end FourierMultipliers

/-! ### 3. Canonical Spectral Differentiation Matrices ($D_x$, $D_{xx}$) and Grid Modes -/

section SpectralDiffMatrices

private lemma star_symbol_diff1 (N : ℕ) [NeZero N] (k : ZMod N) :
    star (Complex.I * (fourierSignedFreq1 N (-k) : ℂ)) =
      Complex.I * (fourierSignedFreq1 N k : ℂ) := by
  rw [fourierSignedFreq1_neg, Int.cast_neg, Complex.star_def, map_mul, map_neg, map_intCast,
    Complex.conj_I]; ring

private lemma star_symbol_diff2 (N : ℕ) [NeZero N] (k : ZMod N) :
    star (-((fourierSignedFreq2 N (-k) : ℂ) ^ 2)) = -((fourierSignedFreq2 N k : ℂ) ^ 2) := by
  have hsq : (fourierSignedFreq2 N (-k) : ℂ) ^ 2 = (fourierSignedFreq2 N k : ℂ) ^ 2 := by
    exact_mod_cast sq_fourierSignedFreq2_neg N k
  rw [hsq, Complex.star_def, map_neg, map_pow, map_intCast]

/-- First-order periodic Fourier spectral differentiation matrix `D_x` on `ZMod N`, defined as
the real Fourier multiplier matrix for `k ↦ i * fourierSignedFreq1 N k`. -/
noncomputable def fourierDiffMatrix1 (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  realFourierMultiplierMatrix N (fun k ↦ Complex.I * (fourierSignedFreq1 N k : ℂ))

theorem fourierDiffMatrix1_def (N : ℕ) [NeZero N] : fourierDiffMatrix1 N =
    realFourierMultiplierMatrix N (fun k ↦ Complex.I * (fourierSignedFreq1 N k : ℂ)) := rfl

/-- Second-order periodic Fourier spectral differentiation matrix `D_xx` on `ZMod N`, defined as
the real Fourier multiplier matrix for `k ↦ -(fourierSignedFreq2 N k)^2`. -/
noncomputable def fourierDiffMatrix2 (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  realFourierMultiplierMatrix N (fun k ↦ -((fourierSignedFreq2 N k : ℂ) ^ 2))

theorem fourierDiffMatrix2_def (N : ℕ) [NeZero N] : fourierDiffMatrix2 N =
    realFourierMultiplierMatrix N (fun k ↦ -((fourierSignedFreq2 N k : ℂ) ^ 2)) := rfl

/-- Real DFT diagonalization of `Matrix.fourierDiffMatrix1`. -/
theorem dft_fourierDiffMatrix1_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun i ↦ ((fourierDiffMatrix1 N *ᵥ x) i : ℂ)) k =
      (Complex.I * (fourierSignedFreq1 N k : ℂ)) * ZMod.dft (fun i ↦ (x i : ℂ)) k :=
  dft_realFourierMultiplierMatrix_mulVec (star_symbol_diff1 N) x k

/-- Real DFT diagonalization of `Matrix.fourierDiffMatrix2`. -/
theorem dft_fourierDiffMatrix2_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun i ↦ ((fourierDiffMatrix2 N *ᵥ x) i : ℂ)) k =
      -((fourierSignedFreq2 N k : ℂ) ^ 2) * ZMod.dft (fun i ↦ (x i : ℂ)) k :=
  dft_realFourierMultiplierMatrix_mulVec (star_symbol_diff2 N) x k

/-- Skew-symmetry of `Matrix.fourierDiffMatrix1`: `(D_x)ᵀ = -D_x`. -/
theorem transpose_fourierDiffMatrix1 (N : ℕ) [NeZero N] :
    (fourierDiffMatrix1 N)ᵀ = -fourierDiffMatrix1 N := by
  rw [fourierDiffMatrix1_def, realFourierMultiplierMatrix_transpose (star_symbol_diff1 N)]
  ext i j; rw [Matrix.neg_apply, realFourierMultiplierMatrix_apply,
    realFourierMultiplierMatrix_apply, ← Complex.neg_re, fourierMultiplierMatrix_apply,
    fourierMultiplierMatrix_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ by rw [fourierSignedFreq1_neg, Int.cast_neg]; ring

/-- Quadratic-form vanishing of `Matrix.fourierDiffMatrix1`: `x ⬝ᵥ (D_x *ᵥ x) = 0`. -/
theorem dotProduct_fourierDiffMatrix1_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct x (fourierDiffMatrix1 N *ᵥ x) = 0 := by
  have h1 : dotProduct x (fourierDiffMatrix1 N *ᵥ x) =
      dotProduct x ((fourierDiffMatrix1 N)ᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [transpose_fourierDiffMatrix1, neg_mulVec, dotProduct_neg] at h1; linarith

/-- Symmetry of `Matrix.fourierDiffMatrix2`: `(D_xx).IsSymm`. -/
theorem isSymm_fourierDiffMatrix2 (N : ℕ) [NeZero N] : (fourierDiffMatrix2 N).IsSymm := by
  rw [IsSymm, fourierDiffMatrix2_def, realFourierMultiplierMatrix_transpose (star_symbol_diff2 N)]
  congr 1; ext k
  have hsq : (fourierSignedFreq2 N (-k) : ℂ) ^ 2 = (fourierSignedFreq2 N k : ℂ) ^ 2 := by
    exact_mod_cast sq_fourierSignedFreq2_neg N k
  rw [hsq]

/-- **Plancherel Dirichlet-energy identity for `Matrix.fourierDiffMatrix2`**. -/
theorem dotProduct_fourierDiffMatrix2_mulVec_eq_sum_dft (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct x (fourierDiffMatrix2 N *ᵥ x) =
      -((N : ℝ)⁻¹ * ∑ k : ZMod N,
        (fourierSignedFreq2 N k : ℝ) ^ 2 * ‖ZMod.dft (fun i ↦ (x i : ℂ)) k‖ ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hre := congrArg Complex.re
    (ZMod.sum_inner_dft_eq (fun i ↦ (x i : ℂ)) (fun i ↦ ((fourierDiffMatrix2 N *ᵥ x) i : ℂ)))
  have hlhs : (∑ k : ZMod N, ⟪ZMod.dft (fun i ↦ (x i : ℂ)) k,
      ZMod.dft (fun i ↦ ((fourierDiffMatrix2 N *ᵥ x) i : ℂ)) k⟫_ℂ).re = -(∑ k : ZMod N,
        (fourierSignedFreq2 N k : ℝ) ^ 2 * ‖ZMod.dft (fun i ↦ (x i : ℂ)) k‖ ^ 2) := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dft_fourierDiffMatrix2_mulVec, show -((fourierSignedFreq2 N k : ℂ) ^ 2) =
      ((-((fourierSignedFreq2 N k : ℝ) ^ 2) : ℝ) : ℂ) by push_cast; ring]
    change (⟪ZMod.dft (fun i ↦ (x i : ℂ)) k, ((-((fourierSignedFreq2 N k : ℝ) ^ 2) : ℝ) : ℂ) •
      ZMod.dft (fun i ↦ (x i : ℂ)) k⟫_ℂ).re = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
  have hrhs : ((N : ℂ) * ∑ j : ZMod N, ⟪(x j : ℂ), ((fourierDiffMatrix2 N *ᵥ x) j : ℂ)⟫_ℂ).re =
      (N : ℝ) * dotProduct x (fourierDiffMatrix2 N *ᵥ x) := by
    have hinner (j : ZMod N) : ⟪(x j : ℂ), ((fourierDiffMatrix2 N *ᵥ x) j : ℂ)⟫_ℂ =
        ((x j * (fourierDiffMatrix2 N *ᵥ x) j : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
    simp_rw [hinner, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]; rfl
  rw [hlhs, hrhs] at hre
  have hdiv := congrArg (fun t : ℝ ↦ (N : ℝ)⁻¹ * t) hre.symm
  rwa [← mul_assoc, inv_mul_cancel₀ hN, one_mul, mul_neg] at hdiv

/-- Negative semidefiniteness of `Matrix.fourierDiffMatrix2`: `x ⬝ᵥ (D_xx *ᵥ x) ≤ 0`. -/
theorem dotProduct_fourierDiffMatrix2_mulVec_nonpos (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct x (fourierDiffMatrix2 N *ᵥ x) ≤ 0 := by
  rw [dotProduct_fourierDiffMatrix2_mulVec_eq_sum_dft]
  exact neg_nonpos.mpr (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- `-Matrix.fourierDiffMatrix2 N` is symmetric positive semidefinite. -/
theorem posSemidef_neg_fourierDiffMatrix2 (N : ℕ) [NeZero N] :
    (-fourierDiffMatrix2 N).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg,
      (isSymm_fourierDiffMatrix2 N).eq]
  · simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg]
    exact dotProduct_fourierDiffMatrix2_mulVec_nonpos N x

private lemma realFourierMultiplierMatrix_mulVec_const_eq_zero {N : ℕ} [NeZero N]
    {σ : ZMod N → ℂ} (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) (h0 : σ 0 = 0) (c : ℝ) :
    realFourierMultiplierMatrix N σ *ᵥ (fun _ : ZMod N ↦ c) = 0 := by
  have hcoe : (fun i ↦ ((realFourierMultiplierMatrix N σ *ᵥ (fun _ ↦ c)) i : ℂ)) = 0 := by
    apply ZMod.dft.injective; ext k
    rw [dft_realFourierMultiplierMatrix_mulVec hσ, map_zero, Pi.zero_apply]
    by_cases hk : k = 0
    · subst hk; rw [h0, zero_mul]
    · have hsum : ∑ j : ZMod N, ZMod.stdAddChar ((-k) * j) = 0 := by
        simpa only [AddChar.mulShift_apply] using
          AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr hk))
      rw [ZMod.dft_apply]; simp_rw [smul_eq_mul, show ∀ j : ZMod N, -(j * k) = (-k) * j by
        intro j; ring, ← Finset.sum_mul, hsum, zero_mul, mul_zero]
  ext i; exact Complex.ofReal_eq_zero.mp (congrFun hcoe i)

@[simp]
theorem fourierDiffMatrix1_mulVec_const (N : ℕ) [NeZero N] (c : ℝ) :
    fourierDiffMatrix1 N *ᵥ (fun _ : ZMod N ↦ c) = 0 :=
  realFourierMultiplierMatrix_mulVec_const_eq_zero (star_symbol_diff1 N) (by simp) c

@[simp]
theorem fourierDiffMatrix2_mulVec_const (N : ℕ) [NeZero N] (c : ℝ) :
    fourierDiffMatrix2 N *ᵥ (fun _ : ZMod N ↦ c) = 0 :=
  realFourierMultiplierMatrix_mulVec_const_eq_zero (star_symbol_diff2 N) (by simp) c

/-- Exact quadratic-form kernel characterization of `Matrix.fourierDiffMatrix2`. -/
theorem dotProduct_fourierDiffMatrix2_mulVec_eq_zero_iff (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct x (fourierDiffMatrix2 N *ᵥ x) = 0 ↔ ∀ i j : ZMod N, x i = x j := by
  refine ⟨fun h0 ↦ ?_, fun hc ↦ by
      rw [show x = fun _ ↦ x 0 from funext fun i ↦ hc i 0,
        fourierDiffMatrix2_mulVec_const, dotProduct_zero]⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dotProduct_fourierDiffMatrix2_mulVec_eq_sum_dft, neg_eq_zero, mul_eq_zero,
    inv_eq_zero, or_iff_right hN] at h0
  have hdft (k : ZMod N) (hk : k ≠ 0) : ZMod.dft (fun i ↦ (x i : ℂ)) k = 0 := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0 k (Finset.mem_univ k)
    have hk2 : (fourierSignedFreq2 N k : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Int.cast_ne_zero.mpr (mt (fourierSignedFreq2_eq_zero_iff N k).mp hk))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hk2))
  intro i j; apply Complex.ofReal_injective
  have hi := congrFun (ZMod.dft.symm_apply_apply (fun r ↦ (x r : ℂ))) i
  have hj := congrFun (ZMod.dft.symm_apply_apply (fun r ↦ (x r : ℂ))) j
  rw [← hi, ← hj, ZMod.invDFT_apply, ZMod.invDFT_apply]; congr 1
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hdft k hk]) (by simp),
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hdft k hk]) (by simp)]; simp

/-- Exact kernel characterization of `Matrix.fourierDiffMatrix2`. -/
theorem fourierDiffMatrix2_mulVec_eq_zero_iff (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    fourierDiffMatrix2 N *ᵥ x = 0 ↔ ∀ i j : ZMod N, x i = x j :=
  ⟨fun h0 ↦ (dotProduct_fourierDiffMatrix2_mulVec_eq_zero_iff N x).mp (by rw [h0, dotProduct_zero]),
    fun hc ↦ by
      rw [show x = fun _ ↦ x 0 from funext fun i ↦ hc i 0, fourierDiffMatrix2_mulVec_const]⟩

/-- For odd `N`, squaring `D_x` recovers `D_xx`: `D_x ^ 2 = D_xx`. -/
theorem fourierDiffMatrix1_sq_eq_fourierDiffMatrix2_of_odd {N : ℕ} [NeZero N] (hodd : Odd N) :
    fourierDiffMatrix1 N ^ 2 = fourierDiffMatrix2 N := by
  rw [sq, fourierDiffMatrix1_def,
    realFourierMultiplierMatrix_mul (star_symbol_diff1 N) (star_symbol_diff1 N),
    fourierDiffMatrix2_def]
  congr 1; ext k; rw [fourierSignedFreq1_eq_fourierSignedFreq2_of_odd hodd k]
  ring_nf; rw [Complex.I_sq]; ring

/-- Grid-sampled cosine mode of integer frequency `m` on `ZMod N`. -/
noncomputable def gridCos (N : ℕ) (m : ℤ) (j : ZMod N) : ℝ :=
  Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (N : ℝ))

theorem gridCos_def (N : ℕ) (m : ℤ) :
    gridCos N m = fun j : ZMod N ↦ Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (N : ℝ)) := rfl

@[simp, grind =]
theorem gridCos_apply (N : ℕ) (m : ℤ) (j : ZMod N) :
    gridCos N m j = Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (N : ℝ)) := rfl

/-- Grid-sampled sine mode of integer frequency `m` on `ZMod N`. -/
noncomputable def gridSin (N : ℕ) (m : ℤ) (j : ZMod N) : ℝ :=
  Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (N : ℝ))

theorem gridSin_def (N : ℕ) (m : ℤ) :
    gridSin N m = fun j : ZMod N ↦ Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (N : ℝ)) := rfl

@[simp, grind =]
theorem gridSin_apply (N : ℕ) (m : ℤ) (j : ZMod N) :
    gridSin N m j = Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (N : ℝ)) := rfl

private lemma stdAddChar_intCast_mul_eq (N : ℕ) [NeZero N] (m : ℤ) (j : ZMod N) :
    ZMod.stdAddChar ((m : ZMod N) * j) =
      (gridCos N m j : ℂ) + (gridSin N m j : ℂ) * Complex.I := by
  have hj : j = ((j.val : ℤ) : ZMod N) := by simp
  conv_lhs => rw [hj, ← Int.cast_mul, ZMod.stdAddChar_coe]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((m * (j.val : ℤ) : ℤ) : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; rfl

private lemma realFourierMultiplierMatrix_mulVec_gridEuler {N : ℕ} [NeZero N] (σ : ZMod N → ℂ)
    (hσ : ∀ k : ZMod N, star (σ (-k)) = σ k) (m : ℤ) (i : ZMod N) :
    ((realFourierMultiplierMatrix N σ *ᵥ gridCos N m) i : ℂ) +
        ((realFourierMultiplierMatrix N σ *ᵥ gridSin N m) i : ℂ) * Complex.I =
      σ (m : ZMod N) * ((gridCos N m i : ℂ) + (gridSin N m i : ℂ) * Complex.I) := by
  have h1 := congrFun (fourierMultiplierMatrix_mulVec_stdAddChar N σ (m : ZMod N)) i
  rw [← realFourierMultiplierMatrix_map_ofReal hσ] at h1
  have hlhs : ((realFourierMultiplierMatrix N σ).map Complex.ofReal *ᵥ
      (fun j ↦ ZMod.stdAddChar ((m : ZMod N) * j))) i =
      ((realFourierMultiplierMatrix N σ *ᵥ gridCos N m) i : ℂ) +
        ((realFourierMultiplierMatrix N σ *ᵥ gridSin N m) i : ℂ) * Complex.I := by
    simp only [mulVec, dotProduct, Matrix.map_apply, stdAddChar_intCast_mul_eq]; push_cast
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hlhs, stdAddChar_intCast_mul_eq] at h1; exact h1

private lemma eq_of_add_mul_I_eq {a₁ b₁ a₂ b₂ : ℝ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * Complex.I = (a₂ : ℂ) + (b₂ : ℂ) * Complex.I) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

private lemma fourierDiffMatrix1_grid_pair (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| < (N : ℤ))
    (i : ZMod N) :
    (fourierDiffMatrix1 N *ᵥ gridCos N m) i = -(m : ℝ) * gridSin N m i ∧
      (fourierDiffMatrix1 N *ᵥ gridSin N m) i = (m : ℝ) * gridCos N m i := by
  have h := realFourierMultiplierMatrix_mulVec_gridEuler
    (fun k ↦ Complex.I * (fourierSignedFreq1 N k : ℂ)) (star_symbol_diff1 N) m i
  rw [← fourierDiffMatrix1_def, fourierSignedFreq1_intCast N hm, show
    Complex.I * (m : ℂ) * ((gridCos N m i : ℂ) + (gridSin N m i : ℂ) * Complex.I) =
      ((-(m : ℝ) * gridSin N m i : ℝ) : ℂ) + (((m : ℝ) * gridCos N m i : ℝ) : ℂ) * Complex.I by
    push_cast; linear_combination ((m : ℂ) * (gridSin N m i : ℂ)) * Complex.I_sq] at h
  exact eq_of_add_mul_I_eq h

private lemma fourierDiffMatrix2_grid_pair (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| ≤ (N : ℤ))
    (i : ZMod N) :
    (fourierDiffMatrix2 N *ᵥ gridCos N m) i = -((m : ℝ) ^ 2) * gridCos N m i ∧
      (fourierDiffMatrix2 N *ᵥ gridSin N m) i = -((m : ℝ) ^ 2) * gridSin N m i := by
  have h := realFourierMultiplierMatrix_mulVec_gridEuler
    (fun k ↦ -((fourierSignedFreq2 N k : ℂ) ^ 2)) (star_symbol_diff2 N) m i
  have hsq : (fourierSignedFreq2 N (m : ZMod N) : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
    exact_mod_cast sq_fourierSignedFreq2_intCast N hm
  rw [← fourierDiffMatrix2_def, hsq, show
    -((m : ℂ) ^ 2) * ((gridCos N m i : ℂ) + (gridSin N m i : ℂ) * Complex.I) =
      ((-((m : ℝ) ^ 2) * gridCos N m i : ℝ) : ℂ) +
        ((-((m : ℝ) ^ 2) * gridSin N m i : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
  exact eq_of_add_mul_I_eq h

/-- Exact differentiation of `Matrix.gridSin` for `2 * |m| < N`. -/
theorem fourierDiffMatrix1_mulVec_gridSin (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| < (N : ℤ)) :
    fourierDiffMatrix1 N *ᵥ gridSin N m = (m : ℝ) • gridCos N m :=
  funext fun i ↦ (fourierDiffMatrix1_grid_pair N hm i).2

/-- Exact differentiation of `Matrix.gridCos` for `2 * |m| < N`. -/
theorem fourierDiffMatrix1_mulVec_gridCos (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| < (N : ℤ)) :
    fourierDiffMatrix1 N *ᵥ gridCos N m = (-(m : ℝ)) • gridSin N m :=
  funext fun i ↦ (fourierDiffMatrix1_grid_pair N hm i).1

/-- Exact second-order differentiation of `Matrix.gridCos` for `2 * |m| ≤ N`. -/
theorem fourierDiffMatrix2_mulVec_gridCos (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| ≤ (N : ℤ)) :
    fourierDiffMatrix2 N *ᵥ gridCos N m = -((m : ℝ) ^ 2) • gridCos N m :=
  funext fun i ↦ (fourierDiffMatrix2_grid_pair N hm i).1

/-- Exact second-order differentiation of `Matrix.gridSin` for `2 * |m| ≤ N`. -/
theorem fourierDiffMatrix2_mulVec_gridSin (N : ℕ) [NeZero N] {m : ℤ} (hm : 2 * |m| ≤ (N : ℤ)) :
    fourierDiffMatrix2 N *ᵥ gridSin N m = -((m : ℝ) ^ 2) • gridSin N m :=
  funext fun i ↦ (fourierDiffMatrix2_grid_pair N hm i).2

end SpectralDiffMatrices

/-! ### 4. Euclidean Operators, Dissipativity, Spectral Norms, and Witnesses -/

section EuclideanOperators

/-- First-order Fourier spectral differentiation operator on `EuclideanSpace ℝ (ZMod N)`. -/
noncomputable def fourierDiffCLM1 (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  toEuclideanCLM (𝕜 := ℝ) (fourierDiffMatrix1 N)

theorem fourierDiffCLM1_def (N : ℕ) [NeZero N] :
    fourierDiffCLM1 N = toEuclideanCLM (𝕜 := ℝ) (fourierDiffMatrix1 N) := rfl

@[simp, grind =]
theorem fourierDiffCLM1_apply (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    fourierDiffCLM1 N u = WithLp.toLp 2 (fourierDiffMatrix1 N *ᵥ u.ofLp) := rfl

/-- Second-order Fourier spectral differentiation operator on `EuclideanSpace ℝ (ZMod N)`. -/
noncomputable def fourierDiffCLM2 (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  toEuclideanCLM (𝕜 := ℝ) (fourierDiffMatrix2 N)

theorem fourierDiffCLM2_def (N : ℕ) [NeZero N] :
    fourierDiffCLM2 N = toEuclideanCLM (𝕜 := ℝ) (fourierDiffMatrix2 N) := rfl

@[simp, grind =]
theorem fourierDiffCLM2_apply (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    fourierDiffCLM2 N u = WithLp.toLp 2 (fourierDiffMatrix2 N *ᵥ u.ofLp) := rfl

/-- Skew-adjointness of `Matrix.fourierDiffCLM1`. -/
theorem adjoint_fourierDiffCLM1 (N : ℕ) [NeZero N] :
    (fourierDiffCLM1 N).adjoint = -fourierDiffCLM1 N := by
  rw [fourierDiffCLM1_def, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_fourierDiffMatrix1,
    map_neg]

/-- Self-adjointness of `Matrix.fourierDiffCLM2`. -/
theorem isSelfAdjoint_fourierDiffCLM2 (N : ℕ) [NeZero N] : IsSelfAdjoint (fourierDiffCLM2 N) := by
  rw [IsSelfAdjoint, fourierDiffCLM2_def, ← map_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, (isSymm_fourierDiffMatrix2 N).eq]

/-- Orthogonality of `fourierDiffCLM1 N u` and `u` in `EuclideanSpace ℝ (ZMod N)`. -/
theorem inner_fourierDiffCLM1_self (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    inner ℝ (fourierDiffCLM1 N u) u = 0 := by
  rw [real_inner_comm, fourierDiffCLM1_def, inner_toEuclideanCLM,
    dotProduct_fourierDiffMatrix1_mulVec]

/-- Dissipativity equality for `-fourierDiffCLM1 N`: `inner ℝ (-fourierDiffCLM1 N u) u = 0`. -/
theorem inner_neg_fourierDiffCLM1_self (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    inner ℝ (-fourierDiffCLM1 N u) u = 0 := by
  rw [inner_neg_left, inner_fourierDiffCLM1_self, neg_zero]

/-- Dissipativity inequality for `-fourierDiffCLM1 N`: `inner ℝ (-fourierDiffCLM1 N u) u ≤ 0`. -/
theorem inner_neg_fourierDiffCLM1_self_nonpos (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    inner ℝ (-fourierDiffCLM1 N u) u ≤ 0 := (inner_neg_fourierDiffCLM1_self N u).le

/-- Dissipativity of `fourierDiffCLM2 N`: `inner ℝ (fourierDiffCLM2 N u) u ≤ 0`. -/
theorem inner_fourierDiffCLM2_self_nonpos (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    inner ℝ (fourierDiffCLM2 N u) u ≤ 0 := by
  rw [real_inner_comm, fourierDiffCLM2_def, inner_toEuclideanCLM]
  exact dotProduct_fourierDiffMatrix2_mulVec_nonpos N u.ofLp

/-- Plancherel operator-norm bound for `Matrix.fourierDiffCLM1`: `‖fourierDiffCLM1 N‖ ≤ N / 2`. -/
theorem norm_fourierDiffCLM1_le (N : ℕ) [NeZero N] : ‖fourierDiffCLM1 N‖ ≤ (N : ℝ) / 2 := by
  rw [fourierDiffCLM1_def, fourierDiffMatrix1_def]
  refine norm_toEuclideanCLM_realFourierMultiplierMatrix_le (star_symbol_diff1 N) (by positivity)
    fun k ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      linarith [show (2 : ℝ) * |(fourierSignedFreq1 N k : ℝ)| ≤ (N : ℝ) from
        by exact_mod_cast (two_mul_abs_fourierSignedFreq1_lt N k).le]

/-- Plancherel operator-norm bound for `Matrix.fourierDiffCLM2`:
`‖fourierDiffCLM2 N‖ ≤ (N / 2) ^ 2`. -/
theorem norm_fourierDiffCLM2_le (N : ℕ) [NeZero N] : ‖fourierDiffCLM2 N‖ ≤ ((N : ℝ) / 2) ^ 2 := by
  rw [fourierDiffCLM2_def, fourierDiffMatrix2_def]
  refine norm_toEuclideanCLM_realFourierMultiplierMatrix_le (star_symbol_diff2 N) (by positivity)
    fun k ↦ by
      rw [norm_neg, norm_pow, Complex.norm_intCast]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        linarith [show (2 : ℝ) * |(fourierSignedFreq2 N k : ℝ)| ≤ (N : ℝ) from
          by exact_mod_cast two_mul_abs_fourierSignedFreq2_le N k]) 2

/-- Alternating Nyquist vector on `ZMod N`: `j ↦ (-1 : ℝ) ^ j.val`. -/
def nyquistVec (N : ℕ) (j : ZMod N) : ℝ := (-1 : ℝ) ^ j.val

theorem nyquistVec_def (N : ℕ) : nyquistVec N = fun j : ZMod N ↦ (-1 : ℝ) ^ j.val := rfl

@[simp, grind =]
theorem nyquistVec_apply (N : ℕ) (j : ZMod N) : nyquistVec N j = (-1 : ℝ) ^ j.val := rfl

/-- When `2 ∣ N`, `Matrix.nyquistVec N` coincides with `Matrix.gridCos N (N / 2 : ℕ)`. -/
theorem nyquistVec_eq_gridCos_of_even {N : ℕ} [NeZero N] (hN : 2 ∣ N) :
    nyquistVec N = gridCos N (N / 2 : ℕ) := by
  obtain ⟨h, rfl⟩ := hN; have hNne : (2 * h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (2 * h)
  ext j; rw [nyquistVec_apply, gridCos_apply, Nat.mul_div_right h zero_lt_two, show
    2 * Real.pi * (((h : ℕ) : ℤ) : ℝ) * (j.val : ℝ) / ((2 * h : ℕ) : ℝ) = (j.val : ℝ) * Real.pi
    by push_cast; have hh : (h : ℝ) ≠ 0 := fun h0 ↦ hNne (by rw [h0]; ring); field_simp,
    Real.cos_nat_mul_pi]

/-- Even-`N` Nyquist eigenpair identity for `Matrix.fourierDiffMatrix2`. -/
theorem fourierDiffMatrix2_mulVec_nyquistVec {N : ℕ} [NeZero N] (hN : 2 ∣ N) :
    fourierDiffMatrix2 N *ᵥ nyquistVec N = -((N : ℝ) / 2) ^ 2 • nyquistVec N := by
  have hN2 : 2 * (N / 2) = N := Nat.mul_div_cancel' hN
  rw [nyquistVec_eq_gridCos_of_even hN, fourierDiffMatrix2_mulVec_gridCos N (by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hN2.le), show
    (((N / 2 : ℕ) : ℤ) : ℝ) = (N : ℝ) / 2 by
    have h2 : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hN2
    rw [Int.cast_natCast]; linarith]

/-- Operator form of the even-`N` Nyquist eigenpair identity for `Matrix.fourierDiffCLM2`. -/
theorem fourierDiffCLM2_nyquist {N : ℕ} [NeZero N] (hN : 2 ∣ N) :
    fourierDiffCLM2 N (WithLp.toLp 2 (nyquistVec N)) =
      -((N : ℝ) / 2) ^ 2 • WithLp.toLp 2 (nyquistVec N) := by
  ext i; rw [fourierDiffCLM2_apply, PiLp.smul_apply, PiLp.toLp_apply, PiLp.toLp_apply,
    WithLp.ofLp_toLp, fourierDiffMatrix2_mulVec_nyquistVec hN, Pi.smul_apply]

private lemma norm_toLp_gridCos_pos (N : ℕ) [NeZero N] (m : ℤ) :
    0 < ‖WithLp.toLp 2 (gridCos N m)‖ := norm_pos_iff.mpr fun h0 ↦ by
  have hpt := congrArg (fun u : EuclideanSpace ℝ (ZMod N) ↦ u 0) h0; simp at hpt

/-- Sharp lower operator-norm bound for even `N`: `((N : ℝ) / 2) ^ 2 ≤ ‖fourierDiffCLM2 N‖`. -/
theorem le_norm_fourierDiffCLM2_of_even {N : ℕ} [NeZero N] (hN : 2 ∣ N) :
    ((N : ℝ) / 2) ^ 2 ≤ ‖fourierDiffCLM2 N‖ := by
  let v : EuclideanSpace ℝ (ZMod N) := WithLp.toLp 2 (nyquistVec N)
  have hv : 0 < ‖v‖ := by
    simpa [v, nyquistVec_eq_gridCos_of_even hN] using norm_toLp_gridCos_pos N (N / 2 : ℕ)
  have hle := (fourierDiffCLM2 N).le_opNorm v
  rw [fourierDiffCLM2_nyquist hN, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (sq_nonneg _)] at hle
  exact le_of_mul_le_mul_right hle hv

/-- **Exact spectral operator norm of `Matrix.fourierDiffCLM2` for even `N`**:
`‖fourierDiffCLM2 N‖ = ((N : ℝ) / 2) ^ 2`. -/
theorem norm_fourierDiffCLM2_of_even {N : ℕ} [NeZero N] (hN : 2 ∣ N) :
    ‖fourierDiffCLM2 N‖ = ((N : ℝ) / 2) ^ 2 :=
  le_antisymm (norm_fourierDiffCLM2_le N) (le_norm_fourierDiffCLM2_of_even hN)

end EuclideanOperators

/-! ### 5. Concrete `N = 2, 3, 4` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma norm_fourierDiffCLM1_le_one_of (N : ℕ) [NeZero N]
    (hb : ∀ k : ZMod N, |fourierSignedFreq1 N k| ≤ 1) : ‖fourierDiffCLM1 N‖ ≤ 1 := by
  rw [fourierDiffCLM1_def, fourierDiffMatrix1_def]
  refine norm_toEuclideanCLM_realFourierMultiplierMatrix_le (star_symbol_diff1 N) zero_le_one
    fun k ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]; exact_mod_cast hb k

private lemma one_le_opNorm_of_norm_sq_eq {N : ℕ} [NeZero N]
    (T : EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N)) (m : ℤ)
    (hsq : T (T (WithLp.toLp 2 (gridCos N m))) = -WithLp.toLp 2 (gridCos N m)) : 1 ≤ ‖T‖ := by
  let v := WithLp.toLp 2 (gridCos N m)
  have h1 : ‖v‖ ≤ ‖T‖ ^ 2 * ‖v‖ := (T.le_opNorm (T v)).trans_eq' (by rw [hsq, norm_neg]) |>.trans
    (by calc ‖T‖ * ‖T v‖ ≤ ‖T‖ * (‖T‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
      _ = ‖T‖ ^ 2 * ‖v‖ := by ring)
  have hpow : 1 ≤ ‖T‖ ^ 2 :=
    le_of_mul_le_mul_right (by simpa [one_mul] using h1) (norm_toLp_gridCos_pos N m)
  nlinarith [norm_nonneg T]

/-- Concrete `N = 2` witness: `fourierDiffMatrix1 2 = 0` (`D_x^2 ≠ D_xx`), whereas
`D_xx *ᵥ nyquistVec 2 = -nyquistVec 2` and `‖fourierDiffCLM2 2‖ = 1`. -/
theorem fourierSpectral_two_witness :
    fourierDiffMatrix1 2 = 0 ∧ fourierDiffMatrix1 2 ^ 2 ≠ fourierDiffMatrix2 2 ∧
      fourierDiffMatrix2 2 *ᵥ nyquistVec 2 = -(1 : ℝ) • nyquistVec 2 ∧
      ‖fourierDiffCLM1 2‖ = 0 ∧ ‖fourierDiffCLM2 2‖ = 1 := by
  have hD1 : fourierDiffMatrix1 2 = 0 := by
    ext i j; rw [fourierDiffMatrix1_def, realFourierMultiplierMatrix_apply]
    simp [(by decide : ∀ k : ZMod 2, fourierSignedFreq1 2 k = 0)]
  have hnyq : fourierDiffMatrix2 2 *ᵥ nyquistVec 2 = -(1 : ℝ) • nyquistVec 2 := by
    have h := fourierDiffMatrix2_mulVec_nyquistVec (N := 2) ⟨1, rfl⟩
    norm_num at h; simpa [neg_smul] using h
  refine ⟨hD1, fun heq ↦ ?_, hnyq, by rw [fourierDiffCLM1_def, hD1, map_zero, norm_zero], by
    have h := norm_fourierDiffCLM2_of_even (N := 2) ⟨1, rfl⟩; norm_num at h; exact h⟩
  have h0 := congrArg (fun M : Matrix (ZMod 2) (ZMod 2) ℝ ↦ M *ᵥ nyquistVec 2) heq
  rw [hD1, zero_pow two_ne_zero, zero_mulVec, hnyq] at h0; exact absurd (congrFun h0 0) (by simp)

/-- Concrete `N = 3` witness: odd-grid identity `D_x^2 = D_xx`, exact differentiation of
`gridCos 3 1` and `gridSin 3 1`, and strict sub-Nyquist operator norms `‖D_x‖ = ‖D_xx‖ = 1`. -/
theorem fourierSpectral_three_witness :
    fourierDiffMatrix1 3 ^ 2 = fourierDiffMatrix2 3 ∧
      fourierDiffMatrix1 3 *ᵥ gridSin 3 1 = gridCos 3 1 ∧
      fourierDiffMatrix1 3 *ᵥ gridCos 3 1 = -gridSin 3 1 ∧
      fourierDiffMatrix2 3 *ᵥ gridCos 3 1 = -gridCos 3 1 ∧
      fourierDiffMatrix2 3 *ᵥ gridSin 3 1 = -gridSin 3 1 ∧
      ‖fourierDiffCLM1 3‖ = 1 ∧ ‖fourierDiffCLM2 3‖ = 1 := by
  have hm : 2 * |(1 : ℤ)| < (3 : ℤ) := by norm_num
  have hsq : fourierDiffMatrix1 3 ^ 2 = fourierDiffMatrix2 3 :=
    fourierDiffMatrix1_sq_eq_fourierDiffMatrix2_of_odd ⟨1, rfl⟩
  have h2c : fourierDiffMatrix2 3 *ᵥ gridCos 3 1 = -gridCos 3 1 := by
    simpa [neg_one_smul] using fourierDiffMatrix2_mulVec_gridCos 3 hm.le
  have hle2 : ‖fourierDiffCLM2 3‖ ≤ 1 := by
    rw [fourierDiffCLM2_def, fourierDiffMatrix2_def]
    refine norm_toEuclideanCLM_realFourierMultiplierMatrix_le (star_symbol_diff2 3) zero_le_one
      fun k ↦ by
        rw [norm_neg, norm_pow, Complex.norm_intCast]
        exact pow_le_one₀ (abs_nonneg _)
          (by exact_mod_cast (by decide : ∀ r : ZMod 3, |fourierSignedFreq2 3 r| ≤ 1) k)
  have hn2 : ‖fourierDiffCLM2 3‖ = 1 := le_antisymm hle2 (by
    let v : EuclideanSpace ℝ (ZMod 3) := WithLp.toLp 2 (gridCos 3 1)
    have hact : fourierDiffCLM2 3 v = -v := by
      ext i; rw [fourierDiffCLM2_apply, PiLp.neg_apply, PiLp.toLp_apply, PiLp.toLp_apply,
        WithLp.ofLp_toLp, h2c, Pi.neg_apply]
    have hle : 1 * ‖v‖ ≤ ‖fourierDiffCLM2 3‖ * ‖v‖ := by
      simpa [one_mul, hact, norm_neg] using (fourierDiffCLM2 3).le_opNorm v
    exact le_of_mul_le_mul_right hle (norm_toLp_gridCos_pos 3 1))
  have hn1 : ‖fourierDiffCLM1 3‖ = 1 := le_antisymm (norm_fourierDiffCLM1_le_one_of 3 (by decide))
    (by have hclm_sq : (fourierDiffCLM1 3) ^ 2 = fourierDiffCLM2 3 := by
          rw [fourierDiffCLM1_def, fourierDiffCLM2_def, ← map_pow, hsq]
        have hpow : 1 ≤ ‖fourierDiffCLM1 3‖ ^ 2 :=
          hn2.symm.trans_le (hclm_sq ▸ norm_pow_le' _ two_pos)
        nlinarith [norm_nonneg (fourierDiffCLM1 3)])
  exact ⟨hsq, by simpa using fourierDiffMatrix1_mulVec_gridSin 3 hm,
    by simpa [neg_one_smul] using fourierDiffMatrix1_mulVec_gridCos 3 hm,
    h2c, by simpa [neg_one_smul] using fourierDiffMatrix2_mulVec_gridSin 3 hm.le, hn1, hn2⟩

/-- Concrete `N = 4` witness: exact trigonometric differentiation for `m = 1`, exact Nyquist
eigenpair `D_xx *ᵥ nyquistVec 4 = -4 • nyquistVec 4`, `‖fourierDiffCLM1 4‖ = 1`, and
`‖fourierDiffCLM2 4‖ = 4`. -/
theorem fourierSpectral_four_witness :
    fourierDiffMatrix1 4 *ᵥ gridSin 4 1 = gridCos 4 1 ∧
      fourierDiffMatrix1 4 *ᵥ gridCos 4 1 = -gridSin 4 1 ∧
      fourierDiffMatrix2 4 *ᵥ gridCos 4 1 = -gridCos 4 1 ∧
      fourierDiffMatrix2 4 *ᵥ gridSin 4 1 = -gridSin 4 1 ∧
      fourierDiffMatrix2 4 *ᵥ nyquistVec 4 = -(4 : ℝ) • nyquistVec 4 ∧
      ‖fourierDiffCLM1 4‖ = 1 ∧ ‖fourierDiffCLM2 4‖ = 4 := by
  have hm : 2 * |(1 : ℤ)| < (4 : ℤ) := by norm_num
  have h1s : fourierDiffMatrix1 4 *ᵥ gridSin 4 1 = gridCos 4 1 := by
    simpa using fourierDiffMatrix1_mulVec_gridSin 4 hm
  have h1c : fourierDiffMatrix1 4 *ᵥ gridCos 4 1 = -gridSin 4 1 := by
    simpa [neg_one_smul] using fourierDiffMatrix1_mulVec_gridCos 4 hm
  have hge1 : 1 ≤ ‖fourierDiffCLM1 4‖ := one_le_opNorm_of_norm_sq_eq (fourierDiffCLM1 4) 1 (by
    ext i; rw [fourierDiffCLM1_apply, PiLp.neg_apply, PiLp.toLp_apply, PiLp.toLp_apply,
      WithLp.ofLp_toLp, fourierDiffCLM1_apply, WithLp.ofLp_toLp, h1c, mulVec_neg, h1s,
      Pi.neg_apply])
  exact ⟨h1s, h1c, by simpa [neg_one_smul] using fourierDiffMatrix2_mulVec_gridCos 4 hm.le,
    by simpa [neg_one_smul] using fourierDiffMatrix2_mulVec_gridSin 4 hm.le, by
      have h := fourierDiffMatrix2_mulVec_nyquistVec (N := 4) ⟨2, rfl⟩
      norm_num at h; simpa [neg_smul] using h,
    le_antisymm (norm_fourierDiffCLM1_le_one_of 4 (by decide)) hge1, by
      have h := norm_fourierDiffCLM2_of_even (N := 4) ⟨2, rfl⟩; norm_num at h; exact h⟩

end Witnesses

end Matrix
