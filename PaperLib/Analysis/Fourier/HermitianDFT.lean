module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Hermitian-Symmetric Discrete Fourier Transforms and Gaussian Spectral Synthesis on `ZMod T`

This module develops Hermitian-symmetric discrete Fourier analysis on $\mathbb{Z}/T\mathbb{Z}$
(`ZMod T`, `[NeZero T]`), real trigonometric synthesis from non-negative frequency modes, circulant
spectral covariance matrices, Gaussian spectral synthesis via affine pushforwards of multivariate
Gaussians, and discrete Plancherel identities:

1. **Hermitian frequency sequences (`ZMod.IsHermitianFreq`)**:
   conjugate symmetry $Z(-n) = \overline{Z(n)}$, reality at DC ($n = 0$) and at the Nyquist mode
   ($n = T/2$ for even $T$), closure under zero, addition, and real scalar multiplication, and the
   complete equivalence between Hermitian frequency symmetry and real-valuedness of `ZMod.dft.symm`.
2. **Half-spectrum extension and real trigonometric synthesis**:
   `ZMod.hermitianExtend` extends a half-spectrum `Fin (T / 2 + 1) → ℂ` to `ZMod T` by conjugate
   symmetry, `ZMod.hermitianInvDFTReal` expresses its inverse DFT purely in terms of real
   trigonometric modes (`cos`, `sin`, and alternating Nyquist sign), and
   `ZMod.invDFT_hermitianExtend_eq_ofReal` proves their exact equality.
3. **Linear synthesis matrix and circulant spectral covariance**:
   `ZMod.HermitianFreqCoord`, `ZMod.packHermitianFreq`, `ZMod.hermitianSynthMatrix`,
   `ZMod.hermitianSpectralCov`, `ZMod.hermitianSpectralCovMatrix`, and `ZMod.packHermitianVar`
   realize trigonometric synthesis as matrix-vector multiplication and identify
   `A * diagonal (packHermitianVar T v) * Aᵀ` with the circulant Toeplitz covariance matrix.
4. **Gaussian spectral synthesis, Plancherel identity, and concrete witnesses**:
   pushforward of diagonal frequency-domain `multivariateGaussian` measures to the time domain in
   `ProbabilityTheory`, marginal Gaussian laws, variance and covariance formulas, the real-time
   Plancherel identity `ZMod.sum_sq_hermitianInvDFTReal_eq`, and concrete witnesses for `T = 2`
   (even, Nyquist mode present) and `T = 3` (odd, no Nyquist mode).

## Main declarations

* `ZMod.IsHermitianFreq`, `ZMod.isHermitianFreq_def`, `ZMod.isHermitianFreq_iff`,
  `ZMod.isHermitianFreq_im_zero_at_zero`, `ZMod.isHermitianFreq_im_zero_at_half`,
  `ZMod.isHermitianFreq_zero`, `ZMod.isHermitianFreq_add`, `ZMod.isHermitianFreq_smul_real`,
  `ZMod.invDFT_conj_eq_self`, `ZMod.invDFT_im_eq_zero_of_isHermitianFreq`,
  `ZMod.dft_real_isHermitianFreq`, `ZMod.isHermitianFreq_iff_forall_invDFT_im_eq_zero`.
* `ZMod.hermitianExtend`, `ZMod.hermitianExtend_def`, `ZMod.hermitianExtend_apply`,
  `ZMod.hermitianExtend_apply_le`, `ZMod.hermitianExtend_apply_gt`,
  `ZMod.isHermitianFreq_hermitianExtend_iff`, `ZMod.hermitianInvDFTReal`,
  `ZMod.hermitianInvDFTReal_def`, `ZMod.hermitianInvDFTReal_apply`,
  `ZMod.invDFT_hermitianExtend_eq_ofReal`.
* `ZMod.HermitianFreqCoord`, `ZMod.packHermitianFreq`, `ZMod.hermitianSynthMatrix`,
  `ZMod.hermitianSynthMatrix_mulVec_pack`, `ZMod.hermitianSpectralCov`,
  `ZMod.hermitianSpectralCovMatrix`, `ZMod.packHermitianVar`,
  `ZMod.hermitianSynthMatrix_mul_diagonal_mul_transpose`, `ZMod.hermitianSpectralCov_diag`.
* `ProbabilityTheory.map_hermitianSynth_multivariateGaussian`,
  `ProbabilityTheory.isGaussian_hermitianSynth`, `ProbabilityTheory.variance_eval_hermitianSynth`,
  `ProbabilityTheory.covariance_eval_hermitianSynth`,
  `ProbabilityTheory.measurePreserving_eval_hermitianSynth`.
* `ZMod.sum_sq_hermitianInvDFTReal_eq`, `ZMod.hermitianSpectralCov_two_zero_zero`,
  `ZMod.hermitianSpectralCov_two_zero_one`, `ZMod.hermitianSpectralCov_three_zero_zero`,
  `ZMod.hermitianSpectralCov_three_zero_one`.

## References

* Bogdan Vlahov, Jason Gibson, David D. Fan, Patrick Spieler, Ali-akbar Agha-mohammadi, et al.,
  *Low Frequency Sampling in Model Predictive Path Integral Control*, arXiv:2404.03094 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate Matrix Real ZMod

namespace ZMod

/-! ### Hermitian Frequency Sequences on `ZMod T` -/

section HermitianFreqBasic

variable {T : ℕ}

/-- A frequency-domain sequence `Z : ZMod T → ℂ` is Hermitian-symmetric if `Z (-n) = star (Z n)`
for every `n : ZMod T`. -/
def IsHermitianFreq (Z : ZMod T → ℂ) : Prop :=
  ∀ n : ZMod T, Z (-n) = star (Z n)

/-- Definitional unfolding of `ZMod.IsHermitianFreq`. -/
theorem isHermitianFreq_def (Z : ZMod T → ℂ) :
    IsHermitianFreq Z = ∀ n : ZMod T, Z (-n) = star (Z n) := by rfl

/-- Characterization of `ZMod.IsHermitianFreq`. -/
theorem isHermitianFreq_iff (Z : ZMod T → ℂ) :
    IsHermitianFreq Z ↔ ∀ n : ZMod T, Z (-n) = star (Z n) :=
  Iff.rfl

/-- A Hermitian frequency sequence has zero imaginary part at frequency `0`. -/
theorem isHermitianFreq_im_zero_at_zero {Z : ZMod T → ℂ} (hZ : IsHermitianFreq Z) :
    (Z 0).im = 0 := by
  have h0 : Z 0 = star (Z 0) := by
    simpa only [neg_zero] using hZ 0
  have him := congrArg Complex.im h0
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For even `T`, a Hermitian frequency sequence has zero imaginary part at the Nyquist frequency
`((T / 2 : ℕ) : ZMod T)`. -/
theorem isHermitianFreq_im_zero_at_half {Z : ZMod T → ℂ} (hZ : IsHermitianFreq Z)
    (hT : Even T) : (Z ((T / 2 : ℕ) : ZMod T)).im = 0 := by
  obtain ⟨k, rfl⟩ := hT
  have hhalf : -(((k + k) / 2 : ℕ) : ZMod (k + k)) = (((k + k) / 2 : ℕ) : ZMod (k + k)) := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add]
    have hsum : (k + k) / 2 + (k + k) / 2 = k + k := by omega
    rw [hsum, natCast_self]
  have hval := hZ (((k + k) / 2 : ℕ) : ZMod (k + k))
  rw [hhalf] at hval
  have him := congrArg Complex.im hval
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The zero frequency sequence is Hermitian-symmetric. -/
theorem isHermitianFreq_zero : IsHermitianFreq (0 : ZMod T → ℂ) := by
  intro n
  simp

/-- Sums of Hermitian frequency sequences are Hermitian-symmetric. -/
theorem isHermitianFreq_add {Z₁ Z₂ : ZMod T → ℂ}
    (h₁ : IsHermitianFreq Z₁) (h₂ : IsHermitianFreq Z₂) :
    IsHermitianFreq (Z₁ + Z₂) := by
  intro n
  simp only [Pi.add_apply, star_add, h₁ n, h₂ n]

/-- Real scalar multiples of Hermitian frequency sequences are Hermitian-symmetric. -/
theorem isHermitianFreq_smul_real (c : ℝ) {Z : ZMod T → ℂ} (hZ : IsHermitianFreq Z) :
    IsHermitianFreq (c • Z) := by
  intro n
  simp only [Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
    hZ n]

end HermitianFreqBasic

section HermitianFreqDFT

variable {T : ℕ} [NeZero T]

private lemma star_stdAddChar_aux (a : ZMod T) :
    star (stdAddChar a) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]

/-- The inverse DFT of a Hermitian frequency sequence is fixed by complex conjugation. -/
theorem invDFT_conj_eq_self {Z : ZMod T → ℂ} (hZ : IsHermitianFreq Z) (t : ZMod T) :
    star (𝓕⁻ Z t) = 𝓕⁻ Z t := by
  rw [invDFT_apply, smul_eq_mul, star_mul', star_inv₀, star_sum, Complex.star_def,
    Complex.conj_natCast]
  congr 1
  refine (Fintype.sum_equiv (Equiv.neg (ZMod T)) _ _ fun n ↦ ?_).symm
  rw [Equiv.neg_apply, smul_eq_mul, smul_eq_mul]
  change stdAddChar (n * t) * Z n = star (stdAddChar (-n * t) * Z (-n))
  rw [star_mul', star_stdAddChar_aux, hZ n, neg_mul, neg_neg, star_star]

/-- The inverse DFT of a Hermitian frequency sequence has zero imaginary part everywhere. -/
theorem invDFT_im_eq_zero_of_isHermitianFreq {Z : ZMod T → ℂ} (hZ : IsHermitianFreq Z)
    (t : ZMod T) : (𝓕⁻ Z t).im = 0 := by
  have him := congrArg Complex.im (invDFT_conj_eq_self hZ t)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The DFT of a sequence with zero imaginary part everywhere is Hermitian-symmetric. -/
theorem dft_real_isHermitianFreq {x : ZMod T → ℂ} (hx : ∀ t : ZMod T, (x t).im = 0) :
    IsHermitianFreq (𝓕 x) := by
  intro n
  rw [dft_apply, dft_apply, star_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hxt : star (x t) = x t := Complex.ext (by simp) (by simp [hx t])
  rw [smul_eq_mul, smul_eq_mul, star_mul', star_stdAddChar_aux, hxt, mul_neg, neg_neg]

/-- A frequency sequence `Z : ZMod T → ℂ` is Hermitian-symmetric if and only if its inverse DFT
has zero imaginary part everywhere. -/
theorem isHermitianFreq_iff_forall_invDFT_im_eq_zero (Z : ZMod T → ℂ) :
    IsHermitianFreq Z ↔ ∀ t : ZMod T, (𝓕⁻ Z t).im = 0 := by
  refine ⟨fun hZ t ↦ invDFT_im_eq_zero_of_isHermitianFreq hZ t, fun him ↦ ?_⟩
  simpa only [dft.apply_symm_apply] using dft_real_isHermitianFreq him

end HermitianFreqDFT

/-! ### Half-Spectrum Extension and Real Trigonometric Form -/

section HalfSpectrum

/-- Extend a half-spectrum `Z : Fin (T / 2 + 1) → ℂ` to all frequencies `ZMod T` by conjugate
symmetry `Z (T - n.val)` for `n.val > T / 2`. -/
def hermitianExtend (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) (n : ZMod T) : ℂ :=
  if h : n.val ≤ T / 2 then Z ⟨n.val, Nat.lt_succ_of_le h⟩
  else star (Z ⟨T - n.val, by omega⟩)

/-- Function-level definitional formula for `ZMod.hermitianExtend`. -/
theorem hermitianExtend_def (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) :
    hermitianExtend T Z = fun n ↦
      if h : n.val ≤ T / 2 then Z ⟨n.val, Nat.lt_succ_of_le h⟩
      else star (Z ⟨T - n.val, by omega⟩) := by rfl

/-- Pointwise evaluation formula for `ZMod.hermitianExtend`. -/
@[simp, grind =]
theorem hermitianExtend_apply (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) (n : ZMod T) :
    hermitianExtend T Z n =
      if h : n.val ≤ T / 2 then Z ⟨n.val, Nat.lt_succ_of_le h⟩
      else star (Z ⟨T - n.val, by omega⟩) := by rfl

/-- Evaluation of `ZMod.hermitianExtend` in the lower half-spectrum `n.val ≤ T / 2`. -/
theorem hermitianExtend_apply_le {T : ℕ} (Z : Fin (T / 2 + 1) → ℂ) {n : ZMod T}
    (h : n.val ≤ T / 2) :
    hermitianExtend T Z n = Z ⟨n.val, Nat.lt_succ_of_le h⟩ := by
  simp [hermitianExtend_apply, h]

/-- Evaluation of `ZMod.hermitianExtend` in the upper half-spectrum `T / 2 < n.val`. -/
theorem hermitianExtend_apply_gt {T : ℕ} (Z : Fin (T / 2 + 1) → ℂ) {n : ZMod T}
    (h : T / 2 < n.val) :
    hermitianExtend T Z n = star (Z ⟨T - n.val, by omega⟩) := by
  simp [hermitianExtend_apply, Nat.not_le.mpr h]

/-- The half-spectrum extension `ZMod.hermitianExtend T Z` is Hermitian-symmetric if and only if
the DC mode is real and, for even `T`, the Nyquist mode is real. -/
theorem isHermitianFreq_hermitianExtend_iff {T : ℕ} [NeZero T]
    (Z : Fin (T / 2 + 1) → ℂ) :
    IsHermitianFreq (hermitianExtend T Z) ↔
      (Z 0).im = 0 ∧ (Even T → (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).im = 0) := by
  have hfin0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le (T / 2))⟩ : Fin (T / 2 + 1)) = 0 := rfl
  constructor
  · intro h
    refine ⟨?_, fun hT ↦ ?_⟩
    · have h0 := isHermitianFreq_im_zero_at_zero h
      rw [hermitianExtend_apply_le Z (by simp)] at h0
      simpa only [val_zero, hfin0] using h0
    · have hh := isHermitianFreq_im_zero_at_half h hT
      have hTpos : 0 < T := NeZero.pos T
      have hval : ((T / 2 : ℕ) : ZMod T).val = T / 2 :=
        val_natCast_of_lt (Nat.div_lt_self hTpos (by decide))
      rw [hermitianExtend_apply_le Z (by rw [hval])] at hh
      simpa [hval] using hh
  · rintro ⟨h0, hhalf⟩ n
    by_cases hn0 : n = 0
    · subst hn0
      have hstar : star (Z 0) = Z 0 := Complex.ext (by simp) (by simp [h0])
      rw [neg_zero, hermitianExtend_apply_le Z (by simp)]
      simp only [val_zero, hfin0, hstar]
    · have hn_pos : 0 < n.val := val_pos.mpr hn0
      have hn_lt : n.val < T := val_lt n
      have hneg_val : (-n).val = T - n.val := by
        have : NeZero n := ⟨hn0⟩
        exact val_neg_of_ne_zero n
      by_cases hle : n.val ≤ T / 2
      · by_cases hmid : Even T ∧ n.val = T / 2
        · obtain ⟨hTe, hnv⟩ := hmid
          have hT2 : T - n.val = T / 2 := by
            obtain ⟨k, rfl⟩ := hTe
            omega
          have hneg_le : (-n).val ≤ T / 2 := by omega
          rw [hermitianExtend_apply_le Z hneg_le, hermitianExtend_apply_le Z hle]
          have hidx1 : (⟨(-n).val, Nat.lt_succ_of_le hneg_le⟩ : Fin (T / 2 + 1)) =
              ⟨T / 2, Nat.lt_succ_self (T / 2)⟩ := by
            ext; exact hneg_val.trans hT2
          have hidx2 : (⟨n.val, Nat.lt_succ_of_le hle⟩ : Fin (T / 2 + 1)) =
              ⟨T / 2, Nat.lt_succ_self (T / 2)⟩ := by
            ext; exact hnv
          rw [hidx1, hidx2]
          exact Complex.ext (by simp) (by simp [hhalf hTe])
        · have hneg_gt : T / 2 < (-n).val := by
            rw [hneg_val]
            by_cases hTe : Even T
            · obtain ⟨k, rfl⟩ := hTe
              have hne : n.val ≠ (k + k) / 2 := fun h ↦ hmid ⟨⟨k, rfl⟩, h⟩
              omega
            · have hodd : T % 2 = 1 := Nat.not_even_iff.mp hTe
              omega
          rw [hermitianExtend_apply_gt Z hneg_gt, hermitianExtend_apply_le Z hle]
          congr 2
          ext
          dsimp
          rw [hneg_val]
          omega
      · have hgt : T / 2 < n.val := Nat.not_le.mp hle
        have hneg_le : (-n).val ≤ T / 2 := by omega
        rw [hermitianExtend_apply_le Z hneg_le, hermitianExtend_apply_gt Z hgt, star_star]
        congr 1
        ext
        exact hneg_val

/-- Real trigonometric synthesis of a half-spectrum `Z : Fin (T / 2 + 1) → ℂ` at time index
`t : Fin T`. -/
def hermitianInvDFTReal (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) (t : Fin T) : ℝ :=
  (T : ℝ)⁻¹ * (Z 0).re +
    (2 / (T : ℝ)) * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
      ((Z (Fin.ofNat (T / 2 + 1) n)).re * Real.cos (2 * Real.pi * n * t.val / T) -
        (Z (Fin.ofNat (T / 2 + 1) n)).im * Real.sin (2 * Real.pi * n * t.val / T)) +
    if Even T then (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val *
      (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re else 0

/-- Function-level definitional formula for `ZMod.hermitianInvDFTReal`. -/
theorem hermitianInvDFTReal_def (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) :
    hermitianInvDFTReal T Z = fun (t : Fin T) ↦
      (T : ℝ)⁻¹ * (Z 0).re +
        (2 / (T : ℝ)) * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
          ((Z (Fin.ofNat (T / 2 + 1) n)).re * Real.cos (2 * Real.pi * n * t.val / T) -
            (Z (Fin.ofNat (T / 2 + 1) n)).im * Real.sin (2 * Real.pi * n * t.val / T)) +
        if Even T then (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val *
          (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re else 0 := by rfl

/-- Pointwise evaluation formula for `ZMod.hermitianInvDFTReal`. -/
@[simp, grind =]
theorem hermitianInvDFTReal_apply (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) (t : Fin T) :
    hermitianInvDFTReal T Z t =
      (T : ℝ)⁻¹ * (Z 0).re +
        (2 / (T : ℝ)) * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
          ((Z (Fin.ofNat (T / 2 + 1) n)).re * Real.cos (2 * Real.pi * n * t.val / T) -
            (Z (Fin.ofNat (T / 2 + 1) n)).im * Real.sin (2 * Real.pi * n * t.val / T)) +
        if Even T then (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val *
          (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re else 0 := by rfl

private lemma stdAddChar_nat_mul_eq_exp {T : ℕ} [NeZero T] (n t : ℕ) :
    stdAddChar ((n : ZMod T) * (t : ZMod T)) =
      Complex.exp (2 * Real.pi * Complex.I * (n * t : ℝ) / T) := by
  have hcast : ((n : ZMod T) * (t : ZMod T)) = (((n * t : ℕ) : ℤ) : ZMod T) := by
    push_cast
    rfl
  rw [hcast, stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma pair_conj_term_eq {T : ℕ} [NeZero T] (Z : Fin (T / 2 + 1) → ℂ)
    (t : Fin T) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < (T + 1) / 2) :
    stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) +
      stdAddChar (((T - n : ℕ) : ZMod T) * (t.val : ZMod T)) *
        hermitianExtend T Z ((T - n : ℕ) : ZMod T) =
      ((2 * ((Z (Fin.ofNat (T / 2 + 1) n)).re * Real.cos (2 * Real.pi * n * t.val / T) -
        (Z (Fin.ofNat (T / 2 + 1) n)).im * Real.sin (2 * Real.pi * n * t.val / T)) : ℝ) : ℂ) := by
  have hn_lt_T : n < T := by omega
  have hTn_lt_T : T - n < T := by omega
  have hn_val : (n : ZMod T).val = n := val_natCast_of_lt hn_lt_T
  have hTn_val : ((T - n : ℕ) : ZMod T).val = T - n := val_natCast_of_lt hTn_lt_T
  have hle : (n : ZMod T).val ≤ T / 2 := by rw [hn_val]; omega
  have hgt : T / 2 < ((T - n : ℕ) : ZMod T).val := by rw [hTn_val]; omega
  have hneg_cast : ((T - n : ℕ) : ZMod T) = -(n : ZMod T) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.sub_add_cancel hn_lt_T.le, natCast_self]
  have hidx1 : (⟨(n : ZMod T).val, Nat.lt_succ_of_le hle⟩ : Fin (T / 2 + 1)) =
      Fin.ofNat (T / 2 + 1) n := by
    ext
    simp [hn_val, Nat.mod_eq_of_lt (by omega : n < T / 2 + 1)]
  have hidx2 : (⟨T - ((T - n : ℕ) : ZMod T).val, by omega⟩ : Fin (T / 2 + 1)) =
      Fin.ofNat (T / 2 + 1) n := by
    ext
    simp [hTn_val, Nat.mod_eq_of_lt (by omega : n < T / 2 + 1)]
    omega
  rw [hermitianExtend_apply_le Z hle, hermitianExtend_apply_gt Z hgt, hidx1, hidx2,
    hneg_cast, neg_mul, ← star_stdAddChar_aux, ← star_mul']
  set w : ℂ := stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * Z (Fin.ofNat (T / 2 + 1) n)
  have hadd : w + star w = ((2 * w.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hadd]
  congr 1
  have hchar : stdAddChar ((n : ZMod T) * (t.val : ZMod T)) =
      (Real.cos (2 * Real.pi * n * t.val / T) : ℂ) +
        (Real.sin (2 * Real.pi * n * t.val / T) : ℂ) * Complex.I := by
    rw [stdAddChar_nat_mul_eq_exp]
    have harg : (2 * Real.pi * Complex.I * (n * t.val : ℝ) / T) =
        ((2 * Real.pi * n * t.val / T : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [w, hchar, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- When the DC mode and (for even `T`) the Nyquist mode of `Z` are real, the inverse DFT of
`ZMod.hermitianExtend T Z` equals the real trigonometric synthesis `ZMod.hermitianInvDFTReal`. -/
theorem invDFT_hermitianExtend_eq_ofReal {T : ℕ} [NeZero T]
    (Z : Fin (T / 2 + 1) → ℂ) (h0 : (Z 0).im = 0)
    (hHalf : Even T → (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).im = 0) (t : Fin T) :
    𝓕⁻ (hermitianExtend T Z) (t.val : ZMod T) = (hermitianInvDFTReal T Z t : ℂ) := by
  have hTpos : 0 < T := NeZero.pos T
  have hfin0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le (T / 2))⟩ : Fin (T / 2 + 1)) = 0 := rfl
  rw [invDFT_apply, smul_eq_mul]
  have hsum_range :
      ∑ n : ZMod T, stdAddChar (n * (t.val : ZMod T)) • hermitianExtend T Z n =
        ∑ n ∈ Finset.range T,
          stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) := by
    refine Finset.sum_bij (fun n _ ↦ n.val) ?_ ?_ ?_ ?_
    · intro n _
      exact Finset.mem_range.mpr (val_lt n)
    · intro a _ b _ hab
      rw [← natCast_zmod_val a, ← natCast_zmod_val b, hab]
    · intro n hn
      exact ⟨(n : ZMod T), Finset.mem_univ _, val_natCast_of_lt (Finset.mem_range.mp hn)⟩
    · intro n _
      rw [natCast_zmod_val, smul_eq_mul]
  rw [hsum_range]
  have hsplit_all :
      ∑ n ∈ Finset.range T,
        stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) =
      hermitianExtend T Z 0 +
        (∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
          (stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) +
            stdAddChar (((T - n : ℕ) : ZMod T) * (t.val : ZMod T)) *
              hermitianExtend T Z ((T - n : ℕ) : ZMod T))) +
        (if Even T then
          stdAddChar (((T / 2 : ℕ) : ZMod T) * (t.val : ZMod T)) *
            hermitianExtend T Z ((T / 2 : ℕ) : ZMod T)
        else 0) := by
    have h0_mem : 0 ∈ Finset.range T := Finset.mem_range.mpr hTpos
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have herase0 : (Finset.range T).erase 0 = Finset.Ico 1 T := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [herase0, show stdAddChar (((0 : ℕ) : ZMod T) * (t.val : ZMod T)) *
        hermitianExtend T Z ((0 : ℕ) : ZMod T) = hermitianExtend T Z 0 by simp]
    have hle1 : 1 ≤ (T + 1) / 2 := by omega
    have hle2 : (T + 1) / 2 ≤ T := by omega
    rw [← Finset.sum_Ico_consecutive _ hle1 hle2]
    have hIco_upper :
        ∑ n ∈ Finset.Ico ((T + 1) / 2) T,
          stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) =
        ∑ n ∈ Finset.Ico (T / 2 + 1) T,
          stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) +
          if Even T then
            stdAddChar (((T / 2 : ℕ) : ZMod T) * (t.val : ZMod T)) *
              hermitianExtend T Z ((T / 2 : ℕ) : ZMod T)
          else 0 := by
      by_cases hTe : Even T
      · have heq : (T + 1) / 2 = T / 2 := by obtain ⟨k, rfl⟩ := hTe; omega
        have hlt : T / 2 < T := Nat.div_lt_self hTpos (by decide)
        simp only [hTe, ite_true, heq]
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt, add_comm]
      · have heq : (T + 1) / 2 = T / 2 + 1 := by
          have hodd : T % 2 = 1 := Nat.not_even_iff.mp hTe
          omega
        simp only [hTe, ite_false, heq, add_zero]
    rw [hIco_upper]
    have hbij :
        ∑ n ∈ Finset.Ico (T / 2 + 1) T,
          stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) =
        ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
          stdAddChar (((T - n : ℕ) : ZMod T) * (t.val : ZMod T)) *
            hermitianExtend T Z ((T - n : ℕ) : ZMod T) := by
      refine Finset.sum_bij (fun n _ ↦ T - n) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Ico] at hn ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨T - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        rw [show T - (T - n) = n by omega]
    rw [hbij, Finset.sum_add_distrib]
    ring
  rw [hsplit_all]
  have hDC : hermitianExtend T Z 0 = ((Z 0).re : ℂ) := by
    rw [hermitianExtend_apply_le Z (by simp)]
    simp only [val_zero, hfin0]
    exact Complex.ext rfl (by simp [h0])
  have hPairs :
      ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        (stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) +
          stdAddChar (((T - n : ℕ) : ZMod T) * (t.val : ZMod T)) *
            hermitianExtend T Z ((T - n : ℕ) : ZMod T)) =
      ((2 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        ((Z (Fin.ofNat (T / 2 + 1) n)).re * Real.cos (2 * Real.pi * n * t.val / T) -
          (Z (Fin.ofNat (T / 2 + 1) n)).im * Real.sin (2 * Real.pi * n * t.val / T)) : ℝ) : ℂ) := by
    have hcongr :
        ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
          (stdAddChar ((n : ZMod T) * (t.val : ZMod T)) * hermitianExtend T Z (n : ZMod T) +
            stdAddChar (((T - n : ℕ) : ZMod T) * (t.val : ZMod T)) *
              hermitianExtend T Z ((T - n : ℕ) : ZMod T)) =
        ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
          ((2 * ((Z (Fin.ofNat (T / 2 + 1) n)).re *
              Real.cos (2 * Real.pi * n * t.val / T) -
            (Z (Fin.ofNat (T / 2 + 1) n)).im *
              Real.sin (2 * Real.pi * n * t.val / T)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      exact pair_conj_term_eq Z t hn.1 hn.2
    rw [hcongr, ← Complex.ofReal_sum, ← Finset.mul_sum]
  have hNyq :
      (if Even T then
        stdAddChar (((T / 2 : ℕ) : ZMod T) * (t.val : ZMod T)) *
          hermitianExtend T Z ((T / 2 : ℕ) : ZMod T)
      else 0) =
      (((if Even T then (-1 : ℝ) ^ t.val *
        (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re else 0 : ℝ)) : ℂ) := by
    split_ifs with hTe
    · have hval : ((T / 2 : ℕ) : ZMod T).val = T / 2 :=
        val_natCast_of_lt (Nat.div_lt_self hTpos (by decide))
      have hext : hermitianExtend T Z ((T / 2 : ℕ) : ZMod T) =
          ((Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re : ℂ) := by
        rw [hermitianExtend_apply_le Z (by rw [hval])]
        have hidx : (⟨((T / 2 : ℕ) : ZMod T).val,
            Nat.lt_succ_of_le (by rw [hval])⟩ : Fin (T / 2 + 1)) =
            ⟨T / 2, Nat.lt_succ_self (T / 2)⟩ := by
          ext; exact hval
        rw [hidx]
        exact Complex.ext rfl (by simp [hHalf hTe])
      have hchar : stdAddChar (((T / 2 : ℕ) : ZMod T) * (t.val : ZMod T)) =
          (((-1 : ℝ) ^ t.val : ℝ) : ℂ) := by
        rw [stdAddChar_nat_mul_eq_exp]
        obtain ⟨k, rfl⟩ := hTe
        have hk0 : (k : ℂ) ≠ 0 := by
          intro hk
          have : k = 0 := Nat.cast_eq_zero.mp hk
          omega
        have harg :
            2 * Real.pi * Complex.I * (((k + k) / 2 : ℕ) * t.val : ℝ) / (k + k : ℕ) =
              t.val * (Real.pi * Complex.I) := by
          have hdiv : (k + k) / 2 = k := by omega
          rw [hdiv]
          push_cast
          field_simp
          ring
        rw [harg, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
        push_cast
        rfl
      rw [hchar, hext]
      push_cast
      rfl
    · simp
  rw [hDC, hPairs, hNyq]
  have hreal :
      (T : ℝ)⁻¹ *
          ((Z 0).re +
            2 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
              ((Z (Fin.ofNat (T / 2 + 1) n)).re * Real.cos (2 * Real.pi * n * t.val / T) -
                (Z (Fin.ofNat (T / 2 + 1) n)).im * Real.sin (2 * Real.pi * n * t.val / T)) +
            if Even T then (-1 : ℝ) ^ t.val *
              (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re else 0) =
      hermitianInvDFTReal T Z t := by
    rw [hermitianInvDFTReal_apply]
    split_ifs <;> ring
  rw [← hreal]
  push_cast
  ring

end HalfSpectrum

/-! ### Linear Synthesis Matrix and Circulant Spectral Covariance -/

section SynthesisMatrix

/-- Coordinate index type for the real packing of a Hermitian-symmetric DFT spectrum of length `T`:
the DC real part (`Sum.inl ()`), cosine/sine pairs for positive frequencies `1 ≤ k + 1 < (T+1)/2`
(`Sum.inr (Sum.inl (k, false/true))`), and the Nyquist real part when `Even T`
(`Sum.inr (Sum.inr ())`). -/
abbrev HermitianFreqCoord (T : ℕ) : Type :=
  Unit ⊕ (Fin ((T - 1) / 2) × Bool) ⊕ (if Even T then Unit else Empty)

/-- Finite-type instance for the parity-conditional Nyquist index summand. -/
instance instFintypeIteEvenUnitEmpty (T : ℕ) :
    Fintype (if Even T then Unit else Empty) := by
  split_ifs
  · infer_instance
  · infer_instance

/-- Decidable equality on the parity-conditional Nyquist index summand. -/
instance instDecidableEqIteEvenUnitEmpty (T : ℕ) :
    DecidableEq (if Even T then Unit else Empty) := by
  split_ifs
  · infer_instance
  · infer_instance

/-- Pack a half-spectrum `Z : Fin (T / 2 + 1) → ℂ` into a real vector indexed by
`ZMod.HermitianFreqCoord T`. -/
def packHermitianFreq (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) : HermitianFreqCoord T → ℝ
  | Sum.inl () => (Z 0).re
  | Sum.inr (Sum.inl (k, false)) => (Z ⟨(k : ℕ) + 1, by omega⟩).re
  | Sum.inr (Sum.inl (k, true)) => (Z ⟨(k : ℕ) + 1, by omega⟩).im
  | Sum.inr (Sum.inr _) => (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re

/-- Function-level definitional formula for `ZMod.packHermitianFreq`. -/
theorem packHermitianFreq_def (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) :
    packHermitianFreq T Z = fun
      | Sum.inl () => (Z 0).re
      | Sum.inr (Sum.inl (k, false)) => (Z ⟨(k : ℕ) + 1, by omega⟩).re
      | Sum.inr (Sum.inl (k, true)) => (Z ⟨(k : ℕ) + 1, by omega⟩).im
      | Sum.inr (Sum.inr _) => (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re := by rfl

/-- Pointwise evaluation formula for `ZMod.packHermitianFreq`. -/
@[simp, grind =]
theorem packHermitianFreq_apply (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) (j : HermitianFreqCoord T) :
    packHermitianFreq T Z j = match j with
      | Sum.inl () => (Z 0).re
      | Sum.inr (Sum.inl (k, false)) => (Z ⟨(k : ℕ) + 1, by omega⟩).re
      | Sum.inr (Sum.inl (k, true)) => (Z ⟨(k : ℕ) + 1, by omega⟩).im
      | Sum.inr (Sum.inr _) => (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re := by
  cases j with
  | inl u => cases u; rfl
  | inr j =>
    cases j with
    | inl kb =>
      rcases kb with ⟨k, b⟩
      cases b <;> rfl
    | inr u => rfl

/-- Real trigonometric synthesis matrix `Fin T × HermitianFreqCoord T → ℝ` mapping packed
frequency coordinates to the time-domain signal `hermitianInvDFTReal T Z`. -/
def hermitianSynthMatrix (T : ℕ) : Matrix (Fin T) (HermitianFreqCoord T) ℝ :=
  Matrix.of fun t j ↦ match j with
    | Sum.inl () => (T : ℝ)⁻¹
    | Sum.inr (Sum.inl (k, false)) =>
        (2 / (T : ℝ)) * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * t.val / T)
    | Sum.inr (Sum.inl (k, true)) =>
        -(2 / (T : ℝ)) * Real.sin (2 * Real.pi * ((k : ℕ) + 1) * t.val / T)
    | Sum.inr (Sum.inr _) => (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val

/-- Function-level definitional formula for `ZMod.hermitianSynthMatrix`. -/
theorem hermitianSynthMatrix_def (T : ℕ) :
    hermitianSynthMatrix T = Matrix.of fun t j ↦ match j with
      | Sum.inl () => (T : ℝ)⁻¹
      | Sum.inr (Sum.inl (k, false)) =>
          (2 / (T : ℝ)) * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * t.val / T)
      | Sum.inr (Sum.inl (k, true)) =>
          -(2 / (T : ℝ)) * Real.sin (2 * Real.pi * ((k : ℕ) + 1) * t.val / T)
      | Sum.inr (Sum.inr _) => (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val := by rfl

/-- Entrywise evaluation formula for `ZMod.hermitianSynthMatrix`. -/
@[simp, grind =]
theorem hermitianSynthMatrix_apply (T : ℕ) (t : Fin T) (j : HermitianFreqCoord T) :
    hermitianSynthMatrix T t j = match j with
      | Sum.inl () => (T : ℝ)⁻¹
      | Sum.inr (Sum.inl (k, false)) =>
          (2 / (T : ℝ)) * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * t.val / T)
      | Sum.inr (Sum.inl (k, true)) =>
          -(2 / (T : ℝ)) * Real.sin (2 * Real.pi * ((k : ℕ) + 1) * t.val / T)
      | Sum.inr (Sum.inr _) => (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val := by rfl

private lemma sum_ite_even_const {T : ℕ} (c : ℝ) :
    ∑ _u : (if Even T then Unit else Empty), c = if Even T then c else 0 := by
  by_cases h : Even T
  · have hsum :
        ∑ _u : (if Even T then Unit else Empty), c = ∑ _u : Unit, c :=
      Fintype.sum_equiv (Equiv.cast (by simp [h])) _ _ (fun _ ↦ rfl)
    simp [h, hsum]
  · have hsum :
        ∑ _u : (if Even T then Unit else Empty), c = ∑ _u : Empty, c :=
      Fintype.sum_equiv (Equiv.cast (by simp [h])) _ _ (fun _ ↦ rfl)
    simp [h, hsum]

/-- Matrix-vector multiplication by `ZMod.hermitianSynthMatrix T` on `ZMod.packHermitianFreq T Z`
equals `ZMod.hermitianInvDFTReal T Z`. -/
theorem hermitianSynthMatrix_mulVec_pack (T : ℕ) (Z : Fin (T / 2 + 1) → ℂ) :
    (hermitianSynthMatrix T).mulVec (packHermitianFreq T Z) = hermitianInvDFTReal T Z := by
  ext t
  rcases eq_or_ne T 0 with rfl | hTne
  · exact Fin.elim0 t
  have hTpos : 0 < T := Nat.pos_of_ne_zero hTne
  rw [Matrix.mulVec, dotProduct, hermitianInvDFTReal_apply, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fintype.sum_bool,
    hermitianSynthMatrix_apply, packHermitianFreq_apply]
  have hnyq :
      ∑ _u : (if Even T then Unit else Empty),
        (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val * (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re =
      if Even T then (T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val *
        (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).re else 0 :=
    sum_ite_even_const _
  have hpair :
      ∑ k : Fin ((T - 1) / 2),
        (-(2 / (T : ℝ)) * Real.sin (2 * Real.pi * ((k : ℕ) + 1) * t.val / T) *
            (Z ⟨(k : ℕ) + 1, by omega⟩).im +
          (2 / (T : ℝ)) * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * t.val / T) *
            (Z ⟨(k : ℕ) + 1, by omega⟩).re) =
      (2 / (T : ℝ)) * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        ((Z (Fin.ofNat (T / 2 + 1) n)).re * Real.cos (2 * Real.pi * n * t.val / T) -
          (Z (Fin.ofNat (T / 2 + 1) n)).im * Real.sin (2 * Real.pi * n * t.val / T)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_Ico]
      omega
    · intro a _ b _ hab
      ext
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp
      omega
    · intro k _
      have hlt : (k : ℕ) + 1 < T / 2 + 1 := by omega
      have hfin : Fin.ofNat (T / 2 + 1) ((k : ℕ) + 1) = ⟨(k : ℕ) + 1, hlt⟩ := by
        ext
        simp [Nat.mod_eq_of_lt hlt]
      rw [hfin]
      push_cast
      ring
  rw [hnyq, hpair]
  ring

/-- Spectral covariance entry `hermitianSpectralCov T v s t` for a real frequency variance profile
`v : ℕ → ℝ`. -/
def hermitianSpectralCov (T : ℕ) (v : ℕ → ℝ) (s t : Fin T) : ℝ :=
  (T : ℝ) ^ (-2 : ℤ) *
    (v 0 +
      4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        v n * Real.cos (2 * Real.pi * n * ((t.val : ℤ) - s.val) / T) +
      if Even T then v (T / 2) * (-1 : ℝ) ^ (t.val + s.val) else 0)

/-- Function-level definitional formula for `ZMod.hermitianSpectralCov`. -/
theorem hermitianSpectralCov_def (T : ℕ) (v : ℕ → ℝ) :
    hermitianSpectralCov T v = fun (s t : Fin T) ↦
      (T : ℝ) ^ (-2 : ℤ) *
        (v 0 +
          4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
            v n * Real.cos (2 * Real.pi * n * ((t.val : ℤ) - s.val) / T) +
          if Even T then v (T / 2) * (-1 : ℝ) ^ (t.val + s.val) else 0) := by rfl

/-- Pointwise evaluation formula for `ZMod.hermitianSpectralCov`. -/
@[simp, grind =]
theorem hermitianSpectralCov_apply (T : ℕ) (v : ℕ → ℝ) (s t : Fin T) :
    hermitianSpectralCov T v s t =
      (T : ℝ) ^ (-2 : ℤ) *
        (v 0 +
          4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
            v n * Real.cos (2 * Real.pi * n * ((t.val : ℤ) - s.val) / T) +
          if Even T then v (T / 2) * (-1 : ℝ) ^ (t.val + s.val) else 0) := by rfl

/-- Circulant spectral covariance matrix `Fin T × Fin T → ℝ` induced by frequency variances
`v : ℕ → ℝ`. -/
def hermitianSpectralCovMatrix (T : ℕ) (v : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of (hermitianSpectralCov T v)

/-- Matrix-level definitional formula for `ZMod.hermitianSpectralCovMatrix`. -/
theorem hermitianSpectralCovMatrix_def (T : ℕ) (v : ℕ → ℝ) :
    hermitianSpectralCovMatrix T v = Matrix.of (hermitianSpectralCov T v) := by rfl

/-- Entrywise evaluation formula for `ZMod.hermitianSpectralCovMatrix`. -/
@[simp, grind =]
theorem hermitianSpectralCovMatrix_apply (T : ℕ) (v : ℕ → ℝ) (s t : Fin T) :
    hermitianSpectralCovMatrix T v s t = hermitianSpectralCov T v s t := by rfl

/-- Pack a frequency variance profile `v : ℕ → ℝ` onto `ZMod.HermitianFreqCoord T`. -/
def packHermitianVar (T : ℕ) (v : ℕ → ℝ) : HermitianFreqCoord T → ℝ
  | Sum.inl () => v 0
  | Sum.inr (Sum.inl (k, _)) => v ((k : ℕ) + 1)
  | Sum.inr (Sum.inr _) => v (T / 2)

/-- Function-level definitional formula for `ZMod.packHermitianVar`. -/
theorem packHermitianVar_def (T : ℕ) (v : ℕ → ℝ) :
    packHermitianVar T v = fun
      | Sum.inl () => v 0
      | Sum.inr (Sum.inl (k, _)) => v ((k : ℕ) + 1)
      | Sum.inr (Sum.inr _) => v (T / 2) := by rfl

/-- Pointwise evaluation formula for `ZMod.packHermitianVar`. -/
@[simp, grind =]
theorem packHermitianVar_apply (T : ℕ) (v : ℕ → ℝ) (j : HermitianFreqCoord T) :
    packHermitianVar T v j = match j with
      | Sum.inl () => v 0
      | Sum.inr (Sum.inl (k, _)) => v ((k : ℕ) + 1)
      | Sum.inr (Sum.inr _) => v (T / 2) := by
  cases j with
  | inl u => cases u; rfl
  | inr j =>
    cases j with
    | inl kb => rcases kb with ⟨k, b⟩; rfl
    | inr u => rfl

/-- Congruence identity `hermitianSynthMatrix T * diagonal (packHermitianVar T v) *
(hermitianSynthMatrix T)ᵀ = hermitianSpectralCovMatrix T v`. -/
theorem hermitianSynthMatrix_mul_diagonal_mul_transpose (T : ℕ) (v : ℕ → ℝ) :
    hermitianSynthMatrix T * Matrix.diagonal (packHermitianVar T v) *
      (hermitianSynthMatrix T).transpose = hermitianSpectralCovMatrix T v := by
  ext s t
  rcases eq_or_ne T 0 with rfl | hTne
  · exact Fin.elim0 s
  have hTpos : 0 < T := Nat.pos_of_ne_zero hTne
  rw [Matrix.mul_apply, hermitianSpectralCovMatrix_apply, hermitianSpectralCov_apply]
  have hmul :
      ∑ j : HermitianFreqCoord T,
        (hermitianSynthMatrix T * Matrix.diagonal (packHermitianVar T v)) s j *
          (hermitianSynthMatrix T).transpose j t =
      ∑ j : HermitianFreqCoord T,
        hermitianSynthMatrix T s j * packHermitianVar T v j * hermitianSynthMatrix T t j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hmul, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fintype.sum_bool,
    hermitianSynthMatrix_apply, packHermitianVar_apply]
  have hnyq :
      ∑ _u : (if Even T then Unit else Empty),
        (T : ℝ)⁻¹ * (-1 : ℝ) ^ s.val * v (T / 2) * ((T : ℝ)⁻¹ * (-1 : ℝ) ^ t.val) =
      if Even T then (T : ℝ) ^ (-2 : ℤ) * (v (T / 2) * (-1 : ℝ) ^ (t.val + s.val)) else 0 := by
    rw [sum_ite_even_const]
    split_ifs with hTe
    · rw [pow_add, zpow_neg, zpow_two]
      ring
    · rfl
  have hpair :
      ∑ k : Fin ((T - 1) / 2),
        (-(2 / (T : ℝ)) * Real.sin (2 * Real.pi * ((k : ℕ) + 1) * s.val / T) * v ((k : ℕ) + 1) *
            (-(2 / (T : ℝ)) * Real.sin (2 * Real.pi * ((k : ℕ) + 1) * t.val / T)) +
          (2 / (T : ℝ)) * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * s.val / T) * v ((k : ℕ) + 1) *
            ((2 / (T : ℝ)) * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * t.val / T))) =
      (T : ℝ) ^ (-2 : ℤ) * (4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        v n * Real.cos (2 * Real.pi * n * ((t.val : ℤ) - s.val) / T)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_Ico]
      omega
    · intro a _ b _ hab
      ext
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp
      omega
    · intro k _
      have hcos_sub :
          Real.cos (2 * Real.pi * ((k : ℕ) + 1) * t.val / T) *
              Real.cos (2 * Real.pi * ((k : ℕ) + 1) * s.val / T) +
            Real.sin (2 * Real.pi * ((k : ℕ) + 1) * t.val / T) *
              Real.sin (2 * Real.pi * ((k : ℕ) + 1) * s.val / T) =
          Real.cos (2 * Real.pi * (((k : ℕ) + 1 : ℕ) : ℝ) * ((t.val : ℤ) - s.val) / T) := by
        rw [← Real.cos_sub]
        congr 1
        push_cast
        ring
      rw [← hcos_sub, zpow_neg, zpow_two]
      ring
  rw [hnyq, hpair, zpow_neg, zpow_two]
  split_ifs <;> ring

/-- Diagonal entries of `ZMod.hermitianSpectralCov` are constant in the time index `t`. -/
theorem hermitianSpectralCov_diag (T : ℕ) (v : ℕ → ℝ) (t : Fin T) :
    hermitianSpectralCov T v t t =
      (T : ℝ) ^ (-2 : ℤ) *
        (v 0 + 4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), v n +
          if Even T then v (T / 2) else 0) := by
  rw [hermitianSpectralCov_apply]
  have hcos :
      ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        v n * Real.cos (2 * Real.pi * n * ((t.val : ℤ) - t.val) / T) =
      ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), v n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  have hpow : (-1 : ℝ) ^ (t.val + t.val) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hcos, hpow]
  simp only [mul_one]

end SynthesisMatrix

end ZMod

/-! ### Gaussian Spectral Synthesis -/

namespace ProbabilityTheory

open ZMod

section GaussianSynthesis

/-- Non-negativity of `ZMod.packHermitianVar T v` when `0 ≤ v n` for all `n`. -/
theorem packHermitianVar_nonneg (T : ℕ) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) :
    0 ≤ packHermitianVar T v := by
  intro j
  cases j with
  | inl u => cases u; exact hv 0
  | inr j =>
    cases j with
    | inl kb => rcases kb with ⟨k, b⟩; exact hv ((k : ℕ) + 1)
    | inr u => exact hv (T / 2)

/-- Positive semidefiniteness of `ZMod.hermitianSpectralCovMatrix T v` when `0 ≤ v n` for all
`n`. -/
theorem posSemidef_hermitianSpectralCovMatrix (T : ℕ) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) :
    (hermitianSpectralCovMatrix T v).PosSemidef := by
  rw [← hermitianSynthMatrix_mul_diagonal_mul_transpose]
  have hdiag : (Matrix.diagonal (packHermitianVar T v)).PosSemidef :=
    Matrix.PosSemidef.diagonal (packHermitianVar_nonneg T hv)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (hermitianSynthMatrix T)

/-- Pushforward of a diagonal frequency-domain `multivariateGaussian` along the linear synthesis
map `(ZMod.hermitianSynthMatrix T).toEuclideanLin` yields the multivariate Gaussian with circulant
spectral covariance `ZMod.hermitianSpectralCovMatrix T v`. -/
theorem map_hermitianSynth_multivariateGaussian (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (HermitianFreqCoord T)) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) :
    (multivariateGaussian μ_freq (Matrix.diagonal (packHermitianVar T v))).map
        (hermitianSynthMatrix T).toEuclideanLin =
      multivariateGaussian ((hermitianSynthMatrix T).toEuclideanLin μ_freq)
        (hermitianSpectralCovMatrix T v) := by
  have hdiag : (Matrix.diagonal (packHermitianVar T v)).PosSemidef :=
    Matrix.PosSemidef.diagonal (packHermitianVar_nonneg T hv)
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    μ_freq hdiag (hermitianSynthMatrix T) 0
  simp only [add_zero, hermitianSynthMatrix_mul_diagonal_mul_transpose] at haff
  exact haff

/-- The pushforward of a diagonal frequency-domain `multivariateGaussian` under
`(ZMod.hermitianSynthMatrix T).toEuclideanLin` is a Gaussian measure. -/
theorem isGaussian_hermitianSynth (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (HermitianFreqCoord T)) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) :
    IsGaussian
      ((multivariateGaussian μ_freq (Matrix.diagonal (packHermitianVar T v))).map
        (hermitianSynthMatrix T).toEuclideanLin) := by
  rw [map_hermitianSynth_multivariateGaussian T μ_freq hv]
  infer_instance

/-- Variance of the time-`t` coordinate under the Gaussian spectral synthesis law equals
`ZMod.hermitianSpectralCov T v t t`. -/
theorem variance_eval_hermitianSynth (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (HermitianFreqCoord T)) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (t : Fin T) :
    Var[fun x : EuclideanSpace ℝ (Fin T) ↦ x t;
        (multivariateGaussian μ_freq (Matrix.diagonal (packHermitianVar T v))).map
          (hermitianSynthMatrix T).toEuclideanLin] =
      hermitianSpectralCov T v t t := by
  rw [map_hermitianSynth_multivariateGaussian T μ_freq hv,
    variance_eval_multivariateGaussian (posSemidef_hermitianSpectralCovMatrix T hv) t,
    hermitianSpectralCovMatrix_apply]

/-- Covariance of time-`s` and time-`t` coordinates under the Gaussian spectral synthesis law
equals `ZMod.hermitianSpectralCov T v s t`. -/
theorem covariance_eval_hermitianSynth (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (HermitianFreqCoord T)) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (s t : Fin T) :
    cov[fun x : EuclideanSpace ℝ (Fin T) ↦ x s, fun x : EuclideanSpace ℝ (Fin T) ↦ x t;
        (multivariateGaussian μ_freq (Matrix.diagonal (packHermitianVar T v))).map
          (hermitianSynthMatrix T).toEuclideanLin] =
      hermitianSpectralCov T v s t := by
  rw [map_hermitianSynth_multivariateGaussian T μ_freq hv,
    covariance_eval_multivariateGaussian (posSemidef_hermitianSpectralCovMatrix T hv) s t,
    hermitianSpectralCovMatrix_apply]

/-- Time-`t` marginal of the Gaussian spectral synthesis law is a real Gaussian with mean
`((ZMod.hermitianSynthMatrix T).toEuclideanLin μ_freq) t` and variance
`ZMod.hermitianSpectralCov T v t t`. -/
theorem measurePreserving_eval_hermitianSynth (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (HermitianFreqCoord T)) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (t : Fin T) :
    MeasureTheory.MeasurePreserving (fun x : EuclideanSpace ℝ (Fin T) ↦ x t)
      ((multivariateGaussian μ_freq (Matrix.diagonal (packHermitianVar T v))).map
        (hermitianSynthMatrix T).toEuclideanLin)
      (gaussianReal (((hermitianSynthMatrix T).toEuclideanLin μ_freq) t)
        (hermitianSpectralCov T v t t).toNNReal) := by
  rw [map_hermitianSynth_multivariateGaussian T μ_freq hv]
  simpa only [hermitianSpectralCovMatrix_apply] using
    measurePreserving_eval_multivariateGaussian (posSemidef_hermitianSpectralCovMatrix T hv)
      (μ := (hermitianSynthMatrix T).toEuclideanLin μ_freq) (i := t)

end GaussianSynthesis

end ProbabilityTheory

/-! ### Discrete Plancherel Identity and Concrete Witnesses -/

namespace ZMod

section Plancherel

private lemma hermitian_sum_stdAddChar_mul_conj {T : ℕ} [NeZero T] (m n : ZMod T) :
    ∑ t : ZMod T, stdAddChar (m * t) * star (stdAddChar (n * t)) =
      if m = n then (T : ℂ) else 0 := by
  have hterm (t : ZMod T) :
      stdAddChar (m * t) * star (stdAddChar (n * t)) = stdAddChar ((m - n) * t) := by
    rw [star_stdAddChar_aux, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hmn
  · subst hmn
    simp [ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar T (sub_ne_zero.mpr hmn))

private lemma hermitian_sum_norm_invDFT_sq {T : ℕ} [NeZero T] (F : ZMod T → ℂ) :
    ∑ t : ZMod T, ‖𝓕⁻ F t‖ ^ 2 = (T : ℝ)⁻¹ * ∑ n : ZMod T, ‖F n‖ ^ 2 := by
  have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hC :
      ((∑ t : ZMod T, ‖𝓕⁻ F t‖ ^ 2 : ℝ) : ℂ) =
        (((T : ℝ)⁻¹ * ∑ n : ZMod T, ‖F n‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hstarT : star (T : ℂ) = (T : ℂ) := by
      rw [Complex.star_def, Complex.conj_natCast]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
      hnorm]
    simp only [invDFT_apply, smul_eq_mul, star_mul', star_inv₀, star_sum, hstarT]
    calc
      ∑ t : ZMod T,
          ((T : ℂ)⁻¹ * ∑ n : ZMod T, stdAddChar (n * t) * F n) *
            ((T : ℂ)⁻¹ * ∑ m : ZMod T, star (stdAddChar (m * t)) * star (F m))
        = (T : ℂ)⁻¹ * (T : ℂ)⁻¹ * ∑ t : ZMod T,
            ∑ n : ZMod T, ∑ m : ZMod T,
              (F n * star (F m)) * (stdAddChar (n * t) * star (stdAddChar (m * t))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [show ((T : ℂ)⁻¹ * ∑ n : ZMod T, stdAddChar (n * t) * F n) *
              ((T : ℂ)⁻¹ * ∑ m : ZMod T, star (stdAddChar (m * t)) * star (F m)) =
              (T : ℂ)⁻¹ * (T : ℂ)⁻¹ *
                ((∑ n : ZMod T, stdAddChar (n * t) * F n) *
                  (∑ m : ZMod T, star (stdAddChar (m * t)) * star (F m))) by ring]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ = (T : ℂ)⁻¹ * (T : ℂ)⁻¹ * ∑ n : ZMod T, ∑ m : ZMod T,
            (F n * star (F m)) * ∑ t : ZMod T, stdAddChar (n * t) * star (stdAddChar (m * t)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
      _ = (T : ℂ)⁻¹ * (T : ℂ)⁻¹ * ∑ n : ZMod T, (F n * star (F n)) * (T : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp_rw [hermitian_sum_stdAddChar_mul_conj, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq Finset.univ n (fun m ↦ F n * star (F m) * (T : ℂ))]
          simp only [Finset.mem_univ, ite_true]
      _ = (T : ℂ)⁻¹ * ∑ n : ZMod T, F n * star (F n) := by
          rw [← Finset.sum_mul]
          field_simp
  exact Complex.ofReal_injective hC

/-- Discrete Plancherel identity for real-valued trigonometric synthesis: under DC and Nyquist
reality, the squared $\ell^2$ norm of `ZMod.hermitianInvDFTReal T Z` equals $T^{-1}$ times the
squared $\ell^2$ norm of `ZMod.hermitianExtend T Z`. -/
theorem sum_sq_hermitianInvDFTReal_eq {T : ℕ} [NeZero T]
    (Z : Fin (T / 2 + 1) → ℂ) (h0 : (Z 0).im = 0)
    (hHalf : Even T → (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).im = 0) :
    ∑ t : Fin T, (hermitianInvDFTReal T Z t) ^ 2 =
      (T : ℝ)⁻¹ * ∑ n : ZMod T, ‖hermitianExtend T Z n‖ ^ 2 := by
  have hsq (t : Fin T) :
      (hermitianInvDFTReal T Z t) ^ 2 = ‖𝓕⁻ (hermitianExtend T Z) (t.val : ZMod T)‖ ^ 2 := by
    rw [invDFT_hermitianExtend_eq_ofReal Z h0 hHalf t, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  simp_rw [hsq]
  have hsum :
      ∑ t : Fin T, ‖𝓕⁻ (hermitianExtend T Z) (t.val : ZMod T)‖ ^ 2 =
        ∑ t : ZMod T, ‖𝓕⁻ (hermitianExtend T Z) t‖ ^ 2 := by
    refine Finset.sum_bij (fun (t : Fin T) _ ↦ (t.val : ZMod T)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have hval := congrArg ZMod.val hab
      rw [val_natCast_of_lt a.isLt, val_natCast_of_lt b.isLt] at hval
      exact Fin.ext hval
    · intro z _
      exact ⟨⟨z.val, val_lt z⟩, Finset.mem_univ _, natCast_zmod_val z⟩
    · intro _ _; rfl
  rw [hsum, hermitian_sum_norm_invDFT_sq]

end Plancherel

section Witnesses

/-- Concrete `T = 2` (even, Nyquist mode active) diagonal covariance formula:
`hermitianSpectralCov 2 v 0 0 = (1 / 4) * (v 0 + v 1)`. -/
theorem hermitianSpectralCov_two_zero_zero (v : ℕ → ℝ) :
    hermitianSpectralCov 2 v 0 0 = (1 / 4 : ℝ) * (v 0 + v 1) := by
  rw [hermitianSpectralCov_apply]
  have hEven : Even 2 := ⟨1, rfl⟩
  simp [hEven]
  norm_num

/-- Concrete `T = 2` (even, Nyquist mode active) off-diagonal covariance formula showing sign
alternation at the Nyquist mode: `hermitianSpectralCov 2 v 0 1 = (1 / 4) * (v 0 - v 1)`. -/
theorem hermitianSpectralCov_two_zero_one (v : ℕ → ℝ) :
    hermitianSpectralCov 2 v 0 1 = (1 / 4 : ℝ) * (v 0 - v 1) := by
  rw [hermitianSpectralCov_apply]
  have hEven : Even 2 := ⟨1, rfl⟩
  simp [hEven]
  norm_num
  ring

/-- Concrete `T = 2` real synthesis values at `t = 0` and `t = 1`. -/
theorem hermitianInvDFTReal_two (Z : Fin (2 / 2 + 1) → ℂ) :
    hermitianInvDFTReal 2 Z 0 = (1 / 2 : ℝ) * (Z 0).re + (1 / 2 : ℝ) * (Z 1).re ∧
      hermitianInvDFTReal 2 Z 1 = (1 / 2 : ℝ) * (Z 0).re - (1 / 2 : ℝ) * (Z 1).re := by
  have hIco : Finset.Ico 1 ((2 + 1) / 2) = ∅ := by decide
  have hEven : Even 2 := ⟨1, rfl⟩
  constructor
  · simp only [hermitianInvDFTReal_apply, hIco, Finset.sum_empty, hEven, ite_true]
    norm_num
  · simp only [hermitianInvDFTReal_apply, hIco, Finset.sum_empty, hEven, ite_true]
    norm_num
    ring

/-- Concrete `T = 3` (odd, no Nyquist mode) diagonal covariance formula:
`hermitianSpectralCov 3 v 0 0 = (1 / 9) * (v 0 + 4 * v 1)`. -/
theorem hermitianSpectralCov_three_zero_zero (v : ℕ → ℝ) :
    hermitianSpectralCov 3 v 0 0 = (1 / 9 : ℝ) * (v 0 + 4 * v 1) := by
  rw [hermitianSpectralCov_apply]
  have hIco : Finset.Ico 1 ((3 + 1) / 2) = {1} := by decide
  have hOdd : ¬ Even 3 := by decide
  simp [hIco, hOdd]
  norm_num

/-- Concrete `T = 3` (odd, no Nyquist mode) off-diagonal covariance formula:
`hermitianSpectralCov 3 v 0 1 = (1 / 9) * (v 0 - 2 * v 1)`. -/
theorem hermitianSpectralCov_three_zero_one (v : ℕ → ℝ) :
    hermitianSpectralCov 3 v 0 1 = (1 / 9 : ℝ) * (v 0 - 2 * v 1) := by
  rw [hermitianSpectralCov_apply]
  have hIco : Finset.Ico 1 ((3 + 1) / 2) = {1} := by decide
  have hOdd : ¬ Even 3 := by decide
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hval1 : (1 : Fin 3).val = 1 := rfl
  have hval0 : (0 : Fin 3).val = 0 := rfl
  simp only [hIco, Finset.sum_singleton, hOdd, ite_false]
  rw [hval1, hval0]
  push_cast
  rw [show 2 * Real.pi * 1 * (1 - 0) / 3 = 2 * Real.pi / 3 by ring, hcos]
  norm_num
  ring

/-- Circulant shift-invariance witness for `T = 3`:
`hermitianSpectralCov 3 v 1 2 = hermitianSpectralCov 3 v 0 1`. -/
theorem hermitianSpectralCov_three_one_two (v : ℕ → ℝ) :
    hermitianSpectralCov 3 v 1 2 = hermitianSpectralCov 3 v 0 1 := by
  simp only [hermitianSpectralCov_apply]
  norm_num

end Witnesses

end ZMod
