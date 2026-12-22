module

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Circulant Symbol Matrices, Discrete Fourier Diagonalization, and Interlacing Bounds

Symmetric-fold circulant symbol matrices (`Matrix.hermitianCirculantSymbol`,
`Matrix.realCirculantSymbol`), trigonometric polynomials (`Matrix.fourierTrigPoly`,
`Matrix.realTrigPoly`), normalized discrete Fourier unitary matrices (`Matrix.fourierUnitary`),
Fourier unitary diagonalization and determinant formulas, Toeplitz spectral enclosures, middle
submatrix agreement (`Matrix.toeplitzMidEmbed`), Cauchy interlacing log-determinant bounds, and
Riemann-sum convergence for trigonometric-polynomial Toeplitz symbols.

## Main declarations

- **Circulant symbols and Fourier diagonalization**: `Matrix.hermitianCirculantSymbol`,
  `Matrix.realCirculantSymbol`, `Matrix.fourierTrigPoly`, `Matrix.realTrigPoly`,
  `Matrix.fourierUnitary`, `Matrix.conjTranspose_fourierUnitary_mul_self`,
  `Matrix.fourierUnitary_mul_conjTranspose_self`,
  `Matrix.fourierUnitary_mul_hermitianCirculantSymbol_mul_conjTranspose`,
  `Matrix.det_hermitianCirculantSymbol_eq_prod`, `Matrix.det_realCirculantSymbol_eq_prod`,
  `Matrix.eigenvalues_hermitianCirculantSymbol_bounds`.
- **Spectral enclosures and Cauchy interlacing comparison**:
  `Matrix.eigenvalues_toeplitzSymbol_ofReal_bounds`,
  `Matrix.nonneg_star_dotProduct_mulVec_toeplitzSymbol_ofReal`,
  `Matrix.pos_star_dotProduct_mulVec_toeplitzSymbol_ofReal`,
  `Matrix.toeplitzSymbol_fourierTrigPoly_apply`, `Matrix.toeplitzMidEmbed`,
  `Matrix.toeplitzSymbol_submatrix_eq_hermitianCirculantSymbol_submatrix`,
  `Matrix.abs_log_re_det_sub_le_of_submatrix_eq`,
  `Matrix.abs_log_re_det_toeplitzSymbol_sub_circulant_le`,
  `Matrix.abs_log_det_realToeplitzSymbol_sub_circulant_le`.
- **Riemann sums and trigonometric-polynomial Szegő limits**:
  `Matrix.tendsto_inv_mul_sum_comp_two_pi_div_of_continuousOn`,
  `Matrix.tendsto_inv_mul_log_re_det_toeplitzSymbol_fourierTrigPoly`,
  `Matrix.tendsto_inv_mul_log_det_realToeplitzSymbol_realTrigPoly`.

## References

* Ferenc Cole Thierrin, Fady Alajaji, Tamás Linder, *On the R\'{e}nyi Cross-Entropy*,
  arXiv:2206.14329 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex ComplexConjugate Filter MeasureTheory Set Topology
open scoped BigOperators Matrix Real

namespace Matrix

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos.ne'

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Complex.exp ((k : ℂ) * Complex.I * θ) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [two_mul]
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    simp_rw [mul_assoc] at h ⊢; rw [h]
    have hpos : Complex.exp ((k : ℂ) * (Complex.I * Real.pi)) = (-1 : ℂ) ^ k := by
      rw [show (k : ℂ) * (Complex.I * Real.pi) = (k : ℂ) * (Real.pi * Complex.I) by ring,
        exp_intCast_mul, Complex.exp_pi_mul_I]
    have hneg : Complex.exp ((k : ℂ) * (Complex.I * (-Real.pi : ℝ))) =
        (Complex.exp ((k : ℂ) * (Complex.I * Real.pi)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_zpow]; norm_num
    rw [hneg, hpos, ← eq_inv_of_mul_eq_one_left hsq, sub_self, zero_div]

private lemma intervalIntegral_neg_pi_pi_eq_zero_two_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in -Real.pi..Real.pi, g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
    hg.intervalIntegral_add_eq (-Real.pi) 0

/-! ### Circulant Symbols, Trigonometric Polynomials, and Fourier Unitary Diagonalization -/

section CirculantFourier

/-- The `N × N` complex circulant matrix associated to `c : ℤ → ℂ`, folding residues `r : Fin N`
symmetrically onto `(-N / 2, N / 2]`. -/
def hermitianCirculantSymbol (N : ℕ) (c : ℤ → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant fun r : Fin N ↦ if 2 * (r : ℕ) ≤ N then c (r : ℤ) else c ((r : ℤ) - N)

/-- Definitional expansion of `Matrix.hermitianCirculantSymbol`. -/
theorem hermitianCirculantSymbol_def (N : ℕ) (c : ℤ → ℂ) :
    hermitianCirculantSymbol N c =
      Matrix.circulant fun r : Fin N ↦ if 2 * (r : ℕ) ≤ N then c (r : ℤ) else c ((r : ℤ) - N) := rfl

/-- Entry formula for `Matrix.hermitianCirculantSymbol`. -/
@[simp, grind =]
theorem hermitianCirculantSymbol_apply (N : ℕ) (c : ℤ → ℂ) (i j : Fin N) :
    hermitianCirculantSymbol N c i j =
      if 2 * ((i - j : Fin N) : ℕ) ≤ N then c ((i - j : Fin N) : ℤ)
      else c (((i - j : Fin N) : ℤ) - N) := rfl

/-- The `N × N` real circulant matrix associated to `c : ℤ → ℝ`, folding residues `r : Fin N`
symmetrically onto `(-N / 2, N / 2]`. -/
def realCirculantSymbol (N : ℕ) (c : ℤ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.circulant fun r : Fin N ↦ if 2 * (r : ℕ) ≤ N then c (r : ℤ) else c ((r : ℤ) - N)

/-- Definitional expansion of `Matrix.realCirculantSymbol`. -/
theorem realCirculantSymbol_def (N : ℕ) (c : ℤ → ℝ) :
    realCirculantSymbol N c =
      Matrix.circulant fun r : Fin N ↦ if 2 * (r : ℕ) ≤ N then c (r : ℤ) else c ((r : ℤ) - N) := rfl

/-- Entry formula for `Matrix.realCirculantSymbol`. -/
@[simp, grind =]
theorem realCirculantSymbol_apply (N : ℕ) (c : ℤ → ℝ) (i j : Fin N) :
    realCirculantSymbol N c i j =
      if 2 * ((i - j : Fin N) : ℕ) ≤ N then c ((i - j : Fin N) : ℤ)
      else c (((i - j : Fin N) : ℤ) - N) := rfl

/-- Entrywise complexification identifies `realCirculantSymbol` with `hermitianCirculantSymbol`. -/
theorem realCirculantSymbol_map_ofReal (N : ℕ) (c : ℤ → ℝ) :
    (realCirculantSymbol N c).map Complex.ofReal =
      hermitianCirculantSymbol N (fun k ↦ (c k : ℂ)) := by
  ext i j; simp only [Matrix.map_apply, realCirculantSymbol_apply, hermitianCirculantSymbol_apply]
  split_ifs <;> rfl

private lemma circulant_neg_residue_eq {α : Type*} [Star α] {N : ℕ} [NeZero N] (c : ℤ → α)
    (hc : ∀ k : ℤ, c (-k) = star (c k)) (hmid : ∀ k : ℕ, 2 * k = N → c k = star (c k))
    (r : Fin N) :
    (if 2 * ((-r : Fin N) : ℕ) ≤ N then c ((-r : Fin N) : ℤ)
      else c (((-r : Fin N) : ℤ) - N)) =
      star (if 2 * (r : ℕ) ≤ N then c (r : ℤ) else c ((r : ℤ) - N)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hneg : (-(0 : Fin N)) = 0 := neg_zero
    rw [hneg, Fin.val_zero, mul_zero, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.zero_le N)).elim)]
    simpa using hc 0
  · have hr_lt : (r : ℕ) < N := r.isLt
    rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
    rcases lt_trichotomy (2 * (r : ℕ)) N with hlt | heq | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        show ((N - (r : ℕ) : ℕ) : ℤ) - N = -(r : ℤ) by omega, hc]
    · rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        show N - (r : ℕ) = (r : ℕ) by omega]; exact hmid (r : ℕ) heq
    · rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        show ((N - (r : ℕ) : ℕ) : ℤ) = -((r : ℤ) - N) by omega, hc]

/-- Conjugate symmetry `c (-k) = star (c k)` with real Nyquist entry (`2 * k = N → (c k).im = 0`)
makes `hermitianCirculantSymbol N c` Hermitian. -/
theorem isHermitian_hermitianCirculantSymbol {N : ℕ} {c : ℤ → ℂ}
    (hc : ∀ k : ℤ, c (-k) = star (c k)) (hmid : ∀ k : ℕ, 2 * k = N → (c k).im = 0) :
    (hermitianCirculantSymbol N c).IsHermitian := by
  cases N with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    rw [Matrix.IsHermitian, hermitianCirculantSymbol_def, Matrix.conjTranspose_circulant]
    congr 1; ext r
    have h := circulant_neg_residue_eq c hc (fun k hk ↦
      (Complex.conj_eq_iff_im.mpr (hmid k hk)).symm) r
    simpa using (congrArg star h).trans (star_star _)

/-- Every even coefficient sequence `c (-k) = c k` gives a symmetric `realCirculantSymbol`. -/
theorem isSymm_realCirculantSymbol {N : ℕ} {c : ℤ → ℝ} (hc : ∀ k : ℤ, c (-k) = c k) :
    (realCirculantSymbol N c).IsSymm := by
  cases N with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    rw [realCirculantSymbol_def, Matrix.Fin.circulant_isSymm_iff]
    exact fun r ↦ circulant_neg_residue_eq c (fun k ↦ by simpa using hc k) (fun _ _ ↦ rfl) r

/-- Every even coefficient sequence `c (-k) = c k` gives a Hermitian `realCirculantSymbol`. -/
theorem isHermitian_realCirculantSymbol {N : ℕ} {c : ℤ → ℝ} (hc : ∀ k : ℤ, c (-k) = c k) :
    (realCirculantSymbol N c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_realCirculantSymbol hc)

/-- Complex trigonometric polynomial `∑ k ∈ [-K, K], c k * exp (I * k * θ)`. -/
noncomputable def fourierTrigPoly (K : ℕ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-K : ℤ) K, c k * Complex.exp ((k : ℂ) * Complex.I * θ)

/-- Definitional expansion of `Matrix.fourierTrigPoly`. -/
theorem fourierTrigPoly_def (K : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    fourierTrigPoly K c θ =
      ∑ k ∈ Finset.Icc (-K : ℤ) K, c k * Complex.exp ((k : ℂ) * Complex.I * θ) := rfl

/-- Evaluation formula for `Matrix.fourierTrigPoly`. -/
@[simp, grind =]
theorem fourierTrigPoly_apply (K : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    fourierTrigPoly K c θ =
      ∑ k ∈ Finset.Icc (-K : ℤ) K, c k * Complex.exp ((k : ℂ) * Complex.I * θ) := rfl

/-- Real cosine trigonometric polynomial `∑ k ∈ [-K, K], c k * Real.cos (k * θ)`. -/
noncomputable def realTrigPoly (K : ℕ) (c : ℤ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-K : ℤ) K, c k * Real.cos ((k : ℝ) * θ)

/-- Definitional expansion of `Matrix.realTrigPoly`. -/
theorem realTrigPoly_def (K : ℕ) (c : ℤ → ℝ) (θ : ℝ) :
    realTrigPoly K c θ = ∑ k ∈ Finset.Icc (-K : ℤ) K, c k * Real.cos ((k : ℝ) * θ) := rfl

/-- Evaluation formula for `Matrix.realTrigPoly`. -/
@[simp, grind =]
theorem realTrigPoly_apply (K : ℕ) (c : ℤ → ℝ) (θ : ℝ) :
    realTrigPoly K c θ = ∑ k ∈ Finset.Icc (-K : ℤ) K, c k * Real.cos ((k : ℝ) * θ) := rfl

@[fun_prop]
theorem continuous_fourierTrigPoly (K : ℕ) (c : ℤ → ℂ) : Continuous (fourierTrigPoly K c) := by
  rw [funext (fourierTrigPoly_def K c)]; fun_prop

theorem periodic_fourierTrigPoly (K : ℕ) (c : ℤ → ℂ) :
    Function.Periodic (fourierTrigPoly K c) (2 * Real.pi) := fun θ ↦ by
  simp only [fourierTrigPoly_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (k : ℂ) * Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * Complex.I * θ + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugate symmetry `c (-k) = star (c k)` makes `fourierTrigPoly K c` real-valued. -/
theorem im_fourierTrigPoly_eq_zero {K : ℕ} {c : ℤ → ℂ} (hc : ∀ k : ℤ, c (-k) = star (c k))
    (θ : ℝ) : (fourierTrigPoly K c θ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, fourierTrigPoly_apply, map_sum]
  refine Finset.sum_bij (fun k _ ↦ -k)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩) fun k _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, ← Complex.star_def, ← hc k]; congr 2; simp [mul_comm]

/-- For real even coefficients `c (-k) = c k`, `realTrigPoly` coerces to `fourierTrigPoly`. -/
theorem realTrigPoly_eq_fourierTrigPoly {K : ℕ} {c : ℤ → ℝ} (hc : ∀ k : ℤ, c (-k) = c k)
    (θ : ℝ) : (realTrigPoly K c θ : ℂ) = fourierTrigPoly K (fun k ↦ (c k : ℂ)) θ := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, realTrigPoly_apply, fourierTrigPoly_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (k : ℂ) * Complex.I * θ = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  · rw [Complex.ofReal_im, im_fourierTrigPoly_eq_zero (fun k ↦ by simp [hc k]) θ]

@[fun_prop]
theorem continuous_realTrigPoly (K : ℕ) (c : ℤ → ℝ) : Continuous (realTrigPoly K c) := by
  rw [funext (realTrigPoly_def K c)]; fun_prop

theorem periodic_realTrigPoly (K : ℕ) (c : ℤ → ℝ) :
    Function.Periodic (realTrigPoly K c) (2 * Real.pi) := fun θ ↦ by
  simp only [realTrigPoly_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, show (k : ℝ) * (2 * Real.pi) = k • (2 * Real.pi) by rw [zsmul_eq_mul],
    Real.cos_periodic.zsmul k]

theorem realTrigPoly_even (K : ℕ) (c : ℤ → ℝ) (θ : ℝ) :
    realTrigPoly K c (-θ) = realTrigPoly K c θ := by
  simp [realTrigPoly_apply, Real.cos_neg]

/-- The `N × N` normalized discrete Fourier unitary matrix
`U_{j,r} = N^{-1/2} exp (2π i j r / N)`. -/
noncomputable def fourierUnitary (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j r : Fin N ↦
    ((Real.sqrt N)⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (N : ℂ))

/-- Definitional expansion of `Matrix.fourierUnitary`. -/
theorem fourierUnitary_def (N : ℕ) :
    fourierUnitary N = Matrix.of fun j r : Fin N ↦
      ((Real.sqrt N)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (N : ℂ)) := rfl

/-- Entry formula for `Matrix.fourierUnitary`. -/
@[simp, grind =]
theorem fourierUnitary_apply (N : ℕ) (j r : Fin N) :
    fourierUnitary N j r =
      ((Real.sqrt N)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (N : ℂ)) := rfl

private lemma inv_sqrt_mul_inv_sqrt {N : ℕ} :
    ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma exp_two_pi_I_mul_div_fin {N : ℕ} (hN : 0 < N) (a b : Fin N) (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * m * (((a - b : Fin N) : ℕ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * m * (a : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * m * (b : ℂ) / (N : ℂ)) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← Complex.exp_add]
  let q : ℤ := if (b : ℕ) ≤ (a : ℕ) then 0 else 1
  have hq : (((a - b : Fin N) : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) + q * N := by
    have ha := a.isLt; have hb := b.isLt; rw [Fin.val_sub]; dsimp only [q]; split_ifs with hba
    · rw [show N - (b : ℕ) + (a : ℕ) = ((a : ℕ) - (b : ℕ)) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have harg : 2 * Real.pi * Complex.I * m * (((a - b : Fin N) : ℕ) : ℂ) / (N : ℂ) =
      (2 * Real.pi * Complex.I * m * (a : ℂ) / (N : ℂ) +
        -2 * Real.pi * Complex.I * m * (b : ℂ) / (N : ℂ)) +
        ((m * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hqC : (((a - b : Fin N) : ℕ) : ℂ) = (a : ℂ) - (b : ℂ) + (q : ℂ) * (N : ℂ) := by
      exact_mod_cast hq
    rw [hqC]; push_cast; field_simp [hN_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For `N ≥ 1`, `fourierUnitary N` has orthonormal columns:
`(fourierUnitary N)ᴴ * fourierUnitary N = 1`. -/
theorem conjTranspose_fourierUnitary_mul_self {N : ℕ} (hN : 0 < N) :
    (fourierUnitary N)ᴴ * fourierUnitary N = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ r : Fin N,
      (fourierUnitary N)ᴴ j r * fourierUnitary N r k =
        (N : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / (N : ℂ))) ^ (r : ℕ) :=
    fun r ↦ by
      rw [Matrix.conjTranspose_apply, fourierUnitary_apply, fourierUnitary_apply, star_mul]
      have hsqrt : starRingEnd ℂ ((Real.sqrt N)⁻¹ : ℂ) = ((Real.sqrt N)⁻¹ : ℂ) := by simp
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ)) =
          -(2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (N : ℂ)) := by
        simp [mul_comm, Complex.conj_ofNat, neg_div]
      simp only [Complex.star_def, ← Complex.exp_conj]
      rw [hsqrt, hconj, mul_assoc, ← mul_assoc ((Real.sqrt N)⁻¹ : ℂ), inv_sqrt_mul_inv_sqrt,
        ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, ← exp_natCast_mul]
      congr 3; ring
  simp_rw [hterm, ← Finset.mul_sum]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / (N : ℂ))
  by_cases hjk : j = k
  · subst hjk; simp [ζ, hN_ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)]
    have hζ_pow : ζ ^ N = 1 := by
      rw [← exp_natCast_mul,
        show (N : ℂ) * (2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / (N : ℂ)) =
          (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hN_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : ((k : ℂ) - (j : ℂ)) / (N : ℂ) = (m : ℂ) := mul_right_cancel₀ h2piI (by
        calc ((k : ℂ) - (j : ℂ)) / (N : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / (N : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm)
      have hint : (k : ℤ) - (j : ℤ) = m * (N : ℤ) := @Int.cast_injective ℂ _ _ _ _ (by
        push_cast; rw [← hdiv]; field_simp [hN_ne])
      have := j.isLt; have := k.isLt
      rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
      · have : m ≤ -1 := by omega
        nlinarith
      · exact hjk (Fin.ext (by omega))
      · have : 1 ≤ m := by omega
        nlinarith
    have hsum : ∑ r : Fin N, ζ ^ (r : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ζ ^ r)]
      have hmul := geom_sum_mul ζ N; rw [hζ_pow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hsum, mul_zero]

/-- For `N ≥ 1`, `fourierUnitary N` is unitary: `fourierUnitary N * (fourierUnitary N)ᴴ = 1`. -/
theorem fourierUnitary_mul_conjTranspose_self {N : ℕ} (hN : 0 < N) :
    fourierUnitary N * (fourierUnitary N)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_fourierUnitary_mul_self hN)

private lemma circulant_fourier_sum_eq_fourierTrigPoly {N K : ℕ} (hN : 2 * K < N)
    {c : ℤ → ℂ} (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0) (s : Fin N) :
    ∑ d : Fin N, (if 2 * (d : ℕ) ≤ N then c (d : ℤ) else c ((d : ℤ) - N)) *
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (d : ℂ) / (N : ℂ)) =
      fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let φ : Fin N → ℤ := fun d ↦ if 2 * (d : ℕ) ≤ N then (d : ℤ) else (d : ℤ) - N
  let g : ℤ → ℂ := fun k ↦
    c k * Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi * (s : ℝ) / (N : ℝ) : ℝ) : ℂ))
  have hterm : ∀ d : Fin N,
      (if 2 * (d : ℕ) ≤ N then c (d : ℤ) else c ((d : ℤ) - N)) *
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (d : ℂ) / (N : ℂ)) = g (φ d) := by
    intro d; dsimp only [φ, g]; split_ifs with hd
    · congr 2; push_cast; field_simp [hN_ne]
    · congr 1
      rw [show (((d : ℤ) - N : ℤ) : ℂ) * Complex.I * ((2 * Real.pi * (s : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (s : ℂ) * (d : ℂ) / (N : ℂ) +
            ((-((s : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hN_ne]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  have hφ_inj : Function.Injective φ := fun d₁ d₂ hd ↦ by
    dsimp only [φ] at hd; have := d₁.isLt; have := d₂.isLt
    split_ifs at hd with h₁ h₂ <;> exact Fin.ext (by omega)
  rw [← Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h]
  have hsub : Finset.Icc (-K : ℤ) K ⊆ Finset.univ.image φ := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [Finset.mem_image]
    by_cases hk0 : 0 ≤ k
    · exact ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, by simp only [φ]; omega⟩
    · exact ⟨⟨N - (-k).toNat, by omega⟩, Finset.mem_univ _, by simp only [φ]; omega⟩
  rw [fourierTrigPoly_apply]
  refine (Finset.sum_subset (f := g) hsub fun k _ hkn ↦ ?_).symm
  rw [Finset.mem_Icc] at hkn; rw [not_and_or, not_le, not_le] at hkn
  have hlt : (K : ℤ) < |k| := by
    rw [lt_abs]; cases hkn with | inl h => right; omega | inr h => left; omega
  simp [g, hc_supp k hlt]

/-- **Discrete Fourier unitary diagonalization** of `hermitianCirculantSymbol N c`: for `N > 2 * K`
and `c` supported in `[-K, K]`,
`(fourierUnitary N) * (hermitianCirculantSymbol N c) * (fourierUnitary N)ᴴ` is diagonal with
entries `fourierTrigPoly K c (2 * π * s / N)`. -/
theorem fourierUnitary_mul_hermitianCirculantSymbol_mul_conjTranspose {N K : ℕ} (hN : 2 * K < N)
    {c : ℤ → ℂ} (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0) :
    fourierUnitary N * hermitianCirculantSymbol N c * (fourierUnitary N)ᴴ =
      Matrix.diagonal fun s : Fin N ↦ fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := by omega
  have : NeZero N := ⟨hN_pos.ne'⟩
  let v : Fin N → ℂ := fun d ↦ if 2 * (d : ℕ) ≤ N then c (d : ℤ) else c ((d : ℤ) - N)
  have hCU : hermitianCirculantSymbol N c * (fourierUnitary N)ᴴ =
      (fourierUnitary N)ᴴ *
        Matrix.diagonal fun s : Fin N ↦ fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ)) := by
    ext j s
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    rw [← Fintype.sum_equiv (Equiv.subLeft j)
        (fun d : Fin N ↦ v d * (fourierUnitary N)ᴴ (j - d) s)
        (fun l : Fin N ↦ hermitianCirculantSymbol N c j l * (fourierUnitary N)ᴴ l s)
        (fun d ↦ by simp [Equiv.subLeft_apply, hermitianCirculantSymbol_apply, v])]
    have hterm : ∀ d : Fin N,
        v d * (fourierUnitary N)ᴴ (j - d) s =
          (fourierUnitary N)ᴴ j s * (v d *
            Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (d : ℂ) / (N : ℂ))) := fun d ↦ by
      simp only [Matrix.conjTranspose_apply, fourierUnitary_apply, star_mul, Complex.star_def,
        ← Complex.exp_conj]
      have hconj_arg : ∀ a : Fin N,
          starRingEnd ℂ (2 * Real.pi * Complex.I * (s : ℂ) * (a : ℂ) / (N : ℂ)) =
            2 * Real.pi * Complex.I * (((-((s : ℕ) : ℤ)) : ℤ) : ℂ) * (a : ℂ) / (N : ℂ) :=
        fun a ↦ by simp [mul_comm, Complex.conj_ofNat]
      rw [hconj_arg (j - d), hconj_arg j, exp_two_pi_I_mul_div_fin hN_pos j d (-((s : ℕ) : ℤ)),
        show -2 * Real.pi * Complex.I * (((-((s : ℕ) : ℤ)) : ℤ) : ℂ) * (d : ℂ) / (N : ℂ) =
          2 * Real.pi * Complex.I * (s : ℂ) * (d : ℂ) / (N : ℂ) by push_cast; ring]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [circulant_fourier_sum_eq_fourierTrigPoly hN hc_supp s]
  rw [Matrix.mul_assoc, hCU, ← Matrix.mul_assoc, fourierUnitary_mul_conjTranspose_self hN_pos,
    Matrix.one_mul]

/-- Determinant product formula for `hermitianCirculantSymbol` via discrete Fourier unitary
diagonalization. -/
theorem det_hermitianCirculantSymbol_eq_prod {N K : ℕ} (hN : 2 * K < N) {c : ℤ → ℂ}
    (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0) :
    (hermitianCirculantSymbol N c).det =
      ∏ r : Fin N, fourierTrigPoly K c (2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := by omega
  have hdiag := congrArg Matrix.det
    (fourierUnitary_mul_hermitianCirculantSymbol_mul_conjTranspose hN hc_supp)
  rw [Matrix.det_diagonal] at hdiag
  calc (hermitianCirculantSymbol N c).det
      = (fourierUnitary N * (fourierUnitary N)ᴴ).det * (hermitianCirculantSymbol N c).det := by
        rw [fourierUnitary_mul_conjTranspose_self hN_pos, Matrix.det_one, one_mul]
    _ = (fourierUnitary N * hermitianCirculantSymbol N c * (fourierUnitary N)ᴴ).det := by
        simp only [Matrix.det_mul]; ring
    _ = ∏ r : Fin N, fourierTrigPoly K c (2 * Real.pi * (r : ℝ) / (N : ℝ)) := hdiag

private lemma det_map_ofReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (M.map Complex.ofReal).det = (M.det : ℂ) := by
  rw [show M.map Complex.ofReal = (algebraMap ℝ ℂ).mapMatrix M from rfl]
  exact (RingHom.map_det (algebraMap ℝ ℂ) M).symm

/-- Determinant product formula for `realCirculantSymbol` via discrete Fourier unitary
diagonalization. -/
theorem det_realCirculantSymbol_eq_prod {N K : ℕ} (hN : 2 * K < N) {c : ℤ → ℝ}
    (hc_symm : ∀ k : ℤ, c (-k) = c k) (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0) :
    (realCirculantSymbol N c).det =
      ∏ r : Fin N, realTrigPoly K c (2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, ← det_map_ofReal, realCirculantSymbol_map_ofReal,
    det_hermitianCirculantSymbol_eq_prod hN (fun k hk ↦ by simp [hc_supp k hk])]
  exact Finset.prod_congr rfl fun r _ ↦ (realTrigPoly_eq_fourierTrigPoly hc_symm _).symm

private lemma eigenvectorBasis_sum_norm_sq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (k : Fin N) :
    ∑ j : Fin N, ‖(hH.eigenvectorBasis k : Fin N → ℂ) j‖ ^ 2 = 1 := by
  have horth : @inner ℂ _ _ (hH.eigenvectorBasis k) (hH.eigenvectorBasis k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 k]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
  have hre := congrArg Complex.re horth
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Spectral bounds `m ≤ λ_k(C_N) ≤ M` for `hermitianCirculantSymbol` when
`m ≤ (fourierTrigPoly K c θ).re ≤ M`. -/
theorem eigenvalues_hermitianCirculantSymbol_bounds {N K : ℕ} (hN : 2 * K < N) {c : ℤ → ℂ}
    (hc_symm : ∀ k : ℤ, c (-k) = star (c k)) (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0)
    {m M : ℝ} (hbd : ∀ θ : ℝ, m ≤ (fourierTrigPoly K c θ).re ∧ (fourierTrigPoly K c θ).re ≤ M)
    (hC : (hermitianCirculantSymbol N c).IsHermitian) (k : Fin N) :
    m ≤ hC.eigenvalues k ∧ hC.eigenvalues k ≤ M := by
  have hN_pos : 0 < N := by omega
  let U := fourierUnitary N
  let D : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal fun s : Fin N ↦ fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ))
  have hC_eq : hermitianCirculantSymbol N c = Uᴴ * D * U := by
    dsimp only [U, D]
    rw [← fourierUnitary_mul_hermitianCirculantSymbol_mul_conjTranspose hN hc_supp,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_fourierUnitary_mul_self hN_pos,
      Matrix.one_mul, Matrix.mul_assoc, conjTranspose_fourierUnitary_mul_self hN_pos,
      Matrix.mul_one]
  let w : Fin N → ℂ := ⇑(hC.eigenvectorBasis k)
  let y : Fin N → ℂ := U *ᵥ w
  have hy : (star y ⬝ᵥ y).re = (star w ⬝ᵥ w).re := congrArg Complex.re (by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_fourierUnitary_mul_self hN_pos, Matrix.one_mulVec])
  have hnorm : ∑ s : Fin N, ‖y s‖ ^ 2 = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re] at hy
    exact hy.trans (eigenvectorBasis_sum_norm_sq hC k)
  have hform : hC.eigenvalues k =
      ∑ s : Fin N, (fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ))).re * ‖y s‖ ^ 2 := by
    calc hC.eigenvalues k
        = (star w ⬝ᵥ (hermitianCirculantSymbol N c *ᵥ w)).re := hC.eigenvalues_eq k
      _ = (star w ⬝ᵥ ((Uᴴ * D * U) *ᵥ w)).re := by rw [hC_eq]
      _ = ∑ s : Fin N, (fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ))).re * ‖y s‖ ^ 2 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.star_mulVec]
        simp only [dotProduct, Pi.star_apply, D, Matrix.mulVec_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hre_s : fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ)) =
            ((fourierTrigPoly K c (2 * Real.pi * (s : ℝ) / (N : ℝ))).re : ℂ) :=
          Complex.ext rfl (im_fourierTrigPoly_eq_zero hc_symm _)
        rw [hre_s, mul_left_comm, Complex.star_def, Complex.conj_mul']
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow,
          zero_mul, sub_zero]
        rfl
  rw [hform]
  refine ⟨?_, ?_⟩
  · calc m = ∑ s : Fin N, m * ‖y s‖ ^ 2 := by rw [← Finset.mul_sum, hnorm, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hbd _).1 (sq_nonneg _)
  · calc _ ≤ ∑ s : Fin N, M * ‖y s‖ ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hbd _).2 (sq_nonneg _)
      _ = M := by rw [← Finset.mul_sum, hnorm, mul_one]

end CirculantFourier

/-! ### Toeplitz Spectral Enclosures and Cauchy Interlacing Comparison -/

section ToeplitzCirculantComparison

private lemma re_star_dotProduct_mulVec_toeplitzSymbol_ofReal (N : ℕ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) (w : Fin N → ℂ) :
    (star w ⬝ᵥ (toeplitzSymbol N (fun θ ↦ (f θ : ℂ)) *ᵥ w)).re =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, f θ * ‖trigPoly w θ‖ ^ 2 := by
  rw [star_dotProduct_mulVec_toeplitzSymbol (b := fun θ ↦ (f θ : ℂ)) ⟨hf.1.ofReal, hf.2.ofReal⟩ w]
  have hreal : (fun θ : ℝ ↦ (f θ : ℂ) * ((‖trigPoly w θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ : ℝ ↦ ((f θ * ‖trigPoly w θ‖ ^ 2 : ℝ) : ℂ) := by ext θ; push_cast; rfl
  rw [hreal, intervalIntegral.integral_ofReal, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Spectral enclosure for complex Hermitian Toeplitz matrices of real symbols: if `m ≤ f θ ≤ M`
on `[-π, π]`, then every eigenvalue of `toeplitzSymbol N (fun θ ↦ (f θ : ℂ))` lies in `[m, M]`. -/
theorem eigenvalues_toeplitzSymbol_ofReal_bounds (N : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) {m M : ℝ}
    (hbd : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, m ≤ f θ ∧ f θ ≤ M)
    (hA : (toeplitzSymbol N (fun θ ↦ (f θ : ℂ))).IsHermitian) (k : Fin N) :
    m ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ M := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let w : Fin N → ℂ := ⇑(hA.eigenvectorBasis k)
  have hpars : (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖trigPoly w θ‖ ^ 2 = 1 :=
    (parseval_trigPoly w).trans (eigenvectorBasis_sum_norm_sq hA k)
  have hP_cont : Continuous fun θ ↦ ‖trigPoly w θ‖ ^ 2 := by fun_prop
  have hP_int := hP_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  have hfP_int := hf.mul_continuousOn hP_cont.continuousOn
  have h2pi_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr two_pi_pos.le
  rw [hA.eigenvalues_eq k]
  simp only [RCLike.re_to_complex]
  rw [re_star_dotProduct_mulVec_toeplitzSymbol_ofReal N f hf]
  have hlo := intervalIntegral.integral_mono_on hpi_le (hP_int.const_mul m) hfP_int
    fun θ hθ ↦ mul_le_mul_of_nonneg_right (hbd θ hθ).1 (sq_nonneg _)
  have hhi := intervalIntegral.integral_mono_on hpi_le hfP_int (hP_int.const_mul M)
    fun θ hθ ↦ mul_le_mul_of_nonneg_right (hbd θ hθ).2 (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hlo hhi
  refine ⟨?_, ?_⟩
  · calc m = (2 * Real.pi)⁻¹ * (m * ∫ θ in -Real.pi..Real.pi, ‖trigPoly w θ‖ ^ 2) := by
          rw [mul_left_comm, hpars, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo h2pi_nn
  · calc _ ≤ (2 * Real.pi)⁻¹ * (M * ∫ θ in -Real.pi..Real.pi, ‖trigPoly w θ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hhi h2pi_nn
      _ = M := by rw [mul_left_comm, hpars, mul_one]

/-- Positive-semidefinite quadratic form bound for `toeplitzSymbol N (fun θ ↦ (f θ : ℂ))` when `f`
is nonnegative and interval-integrable on `[-π, π]`. -/
theorem nonneg_star_dotProduct_mulVec_toeplitzSymbol_ofReal (N : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hnonneg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f θ) (w : Fin N → ℂ) :
    0 ≤ (star w ⬝ᵥ (toeplitzSymbol N (fun θ ↦ (f θ : ℂ)) *ᵥ w)).re := by
  rw [re_star_dotProduct_mulVec_toeplitzSymbol_ofReal N f hf]
  exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ hθ ↦
      mul_nonneg (hnonneg θ hθ) (sq_nonneg _))

/-- Positive-definite quadratic form bound for `toeplitzSymbol N (fun θ ↦ (f θ : ℂ))` when `f` is
interval-integrable and bounded below by `0 < m` on `[-π, π]`. -/
theorem pos_star_dotProduct_mulVec_toeplitzSymbol_ofReal (N : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) {m : ℝ} (hm : 0 < m)
    (hge : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, m ≤ f θ) {w : Fin N → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ (toeplitzSymbol N (fun θ ↦ (f θ : ℂ)) *ᵥ w)).re := by
  rw [re_star_dotProduct_mulVec_toeplitzSymbol_ofReal N f hf]
  have hP_cont : Continuous fun θ ↦ ‖trigPoly w θ‖ ^ 2 := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hP_cont.intervalIntegrable (-Real.pi) Real.pi).const_mul m)
    (hf.mul_continuousOn hP_cont.continuousOn) fun θ hθ ↦
      mul_le_mul_of_nonneg_right (hge θ hθ) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hmono
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
  have hm_pos : 0 < m * ∑ j : Fin N, ‖w j‖ ^ 2 := mul_pos hm
    (Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩)
  rw [← parseval_trigPoly w] at hm_pos
  calc 0 < (2 * Real.pi)⁻¹ * (m * ∫ θ in -Real.pi..Real.pi, ‖trigPoly w θ‖ ^ 2) := by
        simpa [mul_left_comm] using hm_pos
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, f θ * ‖trigPoly w θ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr two_pi_pos.le)

/-- Entry formula for `toeplitzSymbol N (fourierTrigPoly K c)`. -/
theorem toeplitzSymbol_fourierTrigPoly_apply (N K : ℕ) (c : ℤ → ℂ) (i j : Fin N) :
    toeplitzSymbol N (fourierTrigPoly K c) i j =
      if |(i : ℤ) - (j : ℤ)| ≤ (K : ℤ) then c ((i : ℤ) - (j : ℤ)) else 0 := by
  rw [toeplitzSymbol_apply]
  have hcongr : (fun θ : ℝ ↦
      fourierTrigPoly K c θ * Complex.exp (-((i : ℂ) - (j : ℂ)) * Complex.I * θ)) =
      fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-K : ℤ) K,
        c k * Complex.exp (((k - ((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * Complex.I * θ) := by
    ext θ; rw [fourierTrigPoly_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hcongr, intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
  by_cases hm : |(i : ℤ) - (j : ℤ)| ≤ (K : ℤ)
  · obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp hm
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), Finset.sum_eq_single ((i : ℤ) - (j : ℤ))]
    · simp only [sub_self, ↓reduceIte]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr two_pi_ne_zero
      field_simp [h2pi]
    · intro k _ hne; rw [ite_eq_right_iff.mpr (fun h ↦ (hne (sub_eq_zero.mp h)).elim), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
    have hnot_abs : ¬ (-(K : ℤ) ≤ (i : ℤ) - (j : ℤ) ∧ (i : ℤ) - (j : ℤ) ≤ (K : ℤ)) :=
      fun h ↦ hm (abs_le.mpr h)
    rw [Finset.sum_eq_zero (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]), mul_zero]

/-- The middle `(N - 2 * K)` principal-submatrix index embedding `Fin (N - 2 * K) ↪ Fin N`
sending `i` to `i + K`. -/
def toeplitzMidEmbed (N K : ℕ) (hN : 2 * K < N) : Fin (N - 2 * K) ↪ Fin N where
  toFun i := ⟨i.val + K, by omega⟩
  inj' _ _ h := Fin.ext (by simp only [Fin.mk.injEq] at h; omega)

/-- Application formula for `Matrix.toeplitzMidEmbed`. -/
@[simp, grind =]
theorem toeplitzMidEmbed_apply (N K : ℕ) (hN : 2 * K < N) (i : Fin (N - 2 * K)) :
    toeplitzMidEmbed N K hN i = ⟨i.val + K, by omega⟩ := rfl

/-- Middle `(N - 2 * K) × (N - 2 * K)` principal submatrix agreement between the Toeplitz and
circulant matrices of `fourierTrigPoly K c` (`K ≤ i < N - K`) whenever `N > 2 * K` and
`c` is supported in `[-K, K]`. -/
theorem toeplitzSymbol_submatrix_eq_hermitianCirculantSymbol_submatrix {N K : ℕ} (hN : 2 * K < N)
    {c : ℤ → ℂ} (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0) :
    (toeplitzSymbol N (fourierTrigPoly K c)).submatrix
        (toeplitzMidEmbed N K hN) (toeplitzMidEmbed N K hN) =
      (hermitianCirculantSymbol N c).submatrix
        (toeplitzMidEmbed N K hN) (toeplitzMidEmbed N K hN) := by
  ext i j
  simp only [Matrix.submatrix_apply, toeplitzSymbol_fourierTrigPoly_apply,
    hermitianCirculantSymbol_apply, toeplitzMidEmbed_apply]
  have hi_lt : (i : ℕ) < N - 2 * K := i.isLt; have hj_lt : (j : ℕ) < N - 2 * K := j.isLt
  set a : ℕ := (i : ℕ) + K; set b : ℕ := (j : ℕ) + K
  by_cases hji : b ≤ a
  · rw [show ((⟨a, by omega⟩ - ⟨b, by omega⟩ : Fin N) : ℕ) = a - b by
      rw [Fin.val_sub, show N - b + a = (a - b) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    by_cases hle : a - b ≤ K
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (abs_le.mpr ⟨by omega, by omega⟩)).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]; congr 1; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ by have := abs_le.mp h; omega)]
      split_ifs with h2
      · exact (hc_supp _ (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)).symm
      · exact (hc_supp _ (by rw [abs_of_neg (by omega)]; omega)).symm
  · rw [show ((⟨a, by omega⟩ - ⟨b, by omega⟩ : Fin N) : ℕ) = N - (b - a) by
      rw [Fin.val_sub, show N - b + a = N - (b - a) by omega, Nat.mod_eq_of_lt (by omega)]]
    by_cases hle : b - a ≤ K
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (abs_le.mpr ⟨by omega, by omega⟩)).elim),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]; congr 1; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ by have := abs_le.mp h; omega)]
      split_ifs with h2
      · exact (hc_supp _ (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)).symm
      · exact (hc_supp _ (by
          rw [show ((N - (b - a) : ℕ) : ℤ) - N = -((b - a : ℕ) : ℤ) by omega,
            abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (by omega : K < b - a))).symm

private lemma log_re_det_eq_sum_log_eigenvalues₀ {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin N) (Fin N) 𝕜} (hH : H.IsHermitian)
    (hpos : ∀ k : Fin (Fintype.card (Fin N)), 0 < hH.eigenvalues₀ k) :
    Real.log (RCLike.re H.det) =
      ∑ k : Fin (Fintype.card (Fin N)), Real.log (hH.eigenvalues₀ k) := by
  have hdet : RCLike.re H.det = ∏ k : Fin (Fintype.card (Fin N)), hH.eigenvalues₀ k := by
    have hd := hH.det_eq_prod_eigenvalues; rw [← RCLike.ofReal_prod] at hd
    have hre := congrArg RCLike.re hd; rw [RCLike.ofReal_re] at hre; rw [hre]
    refine (Fintype.prod_equiv
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) _ _ fun k ↦ ?_).symm
    rw [hH.eigenvalues_apply_equivOfCardEq]
  rw [hdet, Real.log_prod fun k _ ↦ (hpos k).ne']

private lemma submatrix_log_re_det_bounds {N p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hp : p ≤ N)
    (f : Fin p ↪ Fin N) {H : Matrix (Fin N) (Fin N) 𝕜} (hH : H.IsHermitian) {m M : ℝ} (hm : 0 < m)
    (hmH : ∀ k : Fin (Fintype.card (Fin N)), m ≤ hH.eigenvalues₀ k ∧ hH.eigenvalues₀ k ≤ M) :
    ((N - p : ℕ) : ℝ) * Real.log m ≤
      Real.log (RCLike.re H.det) -
        ∑ i : Fin (Fintype.card (Fin p)), Real.log ((hH.submatrix f).eigenvalues₀ i) ∧
    Real.log (RCLike.re H.det) -
        ∑ i : Fin (Fintype.card (Fin p)), Real.log ((hH.submatrix f).eigenvalues₀ i) ≤
      ((N - p : ℕ) : ℝ) * Real.log M := by
  let cN : Fin N ≃ Fin (Fintype.card (Fin N)) := Fin.castOrderIso (Fintype.card_fin N).symm
  let cp : Fin p ≃ Fin (Fintype.card (Fin p)) := Fin.castOrderIso (Fintype.card_fin p).symm
  rw [log_re_det_eq_sum_log_eigenvalues₀ hH fun k ↦ hm.trans_le (hmH k).1]
  let α : ℕ → ℝ := fun k ↦ if hk : k < N then Real.log (hH.eigenvalues₀ (cN ⟨k, hk⟩)) else 0
  have hα_bd : ∀ k < N, Real.log m ≤ α k ∧ α k ≤ Real.log M := fun k hk ↦ by
    simp only [α, hk, ↓reduceDIte]
    exact ⟨Real.log_le_log hm (hmH (cN ⟨k, hk⟩)).1,
      Real.log_le_log (hm.trans_le (hmH (cN ⟨k, hk⟩)).1) (hmH (cN ⟨k, hk⟩)).2⟩
  have hsum_N :
      ∑ k : Fin (Fintype.card (Fin N)), Real.log (hH.eigenvalues₀ k) =
        ∑ k ∈ Finset.range N, α k := by
    calc ∑ k : Fin (Fintype.card (Fin N)), Real.log (hH.eigenvalues₀ k)
        = ∑ k : Fin N, Real.log (hH.eigenvalues₀ (cN k)) :=
            (Fintype.sum_equiv cN _ _ fun _ ↦ rfl).symm
      _ = ∑ k : Fin N, α (k : ℕ) :=
            Finset.sum_congr rfl fun k _ ↦ by simp only [α, k.isLt, ↓reduceDIte]
      _ = ∑ k ∈ Finset.range N, α k := Fin.sum_univ_eq_sum_range α N
  have hidx_eq : ∀ i : Fin p, cN ⟨(i : ℕ) + (N - p), by omega⟩ =
      Fin.cast (by simp; omega)
        ((cp i).addNat (Fintype.card (Fin N) - Fintype.card (Fin p))) :=
    fun _ ↦ Fin.ext (by simp [cN, cp])
  have hS_pos : ∀ i : Fin p, 0 < (hH.submatrix f).eigenvalues₀ (cp i) := fun i ↦
    lt_of_lt_of_le (hm.trans_le (hmH (cN ⟨(i : ℕ) + (N - p), by omega⟩)).1)
      ((le_of_eq (congrArg hH.eigenvalues₀ (hidx_eq i))).trans
        (hH.eigenvalues₀_le_eigenvalues₀_submatrix f (cp i)))
  have hsum_sub_le :
      ∑ i : Fin (Fintype.card (Fin p)), Real.log ((hH.submatrix f).eigenvalues₀ i) ≤
        ∑ k ∈ Finset.range p, α k := by
    rw [← Fintype.sum_equiv cp _ _ (fun _ ↦ rfl), ← Fin.sum_univ_eq_sum_range α]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [α, (by omega : (i : ℕ) < N), ↓reduceDIte]
    exact Real.log_le_log (hS_pos i) ((hH.eigenvalues₀_submatrix_le f (cp i)).trans
      (le_of_eq (congrArg hH.eigenvalues₀ (Fin.ext rfl))))
  have hle_sum_sub :
      ∑ k ∈ Finset.Ico (N - p) N, α k ≤
        ∑ i : Fin (Fintype.card (Fin p)), Real.log ((hH.submatrix f).eigenvalues₀ i) := by
    rw [← Fintype.sum_equiv cp _ _ (fun _ ↦ rfl), Finset.sum_Ico_eq_sum_range,
      Nat.sub_sub_self hp, ← Fin.sum_univ_eq_sum_range (fun k ↦ α (N - p + k))]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hidx : N - p + (i : ℕ) = (i : ℕ) + (N - p) := Nat.add_comm _ _
    simp only [α, hidx, (by omega : (i : ℕ) + (N - p) < N), ↓reduceDIte]
    exact Real.log_le_log (hm.trans_le (hmH (cN ⟨(i : ℕ) + (N - p), by omega⟩)).1)
      ((le_of_eq (congrArg hH.eigenvalues₀ (hidx_eq i))).trans
        (hH.eigenvalues₀_le_eigenvalues₀_submatrix f (cp i)))
  refine ⟨?_, ?_⟩
  · have hsplit := Finset.sum_range_add_sum_Ico α hp; rw [← hsum_N] at hsplit
    have hIco : ((N - p : ℕ) : ℝ) * Real.log m ≤ ∑ k ∈ Finset.Ico p N, α k := by
      rw [← nsmul_eq_mul, ← Nat.card_Ico p N, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦ (hα_bd k (Finset.mem_Ico.mp hk).2).1
    linarith
  · have hsplit := Finset.sum_range_add_sum_Ico α (Nat.sub_le N p); rw [← hsum_N] at hsplit
    have hconst : ∑ _ ∈ Finset.range (N - p), Real.log M = ((N - p : ℕ) : ℝ) * Real.log M := by
      simp
    have hrange : ∑ k ∈ Finset.range (N - p), α k ≤ ((N - p : ℕ) : ℝ) * Real.log M := by
      rw [← hconst]
      exact Finset.sum_le_sum fun k hk ↦
        (hα_bd k ((Finset.mem_range.mp hk).trans_le (Nat.sub_le N p))).2
    linarith

/-- **Cauchy interlacing log-determinant comparison**: if Hermitian matrices
`A, B : Matrix (Fin N) (Fin N) 𝕜` agree on a `p × p` principal submatrix (`p ≤ N`) and have
all eigenvalues in `[m, M]` (`0 < m`), then
`|log (re A.det) - log (re B.det)| ≤ (N - p) * log (M / m)`. -/
theorem abs_log_re_det_sub_le_of_submatrix_eq {𝕜 : Type*} [RCLike 𝕜] {N p : ℕ} (hp : p ≤ N)
    (f : Fin p ↪ Fin N) {A B : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsub : A.submatrix f f = B.submatrix f f) {m M : ℝ} (hm : 0 < m)
    (hmA : ∀ k : Fin (Fintype.card (Fin N)), m ≤ hA.eigenvalues₀ k ∧ hA.eigenvalues₀ k ≤ M)
    (hmB : ∀ k : Fin (Fintype.card (Fin N)), m ≤ hB.eigenvalues₀ k ∧ hB.eigenvalues₀ k ≤ M) :
    |Real.log (RCLike.re A.det) - Real.log (RCLike.re B.det)| ≤
      ((N - p : ℕ) : ℝ) * Real.log (M / m) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.det_isEmpty]
  have hmM : m ≤ M := (hmA ⟨0, by simpa using hN⟩).1.trans (hmA ⟨0, by simpa using hN⟩).2
  have hS_eq :
      ∑ i : Fin (Fintype.card (Fin p)), Real.log ((hA.submatrix f).eigenvalues₀ i) =
        ∑ i : Fin (Fintype.card (Fin p)), Real.log ((hB.submatrix f).eigenvalues₀ i) := by
    have hcongr : ∀ {S₁ S₂ : Matrix (Fin p) (Fin p) 𝕜} (he : S₁ = S₂)
        (h₁ : S₁.IsHermitian) (h₂ : S₂.IsHermitian) (i : Fin (Fintype.card (Fin p))),
        h₁.eigenvalues₀ i = h₂.eigenvalues₀ i := by rintro S₁ _ rfl h₁ h₂ _; rfl
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.log (hcongr hsub _ _ i)
  obtain ⟨hA_lo, hA_hi⟩ := submatrix_log_re_det_bounds hp f hA hm hmA
  obtain ⟨hB_lo, hB_hi⟩ := submatrix_log_re_det_bounds hp f hB hm hmB
  rw [← hS_eq] at hB_lo hB_hi
  rw [Real.log_div (hm.trans_le hmM).ne' hm.ne', abs_le]
  constructor <;> nlinarith

/-- **Toeplitz-vs-circulant log-determinant bound (complex Hermitian)**: for `N > 2 * K`,
conjugate-symmetric `c` supported in `[-K, K]`, and `0 < m ≤ P_c(θ) ≤ M`,
`|log re det T_N(P_c) - log re det C_N| ≤ (2 * K) * log (M / m)`. -/
theorem abs_log_re_det_toeplitzSymbol_sub_circulant_le {N K : ℕ} (hN : 2 * K < N)
    {c : ℤ → ℂ} (hc_symm : ∀ k : ℤ, c (-k) = star (c k))
    (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0) {m M : ℝ} (hm : 0 < m)
    (hbd : ∀ θ : ℝ, m ≤ (fourierTrigPoly K c θ).re ∧ (fourierTrigPoly K c θ).re ≤ M) :
    |Real.log (toeplitzSymbol N (fourierTrigPoly K c)).det.re -
        Real.log (hermitianCirculantSymbol N c).det.re| ≤
      (2 * K : ℝ) * Real.log (M / m) := by
  have hT_herm : (toeplitzSymbol N (fourierTrigPoly K c)).IsHermitian :=
    isHermitian_toeplitzSymbol_of_real fun θ _ ↦ im_fourierTrigPoly_eq_zero hc_symm θ
  have hC_herm : (hermitianCirculantSymbol N c).IsHermitian :=
    isHermitian_hermitianCirculantSymbol hc_symm fun k hk ↦ by
      have hgt : (K : ℤ) < |(k : ℤ)| := by
        rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact_mod_cast (by omega : K < k)
      simp [hc_supp k hgt]
  have hT_eq : toeplitzSymbol N (fourierTrigPoly K c) =
      toeplitzSymbol N (fun θ ↦ ((fourierTrigPoly K c θ).re : ℂ)) := by
    congr 1; ext θ; exact Complex.ext rfl (im_fourierTrigPoly_eq_zero hc_symm θ)
  have hT_bd : ∀ k : Fin (Fintype.card (Fin N)),
      m ≤ hT_herm.eigenvalues₀ k ∧ hT_herm.eigenvalues₀ k ≤ M := fun k ↦ by
    rw [← hT_herm.eigenvalues_apply_equivOfCardEq]
    have h1 := eigenvalues_toeplitzSymbol_ofReal_bounds N
      ((by fun_prop : Continuous fun θ ↦ (fourierTrigPoly K c θ).re).intervalIntegrable _ _)
      (fun θ _ ↦ hbd θ) (isHermitian_toeplitzSymbol_ofReal N _)
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) k)
    have hcongr : ∀ {A B : Matrix (Fin N) (Fin N) ℂ} (h : A = B)
        (h₁ : A.IsHermitian) (h₂ : B.IsHermitian) (j : Fin N),
        h₁.eigenvalues j = h₂.eigenvalues j := by rintro A _ rfl _ _ _; rfl
    rwa [hcongr hT_eq hT_herm (isHermitian_toeplitzSymbol_ofReal N _)]
  have hsub := abs_log_re_det_sub_le_of_submatrix_eq (Nat.sub_le N (2 * K))
    (toeplitzMidEmbed N K hN) hT_herm hC_herm
    (toeplitzSymbol_submatrix_eq_hermitianCirculantSymbol_submatrix hN hc_supp) hm hT_bd
    fun k ↦ by
      rw [← hC_herm.eigenvalues_apply_equivOfCardEq]
      exact eigenvalues_hermitianCirculantSymbol_bounds hN hc_symm hc_supp hbd hC_herm _
  simpa [show N - (N - 2 * K) = 2 * K by omega, Nat.cast_mul, Nat.cast_ofNat] using hsub

private lemma det_toeplitzSymbol_realTrigPoly_re (N K : ℕ) (c : ℤ → ℝ) :
    (toeplitzSymbol N (fun θ ↦ (realTrigPoly K c θ : ℂ))).det.re =
      (realToeplitzSymbol N (realTrigPoly K c)).det := by
  rw [toeplitzSymbol_ofReal_eq_map_realToeplitzSymbol (realTrigPoly_even K c)
    ((continuous_realTrigPoly K c).intervalIntegrable (-Real.pi) Real.pi), det_map_ofReal]
  rfl

/-- **Toeplitz-vs-circulant log-determinant bound (real symmetric)**: for `N > 2 * K`, even `c`
supported in `[-K, K]`, and `0 < m ≤ P_c(θ) ≤ M`,
`|log det realToeplitzSymbol N P_c - log det realCirculantSymbol N c| ≤ (2 * K) * log (M / m)`. -/
theorem abs_log_det_realToeplitzSymbol_sub_circulant_le {N K : ℕ} (hN : 2 * K < N)
    {c : ℤ → ℝ} (hc_symm : ∀ k : ℤ, c (-k) = c k)
    (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0) {m M : ℝ} (hm : 0 < m)
    (hbd : ∀ θ : ℝ, m ≤ realTrigPoly K c θ ∧ realTrigPoly K c θ ≤ M) :
    |Real.log (realToeplitzSymbol N (realTrigPoly K c)).det -
        Real.log (realCirculantSymbol N c).det| ≤
      (2 * K : ℝ) * Real.log (M / m) := by
  have hP_eq : fourierTrigPoly K (fun k ↦ (c k : ℂ)) = fun θ ↦ (realTrigPoly K c θ : ℂ) :=
    funext fun θ ↦ (realTrigPoly_eq_fourierTrigPoly hc_symm θ).symm
  have hC_map : (hermitianCirculantSymbol N (fun k ↦ (c k : ℂ))).det.re =
      (realCirculantSymbol N c).det := by
    rw [← realCirculantSymbol_map_ofReal, det_map_ofReal]; rfl
  simpa only [hP_eq, det_toeplitzSymbol_realTrigPoly_re, hC_map] using
    abs_log_re_det_toeplitzSymbol_sub_circulant_le hN (c := fun k ↦ (c k : ℂ))
      (fun k ↦ by simp [hc_symm k]) (fun k hk ↦ by simp [hc_supp k hk]) hm
      (fun θ ↦ by rw [hP_eq, Complex.ofReal_re]; exact hbd θ)

end ToeplitzCirculantComparison

/-! ### Riemann Sum Convergence and Trigonometric-Polynomial Szegő Limit -/

section RiemannSumTrigPoly

/-- Riemann-sum convergence for any continuous function `g` on `[0, 2π]`:
`N⁻¹ * ∑ r : Fin N, g (2 * π * r / N) → (2 * π)⁻¹ * ∫ θ in 0..2π, g θ`. -/
theorem tendsto_inv_mul_sum_comp_two_pi_div_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (2 * Real.pi))) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)))
      Filter.atTop (nhds ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN_gt : (2 * Real.pi : ℝ) / N < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    ((div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hN₀
      (by exact_mod_cast le_trans (le_max_left _ _) hN)) |>.trans_eq (mul_comm _ _))
  let pts : ℕ → ℝ := fun r ↦ 2 * Real.pi * (r : ℝ) / (N : ℝ)
  have hstep : ∀ r : ℕ, pts (r + 1) - pts r = 2 * Real.pi / N := fun r ↦ by
    simp only [pts, Nat.cast_add, Nat.cast_one]; ring
  have hpts_mem : ∀ r ≤ N, pts r ∈ Set.Icc 0 (2 * Real.pi) := fun r hr ↦
    ⟨div_nonneg (mul_nonneg two_pi_pos.le (Nat.cast_nonneg r)) (Nat.cast_nonneg N),
      (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) two_pi_pos.le)⟩
  have hpts_int : ∀ r < N, IntervalIntegrable g volume (pts r) (pts (r + 1)) := fun r hr ↦
    (hg.mono (Set.uIcc_subset_Icc (hpts_mem r hr.le) (hpts_mem (r + 1) hr))).intervalIntegrable
  have hint_split : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∑ r : Fin N, ∫ θ in pts r.val..pts (r.val + 1), g θ := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := pts) (μ := volume) (n := N) (f := g) hpts_int
    rw [show pts 0 = 0 by simp [pts], show pts N = 2 * Real.pi by simp [pts, hN_ne]] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ θ in pts k..pts (k + 1), g θ)]
  have hsum_const : (N : ℝ)⁻¹ * ∑ r : Fin N, g (pts r.val) =
      (2 * Real.pi)⁻¹ * ∑ r : Fin N, ∫ _ in pts r.val..pts (r.val + 1), g (pts r.val) := by
    simp_rw [intervalIntegral.integral_const, smul_eq_mul, hstep, ← Finset.mul_sum]
    field_simp [two_pi_ne_zero, hN_ne]
  have hterm_diff : ∀ r : Fin N,
      |(∫ _ in pts r.val..pts (r.val + 1), g (pts r.val)) -
          (∫ θ in pts r.val..pts (r.val + 1), g θ)| ≤ (2 * Real.pi / N) * (ε / 2) := fun r ↦ by
    have hle : pts r.val ≤ pts (r.val + 1) := sub_nonneg.mp (by rw [hstep]; positivity)
    rw [abs_sub_comm,
      ← intervalIntegral.integral_sub (hpts_int r.val r.isLt) intervalIntegrable_const]
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := pts r.val) (b := pts (r.val + 1)) (C := ε / 2) (f := fun θ ↦ g θ - g (pts r.val))
      fun θ hθ ↦ by
        rw [Set.uIoc_of_le hle] at hθ; have hθ' := Set.Ioc_subset_Icc_self hθ
        have hdist : dist θ (pts r.val) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ'.1)]; linarith [hθ'.2, hstep r.val]
        exact (hδ θ ⟨(hpts_mem r.val r.isLt.le).1.trans hθ'.1,
          hθ'.2.trans (hpts_mem (r.val +
              1) r.isLt).2⟩ (pts r.val) (hpts_mem r.val r.isLt.le) hdist).le
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hstep, mul_comm] at hint_bd
  have hsum_le : |∑ r : Fin N,
      ((∫ _ in pts r.val..pts (r.val + 1), g (pts r.val)) -
        (∫ θ in pts r.val..pts (r.val + 1), g θ))| ≤ 2 * Real.pi * (ε / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ hterm_diff r).trans ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hN_ne]
  rw [Real.dist_eq, hsum_const, hint_split, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr two_pi_pos.le), ← Finset.sum_sub_distrib]
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr two_pi_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ two_pi_ne_zero, one_mul] at hmul_le
  linarith [half_lt_self hε]

/-- **Szegő's First Limit Theorem for positive Hermitian trigonometric polynomials**. -/
theorem tendsto_inv_mul_log_re_det_toeplitzSymbol_fourierTrigPoly (K : ℕ) {c : ℤ → ℂ}
    (hc_symm : ∀ k : ℤ, c (-k) = star (c k)) (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0)
    {m M : ℝ} (hm : 0 < m)
    (hbd : ∀ θ : ℝ, m ≤ (fourierTrigPoly K c θ).re ∧ (fourierTrigPoly K c θ).re ≤ M) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (toeplitzSymbol N (fourierTrigPoly K c)).det.re)
      Filter.atTop
      (nhds ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, Real.log (fourierTrigPoly K c θ).re)) := by
  let g : ℝ → ℝ := fun θ ↦ Real.log (fourierTrigPoly K c θ).re
  have hg_cont : Continuous g :=
    (Complex.continuous_re.comp (continuous_fourierTrigPoly K c)).log
      fun θ ↦ (hm.trans_le (hbd θ).1).ne'
  have hriem := tendsto_inv_mul_sum_comp_two_pi_div_of_continuousOn hg_cont.continuousOn
  rw [← intervalIntegral_neg_pi_pi_eq_zero_two_pi
    (fun θ ↦ by dsimp only [g]; rw [periodic_fourierTrigPoly K c θ])] at hriem
  have hdiff_zero : Filter.Tendsto
      (fun N : ℕ ↦
        (N : ℝ)⁻¹ * Real.log (toeplitzSymbol N (fourierTrigPoly K c)).det.re -
          (N : ℝ)⁻¹ * ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)))
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun N : ℕ ↦ ((2 * K : ℝ) * Real.log (M / m)) / (N : ℝ)) Filter.atTop
          (nhds 0)))
    rw [Filter.eventually_atTop]; refine ⟨2 * K + 1, fun N hN ↦ ?_⟩
    have hdetC : (hermitianCirculantSymbol N c).det.re =
        ∏ r : Fin N, (fourierTrigPoly K c (2 * Real.pi * (r : ℝ) / (N : ℝ))).re := by
      rw [det_hermitianCirculantSymbol_eq_prod hN hc_supp,
        show (∏ r : Fin N, fourierTrigPoly K c (2 * Real.pi * (r : ℝ) / (N : ℝ))) =
          ((∏ r : Fin N, (fourierTrigPoly K c (2 * Real.pi * (r : ℝ) / (N : ℝ))).re : ℝ) : ℂ) by
          rw [Complex.ofReal_prod]
          exact Finset.prod_congr rfl fun r _ ↦
            Complex.ext rfl (im_fourierTrigPoly_eq_zero hc_symm _),
        Complex.ofReal_re]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
      ← show Real.log (hermitianCirculantSymbol N c).det.re =
        ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)) by
          rw [hdetC, Real.log_prod fun r _ ↦ (hm.trans_le (hbd _).1).ne'],
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_log_re_det_toeplitzSymbol_sub_circulant_le hN hc_symm hc_supp hm hbd)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa only [g, sub_add_cancel, zero_add] using hdiff_zero.add hriem

/-- **Szegő's First Limit Theorem for positive real trigonometric polynomials**. -/
theorem tendsto_inv_mul_log_det_realToeplitzSymbol_realTrigPoly (K : ℕ) {c : ℤ → ℝ}
    (hc_symm : ∀ k : ℤ, c (-k) = c k) (hc_supp : ∀ k : ℤ, (K : ℤ) < |k| → c k = 0)
    {m M : ℝ} (hm : 0 < m) (hbd : ∀ θ : ℝ, m ≤ realTrigPoly K c θ ∧ realTrigPoly K c θ ≤ M) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (realToeplitzSymbol N (realTrigPoly K c)).det)
      Filter.atTop
      (nhds ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, Real.log (realTrigPoly K c θ))) := by
  have hP_eq : fourierTrigPoly K (fun k ↦ (c k : ℂ)) = fun θ ↦ (realTrigPoly K c θ : ℂ) :=
    funext fun θ ↦ (realTrigPoly_eq_fourierTrigPoly hc_symm θ).symm
  simpa only [hP_eq, Complex.ofReal_re, det_toeplitzSymbol_realTrigPoly_re] using
    tendsto_inv_mul_log_re_det_toeplitzSymbol_fourierTrigPoly K (c := fun k ↦ (c k : ℂ))
      (fun k ↦ by simp [hc_symm k]) (fun k hk ↦ by simp [hc_supp k hk]) hm
      (fun θ ↦ by rw [hP_eq, Complex.ofReal_re]; exact hbd θ)

end RiemannSumTrigPoly

end Matrix
