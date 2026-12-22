module

public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
import PaperLib.Probability.RandomMatrixUniversality.GueTridiagonalLaw
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Hermitian Weyl Integration Formula on Frobenius Matrix Coordinates

This module establishes the coordinate isomorphism between `ℝ^{N × N}` and the real vector space
of `N × N` complex Hermitian matrices equipped with the Frobenius inner product, derives the
spectral diagonalization and permutation-invariance reduction for unitary-invariant matrix
observables, and proves the full Hermitian Weyl integration formula on `Fin N × Fin N → ℝ` in
both `ℝ≥0∞`-valued Lebesgue (`∫⁻`) and `ℝ`-valued Bochner (`∫`) forms, together with exact
low-dimensional witnesses at `N = 1` and `N = 2`.

## Main declarations

* `ProbabilityTheory.hermitianMatrixLinearEquiv`,
  `ProbabilityTheory.hermitianMatrixLinearEquiv_apply`,
  `ProbabilityTheory.coe_hermitianMatrixLinearEquiv_apply`,
  `ProbabilityTheory.hermitianMatrixLinearEquiv_symm_apply`,
  `ProbabilityTheory.frobenius_inner_gueMat`,
  `ProbabilityTheory.hermitianMatrixLinearEquiv_inner`: the `ℝ`-linear equivalence
  `(Fin N × Fin N → ℝ) ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)` mapping
  `g ↦ gueMat g` and preserving the real Frobenius inner product.
* `ProbabilityTheory.permMatrix_mul_diagonal_mul_conjTranspose`,
  `ProbabilityTheory.unitaryInvariant_eq_of_diagonal`,
  `ProbabilityTheory.perm_invariant_diagonal_of_unitaryInvariant`: reduction of unitary-invariant
  Hermitian matrix observables to permutation-invariant functions on diagonal spectra.
* `ProbabilityTheory.hermitianWeylConst`, `ProbabilityTheory.hermitianWeylConst_def`,
  `ProbabilityTheory.hermitianWeylConst_pos`,
  `ProbabilityTheory.lintegral_gueMat_eigenvalues₀_eq_vandermonde`,
  `ProbabilityTheory.integrable_gueMat_eigenvalues₀_iff`,
  `ProbabilityTheory.integral_gueMat_eigenvalues₀_eq_vandermonde`,
  `ProbabilityTheory.lintegral_gueMat_unitaryInvariant_eq_vandermonde`,
  `ProbabilityTheory.integrable_gueMat_unitaryInvariant_iff`,
  `ProbabilityTheory.integral_gueMat_unitaryInvariant_eq_vandermonde`: the exact Hermitian Weyl
  integration formulas on `Fin N × Fin N → ℝ` with Vandermonde weight `∏_{i < j} (λ_i - λ_j)^2`.
* `ProbabilityTheory.hermitianWeylConst_one`, `ProbabilityTheory.hermitianWeylConst_two`,
  `ProbabilityTheory.lintegral_gueMat_eigenvalues₀_fin_one`,
  `ProbabilityTheory.integral_gueMat_eigenvalues₀_fin_one`,
  `ProbabilityTheory.integral_gueMat_gaussian_fin_two`,
  `ProbabilityTheory.integral_vandermonde_gaussian_fin_two`: exact `N = 1` reduction and `N = 2`
  Gaussian trace verification.

## References

* Masoud Khalkhali, Nathan Pagliaroli, Luuk S. Verhoeven, *Large N limit of fuzzy geometries
  coupled to fermions*, arXiv:2405.05056 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Hermitian Frobenius-coordinate equivalence -/

section FrobeniusEquivalence

private lemma gueMat_add {N : ℕ} (g₁ g₂ : Fin N × Fin N → ℝ) :
    gueMat (g₁ + g₂) = gueMat g₁ + gueMat g₂ := by
  ext i j
  simp only [gueMat_apply, Matrix.add_apply, Pi.add_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte]
    push_cast
    ring
  · simp
  · simp only [hji.ne', hji.not_gt, ↓reduceIte]
    push_cast
    ring

private lemma gueMat_smul {N : ℕ} (c : ℝ) (g : Fin N × Fin N → ℝ) :
    gueMat (c • g) = c • gueMat g := by
  ext i j
  simp only [gueMat_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte]
    push_cast
    ring
  · simp
  · simp only [hji.ne', hji.not_gt, ↓reduceIte]
    push_cast
    ring

private lemma isHermitian_mem_selfAdjoint {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) : A ∈ selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  selfAdjoint.mem_iff.mpr ((Matrix.star_eq_conjTranspose A).trans hA.eq)

private lemma mem_selfAdjoint_isHermitian {N : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    (A : Matrix (Fin N) (Fin N) ℂ).IsHermitian := by
  have h : star (A : Matrix (Fin N) (Fin N) ℂ) = (A : Matrix (Fin N) (Fin N) ℂ) :=
    selfAdjoint.mem_iff.mp A.property
  rw [Matrix.star_eq_conjTranspose] at h
  exact h

/-- Real-linear equivalence identifying `Fin N × Fin N → ℝ` with the real subspace of
`N × N` complex Hermitian matrices via `g ↦ gueMat g` and `A ↦ gueCoords A`. -/
def hermitianMatrixLinearEquiv (N : ℕ) :
    (Fin N × Fin N → ℝ) ≃ₗ[ℝ] ↥(selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) where
  toFun g := ⟨gueMat g, isHermitian_mem_selfAdjoint (isHermitian_gueMat g)⟩
  map_add' g₁ g₂ := Subtype.ext (gueMat_add g₁ g₂)
  map_smul' c g := Subtype.ext (gueMat_smul c g)
  invFun A := gueCoords (A : Matrix (Fin N) (Fin N) ℂ)
  left_inv g := gueCoords_gueMat g
  right_inv A := Subtype.ext (gueMat_gueCoords (mem_selfAdjoint_isHermitian A))

/-- Forward evaluation of `hermitianMatrixLinearEquiv`. -/
@[simp]
theorem hermitianMatrixLinearEquiv_apply (N : ℕ) (g : Fin N × Fin N → ℝ) :
    hermitianMatrixLinearEquiv N g =
      ⟨gueMat g, selfAdjoint.mem_iff.mpr
        ((Matrix.star_eq_conjTranspose (gueMat g)).trans (isHermitian_gueMat g).eq)⟩ := by
  rfl

/-- Underlying matrix evaluation of `hermitianMatrixLinearEquiv`. -/
theorem coe_hermitianMatrixLinearEquiv_apply (N : ℕ) (g : Fin N × Fin N → ℝ) :
    ((hermitianMatrixLinearEquiv N g :
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) =
      gueMat g := by
  rfl

/-- Inverse evaluation of `hermitianMatrixLinearEquiv`. -/
@[simp]
theorem hermitianMatrixLinearEquiv_symm_apply (N : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    (hermitianMatrixLinearEquiv N).symm A = gueCoords (A : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

open scoped Matrix.Norms.Frobenius in
private lemma conj_gueMat_mul_gueMat_entry {N : ℕ} (g h : Fin N × Fin N → ℝ) (i j : Fin N) :
    conj (gueMat g i j) * gueMat h i j =
      (((g (i, j) * h (i, j) + g (j, i) * h (j, i)) / 2 : ℝ) : ℂ) +
        Complex.I * (((g (i, j) * h (j, i) - g (j, i) * h (i, j)) / 2 : ℝ) : ℂ) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv2 (a b : ℝ) : (a / Real.sqrt 2) * (b / Real.sqrt 2) = a * b / 2 := by
    rw [div_mul_div_comm, ← sq, hsq2]
  simp only [gueMat_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hdiv2] <;> ring
  · simp only [↓reduceIte, Complex.conj_ofReal]
    apply Complex.ext <;> simp
  · simp only [hji.ne', hji.not_gt, ↓reduceIte, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I, neg_mul, sub_neg_eq_add]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hdiv2] <;> ring

open scoped Matrix.Norms.Frobenius in
/-- `gueMat` maps the Euclidean inner product on `Fin N × Fin N → ℝ` isometrically onto the
complex Frobenius inner product on `Matrix (Fin N) (Fin N) ℂ`. -/
theorem frobenius_inner_gueMat (N : ℕ) (g h : Fin N × Fin N → ℝ) :
    ⟪gueMat g, gueMat h⟫_ℂ = ∑ p : Fin N × Fin N, (g p : ℂ) * (h p : ℂ) := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul]
  simp_rw [conj_gueMat_mul_gueMat_entry, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hre_swap :
      ∑ i : Fin N, ∑ j : Fin N, (((g (j, i) * h (j, i)) / 2 : ℝ) : ℂ) =
        ∑ i : Fin N, ∑ j : Fin N, (((g (i, j) * h (i, j)) / 2 : ℝ) : ℂ) :=
    Finset.sum_comm
  have him_swap :
      ∑ i : Fin N, ∑ j : Fin N, (((g (j, i) * h (i, j)) / 2 : ℝ) : ℂ) =
        ∑ i : Fin N, ∑ j : Fin N, (((g (i, j) * h (j, i)) / 2 : ℝ) : ℂ) :=
    Finset.sum_comm
  have hre :
      ∑ i : Fin N, ∑ j : Fin N, (((g (i, j) * h (i, j) + g (j, i) * h (j, i)) / 2 : ℝ) : ℂ) =
        ∑ p : Fin N × Fin N, (g p : ℂ) * (h p : ℂ) := by
    simp_rw [add_div, Complex.ofReal_add, Finset.sum_add_distrib]
    rw [hre_swap, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have him :
      ∑ i : Fin N, ∑ j : Fin N, (((g (i, j) * h (j, i) - g (j, i) * h (i, j)) / 2 : ℝ) : ℂ) =
        0 := by
    simp_rw [sub_div, Complex.ofReal_sub, Finset.sum_sub_distrib]
    rw [him_swap, sub_self]
  rw [hre, him, mul_zero, add_zero]

open scoped Matrix.Norms.Frobenius in
/-- `hermitianMatrixLinearEquiv N` is an inner-product isometry with respect to the complex
Frobenius inner product on the underlying matrices. -/
theorem hermitianMatrixLinearEquiv_inner (N : ℕ) (g h : Fin N × Fin N → ℝ) :
    ⟪((hermitianMatrixLinearEquiv N g :
        selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ),
      ((hermitianMatrixLinearEquiv N h :
        selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ)⟫_ℂ =
      ∑ p : Fin N × Fin N, (g p : ℂ) * (h p : ℂ) := by
  rw [coe_hermitianMatrixLinearEquiv_apply, coe_hermitianMatrixLinearEquiv_apply]
  exact frobenius_inner_gueMat N g h

end FrobeniusEquivalence

/-! ### Section 2: Unitary-invariant matrix observables -/

section UnitaryInvariance

/-- Conjugating a real diagonal matrix by a permutation matrix permutes the diagonal entries by
`σ`. -/
theorem permMatrix_mul_diagonal_mul_conjTranspose {N : ℕ} (σ : Equiv.Perm (Fin N))
    (lam : Fin N → ℝ) :
    Equiv.Perm.permMatrix ℂ σ * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
        (Equiv.Perm.permMatrix ℂ σ)ᴴ =
      Matrix.diagonal (fun i ↦ ((lam ∘ σ) i : ℂ)) := by
  rw [Matrix.conjTranspose_permMatrix, Matrix.mul_assoc,
    Matrix.diagonal_mul_permMatrix (R := ℂ) σ⁻¹ (fun i ↦ (lam i : ℂ)),
    ← Matrix.mul_assoc, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one,
    Matrix.one_mul]
  rfl

/-- Any unitary-invariant observable on `N × N` Hermitian matrices depends only on the diagonal
matrix of eigenvalues in descending order `hH.eigenvalues₀`. -/
theorem unitaryInvariant_eq_of_diagonal {N : ℕ} {α : Type*}
    (Φ : Matrix (Fin N) (Fin N) ℂ → α)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Matrix (Fin N) (Fin N) ℂ),
      H.IsHermitian →
      Φ ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Φ H)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    Φ H =
      Φ (Matrix.diagonal
        (fun i ↦ (hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) : ℂ))) := by
  obtain ⟨U, hUmem, hU⟩ := hH.exists_unitary_conj_diagonal_eigenvalues₀
  let U' : Matrix.unitaryGroup (Fin N) ℂ := ⟨U, hUmem⟩
  conv_lhs => rw [hU]
  exact hinv U'
    (Matrix.diagonal (fun i ↦ (hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) : ℂ)))
    (Matrix.isHermitian_diagonal_ofReal _)

/-- Any unitary-invariant observable on Hermitian matrices restricts via `Matrix.diagonal` to a
permutation-invariant function on `Fin N → ℝ`. -/
theorem perm_invariant_diagonal_of_unitaryInvariant {N : ℕ} {α : Type*}
    (Φ : Matrix (Fin N) (Fin N) ℂ → α)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Matrix (Fin N) (Fin N) ℂ),
      H.IsHermitian →
      Φ ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Φ H)
    (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ) :
    Φ (Matrix.diagonal (fun i ↦ ((lam ∘ σ) i : ℂ))) =
      Φ (Matrix.diagonal (fun i ↦ (lam i : ℂ))) := by
  let P : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨Equiv.Perm.permMatrix ℂ σ, Matrix.permMatrix_mem_unitary (R := ℂ) σ⟩
  rw [← permMatrix_mul_diagonal_mul_conjTranspose σ lam]
  exact hinv P (Matrix.diagonal (fun i ↦ (lam i : ℂ))) (Matrix.isHermitian_diagonal_ofReal lam)

end UnitaryInvariance

/-! ### Section 3: Hermitian Weyl integration formula on `Fin N × Fin N → ℝ` -/

section WeylIntegration

/-- Exact normalization constant
`(N! · ∏_{j < N} j!)⁻¹ · (2π)^{N(N - 1)/2}` appearing in the Hermitian Weyl integration formula
on `Fin N × Fin N → ℝ`. -/
def hermitianWeylConst (N : ℕ) : ℝ :=
  ((N.factorial : ℝ) * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ * (2 * Real.pi) ^ (N * (N - 1) / 2)

/-- Definitional expansion of `hermitianWeylConst`. -/
theorem hermitianWeylConst_def (N : ℕ) :
    hermitianWeylConst N =
      ((N.factorial : ℝ) * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
        (2 * Real.pi) ^ (N * (N - 1) / 2) := by
  rfl

/-- `hermitianWeylConst N` is strictly positive for all `N`. -/
theorem hermitianWeylConst_pos (N : ℕ) : 0 < hermitianWeylConst N := by
  rw [hermitianWeylConst_def]
  have hfac : 0 < (N.factorial : ℝ) * ∏ j : Fin N, (j.val.factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
      (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j.val))
  exact mul_pos (inv_pos.mpr hfac) (pow_pos (by positivity) _)

private lemma continuous_gueMat (N : ℕ) : Continuous (gueMat (N := N)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [gueMat_apply]
  split_ifs <;> fun_prop

private lemma continuous_diagonal_ofReal (N : ℕ) :
    Continuous (fun lam : Fin N → ℝ ↦ Matrix.diagonal (fun i ↦ (lam i : ℂ))) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [Matrix.diagonal_apply]
  split_ifs <;> fun_prop

private lemma measurable_gueMat_eigenvalues₀ (N : ℕ) :
    Measurable (fun (g : Fin N × Fin N → ℝ) (i : Fin N) ↦
      (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (Continuous.subtype_mk (f := gueMat (N := N)) (continuous_gueMat N)
      isHermitian_gueMat))).measurable

private lemma measurable_vandermonde_sq (N : ℕ) :
    Measurable (fun lam : Fin N → ℝ ↦
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (lam p.1 - lam p.2) ^ 2) := by
  refine Finset.measurable_prod _ fun p _ ↦ ?_
  exact ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)).pow_const 2

private lemma vandermonde_sq_nonneg {N : ℕ} (lam : Fin N → ℝ) :
    0 ≤ ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      (lam p.1 - lam p.2) ^ 2 :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

private lemma two_mul_nat_div_two_mul_pred (N : ℕ) : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  · rw [Nat.add_sub_cancel]
    have h : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]

private lemma pow_two_add_mul_pred (N : ℕ) (hN : 1 ≤ N) :
    N + 2 * (N * (N - 1) / 2) = N ^ 2 := by
  rw [two_mul_nat_div_two_mul_pred N]
  cases N with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one]
    ring

open scoped Matrix.Norms.Frobenius in
private lemma prod_gaussianPDF_gueMat {N : ℕ} (g : Fin N × Fin N → ℝ) :
    (∏ p : Fin N × Fin N, gaussianPDF 0 1 (g p)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (N ^ 2) *
        Real.exp (-(∑ i : Fin N,
          ((isHermitian_gueMat g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) ^ 2) / 2)) := by
  simp_rw [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ ↦ by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod]
  conv_lhs => rw [Fintype.card_fin, ← sq]
  rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← frobenius_norm_sq_gueMat, ← Matrix.re_trace_conjTranspose_mul_self,
    (isHermitian_gueMat g).eq, ← sq,
    ← (isHermitian_gueMat g).sum_eigenvalues₀_pow_eq_re_trace_pow 2]
  congr 4
  symm
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin N).symm) _
    (fun j ↦ (isHermitian_gueMat g).eigenvalues₀ j ^ 2) (fun _ ↦ rfl)

private lemma eigenvalues₀_gaussianEnsemble_two_eq_mul_gueMat {N : ℕ} (hN : 1 ≤ N)
    (g : Fin N × Fin N → ℝ) (i : Fin N) :
    Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) =
      (Real.sqrt 2)⁻¹ *
        (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) := by
  have hpos : (0 : ℝ) < (Real.sqrt N)⁻¹ := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  have hsmul : gaussianEnsemble 2 N g = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • gueMat g :=
    gaussianEnsemble_two_eq_smul_gueMat g
  have hcongr : (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ =
      ((isHermitian_gueMat g).smul (Complex.conj_ofReal (Real.sqrt N)⁻¹)).eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hsmul)
  have hev :
      (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) =
        (Real.sqrt N)⁻¹ *
          (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) := by
    rw [hcongr]
    exact Matrix.IsHermitian.eigenvalues₀_smul_of_pos (isHermitian_gueMat g) hpos _
  rw [hev, ← mul_assoc, Real.sqrt_div (Nat.cast_nonneg N) 2]
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp

/-- **Hermitian Weyl integration formula** (`ℝ≥0∞`-valued): for `1 ≤ N` and any measurable,
permutation-invariant function `F : (Fin N → ℝ) → ℝ≥0∞`, integrating `F` on the eigenvalues of
`gueMat g` with respect to Lebesgue measure on `Fin N × Fin N → ℝ` equals
`ENNReal.ofReal (hermitianWeylConst N)` times the Lebesgue integral of
`∏_{i < j} (λ_i - λ_j)^2 * F λ` over `Fin N → ℝ`. -/
theorem lintegral_gueMat_eigenvalues₀_eq_vandermonde (N : ℕ) (hN : 1 ≤ N)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ), F (lam ∘ σ) = F lam) :
    ∫⁻ g : Fin N × Fin N → ℝ,
        F (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
        ∂volume =
      ENNReal.ofReal (hermitianWeylConst N) *
        ∫⁻ lam : Fin N → ℝ,
          ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (lam p.1 - lam p.2) ^ 2) * F lam ∂volume := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := h2pi_pos.ne'
  let G : (Fin N → ℝ) → ℝ≥0∞ := fun x ↦
    F (fun i ↦ Real.sqrt 2 * x i) *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) *
        Real.exp ((∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2))
  have hG_meas : Measurable G := by
    refine (hF_meas.comp (measurable_pi_iff.mpr fun i ↦
      measurable_const.mul (measurable_pi_apply i))).mul ?_
    refine ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.mul (measurable_pi_apply i)).pow_const 2).div_const 2)))
  have hG_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), G (x ∘ σ) = G x := by
    intro σ x
    dsimp only [G]
    have hF_comp : F (fun i ↦ Real.sqrt 2 * (x ∘ σ) i) = F (fun i ↦ Real.sqrt 2 * x i) := by
      simpa [Function.comp_def] using hF_symm σ (fun i ↦ Real.sqrt 2 * x i)
    have hsum : ∑ i : Fin N, (Real.sqrt 2 * (x ∘ σ) i) ^ 2 =
        ∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ (Real.sqrt 2 * x i) ^ 2)
    rw [hF_comp, hsum]
  have hmain := lintegral_gue_rescaled_eigenvalues_eq_detDensity N hN hG_meas hG_symm
  let lamGue : (Fin N × Fin N → ℝ) → (Fin N → ℝ) := fun g i ↦
    (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)
  have hlamGue_meas : Measurable lamGue := measurable_gueMat_eigenvalues₀ N
  have hlhs_main :
      ∫⁻ g : Fin N × Fin N → ℝ,
          G (fun i ↦ Real.sqrt ((N : ℝ) / 2) *
            (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
              (finCongr (Fintype.card_fin N).symm i)) ∂(gaussianMatrixMeasure N) =
        ∫⁻ g : Fin N × Fin N → ℝ, F (lamGue g) ∂volume := by
    have hG_res :
        (fun g : Fin N × Fin N → ℝ ↦
          G (fun i ↦ Real.sqrt ((N : ℝ) / 2) *
            (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
              (finCongr (Fintype.card_fin N).symm i))) =
        (fun g : Fin N × Fin N → ℝ ↦
          F (lamGue g) *
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) *
              Real.exp ((∑ i : Fin N, lamGue g i ^ 2) / 2))) := by
      funext g
      dsimp only [G]
      have harg_i (i : Fin N) :
          Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) *
            (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
              (finCongr (Fintype.card_fin N).symm i)) = lamGue g i := by
        rw [eigenvalues₀_gaussianEnsemble_two_eq_mul_gueMat hN g i, ← mul_assoc,
          mul_inv_cancel₀ hs2_ne, one_mul]
      simp_rw [harg_i]
    rw [hG_res, gaussianMatrixMeasure_def,
      pi_gaussianReal_eq_withDensity_prod_gaussianPDF (fun _ ↦ one_ne_zero)]
    have hdens_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦
        ∏ p : Fin N × Fin N, gaussianPDF 0 1 (g p)) :=
      Finset.measurable_prod _ fun p _ ↦
        (measurable_gaussianPDF 0 1).comp (measurable_pi_apply p)
    have hG_lam_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦
        F (lamGue g) * ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) *
          Real.exp ((∑ i : Fin N, lamGue g i ^ 2) / 2))) := by
      refine (hF_meas.comp hlamGue_meas).mul (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp ?_)))
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hlamGue_meas).pow_const 2).div_const 2
    rw [lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable hG_lam_meas.aemeasurable]
    refine lintegral_congr fun g ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [prod_gaussianPDF_gueMat g, mul_left_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    have hcancel :
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ (N ^ 2) *
          Real.exp (-(∑ i : Fin N, lamGue g i ^ 2) / 2)) *
          ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) *
            Real.exp ((∑ i : Fin N, lamGue g i ^ 2) / 2)) = 1 := by
      have hexp :
          Real.exp (-(∑ i : Fin N, lamGue g i ^ 2) / 2) *
            Real.exp ((∑ i : Fin N, lamGue g i ^ 2) / 2) = 1 := by
        rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
      rw [inv_pow]
      calc ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2))⁻¹ *
              Real.exp (-(∑ i : Fin N, lamGue g i ^ 2) / 2) *
              ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) *
                Real.exp ((∑ i : Fin N, lamGue g i ^ 2) / 2))
          = (((Real.sqrt (2 * Real.pi)) ^ (N ^ 2))⁻¹ *
              (Real.sqrt (2 * Real.pi)) ^ (N ^ 2)) *
              (Real.exp (-(∑ i : Fin N, lamGue g i ^ 2) / 2) *
                Real.exp ((∑ i : Fin N, lamGue g i ^ 2) / 2)) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ (pow_ne_zero _ h2pi_ne), hexp]
        _ = 1 := mul_one 1
    rw [hcancel, ENNReal.ofReal_one, mul_one]
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Real.sqrt 2 • LinearMap.id
  have hT_det : LinearMap.det T = (Real.sqrt 2) ^ N := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have hT_det_ne : LinearMap.det T ≠ 0 := by
    rw [hT_det]
    exact pow_ne_zero N hs2_ne
  have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
  have hT_apply (x : Fin N → ℝ) : T x = fun i ↦ Real.sqrt 2 * x i := rfl
  let vdm : (Fin N → ℝ) → ℝ := fun lam ↦
    ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (lam p.1 - lam p.2) ^ 2
  have hvdm_meas : Measurable vdm := measurable_vandermonde_sq N
  have hrhs_integrand (x : Fin N → ℝ) :
      ENNReal.ofReal (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x) * G x =
        ENNReal.ofReal ((Real.sqrt 2) ^ N) *
          (ENNReal.ofReal (hermitianWeylConst N) *
            (ENNReal.ofReal (vdm (T x)) * F (T x))) := by
    have hdet_nn : 0 ≤ detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x :=
      detDensity_nonneg _ x
    dsimp only [G]
    rw [mul_comm (F (fun i ↦ Real.sqrt 2 * x i)), ← mul_assoc,
      ← ENNReal.ofReal_mul hdet_nn, detDensity_hermiteFunction_eq N x,
      gueUnscaledOrderedDensity_eq_prod_lt N (fun i ↦ Real.sqrt 2 * x i)]
    have hpow_split :
        (Real.sqrt (2 * Real.pi)) ^ (N ^ 2) =
          (Real.sqrt (2 * Real.pi)) ^ N * (2 * Real.pi) ^ (N * (N - 1) / 2) := by
      conv_lhs => rw [← pow_two_add_mul_pred N hN]
      rw [pow_add, pow_mul, Real.sq_sqrt (by positivity)]
    have hexp_cancel :
        Real.exp (-(∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2) *
          Real.exp ((∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have h2piN_ne : (Real.sqrt (2 * Real.pi)) ^ N ≠ 0 := pow_ne_zero N h2pi_ne
    have hreal_eq :
        ((N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N *
            (((Real.sqrt (2 * Real.pi)) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
              Real.exp (-(∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2) * vdm (T x))) *
          ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) *
            Real.exp ((∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2)) =
          (Real.sqrt 2) ^ N * (hermitianWeylConst N * vdm (T x)) := by
      rw [hpow_split, hermitianWeylConst_def]
      calc ((N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N *
              (((Real.sqrt (2 * Real.pi)) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
                Real.exp (-(∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2) * vdm (T x))) *
            ((Real.sqrt (2 * Real.pi)) ^ N * (2 * Real.pi) ^ (N * (N - 1) / 2) *
              Real.exp ((∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2))
          = (Real.sqrt 2) ^ N *
              ((((N.factorial : ℝ) * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
                (2 * Real.pi) ^ (N * (N - 1) / 2)) * vdm (T x)) *
              (((Real.sqrt (2 * Real.pi)) ^ N)⁻¹ * (Real.sqrt (2 * Real.pi)) ^ N) *
              (Real.exp (-(∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2) *
                Real.exp ((∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2)) := by
            rw [mul_inv, mul_inv]; ring
        _ = (Real.sqrt 2) ^ N *
              ((((N.factorial : ℝ) * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
                (2 * Real.pi) ^ (N * (N - 1) / 2)) * vdm (T x)) * 1 * 1 := by
            rw [inv_mul_cancel₀ h2piN_ne, hexp_cancel]
        _ = (Real.sqrt 2) ^ N *
              (((N.factorial : ℝ) * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
                (2 * Real.pi) ^ (N * (N - 1) / 2) * vdm (T x)) := by ring
    change ENNReal.ofReal (((N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N *
        (((Real.sqrt (2 * Real.pi)) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
          Real.exp (-(∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2) * vdm (T x))) *
        ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) *
          Real.exp ((∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2))) * F (T x) = _
    rw [hreal_eq, ENNReal.ofReal_mul (pow_nonneg hs2_pos.le N),
      ENNReal.ofReal_mul (hermitianWeylConst_pos N).le, mul_assoc, mul_assoc]
  have hrhs_main :
      ∫⁻ x : Fin N → ℝ,
          ENNReal.ofReal (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x) *
            G x ∂volume =
        ENNReal.ofReal (hermitianWeylConst N) *
          ∫⁻ lam : Fin N → ℝ, ENNReal.ofReal (vdm lam) * F lam ∂volume := by
    let H_in : (Fin N → ℝ) → ℝ≥0∞ := fun lam ↦
      ENNReal.ofReal (hermitianWeylConst N) * (ENNReal.ofReal (vdm lam) * F lam)
    have hmeas_in : Measurable H_in :=
      measurable_const.mul ((ENNReal.measurable_ofReal.comp hvdm_meas).mul hF_meas)
    simp_rw [hrhs_integrand]
    change ∫⁻ x : Fin N → ℝ, ENNReal.ofReal ((Real.sqrt 2) ^ N) * H_in (T x) ∂volume = _
    have hmeas_comp : Measurable (fun x : Fin N → ℝ ↦ H_in (T x)) := hmeas_in.comp hT_meas
    rw [lintegral_const_mul _ hmeas_comp]
    have hcomp_int :
        ∫⁻ x : Fin N → ℝ, H_in (T x) ∂volume =
          ENNReal.ofReal ((Real.sqrt 2) ^ N)⁻¹ * ∫⁻ lam : Fin N → ℝ, H_in lam ∂volume := by
      rw [← lintegral_map hmeas_in hT_meas,
        Real.map_linearMap_volume_pi_eq_smul_volume_pi hT_det_ne, hT_det,
        abs_of_pos (inv_pos.mpr (pow_pos hs2_pos N)), lintegral_smul_measure, smul_eq_mul]
    rw [hcomp_int, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs2_pos.le N),
      mul_inv_cancel₀ (pow_ne_zero N hs2_ne), ENNReal.ofReal_one, one_mul]
    exact lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp hvdm_meas).mul hF_meas)
  exact hlhs_main.symm.trans (hmain.trans hrhs_main)

/-- **Integrability equivalence for the Hermitian Weyl formula**: for `1 ≤ N` and measurable,
permutation-invariant `f : (Fin N → ℝ) → ℝ`, `f` composed with the eigenvalues of `gueMat` is
Lebesgue integrable on `Fin N × Fin N → ℝ` if and only if
`lam ↦ (∏_{i < j} (lam i - lam j)^2) * f lam` is integrable on `Fin N → ℝ`. -/
theorem integrable_gueMat_eigenvalues₀_iff (N : ℕ) (hN : 1 ≤ N)
    {f : (Fin N → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ), f (lam ∘ σ) = f lam) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦
        f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)))
        volume ↔
      Integrable (fun lam : Fin N → ℝ ↦
        (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (lam p.1 - lam p.2) ^ 2) * f lam) volume := by
  let vdm : (Fin N → ℝ) → ℝ := fun lam ↦
    ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (lam p.1 - lam p.2) ^ 2
  let lfn : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
  let rfn : (Fin N → ℝ) → ℝ := fun lam ↦ vdm lam * f lam
  have hl_aesm : AEStronglyMeasurable lfn volume :=
    (hf_meas.comp (measurable_gueMat_eigenvalues₀ N)).aestronglyMeasurable
  have hr_aesm : AEStronglyMeasurable rfn volume :=
    ((measurable_vandermonde_sq N).mul hf_meas).aestronglyMeasurable
  have hF_meas : Measurable (fun lam : Fin N → ℝ ↦ ‖f lam‖ₑ) := hf_meas.eNorm
  have hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ), ‖f (lam ∘ σ)‖ₑ = ‖f lam‖ₑ :=
    fun σ lam ↦ by rw [hf_symm σ lam]
  have hw := lintegral_gueMat_eigenvalues₀_eq_vandermonde N hN hF_meas hF_symm
  have hr_eq :
      (∫⁻ lam : Fin N → ℝ, ENNReal.ofReal (vdm lam) * ‖f lam‖ₑ ∂volume) =
        ∫⁻ lam : Fin N → ℝ, ‖vdm lam * f lam‖ₑ ∂volume := by
    refine lintegral_congr fun lam ↦ ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (vdm lam), abs_of_nonneg (vandermonde_sq_nonneg lam)]
  rw [hr_eq] at hw
  have hc_pos : 0 < hermitianWeylConst N := hermitianWeylConst_pos N
  have hc_ne_zero : ENNReal.ofReal (hermitianWeylConst N) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_ne_top : ENNReal.ofReal (hermitianWeylConst N) ≠ ⊤ := ENNReal.ofReal_ne_top
  change Integrable lfn volume ↔ Integrable rfn volume
  rw [Integrable, Integrable, HasFiniteIntegral, HasFiniteIntegral]
  simp only [hl_aesm, hr_aesm, true_and]
  change (∫⁻ g : Fin N × Fin N → ℝ, ‖lfn g‖ₑ ∂volume < ⊤) ↔
    (∫⁻ lam : Fin N → ℝ, ‖rfn lam‖ₑ ∂volume < ⊤)
  rw [hw, ENNReal.mul_lt_top_iff]
  constructor
  · intro h
    rcases h with ⟨_, h⟩ | h | h
    · exact h
    · exact absurd h hc_ne_zero
    · exact h.symm ▸ ENNReal.zero_lt_top
  · intro h
    exact Or.inl ⟨hc_ne_top.lt_top, h⟩

private lemma integral_gueMat_eigenvalues₀_eq_vandermonde_nonneg (N : ℕ) (hN : 1 ≤ N)
    {f : (Fin N → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ lam, 0 ≤ f lam)
    (hf_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ), f (lam ∘ σ) = f lam) :
    ∫ g : Fin N × Fin N → ℝ,
        f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
        ∂volume =
      hermitianWeylConst N *
        ∫ lam : Fin N → ℝ,
          (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (lam p.1 - lam p.2) ^ 2) * f lam ∂volume := by
  let vdm : (Fin N → ℝ) → ℝ := fun lam ↦
    ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (lam p.1 - lam p.2) ^ 2
  have hl_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦
      f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))) :=
    hf_meas.comp (measurable_gueMat_eigenvalues₀ N)
  have hr_meas : Measurable (fun lam : Fin N → ℝ ↦ vdm lam * f lam) :=
    (measurable_vandermonde_sq N).mul hf_meas
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ hf_nn _)
        hl_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun lam ↦ mul_nonneg (vandermonde_sq_nonneg lam) (hf_nn lam))
      hr_meas.aestronglyMeasurable]
  have hF_meas : Measurable (fun lam : Fin N → ℝ ↦ ENNReal.ofReal (f lam)) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ),
      ENNReal.ofReal (f (lam ∘ σ)) = ENNReal.ofReal (f lam) := fun σ lam ↦ by rw [hf_symm σ lam]
  have hw := lintegral_gueMat_eigenvalues₀_eq_vandermonde N hN hF_meas hF_symm
  have hr_eq :
      (∫⁻ lam : Fin N → ℝ, ENNReal.ofReal (vdm lam) * ENNReal.ofReal (f lam) ∂volume) =
        ∫⁻ lam : Fin N → ℝ, ENNReal.ofReal (vdm lam * f lam) ∂volume := by
    refine lintegral_congr fun lam ↦ ?_
    rw [← ENNReal.ofReal_mul (vandermonde_sq_nonneg lam)]
  rw [hw, hr_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hermitianWeylConst_pos N).le]

/-- **Hermitian Weyl integration formula** (`ℝ`-valued Bochner integral): for `1 ≤ N` and any
measurable, permutation-invariant `f : (Fin N → ℝ) → ℝ` such that
`lam ↦ (∏_{i < j} (lam i - lam j)^2) * f lam` is integrable on `Fin N → ℝ`, the matrix
expectation `∫ g, f (eig (gueMat g)) ∂volume` equals
`hermitianWeylConst N * ∫ lam, (∏_{i < j} (lam i - lam j)^2) * f lam ∂volume`. -/
theorem integral_gueMat_eigenvalues₀_eq_vandermonde (N : ℕ) (hN : 1 ≤ N)
    {f : (Fin N → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ), f (lam ∘ σ) = f lam)
    (hf_int : Integrable (fun lam : Fin N → ℝ ↦
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (lam p.1 - lam p.2) ^ 2) * f lam) volume) :
    ∫ g : Fin N × Fin N → ℝ,
        f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
        ∂volume =
      hermitianWeylConst N *
        ∫ lam : Fin N → ℝ,
          (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (lam p.1 - lam p.2) ^ 2) * f lam ∂volume := by
  let vdm : (Fin N → ℝ) → ℝ := fun lam ↦
    ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (lam p.1 - lam p.2) ^ 2
  let fPos : (Fin N → ℝ) → ℝ := fun lam ↦ max (f lam) 0
  let fNeg : (Fin N → ℝ) → ℝ := fun lam ↦ max (-f lam) 0
  have hfPos_meas : Measurable fPos := hf_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf_meas.neg.max measurable_const
  have hfPos_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ), fPos (lam ∘ σ) = fPos lam :=
    fun σ lam ↦ by simp only [fPos, hf_symm σ lam]
  have hfNeg_symm : ∀ (σ : Equiv.Perm (Fin N)) (lam : Fin N → ℝ), fNeg (lam ∘ σ) = fNeg lam :=
    fun σ lam ↦ by simp only [fNeg, hf_symm σ lam]
  have hfPos_int_r : Integrable (fun lam ↦ vdm lam * fPos lam) volume := by
    refine hf_int.mono (((measurable_vandermonde_sq N).mul hfPos_meas).aestronglyMeasurable)
      (.of_forall fun lam ↦ ?_)
    have hv : 0 ≤ vdm lam := vandermonde_sq_nonneg lam
    have hle : fPos lam ≤ |f lam| := max_le (le_abs_self _) (abs_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg hv (le_max_right _ _)), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left hle hv
  have hfNeg_int_r : Integrable (fun lam ↦ vdm lam * fNeg lam) volume := by
    refine hf_int.mono (((measurable_vandermonde_sq N).mul hfNeg_meas).aestronglyMeasurable)
      (.of_forall fun lam ↦ ?_)
    have hv : 0 ≤ vdm lam := vandermonde_sq_nonneg lam
    have hle : fNeg lam ≤ |f lam| := max_le (neg_le_abs _) (abs_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg hv (le_max_right _ _)), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left hle hv
  have hfPos_int_l :=
    (integrable_gueMat_eigenvalues₀_iff N hN hfPos_meas hfPos_symm).mpr hfPos_int_r
  have hfNeg_int_l :=
    (integrable_gueMat_eigenvalues₀_iff N hN hfNeg_meas hfNeg_symm).mpr hfNeg_int_r
  have hsplit_f (lam : Fin N → ℝ) : f lam = fPos lam - fNeg lam := by
    dsimp only [fPos, fNeg]
    rcases le_total 0 (f lam) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hsplit_lhs :
      (fun g : Fin N × Fin N → ℝ ↦
        f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))) =
      fun g : Fin N × Fin N → ℝ ↦
        fPos (fun i ↦
            (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) -
          fNeg (fun i ↦
            (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) :=
    funext fun g ↦ hsplit_f _
  have hsplit_rhs :
      (fun lam : Fin N → ℝ ↦ vdm lam * f lam) =
        fun lam : Fin N → ℝ ↦ vdm lam * fPos lam - vdm lam * fNeg lam :=
    funext fun lam ↦ by rw [hsplit_f lam, mul_sub]
  change ∫ g : Fin N × Fin N → ℝ,
      f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
      ∂volume =
    hermitianWeylConst N * ∫ lam : Fin N → ℝ, vdm lam * f lam ∂volume
  rw [hsplit_lhs, hsplit_rhs, integral_sub hfPos_int_l hfNeg_int_l,
    integral_sub hfPos_int_r hfNeg_int_r, mul_sub,
    integral_gueMat_eigenvalues₀_eq_vandermonde_nonneg N hN hfPos_meas (fun _ ↦ le_max_right _ _)
      hfPos_symm,
    integral_gueMat_eigenvalues₀_eq_vandermonde_nonneg N hN hfNeg_meas (fun _ ↦ le_max_right _ _)
      hfNeg_symm]

private lemma unitaryInvariant_gueMat_eq {N : ℕ} {α : Type*}
    (Φ : Matrix (Fin N) (Fin N) ℂ → α)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Matrix (Fin N) (Fin N) ℂ),
      H.IsHermitian →
      Φ ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Φ H) :
    (fun g : Fin N × Fin N → ℝ ↦ Φ (gueMat g)) =
      fun g : Fin N × Fin N → ℝ ↦
        Φ (Matrix.diagonal (fun i ↦
          ((isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) : ℂ))) :=
  funext fun g ↦ unitaryInvariant_eq_of_diagonal Φ hinv (isHermitian_gueMat g)

/-- **Unitary-invariant Hermitian Weyl integration formula** (`ℝ≥0∞`-valued): for `1 ≤ N` and any
measurable unitary-invariant `Φ : Matrix (Fin N) (Fin N) ℂ → ℝ≥0∞`, `∫⁻ g, Φ (gueMat g) ∂volume`
equals `ENNReal.ofReal (hermitianWeylConst N) *`
`∫⁻ lam, ENNReal.ofReal (∏_{i < j} (lam i - lam j)^2) * Φ (Matrix.diagonal (↑lam)) ∂volume`. -/
theorem lintegral_gueMat_unitaryInvariant_eq_vandermonde (N : ℕ) (hN : 1 ≤ N)
    {Φ : Matrix (Fin N) (Fin N) ℂ → ℝ≥0∞} (hΦ_meas : Measurable Φ)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Matrix (Fin N) (Fin N) ℂ),
      H.IsHermitian →
      Φ ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Φ H) :
    ∫⁻ g : Fin N × Fin N → ℝ, Φ (gueMat g) ∂volume =
      ENNReal.ofReal (hermitianWeylConst N) *
        ∫⁻ lam : Fin N → ℝ,
          ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (lam p.1 - lam p.2) ^ 2) *
            Φ (Matrix.diagonal (fun i ↦ (lam i : ℂ))) ∂volume := by
  rw [unitaryInvariant_gueMat_eq Φ hinv]
  exact lintegral_gueMat_eigenvalues₀_eq_vandermonde N hN
    (hΦ_meas.comp (continuous_diagonal_ofReal N).measurable)
    (perm_invariant_diagonal_of_unitaryInvariant Φ hinv)

/-- **Integrability equivalence for unitary-invariant observables** under the Hermitian Weyl
formula. -/
theorem integrable_gueMat_unitaryInvariant_iff (N : ℕ) (hN : 1 ≤ N)
    {Φ : Matrix (Fin N) (Fin N) ℂ → ℝ} (hΦ_meas : Measurable Φ)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Matrix (Fin N) (Fin N) ℂ),
      H.IsHermitian →
      Φ ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Φ H) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ Φ (gueMat g)) volume ↔
      Integrable (fun lam : Fin N → ℝ ↦
        (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (lam p.1 - lam p.2) ^ 2) * Φ (Matrix.diagonal (fun i ↦ (lam i : ℂ)))) volume := by
  rw [unitaryInvariant_gueMat_eq Φ hinv]
  exact integrable_gueMat_eigenvalues₀_iff N hN
    (hΦ_meas.comp (continuous_diagonal_ofReal N).measurable)
    (perm_invariant_diagonal_of_unitaryInvariant Φ hinv)

/-- **Unitary-invariant Hermitian Weyl integration formula** (`ℝ`-valued Bochner integral): for
`1 ≤ N` and any measurable unitary-invariant `Φ : Matrix (Fin N) (Fin N) ℂ → ℝ` with integrable
Vandermonde spectral density
`lam ↦ (∏_{i < j} (lam i - lam j)^2) * Φ (Matrix.diagonal (fun i ↦ (lam i : ℂ)))`,
`∫ g, Φ (gueMat g) ∂volume` equals
`hermitianWeylConst N *`
`∫ lam, (∏_{i < j} (lam i - lam j)^2) * Φ (Matrix.diagonal (fun i ↦ (lam i : ℂ))) ∂volume`. -/
theorem integral_gueMat_unitaryInvariant_eq_vandermonde (N : ℕ) (hN : 1 ≤ N)
    {Φ : Matrix (Fin N) (Fin N) ℂ → ℝ} (hΦ_meas : Measurable Φ)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Matrix (Fin N) (Fin N) ℂ),
      H.IsHermitian →
      Φ ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Φ H)
    (hΦ_int : Integrable (fun lam : Fin N → ℝ ↦
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (lam p.1 - lam p.2) ^ 2) * Φ (Matrix.diagonal (fun i ↦ (lam i : ℂ)))) volume) :
    ∫ g : Fin N × Fin N → ℝ, Φ (gueMat g) ∂volume =
      hermitianWeylConst N *
        ∫ lam : Fin N → ℝ,
          (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (lam p.1 - lam p.2) ^ 2) *
            Φ (Matrix.diagonal (fun i ↦ (lam i : ℂ))) ∂volume := by
  rw [unitaryInvariant_gueMat_eq Φ hinv]
  exact integral_gueMat_eigenvalues₀_eq_vandermonde N hN
    (hΦ_meas.comp (continuous_diagonal_ofReal N).measurable)
    (perm_invariant_diagonal_of_unitaryInvariant Φ hinv) hΦ_int

end WeylIntegration

/-! ### Section 4: Low-dimensional identities and Gaussian witnesses -/

section LowDimensionalWitnesses

/-- At `N = 1`, `hermitianWeylConst 1 = 1`. -/
@[simp]
theorem hermitianWeylConst_one : hermitianWeylConst 1 = 1 := by
  rw [hermitianWeylConst_def]
  simp

/-- At `N = 2`, `hermitianWeylConst 2 = Real.pi`. -/
@[simp]
theorem hermitianWeylConst_two : hermitianWeylConst 2 = Real.pi := by
  rw [hermitianWeylConst_def]
  norm_num [Fin.prod_univ_two]
  ring

private lemma vandermonde_sq_fin_one (lam : Fin 1 → ℝ) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2),
      (lam p.1 - lam p.2) ^ 2 = 1 := by
  have hempty : Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2) = ∅ := by
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j
    simp
  rw [hempty, Finset.prod_empty]

private lemma vandermonde_sq_fin_two (lam : Fin 2 → ℝ) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2),
      (lam p.1 - lam p.2) ^ 2 = (lam 0 - lam 1) ^ 2 := by
  have hpair : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) =
      {((0 : Fin 2), (1 : Fin 2))} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
  rw [hpair, Finset.prod_singleton]

/-- **`N = 1` Lebesgue witness**: for `N = 1`, `hermitianWeylConst 1 = 1`, the Vandermonde factor
is `1`, and the `ℝ≥0∞`-valued Weyl integral reduces to `∫⁻ x, F (fun _ ↦ x)`. -/
theorem lintegral_gueMat_eigenvalues₀_fin_one {F : (Fin 1 → ℝ) → ℝ≥0∞} (hF_meas : Measurable F) :
    ∫⁻ g : Fin 1 × Fin 1 → ℝ,
        F (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin 1).symm i))
        ∂volume =
      ∫⁻ x : ℝ, F (fun _ ↦ x) ∂volume := by
  have hsymm : ∀ (σ : Equiv.Perm (Fin 1)) (lam : Fin 1 → ℝ), F (lam ∘ σ) = F lam := fun σ lam ↦ by
    have hσ : (σ : Fin 1 → Fin 1) = id := funext fun i ↦ Subsingleton.elim _ _
    rw [hσ, Function.comp_id]
  rw [lintegral_gueMat_eigenvalues₀_eq_vandermonde 1 le_rfl hF_meas hsymm, hermitianWeylConst_one,
    ENNReal.ofReal_one, one_mul]
  simp_rw [vandermonde_sq_fin_one, ENNReal.ofReal_one, one_mul]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun lam ↦ ?_
  have hconst : (fun _ : Fin 1 ↦ e lam) = lam := by
    ext i
    fin_cases i
    rfl
  rw [hconst]

/-- **`N = 1` Bochner witness**: for `N = 1`, the `ℝ`-valued Weyl integral reduces directly to the
1D Lebesgue integral `∫ x : ℝ, f (fun _ ↦ x) ∂volume`. -/
theorem integral_gueMat_eigenvalues₀_fin_one {f : (Fin 1 → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun x : ℝ ↦ f (fun _ ↦ x)) volume) :
    ∫ g : Fin 1 × Fin 1 → ℝ,
        f (fun i ↦ (isHermitian_gueMat g).eigenvalues₀ (finCongr (Fintype.card_fin 1).symm i))
        ∂volume =
      ∫ x : ℝ, f (fun _ ↦ x) ∂volume := by
  have hsymm : ∀ (σ : Equiv.Perm (Fin 1)) (lam : Fin 1 → ℝ), f (lam ∘ σ) = f lam := fun σ lam ↦ by
    have hσ : (σ : Fin 1 → Fin 1) = id := funext fun i ↦ Subsingleton.elim _ _
    rw [hσ, Function.comp_id]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hf_lam_eq : (fun lam : Fin 1 → ℝ ↦ f lam) = (fun x : ℝ ↦ f (fun _ ↦ x)) ∘ e := by
    funext lam
    congr 1
    ext i
    fin_cases i
    rfl
  have hf_int_lam : Integrable (fun lam : Fin 1 → ℝ ↦
      (∏ p ∈ Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2),
        (lam p.1 - lam p.2) ^ 2) * f lam) volume := by
    simp_rw [vandermonde_sq_fin_one, one_mul]
    rw [hf_lam_eq]
    exact hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hf_int
  rw [integral_gueMat_eigenvalues₀_eq_vandermonde 1 le_rfl hf_meas hsymm hf_int_lam,
    hermitianWeylConst_one, one_mul]
  simp_rw [vandermonde_sq_fin_one, one_mul]
  rw [hf_lam_eq]
  exact hmp.integral_comp' (fun x : ℝ ↦ f (fun _ ↦ x))

private lemma gaussian_pdf_mul_eq (φ : ℝ → ℝ) :
    (fun x : ℝ ↦ φ x * Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * (gaussianPDFReal 0 1 x * φ x) := by
  funext x
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [h2pi_ne]

private lemma integral_exp_neg_sq_div_two :
    ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) ∂volume = Real.sqrt (2 * Real.pi) := by
  have heq :
      (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
    funext fun x ↦ by ring_nf
  rw [heq, integral_gaussian (1 / 2)]
  congr 1
  ring

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) volume := by
  have heq :
      (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
    funext fun x ↦ by ring_nf
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num)

private lemma integrable_sq_mul_exp_neg_sq_div_two :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2) / 2)) volume := by
  have hdom : Integrable (fun x : ℝ ↦ 4 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul 4
  refine hdom.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  have hle : x ^ 2 / 4 + 1 ≤ Real.exp (x ^ 2 / 4) := Real.add_one_le_exp (x ^ 2 / 4)
  have hsq : x ^ 2 ≤ 4 * Real.exp (x ^ 2 / 4) := by linarith
  have hexp_mul :
      Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2) = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
  calc x ^ 2 * Real.exp (-(x ^ 2) / 2)
      ≤ (4 * Real.exp (x ^ 2 / 4)) * Real.exp (-(x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
    _ = 4 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by rw [mul_assoc, hexp_mul]

private lemma integrable_mul_exp_neg_sq_div_two :
    Integrable (fun x : ℝ ↦ x * Real.exp (-(x ^ 2) / 2)) volume := by
  have hdom : Integrable (fun x : ℝ ↦
      x ^ 2 * Real.exp (-(x ^ 2) / 2) + Real.exp (-(x ^ 2) / 2)) volume :=
    integrable_sq_mul_exp_neg_sq_div_two.add integrable_exp_neg_sq_div_two
  refine hdom.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  have habs : |x| ≤ x ^ 2 + 1 := by
    nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  calc |x| * Real.exp (-(x ^ 2) / 2)
      ≤ (x ^ 2 + 1) * Real.exp (-(x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
    _ = x ^ 2 * Real.exp (-(x ^ 2) / 2) + Real.exp (-(x ^ 2) / 2) := by ring

private lemma integral_mul_exp_neg_sq_div_two :
    ∫ x : ℝ, x * Real.exp (-(x ^ 2) / 2) ∂volume = 0 := by
  rw [gaussian_pdf_mul_eq (fun x ↦ x), integral_const_mul]
  have hsmul :
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x * x) = fun x : ℝ ↦ gaussianPDFReal 0 1 x • x :=
    funext fun x ↦ (smul_eq_mul _ _).symm
  rw [hsmul, ← integral_gaussianReal_eq_integral_smul one_ne_zero, integral_id_gaussianReal,
    mul_zero]

private lemma integral_sq_mul_exp_neg_sq_div_two :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2) / 2) ∂volume = Real.sqrt (2 * Real.pi) := by
  rw [gaussian_pdf_mul_eq (fun x ↦ x ^ 2), integral_const_mul]
  have hsmul :
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x * x ^ 2) =
        fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x ^ 2) :=
    funext fun x ↦ (smul_eq_mul _ _).symm
  rw [hsmul, ← integral_gaussianReal_eq_integral_smul one_ne_zero,
    TauCeti.Probability.integral_sq_gaussianReal 0 1]
  simp

open scoped Matrix.Norms.Frobenius in
/-- **`N = 2` matrix Gaussian trace witness**:
`∫ g : Fin 2 × Fin 2 → ℝ, exp(-‖gueMat g‖ ^ 2 / 2) ∂volume = (2π)²`. -/
theorem integral_gueMat_gaussian_fin_two :
    ∫ g : Fin 2 × Fin 2 → ℝ, Real.exp (-(‖gueMat g‖ ^ 2) / 2) ∂volume =
      (2 * Real.pi) ^ 2 := by
  have heq : (fun g : Fin 2 × Fin 2 → ℝ ↦ Real.exp (-(‖gueMat g‖ ^ 2) / 2)) =
      fun g : Fin 2 × Fin 2 → ℝ ↦ ∏ p : Fin 2 × Fin 2, Real.exp (-(g p ^ 2) / 2) := by
    funext g
    rw [frobenius_norm_sq_gueMat, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  rw [heq, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 2 × Fin 2 ↦ ℝ)
    (fun _ x ↦ Real.exp (-(x ^ 2) / 2))]
  simp_rw [integral_exp_neg_sq_div_two, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  have hpow : (Real.sqrt (2 * Real.pi)) ^ (2 * 2) = (2 * Real.pi) ^ 2 := by
    rw [mul_comm 2 2, pow_mul, Real.sq_sqrt (by positivity)]
  exact hpow

/-- **`N = 2` Vandermonde spectral witness**:
`hermitianWeylConst 2 * ∫ lam : Fin 2 → ℝ, (lam 0 - lam 1)^2 * exp(-((lam 0)^2 + (lam 1)^2) / 2)`
equals `(2π)²`, independently confirming `hermitianWeylConst 2 = π` against
`integral_gueMat_gaussian_fin_two` and `integral_gueMat_unitaryInvariant_eq_vandermonde`. -/
theorem integral_vandermonde_gaussian_fin_two :
    hermitianWeylConst 2 *
        ∫ lam : Fin 2 → ℝ,
          (lam 0 - lam 1) ^ 2 * Real.exp (-((lam 0) ^ 2 + (lam 1) ^ 2) / 2) ∂volume =
      (2 * Real.pi) ^ 2 := by
  let f0 : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x ^ 2 * Real.exp (-(x ^ 2) / 2)
    else Real.exp (-(x ^ 2) / 2)
  let f1 : Fin 2 → ℝ → ℝ := fun _ x ↦ x * Real.exp (-(x ^ 2) / 2)
  let f2 : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then Real.exp (-(x ^ 2) / 2)
    else x ^ 2 * Real.exp (-(x ^ 2) / 2)
  let F0 : (Fin 2 → ℝ) → ℝ := fun lam ↦ ∏ i : Fin 2, f0 i (lam i)
  let F1 : (Fin 2 → ℝ) → ℝ := fun lam ↦ ∏ i : Fin 2, f1 i (lam i)
  let F2 : (Fin 2 → ℝ) → ℝ := fun lam ↦ ∏ i : Fin 2, f2 i (lam i)
  have hf0_int : Integrable F0 volume :=
    Integrable.fintype_prod fun i ↦ by
      fin_cases i
      · exact integrable_sq_mul_exp_neg_sq_div_two
      · exact integrable_exp_neg_sq_div_two
  have hf1_int : Integrable F1 volume :=
    Integrable.fintype_prod fun _ ↦ integrable_mul_exp_neg_sq_div_two
  have hf2_int : Integrable F2 volume :=
    Integrable.fintype_prod fun i ↦ by
      fin_cases i
      · exact integrable_exp_neg_sq_div_two
      · exact integrable_sq_mul_exp_neg_sq_div_two
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hexpand :
      (fun lam : Fin 2 → ℝ ↦
        (lam 0 - lam 1) ^ 2 * Real.exp (-((lam 0) ^ 2 + (lam 1) ^ 2) / 2)) =
      fun lam : Fin 2 → ℝ ↦ (F0 lam - 2 * F1 lam) + F2 lam := by
    funext lam
    dsimp only [F0, F1, F2]
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [f0, f1, f2, ↓reduceIte, h10]
    have hsplit : Real.exp (-((lam 0) ^ 2 + (lam 1) ^ 2) / 2) =
        Real.exp (-((lam 0) ^ 2) / 2) * Real.exp (-((lam 1) ^ 2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    ring
  have hf1_mul : Integrable (fun lam : Fin 2 → ℝ ↦ 2 * F1 lam) volume :=
    hf1_int.const_mul 2
  have h01_int : Integrable (fun lam : Fin 2 → ℝ ↦ F0 lam - 2 * F1 lam) volume :=
    hf0_int.sub hf1_mul
  rw [hexpand, integral_add h01_int hf2_int, integral_sub hf0_int hf1_mul, integral_const_mul]
  dsimp only [F0, F1, F2]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 2 ↦ ℝ) f0,
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 2 ↦ ℝ) f1,
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 2 ↦ ℝ) f2]
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [f0, f1, f2, ↓reduceIte, h10,
    integral_sq_mul_exp_neg_sq_div_two, integral_exp_neg_sq_div_two,
    integral_mul_exp_neg_sq_div_two]
  rw [hermitianWeylConst_two]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  nlinarith [hsq]

end LowDimensionalWitnesses

end ProbabilityTheory
