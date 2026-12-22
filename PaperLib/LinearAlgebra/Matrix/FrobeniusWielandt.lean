/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# The Frobenius–Wielandt Comparison Theorem and Spectral Radius Continuity

Frobenius–Wielandt comparison and diagonal-unitary equality rigidity for complex matrices
entrywise dominated in modulus by an irreducible nonnegative real matrix, together with continuity
of the real-valued spectral radius on finite-dimensional complex matrix spaces and `Fin 2`
sharpness and attainment witnesses. All results in this module are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Eigenvalue and spectral-radius bounds**:
  `Matrix.IsIrreducible.norm_le_perronRoot_of_mulVec_eq_smul`,
  `Matrix.IsIrreducible.norm_mem_spectrum_le_perronRoot`,
  `Matrix.IsIrreducible.spectralRadius_le_of_norm_le`, and
  `Matrix.IsIrreducible.toReal_spectralRadius_le_perronRoot`.
* **Spectral-radius attainment**: `Matrix.exists_mem_spectrum_norm_eq_toReal_spectralRadius`.
* **Frobenius–Wielandt diagonal-unitary rigidity**:
  `Matrix.IsIrreducible.exists_diagonal_unitary_of_norm_eq_perronRoot`,
  `Matrix.IsIrreducible.exists_diagonal_unitary_of_toReal_spectralRadius_eq`, and
  `Matrix.IsIrreducible.exists_diagonal_unitary_of_spectralRadius_eq`.
* **Continuity of the complex spectral radius**: `Matrix.continuous_toReal_spectralRadius` and
  `Continuous.toReal_spectralRadius_matrix`.
* **Concrete `Fin 2` sharpness and attainment witnesses**:
  `Matrix.exists_reducible_fin_two_spectralRadius_eq_not_diagonal_unitary` and
  `Matrix.exists_isIrreducible_fin_two_norm_eq_not_smul`.

## Implementation notes

* The phase `φ : ℝ` in the diagonal-unitary rigidity theorems is chosen via `Complex.arg γ` so that
  `Complex.exp (Complex.I * φ) = γ / A.perronRoot`.
* Spectral-radius continuity on `Matrix ι ι ℂ` is proved via compactness on a closed annulus for
  upper semicontinuity and Rouché's theorem on the characteristic polynomial for lower
  semicontinuity, with the empty index case handled separately via `spectrum ℂ B = ∅`.

## References

* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  SIAM, 1994, Chapter 2, DOI `10.1137/1.9781611971262`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, Chapter 8, DOI `10.1017/cbo9781139020411`.
* Helmut Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950), 642–648,
  DOI `10.1007/bf02230720`.
* Aniruddha Biswas, Jihun Hwang, Hemanta K. Maji, Ilya D. Shkredov, Xiuyu Ye, *Energy Estimation
  of the Hamming Slice and its Applications*, arXiv:2609.08056 (2026) (source licensed under CC
  BY 4.0).

## Tags

Frobenius–Wielandt theorem, Perron–Frobenius theory, spectral radius, irreducible matrix,
matrix analysis
-/

public section
open Filter
open scoped Matrix NNReal ENNReal Topology

namespace Matrix

/-! ### 1. Eigenvalue and spectral-radius bounds under entrywise domination -/
section EigenvalueBounds
variable {ι : Type*} [Fintype ι]

private lemma smul_norm_le_mulVec_of_norm_le {A : Matrix ι ι ℝ} {B : Matrix ι ι ℂ}
    (hBA : ∀ i j, ‖B i j‖ ≤ A i j) {γ : ℂ} {z : ι → ℂ} (hBz : B *ᵥ z = γ • z) :
    ‖γ‖ • (fun i ↦ ‖z i‖) ≤ A *ᵥ (fun i ↦ ‖z i‖) := fun i ↦ by
  calc ‖γ‖ * ‖z i‖ = ‖γ * z i‖ := (norm_mul γ (z i)).symm
    _ = ‖∑ j, B i j * z j‖ := by rw [show ∑ j, B i j * z j = γ * z i from congrFun hBz i]
    _ ≤ ∑ j, ‖B i j * z j‖ := norm_sum_le _ _
    _ = ∑ j, ‖B i j‖ * ‖z j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ ∑ j, A i j * ‖z j‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hBA i j) (norm_nonneg _)

/-- **Frobenius–Wielandt eigenvalue bound**: if `A` is an irreducible real square matrix and `B`
satisfies `‖B i j‖ ≤ A i j` entrywise, then every complex eigenvalue `γ` of `B` with a nonzero
eigenvector `z` satisfies `‖γ‖ ≤ A.perronRoot`. -/
theorem IsIrreducible.norm_le_perronRoot_of_mulVec_eq_smul {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {B : Matrix ι ι ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j) {γ : ℂ} {z : ι → ℂ}
    (hz : z ≠ 0) (hBz : B *ᵥ z = γ • z) : ‖γ‖ ≤ A.perronRoot := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have _ : Nonempty ι := ⟨i₀⟩
  obtain ⟨r, hr, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
  rw [perronRoot_eq_of_isIrreducible_mulVec hA hr.le hv hAv]
  exact le_of_smul_le_mulVec hA.nonneg hv hAv.le (fun _ ↦ norm_nonneg _)
    (fun h ↦ hi₀ (norm_eq_zero.mp (congrFun h i₀))) (smul_norm_le_mulVec_of_norm_le hBA hBz)

/-- Every element `γ` of the complex spectrum of `B` has modulus at most `A.perronRoot` whenever
`A` is irreducible and `‖B i j‖ ≤ A i j` entrywise. -/
theorem IsIrreducible.norm_mem_spectrum_le_perronRoot [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {B : Matrix ι ι ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j) {γ : ℂ}
    (hγ : γ ∈ spectrum ℂ B) : ‖γ‖ ≤ A.perronRoot := by
  obtain ⟨z, hz, hBz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hγ
  exact hA.norm_le_perronRoot_of_mulVec_eq_smul hBA hz hBz

/-- If `A` is irreducible and `‖B i j‖ ≤ A i j` entrywise, then the complex spectral radius of `B`
is bounded above by the complex spectral radius of `A.map Complex.ofReal`. -/
theorem IsIrreducible.spectralRadius_le_of_norm_le {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {B : Matrix ι ι ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j) :
    spectralRadius ℂ B ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
  classical
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, spectralRadius_eq_of_unital]
  refine iSup₂_le fun γ hγ ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hA.norm_mem_spectrum_le_perronRoot hBA hγ)

/-- If `A` is irreducible and `‖B i j‖ ≤ A i j` entrywise, then `(spectralRadius ℂ B).toReal ≤
A.perronRoot`. -/
theorem IsIrreducible.toReal_spectralRadius_le_perronRoot {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {B : Matrix ι ι ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j) :
    (spectralRadius ℂ B).toReal ≤ A.perronRoot := by
  have hle : spectralRadius ℂ B ≤ ENNReal.ofReal A.perronRoot :=
    (hA.spectralRadius_le_of_norm_le hBA).trans_eq
      (spectralRadius_map_ofReal_eq_ofReal_perronRoot A).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (perronRoot_nonneg A))
end EigenvalueBounds

/-! ### 2. Spectral-radius attainment and Frobenius–Wielandt diagonal-unitary rigidity -/
section FrobeniusWielandtRigidity
private lemma mul_star_eq_one_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : w * star w = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow,
    Complex.ofReal_one]

private lemma complex_eq_ofReal_of_norm_le_of_re_eq {c : ℂ} {a : ℝ} (hc : ‖c‖ ≤ a)
    (hre : c.re = a) : c = (a : ℂ) := by
  have hsq : c.re ^ 2 + c.im ^ 2 ≤ a ^ 2 := by
    calc c.re ^ 2 + c.im ^ 2 = c.re * c.re + c.im * c.im := by ring
      _ = Complex.normSq c := (Complex.normSq_apply c).symm
      _ = ‖c‖ ^ 2 := Complex.normSq_eq_norm_sq c
      _ ≤ a ^ 2 := sq_le_sq' (by linarith [norm_nonneg c]) hc
  have him_sq : c.im ^ 2 ≤ 0 := by linarith [sq_nonneg c.im, hre ▸ hsq]
  have him : c.im = 0 := sq_eq_zero_iff.mp (le_antisymm him_sq (sq_nonneg c.im))
  exact Complex.ext (by simp [hre]) (by simp [him])

variable {ι : Type*} [Fintype ι]

private lemma eq_ofReal_of_norm_le_of_sum_mul_eq {A : Matrix ι ι ℝ} {C : Matrix ι ι ℂ} {y : ι → ℝ}
    (hCA : ∀ i j, ‖C i j‖ ≤ A i j) (hy_pos : ∀ i, 0 < y i)
    (hsum : ∀ i, ∑ j, C i j * (y j : ℂ) = ∑ j, (A i j : ℂ) * (y j : ℂ)) (i j : ι) :
    C i j = (A i j : ℂ) := by
  have hre_sum : ∑ l, (A i l - (C i l).re) * y l = 0 := by
    have hre := congrArg Complex.re (hsum i)
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    have hsub : ∑ l, (A i l - (C i l).re) * y l =
        ∑ l, A i l * y l - ∑ l, (C i l).re * y l := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
    linarith
  have hterm_nn : ∀ l ∈ (Finset.univ : Finset ι), 0 ≤ (A i l - (C i l).re) * y l :=
    fun l _ ↦ mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hCA i l)))
      (hy_pos l).le
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hre_sum j (Finset.mem_univ j)
  have hre_eq : (C i j).re = A i j :=
    (mul_eq_zero.mp hj0).elim (fun h ↦ by linarith) (fun h ↦ absurd h (hy_pos j).ne')
  exact complex_eq_ofReal_of_norm_le_of_re_eq (hCA i j) hre_eq

variable [DecidableEq ι]

private lemma mem_roots_charpoly_iff_mem_spectrum (B : Matrix ι ι ℂ) (μ : ℂ) :
    μ ∈ B.charpoly.roots.toFinset ↔ μ ∈ spectrum ℂ B := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots B.charpoly_monic.ne_zero,
    Matrix.mem_spectrum_iff_isRoot_charpoly]

private lemma inv_diagonal_eq_diagonal_star {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (star d) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := ι) (α := ℂ) using 2
  ext i; exact mul_star_eq_one_of_norm_eq_one (hd i)

/-- On a nonempty finite index type, the complex spectrum of `B : Matrix ι ι ℂ` contains an
eigenvalue `γ` attaining `(spectralRadius ℂ B).toReal = ‖γ‖` and
`spectralRadius ℂ B = ENNReal.ofReal ‖γ‖`. -/
theorem exists_mem_spectrum_norm_eq_toReal_spectralRadius [Nonempty ι] (B : Matrix ι ι ℂ) :
    ∃ γ ∈ spectrum ℂ B, ‖γ‖ = (spectralRadius ℂ B).toReal ∧
      spectralRadius ℂ B = ENNReal.ofReal ‖γ‖ := by
  have hdeg : B.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree B.charpoly_monic.ne_zero, B.charpoly_natDegree_eq_dim]
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨μ₀, hμ₀⟩ := IsAlgClosed.exists_root B.charpoly hdeg
  have hS_ne : B.charpoly.roots.toFinset.Nonempty :=
    ⟨μ₀, (mem_roots_charpoly_iff_mem_spectrum B μ₀).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₀)⟩
  obtain ⟨γ, hγS, hγmax⟩ := B.charpoly.roots.toFinset.exists_max_image (fun μ ↦ ‖μ‖) hS_ne
  have hγ_spec : γ ∈ spectrum ℂ B := (mem_roots_charpoly_iff_mem_spectrum B γ).mp hγS
  have hρ : spectralRadius ℂ B = ENNReal.ofReal ‖γ‖ := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_)
      (le_iSup₂_of_le γ hγ_spec (ofReal_norm γ).le)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hγmax μ ((mem_roots_charpoly_iff_mem_spectrum B μ).mpr hμ))
  exact ⟨γ, hγ_spec, by rw [hρ, ENNReal.toReal_ofReal (norm_nonneg γ)], hρ⟩

private lemma norm_le_toReal_spectralRadius_of_mem_spectrum [Nonempty ι] {B : Matrix ι ι ℂ}
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) : ‖μ‖ ≤ (spectralRadius ℂ B).toReal := by
  obtain ⟨γ, _, hγ_norm, hρ_eq⟩ := exists_mem_spectrum_norm_eq_toReal_spectralRadius B
  have h1 : ENNReal.ofReal ‖μ‖ ≤ spectralRadius ℂ B := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le μ hμ (ofReal_norm μ).le
  rw [hρ_eq] at h1
  exact ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg γ)).mp h1).trans_eq hγ_norm

/-- **Frobenius–Wielandt equality theorem (eigenvector form)**: if `A` is an irreducible real
matrix, `‖B i j‖ ≤ A i j` entrywise, and `B *ᵥ z = γ • z` with `z ≠ 0` and `‖γ‖ = A.perronRoot`,
then there exist `φ : ℝ` and `d : ι → ℂ` (`‖d i‖ = 1`) such that `exp (I * φ) = γ / A.perronRoot`,
`(diagonal d)⁻¹ = diagonal (star d)`, and
`B = exp (I * φ) • (diagonal d * A.map Complex.ofReal * (diagonal d)⁻¹)`. -/
theorem IsIrreducible.exists_diagonal_unitary_of_norm_eq_perronRoot {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {B : Matrix ι ι ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j) {γ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0) (hBz : B *ᵥ z = γ • z) (hγ : ‖γ‖ = A.perronRoot) :
    ∃ (φ : ℝ) (d : ι → ℂ), (∀ i, ‖d i‖ = 1) ∧
      Complex.exp (Complex.I * φ) = γ / (A.perronRoot : ℂ) ∧
      (Matrix.diagonal d)⁻¹ = Matrix.diagonal (star d) ∧
      B = Complex.exp (Complex.I * φ) •
        (Matrix.diagonal d * A.map Complex.ofReal * (Matrix.diagonal d)⁻¹) := by
  -- Step 1: establish strict positivity of `y i = ‖z i‖` via irreducible subinvariance
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have _ : Nonempty ι := ⟨i₀⟩
  obtain ⟨r, hr, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
  have hr_eq : A.perronRoot = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hv hAv
  have hγr : ‖γ‖ = r := hγ.trans hr_eq
  let y : ι → ℝ := fun i ↦ ‖z i‖
  have hAy : A *ᵥ y = r • y := hA.mulVec_eq_smul_of_smul_le_mulVec hv hAv
    (hγr ▸ smul_norm_le_mulVec_of_norm_le hBA hBz)
  have hy_pos : ∀ i, 0 < y i := hA.pos_of_mulVec_eq_smul (fun _ ↦ norm_nonneg _)
    (fun h ↦ hi₀ (norm_eq_zero.mp (congrFun h i₀))) hAy
  -- Step 2: extract phase `ω = exp (I * arg γ)` and unit-modulus diagonal entries `d i = z i / y i`
  let φ : ℝ := Complex.arg γ
  let ω : ℂ := Complex.exp (Complex.I * φ)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have hω_mul : (r : ℂ) * ω = γ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I γ
    rwa [hγr, mul_comm (φ : ℂ) Complex.I] at h1
  have hω_div : ω = γ / (A.perronRoot : ℂ) := by
    rw [hr_eq, eq_div_iff (Complex.ofReal_ne_zero.mpr hr.ne'), mul_comm]; exact hω_mul
  have hω_unit : ω * star ω = 1 := mul_star_eq_one_of_norm_eq_one hω_norm
  let d : ι → ℂ := fun i ↦ z i / (y i : ℂ)
  have hd_norm : ∀ i, ‖d i‖ = 1 := fun i ↦ by
    simp only [d, norm_div, Complex.norm_real, Real.norm_of_nonneg (hy_pos i).le]
    exact div_self (hy_pos i).ne'
  have hd_mul_y : ∀ i, d i * (y i : ℂ) = z i :=
    fun i ↦ div_mul_cancel₀ (z i) (Complex.ofReal_ne_zero.mpr (hy_pos i).ne')
  have hd_unit : ∀ i, d i * star (d i) = 1 := fun i ↦ mul_star_eq_one_of_norm_eq_one (hd_norm i)
  have hd_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (star d) :=
    inv_diagonal_eq_diagonal_star hd_norm
  -- Step 3: rescale `C = star ω • ((diagonal d)⁻¹ * B * diagonal d)` and force `C = A`
  let C : Matrix ι ι ℂ := fun i j ↦ star ω * star (d i) * B i j * d j
  have hC_norm : ∀ i j, ‖C i j‖ ≤ A i j := fun i j ↦ by
    simp only [C, norm_mul, norm_star, hω_norm, hd_norm, one_mul, mul_one]; exact hBA i j
  have hC_sum : ∀ i, ∑ j, C i j * (y j : ℂ) = ∑ j, (A i j : ℂ) * (y j : ℂ) := fun i ↦ by
    have h1 : ∑ j, C i j * (y j : ℂ) = star ω * star (d i) * ∑ j, B i j * z j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc star ω * star (d i) * B i j * d j * (y j : ℂ)
          = star ω * star (d i) * (B i j * (d j * (y j : ℂ))) := by ring
        _ = star ω * star (d i) * (B i j * z j) := by rw [hd_mul_y j]
    have h2 : ∑ j, B i j * z j = γ * z i := congrFun hBz i
    have h3 : star ω * star (d i) * (γ * z i) = (r : ℂ) * (y i : ℂ) := by
      rw [← hω_mul, (hd_mul_y i).symm]
      calc star ω * star (d i) * ((r : ℂ) * ω * (d i * (y i : ℂ)))
          = (r : ℂ) * (y i : ℂ) * (ω * star ω) * (d i * star (d i)) := by ring
        _ = (r : ℂ) * (y i : ℂ) := by rw [hω_unit, hd_unit i, mul_one, mul_one]
    have h4 : (r : ℂ) * (y i : ℂ) = ∑ j, (A i j : ℂ) * (y j : ℂ) := by
      exact_mod_cast (congrFun hAy i).symm
    exact (h1.trans (by rw [h2])).trans (h3.trans h4)
  have hC_eq : ∀ i j, C i j = (A i j : ℂ) :=
    eq_ofReal_of_norm_le_of_sum_mul_eq hC_norm hy_pos hC_sum
  refine ⟨φ, d, hd_norm, hω_div, hd_inv, ?_⟩
  rw [hd_inv]; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.map_apply, Pi.star_apply]
  have hcij := hC_eq i j; dsimp only [C] at hcij
  calc B i j = (ω * star ω) * (d i * star (d i)) * B i j * (d j * star (d j)) := by
        rw [hω_unit, hd_unit i, hd_unit j, one_mul, one_mul, mul_one]
    _ = ω * (d i * (star ω * star (d i) * B i j * d j) * star (d j)) := by ring
    _ = ω * (d i * (A i j : ℂ) * star (d j)) := by rw [hcij]

/-- **Frobenius–Wielandt equality theorem (real spectral radius form)**: on a nonempty finite
index type, if `A` is irreducible, `‖B i j‖ ≤ A i j` entrywise, and
`(spectralRadius ℂ B).toReal = A.perronRoot`, then `exp (I * φ) * A.perronRoot ∈ spectrum ℂ B` and
`B` is diagonal-unitarily conjugate to `A.map Complex.ofReal` up to `exp (I * φ)`. -/
theorem IsIrreducible.exists_diagonal_unitary_of_toReal_spectralRadius_eq [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {B : Matrix ι ι ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j)
    (hρ : (spectralRadius ℂ B).toReal = A.perronRoot) :
    ∃ (φ : ℝ) (d : ι → ℂ), (∀ i, ‖d i‖ = 1) ∧
      Complex.exp (Complex.I * φ) * (A.perronRoot : ℂ) ∈ spectrum ℂ B ∧
      (Matrix.diagonal d)⁻¹ = Matrix.diagonal (star d) ∧
      B = Complex.exp (Complex.I * φ) •
        (Matrix.diagonal d * A.map Complex.ofReal * (Matrix.diagonal d)⁻¹) := by
  obtain ⟨γ, hγ_spec, hγ_norm, _⟩ := exists_mem_spectrum_norm_eq_toReal_spectralRadius B
  obtain ⟨z, hz, hBz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hγ_spec
  obtain ⟨φ, d, hd, hφ, hd_inv, hB⟩ :=
    hA.exists_diagonal_unitary_of_norm_eq_perronRoot hBA hz hBz (hγ_norm.trans hρ)
  have hγ_eq : Complex.exp (Complex.I * φ) * (A.perronRoot : ℂ) = γ := by
    rw [hφ, div_mul_cancel₀ γ
      (Complex.ofReal_ne_zero.mpr (perronRoot_pos_of_isIrreducible hA).ne')]
  exact ⟨φ, d, hd, hγ_eq.symm ▸ hγ_spec, hd_inv, hB⟩

/-- **Frobenius–Wielandt equality theorem (`ℝ≥0∞` spectral radius form)**: on a nonempty finite
index type, if `A` is irreducible, `‖B i j‖ ≤ A i j` entrywise, and
`spectralRadius ℂ B = spectralRadius ℂ (A.map Complex.ofReal)`, then `B` is conjugate to
`A.map Complex.ofReal` by a diagonal unitary matrix up to a complex phase `exp (I * φ)`. -/
theorem IsIrreducible.exists_diagonal_unitary_of_spectralRadius_eq [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {B : Matrix ι ι ℂ} (hBA : ∀ i j, ‖B i j‖ ≤ A i j)
    (hρ : spectralRadius ℂ B = spectralRadius ℂ (A.map Complex.ofReal)) :
    ∃ (φ : ℝ) (d : ι → ℂ), (∀ i, ‖d i‖ = 1) ∧
      Complex.exp (Complex.I * φ) * (A.perronRoot : ℂ) ∈ spectrum ℂ B ∧
      (Matrix.diagonal d)⁻¹ = Matrix.diagonal (star d) ∧
      B = Complex.exp (Complex.I * φ) •
        (Matrix.diagonal d * A.map Complex.ofReal * (Matrix.diagonal d)⁻¹) :=
  hA.exists_diagonal_unitary_of_toReal_spectralRadius_eq hBA (by rw [hρ, perronRoot_def])

end FrobeniusWielandtRigidity

/-! ### 3. Continuity of the complex matrix spectral radius -/

section SpectralRadiusContinuity
variable {ι : Type*} [Fintype ι]

private lemma norm_mem_spectrum_le_sup_rowSum [DecidableEq ι] [Nonempty ι] (B : Matrix ι ι ℂ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) :
    ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ‖B i j‖) := by
  obtain ⟨z, hz, hBz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image (fun i ↦ ‖z i‖) Finset.univ_nonempty
  have hzm_pos : 0 < ‖z m‖ := (norm_pos_iff.mpr hi₀).trans_le (hm i₀ (Finset.mem_univ i₀))
  have hprod : ‖μ‖ * ‖z m‖ ≤ (∑ j, ‖B m j‖) * ‖z m‖ := by
    calc ‖μ‖ * ‖z m‖ ≤ ∑ j, ‖B m j‖ * ‖z j‖ :=
          smul_norm_le_mulVec_of_norm_le (fun _ _ ↦ le_rfl) hBz m
      _ ≤ ∑ j, ‖B m j‖ * ‖z m‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j, ‖B m j‖) * ‖z m‖ := (Finset.sum_mul _ _ _).symm
  exact (le_of_mul_le_mul_right hprod hzm_pos).trans
    (Finset.le_sup' (f := fun i ↦ ∑ j, ‖B i j‖) (Finset.mem_univ m))

private lemma continuous_eval_charpoly_prod [DecidableEq ι] :
    Continuous (fun p : Matrix ι ι ℂ × ℂ ↦ p.1.charpoly.eval p.2) := by
  have heq : (fun p : Matrix ι ι ℂ × ℂ ↦ p.1.charpoly.eval p.2) =
      fun p : Matrix ι ι ℂ × ℂ ↦ (Matrix.diagonal (fun _ : ι ↦ p.2) - p.1).det := by
    ext p; rw [Matrix.eval_charpoly]; rfl
  rw [heq]
  refine Continuous.matrix_det (Continuous.sub (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    continuous_fst)
  by_cases hij : i = j
  · subst hij; simpa using continuous_snd
  · simpa [hij] using continuous_const

private lemma exists_radius_sphere_disjoint_roots [DecidableEq ι] (B₀ : Matrix ι ι ℂ) (μ₀ : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ z ∈ Metric.sphere μ₀ r, B₀.charpoly.eval z ≠ 0 := by
  let S : Finset ℂ := B₀.charpoly.roots.toFinset.erase μ₀
  by_cases hS : S.Nonempty
  · let d : ℝ := S.inf' hS (fun w ↦ ‖w - μ₀‖)
    have hd_pos : 0 < d :=
      (Finset.lt_inf'_iff _).mpr fun w hw ↦ norm_sub_pos_iff.mpr (Finset.ne_of_mem_erase hw)
    refine ⟨min (ε / 2) (d / 2), lt_min (half_pos hε) (half_pos hd_pos),
      (min_le_left _ _).trans_lt (half_lt_self hε), fun z hz heval ↦ ?_⟩
    have hz_norm : ‖z - μ₀‖ = min (ε / 2) (d / 2) := by
      rwa [Metric.mem_sphere, dist_eq_norm] at hz
    have hz_ne : z ≠ μ₀ :=
      norm_sub_pos_iff.mp (hz_norm.symm ▸ lt_min (half_pos hε) (half_pos hd_pos))
    have hz_mem : z ∈ S := Finset.mem_erase.mpr ⟨hz_ne,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots B₀.charpoly_monic.ne_zero).mpr heval)⟩
    linarith [Finset.inf'_le (fun w ↦ ‖w - μ₀‖) hz_mem, min_le_right (ε / 2) (d / 2)]
  · refine ⟨ε / 2, half_pos hε, half_lt_self hε, fun z hz heval ↦ hS ?_⟩
    have hz_norm : ‖z - μ₀‖ = ε / 2 := by rwa [Metric.mem_sphere, dist_eq_norm] at hz
    exact ⟨z, Finset.mem_erase.mpr ⟨norm_sub_pos_iff.mp (hz_norm.symm ▸ half_pos hε),
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots B₀.charpoly_monic.ne_zero).mpr heval)⟩⟩

private lemma eventually_toReal_spectralRadius_lt [Nonempty ι] (B₀ : Matrix ι ι ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 B₀, (spectralRadius ℂ B).toReal < (spectralRadius ℂ B₀).toReal + ε := by
  classical
  -- Step 1: bound spectral radii near `B₀` uniformly inside the closed disk `‖z‖ ≤ M`
  let rowSup : Matrix ι ι ℂ → ℝ :=
    fun B ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ‖B i j‖)
  have hrow_cont : Continuous rowSup := Continuous.finset_sup'_apply _ fun _ _ ↦ by fun_prop
  let M : ℝ := rowSup B₀ + 1
  have hbound : ∀ᶠ B in 𝓝 B₀, rowSup B < M :=
    hrow_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (rowSup B₀)))
  -- Step 2: isolate eigenvalues on the compact annulus `K = closedBall 0 M \ ball 0 (r₀ + ε / 2)`
  let r₀ : ℝ := (spectralRadius ℂ B₀).toReal
  let K : Set ℂ := Metric.closedBall (0 : ℂ) M \ Metric.ball (0 : ℂ) (r₀ + ε / 2)
  have hK : IsCompact K := IsCompact.diff (isCompact_closedBall (0 : ℂ) M) Metric.isOpen_ball
  have hK_no_root : ∀ z ∈ K, B₀.charpoly.eval z ≠ 0 := fun z hz heval ↦ by
    have hz_le : ‖z‖ ≤ r₀ := norm_le_toReal_spectralRadius_of_mem_spectrum
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr heval)
    linarith [show r₀ + ε / 2 ≤ ‖z‖ by simpa [Metric.mem_ball] using hz.2]
  have hopen : IsOpen {p : Matrix ι ι ℂ × ℂ | p.1.charpoly.eval p.2 ≠ 0} :=
    isOpen_ne.preimage continuous_eval_charpoly_prod
  have htube : ∀ᶠ B in 𝓝 B₀, ∀ z ∈ K, B.charpoly.eval z ≠ 0 :=
    hK.eventually_forall_of_forall_eventually fun z hz ↦ hopen.mem_nhds (hK_no_root z hz)
  -- Step 3: conclude every attaining eigenvalue of `B` lies in `ball 0 (r₀ + ε / 2)`
  filter_upwards [hbound, htube] with B hBM hBK
  obtain ⟨γ, hγ_spec, hγ_eq, _⟩ := exists_mem_spectrum_norm_eq_toReal_spectralRadius B
  rw [← hγ_eq]
  have hγ_ball : γ ∈ Metric.closedBall (0 : ℂ) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_mem_spectrum_le_sup_rowSum B hγ_spec).trans hBM.le
  have hγ_in : γ ∈ Metric.ball (0 : ℂ) (r₀ + ε / 2) := Classical.byContradiction fun hnot ↦
    hBK γ ⟨hγ_ball, hnot⟩ (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hγ_spec)
  rw [Metric.mem_ball, dist_zero_right] at hγ_in
  linarith

private lemma eventually_sub_lt_toReal_spectralRadius [Nonempty ι] (B₀ : Matrix ι ι ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 B₀, (spectralRadius ℂ B₀).toReal - ε < (spectralRadius ℂ B).toReal := by
  classical
  let r₀ : ℝ := (spectralRadius ℂ B₀).toReal
  by_cases hr₀ : r₀ < ε
  · exact Filter.Eventually.of_forall fun _ ↦ (sub_neg.mpr hr₀).trans_le ENNReal.toReal_nonneg
  · push Not at hr₀
    -- Step 1: pick a maximizing eigenvalue `μ₀` and an isolating circle `sphere μ₀ r` (`r < ε`)
    obtain ⟨μ₀, hμ₀_spec, hμ₀_norm, _⟩ := exists_mem_spectrum_norm_eq_toReal_spectralRadius B₀
    obtain ⟨r, hr_pos, hr_lt, hsphere⟩ := exists_radius_sphere_disjoint_roots B₀ μ₀ hε
    have hc0 : Continuous (fun p : Matrix ι ι ℂ × ℂ ↦ B₀.charpoly.eval p.2) :=
      continuous_eval_charpoly_prod.comp (continuous_const.prodMk continuous_snd)
    have hopen : IsOpen {p : Matrix ι ι ℂ × ℂ |
        ‖B₀.charpoly.eval p.2 - p.1.charpoly.eval p.2‖ < ‖B₀.charpoly.eval p.2‖} :=
      isOpen_lt (hc0.sub continuous_eval_charpoly_prod).norm hc0.norm
    have htube : ∀ᶠ B in 𝓝 B₀, ∀ z ∈ Metric.sphere μ₀ r,
        ‖B₀.charpoly.eval z - B.charpoly.eval z‖ < ‖B₀.charpoly.eval z‖ :=
      (isCompact_sphere μ₀ r).eventually_forall_of_forall_eventually fun z hz ↦
        hopen.mem_nhds (by simp [norm_pos_iff.mpr (hsphere z hz)])
    -- Step 2: apply Rouché's theorem on `ball μ₀ r` to obtain an eigenvalue `μ` close to `μ₀`
    filter_upwards [htube] with B hB
    have hrouche := TauCeti.rouche_exists_eq_zero_iff
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) B₀.charpoly).mono (Set.subset_univ _))
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) B.charpoly).mono (Set.subset_univ _)) hB
    obtain ⟨μ, hμ_ball, hμ_eval⟩ := hrouche.mp ⟨μ₀, Metric.mem_ball_self hr_pos,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ₀_spec⟩
    have hμ_le : ‖μ‖ ≤ (spectralRadius ℂ B).toReal :=
      norm_le_toReal_spectralRadius_of_mem_spectrum
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ_eval)
    have hdist : ‖μ - μ₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hμ_ball
    have htri : r₀ ≤ ‖μ‖ + ‖μ - μ₀‖ := by
      calc r₀ = ‖μ₀‖ := hμ₀_norm.symm
        _ = ‖μ + (μ₀ - μ)‖ := by ring_nf
        _ ≤ ‖μ‖ + ‖μ - μ₀‖ := (norm_add_le _ _).trans_eq (by rw [norm_sub_rev])
    linarith

/-- For any finite index type `ι`, the real spectral radius `B ↦ (spectralRadius ℂ B).toReal` is
continuous on `Matrix ι ι ℂ` equipped with the entrywise product topology. -/
theorem continuous_toReal_spectralRadius :
    Continuous (fun B : Matrix ι ι ℂ ↦ (spectralRadius ℂ B).toReal) := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : (fun B : Matrix ι ι ℂ ↦ (spectralRadius ℂ B).toReal) = fun _ ↦ 0 := by
      ext B
      have hspec : spectrum ℂ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
        obtain ⟨z, hz, _⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
        exact hz (Subsingleton.elim z 0)
      rw [spectralRadius_eq_of_unital, hspec]; simp
    rw [hzero]; exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun B₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_toReal_spectralRadius_lt B₀ hε,
      eventually_sub_lt_toReal_spectralRadius B₀ hε] with B hlt hgt
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end SpectralRadiusContinuity

/-! ### 4. Concrete `Fin 2` sharpness and attainment witnesses -/

section FinTwoWitnesses

/-- **Sharpness of irreducibility in Frobenius–Wielandt**: the reducible nonnegative Jordan block
`A = [[1, 1], [0, 1]]` and `B = [[1, 0], [0, 1]]` satisfy `0 ≤ A i j`, `‖B i j‖ ≤ A i j`, and
`(spectralRadius ℂ B).toReal = A.perronRoot`, yet `B` is not of the form
`exp (I * φ) • (diagonal d * A.map Complex.ofReal * (diagonal d)⁻¹)` for any `φ` and unit `d`. -/
theorem exists_reducible_fin_two_spectralRadius_eq_not_diagonal_unitary :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, 0 ≤ A i j) ∧ ¬ A.IsIrreducible ∧ (∀ i j, ‖B i j‖ ≤ A i j) ∧
      (spectralRadius ℂ B).toReal = A.perronRoot ∧
      ¬ ∃ (φ : ℝ) (d : Fin 2 → ℂ), (∀ i, ‖d i‖ = 1) ∧
        B = Complex.exp (Complex.I * φ) •
          (Matrix.diagonal d * A.map Complex.ofReal * (Matrix.diagonal d)⁻¹) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAirr : ¬ A.IsIrreducible := fun hirr ↦ by
    obtain ⟨k, _, hpos⟩ := (isIrreducible_iff_exists_pow_pos hAnn).mp hirr 1 0
    have hzero : ∀ m : ℕ, (A ^ m) 1 0 = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]; simp [A]
    linarith [hzero k]
  have hBA : ∀ i j, ‖B i j‖ ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, B]
  have hρB : (spectralRadius ℂ B).toReal = 1 := by
    obtain ⟨γ, hγ_spec, hγ_norm, _⟩ := exists_mem_spectrum_norm_eq_toReal_spectralRadius B
    obtain ⟨v, hv, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hγ_spec
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hvi : v i = γ * v i := by simpa [B] using congrFun hBv i
    rw [← hγ_norm, mul_right_cancel₀ hi (hvi.symm.trans (one_mul (v i)).symm), norm_one]
  refine ⟨A, B, hAnn, hAirr, hBA, hρB.trans perronRoot_fin_two_jordan.symm, ?_⟩
  rintro ⟨φ, d, hd, hB_eq⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ ‖M 0 1‖) hB_eq
  rw [inv_diagonal_eq_diagonal_star hd] at h01
  simp only [B, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), norm_zero, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Pi.star_apply,
    norm_mul, norm_star, Complex.norm_exp_I_mul_ofReal, hd 0, hd 1, one_mul, mul_one] at h01
  simp [A] at h01

/-- **Nontrivial diagonal-unitary attainment on `Fin 2`**: for the irreducible swap matrix
`A = [[0, 1], [1, 0]]` and `B = [[0, 1], [-1, 0]]`, one has `‖B i j‖ ≤ A i j`,
`(spectralRadius ℂ B).toReal = A.perronRoot`, and `B ≠ c • A.map Complex.ofReal` for all `c : ℂ`,
while Frobenius–Wielandt yields `B = exp (I * φ) • (diagonal d * A.map Complex.ofReal *
(diagonal d)⁻¹)` for a unit-modulus `d : Fin 2 → ℂ`. -/
theorem exists_isIrreducible_fin_two_norm_eq_not_smul :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      A.IsIrreducible ∧ (∀ i j, ‖B i j‖ ≤ A i j) ∧
      (spectralRadius ℂ B).toReal = A.perronRoot ∧ (∀ c : ℂ, B ≠ c • A.map Complex.ofReal) ∧
      ∃ (φ : ℝ) (d : Fin 2 → ℂ), (∀ i, ‖d i‖ = 1) ∧
        B = Complex.exp (Complex.I * φ) •
          (Matrix.diagonal d * A.map Complex.ofReal * (Matrix.diagonal d)⁻¹) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![-1, 0]]
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAirr : A.IsIrreducible := (isIrreducible_iff_exists_pow_pos hAnn).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact ⟨2, by omega, by simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, by omega, by simp [A]⟩
    · exact ⟨1, by omega, by simp [A]⟩
    · exact ⟨2, by omega, by simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hBA : ∀ i j, ‖B i j‖ ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, B]
  have hAperron : A.perronRoot = 1 :=
    perronRoot_eq_of_isIrreducible_mulVec hAirr zero_le_one (u := ![(1 : ℝ), 1])
      (fun i ↦ by fin_cases i <;> norm_num)
      (by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two])
  let z : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
  have hz : z ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hBz : B *ᵥ z = Complex.I • z := by ext i; fin_cases i <;> simp [B, z, mulVec, dotProduct]
  have hI_le := norm_le_toReal_spectralRadius_of_mem_spectrum
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hBz⟩)
  have hlb : A.perronRoot ≤ (spectralRadius ℂ B).toReal := by
    linarith [hI_le, Complex.norm_I, hAperron]
  have hρ : (spectralRadius ℂ B).toReal = A.perronRoot :=
    le_antisymm (hAirr.toReal_spectralRadius_le_perronRoot hBA) hlb
  have hnot_smul : ∀ c : ℂ, B ≠ c • A.map Complex.ofReal := fun c hc ↦ by
    have h01 : (1 : ℂ) = c := by simpa [A, B] using congrFun (congrFun hc 0) 1
    have h10 : (-1 : ℂ) = c := by simpa [A, B] using congrFun (congrFun hc 1) 0
    exact absurd (congrArg Complex.re (h01.trans h10.symm)) (by norm_num)
  obtain ⟨φ, d, hd, _, _, hB_eq⟩ := hAirr.exists_diagonal_unitary_of_norm_eq_perronRoot hBA hz hBz
    (by rw [Complex.norm_I, hAperron])
  exact ⟨A, B, hAirr, hBA, hρ, hnot_smul, φ, d, hd, hB_eq⟩
end FinTwoWitnesses
end Matrix

namespace Continuous
/-- If `F : X → Matrix ι ι ℂ` is continuous with respect to the entrywise topology on matrices,
then `x ↦ (spectralRadius ℂ (F x)).toReal` is continuous on `X`. -/
theorem toReal_spectralRadius_matrix {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {F : X → Matrix ι ι ℂ} (hF : Continuous F) :
    Continuous (fun x ↦ (spectralRadius ℂ (F x)).toReal) :=
  Matrix.continuous_toReal_spectralRadius.comp hF
end Continuous
