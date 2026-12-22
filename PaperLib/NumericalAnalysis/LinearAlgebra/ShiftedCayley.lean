module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Shifted Cayley Transforms, Spectral Contraction, and Thin QR Congruence Norms

This module develops the algebraic, spectral, contraction, annihilation, and thin-QR Frobenius
congruence norm theory for shifted complex Cayley transforms arising in ADI and low-rank Cholesky
ADI (LR-ADI) methods for continuous-time Lyapunov and Sylvester equations:

1. **Shifted Cayley transform & commutativity algebra**: `Matrix.shiftedCayley A α =
   (A + α • 1)⁻¹ * (A - star α • 1)` with definitional expansion, zero-shift identity,
   factor commutation `(A - star α • 1) * (A + α • 1)⁻¹`, shifted-resolvent form
   `1 - (2 * α.re : ℂ) • (A + α • 1)⁻¹`, unconditional pairwise commutativity
   `Matrix.commute_shiftedCayley_self`, unitary conjugation covariance, diagonal formula, and
   spectral invertibility bridge `IsUnit (A + α • 1) ↔ -α ∉ spectrum ℂ A`.
2. **Exact spectral mapping, spectral radius formula & left half-plane contraction**: unitary
   Schur triangularization proof of `Matrix.spectrum_shiftedCayley` and
   `Matrix.spectralRadius_shiftedCayley` (including `[Nonempty n]` real `sSup`/`Finset.sup'` forms
   and maximizing eigenvalue attainment), the scalar Möbius identity
   `‖μ + α‖ ^ 2 - ‖μ - star α‖ ^ 2 = 4 * μ.re * α.re`, closed left half-plane nonexpansiveness,
   and open left half-plane (Hurwitz) strict contraction `spectralRadius ℂ (A.shiftedCayley α) < 1`.
3. **Commuting Cayley product bounds, eigenvector action & complete-spectrum annihilation**:
   Gelfand submultiplicativity of `spectralRadius ℂ` for commuting `List.prod` and
   `Finset.noncommProd` Cayley products, eigenvector action and zeroing at conjugate shifts,
   complete-spectrum product nilpotency and vanishing spectral radius (with real-matrix
   complexification specialization), Frobenius and `ℓ₂`-operator congruence norm bounds on
   `C * U * Cᴴ`, and convergence of `C_k * U * C_kᴴ → 0` (including constant-shift Hurwitz and
   uniform-contraction corollaries).
4. **Thin QR Frobenius congruence norm reduction**: left and right Frobenius norm invariance under
   `Matrix.IsUnitaryCols`, QR congruence invariance `‖Z * Y * Zᴴ‖ = ‖R * Y * Rᴴ‖`, and existence
   via `Matrix.exists_thin_qr_factorization` for `z ≤ n`.
5. **Concrete `Fin 2` benchmarks & sharpness witnesses**: non-normal Hurwitz contraction and
   congruence convergence witness, complete-spectrum annihilation witness, and imaginary-axis /
   pole sharpness witnesses.

## Main declarations

- `Matrix.shiftedCayley`, `Matrix.shiftedCayley_def`, `Matrix.shiftedCayley_zero_of_isUnit`,
  `Matrix.shiftedCayley_eq_mul_inv`, `Matrix.shiftedCayley_eq_one_sub`,
  `Matrix.add_smul_one_mul_shiftedCayley`, `Matrix.commute_shiftedCayley_self`,
  `Matrix.shiftedCayley_conj_unitary`, `Matrix.shiftedCayley_diagonal`,
  `Matrix.isUnit_add_smul_one_iff`.
- `Matrix.spectrum_shiftedCayley`, `Matrix.spectralRadius_shiftedCayley`,
  `Matrix.exists_mem_spectrum_eq_spectralRadius_shiftedCayley`,
  `Matrix.toReal_spectralRadius_shiftedCayley`,
  `Matrix.toReal_spectralRadius_shiftedCayley_eq_sup'`,
  `Matrix.norm_add_sq_sub_norm_sub_star_sq`,
  `Matrix.spectralRadius_shiftedCayley_le_one`, `Matrix.notMem_spectrum_neg_of_re_lt_zero`,
  `Matrix.spectralRadius_shiftedCayley_lt_one`.
- `Matrix.spectralRadius_mul_le_of_commute`,
  `Matrix.spectralRadius_listProd_shiftedCayley_le`,
  `Matrix.spectralRadius_noncommProd_shiftedCayley_le`,
  `Matrix.spectralRadius_range_noncommProd_shiftedCayley_le`,
  `Matrix.shiftedCayley_mulVec_of_mulVec_eq_smul`,
  `Matrix.shiftedCayley_star_mulVec_eq_zero`, `Matrix.shiftedCayley_self_mulVec_eq_zero`,
  `Matrix.pow_card_noncommProd_shiftedCayley_eq_zero`,
  `Matrix.spectralRadius_noncommProd_shiftedCayley_eq_zero`,
  `Matrix.star_mem_spectrum_map_ofReal`,
  `Matrix.spectralRadius_noncommProd_shiftedCayley_map_ofReal_eq_zero`,
  `Matrix.frobenius_norm_conj_le_opNorm_sq_mul`, `Matrix.frobenius_norm_conj_le_sq_mul`,
  `Matrix.tendsto_mul_conjTranspose_atTop_nhds_zero_of_tendsto`,
  `Matrix.tendsto_noncommProd_shiftedCayley_mul_conjTranspose_atTop_nhds_zero`,
  `Matrix.tendsto_pow_shiftedCayley_mul_conjTranspose_atTop_nhds_zero`,
  `Matrix.tendsto_noncommProd_shiftedCayley_mul_conjTranspose_of_opNorm_le`.
- `Matrix.IsUnitaryCols.frobenius_norm_mul`,
  `Matrix.IsUnitaryCols.frobenius_norm_mul_conjTranspose`,
  `Matrix.frobenius_norm_conj_of_qr`, `Matrix.exists_thin_qr_frobenius_norm_eq`.
- `Matrix.shiftedCayley_hurwitz_contraction_fin_two`,
  `Matrix.shiftedCayley_complete_annihilation_fin_two`,
  `Matrix.shiftedCayley_sharpness_fin_two`.

## References

* Jonas Schulze, Jens Saak, *A unifying framework for ADI-like methods for linear matrix
  equations and beneficial consequences*, arXiv:2406.13477 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Polynomial
open scoped ENNReal NNReal Topology

namespace Matrix

/-! ### 1. Shifted Cayley transform, commutativity, and spectral invertibility -/

section ShiftedCayleyAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex **shifted Cayley transform**
`C(A, α) = (A + α • 1)⁻¹ * (A - star α • 1)` of a square matrix `A : Matrix n n ℂ` at shift
`α : ℂ`. -/
def shiftedCayley (A : Matrix n n ℂ) (α : ℂ) : Matrix n n ℂ :=
  (A + α • 1)⁻¹ * (A - star α • 1)

/-- Definitional expansion of `Matrix.shiftedCayley`. -/
theorem shiftedCayley_def (A : Matrix n n ℂ) (α : ℂ) :
    A.shiftedCayley α = (A + α • 1)⁻¹ * (A - star α • 1) := rfl

/-- At zero shift `α = 0`, an invertible matrix satisfies `A.shiftedCayley 0 = 1`. -/
theorem shiftedCayley_zero_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    A.shiftedCayley 0 = 1 := by
  simp [shiftedCayley_def, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)]

private lemma commute_add_smul_one_self (A : Matrix n n ℂ) (c₁ c₂ : ℂ) :
    Commute (A + c₁ • 1) (A + c₂ • 1) := by
  have hc1 : Commute A (c₂ • (1 : Matrix n n ℂ)) := (Commute.one_right A).smul_right c₂
  have hc2 : Commute (c₁ • (1 : Matrix n n ℂ)) A := (Commute.one_left A).smul_left c₁
  have hc3 : Commute (c₁ • (1 : Matrix n n ℂ)) (c₂ • (1 : Matrix n n ℂ)) :=
    ((Commute.one_left (1 : Matrix n n ℂ)).smul_left c₁).smul_right c₂
  exact ((Commute.refl A).add_right hc1).add_left (hc2.add_right hc3)

private lemma commute_inv_left_of_commute {K : Type*} [Field K] {X Y : Matrix n n K}
    (hXY : Commute X Y) : Commute X⁻¹ Y := by
  by_cases hX : IsUnit X
  · have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
    rw [Commute, SemiconjBy]
    calc
      X⁻¹ * Y = X⁻¹ * Y * (X * X⁻¹) := by rw [mul_nonsing_inv X hdet, Matrix.mul_one]
      _ = X⁻¹ * (Y * X) * X⁻¹ := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ * (X * Y) * X⁻¹ := by rw [hXY.eq]
      _ = (X⁻¹ * X) * Y * X⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Y * X⁻¹ := by rw [nonsing_inv_mul X hdet, Matrix.one_mul]
  · have hnot : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    rw [nonsing_inv_apply_not_isUnit X hnot]
    exact Commute.zero_left Y

/-- The two factors of `Matrix.shiftedCayley` commute unconditionally:
`A.shiftedCayley α = (A - star α • 1) * (A + α • 1)⁻¹`. -/
theorem shiftedCayley_eq_mul_inv (A : Matrix n n ℂ) (α : ℂ) :
    A.shiftedCayley α = (A - star α • 1) * (A + α • 1)⁻¹ := by
  have hcomm : Commute (A + α • 1) (A - star α • 1) := by
    simpa only [sub_eq_add_neg, neg_smul] using commute_add_smul_one_self A α (-star α)
  rw [shiftedCayley_def, (commute_inv_left_of_commute hcomm).eq]

/-- Resolvent-shift identity: whenever `IsUnit (A + α • 1)`,
`A.shiftedCayley α = 1 - (2 * α.re : ℂ) • (A + α • 1)⁻¹`. -/
theorem shiftedCayley_eq_one_sub {A : Matrix n n ℂ} {α : ℂ} (h : IsUnit (A + α • 1)) :
    A.shiftedCayley α = 1 - (2 * α.re : ℂ) • (A + α • 1)⁻¹ := by
  have hdet : IsUnit (A + α • 1).det := (A + α • 1).isUnit_iff_isUnit_det.mp h
  have hsum : α + star α = (2 * α.re : ℂ) := by
    simpa only [RCLike.star_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj α
  have hnum : A - star α • 1 = (A + α • 1) - (2 * α.re : ℂ) • 1 := by
    rw [← hsum, add_smul]
    abel
  rw [shiftedCayley_def, hnum, Matrix.mul_sub, nonsing_inv_mul (A + α • 1) hdet, Matrix.mul_smul,
    Matrix.mul_one]

/-- Left-clearing identity: whenever `IsUnit (A + α • 1)`,
`(A + α • 1) * A.shiftedCayley α = A - star α • 1`. -/
theorem add_smul_one_mul_shiftedCayley {A : Matrix n n ℂ} {α : ℂ} (h : IsUnit (A + α • 1)) :
    (A + α • 1) * A.shiftedCayley α = A - star α • 1 := by
  have hdet : IsUnit (A + α • 1).det := (A + α • 1).isUnit_iff_isUnit_det.mp h
  rw [shiftedCayley_def, ← Matrix.mul_assoc, mul_nonsing_inv (A + α • 1) hdet, Matrix.one_mul]

/-- Unconditional pairwise commutativity of shifted Cayley transforms of the same matrix:
`Commute (A.shiftedCayley α) (A.shiftedCayley β)` for all `α, β : ℂ`. -/
theorem commute_shiftedCayley_self (A : Matrix n n ℂ) (α β : ℂ) :
    Commute (A.shiftedCayley α) (A.shiftedCayley β) := by
  have hXY : Commute (A + α • 1) (A + β • 1) := commute_add_smul_one_self A α β
  have hXY' : Commute (A + α • 1) (A - star β • 1) := by
    simpa only [sub_eq_add_neg, neg_smul] using commute_add_smul_one_self A α (-star β)
  have hX'Y : Commute (A - star α • 1) (A + β • 1) := by
    simpa only [sub_eq_add_neg, neg_smul] using commute_add_smul_one_self A (-star α) β
  have hX'Y' : Commute (A - star α • 1) (A - star β • 1) := by
    simpa only [sub_eq_add_neg, neg_smul] using commute_add_smul_one_self A (-star α) (-star β)
  have h1 : Commute (A + α • 1)⁻¹ (A + β • 1)⁻¹ :=
    (commute_inv_left_of_commute (commute_inv_left_of_commute hXY).symm).symm
  have h2 : Commute (A + α • 1)⁻¹ (A - star β • 1) := commute_inv_left_of_commute hXY'
  have h3 : Commute (A - star α • 1) (A + β • 1)⁻¹ := (commute_inv_left_of_commute hX'Y.symm).symm
  rw [shiftedCayley_def, shiftedCayley_def]
  exact (h1.mul_right h2).mul_left (h3.mul_right hX'Y')

/-- Unitary conjugation covariance of `Matrix.shiftedCayley`: for `U ∈ unitaryGroup n ℂ`,
`(star U * A * U).shiftedCayley α = star U * A.shiftedCayley α * U`. -/
theorem shiftedCayley_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) (α : ℂ) :
    (star U * A * U).shiftedCayley α = star U * A.shiftedCayley α * U := by
  have hU_left : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hU_right : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hshift (c : ℂ) : star U * A * U + c • 1 = star U * (A + c • 1) * U := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_left]
  have hinv (B : Matrix n n ℂ) : (star U * B * U)⁻¹ = star U * B⁻¹ * U := by
    by_cases hB : IsUnit B
    · have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
      refine Matrix.inv_eq_right_inv ?_
      calc
        (star U * B * U) * (star U * B⁻¹ * U)
            = star U * B * (U * star U) * B⁻¹ * U := by simp only [Matrix.mul_assoc]
        _ = star U * (B * B⁻¹) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv B hdet, Matrix.mul_one, hU_left]
    · have hnot : ¬ IsUnit B.det := mt B.isUnit_iff_isUnit_det.mpr hB
      have hdet_eq : (star U * B * U).det = B.det := by
        rw [det_mul, det_mul, mul_right_comm, ← det_mul, hU_left, det_one, one_mul]
      have hnot' : ¬ IsUnit (star U * B * U).det := by rwa [hdet_eq]
      rw [nonsing_inv_apply_not_isUnit _ hnot, nonsing_inv_apply_not_isUnit _ hnot',
        Matrix.mul_zero, Matrix.zero_mul]
  have hsub : star U * A * U - star α • 1 = star U * (A - star α • 1) * U := by
    simpa only [sub_eq_add_neg, neg_smul] using hshift (-star α)
  rw [shiftedCayley_def, shiftedCayley_def, hshift α, hinv, hsub]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` commutes with
`Matrix.shiftedCayley`. -/
theorem shiftedCayley_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n ℂ) (α : ℂ) :
    (reindex e e A).shiftedCayley α = reindex e e (A.shiftedCayley α) := by
  let φ := reindexAlgEquiv ℂ ℂ e
  have hinv (B : Matrix n n ℂ) : (φ B)⁻¹ = φ B⁻¹ := by
    by_cases hB : IsUnit B
    · have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
      refine Matrix.inv_eq_right_inv ?_
      rw [← map_mul, mul_nonsing_inv B hdet, map_one]
    · have hnot : ¬ IsUnit B.det := mt B.isUnit_iff_isUnit_det.mpr hB
      have hnot' : ¬ IsUnit (φ B).det := by simpa [φ, det_reindexAlgEquiv] using hnot
      rw [nonsing_inv_apply_not_isUnit _ hnot, nonsing_inv_apply_not_isUnit _ hnot', map_zero]
  have h1 : reindex e e A + α • (1 : Matrix m m ℂ) = φ (A + α • 1) := by
    simp only [φ, map_add, map_smul, map_one, coe_reindexAlgEquiv]
  have h2 : reindex e e A - star α • (1 : Matrix m m ℂ) = φ (A - star α • 1) := by
    simp only [φ, map_sub, map_smul, map_one, coe_reindexAlgEquiv]
  rw [shiftedCayley_def, shiftedCayley_def, h1, hinv, h2, ← map_mul]
  rfl

/-- Explicit diagonal formula for `Matrix.shiftedCayley`: if `∀ i, d i + α ≠ 0`, then
`(diagonal d).shiftedCayley α = diagonal (fun i ↦ (d i - star α) / (d i + α))`. -/
theorem shiftedCayley_diagonal (d : n → ℂ) (α : ℂ) (h : ∀ i : n, d i + α ≠ 0) :
    (diagonal d).shiftedCayley α = diagonal (fun i ↦ (d i - star α) / (d i + α)) := by
  have hadd : diagonal d + α • (1 : Matrix n n ℂ) = diagonal (fun i ↦ d i + α) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hsub : diagonal d - star α • (1 : Matrix n n ℂ) = diagonal (fun i ↦ d i - star α) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hinv : (diagonal (fun i ↦ d i + α))⁻¹ = diagonal (fun i ↦ (d i + α)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (h i)]
    · simp [hij]
  rw [shiftedCayley_def, hadd, hsub, hinv, diagonal_mul_diagonal]
  congr 1 with i
  rw [div_eq_inv_mul]

/-- Spectral invertibility bridge: `IsUnit (A + α • 1) ↔ -α ∉ spectrum ℂ A`. -/
theorem isUnit_add_smul_one_iff (A : Matrix n n ℂ) (α : ℂ) :
    IsUnit (A + α • 1) ↔ -α ∉ spectrum ℂ A := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one,
    show (-α) • (1 : Matrix n n ℂ) - A = -(A + α • 1) by rw [neg_smul]; abel,
    IsUnit.neg_iff]

end ShiftedCayleyAlgebra

/-! ### 2. Exact spectral mapping, spectral radius formula, and left half-plane contraction -/

section SpectralMappingAndContraction

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_of_isUpperTriangular_diag_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsUpperTriangular) (hdiag : ∀ i : Fin d, M i i ≠ 0) : IsUnit M := by
  rw [M.isUnit_iff_isUnit_det, det_of_isUpperTriangular hM, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i

private lemma shiftedCayley_isUpperTriangular_and_diag {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) {α : ℂ} (hdiag : ∀ i : Fin d, T i i + α ≠ 0) :
    (T.shiftedCayley α).IsUpperTriangular ∧
      ∀ i : Fin d, (T.shiftedCayley α) i i = (T i i - star α) / (T i i + α) := by
  have hscal (c : ℂ) : (c • (1 : Matrix (Fin d) (Fin d) ℂ)).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    simp [hji.ne']
  have hadd_tri : (T + α • (1 : Matrix (Fin d) (Fin d) ℂ)).IsUpperTriangular :=
    hT.add (hscal α)
  have hsub_tri : (T - star α • (1 : Matrix (Fin d) (Fin d) ℂ)).IsUpperTriangular :=
    hT.sub (hscal (star α))
  have hadd_unit : IsUnit (T + α • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    isUnit_of_isUpperTriangular_diag_ne_zero hadd_tri fun i ↦ by simpa using hdiag i
  let _ : Invertible (T + α • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    invertibleOfIsUnitDet _ (isUnit_iff_isUnit_det _ |>.mp hadd_unit)
  have hinv_tri : (T + α • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹.IsUpperTriangular :=
    blockTriangular_inv_of_blockTriangular hadd_tri
  have hinv_diag (i : Fin d) :
      (T + α • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ i i = (T i i + α)⁻¹ := by
    have hm := inv_apply_diag_mul_of_isUpperTriangular hadd_tri i
    have hentry : (T + α • (1 : Matrix (Fin d) (Fin d) ℂ)) i i = T i i + α := by simp
    rw [hentry] at hm
    exact eq_inv_of_mul_eq_one_left hm
  refine ⟨hinv_tri.mul hsub_tri, fun i ↦ ?_⟩
  rw [shiftedCayley_def, mul_apply_diag_of_isUpperTriangular hinv_tri hsub_tri i, hinv_diag i]
  simp [div_eq_inv_mul]

/-- **Exact spectral mapping for shifted Cayley transforms**: via unitary Schur triangularization,
whenever `-α ∉ spectrum ℂ A`,
`spectrum ℂ (A.shiftedCayley α) = (fun μ : ℂ ↦ (μ - star α) / (μ + α)) '' spectrum ℂ A`. -/
theorem spectrum_shiftedCayley {A : Matrix n n ℂ} {α : ℂ} (hα : -α ∉ spectrum ℂ A) :
    spectrum ℂ (A.shiftedCayley α) = (fun μ : ℂ ↦ (μ - star α) / (μ + α)) '' spectrum ℂ A := by
  let d := Fintype.card n
  let e : n ≃ Fin d := Fintype.equivFin n
  let A' : Matrix (Fin d) (Fin d) ℂ := reindex e e A
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  let T : Matrix (Fin d) (Fin d) ℂ := star U * A' * U
  have hT' : T.IsUpperTriangular := hT
  have hchar_T : T.charpoly = A.charpoly := by
    rw [show T = star U * A' * U from rfl, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hU, Matrix.one_mul, charpoly_reindex]
  have hspec_A (μ : ℂ) : μ ∈ spectrum ℂ A ↔ ∃ i : Fin d, T i i = μ := by
    rw [mem_spectrum_iff_isRoot_charpoly, ← hchar_T, charpoly_of_isUpperTriangular T hT',
      IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
    exact exists_congr fun _ ↦ eq_comm
  have hdiag : ∀ i : Fin d, T i i + α ≠ 0 := fun i hi ↦
    hα ((hspec_A (-α)).mpr ⟨i, eq_neg_of_add_eq_zero_left hi⟩)
  obtain ⟨hCT_tri, hCT_diag⟩ := shiftedCayley_isUpperTriangular_and_diag hT' hdiag
  have hCT_conj : T.shiftedCayley α = star U * reindex e e (A.shiftedCayley α) * U := by
    rw [show T = star U * A' * U from rfl, shiftedCayley_conj_unitary hU A' α,
      shiftedCayley_reindex e A α]
  have hchar_C : (T.shiftedCayley α).charpoly = (A.shiftedCayley α).charpoly := by
    rw [hCT_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU,
      Matrix.one_mul, charpoly_reindex]
  ext z
  rw [mem_spectrum_iff_isRoot_charpoly, ← hchar_C,
    charpoly_of_isUpperTriangular (T.shiftedCayley α) hCT_tri, IsRoot.def, eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, Finset.mem_univ, true_and, sub_eq_zero, hCT_diag]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨T i i, (hspec_A (T i i)).mpr ⟨i, rfl⟩, hi.symm⟩
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨i, rfl⟩ := (hspec_A μ).mp hμ
    exact ⟨i, rfl⟩

/-- **Exact spectral radius formula (`ℝ≥0∞` supremum form)** for shifted Cayley transforms:
whenever `-α ∉ spectrum ℂ A`,
`spectralRadius ℂ (A.shiftedCayley α) = ⨆ μ ∈ spectrum ℂ A, (‖(μ - star α) / (μ + α)‖₊ : ℝ≥0∞)`. -/
theorem spectralRadius_shiftedCayley {A : Matrix n n ℂ} {α : ℂ} (hα : -α ∉ spectrum ℂ A) :
    spectralRadius ℂ (A.shiftedCayley α) =
      ⨆ μ ∈ spectrum ℂ A, (‖(μ - star α) / (μ + α)‖₊ : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital, spectrum_shiftedCayley hα]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨μ, hμ, rfl⟩ := hz
    exact le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ A) ↦ (‖(μ - star α) / (μ + α)‖₊ : ℝ≥0∞)) μ hμ
  · refine iSup₂_le fun μ hμ ↦ ?_
    exact le_iSup₂ (f := fun z (_ : z ∈ (fun x ↦ (x - star α) / (x + α)) '' spectrum ℂ A) ↦
      (‖z‖₊ : ℝ≥0∞)) ((μ - star α) / (μ + α)) ⟨μ, hμ, rfl⟩

/-- On a nonempty finite index type, when `-α ∉ spectrum ℂ A`, some eigenvalue `μ₀ ∈ spectrum ℂ A`
attains `spectralRadius ℂ (A.shiftedCayley α)`. -/
theorem exists_mem_spectrum_eq_spectralRadius_shiftedCayley [Nonempty n] {A : Matrix n n ℂ} {α : ℂ}
    (hα : -α ∉ spectrum ℂ A) :
    ∃ μ₀ ∈ spectrum ℂ A,
      (‖(μ₀ - star α) / (μ₀ + α)‖₊ : ℝ≥0∞) = spectralRadius ℂ (A.shiftedCayley α) ∧
      ∀ μ ∈ spectrum ℂ A, ‖μ - star α‖ / ‖μ + α‖ ≤ ‖μ₀ - star α‖ / ‖μ₀ + α‖ := by
  open scoped Matrix.Norms.L2Operator in
  have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := spectrum.exists_eNorm_eq_spectralRadius (A.shiftedCayley α)
  rw [spectrum_shiftedCayley hα] at hz₀_mem
  obtain ⟨μ₀, hμ₀_mem, rfl⟩ := hz₀_mem
  dsimp only at hz₀_eq
  rw [eNorm_eq_nnNorm] at hz₀_eq
  refine ⟨μ₀, hμ₀_mem, hz₀_eq, fun μ hμ ↦ ?_⟩
  have hle : (‖(μ - star α) / (μ + α)‖₊ : ℝ≥0∞) ≤
      (‖(μ₀ - star α) / (μ₀ + α)‖₊ : ℝ≥0∞) := by
    rw [hz₀_eq, spectralRadius_shiftedCayley hα]
    exact le_iSup₂ (f := fun x (_ : x ∈ spectrum ℂ A) ↦ (‖(x - star α) / (x + α)‖₊ : ℝ≥0∞))
      μ hμ
  have hnorm_le : ‖(μ - star α) / (μ + α)‖ ≤ ‖(μ₀ - star α) / (μ₀ + α)‖ := by exact_mod_cast hle
  simpa only [norm_div] using hnorm_le

/-- On a nonempty finite index type, when `-α ∉ spectrum ℂ A`,
`(spectralRadius ℂ (A.shiftedCayley α)).toReal =
sSup ((fun μ : ℂ ↦ ‖μ - star α‖ / ‖μ + α‖) '' spectrum ℂ A)`. -/
theorem toReal_spectralRadius_shiftedCayley [Nonempty n] {A : Matrix n n ℂ} {α : ℂ}
    (hα : -α ∉ spectrum ℂ A) :
    (spectralRadius ℂ (A.shiftedCayley α)).toReal =
      sSup ((fun μ : ℂ ↦ ‖μ - star α‖ / ‖μ + α‖) '' spectrum ℂ A) := by
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq, hmax⟩ := exists_mem_spectrum_eq_spectralRadius_shiftedCayley hα
  have hval : (spectralRadius ℂ (A.shiftedCayley α)).toReal = ‖μ₀ - star α‖ / ‖μ₀ + α‖ := by
    rw [← hμ₀_eq, ENNReal.coe_toReal, coe_nnNorm, norm_div]
  have hne : ((fun μ : ℂ ↦ ‖μ - star α‖ / ‖μ + α‖) '' spectrum ℂ A).Nonempty :=
    ⟨‖μ₀ - star α‖ / ‖μ₀ + α‖, μ₀, hμ₀_mem, rfl⟩
  have hbdd : BddAbove ((fun μ : ℂ ↦ ‖μ - star α‖ / ‖μ + α‖) '' spectrum ℂ A) :=
    ⟨‖μ₀ - star α‖ / ‖μ₀ + α‖, by rintro _ ⟨μ, hμ, rfl⟩; exact hmax μ hμ⟩
  rw [hval]
  refine le_antisymm (le_csSup hbdd ⟨μ₀, hμ₀_mem, rfl⟩) ?_
  exact csSup_le hne (by rintro _ ⟨μ, hμ, rfl⟩; exact hmax μ hμ)

/-- On a nonempty finite index type, `Finset.sup'` form of `(spectralRadius ℂ (A.shiftedCayley
α)).toReal` over the eigenvalue finset `A.charpoly.roots.toFinset`. -/
theorem toReal_spectralRadius_shiftedCayley_eq_sup' [Nonempty n] {A : Matrix n n ℂ} {α : ℂ}
    (hα : -α ∉ spectrum ℂ A) :
    (spectralRadius ℂ (A.shiftedCayley α)).toReal =
      A.charpoly.roots.toFinset.sup'
        (by
          have hcard : A.charpoly.roots.card = Fintype.card n := by
            rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
              charpoly_natDegree_eq_dim]
          exact Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp (hcard ▸ Fintype.card_pos)))
        (fun μ ↦ ‖μ - star α‖ / ‖μ + α‖) := by
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq, hmax⟩ := exists_mem_spectrum_eq_spectralRadius_shiftedCayley hα
  have hmem_fin (μ : ℂ) : μ ∈ A.charpoly.roots.toFinset ↔ μ ∈ spectrum ℂ A := by
    rw [Multiset.mem_toFinset, mem_roots (charpoly_monic A).ne_zero,
      mem_spectrum_iff_isRoot_charpoly]
  have hval : (spectralRadius ℂ (A.shiftedCayley α)).toReal = ‖μ₀ - star α‖ / ‖μ₀ + α‖ := by
    rw [← hμ₀_eq, ENNReal.coe_toReal, coe_nnNorm, norm_div]
  rw [hval]
  exact le_antisymm
    (Finset.le_sup' (fun μ ↦ ‖μ - star α‖ / ‖μ + α‖) ((hmem_fin μ₀).mpr hμ₀_mem))
    (Finset.sup'_le _ _ fun μ hμ ↦ hmax μ ((hmem_fin μ).mp hμ))

/-- **Scalar Möbius identity**: for all `μ, α : ℂ`,
`‖μ + α‖ ^ 2 - ‖μ - star α‖ ^ 2 = 4 * μ.re * α.re`. -/
theorem norm_add_sq_sub_norm_sub_star_sq (μ α : ℂ) :
    ‖μ + α‖ ^ 2 - ‖μ - star α‖ ^ 2 = 4 * μ.re * α.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, RCLike.star_def,
    Complex.conj_re, Complex.conj_im, sub_neg_eq_add]
  ring

private lemma norm_div_sub_star_le_one {μ α : ℂ} (hμ : μ.re ≤ 0) (hα : α.re ≤ 0) :
    ‖(μ - star α) / (μ + α)‖ ≤ 1 := by
  by_cases hsum : μ + α = 0
  · simp [hsum]
  · have hpos : 0 < ‖μ + α‖ := norm_pos_iff.mpr hsum
    have hsq : ‖μ - star α‖ ^ 2 ≤ ‖μ + α‖ ^ 2 := by
      have hid := norm_add_sq_sub_norm_sub_star_sq μ α
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hμ hα]
    have hle : ‖μ - star α‖ ≤ ‖μ + α‖ := (sq_le_sq₀ (norm_nonneg _) hpos.le).mp hsq
    rw [norm_div, div_le_one hpos]
    exact hle

private lemma norm_div_sub_star_lt_one {μ α : ℂ} (hμ : μ.re < 0) (hα : α.re < 0) :
    ‖(μ - star α) / (μ + α)‖ < 1 := by
  have hsum : μ + α ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith
  have hpos : 0 < ‖μ + α‖ := norm_pos_iff.mpr hsum
  have hsq : ‖μ - star α‖ ^ 2 < ‖μ + α‖ ^ 2 := by
    have hid := norm_add_sq_sub_norm_sub_star_sq μ α
    nlinarith [mul_pos_of_neg_of_neg hμ hα]
  have hlt : ‖μ - star α‖ < ‖μ + α‖ := (sq_lt_sq₀ (norm_nonneg _) hpos.le).mp hsq
  rw [norm_div, div_lt_one hpos]
  exact hlt

/-- **Closed left half-plane Cayley nonexpansiveness**: if every eigenvalue `μ ∈ spectrum ℂ A` has
`μ.re ≤ 0`, `α.re ≤ 0`, and `-α ∉ spectrum ℂ A`, then
`spectralRadius ℂ (A.shiftedCayley α) ≤ 1`. -/
theorem spectralRadius_shiftedCayley_le_one {A : Matrix n n ℂ} {α : ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≤ 0) (hα_re : α.re ≤ 0) (hα : -α ∉ spectrum ℂ A) :
    spectralRadius ℂ (A.shiftedCayley α) ≤ 1 := by
  rw [spectralRadius_shiftedCayley hα]
  refine iSup₂_le fun μ hμ ↦ ?_
  exact_mod_cast norm_div_sub_star_le_one (hA μ hμ) hα_re

/-- If every eigenvalue of `A` has strictly negative real part and `α.re ≤ 0`, then
`-α ∉ spectrum ℂ A`. -/
theorem notMem_spectrum_neg_of_re_lt_zero {A : Matrix n n ℂ} {α : ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (hα : α.re ≤ 0) : -α ∉ spectrum ℂ A := fun hmem ↦ by
  have hlt := hA (-α) hmem
  rw [Complex.neg_re] at hlt
  linarith

/-- **Open left half-plane (Hurwitz) Cayley strict contraction**: if every eigenvalue
`μ ∈ spectrum ℂ A` has `μ.re < 0` and `α.re < 0`, then `-α ∉ spectrum ℂ A` and
`spectralRadius ℂ (A.shiftedCayley α) < 1`. -/
theorem spectralRadius_shiftedCayley_lt_one {A : Matrix n n ℂ} {α : ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (hα : α.re < 0) :
    -α ∉ spectrum ℂ A ∧ spectralRadius ℂ (A.shiftedCayley α) < 1 := by
  have hnot : -α ∉ spectrum ℂ A := notMem_spectrum_neg_of_re_lt_zero hA hα.le
  refine ⟨hnot, ?_⟩
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · obtain ⟨μ₀, hμ₀_mem, hμ₀_eq, -⟩ := exists_mem_spectrum_eq_spectralRadius_shiftedCayley hnot
    rw [← hμ₀_eq]
    exact_mod_cast norm_div_sub_star_lt_one (hA μ₀ hμ₀_mem) hα

end SpectralMappingAndContraction

/-! ### 3. Commuting Cayley product bounds, eigenvector action, and congruence iteration -/

section CommuteSpectralRadius

variable {n : Type*} [Fintype n]

/-- **Spectral radius submultiplicativity for commuting matrices**: if `Commute X Y` in
`Matrix n n ℂ`, then `spectralRadius ℂ (X * Y) ≤ spectralRadius ℂ X * spectralRadius ℂ Y`. -/
theorem spectralRadius_mul_le_of_commute {X Y : Matrix n n ℂ} (hXY : Commute X Y) :
    spectralRadius ℂ (X * Y) ≤ spectralRadius ℂ X * spectralRadius ℂ Y := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  rw [spectrum.spectralRadius_eq_gelfandRadius X, spectrum.spectralRadius_eq_gelfandRadius Y,
    spectrum.spectralRadius_eq_gelfandRadius (X * Y),
    ← ENNReal.ofReal_mul (gelfandRadius_nonneg X)]
  exact ENNReal.ofReal_le_ofReal hXY.gelfandRadius_mul_le

end CommuteSpectralRadius

section GeneralCongruenceConvergence

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- **Pure Frobenius congruence norm bound**: in `Matrix.Norms.Frobenius`,
`‖C * U * Cᴴ‖ ≤ ‖C‖ ^ 2 * ‖U‖`. -/
theorem frobenius_norm_conj_le_sq_mul (C U : Matrix n n 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖C * U * Cᴴ‖ ≤ ‖C‖ ^ 2 * ‖U‖ := by
  open scoped Matrix.Norms.Frobenius in
  calc
    ‖C * U * Cᴴ‖ ≤ ‖C * U‖ * ‖Cᴴ‖ := frobenius_norm_mul (C * U) Cᴴ
    _ ≤ (‖C‖ * ‖U‖) * ‖C‖ := by
      rw [frobenius_norm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (frobenius_norm_mul C U) (norm_nonneg _)
    _ = ‖C‖ ^ 2 * ‖U‖ := by ring

private lemma tendsto_frobenius_norm_of_tendsto_nhds_zero
    {M : ℕ → Matrix n n 𝕜} (hM : Tendsto M atTop (nhds 0)) :
    open scoped Matrix.Norms.Frobenius in
    Tendsto (fun k ↦ ‖M k‖) atTop (nhds 0) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  have hentry (i j : n) : Tendsto (fun k ↦ ‖M k i j‖ ^ 2) atTop (nhds 0) := by
    have hij : Tendsto (fun k ↦ M k i j) atTop (nhds 0) :=
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) i)) j)
    have hnorm : Tendsto (fun k ↦ ‖M k i j‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hij
    simpa using hnorm.pow 2
  have hrow (i : n) : Tendsto (fun k ↦ ∑ j : n, ‖M k i j‖ ^ 2) atTop (nhds 0) := by
    have hgen : ∀ s : Finset n, Tendsto (fun k ↦ ∑ j ∈ s, ‖M k i j‖ ^ 2) atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hentry i a).add ih
    exact hgen Finset.univ
  have hsum : Tendsto (fun k ↦ ∑ i : n, ∑ j : n, ‖M k i j‖ ^ 2) atTop (nhds 0) := by
    have hgen : ∀ s : Finset n,
        Tendsto (fun k ↦ ∑ i ∈ s, ∑ j : n, ‖M k i j‖ ^ 2) atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hrow a).add ih
    exact hgen Finset.univ
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (∑ i : n, ∑ j : n, ‖M k i j‖ ^ 2)) atTop (nhds 0) := by
    simpa using hsum.sqrt
  refine hsqrt.congr fun k ↦ ?_
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]

private lemma tendsto_nhds_zero_of_tendsto_frobenius_norm {M : ℕ → Matrix n n 𝕜}
    (hM : Tendsto (fun k ↦ @norm (Matrix n n 𝕜) frobeniusSeminormedAddCommGroup.toNorm (M k))
      atTop (nhds 0)) :
    Tendsto M atTop (nhds 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.zero_apply]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  open scoped Matrix.Norms.Frobenius in
  exact norm_apply_le_frobenius_norm (M k) i j

/-- **General congruence convergence**: if `C k → 0` in `Matrix n n 𝕜`, then
`C k * U * (C k)ᴴ → 0` for every `U : Matrix n n 𝕜`. -/
theorem tendsto_mul_conjTranspose_atTop_nhds_zero_of_tendsto
    {C : ℕ → Matrix n n 𝕜} (hC : Tendsto C atTop (nhds 0)) (U : Matrix n n 𝕜) :
    Tendsto (fun k ↦ C k * U * (C k)ᴴ) atTop (nhds 0) := by
  have hC_frob : Tendsto
      (fun k ↦ @norm (Matrix n n 𝕜) frobeniusSeminormedAddCommGroup.toNorm (C k))
      atTop (nhds 0) :=
    tendsto_frobenius_norm_of_tendsto_nhds_zero hC
  refine tendsto_nhds_zero_of_tendsto_frobenius_norm ?_
  open scoped Matrix.Norms.Frobenius in
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hC_frob.pow 2).mul_const ‖U‖) (fun _ ↦ norm_nonneg _)
    (fun k ↦ frobenius_norm_conj_le_sq_mul (C k) U)

end GeneralCongruenceConvergence

section ProductBoundsAnnihilationCongruence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **List-product spectral radius bound** for shifted Cayley transforms:
`spectralRadius ℂ ((List.ofFn α).map (A.shiftedCayley ·)).prod ≤
((List.ofFn α).map (fun a ↦ spectralRadius ℂ (A.shiftedCayley a))).prod`. -/
theorem spectralRadius_listProd_shiftedCayley_le {m : ℕ} (A : Matrix n n ℂ) (α : Fin m → ℂ) :
    spectralRadius ℂ ((List.ofFn α).map (A.shiftedCayley ·)).prod ≤
      ((List.ofFn α).map (fun a ↦ spectralRadius ℂ (A.shiftedCayley a))).prod := by
  have hgen : ∀ (l : List ℂ),
      spectralRadius ℂ (l.map (A.shiftedCayley ·)).prod ≤
        (l.map (fun a ↦ spectralRadius ℂ (A.shiftedCayley a))).prod := by
    intro l
    induction l with
    | nil =>
      rcases isEmpty_or_nonempty n with hEmpty | hNonempty
      · simp [spectralRadius_of_subsingleton]
      · simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hcomm : Commute (A.shiftedCayley a) (l.map (A.shiftedCayley ·)).prod :=
        Commute.list_prod_right _ _ fun _ hmem ↦ by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hmem
          exact A.commute_shiftedCayley_self a b
      exact (spectralRadius_mul_le_of_commute hcomm).trans (by gcongr)
  exact hgen (List.ofFn α)

/-- **Finset-product spectral radius bound** for shifted Cayley transforms over any finite index
set `s : Finset ι`: `spectralRadius ℂ (s.noncommProd (fun i ↦ A.shiftedCayley (α i)) _) ≤
∏ i ∈ s, spectralRadius ℂ (A.shiftedCayley (α i))`. -/
theorem spectralRadius_noncommProd_shiftedCayley_le {ι : Type*} (s : Finset ι)
    (A : Matrix n n ℂ) (α : ι → ℂ) :
    spectralRadius ℂ
        (s.noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) ≤
      ∏ i ∈ s, spectralRadius ℂ (A.shiftedCayley (α i)) := by
  induction s using Finset.cons_induction_on with
  | empty =>
    rcases isEmpty_or_nonempty n with hEmpty | hNonempty
    · simp [spectralRadius_of_subsingleton]
    · have he :
          (∅ : Finset ι).noncommProd (fun i ↦ A.shiftedCayley (α i))
            (fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) = 1 :=
        Finset.noncommProd_empty _ _
      rw [he, Finset.prod_empty, spectralRadius_one]
  | cons a s ha ih =>
    have hcons :
        (Finset.cons a s ha).noncommProd (fun i ↦ A.shiftedCayley (α i))
            (fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) =
          A.shiftedCayley (α a) *
            s.noncommProd (fun i ↦ A.shiftedCayley (α i))
              (fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) :=
      Finset.noncommProd_cons s a (fun i ↦ A.shiftedCayley (α i)) ha _
    rw [hcons, Finset.prod_cons]
    have hcomm : Commute (A.shiftedCayley (α a))
        (s.noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) :=
      Finset.noncommProd_commute s _ _ _ fun i _ ↦ A.commute_shiftedCayley_self (α a) (α i)
    exact (spectralRadius_mul_le_of_commute hcomm).trans (by gcongr)

/-- **`Finset.range (k + 1)` product spectral radius bound** for shifted Cayley transforms. -/
theorem spectralRadius_range_noncommProd_shiftedCayley_le (k : ℕ) (A : Matrix n n ℂ) (α : ℕ → ℂ) :
    spectralRadius ℂ
        ((Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) ≤
      ∏ i ∈ Finset.range (k + 1), spectralRadius ℂ (A.shiftedCayley (α i)) :=
  spectralRadius_noncommProd_shiftedCayley_le (Finset.range (k + 1)) A α

/-- **Eigenvector action of `Matrix.shiftedCayley`**: if `IsUnit (A + α • 1)` and `A *ᵥ v = μ • v`,
then `(A.shiftedCayley α) *ᵥ v = ((μ - star α) / (μ + α)) • v`. -/
theorem shiftedCayley_mulVec_of_mulVec_eq_smul {A : Matrix n n ℂ} {α μ : ℂ}
    (h : IsUnit (A + α • 1)) {v : n → ℂ} (hv : A *ᵥ v = μ • v) :
    (A.shiftedCayley α) *ᵥ v = ((μ - star α) / (μ + α)) • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hμ_spec : μ ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not]
      refine exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
      rw [sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
    have hne : μ + α ≠ 0 := fun h0 ↦
      (isUnit_add_smul_one_iff A α).mp h (eq_neg_of_add_eq_zero_left h0 ▸ hμ_spec)
    have hdet : IsUnit (A + α • 1).det := (A + α • 1).isUnit_iff_isUnit_det.mp h
    have hadd_v : (A + α • 1) *ᵥ v = (μ + α) • v := by
      rw [add_mulVec, hv, smul_mulVec, one_mulVec, add_smul]
    have hinv_v : (A + α • 1)⁻¹ *ᵥ v = (μ + α)⁻¹ • v := by
      have hm := congrArg ((A + α • 1)⁻¹ *ᵥ ·) hadd_v
      rw [mulVec_mulVec, nonsing_inv_mul (A + α • 1) hdet, one_mulVec, mulVec_smul] at hm
      have hs := congrArg ((μ + α)⁻¹ • ·) hm
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hs
      exact hs.symm
    have hsub_v : (A - star α • 1) *ᵥ v = (μ - star α) • v := by
      rw [sub_mulVec, hv, smul_mulVec, one_mulVec, sub_smul]
    rw [shiftedCayley_def, ← mulVec_mulVec, hsub_v, mulVec_smul, hinv_v, smul_smul,
      div_eq_mul_inv, mul_comm]

/-- Eigenvector annihilation at the conjugate eigenvalue shift `α = star μ`: if
`IsUnit (A + star μ • 1)` and `A *ᵥ v = μ • v`, then `(A.shiftedCayley (star μ)) *ᵥ v = 0`. -/
theorem shiftedCayley_star_mulVec_eq_zero {A : Matrix n n ℂ} {μ : ℂ}
    (h : IsUnit (A + star μ • 1)) {v : n → ℂ} (hv : A *ᵥ v = μ • v) :
    (A.shiftedCayley (star μ)) *ᵥ v = 0 := by
  rw [shiftedCayley_mulVec_of_mulVec_eq_smul h hv, star_star, sub_self, zero_div, zero_smul]

/-- Eigenvector annihilation for real eigenvalues (`μ.im = 0`): if `IsUnit (A + μ • 1)`,
`μ.im = 0`, and `A *ᵥ v = μ • v`, then `(A.shiftedCayley μ) *ᵥ v = 0`. -/
theorem shiftedCayley_self_mulVec_eq_zero {A : Matrix n n ℂ} {μ : ℂ}
    (h : IsUnit (A + μ • 1)) (him : μ.im = 0) {v : n → ℂ} (hv : A *ᵥ v = μ • v) :
    (A.shiftedCayley μ) *ᵥ v = 0 := by
  have hstar : star μ = μ := Complex.ext rfl (by simp [him])
  rw [shiftedCayley_mulVec_of_mulVec_eq_smul h hv, hstar, sub_self, zero_div, zero_smul]

/-- **Complete-spectrum shifted Cayley product nilpotency**: if `∀ i ∈ s, -α i ∉ spectrum ℂ A`
and every eigenvalue `μ ∈ spectrum ℂ A` is matched by some `i ∈ s` with `α i = star μ`, then the
commuting product `P := s.noncommProd (fun i ↦ A.shiftedCayley (α i)) _` satisfies
`P ^ Fintype.card n = 0`. -/
theorem pow_card_noncommProd_shiftedCayley_eq_zero {ι : Type*} (s : Finset ι)
    (A : Matrix n n ℂ) (α : ι → ℂ)
    (hinv : ∀ i ∈ s, -α i ∉ spectrum ℂ A)
    (hcov : ∀ μ ∈ spectrum ℂ A, ∃ i ∈ s, α i = star μ) :
    (s.noncommProd (fun i ↦ A.shiftedCayley (α i))
      fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) ^ Fintype.card n = 0 := by
  let d := Fintype.card n
  let e : n ≃ Fin d := Fintype.equivFin n
  let A' : Matrix (Fin d) (Fin d) ℂ := reindex e e A
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  let T : Matrix (Fin d) (Fin d) ℂ := star U * A' * U
  have hT' : T.IsUpperTriangular := hT
  have hchar_T : T.charpoly = A.charpoly := by
    rw [show T = star U * A' * U from rfl, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hU, Matrix.one_mul, charpoly_reindex]
  have hT_spec (r : Fin d) : T r r ∈ spectrum ℂ A := by
    rw [mem_spectrum_iff_isRoot_charpoly, ← hchar_T, charpoly_of_isUpperTriangular T hT',
      IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have hCT (i : ι) (hi : i ∈ s) :
      (T.shiftedCayley (α i)).IsUpperTriangular ∧
        ∀ r : Fin d, (T.shiftedCayley (α i)) r r = (T r r - star (α i)) / (T r r + α i) :=
    shiftedCayley_isUpperTriangular_and_diag hT' fun r h0 ↦
      hinv i hi (eq_neg_of_add_eq_zero_left h0 ▸ hT_spec r)
  let P : Matrix n n ℂ :=
    s.noncommProd (fun i ↦ A.shiftedCayley (α i))
      fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)
  let PT : Matrix (Fin d) (Fin d) ℂ :=
    s.noncommProd (fun i ↦ T.shiftedCayley (α i))
      fun i _ j _ _ ↦ T.commute_shiftedCayley_self (α i) (α j)
  have hPT_conj : PT = star U * reindex e e P * U := by
    have hconj_map : ∀ i ∈ s,
        T.shiftedCayley (α i) = star U * reindex e e (A.shiftedCayley (α i)) * U := fun i _ ↦ by
      rw [show T = star U * A' * U from rfl, shiftedCayley_conj_unitary hU A' (α i),
        shiftedCayley_reindex e A (α i)]
    let φ : Matrix n n ℂ →* Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun M ↦ star U * reindex e e M * U
        map_one' := by
          simp [Matrix.reindex_apply, Unitary.star_mul_self_of_mem hU]
        map_mul' := fun X Y ↦ by
          have hmul : reindex e e (X * Y) = reindex e e X * reindex e e Y :=
            map_mul (reindexAlgEquiv ℂ ℂ e) X Y
          rw [hmul]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U (star U), Unitary.mul_star_self_of_mem hU, Matrix.one_mul] }
    rw [show star U * reindex e e P * U = φ P from rfl]
    have hmap : φ P = s.noncommProd (fun i ↦ φ (A.shiftedCayley (α i)))
        fun _ _ _ _ _ ↦ (A.commute_shiftedCayley_self _ _).map φ :=
      Finset.map_noncommProd s (fun i ↦ A.shiftedCayley (α i)) _ φ
    rw [hmap]
    exact Finset.noncommProd_congr rfl (fun i hi ↦ hconj_map i hi) _
  have hPT_strict : PT.IsUpperTriangular ∧ ∀ r : Fin d, PT r r = 0 := by
    have hPT_sub : ∀ (t : Finset ι) (ht : t ⊆ s),
        let Qt := t.noncommProd (fun i ↦ T.shiftedCayley (α i))
          fun i _ j _ _ ↦ T.commute_shiftedCayley_self (α i) (α j)
        Qt.IsUpperTriangular ∧
          ∀ r : Fin d, Qt r r = ∏ i ∈ t, (T r r - star (α i)) / (T r r + α i) := by
      intro t ht
      induction t using Finset.cons_induction_on with
      | empty =>
        have he :
            (∅ : Finset ι).noncommProd (fun i ↦ T.shiftedCayley (α i))
              (fun i _ j _ _ ↦ T.commute_shiftedCayley_self (α i) (α j)) = 1 :=
          Finset.noncommProd_empty _ _
        refine ⟨by rw [he]; exact blockTriangular_one, fun r ↦ by rw [he]; simp⟩
      | cons a t ha ih =>
        obtain ⟨hQt_tri, hQt_diag⟩ := ih (fun x hx ↦ ht (Finset.mem_cons_of_mem hx))
        obtain ⟨hCa_tri, hCa_diag⟩ := hCT a (ht (Finset.mem_cons_self a t))
        have hcons :
            (Finset.cons a t ha).noncommProd (fun i ↦ T.shiftedCayley (α i))
                (fun i _ j _ _ ↦ T.commute_shiftedCayley_self (α i) (α j)) =
              T.shiftedCayley (α a) *
                t.noncommProd (fun i ↦ T.shiftedCayley (α i))
                  (fun i _ j _ _ ↦ T.commute_shiftedCayley_self (α i) (α j)) :=
          Finset.noncommProd_cons t a (fun i ↦ T.shiftedCayley (α i)) ha _
        refine ⟨?_, fun r ↦ ?_⟩
        · rw [hcons]; exact hCa_tri.mul hQt_tri
        · rw [hcons, Finset.prod_cons,
            mul_apply_diag_of_isUpperTriangular hCa_tri hQt_tri r, hCa_diag r, hQt_diag r]
    obtain ⟨hPT_tri, hPT_diag⟩ := hPT_sub s Finset.Subset.rfl
    refine ⟨hPT_tri, fun r ↦ ?_⟩
    have hdiag_r : PT r r = ∏ i ∈ s, (T r r - star (α i)) / (T r r + α i) := hPT_diag r
    rw [hdiag_r]
    obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := hcov (T r r) (hT_spec r)
    refine Finset.prod_eq_zero hi₀_mem ?_
    rw [hi₀_eq, star_star, sub_self, zero_div]
  have hPT_pow : PT ^ d = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hPT_strict.1 hPT_strict.2
  have hPT_pow_conj : PT ^ d = star U * reindex e e (P ^ d) * U := by
    have hconj_pow : ∀ k : ℕ, (star U * reindex e e P * U) ^ k =
        star U * (reindex e e P) ^ k * U := fun k ↦ by
      induction k with
      | zero => simp [Unitary.star_mul_self_of_mem hU]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U (star U), Unitary.mul_star_self_of_mem hU, Matrix.one_mul]
    rw [hPT_conj, hconj_pow, ← coe_reindexAlgEquiv ℂ ℂ e, ← map_pow (reindexAlgEquiv ℂ ℂ e) P d]
  rw [hPT_pow_conj] at hPT_pow
  have hreindex_zero : reindex e e (P ^ d) = 0 := by
    calc
      reindex e e (P ^ d) = (U * star U) * reindex e e (P ^ d) * (U * star U) := by
        rw [Unitary.mul_star_self_of_mem hU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * reindex e e (P ^ d) * U) * star U := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPT_pow, Matrix.mul_zero, Matrix.zero_mul]
  exact (reindexAlgEquiv ℂ ℂ e).injective (by simpa using hreindex_zero)

/-- **Complete-spectrum shifted Cayley product annihilation (`spectralRadius = 0`)**:
if `∀ i ∈ s, -α i ∉ spectrum ℂ A` and `∀ μ ∈ spectrum ℂ A, ∃ i ∈ s, α i = star μ`, then
`spectralRadius ℂ (s.noncommProd (fun i ↦ A.shiftedCayley (α i)) _) = 0`. -/
theorem spectralRadius_noncommProd_shiftedCayley_eq_zero {ι : Type*} (s : Finset ι)
    (A : Matrix n n ℂ) (α : ι → ℂ)
    (hinv : ∀ i ∈ s, -α i ∉ spectrum ℂ A)
    (hcov : ∀ μ ∈ spectrum ℂ A, ∃ i ∈ s, α i = star μ) :
    spectralRadius ℂ
        (s.noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) = 0 := by
  let P : Matrix n n ℂ :=
    s.noncommProd (fun i ↦ A.shiftedCayley (α i))
      fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · exact spectralRadius_of_subsingleton P
  · rw [TauCeti.spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero]
    intro z hz
    have hpow_nil : P ^ Fintype.card n = 0 :=
      pow_card_noncommProd_shiftedCayley_eq_zero s A α hinv hcov
    have hz_pow : z ^ Fintype.card n ∈ spectrum ℂ (P ^ Fintype.card n) :=
      spectrum.pow_mem_pow P (Fintype.card n) hz
    rw [hpow_nil] at hz_pow
    have hzero : z ^ Fintype.card n = 0 := by
      simpa using hz_pow
    exact Set.mem_singleton_iff.mpr (eq_zero_of_pow_eq_zero hzero)

/-- Complex conjugation preserves the complex spectrum of the complexification `A₀.map
Complex.ofReal` of any real square matrix `A₀ : Matrix n n ℝ`. -/
theorem star_mem_spectrum_map_ofReal (A₀ : Matrix n n ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A₀.map Complex.ofReal)) :
    star μ ∈ spectrum ℂ (A₀.map Complex.ofReal) := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def] at hμ ⊢
  have hchar : (A₀.map Complex.ofReal).charpoly = A₀.charpoly.map Complex.ofRealHom :=
    charpoly_map A₀ Complex.ofRealHom
  rw [hchar, eval_map, eval₂_eq_sum_range] at hμ ⊢
  have hconj := congrArg (starRingEnd ℂ) hμ
  simpa [RCLike.star_def, map_sum, map_mul, map_pow] using hconj

/-- **Real-matrix complete-spectrum annihilation**: for `A₀ : Matrix n n ℝ`, if
`∀ i ∈ s, -α i ∉ spectrum ℂ (A₀.map Complex.ofReal)` and `s` covers `spectrum ℂ (A₀.map
Complex.ofReal)` (`∀ μ ∈ spectrum ℂ (A₀.map Complex.ofReal), ∃ i ∈ s, α i = μ`), then
`spectralRadius ℂ (s.noncommProd (fun i ↦ (A₀.map Complex.ofReal).shiftedCayley (α i)) _) = 0`. -/
theorem spectralRadius_noncommProd_shiftedCayley_map_ofReal_eq_zero {ι : Type*} (s : Finset ι)
    (A₀ : Matrix n n ℝ) (α : ι → ℂ)
    (hinv : ∀ i ∈ s, -α i ∉ spectrum ℂ (A₀.map Complex.ofReal))
    (hcov : ∀ μ ∈ spectrum ℂ (A₀.map Complex.ofReal), ∃ i ∈ s, α i = μ) :
    spectralRadius ℂ
        (s.noncommProd (fun i ↦ (A₀.map Complex.ofReal).shiftedCayley (α i))
          fun i _ j _ _ ↦ (A₀.map Complex.ofReal).commute_shiftedCayley_self (α i) (α j)) = 0 :=
  spectralRadius_noncommProd_shiftedCayley_eq_zero s (A₀.map Complex.ofReal) α hinv
    fun μ hμ ↦ hcov (star μ) (star_mem_spectrum_map_ofReal A₀ hμ)

section CongruenceAndConvergence

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_col_sq {𝕜 m p : Type*} [RCLike 𝕜] [Fintype m] [Fintype p]
    (M : Matrix m p 𝕜) :
    ‖M‖ ^ 2 = ∑ j : p, ‖WithLp.toLp 2 (fun i : m ↦ M i j)‖ ^ 2 := by
  have hsum : ‖M‖ ^ 2 = ∑ i : m, ∑ j : p, ‖M i j‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp_rw [Real.rpow_two]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

private lemma frobenius_norm_mul_le_toEuclideanCLM_mul {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix n n 𝕜) :
    ‖A * B‖ ≤ ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_col_sq, frobenius_norm_sq_eq_sum_col_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : WithLp.toLp 2 (fun i : n ↦ (A * B) i j) =
      toEuclideanCLM (n := n) (𝕜 := 𝕜) A (WithLp.toLp 2 (fun k : n ↦ B k j)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (n := n) (𝕜 := 𝕜) A).le_opNorm _) 2

private lemma frobenius_norm_mul_le_mul_toEuclideanCLM {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix n n 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) B‖ := by
  have hstar : ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) Bᴴ‖ =
      ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) B‖ := by
    rw [← star_eq_conjTranspose, map_star]
    exact ContinuousLinearMap.adjoint.norm_map _
  calc
    ‖A * B‖ = ‖Bᴴ * Aᴴ‖ := by rw [← frobenius_norm_conjTranspose, conjTranspose_mul]
    _ ≤ ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) Bᴴ‖ * ‖Aᴴ‖ :=
      frobenius_norm_mul_le_toEuclideanCLM_mul Bᴴ Aᴴ
    _ = ‖A‖ * ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) B‖ := by
      rw [hstar, frobenius_norm_conjTranspose, mul_comm]

/-- **Mixed operator–Frobenius congruence norm bound**: in `Matrix.Norms.Frobenius`,
`‖C * U * Cᴴ‖ ≤ ‖toEuclideanCLM C‖ ^ 2 * ‖U‖` (note `‖toEuclideanCLM C‖ = ‖C‖` under
`Matrix.Norms.L2Operator`). -/
theorem frobenius_norm_conj_le_opNorm_sq_mul {𝕜 : Type*} [RCLike 𝕜] (C U : Matrix n n 𝕜) :
    ‖C * U * Cᴴ‖ ≤ ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) C‖ ^ 2 * ‖U‖ := by
  have hstar : ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) Cᴴ‖ =
      ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) C‖ := by
    rw [← star_eq_conjTranspose, map_star]
    exact ContinuousLinearMap.adjoint.norm_map _
  calc
    ‖C * U * Cᴴ‖ ≤ ‖C * U‖ * ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) Cᴴ‖ :=
      frobenius_norm_mul_le_mul_toEuclideanCLM (C * U) Cᴴ
    _ ≤ (‖toEuclideanCLM (n := n) (𝕜 := 𝕜) C‖ * ‖U‖) * ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) C‖ := by
      rw [hstar]
      exact mul_le_mul_of_nonneg_right
        (frobenius_norm_mul_le_toEuclideanCLM_mul C U) (norm_nonneg _)
    _ = ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) C‖ ^ 2 * ‖U‖ := by ring

end CongruenceAndConvergence

/-- **Cayley product congruence convergence**: if the cumulative shifted Cayley products
`k ↦ (Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i)) _` tend to `0`, then
conjugating any matrix `U` by them also tends to `0`. -/
theorem tendsto_noncommProd_shiftedCayley_mul_conjTranspose_atTop_nhds_zero
    (A U : Matrix n n ℂ) (α : ℕ → ℂ)
    (hC : Tendsto
      (fun k ↦ (Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
        fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j))
      atTop (nhds 0)) :
    Tendsto
      (fun k ↦
        ((Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) *
        U *
        ((Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j))ᴴ)
      atTop (nhds 0) :=
  tendsto_mul_conjTranspose_atTop_nhds_zero_of_tendsto hC U

/-- **Constant-shift Hurwitz congruence convergence**: if `∀ μ ∈ spectrum ℂ A, μ.re < 0` and
`α.re < 0`, then `(A.shiftedCayley α) ^ (k + 1) * U * ((A.shiftedCayley α) ^ (k + 1))ᴴ → 0`
as `k → ∞` for every `U : Matrix n n ℂ`. -/
theorem tendsto_pow_shiftedCayley_mul_conjTranspose_atTop_nhds_zero
    {A : Matrix n n ℂ} {α : ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (hα : α.re < 0)
    (U : Matrix n n ℂ) :
    Tendsto
      (fun k : ℕ ↦ (A.shiftedCayley α) ^ (k + 1) * U * ((A.shiftedCayley α) ^ (k + 1))ᴴ)
      atTop (nhds 0) := by
  have hrho : spectralRadius ℂ (A.shiftedCayley α) < 1 :=
    (spectralRadius_shiftedCayley_lt_one hA hα).2
  have hpow : Tendsto (fun k : ℕ ↦ (A.shiftedCayley α) ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      ((tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one (A.shiftedCayley α)).mpr hrho)
  exact tendsto_mul_conjTranspose_atTop_nhds_zero_of_tendsto hpow U

/-- **Uniform-contraction Cayley product congruence convergence**: if there exists `r < 1` such
that `‖toEuclideanCLM (A.shiftedCayley (α i))‖ ≤ r` for all `i : ℕ`, then the cumulative shifted
Cayley products and their congruences converge to `0`. -/
theorem tendsto_noncommProd_shiftedCayley_mul_conjTranspose_of_opNorm_le
    (A U : Matrix n n ℂ) (α : ℕ → ℂ) {r : ℝ} (hr : r < 1)
    (hbd : ∀ i : ℕ, ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (A.shiftedCayley (α i))‖ ≤ r) :
    Tendsto
      (fun k ↦
        ((Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) *
        U *
        ((Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
          fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j))ᴴ)
      atTop (nhds 0) := by
  let C : ℕ → Matrix n n ℂ := fun k ↦
    (Finset.range (k + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
      fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)
  have hC_norm : ∀ k : ℕ, ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (C k)‖ ≤ r ^ (k + 1) := by
    have hgen : ∀ m : ℕ,
        ‖toEuclideanCLM (n := n) (𝕜 := ℂ)
          ((Finset.range m).noncommProd (fun i ↦ A.shiftedCayley (α i))
            fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j))‖ ≤
          max r 0 ^ m := by
      intro m
      induction m with
      | zero =>
        have he :
            (Finset.range 0).noncommProd (fun i ↦ A.shiftedCayley (α i))
              (fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) = 1 := by
          rw [Finset.range_zero]
          exact Finset.noncommProd_empty _ _
        rw [he, map_one, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      | succ m ih =>
        have hstep :
            (Finset.range (m + 1)).noncommProd (fun i ↦ A.shiftedCayley (α i))
                (fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) =
              A.shiftedCayley (α m) *
                (Finset.range m).noncommProd (fun i ↦ A.shiftedCayley (α i))
                  (fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)) := by
          rw [Finset.range_add_one]
          exact Finset.noncommProd_insert_of_notMem (Finset.range m) m
            (fun i ↦ A.shiftedCayley (α i)) _ Finset.notMem_range_self
        rw [hstep, map_mul, pow_succ']
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul ((hbd m).trans (le_max_left r 0)) ih (norm_nonneg _)
          (le_max_right r 0)
    intro k
    have h0 : 0 ≤ r := (norm_nonneg _).trans (hbd 0)
    simpa [max_eq_left h0] using hgen (k + 1)
  have hr_nn : 0 ≤ r := (norm_nonneg _).trans (hbd 0)
  have hr_tend : Tendsto (fun k : ℕ ↦ r ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr)
  refine tendsto_nhds_zero_of_tendsto_frobenius_norm ?_
  open scoped Matrix.Norms.Frobenius in
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hr_tend.pow 2).mul_const ‖U‖) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  open scoped Matrix.Norms.Frobenius in
  refine (frobenius_norm_conj_le_opNorm_sq_mul (C k) U).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hC_norm k) 2) (norm_nonneg _)

end ProductBoundsAnnihilationCongruence

/-! ### 4. Frobenius norm of factored matrices via thin QR -/

section ThinQRFrobenius

open scoped ComplexOrder Matrix.Norms.Frobenius

/-- **Left unitary-column invariance of the Frobenius norm** over `[RCLike 𝕜]`: if
`Q.IsUnitaryCols` (`Qᴴ * Q = 1`), then `‖Q * M‖ = ‖M‖`. -/
theorem IsUnitaryCols.frobenius_norm_mul {𝕜 n z p : Type*} [RCLike 𝕜] [Fintype n] [Fintype z]
    [Fintype p] [DecidableEq z] {Q : Matrix n z 𝕜} (hQ : Q.IsUnitaryCols)
    (M : Matrix z p 𝕜) : ‖Q * M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
    frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    hQ.conjTranspose_mul_self_mul M]

/-- **Right conjugate-transpose unitary-column invariance of the Frobenius norm** over
`[RCLike 𝕜]`: if `Q.IsUnitaryCols`, then `‖M * Qᴴ‖ = ‖M‖`. -/
theorem IsUnitaryCols.frobenius_norm_mul_conjTranspose {𝕜 n z p : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype z] [Fintype p] [DecidableEq z] {Q : Matrix n z 𝕜} (hQ : Q.IsUnitaryCols)
    (M : Matrix p z 𝕜) : ‖M * Qᴴ‖ = ‖M‖ := by
  rw [← frobenius_norm_conjTranspose (M * Qᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    hQ.frobenius_norm_mul, frobenius_norm_conjTranspose]

/-- **Frobenius congruence invariance for QR-factored factors**: if `Z = Q * R` and
`Q.IsUnitaryCols`, then for every `Y : Matrix z z 𝕜`, `‖Z * Y * Zᴴ‖ = ‖R * Y * Rᴴ‖`. -/
theorem frobenius_norm_conj_of_qr {𝕜 n z : Type*} [RCLike 𝕜] [Fintype n] [Fintype z]
    [DecidableEq z] {Z Q : Matrix n z 𝕜} {R Y : Matrix z z 𝕜} (hQ : Q.IsUnitaryCols)
    (hZ : Z = Q * R) : ‖Z * Y * Zᴴ‖ = ‖R * Y * Rᴴ‖ := by
  have hfac : Z * Y * Zᴴ = Q * (R * Y * Rᴴ) * Qᴴ := by
    rw [hZ, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfac, hQ.frobenius_norm_mul_conjTranspose, hQ.frobenius_norm_mul]

/-- **Thin QR Frobenius congruence reduction**: when `z ≤ n`, every rectangular factor
`Z : Matrix (Fin n) (Fin z) 𝕜` admits a thin QR factorization `Z = Q * R` with `Q.IsUnitaryCols`,
`R.IsUpperTriangular`, `∀ j, 0 ≤ R j j`, and `‖Z * Y * Zᴴ‖ = ‖R * Y * Rᴴ‖` for every
`Y : Matrix (Fin z) (Fin z) 𝕜`. -/
theorem exists_thin_qr_frobenius_norm_eq {𝕜 : Type*} [RCLike 𝕜] {n z : ℕ} (hzn : z ≤ n)
    (Z : Matrix (Fin n) (Fin z) 𝕜) (Y : Matrix (Fin z) (Fin z) 𝕜) :
    ∃ (Q : Matrix (Fin n) (Fin z) 𝕜) (R : Matrix (Fin z) (Fin z) 𝕜),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin z, 0 ≤ R j j) ∧ Z = Q * R ∧
      ‖Z * Y * Zᴴ‖ = ‖R * Y * Rᴴ‖ := by
  obtain ⟨Q, R, hQ, hR_tri, hR_nonneg, hZ_eq, -⟩ := exists_thin_qr_factorization hzn Z
  exact ⟨Q, R, hQ, hR_tri, hR_nonneg, hZ_eq, frobenius_norm_conj_of_qr hQ hZ_eq⟩

end ThinQRFrobenius

/-! ### 5. Concrete `Fin 2` benchmarks and sharpness witnesses -/

section FinTwoWitnesses

/-- **Positive `Fin 2` Hurwitz contraction and congruence witness**: for the non-normal upper
triangular Hurwitz matrix `A = ![![-1, 1], ![0, -2]]` and `α = -1`, `-α = 1 ∉ spectrum ℂ A`,
`spectrum ℂ (A.shiftedCayley (-1)) = {0, 1 / 3}`,
`spectralRadius ℂ (A.shiftedCayley (-1)) = 1 / 3 < 1`, and
`Tendsto (fun k ↦ (A.shiftedCayley (-1)) ^ (k + 1) * U * ((A.shiftedCayley (-1)) ^ (k + 1))ᴴ)
atTop (nhds 0)` for every `U`. -/
theorem shiftedCayley_hurwitz_contraction_fin_two (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 1], ![0, -2]];
    let α : ℂ := -1;
    -α ∉ spectrum ℂ A ∧
      spectrum ℂ (A.shiftedCayley α) = {0, (1 / 3 : ℂ)} ∧
      spectralRadius ℂ (A.shiftedCayley α) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) ∧
      spectralRadius ℂ (A.shiftedCayley α) < 1 ∧
      Tendsto (fun k : ℕ ↦ (A.shiftedCayley α) ^ (k + 1) * U * ((A.shiftedCayley α) ^ (k + 1))ᴴ)
        atTop (nhds 0) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 1], ![0, -2]]
  have htri : A.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hspec_A : spectrum ℂ A = {(-1 : ℂ), -2} := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_of_isUpperTriangular A htri, IsRoot.def,
      eval_prod, Fin.prod_univ_two]
    simp [A, add_eq_zero_iff_eq_neg]
  have hA_re : ∀ μ ∈ spectrum ℂ A, μ.re < 0 := by
    intro μ hμ
    rw [hspec_A] at hμ
    rcases hμ with rfl | rfl <;> norm_num
  have hα_re : (-1 : ℂ).re < 0 := by norm_num
  have hhurwitz := spectralRadius_shiftedCayley_lt_one hA_re hα_re
  have hspec_C : spectrum ℂ (A.shiftedCayley (-1)) = {0, (1 / 3 : ℂ)} := by
    rw [spectrum_shiftedCayley hhurwitz.1, hspec_A]
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, star_neg, star_one]
    constructor
    · rintro ⟨μ, rfl | rfl, rfl⟩
      · left; norm_num
      · right; norm_num
    · rintro (rfl | rfl)
      · exact ⟨-1, Or.inl rfl, by norm_num⟩
      · exact ⟨-2, Or.inr rfl, by norm_num⟩
  have hrho_eq : spectralRadius ℂ (A.shiftedCayley (-1)) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital, hspec_C]
    have hnorm0 : ‖(0 : ℂ)‖ₑ = 0 := by simp
    have hnorm13 : ‖(1 / 3 : ℂ)‖ₑ = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      rw [eNorm_eq_nnNorm]; congr 1; ext; norm_num
    rw [iSup_pair, hnorm0, hnorm13, zero_sup]
  exact ⟨hhurwitz.1, hspec_C, hrho_eq, hhurwitz.2,
    tendsto_pow_shiftedCayley_mul_conjTranspose_atTop_nhds_zero hA_re hα_re U⟩

/-- **Complete-spectrum annihilation witness on `Fin 2`**: for `A = diagonal ![-1, -2]` and shifts
`α = ![-1, -2]`, `-α i ∉ spectrum ℂ A` for each `i`, `((List.ofFn α).map (A.shiftedCayley ·)).prod =
0`, and `spectralRadius ℂ ((List.ofFn α).map (A.shiftedCayley ·)).prod = 0`. -/
theorem shiftedCayley_complete_annihilation_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, -2];
    let α : Fin 2 → ℂ := ![-1, -2];
    (∀ i : Fin 2, -α i ∉ spectrum ℂ A) ∧
      ((List.ofFn α).map (A.shiftedCayley ·)).prod = 0 ∧
      spectralRadius ℂ ((List.ofFn α).map (A.shiftedCayley ·)).prod = 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, -2]
  set α : Fin 2 → ℂ := ![-1, -2]
  have htri : A.IsUpperTriangular := blockTriangular_diagonal _
  have hspec_A : spectrum ℂ A = {(-1 : ℂ), -2} := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_of_isUpperTriangular A htri, IsRoot.def,
      eval_prod, Fin.prod_univ_two]
    simp [A, add_eq_zero_iff_eq_neg]
  have hinv : ∀ i : Fin 2, -α i ∉ spectrum ℂ A := by
    intro i; fin_cases i <;> simp [α, hspec_A] <;> norm_num
  have h0 : A.shiftedCayley (-1) = diagonal ![0, (1 / 3 : ℂ)] := by
    rw [shiftedCayley_diagonal _ (-1) (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1 with i
    fin_cases i <;> norm_num
  have h1 : A.shiftedCayley (-2) = diagonal ![(-1 / 3 : ℂ), 0] := by
    rw [shiftedCayley_diagonal _ (-2) (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1 with i
    fin_cases i <;> norm_num
  have hprod : ((List.ofFn α).map (A.shiftedCayley ·)).prod = 0 := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one]
    change A.shiftedCayley (-1) * A.shiftedCayley (-2) = 0
    rw [h0, h1, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨hinv, hprod, by rw [hprod, spectralRadius_zero]⟩

/-- **Imaginary-axis and pole sharpness witnesses on `Fin 2`**:
- At `A = diagonal ![Complex.I, -Complex.I]` (`μ.re = 0` on `spectrum ℂ A`) and `α = -1`,
  `spectralRadius ℂ (A.shiftedCayley (-1)) = 1` (strict contraction `< 1` fails on the imaginary
  axis).
- At `A = diagonal ![-1, -2]` and `α = 1`, `-α = -1 ∈ spectrum ℂ A` and `¬ IsUnit (A + α • 1)`. -/
theorem shiftedCayley_sharpness_fin_two :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, -Complex.I];
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, -2];
    (-(-1 : ℂ) ∉ spectrum ℂ A₁ ∧
      (∀ μ ∈ spectrum ℂ A₁, μ.re = 0) ∧
      spectralRadius ℂ (A₁.shiftedCayley (-1)) = 1 ∧
      ¬ spectralRadius ℂ (A₁.shiftedCayley (-1)) < 1) ∧
    (-(1 : ℂ) ∈ spectrum ℂ A₂ ∧ ¬ IsUnit (A₂ + (1 : ℂ) • 1)) := by
  dsimp only
  set A₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, -Complex.I]
  set A₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, -2]
  have hspec₁ : spectrum ℂ A₁ = {Complex.I, -Complex.I} := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly,
      charpoly_of_isUpperTriangular A₁ (blockTriangular_diagonal _), IsRoot.def, eval_prod,
      Fin.prod_univ_two]
    simp [A₁, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hnot₁ : -(-1 : ℂ) ∉ spectrum ℂ A₁ := by
    rw [hspec₁]
    simp [Complex.ext_iff]
  have hre₁ : ∀ μ ∈ spectrum ℂ A₁, μ.re = 0 := by
    intro μ hμ
    rw [hspec₁] at hμ
    rcases hμ with rfl | rfl <;> simp
  have hspecC₁ : spectrum ℂ (A₁.shiftedCayley (-1)) =
      {(Complex.I + 1) / (Complex.I - 1), (-Complex.I + 1) / (-Complex.I - 1)} := by
    rw [spectrum_shiftedCayley hnot₁, hspec₁]
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, star_neg, star_one,
      sub_neg_eq_add]
    constructor
    · rintro ⟨μ, rfl | rfl, rfl⟩
      · left; ring
      · right; ring
    · rintro (rfl | rfl)
      · exact ⟨Complex.I, Or.inl rfl, by ring⟩
      · exact ⟨-Complex.I, Or.inr rfl, by ring⟩
  have hnorm_i : ‖(Complex.I + 1) / (Complex.I - 1)‖ = 1 := by
    have hsq : ‖Complex.I + 1‖ ^ 2 = ‖Complex.I - 1‖ ^ 2 := by
      have hid := norm_add_sq_sub_norm_sub_star_sq Complex.I (-1)
      simp only [Complex.I_re, mul_zero, zero_mul, star_neg, star_one, sub_neg_eq_add] at hid
      rw [← sub_eq_add_neg] at hid
      linarith
    have hpos : 0 < ‖Complex.I - 1‖ := norm_pos_iff.mpr fun h0 ↦ by
      simpa using congrArg Complex.re h0
    have heq : ‖Complex.I + 1‖ = ‖Complex.I - 1‖ :=
      (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp hsq
    rw [norm_div, heq, div_self hpos.ne']
  have hnorm_negi : ‖(-Complex.I + 1) / (-Complex.I - 1)‖ = 1 := by
    have hsq : ‖-Complex.I + 1‖ ^ 2 = ‖-Complex.I - 1‖ ^ 2 := by
      have hid := norm_add_sq_sub_norm_sub_star_sq (-Complex.I) (-1)
      simp only [Complex.neg_re, Complex.I_re, neg_zero, mul_zero, zero_mul, star_neg, star_one,
        sub_neg_eq_add] at hid
      rw [← sub_eq_add_neg] at hid
      linarith
    have hpos : 0 < ‖-Complex.I - 1‖ := norm_pos_iff.mpr fun h0 ↦ by
      simpa using congrArg Complex.re h0
    have heq : ‖-Complex.I + 1‖ = ‖-Complex.I - 1‖ :=
      (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp hsq
    rw [norm_div, heq, div_self hpos.ne']
  have hrho₁ : spectralRadius ℂ (A₁.shiftedCayley (-1)) = 1 := by
    rw [spectralRadius_eq_of_unital, hspecC₁, iSup_pair]
    have h1 : ‖(Complex.I + 1) / (Complex.I - 1)‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (show ‖(Complex.I + 1) / (Complex.I - 1)‖₊ = 1 from NNReal.eq hnorm_i)
    have h2 : ‖(-Complex.I + 1) / (-Complex.I - 1)‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (show ‖(-Complex.I + 1) / (-Complex.I - 1)‖₊ = 1 from NNReal.eq hnorm_negi)
    rw [h1, h2, sup_idem]
  have hspec₂ : -(1 : ℂ) ∈ spectrum ℂ A₂ := by
    rw [mem_spectrum_iff_isRoot_charpoly,
      charpoly_of_isUpperTriangular A₂ (blockTriangular_diagonal _), IsRoot.def, eval_prod,
      Fin.prod_univ_two]
    simp [A₂]
  have hnot_unit₂ : ¬ IsUnit (A₂ + (1 : ℂ) • 1) := by
    rw [isUnit_add_smul_one_iff]
    simpa using hspec₂
  exact ⟨⟨hnot₁, hre₁, hrho₁, by rw [hrho₁]; exact lt_irrefl 1⟩, ⟨hspec₂, hnot_unit₂⟩⟩

end FinTwoWitnesses

end Matrix
