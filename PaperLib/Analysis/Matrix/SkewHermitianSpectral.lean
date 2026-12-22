module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Spectral Theory of Skew-Hermitian Shifts, Trace-Rayleigh Bounds, and Orthogonal Completion

For finite Hermitian matrices over an `[RCLike 𝕜]` field (`ℝ` or `ℂ`), this module extends
`PaperLib.Analysis.Matrix.HermitianInverse` with scalar-shift eigenvalue formulas, exact
trace-Rayleigh lower bounds and equality characterizations via the matrix square root `CFC.sqrt`,
positive-semidefinite trace-product positivity and kernel-range orthogonality, and the smallest
eigenspace `IsHermitian.minEigenspace` together with its exact dimension.

For real skew-symmetric matrices `Ω : Matrix m m ℝ` (`Ωᵀ = -Ω`), it develops the spectral theory
of the Hermitian matrix `i • Ω` and its real scalar shifts `c • 1 + i • Ω`: conjugate eigenvalue
pairing, invariance of the Euclidean operator norm under complexification, exact extreme
eigenvalues `±‖toEuclideanCLM Ω‖`, positive-(semi)definiteness criteria for `c • 1 + i • Ω`,
existence of an isotropic unit minimum eigenvector with real-orthonormal real and imaginary parts
when `2 ≤ Fintype.card m`, real orthogonal completion of an orthonormal pair of columns, and
nontrivial `Fin 2` positive and negative witnesses.

## Main declarations

- **Spectrum, scalar shifts, and smallest eigenspace**:
  `Matrix.IsHermitian.isLeast_spectrum_real_minEigenvalue`,
  `Matrix.IsHermitian.isGreatest_spectrum_real_maxEigenvalue`,
  `Matrix.IsHermitian.add_smul_one`, `Matrix.IsHermitian.smul_one_add`,
  `Matrix.IsHermitian.sub_smul_one`,
  `Matrix.IsHermitian.eigenvalues_add_smul_one`, `Matrix.IsHermitian.eigenvalues₀_sub_smul_one`,
  `Matrix.IsHermitian.eigenvalues_sub_smul_one`, `Matrix.IsHermitian.minEigenvalue_add_smul_one`,
  `Matrix.IsHermitian.minEigenvalue_smul_one_add`, `Matrix.IsHermitian.minEigenvalue_sub_smul_one`,
  `Matrix.IsHermitian.maxEigenvalue_add_smul_one`, `Matrix.IsHermitian.maxEigenvalue_sub_smul_one`,
  `Matrix.IsHermitian.posSemidef_sub_minEigenvalue_smul_one`, `Matrix.IsHermitian.minEigenspace`,
  `Matrix.IsHermitian.minEigenspace_def`, `Matrix.IsHermitian.mem_minEigenspace_iff`,
  `Matrix.IsHermitian.finrank_minEigenspace_eq_card_eigenvalues_eq`,
  `Matrix.IsHermitian.finrank_minEigenspace_pos`.
- **Trace-Rayleigh bounds and PSD trace products**:
  `Matrix.re_trace_conjTranspose_mul_self_eq_sum`,
  `Matrix.re_trace_conjTranspose_mul_self_nonneg`,
  `Matrix.re_trace_conjTranspose_mul_self_eq_zero_iff`,
  `Matrix.IsHermitian.re_trace_mul_conjTranspose_sub_minEigenvalue_eq`,
  `Matrix.IsHermitian.minEigenvalue_mul_re_trace_le_re_trace_mul_conjTranspose`,
  `Matrix.IsHermitian.re_trace_mul_conjTranspose_eq_minEigenvalue_mul_iff`,
  `Matrix.IsHermitian.re_trace_conjTranspose_mul_sub_minEigenvalue_eq`,
  `Matrix.IsHermitian.minEigenvalue_mul_re_trace_le_re_trace_conjTranspose_mul`,
  `Matrix.IsHermitian.re_trace_conjTranspose_mul_eq_minEigenvalue_mul_iff`,
  `Matrix.PosSemidef.re_trace_mul_eq_re_trace_sqrt_mul_sqrt`,
  `Matrix.PosSemidef.re_trace_mul_nonneg`, `Matrix.PosSemidef.re_trace_mul_eq_zero_iff`,
  `Matrix.PosSemidef.re_trace_mul_eq_zero_iff_range_le_ker`.
- **Skew-symmetric `Ω` and Hermitian `i • Ω`**:
  `Matrix.isHermitian_I_smul_ofReal_of_skew`,
  `Matrix.isHermitian_smul_one_add_I_smul_ofReal_of_skew`, `Matrix.map_star_I_smul_ofReal`,
  `Matrix.mulVec_comp_star_I_smul_ofReal`, `Matrix.neg_mem_spectrum_real_I_smul_ofReal_iff`,
  `Matrix.norm_toEuclideanCLM_map_ofReal`, `Matrix.norm_toEuclideanCLM_I_smul_ofReal`,
  `Matrix.minEigenvalue_I_smul_ofReal_of_skew`, `Matrix.maxEigenvalue_I_smul_ofReal_of_skew`,
  `Matrix.minEigenvalue_smul_one_add_I_smul_ofReal_of_skew`,
  `Matrix.posSemidef_smul_one_add_I_smul_ofReal_iff_of_skew`,
  `Matrix.posDef_smul_one_add_I_smul_ofReal_iff_of_skew`,
  `Matrix.exists_isotropic_minEigenvector_I_smul_ofReal_of_skew`,
  `Matrix.exists_orthogonal_with_first_two_cols`.
- **Witnesses**:
  `Matrix.exists_skew_hermitian_spectral_witness_fin_two`,
  `Matrix.exists_non_skew_non_hermitian_I_smul_fin_two`.

## References

* Jemima M. Tabeart, Sarah L. Dance, Amos S. Lawless, Nancy K. Nichols, Joanne A. Waller, *New
  bounds on the condition number of the Hessian of the preconditioned variational data
  assimilation problem*, arXiv:2010.08416 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### Hermitian Spectrum, Scalar Shifts, Trace-Rayleigh Bounds, and PSD Trace Products -/

section HermitianShiftAndTraceRayleigh

section ShiftClosure

variable {𝕜 m : Type*} [RCLike 𝕜] [DecidableEq m]

/-- Adding a real multiple of the identity preserves Hermiticity. -/
theorem IsHermitian.add_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (A + (c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian :=
  hA.add (isHermitian_one.smul (by simp [IsSelfAdjoint]))

/-- Adding a real multiple of the identity on the left preserves Hermiticity. -/
theorem IsHermitian.smul_one_add {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    ((c : 𝕜) • (1 : Matrix m m 𝕜) + A).IsHermitian :=
  (isHermitian_one.smul (by simp [IsSelfAdjoint])).add hA

/-- Subtracting a real multiple of the identity preserves Hermiticity. -/
theorem IsHermitian.sub_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (A - (c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian :=
  hA.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))

end ShiftClosure

section ShiftEigenvalues

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Adding `c • 1` shifts every matrix-indexed eigenvalue of a Hermitian matrix by `c`. -/
theorem IsHermitian.eigenvalues_add_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ)
    (i : m) : (hA.add_smul_one c).eigenvalues i = hA.eigenvalues i + c := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  have hsmul : A + (c : 𝕜) • (1 : Matrix m m 𝕜) = A + c • (1 : Matrix m m 𝕜) := by
    ext a b; simp [RCLike.real_smul_eq_coe_mul]
  have hAt : (A + c • (1 : Matrix m m 𝕜)).IsHermitian := hsmul ▸ hA.add_smul_one c
  rw [← Equiv.apply_symm_apply e i, (hA.add_smul_one c).eigenvalues_apply_equivOfCardEq,
    hA.eigenvalues_apply_equivOfCardEq, (hA.add_smul_one c).eigenvalues₀_congr hsmul hAt,
    congrFun (hA.eigenvalues₀_add_smul_one c hAt) (e.symm i), Pi.add_apply]

/-- Subtracting `c • 1` shifts every decreasing eigenvalue of a Hermitian matrix by `-c`. -/
theorem IsHermitian.eigenvalues₀_sub_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ)
    (i : Fin (Fintype.card m)) :
    (hA.sub_smul_one c).eigenvalues₀ i = hA.eigenvalues₀ i - c := by
  have hsub : A - (c : 𝕜) • (1 : Matrix m m 𝕜) = A + (-c) • (1 : Matrix m m 𝕜) := by
    ext a b; simp [sub_eq_add_neg, RCLike.real_smul_eq_coe_mul]
  have hAt : (A + (-c) • (1 : Matrix m m 𝕜)).IsHermitian := hsub ▸ hA.sub_smul_one c
  rw [(hA.sub_smul_one c).eigenvalues₀_congr hsub hAt,
    congrFun (hA.eigenvalues₀_add_smul_one (-c) hAt) i, Pi.add_apply, ← sub_eq_add_neg]

/-- Subtracting `c • 1` shifts every matrix-indexed eigenvalue of a Hermitian matrix by `-c`. -/
theorem IsHermitian.eigenvalues_sub_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ)
    (i : m) : (hA.sub_smul_one c).eigenvalues i = hA.eigenvalues i - c := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  rw [← Equiv.apply_symm_apply e i, (hA.sub_smul_one c).eigenvalues_apply_equivOfCardEq,
    hA.eigenvalues_apply_equivOfCardEq, hA.eigenvalues₀_sub_smul_one c]

variable [Nonempty m]

/-- On a nonempty finite index type, `hA.minEigenvalue` is the least element of `spectrum ℝ A`. -/
theorem IsHermitian.isLeast_spectrum_real_minEigenvalue {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    IsLeast (spectrum ℝ A) hA.minEigenvalue := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact hA.isLeast_range_eigenvalues_minEigenvalue

/-- On a nonempty finite index type, `hA.maxEigenvalue` is the greatest element of
`spectrum ℝ A`. -/
theorem IsHermitian.isGreatest_spectrum_real_maxEigenvalue {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : IsGreatest (spectrum ℝ A) hA.maxEigenvalue := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact hA.isGreatest_range_eigenvalues_maxEigenvalue

/-- Shifting a Hermitian matrix by `c • 1` shifts `minEigenvalue` by `c`. -/
theorem IsHermitian.minEigenvalue_add_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (hA.add_smul_one c).minEigenvalue = hA.minEigenvalue + c := by
  have hsmul : A + (c : 𝕜) • (1 : Matrix m m 𝕜) = A + c • (1 : Matrix m m 𝕜) := by
    ext a b; simp [RCLike.real_smul_eq_coe_mul]
  have hAt : (A + c • (1 : Matrix m m 𝕜)).IsHermitian := hsmul ▸ hA.add_smul_one c
  rw [minEigenvalue_eq_eigenvalues₀_last, minEigenvalue_eq_eigenvalues₀_last,
    (hA.add_smul_one c).eigenvalues₀_congr hsmul hAt,
    congrFun (hA.eigenvalues₀_add_smul_one c hAt) _, Pi.add_apply]

/-- Shifting a Hermitian matrix by `c • 1` on the left shifts `minEigenvalue` by `c`. -/
theorem IsHermitian.minEigenvalue_smul_one_add {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (hA.smul_one_add c).minEigenvalue = c + hA.minEigenvalue := by
  rw [(hA.smul_one_add c).minEigenvalue_congr (add_comm _ _) (hA.add_smul_one c),
    hA.minEigenvalue_add_smul_one, add_comm]

/-- Subtracting `c • 1` from a Hermitian matrix shifts `minEigenvalue` by `-c`. -/
theorem IsHermitian.minEigenvalue_sub_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (hA.sub_smul_one c).minEigenvalue = hA.minEigenvalue - c := by
  rw [minEigenvalue_eq_eigenvalues₀_last, minEigenvalue_eq_eigenvalues₀_last,
    hA.eigenvalues₀_sub_smul_one]

/-- Shifting a Hermitian matrix by `c • 1` shifts `maxEigenvalue` by `c`. -/
theorem IsHermitian.maxEigenvalue_add_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (hA.add_smul_one c).maxEigenvalue = hA.maxEigenvalue + c := by
  have hsmul : A + (c : 𝕜) • (1 : Matrix m m 𝕜) = A + c • (1 : Matrix m m 𝕜) := by
    ext a b; simp [RCLike.real_smul_eq_coe_mul]
  have hAt : (A + c • (1 : Matrix m m 𝕜)).IsHermitian := hsmul ▸ hA.add_smul_one c
  rw [maxEigenvalue_def, maxEigenvalue_def,
    (hA.add_smul_one c).eigenvalues₀_congr hsmul hAt,
    congrFun (hA.eigenvalues₀_add_smul_one c hAt) _, Pi.add_apply]

/-- Subtracting `c • 1` from a Hermitian matrix shifts `maxEigenvalue` by `-c`. -/
theorem IsHermitian.maxEigenvalue_sub_smul_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (hA.sub_smul_one c).maxEigenvalue = hA.maxEigenvalue - c := by
  rw [maxEigenvalue_def, maxEigenvalue_def, hA.eigenvalues₀_sub_smul_one]

/-- Subtracting `hA.minEigenvalue • 1` from a Hermitian matrix yields a positive-semidefinite
matrix. -/
theorem IsHermitian.posSemidef_sub_minEigenvalue_smul_one {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : (A - (hA.minEigenvalue : 𝕜) • (1 : Matrix m m 𝕜)).PosSemidef :=
  (hA.sub_smul_one hA.minEigenvalue).posSemidef_iff_minEigenvalue_nonneg.mpr
    (by rw [hA.minEigenvalue_sub_smul_one, sub_self])

end ShiftEigenvalues

section GramTrace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The real part of the Gram trace `(Mᴴ * M).trace` equals the sum of squared entry norms. -/
theorem re_trace_conjTranspose_mul_self_eq_sum (M : Matrix n m 𝕜) :
    RCLike.re (Mᴴ * M).trace = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  calc RCLike.re (Mᴴ * M).trace = RCLike.re ⟪M, M⟫_𝕜 := by
        rw [frobenius_inner_eq_trace_conjTranspose_mul]
    _ = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
        simp only [frobenius_inner_def, map_sum, inner_self_eq_norm_sq]

/-- The real part of the Gram trace `(Mᴴ * M).trace` is nonnegative. -/
theorem re_trace_conjTranspose_mul_self_nonneg (M : Matrix n m 𝕜) :
    0 ≤ RCLike.re (Mᴴ * M).trace := by
  rw [re_trace_conjTranspose_mul_self_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The real part of `(Mᴴ * M).trace` vanishes iff `M = 0`. -/
theorem re_trace_conjTranspose_mul_self_eq_zero_iff (M : Matrix n m 𝕜) :
    RCLike.re (Mᴴ * M).trace = 0 ↔ M = 0 := by
  rw [re_trace_conjTranspose_mul_self_eq_sum]
  constructor
  · intro h
    ext i j
    have hi : ∑ j', ‖M i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
    have hij : ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp

/-- Local continuous functional calculus instance for finite matrices without `[DecidableEq]`. -/
local instance instSkewHermitianNonUnitalCFCMatrix {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m 𝕜) IsSelfAdjoint := by
  classical
  infer_instance

private lemma isHermitian_cfc_sqrt {A : Matrix m m 𝕜} : (CFC.sqrt A).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

/-- Exact square-root identity for the right-sided Hermitian trace-Rayleigh excess
`re Tr(Z A Zᴴ) - λ_min(A) re Tr(Zᴴ Z)`. -/
theorem IsHermitian.re_trace_mul_conjTranspose_sub_minEigenvalue_eq [DecidableEq m] [Nonempty m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (Z : Matrix n m 𝕜) :
    RCLike.re (Z * A * Zᴴ).trace - hA.minEigenvalue * RCLike.re (Zᴴ * Z).trace =
      RCLike.re ((Z * CFC.sqrt (A - (hA.minEigenvalue : 𝕜) • 1))ᴴ *
        (Z * CFC.sqrt (A - (hA.minEigenvalue : 𝕜) • 1))).trace := by
  set P := A - (hA.minEigenvalue : 𝕜) • (1 : Matrix m m 𝕜)
  set Q := CFC.sqrt P
  have hP : P.PosSemidef := hA.posSemidef_sub_minEigenvalue_smul_one
  have hQh : Qᴴ = Q := isHermitian_cfc_sqrt.eq
  have hQsq : Q * Q = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have htr : ((Z * Q)ᴴ * (Z * Q)).trace =
      (Z * A * Zᴴ).trace - (hA.minEigenvalue : 𝕜) * (Zᴴ * Z).trace := by
    calc ((Z * Q)ᴴ * (Z * Q)).trace
        = (Q * (Zᴴ * Z) * Q).trace := by simp only [conjTranspose_mul, hQh, Matrix.mul_assoc]
      _ = (Q * Q * (Zᴴ * Z)).trace := by rw [trace_mul_cycle, ← Matrix.mul_assoc]
      _ = (P * (Zᴴ * Z)).trace := by rw [hQsq]
      _ = (Z * P * Zᴴ).trace := by
          rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc]
      _ = (Z * A * Zᴴ).trace - (hA.minEigenvalue : 𝕜) * (Z * Zᴴ).trace := by
          simp [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            RCLike.real_smul_eq_coe_mul]
      _ = (Z * A * Zᴴ).trace - (hA.minEigenvalue : 𝕜) * (Zᴴ * Z).trace := by
          rw [trace_mul_comm Z Zᴴ]
  rw [htr, map_sub, RCLike.re_ofReal_mul]

/-- Right-sided Hermitian trace-Rayleigh lower bound:
`λ_min(A) * re Tr(Zᴴ Z) ≤ re Tr(Z A Zᴴ)`. -/
theorem IsHermitian.minEigenvalue_mul_re_trace_le_re_trace_mul_conjTranspose [DecidableEq m]
    [Nonempty m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) (Z : Matrix n m 𝕜) :
    hA.minEigenvalue * RCLike.re (Zᴴ * Z).trace ≤ RCLike.re (Z * A * Zᴴ).trace := by
  have h := hA.re_trace_mul_conjTranspose_sub_minEigenvalue_eq Z
  linarith [re_trace_conjTranspose_mul_self_nonneg
    (Z * CFC.sqrt (A - (hA.minEigenvalue : 𝕜) • 1))]

/-- Equality characterization for the right-sided Hermitian trace-Rayleigh bound:
`re Tr(Z A Zᴴ) = λ_min(A) re Tr(Zᴴ Z) ↔ Z * A = λ_min(A) • Z`. -/
theorem IsHermitian.re_trace_mul_conjTranspose_eq_minEigenvalue_mul_iff [DecidableEq m] [Nonempty m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (Z : Matrix n m 𝕜) :
    RCLike.re (Z * A * Zᴴ).trace = hA.minEigenvalue * RCLike.re (Zᴴ * Z).trace ↔
      Z * A = (hA.minEigenvalue : 𝕜) • Z := by
  set P := A - (hA.minEigenvalue : 𝕜) • (1 : Matrix m m 𝕜)
  set Q := CFC.sqrt P
  have hP : P.PosSemidef := hA.posSemidef_sub_minEigenvalue_smul_one
  have hQsq : Q * Q = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  rw [← sub_eq_zero, hA.re_trace_mul_conjTranspose_sub_minEigenvalue_eq Z,
    re_trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro hZQ
    have hZP : Z * P = 0 := by
      calc Z * P = Z * (Q * Q) := by rw [hQsq]
        _ = (Z * Q) * Q := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hZQ, Matrix.zero_mul]
    have : Z * A - (hA.minEigenvalue : 𝕜) • Z = 0 := by
      simpa [P, Matrix.mul_sub, Matrix.mul_smul] using hZP
    exact sub_eq_zero.mp this
  · intro hZA
    rw [← re_trace_conjTranspose_mul_self_eq_zero_iff,
      ← hA.re_trace_mul_conjTranspose_sub_minEigenvalue_eq Z]
    have htr : (Z * A * Zᴴ).trace = (hA.minEigenvalue : 𝕜) * (Zᴴ * Z).trace := by
      rw [hZA, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm]
    rw [htr, RCLike.re_ofReal_mul, sub_self]

/-- Exact square-root identity for the left-sided Hermitian trace-Rayleigh excess
`re Tr(Zᴴ H Z) - λ_min(H) re Tr(Zᴴ Z)`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_sub_minEigenvalue_eq [DecidableEq n] [Nonempty n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) (Z : Matrix n m 𝕜) :
    RCLike.re (Zᴴ * H * Z).trace - hH.minEigenvalue * RCLike.re (Zᴴ * Z).trace =
      RCLike.re ((CFC.sqrt (H - (hH.minEigenvalue : 𝕜) • 1) * Z)ᴴ *
        (CFC.sqrt (H - (hH.minEigenvalue : 𝕜) • 1) * Z)).trace := by
  set P := H - (hH.minEigenvalue : 𝕜) • (1 : Matrix n n 𝕜)
  set Q := CFC.sqrt P
  have hP : P.PosSemidef := hH.posSemidef_sub_minEigenvalue_smul_one
  have hQh : Qᴴ = Q := isHermitian_cfc_sqrt.eq
  have hQsq : Q * Q = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have htr : ((Q * Z)ᴴ * (Q * Z)).trace =
      (Zᴴ * H * Z).trace - (hH.minEigenvalue : 𝕜) * (Zᴴ * Z).trace := by
    calc ((Q * Z)ᴴ * (Q * Z)).trace
        = (Zᴴ * (Q * Q) * Z).trace := by simp only [conjTranspose_mul, hQh, Matrix.mul_assoc]
      _ = (Zᴴ * P * Z).trace := by rw [hQsq]
      _ = (Zᴴ * H * Z).trace - (hH.minEigenvalue : 𝕜) * (Zᴴ * Z).trace := by
          simp [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            RCLike.real_smul_eq_coe_mul]
  rw [htr, map_sub, RCLike.re_ofReal_mul]

/-- Left-sided Hermitian trace-Rayleigh lower bound:
`λ_min(H) * re Tr(Zᴴ Z) ≤ re Tr(Zᴴ H Z)`. -/
theorem IsHermitian.minEigenvalue_mul_re_trace_le_re_trace_conjTranspose_mul [DecidableEq n]
    [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) (Z : Matrix n m 𝕜) :
    hH.minEigenvalue * RCLike.re (Zᴴ * Z).trace ≤ RCLike.re (Zᴴ * H * Z).trace := by
  have h := hH.re_trace_conjTranspose_mul_sub_minEigenvalue_eq Z
  linarith [re_trace_conjTranspose_mul_self_nonneg
    (CFC.sqrt (H - (hH.minEigenvalue : 𝕜) • 1) * Z)]

/-- Equality characterization for the left-sided Hermitian trace-Rayleigh bound:
`re Tr(Zᴴ H Z) = λ_min(H) re Tr(Zᴴ Z) ↔ H * Z = λ_min(H) • Z`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_eq_minEigenvalue_mul_iff [DecidableEq n] [Nonempty n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) (Z : Matrix n m 𝕜) :
    RCLike.re (Zᴴ * H * Z).trace = hH.minEigenvalue * RCLike.re (Zᴴ * Z).trace ↔
      H * Z = (hH.minEigenvalue : 𝕜) • Z := by
  set P := H - (hH.minEigenvalue : 𝕜) • (1 : Matrix n n 𝕜)
  set Q := CFC.sqrt P
  have hP : P.PosSemidef := hH.posSemidef_sub_minEigenvalue_smul_one
  have hQsq : Q * Q = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  rw [← sub_eq_zero, hH.re_trace_conjTranspose_mul_sub_minEigenvalue_eq Z,
    re_trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro hQZ
    have hPZ : P * Z = 0 := by
      calc P * Z = (Q * Q) * Z := by rw [hQsq]
        _ = Q * (Q * Z) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hQZ, Matrix.mul_zero]
    have : H * Z - (hH.minEigenvalue : 𝕜) • Z = 0 := by
      simpa [P, Matrix.sub_mul, Matrix.smul_mul] using hPZ
    exact sub_eq_zero.mp this
  · intro hHZ
    rw [← re_trace_conjTranspose_mul_self_eq_zero_iff,
      ← hH.re_trace_conjTranspose_mul_sub_minEigenvalue_eq Z]
    have htr : (Zᴴ * H * Z).trace = (hH.minEigenvalue : 𝕜) * (Zᴴ * Z).trace := by
      rw [Matrix.mul_assoc, hHZ, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [htr, RCLike.re_ofReal_mul, sub_self]

/-- For positive-semidefinite matrices `K` and `S`, `re Tr(K S)` equals the squared Frobenius norm
`re Tr((√K √S)ᴴ (√K √S))`. -/
theorem PosSemidef.re_trace_mul_eq_re_trace_sqrt_mul_sqrt {K S : Matrix m m 𝕜}
    (hK : K.PosSemidef) (hS : S.PosSemidef) :
    RCLike.re (K * S).trace =
      RCLike.re ((CFC.sqrt K * CFC.sqrt S)ᴴ * (CFC.sqrt K * CFC.sqrt S)).trace := by
  classical
  have hKh : (CFC.sqrt K)ᴴ = CFC.sqrt K := isHermitian_cfc_sqrt.eq
  have hSh : (CFC.sqrt S)ᴴ = CFC.sqrt S := isHermitian_cfc_sqrt.eq
  have hKsq : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have htr : ((CFC.sqrt K * CFC.sqrt S)ᴴ * (CFC.sqrt K * CFC.sqrt S)).trace = (K * S).trace := by
    calc ((CFC.sqrt K * CFC.sqrt S)ᴴ * (CFC.sqrt K * CFC.sqrt S)).trace
        = (CFC.sqrt S * (CFC.sqrt K * CFC.sqrt K) * CFC.sqrt S).trace := by
            simp only [conjTranspose_mul, hKh, hSh, Matrix.mul_assoc]
      _ = (CFC.sqrt S * K * CFC.sqrt S).trace := by rw [hKsq]
      _ = (K * S).trace := hS.trace_sqrt_mul_mul_sqrt K
  rw [htr]

/-- The real part of the trace of the product of two positive-semidefinite matrices is
nonnegative. -/
theorem PosSemidef.re_trace_mul_nonneg {K S : Matrix m m 𝕜}
    (hK : K.PosSemidef) (hS : S.PosSemidef) : 0 ≤ RCLike.re (K * S).trace := by
  rw [hK.re_trace_mul_eq_re_trace_sqrt_mul_sqrt hS]
  exact re_trace_conjTranspose_mul_self_nonneg _

/-- For positive-semidefinite matrices `K` and `S`, `re Tr(K S) = 0 ↔ K * S = 0`. -/
theorem PosSemidef.re_trace_mul_eq_zero_iff {K S : Matrix m m 𝕜}
    (hK : K.PosSemidef) (hS : S.PosSemidef) : RCLike.re (K * S).trace = 0 ↔ K * S = 0 := by
  classical
  rw [hK.re_trace_mul_eq_re_trace_sqrt_mul_sqrt hS, re_trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    calc K * S = (CFC.sqrt K * CFC.sqrt K) * (CFC.sqrt S * CFC.sqrt S) := by
          rw [CFC.sqrt_mul_sqrt_self K hK.nonneg, CFC.sqrt_mul_sqrt_self S hS.nonneg]
      _ = CFC.sqrt K * (CFC.sqrt K * CFC.sqrt S) * CFC.sqrt S := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · intro hKS
    rw [← re_trace_conjTranspose_mul_self_eq_zero_iff,
      ← hK.re_trace_mul_eq_re_trace_sqrt_mul_sqrt hS, hKS, trace_zero, map_zero]

/-- For positive-semidefinite matrices `K` and `S`, `re Tr(K S) = 0` iff
`range S.mulVecLin ≤ ker K.mulVecLin`. -/
theorem PosSemidef.re_trace_mul_eq_zero_iff_range_le_ker {K S : Matrix m m 𝕜}
    (hK : K.PosSemidef) (hS : S.PosSemidef) :
    RCLike.re (K * S).trace = 0 ↔ LinearMap.range S.mulVecLin ≤ LinearMap.ker K.mulVecLin := by
  rw [hK.re_trace_mul_eq_zero_iff hS, mul_eq_zero_iff_range_mulVecLin_le_ker]

end GramTrace

end HermitianShiftAndTraceRayleigh

/-! ### Smallest Eigenspace of a Hermitian Matrix -/

section MinEigenspace

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Nonempty m]

/-- The smallest eigenspace `ker (H - λ_min(H) • 1)` of a Hermitian matrix on a nonempty finite
index type. -/
noncomputable def IsHermitian.minEigenspace {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    Submodule 𝕜 (m → 𝕜) :=
  LinearMap.ker (H - (hH.minEigenvalue : 𝕜) • (1 : Matrix m m 𝕜)).mulVecLin

/-- Unfolding lemma for `IsHermitian.minEigenspace`. -/
theorem IsHermitian.minEigenspace_def {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    hH.minEigenspace = LinearMap.ker (H - (hH.minEigenvalue : 𝕜) • (1 : Matrix m m 𝕜)).mulVecLin :=
  by rfl

/-- Membership in `hH.minEigenspace` is equivalent to `H *ᵥ v = λ_min(H) • v`. -/
@[simp, grind =]
theorem IsHermitian.mem_minEigenspace_iff {H : Matrix m m 𝕜} (hH : H.IsHermitian) (v : m → 𝕜) :
    v ∈ hH.minEigenspace ↔ H *ᵥ v = (hH.minEigenvalue : 𝕜) • v := by
  simp only [minEigenspace_def, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec,
    one_mulVec, sub_eq_zero]

/-- The dimension of `hH.minEigenspace` equals the multiplicity of `hH.minEigenvalue` among the
eigenvalues of `H`. -/
theorem IsHermitian.finrank_minEigenspace_eq_card_eigenvalues_eq {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) :
    Module.finrank 𝕜 hH.minEigenspace =
      (Finset.univ.filter fun i : m ↦ hH.eigenvalues i = hH.minEigenvalue).card := by
  set P := H - (hH.minEigenvalue : 𝕜) • (1 : Matrix m m 𝕜)
  have hP : P.IsHermitian := hH.sub_smul_one hH.minEigenvalue
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi] at hrn
  have hrank : Module.finrank 𝕜 (LinearMap.range P.mulVecLin) =
      (Finset.univ.filter fun i : m ↦ hH.eigenvalues i ≠ hH.minEigenvalue).card := by
    rw [Matrix.finrank_range_mulVecLin, hP.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    congr 1
    ext i
    have hi : hP.eigenvalues i = hH.eigenvalues i - hH.minEigenvalue :=
      hH.eigenvalues_sub_smul_one hH.minEigenvalue i
    simp [hi, sub_eq_zero]
  have hsplit : (Finset.univ.filter fun i : m ↦ hH.eigenvalues i = hH.minEigenvalue).card +
      (Finset.univ.filter fun i : m ↦ hH.eigenvalues i ≠ hH.minEigenvalue).card =
      Fintype.card m := by
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset m))
        (p := fun i : m ↦ hH.eigenvalues i = hH.minEigenvalue)
  rw [hrank] at hrn
  rw [minEigenspace_def]
  change Module.finrank 𝕜 (LinearMap.ker P.mulVecLin) = _
  omega

/-- On a nonempty finite index type, the smallest eigenspace of a Hermitian matrix has positive
dimension. -/
theorem IsHermitian.finrank_minEigenspace_pos {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    0 < Module.finrank 𝕜 hH.minEigenspace := by
  rw [hH.finrank_minEigenspace_eq_card_eigenvalues_eq, Finset.card_pos]
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

end MinEigenspace

/-! ### Real Skew-Symmetric Matrices `Ω` and Hermitian `i • Ω` -/

section SkewHermitianSpectral

variable {m n : Type*}

/-- If `Ω : Matrix m m ℝ` is skew-symmetric (`Ωᵀ = -Ω`), then `Complex.I • Ω.map Complex.ofReal`
is Hermitian. -/
theorem isHermitian_I_smul_ofReal_of_skew {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    (Complex.I • Ω.map Complex.ofReal).IsHermitian := by
  rw [IsHermitian]
  ext i j
  have hij : Ω j i = -Ω i j := congrFun (congrFun hΩ i) j
  simp [conjTranspose_apply, hij]

/-- If `Ω : Matrix m m ℝ` is skew-symmetric (`Ωᵀ = -Ω`) and `c : ℝ`, then
`(c : ℂ) • 1 + Complex.I • Ω.map Complex.ofReal` is Hermitian. -/
theorem isHermitian_smul_one_add_I_smul_ofReal_of_skew [DecidableEq m] (c : ℝ)
    {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    ((c : ℂ) • (1 : Matrix m m ℂ) + Complex.I • Ω.map Complex.ofReal).IsHermitian :=
  (isHermitian_I_smul_ofReal_of_skew hΩ).smul_one_add c

/-- Entrywise complex conjugation negates `Complex.I • Ω.map Complex.ofReal` for any real
matrix `Ω`. -/
theorem map_star_I_smul_ofReal (Ω : Matrix m n ℝ) :
    (Complex.I • Ω.map Complex.ofReal).map star = -(Complex.I • Ω.map Complex.ofReal) := by
  ext i j
  simp

/-- Complex conjugation pairs eigenvectors of `Complex.I • Ω.map Complex.ofReal` with negated real
eigenvalues. -/
theorem mulVec_comp_star_I_smul_ofReal [Fintype m] (Ω : Matrix m m ℝ) {v : m → ℂ} {μ : ℝ}
    (hv : (Complex.I • Ω.map Complex.ofReal) *ᵥ v = (μ : ℂ) • v) :
    (Complex.I • Ω.map Complex.ofReal) *ᵥ (star ∘ v) = ((-μ : ℝ) : ℂ) • (star ∘ v) := by
  ext i
  have hi := congrArg star (congrFun hv i)
  have hlhs : star (((Complex.I • Ω.map Complex.ofReal) *ᵥ v) i) =
      -((Complex.I • Ω.map Complex.ofReal) *ᵥ (star ∘ v)) i := by
    simp only [mulVec, dotProduct, star_sum, star_mul', Function.comp_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.star_def, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hrhs : star (((μ : ℂ) • v) i) = (μ : ℂ) * star (v i) := by
    simp
  rw [hlhs, hrhs] at hi
  have hneg : ((Complex.I • Ω.map Complex.ofReal) *ᵥ (star ∘ v)) i = -((μ : ℂ) * star (v i)) :=
    neg_eq_iff_eq_neg.mp hi
  simpa [Function.comp_apply, Complex.ofReal_neg, neg_mul] using hneg

/-- The real spectrum of `Complex.I • Ω.map Complex.ofReal` for skew-symmetric `Ω` is symmetric
about `0`. -/
theorem neg_mem_spectrum_real_I_smul_ofReal_iff [Fintype m] [DecidableEq m]
    {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) (μ : ℝ) :
    -μ ∈ spectrum ℝ (Complex.I • Ω.map Complex.ofReal) ↔
      μ ∈ spectrum ℝ (Complex.I • Ω.map Complex.ofReal) := by
  set M : Matrix m m ℂ := Complex.I • Ω.map Complex.ofReal
  have hM : M.IsHermitian := isHermitian_I_smul_ofReal_of_skew hΩ
  have hfwd : ∀ t : ℝ, t ∈ spectrum ℝ M → -t ∈ spectrum ℝ M := fun t ht ↦ by
    obtain ⟨k, hk⟩ := hM.spectrum_real_eq_range_eigenvalues ▸ ht
    set v : m → ℂ := (hM.eigenvectorBasis k).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := hM.eigenvectorBasis.norm_eq_one k
      rw [show hM.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
      exact zero_ne_one h1
    have hv_eig : M *ᵥ v = (t : ℂ) • v := by
      have h := hM.mulVec_eigenvectorBasis k
      rw [hk, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
      exact h
    have hstar_eig : M *ᵥ (star ∘ v) = ((-t : ℝ) : ℂ) • (star ∘ v) :=
      mulVec_comp_star_I_smul_ofReal Ω hv_eig
    have hstar_ne : (star ∘ v : m → ℂ) ≠ 0 := fun h0 ↦ hv_ne <| by
      ext i
      have hi := congrFun h0 i
      simpa using hi
    rw [spectrum.mem_iff]
    intro hunit
    have hmul : (algebraMap ℝ (Matrix m m ℂ) (-t) - M) *ᵥ (star ∘ v) = 0 := by
      rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ),
        smul_mulVec, one_mulVec, hstar_eig]
      exact sub_self _
    obtain ⟨B, hB⟩ := hunit
    have hBinv : (↑B⁻¹ : Matrix m m ℂ) * (algebraMap ℝ (Matrix m m ℂ) (-t) - M) = 1 := by
      rw [← hB]
      exact B.inv_mul
    have hzero : star ∘ v = 0 := by
      calc star ∘ v = 1 *ᵥ (star ∘ v) := (one_mulVec _).symm
        _ = ((↑B⁻¹ : Matrix m m ℂ) * (algebraMap ℝ (Matrix m m ℂ) (-t) - M)) *ᵥ (star ∘ v) := by
            rw [hBinv]
        _ = (↑B⁻¹ : Matrix m m ℂ) *ᵥ ((algebraMap ℝ (Matrix m m ℂ) (-t) - M) *ᵥ (star ∘ v)) := by
            rw [mulVec_mulVec]
        _ = 0 := by rw [hmul, mulVec_zero]
    exact hstar_ne hzero
  exact ⟨fun h ↦ neg_neg μ ▸ hfwd (-μ) h, hfwd μ⟩

/-- Complexifying a real square matrix preserves its Euclidean operator norm. -/
theorem norm_toEuclideanCLM_map_ofReal [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    let x : EuclideanSpace ℝ m := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
    let y : EuclideanSpace ℝ m := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [x, y, Real.norm_eq_abs, sq]
    have hAz : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((A.map Complex.ofReal *ᵥ z.ofLp) i).re = (A *ᵥ x.ofLp) i := by
        simp [x, mulVec, dotProduct]
      have him : ((A.map Complex.ofReal *ᵥ z.ofLp) i).im = (A *ᵥ y.ofLp) i := by
        simp [y, mulVec, dotProduct]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Matrix.toEuclideanCLM_apply, Real.norm_eq_abs, sq, hre, him]
    have hx := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
    have hy := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm y
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z‖ ^ 2 ≤
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖z‖) ^ 2 := by
      rw [hAz, mul_pow, hz, mul_add]
      exact add_le_add
        (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
        (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy 2)
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let z : EuclideanSpace ℂ m := WithLp.toLp 2 fun j ↦ (x.ofLp j : ℂ)
    have hzn : ‖z‖ = ‖x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [z]
    have hAzn : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (A.map Complex.ofReal *ᵥ z.ofLp) i = ((A *ᵥ x.ofLp) i : ℂ) := by
        simp [z, mulVec, dotProduct]
      simp [Matrix.toEuclideanCLM_apply, hi]
    rw [← hAzn, ← hzn]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal)).le_opNorm z

/-- Multiplying a complexified real square matrix by `Complex.I` preserves its Euclidean operator
norm. -/
theorem norm_toEuclideanCLM_I_smul_ofReal [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • A.map Complex.ofReal)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  rw [map_smul, norm_smul, Complex.norm_I, one_mul, norm_toEuclideanCLM_map_ofReal]

private lemma maxEigenvalue_eq_neg_minEigenvalue_I_smul_ofReal_of_skew [Fintype m] [DecidableEq m]
    [Nonempty m] {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    (isHermitian_I_smul_ofReal_of_skew hΩ).maxEigenvalue =
      -(isHermitian_I_smul_ofReal_of_skew hΩ).minEigenvalue := by
  have hM := isHermitian_I_smul_ofReal_of_skew hΩ
  have h1 : hM.minEigenvalue ≤ -hM.maxEigenvalue :=
    hM.isLeast_spectrum_real_minEigenvalue.2
      ((neg_mem_spectrum_real_I_smul_ofReal_iff hΩ hM.maxEigenvalue).mpr
        hM.isGreatest_spectrum_real_maxEigenvalue.1)
  have h2 : -hM.minEigenvalue ≤ hM.maxEigenvalue :=
    hM.isGreatest_spectrum_real_maxEigenvalue.2
      ((neg_mem_spectrum_real_I_smul_ofReal_iff hΩ hM.minEigenvalue).mpr
        hM.isLeast_spectrum_real_minEigenvalue.1)
  linarith

/-- For a real skew-symmetric matrix `Ω` on a nonempty finite index type, the smallest eigenvalue
of `Complex.I • Ω.map Complex.ofReal` equals `-‖toEuclideanCLM Ω‖`. -/
theorem minEigenvalue_I_smul_ofReal_of_skew [Fintype m] [DecidableEq m] [Nonempty m]
    {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    (isHermitian_I_smul_ofReal_of_skew hΩ).minEigenvalue =
      -‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hM := isHermitian_I_smul_ofReal_of_skew hΩ
  have hsymm := maxEigenvalue_eq_neg_minEigenvalue_I_smul_ofReal_of_skew hΩ
  have hmin_nonpos : hM.minEigenvalue ≤ 0 := by linarith [hM.minEigenvalue_le_maxEigenvalue]
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ = -hM.minEigenvalue := by
    rw [← norm_toEuclideanCLM_I_smul_ofReal Ω, Matrix.l2_opNorm_toEuclideanCLM,
      hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hsymm, abs_neg,
      max_self, abs_of_nonpos hmin_nonpos]
  linarith

/-- For a real skew-symmetric matrix `Ω` on a nonempty finite index type, the largest eigenvalue
of `Complex.I • Ω.map Complex.ofReal` equals `‖toEuclideanCLM Ω‖`. -/
theorem maxEigenvalue_I_smul_ofReal_of_skew [Fintype m] [DecidableEq m] [Nonempty m]
    {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    (isHermitian_I_smul_ofReal_of_skew hΩ).maxEigenvalue =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_I_smul_ofReal_of_skew hΩ,
    minEigenvalue_I_smul_ofReal_of_skew hΩ, neg_neg]

/-- For skew-symmetric `Ω` and `c : ℝ`, the smallest eigenvalue of
`(c : ℂ) • 1 + Complex.I • Ω.map Complex.ofReal` equals `c - ‖toEuclideanCLM Ω‖`. -/
theorem minEigenvalue_smul_one_add_I_smul_ofReal_of_skew [Fintype m] [DecidableEq m] [Nonempty m]
    (c : ℝ) {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    (isHermitian_smul_one_add_I_smul_ofReal_of_skew c hΩ).minEigenvalue =
      c - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ := by
  rw [(isHermitian_I_smul_ofReal_of_skew hΩ).minEigenvalue_smul_one_add c,
    minEigenvalue_I_smul_ofReal_of_skew hΩ, sub_eq_add_neg]

/-- For skew-symmetric `Ω` on a nonempty finite index type and `c : ℝ`,
`(c : ℂ) • 1 + Complex.I • Ω.map Complex.ofReal` is positive semidefinite iff
`‖toEuclideanCLM Ω‖ ≤ c`. -/
theorem posSemidef_smul_one_add_I_smul_ofReal_iff_of_skew [Fintype m] [DecidableEq m] [Nonempty m]
    (c : ℝ) {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    ((c : ℂ) • (1 : Matrix m m ℂ) + Complex.I • Ω.map Complex.ofReal).PosSemidef ↔
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ ≤ c := by
  rw [(isHermitian_smul_one_add_I_smul_ofReal_of_skew c hΩ).posSemidef_iff_minEigenvalue_nonneg,
    minEigenvalue_smul_one_add_I_smul_ofReal_of_skew c hΩ, sub_nonneg]

/-- For skew-symmetric `Ω` on a nonempty finite index type and `c : ℝ`,
`(c : ℂ) • 1 + Complex.I • Ω.map Complex.ofReal` is positive definite iff
`‖toEuclideanCLM Ω‖ < c`. -/
theorem posDef_smul_one_add_I_smul_ofReal_iff_of_skew [Fintype m] [DecidableEq m] [Nonempty m]
    (c : ℝ) {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    ((c : ℂ) • (1 : Matrix m m ℂ) + Complex.I • Ω.map Complex.ofReal).PosDef ↔
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ < c := by
  rw [(isHermitian_smul_one_add_I_smul_ofReal_of_skew c hΩ).posDef_iff_minEigenvalue_pos,
    minEigenvalue_smul_one_add_I_smul_ofReal_of_skew c hΩ, sub_pos]

private lemma star_dotProduct_and_dotProduct_of_orthonormal_real [Fintype m]
    {a b : m → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    let v : m → ℂ := ((Real.sqrt 2)⁻¹ : ℂ) • (fun j ↦ (a j : ℂ) + Complex.I * (b j : ℂ))
    star v ⬝ᵥ v = 1 ∧ v ⬝ᵥ v = 0 := by
  intro v
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← sq, inv_pow, hsq2]
  have hre_a : ∑ j, (a j : ℂ) * (a j : ℂ) = 1 := by exact_mod_cast ha
  have hre_b : ∑ j, (b j : ℂ) * (b j : ℂ) = 1 := by exact_mod_cast hb
  have hre_ab : ∑ j, (a j : ℂ) * (b j : ℂ) = 0 := by exact_mod_cast hab
  constructor
  · calc star v ⬝ᵥ v
        = ∑ j, ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) *
            ((a j : ℂ) * (a j : ℂ) + (b j : ℂ) * (b j : ℂ)) := by
          simp only [dotProduct, v, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            star_inv₀, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring_nf; simp only [Complex.I_sq]; ring
      _ = (2 : ℂ)⁻¹ * (∑ j, (a j : ℂ) * (a j : ℂ) + ∑ j, (b j : ℂ) * (b j : ℂ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hinv]
      _ = 1 := by rw [hre_a, hre_b]; norm_num
  · calc v ⬝ᵥ v
        = ∑ j, ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) *
            (((a j : ℂ) * (a j : ℂ) - (b j : ℂ) * (b j : ℂ)) +
              2 * Complex.I * ((a j : ℂ) * (b j : ℂ))) := by
          simp only [dotProduct, v, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring_nf; simp only [Complex.I_sq]; ring
      _ = (2 : ℂ)⁻¹ * ((∑ j, (a j : ℂ) * (a j : ℂ) - ∑ j, (b j : ℂ) * (b j : ℂ)) +
            2 * Complex.I * ∑ j, (a j : ℂ) * (b j : ℂ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hinv]
      _ = 0 := by rw [hre_a, hre_b, hre_ab]; ring

private lemma smul_dotProduct_smul_real [Fintype m] (r : ℝ) (x y : m → ℝ) :
    (r • x) ⬝ᵥ (r • y) = (r * r) * (x ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Isotropic minimum eigenvector with real-orthonormal real and imaginary parts**: for any real
skew-symmetric matrix `Ω` on a finite index type of cardinality at least `2`, there exist real
orthonormal vectors `a, b : m → ℝ` such that `v = (√2)⁻¹ • (a + i b)` is a unit isotropic
(`v ⬝ᵥ v = 0`) minimum eigenvector of `i • Ω` (and hence of every scalar shift `c • 1 + i • Ω`). -/
theorem exists_isotropic_minEigenvector_I_smul_ofReal_of_skew [Fintype m] [DecidableEq m]
    (hm : 2 ≤ Fintype.card m) {Ω : Matrix m m ℝ} (hΩ : Ωᵀ = -Ω) :
    ∃ a b : m → ℝ, a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧
      let v : m → ℂ := ((Real.sqrt 2)⁻¹ : ℂ) • (fun j ↦ (a j : ℂ) + Complex.I * (b j : ℂ))
      star v ⬝ᵥ v = 1 ∧ v ⬝ᵥ v = 0 ∧
        (Complex.I • Ω.map Complex.ofReal) *ᵥ v =
          (-(‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ : ℂ)) • v ∧
        ∀ c : ℝ, ((c : ℂ) • (1 : Matrix m m ℂ) + Complex.I • Ω.map Complex.ofReal) *ᵥ v =
          ((c - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ : ℝ) : ℂ) • v := by
  have : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  set μ : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖
  set M : Matrix m m ℂ := Complex.I • Ω.map Complex.ofReal
  have hshift : ∀ v : m → ℂ, M *ᵥ v = (-(μ : ℂ)) • v →
      ∀ c : ℝ, ((c : ℂ) • (1 : Matrix m m ℂ) + M) *ᵥ v = ((c - μ : ℝ) : ℂ) • v := by
    intro v hv c
    rw [add_mulVec, smul_mulVec, one_mulVec, hv, ← add_smul]
    push_cast
    rw [sub_eq_add_neg]
  rcases eq_or_lt_of_le (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)) with hμ0 | hμ_pos
  · have hμ0' : μ = 0 := hμ0.symm
    have hΩ0 : Ω = 0 := by
      have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) Ω = 0 := norm_eq_zero.mp hμ0'
      ext i j
      have := congrFun (congrArg WithLp.ofLp
        (ContinuousLinearMap.ext_iff.mp hclm (WithLp.toLp 2 (Pi.single j 1)))) i
      simpa [Matrix.toEuclideanCLM_apply, mulVec_single] using this
    have : Nontrivial m := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne m
    let a : m → ℝ := Pi.single i₀ 1
    let b : m → ℝ := Pi.single i₁ 1
    have ha : a ⬝ᵥ a = 1 := by simp [a, dotProduct, Pi.single_apply]
    have hb : b ⬝ᵥ b = 1 := by simp [b, dotProduct, Pi.single_apply]
    have hab : a ⬝ᵥ b = 0 := by simp [a, b, dotProduct, Pi.single_apply, hne.symm]
    obtain ⟨hnorm, hiso⟩ := star_dotProduct_and_dotProduct_of_orthonormal_real ha hb hab
    have hv_eig : M *ᵥ (((Real.sqrt 2)⁻¹ : ℂ) • (fun j ↦ (a j : ℂ) + Complex.I * (b j : ℂ))) =
        (-(μ : ℂ)) • (((Real.sqrt 2)⁻¹ : ℂ) • (fun j ↦ (a j : ℂ) + Complex.I * (b j : ℂ))) := by
      simp [M, hΩ0, hμ0']
    exact ⟨a, b, ha, hb, hab, hnorm, hiso, hv_eig, hshift _ hv_eig⟩
  · have hM : M.IsHermitian := isHermitian_I_smul_ofReal_of_skew hΩ
    obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    rw [minEigenvalue_I_smul_ofReal_of_skew hΩ] at hk
    set u : m → ℂ := (hM.eigenvectorBasis k).ofLp
    have hu_eig : M *ᵥ u = (-(μ : ℂ)) • u := by
      have h := hM.mulVec_eigenvectorBasis k
      rw [hk, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
      simpa [u, μ] using h
    have hu_star_eig : M *ᵥ (star ∘ u) = (μ : ℂ) • (star ∘ u) := by
      simpa using mulVec_comp_star_I_smul_ofReal Ω (μ := -μ) (by simpa using hu_eig)
    have hu_unit : star u ⬝ᵥ u = 1 := by
      have h1 := hM.eigenvectorBasis.inner_eq_one k
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have hu_iso : u ⬝ᵥ u = 0 := by
      have hsymm := isSymmetric_toEuclideanLin_iff.mpr hM
        (WithLp.toLp 2 (star ∘ u)) (WithLp.toLp 2 u)
      have hinner_su : ⟪WithLp.toLp 2 (star ∘ u), WithLp.toLp 2 u⟫_ℂ = u ⬝ᵥ u := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hlhs : ⟪M.toEuclideanLin (WithLp.toLp 2 (star ∘ u)), WithLp.toLp 2 u⟫_ℂ =
          (μ : ℂ) * (u ⬝ᵥ u) := by
        have h1 : M.toEuclideanLin (WithLp.toLp 2 (star ∘ u)) =
            (μ : ℂ) • WithLp.toLp 2 (star ∘ u) :=
          WithLp.ofLp_injective 2 (by simpa [toLpLin_apply] using hu_star_eig)
        rw [h1, inner_smul_left, Complex.conj_ofReal, hinner_su]
      have hrhs : ⟪WithLp.toLp 2 (star ∘ u), M.toEuclideanLin (WithLp.toLp 2 u)⟫_ℂ =
          (-(μ : ℂ)) * (u ⬝ᵥ u) := by
        have h1 : M.toEuclideanLin (WithLp.toLp 2 u) = (-(μ : ℂ)) • WithLp.toLp 2 u :=
          WithLp.ofLp_injective 2 (by simpa [toLpLin_apply] using hu_eig)
        rw [h1, inner_smul_right, hinner_su]
      rw [hlhs, hrhs] at hsymm
      have h2μ : (2 * (μ : ℂ)) * (u ⬝ᵥ u) = 0 := by linear_combination hsymm
      exact (mul_eq_zero.mp h2μ).resolve_left
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hμ_pos.ne'))
    let x : m → ℝ := fun j ↦ (u j).re
    let y : m → ℝ := fun j ↦ (u j).im
    have hsum_xy : x ⬝ᵥ x + y ⬝ᵥ y = 1 := by
      have hre := congrArg Complex.re hu_unit
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
        Complex.one_re, ← Finset.sum_add_distrib] at hre ⊢
      exact hre
    have hdiff_xy : x ⬝ᵥ x - y ⬝ᵥ y = 0 := by
      have hre := congrArg Complex.re hu_iso
      simp only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.zero_re,
        ← Finset.sum_sub_distrib] at hre ⊢
      exact hre
    have hcross_xy : x ⬝ᵥ y = 0 := by
      have him := congrArg Complex.im hu_iso
      simp only [dotProduct, Complex.im_sum, Complex.mul_im, Complex.zero_im] at him
      have h2 : 2 * (x ⬝ᵥ y) = 0 := by
        rw [← him, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hx_half : x ⬝ᵥ x = 1 / 2 := by linarith
    have hy_half : y ⬝ᵥ y = 1 / 2 := by linarith
    let a : m → ℝ := Real.sqrt 2 • x
    let b : m → ℝ := Real.sqrt 2 • y
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have ha : a ⬝ᵥ a = 1 := by rw [smul_dotProduct_smul_real, hsq2, hx_half]; norm_num
    have hb : b ⬝ᵥ b = 1 := by rw [smul_dotProduct_smul_real, hsq2, hy_half]; norm_num
    have hab : a ⬝ᵥ b = 0 := by rw [smul_dotProduct_smul_real, hcross_xy, mul_zero]
    have hv_eq_u : ((Real.sqrt 2)⁻¹ : ℂ) • (fun j ↦ (a j : ℂ) + Complex.I * (b j : ℂ)) = u := by
      have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      ext j
      simp only [a, b, x, y, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * ((u j).re : ℂ) +
              Complex.I * ((Real.sqrt 2 : ℂ) * ((u j).im : ℂ)))
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) *
              (((u j).re : ℂ) + ((u j).im : ℂ) * Complex.I) := by ring
        _ = u j := by rw [inv_mul_cancel₀ hne2, one_mul, Complex.re_add_im]
    exact ⟨a, b, ha, hb, hab, by simpa only [hv_eq_u] using hu_unit,
      by simpa only [hv_eq_u] using hu_iso, by simpa only [hv_eq_u] using hu_eig,
      by simpa only [hv_eq_u] using hshift u hu_eig⟩

end SkewHermitianSpectral

/-! ### Real Orthogonal Completion of Two Orthonormal Columns -/

section OrthogonalCompletion

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Real orthogonal completion**: any orthonormal pair `a, b : m → ℝ` on a finite index type of
cardinality at least `2` extends to a real orthogonal matrix `O : Matrix m (Fin (card m)) ℝ` with
first two columns `a` and `b`. -/
theorem exists_orthogonal_with_first_two_cols (hm : 2 ≤ Fintype.card m) {a b : m → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    ∃ O : Matrix m (Fin (Fintype.card m)) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
        (fun i ↦ O i ⟨0, by omega⟩) = a ∧ (fun i ↦ O i ⟨1, by omega⟩) = b := by
  let idx0 : Fin (Fintype.card m) := ⟨0, by omega⟩
  let idx1 : Fin (Fintype.card m) := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by simp [idx0, idx1]
  let S : Set (Fin (Fintype.card m)) := {idx0, idx1}
  let v : Fin (Fintype.card m) → EuclideanSpace ℝ m :=
    fun k ↦ if k = idx0 then WithLp.toLp 2 a else if k = idx1 then WithLp.toLp 2 b else 0
  have hinner_a : ⟪WithLp.toLp 2 a, WithLp.toLp 2 a⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa using ha
  have hinner_b : ⟪WithLp.toLp 2 b, WithLp.toLp 2 b⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa using hb
  have hinner_ab : ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa using hab
  have horth : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    simp only [Set.domRestrict_apply]
    rcases Set.mem_insert_iff.mp hj with rfl | hj1
    · rcases Set.mem_insert_iff.mp hk with rfl | hk1
      · simp only [v, ↓reduceIte, hinner_a]
      · have hk' : k = idx1 := Set.mem_singleton_iff.mp hk1
        subst hk'
        simp only [v, ↓reduceIte, h01.symm, h01, Subtype.mk.injEq, hinner_ab]
    · have hj' : j = idx1 := Set.mem_singleton_iff.mp hj1
      subst hj'
      rcases Set.mem_insert_iff.mp hk with rfl | hk1
      · simp only [v, ↓reduceIte, h01.symm, Subtype.mk.injEq, real_inner_comm, hinner_ab]
      · have hk' : k = idx1 := Set.mem_singleton_iff.mp hk1
        subst hk'
        simp only [v, ↓reduceIte, h01.symm, hinner_b]
  obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let O : Matrix m (Fin (Fintype.card m)) ℝ := Matrix.of fun i j ↦ (B j).ofLp i
  have hOtO : Oᵀ * O = 1 := by
    ext j k
    have hjk := orthonormal_iff_ite.mp B.orthonormal j k
    simpa [O, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm,
      Matrix.one_apply] using hjk
  have hOOt : O * Oᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)))).mp hOtO
  have hcol0 : (fun i ↦ O i idx0) = a := by
    ext i
    have h0 := hB idx0 (Set.mem_insert idx0 {idx1})
    simpa [O, v] using congrFun (congrArg WithLp.ofLp h0) i
  have hcol1 : (fun i ↦ O i idx1) = b := by
    ext i
    have h1 := hB idx1 (Set.mem_insert_of_mem idx0 (Set.mem_singleton idx1))
    simpa [O, v, h01.symm] using congrFun (congrArg WithLp.ofLp h1) i
  exact ⟨O, hOtO, hOOt, hcol0, hcol1⟩

end OrthogonalCompletion

/-! ### Concrete `Fin 2` Positive and Negative Witnesses -/

section Witnesses

/-- Concrete nontrivial positive witness on `Fin 2`: the standard `2 × 2` skew-symmetric matrix
`Ω = [[0, 1], [-1, 0]]` satisfies `Ωᵀ = -Ω`, `‖toEuclideanCLM Ω‖ = 1`, `λ_min(i Ω) = -1`,
`1 + i Ω` is positive semidefinite with `λ_min = 0` and not positive definite, and `2 • 1 + i Ω`
is positive definite. -/
theorem exists_skew_hermitian_spectral_witness_fin_two :
    Nontrivial (Fin 2) ∧ ∃ Ω : Matrix (Fin 2) (Fin 2) ℝ, ∃ hΩ : Ωᵀ = -Ω,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ = 1 ∧
      (isHermitian_I_smul_ofReal_of_skew hΩ).minEigenvalue = -1 ∧
      ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • Ω.map Complex.ofReal).PosSemidef ∧
      ¬ ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • Ω.map Complex.ofReal).PosDef ∧
      (isHermitian_smul_one_add_I_smul_ofReal_of_skew 1 hΩ).minEigenvalue = 0 ∧
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • Ω.map Complex.ofReal).PosDef := by
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hΩ : Ωᵀ = -Ω := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω]
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Ω, Matrix.toEuclideanCLM_apply, Fin.sum_univ_two, mulVec, dotProduct]
      ring_nf
      exact le_rfl
    · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hΩe0 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ω e0‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [EuclideanSpace.norm_sq_eq]
        simp [Ω, e0, Matrix.toEuclideanCLM_apply, mulVec, dotProduct]
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω).le_opNorm e0
      rw [hΩe0, he0, mul_one] at hle
      exact hle
  refine ⟨inferInstance, Ω, hΩ, hnorm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [minEigenvalue_I_smul_ofReal_of_skew hΩ, hnorm]
  · simpa using (posSemidef_smul_one_add_I_smul_ofReal_iff_of_skew 1 hΩ).mpr (by rw [hnorm])
  · simpa using mt (posDef_smul_one_add_I_smul_ofReal_iff_of_skew 1 hΩ).mp (by rw [hnorm]; simp)
  · rw [minEigenvalue_smul_one_add_I_smul_ofReal_of_skew 1 hΩ, hnorm, sub_self]
  · simpa using (posDef_smul_one_add_I_smul_ofReal_iff_of_skew 2 hΩ).mpr (by rw [hnorm]; norm_num)

/-- Concrete nontrivial negative witness on `Fin 2`: a real matrix `A` with `Aᵀ ≠ -A` whose
complexification `Complex.I • A.map Complex.ofReal` fails to be Hermitian. -/
theorem exists_non_skew_non_hermitian_I_smul_fin_two :
    Nontrivial (Fin 2) ∧ ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      Aᵀ ≠ -A ∧ ¬ (Complex.I • A.map Complex.ofReal).IsHermitian := by
  refine ⟨inferInstance, (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [transpose_one, one_apply_eq] at h00
    norm_num at h00
  · intro h
    have h00 := congrFun (congrFun h.eq 0) 0
    simp only [conjTranspose_apply, Complex.star_def] at h00
    have him := congrArg Complex.im h00
    norm_num at him

end Witnesses

end Matrix
