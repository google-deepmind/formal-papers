module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Rectangular Polar Decomposition, PSD Block Isometric Sums, and Unitary Orbit Averages

For finite rectangular and block-partitioned matrices over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`)
and over `ℂ`, this module develops the right matrix modulus, isometric intertwining of the
continuous functional calculus, tall polar and Gram-conjugation factorizations, Bourin–Lee positive
semidefinite block isometric decompositions, discrete roots-of-unity pinching averages for direct
sums, and Bhatia's uniform unitary-orbit average theorem under spectral majorization.

## Main declarations

- **Right modulus (`matrixAbs`)**: `Matrix.matrixAbs`, `Matrix.matrixAbs_def`,
  `Matrix.posSemidef_matrixAbs`, `Matrix.isHermitian_matrixAbs`, `Matrix.matrixAbs_mul_self`,
  `Matrix.matrixAbs_sq`, `Matrix.matrixAbs_rpow_two`, `Matrix.matrixAbs_zero`,
  `Matrix.matrixAbs_one`, `Matrix.matrixAbs_smul`, `Matrix.matrixAbs_eq_cfc_abs`,
  `Matrix.PosSemidef.matrixAbs_eq`, `Matrix.matrixAbs_fromRows_zero`,
  `Matrix.matrixAbs_submatrix_equiv_left`, `Matrix.matrixAbs_isometry_mul`,
  `Matrix.matrixAbs_unitary_mul`, `Matrix.norm_toEuclideanLin_matrixAbs`,
  `Matrix.singularValues_matrixAbs`, `Matrix.eigenvalues₀_matrixAbs`,
  `Matrix.singularValues_matrixAbs_sq`, `Matrix.re_trace_matrixAbs_rpow`,
  `Matrix.schattenNorm_eq_re_trace_matrixAbs_rpow`,
  `Matrix.schattenNorm_sq_eq_schattenNorm_half_matrixAbs_sq`.
- **Isometric CFC intertwining & tall polar decomposition**:
  `Matrix.IsHermitian.cfc_isometry_conj_of_map_zero`, `Matrix.PosSemidef.rpow_isometry_conj`,
  `Matrix.singularValues_isometry_mul`, `Matrix.singularValues_isometry_conj`,
  `Matrix.singularValues_isometry_conj_posSemidef`, `Matrix.exists_isometry_mul_matrixAbs`,
  `Matrix.exists_mem_unitaryGroup_mul_matrixAbs`, `Matrix.exists_isometry_conj_gram`,
  `Matrix.exists_mem_unitaryGroup_conj_gram`.
- **Bourin–Lee PSD block decomposition**: `Matrix.exists_mem_unitaryGroup_submatrix_inl_eq`,
  `Matrix.exists_mem_unitaryGroup_submatrix_inr_eq`,
  `Matrix.PosSemidef.exists_isometry_sum_sigma_diag`,
  `Matrix.PosSemidef.exists_isometry_sum_fromBlocks`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_sum_fromBlocks`.
- **Direct-sum pinching & majorization unitary averages**: `Matrix.blockPhaseUnitary`,
  `Matrix.blockPhaseUnitary_def`, `Matrix.coe_blockPhaseUnitary_apply`,
  `Matrix.blockDiagonal'_submatrix_eq_avg_blockPhaseUnitary`,
  `Matrix.exists_unitaryGroup_blockDiagonal'_eq_avg`,
  `Matrix.PosSemidef.exists_isometry_blockDiagonal'_eq_avg`,
  `Matrix.diagonal_diag_eq_avg_unitaryGroup`, `Matrix.IsHermitian.posSemidef_of_majorizedBy`,
  `Matrix.IsHermitian.exists_mem_unitaryGroup_eq_avg_of_majorizedBy`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_eq_avg_of_majorizedBy`.
- **Witnesses & sharpness**: `Matrix.posSemidef_fromBlocks_nondiag_witness_fin_two`,
  `Matrix.exists_isHermitian_fromBlocks_not_exists_isometry_sum`,
  `Matrix.not_exists_isometry_fin_one_fin_two`.

## References

* Jean-Christophe Bourin, Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*,
  arXiv:2011.13261 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Rectangular Matrix Right Modulus (`matrixAbs`) -/

section MatrixAbs

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]

/-- The **right matrix modulus** `|A| = √(Aᴴ * A)` of a rectangular matrix `A : Matrix m n 𝕜`,
defined as an `n × n` positive semidefinite matrix via the continuous functional calculus square
root `CFC.sqrt (Aᴴ * A)`. -/
noncomputable def matrixAbs (A : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  CFC.sqrt (Aᴴ * A)

/-- Definitional expansion of `Matrix.matrixAbs`. -/
theorem matrixAbs_def (A : Matrix m n 𝕜) : A.matrixAbs = CFC.sqrt (Aᴴ * A) := by
  rw [matrixAbs]

/-- The right modulus `A.matrixAbs` is positive semidefinite. -/
theorem posSemidef_matrixAbs (A : Matrix m n 𝕜) : A.matrixAbs.PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- The right modulus `A.matrixAbs` is Hermitian. -/
theorem isHermitian_matrixAbs (A : Matrix m n 𝕜) : A.matrixAbs.IsHermitian :=
  (posSemidef_matrixAbs A).isHermitian

/-- Multiplying `A.matrixAbs` by itself recovers the source Gram matrix `Aᴴ * A`. -/
@[simp, grind =]
theorem matrixAbs_mul_self (A : Matrix m n 𝕜) : A.matrixAbs * A.matrixAbs = Aᴴ * A :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg

/-- Natural-number square of `A.matrixAbs`: `A.matrixAbs ^ 2 = Aᴴ * A`. -/
@[simp, grind =]
theorem matrixAbs_sq (A : Matrix m n 𝕜) : A.matrixAbs ^ 2 = Aᴴ * A := by
  rw [sq, matrixAbs_mul_self]

/-- Real-exponent square of `A.matrixAbs` via `CFC.rpow`: `A.matrixAbs ^ (2 : ℝ) = Aᴴ * A`. -/
@[simp, grind =]
theorem matrixAbs_rpow_two (A : Matrix m n 𝕜) : A.matrixAbs ^ (2 : ℝ) = Aᴴ * A := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    CFC.rpow_natCast _ 2 (posSemidef_matrixAbs A).nonneg, matrixAbs_sq]

/-- The right modulus of the zero rectangular matrix is `0`. -/
@[simp, grind =]
theorem matrixAbs_zero : (0 : Matrix m n 𝕜).matrixAbs = 0 := by
  simp [matrixAbs]

/-- The right modulus of the identity matrix is `1`. -/
@[simp, grind =]
theorem matrixAbs_one : (1 : Matrix n n 𝕜).matrixAbs = 1 := by
  simp [matrixAbs]

/-- Positive homogeneity of the right modulus: `(c • A).matrixAbs = ‖c‖ • A.matrixAbs`. -/
theorem matrixAbs_smul (c : 𝕜) (A : Matrix m n 𝕜) : (c • A).matrixAbs = ‖c‖ • A.matrixAbs := by
  have hnonneg : (0 : Matrix n n 𝕜) ≤ ‖c‖ • A.matrixAbs :=
    nonneg_iff_posSemidef.mpr ((posSemidef_matrixAbs A).smul (norm_nonneg c))
  refine CFC.sqrt_unique ?_ hnonneg
  calc (‖c‖ • A.matrixAbs) * (‖c‖ • A.matrixAbs)
      = (‖c‖ * ‖c‖) • (A.matrixAbs * A.matrixAbs) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((‖c‖ : 𝕜) ^ 2) • (Aᴴ * A) := by
        rw [matrixAbs_mul_self, ← sq, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_pow]
    _ = (c • A)ᴴ * (c • A) := by
        rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def,
          RCLike.conj_mul]

/-- On square matrices, `Matrix.matrixAbs` coincides with `CFC.abs`. -/
theorem matrixAbs_eq_cfc_abs (A : Matrix n n 𝕜) : A.matrixAbs = CFC.abs A := by
  rw [matrixAbs, CFC.abs, star_eq_conjTranspose]

/-- Every positive semidefinite square matrix equals its own right modulus. -/
theorem PosSemidef.matrixAbs_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef) : A.matrixAbs = A := by
  rw [matrixAbs_eq_cfc_abs, abs_of_posSemidef hA]

/-- Appending a block of zero rows leaves the right modulus unchanged. -/
@[simp, grind =]
theorem matrixAbs_fromRows_zero (A : Matrix m n 𝕜) :
    (fromRows A (0 : Matrix l n 𝕜)).matrixAbs = A.matrixAbs := by
  simp only [matrixAbs, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_zero, Matrix.zero_mul, add_zero]

/-- Reindexing rows along an equivalence `l ≃ m` leaves the right modulus unchanged. -/
@[simp, grind =]
theorem matrixAbs_submatrix_equiv_left (e : l ≃ m) (A : Matrix m n 𝕜) :
    (A.submatrix e id).matrixAbs = A.matrixAbs := by
  have hgram : (A.submatrix e id)ᴴ * A.submatrix e id = Aᴴ * A := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact e.sum_comp fun k ↦ star (A k i) * A k j
  rw [matrixAbs, matrixAbs, hgram]

/-- Left multiplication by an isometric matrix `U` (`Uᴴ * U = 1`) preserves `matrixAbs`. -/
theorem matrixAbs_isometry_mul [DecidableEq m] {U : Matrix l m 𝕜} (hU : Uᴴ * U = 1)
    (A : Matrix m n 𝕜) : (U * A).matrixAbs = A.matrixAbs := by
  have hgram : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    calc (U * A)ᴴ * (U * A) = Aᴴ * (Uᴴ * U) * A := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
  rw [matrixAbs, matrixAbs, hgram]

/-- Left multiplication by a unitary matrix preserves `matrixAbs`. -/
@[simp, grind =]
theorem matrixAbs_unitary_mul [DecidableEq m] (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).matrixAbs = A.matrixAbs :=
  matrixAbs_isometry_mul (mem_unitaryGroup_iff'.mp U.property) A

private lemma norm_toEuclideanLin_sq_eq_re_inner_gram (B : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    ‖B.toEuclideanLin x‖ ^ 2 = RCLike.re ⟪x, (Bᴴ * B).toEuclideanLin x⟫_𝕜 := by
  classical
  have hcomp : (Bᴴ * B).toEuclideanLin =
      LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact toLpLin_mul_same (p := 2) Bᴴ B
  rw [hcomp, LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

/-- `A.matrixAbs` preserves Euclidean norms pointwise: `‖|A| x‖ = ‖A x‖`. -/
theorem norm_toEuclideanLin_matrixAbs (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.matrixAbs.toEuclideanLin x‖ = ‖A.toEuclideanLin x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toEuclideanLin_sq_eq_re_inner_gram A.matrixAbs x,
    norm_toEuclideanLin_sq_eq_re_inner_gram A x, (isHermitian_matrixAbs A).eq,
    matrixAbs_mul_self]

/-- The singular values of `A.matrixAbs` coincide with the singular values of `A` at all indices. -/
@[simp, grind =]
theorem singularValues_matrixAbs (A : Matrix m n 𝕜) (k : ℕ) :
    A.matrixAbs.toEuclideanLin.singularValues k = A.toEuclideanLin.singularValues k :=
  DFunLike.congr_fun (LinearMap.singularValues_eq_of_norm_apply_eq
    (norm_toEuclideanLin_matrixAbs A)) k

/-- The sorted eigenvalues `eigenvalues₀` of `A.matrixAbs` coincide with the first
`Fintype.card n` singular values of `A`. -/
theorem eigenvalues₀_matrixAbs (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    (isHermitian_matrixAbs A).eigenvalues₀ k = A.toEuclideanLin.singularValues k := by
  rw [← singularValues_toEuclideanLin_of_posSemidef (posSemidef_matrixAbs A) k,
    singularValues_matrixAbs]

/-- The singular values of `A.matrixAbs ^ 2` equal the squared singular values of `A` at every
index `k : ℕ`. -/
theorem singularValues_matrixAbs_sq (A : Matrix m n 𝕜) (k : ℕ) :
    (A.matrixAbs ^ 2).toEuclideanLin.singularValues k = A.toEuclideanLin.singularValues k ^ 2 := by
  classical
  rw [matrixAbs_sq]
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · let k' : Fin (Fintype.card n) := ⟨k, hk⟩
    have hG := posSemidef_conjTranspose_mul_self A
    have hcomp : (Aᴴ * A).toEuclideanLin =
        LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      exact toLpLin_mul_same (p := 2) Aᴴ A
    rw [show k = (k' : ℕ) from rfl, singularValues_toEuclideanLin_of_posSemidef hG k',
      A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace k']
    simp only [IsHermitian.eigenvalues₀]
    exact congr_fun (LinearMap.IsSymmetric.eigenvalues_congr hcomp
      (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian)
      A.toEuclideanLin.isSymmetric_adjoint_comp_self finrank_euclideanSpace) k'
  · have hrank : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ k := by rwa [finrank_euclideanSpace]
    rw [(Aᴴ * A).toEuclideanLin.singularValues_of_finrank_le hrank,
      A.toEuclideanLin.singularValues_of_finrank_le hrank, sq, mul_zero]

/-- For `0 < p`, `re Tr(|A| ^ p)` equals the `Finsupp` sum of `p`-th powers of singular values
of `A`. -/
theorem re_trace_matrixAbs_rpow {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    RCLike.re (A.matrixAbs ^ p).trace =
      A.toEuclideanLin.singularValues.sum fun _ s ↦ s ^ p := by
  rw [CFC.rpow_eq_cfc_real (posSemidef_matrixAbs A).nonneg,
    (isHermitian_matrixAbs A).trace_cfc, map_sum,
    ← A.toEuclideanLin.sum_fin_singularValues (fun s ↦ s ^ p) (Real.zero_rpow hp.ne')]
  let e₁ : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let e₂ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) ≃ Fin (Fintype.card n) :=
    finCongr finrank_euclideanSpace
  refine Fintype.sum_equiv (e₂.trans e₁).symm _ _ fun i ↦ ?_
  obtain ⟨j, rfl⟩ := e₁.surjective i
  have hsym : (e₂.trans e₁).symm (e₁ j) = e₂.symm j := by simp
  rw [hsym, (isHermitian_matrixAbs A).eigenvalues_apply_equivOfCardEq j, RCLike.ofReal_re,
    eigenvalues₀_matrixAbs]
  simp [e₂]

/-- Rectangular trace-power formula for `Matrix.schattenNorm`: for `0 < p`,
`schattenNorm p A = (re Tr(|A| ^ p)) ^ (1 / p)`. -/
theorem schattenNorm_eq_re_trace_matrixAbs_rpow {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    schattenNorm p A = (RCLike.re (A.matrixAbs ^ p).trace) ^ (1 / p) := by
  rw [schattenNorm_def, re_trace_matrixAbs_rpow hp A,
    ← A.toEuclideanLin.sum_fin_singularValues (fun s ↦ s ^ p) (Real.zero_rpow hp.ne')]
  congr 1
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ by simp

/-- Squaring relation between Schatten quasinorms of `A` and `|A| ^ 2`: for `0 < q`,
`schattenNorm q A ^ 2 = schattenNorm (q / 2) (A.matrixAbs ^ 2)`. -/
theorem schattenNorm_sq_eq_schattenNorm_half_matrixAbs_sq {q : ℝ} (hq : 0 < q)
    (A : Matrix m n 𝕜) :
    schattenNorm q A ^ 2 = schattenNorm (q / 2) (A.matrixAbs ^ 2) := by
  have hsq_psd : (A.matrixAbs ^ 2).PosSemidef := by
    rw [matrixAbs_sq]; exact posSemidef_conjTranspose_mul_self A
  have heq2 : A.matrixAbs ^ 2 = A.matrixAbs ^ (2 : ℝ) := by rw [matrixAbs_sq, matrixAbs_rpow_two]
  have hrpow : (A.matrixAbs ^ 2) ^ (q / 2) = A.matrixAbs ^ q := by
    rw [heq2, CFC.rpow_rpow_of_exponent_nonneg _ 2 (q / 2) zero_le_two (half_pos hq).le
      (posSemidef_matrixAbs A).nonneg, mul_div_cancel₀ q two_ne_zero]
  have htr_nonneg : 0 ≤ RCLike.re (A.matrixAbs ^ q).trace := by
    rw [re_trace_matrixAbs_rpow hq A]
    exact Finsupp.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) q
  rw [schattenNorm_eq_re_trace_matrixAbs_rpow hq A,
    schattenNorm_eq_re_trace_matrixAbs_rpow (half_pos hq) (A.matrixAbs ^ 2),
    hsq_psd.matrixAbs_eq, hrpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul htr_nonneg]
  congr 1; push_cast; field_simp [hq.ne']

end MatrixAbs

/-! ### 2. Isometric Functional Calculus Intertwining & Tall Polar Decomposition -/

section TallPolar

section Intertwining

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma cfc_zero_of_map_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (0 : Matrix m m 𝕜) = 0 := by
  nontriviality Matrix m m 𝕜
  refine (cfc_congr (g := 0) fun x hx ↦ ?_).trans (cfc_zero ℝ (0 : Matrix m m 𝕜))
  have hx0 : x ∈ ({0} : Set ℝ) := by
    rwa [← spectrum.zero_eq (𝕜 := ℝ) (A := Matrix m m 𝕜)]
  rw [Set.mem_singleton_iff.mp hx0, hf0]; rfl

/-- **Isometric intertwining of the Hermitian functional calculus.** If `B` is Hermitian,
`U : Matrix m n 𝕜` is an isometry (`Uᴴ * U = 1`), and `f 0 = 0`, then
`cfc f (U * B * Uᴴ) = U * cfc f B * Uᴴ`. -/
theorem IsHermitian.cfc_isometry_conj_of_map_zero {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (U * B * Uᴴ) = U * cfc f B * Uᴴ := by
  have hUBU : (U * B * Uᴴ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
  let P : Matrix m m 𝕜 := U * Uᴴ
  have hinter₁ : (U * B * Uᴴ) * U = U * B := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hP : cfc f (U * B * Uᴴ) * P = U * cfc f B * Uᴴ := by
    dsimp only [P]
    rw [← Matrix.mul_assoc, hUBU.cfc_mul_eq_mul_cfc hB hinter₁ f]
  have hinter₂ : (U * B * Uᴴ) * (1 - P) = (1 - P) * (0 : Matrix m m 𝕜) := by
    dsimp only [P]
    rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one]
    have hcancel : (U * B * Uᴴ) * (U * Uᴴ) = U * B * Uᴴ := by
      calc (U * B * Uᴴ) * (U * Uᴴ) = U * B * (Uᴴ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * B * Uᴴ := by rw [hU, Matrix.mul_one]
    rw [hcancel, sub_self]
  have hQ : cfc f (U * B * Uᴴ) * (1 - P) = 0 := by
    rw [hUBU.cfc_mul_eq_mul_cfc isHermitian_zero hinter₂ f, cfc_zero_of_map_zero hf0,
      Matrix.mul_zero]
  calc cfc f (U * B * Uᴴ)
      = cfc f (U * B * Uᴴ) * P + cfc f (U * B * Uᴴ) * (1 - P) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = U * cfc f B * Uᴴ := by rw [hP, hQ, add_zero]

/-- **Isometric intertwining of positive real powers (`CFC.rpow`).** For positive semidefinite `B`,
an isometry `U` (`Uᴴ * U = 1`), and `0 < p`, `(U * B * Uᴴ) ^ p = U * (B ^ p) * Uᴴ`. -/
theorem PosSemidef.rpow_isometry_conj {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) {p : ℝ} (hp : 0 < p) :
    (U * B * Uᴴ) ^ p = U * (B ^ p) * Uᴴ := by
  have hUBU : (U * B * Uᴴ).PosSemidef := hB.mul_mul_conjTranspose_same U
  rw [CFC.rpow_eq_cfc_real hUBU.nonneg, CFC.rpow_eq_cfc_real hB.nonneg]
  exact hB.isHermitian.cfc_isometry_conj_of_map_zero hU (Real.zero_rpow hp.ne')

end Intertwining

section SingularValuesIsometry

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]

/-- Left multiplication by an isometric matrix `U` (`Uᴴ * U = 1`) preserves all singular values. -/
theorem singularValues_isometry_mul [DecidableEq m] [DecidableEq n] {U : Matrix l m 𝕜}
    (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) (k : ℕ) :
    (U * A).toEuclideanLin.singularValues k = A.toEuclideanLin.singularValues k := by
  have hlin : (toEuclideanLinearIsometry hU).toLinearMap = U.toEuclideanLin := by
    ext x
    simp
  have hcomp : (U * A).toEuclideanLin =
      (toEuclideanLinearIsometry hU).toLinearMap ∘ₗ A.toEuclideanLin := by
    rw [hlin]
    exact toLpLin_mul_same (p := 2) U A
  rw [hcomp]
  exact DFunLike.congr_fun
    (LinearMap.singularValues_linearIsometry_comp (toEuclideanLinearIsometry hU) _) k

/-- Isometric conjugation `U * B * Uᴴ` (`Uᴴ * U = 1`) preserves all singular values of any square
matrix `B`. -/
theorem singularValues_isometry_conj [DecidableEq m] [DecidableEq n] {B : Matrix n n 𝕜}
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) (k : ℕ) :
    (U * B * Uᴴ).toEuclideanLin.singularValues k = B.toEuclideanLin.singularValues k := by
  have hlin : (toEuclideanLinearIsometry hU).toLinearMap = U.toEuclideanLin := by
    ext x
    simp
  have hcomp : (U * B * Uᴴ).toEuclideanLin =
      ((toEuclideanLinearIsometry hU).toLinearMap ∘ₗ B.toEuclideanLin) ∘ₗ
        LinearMap.adjoint (toEuclideanLinearIsometry hU).toLinearMap := by
    rw [hlin, toLpLin_mul_same (p := 2) (U * B) Uᴴ, toLpLin_mul_same (p := 2) U B,
      toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hcomp, LinearMap.singularValues_comp_adjoint_linearIsometry,
    LinearMap.singularValues_linearIsometry_comp]

/-- Isometric conjugation `U * B * Uᴴ` (`Uᴴ * U = 1`) preserves all singular values of a positive
semidefinite matrix `B`. -/
theorem singularValues_isometry_conj_posSemidef [DecidableEq m] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.PosSemidef) {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) (k : ℕ) :
    (U * B * Uᴴ).toEuclideanLin.singularValues k = B.toEuclideanLin.singularValues k := by
  let R : Matrix n n 𝕜 := CFC.sqrt B
  have hR : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hBsq : B = R.matrixAbs ^ 2 := by
    rw [hR.matrixAbs_eq, sq, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hUBU : U * B * Uᴴ = ((U * R)ᴴ).matrixAbs ^ 2 := by
    calc U * B * Uᴴ
        = U * (R * R) * Uᴴ := by rw [CFC.sqrt_mul_sqrt_self B hB.nonneg]
      _ = (U * R) * (U * R)ᴴ := by
          simp only [conjTranspose_mul, hR.isHermitian.eq, Matrix.mul_assoc]
      _ = ((U * R)ᴴ).matrixAbs ^ 2 := by rw [matrixAbs_sq, conjTranspose_conjTranspose]
  have hadj : ((U * R)ᴴ).toEuclideanLin.singularValues k =
      (U * R).toEuclideanLin.singularValues k := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [hUBU, singularValues_matrixAbs_sq, hadj, singularValues_isometry_mul hU R k, hBsq,
    singularValues_matrixAbs_sq]

end SingularValuesIsometry

section PolarFactorization

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Tall rectangular polar decomposition.** Every rectangular matrix `A : Matrix m n 𝕜` with
`Fintype.card n ≤ Fintype.card m` factors as `A = U * A.matrixAbs` for an isometric matrix
`U : Matrix m n 𝕜` satisfying `Uᴴ * U = 1`. -/
theorem exists_isometry_mul_matrixAbs (A : Matrix m n 𝕜)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    ∃ U : Matrix m n 𝕜, Uᴴ * U = 1 ∧ A = U * A.matrixAbs := by
  classical
  let k := Fintype.card m - Fintype.card n
  have hcard : Fintype.card (n ⊕ Fin k) = Fintype.card m := by
    simp [k, Nat.add_sub_of_le hmn]
  let e : n ⊕ Fin k ≃ m := Fintype.equivOfCardEq hcard
  obtain ⟨W, V, σ, hσ, hsvd⟩ := exists_unitary_tall_svd (A.submatrix e id)
  let Wm : Matrix (n ⊕ Fin k) (n ⊕ Fin k) 𝕜 := W.val
  let Vm : Matrix n n 𝕜 := V.val
  let D : Matrix n n 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  let W₁ : Matrix m n 𝕜 := Wm.submatrix e.symm Sum.inl
  have hW₁ : W₁ᴴ * W₁ = 1 := by
    have hWl : Wmᴴ * Wm = 1 := mem_unitaryGroup_iff'.mp W.property
    ext i j
    have hij := congr_fun₂ hWl (Sum.inl i) (Sum.inl j)
    simp only [Matrix.one_apply, Sum.inl.injEq] at hij
    rw [Matrix.one_apply, ← hij]
    simp only [W₁, Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
    exact e.symm.sum_comp fun r ↦ star (Wm r (Sum.inl i)) * Wm r (Sum.inl j)
  have hWD : Wm * fromRows D (0 : Matrix (Fin k) n 𝕜) = (Wm.submatrix id Sum.inl) * D := by
    ext r j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
    have hzero : ∑ x : Fin k,
        Wm r (Sum.inr x) * fromRows D (0 : Matrix (Fin k) n 𝕜) (Sum.inr x) j = 0 := by simp
    rw [hzero, add_zero]; rfl
  have hA_eq : A = W₁ * D * Vmᴴ := by
    change A.submatrix e id = Wm * fromRows D 0 * Vmᴴ at hsvd
    rw [hWD] at hsvd
    ext r c
    have hrc := congr_fun₂ hsvd (e.symm r) c
    simp only [submatrix_apply, Equiv.apply_symm_apply, id_eq] at hrc
    rw [hrc]
    simp only [Matrix.mul_apply, W₁, submatrix_apply, id_eq]
  let P : Matrix n n 𝕜 := Vm * D * Vmᴴ
  have hP_psd : P.PosSemidef :=
    (posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff V σ).mpr hσ
  have hVl : Vmᴴ * Vm = 1 := mem_unitaryGroup_iff'.mp V.property
  have hVr : Vm * Vmᴴ = 1 := mem_unitaryGroup_iff.mp V.property
  have hDh : Dᴴ = D := by
    rw [diagonal_conjTranspose]; congr 1; ext i; simp [RCLike.star_def]
  have hPP : P * P = Aᴴ * A := by
    calc P * P
        = Vm * (D * (Vmᴴ * Vm) * D) * Vmᴴ := by simp only [P, Matrix.mul_assoc]
      _ = Vm * (D * (W₁ᴴ * W₁) * D) * Vmᴴ := by rw [hVl, hW₁]
      _ = Aᴴ * A := by
          rw [hA_eq]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDh,
            Matrix.mul_assoc]
  have habs : A.matrixAbs = P := CFC.sqrt_unique hPP hP_psd.nonneg
  refine ⟨W₁ * Vmᴴ, ?_, ?_⟩
  · calc (W₁ * Vmᴴ)ᴴ * (W₁ * Vmᴴ)
        = Vm * (W₁ᴴ * W₁) * Vmᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hW₁, Matrix.mul_one, hVr]
  · rw [habs, hA_eq]
    calc W₁ * D * Vmᴴ
        = W₁ * (Vmᴴ * Vm) * D * Vmᴴ := by rw [hVl, Matrix.mul_one]
      _ = W₁ * Vmᴴ * P := by simp only [P, Matrix.mul_assoc]

/-- **Square unitary polar decomposition.** Every square matrix `A : Matrix n n 𝕜` factors as
`A = U * A.matrixAbs` for some `U ∈ unitaryGroup n 𝕜`. -/
theorem exists_mem_unitaryGroup_mul_matrixAbs (A : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜, A = U * A.matrixAbs := by
  obtain ⟨U, hU, hA⟩ := exists_isometry_mul_matrixAbs A le_rfl
  exact ⟨U, mem_unitaryGroup_iff'.mpr hU, hA⟩

/-- **Tall isometric Gram conjugation.** For `A : Matrix m n 𝕜` with
`Fintype.card n ≤ Fintype.card m`, there exists an isometry `U : Matrix m n 𝕜` (`Uᴴ * U = 1`) such
that `A * Aᴴ = U * (Aᴴ * A) * Uᴴ`. -/
theorem exists_isometry_conj_gram (A : Matrix m n 𝕜)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    ∃ U : Matrix m n 𝕜, Uᴴ * U = 1 ∧ A * Aᴴ = U * (Aᴴ * A) * Uᴴ := by
  obtain ⟨U, hU, hA⟩ := exists_isometry_mul_matrixAbs A hmn
  refine ⟨U, hU, ?_⟩
  calc A * Aᴴ
      = (U * A.matrixAbs) * (U * A.matrixAbs)ᴴ := by rw [← hA]
    _ = U * (A.matrixAbs * A.matrixAbs) * Uᴴ := by
        simp only [conjTranspose_mul, (isHermitian_matrixAbs A).eq, Matrix.mul_assoc]
    _ = U * (Aᴴ * A) * Uᴴ := by rw [matrixAbs_mul_self]

/-- **Square unitary Gram conjugation.** Every square matrix `A : Matrix n n 𝕜` satisfies
`A * Aᴴ = U * (Aᴴ * A) * Uᴴ` for some `U ∈ unitaryGroup n 𝕜`. -/
theorem exists_mem_unitaryGroup_conj_gram (A : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜, A * Aᴴ = U * (Aᴴ * A) * Uᴴ := by
  obtain ⟨U, hU, hgram⟩ := exists_isometry_conj_gram A le_rfl
  exact ⟨U, mem_unitaryGroup_iff'.mpr hU, hgram⟩

end PolarFactorization

end TallPolar

/-! ### 3. Bourin–Lee PSD Block Isometric Decomposition -/

section PSDBlockDecomposition

section SigmaBlocks

variable {𝕜 α : Type*} {β : α → Type*} [RCLike 𝕜] [Fintype α]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- **Bourin–Lee PSD block isometric decomposition.** Every positive semidefinite `Σ`-block matrix
`M : Matrix (Σ i : α, β i) (Σ i : α, β i) 𝕜` decomposes as a sum of isometrically embedded diagonal
blocks `M = ∑ i, U i * M.submatrix (Sigma.mk i) (Sigma.mk i) * (U i)ᴴ` with `(U i)ᴴ * U i = 1`. -/
theorem PosSemidef.exists_isometry_sum_sigma_diag {M : Matrix (Σ i : α, β i) (Σ i : α, β i) 𝕜}
    (hM : M.PosSemidef) :
    ∃ U : ∀ i : α, Matrix (Σ j : α, β j) (β i) 𝕜,
      (∀ i, (U i)ᴴ * U i = 1) ∧
        M = ∑ i : α, U i * M.submatrix (Sigma.mk i) (Sigma.mk i) * (U i)ᴴ := by
  classical
  let R : Matrix (Σ j : α, β j) (Σ j : α, β j) 𝕜 := CFC.sqrt M
  have hR_herm : R.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let Y : ∀ i : α, Matrix (Σ j : α, β j) (β i) 𝕜 := fun i ↦ R.submatrix id (Sigma.mk i)
  have hY_gram (i : α) : (Y i)ᴴ * Y i = M.submatrix (Sigma.mk i) (Sigma.mk i) := by
    ext c₁ c₂
    have hrc := congr_fun₂ hRR ⟨i, c₁⟩ ⟨i, c₂⟩
    rw [submatrix_apply, ← hrc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : star (R r ⟨i, c₁⟩) = R ⟨i, c₁⟩ r := by
      simpa only [conjTranspose_apply] using congr_fun₂ hR_herm.eq ⟨i, c₁⟩ r
    simp only [Y, conjTranspose_apply, submatrix_apply, id_eq, hr]
  have hM_sum : M = ∑ i : α, Y i * (Y i)ᴴ := by
    rw [← hRR]
    ext r₁ r₂
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hr : star (R r₂ ⟨i, c⟩) = R ⟨i, c⟩ r₂ := by
      simpa only [conjTranspose_apply] using congr_fun₂ hR_herm.eq ⟨i, c⟩ r₂
    simp only [Y, conjTranspose_apply, submatrix_apply, id_eq, hr]
  have hex (i : α) : ∃ U : Matrix (Σ j : α, β j) (β i) 𝕜,
      Uᴴ * U = 1 ∧ Y i * (Y i)ᴴ = U * M.submatrix (Sigma.mk i) (Sigma.mk i) * Uᴴ := by
    have hcard : Fintype.card (β i) ≤ Fintype.card (Σ j : α, β j) :=
      Fintype.card_le_of_injective (Sigma.mk i) sigma_mk_injective
    obtain ⟨U, hU, hgram⟩ := exists_isometry_conj_gram (Y i) hcard
    exact ⟨U, hU, hY_gram i ▸ hgram⟩
  choose U hU hUY using hex
  exact ⟨U, hU, hM_sum.trans (Finset.sum_congr rfl fun i _ ↦ hUY i)⟩

end SigmaBlocks

section FromBlocks

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Every column-orthonormal matrix `U₁ : Matrix (n ⊕ m) n 𝕜` (`U₁ᴴ * U₁ = 1`) extends to a
unitary matrix `U ∈ unitaryGroup (n ⊕ m) 𝕜` whose left column block `U.submatrix id Sum.inl`
equals `U₁`. -/
theorem exists_mem_unitaryGroup_submatrix_inl_eq {U₁ : Matrix (n ⊕ m) n 𝕜} (hU₁ : U₁ᴴ * U₁ = 1) :
    ∃ U ∈ unitaryGroup (n ⊕ m) 𝕜, U.submatrix id Sum.inl = U₁ := by
  let b := EuclideanSpace.basisFun (n ⊕ m) 𝕜
  let v : n → EuclideanSpace 𝕜 (n ⊕ m) := fun i ↦ WithLp.toLp 2 fun r ↦ U₁ r i
  have hv : Orthonormal 𝕜 v := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    have hij := congr_fun₂ hU₁ i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hij
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hij
  let w₀ : n ⊕ m → EuclideanSpace 𝕜 (n ⊕ m) := Sum.elim v 0
  let s : Set (n ⊕ m) := Set.range Sum.inl
  have hs : Orthonormal 𝕜 (s.domRestrict w₀) := by
    let f : s → n := fun x ↦ Classical.choose x.property
    have hf_spec (x : s) : Sum.inl (f x) = x.val := Classical.choose_spec x.property
    have hf_inj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (by rw [← hf_spec x, ← hf_spec y, hxy])
    have heq : s.domRestrict w₀ = v ∘ f := by
      ext x; simp [Set.domRestrict, ← hf_spec x, w₀]
    rw [heq]
    exact hv.comp f hf_inj
  obtain ⟨w, hw⟩ := hs.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let e : EuclideanSpace 𝕜 (n ⊕ m) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (n ⊕ m) := b.equiv w (.refl _)
  let U : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := e.toMatrix b.toBasis b.toBasis
  refine ⟨U, e.toMatrix_mem_unitaryGroup b b, ?_⟩
  refine Matrix.ext fun r i ↦ ?_
  have hi : w (Sum.inl i) = v i := hw (Sum.inl i) ⟨i, rfl⟩
  rw [submatrix_apply, id_eq]
  dsimp only [U]
  rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
  have heb : e.toLinearEquiv (b.toBasis (Sum.inl i)) = w (Sum.inl i) := by
    change e (b.toBasis (Sum.inl i)) = w (Sum.inl i)
    simp [e, OrthonormalBasis.coe_toBasis]
  rw [heb, hi]
  simp [b, v]

/-- Every column-orthonormal matrix `U₂ : Matrix (n ⊕ m) m 𝕜` (`U₂ᴴ * U₂ = 1`) extends to a
unitary matrix `V ∈ unitaryGroup (n ⊕ m) 𝕜` whose right column block `V.submatrix id Sum.inr`
equals `U₂`. -/
theorem exists_mem_unitaryGroup_submatrix_inr_eq {U₂ : Matrix (n ⊕ m) m 𝕜} (hU₂ : U₂ᴴ * U₂ = 1) :
    ∃ V ∈ unitaryGroup (n ⊕ m) 𝕜, V.submatrix id Sum.inr = U₂ := by
  let U₂' : Matrix (m ⊕ n) m 𝕜 := U₂.submatrix (Equiv.sumComm m n) id
  have hU₂' : U₂'ᴴ * U₂' = 1 := by
    rw [← hU₂]; ext i j
    simp only [U₂', Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact (Equiv.sumComm m n).sum_comp fun r ↦ star (U₂ r i) * U₂ r j
  obtain ⟨W, hW, hWinl⟩ := exists_mem_unitaryGroup_submatrix_inl_eq hU₂'
  let V : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := W.submatrix (Equiv.sumComm n m) (Equiv.sumComm n m)
  refine ⟨V, submatrix_equiv_mem_unitary.mpr hW, ?_⟩
  ext r j
  have h := congr_fun₂ hWinl (Equiv.sumComm n m r) j
  simpa [V, U₂'] using h

/-- **`2 × 2` PSD block isometric decomposition.** If `fromBlocks A X Y B` is positive
semidefinite, there exist isometries `U₁ : Matrix (n ⊕ m) n 𝕜` and `U₂ : Matrix (n ⊕ m) m 𝕜`
such that `fromBlocks A X Y B = U₁ * A * U₁ᴴ + U₂ * B * U₂ᴴ`. -/
theorem PosSemidef.exists_isometry_sum_fromBlocks
    {A : Matrix n n 𝕜} {X : Matrix n m 𝕜} {Y : Matrix m n 𝕜} {B : Matrix m m 𝕜}
    (hM : (fromBlocks A X Y B).PosSemidef) :
    ∃ (U₁ : Matrix (n ⊕ m) n 𝕜) (U₂ : Matrix (n ⊕ m) m 𝕜),
      U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ fromBlocks A X Y B = U₁ * A * U₁ᴴ + U₂ * B * U₂ᴴ := by
  let M : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fromBlocks A X Y B
  let R : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := CFC.sqrt M
  have hR_herm : R.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let Y₁ : Matrix (n ⊕ m) n 𝕜 := R.submatrix id Sum.inl
  let Y₂ : Matrix (n ⊕ m) m 𝕜 := R.submatrix id Sum.inr
  have hY₁_gram : Y₁ᴴ * Y₁ = A := by
    ext i₁ i₂
    have hrc := congr_fun₂ hRR (Sum.inl i₁) (Sum.inl i₂)
    simp only [M, fromBlocks_apply₁₁] at hrc
    rw [← hrc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : star (R r (Sum.inl i₁)) = R (Sum.inl i₁) r := by
      simpa only [conjTranspose_apply] using congr_fun₂ hR_herm.eq (Sum.inl i₁) r
    simp only [Y₁, conjTranspose_apply, submatrix_apply, id_eq, hr]
  have hY₂_gram : Y₂ᴴ * Y₂ = B := by
    ext j₁ j₂
    have hrc := congr_fun₂ hRR (Sum.inr j₁) (Sum.inr j₂)
    simp only [M, fromBlocks_apply₂₂] at hrc
    rw [← hrc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : star (R r (Sum.inr j₁)) = R (Sum.inr j₁) r := by
      simpa only [conjTranspose_apply] using congr_fun₂ hR_herm.eq (Sum.inr j₁) r
    simp only [Y₂, conjTranspose_apply, submatrix_apply, id_eq, hr]
  have hM_sum : M = Y₁ * Y₁ᴴ + Y₂ * Y₂ᴴ := by
    rw [← hRR]; ext r₁ r₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hr : star (R r₂ (Sum.inl i)) = R (Sum.inl i) r₂ := by
        simpa only [conjTranspose_apply] using congr_fun₂ hR_herm.eq (Sum.inl i) r₂
      simp only [Y₁, conjTranspose_apply, submatrix_apply, id_eq, hr]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hr : star (R r₂ (Sum.inr j)) = R (Sum.inr j) r₂ := by
        simpa only [conjTranspose_apply] using congr_fun₂ hR_herm.eq (Sum.inr j) r₂
      simp only [Y₂, conjTranspose_apply, submatrix_apply, id_eq, hr]
  obtain ⟨U₁, hU₁, hgram₁⟩ := exists_isometry_conj_gram Y₁
    (Fintype.card_le_of_injective Sum.inl Sum.inl_injective)
  obtain ⟨U₂, hU₂, hgram₂⟩ := exists_isometry_conj_gram Y₂
    (Fintype.card_le_of_injective Sum.inr Sum.inr_injective)
  rw [hY₁_gram] at hgram₁; rw [hY₂_gram] at hgram₂
  exact ⟨U₁, U₂, hU₁, hU₂, by rw [← hgram₁, ← hgram₂, ← hM_sum]⟩

/-- **`2 × 2` PSD block unitary decomposition.** If `fromBlocks A X Y B` is positive semidefinite,
there exist `U, V ∈ unitaryGroup (n ⊕ m) 𝕜` such that
`fromBlocks A X Y B = U * fromBlocks A 0 0 0 * Uᴴ + V * fromBlocks 0 0 0 B * Vᴴ`. -/
theorem PosSemidef.exists_mem_unitaryGroup_sum_fromBlocks
    {A : Matrix n n 𝕜} {X : Matrix n m 𝕜} {Y : Matrix m n 𝕜} {B : Matrix m m 𝕜}
    (hM : (fromBlocks A X Y B).PosSemidef) :
    ∃ U ∈ unitaryGroup (n ⊕ m) 𝕜, ∃ V ∈ unitaryGroup (n ⊕ m) 𝕜,
      fromBlocks A X Y B =
        U * fromBlocks A 0 0 0 * Uᴴ + V * fromBlocks 0 0 0 B * Vᴴ := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hdecomp⟩ := hM.exists_isometry_sum_fromBlocks
  obtain ⟨U, hU, hUinl⟩ := exists_mem_unitaryGroup_submatrix_inl_eq hU₁
  obtain ⟨V, hV, hVinr⟩ := exists_mem_unitaryGroup_submatrix_inr_eq hU₂
  have hUA : U * fromBlocks A 0 0 0 * Uᴴ = U₁ * A * U₁ᴴ := by
    rw [← hUinl]; ext r c
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Fintype.sum_sum_type]
    simp [fromBlocks]
  have hVB : V * fromBlocks 0 0 0 B * Vᴴ = U₂ * B * U₂ᴴ := by
    rw [← hVinr]; ext r c
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Fintype.sum_sum_type]
    simp [fromBlocks]
  exact ⟨U, hU, V, hV, by rw [hUA, hVB, hdecomp]⟩

end FromBlocks

end PSDBlockDecomposition

/-! ### 4. Bourin–Lee Direct-Sum Isometric Average & Bhatia's Majorization Unitary Average -/

section DirectSumAndMajorizationAvg

/-- Discrete character-orthogonality identity for `r`-th roots of unity (`0 < r`) on `Fin r`. -/
private lemma avg_roots_of_unity_phase_fin {r : ℕ} (hr : 0 < r) (k₁ k₂ : Fin r) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
    ((1 / (r : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin r, ω ^ (j.val * k₁.val) * (star ω) ^ (j.val * k₂.val) =
      if k₁ = k₂ then 1 else 0 := by
  dsimp only
  set θ : ℝ := 2 * Real.pi / r
  have hω_eq : Complex.exp (2 * Real.pi * Complex.I / r) = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [θ]; push_cast; ring_nf
  rw [hω_eq]
  set ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hstar_ω : star ω = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
    change (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  have hω_mul_star : ω * star ω = 1 := by
    rw [hstar_ω, ← Complex.exp_add]
    have h0 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  let q : ℂ := ω ^ k₁.val * (star ω) ^ k₂.val
  have hterm (j : Fin r) : ω ^ (j.val * k₁.val) * (star ω) ^ (j.val * k₂.val) = q ^ j.val := by
    dsimp [q]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j.val, mul_comm j.val]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ q ^ m)]
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rcases eq_or_ne k₁ k₂ with rfl | hne
  · have hq1 : q = 1 := by
      change ω ^ k₁.val * (star ω) ^ k₁.val = 1
      rw [← mul_pow, hω_mul_star, one_pow]
    simp only [hq1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast
    exact one_div_mul_cancel hr_ne
  · simp only [hne, ↓reduceIte]
    have hq_exp : q = Complex.exp
        (((k₁.val : ℂ) - (k₂.val : ℂ)) * (2 * Real.pi * Complex.I / r)) := by
      change ω ^ k₁.val * (star ω) ^ k₂.val = _
      rw [hstar_ω, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1; dsimp [θ]; push_cast; ring
    have hq_ne_one : q ≠ 1 := by
      rw [hq_exp, Ne, Complex.exp_eq_one_iff]
      rintro ⟨m, hm⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : ((k₁.val : ℂ) - (k₂.val : ℂ)) / r = (m : ℂ) := by
        apply mul_right_cancel₀ h2pi_ne
        calc ((k₁.val : ℂ) - (k₂.val : ℂ)) / r * (2 * Real.pi * Complex.I)
            = ((k₁.val : ℂ) - (k₂.val : ℂ)) * (2 * Real.pi * Complex.I / r) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      have hint_c : (k₁.val : ℂ) - (k₂.val : ℂ) = (m : ℂ) * (r : ℂ) := by
        rw [← hdiv, div_mul_cancel₀ _ hr_ne]
      have hint : (k₁.val : ℤ) - (k₂.val : ℤ) = m * (r : ℤ) := by exact_mod_cast hint_c
      have hk1 := k₁.isLt; have hk2 := k₂.isLt
      have hm0 : m = 0 := by
        rcases lt_trichotomy m 0 with hmlt | rfl | hmgt <;> [nlinarith; rfl; nlinarith]
      rw [hm0, zero_mul, sub_eq_zero] at hint
      exact hne (Fin.ext (Int.ofNat.inj hint))
    have hqr : q ^ r = 1 := by
      rw [hq_exp, ← Complex.exp_natCast_mul]
      have hexp_eq : (r : ℂ) * (((k₁.val : ℂ) - (k₂.val : ℂ)) * (2 * Real.pi * Complex.I / r)) =
          (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hr_ne]
      rw [hexp_eq]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [geom_sum_eq hq_ne_one, hqr, sub_self, zero_div, mul_zero]

section DirectSumPinching

variable {r : ℕ} (β : Fin r → Type*) [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]

/-- Block-diagonal roots-of-unity phase unitary `Ω_j` acting by `ω ^ (j * k)` on the `k`-th block
of `Σ k : Fin r, β k`, where `ω = exp(2πi / r)`. -/
noncomputable def blockPhaseUnitary (j : Fin r) :
    unitaryGroup (Σ k : Fin r, β k) ℂ :=
  ⟨diagonal fun s ↦ Complex.exp (2 * Real.pi * Complex.I / r) ^ (j.val * s.1.val), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; ext s
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I / r) ^ (j.val * s.1.val)‖ = 1 := by
      rw [norm_pow, show (2 : ℂ) * Real.pi * Complex.I / r =
        ((2 * Real.pi / r : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hunit, one_pow, Complex.ofReal_one]⟩

/-- Definitional expansion of `Matrix.blockPhaseUnitary`. -/
theorem blockPhaseUnitary_def (j : Fin r) :
    (blockPhaseUnitary β j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ) =
      diagonal fun s ↦ Complex.exp (2 * Real.pi * Complex.I / r) ^ (j.val * s.1.val) := by
  rw [blockPhaseUnitary]

/-- Entrywise evaluation of `Matrix.blockPhaseUnitary`. -/
@[simp, grind =]
theorem coe_blockPhaseUnitary_apply (j : Fin r) (s t : Σ k : Fin r, β k) :
    (blockPhaseUnitary β j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ) s t =
      if s = t then Complex.exp (2 * Real.pi * Complex.I / r) ^ (j.val * s.1.val) else 0 := by
  rw [blockPhaseUnitary_def, diagonal_apply]

variable {β}

/-- **Discrete roots-of-unity block pinching identity.** For `0 < r`, averaging `Ω_j * M * Ω_jᴴ`
over the `r` phase unitaries `blockPhaseUnitary β j` pinches `M` onto its diagonal blocks
`blockDiagonal' (fun k ↦ M.submatrix (Sigma.mk k) (Sigma.mk k))`. -/
theorem blockDiagonal'_submatrix_eq_avg_blockPhaseUnitary (hr : 0 < r)
    (M : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ) :
    (1 / (r : ℝ)) • ∑ j : Fin r,
        (blockPhaseUnitary β j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ) * M *
          (blockPhaseUnitary β j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ)ᴴ =
      blockDiagonal' fun k ↦ M.submatrix (Sigma.mk k) (Sigma.mk k) := by
  refine Matrix.ext fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ↦ ?_
  rw [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
  have hentry (j : Fin r) :
      ((blockPhaseUnitary β j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ) * M *
        (blockPhaseUnitary β j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ)ᴴ)
        ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ =
      (Complex.exp (2 * Real.pi * Complex.I / r) ^ (j.val * k₁.val) *
        (star (Complex.exp (2 * Real.pi * Complex.I / r))) ^ (j.val * k₂.val)) *
        M ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ := by
    rw [blockPhaseUnitary_def, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
      Pi.star_apply, star_pow]
    ring
  simp_rw [hentry, ← Finset.sum_mul, ← mul_assoc, avg_roots_of_unity_phase_fin hr k₁ k₂]
  rcases eq_or_ne k₁ k₂ with rfl | hne
  · simp [blockDiagonal'_apply_eq]
  · simp [hne, blockDiagonal'_apply_ne _ x₁ x₂ hne]

/-- Existential unitary-group formulation of `blockDiagonal'_submatrix_eq_avg_blockPhaseUnitary`. -/
theorem exists_unitaryGroup_blockDiagonal'_eq_avg (hr : 0 < r)
    (M : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ) :
    ∃ Ω : Fin r → unitaryGroup (Σ k : Fin r, β k) ℂ,
      (1 / (r : ℝ)) • ∑ j : Fin r,
          (Ω j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ) * M *
            (Ω j : Matrix (Σ k : Fin r, β k) (Σ k : Fin r, β k) ℂ)ᴴ =
        blockDiagonal' fun k ↦ M.submatrix (Sigma.mk k) (Sigma.mk k) :=
  ⟨blockPhaseUnitary β, blockDiagonal'_submatrix_eq_avg_blockPhaseUnitary hr M⟩

/-- **Bourin–Lee direct-sum isometric average theorem.** Given `0 < r`, positive semidefinite
blocks `B k : Matrix (β k) (β k) ℂ`, isometries `U k : Matrix n (β k) ℂ` (`(U k)ᴴ * U k = 1`), and
`Fintype.card n ≤ Fintype.card (Σ k : Fin r, β k)`, there exist `r` isometries
`V j : Matrix (Σ k : Fin r, β k) n ℂ` (`(V j)ᴴ * V j = 1`) such that
`blockDiagonal' B = (1 / r) • ∑ j, V j * (∑ k, U k * B k * (U k)ᴴ) * (V j)ᴴ`. -/
theorem PosSemidef.exists_isometry_blockDiagonal'_eq_avg (hr : 0 < r)
    {n : Type*} [Fintype n] [DecidableEq n]
    {B : ∀ k : Fin r, Matrix (β k) (β k) ℂ} (hB : ∀ k, (B k).PosSemidef)
    {U : ∀ k : Fin r, Matrix n (β k) ℂ} (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hcard : Fintype.card n ≤ Fintype.card (Σ k : Fin r, β k)) :
    ∃ V : Fin r → Matrix (Σ k : Fin r, β k) n ℂ,
      (∀ j, (V j)ᴴ * V j = 1) ∧
        blockDiagonal' B =
          (1 / (r : ℝ)) • ∑ j : Fin r, V j * (∑ k : Fin r, U k * B k * (U k)ᴴ) * (V j)ᴴ := by
  let R : ∀ k : Fin r, Matrix (β k) (β k) ℂ := fun k ↦ CFC.sqrt (B k)
  have hR_herm (k : Fin r) : (R k).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B k))).isHermitian
  have hRR (k : Fin r) : R k * R k = B k := CFC.sqrt_mul_sqrt_self (B k) (hB k).nonneg
  let S : Matrix (Σ k : Fin r, β k) n ℂ := Matrix.of fun s y ↦ (R s.1 * (U s.1)ᴴ) s.2 y
  have hS_gram : Sᴴ * S = ∑ k : Fin r, U k * B k * (U k)ᴴ := by
    ext y₁ y₂
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : U k * B k * (U k)ᴴ = (R k * (U k)ᴴ)ᴴ * (R k * (U k)ᴴ) := by
      calc U k * B k * (U k)ᴴ
          = U k * (R k * R k) * (U k)ᴴ := by rw [hRR k]
        _ = (R k * (U k)ᴴ)ᴴ * (R k * (U k)ᴴ) := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, (hR_herm k).eq,
              Matrix.mul_assoc]
    rw [hk, Matrix.mul_apply]
    rfl
  have hS_diag (k : Fin r) : (S * Sᴴ).submatrix (Sigma.mk k) (Sigma.mk k) = B k := by
    ext x₁ x₂
    have hk : (R k * (U k)ᴴ) * (R k * (U k)ᴴ)ᴴ = B k := by
      calc (R k * (U k)ᴴ) * (R k * (U k)ᴴ)ᴴ
          = R k * ((U k)ᴴ * U k) * (R k)ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = B k := by rw [hU k, Matrix.mul_one, (hR_herm k).eq, hRR k]
    rw [← hk, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  obtain ⟨V₀, hV₀, hV₀_gram⟩ := exists_isometry_conj_gram S hcard
  let Ω := blockPhaseUnitary β
  refine ⟨fun j ↦ (Ω j).val * V₀, fun j ↦ ?_, ?_⟩
  · have hΩl : ((Ω j).val : Matrix _ _ ℂ)ᴴ * (Ω j).val = 1 :=
      mem_unitaryGroup_iff'.mp (Ω j).property
    calc ((Ω j).val * V₀)ᴴ * ((Ω j).val * V₀)
        = V₀ᴴ * (((Ω j).val : Matrix _ _ ℂ)ᴴ * (Ω j).val) * V₀ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hΩl, Matrix.mul_one, hV₀]
  · have hpinch := blockDiagonal'_submatrix_eq_avg_blockPhaseUnitary hr (S * Sᴴ)
    simp_rw [hS_diag] at hpinch
    rw [← hpinch, hV₀_gram, hS_gram]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Ω, conjTranspose_mul, Matrix.mul_assoc]

end DirectSumPinching

section MajorizationUnitaryAverage

/-- **Cyclic roots-of-unity diagonal pinching on `Fin n`.** For `0 < n`, every complex matrix
`M : Matrix (Fin n) (Fin n) ℂ` pinches to `diagonal (diag M)` by averaging over `n` diagonal phase
unitaries. -/
theorem diagonal_diag_eq_avg_unitaryGroup {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ D : Fin n → unitaryGroup (Fin n) ℂ,
      diagonal (diag M) =
        (1 / (n : ℝ)) • ∑ i : Fin n,
          (D i : Matrix (Fin n) (Fin n) ℂ) * M * (D i : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  let D : Fin n → unitaryGroup (Fin n) ℂ := fun i ↦
    ⟨diagonal fun k ↦ Complex.exp (2 * Real.pi * Complex.I / n) ^ (i.val * k.val), by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext k
      have hunit : ‖Complex.exp (2 * Real.pi * Complex.I / n) ^ (i.val * k.val)‖ = 1 := by
        rw [norm_pow, show (2 : ℂ) * Real.pi * Complex.I / n =
          ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hunit, one_pow, Complex.ofReal_one]⟩
  refine ⟨D, Matrix.ext fun k₁ k₂ ↦ ?_⟩
  rw [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
  have hentry (i : Fin n) :
      ((D i : Matrix (Fin n) (Fin n) ℂ) * M * (D i : Matrix (Fin n) (Fin n) ℂ)ᴴ) k₁ k₂ =
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ (i.val * k₁.val) *
        (star (Complex.exp (2 * Real.pi * Complex.I / n))) ^ (i.val * k₂.val)) * M k₁ k₂ := by
    let d : Fin n → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I / n) ^ (i.val * k.val)
    have hDi : (D i : Matrix (Fin n) (Fin n) ℂ) = diagonal d := rfl
    rw [hDi, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
    dsimp only [d]
    rw [star_pow]
    ring
  simp_rw [hentry, ← Finset.sum_mul, ← mul_assoc, avg_roots_of_unity_phase_fin hn k₁ k₂]
  rcases eq_or_ne k₁ k₂ with rfl | hne <;> simp [*]

/-- If a Hermitian matrix `A` is spectrally majorized by a positive semidefinite matrix `B`, then
`A` is also positive semidefinite. -/
theorem IsHermitian.posSemidef_of_majorizedBy {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hmaj : TauCeti.MajorizedBy hA.eigenvalues hB.isHermitian.eigenvalues) : A.PosSemidef :=
  hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hmaj.mem_of_convex (convex_Ici 0) (fun j ↦ hB.eigenvalues_nonneg j) i

/-- **Bhatia's uniform unitary-orbit average theorem for Hermitian majorization.** For `0 < n` and
Hermitian matrices `A, B : Matrix (Fin n) (Fin n) ℂ` whose eigenvalue tuples satisfy `A ≺ B`,
there exist `n` unitary matrices `U i : unitaryGroup (Fin n) ℂ` such that
`A = (1 / n) • ∑ i, U i * B * (U i)ᴴ`. -/
theorem IsHermitian.exists_mem_unitaryGroup_eq_avg_of_majorizedBy {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hmaj : TauCeti.MajorizedBy hA.eigenvalues hB.eigenvalues) :
    ∃ U : Fin n → unitaryGroup (Fin n) ℂ,
      A = (1 / (n : ℝ)) • ∑ i : Fin n,
        (U i : Matrix (Fin n) (Fin n) ℂ) * B * (U i : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  obtain ⟨hsub, hsum⟩ := TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mp hmaj
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n),
      TauCeti.decSort hB.eigenvalues = hB.eigenvalues ∘ τ :=
    ⟨Tuple.sortDesc hB.eigenvalues, TauCeti.decSort_eq_comp_sortDesc _⟩
  have hmem_sort : hA.eigenvalues ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ TauCeti.decSort hB.eigenvalues ∘ σ) := by
    refine (TauCeti.mem_convexHull_range_comp_perm_iff (TauCeti.decSort_antitone _)).mpr ⟨?_, ?_⟩
    · intro k
      rw [← TauCeti.decSort_eq_comp_sortDesc]
      exact TauCeti.weaklySubmajorizedBy_iff.mp hsub k
    · rw [TauCeti.sum_decSort]
      exact hsum
  have hrange_eq :
      (Set.range fun σ : Equiv.Perm (Fin n) ↦ TauCeti.decSort hB.eigenvalues ∘ σ) =
        Set.range fun σ : Equiv.Perm (Fin n) ↦ hB.eigenvalues ∘ σ := by
    rw [hτ]
    ext v; simp only [Set.mem_range]
    refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨τ * σ, hσ⟩, fun ⟨σ, hσ⟩ ↦ ⟨τ⁻¹ * σ, ?_⟩⟩
    rw [← hσ]; ext x; simp
  rw [hrange_eq, ← hB.range_re_diag_unitary_mul_mul_star] at hmem_sort
  obtain ⟨V, hV⟩ := hmem_sort
  obtain ⟨M, hM_eq⟩ : ∃ M : Matrix (Fin n) (Fin n) ℂ,
      M = (V : Matrix (Fin n) (Fin n) ℂ) * B * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := ⟨_, rfl⟩
  have hM_herm : M.IsHermitian := by
    rw [hM_eq]
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hB.eq,
      Matrix.mul_assoc]
  have hM_diag : diagonal (diag M) = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    congr 1; ext k
    have hre : (M k k).re = hA.eigenvalues k := by
      have hk := congr_fun hV k
      dsimp only at hk
      rw [Unitary.coe_star, star_eq_conjTranspose, RCLike.re_to_complex, ← hM_eq] at hk
      exact hk
    have him : (M k k).im = 0 := by
      have hk := congr_fun₂ hM_herm.eq k k
      simp only [conjTranspose_apply, Complex.star_def] at hk
      exact Complex.conj_eq_iff_im.mp hk
    exact Complex.ext hre (by simp [him])
  obtain ⟨D, hD⟩ := diagonal_diag_eq_avg_unitaryGroup hn M
  rw [hM_diag] at hD
  obtain ⟨W, hspec⟩ : ∃ W : unitaryGroup (Fin n) ℂ,
      A = (W : Matrix (Fin n) (Fin n) ℂ) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        (W : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    refine ⟨hA.eigenvectorUnitary, ?_⟩
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hs
    exact hs
  refine ⟨fun i ↦ W * D i * V, ?_⟩
  rw [hspec, hD, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hM_eq]
  simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- **Bhatia's uniform unitary-orbit average theorem for positive semidefinite majorization.**
For `0 < n` and positive semidefinite matrices `A, B : Matrix (Fin n) (Fin n) ℂ` whose singular
values satisfy `A ≺ B`, there exist `n` unitary matrices `U i : unitaryGroup (Fin n) ℂ` such that
`A = (1 / n) • ∑ i, U i * B * (U i)ᴴ`. -/
theorem PosSemidef.exists_mem_unitaryGroup_eq_avg_of_majorizedBy {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hmaj : TauCeti.MajorizedBy
      (fun j : Fin n ↦ A.toEuclideanLin.singularValues j)
      (fun j : Fin n ↦ B.toEuclideanLin.singularValues j)) :
    ∃ U : Fin n → unitaryGroup (Fin n) ℂ,
      A = (1 / (n : ℝ)) • ∑ i : Fin n,
        (U i : Matrix (Fin n) (Fin n) ℂ) * B * (U i : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let σ : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n).symm).trans e
  have hsing_eq {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) :
      (fun j : Fin n ↦ C.toEuclideanLin.singularValues j) = hC.isHermitian.eigenvalues ∘ σ := by
    ext j
    let j' : Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm j
    have hj : (j : ℕ) = (j' : ℕ) := rfl
    rw [hj, singularValues_toEuclideanLin_of_posSemidef hC j',
      ← hC.isHermitian.eigenvalues_apply_equivOfCardEq j']
    rfl
  rw [hsing_eq hA, hsing_eq hB] at hmaj
  have hmaj' : TauCeti.MajorizedBy hA.isHermitian.eigenvalues hB.isHermitian.eigenvalues := by
    have h1 := (hmaj.comp_perm_left σ.symm).comp_perm_right σ.symm
    have hcomp (f : Fin n → ℝ) : (f ∘ σ) ∘ σ.symm = f := by ext x; simp
    rwa [hcomp, hcomp] at h1
  exact hA.isHermitian.exists_mem_unitaryGroup_eq_avg_of_majorizedBy hn hB.isHermitian hmaj'

end MajorizationUnitaryAverage

end DirectSumAndMajorizationAvg

/-! ### 5. Non-Vacuity & Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete non-diagonal `2 × 2` block positive semidefinite witness on `Fin 1 ⊕ Fin 1` (`[[2, 1],
[1, 2]]`) satisfying all hypotheses of `PosSemidef.exists_isometry_sum_fromBlocks`. -/
theorem posSemidef_fromBlocks_nondiag_witness_fin_two :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks A X X A
    M.PosSemidef ∧ M (Sum.inl 0) (Sum.inr 0) ≠ 0 ∧
      ∃ U₁ U₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ,
        U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ M = U₁ * A * U₁ᴴ + U₂ * A * U₂ᴴ := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks A X X A
  have hM_herm : M.IsHermitian := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [M, A, X]
  have hM_psd : M.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v ↦ ?_
    set x : ℝ := v (Sum.inl 0)
    set y : ℝ := v (Sum.inr 0)
    have hquad : star v ⬝ᵥ M *ᵥ v = (x + y) ^ 2 + x ^ 2 + y ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.star_apply,
        star_trivial, M, A, X, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply]
      ring
    rw [hquad]
    positivity
  have hnondiag : M (Sum.inl 0) (Sum.inr 0) ≠ 0 := by simp [M, X]
  exact ⟨hM_psd, hnondiag, hM_psd.exists_isometry_sum_fromBlocks⟩

/-- **Hypothesis-sharpness witness for `PosSemidef.exists_isometry_sum_fromBlocks`.** The
indefinite Hermitian block matrix `[[1, 2], [2, 1]]` on `Fin 1 ⊕ Fin 1` has strictly positive
diagonal blocks (`A = B = 1`), yet admits no isometric block-diagonal sum `U₁ * A * U₁ᴴ +
U₂ * B * U₂ᴴ`; hence `PosSemidef` cannot be weakened to `IsHermitian`. -/
theorem exists_isHermitian_fromBlocks_not_exists_isometry_sum :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.of fun i j : Fin 1 ⊕ Fin 1 ↦
        match i, j with
        | Sum.inl _, Sum.inl _ => 1
        | Sum.inr _, Sum.inr _ => 1
        | _, _ => 2
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let X : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 2
    M = fromBlocks A X X A ∧ M.IsHermitian ∧ A.PosDef ∧ ¬ M.PosSemidef ∧
      ¬ ∃ U₁ U₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ,
          U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ M = U₁ * A * U₁ᴴ + U₂ * A * U₂ᴴ := by
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
    Matrix.of fun i j : Fin 1 ⊕ Fin 1 ↦
      match i, j with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inr _, Sum.inr _ => 1
      | _, _ => 2
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  let X : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 2
  have hM_eq : M = fromBlocks A X X A := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [M, A, X]
  have hM_herm : M.IsHermitian := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [M]
  have hnot_psd : ¬ M.PosSemidef := by
    intro hpsd
    let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    have hv := hpsd.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ M *ᵥ v = (-2 : ℂ) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.star_apply, v, M,
        Sum.elim_inl, Sum.elim_inr, of_apply]
      norm_num
    rw [hval] at hv
    have hre := (Complex.nonneg_iff.mp hv).1
    norm_num at hre
  refine ⟨hM_eq, hM_herm, PosDef.one, hnot_psd, ?_⟩
  rintro ⟨U₁, U₂, -, -, hsum⟩
  change M = U₁ * 1 * U₁ᴴ + U₂ * 1 * U₂ᴴ at hsum
  apply hnot_psd
  rw [hsum]
  exact (PosSemidef.one.mul_mul_conjTranspose_same U₁).add
    (PosSemidef.one.mul_mul_conjTranspose_same U₂)

/-- **Dimension-sharpness witness for `exists_isometry_mul_matrixAbs`.** When
`Fintype.card m < Fintype.card n` (`m = Fin 1`, `n = Fin 2`), no matrix `U : Matrix (Fin 1) (Fin 2)
ℝ` can satisfy `Uᴴ * U = 1`. -/
theorem not_exists_isometry_fin_one_fin_two :
    ¬ ∃ U : Matrix (Fin 1) (Fin 2) ℝ, Uᴴ * U = 1 := by
  rintro ⟨U, hU⟩
  have h00 := congr_fun₂ hU 0 0
  have h11 := congr_fun₂ hU 1 1
  have h01 := congr_fun₂ hU 0 1
  simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, star_trivial,
    Matrix.one_apply_eq] at h00 h11
  simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, star_trivial,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  nlinarith

end Witnesses

end Matrix
