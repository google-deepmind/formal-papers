module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.PosDef

/-!
# Scalar and Marshall–Olkin Matrix Kantorovich Inequalities

For Hermitian positive definite matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or
$\mathbb{C}$), this module proves the lower and upper Marshall–Olkin matrix Kantorovich
inequalities under isometric compression `Vᴴ * V = 1`, derives the classical scalar Kantorovich
bounds on the Euclidean unit sphere, and constructs an explicit `2 × 2` equality witness:

1. Positive definiteness from lower Loewner bounds `m • 1 ≤ A` (`0 < m`) and preservation under
   isometric compression `Vᴴ * A * V`.
2. Lower Marshall–Olkin inequality `(Vᴴ * A * V)⁻¹ ≤ Vᴴ * A⁻¹ * V` and upper Kantorovich bound
   `Vᴴ * A⁻¹ * V ≤ ((m + M) ^ 2 / (4 * m * M)) • (Vᴴ * A * V)⁻¹` for `m • 1 ≤ A ≤ M • 1`.
3. Scalar Kantorovich inequalities `1 ≤ Re ⟪x, A x⟫ * Re ⟪x, A⁻¹ x⟫ ≤ (m + M) ^ 2 / (4 * m * M)`
   for unit vectors `‖x‖ = 1`, together with sharp `2 × 2` diagonal attainment.

## Main declarations

- `Matrix.posDef_of_smul_one_le`, `Matrix.posDef_conjTranspose_mul_mul_of_isometry`.
- `Matrix.conjTranspose_mul_mul_inv_le`, `Matrix.conjTranspose_mul_inv_mul_le_kantorovich`.
- `Matrix.one_le_re_inner_mul_re_inner_inv`, `Matrix.re_inner_mul_re_inner_inv_le_kantorovich`,
  `Matrix.kantorovich_attainment_fin_two`.

## Source correspondence

- `Matrix.posDef_of_smul_one_le`,
  `Matrix.posDef_conjTranspose_mul_mul_of_isometry`, `Matrix.conjTranspose_mul_mul_inv_le`,
  `Matrix.conjTranspose_mul_inv_mul_le_kantorovich`,
  `Matrix.one_le_re_inner_mul_re_inner_inv`, `Matrix.re_inner_mul_re_inner_inv_le_kantorovich`,
  `Matrix.kantorovich_attainment_fin_two`.
-/

public section

noncomputable section

open scoped MatrixOrder ComplexOrder InnerProductSpace

namespace Matrix

/-! ### Scalar and Marshall–Olkin Matrix Kantorovich Inequalities -/

section KantorovichLowerPosDef

variable {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]

/-- A matrix bounded below in the Loewner order by `m • 1` with `0 < m` is positive definite. -/
theorem posDef_of_smul_one_le {m : ℝ} (hm0 : 0 < m) {A : Matrix n n 𝕜}
    (hm : m • (1 : Matrix n n 𝕜) ≤ A) : A.PosDef := by
  simpa only [add_sub_cancel] using
    (Matrix.PosDef.one.smul hm0).add_posSemidef (Matrix.le_iff.mp hm)

end KantorovichLowerPosDef

section IsometryPosDef

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Finite k] [DecidableEq k]

/-- Compressing a positive definite matrix `A` by an isometric matrix `V` (`Vᴴ * V = 1`) yields a
positive definite matrix `Vᴴ * A * V`. -/
theorem posDef_conjTranspose_mul_mul_of_isometry {A : Matrix n n 𝕜} (hA : A.PosDef)
    {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) : (Vᴴ * A * V).PosDef := by
  cases nonempty_fintype k
  refine hA.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h := congrArg (Vᴴ *ᵥ ·) hxy
  rwa [mulVec_mulVec, mulVec_mulVec, hV, one_mulVec, one_mulVec] at h

end IsometryPosDef

section Kantorovich

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Lower Marshall–Olkin matrix inequality (isometric compression of inversion): for positive
definite `A` and any isometric `V` (`Vᴴ * V = 1`), `(Vᴴ * A * V)⁻¹ ≤ Vᴴ * A⁻¹ * V`. -/
theorem conjTranspose_mul_mul_inv_le {A : Matrix n n 𝕜} (hA : A.PosDef)
    {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) : (Vᴴ * A * V)⁻¹ ≤ Vᴴ * A⁻¹ * V := by
  have hVAV : (Vᴴ * A * V).PosDef := posDef_conjTranspose_mul_mul_of_isometry hA hV
  have hS : (CFC.sqrt A).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  let W : Matrix n (k ⊕ k) 𝕜 := fromCols (CFC.sqrt A * V) ((CFC.sqrt A)⁻¹ * V)
  have hgram : Wᴴ * W = fromBlocks (Vᴴ * A * V) 1 (1 : Matrix k k 𝕜)ᴴ (Vᴴ * A⁻¹ * V) := by
    have h11 : (CFC.sqrt A * V)ᴴ * (CFC.sqrt A * V) = Vᴴ * A * V := by
      rw [conjTranspose_mul, hS.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A),
        CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.mul_assoc]
    have h12 : (CFC.sqrt A * V)ᴴ * ((CFC.sqrt A)⁻¹ * V) = 1 := by
      rw [conjTranspose_mul, hS.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A),
        Matrix.mul_inv_of_invertible, Matrix.one_mul, hV]
    have h21 : ((CFC.sqrt A)⁻¹ * V)ᴴ * (CFC.sqrt A * V) = (1 : Matrix k k 𝕜)ᴴ := by
      rw [conjTranspose_mul, hS.inv.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A)⁻¹,
        Matrix.inv_mul_of_invertible, Matrix.one_mul, hV, conjTranspose_one]
    have h22 : ((CFC.sqrt A)⁻¹ * V)ᴴ * ((CFC.sqrt A)⁻¹ * V) = Vᴴ * A⁻¹ * V := by
      rw [conjTranspose_mul, hS.inv.eq, hA.posSemidef.inv_sqrt, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt A⁻¹), CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg,
        Matrix.mul_assoc]
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      h11, h12, h21, h22]
  simpa only [quadOverLin_one_left] using
    (hVAV.posSemidef_fromBlocks_iff_quadOverLin_le 1 (Vᴴ * A⁻¹ * V)).mp
      (hgram ▸ posSemidef_conjTranspose_mul_self W)

private lemma posDef_inv_eq_cfc {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m 𝕜}
    (hS : S.PosDef) : S⁻¹ = cfc (fun r : ℝ ↦ r⁻¹) S := by
  have hfin : (spectrum ℝ S).Finite := S.finite_real_spectrum
  apply Matrix.inv_eq_right_inv
  conv_lhs => enter [1]; rw [← cfc_id' ℝ S hS.isHermitian.isSelfAdjoint]
  rw [← cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ r⁻¹) S (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦
      mul_inv_cancel₀ (hS.isStrictlyPositive.spectrum_pos hr).ne',
    cfc_const (1 : ℝ) S, Algebra.algebraMap_eq_smul_one, one_smul]

private lemma add_mul_smul_inv_le {m M : ℝ} (hm0 : 0 < m) {A : Matrix n n 𝕜}
    (hm : m • (1 : Matrix n n 𝕜) ≤ A) (hM : A ≤ M • (1 : Matrix n n 𝕜)) :
    A + (m * M) • A⁻¹ ≤ (m + M) • (1 : Matrix n n 𝕜) := by
  have hA : A.PosDef := posDef_of_smul_one_le hm0 hm
  have hspec_lo := (algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hA.isHermitian.isSelfAdjoint)).mp
    (by rwa [Algebra.algebraMap_eq_smul_one])
  have hspec_hi := (le_algebraMap_iff_spectrum_le (R := ℝ) (ha := hA.isHermitian.isSelfAdjoint)).mp
    (by rwa [Algebra.algebraMap_eq_smul_one])
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hlhs : A + (m * M) • A⁻¹ = cfc (fun r : ℝ ↦ r + m * M * r⁻¹) A := by
    rw [posDef_inv_eq_cfc hA, ← cfc_const_mul (m * M) (fun r : ℝ ↦ r⁻¹) A (hfin.continuousOn _)]
    conv_lhs => enter [1]; rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
    rw [← cfc_add (f := fun r : ℝ ↦ r) (g := fun r : ℝ ↦ m * M * r⁻¹) (a := A)
      (hfin.continuousOn _) (hfin.continuousOn _)]
  rw [hlhs, show (m + M) • (1 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ m + M) A by
    rw [cfc_const (m + M) A, Algebra.algebraMap_eq_smul_one]]
  refine (cfc_le_iff _ _ A (hfin.continuousOn _) (hfin.continuousOn _)
    hA.isHermitian.isSelfAdjoint).mpr fun r hr ↦ ?_
  have hr_pos : 0 < r := hm0.trans_le (hspec_lo r hr)
  have hdiv : 0 ≤ (M - r) * (r - m) / r :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (hspec_hi r hr)) (sub_nonneg.mpr (hspec_lo r hr)))
      hr_pos.le
  linarith [show m + M - (r + m * M * r⁻¹) = (M - r) * (r - m) / r by field_simp [hr_pos.ne']; ring]

private lemma smul_one_sub_le_sq_div_four_smul_inv (c : ℝ) {S : Matrix k k 𝕜} (hS : S.PosDef) :
    c • (1 : Matrix k k 𝕜) - S ≤ (c ^ 2 / 4) • S⁻¹ := by
  have hfin : (spectrum ℝ S).Finite := S.finite_real_spectrum
  have hlhs : c • (1 : Matrix k k 𝕜) - S = cfc (fun r : ℝ ↦ c - r) S := by
    conv_lhs => enter [2]; rw [← cfc_id' ℝ S hS.isHermitian.isSelfAdjoint]
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const c S,
      ← cfc_sub (f := fun _ : ℝ ↦ c) (g := fun r : ℝ ↦ r) (a := S)
        (hfin.continuousOn _) (hfin.continuousOn _)]
  rw [hlhs, posDef_inv_eq_cfc hS, ← cfc_const_mul (c ^ 2 / 4) _ S (hfin.continuousOn _)]
  refine (cfc_le_iff _ _ S (hfin.continuousOn _) (hfin.continuousOn _)
    hS.isHermitian.isSelfAdjoint).mpr fun r hr ↦ ?_
  have hr_pos : 0 < r := hS.isStrictlyPositive.spectrum_pos hr
  have hsq : 0 ≤ (2 * r - c) ^ 2 / (4 * r) := div_nonneg (sq_nonneg _) (by positivity)
  linarith [show c ^ 2 / 4 * r⁻¹ - (c - r) = (2 * r - c) ^ 2 / (4 * r) by
    field_simp [hr_pos.ne']; ring]

/-- Marshall–Olkin matrix Kantorovich upper bound: if `0 < m ≤ M` and `m • 1 ≤ A ≤ M • 1`, then
for every isometric `V : Matrix n k 𝕜` (`Vᴴ * V = 1`),
`Vᴴ * A⁻¹ * V ≤ ((m + M) ^ 2 / (4 * m * M)) • (Vᴴ * A * V)⁻¹`. -/
theorem conjTranspose_mul_inv_mul_le_kantorovich {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M)
    {A : Matrix n n 𝕜} (hm : m • (1 : Matrix n n 𝕜) ≤ A) (hM : A ≤ M • (1 : Matrix n n 𝕜))
    {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) :
    Vᴴ * A⁻¹ * V ≤ ((m + M) ^ 2 / (4 * m * M)) • (Vᴴ * A * V)⁻¹ := by
  have hM0 : 0 < M := hm0.trans_le hmM
  have hmM_pos : 0 < m * M := mul_pos hm0 hM0
  have hS := posDef_conjTranspose_mul_mul_of_isometry (posDef_of_smul_one_le hm0 hm) hV
  have hcomp := (Matrix.le_iff.mp (add_mul_smul_inv_le hm0 hm hM)).conjTranspose_mul_mul_same V
  have hcomp_eq : Vᴴ * ((m + M) • (1 : Matrix n n 𝕜) - (A + (m * M) • A⁻¹)) * V =
      ((m + M) • (1 : Matrix k k 𝕜) - Vᴴ * A * V) - (m * M) • (Vᴴ * A⁻¹ * V) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
    abel
  rw [hcomp_eq, ← Matrix.le_iff] at hcomp
  have hdiv := smul_le_smul_of_nonneg_left
    (hcomp.trans (smul_one_sub_le_sq_div_four_smul_inv (m + M) hS)) (inv_nonneg.mpr hmM_pos.le)
  rw [inv_smul_smul₀ hmM_pos.ne', smul_smul] at hdiv
  rwa [show (m * M)⁻¹ * ((m + M) ^ 2 / 4) = (m + M) ^ 2 / (4 * m * M) by
    field_simp [hm0.ne', hM0.ne']] at hdiv

end Kantorovich

section ScalarKantorovichHelpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

private lemma isometry_replicateCol_of_norm_eq_one {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (replicateCol (Fin 1) x.ofLp)ᴴ * replicateCol (Fin 1) x.ofLp = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, replicateCol_apply, Matrix.one_apply_eq]
  have hnorm : ∑ l : n, ‖x l‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  calc ∑ l : n, star (x.ofLp l) * x.ofLp l
      = ∑ l : n, ((‖x l‖ ^ 2 : ℝ) : 𝕜) := Finset.sum_congr rfl fun l _ ↦ by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    _ = ((∑ l : n, ‖x l‖ ^ 2 : ℝ) : 𝕜) := (RCLike.ofReal_sum _ _).symm
    _ = 1 := by rw [hnorm, RCLike.ofReal_one]

end ScalarKantorovichHelpers

section ScalarKantorovich

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma replicateCol_conj_apply_zero (B : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ((replicateCol (Fin 1) x.ofLp)ᴴ * B * replicateCol (Fin 1) x.ofLp) 0 0 =
      ⟪x, B.toEuclideanLin x⟫_𝕜 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, replicateCol_apply,
    PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply, ← RCLike.star_def]
  calc ∑ j : n, (∑ i : n, star (x.ofLp i) * B i j) * x.ofLp j
      = ∑ j : n, ∑ i : n, star (x.ofLp i) * B i j * x.ofLp j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    _ = ∑ i : n, ∑ j : n, star (x.ofLp i) * B i j * x.ofLp j := Finset.sum_comm
    _ = ∑ i : n, (∑ j : n, B i j * x.ofLp j) * star (x.ofLp i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [mul_comm _ (star (x.ofLp i)), Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

private lemma replicateCol_conj_pos_and_inv_zero {A : Matrix n n 𝕜} (hA : A.PosDef)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ∧
      ((replicateCol (Fin 1) x.ofLp)ᴴ * A * replicateCol (Fin 1) x.ofLp)⁻¹ 0 0 =
        ((RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜)⁻¹ : 𝕜) := by
  let V : Matrix n (Fin 1) 𝕜 := replicateCol (Fin 1) x.ofLp
  have hS := posDef_conjTranspose_mul_mul_of_isometry hA (isometry_replicateCol_of_norm_eq_one hx)
  have hr_pos : 0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    have hp := hS.re_dotProduct_pos (x := (1 : Fin 1 → 𝕜)) (by simp)
    rw [← replicateCol_conj_apply_zero A x]; simpa [V, dotProduct, mulVec] using hp
  set r := RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜
  have hentry_eq : (Vᴴ * A * V) 0 0 = (r : 𝕜) := RCLike.ext
    (by rw [replicateCol_conj_apply_zero, RCLike.ofReal_re])
    (by rw [RCLike.conj_eq_iff_im.mp (hS.isHermitian.apply 0 0), RCLike.ofReal_im])
  have hmat : Vᴴ * A * V = diagonal (fun _ : Fin 1 ↦ (r : 𝕜)) := by
    ext i j; fin_cases i; fin_cases j; exact hentry_eq
  have hinv_mat : (Vᴴ * A * V)⁻¹ = diagonal (fun _ : Fin 1 ↦ ((r⁻¹ : ℝ) : 𝕜)) := by
    apply Matrix.inv_eq_right_inv; rw [hmat, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i
    change (r : 𝕜) * ((r⁻¹ : ℝ) : 𝕜) = 1
    rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', RCLike.ofReal_one]
  exact ⟨hr_pos, by rw [hinv_mat, diagonal_apply_eq, RCLike.ofReal_inv]⟩

/-- Lower scalar Cauchy–Schwarz / Kantorovich bound: for positive definite `A` and any unit vector
`x : EuclideanSpace 𝕜 n` (`‖x‖ = 1`),
`1 ≤ Re ⟪x, A.toEuclideanLin x⟫ * Re ⟪x, A⁻¹.toEuclideanLin x⟫`. -/
theorem one_le_re_inner_mul_re_inner_inv {A : Matrix n n 𝕜} (hA : A.PosDef)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    1 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 * RCLike.re ⟪x, A⁻¹.toEuclideanLin x⟫_𝕜 := by
  obtain ⟨hr_pos, hinv00⟩ := replicateCol_conj_pos_and_inv_zero hA hx
  have hle := conjTranspose_mul_mul_inv_le hA (isometry_replicateCol_of_norm_eq_one hx)
  have hdiff := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (1 : Fin 1 → 𝕜)
  simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, Pi.one_apply, star_one, one_mul,
    mul_one, Matrix.sub_apply, hinv00, replicateCol_conj_apply_zero, map_sub, ← RCLike.ofReal_inv,
    RCLike.ofReal_re, sub_nonneg] at hdiff
  have hmul := mul_le_mul_of_nonneg_left hdiff hr_pos.le
  rwa [mul_inv_cancel₀ hr_pos.ne'] at hmul

/-- Scalar Kantorovich inequality: if `0 < m ≤ M` and `m • 1 ≤ A ≤ M • 1`, then for every unit
vector `x : EuclideanSpace 𝕜 n` (`‖x‖ = 1`),
`Re ⟪x, A.toEuclideanLin x⟫ * Re ⟪x, A⁻¹.toEuclideanLin x⟫ ≤ (m + M) ^ 2 / (4 * m * M)`. -/
theorem re_inner_mul_re_inner_inv_le_kantorovich {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M)
    {A : Matrix n n 𝕜} (hm : m • (1 : Matrix n n 𝕜) ≤ A) (hM : A ≤ M • (1 : Matrix n n 𝕜))
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 * RCLike.re ⟪x, A⁻¹.toEuclideanLin x⟫_𝕜 ≤
      (m + M) ^ 2 / (4 * m * M) := by
  obtain ⟨hr_pos, hinv00⟩ := replicateCol_conj_pos_and_inv_zero (posDef_of_smul_one_le hm0 hm) hx
  have hle :=
    conjTranspose_mul_inv_mul_le_kantorovich hm0 hmM hm hM (isometry_replicateCol_of_norm_eq_one hx)
  have hdiff := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (1 : Fin 1 → 𝕜)
  simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, Pi.one_apply, star_one, one_mul,
    mul_one, Matrix.sub_apply, Matrix.smul_apply, hinv00, replicateCol_conj_apply_zero, map_sub,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
    RCLike.ofReal_re, sub_nonneg] at hdiff
  have hmul := mul_le_mul_of_nonneg_left hdiff hr_pos.le
  rwa [← mul_assoc, mul_comm (RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜) ((m + M) ^ 2 / (4 * m * M)),
    mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one] at hmul

end ScalarKantorovich

section KantorovichAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Sharp `2 × 2` attainment of the Kantorovich upper bound: for any `0 < m ≤ M`, the diagonal
matrix `diagonal ![m, M]` satisfies `m • 1 ≤ A ≤ M • 1`, and the unit vector
`x = !₂[1 / √2, 1 / √2]` attains exact equality
`Re ⟪x, A x⟫ * Re ⟪x, A⁻¹ x⟫ = (m + M) ^ 2 / (4 * m * M)`. -/
theorem kantorovich_attainment_fin_two {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M) :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(m : 𝕜), (M : 𝕜)]
    let x : EuclideanSpace 𝕜 (Fin 2) :=
      !₂[((1 / Real.sqrt 2 : ℝ) : 𝕜), ((1 / Real.sqrt 2 : ℝ) : 𝕜)]
    m • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ≤ A ∧ A ≤ M • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ∧
      ‖x‖ = 1 ∧
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 * RCLike.re ⟪x, A⁻¹.toEuclideanLin x⟫_𝕜 =
        (m + M) ^ 2 / (4 * m * M) := by
  intro A x
  have hM0 : 0 < M := hm0.trans_le hmM
  have hm_le : m • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ≤ A := by
    rw [Matrix.le_iff]
    have hdiag : A - m • 1 = diagonal ![((0 : ℝ) : 𝕜), ((M - m : ℝ) : 𝕜)] := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [A]
    exact hdiag ▸ Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hmM]
  have hM_le : A ≤ M • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [Matrix.le_iff]
    have hdiag : M • 1 - A = diagonal ![((M - m : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)] := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [A]
    exact hdiag ▸ Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hmM]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg x]
  have hquad : ∀ a b : ℝ,
      RCLike.re ⟪x, (diagonal ![(a : 𝕜), (b : 𝕜)]).toEuclideanLin x⟫_𝕜 = (a + b) / 2 := by
    intro a b
    have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    simp only [x, PiLp.inner_apply, toLpLin_apply, Fin.sum_univ_two, mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_add,
      RCLike.ofReal_re]
    calc a * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + b * (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
        = (a + b) * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
      _ = (a + b) / 2 := by rw [h2]; ring
  have hAinv : A⁻¹ = diagonal ![((m⁻¹ : ℝ) : 𝕜), ((M⁻¹ : ℝ) : 𝕜)] := by
    apply Matrix.inv_eq_right_inv; dsimp only [A]; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i
    · change (m : 𝕜) * ((m⁻¹ : ℝ) : 𝕜) = 1
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hm0.ne', RCLike.ofReal_one]
    · change (M : 𝕜) * ((M⁻¹ : ℝ) : 𝕜) = 1
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hM0.ne', RCLike.ofReal_one]
  refine ⟨hm_le, hM_le, hx_norm, ?_⟩
  rw [hquad m M, hAinv, hquad m⁻¹ M⁻¹]; field_simp [hm0.ne', hM0.ne']; ring

end KantorovichAttainment

end Matrix
