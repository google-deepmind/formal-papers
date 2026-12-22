module

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov

/-!
# Partitioned Tangential Loewner Realizations, SVD Truncation, and Realification

Reusable algebraic and numerical linear algebra foundations for the Mayo–Antoulas (2007) and
Antoulas–Lefteriu–Ionita (2017) tangential Loewner framework inside `namespace Matrix`:

1. **Partitioned tangential Loewner matrices and interpolation**: `Matrix.loewnerInput`,
   `Matrix.loewnerOutput`, `Matrix.tangentialLoewner`, `Matrix.tangentialShiftedLoewner`,
   Sylvester displacement equations (`Matrix.diagonal_mul_tangentialLoewner_sub`,
   `Matrix.diagonal_mul_tangentialShiftedLoewner_sub`), unit-vector pencil identities, and square
   right and left tangential interpolation at regular nodes.
2. **Unitary-column SVD rank truncation**: right tangential interpolation preserves exactness when
   `V.IsUnitaryCols` and `V` captures the ranges of `Lᴴ`, `Lsᴴ`, and `(loewnerOutput w)ᴴ`
   (`Matrix.tangentialLoewner_svd_truncation_interp_right`), left tangential interpolation
   preserves exactness when `W.IsUnitaryCols` and `W` captures the ranges of `L`, `Ls`, and
   `loewnerInput v` (`Matrix.tangentialLoewner_svd_truncation_interp_left`), and both combine
   into bitangential interpolation (`Matrix.tangentialLoewner_svd_truncation_interp`).
3. **Conjugate-pair realification**: `Matrix.loewnerRealifyTwo` and `Matrix.loewnerRealifyMatrix`
   (`I_k ⊗ (1 / √2) [1, -i; 1, i]`), unitarity, unconditional transfer-function invariance
   `Matrix.pencilTransfer_loewnerRealifyMatrix`, and exact realness of the transformed realization
   for conjugate-pair Loewner data.
4. **Concrete `Fin 2` witnesses**: positive witness on `ℂ` and generalized-eigenvalue sharpness
   witness on `ℝ` showing failure of Loewner interpolation even across all regular points when a
   sampling node is a generalized eigenvalue of `(Ls, L)`.

## Main declarations

* `Matrix.loewnerInput`, `Matrix.loewnerOutput`, `Matrix.tangentialLoewner`,
  `Matrix.tangentialShiftedLoewner`, `Matrix.diagonal_mul_tangentialLoewner_sub`,
  `Matrix.diagonal_mul_tangentialShiftedLoewner_sub`,
  `Matrix.tangentialShiftedLoewner_sub_smul_mulVec_single`,
  `Matrix.single_vecMul_tangentialShiftedLoewner_sub_smul`,
  `Matrix.pencilTransfer_tangentialLoewner_right`,
  `Matrix.pencilTransfer_tangentialLoewner_left`.
* `Matrix.tangentialLoewner_svd_truncation_interp_right`,
  `Matrix.tangentialLoewner_svd_truncation_interp_left`,
  `Matrix.tangentialLoewner_svd_truncation_interp`.
* `Matrix.loewnerRealifyTwo`, `Matrix.loewnerRealifyTwo_conjTranspose_mul_self`,
  `Matrix.loewnerRealifyTwo_mul_conjTranspose_self`, `Matrix.loewnerRealifyMatrix`,
  `Matrix.loewnerRealifyMatrix_conjTranspose_mul_self`,
  `Matrix.loewnerRealifyMatrix_mul_conjTranspose_self`,
  `Matrix.isUnitaryCols_loewnerRealifyMatrix`, `Matrix.isUnit_loewnerRealifyMatrix`,
  `Matrix.pencilTransfer_loewnerRealifyMatrix`, `Matrix.tangentialLoewner_realify_eq_map_ofReal`.
* `Matrix.tangentialLoewner_witness_fin_two`,
  `Matrix.not_tangentialLoewner_interp_at_eigenvalue_witness_fin_two`.

## References

* Quirin Aumann, Steffen W. R. Werner, *Adaptive choice of near-optimal expansion points for
  interpolation-based structure-preserving model reduction*, arXiv:2305.10806 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

private lemma inv_mulVec_cancel' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) : A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]

private lemma vecMul_inv_cancel' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) : (x ᵥ* A) ᵥ* A⁻¹ = x := by
  rw [vecMul_vecMul, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA), vecMul_one]

/-! ### 1. Partitioned Tangential Loewner Matrices & Interpolation -/

section TangentialLoewner

/-- Loewner input matrix `V_L : Matrix qL m F` with `j`-th row `star (v j)`. -/
def loewnerInput {qL m F : Type*} [Star F] (v : qL → m → F) : Matrix qL m F :=
  of fun j k ↦ star (v j k)

/-- Definitional expansion of `Matrix.loewnerInput`. -/
theorem loewnerInput_def {qL m F : Type*} [Star F] (v : qL → m → F) :
    loewnerInput v = of fun j k ↦ star (v j k) := rfl

@[simp, grind =]
theorem loewnerInput_apply {qL m F : Type*} [Star F] (v : qL → m → F) (j : qL) (k : m) :
    loewnerInput v j k = star (v j k) := rfl

/-- Loewner output matrix `W_L : Matrix p qR F` with `i`-th column `w i`. -/
def loewnerOutput {qR p F : Type*} (w : qR → p → F) : Matrix p qR F :=
  of fun k i ↦ w i k

/-- Definitional expansion of `Matrix.loewnerOutput`. -/
theorem loewnerOutput_def {qR p F : Type*} (w : qR → p → F) :
    loewnerOutput w = of fun k i ↦ w i k := rfl

@[simp, grind =]
theorem loewnerOutput_apply {qR p F : Type*} (w : qR → p → F) (k : p) (i : qR) :
    loewnerOutput w k i = w i k := rfl

variable {qL qR m p F : Type*} [Fintype m] [Fintype p] [Field F] [StarRing F]

/-- Partitioned tangential Loewner matrix `L`. -/
def tangentialLoewner (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) : Matrix qL qR F :=
  of fun j i ↦ (star (v j) ⬝ᵥ r i - star (l j) ⬝ᵥ w i) / (μ j - κ i)

/-- Definitional expansion of `Matrix.tangentialLoewner`. -/
theorem tangentialLoewner_def (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) :
    tangentialLoewner μ κ l v r w =
      of fun j i ↦ (star (v j) ⬝ᵥ r i - star (l j) ⬝ᵥ w i) / (μ j - κ i) := rfl

@[simp, grind =]
theorem tangentialLoewner_apply (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) (j : qL) (i : qR) :
    tangentialLoewner μ κ l v r w j i =
      (star (v j) ⬝ᵥ r i - star (l j) ⬝ᵥ w i) / (μ j - κ i) := rfl

/-- Partitioned shifted tangential Loewner matrix `L_σ`. -/
def tangentialShiftedLoewner (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) : Matrix qL qR F :=
  of fun j i ↦ (μ j * (star (v j) ⬝ᵥ r i) - κ i * (star (l j) ⬝ᵥ w i)) / (μ j - κ i)

/-- Definitional expansion of `Matrix.tangentialShiftedLoewner`. -/
theorem tangentialShiftedLoewner_def (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) :
    tangentialShiftedLoewner μ κ l v r w =
      of fun j i ↦ (μ j * (star (v j) ⬝ᵥ r i) - κ i * (star (l j) ⬝ᵥ w i)) / (μ j - κ i) := rfl

@[simp, grind =]
theorem tangentialShiftedLoewner_apply (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) (j : qL) (i : qR) :
    tangentialShiftedLoewner μ κ l v r w j i =
      (μ j * (star (v j) ⬝ᵥ r i) - κ i * (star (l j) ⬝ᵥ w i)) / (μ j - κ i) := rfl

/-- **Sylvester displacement identity for `Matrix.tangentialLoewner`** when `∀ j i, μ j ≠ κ i`. -/
theorem diagonal_mul_tangentialLoewner_sub [Fintype qL] [Fintype qR] [DecidableEq qL]
    [DecidableEq qR] (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) (hne : ∀ j i, μ j ≠ κ i) :
    diagonal μ * tangentialLoewner μ κ l v r w - tangentialLoewner μ κ l v r w * diagonal κ =
      loewnerInput v * of (fun k i ↦ r i k) - (of (fun k j ↦ l j k))ᴴ * loewnerOutput w := by
  ext j i
  have hsub : μ j - κ i ≠ 0 := sub_ne_zero.2 (hne j i)
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply]
  simp only [tangentialLoewner_apply, Matrix.mul_apply, loewnerInput_apply, conjTranspose_apply,
    loewnerOutput_apply, of_apply, dotProduct, Pi.star_apply]
  rw [mul_comm (_ / _) (κ i), ← sub_mul, mul_comm (μ j - κ i), div_mul_cancel₀ _ hsub]

/-- **Sylvester displacement identity for `Matrix.tangentialShiftedLoewner`**. -/
theorem diagonal_mul_tangentialShiftedLoewner_sub [Fintype qL] [Fintype qR] [DecidableEq qL]
    [DecidableEq qR] (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F)
    (r : qR → m → F) (w : qR → p → F) (hne : ∀ j i, μ j ≠ κ i) :
    diagonal μ * tangentialShiftedLoewner μ κ l v r w -
        tangentialShiftedLoewner μ κ l v r w * diagonal κ =
      diagonal μ * loewnerInput v * of (fun k i ↦ r i k) -
        (of (fun k j ↦ l j k))ᴴ * loewnerOutput w * diagonal κ := by
  ext j i
  have hsub : μ j - κ i ≠ 0 := sub_ne_zero.2 (hne j i)
  rw [Matrix.mul_assoc (diagonal μ), Matrix.sub_apply, diagonal_mul, mul_diagonal,
    Matrix.sub_apply, diagonal_mul, mul_diagonal]
  simp only [tangentialShiftedLoewner_apply, Matrix.mul_apply, loewnerInput_apply,
    conjTranspose_apply, loewnerOutput_apply, of_apply, dotProduct, Pi.star_apply]
  rw [mul_comm (_ / _) (κ i), ← sub_mul, mul_comm (μ j - κ i), div_mul_cancel₀ _ hsub,
    mul_comm (κ i)]

/-- **Right unit-vector Loewner pencil identity**: `(Ls - κ i • L) *ᵥ e_i = V_L *ᵥ r i`. -/
theorem tangentialShiftedLoewner_sub_smul_mulVec_single [Fintype qR] [DecidableEq qR]
    (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F) (r : qR → m → F)
    (w : qR → p → F) {i : qR} (hne : ∀ j, μ j ≠ κ i) :
    (tangentialShiftedLoewner μ κ l v r w - κ i • tangentialLoewner μ κ l v r w) *ᵥ
        Pi.single i 1 =
      loewnerInput v *ᵥ r i := by
  rw [mulVec_single_one]
  ext j
  have hsub : μ j - κ i ≠ 0 := sub_ne_zero.2 (hne j)
  simp only [col_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tangentialShiftedLoewner_apply, tangentialLoewner_apply, mulVec, dotProduct,
    loewnerInput_apply, Pi.star_apply, ← mul_div_assoc, ← sub_div]
  have hnum : μ j * ∑ k, star (v j k) * r i k - κ i * ∑ k, star (l j k) * w i k -
      κ i * (∑ k, star (v j k) * r i k - ∑ k, star (l j k) * w i k) =
      (μ j - κ i) * ∑ k, star (v j k) * r i k := by ring
  rw [hnum, mul_div_cancel_left₀ _ hsub]

/-- **Left unit-vector Loewner pencil identity**: `e_j ᵥ* (Ls - μ j • L) = star (l j) ᵥ* W_L`. -/
theorem single_vecMul_tangentialShiftedLoewner_sub_smul [Fintype qL] [DecidableEq qL]
    (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F) (r : qR → m → F)
    (w : qR → p → F) {j : qL} (hne : ∀ i, μ j ≠ κ i) :
    Pi.single j 1 ᵥ*
        (tangentialShiftedLoewner μ κ l v r w - μ j • tangentialLoewner μ κ l v r w) =
      star (l j) ᵥ* loewnerOutput w := by
  rw [single_vecMul, one_smul]
  ext i
  have hsub : μ j - κ i ≠ 0 := sub_ne_zero.2 (hne i)
  simp only [row_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tangentialShiftedLoewner_apply, tangentialLoewner_apply, vecMul, dotProduct,
    loewnerOutput_apply, Pi.star_apply, ← mul_div_assoc, ← sub_div]
  have hnum : μ j * ∑ k, star (v j k) * r i k - κ i * ∑ k, star (l j k) * w i k -
      μ j * (∑ k, star (v j k) * r i k - ∑ k, star (l j k) * w i k) =
      (μ j - κ i) * ∑ k, star (l j k) * w i k := by ring
  rw [hnum, mul_div_cancel_left₀ _ hsub]

/-- **Square right tangential Loewner interpolation** at `κ i`. -/
theorem pencilTransfer_tangentialLoewner_right {q : Type*} [Fintype q] [DecidableEq q]
    (μ κ : q → F) (l : q → p → F) (v r : q → m → F) (w : q → p → F) {i : q}
    (hne : ∀ j, μ j ≠ κ i)
    (hunit : IsUnit
      (tangentialShiftedLoewner μ κ l v r w - κ i • tangentialLoewner μ κ l v r w)) :
    pencilTransfer (-tangentialLoewner μ κ l v r w) (-tangentialShiftedLoewner μ κ l v r w)
        (loewnerInput v) (loewnerOutput w) (κ i) *ᵥ r i = w i := by
  set L := tangentialLoewner μ κ l v r w
  set Ls := tangentialShiftedLoewner μ κ l v r w
  have hpencil : κ i • (-L) - (-Ls) = Ls - κ i • L := by
    rw [smul_neg, sub_neg_eq_add, neg_add_eq_sub]
  have hres : (Ls - κ i • L)⁻¹ *ᵥ (loewnerInput v *ᵥ r i) = Pi.single i 1 := by
    rw [← tangentialShiftedLoewner_sub_smul_mulVec_single μ κ l v r w hne,
      inv_mulVec_cancel' hunit]
  rw [pencilTransfer_def, hpencil, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hres,
    mulVec_single_one]
  rfl

/-- **Square left tangential Loewner interpolation** at `μ j`. -/
theorem pencilTransfer_tangentialLoewner_left {q : Type*} [Fintype q] [DecidableEq q]
    (μ κ : q → F) (l : q → p → F) (v r : q → m → F) (w : q → p → F) {j : q}
    (hne : ∀ i, μ j ≠ κ i)
    (hunit : IsUnit
      (tangentialShiftedLoewner μ κ l v r w - μ j • tangentialLoewner μ κ l v r w)) :
    star (l j) ᵥ* pencilTransfer (-tangentialLoewner μ κ l v r w)
        (-tangentialShiftedLoewner μ κ l v r w) (loewnerInput v) (loewnerOutput w) (μ j) =
      star (v j) := by
  set L := tangentialLoewner μ κ l v r w
  set Ls := tangentialShiftedLoewner μ κ l v r w
  have hpencil : μ j • (-L) - (-Ls) = Ls - μ j • L := by
    rw [smul_neg, sub_neg_eq_add, neg_add_eq_sub]
  have hres : (star (l j) ᵥ* loewnerOutput w) ᵥ* (Ls - μ j • L)⁻¹ = Pi.single j 1 := by
    rw [← single_vecMul_tangentialShiftedLoewner_sub_smul μ κ l v r w hne,
      vecMul_inv_cancel' hunit]
  rw [pencilTransfer_def, hpencil, ← vecMul_vecMul, ← vecMul_vecMul, hres, single_vecMul, one_smul]
  rfl

end TangentialLoewner

/-! ### 2. Unitary-Column SVD Rank Truncation of Loewner Realizations -/

section SVDTruncation

variable {qL qR r m p F : Type*} [Fintype qL] [Fintype qR] [Fintype r] [Fintype m] [Fintype p]
  [DecidableEq r] [Field F] [StarRing F]

/-- **Right tangential interpolation under rank-preserving SVD / subspace truncation** of a
partitioned Loewner realization: if `V : Matrix qR r F` has unitary columns (`V.IsUnitaryCols`)
capturing the column ranges of `Lᴴ`, `Lsᴴ`, and `(loewnerOutput w)ᴴ`, `μ j ≠ κ i` for all `j`,
and the projected pencil `Wᴴ * (Ls - κ i • L) * V` is invertible, then the truncated Loewner
realization interpolates `w i` along `r_dir i` at `κ i`. -/
theorem tangentialLoewner_svd_truncation_interp_right
    (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F) (r_dir : qR → m → F)
    (w : qR → p → F) (W : Matrix qL r F) (V : Matrix qR r F)
    (hV : V.IsUnitaryCols)
    (hVL : LinearMap.range (tangentialLoewner μ κ l v r_dir w)ᴴ.mulVecLin ≤
      LinearMap.range V.mulVecLin)
    (hVLs : LinearMap.range (tangentialShiftedLoewner μ κ l v r_dir w)ᴴ.mulVecLin ≤
      LinearMap.range V.mulVecLin)
    (hVOut : LinearMap.range (loewnerOutput w)ᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin)
    {i : qR} (hne : ∀ j, μ j ≠ κ i)
    (hunit : IsUnit (Wᴴ * (tangentialShiftedLoewner μ κ l v r_dir w -
      κ i • tangentialLoewner μ κ l v r_dir w) * V)) :
    pencilTransfer (-(Wᴴ * tangentialLoewner μ κ l v r_dir w * V))
        (-(Wᴴ * tangentialShiftedLoewner μ κ l v r_dir w * V))
        (Wᴴ * loewnerInput v) (loewnerOutput w * V) (κ i) *ᵥ r_dir i = w i := by
  classical
  set L := tangentialLoewner μ κ l v r_dir w
  set Ls := tangentialShiftedLoewner μ κ l v r_dir w
  set W_L := loewnerOutput w
  have hright (M : Matrix qL qR F)
      (hM : LinearMap.range Mᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin) : M * V * Vᴴ = M := by
    have h2 := congrArg Matrix.conjTranspose
      (eq_mul_conjTranspose_mul_of_isUnitaryCols_of_range_le hV hM)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h2.symm
  have hWOut_right : W_L * V * Vᴴ = W_L := by
    have h2 := congrArg Matrix.conjTranspose
      (eq_mul_conjTranspose_mul_of_isUnitaryCols_of_range_le hV hVOut)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h2.symm
  have hpencil_eq : κ i • (-(Wᴴ * L * V)) - (-(Wᴴ * Ls * V)) = Wᴴ * (Ls - κ i • L) * V := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
      sub_neg_eq_add, neg_add_eq_sub]
  have hmul_e : (Wᴴ * (Ls - κ i • L) * V) *ᵥ (Vᴴ *ᵥ Pi.single i 1) =
      (Wᴴ * loewnerInput v) *ᵥ r_dir i := by
    calc (Wᴴ * (Ls - κ i • L) * V) *ᵥ (Vᴴ *ᵥ Pi.single i 1)
        = (Wᴴ * ((Ls - κ i • L) * V * Vᴴ)) *ᵥ Pi.single i 1 := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (Wᴴ * (Ls - κ i • L)) *ᵥ Pi.single i 1 := by
          have hsub : (Ls - κ i • L) * V * Vᴴ = Ls - κ i • L := by
            simp only [Matrix.sub_mul, Matrix.smul_mul, hright Ls hVLs, hright L hVL]
          rw [hsub]
      _ = Wᴴ *ᵥ ((Ls - κ i • L) *ᵥ Pi.single i 1) := (mulVec_mulVec _ _ _).symm
      _ = (Wᴴ * loewnerInput v) *ᵥ r_dir i := by
          rw [tangentialShiftedLoewner_sub_smul_mulVec_single μ κ l v r_dir w hne, mulVec_mulVec]
  have hres : (Wᴴ * (Ls - κ i • L) * V)⁻¹ *ᵥ ((Wᴴ * loewnerInput v) *ᵥ r_dir i) =
      Vᴴ *ᵥ Pi.single i 1 := by
    rw [← hmul_e, inv_mulVec_cancel' hunit]
  calc pencilTransfer (-(Wᴴ * L * V)) (-(Wᴴ * Ls * V)) (Wᴴ * loewnerInput v)
        (loewnerOutput w * V) (κ i) *ᵥ r_dir i
      = (W_L * V) *ᵥ ((Wᴴ * (Ls - κ i • L) * V)⁻¹ *ᵥ ((Wᴴ * loewnerInput v) *ᵥ r_dir i)) := by
        rw [pencilTransfer_def, hpencil_eq, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = (W_L * V * Vᴴ) *ᵥ Pi.single i 1 := by rw [hres, mulVec_mulVec]
    _ = w i := by rw [hWOut_right, mulVec_single_one]; rfl

/-- **Left tangential interpolation under rank-preserving SVD / subspace truncation** of a
partitioned Loewner realization: if `W : Matrix qL r F` has unitary columns (`W.IsUnitaryCols`)
capturing the column ranges of `L`, `Ls`, and `loewnerInput v`, `μ j ≠ κ i` for all `i`, and
the projected pencil `Wᴴ * (Ls - μ j • L) * V` is invertible, then the truncated Loewner
realization interpolates `star (v j)` along `star (l j)` at `μ j`. -/
theorem tangentialLoewner_svd_truncation_interp_left
    (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F) (r_dir : qR → m → F)
    (w : qR → p → F) (W : Matrix qL r F) (V : Matrix qR r F)
    (hW : W.IsUnitaryCols)
    (hWL : LinearMap.range (tangentialLoewner μ κ l v r_dir w).mulVecLin ≤
      LinearMap.range W.mulVecLin)
    (hWLs : LinearMap.range (tangentialShiftedLoewner μ κ l v r_dir w).mulVecLin ≤
      LinearMap.range W.mulVecLin)
    (hWIn : LinearMap.range (loewnerInput v).mulVecLin ≤ LinearMap.range W.mulVecLin)
    {j : qL} (hne : ∀ i, μ j ≠ κ i)
    (hunit : IsUnit (Wᴴ * (tangentialShiftedLoewner μ κ l v r_dir w -
      μ j • tangentialLoewner μ κ l v r_dir w) * V)) :
    star (l j) ᵥ* pencilTransfer (-(Wᴴ * tangentialLoewner μ κ l v r_dir w * V))
        (-(Wᴴ * tangentialShiftedLoewner μ κ l v r_dir w * V))
        (Wᴴ * loewnerInput v) (loewnerOutput w * V) (μ j) = star (v j) := by
  classical
  set L := tangentialLoewner μ κ l v r_dir w
  set Ls := tangentialShiftedLoewner μ κ l v r_dir w
  set V_L := loewnerInput v
  have hL_left : W * Wᴴ * L = L := by
    simpa only [Matrix.mul_assoc] using
      (eq_mul_conjTranspose_mul_of_isUnitaryCols_of_range_le hW hWL).symm
  have hLs_left : W * Wᴴ * Ls = Ls := by
    simpa only [Matrix.mul_assoc] using
      (eq_mul_conjTranspose_mul_of_isUnitaryCols_of_range_le hW hWLs).symm
  have hVIn_left : W * Wᴴ * V_L = V_L := by
    simpa only [Matrix.mul_assoc] using
      (eq_mul_conjTranspose_mul_of_isUnitaryCols_of_range_le hW hWIn).symm
  have hpencil_eq : μ j • (-(Wᴴ * L * V)) - (-(Wᴴ * Ls * V)) = Wᴴ * (Ls - μ j • L) * V := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
      sub_neg_eq_add, neg_add_eq_sub]
  have hmul_e : (Pi.single j 1 ᵥ* W) ᵥ* (Wᴴ * (Ls - μ j • L) * V) =
      star (l j) ᵥ* (loewnerOutput w * V) := by
    calc (Pi.single j 1 ᵥ* W) ᵥ* (Wᴴ * (Ls - μ j • L) * V)
        = Pi.single j 1 ᵥ* (W * Wᴴ * (Ls - μ j • L) * V) := by
          simp only [vecMul_vecMul, Matrix.mul_assoc]
      _ = (Pi.single j 1 ᵥ* (Ls - μ j • L)) ᵥ* V := by
          have hsub : W * Wᴴ * (Ls - μ j • L) = Ls - μ j • L := by
            simp only [Matrix.mul_sub, Matrix.mul_smul, hLs_left, hL_left]
          rw [hsub, ← vecMul_vecMul]
      _ = star (l j) ᵥ* (loewnerOutput w * V) := by
          rw [single_vecMul_tangentialShiftedLoewner_sub_smul μ κ l v r_dir w hne, vecMul_vecMul]
  have hres : (star (l j) ᵥ* (loewnerOutput w * V)) ᵥ* (Wᴴ * (Ls - μ j • L) * V)⁻¹ =
      Pi.single j 1 ᵥ* W := by
    rw [← hmul_e, vecMul_inv_cancel' hunit]
  calc star (l j) ᵥ* pencilTransfer (-(Wᴴ * L * V)) (-(Wᴴ * Ls * V)) (Wᴴ * V_L)
        (loewnerOutput w * V) (μ j)
      = ((star (l j) ᵥ* (loewnerOutput w * V)) ᵥ* (Wᴴ * (Ls - μ j • L) * V)⁻¹) ᵥ*
          (Wᴴ * V_L) := by
        rw [pencilTransfer_def, hpencil_eq, ← vecMul_vecMul,
          ← vecMul_vecMul (star (l j)) (loewnerOutput w * V)]
    _ = Pi.single j 1 ᵥ* (W * Wᴴ * V_L) := by rw [hres, vecMul_vecMul, ← Matrix.mul_assoc]
    _ = star (v j) := by rw [hVIn_left, single_vecMul, one_smul]; rfl

/-- **Bitangential interpolation under rank-preserving SVD / subspace truncation** of a
partitioned Loewner realization: if `W : Matrix qL r F` and `V : Matrix qR r F` have unitary
columns capturing the column ranges of `(L, Ls, loewnerInput v)` and
`(Lᴴ, Lsᴴ, (loewnerOutput w)ᴴ)` respectively, and both projected pencils are invertible, then the
truncated realization simultaneously satisfies right tangential interpolation at `κ i` and left
tangential interpolation at `μ j`. -/
theorem tangentialLoewner_svd_truncation_interp
    (μ : qL → F) (κ : qR → F) (l : qL → p → F) (v : qL → m → F) (r_dir : qR → m → F)
    (w : qR → p → F) (W : Matrix qL r F) (V : Matrix qR r F)
    (hW : W.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hWL : LinearMap.range (tangentialLoewner μ κ l v r_dir w).mulVecLin ≤
      LinearMap.range W.mulVecLin)
    (hWLs : LinearMap.range (tangentialShiftedLoewner μ κ l v r_dir w).mulVecLin ≤
      LinearMap.range W.mulVecLin)
    (hWIn : LinearMap.range (loewnerInput v).mulVecLin ≤ LinearMap.range W.mulVecLin)
    (hVL : LinearMap.range (tangentialLoewner μ κ l v r_dir w)ᴴ.mulVecLin ≤
      LinearMap.range V.mulVecLin)
    (hVLs : LinearMap.range (tangentialShiftedLoewner μ κ l v r_dir w)ᴴ.mulVecLin ≤
      LinearMap.range V.mulVecLin)
    (hVOut : LinearMap.range (loewnerOutput w)ᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin)
    {i : qR} {j : qL} (hneR : ∀ j', μ j' ≠ κ i) (hneL : ∀ i', μ j ≠ κ i')
    (hunitR : IsUnit (Wᴴ * (tangentialShiftedLoewner μ κ l v r_dir w -
      κ i • tangentialLoewner μ κ l v r_dir w) * V))
    (hunitL : IsUnit (Wᴴ * (tangentialShiftedLoewner μ κ l v r_dir w -
      μ j • tangentialLoewner μ κ l v r_dir w) * V)) :
    pencilTransfer (-(Wᴴ * tangentialLoewner μ κ l v r_dir w * V))
        (-(Wᴴ * tangentialShiftedLoewner μ κ l v r_dir w * V))
        (Wᴴ * loewnerInput v) (loewnerOutput w * V) (κ i) *ᵥ r_dir i = w i ∧
      star (l j) ᵥ* pencilTransfer (-(Wᴴ * tangentialLoewner μ κ l v r_dir w * V))
        (-(Wᴴ * tangentialShiftedLoewner μ κ l v r_dir w * V))
        (Wᴴ * loewnerInput v) (loewnerOutput w * V) (μ j) = star (v j) :=
  ⟨tangentialLoewner_svd_truncation_interp_right μ κ l v r_dir w W V hV hVL hVLs hVOut
      hneR hunitR,
   tangentialLoewner_svd_truncation_interp_left μ κ l v r_dir w W V hW hWL hWLs hWIn
      hneL hunitL⟩

end SVDTruncation

/-! ### 3. Conjugate-Pair Unitary Realification of Complex Loewner Realizations -/

section Realification

private lemma invSqrtTwo_sq :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, h2]

private lemma invSqrtTwo_sq' : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, invSqrtTwo_sq]

/-- The elementary `2 × 2` unitary complex-to-real transformation block
`(1 / √2) * [1, -i; 1, i]`. -/
noncomputable def loewnerRealifyTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j ↦
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (if j = 0 then 1 else if i = 0 then -Complex.I else Complex.I)

/-- Definitional expansion of `Matrix.loewnerRealifyTwo`. -/
theorem loewnerRealifyTwo_def :
    loewnerRealifyTwo =
      of fun i j ↦
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          (if j = 0 then 1 else if i = 0 then -Complex.I else Complex.I) :=
  rfl

@[simp, grind =]
theorem loewnerRealifyTwo_apply (i j : Fin 2) :
    loewnerRealifyTwo i j =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (if j = 0 then 1 else if i = 0 then -Complex.I else Complex.I) :=
  rfl

private lemma loewnerRealifyTwo_00 : loewnerRealifyTwo 0 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  simp [loewnerRealifyTwo_apply]

private lemma loewnerRealifyTwo_10 : loewnerRealifyTwo 1 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  simp [loewnerRealifyTwo_apply]

private lemma loewnerRealifyTwo_01 :
    loewnerRealifyTwo 0 1 = -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) := by
  simp [loewnerRealifyTwo_apply]

private lemma loewnerRealifyTwo_11 :
    loewnerRealifyTwo 1 1 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I := by
  simp [loewnerRealifyTwo_apply]

private lemma star_loewnerRealifyTwo_00 :
    star (loewnerRealifyTwo 0 0) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  rw [loewnerRealifyTwo_00]; simp [Complex.conj_ofReal]

private lemma star_loewnerRealifyTwo_10 :
    star (loewnerRealifyTwo 1 0) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  rw [loewnerRealifyTwo_10]; simp [Complex.conj_ofReal]

private lemma star_loewnerRealifyTwo_01 :
    star (loewnerRealifyTwo 0 1) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I := by
  rw [loewnerRealifyTwo_01]; simp [Complex.conj_ofReal]

private lemma star_loewnerRealifyTwo_11 :
    star (loewnerRealifyTwo 1 1) = -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) := by
  rw [loewnerRealifyTwo_11]; simp [Complex.conj_ofReal]

/-- Unitarity of the elementary `2 × 2` realification block: `J₂ᴴ * J₂ = 1`. -/
theorem loewnerRealifyTwo_conjTranspose_mul_self :
    loewnerRealifyTwoᴴ * loewnerRealifyTwo = 1 := by
  ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [loewnerRealifyTwo_apply, Complex.conj_ofReal]
  · ring_nf; rw [invSqrtTwo_sq']; norm_num
  · ring_nf; rw [invSqrtTwo_sq', Complex.I_sq]; norm_num

/-- Right unitarity of `Matrix.loewnerRealifyTwo`: `J₂ * J₂ᴴ = 1`. -/
theorem loewnerRealifyTwo_mul_conjTranspose_self :
    loewnerRealifyTwo * loewnerRealifyTwoᴴ = 1 := by
  ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [loewnerRealifyTwo_apply, Complex.conj_ofReal] <;>
    ring_nf <;> rw [Complex.I_sq, invSqrtTwo_sq'] <;> norm_num

/-- Block-diagonal unitary realification matrix `I_k ⊗ loewnerRealifyTwo` on `k × Fin 2`. -/
noncomputable def loewnerRealifyMatrix (k : Type*) [DecidableEq k] :
    Matrix (k × Fin 2) (k × Fin 2) ℂ :=
  of fun a b ↦ if a.1 = b.1 then loewnerRealifyTwo a.2 b.2 else 0

/-- Definitional expansion of `Matrix.loewnerRealifyMatrix`. -/
theorem loewnerRealifyMatrix_def (k : Type*) [DecidableEq k] :
    loewnerRealifyMatrix k =
      of fun a b ↦ if a.1 = b.1 then loewnerRealifyTwo a.2 b.2 else 0 := rfl

@[simp, grind =]
theorem loewnerRealifyMatrix_apply {k : Type*} [DecidableEq k] (a b : k × Fin 2) :
    loewnerRealifyMatrix k a b = if a.1 = b.1 then loewnerRealifyTwo a.2 b.2 else 0 := rfl

/-- Left unitarity of `Matrix.loewnerRealifyMatrix`: `Jᴴ * J = 1`. -/
theorem loewnerRealifyMatrix_conjTranspose_mul_self (k : Type*) [Fintype k] [DecidableEq k] :
    (loewnerRealifyMatrix k)ᴴ * loewnerRealifyMatrix k = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, loewnerRealifyMatrix_apply, apply_ite star, star_zero]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have h2 := congrFun (congrFun loewnerRealifyTwo_conjTranspose_mul_self a) b
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h2
    · intro c _ hci; simp [hci]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.one_apply_ne (by simp [hij])]
    exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hci : c = i
      · subst hci; simp [hij]
      · simp [hci]

/-- Right unitarity of `Matrix.loewnerRealifyMatrix`: `J * Jᴴ = 1`. -/
theorem loewnerRealifyMatrix_mul_conjTranspose_self (k : Type*) [Fintype k] [DecidableEq k] :
    loewnerRealifyMatrix k * (loewnerRealifyMatrix k)ᴴ = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, loewnerRealifyMatrix_apply, apply_ite star, star_zero]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have h2 := congrFun (congrFun loewnerRealifyTwo_mul_conjTranspose_self a) b
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h2
    · intro c _ hci; simp [Ne.symm hci]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.one_apply_ne (by simp [hij])]
    exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hic : i = c
      · subst hic; simp [Ne.symm hij]
      · simp [hic]

/-- Unitary-column status of `Matrix.loewnerRealifyMatrix`. -/
theorem isUnitaryCols_loewnerRealifyMatrix (k : Type*) [Fintype k] [DecidableEq k] :
    (loewnerRealifyMatrix k).IsUnitaryCols :=
  (isUnitaryCols_iff).2 (loewnerRealifyMatrix_conjTranspose_mul_self k)

/-- Invertibility of `Matrix.loewnerRealifyMatrix` with inverse `(loewnerRealifyMatrix k)ᴴ`. -/
theorem isUnit_loewnerRealifyMatrix (k : Type*) [Fintype k] [DecidableEq k] :
    IsUnit (loewnerRealifyMatrix k) :=
  (isUnit_iff_exists_inv).2
    ⟨(loewnerRealifyMatrix k)ᴴ, loewnerRealifyMatrix_mul_conjTranspose_self k⟩

/-- **Transfer-function invariance under unitary realification**: for any realization
`(E, A, B, C)` on `k × Fin 2` and any `s : ℂ`, the realified realization
`(Jᴴ * E * J, Jᴴ * A * J, Jᴴ * B, C * J)` has the exact same transfer function. -/
theorem pencilTransfer_loewnerRealifyMatrix {k m p : Type*} [Fintype k] [DecidableEq k]
    (E A : Matrix (k × Fin 2) (k × Fin 2) ℂ) (B : Matrix (k × Fin 2) m ℂ)
    (C : Matrix p (k × Fin 2) ℂ) (s : ℂ) :
    let J := loewnerRealifyMatrix k
    pencilTransfer (Jᴴ * E * J) (Jᴴ * A * J) (Jᴴ * B) (C * J) s =
      pencilTransfer E A B C s := by
  intro J
  have hJJH : J * Jᴴ = 1 := loewnerRealifyMatrix_mul_conjTranspose_self k
  have hJHJ : Jᴴ * J = 1 := loewnerRealifyMatrix_conjTranspose_mul_self k
  have hP : s • (Jᴴ * E * J) - Jᴴ * A * J = Jᴴ * (s • E - A) * J := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [pencilTransfer_def, pencilTransfer_def, hP]
  by_cases hM : IsUnit (s • E - A)
  · have hMdet : IsUnit (s • E - A).det := (isUnit_iff_isUnit_det _).1 hM
    have hinv : (Jᴴ * (s • E - A) * J)⁻¹ = Jᴴ * (s • E - A)⁻¹ * J := by
      refine Matrix.inv_eq_right_inv ?_
      calc (Jᴴ * (s • E - A) * J) * (Jᴴ * (s • E - A)⁻¹ * J)
          = Jᴴ * ((s • E - A) * ((J * Jᴴ) * (s • E - A)⁻¹)) * J := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hJJH, Matrix.one_mul, Matrix.mul_nonsing_inv _ hMdet, Matrix.mul_one, hJHJ]
    rw [hinv]
    calc (C * J) * (Jᴴ * (s • E - A)⁻¹ * J) * (Jᴴ * B)
        = C * (J * Jᴴ) * (s • E - A)⁻¹ * (J * Jᴴ) * B := by simp only [Matrix.mul_assoc]
      _ = C * (s • E - A)⁻¹ * B := by rw [hJJH, Matrix.mul_one, Matrix.mul_one]
  · have hM_ndet : ¬ IsUnit (s • E - A).det := mt (isUnit_iff_isUnit_det _).2 hM
    have hP_ndet : ¬ IsUnit (Jᴴ * (s • E - A) * J).det := by
      rw [det_mul, det_mul, IsUnit.mul_iff, IsUnit.mul_iff]
      exact fun ⟨⟨_, hMd⟩, _⟩ ↦ hM_ndet hMd
    rw [nonsing_inv_apply_not_isUnit _ hP_ndet, nonsing_inv_apply_not_isUnit _ hM_ndet]
    simp

private lemma im_zero_of_conj_pair {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] (M : Matrix (k × Fin 2) (l × Fin 2) ℂ)
    (h11 : ∀ i j, M (i, 1) (j, 1) = star (M (i, 0) (j, 0)))
    (h10 : ∀ i j, M (i, 1) (j, 0) = star (M (i, 0) (j, 1)))
    (a : k × Fin 2) (b : l × Fin 2) :
    (((loewnerRealifyMatrix k)ᴴ * M * loewnerRealifyMatrix l) a b).im = 0 := by
  obtain ⟨i, ai⟩ := a
  obtain ⟨j, bj⟩ := b
  have hentry (x y : Fin 2) :
      ((loewnerRealifyMatrix k)ᴴ * M * loewnerRealifyMatrix l) (i, x) (j, y) =
        ∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c x) * M (i, c) (j, d)) *
          loewnerRealifyTwo d y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [loewnerRealifyMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      dsimp only
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [conjTranspose_apply, loewnerRealifyMatrix_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro c _ hci
        refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
        simp only [conjTranspose_apply, loewnerRealifyMatrix_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hci, star_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro d _ hdj
      refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
      simp only [loewnerRealifyMatrix_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  suffices h : ∀ x y : Fin 2,
      (∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c x) * M (i, c) (j, d)) *
        loewnerRealifyTwo d y).im = 0 by
    rw [hentry ai bj]; exact h ai bj
  have hsum (x y : Fin 2) :
      ∑ d : Fin 2, (∑ c : Fin 2, star (loewnerRealifyTwo c x) * M (i, c) (j, d)) *
        loewnerRealifyTwo d y =
      (star (loewnerRealifyTwo 0 x) * M (i, 0) (j, 0) +
        star (loewnerRealifyTwo 1 x) * star (M (i, 0) (j, 1))) * loewnerRealifyTwo 0 y +
      (star (loewnerRealifyTwo 0 x) * M (i, 0) (j, 1) +
        star (loewnerRealifyTwo 1 x) * star (M (i, 0) (j, 0))) * loewnerRealifyTwo 1 y := by
    simp only [Fin.sum_univ_two, h10, h11]
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [hsum, star_loewnerRealifyTwo_00, star_loewnerRealifyTwo_10, loewnerRealifyTwo_00,
      loewnerRealifyTwo_10]
    have hreal :
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * M (i, 0) (j, 0) +
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * star (M (i, 0) (j, 1))) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) +
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * M (i, 0) (j, 1) +
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * star (M (i, 0) (j, 0))) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
        (2 : ℂ)⁻¹ * ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) +
          (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) := by
      calc _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) +
              (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) := by ring
        _ = (2 : ℂ)⁻¹ * ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) +
            (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) := by rw [invSqrtTwo_sq]
    rw [hreal]; simp [Complex.add_im]
  · rw [hsum, star_loewnerRealifyTwo_00, star_loewnerRealifyTwo_10, loewnerRealifyTwo_01,
      loewnerRealifyTwo_11]
    have hreal :
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * M (i, 0) (j, 0) +
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * star (M (i, 0) (j, 1))) *
            -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) +
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * M (i, 0) (j, 1) +
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * star (M (i, 0) (j, 0))) *
            (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) =
        (2 : ℂ)⁻¹ * (-(Complex.I * (M (i, 0) (j, 0) - star (M (i, 0) (j, 0)))) +
          Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) := by
      calc _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            (-(Complex.I * (M (i, 0) (j, 0) - star (M (i, 0) (j, 0)))) +
              Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) := by ring
        _ = (2 : ℂ)⁻¹ * (-(Complex.I * (M (i, 0) (j, 0) - star (M (i, 0) (j, 0)))) +
            Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) := by rw [invSqrtTwo_sq]
    rw [hreal]; simp [Complex.sub_im]
  · rw [hsum, star_loewnerRealifyTwo_01, star_loewnerRealifyTwo_11, loewnerRealifyTwo_00,
      loewnerRealifyTwo_10]
    have hreal :
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I * M (i, 0) (j, 0) +
            -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) * star (M (i, 0) (j, 1))) *
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) +
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I * M (i, 0) (j, 1) +
            -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) * star (M (i, 0) (j, 0))) *
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
        (2 : ℂ)⁻¹ * (Complex.I * (M (i, 0) (j, 0) - star (M (i, 0) (j, 0))) +
          Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) := by
      calc _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            (Complex.I * (M (i, 0) (j, 0) - star (M (i, 0) (j, 0))) +
              Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) := by ring
        _ = (2 : ℂ)⁻¹ * (Complex.I * (M (i, 0) (j, 0) - star (M (i, 0) (j, 0))) +
            Complex.I * (M (i, 0) (j, 1) - star (M (i, 0) (j, 1)))) := by rw [invSqrtTwo_sq]
    rw [hreal]; simp [Complex.sub_im]
  · rw [hsum, star_loewnerRealifyTwo_01, star_loewnerRealifyTwo_11, loewnerRealifyTwo_01,
      loewnerRealifyTwo_11]
    have hreal :
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I * M (i, 0) (j, 0) +
            -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) * star (M (i, 0) (j, 1))) *
            -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) +
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I * M (i, 0) (j, 1) +
            -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) * star (M (i, 0) (j, 0))) *
            (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) =
        (2 : ℂ)⁻¹ * ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) -
          (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) := by
      calc _ = -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            (Complex.I * Complex.I) *
            ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) -
              (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) := by ring
        _ = (2 : ℂ)⁻¹ * ((M (i, 0) (j, 0) + star (M (i, 0) (j, 0))) -
            (M (i, 0) (j, 1) + star (M (i, 0) (j, 1)))) := by
          rw [invSqrtTwo_sq, Complex.I_mul_I]; ring
    rw [hreal]; simp [Complex.add_im]

/-- **Exact realification of conjugate-pair Loewner realizations**: for complex-conjugate paired
interpolation data `(μ, κ, l, v, r_dir, w)` indexed by `k × Fin 2` (with `(i, 1)` the complex
conjugate of `(i, 0)`), the unitary coordinate transformation `J = loewnerRealifyMatrix k` yields
a purely real descriptor realization `(-Jᴴ * L * J, -Jᴴ * Ls * J, Jᴴ * V_L, W_L * J)` whose
entries all have imaginary part `0` and whose transfer function equals
`pencilTransfer (-L) (-Ls) V_L W_L` everywhere on `ℂ`. -/
theorem tangentialLoewner_realify_eq_map_ofReal {k m p : Type*} [Fintype k] [Fintype m] [Fintype p]
    [DecidableEq k] (μ κ : k × Fin 2 → ℂ) (l : k × Fin 2 → p → ℂ) (v r_dir : k × Fin 2 → m → ℂ)
    (w : k × Fin 2 → p → ℂ)
    (hμ : ∀ i, μ (i, 1) = star (μ (i, 0))) (hκ : ∀ i, κ (i, 1) = star (κ (i, 0)))
    (hl : ∀ i c, l (i, 1) c = star (l (i, 0) c)) (hv : ∀ i c, v (i, 1) c = star (v (i, 0) c))
    (hr : ∀ i c, r_dir (i, 1) c = star (r_dir (i, 0) c))
    (hw : ∀ i c, w (i, 1) c = star (w (i, 0) c)) :
    let J := loewnerRealifyMatrix k
    let L := tangentialLoewner μ κ l v r_dir w
    let Ls := tangentialShiftedLoewner μ κ l v r_dir w
    let V_L := loewnerInput v
    let W_L := loewnerOutput w
    (∀ a b, ((-Jᴴ * L * J) a b).im = 0) ∧
      (∀ a b, ((-Jᴴ * Ls * J) a b).im = 0) ∧
      (∀ a c, ((Jᴴ * V_L) a c).im = 0) ∧
      (∀ c b, ((W_L * J) c b).im = 0) ∧
      ∀ s : ℂ, pencilTransfer (-(Jᴴ * L * J)) (-(Jᴴ * Ls * J)) (Jᴴ * V_L) (W_L * J) s =
        pencilTransfer (-L) (-Ls) V_L W_L s := by
  intro J L Ls V_L W_L
  have hL11 : ∀ i j, L (i, 1) (j, 1) = star (L (i, 0) (j, 0)) := fun i j ↦ by
    simp only [L, tangentialLoewner_apply, hμ, hκ, dotProduct, Pi.star_apply, hl, hv, hr, hw,
      star_div₀, star_sub, star_sum, star_mul', star_star]
  have hL10 : ∀ i j, L (i, 1) (j, 0) = star (L (i, 0) (j, 1)) := fun i j ↦ by
    simp only [L, tangentialLoewner_apply, hμ, hκ, dotProduct, Pi.star_apply, hl, hv, hr, hw,
      star_div₀, star_sub, star_sum, star_mul', star_star]
  have hLs11 : ∀ i j, Ls (i, 1) (j, 1) = star (Ls (i, 0) (j, 0)) := fun i j ↦ by
    simp only [Ls, tangentialShiftedLoewner_apply, hμ, hκ, dotProduct, Pi.star_apply, hl, hv, hr,
      hw, star_div₀, star_sub, star_sum, star_mul', star_star]
  have hLs10 : ∀ i j, Ls (i, 1) (j, 0) = star (Ls (i, 0) (j, 1)) := fun i j ↦ by
    simp only [Ls, tangentialShiftedLoewner_apply, hμ, hκ, dotProduct, Pi.star_apply, hl, hv, hr,
      hw, star_div₀, star_sub, star_sum, star_mul', star_star]
  have hE_im : ∀ a b, ((-Jᴴ * L * J) a b).im = 0 := fun a b ↦ by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, Complex.neg_im,
      im_zero_of_conj_pair L hL11 hL10 a b, neg_zero]
  have hA_im : ∀ a b, ((-Jᴴ * Ls * J) a b).im = 0 := fun a b ↦ by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, Complex.neg_im,
      im_zero_of_conj_pair Ls hLs11 hLs10 a b, neg_zero]
  have hB_im : ∀ a c, ((Jᴴ * V_L) a c).im = 0 := fun ⟨i, ai⟩ c ↦ by
    have hsum (x : Fin 2) : (Jᴴ * V_L) (i, x) c =
        star (loewnerRealifyTwo 0 x) * star (v (i, 0) c) +
          star (loewnerRealifyTwo 1 x) * v (i, 0) c := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [J, V_L, Fin.sum_univ_two, conjTranspose_apply, loewnerRealifyMatrix_apply,
          ↓reduceIte, loewnerInput_apply, hv, star_star]
      · intro y _ hyi
        simp only [J, Fin.sum_univ_two, conjTranspose_apply, loewnerRealifyMatrix_apply, hyi,
          ↓reduceIte, star_zero, zero_mul, add_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    suffices h : ∀ x : Fin 2, (star (loewnerRealifyTwo 0 x) * star (v (i, 0) c) +
        star (loewnerRealifyTwo 1 x) * v (i, 0) c).im = 0 by
      rw [hsum ai]; exact h ai
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [star_loewnerRealifyTwo_00, star_loewnerRealifyTwo_10, ← mul_add, Complex.mul_im]
      simp [Complex.add_im]
    · rw [star_loewnerRealifyTwo_01, star_loewnerRealifyTwo_11]
      have h : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I * star (v (i, 0) c) +
          -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) * v (i, 0) c =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
            (Complex.I * (star (v (i, 0) c) - v (i, 0) c)) := by
        ring
      rw [h, Complex.mul_im]; simp [Complex.sub_im]
  have hC_im : ∀ c b, ((W_L * J) c b).im = 0 := fun c ⟨j, bj⟩ ↦ by
    have hsum (y : Fin 2) : (W_L * J) c (j, y) =
        w (j, 0) c * loewnerRealifyTwo 0 y + star (w (j, 0) c) * loewnerRealifyTwo 1 y := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp only [J, W_L, Fin.sum_univ_two, loewnerRealifyMatrix_apply, ↓reduceIte,
          loewnerOutput_apply, hw]
      · intro y' _ hyj
        simp only [J, Fin.sum_univ_two, loewnerRealifyMatrix_apply, hyj, ↓reduceIte, mul_zero,
          add_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    suffices h : ∀ y : Fin 2, (w (j, 0) c * loewnerRealifyTwo 0 y +
        star (w (j, 0) c) * loewnerRealifyTwo 1 y).im = 0 by
      rw [hsum bj]; exact h bj
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [loewnerRealifyTwo_00, loewnerRealifyTwo_10, ← add_mul,
        mul_comm _ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), Complex.mul_im]
      simp [Complex.add_im]
    · rw [loewnerRealifyTwo_01, loewnerRealifyTwo_11]
      have h : w (j, 0) c * -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) +
          star (w (j, 0) c) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
            (Complex.I * (star (w (j, 0) c) - w (j, 0) c)) := by
        ring
      rw [h, Complex.mul_im]; simp [Complex.sub_im]
  refine ⟨hE_im, hA_im, hB_im, hC_im, fun s ↦ ?_⟩
  simpa only [Matrix.neg_mul, Matrix.mul_neg] using
    pencilTransfer_loewnerRealifyMatrix (-L) (-Ls) V_L W_L s

end Realification

/-! ### 4. Concrete `Fin 2` Positive & Generalized-Eigenvalue Sharpness Witnesses -/

section Witnesses

private lemma isUnit_diagonal_two {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b]) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
  exact (mul_ne_zero ha hb).isUnit

private lemma inv_diagonal_two {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

/-- **Positive `Fin 2` witness** over `ℂ` jointly inhabiting right and left tangential Loewner
interpolation at disjoint nodes `μ = ![0, 1]` and `κ = ![2, 3]` with invertible pencils. -/
theorem tangentialLoewner_witness_fin_two :
    let e₀ : Fin 2 → ℂ := ![1, 0]
    let e₁ : Fin 2 → ℂ := ![0, 1]
    let μ : Fin 2 → ℂ := ![0, 1]
    let κ : Fin 2 → ℂ := ![2, 3]
    let dir : Fin 2 → Fin 2 → ℂ := ![e₀, e₁]
    let v_data : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, (4 : ℂ)⁻¹]]
    let w_data : Fin 2 → Fin 2 → ℂ := ![![(5 : ℂ)⁻¹, 0], ![0, (6 : ℂ)⁻¹]]
    let L := tangentialLoewner μ κ dir v_data dir w_data
    let Ls := tangentialShiftedLoewner μ κ dir v_data dir w_data
    (∀ i : Fin 2, IsUnit (Ls - κ i • L) ∧
      pencilTransfer (-L) (-Ls) (loewnerInput v_data) (loewnerOutput w_data) (κ i) *ᵥ dir i =
        w_data i) ∧
    (∀ j : Fin 2, IsUnit (Ls - μ j • L) ∧
      star (dir j) ᵥ*
        pencilTransfer (-L) (-Ls) (loewnerInput v_data) (loewnerOutput w_data) (μ j) =
        star (v_data j)) := by
  intro e₀ e₁ μ κ dir v_data w_data L Ls
  have hne : ∀ j i : Fin 2, μ j ≠ κ i := by intro j i; fin_cases j <;> fin_cases i <;> simp [μ, κ]
  have hL_eq : L = diagonal ![-(2 / 5 : ℂ), -(1 / 24 : ℂ)] := by
    ext j i; fin_cases j <;> fin_cases i <;>
      simp [L, tangentialLoewner, μ, κ, dir, v_data, w_data, e₀, e₁, dotProduct, map_ofNat]
    all_goals norm_num
  have hLs_eq : Ls = diagonal ![(1 / 5 : ℂ), (1 / 8 : ℂ)] := by
    ext j i; fin_cases j <;> fin_cases i <;>
      simp [Ls, tangentialShiftedLoewner, μ, κ, dir, v_data, w_data, e₀, e₁, dotProduct, map_ofNat]
    norm_num
  have hLs_κ : ∀ i : Fin 2, IsUnit (Ls - κ i • L) := by
    rw [Fin.forall_fin_two]; constructor
    · have hEq : Ls - κ 0 • L = diagonal ![(1 : ℂ), 5 / 24] := by
        rw [hLs_eq, hL_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp [κ] <;> norm_num
      exact hEq ▸ isUnit_diagonal_two (by norm_num) (by norm_num)
    · have hEq : Ls - κ 1 • L = diagonal ![(7 / 5 : ℂ), 1 / 4] := by
        rw [hLs_eq, hL_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp [κ] <;> norm_num
      exact hEq ▸ isUnit_diagonal_two (by norm_num) (by norm_num)
  have hLs_μ : ∀ j : Fin 2, IsUnit (Ls - μ j • L) := by
    rw [Fin.forall_fin_two]; constructor
    · have hEq : Ls - μ 0 • L = diagonal ![(1 / 5 : ℂ), 1 / 8] := by
        rw [hLs_eq, hL_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp [μ]
      exact hEq ▸ isUnit_diagonal_two (by norm_num) (by norm_num)
    · have hEq : Ls - μ 1 • L = diagonal ![(3 / 5 : ℂ), 1 / 6] := by
        rw [hLs_eq, hL_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp [μ] <;> norm_num
      exact hEq ▸ isUnit_diagonal_two (by norm_num) (by norm_num)
  exact ⟨fun i ↦ ⟨hLs_κ i, pencilTransfer_tangentialLoewner_right μ κ dir v_data dir w_data
      (fun j ↦ hne j i) (hLs_κ i)⟩,
    fun j ↦ ⟨hLs_μ j, pencilTransfer_tangentialLoewner_left μ κ dir v_data dir w_data
      (fun i ↦ hne j i) (hLs_μ j)⟩⟩

/-- **Sharpness `Fin 2` witness (generalized-eigenvalue failure of Loewner interpolation)**: `L =
diagonal ![-1, 1]` is invertible and `Ls - s • L` is invertible at `κ 0, κ 1, μ 1`, whereas `μ 0 =
0` is a generalized eigenvalue (`¬IsUnit (Ls - μ 0 • L)`) and left tangential interpolation fails
both at `μ 0` and across all regular points `s ∉ {0, 6}`. -/
theorem not_tangentialLoewner_interp_at_eigenvalue_witness_fin_two :
    let μ : Fin 2 → ℝ := ![0, 1]
    let κ : Fin 2 → ℝ := ![2, 3]
    let l : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let r : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let v : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 3]]
    let w : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 5]]
    let L := tangentialLoewner μ κ l v r w
    let Ls := tangentialShiftedLoewner μ κ l v r w
    (∀ j i : Fin 2, μ j ≠ κ i) ∧ IsUnit L ∧ IsUnit (Ls - κ 0 • L) ∧ IsUnit (Ls - κ 1 • L) ∧
      IsUnit (Ls - μ 1 • L) ∧ ¬ IsUnit (Ls - μ 0 • L) ∧
      star (l 0) ᵥ* pencilTransfer (-L) (-Ls) (loewnerInput v) (loewnerOutput w) (μ 0) ≠
        star (v 0) ∧
      ∀ s : ℝ, s ≠ 0 → s ≠ 6 → IsUnit (Ls - s • L) ∧
        star (l 0) ᵥ* pencilTransfer (-L) (-Ls) (loewnerInput v) (loewnerOutput w) s = 0 ∧
        star (l 0) ᵥ* pencilTransfer (-L) (-Ls) (loewnerInput v) (loewnerOutput w) s ≠
          star (v 0) := by
  intro μ κ l r v w L Ls
  have hne : ∀ j i : Fin 2, μ j ≠ κ i := by intro j i; fin_cases j <;> fin_cases i <;> simp [μ, κ]
  have hL_eq : L = diagonal ![-1, 1] := by
    ext j i; (fin_cases j <;> fin_cases i <;>
      simp [L, tangentialLoewner, μ, κ, l, r, v, w, dotProduct]); norm_num
  have hLs_eq : Ls = diagonal ![0, 6] := by
    ext j i; (fin_cases j <;> fin_cases i <;>
      simp [Ls, tangentialShiftedLoewner, μ, κ, l, r, v, w, dotProduct]); norm_num
  have hL_unit : IsUnit L := hL_eq ▸ isUnit_diagonal_two (by norm_num) (by norm_num)
  have hpencil_eq (s : ℝ) : Ls - s • L = diagonal ![s, 6 - s] := by
    rw [hLs_eq, hL_eq]; ext j i; fin_cases j <;> fin_cases i <;> simp
  have hκ0 : IsUnit (Ls - κ 0 • L) := by
    rw [hpencil_eq]; exact isUnit_diagonal_two (by simp [κ]) (by simp [κ]; norm_num)
  have hκ1 : IsUnit (Ls - κ 1 • L) := by
    rw [hpencil_eq]; exact isUnit_diagonal_two (by simp [κ]) (by simp [κ]; norm_num)
  have hμ1 : IsUnit (Ls - μ 1 • L) := by
    rw [hpencil_eq]; exact isUnit_diagonal_two (by simp [μ]) (by simp [μ]; norm_num)
  have hnot_μ0 : ¬ IsUnit (Ls - μ 0 • L) := by
    rw [hpencil_eq, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; simp [μ]
  have hv0_ne : (0 : Fin 2 → ℝ) ≠ star (v 0) := fun h0 ↦ by
    have := congrFun h0 0; simp [v] at this
  have hfail_μ0 : star (l 0) ᵥ* pencilTransfer (-L) (-Ls) (loewnerInput v) (loewnerOutput w)
      (μ 0) ≠ star (v 0) := by
    have hndet : ¬ IsUnit (μ 0 • (-L) - (-Ls)).det := by
      rw [smul_neg, sub_neg_eq_add, neg_add_eq_sub]; exact mt (isUnit_iff_isUnit_det _).2 hnot_μ0
    rw [pencilTransfer_def, nonsing_inv_apply_not_isUnit _ hndet]; simpa using hv0_ne
  refine ⟨hne, hL_unit, hκ0, hκ1, hμ1, hnot_μ0, hfail_μ0, fun s hs0 hs6 ↦ ?_⟩
  have hs6' : 6 - s ≠ 0 := sub_ne_zero.2 hs6.symm
  have hs_unit : IsUnit (Ls - s • L) := hpencil_eq s ▸ isUnit_diagonal_two hs0 hs6'
  have hzero : star (l 0) ᵥ* pencilTransfer (-L) (-Ls) (loewnerInput v) (loewnerOutput w) s = 0 :=
      by
    have hp : s • (-L) - (-Ls) = diagonal ![s, 6 - s] := by
      rw [smul_neg, sub_neg_eq_add, neg_add_eq_sub, hpencil_eq]
    rw [pencilTransfer_def, hp, inv_diagonal_two hs0 hs6']
    ext k; fin_cases k <;> simp [l, v, w, loewnerInput, loewnerOutput, vecMul, dotProduct,
      Matrix.mul_apply]
  exact ⟨hs_unit, hzero, hzero ▸ hv0_ne⟩

end Witnesses

end Matrix

