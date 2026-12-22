module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.LinearAlgebra.Matrix.Permutation

import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Column-Permuted QR Factorization and Adjacent-Swap Givens Reflections

This module develops positive-diagonal column-permuted QR factorizations `R * P_σ = Q * R'` over
`ℝ` and planar Givens reflections preserving strict diagonal positivity under adjacent column swaps,
together with the three LLL adjacent-swap identities and local diagonal spread bounds inside
`namespace Matrix`.

## Main declarations

* `Matrix.IsUpperTriangularPosDiag`: upper-triangular real square matrices with strictly positive
  diagonal (`det_pos`, `isUnit_det`, `rank_eq`, `inv`).
* `Matrix.transpose_permMatrixHom_mulVec`, `Matrix.permMatrixHom_mulVec`,
  `Matrix.permMatrixHom_mem_unitaryGroup`: column-permutation API.
* `Matrix.qrPermOrth`, `Matrix.qrPermFactor`, `Matrix.mul_permMatrixHom_eq_qrPermOrth_mul`,
  `Matrix.qrPermFactor_unique`, `Matrix.qrPermFactor_refl`, `Matrix.qrPermFactor_mul`,
  `Matrix.prod_diag_qrPermFactor`: canonical positive-diagonal column-permuted QR factorization.
* `Matrix.givensReflect`, `Matrix.qrPermFactor_adjSwap_eq_givensReflect_mul`,
  `Matrix.qrPermFactor_adjSwap_diag_left`, `Matrix.qrPermFactor_adjSwap_diag_right`,
  `Matrix.qrPermFactor_adjSwap_sq_left`, `Matrix.qrPermFactor_adjSwap_sq_sum_right`,
  `Matrix.qrPermFactor_adjSwap_diag_mul`, `Matrix.min_diag_adjSwap_le`,
  `Matrix.max_diag_adjSwap_le`: planar Givens reflections and adjacent-swap LLL identities.

## References

* Xiao-Wen Chang, Yingzi XU, *Success probability of the $L_0$-regularized box-constrained Babai
  point and column permutation strategies*, arXiv:2401.15815 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace Matrix

private lemma star_eq_transpose_real {n : Type*} (A : Matrix n n ℝ) : star A = Aᵀ := by ext; rfl

private lemma transpose_mul_self_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ unitaryGroup n ℝ) : Qᵀ * Q = 1 :=
  star_eq_transpose_real Q ▸ mem_unitaryGroup_iff'.mp hQ

private lemma mul_transpose_self_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ unitaryGroup n ℝ) : Q * Qᵀ = 1 :=
  star_eq_transpose_real Q ▸ mem_unitaryGroup_iff.mp hQ

private lemma mem_unitaryGroup_of_isUnitaryCols {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) : Q ∈ unitaryGroup (Fin n) ℝ :=
  mem_unitaryGroup_iff'.mpr (by rwa [star_eq_conjTranspose, ← isUnitaryCols_iff])

private lemma sqrt_add_sq_pos (a : ℝ) {b : ℝ} (hb : 0 < b) : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos hb))

/-! ### 1. Upper-triangular matrices with strictly positive diagonal -/

section UpperTriangularPosDiag

/-- A square real matrix `R : Matrix (Fin n) (Fin n) ℝ` is *upper triangular with strictly
positive diagonal* if `R.IsUpperTriangular` and `0 < R i i` for every `i : Fin n`. -/
def IsUpperTriangularPosDiag {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.IsUpperTriangular ∧ ∀ i : Fin n, 0 < R i i

/-- Definitional unfolding of `Matrix.IsUpperTriangularPosDiag`. -/
theorem isUpperTriangularPosDiag_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    R.IsUpperTriangularPosDiag ↔ R.IsUpperTriangular ∧ ∀ i : Fin n, 0 < R i i := Iff.rfl

/-- Simplification characterization of `Matrix.IsUpperTriangularPosDiag`. -/
@[simp, grind =] theorem isUpperTriangularPosDiag_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R.IsUpperTriangularPosDiag ↔ R.IsUpperTriangular ∧ ∀ i : Fin n, 0 < R i i := Iff.rfl

/-- An upper-triangular positive-diagonal matrix is upper triangular. -/
theorem IsUpperTriangularPosDiag.isUpperTriangular {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : R.IsUpperTriangular := hR.1

/-- Every diagonal entry of an upper-triangular positive-diagonal matrix is strictly positive. -/
theorem IsUpperTriangularPosDiag.diag_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (i : Fin n) : 0 < R i i := hR.2 i

/-- The identity matrix is upper triangular with strictly positive diagonal. -/
theorem isUpperTriangularPosDiag_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangularPosDiag :=
  ⟨blockTriangular_one, fun _ ↦ by simp⟩

/-- Upper-triangular positive-diagonal matrices are closed under multiplication. -/
theorem IsUpperTriangularPosDiag.mul {n : ℕ} {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : R₁.IsUpperTriangularPosDiag) (h₂ : R₂.IsUpperTriangularPosDiag) :
    (R₁ * R₂).IsUpperTriangularPosDiag :=
  ⟨h₁.1.mul h₂.1, fun i ↦ by
    rw [mul_apply_diag_of_isUpperTriangular h₁.1 h₂.1]; exact mul_pos (h₁.2 i) (h₂.2 i)⟩

/-- The determinant of an upper-triangular positive-diagonal matrix is strictly positive. -/
theorem IsUpperTriangularPosDiag.det_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : 0 < R.det :=
  (det_of_isUpperTriangular hR.1).symm ▸ Finset.prod_pos fun i _ ↦ hR.2 i

/-- The determinant of an upper-triangular positive-diagonal matrix is a unit in `ℝ`. -/
theorem IsUpperTriangularPosDiag.isUnit_det {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'

/-- An upper-triangular positive-diagonal matrix is invertible in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsUpperTriangularPosDiag.isUnit {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : IsUnit R :=
  (Matrix.isUnit_iff_isUnit_det R).mpr hR.isUnit_det

/-- An upper-triangular positive-diagonal `n × n` matrix has full rank `n`. -/
theorem IsUpperTriangularPosDiag.rank_eq {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : R.rank = n := by
  simpa only [Fintype.card_fin] using rank_of_isUnit R hR.isUnit

/-- The inverse of an upper-triangular positive-diagonal matrix is upper triangular with
strictly positive diagonal. -/
theorem IsUpperTriangularPosDiag.inv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : R⁻¹.IsUpperTriangularPosDiag := by
  let _ : Invertible R := invertibleOfIsUnitDet R hR.isUnit_det
  refine ⟨blockTriangular_inv_of_blockTriangular hR.1, fun i ↦ ?_⟩
  have hinv : R⁻¹ i i * R i i = 1 := inv_apply_diag_mul_of_isUpperTriangular hR.1 i
  exact pos_of_mul_pos_left (hinv.symm ▸ zero_lt_one) (hR.2 i).le

end UpperTriangularPosDiag

/-! ### 2. Permutation matrix action (`Matrix.permMatrixHom`) -/

section PermMatrixHomAPI

private lemma transpose_permMatrixHom {n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (σ : Equiv.Perm n) :
    (permMatrixHom (R := R) σ)ᵀ = permMatrixHom (R := R) σ⁻¹ := by
  rw [permMatrixHom_apply, permMatrixHom_apply, transpose_permMatrix, inv_inv]

/-- Applying `(Matrix.permMatrixHom σ)ᵀ` to a vector `x` precomposes `x` with `σ`. -/
theorem transpose_permMatrixHom_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (σ : Equiv.Perm n) (x : n → R) : (permMatrixHom (R := R) σ)ᵀ *ᵥ x = x ∘ σ := by
  rw [transpose_permMatrixHom, permMatrixHom_apply, inv_inv, permMatrix_mulVec]

/-- Applying `Matrix.permMatrixHom σ` to a vector `z` precomposes `z` with `σ⁻¹`. -/
theorem permMatrixHom_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (σ : Equiv.Perm n) (z : n → R) :
    permMatrixHom (R := R) σ *ᵥ z = z ∘ ⇑(σ⁻¹) := by
  rw [permMatrixHom_apply, permMatrix_mulVec]

/-- Every permutation matrix `Matrix.permMatrixHom σ` belongs to `unitaryGroup n R`. -/
theorem permMatrixHom_mem_unitaryGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] (σ : Equiv.Perm n) :
    (permMatrixHom σ : Matrix n n R) ∈ unitaryGroup n R := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, permMatrixHom_apply, conjTranspose_permMatrix,
    inv_inv, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Every permutation matrix `Matrix.permMatrixHom σ` is invertible. -/
theorem isUnit_permMatrixHom {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (σ : Equiv.Perm n) : IsUnit (permMatrixHom σ : Matrix n n R) :=
  ⟨⟨permMatrixHom σ, permMatrixHom σ⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩

end PermMatrixHomAPI

/-! ### 3. Canonical positive-diagonal column-permuted QR factorization -/

section QRPermFactor

private noncomputable def qrPermPair {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let h := exists_thin_qr_factorization (le_refl n) (R * permMatrixHom σ)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma qrPermPair_spec {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    (qrPermPair R σ).1.IsUnitaryCols ∧ (qrPermPair R σ).2.IsUpperTriangular ∧
      (∀ j : Fin n, 0 ≤ (qrPermPair R σ).2 j j) ∧
      R * permMatrixHom σ = (qrPermPair R σ).1 * (qrPermPair R σ).2 ∧
      ((R * permMatrixHom σ).rank = n → ∀ j : Fin n, 0 < (qrPermPair R σ).2 j j) :=
  Classical.choose_spec (Classical.choose_spec
    (exists_thin_qr_factorization (le_refl n) (R * permMatrixHom σ)))

/-- Canonical orthogonal factor `Q(σ) ∈ O(n)` in `R * permMatrixHom σ = Q(σ) * R(σ)`. -/
noncomputable def qrPermOrth {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := (qrPermPair R σ).1

/-- Canonical upper-triangular factor `R(σ)` with nonnegative (and strictly positive when `R` is
nonsingular) diagonal in `R * permMatrixHom σ = Q(σ) * R(σ)`. -/
noncomputable def qrPermFactor {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := (qrPermPair R σ).2

/-- The canonical orthogonal factor `Matrix.qrPermOrth R σ` belongs to `unitaryGroup (Fin n) ℝ`. -/
theorem qrPermOrth_mem_unitaryGroup {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : qrPermOrth R σ ∈ unitaryGroup (Fin n) ℝ :=
  mem_unitaryGroup_of_isUnitaryCols (qrPermPair_spec R σ).1

/-- Fundamental column-permuted QR identity
`R * permMatrixHom σ = qrPermOrth R σ * qrPermFactor R σ`. -/
theorem mul_permMatrixHom_eq_qrPermOrth_mul {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : R * permMatrixHom σ = qrPermOrth R σ * qrPermFactor R σ :=
  (qrPermPair_spec R σ).2.2.2.1

/-- The canonical factor `Matrix.qrPermFactor R σ` is upper triangular. -/
theorem qrPermFactor_isUpperTriangular {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : (qrPermFactor R σ).IsUpperTriangular := (qrPermPair_spec R σ).2.1

/-- Every diagonal entry of `Matrix.qrPermFactor R σ` is nonnegative. -/
theorem qrPermFactor_diag_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : 0 ≤ qrPermFactor R σ i i := (qrPermPair_spec R σ).2.2.1 i

/-- When `R` is upper triangular with strictly positive diagonal, `Matrix.qrPermFactor R σ` is
also upper triangular with strictly positive diagonal for every permutation `σ`. -/
theorem qrPermFactor_isUpperTriangularPosDiag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (σ : Equiv.Perm (Fin n)) :
    (qrPermFactor R σ).IsUpperTriangularPosDiag := by
  refine ⟨qrPermFactor_isUpperTriangular R σ, (qrPermPair_spec R σ).2.2.2.2 ?_⟩
  have hle1 : (R * permMatrixHom σ).rank ≤ R.rank := rank_mul_le_left R _
  have hmul : (R * permMatrixHom σ) * permMatrixHom σ⁻¹ = R := by
    rw [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  have hle2 : R.rank ≤ (R * permMatrixHom σ).rank :=
    calc R.rank = ((R * permMatrixHom σ) * permMatrixHom σ⁻¹).rank := congrArg Matrix.rank hmul.symm
      _ ≤ (R * permMatrixHom σ).rank := rank_mul_le_left _ _
  exact (le_antisymm hle1 hle2).trans hR.rank_eq

/-- Uniqueness of positive-diagonal column-permuted QR factorization: any orthogonal `Q` and
upper-triangular positive-diagonal `R'` satisfying `R * permMatrixHom σ = Q * R'` agree with
`Matrix.qrPermOrth R σ` and `Matrix.qrPermFactor R σ`. -/
theorem qrPermFactor_unique {n : ℕ} {R Q R' : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (hQ : Q ∈ unitaryGroup (Fin n) ℝ)
    (hR' : R'.IsUpperTriangularPosDiag) (heq : R * permMatrixHom σ = Q * R') :
    Q = qrPermOrth R σ ∧ R' = qrPermFactor R σ := by
  have hrank : (R * permMatrixHom σ).rank = n := by
    have hle1 : (R * permMatrixHom σ).rank ≤ n := by
      have h := (R * permMatrixHom σ).rank_le_card_width; rwa [Fintype.card_fin] at h
    have hR'_eq : Qᵀ * (R * permMatrixHom σ) = R' := by
      rw [heq, ← Matrix.mul_assoc, transpose_mul_self_of_mem_unitaryGroup hQ, Matrix.one_mul]
    have hle2 : n ≤ (R * permMatrixHom σ).rank :=
      calc n = R'.rank := hR'.rank_eq.symm
        _ = (Qᵀ * (R * permMatrixHom σ)).rank := congrArg Matrix.rank hR'_eq.symm
        _ ≤ (R * permMatrixHom σ).rank := rank_mul_le_right Qᵀ _
    exact le_antisymm hle1 hle2
  exact thin_qr_unique (IsUnitaryCols.of_mem_unitaryGroup hQ) hR'.1 hR'.2 heq
    (IsUnitaryCols.of_mem_unitaryGroup (qrPermOrth_mem_unitaryGroup R σ))
    (qrPermFactor_isUpperTriangular R σ) ((qrPermPair_spec R σ).2.2.2.2 hrank)
    (mul_permMatrixHom_eq_qrPermOrth_mul R σ)

/-- The identity permutation leaves an upper-triangular positive-diagonal matrix unchanged:
`Matrix.qrPermFactor R 1 = R`. -/
theorem qrPermFactor_one {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : qrPermFactor R 1 = R :=
  (qrPermFactor_unique (Submonoid.one_mem _) hR (by simp)).2.symm

/-- Reflexivity of column-permuted QR: `Matrix.qrPermFactor R (Equiv.refl (Fin n)) = R`. -/
theorem qrPermFactor_refl {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) : qrPermFactor R (Equiv.refl (Fin n)) = R :=
  qrPermFactor_one hR

/-- Functoriality (cocycle property) of column-permuted QR under permutation composition:
`Matrix.qrPermFactor (Matrix.qrPermFactor R σ₁) σ₂ = Matrix.qrPermFactor R (σ₁ * σ₂)`. -/
theorem qrPermFactor_mul {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    qrPermFactor (qrPermFactor R σ₁) σ₂ = qrPermFactor R (σ₁ * σ₂) := by
  have hQ₁ := qrPermOrth_mem_unitaryGroup R σ₁
  have hR₁ := qrPermFactor_isUpperTriangularPosDiag hR σ₁
  have hQ₂ := qrPermOrth_mem_unitaryGroup (qrPermFactor R σ₁) σ₂
  have hR₂ := qrPermFactor_isUpperTriangularPosDiag hR₁ σ₂
  have heq : R * permMatrixHom (σ₁ * σ₂) =
      (qrPermOrth R σ₁ * qrPermOrth (qrPermFactor R σ₁) σ₂) *
        qrPermFactor (qrPermFactor R σ₁) σ₂ := by
    rw [map_mul, ← Matrix.mul_assoc R, mul_permMatrixHom_eq_qrPermOrth_mul R σ₁,
      Matrix.mul_assoc, mul_permMatrixHom_eq_qrPermOrth_mul (qrPermFactor R σ₁) σ₂,
      ← Matrix.mul_assoc]
  exact (qrPermFactor_unique (Submonoid.mul_mem _ hQ₁ hQ₂) hR₂ heq).2

/-- Invariance of the diagonal product under column permutations:
`∏ i, Matrix.qrPermFactor R σ i i = ∏ i, R i i`. -/
theorem prod_diag_qrPermFactor {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, qrPermFactor R σ i i = ∏ i : Fin n, R i i := by
  have det_sq_one : ∀ U : Matrix (Fin n) (Fin n) ℝ, U ∈ unitaryGroup (Fin n) ℝ → U.det ^ 2 = 1 := by
    intro U hU; rw [sq]; conv_lhs => arg 1; rw [← det_transpose]
    rw [← det_mul, transpose_mul_self_of_mem_unitaryGroup hU, det_one]
  have hQdet := det_sq_one _ (qrPermOrth_mem_unitaryGroup R σ)
  have hPdet := det_sq_one _ (permMatrixHom_mem_unitaryGroup (n := Fin n) (R := ℝ) σ)
  have hR' := qrPermFactor_isUpperTriangularPosDiag hR σ
  have hmul : (R * permMatrixHom σ).det = (qrPermOrth R σ * qrPermFactor R σ).det :=
    congrArg Matrix.det (mul_permMatrixHom_eq_qrPermOrth_mul R σ)
  rw [det_mul, det_mul] at hmul
  have hdet_eq : (qrPermFactor R σ).det ^ 2 = R.det ^ 2 := by
    calc (qrPermFactor R σ).det ^ 2
        = ((qrPermOrth R σ).det * (qrPermFactor R σ).det) ^ 2 := by rw [mul_pow, hQdet, one_mul]
      _ = R.det ^ 2 := by rw [← hmul, mul_pow, hPdet, mul_one]
  rw [← det_of_isUpperTriangular hR'.1, ← det_of_isUpperTriangular hR.1]
  nlinarith [hR.det_pos, hR'.det_pos]

end QRPermFactor

/-! ### 4. Planar Givens reflections and adjacent column swaps -/

section GivensReflect

/-- The *planar Givens reflection* `G_ref(p, q, c, s) ∈ M_{I × I}(ℝ)`, agreeing with `1` outside
the `{p, q} × {p, q}` principal block where its `2 × 2` block is `[[c, s], [s, -c]]`. -/
def givensReflect {I : Type*} [DecidableEq I] (p q : I) (c s : ℝ) : Matrix I I ℝ :=
  of fun i j ↦
    if i = p then if j = p then c else if j = q then s else 0
    else if i = q then if j = p then s else if j = q then -c else 0
    else if i = j then 1 else 0

/-- Definitional formula for `Matrix.givensReflect`. -/
theorem givensReflect_def {I : Type*} [DecidableEq I] (p q : I) (c s : ℝ) :
    givensReflect p q c s =
      of fun i j ↦
        if i = p then if j = p then c else if j = q then s else 0
        else if i = q then if j = p then s else if j = q then -c else 0
        else if i = j then 1 else 0 := by rfl

/-- The `(p, p)` entry of `Matrix.givensReflect p q c s` equals `c`. -/
@[simp, grind =] theorem givensReflect_apply_pp {I : Type*} [DecidableEq I] (p q : I) (c s : ℝ) :
    givensReflect p q c s p p = c := by simp [givensReflect]

/-- For `p ≠ q`, the `(p, q)` entry of `Matrix.givensReflect p q c s` equals `s`. -/
@[simp, grind =] theorem givensReflect_apply_pq {I : Type*} [DecidableEq I] {p q : I}
    (hpq : p ≠ q) (c s : ℝ) : givensReflect p q c s p q = s := by
  simp [givensReflect, hpq.symm]

/-- For `p ≠ q`, the `(q, p)` entry of `Matrix.givensReflect p q c s` equals `s`. -/
@[simp, grind =] theorem givensReflect_apply_qp {I : Type*} [DecidableEq I] {p q : I}
    (hpq : p ≠ q) (c s : ℝ) : givensReflect p q c s q p = s := by
  simp [givensReflect, hpq.symm]

/-- For `p ≠ q`, the `(q, q)` entry of `Matrix.givensReflect p q c s` equals `-c`. -/
@[simp, grind =] theorem givensReflect_apply_qq {I : Type*} [DecidableEq I] {p q : I}
    (hpq : p ≠ q) (c s : ℝ) : givensReflect p q c s q q = -c := by
  simp [givensReflect, hpq.symm]

/-- Outside rows `p` and `q`, `Matrix.givensReflect p q c s` agrees with the identity matrix. -/
@[simp, grind =] theorem givensReflect_apply_of_ne_row {I : Type*} [DecidableEq I] {p q i : I}
    (hip : i ≠ p) (hiq : i ≠ q) (c s : ℝ) (j : I) :
    givensReflect p q c s i j = if i = j then 1 else 0 := by
  simp [givensReflect, hip, hiq]

/-- Outside columns `p` and `q`, `Matrix.givensReflect p q c s` agrees with the identity matrix. -/
@[simp, grind =] theorem givensReflect_apply_of_ne_col {I : Type*} [DecidableEq I] {p q j : I}
    (hjp : j ≠ p) (hjq : j ≠ q) (c s : ℝ) (i : I) :
    givensReflect p q c s i j = if i = j then 1 else 0 := by
  by_cases hip : i = p
  · rw [hip]; simp [givensReflect, hjp, hjq, Ne.symm hjp]
  · by_cases hiq : i = q
    · rw [hiq]; simp [givensReflect, hjp, hjq, Ne.symm hjq]
    · simp [givensReflect, hip, hiq]

/-- For `p ≠ q`, the planar Givens reflection is symmetric. -/
theorem isSymm_givensReflect {I : Type*} [DecidableEq I] {p q : I} (hpq : p ≠ q) (c s : ℝ) :
    (givensReflect p q c s).IsSymm := by
  ext i j
  simp only [transpose_apply, givensReflect, of_apply]
  split_ifs <;> subst_vars <;> first | rfl | contradiction

/-- For `p ≠ q`, the transpose of `Matrix.givensReflect p q c s` equals itself. -/
@[simp] theorem transpose_givensReflect {I : Type*} [DecidableEq I] {p q : I}
    (hpq : p ≠ q) (c s : ℝ) : (givensReflect p q c s)ᵀ = givensReflect p q c s :=
  (isSymm_givensReflect hpq c s).eq

private lemma givensReflect_eq_diagonal_mul_givensMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) (c s : ℝ) :
    givensReflect p q c s =
      diagonal (Function.update (1 : I → ℝ) q (-1)) * givensMatrix p q c s := by
  ext i j
  rw [diagonal_mul, givensReflect_def, givensMatrix_def]
  simp only [of_apply, Function.update_apply, Pi.one_apply, star_trivial]
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q <;> simp_all [Ne.symm hpq]

/-- When `p ≠ q` and `c ^ 2 + s ^ 2 = 1`, `Matrix.givensReflect p q c s` belongs to
`unitaryGroup I ℝ`. -/
theorem givensReflect_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givensReflect p q c s ∈ unitaryGroup I ℝ := by
  rw [givensReflect_eq_diagonal_mul_givensMatrix hpq c s]
  refine Submonoid.mul_mem _ ?_ (givensMatrix_mem_unitaryGroup hpq (by simpa using hcs))
  rw [mem_unitaryGroup_iff', star_eq_transpose_real, diagonal_transpose, diagonal_mul_diagonal]
  convert diagonal_one (n := I) (α := ℝ) with i
  by_cases hiq : i = q <;> simp [hiq]

/-- Every normalized planar Givens reflection is involutive:
`Matrix.givensReflect p q c s * Matrix.givensReflect p q c s = 1`. -/
@[simp] theorem givensReflect_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givensReflect p q c s * givensReflect p q c s = 1 := by
  have h := transpose_mul_self_of_mem_unitaryGroup (givensReflect_mem_unitaryGroup hpq hcs)
  rwa [transpose_givensReflect hpq] at h

private lemma sum_univ_eq_add_of_vanish {I : Type*} [Fintype I]
    {p q : I} (hpq : p ≠ q) (f : I → ℝ) (hf : ∀ l : I, l ≠ p → l ≠ q → f l = 0) :
    ∑ l : I, f l = f p + f q := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hzero : ∑ l ∈ (Finset.univ.erase p).erase q, f l = 0 := Finset.sum_eq_zero fun l hl ↦
    hf l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
  rw [hzero, add_zero]

private lemma givensReflect_mul_apply_p {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) (c s : ℝ) (M : Matrix I I ℝ) (j : I) :
    (givensReflect p q c s * M) p j = c * M p j + s * M q j := by
  rw [Matrix.mul_apply, sum_univ_eq_add_of_vanish hpq _ fun l hlp hlq ↦ by
    simp [givensReflect, hlp, hlq], givensReflect_apply_pp, givensReflect_apply_pq hpq]

private lemma givensReflect_mul_apply_q {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) (c s : ℝ) (M : Matrix I I ℝ) (j : I) :
    (givensReflect p q c s * M) q j = s * M p j - c * M q j := by
  rw [Matrix.mul_apply, sum_univ_eq_add_of_vanish hpq _ fun l hlp hlq ↦ by
    simp [givensReflect, hpq.symm, hlp, hlq], givensReflect_apply_qp hpq,
    givensReflect_apply_qq hpq]
  ring

private lemma givensReflect_mul_apply_of_ne {I : Type*} [Fintype I] [DecidableEq I]
    {p q i : I} (hip : i ≠ p) (hiq : i ≠ q) (c s : ℝ) (M : Matrix I I ℝ) (j : I) :
    (givensReflect p q c s * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hip, hiq]
  · intro l _ hli; simp [hip, hiq, Ne.symm hli]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Explicit Givens reflection formula for the column-permuted QR factor of an adjacent column
swap `τ = Equiv.swap k ⟨k.val + 1, hk⟩`. -/
theorem qrPermFactor_adjSwap_eq_givensReflect_mul {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    let c := givensCos (R k k') (R k' k')
    let s := givensSin (R k k') (R k' k')
    qrPermFactor R τ = givensReflect k k' c s * (R * permMatrixHom τ) := by
  intro k' τ c s
  have hkk' : k < k' := by simp [k', Fin.lt_def]
  have hne : k ≠ k' := hkk'.ne
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simpa [c, s] using norm_sq_givensCos_add_norm_sq_givensSin (R k k') (R k' k')
  have hG : givensReflect k k' c s ∈ unitaryGroup (Fin n) ℝ :=
    givensReflect_mem_unitaryGroup hne hcs
  let R' := givensReflect k k' c s * (R * permMatrixHom τ)
  have hR'k'_pos : 0 < R k' k' := hR.2 k'
  have hr_pos : 0 < Real.sqrt (R k k' ^ 2 + R k' k' ^ 2) := sqrt_add_sq_pos (R k k') hR'k'_pos
  have hab_ne : ¬ (R k k' = 0 ∧ R k' k' = 0) := fun h ↦ hR'k'_pos.ne' h.2
  have hs_eq : s = R k' k' / Real.sqrt (R k k' ^ 2 + R k' k' ^ 2) := by
    dsimp only [s]; rw [givensSin_def]
    split_ifs with h0
    · exact absurd h0 hab_ne
    · simp [Real.norm_eq_abs, sq_abs]
  have hR'_tri : R'.IsUpperTriangular := by
    intro i j hji; change j < i at hji
    by_cases hik : i = k
    · rw [hik] at hji ⊢; dsimp only [R']
      rw [givensReflect_mul_apply_p hne c s, mul_permMatrixHom_apply, mul_permMatrixHom_apply,
        Equiv.swap_apply_of_ne_of_ne hji.ne (hji.trans hkk').ne, hR.1 hji,
        hR.1 (hji.trans hkk'), mul_zero, mul_zero, add_zero]
    · by_cases hik' : i = k'
      · rw [hik'] at hji ⊢; dsimp only [R']
        rw [givensReflect_mul_apply_q hne c s, mul_permMatrixHom_apply, mul_permMatrixHom_apply]
        by_cases hjk : j = k
        · rw [hjk]; simp only [τ, Equiv.swap_apply_left]
          have hzero := neg_star_givensSin_mul_add_star_givensCos_mul (R k k') (R k' k')
          simp only [star_trivial] at hzero; linarith
        · have hj_lt_k : j < k := by
            have : j.val < k.val + 1 := hji
            have : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
            simp only [Fin.lt_def]; omega
          rw [Equiv.swap_apply_of_ne_of_ne hjk hji.ne, hR.1 hj_lt_k, hR.1 hji,
            mul_zero, mul_zero, sub_zero]
      · dsimp only [R']; rw [givensReflect_mul_apply_of_ne hik hik', mul_permMatrixHom_apply]
        apply hR.1
        by_cases hjk : j = k
        · rw [hjk] at hji ⊢; simp only [τ, Equiv.swap_apply_left]
          have : k.val < i.val := hji
          have : i.val ≠ k.val + 1 := fun h ↦ hik' (Fin.ext h)
          change k.val + 1 < i.val; omega
        · by_cases hjk' : j = k'
          · rw [hjk'] at hji ⊢; simp only [τ, Equiv.swap_apply_right]; exact hkk'.trans hji
          · rwa [Equiv.swap_apply_of_ne_of_ne hjk hjk']
  have hR'_pos : ∀ i : Fin n, 0 < R' i i := by
    intro i; dsimp only [R']
    by_cases hik : i = k
    · rw [hik, givensReflect_mul_apply_p hne c s, mul_permMatrixHom_apply,
        mul_permMatrixHom_apply]; simp only [τ, Equiv.swap_apply_left]
      have hcomp := givensCos_mul_add_givensSin_mul (R k k') (R k' k')
      simp only [Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq] at hcomp
      change 0 < c * R k k' + s * R k' k'; rw [hcomp]; exact hr_pos
    · by_cases hik' : i = k'
      · rw [hik', givensReflect_mul_apply_q hne c s, mul_permMatrixHom_apply,
          mul_permMatrixHom_apply]
        have hzero : R k' k = 0 := hR.1 hkk'
        simp only [τ, Equiv.swap_apply_right, hzero, mul_zero, sub_zero, hs_eq]
        exact mul_pos (div_pos hR'k'_pos hr_pos) (hR.2 k)
      · rw [givensReflect_mul_apply_of_ne hik hik', mul_permMatrixHom_apply,
          Equiv.swap_apply_of_ne_of_ne hik hik']; exact hR.2 i
  have hfactor : R * permMatrixHom τ = givensReflect k k' c s * R' := by
    dsimp [R']; rw [← Matrix.mul_assoc, givensReflect_mul_self hne hcs, Matrix.one_mul]
  exact (qrPermFactor_unique hG ⟨hR'_tri, hR'_pos⟩ hfactor).2.symm

/-- Diagonal entry at index `k` after swapping adjacent columns `k` and `k' = k + 1`:
`qrPermFactor R τ k k = √(R k k' ^ 2 + R k' k' ^ 2)`. -/
theorem qrPermFactor_adjSwap_diag_left {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    qrPermFactor R (Equiv.swap k k') k k = Real.sqrt (R k k' ^ 2 + R k' k' ^ 2) := by
  intro k'
  have hne : k ≠ k' := Fin.ne_of_lt (by simp [k', Fin.lt_def])
  rw [qrPermFactor_adjSwap_eq_givensReflect_mul hR k hk, givensReflect_mul_apply_p hne,
    mul_permMatrixHom_apply, mul_permMatrixHom_apply, Equiv.swap_apply_left]
  have hcomp := givensCos_mul_add_givensSin_mul (R k k') (R k' k')
  simpa only [star_trivial, Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq] using hcomp

/-- Diagonal entry at index `k' = k + 1` after swapping adjacent columns `k` and `k'`:
`qrPermFactor R τ k' k' = R k k * R k' k' / √(R k k' ^ 2 + R k' k' ^ 2)`. -/
theorem qrPermFactor_adjSwap_diag_right {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    qrPermFactor R (Equiv.swap k k') k' k' =
      R k k * R k' k' / Real.sqrt (R k k' ^ 2 + R k' k' ^ 2) := by
  intro k'
  have hkk' : k < k' := by simp [k', Fin.lt_def]
  have hab_ne : ¬ (R k k' = 0 ∧ R k' k' = 0) := fun h ↦ (hR.2 k').ne' h.2
  rw [qrPermFactor_adjSwap_eq_givensReflect_mul hR k hk, givensReflect_mul_apply_q hkk'.ne,
    mul_permMatrixHom_apply, mul_permMatrixHom_apply, Equiv.swap_apply_right, hR.1 hkk',
    mul_zero, sub_zero, givensSin_def]
  split_ifs with h0
  · exact absurd h0 hab_ne
  · simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial, Real.norm_eq_abs, sq_abs]; ring

/-- Diagonal entries outside `{k, k'}` are invariant under an adjacent column swap:
`qrPermFactor R τ i i = R i i` for `i ≠ k` and `i ≠ k'`. -/
theorem qrPermFactor_adjSwap_diag_of_ne {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n) {i : Fin n}
    (hik : i ≠ k) (hik' : i ≠ ⟨k.val + 1, hk⟩) :
    qrPermFactor R (Equiv.swap k ⟨k.val + 1, hk⟩) i i = R i i := by
  rw [qrPermFactor_adjSwap_eq_givensReflect_mul hR k hk,
    givensReflect_mul_apply_of_ne hik hik', mul_permMatrixHom_apply,
    Equiv.swap_apply_of_ne_of_ne hik hik']

/-- When the superdiagonal entry `R k k'` vanishes, an adjacent column swap simply transposes
the diagonal entries: `qrPermFactor R τ i i = R (τ i) (τ i)` for all `i : Fin n`. -/
theorem qrPermFactor_adjSwap_diag_of_offDiag_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n)
    (hoff : R k ⟨k.val + 1, hk⟩ = 0) (i : Fin n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    qrPermFactor R τ i i = R (τ i) (τ i) := by
  intro k' τ
  have hsqrt : Real.sqrt (0 ^ 2 + R k' k' ^ 2) = R k' k' := by
    rw [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq (hR.2 k').le]
  by_cases hik : i = k
  · rw [hik, qrPermFactor_adjSwap_diag_left hR k hk, hoff, hsqrt]; simp [τ]
  · by_cases hik' : i = k'
    · rw [hik', qrPermFactor_adjSwap_diag_right hR k hk, hoff, hsqrt]
      simp only [τ, Equiv.swap_apply_right]
      exact mul_div_cancel_right₀ (R k k) (hR.2 k').ne'
    · rw [qrPermFactor_adjSwap_diag_of_ne hR k hk hik hik',
        Equiv.swap_apply_of_ne_of_ne hik hik']

/-- First LLL adjacent-swap identity:
`(qrPermFactor R τ k k) ^ 2 = R k k' ^ 2 + R k' k' ^ 2`. -/
theorem qrPermFactor_adjSwap_sq_left {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    (qrPermFactor R (Equiv.swap k k') k k) ^ 2 = R k k' ^ 2 + R k' k' ^ 2 := by
  intro k'
  rw [qrPermFactor_adjSwap_diag_left hR k hk,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- Second LLL adjacent-swap identity:
`(qrPermFactor R τ k k') ^ 2 + (qrPermFactor R τ k' k') ^ 2 = R k k ^ 2`. -/
theorem qrPermFactor_adjSwap_sq_sum_right {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    (qrPermFactor R τ k k') ^ 2 + (qrPermFactor R τ k' k') ^ 2 = R k k ^ 2 := by
  intro k' τ; dsimp only [τ]
  have hkk' : k < k' := by simp [k', Fin.lt_def]
  have hzero : R k' k = 0 := hR.1 hkk'
  have hcs : givensCos (R k k') (R k' k') ^ 2 + givensSin (R k k') (R k' k') ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      norm_sq_givensCos_add_norm_sq_givensSin (R k k') (R k' k')
  rw [qrPermFactor_adjSwap_eq_givensReflect_mul hR k hk,
    givensReflect_mul_apply_p hkk'.ne, givensReflect_mul_apply_q hkk'.ne,
    mul_permMatrixHom_apply, mul_permMatrixHom_apply,
    Equiv.swap_apply_right, hzero]
  calc (givensCos (R k k') (R k' k') * R k k + givensSin (R k k') (R k' k') * 0) ^ 2 +
          (givensSin (R k k') (R k' k') * R k k - givensCos (R k k') (R k' k') * 0) ^ 2
      = (givensCos (R k k') (R k' k') ^ 2 + givensSin (R k k') (R k' k') ^ 2) * R k k ^ 2 := by
        ring
    _ = R k k ^ 2 := by rw [hcs, one_mul]

/-- Third LLL adjacent-swap identity (preservation of `2 × 2` diagonal product):
`qrPermFactor R τ k k * qrPermFactor R τ k' k' = R k k * R k' k'`. -/
theorem qrPermFactor_adjSwap_diag_mul {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    qrPermFactor R τ k k * qrPermFactor R τ k' k' = R k k * R k' k' := by
  intro k' τ; dsimp only [τ]
  rw [qrPermFactor_adjSwap_diag_left hR k hk, qrPermFactor_adjSwap_diag_right hR k hk]
  have hr : Real.sqrt (R k k' ^ 2 + R k' k' ^ 2) ≠ 0 := (sqrt_add_sq_pos (R k k') (hR.2 k')).ne'
  rw [div_eq_mul_inv, mul_left_comm, mul_assoc, mul_inv_cancel₀ hr, mul_one]

private lemma adjSwap_diag_sandwich {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    (R k' k' ≤ qrPermFactor R τ k k ∧ qrPermFactor R τ k k < R k k ∧
      R k' k' < qrPermFactor R τ k' k' ∧ qrPermFactor R τ k' k' ≤ R k k) ∧
    (R k k' ≠ 0 → qrPermFactor R τ k k < R k k ∧ qrPermFactor R τ k' k' < R k k ∧
      R k' k' < qrPermFactor R τ k k ∧ R k' k' < qrPermFactor R τ k' k') := by
  intro k' τ
  have hRk : 0 < R k k := hR.2 k
  have hRk' : 0 < R k' k' := hR.2 k'
  set r := Real.sqrt (R k k' ^ 2 + R k' k' ^ 2)
  have hr_pos : 0 < r := sqrt_add_sq_pos (R k k') hRk'
  have hr_sq : r ^ 2 = R k k' ^ 2 + R k' k' ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr_lt_Rk : r < R k k := by
    have hlt : r ^ 2 < R k k ^ 2 := by nlinarith [sq_pos_of_pos hRk]
    nlinarith
  have hRk'_le_r : R k' k' ≤ r := by
    have hle : R k' k' ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (R k k')]
    nlinarith
  rw [qrPermFactor_adjSwap_diag_left hR k hk, qrPermFactor_adjSwap_diag_right hR k hk]
  change (R k' k' ≤ r ∧ r < R k k ∧ R k' k' < R k k * R k' k' / r ∧
    R k k * R k' k' / r ≤ R k k) ∧
    (R k k' ≠ 0 → r < R k k ∧ R k k * R k' k' / r < R k k ∧ R k' k' < r ∧
      R k' k' < R k k * R k' k' / r)
  refine ⟨⟨hRk'_le_r, hr_lt_Rk, ?_, ?_⟩, fun hoff ↦ ?_⟩
  · rw [lt_div_iff₀ hr_pos]; nlinarith
  · rw [div_le_iff₀ hr_pos]; nlinarith
  · have hRk'_lt_r : R k' k' < r := by
      have hlt : R k' k' ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hoff]
      nlinarith
    refine ⟨hr_lt_Rk, ?_, hRk'_lt_r, ?_⟩
    · rw [div_lt_iff₀ hr_pos]; nlinarith
    · rw [lt_div_iff₀ hr_pos]; nlinarith

/-- Under a Lovász violation (`δ ≤ 1` and `R k k' ^ 2 + R k' k' ^ 2 < δ * R k k ^ 2`), the
minimum of the `{k, k'}` diagonal entries does not decrease after an adjacent swap. -/
theorem min_diag_adjSwap_le {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    min (R k k) (R k' k') ≤ min (qrPermFactor R τ k k) (qrPermFactor R τ k' k') :=
  let ⟨⟨h1, _, h2, _⟩, _⟩ := adjSwap_diag_sandwich hR hδ1 k hk hviol
  le_min (le_trans (min_le_right _ _) h1) (le_trans (min_le_right _ _) h2.le)

/-- Strict minimum-diagonal improvement under a Lovász violation when `R k k' ≠ 0`. -/
theorem min_diag_adjSwap_lt {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2)
    (hoff : R k ⟨k.val + 1, hk⟩ ≠ 0) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    min (R k k) (R k' k') < min (qrPermFactor R τ k k) (qrPermFactor R τ k' k') :=
  let ⟨_, hstrict⟩ := adjSwap_diag_sandwich hR hδ1 k hk hviol
  let ⟨_, _, h1, h2⟩ := hstrict hoff
  lt_min (lt_of_le_of_lt (min_le_right _ _) h1) (lt_of_le_of_lt (min_le_right _ _) h2)

/-- Under a Lovász violation (`δ ≤ 1` and `R k k' ^ 2 + R k' k' ^ 2 < δ * R k k ^ 2`), the
maximum of the `{k, k'}` diagonal entries does not increase after an adjacent swap. -/
theorem max_diag_adjSwap_le {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    max (qrPermFactor R τ k k) (qrPermFactor R τ k' k') ≤ max (R k k) (R k' k') :=
  let ⟨⟨_, h1, _, h2⟩, _⟩ := adjSwap_diag_sandwich hR hδ1 k hk hviol
  max_le (le_trans h1.le (le_max_left _ _)) (le_trans h2 (le_max_left _ _))

/-- Strict maximum-diagonal tightening under a Lovász violation when `R k k' ≠ 0`. -/
theorem max_diag_adjSwap_lt {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2)
    (hoff : R k ⟨k.val + 1, hk⟩ ≠ 0) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let τ := Equiv.swap k k'
    max (qrPermFactor R τ k k) (qrPermFactor R τ k' k') < max (R k k) (R k' k') :=
  let ⟨_, hstrict⟩ := adjSwap_diag_sandwich hR hδ1 k hk hviol
  let ⟨h1, h2, _, _⟩ := hstrict hoff
  max_lt (lt_of_lt_of_le h1 (le_max_left _ _)) (lt_of_lt_of_le h2 (le_max_left _ _))

end GivensReflect

end Matrix
