module

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
public import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Skew-Symmetric Real Matrices and the Real Orthogonal Cayley Transform

This module develops strict upper-triangular coordinates and dimension formulas for real
skew-symmetric matrices $\mathfrak{so}(n)$, invertibility of $1 \pm A$ for $A \in \mathfrak{so}(n)$,
and the explicit real orthogonal Cayley bijection between $\mathfrak{so}(n)$ and
$\{Q \in \mathrm{SO}(n) \mid 1 + Q \text{ is invertible}\}$.

## Main declarations

* `Matrix.mem_skewAdjoint_matrix_iff`, `Matrix.skewAdjointAddEquivSkewAddSubgroup`,
  `Matrix.skewStrictUpperLinearEquiv`, `Matrix.finrank_skewAdjoint_matrix_fin_eq_choose`,
  `Matrix.finrank_skewAdjoint_matrix_fin`: characterization, strict upper-triangular coordinates
  upgrading `TauCeti`'s `Matrix.skewStrictUpperAddEquiv`, and dimension $\binom{d}{2} = d(d - 1)/2$
  of $\mathfrak{so}(\mathrm{Fin}\,d)$.
* `Matrix.orthCayley`, `Matrix.orthCayleyInv`, `Matrix.isUnit_one_add_of_mem_skewAdjoint`,
  `Matrix.isUnit_one_sub_of_mem_skewAdjoint`, `Matrix.orthCayley_mem_specialOrthogonalGroup`,
  `Matrix.orthCayleyInv_mem_skewAdjoint`, `Matrix.orthCayleyEquiv`: the real orthogonal Cayley
  transform, its inverse, and the explicit bijection between `skewAdjoint (Matrix n n ℝ)` and
  `{Q : Matrix.specialOrthogonalGroup n ℝ // IsUnit (1 + (Q : Matrix n n ℝ))}`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section SkewAdjointDefs

/-- Over $\mathbb{R}$, a square matrix lies in `skewAdjoint (Matrix n n ℝ)` if and only if its
transpose equals its negative. -/
@[simp, grind =]
theorem mem_skewAdjoint_matrix_iff {n : Type*} {A : Matrix n n ℝ} :
    A ∈ skewAdjoint (Matrix n n ℝ) ↔ Aᵀ = -A := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Canonical additive equivalence identifying `skewAdjoint (Matrix n n ℝ)` with `TauCeti`'s
`Matrix.skewAddSubgroup n ℝ`. -/
def skewAdjointAddEquivSkewAddSubgroup (n : Type*) :
    skewAdjoint (Matrix n n ℝ) ≃+ skewAddSubgroup n ℝ where
  toFun A := ⟨A.val, (mem_skewAddSubgroup A.val).mpr (mem_skewAdjoint_matrix_iff.mp A.property)⟩
  invFun A := ⟨A.val, mem_skewAdjoint_matrix_iff.mpr ((mem_skewAddSubgroup A.val).mp A.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The forward map of `skewAdjointAddEquivSkewAddSubgroup` preserves the underlying matrix. -/
@[simp, grind =]
theorem coe_skewAdjointAddEquivSkewAddSubgroup {n : Type*} (A : skewAdjoint (Matrix n n ℝ)) :
    ((skewAdjointAddEquivSkewAddSubgroup n A : skewAddSubgroup n ℝ) : Matrix n n ℝ) = A :=
  rfl

/-- The inverse map of `skewAdjointAddEquivSkewAddSubgroup` preserves the underlying matrix. -/
@[simp, grind =]
theorem coe_skewAdjointAddEquivSkewAddSubgroup_symm {n : Type*} (A : skewAddSubgroup n ℝ) :
    (((skewAdjointAddEquivSkewAddSubgroup n).symm A : skewAdjoint (Matrix n n ℝ)) :
      Matrix n n ℝ) = A :=
  rfl

/-- Strict upper-triangular entries $(i < j) \mapsto A_{ij}$ define an $\mathbb{R}$-linear
isomorphism `skewAdjoint (Matrix n n ℝ) ≃ₗ[ℝ] ({p : n × n // p.1 < p.2} → ℝ)`, upgrading
`Matrix.skewStrictUpperAddEquiv` from `TauCeti` with inverse `Matrix.ofStrictUpper`. -/
def skewStrictUpperLinearEquiv (n : Type*) [LinearOrder n] :
    skewAdjoint (Matrix n n ℝ) ≃ₗ[ℝ] ({p : n × n // p.1 < p.2} → ℝ) :=
  let e := (skewAdjointAddEquivSkewAddSubgroup n).trans
    (skewStrictUpperAddEquiv (n := n) (S := ℝ) fun _ hx ↦ by linarith)
  { e with
    map_smul' := fun c A ↦ by
      ext p
      change skewStrictUpperAddEquiv _ (skewAdjointAddEquivSkewAddSubgroup n (c • A)) p =
        c * skewStrictUpperAddEquiv _ (skewAdjointAddEquivSkewAddSubgroup n A) p
      simp }

/-- Definitional unfolding of `Matrix.skewStrictUpperLinearEquiv`. -/
theorem skewStrictUpperLinearEquiv_def (n : Type*) [LinearOrder n] :
    skewStrictUpperLinearEquiv n =
      { (skewAdjointAddEquivSkewAddSubgroup n).trans
          (skewStrictUpperAddEquiv (n := n) (S := ℝ) fun _ hx ↦ by linarith) with
        map_smul' := (skewStrictUpperLinearEquiv n).map_smul' } :=
  rfl

/-- Evaluation of `skewStrictUpperLinearEquiv n` at a strict upper-triangular index pair `p`. -/
@[simp, grind =]
theorem skewStrictUpperLinearEquiv_apply {n : Type*} [LinearOrder n]
    (A : skewAdjoint (Matrix n n ℝ)) (p : {p : n × n // p.1 < p.2}) :
    skewStrictUpperLinearEquiv n A p = (A : Matrix n n ℝ) p.val.1 p.val.2 := by
  change skewStrictUpperAddEquiv _ (skewAdjointAddEquivSkewAddSubgroup n A) p = _
  simp

/-- The underlying matrix of `(skewStrictUpperLinearEquiv n).symm b` is `Matrix.ofStrictUpper b`. -/
@[simp, grind =]
theorem skewStrictUpperLinearEquiv_symm_apply {n : Type*} [LinearOrder n]
    (b : {p : n × n // p.1 < p.2} → ℝ) :
    (((skewStrictUpperLinearEquiv n).symm b : skewAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) =
      ofStrictUpper b := by
  change (((skewAdjointAddEquivSkewAddSubgroup n).symm
    ((skewStrictUpperAddEquiv _).symm b) : skewAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) = _
  simp

/-- The real vector space $\mathfrak{so}(\mathrm{Fin}\,d)$ of $d \times d$ skew-symmetric real
matrices has dimension $\binom{d}{2}$. -/
theorem finrank_skewAdjoint_matrix_fin_eq_choose (d : ℕ) :
    Module.finrank ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) = d.choose 2 := by
  rw [(skewStrictUpperLinearEquiv (Fin d)).finrank_eq, Module.finrank_pi,
    Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The real vector space $\mathfrak{so}(\mathrm{Fin}\,d)$ of $d \times d$ skew-symmetric real
matrices has dimension $d(d - 1)/2$. -/
theorem finrank_skewAdjoint_matrix_fin (d : ℕ) :
    Module.finrank ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) = d * (d - 1) / 2 := by
  rw [finrank_skewAdjoint_matrix_fin_eq_choose, Nat.choose_two_right]

end SkewAdjointDefs

section OrthCayley

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real orthogonal Cayley transform $\mathrm{Cay}(A) = (1 - A)(1 + A)^{-1}$ on $n \times n$
real matrices. -/
noncomputable def orthCayley (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - A) * (1 + A)⁻¹

/-- Definitional unfolding of `Matrix.orthCayley`. -/
theorem orthCayley_def (A : Matrix n n ℝ) : orthCayley A = (1 - A) * (1 + A)⁻¹ := rfl

/-- The orthogonal Cayley transform maps the zero matrix to the identity matrix. -/
@[simp, grind =]
theorem orthCayley_zero : orthCayley (0 : Matrix n n ℝ) = 1 := by simp [orthCayley]

/-- The inverse real orthogonal Cayley map $\mathrm{Cay}^{-1}(Q) = (1 - Q)(1 + Q)^{-1}$ on
$n \times n$ real matrices. -/
noncomputable def orthCayleyInv (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - Q) * (1 + Q)⁻¹

/-- Definitional unfolding of `Matrix.orthCayleyInv`. -/
theorem orthCayleyInv_def (Q : Matrix n n ℝ) : orthCayleyInv Q = (1 - Q) * (1 + Q)⁻¹ := rfl

/-- The inverse real orthogonal Cayley map coincides identically with `Matrix.orthCayley`. -/
theorem orthCayleyInv_eq_orthCayley (Q : Matrix n n ℝ) : orthCayleyInv Q = orthCayley Q := rfl

/-- The inverse orthogonal Cayley map sends the identity matrix to the zero matrix. -/
@[simp, grind =]
theorem orthCayleyInv_one : orthCayleyInv (1 : Matrix n n ℝ) = 0 := by simp [orthCayleyInv]

private lemma skew_dotProduct_mulVec_self {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hA : Aᵀ = -A) (x : m → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
    calc x ⬝ᵥ (A *ᵥ x) = (x ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec x A x
      _ = (Aᵀ *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = ((-A) *ᵥ x) ⬝ᵥ x := by rw [hA]
      _ = -(x ⬝ᵥ (A *ᵥ x)) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- For any real skew-symmetric matrix $A \in \mathfrak{so}(n)$, the matrix $1 + A$ is a unit. -/
theorem isUnit_one_add_of_mem_skewAdjoint {A : Matrix n n ℝ}
    (hA : A ∈ skewAdjoint (Matrix n n ℝ)) : IsUnit (1 + A) := by
  have hAt : Aᵀ = -A := mem_skewAdjoint_matrix_iff.mp hA
  refine Matrix.mulVec_injective_iff_isUnit.mp <|
    (injective_iff_map_eq_zero (1 + A).mulVecLin).mpr fun x hx ↦ ?_
  have h0 : x ⬝ᵥ ((1 + A) *ᵥ x) = 0 := by rw [← Matrix.mulVecLin_apply, hx, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    skew_dotProduct_mulVec_self hAt x, add_zero] at h0
  exact dotProduct_self_eq_zero.mp h0

/-- For any real skew-symmetric matrix $A \in \mathfrak{so}(n)$, the matrix $1 - A$ is a unit. -/
theorem isUnit_one_sub_of_mem_skewAdjoint {A : Matrix n n ℝ}
    (hA : A ∈ skewAdjoint (Matrix n n ℝ)) : IsUnit (1 - A) := by
  simpa [sub_eq_add_neg] using isUnit_one_add_of_mem_skewAdjoint (neg_mem hA)

/-- For any real skew-symmetric matrix $A \in \mathfrak{so}(n)$, $\det(1 + A) = \det(1 - A)$. -/
theorem det_one_add_eq_det_one_sub_of_mem_skewAdjoint {A : Matrix n n ℝ}
    (hA : A ∈ skewAdjoint (Matrix n n ℝ)) : (1 + A).det = (1 - A).det := by
  have htr : (1 - A)ᵀ = 1 + A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, mem_skewAdjoint_matrix_iff.mp hA,
      sub_neg_eq_add]
  rw [← htr, Matrix.det_transpose]

/-- For any real skew-symmetric matrix $A \in \mathfrak{so}(n)$, $\det(1 + A) \ne 0$. -/
theorem det_one_add_ne_zero_of_mem_skewAdjoint {A : Matrix n n ℝ}
    (hA : A ∈ skewAdjoint (Matrix n n ℝ)) : (1 + A).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_mem_skewAdjoint hA)).ne_zero

private lemma commute_one_sub_one_add (A : Matrix n n ℝ) : Commute (1 - A) (1 + A) :=
  (Commute.one_left (1 + A)).sub_left ((Commute.one_right A).add_right (Commute.refl A))

/-- The factors of `Matrix.orthCayley` commute: $(1 - A)(1 + A)^{-1} = (1 + A)^{-1}(1 - A)$. -/
theorem orthCayley_eq_inv_mul (A : Matrix n n ℝ) :
    orthCayley A = (1 + A)⁻¹ * (1 - A) := by
  by_cases h : IsUnit (1 + A).det
  · calc orthCayley A
        = (1 + A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.one_mul, orthCayley]
      _ = (1 + A)⁻¹ * (1 - A) := by
            rw [(commute_one_sub_one_add A).symm.eq, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
  · rw [orthCayley, Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero, Matrix.zero_mul]

/-- For every $A \in \mathfrak{so}(n)$, its real orthogonal Cayley transform lies in
$\mathrm{SO}(n)$. -/
theorem orthCayley_mem_specialOrthogonalGroup {A : Matrix n n ℝ}
    (hA : A ∈ skewAdjoint (Matrix n n ℝ)) :
    orthCayley A ∈ Matrix.specialOrthogonalGroup n ℝ := by
  have hAt : Aᵀ = -A := mem_skewAdjoint_matrix_iff.mp hA
  have hu_add : IsUnit (1 + A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_mem_skewAdjoint hA)
  have hu_sub : IsUnit (1 - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_mem_skewAdjoint hA)
  have htr_sub : (1 - A)ᵀ = 1 + A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hAt, sub_neg_eq_add]
  have htr_add : (1 + A)ᵀ = 1 - A := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hAt, sub_eq_add_neg]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · calc (orthCayley A)ᵀ * orthCayley A
        = (orthCayley A)ᵀ * ((1 + A)⁻¹ * (1 - A)) :=
            congrArg ((orthCayley A)ᵀ * ·) (orthCayley_eq_inv_mul A)
      _ = ((1 + A)ᵀ)⁻¹ * ((1 - A)ᵀ * ((1 + A)⁻¹ * (1 - A))) := by
            rw [orthCayley, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
      _ = (1 - A)⁻¹ * ((1 + A) * ((1 + A)⁻¹ * (1 - A))) := by
            rw [htr_add, htr_sub]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu_add, Matrix.nonsing_inv_mul _ hu_sub]
  · rw [orthCayley, Matrix.det_mul, Matrix.det_nonsing_inv,
      ← det_one_add_eq_det_one_sub_of_mem_skewAdjoint hA, Ring.mul_inverse_cancel _ hu_add]

/-- Whenever $1 + A$ is invertible, $1 + \mathrm{Cay}(A) = 2(1 + A)^{-1}$. -/
theorem one_add_orthCayley {A : Matrix n n ℝ} (hU : IsUnit (1 + A)) :
    1 + orthCayley A = (2 : ℝ) • (1 + A)⁻¹ := by
  have hd : IsUnit (1 + A).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  calc 1 + orthCayley A
      = (1 + A) * (1 + A)⁻¹ + (1 - A) * (1 + A)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hd, orthCayley]
    _ = ((1 + A) + (1 - A)) * (1 + A)⁻¹ := (Matrix.add_mul _ _ _).symm
    _ = (2 : ℝ) • (1 + A)⁻¹ := by
          have h2 : (1 + A) + (1 - A) = (2 : ℝ) • (1 : Matrix n n ℝ) := by
            ext i j; simp; ring
          rw [h2, Matrix.smul_mul, Matrix.one_mul]

private lemma one_sub_orthCayley {A : Matrix n n ℝ} (hU : IsUnit (1 + A)) :
    1 - orthCayley A = ((2 : ℝ) • A) * (1 + A)⁻¹ := by
  have hd : IsUnit (1 + A).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  calc 1 - orthCayley A
      = (1 + A) * (1 + A)⁻¹ - (1 - A) * (1 + A)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hd, orthCayley]
    _ = ((1 + A) - (1 - A)) * (1 + A)⁻¹ := (Matrix.sub_mul _ _ _).symm
    _ = ((2 : ℝ) • A) * (1 + A)⁻¹ := by
          have h2 : (1 + A) - (1 - A) = (2 : ℝ) • A := by
            ext i j; simp; ring
          rw [h2]

/-- Whenever $1 + A$ is invertible, $1 + \mathrm{Cay}(A)$ is invertible. -/
theorem isUnit_one_add_orthCayley {A : Matrix n n ℝ} (hU : IsUnit (1 + A)) :
    IsUnit (1 + orthCayley A) := by
  rw [one_add_orthCayley hU]
  have hd : IsUnit (1 + A).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hinv : IsUnit (1 + A)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_nonsing_inv]; exact hd.ringInverse)
  have h2 : IsUnit ((2 : ℝ) • (1 : Matrix n n ℝ)) :=
    isUnit_iff_exists_inv.mpr ⟨(2⁻¹ : ℝ) • (1 : Matrix n n ℝ), by ext i j; simp⟩
  simpa using h2.mul hinv

/-- Whenever $1 + A$ is invertible, $\mathrm{Cay}^{-1}(\mathrm{Cay}(A)) = A$. -/
theorem orthCayleyInv_orthCayley {A : Matrix n n ℝ} (hU : IsUnit (1 + A)) :
    orthCayleyInv (orthCayley A) = A := by
  have hd : IsUnit (1 + A).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hhalf : ((2 : ℝ) • (1 + A)⁻¹)⁻¹ = (2⁻¹ : ℝ) • (1 + A) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hd, smul_smul]
    norm_num
  rw [orthCayleyInv, one_sub_orthCayley hU, one_add_orthCayley hU, hhalf,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  norm_num

/-- For any orthogonal matrix $Q \in \mathrm{O}(n)$ with $1 + Q$ invertible, its inverse Cayley
transform $\mathrm{Cay}^{-1}(Q)$ is skew-symmetric. -/
theorem orthCayleyInv_mem_skewAdjoint {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (hUQ : IsUnit (1 + Q)) :
    orthCayleyInv Q ∈ skewAdjoint (Matrix n n ℝ) := by
  rw [mem_skewAdjoint_matrix_iff]
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hQ)
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)
  have hdQ : IsUnit (1 + Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hUQ
  have h1 : 1 + Qᵀ = Qᵀ * (1 + Q) := by rw [Matrix.mul_add, Matrix.mul_one, hQtQ, add_comm]
  have h2 : 1 - Qᵀ = -(Qᵀ * (1 - Q)) := by rw [Matrix.mul_sub, Matrix.mul_one, hQtQ, neg_sub]
  have hinv : ((1 + Q)ᵀ)⁻¹ = (1 + Q)⁻¹ * Q := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.transpose_add, Matrix.transpose_one, h1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 + Q), Matrix.mul_nonsing_inv _ hdQ, Matrix.one_mul, hQtQ]
  calc (orthCayleyInv Q)ᵀ
      = ((1 + Q)ᵀ)⁻¹ * (1 - Q)ᵀ := by
          rw [orthCayleyInv, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    _ = ((1 + Q)⁻¹ * Q) * (-(Qᵀ * (1 - Q))) := by
          rw [hinv, Matrix.transpose_sub, Matrix.transpose_one, h2]
    _ = -((1 + Q)⁻¹ * (Q * Qᵀ) * (1 - Q)) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -((1 + Q)⁻¹ * (1 - Q)) := by rw [hQQt, Matrix.mul_one]
    _ = -orthCayleyInv Q := by rw [← orthCayley_eq_inv_mul Q, orthCayleyInv_eq_orthCayley]

/-- Whenever $1 + Q$ is invertible, $1 + \mathrm{Cay}^{-1}(Q) = 2(1 + Q)^{-1}$. -/
theorem one_add_orthCayleyInv {Q : Matrix n n ℝ} (hUQ : IsUnit (1 + Q)) :
    1 + orthCayleyInv Q = (2 : ℝ) • (1 + Q)⁻¹ :=
  orthCayleyInv_eq_orthCayley Q ▸ one_add_orthCayley hUQ

/-- Whenever $1 + Q$ is invertible, $\mathrm{Cay}(\mathrm{Cay}^{-1}(Q)) = Q$. -/
theorem orthCayley_orthCayleyInv {Q : Matrix n n ℝ} (hUQ : IsUnit (1 + Q)) :
    orthCayley (orthCayleyInv Q) = Q :=
  orthCayleyInv_orthCayley hUQ

variable (n) in
/-- The explicit real orthogonal Cayley bijection between $\mathfrak{so}(n)$ and the open-dense
subset $\{Q \in \mathrm{SO}(n) \mid 1 + Q \text{ is invertible}\}$. -/
noncomputable def orthCayleyEquiv :
    skewAdjoint (Matrix n n ℝ) ≃
      {Q : Matrix.specialOrthogonalGroup n ℝ // IsUnit (1 + (Q : Matrix n n ℝ))} where
  toFun A := ⟨⟨orthCayley A.val, orthCayley_mem_specialOrthogonalGroup A.property⟩,
    isUnit_one_add_orthCayley (isUnit_one_add_of_mem_skewAdjoint A.property)⟩
  invFun Q := ⟨orthCayleyInv (Q.val : Matrix n n ℝ),
    orthCayleyInv_mem_skewAdjoint
      (Matrix.mem_specialOrthogonalGroup_iff.mp Q.val.property).1 Q.property⟩
  left_inv A :=
    Subtype.ext <| orthCayleyInv_orthCayley (isUnit_one_add_of_mem_skewAdjoint A.property)
  right_inv Q := Subtype.ext <| Subtype.ext <| orthCayley_orthCayleyInv Q.property

variable (n) in
/-- Definitional unfolding of `Matrix.orthCayleyEquiv`. -/
theorem orthCayleyEquiv_def :
    orthCayleyEquiv n =
      { toFun := fun A ↦ ⟨⟨orthCayley A.val, orthCayley_mem_specialOrthogonalGroup A.property⟩,
          isUnit_one_add_orthCayley (isUnit_one_add_of_mem_skewAdjoint A.property)⟩
        invFun := fun Q ↦ ⟨orthCayleyInv (Q.val : Matrix n n ℝ),
          orthCayleyInv_mem_skewAdjoint
            (Matrix.mem_specialOrthogonalGroup_iff.mp Q.val.property).1 Q.property⟩
        left_inv := fun A ↦ Subtype.ext <|
          orthCayleyInv_orthCayley (isUnit_one_add_of_mem_skewAdjoint A.property)
        right_inv := fun Q ↦ Subtype.ext <| Subtype.ext <| orthCayley_orthCayleyInv Q.property } :=
  rfl

/-- The underlying matrix of `orthCayleyEquiv n A` is `orthCayley A`. -/
@[simp, grind =]
theorem orthCayleyEquiv_apply (A : skewAdjoint (Matrix n n ℝ)) :
    (((orthCayleyEquiv n A).val : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      orthCayley A :=
  rfl

/-- The underlying matrix of `(orthCayleyEquiv n).symm Q` is `orthCayleyInv Q`. -/
@[simp, grind =]
theorem orthCayleyEquiv_symm_apply
    (Q : {Q : Matrix.specialOrthogonalGroup n ℝ // IsUnit (1 + (Q : Matrix n n ℝ))}) :
    (((orthCayleyEquiv n).symm Q : skewAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) =
      orthCayleyInv (Q.val : Matrix n n ℝ) :=
  rfl

end OrthCayley

end Matrix
