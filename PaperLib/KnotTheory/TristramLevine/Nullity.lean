module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence
public import TauCeti.KnotTheory.TristramLevine.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.KnotTheory.TristramLevine.Alexander
import TauCeti.KnotTheory.TristramLevine.Enlargement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hermitian Inertia Indices, Submatrix Interlacing, and Tristram--Levine Nullity

This module develops matrix nullity over fields and `RCLike` scalars, Hermitian inertia indices
and Sylvester's law of inertia, Cauchy interlacing and low-rank Hermitian perturbation bounds, and
the Tristram--Levine nullity and reduced (Kauffman--Taylor) link nullity of Seifert matrices.

## Main declarations

* `Matrix.nullity`, `Matrix.rank_add_nullity`, `Matrix.nullity_congr`,
  `Matrix.nullity_fromBlocks_zero`, `Matrix.nullity_realify`.
* `Matrix.IsHermitian.posInertia`, `Matrix.IsHermitian.negInertia`,
  `Matrix.IsHermitian.posInertia_congr`, `Matrix.IsHermitian.negInertia_congr`,
  `Matrix.IsHermitian.posInertia_submatrix_le`, `Matrix.IsHermitian.abs_signature_sub_submatrix_le`,
  `Matrix.IsHermitian.posInertia_add_le`, `Matrix.IsHermitian.abs_signature_add_sub_le`,
  `Matrix.IsHermitian.abs_signature_add_sub_eq_zero_or_two`.
* `TauCeti.KnotTheory.tristramLevineNullity`, `TauCeti.KnotTheory.reducedTristramLevineNullity`,
  `TauCeti.KnotTheory.tristramLevineNullity_eq_nullity_alexanderMatrix`,
  `TauCeti.KnotTheory.tristramLevineNullity_eq_zero_iff`,
  `TauCeti.KnotTheory.tristramLevineNullity_enlargeColumn_of_ne_one`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.tristramLevineNullity_eq`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.reducedTristramLevineNullity_eq`.

## References

* Stefano Cipolla, Oliver Stein, Alain Zemkoho, *A single loop method for quadratic minmax
  optimization*, arXiv:2608.17830 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix LaurentPolynomial
open scoped Finset ComplexConjugate

/-! ### 1. Matrix nullity -/

namespace Matrix

section Field

variable {l m n o K L : Type*} [Fintype n] [Field K]

/-- The nullity of a matrix `A` over a field `K` with finite column index type `n`: the `K`-vector
space dimension of the kernel of `x ↦ A *ᵥ x`. -/
noncomputable def nullity (A : Matrix m n K) : ℕ :=
  Module.finrank K (LinearMap.ker A.mulVecLin)

/-- Defining formula for `Matrix.nullity`. -/
theorem nullity_def (A : Matrix m n K) :
    A.nullity = Module.finrank K (LinearMap.ker A.mulVecLin) := rfl

/-- Rank--nullity for matrices over a field: rank plus nullity equals the number of columns. -/
@[simp, grind =]
theorem rank_add_nullity (A : Matrix m n K) : A.rank + A.nullity = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, ← nullity_def] at h
  simpa using h

/-- The nullity of a matrix equals the number of columns minus its rank. -/
theorem nullity_eq_sub_rank (A : Matrix m n K) : A.nullity = Fintype.card n - A.rank := by
  have h := A.rank_add_nullity; omega

/-- The nullity of a matrix is at most its number of columns. -/
theorem nullity_le_card (A : Matrix m n K) : A.nullity ≤ Fintype.card n := by
  have h := A.rank_add_nullity; omega

/-- Any matrix with an empty column index type has nullity `0`. -/
@[simp, grind =]
theorem nullity_of_isEmpty [IsEmpty n] (A : Matrix m n K) : A.nullity = 0 := by
  have h := A.nullity_le_card; simp only [Fintype.card_eq_zero] at h; omega

/-- The zero matrix has nullity equal to its number of columns. -/
@[simp, grind =]
theorem nullity_zero : (0 : Matrix m n K).nullity = Fintype.card n := by
  simpa using rank_add_nullity (0 : Matrix m n K)

/-- The identity matrix over a field has nullity `0`. -/
@[simp, grind =]
theorem nullity_one [DecidableEq n] : (1 : Matrix n n K).nullity = 0 := by
  have h := rank_add_nullity (1 : Matrix n n K); rw [Matrix.rank_one] at h; omega

/-- Negating a matrix over a field preserves its nullity. -/
@[simp, grind =]
theorem nullity_neg (A : Matrix m n K) : (-A).nullity = A.nullity := by
  rw [nullity_eq_sub_rank, nullity_eq_sub_rank, Matrix.rank_neg]

/-- Scaling a matrix over a field by a nonzero scalar preserves its nullity. -/
theorem nullity_smul_of_ne_zero {c : K} (hc : c ≠ 0) (A : Matrix m n K) :
    (c • A).nullity = A.nullity := by
  rw [nullity_eq_sub_rank, nullity_eq_sub_rank,
    Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Reindexing the rows and columns of a matrix along equivalences preserves its nullity. -/
@[simp, grind =]
theorem nullity_submatrix_equiv {m₀ n₀ : Type*} [Fintype n₀]
    (A : Matrix m n K) (em : m₀ ≃ m) (en : n₀ ≃ n) :
    (A.submatrix em en).nullity = A.nullity := by
  rw [nullity_eq_sub_rank, nullity_eq_sub_rank, Matrix.rank_submatrix, Fintype.card_congr en]

/-- Mapping a matrix with finitely many rows along a field homomorphism preserves its nullity. -/
theorem nullity_map [Finite m] [Field L] (A : Matrix m n K) (φ : K →+* L) :
    (A.map φ).nullity = A.nullity := by
  rw [nullity_eq_sub_rank, nullity_eq_sub_rank, Matrix.rank_map]

/-- Multiplying on the left by an invertible square matrix preserves matrix nullity. -/
theorem nullity_mul_of_isUnit_det_left [Fintype m] [DecidableEq m]
    {P : Matrix m m K} (hP : IsUnit P.det) (A : Matrix m n K) :
    (P * A).nullity = A.nullity := by
  rw [nullity_eq_sub_rank, nullity_eq_sub_rank, Matrix.rank_mul_eq_right_of_isUnit_det P A hP]

/-- Multiplying on the right by an invertible square matrix preserves matrix nullity. -/
theorem nullity_mul_of_isUnit_det_right [DecidableEq n]
    (A : Matrix m n K) {Q : Matrix n n K} (hQ : IsUnit Q.det) :
    (A * Q).nullity = A.nullity := by
  rw [nullity_eq_sub_rank, nullity_eq_sub_rank, Matrix.rank_mul_eq_left_of_isUnit_det Q A hQ]

/-- Multiplying on the left and right by invertible matrices preserves matrix nullity. -/
theorem nullity_congr [Fintype m] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m K} {Q : Matrix n n K} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (A : Matrix m n K) : (P * A * Q).nullity = A.nullity := by
  rw [nullity_mul_of_isUnit_det_right _ hQ, nullity_mul_of_isUnit_det_left hP]

/-- The nullity of a block-diagonal matrix is the sum of the nullities of its blocks. -/
@[simp, grind =]
theorem nullity_fromBlocks_zero [Fintype o] (A : Matrix m n K) (B : Matrix l o K) :
    (Matrix.fromBlocks A 0 0 B).nullity = A.nullity + B.nullity := by
  let e : LinearMap.ker (Matrix.fromBlocks A 0 0 B).mulVecLin ≃ₗ[K]
      LinearMap.ker A.mulVecLin × LinearMap.ker B.mulVecLin :=
    { toFun := fun ⟨x, hx⟩ ↦
        (⟨x ∘ Sum.inl, by
          rw [LinearMap.mem_ker, ← Sum.elim_comp_inl_inr x, Matrix.mulVecLin_apply,
            Matrix.fromBlocks_mulVec] at hx; rw [LinearMap.mem_ker]
          ext i; simpa using congrFun hx (.inl i)⟩,
         ⟨x ∘ Sum.inr, by
          rw [LinearMap.mem_ker, ← Sum.elim_comp_inl_inr x, Matrix.mulVecLin_apply,
            Matrix.fromBlocks_mulVec] at hx; rw [LinearMap.mem_ker]
          ext j; simpa using congrFun hx (.inr j)⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨Sum.elim u v, by
        rw [LinearMap.mem_ker] at hu hv ⊢; rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
        change A *ᵥ u = 0 at hu; change B *ᵥ v = 0 at hv; simp [hu, hv]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Sum.elim_comp_inl_inr x)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> rfl }
  rw [nullity, e.finrank_eq, Module.finrank_prod, nullity, nullity]

/-- A square matrix over a field has nullity zero if and only if its determinant is nonzero. -/
@[grind =]
theorem nullity_eq_zero_iff_det_ne_zero [DecidableEq n] (A : Matrix n n K) :
    A.nullity = 0 ↔ A.det ≠ 0 := by
  refine ⟨fun h0 hdet ↦ ?_, fun hdet ↦ ?_⟩
  · have hinj : Function.Injective A.mulVec := by
      rw [← Matrix.rank_eq_card_iff_mulVec_injective]; have h := A.rank_add_nullity; omega
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv0 (hinj (hAv.trans (Matrix.mulVec_zero A).symm))
  · have h := A.rank_add_nullity; rw [Matrix.rank_of_det_ne_zero hdet] at h; omega

/-- A square matrix over a field has positive nullity if and only if its determinant is zero. -/
theorem nullity_pos_iff_det_eq_zero [DecidableEq n] (A : Matrix n n K) :
    0 < A.nullity ↔ A.det = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, nullity_eq_zero_iff_det_ne_zero, not_not]

/-- The nullity of a diagonal matrix counts its zero diagonal entries. -/
theorem nullity_diagonal [DecidableEq n] [DecidableEq K] (d : n → K) :
    (Matrix.diagonal d).nullity = #{i : n | d i = 0} := by
  have hsum := rank_add_nullity (Matrix.diagonal d); rw [Matrix.rank_diagonal] at hsum
  have hpart : Fintype.card {i : n // d i ≠ 0} + #{i : n | d i = 0} = Fintype.card n := by
    rw [Fintype.card_subtype, add_comm]
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
      (p := fun i ↦ d i = 0)
  omega

end Field

/-- Realifying a matrix over an `RCLike` field doubles its nullity. -/
theorem nullity_realify {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] (A : Matrix m n 𝕜) :
    A.realify.nullity = 2 * A.nullity := by
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · have hre : ∀ x : 𝕜, (RCLike.re x : 𝕜) = x := fun x ↦
      RCLike.ext (by simp) (by simp [RCLike.im_eq_zero hI])
    let eKer : LinearMap.ker A.mulVecLin ≃ₗ[ℝ] LinearMap.ker (A.map RCLike.re).mulVecLin :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨RCLike.re ∘ z, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢; ext i
          simpa [Matrix.mulVec, dotProduct, RCLike.mul_re, RCLike.im_eq_zero hI] using
            congrArg RCLike.re (congrFun hz i)⟩
        map_add' := fun _ _ ↦ by ext j; simp
        map_smul' := fun r _ ↦ by ext j; simp [RCLike.smul_re]
        invFun := fun ⟨u, hu⟩ ↦ ⟨fun j ↦ (u j : 𝕜), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢; ext i; apply RCLike.ext
          · simpa [Matrix.mulVec, dotProduct, RCLike.mul_re, RCLike.im_eq_zero hI] using
              congrFun hu i
          · simp [RCLike.im_eq_zero hI]⟩
        left_inv := fun ⟨z, _⟩ ↦ by ext j; exact hre (z j)
        right_inv := fun ⟨u, _⟩ ↦ by ext j; simp }
    let e1 : 𝕜 ≃ₗ[ℝ] ℝ :=
      { toFun := RCLike.re, map_add' := map_add RCLike.re
        map_smul' := fun r x ↦ by simp [RCLike.smul_re], invFun := algebraMap ℝ 𝕜
        left_inv := hre, right_inv := fun r ↦ by simp }
    have hfin : Module.finrank ℝ ↥(LinearMap.ker A.mulVecLin) = A.nullity := by
      simpa [e1.finrank_eq, nullity] using
        (Module.finrank_mul_finrank ℝ 𝕜 ↥(LinearMap.ker A.mulVecLin)).symm
    have hA : A = (A.map RCLike.re).map (algebraMap ℝ 𝕜) := by ext i j; exact (hre (A i j)).symm
    rw [hA, Matrix.realify_map_ofReal, nullity_fromBlocks_zero, ← hA,
      nullity, ← eKer.finrank_eq, hfin, two_mul]
  · let eKer : LinearMap.ker A.realify.mulVecLin ≃ₗ[ℝ] LinearMap.ker A.mulVecLin :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨fun j ↦ (u (.inl j) : 𝕜) + (u (.inr j) : 𝕜) * RCLike.I, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢; ext i; apply RCLike.ext
          · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, RCLike.mul_re, RCLike.mul_im,
              hI, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_eq_add_neg] using
              congrFun hu (.inl i)
          · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, RCLike.mul_re, RCLike.mul_im,
              hI, Finset.sum_add_distrib, add_comm] using congrFun hu (.inr i)⟩
        map_add' := fun u v ↦ by ext j; simp; ring
        map_smul' := fun r u ↦ by ext j; simp [Algebra.smul_def]; ring
        invFun := fun ⟨z, hz⟩ ↦ ⟨Sum.elim (RCLike.re ∘ z) (RCLike.im ∘ z), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢; ext (i | i)
          · have h1 := congrArg RCLike.re (congrFun hz i)
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
              Sum.elim_inl, Sum.elim_inr, Matrix.realify_apply_inl_inl,
              Matrix.realify_apply_inl_inr, map_sum, RCLike.mul_re, Finset.sum_sub_distrib,
              neg_mul, Finset.sum_neg_distrib, Pi.zero_apply, map_zero] at h1 ⊢; linarith
          · have h2 := congrArg RCLike.im (congrFun hz i)
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
              Sum.elim_inl, Sum.elim_inr, Matrix.realify_apply_inr_inl,
              Matrix.realify_apply_inr_inr, map_sum, RCLike.mul_im, Finset.sum_add_distrib,
              Pi.zero_apply, map_zero] at h2 ⊢; linarith⟩
        left_inv := fun ⟨u, _⟩ ↦ by ext (j | j) <;> simp [hI]
        right_inv := fun ⟨z, _⟩ ↦ by ext j; exact RCLike.re_add_im (z j) }
    let e2 : 𝕜 ≃ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun x ↦ (RCLike.re x, RCLike.im x), map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by simp [RCLike.smul_re, RCLike.smul_im]
        invFun := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
        left_inv := RCLike.re_add_im, right_inv := fun p ↦ by ext <;> simp [hI] }
    have hdim : Module.finrank ℝ 𝕜 = 2 := by
      rw [e2.finrank_eq, Module.finrank_prod, Module.finrank_self]
    rw [nullity, eKer.finrank_eq, ← Module.finrank_mul_finrank ℝ 𝕜 ↥(LinearMap.ker A.mulVecLin),
      hdim, nullity]

end Matrix

/-! ### 2. Hermitian inertia indices, Sylvester's law, and parity -/

namespace Matrix.IsHermitian

section Inertia

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] {A : Matrix ι ι 𝕜}

/-- The positive index of inertia of a Hermitian matrix `A`: the number of strictly positive
eigenvalues of `A`, counted with multiplicity. -/
noncomputable def posInertia (hA : A.IsHermitian) : ℕ := by
  classical exact #{i : ι | 0 < hA.eigenvalues i}

/-- The negative index of inertia of a Hermitian matrix `A`: the number of strictly negative
eigenvalues of `A`, counted with multiplicity. -/
noncomputable def negInertia (hA : A.IsHermitian) : ℕ := by
  classical exact #{i : ι | hA.eigenvalues i < 0}

/-- Defining formula for `Matrix.IsHermitian.posInertia`. -/
theorem posInertia_def [DecidableEq ι] (hA : A.IsHermitian) :
    hA.posInertia = #{i : ι | 0 < hA.eigenvalues i} := by rw [posInertia]; congr!

/-- Defining formula for `Matrix.IsHermitian.negInertia`. -/
theorem negInertia_def [DecidableEq ι] (hA : A.IsHermitian) :
    hA.negInertia = #{i : ι | hA.eigenvalues i < 0} := by rw [negInertia]; congr!

/-- The signature of a Hermitian matrix equals its positive inertia minus its negative inertia. -/
theorem signature_eq_posInertia_sub_negInertia (hA : A.IsHermitian) :
    hA.signature = (hA.posInertia : ℤ) - hA.negInertia := by
  classical
  rw [hA.signature_def, hA.posInertia_def, hA.negInertia_def, Finset.card_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
  · simp [h, asymm h]
  · simp [h]
  · simp [h, h.not_gt]

/-- The positive and negative indices of inertia of a Hermitian matrix sum to its rank. -/
theorem posInertia_add_negInertia_eq_rank (hA : A.IsHermitian) :
    hA.posInertia + hA.negInertia = A.rank := by
  classical
  rw [hA.posInertia_def, hA.negInertia_def, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  · rw [Finset.disjoint_filter]; exact fun _ _ hpos hneg ↦ lt_asymm hpos hneg

/-- The multiplicity of `0` as an eigenvalue of a Hermitian matrix equals its nullity. -/
theorem card_eigenvalues_eq_zero [DecidableEq ι] (hA : A.IsHermitian) :
    #{i : ι | hA.eigenvalues i = 0} = A.nullity := by
  have hsum := A.rank_add_nullity; rw [hA.rank_eq_card_non_zero_eigs] at hsum
  have hcard : Fintype.card {i : ι // hA.eigenvalues i ≠ 0} =
      #{i : ι | ¬ hA.eigenvalues i = 0} := by classical exact Fintype.card_subtype _
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i ↦ hA.eigenvalues i = 0)
  simp only [Finset.card_univ] at hpart; omega

/-- The positive inertia, negative inertia, and nullity of a Hermitian matrix sum to its size. -/
theorem posInertia_add_negInertia_add_nullity (hA : A.IsHermitian) :
    hA.posInertia + hA.negInertia + A.nullity = Fintype.card ι := by
  rw [hA.posInertia_add_negInertia_eq_rank, A.rank_add_nullity]

/-- Twice the positive inertia of a Hermitian matrix equals its rank plus its signature. -/
theorem two_mul_posInertia (hA : A.IsHermitian) :
    (2 * hA.posInertia : ℤ) = A.rank + hA.signature := by
  have hsig := hA.signature_eq_posInertia_sub_negInertia
  have hrk := hA.posInertia_add_negInertia_eq_rank; omega

/-- Twice the negative inertia of a Hermitian matrix equals its rank minus its signature. -/
theorem two_mul_negInertia (hA : A.IsHermitian) :
    (2 * hA.negInertia : ℤ) = A.rank - hA.signature := by
  have hsig := hA.signature_eq_posInertia_sub_negInertia
  have hrk := hA.posInertia_add_negInertia_eq_rank; omega

private lemma posInertia_eq_of_rank_eq_of_signature_eq {B : Matrix κ κ 𝕜} [Fintype κ]
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hrk : A.rank = B.rank)
    (hsig : hA.signature = hB.signature) : hA.posInertia = hB.posInertia := by
  have h1 := hA.two_mul_posInertia; have h2 := hB.two_mul_posInertia; omega

private lemma negInertia_eq_of_rank_eq_of_signature_eq {B : Matrix κ κ 𝕜} [Fintype κ]
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hrk : A.rank = B.rank)
    (hsig : hA.signature = hB.signature) : hA.negInertia = hB.negInertia := by
  have h1 := hA.two_mul_negInertia; have h2 := hB.two_mul_negInertia; omega

/-- The zero matrix has positive index of inertia `0`. -/
@[simp, grind =]
theorem posInertia_zero :
    (Matrix.isHermitian_zero : (0 : Matrix ι ι 𝕜).IsHermitian).posInertia = 0 := by
  have h :=
    (Matrix.isHermitian_zero : (0 : Matrix ι ι 𝕜).IsHermitian).posInertia_add_negInertia_eq_rank
  rw [Matrix.rank_zero] at h; omega

/-- The zero matrix has negative index of inertia `0`. -/
@[simp, grind =]
theorem negInertia_zero :
    (Matrix.isHermitian_zero : (0 : Matrix ι ι 𝕜).IsHermitian).negInertia = 0 := by
  have h :=
    (Matrix.isHermitian_zero : (0 : Matrix ι ι 𝕜).IsHermitian).posInertia_add_negInertia_eq_rank
  rw [Matrix.rank_zero] at h; omega

/-- Any Hermitian matrix on an empty index type has positive index of inertia `0`. -/
@[simp, grind =]
theorem posInertia_of_isEmpty [IsEmpty ι] (hA : A.IsHermitian) : hA.posInertia = 0 := by
  have h := hA.posInertia_add_negInertia_add_nullity; simp only [Fintype.card_eq_zero] at h; omega

/-- Any Hermitian matrix on an empty index type has negative index of inertia `0`. -/
@[simp, grind =]
theorem negInertia_of_isEmpty [IsEmpty ι] (hA : A.IsHermitian) : hA.negInertia = 0 := by
  have h := hA.posInertia_add_negInertia_add_nullity; simp only [Fintype.card_eq_zero] at h; omega

/-- Negating a Hermitian matrix exchanges its positive and negative indices of inertia. -/
@[simp, grind =]
theorem posInertia_neg (hA : A.IsHermitian) : hA.neg.posInertia = hA.negInertia := by
  have h1 := hA.neg.two_mul_posInertia; have h2 := hA.two_mul_negInertia
  rw [Matrix.rank_neg, hA.signature_neg] at h1; omega

/-- Negating a Hermitian matrix exchanges its negative and positive indices of inertia. -/
@[simp, grind =]
theorem negInertia_neg (hA : A.IsHermitian) : hA.neg.negInertia = hA.posInertia := by
  have h1 := hA.neg.two_mul_negInertia; have h2 := hA.two_mul_posInertia
  rw [Matrix.rank_neg, hA.signature_neg] at h1; omega

/-- **Sylvester's law of inertia for positive Hermitian inertia.** -/
theorem posInertia_congr [DecidableEq ι] {P : Matrix ι ι 𝕜} (hP : IsUnit P.det)
    (hA : A.IsHermitian) :
    (Matrix.isHermitian_mul_mul_conjTranspose P hA).posInertia = hA.posInertia := by
  have hPH : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP.star
  refine posInertia_eq_of_rank_eq_of_signature_eq _ hA ?_ (hA.signature_congr hP)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPH, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]

/-- **Sylvester's law of inertia for negative Hermitian inertia.** -/
theorem negInertia_congr [DecidableEq ι] {P : Matrix ι ι 𝕜} (hP : IsUnit P.det)
    (hA : A.IsHermitian) :
    (Matrix.isHermitian_mul_mul_conjTranspose P hA).negInertia = hA.negInertia := by
  have hPH : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP.star
  refine negInertia_eq_of_rank_eq_of_signature_eq _ hA ?_ (hA.signature_congr hP)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPH, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]

omit [Fintype ι] in
private lemma rank_fromBlocks_zero [Finite ι] [Finite κ]
    (A : Matrix ι ι 𝕜) (B : Matrix κ κ 𝕜) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hsum := Matrix.rank_add_nullity (Matrix.fromBlocks A 0 0 B)
  have hsumA := A.rank_add_nullity; have hsumB := B.rank_add_nullity
  rw [Matrix.nullity_fromBlocks_zero, Fintype.card_sum] at hsum; omega

/-- Block direct sums act additively on the positive index of inertia. -/
@[simp, grind =]
theorem posInertia_fromBlocks_zero [Fintype κ] {B : Matrix κ κ 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.fromBlocks Matrix.conjTranspose_zero hB).posInertia = hA.posInertia + hB.posInertia := by
  have h1 := (hA.fromBlocks Matrix.conjTranspose_zero hB).two_mul_posInertia
  have h2 := hA.two_mul_posInertia; have h3 := hB.two_mul_posInertia
  rw [rank_fromBlocks_zero, hA.signature_fromBlocks_zero hB] at h1; omega

/-- Block direct sums act additively on the negative index of inertia. -/
@[simp, grind =]
theorem negInertia_fromBlocks_zero [Fintype κ] {B : Matrix κ κ 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.fromBlocks Matrix.conjTranspose_zero hB).negInertia = hA.negInertia + hB.negInertia := by
  have h1 := (hA.fromBlocks Matrix.conjTranspose_zero hB).two_mul_negInertia
  have h2 := hA.two_mul_negInertia; have h3 := hB.two_mul_negInertia
  rw [rank_fromBlocks_zero, hA.signature_fromBlocks_zero hB] at h1; omega

/-- Reindexing both coordinates along an equivalence preserves the positive index of inertia. -/
@[simp, grind =]
theorem posInertia_submatrix_equiv_self [Fintype κ] (e : ι ≃ κ) (hA : A.IsHermitian) :
    (hA.submatrix e.symm).posInertia = hA.posInertia :=
  posInertia_eq_of_rank_eq_of_signature_eq (hA.submatrix e.symm) hA
    (Matrix.rank_submatrix A e.symm e.symm) (hA.signature_submatrix_equiv_self e)

/-- Reindexing both coordinates along an equivalence preserves the negative index of inertia. -/
@[simp, grind =]
theorem negInertia_submatrix_equiv_self [Fintype κ] (e : ι ≃ κ) (hA : A.IsHermitian) :
    (hA.submatrix e.symm).negInertia = hA.negInertia :=
  negInertia_eq_of_rank_eq_of_signature_eq (hA.submatrix e.symm) hA
    (Matrix.rank_submatrix A e.symm e.symm) (hA.signature_submatrix_equiv_self e)

/-- Entrywise conjugation preserves the positive index of inertia. -/
@[simp, grind =]
theorem posInertia_map_starRingEnd (hA : A.IsHermitian) :
    (hA.map (starRingEnd 𝕜) (by simp [Function.Semiconj])).posInertia = hA.posInertia :=
  posInertia_eq_of_rank_eq_of_signature_eq _ hA
    (Matrix.rank_map A (starRingEnd 𝕜)) hA.signature_map_starRingEnd

/-- Entrywise conjugation preserves the negative index of inertia. -/
@[simp, grind =]
theorem negInertia_map_starRingEnd (hA : A.IsHermitian) :
    (hA.map (starRingEnd 𝕜) (by simp [Function.Semiconj])).negInertia = hA.negInertia :=
  negInertia_eq_of_rank_eq_of_signature_eq _ hA
    (Matrix.rank_map A (starRingEnd 𝕜)) hA.signature_map_starRingEnd

/-- Realifying a Hermitian matrix doubles the positive index of its quadratic form. -/
theorem sigPos_toQuadraticForm'_realify [DecidableEq ι] (hA : A.IsHermitian) :
    sigPos A.realify.toQuadraticForm' = 2 * hA.posInertia := by
  have hAeq : A = (hA.eigenvectorUnitary : Matrix ι ι 𝕜) *
      (Matrix.diagonal hA.eigenvalues).map ((↑) : ℝ → 𝕜) *
      ((hA.eigenvectorUnitary : Matrix ι ι 𝕜))ᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_map (by simp)]
    simp [Function.comp_def]
  have hUR : IsUnit ((hA.eigenvectorUnitary : Matrix ι ι 𝕜)).realify.det :=
    Matrix.isUnit_det_realify_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe)
  have hequiv : A.realify.toQuadraticForm'.Equivalent
      ((Matrix.diagonal hA.eigenvalues).toQuadraticForm'.prod
        (Matrix.diagonal hA.eigenvalues).toQuadraticForm') := by
    conv_lhs => rw [hAeq]
    rw [Matrix.realify_mul, Matrix.realify_mul, Matrix.realify_conjTranspose,
      Matrix.realify_map_ofReal]
    exact ⟨(Matrix.isometryEquivCongr hUR _).trans (Matrix.isometryEquivFromBlocks _ _)⟩
  rw [hequiv.sigPos_eq, QuadraticForm.sigPos_prod, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, posInertia_def, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred, two_mul]

/-- Realifying a Hermitian matrix doubles the negative index of its quadratic form. -/
theorem sigNeg_toQuadraticForm'_realify [DecidableEq ι] (hA : A.IsHermitian) :
    sigNeg A.realify.toQuadraticForm' = 2 * hA.negInertia := by
  rw [← sigPos_neg, ← Matrix.toQuadraticForm'_neg, ← Matrix.realify_neg,
    hA.neg.sigPos_toQuadraticForm'_realify, hA.posInertia_neg]

/-- The positive inertia of a real diagonal Hermitian matrix counts its positive entries. -/
@[simp]
theorem posInertia_diagonal [DecidableEq ι] {d : ι → ℝ} :
    (Matrix.isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜))
      (by ext i; simp)).posInertia = #{i : ι | 0 < d i} := by
  classical
  have hreal : (Matrix.diagonal fun i ↦ (d i : 𝕜)).realify =
      Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
    rw [show Matrix.diagonal (fun i ↦ (d i : 𝕜)) = (Matrix.diagonal d).map (algebraMap ℝ 𝕜) from
      (Matrix.diagonal_map (by simp)).symm, Matrix.realify_map_ofReal]
  have h := (Matrix.isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜))
    (by ext i; simp)).sigPos_toQuadraticForm'_realify
  rw [hreal, (QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩),
    QuadraticForm.sigPos_prod, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred] at h
  omega

/-- The negative inertia of a real diagonal Hermitian matrix counts its negative entries. -/
@[simp]
theorem negInertia_diagonal [DecidableEq ι] {d : ι → ℝ} :
    (Matrix.isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜))
      (by ext i; simp)).negInertia = #{i : ι | d i < 0} := by
  classical
  have hreal : (Matrix.diagonal fun i ↦ (d i : 𝕜)).realify =
      Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
    rw [show Matrix.diagonal (fun i ↦ (d i : 𝕜)) = (Matrix.diagonal d).map (algebraMap ℝ 𝕜) from
      (Matrix.diagonal_map (by simp)).symm, Matrix.realify_map_ofReal]
  have h := (Matrix.isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜))
    (by ext i; simp)).sigNeg_toQuadraticForm'_realify
  rw [hreal, (QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩),
    QuadraticForm.sigNeg_prod, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred] at h
  omega

/-- The absolute value of a Hermitian signature is bounded above by the matrix rank. -/
theorem natAbs_signature_le_rank (hA : A.IsHermitian) : hA.signature.natAbs ≤ A.rank := by
  have hsig := hA.signature_eq_posInertia_sub_negInertia
  have hrk := hA.posInertia_add_negInertia_eq_rank; omega

/-- Sharp modulus--nullity bound: the absolute signature plus the nullity is at most `|ι|`. -/
theorem abs_signature_add_nullity_le_card (hA : A.IsHermitian) :
    |hA.signature| + (A.nullity : ℤ) ≤ Fintype.card ι := by
  have hsig := hA.signature_eq_posInertia_sub_negInertia
  have hsum := hA.posInertia_add_negInertia_add_nullity
  have habs : |hA.signature| ≤ (hA.posInertia : ℤ) + hA.negInertia := by
    rw [hsig, abs_le]; constructor <;> omega
  omega

/-- Signature--nullity parity law: `signature + nullity ≡ |ι| (mod 2)`. -/
theorem signature_add_nullity_modEq_two (hA : A.IsHermitian) :
    hA.signature + (A.nullity : ℤ) ≡ (Fintype.card ι : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]; refine ⟨(hA.negInertia : ℤ), ?_⟩
  have hsig := hA.signature_eq_posInertia_sub_negInertia
  have hsum := hA.posInertia_add_negInertia_add_nullity; omega

/-- A nonsingular Hermitian matrix of even size has even signature. -/
theorem even_signature_of_even_card_of_det_ne_zero [DecidableEq ι] (hA : A.IsHermitian)
    (heven : Even (Fintype.card ι)) (hdet : A.det ≠ 0) : Even hA.signature := by
  have hnull : A.nullity = 0 := (A.nullity_eq_zero_iff_det_ne_zero).mpr hdet
  have hmod := hA.signature_add_nullity_modEq_two
  rw [hnull, Nat.cast_zero, add_zero, Int.modEq_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := heven; obtain ⟨m, hm⟩ := hmod; exact ⟨k - m, by omega⟩

/-- Extremal signature `|sig(A)| = |ι|` holds iff `i₊(A) = |ι|` or `i₋(A) = |ι|`. -/
theorem abs_signature_eq_card_iff (hA : A.IsHermitian) :
    |hA.signature| = Fintype.card ι ↔
      hA.posInertia = Fintype.card ι ∨ hA.negInertia = Fintype.card ι := by
  have hsig := hA.signature_eq_posInertia_sub_negInertia
  have hsum := hA.posInertia_add_negInertia_add_nullity
  rw [hsig, abs_eq (Nat.cast_nonneg _)]; omega

end Inertia

/-! ### 3. Cauchy interlacing and low-rank Hermitian perturbations -/

section Interlacing

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] {A : Matrix ι ι 𝕜}

private lemma posInertia_eq_card_eigenvalues₀ [DecidableEq ι] (hA : A.IsHermitian) :
    hA.posInertia = #{k : Fin (Fintype.card ι) | 0 < hA.eigenvalues₀ k} := by
  rw [posInertia_def]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun k hk ↦ ⟨e k, ?_, e.symm_apply_apply k⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [Matrix.IsHermitian.eigenvalues, e] using hk

/-- **Cauchy interlacing lower inertia bound** along an embedding `f : κ ↪ ι`. -/
theorem posInertia_submatrix_le (hA : A.IsHermitian) (f : κ ↪ ι) :
    (hA.submatrix f).posInertia ≤ hA.posInertia := by
  classical
  rw [posInertia_eq_card_eigenvalues₀, posInertia_eq_card_eigenvalues₀]
  refine Finset.card_le_card_of_injOn (Fin.castLE (Fintype.card_le_of_embedding f))
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.trans_le (hA.eigenvalues₀_submatrix_le f k)

/-- **Cauchy interlacing upper inertia bound** along an embedding `f : κ ↪ ι`. -/
theorem posInertia_le_submatrix_add_card_sub (hA : A.IsHermitian) (f : κ ↪ ι) :
    hA.posInertia ≤ (hA.submatrix f).posInertia + (Fintype.card ι - Fintype.card κ) := by
  classical
  rw [posInertia_eq_card_eigenvalues₀, posInertia_eq_card_eigenvalues₀]
  have hle : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_embedding f
  let S : Finset (Fin (Fintype.card ι)) :=
    Finset.filter (fun j ↦ 0 < hA.eigenvalues₀ j) Finset.univ
  let S₁ := Finset.filter (fun j : Fin (Fintype.card ι) ↦ j.val < Fintype.card ι - Fintype.card κ) S
  let S₂ :=
    Finset.filter (fun j : Fin (Fintype.card ι) ↦ ¬ j.val < Fintype.card ι - Fintype.card κ) S
  have hpart : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun j ↦ j.val < Fintype.card ι - Fintype.card κ)).symm
  have hS₁ : S₁.card ≤ Fintype.card ι - Fintype.card κ := by
    calc S₁.card ≤ (Finset.range (Fintype.card ι - Fintype.card κ)).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
      _ = Fintype.card ι - Fintype.card κ := Finset.card_range _
  let T : Finset (Fin (Fintype.card κ)) :=
    Finset.filter (fun k ↦ 0 < (hA.submatrix f).eigenvalues₀ k) Finset.univ
  have hS₂ : S₂.card ≤ T.card := by
    rw [← Finset.card_image_of_injOn
      (f := fun j : Fin (Fintype.card ι) ↦ j.val - (Fintype.card ι - Fintype.card κ))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        simp only [S₂, Finset.mem_coe, Finset.mem_filter, not_lt] at hj₁ hj₂
        dsimp only at h; exact Fin.ext (by omega)),
      ← Finset.card_image_of_injective T Fin.val_injective]
    refine Finset.card_le_card fun n hn ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    have hjlt := j.isLt
    let k : Fin (Fintype.card κ) := ⟨j.val - (Fintype.card ι - Fintype.card κ), by omega⟩
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hjk : Fin.cast (Nat.add_sub_of_le hle)
        (k.addNat (Fintype.card ι - Fintype.card κ)) = j := by ext; dsimp [k]; omega
    have hinter := hA.eigenvalues₀_le_eigenvalues₀_submatrix f k
    rw [hjk] at hinter; exact hj.1.trans_le hinter
  change S.card ≤ T.card + (Fintype.card ι - Fintype.card κ); omega

omit [Fintype ι] in
private lemma posInertia_neg_submatrix (hA : A.IsHermitian) (f : κ ↪ ι) :
    (hA.neg.submatrix f).posInertia = (hA.submatrix f).negInertia := by
  have key : ∀ {B : Matrix κ κ 𝕜} (hB : B.IsHermitian),
      B = -(A.submatrix f f) → hB.posInertia = (hA.submatrix f).negInertia := by
    rintro B hB rfl; exact (hA.submatrix f).posInertia_neg
  exact key (hA.neg.submatrix f) (by ext; simp)

/-- Taking a principal submatrix along `f : κ ↪ ι` cannot increase the negative inertia. -/
theorem negInertia_submatrix_le (hA : A.IsHermitian) (f : κ ↪ ι) :
    (hA.submatrix f).negInertia ≤ hA.negInertia := by
  have h := hA.neg.posInertia_submatrix_le f
  rwa [posInertia_neg_submatrix hA f, hA.posInertia_neg] at h

/-- Deleting `|ι| - |κ|` rows and columns decreases the negative inertia by at most `|ι| - |κ|`. -/
theorem negInertia_le_submatrix_add_card_sub (hA : A.IsHermitian) (f : κ ↪ ι) :
    hA.negInertia ≤ (hA.submatrix f).negInertia + (Fintype.card ι - Fintype.card κ) := by
  have h := hA.neg.posInertia_le_submatrix_add_card_sub f
  rwa [posInertia_neg_submatrix hA f, hA.posInertia_neg] at h

/-- **Principal submatrix Lipschitz bound for Hermitian signatures.** -/
theorem abs_signature_sub_submatrix_le (hA : A.IsHermitian) (f : κ ↪ ι) :
    |hA.signature - (hA.submatrix f).signature| ≤ (Fintype.card ι - Fintype.card κ : ℤ) := by
  have hle : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_embedding f
  have hp1 := hA.posInertia_submatrix_le f; have hp2 := hA.posInertia_le_submatrix_add_card_sub f
  have hn1 := hA.negInertia_submatrix_le f; have hn2 := hA.negInertia_le_submatrix_add_card_sub f
  have hsA := hA.signature_eq_posInertia_sub_negInertia
  have hsB := (hA.submatrix f).signature_eq_posInertia_sub_negInertia
  rw [abs_le]; constructor <;> omega

/-- **Principal submatrix Lipschitz bound for Hermitian nullity.** -/
theorem abs_nullity_sub_submatrix_le (hA : A.IsHermitian) (f : κ ↪ ι) :
    |(A.nullity : ℤ) - ((A.submatrix f f).nullity : ℤ)| ≤
      (Fintype.card ι - Fintype.card κ : ℤ) := by
  have hle : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_embedding f
  have hp1 := hA.posInertia_submatrix_le f; have hp2 := hA.posInertia_le_submatrix_add_card_sub f
  have hn1 := hA.negInertia_submatrix_le f; have hn2 := hA.negInertia_le_submatrix_add_card_sub f
  have hsumA := hA.posInertia_add_negInertia_add_nullity
  have hsumB := (hA.submatrix f).posInertia_add_negInertia_add_nullity
  rw [abs_le]; constructor <;> omega

end Interlacing

section Perturbation

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {A E : Matrix ι ι 𝕜}

private lemma exists_nonpos_subspace_of_quadraticForm {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) :
    ∃ U : Submodule ℝ M, sigPos Q + Module.finrank ℝ U = Module.finrank ℝ M ∧
      ∀ x ∈ U, Q x ≤ 0 := by
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  let m : Set (Fin (Module.finrank ℝ M)) := {k | w k ≤ 0}
  refine ⟨(Pi.spanSubset ℝ m).map e.symm.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩,
      LinearEquiv.finrank_map_eq, Pi.dim_spanSubset]
    have hcompl : {k | 0 < w k}.ncard + m.ncard = Nat.card (Fin (Module.finrank ℝ M)) := by
      convert Set.ncard_add_ncard_compl {k | 0 < w k}; ext k; simp [m]
    simpa using hcompl
  · rintro _ ⟨v, hv, rfl⟩; change Q (e.symm v) ≤ 0
    rw [e.symm.map_app, QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    by_cases hk : k ∈ m
    · exact smul_nonpos_of_nonpos_of_nonneg hk (mul_self_nonneg _)
    · simp [Pi.mem_spanSubset_iff.mp hv k hk]

/-- **Subadditivity of the positive index of inertia** for sums of Hermitian matrices. -/
theorem posInertia_add_le (hA : A.IsHermitian) (hE : E.IsHermitian) :
    (hA.add hE).posInertia ≤ hA.posInertia + hE.posInertia := by
  classical
  let QA := A.realify.toQuadraticForm'; let QE := E.realify.toQuadraticForm'
  let QAE := (A + E).realify.toQuadraticForm'
  have hQAE : QAE = QA + QE := by
    dsimp [QAE, QA, QE]; rw [Matrix.realify_add, Matrix.toQuadraticForm'_add]
  obtain ⟨P, hPrank, hPpos⟩ := exists_finrank_eq_sigPos_and_posDef QAE
  obtain ⟨UA, hdimA, hUA⟩ := exists_nonpos_subspace_of_quadraticForm QA
  obtain ⟨UE, hdimE, hUE⟩ := exists_nonpos_subspace_of_quadraticForm QE
  have hdisj : Disjoint P (UA ⊓ UE) := by
    rw [Submodule.disjoint_def]; intro x hxP ⟨hxA, hxE⟩; by_contra hx0
    have hpos := hPpos ⟨x, hxP⟩ (by simpa using hx0)
    rw [QuadraticMap.restrict_apply, hQAE, add_apply] at hpos
    linarith [hUA x hxA, hUE x hxE]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq UA UE
  have hsup : Module.finrank ℝ ↥(UA ⊔ UE) ≤ Module.finrank ℝ (ι ⊕ ι → ℝ) := Submodule.finrank_le _
  have hdisj_dim := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have hsAE := (hA.add hE).sigPos_toQuadraticForm'_realify
  have hsA := hA.sigPos_toQuadraticForm'_realify; have hsE := hE.sigPos_toQuadraticForm'_realify
  change sigPos QAE = _ at hsAE; change sigPos QA = _ at hsA; change sigPos QE = _ at hsE; omega

/-- **Subadditivity of the negative index of inertia** for sums of Hermitian matrices. -/
theorem negInertia_add_le (hA : A.IsHermitian) (hE : E.IsHermitian) :
    (hA.add hE).negInertia ≤ hA.negInertia + hE.negInertia := by
  have h := hA.neg.posInertia_add_le hE.neg
  have key : ∀ {B : Matrix ι ι 𝕜} (hB : B.IsHermitian),
      B = -(A + E) → hB.posInertia = (hA.add hE).negInertia := by
    rintro B hB rfl; exact (hA.add hE).posInertia_neg
  rwa [key (hA.neg.add hE.neg) (neg_add A E).symm, hA.posInertia_neg, hE.posInertia_neg] at h

/-- **Sharp rank-perturbation bound for Hermitian signatures.** -/
theorem abs_signature_add_sub_le (hA : A.IsHermitian) (hE : E.IsHermitian) :
    |(hA.add hE).signature - hA.signature| ≤ (E.rank : ℤ) + |hE.signature| := by
  have hp1 := hA.posInertia_add_le hE; have hn1 := hA.negInertia_add_le hE
  have hp2 : hA.posInertia ≤ (hA.add hE).posInertia + hE.negInertia := by
    have h := (hA.add hE).posInertia_add_le hE.neg
    have key : ∀ {B : Matrix ι ι 𝕜} (hB : B.IsHermitian),
        B = A → hB.posInertia = hA.posInertia := by rintro B hB rfl; rfl
    rwa [key ((hA.add hE).add hE.neg) (add_neg_cancel_right A E), hE.posInertia_neg] at h
  have hn2 : hA.negInertia ≤ (hA.add hE).negInertia + hE.posInertia := by
    have h := (hA.add hE).negInertia_add_le hE.neg
    have key : ∀ {B : Matrix ι ι 𝕜} (hB : B.IsHermitian),
        B = A → hB.negInertia = hA.negInertia := by rintro B hB rfl; rfl
    rwa [key ((hA.add hE).add hE.neg) (add_neg_cancel_right A E), hE.negInertia_neg] at h
  have hsAE := (hA.add hE).signature_eq_posInertia_sub_negInertia
  have hsA := hA.signature_eq_posInertia_sub_negInertia
  have hsE := hE.signature_eq_posInertia_sub_negInertia
  have hrE := hE.posInertia_add_negInertia_eq_rank
  have habsE : (hE.signature ≤ |hE.signature|) ∧ (-hE.signature ≤ |hE.signature|) :=
    ⟨le_abs_self _, neg_le_abs _⟩
  rw [abs_le]; constructor <;> linarith

/-- **Lipschitz rank bound for Hermitian signatures**: `|sig(A + E) - sig(A)| ≤ 2 * rank(E)`. -/
theorem abs_signature_add_sub_le_two_mul_rank (hA : A.IsHermitian) (hE : E.IsHermitian) :
    |(hA.add hE).signature - hA.signature| ≤ 2 * (E.rank : ℤ) := by
  have h1 := hA.abs_signature_add_sub_le hE
  have hsig := hE.signature_eq_posInertia_sub_negInertia
  have hrk := hE.posInertia_add_negInertia_eq_rank
  have habs : |hE.signature| ≤ (E.rank : ℤ) := by
    rw [hsig, ← hrk, abs_le]; constructor <;> omega
  linarith

/-- Adding a Hermitian perturbation with `negInertia = 0` cannot decrease the positive inertia. -/
theorem le_posInertia_add_of_negInertia_eq_zero (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hE0 : hE.negInertia = 0) : hA.posInertia ≤ (hA.add hE).posInertia := by
  have h := (hA.add hE).posInertia_add_le hE.neg
  have key : ∀ {B : Matrix ι ι 𝕜} (hB : B.IsHermitian),
      B = A → hB.posInertia = hA.posInertia := by rintro B hB rfl; rfl
  rwa [key ((hA.add hE).add hE.neg) (add_neg_cancel_right A E), hE.posInertia_neg, hE0,
    add_zero] at h

/-- Adding a Hermitian perturbation with `negInertia = 0` increases `posInertia` by at most
`E.rank`. -/
theorem posInertia_add_le_add_rank_of_negInertia_eq_zero (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hE0 : hE.negInertia = 0) : (hA.add hE).posInertia ≤ hA.posInertia + E.rank := by
  have h := hA.posInertia_add_le hE; have hrk := hE.posInertia_add_negInertia_eq_rank; omega

/-- Adding a Hermitian perturbation with `negInertia = 0` cannot increase the negative inertia. -/
theorem negInertia_add_le_of_negInertia_eq_zero (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hE0 : hE.negInertia = 0) : (hA.add hE).negInertia ≤ hA.negInertia := by
  have h := hA.negInertia_add_le hE; omega

/-- Adding a Hermitian perturbation with `negInertia = 0` cannot decrease the signature, and
increases it by at most `2 * E.rank`. -/
theorem signature_le_signature_add_of_negInertia_eq_zero (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hE0 : hE.negInertia = 0) :
    0 ≤ (hA.add hE).signature - hA.signature ∧
      (hA.add hE).signature - hA.signature ≤ 2 * (E.rank : ℤ) := by
  have hp1 := hA.le_posInertia_add_of_negInertia_eq_zero hE hE0
  have hn1 := hA.negInertia_add_le_of_negInertia_eq_zero hE hE0
  have hsAE := (hA.add hE).signature_eq_posInertia_sub_negInertia
  have hsA := hA.signature_eq_posInertia_sub_negInertia
  exact ⟨by omega, (le_abs_self _).trans (hA.abs_signature_add_sub_le_two_mul_rank hE)⟩

/-- **Rank-at-most-one nonsingular dichotomy** for Hermitian signatures. -/
theorem abs_signature_add_sub_eq_zero_or_two [DecidableEq ι] (hA : A.IsHermitian)
    (hE : E.IsHermitian) (hrk : E.rank ≤ 1) (hdetA : A.det ≠ 0) (hdetAE : (A + E).det ≠ 0) :
    |(hA.add hE).signature - hA.signature| = 0 ∨
      |(hA.add hE).signature - hA.signature| = 2 := by
  have hnullA : A.nullity = 0 := (A.nullity_eq_zero_iff_det_ne_zero).mpr hdetA
  have hnullAE : (A + E).nullity = 0 := ((A + E).nullity_eq_zero_iff_det_ne_zero).mpr hdetAE
  have hmodA := hA.signature_add_nullity_modEq_two
  have hmodAE := (hA.add hE).signature_add_nullity_modEq_two
  rw [hnullA, Nat.cast_zero, add_zero] at hmodA; rw [hnullAE, Nat.cast_zero, add_zero] at hmodAE
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hmodA.trans hmodAE.symm)
  have hbnd := hA.abs_signature_add_sub_le_two_mul_rank hE
  rw [hk, abs_mul, abs_two] at hbnd ⊢
  have hk0 : 0 ≤ |k| := abs_nonneg k; omega

end Perturbation

end Matrix.IsHermitian

/-! ### 4. Tristram--Levine nullity, Alexander nullity, and S-equivalence -/

namespace TauCeti.KnotTheory

section Nullity

variable {ι κ : Type*} [Fintype ι]

/-- The **Tristram--Levine nullity** `η_ω(V)` of a real square matrix `V` at `ω : ℂ`: the complex
kernel dimension of `tristramLevineForm V ω`. -/
noncomputable def tristramLevineNullity (V : Matrix ι ι ℝ) (ω : ℂ) : ℕ :=
  (tristramLevineForm V ω).nullity

/-- The **reduced Tristram--Levine nullity** (or Kauffman--Taylor link nullity) `n_ω(V)` of a real
square matrix `V` at `ω`, defined by `η_ω(V) + 1`. -/
noncomputable def reducedTristramLevineNullity (V : Matrix ι ι ℝ) (ω : ℂ) : ℕ :=
  tristramLevineNullity V ω + 1

/-- Defining formula for `tristramLevineNullity`. -/
theorem tristramLevineNullity_def (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity V ω = (tristramLevineForm V ω).nullity := rfl

/-- Defining formula for `reducedTristramLevineNullity`. -/
theorem reducedTristramLevineNullity_def (V : Matrix ι ι ℝ) (ω : ℂ) :
    reducedTristramLevineNullity V ω = tristramLevineNullity V ω + 1 := rfl

/-- At `ω = 1`, the Tristram--Levine form vanishes identically, so its nullity equals `|ι|`. -/
@[simp, grind =]
theorem tristramLevineNullity_one (V : Matrix ι ι ℝ) :
    tristramLevineNullity V 1 = Fintype.card ι := by
  rw [tristramLevineNullity_def, tristramLevineForm_one, Matrix.nullity_zero]

/-- The zero matrix has Tristram--Levine nullity `|ι|` at every complex parameter. -/
@[simp, grind =]
theorem tristramLevineNullity_zero_matrix (ω : ℂ) :
    tristramLevineNullity (0 : Matrix ι ι ℝ) ω = Fintype.card ι := by
  rw [tristramLevineNullity_def, tristramLevineForm_zero_matrix, Matrix.nullity_zero]

/-- Any matrix on an empty index type has Tristram--Levine nullity `0`. -/
@[simp, grind =]
theorem tristramLevineNullity_of_isEmpty [IsEmpty ι] (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity V ω = 0 := by
  rw [tristramLevineNullity_def, Matrix.nullity_of_isEmpty]

/-- Complex-conjugating `ω` preserves the Tristram--Levine nullity. -/
@[simp, grind =]
theorem tristramLevineNullity_conj (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity V (conj ω) = tristramLevineNullity V ω := by
  rw [tristramLevineNullity_def, tristramLevineNullity_def, tristramLevineForm_conj,
    Matrix.nullity_map]

/-- Transposing `V` preserves the Tristram--Levine nullity. -/
@[simp, grind =]
theorem tristramLevineNullity_transpose (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity Vᵀ ω = tristramLevineNullity V ω := by
  rw [tristramLevineNullity_def, tristramLevineForm_transpose, ← tristramLevineNullity_def,
    tristramLevineNullity_conj]

/-- Negating `V` preserves the Tristram--Levine nullity. -/
@[simp, grind =]
theorem tristramLevineNullity_neg (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity (-V) ω = tristramLevineNullity V ω := by
  rw [tristramLevineNullity_def, tristramLevineNullity_def, tristramLevineForm_neg,
    Matrix.nullity_neg]

/-- Passing to the mirror Seifert matrix `-Vᵀ` preserves the Tristram--Levine nullity. -/
theorem tristramLevineNullity_neg_transpose (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity (-Vᵀ) ω = tristramLevineNullity V ω := by
  rw [tristramLevineNullity_neg, tristramLevineNullity_transpose]

/-- Congruence `V ↦ P * V * Pᵀ` by an invertible real matrix `P` preserves the Tristram--Levine
nullity. -/
theorem tristramLevineNullity_congr [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity (P * V * Pᵀ) ω = tristramLevineNullity V ω := by
  have hPC : IsUnit (P.map ((↑) : ℝ → ℂ)).det :=
    RingHom.map_det Complex.ofRealHom P ▸ hP.map Complex.ofRealHom
  have hPCH : IsUnit ((P.map ((↑) : ℝ → ℂ))ᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact hPC.star
  rw [tristramLevineNullity_def, tristramLevineNullity_def, tristramLevineForm_congr,
    Matrix.nullity_congr hPC hPCH]

/-- The Tristram--Levine nullity is additive under block direct sums. -/
@[simp, grind =]
theorem tristramLevineNullity_fromBlocks_zero [Fintype κ]
    (V : Matrix ι ι ℝ) (W : Matrix κ κ ℝ) (ω : ℂ) :
    tristramLevineNullity (Matrix.fromBlocks V 0 0 W) ω =
      tristramLevineNullity V ω + tristramLevineNullity W ω := by
  rw [tristramLevineNullity_def, tristramLevineNullity_def, tristramLevineNullity_def,
    tristramLevineForm_fromBlocks_zero, Matrix.nullity_fromBlocks_zero]

/-- Reindexing a real square matrix along an equivalence preserves its Tristram--Levine nullity. -/
@[simp, grind =]
theorem tristramLevineNullity_submatrix_equiv_self [Fintype κ] (e : ι ≃ κ)
    (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineNullity (V.submatrix e.symm e.symm) ω = tristramLevineNullity V ω := by
  rw [tristramLevineNullity_def, tristramLevineNullity_def, tristramLevineForm_submatrix,
    Matrix.nullity_submatrix_equiv]

/-- At `ω = -1`, the Tristram--Levine nullity equals the real nullity of `V + Vᵀ`. -/
theorem tristramLevineNullity_neg_one (V : Matrix ι ι ℝ) :
    tristramLevineNullity V (-1) = (V + Vᵀ).nullity := by
  rw [tristramLevineNullity_def, tristramLevineForm_neg_one]
  have halg : algebraMap ℝ ℂ = Complex.ofRealHom := RingHom.ext fun _ ↦ rfl
  rw [halg, Matrix.nullity_map _ Complex.ofRealHom,
    Matrix.nullity_smul_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0)]

/-- Principal submatrix Lipschitz bound for `tristramLevineSignature` along `f : κ ↪ ι`. -/
theorem abs_tristramLevineSignature_sub_submatrix_le [Fintype κ] (V : Matrix ι ι ℝ) (f : κ ↪ ι)
    (ω : ℂ) :
    |tristramLevineSignature V ω - tristramLevineSignature (V.submatrix f f) ω| ≤
      (Fintype.card ι - Fintype.card κ : ℤ) := by
  have hsub : tristramLevineSignature (V.submatrix f f) ω =
      ((isHermitian_tristramLevineForm V ω).submatrix f).signature := by
    rw [tristramLevineSignature_def]
    have key : ∀ {B : Matrix κ κ ℂ} (hB : B.IsHermitian),
        B = (tristramLevineForm V ω).submatrix f f →
          hB.signature = ((isHermitian_tristramLevineForm V ω).submatrix f).signature := by
      rintro B hB rfl; rfl
    exact key _ (tristramLevineForm_submatrix f V ω)
  rw [tristramLevineSignature_def, hsub]
  exact (isHermitian_tristramLevineForm V ω).abs_signature_sub_submatrix_le f

/-- Principal submatrix Lipschitz bound for `tristramLevineNullity` along `f : κ ↪ ι`. -/
theorem abs_tristramLevineNullity_sub_submatrix_le [Fintype κ] (V : Matrix ι ι ℝ) (f : κ ↪ ι)
    (ω : ℂ) :
    |(tristramLevineNullity V ω : ℤ) - (tristramLevineNullity (V.submatrix f f) ω : ℤ)| ≤
      (Fintype.card ι - Fintype.card κ : ℤ) := by
  rw [tristramLevineNullity_def, tristramLevineNullity_def, tristramLevineForm_submatrix]
  exact (isHermitian_tristramLevineForm V ω).abs_nullity_sub_submatrix_le f

/-- **Alexander matrix identification of Tristram--Levine nullity** on `Circle \ {1}`. -/
theorem tristramLevineNullity_eq_nullity_alexanderMatrix (V : Matrix ι ι ℝ) (ω : Circle)
    (hω : ω ≠ 1) :
    tristramLevineNullity V ω =
      ((alexanderMatrix V).map (eval₂ Complex.ofRealHom (Circle.toUnits ω))).nullity := by
  have hcoe : (ω : ℂ) ≠ 1 := fun h ↦ hω (Subtype.ext h)
  have hconj : conj (ω : ℂ) - 1 ≠ 0 := fun h ↦
    hcoe (by simpa using congrArg (starRingEnd ℂ) (sub_eq_zero.mp h))
  rw [tristramLevineNullity_def, tristramLevineForm_eq_smul_alexanderMatrix,
    Matrix.nullity_smul_of_ne_zero hconj]

/-- **Alexander root criterion for Tristram--Levine nullity** on `Circle \ {1}`. -/
@[grind =]
theorem tristramLevineNullity_eq_zero_iff [DecidableEq ι] (V : Matrix ι ι ℝ) (ω : Circle)
    (hω : ω ≠ 1) :
    tristramLevineNullity V ω = 0 ↔
      eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander V) ≠ 0 := by
  rw [tristramLevineNullity_def, Matrix.nullity_eq_zero_iff_det_ne_zero,
    det_tristramLevineForm_ne_zero_iff V ω hω]

/-- On `Circle \ {1}`, `tristramLevineNullity` is positive iff `alexander V` vanishes at `ω`. -/
theorem tristramLevineNullity_pos_iff [DecidableEq ι] (V : Matrix ι ι ℝ) (ω : Circle)
    (hω : ω ≠ 1) :
    0 < tristramLevineNullity V ω ↔
      eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander V) = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, tristramLevineNullity_eq_zero_iff V ω hω, not_not]

/-- **Modulus--nullity bound for Tristram--Levine invariants**: `|σ_ω(V)| + η_ω(V) ≤ |ι|`. -/
theorem abs_tristramLevineSignature_add_nullity_le_card (V : Matrix ι ι ℝ) (ω : ℂ) :
    |tristramLevineSignature V ω| + (tristramLevineNullity V ω : ℤ) ≤ Fintype.card ι := by
  rw [tristramLevineSignature_def, tristramLevineNullity_def]
  exact (isHermitian_tristramLevineForm V ω).abs_signature_add_nullity_le_card

/-- **Signature--nullity parity**: `σ_ω(V) + η_ω(V) ≡ |ι| (mod 2)`. -/
theorem tristramLevineSignature_add_nullity_modEq_two (V : Matrix ι ι ℝ) (ω : ℂ) :
    tristramLevineSignature V ω + (tristramLevineNullity V ω : ℤ) ≡
      (Fintype.card ι : ℤ) [ZMOD 2] := by
  rw [tristramLevineSignature_def, tristramLevineNullity_def]
  exact (isHermitian_tristramLevineForm V ω).signature_add_nullity_modEq_two

/-- For `|ι| = 2g` and `ω ∈ S¹ \ {1}` away from Alexander roots, `σ_ω(V)` is even. -/
theorem even_tristramLevineSignature_of_card_eq_two_mul [DecidableEq ι] {g : ℕ} (V : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 2 * g) (ω : Circle) (hω : ω ≠ 1)
    (hΔ : eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander V) ≠ 0) :
    Even (tristramLevineSignature V ω) := by
  have hnull : tristramLevineNullity V ω = 0 := (tristramLevineNullity_eq_zero_iff V ω hω).mpr hΔ
  have hmod := tristramLevineSignature_add_nullity_modEq_two V ω
  rw [hnull, Nat.cast_zero, add_zero, hcard, Int.modEq_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := hmod; exact ⟨(g : ℤ) - k, by omega⟩

/-- For an even-sized Seifert matrix (`|ι| = 2g`), `|σ_ω(V)| ≤ 2g` at every complex parameter. -/
theorem abs_tristramLevineSignature_le_two_mul_of_card_eq_two_mul {g : ℕ} (V : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 2 * g) (ω : ℂ) :
    |tristramLevineSignature V ω| ≤ 2 * (g : ℤ) := by
  have h := abs_tristramLevineSignature_add_nullity_le_card V ω; rw [hcard] at h; omega

/-- **Elementary column enlargement preserves Tristram--Levine nullity away from `ω = 1`.** -/
theorem tristramLevineNullity_enlargeColumn_of_ne_one (V : Matrix ι ι ℝ) (ξ : ι → ℝ)
    {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity (enlargeColumn V ξ) ω = tristramLevineNullity V ω := by
  classical
  have hb : 1 - conj ω ≠ 0 := fun h ↦
    hω (sub_eq_zero.mp (by simpa using congrArg conj h)).symm
  have ha : 1 - ω ≠ 0 := sub_ne_zero.mpr hω.symm
  let E : Matrix ι (Fin 2) ℂ := (1 - ω) • (enlargeBlock ξ).map ((↑) : ℝ → ℂ)
  let F : Matrix ι (Fin 2) ℂ := Matrix.of fun i ↦ ![0, -(1 - ω) * ξ i / (1 - conj ω)]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1 - ω], ![1 - conj ω, 0]]
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  have hFE : F * Eᴴ = 0 := by
    ext i j; simp [F, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hEF : E + F * H = 0 := by
    ext i j; fin_cases j <;> simp [F, E, H, Matrix.mul_apply, Fin.sum_univ_two, hb]; ring
  have hEH : Eᴴ + H * Fᴴ = 0 := by
    simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hH.eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hEF
  let P : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℂ := Matrix.fromBlocks 1 F 0 1
  have hP : IsUnit P.det := by simp [P]
  have hPH : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP.star
  have hcong : P * tristramLevineForm (enlargeColumn V ξ) ω * Pᴴ =
      Matrix.fromBlocks (tristramLevineForm V ω) 0 0 H := by
    rw [tristramLevineForm_enlargeColumn]
    have hH_eq : (Matrix.of ![![(0 : ℂ), 1 - ω], ![1 - conj ω, 0]]) = H := rfl
    rw [hH_eq]
    change Matrix.fromBlocks 1 F 0 1 * Matrix.fromBlocks (tristramLevineForm V ω) E Eᴴ H *
      (Matrix.fromBlocks 1 F 0 1)ᴴ = _
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.conjTranspose_one, Matrix.conjTranspose_zero, hFE, hEF, zero_add, add_zero, hEH]
  have hHdet : H.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [H, ha, hb]
  have hHnull : H.nullity = 0 := (H.nullity_eq_zero_iff_det_ne_zero).mpr hHdet
  rw [tristramLevineNullity_def, ← Matrix.nullity_congr hP hPH, hcong,
    Matrix.nullity_fromBlocks_zero, hHnull, add_zero, ← tristramLevineNullity_def]

/-- **Elementary row enlargement preserves Tristram--Levine nullity away from `ω = 1`.** -/
theorem tristramLevineNullity_enlargeRow_of_ne_one (V : Matrix ι ι ℝ) (η : ι → ℝ)
    {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity (enlargeRow V η) ω = tristramLevineNullity V ω := by
  rw [enlargeRow_def, tristramLevineNullity_transpose,
    tristramLevineNullity_enlargeColumn_of_ne_one Vᵀ η hω, tristramLevineNullity_transpose]

/-- At `ω = 1`, elementary column enlargement increases the Tristram--Levine nullity by `2`. -/
theorem tristramLevineNullity_enlargeColumn_one (V : Matrix ι ι ℝ) (ξ : ι → ℝ) :
    tristramLevineNullity (enlargeColumn V ξ) 1 = tristramLevineNullity V 1 + 2 := by
  simp [Fintype.card_sum]

end Nullity

/-! ### 5. S-equivalence invariance and `Fin 2` knot witnesses -/

namespace IntegralSquareMatrix

namespace IsMove

/-- One elementary S-equivalence move preserves the Tristram--Levine nullity at every `ω ≠ 1`. -/
theorem tristramLevineNullity_eq {V W : IntegralSquareMatrix} (h : IsMove V W)
    {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity (W.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineNullity (V.2.map ((↑) : ℤ → ℝ)) ω := by
  cases h with
  | congr V P hP =>
      have hPReal : IsUnit (P.map (Int.castRingHom ℝ)).det :=
        RingHom.map_det (Int.castRingHom ℝ) P ▸ hP.map (Int.castRingHom ℝ)
      change tristramLevineNullity ((P * V * Pᵀ).map (Int.castRingHom ℝ)) ω =
        tristramLevineNullity (V.map (Int.castRingHom ℝ)) ω
      rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
      exact tristramLevineNullity_congr hPReal (V.map (Int.castRingHom ℝ)) ω
  | enlargeColumn V xi =>
      change tristramLevineNullity ((enlargeColumnFin V xi).map (Int.castRingHom ℝ)) ω =
        tristramLevineNullity (V.map (Int.castRingHom ℝ)) ω
      rw [map_enlargeColumnFin, enlargeColumnFin_def, tristramLevineNullity_submatrix_equiv_self,
        tristramLevineNullity_enlargeColumn_of_ne_one _ _ hω]
  | enlargeRow V eta =>
      change tristramLevineNullity ((enlargeRowFin V eta).map (Int.castRingHom ℝ)) ω =
        tristramLevineNullity (V.map (Int.castRingHom ℝ)) ω
      rw [map_enlargeRowFin, enlargeRowFin_def, tristramLevineNullity_submatrix_equiv_self,
        tristramLevineNullity_enlargeRow_of_ne_one _ _ hω]

end IsMove

namespace SEquivalent

/-- **S-equivalence invariance of Tristram--Levine nullity** away from `ω = 1`. -/
theorem tristramLevineNullity_eq {V W : IntegralSquareMatrix} (h : SEquivalent V W)
    {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity (V.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineNullity (W.2.map ((↑) : ℤ → ℝ)) ω := by
  apply Relation.eqvGen_le (r' := Setoid.ker fun X : IntegralSquareMatrix ↦
    tristramLevineNullity (X.2.map ((↑) : ℤ → ℝ)) ω) ?_ V W h
  intro X Y hmove; exact (hmove.tristramLevineNullity_eq hω).symm

/-- **S-equivalence invariance of reduced Tristram--Levine nullity** away from `ω = 1`. -/
theorem reducedTristramLevineNullity_eq {V W : IntegralSquareMatrix} (h : SEquivalent V W)
    {ω : ℂ} (hω : ω ≠ 1) :
    reducedTristramLevineNullity (V.2.map ((↑) : ℤ → ℝ)) ω =
      reducedTristramLevineNullity (W.2.map ((↑) : ℤ → ℝ)) ω := by
  rw [reducedTristramLevineNullity_def, reducedTristramLevineNullity_def,
    h.tristramLevineNullity_eq hω]

end SEquivalent

end IntegralSquareMatrix

section Witnesses

/-- For the figure-eight Seifert matrix on `Fin 2`, the Tristram--Levine nullity vanishes at every
unit-circle parameter `ω ≠ 1`. -/
theorem tristramLevineNullity_figureEightSeifertMatrix_eq_zero (ω : Circle) (hω : ω ≠ 1) :
    tristramLevineNullity (figureEightSeifertMatrix.map ((↑) : ℤ → ℝ)) ω = 0 := by
  have hcast : figureEightSeifertMatrix.map ((↑) : ℤ → ℝ) =
      figureEightSeifertMatrix.map (Int.castRingHom ℝ) := rfl
  rw [hcast, tristramLevineNullity_def, Matrix.nullity_eq_zero_iff_det_ne_zero]
  exact det_tristramLevineForm_figureEightSeifertMatrix_ne_zero ω hω

/-- For the right-handed trefoil Seifert matrix on `Fin 2`, there exists a unit-circle root
`ω = exp(i π / 3) ≠ 1` where the Tristram--Levine nullity is strictly positive. -/
theorem exists_circle_ne_one_tristramLevineNullity_trefoilSeifertMatrix_pos :
    ∃ ω : Circle, ω ≠ 1 ∧
      0 < tristramLevineNullity (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω := by
  let ω₀ : Circle := Circle.exp (Real.pi / 3)
  have hre : (ω₀ : ℂ).re = 1 / 2 := by
    dsimp only [ω₀]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have hne : ω₀ ≠ 1 := by
    intro h
    have := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    rw [hre] at this
    norm_num at this
  refine ⟨ω₀, hne, ?_⟩
  have hcast : trefoilSeifertMatrix.map ((↑) : ℤ → ℝ) =
      trefoilSeifertMatrix.map (Int.castRingHom ℝ) := rfl
  rw [hcast, tristramLevineNullity_def, Matrix.nullity_pos_iff_det_eq_zero]
  by_contra hdet
  exact (det_tristramLevineForm_trefoilSeifertMatrix_ne_zero_iff ω₀ hne).mp hdet hre

/-- Nontrivial `Fin 2` witnesses separating nonsingular (`nullity = 0`) and singular (`nullity > 0`)
Hermitian matrices, as well as strictly positive and strictly negative inertia indices. -/
theorem exists_fin_two_hermitian_inertia_witnesses :
    (∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.nullity = 0) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.nullity ≠ 0) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian),
      hA.posInertia = 1 ∧ hA.negInertia = 1 ∧ A.nullity = 0) := by
  refine ⟨⟨1, Matrix.nullity_one⟩, ⟨0, by simp⟩, ?_⟩
  have hp : #{i : Fin 2 | 0 < (![1, -1] : Fin 2 → ℝ) i} = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two]; norm_num
  have hn : #{i : Fin 2 | (![1, -1] : Fin 2 → ℝ) i < 0} = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two]; norm_num
  refine ⟨Matrix.diagonal fun i : Fin 2 ↦ ((![1, -1] i : ℝ) : ℂ),
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp), ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian.posInertia_diagonal]; exact hp
  · rw [Matrix.IsHermitian.negInertia_diagonal]; exact hn
  · have h := (Matrix.isHermitian_diagonal_of_self_adjoint
      (fun i : Fin 2 ↦ ((![1, -1] i : ℝ) : ℂ))
      (by ext i; simp)).posInertia_add_negInertia_add_nullity
    rw [Matrix.IsHermitian.posInertia_diagonal, Matrix.IsHermitian.negInertia_diagonal,
      hp, hn, Fintype.card_fin] at h
    omega

end Witnesses

end TauCeti.KnotTheory
