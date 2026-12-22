/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Unitary and Special Unitary Lie Algebras

Real Lie subalgebras of skew-Hermitian matrices `u(N)` and traceless skew-Hermitian matrices
`su(N)` inside `Matrix N N ℂ`, together with the positive-definite `ad`-invariant trace form,
reductive decomposition of subalgebras of `u(N)`, purely imaginary eigenvalues, and nontrivial
witnesses on `Fin 2`.

## Main declarations

* `LieAlgebra.Unitary.u`, `LieAlgebra.Unitary.su`: real Lie subalgebras of skew-Hermitian and
  traceless skew-Hermitian matrices in `Matrix N N ℂ` under `LieRing.ofAssociativeRing`.
* `LieAlgebra.Unitary.instFiniteDimensionalSubalgebra`, `LieAlgebra.Unitary.instFiniteDimensionalU`,
  `LieAlgebra.Unitary.instFiniteDimensionalSu`: real finite-dimensionality instances.
* `LieAlgebra.Unitary.tracelessProj`: trace-free projection `A ↦ A - (trace A / |N|) • 1`.
* `LieAlgebra.Unitary.traceBilinForm`, `LieAlgebra.Unitary.traceFormOfLeU`: real inner product
  `(X, Y) ↦ (Matrix.trace (Xᴴ * Y)).re` and its `ad`-invariant pullback to `g ≤ u N`.
* `LieAlgebra.Unitary.isCompl_center_derivedSeries_one_of_le_u`,
  `LieAlgebra.Unitary.isSemisimple_derivedSeries_one_of_le_u`,
  `LieAlgebra.Unitary.hasCentralRadical_of_le_u`,
  `LieAlgebra.Unitary.isKilling_derivedSeries_one_of_le_u`,
  `LieAlgebra.Unitary.derivedSeries_one_eq_top_of_isSemisimple_of_le_u`:
  reductivity, semisimplicity of `⁅g, g⁆`, and Killing-form negativity via
  `TauCeti.Algebra.Lie.InvariantForm.Positive`.
* `LieAlgebra.Unitary.reductiveProdEquivOfLeU`, `LieAlgebra.Unitary.reductiveProdEquivOfLeSu`:
  explicit Lie equivalence `g ≃ₗ⁅ℝ⁆ LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1`.
* `LieAlgebra.Unitary.vecMul_eq_smul_iff_mulVec_star`,
  `LieAlgebra.Unitary.eigenvalue_re_eq_zero_of_mulVec_eq_smul`,
  `LieAlgebra.Unitary.exists_imag_of_mulVec_eq_smul`,
  `LieAlgebra.Unitary.eigenvalue_re_eq_zero_of_vecMul_eq_smul`,
  `LieAlgebra.Unitary.exists_imag_of_vecMul_eq_smul`:
  purely imaginary spectrum of skew-Hermitian matrices.
* `LieAlgebra.Unitary.centralUnit`, `LieAlgebra.Unitary.diagI`,
  `LieAlgebra.Unitary.offDiagReal`: concrete `[Nontrivial]` and non-abelian witnesses on `Fin 2`.

## References

* Danhua Song, Kai Lou, Ke Wu, Jie Yang, Fuhao Zhang, *3-form Yang-Mills based on 2-crossed
  modules*, arXiv:2108.12852 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra.Unitary

open Matrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private real-scalar helpers -/

private lemma conjTranspose_real_smul {N : Type*} (r : ℝ) (A : Matrix N N ℂ) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]

private lemma real_smul_eq_complex_smul {N : Type*} (r : ℝ) (A : Matrix N N ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma trace_real_smul {N : Type*} [Fintype N] (r : ℝ) (A : Matrix N N ℂ) :
    Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
  rw [real_smul_eq_complex_smul, Matrix.trace_smul, smul_eq_mul]

/-! ### Unitary and special unitary Lie subalgebras -/

/-- The real Lie subalgebra `u(N)` of skew-Hermitian complex matrices `{A | Aᴴ = -A}` inside
`Matrix N N ℂ` equipped with the commutator bracket. -/
def u (N : Type*) [Fintype N] [DecidableEq N] : LieSubalgebra ℝ (Matrix N N ℂ) where
  carrier := {A : Matrix N N ℂ | Aᴴ = -A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᴴ = -(A + B)
    rw [Matrix.conjTranspose_add, show Aᴴ = -A from hA, show Bᴴ = -B from hB, neg_add]
  smul_mem' r {A} hA := by
    change (r • A)ᴴ = -(r • A)
    rw [conjTranspose_real_smul, show Aᴴ = -A from hA, smul_neg]
  lie_mem' {A B} hA hB := by
    change (A * B - B * A)ᴴ = -(A * B - B * A)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      show Aᴴ = -A from hA, show Bᴴ = -B from hB, neg_mul_neg, neg_mul_neg, neg_sub]

/-- Definitional carrier characterization of `u N`. -/
theorem u_def (N : Type*) [Fintype N] [DecidableEq N] :
    (u N : Set (Matrix N N ℂ)) = {A : Matrix N N ℂ | Aᴴ = -A} := by rfl

/-- The real Lie subalgebra `su(N)` of traceless skew-Hermitian complex matrices
`{A | Aᴴ = -A ∧ Matrix.trace A = 0}` inside `Matrix N N ℂ`. -/
def su (N : Type*) [Fintype N] [DecidableEq N] : LieSubalgebra ℝ (Matrix N N ℂ) where
  carrier := {A : Matrix N N ℂ | Aᴴ = -A ∧ Matrix.trace A = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB :=
    ⟨by rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add],
     by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' r {A} hA :=
    ⟨by rw [conjTranspose_real_smul, hA.1, smul_neg],
     by rw [trace_real_smul, hA.2, mul_zero]⟩
  lie_mem' {A B} hA hB :=
    ⟨by
      change (A * B - B * A)ᴴ = -(A * B - B * A)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hA.1, hB.1, neg_mul_neg, neg_mul_neg, neg_sub],
     by
      change Matrix.trace (A * B - B * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self]⟩

/-- Definitional carrier characterization of `su N`. -/
theorem su_def (N : Type*) [Fintype N] [DecidableEq N] :
    (su N : Set (Matrix N N ℂ)) = {A : Matrix N N ℂ | Aᴴ = -A ∧ Matrix.trace A = 0} := by rfl

/-- Every traceless skew-Hermitian matrix is skew-Hermitian: `su N ≤ u N`. -/
theorem su_le_u (N : Type*) [Fintype N] [DecidableEq N] : su N ≤ u N := fun _ hA ↦ hA.1

section Subalgebras

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Membership in `u N` is equivalent to skew-Hermiticity `Aᴴ = -A`. -/
@[simp, grind =]
theorem mem_u {A : Matrix N N ℂ} : A ∈ u N ↔ Aᴴ = -A := by rfl

/-- Every element of `u N` satisfies `Aᴴ = -A`. -/
theorem conjTranspose_eq_neg_of_mem_u {A : Matrix N N ℂ} (hA : A ∈ u N) : Aᴴ = -A := hA

/-- Entrywise characterization of membership in `u N`. -/
theorem mem_u_iff_entry {A : Matrix N N ℂ} : A ∈ u N ↔ ∀ i j : N, star (A j i) = -A i j := by
  rw [mem_u]
  exact ⟨fun h i j ↦ by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j,
    fun h ↦ by ext i j; simpa [Matrix.conjTranspose_apply] using h i j⟩

/-- The conjugate of the trace of a skew-Hermitian matrix is the negative of its trace. -/
theorem star_trace_eq_neg_of_mem_u {A : Matrix N N ℂ} (hA : A ∈ u N) :
    star (Matrix.trace A) = -Matrix.trace A := by
  rw [← Matrix.trace_conjTranspose, conjTranspose_eq_neg_of_mem_u hA, Matrix.trace_neg]

/-- The trace of a skew-Hermitian matrix has vanishing real part. -/
theorem trace_re_eq_zero_of_mem_u {A : Matrix N N ℂ} (hA : A ∈ u N) : (Matrix.trace A).re = 0 := by
  have h := congrArg Complex.re (star_trace_eq_neg_of_mem_u hA)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h; linarith

/-- The trace of a skew-Hermitian matrix is purely imaginary. -/
theorem trace_eq_im_mul_I_of_mem_u {A : Matrix N N ℂ} (hA : A ∈ u N) :
    Matrix.trace A = ((Matrix.trace A).im : ℂ) * Complex.I :=
  Complex.ext (by simp [trace_re_eq_zero_of_mem_u hA]) (by simp)

/-- Every diagonal entry of a skew-Hermitian matrix has vanishing real part. -/
theorem diag_re_eq_zero_of_mem_u {A : Matrix N N ℂ} (hA : A ∈ u N) (i : N) : (A i i).re = 0 := by
  have h := congrArg Complex.re (mem_u_iff_entry.mp hA i i)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h; linarith

/-- A purely imaginary scalar multiple of the identity matrix lies in `u N`. -/
theorem smul_I_one_mem_u (r : ℝ) : ((r : ℂ) * Complex.I) • (1 : Matrix N N ℂ) ∈ u N := by
  rw [mem_u, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← neg_smul]
  congr 1; apply Complex.ext <;> simp

/-- The matrix `i • 1` lies in `u N`. -/
theorem I_smul_one_mem_u : Complex.I • (1 : Matrix N N ℂ) ∈ u N := by
  have h := smul_I_one_mem_u (N := N) 1
  simp only [Complex.ofReal_one, one_mul] at h; exact h

/-- Membership in `su N` is equivalent to skew-Hermiticity and vanishing trace. -/
@[simp, grind =]
theorem mem_su {A : Matrix N N ℂ} : A ∈ su N ↔ Aᴴ = -A ∧ Matrix.trace A = 0 := by rfl

/-- Every element of `su N` satisfies `Aᴴ = -A`. -/
theorem conjTranspose_eq_neg_of_mem_su {A : Matrix N N ℂ} (hA : A ∈ su N) : Aᴴ = -A := hA.1

/-- Every element of `su N` has trace zero. -/
theorem trace_eq_zero_of_mem_su {A : Matrix N N ℂ} (hA : A ∈ su N) : Matrix.trace A = 0 := hA.2

/-- Membership in `su N` is equivalent to membership in `u N` with vanishing trace. -/
theorem mem_su_iff_mem_u_and_trace_eq_zero {A : Matrix N N ℂ} :
    A ∈ su N ↔ A ∈ u N ∧ Matrix.trace A = 0 := by rfl

/-- The commutator of any two elements of `u N` lies in `su N`. -/
theorem bracket_mem_su_of_mem_u {A B : Matrix N N ℂ} (hA : A ∈ u N) (hB : B ∈ u N) :
    ⁅A, B⁆ ∈ su N := by
  refine ⟨(u N).lie_mem hA hB, ?_⟩
  change Matrix.trace (A * B - B * A) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self]

/-- Every real Lie subalgebra of `Matrix N N ℂ` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalSubalgebra (g : LieSubalgebra ℝ (Matrix N N ℂ)) :
    FiniteDimensional ℝ g :=
  Module.Finite.of_injective g.incl.toLinearMap Subtype.val_injective

/-- `u N` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalU : FiniteDimensional ℝ (u N) :=
  instFiniteDimensionalSubalgebra (u N)

/-- `su N` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalSu : FiniteDimensional ℝ (su N) :=
  instFiniteDimensionalSubalgebra (su N)

end Subalgebras

/-! ### Trace-free projection onto `su(N)` -/

section TracelessProj

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The trace-free projection `A ↦ A - (trace A / |N|) • 1` on complex matrices. When `N` is empty
the ambient space is trivial and the map is identically zero; when `N` is nonempty
`(Fintype.card N : ℂ) ≠ 0`. -/
noncomputable def tracelessProj (A : Matrix N N ℂ) : Matrix N N ℂ :=
  A - (Matrix.trace A / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ)

/-- Definitional expansion of `tracelessProj`. -/
theorem tracelessProj_def (A : Matrix N N ℂ) :
    tracelessProj A = A - (Matrix.trace A / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) := by rfl

/-- The trace of `tracelessProj A` vanishes for every matrix `A`. -/
@[simp, grind =]
theorem trace_tracelessProj (A : Matrix N N ℂ) : Matrix.trace (tracelessProj A) = 0 := by
  by_cases hN : IsEmpty N
  · exact Matrix.trace_eq_zero_of_isEmpty _
  · have : Nonempty N := not_isEmpty_iff.mp hN
    have hcard : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [tracelessProj_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ hcard, sub_self]

/-- `tracelessProj` acts as the identity on trace-zero matrices. -/
theorem tracelessProj_eq_self_of_trace_eq_zero {A : Matrix N N ℂ} (hA : Matrix.trace A = 0) :
    tracelessProj A = A := by simp [tracelessProj_def, hA]

/-- `tracelessProj` maps zero to zero. -/
@[simp]
theorem tracelessProj_zero : tracelessProj (0 : Matrix N N ℂ) = 0 :=
  tracelessProj_eq_self_of_trace_eq_zero (Matrix.trace_zero N ℂ)

/-- `tracelessProj` maps the identity matrix to zero. -/
@[simp]
theorem tracelessProj_one : tracelessProj (1 : Matrix N N ℂ) = 0 := by
  by_cases hN : IsEmpty N
  · ext i; exact (IsEmpty.false i).elim
  · have : Nonempty N := not_isEmpty_iff.mp hN
    have hcard : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [tracelessProj_def, Matrix.trace_one, div_self hcard, one_smul, sub_self]

/-- `tracelessProj` is additive. -/
@[simp]
theorem tracelessProj_add (A B : Matrix N N ℂ) :
    tracelessProj (A + B) = tracelessProj A + tracelessProj B := by
  simp only [tracelessProj_def, Matrix.trace_add, add_div, add_smul]; abel

/-- `tracelessProj` commutes with complex scalar multiplication. -/
@[simp]
theorem tracelessProj_smul (c : ℂ) (A : Matrix N N ℂ) :
    tracelessProj (c • A) = c • tracelessProj A := by
  simp only [tracelessProj_def, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]

/-- `tracelessProj` commutes with real scalar multiplication. -/
@[simp]
theorem tracelessProj_smul_real (r : ℝ) (A : Matrix N N ℂ) :
    tracelessProj (r • A) = r • tracelessProj A := by
  rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, tracelessProj_smul]

/-- `tracelessProj` is idempotent. -/
@[simp]
theorem tracelessProj_idem (A : Matrix N N ℂ) :
    tracelessProj (tracelessProj A) = tracelessProj A :=
  tracelessProj_eq_self_of_trace_eq_zero (trace_tracelessProj A)

/-- Splitting identity recovering `A` from `tracelessProj A` and its scalar part. -/
theorem tracelessProj_add_scalar (A : Matrix N N ℂ) :
    tracelessProj A + (Matrix.trace A / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) = A := by
  simp [tracelessProj_def]

/-- The scalar part of a skew-Hermitian matrix lies in `u N`. -/
theorem trace_div_card_smul_one_mem_u {A : Matrix N N ℂ} (hA : A ∈ u N) :
    (Matrix.trace A / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) ∈ u N := by
  rw [mem_u, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← neg_smul]
  congr 1
  rw [star_div₀, star_trace_eq_neg_of_mem_u hA, Complex.star_def, Complex.conj_natCast, neg_div]

/-- `tracelessProj` preserves skew-Hermiticity and maps `u N` into `su N`. -/
theorem tracelessProj_mem_su {A : Matrix N N ℂ} (hA : A ∈ u N) : tracelessProj A ∈ su N := by
  rw [mem_su_iff_mem_u_and_trace_eq_zero]
  exact ⟨by rw [tracelessProj_def]; exact (u N).sub_mem hA (trace_div_card_smul_one_mem_u hA),
    trace_tracelessProj A⟩

end TracelessProj

/-! ### Positive-definite `ad`-invariant trace bilinear form -/

private lemma trace_conjTranspose_mul_real_smul_left {N : Type*} [Fintype N]
    (r : ℝ) (X Y : Matrix N N ℂ) :
    (Matrix.trace ((r • X)ᴴ * Y)).re = r * (Matrix.trace (Xᴴ * Y)).re := by
  rw [conjTranspose_real_smul, real_smul_eq_complex_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma trace_conjTranspose_mul_real_smul_right {N : Type*} [Fintype N]
    (r : ℝ) (X Y : Matrix N N ℂ) :
    (Matrix.trace (Xᴴ * (r • Y))).re = r * (Matrix.trace (Xᴴ * Y)).re := by
  rw [real_smul_eq_complex_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The real trace bilinear form `(X, Y) ↦ (Matrix.trace (Xᴴ * Y)).re` on `Matrix N N ℂ`. -/
noncomputable def traceBilinForm (N : Type*) [Fintype N] :
    LinearMap.BilinForm ℝ (Matrix N N ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y : Matrix N N ℂ ↦ (Matrix.trace (Xᴴ * Y)).re)
    (fun _ _ _ ↦ by rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re])
    trace_conjTranspose_mul_real_smul_left
    (fun _ _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re])
    trace_conjTranspose_mul_real_smul_right

/-- Definitional evaluation formula for `traceBilinForm`. -/
theorem traceBilinForm_def (N : Type*) [Fintype N] (X Y : Matrix N N ℂ) :
    traceBilinForm N X Y = (Matrix.trace (Xᴴ * Y)).re := by rfl

/-- Evaluation of `traceBilinForm N` at two complex matrices. -/
@[simp, grind =]
theorem traceBilinForm_apply {N : Type*} [Fintype N] (X Y : Matrix N N ℂ) :
    traceBilinForm N X Y = (Matrix.trace (Xᴴ * Y)).re := by rfl

/-- `traceBilinForm N` is symmetric. -/
theorem traceBilinForm_comm {N : Type*} [Fintype N] (X Y : Matrix N N ℂ) :
    traceBilinForm N X Y = traceBilinForm N Y X := by
  rw [traceBilinForm_apply, traceBilinForm_apply]
  have h : (Yᴴ * X)ᴴ = Xᴴ * Y := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- `traceBilinForm N` satisfies `LinearMap.BilinForm.IsSymm`. -/
theorem traceBilinForm_symm (N : Type*) [Fintype N] : (traceBilinForm N).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr ⟨fun X Y ↦ traceBilinForm_comm X Y⟩

/-- `traceBilinForm N` is reflexive. -/
theorem traceBilinForm_isRefl (N : Type*) [Fintype N] : (traceBilinForm N).IsRefl :=
  (traceBilinForm_symm N).isRefl

/-- The diagonal value `traceBilinForm N X X` equals `∑ i, ∑ j, Complex.normSq (X i j)`. -/
theorem traceBilinForm_self_eq_sum_normSq {N : Type*} [Fintype N] (X : Matrix N N ℂ) :
    traceBilinForm N X X = ∑ i : N, ∑ j : N, Complex.normSq (X i j) := by
  rw [traceBilinForm_apply, Matrix.trace, Complex.re_sum]
  calc
    ∑ j : N, (Matrix.diag (Xᴴ * X) j).re
      = ∑ j : N, ∑ i : N, (star (X i j) * X i j).re := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.conjTranspose_apply]
    _ = ∑ j : N, ∑ i : N, Complex.normSq (X i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; norm_cast
    _ = ∑ i : N, ∑ j : N, Complex.normSq (X i j) := Finset.sum_comm

/-- The diagonal of `traceBilinForm N` is nonnegative. -/
theorem traceBilinForm_self_nonneg {N : Type*} [Fintype N] (X : Matrix N N ℂ) :
    0 ≤ traceBilinForm N X X := by
  rw [traceBilinForm_self_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- The diagonal of `traceBilinForm N` vanishes if and only if the matrix is zero. -/
theorem traceBilinForm_self_eq_zero_iff {N : Type*} [Fintype N] (X : Matrix N N ℂ) :
    traceBilinForm N X X = 0 ↔ X = 0 := by
  rw [traceBilinForm_self_eq_sum_normSq]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp h
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp
    (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hij

/-- `traceBilinForm N` has positive-definite quadratic map. -/
theorem traceBilinForm_posDef (N : Type*) [Fintype N] :
    (traceBilinForm N).toQuadraticMap.PosDef := by
  rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
  exact fun X hX ↦ lt_of_le_of_ne (traceBilinForm_self_nonneg X) fun h0 ↦
    hX ((traceBilinForm_self_eq_zero_iff X).mp h0.symm)

/-- `traceBilinForm N` has anisotropic quadratic map. -/
theorem traceBilinForm_anisotropic (N : Type*) [Fintype N] :
    (traceBilinForm N).toQuadraticMap.Anisotropic := (traceBilinForm_posDef N).anisotropic

/-- `traceBilinForm N` is nondegenerate. -/
theorem traceBilinForm_nondegenerate (N : Type*) [Fintype N] :
    (traceBilinForm N).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_of_anisotropic _ (traceBilinForm_anisotropic N)

section InvariantForm

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Adjoint invariance of `traceBilinForm N` with respect to any skew-Hermitian matrix `X ∈ u N`. -/
theorem traceBilinForm_lie_left_of_mem_u {X : Matrix N N ℂ} (hX : X ∈ u N)
    (Y Z : Matrix N N ℂ) :
    traceBilinForm N ⁅X, Y⁆ Z = -traceBilinForm N Y ⁅X, Z⁆ := by
  rw [traceBilinForm_apply, traceBilinForm_apply, ← Complex.neg_re]
  congr 1
  change Matrix.trace ((X * Y - Y * X)ᴴ * Z) = -Matrix.trace (Yᴴ * (X * Z - Z * X))
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_eq_neg_of_mem_u hX, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
    Matrix.add_mul, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg,
    Matrix.mul_assoc X Yᴴ Z, Matrix.trace_mul_comm X (Yᴴ * Z), Matrix.mul_assoc Yᴴ Z X,
    Matrix.mul_assoc Yᴴ X Z, Matrix.mul_sub, Matrix.trace_sub]
  ring

/-- Restriction of `traceBilinForm N` to any real Lie subalgebra `g ≤ u N`, pulled back along
the composite inclusion `g ↪ u N ↪ Matrix N N ℂ`. -/
noncomputable def traceFormOfLeU {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    LinearMap.BilinForm ℝ g :=
  (traceBilinForm N).compl₁₂
    ((u N).incl.comp (LieSubalgebra.inclusion hg)).toLinearMap
    ((u N).incl.comp (LieSubalgebra.inclusion hg)).toLinearMap

/-- Definitional formula for `traceFormOfLeU hg`. -/
theorem traceFormOfLeU_def {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    traceFormOfLeU hg =
      (traceBilinForm N).compl₁₂
        ((u N).incl.comp (LieSubalgebra.inclusion hg)).toLinearMap
        ((u N).incl.comp (LieSubalgebra.inclusion hg)).toLinearMap := by rfl

/-- Evaluation of `traceFormOfLeU hg` at two elements of `g`. -/
@[simp, grind =]
theorem traceFormOfLeU_apply {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) (X Y : g) :
    traceFormOfLeU hg X Y = (Matrix.trace ((X : Matrix N N ℂ)ᴴ * (Y : Matrix N N ℂ))).re := by rfl

/-- `traceFormOfLeU hg` is symmetric. -/
theorem traceFormOfLeU_symm {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    (traceFormOfLeU hg).IsSymm := (traceBilinForm_symm N).compl₁₂ _

/-- `traceFormOfLeU hg` is reflexive. -/
theorem traceFormOfLeU_isRefl {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    (traceFormOfLeU hg).IsRefl := (traceFormOfLeU_symm hg).isRefl

/-- `traceFormOfLeU hg` is positive definite. -/
theorem traceFormOfLeU_posDef {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    (traceFormOfLeU hg).toQuadraticMap.PosDef :=
  (traceBilinForm N).posDef_toQuadraticMap_compl₁₂ (traceBilinForm_posDef N) _
    (fun _ _ h ↦ Subtype.ext h)

/-- `traceFormOfLeU hg` is anisotropic. -/
theorem traceFormOfLeU_anisotropic {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    (traceFormOfLeU hg).toQuadraticMap.Anisotropic := (traceFormOfLeU_posDef hg).anisotropic

/-- `traceFormOfLeU hg` is nondegenerate. -/
theorem traceFormOfLeU_nondegenerate {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    (traceFormOfLeU hg).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_of_anisotropic _ (traceFormOfLeU_anisotropic hg)

/-- `traceFormOfLeU hg` is `ad`-invariant on `g`. -/
theorem traceBilinForm_lieInvariant_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) : (traceFormOfLeU hg).lieInvariant g := fun X Y Z ↦ by
  simpa only [traceFormOfLeU_apply, ← traceBilinForm_apply, LieSubalgebra.coe_bracket] using
    traceBilinForm_lie_left_of_mem_u (hg X.property) Y.val Z.val

end InvariantForm

/-! ### Reductive decomposition of Lie subalgebras of `u(N)` -/

section Reductive

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- For any real Lie subalgebra `g ≤ u N`, its centre and derived ideal are complementary ideals. -/
theorem isCompl_center_derivedSeries_one_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) : IsCompl (LieAlgebra.center ℝ g) (LieAlgebra.derivedSeries ℝ g 1) :=
  LinearMap.BilinForm.isCompl_center_derivedSeries_one_of_anisotropic (traceFormOfLeU hg)
    (traceFormOfLeU_isRefl hg) (traceFormOfLeU_anisotropic hg)
    (traceBilinForm_lieInvariant_of_le_u hg)

/-- For any real Lie subalgebra `g ≤ u N`, the derived ideal `⁅g, g⁆` is semisimple. -/
theorem isSemisimple_derivedSeries_one_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) : LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ g 1) :=
  LinearMap.BilinForm.isSemisimple_derivedSeries_one_of_anisotropic (traceFormOfLeU hg)
    (traceFormOfLeU_isRefl hg) (traceFormOfLeU_anisotropic hg)
    (traceBilinForm_lieInvariant_of_le_u hg)

/-- Every real Lie subalgebra `g ≤ u N` is reductive: its solvable radical equals its centre. -/
theorem hasCentralRadical_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    LieAlgebra.HasCentralRadical ℝ g :=
  LinearMap.BilinForm.hasCentralRadical_of_anisotropic (traceFormOfLeU hg)
    (traceFormOfLeU_isRefl hg) (traceFormOfLeU_anisotropic hg)
    (traceBilinForm_lieInvariant_of_le_u hg)

/-- The derived ideal of any real Lie subalgebra `g ≤ u N` has nondegenerate Killing form. -/
theorem isKilling_derivedSeries_one_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) : LieAlgebra.IsKilling ℝ (LieAlgebra.derivedSeries ℝ g 1) := by
  have := hasCentralRadical_of_le_u hg; infer_instance

/-- The derived ideal of any real Lie subalgebra `g ≤ u N` is perfect as a Lie algebra. -/
theorem derivedSeries_one_derivedSeries_one_eq_top_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) : LieAlgebra.derivedSeries ℝ (LieAlgebra.derivedSeries ℝ g 1) 1 = ⊤ := by
  have := isKilling_derivedSeries_one_of_le_u hg
  exact TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ (LieAlgebra.derivedSeries ℝ g 1)

/-- A semisimple Lie subalgebra `g ≤ u N` is perfect: `⁅g, g⁆ = g`. -/
theorem derivedSeries_one_eq_top_of_isSemisimple_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) [LieAlgebra.IsSemisimple ℝ g] : LieAlgebra.derivedSeries ℝ g 1 = ⊤ := by
  have hcompl := isCompl_center_derivedSeries_one_of_le_u hg
  rw [LieAlgebra.center_eq_bot] at hcompl; simpa using hcompl.sup_eq_top

/-- The Killing form of any real Lie subalgebra `g ≤ u N` is nonpositive on the diagonal. -/
theorem killingForm_self_nonpos_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (x : g) : killingForm ℝ g x x ≤ 0 :=
  LinearMap.BilinForm.killingForm_self_nonpos_of_posDef (traceFormOfLeU hg)
    (traceFormOfLeU_symm hg) (traceFormOfLeU_posDef hg)
    (traceBilinForm_lieInvariant_of_le_u hg) x

/-- The diagonal of the Killing form of `g ≤ u N` vanishes precisely on the centre of `g`. -/
theorem killingForm_self_eq_zero_iff_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (x : g) : killingForm ℝ g x x = 0 ↔ x ∈ LieAlgebra.center ℝ g :=
  LinearMap.BilinForm.killingForm_self_eq_zero_iff_of_posDef (traceFormOfLeU hg)
    (traceFormOfLeU_symm hg) (traceFormOfLeU_posDef hg)
    (traceBilinForm_lieInvariant_of_le_u hg) x

/-- The Killing form of the derived ideal `⁅g, g⁆` of `g ≤ u N` is strictly negative definite. -/
theorem killingForm_derivedSeries_one_self_neg_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) {x : LieAlgebra.derivedSeries ℝ g 1} (hx : x ≠ 0) :
    killingForm ℝ (LieAlgebra.derivedSeries ℝ g 1) x x < 0 :=
  LinearMap.BilinForm.killingForm_derivedSeries_one_self_neg_of_posDef_of_ne_zero
    (traceFormOfLeU hg) (traceFormOfLeU_symm hg) (traceFormOfLeU_posDef hg)
    (traceBilinForm_lieInvariant_of_le_u hg) x hx

private noncomputable def centerDerivedAddHom (g : LieSubalgebra ℝ (Matrix N N ℂ)) :
    LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1 →ₗ⁅ℝ⁆ g where
  toFun p := (p.1 : g) + (p.2 : g)
  map_add' p q := by
    change ((p.1 : g) + (q.1 : g)) + ((p.2 : g) + (q.2 : g)) =
      ((p.1 : g) + (p.2 : g)) + ((q.1 : g) + (q.2 : g))
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
  map_lie' {p q} := by
    have hp1 : ∀ y : g, ⁅(p.1 : g), y⁆ = 0 := fun y ↦ by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ g g (p.1 : g)).1 p.1.property y, neg_zero]
    have hq1 : ∀ y : g, ⁅y, (q.1 : g)⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule ℝ g g (q.1 : g)).1 q.1.property
    change ⁅(p.1 : g), (q.1 : g)⁆ + ⁅(p.2 : g), (q.2 : g)⁆ =
      ⁅(p.1 : g) + (p.2 : g), (q.1 : g) + (q.2 : g)⁆
    rw [add_lie, lie_add, lie_add, hp1, hp1, hq1, zero_add, zero_add, zero_add]

private theorem centerDerivedAddHom_bijective {g : LieSubalgebra ℝ (Matrix N N ℂ)}
    (hg : g ≤ u N) : Function.Bijective (centerDerivedAddHom g) := by
  have hcompl := isCompl_center_derivedSeries_one_of_le_u hg
  refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
  · have hdiff : (p.1 : g) - (q.1 : g) = (q.2 : g) - (p.2 : g) := by
      change (p.1 : g) + (p.2 : g) = (q.1 : g) + (q.2 : g) at hpq
      rw [sub_eq_sub_iff_add_eq_add, hpq, add_comm]
    have hbot : (p.1 : g) - (q.1 : g) ∈ (⊥ : LieIdeal ℝ g) := by
      rw [← hcompl.inf_eq_bot]
      exact ⟨(LieAlgebra.center ℝ g).sub_mem p.1.property q.1.property,
        hdiff ▸ (LieAlgebra.derivedSeries ℝ g 1).sub_mem q.2.property p.2.property⟩
    have hzero : (p.1 : g) - (q.1 : g) = 0 := (LieSubmodule.mem_bot _).mp hbot
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero))
      (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hzero)).symm)
  · have hx : x ∈ (LieAlgebra.center ℝ g ⊔ LieAlgebra.derivedSeries ℝ g 1 : LieIdeal ℝ g) :=
      hcompl.sup_eq_top ▸ LieSubmodule.mem_top x
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule] at hx
    obtain ⟨z, hz, s, hs, hzs⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨z, hz⟩, ⟨s, hs⟩), hzs⟩

/-- Explicit direct-product Lie equivalence
`g ≃ₗ⁅ℝ⁆ LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1` for `g ≤ u N`. Its inverse sends
`(z, s)` to `z.1 + s.1`. -/
noncomputable def reductiveProdEquivOfLeU {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    g ≃ₗ⁅ℝ⁆ LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1 :=
  (LieEquiv.ofBijective (centerDerivedAddHom g) (centerDerivedAddHom_bijective hg)).symm

/-- Definitional characterization of `reductiveProdEquivOfLeU hg` via its inverse addition map. -/
theorem reductiveProdEquivOfLeU_def {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (p : LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1) :
    (reductiveProdEquivOfLeU hg).symm p = (p.1 : g) + (p.2 : g) := by rfl

/-- Evaluation of the inverse `(reductiveProdEquivOfLeU hg).symm` at a pair `(z, s)`. -/
@[simp, grind =]
theorem reductiveProdEquivOfLeU_symm_apply {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (p : LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1) :
    (reductiveProdEquivOfLeU hg).symm p = (p.1 : g) + (p.2 : g) := by rfl

/-- The inverse `(reductiveProdEquivOfLeU hg).symm` embeds the central factor into `g`. -/
theorem fst_reductiveProdEquivOfLeU_symm {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (z : LieAlgebra.center ℝ g) : (reductiveProdEquivOfLeU hg).symm (z, 0) = (z : g) := by simp

/-- The inverse `(reductiveProdEquivOfLeU hg).symm` embeds the derived factor into `g`. -/
theorem snd_reductiveProdEquivOfLeU_symm {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (s : LieAlgebra.derivedSeries ℝ g 1) :
    (reductiveProdEquivOfLeU hg).symm (0, s) = (s : g) := by simp

/-- Every `x : g` is the sum of its central and derived components. -/
@[simp]
theorem add_reductiveProdEquivOfLeU {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) (x : g) :
    ((reductiveProdEquivOfLeU hg x).1 : g) + ((reductiveProdEquivOfLeU hg x).2 : g) = x := by
  change (reductiveProdEquivOfLeU hg).symm (reductiveProdEquivOfLeU hg x) = x
  exact (reductiveProdEquivOfLeU hg).symm_apply_apply x

/-- Evaluation of `reductiveProdEquivOfLeU hg` on a sum `z + s` of central and derived elements. -/
theorem reductiveProdEquivOfLeU_add {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (z : LieAlgebra.center ℝ g) (s : LieAlgebra.derivedSeries ℝ g 1) :
    reductiveProdEquivOfLeU hg ((z : g) + (s : g)) = (z, s) := by
  change reductiveProdEquivOfLeU hg ((reductiveProdEquivOfLeU hg).symm (z, s)) = (z, s)
  exact (reductiveProdEquivOfLeU hg).apply_symm_apply (z, s)

/-- Evaluation of `reductiveProdEquivOfLeU hg` on a central element `z`. -/
@[simp]
theorem reductiveProdEquivOfLeU_center {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (z : LieAlgebra.center ℝ g) : reductiveProdEquivOfLeU hg (z : g) = (z, 0) := by
  simpa using reductiveProdEquivOfLeU_add hg z 0

/-- Evaluation of `reductiveProdEquivOfLeU hg` on an element `s` of the derived ideal. -/
@[simp]
theorem reductiveProdEquivOfLeU_derived {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (s : LieAlgebra.derivedSeries ℝ g 1) : reductiveProdEquivOfLeU hg (s : g) = (0, s) := by
  simpa using reductiveProdEquivOfLeU_add hg 0 s

/-- Characterization of the pair assigned to `x : g` by `reductiveProdEquivOfLeU hg`. -/
theorem reductiveProdEquivOfLeU_eq_iff {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N)
    (x : g) (z : LieAlgebra.center ℝ g) (s : LieAlgebra.derivedSeries ℝ g 1) :
    reductiveProdEquivOfLeU hg x = (z, s) ↔ x = (z : g) + (s : g) :=
  ⟨fun h ↦ by rw [← add_reductiveProdEquivOfLeU hg x, h],
   fun h ↦ by rw [h]; exact reductiveProdEquivOfLeU_add hg z s⟩

/-- Specialization of `reductiveProdEquivOfLeU` to any real Lie subalgebra `g ≤ su N`. -/
noncomputable def reductiveProdEquivOfLeSu {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ su N) :
    g ≃ₗ⁅ℝ⁆ LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1 :=
  reductiveProdEquivOfLeU (hg.trans (su_le_u N))

/-- Definitional formula for `reductiveProdEquivOfLeSu hg`. -/
theorem reductiveProdEquivOfLeSu_def {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ su N) :
    reductiveProdEquivOfLeSu hg = reductiveProdEquivOfLeU (hg.trans (su_le_u N)) := by rfl

/-- Evaluation of the inverse `(reductiveProdEquivOfLeSu hg).symm`. -/
@[simp, grind =]
theorem reductiveProdEquivOfLeSu_symm_apply {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ su N)
    (p : LieAlgebra.center ℝ g × LieAlgebra.derivedSeries ℝ g 1) :
    (reductiveProdEquivOfLeSu hg).symm p = (p.1 : g) + (p.2 : g) := by rfl

/-- Every `x : g` is the sum of its central and derived components under
`reductiveProdEquivOfLeSu hg`. -/
@[simp]
theorem add_reductiveProdEquivOfLeSu {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ su N) (x : g) :
    ((reductiveProdEquivOfLeSu hg x).1 : g) + ((reductiveProdEquivOfLeSu hg x).2 : g) = x :=
  add_reductiveProdEquivOfLeU (hg.trans (su_le_u N)) x

end Reductive

/-! ### Purely imaginary eigenvalues of skew-Hermitian matrices -/

private lemma dotProduct_star_self_eq_ofReal {N : Type*} [Fintype N] (v : N → ℂ) :
    dotProduct (star v) v = ((∑ i : N, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; norm_cast

private lemma sum_normSq_pos_of_ne_zero {N : Type*} [Fintype N] {v : N → ℂ} (hv : v ≠ 0) :
    0 < ∑ i : N, Complex.normSq (v i) := by
  obtain ⟨i, hi⟩ : ∃ i : N, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

section Eigenvalues

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Conjugate duality relating `v ᵥ* X` and `X *ᵥ star v` for a skew-Hermitian `X ∈ u N`. -/
theorem star_vecMul_of_mem_u {X : Matrix N N ℂ} (hX : X ∈ u N) (v : N → ℂ) :
    star (v ᵥ* X) = -(X *ᵥ star v) := by
  ext j
  simp only [Pi.star_apply, Pi.neg_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    star_sum, star_mul']
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mem_u_iff_entry.mp hX j i]; ring

/-- Conjugate duality relating `X *ᵥ v` and `star v ᵥ* X` for a skew-Hermitian `X ∈ u N`. -/
theorem star_mulVec_of_mem_u {X : Matrix N N ℂ} (hX : X ∈ u N) (v : N → ℂ) :
    star (X *ᵥ v) = -(star v ᵥ* X) := by
  have h := congrArg (fun w : N → ℂ ↦ -star w) (star_vecMul_of_mem_u hX (star v))
  simpa only [star_star, star_neg, neg_neg] using h.symm

/-- For `X ∈ u N`, `v` is a left eigenvector with eigenvalue `μ` if and only if `star v` is a
right eigenvector with eigenvalue `-star μ`. -/
theorem vecMul_eq_smul_iff_mulVec_star {X : Matrix N N ℂ} (hX : X ∈ u N) (v : N → ℂ) (μ : ℂ) :
    v ᵥ* X = μ • v ↔ X *ᵥ star v = (-star μ) • star v := by
  constructor
  · intro h
    have hs := congrArg star h
    rw [star_vecMul_of_mem_u hX, star_smul] at hs
    simpa [neg_smul] using congrArg Neg.neg hs
  · intro h
    have hs := congrArg (fun w : N → ℂ ↦ star (-w)) h
    rw [← star_vecMul_of_mem_u hX, star_star] at hs
    simpa only [neg_smul, neg_neg, star_smul, star_star] using hs

/-- The Rayleigh pairing `dotProduct (star v) (X *ᵥ v)` of `X ∈ u N` is skew-conjugate. -/
theorem star_dotProduct_mulVec_of_mem_u {X : Matrix N N ℂ} (hX : X ∈ u N) (v : N → ℂ) :
    star (dotProduct (star v) (X *ᵥ v)) = -dotProduct (star v) (X *ᵥ v) := by
  calc
    star (dotProduct (star v) (X *ᵥ v))
      = ∑ i : N, ∑ j : N, star (v j) * (-X j i) * v i := by
          simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [mem_u_iff_entry.mp hX j i]; ring
    _ = ∑ j : N, ∑ i : N, star (v j) * (-X j i) * v i := Finset.sum_comm
    _ = -∑ j : N, star (v j) * ∑ i : N, X j i * v i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = -dotProduct (star v) (X *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]

/-- Every right eigenvalue of a skew-Hermitian matrix `X ∈ u N` has vanishing real part. -/
theorem eigenvalue_re_eq_zero_of_mulVec_eq_smul {X : Matrix N N ℂ} (hX : X ∈ u N)
    {v : N → ℂ} (hv : v ≠ 0) {μ : ℂ} (hμ : X *ᵥ v = μ • v) : μ.re = 0 := by
  have hray := star_dotProduct_mulVec_of_mem_u hX v
  rw [hμ, dotProduct_smul, smul_eq_mul, dotProduct_star_self_eq_ofReal] at hray
  set s : ℝ := ∑ i : N, Complex.normSq (v i)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sum_normSq_pos_of_ne_zero hv).ne'
  rw [star_mul', Complex.star_def, Complex.conj_ofReal] at hray
  have hsum : (star μ + μ) * (s : ℂ) = 0 := by
    calc (star μ + μ) * (s : ℂ) = (starRingEnd ℂ) μ * (s : ℂ) + μ * (s : ℂ) := by rw [add_mul]; rfl
      _ = -(μ * (s : ℂ)) + μ * (s : ℂ) := by rw [hray]
      _ = 0 := neg_add_cancel _
  have hre := congrArg Complex.re ((mul_eq_zero.mp hsum).resolve_right hs_ne)
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre; linarith

/-- Every right eigenvalue `μ` of a skew-Hermitian matrix `X ∈ u N` equals `(μ.im : ℂ) * I`. -/
theorem eq_im_mul_I_of_mulVec_eq_smul {X : Matrix N N ℂ} (hX : X ∈ u N)
    {v : N → ℂ} (hv : v ≠ 0) {μ : ℂ} (hμ : X *ᵥ v = μ • v) : μ = (μ.im : ℂ) * Complex.I :=
  Complex.ext (by simp [eigenvalue_re_eq_zero_of_mulVec_eq_smul hX hv hμ]) (by simp)

/-- Every right eigenvalue of a skew-Hermitian matrix `X ∈ u N` is purely imaginary. -/
theorem exists_imag_of_mulVec_eq_smul {X : Matrix N N ℂ} (hX : X ∈ u N)
    {v : N → ℂ} (hv : v ≠ 0) {μ : ℂ} (hμ : X *ᵥ v = μ • v) : ∃ r : ℝ, μ = (r : ℂ) * Complex.I :=
  ⟨μ.im, eq_im_mul_I_of_mulVec_eq_smul hX hv hμ⟩

/-- Every left eigenvalue of a skew-Hermitian matrix `X ∈ u N` has vanishing real part. -/
theorem eigenvalue_re_eq_zero_of_vecMul_eq_smul {X : Matrix N N ℂ} (hX : X ∈ u N)
    {v : N → ℂ} (hv : v ≠ 0) {μ : ℂ} (hμ : v ᵥ* X = μ • v) : μ.re = 0 := by
  have hv' : star v ≠ 0 := fun h ↦ hv (by simpa using congrArg star h)
  have hre := eigenvalue_re_eq_zero_of_mulVec_eq_smul hX hv'
    ((vecMul_eq_smul_iff_mulVec_star hX v μ).mp hμ)
  simpa [Complex.star_def] using hre

/-- Every left eigenvalue `μ` of a skew-Hermitian matrix `X ∈ u N` equals `(μ.im : ℂ) * I`. -/
theorem eq_im_mul_I_of_vecMul_eq_smul {X : Matrix N N ℂ} (hX : X ∈ u N)
    {v : N → ℂ} (hv : v ≠ 0) {μ : ℂ} (hμ : v ᵥ* X = μ • v) : μ = (μ.im : ℂ) * Complex.I :=
  Complex.ext (by simp [eigenvalue_re_eq_zero_of_vecMul_eq_smul hX hv hμ]) (by simp)

/-- Every left eigenvalue of a skew-Hermitian matrix `X ∈ u N` is purely imaginary. -/
theorem exists_imag_of_vecMul_eq_smul {X : Matrix N N ℂ} (hX : X ∈ u N)
    {v : N → ℂ} (hv : v ≠ 0) {μ : ℂ} (hμ : v ᵥ* X = μ • v) : ∃ r : ℝ, μ = (r : ℂ) * Complex.I :=
  ⟨μ.im, eq_im_mul_I_of_vecMul_eq_smul hX hv hμ⟩

end Eigenvalues

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- The distinguished central element `i • 1` of `u N`. -/
def centralUnit (N : Type*) [Fintype N] [DecidableEq N] : u N :=
  ⟨Complex.I • (1 : Matrix N N ℂ), I_smul_one_mem_u⟩

/-- Definitional underlying matrix of `centralUnit N`. -/
theorem centralUnit_def (N : Type*) [Fintype N] [DecidableEq N] :
    (centralUnit N : Matrix N N ℂ) = Complex.I • (1 : Matrix N N ℂ) := by rfl

/-- Coercion of `centralUnit N` to `Matrix N N ℂ`. -/
@[simp, grind =]
theorem coe_centralUnit (N : Type*) [Fintype N] [DecidableEq N] :
    (centralUnit N : Matrix N N ℂ) = Complex.I • (1 : Matrix N N ℂ) := by rfl

section GeneralWitnesses

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- `centralUnit N` lies in the centre of `u N`. -/
theorem centralUnit_mem_center : centralUnit N ∈ LieAlgebra.center ℝ (u N) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro X; apply Subtype.ext
  change (X : Matrix N N ℂ) * (Complex.I • 1) - (Complex.I • 1) * (X : Matrix N N ℂ) = 0; simp

/-- For nonempty `N`, `centralUnit N` is nonzero. -/
theorem centralUnit_ne_zero [Nonempty N] : centralUnit N ≠ 0 := by
  intro h; obtain ⟨i⟩ := ‹Nonempty N›
  have hi := congrArg (fun M : u N ↦ (M : Matrix N N ℂ) i i) h; simp at hi

/-- For nonempty `N`, `Complex.I • 1` does not lie in `su N`. -/
theorem I_smul_one_notMem_su [Nonempty N] : Complex.I • (1 : Matrix N N ℂ) ∉ su N := by
  intro h
  have htr : Matrix.trace (Complex.I • (1 : Matrix N N ℂ)) = 0 := h.2
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  exact Complex.I_ne_zero ((mul_eq_zero.mp htr).resolve_right
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- For nonempty `N`, `su N` is strictly contained in `u N`. -/
theorem su_lt_u [Nonempty N] : su N < u N :=
  lt_of_le_of_ne (su_le_u N) fun h ↦ I_smul_one_notMem_su (N := N) (h ▸ I_smul_one_mem_u (N := N))

/-- For nonempty `N`, the identity matrix is not skew-Hermitian. -/
theorem one_notMem_u [Nonempty N] : (1 : Matrix N N ℂ) ∉ u N := by
  intro h; obtain ⟨i⟩ := ‹Nonempty N›
  have hi := congrArg (fun M : Matrix N N ℂ ↦ M i i) (conjTranspose_eq_neg_of_mem_u h)
  simp only [Matrix.conjTranspose_one, Matrix.one_apply_eq, Matrix.neg_apply] at hi
  have h2 : (2 : ℂ) = 0 := by calc (2 : ℂ) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [← hi]
    _ = 0 := by ring
  norm_num at h2

/-- For nonempty `N`, `u N` is nontrivial. -/
instance instNontrivialU [Nonempty N] : Nontrivial (u N) :=
  ⟨⟨centralUnit N, 0, centralUnit_ne_zero⟩⟩

/-- For nonempty `N`, the centre of `u N` is nontrivial. -/
instance instNontrivialCenterU [Nonempty N] : Nontrivial (LieAlgebra.center ℝ (u N)) :=
  ⟨⟨⟨centralUnit N, centralUnit_mem_center⟩, 0, fun h ↦
    centralUnit_ne_zero (congrArg Subtype.val h)⟩⟩

end GeneralWitnesses

section FinTwoWitnesses

/-- Concrete witness `diag(i, -i)` in `su (Fin 2)`. -/
def diagI : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then Complex.I else -Complex.I

/-- Definitional formula for `diagI`. -/
theorem diagI_def :
    diagI = Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then Complex.I else -Complex.I := by rfl

/-- Entrywise evaluation of `diagI`. -/
@[simp, grind =]
theorem diagI_apply (i j : Fin 2) :
    diagI i j = if i = j then (if i = 0 then Complex.I else -Complex.I) else 0 := by
  by_cases h : i = j
  · subst h; simp [diagI_def]
  · simp [diagI_def, Matrix.diagonal_apply_ne, h]

/-- `diagI` lies in `su (Fin 2)`. -/
theorem diagI_mem_su : diagI ∈ su (Fin 2) := by
  refine ⟨?_, by simp [Matrix.trace, Fin.sum_univ_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- `diagI` is nonzero. -/
theorem diagI_ne_zero : diagI ≠ 0 := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h; simp at h00

/-- Concrete off-diagonal skew-Hermitian witness `[[0, 1], [-1, 0]]` in `su (Fin 2)`. -/
def offDiagReal : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1

/-- Definitional formula for `offDiagReal`. -/
theorem offDiagReal_def :
    offDiagReal = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1 := by
  rfl

/-- Entrywise evaluation of `offDiagReal`. -/
@[simp, grind =]
theorem offDiagReal_apply (i j : Fin 2) :
    offDiagReal i j = if i = j then 0 else if i = 0 then 1 else -1 := by rfl

/-- `offDiagReal` lies in `su (Fin 2)`. -/
theorem offDiagReal_mem_su : offDiagReal ∈ su (Fin 2) := by
  refine ⟨?_, by simp [Matrix.trace]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- `diagI` and `offDiagReal` have nonzero commutator `⁅diagI, offDiagReal⁆ 0 1 = 2 * i`. -/
theorem bracket_diagI_offDiagReal_apply_zero_one :
    ⁅diagI, offDiagReal⁆ 0 1 = 2 * Complex.I := by
  change (diagI * offDiagReal - offDiagReal * diagI) 0 1 = 2 * Complex.I
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `diagI` and `offDiagReal` do not commute. -/
theorem bracket_diagI_offDiagReal_ne_zero : ⁅diagI, offDiagReal⁆ ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  rw [bracket_diagI_offDiagReal_apply_zero_one] at h01; simp at h01

/-- `su (Fin 2)` is nontrivial. -/
instance instNontrivialSuFinTwo : Nontrivial (su (Fin 2)) :=
  ⟨⟨⟨diagI, diagI_mem_su⟩, 0, fun h ↦ diagI_ne_zero (congrArg Subtype.val h)⟩⟩

/-- `su (Fin 2)` is non-abelian. -/
theorem not_isLieAbelian_su_fin_two : ¬IsLieAbelian (su (Fin 2)) := by
  intro h
  have hcomm : ⁅(⟨diagI, diagI_mem_su⟩ : su (Fin 2)),
      (⟨offDiagReal, offDiagReal_mem_su⟩ : su (Fin 2))⁆ = 0 := h.trivial _ _
  exact bracket_diagI_offDiagReal_ne_zero (congrArg Subtype.val hcomm)

/-- The derived ideal of `su (Fin 2)` is nontrivial. -/
instance instNontrivialDerivedSeriesSuFinTwo :
    Nontrivial (LieAlgebra.derivedSeries ℝ (su (Fin 2)) 1) := by
  let x : su (Fin 2) := ⟨diagI, diagI_mem_su⟩
  let y : su (Fin 2) := ⟨offDiagReal, offDiagReal_mem_su⟩
  refine ⟨⟨⟨⁅x, y⁆, LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x)
    (LieSubmodule.mem_top y)⟩, 0, fun h ↦ ?_⟩⟩
  exact bracket_diagI_offDiagReal_ne_zero
    (congrArg (fun z : su (Fin 2) ↦ (z : Matrix (Fin 2) (Fin 2) ℂ)) (congrArg Subtype.val h))

/-- The derived ideal of `u (Fin 2)` is nontrivial. -/
instance instNontrivialDerivedSeriesUFinTwo :
    Nontrivial (LieAlgebra.derivedSeries ℝ (u (Fin 2)) 1) := by
  let x : u (Fin 2) := ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩
  let y : u (Fin 2) := ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩
  refine ⟨⟨⟨⁅x, y⁆, LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x)
    (LieSubmodule.mem_top y)⟩, 0, fun h ↦ ?_⟩⟩
  exact bracket_diagI_offDiagReal_ne_zero
    (congrArg (fun z : u (Fin 2) ↦ (z : Matrix (Fin 2) (Fin 2) ℂ)) (congrArg Subtype.val h))

/-- Explicit `Fin 2` witness that `Complex.I • 1` belongs to `u (Fin 2)` and its centre, but not
to `su (Fin 2)`. -/
theorem I_smul_one_mem_u_and_notMem_su_fin_two :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ u (Fin 2) ∧
      Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ su (Fin 2) ∧
      centralUnit (Fin 2) ∈ LieAlgebra.center ℝ (u (Fin 2)) :=
  ⟨I_smul_one_mem_u, I_smul_one_notMem_su, centralUnit_mem_center⟩

/-- Explicit `Fin 2` witness that the identity matrix does not lie in `u (Fin 2)`. -/
theorem one_notMem_u_fin_two : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ u (Fin 2) := one_notMem_u

end FinTwoWitnesses

end LieAlgebra.Unitary
