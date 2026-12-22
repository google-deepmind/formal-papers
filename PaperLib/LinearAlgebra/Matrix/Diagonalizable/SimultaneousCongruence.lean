/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.SimultaneousSimilarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Simultaneous Diagonalization of Symmetric Matrices by Congruence

This module develops congruence diagonalization of symmetric matrices, linear pencils, maximum
pencil rank, and full-rank and rank-deficient characterizations of simultaneous diagonalization by
congruence (Bustamante, Mellon, and Velasco, *SIAM J. Matrix Anal. Appl.* 41 (2020), 1616–1629,
Theorems 7 and 9):

1. **Single symmetric matrix congruence diagonalization**: over any field `K` with
   `Invertible (2 : K)`, every symmetric matrix is congruent to a diagonal matrix.
2. **Simultaneous diagonalization by congruence (SDC)**:
   `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence`, determinantal form, automatic
   symmetry, and permanence under diagonal families, congruence, reindexing, subsingletons, and
   ring maps.
3. **Linear pencils and maximum pencil rank**: `PaperLib.Matrix.linearPencil`,
   `PaperLib.Matrix.maxPencilRank`, attainment (including unit-sphere attainment in
   `EuclideanSpace 𝕜 ι` over `[RCLike 𝕜]`), and invariance under congruence and reindexing.
4. **Full-rank SDC theorem**: characterization via simultaneous similarity diagonalization of
   `{(linearPencil M v₀)⁻¹ * M j}` and via individual diagonalizability plus commutativity.
5. **Block-zero padding and rank-deficient SDC reduction**: `PaperLib.Matrix.padZeroBlock`,
   common-kernel dimension and block-diagonal characterization over infinite fields, nonsingularity
   of the reduced pencil block, and block-zero SDC descent.
6. **Concrete witnesses**: a positive rational `2 × 2` SDC pair and a real symmetric `2 × 2` pair
   that is SDC over `ℂ` but not over `ℝ`.

## Main declarations

- `PaperLib.Matrix.exists_isUnit_det_transpose_mul_mul_eq_diagonal`
- `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_def`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_iff`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_exists_isUnit_det`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence.isSymm`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_diagonal`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_of_forall_isDiag`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence.congr`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_congr_iff`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence.comp`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_of_subsingleton`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence.map`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_submatrix_equiv_iff`
- `PaperLib.Matrix.linearPencil`, `PaperLib.Matrix.maxPencilRank`,
  `PaperLib.Matrix.exists_rank_linearPencil_eq_maxPencilRank`,
  `PaperLib.Matrix.exists_unit_euclideanSpace_rank_linearPencil_eq_maxPencilRank`
- `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_isUnit_det`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_rank_eq`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_isUnit_det`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_rank_eq`
- `PaperLib.Matrix.padZeroBlock`, `PaperLib.Matrix.maxPencilRank_eq_of_sdc_of_iInf_ker_eq_bot`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_ker_and_padZeroBlock`,
  `PaperLib.Matrix.isUnit_det_linearPencil_of_padZeroBlock`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_padZeroBlock_iff`
- `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_fin_two_rat`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizableByCongruence_complex_not_real_fin_two`

## References

* Miguel D. Bustamante, Pauline Mellon, M. Victoria Velasco, *Determining when an algebra is an
  evolution algebra*, arXiv:2102.04493 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Single symmetric matrix congruence diagonalization -/

section SingleSymmetric

/-- Over any field `K` with `Invertible (2 : K)`, every symmetric matrix `A : Matrix n n K` is
congruent to a diagonal matrix. -/
theorem exists_isUnit_det_transpose_mul_mul_eq_diagonal {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [Invertible (2 : K)] {A : Matrix n n K} (hA : A.IsSymm) :
    ∃ (P : (Matrix n n K)ˣ) (d : n → K),
      (P : Matrix n n K)ᵀ * A * (P : Matrix n n K) = Matrix.diagonal d := by
  let B : LinearMap.BilinForm K (n → K) := Matrix.toBilin' A
  have hB : LinearMap.IsSymm B := ⟨fun x y ↦ by
    change Matrix.toBilin' A x y = Matrix.toBilin' A y x
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec, dotProduct_comm,
      ← mulVec_transpose, hA.eq, dotProduct_mulVec]⟩
  obtain ⟨v, hv⟩ := B.exists_orthogonal_basis hB
  let e : n ≃ Fin (Module.finrank K (n → K)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_pi])
  let b : Module.Basis n K (n → K) := v.reindex e.symm
  let e₀ : Module.Basis n K (n → K) := Pi.basisFun K n
  let M : Matrix n n K := e₀.toMatrix b
  let P : (Matrix n n K)ˣ :=
    ⟨M, b.toMatrix e₀, e₀.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e₀⟩
  refine ⟨P, fun i ↦ B (b i) (b i), ?_⟩
  ext i j
  have hentry : ((P : Matrix n n K)ᵀ * A * (P : Matrix n n K)) i j = B (b i) (b j) := by
    rw [Matrix.toBilin'_apply']
    simp only [P, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, M, e₀,
      Module.Basis.toMatrix_apply, Pi.basisFun_repr, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hentry]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [diagonal_apply_ne _ hij]
    have hbi : b i = v (e i) := by simp [b]
    have hbj : b j = v (e j) := by simp [b]
    rw [hbi, hbj]
    exact hv (fun h ↦ hij (e.injective h))

end SingleSymmetric

/-! ### Simultaneous diagonalization by congruence over commutative rings -/

section SDCCommRing

variable {ι n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- An indexed family `M : ι → Matrix n n R` of square matrices over a commutative ring `R` is
simultaneously diagonalizable by congruence (SDC) if there exist a single matrix unit
`P : (Matrix n n R)ˣ` and tuples `d : ι → n → R` such that
`Pᵀ * M j * P = Matrix.diagonal (d j)` for every `j : ι`. -/
def IsSimultaneouslyDiagonalizableByCongruence (M : ι → Matrix n n R) : Prop :=
  ∃ (P : (Matrix n n R)ˣ) (d : ι → n → R),
    ∀ j, (P : Matrix n n R)ᵀ * M j * (P : Matrix n n R) = Matrix.diagonal (d j)

/-- Definitional unfolding of `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence`. -/
theorem isSimultaneouslyDiagonalizableByCongruence_def (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizableByCongruence M =
      (∃ (P : (Matrix n n R)ˣ) (d : ι → n → R),
        ∀ j, (P : Matrix n n R)ᵀ * M j * (P : Matrix n n R) = Matrix.diagonal (d j)) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsSimultaneouslyDiagonalizableByCongruence`. -/
@[grind =]
theorem isSimultaneouslyDiagonalizableByCongruence_iff (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizableByCongruence M ↔
      ∃ (P : (Matrix n n R)ˣ) (d : ι → n → R),
        ∀ j, (P : Matrix n n R)ᵀ * M j * (P : Matrix n n R) = Matrix.diagonal (d j) := by
  rfl

/-- Over a commutative ring `R`, `M : ι → Matrix n n R` is simultaneously diagonalizable by
congruence if and only if there exist `P : Matrix n n R` with `IsUnit P.det` and `d : ι → n → R`
satisfying `Pᵀ * M j * P = Matrix.diagonal (d j)` for all `j : ι`. -/
theorem isSimultaneouslyDiagonalizableByCongruence_iff_exists_isUnit_det
    (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizableByCongruence M ↔
      ∃ (P : Matrix n n R) (d : ι → n → R),
        IsUnit P.det ∧ ∀ j, Pᵀ * M j * P = Matrix.diagonal (d j) := by
  rw [isSimultaneouslyDiagonalizableByCongruence_iff]
  constructor
  · rintro ⟨P, d, hP⟩
    exact ⟨(P : Matrix n n R), d, (isUnit_iff_isUnit_det _).mp P.isUnit, hP⟩
  · rintro ⟨P, d, hdet, hP⟩
    obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det P).mpr hdet
    exact ⟨u, d, hP⟩

/-- Every matrix in a family that is simultaneously diagonalizable by congruence is symmetric. -/
theorem IsSimultaneouslyDiagonalizableByCongruence.isSymm {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizableByCongruence M) (j : ι) :
    (M j).IsSymm := by
  obtain ⟨P, d, hP⟩ := hM
  have hmulT : (↑P⁻¹ : Matrix n n R)ᵀ * (P : Matrix n n R)ᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  have hrec : M j = (↑P⁻¹ : Matrix n n R)ᵀ * Matrix.diagonal (d j) * (↑P⁻¹ : Matrix n n R) := by
    calc
      M j = ((↑P⁻¹ : Matrix n n R)ᵀ * (P : Matrix n n R)ᵀ) * M j *
          ((P : Matrix n n R) * (↑P⁻¹ : Matrix n n R)) := by
        rw [hmulT, Units.mul_inv, one_mul, mul_one]
      _ = (↑P⁻¹ : Matrix n n R)ᵀ * ((P : Matrix n n R)ᵀ * M j * (P : Matrix n n R)) *
          (↑P⁻¹ : Matrix n n R) := by simp only [Matrix.mul_assoc]
      _ = (↑P⁻¹ : Matrix n n R)ᵀ * Matrix.diagonal (d j) * (↑P⁻¹ : Matrix n n R) := by rw [hP j]
  rw [IsSymm, hrec, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- Every family of diagonal matrices is simultaneously diagonalizable by congruence. -/
theorem isSimultaneouslyDiagonalizableByCongruence_diagonal (d : ι → n → R) :
    IsSimultaneouslyDiagonalizableByCongruence (fun j ↦ Matrix.diagonal (d j)) :=
  ⟨1, d, fun _ ↦ by simp⟩

/-- Every family of matrices satisfying `IsDiag` is simultaneously diagonalizable by congruence. -/
theorem isSimultaneouslyDiagonalizableByCongruence_of_forall_isDiag {M : ι → Matrix n n R}
    (h : ∀ j, (M j).IsDiag) :
    IsSimultaneouslyDiagonalizableByCongruence M :=
  ⟨1, fun j ↦ (M j).diag, fun j ↦ by simpa using (h j).diagonal_diag.symm⟩

/-- Simultaneous congruence by a matrix unit `Q : (Matrix n n R)ˣ` preserves simultaneous
diagonalizability by congruence. -/
theorem IsSimultaneouslyDiagonalizableByCongruence.congr {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizableByCongruence M) (Q : (Matrix n n R)ˣ) :
    IsSimultaneouslyDiagonalizableByCongruence
      (fun j ↦ (Q : Matrix n n R)ᵀ * M j * (Q : Matrix n n R)) := by
  obtain ⟨P, d, hP⟩ := hM
  refine ⟨Q⁻¹ * P, d, fun j ↦ ?_⟩
  have hT : (↑(Q⁻¹ * P) : Matrix n n R)ᵀ * (Q : Matrix n n R)ᵀ = (P : Matrix n n R)ᵀ := by
    rw [Units.val_mul, transpose_mul, Matrix.mul_assoc, ← transpose_mul, Units.mul_inv,
      transpose_one, mul_one]
  calc
    (↑(Q⁻¹ * P) : Matrix n n R)ᵀ * ((Q : Matrix n n R)ᵀ * M j * (Q : Matrix n n R)) *
        (↑(Q⁻¹ * P) : Matrix n n R) =
      ((↑(Q⁻¹ * P) : Matrix n n R)ᵀ * (Q : Matrix n n R)ᵀ) * M j *
        ((Q : Matrix n n R) * (↑Q⁻¹ : Matrix n n R)) * (P : Matrix n n R) := by
      rw [Units.val_mul]; simp only [Matrix.mul_assoc]
    _ = (P : Matrix n n R)ᵀ * M j * (P : Matrix n n R) := by rw [hT, Units.mul_inv, mul_one]
    _ = Matrix.diagonal (d j) := hP j

/-- Simultaneous congruence by a matrix unit `Q : (Matrix n n R)ˣ` preserves and reflects
simultaneous diagonalizability by congruence. -/
theorem isSimultaneouslyDiagonalizableByCongruence_congr_iff (M : ι → Matrix n n R)
    (Q : (Matrix n n R)ˣ) :
    IsSimultaneouslyDiagonalizableByCongruence
        (fun j ↦ (Q : Matrix n n R)ᵀ * M j * (Q : Matrix n n R)) ↔
      IsSimultaneouslyDiagonalizableByCongruence M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr Q⟩
  have h' := h.congr Q⁻¹
  have hcancel : (fun j ↦ (↑Q⁻¹ : Matrix n n R)ᵀ *
      ((Q : Matrix n n R)ᵀ * M j * (Q : Matrix n n R)) * (↑Q⁻¹ : Matrix n n R)) = M := by
    funext j
    have hT : (↑Q⁻¹ : Matrix n n R)ᵀ * (Q : Matrix n n R)ᵀ = 1 := by
      rw [← transpose_mul, Units.mul_inv, transpose_one]
    calc
      (↑Q⁻¹ : Matrix n n R)ᵀ * ((Q : Matrix n n R)ᵀ * M j * (Q : Matrix n n R)) *
          (↑Q⁻¹ : Matrix n n R) =
        ((↑Q⁻¹ : Matrix n n R)ᵀ * (Q : Matrix n n R)ᵀ) * M j *
          ((Q : Matrix n n R) * (↑Q⁻¹ : Matrix n n R)) := by simp only [Matrix.mul_assoc]
      _ = M j := by rw [hT, Units.mul_inv, one_mul, mul_one]
  rwa [hcancel] at h'

/-- Reindexing an SDC family along any map `f : κ → ι` preserves SDC. -/
theorem IsSimultaneouslyDiagonalizableByCongruence.comp {κ : Type*} {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizableByCongruence M) (f : κ → ι) :
    IsSimultaneouslyDiagonalizableByCongruence (M ∘ f) := by
  obtain ⟨P, d, hP⟩ := hM
  exact ⟨P, d ∘ f, fun k ↦ hP (f k)⟩

/-- Every family of square matrices indexed by a subsingleton type `n` is simultaneously
diagonalizable by congruence. -/
theorem isSimultaneouslyDiagonalizableByCongruence_of_subsingleton [Subsingleton n]
    (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizableByCongruence M :=
  isSimultaneouslyDiagonalizableByCongruence_of_forall_isDiag fun j ↦
    Matrix.isDiag_of_subsingleton (M j)

/-- Applying a ring homomorphism `f : R →+* S` entrywise preserves simultaneous diagonalizability
by congruence. -/
theorem IsSimultaneouslyDiagonalizableByCongruence.map {S : Type*} [CommRing S]
    {M : ι → Matrix n n R} (hM : IsSimultaneouslyDiagonalizableByCongruence M) (f : R →+* S) :
    IsSimultaneouslyDiagonalizableByCongruence (fun j ↦ (M j).map f) := by
  obtain ⟨P, d, hP⟩ := hM
  let φ : Matrix n n R →+* Matrix n n S := f.mapMatrix
  refine ⟨Units.map φ.toMonoidHom P, fun j i ↦ f (d j i), fun j ↦ ?_⟩
  have hmul : (↑(Units.map φ.toMonoidHom P) : Matrix n n S)ᵀ * (M j).map f *
      (Units.map φ.toMonoidHom P : Matrix n n S) =
      φ ((P : Matrix n n R)ᵀ * M j * (P : Matrix n n R)) := by
    change φ (P : Matrix n n R)ᵀ * φ (M j) * φ (P : Matrix n n R) = _
    rw [map_mul, map_mul]
  rw [hmul, hP j]
  ext a b
  rcases eq_or_ne a b with rfl | hab <;> simp [φ, *]

end SDCCommRing

section SDCSubmatrixEquiv

variable {ι m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

private lemma sdc_submatrix_equiv {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizableByCongruence M) (e : m ≃ n) :
    IsSimultaneouslyDiagonalizableByCongruence (fun j ↦ (M j).submatrix e e) := by
  obtain ⟨P, d, hP⟩ := hM
  let φ : Matrix n n R ≃+* Matrix m m R := (reindexAlgEquiv R R e.symm).toRingEquiv
  refine ⟨Units.map φ.toMonoidHom P, fun j ↦ d j ∘ e, fun j ↦ ?_⟩
  have hmul : (↑(Units.map φ.toMonoidHom P) : Matrix m m R)ᵀ * (M j).submatrix e e *
      (Units.map φ.toMonoidHom P : Matrix m m R) =
      φ ((P : Matrix n n R)ᵀ * M j * (P : Matrix n n R)) := by
    change φ (P : Matrix n n R)ᵀ * (M j).submatrix e e * φ (P : Matrix n n R) = _
    rw [map_mul, map_mul]
    rfl
  rw [hmul, hP j]
  ext a b
  simp [φ, reindex_apply, submatrix_apply, diagonal_apply, e.injective.eq_iff]

/-- Simultaneously reindexing rows and columns of a family along an equivalence `e : m ≃ n`
preserves and reflects simultaneous diagonalizability by congruence. -/
theorem isSimultaneouslyDiagonalizableByCongruence_submatrix_equiv_iff
    (M : ι → Matrix n n R) (e : m ≃ n) :
    IsSimultaneouslyDiagonalizableByCongruence (fun j ↦ (M j).submatrix e e) ↔
      IsSimultaneouslyDiagonalizableByCongruence M :=
  ⟨fun h ↦ by simpa using sdc_submatrix_equiv h e.symm, fun h ↦ sdc_submatrix_equiv h e⟩

end SDCSubmatrixEquiv

/-! ### Linear pencils and maximum pencil rank -/

section LinearPencil

variable {ι n R : Type*} [Fintype ι] [CommSemiring R]

/-- The linear pencil `∑ j : ι, v j • M j` associated to a finite family of square matrices
`M : ι → Matrix n n R` and a coefficient vector `v : ι → R`. -/
def linearPencil (M : ι → Matrix n n R) (v : ι → R) : Matrix n n R :=
  ∑ j : ι, v j • M j

/-- Definitional unfolding of `PaperLib.Matrix.linearPencil`. -/
theorem linearPencil_def (M : ι → Matrix n n R) (v : ι → R) :
    linearPencil M v = ∑ j : ι, v j • M j := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.linearPencil`. -/
@[simp, grind =]
theorem linearPencil_apply (M : ι → Matrix n n R) (v : ι → R) (a b : n) :
    linearPencil M v a b = ∑ j : ι, v j * M j a b := by
  simp [linearPencil, Matrix.sum_apply]

/-- Scaling the coefficient vector scales the linear pencil. -/
theorem linearPencil_smul (M : ι → Matrix n n R) (c : R) (v : ι → R) :
    linearPencil M (c • v) = c • linearPencil M v := by
  simp [linearPencil, Finset.smul_sum, smul_smul]

/-- `PaperLib.Matrix.linearPencil` is additive in the coefficient vector. -/
theorem linearPencil_add (M : ι → Matrix n n R) (v w : ι → R) :
    linearPencil M (v + w) = linearPencil M v + linearPencil M w := by
  simp [linearPencil, add_smul, Finset.sum_add_distrib]

/-- Evaluating a linear pencil at the zero vector yields the zero matrix. -/
@[simp]
theorem linearPencil_zero (M : ι → Matrix n n R) :
    linearPencil M 0 = 0 := by
  simp [linearPencil]

/-- Any linear pencil of symmetric matrices is symmetric. -/
theorem linearPencil_isSymm {M : ι → Matrix n n R} (hM : ∀ j, (M j).IsSymm) (v : ι → R) :
    (linearPencil M v).IsSymm := by
  ext a b
  simp only [transpose_apply, linearPencil_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(hM j).apply]

/-- Congruence commutes with forming linear pencils. -/
theorem linearPencil_congr [Fintype n] (M : ι → Matrix n n R) (P : Matrix n n R) (v : ι → R) :
    Pᵀ * linearPencil M v * P = linearPencil (fun j ↦ Pᵀ * M j * P) v := by
  simp [linearPencil, Matrix.mul_sum, Matrix.sum_mul]

/-- Evaluating a linear pencil at a standard basis vector recovers the corresponding matrix. -/
@[simp]
theorem linearPencil_single [DecidableEq ι] (M : ι → Matrix n n R) (i : ι) :
    linearPencil M (Pi.single i 1) = M i := by
  simp [linearPencil]

end LinearPencil

section MaxPencilRank

private lemma rank_le_fintype_card {n K : Type*} [Fintype n] [Field K] (A : Matrix n n K) :
    A.rank ≤ Fintype.card n :=
  Matrix.rank_le_card_width A

private lemma isUnit_det_iff_ker_eq_bot {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    IsUnit A.det ↔ LinearMap.ker A.mulVecLin = ⊥ := by
  rw [← isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨u, rfl⟩
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    have h := congrArg ((↑u⁻¹ : Matrix n n K) *ᵥ ·) hx
    simpa [mulVec_mulVec] using h
  · intro hker
    have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective A.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let e : (n → K) ≃ₗ[K] (n → K) := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩
    let B : Matrix n n K := LinearMap.toMatrix' e.symm.toLinearMap
    refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
    · apply Matrix.mulVecLin_injective
      rw [mulVecLin_mul, mulVecLin_one, LinearMap.mulVecLin_toMatrix']
      exact LinearMap.ext fun x ↦ e.apply_symm_apply x
    · apply Matrix.mulVecLin_injective
      rw [mulVecLin_mul, mulVecLin_one, LinearMap.mulVecLin_toMatrix']
      exact LinearMap.ext fun x ↦ e.symm_apply_apply x

private lemma rank_eq_card_iff_isUnit_det {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    A.rank = Fintype.card n ↔ IsUnit A.det := by
  rw [isUnit_det_iff_ker_eq_bot, ← Matrix.finrank_range_mulVecLin]
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi] at h
  exact ⟨fun hr ↦ Submodule.finrank_eq_zero.mp (by omega),
    fun hk ↦ by rw [hk, finrank_bot, add_zero] at h; exact h⟩

private lemma rank_congr_unit {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (P : (Matrix n n K)ˣ) :
    ((P : Matrix n n K)ᵀ * A * (P : Matrix n n K)).rank = A.rank := by
  let P_lin : (n → K) ≃ₗ[K] (n → K) :=
    LinearEquiv.ofLinearMap (P : Matrix n n K).mulVecLin (↑P⁻¹ : Matrix n n K).mulVecLin
      (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one])
      (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
  let PT_lin : (n → K) ≃ₗ[K] (n → K) :=
    LinearEquiv.ofLinearMap (P : Matrix n n K)ᵀ.mulVecLin (↑P⁻¹ : Matrix n n K)ᵀ.mulVecLin
      (by rw [← mulVecLin_mul, ← transpose_mul, Units.inv_mul, transpose_one, mulVecLin_one])
      (by rw [← mulVecLin_mul, ← transpose_mul, Units.mul_inv, transpose_one, mulVecLin_one])
  have hcomp : ((P : Matrix n n K)ᵀ * A * (P : Matrix n n K)).mulVecLin =
      (PT_lin.toLinearMap ∘ₗ A.mulVecLin) ∘ₗ P_lin.toLinearMap := by
    rw [mulVecLin_mul, mulVecLin_mul]
    rfl
  rw [← Matrix.finrank_range_mulVecLin, hcomp, LinearMap.range_comp_of_range_eq_top _ P_lin.range,
    LinearMap.range_comp, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]

private lemma rank_submatrix_equiv {m n K : Type*} [Field K]
    (A : Matrix n n K) (e : m ≃ n) :
    (A.submatrix e e).rank = A.rank :=
  Matrix.rank_submatrix A e e

variable {ι n K : Type*} [Fintype ι] [Field K]

/-- The maximum rank attained among all linear combinations `linearPencil M v` of a finite family
`M : ι → Matrix n n K`. -/
noncomputable def maxPencilRank (M : ι → Matrix n n K) : ℕ :=
  sSup (Set.range fun v : ι → K ↦ (linearPencil M v).rank)

/-- Definitional unfolding of `PaperLib.Matrix.maxPencilRank`. -/
theorem maxPencilRank_def (M : ι → Matrix n n K) :
    maxPencilRank M = sSup (Set.range fun v : ι → K ↦ (linearPencil M v).rank) := by rfl

private lemma bddAbove_range_rank_linearPencil [Finite n] (M : ι → Matrix n n K) :
    BddAbove (Set.range fun v : ι → K ↦ (linearPencil M v).rank) := by
  have := Fintype.ofFinite n
  exact ⟨Fintype.card n, by rintro _ ⟨v, rfl⟩; exact rank_le_fintype_card _⟩

/-- The rank of any linear pencil is bounded above by `maxPencilRank M`. -/
theorem rank_linearPencil_le_maxPencilRank [Finite n] (M : ι → Matrix n n K) (v : ι → K) :
    (linearPencil M v).rank ≤ maxPencilRank M :=
  le_csSup (bddAbove_range_rank_linearPencil M) ⟨v, rfl⟩

/-- The maximum pencil rank of a family of `n × n` matrices is at most `Fintype.card n`. -/
theorem maxPencilRank_le_card [Fintype n] (M : ι → Matrix n n K) :
    maxPencilRank M ≤ Fintype.card n :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact rank_le_fintype_card _)

/-- Specialization of `maxPencilRank_le_card` to `Fin m`. -/
theorem maxPencilRank_le_card_fin {m : ℕ} (M : ι → Matrix (Fin m) (Fin m) K) :
    maxPencilRank M ≤ m := by
  simpa using maxPencilRank_le_card M

/-- The maximum pencil rank is attained by some coefficient vector `v : ι → K`. -/
theorem exists_rank_linearPencil_eq_maxPencilRank [Finite n] (M : ι → Matrix n n K) :
    ∃ v : ι → K, (linearPencil M v).rank = maxPencilRank M :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_rank_linearPencil M)

/-- Characterization of `maxPencilRank M` by an upper bound and an attaining vector. -/
theorem maxPencilRank_eq_of_le_of_exists [Finite n] {M : ι → Matrix n n K} {r : ℕ}
    (hle : ∀ v, (linearPencil M v).rank ≤ r) (hex : ∃ v, (linearPencil M v).rank = r) :
    maxPencilRank M = r := by
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact hle v)
  · obtain ⟨v, rfl⟩ := hex
    exact rank_linearPencil_le_maxPencilRank M v

/-- Simultaneous congruence by a matrix unit preserves `maxPencilRank`. -/
theorem maxPencilRank_congr [Fintype n] [DecidableEq n] (M : ι → Matrix n n K)
    (P : (Matrix n n K)ˣ) :
    maxPencilRank (fun j ↦ (P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)) = maxPencilRank M := by
  have hrange : (Set.range fun v : ι → K ↦
      (linearPencil (fun j ↦ (P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)) v).rank) =
      Set.range fun v : ι → K ↦ (linearPencil M v).rank := by
    ext r
    simp only [Set.mem_range, ← linearPencil_congr, rank_congr_unit]
  rw [maxPencilRank_def, maxPencilRank_def, hrange]

/-- Simultaneous row-and-column reindexing preserves `maxPencilRank`. -/
theorem maxPencilRank_submatrix_equiv {m : Type*}
    (M : ι → Matrix n n K) (e : m ≃ n) :
    maxPencilRank (fun j ↦ (M j).submatrix e e) = maxPencilRank M := by
  have hsub : ∀ v, linearPencil (fun j ↦ (M j).submatrix e e) v =
      (linearPencil M v).submatrix e e := fun v ↦ by ext a b; simp [linearPencil_apply]
  have hrange : (Set.range fun v : ι → K ↦
      (linearPencil (fun j ↦ (M j).submatrix e e) v).rank) =
      Set.range fun v : ι → K ↦ (linearPencil M v).rank := by
    ext r
    simp only [Set.mem_range, hsub, rank_submatrix_equiv]
  rw [maxPencilRank_def, maxPencilRank_def, hrange]

/-- Scaling the coefficient vector by a nonzero scalar preserves the rank of a linear pencil. -/
theorem rank_linearPencil_smul [Finite n] (M : ι → Matrix n n K) {c : K} (hc : c ≠ 0) (v : ι → K) :
    (linearPencil M (c • v)).rank = (linearPencil M v).rank := by
  have := Fintype.ofFinite n
  rw [linearPencil_smul, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  have hrange : LinearMap.range (c • linearPencil M v).mulVecLin =
      LinearMap.range (linearPencil M v).mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, by simp⟩
    · rintro ⟨x, rfl⟩
      refine ⟨c⁻¹ • x, ?_⟩
      change (c • linearPencil M v) *ᵥ (c⁻¹ • x) = linearPencil M v *ᵥ x
      rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hrange]

/-- Over `ℝ` or `ℂ` (more generally any `[RCLike 𝕜]`), for a nonempty finite index set `ι`, the
maximum pencil rank is attained on the unit sphere of `EuclideanSpace 𝕜 ι`. -/
theorem exists_unit_euclideanSpace_rank_linearPencil_eq_maxPencilRank [Finite n]
    {𝕜 : Type*} [RCLike 𝕜] [Nonempty ι] (M : ι → Matrix n n 𝕜) :
    ∃ v : EuclideanSpace 𝕜 ι, ‖v‖ = 1 ∧ (linearPencil M v.ofLp).rank = maxPencilRank M := by
  classical
  obtain ⟨u, hu⟩ := exists_rank_linearPencil_eq_maxPencilRank M
  let uE : EuclideanSpace 𝕜 ι := (WithLp.equiv 2 (ι → 𝕜)).symm u
  by_cases h0 : uE = 0
  · have hu0 : u = 0 := by simpa [uE] using congrArg (WithLp.equiv 2 (ι → 𝕜)) h0
    have hmax0 : maxPencilRank M = 0 := by
      rw [← hu, hu0, linearPencil_zero, Matrix.rank_zero]
    refine ⟨EuclideanSpace.single (Classical.arbitrary ι) (1 : 𝕜), by simp, ?_⟩
    rw [hmax0]
    exact Nat.le_zero.mp (hmax0 ▸ rank_linearPencil_le_maxPencilRank M _)
  · have hnorm_ne : ‖uE‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    let c : 𝕜 := ((‖uE‖ : ℝ) : 𝕜)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (by simpa using hnorm_ne)
    refine ⟨c • uE, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg uE),
        inv_mul_cancel₀ hnorm_ne]
    · change (linearPencil M (c • u)).rank = maxPencilRank M
      rw [rank_linearPencil_smul M hc u, hu]

end MaxPencilRank

/-! ### Full-rank simultaneous diagonalization by congruence -/

section FullRankSDC

variable {ι n K : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [Field K] [Invertible (2 : K)]

/-- **Full-rank SDC characterization** (Bustamante–Mellon–Velasco, Theorem 7): if a finite family
`M : ι → Matrix n n K` of symmetric matrices over a field `K` with `Invertible (2 : K)` admits a
nonsingular linear pencil `M₀ = linearPencil M v₀`, then `M` is simultaneously diagonalizable by
congruence if and only if `{M₀⁻¹ * M j}` is simultaneously diagonalizable by similarity. -/
theorem isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_isUnit_det
    {M : ι → Matrix n n K} (hSymm : ∀ j, (M j).IsSymm) {v₀ : ι → K}
    (hdet : IsUnit (linearPencil M v₀).det) :
    IsSimultaneouslyDiagonalizableByCongruence M ↔
      IsSimultaneouslyDiagonalizable (fun j ↦ (linearPencil M v₀)⁻¹ * M j) := by
  classical
  set M₀ : Matrix n n K := linearPencil M v₀
  rw [isSimultaneouslyDiagonalizable_iff]
  constructor
  · rintro ⟨P, d, hP⟩
    set d₀ : n → K := fun a ↦ ∑ j : ι, v₀ j * d j a
    have hM₀P : (P : Matrix n n K)ᵀ * M₀ * (P : Matrix n n K) = Matrix.diagonal d₀ := by
      rw [linearPencil_congr]
      ext a b
      rcases eq_or_ne a b with rfl | hab <;> simp [d₀, linearPencil_apply, *]
    have hd₀_ne : ∀ a : n, d₀ a ≠ 0 := by
      have hdetD : IsUnit (Matrix.diagonal d₀).det := by
        rw [← hM₀P, det_mul, det_mul, det_transpose]
        have hPdet : IsUnit (P : Matrix n n K).det := (isUnit_iff_isUnit_det _).mp P.isUnit
        exact (hPdet.mul hdet).mul hPdet
      rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hdetD
      exact fun a ↦ hdetD a (Finset.mem_univ a)
    have hPinvT : (↑P⁻¹ : Matrix n n K)ᵀ * (P : Matrix n n K)ᵀ = 1 := by
      rw [← transpose_mul, Units.mul_inv, transpose_one]
    have hM₀_eq : M₀ = (↑P⁻¹ : Matrix n n K)ᵀ * Matrix.diagonal d₀ * (↑P⁻¹ : Matrix n n K) := by
      calc
        M₀ = ((↑P⁻¹ : Matrix n n K)ᵀ * (P : Matrix n n K)ᵀ) * M₀ *
            ((P : Matrix n n K) * (↑P⁻¹ : Matrix n n K)) := by
          rw [hPinvT, Units.mul_inv, one_mul, mul_one]
        _ = (↑P⁻¹ : Matrix n n K)ᵀ * ((P : Matrix n n K)ᵀ * M₀ * (P : Matrix n n K)) *
            (↑P⁻¹ : Matrix n n K) := by simp only [Matrix.mul_assoc]
        _ = (↑P⁻¹ : Matrix n n K)ᵀ * Matrix.diagonal d₀ * (↑P⁻¹ : Matrix n n K) := by rw [hM₀P]
    have hdd : Matrix.diagonal d₀ * Matrix.diagonal (fun a ↦ (d₀ a)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]
      ext a b
      rcases eq_or_ne a b with rfl | hab <;> simp [*]
    have hM₀_inv : M₀⁻¹ =
        (P : Matrix n n K) * Matrix.diagonal (fun a ↦ (d₀ a)⁻¹) * (P : Matrix n n K)ᵀ := by
      apply Matrix.inv_eq_right_inv
      rw [hM₀_eq]
      calc
        (↑P⁻¹ : Matrix n n K)ᵀ * Matrix.diagonal d₀ * (↑P⁻¹ : Matrix n n K) *
            ((P : Matrix n n K) * Matrix.diagonal (fun a ↦ (d₀ a)⁻¹) * (P : Matrix n n K)ᵀ) =
          (↑P⁻¹ : Matrix n n K)ᵀ * (Matrix.diagonal d₀ *
            (((↑P⁻¹ : Matrix n n K) * (P : Matrix n n K)) *
              Matrix.diagonal (fun a ↦ (d₀ a)⁻¹))) * (P : Matrix n n K)ᵀ := by
          simp only [Matrix.mul_assoc]
        _ = (↑P⁻¹ : Matrix n n K)ᵀ * (Matrix.diagonal d₀ * Matrix.diagonal (fun a ↦ (d₀ a)⁻¹)) *
            (P : Matrix n n K)ᵀ := by simp
        _ = 1 := by rw [hdd, mul_one, hPinvT]
    refine ⟨P, fun j a ↦ (d₀ a)⁻¹ * d j a, fun j ↦ ?_⟩
    calc
      (↑P⁻¹ : Matrix n n K) * (M₀⁻¹ * M j) * (P : Matrix n n K) =
          ((↑P⁻¹ : Matrix n n K) * (P : Matrix n n K)) * Matrix.diagonal (fun a ↦ (d₀ a)⁻¹) *
            ((P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)) := by
        rw [hM₀_inv]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a ↦ (d₀ a)⁻¹ * d j a) := by
        rw [Units.inv_mul, one_mul, hP j, diagonal_mul_diagonal]
  · rintro ⟨Q, d, hQ⟩
    let S₀ : Matrix n n K := (Q : Matrix n n K)ᵀ * M₀ * (Q : Matrix n n K)
    have hS₀_symm : S₀.IsSymm := by
      have hM₀_symm : M₀.IsSymm := linearPencil_isSymm hSymm v₀
      rw [IsSymm]
      simp only [S₀, transpose_mul, transpose_transpose, hM₀_symm.eq, Matrix.mul_assoc]
    have hQM : ∀ j, (Q : Matrix n n K)ᵀ * M j * (Q : Matrix n n K) =
        S₀ * Matrix.diagonal (d j) := fun j ↦ by
      have hM0M : M₀ * (M₀⁻¹ * M j) = M j := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M₀ hdet, one_mul]
      calc
        (Q : Matrix n n K)ᵀ * M j * (Q : Matrix n n K) =
            (Q : Matrix n n K)ᵀ * M₀ * ((Q : Matrix n n K) * (↑Q⁻¹ : Matrix n n K)) *
              (M₀⁻¹ * M j) * (Q : Matrix n n K) := by
          rw [Units.mul_inv, mul_one]; simp only [Matrix.mul_assoc, hM0M]
        _ = S₀ * Matrix.diagonal (d j) := by
          simp only [S₀, Matrix.mul_assoc, ← hQ j]
    let F : Finset (ι → K) := Finset.univ.image (fun a j ↦ d j a)
    let f : n → F := fun a ↦ ⟨fun j ↦ d j a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hS₀_zero : ∀ a b : n, f a ≠ f b → S₀ a b = 0 := by
      intro a b hne
      have hex : ∃ j : ι, d j a ≠ d j b := by
        by_contra hall; push Not at hall
        exact hne (Subtype.ext (funext hall))
      obtain ⟨j, hj⟩ := hex
      have hsym : (S₀ * Matrix.diagonal (d j)).IsSymm := by
        rw [← hQM j, IsSymm]
        simp only [transpose_mul, transpose_transpose, (hSymm j).eq, Matrix.mul_assoc]
      have hcomm : S₀ * Matrix.diagonal (d j) = Matrix.diagonal (d j) * S₀ := by
        rw [← hsym.eq, transpose_mul, diagonal_transpose, hS₀_symm.eq]
      have hent := congrFun (congrFun hcomm a) b
      simp only [mul_diagonal, diagonal_mul] at hent
      exact (mul_eq_zero.mp (by linear_combination -hent)).resolve_left (sub_ne_zero.mpr hj)
    let e : (Σ c : F, {a : n // f a = c}) ≃ n := Equiv.sigmaFiberEquiv f
    have hS₀_blk : S₀.submatrix e e =
        Matrix.blockDiagonal' (fun c : F ↦ S₀.submatrix (Subtype.val : {a : n // f a = c} → n)
          Subtype.val) := by
      ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
      by_cases hc : c₁ = c₂
      · subst hc; simp [e, blockDiagonal'_apply_eq]
      · rw [blockDiagonal'_apply_ne _ _ _ hc]
        exact hS₀_zero x₁.val x₂.val (by rw [x₁.property, x₂.property]; exact hc)
    have hfiber : ∀ c : F,
        ∃ (Rc : (Matrix {a : n // f a = c} {a : n // f a = c} K)ˣ)
          (δc : {a : n // f a = c} → K),
          (Rc : Matrix _ _ K)ᵀ * S₀.submatrix Subtype.val Subtype.val * (Rc : Matrix _ _ K) =
            Matrix.diagonal δc := fun c ↦
      exists_isUnit_det_transpose_mul_mul_eq_diagonal (by ext x y; exact hS₀_symm.apply x.val y.val)
    choose Rf δf hRf using hfiber
    let Rfn : ∀ c : F, Matrix {a : n // f a = c} {a : n // f a = c} K :=
      fun c ↦ (Rf c : Matrix _ _ K)
    let Runit : (∀ c : F, Matrix {a : n // f a = c} {a : n // f a = c} K)ˣ :=
      ⟨Rfn, fun c ↦ (↑(Rf c)⁻¹ : Matrix _ _ K),
        funext fun c ↦ Units.mul_inv (Rf c), funext fun c ↦ Units.inv_mul (Rf c)⟩
    let Rblk : (Matrix (Σ c : F, {a : n // f a = c}) (Σ c : F, {a : n // f a = c}) K)ˣ :=
      Units.map (blockDiagonal'RingHom (fun c : F ↦ {a : n // f a = c}) K).toMonoidHom Runit
    let φ : Matrix (Σ c : F, {a : n // f a = c}) (Σ c : F, {a : n // f a = c}) K ≃+*
        Matrix n n K := (reindexAlgEquiv K K e).toRingEquiv
    let R : (Matrix n n K)ˣ := Units.map φ.toMonoidHom Rblk
    have hRS₀R : (R : Matrix n n K)ᵀ * S₀ * (R : Matrix n n K) =
        Matrix.diagonal (fun a ↦ δf (f a) ⟨a, rfl⟩) := by
      have hT : (R : Matrix n n K)ᵀ = φ (Rblk : Matrix _ _ K)ᵀ := rfl
      have hS₀_eq : S₀ = φ (S₀.submatrix e e) := by ext a b; simp [φ, reindex_apply]
      rw [hT, hS₀_eq]
      change φ (Rblk : Matrix _ _ K)ᵀ * φ (S₀.submatrix e e) * φ (Rblk : Matrix _ _ K) = _
      rw [← map_mul, ← map_mul, hS₀_blk]
      have hblk_mul : (Rblk : Matrix _ _ K)ᵀ *
          Matrix.blockDiagonal' (fun c : F ↦ S₀.submatrix Subtype.val Subtype.val) *
          (Rblk : Matrix _ _ K) = Matrix.diagonal (fun x : Σ c : F, {a : n // f a = c} ↦
            δf x.1 x.2) := by
        change (blockDiagonal' Rfn)ᵀ *
            blockDiagonal' (fun c ↦ S₀.submatrix Subtype.val Subtype.val) *
            blockDiagonal' Rfn = _
        rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul,
          ← blockDiagonal'_diagonal]
        exact congrArg blockDiagonal' (funext hRf)
      rw [hblk_mul]
      ext a b
      rcases eq_or_ne a b with rfl | hab
      · simp only [φ, AlgEquiv.coe_toRingEquiv, coe_reindexAlgEquiv, reindex_apply,
          submatrix_apply, diagonal_apply_eq]
        rfl
      · simp [φ, reindex_apply, diagonal_apply_ne _ hab, e.symm.injective.ne hab]
    have hRcomm : ∀ j, Matrix.diagonal (d j) * (R : Matrix n n K) =
        (R : Matrix n n K) * Matrix.diagonal (d j) := by
      intro j
      have hd_blk : (blockDiagonal' fun c : F ↦ Matrix.scalar {a : n // f a = c} (c.val j)) =
          Matrix.diagonal (fun x : Σ c : F, {a : n // f a = c} ↦ x.1.val j) := by
        rw [← blockDiagonal'_diagonal (fun (c : F) (_ : {a : n // f a = c}) ↦ c.val j)]
        rfl
      have hd_eq : Matrix.diagonal (d j) =
          φ (blockDiagonal' fun c : F ↦ Matrix.scalar {a : n // f a = c} (c.val j)) := by
        rw [hd_blk]
        ext a b
        rcases eq_or_ne a b with rfl | hab
        · simp only [φ, AlgEquiv.coe_toRingEquiv, coe_reindexAlgEquiv, reindex_apply,
            submatrix_apply, diagonal_apply_eq]
          rfl
        · simp [φ, reindex_apply, diagonal_apply_ne _ hab, e.symm.injective.ne hab]
      rw [hd_eq]
      change φ _ * φ (Rblk : Matrix _ _ K) = φ (Rblk : Matrix _ _ K) * φ _
      rw [← map_mul, ← map_mul]
      congr 1
      change blockDiagonal' (fun c : F ↦ Matrix.scalar _ (c.val j)) * blockDiagonal' Rfn =
        blockDiagonal' Rfn * blockDiagonal' (fun c : F ↦ Matrix.scalar _ (c.val j))
      rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
      refine congrArg blockDiagonal' (funext fun c ↦ ?_)
      ext x y
      simp [scalar_apply, diagonal_mul, mul_diagonal, mul_comm]
    refine ⟨Q * R, fun j a ↦ δf (f a) ⟨a, rfl⟩ * d j a, fun j ↦ ?_⟩
    calc
      (↑(Q * R) : Matrix n n K)ᵀ * M j * (↑(Q * R) : Matrix n n K) =
          (R : Matrix n n K)ᵀ * ((Q : Matrix n n K)ᵀ * M j * (Q : Matrix n n K)) *
            (R : Matrix n n K) := by rw [Units.val_mul, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (R : Matrix n n K)ᵀ * S₀ * (Matrix.diagonal (d j) * (R : Matrix n n K)) := by
        rw [hQM j]; simp only [Matrix.mul_assoc]
      _ = ((R : Matrix n n K)ᵀ * S₀ * (R : Matrix n n K)) * Matrix.diagonal (d j) := by
        rw [hRcomm j]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a ↦ δf (f a) ⟨a, rfl⟩ * d j a) := by
        rw [hRS₀R, diagonal_mul_diagonal]

/-- Rank-formulation of the full-rank SDC characterization. -/
theorem isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_rank_eq
    {M : ι → Matrix n n K} (hSymm : ∀ j, (M j).IsSymm) {v₀ : ι → K}
    (hrank : (linearPencil M v₀).rank = Fintype.card n) :
    IsSimultaneouslyDiagonalizableByCongruence M ↔
      IsSimultaneouslyDiagonalizable (fun j ↦ (linearPencil M v₀)⁻¹ * M j) :=
  isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_isUnit_det hSymm
    ((rank_eq_card_iff_isUnit_det _).mp hrank)

/-- Full-rank SDC criterion combining Bustamante–Mellon–Velasco Theorem 7 with the Horn–Johnson
simultaneous diagonalization theorem. -/
theorem isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_isUnit_det
    {M : ι → Matrix n n K} (hSymm : ∀ j, (M j).IsSymm) {v₀ : ι → K}
    (hdet : IsUnit (linearPencil M v₀).det) :
    IsSimultaneouslyDiagonalizableByCongruence M ↔
      (∀ j, IsDiagonalizable ((linearPencil M v₀)⁻¹ * M j)) ∧
        ∀ i j, ((linearPencil M v₀)⁻¹ * M i) * ((linearPencil M v₀)⁻¹ * M j) =
          ((linearPencil M v₀)⁻¹ * M j) * ((linearPencil M v₀)⁻¹ * M i) := by
  rw [isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_isUnit_det hSymm hdet,
    isSimultaneouslyDiagonalizable_iff_forall_isDiagonalizable_and_commute]

/-- Rank-formulation of the full-rank SDC diagonalizability-and-commutativity criterion. -/
theorem isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_rank_eq
    {M : ι → Matrix n n K} (hSymm : ∀ j, (M j).IsSymm) {v₀ : ι → K}
    (hrank : (linearPencil M v₀).rank = Fintype.card n) :
    IsSimultaneouslyDiagonalizableByCongruence M ↔
      (∀ j, IsDiagonalizable ((linearPencil M v₀)⁻¹ * M j)) ∧
        ∀ i j, ((linearPencil M v₀)⁻¹ * M i) * ((linearPencil M v₀)⁻¹ * M j) =
          ((linearPencil M v₀)⁻¹ * M j) * ((linearPencil M v₀)⁻¹ * M i) :=
  isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_isUnit_det hSymm
    ((rank_eq_card_iff_isUnit_det _).mp hrank)

end FullRankSDC

/-! ### Block-zero padding and rank-deficient SDC reduction -/

section PadZeroBlock

/-- Embed a square matrix `A : Matrix (Fin r) (Fin r) R` into the top-left `r × r` block of a
square matrix of size `n` (`r ≤ n`), padding the remaining entries with zeros. -/
def padZeroBlock {r n : ℕ} {R : Type*} [Zero R] (h : r ≤ n)
    (A : Matrix (Fin r) (Fin r) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))
    (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin (n - r)) (Fin (n - r)) R))

/-- Definitional unfolding of `PaperLib.Matrix.padZeroBlock`. -/
theorem padZeroBlock_def {r n : ℕ} {R : Type*} [Zero R] (h : r ≤ n)
    (A : Matrix (Fin r) (Fin r) R) :
    padZeroBlock h A =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))
        (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin (n - r)) (Fin (n - r)) R)) := by rfl

private lemma padZeroBlock_equiv_symm_of_lt {r n : ℕ} (h : r ≤ n) (i : Fin n) (hi : i.val < r) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))).symm i = Sum.inl ⟨i.val, hi⟩ := by
  apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))).injective
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_left]
  exact Fin.ext rfl

private lemma padZeroBlock_equiv_symm_of_not_lt {r n : ℕ} (h : r ≤ n) (i : Fin n)
    (hi : ¬i.val < r) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))).symm i =
      Sum.inr ⟨i.val - r, by omega⟩ := by
  apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))).injective
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_right]
  exact Fin.ext (by simp; omega)

/-- Entrywise evaluation of `PaperLib.Matrix.padZeroBlock`. -/
@[simp, grind =]
theorem padZeroBlock_apply {r n : ℕ} {R : Type*} [Zero R] (h : r ≤ n)
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin n) :
    padZeroBlock h A i j =
      if hi : i.val < r then if hj : j.val < r then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := by
  simp only [padZeroBlock, reindex_apply, submatrix_apply]
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceDIte, padZeroBlock_equiv_symm_of_lt h i hi]
    by_cases hj : j.val < r
    · simp only [hj, ↓reduceDIte, padZeroBlock_equiv_symm_of_lt h j hj]; rfl
    · simp only [hj, ↓reduceDIte, padZeroBlock_equiv_symm_of_not_lt h j hj]; rfl
  · simp only [hi, ↓reduceDIte, padZeroBlock_equiv_symm_of_not_lt h i hi]
    by_cases hj : j.val < r
    · rw [padZeroBlock_equiv_symm_of_lt h j hj]; rfl
    · rw [padZeroBlock_equiv_symm_of_not_lt h j hj]; rfl

/-- `padZeroBlock h A` is diagonal if and only if `A` is diagonal. -/
theorem padZeroBlock_isDiag_iff {r n : ℕ} {R : Type*} [Zero R] (h : r ≤ n)
    (A : Matrix (Fin r) (Fin r) R) :
    (padZeroBlock h A).IsDiag ↔ A.IsDiag := by
  constructor
  · intro hpad a b hab
    have hne : (Fin.castLE h a : Fin n) ≠ Fin.castLE h b := fun heq ↦
      hab (Fin.ext (by simpa using congrArg Fin.val heq))
    simpa [padZeroBlock_apply, a.isLt, b.isLt] using hpad hne
  · intro hA i j hij
    rw [padZeroBlock_apply]
    split_ifs with hi hj
    · exact hA (fun heq ↦ hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    · rfl
    · rfl

/-- `PaperLib.Matrix.padZeroBlock` commutes with forming linear pencils. -/
theorem linearPencil_padZeroBlock {ι R : Type*} [Fintype ι] [CommSemiring R] {r n : ℕ}
    (h : r ≤ n) (D : ι → Matrix (Fin r) (Fin r) R) (v : ι → R) :
    linearPencil (fun j ↦ padZeroBlock h (D j)) v = padZeroBlock h (linearPencil D v) := by
  ext i j
  simp only [linearPencil_apply, padZeroBlock_apply]
  split_ifs with hi hj <;> simp

/-- Over a field `K`, padding a square matrix with zero rows and columns preserves its rank. -/
theorem rank_padZeroBlock {K : Type*} [Field K] {r n : ℕ} (h : r ≤ n)
    (A : Matrix (Fin r) (Fin r) K) :
    (padZeroBlock h A).rank = A.rank := by
  rw [padZeroBlock_def, reindex_apply, rank_submatrix_equiv]
  let ιMap : (Fin r → K) →ₗ[K] (Fin r ⊕ Fin (n - r) → K) :=
    { toFun := fun x ↦ Sum.elim x 0
      map_add' := fun _ _ ↦ by ext (a | b) <;> simp
      map_smul' := fun _ _ ↦ by ext (a | b) <;> simp }
  have hι_inj : Function.Injective ιMap := fun x y hxy ↦ by
    ext a; simpa [ιMap] using congrFun hxy (Sum.inl a)
  have hrange : LinearMap.range
      (Matrix.fromBlocks A (0 : Matrix (Fin r) (Fin (n - r)) K) 0 0).mulVecLin =
      Submodule.map ιMap (LinearMap.range A.mulVecLin) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨A *ᵥ (fun a ↦ z (Sum.inl a)), ⟨fun a ↦ z (Sum.inl a), rfl⟩, ?_⟩
      ext (a | b) <;> simp [ιMap, mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨Sum.elim x 0, by ext (a | b) <;> simp [ιMap, mulVec, dotProduct, Fintype.sum_sum_type]⟩
  rw [← Matrix.finrank_range_mulVecLin, hrange,
    (Submodule.equivMapOfInjective ιMap hι_inj (LinearMap.range A.mulVecLin)).symm.finrank_eq,
    Matrix.finrank_range_mulVecLin]

end PadZeroBlock

section RankDeficientSDC

private lemma exists_forall_linear_ne_zero {ι K α : Type*} [Field K] [Infinite K]
    (s : Finset α) (ℓ : α → (ι → K) →ₗ[K] K) :
    (∀ a ∈ s, ℓ a ≠ 0) → ∃ v : ι → K, ∀ a ∈ s, ℓ a v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s has ih =>
    intro hℓ
    obtain ⟨v, hv⟩ := ih (fun b hb ↦ hℓ b (Finset.mem_insert_of_mem hb))
    have hex_w : ∃ w : ι → K, ℓ a w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hℓ a (Finset.mem_insert_self a s) (LinearMap.ext hall)
    obtain ⟨w, hw⟩ := hex_w
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert a s).image fun b ↦ -(ℓ b v) / ℓ b w)
    refine ⟨v + t • w, fun b hb hzero ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at hzero
    by_cases hbw : ℓ b w = 0
    · rw [hbw, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hw hbw
      · exact hv b hbs hzero
    · have ht_eq : t = -(ℓ b v) / ℓ b w := eq_div_of_mul_eq hbw (by linear_combination hzero)
      exact ht (ht_eq ▸ Finset.mem_image_of_mem _ hb)

private lemma rank_diagonal_eq_card_support {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [DecidableEq K] (d : n → K) :
    (Matrix.diagonal d).rank = (Finset.univ.filter fun a : n ↦ d a ≠ 0).card := by
  let s : Finset n := Finset.univ.filter fun a : n ↦ d a ≠ 0
  let e : LinearMap.range (Matrix.diagonal d).mulVecLin ≃ₗ[K] (s → K) :=
    { toFun := fun y a ↦ y.val a.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦
        ⟨fun a ↦ if ha : a ∈ s then z ⟨a, ha⟩ else 0,
          ⟨fun a ↦ if ha : a ∈ s then (d a)⁻¹ * z ⟨a, ha⟩ else 0, by
            ext a; by_cases ha : a ∈ s
            · simp [mulVec_diagonal, ha, mul_inv_cancel_left₀ (Finset.mem_filter.mp ha).2]
            · simp [mulVec_diagonal, ha, show d a = 0 by simpa [s] using ha]⟩⟩
      left_inv := by
        rintro ⟨_, ⟨x, rfl⟩⟩; apply Subtype.ext; ext a
        by_cases ha : a ∈ s
        · simp [ha]
        · simp [ha, mulVec_diagonal, show d a = 0 by simpa [s] using ha]
      right_inv := fun z ↦ by ext a; simp [a.property] }
  rw [← Matrix.finrank_range_mulVecLin, e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma finrank_iInf_ker_congr {ι n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (M : ι → Matrix n n K) (P : (Matrix n n K)ˣ) :
    Module.finrank K
        ↥(⨅ j : ι, LinearMap.ker ((P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)).mulVecLin) =
      Module.finrank K ↥(⨅ j : ι, LinearMap.ker (M j).mulVecLin) := by
  let P_lin : (n → K) ≃ₗ[K] (n → K) :=
    LinearEquiv.ofLinearMap (P : Matrix n n K).mulVecLin (↑P⁻¹ : Matrix n n K).mulVecLin
      (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one])
      (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
  have hmem : ∀ x : n → K,
      x ∈ (⨅ j : ι, LinearMap.ker ((P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)).mulVecLin) ↔
        P_lin x ∈ (⨅ j : ι, LinearMap.ker (M j).mulVecLin) := fun x ↦ by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
    refine forall_congr' fun j ↦ ?_
    change ((P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)) *ᵥ x = 0 ↔
      M j *ᵥ ((P : Matrix n n K) *ᵥ x) = 0
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
    have h' := congrArg ((↑P⁻¹ : Matrix n n K)ᵀ *ᵥ ·) h
    rwa [mulVec_mulVec, ← transpose_mul, Units.mul_inv, transpose_one, one_mulVec,
      mulVec_zero] at h'
  let e : ↥(⨅ j : ι, LinearMap.ker ((P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)).mulVecLin) ≃ₗ[K]
      ↥(⨅ j : ι, LinearMap.ker (M j).mulVecLin) :=
    { toFun := fun x ↦ ⟨P_lin x.val, (hmem x.val).mp x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add P_lin _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul P_lin c _)
      invFun := fun y ↦ ⟨P_lin.symm y.val, (hmem _).mpr (by simp [y.property])⟩
      left_inv := fun x ↦ Subtype.ext (P_lin.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (P_lin.apply_symm_apply y.val) }
  exact e.finrank_eq

private lemma finrank_iInf_ker_diagonal {ι n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (d : ι → n → K) [DecidablePred fun a : n ↦ ∀ j : ι, d j a = 0] :
    Module.finrank K ↥(⨅ j : ι, LinearMap.ker (Matrix.diagonal (d j)).mulVecLin) =
      (Finset.univ.filter fun a : n ↦ ∀ j : ι, d j a = 0).card := by
  let Z : Finset n := Finset.univ.filter fun a : n ↦ ∀ j : ι, d j a = 0
  let e : ↥(⨅ j : ι, LinearMap.ker (Matrix.diagonal (d j)).mulVecLin) ≃ₗ[K] (Z → K) :=
    { toFun := fun x a ↦ x.val a.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦
        ⟨fun a ↦ if ha : a ∈ Z then z ⟨a, ha⟩ else 0, by
          rw [Submodule.mem_iInf]; intro j; rw [LinearMap.mem_ker]; ext a
          by_cases ha : a ∈ Z
          · simp [mulVec_diagonal, ha, (Finset.mem_filter.mp ha).2 j]
          · simp [mulVec_diagonal, ha]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext a
        by_cases ha : a ∈ Z
        · simp [ha]
        · simp only [ha, ↓reduceDIte]
          have hex : ∃ j : ι, d j a ≠ 0 := by simpa [Z] using ha
          obtain ⟨j, hj⟩ := hex
          have hxj := congrFun (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp x.property j)) a
          simp only [mulVecLin_apply, mulVec_diagonal, Pi.zero_apply] at hxj
          exact ((mul_eq_zero.mp hxj).resolve_left hj).symm
      right_inv := fun z ↦ by ext a; simp [a.property] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma finrank_iInf_ker_padZeroBlock {ι K : Type*} [Field K] {n r : ℕ} (hr : r ≤ n)
    (M : ι → Matrix (Fin r) (Fin r) K) :
    Module.finrank K ↥(⨅ j : ι, LinearMap.ker (padZeroBlock hr (M j)).mulVecLin) =
      Module.finrank K ↥(⨅ j : ι, LinearMap.ker (M j).mulVecLin) + (n - r) := by
  let eIdx : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hmul : ∀ (j : ι) (x : Fin n → K),
      padZeroBlock hr (M j) *ᵥ x = 0 ↔
        M j *ᵥ (fun a : Fin r ↦ x (eIdx (Sum.inl a))) = 0 := fun j x ↦ by
    have hblk : ∀ (a : Fin r),
        (padZeroBlock hr (M j) *ᵥ x) (eIdx (Sum.inl a)) =
          (M j *ᵥ (fun b : Fin r ↦ x (eIdx (Sum.inl b)))) a := fun a ↦ by
      simp only [mulVec, dotProduct]
      rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have h0 : (∑ b : Fin (n - r), padZeroBlock hr (M j) (eIdx (Sum.inl a))
          (eIdx (Sum.inr b)) * x (eIdx (Sum.inr b))) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          rw [padZeroBlock_def, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply]; simp
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [padZeroBlock_def, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]; simp
    have hbot : ∀ (b : Fin (n - r)), (padZeroBlock hr (M j) *ᵥ x) (eIdx (Sum.inr b)) = 0 := by
      intro b
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [padZeroBlock_def, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases eIdx.symm k with _ | _ <;> simp
    constructor
    · intro hx; ext a; rw [← hblk a, hx]; rfl
    · intro hx; ext i
      obtain ⟨k, rfl⟩ := eIdx.surjective i
      rcases k with a | b
      · rw [hblk a, hx]; rfl
      · exact hbot b
  let φ : ↥(⨅ j : ι, LinearMap.ker (padZeroBlock hr (M j)).mulVecLin) ≃ₗ[K]
      (↥(⨅ j : ι, LinearMap.ker (M j).mulVecLin) × (Fin (n - r) → K)) :=
    { toFun := fun x ↦
        (⟨fun a ↦ x.val (eIdx (Sum.inl a)), by
          rw [Submodule.mem_iInf]; intro j
          exact (hmul j x.val).mp ((Submodule.mem_iInf _).mp x.property j)⟩,
        fun b ↦ x.val (eIdx (Sum.inr b)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦
        ⟨fun i ↦ Sum.elim y.1.val y.2 (eIdx.symm i), by
          rw [Submodule.mem_iInf]; intro j
          rw [LinearMap.mem_ker, mulVecLin_apply, hmul j]
          have : (fun a : Fin r ↦ Sum.elim y.1.val y.2 (eIdx.symm (eIdx (Sum.inl a)))) =
              y.1.val := by
            ext a; simp
          rw [this]; exact (Submodule.mem_iInf _).mp y.1.property j⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext i
        obtain ⟨k, rfl⟩ := eIdx.surjective i
        rcases k with a | b <;> simp
      right_inv := fun y ↦ Prod.ext (Subtype.ext (by ext a; simp)) (by ext b; simp) }
  rw [φ.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]

/-- Over an infinite field `K`, if a finite family `M : ι → Matrix n n K` is simultaneously
diagonalizable by congruence and has trivial common kernel, then `maxPencilRank M = Fintype.card n`.
-/
theorem maxPencilRank_eq_of_sdc_of_iInf_ker_eq_bot {ι n K : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Field K] [Infinite K] {M : ι → Matrix n n K}
    (hM : IsSimultaneouslyDiagonalizableByCongruence M)
    (hker : (⨅ j : ι, LinearMap.ker (M j).mulVecLin) = ⊥) :
    maxPencilRank M = Fintype.card n := by
  classical
  obtain ⟨P, d, hP⟩ := hM
  have hfun : (fun j ↦ (P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)) =
      fun j ↦ Matrix.diagonal (d j) := funext hP
  have hker_card : (Finset.univ.filter fun a : n ↦ ∀ j : ι, d j a = 0).card = 0 := by
    have h1 := finrank_iInf_ker_congr M P
    have heq : (⨅ j : ι, LinearMap.ker ((P : Matrix n n K)ᵀ * M j * (P : Matrix n n K)).mulVecLin) =
        ⨅ j : ι, LinearMap.ker (Matrix.diagonal (d j)).mulVecLin :=
      iInf_congr fun j ↦ by rw [hP j]
    rwa [heq, finrank_iInf_ker_diagonal, hker, finrank_bot] at h1
  have hne : ∀ a : n, ∃ j : ι, d j a ≠ 0 := fun a ↦ by
    by_contra hall; push Not at hall
    have ha : a ∈ Finset.univ.filter (fun a : n ↦ ∀ j : ι, d j a = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hall⟩
    exact absurd (Finset.card_pos.mpr ⟨a, ha⟩) (by omega)
  let ℓ : n → (ι → K) →ₗ[K] K := fun a ↦
    { toFun := fun v ↦ ∑ j : ι, v j * d j a
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hℓ : ∀ a ∈ (Finset.univ : Finset n), ℓ a ≠ 0 := fun a _ h0 ↦ by
    obtain ⟨j, hj⟩ := hne a
    have hv := congrArg (fun f : (ι → K) →ₗ[K] K ↦ f (Pi.single j 1)) h0
    exact hj (by simpa [ℓ, Pi.single_apply] using hv)
  obtain ⟨v, hv⟩ := exists_forall_linear_ne_zero Finset.univ ℓ hℓ
  have hrank_diag : (linearPencil (fun j ↦ Matrix.diagonal (d j)) v).rank = Fintype.card n := by
    have hdiag : linearPencil (fun j ↦ Matrix.diagonal (d j)) v =
        Matrix.diagonal (fun a ↦ ℓ a v) := by
      ext a b; rcases eq_or_ne a b with rfl | hab <;> simp [ℓ, linearPencil_apply, *]
    rw [hdiag, rank_diagonal_eq_card_support,
      Finset.filter_true_of_mem fun a ha ↦ hv a ha, Finset.card_univ]
  have hmax : maxPencilRank (fun j ↦ Matrix.diagonal (d j)) = Fintype.card n :=
    maxPencilRank_eq_of_le_of_exists (fun _ ↦ rank_le_fintype_card _) ⟨v, hrank_diag⟩
  have hcongr := maxPencilRank_congr M P
  rw [hfun, hmax] at hcongr
  exact hcongr.symm

/-- **Rank-deficient SDC reduction theorem** (Bustamante–Mellon–Velasco, Theorem 9): over an
infinite field `K`, a finite family `M : ι → Matrix (Fin n) (Fin n) K` is simultaneously
diagonalizable by congruence if and only if its common kernel has dimension `n - maxPencilRank M`
and `M` is simultaneously congruent to `padZeroBlock`-padded diagonal matrices of size
`maxPencilRank M`. -/
theorem isSimultaneouslyDiagonalizableByCongruence_iff_ker_and_padZeroBlock
    {ι K : Type*} [Fintype ι] [Field K] [Infinite K] {n : ℕ}
    (M : ι → Matrix (Fin n) (Fin n) K) :
    IsSimultaneouslyDiagonalizableByCongruence M ↔
      Module.finrank K ↥(⨅ j : ι, LinearMap.ker (M j).mulVecLin) = n - maxPencilRank M ∧
      ∃ (P : (Matrix (Fin n) (Fin n) K)ˣ)
        (D : ι → Matrix (Fin (maxPencilRank M)) (Fin (maxPencilRank M)) K),
        (∀ j, (D j).IsDiag) ∧
        ∀ j, (P : Matrix (Fin n) (Fin n) K)ᵀ * M j * (P : Matrix (Fin n) (Fin n) K) =
          padZeroBlock (maxPencilRank_le_card_fin M) (D j) := by
  classical
  constructor
  · intro hM
    obtain ⟨P, d, hP⟩ := hM
    have hfun : (fun j ↦ (P : Matrix (Fin n) (Fin n) K)ᵀ * M j * (P : Matrix (Fin n) (Fin n) K)) =
        fun j ↦ Matrix.diagonal (d j) := funext hP
    let A : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ ∃ j : ι, d j a ≠ 0
    let Z : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ ∀ j : ι, d j a = 0
    have hAZ_compl : Z = Aᶜ := by ext a; simp [A, Z]
    have hcard_add : A.card + Z.card = n := by
      rw [hAZ_compl, Finset.card_add_card_compl, Fintype.card_fin]
    have hker_eq : Module.finrank K ↥(⨅ j : ι, LinearMap.ker (M j).mulVecLin) = Z.card := by
      have h1 := finrank_iInf_ker_congr M P
      have heq : (⨅ j : ι, LinearMap.ker
          ((P : Matrix (Fin n) (Fin n) K)ᵀ * M j * (P : Matrix (Fin n) (Fin n) K)).mulVecLin) =
          ⨅ j : ι, LinearMap.ker (Matrix.diagonal (d j)).mulVecLin :=
        iInf_congr fun j ↦ by rw [hP j]
      rw [heq, finrank_iInf_ker_diagonal] at h1
      exact h1.symm
    let ℓ : Fin n → (ι → K) →ₗ[K] K := fun a ↦
      { toFun := fun v ↦ ∑ j : ι, v j * d j a
        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] }
    have hdiag_pencil : ∀ v : ι → K,
        linearPencil (fun j ↦ Matrix.diagonal (d j)) v = Matrix.diagonal (fun a ↦ ℓ a v) := by
      intro v; ext a b; rcases eq_or_ne a b with rfl | hab <;> simp [ℓ, linearPencil_apply, *]
    have hrank_eq_A : maxPencilRank M = A.card := by
      rw [← maxPencilRank_congr M P, hfun]
      refine maxPencilRank_eq_of_le_of_exists (fun v ↦ ?_) ?_
      · rw [hdiag_pencil, rank_diagonal_eq_card_support]
        refine Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
        by_contra hall; push Not at hall
        exact (Finset.mem_filter.mp ha).2 (Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero])
      · have hℓ : ∀ a ∈ A, ℓ a ≠ 0 := fun a ha h0 ↦ by
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha).2
          have hv := congrArg (fun f : (ι → K) →ₗ[K] K ↦ f (Pi.single j 1)) h0
          exact hj (by simpa [ℓ, Pi.single_apply] using hv)
        obtain ⟨v, hv⟩ := exists_forall_linear_ne_zero A ℓ hℓ
        refine ⟨v, ?_⟩
        rw [hdiag_pencil, rank_diagonal_eq_card_support]
        refine congrArg Finset.card (Finset.ext fun a ↦ ?_)
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hne ↦ by
            by_contra hall; push Not at hall
            exact hne (Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero]),
          fun ha ↦ hv a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)⟩
    refine ⟨by omega, ?_⟩
    set r : ℕ := maxPencilRank M
    have hr : r ≤ n := maxPencilRank_le_card_fin M
    let eA : Fin r ≃ {a : Fin n // a ∈ A} := Fintype.equivOfCardEq (by simp [hrank_eq_A])
    let eAc : Fin (n - r) ≃ {a : Fin n // a ∉ A} := Fintype.equivOfCardEq (by
      have h : Fintype.card {a : Fin n // a ∉ A} = (Aᶜ : Finset (Fin n)).card := by
        simpa using Fintype.card_coe (Aᶜ : Finset (Fin n))
      rw [Fintype.card_fin, h, ← hAZ_compl]; omega)
    let eIdx : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
    let σ : Fin n ≃ Fin n :=
      eIdx.symm.trans ((Equiv.sumCongr eA eAc).trans (Equiv.sumCompl (· ∈ A)))
    let Pmat : Matrix (Fin n) (Fin n) K := Matrix.of fun a b ↦ if σ.symm a = b then 1 else 0
    let Pinv : Matrix (Fin n) (Fin n) K := Matrix.of fun a b ↦ if σ a = b then 1 else 0
    let Pperm : (Matrix (Fin n) (Fin n) K)ˣ :=
      ⟨Pmat, Pinv, by
          ext a b; rw [Matrix.mul_apply]; simp only [Pmat, Pinv, of_apply]
          rw [Finset.sum_eq_single (σ.symm a)]
          · simp [Matrix.one_apply]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h,
        by
          ext a b; rw [Matrix.mul_apply]; simp only [Pmat, Pinv, of_apply]
          rw [Finset.sum_eq_single (σ a)]
          · simp [Matrix.one_apply]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h⟩
    refine ⟨P * Pperm, fun j ↦ Matrix.diagonal (fun a : Fin r ↦ d j (σ (eIdx (Sum.inl a)))),
      fun _ ↦ isDiag_diagonal _, fun j ↦ ?_⟩
    have hconj : (↑(P * Pperm) : Matrix (Fin n) (Fin n) K)ᵀ * M j *
        (↑(P * Pperm) : Matrix (Fin n) (Fin n) K) = Matrix.diagonal (fun i ↦ d j (σ i)) := by
      calc
        (↑(P * Pperm) : Matrix (Fin n) (Fin n) K)ᵀ * M j *
            (↑(P * Pperm) : Matrix (Fin n) (Fin n) K) =
          (Pperm : Matrix (Fin n) (Fin n) K)ᵀ * Matrix.diagonal (d j) *
            (Pperm : Matrix (Fin n) (Fin n) K) := by
          rw [Units.val_mul, transpose_mul]; simp only [Matrix.mul_assoc, ← hP j]
        _ = Matrix.diagonal (fun i ↦ d j (σ i)) := by
          ext a b; rw [Matrix.mul_apply]
          simp only [Pperm, Pmat, mul_diagonal, transpose_apply, of_apply]
          rw [Finset.sum_eq_single (σ a)]
          · simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul]
            rcases eq_or_ne a b with rfl | hab <;> simp [*]
          · intro k _ hk
            simp [show σ.symm k ≠ a from fun h ↦ hk (σ.symm.injective (by simpa using h))]
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hconj]; ext a b; rw [padZeroBlock_apply]
    rcases eq_or_ne a b with rfl | hab
    · by_cases ha : a.val < r
      · have hidx : eIdx (Sum.inl ⟨a.val, ha⟩) = a := by
          rw [← padZeroBlock_equiv_symm_of_lt hr a ha, Equiv.apply_symm_apply]
        simp [r, ha, hidx]
      · have ha' : ¬a.val < maxPencilRank M := ha
        simp only [diagonal_apply_eq, ha', ↓reduceDIte]
        have hnotA : σ a ∉ A := by
          change (Equiv.sumCompl (· ∈ A)) ((Equiv.sumCongr eA eAc) (eIdx.symm a)) ∉ A
          rw [padZeroBlock_equiv_symm_of_not_lt hr a ha]; exact (eAc ⟨a.val - r, by omega⟩).property
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hnotA
        exact hnotA j
    · rw [diagonal_apply_ne _ hab]
      split_ifs with ha hb
      · exact (diagonal_apply_ne _ (fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)))).symm
      · rfl
      · rfl
  · rintro ⟨_, P, D, hD, hP⟩
    exact ⟨P, fun j ↦ (padZeroBlock (maxPencilRank_le_card_fin M) (D j)).diag, fun j ↦ by
      rw [hP j, ((padZeroBlock_isDiag_iff _ _).mpr (hD j)).diagonal_diag]⟩

/-- If a congruence transformation reduces a family `M` to `padZeroBlock hr (D j)` and
`(linearPencil M v₀).rank = r`, then the reduced `r × r` linear pencil `linearPencil D v₀` has
invertible determinant. -/
theorem isUnit_det_linearPencil_of_padZeroBlock {ι K : Type*} [Fintype ι] [Field K] {n r : ℕ}
    (hr : r ≤ n) {M : ι → Matrix (Fin n) (Fin n) K} {P : (Matrix (Fin n) (Fin n) K)ˣ}
    {D : ι → Matrix (Fin r) (Fin r) K}
    (hP : ∀ j, (P : Matrix (Fin n) (Fin n) K)ᵀ * M j * (P : Matrix (Fin n) (Fin n) K) =
      padZeroBlock hr (D j))
    {v₀ : ι → K} (hv₀ : (linearPencil M v₀).rank = r) :
    IsUnit (linearPencil D v₀).det := by
  rw [← rank_eq_card_iff_isUnit_det, Fintype.card_fin, ← rank_padZeroBlock hr,
    ← linearPencil_padZeroBlock]
  have hfun : (fun j ↦ padZeroBlock hr (D j)) =
      fun j ↦ (P : Matrix (Fin n) (Fin n) K)ᵀ * M j * (P : Matrix (Fin n) (Fin n) K) :=
    (funext hP).symm
  rw [hfun, ← linearPencil_congr, rank_congr_unit, hv₀]

/-- **Block-zero SDC descent**: if `M : ι → Matrix (Fin r) (Fin r) K` has trivial common kernel,
then the zero-padded family `fun j ↦ padZeroBlock hr (M j)` is simultaneously diagonalizable by
congruence if and only if `M` itself is. -/
theorem isSimultaneouslyDiagonalizableByCongruence_padZeroBlock_iff {ι K : Type*} [Field K]
    {n r : ℕ} (hr : r ≤ n) {M : ι → Matrix (Fin r) (Fin r) K}
    (hker : (⨅ j : ι, LinearMap.ker (M j).mulVecLin) = ⊥) :
    IsSimultaneouslyDiagonalizableByCongruence (fun j ↦ padZeroBlock hr (M j)) ↔
      IsSimultaneouslyDiagonalizableByCongruence M := by
  classical
  let eIdx : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  constructor
  · rintro ⟨P, d, hP⟩
    let A : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ ∃ j : ι, d j k ≠ 0
    let Z : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ ∀ j : ι, d j k = 0
    have hcard_Z : Z.card = n - r := by
      have h1 := finrank_iInf_ker_congr (fun j ↦ padZeroBlock hr (M j)) P
      have heq : (⨅ j : ι, LinearMap.ker ((P : Matrix (Fin n) (Fin n) K)ᵀ *
          padZeroBlock hr (M j) * (P : Matrix (Fin n) (Fin n) K)).mulVecLin) =
          ⨅ j : ι, LinearMap.ker (Matrix.diagonal (d j)).mulVecLin :=
        iInf_congr fun j ↦ by rw [hP j]
      rwa [heq, finrank_iInf_ker_diagonal, finrank_iInf_ker_padZeroBlock, hker, finrank_bot,
        zero_add] at h1
    have hcard_A : A.card = r := by
      have hsum : A.card + Z.card = n := by
        rw [show Z = Aᶜ by ext k; simp [A, Z], Finset.card_add_card_compl, Fintype.card_fin]
      omega
    let eA : Fin r ≃ {k : Fin n // k ∈ A} := Fintype.equivOfCardEq (by simp [hcard_A])
    let Q : Matrix (Fin r) (Fin n) K :=
      Matrix.of fun a k ↦ (P : Matrix (Fin n) (Fin n) K) (eIdx (Sum.inl a)) k
    have hQMQ : ∀ j, Qᵀ * M j * Q = Matrix.diagonal (d j) := fun j ↦ by
      rw [← hP j]; ext a b
      simp only [Matrix.mul_apply, transpose_apply, Q, of_apply]
      rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have h1 : ∀ c : Fin (n - r),
          (∑ l : Fin n, (P : Matrix (Fin n) (Fin n) K) l a *
            padZeroBlock hr (M j) l (eIdx (Sum.inr c))) = 0 := fun c ↦
        Finset.sum_eq_zero fun l _ ↦ by
          rw [padZeroBlock_def, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
          rcases eIdx.symm l with _ | _ <;> simp
      simp only [h1, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have h2 : ∀ l : Fin (n - r),
          padZeroBlock hr (M j) (eIdx (Sum.inr l)) (eIdx (Sum.inl k)) = 0 := fun l ↦ by
        rw [padZeroBlock_def, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]; simp
      simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [padZeroBlock_def, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]; simp
    let R : Matrix (Fin r) (Fin r) K := Matrix.of fun a b ↦ Q a (eA b).val
    have hRMR : ∀ j, Rᵀ * M j * R = Matrix.diagonal (fun b : Fin r ↦ d j (eA b).val) := fun j ↦ by
      ext a b
      simpa [R, Matrix.mul_apply, transpose_apply, diagonal_apply, eA.injective.eq_iff,
        Subtype.ext_iff] using congrFun (congrFun (hQMQ j) (eA a).val) (eA b).val
    have hR_det : IsUnit R.det := by
      rw [isUnit_det_iff_ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx
      let y : Fin n → K := fun k ↦ if hk : k ∈ A then x (eA.symm ⟨k, hk⟩) else 0
      have hQy : Q *ᵥ y = 0 := by
        ext a
        have hxa := congrFun hx a
        simp only [mulVec, dotProduct, Pi.zero_apply] at hxa ⊢
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k ∈ A)]
        have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ∉ A), Q a k * y k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [y, (Finset.mem_filter.mp hk).2]
        rw [hzero, add_zero]
        refine Eq.trans ?_ hxa
        refine Finset.sum_bij (fun k hk ↦ eA.symm ⟨k, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (eA.symm.injective h))
          (fun b _ ↦ ⟨(eA b).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (eA b).property⟩, by simp⟩)
          (fun k hk ↦ by simp [R, y, (Finset.mem_filter.mp hk).2])
      ext b
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (eA b).property).2
      have hdiag_y : Matrix.diagonal (d j) *ᵥ y = 0 := by
        rw [← hQMQ j, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hQy, mulVec_zero,
          mulVec_zero]
      have hjb := congrFun hdiag_y (eA b).val
      simp only [mulVec_diagonal, y, (eA b).property, ↓reduceDIte, Pi.zero_apply] at hjb
      have hxb := (mul_eq_zero.mp hjb).resolve_left hj
      simpa using hxb
    exact (isSimultaneouslyDiagonalizableByCongruence_iff_exists_isUnit_det M).mpr
      ⟨R, fun j b ↦ d j (eA b).val, hR_det, hRMR⟩
  · rintro ⟨P, d, hP⟩
    let PblkMat : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K :=
      Matrix.fromBlocks (P : Matrix (Fin r) (Fin r) K) 0 0 1
    let Pblk : (Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K)ˣ :=
      ⟨PblkMat, Matrix.fromBlocks (↑P⁻¹ : Matrix (Fin r) (Fin r) K) 0 0 1,
        by simp [PblkMat, fromBlocks_multiply, fromBlocks_one],
        by simp [PblkMat, fromBlocks_multiply, fromBlocks_one]⟩
    let φ : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K ≃+* Matrix (Fin n) (Fin n) K :=
      (reindexAlgEquiv K K eIdx).toRingEquiv
    refine ⟨Units.map φ.toMonoidHom Pblk, fun j i ↦ if hi : i.val < r then d j ⟨i.val, hi⟩ else 0,
      fun j ↦ ?_⟩
    have hmul : (↑(Units.map φ.toMonoidHom Pblk) : Matrix (Fin n) (Fin n) K)ᵀ *
        padZeroBlock hr (M j) * (Units.map φ.toMonoidHom Pblk : Matrix (Fin n) (Fin n) K) =
        φ (PblkMatᵀ * Matrix.fromBlocks (M j) 0 0 0 * PblkMat) := by
      change φ PblkMatᵀ * φ (Matrix.fromBlocks (M j) 0 0 0) * φ PblkMat = _
      rw [map_mul, map_mul]
    have hblk : PblkMatᵀ * Matrix.fromBlocks (M j) 0 0 0 * PblkMat =
        Matrix.fromBlocks (Matrix.diagonal (d j)) 0 0 0 := by
      simp [PblkMat, fromBlocks_transpose, fromBlocks_multiply, hP j]
    rw [hmul, hblk]
    ext a b
    change padZeroBlock hr (Matrix.diagonal (d j)) a b = _
    rw [padZeroBlock_apply]
    rcases eq_or_ne a b with rfl | hab
    · by_cases ha : a.val < r <;> simp [ha]
    · rw [diagonal_apply_ne _ hab]
      split_ifs with ha hb
      · exact diagonal_apply_ne _ (fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)))
      · rfl
      · rfl

end RankDeficientSDC

/-! ### Concrete witnesses -/

section Witnesses

/-- Positive witness: `![![1, 0], ![0, 1]]` and `![![0, 1], ![1, 0]]` are simultaneously
diagonalizable by congruence over `ℚ`. -/
theorem isSimultaneouslyDiagonalizableByCongruence_fin_two_rat :
    IsSimultaneouslyDiagonalizableByCongruence
      (fun j : Fin 2 ↦
        if j = 0 then Matrix.of ![![(1 : ℚ), 0], ![0, 1]]
        else Matrix.of ![![(0 : ℚ), 1], ![1, 0]]) := by
  rw [isSimultaneouslyDiagonalizableByCongruence_iff_exists_isUnit_det]
  refine ⟨Matrix.of ![![(1 : ℚ), 1], ![1, -1]],
    fun j ↦ if j = 0 then ![(2 : ℚ), 2] else ![(2 : ℚ), -2], ?_, ?_⟩
  · refine IsUnit.mk0 _ ?_; rw [det_fin_two]; norm_num
  · intro j
    fin_cases j <;>
    · ext a b
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, ↓reduceIte, one_ne_zero]
      fin_cases a <;> fin_cases b <;> norm_num

/-- Real vs. complex SDC separation witness: the pair of real symmetric `2 × 2` matrices
`A₀ = ![![1, 0], ![0, -1]]` and `A₁ = ![![0, 1], ![1, 0]]` is simultaneously diagonalizable by
congruence after base change to `ℂ`, yet is not simultaneously diagonalizable by congruence over
`ℝ`. -/
theorem isSimultaneouslyDiagonalizableByCongruence_complex_not_real_fin_two :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j ↦ if j = 0 then Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
        else Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    IsSimultaneouslyDiagonalizableByCongruence (fun j ↦ (A j).map Complex.ofRealHom) ∧
      ¬IsSimultaneouslyDiagonalizableByCongruence A := by
  dsimp only
  set A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j ↦ if j = 0 then Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
      else Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  constructor
  · rw [isSimultaneouslyDiagonalizableByCongruence_iff_exists_isUnit_det]
    refine ⟨Matrix.of ![![(1 : ℂ), 1], ![Complex.I, -Complex.I]],
      fun j ↦ if j = 0 then ![(2 : ℂ), 2] else ![(2 : ℂ) * Complex.I, -(2 : ℂ) * Complex.I],
      ?_, ?_⟩
    · refine IsUnit.mk0 _ ?_
      rw [det_fin_two]
      simp only [of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h : (1 : ℂ) * -Complex.I - 1 * Complex.I = -(2 * Complex.I) := by ring
      rw [h]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · intro j
      fin_cases j <;>
      · ext a b
        simp only [Matrix.mul_apply, transpose_apply, map_apply, Fin.sum_univ_two,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte, one_ne_zero]
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, diagonal_apply,
            ↓reduceIte, Complex.ofRealHom_eq_coe, Complex.ofReal_one, Complex.ofReal_zero,
            Complex.ofReal_neg]
        all_goals
          first
          | (ring_nf; simp [Complex.I_sq]; done)
          | (ring_nf; simp [Complex.I_sq]; ring)
          | (simp; ring)
  · intro hSDC
    have hSymm : ∀ j, (A j).IsSymm := fun j ↦ by
      fin_cases j <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [A])
    have hpencil : linearPencil A (Pi.single 0 1) = A 0 := linearPencil_single A 0
    have hdet : IsUnit (linearPencil A (Pi.single 0 1)).det := by
      rw [hpencil]; refine IsUnit.mk0 _ ?_; rw [det_fin_two]; norm_num [A]
    have hdiag1 := ((isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_isUnit_det hSymm hdet).mp
      hSDC).isDiagonalizable 1
    have hinv0 : (linearPencil A (Pi.single 0 1))⁻¹ = A 0 := by
      rw [hpencil]; apply Matrix.inv_eq_right_inv
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases a <;> fin_cases b <;> norm_num [A]
    have hprod : (linearPencil A (Pi.single 0 1))⁻¹ * A 1 =
        Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by
      rw [hinv0]; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> norm_num [A]
    rw [hprod, isDiagonalizable_iff_exists_basis] at hdiag1
    obtain ⟨b, d, hb⟩ := hdiag1
    have hv0 := congrFun (hb 0) 0
    have hv1 := congrFun (hb 0) 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul] at hv0 hv1
    have h0 : b 0 1 = d 0 * b 0 0 := by linarith
    have h1 : -b 0 0 = d 0 * b 0 1 := by linarith
    have hsq : (d 0 ^ 2 + 1) * b 0 0 = 0 := by linear_combination -d 0 * h0 - h1
    have hb00 : b 0 0 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt (by positivity))
    have hb01 : b 0 1 = 0 := by rw [h0, hb00, mul_zero]
    exact b.ne_zero 0 (by ext i; fin_cases i <;> assumption)

end Witnesses

end PaperLib.Matrix
