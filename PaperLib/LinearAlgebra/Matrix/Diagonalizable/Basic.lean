/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Semisimple

import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Similarity Diagonalizability of Square Matrices, Eigenbases, and Block Criteria

This module develops the general theory of similarity diagonalizability for finite-dimensional
square matrices `Matrix n n R` over commutative rings and fields:
1. **Similarity diagonalizability over commutative rings**: `PaperLib.Matrix.IsDiagonalizable`,
   defined by `P⁻¹ * A * P = Matrix.diagonal d` for `P : (Matrix n n R)ˣ` and `d : n → R`, its
   determinantal intertwining equivalence `A * P = P * Matrix.diagonal d` with `IsUnit P.det`,
   permanence under diagonal/scalar constructors, scalar multiplication, scalar shifts `A ± c • 1`,
   unit similarity, and index equivalences, together with nilpotent vanishing over reduced
   commutative rings.
2. **Eigenbasis, eigenspace-spanning, and semisimplicity equivalences over fields**: equivalence of
   `IsDiagonalizable A` with existence of a basis of eigenvectors of `A` in `n → K` and with
   `(⨆ μ : K, Module.End.eigenspace A.mulVecLin μ) = ⊤`, semisimplicity of `A.mulVecLin` over any
   field, and the converse `IsDiagonalizable A ↔ Module.End.IsSemisimple A.mulVecLin` over
   algebraically closed fields.
3. **Block-diagonal criteria over fields**: two-block (`Matrix.fromBlocks A 0 0 B`) and finite
   indexed (`Matrix.blockDiagonal' M`) diagonalizability equivalences.
4. **Sharp `2 × 2` discriminant criterion and concrete witnesses**: complete characterization of
   diagonalizable `2 × 2` matrices over algebraically closed fields with `(2 : K) ≠ 0`, together
   with positive and negative `2 × 2` witnesses over `ℚ` and `ℂ` (including a nonzero nilpotent
   complex symmetric `2 × 2` matrix that fails to be diagonalizable).

## Main declarations

- `PaperLib.Matrix.IsDiagonalizable`, `PaperLib.Matrix.isDiagonalizable_def`,
  `PaperLib.Matrix.isDiagonalizable_iff`,
  `PaperLib.Matrix.isDiagonalizable_iff_exists_isUnit_det`: similarity diagonalizability and
  determinantal intertwining formulation.
- `PaperLib.Matrix.isDiagonalizable_diagonal`, `PaperLib.Matrix.IsDiag.isDiagonalizable`,
  `PaperLib.Matrix.isDiagonalizable_zero`, `PaperLib.Matrix.isDiagonalizable_one`,
  `PaperLib.Matrix.isDiagonalizable_scalar`, `PaperLib.Matrix.IsDiagonalizable.smul`,
  `PaperLib.Matrix.isDiagonalizable_add_smul_one_iff`,
  `PaperLib.Matrix.isDiagonalizable_sub_smul_one_iff`, `PaperLib.Matrix.IsDiagonalizable.conj`,
  `PaperLib.Matrix.isDiagonalizable_conj_iff`,
  `PaperLib.Matrix.isDiagonalizable_iff_of_isUnit_det`,
  `PaperLib.Matrix.isDiagonalizable_submatrix_equiv_iff`,
  `PaperLib.Matrix.IsDiagonalizable.eq_zero_of_isNilpotent`: algebraic permanence and nilpotent
  vanishing.
- `PaperLib.Matrix.isDiagonalizable_iff_exists_basis`,
  `PaperLib.Matrix.isDiagonalizable_iff_iSup_eigenspace_eq_top`,
  `PaperLib.Matrix.IsDiagonalizable.isSemisimple`,
  `PaperLib.Matrix.isDiagonalizable_iff_isSemisimple`: spectral and module-theoretic equivalences.
- `PaperLib.Matrix.isDiagonalizable_fromBlocks_zero_iff`,
  `PaperLib.Matrix.isDiagonalizable_blockDiagonal'_iff`: block-diagonal diagonalizability criteria.
- `PaperLib.Matrix.isDiagonalizable_fin_two_iff`,
  `PaperLib.Matrix.isDiagonalizable_fin_two_of_offDiag_ne_zero`: sharp `2 × 2` discriminant
  criteria over algebraically closed fields of characteristic `≠ 2`.
- `PaperLib.Matrix.not_isDiagonalizable_jordan_fin_two_rat`,
  `PaperLib.Matrix.not_isDiagonalizable_shear_fin_two_rat`,
  `PaperLib.Matrix.not_isDiagonalizable_nilpotent_symm_fin_two_complex`,
  `PaperLib.Matrix.isSymm_and_sq_eq_zero_nilpotent_symm_fin_two_complex`,
  `PaperLib.Matrix.isDiagonalizable_ones_fin_two_rat`,
  `PaperLib.Matrix.not_isDiag_ones_fin_two_rat`: concrete `2 × 2` witnesses over `ℚ` and `ℂ`.

## References

* Jacqueline Doan, Jan Minac, Lyle Muller, Tung T. Nguyen, Federico W. Pasini, *Joins of
  circulant matrices*, arXiv:2111.10059 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Similarity diagonalizability over commutative rings -/

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A square matrix `A : Matrix n n R` over a commutative ring `R` is similarity diagonalizable if
there exist a matrix unit `P : (Matrix n n R)ˣ` and a tuple `d : n → R` such that
`P⁻¹ * A * P = Matrix.diagonal d`. -/
def IsDiagonalizable (A : Matrix n n R) : Prop :=
  ∃ (P : (Matrix n n R)ˣ) (d : n → R),
    (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) = Matrix.diagonal d

/-- Definitional unfolding of `PaperLib.Matrix.IsDiagonalizable`. -/
theorem isDiagonalizable_def (A : Matrix n n R) :
    IsDiagonalizable A =
      (∃ (P : (Matrix n n R)ˣ) (d : n → R),
        (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) = Matrix.diagonal d) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsDiagonalizable` by similarity to a diagonal matrix. -/
@[grind =]
theorem isDiagonalizable_iff (A : Matrix n n R) :
    IsDiagonalizable A ↔
      ∃ (P : (Matrix n n R)ˣ) (d : n → R),
        (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) = Matrix.diagonal d := by
  rfl

/-- Over a commutative ring `R`, `A : Matrix n n R` is diagonalizable if and only if there exist
`P : Matrix n n R` with `IsUnit P.det` and `d : n → R` satisfying `A * P = P * Matrix.diagonal d`.
-/
theorem isDiagonalizable_iff_exists_isUnit_det (A : Matrix n n R) :
    IsDiagonalizable A ↔
      ∃ (P : Matrix n n R) (d : n → R), IsUnit P.det ∧ A * P = P * Matrix.diagonal d := by
  rw [isDiagonalizable_iff]
  constructor
  · rintro ⟨P, d, hP⟩
    refine ⟨(P : Matrix n n R), d, (isUnit_iff_isUnit_det _).mp P.isUnit, ?_⟩
    calc
      A * (P : Matrix n n R) =
          (P : Matrix n n R) * ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) := by
        simp [Matrix.mul_assoc]
      _ = (P : Matrix n n R) * Matrix.diagonal d := by rw [hP]
  · rintro ⟨P, d, hdet, hAP⟩
    obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det P).mpr hdet
    refine ⟨u, d, ?_⟩
    calc
      (↑u⁻¹ : Matrix n n R) * A * (u : Matrix n n R) =
          (↑u⁻¹ : Matrix n n R) * (A * (u : Matrix n n R)) := by rw [Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix n n R) * ((u : Matrix n n R) * Matrix.diagonal d) := by rw [hAP]
      _ = Matrix.diagonal d := by simp [← Matrix.mul_assoc]

/-- Every diagonal matrix `Matrix.diagonal d` is diagonalizable. -/
theorem isDiagonalizable_diagonal (d : n → R) : IsDiagonalizable (Matrix.diagonal d) :=
  ⟨1, d, by simp⟩

/-- Every matrix `A : Matrix n n R` satisfying `A.IsDiag` is diagonalizable. -/
theorem IsDiag.isDiagonalizable {A : Matrix n n R} (hA : A.IsDiag) : IsDiagonalizable A := by
  rw [← hA.diagonal_diag]
  exact isDiagonalizable_diagonal A.diag

/-- The zero matrix is diagonalizable. -/
theorem isDiagonalizable_zero : IsDiagonalizable (0 : Matrix n n R) :=
  IsDiag.isDiagonalizable isDiag_zero

/-- The identity matrix is diagonalizable. -/
theorem isDiagonalizable_one : IsDiagonalizable (1 : Matrix n n R) :=
  IsDiag.isDiagonalizable isDiag_one

/-- Every scalar matrix `Matrix.scalar n c` is diagonalizable. -/
theorem isDiagonalizable_scalar (c : R) : IsDiagonalizable (Matrix.scalar n c) :=
  isDiagonalizable_diagonal fun _ ↦ c

/-- Scaling a diagonalizable matrix by `c : R` preserves diagonalizability. -/
theorem IsDiagonalizable.smul {A : Matrix n n R} (hA : IsDiagonalizable A) (c : R) :
    IsDiagonalizable (c • A) := by
  obtain ⟨P, d, hP⟩ := hA
  refine ⟨P, c • d, ?_⟩
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hP, ← diagonal_smul]

/-- Adding a scalar multiple of the identity matrix preserves and reflects diagonalizability. -/
theorem isDiagonalizable_add_smul_one_iff (A : Matrix n n R) (c : R) :
    IsDiagonalizable (A + c • (1 : Matrix n n R)) ↔ IsDiagonalizable A := by
  have shift : ∀ (M : Matrix n n R) (r : R), IsDiagonalizable M →
      IsDiagonalizable (M + r • (1 : Matrix n n R)) := by
    rintro M r ⟨P, d, hP⟩
    refine ⟨P, fun i ↦ d i + r, ?_⟩
    have h1 : (↑P⁻¹ : Matrix n n R) * (r • (1 : Matrix n n R)) * (P : Matrix n n R) =
        Matrix.diagonal fun _ ↦ r := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, Units.inv_mul,
        ← diagonal_one, ← diagonal_smul]
      ext i j
      simp [diagonal_apply]
    rw [mul_add, add_mul, hP, h1, diagonal_add]
  refine ⟨fun h ↦ ?_, shift A c⟩
  have h' := shift (A + c • (1 : Matrix n n R)) (-c) h
  rwa [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h'

/-- Subtracting a scalar multiple of the identity matrix preserves and reflects diagonalizability.
-/
theorem isDiagonalizable_sub_smul_one_iff (A : Matrix n n R) (c : R) :
    IsDiagonalizable (A - c • (1 : Matrix n n R)) ↔ IsDiagonalizable A := by
  rw [sub_eq_add_neg, ← neg_smul, isDiagonalizable_add_smul_one_iff]

/-- Conjugating a diagonalizable matrix `A` by `Q : (Matrix n n R)ˣ` preserves diagonalizability. -/
theorem IsDiagonalizable.conj {A : Matrix n n R} (hA : IsDiagonalizable A)
    (Q : (Matrix n n R)ˣ) :
    IsDiagonalizable ((↑Q⁻¹ : Matrix n n R) * A * (Q : Matrix n n R)) := by
  obtain ⟨P, d, hP⟩ := hA
  refine ⟨Q⁻¹ * P, d, ?_⟩
  have hinv : (↑(Q⁻¹ * P)⁻¹ : Matrix n n R) = (↑P⁻¹ : Matrix n n R) * (Q : Matrix n n R) := by
    apply Units.inv_eq_of_mul_eq_one_right
    simp [Matrix.mul_assoc]
  rw [hinv, Units.val_mul]
  calc
    (↑P⁻¹ : Matrix n n R) * (Q : Matrix n n R) *
        ((↑Q⁻¹ : Matrix n n R) * A * (Q : Matrix n n R)) *
        ((↑Q⁻¹ : Matrix n n R) * (P : Matrix n n R)) =
      (↑P⁻¹ : Matrix n n R) * ((Q : Matrix n n R) * (↑Q⁻¹ : Matrix n n R)) * A *
        ((Q : Matrix n n R) * (↑Q⁻¹ : Matrix n n R)) * (P : Matrix n n R) := by
      simp only [Matrix.mul_assoc]
    _ = (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) := by simp
    _ = Matrix.diagonal d := hP

/-- Conjugation by a matrix unit `Q : (Matrix n n R)ˣ` preserves and reflects diagonalizability. -/
theorem isDiagonalizable_conj_iff (A : Matrix n n R) (Q : (Matrix n n R)ˣ) :
    IsDiagonalizable ((↑Q⁻¹ : Matrix n n R) * A * (Q : Matrix n n R)) ↔ IsDiagonalizable A := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsDiagonalizable.conj h Q⟩
  have h' := IsDiagonalizable.conj h Q⁻¹
  simpa [Matrix.mul_assoc] using h'

/-- If `Q : Matrix n n R` has invertible determinant and intertwines `A` and `B` via
`A * Q = Q * B`, then `A` is diagonalizable if and only if `B` is diagonalizable. -/
theorem isDiagonalizable_iff_of_isUnit_det {A B Q : Matrix n n R} (hQ : IsUnit Q.det)
    (hAB : A * Q = Q * B) :
    IsDiagonalizable A ↔ IsDiagonalizable B := by
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det Q).mpr hQ
  have hB : B = (↑u⁻¹ : Matrix n n R) * A * (u : Matrix n n R) := by
    calc
      B = (↑u⁻¹ : Matrix n n R) * ((u : Matrix n n R) * B) := by simp [← Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix n n R) * (A * (u : Matrix n n R)) := by rw [← hAB]
      _ = (↑u⁻¹ : Matrix n n R) * A * (u : Matrix n n R) := by rw [Matrix.mul_assoc]
  rw [hB, isDiagonalizable_conj_iff]

/-- Over a reduced commutative ring `R`, any matrix that is both diagonalizable and nilpotent is
zero. -/
theorem IsDiagonalizable.eq_zero_of_isNilpotent [IsReduced R] {A : Matrix n n R}
    (hA : IsDiagonalizable A) (hnil : IsNilpotent A) :
    A = 0 := by
  obtain ⟨P, d, hP⟩ := hA
  obtain ⟨k, hk⟩ := hnil
  have hconj_pow : ∀ m : ℕ,
      ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) ^ m =
        (↑P⁻¹ : Matrix n n R) * A ^ m * (P : Matrix n n R) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        (↑P⁻¹ : Matrix n n R) * A ^ m * (P : Matrix n n R) *
            ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) =
          (↑P⁻¹ : Matrix n n R) * A ^ m *
            ((P : Matrix n n R) * (↑P⁻¹ : Matrix n n R)) * A * (P : Matrix n n R) := by
          simp only [Matrix.mul_assoc]
        _ = (↑P⁻¹ : Matrix n n R) * (A ^ m * A) * (P : Matrix n n R) := by
          simp [Matrix.mul_assoc]
  have hdiag_pow : Matrix.diagonal (d ^ k) = 0 := by
    rw [← diagonal_pow, ← hP, hconj_pow k, hk, mul_zero, zero_mul]
  have hd : d = fun _ ↦ 0 := by
    funext i
    have hi : d i ^ k = 0 := by
      simpa [diagonal_apply] using congrFun (congrFun hdiag_pow i) i
    exact IsNilpotent.eq_zero ⟨k, hi⟩
  rw [hd, diagonal_zero] at hP
  calc
    A = (P : Matrix n n R) * ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) *
        (↑P⁻¹ : Matrix n n R) := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hP, mul_zero, zero_mul]

end CommRing

section SubmatrixEquiv

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

private lemma isDiagonalizable_submatrix_equiv {A : Matrix n n R} (hA : IsDiagonalizable A)
    (e : m ≃ n) :
    IsDiagonalizable (A.submatrix e e) := by
  obtain ⟨P, d, hP⟩ := hA
  let φ : Matrix n n R ≃+* Matrix m m R := (reindexAlgEquiv R R e.symm).toRingEquiv
  let P' : (Matrix m m R)ˣ := Units.map φ.toMonoidHom P
  refine ⟨P', d ∘ e, ?_⟩
  have hmul : (↑P'⁻¹ : Matrix m m R) * A.submatrix e e * (P' : Matrix m m R) =
      φ ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) := by
    change φ (↑P⁻¹ : Matrix n n R) * A.submatrix e e * φ (P : Matrix n n R) = _
    rw [map_mul, map_mul]
    rfl
  rw [hmul, hP]
  ext i j
  simp [φ, reindex_apply, submatrix_apply, diagonal_apply, e.injective.eq_iff]

/-- Reindexing rows and columns simultaneously along an equivalence `e : m ≃ n` preserves and
reflects diagonalizability. -/
theorem isDiagonalizable_submatrix_equiv_iff (A : Matrix n n R) (e : m ≃ n) :
    IsDiagonalizable (A.submatrix e e) ↔ IsDiagonalizable A := by
  refine ⟨fun h ↦ ?_, fun h ↦ isDiagonalizable_submatrix_equiv h e⟩
  simpa using isDiagonalizable_submatrix_equiv h e.symm

end SubmatrixEquiv

/-! ### Eigenbasis, eigenspace-spanning, and semisimplicity criteria over fields -/

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Over a field `K`, `A : Matrix n n K` is diagonalizable if and only if `n → K` admits a `K`-basis
`b` of eigenvectors of `A`. -/
theorem isDiagonalizable_iff_exists_basis (A : Matrix n n K) :
    IsDiagonalizable A ↔
      ∃ (b : Module.Basis n K (n → K)) (d : n → K), ∀ i, A *ᵥ b i = d i • b i := by
  let e₀ : Module.Basis n K (n → K) := Pi.basisFun K n
  constructor
  · rintro ⟨P, d, hP⟩
    have hAP : A * (P : Matrix n n K) = (P : Matrix n n K) * Matrix.diagonal d := by
      calc
        A * (P : Matrix n n K) =
            (P : Matrix n n K) * ((↑P⁻¹ : Matrix n n K) * A * (P : Matrix n n K)) := by
          simp [Matrix.mul_assoc]
        _ = (P : Matrix n n K) * Matrix.diagonal d := by rw [hP]
    let φ : (n → K) ≃ₗ[K] (n → K) :=
      LinearEquiv.ofLinearMap (P : Matrix n n K).mulVecLin (↑P⁻¹ : Matrix n n K).mulVecLin
        (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one])
        (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
    refine ⟨e₀.map φ, d, fun i ↦ ?_⟩
    have hbi : (e₀.map φ) i = (P : Matrix n n K) *ᵥ Pi.single i 1 := by
      simp [φ, e₀]
    have hdiag : Matrix.diagonal d *ᵥ (Pi.single i 1 : n → K) = d i • Pi.single i 1 := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [mulVec_diagonal, *]
    rw [hbi, mulVec_mulVec, hAP, ← mulVec_mulVec, hdiag, mulVec_smul]
  · rintro ⟨b, d, hb⟩
    let M : Matrix n n K := e₀.toMatrix b
    let Minv : Matrix n n K := b.toMatrix e₀
    let P : (Matrix n n K)ˣ :=
      ⟨M, Minv, e₀.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e₀⟩
    refine ⟨P, d, ?_⟩
    have hcol : ∀ j : n, M *ᵥ Pi.single j 1 = b j := by
      intro j
      ext r
      rw [mulVec_single_one]
      simp [M, e₀, Module.Basis.toMatrix_apply]
    have hAM : A * M = M * Matrix.diagonal d := by
      ext r j
      have hj := congrFun (hb j) r
      rw [← hcol j, mulVec_mulVec] at hj
      have h1 : ((A * M) *ᵥ Pi.single j 1) r = (A * M) r j := by
        rw [mulVec_single_one]
        rfl
      have h2 : (d j • (M *ᵥ Pi.single j 1)) r = (M * Matrix.diagonal d) r j := by
        rw [hcol j]
        simp [M, e₀, Module.Basis.toMatrix_apply, mul_diagonal, mul_comm]
      exact h1.symm.trans (hj.trans h2)
    calc
      (↑P⁻¹ : Matrix n n K) * A * (P : Matrix n n K) = Minv * (A * M) := by
        simp [P, Matrix.mul_assoc]
      _ = (Minv * M) * Matrix.diagonal d := by rw [hAM, Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [b.toMatrix_mul_toMatrix_flip e₀, one_mul]

/-- Over a field `K`, `A : Matrix n n K` is diagonalizable if and only if the eigenspaces of
`A.mulVecLin` span the entire space `n → K`. -/
theorem isDiagonalizable_iff_iSup_eigenspace_eq_top (A : Matrix n n K) :
    IsDiagonalizable A ↔ (⨆ μ : K, Module.End.eigenspace A.mulVecLin μ) = ⊤ := by
  rw [isDiagonalizable_iff_exists_basis]
  constructor
  · rintro ⟨b, d, hb⟩
    refine (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i ↦ ?_
    exact Submodule.mem_iSup_of_mem (d i) (Module.End.mem_eigenspace_iff.mpr (hb i))
  · intro hsup
    classical
    let s : Set (n → K) := ⋃ μ : K, (Module.End.eigenspace A.mulVecLin μ : Set (n → K))
    have hspan_s : Submodule.span K s = ⊤ := by
      rw [Submodule.span_iUnion]
      simpa using hsup
    have hfin : Module.Finite K (Submodule.span K s) := by
      rw [hspan_s]
      infer_instance
    obtain ⟨t, hts, ht_card, ht_span, ht_li⟩ := Submodule.exists_finset_span_eq_linearIndepOn K s
    rw [hspan_s] at ht_card ht_span
    have hcard_n : Fintype.card t = Fintype.card n := by
      rw [Fintype.card_coe, ht_card, finrank_top, Module.finrank_pi]
    let e : n ≃ t := (Fintype.equivOfCardEq hcard_n).symm
    have hli_v : LinearIndependent K (fun i : n ↦ (e i : n → K)) := by
      have hli_coe : LinearIndependent K ((↑) : t → n → K) := by
        simpa [LinearIndepOn] using ht_li
      exact hli_coe.comp e e.injective
    have hspan_v : ⊤ ≤ Submodule.span K (Set.range fun i : n ↦ (e i : n → K)) := by
      have hrange : (Set.range fun i : n ↦ (e i : n → K)) = (t : Set (n → K)) := by
        ext x
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      rw [hrange, ht_span]
    let b : Module.Basis n K (n → K) := Module.Basis.mk hli_v hspan_v
    have hmem : ∀ i : n, ∃ μ : K, A *ᵥ b i = μ • b i := by
      intro i
      have hi : (e i : n → K) ∈ s := hts (e i).property
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hi
      exact ⟨μ, by simpa [b, Module.End.mem_eigenspace_iff] using hμ⟩
    choose d hd using hmem
    exact ⟨b, d, hd⟩

/-- Over any field `K`, if `A : Matrix n n K` is diagonalizable, then `A.mulVecLin` is a semisimple
linear endomorphism of `n → K`. -/
theorem IsDiagonalizable.isSemisimple {A : Matrix n n K} (hA : IsDiagonalizable A) :
    Module.End.IsSemisimple A.mulVecLin := by
  classical
  obtain ⟨P, d, hP⟩ := hA
  let fA : Module.End K (n → K) := A.mulVecLin
  let fD : Module.End K (n → K) := (Matrix.diagonal d).mulVecLin
  have hdiag_ss : fD.IsSemisimple := by
    let S : Finset K := Finset.univ.image d
    let p : K[X] := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
    have hp_sq : Squarefree p := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a _ b _ hab ↦ ?_) (fun c _ ↦ ?_)
      · exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 (a - b) (sub_ne_zero.mpr hab))).isRelPrime
      · exact (Polynomial.irreducible_X_sub_C c).squarefree
    have hp_ann : Polynomial.aeval fD p = 0 := by
      let δ : (n → K) →ₐ[K] Module.End K (n → K) :=
        Matrix.toLinAlgEquiv'.toAlgHom.comp
          { Matrix.diagonalRingHom n K with
            commutes' := fun c ↦ by
              ext i j
              rcases eq_or_ne i j with rfl | hij <;>
                simp [Algebra.algebraMap_eq_smul_one, *] }
      have hδ : fD = δ d := rfl
      rw [hδ, Polynomial.aeval_algHom_apply δ]
      suffices Polynomial.aeval d p = 0 by rw [this, map_zero]
      ext i
      simp only [p, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Pi.zero_apply,
        Finset.prod_apply, Pi.sub_apply, Algebra.algebraMap_eq_smul_one, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, mul_one]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (sub_self _)
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp_sq hp_ann
  let e : (n → K) ≃ₗ[K] (n → K) :=
    LinearEquiv.ofLinearMap (P : Matrix n n K).mulVecLin (↑P⁻¹ : Matrix n n K).mulVecLin
      (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one])
      (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
  have hintertwine : e.toLinearMap ∘ₗ fD = fA ∘ₗ e.toLinearMap := by
    change (P : Matrix n n K).mulVecLin ∘ₗ (Matrix.diagonal d).mulVecLin =
      A.mulVecLin ∘ₗ (P : Matrix n n K).mulVecLin
    rw [← mulVecLin_mul, ← mulVecLin_mul, ← hP]
    congr 1
    simp [Matrix.mul_assoc]
  exact (e.isSemisimple_iff fD fA hintertwine).mp hdiag_ss

/-- Over an algebraically closed field `K`, a square matrix `A : Matrix n n K` is diagonalizable if
and only if its left-multiplication endomorphism `A.mulVecLin` is semisimple. -/
theorem isDiagonalizable_iff_isSemisimple [IsAlgClosed K] (A : Matrix n n K) :
    IsDiagonalizable A ↔ Module.End.IsSemisimple A.mulVecLin :=
  ⟨IsDiagonalizable.isSemisimple,
    fun hss ↦ (isDiagonalizable_iff_iSup_eigenspace_eq_top A).mpr hss.iSup_eigenspace_eq_top⟩

end Field

/-! ### Block-diagonal diagonalizability criteria over fields -/

section Blocks

private lemma iSup_eigenspace_eq_top_of_surjective_intertwine {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : Module.End K V} {g : Module.End K W} (π : V →ₗ[K] W) (hsurj : Function.Surjective π)
    (hπ : ∀ z, π (f z) = g (π z)) (hf : (⨆ μ : K, f.eigenspace μ) = ⊤) :
    (⨆ μ : K, g.eigenspace μ) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w ∈ Submodule.map π (⊤ : Submodule K V) := by
    obtain ⟨v, rfl⟩ := hsurj w
    exact ⟨v, Submodule.mem_top, rfl⟩
  rw [← hf, Submodule.map_iSup] at hw
  have hle : (⨆ μ : K, Submodule.map π (f.eigenspace μ)) ≤ ⨆ μ : K, g.eigenspace μ := by
    refine iSup_mono fun μ ↦ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hz
    rw [Module.End.mem_eigenspace_iff, ← hπ, hz, map_smul]
  exact hle hw

/-- Over a field `K`, a two-block diagonal matrix `Matrix.fromBlocks A 0 0 B` is diagonalizable if
and only if both `A` and `B` are diagonalizable. -/
theorem isDiagonalizable_fromBlocks_zero_iff {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Field K] (A : Matrix m m K) (B : Matrix n n K) :
    IsDiagonalizable (Matrix.fromBlocks A 0 0 B) ↔ IsDiagonalizable A ∧ IsDiagonalizable B := by
  constructor
  · intro hAB
    have hsup := (isDiagonalizable_iff_iSup_eigenspace_eq_top (Matrix.fromBlocks A 0 0 B)).mp hAB
    let π₁ : (m ⊕ n → K) →ₗ[K] (m → K) :=
      { toFun := fun z i ↦ z (Sum.inl i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let π₂ : (m ⊕ n → K) →ₗ[K] (n → K) :=
      { toFun := fun z j ↦ z (Sum.inr j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsurj₁ : Function.Surjective π₁ := fun v ↦ ⟨Sum.elim v 0, rfl⟩
    have hsurj₂ : Function.Surjective π₂ := fun w ↦ ⟨Sum.elim 0 w, rfl⟩
    have hint₁ : ∀ z, π₁ ((Matrix.fromBlocks A 0 0 B).mulVecLin z) = A.mulVecLin (π₁ z) := by
      intro z
      ext i
      simp [π₁, mulVec, dotProduct, Fintype.sum_sum_type]
    have hint₂ : ∀ z, π₂ ((Matrix.fromBlocks A 0 0 B).mulVecLin z) = B.mulVecLin (π₂ z) := by
      intro z
      ext j
      simp [π₂, mulVec, dotProduct, Fintype.sum_sum_type]
    exact ⟨(isDiagonalizable_iff_iSup_eigenspace_eq_top A).mpr
        (iSup_eigenspace_eq_top_of_surjective_intertwine π₁ hsurj₁ hint₁ hsup),
      (isDiagonalizable_iff_iSup_eigenspace_eq_top B).mpr
        (iSup_eigenspace_eq_top_of_surjective_intertwine π₂ hsurj₂ hint₂ hsup)⟩
  · rintro ⟨⟨PA, dA, hPA⟩, ⟨PB, dB, hPB⟩⟩
    let Pmat : Matrix (m ⊕ n) (m ⊕ n) K :=
      Matrix.fromBlocks (PA : Matrix m m K) 0 0 (PB : Matrix n n K)
    let Pinv : Matrix (m ⊕ n) (m ⊕ n) K :=
      Matrix.fromBlocks (↑PA⁻¹ : Matrix m m K) 0 0 (↑PB⁻¹ : Matrix n n K)
    let P : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ :=
      ⟨Pmat, Pinv, by simp [Pmat, Pinv, fromBlocks_multiply, fromBlocks_one],
        by simp [Pmat, Pinv, fromBlocks_multiply, fromBlocks_one]⟩
    refine ⟨P, Sum.elim dA dB, ?_⟩
    change Pinv * Matrix.fromBlocks A 0 0 B * Pmat = Matrix.diagonal (Sum.elim dA dB)
    have hmul : Pinv * Matrix.fromBlocks A 0 0 B * Pmat =
        Matrix.fromBlocks ((↑PA⁻¹ : Matrix m m K) * A * (PA : Matrix m m K)) 0 0
          ((↑PB⁻¹ : Matrix n n K) * B * (PB : Matrix n n K)) := by
      simp [Pmat, Pinv, fromBlocks_multiply]
    rw [hmul, hPA, hPB, fromBlocks_diagonal]

/-- Over a field `K`, a finite indexed block-diagonal matrix `Matrix.blockDiagonal' M` is
diagonalizable if and only if every block `M i` is diagonalizable. -/
theorem isDiagonalizable_blockDiagonal'_iff {ι K : Type*} {m : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [Field K]
    (M : ∀ i : ι, Matrix (m i) (m i) K) :
    IsDiagonalizable (Matrix.blockDiagonal' M) ↔ ∀ i, IsDiagonalizable (M i) := by
  constructor
  · intro hM i
    have hsup := (isDiagonalizable_iff_iSup_eigenspace_eq_top (Matrix.blockDiagonal' M)).mp hM
    let π : ((Σ j, m j) → K) →ₗ[K] (m i → K) :=
      { toFun := fun z k ↦ z ⟨i, k⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsurj : Function.Surjective π := by
      intro v
      refine ⟨fun ⟨j, k⟩ ↦ if h : j = i then v (h ▸ k) else 0, ?_⟩
      ext k
      simp [π]
    have hint : ∀ z, π ((Matrix.blockDiagonal' M).mulVecLin z) = (M i).mulVecLin (π z) := by
      intro z
      ext k
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, mulVecLin_apply, mulVec, dotProduct,
        ← Finset.univ_sigma_univ, Finset.sum_sigma]
      rw [Fintype.sum_eq_single i]
      · simp
      · intro j hji
        exact Finset.sum_eq_zero fun l _ ↦ by
          rw [blockDiagonal'_apply_ne M k l hji.symm, zero_mul]
    exact (isDiagonalizable_iff_iSup_eigenspace_eq_top (M i)).mpr
      (iSup_eigenspace_eq_top_of_surjective_intertwine π hsurj hint hsup)
  · intro hM
    choose P d hPd using hM
    let Punit : (∀ i, Matrix (m i) (m i) K)ˣ :=
      ⟨fun i ↦ (P i : Matrix (m i) (m i) K), fun i ↦ (↑(P i)⁻¹ : Matrix (m i) (m i) K),
        funext fun i ↦ Units.mul_inv (P i), funext fun i ↦ Units.inv_mul (P i)⟩
    let Q : (Matrix (Σ i, m i) (Σ i, m i) K)ˣ :=
      Units.map (blockDiagonal'RingHom m K).toMonoidHom Punit
    refine ⟨Q, fun x ↦ d x.1 x.2, ?_⟩
    change blockDiagonal' (fun i ↦ (↑(P i)⁻¹ : Matrix (m i) (m i) K)) * blockDiagonal' M *
        blockDiagonal' (fun i ↦ (P i : Matrix (m i) (m i) K)) =
      Matrix.diagonal (fun x : Σ i, m i ↦ d x.1 x.2)
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_diagonal]
    congr 1
    funext i
    exact hPd i

end Blocks

/-! ### Sharp `2 × 2` criterion over algebraically closed fields (`2 ≠ 0`) -/

section FinTwo

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field `K` in which `(2 : K) ≠ 0`, a `2 × 2` matrix
`M : Matrix (Fin 2) (Fin 2) K` is diagonalizable if and only if either `M` is a scalar matrix or
its characteristic discriminant `(M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0` is nonzero. -/
theorem isDiagonalizable_fin_two_iff (h2 : (2 : K) ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    IsDiagonalizable M ↔
      (∃ c : K, M = Matrix.scalar (Fin 2) c) ∨
        (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 ≠ 0 := by
  set a : K := M 0 0
  set b : K := M 0 1
  set c : K := M 1 0
  set d : K := M 1 1
  set Δ : K := (a - d) ^ 2 + 4 * b * c
  constructor
  · intro hM
    by_cases hΔ : Δ = 0
    · left
      let μ : K := (a + d) / 2
      let N : Matrix (Fin 2) (Fin 2) K := M - μ • (1 : Matrix (Fin 2) (Fin 2) K)
      have hN_diag : IsDiagonalizable N :=
        (isDiagonalizable_sub_smul_one_iff M μ).mpr hM
      have hN00 : N 0 0 = a - μ := by simp [N, a]
      have hN01 : N 0 1 = b := by simp [N, b]
      have hN10 : N 1 0 = c := by simp [N, c]
      have hN11 : N 1 1 = d - μ := by simp [N, d]
      have hN_sq : N ^ 2 = 0 := by
        rw [sq]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hN00, hN01, hN10, hN11, μ]
        · field_simp [h2]
          linear_combination hΔ
        · field_simp [h2]
          ring
        · field_simp [h2]
          ring
        · field_simp [h2]
          linear_combination hΔ
      have hN_zero : M - μ • (1 : Matrix (Fin 2) (Fin 2) K) = 0 :=
        IsDiagonalizable.eq_zero_of_isNilpotent hN_diag ⟨2, hN_sq⟩
      refine ⟨μ, ?_⟩
      rw [sub_eq_zero.mp hN_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · exact Or.inr hΔ
  · rintro (⟨μ, rfl⟩ | hΔ)
    · exact isDiagonalizable_scalar μ
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq Δ zero_lt_two
      have hs_ne : s ≠ 0 := by
        rintro rfl
        exact hΔ (by simpa using hs.symm)
      by_cases hb : b ≠ 0
      · let μ₁ : K := (a + d + s) / 2
        let μ₂ : K := (a + d - s) / 2
        let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![b, b], ![μ₁ - a, μ₂ - a]]
        rw [isDiagonalizable_iff_exists_isUnit_det]
        refine ⟨P, ![μ₁, μ₂], ?_, ?_⟩
        · refine IsUnit.mk0 P.det ?_
          rw [det_fin_two]
          have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = -b * s := by
            simp only [P, of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, μ₁, μ₂]
            field_simp [h2]
            ring
          rw [hdet]
          exact mul_ne_zero (neg_ne_zero.mpr hb) hs_ne
        · ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal]
          fin_cases i <;> fin_cases j <;>
            simp only [P, of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, Fin.mk_one, a, b, d, μ₁, μ₂]
          · ring
          · ring
          · change c * b + d * ((a + d + s) / 2 - a) = ((a + d + s) / 2 - a) * ((a + d + s) / 2)
            field_simp [h2]
            linear_combination -hs
          · change c * b + d * ((a + d - s) / 2 - a) = ((a + d - s) / 2 - a) * ((a + d - s) / 2)
            field_simp [h2]
            linear_combination -hs
      · push Not at hb
        by_cases hc : c ≠ 0
        · have had : a - d ≠ 0 := by
            intro had0
            apply hΔ
            simp [Δ, hb, had0]
          let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a - d, 0], ![c, 1]]
          rw [isDiagonalizable_iff_exists_isUnit_det]
          refine ⟨P, ![a, d], ?_, ?_⟩
          · refine IsUnit.mk0 P.det ?_
            simpa [P, det_fin_two] using had
          · ext i j
            rw [Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal]
            fin_cases i <;> fin_cases j <;>
              simp only [P, of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, Fin.mk_one]
            · change a * (a - d) + b * c = (a - d) * a
              rw [hb]
              ring
            · change a * 0 + b * 1 = 0 * d
              rw [hb]
              ring
            · change c * (a - d) + d * c = c * a
              ring
            · change c * 0 + d * 1 = 1 * d
              ring
        · push Not at hc
          have hdiag : M.IsDiag := by
            intro i j hij
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact hb
            · exact hc
            · exact absurd rfl hij
          exact IsDiag.isDiagonalizable hdiag

/-- Over an algebraically closed field `K` in which `(2 : K) ≠ 0`, a `2 × 2` matrix `M` with at
least one nonzero off-diagonal entry (`M 0 1 ≠ 0 ∨ M 1 0 ≠ 0`) is diagonalizable if and only if
`(M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 ≠ 0`. -/
theorem isDiagonalizable_fin_two_of_offDiag_ne_zero (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) K} (hoff : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0) :
    IsDiagonalizable M ↔ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 ≠ 0 := by
  rw [isDiagonalizable_fin_two_iff h2 M]
  refine ⟨fun h ↦ h.elim (fun ⟨μ, hμ⟩ ↦ ?_) id, Or.inr⟩
  rcases hoff with h01 | h10
  · exact absurd (by simpa using congrFun (congrFun hμ 0) 1) h01
  · exact absurd (by simpa using congrFun (congrFun hμ 1) 0) h10

end FinTwo

/-! ### Concrete `2 × 2` witnesses over `ℚ` and `ℂ` -/

section Witnesses

/-- The `2 × 2` nilpotent Jordan block over `ℚ` is not diagonalizable. -/
theorem not_isDiagonalizable_jordan_fin_two_rat :
    ¬IsDiagonalizable (Matrix.of ![![(0 : ℚ), 1], ![0, 0]]) := by
  intro h
  have hsq : (Matrix.of ![![(0 : ℚ), 1], ![0, 0]]) ^ 2 = 0 := by
    rw [sq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp
  have h0 := IsDiagonalizable.eq_zero_of_isNilpotent h ⟨2, hsq⟩
  have h01 : (Matrix.of ![![(0 : ℚ), 1], ![0, 0]]) 0 1 = 0 := by rw [h0]; rfl
  norm_num at h01

/-- The `2 × 2` elementary shear matrix `![![1, 1], ![0, 1]]` over `ℚ` is not diagonalizable. -/
theorem not_isDiagonalizable_shear_fin_two_rat :
    ¬IsDiagonalizable (Matrix.of ![![(1 : ℚ), 1], ![0, 1]]) := by
  intro h
  have hsub : Matrix.of ![![(1 : ℚ), 1], ![0, 1]] - (1 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of ![![(0 : ℚ), 1], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hj := (isDiagonalizable_sub_smul_one_iff (Matrix.of ![![(1 : ℚ), 1], ![0, 1]]) 1).mpr h
  rw [hsub] at hj
  exact not_isDiagonalizable_jordan_fin_two_rat hj

private lemma sq_nilpotent_symm_fin_two_complex :
    (Matrix.of ![![2 * Complex.I, 2], ![2, -2 * Complex.I]]) ^ 2 = 0 := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, Fin.mk_one]
  · calc
      2 * Complex.I * (2 * Complex.I) + 2 * 2 = 4 * Complex.I ^ 2 + 4 := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  · ring
  · ring
  · calc
      2 * 2 + -2 * Complex.I * (-2 * Complex.I) = 4 + 4 * Complex.I ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num

/-- The `2 × 2` complex symmetric matrix `![![2i, 2], ![2, -2i]]` is not diagonalizable over `ℂ`.
-/
theorem not_isDiagonalizable_nilpotent_symm_fin_two_complex :
    ¬IsDiagonalizable (Matrix.of ![![2 * Complex.I, 2], ![2, -2 * Complex.I]]) := by
  intro h
  have h0 := IsDiagonalizable.eq_zero_of_isNilpotent h ⟨2, sq_nilpotent_symm_fin_two_complex⟩
  have h01 : (Matrix.of ![![2 * Complex.I, 2], ![2, -2 * Complex.I]]) 0 1 = 0 := by
    rw [h0]; rfl
  norm_num at h01

/-- Joint witness confirming that `Matrix.of ![![2 * Complex.I, 2], ![2, -2 * Complex.I]]` is
complex symmetric, nonzero, nilpotent of index `2`, and not diagonalizable over `ℂ`. -/
theorem isSymm_and_sq_eq_zero_nilpotent_symm_fin_two_complex :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![2 * Complex.I, 2], ![2, -2 * Complex.I]]
    M.IsSymm ∧ M ≠ 0 ∧ M ^ 2 = 0 ∧ ¬IsDiagonalizable M := by
  refine ⟨?_, ?_, sq_nilpotent_symm_fin_two_complex,
    not_isDiagonalizable_nilpotent_symm_fin_two_complex⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h0
    have h01 : (Matrix.of ![![2 * Complex.I, 2], ![2, -2 * Complex.I]]) 0 1 = 0 := by
      rw [h0]; rfl
    norm_num at h01

/-- The non-diagonal `2 × 2` all-ones matrix `![![1, 1], ![1, 1]]` is diagonalizable over `ℚ`. -/
theorem isDiagonalizable_ones_fin_two_rat :
    IsDiagonalizable (Matrix.of ![![(1 : ℚ), 1], ![1, 1]]) := by
  rw [isDiagonalizable_iff_exists_isUnit_det]
  refine ⟨Matrix.of ![![(1 : ℚ), 1], ![1, -1]], ![(2 : ℚ), 0], ?_, ?_⟩
  · refine IsUnit.mk0 _ ?_
    rw [det_fin_two]
    norm_num
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num

/-- The `2 × 2` all-ones matrix over `ℚ` is genuinely non-diagonal. -/
theorem not_isDiag_ones_fin_two_rat :
    ¬(Matrix.of ![![(1 : ℚ), 1], ![1, 1]]).IsDiag := by
  intro h
  have h01 : (Matrix.of ![![(1 : ℚ), 1], ![1, 1]]) 0 1 = 0 := h (by decide)
  norm_num at h01

end Witnesses

end PaperLib.Matrix
