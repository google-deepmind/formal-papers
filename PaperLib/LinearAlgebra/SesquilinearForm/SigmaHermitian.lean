module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.LinearAlgebra.SesquilinearForm.EpsilonHermitian
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Inverse

/-!
# Congruence Diagonalization of `σ`-Hermitian Matrices and Gram Differences

This module develops matrix theory for `σ`-Hermitian matrices over rings and fields in arbitrary
characteristic, bridging `PaperLib.LinearAlgebra.SesquilinearForm.EpsilonHermitian` with
block-partitioned matrix rank factorization and finite-field Galois norm surjectivity:

1. **`σ`-conjugate transpose, `σ`-Hermitian matrices, and congruence (`Matrix.sigmaConjTranspose`,
   `Matrix.IsSigmaHermitian`, `Matrix.hermitianAddSubgroup`, `Matrix.hermitianSubmodule`,
   `Matrix.sigmaCongruence`)**: additive and fixed-subfield submodule structure of `σ`-Hermitian
   matrices, congruence permanence, and rank invariance under unit congruence.
2. **Hermitian quadratic evaluation (`Matrix.hermitianFormEval`)**: evaluation
   `w ↦ (σ ∘ w) ⬝ᵥ (h *ᵥ w)`, membership in the fixed subfield `σ.eqLocusField (RingHom.id E)`
   when `σ` is involutive and `h` is `σ`-Hermitian, congruence covariance, and diagonal polarization
   bridges when `σ ≠ RingHom.id E`.
3. **Rank-one Hermitian matrices and Gram matrices (`Matrix.rankOneHermitian`,
   `Matrix.hermitianGram`)**: trace duality `(rankOneHermitian σ u * A).trace = (σ ∘ u) ⬝ᵥ
   (A *ᵥ u)`, congruence invariance, rank determination, and decomposition of Gram matrices into
   sums of rank-one `σ`-Hermitian matrices.
4. **Characteristic-free Gram and disjoint-span difference ranks
   (`Matrix.hermitianGram_sub_eq_fromCols_mul`, `Matrix.rank_hermitianGram_of_rank_eq_card`,
   `Matrix.rank_hermitianGram_sub`, `Matrix.rank_hermitianGram_sub_eq_two_mul`)**: block-diagonal
   factorization `hermitianGram σ M₁ - hermitianGram σ M₂ = [M₁ M₂] * block(I, -I) * [M₁ M₂]ᴴ[σ]`
   and exact rank `|r₁| + |r₂|` (in particular `2 * |r|`) whenever `M₁, M₂` have full column rank
   and disjoint column spaces, valid in every characteristic including characteristic `2`.
5. **Canonical congruence diagonalization over finite fields (`Matrix.canonicalHermitianProj`,
   `Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj`)**: combining orthogonal
   diagonalization (`LinearMap.IsSymm.exists_isOrthoᵢ_finBasis_of_ne_id`) with finite-field norm
   surjectivity over `σ.eqLocusField (RingHom.id E)` to bring every `σ`-Hermitian matrix with
   `σ` involutive and `σ ≠ RingHom.id E` to `diag(I_k, 0_{n-k})` (`k = h.rank`) by unit
   congruence, together with nontrivial `Fin 2` witnesses over `GaloisField 2 2`.

## Main declarations

* `Matrix.sigmaConjTranspose`: `σ`-conjugate transpose `(A.map σ)ᵀ`.
* `Matrix.IsSigmaHermitian`: predicate `A.sigmaConjTranspose σ = A`.
* `Matrix.hermitianAddSubgroup`, `Matrix.hermitianSubmodule`: additive subgroup and
  `σ.eqLocusField (RingHom.id E)`-submodule of `σ`-Hermitian matrices.
* `Matrix.sigmaCongruence`, `Matrix.IsSigmaHermitian.sigmaCongruence`,
  `Matrix.rank_sigmaCongruence_of_isUnit`: `σ`-congruence `Pᴴ[σ] * h * P`, permanence of
  `σ`-Hermiticity, and rank preservation under unit congruence.
* `Matrix.hermitianFormEval`, `Matrix.hermitianFormEval_mem_eqLocusField`,
  `Matrix.hermitianFormEval_sigmaCongruence`: quadratic form evaluation, fixed-subfield membership,
  and congruence covariance.
* `Matrix.rankOneHermitian`, `Matrix.trace_rankOneHermitian_mul`, `Matrix.hermitianGram`,
  `Matrix.hermitianGram_eq_sum_rankOneHermitian`: rank-one `σ`-Hermitian matrices, trace duality,
  and Gram matrices.
* `Matrix.hermitianGram_sub_eq_fromCols_mul`, `Matrix.rank_hermitianGram_of_rank_eq_card`,
  `Matrix.rank_hermitianGram_sub`, `Matrix.rank_hermitianGram_sub_eq_two_mul`: characteristic-free
  Gram and disjoint-span Gram-difference rank theorems.
* `Matrix.canonicalHermitianProj`, `Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj`:
  canonical diagonal projector `diag(I_k, 0_{n-k})` and finite-field congruence diagonalization.
* `Matrix.exists_isSigmaHermitian_fin_two_galoisField_two_two`,
  `Matrix.exists_not_isSigmaHermitian_fin_two`: characteristic-`2` positive and negative witnesses.
-/

@[expose] public section

namespace Matrix

/-! ### Section 1: `σ`-Conjugate Transpose, `σ`-Hermitian Matrices, and Congruence -/

section SigmaConjTranspose

variable {m n k R S : Type*}

/-- The **`σ`-conjugate transpose** `(A.map σ)ᵀ` of a matrix `A : Matrix m n R` under
`σ : R → S`. -/
def sigmaConjTranspose (σ : R → S) (A : Matrix m n R) : Matrix n m S :=
  (A.map σ)ᵀ

theorem sigmaConjTranspose_def (σ : R → S) (A : Matrix m n R) :
    A.sigmaConjTranspose σ = (A.map σ)ᵀ := rfl

@[simp, grind =]
theorem sigmaConjTranspose_apply (σ : R → S) (A : Matrix m n R) (i : n) (j : m) :
    A.sigmaConjTranspose σ i j = σ (A j i) := rfl

@[simp]
theorem sigmaConjTranspose_zero [NonAssocSemiring R] [NonAssocSemiring S] (σ : R →+* S) :
    (0 : Matrix m n R).sigmaConjTranspose σ = 0 := by ext i j; simp

@[simp]
theorem sigmaConjTranspose_one [DecidableEq n] [NonAssocSemiring R] [NonAssocSemiring S]
    (σ : R →+* S) : (1 : Matrix n n R).sigmaConjTranspose σ = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

@[simp]
theorem sigmaConjTranspose_add [NonAssocSemiring R] [NonAssocSemiring S] (σ : R →+* S)
    (A B : Matrix m n R) :
    (A + B).sigmaConjTranspose σ = A.sigmaConjTranspose σ + B.sigmaConjTranspose σ := by
  ext i j; simp

@[simp]
theorem sigmaConjTranspose_neg [NonAssocRing R] [NonAssocRing S] (σ : R →+* S)
    (A : Matrix m n R) : (-A).sigmaConjTranspose σ = -A.sigmaConjTranspose σ := by ext i j; simp

@[simp]
theorem sigmaConjTranspose_sub [NonAssocRing R] [NonAssocRing S] (σ : R →+* S)
    (A B : Matrix m n R) :
    (A - B).sigmaConjTranspose σ = A.sigmaConjTranspose σ - B.sigmaConjTranspose σ := by
  ext i j; simp

@[simp]
theorem sigmaConjTranspose_smul [NonAssocSemiring R] [NonAssocSemiring S] (σ : R →+* S)
    (c : R) (A : Matrix m n R) : (c • A).sigmaConjTranspose σ = σ c • A.sigmaConjTranspose σ := by
  ext i j; simp

@[simp]
theorem sigmaConjTranspose_mul [Fintype n] [CommSemiring R] [CommSemiring S] (σ : R →+* S)
    (A : Matrix m n R) (B : Matrix n k R) :
    (A * B).sigmaConjTranspose σ = B.sigmaConjTranspose σ * A.sigmaConjTranspose σ := by
  rw [sigmaConjTranspose_def, Matrix.map_mul, transpose_mul]; rfl

@[simp]
theorem sigmaConjTranspose_sigmaConjTranspose {σ : R → R} (hσ : Function.Involutive σ)
    (A : Matrix m n R) : (A.sigmaConjTranspose σ).sigmaConjTranspose σ = A := by
  ext i j; simp [hσ (A i j)]

@[simp]
theorem sigmaConjTranspose_diagonal [DecidableEq n] [NonAssocSemiring R] [NonAssocSemiring S]
    (σ : R →+* S) (d : n → R) : (diagonal d).sigmaConjTranspose σ = diagonal (σ ∘ d) := by
  rw [sigmaConjTranspose_def, diagonal_map (map_zero σ), diagonal_transpose]; rfl

@[simp]
theorem rank_sigmaConjTranspose {E : Type*} [Finite m] [Finite n] [Field E] (σ : E →+* E)
    (A : Matrix m n E) : (A.sigmaConjTranspose σ).rank = A.rank := by
  rw [sigmaConjTranspose_def, rank_transpose, rank_map]

/-- If `A` is a unit matrix over a commutative semiring, then `A.sigmaConjTranspose σ` is also a
unit for any ring homomorphism `σ : R →+* R`. -/
theorem IsUnit.sigmaConjTranspose [Fintype n] [DecidableEq n] [CommSemiring R] (σ : R →+* R)
    {A : Matrix n n R} (hA : IsUnit A) : IsUnit (A.sigmaConjTranspose σ) := by
  refine isUnit_iff_exists_inv.mpr ⟨(↑hA.unit⁻¹ : Matrix n n R).sigmaConjTranspose σ, ?_⟩
  rw [← sigmaConjTranspose_mul, hA.val_inv_mul, sigmaConjTranspose_one]

end SigmaConjTranspose

section IsSigmaHermitian

variable {m n R : Type*}

/-- A square matrix `A : Matrix n n R` is **`σ`-Hermitian** when `A.sigmaConjTranspose σ = A`. -/
def IsSigmaHermitian (σ : R → R) (A : Matrix n n R) : Prop :=
  A.sigmaConjTranspose σ = A

theorem isSigmaHermitian_def (σ : R → R) (A : Matrix n n R) :
    A.IsSigmaHermitian σ = (A.sigmaConjTranspose σ = A) := rfl

@[grind =]
theorem isSigmaHermitian_iff (σ : R → R) (A : Matrix n n R) :
    A.IsSigmaHermitian σ ↔ A.sigmaConjTranspose σ = A := Iff.rfl

theorem IsSigmaHermitian.eq {σ : R → R} {A : Matrix n n R} (hA : A.IsSigmaHermitian σ) :
    A.sigmaConjTranspose σ = A := hA

theorem IsSigmaHermitian.ext {σ : R → R} {A : Matrix n n R} (h : ∀ i j, σ (A j i) = A i j) :
    A.IsSigmaHermitian σ := Matrix.ext h

theorem IsSigmaHermitian.apply {σ : R → R} {A : Matrix n n R} (hA : A.IsSigmaHermitian σ)
    (i j : n) : σ (A j i) = A i j := congrFun (congrFun hA i) j

theorem IsSigmaHermitian.ext_iff (σ : R → R) (A : Matrix n n R) :
    A.IsSigmaHermitian σ ↔ ∀ i j, σ (A j i) = A i j :=
  ⟨IsSigmaHermitian.apply, IsSigmaHermitian.ext⟩

@[simp]
theorem isSigmaHermitian_zero [NonAssocSemiring R] (σ : R →+* R) :
    (0 : Matrix n n R).IsSigmaHermitian σ := sigmaConjTranspose_zero σ

@[simp]
theorem isSigmaHermitian_one [DecidableEq n] [NonAssocSemiring R] (σ : R →+* R) :
    (1 : Matrix n n R).IsSigmaHermitian σ := sigmaConjTranspose_one σ

@[simp]
theorem isSigmaHermitian_diagonal_iff [DecidableEq n] [NonAssocSemiring R] (σ : R →+* R)
    (d : n → R) : (diagonal d).IsSigmaHermitian σ ↔ ∀ i, σ (d i) = d i := by
  rw [isSigmaHermitian_iff, sigmaConjTranspose_diagonal]
  refine ⟨fun h i ↦ ?_, fun h ↦ congrArg diagonal (funext h)⟩
  simpa only [diagonal_apply_eq, Function.comp_apply] using congrFun (congrFun h i) i

theorem IsSigmaHermitian.add [NonAssocSemiring R] {σ : R →+* R} {A B : Matrix n n R}
    (hA : A.IsSigmaHermitian σ) (hB : B.IsSigmaHermitian σ) : (A + B).IsSigmaHermitian σ := by
  rw [isSigmaHermitian_iff, sigmaConjTranspose_add, hA.eq, hB.eq]

theorem IsSigmaHermitian.neg [NonAssocRing R] {σ : R →+* R} {A : Matrix n n R}
    (hA : A.IsSigmaHermitian σ) : (-A).IsSigmaHermitian σ := by
  rw [isSigmaHermitian_iff, sigmaConjTranspose_neg, hA.eq]

theorem IsSigmaHermitian.sub [NonAssocRing R] {σ : R →+* R} {A B : Matrix n n R}
    (hA : A.IsSigmaHermitian σ) (hB : B.IsSigmaHermitian σ) : (A - B).IsSigmaHermitian σ := by
  rw [isSigmaHermitian_iff, sigmaConjTranspose_sub, hA.eq, hB.eq]

theorem IsSigmaHermitian.smul_of_map_eq [NonAssocSemiring R] {σ : R →+* R} {A : Matrix n n R}
    (hA : A.IsSigmaHermitian σ) {c : R} (hc : σ c = c) : (c • A).IsSigmaHermitian σ := by
  rw [isSigmaHermitian_iff, sigmaConjTranspose_smul, hc, hA.eq]

theorem IsSigmaHermitian.transpose {σ : R → R} {A : Matrix n n R} (hA : A.IsSigmaHermitian σ) :
    Aᵀ.IsSigmaHermitian σ := IsSigmaHermitian.ext fun i j ↦ hA.apply j i

@[simp]
theorem isSigmaHermitian_transpose_iff (σ : R → R) (A : Matrix n n R) :
    Aᵀ.IsSigmaHermitian σ ↔ A.IsSigmaHermitian σ :=
  ⟨fun h ↦ IsSigmaHermitian.ext fun i j ↦ h.apply j i, IsSigmaHermitian.transpose⟩

theorem IsSigmaHermitian.submatrix {σ : R → R} {A : Matrix n n R} (hA : A.IsSigmaHermitian σ)
    (f : m → n) : (A.submatrix f f).IsSigmaHermitian σ :=
  IsSigmaHermitian.ext fun i j ↦ hA.apply (f i) (f j)

@[simp]
theorem isSigmaHermitian_submatrix_equiv (σ : R → R) (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsSigmaHermitian σ ↔ A.IsSigmaHermitian σ :=
  ⟨fun h ↦ by simpa only [submatrix_submatrix, e.self_comp_symm, submatrix_id_id] using
    h.submatrix e.symm, fun h ↦ h.submatrix e⟩

@[simp]
theorem isSigmaHermitian_sigmaConjTranspose_iff {σ : R → R} (hσ : Function.Involutive σ)
    (A : Matrix n n R) : (A.sigmaConjTranspose σ).IsSigmaHermitian σ ↔ A.IsSigmaHermitian σ := by
  rw [isSigmaHermitian_iff, sigmaConjTranspose_sigmaConjTranspose hσ, isSigmaHermitian_iff, eq_comm]

@[simp]
theorem isSigmaHermitian_id_iff (A : Matrix n n R) : A.IsSigmaHermitian id ↔ A.IsSymm := by
  rw [isSigmaHermitian_iff, sigmaConjTranspose_def, Matrix.map_id, IsSymm]

theorem isSigmaHermitian_ringHom_id_iff [NonAssocSemiring R] (A : Matrix n n R) :
    A.IsSigmaHermitian (RingHom.id R) ↔ A.IsSymm := isSigmaHermitian_id_iff A

end IsSigmaHermitian

section Subspaces

/-- The additive subgroup of `σ`-Hermitian `n × n` matrices over a ring `R`. -/
def hermitianAddSubgroup {R : Type*} [Ring R] (σ : R →+* R) (n : Type*) :
    AddSubgroup (Matrix n n R) where
  carrier := {A | A.IsSigmaHermitian σ}
  zero_mem' := isSigmaHermitian_zero σ
  add_mem' hA hB := hA.add hB
  neg_mem' hA := hA.neg

theorem hermitianAddSubgroup_def {R : Type*} [Ring R] (σ : R →+* R) (n : Type*) :
    (hermitianAddSubgroup σ n : Set (Matrix n n R)) = {A | A.IsSigmaHermitian σ} := rfl

@[simp, grind =]
theorem mem_hermitianAddSubgroup_iff {R : Type*} [Ring R] (σ : R →+* R) (n : Type*)
    {A : Matrix n n R} : A ∈ hermitianAddSubgroup σ n ↔ A.IsSigmaHermitian σ := Iff.rfl

/-- The `σ.eqLocusField (RingHom.id E)`-submodule of `σ`-Hermitian `n × n` matrices over a field
`E`. -/
def hermitianSubmodule {E : Type*} [Field E] (σ : E →+* E) (n : Type*) :
    Submodule (σ.eqLocusField (RingHom.id E)) (Matrix n n E) where
  __ := hermitianAddSubgroup σ n
  smul_mem' c _ hA := IsSigmaHermitian.smul_of_map_eq hA c.property

theorem hermitianSubmodule_def {E : Type*} [Field E] (σ : E →+* E) (n : Type*) :
    (hermitianSubmodule σ n : Set (Matrix n n E)) = {A | A.IsSigmaHermitian σ} := rfl

@[simp, grind =]
theorem mem_hermitianSubmodule_iff {E : Type*} [Field E] (σ : E →+* E) (n : Type*)
    {A : Matrix n n E} : A ∈ hermitianSubmodule σ n ↔ A.IsSigmaHermitian σ := Iff.rfl

@[simp]
theorem hermitianSubmodule_toAddSubgroup {E : Type*} [Field E] (σ : E →+* E) (n : Type*) :
    (hermitianSubmodule σ n).toAddSubgroup = hermitianAddSubgroup σ n := rfl

end Subspaces

section Congruence

/-- **`σ`-congruence**: action `Pᴴ[σ] * h * P` of `P : Matrix n m R` on `h : Matrix n n R`. -/
def sigmaCongruence {m n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (σ : R → R)
    (P : Matrix n m R) (h : Matrix n n R) : Matrix m m R :=
  P.sigmaConjTranspose σ * h * P

theorem sigmaCongruence_def {m n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (σ : R → R)
    (P : Matrix n m R) (h : Matrix n n R) :
    sigmaCongruence σ P h = P.sigmaConjTranspose σ * h * P := rfl

@[simp]
theorem sigmaCongruence_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (σ : R →+* R)
    (h : Matrix n n R) : sigmaCongruence σ (1 : Matrix n n R) h = h := by
  rw [sigmaCongruence_def, sigmaConjTranspose_one, Matrix.one_mul, Matrix.mul_one]

@[simp]
theorem sigmaCongruence_zero {m n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (σ : R → R)
    (P : Matrix n m R) : sigmaCongruence σ P (0 : Matrix n n R) = 0 := by
  rw [sigmaCongruence_def, Matrix.mul_zero, Matrix.zero_mul]

theorem sigmaCongruence_add {m n R : Type*} [Fintype n] [NonUnitalSemiring R] (σ : R → R)
    (P : Matrix n m R) (h₁ h₂ : Matrix n n R) :
    sigmaCongruence σ P (h₁ + h₂) = sigmaCongruence σ P h₁ + sigmaCongruence σ P h₂ := by
  simp only [sigmaCongruence_def, Matrix.mul_add, Matrix.add_mul]

theorem sigmaCongruence_neg {m n R : Type*} [Fintype n] [NonUnitalRing R] (σ : R → R)
    (P : Matrix n m R) (h : Matrix n n R) : sigmaCongruence σ P (-h) = -sigmaCongruence σ P h := by
  simp only [sigmaCongruence_def, Matrix.mul_neg, Matrix.neg_mul]

theorem sigmaCongruence_sub {m n R : Type*} [Fintype n] [NonUnitalRing R] (σ : R → R)
    (P : Matrix n m R) (h₁ h₂ : Matrix n n R) :
    sigmaCongruence σ P (h₁ - h₂) = sigmaCongruence σ P h₁ - sigmaCongruence σ P h₂ := by
  simp only [sigmaCongruence_def, Matrix.mul_sub, Matrix.sub_mul]

theorem sigmaCongruence_smul_of_map_eq {m n R : Type*} [Fintype n] [CommSemiring R] (σ : R → R)
    (P : Matrix n m R) (c : R) (h : Matrix n n R) :
    sigmaCongruence σ P (c • h) = c • sigmaCongruence σ P h := by
  simp only [sigmaCongruence_def, Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem sigmaCongruence_mul {l m n R : Type*} [Fintype l] [Fintype m] [CommSemiring R]
    (σ : R →+* R) (P : Matrix l m R) (Q : Matrix m n R) (h : Matrix l l R) :
    sigmaCongruence σ (P * Q) h = sigmaCongruence σ Q (sigmaCongruence σ P h) :=
  transpose_map_mul_mul_mul σ h P Q

/-- If `σ` is involutive and `h` is `σ`-Hermitian, then `sigmaCongruence σ P h` is `σ`-Hermitian
for any matrix `P : Matrix n m R`. -/
theorem IsSigmaHermitian.sigmaCongruence {m n R : Type*} [Fintype n] [CommSemiring R]
    {σ : R →+* R} (hσ : Function.Involutive σ) {h : Matrix n n R} (hh : h.IsSigmaHermitian σ)
    (P : Matrix n m R) : (sigmaCongruence σ P h).IsSigmaHermitian σ := by
  rw [isSigmaHermitian_iff, sigmaCongruence_def, sigmaConjTranspose_mul, sigmaConjTranspose_mul,
    sigmaConjTranspose_sigmaConjTranspose hσ, hh.eq, Matrix.mul_assoc]

/-- Congruence by an invertible matrix `P` preserves and reflects `σ`-Hermiticity when `σ` is
involutive. -/
theorem sigmaCongruence_isSigmaHermitian_iff_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] {σ : R →+* R} (hσ : Function.Involutive σ) {P : Matrix n n R} (hP : IsUnit P)
    {h : Matrix n n R} : (sigmaCongruence σ P h).IsSigmaHermitian σ ↔ h.IsSigmaHermitian σ := by
  refine ⟨fun hcongr ↦ ?_, fun hh ↦ hh.sigmaCongruence hσ P⟩
  have hinv := hcongr.sigmaCongruence hσ (↑hP.unit⁻¹ : Matrix n n R)
  rwa [← sigmaCongruence_mul, hP.mul_val_inv, sigmaCongruence_one] at hinv

/-- Unit congruence preserves matrix rank over any commutative ring. -/
theorem rank_sigmaCongruence_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (σ : R →+* R) {P : Matrix n n R} (hP : IsUnit P) (h : Matrix n n R) :
    (sigmaCongruence σ P h).rank = h.rank := by
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPconjDet : IsUnit (P.sigmaConjTranspose σ).det :=
    (isUnit_iff_isUnit_det (P.sigmaConjTranspose σ)).mp (IsUnit.sigmaConjTranspose σ hP)
  rw [sigmaCongruence_def, rank_mul_eq_left_of_isUnit_det P _ hPdet,
    rank_mul_eq_right_of_isUnit_det (P.sigmaConjTranspose σ) h hPconjDet]

end Congruence

/-! ### Section 2: Hermitian Quadratic Form Evaluation -/

section FormEval

/-- The **Hermitian quadratic evaluation** `(σ ∘ w) ⬝ᵥ (h *ᵥ w)` associated to `h` and `σ`. -/
def hermitianFormEval {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (σ : R → R)
    (h : Matrix n n R) (w : n → R) : R :=
  (σ ∘ w) ⬝ᵥ (h *ᵥ w)

theorem hermitianFormEval_def {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (σ : R → R)
    (h : Matrix n n R) (w : n → R) : hermitianFormEval σ h w = (σ ∘ w) ⬝ᵥ (h *ᵥ w) := rfl

@[simp]
theorem hermitianFormEval_zero_matrix {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (σ : R → R) (w : n → R) : hermitianFormEval σ (0 : Matrix n n R) w = 0 := by
  simp [hermitianFormEval_def]

@[simp]
theorem hermitianFormEval_zero_vec {n R : Type*} [Fintype n] [NonAssocSemiring R] (σ : R →+* R)
    (h : Matrix n n R) : hermitianFormEval σ h 0 = 0 := by simp [hermitianFormEval_def]

theorem hermitianFormEval_add_matrix {n R : Type*} [Fintype n] [NonUnitalSemiring R] (σ : R → R)
    (h₁ h₂ : Matrix n n R) (w : n → R) :
    hermitianFormEval σ (h₁ + h₂) w = hermitianFormEval σ h₁ w + hermitianFormEval σ h₂ w := by
  simp [hermitianFormEval_def, add_mulVec, dotProduct_add]

theorem hermitianFormEval_neg_matrix {n R : Type*} [Fintype n] [NonUnitalRing R] (σ : R → R)
    (h : Matrix n n R) (w : n → R) : hermitianFormEval σ (-h) w = -hermitianFormEval σ h w := by
  simp [hermitianFormEval_def, neg_mulVec]

theorem hermitianFormEval_sub_matrix {n R : Type*} [Fintype n] [NonUnitalRing R] (σ : R → R)
    (h₁ h₂ : Matrix n n R) (w : n → R) :
    hermitianFormEval σ (h₁ - h₂) w = hermitianFormEval σ h₁ w - hermitianFormEval σ h₂ w := by
  simp [hermitianFormEval_def, sub_mulVec, dotProduct_sub]

@[simp]
theorem hermitianFormEval_smul_vec {n R : Type*} [Fintype n] [CommSemiring R] (σ : R →+* R)
    (h : Matrix n n R) (c : R) (w : n → R) :
    hermitianFormEval σ h (c • w) = σ c * c * hermitianFormEval σ h w := by
  have hcomp : σ ∘ (c • w) = σ c • (σ ∘ w) := funext fun i ↦ map_mul σ c (w i)
  rw [hermitianFormEval_def, hcomp, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  rfl

@[simp]
theorem hermitianFormEval_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (σ : R → R) (d : n → R) (w : n → R) :
    hermitianFormEval σ (diagonal d) w = ∑ i, σ (w i) * d i * w i := by
  simp only [hermitianFormEval_def, dotProduct, Function.comp_apply, mulVec_diagonal, mul_assoc]

@[simp]
theorem hermitianFormEval_sigmaCongruence {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (σ : R →+* R) (P : Matrix n m R) (h : Matrix n n R) (w : m → R) :
    hermitianFormEval σ (sigmaCongruence σ P h) w = hermitianFormEval σ h (P *ᵥ w) := by
  have hcomp : σ ∘ (P *ᵥ w) = P.map σ *ᵥ (σ ∘ w) := funext (σ.map_mulVec P w)
  rw [hermitianFormEval_def, sigmaCongruence_def, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, sigmaConjTranspose_def,
    transpose_transpose, ← hcomp]
  rfl

/-- If `σ` is involutive and `h` is `σ`-Hermitian, then `σ` fixes `hermitianFormEval σ h w`. -/
theorem map_hermitianFormEval_eq_self {n R : Type*} [Fintype n] [CommSemiring R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {h : Matrix n n R} (hh : h.IsSigmaHermitian σ) (w : n → R) :
    σ (hermitianFormEval σ h w) = hermitianFormEval σ h w := by
  have hcomp1 : σ ∘ (σ ∘ w) = w := funext fun i ↦ hσ (w i)
  have hcomp2 : σ ∘ (h *ᵥ w) = h.map σ *ᵥ (σ ∘ w) := funext (σ.map_mulVec h w)
  rw [hermitianFormEval_def, RingHom.map_dotProduct, hcomp1, hcomp2, dotProduct_mulVec,
    ← mulVec_transpose, ← sigmaConjTranspose_def, hh.eq, dotProduct_comm]

/-- Over a field `E` with involutive `σ` and `σ`-Hermitian `h`, every quadratic form value
`hermitianFormEval σ h w` lies in the fixed subfield `σ.eqLocusField (RingHom.id E)`. -/
theorem hermitianFormEval_mem_eqLocusField {n E : Type*} [Fintype n] [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {h : Matrix n n E} (hh : h.IsSigmaHermitian σ) (w : n → E) :
    hermitianFormEval σ h w ∈ σ.eqLocusField (RingHom.id E) :=
  RingHom.mem_eqLocusField.mpr (map_hermitianFormEval_eq_self hσ hh w)

private lemma toLinearMapₛₗ₂_piBasisFun_apply {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (σ : R →+* R) (h : Matrix n n R) (x y : n → R) :
    Matrix.toLinearMapₛₗ₂ σ (Pi.basisFun R n) (Pi.basisFun R n) h x y =
      (σ ∘ x) ⬝ᵥ (h *ᵥ y) := by
  simp only [Matrix.toLinearMapₛₗ₂_apply, Pi.basisFun_repr, smul_eq_mul, dotProduct,
    Function.comp_apply, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Over an integral domain `R` with `σ ≠ RingHom.id R`, `h = 0` iff its quadratic form vanishes
identically. -/
theorem hermitianFormEval_eq_zero_iff_eq_zero_of_ne_id {n R : Type*} [Fintype n] [CommRing R]
    [IsDomain R] {σ : R →+* R} (hσ : σ ≠ RingHom.id R) (h : Matrix n n R) :
    (∀ w : n → R, hermitianFormEval σ h w = 0) ↔ h = 0 := by
  classical
  let B : (n → R) →ₛₗ[σ] (n → R) →ₗ[R] R :=
    Matrix.toLinearMapₛₗ₂ σ (Pi.basisFun R n) (Pi.basisFun R n) h
  have hdiag : (∀ w, hermitianFormEval σ h w = 0) ↔ B = 0 := by
    rw [LinearMap.ext_diag_iff_of_ne_id hσ]
    simp_rw [B, toLinearMapₛₗ₂_piBasisFun_apply, hermitianFormEval_def, LinearMap.zero_apply]
  rw [hdiag]
  exact ⟨fun hB ↦ by simpa [B] using congrArg (LinearMap.toMatrix₂ (Pi.basisFun R n)
    (Pi.basisFun R n)) hB, fun hh ↦ by subst hh; simp [B]⟩

end FormEval

/-! ### Section 3: Rank-One `σ`-Hermitian Matrices and Gram Matrices -/

section RankOneAndGram

variable {m n k r R : Type*}

/-- The **rank-one `σ`-Hermitian matrix** `u ⊗[σ] u` with `(i, j)`-entry `u i * σ (u j)`. -/
def rankOneHermitian [Mul R] (σ : R → R) (u : n → R) : Matrix n n R :=
  Matrix.of fun i j ↦ u i * σ (u j)

theorem rankOneHermitian_def [Mul R] (σ : R → R) (u : n → R) :
    rankOneHermitian σ u = Matrix.of fun i j ↦ u i * σ (u j) := rfl

@[simp, grind =]
theorem rankOneHermitian_apply [Mul R] (σ : R → R) (u : n → R) (i j : n) :
    rankOneHermitian σ u i j = u i * σ (u j) := rfl

theorem rankOneHermitian_eq_vecMulVec [Mul R] (σ : R → R) (u : n → R) :
    rankOneHermitian σ u = vecMulVec u (σ ∘ u) := rfl

@[simp]
theorem rankOneHermitian_zero [NonAssocSemiring R] (σ : R →+* R) :
    rankOneHermitian σ (0 : n → R) = 0 := by ext i j; simp

theorem rankOneHermitian_smul [CommSemiring R] (σ : R →+* R) (c : R) (u : n → R) :
    rankOneHermitian σ (c • u) = (c * σ c) • rankOneHermitian σ u := by
  ext i j
  simp only [rankOneHermitian_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, map_mul]
  ring

@[simp]
theorem isSigmaHermitian_rankOneHermitian [CommSemiring R] {σ : R →+* R}
    (hσ : Function.Involutive σ) (u : n → R) : (rankOneHermitian σ u).IsSigmaHermitian σ := by
  refine IsSigmaHermitian.ext fun i j ↦ ?_
  simp [rankOneHermitian_apply, map_mul, hσ (u i), mul_comm]

/-- **Rank-one trace identity**: `(rankOneHermitian σ u * A).trace = (σ ∘ u) ⬝ᵥ (A *ᵥ u)`. -/
theorem trace_rankOneHermitian_mul [Fintype n] [CommSemiring R] (σ : R → R) (u : n → R)
    (A : Matrix n n R) : (rankOneHermitian σ u * A).trace = (σ ∘ u) ⬝ᵥ (A *ᵥ u) := by
  simp only [trace, diag_apply, Matrix.mul_apply, rankOneHermitian_apply, dotProduct,
    Function.comp_apply, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem trace_mul_rankOneHermitian [Fintype n] [CommSemiring R] (σ : R → R) (u : n → R)
    (A : Matrix n n R) : (A * rankOneHermitian σ u).trace = (σ ∘ u) ⬝ᵥ (A *ᵥ u) := by
  rw [trace_mul_comm, trace_rankOneHermitian_mul]

theorem trace_rankOneHermitian_mul_eq_hermitianFormEval [Fintype n] [CommSemiring R] (σ : R → R)
    (h : Matrix n n R) (u : n → R) :
    (rankOneHermitian σ u * h).trace = hermitianFormEval σ h u :=
  trace_rankOneHermitian_mul σ u h

theorem mul_rankOneHermitian_mul_sigmaConjTranspose [Fintype n] [CommSemiring R] (σ : R →+* R)
    (P : Matrix m n R) (u : n → R) :
    P * rankOneHermitian σ u * P.sigmaConjTranspose σ = rankOneHermitian σ (P *ᵥ u) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneHermitian_apply, sigmaConjTranspose_apply, mulVec,
    dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem sigmaCongruence_rankOneHermitian [Fintype n] [CommSemiring R] {σ : R →+* R}
    (hσ : Function.Involutive σ) (P : Matrix n m R) (u : n → R) :
    sigmaCongruence σ P (rankOneHermitian σ u) =
      rankOneHermitian σ (P.sigmaConjTranspose σ *ᵥ u) := by
  have hP : (P.sigmaConjTranspose σ).sigmaConjTranspose σ = P :=
    sigmaConjTranspose_sigmaConjTranspose hσ P
  simpa only [sigmaCongruence_def, hP] using
    mul_rankOneHermitian_mul_sigmaConjTranspose σ (P.sigmaConjTranspose σ) u

theorem rank_rankOneHermitian_le [Finite n] [CommSemiring R] [StrongRankCondition R]
    (σ : R → R) (u : n → R) : (rankOneHermitian σ u).rank ≤ 1 := by
  rw [rankOneHermitian_eq_vecMulVec]
  exact rank_vecMulVec_le u (σ ∘ u)

theorem rank_rankOneHermitian_of_ne_zero {E : Type*} [Finite n] [Field E] (σ : E →+* E)
    {u : n → E} (hu : u ≠ 0) : (rankOneHermitian σ u).rank = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  rw [rankOneHermitian_eq_vecMulVec]
  exact rank_vecMulVec_eq_one_of_isUnit (i := j) (j := j)
    (mul_ne_zero hj ((map_ne_zero σ).mpr hj)).isUnit

/-- The **`σ`-Hermitian Gram matrix** `M * M.sigmaConjTranspose σ` of `M : Matrix m r R`. -/
def hermitianGram [Fintype r] [NonUnitalNonAssocSemiring R] (σ : R → R) (M : Matrix m r R) :
    Matrix m m R :=
  M * M.sigmaConjTranspose σ

theorem hermitianGram_def [Fintype r] [NonUnitalNonAssocSemiring R] (σ : R → R)
    (M : Matrix m r R) : hermitianGram σ M = M * M.sigmaConjTranspose σ := rfl

@[simp, grind =]
theorem hermitianGram_apply [Fintype r] [NonUnitalNonAssocSemiring R] (σ : R → R)
    (M : Matrix m r R) (i j : m) :
    hermitianGram σ M i j = ∑ k : r, M i k * σ (M j k) := by
  simp [hermitianGram_def, Matrix.mul_apply]

@[simp]
theorem hermitianGram_zero [Fintype r] [NonAssocSemiring R] (σ : R →+* R) :
    hermitianGram σ (0 : Matrix m r R) = 0 := by simp [hermitianGram_def]

@[simp]
theorem isSigmaHermitian_hermitianGram [Fintype r] [CommSemiring R] {σ : R →+* R}
    (hσ : Function.Involutive σ) (M : Matrix m r R) :
    (hermitianGram σ M).IsSigmaHermitian σ := by
  rw [isSigmaHermitian_iff, hermitianGram_def, sigmaConjTranspose_mul,
    sigmaConjTranspose_sigmaConjTranspose hσ]

theorem hermitianGram_mul [Fintype r] [Fintype m] [CommSemiring R] (σ : R →+* R)
    (P : Matrix k m R) (M : Matrix m r R) :
    hermitianGram σ (P * M) = P * hermitianGram σ M * P.sigmaConjTranspose σ := by
  simp only [hermitianGram_def, sigmaConjTranspose_mul, Matrix.mul_assoc]

theorem sigmaCongruence_hermitianGram [Fintype r] [Fintype m] [CommSemiring R] {σ : R →+* R}
    (hσ : Function.Involutive σ) (P : Matrix m k R) (M : Matrix m r R) :
    sigmaCongruence σ P (hermitianGram σ M) = hermitianGram σ (P.sigmaConjTranspose σ * M) := by
  have hP : (P.sigmaConjTranspose σ).sigmaConjTranspose σ = P :=
    sigmaConjTranspose_sigmaConjTranspose hσ P
  simpa only [sigmaCongruence_def, hP] using
    (hermitianGram_mul σ (P.sigmaConjTranspose σ) M).symm

theorem hermitianGram_eq_sum_rankOneHermitian [Fintype r] [NonUnitalNonAssocSemiring R]
    (σ : R → R) (M : Matrix m r R) :
    hermitianGram σ M = ∑ k : r, rankOneHermitian σ (M.col k) := by
  ext i j
  simp [hermitianGram_apply, Matrix.sum_apply, rankOneHermitian_apply]

end RankOneAndGram

/-! ### Section 4: Characteristic-Free Gram and Gram-Difference Rank Theorems -/

section GramDifferenceRank

/-- **Block decomposition of a Gram difference**: over any ring `R` (including characteristic `2`),
`hermitianGram σ M₁ - hermitianGram σ M₂` factors through `[M₁ M₂]`, `block(1, -1)`, and
`[M₁ M₂]ᴴ[σ]`. -/
theorem hermitianGram_sub_eq_fromCols_mul {m r₁ r₂ R : Type*} [Fintype r₁] [Fintype r₂]
    [DecidableEq r₁] [DecidableEq r₂] [Ring R] (σ : R → R)
    (M₁ : Matrix m r₁ R) (M₂ : Matrix m r₂ R) :
    hermitianGram σ M₁ - hermitianGram σ M₂ =
      fromCols M₁ M₂ * fromBlocks (1 : Matrix r₁ r₁ R) 0 0 (-1 : Matrix r₂ r₂ R) *
        (fromCols M₁ M₂).sigmaConjTranspose σ := by
  have hconj : (fromCols M₁ M₂).sigmaConjTranspose σ =
      fromRows (M₁.sigmaConjTranspose σ) (M₂.sigmaConjTranspose σ) := by
    rw [sigmaConjTranspose_def, fromCols_map, transpose_fromCols]
    rfl
  rw [hconj, fromCols_mul_fromBlocks]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, zero_sub,
    fromCols_mul_fromRows, Matrix.neg_mul, ← sub_eq_add_neg, hermitianGram_def]

/-- Over a field `E`, if `M : Matrix m r E` has full column rank `Fintype.card r`, then
`hermitianGram σ M` has exact rank `Fintype.card r`. -/
theorem rank_hermitianGram_of_rank_eq_card {m r E : Type*} [Finite m] [Fintype r] [Field E]
    (σ : E →+* E) {M : Matrix m r E} (hM : M.rank = Fintype.card r) :
    (hermitianGram σ M).rank = Fintype.card r := by
  let _ := Fintype.ofFinite m
  have hsurj : (M.sigmaConjTranspose σ).mulVec.Surjective :=
    mulVec_surjective_iff_rank_eq_card.mpr ((rank_sigmaConjTranspose σ M).trans hM)
  have hrange : LinearMap.range (M.sigmaConjTranspose σ).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hermitianGram_def, ← finrank_range_mulVecLin, mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ hrange, finrank_range_mulVecLin]
  exact hM

/-- **Characteristic-free Gram-difference rank theorem**: over any field `E` (including
characteristic `2`), if `M₁ : Matrix m r₁ E` and `M₂ : Matrix m r₂ E` have full column ranks and
disjoint column spaces, then `(hermitianGram σ M₁ - hermitianGram σ M₂).rank = |r₁| + |r₂|`. -/
theorem rank_hermitianGram_sub {m r₁ r₂ E : Type*} [Finite m] [Fintype r₁] [Fintype r₂]
    [Field E] (σ : E →+* E) {M₁ : Matrix m r₁ E} {M₂ : Matrix m r₂ E}
    (hM₁ : M₁.rank = Fintype.card r₁) (hM₂ : M₂.rank = Fintype.card r₂)
    (hdisj : LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin = ⊥) :
    (hermitianGram σ M₁ - hermitianGram σ M₂).rank = Fintype.card r₁ + Fintype.card r₂ := by
  classical
  let _ := Fintype.ofFinite m
  let C : Matrix m (r₁ ⊕ r₂) E := fromCols M₁ M₂
  have hinj₁ : Function.Injective M₁.mulVec := (rank_eq_card_iff_mulVec_injective M₁).mp hM₁
  have hinj₂ : Function.Injective M₂.mulVec := (rank_eq_card_iff_mulVec_injective M₂).mp hM₂
  have hinjC : Function.Injective C.mulVec := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]
    intro v hv
    rw [mulVecLin_apply] at hv
    have hsum : M₁ *ᵥ (v ∘ Sum.inl) + M₂ *ᵥ (v ∘ Sum.inr) = 0 := by
      simpa only [C, fromCols_mulVec] using hv
    have heq : M₁ *ᵥ (v ∘ Sum.inl) = M₂ *ᵥ (-(v ∘ Sum.inr)) := by
      rw [mulVec_neg]
      exact eq_neg_of_add_eq_zero_left hsum
    have hmem : M₁ *ᵥ (v ∘ Sum.inl) ∈
        LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin :=
      ⟨⟨v ∘ Sum.inl, rfl⟩, ⟨-(v ∘ Sum.inr), heq.symm⟩⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    have h1 : v ∘ Sum.inl = 0 := hinj₁ (hmem.trans (mulVec_zero M₁).symm)
    have h2 : -(v ∘ Sum.inr) = 0 := hinj₂ (heq.symm.trans (hmem.trans (mulVec_zero M₂).symm))
    ext (i | i)
    · exact congrFun h1 i
    · exact neg_eq_zero.mp (congrFun h2 i)
  have hCrank : C.rank = Fintype.card (r₁ ⊕ r₂) :=
    (rank_eq_card_iff_mulVec_injective C).mpr hinjC
  let J : Matrix (r₁ ⊕ r₂) (r₁ ⊕ r₂) E :=
    fromBlocks (1 : Matrix r₁ r₁ E) 0 0 (-1 : Matrix r₂ r₂ E)
  have hJJ : J * J = 1 := by
    rw [← fromBlocks_one (α := E) (l := r₁) (m := r₂)]
    simp only [J, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, neg_zero,
      neg_neg, add_zero, zero_add]
  have hJdet : IsUnit J.det :=
    (isUnit_iff_isUnit_det J).mp (isUnit_iff_exists_inv.mpr ⟨J, hJJ⟩)
  have hsurj : (C.sigmaConjTranspose σ).mulVec.Surjective :=
    mulVec_surjective_iff_rank_eq_card.mpr ((rank_sigmaConjTranspose σ C).trans hCrank)
  have hrange : LinearMap.range (C.sigmaConjTranspose σ).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hermitianGram_sub_eq_fromCols_mul σ M₁ M₂, ← finrank_range_mulVecLin, mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ hrange, finrank_range_mulVecLin,
    rank_mul_eq_left_of_isUnit_det J C hJdet, hCrank, Fintype.card_sum]

/-- Equal-width specialization of `Matrix.rank_hermitianGram_sub`: for `M₁, M₂ : Matrix m r E`
with full column rank and disjoint column spaces, `(hermitianGram σ M₁ - hermitianGram σ M₂).rank
= 2 * Fintype.card r`. -/
theorem rank_hermitianGram_sub_eq_two_mul {m r E : Type*} [Finite m] [Fintype r] [Field E]
    (σ : E →+* E) {M₁ M₂ : Matrix m r E} (hM₁ : M₁.rank = Fintype.card r)
    (hM₂ : M₂.rank = Fintype.card r)
    (hdisj : LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin = ⊥) :
    (hermitianGram σ M₁ - hermitianGram σ M₂).rank = 2 * Fintype.card r := by
  rw [rank_hermitianGram_sub σ hM₁ hM₂ hdisj, two_mul]

end GramDifferenceRank

/-! ### Section 5: Canonical Congruence Diagonalization Over Finite Fields -/

section CanonicalDiagonalization

/-- The **canonical rank-`k` Hermitian projection** `diag(I_k, 0_{n-k}) : Matrix (Fin n) (Fin n) E`
with `1` on the first `min k n` diagonal entries and `0` elsewhere. -/
def canonicalHermitianProj (E : Type*) [Zero E] [One E] (n k : ℕ) : Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then 1 else 0

theorem canonicalHermitianProj_def (E : Type*) [Zero E] [One E] (n k : ℕ) :
    canonicalHermitianProj E n k =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then 1 else 0 := rfl

@[simp, grind =]
theorem canonicalHermitianProj_apply (E : Type*) [Zero E] [One E] (n k : ℕ) (i j : Fin n) :
    canonicalHermitianProj E n k i j = if i = j then (if (i : ℕ) < k then 1 else 0) else 0 :=
  rfl

@[simp]
theorem canonicalHermitianProj_zero (E : Type*) [Zero E] [One E] (n : ℕ) :
    canonicalHermitianProj E n 0 = 0 := by ext i j; simp

theorem canonicalHermitianProj_of_le (E : Type*) [Zero E] [One E] {n k : ℕ} (hk : n ≤ k) :
    canonicalHermitianProj E n k = 1 := by
  ext i j
  have hi : (i : ℕ) < k := i.isLt.trans_le hk
  by_cases hij : i = j
  · subst hij; simp [hi]
  · simp [hij]

@[simp]
theorem sigmaConjTranspose_canonicalHermitianProj {R S : Type*} [Semiring R] [Semiring S]
    (σ : R →+* S) (n k : ℕ) :
    (canonicalHermitianProj R n k).sigmaConjTranspose σ = canonicalHermitianProj S n k := by
  rw [canonicalHermitianProj_def, sigmaConjTranspose_diagonal, canonicalHermitianProj_def,
    Function.comp_def]
  congr 1; ext i; rw [apply_ite (⇑σ), map_one, map_zero]

@[simp]
theorem isSigmaHermitian_canonicalHermitianProj {R : Type*} [Semiring R] (σ : R →+* R) (n k : ℕ) :
    (canonicalHermitianProj R n k).IsSigmaHermitian σ :=
  sigmaConjTranspose_canonicalHermitianProj σ n k

@[simp]
theorem rank_canonicalHermitianProj (E : Type*) [Field E] (n k : ℕ) :
    (canonicalHermitianProj E n k).rank = min k n := by
  classical
  rw [canonicalHermitianProj_def, rank_diagonal]
  have heq : {i : Fin n // (if (i : ℕ) < k then (1 : E) else 0) ≠ 0} ≃ Fin (min k n) :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, lt_min (by by_contra! h; simp [h] at hi) i.isLt⟩
      invFun := fun j ↦ ⟨⟨j, j.isLt.trans_le (min_le_right k n)⟩, by
        simp [j.isLt.trans_le (min_le_left k n)]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  simpa only [Fintype.card_fin] using Fintype.card_congr heq

theorem rank_canonicalHermitianProj_of_le (E : Type*) [Field E] {n k : ℕ} (hk : k ≤ n) :
    (canonicalHermitianProj E n k).rank = k := by
  rw [rank_canonicalHermitianProj, min_eq_left hk]

/-- Finite-field quadratic norm surjectivity for an involutive non-identity automorphism `σ`. -/
private lemma exists_ne_zero_sigma_mul_mul_eq_one {E : Type*} [Field E] [Finite E]
    {σ : E →+* E} (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id E)
    {d : E} (hd0 : d ≠ 0) (hd : σ d = d) : ∃ c : E, c ≠ 0 ∧ σ c * d * c = 1 := by
  have : FiniteField.IsQuadraticInvolution σ := ⟨hσ, hσne⟩
  let dF : σ.eqLocusField (RingHom.id E) := ⟨d, hd⟩
  have hdF0 : dF ≠ 0 := fun h ↦ hd0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σ) dF⁻¹
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact inv_ne_zero hdF0 hc.symm
  have hcVal : c * σ c = d⁻¹ := by
    have hval := congrArg Subtype.val hc
    simpa [dF, RingHom.coe_relNorm_apply] using hval
  refine ⟨c, hc0, ?_⟩
  calc σ c * d * c = (c * σ c) * d := by ring
    _ = d⁻¹ * d := by rw [hcVal]
    _ = 1 := inv_mul_cancel₀ hd0

/-- **Canonical congruence diagonalization over finite fields**: every `σ`-Hermitian matrix
`h : Matrix (Fin n) (Fin n) E` over a finite field `E` (of arbitrary characteristic, including `2`)
with involutive `σ ≠ RingHom.id E` is unit-congruent to `canonicalHermitianProj E n h.rank`. -/
theorem exists_sigmaCongruence_eq_canonicalHermitianProj {E : Type*} [Field E] [Finite E]
    {σ : E →+* E} (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id E)
    {n : ℕ} {h : Matrix (Fin n) (Fin n) E} (hh : h.IsSigmaHermitian σ) :
    ∃ P : Matrix (Fin n) (Fin n) E,
      IsUnit P ∧ P.sigmaConjTranspose σ * h * P = canonicalHermitianProj E n h.rank := by
  classical
  let B : (Fin n → E) →ₛₗ[σ] (Fin n → E) →ₗ[E] E :=
    Matrix.toLinearMapₛₗ₂ σ (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n)) h
  have hB : B.IsSymm := by
    rw [← LinearMap.isEpsilonHermitian_one_iff,
      LinearMap.isEpsilonHermitian_iff_map_toMatrix₂_eq_smul_transpose hσ (Pi.basisFun E (Fin n)),
      LinearMap.toMatrix₂_toLinearMapₛₗ₂, one_smul]
    exact congrArg Matrix.transpose hh.eq
  obtain ⟨b₀, hb₀⟩ := hB.exists_isOrthoᵢ_finBasis_of_ne_id hσne
  let e₀ : Fin (Module.finrank E (Fin n → E)) ≃ Fin n := finCongr (Module.finrank_fin_fun E)
  let b : Module.Basis (Fin n) E (Fin n → E) := b₀.reindex e₀
  have hb : B.IsOrthoᵢ b := by
    rw [LinearMap.isOrthoᵢ_def]
    intro i j hij
    simpa only [b, Module.Basis.reindex_apply] using hb₀ (e₀.symm.injective.ne hij)
  let P₀ : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ b j i
  have hP₀col : P₀.col = b := rfl
  have hP₀unit : IsUnit P₀ :=
    linearIndependent_col_iff_isUnit.mp (hP₀col.symm ▸ b.linearIndependent)
  let d : Fin n → E := fun i ↦ hermitianFormEval σ h (b i)
  have hP₀diag : P₀.sigmaConjTranspose σ * h * P₀ = diagonal d := by
    ext i j
    have hentry : (P₀.sigmaConjTranspose σ * h * P₀) i j = B (b i) (b j) := by
      rw [toLinearMapₛₗ₂_piBasisFun_apply, Matrix.mul_apply]
      simp only [Matrix.mul_apply, sigmaConjTranspose_apply, P₀, of_apply, dotProduct,
        Function.comp_apply, mulVec, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hentry]
    by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq, toLinearMapₛₗ₂_piBasisFun_apply]; rfl
    · rw [diagonal_apply_ne d hij, hb hij]
  have hd_spec : ∀ i : Fin n, ∃ c : E, c ≠ 0 ∧ σ c * d i * c = if d i = 0 then 0 else 1 := by
    intro i
    by_cases hdi : d i = 0
    · exact ⟨1, one_ne_zero, by simp [hdi]⟩
    · obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_sigma_mul_mul_eq_one hσ hσne hdi
        (map_hermitianFormEval_eq_self hσ hh (b i))
      exact ⟨c, hc0, by simp [hdi, hc1]⟩
  choose c hc0 hc1 using hd_spec
  let f : Fin n → E := fun i ↦ if d i = 0 then 0 else 1
  let P₁ : Matrix (Fin n) (Fin n) E := P₀ * diagonal c
  have hP₁unit : IsUnit P₁ := hP₀unit.mul (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr
    fun i ↦ (hc0 i).isUnit))
  have hP₁diag : P₁.sigmaConjTranspose σ * h * P₁ = diagonal f := by
    calc P₁.sigmaConjTranspose σ * h * P₁
        = (diagonal c).sigmaConjTranspose σ * (P₀.sigmaConjTranspose σ * h * P₀) * diagonal c :=
          transpose_map_mul_mul_mul σ h P₀ (diagonal c)
      _ = diagonal (σ ∘ c) * diagonal d * diagonal c := by
          rw [hP₀diag, sigmaConjTranspose_diagonal]
      _ = diagonal f := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          exact congrArg diagonal (funext fun i ↦ by simpa only [Function.comp_apply] using hc1 i)
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ f i ≠ 0
  let k : ℕ := s.card
  have hk_le : k ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  let eLt : {j : Fin n // (j : ℕ) < k} ≃ Fin k :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨j, hj⟩
      invFun := fun i ↦ ⟨⟨i, i.isLt.trans_le hk_le⟩, i.isLt⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let ePos : {j : Fin n // (j : ℕ) < k} ≃ {i : Fin n // i ∈ s} :=
    eLt.trans (Finset.equivFinOfCardEq rfl).symm
  let eNeg : {j : Fin n // ¬((j : ℕ) < k)} ≃ {i : Fin n // i ∉ s} :=
    Fintype.equivOfCardEq <| by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe s,
        Fintype.card_congr eLt, Fintype.card_fin, Fintype.card_fin]
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl fun j : Fin n ↦ (j : ℕ) < k).symm.trans
      ((Equiv.sumCongr ePos eNeg).trans (Equiv.sumCompl fun i : Fin n ↦ i ∈ s))
  have hfπ : ∀ j : Fin n, f (π j) = if (j : ℕ) < k then 1 else 0 := by
    intro j
    by_cases hj : (j : ℕ) < k
    · have hmem : π j ∈ s := by
        dsimp only [π]
        rw [Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_pos (p := fun j : Fin n ↦ (j : ℕ) < k) hj,
          Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
        exact (ePos ⟨j, hj⟩).property
      have hdone : d (π j) ≠ 0 := fun hd0 ↦ (Finset.mem_filter.mp hmem).2 (by simp [f, hd0])
      simp [f, hdone, hj]
    · have hnmem : π j ∉ s := by
        dsimp only [π]
        rw [Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_neg (p := fun j : Fin n ↦ (j : ℕ) < k) hj,
          Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (eNeg ⟨j, hj⟩).property
      have hfeq : f (π j) = 0 := by
        by_contra hfne
        exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfne⟩)
      simp [hfeq, hj]
  let Q : Matrix (Fin n) (Fin n) E := (1 : Matrix (Fin n) (Fin n) E).submatrix id π
  have hQconj : Q.sigmaConjTranspose σ = (1 : Matrix (Fin n) (Fin n) E).submatrix π id := by
    ext i j
    simp only [Q, sigmaConjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    by_cases hji : j = π i <;> simp [hji, eq_comm]
  have hQunit : IsUnit Q := by
    refine isUnit_iff_exists_inv.mpr ⟨(1 : Matrix (Fin n) (Fin n) E).submatrix π id, ?_⟩
    rw [submatrix_mul_equiv _ _ _ π, Matrix.one_mul]
    ext i j; simp [Matrix.one_apply]
  let P : Matrix (Fin n) (Fin n) E := P₁ * Q
  have hPunit : IsUnit P := hP₁unit.mul hQunit
  have hPcongr : P.sigmaConjTranspose σ * h * P = canonicalHermitianProj E n k := by
    calc P.sigmaConjTranspose σ * h * P
        = Q.sigmaConjTranspose σ * (P₁.sigmaConjTranspose σ * h * P₁) * Q :=
          transpose_map_mul_mul_mul σ h P₁ Q
      _ = (1 : Matrix (Fin n) (Fin n) E).submatrix π id * diagonal f *
            (1 : Matrix (Fin n) (Fin n) E).submatrix id π := by rw [hP₁diag, hQconj]
      _ = (diagonal f).submatrix π π := submatrix_one_mul_mul_submatrix_one π (diagonal f)
      _ = canonicalHermitianProj E n k := by
          ext i j; by_cases hij : i = j <;> simp [hij, π.injective.eq_iff, hfπ]
  have hrank : h.rank = k := by
    calc h.rank = (sigmaCongruence σ P h).rank := (rank_sigmaCongruence_of_isUnit σ hPunit h).symm
      _ = (canonicalHermitianProj E n k).rank := by rw [sigmaCongruence_def, hPcongr]
      _ = k := rank_canonicalHermitianProj_of_le E hk_le
  exact ⟨P, hPunit, hrank ▸ hPcongr⟩

end CanonicalDiagonalization

/-! ### Section 6: Nontrivial Characteristic-`2` Finite-Field Witnesses on `Fin 2` -/

section Witnesses

/-- **Positive characteristic-`2` witness on `Fin 2` over `𝔽₄ = GaloisField 2 2`**: with the
quadratic Frobenius involution `(FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 2)).toRingHom`,
there exist a nonzero rank-`2` `σ`-Hermitian matrix `h` admitting unit congruence to
`canonicalHermitianProj _ 2 2` and an anisotropic fixed-subfield quadratic value, together with
disjoint full-column-rank matrices `M₁, M₂ : Matrix (Fin 2) (Fin 1) _` whose Gram difference has
rank `2`. -/
theorem exists_isSigmaHermitian_fin_two_galoisField_two_two :
    let E := GaloisField 2 2
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) E).toRingHom
    Function.Involutive σ ∧ σ ≠ RingHom.id E ∧
      (∃ h : Matrix (Fin 2) (Fin 2) E, h ≠ 0 ∧ h.IsSigmaHermitian σ ∧ h.rank = 2 ∧
        (∃ w : Fin 2 → E, hermitianFormEval σ h w ≠ 0 ∧
          hermitianFormEval σ h w ∈ σ.eqLocusField (RingHom.id E)) ∧
        (∃ P : Matrix (Fin 2) (Fin 2) E,
          IsUnit P ∧ P.sigmaConjTranspose σ * h * P = canonicalHermitianProj E 2 h.rank)) ∧
      (∃ M₁ M₂ : Matrix (Fin 2) (Fin 1) E, M₁.rank = 1 ∧ M₂.rank = 1 ∧
        LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin = ⊥ ∧
        (hermitianGram σ M₁ - hermitianGram σ M₂).rank = 2) := by
  classical
  let E := GaloisField 2 2
  let σ := (FiniteField.frobeniusAlgHom (ZMod 2) E).toRingHom
  have hquad : FiniteField.IsQuadraticInvolution σ := by
    have hq := FiniteField.isQuadraticInvolution_iterateFrobenius (E := E) (p := 2) (n := 1) (by
      rw [GaloisField.card 2 2 two_ne_zero])
    have heq : iterateFrobenius E 2 1 = σ := by
      ext x
      simp [σ, frobenius_def]
    exact heq ▸ hq
  have hσ : Function.Involutive σ := hquad.involutive
  have hσne : σ ≠ RingHom.id E := hquad.ne_id
  let h : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [h] at h01
  have hh_herm : h.IsSigmaHermitian σ := by
    refine IsSigmaHermitian.ext fun i j ↦ ?_
    by_cases hij : j = i
    · subst hij; simp [h]
    · simp [h, hij, Ne.symm hij]
  have hh_rank : h.rank = 2 := by
    have hdet : h.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [h]
    simpa only [Fintype.card_fin] using rank_of_det_ne_zero hdet
  obtain ⟨P, hPunit, hPcongr⟩ := exists_sigmaCongruence_eq_canonicalHermitianProj hσ hσne hh_herm
  obtain ⟨α, hα⟩ : ∃ α : E, σ α ≠ α := by
    by_contra! hall; exact hσne (RingHom.ext hall)
  let w : Fin 2 → E := fun i ↦ if i = 0 then 1 else α
  have hw_eval : hermitianFormEval σ h w = α + σ α := by
    simp only [hermitianFormEval_def, dotProduct, Fin.sum_univ_two, Function.comp_apply,
      mulVec, h, w, of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, map_one]
    ring
  have hw_ne : hermitianFormEval σ h w ≠ 0 := by
    rw [hw_eval]
    intro h0
    have heq : σ α = α := by
      calc σ α = σ α + (α + σ α) := by rw [h0, add_zero]
        _ = (σ α + σ α) + α := by ring
        _ = α := by rw [CharTwo.add_self_eq_zero (σ α), zero_add]
    exact hα heq
  have hw_mem : hermitianFormEval σ h w ∈ σ.eqLocusField (RingHom.id E) :=
    hermitianFormEval_mem_eqLocusField hσ hh_herm w
  let M₁ : Matrix (Fin 2) (Fin 1) E := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let M₂ : Matrix (Fin 2) (Fin 1) E := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hM₁ : M₁.rank = 1 := by
    refine le_antisymm M₁.rank_le_width ?_
    have h0 : M₁.col 0 ≠ 0 := fun hc ↦ by simpa [M₁] using congrFun hc 0
    have hm : M₁.col 0 ∈ Submodule.span E (Set.range M₁.col) := Submodule.subset_span ⟨0, rfl⟩
    exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨M₁.col 0, hm⟩, fun hsub ↦ h0 (congrArg Subtype.val hsub)⟩)
  have hM₂ : M₂.rank = 1 := by
    refine le_antisymm M₂.rank_le_width ?_
    have h0 : M₂.col 0 ≠ 0 := fun hc ↦ by simpa [M₂] using congrFun hc 1
    have hm : M₂.col 0 ∈ Submodule.span E (Set.range M₂.col) := Submodule.subset_span ⟨0, rfl⟩
    exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨M₂.col 0, hm⟩, fun hsub ↦ h0 (congrArg Subtype.val hsub)⟩)
  have hdisj : LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨v₁, rfl⟩, ⟨v₂, hv₂⟩⟩
    ext i; fin_cases i
    · have h0 := congrFun hv₂ 0
      simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, M₂,
        of_apply, zero_ne_one, ↓reduceIte, zero_mul, M₁, one_mul] at h0
      simp [M₁, mulVec, dotProduct, ← h0]
    · simp [M₁, mulVec, dotProduct]
  have hdiff : (hermitianGram σ M₁ - hermitianGram σ M₂).rank = 2 := by
    simpa only [Fintype.card_fin] using rank_hermitianGram_sub_eq_two_mul σ
      (by simpa only [Fintype.card_fin] using hM₁)
      (by simpa only [Fintype.card_fin] using hM₂) hdisj
  exact ⟨hσ, hσne, ⟨h, hh_ne, hh_herm, hh_rank, ⟨w, hw_ne, hw_mem⟩, ⟨P, hPunit, hPcongr⟩⟩,
    ⟨M₁, M₂, hM₁, hM₂, hdisj, hdiff⟩⟩

/-- **Negative non-tautology witness on `Fin 2`**: over any nontrivial ring `R`, there exists a
`2 × 2` matrix that is not `σ`-Hermitian for *any* ring endomorphism `σ : R →+* R`. -/
theorem exists_not_isSigmaHermitian_fin_two (R : Type*) [NonAssocSemiring R] [Nontrivial R] :
    ∃ A : Matrix (Fin 2) (Fin 2) R, ∀ σ : R →+* R, ¬ A.IsSigmaHermitian σ := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, fun σ hA ↦ ?_⟩
  have h10 := hA.apply 1 0
  simp only [of_apply, Fin.isValue, one_ne_zero, false_and, ↓reduceIte, true_and, map_one] at h10

end Witnesses

end Matrix
