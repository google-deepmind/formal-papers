module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Unitary Full and Reduced Singular Value Decompositions

This module develops rectangular diagonal singular-value matrices (`Matrix.rectDiagMatrix`), full
and reduced unitary singular value decomposition predicates (`Matrix.IsUnitaryFullSVD` and
`Matrix.IsUnitaryReducedSVD`) over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), unconditional
existence, spectral identification with `LinearMap.singularValues`, Gram eigenvalue equations,
leading-slice extraction at rank `A.rank`, singular-vector and fundamental-subspace identities,
and concrete `Fin 2 × Fin 3` positive and negative witnesses.

## Main declarations

* `Matrix.rectDiagMatrix`, `Matrix.rectDiagMatrix_conjTranspose`,
  `Matrix.rectDiagMatrix_isUpperTrapezoidal`, `Matrix.rectDiagMatrix_mul_conjTranspose`,
  `Matrix.conjTranspose_rectDiagMatrix_mul`: rectangular `m × n` diagonal matrix and Gram
  products.
* `Matrix.IsUnitaryFullSVD`, `Matrix.IsUnitaryReducedSVD`: full and rank-reduced unitary SVD
  predicates with `_def` and `@[simp, grind =] _iff` characterizations.
* `Matrix.exists_unitary_full_svd`, `Matrix.singularValues_eq_of_isUnitaryFullSVD`,
  `Matrix.mul_conjTranspose_mul_eq_of_isUnitaryFullSVD`,
  `Matrix.conjTranspose_mul_self_mul_eq_of_isUnitaryFullSVD`,
  `Matrix.isUnitaryReducedSVD_of_isUnitaryFullSVD`, `Matrix.exists_unitary_reduced_svd`:
  unconditional existence, spectral identification, Gram equations, and leading-slice extraction.
* `Matrix.mulVec_col_V_of_isUnitaryReducedSVD`,
  `Matrix.conjTranspose_mulVec_col_U_of_isUnitaryReducedSVD`,
  `Matrix.dotProduct_col_U_mulVec_col_V_self`, `Matrix.dotProduct_col_U_mulVec_col_V_ne`,
  `Matrix.conjTranspose_mul_mul_eq_diagonal_of_isUnitaryReducedSVD`,
  `Matrix.range_U_eq_range_of_isUnitaryReducedSVD`,
  `Matrix.range_V_eq_range_conjTranspose_of_isUnitaryReducedSVD`: singular-vector actions,
  biorthogonality, diagonalization, and column/row-space identities.
* `Matrix.exists_isUnitarySVD_rank_two_real`, `Matrix.exists_isUnitarySVD_rank_two_complex`,
  and negative `Fin 2 × Fin 3` sharpness witnesses over `ℝ` and `ℂ`.

## References

* Michał P. Karpowicz, *A theory of meta-factorization*, arXiv:2111.14385 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Rectangular diagonal matrices (`Matrix.rectDiagMatrix`) -/

section RectDiagMatrix

/-- The `m × n` rectangular diagonal matrix with diagonal vector `σ : Fin (min m n) → 𝕜`
placed at entries `(i, j)` with `(i : ℕ) = (j : ℕ)` and `0` elsewhere. -/
def rectDiagMatrix {𝕜 : Type*} [Zero 𝕜] {m n : ℕ} (σ : Fin (min m n) → 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if h : (i : ℕ) = (j : ℕ) then σ ⟨i, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0

/-- Definitional expansion of `Matrix.rectDiagMatrix`. -/
theorem rectDiagMatrix_def {𝕜 : Type*} [Zero 𝕜] {m n : ℕ} (σ : Fin (min m n) → 𝕜) :
    rectDiagMatrix σ =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if h : (i : ℕ) = (j : ℕ) then σ ⟨i, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := rfl

@[simp, grind =]
theorem rectDiagMatrix_apply {𝕜 : Type*} [Zero 𝕜] {m n : ℕ} (σ : Fin (min m n) → 𝕜)
    (i : Fin m) (j : Fin n) :
    rectDiagMatrix σ i j =
      if h : (i : ℕ) = (j : ℕ) then σ ⟨i, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := rfl

@[simp, grind =]
theorem rectDiagMatrix_zero {𝕜 : Type*} [Zero 𝕜] {m n : ℕ} :
    rectDiagMatrix (0 : Fin (min m n) → 𝕜) = 0 := by ext i j; simp

/-- The conjugate transpose of a rectangular diagonal matrix is the rectangular diagonal matrix
with conjugated entries reindexed via `min_comm`. -/
theorem rectDiagMatrix_conjTranspose {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m n : ℕ}
    (σ : Fin (min m n) → 𝕜) :
    (rectDiagMatrix σ)ᴴ = rectDiagMatrix (fun i ↦ star (σ (Fin.cast (min_comm n m) i))) := by
  ext j i
  simp only [conjTranspose_apply, rectDiagMatrix_apply]
  by_cases h : (j : ℕ) = (i : ℕ)
  · rw [dite_eq_left h, dite_eq_left h.symm]; congr 2; exact Fin.ext h.symm
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h), star_zero]

/-- Every rectangular diagonal matrix is upper trapezoidal. -/
theorem rectDiagMatrix_isUpperTrapezoidal {𝕜 : Type*} [Zero 𝕜] {m n : ℕ}
    (σ : Fin (min m n) → 𝕜) : (rectDiagMatrix σ).IsUpperTrapezoidal := by
  rw [isUpperTrapezoidal_iff]; intro i j hij; simp [Nat.ne_of_gt hij]

/-- Left Gram product `S * Sᴴ` of a rectangular diagonal matrix `S = rectDiagMatrix σ`. -/
theorem rectDiagMatrix_mul_conjTranspose {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m n : ℕ}
    (σ : Fin (min m n) → 𝕜) :
    rectDiagMatrix σ * (rectDiagMatrix σ)ᴴ =
      diagonal (fun i : Fin m ↦
        if h : (i : ℕ) < min m n then σ ⟨i, h⟩ * star (σ ⟨i, h⟩) else 0) := by
  ext i i'
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, conjTranspose_apply, rectDiagMatrix_apply]
    by_cases hmin : (i : ℕ) < min m n
    · have hn : (i : ℕ) < n := (Nat.lt_min.mp hmin).2
      rw [dite_eq_left hmin, Finset.sum_eq_single ⟨i, hn⟩]
      · simp
      · intro j _ hj; simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hmin]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hmin (Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩)]
  · simp only [hii', ↓reduceIte, conjTranspose_apply, rectDiagMatrix_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i : ℕ) = (j : ℕ)
    · simp [show (i' : ℕ) ≠ (j : ℕ) from fun h ↦ hii' (Fin.ext (hij.trans h.symm))]
    · simp [hij]

/-- Right Gram product `Sᴴ * S` of a rectangular diagonal matrix `S = rectDiagMatrix σ`. -/
theorem conjTranspose_rectDiagMatrix_mul {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m n : ℕ}
    (σ : Fin (min m n) → 𝕜) :
    (rectDiagMatrix σ)ᴴ * rectDiagMatrix σ =
      diagonal (fun j : Fin n ↦
        if h : (j : ℕ) < min m n then star (σ ⟨j, h⟩) * σ ⟨j, h⟩ else 0) := by
  rw [rectDiagMatrix_conjTranspose]
  have hcast : rectDiagMatrix σ =
      (rectDiagMatrix (fun i ↦ star (σ (Fin.cast (min_comm n m) i))))ᴴ := by
    rw [rectDiagMatrix_conjTranspose]; ext i j; simp only [rectDiagMatrix_apply]
    split_ifs <;> simp
  conv_lhs => enter [2]; rw [hcast]
  rw [rectDiagMatrix_mul_conjTranspose]
  congr 1; funext j
  by_cases h : (j : ℕ) < min n m
  · have h' : (j : ℕ) < min m n := by omega
    simp [h, h']
  · have h' : ¬ (j : ℕ) < min m n := by omega
    simp [h, h']

end RectDiagMatrix

/-! ### 2. Full and reduced unitary SVD predicates -/

section Predicates

/-- Predicate asserting that `(U, σ, V)` is a full unitary singular value decomposition of `A`:
`U` and `V` are unitary, `σ` is nonnegative and nonincreasing, and
`A = U * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) * Vᴴ`. -/
def IsUnitaryFullSVD {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (U : unitaryGroup (Fin m) 𝕜)
    (σ : Fin (min m n) → ℝ) (V : unitaryGroup (Fin n) 𝕜) : Prop :=
  (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
    A = (U : Matrix (Fin m) (Fin m) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) *
      (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ

/-- Definitional characterization of `Matrix.IsUnitaryFullSVD`. -/
theorem isUnitaryFullSVD_def {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (U : unitaryGroup (Fin m) 𝕜)
    (σ : Fin (min m n) → ℝ) (V : unitaryGroup (Fin n) 𝕜) :
    IsUnitaryFullSVD A U σ V ↔
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        A = (U : Matrix (Fin m) (Fin m) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) *
          (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ :=
  Iff.rfl

@[simp, grind =]
theorem isUnitaryFullSVD_iff {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜} :
    IsUnitaryFullSVD A U σ V ↔
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        A = (U : Matrix (Fin m) (Fin m) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) *
          (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ :=
  Iff.rfl

/-- Predicate asserting that `(U₁, σ₁, V₁)` is a reduced unitary singular value decomposition of
`A` of inner rank `k`: `U₁` and `V₁` have unitary columns, `σ₁` is strictly positive and
nonincreasing, and `A = U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ`. -/
def IsUnitaryReducedSVD {𝕜 : Type*} [RCLike 𝕜] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (U₁ : Matrix (Fin m) (Fin k) 𝕜)
    (σ₁ : Fin k → ℝ) (V₁ : Matrix (Fin n) (Fin k) 𝕜) : Prop :=
  U₁.IsUnitaryCols ∧ V₁.IsUnitaryCols ∧ (∀ i, 0 < σ₁ i) ∧ Antitone σ₁ ∧
    A = U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ

/-- Definitional characterization of `Matrix.IsUnitaryReducedSVD`. -/
theorem isUnitaryReducedSVD_def {𝕜 : Type*} [RCLike 𝕜] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (U₁ : Matrix (Fin m) (Fin k) 𝕜)
    (σ₁ : Fin k → ℝ) (V₁ : Matrix (Fin n) (Fin k) 𝕜) :
    IsUnitaryReducedSVD A U₁ σ₁ V₁ ↔
      U₁.IsUnitaryCols ∧ V₁.IsUnitaryCols ∧ (∀ i, 0 < σ₁ i) ∧ Antitone σ₁ ∧
        A = U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ :=
  Iff.rfl

@[simp, grind =]
theorem isUnitaryReducedSVD_iff {𝕜 : Type*} [RCLike 𝕜] {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜} :
    IsUnitaryReducedSVD A U₁ σ₁ V₁ ↔
      U₁ᴴ * U₁ = 1 ∧ V₁ᴴ * V₁ = 1 ∧ (∀ i, 0 < σ₁ i) ∧ Antitone σ₁ ∧
        A = U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ := by
  simp only [isUnitaryReducedSVD_def, isUnitaryCols_iff]

end Predicates

/-! ### 3. Existence, spectral uniqueness, Gram equations, and reduced slice extraction -/

section ExistenceAndSpectral

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma rank_le_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) : A.rank ≤ min m n :=
  le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)

private lemma isUnitaryCols_submatrix_castLE {p q : ℕ} (hqp : q ≤ p)
    {U : Matrix (Fin p) (Fin p) 𝕜} (hU : U ∈ unitaryGroup (Fin p) 𝕜) :
    (U.submatrix id (Fin.castLE hqp)).IsUnitaryCols := by
  rw [isUnitaryCols_iff]
  ext a b
  have hUU : (Uᴴ * U) (Fin.castLE hqp a) (Fin.castLE hqp b) =
      (1 : Matrix (Fin p) (Fin p) 𝕜) (Fin.castLE hqp a) (Fin.castLE hqp b) := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU]
  simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
    Fin.castLE_inj] using hUU

/-- Every `m × n` matrix over `ℝ` or `ℂ` admits a full unitary singular value decomposition whose
singular values equal `(toEuclideanLin A).singularValues`. -/
theorem exists_unitary_full_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : unitaryGroup (Fin m) 𝕜) (V : unitaryGroup (Fin n) 𝕜) (σ : Fin (min m n) → ℝ),
      IsUnitaryFullSVD A U σ V ∧ ∀ i, σ i = (toEuclideanLin A).singularValues i := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U, V₀, hA⟩ := (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let σ : Fin (min m n) → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let Umat : Matrix (Fin m) (Fin m) 𝕜 := U.toMatrix f.toBasis f.toBasis
  let V₁ : Matrix (Fin n) (Fin n) 𝕜 := V₀.toMatrix e.toBasis e.toBasis
  have hUmem : Umat ∈ unitaryGroup (Fin m) 𝕜 := U.toMatrix_mem_unitaryGroup f f
  have hV₁mem : V₁ ∈ unitaryGroup (Fin n) 𝕜 := V₀.toMatrix_mem_unitaryGroup e e
  let Vmem : unitaryGroup (Fin n) 𝕜 := ⟨V₁ᴴ, star_eq_conjTranspose V₁ ▸ Unitary.star_mem hV₁mem⟩
  have hS :
      Matrix.of (fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = (j : ℕ) then ((toEuclideanLin A).singularValues j : 𝕜) else 0) =
        rectDiagMatrix (fun i ↦ (σ i : 𝕜)) := by
    ext i j
    simp only [Matrix.of_apply, rectDiagMatrix_apply, σ]
    split_ifs with h
    · exact congrArg (fun k : ℕ ↦ ((toEuclideanLin A).singularValues k : 𝕜)) h.symm
    · rfl
  have hcU : (U : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      U.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hS, hcU, hcV] at hA
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  have hA_eq :
      A = Umat * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) * (Vmem : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    have hV_eq : (Vmem : Matrix (Fin n) (Fin n) 𝕜)ᴴ = V₁ := conjTranspose_conjTranspose V₁
    rw [hV_eq]
    simpa only [e, f, Umat, V₁, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat
  refine ⟨⟨Umat, hUmem⟩, Vmem, σ,
    (isUnitaryFullSVD_def A ⟨Umat, hUmem⟩ σ Vmem).mpr
      ⟨fun i ↦ (toEuclideanLin A).singularValues_nonneg i,
        fun _ _ hij ↦ (toEuclideanLin A).singularValues_antitone hij, hA_eq⟩,
    fun _ ↦ rfl⟩

private lemma singularValues_rectDiagMatrix_of_le {m n : ℕ} (hnm : n ≤ m)
    {σ : Fin (min m n) → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (j : Fin (min m n)) :
    (toEuclideanLin (rectDiagMatrix (fun i ↦ (σ i : 𝕜)))).singularValues j = σ j := by
  let S : Matrix (Fin m) (Fin n) 𝕜 := rectDiagMatrix (fun i ↦ (σ i : 𝕜))
  let e : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) := EuclideanSpace.basisFun (Fin n) 𝕜
  let μ : Fin n → ℝ := fun k ↦ σ (Fin.cast (min_eq_right hnm).symm k) ^ 2
  have hμ : Antitone μ := fun a b hab ↦
    pow_le_pow_left₀ (hσ _) (hanti (show Fin.cast (min_eq_right hnm).symm a ≤
      Fin.cast (min_eq_right hnm).symm b from hab)) 2
  have hSS : Sᴴ * S = diagonal (fun k : Fin n ↦ (μ k : 𝕜)) := by
    rw [conjTranspose_rectDiagMatrix_mul]; congr 1; funext k
    have hk : (k : ℕ) < min m n := by omega
    rw [dite_eq_left hk]
    simp only [μ, RCLike.star_def, RCLike.conj_ofReal, ← sq, RCLike.ofReal_pow]; rfl
  have heig : ∀ k : Fin n,
      (LinearMap.adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin S) (e k) = (μ k : 𝕜) • e k := by
    intro k; rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same]
    change toEuclideanLin (Sᴴ * S) (e k) = (μ k : 𝕜) • e k
    rw [hSS, toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e (fun k ↦ (μ k : 𝕜)) k
  have hj : (j : ℕ) < n := by omega
  have hsq := (toEuclideanLin S).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ heig
    ⟨j, hj⟩
  have hsq' : (toEuclideanLin S).singularValues j ^ 2 = σ j ^ 2 := by simpa [μ] using hsq
  exact (sq_eq_sq₀ ((toEuclideanLin S).singularValues_nonneg _) (hσ j)).mp hsq'

/-- In any full unitary SVD of `A`, the singular-value vector coincides with
`(toEuclideanLin A).singularValues`. -/
theorem singularValues_eq_of_isUnitaryFullSVD {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (h : IsUnitaryFullSVD A U σ V) (i : Fin (min m n)) :
    σ i = (toEuclideanLin A).singularValues i := by
  obtain ⟨hσ, hanti, hA⟩ := (isUnitaryFullSVD_def A U σ V).mp h
  let S : Matrix (Fin m) (Fin n) 𝕜 := rectDiagMatrix (fun i ↦ (σ i : 𝕜))
  let Vstar : unitaryGroup (Fin n) 𝕜 := star V
  have hVstar : (Vstar : Matrix (Fin n) (Fin n) 𝕜) = (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    rw [Unitary.coe_star, star_eq_conjTranspose]
  have hSV : (toEuclideanLin A).singularValues = (toEuclideanLin S).singularValues := by
    rw [hA, ← hVstar, singularValues_toEuclideanLin_mul_unitary,
      singularValues_toEuclideanLin_unitary_mul]
  rw [hSV]
  rcases le_total n m with hnm | hmn
  · exact (singularValues_rectDiagMatrix_of_le hnm hσ hanti i).symm
  · let σ' : Fin (min n m) → ℝ := fun k ↦ σ (Fin.cast (min_comm n m) k)
    have hS' : Sᴴ = rectDiagMatrix (fun k ↦ (σ' k : 𝕜)) := by
      rw [rectDiagMatrix_conjTranspose]; congr 1; funext k
      simp [σ', RCLike.star_def, RCLike.conj_ofReal]
    have hσ' : ∀ k, 0 ≤ σ' k := fun k ↦ hσ _
    have hanti' : Antitone σ' := fun a b hab ↦
      hanti (show Fin.cast (min_comm n m) a ≤ Fin.cast (min_comm n m) b from hab)
    have hadj : (toEuclideanLin Sᴴ).singularValues = (toEuclideanLin S).singularValues := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    have hres := singularValues_rectDiagMatrix_of_le (𝕜 := 𝕜) hmn hσ' hanti'
      (Fin.cast (min_comm m n) i)
    have hcast : Fin.cast (min_comm n m) (Fin.cast (min_comm m n) i) = i := Fin.ext rfl
    simpa only [← hS', hadj, σ', hcast, Fin.val_cast] using hres.symm

/-- Left Gram eigenvalue equation `(A * Aᴴ) * U = U * (S * Sᴴ)` for any full unitary SVD. -/
theorem mul_conjTranspose_mul_eq_of_isUnitaryFullSVD {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (h : IsUnitaryFullSVD A U σ V) :
    (A * Aᴴ) * (U : Matrix (Fin m) (Fin m) 𝕜) =
      (U : Matrix (Fin m) (Fin m) 𝕜) *
        (rectDiagMatrix (fun i ↦ (σ i : 𝕜)) * (rectDiagMatrix (fun i ↦ (σ i : 𝕜)))ᴴ) := by
  obtain ⟨_, _, hA⟩ := (isUnitaryFullSVD_def A U σ V).mp h
  let S := rectDiagMatrix (fun i ↦ (σ i : 𝕜))
  have hUU : (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp U.property]
  have hVV : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp V.property]
  calc (A * Aᴴ) * (U : Matrix (Fin m) (Fin m) 𝕜)
      = ((U : Matrix (Fin m) (Fin m) 𝕜) * S * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
          ((U : Matrix (Fin m) (Fin m) 𝕜) * S * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᴴ *
          (U : Matrix (Fin m) (Fin m) 𝕜) := by rw [hA]
    _ = (U : Matrix (Fin m) (Fin m) 𝕜) * S *
          ((V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜)) * Sᴴ *
          ((U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜)) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (U : Matrix (Fin m) (Fin m) 𝕜) * (S * Sᴴ) := by
        rw [hVV, Matrix.mul_one, hUU, Matrix.mul_one, Matrix.mul_assoc]

/-- Right Gram eigenvalue equation `(Aᴴ * A) * V = V * (Sᴴ * S)` for any full unitary SVD. -/
theorem conjTranspose_mul_self_mul_eq_of_isUnitaryFullSVD {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (h : IsUnitaryFullSVD A U σ V) :
    (Aᴴ * A) * (V : Matrix (Fin n) (Fin n) 𝕜) =
      (V : Matrix (Fin n) (Fin n) 𝕜) *
        ((rectDiagMatrix (fun i ↦ (σ i : 𝕜)))ᴴ * rectDiagMatrix (fun i ↦ (σ i : 𝕜))) := by
  obtain ⟨_, _, hA⟩ := (isUnitaryFullSVD_def A U σ V).mp h
  let S := rectDiagMatrix (fun i ↦ (σ i : 𝕜))
  have hUU : (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp U.property]
  have hVV : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp V.property]
  calc (Aᴴ * A) * (V : Matrix (Fin n) (Fin n) 𝕜)
      = ((U : Matrix (Fin m) (Fin m) 𝕜) * S * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᴴ *
          ((U : Matrix (Fin m) (Fin m) 𝕜) * S * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
          (V : Matrix (Fin n) (Fin n) 𝕜) := by rw [hA]
    _ = (V : Matrix (Fin n) (Fin n) 𝕜) * Sᴴ *
          ((U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜)) * S *
          ((V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜)) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (V : Matrix (Fin n) (Fin n) 𝕜) * (Sᴴ * S) := by
        rw [hUU, Matrix.mul_one, hVV, Matrix.mul_one, Matrix.mul_assoc]

/-- Leading-slice extraction: restricting any full unitary SVD of `A` to the leading `A.rank`
columns of `U` and `V` yields a reduced unitary SVD of `A`. -/
theorem isUnitaryReducedSVD_of_isUnitaryFullSVD {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (h : IsUnitaryFullSVD A U σ V) (hrank : A.rank ≤ min m n) :
    IsUnitaryReducedSVD A
      ((U : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE (hrank.trans (min_le_left m n))))
      (fun i ↦ σ (Fin.castLE hrank i))
      ((V : Matrix (Fin n) (Fin n) 𝕜).submatrix id
        (Fin.castLE (hrank.trans (min_le_right m n)))) := by
  have hσ_eq : ∀ i, σ i = (toEuclideanLin A).singularValues i :=
    singularValues_eq_of_isUnitaryFullSVD h
  obtain ⟨_, hanti, hA⟩ := (isUnitaryFullSVD_def A U σ V).mp h
  have hkm : A.rank ≤ m := hrank.trans (min_le_left m n)
  have hkn : A.rank ≤ n := hrank.trans (min_le_right m n)
  let U₁ := (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE hkm)
  let V₁ := (V : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE hkn)
  let σ₁ : Fin A.rank → ℝ := fun i ↦ σ (Fin.castLE hrank i)
  refine (isUnitaryReducedSVD_def A U₁ σ₁ V₁).mpr ⟨isUnitaryCols_submatrix_castLE hkm U.property,
    isUnitaryCols_submatrix_castLE hkn V.property, ?_, fun a b hab ↦ hanti hab, ?_⟩
  · intro i; dsimp only [σ₁]
    rw [hσ_eq, LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin]
    exact i.isLt
  · have htail : ∀ (a : Fin m) (b : Fin n), A.rank ≤ (b : ℕ) →
        ((U : Matrix (Fin m) (Fin m) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜))) a b = 0 := by
      intro a b hb; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [rectDiagMatrix_apply]; split_ifs with htb
      · have hzero : σ ⟨t, Nat.lt_min.2 ⟨t.isLt, htb ▸ b.isLt⟩⟩ = 0 := by
          rw [hσ_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
            ← A.rank_eq_finrank_range_toEuclideanLin]
          exact htb.symm ▸ hb
        simp [hzero]
      · simp
    have hlead : ∀ (a : Fin m) (t : Fin A.rank),
        ((U : Matrix (Fin m) (Fin m) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜))) a
          (Fin.castLE hkn t) = U₁ a t * (σ₁ t : 𝕜) := by
      intro a t; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hkm t)]
      · simp only [rectDiagMatrix_apply, Fin.val_castLE, U₁, σ₁, submatrix_apply, id_eq]; rfl
      · intro s _ hs; simp [show (s : ℕ) ≠ (t : ℕ) from fun hst ↦ hs (Fin.ext hst)]
      · intro hs; exact absurd (Finset.mem_univ _) hs
    ext r c; conv_lhs => rw [hA]
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image (Fin.castLE hkn)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hkn hab]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hlead r t, mul_diagonal, conjTranspose_apply, conjTranspose_apply]; rfl
    · intro b _ hb
      have hle : A.rank ≤ (b : ℕ) := by
        by_contra hlt
        exact hb (Finset.mem_image.mpr ⟨⟨b, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [htail r b hle, zero_mul]

/-- Unconditional existence of a reduced unitary singular value decomposition of `A` of inner rank
`A.rank`, whose singular values match `(toEuclideanLin A).singularValues`. -/
theorem exists_unitary_reduced_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U₁ : Matrix (Fin m) (Fin A.rank) 𝕜) (V₁ : Matrix (Fin n) (Fin A.rank) 𝕜)
      (σ₁ : Fin A.rank → ℝ),
      IsUnitaryReducedSVD A U₁ σ₁ V₁ ∧ ∀ i, σ₁ i = (toEuclideanLin A).singularValues i := by
  obtain ⟨U, V, σ, hSVD, hσ⟩ := exists_unitary_full_svd A
  have hrank : A.rank ≤ min m n := rank_le_min A
  exact ⟨_, _, _, isUnitaryReducedSVD_of_isUnitaryFullSVD hSVD hrank,
    fun i ↦ hσ (Fin.castLE hrank i)⟩

end ExistenceAndSpectral

/-! ### 4. Singular-vector and fundamental-subspace identities for reduced unitary SVDs -/

section ReducedSVDSpectral

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Taking the conjugate transpose of a reduced unitary SVD of `A` yields a reduced unitary SVD of
`Aᴴ` with left and right singular-vector matrices swapped. -/
theorem isUnitaryReducedSVD_conjTranspose {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) :
    IsUnitaryReducedSVD Aᴴ V₁ σ₁ U₁ := by
  obtain ⟨hU, hV, hpos, hanti, hA⟩ := (isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h
  refine (isUnitaryReducedSVD_def Aᴴ V₁ σ₁ U₁).mpr ⟨hV, hU, hpos, hanti, ?_⟩
  have hdiag : (diagonal (fun i ↦ (σ₁ i : 𝕜)))ᴴ = diagonal (fun i ↦ (σ₁ i : 𝕜)) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp [RCLike.star_def, RCLike.conj_ofReal]
  calc Aᴴ = (U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ)ᴴ := by rw [hA]
    _ = V₁ * (diagonal (fun i ↦ (σ₁ i : 𝕜)))ᴴ * U₁ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = V₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * U₁ᴴ := by rw [hdiag]

/-- Right singular vector action: `A *ᵥ vᵢ = σᵢ • uᵢ` for any reduced unitary SVD. -/
theorem mulVec_col_V_of_isUnitaryReducedSVD {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) (i : Fin k) :
    A *ᵥ (fun j ↦ V₁ j i) = (σ₁ i : 𝕜) • (fun r ↦ U₁ r i) := by
  obtain ⟨_, hV, _, _, hA⟩ := (isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h
  have hV_col : V₁ᴴ *ᵥ (fun j ↦ V₁ j i) = Pi.single i 1 := by
    ext l
    have hll := congrFun (congrFun (isUnitaryCols_iff.mp hV) l) i
    simpa only [mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using hll
  have hdiag : diagonal (fun t ↦ (σ₁ t : 𝕜)) *ᵥ Pi.single i 1 = (σ₁ i : 𝕜) • Pi.single i 1 := by
    ext l; rw [mulVec_diagonal]; by_cases hli : l = i <;> simp [hli, Pi.single_eq_of_ne]
  rw [hA, ← mulVec_mulVec, ← mulVec_mulVec, hV_col, hdiag, mulVec_smul, mulVec_single]
  ext r; simp

/-- Left singular vector adjoint action: `Aᴴ *ᵥ uᵢ = σᵢ • vᵢ` for any reduced unitary SVD. -/
theorem conjTranspose_mulVec_col_U_of_isUnitaryReducedSVD {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) (i : Fin k) :
    Aᴴ *ᵥ (fun r ↦ U₁ r i) = (σ₁ i : 𝕜) • (fun j ↦ V₁ j i) :=
  mulVec_col_V_of_isUnitaryReducedSVD (isUnitaryReducedSVD_conjTranspose h) i

/-- Diagonal biorthogonality identity: `star uᵢ ⬝ᵥ (A *ᵥ vᵢ) = σᵢ` for any reduced unitary SVD. -/
theorem dotProduct_col_U_mulVec_col_V_self {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) (i : Fin k) :
    star (fun r ↦ U₁ r i) ⬝ᵥ (A *ᵥ (fun j ↦ V₁ j i)) = (σ₁ i : 𝕜) := by
  have hU := isUnitaryCols_iff.mp ((isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h).1
  have hii : (U₁ᴴ * U₁) i i = 1 := by rw [hU, Matrix.one_apply_eq]
  rw [mulVec_col_V_of_isUnitaryReducedSVD h i, dotProduct_smul, smul_eq_mul]
  have hdot : star (fun r ↦ U₁ r i) ⬝ᵥ (fun r ↦ U₁ r i) = 1 := by
    simpa only [dotProduct, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply] using hii
  rw [hdot, mul_one]

/-- Off-diagonal biorthogonality identity: `star uᵢ ⬝ᵥ (A *ᵥ vₗ) = 0` for `i ≠ l`. -/
theorem dotProduct_col_U_mulVec_col_V_ne {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) {i l : Fin k} (hil : i ≠ l) :
    star (fun r ↦ U₁ r i) ⬝ᵥ (A *ᵥ (fun j ↦ V₁ j l)) = 0 := by
  have hU := isUnitaryCols_iff.mp ((isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h).1
  have hil' : (U₁ᴴ * U₁) i l = 0 := by rw [hU, Matrix.one_apply_ne hil]
  rw [mulVec_col_V_of_isUnitaryReducedSVD h l, dotProduct_smul, smul_eq_mul]
  have hdot : star (fun r ↦ U₁ r i) ⬝ᵥ (fun r ↦ U₁ r l) = 0 := by
    simpa only [dotProduct, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply] using hil'
  rw [hdot, mul_zero]

/-- Two-sided reduced singular-basis diagonalization: `U₁ᴴ * A * V₁ = diagonal σ₁`. -/
theorem conjTranspose_mul_mul_eq_diagonal_of_isUnitaryReducedSVD {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) :
    U₁ᴴ * A * V₁ = diagonal (fun i ↦ (σ₁ i : 𝕜)) := by
  obtain ⟨hU, hV, _, _, hA⟩ := (isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h
  calc U₁ᴴ * A * V₁ = U₁ᴴ * (U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ) * V₁ := by rw [hA]
    _ = (U₁ᴴ * U₁) * diagonal (fun i ↦ (σ₁ i : 𝕜)) * (V₁ᴴ * V₁) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (σ₁ i : 𝕜)) := by
        rw [isUnitaryCols_iff.mp hU, isUnitaryCols_iff.mp hV, Matrix.one_mul, Matrix.mul_one]

/-- In any reduced unitary SVD, the columns of `U₁` span the column space of `A`. -/
theorem range_U_eq_range_of_isUnitaryReducedSVD {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) :
    LinearMap.range U₁.mulVecLin = LinearMap.range A.mulVecLin := by
  obtain ⟨_, hV, hpos, _, hA⟩ := (isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h
  let Dinv : Matrix (Fin k) (Fin k) 𝕜 := diagonal (fun i ↦ ((σ₁ i : 𝕜))⁻¹)
  have hDDinv : diagonal (fun i ↦ (σ₁ i : 𝕜)) * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin k) (α := 𝕜) with i
    exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hpos i).ne')
  have hU₁_eq : U₁ = A * (V₁ * Dinv) := by
    calc U₁ = U₁ * (diagonal (fun i ↦ (σ₁ i : 𝕜)) * Dinv) := by rw [hDDinv, Matrix.mul_one]
      _ = U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * (V₁ᴴ * V₁) * Dinv := by
          rw [isUnitaryCols_iff.mp hV, Matrix.mul_one, Matrix.mul_assoc]
      _ = A * (V₁ * Dinv) := by rw [hA]; simp only [Matrix.mul_assoc]
  refine le_antisymm ?_ ?_
  · rw [hU₁_eq, mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  · rw [hA, Matrix.mul_assoc U₁, mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _

/-- In any reduced unitary SVD, the columns of `V₁` span the row space `range Aᴴ.mulVecLin`. -/
theorem range_V_eq_range_conjTranspose_of_isUnitaryReducedSVD {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {U₁ : Matrix (Fin m) (Fin k) 𝕜}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsUnitaryReducedSVD A U₁ σ₁ V₁) :
    LinearMap.range V₁.mulVecLin = LinearMap.range Aᴴ.mulVecLin :=
  range_U_eq_range_of_isUnitaryReducedSVD (isUnitaryReducedSVD_conjTranspose h)

end ReducedSVDSpectral

/-! ### 5. Concrete `Fin 2 × Fin 3` positive and negative witnesses over `ℝ` and `ℂ` -/

section Witnesses

private lemma isUnitaryCols_padTwoThree {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] :
    (Matrix.of (fun (i : Fin 3) (j : Fin 2) ↦
      if (i : ℕ) = (j : ℕ) then (1 : 𝕜) else 0)).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp

private noncomputable def witnessRealU : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 3 / 5 else -(4 / 5)) else (if j = 0 then 4 / 5 else 3 / 5)

private noncomputable def witnessRealV : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else if j = 1 then 3 / 5 else 4 / 5)
    else if i = 1 then (if j = 0 then 1 else 0)
    else (if j = 0 then 0 else if j = 1 then 4 / 5 else -(3 / 5))

private noncomputable def witnessComplexU : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 3 / 5 else -(4 / 5) * Complex.I)
    else (if j = 0 then 4 / 5 else (3 / 5) * Complex.I)

private noncomputable def witnessComplexV : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else if j = 1 then 3 / 5 else 4 / 5)
    else if i = 1 then (if j = 0 then Complex.I else 0)
    else (if j = 0 then 0 else if j = 1 then (4 / 5) * Complex.I else -(3 / 5) * Complex.I)

private lemma real_rot_unitary : witnessRealU ∈ unitaryGroup (Fin 2) ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessRealU] <;> norm_num

private lemma real_right_unitary : witnessRealV ∈ unitaryGroup (Fin 3) ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [witnessRealV] <;> norm_num

private lemma complex_left_unitary : witnessComplexU ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessComplexU, Complex.ext_iff] <;> norm_num

private lemma complex_right_unitary : witnessComplexV ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [witnessComplexV, Complex.ext_iff] <;> norm_num

/-- Positive `Fin 2 × Fin 3` real witness: the non-diagonal integer matrix `[[-12, 30, -16],
[9, 40, 12]]` has rank `2` and admits explicit full and reduced unitary SVDs. -/
theorem exists_isUnitarySVD_rank_two_real :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ), (∀ i j, A i j ≠ 0) ∧ A.rank = 2 ∧
      (∃ (U : unitaryGroup (Fin 2) ℝ) (V : unitaryGroup (Fin 3) ℝ) (σ : Fin (min 2 3) → ℝ),
        IsUnitaryFullSVD A U σ V) ∧
      (∃ (U₁ : Matrix (Fin 2) (Fin 2) ℝ) (V₁ : Matrix (Fin 3) (Fin 2) ℝ) (σ₁ : Fin 2 → ℝ),
        IsUnitaryReducedSVD A U₁ σ₁ V₁) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -12 else if j = 1 then 30 else -16)
      else (if j = 0 then 9 else if j = 1 then 40 else 12)
  let U : unitaryGroup (Fin 2) ℝ := ⟨witnessRealU, real_rot_unitary⟩
  let V : unitaryGroup (Fin 3) ℝ := ⟨witnessRealV, real_right_unitary⟩
  let σ : Fin (min 2 3) → ℝ := fun i ↦ if i.val = 0 then 50 else 25
  have hfull : IsUnitaryFullSVD A U σ V := by
    refine (isUnitaryFullSVD_def A U σ V).mpr ⟨fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases i <;> simp [σ]
    · fin_cases a <;> fin_cases b <;> simp [σ] at hab ⊢; norm_num
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [A, U, V, witnessRealU, witnessRealV, σ] <;> norm_num
  let V₁ : Matrix (Fin 3) (Fin 2) ℝ := witnessRealV.submatrix id (Fin.castLE (by decide))
  let σ₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 50 else 25
  have hU₁ : witnessRealU.IsUnitaryCols := IsUnitaryCols.of_mem_unitaryGroup U.property
  have hV₁ : V₁.IsUnitaryCols := isUnitaryCols_submatrix_castLE (by decide) V.property
  have hred : IsUnitaryReducedSVD A witnessRealU σ₁ V₁ := by
    refine (isUnitaryReducedSVD_def A witnessRealU σ₁ V₁).mpr
      ⟨hU₁, hV₁, fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases i <;> simp [σ₁]
    · fin_cases a <;> fin_cases b <;> simp [σ₁] at hab ⊢; norm_num
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [A, witnessRealU, V₁, witnessRealV, σ₁] <;> norm_num
  have hrank : A.rank = 2 := by
    rw [← Matrix.finrank_range_mulVecLin, ← range_U_eq_range_of_isUnitaryReducedSVD hred,
      Matrix.finrank_range_mulVecLin]
    exact hU₁.rank_eq_card.trans (Fintype.card_fin 2)
  refine ⟨A, fun i j ↦ ?_, hrank, ⟨U, V, σ, hfull⟩, ⟨witnessRealU, V₁, σ₁, hred⟩⟩
  fin_cases i <;> fin_cases j <;> simp [A]

/-- Positive `Fin 2 × Fin 3` complex witness: a non-diagonal rank-2 matrix with genuinely non-real
Gaussian-integer entries admitting explicit full and reduced unitary SVDs. -/
theorem exists_isUnitarySVD_rank_two_complex :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℂ),
      (∀ i j, A i j ≠ 0) ∧ (∃ i j, (A i j).im ≠ 0) ∧ A.rank = 2 ∧
      (∃ (U : unitaryGroup (Fin 2) ℂ) (V : unitaryGroup (Fin 3) ℂ) (σ : Fin (min 2 3) → ℝ),
        IsUnitaryFullSVD A U σ V) ∧
      (∃ (U₁ : Matrix (Fin 2) (Fin 2) ℂ) (V₁ : Matrix (Fin 3) (Fin 2) ℂ) (σ₁ : Fin 2 → ℝ),
        IsUnitaryReducedSVD A U₁ σ₁ V₁) := by
  let A : Matrix (Fin 2) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -12 * Complex.I else if j = 1 then -30 * Complex.I else -16)
      else (if j = 0 then 9 * Complex.I else if j = 1 then -40 * Complex.I else 12)
  let U : unitaryGroup (Fin 2) ℂ := ⟨witnessComplexU, complex_left_unitary⟩
  let V : unitaryGroup (Fin 3) ℂ := ⟨witnessComplexV, complex_right_unitary⟩
  let σ : Fin (min 2 3) → ℝ := fun i ↦ if i.val = 0 then 50 else 25
  have hfull : IsUnitaryFullSVD A U σ V := by
    refine (isUnitaryFullSVD_def A U σ V).mpr ⟨fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases i <;> simp [σ]
    · fin_cases a <;> fin_cases b <;> simp [σ] at hab ⊢; norm_num
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [A, U, V, witnessComplexU, witnessComplexV, σ, Complex.ext_iff] <;> norm_num
  let V₁ : Matrix (Fin 3) (Fin 2) ℂ := witnessComplexV.submatrix id (Fin.castLE (by decide))
  let σ₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 50 else 25
  have hU₁ : witnessComplexU.IsUnitaryCols := IsUnitaryCols.of_mem_unitaryGroup U.property
  have hV₁ : V₁.IsUnitaryCols := isUnitaryCols_submatrix_castLE (by decide) V.property
  have hred : IsUnitaryReducedSVD A witnessComplexU σ₁ V₁ := by
    refine (isUnitaryReducedSVD_def A witnessComplexU σ₁ V₁).mpr
      ⟨hU₁, hV₁, fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases i <;> simp [σ₁]
    · fin_cases a <;> fin_cases b <;> simp [σ₁] at hab ⊢; norm_num
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [A, witnessComplexU, V₁, witnessComplexV, σ₁, Complex.ext_iff] <;> norm_num
  have hrank : A.rank = 2 := by
    rw [← Matrix.finrank_range_mulVecLin, ← range_U_eq_range_of_isUnitaryReducedSVD hred,
      Matrix.finrank_range_mulVecLin]
    exact hU₁.rank_eq_card.trans (Fintype.card_fin 2)
  refine ⟨A, fun i j ↦ ?_, ⟨0, 0, by simp [A]⟩, hrank, ⟨U, V, σ, hfull⟩,
    ⟨witnessComplexU, V₁, σ₁, hred⟩⟩
  fin_cases i <;> fin_cases j <;> simp [A, Complex.ext_iff]

/-- Negative `Fin 2 × Fin 3` real witness: a valid nonnegative rank-2 factorization with unitary
columns fails `IsUnitaryReducedSVD` when one of the singular values in `σ₁` is zero. -/
theorem exists_not_isUnitaryReducedSVD_zero_sigma_real :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (U₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (σ₁ : Fin 2 → ℝ) (V₁ : Matrix (Fin 3) (Fin 2) ℝ),
      U₁.IsUnitaryCols ∧ V₁.IsUnitaryCols ∧ (∀ i, 0 ≤ σ₁ i) ∧ Antitone σ₁ ∧
        A = U₁ * diagonal (fun i ↦ (σ₁ i : ℝ)) * V₁ᴴ ∧ ¬ IsUnitaryReducedSVD A U₁ σ₁ V₁ := by
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let σ₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let A : Matrix (Fin 2) (Fin 3) ℝ := U₁ * diagonal (fun i ↦ (σ₁ i : ℝ)) * V₁ᴴ
  refine ⟨A, U₁, σ₁, V₁, isUnitaryCols_one, isUnitaryCols_padTwoThree, fun i ↦ ?_,
    fun a b hab ↦ ?_, rfl, fun h ↦ ?_⟩
  · fin_cases i <;> simp [σ₁]
  · fin_cases a <;> fin_cases b <;> simp [σ₁] at hab ⊢
  · have hpos := ((isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h).2.2.1 1; simp [σ₁] at hpos

/-- Negative `Fin 2 × Fin 3` complex witness: a factorization with unitary columns and antitone
`σ₁` fails `IsUnitaryReducedSVD` when `σ₁` has a negative entry. -/
theorem exists_not_isUnitaryReducedSVD_neg_sigma_complex :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℂ) (U₁ : Matrix (Fin 2) (Fin 2) ℂ)
      (σ₁ : Fin 2 → ℝ) (V₁ : Matrix (Fin 3) (Fin 2) ℂ),
      U₁.IsUnitaryCols ∧ V₁.IsUnitaryCols ∧ Antitone σ₁ ∧
        A = U₁ * diagonal (fun i ↦ (σ₁ i : ℂ)) * V₁ᴴ ∧ ¬ IsUnitaryReducedSVD A U₁ σ₁ V₁ := by
  let U₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let V₁ : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let σ₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let A : Matrix (Fin 2) (Fin 3) ℂ := U₁ * diagonal (fun i ↦ (σ₁ i : ℂ)) * V₁ᴴ
  refine ⟨A, U₁, σ₁, V₁, isUnitaryCols_one, isUnitaryCols_padTwoThree, fun a b hab ↦ ?_, rfl,
    fun h ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [σ₁] at hab ⊢
  · have hpos := ((isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h).2.2.1 1; norm_num [σ₁] at hpos

/-- Negative `Fin 2 × Fin 3` witness over `[RCLike 𝕜]`: even when `V₁` has unitary columns, `σ₁`
is strictly positive and antitone, and `A = U₁ * diagonal σ₁ * V₁ᴴ`, `IsUnitaryReducedSVD` fails
whenever `U₁` does not have unitary columns. -/
theorem exists_not_isUnitaryReducedSVD_not_isUnitaryCols {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 2) (Fin 3) 𝕜) (U₁ : Matrix (Fin 2) (Fin 2) 𝕜)
      (σ₁ : Fin 2 → ℝ) (V₁ : Matrix (Fin 3) (Fin 2) 𝕜),
      V₁.IsUnitaryCols ∧ (∀ i, 0 < σ₁ i) ∧ Antitone σ₁ ∧
        A = U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ ∧ ¬ IsUnitaryReducedSVD A U₁ σ₁ V₁ := by
  let U₁ : Matrix (Fin 2) (Fin 2) 𝕜 := (2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  let V₁ : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let σ₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let A : Matrix (Fin 2) (Fin 3) 𝕜 := U₁ * diagonal (fun i ↦ (σ₁ i : 𝕜)) * V₁ᴴ
  refine ⟨A, U₁, σ₁, V₁, isUnitaryCols_padTwoThree, fun i ↦ ?_, fun a b hab ↦ ?_, rfl,
    fun h ↦ ?_⟩
  · fin_cases i <;> simp [σ₁]
  · fin_cases a <;> fin_cases b <;> simp [σ₁] at hab ⊢
  · have hU := isUnitaryCols_iff.mp ((isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp h).1
    have h00 := congrFun (congrFun hU 0) 0
    simp only [U₁, conjTranspose_smul, smul_mul, mul_smul_comm, Matrix.one_mul, conjTranspose_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, star_ofNat] at h00
    have h4 : ((4 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by push_cast; linear_combination h00
    have h4' : (4 : ℝ) = 1 := RCLike.ofReal_inj.mp h4; norm_num at h4'

/-- Negative `Fin 2 × Fin 3` witness over `[RCLike 𝕜]`: `IsUnitaryFullSVD` fails when `σ` is
nonnegative and `A = U * rectDiagMatrix σ * Vᴴ`, yet `σ` is not antitone. -/
theorem exists_not_isUnitaryFullSVD_not_antitone {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 2) (Fin 3) 𝕜) (U : unitaryGroup (Fin 2) 𝕜)
      (σ : Fin (min 2 3) → ℝ) (V : unitaryGroup (Fin 3) 𝕜),
      (∀ i, 0 ≤ σ i) ∧
        A = (U : Matrix (Fin 2) (Fin 2) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) *
          (V : Matrix (Fin 3) (Fin 3) 𝕜)ᴴ ∧
        ¬ IsUnitaryFullSVD A U σ V := by
  let σ : Fin (min 2 3) → ℝ := fun i ↦ if i.val = 0 then 1 else 2
  let A : Matrix (Fin 2) (Fin 3) 𝕜 :=
    (1 : Matrix (Fin 2) (Fin 2) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) *
      (1 : Matrix (Fin 3) (Fin 3) 𝕜)ᴴ
  refine ⟨A, 1, σ, 1, fun i ↦ ?_, rfl, fun h ↦ ?_⟩
  · fin_cases i <;> simp [σ]
  · have hanti := ((isUnitaryFullSVD_def A 1 σ 1).mp h).2.1
    have hle : σ ⟨1, by decide⟩ ≤ σ ⟨0, by decide⟩ := hanti (by decide)
    norm_num [σ] at hle

end Witnesses

end Matrix
