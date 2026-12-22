module

public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Minimal Cholesky Factorization, Chronological Inverses, and Singular Real LQ Decomposition

For square matrices over a finite linear order (`[Fintype ι] [LinearOrder ι]`, in particular
`Fin n`), this module develops:
- **Triangular positivity and minimality predicates**: `Matrix.IsNonnegDiagLowerTriangular`,
  `Matrix.IsPosDiagLowerTriangular`, and `Matrix.IsMinimalLowerTriangular` on Mathlib's
  `Matrix.IsLowerTriangular` (`BlockTriangular`), with closure, determinant, inverse, and
  `TauCeti.PosDiagLowerTriangular` bridge lemmas.
- **Minimal (chronological) Cholesky factorization**: uniqueness over any linearly ordered field
  (`Matrix.IsMinimalLowerTriangular.eq_of_mul_transpose_eq`), existence for every real positive
  semidefinite matrix via Gram–Schmidt expansion on finite linear orders, and the gated canonical
  factor `Matrix.PosSemidef.minimalCholesky (hA : A.PosSemidef)`.
- **Active diagonal index set and chronological inverse**: `Matrix.activeDiagIndexSet`,
  `Matrix.activeEmbedding`, and `Matrix.chronologicalInv` (`E_I * (L_{I,I})⁻¹ * E_Iᵀ`), with
  lower-triangularity, support, diagonal inversion, coordinate-projection, Penrose `{1, 2, 4}`,
  and positive-diagonal inverse identities.
- **Singular real `LQ` factorization and Gram orthogonal equivalence**: every real square matrix
  factors as `A = L * Q` with `L.IsMinimalLowerTriangular` and `Q ∈ Matrix.orthogonalGroup ι ℝ`,
  yielding `A * Aᵀ = B * Bᵀ ↔ ∃ Q ∈ orthogonalGroup ι ℝ, A = B * Q`.
- **`Fin 2` non-vacuity and sharpness witnesses**: strict hierarchy separation
  (`IsPosDiag ⊊ IsMinimal ⊊ IsNonnegDiag ⊊ IsLowerTriangular`), non-uniqueness without minimality,
  failure of product closure for minimality, and a rank-one minimal factor `L₁` with
  `(L₁ * L₁⊖)ᵀ ≠ L₁ * L₁⊖` (`L₁⊖ ≠ L₁⁺`).

## Main declarations

- `Matrix.IsNonnegDiagLowerTriangular`, `Matrix.IsPosDiagLowerTriangular`,
  `Matrix.IsMinimalLowerTriangular`, `Matrix.IsPosDiagLowerTriangular.det_pos`,
  `Matrix.IsPosDiagLowerTriangular.isUnit_det`, `Matrix.IsPosDiagLowerTriangular.inv`,
  `Matrix.IsPosDiagLowerTriangular.toTauCeti`.
- `Matrix.IsMinimalLowerTriangular.eq_of_mul_transpose_eq`,
  `Matrix.PosSemidef.existsUnique_isMinimalLowerTriangular_mul_transpose`,
  `Matrix.posSemidef_iff_exists_isMinimalLowerTriangular_mul_transpose`,
  `Matrix.PosSemidef.minimalCholesky`, `Matrix.PosSemidef.minimalCholesky_isMinimal`,
  `Matrix.PosSemidef.minimalCholesky_mul_transpose`,
  `Matrix.PosSemidef.minimalCholesky_eq_of_isMinimal`, `Matrix.PosSemidef.minimalCholesky_zero`,
  `Matrix.PosSemidef.minimalCholesky_one`, `Matrix.PosSemidef.minimalCholesky_diagonal`,
  `Matrix.PosSemidef.minimalCholesky_smul`, `Matrix.PosSemidef.minimalCholesky_mul_transpose_self`,
  `Matrix.PosSemidef.minimalCholesky_isPosDiag_of_posDef`,
  `Matrix.PosSemidef.minimalCholesky_eq_tauCeti_cholesky`.
- `Matrix.activeDiagIndexSet`, `Matrix.activeEmbedding`, `Matrix.chronologicalInv`,
  `Matrix.IsMinimalLowerTriangular.chronologicalInv_isMinimal`,
  `Matrix.IsMinimalLowerTriangular.chronologicalInv_mul_self`,
  `Matrix.IsMinimalLowerTriangular.mul_chronologicalInv_mul_self`,
  `Matrix.IsMinimalLowerTriangular.chronologicalInv_mul_self_mul_chronologicalInv`,
  `Matrix.IsPosDiagLowerTriangular.chronologicalInv_eq_inv`.
- `Matrix.IsMinimalLowerTriangular.exists_orthogonal_eq_mul_of_mul_transpose_eq`,
  `Matrix.exists_orthogonal_eq_minimalCholesky_mul`,
  `Matrix.exists_isMinimalLowerTriangular_mul_orthogonal`,
  `Matrix.exists_isNonnegDiagLowerTriangular_mul_orthogonal`,
  `Matrix.mul_transpose_self_eq_iff_exists_orthogonal_mul`.
- `Matrix.singularMinimalDiagFinTwo`, `Matrix.singularNonMinimalFinTwo`,
  `Matrix.singularMinimalRankOneFinTwo`, `Matrix.minimalCholesky_fin_two_witnesses`,
  `Matrix.chronologicalInv_not_symm_mul_fin_two`,
  `Matrix.exists_isMinimal_not_isMinimal_mul_fin_two`.

## References

* Fenglong Song, Roland Schwan, Yuwen Chen, Colin N. Jones, *Parallel KKT Solver in PIQP for
  Multistage Optimization*, arXiv:2511.00946 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### Lower-Triangular Positivity and Minimality Predicates -/

section TriangularPredicates

variable {ι R : Type*}

section NonnegDiag

/-- A square matrix is lower triangular with nonnegative diagonal entries when
`L.IsLowerTriangular` and `∀ i, 0 ≤ L i i`. -/
def IsNonnegDiagLowerTriangular [LT ι] [Zero R] [LE R] (L : Matrix ι ι R) : Prop :=
  L.IsLowerTriangular ∧ ∀ i, 0 ≤ L i i

theorem isNonnegDiagLowerTriangular_def [LT ι] [Zero R] [LE R] (L : Matrix ι ι R) :
    L.IsNonnegDiagLowerTriangular = (L.IsLowerTriangular ∧ ∀ i, 0 ≤ L i i) := rfl

theorem isNonnegDiagLowerTriangular_iff [LT ι] [Zero R] [LE R] {L : Matrix ι ι R} :
    L.IsNonnegDiagLowerTriangular ↔ L.IsLowerTriangular ∧ ∀ i, 0 ≤ L i i := Iff.rfl

theorem IsNonnegDiagLowerTriangular.isLowerTriangular [LT ι] [Zero R] [LE R]
    {L : Matrix ι ι R} (hL : L.IsNonnegDiagLowerTriangular) : L.IsLowerTriangular := hL.1

theorem IsNonnegDiagLowerTriangular.diag_nonneg [LT ι] [Zero R] [LE R]
    {L : Matrix ι ι R} (hL : L.IsNonnegDiagLowerTriangular) (i : ι) : 0 ≤ L i i := hL.2 i

@[simp] theorem isNonnegDiagLowerTriangular_zero [LT ι] [Zero R] [Preorder R] :
    (0 : Matrix ι ι R).IsNonnegDiagLowerTriangular := ⟨BlockTriangular.zero, fun _ ↦ le_rfl⟩

@[simp] theorem isNonnegDiagLowerTriangular_one [Preorder ι] [DecidableEq ι] [Zero R] [One R]
    [LE R] [ZeroLEOneClass R] : (1 : Matrix ι ι R).IsNonnegDiagLowerTriangular :=
  ⟨blockTriangular_one, fun i ↦ by simp only [one_apply_eq]; exact zero_le_one⟩

@[simp] theorem isNonnegDiagLowerTriangular_diagonal_iff [Preorder ι] [DecidableEq ι] [Zero R]
    [LE R] {d : ι → R} : (diagonal d).IsNonnegDiagLowerTriangular ↔ ∀ i, 0 ≤ d i :=
  ⟨fun h i ↦ by simpa using h.2 i,
    fun hd ↦ ⟨blockTriangular_diagonal d, fun i ↦ by simpa using hd i⟩⟩

theorem IsNonnegDiagLowerTriangular.smul [LT ι] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {L : Matrix ι ι R} (hL : L.IsNonnegDiagLowerTriangular) {c : R} (hc : 0 ≤ c) :
    (c • L).IsNonnegDiagLowerTriangular :=
  ⟨fun _ _ hij ↦ by simp [hL.1 hij], fun i ↦ mul_nonneg hc (hL.2 i)⟩

theorem IsNonnegDiagLowerTriangular.add [LT ι] [AddMonoid R] [Preorder R] [AddLeftMono R]
    {L M : Matrix ι ι R} (hL : L.IsNonnegDiagLowerTriangular)
    (hM : M.IsNonnegDiagLowerTriangular) : (L + M).IsNonnegDiagLowerTriangular :=
  ⟨hL.1.add hM.1, fun i ↦ add_nonneg (hL.2 i) (hM.2 i)⟩

theorem IsNonnegDiagLowerTriangular.mul [Fintype ι] [LinearOrder ι] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {L M : Matrix ι ι R} (hL : L.IsNonnegDiagLowerTriangular)
    (hM : M.IsNonnegDiagLowerTriangular) : (L * M).IsNonnegDiagLowerTriangular :=
  ⟨hL.1.mul hM.1, fun i ↦ by
    rw [mul_apply_diag_of_isLowerTriangular hL.1 hM.1]; exact mul_nonneg (hL.2 i) (hM.2 i)⟩

theorem IsNonnegDiagLowerTriangular.submatrix {κ : Type*} [Preorder ι] [Preorder κ] [Zero R]
    [LE R] {L : Matrix ι ι R} (hL : L.IsNonnegDiagLowerTriangular) {f : κ → ι}
    (hf : StrictMono f) : (L.submatrix f f).IsNonnegDiagLowerTriangular :=
  ⟨fun _ _ hij ↦ hL.1 (hf hij), fun i ↦ hL.2 (f i)⟩

end NonnegDiag

section PosDiag

/-- A square matrix is lower triangular with strictly positive diagonal entries when
`L.IsLowerTriangular` and `∀ i, 0 < L i i`. -/
def IsPosDiagLowerTriangular [LT ι] [Zero R] [LT R] (L : Matrix ι ι R) : Prop :=
  L.IsLowerTriangular ∧ ∀ i, 0 < L i i

theorem isPosDiagLowerTriangular_def [LT ι] [Zero R] [LT R] (L : Matrix ι ι R) :
    L.IsPosDiagLowerTriangular = (L.IsLowerTriangular ∧ ∀ i, 0 < L i i) := rfl

theorem isPosDiagLowerTriangular_iff [LT ι] [Zero R] [LT R] {L : Matrix ι ι R} :
    L.IsPosDiagLowerTriangular ↔ L.IsLowerTriangular ∧ ∀ i, 0 < L i i := Iff.rfl

theorem IsPosDiagLowerTriangular.isLowerTriangular [LT ι] [Zero R] [LT R] {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) : L.IsLowerTriangular := hL.1

theorem IsPosDiagLowerTriangular.diag_pos [LT ι] [Zero R] [LT R] {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) (i : ι) : 0 < L i i := hL.2 i

theorem IsPosDiagLowerTriangular.diag_ne_zero [LT ι] [Zero R] [Preorder R] {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) (i : ι) : L i i ≠ 0 := (hL.2 i).ne'

theorem IsPosDiagLowerTriangular.isNonnegDiagLowerTriangular [LT ι] [Zero R] [Preorder R]
    {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) : L.IsNonnegDiagLowerTriangular :=
  ⟨hL.1, fun i ↦ (hL.2 i).le⟩

@[simp] theorem isPosDiagLowerTriangular_one [Preorder ι] [DecidableEq ι] [Semiring R]
    [PartialOrder R] [IsStrictOrderedRing R] : (1 : Matrix ι ι R).IsPosDiagLowerTriangular :=
  ⟨blockTriangular_one, fun i ↦ by simp only [one_apply_eq]; exact zero_lt_one⟩

@[simp] theorem isPosDiagLowerTriangular_diagonal_iff [Preorder ι] [DecidableEq ι] [Zero R] [LT R]
    {d : ι → R} : (diagonal d).IsPosDiagLowerTriangular ↔ ∀ i, 0 < d i :=
  ⟨fun h i ↦ by simpa using h.2 i,
    fun hd ↦ ⟨blockTriangular_diagonal d, fun i ↦ by simpa using hd i⟩⟩

theorem IsPosDiagLowerTriangular.smul [LT ι] [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) {c : R} (hc : 0 < c) :
    (c • L).IsPosDiagLowerTriangular :=
  ⟨fun _ _ hij ↦ by simp [hL.1 hij], fun i ↦ mul_pos hc (hL.2 i)⟩

theorem IsPosDiagLowerTriangular.mul [Fintype ι] [LinearOrder ι] [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {L M : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular)
    (hM : M.IsPosDiagLowerTriangular) : (L * M).IsPosDiagLowerTriangular :=
  ⟨hL.1.mul hM.1, fun i ↦ by
    rw [mul_apply_diag_of_isLowerTriangular hL.1 hM.1]; exact mul_pos (hL.2 i) (hM.2 i)⟩

theorem IsPosDiagLowerTriangular.submatrix {κ : Type*} [Preorder ι] [Preorder κ] [Zero R]
    [LT R] {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) {f : κ → ι}
    (hf : StrictMono f) : (L.submatrix f f).IsPosDiagLowerTriangular :=
  ⟨fun _ _ hij ↦ hL.1 (hf hij), fun i ↦ hL.2 (f i)⟩

/-- A positive-diagonal lower-triangular matrix has strictly positive determinant. -/
theorem IsPosDiagLowerTriangular.det_pos [Fintype ι] [LinearOrder ι] [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) : 0 < L.det := by
  rw [det_of_isLowerTriangular L hL.1]; exact Finset.prod_pos fun i _ ↦ hL.2 i

theorem IsPosDiagLowerTriangular.det_ne_zero [Fintype ι] [LinearOrder ι] [CommRing R]
    [PartialOrder R] [IsStrictOrderedRing R] {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) : L.det ≠ 0 := hL.det_pos.ne'

section PosDiagInv
variable [Fintype ι] [LinearOrder ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A positive-diagonal lower-triangular matrix over an ordered field has unit determinant. -/
theorem IsPosDiagLowerTriangular.isUnit_det {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) :
    IsUnit L.det := isUnit_iff_ne_zero.mpr hL.det_ne_zero

theorem IsPosDiagLowerTriangular.isUnit {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) :
    IsUnit L := (isUnit_iff_isUnit_det L).mpr hL.isUnit_det

/-- The diagonal of the inverse of a positive-diagonal lower-triangular matrix inverts
entrywise. -/
theorem IsPosDiagLowerTriangular.inv_apply_diag {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) (i : ι) : L⁻¹ i i = (L i i)⁻¹ := by
  let _ : Invertible L := invertibleOfIsUnitDet L hL.isUnit_det
  have hinv : L⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL.1
  exact eq_inv_of_mul_eq_one_left <| by
    rw [← mul_apply_diag_of_isLowerTriangular hinv hL.1, nonsing_inv_mul L hL.isUnit_det,
      one_apply_eq]

/-- The inverse of a positive-diagonal lower-triangular matrix over a linearly ordered field is
again positive-diagonal lower triangular. -/
theorem IsPosDiagLowerTriangular.inv {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) :
    L⁻¹.IsPosDiagLowerTriangular := by
  let _ : Invertible L := invertibleOfIsUnitDet L hL.isUnit_det
  exact ⟨blockTriangular_inv_of_blockTriangular hL.1,
    fun i ↦ by rw [hL.inv_apply_diag i]; exact inv_pos.mpr (hL.2 i)⟩

end PosDiagInv

/-- Every `TauCeti.PosDiagLowerTriangular p` matrix satisfies `Matrix.IsPosDiagLowerTriangular`. -/
theorem isPosDiagLowerTriangular_of_tauCeti {p : ℕ} (L : TauCeti.PosDiagLowerTriangular p) :
    L.val.IsPosDiagLowerTriangular := L.property

/-- Bundle a `Matrix.IsPosDiagLowerTriangular` matrix on `Fin p` as
`TauCeti.PosDiagLowerTriangular p`. -/
def IsPosDiagLowerTriangular.toTauCeti {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L.IsPosDiagLowerTriangular) : TauCeti.PosDiagLowerTriangular p := ⟨L, hL⟩

theorem IsPosDiagLowerTriangular.toTauCeti_def {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L.IsPosDiagLowerTriangular) : hL.toTauCeti = ⟨L, hL⟩ := rfl

@[simp, grind =] theorem IsPosDiagLowerTriangular.coe_toTauCeti {p : ℕ}
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L.IsPosDiagLowerTriangular) : hL.toTauCeti.val = L := rfl

end PosDiag

section Minimal

/-- A square matrix `L` is *minimal lower triangular* if it is lower triangular with nonnegative
diagonal entries and every column whose diagonal entry vanishes is identically zero. -/
def IsMinimalLowerTriangular [LT ι] [Zero R] [LE R] (L : Matrix ι ι R) : Prop :=
  L.IsNonnegDiagLowerTriangular ∧ ∀ i, L i i = 0 → ∀ j, L j i = 0

theorem isMinimalLowerTriangular_def [LT ι] [Zero R] [LE R] (L : Matrix ι ι R) :
    L.IsMinimalLowerTriangular =
      (L.IsNonnegDiagLowerTriangular ∧ ∀ i, L i i = 0 → ∀ j, L j i = 0) := rfl

theorem isMinimalLowerTriangular_iff [LT ι] [Zero R] [LE R] {L : Matrix ι ι R} :
    L.IsMinimalLowerTriangular ↔
      L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ ∀ i, L i i = 0 → ∀ j, L j i = 0 :=
  ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem IsMinimalLowerTriangular.isNonnegDiagLowerTriangular [LT ι] [Zero R] [LE R]
    {L : Matrix ι ι R} (hL : L.IsMinimalLowerTriangular) : L.IsNonnegDiagLowerTriangular := hL.1

theorem IsMinimalLowerTriangular.isLowerTriangular [LT ι] [Zero R] [LE R]
    {L : Matrix ι ι R} (hL : L.IsMinimalLowerTriangular) : L.IsLowerTriangular := hL.1.1

theorem IsMinimalLowerTriangular.diag_nonneg [LT ι] [Zero R] [LE R]
    {L : Matrix ι ι R} (hL : L.IsMinimalLowerTriangular) (i : ι) : 0 ≤ L i i := hL.1.2 i

theorem IsMinimalLowerTriangular.col_eq_zero [LT ι] [Zero R] [LE R]
    {L : Matrix ι ι R} (hL : L.IsMinimalLowerTriangular) {i : ι} (hi : L i i = 0) (j : ι) :
    L j i = 0 := hL.2 i hi j

theorem IsPosDiagLowerTriangular.isMinimalLowerTriangular [LT ι] [Zero R] [Preorder R]
    {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) : L.IsMinimalLowerTriangular :=
  ⟨hL.isNonnegDiagLowerTriangular, fun i hi _ ↦ absurd hi (hL.diag_ne_zero i)⟩

theorem IsMinimalLowerTriangular.isPosDiagLowerTriangular_iff [LT ι] [Zero R] [PartialOrder R]
    {L : Matrix ι ι R} (hL : L.IsMinimalLowerTriangular) :
    L.IsPosDiagLowerTriangular ↔ ∀ i, L i i ≠ 0 :=
  ⟨fun hp i ↦ hp.diag_ne_zero i,
    fun hne ↦ ⟨hL.isLowerTriangular, fun i ↦ lt_of_le_of_ne (hL.diag_nonneg i) (hne i).symm⟩⟩

@[simp] theorem isMinimalLowerTriangular_zero [LT ι] [Zero R] [Preorder R] :
    (0 : Matrix ι ι R).IsMinimalLowerTriangular :=
  ⟨isNonnegDiagLowerTriangular_zero, fun _ _ _ ↦ rfl⟩

@[simp] theorem isMinimalLowerTriangular_one [Preorder ι] [DecidableEq ι] [Zero R] [One R] [LE R]
    [ZeroLEOneClass R] : (1 : Matrix ι ι R).IsMinimalLowerTriangular :=
  ⟨isNonnegDiagLowerTriangular_one, fun i hi j ↦ by
    by_cases hji : j = i
    · subst hji; exact hi
    · exact one_apply_ne hji⟩

@[simp] theorem isMinimalLowerTriangular_diagonal_iff [Preorder ι] [DecidableEq ι] [Zero R]
    [LE R] {d : ι → R} : (diagonal d).IsMinimalLowerTriangular ↔ ∀ i, 0 ≤ d i :=
  ⟨fun h i ↦ (isNonnegDiagLowerTriangular_diagonal_iff.mp h.1) i,
    fun hd ↦ ⟨isNonnegDiagLowerTriangular_diagonal_iff.mpr hd, fun i hi j ↦ by
      by_cases hji : j = i
      · subst hji; exact hi
      · exact diagonal_apply_ne d hji⟩⟩

theorem IsMinimalLowerTriangular.smul [LT ι] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [NoZeroDivisors R] {L : Matrix ι ι R} (hL : L.IsMinimalLowerTriangular) {c : R} (hc : 0 ≤ c) :
    (c • L).IsMinimalLowerTriangular := by
  refine ⟨hL.1.smul hc, fun i hi j ↦ ?_⟩
  change c * L i i = 0 at hi; change c * L j i = 0
  rcases mul_eq_zero.mp hi with rfl | hLi
  · exact zero_mul _
  · rw [hL.col_eq_zero hLi j, mul_zero]

theorem IsMinimalLowerTriangular.submatrix {κ : Type*} [Preorder ι] [Preorder κ] [Zero R] [LE R]
    {L : Matrix ι ι R} (hL : L.IsMinimalLowerTriangular) {f : κ → ι} (hf : StrictMono f) :
    (L.submatrix f f).IsMinimalLowerTriangular :=
  ⟨hL.1.submatrix hf, fun _ hi j ↦ hL.col_eq_zero hi (f j)⟩

end Minimal

end TriangularPredicates

/-! ### Minimal (Chronological) Cholesky Existence and Uniqueness -/

section MinimalCholesky

private lemma mul_transpose_apply_eq_sum_lt_add {K ι : Type*} [CommRing K] [Fintype ι]
    [LinearOrder ι] {L : Matrix ι ι K} (hL : L.IsLowerTriangular) (i k : ι) :
    (L * Lᵀ) i k = (∑ c ∈ Finset.univ.filter (· < k), L i c * L k c) + L i k * L k k := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
      (insert k (Finset.univ.filter (· < k)))) fun c _ hc ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hc
    have hkc : k < c := lt_of_le_of_ne hc.2 (Ne.symm hc.1)
    rw [transpose_apply, hL hkc, mul_zero], Finset.sum_insert (by simp), add_comm]
  simp only [transpose_apply]

/-- **Uniqueness of minimal Cholesky factors over ordered fields**: if `L` and `M` are minimal
lower-triangular matrices over a linearly ordered field with `L * Lᵀ = M * Mᵀ`, then `L = M`. -/
theorem IsMinimalLowerTriangular.eq_of_mul_transpose_eq {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [LinearOrder ι] {L M : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) (hM : M.IsMinimalLowerTriangular)
    (hgram : L * Lᵀ = M * Mᵀ) : L = M := by
  have hcol : ∀ k : ι, ∀ i : ι, L i k = M i k := fun k ↦ by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have hdiag : L k k = M k k := by
        have hkk := congr_fun (congr_fun hgram k) k
        rw [mul_transpose_apply_eq_sum_lt_add hL.isLowerTriangular k k,
          mul_transpose_apply_eq_sum_lt_add hM.isLowerTriangular k k,
          Finset.sum_congr rfl fun c hc ↦ by rw [ih c (Finset.mem_filter.mp hc).2 k]] at hkk
        have hsq : L k k * L k k = M k k * M k k := add_left_cancel hkk
        nlinarith [hL.diag_nonneg k, hM.diag_nonneg k]
      intro i
      by_cases hkz : L k k = 0
      · rw [hL.col_eq_zero hkz i, hM.col_eq_zero (hdiag.symm.trans hkz) i]
      · have hik := congr_fun (congr_fun hgram i) k
        rw [mul_transpose_apply_eq_sum_lt_add hL.isLowerTriangular i k,
          mul_transpose_apply_eq_sum_lt_add hM.isLowerTriangular i k,
          Finset.sum_congr rfl fun c hc ↦ by
            have hck := (Finset.mem_filter.mp hc).2; rw [ih c hck i, ih c hck k],
          hdiag] at hik
        exact mul_right_cancel₀ (hdiag ▸ hkz) (add_left_cancel hik)
  ext i k; exact hcol k i

/-- **Existence of the minimal Cholesky factor**: every real positive semidefinite matrix
`A : Matrix ι ι ℝ` on a finite linear order factors as `L * Lᵀ = A` with
`L.IsMinimalLowerTriangular`. -/
theorem PosSemidef.exists_isMinimalLowerTriangular_mul_transpose {ι : Type*} [Fintype ι]
    [LinearOrder ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ L : Matrix ι ι ℝ, L.IsMinimalLowerTriangular ∧ L * Lᵀ = A := by
  let : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic' ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  let f : ι → EuclideanSpace ℝ ι := fun j ↦ WithLp.toLp 2 (fun k ↦ B k j)
  let u : ι → EuclideanSpace ℝ ι := InnerProductSpace.gramSchmidtNormed ℝ f
  let L : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪u j, f i⟫_ℝ
  refine ⟨L, ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i hi j ↦ ?_⟩, ?_⟩
  · simp only [L, of_apply, u, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      InnerProductSpace.gramSchmidt_inv_triangular ℝ f (show i < j from hij), mul_zero]
  · simp only [L, of_apply, u, InnerProductSpace.inner_gramSchmidtNormed_eq_norm,
      RCLike.ofReal_real_eq_id, id_eq]
    exact norm_nonneg _
  · have hgs : InnerProductSpace.gramSchmidt ℝ f i = 0 := norm_eq_zero.mp <| by
      simpa only [L, of_apply, u, InnerProductSpace.inner_gramSchmidtNormed_eq_norm,
        RCLike.ofReal_real_eq_id, id_eq] using hi
    simp [L, u, InnerProductSpace.gramSchmidtNormed, hgs]
  · ext i j
    have hBij : A i j = ⟪f i, f j⟫_ℝ := by
      rw [hB, Matrix.mul_apply]
      simp only [conjTranspose_apply, star_trivial, PiLp.inner_apply, f,
        RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hBij, ← InnerProductSpace.gramSchmidt_sum_univ_eq (𝕜 := ℝ) f j, inner_sum,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, real_inner_comm (InnerProductSpace.gramSchmidtNormed ℝ f k) (f i)]
    simp only [transpose_apply, L, of_apply, u, mul_comm]

/-- **Existence and uniqueness of the minimal (chronological) Cholesky factorization**: every real
positive semidefinite matrix `A : Matrix ι ι ℝ` on a finite linear order admits a unique minimal
lower-triangular factor `L` satisfying `L * Lᵀ = A`. -/
theorem PosSemidef.existsUnique_isMinimalLowerTriangular_mul_transpose {ι : Type*} [Fintype ι]
    [LinearOrder ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃! L : Matrix ι ι ℝ, L.IsMinimalLowerTriangular ∧ L * Lᵀ = A := by
  obtain ⟨L, hLmin, hLgram⟩ := hA.exists_isMinimalLowerTriangular_mul_transpose
  exact ⟨L, ⟨hLmin, hLgram⟩, fun M ⟨hMmin, hMgram⟩ ↦
    hMmin.eq_of_mul_transpose_eq hLmin (hMgram.trans hLgram.symm)⟩

/-- A real square matrix on a finite linear order is positive semidefinite if and only if it admits
a minimal lower-triangular factorization `L * Lᵀ = A`. -/
theorem posSemidef_iff_exists_isMinimalLowerTriangular_mul_transpose {ι : Type*} [Fintype ι]
    [LinearOrder ι] {A : Matrix ι ι ℝ} :
    A.PosSemidef ↔ ∃ L : Matrix ι ι ℝ, L.IsMinimalLowerTriangular ∧ L * Lᵀ = A :=
  ⟨PosSemidef.exists_isMinimalLowerTriangular_mul_transpose, fun ⟨L, _, hL⟩ ↦ by
    rw [← hL]
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L⟩

namespace PosSemidef

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The canonical minimal (chronological) Cholesky factor of a real positive semidefinite matrix
`A : Matrix ι ι ℝ`, gated by `hA : A.PosSemidef` to avoid totalized junk on non-PSD matrices. -/
noncomputable def minimalCholesky {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : Matrix ι ι ℝ :=
  hA.existsUnique_isMinimalLowerTriangular_mul_transpose.choose

theorem minimalCholesky_def {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    hA.minimalCholesky = hA.existsUnique_isMinimalLowerTriangular_mul_transpose.choose := rfl

theorem minimalCholesky_isMinimal {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    hA.minimalCholesky.IsMinimalLowerTriangular :=
  hA.existsUnique_isMinimalLowerTriangular_mul_transpose.choose_spec.1.1

/-- Reconstruction identity `hA.minimalCholesky * hA.minimalCholeskyᵀ = A`. -/
@[simp, grind =] theorem minimalCholesky_mul_transpose {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    hA.minimalCholesky * hA.minimalCholeskyᵀ = A :=
  hA.existsUnique_isMinimalLowerTriangular_mul_transpose.choose_spec.1.2

/-- Uniqueness: any minimal lower-triangular factor `L` with `L * Lᵀ = A` equals
`hA.minimalCholesky`. -/
theorem minimalCholesky_eq_of_isMinimal {A L : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hL : L.IsMinimalLowerTriangular) (hgram : L * Lᵀ = A) : hA.minimalCholesky = L :=
  hA.minimalCholesky_isMinimal.eq_of_mul_transpose_eq hL
    (hA.minimalCholesky_mul_transpose.trans hgram.symm)

theorem minimalCholesky_congr {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A = B) : hA.minimalCholesky = hB.minimalCholesky := by subst hAB; rfl

@[simp] theorem minimalCholesky_zero (h : (0 : Matrix ι ι ℝ).PosSemidef) :
    h.minimalCholesky = 0 :=
  h.minimalCholesky_eq_of_isMinimal isMinimalLowerTriangular_zero (by simp)

@[simp] theorem minimalCholesky_one (h : (1 : Matrix ι ι ℝ).PosSemidef) :
    h.minimalCholesky = 1 :=
  h.minimalCholesky_eq_of_isMinimal isMinimalLowerTriangular_one (by simp)

/-- The minimal Cholesky factor of `diagonal d` (`0 ≤ d i`) is `diagonal (fun i ↦ √(d i))`. -/
theorem minimalCholesky_diagonal {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (h : (diagonal d).PosSemidef) :
    h.minimalCholesky = diagonal (fun i ↦ √(d i)) :=
  h.minimalCholesky_eq_of_isMinimal
    (isMinimalLowerTriangular_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg (d i)) <| by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hd i)

/-- Positive homogeneity: scaling `A` by `c ≥ 0` scales its minimal Cholesky factor by `√c`. -/
theorem minimalCholesky_smul {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hcA : (c • A).PosSemidef) : hcA.minimalCholesky = √c • hA.minimalCholesky :=
  hcA.minimalCholesky_eq_of_isMinimal (hA.minimalCholesky_isMinimal.smul (Real.sqrt_nonneg c)) <| by
    rw [transpose_smul, smul_mul_smul_comm, Real.mul_self_sqrt hc, minimalCholesky_mul_transpose]

/-- Idempotence on minimal lower-triangular factors: the minimal Cholesky factor of `L * Lᵀ` is
`L` itself. -/
theorem minimalCholesky_mul_transpose_self {L : Matrix ι ι ℝ} (hL : L.IsMinimalLowerTriangular)
    (hLL : (L * Lᵀ).PosSemidef) : hLL.minimalCholesky = L :=
  hLL.minimalCholesky_eq_of_isMinimal hL rfl

/-- Determinant identity `A.det = (∏ i, hA.minimalCholesky i i) ^ 2`. -/
theorem det_eq_prod_minimalCholesky_diag_sq {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.det = (∏ i, hA.minimalCholesky i i) ^ 2 := by
  have hmul : A.det = (hA.minimalCholesky * hA.minimalCholeskyᵀ).det :=
    congrArg det hA.minimalCholesky_mul_transpose.symm
  rw [hmul, det_mul, det_transpose,
    det_of_isLowerTriangular hA.minimalCholesky hA.minimalCholesky_isMinimal.isLowerTriangular, sq]

@[simp, grind =] theorem rank_minimalCholesky {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    hA.minimalCholesky.rank = A.rank := by
  have h := congrArg rank hA.minimalCholesky_mul_transpose
  rw [← h, ← conjTranspose_eq_transpose_of_trivial]
  exact (rank_self_mul_conjTranspose hA.minimalCholesky).symm

/-- For positive definite `A`, `hA.posSemidef.minimalCholesky` has strictly positive diagonal. -/
theorem minimalCholesky_isPosDiag_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.posSemidef.minimalCholesky.IsPosDiagLowerTriangular :=
  hA.posSemidef.minimalCholesky_isMinimal.isPosDiagLowerTriangular_iff.mpr fun i hi ↦ by
    have hprod : ∏ j : ι, hA.posSemidef.minimalCholesky j j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact hA.det_pos.ne' <| by
      rw [hA.posSemidef.det_eq_prod_minimalCholesky_diag_sq, hprod, zero_pow two_ne_zero]

/-- Bridge to `TauCeti.cholesky`: on `Fin p`, for every `A : TauCeti.PosDefMatrix p`, the minimal
Cholesky factor coincides with `TauCeti.cholesky A`. -/
theorem minimalCholesky_eq_tauCeti_cholesky {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    A.property.posSemidef.minimalCholesky = (TauCeti.cholesky A).val :=
  A.property.posSemidef.minimalCholesky_eq_of_isMinimal
    (isPosDiagLowerTriangular_of_tauCeti (TauCeti.cholesky A)).isMinimalLowerTriangular
    (TauCeti.cholesky_mul_transpose A)

end PosSemidef

end MinimalCholesky

/-! ### Active Diagonal Index Set and Chronological Inverse -/

section ChronologicalInverse

section ActiveIndexSet

variable {ι R : Type*}

/-- The active diagonal index set `I(L) = {i | L i i ≠ 0}` of a square matrix `L`. -/
noncomputable def activeDiagIndexSet [Fintype ι] [Zero R] (L : Matrix ι ι R) : Finset ι :=
  @Finset.filter ι (fun i ↦ L i i ≠ 0) (Classical.decPred _) Finset.univ

theorem activeDiagIndexSet_def [Fintype ι] [Zero R] (L : Matrix ι ι R) :
    L.activeDiagIndexSet =
      @Finset.filter ι (fun i ↦ L i i ≠ 0) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_activeDiagIndexSet_iff [Fintype ι] [Zero R] {L : Matrix ι ι R}
    {i : ι} : i ∈ L.activeDiagIndexSet ↔ L i i ≠ 0 := by simp [activeDiagIndexSet_def]

@[simp] theorem activeDiagIndexSet_zero [Fintype ι] [Zero R] :
    (0 : Matrix ι ι R).activeDiagIndexSet = ∅ := by ext i; simp

@[simp] theorem activeDiagIndexSet_one [Fintype ι] [DecidableEq ι] [Zero R] [One R]
    [NeZero (1 : R)] : (1 : Matrix ι ι R).activeDiagIndexSet = Finset.univ := by
  ext i; simp [one_ne_zero]

theorem IsNonnegDiagLowerTriangular.mem_activeDiagIndexSet_iff_pos [Fintype ι] [LT ι] [Zero R]
    [PartialOrder R] {L : Matrix ι ι R} (hL : L.IsNonnegDiagLowerTriangular) {i : ι} :
    i ∈ L.activeDiagIndexSet ↔ 0 < L i i := by
  rw [mem_activeDiagIndexSet_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (hL.diag_nonneg i) h.symm, fun h ↦ h.ne'⟩

theorem IsPosDiagLowerTriangular.activeDiagIndexSet_eq_univ [Fintype ι] [LT ι] [Zero R]
    [Preorder R] {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) :
    L.activeDiagIndexSet = Finset.univ := by ext i; simp [hL.diag_ne_zero i]

/-- The canonical coordinate embedding matrix `E_I : Matrix ι I R` whose columns are the standard
basis vectors indexed by `I : Finset ι`. -/
def activeEmbedding [DecidableEq ι] [Zero R] [One R] (I : Finset ι) : Matrix ι I R :=
  Matrix.of fun i j ↦ if i = j.val then 1 else 0

theorem activeEmbedding_def [DecidableEq ι] [Zero R] [One R] (I : Finset ι) :
    (activeEmbedding I : Matrix ι I R) = Matrix.of fun i j ↦ if i = j.val then 1 else 0 := rfl

@[simp, grind =] theorem activeEmbedding_apply [DecidableEq ι] [Zero R] [One R] (I : Finset ι)
    (i : ι) (j : I) : (activeEmbedding I : Matrix ι I R) i j = if i = j.val then 1 else 0 := rfl

section EmbeddingAlgebra
variable [DecidableEq ι] [Semiring R]

@[simp] theorem transpose_activeEmbedding_mul_self [Fintype ι] (I : Finset ι) :
    (activeEmbedding I : Matrix ι I R)ᵀ * activeEmbedding I = (1 : Matrix I I R) := by
  ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a.val]
  · simp only [transpose_apply, activeEmbedding_apply, ↓reduceIte, one_mul]
    by_cases hab : a = b
    · subst hab; simp
    · simp [show a.val ≠ b.val from fun h ↦ hab (Subtype.ext h), hab]
  · intro k _ hka; simp [transpose_apply, hka]
  · exact fun h ↦ absurd (Finset.mem_univ a.val) h

/-- `E_I * E_Iᵀ` is the diagonal coordinate projection onto the index set `I`. -/
theorem activeEmbedding_mul_transpose_self (I : Finset ι) :
    (activeEmbedding I : Matrix ι I R) * (activeEmbedding I)ᵀ =
      diagonal (fun i ↦ if i ∈ I then (1 : R) else 0) := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hi : i ∈ I
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, Ne.symm hij]
    · intro k _ hki; simp [show i ≠ k.val from fun h ↦ hki (Subtype.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun k _ ↦ by simp [show i ≠ k.val from fun h ↦ hi (h ▸ k.property)]]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [diagonal_apply_ne _ hij]

/-- Right multiplication by `E_I` selects the columns indexed by `I`. -/
theorem mul_activeEmbedding {κ : Type*} [Fintype ι] (M : Matrix κ ι R) (I : Finset ι) :
    M * activeEmbedding I = M.submatrix id Subtype.val := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j.val]
  · simp
  · intro k _ hk; simp [hk]
  · exact fun h ↦ absurd (Finset.mem_univ j.val) h

/-- Left multiplication by `E_Iᵀ` selects the rows indexed by `I`. -/
theorem transpose_activeEmbedding_mul {κ : Type*} [Fintype ι] (I : Finset ι) (M : Matrix ι κ R) :
    (activeEmbedding I)ᵀ * M = M.submatrix Subtype.val id := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i.val]
  · simp
  · intro k _ hk; simp [hk]
  · exact fun h ↦ absurd (Finset.mem_univ i.val) h

/-- Principal compression `E_Iᵀ * M * E_I` equals `M.submatrix Subtype.val Subtype.val`. -/
theorem transpose_activeEmbedding_mul_mul_activeEmbedding [Fintype ι] (I : Finset ι)
    (M : Matrix ι ι R) :
    (activeEmbedding I)ᵀ * M * activeEmbedding I = M.submatrix Subtype.val Subtype.val := by
  rw [transpose_activeEmbedding_mul, mul_activeEmbedding]; rfl

/-- Entrywise evaluation of the zero-padded matrix `E_I * X * E_Iᵀ`. -/
theorem activeEmbedding_mul_mul_transpose_apply (I : Finset ι) (X : Matrix I I R) (i j : ι) :
    ((activeEmbedding I : Matrix ι I R) * X * (activeEmbedding I : Matrix ι I R)ᵀ) i j =
      if hi : i ∈ I then if hj : j ∈ I then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ I
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp only [transpose_apply, activeEmbedding_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
      by_cases hi : i ∈ I
      · simp only [hi, hj, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro k _ hki; simp [show i ≠ k.val from fun h ↦ hki (Subtype.ext h.symm)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [show i ≠ k.val from fun h ↦ hi (h ▸ k.property)]
    · intro k _ hkj; simp [transpose_apply, show j ≠ k.val from fun h ↦ hkj (Subtype.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      simp [transpose_apply, show j ≠ k.val from fun h ↦ hj (h ▸ k.property)]]
    by_cases hi : i ∈ I <;> simp [hi, hj]

end EmbeddingAlgebra

end ActiveIndexSet

section ChronologicalInvDef

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The **chronological inverse** `L⊖` of a square matrix `L : Matrix ι ι R`, defined as
`E_I * (L_{I,I})⁻¹ * E_Iᵀ` where `I = L.activeDiagIndexSet` and `E_I = activeEmbedding I`. -/
noncomputable def chronologicalInv (L : Matrix ι ι R) : Matrix ι ι R :=
  let I := L.activeDiagIndexSet
  let E : Matrix ι I R := activeEmbedding I
  E * (L.submatrix Subtype.val Subtype.val)⁻¹ * Eᵀ

theorem chronologicalInv_def (L : Matrix ι ι R) :
    L.chronologicalInv =
      activeEmbedding L.activeDiagIndexSet *
        (L.submatrix (Subtype.val : L.activeDiagIndexSet → ι) Subtype.val)⁻¹ *
        (activeEmbedding L.activeDiagIndexSet)ᵀ := rfl

theorem chronologicalInv_apply (L : Matrix ι ι R) (i j : ι) :
    L.chronologicalInv i j =
      if hi : i ∈ L.activeDiagIndexSet then
        if hj : j ∈ L.activeDiagIndexSet then
          (L.submatrix (Subtype.val : L.activeDiagIndexSet → ι) Subtype.val)⁻¹
            ⟨i, hi⟩ ⟨j, hj⟩
        else 0
      else 0 :=
  activeEmbedding_mul_mul_transpose_apply (R := R) L.activeDiagIndexSet _ i j

/-- `L.chronologicalInv` vanishes on rows outside `L.activeDiagIndexSet`. -/
theorem chronologicalInv_apply_of_notMem_left (L : Matrix ι ι R) {i : ι}
    (hi : i ∉ L.activeDiagIndexSet) (j : ι) : L.chronologicalInv i j = 0 := by
  rw [chronologicalInv_apply, dite_eq_right_iff]; exact fun h ↦ False.elim (hi h)

/-- `L.chronologicalInv` vanishes on columns outside `L.activeDiagIndexSet`. -/
theorem chronologicalInv_apply_of_notMem_right (L : Matrix ι ι R) (i : ι) {j : ι}
    (hj : j ∉ L.activeDiagIndexSet) : L.chronologicalInv i j = 0 := by
  rw [chronologicalInv_apply]; by_cases hi : i ∈ L.activeDiagIndexSet <;> simp [hi, hj]

@[simp] theorem chronologicalInv_zero : (0 : Matrix ι ι R).chronologicalInv = 0 := by
  ext i j; exact chronologicalInv_apply_of_notMem_left 0 (by simp) j

end ChronologicalInvDef

section MinimalChronologicalInv

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K] [LinearOrder K]

/-- On `I(L)`, the principal submatrix `L_{I,I}` of a minimal lower-triangular matrix is
positive-diagonal lower triangular. -/
theorem IsMinimalLowerTriangular.activeSubmatrix_isPosDiag {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    (L.submatrix (Subtype.val : L.activeDiagIndexSet → ι) Subtype.val).IsPosDiagLowerTriangular :=
  ⟨fun _ _ hij ↦ hL.isLowerTriangular hij,
    fun i ↦ hL.isNonnegDiagLowerTriangular.mem_activeDiagIndexSet_iff_pos.mp i.property⟩

/-- Right multiplication of a minimal lower-triangular matrix by `E_I * E_Iᵀ` fixes `L`. -/
theorem IsMinimalLowerTriangular.mul_activeProj {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    L * (activeEmbedding L.activeDiagIndexSet * (activeEmbedding L.activeDiagIndexSet)ᵀ) = L := by
  rw [activeEmbedding_mul_transpose_self]; ext i j; rw [Matrix.mul_diagonal]
  by_cases hj : j ∈ L.activeDiagIndexSet
  · simp [hj]
  · simp [hj, hL.col_eq_zero (by simpa only [mem_activeDiagIndexSet_iff, not_not] using hj) i]

/-- Intertwining identity `E_Iᵀ * L = L_{I,I} * E_Iᵀ` for a minimal lower-triangular matrix. -/
theorem IsMinimalLowerTriangular.transpose_activeEmbedding_mul_eq {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    (activeEmbedding L.activeDiagIndexSet)ᵀ * L =
      L.submatrix Subtype.val Subtype.val * (activeEmbedding L.activeDiagIndexSet)ᵀ := by
  ext a j; rw [transpose_activeEmbedding_mul, submatrix_apply, id_eq, Matrix.mul_apply]
  by_cases hj : j ∈ L.activeDiagIndexSet
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hkj; simp [transpose_apply, show j ≠ k.val from fun h ↦ hkj (Subtype.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [hL.col_eq_zero (by simpa only [mem_activeDiagIndexSet_iff, not_not] using hj) a.val]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      simp [transpose_apply, show j ≠ k.val from fun h ↦ hj (h ▸ k.property)]).symm

variable [IsStrictOrderedRing K]

/-- Left multiplication of `L` by `L⊖` equals the active coordinate projection `E_I * E_Iᵀ`. -/
theorem IsMinimalLowerTriangular.chronologicalInv_mul_self_eq_activeProj {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    L.chronologicalInv * L =
      activeEmbedding L.activeDiagIndexSet * (activeEmbedding L.activeDiagIndexSet)ᵀ := by
  have hunit : IsUnit (L.submatrix (Subtype.val : L.activeDiagIndexSet → ι) Subtype.val).det := by
    convert hL.activeSubmatrix_isPosDiag.isUnit_det
  rw [chronologicalInv_def, Matrix.mul_assoc, Matrix.mul_assoc,
    hL.transpose_activeEmbedding_mul_eq, ← Matrix.mul_assoc _ (L.submatrix _ _),
    nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- Left multiplication `L⊖ * L` equals the diagonal indicator of `L.activeDiagIndexSet`. -/
theorem IsMinimalLowerTriangular.chronologicalInv_mul_self {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    L.chronologicalInv * L =
      diagonal (fun i ↦ if i ∈ L.activeDiagIndexSet then (1 : K) else 0) := by
  rw [hL.chronologicalInv_mul_self_eq_activeProj, activeEmbedding_mul_transpose_self]

/-- The chronological inverse of a minimal lower-triangular matrix is lower triangular. -/
theorem IsMinimalLowerTriangular.chronologicalInv_isLowerTriangular {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) : L.chronologicalInv.IsLowerTriangular := by
  intro i j hij; change i < j at hij; rw [chronologicalInv_apply]
  split_ifs with hi hj
  · have hinv : (L.submatrix (Subtype.val : L.activeDiagIndexSet → ι)
        Subtype.val)⁻¹.IsLowerTriangular := by
      convert hL.activeSubmatrix_isPosDiag.inv.isLowerTriangular
    exact hinv hij
  · rfl
  · rfl

/-- The diagonal of `L.chronologicalInv` inverts the diagonal of `L` entrywise (`0⁻¹ = 0` off
`I(L)`). -/
theorem IsMinimalLowerTriangular.chronologicalInv_apply_diag {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) (i : ι) : L.chronologicalInv i i = (L i i)⁻¹ := by
  by_cases hi : i ∈ L.activeDiagIndexSet
  · exact eq_inv_of_mul_eq_one_left <| by
      rw [← mul_apply_diag_of_isLowerTriangular hL.chronologicalInv_isLowerTriangular
        hL.isLowerTriangular, hL.chronologicalInv_mul_self, diagonal_apply_eq]
      simp only [hi, ↓reduceIte]
  · have hii : L i i = 0 := by simpa only [mem_activeDiagIndexSet_iff, not_not] using hi
    rw [chronologicalInv_apply_of_notMem_left L hi i]; simp [hii]

/-- On active diagonal indices, `L.chronologicalInv i i` is strictly positive. -/
theorem IsMinimalLowerTriangular.chronologicalInv_diag_pos {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) {i : ι} (hi : i ∈ L.activeDiagIndexSet) :
    0 < L.chronologicalInv i i := by
  rw [hL.chronologicalInv_apply_diag i]
  exact inv_pos.mpr (hL.isNonnegDiagLowerTriangular.mem_activeDiagIndexSet_iff_pos.mp hi)

/-- Every diagonal entry of `L.chronologicalInv` is nonnegative. -/
theorem IsMinimalLowerTriangular.chronologicalInv_diag_nonneg {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) (i : ι) : 0 ≤ L.chronologicalInv i i := by
  rw [hL.chronologicalInv_apply_diag i]; exact inv_nonneg.mpr (hL.diag_nonneg i)

/-- The chronological inverse of a minimal lower-triangular matrix is again minimal lower
triangular. -/
theorem IsMinimalLowerTriangular.chronologicalInv_isMinimal {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) : L.chronologicalInv.IsMinimalLowerTriangular := by
  refine ⟨⟨hL.chronologicalInv_isLowerTriangular, hL.chronologicalInv_diag_nonneg⟩, fun i hi j ↦ ?_⟩
  rw [hL.chronologicalInv_apply_diag i, inv_eq_zero] at hi
  exact chronologicalInv_apply_of_notMem_right L j (by simp [hi])

@[simp] theorem IsMinimalLowerTriangular.activeDiagIndexSet_chronologicalInv {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    L.chronologicalInv.activeDiagIndexSet = L.activeDiagIndexSet := by
  ext i; simp [hL.chronologicalInv_apply_diag i]

/-- First Penrose identity `{1}`: `L * L⊖ * L = L`. -/
theorem IsMinimalLowerTriangular.mul_chronologicalInv_mul_self {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) : L * L.chronologicalInv * L = L := by
  rw [Matrix.mul_assoc, hL.chronologicalInv_mul_self_eq_activeProj, hL.mul_activeProj]

/-- Second Penrose identity `{2}`: `L⊖ * L * L⊖ = L⊖`. -/
theorem IsMinimalLowerTriangular.chronologicalInv_mul_self_mul_chronologicalInv {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    L.chronologicalInv * L * L.chronologicalInv = L.chronologicalInv := by
  rw [hL.chronologicalInv_mul_self_eq_activeProj, chronologicalInv_def,
    Matrix.mul_assoc (activeEmbedding _), ← Matrix.mul_assoc (activeEmbedding _)ᵀ,
    ← Matrix.mul_assoc (activeEmbedding _)ᵀ, transpose_activeEmbedding_mul_self,
    Matrix.one_mul, ← Matrix.mul_assoc]

/-- Fourth Penrose identity `{4}`: `(L⊖ * L)ᵀ = L⊖ * L`. -/
theorem IsMinimalLowerTriangular.isSymm_chronologicalInv_mul_self {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) : (L.chronologicalInv * L).IsSymm := by
  rw [hL.chronologicalInv_mul_self]; exact isSymm_diagonal _

/-- Conjugating `L * Lᵀ` by `L⊖` yields the active coordinate projection. -/
theorem IsMinimalLowerTriangular.chronologicalInv_mul_gram_mul_transpose {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) :
    L.chronologicalInv * (L * Lᵀ) * L.chronologicalInvᵀ =
      diagonal (fun i ↦ if i ∈ L.activeDiagIndexSet then (1 : K) else 0) := by
  rw [show L.chronologicalInv * (L * Lᵀ) * L.chronologicalInvᵀ =
      (L.chronologicalInv * L) * (L.chronologicalInv * L)ᵀ by
    simp only [transpose_mul, Matrix.mul_assoc],
    hL.chronologicalInv_mul_self, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- Left reconstruction of `L * Lᵀ`: `L * L⊖ * (L * Lᵀ) = L * Lᵀ`. -/
theorem IsMinimalLowerTriangular.mul_chronologicalInv_mul_gram {L : Matrix ι ι K}
    (hL : L.IsMinimalLowerTriangular) : L * L.chronologicalInv * (L * Lᵀ) = L * Lᵀ := by
  rw [← Matrix.mul_assoc, hL.mul_chronologicalInv_mul_self]

/-- For a positive-diagonal lower-triangular matrix `L`, `L.chronologicalInv = L⁻¹`. -/
theorem IsPosDiagLowerTriangular.chronologicalInv_eq_inv {L : Matrix ι ι K}
    (hL : L.IsPosDiagLowerTriangular) : L.chronologicalInv = L⁻¹ := by
  have hleft : L.chronologicalInv * L = 1 := by
    rw [hL.isMinimalLowerTriangular.chronologicalInv_mul_self, hL.activeDiagIndexSet_eq_univ]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  calc L.chronologicalInv = L.chronologicalInv * (L * L⁻¹) := by
        rw [mul_nonsing_inv L hL.isUnit_det, Matrix.mul_one]
    _ = L⁻¹ := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

@[simp] theorem chronologicalInv_one : (1 : Matrix ι ι K).chronologicalInv = 1 :=
  isPosDiagLowerTriangular_one.chronologicalInv_eq_inv.trans inv_one

/-- The chronological inverse of a nonnegative diagonal matrix `diagonal d` is
`diagonal (fun i ↦ (d i)⁻¹)`. -/
theorem chronologicalInv_diagonal {d : ι → K} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).chronologicalInv = diagonal (fun i ↦ (d i)⁻¹) := by
  have hmin : (diagonal d).IsMinimalLowerTriangular :=
    isMinimalLowerTriangular_diagonal_iff.mpr hd
  ext i j
  by_cases hij : i = j
  · subst hij; rw [hmin.chronologicalInv_apply_diag i]; simp
  · rw [diagonal_apply_ne _ hij, chronologicalInv_apply]
    split_ifs with hi hj
    · have hsub : (diagonal d).submatrix
          (Subtype.val : (diagonal d).activeDiagIndexSet → ι) Subtype.val =
          diagonal (fun a : (diagonal d).activeDiagIndexSet ↦ d a.val) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [show a.val ≠ b.val from fun h ↦ hab (Subtype.ext h), hab]
      rw [hsub, inv_diagonal]
      exact diagonal_apply_ne _ (fun h ↦ hij (congrArg Subtype.val h))
    · rfl
    · rfl

end MinimalChronologicalInv

end ChronologicalInverse

/-! ### Singular Real Lower-Triangular LQ Factorization -/

section SingularLQ

private lemma eq_zero_of_mul_transpose_self_eq_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M * Mᵀ = 0) : M = 0 := by
  ext i j
  have hii : (M * Mᵀ) i i = 0 := by rw [hM]; rfl
  rw [Matrix.mul_apply] at hii
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
    rw [transpose_apply]; exact mul_self_nonneg (M i k)).mp hii j (Finset.mem_univ j)
  rw [transpose_apply] at hj; exact mul_self_eq_zero.mp hj

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Gram orthogonal matching for minimal lower-triangular factors**: if `L` is minimal lower
triangular and `L * Lᵀ = A * Aᵀ` over `ℝ`, then `∃ Q ∈ orthogonalGroup ι ℝ, A = L * Q`. -/
theorem IsMinimalLowerTriangular.exists_orthogonal_eq_mul_of_mul_transpose_eq
    {L A : Matrix ι ι ℝ} (hL : L.IsMinimalLowerTriangular) (hgram : L * Lᵀ = A * Aᵀ) :
    ∃ Q ∈ orthogonalGroup ι ℝ, A = L * Q := by
  let I := L.activeDiagIndexSet
  let E : Matrix ι I ℝ := activeEmbedding I
  let LII : Matrix I I ℝ := L.submatrix Subtype.val Subtype.val
  have hunit : IsUnit LII.det := by convert hL.activeSubmatrix_isPosDiag.isUnit_det
  let V : Matrix I ι ℝ := LII⁻¹ * (Eᵀ * A)
  have hL_gram_sub : Eᵀ * (L * Lᵀ) * E = LII * LIIᵀ := by
    have hEL : Eᵀ * L = LII * Eᵀ := hL.transpose_activeEmbedding_mul_eq
    have hLtE : Lᵀ * E = E * LIIᵀ := by
      simpa only [transpose_mul, transpose_transpose] using congrArg transpose hEL
    calc Eᵀ * (L * Lᵀ) * E = (Eᵀ * L) * (Lᵀ * E) := by simp only [Matrix.mul_assoc]
      _ = LII * (Eᵀ * E) * LIIᵀ := by rw [hEL, hLtE]; simp only [Matrix.mul_assoc]
      _ = LII * LIIᵀ := by rw [transpose_activeEmbedding_mul_self, Matrix.mul_one]
  have hVV : V * Vᴴ = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    calc V * Vᵀ = LII⁻¹ * (Eᵀ * (A * Aᵀ) * E) * LII⁻¹ᵀ := by
            simp only [V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (LII⁻¹ * LII) * (LII⁻¹ * LII)ᵀ := by
            rw [← hgram, hL_gram_sub]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul LII hunit, transpose_one, Matrix.mul_one]
  obtain ⟨Q, hQorth, hQsub⟩ :=
    exists_mul_conjTranspose_eq_one_and_submatrix_eq V Subtype.val_injective hVV
  refine ⟨Q, by rw [mem_orthogonalGroup_iff]; simpa using hQorth, ?_⟩
  have hLQ : L * Q = L * L.chronologicalInv * A := by
    calc L * Q = L * (E * Eᵀ) * Q := by rw [hL.mul_activeProj]
      _ = L * E * (Eᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = L * (E * LII⁻¹ * Eᵀ) * A := by
          rw [transpose_activeEmbedding_mul, hQsub]; simp only [V, Matrix.mul_assoc]
      _ = L * L.chronologicalInv * A := rfl
  have hD : (A - L * Q) * (A - L * Q)ᵀ = 0 := by
    have hfactor : A - L * Q = (1 - L * L.chronologicalInv) * A := by
      rw [hLQ, Matrix.sub_mul, Matrix.one_mul]
    have hann : (1 - L * L.chronologicalInv) * L = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hL.mul_chronologicalInv_mul_self, sub_self]
    rw [hfactor, transpose_mul]
    calc (1 - L * L.chronologicalInv) * A * (Aᵀ * (1 - L * L.chronologicalInv)ᵀ)
        = (1 - L * L.chronologicalInv) * (A * Aᵀ) * (1 - L * L.chronologicalInv)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = ((1 - L * L.chronologicalInv) * L) * ((1 - L * L.chronologicalInv) * L)ᵀ := by
            rw [← hgram]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hann, Matrix.zero_mul]
  exact sub_eq_zero.mp (eq_zero_of_mul_transpose_self_eq_zero hD)

/-- Every real square matrix `A` equals its canonical minimal Cholesky factor times an orthogonal
matrix `Q`. -/
theorem exists_orthogonal_eq_minimalCholesky_mul (A : Matrix ι ι ℝ) :
    ∃ Q ∈ orthogonalGroup ι ℝ,
      A = (show (A * Aᵀ).PosSemidef from by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_self_mul_conjTranspose A).minimalCholesky * Q := by
  have hAA : (A * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  exact hAA.minimalCholesky_isMinimal.exists_orthogonal_eq_mul_of_mul_transpose_eq
    hAA.minimalCholesky_mul_transpose

/-- **Singular real minimal lower-triangular `LQ` factorization**: every real square matrix
`A : Matrix ι ι ℝ` factors as `A = L * Q` with `L.IsMinimalLowerTriangular` and
`Q ∈ Matrix.orthogonalGroup ι ℝ`. -/
theorem exists_isMinimalLowerTriangular_mul_orthogonal (A : Matrix ι ι ℝ) :
    ∃ L Q : Matrix ι ι ℝ, L.IsMinimalLowerTriangular ∧ Q ∈ orthogonalGroup ι ℝ ∧ A = L * Q := by
  have hAA : (A * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  obtain ⟨Q, hQ, hAQ⟩ := exists_orthogonal_eq_minimalCholesky_mul A
  exact ⟨hAA.minimalCholesky, Q, hAA.minimalCholesky_isMinimal, hQ, hAQ⟩

/-- **Singular real nonnegative-diagonal lower-triangular `LQ` factorization**: every real square
matrix `A : Matrix ι ι ℝ` factors as `A = L * Q` with `L.IsNonnegDiagLowerTriangular` and
`Q ∈ Matrix.orthogonalGroup ι ℝ`. -/
theorem exists_isNonnegDiagLowerTriangular_mul_orthogonal (A : Matrix ι ι ℝ) :
    ∃ L Q : Matrix ι ι ℝ,
      L.IsNonnegDiagLowerTriangular ∧ Q ∈ orthogonalGroup ι ℝ ∧ A = L * Q := by
  obtain ⟨L, Q, hL, hQ, hAQ⟩ := exists_isMinimalLowerTriangular_mul_orthogonal A
  exact ⟨L, Q, hL.isNonnegDiagLowerTriangular, hQ, hAQ⟩

/-- **Gram orthogonal equivalence**: `A * Aᵀ = B * Bᵀ` iff
`∃ Q ∈ orthogonalGroup ι ℝ, A = B * Q`. -/
theorem mul_transpose_self_eq_iff_exists_orthogonal_mul (A B : Matrix ι ι ℝ) :
    A * Aᵀ = B * Bᵀ ↔ ∃ Q ∈ orthogonalGroup ι ℝ, A = B * Q := by
  refine ⟨fun hAB ↦ ?_, fun ⟨Q, hQ, hEq⟩ ↦ ?_⟩
  · have hAA : (A * Aᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
    let L := hAA.minimalCholesky
    obtain ⟨Q₁, hQ₁, hAQ₁⟩ :=
      hAA.minimalCholesky_isMinimal.exists_orthogonal_eq_mul_of_mul_transpose_eq
        hAA.minimalCholesky_mul_transpose
    obtain ⟨Q₂, hQ₂, hBQ₂⟩ :=
      hAA.minimalCholesky_isMinimal.exists_orthogonal_eq_mul_of_mul_transpose_eq
        (hAA.minimalCholesky_mul_transpose.trans hAB)
    refine ⟨Q₂ᵀ * Q₁, Submonoid.mul_mem _ ?_ hQ₁, ?_⟩
    · rw [mem_orthogonalGroup_iff, transpose_transpose]
      exact (mem_orthogonalGroup_iff' _ _).mp hQ₂
    · calc A = L * Q₁ := hAQ₁
        _ = (L * Q₂) * (Q₂ᵀ * Q₁) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, (mem_orthogonalGroup_iff _ _).mp hQ₂,
              Matrix.one_mul]
        _ = B * (Q₂ᵀ * Q₁) := by rw [← hBQ₂]
  · rw [hEq]
    calc (B * Q) * (B * Q)ᵀ = B * (Q * Qᵀ) * Bᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = B * Bᵀ := by rw [(mem_orthogonalGroup_iff _ _).mp hQ, Matrix.mul_one]

end SingularLQ

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Singular minimal lower-triangular witness `Matrix.of ![![0, 0], ![0, 1]]` on `Fin 2`. -/
def singularMinimalDiagFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]

theorem singularMinimalDiagFinTwo_def :
    singularMinimalDiagFinTwo = Matrix.of ![![0, 0], ![0, 1]] := rfl

@[simp, grind =] theorem singularMinimalDiagFinTwo_apply (i j : Fin 2) :
    singularMinimalDiagFinTwo i j = ![![(0 : ℝ), 0], ![0, 1]] i j := rfl

/-- Singular non-minimal lower-triangular witness `Matrix.of ![![0, 0], ![1, 0]]` on `Fin 2`. -/
def singularNonMinimalFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]

theorem singularNonMinimalFinTwo_def :
    singularNonMinimalFinTwo = Matrix.of ![![0, 0], ![1, 0]] := rfl

@[simp, grind =] theorem singularNonMinimalFinTwo_apply (i j : Fin 2) :
    singularNonMinimalFinTwo i j = ![![(0 : ℝ), 0], ![1, 0]] i j := rfl

/-- Rank-one minimal lower-triangular witness `Matrix.of ![![1, 0], ![1, 0]]` on `Fin 2`. -/
def singularMinimalRankOneFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]

theorem singularMinimalRankOneFinTwo_def :
    singularMinimalRankOneFinTwo = Matrix.of ![![1, 0], ![1, 0]] := rfl

@[simp, grind =] theorem singularMinimalRankOneFinTwo_apply (i j : Fin 2) :
    singularMinimalRankOneFinTwo i j = ![![(1 : ℝ), 0], ![1, 0]] i j := rfl

/-- Strict hierarchy and non-uniqueness witnesses on `Fin 2`:
`IsPosDiag ⊊ IsMinimal ⊊ IsNonnegDiag ⊊ IsLowerTriangular`, distinct nonnegative-diagonal
lower-triangular factors sharing `L * Lᵀ = singularMinimalDiagFinTwo`, and a positive-diagonal
non-lower-triangular matrix. -/
theorem minimalCholesky_fin_two_witnesses :
    singularMinimalDiagFinTwo.IsMinimalLowerTriangular ∧
      ¬ singularMinimalDiagFinTwo.IsPosDiagLowerTriangular ∧
      singularNonMinimalFinTwo.IsNonnegDiagLowerTriangular ∧
      ¬ singularNonMinimalFinTwo.IsMinimalLowerTriangular ∧
      singularMinimalDiagFinTwo ≠ singularNonMinimalFinTwo ∧
      singularMinimalDiagFinTwo * singularMinimalDiagFinTwoᵀ = singularMinimalDiagFinTwo ∧
      singularNonMinimalFinTwo * singularNonMinimalFinTwoᵀ = singularMinimalDiagFinTwo ∧
      (diagonal ![(1 : ℝ), -1]).IsLowerTriangular ∧
      ¬ (diagonal ![(1 : ℝ), -1]).IsNonnegDiagLowerTriangular ∧
      ¬ (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]).IsLowerTriangular := by
  have hL0_tri : singularMinimalDiagFinTwo.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hM0_tri : singularNonMinimalFinTwo.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨⟨⟨hL0_tri, fun i ↦ by fin_cases i <;> simp⟩, fun i hi j ↦ ?_⟩, ?_,
    ⟨hM0_tri, fun i ↦ by fin_cases i <;> simp⟩, ?_, ?_, ?_, ?_,
    blockTriangular_diagonal _, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hi ⊢
  · intro hpos; have h0 := hpos.diag_pos 0; simp at h0
  · intro hmin; have h10 := hmin.col_eq_zero (i := 0) (by simp) 1; simp at h10
  · intro h; have h11 := congr_fun (congr_fun h 1) 1; simp at h11
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro hnn; have h1 := hnn.diag_nonneg 1; norm_num at h1
  · intro htri; have h01 := htri (by decide : (0 : Fin 2) < 1); simp at h01

/-- Explicit `Fin 2` witness showing that `L₁ = Matrix.of ![![1, 0], ![1, 0]]` is minimal lower
triangular with `L₁ * L₁ᵀ = Matrix.of ![![1, 1], ![1, 1]]`, `L₁.activeDiagIndexSet = {0}`,
`L₁.chronologicalInv = Matrix.of ![![1, 0], ![0, 0]]`, and `(L₁ * L₁⊖)ᵀ ≠ L₁ * L₁⊖`, proving that
the chronological inverse differs in general from the Moore–Penrose pseudoinverse. -/
theorem chronologicalInv_not_symm_mul_fin_two :
    singularMinimalRankOneFinTwo.IsMinimalLowerTriangular ∧
      singularMinimalRankOneFinTwo * singularMinimalRankOneFinTwoᵀ =
        Matrix.of ![![(1 : ℝ), 1], ![1, 1]] ∧
      singularMinimalRankOneFinTwo.activeDiagIndexSet = {0} ∧
      singularMinimalRankOneFinTwo.chronologicalInv = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] ∧
      (singularMinimalRankOneFinTwo * singularMinimalRankOneFinTwo.chronologicalInv)ᵀ ≠
        singularMinimalRankOneFinTwo * singularMinimalRankOneFinTwo.chronologicalInv := by
  have hmin : singularMinimalRankOneFinTwo.IsMinimalLowerTriangular := by
    refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp⟩, fun i hi j ↦ ?_⟩
    · change i < j at hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp at hi ⊢
  have hgram : singularMinimalRankOneFinTwo * singularMinimalRankOneFinTwoᵀ =
      Matrix.of ![![(1 : ℝ), 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hact : singularMinimalRankOneFinTwo.activeDiagIndexSet = {0} := by
    ext i; fin_cases i <;> simp
  have hinv : singularMinimalRankOneFinTwo.chronologicalInv =
      Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa using hmin.chronologicalInv_apply_diag 0
    · exact chronologicalInv_apply_of_notMem_right _ 0 (by simp [hact])
    · exact chronologicalInv_apply_of_notMem_left _ (by simp [hact]) 0
    · exact chronologicalInv_apply_of_notMem_left _ (by simp [hact]) 1
  have hnsymm :
      (singularMinimalRankOneFinTwo * singularMinimalRankOneFinTwo.chronologicalInv)ᵀ ≠
        singularMinimalRankOneFinTwo * singularMinimalRankOneFinTwo.chronologicalInv := by
    intro hsymm
    have h01 := congr_fun (congr_fun hsymm 0) 1
    rw [hinv] at h01; simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨hmin, hgram, hact, hinv, hnsymm⟩

/-- Minimality is not closed under matrix multiplication: both `singularMinimalDiagFinTwo` and
`singularMinimalRankOneFinTwo` are minimal lower triangular, yet their product is
`singularNonMinimalFinTwo`, which is not minimal. -/
theorem exists_isMinimal_not_isMinimal_mul_fin_two :
    singularMinimalDiagFinTwo.IsMinimalLowerTriangular ∧
      singularMinimalRankOneFinTwo.IsMinimalLowerTriangular ∧
      singularMinimalDiagFinTwo * singularMinimalRankOneFinTwo = singularNonMinimalFinTwo ∧
      ¬ (singularMinimalDiagFinTwo * singularMinimalRankOneFinTwo).IsMinimalLowerTriangular := by
  have hprod : singularMinimalDiagFinTwo * singularMinimalRankOneFinTwo =
      singularNonMinimalFinTwo := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨minimalCholesky_fin_two_witnesses.1, chronologicalInv_not_symm_mul_fin_two.1,
    hprod, hprod ▸ minimalCholesky_fin_two_witnesses.2.2.2.1⟩

end Witnesses

end Matrix
