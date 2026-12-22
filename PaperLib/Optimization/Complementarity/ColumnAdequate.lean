module

public import PaperLib.Optimization.Complementarity.Basic

/-!
# Column Sufficient Matrices, Column Adequate Matrices, and Ingleton's w-Uniqueness Theorem

This module develops the linear complementarity theory of column sufficient matrices
(`Matrix.IsColSufficient`), column adequate matrices (`Matrix.IsColAdequate`), and `w`-uniqueness
of linear complementarity solutions (`Complementarity.HasWUniqueLCPSolution`) over finite index
types:

1. **Definitions and sign-reversal hierarchy**: `Matrix.IsColSufficient`, `Matrix.IsColAdequate`,
   the inclusions `Matrix.IsPMatrix.isColAdequate`, `Matrix.IsColAdequate.isColSufficient`,
   `Matrix.IsPMatrix.isColSufficient`, and the nonzero coordinate nonnegativity property
   `Matrix.IsColSufficient.exists_mul_mulVec_nonneg`.
2. **Closure properties and bordered zero-row block characterization**: invariance under injective
   principal submatrices (`Matrix.IsColSufficient.submatrix_injective`,
   `Matrix.IsColAdequate.submatrix_injective`) and simultaneous permutations
   (`Matrix.isColSufficient_submatrix_equiv_iff`, `Matrix.isColAdequate_submatrix_equiv_iff`),
   simultaneous diagonal scalings `diagonal p * M * diagonal q` with `0 < p i * q i`
   (`Matrix.isColAdequate_diagonal_mul_diagonal_iff`,
   `Matrix.isColSufficient_diagonal_mul_diagonal_iff`), and the bordered zero-row block
   characterization `(fromBlocks M B 0 0).IsColAdequate ↔ M.IsColAdequate ∧ B = 0`
   (`Matrix.isColAdequate_fromBlocks_zero_iff`).
3. **Unique zero solution for strictly positive data and Ingleton's theorem**: `w`-uniqueness of
   `LCP(M, q)` (`Complementarity.HasWUniqueLCPSolution`), unique solvability by `z = 0` when `M` is
   column sufficient and `0 < q i`
   (`Complementarity.eq_zero_of_isLCPSolution_of_isColSufficient_of_pos`,
   `Complementarity.existsUnique_isLCPSolution_of_isColSufficient_of_pos`), and Ingleton's (1966,
   1970) characterization `M.IsColAdequate ↔ ∀ q, Complementarity.HasWUniqueLCPSolution M q`
   (`Matrix.isColAdequate_iff_forall_hasWUniqueLCPSolution`).
4. **Two-dimensional separation witnesses**: `Matrix.colAdequateNonPMatrix`
   (`![![1, -1], ![-1, 1]]`, symmetric positive semidefinite and column adequate yet not a
   P-matrix) and `Matrix.colSufficientNonAdequateMatrix` (`![![0, -1], ![1, 1]]`, column sufficient
   yet neither column adequate nor `w`-unique at `q = 0`).

## Main declarations

- `Matrix.IsColSufficient`, `Matrix.isColSufficient_def`, `Matrix.isColSufficient_iff`,
  `Matrix.IsColAdequate`, `Matrix.isColAdequate_def`, `Matrix.isColAdequate_iff`.
- `Matrix.IsColAdequate.isColSufficient`, `Matrix.IsPMatrix.isColAdequate`,
  `Matrix.IsPMatrix.isColSufficient`, `Matrix.IsColSufficient.exists_mul_mulVec_nonneg`.
- `Matrix.IsColSufficient.submatrix_injective`, `Matrix.IsColAdequate.submatrix_injective`,
  `Matrix.IsColSufficient.submatrix_equiv`, `Matrix.IsColAdequate.submatrix_equiv`,
  `Matrix.isColSufficient_submatrix_equiv_iff`, `Matrix.isColAdequate_submatrix_equiv_iff`,
  `Matrix.isColAdequate_diagonal_mul_diagonal_iff`,
  `Matrix.isColSufficient_diagonal_mul_diagonal_iff`,
  `Matrix.isColAdequate_fromBlocks_zero_iff`.
- `Complementarity.HasWUniqueLCPSolution`, `Complementarity.hasWUniqueLCPSolution_def`,
  `Complementarity.hasWUniqueLCPSolution_iff`,
  `Complementarity.hasWUniqueLCPSolution_iff_mulVec_eq`,
  `Complementarity.eq_zero_of_isLCPSolution_of_isColSufficient_of_pos`,
  `Complementarity.existsUnique_isLCPSolution_of_isColSufficient_of_pos`.
- `Matrix.isColAdequate_iff_forall_hasWUniqueLCPSolution`.
- `Matrix.colAdequateNonPMatrix`, `Matrix.isSymm_colAdequateNonPMatrix`,
  `Matrix.posSemidef_colAdequateNonPMatrix`, `Matrix.isColAdequate_colAdequateNonPMatrix`,
  `Matrix.not_isPMatrix_colAdequateNonPMatrix`, `Matrix.colSufficientNonAdequateMatrix`,
  `Matrix.isColSufficient_colSufficientNonAdequateMatrix`,
  `Matrix.not_isColAdequate_colSufficientNonAdequateMatrix`,
  `Matrix.not_hasWUniqueLCPSolution_colSufficientNonAdequateMatrix_zero`.

## References

* A. Dutta, R. Deb, A. K. Das, *On some properties of $\omega$-uniqueness in tensor
  complementarity problem*, arXiv:2203.08582 (2022) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace Matrix

/-! ### Column sufficient and column adequate matrices -/

section DefinitionsAndHierarchy

/-- A real square matrix `M : Matrix ι ι ℝ` is **column sufficient** if for every vector
`z : ι → ℝ`, having `z i * (M *ᵥ z) i ≤ 0` at every coordinate `i : ι` forces
`z i * (M *ᵥ z) i = 0` at every coordinate `i : ι`. -/
@[expose]
def IsColSufficient {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i ≤ 0) → ∀ i, z i * (M *ᵥ z) i = 0

/-- Definitional expansion of `Matrix.IsColSufficient`. -/
theorem isColSufficient_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    M.IsColSufficient ↔
      ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i ≤ 0) → ∀ i, z i * (M *ᵥ z) i = 0 :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsColSufficient`. -/
@[simp, grind =]
theorem isColSufficient_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.IsColSufficient ↔
      ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i ≤ 0) → ∀ i, z i * (M *ᵥ z) i = 0 :=
  Iff.rfl

/-- A real square matrix `M : Matrix ι ι ℝ` is **column adequate** (Ingleton 1966) if for every
vector `z : ι → ℝ`, having `z i * (M *ᵥ z) i ≤ 0` at every coordinate `i : ι` forces
`M *ᵥ z = 0`. -/
@[expose]
def IsColAdequate {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i ≤ 0) → M *ᵥ z = 0

/-- Definitional expansion of `Matrix.IsColAdequate`. -/
theorem isColAdequate_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    M.IsColAdequate ↔ ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i ≤ 0) → M *ᵥ z = 0 :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsColAdequate`. -/
@[simp, grind =]
theorem isColAdequate_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.IsColAdequate ↔ ∀ z : ι → ℝ, (∀ i, z i * (M *ᵥ z) i ≤ 0) → M *ᵥ z = 0 :=
  Iff.rfl

/-- Every column adequate matrix is column sufficient. -/
theorem IsColAdequate.isColSufficient {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsColAdequate) : M.IsColSufficient := by
  intro z hz i
  rw [hM z hz, Pi.zero_apply, mul_zero]

/-- Every real P-matrix is column adequate. -/
theorem IsPMatrix.isColAdequate {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsPMatrix) : M.IsColAdequate := by
  intro z hz
  by_cases hz0 : z = 0
  · rw [hz0, mulVec_zero]
  · obtain ⟨i, hi⟩ := hM.exists_mul_mulVec_pos hz0
    exact False.elim ((hz i).not_gt hi)

/-- Every real P-matrix is column sufficient. -/
theorem IsPMatrix.isColSufficient {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsPMatrix) : M.IsColSufficient :=
  hM.isColAdequate.isColSufficient

/-- For any column sufficient matrix `M` and any nonzero vector `z ≠ 0`, there exists a coordinate
`i : ι` with `z i ≠ 0` and `0 ≤ z i * (M *ᵥ z) i`. -/
theorem IsColSufficient.exists_mul_mulVec_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsColSufficient) {z : ι → ℝ} (hz : z ≠ 0) :
    ∃ i : ι, z i ≠ 0 ∧ 0 ≤ z i * (M *ᵥ z) i := by
  by_cases hall : ∀ i, z i * (M *ᵥ z) i ≤ 0
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    exact ⟨i₀, hi₀, (hM z hall i₀).symm.le⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    refine ⟨i, fun h0 ↦ ?_, hi.le⟩
    rw [h0, zero_mul] at hi
    exact lt_irrefl 0 hi

end DefinitionsAndHierarchy

/-! ### Principal submatrices, permutations, diagonal scalings, and bordered zero-row blocks -/

section ClosureAndBlocks

private noncomputable def extendByZero {ι κ : Type*} (e : κ → ι) (x : κ → ℝ) (i : ι) : ℝ := by
  classical
  exact if h : ∃ k : κ, e k = i then x h.choose else 0

private lemma extendByZero_apply_eq {ι κ : Type*} {e : κ → ι} (he : Function.Injective e)
    (x : κ → ℝ) (k : κ) : extendByZero e x (e k) = x k := by
  classical
  have hex : ∃ l : κ, e l = e k := ⟨k, rfl⟩
  simp only [extendByZero, hex, ↓reduceDIte]
  exact congrArg x (he hex.choose_spec)

private lemma extendByZero_apply_of_not_exists {ι κ : Type*} (e : κ → ι) (x : κ → ℝ) {i : ι}
    (hi : ¬ ∃ k : κ, e k = i) : extendByZero e x i = 0 := by
  classical
  simp [extendByZero, hi]

private lemma mulVec_extendByZero {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℝ)
    {e : κ → ι} (he : Function.Injective e) (x : κ → ℝ) (k : κ) :
    (M *ᵥ extendByZero e x) (e k) = (M.submatrix e e *ᵥ x) k := by
  classical
  simp only [mulVec, dotProduct, submatrix_apply]
  have hsum :
      ∑ j : ι, M (e k) j * extendByZero e x j =
        ∑ j ∈ Finset.univ.image e, M (e k) j * extendByZero e x j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hnot : ¬ ∃ l : κ, e l = j := fun ⟨l, hl⟩ ↦
      hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩)
    rw [extendByZero_apply_of_not_exists e x hnot, mul_zero]
  rw [hsum, Finset.sum_image fun _ _ _ _ h ↦ he h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [extendByZero_apply_eq he]

private lemma mul_mulVec_extendByZero_nonpos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} {e : κ → ι} (he : Function.Injective e) {x : κ → ℝ}
    (hx : ∀ k, x k * (M.submatrix e e *ᵥ x) k ≤ 0) (i : ι) :
    extendByZero e x i * (M *ᵥ extendByZero e x) i ≤ 0 := by
  by_cases hi : ∃ k : κ, e k = i
  · obtain ⟨k, rfl⟩ := hi
    rw [extendByZero_apply_eq he, mulVec_extendByZero M he x k]
    exact hx k
  · rw [extendByZero_apply_of_not_exists e x hi, zero_mul]

/-- Any principal submatrix of a column sufficient matrix along an injective map is column
sufficient. -/
theorem IsColSufficient.submatrix_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) {e : κ → ι} (he : Function.Injective e) :
    (M.submatrix e e).IsColSufficient := by
  intro x hx k
  have h0 := hM (extendByZero e x) (mul_mulVec_extendByZero_nonpos he hx) (e k)
  rwa [extendByZero_apply_eq he, mulVec_extendByZero M he x k] at h0

/-- Any principal submatrix of a column adequate matrix along an injective map is column
adequate. -/
theorem IsColAdequate.submatrix_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.IsColAdequate) {e : κ → ι} (he : Function.Injective e) :
    (M.submatrix e e).IsColAdequate := by
  intro x hx
  have h0 := hM (extendByZero e x) (mul_mulVec_extendByZero_nonpos he hx)
  ext k
  rw [Pi.zero_apply, ← mulVec_extendByZero M he x k, h0, Pi.zero_apply]

/-- Simultaneous permutation of rows and columns preserves `Matrix.IsColSufficient`. -/
theorem IsColSufficient.submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) (e : κ ≃ ι) :
    (M.submatrix e e).IsColSufficient :=
  hM.submatrix_injective e.injective

/-- Simultaneous permutation of rows and columns preserves `Matrix.IsColAdequate`. -/
theorem IsColAdequate.submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.IsColAdequate) (e : κ ≃ ι) :
    (M.submatrix e e).IsColAdequate :=
  hM.submatrix_injective e.injective

/-- Simultaneous permutation of rows and columns preserves and reflects `Matrix.IsColSufficient`. -/
@[grind =]
theorem isColSufficient_submatrix_equiv_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (M.submatrix e e).IsColSufficient ↔ M.IsColSufficient :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-- Simultaneous permutation of rows and columns preserves and reflects `Matrix.IsColAdequate`. -/
@[grind =]
theorem isColAdequate_submatrix_equiv_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (M.submatrix e e).IsColAdequate ↔ M.IsColAdequate :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

private lemma mulVec_diagonal_mul_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (p q z : ι → ℝ) (i : ι) :
    ((diagonal p * M * diagonal q) *ᵥ z) i = p i * (M *ᵥ fun j ↦ q j * z j) i := by
  rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  congr 2
  ext j
  exact mulVec_diagonal q z j

private lemma mul_mulVec_of_diagonal_mul_diagonal_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {p q z : ι → ℝ} (hpq : ∀ i, 0 < p i * q i)
    (hz : ∀ i, z i * ((diagonal p * M * diagonal q) *ᵥ z) i ≤ 0) (i : ι) :
    (q i * z i) * (M *ᵥ fun j ↦ q j * z j) i ≤ 0 := by
  have hpi : p i ≠ 0 := fun h0 ↦ by
    have := hpq i; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  have hzi := hz i
  rw [mulVec_diagonal_mul_diagonal_apply] at hzi
  have hmul : (p i * p i) * ((q i * z i) * (M *ᵥ fun j ↦ q j * z j) i) ≤ 0 := by
    have hid : (p i * p i) * ((q i * z i) * (M *ᵥ fun j ↦ q j * z j) i) =
        (p i * q i) * (z i * (p i * (M *ᵥ fun j ↦ q j * z j) i)) := by ring
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos (hpq i).le hzi
  exact nonpos_of_mul_nonpos_right hmul (mul_self_pos.mpr hpi)

private lemma isColAdequate_diagonal_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColAdequate) {p q : ι → ℝ} (hpq : ∀ i, 0 < p i * q i) :
    (diagonal p * M * diagonal q).IsColAdequate := by
  intro z hz
  have hMy0 : M *ᵥ (fun j ↦ q j * z j) = 0 :=
    hM _ (mul_mulVec_of_diagonal_mul_diagonal_nonpos hpq hz)
  ext i
  rw [mulVec_diagonal_mul_diagonal_apply, hMy0, Pi.zero_apply, mul_zero]

private lemma isColSufficient_diagonal_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) {p q : ι → ℝ} (hpq : ∀ i, 0 < p i * q i) :
    (diagonal p * M * diagonal q).IsColSufficient := by
  intro z hz i
  have hy0 : (q i * z i) * (M *ᵥ fun j ↦ q j * z j) i = 0 :=
    hM _ (mul_mulVec_of_diagonal_mul_diagonal_nonpos hpq hz) i
  rw [mulVec_diagonal_mul_diagonal_apply]
  have hid : (p i * q i) * (z i * (p i * (M *ᵥ fun j ↦ q j * z j) i)) =
      (p i * p i) * ((q i * z i) * (M *ᵥ fun j ↦ q j * z j) i) := by ring
  have hprod0 : (p i * q i) * (z i * (p i * (M *ᵥ fun j ↦ q j * z j) i)) = 0 := by
    rw [hid, hy0, mul_zero]
  exact (mul_eq_zero.mp hprod0).resolve_left (hpq i).ne'

private lemma diagonal_inv_mul_diagonal_mul_diagonal_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {p q : ι → ℝ} (hpq : ∀ i, 0 < p i * q i) :
    diagonal (fun i ↦ (p i)⁻¹) * (diagonal p * M * diagonal q) *
      diagonal (fun i ↦ (q i)⁻¹) = M := by
  have hp : ∀ i, p i ≠ 0 := fun i h0 ↦ by
    have := hpq i; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  have hq : ∀ i, q i ≠ 0 := fun i h0 ↦ by
    have := hpq i; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hp_inv : diagonal (fun i ↦ (p i)⁻¹) * diagonal p = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := ι) (α := ℝ) with i
    exact inv_mul_cancel₀ (hp i)
  have hq_inv : diagonal q * diagonal (fun i ↦ (q i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := ι) (α := ℝ) with i
    exact mul_inv_cancel₀ (hq i)
  calc
    diagonal (fun i ↦ (p i)⁻¹) * (diagonal p * M * diagonal q) * diagonal (fun i ↦ (q i)⁻¹)
        = (diagonal (fun i ↦ (p i)⁻¹) * diagonal p) * M *
            (diagonal q * diagonal (fun i ↦ (q i)⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hp_inv, hq_inv, Matrix.one_mul, Matrix.mul_one]

/-- Simultaneous left and right diagonal scaling `diagonal p * M * diagonal q` with
`∀ i, 0 < p i * q i` preserves and reflects `Matrix.IsColAdequate`. -/
theorem isColAdequate_diagonal_mul_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {p q : ι → ℝ} (hpq : ∀ i, 0 < p i * q i) :
    (Matrix.diagonal p * M * Matrix.diagonal q).IsColAdequate ↔ M.IsColAdequate := by
  refine ⟨fun h ↦ ?_, fun h ↦ isColAdequate_diagonal_mul_diagonal h hpq⟩
  have hpq_inv : ∀ i, 0 < (p i)⁻¹ * (q i)⁻¹ := fun i ↦ by
    rw [← mul_inv]; exact inv_pos.mpr (hpq i)
  simpa [diagonal_inv_mul_diagonal_mul_diagonal_inv M hpq] using
    isColAdequate_diagonal_mul_diagonal h hpq_inv

/-- Simultaneous left and right diagonal scaling `diagonal p * M * diagonal q` with
`∀ i, 0 < p i * q i` preserves and reflects `Matrix.IsColSufficient`. -/
theorem isColSufficient_diagonal_mul_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {p q : ι → ℝ} (hpq : ∀ i, 0 < p i * q i) :
    (Matrix.diagonal p * M * Matrix.diagonal q).IsColSufficient ↔ M.IsColSufficient := by
  refine ⟨fun h ↦ ?_, fun h ↦ isColSufficient_diagonal_mul_diagonal h hpq⟩
  have hpq_inv : ∀ i, 0 < (p i)⁻¹ * (q i)⁻¹ := fun i ↦ by
    rw [← mul_inv]; exact inv_pos.mpr (hpq i)
  simpa [diagonal_inv_mul_diagonal_mul_diagonal_inv M hpq] using
    isColSufficient_diagonal_mul_diagonal h hpq_inv

/-- Bordered zero-row block characterization of column adequacy: `fromBlocks M B 0 0` is column
adequate if and only if `M` is column adequate and `B = 0`. -/
theorem isColAdequate_fromBlocks_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} :
    (Matrix.fromBlocks M B 0 0).IsColAdequate ↔ M.IsColAdequate ∧ B = 0 := by
  constructor
  · intro h
    refine ⟨h.submatrix_injective Sum.inl_injective, ?_⟩
    classical
    ext i₀ j₀
    let z : ι ⊕ κ → ℝ := Sum.elim 0 (Pi.single j₀ 1)
    have hz : ∀ s : ι ⊕ κ, z s * (fromBlocks M B 0 0 *ᵥ z) s ≤ 0 := by
      rintro (i | j)
      · simp [z]
      · have hbot : (fromBlocks M B 0 0 *ᵥ z) (Sum.inr j) = 0 := by
          simp [mulVec, dotProduct]
        rw [hbot, mul_zero]
    have hAz := congrFun (h z hz) (Sum.inl i₀)
    rw [Pi.zero_apply, mulVec, dotProduct, Fintype.sum_sum_type] at hAz
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, z, Sum.elim_inl, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Sum.elim_inr] at hAz
    rw [Finset.sum_eq_single j₀] at hAz
    · simpa using hAz
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  · rintro ⟨hM, rfl⟩ z hz
    let x : ι → ℝ := fun i ↦ z (Sum.inl i)
    have htop : ∀ i : ι,
        (fromBlocks M (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) 0 *ᵥ z) (Sum.inl i) = (M *ᵥ x) i :=
      fun i ↦ by simp [x, mulVec, dotProduct, Fintype.sum_sum_type]
    have hx : ∀ i : ι, x i * (M *ᵥ x) i ≤ 0 := fun i ↦ by
      simpa [x, htop i] using hz (Sum.inl i)
    have hMx : M *ᵥ x = 0 := hM x hx
    ext (i | j)
    · rw [htop i, hMx]; rfl
    · simp [mulVec, dotProduct]

end ClosureAndBlocks

end Matrix

namespace Complementarity

/-! ### `w`-uniqueness and strictly positive right-hand sides -/

section WUniqueness

/-- The linear complementarity problem `LCP(M, q)` has a **`w`-unique solution** if any two
solutions `z₁, z₂ : ι → ℝ` of `LCP(M, q)` yield the same slack vector
`M *ᵥ z₁ + q = M *ᵥ z₂ + q`. -/
@[expose]
def HasWUniqueLCPSolution {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) : Prop :=
  ∀ z₁ z₂ : ι → ℝ, IsLCPSolution M q z₁ → IsLCPSolution M q z₂ → M *ᵥ z₁ + q = M *ᵥ z₂ + q

/-- Definitional expansion of `Complementarity.HasWUniqueLCPSolution`. -/
theorem hasWUniqueLCPSolution_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    HasWUniqueLCPSolution M q ↔
      ∀ z₁ z₂ : ι → ℝ, IsLCPSolution M q z₁ → IsLCPSolution M q z₂ →
        M *ᵥ z₁ + q = M *ᵥ z₂ + q :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.HasWUniqueLCPSolution`. -/
@[simp, grind =]
theorem hasWUniqueLCPSolution_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {q : ι → ℝ} :
    HasWUniqueLCPSolution M q ↔
      ∀ z₁ z₂ : ι → ℝ, IsLCPSolution M q z₁ → IsLCPSolution M q z₂ →
        M *ᵥ z₁ + q = M *ᵥ z₂ + q :=
  Iff.rfl

/-- `LCP(M, q)` has a `w`-unique solution if and only if any two solutions `z₁, z₂` satisfy
`M *ᵥ z₁ = M *ᵥ z₂`. -/
theorem hasWUniqueLCPSolution_iff_mulVec_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    {q : ι → ℝ} :
    HasWUniqueLCPSolution M q ↔
      ∀ z₁ z₂ : ι → ℝ, IsLCPSolution M q z₁ → IsLCPSolution M q z₂ → M *ᵥ z₁ = M *ᵥ z₂ := by
  simp only [hasWUniqueLCPSolution_def, add_left_inj]

/-- For a column sufficient matrix `M` and strictly positive vector `q` (`∀ i, 0 < q i`), every
solution `z` of `LCP(M, q)` vanishes (`z = 0`). -/
theorem eq_zero_of_isLCPSolution_of_isColSufficient_of_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) {q z : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hz : IsLCPSolution M q z) : z = 0 := by
  rw [isLCPSolution_iff] at hz
  obtain ⟨hz_nn, _, hcomp⟩ := hz
  have hle : ∀ i, z i * (M *ᵥ z) i ≤ 0 := fun i ↦ by
    have hi := hcomp i
    simp only [Pi.add_apply] at hi
    have hzq : 0 ≤ z i * q i := mul_nonneg (hz_nn i) (hq i).le
    linarith [mul_add (z i) ((M *ᵥ z) i) (q i)]
  have h0 : ∀ i, z i * (M *ᵥ z) i = 0 := hM z hle
  ext i
  have hi := hcomp i
  simp only [Pi.add_apply] at hi
  have hzq0 : z i * q i = 0 := by linarith [mul_add (z i) ((M *ᵥ z) i) (q i), h0 i]
  exact (mul_eq_zero.mp hzq0).resolve_right (hq i).ne'

/-- For any column sufficient matrix `M` and strictly positive vector `q` (`∀ i, 0 < q i`),
`z = 0` is the unique solution of `LCP(M, q)`. -/
theorem existsUnique_isLCPSolution_of_isColSufficient_of_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    ∃! z : ι → ℝ, IsLCPSolution M q z := by
  refine ⟨0, ?_, fun z hz ↦ eq_zero_of_isLCPSolution_of_isColSufficient_of_pos hM hq hz⟩
  change IsLCPSolution M q 0
  rw [isLCPSolution_iff]
  exact ⟨fun _ ↦ le_rfl, fun i ↦ by simpa using (hq i).le, fun _ ↦ by simp⟩

end WUniqueness

end Complementarity

namespace Matrix

/-! ### Ingleton's `w`-uniqueness characterization of column adequate matrices -/

section Ingleton

/-- **Ingleton's theorem (1966, 1970)**: a real square matrix `M : Matrix ι ι ℝ` is column
adequate if and only if `LCP(M, q)` has a `w`-unique solution for every `q : ι → ℝ`. -/
theorem isColAdequate_iff_forall_hasWUniqueLCPSolution {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) :
    M.IsColAdequate ↔ ∀ q : ι → ℝ, Complementarity.HasWUniqueLCPSolution M q := by
  constructor
  · intro hM q z₁ z₂ h₁ h₂
    rw [Complementarity.isLCPSolution_iff] at h₁ h₂
    have hle : ∀ i, (z₁ - z₂) i * (M *ᵥ (z₁ - z₂)) i ≤ 0 := fun i ↦ by
      have hmv : (M *ᵥ (z₁ - z₂)) i = ((M *ᵥ z₁) i + q i) - ((M *ᵥ z₂) i + q i) := by
        rw [mulVec_sub, Pi.sub_apply]
        ring
      rw [Pi.sub_apply, hmv]
      have h1i := h₁.2.2 i
      have h2i := h₂.2.2 i
      simp only [Pi.add_apply] at h1i h2i
      have hprod : (z₁ i - z₂ i) * (((M *ᵥ z₁) i + q i) - ((M *ᵥ z₂) i + q i)) =
          -(z₁ i * ((M *ᵥ z₂) i + q i) + z₂ i * ((M *ᵥ z₁) i + q i)) := by
        linear_combination h1i + h2i
      have hnn₁ : 0 ≤ z₁ i * ((M *ᵥ z₂) i + q i) := mul_nonneg (h₁.1 i) (h₂.2.1 i)
      have hnn₂ : 0 ≤ z₂ i * ((M *ᵥ z₁) i + q i) := mul_nonneg (h₂.1 i) (h₁.2.1 i)
      linarith
    have h0 : M *ᵥ z₁ - M *ᵥ z₂ = 0 := by rw [← mulVec_sub]; exact hM (z₁ - z₂) hle
    rw [sub_eq_zero.mp h0]
  · intro h z hz
    let z₁ : ι → ℝ := fun i ↦ max (z i) 0
    let z₂ : ι → ℝ := fun i ↦ max (-z i) 0
    have hsub : z₁ - z₂ = z := by
      ext i
      simp only [Pi.sub_apply, z₁, z₂]
      rcases le_total 0 (z i) with hnn | hnp
      · rw [max_eq_left hnn, max_eq_right (neg_nonpos.mpr hnn), sub_zero]
      · rw [max_eq_right hnp, max_eq_left (neg_nonneg.mpr hnp), zero_sub, neg_neg]
    have hmv_sub : ∀ i, (M *ᵥ z₁) i - (M *ᵥ z₂) i = (M *ᵥ z) i := fun i ↦ by
      rw [← Pi.sub_apply, ← mulVec_sub, hsub]
    let q : ι → ℝ := fun i ↦
      if 0 < z i then -(M *ᵥ z₁) i
      else if z i < 0 then -(M *ᵥ z₂) i
      else max (-(M *ᵥ z₁) i) (-(M *ᵥ z₂) i)
    have hsol₁ : Complementarity.IsLCPSolution M q z₁ := by
      rw [Complementarity.isLCPSolution_iff]
      refine ⟨fun i ↦ le_max_right _ _, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [Pi.add_apply, q]
        rcases lt_trichotomy 0 (z i) with hpos | hzero | hneg
        · simp [hpos]
        · have h0 : z i = 0 := hzero.symm
          simp only [h0, lt_irrefl, ↓reduceIte]
          linarith [le_max_left (-(M *ᵥ z₁) i) (-(M *ᵥ z₂) i)]
        · have hn : ¬ 0 < z i := not_lt_of_gt hneg
          simp only [hn, hneg, ↓reduceIte]
          have hMz_nn : 0 ≤ (M *ᵥ z) i := by nlinarith [hz i]
          linarith [hmv_sub i]
      · simp only [Pi.add_apply, z₁, q]
        rcases lt_trichotomy 0 (z i) with hpos | hzero | hneg
        · simp [hpos]
        · simp [← hzero]
        · simp [max_eq_right hneg.le]
    have hsol₂ : Complementarity.IsLCPSolution M q z₂ := by
      rw [Complementarity.isLCPSolution_iff]
      refine ⟨fun i ↦ le_max_right _ _, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [Pi.add_apply, q]
        rcases lt_trichotomy 0 (z i) with hpos | hzero | hneg
        · simp only [hpos, ↓reduceIte]
          have hMz_np : (M *ᵥ z) i ≤ 0 := by nlinarith [hz i]
          linarith [hmv_sub i]
        · have h0 : z i = 0 := hzero.symm
          simp only [h0, lt_irrefl, ↓reduceIte]
          linarith [le_max_right (-(M *ᵥ z₁) i) (-(M *ᵥ z₂) i)]
        · have hn : ¬ 0 < z i := not_lt_of_gt hneg
          simp [hn, hneg]
      · simp only [Pi.add_apply, z₂, q]
        rcases lt_trichotomy 0 (z i) with hpos | hzero | hneg
        · simp [max_eq_right (neg_nonpos.mpr hpos.le)]
        · simp [← hzero]
        · have hn : ¬ 0 < z i := not_lt_of_gt hneg
          simp [hn, hneg]
    have heq : M *ᵥ z₁ = M *ᵥ z₂ :=
      (Complementarity.hasWUniqueLCPSolution_iff_mulVec_eq.mp (h q)) z₁ z₂ hsol₁ hsol₂
    rw [← hsub, mulVec_sub, heq, sub_self]

end Ingleton

/-! ### Concrete `Fin 2` separation witnesses -/

section Witnesses

/-- Symmetric positive semidefinite `2 × 2` matrix `![![1, -1], ![-1, 1]]`, which is column
adequate yet fails to be a P-matrix. -/
@[expose]
def colAdequateNonPMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![-1, 1]]

/-- Definitional expansion of `Matrix.colAdequateNonPMatrix`. -/
theorem colAdequateNonPMatrix_def :
    colAdequateNonPMatrix = Matrix.of ![![1, -1], ![-1, 1]] :=
  rfl

/-- Entrywise evaluation of `Matrix.colAdequateNonPMatrix`. -/
@[simp, grind =]
theorem colAdequateNonPMatrix_apply (i j : Fin 2) :
    colAdequateNonPMatrix i j = ![![(1 : ℝ), -1], ![-1, 1]] i j :=
  rfl

private lemma colAdequateNonPMatrix_mulVec (z : Fin 2 → ℝ) :
    colAdequateNonPMatrix *ᵥ z = ![z 0 - z 1, -z 0 + z 1] := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, colAdequateNonPMatrix_apply]
  fin_cases i <;> (dsimp; ring)

/-- `Matrix.colAdequateNonPMatrix` is symmetric. -/
theorem isSymm_colAdequateNonPMatrix : colAdequateNonPMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `Matrix.colAdequateNonPMatrix` is positive semidefinite. -/
theorem posSemidef_colAdequateNonPMatrix : colAdequateNonPMatrix.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_colAdequateNonPMatrix
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, star_trivial]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, colAdequateNonPMatrix_apply]
    dsimp
    have hsq : x 0 * 1 * x 0 + x 0 * -1 * x 1 + (x 1 * -1 * x 0 + x 1 * 1 * x 1) =
        (x 0 - x 1) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _

/-- `Matrix.colAdequateNonPMatrix` is column adequate. -/
theorem isColAdequate_colAdequateNonPMatrix : colAdequateNonPMatrix.IsColAdequate := by
  intro z hz
  have h0 := hz 0
  have h1 := hz 1
  rw [colAdequateNonPMatrix_mulVec] at h0 h1 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsq_le : (z 0 - z 1) ^ 2 ≤ 0 := by nlinarith
  have hdiff : z 0 - z 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  ext i
  fin_cases i <;> (dsimp; linarith)

/-- `Matrix.colAdequateNonPMatrix` is not a P-matrix. -/
theorem not_isPMatrix_colAdequateNonPMatrix : ¬ colAdequateNonPMatrix.IsPMatrix := by
  intro hP
  have hdet := hP.det_pos
  rw [det_fin_two] at hdet
  norm_num at hdet

/-- Non-symmetric `2 × 2` matrix `![![0, -1], ![1, 1]]`, which is column sufficient yet fails to
be column adequate. -/
@[expose]
def colSufficientNonAdequateMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 1]]

/-- Definitional expansion of `Matrix.colSufficientNonAdequateMatrix`. -/
theorem colSufficientNonAdequateMatrix_def :
    colSufficientNonAdequateMatrix = Matrix.of ![![0, -1], ![1, 1]] :=
  rfl

/-- Entrywise evaluation of `Matrix.colSufficientNonAdequateMatrix`. -/
@[simp, grind =]
theorem colSufficientNonAdequateMatrix_apply (i j : Fin 2) :
    colSufficientNonAdequateMatrix i j = ![![(0 : ℝ), -1], ![1, 1]] i j :=
  rfl

private lemma colSufficientNonAdequateMatrix_mulVec (z : Fin 2 → ℝ) :
    colSufficientNonAdequateMatrix *ᵥ z = ![-z 1, z 0 + z 1] := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, colSufficientNonAdequateMatrix_apply]
  fin_cases i <;> (dsimp; ring)

/-- `Matrix.colSufficientNonAdequateMatrix` is column sufficient. -/
theorem isColSufficient_colSufficientNonAdequateMatrix :
    colSufficientNonAdequateMatrix.IsColSufficient := by
  intro z hz i
  have h0 := hz 0
  have h1 := hz 1
  rw [colSufficientNonAdequateMatrix_mulVec] at h0 h1 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hz01_nn : 0 ≤ z 0 * z 1 := by linarith
  have hz1_sq : z 1 ^ 2 ≤ 0 := by nlinarith
  have hz1 : z 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hz1_sq (sq_nonneg _))
  fin_cases i <;> simp [hz1]

/-- `Matrix.colSufficientNonAdequateMatrix` is not column adequate. -/
theorem not_isColAdequate_colSufficientNonAdequateMatrix :
    ¬ colSufficientNonAdequateMatrix.IsColAdequate := by
  intro hA
  have hz : ∀ i : Fin 2, (![(1 : ℝ), 0] : Fin 2 → ℝ) i *
      (colSufficientNonAdequateMatrix *ᵥ ![(1 : ℝ), 0]) i ≤ 0 := by
    intro i
    rw [colSufficientNonAdequateMatrix_mulVec]
    fin_cases i <;> norm_num
  have h0 := congrFun (hA ![(1 : ℝ), 0] hz) 1
  rw [colSufficientNonAdequateMatrix_mulVec] at h0
  norm_num at h0

/-- `LCP(colSufficientNonAdequateMatrix, 0)` fails `w`-uniqueness, admitting solutions `![0, 0]`
and `![1, 0]` with distinct slack vectors. -/
theorem not_hasWUniqueLCPSolution_colSufficientNonAdequateMatrix_zero :
    ¬ Complementarity.HasWUniqueLCPSolution colSufficientNonAdequateMatrix 0 := by
  intro hw
  have hsol₀ : Complementarity.IsLCPSolution colSufficientNonAdequateMatrix 0 ![0, 0] := by
    rw [Complementarity.isLCPSolution_iff, colSufficientNonAdequateMatrix_mulVec]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩
  have hsol₁ : Complementarity.IsLCPSolution colSufficientNonAdequateMatrix 0 ![1, 0] := by
    rw [Complementarity.isLCPSolution_iff, colSufficientNonAdequateMatrix_mulVec]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩
  have heq := congrFun (hw ![0, 0] ![1, 0] hsol₀ hsol₁) 1
  rw [colSufficientNonAdequateMatrix_mulVec, colSufficientNonAdequateMatrix_mulVec] at heq
  norm_num at heq

end Witnesses

end Matrix
