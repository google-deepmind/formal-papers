module

public import PaperLib.LinearAlgebra.Matrix.MMatrix

/-!
# P₀-Matrices, Weak Sign Reversal, and Principal-Minor M-Matrix Equivalence

This module defines P₀-matrices (`Matrix.IsP0Matrix`)—square matrices over partially ordered
commutative rings whose finite principal minors are all nonnegative—and develops their algebraic
closure properties, diagonal-perturbation theory, the Fiedler–Pták weak sign-reversal theorem over
`ℝ`, the principal-minor and weak sign-reversal characterizations of general real M-matrices, the
positive-nullvector structure of singular block-irreducible M-matrices, and concrete `2 × 2` real
separation witnesses:

1. **Definition, basic nonnegativity, and closure**: `Matrix.IsP0Matrix`, `Matrix.isP0Matrix_def`,
   `Matrix.isP0Matrix_iff`, nonnegativity of diagonal entries (`Matrix.IsP0Matrix.diag_nonneg`) and
   full determinants (`Matrix.IsP0Matrix.det_nonneg`), inclusion of the zero matrix and of
   P-matrices (`Matrix.isP0Matrix_zero`, `Matrix.IsPMatrix.isP0Matrix`), invariance under injective
   principal submatrices, permutations, transposition, nonnegative diagonal and scalar scaling, and
   diagonal perturbations (`Matrix.IsP0Matrix.add_diagonal`,
   `Matrix.IsP0Matrix.add_diagonal_isPMatrix`).
2. **Diagonal-shift approximation and Fiedler–Pták weak sign reversal over `ℝ`**: equivalence of
   `A.IsP0Matrix` with `(A + ε • 1).IsPMatrix` for all `ε > 0`
   (`Matrix.isP0Matrix_iff_forall_add_smul_one_isPMatrix`), and equivalence on finite index types
   with the existence for every nonzero `x : ι → ℝ` of an index `i` satisfying `x i ≠ 0` and
   `0 ≤ x i * (A *ᵥ x) i` (`Matrix.IsP0Matrix.exists_ne_zero_and_mul_mulVec_nonneg`,
   `Matrix.isP0Matrix_of_forall_exists_ne_zero_and_mul_mulVec_nonneg`,
   `Matrix.isP0Matrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg`).
3. **M-matrix equivalences and singular block-irreducible M-matrices**: inclusion
   `Matrix.IsMMatrix.isP0Matrix`, equivalence `Matrix.isMMatrix_iff_isZMatrix_and_isP0Matrix`,
   Z-matrix specializations (`Matrix.IsZMatrix.isMMatrix_iff_forall_principalMinor_nonneg`,
   `Matrix.IsZMatrix.isMMatrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg`), and existence of
   a strictly positive nullvector together with the almost non-singular M-matrix property for every
   singular block-irreducible real M-matrix
   (`Matrix.IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible`,
   `Matrix.IsSingularMMatrix.isAlmostNonsingularMMatrix_of_isBlockIrreducible`).
4. **Concrete `Fin 2` witnesses**: `Matrix.of ![![0, 1], ![-1, 0]]` separates `Matrix.IsP0Matrix`
   from both `Matrix.IsPMatrix` and `Matrix.IsZMatrix`
   (`Matrix.exists_isP0Matrix_not_isPMatrix_not_isZMatrix_twoByTwo`), while
   `Matrix.of ![![0, 1], ![1, 0]]` has nonnegative diagonal entries yet fails `Matrix.IsP0Matrix`
   (`Matrix.exists_not_isP0Matrix_diag_nonneg_twoByTwo`).

## Main declarations

- `Matrix.IsP0Matrix`, `Matrix.isP0Matrix_def`, `Matrix.isP0Matrix_iff`,
  `Matrix.IsP0Matrix.principalMinor_nonneg`, `Matrix.IsP0Matrix.diag_nonneg`,
  `Matrix.IsP0Matrix.det_nonneg`, `Matrix.isP0Matrix_zero`, `Matrix.IsPMatrix.isP0Matrix`.
- `Matrix.IsP0Matrix.submatrix_injective`, `Matrix.IsP0Matrix.submatrix_equiv`,
  `Matrix.isP0Matrix_submatrix_equiv_iff`, `Matrix.IsP0Matrix.transpose`,
  `Matrix.isP0Matrix_transpose_iff`, `Matrix.isP0Matrix_diagonal_iff`, `Matrix.isP0Matrix_one`,
  `Matrix.IsP0Matrix.smul`, `Matrix.IsP0Matrix.diagonal_mul`, `Matrix.IsP0Matrix.mul_diagonal`,
  `Matrix.IsP0Matrix.add_diagonal`, `Matrix.IsP0Matrix.add_diagonal_isPMatrix`.
- `Matrix.isP0Matrix_iff_forall_add_smul_one_isPMatrix`,
  `Matrix.IsP0Matrix.exists_ne_zero_and_mul_mulVec_nonneg`,
  `Matrix.isP0Matrix_of_forall_exists_ne_zero_and_mul_mulVec_nonneg`,
  `Matrix.isP0Matrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg`.
- `Matrix.IsMMatrix.isP0Matrix`, `Matrix.isMMatrix_iff_isZMatrix_and_isP0Matrix`,
  `Matrix.IsZMatrix.isMMatrix_iff_forall_principalMinor_nonneg`,
  `Matrix.IsZMatrix.isMMatrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg`,
  `Matrix.IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.isAlmostNonsingularMMatrix_of_isBlockIrreducible`.
- `Matrix.exists_isP0Matrix_not_isPMatrix_not_isZMatrix_twoByTwo`,
  `Matrix.exists_not_isP0Matrix_diag_nonneg_twoByTwo`.

## References

* José J. Oliveira, Ana Sofia Teixeira, *Global attractivity criteria for a discrete-time
  Hopfield neural network model with unbounded delays via singular M-matrices*, arXiv:2502.11016
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace Matrix

/-! ### 1. Definition, basic nonnegativity, and closure properties -/

section Definition

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- A square matrix `A : Matrix ι ι R` is a **P₀-matrix** if every finite principal minor
`A.principalMinor s` is nonnegative. -/
def IsP0Matrix (A : Matrix ι ι R) : Prop :=
  ∀ s : Finset ι, 0 ≤ A.principalMinor s

/-- Definitional expansion of `Matrix.IsP0Matrix`. -/
theorem isP0Matrix_def (A : Matrix ι ι R) :
    A.IsP0Matrix ↔ ∀ s : Finset ι, 0 ≤ A.principalMinor s :=
  Iff.rfl

/-- `A.IsP0Matrix` holds if and only if every finite principal minor of `A` is nonnegative. -/
@[simp, grind =]
theorem isP0Matrix_iff {A : Matrix ι ι R} :
    A.IsP0Matrix ↔ ∀ s : Finset ι, 0 ≤ A.principalMinor s :=
  Iff.rfl

/-- Every finite principal minor of a P₀-matrix is nonnegative. -/
theorem IsP0Matrix.principalMinor_nonneg {A : Matrix ι ι R} (hA : A.IsP0Matrix) (s : Finset ι) :
    0 ≤ A.principalMinor s :=
  hA s

/-- Every diagonal entry of a P₀-matrix is nonnegative. -/
theorem IsP0Matrix.diag_nonneg {A : Matrix ι ι R} (hA : A.IsP0Matrix) (i : ι) : 0 ≤ A i i := by
  simpa [principalMinor_singleton] using hA.principalMinor_nonneg {i}

/-- Every finite P₀-matrix has nonnegative determinant. -/
theorem IsP0Matrix.det_nonneg [Fintype ι] {A : Matrix ι ι R} (hA : A.IsP0Matrix) : 0 ≤ A.det := by
  simpa [principalMinor_univ] using hA.principalMinor_nonneg Finset.univ

/-- The zero matrix over a partially ordered commutative ring with `0 ≤ 1` is a P₀-matrix. -/
theorem isP0Matrix_zero [ZeroLEOneClass R] : (0 : Matrix ι ι R).IsP0Matrix := by
  intro s
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · rw [principalMinor_eq_zero_of_row_eq_zero hi fun _ _ ↦ rfl]

/-- Every P-matrix over a partially ordered commutative ring with `0 ≤ 1` is a P₀-matrix. -/
theorem IsPMatrix.isP0Matrix [ZeroLEOneClass R] {A : Matrix ι ι R} (hA : A.IsPMatrix) :
    A.IsP0Matrix := by
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact (hA.principalMinor_pos hs).le

end Definition

section Closure

variable {ι κ R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- Any principal submatrix of a P₀-matrix along an injective index map is a P₀-matrix. -/
theorem IsP0Matrix.submatrix_injective [DecidableEq κ] {A : Matrix ι ι R} (hA : A.IsP0Matrix)
    {e : κ → ι} (he : Function.Injective e) : (A.submatrix e e).IsP0Matrix := by
  intro s
  let emb : κ ↪ ι := ⟨e, he⟩
  change 0 ≤ (A.submatrix emb emb).principalMinor s
  rw [principalMinor_submatrix A emb s]
  exact hA.principalMinor_nonneg (s.map emb)

/-- Simultaneous permutation of rows and columns preserves `Matrix.IsP0Matrix`. -/
theorem IsP0Matrix.submatrix_equiv [DecidableEq κ] {A : Matrix ι ι R} (hA : A.IsP0Matrix)
    (e : κ ≃ ι) : (A.submatrix e e).IsP0Matrix :=
  hA.submatrix_injective e.injective

/-- Simultaneous permutation of rows and columns preserves and reflects `Matrix.IsP0Matrix`. -/
@[grind =]
theorem isP0Matrix_submatrix_equiv_iff [DecidableEq κ] {A : Matrix ι ι R} (e : κ ≃ ι) :
    (A.submatrix e e).IsP0Matrix ↔ A.IsP0Matrix :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-- The transpose of a P₀-matrix is a P₀-matrix. -/
theorem IsP0Matrix.transpose {A : Matrix ι ι R} (hA : A.IsP0Matrix) : Aᵀ.IsP0Matrix := by
  intro s; rw [principalMinor_transpose]; exact hA.principalMinor_nonneg s

/-- A square matrix is a P₀-matrix if and only if its transpose is a P₀-matrix. -/
@[grind =]
theorem isP0Matrix_transpose_iff {A : Matrix ι ι R} : Aᵀ.IsP0Matrix ↔ A.IsP0Matrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsP0Matrix.transpose⟩

/-- A diagonal matrix over an ordered commutative ring is a P₀-matrix if and only if all of its
diagonal entries are nonnegative. -/
@[grind =]
theorem isP0Matrix_diagonal_iff [IsOrderedRing R] {d : ι → R} :
    (diagonal d).IsP0Matrix ↔ ∀ i, 0 ≤ d i := by
  refine ⟨fun h i ↦ by simpa using h.diag_nonneg i, fun hd s ↦ ?_⟩
  rw [principalMinor_def, det_submatrix_diagonal d Subtype.val_injective]
  exact Finset.prod_nonneg fun i _ ↦ hd i.val

/-- The identity matrix over an ordered commutative ring is a P₀-matrix. -/
theorem isP0Matrix_one [IsOrderedRing R] : (1 : Matrix ι ι R).IsP0Matrix := by
  rw [← diagonal_one, isP0Matrix_diagonal_iff]
  exact fun _ ↦ zero_le_one

/-- Nonnegative scalar multiplication preserves `Matrix.IsP0Matrix`. -/
theorem IsP0Matrix.smul [IsOrderedRing R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) {c : R}
    (hc : 0 ≤ c) : (c • A).IsP0Matrix := by
  intro s; rw [principalMinor_smul]
  exact mul_nonneg (pow_nonneg hc s.card) (hA.principalMinor_nonneg s)

/-- Left multiplication by a nonnegative diagonal matrix preserves `Matrix.IsP0Matrix`. -/
theorem IsP0Matrix.diagonal_mul [Fintype ι] [IsOrderedRing R] {A : Matrix ι ι R}
    (hA : A.IsP0Matrix) {d : ι → R} (hd : 0 ≤ d) : (diagonal d * A).IsP0Matrix := by
  have hmul : diagonal d * A = of fun i j ↦ d i * A i j := by
    ext i j; exact Matrix.diagonal_mul d A i j
  intro s
  rw [hmul, principalMinor_mul_column]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hd i) (hA.principalMinor_nonneg s)

/-- Right multiplication by a nonnegative diagonal matrix preserves `Matrix.IsP0Matrix`. -/
theorem IsP0Matrix.mul_diagonal [Fintype ι] [IsOrderedRing R] {A : Matrix ι ι R}
    (hA : A.IsP0Matrix) {d : ι → R} (hd : 0 ≤ d) : (A * diagonal d).IsP0Matrix := by
  rw [← isP0Matrix_transpose_iff, transpose_mul, diagonal_transpose]
  exact hA.transpose.diagonal_mul hd

/-- Adding any nonnegative diagonal matrix to a P₀-matrix yields a P₀-matrix. -/
theorem IsP0Matrix.add_diagonal [IsOrderedRing R] {A : Matrix ι ι R} (hA : A.IsP0Matrix)
    {d : ι → R} (hd : 0 ≤ d) : (A + diagonal d).IsP0Matrix := by
  intro s
  rw [principalMinor_def]
  let As : Matrix s s R := A.submatrix Subtype.val Subtype.val
  let ds : s → R := fun j ↦ d j.val
  have hAs : As.IsP0Matrix := hA.submatrix_injective Subtype.val_injective
  have hsub : (A + diagonal d).submatrix (Subtype.val : s → ι) Subtype.val =
      As + diagonal ds := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [As, ds]
    · simp [As, ds, hrc, Subtype.coe_ne_coe.mpr hrc]
  rw [hsub, det_add_diagonal]
  exact Finset.sum_nonneg fun t _ ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ hd j.val) (hAs.principalMinor_nonneg tᶜ)

/-- Adding a strictly positive diagonal matrix to a P₀-matrix over a strictly ordered commutative
ring yields a P-matrix. -/
theorem IsP0Matrix.add_diagonal_isPMatrix [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hA : A.IsP0Matrix) {d : ι → R} (hd : ∀ i, 0 < d i) : (A + diagonal d).IsPMatrix := by
  intro s _
  rw [principalMinor_def]
  let As : Matrix s s R := A.submatrix Subtype.val Subtype.val
  let ds : s → R := fun j ↦ d j.val
  have hAs : As.IsP0Matrix := hA.submatrix_injective Subtype.val_injective
  have hsub : (A + diagonal d).submatrix (Subtype.val : s → ι) Subtype.val =
      As + diagonal ds := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [As, ds]
    · simp [As, ds, hrc, Subtype.coe_ne_coe.mpr hrc]
  rw [hsub, det_add_diagonal]
  have hnonneg : ∀ t : Finset s, 0 ≤ (∏ j ∈ t, ds j) * As.principalMinor tᶜ := fun t ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hd j.val).le) (hAs.principalMinor_nonneg tᶜ)
  have hpos : 0 < (∏ j ∈ (Finset.univ : Finset s), ds j) *
      As.principalMinor (Finset.univ : Finset s)ᶜ := by
    rw [Finset.compl_univ, principalMinor_empty, mul_one]
    exact Finset.prod_pos fun j _ ↦ hd j.val
  exact Finset.sum_pos' (fun t _ ↦ hnonneg t) ⟨Finset.univ, Finset.mem_univ _, hpos⟩

end Closure

/-! ### 2. Diagonal-shift approximation and Fiedler–Pták weak sign reversal over `ℝ` -/

section RealFiedlerPtak

/-- A real square matrix `A : Matrix ι ι ℝ` is a P₀-matrix if and only if `A + ε • 1` is a
P-matrix for every `ε > 0`. -/
theorem isP0Matrix_iff_forall_add_smul_one_isPMatrix {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    A.IsP0Matrix ↔ ∀ ε : ℝ, 0 < ε → (A + ε • 1).IsPMatrix := by
  constructor
  · intro hA ε hε
    have hdiag : A + ε • (1 : Matrix ι ι ℝ) = A + diagonal (fun _ ↦ ε) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    exact hA.add_diagonal_isPMatrix fun _ ↦ hε
  · intro hshift s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have hcont : Continuous fun t : ℝ ↦ (A + t • (1 : Matrix ι ι ℝ)).principalMinor s := by
        simp_rw [principalMinor_def]
        exact (continuous_matrix fun _ _ ↦
          continuous_const.add (continuous_id.mul continuous_const)).matrix_det
      have hlim : Tendsto (fun t : ℝ ↦ (A + t • (1 : Matrix ι ι ℝ)).principalMinor s)
          (𝓝[>] (0 : ℝ)) (𝓝 (A.principalMinor s)) := by
        simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hshift t ht).principalMinor_pos hs).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fiedler–Pták weak sign-reversal theorem (forward direction)**: for any finite real P₀-matrix
`A` and any nonzero vector `x : ι → ℝ`, there exists an index `i` with `x i ≠ 0` and
`0 ≤ x i * (A *ᵥ x) i`. -/
theorem IsP0Matrix.exists_ne_zero_and_mul_mulVec_nonneg {A : Matrix ι ι ℝ} (hA : A.IsP0Matrix)
    {x : ι → ℝ} (hx : x ≠ 0) : ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i := by
  by_contra hno
  push Not at hno
  let s : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let y : s → ℝ := fun j ↦ x j.val
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hy : y ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    intro h0
    exact (Finset.mem_filter.mp hi).2 (congrFun h0 ⟨i, hi⟩)
  have hBy : ∀ j : s, (B *ᵥ y) j = (A *ᵥ x) j.val := fun j ↦ by
    simp only [mulVec, dotProduct, B, y, submatrix_apply]
    rw [Finset.sum_coe_sort s (fun k ↦ A j.val k * x k)]
    exact Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by
      have hxk : x k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      simp [hxk]
  let d : s → ℝ := fun j ↦ -(B *ᵥ y) j / y j
  have hd : ∀ j : s, 0 < d j := fun j ↦ by
    have hyj : y j ≠ 0 := (Finset.mem_filter.mp j.property).2
    have hlt : y j * (B *ᵥ y) j < 0 := by rw [hBy j]; exact hno j.val hyj
    have hd_eq : d j = -(y j * (B *ᵥ y) j) / (y j * y j) := by simp only [d]; field_simp [hyj]
    rw [hd_eq]
    exact div_pos (neg_pos.mpr hlt) (mul_self_pos.mpr hyj)
  have hmul_zero : (B + diagonal d) *ᵥ y = 0 := by
    ext j
    have hyj : y j ≠ 0 := (Finset.mem_filter.mp j.property).2
    simp only [add_mulVec, mulVec_diagonal, Pi.add_apply, Pi.zero_apply, d]
    rw [div_mul_cancel₀ _ hyj, add_neg_cancel]
  have hBadd : (B + diagonal d).IsPMatrix :=
    (hA.submatrix_injective Subtype.val_injective).add_diagonal_isPMatrix hd
  exact hy (hBadd.mulVec_injective (by simpa using hmul_zero))

/-- **Fiedler–Pták weak sign-reversal theorem (converse direction)**: if every nonzero vector
`x : ι → ℝ` has a coordinate `i` with `x i ≠ 0` and `0 ≤ x i * (A *ᵥ x) i`, then `A` is a
P₀-matrix. -/
theorem isP0Matrix_of_forall_exists_ne_zero_and_mul_mulVec_nonneg {A : Matrix ι ι ℝ}
    (hfp : ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i) :
    A.IsP0Matrix := by
  rw [isP0Matrix_iff_forall_add_smul_one_isPMatrix]
  intro ε hε
  refine isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_
  obtain ⟨i, hxi, hi⟩ := hfp x hx
  refine ⟨i, ?_⟩
  have hcoord : ((A + ε • (1 : Matrix ι ι ℝ)) *ᵥ x) i = (A *ᵥ x) i + ε * x i := by
    simp [add_mulVec, smul_mulVec, one_mulVec]
  rw [hcoord, mul_add]
  have hsq : 0 < x i * (ε * x i) := by
    rw [show x i * (ε * x i) = ε * (x i * x i) by ring]
    exact mul_pos hε (mul_self_pos.mpr hxi)
  linarith

/-- **Fiedler–Pták weak sign-reversal characterization**: a finite real square matrix
`A : Matrix ι ι ℝ` is a P₀-matrix if and only if every nonzero vector `x : ι → ℝ` admits an index
`i` with `x i ≠ 0` and `0 ≤ x i * (A *ᵥ x) i`. -/
theorem isP0Matrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg {A : Matrix ι ι ℝ} :
    A.IsP0Matrix ↔ ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i :=
  ⟨fun hA _ hx ↦ hA.exists_ne_zero_and_mul_mulVec_nonneg hx,
    isP0Matrix_of_forall_exists_ne_zero_and_mul_mulVec_nonneg⟩

end RealFiedlerPtak

/-! ### 3. M-matrix characterizations and singular block-irreducible M-matrices -/

section MMatrixBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every real M-matrix is a P₀-matrix. -/
theorem IsMMatrix.isP0Matrix {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) : A.IsP0Matrix :=
  fun s ↦ hA.principalMinor_nonneg s

/-- **P₀-matrix characterization of M-matrices**: a real square matrix is an M-matrix if and only
if it is both a Z-matrix and a P₀-matrix. -/
theorem isMMatrix_iff_isZMatrix_and_isP0Matrix {A : Matrix ι ι ℝ} :
    A.IsMMatrix ↔ A.IsZMatrix ∧ A.IsP0Matrix := by
  constructor
  · exact fun hA ↦ ⟨hA.isZMatrix, hA.isP0Matrix⟩
  · rintro ⟨hZ, hP0⟩
    rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨hZ, fun ε hε ↦ isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨?_,
      isP0Matrix_iff_forall_add_smul_one_isPMatrix.mp hP0 ε hε⟩⟩
    have hdiag : A + ε • (1 : Matrix ι ι ℝ) = A + diagonal (fun _ ↦ ε) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    exact hZ.add (isZMatrix_diagonal _)

/-- A real Z-matrix is an M-matrix if and only if all of its principal minors are nonnegative. -/
theorem IsZMatrix.isMMatrix_iff_forall_principalMinor_nonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) :
    A.IsMMatrix ↔ ∀ s : Finset ι, 0 ≤ A.principalMinor s := by
  rw [isMMatrix_iff_isZMatrix_and_isP0Matrix, isP0Matrix_iff, and_iff_right hZ]

/-- A real Z-matrix is an M-matrix if and only if it satisfies the Fiedler–Pták weak sign-reversal
condition. -/
theorem IsZMatrix.isMMatrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) :
    A.IsMMatrix ↔ ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i := by
  rw [isMMatrix_iff_isZMatrix_and_isP0Matrix,
    isP0Matrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg, and_iff_right hZ]

/-- Every singular block-irreducible real M-matrix admits a strictly positive nullvector `d > 0`
with `A *ᵥ d = 0`. -/
theorem IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hirr : A.IsBlockIrreducible) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ A *ᵥ d = 0 := by
  have _ : Nonempty ι := hirr.nonempty
  obtain ⟨i₀⟩ := hirr.nonempty
  have hZ : A.IsZMatrix := hSing.isZMatrix
  let α : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : ι, A i i < α := fun i ↦ by
    have hle : A i i ≤ ∑ j : ι, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
  have hNirr : N.IsIrreducible := hirr.isIrreducible_smul_one_sub hZ hα_gt
  have hN : N.IsEntrywiseNonneg := fun i j ↦ hNirr.nonneg i j
  obtain ⟨ρ, hρ_pos, d, hd_pos, hNd⟩ := hNirr.exists_mulVec_eq_smul
  have hρeq : perronRoot N = ρ := perronRoot_eq_of_isIrreducible_mulVec hNirr hρ_pos.le hd_pos hNd
  have hAd : A *ᵥ d = (α - ρ) • d := by
    have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
    rw [hAN, sub_mulVec, smul_mulVec, one_mulVec, hNd, sub_smul]
  have hd_ne : d ≠ 0 := Function.ne_iff.mpr ⟨i₀, (hd_pos i₀).ne'⟩
  obtain ⟨i, hdi_ne, hi⟩ :=
    hSing.isMMatrix.isP0Matrix.exists_ne_zero_and_mul_mulVec_nonneg hd_ne
  rw [hAd, Pi.smul_apply, smul_eq_mul] at hi
  have hρ_le : ρ ≤ α := by
    by_contra hgt
    push Not at hgt
    have hneg : d i * ((α - ρ) * d i) < 0 := by
      rw [show d i * ((α - ρ) * d i) = (α - ρ) * (d i * d i) by ring]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hgt) (mul_self_pos.mpr hdi_ne)
    linarith
  have hα_le : α ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have hns : A.IsNonsingularMMatrix :=
      isNonsingularMMatrix_iff.mpr ⟨α, N, hα_pos.le, hN, hρeq ▸ hlt, by simp [N]⟩
    exact hns.det_ne_zero hSing.det_eq_zero
  have hρα : ρ = α := le_antisymm hρ_le hα_le
  refine ⟨d, hd_pos, ?_⟩
  rw [hAd, hρα, sub_self, zero_smul]

/-- Every singular block-irreducible real M-matrix is an almost non-singular M-matrix. -/
theorem IsSingularMMatrix.isAlmostNonsingularMMatrix_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hirr : A.IsBlockIrreducible) :
    A.IsAlmostNonsingularMMatrix :=
  (hSing.isZMatrix.isAlmostNonsingularMMatrix_and_det_eq_zero_iff.mpr
    ⟨hirr, hSing.exists_pos_mulVec_eq_zero_of_isBlockIrreducible hirr⟩).1

end MMatrixBridges

/-! ### 4. Concrete `Fin 2` separation witnesses -/

section Witnesses

private lemma fin_two_proper_nonempty_eq {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Non-vacuity and separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: the skew-symmetric matrix
`Matrix.of ![![0, 1], ![-1, 0]]` is a P₀-matrix that is neither a P-matrix nor a Z-matrix. -/
theorem exists_isP0Matrix_not_isPMatrix_not_isZMatrix_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsP0Matrix ∧ ¬ A.IsPMatrix ∧ ¬ A.IsZMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
  have hP0 : A.IsP0Matrix := by
    rw [isP0Matrix_iff]
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · by_cases hsu : s = Finset.univ
      · subst hsu; rw [principalMinor_univ, det_fin_two]; norm_num [A]
      · rcases fin_two_proper_nonempty_eq hs hsu with rfl | rfl <;>
          simp [principalMinor_singleton, A]
  have hnotP : ¬ A.IsPMatrix := fun hP ↦ by
    have h0 := hP.diag_pos 0
    norm_num [A] at h0
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (by decide : (0 : Fin 2) ≠ 1)
    norm_num [A] at h01
  exact ⟨A, hP0, hnotP, hnotZ⟩

/-- Sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: `Matrix.of ![![0, 1], ![1, 0]]` has
nonnegative diagonal entries yet fails `Matrix.IsP0Matrix`. -/
theorem exists_not_isP0Matrix_diag_nonneg_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, (∀ i, 0 ≤ B i i) ∧ ¬ B.IsP0Matrix := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hdiag : ∀ i : Fin 2, 0 ≤ B i i := fun i ↦ by fin_cases i <;> norm_num [B]
  have hdet : B.det = -1 := by rw [det_fin_two]; norm_num [B]
  exact ⟨B, hdiag, fun hP0 ↦ by linarith [hP0.det_nonneg]⟩

end Witnesses

end Matrix
