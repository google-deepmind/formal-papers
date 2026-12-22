module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Matrix Polyhedra, Vectorization, and Robust Linear Programming Duality

This module develops foundational tools for polyhedral uncertainty sets, matrix vectorization,
block-diagonal horizon stacking, and Ben-Tal–El Ghaoui–Nemirovski robust linear programming strong
duality:

1. **Matrix polyhedra and affine images**: half-space polyhedra `Matrix.matrixPolyhedron G g`
   (`{s | G *ᵥ s ≤ g}`), their bridge to `TauCeti.polyhedron`, affine matrix images
   `Matrix.affineMatrixPolyhedron G g Y y`, convexity, and topological closedness.
2. **Row-major and column-major vectorization with Kronecker disturbance matrices**:
   `Matrix.vecRow`, `Matrix.unvecRow`, `Matrix.vecRowLinearEquiv`, `Matrix.vecCol`,
   `Matrix.unvecCol`, `Matrix.vecColLinearEquiv`, `Matrix.disturbanceRowMatrix`,
   `Matrix.disturbanceColMatrix`, exact identities `disturbanceRowMatrix s *ᵥ vecRow Y = Y *ᵥ s`
   and `disturbanceColMatrix s *ᵥ vecCol Y = Y *ᵥ s`, submatrix-swap conversion, subsingleton
   coincidence, and `Fin 2` separation counterexamples showing `disturbanceRowMatrix s *ᵥ vecCol Y`
   fails `= Y *ᵥ s`.
3. **Horizon vector stacking and block-diagonal repetition**: `Matrix.stackVec`,
   `Matrix.stackVecLinearEquiv`, `Matrix.stackRepeat`, `Matrix.blockDiagMatrixSeq`,
   `Matrix.blockDiagRepeat`, and product-polyhedron equivalence
   `Matrix.stackVec_mem_matrixPolyhedron_iff`.
4. **Robust linear programming strong duality**: weak sufficiency over ordered commutative rings
   and strong scalar, affine-objective, matrix-valued, and polyhedral-precursor
   (Borrelli–Bemporad–Morari) robust LP duality over linearly ordered fields via
   `Matrix.farkas_affine`, plus empty-polyhedron sharpness and `Fin 2 → ℚ` witnesses.

## Main declarations

- `Matrix.matrixPolyhedron`, `Matrix.matrixPolyhedron_eq_tauCeti_polyhedron`,
  `Matrix.affineMatrixPolyhedron`, `Matrix.convex_matrixPolyhedron`,
  `Matrix.convex_affineMatrixPolyhedron`, `Matrix.isClosed_matrixPolyhedron`.
- `Matrix.vecRow`, `Matrix.unvecRow`, `Matrix.vecRowLinearEquiv`, `Matrix.vecCol`,
  `Matrix.unvecCol`, `Matrix.vecColLinearEquiv`, `Matrix.disturbanceRowMatrix`,
  `Matrix.disturbanceColMatrix`, `Matrix.disturbanceRowMatrix_mulVec_vecRow`,
  `Matrix.disturbanceColMatrix_mulVec_vecCol`, `Matrix.disturbanceColMatrix_submatrix_swap`,
  `Matrix.exists_vecRow_ne_vecCol_fin_two`,
  `Matrix.exists_disturbanceRowMatrix_mulVec_vecCol_ne_mulVec`.
- `Matrix.stackVec`, `Matrix.stackVecLinearEquiv`, `Matrix.stackRepeat`,
  `Matrix.blockDiagMatrixSeq`, `Matrix.blockDiagRepeat`,
  `Matrix.stackVec_mem_matrixPolyhedron_iff`, `Matrix.matrixPolyhedron_blockDiagRepeat_nonempty`.
- `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg`,
  `Matrix.forall_mem_matrixPolyhedron_mulVec_add_le_of_exists_nonneg`,
  `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff`,
  `Matrix.forall_mem_matrixPolyhedron_dotProduct_mulVec_add_le_iff`,
  `Matrix.forall_mem_matrixPolyhedron_mulVec_add_le_iff`,
  `Matrix.forall_mem_matrixPolyhedron_add_mulVec_mem_matrixPolyhedron_iff`,
  `Matrix.exists_forall_mem_matrixPolyhedron_not_exists_dual_of_empty`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Matrix polyhedra and affine images -/

section MatrixPolyhedron

/-- The half-space matrix polyhedron $\{s \mid G s \le g\}$ defined by a matrix
`G : Matrix l n_s R` and right-hand side `g : l → R`. -/
def matrixPolyhedron {l n_s R : Type*} [Semiring R] [LE R] [Fintype n_s]
    (G : Matrix l n_s R) (g : l → R) : Set (n_s → R) :=
  {s | G *ᵥ s ≤ g}

/-- Definitional equality for `Matrix.matrixPolyhedron`. -/
lemma matrixPolyhedron_def {l n_s R : Type*} [Semiring R] [LE R] [Fintype n_s]
    (G : Matrix l n_s R) (g : l → R) :
    matrixPolyhedron G g = {s | G *ᵥ s ≤ g} :=
  rfl

/-- Membership in `Matrix.matrixPolyhedron G g` holds if and only if `G *ᵥ s ≤ g`. -/
@[simp, grind =]
lemma mem_matrixPolyhedron_iff {l n_s R : Type*} [Semiring R] [LE R] [Fintype n_s]
    {G : Matrix l n_s R} {g : l → R} {s : n_s → R} :
    s ∈ matrixPolyhedron G g ↔ G *ᵥ s ≤ g :=
  Iff.rfl

/-- The affine image $\{Y s + y \mid G s \le g\}$ of a matrix polyhedron
`Matrix.matrixPolyhedron G g` under the affine map `s ↦ Y *ᵥ s + y`. -/
def affineMatrixPolyhedron {l n_s n_w R : Type*} [Semiring R] [LE R] [Fintype n_s]
    (G : Matrix l n_s R) (g : l → R) (Y : Matrix n_w n_s R) (y : n_w → R) : Set (n_w → R) :=
  (fun s ↦ Y *ᵥ s + y) '' matrixPolyhedron G g

/-- Definitional equality for `Matrix.affineMatrixPolyhedron`. -/
lemma affineMatrixPolyhedron_def {l n_s n_w R : Type*} [Semiring R] [LE R] [Fintype n_s]
    (G : Matrix l n_s R) (g : l → R) (Y : Matrix n_w n_s R) (y : n_w → R) :
    affineMatrixPolyhedron G g Y y = (fun s ↦ Y *ᵥ s + y) '' matrixPolyhedron G g :=
  rfl

/-- Membership in `Matrix.affineMatrixPolyhedron G g Y y` holds if and only if `w = Y *ᵥ s + y`
for some `s ∈ matrixPolyhedron G g`. -/
@[simp, grind =]
lemma mem_affineMatrixPolyhedron_iff {l n_s n_w R : Type*} [Semiring R] [LE R] [Fintype n_s]
    {G : Matrix l n_s R} {g : l → R} {Y : Matrix n_w n_s R} {y : n_w → R} {w : n_w → R} :
    w ∈ affineMatrixPolyhedron G g Y y ↔ ∃ s ∈ matrixPolyhedron G g, Y *ᵥ s + y = w :=
  Iff.rfl

/-- The origin `0` belongs to `matrixPolyhedron G g` if and only if `0 ≤ g`. -/
@[grind =]
lemma zero_mem_matrixPolyhedron_iff {l n_s R : Type*} [Semiring R] [LE R] [Fintype n_s]
    {G : Matrix l n_s R} {g : l → R} :
    (0 : n_s → R) ∈ matrixPolyhedron G g ↔ 0 ≤ g := by
  simp [mem_matrixPolyhedron_iff]

/-- If `0 ∈ matrixPolyhedron G g`, then the translation center `y` belongs to
`affineMatrixPolyhedron G g Y y`. -/
lemma self_mem_affineMatrixPolyhedron_of_zero_mem {l n_s n_w R : Type*} [Semiring R] [LE R]
    [Fintype n_s] {G : Matrix l n_s R} {g : l → R} (Y : Matrix n_w n_s R) (y : n_w → R)
    (h0 : (0 : n_s → R) ∈ matrixPolyhedron G g) :
    y ∈ affineMatrixPolyhedron G g Y y :=
  ⟨0, h0, by simp⟩

/-- An affine image `affineMatrixPolyhedron G g Y y` is nonempty if and only if the underlying
polyhedron `matrixPolyhedron G g` is nonempty. -/
@[simp]
lemma affineMatrixPolyhedron_nonempty_iff {l n_s n_w R : Type*} [Semiring R] [LE R] [Fintype n_s]
    {G : Matrix l n_s R} {g : l → R} {Y : Matrix n_w n_s R} {y : n_w → R} :
    (affineMatrixPolyhedron G g Y y).Nonempty ↔ (matrixPolyhedron G g).Nonempty :=
  Set.image_nonempty

/-- Over a linearly ordered field `K` with ordered addition, `matrixPolyhedron G g` coincides with
`TauCeti.polyhedron` for the negated row functionals and negated right-hand side. -/
theorem matrixPolyhedron_eq_tauCeti_polyhedron {l n_s K : Type*} [Field K] [LinearOrder K]
    [IsOrderedAddMonoid K] [Fintype n_s] (G : Matrix l n_s K) (g : l → K) :
    matrixPolyhedron G g =
      TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ G.mulVecLin)) (-g) := by
  ext s
  simp [TauCeti.mem_polyhedron, Pi.le_def]

/-- Over a linearly ordered strict-ordered field `K`, every matrix polyhedron `matrixPolyhedron G g`
is convex. -/
theorem convex_matrixPolyhedron {l n_s K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype n_s] (G : Matrix l n_s K) (g : l → K) :
    Convex K (matrixPolyhedron G g) := by
  rw [matrixPolyhedron_eq_tauCeti_polyhedron]
  exact TauCeti.convex_polyhedron

/-- Over a linearly ordered strict-ordered field `K`, every affine image
`affineMatrixPolyhedron G g Y y` of a matrix polyhedron is convex. -/
theorem convex_affineMatrixPolyhedron {l n_s n_w K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype n_s]
    (G : Matrix l n_s K) (g : l → K) (Y : Matrix n_w n_s K) (y : n_w → K) :
    Convex K (affineMatrixPolyhedron G g Y y) := by
  let f : (n_s → K) →ᵃ[K] (n_w → K) := Y.mulVecLin.toAffineMap + AffineMap.const K (n_s → K) y
  have hf : (fun s : n_s → K ↦ Y *ᵥ s + y) = f := by
    ext s i
    simp [f]
  rw [affineMatrixPolyhedron_def, hf]
  exact (convex_matrixPolyhedron G g).affine_image f

/-- Over a topological semiring with an order-closed preorder, every matrix polyhedron
`matrixPolyhedron G g` is closed in the product topology on `n_s → R`. -/
theorem isClosed_matrixPolyhedron {l n_s R : Type*} [Semiring R] [Preorder R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [OrderClosedTopology R] [Fintype n_s]
    (G : Matrix l n_s R) (g : l → R) :
    IsClosed (matrixPolyhedron G g) := by
  have heq : matrixPolyhedron G g = ⋂ i : l, {s : n_s → R | (G *ᵥ s) i ≤ g i} := by
    ext s
    simp [Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun s : n_s → R ↦ (G *ᵥ s) i) := by
    change Continuous fun s : n_s → R ↦ ∑ j : n_s, G i j * s j
    fun_prop
  exact isClosed_le hcont continuous_const

end MatrixPolyhedron

/-! ### 2. Row-major and column-major vectorization and Kronecker disturbance matrices -/

section Vectorization

/-- Row-major vectorization of a matrix `Y : Matrix n_w n_s R`, indexed by `n_w × n_s`. -/
def vecRow {n_w n_s R : Type*} (Y : Matrix n_w n_s R) : n_w × n_s → R :=
  fun p ↦ Y p.1 p.2

/-- Definitional equality for `Matrix.vecRow`. -/
lemma vecRow_def {n_w n_s R : Type*} (Y : Matrix n_w n_s R) :
    vecRow Y = fun p ↦ Y p.1 p.2 :=
  rfl

/-- Evaluation of `Matrix.vecRow` at a row-column index pair `p`. -/
@[simp, grind =]
lemma vecRow_apply {n_w n_s R : Type*} (Y : Matrix n_w n_s R) (p : n_w × n_s) :
    vecRow Y p = Y p.1 p.2 :=
  rfl

/-- Inverse of `Matrix.vecRow`, reshaping a vector indexed by `n_w × n_s` into a matrix. -/
def unvecRow {n_w n_s R : Type*} (v : n_w × n_s → R) : Matrix n_w n_s R :=
  Matrix.of fun i j ↦ v (i, j)

/-- Definitional equality for `Matrix.unvecRow`. -/
lemma unvecRow_def {n_w n_s R : Type*} (v : n_w × n_s → R) :
    unvecRow v = Matrix.of fun i j ↦ v (i, j) :=
  rfl

/-- Entry evaluation of `Matrix.unvecRow`. -/
@[simp, grind =]
lemma unvecRow_apply {n_w n_s R : Type*} (v : n_w × n_s → R) (i : n_w) (j : n_s) :
    unvecRow v i j = v (i, j) :=
  rfl

/-- Column-major vectorization of a matrix `Y : Matrix n_w n_s R`, indexed by `n_s × n_w`. -/
def vecCol {n_w n_s R : Type*} (Y : Matrix n_w n_s R) : n_s × n_w → R :=
  fun p ↦ Y p.2 p.1

/-- Definitional equality for `Matrix.vecCol`. -/
lemma vecCol_def {n_w n_s R : Type*} (Y : Matrix n_w n_s R) :
    vecCol Y = fun p ↦ Y p.2 p.1 :=
  rfl

/-- Evaluation of `Matrix.vecCol` at a column-row index pair `p`. -/
@[simp, grind =]
lemma vecCol_apply {n_w n_s R : Type*} (Y : Matrix n_w n_s R) (p : n_s × n_w) :
    vecCol Y p = Y p.2 p.1 :=
  rfl

/-- `Matrix.vecCol` agrees definitionally with Mathlib's column-stacking `Matrix.vec`. -/
lemma vecCol_eq_vec {n_w n_s R : Type*} (Y : Matrix n_w n_s R) :
    vecCol Y = Y.vec :=
  rfl

/-- Inverse of `Matrix.vecCol`, reshaping a vector indexed by `n_s × n_w` into a matrix. -/
def unvecCol {n_w n_s R : Type*} (v : n_s × n_w → R) : Matrix n_w n_s R :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional equality for `Matrix.unvecCol`. -/
lemma unvecCol_def {n_w n_s R : Type*} (v : n_s × n_w → R) :
    unvecCol v = Matrix.of fun i j ↦ v (j, i) :=
  rfl

/-- Entry evaluation of `Matrix.unvecCol`. -/
@[simp, grind =]
lemma unvecCol_apply {n_w n_s R : Type*} (v : n_s × n_w → R) (i : n_w) (j : n_s) :
    unvecCol v i j = v (j, i) :=
  rfl

@[simp, grind =]
lemma vecRow_add {n_w n_s R : Type*} [Add R] (Y₁ Y₂ : Matrix n_w n_s R) :
    vecRow (Y₁ + Y₂) = vecRow Y₁ + vecRow Y₂ :=
  rfl

@[simp, grind =]
lemma vecRow_smul {n_w n_s α R : Type*} [SMul α R] (c : α) (Y : Matrix n_w n_s R) :
    vecRow (c • Y) = c • vecRow Y :=
  rfl

@[simp, grind =]
lemma vecCol_add {n_w n_s R : Type*} [Add R] (Y₁ Y₂ : Matrix n_w n_s R) :
    vecCol (Y₁ + Y₂) = vecCol Y₁ + vecCol Y₂ :=
  rfl

@[simp, grind =]
lemma vecCol_smul {n_w n_s α R : Type*} [SMul α R] (c : α) (Y : Matrix n_w n_s R) :
    vecCol (c • Y) = c • vecCol Y :=
  rfl

@[simp, grind =]
lemma unvecRow_vecRow {n_w n_s R : Type*} (Y : Matrix n_w n_s R) :
    unvecRow (vecRow Y) = Y :=
  rfl

@[simp, grind =]
lemma vecRow_unvecRow {n_w n_s R : Type*} (v : n_w × n_s → R) :
    vecRow (unvecRow v) = v :=
  rfl

@[simp, grind =]
lemma unvecCol_vecCol {n_w n_s R : Type*} (Y : Matrix n_w n_s R) :
    unvecCol (vecCol Y) = Y :=
  rfl

@[simp, grind =]
lemma vecCol_unvecCol {n_w n_s R : Type*} (v : n_s × n_w → R) :
    vecCol (unvecCol v) = v :=
  rfl

/-- Composing column-major vectorization with `Prod.swap` recovers row-major vectorization. -/
@[simp, grind =]
lemma vecCol_comp_swap {n_w n_s R : Type*} (Y : Matrix n_w n_s R) :
    vecCol Y ∘ Prod.swap = vecRow Y :=
  rfl

/-- Row-major matrix vectorization bundled as an `R`-linear equivalence
`Matrix n_w n_s R ≃ₗ[R] (n_w × n_s → R)` over any semiring `R`. -/
def vecRowLinearEquiv (n_w n_s R : Type*) [Semiring R] :
    Matrix n_w n_s R ≃ₗ[R] (n_w × n_s → R) where
  toFun := vecRow
  invFun := unvecRow
  map_add' := vecRow_add
  map_smul' := vecRow_smul
  left_inv := unvecRow_vecRow
  right_inv := vecRow_unvecRow

/-- Definitional equality for `Matrix.vecRowLinearEquiv`. -/
lemma vecRowLinearEquiv_def (n_w n_s R : Type*) [Semiring R] :
    vecRowLinearEquiv n_w n_s R =
      { toFun := vecRow, invFun := unvecRow,
        map_add' := vecRow_add, map_smul' := vecRow_smul,
        left_inv := unvecRow_vecRow, right_inv := vecRow_unvecRow } :=
  rfl

@[simp]
lemma vecRowLinearEquiv_apply {n_w n_s R : Type*} [Semiring R] (Y : Matrix n_w n_s R) :
    vecRowLinearEquiv n_w n_s R Y = vecRow Y :=
  rfl

@[simp]
lemma vecRowLinearEquiv_symm_apply {n_w n_s R : Type*} [Semiring R] (v : n_w × n_s → R) :
    (vecRowLinearEquiv n_w n_s R).symm v = unvecRow v :=
  rfl

/-- Column-major matrix vectorization bundled as an `R`-linear equivalence
`Matrix n_w n_s R ≃ₗ[R] (n_s × n_w → R)` over any semiring `R`. -/
def vecColLinearEquiv (n_w n_s R : Type*) [Semiring R] :
    Matrix n_w n_s R ≃ₗ[R] (n_s × n_w → R) where
  toFun := vecCol
  invFun := unvecCol
  map_add' := vecCol_add
  map_smul' := vecCol_smul
  left_inv := unvecCol_vecCol
  right_inv := vecCol_unvecCol

/-- Definitional equality for `Matrix.vecColLinearEquiv`. -/
lemma vecColLinearEquiv_def (n_w n_s R : Type*) [Semiring R] :
    vecColLinearEquiv n_w n_s R =
      { toFun := vecCol, invFun := unvecCol,
        map_add' := vecCol_add, map_smul' := vecCol_smul,
        left_inv := unvecCol_vecCol, right_inv := vecCol_unvecCol } :=
  rfl

@[simp]
lemma vecColLinearEquiv_apply {n_w n_s R : Type*} [Semiring R] (Y : Matrix n_w n_s R) :
    vecColLinearEquiv n_w n_s R Y = vecCol Y :=
  rfl

@[simp]
lemma vecColLinearEquiv_symm_apply {n_w n_s R : Type*} [Semiring R] (v : n_s × n_w → R) :
    (vecColLinearEquiv n_w n_s R).symm v = unvecCol v :=
  rfl

/-- Swapping the product columns of `A : Matrix m (n_s × n_w) R` converts multiplication on
`vecRow Y` into multiplication on `vecCol Y`. -/
lemma submatrix_swap_mulVec_vecRow {m n_w n_s R : Type*} [Semiring R] [Fintype n_w] [Fintype n_s]
    (A : Matrix m (n_s × n_w) R) (Y : Matrix n_w n_s R) :
    A.submatrix id Prod.swap *ᵥ vecRow Y = A *ᵥ vecCol Y := by
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, vecRow_apply, vecCol_apply]
  exact Fintype.sum_equiv (Equiv.prodComm n_w n_s) _ _ fun _ ↦ rfl

/-- Swapping the product columns of `A : Matrix m (n_w × n_s) R` converts multiplication on
`vecCol Y` into multiplication on `vecRow Y`. -/
lemma submatrix_swap_mulVec_vecCol {m n_w n_s R : Type*} [Semiring R] [Fintype n_w] [Fintype n_s]
    (A : Matrix m (n_w × n_s) R) (Y : Matrix n_w n_s R) :
    A.submatrix id Prod.swap *ᵥ vecCol Y = A *ᵥ vecRow Y := by
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, vecRow_apply, vecCol_apply]
  exact Fintype.sum_equiv (Equiv.prodComm n_s n_w) _ _ fun _ ↦ rfl

/-- The row-major Kronecker disturbance matrix $I_{n_w} \otimes s^\top = \mathrm{diag}(s^\top,
\dots, s^\top)$ of type `Matrix n_w (n_w × n_s) R`, satisfying
`disturbanceRowMatrix s *ᵥ vecRow Y = Y *ᵥ s`. -/
def disturbanceRowMatrix {n_w n_s R : Type*} [Zero R] [DecidableEq n_w] (s : n_s → R) :
    Matrix n_w (n_w × n_s) R :=
  Matrix.of fun i p ↦ if i = p.1 then s p.2 else 0

/-- Definitional equality for `Matrix.disturbanceRowMatrix`. -/
lemma disturbanceRowMatrix_def {n_w n_s R : Type*} [Zero R] [DecidableEq n_w] (s : n_s → R) :
    disturbanceRowMatrix (n_w := n_w) s = Matrix.of fun i p ↦ if i = p.1 then s p.2 else 0 :=
  rfl

/-- Entry evaluation of `Matrix.disturbanceRowMatrix`. -/
@[simp, grind =]
lemma disturbanceRowMatrix_apply {n_w n_s R : Type*} [Zero R] [DecidableEq n_w] (s : n_s → R)
    (i : n_w) (p : n_w × n_s) :
    disturbanceRowMatrix s i p = if i = p.1 then s p.2 else 0 :=
  rfl

/-- The column-major Kronecker disturbance matrix $s^\top \otimes I_{n_w}$ of type
`Matrix n_w (n_s × n_w) R`, satisfying `disturbanceColMatrix s *ᵥ vecCol Y = Y *ᵥ s`. -/
def disturbanceColMatrix {n_w n_s R : Type*} [Zero R] [DecidableEq n_w] (s : n_s → R) :
    Matrix n_w (n_s × n_w) R :=
  Matrix.of fun i p ↦ if i = p.2 then s p.1 else 0

/-- Definitional equality for `Matrix.disturbanceColMatrix`. -/
lemma disturbanceColMatrix_def {n_w n_s R : Type*} [Zero R] [DecidableEq n_w] (s : n_s → R) :
    disturbanceColMatrix (n_w := n_w) s = Matrix.of fun i p ↦ if i = p.2 then s p.1 else 0 :=
  rfl

/-- Entry evaluation of `Matrix.disturbanceColMatrix`. -/
@[simp, grind =]
lemma disturbanceColMatrix_apply {n_w n_s R : Type*} [Zero R] [DecidableEq n_w] (s : n_s → R)
    (i : n_w) (p : n_s × n_w) :
    disturbanceColMatrix s i p = if i = p.2 then s p.1 else 0 :=
  rfl

/-- Swapping the product columns of `disturbanceColMatrix s` recovers `disturbanceRowMatrix s`. -/
@[simp]
lemma disturbanceColMatrix_submatrix_swap {n_w n_s R : Type*} [Zero R] [DecidableEq n_w]
    (s : n_s → R) :
    (disturbanceColMatrix (n_w := n_w) s).submatrix id Prod.swap = disturbanceRowMatrix s := by
  ext i p
  simp

/-- Row-major Kronecker identity: `(I ⊗ sᵀ) *ᵥ vecRow Y = Y *ᵥ s` over any commutative semiring. -/
theorem disturbanceRowMatrix_mulVec_vecRow {n_w n_s R : Type*} [CommSemiring R] [DecidableEq n_w]
    [Fintype n_w] [Fintype n_s] (s : n_s → R) (Y : Matrix n_w n_s R) :
    disturbanceRowMatrix s *ᵥ vecRow Y = Y *ᵥ s := by
  ext i
  simp only [mulVec, dotProduct, disturbanceRowMatrix_apply, vecRow_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro i' _ hi'
    simp [Ne.symm hi']
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Column-major Kronecker identity: `(sᵀ ⊗ I) *ᵥ vecCol Y = Y *ᵥ s` over any commutative
semiring. -/
theorem disturbanceColMatrix_mulVec_vecCol {n_w n_s R : Type*} [CommSemiring R] [DecidableEq n_w]
    [Fintype n_w] [Fintype n_s] (s : n_s → R) (Y : Matrix n_w n_s R) :
    disturbanceColMatrix s *ᵥ vecCol Y = Y *ᵥ s := by
  rw [← submatrix_swap_mulVec_vecRow, disturbanceColMatrix_submatrix_swap,
    disturbanceRowMatrix_mulVec_vecRow]

/-- On square index types with at most one element, `vecRow` and `vecCol` coincide. -/
lemma vecRow_eq_vecCol_of_subsingleton {n R : Type*} [Subsingleton n] (Y : Matrix n n R) :
    vecRow Y = vecCol Y := by
  ext p
  simp [Subsingleton.elim p.1 p.2]

/-- On a square index type with at most one element, `disturbanceRowMatrix s` and
`disturbanceColMatrix s` coincide. -/
lemma disturbanceRowMatrix_eq_disturbanceColMatrix_of_subsingleton {n R : Type*} [Zero R]
    [DecidableEq n] [Subsingleton n] (s : n → R) :
    disturbanceRowMatrix (n_w := n) s = disturbanceColMatrix (n_w := n) s := by
  ext i p
  simp [Subsingleton.elim i p.1, Subsingleton.elim p.1 p.2]

/-- In dimension `2 × 2` over any nontrivial ring `R`, row-major and column-major vectorizations
differ: `vecRow Y ≠ vecCol Y` for an asymmetric matrix `Y`. -/
theorem exists_vecRow_ne_vecCol_fin_two {R : Type*} [Ring R] [Nontrivial R] :
    ∃ Y : Matrix (Fin 2) (Fin 2) R, vecRow Y ≠ vecCol Y := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : R) else 0, fun h ↦ ?_⟩
  have h01 := congrFun h (0, 1)
  simp at h01

/-- Concrete `ℚ` specialization of `Matrix.exists_vecRow_ne_vecCol_fin_two`. -/
theorem exists_vecRow_ne_vecCol_fin_two_rat :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℚ, vecRow Y ≠ vecCol Y :=
  exists_vecRow_ne_vecCol_fin_two

/-- In dimension `2 × 2` over any nontrivial ring `R`, pairing the row-block-diagonal disturbance
matrix `disturbanceRowMatrix s = diag(sᵀ, sᵀ)` with column-major `vecCol Y` does NOT equal
`Y *ᵥ s`. -/
theorem exists_disturbanceRowMatrix_mulVec_vecCol_ne_mulVec {R : Type*} [Ring R] [Nontrivial R] :
    ∃ (s : Fin 2 → R) (Y : Matrix (Fin 2) (Fin 2) R),
      disturbanceRowMatrix s *ᵥ vecCol Y ≠ Y *ᵥ s := by
  let s : Fin 2 → R := fun j ↦ if j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨s, Y, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp [s, Y, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h0

/-- Concrete `ℚ` specialization of
`Matrix.exists_disturbanceRowMatrix_mulVec_vecCol_ne_mulVec`. -/
theorem exists_disturbanceRowMatrix_mulVec_vecCol_ne_mulVec_rat :
    ∃ (s : Fin 2 → ℚ) (Y : Matrix (Fin 2) (Fin 2) ℚ),
      disturbanceRowMatrix s *ᵥ vecCol Y ≠ Y *ᵥ s :=
  exists_disturbanceRowMatrix_mulVec_vecCol_ne_mulVec

end Vectorization

/-! ### 3. Block-diagonal matrix repetition and horizon vector stacking -/

section BlockDiagStack

/-- Stack a family of vectors `x : κ → n → R` into a single vector indexed by `κ × n`. -/
def stackVec {κ n R : Type*} (x : κ → n → R) : κ × n → R :=
  fun p ↦ x p.1 p.2

/-- Definitional equality for `Matrix.stackVec`. -/
lemma stackVec_def {κ n R : Type*} (x : κ → n → R) :
    stackVec x = fun p ↦ x p.1 p.2 :=
  rfl

/-- Evaluation of `Matrix.stackVec` at an index pair `p`. -/
@[simp, grind =]
lemma stackVec_apply {κ n R : Type*} (x : κ → n → R) (p : κ × n) :
    stackVec x p = x p.1 p.2 :=
  rfl

@[simp, grind =]
lemma stackVec_add {κ n R : Type*} [Add R] (x y : κ → n → R) :
    stackVec (x + y) = stackVec x + stackVec y :=
  rfl

@[simp, grind =]
lemma stackVec_smul {κ n α R : Type*} [SMul α R] (c : α) (x : κ → n → R) :
    stackVec (c • x) = c • stackVec x :=
  rfl

/-- `Matrix.stackVec` is injective. -/
lemma stackVec_injective {κ n R : Type*} :
    Function.Injective (stackVec : (κ → n → R) → (κ × n → R)) := by
  intro x y h
  ext k i
  exact congrFun h (k, i)

/-- Horizon vector stacking bundled as an `R`-linear equivalence `(κ → n → R) ≃ₗ[R] (κ × n → R)`
over any semiring `R`. -/
def stackVecLinearEquiv (κ n R : Type*) [Semiring R] :
    (κ → n → R) ≃ₗ[R] (κ × n → R) where
  toFun := stackVec
  invFun v k i := v (k, i)
  map_add' := stackVec_add
  map_smul' := stackVec_smul
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality for `Matrix.stackVecLinearEquiv`. -/
lemma stackVecLinearEquiv_def (κ n R : Type*) [Semiring R] :
    stackVecLinearEquiv κ n R =
      { toFun := stackVec, invFun := fun v k i ↦ v (k, i),
        map_add' := stackVec_add, map_smul' := stackVec_smul,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :=
  rfl

@[simp]
lemma stackVecLinearEquiv_apply {κ n R : Type*} [Semiring R] (x : κ → n → R) :
    stackVecLinearEquiv κ n R x = stackVec x :=
  rfl

@[simp]
lemma stackVecLinearEquiv_symm_apply {κ n R : Type*} [Semiring R] (v : κ × n → R) (k : κ) (i : n) :
    (stackVecLinearEquiv κ n R).symm v k i = v (k, i) :=
  rfl

/-- Repeat a vector `g : l → R` identically across all blocks `κ`, yielding `κ × l → R`. -/
def stackRepeat (κ : Type*) {l R : Type*} (g : l → R) : κ × l → R :=
  fun p ↦ g p.2

/-- Definitional equality for `Matrix.stackRepeat`. -/
lemma stackRepeat_def (κ : Type*) {l R : Type*} (g : l → R) :
    stackRepeat κ g = fun p ↦ g p.2 :=
  rfl

/-- Evaluation of `Matrix.stackRepeat` at a block-coordinate pair `p`. -/
@[simp, grind =]
lemma stackRepeat_apply {κ l R : Type*} (g : l → R) (p : κ × l) :
    stackRepeat κ g p = g p.2 :=
  rfl

/-- Block-diagonal matrix assembled from a `κ`-indexed family of matrices `Y : κ → Matrix m n R`,
indexed by `(κ × m) × (κ × n)` to match `Matrix.stackVec`. -/
def blockDiagMatrixSeq {κ m n R : Type*} [Zero R] [DecidableEq κ] (Y : κ → Matrix m n R) :
    Matrix (κ × m) (κ × n) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Y p.1 p.2 q.2 else 0

/-- Definitional equality for `Matrix.blockDiagMatrixSeq`. -/
lemma blockDiagMatrixSeq_def {κ m n R : Type*} [Zero R] [DecidableEq κ] (Y : κ → Matrix m n R) :
    blockDiagMatrixSeq Y = Matrix.of fun p q ↦ if p.1 = q.1 then Y p.1 p.2 q.2 else 0 :=
  rfl

/-- Entry evaluation of `Matrix.blockDiagMatrixSeq`. -/
@[simp, grind =]
lemma blockDiagMatrixSeq_apply {κ m n R : Type*} [Zero R] [DecidableEq κ] (Y : κ → Matrix m n R)
    (p : κ × m) (q : κ × n) :
    blockDiagMatrixSeq Y p q = if p.1 = q.1 then Y p.1 p.2 q.2 else 0 :=
  rfl

@[simp, grind =]
lemma blockDiagMatrixSeq_add {κ m n R : Type*} [AddZeroClass R] [DecidableEq κ]
    (Y₁ Y₂ : κ → Matrix m n R) :
    blockDiagMatrixSeq (Y₁ + Y₂) = blockDiagMatrixSeq Y₁ + blockDiagMatrixSeq Y₂ := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [h]

@[simp, grind =]
lemma blockDiagMatrixSeq_smul {κ m n α R : Type*} [Zero R] [SMulZeroClass α R] [DecidableEq κ]
    (c : α) (Y : κ → Matrix m n R) :
    blockDiagMatrixSeq (c • Y) = c • blockDiagMatrixSeq Y := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [h]

/-- `Matrix.blockDiagMatrixSeq` is injective. -/
lemma blockDiagMatrixSeq_injective {κ m n R : Type*} [Zero R] [DecidableEq κ] :
    Function.Injective (blockDiagMatrixSeq : (κ → Matrix m n R) → Matrix (κ × m) (κ × n) R) := by
  intro Y₁ Y₂ h
  ext k i j
  have hk := congrFun (congrFun h (k, i)) (k, j)
  simpa using hk

/-- Action of a block-diagonal sequence matrix on a stacked vector: blockwise matrix-vector
multiplication. -/
theorem blockDiagMatrixSeq_mulVec_stackVec {κ m n R : Type*} [Semiring R] [DecidableEq κ]
    [Fintype κ] [Fintype n] (Y : κ → Matrix m n R) (x : κ → n → R) :
    blockDiagMatrixSeq Y *ᵥ stackVec x = stackVec fun k ↦ Y k *ᵥ x k := by
  ext ⟨k, i⟩
  simp only [mulVec, dotProduct, blockDiagMatrixSeq_apply, stackVec_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [Ne.symm hk']
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Block-diagonal repetition of a single matrix `G : Matrix l n_s R` across all blocks `κ`. -/
def blockDiagRepeat {κ l n_s R : Type*} [Zero R] [DecidableEq κ] (G : Matrix l n_s R) :
    Matrix (κ × l) (κ × n_s) R :=
  blockDiagMatrixSeq (fun _ : κ ↦ G)

/-- Definitional equality for `Matrix.blockDiagRepeat`. -/
lemma blockDiagRepeat_def {κ l n_s R : Type*} [Zero R] [DecidableEq κ] (G : Matrix l n_s R) :
    blockDiagRepeat (κ := κ) G = blockDiagMatrixSeq (fun _ : κ ↦ G) :=
  rfl

/-- Entry evaluation of `Matrix.blockDiagRepeat`. -/
@[simp, grind =]
lemma blockDiagRepeat_apply {κ l n_s R : Type*} [Zero R] [DecidableEq κ] (G : Matrix l n_s R)
    (p : κ × l) (q : κ × n_s) :
    blockDiagRepeat (κ := κ) G p q = if p.1 = q.1 then G p.2 q.2 else 0 :=
  rfl

/-- Action of a repeated block-diagonal matrix on a stacked vector. -/
theorem blockDiagRepeat_mulVec_stackVec {κ l n_s R : Type*} [Semiring R] [DecidableEq κ]
    [Fintype κ] [Fintype n_s] (G : Matrix l n_s R) (s : κ → n_s → R) :
    blockDiagRepeat (κ := κ) G *ᵥ stackVec s = stackVec fun k ↦ G *ᵥ s k :=
  blockDiagMatrixSeq_mulVec_stackVec (fun _ ↦ G) s

/-- Product-polyhedron characterization: a stacked vector `stackVec s` belongs to
`matrixPolyhedron (blockDiagRepeat G) (stackRepeat κ g)` if and only if each block `s k` belongs
to `matrixPolyhedron G g`. -/
theorem stackVec_mem_matrixPolyhedron_iff {κ l n_s R : Type*} [Semiring R] [LE R] [DecidableEq κ]
    [Fintype κ] [Fintype n_s] {G : Matrix l n_s R} {g : l → R} {s : κ → n_s → R} :
    stackVec s ∈ matrixPolyhedron (blockDiagRepeat (κ := κ) G) (stackRepeat κ g) ↔
      ∀ k, s k ∈ matrixPolyhedron G g := by
  simp only [mem_matrixPolyhedron_iff, blockDiagRepeat_mulVec_stackVec, Pi.le_def, Prod.forall,
    stackVec_apply, stackRepeat_apply]

/-- If `matrixPolyhedron G g` is nonempty, then the repeated product polyhedron
`matrixPolyhedron (blockDiagRepeat G) (stackRepeat κ g)` is also nonempty. -/
theorem matrixPolyhedron_blockDiagRepeat_nonempty {κ l n_s R : Type*} [Semiring R] [LE R]
    [DecidableEq κ] [Fintype κ] [Fintype n_s] {G : Matrix l n_s R} {g : l → R}
    (hne : (matrixPolyhedron G g).Nonempty) :
    (matrixPolyhedron (blockDiagRepeat (κ := κ) G) (stackRepeat κ g)).Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hne
  exact ⟨stackVec (fun _ : κ ↦ s₀), stackVec_mem_matrixPolyhedron_iff.mpr fun _ ↦ hs₀⟩

end BlockDiagStack

/-! ### 4. Ben-Tal–El Ghaoui–Nemirovski robust linear programming duality -/

section RobustDuality

/-- Weak robust LP duality (scalar form) over any linearly ordered strict-ordered commutative ring:
existence of a nonnegative multiplier `μ : l → R` with `Gᵀ *ᵥ μ = a` and `μ ⬝ᵥ g ≤ β` implies
`a ⬝ᵥ s ≤ β` for every `s ∈ matrixPolyhedron G g`. -/
theorem forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg {l n_s R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype l] [Fintype n_s]
    {G : Matrix l n_s R} {g : l → R} {a : n_s → R} {β : R}
    (hdual : ∃ μ : l → R, 0 ≤ μ ∧ Gᵀ *ᵥ μ = a ∧ μ ⬝ᵥ g ≤ β) :
    ∀ s ∈ matrixPolyhedron G g, a ⬝ᵥ s ≤ β := by
  intro s hs
  rcases hdual with ⟨μ, hμ, rfl, hμg⟩
  have hpair : (Gᵀ *ᵥ μ) ⬝ᵥ s = μ ⬝ᵥ (G *ᵥ s) := by
    rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
  rw [hpair]
  refine le_trans ?_ hμg
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs i) (hμ i)

/-- Weak robust LP duality (matrix form) over any linearly ordered strict-ordered commutative ring:
existence of an entrywise nonnegative matrix `Λ : Matrix m l R` with `Λ * G = H` and
`Λ *ᵥ g + h ≤ d` implies `H *ᵥ s + h ≤ d` for every `s ∈ matrixPolyhedron G g`. -/
theorem forall_mem_matrixPolyhedron_mulVec_add_le_of_exists_nonneg {m l n_s R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype l] [Fintype n_s]
    {G : Matrix l n_s R} {g : l → R} {H : Matrix m n_s R} {h d : m → R}
    (hdual : ∃ Λ : Matrix m l R, (∀ i j, 0 ≤ Λ i j) ∧ Λ * G = H ∧ Λ *ᵥ g + h ≤ d) :
    ∀ s ∈ matrixPolyhedron G g, H *ᵥ s + h ≤ d := by
  intro s hs i
  rcases hdual with ⟨Λ, hΛ, rfl, hΛg⟩
  have hrow : ((Λ * G) *ᵥ s) i = Λ i ⬝ᵥ (G *ᵥ s) := by
    rw [← mulVec_mulVec]
    rfl
  have hle : Λ i ⬝ᵥ (G *ᵥ s) ≤ (Λ *ᵥ g) i :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hs j) (hΛ i j)
  have hdi : (Λ *ᵥ g) i + h i ≤ d i := hΛg i
  calc
    ((Λ * G) *ᵥ s + h) i = Λ i ⬝ᵥ (G *ᵥ s) + h i := by simp [hrow]
    _ ≤ (Λ *ᵥ g) i + h i := by gcongr
    _ ≤ d i := hdi

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Scalar robust linear programming strong duality (Ben-Tal–El Ghaoui–Nemirovski).** Over any
linearly ordered field `K`, assuming `matrixPolyhedron G g` is nonempty, `a ⬝ᵥ s ≤ β` holds for
all `s ∈ matrixPolyhedron G g` if and only if there exists `μ ≥ 0` with `Gᵀ *ᵥ μ = a` and
`μ ⬝ᵥ g ≤ β`. -/
theorem forall_mem_matrixPolyhedron_dotProduct_le_iff {l n_s : Type*} [Fintype l] [Fintype n_s]
    {G : Matrix l n_s K} {g : l → K} (hne : (matrixPolyhedron G g).Nonempty)
    (a : n_s → K) (β : K) :
    (∀ s ∈ matrixPolyhedron G g, a ⬝ᵥ s ≤ β) ↔
      ∃ μ : l → K, 0 ≤ μ ∧ Gᵀ *ᵥ μ = a ∧ μ ⬝ᵥ g ≤ β :=
  G.farkas_affine hne a β

/-- **Affine-objective robust linear programming strong duality.** Over any linearly ordered field
`K`, assuming `matrixPolyhedron G g` is nonempty, `c ⬝ᵥ (P *ᵥ s + p) ≤ τ` holds for all
`s ∈ matrixPolyhedron G g` if and only if there exists `μ ≥ 0` with `Gᵀ *ᵥ μ = Pᵀ *ᵥ c` and
`c ⬝ᵥ p + μ ⬝ᵥ g ≤ τ`. -/
theorem forall_mem_matrixPolyhedron_dotProduct_mulVec_add_le_iff {l n_s n_y : Type*}
    [Fintype l] [Fintype n_s] [Fintype n_y]
    {G : Matrix l n_s K} {g : l → K} (hne : (matrixPolyhedron G g).Nonempty)
    (c : n_y → K) (P : Matrix n_y n_s K) (p : n_y → K) (τ : K) :
    (∀ s ∈ matrixPolyhedron G g, c ⬝ᵥ (P *ᵥ s + p) ≤ τ) ↔
      ∃ μ : l → K, 0 ≤ μ ∧ Gᵀ *ᵥ μ = Pᵀ *ᵥ c ∧ c ⬝ᵥ p + μ ⬝ᵥ g ≤ τ := by
  have hrewrite :
      (∀ s ∈ matrixPolyhedron G g, c ⬝ᵥ (P *ᵥ s + p) ≤ τ) ↔
        ∀ s ∈ matrixPolyhedron G g, (Pᵀ *ᵥ c) ⬝ᵥ s ≤ τ - c ⬝ᵥ p := by
    refine forall₂_congr fun s _ ↦ ?_
    have hdot : c ⬝ᵥ (P *ᵥ s + p) = (Pᵀ *ᵥ c) ⬝ᵥ s + c ⬝ᵥ p := by
      rw [dotProduct_add, dotProduct_mulVec, mulVec_transpose]
    rw [hdot, le_sub_iff_add_le]
  rw [hrewrite, forall_mem_matrixPolyhedron_dotProduct_le_iff hne (Pᵀ *ᵥ c) (τ - c ⬝ᵥ p)]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [le_sub_iff_add_le, add_comm]

/-- **Matrix-valued robust linear programming strong duality (Ben-Tal–El Ghaoui–Nemirovski).**
Over any linearly ordered field `K`, assuming `matrixPolyhedron G g` is nonempty, the robust
vector inequality `H *ᵥ s + h ≤ d` holds for all `s ∈ matrixPolyhedron G g` if and only if there
exists an entrywise nonnegative dual matrix `Λ : Matrix m l K` satisfying `Λ * G = H` and
`Λ *ᵥ g + h ≤ d`. Note that the row index type `m` need not be finite. -/
theorem forall_mem_matrixPolyhedron_mulVec_add_le_iff {m l n_s : Type*} [Fintype l] [Fintype n_s]
    {G : Matrix l n_s K} {g : l → K} (hne : (matrixPolyhedron G g).Nonempty)
    (H : Matrix m n_s K) (h d : m → K) :
    (∀ s ∈ matrixPolyhedron G g, H *ᵥ s + h ≤ d) ↔
      ∃ Λ : Matrix m l K, (∀ i j, 0 ≤ Λ i j) ∧ Λ * G = H ∧ Λ *ᵥ g + h ≤ d := by
  constructor
  · intro hrob
    have hrow (i : m) : ∃ μ : l → K, 0 ≤ μ ∧ Gᵀ *ᵥ μ = H i ∧ μ ⬝ᵥ g ≤ d i - h i := by
      rw [← forall_mem_matrixPolyhedron_dotProduct_le_iff hne (H i) (d i - h i)]
      intro s hs
      have hi : (H *ᵥ s) i + h i ≤ d i := hrob s hs i
      exact le_sub_iff_add_le.mpr hi
    choose Λ hΛ_nonneg hΛG hΛg using hrow
    refine ⟨Matrix.of Λ, fun i j ↦ hΛ_nonneg i j, ?_, fun i ↦ ?_⟩
    · ext i j
      have hij := congrFun (hΛG i) j
      simpa [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, mul_comm] using hij
    · exact le_sub_iff_add_le.mp (hΛg i)
  · exact forall_mem_matrixPolyhedron_mulVec_add_le_of_exists_nonneg

/-- **Polyhedral robust precursor characterization (Borrelli–Bemporad–Morari).** Over any linearly
ordered field `K`, assuming `matrixPolyhedron G g` is nonempty, the affine disturbance inclusion
`z_nom + E_z *ᵥ s ∈ matrixPolyhedron F_z f_z` holds for all `s ∈ matrixPolyhedron G g` if and
only if there exists an entrywise nonnegative dual matrix `Λ : Matrix n_t l K` satisfying
`Λ * G = F_z * E_z` and `F_z *ᵥ z_nom + Λ *ᵥ g ≤ f_z`. -/
theorem forall_mem_matrixPolyhedron_add_mulVec_mem_matrixPolyhedron_iff {n_t n_z l n_s : Type*}
    [Fintype n_z] [Fintype l] [Fintype n_s]
    {G : Matrix l n_s K} {g : l → K} (hne : (matrixPolyhedron G g).Nonempty)
    (F_z : Matrix n_t n_z K) (f_z : n_t → K) (z_nom : n_z → K) (E_z : Matrix n_z n_s K) :
    (∀ s ∈ matrixPolyhedron G g, z_nom + E_z *ᵥ s ∈ matrixPolyhedron F_z f_z) ↔
      ∃ Λ : Matrix n_t l K, (∀ i j, 0 ≤ Λ i j) ∧ Λ * G = F_z * E_z ∧
        F_z *ᵥ z_nom + Λ *ᵥ g ≤ f_z := by
  have hrewrite :
      (∀ s ∈ matrixPolyhedron G g, z_nom + E_z *ᵥ s ∈ matrixPolyhedron F_z f_z) ↔
        ∀ s ∈ matrixPolyhedron G g, (F_z * E_z) *ᵥ s + F_z *ᵥ z_nom ≤ f_z := by
    refine forall₂_congr fun s _ ↦ ?_
    simp only [mem_matrixPolyhedron_iff, mulVec_add, mulVec_mulVec, add_comm]
  rw [hrewrite, forall_mem_matrixPolyhedron_mulVec_add_le_iff hne (F_z * E_z) (F_z *ᵥ z_nom) f_z]
  refine exists_congr fun Λ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [add_comm]

end RobustDuality

/-! ### 5. Sharpness counterexamples and nontrivial `Fin 2 → ℚ` witnesses -/

section Witnesses

/-- **Sharpness of nonemptiness in robust LP strong duality.** On `Fin 2 → ℚ`, when
`matrixPolyhedron G g = ∅`, the universal bound `a ⬝ᵥ s ≤ β` holds vacuously for every
`s ∈ matrixPolyhedron G g`, yet no nonnegative dual multiplier `μ` satisfies `Gᵀ *ᵥ μ = a` and
`μ ⬝ᵥ g ≤ β`. -/
theorem exists_forall_mem_matrixPolyhedron_not_exists_dual_of_empty :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℚ) (g : Fin 2 → ℚ) (a : Fin 2 → ℚ) (β : ℚ),
      matrixPolyhedron G g = ∅ ∧
      (∀ s ∈ matrixPolyhedron G g, a ⬝ᵥ s ≤ β) ∧
      ¬ ∃ μ : Fin 2 → ℚ, 0 ≤ μ ∧ Gᵀ *ᵥ μ = a ∧ μ ⬝ᵥ g ≤ β := by
  let G : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let g : Fin 2 → ℚ := fun i ↦ if i = 0 then 0 else -1
  let a : Fin 2 → ℚ := fun j ↦ if j = 1 then 1 else 0
  refine ⟨G, g, a, 0, ?_, ?_, ?_⟩
  · ext s
    simp only [Set.mem_empty_iff_false, iff_false, mem_matrixPolyhedron_iff]
    intro hs
    have h0 := hs 0
    have h1 := hs 1
    simp [G, g, mulVec, dotProduct] at h0 h1
    linarith
  · intro s hs
    have h0 := hs 0
    have h1 := hs 1
    simp [G, g, mulVec, dotProduct] at h0 h1
    linarith
  · rintro ⟨μ, _, hGμ, _⟩
    have h1 := congrFun hGμ 1
    simp [G, a, mulVec, dotProduct, transpose_apply] at h1

/-- Nontrivial positive and negative membership witness for `matrixPolyhedron` on `Fin 2 → ℚ`. -/
theorem exists_matrixPolyhedron_fin_two_rat_separation :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℚ) (g s₁ s₂ : Fin 2 → ℚ),
      s₁ ∈ matrixPolyhedron G g ∧ s₂ ∉ matrixPolyhedron G g := by
  refine ⟨1, fun _ ↦ 1, 0, fun _ ↦ 2, ?_, ?_⟩
  · intro i
    simp
  · intro h
    have h0 := h 0
    simp at h0

/-- Active non-vacuity witness for `forall_mem_matrixPolyhedron_mulVec_add_le_iff` on `Fin 2 → ℚ`:
the nonempty unit-upper-bound polyhedron `{s | I₂ *ᵥ s ≤ (1, 1)}` satisfies `I₂ *ᵥ s + 0 ≤ (2, 2)`
via the explicit dual matrix `Λ = I₂`. -/
theorem exists_robust_duality_fin_two_rat_witness :
    ∃ (G H : Matrix (Fin 2) (Fin 2) ℚ) (g h d : Fin 2 → ℚ),
      (matrixPolyhedron G g).Nonempty ∧
      (∀ s ∈ matrixPolyhedron G g, H *ᵥ s + h ≤ d) ∧
      ∃ Λ : Matrix (Fin 2) (Fin 2) ℚ, (∀ i j, 0 ≤ Λ i j) ∧ Λ * G = H ∧ Λ *ᵥ g + h ≤ d := by
  let G : Matrix (Fin 2) (Fin 2) ℚ := 1
  let g : Fin 2 → ℚ := fun _ ↦ 1
  let d : Fin 2 → ℚ := fun _ ↦ 2
  have hne : (matrixPolyhedron G g).Nonempty := ⟨0, by intro i; simp [G, g]⟩
  have hdual : ∃ Λ : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i j, 0 ≤ Λ i j) ∧ Λ * G = G ∧ Λ *ᵥ g + 0 ≤ d := by
    refine ⟨1, ?_, by simp, ?_⟩
    · intro i j
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    · intro i
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, one_mulVec, g, d]
      norm_num
  exact ⟨G, G, g, 0, d, hne,
    (forall_mem_matrixPolyhedron_mulVec_add_le_iff hne G 0 d).mpr hdual, hdual⟩

end Witnesses

end Matrix
