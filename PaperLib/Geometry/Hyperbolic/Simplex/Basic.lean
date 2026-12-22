module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hyperbolic Simplices: Edge Matrix, Dual Face Normals, Polar Duality, and Congruence Rigidity

Intrinsic Lorentzian geometry of `n`-simplices on `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))`
(`n : ℕ`), with polar duality and dihedral angles specialized to hyperbolic tetrahedra (`n = 3`).

## Main declarations
- **Coordinates & nondegeneracy**: `ambientCoord`, `ambientCoordEquiv`, `lorentzDiag`,
  `vertexCoordMatrix`, `IsNondegenerateSimplex`, `isNondegenerateSimplex_iff_det_ne_zero`,
  `injective_of_minkowskiNormSq_eq`, `isNondegenerateSimplex_hyperboloidMap`.
- **Edge matrix**: `edgeLength`, `edgeMatrix`, `edgeMatrix_eq_mul_lorentzDiag`, `det_edgeMatrix`,
  `isNondegenerateSimplex_iff_det_edgeMatrix_ne_zero`, `det_edgeMatrix_nonpos_three`,
  `det_edgeMatrix_neg_iff`, `edgeMatrix_eq_unitDiagSymm4`.
- **Duals, normals & angles**: `dualVec`, `inv_edgeMatrix_eq`, `lorentzForm_dualVec_dualVec`,
  `lorentzForm_dualVec_self_pos`, `neg_inv_edgeMatrix_diag_pos`,
  `cofactor_edgeMatrix_diag_sign_pos`, `cofactor_edgeMatrix_diag_pos_three`, `faceNormal`,
  `isSpacelikeUnit_faceNormal`, `faceNormal_eq_of_isSpacelikeUnit_orthogonal`, `faceGramMatrix`,
  `faceGramMatrix_eq_cofactor_div`, `faceGramMatrix_eq_cofactor_div_three`,
  `abs_faceGramMatrix_lt_one`, `dihedralAngle`, `cos_dihedralAngle`, `dihedralAngle_mem_Ioo`,
  `sin_dihedralAngle_pos`, `cos_dihedralAngle_eq_neg_cofactor_div`.
- **Polar duality (`n = 3`)**: `finFourCompl`, `edgeDihedralAngle`, `det_faceGramMatrix_eq`,
  `det_faceGramMatrix_neg`, `cofactor_faceGramMatrix_pos`, `edgeMatrix_eq_cofactor_faceGramMatrix`.
- **Rigidity & witnesses**: `existsUnique_lorentz_of_edgeMatrix_eq`,
  `exists_hyperboloidMap_iff_edgeMatrix_eq`, `faceGramMatrix_eq_iff_edgeMatrix_eq`,
  `congruent_iff_edgeMatrix_eq_iff_faceGramMatrix_eq`, `orthogonalSimplex`,
  `edgeMatrix_orthogonalSimplex_three`, `faceGramMatrix_orthogonalSimplex_three`,
  `not_isNondegenerateSimplex_const`.

## References

* Nikolay Abrosimov, Bao Vuong, *Explicit volume formula for a hyperbolic tetrahedron in terms
  of edge lengths*, arXiv:2107.03004 (2021) (source licensed under CC BY 4.0).
-/

public section
open Set Matrix
open scoped InnerProductSpace
namespace TauCeti.Hyperboloid
open PaperLib.Geometry.Hyperbolic.Hyperboloid
open PaperLib.Geometry.Hyperbolic

/-! ### 1. Ambient coordinates, Lorentz signature matrix, and nondegeneracy -/
section Coordinates
/-- Ambient coordinate tuple `(t, x₀, …, xₙ₋₁) : Fin (n + 1) → ℝ` of `(t, x)`. -/
def ambientCoord {n : ℕ} (x : ℝ × EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons x.1 (fun k ↦ x.2 k)

lemma ambientCoord_def {n : ℕ} (x : ℝ × EuclideanSpace ℝ (Fin n)) :
    ambientCoord x = Fin.cons x.1 (fun k ↦ x.2 k) := by rfl

@[simp, grind =] lemma ambientCoord_zero {n : ℕ} (x : ℝ × EuclideanSpace ℝ (Fin n)) :
    ambientCoord x 0 = x.1 := by simp [ambientCoord_def]

@[simp, grind =] lemma ambientCoord_succ {n : ℕ} (x : ℝ × EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ambientCoord x k.succ = x.2 k := by simp [ambientCoord_def]

/-- Linear equivalence identifying `ℝ × EuclideanSpace ℝ (Fin n)` with `Fin (n + 1) → ℝ`. -/
def ambientCoordEquiv (n : ℕ) : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := ambientCoord; invFun f := (f 0, WithLp.toLp 2 (fun k : Fin n ↦ f k.succ))
  map_add' x y := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c x := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  left_inv x := by ext <;> simp
  right_inv f := by ext i; refine Fin.cases ?_ ?_ i <;> simp

@[simp, grind =] lemma ambientCoordEquiv_apply {n : ℕ} (x : ℝ × EuclideanSpace ℝ (Fin n)) :
    ambientCoordEquiv n x = ambientCoord x := by rfl

@[simp, grind =] lemma ambientCoordEquiv_symm_fst {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ((ambientCoordEquiv n).symm f).1 = f 0 := by rfl

@[simp, grind =] lemma ambientCoordEquiv_symm_snd_apply {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ((ambientCoordEquiv n).symm f).2 k = f k.succ := by rfl

/-- Diagonal Lorentz signature matrix `diag(1, -1, …, -1)` representing `-lorentzForm`. -/
def lorentzDiag (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.cons (1 : ℝ) (fun _ : Fin n ↦ (-1 : ℝ)))

lemma lorentzDiag_def (n : ℕ) :
    lorentzDiag n = Matrix.diagonal (Fin.cons (1 : ℝ) (fun _ : Fin n ↦ (-1 : ℝ))) := by rfl

lemma isSymm_lorentzDiag (n : ℕ) : (lorentzDiag n).IsSymm := by
  rw [lorentzDiag_def]; exact isSymm_diagonal _

@[simp] lemma lorentzDiag_transpose (n : ℕ) : (lorentzDiag n)ᵀ = lorentzDiag n :=
  (isSymm_lorentzDiag n).eq

@[simp] lemma lorentzDiag_mul_self (n : ℕ) : lorentzDiag n * lorentzDiag n = 1 := by
  rw [lorentzDiag_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; refine Fin.cases ?_ ?_ i <;> simp

/-- The determinant of `lorentzDiag n` is `(-1) ^ n`. -/
@[simp] theorem det_lorentzDiag (n : ℕ) : (lorentzDiag n).det = (-1 : ℝ) ^ n := by
  rw [lorentzDiag_def, det_diagonal, Fin.prod_univ_succ]; simp

/-- In ambient coordinates, `lorentzDiag n` realizes `-lorentzForm`. -/
theorem dotProduct_lorentzDiag_mulVec {n : ℕ} (x y : ℝ × EuclideanSpace ℝ (Fin n)) :
    dotProduct (ambientCoord x) (lorentzDiag n *ᵥ ambientCoord y) = -lorentzForm x y := by
  rw [dotProduct, Fin.sum_univ_succ, lorentzDiag_def]
  simp only [mulVec_diagonal, ambientCoord_zero, ambientCoord_succ, Fin.cons_zero, Fin.cons_succ,
    one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib]
  rw [lorentzForm_apply, PiLp.inner_apply,
    show ∑ k : Fin n, ⟪x.2 k, y.2 k⟫_ℝ = ∑ k : Fin n, x.2 k * y.2 k from
      Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]]; ring

/-- Any continuous linear map of `ℝ × E` preserving `minkowskiNormSq` is injective. -/
theorem injective_of_minkowskiNormSq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : (ℝ × E) →L[ℝ] ℝ × E} (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v) :
    Function.Injective L := (injective_iff_map_eq_zero L).mpr fun u hu ↦ by
  have h0 := lorentzForm_map_eq hq u (-u.1, u.2)
  rw [hu, map_zero, zero_apply, lorentzForm_apply, real_inner_self_eq_norm_sq] at h0
  exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u.2‖, sq_nonneg u.1]))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u.1])))
variable {n : ℕ} (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))
/-- Matrix whose rows are the ambient coordinates of the vertices `v`. -/
def vertexCoordMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ ambientCoord (v i : ℝ × EuclideanSpace ℝ (Fin n)) j

lemma vertexCoordMatrix_def :
    vertexCoordMatrix v = fun i j ↦ ambientCoord (v i : ℝ × EuclideanSpace ℝ (Fin n)) j := by rfl

@[simp, grind =] lemma vertexCoordMatrix_apply (i j : Fin (n + 1)) :
    vertexCoordMatrix v i j = ambientCoord (v i : ℝ × EuclideanSpace ℝ (Fin n)) j := by rfl

lemma vertexCoordMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    vertexCoordMatrix (v ∘ σ) = (vertexCoordMatrix v).submatrix σ id := by ext i j; simp

lemma det_vertexCoordMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    (vertexCoordMatrix (v ∘ σ)).det = (Equiv.Perm.sign σ : ℝ) * (vertexCoordMatrix v).det := by
  rw [vertexCoordMatrix_comp_perm, det_permute]

/-- A simplex `v` is **nondegenerate** if its vertices are linearly independent in `ℝ × E`. -/
def IsNondegenerateSimplex : Prop :=
  LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin n)))

lemma isNondegenerateSimplex_def : IsNondegenerateSimplex v =
    LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin n))) := by rfl
variable {v}
lemma isNondegenerateSimplex_iff : IsNondegenerateSimplex v ↔
    LinearIndependent ℝ (fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin n))) := Iff.rfl

/-- A simplex is nondegenerate if and only if `(vertexCoordMatrix v).det ≠ 0`. -/
theorem isNondegenerateSimplex_iff_det_ne_zero :
    IsNondegenerateSimplex v ↔ (vertexCoordMatrix v).det ≠ 0 := by
  rw [isNondegenerateSimplex_iff,
    ← LinearMap.linearIndependent_iff (ambientCoordEquiv n).toLinearMap
      (LinearMap.ker_eq_bot.mpr (ambientCoordEquiv n).injective),
    show ((ambientCoordEquiv n).toLinearMap ∘
      fun i ↦ (v i : ℝ × EuclideanSpace ℝ (Fin n))) = (vertexCoordMatrix v).row from rfl,
    Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma IsNondegenerateSimplex.det_ne_zero (hv : IsNondegenerateSimplex v) :
    (vertexCoordMatrix v).det ≠ 0 := isNondegenerateSimplex_iff_det_ne_zero.mp hv

/-- Distinct indices of a nondegenerate simplex map to distinct vertices. -/
theorem IsNondegenerateSimplex.injective (hv : IsNondegenerateSimplex v) : Function.Injective v :=
  fun _ _ h ↦ LinearIndependent.injective hv (congrArg Subtype.val h)

/-- Permuting vertices preserves `IsNondegenerateSimplex`. -/
theorem isNondegenerateSimplex_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    IsNondegenerateSimplex (v ∘ σ) ↔ IsNondegenerateSimplex v := by
  rw [isNondegenerateSimplex_iff_det_ne_zero, isNondegenerateSimplex_iff_det_ne_zero,
    det_vertexCoordMatrix_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
end Coordinates

/-- Orthochronous Lorentz isometries preserve `IsNondegenerateSimplex`. -/
@[simp] theorem isNondegenerateSimplex_hyperboloidMap {n : ℕ}
    {L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x)
    (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin n))) (futureCone (EuclideanSpace ℝ (Fin n))))
    (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))) :
    IsNondegenerateSimplex (fun i ↦ hyperboloidMap hq hL (v i)) ↔ IsNondegenerateSimplex v := by
  simp only [IsNondegenerateSimplex, coe_hyperboloidMap_apply]
  exact ⟨fun h ↦ h.of_comp L.toLinearMap,
    fun h ↦ h.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr (injective_of_minkowskiNormSq_eq hq))⟩

/-! ### 2. Edge lengths and the edge matrix -/
section EdgeMatrix
variable {n : ℕ} (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))
/-- The intrinsic hyperbolic edge length `hyperboloidDist (v i) (v j)`. -/
noncomputable def edgeLength (i j : Fin (n + 1)) : ℝ := hyperboloidDist (v i) (v j)

lemma edgeLength_def (i j : Fin (n + 1)) : edgeLength v i j = hyperboloidDist (v i) (v j) := by rfl

@[simp, grind =] lemma edgeLength_self (i : Fin (n + 1)) : edgeLength v i i = 0 := by
  rw [edgeLength_def, hyperboloidDist_self]

lemma edgeLength_comm (i j : Fin (n + 1)) : edgeLength v i j = edgeLength v j i :=
  hyperboloidDist_comm _ _

lemma edgeLength_nonneg (i j : Fin (n + 1)) : 0 ≤ edgeLength v i j := hyperboloidDist_nonneg _ _

lemma edgeLength_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    edgeLength (v ∘ σ) i j = edgeLength v (σ i) (σ j) := by rfl

/-- The symmetric **edge matrix** `(cosh (d(vᵢ, vⱼ)))` of a hyperbolic `n`-simplex `v`. -/
noncomputable def edgeMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ Real.cosh (hyperboloidDist (v i) (v j))

lemma edgeMatrix_def :
    edgeMatrix v = fun i j ↦ Real.cosh (hyperboloidDist (v i) (v j)) := by rfl

@[simp, grind =] lemma edgeMatrix_apply (i j : Fin (n + 1)) :
    edgeMatrix v i j = Real.cosh (hyperboloidDist (v i) (v j)) := by rfl

/-- Each entry of `edgeMatrix v` equals `-lorentzForm (v i) (v j)`. -/
theorem edgeMatrix_eq_neg_lorentzForm (i j : Fin (n + 1)) :
    edgeMatrix v i j = -lorentzForm (v i : ℝ × EuclideanSpace ℝ (Fin n)) (v j) := by
  rw [edgeMatrix_apply, cosh_hyperboloidDist]

@[grind =] lemma edgeMatrix_diag (i : Fin (n + 1)) : edgeMatrix v i i = 1 := by
  rw [edgeMatrix_apply, hyperboloidDist_self, Real.cosh_zero]

lemma isSymm_edgeMatrix : (edgeMatrix v).IsSymm := by
  ext i j; rw [transpose_apply, edgeMatrix_apply, edgeMatrix_apply, hyperboloidDist_comm]

lemma one_le_edgeMatrix (i j : Fin (n + 1)) : 1 ≤ edgeMatrix v i j := by
  rw [edgeMatrix_eq_neg_lorentzForm]; exact one_le_neg_lorentzForm (v i) (v j)

lemma edgeMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    edgeMatrix (v ∘ σ) = (edgeMatrix v).submatrix σ σ := by ext i j; simp [submatrix_apply]

/-- **Gram factorization of `edgeMatrix`**: `E = V * J * Vᵀ`. -/
theorem edgeMatrix_eq_mul_lorentzDiag :
    edgeMatrix v = vertexCoordMatrix v * lorentzDiag n * (vertexCoordMatrix v)ᵀ := by
  ext i j; rw [edgeMatrix_eq_neg_lorentzForm, ← dotProduct_lorentzDiag_mulVec, Matrix.mul_assoc,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mulVec, dotProduct, Matrix.mul_apply]

/-- Determinant formula for the edge matrix: `det E = (-1) ^ n * (det V) ^ 2`. -/
theorem det_edgeMatrix : (edgeMatrix v).det = (-1 : ℝ) ^ n * (vertexCoordMatrix v).det ^ 2 := by
  rw [edgeMatrix_eq_mul_lorentzDiag, det_mul, det_mul, det_transpose, det_lorentzDiag]; ring
variable {v}
/-- Distinct vertices of a nondegenerate simplex have strictly positive edge length. -/
theorem edgeLength_pos_of_ne (hv : IsNondegenerateSimplex v) {i j : Fin (n + 1)} (hij : i ≠ j) :
    0 < edgeLength v i j := (hyperboloidDist_pos_iff (v i) (v j)).mpr fun h ↦ hij (hv.injective h)

/-- Off-diagonal entries of `edgeMatrix v` are strictly greater than `1` when nondegenerate. -/
theorem one_lt_edgeMatrix_of_ne (hv : IsNondegenerateSimplex v) {i j : Fin (n + 1)} (hij : i ≠ j) :
    1 < edgeMatrix v i j := lt_of_le_of_ne (one_le_edgeMatrix v i j) fun heq ↦ hij <| by
  rw [edgeMatrix_eq_neg_lorentzForm] at heq
  exact hv.injective ((lorentzForm_eq_neg_one_iff (v i) (v j)).mp (by linarith))

/-- A simplex is nondegenerate if and only if `(edgeMatrix v).det ≠ 0`. -/
theorem isNondegenerateSimplex_iff_det_edgeMatrix_ne_zero :
    IsNondegenerateSimplex v ↔ (edgeMatrix v).det ≠ 0 := by
  rw [isNondegenerateSimplex_iff_det_ne_zero, det_edgeMatrix]
  simp [pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)]
end EdgeMatrix

section EdgeMatrixThree
variable (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)))
/-- For a hyperbolic tetrahedron (`n = 3`), `(edgeMatrix v).det ≤ 0`. -/
theorem det_edgeMatrix_nonpos_three : (edgeMatrix v).det ≤ 0 := by
  rw [det_edgeMatrix]; nlinarith [sq_nonneg (vertexCoordMatrix v).det]

/-- A hyperbolic tetrahedron (`n = 3`) is nondegenerate iff `(edgeMatrix v).det < 0`. -/
theorem det_edgeMatrix_neg_iff {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))} :
    IsNondegenerateSimplex v ↔ (edgeMatrix v).det < 0 := by
  rw [isNondegenerateSimplex_iff_det_edgeMatrix_ne_zero]
  exact ⟨fun h ↦ lt_of_le_of_ne (det_edgeMatrix_nonpos_three v) h, fun h ↦ h.ne⟩

/-- In dimension `3`, `edgeMatrix v` matches `Matrix.unitDiagSymm4` on its off-diagonal entries. -/
theorem edgeMatrix_eq_unitDiagSymm4 :
    edgeMatrix v = Matrix.unitDiagSymm4 (edgeMatrix v 0 1) (edgeMatrix v 0 2) (edgeMatrix v 0 3)
      (edgeMatrix v 1 2) (edgeMatrix v 1 3) (edgeMatrix v 2 3) :=
  Matrix.eq_unitDiagSymm4_of_isSymm (isSymm_edgeMatrix v) (edgeMatrix_diag v)
end EdgeMatrixThree

/-! ### 3. Dual vectors, face normals, face Gram matrix, and dihedral angles -/
section DualAndNormals
variable {n : ℕ} (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))
/-- The `i`-th **Lorentz-dual vector** of `v`, with coordinates given by column `i` of
`lorentzDiag n * (vertexCoordMatrix v)⁻¹` (`lorentzForm (dualVec v i) (v j) = -δᵢⱼ` when
nondegenerate, and `0` otherwise). -/
noncomputable def dualVec (i : Fin (n + 1)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (ambientCoordEquiv n).symm (fun k ↦ (lorentzDiag n * (vertexCoordMatrix v)⁻¹) k i)

lemma dualVec_def (i : Fin (n + 1)) : dualVec v i =
    (ambientCoordEquiv n).symm (fun k ↦ (lorentzDiag n * (vertexCoordMatrix v)⁻¹) k i) := by rfl

lemma ambientCoord_dualVec (i : Fin (n + 1)) :
    ambientCoord (dualVec v i) = fun k ↦ (lorentzDiag n * (vertexCoordMatrix v)⁻¹) k i := by
  rw [dualVec_def, ← ambientCoordEquiv_apply, LinearEquiv.apply_symm_apply]

private lemma lorentzDiag_mulVec_dualCol (i : Fin (n + 1)) :
    lorentzDiag n *ᵥ (fun k ↦ (lorentzDiag n * (vertexCoordMatrix v)⁻¹) k i) =
      fun m ↦ (vertexCoordMatrix v)⁻¹ m i := by
  ext m; simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun
    (by rw [← Matrix.mul_assoc, lorentzDiag_mul_self, Matrix.one_mul] :
      lorentzDiag n * (lorentzDiag n * (vertexCoordMatrix v)⁻¹) = (vertexCoordMatrix v)⁻¹) m) i

private lemma neg_neg_one_pow (hn : 1 ≤ n) : -(-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) := by
  rw [show (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1) by rw [← pow_succ, Nat.sub_add_cancel hn]]; ring
section DualImplicit
variable {v}
lemma dualVec_eq_zero_of_not_isNondegenerateSimplex (hv : ¬ IsNondegenerateSimplex v)
    (i : Fin (n + 1)) : dualVec v i = 0 := by
  rw [dualVec_def, show (vertexCoordMatrix v)⁻¹ = 0 by
    rw [inv_def, not_ne_iff.mp (mt isNondegenerateSimplex_iff_det_ne_zero.mpr hv),
      Ring.inverse_zero, zero_smul], Matrix.mul_zero]
  exact map_zero (ambientCoordEquiv n).symm

/-- Pairing `dualVec v i` with vertex `v j` gives `-δᵢⱼ` for a nondegenerate simplex. -/
theorem lorentzForm_dualVec_vertex (hv : IsNondegenerateSimplex v) (i j : Fin (n + 1)) :
    lorentzForm (dualVec v i) (v j : ℝ × EuclideanSpace ℝ (Fin n)) =
      -(if i = j then (1 : ℝ) else 0) := by
  rw [lorentzForm_comm, ← neg_eq_iff_eq_neg, ← dotProduct_lorentzDiag_mulVec,
    ambientCoord_dualVec, lorentzDiag_mulVec_dualCol]
  change (vertexCoordMatrix v * (vertexCoordMatrix v)⁻¹) j i = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv.det_ne_zero), Matrix.one_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

lemma lorentzForm_dualVec_vertex_self (hv : IsNondegenerateSimplex v) (i : Fin (n + 1)) :
    lorentzForm (dualVec v i) (v i : ℝ × EuclideanSpace ℝ (Fin n)) = -1 := by
  rw [lorentzForm_dualVec_vertex hv]; simp

lemma lorentzForm_dualVec_vertex_of_ne (hv : IsNondegenerateSimplex v) {i j : Fin (n + 1)}
    (hij : j ≠ i) : lorentzForm (dualVec v i) (v j : ℝ × EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [lorentzForm_dualVec_vertex hv]; simp [hij.symm]

/-- **Uniqueness of dual vectors**: `lorentzForm u (v j) = -δᵢⱼ` determines `u = dualVec v i`. -/
theorem dualVec_eq_of_lorentzForm (hv : IsNondegenerateSimplex v) {i : Fin (n + 1)}
    {u : ℝ × EuclideanSpace ℝ (Fin n)} (hu : ∀ j : Fin (n + 1),
      lorentzForm u (v j : ℝ × EuclideanSpace ℝ (Fin n)) = -(if i = j then (1 : ℝ) else 0)) :
    u = dualVec v i := (ambientCoordEquiv n).injective <| by
  have hzero : vertexCoordMatrix v *ᵥ (lorentzDiag n *ᵥ ambientCoord (u - dualVec v i)) = 0 := by
    ext j; change dotProduct (ambientCoord (v j : ℝ × EuclideanSpace ℝ (Fin n)))
      (lorentzDiag n *ᵥ ambientCoord (u - dualVec v i)) = 0
    rw [dotProduct_lorentzDiag_mulVec, lorentzForm_comm, map_sub, sub_apply,
      hu j, lorentzForm_dualVec_vertex hv i j]; ring
  have h1 := congrArg ((vertexCoordMatrix v)⁻¹ *ᵥ ·) hzero
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv.det_ne_zero),
    one_mulVec, mulVec_zero] at h1
  have h2 := congrArg (lorentzDiag n *ᵥ ·) h1
  rw [mulVec_mulVec, lorentzDiag_mul_self, one_mulVec, mulVec_zero] at h2
  exact sub_eq_zero.mp ((map_sub (ambientCoordEquiv n) u (dualVec v i)).symm.trans h2)

/-- Inverse of `edgeMatrix v` factored through `(vertexCoordMatrix v)⁻¹` and `lorentzDiag n`. -/
theorem inv_edgeMatrix_eq (hv : IsNondegenerateSimplex v) :
    (edgeMatrix v)⁻¹ = (vertexCoordMatrix v)⁻¹ᵀ * lorentzDiag n * (vertexCoordMatrix v)⁻¹ := by
  have hU := isUnit_iff_ne_zero.mpr hv.det_ne_zero
  refine inv_eq_right_inv ?_; rw [edgeMatrix_eq_mul_lorentzDiag]
  calc _ = vertexCoordMatrix v * lorentzDiag n * ((vertexCoordMatrix v)ᵀ * (vertexCoordMatrix v)⁻¹ᵀ)
          * (lorentzDiag n * (vertexCoordMatrix v)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = vertexCoordMatrix v * (lorentzDiag n * lorentzDiag n) * (vertexCoordMatrix v)⁻¹ := by
        rw [← transpose_mul, nonsing_inv_mul _ hU, transpose_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [lorentzDiag_mul_self, Matrix.mul_one, mul_nonsing_inv _ hU]

/-- Lorentz pairing of dual vectors equals minus the inverse edge matrix. -/
theorem lorentzForm_dualVec_dualVec (hv : IsNondegenerateSimplex v) (i j : Fin (n + 1)) :
    lorentzForm (dualVec v i) (dualVec v j) = -(edgeMatrix v)⁻¹ i j := by
  rw [← neg_eq_iff_eq_neg, ← dotProduct_lorentzDiag_mulVec, ambientCoord_dualVec,
    ambientCoord_dualVec, lorentzDiag_mulVec_dualCol, inv_edgeMatrix_eq hv]
  change ∑ m, (lorentzDiag n * (vertexCoordMatrix v)⁻¹) m i * (vertexCoordMatrix v)⁻¹ m j = _
  simp only [← transpose_apply (lorentzDiag n * (vertexCoordMatrix v)⁻¹) i,
    transpose_mul, lorentzDiag_transpose]; rfl

/-- For `n ≥ 1`, every dual vector of a nondegenerate simplex is strictly spacelike. -/
theorem lorentzForm_dualVec_self_pos (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v)
    (i : Fin (n + 1)) : 0 < lorentzForm (dualVec v i) (dualVec v i) := by
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k, hki⟩ := exists_ne i
  have hmem : dualVec v i ∈ tangent (v k) := by
    have h0 := lorentzForm_dualVec_vertex_of_ne hv hki
    rw [lorentzForm_comm, lorentzForm_apply] at h0; exact (mem_tangent (v k) _).mpr (by linarith)
  refine lorentzForm_self_pos (v k) ⟨dualVec v i, hmem⟩ fun h0 ↦ ?_
  have h := lorentzForm_dualVec_vertex_self hv i; have hval : dualVec v i = 0 := congrArg (·.val) h0
  rw [hval, map_zero, zero_apply] at h; norm_num at h

/-- For `n ≥ 1`, the diagonal entries of `-(edgeMatrix v)⁻¹` are strictly positive. -/
theorem neg_inv_edgeMatrix_diag_pos (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v)
    (i : Fin (n + 1)) : 0 < -(edgeMatrix v)⁻¹ i i := by
  rw [← lorentzForm_dualVec_dualVec hv i i]; exact lorentzForm_dualVec_self_pos hn hv i

private lemma neg_inv_edgeMatrix_eq_cofactor_div (i j : Fin (n + 1)) :
    -(edgeMatrix v)⁻¹ i j = -(edgeMatrix v).det⁻¹ * (edgeMatrix v).cofactor i j := by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    ← Matrix.cofactor_eq_adjugate_of_isSymm (isSymm_edgeMatrix v)]; ring

/-- Sign of diagonal cofactors of `edgeMatrix v` in arbitrary dimension `n ≥ 1`. -/
theorem cofactor_edgeMatrix_diag_sign_pos (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v)
    (i : Fin (n + 1)) : 0 < (-1 : ℝ) ^ (n - 1) * (edgeMatrix v).cofactor i i := by
  have hpos := neg_inv_edgeMatrix_diag_pos hn hv i
  rw [neg_inv_edgeMatrix_eq_cofactor_div] at hpos
  have hprod := mul_pos hpos (sq_pos_of_ne_zero hv.det_ne_zero)
  have hsq : (vertexCoordMatrix v).det ^ 2 = (-1 : ℝ) ^ n * (edgeMatrix v).det := by
    rw [det_edgeMatrix, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsq] at hprod
  rwa [show -(edgeMatrix v).det⁻¹ * (edgeMatrix v).cofactor i i *
      ((-1 : ℝ) ^ n * (edgeMatrix v).det) = (-1 : ℝ) ^ (n - 1) * (edgeMatrix v).cofactor i i by
    rw [← neg_neg_one_pow hn]; field_simp [isNondegenerateSimplex_iff_det_edgeMatrix_ne_zero.mp hv]]
    at hprod
end DualImplicit
lemma dualVec_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    dualVec (v ∘ σ) i = dualVec v (σ i) := by
  by_cases hv : IsNondegenerateSimplex v
  · refine (dualVec_eq_of_lorentzForm ((isNondegenerateSimplex_comp_perm σ).mpr hv) fun j ↦ ?_).symm
    change lorentzForm (dualVec v (σ i)) (v (σ j) : ℝ × EuclideanSpace ℝ (Fin n)) = _
    rw [lorentzForm_dualVec_vertex hv (σ i) (σ j)]; simp [σ.injective.eq_iff]
  · rw [dualVec_eq_zero_of_not_isNondegenerateSimplex
        (mt (isNondegenerateSimplex_comp_perm σ).mp hv),
      dualVec_eq_zero_of_not_isNondegenerateSimplex hv]

/-- The `i`-th **outward unit spacelike face normal** of `v`, normalizing `dualVec v i`. -/
noncomputable def faceNormal (i : Fin (n + 1)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt (lorentzForm (dualVec v i) (dualVec v i)))⁻¹ • dualVec v i

lemma faceNormal_def (i : Fin (n + 1)) :
    faceNormal v i = (Real.sqrt (lorentzForm (dualVec v i) (dualVec v i)))⁻¹ • dualVec v i := by
  rfl

lemma faceNormal_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    faceNormal (v ∘ σ) i = faceNormal v (σ i) := by
  rw [faceNormal_def, faceNormal_def, dualVec_comp_perm]

/-- The symmetric **face Gram matrix** `(lorentzForm (faceNormal v i) (faceNormal v j))`. -/
noncomputable def faceGramMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ lorentzForm (faceNormal v i) (faceNormal v j)

lemma faceGramMatrix_def :
    faceGramMatrix v = fun i j ↦ lorentzForm (faceNormal v i) (faceNormal v j) := by rfl

@[simp, grind =] lemma faceGramMatrix_apply (i j : Fin (n + 1)) :
    faceGramMatrix v i j = lorentzForm (faceNormal v i) (faceNormal v j) := by rfl

lemma isSymm_faceGramMatrix : (faceGramMatrix v).IsSymm := by
  ext i j; rw [transpose_apply, faceGramMatrix_apply, faceGramMatrix_apply, lorentzForm_comm]

lemma faceGramMatrix_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    faceGramMatrix (v ∘ σ) = (faceGramMatrix v).submatrix σ σ := by
  ext i j; rw [faceGramMatrix_apply, submatrix_apply, faceGramMatrix_apply,
    faceNormal_comp_perm, faceNormal_comp_perm]
section FaceImplicit
variable {v}
lemma faceNormal_eq_zero_of_not_isNondegenerateSimplex (hv : ¬ IsNondegenerateSimplex v)
    (i : Fin (n + 1)) : faceNormal v i = 0 := by
  rw [faceNormal_def, dualVec_eq_zero_of_not_isNondegenerateSimplex hv, smul_zero]

/-- For `n ≥ 1`, every face normal of a nondegenerate simplex is a unit spacelike vector. -/
theorem isSpacelikeUnit_faceNormal (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v)
    (i : Fin (n + 1)) : IsSpacelikeUnit (faceNormal v i) := by
  have hpos := lorentzForm_dualVec_self_pos hn hv i
  rw [isSpacelikeUnit_iff, faceNormal_def]; simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']; exact (Real.sq_sqrt hpos.le).symm

/-- `faceNormal v i` is Lorentz-orthogonal to every vertex `v j` with `j ≠ i`. -/
theorem lorentzForm_faceNormal_vertex_eq_zero (hv : IsNondegenerateSimplex v) {i j : Fin (n + 1)}
    (hij : j ≠ i) : lorentzForm (faceNormal v i) (v j : ℝ × EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [faceNormal_def, map_smul, smul_apply, smul_eq_mul,
    lorentzForm_dualVec_vertex_of_ne hv hij, mul_zero]

/-- For `n ≥ 1`, `faceNormal v i` points outward from vertex `v i`. -/
theorem lorentzForm_faceNormal_vertex_neg (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v)
    (i : Fin (n + 1)) : lorentzForm (faceNormal v i) (v i : ℝ × EuclideanSpace ℝ (Fin n)) < 0 := by
  rw [faceNormal_def, map_smul, smul_apply, smul_eq_mul, lorentzForm_dualVec_vertex_self hv i,
    mul_neg_one, neg_lt_zero, inv_pos]
  exact Real.sqrt_pos.mpr (lorentzForm_dualVec_self_pos hn hv i)

/-- **Uniqueness of outward unit spacelike face normals**. -/
theorem faceNormal_eq_of_isSpacelikeUnit_orthogonal (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v)
    {i : Fin (n + 1)} {w : ℝ × EuclideanSpace ℝ (Fin n)} (hw : IsSpacelikeUnit w)
    (horth : ∀ j : Fin (n + 1), j ≠ i →
      lorentzForm w (v j : ℝ × EuclideanSpace ℝ (Fin n)) = 0)
    (hneg : lorentzForm w (v i : ℝ × EuclideanSpace ℝ (Fin n)) < 0) : w = faceNormal v i := by
  set c : ℝ := -lorentzForm w (v i : ℝ × EuclideanSpace ℝ (Fin n))
  have hc : 0 < c := neg_pos.mpr hneg
  have hdual : c⁻¹ • w = dualVec v i := dualVec_eq_of_lorentzForm hv fun j ↦ by
    rw [map_smul, smul_apply, smul_eq_mul]
    by_cases hji : i = j
    · subst hji
      simp [show lorentzForm w (v i : ℝ × EuclideanSpace ℝ (Fin n)) = -c by linarith, hc.ne']
    · simp [hji, horth j (Ne.symm hji)]
  have hw_eq : w = c • dualVec v i := by rw [← hdual, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have h1 := isSpacelikeUnit_iff.mp hw
  rw [hw_eq] at h1; simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have hpos := lorentzForm_dualVec_self_pos hn hv i
  rw [hw_eq, faceNormal_def]; congr 1; refine (sq_eq_sq₀ hc.le (by positivity)).mp ?_
  rw [inv_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; linarith

lemma faceGramMatrix_eq_zero_of_not_isNondegenerateSimplex (hv : ¬ IsNondegenerateSimplex v) :
    faceGramMatrix v = 0 := by
  ext i j; rw [faceGramMatrix_apply, faceNormal_eq_zero_of_not_isNondegenerateSimplex hv,
    map_zero, zero_apply, Matrix.zero_apply]

lemma faceGramMatrix_diag (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v) (i : Fin (n + 1)) :
    faceGramMatrix v i i = 1 := isSpacelikeUnit_iff.mp (isSpacelikeUnit_faceNormal hn hv i)

/-- **Cofactor formula for `faceGramMatrix`** in arbitrary dimension `n ≥ 1`. -/
theorem faceGramMatrix_eq_cofactor_div (hn : 1 ≤ n) (hv : IsNondegenerateSimplex v)
    (i j : Fin (n + 1)) :
    faceGramMatrix v i j = (-1 : ℝ) ^ (n - 1) * (edgeMatrix v).cofactor i j /
      Real.sqrt ((edgeMatrix v).cofactor i i * (edgeMatrix v).cofactor j j) := by
  have hci := cofactor_edgeMatrix_diag_sign_pos hn hv i
  have hcj := cofactor_edgeMatrix_diag_sign_pos hn hv j
  have hterm (a b : Fin (n + 1)) : lorentzForm (dualVec v a) (dualVec v b) =
      (-1 : ℝ) ^ (n - 1) * (edgeMatrix v).cofactor a b / (vertexCoordMatrix v).det ^ 2 := by
    rw [lorentzForm_dualVec_dualVec hv a b, neg_inv_edgeMatrix_eq_cofactor_div, det_edgeMatrix,
      mul_inv, ← inv_pow, inv_neg, inv_one, ← neg_neg_one_pow hn]; ring
  have hsq : Real.sqrt ((edgeMatrix v).cofactor i i * (edgeMatrix v).cofactor j j) =
      Real.sqrt ((-1 : ℝ) ^ (n - 1) * (edgeMatrix v).cofactor i i) *
        Real.sqrt ((-1 : ℝ) ^ (n - 1) * (edgeMatrix v).cofactor j j) := by
    have h1 : ((-1 : ℝ) ^ (n - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [← Real.sqrt_mul hci.le]; congr 1
    calc _ = 1 * ((edgeMatrix v).cofactor i i * (edgeMatrix v).cofactor j j) := (one_mul _).symm
      _ = ((-1 : ℝ) ^ (n - 1)) ^ 2 *
            ((edgeMatrix v).cofactor i i * (edgeMatrix v).cofactor j j) := by rw [h1]
      _ = _ := by ring
  rw [faceGramMatrix_apply, faceNormal_def, faceNormal_def]
  simp only [map_smul, smul_apply, smul_eq_mul, hterm, Real.sqrt_div hci.le,
    Real.sqrt_div hcj.le, Real.sqrt_sq_eq_abs, hsq]
  field_simp [(Real.sqrt_pos.mpr hci).ne', (Real.sqrt_pos.mpr hcj).ne',
    abs_ne_zero.mpr hv.det_ne_zero, hv.det_ne_zero]; rw [sq_abs]; ring

/-- For `n ≥ 2` and `i ≠ j` of a nondegenerate simplex, `|faceGramMatrix v i j| < 1`. -/
theorem abs_faceGramMatrix_lt_one (hn : 2 ≤ n) (hv : IsNondegenerateSimplex v)
    {i j : Fin (n + 1)} (hij : i ≠ j) : |faceGramMatrix v i j| < 1 := by
  have hcard : ({i, j} : Finset (Fin (n + 1))).card < (Finset.univ : Finset (Fin (n + 1))).card :=
    by have := Finset.card_le_two (a := i) (b := j); simp only [Finset.card_univ, Fintype.card_fin]
       omega
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hmem (a : Fin (n + 1)) (hka : k ≠ a) : faceNormal v a ∈ tangent (v k) := by
    have h0 := lorentzForm_faceNormal_vertex_eq_zero hv hka
    rw [lorentzForm_comm, lorentzForm_apply] at h0; exact (mem_tangent (v k) _).mpr (by linarith)
  have hmi := hmem i fun h ↦ hk_not (by simp [h]); have hmj := hmem j fun h ↦ hk_not (by simp [h])
  have hn1 : 1 ≤ n := by omega
  have hni := isSpacelikeUnit_iff.mp (isSpacelikeUnit_faceNormal hn1 hv i)
  have hnj := isSpacelikeUnit_iff.mp (isSpacelikeUnit_faceNormal hn1 hv j)
  have hcs := lorentzForm_tangent_sq_le (v k) ⟨faceNormal v i, hmi⟩ ⟨faceNormal v j, hmj⟩
  dsimp only at hcs; rw [hni, hnj, mul_one, ← faceGramMatrix_apply] at hcs
  refine lt_of_le_of_ne (by simpa [abs_one] using sq_le_sq.mp (by simpa using hcs :
    faceGramMatrix v i j ^ 2 ≤ 1 ^ 2)) fun heq ↦ ?_
  set s : ℝ := faceGramMatrix v i j
  let w : tangent (v k) := ⟨faceNormal v i, hmi⟩ - s • ⟨faceNormal v j, hmj⟩
  have hw_eq : w = 0 := by
    by_contra hne; refine (lorentzForm_self_pos (v k) w hne).ne' ?_
    change lorentzForm (faceNormal v i - s • faceNormal v j)
        (faceNormal v i - s • faceNormal v j) = 0
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hni, hnj]
    rw [show lorentzForm (faceNormal v j) (faceNormal v i) = s by rw [lorentzForm_comm]; rfl]
    have hss : s ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
    change 1 - s * s - s * (s - s * 1) = 0; nlinarith [hss]
  have hcol : faceNormal v i = s • faceNormal v j := sub_eq_zero.mp (congrArg Subtype.val hw_eq)
  have hneg := lorentzForm_faceNormal_vertex_neg hn1 hv i
  rw [hcol, map_smul, smul_apply, smul_eq_mul,
    lorentzForm_faceNormal_vertex_eq_zero hv hij, mul_zero] at hneg; exact lt_irrefl 0 hneg
end FaceImplicit
/-- For `n ≥ 2`, `|faceGramMatrix v i j| ≤ 1` unconditionally. -/
theorem abs_faceGramMatrix_le_one (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    |faceGramMatrix v i j| ≤ 1 := by
  by_cases hv : IsNondegenerateSimplex v
  · by_cases hij : i = j
    · subst hij; rw [faceGramMatrix_diag (by omega) hv]; simp
    · exact (abs_faceGramMatrix_lt_one hn hv hij).le
  · rw [faceGramMatrix_eq_zero_of_not_isNondegenerateSimplex hv]; simp

/-- The **internal dihedral angle** `arccos (-faceGramMatrix v i j) ∈ [0, π]` between faces
opposite vertices `i` and `j`. -/
noncomputable def dihedralAngle (i j : Fin (n + 1)) : ℝ := Real.arccos (-faceGramMatrix v i j)

lemma dihedralAngle_def (i j : Fin (n + 1)) :
    dihedralAngle v i j = Real.arccos (-faceGramMatrix v i j) := by rfl

lemma dihedralAngle_comm (i j : Fin (n + 1)) : dihedralAngle v i j = dihedralAngle v j i := by
  rw [dihedralAngle_def, dihedralAngle_def, (isSymm_faceGramMatrix v).apply j i]

lemma dihedralAngle_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    dihedralAngle (v ∘ σ) i j = dihedralAngle v (σ i) (σ j) := by
  rw [dihedralAngle_def, dihedralAngle_def, faceGramMatrix_comp_perm, submatrix_apply]

/-- For `n ≥ 2`, `cos (dihedralAngle v i j) = -faceGramMatrix v i j` unconditionally. -/
theorem cos_dihedralAngle (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    Real.cos (dihedralAngle v i j) = -faceGramMatrix v i j := by
  have habs := abs_le.mp (abs_faceGramMatrix_le_one v hn i j)
  rw [dihedralAngle_def, Real.cos_arccos (by linarith) (by linarith)]
variable {v}
/-- For `n ≥ 2` and `i ≠ j` of a nondegenerate simplex, `dihedralAngle v i j ∈ (0, π)`. -/
theorem dihedralAngle_mem_Ioo (hn : 2 ≤ n) (hv : IsNondegenerateSimplex v) {i j : Fin (n + 1)}
    (hij : i ≠ j) : dihedralAngle v i j ∈ Ioo 0 Real.pi := by
  have habs := abs_lt.mp (abs_faceGramMatrix_lt_one hn hv hij)
  exact ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩

/-- For `n ≥ 2` and `i ≠ j` of a nondegenerate simplex, `0 < sin (dihedralAngle v i j)`. -/
theorem sin_dihedralAngle_pos (hn : 2 ≤ n) (hv : IsNondegenerateSimplex v) {i j : Fin (n + 1)}
    (hij : i ≠ j) : 0 < Real.sin (dihedralAngle v i j) := by
  obtain ⟨h0, hpi⟩ := dihedralAngle_mem_Ioo hn hv hij; exact Real.sin_pos_of_pos_of_lt_pi h0 hpi
end DualAndNormals

section LorentzInvariance
variable {n : ℕ} {L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)}
  (hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x)
  (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin n))) (futureCone (EuclideanSpace ℝ (Fin n))))
  (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))
@[simp] lemma edgeLength_hyperboloidMap (i j : Fin (n + 1)) :
    edgeLength (fun k ↦ hyperboloidMap hq hL (v k)) i j = edgeLength v i j :=
  hyperboloidDist_hyperboloidMap hq hL (v i) (v j)

@[simp] lemma edgeMatrix_hyperboloidMap :
    edgeMatrix (fun k ↦ hyperboloidMap hq hL (v k)) = edgeMatrix v := by ext i j; simp

/-- Equivariance of `dualVec` under orthochronous Lorentz maps (unconditionally). -/
theorem dualVec_hyperboloidMap (i : Fin (n + 1)) :
    dualVec (fun k ↦ hyperboloidMap hq hL (v k)) i = L (dualVec v i) := by
  by_cases hv : IsNondegenerateSimplex v
  · refine (dualVec_eq_of_lorentzForm
        ((isNondegenerateSimplex_hyperboloidMap hq hL v).mpr hv) fun j ↦ ?_).symm
    rw [coe_hyperboloidMap_apply, lorentzForm_map_eq hq, lorentzForm_dualVec_vertex hv i j]
  · rw [dualVec_eq_zero_of_not_isNondegenerateSimplex
        (mt (isNondegenerateSimplex_hyperboloidMap hq hL v).mp hv),
      dualVec_eq_zero_of_not_isNondegenerateSimplex hv, map_zero]

/-- Equivariance of `faceNormal` under orthochronous Lorentz maps (unconditionally). -/
theorem faceNormal_hyperboloidMap (i : Fin (n + 1)) :
    faceNormal (fun k ↦ hyperboloidMap hq hL (v k)) i = L (faceNormal v i) := by
  rw [faceNormal_def, faceNormal_def, dualVec_hyperboloidMap, lorentzForm_map_eq hq, map_smul]

@[simp] lemma faceGramMatrix_hyperboloidMap :
    faceGramMatrix (fun k ↦ hyperboloidMap hq hL (v k)) = faceGramMatrix v := by
  ext i j; rw [faceGramMatrix_apply, faceGramMatrix_apply, faceNormal_hyperboloidMap,
    faceNormal_hyperboloidMap, lorentzForm_map_eq hq]

@[simp] lemma dihedralAngle_hyperboloidMap (i j : Fin (n + 1)) :
    dihedralAngle (fun k ↦ hyperboloidMap hq hL (v k)) i j = dihedralAngle v i j := by
  rw [dihedralAngle_def, dihedralAngle_def, faceGramMatrix_hyperboloidMap]
end LorentzInvariance

section DualThree
variable {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
/-- In dimension `3`, every diagonal cofactor of `edgeMatrix v` is strictly positive. -/
theorem cofactor_edgeMatrix_diag_pos_three (hv : IsNondegenerateSimplex v) (i : Fin 4) :
    0 < (edgeMatrix v).cofactor i i := by
  simpa using cofactor_edgeMatrix_diag_sign_pos (by decide : 1 ≤ 3) hv i

/-- In dimension `3`, `faceGramMatrix v i j = cᵢⱼ / √(cᵢᵢ * cⱼⱼ)`. -/
theorem faceGramMatrix_eq_cofactor_div_three (hv : IsNondegenerateSimplex v) (i j : Fin 4) :
    faceGramMatrix v i j = (edgeMatrix v).cofactor i j /
      Real.sqrt ((edgeMatrix v).cofactor i i * (edgeMatrix v).cofactor j j) := by
  simpa using faceGramMatrix_eq_cofactor_div (by decide : 1 ≤ 3) hv i j

/-- In dimension `3`, `faceGramMatrix v` equals `Matrix.unitDiagSymm4` on its off-diagonals. -/
theorem faceGramMatrix_eq_unitDiagSymm4 (hv : IsNondegenerateSimplex v) :
    faceGramMatrix v = Matrix.unitDiagSymm4 (faceGramMatrix v 0 1) (faceGramMatrix v 0 2)
      (faceGramMatrix v 0 3) (faceGramMatrix v 1 2) (faceGramMatrix v 1 3)
      (faceGramMatrix v 2 3) :=
  Matrix.eq_unitDiagSymm4_of_isSymm (isSymm_faceGramMatrix v)
    (faceGramMatrix_diag (by decide : 1 ≤ 3) hv)

/-- In dimension `3`, `cos (dihedralAngle v i j) = -cᵢⱼ / √(cᵢᵢ * cⱼⱼ)`. -/
theorem cos_dihedralAngle_eq_neg_cofactor_div (hv : IsNondegenerateSimplex v) (i j : Fin 4) :
    Real.cos (dihedralAngle v i j) = -(edgeMatrix v).cofactor i j /
      Real.sqrt ((edgeMatrix v).cofactor i i * (edgeMatrix v).cofactor j j) := by
  rw [cos_dihedralAngle v (by decide : 2 ≤ 3), faceGramMatrix_eq_cofactor_div_three hv, neg_div]
end DualThree

/-! ### 4. Complementary edge pairing and polar duality (`n = 3`) -/
section PolarDuality
/-- For distinct `i, j : Fin 4`, the ordered complementary pair `(a, b)` with `a < b` and
`{i, j, a, b} = Finset.univ`. Evaluates to `(0, 0)` on the diagonal `i = j`. -/
def finFourCompl (i j : Fin 4) : Fin 4 × Fin 4 := match i, j with
  | 0, 1 | 1, 0 => (2, 3) | 0, 2 | 2, 0 => (1, 3) | 0, 3 | 3, 0 => (1, 2)
  | 1, 2 | 2, 1 => (0, 3) | 1, 3 | 3, 1 => (0, 2) | 2, 3 | 3, 2 => (0, 1)
  | _, _ => (0, 0)

@[simp, grind =] lemma finFourCompl_zero_one : finFourCompl 0 1 = (2, 3) := by rfl

@[simp, grind =] lemma finFourCompl_zero_two : finFourCompl 0 2 = (1, 3) := by rfl

@[simp, grind =] lemma finFourCompl_zero_three : finFourCompl 0 3 = (1, 2) := by rfl

@[simp, grind =] lemma finFourCompl_one_two : finFourCompl 1 2 = (0, 3) := by rfl

@[simp, grind =] lemma finFourCompl_one_three : finFourCompl 1 3 = (0, 2) := by rfl

@[simp, grind =] lemma finFourCompl_two_three : finFourCompl 2 3 = (0, 1) := by rfl

/-- `finFourCompl` is symmetric in its two arguments. -/
theorem finFourCompl_comm (i j : Fin 4) : finFourCompl i j = finFourCompl j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma finFourCompl_lt {i j : Fin 4} (hij : i ≠ j) :
    (finFourCompl i j).1 < (finFourCompl i j).2 := by
  fin_cases i <;> fin_cases j <;> simp_all [finFourCompl]

lemma finFourCompl_ne_left {i j : Fin 4} (hij : i ≠ j) :
    (finFourCompl i j).1 ≠ i ∧ (finFourCompl i j).1 ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [finFourCompl]

lemma finFourCompl_ne_right {i j : Fin 4} (hij : i ≠ j) :
    (finFourCompl i j).2 ≠ i ∧ (finFourCompl i j).2 ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [finFourCompl]

lemma finFourCompl_fst_ne_snd {i j : Fin 4} (hij : i ≠ j) :
    (finFourCompl i j).1 ≠ (finFourCompl i j).2 := (finFourCompl_lt hij).ne

/-- Involution property of `finFourCompl` on distinct indices. -/
theorem finFourCompl_invol {i j : Fin 4} (hij : i ≠ j) :
    finFourCompl (finFourCompl i j).1 (finFourCompl i j).2 = (min i j, max i j) := by
  fin_cases i <;> fin_cases j <;> simp_all [finFourCompl]

/-- Membership characterization of the complementary pair `finFourCompl i j`. -/
theorem mem_finFourCompl_iff {i j k : Fin 4} (hij : i ≠ j) :
    (k = (finFourCompl i j).1 ∨ k = (finFourCompl i j).2) ↔ k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [finFourCompl]

/-- Permuting indices maps the unordered complementary pair of `{i, j}` to that of `{σ i, σ j}`. -/
theorem finFourCompl_map_perm (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    ((finFourCompl (σ i) (σ j)).1 = σ (finFourCompl i j).1 ∧
        (finFourCompl (σ i) (σ j)).2 = σ (finFourCompl i j).2) ∨
      ((finFourCompl (σ i) (σ j)).1 = σ (finFourCompl i j).2 ∧
        (finFourCompl (σ i) (σ j)).2 = σ (finFourCompl i j).1) := by
  have hσij := σ.injective.ne hij; have hne := σ.injective.ne (finFourCompl_fst_ne_snd hij)
  have h1 := finFourCompl_ne_left hij; have h2 := finFourCompl_ne_right hij
  rcases (mem_finFourCompl_iff hσij).mpr ⟨σ.injective.ne h1.1, σ.injective.ne h1.2⟩ with ha | ha <;>
    rcases (mem_finFourCompl_iff hσij).mpr ⟨σ.injective.ne h2.1, σ.injective.ne h2.2⟩ with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact Or.inr ⟨hb.symm, ha.symm⟩
  · exact (hne (ha.trans hb.symm)).elim
section EdgeDihedral
variable (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)))
/-- The internal **dihedral angle along edge `{i, j}`** of a hyperbolic tetrahedron. -/
noncomputable def edgeDihedralAngle (i j : Fin 4) : ℝ :=
  dihedralAngle v (finFourCompl i j).1 (finFourCompl i j).2

lemma edgeDihedralAngle_def (i j : Fin 4) :
    edgeDihedralAngle v i j = dihedralAngle v (finFourCompl i j).1 (finFourCompl i j).2 := by rfl

/-- Symmetry of `edgeDihedralAngle`. -/
theorem edgeDihedralAngle_comm (i j : Fin 4) :
    edgeDihedralAngle v i j = edgeDihedralAngle v j i := by
  rw [edgeDihedralAngle_def, edgeDihedralAngle_def, finFourCompl_comm]

/-- Permuting vertices reindexes `edgeDihedralAngle` unconditionally. -/
theorem edgeDihedralAngle_comp_perm (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    edgeDihedralAngle (v ∘ σ) i j = edgeDihedralAngle v (σ i) (σ j) := by
  rw [edgeDihedralAngle_def, edgeDihedralAngle_def, dihedralAngle_comp_perm]
  by_cases hij : i = j
  · subst hij; have hdiag (k : Fin 4) : finFourCompl k k = (0, 0) := by fin_cases k <;> rfl
    rw [hdiag i, hdiag (σ i)]
    by_cases hv : IsNondegenerateSimplex v
    · rw [dihedralAngle_def, dihedralAngle_def, faceGramMatrix_diag (by decide : 1 ≤ 3) hv,
        faceGramMatrix_diag (by decide : 1 ≤ 3) hv]
    · rw [dihedralAngle_def, dihedralAngle_def,
        faceGramMatrix_eq_zero_of_not_isNondegenerateSimplex hv]; simp
  · rcases finFourCompl_map_perm σ hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, dihedralAngle_comm]

/-- Cosine of `edgeDihedralAngle v i j` in terms of `faceGramMatrix` at the complementary pair. -/
theorem cos_edgeDihedralAngle_of_compl_pair (i j : Fin 4) :
    Real.cos (edgeDihedralAngle v i j) =
      -faceGramMatrix v (finFourCompl i j).1 (finFourCompl i j).2 :=
  cos_dihedralAngle v (by decide : 2 ≤ 3) _ _
variable {v}
/-- For `i ≠ j` of a nondegenerate tetrahedron, `edgeDihedralAngle v i j ∈ (0, π)`. -/
theorem edgeDihedralAngle_mem_Ioo (hv : IsNondegenerateSimplex v) {i j : Fin 4} (hij : i ≠ j) :
    edgeDihedralAngle v i j ∈ Ioo 0 Real.pi :=
  dihedralAngle_mem_Ioo (by decide : 2 ≤ 3) hv (finFourCompl_fst_ne_snd hij)

/-- Explicit cofactor formula for `cos (edgeDihedralAngle v i j)`. -/
theorem cos_edgeDihedralAngle_eq_neg_cofactor_div (hv : IsNondegenerateSimplex v) (i j : Fin 4) :
    Real.cos (edgeDihedralAngle v i j) =
      -(edgeMatrix v).cofactor (finFourCompl i j).1 (finFourCompl i j).2 /
        Real.sqrt ((edgeMatrix v).cofactor (finFourCompl i j).1 (finFourCompl i j).1 *
          (edgeMatrix v).cofactor (finFourCompl i j).2 (finFourCompl i j).2) :=
  cos_dihedralAngle_eq_neg_cofactor_div hv _ _
end EdgeDihedral
/-- Lorentz-isometry invariance of `edgeDihedralAngle` (unconditionally). -/
@[simp] theorem edgeDihedralAngle_hyperboloidMap
    {L : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x)
    (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin 3)))
      (futureCone (EuclideanSpace ℝ (Fin 3))))
    (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))) (i j : Fin 4) :
    edgeDihedralAngle (fun k ↦ hyperboloidMap hq hL (v k)) i j = edgeDihedralAngle v i j := by
  rw [edgeDihedralAngle_def, edgeDihedralAngle_def, dihedralAngle_hyperboloidMap]

private noncomputable def normalScale {n : ℕ}
    (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))) (i : Fin (n + 1)) : ℝ :=
  (Real.sqrt (-(edgeMatrix v)⁻¹ i i))⁻¹

private lemma normalScale_pos {n : ℕ} (hn : 1 ≤ n)
    {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))}
    (hv : IsNondegenerateSimplex v) (i : Fin (n + 1)) : 0 < normalScale v i :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_inv_edgeMatrix_diag_pos hn hv i))

private lemma faceGramMatrix_eq_neg_diag_inv_edgeMatrix {n : ℕ}
    {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))} (hv : IsNondegenerateSimplex v) :
    faceGramMatrix v =
      -(Matrix.diagonal (normalScale v) * (edgeMatrix v)⁻¹ * Matrix.diagonal (normalScale v)) := by
  ext i j; rw [faceGramMatrix_apply, faceNormal_def, faceNormal_def]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_dualVec_dualVec hv,
    Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (Real.sqrt (-(edgeMatrix v)⁻¹ j j))⁻¹ *
      ((Real.sqrt (-(edgeMatrix v)⁻¹ i i))⁻¹ * (-(edgeMatrix v)⁻¹ i j)) =
    -(normalScale v i * (edgeMatrix v)⁻¹ i j * normalScale v j)
  unfold normalScale; ring

private lemma inv_faceGramMatrix_eq {n : ℕ} (hn : 1 ≤ n)
    {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))} (hv : IsNondegenerateSimplex v) :
    (faceGramMatrix v)⁻¹ = -(Matrix.diagonal (fun i ↦ (normalScale v i)⁻¹) * edgeMatrix v *
        Matrix.diagonal (fun i ↦ (normalScale v i)⁻¹)) := by
  have hunitE := isUnit_iff_ne_zero.mpr (isNondegenerateSimplex_iff_det_edgeMatrix_ne_zero.mp hv)
  have hd : Matrix.diagonal (normalScale v) *
      Matrix.diagonal (fun i ↦ (normalScale v i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (normalScale_pos hn hv i).ne'
  refine inv_eq_right_inv ?_; rw [faceGramMatrix_eq_neg_diag_inv_edgeMatrix hv, neg_mul_neg]
  calc _ = Matrix.diagonal (normalScale v) * (edgeMatrix v)⁻¹ *
          (Matrix.diagonal (normalScale v) * Matrix.diagonal (fun i ↦ (normalScale v i)⁻¹)) *
          (edgeMatrix v * Matrix.diagonal (fun i ↦ (normalScale v i)⁻¹)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (normalScale v) * ((edgeMatrix v)⁻¹ * edgeMatrix v) *
          Matrix.diagonal (fun i ↦ (normalScale v i)⁻¹) := by
          rw [hd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hunitE, Matrix.mul_one, hd]
section PolarThree
variable {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
/-- **Determinant of the face Gram matrix** of a nondegenerate hyperbolic tetrahedron:
`det G = (det E) ^ 3 / (c₀₀ * c₁₁ * c₂₂ * c₃₃)`. -/
theorem det_faceGramMatrix_eq (hv : IsNondegenerateSimplex v) :
    (faceGramMatrix v).det = (edgeMatrix v).det ^ 3 /
      ((edgeMatrix v).cofactor 0 0 * (edgeMatrix v).cofactor 1 1 *
        (edgeMatrix v).cofactor 2 2 * (edgeMatrix v).cofactor 3 3) := by
  have hdet_ne : (edgeMatrix v).det ≠ 0 := (det_edgeMatrix_neg_iff.mp hv).ne
  have hc_pos (i : Fin 4) := cofactor_edgeMatrix_diag_pos_three hv i
  rw [faceGramMatrix_eq_neg_diag_inv_edgeMatrix hv, det_neg, Fintype.card_fin,
    show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul, det_mul, det_mul, det_diagonal,
    det_nonsing_inv, Ring.inverse_eq_inv']
  have hsq (i : Fin 4) :
      normalScale v i ^ 2 = -(edgeMatrix v).det / (edgeMatrix v).cofactor i i := by
    dsimp only [normalScale]
    rw [inv_pow, Real.sq_sqrt (neg_inv_edgeMatrix_diag_pos (by decide : 1 ≤ 3) hv i).le,
      neg_inv_edgeMatrix_eq_cofactor_div]; field_simp [hdet_ne, (hc_pos i).ne']
  have hprod : (∏ i : Fin 4, normalScale v i) * (∏ i : Fin 4, normalScale v i) =
      ∏ i : Fin 4, (-(edgeMatrix v).det / (edgeMatrix v).cofactor i i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (sq (normalScale v i)).symm.trans (hsq i)
  rw [show (∏ i : Fin 4, normalScale v i) * (edgeMatrix v).det⁻¹ * ∏ i : Fin 4, normalScale v i =
      ((∏ i : Fin 4, normalScale v i) * ∏ i : Fin 4, normalScale v i) *
        (edgeMatrix v).det⁻¹ by ring, hprod, Fin.prod_univ_four]
  field_simp [hdet_ne, (hc_pos 0).ne', (hc_pos 1).ne', (hc_pos 2).ne', (hc_pos 3).ne']

/-- For a nondegenerate hyperbolic tetrahedron, `(faceGramMatrix v).det < 0`. -/
theorem det_faceGramMatrix_neg (hv : IsNondegenerateSimplex v) : (faceGramMatrix v).det < 0 := by
  rw [det_faceGramMatrix_eq hv]; have h (i : Fin 4) := cofactor_edgeMatrix_diag_pos_three hv i
  exact div_neg_of_neg_of_pos (Odd.pow_neg (by decide) (det_edgeMatrix_neg_iff.mp hv))
    (by have := h 0; have := h 1; have := h 2; have := h 3; positivity)

private lemma cofactor_faceGramMatrix_eq_three (hv : IsNondegenerateSimplex v) (i j : Fin 4) :
    (faceGramMatrix v).cofactor i j =
      -(faceGramMatrix v).det * (normalScale v i)⁻¹ * (normalScale v j)⁻¹ * edgeMatrix v i j := by
  have hcof : (faceGramMatrix v).cofactor = (faceGramMatrix v).det • (faceGramMatrix v)⁻¹ := by
    rw [inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ (det_faceGramMatrix_neg hv).ne,
      one_smul, Matrix.cofactor_eq_adjugate_of_isSymm (isSymm_faceGramMatrix v)]
  rw [hcof, inv_faceGramMatrix_eq (by decide : 1 ≤ 3) hv, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]; ring

/-- **Positivity of all cofactors of `faceGramMatrix`** for a nondegenerate tetrahedron. -/
theorem cofactor_faceGramMatrix_pos (hv : IsNondegenerateSimplex v) (i j : Fin 4) :
    0 < (faceGramMatrix v).cofactor i j := by
  rw [cofactor_faceGramMatrix_eq_three hv i j]
  have := neg_pos.mpr (det_faceGramMatrix_neg hv)
  have := inv_pos.mpr (normalScale_pos (by decide : 1 ≤ 3) hv i)
  have := inv_pos.mpr (normalScale_pos (by decide : 1 ≤ 3) hv j)
  have := lt_of_lt_of_le zero_lt_one (one_le_edgeMatrix v i j); positivity

/-- **Polar duality (`n = 3`)**: the edge matrix of a nondegenerate hyperbolic tetrahedron is
recovered from the cofactors of its face Gram matrix by
`E i j = G.cofactor i j / √(G.cofactor i i * G.cofactor j j)`. -/
theorem edgeMatrix_eq_cofactor_faceGramMatrix (hv : IsNondegenerateSimplex v) (i j : Fin 4) :
    edgeMatrix v i j = (faceGramMatrix v).cofactor i j /
      Real.sqrt ((faceGramMatrix v).cofactor i i * (faceGramMatrix v).cofactor j j) := by
  have := neg_pos.mpr (det_faceGramMatrix_neg hv)
  have := inv_pos.mpr (normalScale_pos (by decide : 1 ≤ 3) hv i)
  have := inv_pos.mpr (normalScale_pos (by decide : 1 ≤ 3) hv j)
  rw [cofactor_faceGramMatrix_eq_three hv i j, cofactor_faceGramMatrix_eq_three hv i i,
    cofactor_faceGramMatrix_eq_three hv j j, edgeMatrix_diag, edgeMatrix_diag, mul_one, mul_one]
  set s : ℝ := -(faceGramMatrix v).det * (normalScale v i)⁻¹ * (normalScale v j)⁻¹
  have hs : 0 < s := by positivity
  rw [show (-(faceGramMatrix v).det * (normalScale v i)⁻¹ * (normalScale v i)⁻¹) *
      (-(faceGramMatrix v).det * (normalScale v j)⁻¹ * (normalScale v j)⁻¹) = s ^ 2 by
    dsimp only [s]; ring, Real.sqrt_sq hs.le]
  exact (mul_div_cancel_left₀ (edgeMatrix v i j) hs.ne').symm
end PolarThree
end PolarDuality

/-! ### 5. Lorentz congruence rigidity (`O^+(1, n)`) -/
section Rigidity
private lemma lorentzForm_neg_of_mem_futureCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : ℝ × E}
    (hx : x ∈ futureCone E) (hy : y ∈ futureCone E) : lorentzForm x y < 0 := by
  rw [TauCeti.mem_futureCone] at hx hy; have := real_inner_le_norm x.2 y.2
  have := mul_lt_mul'' hx hy (norm_nonneg _) (norm_nonneg _); rw [lorentzForm_apply]; linarith

/-- **Lorentz congruence rigidity (`O^+(1, n)`)**: if `v` is a nondegenerate hyperbolic `n`-simplex
and `edgeMatrix v = edgeMatrix w`, there exists a unique continuous linear map `L` preserving
`minkowskiNormSq` and `futureCone` such that `hyperboloidMap hq hL (v i) = w i` for all `i`. -/
theorem existsUnique_lorentz_of_edgeMatrix_eq {n : ℕ}
    {v w : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))}
    (hv : IsNondegenerateSimplex v) (hE : edgeMatrix v = edgeMatrix w) :
    ∃! L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n),
      ∃ (hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x)
        (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin n)))
          (futureCone (EuclideanSpace ℝ (Fin n)))),
        ∀ i, hyperboloidMap hq hL (v i) = w i := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfinrank : Module.finrank ℝ (ℝ × E) = Fintype.card (Fin (n + 1)) := by
    rw [LinearEquiv.finrank_eq (ambientCoordEquiv n), Module.finrank_fin_fun, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hv hfinrank.symm
  have hb (i : Fin (n + 1)) : b i = (v i : ℝ × E) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv hfinrank.symm) i
  let L : (ℝ × E) →L[ℝ] (ℝ × E) := (b.constr ℝ (fun i ↦ (w i : ℝ × E))).toContinuousLinearMap
  have hLv (i : Fin (n + 1)) : L (v i : ℝ × E) = (w i : ℝ × E) := by
    change (b.constr ℝ (fun k ↦ (w k : ℝ × E))) (v i : ℝ × E) = _; rw [← hb i]
    exact b.constr_basis ℝ _ i
  have hform_basis (i j : Fin (n + 1)) :
      lorentzForm (L (b i)) (L (b j)) = lorentzForm (b i) (b j) := by
    rw [hb i, hb j, hLv i, hLv j]; have hij := congrFun (congrFun hE i) j
    rw [edgeMatrix_eq_neg_lorentzForm, edgeMatrix_eq_neg_lorentzForm] at hij; linarith
  have hform (x y : ℝ × E) : lorentzForm (L x) (L y) = lorentzForm x y := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hform_basis j i]
  have hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x := fun x ↦ by
    have h := hform x x; rw [lorentzForm_self, lorentzForm_self] at h; linarith
  have hL : MapsTo L (futureCone E) (futureCone E) := fun x hx ↦ by
    have hmq : 0 < minkowskiNormSq (L x) := by rw [hq x]; exact minkowskiNormSq_pos hx
    have hneg : lorentzForm (L x) (w 0 : ℝ × E) < 0 := by
      rw [← hLv 0, hform]
      exact lorentzForm_neg_of_mem_futureCone hx (hyperboloid_subset_futureCone (v 0).property)
    have hsq : ‖(L x).2‖ ^ 2 < (L x).1 ^ 2 := by rw [minkowskiNormSq_def] at hmq; linarith
    have habs : ‖(L x).2‖ < |(L x).1| :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).mp
        (by simpa [sq_abs] using hsq)
    have hpos : 0 < (L x).1 := by
      by_contra hle; push Not at hle
      have hcontra := lorentzForm_neg_of_mem_futureCone
        (show (-(L x).1, -(L x).2) ∈ futureCone E by
          rw [TauCeti.mem_futureCone, norm_neg]; rwa [abs_of_nonpos hle] at habs)
        (hyperboloid_subset_futureCone (w 0).property)
      rw [lorentzForm_apply] at hcontra hneg; simp only [inner_neg_left, neg_mul] at hcontra
      linarith
    rw [TauCeti.mem_futureCone]; rwa [abs_of_pos hpos] at habs
  refine ⟨L, ⟨hq, hL, fun i ↦ Subtype.ext (by rw [coe_hyperboloidMap_apply, hLv i])⟩, ?_⟩
  rintro M ⟨hqM, hLM, hM⟩
  have heq : M.toLinearMap = L.toLinearMap := b.ext fun i ↦ by
    rw [hb i]; change M (v i : ℝ × E) = L (v i : ℝ × E)
    rw [hLv i, ← coe_hyperboloidMap_apply hqM hLM (v i), hM i]
  exact ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun heq x

/-- Two hyperbolic `n`-simplices, the first nondegenerate, are Lorentz-congruent iff they have
the same edge matrix. -/
theorem exists_hyperboloidMap_iff_edgeMatrix_eq {n : ℕ}
    {v w : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))} (hv : IsNondegenerateSimplex v) :
    (∃ (L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))
        (hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x)
        (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin n)))
          (futureCone (EuclideanSpace ℝ (Fin n)))),
        ∀ i, hyperboloidMap hq hL (v i) = w i) ↔ edgeMatrix v = edgeMatrix w :=
  ⟨fun ⟨_, hq, hL, hmap⟩ ↦ by
      rw [← (funext hmap : (fun i ↦ hyperboloidMap hq hL (v i)) = w), edgeMatrix_hyperboloidMap],
    fun hE ↦ let ⟨L, ⟨hq, hL, hmap⟩, _⟩ := existsUnique_lorentz_of_edgeMatrix_eq hv hE
      ⟨L, hq, hL, hmap⟩⟩

/-- Nondegenerate tetrahedra have equal face Gram matrices iff equal edge matrices. -/
theorem faceGramMatrix_eq_iff_edgeMatrix_eq
    {v w : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hv : IsNondegenerateSimplex v) (hw : IsNondegenerateSimplex w) :
    faceGramMatrix v = faceGramMatrix w ↔ edgeMatrix v = edgeMatrix w :=
  ⟨fun hG ↦ by ext i j; rw [edgeMatrix_eq_cofactor_faceGramMatrix hv,
      edgeMatrix_eq_cofactor_faceGramMatrix hw, hG],
    fun hE ↦ by ext i j; rw [faceGramMatrix_eq_cofactor_div_three hv,
      faceGramMatrix_eq_cofactor_div_three hw, hE]⟩

/-- For nondegenerate hyperbolic tetrahedra, Lorentz congruence, equality of edge matrices, and
equality of face Gram matrices are all equivalent. -/
theorem congruent_iff_edgeMatrix_eq_iff_faceGramMatrix_eq
    {v w : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hv : IsNondegenerateSimplex v) (hw : IsNondegenerateSimplex w) :
    ((∃ (L : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))
        (hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x)
        (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin 3)))
          (futureCone (EuclideanSpace ℝ (Fin 3)))),
        ∀ i, hyperboloidMap hq hL (v i) = w i) ↔ edgeMatrix v = edgeMatrix w) ∧
      (faceGramMatrix v = faceGramMatrix w ↔ edgeMatrix v = edgeMatrix w) :=
  ⟨exists_hyperboloidMap_iff_edgeMatrix_eq hv, faceGramMatrix_eq_iff_edgeMatrix_eq hv hw⟩
end Rigidity

/-! ### 6. Canonical positive and negative witnesses -/
section Witnesses
private lemma orthogonalSimplex_zero_mem (n : ℕ) :
    ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈ hyperboloid (EuclideanSpace ℝ (Fin n)) := by
  rw [mem_hyperboloid, minkowskiNormSq_def]; simp

private lemma orthogonalSimplex_succ_mem {n : ℕ} (k : Fin n) :
    ((5 / 4 : ℝ), (3 / 4 : ℝ) • EuclideanSpace.single k (1 : ℝ)) ∈
      hyperboloid (EuclideanSpace ℝ (Fin n)) := by
  rw [mem_hyperboloid, minkowskiNormSq_def]
  exact ⟨by norm_num, by rw [norm_smul, EuclideanSpace.single, PiLp.norm_single]; norm_num⟩

/-- Canonical rational right-corner hyperbolic `n`-simplex: `v 0 = (1, 0)`,
`v (k + 1) = (5/4, (3/4) • eₖ)`. -/
noncomputable def orthogonalSimplex (n : ℕ) :
    Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)) :=
  Fin.cons ⟨(1, 0), orthogonalSimplex_zero_mem n⟩
    (fun k ↦ ⟨(5 / 4, (3 / 4 : ℝ) • EuclideanSpace.single k 1), orthogonalSimplex_succ_mem k⟩)

@[simp, grind =] lemma orthogonalSimplex_zero (n : ℕ) :
    (orthogonalSimplex n 0 : ℝ × EuclideanSpace ℝ (Fin n)) = (1, 0) := by simp [orthogonalSimplex]

@[simp, grind =] lemma orthogonalSimplex_succ (n : ℕ) (k : Fin n) :
    (orthogonalSimplex n k.succ : ℝ × EuclideanSpace ℝ (Fin n)) =
      (5 / 4, (3 / 4 : ℝ) • EuclideanSpace.single k 1) := by simp [orthogonalSimplex]

/-- Determinant of `vertexCoordMatrix (orthogonalSimplex n)` equals `(3 / 4) ^ n`. -/
theorem det_vertexCoordMatrix_orthogonalSimplex (n : ℕ) :
    (vertexCoordMatrix (orthogonalSimplex n)).det = (3 / 4 : ℝ) ^ n := by
  have hlow : (vertexCoordMatrix (orthogonalSimplex n)).BlockTriangular
      (fun i : Fin (n + 1) ↦ OrderDual.toDual i) := fun i j hij ↦ by
    have hlt : i < j := hij
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact (lt_irrefl 0 hlt).elim
      | succ _ => simp [vertexCoordMatrix_apply, ambientCoord_succ]
    | succ _ => induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hlt).elim
      | succ _ => simp [vertexCoordMatrix_apply, ambientCoord_succ, EuclideanSpace.single,
          (Fin.succ_lt_succ_iff.mp hlt).ne']
  rw [Matrix.det_of_isLowerTriangular (vertexCoordMatrix (orthogonalSimplex n)) hlow,
    Fin.prod_univ_succ, show vertexCoordMatrix (orthogonalSimplex n) 0 0 = 1 by simp, one_mul,
    Finset.prod_congr rfl fun k _ ↦ show vertexCoordMatrix (orthogonalSimplex n) k.succ k.succ =
      3 / 4 by simp [EuclideanSpace.single],
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `orthogonalSimplex n` is nondegenerate for every dimension `n : ℕ`. -/
theorem isNondegenerateSimplex_orthogonalSimplex (n : ℕ) :
    IsNondegenerateSimplex (orthogonalSimplex n) := by
  rw [isNondegenerateSimplex_iff_det_ne_zero, det_vertexCoordMatrix_orthogonalSimplex]
  exact pow_ne_zero n (by norm_num)

private lemma edgeMatrix_orthogonalSimplex_zero_succ {n : ℕ} (k : Fin n) :
    edgeMatrix (orthogonalSimplex n) 0 k.succ = 5 / 4 := by
  rw [edgeMatrix_eq_neg_lorentzForm, orthogonalSimplex_zero, orthogonalSimplex_succ,
    lorentzForm_apply]; simp

private lemma edgeMatrix_orthogonalSimplex_succ_succ {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    edgeMatrix (orthogonalSimplex n) j.succ k.succ = 25 / 16 := by
  rw [edgeMatrix_eq_neg_lorentzForm, orthogonalSimplex_succ, orthogonalSimplex_succ,
    lorentzForm_apply, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single, hjk]; norm_num

/-- Explicit edge matrix of `orthogonalSimplex 3`. -/
theorem edgeMatrix_orthogonalSimplex_three :
    edgeMatrix (orthogonalSimplex 3) =
      Matrix.unitDiagSymm4 (5 / 4) (5 / 4) (5 / 4) (25 / 16) (25 / 16) (25 / 16) := by
  rw [edgeMatrix_eq_unitDiagSymm4, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    edgeMatrix_orthogonalSimplex_zero_succ (0 : Fin 3),
    edgeMatrix_orthogonalSimplex_zero_succ (1 : Fin 3),
    edgeMatrix_orthogonalSimplex_zero_succ (2 : Fin 3),
    edgeMatrix_orthogonalSimplex_succ_succ (by decide : (0 : Fin 3) ≠ 1),
    edgeMatrix_orthogonalSimplex_succ_succ (by decide : (0 : Fin 3) ≠ 2),
    edgeMatrix_orthogonalSimplex_succ_succ (by decide : (1 : Fin 3) ≠ 2)]

/-- Exact determinant of `edgeMatrix (orthogonalSimplex 3)`. -/
theorem det_edgeMatrix_orthogonalSimplex_three :
    (edgeMatrix (orthogonalSimplex 3)).det = -(729 / 4096) := by
  rw [det_edgeMatrix, det_vertexCoordMatrix_orthogonalSimplex]; norm_num

/-- Explicit face Gram matrix of `orthogonalSimplex 3`: faces `1, 2, 3` meet pairwise
orthogonally while face `0` meets each of them with cosine `√(25 / 66)`. -/
theorem faceGramMatrix_orthogonalSimplex_three :
    faceGramMatrix (orthogonalSimplex 3) = Matrix.unitDiagSymm4 (-Real.sqrt (25 / 66))
      (-Real.sqrt (25 / 66)) (-Real.sqrt (25 / 66)) 0 0 0 := by
  have hv := isNondegenerateSimplex_orthogonalSimplex 3
  have hratio : -(405 / 1024 : ℝ) / (Real.sqrt 216513 / Real.sqrt 524288) =
      -(Real.sqrt 25 / Real.sqrt 66) := by
    rw [neg_div]; congr 1; refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [div_pow]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  rw [faceGramMatrix_eq_unitDiagSymm4 hv, faceGramMatrix_eq_cofactor_div_three hv,
    faceGramMatrix_eq_cofactor_div_three hv, faceGramMatrix_eq_cofactor_div_three hv,
    faceGramMatrix_eq_cofactor_div_three hv, faceGramMatrix_eq_cofactor_div_three hv,
    faceGramMatrix_eq_cofactor_div_three hv, edgeMatrix_orthogonalSimplex_three,
    Matrix.cofactor_unitDiagSymm4_zero_zero, Matrix.cofactor_unitDiagSymm4_one_one,
    Matrix.cofactor_unitDiagSymm4_two_two, Matrix.cofactor_unitDiagSymm4_three_three,
    Matrix.cofactor_unitDiagSymm4_zero_one, Matrix.cofactor_unitDiagSymm4_zero_two,
    Matrix.cofactor_unitDiagSymm4_zero_three, Matrix.cofactor_unitDiagSymm4_one_two,
    Matrix.cofactor_unitDiagSymm4_one_three, Matrix.cofactor_unitDiagSymm4_two_three]
  congr 1 <;> first | (norm_num; exact hratio) | norm_num

/-- Negative witness: for `n ≥ 1`, any constant vertex tuple `fun _ ↦ p` is degenerate. -/
theorem not_isNondegenerateSimplex_const {n : ℕ} (hn : 1 ≤ n)
    (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    ¬ IsNondegenerateSimplex (fun _ : Fin (n + 1) ↦ p) := fun hv ↦
  (show (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ by simp) (hv.injective rfl)

/-- Negative witness at `HyperboloidSpace.origin` (`n ≥ 1`): the constant tuple is degenerate. -/
theorem not_isNondegenerateSimplex_const_origin {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsNondegenerateSimplex (fun _ : Fin (n + 1) ↦ (HyperboloidSpace.origin :
      HyperboloidSpace (EuclideanSpace ℝ (Fin n))).toHyperboloid) :=
  not_isNondegenerateSimplex_const hn _
end Witnesses
end TauCeti.Hyperboloid
