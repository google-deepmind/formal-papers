module

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.RepresentationTheory.Irreducible

import PaperLib.FieldTheory.Minpoly.Charpoly
import PaperLib.RepresentationTheory.Character.GroupFourier
import Mathlib.Analysis.Matrix.PosDef

/-!
# Babai's Spectrum Theorem for Cayley Graphs and Non-Abelian Eigenvalue Multiplicities

L. Babai's (1979) spectral theory of weighted Cayley matrices and undirected Cayley graphs over
arbitrary finite groups, developed in canonical `Matrix` and `SimpleGraph` namespaces:

1. **Regular permutation matrices, weighted Cayley matrices, and `SimpleGraph.mulCayley` bridge**:
   `Matrix.leftRegularPermMatrix`, `Matrix.rightRegularPermMatrix`, `Matrix.invPermMatrix`,
   `Matrix.leftCayleyMatrix`, `Matrix.rightCayleyMatrix`, regular-basis expansions, unitary
   conjugation via `Equiv.inv G` / `Matrix.invPermMatrix`, Hermitian characterization
   `∀ g, w g⁻¹ = star (w g)`, and identification of `(SimpleGraph.mulCayley S).adjMatrix ℂ`
   (`S = S⁻¹`, `1 ∉ S`) with `Matrix.rightCayleyMatrix (S.indicator 1)`.
2. **Weyl unitary averaging and complete unitary irreducible matrix representations**:
   positive-definite `G`-averaged Gram matrix `Matrix.weylGramMatrix`, spectral square-root
   conjugator `Matrix.weylUnitaryConj`, unitarized homomorphism `Matrix.unitarizeMatrixHom`, and
   pairwise inequivalent unitary irreducible matrix representations `(Matrix.unitaryIrrepDeg G,
   Matrix.unitaryIrrepHom G)` indexed by `ConjClasses G` with `1 ≤ d C`, `∑ C, d C ^ 2 = |G|`,
   and matrix-entry Schur orthogonality.
3. **Babai's block-diagonalization, characteristic polynomial factorization, and scalar
   diagonalization**:
   Fourier blocks `Matrix.cayleyFourierBlock`, Peter–Weyl synthesis matrices
   `Matrix.peterWeylMatrix` and `Matrix.rightPeterWeylMatrix`, block-diagonalization via
   `Matrix.sigmaBlockDiagonal` (`Matrix.fromSigmaBlocks`), characteristic polynomial factorization
   `∏ C, (M_C(w)).charpoly ^ (d C)`, unitary scalar diagonalization in `Matrix.unitaryGroup G ℂ`,
   and algebraic and Euclidean-eigenspace multiplicity bounds `≥ d C`.
4. **Non-abelian repeated-eigenvalue corollary and concrete witnesses**:
   `IsMulCommutative G ↔ ∀ C, d C = 1`, `¬ IsMulCommutative G ↔ ∃ C, 2 ≤ d C`, universal existence
   of a real eigenvalue `θ : ℝ` of algebraic and geometric multiplicity `≥ 2` for every Hermitian
   Cayley matrix and symmetric loop-free Cayley graph on a finite non-abelian group, active witness
   on `Equiv.Perm (Fin 3)`, and sharpness counterexample on `Multiplicative (ZMod 2)`.

## Main declarations

- `Matrix.leftRegularPermMatrix`, `Matrix.rightRegularPermMatrix`, `Matrix.invPermMatrix`,
  `Matrix.leftCayleyMatrix`, `Matrix.rightCayleyMatrix`, `Matrix.leftCayleyMatrix_eq_sum`,
  `Matrix.rightCayleyMatrix_eq_sum`, `Matrix.reindex_inv_rightCayleyMatrix`,
  `Matrix.isHermitian_leftCayleyMatrix_iff`, `Matrix.isHermitian_rightCayleyMatrix_iff`,
  `SimpleGraph.adjMatrix_mulCayley_eq_rightCayleyMatrix`,
  `SimpleGraph.adjMatrix_mulCayley_eq_sum_rightRegularPermMatrix`,
  `SimpleGraph.reindex_inv_adjMatrix_mulCayley`.
- `Matrix.weylGramMatrix`, `Matrix.posDef_weylGramMatrix`, `Matrix.weylUnitaryConj`,
  `Matrix.unitarizeMatrixHom`, `Matrix.unitarizeMatrixHom_mem_unitaryGroup`,
  `Matrix.unitaryIrrepDeg`, `Matrix.unitaryIrrepHom`, `Matrix.one_le_unitaryIrrepDeg`,
  `Matrix.sum_unitaryIrrepDeg_sq`, `Matrix.unitaryIrrepHom_mem_unitaryGroup`,
  `Matrix.unitaryIrrepEuclidean`, `Matrix.schur_orthogonality_unitaryIrrepHom`.
- `Matrix.cayleyFourierBlock`, `Matrix.sigmaBlockDiagonal`, `Matrix.peterWeylMatrix`,
  `Matrix.rightPeterWeylMatrix`, `Matrix.conjTranspose_peterWeylMatrix_mul_leftCayleyMatrix_mul`,
  `Matrix.conjTranspose_rightPeterWeylMatrix_mul_rightCayleyMatrix_mul`,
  `Matrix.charpoly_leftCayleyMatrix`, `Matrix.charpoly_rightCayleyMatrix`,
  `Matrix.roots_charpoly_leftCayleyMatrix`, `Matrix.roots_charpoly_rightCayleyMatrix`,
  `Matrix.peterWeylEquiv`, `Matrix.leftCayleyEigenUnitary`, `Matrix.rightCayleyEigenUnitary`,
  `Matrix.conjTranspose_leftCayleyEigenUnitary_mul`,
  `Matrix.conjTranspose_rightCayleyEigenUnitary_mul`,
  `Matrix.IsHermitian.finrank_ker_toEuclideanLin_sub_eq_count_roots`,
  `Matrix.unitaryIrrepDeg_le_count_roots_leftCayleyMatrix`,
  `Matrix.unitaryIrrepDeg_le_finrank_ker_leftCayleyMatrix`,
  `SimpleGraph.conjTranspose_rightPeterWeylMatrix_mul_adjMatrix_mulCayley_mul`,
  `SimpleGraph.charpoly_adjMatrix_mulCayley_complex`, `SimpleGraph.mulCayleyEigenUnitary`,
  `SimpleGraph.conjTranspose_mulCayleyEigenUnitary_mul`,
  `SimpleGraph.unitaryIrrepDeg_le_finrank_ker_adjMatrix_mulCayley`.
- `Matrix.isMulCommutative_iff_forall_unitaryIrrepDeg_eq_one`,
  `Matrix.not_isMulCommutative_iff_exists_two_le_unitaryIrrepDeg`,
  `Matrix.exists_two_le_unitaryIrrepDeg_of_not_isMulCommutative`,
  `Matrix.exists_repeated_eigenvalue_leftCayleyMatrix`,
  `Matrix.exists_repeated_eigenvalue_rightCayleyMatrix`,
  `SimpleGraph.exists_repeated_eigenvalue_mulCayley`,
  `SimpleGraph.not_isMulCommutative_perm_fin_three`, `SimpleGraph.permFinThreeSwapSet`,
  `SimpleGraph.exists_repeated_eigenvalue_mulCayley_perm_fin_three`,
  `SimpleGraph.zmodTwoGenSet`,
  `SimpleGraph.forall_eigenvalue_multiplicity_le_one_mulCayley_zmod_two`.

## References

* Luke Levine, Jessy Jacob Mesapam, Benjamin Mustico, Christino Tamon, Gabriel Tucker, et al.,
  *Uniform Mixing in Chiral Quantum Walks*, arXiv:2605.04414 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Polynomial

/-! ### 1. Regular Permutation Matrices and Weighted Cayley Matrices -/

namespace Matrix

section RegularPermMatrices
variable {G : Type*} [Group G] [DecidableEq G]

/-- The left-regular permutation matrix $L(g)_{x, y} = \mathbf{1}_{x = g y}$ in $M_G(\mathbb{C})$.
-/
def leftRegularPermMatrix (g : G) : Matrix G G ℂ := Matrix.of fun x y ↦ if x = g * y then 1 else 0

/-- Definitional expansion of `Matrix.leftRegularPermMatrix`. -/
theorem leftRegularPermMatrix_def (g : G) :
    leftRegularPermMatrix g = Matrix.of fun x y ↦ if x = g * y then 1 else 0 := by rfl

@[simp, grind =] theorem leftRegularPermMatrix_apply (g x y : G) :
    leftRegularPermMatrix g x y = if x = g * y then 1 else 0 := by rfl

@[simp, grind =] theorem leftRegularPermMatrix_one : leftRegularPermMatrix (1 : G) = 1 := by
  ext x y; simp [Matrix.one_apply]

@[simp, grind =] theorem transpose_leftRegularPermMatrix (g : G) :
    (leftRegularPermMatrix g)ᵀ = leftRegularPermMatrix g⁻¹ := by
  ext x y; simp only [transpose_apply, leftRegularPermMatrix_apply]
  exact if_congr ⟨fun h ↦ by rw [h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
    rfl rfl

@[simp, grind =] theorem conjTranspose_leftRegularPermMatrix (g : G) :
    (leftRegularPermMatrix g)ᴴ = leftRegularPermMatrix g⁻¹ := by
  ext x y; rw [conjTranspose_apply, leftRegularPermMatrix_apply, leftRegularPermMatrix_apply]
  have hiff : y = g * x ↔ x = g⁻¹ * y :=
    ⟨fun h ↦ by rw [h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
  rw [if_congr hiff rfl rfl]; split_ifs <;> simp

/-- The right-regular permutation matrix $R(g)_{x, y} = \mathbf{1}_{x g = y}$ in
$M_G(\mathbb{C})$. -/
def rightRegularPermMatrix (g : G) : Matrix G G ℂ := Matrix.of fun x y ↦ if x * g = y then 1 else 0

/-- Definitional expansion of `Matrix.rightRegularPermMatrix`. -/
theorem rightRegularPermMatrix_def (g : G) :
    rightRegularPermMatrix g = Matrix.of fun x y ↦ if x * g = y then 1 else 0 := by rfl

@[simp, grind =] theorem rightRegularPermMatrix_apply (g x y : G) :
    rightRegularPermMatrix g x y = if x * g = y then 1 else 0 := by rfl

@[simp, grind =] theorem rightRegularPermMatrix_one : rightRegularPermMatrix (1 : G) = 1 := by
  ext x y; simp [Matrix.one_apply]

/-- Reindexing `rightRegularPermMatrix g` along `Equiv.inv G` yields `leftRegularPermMatrix g`. -/
@[grind =] theorem reindex_inv_rightRegularPermMatrix (g : G) :
    Matrix.reindex (Equiv.inv G) (Equiv.inv G) (rightRegularPermMatrix g) =
      leftRegularPermMatrix g := by
  ext x y
  simp only [reindex_apply, Equiv.inv_symm, submatrix_apply, Equiv.inv_apply,
    rightRegularPermMatrix_apply, leftRegularPermMatrix_apply]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]; group⟩ rfl rfl
  have hy : y = g⁻¹ * x := by rw [← inv_inv y, ← h]; group
  rw [hy, mul_inv_cancel_left]

/-- Reindexing `leftRegularPermMatrix g` along `Equiv.inv G` yields `rightRegularPermMatrix g`. -/
@[grind =] theorem reindex_inv_leftRegularPermMatrix (g : G) :
    Matrix.reindex (Equiv.inv G) (Equiv.inv G) (leftRegularPermMatrix g) =
      rightRegularPermMatrix g := by
  ext x y; rw [← reindex_inv_rightRegularPermMatrix g]; simp

@[simp, grind =] theorem transpose_rightRegularPermMatrix (g : G) :
    (rightRegularPermMatrix g)ᵀ = rightRegularPermMatrix g⁻¹ := by
  ext x y; simp only [transpose_apply, rightRegularPermMatrix_apply]
  exact if_congr ⟨fun h ↦ by rw [← h, mul_inv_cancel_right],
    fun h ↦ by rw [← h, inv_mul_cancel_right]⟩ rfl rfl

@[simp, grind =] theorem conjTranspose_rightRegularPermMatrix (g : G) :
    (rightRegularPermMatrix g)ᴴ = rightRegularPermMatrix g⁻¹ := by
  ext x y; rw [conjTranspose_apply, rightRegularPermMatrix_apply, rightRegularPermMatrix_apply]
  have hiff : y * g = x ↔ x * g⁻¹ = y :=
    ⟨fun h ↦ by rw [← h, mul_inv_cancel_right], fun h ↦ by rw [← h, inv_mul_cancel_right]⟩
  rw [if_congr hiff rfl rfl]; split_ifs <;> simp

variable (G) in
/-- Group-inversion permutation matrix $J_{x, y} = \mathbf{1}_{x^{-1} = y}$ in $M_G(\mathbb{C})$. -/
def invPermMatrix : Matrix G G ℂ := Matrix.of fun x y ↦ if x⁻¹ = y then 1 else 0

/-- Definitional expansion of `Matrix.invPermMatrix`. -/
theorem invPermMatrix_def : invPermMatrix G = Matrix.of fun x y ↦ if x⁻¹ = y then 1 else 0 := by
  rfl

@[simp, grind =] theorem invPermMatrix_apply (x y : G) :
    invPermMatrix G x y = if x⁻¹ = y then 1 else 0 := by rfl

@[simp, grind =] theorem transpose_invPermMatrix : (invPermMatrix G)ᵀ = invPermMatrix G := by
  ext x y; simp only [transpose_apply, invPermMatrix_apply]
  exact if_congr ⟨fun h ↦ by rw [← h, inv_inv], fun h ↦ by rw [← h, inv_inv]⟩ rfl rfl

@[simp, grind =] theorem conjTranspose_invPermMatrix : (invPermMatrix G)ᴴ = invPermMatrix G := by
  ext x y; rw [conjTranspose_apply, invPermMatrix_apply, invPermMatrix_apply]
  have hiff : y⁻¹ = x ↔ x⁻¹ = y := ⟨fun h ↦ by rw [← h, inv_inv], fun h ↦ by rw [← h, inv_inv]⟩
  rw [if_congr hiff rfl rfl]; split_ifs <;> simp
end RegularPermMatrices

section RegularPermFintype
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Multiplicativity of left-regular permutation matrices: `L(g * h) = L(g) * L(h)`. -/
theorem leftRegularPermMatrix_mul (g h : G) :
    leftRegularPermMatrix (g * h) = leftRegularPermMatrix g * leftRegularPermMatrix h := by
  ext x y; rw [leftRegularPermMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (h * y)]
  · simp [mul_assoc]
  · intro z _ hz; simp [hz]
  · intro hy; exact absurd (Finset.mem_univ _) hy

/-- Every left-regular permutation matrix on a finite group is unitary. -/
theorem leftRegularPermMatrix_mem_unitaryGroup (g : G) :
    leftRegularPermMatrix g ∈ Matrix.unitaryGroup G ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_leftRegularPermMatrix,
    ← leftRegularPermMatrix_mul, inv_mul_cancel, leftRegularPermMatrix_one]

/-- Multiplicativity of right-regular permutation matrices: `R(g * h) = R(g) * R(h)`. -/
theorem rightRegularPermMatrix_mul (g h : G) :
    rightRegularPermMatrix (g * h) = rightRegularPermMatrix g * rightRegularPermMatrix h := by
  ext x y; rw [rightRegularPermMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (x * g)]
  · simp [mul_assoc]
  · intro z _ hz; simp [hz.symm]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Every right-regular permutation matrix on a finite group is unitary. -/
theorem rightRegularPermMatrix_mem_unitaryGroup (g : G) :
    rightRegularPermMatrix g ∈ Matrix.unitaryGroup G ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_rightRegularPermMatrix,
    ← rightRegularPermMatrix_mul, inv_mul_cancel, rightRegularPermMatrix_one]

@[simp, grind =] theorem invPermMatrix_mul_self : invPermMatrix G * invPermMatrix G = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single x⁻¹]
  · simp
  · intro z _ hz; simp [hz.symm]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- The group-inversion permutation matrix `invPermMatrix G` is unitary. -/
theorem invPermMatrix_mem_unitaryGroup : invPermMatrix G ∈ Matrix.unitaryGroup G ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_invPermMatrix,
    invPermMatrix_mul_self]

/-- Unitary conjugation by `invPermMatrix G` implements `Matrix.reindex (Equiv.inv G)`. -/
theorem conjTranspose_invPermMatrix_mul_mul (A : Matrix G G ℂ) :
    (invPermMatrix G)ᴴ * A * invPermMatrix G =
      Matrix.reindex (Equiv.inv G) (Equiv.inv G) A := by
  rw [conjTranspose_invPermMatrix]; ext x y
  rw [reindex_apply, Equiv.inv_symm, submatrix_apply, Matrix.mul_apply,
    Finset.sum_eq_single y⁻¹]
  · simp only [invPermMatrix_apply, inv_inv, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single x⁻¹]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · intro v _ hv; simp [show v⁻¹ ≠ y from fun h ↦ hv (by rw [← h, inv_inv])]
  · intro hy; exact absurd (Finset.mem_univ _) hy

/-- Unitary conjugation by `invPermMatrix G` carries `rightRegularPermMatrix g` to
`leftRegularPermMatrix g`. -/
theorem conjTranspose_invPermMatrix_mul_rightRegularPermMatrix_mul (g : G) :
    (invPermMatrix G)ᴴ * rightRegularPermMatrix g * invPermMatrix G =
      leftRegularPermMatrix g := by
  rw [conjTranspose_invPermMatrix_mul_mul, reindex_inv_rightRegularPermMatrix]
end RegularPermFintype

section CayleyMatrices
variable {G : Type*} [Group G]

/-- The left Cayley matrix $C_L(w)_{x, y} = w(x y^{-1})$ associated to $w : G \to \mathbb{C}$. -/
def leftCayleyMatrix (w : G → ℂ) : Matrix G G ℂ := Matrix.of fun x y ↦ w (x * y⁻¹)

/-- Definitional expansion of `Matrix.leftCayleyMatrix`. -/
theorem leftCayleyMatrix_def (w : G → ℂ) :
    leftCayleyMatrix w = Matrix.of fun x y ↦ w (x * y⁻¹) := by rfl

@[simp, grind =] theorem leftCayleyMatrix_apply (w : G → ℂ) (x y : G) :
    leftCayleyMatrix w x y = w (x * y⁻¹) := by rfl

/-- The right Cayley matrix $C_R(w)_{x, y} = w(x^{-1} y)$ associated to $w : G \to \mathbb{C}$. -/
def rightCayleyMatrix (w : G → ℂ) : Matrix G G ℂ := Matrix.of fun x y ↦ w (x⁻¹ * y)

/-- Definitional expansion of `Matrix.rightCayleyMatrix`. -/
theorem rightCayleyMatrix_def (w : G → ℂ) :
    rightCayleyMatrix w = Matrix.of fun x y ↦ w (x⁻¹ * y) := by rfl

@[simp, grind =] theorem rightCayleyMatrix_apply (w : G → ℂ) (x y : G) :
    rightCayleyMatrix w x y = w (x⁻¹ * y) := by rfl

/-- Reindexing `rightCayleyMatrix w` along `Equiv.inv G` yields `leftCayleyMatrix w`. -/
@[grind =] theorem reindex_inv_rightCayleyMatrix (w : G → ℂ) :
    Matrix.reindex (Equiv.inv G) (Equiv.inv G) (rightCayleyMatrix w) = leftCayleyMatrix w := by
  ext x y; simp

/-- Reindexing `leftCayleyMatrix w` along `Equiv.inv G` yields `rightCayleyMatrix w`. -/
@[grind =] theorem reindex_inv_leftCayleyMatrix (w : G → ℂ) :
    Matrix.reindex (Equiv.inv G) (Equiv.inv G) (leftCayleyMatrix w) = rightCayleyMatrix w := by
  ext x y; simp

/-- `leftCayleyMatrix w` is Hermitian if and only if `w g⁻¹ = star (w g)` for all `g : G`. -/
@[simp, grind =] theorem isHermitian_leftCayleyMatrix_iff (w : G → ℂ) :
    (leftCayleyMatrix w).IsHermitian ↔ ∀ g : G, w g⁻¹ = star (w g) := by
  refine ⟨fun hH g ↦ by simpa using (congrArg (fun M : Matrix G G ℂ ↦ M g⁻¹ 1) hH.eq).symm,
    fun hw ↦ ext fun x y ↦ ?_⟩
  simp only [conjTranspose_apply, leftCayleyMatrix_apply]
  rw [show y * x⁻¹ = (x * y⁻¹)⁻¹ by group, hw, star_star]

/-- `rightCayleyMatrix w` is Hermitian if and only if `w g⁻¹ = star (w g)` for all `g : G`. -/
@[simp, grind =] theorem isHermitian_rightCayleyMatrix_iff (w : G → ℂ) :
    (rightCayleyMatrix w).IsHermitian ↔ ∀ g : G, w g⁻¹ = star (w g) := by
  refine ⟨fun hH g ↦ by simpa using (congrArg (fun M : Matrix G G ℂ ↦ M 1 g⁻¹) hH.eq).symm,
    fun hw ↦ ext fun x y ↦ ?_⟩
  simp only [conjTranspose_apply, rightCayleyMatrix_apply]
  rw [show y⁻¹ * x = (x⁻¹ * y)⁻¹ by group, hw, star_star]

variable [Fintype G] [DecidableEq G]

/-- Expansion `leftCayleyMatrix w = ∑ g : G, w g • leftRegularPermMatrix g`. -/
theorem leftCayleyMatrix_eq_sum (w : G → ℂ) :
    leftCayleyMatrix w = ∑ g : G, w g • leftRegularPermMatrix g := by
  ext x y; rw [leftCayleyMatrix_apply, Matrix.sum_apply, Finset.sum_eq_single (x * y⁻¹)]
  · simp [inv_mul_cancel_right]
  · intro g _ hg; simp [show x ≠ g * y from fun h ↦ hg (by rw [h, mul_inv_cancel_right])]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Expansion `rightCayleyMatrix w = ∑ g : G, w g • rightRegularPermMatrix g`. -/
theorem rightCayleyMatrix_eq_sum (w : G → ℂ) :
    rightCayleyMatrix w = ∑ g : G, w g • rightRegularPermMatrix g := by
  ext x y; rw [rightCayleyMatrix_apply, Matrix.sum_apply, Finset.sum_eq_single (x⁻¹ * y)]
  · simp [mul_inv_cancel_left]
  · intro g _ hg; simp [show x * g ≠ y from fun h ↦ hg (by rw [← h, inv_mul_cancel_left])]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Unitary conjugation of `rightCayleyMatrix w` by `invPermMatrix G` equals `leftCayleyMatrix w`.
-/
theorem conjTranspose_invPermMatrix_mul_rightCayleyMatrix_mul (w : G → ℂ) :
    (invPermMatrix G)ᴴ * rightCayleyMatrix w * invPermMatrix G = leftCayleyMatrix w := by
  rw [conjTranspose_invPermMatrix_mul_mul, reindex_inv_rightCayleyMatrix]

/-- `rightCayleyMatrix w` and `leftCayleyMatrix w` share the same characteristic polynomial. -/
theorem charpoly_rightCayleyMatrix_eq_leftCayleyMatrix (w : G → ℂ) :
    (rightCayleyMatrix w).charpoly = (leftCayleyMatrix w).charpoly := by
  rw [← reindex_inv_rightCayleyMatrix, charpoly_reindex]
end CayleyMatrices

end Matrix

namespace SimpleGraph

section MulCayleyBridge
open scoped Pointwise
variable {G : Type*} [Group G] {S : Set G}

/-- When `S = S⁻¹` and `1 ∉ S`, adjacency in `SimpleGraph.mulCayley S` simplifies to `x⁻¹ * y ∈ S`.
-/
theorem mulCayley_adj_iff_inv_mul_mem (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) (x y : G) :
    (SimpleGraph.mulCayley S).Adj x y ↔ x⁻¹ * y ∈ S := by
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun hyx ↦ ?_,
    fun hxy ↦ ⟨fun heq ↦ hS_irrefl (by subst heq; simpa using hxy), Or.inl hxy⟩⟩
  have hmem : (y⁻¹ * x)⁻¹ ∈ S := Set.mem_inv.mp (hS_symm ▸ hyx)
  rwa [show (y⁻¹ * x)⁻¹ = x⁻¹ * y by group] at hmem

/-- The indicator function `S.indicator (1 : G → ℂ)` of `S = S⁻¹` satisfies `w g⁻¹ = star (w g)`.
-/
theorem indicator_one_inv_eq_star (hS_symm : S = S⁻¹) (g : G) :
    S.indicator (1 : G → ℂ) g⁻¹ = star (S.indicator (1 : G → ℂ) g) := by
  have hiff : g⁻¹ ∈ S ↔ g ∈ S := by
    refine ⟨fun h ↦ ?_, fun h ↦ hS_symm.symm ▸ Set.mem_inv.mpr (by rwa [inv_inv])⟩
    have hm : g⁻¹⁻¹ ∈ S := Set.mem_inv.mp (hS_symm ▸ h)
    rwa [inv_inv] at hm
  by_cases hg : g ∈ S
  · rw [Set.indicator_of_mem (hiff.mpr hg), Set.indicator_of_mem hg]; simp
  · rw [Set.indicator_of_notMem (mt hiff.mp hg), Set.indicator_of_notMem hg]; simp

/-- For `S = S⁻¹` with `1 ∉ S`, `(SimpleGraph.mulCayley S).adjMatrix ℂ` equals
`Matrix.rightCayleyMatrix (S.indicator 1)`. -/
theorem adjMatrix_mulCayley_eq_rightCayleyMatrix [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    (SimpleGraph.mulCayley S).adjMatrix ℂ = Matrix.rightCayleyMatrix (S.indicator 1) := by
  ext x y; rw [SimpleGraph.adjMatrix_apply, Matrix.rightCayleyMatrix_apply]
  by_cases hmem : x⁻¹ * y ∈ S
  · rw [ite_eq_left ((mulCayley_adj_iff_inv_mul_mem hS_symm hS_irrefl x y).mpr hmem),
      Set.indicator_of_mem hmem, Pi.one_apply]
  · rw [ite_eq_right (mt (mulCayley_adj_iff_inv_mul_mem hS_symm hS_irrefl x y).mp hmem),
      Set.indicator_of_notMem hmem]

/-- Reindexing `(SimpleGraph.mulCayley S).adjMatrix ℂ` along `Equiv.inv G` yields
`Matrix.leftCayleyMatrix (S.indicator 1)`. -/
theorem reindex_inv_adjMatrix_mulCayley [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    Matrix.reindex (Equiv.inv G) (Equiv.inv G) ((SimpleGraph.mulCayley S).adjMatrix ℂ) =
      Matrix.leftCayleyMatrix (S.indicator 1) := by
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl,
    Matrix.reindex_inv_rightCayleyMatrix]

/-- Expansion of `(SimpleGraph.mulCayley S).adjMatrix ℂ` as `∑ g ∈ S.toFinset, R(g)`. -/
theorem adjMatrix_mulCayley_eq_sum_rightRegularPermMatrix [DecidableEq G] [Fintype S]
    [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    (SimpleGraph.mulCayley S).adjMatrix ℂ =
      ∑ g ∈ S.toFinset, Matrix.rightRegularPermMatrix g := by
  ext x y
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl, Matrix.rightCayleyMatrix_apply,
    Matrix.sum_apply]
  by_cases hmem : x⁻¹ * y ∈ S
  · rw [Set.indicator_of_mem hmem, Pi.one_apply,
      Finset.sum_eq_single_of_mem (x⁻¹ * y) (Set.mem_toFinset.mpr hmem)]
    · simp [mul_inv_cancel_left]
    · intro g _ hg
      have hne : x * g ≠ y := fun h ↦ hg (by symm; rw [← h, inv_mul_cancel_left])
      simp [hne]
  · rw [Set.indicator_of_notMem hmem, eq_comm]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hne : x * g ≠ y := fun h ↦
      hmem (by rw [← h, inv_mul_cancel_left]; exact Set.mem_toFinset.mp hg)
    simp [hne]

/-- Expansion of the inversion-reindexed adjacency matrix of `SimpleGraph.mulCayley S` as
`∑ g ∈ S.toFinset, L(g)`. -/
theorem reindex_inv_adjMatrix_mulCayley_eq_sum [DecidableEq G] [Fintype S]
    [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    Matrix.reindex (Equiv.inv G) (Equiv.inv G) ((SimpleGraph.mulCayley S).adjMatrix ℂ) =
      ∑ g ∈ S.toFinset, Matrix.leftRegularPermMatrix g := by
  rw [adjMatrix_mulCayley_eq_sum_rightRegularPermMatrix hS_symm hS_irrefl,
    ← Matrix.coe_reindexAddEquiv, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ Matrix.reindex_inv_rightRegularPermMatrix g

/-- Unitary conjugation of `(SimpleGraph.mulCayley S).adjMatrix ℂ` by `Matrix.invPermMatrix G`
equals `Matrix.leftCayleyMatrix (S.indicator 1)`. -/
theorem conjTranspose_invPermMatrix_mul_adjMatrix_mulCayley_mul [Fintype G] [DecidableEq G]
    [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    (Matrix.invPermMatrix G)ᴴ * (SimpleGraph.mulCayley S).adjMatrix ℂ * Matrix.invPermMatrix G =
      Matrix.leftCayleyMatrix (S.indicator 1) := by
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl,
    Matrix.conjTranspose_invPermMatrix_mul_rightCayleyMatrix_mul]
end MulCayleyBridge

end SimpleGraph

/-! ### 2. Weyl Unitary Averaging and Complete Unitary Matrix Irreducible Representations -/

namespace Matrix

section WeylUnitaryTrick
variable {G n : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]

/-- The $G$-averaged Hermitian Gram matrix $H = \sum_{h \in G} A(h)^* A(h)$ of $A : G \to^*
M_n(\mathbb{C})$. -/
def weylGramMatrix (A : G →* Matrix n n ℂ) : Matrix n n ℂ := ∑ h : G, (A h)ᴴ * A h

/-- Definitional expansion of `Matrix.weylGramMatrix`. -/
theorem weylGramMatrix_def (A : G →* Matrix n n ℂ) :
    weylGramMatrix A = ∑ h : G, (A h)ᴴ * A h := by rfl

@[simp, grind =] theorem weylGramMatrix_apply (A : G →* Matrix n n ℂ) (i j : n) :
    weylGramMatrix A i j = ∑ h : G, ((A h)ᴴ * A h) i j := by
  rw [weylGramMatrix_def, Matrix.sum_apply]

/-- Right $G$-invariance `(A g)ᴴ * weylGramMatrix A * A g = weylGramMatrix A`. -/
theorem conjTranspose_mul_weylGramMatrix_mul (A : G →* Matrix n n ℂ) (g : G) :
    (A g)ᴴ * weylGramMatrix A * A g = weylGramMatrix A := by
  rw [weylGramMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  simp only [Equiv.coe_mulRight, map_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- `weylGramMatrix A` is strictly positive definite on $M_n(\mathbb{C})$. -/
theorem posDef_weylGramMatrix (A : G →* Matrix n n ℂ) : (weylGramMatrix A).PosDef := by
  classical
  rw [weylGramMatrix_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  have h1 : (A 1)ᴴ * A 1 = 1 := by simp
  rw [h1]
  exact PosDef.one.add_posSemidef
    (posSemidef_sum _ fun h _ ↦ posSemidef_conjTranspose_mul_self (A h))

private noncomputable def weylSqrtDiag (A : G →* Matrix n n ℂ) : n → ℂ :=
  fun i ↦ (Real.sqrt ((posDef_weylGramMatrix A).isHermitian.eigenvalues i) : ℂ)

private noncomputable def weylInvSqrtDiag (A : G →* Matrix n n ℂ) : n → ℂ :=
  fun i ↦ ((Real.sqrt ((posDef_weylGramMatrix A).isHermitian.eigenvalues i))⁻¹ : ℂ)

private lemma weylSqrtDiag_pos (A : G →* Matrix n n ℂ) (i : n) :
    0 < Real.sqrt ((posDef_weylGramMatrix A).isHermitian.eigenvalues i) :=
  Real.sqrt_pos.mpr ((posDef_weylGramMatrix A).eigenvalues_pos i)

private lemma weylSqrtDiag_mul_inv (A : G →* Matrix n n ℂ) :
    diagonal (weylSqrtDiag A) * diagonal (weylInvSqrtDiag A) = 1 := by
  rw [diagonal_mul_diagonal]
  have h : (fun i ↦ weylSqrtDiag A i * weylInvSqrtDiag A i) = fun _ ↦ (1 : ℂ) := funext fun i ↦ by
    simp only [weylSqrtDiag, weylInvSqrtDiag]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (weylSqrtDiag_pos A i).ne', Complex.ofReal_one]
  rw [h, diagonal_one]

/-- Spectral square-root factor $P = \mathrm{diag}(\sqrt{\lambda})\,V^* \in
\mathrm{GL}_n(\mathbb{C})$ satisfying $P^* P = \mathrm{weylGramMatrix}(A)$. -/
noncomputable def weylUnitaryConj (A : G →* Matrix n n ℂ) : Matrix.GeneralLinearGroup n ℂ :=
  let hH : (weylGramMatrix A).IsHermitian := (posDef_weylGramMatrix A).isHermitian
  let V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  Units.mkOfMulEqOne (diagonal (weylSqrtDiag A) * Vᴴ) (V * diagonal (weylInvSqrtDiag A)) (by
    have hVV : Vᴴ * V = 1 := hH.eigenvectorUnitary.property.1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV, Matrix.one_mul, weylSqrtDiag_mul_inv])

/-- Factorization `(weylUnitaryConj A).valᴴ * (weylUnitaryConj A).val = weylGramMatrix A`. -/
theorem conjTranspose_weylUnitaryConj_mul_self (A : G →* Matrix n n ℂ) :
    (weylUnitaryConj A).valᴴ * (weylUnitaryConj A).val = weylGramMatrix A := by
  let hPD := posDef_weylGramMatrix A
  let hH : (weylGramMatrix A).IsHermitian := hPD.isHermitian
  let V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hP : (weylUnitaryConj A).val = diagonal (weylSqrtDiag A) * Vᴴ := by rfl
  have hdiag : (diagonal (weylSqrtDiag A))ᴴ = diagonal (weylSqrtDiag A) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp [weylSqrtDiag]
  have hsq : diagonal (weylSqrtDiag A) * diagonal (weylSqrtDiag A) =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i
    simp only [weylSqrtDiag, Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPD.eigenvalues_pos i).le]; rfl
  rw [hP, conjTranspose_mul, conjTranspose_conjTranspose, hdiag]
  calc V * diagonal (weylSqrtDiag A) * (diagonal (weylSqrtDiag A) * Vᴴ)
      = V * (diagonal (weylSqrtDiag A) * diagonal (weylSqrtDiag A)) * Vᴴ := by
        simp only [Matrix.mul_assoc]
    _ = V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by rw [hsq]
    _ = weylGramMatrix A := by
        conv_rhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

/-- Unitarized matrix homomorphism $\widetilde{A}(g) = P A(g) P^{-1}$ constructed via Weyl's
unitary averaging trick. -/
noncomputable def unitarizeMatrixHom (A : G →* Matrix n n ℂ) : G →* Matrix n n ℂ where
  toFun g := (weylUnitaryConj A).val * A g * (weylUnitaryConj A).inv
  map_one' := by rw [map_one, Matrix.mul_one, (weylUnitaryConj A).val_inv]
  map_mul' g h := by
    let P := weylUnitaryConj A
    calc P.val * A (g * h) * P.inv
        = P.val * A g * (P.inv * P.val) * A h * P.inv := by
          rw [P.inv_val, Matrix.mul_one, map_mul]; simp only [Matrix.mul_assoc]
      _ = (P.val * A g * P.inv) * (P.val * A h * P.inv) := by simp only [Matrix.mul_assoc]

/-- Definitional expansion of `Matrix.unitarizeMatrixHom`. -/
theorem unitarizeMatrixHom_def (A : G →* Matrix n n ℂ) (g : G) :
    unitarizeMatrixHom A g = (weylUnitaryConj A).val * A g * (weylUnitaryConj A).inv := by rfl

/-- Every value of `unitarizeMatrixHom A` lies in `Matrix.unitaryGroup n ℂ`. -/
theorem unitarizeMatrixHom_mem_unitaryGroup (A : G →* Matrix n n ℂ) (g : G) :
    unitarizeMatrixHom A g ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, unitarizeMatrixHom_def]
  let P := weylUnitaryConj A
  have hPP : P.valᴴ * P.val = weylGramMatrix A := conjTranspose_weylUnitaryConj_mul_self A
  calc (P.val * A g * P.inv)ᴴ * (P.val * A g * P.inv)
      = P.invᴴ * ((A g)ᴴ * (P.valᴴ * P.val) * A g) * P.inv := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = P.invᴴ * ((A g)ᴴ * weylGramMatrix A * A g) * P.inv := by rw [hPP]
    _ = P.invᴴ * weylGramMatrix A * P.inv := by rw [conjTranspose_mul_weylGramMatrix_mul]
    _ = (P.val * P.inv)ᴴ * (P.val * P.inv) := by
        rw [← hPP]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [P.val_inv, conjTranspose_one, Matrix.mul_one]

@[simp, grind =] theorem conjTranspose_unitarizeMatrixHom (A : G →* Matrix n n ℂ) (g : G) :
    (unitarizeMatrixHom A g)ᴴ = unitarizeMatrixHom A g⁻¹ := by
  have hmem := (unitarizeMatrixHom_mem_unitaryGroup A g).1
  rw [star_eq_conjTranspose] at hmem
  calc (unitarizeMatrixHom A g)ᴴ
      = (unitarizeMatrixHom A g)ᴴ * (unitarizeMatrixHom A g * unitarizeMatrixHom A g⁻¹) := by
        rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    _ = ((unitarizeMatrixHom A g)ᴴ * unitarizeMatrixHom A g) * unitarizeMatrixHom A g⁻¹ := by
        rw [Matrix.mul_assoc]
    _ = unitarizeMatrixHom A g⁻¹ := by rw [hmem, Matrix.one_mul]

@[simp, grind =] theorem charpoly_unitarizeMatrixHom (A : G →* Matrix n n ℂ) (g : G) :
    (unitarizeMatrixHom A g).charpoly = (A g).charpoly := by
  rw [unitarizeMatrixHom_def, charpoly_mul_comm, ← Matrix.mul_assoc,
    (weylUnitaryConj A).inv_val, Matrix.one_mul]
end WeylUnitaryTrick

section UnitaryIrrepFamily
private lemma exists_raw_irrep_family (G : Type*) [Group G] [Finite G] :
    ∃ (d : ConjClasses G → ℕ) (ρ : ∀ C, Representation ℂ G (Fin (d C) → ℂ)),
      (∀ C, (ρ C).IsIrreducible) ∧ (Pairwise fun C D ↦ IsEmpty ((ρ C).Equiv (ρ D))) ∧
        ∑ᶠ C, d C ^ 2 = Nat.card G := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact TauCeti.exists_irreducible_family_conjClasses ℂ G

/-- Degrees `d C ≥ 1` of a complete family of pairwise inequivalent unitary irreducible matrix
representations of a finite group `G`, indexed by `ConjClasses G`. -/
noncomputable def unitaryIrrepDeg (G : Type*) [Group G] [Fintype G] : ConjClasses G → ℕ :=
  (exists_raw_irrep_family G).choose

private noncomputable def rawIrrep (G : Type*) [Group G] [Fintype G] :
    ∀ C : ConjClasses G, Representation ℂ G (Fin (unitaryIrrepDeg G C) → ℂ) :=
  (exists_raw_irrep_family G).choose_spec.choose

private lemma isIrreducible_rawIrrep (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    (rawIrrep G C).IsIrreducible := (exists_raw_irrep_family G).choose_spec.choose_spec.1 C

private lemma pairwise_isEmpty_equiv_rawIrrep (G : Type*) [Group G] [Fintype G] :
    Pairwise fun C D ↦ IsEmpty ((rawIrrep G C).Equiv (rawIrrep G D)) :=
  (exists_raw_irrep_family G).choose_spec.choose_spec.2.1

private lemma finsum_unitaryIrrepDeg_sq (G : Type*) [Group G] [Fintype G] :
    ∑ᶠ C : ConjClasses G, unitaryIrrepDeg G C ^ 2 = Nat.card G :=
  (exists_raw_irrep_family G).choose_spec.choose_spec.2.2

private noncomputable def rawIrrepMatrixHom (G : Type*) [Group G] [Fintype G]
    (C : ConjClasses G) : G →* Matrix (Fin (unitaryIrrepDeg G C)) (Fin (unitaryIrrepDeg G C)) ℂ :=
  (Matrix.toLinAlgEquiv' (n := Fin (unitaryIrrepDeg G C)) (R := ℂ)).symm.toMonoidHom.comp
    (rawIrrep G C)

private lemma rawIrrepMatrixHom_mulVec (G : Type*) [Group G] [Fintype G]
    (C : ConjClasses G) (g : G) (v : Fin (unitaryIrrepDeg G C) → ℂ) :
    rawIrrepMatrixHom G C g *ᵥ v = rawIrrep G C g v := by
  change Matrix.toLinAlgEquiv' (rawIrrepMatrixHom G C g) v = rawIrrep G C g v
  simp [rawIrrepMatrixHom]

/-- Unitary matrix homomorphism $\rho_C : G \to^* M_{d_C}(\mathbb{C})$ of the $C$-th irreducible
representation of $G$, obtained via Weyl's unitary averaging trick. -/
noncomputable def unitaryIrrepHom (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    G →* Matrix (Fin (unitaryIrrepDeg G C)) (Fin (unitaryIrrepDeg G C)) ℂ :=
  unitarizeMatrixHom (rawIrrepMatrixHom G C)

variable {G : Type*} [Group G] [Fintype G]

/-- Every degree `unitaryIrrepDeg G C` is strictly positive. -/
theorem unitaryIrrepDeg_pos (C : ConjClasses G) : 0 < unitaryIrrepDeg G C := by
  have hpos := (isIrreducible_rawIrrep G C).finrank_pos
  rwa [Module.finrank_fin_fun] at hpos

/-- Every degree `unitaryIrrepDeg G C` is at least `1`. -/
theorem one_le_unitaryIrrepDeg (C : ConjClasses G) : 1 ≤ unitaryIrrepDeg G C :=
  unitaryIrrepDeg_pos C

/-- `NeZero` instance for `unitaryIrrepDeg G C`. -/
instance instNeZeroUnitaryIrrepDeg (C : ConjClasses G) : NeZero (unitaryIrrepDeg G C) :=
  ⟨(unitaryIrrepDeg_pos C).ne'⟩

/-- Every matrix `unitaryIrrepHom G C g` lies in `Matrix.unitaryGroup (Fin (d C)) ℂ`. -/
theorem unitaryIrrepHom_mem_unitaryGroup (C : ConjClasses G) (g : G) :
    unitaryIrrepHom G C g ∈ Matrix.unitaryGroup (Fin (unitaryIrrepDeg G C)) ℂ :=
  unitarizeMatrixHom_mem_unitaryGroup (rawIrrepMatrixHom G C) g

@[simp, grind =] theorem conjTranspose_unitaryIrrepHom (C : ConjClasses G) (g : G) :
    (unitaryIrrepHom G C g)ᴴ = unitaryIrrepHom G C g⁻¹ :=
  conjTranspose_unitarizeMatrixHom (rawIrrepMatrixHom G C) g

/-- Burnside sum-of-squares formula `∑ C, unitaryIrrepDeg G C ^ 2 = Fintype.card G`. -/
theorem sum_unitaryIrrepDeg_sq [DecidableEq G] :
    ∑ C : ConjClasses G, unitaryIrrepDeg G C ^ 2 = Fintype.card G := by
  have h := finsum_unitaryIrrepDeg_sq G
  rwa [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h

variable (G) in
/-- Complex Euclidean representation on `EuclideanSpace ℂ (Fin (unitaryIrrepDeg G C))` afforded by
`unitaryIrrepHom G C`. -/
noncomputable def unitaryIrrepEuclidean (C : ConjClasses G) :
    Representation ℂ G (EuclideanSpace ℂ (Fin (unitaryIrrepDeg G C))) where
  toFun g := Matrix.toEuclideanLin (unitaryIrrepHom G C g)
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [Matrix.toLpLin_apply, mulVec_mulVec]

@[simp, grind =] theorem unitaryIrrepEuclidean_apply (C : ConjClasses G) (g : G) :
    unitaryIrrepEuclidean G C g = Matrix.toEuclideanLin (unitaryIrrepHom G C g) := by rfl

private noncomputable def rawEquivUnitaryIrrepEuclidean (C : ConjClasses G) :
    (rawIrrep G C).Equiv (unitaryIrrepEuclidean G C) :=
  let P := weylUnitaryConj (rawIrrepMatrixHom G C)
  let e : (Fin (unitaryIrrepDeg G C) → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (unitaryIrrepDeg G C)) :=
    { toFun := fun v ↦ WithLp.toLp 2 (P.val *ᵥ v)
      map_add' := fun u v ↦ by ext i; simp [mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [mulVec_smul]
      invFun := fun w ↦ P.inv *ᵥ w.ofLp
      left_inv := fun v ↦ by dsimp only; rw [mulVec_mulVec, P.inv_val, one_mulVec]
      right_inv := fun w ↦ by ext i; dsimp only; rw [mulVec_mulVec, P.val_inv, one_mulVec] }
  Representation.Equiv.mk e fun g ↦ by
    apply LinearMap.ext; intro v; ext i
    simp only [LinearMap.comp_apply, e, LinearMap.coe_mk, AddHom.coe_mk,
      unitaryIrrepEuclidean_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, unitaryIrrepHom,
      unitarizeMatrixHom_def, ← rawIrrepMatrixHom_mulVec]
    change (P.val *ᵥ (rawIrrepMatrixHom G C g *ᵥ v)) i =
      ((P.val * rawIrrepMatrixHom G C g * P.inv) *ᵥ (P.val *ᵥ v)) i
    rw [eq_comm, mulVec_mulVec, Matrix.mul_assoc _ P.inv, P.inv_val, Matrix.mul_one,
      ← mulVec_mulVec]

/-- Each Euclidean representation `unitaryIrrepEuclidean G C` is irreducible. -/
instance instIsIrreducibleUnitaryIrrepEuclidean (C : ConjClasses G) :
    (unitaryIrrepEuclidean G C).IsIrreducible := by
  let eqv := rawEquivUnitaryIrrepEuclidean (G := G) C
  refine Representation.isIrreducible_of_linearEquiv eqv.toLinearEquiv (fun g v ↦ ?_)
    (isIrreducible_rawIrrep G C)
  exact Representation.IntertwiningMap.isIntertwining _ _ eqv.toIntertwiningMap g v

/-- Distinct conjugacy-class indices carry inequivalent Euclidean irreducible representations. -/
theorem pairwise_isEmpty_equiv_unitaryIrrepEuclidean :
    Pairwise fun C₁ C₂ ↦
      IsEmpty ((unitaryIrrepEuclidean G C₁).Equiv (unitaryIrrepEuclidean G C₂)) :=
  fun C₁ C₂ hne ↦ ⟨fun φ ↦ (pairwise_isEmpty_equiv_rawIrrep G hne).elim
    (((rawEquivUnitaryIrrepEuclidean C₁).trans φ).trans
      (rawEquivUnitaryIrrepEuclidean C₂).symm)⟩

/-- `unitaryIrrepEuclidean G C` preserves the complex Euclidean inner product. -/
theorem inner_unitaryIrrepEuclidean (C : ConjClasses G) (g : G)
    (u v : EuclideanSpace ℂ (Fin (unitaryIrrepDeg G C))) :
    ⟪unitaryIrrepEuclidean G C g u, unitaryIrrepEuclidean G C g v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    unitaryIrrepEuclidean_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec,
    conjTranspose_unitaryIrrepHom, ← map_mul, inv_mul_cancel, map_one, one_mulVec, dotProduct_comm]

private lemma toMatrix_unitaryIrrepEuclidean (C : ConjClasses G) (g : G) :
    LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin (unitaryIrrepDeg G C)) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (unitaryIrrepDeg G C)) ℂ).toBasis
        (unitaryIrrepEuclidean G C g) =
      unitaryIrrepHom G C g := by
  ext a b
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, unitaryIrrepEuclidean_apply, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, PiLp.ofLp_single, mulVec_single_one, col_apply]

/-- **Matrix-entry Schur orthogonality** for `unitaryIrrepHom G`:
$|G|^{-1} \sum_{g \in G} \rho_{C_1}(g)_{a, c}\,\overline{\rho_{C_2}(g)_{b, d}}
= \delta_{C_1, C_2}\,\delta_{a, b}\,\delta_{c, d}\,(d_{C_1})^{-1}$. -/
theorem schur_orthogonality_unitaryIrrepHom [DecidableEq G]
    {C₁ C₂ : ConjClasses G} (a c : Fin (unitaryIrrepDeg G C₁))
    (b d : Fin (unitaryIrrepDeg G C₂)) :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, unitaryIrrepHom G C₁ g a c * star (unitaryIrrepHom G C₂ g b d) =
      if h : C₁ = C₂ then
        if h ▸ a = b ∧ h ▸ c = d then (unitaryIrrepDeg G C₁ : ℂ)⁻¹ else 0
      else 0 := by
  have hschur := TauCeti.schur_orthogonality_matrix_entry_unitary
    (unitaryIrrepEuclidean G) (pairwise_isEmpty_equiv_unitaryIrrepEuclidean (G := G))
    (fun C g u v ↦ inner_unitaryIrrepEuclidean C g u v)
    (fun C ↦ EuclideanSpace.basisFun (Fin (unitaryIrrepDeg G C)) ℂ) a c b d
  simp_rw [toMatrix_unitaryIrrepEuclidean, finrank_euclideanSpace, Fintype.card_fin] at hschur
  exact hschur
end UnitaryIrrepFamily

/-! ### 3. Babai's Block-Diagonalization, Characteristic Polynomial, and Unitary Diagonalization -/

section SigmaBlockDiagonal
variable {k R : Type*} [DecidableEq k] [Zero R] {β : k → Type*}

/-- Dependent block-diagonal matrix built from `Matrix.fromSigmaBlocks`, placing `D i` on `(i, i)`
and `0` off the block diagonal. -/
def sigmaBlockDiagonal (D : ∀ i : k, Matrix (β i) (β i) R) :
    Matrix (Σ i : k, β i) (Σ i : k, β i) R :=
  fromSigmaBlocks fun i j ↦
    if h : i = j then h.recOn (motive := fun j' _ ↦ Matrix (β i) (β j') R) (D i) else 0

/-- Definitional expansion of `Matrix.sigmaBlockDiagonal` via `Matrix.fromSigmaBlocks`. -/
theorem sigmaBlockDiagonal_def (D : ∀ i : k, Matrix (β i) (β i) R) :
    sigmaBlockDiagonal D =
      fromSigmaBlocks fun i j ↦
        if h : i = j then h.recOn (motive := fun j' _ ↦ Matrix (β i) (β j') R) (D i) else 0 := by
  rfl

@[simp, grind =] theorem sigmaBlockDiagonal_apply_eq (D : ∀ i : k, Matrix (β i) (β i) R)
    (i : k) (x y : β i) : sigmaBlockDiagonal D ⟨i, x⟩ ⟨i, y⟩ = D i x y := by
  simp [sigmaBlockDiagonal_def]

@[simp, grind =] theorem sigmaBlockDiagonal_apply_ne (D : ∀ i : k, Matrix (β i) (β i) R)
    {i j : k} (hij : i ≠ j) (x : β i) (y : β j) :
    sigmaBlockDiagonal D ⟨i, x⟩ ⟨j, y⟩ = 0 := by simp [sigmaBlockDiagonal_def, hij]

/-- `sigmaBlockDiagonal D` coincides with Mathlib's `Matrix.blockDiagonal' D`. -/
theorem sigmaBlockDiagonal_eq_blockDiagonal' (D : ∀ i : k, Matrix (β i) (β i) R) :
    sigmaBlockDiagonal D = blockDiagonal' D := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; rw [sigmaBlockDiagonal_apply_eq, blockDiagonal'_apply_eq]
  · rw [sigmaBlockDiagonal_apply_ne D hij, blockDiagonal'_apply_ne D x y hij]
end SigmaBlockDiagonal

section BabaiSpectrum
variable {G : Type*} [Group G] [Fintype G]

variable (G) in
/-- Block-multiplicity index type `Σ C : ConjClasses G, Fin (unitaryIrrepDeg G C)`. -/
abbrev PeterWeylBlock : Type _ :=
  Σ C : ConjClasses G, Fin (unitaryIrrepDeg G C)

variable (G) in
/-- Peter–Weyl coordinate index type `Σ p : PeterWeylBlock G, Fin (unitaryIrrepDeg G p.1)`. -/
abbrev PeterWeylIndex : Type _ :=
  Σ p : PeterWeylBlock G, Fin (unitaryIrrepDeg G p.1)

/-- Fourier block matrix $M_C(w) = \sum_{g \in G} w(g)\,\rho_C(g) \in M_{d_C}(\mathbb{C})$. -/
noncomputable def cayleyFourierBlock (w : G → ℂ) (C : ConjClasses G) :
    Matrix (Fin (unitaryIrrepDeg G C)) (Fin (unitaryIrrepDeg G C)) ℂ :=
  ∑ g : G, w g • unitaryIrrepHom G C g

/-- Definitional expansion of `Matrix.cayleyFourierBlock`. -/
theorem cayleyFourierBlock_def (w : G → ℂ) (C : ConjClasses G) :
    cayleyFourierBlock w C = ∑ g : G, w g • unitaryIrrepHom G C g := by rfl

@[simp, grind =] theorem cayleyFourierBlock_apply (w : G → ℂ) (C : ConjClasses G)
    (r s : Fin (unitaryIrrepDeg G C)) :
    cayleyFourierBlock w C r s = ∑ g : G, w g * unitaryIrrepHom G C g r s := by
  rw [cayleyFourierBlock_def, Matrix.sum_apply]; simp

/-- When `w g⁻¹ = star (w g)` for all `g : G`, every Fourier block `cayleyFourierBlock w C` is
Hermitian. -/
theorem isHermitian_cayleyFourierBlock {w : G → ℂ} (hw : ∀ g : G, w g⁻¹ = star (w g))
    (C : ConjClasses G) : (cayleyFourierBlock w C).IsHermitian := by
  rw [IsHermitian, cayleyFourierBlock_def, conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp only [Equiv.inv_apply, conjTranspose_smul, conjTranspose_unitaryIrrepHom, ← hw g]

variable (G) in
/-- Left Peter–Weyl unitary synthesis matrix
$(W_L)_{x, ((C, c), r)} = \sqrt{d_C / |G|}\,\rho_C(x^{-1})_{c, r}$. -/
noncomputable def peterWeylMatrix : Matrix G (PeterWeylIndex G) ℂ :=
  Matrix.of fun x idx ↦
    ((Real.sqrt (unitaryIrrepDeg G idx.1.1 : ℝ) / Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) *
      unitaryIrrepHom G idx.1.1 x⁻¹ idx.1.2 idx.2

/-- Definitional expansion of `Matrix.peterWeylMatrix`. -/
theorem peterWeylMatrix_def :
    peterWeylMatrix G = Matrix.of fun x idx ↦
      ((Real.sqrt (unitaryIrrepDeg G idx.1.1 : ℝ) / Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) *
        unitaryIrrepHom G idx.1.1 x⁻¹ idx.1.2 idx.2 := by rfl

@[simp, grind =] theorem peterWeylMatrix_apply (x : G) (idx : PeterWeylIndex G) :
    peterWeylMatrix G x idx =
      ((Real.sqrt (unitaryIrrepDeg G idx.1.1 : ℝ) / Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) *
        unitaryIrrepHom G idx.1.1 x⁻¹ idx.1.2 idx.2 := by rfl

variable [DecidableEq G]

variable (G) in
/-- Right Peter–Weyl unitary synthesis matrix `invPermMatrix G * peterWeylMatrix G`. -/
noncomputable def rightPeterWeylMatrix : Matrix G (PeterWeylIndex G) ℂ :=
  invPermMatrix G * peterWeylMatrix G

/-- Definitional expansion of `Matrix.rightPeterWeylMatrix`. -/
theorem rightPeterWeylMatrix_def :
    rightPeterWeylMatrix G = invPermMatrix G * peterWeylMatrix G := by rfl

@[simp, grind =] theorem rightPeterWeylMatrix_apply (x : G) (idx : PeterWeylIndex G) :
    rightPeterWeylMatrix G x idx =
      ((Real.sqrt (unitaryIrrepDeg G idx.1.1 : ℝ) / Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) *
        unitaryIrrepHom G idx.1.1 x idx.1.2 idx.2 := by
  rw [rightPeterWeylMatrix_def, Matrix.mul_apply, Finset.sum_eq_single x⁻¹]
  · simp
  · intro z _ hz; simp [hz.symm]
  · intro hx; exact absurd (Finset.mem_univ _) hx

private lemma card_peterWeylIndex : Fintype.card (PeterWeylIndex G) = Fintype.card G := by
  rw [Fintype.card_sigma, Fintype.sum_sigma]
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← sq]
  exact sum_unitaryIrrepDeg_sq

variable (G) in
/-- Canonical cardinality equivalence `G ≃ PeterWeylIndex G`. -/
noncomputable def peterWeylEquiv : G ≃ PeterWeylIndex G :=
  Fintype.equivOfCardEq card_peterWeylIndex.symm

/-- Column orthonormality `(peterWeylMatrix G)ᴴ * peterWeylMatrix G = 1`. -/
@[simp, grind =] theorem conjTranspose_peterWeylMatrix_mul_self :
    (peterWeylMatrix G)ᴴ * peterWeylMatrix G = 1 := by
  ext ⟨⟨C₁, c₁⟩, r₁⟩ ⟨⟨C₂, c₂⟩, r₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set α : ℂ :=
    (((Real.sqrt (unitaryIrrepDeg G C₁ : ℝ) * Real.sqrt (unitaryIrrepDeg G C₂ : ℝ) : ℝ) : ℂ))
  have hsum : ∑ x : G, ((peterWeylMatrix G)ᴴ ⟨⟨C₁, c₁⟩, r₁⟩ x *
        peterWeylMatrix G x ⟨⟨C₂, c₂⟩, r₂⟩) =
      α * ((Fintype.card G : ℂ)⁻¹ *
        ∑ s : G, unitaryIrrepHom G C₂ s c₂ r₂ * star (unitaryIrrepHom G C₁ s c₁ r₁)) := by
    have hcoeff :
        star (((Real.sqrt (unitaryIrrepDeg G C₁ : ℝ) / Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ)) *
          (((Real.sqrt (unitaryIrrepDeg G C₂ : ℝ) / Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ)) =
        α * (Fintype.card G : ℂ)⁻¹ := by
      simp only [α, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [div_mul_div_comm, Real.mul_self_sqrt hGpos.le, div_eq_mul_inv, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    simp_rw [conjTranspose_apply, peterWeylMatrix_apply]
    rw [← _root_.mul_assoc α, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ ?_
    simp only [Equiv.inv_apply, star_mul']
    rw [← hcoeff]; ring
  rw [hsum, schur_orthogonality_unitaryIrrepHom c₂ r₂ c₁ r₁]
  by_cases hC : C₂ = C₁
  · subst hC; rw [dite_eq_left rfl]
    by_cases hcr : c₂ = c₁ ∧ r₂ = r₁
    · rcases hcr with ⟨rfl, rfl⟩
      have hdpos : (0 : ℝ) < unitaryIrrepDeg G C₂ := Nat.cast_pos.mpr (unitaryIrrepDeg_pos C₂)
      simp only [α, and_self, ↓reduceIte, Real.mul_self_sqrt hdpos.le, Complex.ofReal_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (unitaryIrrepDeg_pos C₂).ne')
    · have hne : (⟨⟨C₂, c₁⟩, r₁⟩ : PeterWeylIndex G) ≠ ⟨⟨C₂, c₂⟩, r₂⟩ :=
        fun heq ↦ by cases heq; exact hcr ⟨rfl, rfl⟩
      rw [ite_eq_right hcr, mul_zero, ite_eq_right hne]
  · have hne : (⟨⟨C₁, c₁⟩, r₁⟩ : PeterWeylIndex G) ≠ ⟨⟨C₂, c₂⟩, r₂⟩ :=
      fun heq ↦ hC (congrArg (fun u ↦ u.1.1) heq).symm
    rw [dite_eq_right hC, mul_zero, ite_eq_right hne]

/-- Row orthonormality `peterWeylMatrix G * (peterWeylMatrix G)ᴴ = 1`. -/
@[simp, grind =] theorem peterWeylMatrix_mul_conjTranspose_self :
    peterWeylMatrix G * (peterWeylMatrix G)ᴴ = 1 := by
  let U : Matrix G G ℂ := (peterWeylMatrix G).submatrix (Equiv.refl G) (peterWeylEquiv G)
  have hUU : Uᴴ * U = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_peterWeylMatrix_mul_self,
      submatrix_one_equiv]
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mpr hUU
  rwa [conjTranspose_submatrix, submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id] at hUU'

@[simp, grind =] theorem conjTranspose_rightPeterWeylMatrix_mul_self :
    (rightPeterWeylMatrix G)ᴴ * rightPeterWeylMatrix G = 1 := by
  rw [rightPeterWeylMatrix_def, conjTranspose_mul, conjTranspose_invPermMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (invPermMatrix G), invPermMatrix_mul_self, Matrix.one_mul,
    conjTranspose_peterWeylMatrix_mul_self]

@[simp, grind =] theorem rightPeterWeylMatrix_mul_conjTranspose_self :
    rightPeterWeylMatrix G * (rightPeterWeylMatrix G)ᴴ = 1 := by
  rw [rightPeterWeylMatrix_def, conjTranspose_mul, conjTranspose_invPermMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (peterWeylMatrix G), peterWeylMatrix_mul_conjTranspose_self,
    Matrix.one_mul, invPermMatrix_mul_self]

/-- Intertwining identity `leftRegularPermMatrix g * peterWeylMatrix G = peterWeylMatrix G *
sigmaBlockDiagonal (fun p ↦ unitaryIrrepHom G p.1 g)`. -/
theorem leftRegularPermMatrix_mul_peterWeylMatrix (g : G) :
    leftRegularPermMatrix g * peterWeylMatrix G =
      peterWeylMatrix G *
        sigmaBlockDiagonal (fun p : PeterWeylBlock G ↦ unitaryIrrepHom G p.1 g) := by
  ext x ⟨⟨C, c⟩, r⟩
  have hlhs : (leftRegularPermMatrix g * peterWeylMatrix G) x ⟨⟨C, c⟩, r⟩ =
      peterWeylMatrix G (g⁻¹ * x) ⟨⟨C, c⟩, r⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (g⁻¹ * x)]
    · simp [mul_inv_cancel_left]
    · intro y _ hy; simp [show x ≠ g * y from fun h ↦ hy (by symm; rw [h, inv_mul_cancel_left])]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have hrhs : (peterWeylMatrix G *
        sigmaBlockDiagonal (fun p : PeterWeylBlock G ↦ unitaryIrrepHom G p.1 g)) x ⟨⟨C, c⟩, r⟩ =
      ∑ s : Fin (unitaryIrrepDeg G C),
        peterWeylMatrix G x ⟨⟨C, c⟩, s⟩ * unitaryIrrepHom G C g s r := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single ⟨C, c⟩]
    · simp
    · intro q _ hq
      exact Finset.sum_eq_zero fun s _ ↦ by rw [sigmaBlockDiagonal_apply_ne _ hq]; simp
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [hlhs, hrhs, peterWeylMatrix_apply]; dsimp only
  rw [show (g⁻¹ * x)⁻¹ = x⁻¹ * g by group, map_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [peterWeylMatrix_apply]; dsimp only; rw [mul_assoc]

/-- Peter–Weyl block-diagonalization of left-regular permutation matrices. -/
theorem conjTranspose_peterWeylMatrix_mul_leftRegularPermMatrix_mul (g : G) :
    (peterWeylMatrix G)ᴴ * leftRegularPermMatrix g * peterWeylMatrix G =
      sigmaBlockDiagonal (fun p : PeterWeylBlock G ↦ unitaryIrrepHom G p.1 g) := by
  rw [Matrix.mul_assoc, leftRegularPermMatrix_mul_peterWeylMatrix, ← Matrix.mul_assoc,
    conjTranspose_peterWeylMatrix_mul_self, Matrix.one_mul]

/-- **Babai's Unitary Block-Diagonalization Theorem (left Cayley matrices)**:
`(peterWeylMatrix G)ᴴ * leftCayleyMatrix w * peterWeylMatrix G` is `sigmaBlockDiagonal` with
diagonal block `cayleyFourierBlock w C` at `(C, c)` repeated `d C` times. -/
theorem conjTranspose_peterWeylMatrix_mul_leftCayleyMatrix_mul (w : G → ℂ) :
    (peterWeylMatrix G)ᴴ * leftCayleyMatrix w * peterWeylMatrix G =
      sigmaBlockDiagonal (fun p : PeterWeylBlock G ↦ cayleyFourierBlock w p.1) := by
  rw [leftCayleyMatrix_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  have hstep : ∀ g : G,
      (peterWeylMatrix G)ᴴ * (w g • leftRegularPermMatrix g) * peterWeylMatrix G =
        w g • sigmaBlockDiagonal (fun p : PeterWeylBlock G ↦ unitaryIrrepHom G p.1 g) := fun g ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_peterWeylMatrix_mul_leftRegularPermMatrix_mul]
  simp_rw [hstep, sigmaBlockDiagonal_eq_blockDiagonal']
  ext ⟨p, r⟩ ⟨q, s⟩; rw [Matrix.sum_apply]
  by_cases hpq : p = q
  · subst hpq; simp [cayleyFourierBlock_apply]
  · simp [blockDiagonal'_apply_ne _ _ _ hpq]

/-- **Babai's Unitary Block-Diagonalization Theorem (right Cayley matrices)**. -/
theorem conjTranspose_rightPeterWeylMatrix_mul_rightCayleyMatrix_mul (w : G → ℂ) :
    (rightPeterWeylMatrix G)ᴴ * rightCayleyMatrix w * rightPeterWeylMatrix G =
      sigmaBlockDiagonal (fun p : PeterWeylBlock G ↦ cayleyFourierBlock w p.1) := by
  rw [rightPeterWeylMatrix_def, conjTranspose_mul]
  calc (peterWeylMatrix G)ᴴ * (invPermMatrix G)ᴴ * rightCayleyMatrix w *
        (invPermMatrix G * peterWeylMatrix G)
      = (peterWeylMatrix G)ᴴ * ((invPermMatrix G)ᴴ * rightCayleyMatrix w * invPermMatrix G) *
          peterWeylMatrix G := by simp [Matrix.mul_assoc]
    _ = _ := by
        rw [conjTranspose_invPermMatrix_mul_rightCayleyMatrix_mul,
          conjTranspose_peterWeylMatrix_mul_leftCayleyMatrix_mul]

/-- **Babai's Characteristic Polynomial Factorization (left Cayley matrices)**:
`(leftCayleyMatrix w).charpoly = ∏ C : ConjClasses G, (∑ g : G, w g • R_C g).charpoly ^ (d C)`. -/
theorem charpoly_leftCayleyMatrix (w : G → ℂ) :
    (leftCayleyMatrix w).charpoly =
      ∏ C : ConjClasses G, (cayleyFourierBlock w C).charpoly ^ unitaryIrrepDeg G C := by
  have hrect := charpoly_mul_comm_of_le
    ((peterWeylMatrix G)ᴴ * leftCayleyMatrix w) (peterWeylMatrix G)
    (le_of_eq card_peterWeylIndex.symm)
  rw [card_peterWeylIndex, Nat.sub_self, pow_zero, one_mul, ← Matrix.mul_assoc,
    peterWeylMatrix_mul_conjTranspose_self, Matrix.one_mul,
    conjTranspose_peterWeylMatrix_mul_leftCayleyMatrix_mul,
    sigmaBlockDiagonal_eq_blockDiagonal', charpoly_blockDiagonal', Fintype.prod_sigma] at hrect
  exact hrect.symm.trans (Finset.prod_congr rfl fun C _ ↦ by
    dsimp only; exact Fin.prod_const (unitaryIrrepDeg G C) (cayleyFourierBlock w C).charpoly)

/-- **Babai's Characteristic Polynomial Factorization (right Cayley matrices)**. -/
theorem charpoly_rightCayleyMatrix (w : G → ℂ) :
    (rightCayleyMatrix w).charpoly =
      ∏ C : ConjClasses G, (cayleyFourierBlock w C).charpoly ^ unitaryIrrepDeg G C := by
  rw [charpoly_rightCayleyMatrix_eq_leftCayleyMatrix, charpoly_leftCayleyMatrix]

/-- Multiset decomposition of complex characteristic roots of `leftCayleyMatrix w`. -/
theorem roots_charpoly_leftCayleyMatrix (w : G → ℂ) :
    ((leftCayleyMatrix w).charpoly).roots =
      ∑ C : ConjClasses G, unitaryIrrepDeg G C • ((cayleyFourierBlock w C).charpoly).roots := by
  rw [charpoly_leftCayleyMatrix, Polynomial.roots_prod]
  · exact Finset.sum_congr rfl fun C _ ↦ Polynomial.roots_pow _ _
  · rw [Finset.prod_ne_zero_iff]
    exact fun C _ ↦ ((cayleyFourierBlock w C).charpoly_monic.pow _).ne_zero

/-- Multiset decomposition of complex characteristic roots of `rightCayleyMatrix w`. -/
theorem roots_charpoly_rightCayleyMatrix (w : G → ℂ) :
    ((rightCayleyMatrix w).charpoly).roots =
      ∑ C : ConjClasses G, unitaryIrrepDeg G C • ((cayleyFourierBlock w C).charpoly).roots := by
  rw [charpoly_rightCayleyMatrix_eq_leftCayleyMatrix, roots_charpoly_leftCayleyMatrix]

private noncomputable def eigenBlockMatrix {w : G → ℂ} (hw : ∀ g : G, w g⁻¹ = star (w g)) :
    Matrix (PeterWeylIndex G) (PeterWeylIndex G) ℂ :=
  blockDiagonal' (fun p : PeterWeylBlock G ↦
    ((isHermitian_cayleyFourierBlock hw p.1).eigenvectorUnitary :
      Matrix (Fin (unitaryIrrepDeg G p.1)) (Fin (unitaryIrrepDeg G p.1)) ℂ))

/-- Unitary matrix `U ∈ Matrix.unitaryGroup G ℂ` scalar-diagonalizing `leftCayleyMatrix w` when
`∀ g : G, w g⁻¹ = star (w g)`. -/
noncomputable def leftCayleyEigenUnitary {w : G → ℂ} (hw : ∀ g : G, w g⁻¹ = star (w g)) :
    Matrix.unitaryGroup G ℂ :=
  ⟨(peterWeylMatrix G * eigenBlockMatrix hw).submatrix (Equiv.refl G) (peterWeylEquiv G), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv]
    have hV : (eigenBlockMatrix hw)ᴴ * eigenBlockMatrix hw = 1 := by
      dsimp only [eigenBlockMatrix]
      rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      have h1 : (fun p : PeterWeylBlock G ↦
          (((isHermitian_cayleyFourierBlock hw p.1).eigenvectorUnitary :
            Matrix (Fin (unitaryIrrepDeg G p.1)) (Fin (unitaryIrrepDeg G p.1)) ℂ))ᴴ *
            ((isHermitian_cayleyFourierBlock hw p.1).eigenvectorUnitary :
              Matrix (Fin (unitaryIrrepDeg G p.1)) (Fin (unitaryIrrepDeg G p.1)) ℂ)) = 1 :=
        funext fun p ↦ by
          simpa only [star_eq_conjTranspose, Pi.one_apply] using
            (isHermitian_cayleyFourierBlock hw p.1).eigenvectorUnitary.property.1
      rw [h1, blockDiagonal'_one]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (peterWeylMatrix G)ᴴ,
      conjTranspose_peterWeylMatrix_mul_self, Matrix.one_mul, hV, submatrix_one_equiv]⟩

/-- **Babai's Unitary Scalar Diagonalization (left Cayley matrices)**:
when `∀ g : G, w g⁻¹ = star (w g)`, `(leftCayleyEigenUnitary hw)ᴴ * leftCayleyMatrix w *
leftCayleyEigenUnitary hw` is diagonal, repeating each eigenvalue of `cayleyFourierBlock w C`
`d C` times along `peterWeylEquiv G`. -/
theorem conjTranspose_leftCayleyEigenUnitary_mul {w : G → ℂ} (hw : ∀ g : G, w g⁻¹ = star (w g)) :
    (leftCayleyEigenUnitary hw : Matrix G G ℂ)ᴴ * leftCayleyMatrix w *
        (leftCayleyEigenUnitary hw : Matrix G G ℂ) =
      diagonal (fun x : G ↦
        (((isHermitian_cayleyFourierBlock hw (peterWeylEquiv G x).1.1).eigenvalues
          (peterWeylEquiv G x).2 : ℝ) : ℂ)) := by
  let W := peterWeylMatrix G * eigenBlockMatrix hw
  have hU : (leftCayleyEigenUnitary hw : Matrix G G ℂ) =
      W.submatrix (Equiv.refl G) (peterWeylEquiv G) := by rfl
  have hblock : ∀ p : PeterWeylBlock G,
      (((isHermitian_cayleyFourierBlock hw p.1).eigenvectorUnitary :
        Matrix (Fin (unitaryIrrepDeg G p.1)) (Fin (unitaryIrrepDeg G p.1)) ℂ))ᴴ *
        cayleyFourierBlock w p.1 *
        ((isHermitian_cayleyFourierBlock hw p.1).eigenvectorUnitary :
          Matrix (Fin (unitaryIrrepDeg G p.1)) (Fin (unitaryIrrepDeg G p.1)) ℂ) =
      diagonal (fun r : Fin (unitaryIrrepDeg G p.1) ↦
        (((isHermitian_cayleyFourierBlock hw p.1).eigenvalues r : ℝ) : ℂ)) := fun p ↦ by
    have hspec := (isHermitian_cayleyFourierBlock hw p.1).conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hspec
  have hWV : Wᴴ * leftCayleyMatrix w * W =
      diagonal (fun idx : PeterWeylIndex G ↦
        (((isHermitian_cayleyFourierBlock hw idx.1.1).eigenvalues idx.2 : ℝ) : ℂ)) := by
    calc Wᴴ * leftCayleyMatrix w * W
        = (eigenBlockMatrix hw)ᴴ *
            ((peterWeylMatrix G)ᴴ * leftCayleyMatrix w * peterWeylMatrix G) *
            eigenBlockMatrix hw := by simp [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = (eigenBlockMatrix hw)ᴴ *
            blockDiagonal' (fun p : PeterWeylBlock G ↦ cayleyFourierBlock w p.1) *
            eigenBlockMatrix hw := by
          rw [conjTranspose_peterWeylMatrix_mul_leftCayleyMatrix_mul,
            sigmaBlockDiagonal_eq_blockDiagonal']
      _ = blockDiagonal' (fun p : PeterWeylBlock G ↦ diagonal (fun r : Fin (unitaryIrrepDeg G p.1) ↦
            (((isHermitian_cayleyFourierBlock hw p.1).eigenvalues r : ℝ) : ℂ))) := by
          dsimp only [eigenBlockMatrix]
          rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
          simp_rw [hblock]
      _ = _ := blockDiagonal'_diagonal _
  have hid : leftCayleyMatrix w = (leftCayleyMatrix w).submatrix (Equiv.refl G) (Equiv.refl G) :=
    rfl
  rw [hU, conjTranspose_submatrix]
  conv_lhs => rw [hid]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hWV]; ext x y; simp [diagonal_apply]

/-- Unitary matrix `U' ∈ Matrix.unitaryGroup G ℂ` scalar-diagonalizing `rightCayleyMatrix w` when
`∀ g : G, w g⁻¹ = star (w g)`. -/
noncomputable def rightCayleyEigenUnitary {w : G → ℂ} (hw : ∀ g : G, w g⁻¹ = star (w g)) :
    Matrix.unitaryGroup G ℂ :=
  ⟨invPermMatrix G, invPermMatrix_mem_unitaryGroup⟩ * leftCayleyEigenUnitary hw

/-- **Babai's Unitary Scalar Diagonalization (right Cayley matrices)**. -/
theorem conjTranspose_rightCayleyEigenUnitary_mul {w : G → ℂ} (hw : ∀ g : G, w g⁻¹ = star (w g)) :
    (rightCayleyEigenUnitary hw : Matrix G G ℂ)ᴴ * rightCayleyMatrix w *
        (rightCayleyEigenUnitary hw : Matrix G G ℂ) =
      diagonal (fun x : G ↦
        (((isHermitian_cayleyFourierBlock hw (peterWeylEquiv G x).1.1).eigenvalues
          (peterWeylEquiv G x).2 : ℝ) : ℂ)) := by
  have hcoe : (rightCayleyEigenUnitary hw : Matrix G G ℂ) =
      invPermMatrix G * (leftCayleyEigenUnitary hw : Matrix G G ℂ) := by rfl
  rw [hcoe, conjTranspose_mul]
  calc (leftCayleyEigenUnitary hw : Matrix G G ℂ)ᴴ * (invPermMatrix G)ᴴ * rightCayleyMatrix w *
        (invPermMatrix G * (leftCayleyEigenUnitary hw : Matrix G G ℂ))
      = (leftCayleyEigenUnitary hw : Matrix G G ℂ)ᴴ *
          ((invPermMatrix G)ᴴ * rightCayleyMatrix w * invPermMatrix G) *
          (leftCayleyEigenUnitary hw : Matrix G G ℂ) := by simp [Matrix.mul_assoc]
    _ = _ := by
        rw [conjTranspose_invPermMatrix_mul_rightCayleyMatrix_mul,
          conjTranspose_leftCayleyEigenUnitary_mul]

/-- For any complex Hermitian matrix `A : Matrix n n ℂ` and any `μ : ℂ`, the complex Euclidean
eigenspace dimension `Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin A - μ • id))` equals
`(A.charpoly).roots.count μ`. -/
theorem IsHermitian.finrank_ker_toEuclideanLin_sub_eq_count_roots
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin A - μ • LinearMap.id)) =
      (A.charpoly).roots.count μ := by
  have hker : LinearMap.ker (Matrix.toEuclideanLin A - μ • LinearMap.id) =
      Module.End.eigenspace (Matrix.toEuclideanLin A) μ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, Module.End.mem_eigenspace_iff]
  rw [hker, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    finrank_euclideanSpace μ, hA.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, Function.comp_apply, Finset.card_def,
    Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- **Eigenvalue multiplicity lower bound (algebraic, left Cayley)**: every root `μ` of
`(cayleyFourierBlock w C).charpoly` has multiplicity `≥ d C` in `(leftCayleyMatrix w).charpoly`. -/
theorem unitaryIrrepDeg_le_count_roots_leftCayleyMatrix (w : G → ℂ) (C : ConjClasses G)
    {μ : ℂ} (hμ : ((cayleyFourierBlock w C).charpoly).IsRoot μ) :
    unitaryIrrepDeg G C ≤ ((leftCayleyMatrix w).charpoly).roots.count μ := by
  rw [roots_charpoly_leftCayleyMatrix, Multiset.count_sum']
  have h1 : 1 ≤ ((cayleyFourierBlock w C).charpoly).roots.count μ :=
    Multiset.one_le_count_iff_mem.mpr
      ((Polynomial.mem_roots (cayleyFourierBlock w C).charpoly_monic.ne_zero).mpr hμ)
  calc unitaryIrrepDeg G C = unitaryIrrepDeg G C * 1 := (mul_one _).symm
    _ ≤ unitaryIrrepDeg G C * ((cayleyFourierBlock w C).charpoly).roots.count μ :=
        Nat.mul_le_mul_left _ h1
    _ = (unitaryIrrepDeg G C • ((cayleyFourierBlock w C).charpoly).roots).count μ := by
        rw [Multiset.count_nsmul]
    _ ≤ _ := Finset.single_le_sum
        (f := fun D ↦ (unitaryIrrepDeg G D • ((cayleyFourierBlock w D).charpoly).roots).count μ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)

/-- **Eigenvalue multiplicity lower bound (algebraic, right Cayley)**. -/
theorem unitaryIrrepDeg_le_count_roots_rightCayleyMatrix (w : G → ℂ) (C : ConjClasses G)
    {μ : ℂ} (hμ : ((cayleyFourierBlock w C).charpoly).IsRoot μ) :
    unitaryIrrepDeg G C ≤ ((rightCayleyMatrix w).charpoly).roots.count μ := by
  rw [charpoly_rightCayleyMatrix_eq_leftCayleyMatrix]
  exact unitaryIrrepDeg_le_count_roots_leftCayleyMatrix w C hμ

/-- **Eigenvalue multiplicity lower bound (Euclidean eigenspace, left Cayley)**. -/
theorem unitaryIrrepDeg_le_finrank_ker_leftCayleyMatrix {w : G → ℂ}
    (hw : ∀ g : G, w g⁻¹ = star (w g)) (C : ConjClasses G) {θ : ℝ}
    (hθ : ((cayleyFourierBlock w C).charpoly).IsRoot (θ : ℂ)) :
    unitaryIrrepDeg G C ≤
      Module.finrank ℂ
        (LinearMap.ker (Matrix.toEuclideanLin (leftCayleyMatrix w) - (θ : ℂ) • LinearMap.id)) := by
  rw [((isHermitian_leftCayleyMatrix_iff w).mpr hw).finrank_ker_toEuclideanLin_sub_eq_count_roots]
  exact unitaryIrrepDeg_le_count_roots_leftCayleyMatrix w C hθ

/-- **Eigenvalue multiplicity lower bound (Euclidean eigenspace, right Cayley)**. -/
theorem unitaryIrrepDeg_le_finrank_ker_rightCayleyMatrix {w : G → ℂ}
    (hw : ∀ g : G, w g⁻¹ = star (w g)) (C : ConjClasses G) {θ : ℝ}
    (hθ : ((cayleyFourierBlock w C).charpoly).IsRoot (θ : ℂ)) :
    unitaryIrrepDeg G C ≤
      Module.finrank ℂ
        (LinearMap.ker (Matrix.toEuclideanLin (rightCayleyMatrix w) - (θ : ℂ) • LinearMap.id)) := by
  rw [((isHermitian_rightCayleyMatrix_iff w).mpr hw).finrank_ker_toEuclideanLin_sub_eq_count_roots]
  exact unitaryIrrepDeg_le_count_roots_rightCayleyMatrix w C hθ
end BabaiSpectrum

end Matrix

namespace SimpleGraph

section MulCayleySpectrum
open scoped Pointwise
variable {G : Type*} [Group G] [Fintype G] {S : Set G}

private lemma cayleyFourierBlock_indicator_eq_sum [Fintype S] (C : ConjClasses G) :
    Matrix.cayleyFourierBlock (S.indicator (1 : G → ℂ)) C =
      ∑ g ∈ S.toFinset, Matrix.unitaryIrrepHom G C g := by
  classical
  rw [Matrix.cayleyFourierBlock_def, ← Finset.sum_subset (Finset.subset_univ S.toFinset)]
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_toFinset.mp hg), Pi.one_apply, one_smul]
  · intro g _ hg
    rw [Set.indicator_of_notMem (mt Set.mem_toFinset.mpr hg), zero_smul]

variable [DecidableEq G]

/-- **Babai's Block-Diagonalization for Undirected Cayley Graphs**. -/
theorem conjTranspose_rightPeterWeylMatrix_mul_adjMatrix_mulCayley_mul [Fintype S]
    [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    (Matrix.rightPeterWeylMatrix G)ᴴ * (SimpleGraph.mulCayley S).adjMatrix ℂ *
        Matrix.rightPeterWeylMatrix G =
      Matrix.sigmaBlockDiagonal
        (fun p : Matrix.PeterWeylBlock G ↦ ∑ g ∈ S.toFinset, Matrix.unitaryIrrepHom G p.1 g) := by
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl,
    Matrix.conjTranspose_rightPeterWeylMatrix_mul_rightCayleyMatrix_mul]
  simp_rw [cayleyFourierBlock_indicator_eq_sum]

/-- **Babai's Characteristic Polynomial Factorization for `SimpleGraph.mulCayley S`**. -/
theorem charpoly_adjMatrix_mulCayley_complex [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    ((SimpleGraph.mulCayley S).adjMatrix ℂ).charpoly =
      ∏ C : ConjClasses G,
        (Matrix.cayleyFourierBlock (S.indicator 1) C).charpoly ^ Matrix.unitaryIrrepDeg G C := by
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl, Matrix.charpoly_rightCayleyMatrix]

/-- Finset-sum form of `SimpleGraph.charpoly_adjMatrix_mulCayley_complex`. -/
theorem charpoly_adjMatrix_mulCayley_eq_prod_sum_toFinset [Fintype S]
    [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    ((SimpleGraph.mulCayley S).adjMatrix ℂ).charpoly =
      ∏ C : ConjClasses G,
        (∑ g ∈ S.toFinset, Matrix.unitaryIrrepHom G C g).charpoly ^ Matrix.unitaryIrrepDeg G C := by
  rw [charpoly_adjMatrix_mulCayley_complex hS_symm hS_irrefl]
  exact Finset.prod_congr rfl fun C _ ↦ by rw [cayleyFourierBlock_indicator_eq_sum]

/-- Unitary matrix `U'' ∈ Matrix.unitaryGroup G ℂ` scalar-diagonalizing
`(SimpleGraph.mulCayley S).adjMatrix ℂ` (`S = S⁻¹`, `1 ∉ S`). -/
noncomputable def mulCayleyEigenUnitary (hS_symm : S = S⁻¹) : Matrix.unitaryGroup G ℂ :=
  Matrix.rightCayleyEigenUnitary (indicator_one_inv_eq_star hS_symm)

/-- **Babai's Unitary Scalar Diagonalization for `SimpleGraph.mulCayley S`**. -/
theorem conjTranspose_mulCayleyEigenUnitary_mul [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    (mulCayleyEigenUnitary hS_symm : Matrix G G ℂ)ᴴ * (SimpleGraph.mulCayley S).adjMatrix ℂ *
        (mulCayleyEigenUnitary hS_symm : Matrix G G ℂ) =
      Matrix.diagonal (fun x : G ↦
        (((Matrix.isHermitian_cayleyFourierBlock (indicator_one_inv_eq_star hS_symm)
          (Matrix.peterWeylEquiv G x).1.1).eigenvalues
          (Matrix.peterWeylEquiv G x).2 : ℝ) : ℂ)) := by
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl]
  exact Matrix.conjTranspose_rightCayleyEigenUnitary_mul (indicator_one_inv_eq_star hS_symm)

/-- **Eigenvalue multiplicity lower bound for `SimpleGraph.mulCayley S`**. -/
theorem unitaryIrrepDeg_le_finrank_ker_adjMatrix_mulCayley
    [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) (C : ConjClasses G) {θ : ℝ}
    (hθ : ((Matrix.cayleyFourierBlock (S.indicator 1) C).charpoly).IsRoot (θ : ℂ)) :
    Matrix.unitaryIrrepDeg G C ≤
      Module.finrank ℂ
        (LinearMap.ker (Matrix.toEuclideanLin ((SimpleGraph.mulCayley S).adjMatrix ℂ) -
          (θ : ℂ) • LinearMap.id)) := by
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl]
  exact Matrix.unitaryIrrepDeg_le_finrank_ker_rightCayleyMatrix
    (indicator_one_inv_eq_star hS_symm) C hθ
end MulCayleySpectrum

end SimpleGraph

/-! ### 4. Non-Abelian Repeated-Eigenvalue Corollary and Concrete Witnesses -/

namespace Matrix

section NonAbelianMultiplicity
variable {G : Type*} [Group G] [Fintype G]

/-- A finite group `G` is abelian if and only if every unitary irreducible degree
`unitaryIrrepDeg G C` equals `1`. -/
theorem isMulCommutative_iff_forall_unitaryIrrepDeg_eq_one :
    IsMulCommutative G ↔ ∀ C : ConjClasses G, unitaryIrrepDeg G C = 1 := by
  classical
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [TauCeti.isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ) (G := G),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum := sum_unitaryIrrepDeg_sq (G := G)
  refine ⟨fun hcard C ↦ ?_, fun hall ↦ by simpa [hall] using hsum⟩
  have h1 : ∑ _ : ConjClasses G, 1 = Fintype.card G := by simpa using hcard
  have hle : ∀ D : ConjClasses G, 1 ≤ unitaryIrrepDeg G D ^ 2 := fun D ↦ by
    have hp := one_le_unitaryIrrepDeg (G := G) D; nlinarith
  have heq := (Finset.sum_eq_sum_iff_of_le (fun D _ ↦ hle D)).mp
    (h1.trans hsum.symm) C (Finset.mem_univ C)
  have hp := one_le_unitaryIrrepDeg (G := G) C; nlinarith

/-- A finite group `G` is non-abelian if and only if there exists `C : ConjClasses G` with
`2 ≤ unitaryIrrepDeg G C`. -/
theorem not_isMulCommutative_iff_exists_two_le_unitaryIrrepDeg :
    ¬ IsMulCommutative G ↔ ∃ C : ConjClasses G, 2 ≤ unitaryIrrepDeg G C := by
  rw [isMulCommutative_iff_forall_unitaryIrrepDeg_eq_one]; push Not
  refine exists_congr fun C ↦ ?_
  have hp := one_le_unitaryIrrepDeg (G := G) C; omega

/-- Every finite non-abelian group possesses at least one unitary irreducible representation of
degree `≥ 2`. -/
theorem exists_two_le_unitaryIrrepDeg_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    ∃ C : ConjClasses G, 2 ≤ unitaryIrrepDeg G C :=
  not_isMulCommutative_iff_exists_two_le_unitaryIrrepDeg.mp hG

private lemma exists_real_root_cayleyFourierBlock {w : G → ℂ}
    (hw : ∀ g : G, w g⁻¹ = star (w g)) (C : ConjClasses G) :
    ∃ θ : ℝ, ((cayleyFourierBlock w C).charpoly).IsRoot (θ : ℂ) := by
  let hM := isHermitian_cayleyFourierBlock hw C
  let i₀ : Fin (unitaryIrrepDeg G C) := ⟨0, unitaryIrrepDeg_pos C⟩
  refine ⟨hM.eigenvalues i₀, ?_⟩
  rw [Polynomial.IsRoot.def, hM.charpoly_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨i₀, Finset.mem_univ i₀, by simp⟩

variable [DecidableEq G]

/-- **Non-Abelian Repeated-Eigenvalue Theorem (left Cayley matrices)**: on any finite non-abelian
group `G`, every Hermitian Cayley matrix `leftCayleyMatrix w` (`∀ g, w g⁻¹ = star (w g)`) possesses
a real eigenvalue `θ : ℝ` with algebraic multiplicity and complex Euclidean eigenspace dimension
`≥ 2`. -/
theorem exists_repeated_eigenvalue_leftCayleyMatrix (hG : ¬ IsMulCommutative G) {w : G → ℂ}
    (hw : ∀ g : G, w g⁻¹ = star (w g)) :
    ∃ θ : ℝ,
      2 ≤ ((leftCayleyMatrix w).charpoly).roots.count (θ : ℂ) ∧
        2 ≤ Module.finrank ℂ
          (LinearMap.ker
            (Matrix.toEuclideanLin (leftCayleyMatrix w) - (θ : ℂ) • LinearMap.id)) := by
  obtain ⟨C, hC⟩ := exists_two_le_unitaryIrrepDeg_of_not_isMulCommutative hG
  obtain ⟨θ, hθ⟩ := exists_real_root_cayleyFourierBlock hw C
  exact ⟨θ, hC.trans (unitaryIrrepDeg_le_count_roots_leftCayleyMatrix w C hθ),
    hC.trans (unitaryIrrepDeg_le_finrank_ker_leftCayleyMatrix hw C hθ)⟩

/-- **Non-Abelian Repeated-Eigenvalue Theorem (right Cayley matrices)**. -/
theorem exists_repeated_eigenvalue_rightCayleyMatrix (hG : ¬ IsMulCommutative G) {w : G → ℂ}
    (hw : ∀ g : G, w g⁻¹ = star (w g)) :
    ∃ θ : ℝ,
      2 ≤ ((rightCayleyMatrix w).charpoly).roots.count (θ : ℂ) ∧
        2 ≤ Module.finrank ℂ
          (LinearMap.ker
            (Matrix.toEuclideanLin (rightCayleyMatrix w) - (θ : ℂ) • LinearMap.id)) := by
  obtain ⟨C, hC⟩ := exists_two_le_unitaryIrrepDeg_of_not_isMulCommutative hG
  obtain ⟨θ, hθ⟩ := exists_real_root_cayleyFourierBlock hw C
  exact ⟨θ, hC.trans (unitaryIrrepDeg_le_count_roots_rightCayleyMatrix w C hθ),
    hC.trans (unitaryIrrepDeg_le_finrank_ker_rightCayleyMatrix hw C hθ)⟩
end NonAbelianMultiplicity

end Matrix

namespace SimpleGraph

section NonAbelianCayleyGraphsAndWitnesses
open scoped Pointwise

/-- **Babai's Non-Abelian Cayley Graph Multiplicity Theorem**: for every finite non-abelian group
`G` and every symmetric loop-free generating set `S ⊆ G` (`S = S⁻¹`, `1 ∉ S`), the complex
adjacency matrix `(SimpleGraph.mulCayley S).adjMatrix ℂ` admits a real eigenvalue `θ : ℝ` of
algebraic multiplicity `≥ 2` and complex Euclidean eigenspace dimension `≥ 2`. -/
theorem exists_repeated_eigenvalue_mulCayley {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) {S : Set G} [DecidableRel (SimpleGraph.mulCayley S).Adj]
    (hS_symm : S = S⁻¹) (hS_irrefl : (1 : G) ∉ S) :
    ∃ θ : ℝ,
      2 ≤ (((SimpleGraph.mulCayley S).adjMatrix ℂ).charpoly).roots.count (θ : ℂ) ∧
        2 ≤ Module.finrank ℂ
          (LinearMap.ker (Matrix.toEuclideanLin ((SimpleGraph.mulCayley S).adjMatrix ℂ) -
            (θ : ℂ) • LinearMap.id)) := by
  rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl]
  exact Matrix.exists_repeated_eigenvalue_rightCayleyMatrix hG (indicator_one_inv_eq_star hS_symm)

/-- The symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ is non-abelian. -/
theorem not_isMulCommutative_perm_fin_three : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
  intro hcomm
  have heq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := mul_comm' _ _
  revert heq; decide

/-- The set of three transpositions $\{(0\,1), (1\,2), (0\,2)\} \subseteq S_3$. -/
def permFinThreeSwapSet : Set (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2}

/-- Definitional expansion of `SimpleGraph.permFinThreeSwapSet`. -/
theorem permFinThreeSwapSet_def :
    permFinThreeSwapSet = {Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} := by rfl

@[simp, grind =] theorem mem_permFinThreeSwapSet_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ permFinThreeSwapSet ↔
      σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 := by
  simp [permFinThreeSwapSet_def]

/-- Decidable membership in `SimpleGraph.permFinThreeSwapSet`. -/
instance instDecidablePredMemPermFinThreeSwapSet : DecidablePred (· ∈ permFinThreeSwapSet) :=
  fun σ ↦ decidable_of_iff _ (mem_permFinThreeSwapSet_iff σ).symm

/-- `permFinThreeSwapSet` is closed under inversion (`S = S⁻¹`). -/
theorem permFinThreeSwapSet_symm : permFinThreeSwapSet = permFinThreeSwapSet⁻¹ := by
  ext σ; simp only [Set.mem_inv, mem_permFinThreeSwapSet_iff]; revert σ; decide

/-- `permFinThreeSwapSet` is loop-free (`1 ∉ S`). -/
theorem one_notMem_permFinThreeSwapSet : (1 : Equiv.Perm (Fin 3)) ∉ permFinThreeSwapSet := by
  rw [mem_permFinThreeSwapSet_iff]; decide

/-- **Concrete Non-Abelian Witness on $S_3$**: `Equiv.Perm (Fin 3)` is non-abelian, admits a
unitary irreducible representation of degree `≥ 2`, and its transposition Cayley graph
`SimpleGraph.mulCayley permFinThreeSwapSet` has a real adjacency eigenvalue of algebraic and
geometric multiplicity `≥ 2`. -/
theorem exists_repeated_eigenvalue_mulCayley_perm_fin_three :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      permFinThreeSwapSet.Nonempty ∧
      permFinThreeSwapSet = permFinThreeSwapSet⁻¹ ∧
      (1 : Equiv.Perm (Fin 3)) ∉ permFinThreeSwapSet ∧
      (∃ C : ConjClasses (Equiv.Perm (Fin 3)),
        2 ≤ Matrix.unitaryIrrepDeg (Equiv.Perm (Fin 3)) C) ∧
      ∃ θ : ℝ,
        2 ≤ (((SimpleGraph.mulCayley permFinThreeSwapSet).adjMatrix ℂ).charpoly).roots.count
          (θ : ℂ) ∧
        2 ≤ Module.finrank ℂ
          (LinearMap.ker
            (Matrix.toEuclideanLin ((SimpleGraph.mulCayley permFinThreeSwapSet).adjMatrix ℂ) -
              (θ : ℂ) • LinearMap.id)) :=
  ⟨not_isMulCommutative_perm_fin_three, ⟨Equiv.swap 0 1, by simp⟩, permFinThreeSwapSet_symm,
    one_notMem_permFinThreeSwapSet,
    Matrix.exists_two_le_unitaryIrrepDeg_of_not_isMulCommutative
      not_isMulCommutative_perm_fin_three,
    exists_repeated_eigenvalue_mulCayley not_isMulCommutative_perm_fin_three
      permFinThreeSwapSet_symm one_notMem_permFinThreeSwapSet⟩

/-- Non-identity singleton generating set `{ofAdd 1}` of `Multiplicative (ZMod 2)`. -/
def zmodTwoGenSet : Set (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd (1 : ZMod 2)}

/-- Definitional expansion of `SimpleGraph.zmodTwoGenSet`. -/
theorem zmodTwoGenSet_def : zmodTwoGenSet = {Multiplicative.ofAdd (1 : ZMod 2)} := by rfl

@[simp, grind =] theorem mem_zmodTwoGenSet_iff (x : Multiplicative (ZMod 2)) :
    x ∈ zmodTwoGenSet ↔ x = Multiplicative.ofAdd (1 : ZMod 2) := by simp [zmodTwoGenSet_def]

/-- Decidable membership in `SimpleGraph.zmodTwoGenSet`. -/
instance instDecidablePredMemZmodTwoGenSet : DecidablePred (· ∈ zmodTwoGenSet) :=
  fun x ↦ decidable_of_iff _ (mem_zmodTwoGenSet_iff x).symm

/-- **Abelian Sharpness Counterexample on $C_2$**: on the abelian group `Multiplicative (ZMod 2)`
with symmetric loop-free generating set `zmodTwoGenSet`, every real scalar `θ : ℝ` has algebraic
multiplicity `≤ 1` and Euclidean eigenspace dimension `≤ 1` in
`(SimpleGraph.mulCayley zmodTwoGenSet).adjMatrix ℂ`, showing that `¬ IsMulCommutative G` cannot be
omitted in `SimpleGraph.exists_repeated_eigenvalue_mulCayley`. -/
theorem forall_eigenvalue_multiplicity_le_one_mulCayley_zmod_two :
    IsMulCommutative (Multiplicative (ZMod 2)) ∧
      zmodTwoGenSet = zmodTwoGenSet⁻¹ ∧
      (1 : Multiplicative (ZMod 2)) ∉ zmodTwoGenSet ∧
      ∀ θ : ℝ,
        (((SimpleGraph.mulCayley zmodTwoGenSet).adjMatrix ℂ).charpoly).roots.count (θ : ℂ) ≤ 1 ∧
        Module.finrank ℂ
          (LinearMap.ker
            (Matrix.toEuclideanLin ((SimpleGraph.mulCayley zmodTwoGenSet).adjMatrix ℂ) -
              (θ : ℂ) • LinearMap.id)) ≤ 1 := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₁_inv : g₁⁻¹ = g₁ := by decide
  have hg₁_ne : (1 : Multiplicative (ZMod 2)) ≠ g₁ := by decide
  have hS_symm : zmodTwoGenSet = zmodTwoGenSet⁻¹ := by
    ext x; simp only [Set.mem_inv, mem_zmodTwoGenSet_iff]
    exact ⟨fun h ↦ by rw [h, hg₁_inv], fun h ↦ by rw [← inv_inv x, h, hg₁_inv]⟩
  have hS_irrefl : (1 : Multiplicative (ZMod 2)) ∉ zmodTwoGenSet := by simpa using hg₁_ne
  refine ⟨inferInstance, hS_symm, hS_irrefl, fun θ ↦ ?_⟩
  let e : Multiplicative (ZMod 2) ≃ Fin 2 :=
    { toFun := fun x ↦ if x = 1 then 0 else 1
      invFun := fun i ↦ if i = 0 then 1 else g₁
      left_inv := fun x ↦ by
        have hx : x = 1 ∨ x = g₁ := by revert x; decide
        rcases hx with rfl | rfl <;> simp [hg₁_ne.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hg₁_ne.symm] }
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hadj : (SimpleGraph.mulCayley zmodTwoGenSet).Adj 1 g₁ := by
    rw [SimpleGraph.mulCayley_adj]; decide
  have hre : Matrix.reindex e e ((SimpleGraph.mulCayley zmodTwoGenSet).adjMatrix ℂ) = M₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, e, hadj, hadj.symm]
  have hchar : ((SimpleGraph.mulCayley zmodTwoGenSet).adjMatrix ℂ).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    rw [← Matrix.charpoly_reindex e, hre, Matrix.charpoly_fin_two]
    simp [M₂, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
  have hcount :
      (((SimpleGraph.mulCayley zmodTwoGenSet).adjMatrix ℂ).charpoly).roots.count (θ : ℂ) ≤ 1 := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℂ)) (Polynomial.X_sub_C_ne_zero (-1 : ℂ))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_singleton]
    by_cases h1 : (θ : ℂ) = 1
    · rw [h1]; norm_num
    · by_cases h2 : (θ : ℂ) = -1
      · rw [h2]; norm_num
      · simp [h1, h2]
  have hHerm : ((SimpleGraph.mulCayley zmodTwoGenSet).adjMatrix ℂ).IsHermitian := by
    rw [adjMatrix_mulCayley_eq_rightCayleyMatrix hS_symm hS_irrefl,
      Matrix.isHermitian_rightCayleyMatrix_iff]
    exact indicator_one_inv_eq_star hS_symm
  exact ⟨hcount, by
    rw [Matrix.IsHermitian.finrank_ker_toEuclideanLin_sub_eq_count_roots hHerm]; exact hcount⟩

end NonAbelianCayleyGraphsAndWitnesses

end SimpleGraph
