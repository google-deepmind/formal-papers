module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart

/-!
# Planar `P_1` Triangle Finite Elements and Discrete Surface Operators

Planar `P_1` triangle finite element geometry and discrete surface mesh operators
on canonical `Mathlib` types (`Fin 3 → ℝ × ℝ`, `Matrix`, `ℂ`): quarter-turn rotation, opposite
edges, signed area, orientation predicates, exact `P_1` gradients with affine reproduction,
generalized elliptic stiffness matrices, skew-symmetric discrete signed-area matrices and block
pairings, area-weighted dual face-graph Laplacians with explicit Euler `L^2` stability under a CFL
bound, and discrete edge metrics / vertex Gaussian curvature.

## Main declarations

* `FiniteElement.PlanarTriangle.rot90`, `oppositeEdge`, `signedArea`, `IsNondegenerate`,
  `IsPositivelyOriented`, `unitRightTriangle`, `signedArea_eq_zero_of_eq`.
* `unnormalizedP1Grad`, `p1Grad`, `p1GradBasis`, `p1Grad_affine`, `p1Grad_dot_sub_eq`.
* `quadForm2`, `localStiffnessEntry`, `ellipticStiffnessMatrix`, `isSymm_ellipticStiffnessMatrix`,
  `dotProduct_ellipticStiffnessMatrix_mulVec`, `ellipticStiffnessMatrix_quadForm_nonneg`,
  `posSemidef_ellipticStiffnessMatrix`, `dotProduct_ellipticStiffnessMatrix_one_mulVec`.
* `localSignedAreaForm`, `localSignedAreaForm_eq_signedArea`, `localAreaEntry`, `signedAreaMatrix`,
  `areaBlockMatrix`, `transpose_signedAreaMatrix`, `isSymm_areaBlockMatrix`,
  `dotProduct_areaBlockMatrix_signedAreaMatrix`.
* `dualLaplacian`, `dualLaplacianComplex`, `dualDirichletEnergy`, `dualDirichletEnergyComplex`,
  `dualEulerStep`, `dualEulerIter`, `dualEulerStepComplex`, `dualEulerIterComplex`,
  `sum_area_mul_dualLaplacian_eq_zero`, `sum_area_mul_mul_dualLaplacian_eq_neg_energy`,
  `sum_area_mul_dualEulerIterComplex_eq`, `sum_area_mul_norm_sq_dualEulerStepComplex`,
  `sum_area_mul_norm_sq_dualEulerStepComplex_le`,
  `sum_area_mul_norm_sq_dualEulerIterComplex_le_of_cfl`.
* `IsDiscreteEdgeMetric`, `discreteGaussianCurvature`, `IsFlatDiscreteCurvature`,
  `sum_discreteGaussianCurvature_eq`.
-/

public section

namespace FiniteElement.PlanarTriangle

open scoped Matrix

/-! ### 1. Planar Triangle Geometry and Orientation -/

section TriangleGeometry

/-- Counterclockwise quarter-turn rotation `(x, y) ↦ (-y, x)` on `ℝ × ℝ`. -/
def rot90 (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

theorem rot90_def (p : ℝ × ℝ) : rot90 p = (-p.2, p.1) := by rfl

@[simp, grind =] theorem rot90_apply (x y : ℝ) : rot90 (x, y) = (-y, x) := by rfl

@[simp, grind =] theorem rot90_fst (p : ℝ × ℝ) : (rot90 p).1 = -p.2 := by rfl

@[simp, grind =] theorem rot90_snd (p : ℝ × ℝ) : (rot90 p).2 = p.1 := by rfl

@[simp] theorem rot90_zero : rot90 0 = 0 := by ext <;> simp

@[simp] theorem rot90_neg (p : ℝ × ℝ) : rot90 (-p) = -rot90 p := by ext <;> simp

@[simp] theorem rot90_add (p q : ℝ × ℝ) : rot90 (p + q) = rot90 p + rot90 q := by
  ext <;> simp [add_comm]

@[simp] theorem rot90_sub (p q : ℝ × ℝ) : rot90 (p - q) = rot90 p - rot90 q := by
  ext <;> simp [sub_eq_add_neg, add_comm]

@[simp] theorem rot90_smul (c : ℝ) (p : ℝ × ℝ) : rot90 (c • p) = c • rot90 p := by ext <;> simp

@[simp] theorem rot90_rot90 (p : ℝ × ℝ) : rot90 (rot90 p) = -p := by ext <;> simp

/-- A planar vector is orthogonal to its quarter-turn rotation. -/
theorem dot_rot90_self (p : ℝ × ℝ) : p.1 * (rot90 p).1 + p.2 * (rot90 p).2 = 0 := by
  simp only [rot90_fst, rot90_snd]; ring

/-- Oriented edge opposite vertex `i` of `T : Fin 3 → ℝ × ℝ`, given by `T (i + 2) - T (i + 1)`. -/
def oppositeEdge (T : Fin 3 → ℝ × ℝ) (i : Fin 3) : ℝ × ℝ := T (i + 2) - T (i + 1)

theorem oppositeEdge_def (T : Fin 3 → ℝ × ℝ) :
    oppositeEdge T = fun i ↦ T (i + 2) - T (i + 1) := by rfl

@[simp, grind =] theorem oppositeEdge_apply (T : Fin 3 → ℝ × ℝ) (i : Fin 3) :
    oppositeEdge T i = T (i + 2) - T (i + 1) := by rfl

/-- The three oriented opposite edges of any planar triangle sum to zero. -/
theorem sum_oppositeEdge_eq_zero (T : Fin 3 → ℝ × ℝ) : ∑ i : Fin 3, oppositeEdge T i = 0 := by
  rw [Fin.sum_univ_three]; ext <;> simp [oppositeEdge_apply]

/-- Signed area of `T : Fin 3 → ℝ × ℝ`, half the `2 × 2` determinant of `T 1 - T 0` and
`T 2 - T 0`. -/
noncomputable def signedArea (T : Fin 3 → ℝ × ℝ) : ℝ :=
  (((T 1).1 - (T 0).1) * ((T 2).2 - (T 0).2) - ((T 2).1 - (T 0).1) * ((T 1).2 - (T 0).2)) / 2

theorem signedArea_def (T : Fin 3 → ℝ × ℝ) :
    signedArea T = (((T 1).1 - (T 0).1) * ((T 2).2 - (T 0).2) -
      ((T 2).1 - (T 0).1) * ((T 1).2 - (T 0).2)) / 2 := by rfl

/-- A planar triangle is nondegenerate when its signed area is nonzero. -/
def IsNondegenerate (T : Fin 3 → ℝ × ℝ) : Prop := signedArea T ≠ 0

theorem isNondegenerate_def (T : Fin 3 → ℝ × ℝ) : IsNondegenerate T ↔ signedArea T ≠ 0 := Iff.rfl

@[simp, grind =] theorem isNondegenerate_iff (T : Fin 3 → ℝ × ℝ) :
    IsNondegenerate T ↔ signedArea T ≠ 0 := Iff.rfl

/-- A planar triangle is positively oriented when its signed area is strictly positive. -/
def IsPositivelyOriented (T : Fin 3 → ℝ × ℝ) : Prop := 0 < signedArea T

theorem isPositivelyOriented_def (T : Fin 3 → ℝ × ℝ) :
    IsPositivelyOriented T ↔ 0 < signedArea T := Iff.rfl

@[simp, grind =] theorem isPositivelyOriented_iff (T : Fin 3 → ℝ × ℝ) :
    IsPositivelyOriented T ↔ 0 < signedArea T := Iff.rfl

/-- Every positively oriented planar triangle is nondegenerate. -/
theorem IsPositivelyOriented.isNondegenerate {T : Fin 3 → ℝ × ℝ}
    (hT : IsPositivelyOriented T) : IsNondegenerate T := ne_of_gt hT

/-- Every positively oriented planar triangle has nonnegative signed area. -/
theorem IsPositivelyOriented.signedArea_nonneg {T : Fin 3 → ℝ × ℝ}
    (hT : IsPositivelyOriented T) : 0 ≤ signedArea T := le_of_lt hT

/-- Standard unit right triangle with vertices `(0, 0)`, `(1, 0)`, and `(0, 1)`, extracted from
the canonical `FiniteElement.refTriangle2D`. -/
noncomputable def unitRightTriangle : Fin 3 → ℝ × ℝ :=
  fun i ↦ ((FiniteElement.refTriangle2D.points i).ofLp 0,
    (FiniteElement.refTriangle2D.points i).ofLp 1)

theorem unitRightTriangle_def : unitRightTriangle = ![(0, 0), (1, 0), (0, 1)] := by
  ext i <;> fin_cases i <;> rfl

@[simp, grind =] theorem signedArea_unitRightTriangle : signedArea unitRightTriangle = 1 / 2 := by
  simp [signedArea_def, unitRightTriangle_def]

/-- The unit right triangle is positively oriented. -/
theorem isPositivelyOriented_unitRightTriangle : IsPositivelyOriented unitRightTriangle := by
  rw [isPositivelyOriented_iff, signedArea_unitRightTriangle]; norm_num

/-- Collinear degenerate triangle with vertices `(0, 0)`, `(1, 0)`, and `(2, 0)`. -/
def degenerateTriangle : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (2, 0)]

theorem degenerateTriangle_def : degenerateTriangle = ![(0, 0), (1, 0), (2, 0)] := by rfl

@[simp, grind =] theorem signedArea_degenerateTriangle : signedArea degenerateTriangle = 0 := by
  simp [signedArea_def, degenerateTriangle_def]

/-- Clockwise reversed right triangle with vertices `(0, 0)`, `(0, 1)`, and `(1, 0)`. -/
def reversedRightTriangle : Fin 3 → ℝ × ℝ := ![(0, 0), (0, 1), (1, 0)]

theorem reversedRightTriangle_def : reversedRightTriangle = ![(0, 0), (0, 1), (1, 0)] := by rfl

@[simp, grind =] theorem signedArea_reversedRightTriangle :
    signedArea reversedRightTriangle = -(1 / 2) := by
  norm_num [signedArea_def, reversedRightTriangle_def]

/-- Non-vacuity witness for `IsPositivelyOriented`. -/
theorem exists_isPositivelyOriented : ∃ T : Fin 3 → ℝ × ℝ, IsPositivelyOriented T :=
  ⟨unitRightTriangle, isPositivelyOriented_unitRightTriangle⟩

/-- Non-vacuity witness for `IsNondegenerate`. -/
theorem exists_isNondegenerate : ∃ T : Fin 3 → ℝ × ℝ, IsNondegenerate T :=
  ⟨unitRightTriangle, isPositivelyOriented_unitRightTriangle.isNondegenerate⟩

/-- Non-tautology witness for `IsNondegenerate`. -/
theorem exists_not_isNondegenerate : ∃ T : Fin 3 → ℝ × ℝ, ¬ IsNondegenerate T :=
  ⟨degenerateTriangle, by simp⟩

/-- Non-tautology witness separating `IsNondegenerate` from `IsPositivelyOriented`. -/
theorem exists_isNondegenerate_not_isPositivelyOriented :
    ∃ T : Fin 3 → ℝ × ℝ, IsNondegenerate T ∧ ¬ IsPositivelyOriented T :=
  ⟨reversedRightTriangle,
    by rw [isNondegenerate_iff, signedArea_reversedRightTriangle]; norm_num,
    by rw [isPositivelyOriented_iff, signedArea_reversedRightTriangle]; norm_num⟩

/-- If two distinct vertices of a planar triangle coincide, its signed area vanishes. -/
theorem signedArea_eq_zero_of_eq {T : Fin 3 → ℝ × ℝ} {k₁ k₂ : Fin 3}
    (hne : k₁ ≠ k₂) (heq : T k₁ = T k₂) : signedArea T = 0 := by
  fin_cases k₁ <;> fin_cases k₂ <;>
    first
    | exact absurd rfl hne
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq; rw [signedArea_def, heq]; ring)

end TriangleGeometry

/-! ### 2. Piecewise-Linear (`P_1`) Triangle Gradient -/

section P1Gradient

variable (T : Fin 3 → ℝ × ℝ)

/-- Unnormalized `P_1` triangle gradient `∑ i, u i • rot90 (oppositeEdge T i)`. -/
def unnormalizedP1Grad (u : Fin 3 → ℝ) : ℝ × ℝ := ∑ i : Fin 3, u i • rot90 (oppositeEdge T i)

theorem unnormalizedP1Grad_def (u : Fin 3 → ℝ) :
    unnormalizedP1Grad T u = ∑ i : Fin 3, u i • rot90 (oppositeEdge T i) := by rfl

private lemma unnormalizedP1Grad_fst (u : Fin 3 → ℝ) :
    (unnormalizedP1Grad T u).1 =
      u 0 * ((T 1).2 - (T 2).2) + u 1 * ((T 2).2 - (T 0).2) + u 2 * ((T 0).2 - (T 1).2) := by
  simp only [unnormalizedP1Grad_def, Fin.sum_univ_three, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, rot90_fst, oppositeEdge_apply, Prod.snd_sub]
  change u 0 * -((T 2).2 - (T 1).2) + u 1 * -((T 0).2 - (T 2).2) +
    u 2 * -((T 1).2 - (T 0).2) = _
  ring

private lemma unnormalizedP1Grad_snd (u : Fin 3 → ℝ) :
    (unnormalizedP1Grad T u).2 =
      u 0 * ((T 2).1 - (T 1).1) + u 1 * ((T 0).1 - (T 2).1) + u 2 * ((T 1).1 - (T 0).1) := by
  simp only [unnormalizedP1Grad_def, Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, rot90_snd, oppositeEdge_apply, Prod.fst_sub]
  rfl

/-- Constant gradient on `T` of the `P_1` linear function with nodal values `u`. -/
noncomputable def p1Grad (u : Fin 3 → ℝ) : ℝ × ℝ :=
  (2 * signedArea T)⁻¹ • unnormalizedP1Grad T u

theorem p1Grad_def (u : Fin 3 → ℝ) :
    p1Grad T u = (2 * signedArea T)⁻¹ • unnormalizedP1Grad T u := by rfl

/-- Constant gradient on `T` of the `k`-th `P_1` nodal basis function. -/
noncomputable def p1GradBasis (k : Fin 3) : ℝ × ℝ :=
  (2 * signedArea T)⁻¹ • rot90 (oppositeEdge T k)

theorem p1GradBasis_def (k : Fin 3) :
    p1GradBasis T k = (2 * signedArea T)⁻¹ • rot90 (oppositeEdge T k) := by rfl

/-- Expansion of `p1Grad T u` as a linear combination of the nodal basis gradients `p1GradBasis`. -/
theorem p1Grad_eq_sum_p1GradBasis (u : Fin 3 → ℝ) :
    p1Grad T u = ∑ k : Fin 3, u k • p1GradBasis T k := by
  rw [p1Grad_def, unnormalizedP1Grad_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [p1GradBasis_def, smul_comm]

@[simp] theorem p1Grad_zero : p1Grad T 0 = 0 := by simp [p1Grad_def, unnormalizedP1Grad_def]

@[simp] theorem p1Grad_add (u v : Fin 3 → ℝ) : p1Grad T (u + v) = p1Grad T u + p1Grad T v := by
  simp only [p1Grad_def, unnormalizedP1Grad_def, Pi.add_apply, add_smul, Finset.sum_add_distrib,
    smul_add]

@[simp] theorem p1Grad_sub (u v : Fin 3 → ℝ) : p1Grad T (u - v) = p1Grad T u - p1Grad T v := by
  simp only [p1Grad_def, unnormalizedP1Grad_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
    smul_sub]

@[simp] theorem p1Grad_smul (c : ℝ) (u : Fin 3 → ℝ) : p1Grad T (c • u) = c • p1Grad T u := by
  simp only [p1Grad_def, unnormalizedP1Grad_def, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum]
  rw [smul_comm]

@[simp] theorem p1Grad_const (c : ℝ) : p1Grad T (fun _ ↦ c) = 0 := by
  have hsum : ∑ i : Fin 3, rot90 (oppositeEdge T i) = 0 := by
    rw [Fin.sum_univ_three]; ext <;> simp [oppositeEdge_apply]
  rw [p1Grad_def, unnormalizedP1Grad_def, ← Finset.smul_sum, hsum, smul_zero, smul_zero]

/-- The three `P_1` nodal basis gradients on any planar triangle sum to zero. -/
theorem sum_p1GradBasis_eq_zero : ∑ k : Fin 3, p1GradBasis T k = 0 := by
  simpa [p1Grad_eq_sum_p1GradBasis] using p1Grad_const T 1

/-- Affine reproduction: on any nondegenerate triangle `T`, `p1Grad T` recovers `(a, b)` from the
nodal samples of `(x, y) ↦ a * x + b * y + c`. -/
theorem p1Grad_affine {T : Fin 3 → ℝ × ℝ} (hT : IsNondegenerate T) (a b c : ℝ) :
    p1Grad T (fun k ↦ a * (T k).1 + b * (T k).2 + c) = (a, b) := by
  have h2A : 2 * signedArea T ≠ 0 := mul_ne_zero two_ne_zero hT
  ext
  · rw [p1Grad_def, Prod.smul_fst, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h2A,
      unnormalizedP1Grad_fst, signedArea_def]; ring
  · rw [p1Grad_def, Prod.smul_snd, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h2A,
      unnormalizedP1Grad_snd, signedArea_def]; ring

/-- Edge-difference identity: on any nondegenerate triangle `T`, the inner product of `p1Grad T u`
with any vertex displacement `T k₁ - T k₂` equals `u k₁ - u k₂`. -/
theorem p1Grad_dot_sub_eq {T : Fin 3 → ℝ × ℝ} (hT : IsNondegenerate T)
    (u : Fin 3 → ℝ) (k₁ k₂ : Fin 3) :
    (p1Grad T u).1 * ((T k₁).1 - (T k₂).1) + (p1Grad T u).2 * ((T k₁).2 - (T k₂).2) =
      u k₁ - u k₂ := by
  have h2A : 2 * signedArea T ≠ 0 := mul_ne_zero two_ne_zero hT
  have hfac :
      (p1Grad T u).1 * ((T k₁).1 - (T k₂).1) + (p1Grad T u).2 * ((T k₁).2 - (T k₂).2) =
        (2 * signedArea T)⁻¹ * ((unnormalizedP1Grad T u).1 * ((T k₁).1 - (T k₂).1) +
          (unnormalizedP1Grad T u).2 * ((T k₁).2 - (T k₂).2)) := by
    simp only [p1Grad_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hfac, inv_mul_eq_iff_eq_mul₀ h2A, unnormalizedP1Grad_fst, unnormalizedP1Grad_snd,
    signedArea_def]
  fin_cases k₁ <;> fin_cases k₂ <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)

end P1Gradient

/-! ### 3. Generalized Elliptic Stiffness Matrix -/

section EllipticStiffness

section QuadForm

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- Planar bilinear form `pᵀ A q` associated with a `2 × 2` real matrix `A`. -/
def quadForm2 (p q : ℝ × ℝ) : ℝ :=
  p.1 * (A 0 0 * q.1 + A 0 1 * q.2) + p.2 * (A 1 0 * q.1 + A 1 1 * q.2)

theorem quadForm2_def (p q : ℝ × ℝ) :
    quadForm2 A p q =
      p.1 * (A 0 0 * q.1 + A 0 1 * q.2) + p.2 * (A 1 0 * q.1 + A 1 1 * q.2) := by rfl

@[simp, grind =] theorem quadForm2_apply (x₁ y₁ x₂ y₂ : ℝ) :
    quadForm2 A (x₁, y₁) (x₂, y₂) =
      x₁ * (A 0 0 * x₂ + A 0 1 * y₂) + y₁ * (A 1 0 * x₂ + A 1 1 * y₂) := by rfl

@[simp] theorem quadForm2_zero_left (q : ℝ × ℝ) : quadForm2 A 0 q = 0 := by simp [quadForm2_def]

@[simp] theorem quadForm2_zero_right (p : ℝ × ℝ) : quadForm2 A p 0 = 0 := by simp [quadForm2_def]

theorem quadForm2_add_left (p₁ p₂ q : ℝ × ℝ) :
    quadForm2 A (p₁ + p₂) q = quadForm2 A p₁ q + quadForm2 A p₂ q := by
  simp only [quadForm2_def, Prod.fst_add, Prod.snd_add]; ring

theorem quadForm2_add_right (p q₁ q₂ : ℝ × ℝ) :
    quadForm2 A p (q₁ + q₂) = quadForm2 A p q₁ + quadForm2 A p q₂ := by
  simp only [quadForm2_def, Prod.fst_add, Prod.snd_add]; ring

theorem quadForm2_smul_left (c : ℝ) (p q : ℝ × ℝ) :
    quadForm2 A (c • p) q = c * quadForm2 A p q := by
  simp only [quadForm2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem quadForm2_smul_right (c : ℝ) (p q : ℝ × ℝ) :
    quadForm2 A p (c • q) = c * quadForm2 A p q := by
  simp only [quadForm2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem quadForm2_sum_left {ι : Type*} (s : Finset ι) (p : ι → ℝ × ℝ) (q : ℝ × ℝ) :
    quadForm2 A (∑ i ∈ s, p i) q = ∑ i ∈ s, quadForm2 A (p i) q := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, quadForm2_add_left, ih, Finset.sum_insert ha]

theorem quadForm2_sum_right {ι : Type*} (s : Finset ι) (p : ℝ × ℝ) (q : ι → ℝ × ℝ) :
    quadForm2 A p (∑ i ∈ s, q i) = ∑ i ∈ s, quadForm2 A p (q i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, quadForm2_add_right, ih, Finset.sum_insert ha]

/-- Symmetry of `quadForm2 A` when `A` is symmetric. -/
theorem quadForm2_symm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (p q : ℝ × ℝ) :
    quadForm2 A p q = quadForm2 A q p := by
  have h01 : A 1 0 = A 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hA 0) 1
  rw [quadForm2_def, quadForm2_def, h01]; ring

/-- Identification of `quadForm2 A p q` with `![p.1, p.2] ⬝ᵥ (A *ᵥ ![q.1, q.2])`. -/
theorem quadForm2_eq_dotProduct_mulVec (p q : ℝ × ℝ) :
    quadForm2 A p q = ![p.1, p.2] ⬝ᵥ (A *ᵥ ![q.1, q.2]) := by
  simp only [quadForm2_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Nonnegativity of `quadForm2 A p p` for a positive semidefinite `2 × 2` matrix `A`. -/
theorem quadForm2_nonneg_of_posSemidef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) (p : ℝ × ℝ) : 0 ≤ quadForm2 A p p := by
  rw [quadForm2_eq_dotProduct_mulVec]; simpa using hA.dotProduct_mulVec_nonneg ![p.1, p.2]

end QuadForm

/-- Local element stiffness entry `(1 / 2) * signedArea T * quadForm2 A (∇φ_i) (∇φ_j)`. -/
noncomputable def localStiffnessEntry (T : Fin 3 → ℝ × ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 3) : ℝ :=
  (1 / 2) * signedArea T * quadForm2 A (p1GradBasis T i) (p1GradBasis T j)

theorem localStiffnessEntry_def (T : Fin 3 → ℝ × ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 3) :
    localStiffnessEntry T A i j =
      (1 / 2) * signedArea T * quadForm2 A (p1GradBasis T i) (p1GradBasis T j) := by rfl

/-- Symmetry of the local element stiffness entries for symmetric elliptic tensors. -/
theorem localStiffnessEntry_symm {T : Fin 3 → ℝ × ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (i j : Fin 3) : localStiffnessEntry T A i j = localStiffnessEntry T A j i := by
  rw [localStiffnessEntry_def, localStiffnessEntry_def, quadForm2_symm hA]

section GlobalStiffness

variable {F V : Type*} [Fintype F] [DecidableEq V]

/-- Global generalized elliptic `P_1` stiffness matrix assembled over a finite face set `F`. -/
noncomputable def ellipticStiffnessMatrix (ι : F → Fin 3 → V) (W : F → Fin 3 → ℝ × ℝ)
    (A : F → Matrix (Fin 2) (Fin 2) ℝ) : Matrix V V ℝ :=
  Matrix.of fun v₁ v₂ ↦ ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
    if ι f i = v₁ ∧ ι f j = v₂ then localStiffnessEntry (W f) (A f) i j else 0

theorem ellipticStiffnessMatrix_def (ι : F → Fin 3 → V) (W : F → Fin 3 → ℝ × ℝ)
    (A : F → Matrix (Fin 2) (Fin 2) ℝ) :
    ellipticStiffnessMatrix ι W A = Matrix.of fun v₁ v₂ ↦ ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
      if ι f i = v₁ ∧ ι f j = v₂ then localStiffnessEntry (W f) (A f) i j else 0 := by rfl

@[simp, grind =] theorem ellipticStiffnessMatrix_apply (ι : F → Fin 3 → V) (W : F → Fin 3 → ℝ × ℝ)
    (A : F → Matrix (Fin 2) (Fin 2) ℝ) (v₁ v₂ : V) :
    ellipticStiffnessMatrix ι W A v₁ v₂ = ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
      if ι f i = v₁ ∧ ι f j = v₂ then localStiffnessEntry (W f) (A f) i j else 0 := by rfl

/-- The generalized elliptic stiffness matrix is symmetric whenever every face tensor is
symmetric. -/
theorem isSymm_ellipticStiffnessMatrix {ι : F → Fin 3 → V} {W : F → Fin 3 → ℝ × ℝ}
    {A : F → Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ f, (A f).IsSymm) :
    (ellipticStiffnessMatrix ι W A).IsSymm := by
  ext v₁ v₂; simp only [Matrix.transpose_apply, ellipticStiffnessMatrix_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ι f i = v₁ ∧ ι f j = v₂
  · simp [h, localStiffnessEntry_symm (hA f)]
  · have h' : ¬ (ι f j = v₂ ∧ ι f i = v₁) := fun hji ↦ h ⟨hji.2, hji.1⟩; simp [h, h']

private lemma sum_vertex_pair_assembled [Fintype V]
    (ι : F → Fin 3 → V) (entry : F → Fin 3 → Fin 3 → ℝ) (u v : V → ℝ) :
    u ⬝ᵥ (Matrix.of (fun v₁ v₂ ↦ ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
        if ι f i = v₁ ∧ ι f j = v₂ then entry f i j else 0) *ᵥ v) =
      ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3, u (ι f i) * entry f i j * v (ι f j) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ v₁ : V, ∑ v₂ : V, ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
        u v₁ * ((if ι f i = v₁ ∧ ι f j = v₂ then entry f i j else 0) * v v₂)
      = ∑ v₁ : V, ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3, ∑ v₂ : V,
          (if ι f i = v₁ ∧ ι f j = v₂ then u v₁ * entry f i j * v v₂ else 0) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3, ∑ v₁ : V, ∑ v₂ : V,
          (if ι f i = v₁ ∧ ι f j = v₂ then u v₁ * entry f i j * v v₂ else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    _ = ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3, u (ι f i) * entry f i j * v (ι f j) := by
          refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : ∀ v₁ : V,
              (∑ v₂ : V, if ι f i = v₁ ∧ ι f j = v₂ then u v₁ * entry f i j * v v₂ else 0) =
                if ι f i = v₁ then u v₁ * entry f i j * v (ι f j) else 0 := fun v₁ ↦ by
            by_cases hi : ι f i = v₁ <;> simp [hi]
          simp [h1]

/-- Quadratic energy identity for the generalized elliptic stiffness matrix: `uᵀ L_A u` equals
the sum over faces of `(1 / 2) * signedArea (W f) * quadForm2 (A f) (∇u|_f) (∇u|_f)`. -/
theorem dotProduct_ellipticStiffnessMatrix_mulVec [Fintype V]
    (ι : F → Fin 3 → V) (W : F → Fin 3 → ℝ × ℝ) (A : F → Matrix (Fin 2) (Fin 2) ℝ) (u : V → ℝ) :
    u ⬝ᵥ (ellipticStiffnessMatrix ι W A *ᵥ u) =
      ∑ f : F, (1 / 2) * signedArea (W f) *
        quadForm2 (A f) (p1Grad (W f) (fun k ↦ u (ι f k)))
          (p1Grad (W f) (fun k ↦ u (ι f k))) := by
  rw [ellipticStiffnessMatrix_def, sum_vertex_pair_assembled]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [p1Grad_eq_sum_p1GradBasis, quadForm2_sum_left]
  simp only [quadForm2_sum_right, quadForm2_smul_left, quadForm2_smul_right, Finset.mul_sum,
    localStiffnessEntry_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `uᵀ L_A u` when faces have nonnegative signed area and each `quadForm2 (A f)`
is nonnegative on the diagonal. -/
theorem ellipticStiffnessMatrix_quadForm_nonneg [Fintype V]
    {ι : F → Fin 3 → V} {W : F → Fin 3 → ℝ × ℝ} {A : F → Matrix (Fin 2) (Fin 2) ℝ}
    (hArea : ∀ f, 0 ≤ signedArea (W f)) (hA : ∀ f p, 0 ≤ quadForm2 (A f) p p) (u : V → ℝ) :
    0 ≤ u ⬝ᵥ (ellipticStiffnessMatrix ι W A *ᵥ u) := by
  rw [dotProduct_ellipticStiffnessMatrix_mulVec]
  exact Finset.sum_nonneg fun f _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hArea f)) (hA f _)

/-- Positive semidefiniteness of `ellipticStiffnessMatrix` when every face has nonnegative signed
area and every face tensor `A f` is positive semidefinite. -/
theorem posSemidef_ellipticStiffnessMatrix [Finite V]
    {ι : F → Fin 3 → V} {W : F → Fin 3 → ℝ × ℝ} {A : F → Matrix (Fin 2) (Fin 2) ℝ}
    (hArea : ∀ f, 0 ≤ signedArea (W f)) (hA : ∀ f, (A f).PosSemidef) :
    (ellipticStiffnessMatrix ι W A).PosSemidef := by
  have := Fintype.ofFinite V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_ellipticStiffnessMatrix fun f ↦ by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact (hA f).1
  · simpa using ellipticStiffnessMatrix_quadForm_nonneg hArea
      (fun f p ↦ quadForm2_nonneg_of_posSemidef (hA f) p) u

/-- Constant vertex functions lie in the kernel of `ellipticStiffnessMatrix`. -/
theorem ellipticStiffnessMatrix_mulVec_const [Fintype V]
    (ι : F → Fin 3 → V) (W : F → Fin 3 → ℝ × ℝ) (A : F → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    ellipticStiffnessMatrix ι W A *ᵥ (fun _ ↦ c) = 0 := by
  ext v₁
  let e : V → ℝ := Pi.single v₁ 1
  have hlhs : (ellipticStiffnessMatrix ι W A *ᵥ (fun _ ↦ c)) v₁ =
      e ⬝ᵥ (ellipticStiffnessMatrix ι W A *ᵥ (fun _ ↦ c)) := by simp [e]
  rw [hlhs, ellipticStiffnessMatrix_def, sum_vertex_pair_assembled, Pi.zero_apply]
  refine Finset.sum_eq_zero fun f _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show ∑ j : Fin 3, e (ι f i) * localStiffnessEntry (W f) (A f) i j * c =
      e (ι f i) * c * ∑ j : Fin 3, localStiffnessEntry (W f) (A f) i j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [localStiffnessEntry_def, ← Finset.mul_sum, ← quadForm2_sum_right,
    sum_p1GradBasis_eq_zero, quadForm2_zero_right, mul_zero]

/-- The all-ones vector has zero energy under `ellipticStiffnessMatrix`. -/
theorem dotProduct_ellipticStiffnessMatrix_one_mulVec [Fintype V]
    (ι : F → Fin 3 → V) (W : F → Fin 3 → ℝ × ℝ) (A : F → Matrix (Fin 2) (Fin 2) ℝ) :
    (1 : V → ℝ) ⬝ᵥ (ellipticStiffnessMatrix ι W A *ᵥ (1 : V → ℝ)) = 0 := by
  have h1 : (1 : V → ℝ) = fun _ ↦ (1 : ℝ) := by rfl
  rw [h1, ellipticStiffnessMatrix_mulVec_const, dotProduct_zero]

end GlobalStiffness
end EllipticStiffness

/-! ### 4. Skew-Symmetric Discrete Signed Area Matrix -/

section SignedAreaMatrix

/-- Local Jacobian determinant integrated over `T` for a piecewise-linear map `(u, v)`. -/
noncomputable def localSignedAreaForm (T : Fin 3 → ℝ × ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  signedArea T * ((p1Grad T u).1 * (p1Grad T v).2 - (p1Grad T v).1 * (p1Grad T u).2)

theorem localSignedAreaForm_def (T : Fin 3 → ℝ × ℝ) (u v : Fin 3 → ℝ) :
    localSignedAreaForm T u v =
      signedArea T * ((p1Grad T u).1 * (p1Grad T v).2 - (p1Grad T v).1 * (p1Grad T u).2) := by rfl

/-- On any nondegenerate triangle `T`, `localSignedAreaForm T u v` equals the exact signed area of
the mapped triangle `k ↦ (u k, v k)`, independently of the domain geometry `T`. -/
theorem localSignedAreaForm_eq_signedArea {T : Fin 3 → ℝ × ℝ} (hT : IsNondegenerate T)
    (u v : Fin 3 → ℝ) : localSignedAreaForm T u v = signedArea (fun k ↦ (u k, v k)) := by
  have h2A : 2 * signedArea T ≠ 0 := mul_ne_zero two_ne_zero hT
  have hfac : localSignedAreaForm T u v =
      (2 * signedArea T)⁻¹ * (2⁻¹ *
        ((unnormalizedP1Grad T u).1 * (unnormalizedP1Grad T v).2 -
          (unnormalizedP1Grad T v).1 * (unnormalizedP1Grad T u).2)) := by
    simp only [localSignedAreaForm_def, p1Grad_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [h2A, hT]
  rw [hfac, inv_mul_eq_iff_eq_mul₀ h2A]
  simp only [unnormalizedP1Grad_fst, unnormalizedP1Grad_snd, signedArea_def]; ring

/-- Local skew-symmetric entry for the discrete signed-area matrix `U`. -/
noncomputable def localAreaEntry (i j : Fin 3) : ℝ :=
  if j = i + 1 then 1 / 4 else if i = j + 1 then -(1 / 4) else 0

theorem localAreaEntry_def (i j : Fin 3) :
    localAreaEntry i j = if j = i + 1 then 1 / 4 else if i = j + 1 then -(1 / 4) else 0 := by rfl

/-- Antisymmetry of `localAreaEntry`. -/
theorem localAreaEntry_antisymm (i j : Fin 3) : localAreaEntry j i = -localAreaEntry i j := by
  fin_cases i <;> fin_cases j <;> norm_num [localAreaEntry_def]

/-- Symmetric block pairing `[[0, U], [-U, 0]]` associated with a skew-symmetric matrix `U`. -/
def areaBlockMatrix {V : Type*} (U : Matrix V V ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks 0 U (-U) 0

theorem areaBlockMatrix_def {V : Type*} (U : Matrix V V ℝ) :
    areaBlockMatrix U = Matrix.fromBlocks 0 U (-U) 0 := by rfl

/-- The block area matrix `areaBlockMatrix U` is symmetric whenever `U` is skew-symmetric. -/
theorem isSymm_areaBlockMatrix {V : Type*} {U : Matrix V V ℝ} (hU : Uᵀ = -U) :
    (areaBlockMatrix U).IsSymm := by
  rw [Matrix.IsSymm, areaBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_neg, hU, neg_neg]

section GlobalArea

variable {F V : Type*} [Fintype F] [DecidableEq V]

/-- Global skew-symmetric discrete signed-area matrix `U` assembled from triangle incidence `ι`. -/
noncomputable def signedAreaMatrix (ι : F → Fin 3 → V) : Matrix V V ℝ :=
  Matrix.of fun v₁ v₂ ↦ ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
    if ι f i = v₁ ∧ ι f j = v₂ then localAreaEntry i j else 0

theorem signedAreaMatrix_def (ι : F → Fin 3 → V) :
    signedAreaMatrix ι = Matrix.of fun v₁ v₂ ↦ ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
      if ι f i = v₁ ∧ ι f j = v₂ then localAreaEntry i j else 0 := by rfl

@[simp, grind =] theorem signedAreaMatrix_apply (ι : F → Fin 3 → V) (v₁ v₂ : V) :
    signedAreaMatrix ι v₁ v₂ = ∑ f : F, ∑ i : Fin 3, ∑ j : Fin 3,
      if ι f i = v₁ ∧ ι f j = v₂ then localAreaEntry i j else 0 := by rfl

/-- The discrete signed-area matrix `signedAreaMatrix ι` is skew-symmetric: `Uᵀ = -U`. -/
theorem transpose_signedAreaMatrix (ι : F → Fin 3 → V) :
    (signedAreaMatrix ι)ᵀ = -signedAreaMatrix ι := by
  ext v₁ v₂
  simp only [Matrix.transpose_apply, Matrix.neg_apply, signedAreaMatrix_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ι f i = v₁ ∧ ι f j = v₂
  · simp only [h, and_self, ↓reduceIte]; exact localAreaEntry_antisymm i j
  · have h' : ¬ (ι f j = v₂ ∧ ι f i = v₁) := fun hji ↦ h ⟨hji.2, hji.1⟩; simp [h, h']

/-- Bilinear form identity `uᵀ U v = (1 / 2) ∑ f, signedArea (u|_f, v|_f)`. -/
theorem dotProduct_signedAreaMatrix_mulVec [Fintype V] (ι : F → Fin 3 → V) (u v : V → ℝ) :
    u ⬝ᵥ (signedAreaMatrix ι *ᵥ v) =
      (1 / 2) * ∑ f : F, signedArea (fun k ↦ (u (ι f k), v (ι f k))) := by
  rw [signedAreaMatrix_def, sum_vertex_pair_assembled, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Fin.sum_univ_three, localAreaEntry_def, signedArea_def]; norm_num; ring

/-- Quadratic form identity for `areaBlockMatrix (signedAreaMatrix ι)`: evaluating on
`Sum.elim u v` yields the exact total signed area of the piecewise-linear image `(u, v)`. -/
theorem dotProduct_areaBlockMatrix_signedAreaMatrix [Fintype V]
    (ι : F → Fin 3 → V) (u v : V → ℝ) :
    Sum.elim u v ⬝ᵥ (areaBlockMatrix (signedAreaMatrix ι) *ᵥ Sum.elim u v) =
      ∑ f : F, signedArea (fun k ↦ (u (ι f k), v (ι f k))) := by
  let U := signedAreaMatrix ι
  have hblock : areaBlockMatrix U *ᵥ Sum.elim u v = Sum.elim (U *ᵥ v) ((-U) *ᵥ u) := by
    ext x; cases x <;> simp [areaBlockMatrix_def, Matrix.fromBlocks_mulVec]
  have hdot : Sum.elim u v ⬝ᵥ Sum.elim (U *ᵥ v) ((-U) *ᵥ u) =
      u ⬝ᵥ (U *ᵥ v) + v ⬝ᵥ ((-U) *ᵥ u) := by simp [dotProduct, Fintype.sum_sum_type]
  have hsecond : v ⬝ᵥ ((-U) *ᵥ u) = u ⬝ᵥ (U *ᵥ v) := by
    rw [← transpose_signedAreaMatrix ι, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
  rw [hblock, hdot, hsecond, dotProduct_signedAreaMatrix_mulVec]; ring

end GlobalArea
end SignedAreaMatrix

/-! ### 5. Dual Face-Graph Laplacian and Explicit Euler Smoothing -/

section DualLaplacian
variable {F : Type*} [Fintype F]

section DualDefs
variable (area : F → ℝ) (w : F → F → ℝ)

/-- Area-weighted dual face-graph Laplacian `(Δ^* g)(f) = (area f)⁻¹ ∑ f', w f f' (g f' - g f)`. -/
noncomputable def dualLaplacian (g : F → ℝ) (f : F) : ℝ :=
  (area f)⁻¹ * ∑ f' : F, w f f' * (g f' - g f)

theorem dualLaplacian_def (g : F → ℝ) :
    dualLaplacian area w g = fun f ↦ (area f)⁻¹ * ∑ f' : F, w f f' * (g f' - g f) := by rfl

@[simp, grind =] theorem dualLaplacian_apply (g : F → ℝ) (f : F) :
    dualLaplacian area w g f = (area f)⁻¹ * ∑ f' : F, w f f' * (g f' - g f) := by rfl

/-- Complex-valued dual face-graph Laplacian acting componentwise on real and imaginary parts. -/
noncomputable def dualLaplacianComplex (μ : F → ℂ) (f : F) : ℂ :=
  ((dualLaplacian area w (fun f' ↦ (μ f').re) f : ℝ) : ℂ) +
    ((dualLaplacian area w (fun f' ↦ (μ f').im) f : ℝ) : ℂ) * Complex.I

theorem dualLaplacianComplex_def (μ : F → ℂ) (f : F) :
    dualLaplacianComplex area w μ f =
      ((dualLaplacian area w (fun f' ↦ (μ f').re) f : ℝ) : ℂ) +
        ((dualLaplacian area w (fun f' ↦ (μ f').im) f : ℝ) : ℂ) * Complex.I := by rfl

@[simp, grind =] theorem dualLaplacianComplex_re (μ : F → ℂ) (f : F) :
    (dualLaplacianComplex area w μ f).re = dualLaplacian area w (fun f' ↦ (μ f').re) f := by
  simp [dualLaplacianComplex_def]

@[simp, grind =] theorem dualLaplacianComplex_im (μ : F → ℂ) (f : F) :
    (dualLaplacianComplex area w μ f).im = dualLaplacian area w (fun f' ↦ (μ f').im) f := by
  simp [dualLaplacianComplex_def]

variable (τ : ℝ)
/-- Single explicit Euler smoothing step `g ↦ g + τ Δ^* g` for real face data. -/
noncomputable def dualEulerStep (g : F → ℝ) (f : F) : ℝ := g f + τ * dualLaplacian area w g f

theorem dualEulerStep_def (g : F → ℝ) :
    dualEulerStep area w τ g = fun f ↦ g f + τ * dualLaplacian area w g f := by rfl

@[simp, grind =] theorem dualEulerStep_apply (g : F → ℝ) (f : F) :
    dualEulerStep area w τ g f = g f + τ * dualLaplacian area w g f := by rfl

/-- `n`-fold iterate of explicit Euler smoothing for real face data. -/
noncomputable def dualEulerIter (n : ℕ) (g : F → ℝ) : F → ℝ := (dualEulerStep area w τ)^[n] g

theorem dualEulerIter_def (n : ℕ) (g : F → ℝ) :
    dualEulerIter area w τ n g = (dualEulerStep area w τ)^[n] g := by rfl

@[simp] theorem dualEulerIter_zero (g : F → ℝ) : dualEulerIter area w τ 0 g = g := by rfl

@[simp] theorem dualEulerIter_succ (n : ℕ) (g : F → ℝ) :
    dualEulerIter area w τ (n + 1) g = dualEulerStep area w τ (dualEulerIter area w τ n g) :=
  Function.iterate_succ_apply' _ n g

/-- Single explicit Euler smoothing step `μ ↦ μ + τ Δ^* μ` for complex face data. -/
noncomputable def dualEulerStepComplex (μ : F → ℂ) (f : F) : ℂ :=
  μ f + (τ : ℂ) * dualLaplacianComplex area w μ f

theorem dualEulerStepComplex_def (μ : F → ℂ) :
    dualEulerStepComplex area w τ μ =
      fun f ↦ μ f + (τ : ℂ) * dualLaplacianComplex area w μ f := by rfl

@[simp, grind =] theorem dualEulerStepComplex_apply (μ : F → ℂ) (f : F) :
    dualEulerStepComplex area w τ μ f = μ f + (τ : ℂ) * dualLaplacianComplex area w μ f := by rfl

theorem dualEulerStepComplex_re (μ : F → ℂ) (f : F) :
    (dualEulerStepComplex area w τ μ f).re = dualEulerStep area w τ (fun f' ↦ (μ f').re) f := by
  simp [dualEulerStepComplex_apply, dualEulerStep_apply]

theorem dualEulerStepComplex_im (μ : F → ℂ) (f : F) :
    (dualEulerStepComplex area w τ μ f).im = dualEulerStep area w τ (fun f' ↦ (μ f').im) f := by
  simp [dualEulerStepComplex_apply, dualEulerStep_apply]

/-- `n`-fold iterate of explicit Euler smoothing for complex face data. -/
noncomputable def dualEulerIterComplex (n : ℕ) (μ : F → ℂ) : F → ℂ :=
  (dualEulerStepComplex area w τ)^[n] μ

theorem dualEulerIterComplex_def (n : ℕ) (μ : F → ℂ) :
    dualEulerIterComplex area w τ n μ = (dualEulerStepComplex area w τ)^[n] μ := by rfl

@[simp] theorem dualEulerIterComplex_zero (μ : F → ℂ) :
    dualEulerIterComplex area w τ 0 μ = μ := by rfl

@[simp] theorem dualEulerIterComplex_succ (n : ℕ) (μ : F → ℂ) :
    dualEulerIterComplex area w τ (n + 1) μ =
      dualEulerStepComplex area w τ (dualEulerIterComplex area w τ n μ) :=
  Function.iterate_succ_apply' _ n μ
end DualDefs

/-- Discrete Dirichlet energy `(1 / 2) ∑ f, ∑ f', w f f' (g f' - g f)^2` on the dual face graph. -/
noncomputable def dualDirichletEnergy (w : F → F → ℝ) (g : F → ℝ) : ℝ :=
  (1 / 2) * ∑ f : F, ∑ f' : F, w f f' * (g f' - g f) ^ 2

theorem dualDirichletEnergy_def (w : F → F → ℝ) (g : F → ℝ) :
    dualDirichletEnergy w g = (1 / 2) * ∑ f : F, ∑ f' : F, w f f' * (g f' - g f) ^ 2 := by rfl

/-- Complex discrete Dirichlet energy `(1 / 2) ∑ f, ∑ f', w f f' ‖μ f' - μ f‖^2`. -/
noncomputable def dualDirichletEnergyComplex (w : F → F → ℝ) (μ : F → ℂ) : ℝ :=
  (1 / 2) * ∑ f : F, ∑ f' : F, w f f' * ‖μ f' - μ f‖ ^ 2

theorem dualDirichletEnergyComplex_def (w : F → F → ℝ) (μ : F → ℂ) :
    dualDirichletEnergyComplex w μ =
      (1 / 2) * ∑ f : F, ∑ f' : F, w f f' * ‖μ f' - μ f‖ ^ 2 := by rfl

/-- Decomposition of the complex dual Dirichlet energy into real and imaginary parts. -/
theorem dualDirichletEnergyComplex_eq_add (w : F → F → ℝ) (μ : F → ℂ) :
    dualDirichletEnergyComplex w μ =
      dualDirichletEnergy w (fun f ↦ (μ f).re) + dualDirichletEnergy w (fun f ↦ (μ f).im) := by
  simp only [dualDirichletEnergyComplex_def, dualDirichletEnergy_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

/-- Nonnegativity of the real dual Dirichlet energy for nonnegative weights. -/
theorem dualDirichletEnergy_nonneg {w : F → F → ℝ} (hw : ∀ f f', 0 ≤ w f f') (g : F → ℝ) :
    0 ≤ dualDirichletEnergy w g :=
  mul_nonneg (by norm_num) <| Finset.sum_nonneg fun f _ ↦
    Finset.sum_nonneg fun f' _ ↦ mul_nonneg (hw f f') (sq_nonneg _)

/-- Nonnegativity of the complex dual Dirichlet energy for nonnegative weights. -/
theorem dualDirichletEnergyComplex_nonneg {w : F → F → ℝ} (hw : ∀ f f', 0 ≤ w f f') (μ : F → ℂ) :
    0 ≤ dualDirichletEnergyComplex w μ := by
  rw [dualDirichletEnergyComplex_eq_add]
  exact add_nonneg (dualDirichletEnergy_nonneg hw _) (dualDirichletEnergy_nonneg hw _)

private lemma sum_area_mul_norm_sq_eq (area : F → ℝ) (z : F → ℂ) :
    ∑ f : F, area f * ‖z f‖ ^ 2 =
      (∑ f : F, area f * (z f).re ^ 2) + (∑ f : F, area f * (z f).im ^ 2) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring

section MassAndEnergy

variable {area : F → ℝ} {w : F → F → ℝ}
variable (hArea : ∀ f, area f ≠ 0) (hw : ∀ f f', w f f' = w f' f)
include hArea hw

/-- Mass conservation: the area-weighted sum of `dualLaplacian` vanishes for nonzero face areas
and symmetric edge weights. -/
theorem sum_area_mul_dualLaplacian_eq_zero (g : F → ℝ) :
    ∑ f : F, area f * dualLaplacian area w g f = 0 := by
  have hcancel : ∑ f : F, area f * dualLaplacian area w g f =
      ∑ f : F, ∑ f' : F, w f f' * (g f' - g f) := Finset.sum_congr rfl fun f _ ↦ by
    rw [dualLaplacian_apply, ← mul_assoc, mul_inv_cancel₀ (hArea f), one_mul]
  have hswap : (∑ f : F, ∑ f' : F, w f f' * (g f' - g f)) =
      -(∑ f : F, ∑ f' : F, w f f' * (g f' - g f)) := by
    calc ∑ f : F, ∑ f' : F, w f f' * (g f' - g f)
        = ∑ f' : F, ∑ f : F, w f f' * (g f' - g f) := Finset.sum_comm
      _ = ∑ f' : F, ∑ f : F, -(w f' f * (g f - g f')) :=
            Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun f _ ↦ by rw [hw f f']; ring
      _ = -(∑ f' : F, ∑ f : F, w f' f * (g f - g f')) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Complex mass conservation: the area-weighted sum of `dualLaplacianComplex` vanishes for
nonzero face areas and symmetric edge weights. -/
theorem sum_area_mul_dualLaplacianComplex_eq_zero (μ : F → ℂ) :
    ∑ f : F, (area f : ℂ) * dualLaplacianComplex area w μ f = 0 := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      dualLaplacianComplex_re, zero_mul, sub_zero, Complex.zero_re]
    exact sum_area_mul_dualLaplacian_eq_zero hArea hw _
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      dualLaplacianComplex_im, zero_mul, add_zero, Complex.zero_im]
    exact sum_area_mul_dualLaplacian_eq_zero hArea hw _

/-- Discrete Green's first identity (summation-by-parts) on the dual face graph:
`∑ f, area f * g f * (Δ^* g)(f) = -dualDirichletEnergy w g`. -/
theorem sum_area_mul_mul_dualLaplacian_eq_neg_energy (g : F → ℝ) :
    ∑ f : F, area f * g f * dualLaplacian area w g f = -dualDirichletEnergy w g := by
  have h1 : ∑ f : F, area f * g f * dualLaplacian area w g f =
      ∑ f : F, ∑ f' : F, w f f' * g f * (g f' - g f) := Finset.sum_congr rfl fun f _ ↦ by
    rw [dualLaplacian_apply, show area f * g f * ((area f)⁻¹ * ∑ f' : F, w f f' * (g f' - g f)) =
      (area f * (area f)⁻¹) * (g f * ∑ f' : F, w f f' * (g f' - g f)) by ring,
      mul_inv_cancel₀ (hArea f), one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ f : F, ∑ f' : F, w f f' * g f * (g f' - g f) =
      ∑ f : F, ∑ f' : F, w f f' * g f' * (g f - g f') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun f' _ ↦ by rw [hw f' f]
  have hdouble : 2 * (∑ f : F, ∑ f' : F, w f f' * g f * (g f' - g f)) =
      -(∑ f : F, ∑ f' : F, w f f' * (g f' - g f) ^ 2) := by
    calc 2 * (∑ f : F, ∑ f' : F, w f f' * g f * (g f' - g f))
        = (∑ f : F, ∑ f' : F, w f f' * g f * (g f' - g f)) +
            (∑ f : F, ∑ f' : F, w f f' * g f' * (g f - g f')) := by rw [← h2]; ring
      _ = ∑ f : F, ∑ f' : F, -(w f f' * (g f' - g f) ^ 2) := by
            simp only [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -(∑ f : F, ∑ f' : F, w f f' * (g f' - g f) ^ 2) := by simp only [Finset.sum_neg_distrib]
  rw [h1, dualDirichletEnergy_def]; linarith

/-- One explicit Euler smoothing step preserves the area-weighted sum of real face data. -/
theorem sum_area_mul_dualEulerStep_eq (τ : ℝ) (g : F → ℝ) :
    ∑ f : F, area f * dualEulerStep area w τ g f = ∑ f : F, area f * g f := by
  rw [show ∑ f : F, area f * dualEulerStep area w τ g f =
      (∑ f : F, area f * g f) + τ * ∑ f : F, area f * dualLaplacian area w g f by
    simp only [dualEulerStep_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_area_mul_dualLaplacian_eq_zero hArea hw, mul_zero, add_zero]

/-- Iterated explicit Euler smoothing preserves the area-weighted sum of real face data. -/
theorem sum_area_mul_dualEulerIter_eq (τ : ℝ) (n : ℕ) (g : F → ℝ) :
    ∑ f : F, area f * dualEulerIter area w τ n g f = ∑ f : F, area f * g f := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [dualEulerIter_succ, sum_area_mul_dualEulerStep_eq hArea hw, ih]

/-- One explicit Euler smoothing step preserves the area-weighted sum of complex face data. -/
theorem sum_area_mul_dualEulerStepComplex_eq (τ : ℝ) (μ : F → ℂ) :
    ∑ f : F, (area f : ℂ) * dualEulerStepComplex area w τ μ f = ∑ f : F, (area f : ℂ) * μ f := by
  rw [show ∑ f : F, (area f : ℂ) * dualEulerStepComplex area w τ μ f =
      (∑ f : F, (area f : ℂ) * μ f) +
        (τ : ℂ) * ∑ f : F, (area f : ℂ) * dualLaplacianComplex area w μ f by
    simp only [dualEulerStepComplex_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_area_mul_dualLaplacianComplex_eq_zero hArea hw, mul_zero, add_zero]

/-- Iterated explicit Euler smoothing preserves the area-weighted sum of complex face data. -/
theorem sum_area_mul_dualEulerIterComplex_eq (τ : ℝ) (n : ℕ) (μ : F → ℂ) :
    ∑ f : F, (area f : ℂ) * dualEulerIterComplex area w τ n μ f = ∑ f : F, (area f : ℂ) * μ f := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [dualEulerIterComplex_succ, sum_area_mul_dualEulerStepComplex_eq hArea hw, ih]

/-- Exact weighted `L^2` evolution identity for one real explicit Euler smoothing step. -/
theorem sum_area_mul_sq_dualEulerStep (τ : ℝ) (g : F → ℝ) :
    ∑ f : F, area f * dualEulerStep area w τ g f ^ 2 =
      (∑ f : F, area f * g f ^ 2) - 2 * τ * dualDirichletEnergy w g +
        τ ^ 2 * ∑ f : F, area f * dualLaplacian area w g f ^ 2 := by
  rw [show ∑ f : F, area f * dualEulerStep area w τ g f ^ 2 =
      (∑ f : F, area f * g f ^ 2) + 2 * τ * (∑ f : F, area f * g f * dualLaplacian area w g f) +
        τ ^ 2 * (∑ f : F, area f * dualLaplacian area w g f ^ 2) by
    simp only [dualEulerStep_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_area_mul_mul_dualLaplacian_eq_neg_energy hArea hw]; ring

/-- Exact weighted `L^2` evolution identity for one complex explicit Euler smoothing step. -/
theorem sum_area_mul_norm_sq_dualEulerStepComplex (τ : ℝ) (μ : F → ℂ) :
    ∑ f : F, area f * ‖dualEulerStepComplex area w τ μ f‖ ^ 2 =
      (∑ f : F, area f * ‖μ f‖ ^ 2) - 2 * τ * dualDirichletEnergyComplex w μ +
        τ ^ 2 * ∑ f : F, area f * ‖dualLaplacianComplex area w μ f‖ ^ 2 := by
  have hre := sum_area_mul_sq_dualEulerStep hArea hw τ (fun f ↦ (μ f).re)
  have him := sum_area_mul_sq_dualEulerStep hArea hw τ (fun f ↦ (μ f).im)
  rw [sum_area_mul_norm_sq_eq, sum_area_mul_norm_sq_eq, sum_area_mul_norm_sq_eq]
  simp only [dualEulerStepComplex_re, dualEulerStepComplex_im, dualLaplacianComplex_re,
    dualLaplacianComplex_im]
  rw [hre, him, dualDirichletEnergyComplex_eq_add]; ring

/-- Weighted `L^2` decay for one complex explicit Euler smoothing step under the exact
Rayleigh–Dirichlet step-size inequality. -/
theorem sum_area_mul_norm_sq_dualEulerStepComplex_le {τ : ℝ} (hτ : 0 ≤ τ) {μ : F → ℂ}
    (hstep : τ * ∑ f : F, area f * ‖dualLaplacianComplex area w μ f‖ ^ 2 ≤
      2 * dualDirichletEnergyComplex w μ) :
    ∑ f : F, area f * ‖dualEulerStepComplex area w τ μ f‖ ^ 2 ≤ ∑ f : F, area f * ‖μ f‖ ^ 2 := by
  rw [sum_area_mul_norm_sq_dualEulerStepComplex hArea hw τ μ]
  have hnonpos : τ * (τ * ∑ f : F, area f * ‖dualLaplacianComplex area w μ f‖ ^ 2 -
      2 * dualDirichletEnergyComplex w μ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hτ (sub_nonpos.mpr hstep)
  linarith

end MassAndEnergy

section CFLStability

private lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 =
      2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, a i * b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    rw [show ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, a i * b i ^ 2 * a j) + (∑ i ∈ s, ∑ j ∈ s, a i * (a j * b j ^ 2)) -
          2 * (∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j)) by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
  linarith

variable {area : F → ℝ} {w : F → F → ℝ} {τ : ℝ}
variable (hArea : ∀ f, 0 < area f) (hw_nonneg : ∀ f f', 0 ≤ w f f')
variable (hτ : 0 ≤ τ) (hCFL : ∀ f, τ * (∑ f' : F, w f f') ≤ area f)
include hArea hw_nonneg hτ hCFL

/-- Concrete CFL bound for the real dual Laplacian: under `∀ f, τ * ∑ f', w f f' ≤ area f`,
`τ * ∑ f, area f * (Δ^* g f)^2 ≤ 2 * dualDirichletEnergy w g`. -/
theorem tau_mul_sum_area_mul_sq_dualLaplacian_le_of_cfl (g : F → ℝ) :
    τ * ∑ f : F, area f * dualLaplacian area w g f ^ 2 ≤ 2 * dualDirichletEnergy w g := by
  rw [Finset.mul_sum, dualDirichletEnergy_def,
    show 2 * ((1 / 2) * ∑ f : F, ∑ f' : F, w f f' * (g f' - g f) ^ 2) =
      ∑ f : F, ∑ f' : F, w f f' * (g f' - g f) ^ 2 by ring]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have hAf_ne : area f ≠ 0 := ne_of_gt (hArea f)
  have hcs := weighted_sq_sum_le Finset.univ (fun f' ↦ w f f') (fun f' ↦ g f' - g f)
    (fun f' _ ↦ hw_nonneg f f')
  have hcoeff_le : τ * (area f)⁻¹ * (∑ f' : F, w f f') ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (hCFL f) (inv_nonneg.mpr (le_of_lt (hArea f)))
    rw [mul_inv_cancel₀ hAf_ne] at hmul; linarith
  have hE_nonneg : 0 ≤ ∑ f' : F, w f f' * (g f' - g f) ^ 2 :=
    Finset.sum_nonneg fun f' _ ↦ mul_nonneg (hw_nonneg f f') (sq_nonneg _)
  rw [show τ * (area f * dualLaplacian area w g f ^ 2) =
      (τ * (area f)⁻¹) * (∑ f' : F, w f f' * (g f' - g f)) ^ 2 by
    rw [dualLaplacian_apply, mul_pow]; field_simp [hAf_ne]]
  calc (τ * (area f)⁻¹) * (∑ f' : F, w f f' * (g f' - g f)) ^ 2
      ≤ (τ * (area f)⁻¹) * ((∑ f' : F, w f f') * (∑ f' : F, w f f' * (g f' - g f) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hτ (inv_nonneg.mpr (le_of_lt (hArea f))))
    _ = (τ * (area f)⁻¹ * (∑ f' : F, w f f')) * (∑ f' : F, w f f' * (g f' - g f) ^ 2) := by ring
    _ ≤ 1 * (∑ f' : F, w f f' * (g f' - g f) ^ 2) := mul_le_mul_of_nonneg_right hcoeff_le hE_nonneg
    _ = ∑ f' : F, w f f' * (g f' - g f) ^ 2 := one_mul _

/-- Concrete CFL bound for the complex dual Laplacian: under `∀ f, τ * ∑ f', w f f' ≤ area f`,
`τ * ∑ f, area f * ‖Δ^* μ f‖^2 ≤ 2 * dualDirichletEnergyComplex w μ`. -/
theorem tau_mul_sum_area_mul_norm_sq_dualLaplacianComplex_le_of_cfl (μ : F → ℂ) :
    τ * ∑ f : F, area f * ‖dualLaplacianComplex area w μ f‖ ^ 2 ≤
      2 * dualDirichletEnergyComplex w μ := by
  have hre := tau_mul_sum_area_mul_sq_dualLaplacian_le_of_cfl hArea hw_nonneg hτ hCFL
    (fun f ↦ (μ f).re)
  have him := tau_mul_sum_area_mul_sq_dualLaplacian_le_of_cfl hArea hw_nonneg hτ hCFL
    (fun f ↦ (μ f).im)
  rw [sum_area_mul_norm_sq_eq, mul_add, dualDirichletEnergyComplex_eq_add, mul_add]
  simp only [dualLaplacianComplex_re, dualLaplacianComplex_im]; linarith

/-- Concrete CFL single-step `L^2` stability for complex explicit Euler smoothing. -/
theorem sum_area_mul_norm_sq_dualEulerStepComplex_le_of_cfl
    (hw_symm : ∀ f f', w f f' = w f' f) (μ : F → ℂ) :
    ∑ f : F, area f * ‖dualEulerStepComplex area w τ μ f‖ ^ 2 ≤ ∑ f : F, area f * ‖μ f‖ ^ 2 :=
  sum_area_mul_norm_sq_dualEulerStepComplex_le (fun f ↦ ne_of_gt (hArea f)) hw_symm hτ
    (tau_mul_sum_area_mul_norm_sq_dualLaplacianComplex_le_of_cfl hArea hw_nonneg hτ hCFL μ)

/-- Concrete CFL multi-step `L^2` stability for `n` iterates of complex explicit Euler smoothing. -/
theorem sum_area_mul_norm_sq_dualEulerIterComplex_le_of_cfl
    (hw_symm : ∀ f f', w f f' = w f' f) (n : ℕ) (μ : F → ℂ) :
    ∑ f : F, area f * ‖dualEulerIterComplex area w τ n μ f‖ ^ 2 ≤ ∑ f : F, area f * ‖μ f‖ ^ 2 := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih =>
      rw [dualEulerIterComplex_succ]
      exact (sum_area_mul_norm_sq_dualEulerStepComplex_le_of_cfl hArea hw_nonneg hτ hCFL
        hw_symm _).trans ih

end CFLStability
end DualLaplacian

/-! ### 6. Discrete Edge Metrics and Discrete Gaussian Curvature -/

section DiscreteCurvature

/-- A discrete edge metric assigns a strictly positive length to every edge `e : E`. -/
def IsDiscreteEdgeMetric {E : Type*} (l : E → ℝ) : Prop := ∀ e : E, 0 < l e

theorem isDiscreteEdgeMetric_def {E : Type*} (l : E → ℝ) :
    IsDiscreteEdgeMetric l ↔ ∀ e : E, 0 < l e := Iff.rfl

@[simp, grind =] theorem isDiscreteEdgeMetric_iff {E : Type*} (l : E → ℝ) :
    IsDiscreteEdgeMetric l ↔ ∀ e : E, 0 < l e := Iff.rfl

/-- Non-vacuity witness for `IsDiscreteEdgeMetric` on `Fin 2`. -/
theorem exists_isDiscreteEdgeMetric_fin_two : ∃ l : Fin 2 → ℝ, IsDiscreteEdgeMetric l :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- Non-tautology witness for `IsDiscreteEdgeMetric` on `Fin 2`. -/
theorem exists_not_isDiscreteEdgeMetric_fin_two : ∃ l : Fin 2 → ℝ, ¬ IsDiscreteEdgeMetric l :=
  ⟨fun _ ↦ 0, fun h ↦ lt_irrefl (0 : ℝ) (h 0)⟩

/-- Vertex discrete Gaussian curvature (angle defect) `K(v) = 2π - angleSum v`. -/
noncomputable def discreteGaussianCurvature {V : Type*} (angleSum : V → ℝ) (v : V) : ℝ :=
  2 * Real.pi - angleSum v

theorem discreteGaussianCurvature_def {V : Type*} (angleSum : V → ℝ) :
    discreteGaussianCurvature angleSum = fun v ↦ 2 * Real.pi - angleSum v := by rfl

@[simp, grind =] theorem discreteGaussianCurvature_apply {V : Type*} (angleSum : V → ℝ) (v : V) :
    discreteGaussianCurvature angleSum v = 2 * Real.pi - angleSum v := by rfl

/-- A vertex angle-sum distribution has flat discrete curvature when `discreteGaussianCurvature`
vanishes at every vertex. -/
def IsFlatDiscreteCurvature {V : Type*} (angleSum : V → ℝ) : Prop :=
  ∀ v : V, discreteGaussianCurvature angleSum v = 0

theorem isFlatDiscreteCurvature_def {V : Type*} (angleSum : V → ℝ) :
    IsFlatDiscreteCurvature angleSum ↔ ∀ v : V, discreteGaussianCurvature angleSum v = 0 := Iff.rfl

@[simp, grind =] theorem isFlatDiscreteCurvature_iff {V : Type*} (angleSum : V → ℝ) :
    IsFlatDiscreteCurvature angleSum ↔ ∀ v : V, angleSum v = 2 * Real.pi := by
  simp only [isFlatDiscreteCurvature_def, discreteGaussianCurvature_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

/-- Non-vacuity witness for `IsFlatDiscreteCurvature` on `Fin 2`. -/
theorem exists_isFlatDiscreteCurvature_fin_two :
    ∃ angleSum : Fin 2 → ℝ, IsFlatDiscreteCurvature angleSum := ⟨fun _ ↦ 2 * Real.pi, by simp⟩

/-- Non-tautology witness for `IsFlatDiscreteCurvature` on `Fin 2`. -/
theorem exists_not_isFlatDiscreteCurvature_fin_two :
    ∃ angleSum : Fin 2 → ℝ, ¬ IsFlatDiscreteCurvature angleSum :=
  ⟨fun _ ↦ 0, fun h ↦ by linarith [(isFlatDiscreteCurvature_iff _).mp h 0, Real.pi_pos]⟩

/-- Total discrete Gaussian curvature identity on a finite vertex set:
`∑ v, K(v) = 2π |V| - ∑ v, angleSum v`. -/
theorem sum_discreteGaussianCurvature_eq {V : Type*} [Fintype V] (angleSum : V → ℝ) :
    ∑ v : V, discreteGaussianCurvature angleSum v =
      2 * Real.pi * Fintype.card V - ∑ v : V, angleSum v := by
  simp only [discreteGaussianCurvature_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; ring

end DiscreteCurvature

end FiniteElement.PlanarTriangle
