module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Graphical Hypersurfaces, Mean Curvature PDEs, and Affine Height Characterizations

Extrinsic differential geometry and second-order elliptic PDE bridge for Euclidean graphical
hypersurfaces `X_u(x) = (x, u(x))` in `ℝ^{n+1}` (`namespace TauCeti`), orthogonal-frame tilted
graphs, the Sherman–Morrison inverse graphical metric, and characterizations of affine height
functions and Euclidean affine hyperplanes.

## Main declarations
- `TauCeti.affineHyperplane`, `TauCeti.IsAffineGraphFunOn`, `TauCeti.IsAffineGraphFun`.
- `TauCeti.graphImmersion`, `TauCeti.tiltedGraphImmersion`, `TauCeti.graphAreaElement`,
  `TauCeti.graphUpwardNormal`, `TauCeti.tiltedGraphUpwardNormal`, `TauCeti.graphMetricMatrix`,
  `TauCeti.invGraphMetricMatrix`, `TauCeti.invGraphMetricForm`.
- `TauCeti.graphMeanCurvature`, `TauCeti.graphGaussCurvature2D`,
  `TauCeti.shapeOperator_graphImmersion_graphUpwardNormal`,
  `TauCeti.graphMeanCurvature_eq_nonDivergenceOp`,
  `TauCeti.graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement`,
  `TauCeti.meanCurvatureVector_tiltedGraphImmersion`, `TauCeti.isAffineGraphFun_tfae`,
  `TauCeti.range_graphImmersion_eq_affineHyperplane`,
  `TauCeti.range_tiltedGraphImmersion_eq_affineHyperplane`.

## References

* Wolfgang Maurer, *$H^\alpha$-flow of mean convex, complete graphical hypersurfaces*,
  arXiv:2104.00047 (2021) (source licensed under CC BY 4.0).
-/

public section

open Function InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti
/-! ### Part 1: Affine hyperplanes and affine height functions -/

section AffineHyperplanesAndHeights
/-- The affine level hyperplane `{y ∈ E | ⟪n₀, y⟫_ℝ = d₀}` in a type `E` with real inner product. -/
def affineHyperplane {E : Type*} [Inner ℝ E] (n₀ : E) (d₀ : ℝ) : Set E := {y : E | ⟪n₀, y⟫_ℝ = d₀}

/-- Unfolding identity for `TauCeti.affineHyperplane`. -/
theorem affineHyperplane_def {E : Type*} [Inner ℝ E] (n₀ : E) (d₀ : ℝ) :
    affineHyperplane n₀ d₀ = {y : E | ⟪n₀, y⟫_ℝ = d₀} := by rfl

/-- Membership characterization for `TauCeti.affineHyperplane n₀ d₀`. -/
@[simp, grind =] theorem mem_affineHyperplane_iff {E : Type*} [Inner ℝ E] {n₀ y : E} {d₀ : ℝ} :
    y ∈ affineHyperplane n₀ d₀ ↔ ⟪n₀, y⟫_ℝ = d₀ := by rfl

/-- Negating both normal vector and offset leaves `TauCeti.affineHyperplane` unchanged. -/
theorem affineHyperplane_neg {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n₀ : E) (d₀ : ℝ) : affineHyperplane (-n₀) (-d₀) = affineHyperplane n₀ d₀ := by
  ext y; simp [inner_neg_left]

variable {n : ℕ}

/-- A height function `u : ℝⁿ → ℝ` is affine on `Ω ⊆ ℝⁿ` if `u(x) = a + ⟪c, x⟫_ℝ` on `Ω`. -/
def IsAffineGraphFunOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (a : ℝ) (c : EuclideanSpace ℝ (Fin n)), ∀ x ∈ Ω, u x = a + ⟪c, x⟫_ℝ

/-- Definitional equivalence for `TauCeti.IsAffineGraphFunOn`. -/
@[simp, grind =] theorem isAffineGraphFunOn_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAffineGraphFunOn Ω u ↔
      ∃ (a : ℝ) (c : EuclideanSpace ℝ (Fin n)), ∀ x ∈ Ω, u x = a + ⟪c, x⟫_ℝ := by rfl

/-- Restriction of `TauCeti.IsAffineGraphFunOn` to a smaller subset `Ω₁ ⊆ Ω₂`. -/
theorem IsAffineGraphFunOn.mono_set {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAffineGraphFunOn Ω₂ u) (hsub : Ω₁ ⊆ Ω₂) :
    IsAffineGraphFunOn Ω₁ u := by
  rcases hu with ⟨a, c, h⟩; exact ⟨a, c, fun x hx ↦ h x (hsub hx)⟩

/-- A height function `u : ℝⁿ → ℝ` is globally affine if `u(x) = a + ⟪c, x⟫_ℝ` for all `x ∈ ℝⁿ`. -/
def IsAffineGraphFun (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (a : ℝ) (c : EuclideanSpace ℝ (Fin n)), ∀ x : EuclideanSpace ℝ (Fin n), u x = a + ⟪c, x⟫_ℝ

/-- Definitional equivalence for `TauCeti.IsAffineGraphFun`. -/
@[simp, grind =] theorem isAffineGraphFun_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAffineGraphFun u ↔
      ∃ (a : ℝ) (c : EuclideanSpace ℝ (Fin n)),
        ∀ x : EuclideanSpace ℝ (Fin n), u x = a + ⟪c, x⟫_ℝ := by rfl

/-- `TauCeti.IsAffineGraphFun u` is equivalent to `TauCeti.IsAffineGraphFunOn Set.univ u`. -/
theorem isAffineGraphFun_iff_on_univ {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAffineGraphFun u ↔ IsAffineGraphFunOn Set.univ u := by simp

/-- Every globally affine height function is affine on any subset `Ω ⊆ ℝⁿ`. -/
theorem IsAffineGraphFun.isAffineGraphFunOn {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAffineGraphFun u) (Ω : Set (EuclideanSpace ℝ (Fin n))) : IsAffineGraphFunOn Ω u := by
  rcases hu with ⟨a, c, h⟩; exact ⟨a, c, fun x _ ↦ h x⟩

/-- The explicit affine height function `x ↦ a + ⟪c, x⟫_ℝ` satisfies `TauCeti.IsAffineGraphFun`. -/
theorem isAffineGraphFun_add_inner (a : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    IsAffineGraphFun (fun x ↦ a + ⟪c, x⟫_ℝ) := ⟨a, c, fun _ ↦ rfl⟩

/-- Every constant height function on `ℝⁿ` satisfies `TauCeti.IsAffineGraphFun`. -/
theorem isAffineGraphFun_const (a : ℝ) :
    IsAffineGraphFun (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) := ⟨a, 0, fun _ ↦ by simp⟩

/-- Every affine height function on `ℝⁿ` is `C^k` smooth for every smoothness order `k`. -/
theorem IsAffineGraphFun.contDiff {k : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAffineGraphFun u) : ContDiff ℝ k u := by
  rcases hu with ⟨a, c, h⟩; rw [funext h]; exact contDiff_const.add (innerSL ℝ c).contDiff
end AffineHyperplanesAndHeights
/-! ### Part 2: Graphical immersions, upward normals, tilted frames, and Sherman–Morrison metric -/

section GraphicalImmersionAndMetric
variable {n : ℕ}

section GraphDefs
variable (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- In Euclidean space `ℝⁿ`, the `i`-th coordinate of `∇ u x` equals `Du(x)(eᵢ)`. -/
theorem gradient_euclidean_apply (i : Fin n) :
    (∇ u x) i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left (f := u) (x := x) (y := EuclideanSpace.single i 1),
    EuclideanSpace.inner_single_right]; simp

/-- The standard graphical immersion `X_u : ℝⁿ → ℝ^{n+1}` sending `x` to `(x, u(x))`. -/
noncomputable def graphImmersion : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp (u x))

/-- Unfolding identity for `TauCeti.graphImmersion` at `x : ℝⁿ`. -/
theorem graphImmersion_def : graphImmersion u x = WithLp.toLp 2 (Fin.snoc x.ofLp (u x)) := by rfl

/-- Horizontal coordinate `i.castSucc` of `TauCeti.graphImmersion u x`. -/
@[simp, grind =] theorem graphImmersion_castSucc (i : Fin n) :
    graphImmersion u x i.castSucc = x i := by simp [graphImmersion]

/-- Vertical coordinate `Fin.last n` of `TauCeti.graphImmersion u x`. -/
@[simp, grind =] theorem graphImmersion_last : graphImmersion u x (Fin.last n) = u x := by
  simp [graphImmersion]

/-- Orthogonal-frame tilted graphical map `ψ_{M, u}(x) = Mᵀ X_u(x)` in `ℝ^{n+1}`. -/
noncomputable def tiltedGraphImmersion : EuclideanSpace ℝ (Fin (n + 1)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (graphImmersion u x)

/-- Unfolding identity for `TauCeti.tiltedGraphImmersion` as a function on `ℝⁿ`. -/
theorem tiltedGraphImmersion_def :
    tiltedGraphImmersion M u = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (graphImmersion u x) :=
  by rfl

/-- Pointwise evaluation formula for `TauCeti.tiltedGraphImmersion`. -/
@[simp, grind =] theorem tiltedGraphImmersion_apply :
    tiltedGraphImmersion M u x = Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (graphImmersion u x) := by rfl

/-- The graphical area element `v_u(x) = √(1 + ‖∇ u(x)‖²)` of a height function `u : ℝⁿ → ℝ`. -/
noncomputable def graphAreaElement : ℝ := √(1 + ‖∇ u x‖ ^ 2)

/-- Unfolding identity for `TauCeti.graphAreaElement` as a function on `ℝⁿ`. -/
theorem graphAreaElement_def : graphAreaElement u = fun x ↦ √(1 + ‖∇ u x‖ ^ 2) := by rfl

/-- Pointwise evaluation formula for `TauCeti.graphAreaElement`. -/
@[simp, grind =] theorem graphAreaElement_apply : graphAreaElement u x = √(1 + ‖∇ u x‖ ^ 2) :=
  by rfl

/-- The graphical area element `√(1 + ‖∇ u(x)‖²)` is bounded below by `1`. -/
theorem one_le_graphAreaElement : 1 ≤ graphAreaElement u x :=
  (graphAreaElement_apply u x).symm ▸ Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

/-- Strict positivity of `TauCeti.graphAreaElement`. -/
theorem graphAreaElement_pos : 0 < graphAreaElement u x :=
  zero_lt_one.trans_le (one_le_graphAreaElement u x)

/-- Nonvanishing of `TauCeti.graphAreaElement`. -/
theorem graphAreaElement_ne_zero : graphAreaElement u x ≠ 0 := (graphAreaElement_pos u x).ne'

/-- Squaring `TauCeti.graphAreaElement` recovers `1 + ‖∇ u(x)‖²`. -/
theorem sq_graphAreaElement : graphAreaElement u x ^ 2 = 1 + ‖∇ u x‖ ^ 2 :=
  by rw [graphAreaElement_apply, Real.sq_sqrt (by positivity)]

/-- The upward unit normal `ν_u(x) = (-v_u(x)⁻¹ ∇ u(x), v_u(x)⁻¹)` to the graph of `u`. -/
noncomputable def graphUpwardNormal : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i ↦ -(graphAreaElement u x)⁻¹ * (∇ u x) i) (graphAreaElement u x)⁻¹)

/-- Unfolding identity for `TauCeti.graphUpwardNormal` at `x : ℝⁿ`. -/
theorem graphUpwardNormal_def : graphUpwardNormal u x = WithLp.toLp 2
    (Fin.snoc (fun i ↦ -(graphAreaElement u x)⁻¹ * (∇ u x) i) (graphAreaElement u x)⁻¹) := by rfl

/-- Horizontal coordinate `i.castSucc` of `TauCeti.graphUpwardNormal u x`. -/
@[simp, grind =] theorem graphUpwardNormal_castSucc (i : Fin n) :
    graphUpwardNormal u x i.castSucc = -(graphAreaElement u x)⁻¹ * (∇ u x) i := by
  simp [graphUpwardNormal]

/-- Vertical coordinate `Fin.last n` of `TauCeti.graphUpwardNormal u x`. -/
@[simp, grind =] theorem graphUpwardNormal_last :
    graphUpwardNormal u x (Fin.last n) = (graphAreaElement u x)⁻¹ := by simp [graphUpwardNormal]

/-- The upward graphical normal `TauCeti.graphUpwardNormal u x` has unit Euclidean norm. -/
theorem norm_graphUpwardNormal_eq_one : ‖graphUpwardNormal u x‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [graphUpwardNormal_castSucc, graphUpwardNormal_last]
  have hsum : (∑ i : Fin n, (-(graphAreaElement u x)⁻¹ * (∇ u x) i) ^ 2) +
        ((graphAreaElement u x)⁻¹) ^ 2 =
      ((graphAreaElement u x)⁻¹) ^ 2 * (1 + ‖∇ u x‖ ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_add, mul_one, Finset.mul_sum, add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsum, ← sq_graphAreaElement, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 (graphAreaElement_ne_zero u x))]

/-- Orthogonal-frame tilted upward normal `ν_{M, u}(x) = Mᵀ ν_u(x)` in `ℝ^{n+1}`. -/
noncomputable def tiltedGraphUpwardNormal : EuclideanSpace ℝ (Fin (n + 1)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (graphUpwardNormal u x)

/-- Unfolding identity for `TauCeti.tiltedGraphUpwardNormal` as a function on `ℝⁿ`. -/
theorem tiltedGraphUpwardNormal_def : tiltedGraphUpwardNormal M u =
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (graphUpwardNormal u x) := by rfl

/-- Pointwise evaluation formula for `TauCeti.tiltedGraphUpwardNormal`. -/
@[simp, grind =] theorem tiltedGraphUpwardNormal_apply :
    tiltedGraphUpwardNormal M u x = Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (graphUpwardNormal u x) :=
  by rfl
end GraphDefs
private noncomputable def orthogonalTransposeLIE {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearMap := (Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ).toLinearMap
  invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  left_inv x := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) M * Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ) x = x
    rw [← map_mul, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hM, map_one, one_apply_eq_self]
  right_inv x := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ * Matrix.toEuclideanCLM (𝕜 := ℝ) M) x = x
    rw [← map_mul, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hM, map_one, one_apply_eq_self]
  norm_map' x := by
    have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
      change star (Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ) = _
      rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ x, Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ x⟫_ℝ = ⟪x, x⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    change ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) M * Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ) x⟫_ℝ =
      ⟪x, x⟫_ℝ
    rw [← map_mul, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hM, map_one, one_apply_eq_self]

private theorem orthogonalTransposeLIE_apply {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    orthogonalTransposeLIE hM v = Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ v := rfl

/-- For any orthogonal matrix `M ∈ O(n + 1)`, `TauCeti.tiltedGraphUpwardNormal` has unit norm. -/
theorem norm_tiltedGraphUpwardNormal_eq_one
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖tiltedGraphUpwardNormal M u x‖ = 1 := by
  rw [tiltedGraphUpwardNormal_apply, ← orthogonalTransposeLIE_apply hM,
    (orthogonalTransposeLIE hM).norm_map, norm_graphUpwardNormal_eq_one]

section ShermanMorrison
variable (p ξ : EuclideanSpace ℝ (Fin n))

/-- The induced graphical metric matrix `g(p)_{ij} = δ_{ij} + pᵢ pⱼ` at gradient vector `p ∈ ℝⁿ`. -/
def graphMetricMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + p i * p j

/-- Unfolding identity for `TauCeti.graphMetricMatrix`. -/
theorem graphMetricMatrix_def :
    graphMetricMatrix p = Matrix.of fun i j ↦ (if i = j then 1 else 0) + p i * p j := by rfl

/-- Entrywise evaluation formula for `TauCeti.graphMetricMatrix`. -/
@[simp, grind =] theorem graphMetricMatrix_apply (i j : Fin n) :
    graphMetricMatrix p i j = (if i = j then 1 else 0) + p i * p j := by rfl

/-- Symmetry of `TauCeti.graphMetricMatrix`. -/
theorem graphMetricMatrix_isSymm : (graphMetricMatrix p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, graphMetricMatrix_apply, eq_comm]; ring

/-- The Sherman–Morrison inverse graphical metric `g⁻¹(p)_{ij} = δ_{ij} - pᵢ pⱼ / (1 + ‖p‖²)`. -/
noncomputable def invGraphMetricMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - p i * p j / (1 + ‖p‖ ^ 2)

/-- Unfolding identity for `TauCeti.invGraphMetricMatrix`. -/
theorem invGraphMetricMatrix_def : invGraphMetricMatrix p =
    Matrix.of fun i j ↦ (if i = j then 1 else 0) - p i * p j / (1 + ‖p‖ ^ 2) := by rfl

/-- Entrywise evaluation formula for `TauCeti.invGraphMetricMatrix`. -/
@[simp, grind =] theorem invGraphMetricMatrix_apply (i j : Fin n) :
    invGraphMetricMatrix p i j = (if i = j then 1 else 0) - p i * p j / (1 + ‖p‖ ^ 2) := by rfl

/-- Symmetry of `TauCeti.invGraphMetricMatrix`. -/
theorem invGraphMetricMatrix_isSymm : (invGraphMetricMatrix p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, invGraphMetricMatrix_apply, eq_comm]; ring

/-- Quadratic form `ξ ↦ ‖ξ‖² - ⟪p, ξ⟫² / (1 + ‖p‖²)` of `TauCeti.invGraphMetricMatrix p`. -/
noncomputable def invGraphMetricForm : ℝ := ‖ξ‖ ^ 2 - ⟪p, ξ⟫_ℝ ^ 2 / (1 + ‖p‖ ^ 2)

/-- Unfolding identity for `TauCeti.invGraphMetricForm` as a function of `ξ : ℝⁿ`. -/
theorem invGraphMetricForm_def :
    invGraphMetricForm p = fun ξ ↦ ‖ξ‖ ^ 2 - ⟪p, ξ⟫_ℝ ^ 2 / (1 + ‖p‖ ^ 2) := by rfl

/-- Pointwise evaluation formula for `TauCeti.invGraphMetricForm`. -/
@[simp, grind =] theorem invGraphMetricForm_apply :
    invGraphMetricForm p ξ = ‖ξ‖ ^ 2 - ⟪p, ξ⟫_ℝ ^ 2 / (1 + ‖p‖ ^ 2) := by rfl

/-- **Sherman–Morrison right inverse identity**: `g(p) g⁻¹(p) = Iₙ`. -/
@[simp] theorem graphMetricMatrix_mul_invGraphMetricMatrix :
    graphMetricMatrix p * invGraphMetricMatrix p = 1 := by
  have hpos : 1 + ‖p‖ ^ 2 ≠ 0 := by positivity
  ext i k
  simp only [Matrix.mul_apply, Matrix.one_apply, graphMetricMatrix_apply,
    invGraphMetricMatrix_apply]
  have hcalc : (∑ j : Fin n, ((if i = j then 1 else 0) + p i * p j) *
        ((if j = k then 1 else 0) - p j * p k / (1 + ‖p‖ ^ 2))) =
      (∑ j : Fin n, if i = j then (if j = k then 1 else 0) - p j * p k / (1 + ‖p‖ ^ 2) else 0) +
        ((∑ j : Fin n, if j = k then p i * p j else 0) -
          (p i * p k / (1 + ‖p‖ ^ 2)) * ∑ j : Fin n, p j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hcalc, ← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hpos]; ring

/-- **Sherman–Morrison left inverse identity**: `g⁻¹(p) g(p) = Iₙ`. -/
@[simp] theorem invGraphMetricMatrix_mul_graphMetricMatrix :
    invGraphMetricMatrix p * graphMetricMatrix p = 1 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_one,
    (graphMetricMatrix_isSymm p).eq, (invGraphMetricMatrix_isSymm p).eq,
    graphMetricMatrix_mul_invGraphMetricMatrix]

/-- Bilinear evaluation of `TauCeti.invGraphMetricMatrix p` equals `TauCeti.invGraphMetricForm`. -/
theorem sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm :
    (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * ξ i * ξ j) =
      invGraphMetricForm p ξ := by
  have hnorm : (∑ i : Fin n, ξ i ^ 2) = ‖ξ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq ξ).symm
  have hinner : (∑ i : Fin n, p i * ξ i) = ⟪p, ξ⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hrow (i : Fin n) : (∑ j : Fin n, invGraphMetricMatrix p i j * ξ i * ξ j) =
      ξ i ^ 2 - (p i * ξ i) * ⟪p, ξ⟫_ℝ / (1 + ‖p‖ ^ 2) := by
    have h1 : (∑ j : Fin n, invGraphMetricMatrix p i j * ξ i * ξ j) =
        (∑ j : Fin n, if i = j then ξ i * ξ j else 0) -
          ((p i * ξ i) * ∑ j : Fin n, p j * ξ j) / (1 + ‖p‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [invGraphMetricMatrix_apply]; split_ifs <;> ring
    rw [h1, hinner]; simp [Finset.sum_ite_eq, sq]
  simp_rw [hrow, Finset.sum_sub_distrib, hnorm, ← Finset.sum_div, ← Finset.sum_mul, hinner,
    invGraphMetricForm_apply]; ring

/-- **Anisotropic ellipticity bounds**: `‖ξ‖² / (1 + ‖p‖²) ≤ invGraphMetricForm p ξ ≤ ‖ξ‖²`. -/
theorem invGraphMetricForm_bounds :
    ‖ξ‖ ^ 2 / (1 + ‖p‖ ^ 2) ≤ invGraphMetricForm p ξ ∧ invGraphMetricForm p ξ ≤ ‖ξ‖ ^ 2 := by
  have hden : 0 < 1 + ‖p‖ ^ 2 := by positivity
  rw [invGraphMetricForm_apply]; refine ⟨?_, sub_le_self _ (by positivity)⟩
  have hcs : ⟪p, ξ⟫_ℝ ^ 2 ≤ (‖p‖ * ‖ξ‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p ξ) 2
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hden]; nlinarith [hcs]

/-- Positive-definiteness of `TauCeti.invGraphMetricMatrix p` for every `p ∈ ℝⁿ`. -/
theorem invGraphMetricMatrix_posDef : (invGraphMetricMatrix p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact invGraphMetricMatrix_isSymm p
  · let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hη : η ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hquad : star x ⬝ᵥ (invGraphMetricMatrix p *ᵥ x) = invGraphMetricForm p η := by
      rw [← sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm p η, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change x i * (invGraphMetricMatrix p i j * x j) = invGraphMetricMatrix p i j * x i * x j
        ring
    rw [hquad]
    exact lt_of_lt_of_le (div_pos (pow_pos (norm_pos_iff.mpr hη) 2) (by positivity))
      (invGraphMetricForm_bounds p η).1
end ShermanMorrison
end GraphicalImmersionAndMetric
/-! ### Part 3: Extrinsic geometry and PDE bridge -/

section ExtrinsicAndPDEBridge
variable {n : ℕ}

/-- Scalar graphical mean curvature `H_u(x) = ⟪ν_u(x), H(X_u)(x)⟫_ℝ` of `X_u` in the upward unit
normal direction `TauCeti.graphUpwardNormal u x`. -/
noncomputable def graphMeanCurvature (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪graphUpwardNormal u x, meanCurvatureVector (graphImmersion u) x⟫_ℝ

/-- Unfolding identity for `TauCeti.graphMeanCurvature`. -/
theorem graphMeanCurvature_def (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    graphMeanCurvature u x =
      ⟪graphUpwardNormal u x, meanCurvatureVector (graphImmersion u) x⟫_ℝ := by rfl

/-- `TauCeti.graphMeanCurvature u x` equals the trace of `TauCeti.shapeOperator` along
`graphUpwardNormal u x`. -/
theorem graphMeanCurvature_eq_trace_shapeOperator (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphMeanCurvature u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (shapeOperator (graphImmersion u) x (graphUpwardNormal u x)) :=
  inner_meanCurvatureVector (graphImmersion u) x (graphUpwardNormal u x)

/-- Gaussian curvature `K_u(x) = det(D²u(x)) / (1 + ‖∇ u(x)‖²)²` of a graph over `ℝ²`. -/
noncomputable def graphGaussCurvature2D (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det /
    (1 + ‖∇ u x‖ ^ 2) ^ 2

/-- Unfolding identity for `TauCeti.graphGaussCurvature2D` as a function on `ℝ²`. -/
theorem graphGaussCurvature2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) : graphGaussCurvature2D u =
    fun x ↦ (Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det /
        (1 + ‖∇ u x‖ ^ 2) ^ 2 := by rfl

/-- Pointwise evaluation formula for `TauCeti.graphGaussCurvature2D`. -/
@[simp, grind =] theorem graphGaussCurvature2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : graphGaussCurvature2D u x =
    (Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det /
        (1 + ‖∇ u x‖ ^ 2) ^ 2 := by rfl

private noncomputable def graphBaseInclusion (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ∑ i : Fin m, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))

private theorem graphBaseInclusion_castSucc (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    graphBaseInclusion n v i.castSucc = v i := by
  simp [graphBaseInclusion, Pi.single_apply, Fin.castSucc_inj]

private theorem graphBaseInclusion_last (v : EuclideanSpace ℝ (Fin n)) :
    graphBaseInclusion n v (Fin.last n) = 0 := by simp [graphBaseInclusion, Fin.castSucc_ne_last]

private theorem graphImmersion_eq_base_add_last (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : graphImmersion u x =
    graphBaseInclusion n x + u x • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [graphBaseInclusion_last]
  · simp [graphBaseInclusion_castSucc, Fin.castSucc_ne_last]

section PointwiseExtrinsic
variable {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
private theorem hasFDerivAt_graphImmersion (hu : DifferentiableAt ℝ u x) :
    HasFDerivAt (graphImmersion u) (graphBaseInclusion n +
      (fderiv ℝ u x).smulRight (EuclideanSpace.single (Fin.last n) (1 : ℝ))) x := by
  rw [funext (graphImmersion_eq_base_add_last u)]
  exact (graphBaseInclusion n).hasFDerivAt.add
    (hu.hasFDerivAt.smul_const (EuclideanSpace.single (Fin.last n) (1 : ℝ)))

/-- Fréchet derivative of `TauCeti.graphImmersion u`: `DX_u(x) v = (v, Du(x) v)`. -/
theorem fderiv_graphImmersion (hu : DifferentiableAt ℝ u x) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (graphImmersion u) x v = WithLp.toLp 2 (Fin.snoc v.ofLp (fderiv ℝ u x v)) := by
  rw [(hasFDerivAt_graphImmersion hu).fderiv]; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [graphBaseInclusion_last]
  · simp [graphBaseInclusion_castSucc, Fin.castSucc_ne_last]

/-- Whenever `u` is differentiable at `x`, `DX_u(x)` is injective. -/
theorem injective_fderiv_graphImmersion (hu : DifferentiableAt ℝ u x) :
    Injective (fderiv ℝ (graphImmersion u) x) := by
  intro v w hvw; ext i
  simpa [fderiv_graphImmersion hu] using
    congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.castSucc) hvw

/-- Induced metric identity `⟪DX_u(x) v, DX_u(x) w⟫_ℝ = ⟪v, w⟫_ℝ + (Du(x) v)(Du(x) w)`. -/
theorem inner_fderiv_graphImmersion (hu : DifferentiableAt ℝ u x)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (graphImmersion u) x v, fderiv ℝ (graphImmersion u) x w⟫_ℝ =
      ⟪v, w⟫_ℝ + fderiv ℝ u x v * fderiv ℝ u x w := by
  rw [fderiv_graphImmersion hu v, fderiv_graphImmersion hu w, PiLp.inner_apply,
    Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]; ring

/-- `TauCeti.graphUpwardNormal u x` lies in `(DX_u(x)).rangeᗮ` when `u` is differentiable at `x`. -/
theorem graphUpwardNormal_mem_orthogonal (hu : DifferentiableAt ℝ u x) :
    graphUpwardNormal u x ∈ (fderiv ℝ (graphImmersion u) x).rangeᗮ := by
  rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.coe_coe, fderiv_graphImmersion hu v, PiLp.inner_apply,
    Fin.sum_univ_castSucc]
  simp only [graphUpwardNormal_castSucc, graphUpwardNormal_last, Fin.snoc_castSucc, Fin.snoc_last,
    RCLike.inner_apply, conj_trivial]
  have hsum : (∑ i : Fin n, v i * (-(graphAreaElement u x)⁻¹ * (∇ u x) i)) =
      -(graphAreaElement u x)⁻¹ * ⟪∇ u x, v⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hsum, inner_gradient_left]; ring

/-- One-dimensionality of the graphical normal space: `z ∈ (DX_u(x)).rangeᗮ` iff
`z = ⟪ν_u(x), z⟫_ℝ • ν_u(x)`. -/
theorem mem_orthogonal_fderiv_graphImmersion_iff (hu : DifferentiableAt ℝ u x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ (fderiv ℝ (graphImmersion u) x).rangeᗮ ↔
      z = ⟪graphUpwardNormal u x, z⟫_ℝ • graphUpwardNormal u x := by
  refine ⟨fun hz ↦ ?_,
    fun hz ↦ hz.symm ▸ Submodule.smul_mem _ _ (graphUpwardNormal_mem_orthogonal hu)⟩
  have hcoord (i : Fin n) : z i.castSucc = -(∇ u x) i * z (Fin.last n) := by
    have horth : ⟪fderiv ℝ (graphImmersion u) x (EuclideanSpace.single i (1 : ℝ)), z⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (K := (fderiv ℝ (graphImmersion u) x).range)
        ⟨EuclideanSpace.single i (1 : ℝ), rfl⟩ hz
    rw [fderiv_graphImmersion hu, PiLp.inner_apply, Fin.sum_univ_castSucc,
      ← gradient_euclidean_apply] at horth
    simp only [Fin.snoc_castSucc, Fin.snoc_last, PiLp.ofLp_single, Pi.single_apply,
      RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at horth
    linarith
  have hz_eq : z = (graphAreaElement u x * z (Fin.last n)) • graphUpwardNormal u x := by
    have hv : graphAreaElement u x ≠ 0 := graphAreaElement_ne_zero u x
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [PiLp.smul_apply, smul_eq_mul, graphUpwardNormal_last]; field_simp [hv]
    · simp only [PiLp.smul_apply, smul_eq_mul, graphUpwardNormal_castSucc, hcoord i]
      field_simp [hv]
  have hinner : ⟪graphUpwardNormal u x, z⟫_ℝ = graphAreaElement u x * z (Fin.last n) := by
    conv_lhs => rw [hz_eq]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_graphUpwardNormal_eq_one,
      one_pow, mul_one]
  rwa [← hinner] at hz_eq

/-- Normal decomposition `H(X_u)(x) = H_u(x) • ν_u(x)` of `TauCeti.meanCurvatureVector`. -/
theorem meanCurvatureVector_graphImmersion (hu : DifferentiableAt ℝ u x) :
    meanCurvatureVector (graphImmersion u) x = graphMeanCurvature u x • graphUpwardNormal u x :=
  (mem_orthogonal_fderiv_graphImmersion_iff hu).mp
    (meanCurvatureVector_mem_orthogonal (graphImmersion u) x)

/-- When `u` is differentiable at `x`, `graphImmersion u` is minimal iff `H_u(x) = 0`. -/
theorem isMinimalAt_graphImmersion_iff (hu : DifferentiableAt ℝ u x) :
    IsMinimalAt (graphImmersion u) x ↔ graphMeanCurvature u x = 0 := by
  have hν : graphUpwardNormal u x ≠ 0 := fun h0 ↦ by
    simpa [h0] using norm_graphUpwardNormal_eq_one u x
  rw [isMinimalAt_iff, and_iff_right (injective_fderiv_graphImmersion hu),
    meanCurvatureVector_graphImmersion hu, smul_eq_zero, or_iff_left hν]

/-- Scalar second fundamental form `⟪ν_u(x), B(v, w)⟫_ℝ = v_u(x)⁻¹ D²u(x)(v, w)` for `C²` `u`. -/
theorem inner_graphUpwardNormal_secondFundamentalForm (hu : ContDiffAt ℝ 2 u x)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪graphUpwardNormal u x, secondFundamentalForm ℝ (graphImmersion u) x v w⟫_ℝ =
      (graphAreaElement u x)⁻¹ * fderiv ℝ (fderiv ℝ u) x v w := by
  have hdiff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ (graphImmersion u) y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact (hasFDerivAt_graphImmersion (hy.differentiableAt (by norm_num))).differentiableAt
  have hsub : (fun y ↦ graphImmersion u y - graphBaseInclusion n y) =
      fun y ↦ u y • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    ext y k; simp [graphImmersion_eq_base_add_last]
  have hf2 : fderiv ℝ (fderiv ℝ (graphImmersion u)) x v w =
      fderiv ℝ (fderiv ℝ u) x v w • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    rw [← fderiv_fderiv_sub_clm hev (graphBaseInclusion n), hsub, fderiv_fderiv_smul_const_apply hu]
  rw [inner_secondFundamentalForm_apply_of_mem_orthogonal (graphUpwardNormal_mem_orthogonal hdiff),
    hf2, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
    graphUpwardNormal_last, mul_comm]

/-- Explicit coordinate formula for `TauCeti.shapeOperator` of `graphImmersion u` along
`graphUpwardNormal u x` in terms of `TauCeti.invGraphMetricMatrix (∇ u x)` and `D²u(x)`. -/
theorem shapeOperator_graphImmersion_graphUpwardNormal (hu : ContDiffAt ℝ 2 u x)
    (v : EuclideanSpace ℝ (Fin n)) :
    shapeOperator (graphImmersion u) x (graphUpwardNormal u x) v =
      WithLp.toLp 2 fun i ↦ (graphAreaElement u x)⁻¹ *
        ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) := by
  have hdiff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  let S : Module.End ℝ (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ (graphAreaElement u x)⁻¹ *
        ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)
      map_add' := fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext i; simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, RingHom.id_apply,
          PiLp.smul_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  suffices hS : S = shapeOperator (graphImmersion u) x (graphUpwardNormal u x) by
    exact congrArg (fun L : Module.End ℝ (EuclideanSpace ℝ (Fin n)) ↦ L v) hS.symm
  refine (eq_shapeOperator_iff (injective_fderiv_graphImmersion hdiff)).mpr fun a w ↦ ?_
  rw [inner_fderiv_graphImmersion hdiff, inner_graphUpwardNormal_secondFundamentalForm hu]
  have hmetric (y z : EuclideanSpace ℝ (Fin n)) : ⟪y, z⟫_ℝ + fderiv ℝ u x y * fderiv ℝ u x z =
      ∑ k : Fin n, ∑ i : Fin n, graphMetricMatrix (∇ u x) k i * y i * z k := by
    rw [← inner_gradient_left (f := u) (x := x) (y := y),
      ← inner_gradient_left (f := u) (x := x) (y := z),
      PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hmul : (∑ i : Fin n, y i * (∇ u x) i) * (∑ k : Fin n, z k * (∇ u x) k) =
        ∑ k : Fin n, ∑ i : Fin n, (∇ u x) k * (∇ u x) i * y i * z k := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : z k * y k = ∑ i : Fin n, (if k = i then 1 else 0) * y i * z k := by
      simp [ite_mul, zero_mul, Finset.sum_ite_eq, mul_comm]
    rw [hk, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [graphMetricMatrix_apply]; ring
  have hcollapse : (∑ k : Fin n, ∑ i : Fin n, graphMetricMatrix (∇ u x) k i * (S a) i * w k) =
      (graphAreaElement u x)⁻¹ *
        ∑ k : Fin n, w k * fderiv ℝ (fderiv ℝ u) x a (EuclideanSpace.single k 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (∑ i : Fin n, graphMetricMatrix (∇ u x) k i * (S a) i * w k) =
        (graphAreaElement u x)⁻¹ * w k *
          ∑ j : Fin n, (graphMetricMatrix (∇ u x) * invGraphMetricMatrix (∇ u x)) k j *
            fderiv ℝ (fderiv ℝ u) x a (EuclideanSpace.single j 1) := by
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hk, graphMetricMatrix_mul_invGraphMetricMatrix]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
  have hw_decomp : w = ∑ k : Fin n, w k • EuclideanSpace.single k (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [hmetric (S a) w, hcollapse]; (conv_rhs => rw [hw_decomp, map_sum]); simp [smul_eq_mul]

/-- Explicit double-sum expansion of `TauCeti.graphMeanCurvature`. -/
theorem graphMeanCurvature_eq_sum (hu : ContDiffAt ℝ 2 u x) :
    graphMeanCurvature u x = (graphAreaElement u x)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [graphMeanCurvature_eq_trace_shapeOperator,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, shapeOperator_graphImmersion_graphUpwardNormal hu,
    EuclideanSpace.inner_single_left]; simp

/-- **Non-divergence PDE formula for graphical mean curvature**:
`graphMeanCurvature u x = v_u(x)⁻¹ (ℒ_{g⁻¹(∇u), 0, 0} u)(x)`. -/
theorem graphMeanCurvature_eq_nonDivergenceOp (hu : ContDiffAt ℝ 2 u x) :
    graphMeanCurvature u x = (graphAreaElement u x)⁻¹ *
      PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) 0 0 u x := by
  rw [graphMeanCurvature_eq_sum hu, PDE.nonDivergenceOp_apply]; simp

/-- **Divergence-form identity for graphical mean curvature**:
`graphMeanCurvature u x = ∑ i, ∂ᵢ ((∇ u)ᵢ / √(1 + ‖∇ u‖²))(x)`. -/
theorem graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement (hu : ContDiffAt ℝ 2 u x) :
    graphMeanCurvature u x =
      ∑ i : Fin n,
        fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x (EuclideanSpace.single i 1) := by
  let L (j : Fin n) := (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)
  have hgrad_fd (j : Fin n) : HasFDerivAt (fun y ↦ (∇ u y) j) (L j) x := by
    rw [funext fun y ↦ gradient_euclidean_apply u y j]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hsum_fd : HasFDerivAt (fun y ↦ ∑ j : Fin n, ((∇ u y) j) ^ 2)
      (∑ j : Fin n, (2 * (∇ u x) j) • L j) x := HasFDerivAt.fun_sum fun j _ ↦ by
    simpa [sq, two_mul, add_smul] using (hgrad_fd j).fun_mul (hgrad_fd j)
  have hnorm_fd : HasFDerivAt (fun y ↦ 1 + ‖∇ u y‖ ^ 2) (∑ j : Fin n, (2 * (∇ u x) j) • L j) x := by
    have hns : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ j : Fin n, ((∇ u y) j) ^ 2 :=
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [hns]; exact ((hasFDerivAt_const (1 : ℝ) x).fun_add hsum_fd).congr_fderiv (zero_add _)
  have hpos : 1 + ‖∇ u x‖ ^ 2 ≠ 0 := by positivity
  have hv_ne : graphAreaElement u x ≠ 0 := graphAreaElement_ne_zero u x
  have harea_fd : HasFDerivAt (graphAreaElement u)
      ((1 / (2 * √(1 + ‖∇ u x‖ ^ 2))) • ∑ j : Fin n, (2 * (∇ u x) j) • L j) x := by
    rw [graphAreaElement_def]; exact (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt x hnorm_fd
  have hinv_fd : HasFDerivAt (fun y ↦ (graphAreaElement u y)⁻¹) (-(graphAreaElement u x ^ 2)⁻¹ •
      ((1 / (2 * √(1 + ‖∇ u x‖ ^ 2))) • ∑ j : Fin n, (2 * (∇ u x) j) • L j)) x :=
    (hasDerivAt_inv hv_ne).comp_hasFDerivAt x harea_fd
  rw [graphMeanCurvature_eq_sum hu, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (∇ u y) i / graphAreaElement u y) = fun y ↦ (∇ u y) i * (graphAreaElement u y)⁻¹
      from funext fun _ ↦ div_eq_mul_inv _ _, ((hgrad_fd i).fun_mul hinv_fd).fderiv]
  simp only [L, add_apply, smul_apply, sum_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    ← graphAreaElement_apply]
  let H (a b : Fin n) :=
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  change (graphAreaElement u x)⁻¹ * (∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j * H i j) =
    (∇ u x) i * (-(graphAreaElement u x ^ 2)⁻¹ *
      (1 / (2 * graphAreaElement u x) * ∑ j : Fin n, 2 * (∇ u x) j * H i j)) +
    (graphAreaElement u x)⁻¹ * H i i
  have hsimp_area : 1 / (2 * graphAreaElement u x) * (∑ j : Fin n, 2 * (∇ u x) j * H i j) =
      (graphAreaElement u x)⁻¹ * ∑ j : Fin n, (∇ u x) j * H i j := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hv_ne]
  have hsplit : (∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j * H i j) =
      H i i - ((∇ u x) i / (1 + ‖∇ u x‖ ^ 2)) * ∑ j : Fin n, (∇ u x) j * H i j := by
    have h1 : (∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j * H i j) =
        (∑ j : Fin n, if i = j then H i j else 0) -
          ∑ j : Fin n, ((∇ u x) i / (1 + ‖∇ u x‖ ^ 2)) * ((∇ u x) j * H i j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [invGraphMetricMatrix_apply]; split_ifs <;> ring
    rw [h1, ← Finset.mul_sum]; simp [Finset.sum_ite_eq]
  rw [hsimp_area, sq_graphAreaElement u x, hsplit]
  set Sx := ∑ j : Fin n, (∇ u x) j * H i j; field_simp [hv_ne, hpos]; ring
end PointwiseExtrinsic
private theorem secondFundamentalForm_comp_linearIsometryEquiv
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E ≃ₗᵢ[ℝ] F) (i : V → E) (x : V) (v w : V) :
    secondFundamentalForm ℝ (Φ ∘ i) x v w = Φ (secondFundamentalForm ℝ i x v w) := by
  have hfd (y : V) : fderiv ℝ (Φ ∘ i) y =
      (Φ.toContinuousLinearEquiv : E →L[ℝ] F).comp (fderiv ℝ i y) :=
    Φ.toContinuousLinearEquiv.comp_fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (Φ ∘ i)) x v w = Φ (fderiv ℝ (fderiv ℝ i) x v w) := by
    let Ψ : (V →L[ℝ] E) ≃L[ℝ] (V →L[ℝ] F) :=
      ContinuousLinearEquiv.ofContinuousLinearMap
        (ContinuousLinearMap.compL ℝ V E F (Φ.toContinuousLinearEquiv : E →L[ℝ] F))
        (ContinuousLinearMap.compL ℝ V F E (Φ.symm.toContinuousLinearEquiv : F →L[ℝ] E))
        (by ext L u; simp) (by ext L u; simp)
    rw [funext hfd, (show (fun y ↦ (Φ.toContinuousLinearEquiv : E →L[ℝ] F).comp (fderiv ℝ i y)) =
      Ψ ∘ fderiv ℝ i from rfl), Ψ.comp_fderiv]; rfl
  set z := fderiv ℝ (fderiv ℝ i) x v w
  have hzN : Φ (secondFundamentalForm ℝ i x v w) ∈ (fderiv ℝ (Φ ∘ i) x).rangeᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨u, rfl⟩
    have hu_eq : (fderiv ℝ (Φ ∘ i) x : V →ₗ[ℝ] F) u = Φ (fderiv ℝ i x u) := by simp [hfd x]
    rw [hu_eq, Φ.inner_map_map]
    exact (Submodule.mem_orthogonal' _ _).mp
      (secondFundamentalForm_apply_mem_orthogonal i x v w) _ ⟨u, rfl⟩
  have hzT : Φ z - Φ (secondFundamentalForm ℝ i x v w) ∈ (fderiv ℝ (Φ ∘ i) x).range := by
    rw [← map_sub, secondFundamentalForm_apply, Submodule.starProjection_orthogonal_val,
      sub_sub_cancel]
    rcases Submodule.starProjection_apply_mem (fderiv ℝ i x).range z with ⟨u, hu⟩
    exact ⟨u, by simp only [ContinuousLinearMap.coe_coe, hfd x]; exact congrArg Φ hu⟩
  rw [secondFundamentalForm_apply, hf2,
    show Φ z = (Φ z - Φ (secondFundamentalForm ℝ i x v w)) + Φ (secondFundamentalForm ℝ i x v w)
      from (sub_add_cancel _ _).symm,
    map_add, Submodule.starProjection_eq_self_iff.mpr hzN,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (Submodule.le_orthogonal_orthogonal _ hzT),
    zero_add]

private theorem shapeOperator_comp_linearIsometryEquiv
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E ≃ₗᵢ[ℝ] F) (i : V → E) (x : V) (ν : F) :
    shapeOperator (Φ ∘ i) x ν = shapeOperator i x (Φ.symm ν) := by
  have hfd : fderiv ℝ (Φ ∘ i) x = (Φ.toContinuousLinearEquiv : E →L[ℝ] F).comp (fderiv ℝ i x) :=
    Φ.toContinuousLinearEquiv.comp_fderiv
  have hinj_iff : Injective (fderiv ℝ (Φ ∘ i) x) ↔ Injective (fderiv ℝ i x) := by
    rw [hfd, ContinuousLinearMap.coe_comp]; exact Φ.injective.of_comp_iff (fderiv ℝ i x)
  by_cases h : Injective (fderiv ℝ i x)
  · refine ((eq_shapeOperator_iff (hinj_iff.mpr h)).mpr fun v w ↦ ?_).symm
    have happ (u : V) : fderiv ℝ (Φ ∘ i) x u = Φ (fderiv ℝ i x u) := by simp [hfd]
    rw [happ, happ, Φ.inner_map_map, inner_fderiv_shapeOperator_apply h,
      secondFundamentalForm_comp_linearIsometryEquiv, ← Φ.inner_map_map, Φ.apply_symm_apply]
  · rw [shapeOperator_of_not_injective (fun hc ↦ h (hinj_iff.mp hc)),
      shapeOperator_of_not_injective h]

private theorem meanCurvatureVector_comp_linearIsometryEquiv
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E ≃ₗᵢ[ℝ] F) (i : V → E) (x : V) :
    meanCurvatureVector (Φ ∘ i) x = Φ (meanCurvatureVector i x) := by
  refine (eq_meanCurvatureVector_iff.mpr fun ν ↦ ?_).symm
  rw [real_inner_comm, Φ.inner_map_eq_flip, real_inner_comm, inner_meanCurvatureVector,
    shapeOperator_comp_linearIsometryEquiv]

/-- **Orthogonal-frame equivariance of the mean curvature vector**: for `M ∈ O(n + 1)`,
`H(ψ_{M, u})(x) = Mᵀ H(X_u)(x)`. -/
theorem meanCurvatureVector_tiltedGraphImmersion
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    meanCurvatureVector (tiltedGraphImmersion M u) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (meanCurvatureVector (graphImmersion u) x) := by
  have heq : tiltedGraphImmersion M u = (orthogonalTransposeLIE hM) ∘ graphImmersion u := rfl
  rw [heq, meanCurvatureVector_comp_linearIsometryEquiv, orthogonalTransposeLIE_apply]

/-- **Orthogonal-frame invariance of scalar mean curvature** for `M ∈ O(n + 1)`. -/
theorem inner_tiltedGraphUpwardNormal_meanCurvatureVector
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪tiltedGraphUpwardNormal M u x, meanCurvatureVector (tiltedGraphImmersion M u) x⟫_ℝ =
      graphMeanCurvature u x := by
  rw [meanCurvatureVector_tiltedGraphImmersion hM, tiltedGraphUpwardNormal_apply,
    ← orthogonalTransposeLIE_apply hM, ← orthogonalTransposeLIE_apply hM, graphMeanCurvature_def]
  exact (orthogonalTransposeLIE hM).inner_map_map (graphUpwardNormal u x)
    (meanCurvatureVector (graphImmersion u) x)

/-- **Orthogonal-frame minimality invariance**: for `M ∈ O(n + 1)` and `u` differentiable at `x`,
`TauCeti.tiltedGraphImmersion M u` is minimal at `x` iff `TauCeti.graphMeanCurvature u x = 0`. -/
theorem isMinimalAt_tiltedGraphImmersion_iff
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hu : DifferentiableAt ℝ u x) :
    IsMinimalAt (tiltedGraphImmersion M u) x ↔ graphMeanCurvature u x = 0 := by
  let Φ := orthogonalTransposeLIE hM
  have heq : tiltedGraphImmersion M u = Φ ∘ graphImmersion u := rfl
  have hfd : fderiv ℝ (tiltedGraphImmersion M u) x =
      (Φ.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ (graphImmersion u) x) := by
    rw [heq]; exact Φ.toContinuousLinearEquiv.comp_fderiv
  have hinj : Injective (fderiv ℝ (tiltedGraphImmersion M u) x) := by
    rw [hfd, ContinuousLinearMap.coe_comp]
    exact Φ.injective.comp (injective_fderiv_graphImmersion hu)
  rw [isMinimalAt_iff, and_iff_right hinj, meanCurvatureVector_tiltedGraphImmersion hM,
    ← orthogonalTransposeLIE_apply hM, map_eq_zero_iff Φ Φ.injective,
    ← isMinimalAt_graphImmersion_iff hu, isMinimalAt_iff,
    and_iff_right (injective_fderiv_graphImmersion hu)]
end ExtrinsicAndPDEBridge
/-! ### Part 4: Affine height characterizations, `TFAE`, planar ranges, and witnesses -/

section AffineCharacterizationsAndWitnesses
section GeneralDim
variable {n : ℕ}
private theorem fderiv_affine_eq (a : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ a + ⟪c, y⟫_ℝ) x = innerSL ℝ c := by
  rw [fderiv_const_add]; exact (innerSL ℝ c).fderiv

private theorem gradient_affine_eq (a : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ a + ⟪c, y⟫_ℝ) x = c :=
  ext_inner_right ℝ fun v ↦ by rw [inner_gradient_left, fderiv_affine_eq, innerSL_apply_apply]

section ImplicitHeight
variable {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Origin-centered Taylor identity `u(x) = u(0) + ⟪∇ u(0), x⟫_ℝ` for affine `u : ℝⁿ → ℝ`. -/
theorem IsAffineGraphFun.eq_origin_add_inner_gradient (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : u x = u 0 + ⟪∇ u 0, x⟫_ℝ := by
  rcases hu with ⟨a, c, h⟩; have h0 : u 0 = a := by simp [h 0]
  have hgrad : ∇ u 0 = c := by rw [funext h, gradient_affine_eq]
  rw [h x, h0, hgrad]

/-- Constancy `∇ u(x) = ∇ u(0)` of the Euclidean gradient of an affine height function. -/
theorem IsAffineGraphFun.gradient_eq_origin (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : ∇ u x = ∇ u 0 := by
  rcases hu with ⟨a, c, h⟩; rw [funext h, gradient_affine_eq, gradient_affine_eq]

/-- Identical vanishing `D²u(x) = 0` of the second Fréchet derivative of affine `u`. -/
theorem IsAffineGraphFun.fderiv_fderiv_eq_zero (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (fderiv ℝ u) x = 0 := by
  rcases hu with ⟨a, c, h⟩
  rw [show fderiv ℝ u = fun _ ↦ innerSL ℝ c by rw [funext h]; exact funext (fderiv_affine_eq a c),
    fderiv_const_apply]

/-- Every affine height function parametrizes a totally geodesic graphical hypersurface. -/
theorem IsAffineGraphFun.isTotallyGeodesicAt_graphImmersion (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : IsTotallyGeodesicAt (graphImmersion u) x := by
  have hdiff : DifferentiableAt ℝ u x := (hu.contDiff (k := 2)).differentiable (by norm_num) x
  rw [isTotallyGeodesicAt_iff]; refine ⟨injective_fderiv_graphImmersion hdiff, ?_⟩; ext v w
  rw [(mem_orthogonal_fderiv_graphImmersion_iff hdiff).mp
      (secondFundamentalForm_apply_mem_orthogonal (graphImmersion u) x v w),
    inner_graphUpwardNormal_secondFundamentalForm (hu.contDiff (k := 2)).contDiffAt,
    hu.fderiv_fderiv_eq_zero x]; simp

/-- Constancy `v_u(x) = v_u(0)` of `TauCeti.graphAreaElement` for an affine height function. -/
theorem IsAffineGraphFun.graphAreaElement_eq_origin (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : graphAreaElement u x = graphAreaElement u 0 := by
  rw [graphAreaElement_apply, graphAreaElement_apply, hu.gradient_eq_origin x]

/-- Constancy `ν_u(x) = ν_u(0)` of `TauCeti.graphUpwardNormal` for an affine height function. -/
theorem IsAffineGraphFun.graphUpwardNormal_eq_origin (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : graphUpwardNormal u x = graphUpwardNormal u 0 := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [graphUpwardNormal_last, graphUpwardNormal_last, hu.graphAreaElement_eq_origin x]
  · rw [graphUpwardNormal_castSucc, graphUpwardNormal_castSucc, hu.graphAreaElement_eq_origin x,
      hu.gradient_eq_origin x]

/-- Vanishing scalar mean curvature `H_u(x) = 0` of an affine height function. -/
theorem IsAffineGraphFun.graphMeanCurvature_eq_zero (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : graphMeanCurvature u x = 0 :=
  (isMinimalAt_graphImmersion_iff ((hu.contDiff (k := 2)).differentiable (by norm_num) x)).mp
    (hu.isTotallyGeodesicAt_graphImmersion x).isMinimalAt
end ImplicitHeight

/-- `TauCeti.IsAffineGraphFun u` holds iff `u(x) = u(0) + ⟪∇ u(0), x⟫_ℝ` for all `x ∈ ℝⁿ`. -/
theorem isAffineGraphFun_iff_eq_origin_add_inner_gradient (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAffineGraphFun u ↔ ∀ x : EuclideanSpace ℝ (Fin n), u x = u 0 + ⟪∇ u 0, x⟫_ℝ :=
  ⟨fun hu ↦ hu.eq_origin_add_inner_gradient, fun h ↦ ⟨u 0, ∇ u 0, h⟩⟩

section Characterizations
variable {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- For differentiable `u`, `IsAffineGraphFun u` holds iff `∇ u(x) = ∇ u(0)` for all `x`. -/
theorem isAffineGraphFun_iff_gradient_eq_origin (hu : Differentiable ℝ u) :
    IsAffineGraphFun u ↔ ∀ x : EuclideanSpace ℝ (Fin n), ∇ u x = ∇ u 0 := by
  refine ⟨fun h ↦ h.gradient_eq_origin, fun hgrad ↦ ⟨u 0, ∇ u 0, fun x ↦ ?_⟩⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (∇ u 0)
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u y - (u 0 + L y)
  have hfd_u (y : EuclideanSpace ℝ (Fin n)) : fderiv ℝ u y = L := by
    ext v; rw [← inner_gradient_left, hgrad y]; rfl
  have hr_fd (y : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt r (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y := by
    have hlin : HasFDerivAt (fun z ↦ u 0 + L z) L y :=
      ((hasFDerivAt_const (u 0) y).fun_add L.hasFDerivAt).congr_fderiv (zero_add L)
    exact ((hu y).hasFDerivAt.fun_sub hlin).congr_fderiv (by rw [hfd_u y, sub_self])
  have hr_eq := is_const_of_fderiv_eq_zero (fun y ↦ (hr_fd y).differentiableAt)
    (fun y ↦ (hr_fd y).fderiv) x 0
  have h0 : r 0 = 0 := by simp [r, L]
  change u x - (u 0 + ⟪∇ u 0, x⟫_ℝ) = r 0 at hr_eq; linarith [hr_eq.trans h0]

/-- For differentiable `u : ℝⁿ → ℝ`, `IsAffineGraphFun u` holds iff `graphUpwardNormal u` is
constant. -/
theorem isAffineGraphFun_iff_graphUpwardNormal_eq_origin (hu : Differentiable ℝ u) :
    IsAffineGraphFun u ↔
      ∀ x : EuclideanSpace ℝ (Fin n), graphUpwardNormal u x = graphUpwardNormal u 0 := by
  refine ⟨fun h ↦ h.graphUpwardNormal_eq_origin, fun hν ↦ ?_⟩
  rw [isAffineGraphFun_iff_gradient_eq_origin hu]; intro x; ext i
  have hlast := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w (Fin.last n)) (hν x)
  rw [graphUpwardNormal_last, graphUpwardNormal_last] at hlast
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w i.castSucc) (hν x)
  rw [graphUpwardNormal_castSucc, graphUpwardNormal_castSucc, hlast] at hi
  exact mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (graphAreaElement_ne_zero u 0))) hi

/-- For `u ∈ C²(ℝⁿ)`, `TauCeti.IsAffineGraphFun u` holds iff `D²u(x) = 0` for all `x ∈ ℝⁿ`. -/
theorem isAffineGraphFun_iff_fderiv_fderiv_eq_zero (hu : ContDiff ℝ 2 u) :
    IsAffineGraphFun u ↔ ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ u) x = 0 := by
  refine ⟨fun h ↦ h.fderiv_fderiv_eq_zero, fun hf2 ↦ ?_⟩
  rw [isAffineGraphFun_iff_gradient_eq_origin (hu.differentiable (by norm_num))]
  have hdiff_fd : Differentiable ℝ (fderiv ℝ u) :=
    fun y ↦ (hu.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt
  intro x
  have hfd_eq : fderiv ℝ u x = fderiv ℝ u 0 := is_const_of_fderiv_eq_zero hdiff_fd hf2 x 0
  exact ext_inner_right ℝ fun v ↦ by rw [inner_gradient_left, inner_gradient_left, hfd_eq]

/-- For `u ∈ C²(ℝⁿ)`, `IsAffineGraphFun u` holds iff `graphImmersion u` is totally geodesic
everywhere. -/
theorem isAffineGraphFun_iff_isTotallyGeodesicAt (hu : ContDiff ℝ 2 u) :
    IsAffineGraphFun u ↔
      ∀ x : EuclideanSpace ℝ (Fin n), IsTotallyGeodesicAt (graphImmersion u) x := by
  refine ⟨fun h ↦ h.isTotallyGeodesicAt_graphImmersion, fun htg ↦ ?_⟩
  rw [isAffineGraphFun_iff_fderiv_fderiv_eq_zero hu]; intro x; ext v w
  have h0 : (graphAreaElement u x)⁻¹ * fderiv ℝ (fderiv ℝ u) x v w = 0 := by
    rw [← inner_graphUpwardNormal_secondFundamentalForm hu.contDiffAt,
      (isTotallyGeodesicAt_iff.mp (htg x)).2]; simp
  exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (graphAreaElement_ne_zero u x))

/-- Six-way `List.TFAE` equivalence for `C²` height functions `u : ℝⁿ → ℝ` characterizing
`TauCeti.IsAffineGraphFun u`. -/
theorem isAffineGraphFun_tfae (hu : ContDiff ℝ 2 u) :
    List.TFAE [IsAffineGraphFun u, ∀ x : EuclideanSpace ℝ (Fin n), u x = u 0 + ⟪∇ u 0, x⟫_ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n), ∇ u x = ∇ u 0,
      ∀ x : EuclideanSpace ℝ (Fin n), graphUpwardNormal u x = graphUpwardNormal u 0,
      ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ u) x = 0,
      ∀ x : EuclideanSpace ℝ (Fin n), IsTotallyGeodesicAt (graphImmersion u) x] := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  tfae_have 1 ↔ 2 := isAffineGraphFun_iff_eq_origin_add_inner_gradient u
  tfae_have 1 ↔ 3 := isAffineGraphFun_iff_gradient_eq_origin hdiff
  tfae_have 1 ↔ 4 := isAffineGraphFun_iff_graphUpwardNormal_eq_origin hdiff
  tfae_have 1 ↔ 5 := isAffineGraphFun_iff_fderiv_fderiv_eq_zero hu
  tfae_have 1 ↔ 6 := isAffineGraphFun_iff_isTotallyGeodesicAt hu; tfae_finish

private theorem inner_graphUpwardNormal_origin (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪graphUpwardNormal u 0, z⟫_ℝ = (graphAreaElement u 0)⁻¹ *
      (z (Fin.last n) - ⟪∇ u 0, WithLp.toLp 2 (fun i ↦ z i.castSucc)⟫_ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, graphUpwardNormal_castSucc, graphUpwardNormal_last]
  rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm,
    mul_comm (z (Fin.last n))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- For an affine height function `u : ℝⁿ → ℝ`, `Set.range (graphImmersion u)` equals the affine
hyperplane orthogonal to `graphUpwardNormal u 0` passing through `graphImmersion u 0`. -/
theorem range_graphImmersion_eq_affineHyperplane (hu : IsAffineGraphFun u) :
    Set.range (graphImmersion u) =
      affineHyperplane (graphUpwardNormal u 0) ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ := by
  have hv_ne : (graphAreaElement u 0)⁻¹ ≠ 0 := inv_ne_zero (graphAreaElement_ne_zero u 0)
  have h0_proj : (WithLp.toLp 2 fun i : Fin n ↦ graphImmersion u 0 i.castSucc) = 0 := by ext i; simp
  ext z
  rw [Set.mem_range, mem_affineHyperplane_iff, inner_graphUpwardNormal_origin,
    inner_graphUpwardNormal_origin, graphImmersion_last, h0_proj, inner_zero_right, sub_zero,
    mul_eq_mul_left_iff, or_iff_left hv_ne, sub_eq_iff_eq_add]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    have hx_proj : (WithLp.toLp 2 fun i : Fin n ↦ graphImmersion u x i.castSucc) = x := by
      ext i; simp
    rw [graphImmersion_last, hx_proj]; exact hu.eq_origin_add_inner_gradient x
  · let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ z i.castSucc)
    refine ⟨x, ?_⟩; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [graphImmersion_last, hz, ← hu.eq_origin_add_inner_gradient x]
    · simp [x]

/-- For `M ∈ O(n + 1)` and affine `u : ℝⁿ → ℝ`, `Set.range (tiltedGraphImmersion M u)` equals the
affine hyperplane orthogonal to `tiltedGraphUpwardNormal M u 0` through
`tiltedGraphImmersion M u 0`. -/
theorem range_tiltedGraphImmersion_eq_affineHyperplane
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hu : IsAffineGraphFun u) :
    Set.range (tiltedGraphImmersion M u) =
      affineHyperplane (tiltedGraphUpwardNormal M u 0)
        ⟪tiltedGraphUpwardNormal M u 0, tiltedGraphImmersion M u 0⟫_ℝ := by
  let Φ := orthogonalTransposeLIE hM
  have hplane := range_graphImmersion_eq_affineHyperplane hu
  ext y; rw [Set.mem_range, mem_affineHyperplane_iff]; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    have hx_mem : graphImmersion u x ∈
        affineHyperplane (graphUpwardNormal u 0) ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ := by
      rw [← hplane]; exact ⟨x, rfl⟩
    rw [mem_affineHyperplane_iff] at hx_mem
    rw [tiltedGraphUpwardNormal_apply, tiltedGraphImmersion_apply, tiltedGraphImmersion_apply,
      ← orthogonalTransposeLIE_apply hM, ← orthogonalTransposeLIE_apply hM,
      ← orthogonalTransposeLIE_apply hM, Φ.inner_map_map, Φ.inner_map_map, hx_mem]
  · have hz_mem : Φ.symm y ∈ Set.range (graphImmersion u) := by
      rw [hplane, mem_affineHyperplane_iff]
      rw [tiltedGraphUpwardNormal_apply, tiltedGraphImmersion_apply,
        ← orthogonalTransposeLIE_apply hM, ← orthogonalTransposeLIE_apply hM,
        Φ.inner_map_eq_flip, Φ.inner_map_map] at hy; exact hy
    rcases hz_mem with ⟨x, hxz⟩; refine ⟨x, ?_⟩
    rw [tiltedGraphImmersion_apply, ← orthogonalTransposeLIE_apply hM, hxz, Φ.apply_symm_apply]
end Characterizations
end GeneralDim

/-- Vanishing Gaussian curvature `K_u(x) = 0` of an affine height function over `ℝ²`. -/
theorem IsAffineGraphFun.graphGaussCurvature2D_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsAffineGraphFun u) (x : EuclideanSpace ℝ (Fin 2)) :
    graphGaussCurvature2D u x = 0 := by
  rw [graphGaussCurvature2D_apply, hu.fderiv_fderiv_eq_zero x]
  have hzero : (Matrix.of fun _ _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl; simp [hzero]

/-- Nontrivial positive witness for `TauCeti.IsAffineGraphFun` on `ℝ²`. -/
theorem exists_isAffineGraphFun_fin_two :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      u (EuclideanSpace.single 0 1) ≠ u 0 ∧ u 0 ≠ 0 ∧ IsAffineGraphFun u := by
  let c : EuclideanSpace ℝ (Fin 2) := 2 • EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨fun x ↦ 1 + ⟪c, x⟫_ℝ, ?_, by simp, isAffineGraphFun_add_inner 1 c⟩
  have h1 : ⟪c, (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 2 := by
    simp [c, EuclideanSpace.inner_single_right]
  linarith [inner_zero_right (𝕜 := ℝ) c]

/-- Nontrivial negative witness for `TauCeti.IsAffineGraphFun` on `ℝ²`: `x ↦ ‖x‖²` is `C²` and not
affine. -/
theorem exists_not_isAffineGraphFun_fin_two :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 u ∧ ¬ IsAffineGraphFun u := by
  refine ⟨fun x ↦ ‖x‖ ^ 2, contDiff_norm_sq ℝ, ?_⟩; rintro ⟨a, c, h⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have h0 : (0 : ℝ) = a := by simpa using h 0
  have hpos : 1 = a + ⟪c, e₀⟫_ℝ := by simpa [he₀] using h e₀
  have hneg : 1 = a - ⟪c, e₀⟫_ℝ := by simpa [he₀, inner_neg_right, sub_eq_add_neg] using h (-e₀)
  linarith
end AffineCharacterizationsAndWitnesses
end TauCeti
