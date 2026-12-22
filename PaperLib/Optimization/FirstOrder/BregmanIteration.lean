module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Nonsmooth Bregman Iterative Regularization in Inner Product Spaces

This module develops nonsmooth subgradient-based Bregman divergences, unbundled adjoint linear map
pairs, and Bregman iterative regularization for composite problems
`min_{x ∈ E} (J x + (1 / 2) * ‖A x - b‖ ^ 2)` on arbitrary real inner product spaces `E` and `F`
(without finite-dimensionality or smoothness assumptions on `J`).

`Optimization.hilbertSubdiff` specializes `TauCeti.subdifferential` to Mathlib's bilinear real
inner product `innerₗ E`. `Optimization.IsAdjointPair` bridges to `LinearMap.IsAdjointPair` on
`(innerₗ E, innerₗ F)`, connecting to `ContinuousLinearMap.adjoint`, `LinearMap.adjoint`,
`Matrix.toEuclideanLin`, and `TauCeti`'s Frobenius inner product on real matrices.

## Main declarations

- **Subdifferential & Bregman divergence**: `Optimization.hilbertSubdiff`,
  `Optimization.mem_hilbertSubdiff_iff`, `Optimization.convex_hilbertSubdiff`,
  `Optimization.isClosed_hilbertSubdiff`, `Optimization.inner_sub_nonneg_of_mem_hilbertSubdiff`,
  `Optimization.subgradBregmanDiv`, `Optimization.subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff`,
  `Optimization.subgradBregmanDiv_three_point`, `Optimization.subgradBregmanDiv_symmetrized`,
  `Optimization.convexOn_subgradBregmanDiv_iff`, `Optimization.convexOn_subgradBregmanDiv`,
  `Optimization.mem_hilbertSubdiff_subgradBregmanDiv_iff`.
- **Adjoint pairs & Frobenius identities**: `Optimization.IsAdjointPair`,
  `Optimization.isAdjointPair_iff`, `Optimization.isAdjointPair_id`,
  `Optimization.isAdjointPair_zero`, `Optimization.IsAdjointPair.symm`,
  `Optimization.IsAdjointPair.comp`, `Optimization.IsAdjointPair.smul`,
  `Optimization.IsAdjointPair.unique`, `ContinuousLinearMap.isAdjointPair_adjoint`,
  `LinearMap.isAdjointPair_adjoint`, `Optimization.isAdjointPair_toEuclideanLin_transpose`,
  `Optimization.frobenius_inner_mul_left`, `Optimization.frobenius_inner_mul_right`.
- **Regularized objective & optimality**: `Optimization.linearRegObj`,
  `Optimization.IsLinearRegMin`, `Optimization.convexOn_linearRegObj`,
  `Optimization.half_norm_sq_sub_eq_inner_add_half_norm_sq`,
  `Optimization.isLinearRegMin_of_mem_hilbertSubdiff`,
  `Optimization.mem_hilbertSubdiff_of_isLinearRegMin`,
  `Optimization.isLinearRegMin_iff_mem_hilbertSubdiff`, `Optimization.map_eq_of_isLinearRegMin`.
- **Bregman iteration (Version 1 $\iff$ Version 2)**: `Optimization.bregmanRegObj`,
  `Optimization.bregmanRegObj_sub_linearRegObj_add`, `Optimization.IsBregmanStepV1`,
  `Optimization.isBregmanStepV1_iff_isLinearRegMin_add`, `Optimization.IsBregmanTrajV1`,
  `Optimization.IsBregmanTrajV2`, `Optimization.bregmanAddBack`,
  `Optimization.bregman_subgrad_eq_adjoint_residual`,
  `Optimization.isBregmanTrajV1_of_isBregmanTrajV2`,
  `Optimization.isBregmanTrajV2_of_isBregmanTrajV1`,
  `Optimization.exists_isBregmanTrajV1_iff_exists_isBregmanTrajV2`,
  `Optimization.mem_hilbertSubdiff_of_isBregmanTrajV1`.
- **Monotonicity, discrepancy principle, and $O(1/N)$ rate**: `Optimization.bregman_descent_ineq`,
  `Optimization.sum_subgradBregmanDiv_add_residual_le`,
  `Optimization.residual_norm_antitone_of_isBregmanTrajV1`,
  `Optimization.antitone_residual_norm_of_isBregmanTrajV1`,
  `Optimization.subgradBregmanDiv_step_identity`,
  `Optimization.subgradBregmanDiv_exact_sol_step_eq`,
  `Optimization.subgradBregmanDiv_discrepancy_step_le`,
  `Optimization.subgradBregmanDiv_to_exact_sol_antitone`,
  `Optimization.sum_residual_norm_sq_le_of_exact_sol`,
  `Optimization.mul_residual_norm_sq_le_of_exact_sol`,
  `Optimization.residual_norm_sq_le_div_of_exact_sol`.
- **Witnesses**: `Optimization.exists_not_isAdjointPair_real`,
  `Optimization.not_mem_hilbertSubdiff_abs_two`, `Optimization.subgradBregmanDiv_abs_neg_witness`,
  `Optimization.exists_isLinearRegMin_not_mem_hilbertSubdiff_nonconvex`,
  `Optimization.absTrajReal_isBregmanTrajV1`, `Optimization.l1TrajFinTwo_isBregmanTrajV2`,
  `Optimization.l1TrajFinTwo_isBregmanTrajV1`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Optimization

/-! ### Hilbert-space subdifferential and subgradient-based Bregman divergence -/

section SubdiffAndBregman

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hilbert-space subdifferential of `J : E → ℝ` at `x : E`, specializing
`TauCeti.subdifferential` to Mathlib's bilinear real inner product `innerₗ E`. -/
noncomputable def hilbertSubdiff (J : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun z ↦ (J z : EReal)) x

theorem hilbertSubdiff_def (J : E → ℝ) (x : E) :
    hilbertSubdiff J x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (J z : EReal)) x := rfl

@[simp]
theorem mem_hilbertSubdiff_iff {J : E → ℝ} {x p : E} :
    p ∈ hilbertSubdiff J x ↔ ∀ y, J x + ⟪p, y - x⟫_ℝ ≤ J y := by
  rw [hilbertSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun y ↦ by rw [innerₗ_apply_apply, real_inner_comm]

theorem mem_hilbertSubdiff_iff_isMinOn_sub {J : E → ℝ} {x p : E} :
    p ∈ hilbertSubdiff J x ↔ IsMinOn (fun z ↦ J z - ⟪p, z⟫_ℝ) Set.univ x := by
  rw [hilbertSubdiff_def, TauCeti.mem_subdifferential_coe_iff_isMinOn_sub]
  simp only [innerₗ_apply_apply, real_inner_comm]

theorem zero_mem_hilbertSubdiff_iff {J : E → ℝ} {x : E} :
    0 ∈ hilbertSubdiff J x ↔ ∀ y, J x ≤ J y := by
  simp only [mem_hilbertSubdiff_iff, inner_zero_left, add_zero]

/-- The Hilbert-space subdifferential `hilbertSubdiff J x` is convex. -/
theorem convex_hilbertSubdiff (J : E → ℝ) (x : E) : Convex ℝ (hilbertSubdiff J x) :=
  TauCeti.convex_subdifferential (innerₗ E) (fun z ↦ (J z : EReal)) x

/-- The Hilbert-space subdifferential `hilbertSubdiff J x` is closed in the norm topology. -/
theorem isClosed_hilbertSubdiff (J : E → ℝ) (x : E) : IsClosed (hilbertSubdiff J x) := by
  refine TauCeti.isClosed_subdifferential (innerₗ E) (fun u ↦ ?_) _ x
  change Continuous (fun v : E ↦ ⟪u, v⟫_ℝ); fun_prop

/-- Monotonicity of `hilbertSubdiff`: `0 ≤ ⟪p₂ - p₁, x₂ - x₁⟫_ℝ`. -/
theorem inner_sub_nonneg_of_mem_hilbertSubdiff {J : E → ℝ} {x₁ x₂ p₁ p₂ : E}
    (h₁ : p₁ ∈ hilbertSubdiff J x₁) (h₂ : p₂ ∈ hilbertSubdiff J x₂) :
    0 ≤ ⟪p₂ - p₁, x₂ - x₁⟫_ℝ := by
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ E) h₁ h₂
  simp only [innerₗ_apply_apply] at hmono
  rw [inner_sub_left, ← real_inner_comm p₂ (x₂ - x₁), ← real_inner_comm p₁ (x₂ - x₁)]; linarith

theorem mem_hilbertSubdiff_add_const_iff {J : E → ℝ} {x p : E} (c : ℝ) :
    p ∈ hilbertSubdiff (fun z ↦ J z + c) x ↔ p ∈ hilbertSubdiff J x := by
  simp only [mem_hilbertSubdiff_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Nonsmooth subgradient-based Bregman divergence `D_J^p(u, v) = J u - J v - ⟪p, u - v⟫_ℝ`. -/
noncomputable def subgradBregmanDiv (J : E → ℝ) (p u v : E) : ℝ :=
  J u - J v - ⟪p, u - v⟫_ℝ

theorem subgradBregmanDiv_def (J : E → ℝ) (p u v : E) :
    subgradBregmanDiv J p u v = J u - J v - ⟪p, u - v⟫_ℝ := rfl

@[simp, grind =]
theorem subgradBregmanDiv_self (J : E → ℝ) (p u : E) : subgradBregmanDiv J p u u = 0 := by
  simp [subgradBregmanDiv_def]

@[simp, grind =]
theorem subgradBregmanDiv_zero_subgrad (J : E → ℝ) (u v : E) :
    subgradBregmanDiv J 0 u v = J u - J v := by simp [subgradBregmanDiv_def]

@[simp]
theorem subgradBregmanDiv_add_const (J : E → ℝ) (c : ℝ) (p u v : E) :
    subgradBregmanDiv (fun z ↦ J z + c) p u v = subgradBregmanDiv J p u v := by
  simp only [subgradBregmanDiv_def]; ring

/-- Additivity of `subgradBregmanDiv` in `(J, p)`. -/
theorem subgradBregmanDiv_add (J₁ J₂ : E → ℝ) (p₁ p₂ u v : E) :
    subgradBregmanDiv (fun z ↦ J₁ z + J₂ z) (p₁ + p₂) u v =
      subgradBregmanDiv J₁ p₁ u v + subgradBregmanDiv J₂ p₂ u v := by
  simp only [subgradBregmanDiv_def, inner_add_left]; ring

/-- Homogeneity of `subgradBregmanDiv` in `(J, p)`. -/
theorem subgradBregmanDiv_smul (J : E → ℝ) (c : ℝ) (p u v : E) :
    subgradBregmanDiv (fun z ↦ c * J z) (c • p) u v = c * subgradBregmanDiv J p u v := by
  simp only [subgradBregmanDiv_def, inner_smul_left, RCLike.conj_to_real]; ring

theorem mem_hilbertSubdiff_iff_forall_subgradBregmanDiv_nonneg {J : E → ℝ} {p v : E} :
    p ∈ hilbertSubdiff J v ↔ ∀ u, 0 ≤ subgradBregmanDiv J p u v := by
  simp only [mem_hilbertSubdiff_iff, subgradBregmanDiv_def, sub_nonneg]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Nonnegativity of `subgradBregmanDiv J p u v` when `p ∈ hilbertSubdiff J v`. -/
theorem subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff {J : E → ℝ} {p u v : E}
    (hp : p ∈ hilbertSubdiff J v) : 0 ≤ subgradBregmanDiv J p u v :=
  mem_hilbertSubdiff_iff_forall_subgradBregmanDiv_nonneg.mp hp u

/-- **Three-point identity**: `D_J^p(u, v) + D_J^q(v, w) - D_J^q(u, w) = ⟪q - p, u - v⟫_ℝ`. -/
theorem subgradBregmanDiv_three_point (J : E → ℝ) (p q u v w : E) :
    subgradBregmanDiv J p u v + subgradBregmanDiv J q v w - subgradBregmanDiv J q u w =
      ⟪q - p, u - v⟫_ℝ := by
  simp only [subgradBregmanDiv_def, inner_sub_left, inner_sub_right]; ring

/-- **Symmetrized Bregman identity** (with `p` at anchor `v` and `q` at anchor `u`):
`D_J^p(u, v) + D_J^q(v, u) = ⟪q - p, u - v⟫_ℝ`. -/
theorem subgradBregmanDiv_symmetrized (J : E → ℝ) (p q u v : E) :
    subgradBregmanDiv J p u v + subgradBregmanDiv J q v u = ⟪q - p, u - v⟫_ℝ := by
  simpa using subgradBregmanDiv_three_point J p q u v u

/-- Specialization of `subgradBregmanDiv` to `z ↦ (1 / 2) * ‖z‖ ^ 2`. -/
theorem subgradBregmanDiv_half_norm_sq (u v : E) :
    subgradBregmanDiv (fun z : E ↦ (1 / 2) * ‖z‖ ^ 2) v u v = (1 / 2) * ‖u - v‖ ^ 2 := by
  rw [subgradBregmanDiv_def]
  have h := norm_add_sq_real v (u - v); rw [add_sub_cancel] at h; linarith

private lemma inner_sub_convexComb (p v x y : E) {a b : ℝ} (hab : a + b = 1) :
    ⟪p, a • x + b • y - v⟫_ℝ = a * ⟪p, x - v⟫_ℝ + b * ⟪p, y - v⟫_ℝ := by
  have hsub : a • x + b • y - v = a • (x - v) + b • (y - v) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Subtracting the tangent affine function preserves convexity in both directions. -/
theorem convexOn_subgradBregmanDiv_iff {s : Set E} {J : E → ℝ} (p v : E) :
    ConvexOn ℝ s (fun u ↦ subgradBregmanDiv J p u v) ↔ ConvexOn ℝ s J := by
  constructor <;> intro h <;> refine ⟨h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · have hconv := h.2 hx hy ha hb hab
    simp only [smul_eq_mul, subgradBregmanDiv_def] at hconv ⊢
    rw [inner_sub_convexComb p v x y hab] at hconv
    have hc : J v = a * J v + b * J v := by rw [← add_mul, hab, one_mul]
    linarith
  · have hconv := h.2 hx hy ha hb hab
    simp only [smul_eq_mul, subgradBregmanDiv_def] at hconv ⊢
    rw [inner_sub_convexComb p v x y hab]
    have hc : J v = a * J v + b * J v := by rw [← add_mul, hab, one_mul]
    linarith

/-- If `J` is convex on `s`, then `u ↦ subgradBregmanDiv J p u v` is convex on `s`. -/
theorem convexOn_subgradBregmanDiv {s : Set E} {J : E → ℝ} (p v : E) (hJ : ConvexOn ℝ s J) :
    ConvexOn ℝ s (fun u ↦ subgradBregmanDiv J p u v) :=
  (convexOn_subgradBregmanDiv_iff p v).mpr hJ

/-- Subdifferential shift rule:
`q ∈ hilbertSubdiff (fun u ↦ D_J^p(u, v)) w ↔ q + p ∈ hilbertSubdiff J w`. -/
theorem mem_hilbertSubdiff_subgradBregmanDiv_iff {J : E → ℝ} {p q v w : E} :
    q ∈ hilbertSubdiff (fun u ↦ subgradBregmanDiv J p u v) w ↔ q + p ∈ hilbertSubdiff J w := by
  simp only [mem_hilbertSubdiff_iff, subgradBregmanDiv_def, inner_add_left, inner_sub_right]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end SubdiffAndBregman

/-! ### Adjoint linear map pairs and Frobenius matrix adjoint identities -/

section AdjointPair

variable {E F G : Type*}
variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Unbundled adjointness predicate for real linear maps `A : E →ₗ[ℝ] F` and `Astar : F →ₗ[ℝ] E`:
`∀ x y, ⟪A x, y⟫_ℝ = ⟪x, Astar y⟫_ℝ`. Definitionally equals
`LinearMap.IsAdjointPair (innerₗ E) (innerₗ F) A Astar`. -/
def IsAdjointPair (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) : Prop :=
  ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, Astar y⟫_ℝ

theorem isAdjointPair_def (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) :
    IsAdjointPair A Astar ↔ ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, Astar y⟫_ℝ := Iff.rfl

@[simp, grind =]
theorem isAdjointPair_iff {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} :
    IsAdjointPair A Astar ↔ ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, Astar y⟫_ℝ := Iff.rfl

theorem isAdjointPair_iff_linearMap {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} :
    IsAdjointPair A Astar ↔ LinearMap.IsAdjointPair (innerₗ E) (innerₗ F) A Astar := Iff.rfl

/-- Applying an adjoint pair in the left slot of the real inner product. -/
theorem IsAdjointPair.inner_left {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E}
    (h : IsAdjointPair A Astar) (x : E) (y : F) : ⟪A x, y⟫_ℝ = ⟪x, Astar y⟫_ℝ := h x y

/-- Applying an adjoint pair in the right slot of the real inner product. -/
theorem IsAdjointPair.inner_right {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E}
    (h : IsAdjointPair A Astar) (x : E) (y : F) : ⟪y, A x⟫_ℝ = ⟪Astar y, x⟫_ℝ := by
  rw [real_inner_comm, h x y, real_inner_comm]

/-- Symmetry of `IsAdjointPair` on real inner product spaces. -/
theorem IsAdjointPair.symm {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} (h : IsAdjointPair A Astar) :
    IsAdjointPair Astar A := fun y x ↦ by rw [real_inner_comm, ← h x y, real_inner_comm]

theorem isAdjointPair_symm_iff {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} :
    IsAdjointPair A Astar ↔ IsAdjointPair Astar A := ⟨IsAdjointPair.symm, IsAdjointPair.symm⟩

/-- The identity linear map is self-adjoint. -/
theorem isAdjointPair_id : IsAdjointPair (LinearMap.id : E →ₗ[ℝ] E) LinearMap.id :=
  fun _ _ ↦ rfl

/-- The zero linear map pair is mutually adjoint. -/
theorem isAdjointPair_zero : IsAdjointPair (0 : E →ₗ[ℝ] F) (0 : F →ₗ[ℝ] E) :=
  fun _ _ ↦ by simp

/-- Composition of adjoint pairs reverses order. -/
theorem IsAdjointPair.comp {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E}
    {B : F →ₗ[ℝ] G} {Bstar : G →ₗ[ℝ] F}
    (hB : IsAdjointPair B Bstar) (hA : IsAdjointPair A Astar) :
    IsAdjointPair (B ∘ₗ A) (Astar ∘ₗ Bstar) := fun x z ↦ by
  simp only [LinearMap.comp_apply, hB (A x) z, hA x (Bstar z)]

/-- Sum of adjoint pairs. -/
theorem IsAdjointPair.add {A₁ A₂ : E →ₗ[ℝ] F} {A₁star A₂star : F →ₗ[ℝ] E}
    (h₁ : IsAdjointPair A₁ A₁star) (h₂ : IsAdjointPair A₂ A₂star) :
    IsAdjointPair (A₁ + A₂) (A₁star + A₂star) := fun x y ↦ by
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, h₁ x y, h₂ x y]

/-- Difference of adjoint pairs. -/
theorem IsAdjointPair.sub {A₁ A₂ : E →ₗ[ℝ] F} {A₁star A₂star : F →ₗ[ℝ] E}
    (h₁ : IsAdjointPair A₁ A₁star) (h₂ : IsAdjointPair A₂ A₂star) :
    IsAdjointPair (A₁ - A₂) (A₁star - A₂star) := fun x y ↦ by
  simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, h₁ x y, h₂ x y]

/-- Negation of an adjoint pair. -/
theorem IsAdjointPair.neg {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} (h : IsAdjointPair A Astar) :
    IsAdjointPair (-A) (-Astar) := fun x y ↦ by
  simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, h x y]

/-- Scalar multiplication of an adjoint pair. -/
theorem IsAdjointPair.smul (c : ℝ) {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E}
    (h : IsAdjointPair A Astar) : IsAdjointPair (c • A) (c • Astar) := fun x y ↦ by
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, h x y]

end AdjointPair

section AdjointPairNormed

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness of the adjoint in a nondegenerate inner product space `E`. -/
theorem IsAdjointPair.unique [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : E →ₗ[ℝ] F} {Astar₁ Astar₂ : F →ₗ[ℝ] E}
    (h₁ : IsAdjointPair A Astar₁) (h₂ : IsAdjointPair A Astar₂) : Astar₁ = Astar₂ := by
  ext y; exact ext_inner_left ℝ fun x ↦ by rw [← h₁ x y, h₂ x y]

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every bounded linear operator between real Hilbert spaces pairs with its adjoint. -/
theorem _root_.ContinuousLinearMap.isAdjointPair_adjoint [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) : IsAdjointPair A.toLinearMap A.adjoint.toLinearMap :=
  fun x y ↦ (A.adjoint_inner_right x y).symm

/-- Every linear map between finite-dimensional real inner product spaces pairs with `adjoint`. -/
theorem _root_.LinearMap.isAdjointPair_adjoint [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) : IsAdjointPair A A.adjoint :=
  fun x y ↦ (A.adjoint_inner_right x y).symm

/-- For a real matrix `A`, `A.toEuclideanLin` and `Aᵀ.toEuclideanLin` form an adjoint pair. -/
theorem isAdjointPair_toEuclideanLin_transpose {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    IsAdjointPair A.toEuclideanLin Aᵀ.toEuclideanLin := by
  have h := A.toEuclideanLin_conjTranspose_eq_adjoint
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h ▸ A.toEuclideanLin.isAdjointPair_adjoint

end AdjointPairNormed

section FrobeniusAdjoint

open scoped Matrix.Norms.Frobenius

/-- Under `TauCeti`'s real Frobenius inner product, `⟪A * X, Y⟫_ℝ = ⟪X, Aᵀ * Y⟫_ℝ`. -/
theorem frobenius_inner_mul_left {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m k ℝ) (X : Matrix k n ℝ) (Y : Matrix m n ℝ) :
    ⟪A * X, Y⟫_ℝ = ⟪X, Aᵀ * Y⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  calc ∑ i : m, ∑ j : n, ∑ r : k, A i r * X r j * Y i j
      = ∑ i : m, ∑ r : k, ∑ j : n, A i r * X r j * Y i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r : k, ∑ i : m, ∑ j : n, A i r * X r j * Y i j := Finset.sum_comm
    _ = ∑ r : k, ∑ j : n, ∑ i : m, A i r * X r j * Y i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under `TauCeti`'s real Frobenius inner product, `⟪X * B, Y⟫_ℝ = ⟪X, Y * Bᵀ⟫_ℝ`. -/
theorem frobenius_inner_mul_right {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    (B : Matrix n l ℝ) (X : Matrix m n ℝ) (Y : Matrix m l ℝ) :
    ⟪X * B, Y⟫_ℝ = ⟪X, Y * Bᵀ⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end FrobeniusAdjoint

/-! ### Linear-operator regularized objective and bidirectional optimality -/

section LinearReg

variable {E F : Type*}
variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The quadratic-fidelity regularized objective `x ↦ J x + (1 / 2) * ‖A x - b‖ ^ 2`. -/
noncomputable def linearRegObj (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x : E) : ℝ :=
  J x + (1 / 2) * ‖A x - b‖ ^ 2

theorem linearRegObj_def (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    linearRegObj J A b x = J x + (1 / 2) * ‖A x - b‖ ^ 2 := rfl

@[simp, grind =]
theorem linearRegObj_zero_map (J : E → ℝ) (b : F) (x : E) :
    linearRegObj J 0 b x = J x + (1 / 2) * ‖b‖ ^ 2 := by simp [linearRegObj_def]

/-- If `J` is convex on `s`, then `linearRegObj J A b` is convex on `s`. -/
theorem convexOn_linearRegObj {s : Set E} {J : E → ℝ} (A : E →ₗ[ℝ] F) (b : F)
    (hJ : ConvexOn ℝ s J) : ConvexOn ℝ s (linearRegObj J A b) := by
  refine hJ.add ⟨hJ.1, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : A (t₁ • x + t₂ • y) - b = t₁ • (A x - b) + t₂ • (A y - b) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hsum,
      one_smul]
  rw [hlin]
  have hid :
      ‖t₁ • (A x - b) + t₂ • (A y - b)‖ ^ 2 + t₁ * t₂ * ‖(A x - b) - (A y - b)‖ ^ 2 =
        t₁ * ‖A x - b‖ ^ 2 + t₂ * ‖A y - b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht₁,
      Real.norm_of_nonneg ht₂, real_inner_smul_left, real_inner_smul_right]
    nlinarith [show t₁ ^ 2 + t₁ * t₂ = t₁ by nlinarith, show t₂ ^ 2 + t₁ * t₂ = t₂ by nlinarith]
  linarith [show 0 ≤ t₁ * t₂ * ‖(A x - b) - (A y - b)‖ ^ 2 by positivity]

/-- Global minimizer predicate for `linearRegObj J A b`. -/
def IsLinearRegMin (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x : E) : Prop :=
  ∀ y, linearRegObj J A b x ≤ linearRegObj J A b y

theorem isLinearRegMin_def (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    IsLinearRegMin J A b x ↔ ∀ y, linearRegObj J A b x ≤ linearRegObj J A b y := Iff.rfl

@[simp, grind =]
theorem isLinearRegMin_iff {J : E → ℝ} {A : E →ₗ[ℝ] F} {b : F} {x : E} :
    IsLinearRegMin J A b x ↔ ∀ y, linearRegObj J A b x ≤ linearRegObj J A b y := Iff.rfl

theorem isLinearRegMin_iff_isMinOn {J : E → ℝ} {A : E →ₗ[ℝ] F} {b : F} {x : E} :
    IsLinearRegMin J A b x ↔ IsMinOn (linearRegObj J A b) Set.univ x := by
  simp only [isLinearRegMin_iff, isMinOn_iff, Set.mem_univ, forall_const]

/-- **Quadratic expansion of the data-fidelity term** via an adjoint pair `(A, Astar)`:
`(1/2) ‖A y - b‖^2 - (1/2) ‖A x - b‖^2 = ⟪Astar (A x - b), y - x⟫_ℝ + (1/2) ‖A (y - x)‖^2`. -/
theorem half_norm_sq_sub_eq_inner_add_half_norm_sq {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E}
    (hA : IsAdjointPair A Astar) (b : F) (x y : E) :
    (1 / 2) * ‖A y - b‖ ^ 2 - (1 / 2) * ‖A x - b‖ ^ 2 =
      ⟪Astar (A x - b), y - x⟫_ℝ + (1 / 2) * ‖A (y - x)‖ ^ 2 := by
  have hdecomp : A y - b = (A x - b) + A (y - x) := by rw [map_sub]; abel
  have hsq : ‖A y - b‖ ^ 2 =
      ‖A x - b‖ ^ 2 + 2 * ⟪A x - b, A (y - x)⟫_ℝ + ‖A (y - x)‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
  linarith [hA.inner_right (y - x) (A x - b)]

/-- Quadratic lower bound at any point satisfying `Astar (b - A x) ∈ hilbertSubdiff J x`
(no convexity of `J` required). -/
theorem linearRegObj_sub_ge_half_norm_sq_of_mem_hilbertSubdiff
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {x : E}
    (hA : IsAdjointPair A Astar) (hp : Astar (b - A x) ∈ hilbertSubdiff J x) (y : E) :
    linearRegObj J A b x + (1 / 2) * ‖A (y - x)‖ ^ 2 ≤ linearRegObj J A b y := by
  have hsub := mem_hilbertSubdiff_iff.mp hp y
  have hexp := half_norm_sq_sub_eq_inner_add_half_norm_sq hA b x y
  have hneg : ⟪Astar (b - A x), y - x⟫_ℝ = -⟪Astar (A x - b), y - x⟫_ℝ := by
    rw [← neg_sub (A x) b, map_neg, inner_neg_left]
  simp only [linearRegObj_def]; linarith

/-- **Sufficiency of first-order optimality** (no convexity of `J` required). -/
theorem isLinearRegMin_of_mem_hilbertSubdiff
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {x : E}
    (hA : IsAdjointPair A Astar) (hp : Astar (b - A x) ∈ hilbertSubdiff J x) :
    IsLinearRegMin J A b x := fun y ↦ by
  linarith [linearRegObj_sub_ge_half_norm_sq_of_mem_hilbertSubdiff hA hp y,
    show (0 : ℝ) ≤ (1 / 2) * ‖A (y - x)‖ ^ 2 by positivity]

/-- **Necessity of first-order optimality** for convex `J`. -/
theorem mem_hilbertSubdiff_of_isLinearRegMin
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {x : E}
    (hJ : ConvexOn ℝ Set.univ J) (hA : IsAdjointPair A Astar)
    (hmin : IsLinearRegMin J A b x) : Astar (b - A x) ∈ hilbertSubdiff J x := by
  rw [mem_hilbertSubdiff_iff]; intro y
  have hneg : ⟪Astar (b - A x), y - x⟫_ℝ = -⟪Astar (A x - b), y - x⟫_ℝ := by
    rw [← neg_sub (A x) b, map_neg, inner_neg_left]
  rw [hneg]
  set d : ℝ := J y - J x + ⟪Astar (A x - b), y - x⟫_ℝ
  set c : ℝ := ‖A (y - x)‖ ^ 2
  suffices hd : 0 ≤ d by linarith
  by_contra hlt; push Not at hlt
  have hc_pos : 0 < c + 1 := by positivity
  set t : ℝ := min 1 (-d / (c + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hc_pos)
  set z : E := (1 - t) • x + t • y
  have hz_sub : z - x = t • (y - x) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
  have hconv : J z ≤ (1 - t) * J x + t * J y := by
    simpa [smul_eq_mul, z] using hJ.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
  have hexp := half_norm_sq_sub_eq_inner_add_half_norm_sq hA b x z
  rw [hz_sub, map_smul, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
    mul_pow] at hexp
  have hmin_z := hmin z; simp only [linearRegObj_def] at hmin_z
  have htc : t * (c + 1) ≤ -d := (le_div_iff₀ hc_pos).mp (min_le_right _ _)
  have hcomb : 0 ≤ t * (d + (1 / 2) * t * c) := by linarith
  nlinarith

/-- **Bidirectional first-order optimality theorem**: for convex `J` and adjoint pair
`(A, Astar)`, `IsLinearRegMin J A b x ↔ Astar (b - A x) ∈ hilbertSubdiff J x`. -/
theorem isLinearRegMin_iff_mem_hilbertSubdiff
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {x : E}
    (hJ : ConvexOn ℝ Set.univ J) (hA : IsAdjointPair A Astar) :
    IsLinearRegMin J A b x ↔ Astar (b - A x) ∈ hilbertSubdiff J x :=
  ⟨mem_hilbertSubdiff_of_isLinearRegMin hJ hA, isLinearRegMin_of_mem_hilbertSubdiff hA⟩

/-- All global minimizers of `linearRegObj J A b` share the same image under `A` when `F` is a
normed inner product space. -/
theorem map_eq_of_isLinearRegMin {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {J : E → ℝ} {A : E →ₗ[ℝ] F'} {Astar : F' →ₗ[ℝ] E} {b : F'} {x₁ x₂ : E}
    (hJ : ConvexOn ℝ Set.univ J) (hA : IsAdjointPair A Astar)
    (h₁ : IsLinearRegMin J A b x₁) (h₂ : IsLinearRegMin J A b x₂) : A x₁ = A x₂ := by
  have hlow := linearRegObj_sub_ge_half_norm_sq_of_mem_hilbertSubdiff hA
    (mem_hilbertSubdiff_of_isLinearRegMin hJ hA h₁) x₂
  have hsq : ‖A (x₂ - x₁)‖ ^ 2 = 0 := by nlinarith [h₂ x₁, sq_nonneg ‖A (x₂ - x₁)‖]
  have hzero : A (x₂ - x₁) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [map_sub, sub_eq_zero] at hzero; exact hzero.symm

end LinearReg

/-! ### Bregman iterative regularization: Version 1 and Version 2 equivalence -/

section BregmanIteration

variable {E F : Type*}
variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Version 1 Bregman iteration subproblem objective:
`u ↦ subgradBregmanDiv J p_k u x_k + (1 / 2) * ‖A u - b‖ ^ 2`. -/
noncomputable def bregmanRegObj (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x_k p_k u : E) : ℝ :=
  subgradBregmanDiv J p_k u x_k + (1 / 2) * ‖A u - b‖ ^ 2

theorem bregmanRegObj_def (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x_k p_k u : E) :
    bregmanRegObj J A b x_k p_k u = subgradBregmanDiv J p_k u x_k + (1 / 2) * ‖A u - b‖ ^ 2 := rfl

@[simp, grind =]
theorem bregmanRegObj_self (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x_k p_k : E) :
    bregmanRegObj J A b x_k p_k x_k = (1 / 2) * ‖A x_k - b‖ ^ 2 := by simp [bregmanRegObj_def]

/-- With zero subgradient, `bregmanRegObj` shifts `linearRegObj` by `-J x_k`. -/
theorem bregmanRegObj_zero_subgrad (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x_k u : E) :
    bregmanRegObj J A b x_k 0 u = linearRegObj J A b u - J x_k := by
  simp only [bregmanRegObj_def, subgradBregmanDiv_zero_subgrad, linearRegObj_def]; ring

/-- **Algebraic shift lemma**: when `p_k = Astar r`, the difference
`bregmanRegObj J A b x_k (Astar r) u - linearRegObj J A (b + r) u` is independent of `u`. -/
theorem bregmanRegObj_sub_linearRegObj_add
    {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} (hA : IsAdjointPair A Astar)
    (J : E → ℝ) (b r : F) (x_k u : E) :
    bregmanRegObj J A b x_k (Astar r) u - linearRegObj J A (b + r) u =
      ⟪Astar r, x_k⟫_ℝ - J x_k - ⟪b, r⟫_ℝ - (1 / 2) * ‖r‖ ^ 2 := by
  simp only [bregmanRegObj_def, subgradBregmanDiv_def, linearRegObj_def, inner_sub_right]
  have hnorm : ‖A u - (b + r)‖ ^ 2 = ‖A u - b‖ ^ 2 - 2 * ⟪A u - b, r⟫_ℝ + ‖r‖ ^ 2 := by
    rw [show A u - (b + r) = (A u - b) - r by abel, norm_sub_sq_real]
  have hinner : ⟪A u - b, r⟫_ℝ = ⟪Astar r, u⟫_ℝ - ⟪b, r⟫_ℝ := by
    rw [inner_sub_left, hA.inner_left u r, real_inner_comm u (Astar r)]
  linarith

/-- One step of Version 1 Bregman iteration: `x_next` minimizes `bregmanRegObj J A b x_k p_k`. -/
def IsBregmanStepV1 (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x_k p_k x_next : E) : Prop :=
  ∀ u, bregmanRegObj J A b x_k p_k x_next ≤ bregmanRegObj J A b x_k p_k u

theorem isBregmanStepV1_def (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x_k p_k x_next : E) :
    IsBregmanStepV1 J A b x_k p_k x_next ↔
      ∀ u, bregmanRegObj J A b x_k p_k x_next ≤ bregmanRegObj J A b x_k p_k u := Iff.rfl

@[simp, grind =]
theorem isBregmanStepV1_iff {J : E → ℝ} {A : E →ₗ[ℝ] F} {b : F} {x_k p_k x_next : E} :
    IsBregmanStepV1 J A b x_k p_k x_next ↔
      ∀ u, bregmanRegObj J A b x_k p_k x_next ≤ bregmanRegObj J A b x_k p_k u := Iff.rfl

/-- **Single-step V1/V2 equivalence** (no convexity of `J` required). -/
theorem isBregmanStepV1_iff_isLinearRegMin_add
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} (hA : IsAdjointPair A Astar)
    (b r : F) (x_k u : E) :
    IsBregmanStepV1 J A b x_k (Astar r) u ↔ IsLinearRegMin J A (b + r) u := by
  simp only [isBregmanStepV1_iff, isLinearRegMin_iff]
  refine forall_congr' fun v ↦ ?_
  have hu := bregmanRegObj_sub_linearRegObj_add hA J b r x_k u
  have hv := bregmanRegObj_sub_linearRegObj_add hA J b r x_k v
  constructor <;> intro hle <;> linarith

/-- Single-step subgradient update for convex `J`. -/
theorem mem_hilbertSubdiff_of_isBregmanStepV1
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {x_k p_k x_next : E}
    (hJ : ConvexOn ℝ Set.univ J) (hA : IsAdjointPair A Astar)
    (hstep : IsBregmanStepV1 J A b x_k p_k x_next) :
    p_k - Astar (A x_next - b) ∈ hilbertSubdiff J x_next := by
  have hmem := mem_hilbertSubdiff_of_isLinearRegMin (convexOn_subgradBregmanDiv p_k x_k hJ) hA hstep
  have hshift := mem_hilbertSubdiff_subgradBregmanDiv_iff.mp hmem
  rwa [show Astar (b - A x_next) + p_k = p_k - Astar (A x_next - b) by
    rw [← neg_sub (A x_next) b, map_neg]; abel] at hshift

/-- **Version 1 Bregman iterative regularization trajectory**. -/
def IsBregmanTrajV1 (J : E → ℝ) (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) (b : F)
    (x p : ℕ → E) : Prop :=
  x 0 = 0 ∧ p 0 = 0 ∧ ∀ k,
    IsBregmanStepV1 J A b (x k) (p k) (x (k + 1)) ∧
      p (k + 1) = p k - Astar (A (x (k + 1)) - b)

theorem isBregmanTrajV1_def (J : E → ℝ) (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) (b : F)
    (x p : ℕ → E) :
    IsBregmanTrajV1 J A Astar b x p ↔
      x 0 = 0 ∧ p 0 = 0 ∧ ∀ k,
        IsBregmanStepV1 J A b (x k) (p k) (x (k + 1)) ∧
          p (k + 1) = p k - Astar (A (x (k + 1)) - b) := Iff.rfl

/-- **Version 2 ("add-back-the-residual") Bregman iterative regularization trajectory**. -/
def IsBregmanTrajV2 (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x : ℕ → E) (bSeq : ℕ → F) : Prop :=
  x 0 = 0 ∧ bSeq 0 = 0 ∧ ∀ k,
    bSeq (k + 1) = b + (bSeq k - A (x k)) ∧ IsLinearRegMin J A (bSeq (k + 1)) (x (k + 1))

theorem isBregmanTrajV2_def (J : E → ℝ) (A : E →ₗ[ℝ] F) (b : F) (x : ℕ → E) (bSeq : ℕ → F) :
    IsBregmanTrajV2 J A b x bSeq ↔
      x 0 = 0 ∧ bSeq 0 = 0 ∧ ∀ k,
        bSeq (k + 1) = b + (bSeq k - A (x k)) ∧
          IsLinearRegMin J A (bSeq (k + 1)) (x (k + 1)) := Iff.rfl

/-- Canonical Version 2 add-back data sequence associated to an iterate sequence `x : ℕ → E`. -/
def bregmanAddBack (A : E →ₗ[ℝ] F) (b : F) (x : ℕ → E) : ℕ → F
  | 0 => 0
  | k + 1 => b + (bregmanAddBack A b x k - A (x k))

@[simp, grind =] theorem bregmanAddBack_zero (A : E →ₗ[ℝ] F) (b : F) (x : ℕ → E) :
    bregmanAddBack A b x 0 = 0 := rfl

@[simp, grind =] theorem bregmanAddBack_succ (A : E →ₗ[ℝ] F) (b : F) (x : ℕ → E) (k : ℕ) :
    bregmanAddBack A b x (k + 1) = b + (bregmanAddBack A b x k - A (x k)) := rfl

/-- Closed-form add-back formula: `bregmanAddBack A b x k = k • b - ∑ i ∈ range k, A (x i)`. -/
theorem bregmanAddBack_eq_sub_sum (A : E →ₗ[ℝ] F) (b : F) (x : ℕ → E) (k : ℕ) :
    bregmanAddBack A b x k = k • b - ∑ i ∈ Finset.range k, A (x i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [bregmanAddBack_succ, ih, Finset.sum_range_succ, succ_nsmul']; abel

/-- Any sequence `bSeq` obeying the Version 2 recursion equals `bregmanAddBack A b x`. -/
theorem bSeq_eq_bregmanAddBack_of_isBregmanTrajV2 {J : E → ℝ} {A : E →ₗ[ℝ] F} {b : F}
    {x : ℕ → E} {bSeq : ℕ → F} (hV2 : IsBregmanTrajV2 J A b x bSeq) (k : ℕ) :
    bSeq k = bregmanAddBack A b x k := by
  induction k with
  | zero => exact hV2.2.1
  | succ k ih => rw [(hV2.2.2 k).1, ih, bregmanAddBack_succ]

/-- Cumulative-residual formula: `p k = ∑ i ∈ range k, Astar (b - A (x (i + 1)))`. -/
theorem bregman_subgrad_eq_sum_residuals {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F}
    {x p : ℕ → E} (hp0 : p 0 = 0)
    (hp_step : ∀ k, p (k + 1) = p k - Astar (A (x (k + 1)) - b)) (k : ℕ) :
    p k = ∑ i ∈ Finset.range k, Astar (b - A (x (i + 1))) := by
  induction k with
  | zero => simp [hp0]
  | succ k ih =>
    rw [hp_step k, ih, Finset.sum_range_succ, ← neg_sub b (A (x (k + 1))), map_neg, sub_neg_eq_add]

/-- **Subgradient-residual identity**: `p k = Astar (bSeq k - A (x k))` for all `k`. -/
theorem bregman_subgrad_eq_adjoint_residual {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F}
    {x p : ℕ → E} {bSeq : ℕ → F} (hx0 : x 0 = 0) (hp0 : p 0 = 0) (hb0 : bSeq 0 = 0)
    (hp_step : ∀ k, p (k + 1) = p k - Astar (A (x (k + 1)) - b))
    (hb_step : ∀ k, bSeq (k + 1) = b + (bSeq k - A (x k))) (k : ℕ) :
    p k = Astar (bSeq k - A (x k)) := by
  induction k with
  | zero => simp [hx0, hp0, hb0]
  | succ k ih => rw [hp_step k, ih, hb_step k, ← map_sub]; congr 1; abel

section TrajEquiv

variable {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {x : ℕ → E}

/-- **Version 2 implies Version 1** (no convexity required). -/
theorem isBregmanTrajV1_of_isBregmanTrajV2 {bSeq : ℕ → F}
    (hA : IsAdjointPair A Astar) (hV2 : IsBregmanTrajV2 J A b x bSeq) :
    IsBregmanTrajV1 J A Astar b x (fun k ↦ Astar (bSeq k - A (x k))) := by
  refine ⟨hV2.1, by simp [hV2.1, hV2.2.1], fun k ↦ ⟨?_, ?_⟩⟩
  · rw [isBregmanStepV1_iff_isLinearRegMin_add hA b (bSeq k - A (x k)) (x k) (x (k + 1)),
      ← (hV2.2.2 k).1]; exact (hV2.2.2 k).2
  · dsimp only; rw [(hV2.2.2 k).1, ← map_sub]; congr 1; abel

/-- **Version 1 implies Version 2** (no convexity required). -/
theorem isBregmanTrajV2_of_isBregmanTrajV1 {p : ℕ → E}
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p) :
    IsBregmanTrajV2 J A b x (bregmanAddBack A b x) := by
  have hp_eq := bregman_subgrad_eq_adjoint_residual hV1.1 hV1.2.1 rfl
    (fun k ↦ (hV1.2.2 k).2) (fun k ↦ bregmanAddBack_succ A b x k)
  refine ⟨hV1.1, rfl, fun k ↦ ⟨rfl, ?_⟩⟩
  rw [bregmanAddBack_succ, ← isBregmanStepV1_iff_isLinearRegMin_add hA b
    (bregmanAddBack A b x k - A (x k)) (x k) (x (k + 1)), ← hp_eq k]
  exact (hV1.2.2 k).1

/-- Full **Version 1 $\iff$ Version 2** equivalence for Bregman iterative regularization. -/
theorem exists_isBregmanTrajV1_iff_exists_isBregmanTrajV2 (hA : IsAdjointPair A Astar) :
    (∃ p, IsBregmanTrajV1 J A Astar b x p) ↔ (∃ bSeq, IsBregmanTrajV2 J A b x bSeq) :=
  ⟨fun ⟨_, hV1⟩ ↦ ⟨bregmanAddBack A b x, isBregmanTrajV2_of_isBregmanTrajV1 hA hV1⟩,
   fun ⟨bSeq, hV2⟩ ↦ ⟨fun k ↦ Astar (bSeq k - A (x k)), isBregmanTrajV1_of_isBregmanTrajV2 hA hV2⟩⟩

/-- Along any V1 trajectory of convex `J`, `p (k + 1) ∈ hilbertSubdiff J (x (k + 1))`. -/
theorem mem_hilbertSubdiff_succ_of_isBregmanTrajV1 {p : ℕ → E}
    (hJ : ConvexOn ℝ Set.univ J) (hA : IsAdjointPair A Astar)
    (hV1 : IsBregmanTrajV1 J A Astar b x p) (k : ℕ) :
    p (k + 1) ∈ hilbertSubdiff J (x (k + 1)) := by
  rw [(hV1.2.2 k).2]; exact mem_hilbertSubdiff_of_isBregmanStepV1 hJ hA (hV1.2.2 k).1

/-- Along any V1 trajectory of convex `J` with `0 ∈ hilbertSubdiff J 0`, every iterate satisfies
`p k ∈ hilbertSubdiff J (x k)`. -/
theorem mem_hilbertSubdiff_of_isBregmanTrajV1 {p : ℕ → E}
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p) (k : ℕ) :
    p k ∈ hilbertSubdiff J (x k) := by
  cases k with
  | zero => rwa [hV1.1, hV1.2.1]
  | succ k => exact mem_hilbertSubdiff_succ_of_isBregmanTrajV1 hJ hA hV1 k

end TrajEquiv

/-! ### Residual monotonicity, Bregman descent, discrepancy principle, and $O(1/N)$ rate -/

/-- **One-step Bregman descent inequality** (no convexity or adjoint hypothesis required). -/
theorem bregman_descent_ineq {J : E → ℝ} {A : E →ₗ[ℝ] F} {b : F} {x_k p_k x_next : E}
    (hstep : IsBregmanStepV1 J A b x_k p_k x_next) :
    subgradBregmanDiv J p_k x_next x_k + (1 / 2) * ‖A x_next - b‖ ^ 2 ≤
      (1 / 2) * ‖A x_k - b‖ ^ 2 := by
  have h := hstep x_k; rwa [bregmanRegObj_def, bregmanRegObj_self] at h

/-- One-step squared residual monotonicity given `p_k ∈ hilbertSubdiff J x_k`. -/
theorem residual_norm_sq_antitone_step {J : E → ℝ} {A : E →ₗ[ℝ] F} {b : F} {x_k p_k x_next : E}
    (hp : p_k ∈ hilbertSubdiff J x_k) (hstep : IsBregmanStepV1 J A b x_k p_k x_next) :
    ‖A x_next - b‖ ^ 2 ≤ ‖A x_k - b‖ ^ 2 := by
  linarith [bregman_descent_ineq hstep,
    subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := x_next) hp]

/-- **Exact step identity** for the Bregman distance to an arbitrary reference point `x_star`. -/
theorem subgradBregmanDiv_step_identity
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {p_k x_next p_next : E}
    (x_k : E) (hA : IsAdjointPair A Astar)
    (hp_upd : p_next = p_k - Astar (A x_next - b)) (x_star : E) :
    subgradBregmanDiv J p_next x_star x_next + subgradBregmanDiv J p_k x_next x_k -
        subgradBregmanDiv J p_k x_star x_k = ⟪A x_next - b, A x_star - A x_next⟫_ℝ := by
  rw [subgradBregmanDiv_three_point, hp_upd, sub_sub_cancel, ← map_sub]
  exact (hA.inner_right (x_star - x_next) (A x_next - b)).symm

/-- **Exact-solution step identity**: when `A x_star = b`,
`D_J^{p_{k+1}}(x_star, x_{k+1}) + D_J^{p_k}(x_{k+1}, x_k) + ‖A x_{k+1} - b‖^2 =
  D_J^{p_k}(x_star, x_k)`. -/
theorem subgradBregmanDiv_exact_sol_step_eq
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {p_k x_next p_next x_star : E}
    (x_k : E) (hA : IsAdjointPair A Astar)
    (hp_upd : p_next = p_k - Astar (A x_next - b)) (hexact : A x_star = b) :
    subgradBregmanDiv J p_next x_star x_next + subgradBregmanDiv J p_k x_next x_k +
        ‖A x_next - b‖ ^ 2 = subgradBregmanDiv J p_k x_star x_k := by
  have h := subgradBregmanDiv_step_identity (J := J) x_k hA hp_upd x_star
  rw [hexact, ← neg_sub (A x_next) b, inner_neg_right, real_inner_self_eq_norm_sq] at h; linarith

/-- **Morozov discrepancy monotonicity** (noisy-data semiconvergence). -/
theorem subgradBregmanDiv_discrepancy_step_le
    {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F}
    {x_k p_k x_next p_next x_star : E}
    (hA : IsAdjointPair A Astar) (hp : p_k ∈ hilbertSubdiff J x_k)
    (hp_upd : p_next = p_k - Astar (A x_next - b))
    (hnoise : ‖A x_star - b‖ ≤ ‖A x_next - b‖) :
    subgradBregmanDiv J p_next x_star x_next ≤ subgradBregmanDiv J p_k x_star x_k := by
  have hid := subgradBregmanDiv_step_identity (J := J) x_k hA hp_upd x_star
  rw [show A x_star - A x_next = (A x_star - b) - (A x_next - b) by abel,
    inner_sub_right, real_inner_self_eq_norm_sq] at hid
  have hcs := real_inner_le_norm (A x_next - b) (A x_star - b)
  have hmul : ‖A x_next - b‖ * ‖A x_star - b‖ ≤ ‖A x_next - b‖ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hnoise (norm_nonneg _)
  linarith [subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := x_next) hp]

section Rates

variable {J : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {b : F} {x p : ℕ → E}

/-- Telescoping Bregman energy bound along any V1 trajectory (no convexity required). -/
theorem sum_subgradBregmanDiv_add_residual_le
    (hV1 : IsBregmanTrajV1 J A Astar b x p) (N : ℕ) :
    (∑ k ∈ Finset.range N, subgradBregmanDiv J (p k) (x (k + 1)) (x k)) +
        (1 / 2) * ‖A (x N) - b‖ ^ 2 ≤ (1 / 2) * ‖b‖ ^ 2 := by
  induction N with
  | zero => simp [hV1.1]
  | succ N ih => rw [Finset.sum_range_succ]; linarith [bregman_descent_ineq (hV1.2.2 N).1]

/-- **One-step residual norm monotonicity**: `‖A (x (k + 1)) - b‖ ≤ ‖A (x k) - b‖`. -/
theorem residual_norm_antitone_of_isBregmanTrajV1
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p) (k : ℕ) :
    ‖A (x (k + 1)) - b‖ ≤ ‖A (x k) - b‖ := by
  have hsq := residual_norm_sq_antitone_step
    (mem_hilbertSubdiff_of_isBregmanTrajV1 hJ h0 hA hV1 k) (hV1.2.2 k).1
  nlinarith [norm_nonneg (A (x (k + 1)) - b), norm_nonneg (A (x k) - b)]

/-- Global antitonicity of `k ↦ ‖A (x k) - b‖` along a V1 trajectory. -/
theorem antitone_residual_norm_of_isBregmanTrajV1
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p) :
    Antitone (fun k ↦ ‖A (x k) - b‖) :=
  antitone_nat_of_succ_le (residual_norm_antitone_of_isBregmanTrajV1 hJ h0 hA hV1)

/-- **Monotonicity of Bregman distance to an exact solution** `A x_star = b`. -/
theorem subgradBregmanDiv_to_exact_sol_antitone {x_star : E}
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p)
    (hexact : A x_star = b) (k : ℕ) :
    subgradBregmanDiv J (p (k + 1)) x_star (x (k + 1)) ≤
      subgradBregmanDiv J (p k) x_star (x k) := by
  have heq := subgradBregmanDiv_exact_sol_step_eq (J := J) (x k) hA (hV1.2.2 k).2 hexact
  have hnn := subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := x (k + 1))
    (mem_hilbertSubdiff_of_isBregmanTrajV1 hJ h0 hA hV1 k)
  linarith [sq_nonneg ‖A (x (k + 1)) - b‖]

/-- Global antitonicity of `k ↦ D_J^{p_k}(x_star, x_k)` for an exact solution `A x_star = b`. -/
theorem antitone_subgradBregmanDiv_to_exact_sol {x_star : E}
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p)
    (hexact : A x_star = b) :
    Antitone (fun k ↦ subgradBregmanDiv J (p k) x_star (x k)) :=
  antitone_nat_of_succ_le (subgradBregmanDiv_to_exact_sol_antitone hJ h0 hA hV1 hexact)

/-- **Cumulative squared residual bound**: `∑_{k < N} ‖A (x (k + 1)) - b‖ ^ 2 ≤ J x_star - J 0`. -/
theorem sum_residual_norm_sq_le_of_exact_sol {x_star : E}
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p)
    (hexact : A x_star = b) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖A (x (k + 1)) - b‖ ^ 2 ≤ J x_star - J 0 := by
  have htele :
      subgradBregmanDiv J (p N) x_star (x N) +
          ∑ k ∈ Finset.range N, ‖A (x (k + 1)) - b‖ ^ 2 ≤ J x_star - J 0 := by
    induction N with
    | zero => simp [hV1.1, hV1.2.1]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have heq := subgradBregmanDiv_exact_sol_step_eq (J := J) (x N) hA (hV1.2.2 N).2 hexact
      have hnn := subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := x (N + 1))
        (mem_hilbertSubdiff_of_isBregmanTrajV1 hJ h0 hA hV1 N)
      linarith
  linarith [subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := x_star)
    (mem_hilbertSubdiff_of_isBregmanTrajV1 hJ h0 hA hV1 N)]

/-- **Division-free $O(1/N)$ residual convergence rate** (Osher–Burger–Goldfarb–Xu–Yin). -/
theorem mul_residual_norm_sq_le_of_exact_sol {x_star : E}
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p)
    (hexact : A x_star = b) (N : ℕ) :
    (N : ℝ) * ‖A (x N) - b‖ ^ 2 ≤ J x_star - J 0 := by
  have hanti := antitone_residual_norm_of_isBregmanTrajV1 hJ h0 hA hV1
  calc (N : ℝ) * ‖A (x N) - b‖ ^ 2
      = ∑ _k ∈ Finset.range N, ‖A (x N) - b‖ ^ 2 := by simp
    _ ≤ ∑ k ∈ Finset.range N, ‖A (x (k + 1)) - b‖ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ by
          have hnorm := hanti (Finset.mem_range.mp hk)
          nlinarith [norm_nonneg (A (x N) - b), norm_nonneg (A (x (k + 1)) - b)]
    _ ≤ J x_star - J 0 := sum_residual_norm_sq_le_of_exact_sol hJ h0 hA hV1 hexact N

/-- **$O(1/N)$ squared residual convergence rate** for `0 < N`. -/
theorem residual_norm_sq_le_div_of_exact_sol {x_star : E}
    (hJ : ConvexOn ℝ Set.univ J) (h0 : 0 ∈ hilbertSubdiff J 0)
    (hA : IsAdjointPair A Astar) (hV1 : IsBregmanTrajV1 J A Astar b x p)
    (hexact : A x_star = b) {N : ℕ} (hN : 0 < N) :
    ‖A (x N) - b‖ ^ 2 ≤ (J x_star - J 0) / N := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN), mul_comm]
  exact mul_residual_norm_sq_le_of_exact_sol hJ h0 hA hV1 hexact N

end Rates

end BregmanIteration

/-! ### Concrete nontrivial positive and negative witnesses -/

section Witnesses

/-- Negative witness for `IsAdjointPair` on `ℝ`: `LinearMap.id` and `0` are not mutually adjoint. -/
theorem exists_not_isAdjointPair_real : ∃ (A Astar : ℝ →ₗ[ℝ] ℝ), ¬ IsAdjointPair A Astar :=
  ⟨LinearMap.id, 0, fun h ↦ by have h1 := h 1 1; simp at h1⟩

/-- Negative subdifferential witness on `ℝ`: `2 ∉ hilbertSubdiff |·| 0`. -/
theorem not_mem_hilbertSubdiff_abs_two : (2 : ℝ) ∉ hilbertSubdiff (fun x : ℝ ↦ |x|) 0 := fun h ↦ by
  have h1 := mem_hilbertSubdiff_iff.mp h 1; norm_num at h1

/-- Negative Bregman divergence witness: `subgradBregmanDiv` can be strictly negative off `∂J`. -/
theorem subgradBregmanDiv_abs_neg_witness :
    subgradBregmanDiv (fun x : ℝ ↦ |x|) (2 : ℝ) 1 0 = -1 := by
  simp [subgradBregmanDiv_def]; norm_num

/-- **Sharpness counterexample for `ConvexOn`**: on `ℝ`, the non-convex quadratic
`J x = -(1 / 4) * x ^ 2` attains a strict global minimum of `linearRegObj J id 0` at `x = 0`,
yet `0 ∉ hilbertSubdiff J 0`. -/
theorem exists_isLinearRegMin_not_mem_hilbertSubdiff_nonconvex :
    ∃ J : ℝ → ℝ,
      IsLinearRegMin J (LinearMap.id (R := ℝ) (M := ℝ)) 0 0 ∧
      LinearMap.id (R := ℝ) (M := ℝ) (0 - LinearMap.id (R := ℝ) (M := ℝ) 0) ∉
        hilbertSubdiff J 0 := by
  refine ⟨fun x ↦ -(1 / 4) * x ^ 2, fun y ↦ ?_, fun h ↦ ?_⟩
  · simp only [linearRegObj_def, LinearMap.id_apply, sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg y]
  · have h1 := mem_hilbertSubdiff_iff.mp h 1
    simp only [LinearMap.id_apply, sub_self, inner_zero_left, add_zero] at h1; norm_num at h1

private def absTrajX : ℕ → ℝ | 0 => 0 | 1 => 1 | _ + 2 => 2

private def absTrajB : ℕ → ℝ | 0 => 0 | 1 => 2 | _ + 2 => 3

/-- **Concrete 1D nontrivial Bregman trajectory on `ℝ`** with `J x = |x|`, `A = id`, `b = 2`:
soft-thresholding yields biased `x 1 = 1` (`D_J^0(1, 0) = 1`), and Bregman add-back achieves
exact contrast recovery `x 2 = 2 = b` in two steps. -/
theorem absTrajReal_isBregmanTrajV1 :
    ∃ (x p : ℕ → ℝ),
      IsBregmanTrajV1 (fun t : ℝ ↦ |t|) LinearMap.id LinearMap.id 2 x p ∧
      x 1 = 1 ∧ x 2 = 2 ∧ subgradBregmanDiv (fun t : ℝ ↦ |t|) (p 0) (x 1) (x 0) = 1 := by
  have hstep (r c : ℝ) (hc : 0 ≤ c) (hrc : r - c = 1) :
      IsLinearRegMin (fun t : ℝ ↦ |t|) LinearMap.id r c := by
    apply isLinearRegMin_of_mem_hilbertSubdiff isAdjointPair_id
    rw [mem_hilbertSubdiff_iff]; intro y
    simp only [LinearMap.id_apply, hrc, RCLike.inner_apply, conj_trivial]
    rw [abs_of_nonneg hc]; linarith [le_abs_self y]
  have hV2 : IsBregmanTrajV2 (fun t : ℝ ↦ |t|) LinearMap.id 2 absTrajX absTrajB := by
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    rcases k with _ | _ | k
    · exact ⟨by simp [absTrajB, absTrajX], hstep 2 1 (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num [absTrajB, absTrajX], hstep 3 2 (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num [absTrajB, absTrajX], hstep 3 2 (by norm_num) (by norm_num)⟩
  refine ⟨absTrajX, fun k ↦ LinearMap.id (absTrajB k - LinearMap.id (absTrajX k)),
    isBregmanTrajV1_of_isBregmanTrajV2 isAdjointPair_id hV2, rfl, rfl, ?_⟩
  simp [subgradBregmanDiv_def, absTrajX, absTrajB]

private def senseMatFinTwo : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0

private noncomputable def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private noncomputable def mkVec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![a]

private noncomputable def l1TrajX : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0 | 1 => mkVec2 1 0 | _ + 2 => mkVec2 2 0

private noncomputable def l1TrajB : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => 0 | 1 => mkVec1 2 | _ + 2 => mkVec1 3

private lemma senseMatFinTwo_apply (v : EuclideanSpace ℝ (Fin 2)) :
    senseMatFinTwo.toEuclideanLin v = mkVec1 (v 0) := by
  ext i; fin_cases i
  simp [senseMatFinTwo, mkVec1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

private lemma senseMatFinTwo_transpose_apply (w : EuclideanSpace ℝ (Fin 1)) :
    senseMatFinTwoᵀ.toEuclideanLin w = mkVec2 (w 0) 0 := by
  ext j; fin_cases j <;>
    simp [senseMatFinTwo, mkVec2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]

private lemma mkVec2_mem_subdiff_l1 (c : ℝ) (hc : 0 ≤ c) :
    mkVec2 1 0 ∈ hilbertSubdiff (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0| + |v 1|)
      (mkVec2 c 0) := by
  rw [mem_hilbertSubdiff_iff]; intro y
  have hinner : ⟪mkVec2 1 0, y - mkVec2 c 0⟫_ℝ = y 0 - c := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mkVec2]
  rw [hinner, show mkVec2 c 0 0 = c from rfl, show mkVec2 c 0 1 = 0 from rfl, abs_zero,
    add_zero, abs_of_nonneg hc]
  linarith [le_abs_self (y 0), abs_nonneg (y 1)]

/-- **Concrete 2D underdetermined Version 2 Bregman trajectory** on `EuclideanSpace ℝ (Fin 2)`
with `J(x) = |x₀| + |x₁|` and `1 × 2` sensing matrix `M = [1, 0]`, `b = [2]`:
recovers the exact sparse minimum-`ℓ¹` solution `(2, 0)` in two steps. -/
theorem l1TrajFinTwo_isBregmanTrajV2 :
    ∃ (M : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (bSeq : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsBregmanTrajV2 (fun v ↦ |v 0| + |v 1|) M.toEuclideanLin b x bSeq ∧
      x 1 0 = 1 ∧ x 1 1 = 0 ∧ x 2 0 = 2 ∧ x 2 1 = 0 ∧ M.toEuclideanLin (x 2) = b := by
  have hA := isAdjointPair_toEuclideanLin_transpose senseMatFinTwo
  have hstep (r c : ℝ) (hc : 0 ≤ c) (hrc : r - c = 1) :
      IsLinearRegMin (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0| + |v 1|)
        senseMatFinTwo.toEuclideanLin (mkVec1 r) (mkVec2 c 0) := by
    apply isLinearRegMin_of_mem_hilbertSubdiff hA
    have heq : senseMatFinTwoᵀ.toEuclideanLin
        (mkVec1 r - senseMatFinTwo.toEuclideanLin (mkVec2 c 0)) = mkVec2 1 0 := by
      rw [senseMatFinTwo_apply, senseMatFinTwo_transpose_apply]
      ext j; fin_cases j <;> simp [mkVec1, mkVec2, hrc]
    rw [heq]; exact mkVec2_mem_subdiff_l1 c hc
  refine ⟨senseMatFinTwo, mkVec1 2, l1TrajX, l1TrajB, ⟨rfl, rfl, fun k ↦ ?_⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  · rcases k with _ | _ | k
    · exact ⟨by ext i; fin_cases i; simp [l1TrajB, l1TrajX, mkVec1],
        hstep 2 1 (by norm_num) (by norm_num)⟩
    · refine ⟨?_, hstep 3 2 (by norm_num) (by norm_num)⟩
      rw [senseMatFinTwo_apply]; ext i; fin_cases i
      simp [l1TrajB, l1TrajX, mkVec1, mkVec2]; norm_num
    · refine ⟨?_, hstep 3 2 (by norm_num) (by norm_num)⟩
      rw [senseMatFinTwo_apply]; ext i; fin_cases i; simp [l1TrajB, l1TrajX, mkVec1, mkVec2]
  · rw [senseMatFinTwo_apply]; ext i; fin_cases i; simp [l1TrajX, mkVec1, mkVec2]

/-- Induced Version 1 Bregman trajectory on `EuclideanSpace ℝ (Fin 2)` for the underdetermined
`1 × 2` sensing matrix `M = [1, 0]` and `ℓ¹` regularizer. -/
theorem l1TrajFinTwo_isBregmanTrajV1 :
    ∃ (M : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (x p : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsBregmanTrajV1 (fun v ↦ |v 0| + |v 1|) M.toEuclideanLin Mᵀ.toEuclideanLin b x p ∧
      x 1 0 = 1 ∧ x 2 0 = 2 ∧ M.toEuclideanLin (x 2) = b := by
  obtain ⟨M, b, x, bSeq, hV2, h10, _, h20, _, hexact⟩ := l1TrajFinTwo_isBregmanTrajV2
  exact ⟨M, b, x, fun k ↦ Mᵀ.toEuclideanLin (bSeq k - M.toEuclideanLin (x k)),
    isBregmanTrajV1_of_isBregmanTrajV2 (isAdjointPair_toEuclideanLin_transpose M) hV2,
    h10, h20, hexact⟩

end Witnesses

end Optimization
