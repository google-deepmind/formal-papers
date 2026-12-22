module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Complex Almost Contact Metric Manifolds

Smooth complex almost contact metric structures `(u, v, U, V, G, H, J, σ)` on Riemannian
manifolds (Blair, Ishihara–Konishi, Korkmaz): algebraic and horizontal-projection identities,
adapted quaternionic-type orthonormal frames in dimension `4m + 2`, Levi-Civita covariant
derivatives of `(U, V, G, H, J)`, exterior derivatives `du`, `dv`, `dσ`, complex contact metric
structures, Nijenhuis torsions `[G, G]` and `[H, H]`, Ishihara–Konishi and Korkmaz normality
tensors `S` and `T`, and a smooth flat witness on `EuclideanSpace ℝ (Fin 6)`.

## Main declarations
- `TauCeti.Manifold.wedgeForm`: Blair / Kobayashi–Nomizu wedge product of `1`-forms.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure`: smooth complex almost contact metric
  structure `(J, G, U)` with derived `V = -J U`, `H = G ∘ J`, `u`, `v`, and horizontal projection.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.exists_finrank_eq_four_mul_add_two`,
  `exists_adaptedOrthonormalBasis`: dimension `4m + 2` and adapted orthonormal frames.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.covDerivU`, `covDerivV`, `sigma`,
  `covDerivUForm`, `covDerivVForm`, `extDerivU`, `extDerivV`, `IsComplexContactMetric`:
  connection `1`-form `σ(w) = ⟪∇_w U, V⟫`, `du`, `dv`, and complex contact metric class.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.covDerivG`, `covDerivH`, `covDerivJ`,
  `extDerivSigma`, `two_mul_extDerivSigma_eq_deriv`: pointwise covariant derivatives of
  `(G, H, J)` and curvature-covariant formula for `dσ`.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.nijenhuisG`, `nijenhuisH`,
  `ishiharaKonishiS`, `ishiharaKonishiT`, `IsIshiharaKonishiNormal`, `IsKorkmazNormal`,
  `IsIshiharaKonishiNormal.toKorkmazNormal`: Nijenhuis torsions and normality classes.
- `TauCeti.Manifold.standardFlatComplexAlmostContactR6`,
  `not_isComplexContactMetric_standardFlatComplexAlmostContactR6`,
  `not_isKorkmazNormal_standardFlatComplexAlmostContactR6`: flat `ℝ⁶` witness.
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-! ### Wedge Product of `1`-Forms -/

/-- The Blair / Kobayashi–Nomizu wedge product `(α ∧ β)(w₁, w₂) = (1/2) (α w₁ * β w₂ - α w₂ * β w₁)`
of two real-valued `1`-forms on a type `V`. -/
@[expose] def wedgeForm {V : Type*} (α β : V → ℝ) (w₁ w₂ : V) : ℝ :=
  (1 / 2 : ℝ) * (α w₁ * β w₂ - α w₂ * β w₁)

theorem wedgeForm_def {V : Type*} (α β : V → ℝ) (w₁ w₂ : V) :
    wedgeForm α β w₁ w₂ = (1 / 2 : ℝ) * (α w₁ * β w₂ - α w₂ * β w₁) := rfl
theorem wedgeForm_antisymm {V : Type*} (α β : V → ℝ) (w₁ w₂ : V) :
    wedgeForm α β w₁ w₂ = -wedgeForm α β w₂ w₁ := by rw [wedgeForm_def, wedgeForm_def]; ring
@[simp, grind =] theorem wedgeForm_self {V : Type*} (α β : V → ℝ) (w : V) :
    wedgeForm α β w w = 0 := by rw [wedgeForm_def]; ring
theorem wedgeForm_swap_forms {V : Type*} (α β : V → ℝ) (w₁ w₂ : V) :
    wedgeForm α β w₁ w₂ = -wedgeForm β α w₁ w₂ := by rw [wedgeForm_def, wedgeForm_def]; ring

/-! ### Smooth Complex Almost Contact Metric Structures -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] (I : ModelWithCorners ℝ E H₀)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth complex almost contact metric structure `(J, G, U)` on a Riemannian manifold `M`,
inducing the dual vertical vector `V = -J U`, the second tensor `H = G ∘ J`, and the metric-dual
`1`-forms `u = ⟪·, U⟫` and `v = ⟪·, V⟫ = u ∘ J`. -/
structure ComplexAlmostContactMetricStructure where
  /-- The almost complex structure `J` at each point. -/
  J : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x
  /-- The first `(1, 1)`-tensor field `G` at each point. -/
  G : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x
  /-- The first unit vertical vector field `U`. -/
  U : ∀ x : M, TangentSpace I x
  /-- Smoothness of `J` acting on smooth vector fields. -/
  contMDiff_J_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ J x (X x))
  /-- Smoothness of `G` acting on smooth vector fields. -/
  contMDiff_G_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ G x (X x))
  /-- Smoothness of the unit vertical vector field `U`. -/
  contMDiff_U : CMDiff ∞ (T% U)
  /-- Almost complex identity `J² = -I`. -/
  J_sq : ∀ (x : M) (w : TangentSpace I x), J x (J x w) = -w
  /-- Hermitian metric compatibility `⟪J w₁, J w₂⟫ = ⟪w₁, w₂⟫`. -/
  inner_J_J : ∀ (x : M) (w₁ w₂ : TangentSpace I x), inner ℝ (J x w₁) (J x w₂) = inner ℝ w₁ w₂
  /-- Unit length `⟪U, U⟫ = 1`. -/
  inner_U_U : ∀ x : M, inner ℝ (U x) (U x) = 1
  /-- Defining relation `G² = -I + u ⊗ U + v ⊗ V` with `V = -J U`. -/
  G_sq : ∀ (x : M) (w : TangentSpace I x),
    G x (G x w) = -w + inner ℝ w (U x) • U x + inner ℝ w (-J x (U x)) • (-J x (U x))
  /-- Anticommutation `G ∘ J = -J ∘ G`. -/
  G_J : ∀ (x : M) (w : TangentSpace I x), G x (J x w) = -J x (G x w)
  /-- Annihilation `G U = 0`. -/
  G_U : ∀ x : M, G x (U x) = 0
  /-- Skew-symmetry `⟪w₁, G w₂⟫ = -⟪G w₁, w₂⟫`. -/
  inner_G_right : ∀ (x : M) (w₁ w₂ : TangentSpace I x),
    inner ℝ w₁ (G x w₂) = -inner ℝ (G x w₁) w₂

end Definition

namespace ComplexAlmostContactMetricStructure

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Two complex almost contact metric structures with identical `(J, G, U)` are equal. -/
@[ext]
theorem ext {S₁ S₂ : ComplexAlmostContactMetricStructure I M}
    (hJ : ∀ x w, S₁.J x w = S₂.J x w) (hG : ∀ x w, S₁.G x w = S₂.G x w)
    (hU : ∀ x, S₁.U x = S₂.U x) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext fun x ↦ LinearMap.ext (hJ x), funext fun x ↦ LinearMap.ext (hG x), funext hU⟩

attribute [simp, grind =] J_sq G_U

variable (S : ComplexAlmostContactMetricStructure I M)

/-- The second vertical unit vector field `V = -J U`. -/
@[expose] def V (x : M) : TangentSpace I x := -S.J x (S.U x)
theorem V_def (x : M) : S.V x = -S.J x (S.U x) := rfl
/-- Smoothness of the second vertical vector field `V = -J U`. -/
theorem contMDiff_V : CMDiff ∞ (T% S.V) := (S.contMDiff_J_apply S.contMDiff_U).neg_section

/-- The second `(1, 1)`-tensor field `H = G ∘ J`. -/
@[expose] def H (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.G x).comp (S.J x)
theorem H_def (x : M) : S.H x = (S.G x).comp (S.J x) := rfl
theorem H_apply (x : M) (w : TangentSpace I x) : S.H x w = S.G x (S.J x w) := rfl
/-- Smoothness of `H` acting on smooth vector fields. -/
theorem contMDiff_H_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.H x (X x)) := S.contMDiff_G_apply (S.contMDiff_J_apply hX)

/-- The first vertical `1`-form `u(w) = ⟪w, U⟫`. -/
@[expose] def u (x : M) : Module.Dual ℝ (TangentSpace I x) where
  toFun w := inner ℝ w (S.U x)
  map_add' _ _ := inner_add_left _ _ _
  map_smul' _ _ := by simp [inner_smul_left]

/-- The second vertical `1`-form `v(w) = ⟪w, V⟫`. -/
@[expose] def v (x : M) : Module.Dual ℝ (TangentSpace I x) where
  toFun w := inner ℝ w (S.V x)
  map_add' _ _ := inner_add_left _ _ _
  map_smul' _ _ := by simp [inner_smul_left]

theorem u_def (x : M) (w : TangentSpace I x) : S.u x w = inner ℝ w (S.U x) := rfl
theorem v_def (x : M) (w : TangentSpace I x) : S.v x w = inner ℝ w (S.V x) := rfl

section PointwiseOps
variable (x : M) (w w₁ w₂ : TangentSpace I x)

@[simp, grind =] theorem inner_U_right : inner ℝ w (S.U x) = S.u x w := rfl
@[simp, grind =] theorem inner_U_left : inner ℝ (S.U x) w = S.u x w := by
  rw [real_inner_comm, S.inner_U_right]
@[simp, grind =] theorem inner_V_right : inner ℝ w (S.V x) = S.v x w := rfl
@[simp, grind =] theorem inner_V_left : inner ℝ (S.V x) w = S.v x w := by
  rw [real_inner_comm, S.inner_V_right]

/-- Skew-symmetry of `J` in the right slot: `⟪w₁, J w₂⟫ = -⟪J w₁, w₂⟫`. -/
theorem inner_J_right : inner ℝ w₁ (S.J x w₂) = -inner ℝ (S.J x w₁) w₂ := by
  have h := S.inner_J_J x w₁ (S.J x w₂); rw [S.J_sq, inner_neg_right] at h; linarith
/-- Skew-symmetry of `J` in the left slot: `⟪J w₁, w₂⟫ = -⟪w₁, J w₂⟫`. -/
theorem inner_J_left : inner ℝ (S.J x w₁) w₂ = -inner ℝ w₁ (S.J x w₂) := by
  rw [S.inner_J_right, neg_neg]
@[simp, grind =] theorem inner_J_self : inner ℝ (S.J x w) w = 0 := by
  have h := S.inner_J_left x w w; rw [real_inner_comm] at h ⊢; linarith

/-- The identity `v = u ∘ J`. -/
theorem v_eq_u_comp_J : S.v x w = S.u x (S.J x w) := by
  rw [v_def, V_def, inner_neg_right, S.inner_J_right, neg_neg, u_def]
@[simp, grind =] theorem u_J : S.u x (S.J x w) = S.v x w := (S.v_eq_u_comp_J x w).symm
@[simp, grind =] theorem v_J : S.v x (S.J x w) = -S.u x w := by
  rw [S.v_eq_u_comp_J, S.J_sq, map_neg]
@[simp, grind =] theorem J_U : S.J x (S.U x) = -S.V x := by rw [V_def, neg_neg]
@[simp, grind =] theorem J_V : S.J x (S.V x) = S.U x := by rw [V_def, map_neg, S.J_sq, neg_neg]

theorem inner_U_V : inner ℝ (S.U x) (S.V x) = 0 := by
  rw [V_def, inner_neg_right, real_inner_comm, S.inner_J_self, neg_zero]
theorem inner_V_V : inner ℝ (S.V x) (S.V x) = 1 := by
  rw [V_def, inner_neg_left, inner_neg_right, neg_neg, S.inner_J_J, S.inner_U_U]
@[simp, grind =] theorem norm_U : ‖S.U x‖ = 1 := by
  have h : ‖S.U x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, S.inner_U_U]
  nlinarith [norm_nonneg (S.U x)]
@[simp, grind =] theorem norm_V : ‖S.V x‖ = 1 := by
  have h : ‖S.V x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, S.inner_V_V]
  nlinarith [norm_nonneg (S.V x)]
@[simp, grind =] theorem u_U : S.u x (S.U x) = 1 := S.inner_U_U x
@[simp, grind =] theorem u_V : S.u x (S.V x) = 0 := by rw [u_def, real_inner_comm, S.inner_U_V]
@[simp, grind =] theorem v_U : S.v x (S.U x) = 0 := by rw [v_def, S.inner_U_V]
@[simp, grind =] theorem v_V : S.v x (S.V x) = 1 := S.inner_V_V x
@[simp, grind =] theorem G_J_eq_H : S.G x (S.J x w) = S.H x w := rfl
@[simp, grind =] theorem J_G : S.J x (S.G x w) = -S.H x w := by rw [H_apply, S.G_J, neg_neg]
@[simp, grind =] theorem J_H : S.J x (S.H x w) = S.G x w := by
  rw [H_apply, S.G_J, map_neg, S.J_sq, neg_neg]
@[simp, grind =] theorem H_J : S.H x (S.J x w) = -S.G x w := by rw [H_apply, S.J_sq, map_neg]
@[simp, grind =] theorem G_V : S.G x (S.V x) = 0 := by
  rw [V_def, map_neg, S.G_J, S.G_U, map_zero, neg_zero, neg_zero]
@[simp, grind =] theorem H_U : S.H x (S.U x) = 0 := by rw [H_apply, S.J_U, map_neg, S.G_V, neg_zero]
@[simp, grind =] theorem H_V : S.H x (S.V x) = 0 := by rw [H_apply, S.J_V, S.G_U]

/-- Squared relation `G (G w) = -w + u w • U + v w • V`. -/
theorem G_apply_G : S.G x (S.G x w) = -w + S.u x w • S.U x + S.v x w • S.V x := S.G_sq x w
/-- Squared relation `H (H w) = -w + u w • U + v w • V`. -/
theorem H_sq : S.H x (S.H x w) = -w + S.u x w • S.U x + S.v x w • S.V x := by
  rw [H_apply, S.J_H, S.G_apply_G]
/-- Composition `H (G w) = J w + u w • V - v w • U`. -/
theorem H_G : S.H x (S.G x w) = S.J x w + S.u x w • S.V x - S.v x w • S.U x := by
  rw [H_apply, S.J_G, map_neg, H_apply, S.G_apply_G, S.u_J, S.v_J]; module
/-- Composition `G (H w) = -(J w + u w • V - v w • U)`. -/
theorem G_H : S.G x (S.H x w) = -(S.J x w + S.u x w • S.V x - S.v x w • S.U x) := by
  rw [H_apply, S.G_apply_G, S.u_J, S.v_J]; module
/-- Anticommutation `G (H w) = -H (G w)`. -/
theorem G_H_eq_neg_H_G : S.G x (S.H x w) = -S.H x (S.G x w) := by rw [S.G_H, S.H_G]

theorem inner_G_left : inner ℝ (S.G x w₁) w₂ = -inner ℝ w₁ (S.G x w₂) := by
  rw [S.inner_G_right, neg_neg]
@[simp, grind =] theorem inner_G_self : inner ℝ (S.G x w) w = 0 := by
  have h := S.inner_G_left x w w; rw [real_inner_comm] at h ⊢; linarith
theorem inner_H_left : inner ℝ (S.H x w₁) w₂ = -inner ℝ w₁ (S.H x w₂) := by
  rw [H_apply, S.inner_G_left, S.inner_J_left, S.J_G, inner_neg_right, neg_neg]
theorem inner_H_right : inner ℝ w₁ (S.H x w₂) = -inner ℝ (S.H x w₁) w₂ := by
  rw [S.inner_H_left, neg_neg]
@[simp, grind =] theorem inner_H_self : inner ℝ (S.H x w) w = 0 := by
  have h := S.inner_H_left x w w; rw [real_inner_comm] at h ⊢; linarith
@[simp, grind =] theorem u_G : S.u x (S.G x w) = 0 := by
  rw [u_def, S.inner_G_left, S.G_U, inner_zero_right, neg_zero]
@[simp, grind =] theorem v_G : S.v x (S.G x w) = 0 := by
  rw [v_def, S.inner_G_left, S.G_V, inner_zero_right, neg_zero]
@[simp, grind =] theorem u_H : S.u x (S.H x w) = 0 := by
  rw [u_def, S.inner_H_left, S.H_U, inner_zero_right, neg_zero]
@[simp, grind =] theorem v_H : S.v x (S.H x w) = 0 := by
  rw [v_def, S.inner_H_left, S.H_V, inner_zero_right, neg_zero]

/-- Metric compatibility of `G`: `⟪G w₁, G w₂⟫ = ⟪w₁, w₂⟫ - u w₁ * u w₂ - v w₁ * v w₂`. -/
theorem inner_G_G :
    inner ℝ (S.G x w₁) (S.G x w₂) = inner ℝ w₁ w₂ - S.u x w₁ * S.u x w₂ - S.v x w₁ * S.v x w₂ := by
  rw [S.inner_G_left, S.G_apply_G, inner_add_right, inner_add_right, inner_neg_right,
    inner_smul_right, inner_smul_right, S.inner_U_right, S.inner_V_right]; ring

/-- Metric compatibility of `H`: `⟪H w₁, H w₂⟫ = ⟪w₁, w₂⟫ - u w₁ * u w₂ - v w₁ * v w₂`. -/
theorem inner_H_H :
    inner ℝ (S.H x w₁) (S.H x w₂) = inner ℝ w₁ w₂ - S.u x w₁ * S.u x w₂ - S.v x w₁ * S.v x w₂ := by
  rw [S.inner_H_left, S.H_sq, inner_add_right, inner_add_right, inner_neg_right,
    inner_smul_right, inner_smul_right, S.inner_U_right, S.inner_V_right]; ring

/-- Mixed inner product `⟪G w₁, H w₂⟫ = ⟪w₁, J w₂⟫ + v w₁ * u w₂ - u w₁ * v w₂`. -/
theorem inner_G_H :
    inner ℝ (S.G x w₁) (S.H x w₂) =
      inner ℝ w₁ (S.J x w₂) + S.v x w₁ * S.u x w₂ - S.u x w₁ * S.v x w₂ := by
  rw [S.inner_G_left, S.G_H, inner_neg_right, neg_neg, inner_sub_right, inner_add_right,
    inner_smul_right, inner_smul_right, S.inner_V_right, S.inner_U_right]; ring

end PointwiseOps

/-- Smoothness of `x ↦ u_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_u_apply [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.u x (X x)) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX S.contMDiff_U

/-- Smoothness of `x ↦ v_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_v_apply [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.v x (X x)) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX S.contMDiff_V

/-! ### Horizontal Projection and Distribution -/

/-- Orthogonal projection onto the horizontal distribution `ℋ = ker u ∩ ker v`. -/
@[expose] def horizProj (x : M) (w : TangentSpace I x) : TangentSpace I x :=
  w - S.u x w • S.U x - S.v x w • S.V x
theorem horizProj_def (x : M) (w : TangentSpace I x) :
    S.horizProj x w = w - S.u x w • S.U x - S.v x w • S.V x := rfl

/-- The horizontal projection as a linear endomorphism of `T_x M`. -/
@[expose] def horizProjLinear (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun := S.horizProj x
  map_add' _ _ := by simp only [horizProj_def, map_add, add_smul]; module
  map_smul' _ _ := by simp only [horizProj_def, map_smul, smul_eq_mul, RingHom.id_apply]; module

/-- Predicate stating that a tangent vector `w` lies in the horizontal distribution `ℋ`. -/
@[expose] def IsHorizontal (x : M) (w : TangentSpace I x) : Prop := S.u x w = 0 ∧ S.v x w = 0
/-- The horizontal subspace `ℋ_x = ker u_x ∩ ker v_x ⊆ T_x M`. -/
@[expose] def horizSubmodule (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (S.u x) ⊓ LinearMap.ker (S.v x)
/-- The vertical subspace `𝒱_x = span ℝ {U_x, V_x} ⊆ T_x M`. -/
@[expose] def vertSubmodule (x : M) : Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ ({S.U x, S.V x} : Set (TangentSpace I x))

section HorizontalOps
variable (x : M) (w w₁ w₂ : TangentSpace I x)

@[simp, grind =] theorem horizProjLinear_apply : S.horizProjLinear x w = S.horizProj x w := rfl
@[simp, grind =] theorem isHorizontal_iff :
    S.IsHorizontal x w ↔ S.u x w = 0 ∧ S.v x w = 0 := Iff.rfl
@[simp, grind =] theorem mem_horizSubmodule_iff : w ∈ S.horizSubmodule x ↔ S.IsHorizontal x w :=
  Iff.rfl
theorem vertSubmodule_def :
    S.vertSubmodule x = Submodule.span ℝ ({S.U x, S.V x} : Set (TangentSpace I x)) := rfl

/-- Orthogonal decomposition `w = horizProj w + u(w) U + v(w) V`. -/
theorem eq_horizProj_add_vert : w = S.horizProj x w + S.u x w • S.U x + S.v x w • S.V x := by
  rw [horizProj_def]; module
theorem horizProj_eq_neg_G_G : S.horizProj x w = -S.G x (S.G x w) := by
  rw [horizProj_def, S.G_apply_G]; module
theorem horizProj_eq_neg_H_H : S.horizProj x w = -S.H x (S.H x w) := by
  rw [horizProj_def, S.H_sq]; module
@[simp, grind =] theorem u_horizProj : S.u x (S.horizProj x w) = 0 := by rw [horizProj_def]; simp
@[simp, grind =] theorem v_horizProj : S.v x (S.horizProj x w) = 0 := by rw [horizProj_def]; simp
theorem isHorizontal_horizProj : S.IsHorizontal x (S.horizProj x w) :=
  ⟨S.u_horizProj x w, S.v_horizProj x w⟩
theorem horizProj_of_isHorizontal {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    S.horizProj x w = w := by rw [horizProj_def, hw.1, hw.2]; simp
@[simp, grind =] theorem horizProj_idem : S.horizProj x (S.horizProj x w) = S.horizProj x w :=
  S.horizProj_of_isHorizontal x (S.isHorizontal_horizProj x w)
@[simp, grind =] theorem horizProj_U : S.horizProj x (S.U x) = 0 := by rw [horizProj_def]; simp
@[simp, grind =] theorem horizProj_V : S.horizProj x (S.V x) = 0 := by rw [horizProj_def]; simp
@[simp, grind =] theorem horizProj_G : S.horizProj x (S.G x w) = S.G x w := by
  rw [horizProj_def]; simp
@[simp, grind =] theorem horizProj_H : S.horizProj x (S.H x w) = S.H x w := by
  rw [horizProj_def]; simp
@[simp, grind =] theorem G_horizProj : S.G x (S.horizProj x w) = S.G x w := by
  rw [horizProj_def]; simp
@[simp, grind =] theorem H_horizProj : S.H x (S.horizProj x w) = S.H x w := by
  rw [horizProj_def]; simp
theorem J_horizProj : S.J x (S.horizProj x w) = S.horizProj x (S.J x w) := by
  rw [horizProj_def, horizProj_def, map_sub, map_sub, map_smul, map_smul, S.J_U, S.J_V, S.u_J,
    S.v_J]; module
theorem inner_horizProj_left :
    inner ℝ (S.horizProj x w₁) w₂ =
      inner ℝ w₁ w₂ - S.u x w₁ * S.u x w₂ - S.v x w₁ * S.v x w₂ := by
  rw [horizProj_def, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
    S.inner_U_left, S.inner_V_left]; simp
theorem inner_horizProj_right :
    inner ℝ w₁ (S.horizProj x w₂) =
      inner ℝ w₁ w₂ - S.u x w₁ * S.u x w₂ - S.v x w₁ * S.v x w₂ := by
  rw [real_inner_comm, S.inner_horizProj_left, real_inner_comm]; ring
theorem isHorizontal_G : S.IsHorizontal x (S.G x w) := ⟨S.u_G x w, S.v_G x w⟩
theorem isHorizontal_H : S.IsHorizontal x (S.H x w) := ⟨S.u_H x w, S.v_H x w⟩
theorem isHorizontal_J_iff : S.IsHorizontal x (S.J x w) ↔ S.IsHorizontal x w := by
  simp only [isHorizontal_iff, S.u_J, S.v_J, neg_eq_zero, and_comm]
theorem H_G_of_isHorizontal {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    S.H x (S.G x w) = S.J x w := by rw [S.H_G, hw.1, hw.2]; simp
theorem G_H_of_isHorizontal {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    S.G x (S.H x w) = -S.J x w := by rw [S.G_H, hw.1, hw.2]; simp
theorem G_sq_of_isHorizontal {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    S.G x (S.G x w) = -w := by rw [S.G_apply_G, hw.1, hw.2]; simp
theorem H_sq_of_isHorizontal {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    S.H x (S.H x w) = -w := by rw [S.H_sq, hw.1, hw.2]; simp

end HorizontalOps

private theorem orthonormal_quad (x : M) {e₀ : TangentSpace I x}
    (he₀ : S.IsHorizontal x e₀) (hnorm : ‖e₀‖ = 1) :
    Orthonormal ℝ (![e₀, S.G x e₀, S.H x e₀, S.J x e₀] : Fin 4 → TangentSpace I x) := by
  have h00 : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hnorm_of : ∀ v : TangentSpace I x, inner ℝ v v = 1 → ‖v‖ = 1 := fun v hv ↦ by
    have h : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hv]
    nlinarith [norm_nonneg v]
  have h11 : ‖S.G x e₀‖ = 1 := hnorm_of _ (by rw [S.inner_G_G, he₀.1, he₀.2, h00]; ring)
  have h22 : ‖S.H x e₀‖ = 1 := hnorm_of _ (by rw [S.inner_H_H, he₀.1, he₀.2, h00]; ring)
  have h33 : ‖S.J x e₀‖ = 1 := hnorm_of _ (by rw [S.inner_J_J, h00])
  have h0G : inner ℝ e₀ (S.G x e₀) = 0 := by rw [S.inner_G_right, S.inner_G_self, neg_zero]
  have h0H : inner ℝ e₀ (S.H x e₀) = 0 := by rw [S.inner_H_right, S.inner_H_self, neg_zero]
  have h0J : inner ℝ e₀ (S.J x e₀) = 0 := by rw [S.inner_J_right, S.inner_J_self, neg_zero]
  have hGJ : inner ℝ (S.G x e₀) (S.J x e₀) = 0 := by
    rw [S.inner_G_left, S.G_J_eq_H, h0H, neg_zero]
  have hHJ : inner ℝ (S.H x e₀) (S.J x e₀) = 0 := by
    rw [S.inner_H_left, S.H_J, inner_neg_right, h0G, neg_zero, neg_zero]
  have hGH : inner ℝ (S.G x e₀) (S.H x e₀) = 0 := by rw [S.inner_G_H, he₀.1, he₀.2, h0J]; ring
  have hHG : inner ℝ (S.H x e₀) (S.G x e₀) = 0 := by rw [real_inner_comm, hGH]
  have hJG : inner ℝ (S.J x e₀) (S.G x e₀) = 0 := by rw [real_inner_comm, hGJ]
  have hJH : inner ℝ (S.J x e₀) (S.H x e₀) = 0 := by rw [real_inner_comm, hHJ]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hnorm, h11, h22, h33, h0G, h0H, h0J, hGJ, hHJ, hGH, hHG, hJG, hJH]

end Pointwise

/-! ### Adapted Orthonormal Frames in Dimension `4m + 2` -/

section AdaptedFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (S : ComplexAlmostContactMetricStructure I M)

private theorem exists_horiz_adapted_orthonormal (x : M) (n : ℕ) :
    ∀ W : Submodule ℝ (TangentSpace I x), W ≤ S.horizSubmodule x →
      (∀ w ∈ W, S.G x w ∈ W) → (∀ w ∈ W, S.J x w ∈ W) → Module.finrank ℝ W = n →
      ∃ (m : ℕ) (e : Fin m → TangentSpace I x), n = 4 * m ∧ (∀ i, e i ∈ W) ∧
        Orthonormal ℝ (fun p : Fin m × Fin 4 ↦
          ![e p.1, S.G x (e p.1), S.H x (e p.1), S.J x (e p.1)] p.2) ∧
        Submodule.span ℝ (Set.range (fun p : Fin m × Fin 4 ↦
          ![e p.1, S.G x (e p.1), S.H x (e p.1), S.J x (e p.1)] p.2)) = W := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W hWh hWG hWJ hdim
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, Fin.elim0, rfl, fun i ↦ i.elim0,
        orthonormal_iff_ite.mpr fun ⟨i, _⟩ ↦ i.elim0, ?_⟩
      rw [Submodule.finrank_eq_zero.mp hdim, eq_bot_iff]
      exact Submodule.span_le.mpr (by rintro _ ⟨⟨i, _⟩, _⟩; exact i.elim0)
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : W)
      let e₀ : TangentSpace I x := ‖w‖⁻¹ • w
      have he₀W : e₀ ∈ W := W.smul_mem _ hw
      have he₀H : S.IsHorizontal x e₀ := hWh he₀W
      let q : Fin 4 → TangentSpace I x := ![e₀, S.G x e₀, S.H x e₀, S.J x e₀]
      have hq_orth : Orthonormal ℝ q :=
        S.orthonormal_quad x he₀H (norm_smul_inv_norm fun h ↦ hw0 (Subtype.ext h))
      have hqW : ∀ k : Fin 4, q k ∈ W := fun k ↦ by
        fin_cases k
        · exact he₀W
        · exact hWG e₀ he₀W
        · exact hWG _ (hWJ e₀ he₀W)
        · exact hWJ e₀ he₀W
      let Q : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ (Set.range q)
      have hQW : Q ≤ W := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hqW k)
      have hQG : ∀ z ∈ Q, S.G x z ∈ Q := fun z hz ↦
        Submodule.span_induction (by
          rintro _ ⟨k, rfl⟩; fin_cases k
          · exact Submodule.subset_span ⟨1, rfl⟩
          · change S.G x (S.G x e₀) ∈ Q; rw [S.G_sq_of_isHorizontal x he₀H]
            exact Q.neg_mem (Submodule.subset_span ⟨0, rfl⟩)
          · change S.G x (S.H x e₀) ∈ Q; rw [S.G_H_of_isHorizontal x he₀H]
            exact Q.neg_mem (Submodule.subset_span ⟨3, rfl⟩)
          · exact Submodule.subset_span ⟨2, rfl⟩)
          (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Q.add_mem ha hb)
          (fun c _ _ ha ↦ by rw [map_smul]; exact Q.smul_mem c ha) hz
      have hQJ : ∀ z ∈ Q, S.J x z ∈ Q := fun z hz ↦
        Submodule.span_induction (by
          rintro _ ⟨k, rfl⟩; fin_cases k
          · exact Submodule.subset_span ⟨3, rfl⟩
          · change S.J x (S.G x e₀) ∈ Q; rw [S.J_G]
            exact Q.neg_mem (Submodule.subset_span ⟨2, rfl⟩)
          · change S.J x (S.H x e₀) ∈ Q; rw [S.J_H]; exact Submodule.subset_span ⟨1, rfl⟩
          · change S.J x (S.J x e₀) ∈ Q; rw [S.J_sq]
            exact Q.neg_mem (Submodule.subset_span ⟨0, rfl⟩))
          (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Q.add_mem ha hb)
          (fun c _ _ ha ↦ by rw [map_smul]; exact Q.smul_mem c ha) hz
      let W' : Submodule ℝ (TangentSpace I x) := W ⊓ Qᗮ
      have hW'G : ∀ z ∈ W', S.G x z ∈ W' := fun z ⟨hzW, hzQ⟩ ↦
        ⟨hWG z hzW, (Submodule.mem_orthogonal Q _).mpr fun y hy ↦ by
          rw [S.inner_G_right, (Submodule.mem_orthogonal Q z).mp hzQ _ (hQG y hy), neg_zero]⟩
      have hW'J : ∀ z ∈ W', S.J x z ∈ W' := fun z ⟨hzW, hzQ⟩ ↦
        ⟨hWJ z hzW, (Submodule.mem_orthogonal Q _).mpr fun y hy ↦ by
          rw [S.inner_J_right, (Submodule.mem_orthogonal Q z).mp hzQ _ (hQJ y hy), neg_zero]⟩
      have hQ_dim : Module.finrank ℝ Q = 4 := by
        rw [finrank_span_eq_card hq_orth.linearIndependent, Fintype.card_fin]
      have hsup : Q ⊔ W' = W := le_antisymm (sup_le hQW inf_le_left) fun z hz ↦ by
        have hpQ : Q.starProjection z ∈ Q := Submodule.starProjection_apply_mem Q z
        have hsum : z = Q.starProjection z + (z - Q.starProjection z) := by abel
        rw [hsum]
        exact Submodule.add_mem_sup hpQ
          ⟨W.sub_mem hz (hQW hpQ), Submodule.sub_starProjection_mem_orthogonal z⟩
      have hinf : Q ⊓ W' = ⊥ := eq_bot_iff.mpr fun z ⟨hzQ, _, hzQ'⟩ ↦
        inner_self_eq_zero.mp ((Submodule.mem_orthogonal Q z).mp hzQ' z hzQ)
      have hdim_split : Module.finrank ℝ W = Module.finrank ℝ Q + Module.finrank ℝ W' := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Q W'
        rw [hsup, hinf, finrank_bot, add_zero] at h; exact h
      obtain ⟨m', e', hm', he'W', hf'_orth, hf'_span⟩ :=
        ih (Module.finrank ℝ W') (by omega) W' (inf_le_left.trans hWh) hW'G hW'J rfl
      let e : Fin (m' + 1) → TangentSpace I x := Fin.cons e₀ e'
      let f : Fin (m' + 1) × Fin 4 → TangentSpace I x :=
        fun p ↦ ![e p.1, S.G x (e p.1), S.H x (e p.1), S.J x (e p.1)] p.2
      have hf0 : ∀ k : Fin 4, f (0, k) = q k := fun k ↦ by fin_cases k <;> simp [f, q, e]
      have hfS : ∀ (i : Fin m') (k : Fin 4), f (i.succ, k) =
          ![e' i, S.G x (e' i), S.H x (e' i), S.J x (e' i)] k := fun i k ↦ by
        fin_cases k <;> simp [f, e]
      have hfS_mem : ∀ (i : Fin m') (k : Fin 4), f (i.succ, k) ∈ W' := fun i k ↦ by
        rw [hfS i k]; fin_cases k
        · exact he'W' i
        · exact hW'G _ (he'W' i)
        · exact hW'G _ (hW'J _ (he'W' i))
        · exact hW'J _ (he'W' i)
      refine ⟨m' + 1, e, by omega, fun i ↦ Fin.cases he₀W (fun j ↦ (he'W' j).1) i, ?_, ?_⟩
      · change Orthonormal ℝ f; rw [orthonormal_iff_ite]; intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
        · rw [hf0, hf0]; simpa using (orthonormal_iff_ite.mp hq_orth) k₁ k₂
        · rw [hf0]; have h0 := (Submodule.mem_orthogonal Q _).mp (hfS_mem j₂ k₂).2 (q k₁)
            (Submodule.subset_span ⟨k₁, rfl⟩)
          simp [h0, (Fin.succ_ne_zero j₂).symm]
        · rw [hf0]; have h0 : inner ℝ (f (j₁.succ, k₁)) (q k₂) = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal Q _).mp (hfS_mem j₁ k₁).2 (q k₂)
              (Submodule.subset_span ⟨k₂, rfl⟩)
          simp [h0, Fin.succ_ne_zero j₁]
        · rw [hfS, hfS]
          simpa [Prod.mk.injEq, Fin.succ_inj] using
            (orthonormal_iff_ite.mp hf'_orth) (j₁, k₁) (j₂, k₂)
      · change Submodule.span ℝ (Set.range f) = W
        refine le_antisymm (Submodule.span_le.mpr ?_) (hsup ▸ sup_le ?_ ?_)
        · rintro _ ⟨⟨i, k⟩, rfl⟩
          exact Fin.cases (by rw [hf0]; exact hqW k) (fun j ↦ (hfS_mem j k).1) i
        · exact Submodule.span_le.mpr
            (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨(0, k), hf0 k⟩)
        · rw [← hf'_span]; exact Submodule.span_le.mpr
            (by rintro _ ⟨⟨j, k⟩, rfl⟩; exact Submodule.subset_span ⟨(j.succ, k), hfS j k⟩)

/-- The horizontal distribution has codimension `2`: `finrank ℋ_x + 2 = finrank E`. -/
theorem finrank_horizSubmodule_add_two (x : M) :
    Module.finrank ℝ (S.horizSubmodule x) + 2 = Module.finrank ℝ E := by
  let v : Fin 2 → TangentSpace I x := ![S.U x, S.V x]
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v]
  have hv_span : Submodule.span ℝ (Set.range v) = S.vertSubmodule x := by
    rw [vertSubmodule_def]; congr 1; ext w
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, v]
    tauto
  have hVdim : Module.finrank ℝ (S.vertSubmodule x) = 2 := by
    rw [← hv_span, finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hHorth : S.horizSubmodule x = (S.vertSubmodule x)ᗮ := by
    ext w
    rw [mem_horizSubmodule_iff, isHorizontal_iff, vertSubmodule_def, Submodule.mem_orthogonal]
    exact ⟨fun ⟨hu, hv⟩ z hz ↦
      Submodule.span_induction (by rintro y (rfl | rfl) <;> simp [hu, hv])
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz,
      fun h ↦ ⟨by rw [← S.inner_U_left]; exact h _ (Submodule.subset_span (by simp)),
        by rw [← S.inner_V_left]; exact h _ (Submodule.subset_span (by simp))⟩⟩
  have h := Submodule.finrank_add_finrank_orthogonal (S.vertSubmodule x)
  rw [← hHorth, hVdim] at h
  have hT : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl; omega

include S in
/-- Every complex almost contact metric manifold has dimension of the form `4m + 2`. -/
theorem exists_finrank_eq_four_mul_add_two (x : M) :
    ∃ m : ℕ, Module.finrank ℝ E = 4 * m + 2 := by
  obtain ⟨m, -, hm, -, -, -⟩ := S.exists_horiz_adapted_orthonormal x
    (Module.finrank ℝ (S.horizSubmodule x)) (S.horizSubmodule x) le_rfl
    (fun w _ ↦ S.isHorizontal_G x w) (fun w hw ↦ (S.isHorizontal_J_iff x w).mpr hw) rfl
  exact ⟨m, by have := S.finrank_horizSubmodule_add_two x; omega⟩

/-- Existence of an adapted orthonormal basis `(e_i, G e_i, H e_i, J e_i, U, V)` at every point
of a `(4m + 2)`-dimensional complex almost contact metric manifold. -/
theorem exists_adaptedOrthonormalBasis {m : ℕ}
    (hdim : Module.finrank ℝ E = 4 * m + 2) (x : M) :
    ∃ (e : Fin m → TangentSpace I x)
      (b : OrthonormalBasis (Fin m × Fin 4 ⊕ Fin 2) ℝ (TangentSpace I x)),
      (∀ i, S.IsHorizontal x (e i)) ∧
      (∀ i, b (Sum.inl (i, 0)) = e i) ∧ (∀ i, b (Sum.inl (i, 1)) = S.G x (e i)) ∧
      (∀ i, b (Sum.inl (i, 2)) = S.H x (e i)) ∧ (∀ i, b (Sum.inl (i, 3)) = S.J x (e i)) ∧
      b (Sum.inr 0) = S.U x ∧ b (Sum.inr 1) = S.V x := by
  have hHdim : Module.finrank ℝ (S.horizSubmodule x) = 4 * m := by
    have := S.finrank_horizSubmodule_add_two x; omega
  obtain ⟨m', e', hm', he'H, hf_orth, -⟩ := S.exists_horiz_adapted_orthonormal x
    (4 * m) (S.horizSubmodule x) le_rfl
    (fun w _ ↦ S.isHorizontal_G x w) (fun w hw ↦ (S.isHorizontal_J_iff x w).mpr hw) hHdim
  have hmm : m' = m := by omega
  subst hmm
  let fam : Fin m' × Fin 4 ⊕ Fin 2 → TangentSpace I x
    | Sum.inl (i, k) => ![e' i, S.G x (e' i), S.H x (e' i), S.J x (e' i)] k
    | Sum.inr k => ![S.U x, S.V x] k
  have hfam_horiz : ∀ (i : Fin m') (k : Fin 4), S.IsHorizontal x (fam (Sum.inl (i, k))) := by
    intro i k; fin_cases k
    · exact he'H i
    · exact S.isHorizontal_G x (e' i)
    · exact S.isHorizontal_H x (e' i)
    · exact (S.isHorizontal_J_iff x (e' i)).mpr (he'H i)
  have horth : Orthonormal ℝ fam := orthonormal_iff_ite.mpr <| fun a b ↦ by
    rcases a with ⟨i₁, k₁⟩ | j₁ <;> rcases b with ⟨i₂, k₂⟩ | j₂
    · simpa [fam] using (orthonormal_iff_ite.mp hf_orth) (i₁, k₁) (i₂, k₂)
    · have hh := hfam_horiz i₁ k₁; fin_cases j₂ <;> simp [fam, hh.1, hh.2]
    · have hh := hfam_horiz i₂ k₂; fin_cases j₁ <;> simp [fam, hh.1, hh.2]
    · fin_cases j₁ <;> fin_cases j₂ <;> simp [fam]
  have hfin : Module.finrank ℝ (TangentSpace I x) = 4 * m' + 2 := hdim
  let bas := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
    (by simp [hfin]; ring)
  have hbas : (bas : Fin m' × Fin 4 ⊕ Fin 2 → TangentSpace I x) = fam := by ext idx; simp [bas]
  refine ⟨e', bas.toOrthonormalBasis (hbas.symm ▸ horth), he'H, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hbas, fam]

end AdaptedFrame

/-! ### Levi-Civita Operators, Connection Form `σ`, and Complex Contact Metric Condition -/

section ConnectionBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem leviCivita_torsion_free {X Y : Π y : M, TangentSpace I y} {y : M}
    (hX : MDiffAt (T% X) y) (hY : MDiffAt (T% Y) y) :
    leviCivitaConnection I M Y y (X y) - leviCivitaConnection I M X y (Y y) =
      mlieBracket I X Y y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hX hY

private def covDerivEndoAux (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (w : TangentSpace I x) (Y : Π z : M, TangentSpace I z) : TangentSpace I x :=
  leviCivitaConnection I M (fun z ↦ A z (Y z)) x w - A x (leviCivitaConnection I M Y x w)

private theorem covDerivEndoAux_add (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    (x : M) (w : TangentSpace I x) {Y Z : Π z : M, TangentSpace I z}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    covDerivEndoAux A x w (Y + Z) = covDerivEndoAux A x w Y + covDerivEndoAux A x w Z := by
  have hsum : (fun z ↦ A z ((Y + Z) z)) = (fun z ↦ A z (Y z)) + fun z ↦ A z (Z z) :=
    funext fun z ↦ map_add (A z) (Y z) (Z z)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivEndoAux, hsum,
    hcov.add ((hA hY).contMDiffAt.mdifferentiableAt (by simp))
      ((hA hZ).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    hcov.add (hY.contMDiffAt.mdifferentiableAt (by simp))
      (hZ.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply, add_apply, map_add, covDerivEndoAux, covDerivEndoAux]; abel

private theorem covDerivEndoAux_smul (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    (x : M) (w : TangentSpace I x) {f : M → ℝ} {Y : Π z : M, TangentSpace I z}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hY : CMDiff ∞ (T% Y)) :
    covDerivEndoAux A x w (f • Y) = f x • covDerivEndoAux A x w Y := by
  have hsmul : (fun z ↦ A z ((f • Y) z)) = f • fun z ↦ A z (Y z) :=
    funext fun z ↦ map_smul (A z) (f z) (Y z)
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivEndoAux, hsmul,
    hcov.leibniz ((hA hY).contMDiffAt.mdifferentiableAt (by simp)) hfd (Set.mem_univ x),
    hcov.leibniz (hY.contMDiffAt.mdifferentiableAt (by simp)) hfd (Set.mem_univ x),
    add_apply, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, map_smul, covDerivEndoAux, smul_sub]; abel

private theorem inner_covDeriv_eq_deriv {Z Y : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z))
    (hY : CMDiff ∞ (T% Y)) (X : Π x : M, TangentSpace I x) (x : M) :
    inner ℝ (Y x) (leviCivitaConnection I M Z x (X x)) =
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) -
        inner ℝ (leviCivitaConnection I M Y x (X x)) (Z x) := by
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq X
    (hY.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    (hZ.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
  dsimp only at hm; linarith

variable (S : ComplexAlmostContactMetricStructure I M)

/-- The Levi-Civita covariant derivative `w ↦ ∇_w U` as a linear endomorphism of `T_x M`. -/
@[expose] def covDerivU (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (leviCivitaConnection I M S.U x).toLinearMap
theorem covDerivU_def (x : M) (w : TangentSpace I x) :
    S.covDerivU x w = leviCivitaConnection I M S.U x w := rfl

/-- The Levi-Civita covariant derivative `w ↦ ∇_w V` as a linear endomorphism of `T_x M`. -/
@[expose] def covDerivV (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (leviCivitaConnection I M S.V x).toLinearMap
theorem covDerivV_def (x : M) (w : TangentSpace I x) :
    S.covDerivV x w = leviCivitaConnection I M S.V x w := rfl

/-- The connection `1`-form `σ(w) = ⟪∇_w U, V⟫` associated with the vertical bundle. -/
@[expose] def sigma (x : M) (w : TangentSpace I x) : ℝ := inner ℝ (S.covDerivU x w) (S.V x)
theorem sigma_def (x : M) (w : TangentSpace I x) :
    S.sigma x w = inner ℝ (S.covDerivU x w) (S.V x) := rfl

/-- The connection `1`-form `σ` as a linear functional on `T_x M`. -/
@[expose] def sigmaLinear (x : M) : Module.Dual ℝ (TangentSpace I x) where
  toFun := S.sigma x
  map_add' _ _ := by rw [sigma_def, map_add, inner_add_left]; rfl
  map_smul' _ _ := by rw [sigma_def, map_smul, inner_smul_left]; simp [sigma_def]

@[simp, grind =] theorem sigmaLinear_apply (x : M) (w : TangentSpace I x) :
    S.sigmaLinear x w = S.sigma x w := rfl
@[simp, grind =] theorem sigma_zero (x : M) : S.sigma x 0 = 0 := map_zero (S.sigmaLinear x)
theorem sigma_add (x : M) (w₁ w₂ : TangentSpace I x) :
    S.sigma x (w₁ + w₂) = S.sigma x w₁ + S.sigma x w₂ := map_add (S.sigmaLinear x) w₁ w₂
theorem sigma_smul (x : M) (c : ℝ) (w : TangentSpace I x) :
    S.sigma x (c • w) = c * S.sigma x w := map_smul (S.sigmaLinear x) c w
theorem sigma_neg (x : M) (w : TangentSpace I x) : S.sigma x (-w) = -S.sigma x w :=
  map_neg (S.sigmaLinear x) w
@[simp, grind =] theorem v_covDerivU (x : M) (w : TangentSpace I x) :
    S.v x (S.covDerivU x w) = S.sigma x w := rfl

/-- Smoothness of `x ↦ σ_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_sigma_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.sigma x (X x)) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    ((leviCivitaConnection I M).contMDiff_apply hX S.contMDiff_U) S.contMDiff_V

/-- Covariant derivative `(∇_{w₁} u)(w₂) = ⟪w₂, ∇_{w₁} U⟫` of the `1`-form `u`. -/
@[expose] def covDerivUForm (x : M) (w₁ w₂ : TangentSpace I x) : ℝ := inner ℝ w₂ (S.covDerivU x w₁)
theorem covDerivUForm_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.covDerivUForm x w₁ w₂ = inner ℝ w₂ (S.covDerivU x w₁) := rfl

/-- Covariant derivative `(∇_{w₁} v)(w₂) = ⟪w₂, ∇_{w₁} V⟫` of the `1`-form `v`. -/
@[expose] def covDerivVForm (x : M) (w₁ w₂ : TangentSpace I x) : ℝ := inner ℝ w₂ (S.covDerivV x w₁)
theorem covDerivVForm_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.covDerivVForm x w₁ w₂ = inner ℝ w₂ (S.covDerivV x w₁) := rfl

/-- For smooth `Y`, `(∇_X u)(Y) = X(u Y) - u(∇_X Y)`. -/
theorem covDerivUForm_eq_deriv (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivUForm x (X x) (Y x) =
      mvfderiv I (fun y ↦ S.u y (Y y)) x (X x) - S.u x (leviCivitaConnection I M Y x (X x)) :=
  inner_covDeriv_eq_deriv S.contMDiff_U hY X x

/-- For smooth `Y`, `(∇_X v)(Y) = X(v Y) - v(∇_X Y)`. -/
theorem covDerivVForm_eq_deriv (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivVForm x (X x) (Y x) =
      mvfderiv I (fun y ↦ S.v y (Y y)) x (X x) - S.v x (leviCivitaConnection I M Y x (X x)) :=
  inner_covDeriv_eq_deriv S.contMDiff_V hY X x

/-- The exterior derivative `du(w₁, w₂) = (1/2) ((∇_{w₁} u)(w₂) - (∇_{w₂} u)(w₁))`. -/
@[expose] def extDerivU (x : M) (w₁ w₂ : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (S.covDerivUForm x w₁ w₂ - S.covDerivUForm x w₂ w₁)
theorem extDerivU_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivU x w₁ w₂ = (1 / 2 : ℝ) * (S.covDerivUForm x w₁ w₂ - S.covDerivUForm x w₂ w₁) := rfl

/-- The exterior derivative `dv(w₁, w₂) = (1/2) ((∇_{w₁} v)(w₂) - (∇_{w₂} v)(w₁))`. -/
@[expose] def extDerivV (x : M) (w₁ w₂ : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (S.covDerivVForm x w₁ w₂ - S.covDerivVForm x w₂ w₁)
theorem extDerivV_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivV x w₁ w₂ = (1 / 2 : ℝ) * (S.covDerivVForm x w₁ w₂ - S.covDerivVForm x w₂ w₁) := rfl

theorem extDerivU_antisymm (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivU x w₁ w₂ = -S.extDerivU x w₂ w₁ := by rw [extDerivU_def, extDerivU_def]; ring
@[simp, grind =] theorem extDerivU_self (x : M) (w : TangentSpace I x) :
    S.extDerivU x w w = 0 := by rw [extDerivU_def]; ring
theorem extDerivV_antisymm (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivV x w₁ w₂ = -S.extDerivV x w₂ w₁ := by rw [extDerivV_def, extDerivV_def]; ring
@[simp, grind =] theorem extDerivV_self (x : M) (w : TangentSpace I x) :
    S.extDerivV x w w = 0 := by rw [extDerivV_def]; ring

/-- Cartan formula `2 du(X, Y) = X(u Y) - Y(u X) - u([X, Y])` for smooth vector fields. -/
theorem two_mul_extDerivU_eq_deriv {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    2 * S.extDerivU x (X x) (Y x) =
      mvfderiv I (fun y ↦ S.u y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ S.u y (X y)) x (Y x) - S.u x (mlieBracket I X Y x) := by
  rw [extDerivU_def, S.covDerivUForm_eq_deriv X hY x, S.covDerivUForm_eq_deriv Y hX x,
    ← leviCivita_torsion_free (hX.contMDiffAt.mdifferentiableAt (by simp))
      (hY.contMDiffAt.mdifferentiableAt (by simp)), map_sub]; ring

/-- Cartan formula `2 dv(X, Y) = X(v Y) - Y(v X) - v([X, Y])` for smooth vector fields. -/
theorem two_mul_extDerivV_eq_deriv {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    2 * S.extDerivV x (X x) (Y x) =
      mvfderiv I (fun y ↦ S.v y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ S.v y (X y)) x (Y x) - S.v x (mlieBracket I X Y x) := by
  rw [extDerivV_def, S.covDerivVForm_eq_deriv X hY x, S.covDerivVForm_eq_deriv Y hX x,
    ← leviCivita_torsion_free (hX.contMDiffAt.mdifferentiableAt (by simp))
      (hY.contMDiffAt.mdifferentiableAt (by simp)), map_sub]; ring

/-- A complex almost contact metric structure is a *complex contact metric structure* if
`du(w₁, w₂) = ⟪w₁, G w₂⟫ + (σ ∧ v)(w₁, w₂)` and `dv(w₁, w₂) = ⟪w₁, H w₂⟫ - (σ ∧ u)(w₁, w₂)`. -/
class IsComplexContactMetric : Prop where
  /-- Contact metric equation for `du`. -/
  extDerivU_eq : ∀ (x : M) (w₁ w₂ : TangentSpace I x),
    S.extDerivU x w₁ w₂ = inner ℝ w₁ (S.G x w₂) + wedgeForm (S.sigma x) (S.v x) w₁ w₂
  /-- Contact metric equation for `dv`. -/
  extDerivV_eq : ∀ (x : M) (w₁ w₂ : TangentSpace I x),
    S.extDerivV x w₁ w₂ = inner ℝ w₁ (S.H x w₂) - wedgeForm (S.sigma x) (S.u x) w₁ w₂

theorem isComplexContactMetric_iff :
    S.IsComplexContactMetric ↔
      (∀ (x : M) (w₁ w₂ : TangentSpace I x),
        S.extDerivU x w₁ w₂ = inner ℝ w₁ (S.G x w₂) + wedgeForm (S.sigma x) (S.v x) w₁ w₂) ∧
      (∀ (x : M) (w₁ w₂ : TangentSpace I x),
        S.extDerivV x w₁ w₂ = inner ℝ w₁ (S.H x w₂) - wedgeForm (S.sigma x) (S.u x) w₁ w₂) :=
  ⟨fun h ↦ ⟨h.extDerivU_eq, h.extDerivV_eq⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv⟩⟩

end ConnectionBasic

/-! ### Covariant Derivatives of `(G, H, J)` and Exterior Derivative `dσ` -/

section TensorDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem inner_const_covDeriv {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) {c : ℝ} (hc : ∀ y, inner ℝ (Y y) (Z y) = c)
    (x : M) (w : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M Y x w) (Z x) +
      inner ℝ (Y x) (leviCivitaConnection I M Z x w) = 0 := by
  obtain ⟨X, -, hXw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq X
    (hY.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    (hZ.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
  dsimp only at hm
  have hconst : (fun y ↦ inner ℝ (Y y) (Z y)) = fun _ ↦ c := funext hc
  rw [hconst, mvfderiv_const, zero_apply, hXw] at hm; linarith

private def covDerivEndo (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let eval : TangentSpace I x → TangentSpace I x → TangentSpace I x := fun w y ↦
    covDerivEndoAux A x w (Classical.choose (FiberBundle.exists_contMDiff_section_eq I E ∞ y))
  have heval : ∀ {Y : Π z : M, TangentSpace I z} (_ : CMDiff ∞ (T% Y)) (w : TangentSpace I x),
      eval w (Y x) = covDerivEndoAux A x w Y := fun {Y} hY w ↦ by
    have hs := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x))
    exact eq_of_contMDiff_tensorial (covDerivEndoAux A x w) x
      (fun h₁ h₂ ↦ covDerivEndoAux_add A hA x w h₁ h₂)
      (fun hf h₁ ↦ covDerivEndoAux_smul A hA x w hf h₁) hs.1 hY hs.2
  LinearMap.mk₂ ℝ eval
    (fun _ _ _ ↦ by simp only [eval, covDerivEndoAux, map_add]; abel)
    (fun _ _ _ ↦ by simp only [eval, covDerivEndoAux, map_smul, smul_sub])
    (fun w y₁ y₂ ↦ by
      obtain ⟨Y₁, hY₁, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y₁
      obtain ⟨Y₂, hY₂, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y₂
      change eval w ((Y₁ + Y₂) x) = eval w (Y₁ x) + eval w (Y₂ x)
      rw [heval (hY₁.add_section hY₂) w, heval hY₁ w, heval hY₂ w]
      exact covDerivEndoAux_add A hA x w hY₁ hY₂)
    (fun c w y ↦ by
      obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
      change eval w (((fun _ : M ↦ c) • Y) x) = c • eval w (Y x)
      rw [heval (contMDiff_const.smul_section hY) w, heval hY w]
      exact covDerivEndoAux_smul A hA x w contMDiff_const hY)

private theorem covDerivEndo_apply (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    {Y : Π z : M, TangentSpace I z} (hY : CMDiff ∞ (T% Y)) (x : M) (w : TangentSpace I x) :
    covDerivEndo A hA x w (Y x) =
      leviCivitaConnection I M (fun z ↦ A z (Y z)) x w - A x (leviCivitaConnection I M Y x w) := by
  have hs := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x))
  exact eq_of_contMDiff_tensorial (covDerivEndoAux A x w) x
    (fun h₁ h₂ ↦ covDerivEndoAux_add A hA x w h₁ h₂)
    (fun hf h₁ ↦ covDerivEndoAux_smul A hA x w hf h₁) hs.1 hY hs.2

private theorem inner_covDerivEndo_skew (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    (hskew : ∀ z u v, inner ℝ (A z u) v = -inner ℝ u (A z v))
    (x : M) (w y z : TangentSpace I x) :
    inner ℝ (covDerivEndo A hA x w y) z = -inner ℝ y (covDerivEndo A hA x w z) := by
  obtain ⟨X, -, hXw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Y, hY, hYy⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  rw [← hYy, ← hZz, covDerivEndo_apply A hA hY x w, covDerivEndo_apply A hA hZ x w]
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h1 := hmc.mvfderiv_inner_eq X
    ((hA hY).contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    (hZ.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
  have h2 := hmc.mvfderiv_inner_eq X
    (hY.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    ((hA hZ).contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
  dsimp only at h1 h2
  have hfun : (fun q ↦ inner ℝ (A q (Y q)) (Z q)) = -(fun q ↦ inner ℝ (Y q) (A q (Z q))) :=
    funext fun q ↦ hskew q (Y q) (Z q)
  rw [hfun, mvfderiv_neg, neg_apply, h2, hXw] at h1
  rw [inner_sub_left, inner_sub_right]
  linarith [h1, hskew x (leviCivitaConnection I M Y x w) (Z x),
    hskew x (Y x) (leviCivitaConnection I M Z x w)]

private theorem covDerivEndo_zero_section (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    {Y : Π z : M, TangentSpace I z} (hY : CMDiff ∞ (T% Y)) (h0 : ∀ z, A z (Y z) = 0)
    (x : M) (w : TangentSpace I x) :
    covDerivEndo A hA x w (Y x) = -A x (leviCivitaConnection I M Y x w) := by
  rw [covDerivEndo_apply A hA hY x w]
  have hfun : (fun z ↦ A z (Y z)) = 0 := funext h0
  rw [hfun, ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
    (Set.mem_univ x), zero_apply, zero_sub]

private theorem nijenhuisEndo_eq_mlieBracket (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivEndo A hA x (A x (X x)) (Y x) - covDerivEndo A hA x (A x (Y x)) (X x) -
        A x (covDerivEndo A hA x (X x) (Y x)) + A x (covDerivEndo A hA x (Y x) (X x)) =
      mlieBracket I (fun y ↦ A y (X y)) (fun y ↦ A y (Y y)) x +
        A x (A x (mlieBracket I X Y x)) -
        A x (mlieBracket I (fun y ↦ A y (X y)) Y x) -
        A x (mlieBracket I X (fun y ↦ A y (Y y)) x) := by
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hAXd : MDiffAt (T% fun y ↦ A y (X y)) x := (hA hX).contMDiffAt.mdifferentiableAt (by simp)
  have hAYd : MDiffAt (T% fun y ↦ A y (Y y)) x := (hA hY).contMDiffAt.mdifferentiableAt (by simp)
  rw [covDerivEndo_apply A hA hY x (A x (X x)), covDerivEndo_apply A hA hX x (A x (Y x)),
    covDerivEndo_apply A hA hY x (X x), covDerivEndo_apply A hA hX x (Y x),
    ← leviCivita_torsion_free hAXd hAYd, ← leviCivita_torsion_free hXd hYd,
    ← leviCivita_torsion_free hAXd hYd, ← leviCivita_torsion_free hXd hAYd]
  simp only [map_sub]; abel

variable (S : ComplexAlmostContactMetricStructure I M)

/-- Since `‖U‖ = 1`, `⟪∇_w U, U⟫ = 0`. -/
theorem inner_covDerivU_U (x : M) (w : TangentSpace I x) :
    inner ℝ (S.covDerivU x w) (S.U x) = 0 := by
  have h := inner_const_covDeriv S.contMDiff_U S.contMDiff_U S.inner_U_U x w
  rw [covDerivU_def]; linarith [real_inner_comm (S.U x) (leviCivitaConnection I M S.U x w)]

/-- Since `‖V‖ = 1`, `⟪∇_w V, V⟫ = 0`. -/
theorem inner_covDerivV_V (x : M) (w : TangentSpace I x) :
    inner ℝ (S.covDerivV x w) (S.V x) = 0 := by
  have h := inner_const_covDeriv S.contMDiff_V S.contMDiff_V S.inner_V_V x w
  rw [covDerivV_def]; linarith [real_inner_comm (S.V x) (leviCivitaConnection I M S.V x w)]

/-- Since `⟪U, V⟫ = 0`, `⟪∇_w V, U⟫ = -σ(w)`. -/
theorem inner_covDerivV_U (x : M) (w : TangentSpace I x) :
    inner ℝ (S.covDerivV x w) (S.U x) = -S.sigma x w := by
  have h := inner_const_covDeriv S.contMDiff_U S.contMDiff_V S.inner_U_V x w
  rw [sigma_def, covDerivU_def, covDerivV_def]
  linarith [real_inner_comm (S.U x) (leviCivitaConnection I M S.V x w)]

@[simp, grind =] theorem u_covDerivU (x : M) (w : TangentSpace I x) :
    S.u x (S.covDerivU x w) = 0 := S.inner_covDerivU_U x w
@[simp, grind =] theorem v_covDerivV (x : M) (w : TangentSpace I x) :
    S.v x (S.covDerivV x w) = 0 := S.inner_covDerivV_V x w
@[simp, grind =] theorem u_covDerivV (x : M) (w : TangentSpace I x) :
    S.u x (S.covDerivV x w) = -S.sigma x w := S.inner_covDerivV_U x w

/-- Pointwise bilinear Levi-Civita covariant derivative `(w, y) ↦ (∇_w G)(y)` at `x : M`. -/
def covDerivG (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  covDerivEndo S.G S.contMDiff_G_apply x
/-- Pointwise bilinear Levi-Civita covariant derivative `(w, y) ↦ (∇_w H)(y)` at `x : M`. -/
def covDerivH (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  covDerivEndo S.H (fun _ hX ↦ S.contMDiff_H_apply hX) x
/-- Pointwise bilinear Levi-Civita covariant derivative `(w, y) ↦ (∇_w J)(y)` at `x : M`. -/
def covDerivJ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  covDerivEndo S.J S.contMDiff_J_apply x

/-- Agreement of `covDerivG` with `∇_w (G Y) - G (∇_w Y)` on smooth vector fields `Y`. -/
theorem covDerivG_apply {Y : Π z : M, TangentSpace I z} (hY : CMDiff ∞ (T% Y))
    (x : M) (w : TangentSpace I x) :
    S.covDerivG x w (Y x) =
      leviCivitaConnection I M (fun z ↦ S.G z (Y z)) x w -
        S.G x (leviCivitaConnection I M Y x w) := covDerivEndo_apply S.G S.contMDiff_G_apply hY x w

/-- Agreement of `covDerivH` with `∇_w (H Y) - H (∇_w Y)` on smooth vector fields `Y`. -/
theorem covDerivH_apply {Y : Π z : M, TangentSpace I z} (hY : CMDiff ∞ (T% Y))
    (x : M) (w : TangentSpace I x) :
    S.covDerivH x w (Y x) =
      leviCivitaConnection I M (fun z ↦ S.H z (Y z)) x w -
        S.H x (leviCivitaConnection I M Y x w) :=
  covDerivEndo_apply S.H (fun _ hX ↦ S.contMDiff_H_apply hX) hY x w

/-- Agreement of `covDerivJ` with `∇_w (J Y) - J (∇_w Y)` on smooth vector fields `Y`. -/
theorem covDerivJ_apply {Y : Π z : M, TangentSpace I z} (hY : CMDiff ∞ (T% Y))
    (x : M) (w : TangentSpace I x) :
    S.covDerivJ x w (Y x) =
      leviCivitaConnection I M (fun z ↦ S.J z (Y z)) x w -
        S.J x (leviCivitaConnection I M Y x w) := covDerivEndo_apply S.J S.contMDiff_J_apply hY x w

theorem inner_covDerivG_left (x : M) (w y z : TangentSpace I x) :
    inner ℝ (S.covDerivG x w y) z = -inner ℝ y (S.covDerivG x w z) :=
  inner_covDerivEndo_skew S.G S.contMDiff_G_apply S.inner_G_left x w y z
theorem inner_covDerivH_left (x : M) (w y z : TangentSpace I x) :
    inner ℝ (S.covDerivH x w y) z = -inner ℝ y (S.covDerivH x w z) :=
  inner_covDerivEndo_skew S.H (fun _ hX ↦ S.contMDiff_H_apply hX) S.inner_H_left x w y z
theorem inner_covDerivJ_left (x : M) (w y z : TangentSpace I x) :
    inner ℝ (S.covDerivJ x w y) z = -inner ℝ y (S.covDerivJ x w z) :=
  inner_covDerivEndo_skew S.J S.contMDiff_J_apply S.inner_J_left x w y z

/-- Leibniz rule for `H = G ∘ J`: `(∇_w H) y = (∇_w G)(J y) + G((∇_w J) y)`. -/
theorem covDerivH_eq_covDerivG_add_covDerivJ (x : M) (w y : TangentSpace I x) :
    S.covDerivH x w y = S.covDerivG x w (S.J x y) + S.G x (S.covDerivJ x w y) := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  rw [S.covDerivH_apply hY x w, S.covDerivG_apply (S.contMDiff_J_apply hY) x w,
    S.covDerivJ_apply hY x w, map_sub]; simp only [H_apply]; abel

theorem covDerivG_U (x : M) (w : TangentSpace I x) :
    S.covDerivG x w (S.U x) = -S.G x (S.covDerivU x w) :=
  covDerivEndo_zero_section S.G S.contMDiff_G_apply S.contMDiff_U S.G_U x w
theorem covDerivG_V (x : M) (w : TangentSpace I x) :
    S.covDerivG x w (S.V x) = -S.G x (S.covDerivV x w) :=
  covDerivEndo_zero_section S.G S.contMDiff_G_apply S.contMDiff_V S.G_V x w
theorem covDerivH_U (x : M) (w : TangentSpace I x) :
    S.covDerivH x w (S.U x) = -S.H x (S.covDerivU x w) :=
  covDerivEndo_zero_section S.H (fun _ hX ↦ S.contMDiff_H_apply hX) S.contMDiff_U S.H_U x w
theorem covDerivH_V (x : M) (w : TangentSpace I x) :
    S.covDerivH x w (S.V x) = -S.H x (S.covDerivV x w) :=
  covDerivEndo_zero_section S.H (fun _ hX ↦ S.contMDiff_H_apply hX) S.contMDiff_V S.H_V x w
theorem covDerivJ_U (x : M) (w : TangentSpace I x) :
    S.covDerivJ x w (S.U x) = -S.covDerivV x w - S.J x (S.covDerivU x w) := by
  rw [S.covDerivJ_apply S.contMDiff_U x w]
  have hneg : (fun z ↦ S.J z (S.U z)) = -S.V := funext fun z ↦ S.J_U z
  rw [hneg, ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).neg
    (S.contMDiff_V.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    neg_apply, covDerivU_def, covDerivV_def]
theorem covDerivJ_V (x : M) (w : TangentSpace I x) :
    S.covDerivJ x w (S.V x) = S.covDerivU x w - S.J x (S.covDerivV x w) := by
  rw [S.covDerivJ_apply S.contMDiff_V x w]
  have hJV : (fun z ↦ S.J z (S.V z)) = S.U := funext S.J_V
  rw [hJV, covDerivU_def, covDerivV_def]

/-- The exterior derivative `dσ(w₁, w₂) = (1/2) (⟪R(w₁, w₂) U, V⟫ + ⟪∇_{w₂} U, ∇_{w₁} V⟫
- ⟪∇_{w₁} U, ∇_{w₂} V⟫)` of the connection `1`-form `σ`. -/
@[expose] def extDerivSigma (x : M) (w₁ w₂ : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) *
    (inner ℝ ((leviCivitaConnection I M).curvatureTensor x w₁ w₂ (S.U x)) (S.V x) +
      inner ℝ (S.covDerivU x w₂) (S.covDerivV x w₁) -
      inner ℝ (S.covDerivU x w₁) (S.covDerivV x w₂))

theorem extDerivSigma_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivSigma x w₁ w₂ =
      (1 / 2 : ℝ) *
        (inner ℝ ((leviCivitaConnection I M).curvatureTensor x w₁ w₂ (S.U x)) (S.V x) +
          inner ℝ (S.covDerivU x w₂) (S.covDerivV x w₁) -
          inner ℝ (S.covDerivU x w₁) (S.covDerivV x w₂)) := rfl

theorem extDerivSigma_antisymm (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivSigma x w₁ w₂ = -S.extDerivSigma x w₂ w₁ := by
  rw [extDerivSigma_def, extDerivSigma_def,
    (leviCivitaConnection I M).curvatureTensor_antisymm x w₁ w₂, LinearMap.neg_apply,
    inner_neg_left]; ring
@[simp, grind =] theorem extDerivSigma_self (x : M) (w : TangentSpace I x) :
    S.extDerivSigma x w w = 0 := by
  rw [extDerivSigma_def, (leviCivitaConnection I M).curvatureTensor_self x w, LinearMap.zero_apply,
    inner_zero_left]; ring
theorem extDerivSigma_add_left (x : M) (w₁ w₂ w₃ : TangentSpace I x) :
    S.extDerivSigma x (w₁ + w₂) w₃ = S.extDerivSigma x w₁ w₃ + S.extDerivSigma x w₂ w₃ := by
  simp only [extDerivSigma_def, map_add, LinearMap.add_apply, inner_add_left, inner_add_right]; ring
theorem extDerivSigma_smul_left (x : M) (c : ℝ) (w₁ w₂ : TangentSpace I x) :
    S.extDerivSigma x (c • w₁) w₂ = c * S.extDerivSigma x w₁ w₂ := by
  simp only [extDerivSigma_def, map_smul, LinearMap.smul_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]; ring
theorem extDerivSigma_add_right (x : M) (w₁ w₂ w₃ : TangentSpace I x) :
    S.extDerivSigma x w₁ (w₂ + w₃) = S.extDerivSigma x w₁ w₂ + S.extDerivSigma x w₁ w₃ := by
  rw [S.extDerivSigma_antisymm x w₁, S.extDerivSigma_add_left, S.extDerivSigma_antisymm x w₂,
    S.extDerivSigma_antisymm x w₃]; ring
theorem extDerivSigma_smul_right (x : M) (w₁ : TangentSpace I x) (c : ℝ) (w₂ : TangentSpace I x) :
    S.extDerivSigma x w₁ (c • w₂) = c * S.extDerivSigma x w₁ w₂ := by
  rw [S.extDerivSigma_antisymm x w₁, S.extDerivSigma_smul_left, S.extDerivSigma_antisymm x w₂]; ring

/-- Cartan formula `2 dσ(X, Y) = X(σ Y) - Y(σ X) - σ([X, Y])` for smooth vector fields. -/
theorem two_mul_extDerivSigma_eq_deriv {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    2 * S.extDerivSigma x (X x) (Y x) =
      mvfderiv I (fun y ↦ S.sigma y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ S.sigma y (X y)) x (Y x) - S.sigma x (mlieBracket I X Y x) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hYU := cov.contMDiff_apply hY S.contMDiff_U
  have hXU := cov.contMDiff_apply hX S.contMDiff_U
  have hVd := S.contMDiff_V.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)
  have h1 := hmc.mvfderiv_inner_eq X (hYU.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)) hVd
  have h2 := hmc.mvfderiv_inner_eq Y (hXU.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)) hVd
  dsimp only at h1 h2
  have hsY : (fun y ↦ S.sigma y (Y y)) = fun y ↦ inner ℝ (cov S.U y (Y y)) (S.V y) := rfl
  have hsX : (fun y ↦ S.sigma y (X y)) = fun y ↦ inner ℝ (cov S.U y (X y)) (S.V y) := rfl
  rw [extDerivSigma_def, cov.curvatureTensor_apply x hX hY S.contMDiff_U,
    cov.curvatureOperator_apply, inner_sub_left, inner_sub_left, hsY, hsX, h1, h2,
    sigma_def, covDerivU_def, covDerivU_def, covDerivU_def, covDerivV_def, covDerivV_def]; ring

/-! ### Nijenhuis Torsions and Ishihara–Konishi / Korkmaz Normality -/

/-- The Nijenhuis torsion `[G, G](w₁, w₂) = (∇_{G w₁} G) w₂ - (∇_{G w₂} G) w₁
- G((∇_{w₁} G) w₂) + G((∇_{w₂} G) w₁)`. -/
@[expose] def nijenhuisG (x : M) (w₁ w₂ : TangentSpace I x) : TangentSpace I x :=
  S.covDerivG x (S.G x w₁) w₂ - S.covDerivG x (S.G x w₂) w₁ -
    S.G x (S.covDerivG x w₁ w₂) + S.G x (S.covDerivG x w₂ w₁)
theorem nijenhuisG_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.nijenhuisG x w₁ w₂ = S.covDerivG x (S.G x w₁) w₂ - S.covDerivG x (S.G x w₂) w₁ -
      S.G x (S.covDerivG x w₁ w₂) + S.G x (S.covDerivG x w₂ w₁) := rfl

/-- The Nijenhuis torsion `[H, H](w₁, w₂) = (∇_{H w₁} H) w₂ - (∇_{H w₂} H) w₁
- H((∇_{w₁} H) w₂) + H((∇_{w₂} H) w₁)`. -/
@[expose] def nijenhuisH (x : M) (w₁ w₂ : TangentSpace I x) : TangentSpace I x :=
  S.covDerivH x (S.H x w₁) w₂ - S.covDerivH x (S.H x w₂) w₁ -
    S.H x (S.covDerivH x w₁ w₂) + S.H x (S.covDerivH x w₂ w₁)
theorem nijenhuisH_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.nijenhuisH x w₁ w₂ = S.covDerivH x (S.H x w₁) w₂ - S.covDerivH x (S.H x w₂) w₁ -
      S.H x (S.covDerivH x w₁ w₂) + S.H x (S.covDerivH x w₂ w₁) := rfl

theorem nijenhuisG_antisymm (x : M) (w₁ w₂ : TangentSpace I x) :
    S.nijenhuisG x w₁ w₂ = -S.nijenhuisG x w₂ w₁ := by rw [nijenhuisG_def, nijenhuisG_def]; module
@[simp, grind =] theorem nijenhuisG_self (x : M) (w : TangentSpace I x) :
    S.nijenhuisG x w w = 0 := by rw [nijenhuisG_def]; module
theorem nijenhuisH_antisymm (x : M) (w₁ w₂ : TangentSpace I x) :
    S.nijenhuisH x w₁ w₂ = -S.nijenhuisH x w₂ w₁ := by rw [nijenhuisH_def, nijenhuisH_def]; module
@[simp, grind =] theorem nijenhuisH_self (x : M) (w : TangentSpace I x) :
    S.nijenhuisH x w w = 0 := by rw [nijenhuisH_def]; module

/-- Lie-bracket formula for `[G, G](X, Y)` on smooth vector fields `X, Y`. -/
theorem nijenhuisG_eq_mlieBracket {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuisG x (X x) (Y x) =
      mlieBracket I (fun y ↦ S.G y (X y)) (fun y ↦ S.G y (Y y)) x +
        S.G x (S.G x (mlieBracket I X Y x)) - S.G x (mlieBracket I (fun y ↦ S.G y (X y)) Y x) -
        S.G x (mlieBracket I X (fun y ↦ S.G y (Y y)) x) :=
  nijenhuisEndo_eq_mlieBracket S.G S.contMDiff_G_apply hX hY x

/-- Lie-bracket formula for `[H, H](X, Y)` on smooth vector fields `X, Y`. -/
theorem nijenhuisH_eq_mlieBracket {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuisH x (X x) (Y x) =
      mlieBracket I (fun y ↦ S.H y (X y)) (fun y ↦ S.H y (Y y)) x +
        S.H x (S.H x (mlieBracket I X Y x)) - S.H x (mlieBracket I (fun y ↦ S.H y (X y)) Y x) -
        S.H x (mlieBracket I X (fun y ↦ S.H y (Y y)) x) :=
  nijenhuisEndo_eq_mlieBracket S.H (fun _ hZ ↦ S.contMDiff_H_apply hZ) hX hY x

/-- First Ishihara–Konishi normality tensor `S(w₁, w₂)` (Blair Ch. 12 convention). -/
@[expose] def ishiharaKonishiS (x : M) (w₁ w₂ : TangentSpace I x) : TangentSpace I x :=
  S.nijenhuisG x w₁ w₂ + (2 * inner ℝ w₁ (S.G x w₂)) • S.U x -
    (2 * inner ℝ w₁ (S.H x w₂)) • S.V x - (2 : ℝ) • (S.v x w₂ • S.H x w₁ - S.v x w₁ • S.H x w₂) +
    S.sigma x (S.G x w₂) • S.H x w₁ - S.sigma x (S.G x w₁) • S.H x w₂ +
    S.sigma x w₁ • S.G x (S.H x w₂) - S.sigma x w₂ • S.G x (S.H x w₁)

theorem ishiharaKonishiS_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.ishiharaKonishiS x w₁ w₂ =
      S.nijenhuisG x w₁ w₂ + (2 * inner ℝ w₁ (S.G x w₂)) • S.U x -
        (2 * inner ℝ w₁ (S.H x w₂)) • S.V x -
        (2 : ℝ) • (S.v x w₂ • S.H x w₁ - S.v x w₁ • S.H x w₂) +
        S.sigma x (S.G x w₂) • S.H x w₁ - S.sigma x (S.G x w₁) • S.H x w₂ +
        S.sigma x w₁ • S.G x (S.H x w₂) - S.sigma x w₂ • S.G x (S.H x w₁) := rfl

/-- Second Ishihara–Konishi normality tensor `T(w₁, w₂)` (Blair Ch. 12 convention). -/
@[expose] def ishiharaKonishiT (x : M) (w₁ w₂ : TangentSpace I x) : TangentSpace I x :=
  S.nijenhuisH x w₁ w₂ - (2 * inner ℝ w₁ (S.G x w₂)) • S.U x +
    (2 * inner ℝ w₁ (S.H x w₂)) • S.V x - (2 : ℝ) • (S.u x w₂ • S.G x w₁ - S.u x w₁ • S.G x w₂) +
    S.sigma x (S.H x w₁) • S.G x w₂ - S.sigma x (S.H x w₂) • S.G x w₁ +
    S.sigma x w₁ • S.G x (S.H x w₂) - S.sigma x w₂ • S.G x (S.H x w₁)

theorem ishiharaKonishiT_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.ishiharaKonishiT x w₁ w₂ =
      S.nijenhuisH x w₁ w₂ - (2 * inner ℝ w₁ (S.G x w₂)) • S.U x +
        (2 * inner ℝ w₁ (S.H x w₂)) • S.V x -
        (2 : ℝ) • (S.u x w₂ • S.G x w₁ - S.u x w₁ • S.G x w₂) +
        S.sigma x (S.H x w₁) • S.G x w₂ - S.sigma x (S.H x w₂) • S.G x w₁ +
        S.sigma x w₁ • S.G x (S.H x w₂) - S.sigma x w₂ • S.G x (S.H x w₁) := rfl

/-- Antisymmetry of the Ishihara–Konishi tensor `S`. -/
theorem ishiharaKonishiS_antisymm (x : M) (w₁ w₂ : TangentSpace I x) :
    S.ishiharaKonishiS x w₁ w₂ = -S.ishiharaKonishiS x w₂ w₁ := by
  have hG : inner ℝ w₂ (S.G x w₁) = -inner ℝ w₁ (S.G x w₂) := by
    rw [real_inner_comm, S.inner_G_left]
  have hH : inner ℝ w₂ (S.H x w₁) = -inner ℝ w₁ (S.H x w₂) := by
    rw [real_inner_comm, S.inner_H_left]
  rw [ishiharaKonishiS_def, ishiharaKonishiS_def, S.nijenhuisG_antisymm x w₁ w₂, hG, hH]; module

@[simp, grind =] theorem ishiharaKonishiS_self (x : M) (w : TangentSpace I x) :
    S.ishiharaKonishiS x w w = 0 := by
  linear_combination (norm := module) (2⁻¹ : ℝ) • S.ishiharaKonishiS_antisymm x w w

/-- Antisymmetry of the Ishihara–Konishi tensor `T`. -/
theorem ishiharaKonishiT_antisymm (x : M) (w₁ w₂ : TangentSpace I x) :
    S.ishiharaKonishiT x w₁ w₂ = -S.ishiharaKonishiT x w₂ w₁ := by
  have hG : inner ℝ w₂ (S.G x w₁) = -inner ℝ w₁ (S.G x w₂) := by
    rw [real_inner_comm, S.inner_G_left]
  have hH : inner ℝ w₂ (S.H x w₁) = -inner ℝ w₁ (S.H x w₂) := by
    rw [real_inner_comm, S.inner_H_left]
  rw [ishiharaKonishiT_def, ishiharaKonishiT_def, S.nijenhuisH_antisymm x w₁ w₂, hG, hH]; module

@[simp, grind =] theorem ishiharaKonishiT_self (x : M) (w : TangentSpace I x) :
    S.ishiharaKonishiT x w w = 0 := by
  linear_combination (norm := module) (2⁻¹ : ℝ) • S.ishiharaKonishiT_antisymm x w w

/-- Ishihara–Konishi normality: both normality tensors `S` and `T` vanish identically. -/
class IsIshiharaKonishiNormal : Prop where
  /-- Vanishing of `S` on all tangent vector pairs. -/
  ishiharaKonishiS_eq_zero : ∀ (x : M) (w₁ w₂ : TangentSpace I x), S.ishiharaKonishiS x w₁ w₂ = 0
  /-- Vanishing of `T` on all tangent vector pairs. -/
  ishiharaKonishiT_eq_zero : ∀ (x : M) (w₁ w₂ : TangentSpace I x), S.ishiharaKonishiT x w₁ w₂ = 0

theorem isIshiharaKonishiNormal_iff :
    S.IsIshiharaKonishiNormal ↔
      (∀ (x : M) (w₁ w₂ : TangentSpace I x), S.ishiharaKonishiS x w₁ w₂ = 0) ∧
      (∀ (x : M) (w₁ w₂ : TangentSpace I x), S.ishiharaKonishiT x w₁ w₂ = 0) :=
  ⟨fun h ↦ ⟨h.ishiharaKonishiS_eq_zero, h.ishiharaKonishiT_eq_zero⟩, fun ⟨hS, hT⟩ ↦ ⟨hS, hT⟩⟩

/-- Korkmaz normality: `S` and `T` vanish on all horizontal pairs, `S(w, U) = 0`, and
`T(w, V) = 0` for all tangent vectors `w`. -/
class IsKorkmazNormal : Prop where
  /-- Vanishing of `S` on horizontal pairs. -/
  ishiharaKonishiS_horiz : ∀ (x : M) (w₁ w₂ : TangentSpace I x),
    S.IsHorizontal x w₁ → S.IsHorizontal x w₂ → S.ishiharaKonishiS x w₁ w₂ = 0
  /-- Vanishing of `T` on horizontal pairs. -/
  ishiharaKonishiT_horiz : ∀ (x : M) (w₁ w₂ : TangentSpace I x),
    S.IsHorizontal x w₁ → S.IsHorizontal x w₂ → S.ishiharaKonishiT x w₁ w₂ = 0
  /-- Vanishing of `S(w, U)` for all `w`. -/
  ishiharaKonishiS_U : ∀ (x : M) (w : TangentSpace I x), S.ishiharaKonishiS x w (S.U x) = 0
  /-- Vanishing of `T(w, V)` for all `w`. -/
  ishiharaKonishiT_V : ∀ (x : M) (w : TangentSpace I x), S.ishiharaKonishiT x w (S.V x) = 0

theorem isKorkmazNormal_iff :
    S.IsKorkmazNormal ↔
      (∀ (x : M) (w₁ w₂ : TangentSpace I x),
        S.IsHorizontal x w₁ → S.IsHorizontal x w₂ → S.ishiharaKonishiS x w₁ w₂ = 0) ∧
      (∀ (x : M) (w₁ w₂ : TangentSpace I x),
        S.IsHorizontal x w₁ → S.IsHorizontal x w₂ → S.ishiharaKonishiT x w₁ w₂ = 0) ∧
      (∀ (x : M) (w : TangentSpace I x), S.ishiharaKonishiS x w (S.U x) = 0) ∧
      (∀ (x : M) (w : TangentSpace I x), S.ishiharaKonishiT x w (S.V x) = 0) :=
  ⟨fun h ↦ ⟨h.ishiharaKonishiS_horiz, h.ishiharaKonishiT_horiz, h.ishiharaKonishiS_U,
    h.ishiharaKonishiT_V⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every Ishihara–Konishi normal structure is Korkmaz normal. -/
theorem IsIshiharaKonishiNormal.toKorkmazNormal {S : ComplexAlmostContactMetricStructure I M}
    (h : S.IsIshiharaKonishiNormal) : S.IsKorkmazNormal where
  ishiharaKonishiS_horiz x w₁ w₂ _ _ := h.ishiharaKonishiS_eq_zero x w₁ w₂
  ishiharaKonishiT_horiz x w₁ w₂ _ _ := h.ishiharaKonishiT_eq_zero x w₁ w₂
  ishiharaKonishiS_U x w := h.ishiharaKonishiS_eq_zero x w (S.U x)
  ishiharaKonishiT_V x w := h.ishiharaKonishiT_eq_zero x w (S.V x)

end TensorDerivatives

end ComplexAlmostContactMetricStructure

/-! ### Smooth Flat Witness on `EuclideanSpace ℝ (Fin 6)` -/

section FlatWitness

private abbrev E6 := EuclideanSpace ℝ (Fin 6)

private def flatJ6CLM : E6 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![-v 3, v 2, -v 1, v 0, v 5, -v 4]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private def flatG6CLM : E6 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![-v 1, v 0, v 3, -v 2, 0, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private theorem flatJ6CLM_apply (v : E6) (i : Fin 6) :
    flatJ6CLM v i = ![-v 3, v 2, -v 1, v 0, v 5, -v 4] i := rfl
private theorem flatG6CLM_apply (v : E6) (i : Fin 6) :
    flatG6CLM v i = ![-v 1, v 0, v 3, -v 2, 0, 0] i := rfl

private theorem flatJ6CLM_sq (v : E6) : flatJ6CLM (flatJ6CLM v) = -v := by
  ext i; fin_cases i <;> simp [flatJ6CLM_apply]

private theorem inner_flatJ6CLM (w₁ w₂ : E6) :
    inner ℝ (flatJ6CLM w₁) (flatJ6CLM w₂) = inner ℝ w₁ w₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six, flatJ6CLM_apply]
  ring

private theorem flatG6CLM_sq (v : E6) :
    flatG6CLM (flatG6CLM v) =
      -v + inner ℝ v (EuclideanSpace.single (4 : Fin 6) 1) • EuclideanSpace.single (4 : Fin 6) 1 +
        inner ℝ v (-flatJ6CLM (EuclideanSpace.single (4 : Fin 6) 1)) •
          (-flatJ6CLM (EuclideanSpace.single (4 : Fin 6) 1)) := by
  have hnegJ : -flatJ6CLM (EuclideanSpace.single (4 : Fin 6) 1) =
      EuclideanSpace.single (5 : Fin 6) 1 := by ext i; fin_cases i <;> simp [flatJ6CLM_apply]
  rw [hnegJ]; simp only [EuclideanSpace.inner_single_right, one_mul]
  ext i; fin_cases i <;> simp [flatG6CLM_apply]

private theorem inner_flatG6CLM_right (w₁ w₂ : E6) :
    inner ℝ w₁ (flatG6CLM w₂) = -inner ℝ (flatG6CLM w₁) w₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six, flatG6CLM_apply]
  ring

private theorem flatG6CLM_J (v : E6) : flatG6CLM (flatJ6CLM v) = -flatJ6CLM (flatG6CLM v) := by
  ext i; fin_cases i <;> simp [flatG6CLM_apply, flatJ6CLM_apply]

/-- The standard flat complex almost contact metric structure on `EuclideanSpace ℝ (Fin 6)`,
with constant `U = e₄`, `V = e₅`, `J(x) = (-x₃, x₂, -x₁, x₀, x₅, -x₄)`, and
`G(x) = (-x₁, x₀, x₃, -x₂, 0, 0)`. -/
def standardFlatComplexAlmostContactR6 :
    ComplexAlmostContactMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))
      (EuclideanSpace ℝ (Fin 6)) where
  J _ := flatJ6CLM.toLinearMap
  G _ := flatG6CLM.toLinearMap
  U _ := EuclideanSpace.single (4 : Fin 6) 1
  contMDiff_J_apply X hX :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun x : E6 ↦ flatJ6CLM (X x))).2
      (flatJ6CLM.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X)).1 hX))
  contMDiff_G_apply X hX :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun x : E6 ↦ flatG6CLM (X x))).2
      (flatG6CLM.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X)).1 hX))
  contMDiff_U :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun _ : E6 ↦ EuclideanSpace.single (4 : Fin 6) (1 : ℝ))).2 contDiff_const
  J_sq _ := flatJ6CLM_sq
  inner_J_J _ := inner_flatJ6CLM
  inner_U_U _ := by
    change inner ℝ (EuclideanSpace.single (4 : Fin 6) (1 : ℝ)) (EuclideanSpace.single 4 1) = 1
    simp
  G_sq _ := flatG6CLM_sq
  G_J _ := flatG6CLM_J
  G_U _ := by
    change flatG6CLM (EuclideanSpace.single (4 : Fin 6) 1) = 0
    ext i; fin_cases i <;> simp [flatG6CLM_apply]
  inner_G_right _ := inner_flatG6CLM_right

private theorem covDerivU_standardFlatR6 (x : E6) (w : TangentSpace 𝓘(ℝ, E6) x) :
    standardFlatComplexAlmostContactR6.covDerivU x w = 0 := by
  let u : E6 := w
  have h := leviCivitaConnection_eq_fderiv_model_space (F := E6) (x := x)
    (V := fun _ : E6 ↦ EuclideanSpace.single (4 : Fin 6) (1 : ℝ))
    (differentiableAt_const (x := x) (EuclideanSpace.single (4 : Fin 6) (1 : ℝ))) u
  apply (tangentSpaceCastModel 𝓘(ℝ, E6) x).injective
  rw [ComplexAlmostContactMetricStructure.covDerivU_def, map_zero]
  change tangentSpaceCastModel 𝓘(ℝ, E6) x
    (leviCivitaConnection 𝓘(ℝ, E6) E6 (fun _ : E6 ↦ EuclideanSpace.single (4 : Fin 6) (1 : ℝ)) x
      ((tangentSpaceCastModel 𝓘(ℝ, E6) x).symm u)) = 0
  simp

private theorem covDerivG_standardFlatR6 (x : E6) (w y : TangentSpace 𝓘(ℝ, E6) x) :
    standardFlatComplexAlmostContactR6.covDerivG x w y = 0 := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E6) E6 ∞ y
  let Y' : E6 → E6 := fun z ↦ Y z; let u : E6 := w
  have hY' : DifferentiableAt ℝ Y' x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := Y)).1 hY).differentiable (by simp) x
  have h1 := leviCivitaConnection_eq_fderiv_model_space (F := E6)
    (V := fun z : E6 ↦ flatG6CLM (Y z)) (flatG6CLM.differentiableAt.comp x hY') u
  have h2 := leviCivitaConnection_eq_fderiv_model_space (F := E6) (V := Y) hY' u
  apply (tangentSpaceCastModel 𝓘(ℝ, E6) x).injective
  rw [standardFlatComplexAlmostContactR6.covDerivG_apply hY x w, map_sub, map_zero]
  change tangentSpaceCastModel 𝓘(ℝ, E6) x (leviCivitaConnection 𝓘(ℝ, E6) E6
      (fun z : E6 ↦ flatG6CLM (Y z)) x ((tangentSpaceCastModel 𝓘(ℝ, E6) x).symm u)) -
    flatG6CLM (tangentSpaceCastModel 𝓘(ℝ, E6) x
      (leviCivitaConnection 𝓘(ℝ, E6) E6 Y x ((tangentSpaceCastModel 𝓘(ℝ, E6) x).symm u))) = 0
  rw [h1, h2]
  change (fderiv ℝ (flatG6CLM ∘ Y') x) u - flatG6CLM ((fderiv ℝ Y' x) u) = 0
  rw [fderiv_comp x flatG6CLM.differentiableAt hY', flatG6CLM.fderiv,
    ContinuousLinearMap.comp_apply, sub_self]

/-- Negative witness: the flat complex almost contact metric structure on `ℝ⁶` is not a complex
contact metric structure. -/
theorem not_isComplexContactMetric_standardFlatComplexAlmostContactR6 :
    ¬ standardFlatComplexAlmostContactR6.IsComplexContactMetric := by
  intro h
  let e₀ : TangentSpace 𝓘(ℝ, E6) (0 : E6) := EuclideanSpace.single 0 1
  let e₁ : TangentSpace 𝓘(ℝ, E6) (0 : E6) := EuclideanSpace.single 1 1
  have h0 := h.extDerivU_eq (0 : E6) e₁ e₀
  have hdu : standardFlatComplexAlmostContactR6.extDerivU (0 : E6) e₁ e₀ = 0 := by
    rw [ComplexAlmostContactMetricStructure.extDerivU_def,
      ComplexAlmostContactMetricStructure.covDerivUForm_def,
      ComplexAlmostContactMetricStructure.covDerivUForm_def,
      covDerivU_standardFlatR6, covDerivU_standardFlatR6]; simp
  have hsig : ∀ w, standardFlatComplexAlmostContactR6.sigma (0 : E6) w = 0 := fun w ↦ by
    rw [ComplexAlmostContactMetricStructure.sigma_def, covDerivU_standardFlatR6, inner_zero_left]
  rw [hdu, wedgeForm_def, hsig, hsig] at h0
  have hG0 : standardFlatComplexAlmostContactR6.G (0 : E6) e₀ = e₁ := by
    change flatG6CLM (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1
    ext i; fin_cases i <;> simp [flatG6CLM_apply]
  have h1 : inner ℝ e₁ e₁ = 1 := by
    change inner ℝ (EuclideanSpace.single (1 : Fin 6) (1 : ℝ)) (EuclideanSpace.single 1 1) = 1
    simp
  rw [hG0, h1] at h0; linarith

/-- Negative witness: the flat complex almost contact metric structure on `ℝ⁶` is not Korkmaz
normal (and hence not Ishihara–Konishi normal). -/
theorem not_isKorkmazNormal_standardFlatComplexAlmostContactR6 :
    ¬ standardFlatComplexAlmostContactR6.IsKorkmazNormal := by
  intro h
  let e₀ : TangentSpace 𝓘(ℝ, E6) (0 : E6) := EuclideanSpace.single 0 1
  let e₁ : TangentSpace 𝓘(ℝ, E6) (0 : E6) := EuclideanSpace.single 1 1
  let e₂ : TangentSpace 𝓘(ℝ, E6) (0 : E6) := EuclideanSpace.single 2 1
  have hhoriz : ∀ k : Fin 6, k ≠ 4 → k ≠ 5 →
      standardFlatComplexAlmostContactR6.IsHorizontal (0 : E6)
        (EuclideanSpace.single k 1 : TangentSpace 𝓘(ℝ, E6) (0 : E6)) := by
    intro k hk4 hk5; refine ⟨?_, ?_⟩
    · change inner ℝ (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single 4 1) = 0
      simp [EuclideanSpace.inner_single_right, hk4.symm]
    · change inner ℝ (EuclideanSpace.single k (1 : ℝ)) (-flatJ6CLM (EuclideanSpace.single 4 1)) = 0
      have hV : -flatJ6CLM (EuclideanSpace.single (4 : Fin 6) 1) =
          EuclideanSpace.single (5 : Fin 6) 1 := by ext i; fin_cases i <;> simp [flatJ6CLM_apply]
      rw [hV]; simp [EuclideanSpace.inner_single_right, hk5.symm]
  have he1 : standardFlatComplexAlmostContactR6.IsHorizontal (0 : E6) e₁ :=
    hhoriz 1 (by decide) (by decide)
  have he0 : standardFlatComplexAlmostContactR6.IsHorizontal (0 : E6) e₀ :=
    hhoriz 0 (by decide) (by decide)
  have hS := h.ishiharaKonishiS_horiz (0 : E6) e₁ e₀ he1 he0
  have hsig : ∀ w, standardFlatComplexAlmostContactR6.sigma (0 : E6) w = 0 := fun w ↦ by
    rw [ComplexAlmostContactMetricStructure.sigma_def, covDerivU_standardFlatR6, inner_zero_left]
  rw [ComplexAlmostContactMetricStructure.ishiharaKonishiS_def,
    ComplexAlmostContactMetricStructure.nijenhuisG_def,
    covDerivG_standardFlatR6, covDerivG_standardFlatR6, covDerivG_standardFlatR6,
    covDerivG_standardFlatR6, he1.2, he0.2, hsig, hsig, hsig, hsig] at hS
  have hG0 : standardFlatComplexAlmostContactR6.G (0 : E6) e₀ = e₁ := by
    change flatG6CLM (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1
    ext i; fin_cases i <;> simp [flatG6CLM_apply]
  have hH0 : standardFlatComplexAlmostContactR6.H (0 : E6) e₀ = e₂ := by
    change flatG6CLM (flatJ6CLM (EuclideanSpace.single 0 1)) = EuclideanSpace.single 2 1
    ext i; fin_cases i <;> simp [flatG6CLM_apply, flatJ6CLM_apply]
  have h1 : inner ℝ e₁ e₁ = 1 := by
    change inner ℝ (EuclideanSpace.single (1 : Fin 6) (1 : ℝ)) (EuclideanSpace.single 1 1) = 1
    simp
  have h12 : inner ℝ e₁ e₂ = 0 := by
    change inner ℝ (EuclideanSpace.single (1 : Fin 6) (1 : ℝ)) (EuclideanSpace.single 2 1) = 0
    simp [EuclideanSpace.inner_single_right]
  rw [hG0, hH0, h1, h12] at hS
  simp only [map_zero, sub_zero, add_zero, zero_add, zero_smul, smul_zero, mul_zero, mul_one] at hS
  have h4 := congrArg (fun v : E6 ↦ v 4) hS
  change ((2 : ℝ) • EuclideanSpace.single (4 : Fin 6) (1 : ℝ)) 4 = 0 at h4
  simp at h4

end FlatWitness

end TauCeti.Manifold
