module

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Algebra.Lie.Normed
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.BiInvariant

/-!
# Metric Lie Algebras, Left-Invariant Curvature, and Milnor's 3D Unimodular Structure Theorem

Algebraic Riemannian geometry of finite-dimensional real metric Lie algebras, bridge to
left-invariant Riemannian metrics in `TauCeti`, and Milnor's structure theorem for 3D unimodular
metric Lie algebras. We build on `PaperLib.NormedLieRing` via `LieAlgebra.InnerProductLieAlgebra`
to prevent typeclass diamonds between `NormedAddCommGroup`/`InnerProductSpace` and
`LieRing`/`LieAlgebra`.

## Main declarations

* `LieAlgebra.InnerProductLieAlgebra`, `LieAlgebra.metricLeviCivita`,
  `LieAlgebra.inner_metricLeviCivita`, `LieAlgebra.metricLeviCivita_sub_swap`,
  `LieAlgebra.inner_metricLeviCivita_add`, `LieAlgebra.eq_metricLeviCivita_iff`,
  `LieAlgebra.map_metricLeviCivita`.
* `LieAlgebra.eulerArnoldDrift`, `LieAlgebra.inner_eulerArnoldDrift`,
  `LieAlgebra.norm_sq_eq_of_hasDerivAt_neg_eulerArnoldDrift`,
  `LieAlgebra.norm_eq_of_hasDerivAt_neg_eulerArnoldDrift`.
* `LieAlgebra.metricCurvature`, `LieAlgebra.metricCurvature_cyclic_eq_zero`,
  `LieAlgebra.inner_metricCurvature_swap_pairs`, `LieAlgebra.metricSectionalNum`,
  `LieAlgebra.metricRicci`, `LieAlgebra.metricRicci_symm`.
* `CovariantDerivative.IsLeviCivitaConnection.apply_mulInvariantVectorField_eq_metricLeviCivita`,
  `curvatureOperator_mulInvariantVectorField_eq_metricCurvature`,
  `curvatureTensor_mulInvariantVectorField_eq_metricCurvature`,
  `ricciTensor_mulInvariantVectorField_eq_metricRicci`.
* `LieAlgebra.IsMilnorBasis`, `LieAlgebra.exists_isMilnorBasis_of_isUnimodular`,
  `LieAlgebra.milnorMu`, `LieAlgebra.IsMilnorBasis.metricLeviCivita_zero_one`,
  `LieAlgebra.IsMilnorBasis.metricSectionalNum_zero_one`,
  `LieAlgebra.IsMilnorBasis.metricRicci_zero_zero`,
  `LieAlgebra.IsMilnorBasis.hasDerivAt_neg_eulerArnoldDrift_iff`.
* `LieAlgebra.Milnor3`, `LieAlgebra.Milnor3.isMilnorBasis`, `LieAlgebra.AffineLineProdReal`,
  `LieAlgebra.AffineLineProdReal.not_isUnimodular`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

/-- A diamond-free inner product Lie algebra over `𝕜`, extending `PaperLib.NormedLieAlgebra` and
`InnerProductSpace` over a common `PaperLib.NormedLieRing`. -/
class InnerProductLieAlgebra (𝕜 : Type*) [RCLike 𝕜] (L : Type*) [PaperLib.NormedLieRing L]
    extends PaperLib.NormedLieAlgebra 𝕜 L, InnerProductSpace 𝕜 L

section MetricLieAlgebra

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The algebraic Levi-Civita connection $\nabla_X Y$ of a finite-dimensional real metric Lie
algebra, defined via Riesz representation of the Koszul functional. -/
def metricLeviCivita (X Y : L) : L :=
  (InnerProductSpace.toDual ℝ L).symm
    (LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ (⟪⁅X, Y⁆, Z⟫ - ⟪⁅Y, Z⁆, X⟫ + ⟪⁅Z, X⁆, Y⟫) / 2
        map_add' := fun Z₁ Z₂ ↦ by
          simp only [inner_add_right, lie_add, add_lie, inner_add_left]; ring
        map_smul' := fun c Z ↦ by
          simp only [real_inner_smul_right, lie_smul, smul_lie, real_inner_smul_left,
            RingHom.id_apply]; ring })

/-- Definitional unfolding of `LieAlgebra.metricLeviCivita`. -/
theorem metricLeviCivita_def (X Y : L) :
    metricLeviCivita X Y =
      (InnerProductSpace.toDual ℝ L).symm
        (LinearMap.toContinuousLinearMap
          { toFun := fun Z ↦ (⟪⁅X, Y⁆, Z⟫ - ⟪⁅Y, Z⁆, X⟫ + ⟪⁅Z, X⁆, Y⟫) / 2
            map_add' := fun Z₁ Z₂ ↦ by
              simp only [inner_add_right, lie_add, add_lie, inner_add_left]; ring
            map_smul' := fun c Z ↦ by
              simp only [real_inner_smul_right, lie_smul, smul_lie, real_inner_smul_left,
                RingHom.id_apply]; ring }) :=
  rfl

/-- The algebraic Koszul formula:
$\langle \nabla_X Y, Z \rangle = \frac{1}{2}(\langle [X, Y], Z \rangle - \langle [Y, Z], X \rangle +
\langle [Z, X], Y \rangle)$. -/
theorem inner_metricLeviCivita (X Y Z : L) :
    ⟪metricLeviCivita X Y, Z⟫ = (⟪⁅X, Y⁆, Z⟫ - ⟪⁅Y, Z⁆, X⟫ + ⟪⁅Z, X⁆, Y⟫) / 2 := by
  rw [metricLeviCivita_def, InnerProductSpace.toDual_symm_apply]; rfl

/-- Cleared-denominator algebraic Koszul formula. -/
theorem two_mul_inner_metricLeviCivita (X Y Z : L) :
    2 * ⟪metricLeviCivita X Y, Z⟫ = ⟪⁅X, Y⁆, Z⟫ - ⟪⁅Y, Z⁆, X⟫ + ⟪⁅Z, X⁆, Y⟫ := by
  rw [inner_metricLeviCivita]; ring

/-- Characterization of `metricLeviCivita X Y` by the Koszul inner product identity. -/
theorem eq_metricLeviCivita_iff (X Y W : L) :
    W = metricLeviCivita X Y ↔
      ∀ Z : L, 2 * ⟪W, Z⟫ = ⟪⁅X, Y⁆, Z⟫ - ⟪⁅Y, Z⁆, X⟫ + ⟪⁅Z, X⁆, Y⟫ := by
  refine ⟨fun h Z ↦ h ▸ two_mul_inner_metricLeviCivita X Y Z, fun h ↦ ?_⟩
  refine ext_inner_right ℝ fun Z ↦ ?_
  linarith [h Z, two_mul_inner_metricLeviCivita X Y Z]

@[simp]
theorem metricLeviCivita_add_left (X₁ X₂ Y : L) :
    metricLeviCivita (X₁ + X₂) Y = metricLeviCivita X₁ Y + metricLeviCivita X₂ Y := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  simp only [inner_add_left, inner_metricLeviCivita, add_lie, lie_add, inner_add_right]; ring

@[simp]
theorem metricLeviCivita_add_right (X Y₁ Y₂ : L) :
    metricLeviCivita X (Y₁ + Y₂) = metricLeviCivita X Y₁ + metricLeviCivita X Y₂ := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  simp only [inner_add_left, inner_metricLeviCivita, add_lie, lie_add, inner_add_right]; ring

@[simp]
theorem metricLeviCivita_smul_left (c : ℝ) (X Y : L) :
    metricLeviCivita (c • X) Y = c • metricLeviCivita X Y := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  simp only [real_inner_smul_left, inner_metricLeviCivita, smul_lie, lie_smul,
    real_inner_smul_right]; ring

@[simp]
theorem metricLeviCivita_smul_right (c : ℝ) (X Y : L) :
    metricLeviCivita X (c • Y) = c • metricLeviCivita X Y := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  simp only [real_inner_smul_left, inner_metricLeviCivita, smul_lie, lie_smul,
    real_inner_smul_right]; ring

@[simp]
theorem metricLeviCivita_zero_left (Y : L) : metricLeviCivita (0 : L) Y = 0 := by
  simpa only [zero_smul] using metricLeviCivita_smul_left (0 : ℝ) (0 : L) Y

@[simp]
theorem metricLeviCivita_zero_right (X : L) : metricLeviCivita X (0 : L) = 0 := by
  simpa only [zero_smul] using metricLeviCivita_smul_right (0 : ℝ) X (0 : L)

@[simp]
theorem metricLeviCivita_neg_left (X Y : L) :
    metricLeviCivita (-X) Y = -metricLeviCivita X Y := by
  simpa only [neg_one_smul] using metricLeviCivita_smul_left (-1 : ℝ) X Y

@[simp]
theorem metricLeviCivita_neg_right (X Y : L) :
    metricLeviCivita X (-Y) = -metricLeviCivita X Y := by
  simpa only [neg_one_smul] using metricLeviCivita_smul_right (-1 : ℝ) X Y

@[simp]
theorem metricLeviCivita_sub_left (X₁ X₂ Y : L) :
    metricLeviCivita (X₁ - X₂) Y = metricLeviCivita X₁ Y - metricLeviCivita X₂ Y := by
  rw [sub_eq_add_neg, metricLeviCivita_add_left, metricLeviCivita_neg_left, ← sub_eq_add_neg]

@[simp]
theorem metricLeviCivita_sub_right (X Y₁ Y₂ : L) :
    metricLeviCivita X (Y₁ - Y₂) = metricLeviCivita X Y₁ - metricLeviCivita X Y₂ := by
  rw [sub_eq_add_neg, metricLeviCivita_add_right, metricLeviCivita_neg_right, ← sub_eq_add_neg]

/-- Torsion-freeness of the algebraic Levi-Civita connection:
$\nabla_X Y - \nabla_Y X = [X, Y]$. -/
theorem metricLeviCivita_sub_swap (X Y : L) :
    metricLeviCivita X Y - metricLeviCivita Y X = ⁅X, Y⁆ := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  rw [inner_sub_left, inner_metricLeviCivita, inner_metricLeviCivita, ← lie_skew X Y,
    ← lie_skew X Z, ← lie_skew Y Z]
  simp only [inner_neg_left]; ring

/-- Metric compatibility of the algebraic Levi-Civita connection:
$\langle \nabla_X Y, Z \rangle + \langle Y, \nabla_X Z \rangle = 0$. -/
theorem inner_metricLeviCivita_add (X Y Z : L) :
    ⟪metricLeviCivita X Y, Z⟫ + ⟪Y, metricLeviCivita X Z⟫ = 0 := by
  rw [real_inner_comm (metricLeviCivita X Z) Y, inner_metricLeviCivita, inner_metricLeviCivita,
    ← lie_skew Y Z, ← lie_skew X Y, ← lie_skew X Z]
  simp only [inner_neg_left]; ring

/-- Uniqueness of the algebraic Levi-Civita connection from torsion-freeness and metric
compatibility. -/
theorem eq_metricLeviCivita_of_torsionFree_of_metricCompatible (U : L → L → L)
    (htor : ∀ X Y, U X Y - U Y X = ⁅X, Y⁆)
    (hmet : ∀ X Y Z, ⟪U X Y, Z⟫ + ⟪Y, U X Z⟫ = 0) (X Y : L) :
    U X Y = metricLeviCivita X Y := by
  rw [eq_metricLeviCivita_iff]; intro Z
  have h1 := hmet X Y Z; have h2 := hmet Y Z X; have h3 := hmet Z X Y
  have t1 : ⟪U X Y, Z⟫ - ⟪U Y X, Z⟫ = ⟪⁅X, Y⁆, Z⟫ := by rw [← inner_sub_left, htor]
  have t2 : ⟪U Y Z, X⟫ - ⟪U Z Y, X⟫ = ⟪⁅Y, Z⁆, X⟫ := by rw [← inner_sub_left, htor]
  have t3 : ⟪U Z X, Y⟫ - ⟪U X Z, Y⟫ = ⟪⁅Z, X⁆, Y⟫ := by rw [← inner_sub_left, htor]
  rw [real_inner_comm (U X Z) Y] at h1
  rw [real_inner_comm (U Y X) Z] at h2
  rw [real_inner_comm (U Z Y) X] at h3
  linarith

/-- Equivariance of `metricLeviCivita` under isometric Lie algebra equivalences. -/
theorem map_metricLeviCivita {L₂ : Type*} [PaperLib.NormedLieRing L₂] [InnerProductLieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂) (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆) (X Y : L) :
    e (metricLeviCivita X Y) = metricLeviCivita (e X) (e Y) := by
  rw [eq_metricLeviCivita_iff]; intro Z
  obtain ⟨W, rfl⟩ := e.surjective Z
  rw [e.inner_map_map, two_mul_inner_metricLeviCivita, ← he X Y, ← he Y W, ← he W X,
    e.inner_map_map, e.inner_map_map, e.inner_map_map]

/-! ### Euler--Arnold Drift and Norm Conservation -/

/-- The Euler--Arnold geodesic drift $B(u) \coloneqq \nabla_u u$ on a metric Lie algebra. -/
def eulerArnoldDrift (u : L) : L := metricLeviCivita u u

/-- Definitional unfolding of `LieAlgebra.eulerArnoldDrift`. -/
theorem eulerArnoldDrift_def (u : L) : eulerArnoldDrift u = metricLeviCivita u u := rfl

/-- Characterization of the Euler--Arnold drift:
$\langle B(u), v \rangle = \langle [v, u], u \rangle$. -/
theorem inner_eulerArnoldDrift (u v : L) : ⟪eulerArnoldDrift u, v⟫ = ⟪⁅v, u⁆, u⟫ := by
  rw [eulerArnoldDrift_def, inner_metricLeviCivita, lie_self, inner_zero_left, ← lie_skew v u,
    inner_neg_left]; ring

/-- Orthogonality of the Euler--Arnold drift: $\langle B(u), u \rangle = 0$. -/
@[simp]
theorem inner_eulerArnoldDrift_self (u : L) : ⟪eulerArnoldDrift u, u⟫ = 0 := by
  rw [inner_eulerArnoldDrift, lie_self, inner_zero_left]

@[simp]
theorem eulerArnoldDrift_zero : eulerArnoldDrift (0 : L) = 0 := by
  rw [eulerArnoldDrift_def, metricLeviCivita_zero_left]

theorem eulerArnoldDrift_smul (c : ℝ) (u : L) :
    eulerArnoldDrift (c • u) = c ^ 2 • eulerArnoldDrift u := by
  rw [eulerArnoldDrift_def, metricLeviCivita_smul_left, metricLeviCivita_smul_right, smul_smul,
    ← sq, eulerArnoldDrift_def]

/-- Norm-squared conservation along $\dot{u}(t) = -\nabla_{u(t)} u(t)$. -/
theorem norm_sq_eq_of_hasDerivAt_neg_eulerArnoldDrift {u : ℝ → L}
    (hu : ∀ t : ℝ, HasDerivAt u (-(eulerArnoldDrift (u t))) t) (t : ℝ) :
    ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ ⟪u r, u r⟫) 0 s := fun s ↦ by
    have h := (hu s).inner ℝ (hu s)
    have h1 : ⟪u s, -(eulerArnoldDrift (u s))⟫ = 0 := by
      rw [inner_neg_right, real_inner_comm (eulerArnoldDrift (u s)), inner_eulerArnoldDrift_self,
        neg_zero]
    have h2 : ⟪-(eulerArnoldDrift (u s)), u s⟫ = 0 := by
      rw [inner_neg_left, inner_eulerArnoldDrift_self, neg_zero]
    rwa [h1, h2, add_zero] at h
  simpa only [real_inner_self_eq_norm_sq] using
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0

/-- Norm conservation along $\dot{u}(t) = -\nabla_{u(t)} u(t)$. -/
theorem norm_eq_of_hasDerivAt_neg_eulerArnoldDrift {u : ℝ → L}
    (hu : ∀ t : ℝ, HasDerivAt u (-(eulerArnoldDrift (u t))) t) (t : ℝ) :
    ‖u t‖ = ‖u 0‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_sq_eq_of_hasDerivAt_neg_eulerArnoldDrift hu t)

/-! ### Algebraic Riemann, Sectional, and Ricci Curvature -/

/-- The algebraic Riemann curvature operator
$R(X, Y) Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z$, matching `TauCeti`'s
Lee sign convention. -/
def metricCurvature (X Y Z : L) : L :=
  metricLeviCivita X (metricLeviCivita Y Z) - metricLeviCivita Y (metricLeviCivita X Z) -
    metricLeviCivita ⁅X, Y⁆ Z

/-- Definitional unfolding of `LieAlgebra.metricCurvature`. -/
theorem metricCurvature_def (X Y Z : L) :
    metricCurvature X Y Z =
      metricLeviCivita X (metricLeviCivita Y Z) - metricLeviCivita Y (metricLeviCivita X Z) -
        metricLeviCivita ⁅X, Y⁆ Z :=
  rfl

theorem metricCurvature_add_first (X₁ X₂ Y Z : L) :
    metricCurvature (X₁ + X₂) Y Z = metricCurvature X₁ Y Z + metricCurvature X₂ Y Z := by
  simp only [metricCurvature_def, metricLeviCivita_add_left, metricLeviCivita_add_right, add_lie]
  abel

theorem metricCurvature_smul_first (c : ℝ) (X Y Z : L) :
    metricCurvature (c • X) Y Z = c • metricCurvature X Y Z := by
  simp only [metricCurvature_def, metricLeviCivita_smul_left, metricLeviCivita_smul_right, smul_lie,
    smul_sub]

/-- Antisymmetry in the first two slots: $R(X, Y) Z = -R(Y, X) Z$. -/
theorem metricCurvature_swap (X Y Z : L) :
    metricCurvature X Y Z = -metricCurvature Y X Z := by
  simp only [metricCurvature_def, ← lie_skew X Y, metricLeviCivita_neg_left]; abel

@[simp]
theorem metricCurvature_self (X Z : L) : metricCurvature X X Z = 0 := by
  simp only [metricCurvature_def, lie_self, metricLeviCivita_zero_left, sub_self]

/-- Skew-symmetry in the last two slots:
$\langle R(X, Y) Z, W \rangle + \langle Z, R(X, Y) W \rangle = 0$. -/
theorem inner_metricCurvature_add (X Y Z W : L) :
    ⟪metricCurvature X Y Z, W⟫ + ⟪Z, metricCurvature X Y W⟫ = 0 := by
  simp only [metricCurvature_def, inner_sub_left, inner_sub_right]
  linarith [inner_metricLeviCivita_add X (metricLeviCivita Y Z) W,
    inner_metricLeviCivita_add Y Z (metricLeviCivita X W),
    inner_metricLeviCivita_add Y (metricLeviCivita X Z) W,
    inner_metricLeviCivita_add X Z (metricLeviCivita Y W),
    inner_metricLeviCivita_add ⁅X, Y⁆ Z W]

/-- Skew-symmetry in the last two slots:
$\langle R(X, Y) Z, W \rangle = -\langle R(X, Y) W, Z \rangle$. -/
theorem inner_metricCurvature_swap_right (X Y Z W : L) :
    ⟪metricCurvature X Y Z, W⟫ = -⟪metricCurvature X Y W, Z⟫ := by
  have h := inner_metricCurvature_add X Y Z W
  rw [real_inner_comm (metricCurvature X Y W) Z] at h; linarith

/-- First Bianchi identity: $R(X, Y) Z + R(Y, Z) X + R(Z, X) Y = 0$. -/
theorem metricCurvature_cyclic_eq_zero (X Y Z : L) :
    metricCurvature X Y Z + metricCurvature Y Z X + metricCurvature Z X Y = 0 := by
  have htor (A B C : L) :
      metricLeviCivita A (metricLeviCivita B C) - metricLeviCivita A (metricLeviCivita C B) =
        metricLeviCivita A ⁅B, C⁆ := by
    rw [← metricLeviCivita_sub_right, metricLeviCivita_sub_swap]
  have hsum : metricCurvature X Y Z + metricCurvature Y Z X + metricCurvature Z X Y =
      (metricLeviCivita X ⁅Y, Z⁆ - metricLeviCivita ⁅Y, Z⁆ X) +
      (metricLeviCivita Y ⁅Z, X⁆ - metricLeviCivita ⁅Z, X⁆ Y) +
      (metricLeviCivita Z ⁅X, Y⁆ - metricLeviCivita ⁅X, Y⁆ Z) := by
    rw [← htor X Y Z, ← htor Y Z X, ← htor Z X Y,
      metricCurvature_def, metricCurvature_def, metricCurvature_def]; abel
  rw [hsum, metricLeviCivita_sub_swap, metricLeviCivita_sub_swap, metricLeviCivita_sub_swap,
    lie_jacobi]

/-- Pair-interchange symmetry: $\langle R(X, Y) Z, W \rangle = \langle R(Z, W) X, Y \rangle$. -/
theorem inner_metricCurvature_swap_pairs (X Y Z W : L) :
    ⟪metricCurvature X Y Z, W⟫ = ⟪metricCurvature Z W X, Y⟫ := by
  let R : L → L → L → L → ℝ := fun a b c d ↦ ⟪metricCurvature a b c, d⟫
  have hfirst (a b c d : L) : R a b c d = -R b a c d := by
    simp only [R, metricCurvature_swap a b, inner_neg_left]
  have hlast (a b c d : L) : R a b c d = -R a b d c := inner_metricCurvature_swap_right a b c d
  have hbi (a b c d : L) : R a b c d + R b c a d + R c a b d = 0 := by
    simpa only [R, inner_add_left, inner_zero_left] using
      congrArg (fun q ↦ ⟪q, d⟫) (metricCurvature_cyclic_eq_zero a b c)
  have h₁ := hbi X Y Z W; have h₂ := hbi Y X W Z
  have h₃ := hbi Z W X Y; have h₄ := hbi Y Z W X
  rw [hfirst Y X W Z, hlast X Y W Z] at h₂
  rw [hlast W X Z Y, hfirst W X Y Z, hlast X Z W Y, hfirst X Z Y W] at h₃
  rw [hlast Y Z W X, hlast Z W Y X, hlast W Y Z X] at h₄
  dsimp only [R] at h₁ h₂ h₃ h₄ ⊢; linarith

/-- The sectional curvature numerator $\langle R(X, Y) Y, X \rangle$, matching `TauCeti`'s
`CovariantDerivative.sectionalCurvature`. -/
def metricSectionalNum (X Y : L) : ℝ := ⟪metricCurvature X Y Y, X⟫

/-- Definitional unfolding of `LieAlgebra.metricSectionalNum`. -/
theorem metricSectionalNum_def (X Y : L) :
    metricSectionalNum X Y = ⟪metricCurvature X Y Y, X⟫ := rfl

/-- Symmetry of the sectional curvature numerator. -/
theorem metricSectionalNum_comm (X Y : L) :
    metricSectionalNum X Y = metricSectionalNum Y X := by
  rw [metricSectionalNum_def, metricSectionalNum_def, metricCurvature_swap X Y, inner_neg_left,
    inner_metricCurvature_swap_right, neg_neg]

@[simp]
theorem metricSectionalNum_self (X : L) : metricSectionalNum X X = 0 := by
  rw [metricSectionalNum_def, metricCurvature_self, inner_zero_left]

/-- The algebraic Ricci bilinear form $\mathrm{Ric}(X, Y) = \mathrm{tr}(W \mapsto R(W, X) Y)$,
matching `TauCeti`'s `CovariantDerivative.ricciTensor`. -/
def metricRicci (X Y : L) : ℝ :=
  LinearMap.trace ℝ L
    { toFun := fun W ↦ metricCurvature W X Y
      map_add' := fun W₁ W₂ ↦ metricCurvature_add_first W₁ W₂ X Y
      map_smul' := fun c W ↦ metricCurvature_smul_first c W X Y }

/-- Definitional unfolding of `LieAlgebra.metricRicci`. -/
theorem metricRicci_def (X Y : L) :
    metricRicci X Y =
      LinearMap.trace ℝ L
        { toFun := fun W ↦ metricCurvature W X Y
          map_add' := fun W₁ W₂ ↦ metricCurvature_add_first W₁ W₂ X Y
          map_smul' := fun c W ↦ metricCurvature_smul_first c W X Y } :=
  rfl

/-- Orthonormal-basis trace formula for `metricRicci`. -/
theorem metricRicci_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) (X Y : L) :
    metricRicci X Y = ∑ i, ⟪b i, metricCurvature (b i) X Y⟫ := by
  rw [metricRicci_def, LinearMap.trace_eq_sum_inner _ b]; rfl

/-- Diagonal Ricci curvature as a sum of sectional curvature numerators. -/
theorem metricRicci_self_eq_sum_sectionalNum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ L) (X : L) :
    metricRicci X X = ∑ i, metricSectionalNum (b i) X := by
  rw [metricRicci_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [metricSectionalNum_def, real_inner_comm]

/-- Symmetry of the algebraic Ricci tensor: $\mathrm{Ric}(X, Y) = \mathrm{Ric}(Y, X)$. -/
theorem metricRicci_symm (X Y : L) : metricRicci X Y = metricRicci Y X := by
  let b := stdOrthonormalBasis ℝ L
  rw [metricRicci_eq_sum_inner b, metricRicci_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ⟪b i, metricCurvature (b i) X Y⟫ = ⟪metricCurvature (b i) X Y, b i⟫ := real_inner_comm _ _
    _ = ⟪metricCurvature Y (b i) (b i), X⟫ := inner_metricCurvature_swap_pairs (b i) X Y (b i)
    _ = -⟪metricCurvature (b i) Y (b i), X⟫ := by
      rw [metricCurvature_swap Y (b i), inner_neg_left]
    _ = ⟪b i, metricCurvature (b i) Y X⟫ := by
      rw [inner_metricCurvature_swap_right (b i) Y (b i) X, real_inner_comm (b i)]; ring

end MetricLieAlgebra

end LieAlgebra

/-! ### Manifold Bridge to Left-Invariant Riemannian Metrics in `TauCeti` -/

open Bundle Manifold VectorField
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section GroupLieAlgebraInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 3 G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]

/-- Canonical `PaperLib.NormedLieRing` structure on `TangentSpace I (1 : G)` equipped with a
`RiemannianBundle` metric. -/
@[instance_reducible]
def LieAlgebra.normedLieRingTangentSpaceOne :
    PaperLib.NormedLieRing (TangentSpace I (1 : G)) :=
  let instLie : LieRing (TangentSpace I (1 : G)) := inferInstanceAs (LieRing (GroupLieAlgebra I G))
  let instLieAlg : LieAlgebra ℝ (TangentSpace I (1 : G)) :=
    inferInstanceAs (LieAlgebra ℝ (GroupLieAlgebra I G))
  let instNorm : NormedAddCommGroup (TangentSpace I (1 : G)) := inferInstance
  let instNS : NormedSpace ℝ (TangentSpace I (1 : G)) := inferInstance
  let instFD : FiniteDimensional ℝ (TangentSpace I (1 : G)) :=
    ({ toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      E ≃ₗ[ℝ] TangentSpace I (1 : G)).finiteDimensional
  let B : TangentSpace I (1 : G) →ₗ[ℝ] TangentSpace I (1 : G) →ₗ[ℝ] TangentSpace I (1 : G) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ @Bracket.bracket _ _ instLie.toBracket x y
          map_add' := fun y₁ y₂ ↦ @LieRing.lie_add _ instLie x y₁ y₂
          map_smul' := fun c y ↦ @LieAlgebra.lie_smul _ _ _ _ instLieAlg c x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ @LieRing.add_lie _ instLie x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change @Bracket.bracket _ _ instLie.toBracket (c • x) y =
          c • @Bracket.bracket _ _ instLie.toBracket x y
        exact @smul_lie ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) _ _ _ _ _ _ _ c x y }
  { toNormedAddCommGroup := instNorm
    bracket := instLie.bracket
    add_lie := instLie.add_lie
    lie_add := instLie.lie_add
    lie_self := instLie.lie_self
    leibniz_lie := instLie.leibniz_lie
    exists_norm_lie_le := @PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional
      ℝ (TangentSpace I (1 : G)) (TangentSpace I (1 : G)) _ _ instNorm instNS instFD
      instNorm instNS B }

/-- Canonical `LieAlgebra.InnerProductLieAlgebra ℝ` structure on `TangentSpace I (1 : G)` equipped
with a `RiemannianBundle` metric. -/
@[instance_reducible]
def LieAlgebra.innerProductLieAlgebraTangentSpaceOne :
    @LieAlgebra.InnerProductLieAlgebra ℝ _ (TangentSpace I (1 : G))
      (LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)) :=
  let instIPS : InnerProductSpace ℝ (TangentSpace I (1 : G)) := inferInstance
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun c x y ↦ by
      change ⁅x, c • y⁆ = c • ⁅x, y⁆
      exact @LieAlgebra.lie_smul ℝ (GroupLieAlgebra I G) _ _ _ c x y }

/-- Finite-dimensionality of `TangentSpace I (1 : G)` with its `InnerProductLieAlgebra`
structure. -/
theorem LieAlgebra.finiteDimensionalTangentSpaceOne :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    FiniteDimensional ℝ (TangentSpace I (1 : G)) :=
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  ({ toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    E ≃ₗ[ℝ] TangentSpace I (1 : G)).finiteDimensional

end GroupLieAlgebraInstance

namespace CovariantDerivative.IsLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

section ConnectionBridge

variable [LieGroup I 3 G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}

/-- On any $C^3$ finite-dimensional real Lie group equipped with a $C^1$ left-invariant Riemannian
metric, $\nabla_{X_a} X_b = X_{\nabla_a b}$. -/
theorem apply_mulInvariantVectorField_eq_metricLeviCivita (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (a b : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov (mulInvariantVectorField b) g (mulInvariantVectorField a g) =
      mulInvariantVectorField (LieAlgebra.metricLeviCivita a b) g := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have : ContMDiffMul I 1 G := .of_le (n := 3) (by norm_num)
  refine ext_inner_right ℝ fun w ↦ ?_
  obtain ⟨c, rfl⟩ : ∃ c : TangentSpace I (1 : G), mulInvariantVectorField c g = w :=
    ⟨_, TauCeti.mulInvariantVectorField_mfderiv_inv_mul w⟩
  rw [hcov.inner_apply_mulInvariantVectorField hL, hL, LieAlgebra.inner_metricLeviCivita]

end ConnectionBridge

section CurvatureOperatorBridge

variable [LieGroup I ∞ G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
curvature operator on left-invariant vector fields agrees with `LieAlgebra.metricCurvature`. -/
theorem curvatureOperator_mulInvariantVectorField_eq_metricCurvature
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (a b c : TangentSpace I (1 : G)) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.curvatureOperator (mulInvariantVectorField a) (mulInvariantVectorField b)
        (mulInvariantVectorField c) =
      mulInvariantVectorField (LieAlgebra.metricCurvature a b c) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have happ (u v : TangentSpace I (1 : G)) :
      (fun y ↦ cov (mulInvariantVectorField v) y (mulInvariantVectorField u y)) =
        mulInvariantVectorField (LieAlgebra.metricLeviCivita u v) :=
    funext (hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL u v)
  ext g
  rw [curvatureOperator_apply, happ b c, happ a c, ← mulInvariantVectorField_mlieBracket,
    ← GroupLieAlgebra.bracket_def,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL,
    LieAlgebra.metricCurvature_def]
  simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_sub]; rfl

end CurvatureOperatorBridge

section CurvatureBridge

variable [LieGroup I ∞ G] [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
  [ContMDiffCovariantDerivative cov ∞]

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
pointwise curvature tensor on left-invariant vector fields agrees with
`LieAlgebra.metricCurvature`. -/
theorem curvatureTensor_mulInvariantVectorField_eq_metricCurvature
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (a b c : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.curvatureTensor g (mulInvariantVectorField a g) (mulInvariantVectorField b g)
        (mulInvariantVectorField c g) =
      mulInvariantVectorField (LieAlgebra.metricCurvature a b c) g := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  rw [curvatureTensor_apply cov g (contMDiff_mulInvariantVectorField_infty a)
    (contMDiff_mulInvariantVectorField_infty b) (contMDiff_mulInvariantVectorField_infty c),
    hcov.curvatureOperator_mulInvariantVectorField_eq_metricCurvature hL]

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
Ricci tensor on left-invariant vector fields is constant and equals `LieAlgebra.metricRicci`. -/
theorem ricciTensor_mulInvariantVectorField_eq_metricRicci
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (a b : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.ricciTensor g (mulInvariantVectorField a g) (mulInvariantVectorField b g) =
      LieAlgebra.metricRicci a b := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  let eL : TangentSpace I (1 : G) ≃ₗ[ℝ] TangentSpace I g :=
    { toFun := fun u ↦ mulInvariantVectorField u g
      map_add' := fun u v ↦ by
        simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_add]; rfl
      map_smul' := fun c u ↦ by
        simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_smul, RingHom.id_apply]; rfl
      invFun := fun v ↦ mfderiv I I (g⁻¹ * ·) g v
      left_inv := fun u ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField u g
      right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v }
  let eIso := eL.isometryOfInner fun u v ↦ hL g u v
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  dsimp only
  rw [cov.ricciTensor_eq_sum_inner g (b₀.map eIso), LieAlgebra.metricRicci_eq_sum_inner b₀]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪mulInvariantVectorField (b₀ i) g,
    cov.curvatureTensor g (mulInvariantVectorField (b₀ i) g) (mulInvariantVectorField a g)
      (mulInvariantVectorField b g)⟫ = ⟪b₀ i, LieAlgebra.metricCurvature (b₀ i) a b⟫
  rw [hcov.curvatureTensor_mulInvariantVectorField_eq_metricCurvature hL, hL]

end CurvatureBridge

end CovariantDerivative.IsLeviCivitaConnection

/-! ### Milnor's Structure Theorem for 3D Unimodular Metric Lie Algebras -/

namespace LieAlgebra

section Milnor3D

section Basic

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- An orthonormal basis $(e_0, e_1, e_2)$ is a *Milnor basis* with structure constants
$(l_1, l_2, l_3)$ if $[e_1, e_2] = l_1 e_0$, $[e_2, e_0] = l_2 e_1$, and
$[e_0, e_1] = l_3 e_2$. -/
def IsMilnorBasis (e : OrthonormalBasis (Fin 3) ℝ L) (l₁ l₂ l₃ : ℝ) : Prop :=
  ⁅e 1, e 2⁆ = l₁ • e 0 ∧ ⁅e 2, e 0⁆ = l₂ • e 1 ∧ ⁅e 0, e 1⁆ = l₃ • e 2

/-- Characterization of `LieAlgebra.IsMilnorBasis` by its three cyclic bracket relations. -/
@[simp, grind =]
theorem isMilnorBasis_iff (e : OrthonormalBasis (Fin 3) ℝ L) (l₁ l₂ l₃ : ℝ) :
    IsMilnorBasis e l₁ l₂ l₃ ↔
      ⁅e 1, e 2⁆ = l₁ • e 0 ∧ ⁅e 2, e 0⁆ = l₂ • e 1 ∧ ⁅e 0, e 1⁆ = l₃ • e 2 :=
  Iff.rfl

namespace IsMilnorBasis

variable {e : OrthonormalBasis (Fin 3) ℝ L} {l₁ l₂ l₃ : ℝ}

theorem lie_one_two (h : IsMilnorBasis e l₁ l₂ l₃) : ⁅e 1, e 2⁆ = l₁ • e 0 := h.1

theorem lie_two_zero (h : IsMilnorBasis e l₁ l₂ l₃) : ⁅e 2, e 0⁆ = l₂ • e 1 := h.2.1

theorem lie_zero_one (h : IsMilnorBasis e l₁ l₂ l₃) : ⁅e 0, e 1⁆ = l₃ • e 2 := h.2.2

theorem lie_two_one (h : IsMilnorBasis e l₁ l₂ l₃) : ⁅e 2, e 1⁆ = -l₁ • e 0 := by
  rw [← lie_skew, h.lie_one_two, neg_smul]

theorem lie_zero_two (h : IsMilnorBasis e l₁ l₂ l₃) : ⁅e 0, e 2⁆ = -l₂ • e 1 := by
  rw [← lie_skew, h.lie_two_zero, neg_smul]

theorem lie_one_zero (h : IsMilnorBasis e l₁ l₂ l₃) : ⁅e 1, e 0⁆ = -l₃ • e 2 := by
  rw [← lie_skew, h.lie_zero_one, neg_smul]

/-- Reversing $(e_0, e_1, e_2) \mapsto (e_2, e_1, e_0)$ negates and reverses the parameters. -/
theorem reverse_params (h : IsMilnorBasis e l₁ l₂ l₃) :
    IsMilnorBasis (e.reindex (Equiv.swap (0 : Fin 3) 2)) (-l₃) (-l₂) (-l₁) := by
  have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  simp only [isMilnorBasis_iff, OrthonormalBasis.reindex_apply, Equiv.symm_swap, h0, h1, h2]
  exact ⟨h.lie_one_zero, h.lie_zero_two, h.lie_two_one⟩

/-- Negating $e_2$ reverses orientation and negates all three structure constants. -/
theorem neg_params (h : IsMilnorBasis e l₁ l₂ l₃) :
    ∃ e' : OrthonormalBasis (Fin 3) ℝ L,
      e' 0 = e 0 ∧ e' 1 = e 1 ∧ e' 2 = -e 2 ∧ IsMilnorBasis e' (-l₁) (-l₂) (-l₃) := by
  let v : Fin 3 → L := ![e 0, e 1, -e 2]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [v, e.inner_eq_ite]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    rw [← e.sum_repr' x, Fin.sum_univ_three]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp [v]⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp [v]⟩))) ?_
    rw [show ⟪e 2, x⟫ • e 2 = (-⟪e 2, x⟫) • (-e 2) by rw [smul_neg, neg_smul, neg_neg]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp [v]⟩)
  let e' := OrthonormalBasis.mk hon hsp
  have h0 : e' 0 = e 0 := by simp [e', OrthonormalBasis.coe_mk, v]
  have h1 : e' 1 = e 1 := by simp [e', OrthonormalBasis.coe_mk, v]
  have h2 : e' 2 = -e 2 := by simp [e', OrthonormalBasis.coe_mk, v]
  refine ⟨e', h0, h1, h2, ?_, ?_, ?_⟩
  · rw [h1, h2, h0, lie_neg, h.lie_one_two, neg_smul]
  · rw [h2, h0, h1, neg_lie, h.lie_two_zero, neg_smul]
  · rw [h0, h1, h2, h.lie_zero_one, neg_smul, smul_neg, neg_neg]

/-- Any metric Lie algebra admitting a Milnor basis is unimodular. -/
theorem isUnimodular (h : IsMilnorBasis e l₁ l₂ l₃) : IsUnimodular ℝ L := by
  rw [isUnimodular_iff]; intro x
  rw [LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]
  have hcoord (i : Fin 3) : ⟪e i, ad ℝ L x (e i)⟫ = 0 := by
    rw [ad_apply, ← e.sum_repr' x, Fin.sum_univ_three, add_lie, add_lie, smul_lie, smul_lie,
      smul_lie]
    fin_cases i <;>
      simp [lie_self, h.lie_zero_one, h.lie_zero_two, h.lie_one_zero, h.lie_one_two,
        h.lie_two_zero, h.lie_two_one, e.inner_eq_ite, real_inner_smul_right, inner_add_right]
  simp only [hcoord, add_zero]

end IsMilnorBasis

private def basisCross (b : OrthonormalBasis (Fin 3) ℝ L) (u v : L) : L :=
  (⟪u, b 1⟫ * ⟪v, b 2⟫ - ⟪u, b 2⟫ * ⟪v, b 1⟫) • b 0 +
  (⟪u, b 2⟫ * ⟪v, b 0⟫ - ⟪u, b 0⟫ * ⟪v, b 2⟫) • b 1 +
  (⟪u, b 0⟫ * ⟪v, b 1⟫ - ⟪u, b 1⟫ * ⟪v, b 0⟫) • b 2

private theorem inner_basisCross (b : OrthonormalBasis (Fin 3) ℝ L) (w u v : L) :
    ⟪w, basisCross b u v⟫ =
      ⟪w, b 0⟫ * (⟪u, b 1⟫ * ⟪v, b 2⟫ - ⟪u, b 2⟫ * ⟪v, b 1⟫) +
      ⟪w, b 1⟫ * (⟪u, b 2⟫ * ⟪v, b 0⟫ - ⟪u, b 0⟫ * ⟪v, b 2⟫) +
      ⟪w, b 2⟫ * (⟪u, b 0⟫ * ⟪v, b 1⟫ - ⟪u, b 1⟫ * ⟪v, b 0⟫) := by
  simp only [basisCross, inner_add_right, real_inner_smul_right]; ring

private theorem inner_basisCross_norm_sq (b : OrthonormalBasis (Fin 3) ℝ L) (u v : L) :
    ⟪basisCross b u v, basisCross b u v⟫ = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  have hinner (x y : L) : ⟪x, y⟫ =
      ⟪x, b 0⟫ * ⟪y, b 0⟫ + ⟪x, b 1⟫ * ⟪y, b 1⟫ + ⟪x, b 2⟫ * ⟪y, b 2⟫ := by
    have h := b.sum_inner_mul_inner x y
    rw [Fin.sum_univ_three] at h
    simpa only [real_inner_comm (b _)] using h.symm
  have hcoord (k : Fin 3) : ⟪basisCross b u v, b k⟫ = ⟪b k, basisCross b u v⟫ :=
    real_inner_comm _ _
  rw [hinner (basisCross b u v) (basisCross b u v), hinner u u, hinner v v, hinner u v]
  simp only [hcoord, inner_basisCross, b.inner_eq_ite]
  norm_num; ring

end Basic

section FiniteDim3D

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Milnor's structure theorem for 3D unimodular metric Lie algebras.** Every three-dimensional
unimodular finite-dimensional real metric Lie algebra admits an orthonormal Milnor basis
$(e_0, e_1, e_2)$ with structure constants $l_1 \ge l_2 \ge l_3$ and $0 \le l_2$. -/
theorem exists_isMilnorBasis_of_isUnimodular (hdim : Module.finrank ℝ L = 3)
    [IsUnimodular ℝ L] :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ L) (l₁ l₂ l₃ : ℝ),
      l₂ ≤ l₁ ∧ l₃ ≤ l₂ ∧ 0 ≤ l₂ ∧ IsMilnorBasis e l₁ l₂ l₃ := by
  let b := (stdOrthonormalBasis ℝ L).reindex (finCongr hdim)
  let T : L →ₗ[ℝ] L :=
    { toFun := fun x ↦ ⟪x, b 0⟫ • ⁅b 1, b 2⁆ + ⟪x, b 1⟫ • ⁅b 2, b 0⁆ + ⟪x, b 2⟫ • ⁅b 0, b 1⁆
      map_add' := fun x y ↦ by simp only [inner_add_left, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_add, smul_smul] }
  have hT0 : T (b 0) = ⁅b 1, b 2⁆ := by simp [T, b.inner_eq_ite]
  have hT1 : T (b 1) = ⁅b 2, b 0⁆ := by simp [T, b.inner_eq_ite]
  have hT2 : T (b 2) = ⁅b 0, b 1⁆ := by simp [T, b.inner_eq_ite]
  have hTcross (u v : L) : ⁅u, v⁆ = T (basisCross b u v) := by
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
    simp only [Fin.sum_univ_three, real_inner_comm (b _), add_lie, lie_add, smul_lie, lie_smul,
      lie_self, smul_zero, add_zero, zero_add, basisCross, map_add, map_smul, hT0, hT1, hT2]
    rw [← lie_skew (b 0) (b 1), ← lie_skew (b 1) (b 2), ← lie_skew (b 2) (b 0)]; module
  have htr (k : Fin 3) : ∑ i : Fin 3, ⟪b i, ⁅b k, b i⁆⟫ = 0 := by
    have ht := trace_ad_eq_zero ℝ L (b k)
    rw [LinearMap.trace_eq_sum_inner _ b] at ht
    simpa only [ad_apply] using ht
  have hsym01 : ⟪T (b 0), b 1⟫ = ⟪b 0, T (b 1)⟫ := by
    have h := htr 2
    rw [Fin.sum_univ_three, lie_self, inner_zero_right, add_zero, ← lie_skew (b 2) (b 1),
      inner_neg_right, real_inner_comm ⁅b 1, b 2⁆ (b 1)] at h
    rw [hT0, hT1]; linarith
  have hsym12 : ⟪T (b 1), b 2⟫ = ⟪b 1, T (b 2)⟫ := by
    have h := htr 0
    rw [Fin.sum_univ_three, lie_self, inner_zero_right, zero_add, ← lie_skew (b 0) (b 2),
      inner_neg_right, real_inner_comm ⁅b 2, b 0⁆ (b 2)] at h
    rw [hT1, hT2]; linarith
  have hsym20 : ⟪T (b 2), b 0⟫ = ⟪b 2, T (b 0)⟫ := by
    have h := htr 1
    rw [Fin.sum_univ_three, lie_self, inner_zero_right, ← lie_skew (b 1) (b 0),
      inner_neg_right, real_inner_comm ⁅b 0, b 1⁆ (b 0)] at h
    rw [hT2, hT0]; linarith
  have hTsymm : T.IsSymmetric := by
    intro x y
    rw [← b.sum_repr' x, ← b.sum_repr' y]
    simp only [Fin.sum_univ_three, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (T (b 0)) (b 1), hsym01,
      real_inner_comm (T (b 1)) (b 2), hsym12,
      real_inner_comm (T (b 2)) (b 0), hsym20,
      real_inner_comm (T (b 0)) (b 0), real_inner_comm (T (b 1)) (b 1),
      real_inner_comm (T (b 2)) (b 2),
      real_inner_comm (T (b 0)) (b 2), real_inner_comm (T (b 1)) (b 0),
      real_inner_comm (T (b 2)) (b 1)]
  let e₀ := hTsymm.eigenvectorBasis hdim
  let ν := hTsymm.eigenvalues hdim
  have hanti := hTsymm.eigenvalues_antitone hdim
  have heig (i : Fin 3) : T (e₀ i) = ν i • e₀ i := hTsymm.apply_eigenvectorBasis hdim i
  let δ : ℝ := ⟪e₀ 0, basisCross b (e₀ 1) (e₀ 2)⟫
  have hcross12 : basisCross b (e₀ 1) (e₀ 2) = δ • e₀ 0 := by
    rw [← e₀.sum_repr' (basisCross b (e₀ 1) (e₀ 2)), Fin.sum_univ_three]
    have hc1 : ⟪e₀ 1, basisCross b (e₀ 1) (e₀ 2)⟫ = 0 := by rw [inner_basisCross]; ring
    have hc2 : ⟪e₀ 2, basisCross b (e₀ 1) (e₀ 2)⟫ = 0 := by rw [inner_basisCross]; ring
    simp [δ, hc1, hc2]
  have hcross20 : basisCross b (e₀ 2) (e₀ 0) = δ • e₀ 1 := by
    rw [← e₀.sum_repr' (basisCross b (e₀ 2) (e₀ 0)), Fin.sum_univ_three]
    have hc0 : ⟪e₀ 0, basisCross b (e₀ 2) (e₀ 0)⟫ = 0 := by rw [inner_basisCross]; ring
    have hc1 : ⟪e₀ 1, basisCross b (e₀ 2) (e₀ 0)⟫ = δ := by
      dsimp only [δ]; rw [inner_basisCross, inner_basisCross]; ring
    have hc2 : ⟪e₀ 2, basisCross b (e₀ 2) (e₀ 0)⟫ = 0 := by rw [inner_basisCross]; ring
    simp [hc0, hc1, hc2]
  have hcross01 : basisCross b (e₀ 0) (e₀ 1) = δ • e₀ 2 := by
    rw [← e₀.sum_repr' (basisCross b (e₀ 0) (e₀ 1)), Fin.sum_univ_three]
    have hc0 : ⟪e₀ 0, basisCross b (e₀ 0) (e₀ 1)⟫ = 0 := by rw [inner_basisCross]; ring
    have hc1 : ⟪e₀ 1, basisCross b (e₀ 0) (e₀ 1)⟫ = 0 := by rw [inner_basisCross]; ring
    have hc2 : ⟪e₀ 2, basisCross b (e₀ 0) (e₀ 1)⟫ = δ := by
      dsimp only [δ]; rw [inner_basisCross, inner_basisCross]; ring
    simp [hc0, hc1, hc2]
  have hδsq : δ ^ 2 = 1 := by
    have hnorm := inner_basisCross_norm_sq b (e₀ 1) (e₀ 2)
    rw [hcross12, real_inner_smul_left, real_inner_smul_right, e₀.inner_eq_one 0,
      e₀.inner_eq_one 1, e₀.inner_eq_one 2, e₀.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)] at hnorm
    nlinarith
  have hm0 : IsMilnorBasis e₀ (δ * ν 0) (δ * ν 1) (δ * ν 2) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hTcross, hcross12, hcross20, hcross01, map_smul, heig,
      smul_smul]
  have hm1 : ∃ e₁ : OrthonormalBasis (Fin 3) ℝ L, IsMilnorBasis e₁ (ν 0) (ν 1) (ν 2) := by
    rcases sq_eq_one_iff.mp hδsq with hδ1 | hδm1
    · exact ⟨e₀, by simpa only [hδ1, one_mul] using hm0⟩
    · obtain ⟨e₁, -, -, -, he₁⟩ :=
        (by simpa only [hδm1, neg_one_mul] using hm0 :
          IsMilnorBasis e₀ (-ν 0) (-ν 1) (-ν 2)).neg_params
      exact ⟨e₁, by simpa only [neg_neg] using he₁⟩
  obtain ⟨e₁, he₁⟩ := hm1
  have hν01 := hanti (by decide : (0 : Fin 3) ≤ 1)
  have hν12 := hanti (by decide : (1 : Fin 3) ≤ 2)
  by_cases hnonneg : 0 ≤ ν 1
  · exact ⟨e₁, ν 0, ν 1, ν 2, hν01, hν12, hnonneg, he₁⟩
  · exact ⟨e₁.reindex (Equiv.swap (0 : Fin 3) 2), -ν 2, -ν 1, -ν 0,
      by linarith, by linarith, by linarith, he₁.reverse_params⟩

/-! ### Exact Koszul Connection, Curvature, Ricci, and Euler--Arnold Formulas -/

/-- Milnor connection parameters $\mu_i = \frac{1}{2}(l_1 + l_2 + l_3) - l_i$. -/
def milnorMu (l₁ l₂ l₃ : ℝ) (i : Fin 3) : ℝ :=
  ![(l₂ + l₃ - l₁) / 2, (l₃ + l₁ - l₂) / 2, (l₁ + l₂ - l₃) / 2] i

/-- Definitional unfolding of `LieAlgebra.milnorMu`. -/
theorem milnorMu_def (l₁ l₂ l₃ : ℝ) (i : Fin 3) :
    milnorMu l₁ l₂ l₃ i = ![(l₂ + l₃ - l₁) / 2, (l₃ + l₁ - l₂) / 2, (l₁ + l₂ - l₃) / 2] i :=
  rfl

@[simp] theorem milnorMu_zero (l₁ l₂ l₃ : ℝ) : milnorMu l₁ l₂ l₃ 0 = (l₂ + l₃ - l₁) / 2 := rfl

@[simp] theorem milnorMu_one (l₁ l₂ l₃ : ℝ) : milnorMu l₁ l₂ l₃ 1 = (l₃ + l₁ - l₂) / 2 := rfl

@[simp] theorem milnorMu_two (l₁ l₂ l₃ : ℝ) : milnorMu l₁ l₂ l₃ 2 = (l₁ + l₂ - l₃) / 2 := rfl

namespace IsMilnorBasis

variable {e : OrthonormalBasis (Fin 3) ℝ L} {l₁ l₂ l₃ : ℝ}

omit [FiniteDimensional ℝ L] in
private theorem eq_of_inner_basis (w₁ w₂ : L) (hw : ∀ k : Fin 3, ⟪w₁, e k⟫ = ⟪w₂, e k⟫) :
    w₁ = w₂ := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [← e.sum_repr' z, Fin.sum_univ_three]
  simp only [inner_add_right, real_inner_smul_right, hw]

/-- Diagonal Koszul formula in a Milnor basis: $\nabla_{e_i} e_i = 0$. -/
theorem metricLeviCivita_self (h : IsMilnorBasis e l₁ l₂ l₃) (i : Fin 3) :
    metricLeviCivita (e i) (e i) = 0 := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [inner_metricLeviCivita, lie_self, inner_zero_left, ← lie_skew (e k) (e i), inner_neg_left]
  fin_cases i <;> fin_cases k <;>
    simp [lie_self, h.lie_zero_one, h.lie_zero_two, h.lie_one_zero, h.lie_one_two,
      h.lie_two_zero, h.lie_two_one, e.inner_eq_ite, real_inner_smul_left]

private theorem metricLeviCivita_off_diag {i j m : Fin 3}
    {c : ℝ} (hc : 2 * ⟪metricLeviCivita (e i) (e j), e m⟫ = 2 * c)
    (hz : ∀ k : Fin 3, k ≠ m → ⟪⁅e i, e j⁆, e k⟫ = 0 ∧
      ⟪⁅e j, e k⁆, e i⟫ = 0 ∧ ⟪⁅e k, e i⁆, e j⟫ = 0) :
    metricLeviCivita (e i) (e j) = c • e m := by
  refine eq_of_inner_basis (e := e) _ _ fun k ↦ ?_
  rw [real_inner_smul_left]
  by_cases hkm : k = m
  · subst hkm; rw [e.inner_eq_one, mul_one]; linarith
  · obtain ⟨h1, h2, h3⟩ := hz k hkm
    rw [inner_metricLeviCivita, h1, h2, h3, e.inner_eq_zero (Ne.symm hkm)]; ring

theorem metricLeviCivita_zero_one (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricLeviCivita (e 0) (e 1) = milnorMu l₁ l₂ l₃ 0 • e 2 :=
  metricLeviCivita_off_diag
    (by
      rw [two_mul_inner_metricLeviCivita, h.lie_zero_one, h.lie_one_two, h.lie_two_zero]
      simp [real_inner_smul_left]; ring)
    fun k hk ↦ by
      fin_cases k
      · exact ⟨by simp [h.lie_zero_one, real_inner_smul_left, e.inner_eq_ite],
          by simp [h.lie_one_zero, real_inner_smul_left, e.inner_eq_ite], by simp⟩
      · exact ⟨by simp [h.lie_zero_one, real_inner_smul_left, e.inner_eq_ite], by simp,
          by simp [h.lie_one_zero, real_inner_smul_left, e.inner_eq_ite]⟩
      · exact absurd rfl hk

theorem metricLeviCivita_zero_two (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricLeviCivita (e 0) (e 2) = -(milnorMu l₁ l₂ l₃ 0) • e 1 :=
  metricLeviCivita_off_diag
    (by
      rw [two_mul_inner_metricLeviCivita, h.lie_zero_two, h.lie_two_one, h.lie_one_zero]
      simp [real_inner_smul_left]; ring)
    fun k hk ↦ by
      fin_cases k
      · exact ⟨by simp [h.lie_zero_two, real_inner_smul_left, e.inner_eq_ite],
          by simp [h.lie_two_zero, real_inner_smul_left, e.inner_eq_ite], by simp⟩
      · exact absurd rfl hk
      · exact ⟨by simp [h.lie_zero_two, real_inner_smul_left, e.inner_eq_ite], by simp,
          by simp [h.lie_two_zero, real_inner_smul_left, e.inner_eq_ite]⟩

theorem metricLeviCivita_one_two (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricLeviCivita (e 1) (e 2) = milnorMu l₁ l₂ l₃ 1 • e 0 :=
  metricLeviCivita_off_diag
    (by
      rw [two_mul_inner_metricLeviCivita, h.lie_one_two, h.lie_two_zero, h.lie_zero_one]
      simp [real_inner_smul_left]; ring)
    fun k hk ↦ by
      fin_cases k
      · exact absurd rfl hk
      · exact ⟨by simp [h.lie_one_two, real_inner_smul_left, e.inner_eq_ite],
          by simp [h.lie_two_one, real_inner_smul_left, e.inner_eq_ite], by simp⟩
      · exact ⟨by simp [h.lie_one_two, real_inner_smul_left, e.inner_eq_ite], by simp,
          by simp [h.lie_two_one, real_inner_smul_left, e.inner_eq_ite]⟩

theorem metricLeviCivita_one_zero (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricLeviCivita (e 1) (e 0) = -(milnorMu l₁ l₂ l₃ 1) • e 2 := by
  rw [show metricLeviCivita (e 1) (e 0) = metricLeviCivita (e 0) (e 1) - ⁅e 0, e 1⁆ by
      rw [← metricLeviCivita_sub_swap (e 0) (e 1)]; abel,
    h.metricLeviCivita_zero_one, h.lie_zero_one, ← sub_smul]
  congr 1; simp only [milnorMu_zero, milnorMu_one]; ring

theorem metricLeviCivita_two_zero (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricLeviCivita (e 2) (e 0) = milnorMu l₁ l₂ l₃ 2 • e 1 := by
  rw [show metricLeviCivita (e 2) (e 0) = metricLeviCivita (e 0) (e 2) - ⁅e 0, e 2⁆ by
      rw [← metricLeviCivita_sub_swap (e 0) (e 2)]; abel,
    h.metricLeviCivita_zero_two, h.lie_zero_two, neg_smul, neg_smul, sub_neg_eq_add,
    ← neg_smul, ← add_smul]
  congr 1; simp only [milnorMu_zero, milnorMu_two]; ring

theorem metricLeviCivita_two_one (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricLeviCivita (e 2) (e 1) = -(milnorMu l₁ l₂ l₃ 2) • e 0 := by
  rw [show metricLeviCivita (e 2) (e 1) = metricLeviCivita (e 1) (e 2) - ⁅e 1, e 2⁆ by
      rw [← metricLeviCivita_sub_swap (e 1) (e 2)]; abel,
    h.metricLeviCivita_one_two, h.lie_one_two, ← sub_smul]
  congr 1; simp only [milnorMu_one, milnorMu_two]; ring

/-- In a Milnor basis, $R(e_i, e_j) e_k = 0$ whenever $i, j, k$ are pairwise distinct. -/
theorem metricCurvature_eq_zero_of_distinct (h : IsMilnorBasis e l₁ l₂ l₃) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    metricCurvature (e i) (e j) (e k) = 0 := by
  rw [metricCurvature_def]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals dsimp at hij hjk hki ⊢
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hki
    | (try rw [h.lie_zero_one]) ; (try rw [h.lie_zero_two]) ; (try rw [h.lie_one_zero])
      (try rw [h.lie_one_two]) ; (try rw [h.lie_two_zero]) ; (try rw [h.lie_two_one])
      (try rw [h.metricLeviCivita_zero_one]) ; (try rw [h.metricLeviCivita_zero_two])
      (try rw [h.metricLeviCivita_one_zero]) ; (try rw [h.metricLeviCivita_one_two])
      (try rw [h.metricLeviCivita_two_zero]) ; (try rw [h.metricLeviCivita_two_one])
      simp only [metricLeviCivita_smul_left, metricLeviCivita_smul_right, h.metricLeviCivita_self,
        smul_zero, sub_self]

/-- Exact curvature tensor $R(e_0, e_1) e_1$ in a Milnor basis. -/
theorem metricCurvature_zero_one_one (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricCurvature (e 0) (e 1) (e 1) =
      (milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 2 + milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 2 -
        milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 1) • e 0 := by
  rw [metricCurvature_def, h.metricLeviCivita_self 1, metricLeviCivita_zero_right,
    h.metricLeviCivita_zero_one, metricLeviCivita_smul_right, h.metricLeviCivita_one_two,
    h.lie_zero_one, metricLeviCivita_smul_left, h.metricLeviCivita_two_one, smul_smul, smul_smul,
    zero_sub, ← neg_smul, ← sub_smul]
  congr 1; simp only [milnorMu_zero, milnorMu_one, milnorMu_two]; ring

/-- Exact curvature tensor $R(e_1, e_2) e_2$ in a Milnor basis. -/
theorem metricCurvature_one_two_two (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricCurvature (e 1) (e 2) (e 2) =
      (milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 0 + milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 0 -
        milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 2) • e 1 := by
  rw [metricCurvature_def, h.metricLeviCivita_self 2, metricLeviCivita_zero_right,
    h.metricLeviCivita_one_two, metricLeviCivita_smul_right, h.metricLeviCivita_two_zero,
    h.lie_one_two, metricLeviCivita_smul_left, h.metricLeviCivita_zero_two, smul_smul, smul_smul,
    zero_sub, ← neg_smul, ← sub_smul]
  congr 1; simp only [milnorMu_zero, milnorMu_one, milnorMu_two]; ring

/-- Exact curvature tensor $R(e_2, e_0) e_0$ in a Milnor basis. -/
theorem metricCurvature_two_zero_zero (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricCurvature (e 2) (e 0) (e 0) =
      (milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 1 + milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 1 -
        milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 0) • e 2 := by
  rw [metricCurvature_def, h.metricLeviCivita_self 0, metricLeviCivita_zero_right,
    h.metricLeviCivita_two_zero, metricLeviCivita_smul_right, h.metricLeviCivita_zero_one,
    h.lie_two_zero, metricLeviCivita_smul_left, h.metricLeviCivita_one_zero, smul_smul, smul_smul,
    zero_sub, ← neg_smul, ← sub_smul]
  congr 1; simp only [milnorMu_zero, milnorMu_one, milnorMu_two]; ring

/-- Sectional curvature $K(e_0, e_1) = \mu_1 \mu_3 + \mu_2 \mu_3 - \mu_1 \mu_2$. -/
theorem metricSectionalNum_zero_one (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricSectionalNum (e 0) (e 1) =
      milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 2 + milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 2 -
        milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 1 := by
  rw [metricSectionalNum_def, h.metricCurvature_zero_one_one, real_inner_smul_left,
    e.inner_eq_one 0, mul_one]

/-- Sectional curvature $K(e_1, e_2) = \mu_2 \mu_1 + \mu_3 \mu_1 - \mu_2 \mu_3$. -/
theorem metricSectionalNum_one_two (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricSectionalNum (e 1) (e 2) =
      milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 0 + milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 0 -
        milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 2 := by
  rw [metricSectionalNum_def, h.metricCurvature_one_two_two, real_inner_smul_left,
    e.inner_eq_one 1, mul_one]

/-- Sectional curvature $K(e_2, e_0) = \mu_3 \mu_2 + \mu_1 \mu_2 - \mu_3 \mu_1$. -/
theorem metricSectionalNum_two_zero (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricSectionalNum (e 2) (e 0) =
      milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 1 + milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 1 -
        milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 0 := by
  rw [metricSectionalNum_def, h.metricCurvature_two_zero_zero, real_inner_smul_left,
    e.inner_eq_one 2, mul_one]

/-- A Milnor basis diagonalizes the Ricci tensor: $\mathrm{Ric}(e_i, e_j) = 0$ for $i \ne j$. -/
theorem metricRicci_eq_zero_of_ne (h : IsMilnorBasis e l₁ l₂ l₃) {i j : Fin 3} (hij : i ≠ j) :
    metricRicci (e i) (e j) = 0 := by
  rw [metricRicci_eq_sum_inner e]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; rw [metricCurvature_self, inner_zero_right]
  · by_cases hkj : k = j
    · subst hkj
      have hz : ⟪metricCurvature (e k) (e i) (e k), e k⟫ = 0 := by
        have had := inner_metricCurvature_add (e k) (e i) (e k) (e k)
        rw [real_inner_comm (metricCurvature (e k) (e i) (e k)) (e k)] at had; linarith
      rw [real_inner_comm, hz]
    · rw [h.metricCurvature_eq_zero_of_distinct hki hij (Ne.symm hkj), inner_zero_right]

/-- Diagonal Ricci curvature $\mathrm{Ric}(e_0, e_0) = 2 \mu_2 \mu_3$. -/
theorem metricRicci_zero_zero (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricRicci (e 0) (e 0) = 2 * milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 2 := by
  rw [metricRicci_self_eq_sum_sectionalNum e, Fin.sum_univ_three, metricSectionalNum_self,
    zero_add, metricSectionalNum_comm (e 1) (e 0), h.metricSectionalNum_zero_one,
    h.metricSectionalNum_two_zero]; ring

/-- Diagonal Ricci curvature $\mathrm{Ric}(e_1, e_1) = 2 \mu_3 \mu_1$. -/
theorem metricRicci_one_one (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricRicci (e 1) (e 1) = 2 * milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 0 := by
  rw [metricRicci_self_eq_sum_sectionalNum e, Fin.sum_univ_three, metricSectionalNum_self,
    add_zero, h.metricSectionalNum_zero_one, metricSectionalNum_comm (e 2) (e 1),
    h.metricSectionalNum_one_two]; ring

/-- Diagonal Ricci curvature $\mathrm{Ric}(e_2, e_2) = 2 \mu_1 \mu_2$. -/
theorem metricRicci_two_two (h : IsMilnorBasis e l₁ l₂ l₃) :
    metricRicci (e 2) (e 2) = 2 * milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 1 := by
  rw [metricRicci_self_eq_sum_sectionalNum e, Fin.sum_univ_three, metricSectionalNum_self,
    add_zero, metricSectionalNum_comm (e 0) (e 2), h.metricSectionalNum_two_zero,
    h.metricSectionalNum_one_two]; ring

/-! ### Euler--Arnold Scalar ODEs in a Milnor Basis -/

/-- First coordinate of the Euler--Arnold drift: $\langle B(u), e_0 \rangle = y z (l_3 - l_2)$. -/
theorem inner_eulerArnoldDrift_zero (h : IsMilnorBasis e l₁ l₂ l₃) (u : L) :
    ⟪eulerArnoldDrift u, e 0⟫ = ⟪u, e 1⟫ * ⟪u, e 2⟫ * (l₃ - l₂) := by
  rw [inner_eulerArnoldDrift]
  have hu : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
    simpa only [Fin.sum_univ_three] using e.sum_repr' u
  nth_rw 1 [← hu]
  simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, h.lie_zero_one, h.lie_zero_two,
    inner_add_left, real_inner_smul_left, real_inner_comm (e _) u]; ring

/-- Second coordinate of the Euler--Arnold drift: $\langle B(u), e_1 \rangle = x z (l_1 - l_3)$. -/
theorem inner_eulerArnoldDrift_one (h : IsMilnorBasis e l₁ l₂ l₃) (u : L) :
    ⟪eulerArnoldDrift u, e 1⟫ = ⟪u, e 0⟫ * ⟪u, e 2⟫ * (l₁ - l₃) := by
  rw [inner_eulerArnoldDrift]
  have hu : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
    simpa only [Fin.sum_univ_three] using e.sum_repr' u
  nth_rw 1 [← hu]
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, h.lie_one_zero, h.lie_one_two,
    inner_add_left, real_inner_smul_left, real_inner_comm (e _) u]; ring

/-- Third coordinate of the Euler--Arnold drift: $\langle B(u), e_2 \rangle = x y (l_2 - l_1)$. -/
theorem inner_eulerArnoldDrift_two (h : IsMilnorBasis e l₁ l₂ l₃) (u : L) :
    ⟪eulerArnoldDrift u, e 2⟫ = ⟪u, e 0⟫ * ⟪u, e 1⟫ * (l₂ - l₁) := by
  rw [inner_eulerArnoldDrift]
  have hu : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
    simpa only [Fin.sum_univ_three] using e.sum_repr' u
  nth_rw 1 [← hu]
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, h.lie_two_zero, h.lie_two_one,
    inner_add_left, real_inner_smul_left, real_inner_comm (e _) u]; ring

/-- Explicit expansion of the Euler--Arnold drift in a Milnor basis. -/
theorem eulerArnoldDrift_eq (h : IsMilnorBasis e l₁ l₂ l₃) (u : L) :
    eulerArnoldDrift u =
      (⟪u, e 1⟫ * ⟪u, e 2⟫ * (l₃ - l₂)) • e 0 +
      (⟪u, e 0⟫ * ⟪u, e 2⟫ * (l₁ - l₃)) • e 1 +
      (⟪u, e 0⟫ * ⟪u, e 1⟫ * (l₂ - l₁)) • e 2 := by
  rw [← e.sum_repr' (eulerArnoldDrift u), Fin.sum_univ_three,
    real_inner_comm (eulerArnoldDrift u) (e 0), h.inner_eulerArnoldDrift_zero,
    real_inner_comm (eulerArnoldDrift u) (e 1), h.inner_eulerArnoldDrift_one,
    real_inner_comm (eulerArnoldDrift u) (e 2), h.inner_eulerArnoldDrift_two]

/-- Equivalence between $\dot{u} = -B(u)$ and the three scalar Euler--Arnold ODEs in a Milnor
basis. -/
theorem hasDerivAt_neg_eulerArnoldDrift_iff (h : IsMilnorBasis e l₁ l₂ l₃) (u : ℝ → L) (t : ℝ) :
    HasDerivAt u (-(eulerArnoldDrift (u t))) t ↔
      HasDerivAt (fun s ↦ ⟪u s, e 0⟫) (-(⟪u t, e 1⟫ * ⟪u t, e 2⟫ * (l₃ - l₂))) t ∧
      HasDerivAt (fun s ↦ ⟪u s, e 1⟫) (-(⟪u t, e 0⟫ * ⟪u t, e 2⟫ * (l₁ - l₃))) t ∧
      HasDerivAt (fun s ↦ ⟪u s, e 2⟫) (-(⟪u t, e 0⟫ * ⟪u t, e 1⟫ * (l₂ - l₁))) t := by
  refine ⟨fun hu ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · simpa only [inner_neg_left, h.inner_eulerArnoldDrift_zero, inner_zero_right, zero_add] using
      hu.inner ℝ (hasDerivAt_const t (e 0))
  · simpa only [inner_neg_left, h.inner_eulerArnoldDrift_one, inner_zero_right, zero_add] using
      hu.inner ℝ (hasDerivAt_const t (e 1))
  · simpa only [inner_neg_left, h.inner_eulerArnoldDrift_two, inner_zero_right, zero_add] using
      hu.inner ℝ (hasDerivAt_const t (e 2))
  · have hsum := ((h0.smul_const (e 0)).add (h1.smul_const (e 1))).add (h2.smul_const (e 2))
    have hfun : (((fun y ↦ ⟪u y, e 0⟫ • e 0) + fun y ↦ ⟪u y, e 1⟫ • e 1) +
        fun y ↦ ⟪u y, e 2⟫ • e 2) = u := by
      ext s; have hs := e.sum_repr' (u s); rw [Fin.sum_univ_three] at hs
      simpa only [Pi.add_apply, real_inner_comm (e _)] using hs
    have hval : -(⟪u t, e 1⟫ * ⟪u t, e 2⟫ * (l₃ - l₂)) • e 0 +
        -(⟪u t, e 0⟫ * ⟪u t, e 2⟫ * (l₁ - l₃)) • e 1 +
        -(⟪u t, e 0⟫ * ⟪u t, e 1⟫ * (l₂ - l₁)) • e 2 = -(eulerArnoldDrift (u t)) := by
      rw [h.eulerArnoldDrift_eq]; simp only [neg_add, neg_smul]
    rwa [hfun, hval] at hsum

end IsMilnorBasis

end FiniteDim3D

end Milnor3D

/-! ### Explicit 3D Unimodular Carrier `Milnor3` and Non-Unimodular Sharpness Witness -/

/-- The canonical three-dimensional unimodular metric Lie algebra on `EuclideanSpace ℝ (Fin 3)`
realizing all six Bianchi--Milnor classes ($\mathrm{SU}(2)$, $\widetilde{E}_2$,
$\widetilde{\mathrm{SL}}_2(\mathbb{R})$, $\mathrm{Sol}_3$, $\mathrm{Nil}_3$, $\mathbb{R}^3$). -/
def Milnor3 (_l₁ _l₂ _l₃ : ℝ) : Type :=
  EuclideanSpace ℝ (Fin 3)

namespace Milnor3

variable {l₁ l₂ l₃ : ℝ}

/-- Underlying Euclidean coordinate vector of an element of `Milnor3 l₁ l₂ l₃`. -/
def toEuclidean (u : Milnor3 l₁ l₂ l₃) : EuclideanSpace ℝ (Fin 3) := u

/-- Construct an element of `Milnor3 l₁ l₂ l₃` from `EuclideanSpace ℝ (Fin 3)`. -/
def ofEuclidean (u : EuclideanSpace ℝ (Fin 3)) : Milnor3 l₁ l₂ l₃ := u

@[ext]
theorem ext {u v : Milnor3 l₁ l₂ l₃} (h : ∀ i : Fin 3, u.toEuclidean i = v.toEuclidean i) :
    u = v :=
  PiLp.ext h

/-- Normed Lie ring structure on `Milnor3 l₁ l₂ l₃`. -/
instance instNormedLieRing : PaperLib.NormedLieRing (Milnor3 l₁ l₂ l₃) :=
  let instN : NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)) := inferInstance
  let br (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![l₁ * (u 1 * v 2 - u 2 * v 1), l₂ * (u 2 * v 0 - u 0 * v 2),
      l₃ * (u 0 * v 1 - u 1 * v 0)]
  let B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ br u v
          map_add' := fun v w ↦ by
            refine PiLp.ext fun i ↦ ?_
            fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
          map_smul' := fun c v ↦ by
            refine PiLp.ext fun i ↦ ?_
            fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
                              dsimp; ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
                          dsimp; ring }
  { toNormedAddCommGroup := instN
    bracket := fun u v ↦ ofEuclidean (br u.toEuclidean v.toEuclidean)
    add_lie := fun u v w ↦ by
      refine ext fun i ↦ ?_
      change (br (u.toEuclidean + v.toEuclidean) w.toEuclidean) i =
        (br u.toEuclidean w.toEuclidean) i + (br v.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_add := fun u v w ↦ by
      refine ext fun i ↦ ?_
      change (br u.toEuclidean (v.toEuclidean + w.toEuclidean)) i =
        (br u.toEuclidean v.toEuclidean) i + (br u.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_self := fun u ↦ by
      refine ext fun i ↦ ?_
      change (br u.toEuclidean u.toEuclidean) i = 0
      fin_cases i <;> · dsimp [br]; ring
    leibniz_lie := fun u v w ↦ by
      refine ext fun i ↦ ?_
      change (br u.toEuclidean (br v.toEuclidean w.toEuclidean)) i =
        (br (br u.toEuclidean v.toEuclidean) w.toEuclidean) i +
        (br v.toEuclidean (br u.toEuclidean w.toEuclidean)) i
      fin_cases i <;> · dsimp [br]; ring
    exists_norm_lie_le := PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B }

/-- Inner product Lie algebra structure on `Milnor3 l₁ l₂ l₃`. -/
instance instInnerProductLieAlgebra : InnerProductLieAlgebra ℝ (Milnor3 l₁ l₂ l₃) :=
  let instIPS : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 3)) := inferInstance
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun c u v ↦ by
      refine ext fun i ↦ ?_
      fin_cases i
      · change l₁ * (u.toEuclidean 1 * (c * v.toEuclidean 2) -
            u.toEuclidean 2 * (c * v.toEuclidean 1)) =
          c * (l₁ * (u.toEuclidean 1 * v.toEuclidean 2 - u.toEuclidean 2 * v.toEuclidean 1))
        ring
      · change l₂ * (u.toEuclidean 2 * (c * v.toEuclidean 0) -
            u.toEuclidean 0 * (c * v.toEuclidean 2)) =
          c * (l₂ * (u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2))
        ring
      · change l₃ * (u.toEuclidean 0 * (c * v.toEuclidean 1) -
            u.toEuclidean 1 * (c * v.toEuclidean 0)) =
          c * (l₃ * (u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0))
        ring }

/-- Canonical linear isometry between `Milnor3 l₁ l₂ l₃` and `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanEquiv (l₁ l₂ l₃ : ℝ) : Milnor3 l₁ l₂ l₃ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := toEuclidean, invFun := ofEuclidean, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Milnor3 l₁ l₂ l₃ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).isometryOfInner fun _ _ ↦ rfl

/-- Finite-dimensionality of `Milnor3 l₁ l₂ l₃`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (Milnor3 l₁ l₂ l₃) :=
  (euclideanEquiv l₁ l₂ l₃).symm.toLinearEquiv.finiteDimensional

/-- Nontriviality of `Milnor3 l₁ l₂ l₃`. -/
instance instNontrivial : Nontrivial (Milnor3 l₁ l₂ l₃) :=
  inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 3)))

@[simp]
theorem toEuclidean_smul (c : ℝ) (u : Milnor3 l₁ l₂ l₃) (i : Fin 3) :
    (c • u).toEuclidean i = c * u.toEuclidean i := rfl

@[simp]
theorem toEuclidean_lie_zero (u v : Milnor3 l₁ l₂ l₃) :
    (⁅u, v⁆ : Milnor3 l₁ l₂ l₃).toEuclidean 0 =
      l₁ * (u.toEuclidean 1 * v.toEuclidean 2 - u.toEuclidean 2 * v.toEuclidean 1) := rfl

@[simp]
theorem toEuclidean_lie_one (u v : Milnor3 l₁ l₂ l₃) :
    (⁅u, v⁆ : Milnor3 l₁ l₂ l₃).toEuclidean 1 =
      l₂ * (u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2) := rfl

@[simp]
theorem toEuclidean_lie_two (u v : Milnor3 l₁ l₂ l₃) :
    (⁅u, v⁆ : Milnor3 l₁ l₂ l₃).toEuclidean 2 =
      l₃ * (u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0) := rfl

/-- The standard orthonormal basis of `Milnor3 l₁ l₂ l₃`. -/
def orthonormalBasis (l₁ l₂ l₃ : ℝ) : OrthonormalBasis (Fin 3) ℝ (Milnor3 l₁ l₂ l₃) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map (euclideanEquiv l₁ l₂ l₃).symm

@[simp]
theorem toEuclidean_orthonormalBasis (l₁ l₂ l₃ : ℝ) (i j : Fin 3) :
    (orthonormalBasis l₁ l₂ l₃ i).toEuclidean j = if j = i then 1 else 0 := by
  rw [orthonormalBasis, OrthonormalBasis.map_apply]
  change (EuclideanSpace.basisFun (Fin 3) ℝ i) j = if j = i then 1 else 0
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]

/-- The standard orthonormal basis of `Milnor3 l₁ l₂ l₃` is a Milnor basis. -/
theorem isMilnorBasis (l₁ l₂ l₃ : ℝ) :
    IsMilnorBasis (orthonormalBasis l₁ l₂ l₃) l₁ l₂ l₃ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine ext fun i ↦ ?_
      fin_cases i <;> simp

/-- Every `Milnor3 l₁ l₂ l₃` is unimodular. -/
instance instIsUnimodular : IsUnimodular ℝ (Milnor3 l₁ l₂ l₃) :=
  (isMilnorBasis l₁ l₂ l₃).isUnimodular

/-- Dimension of `Milnor3 l₁ l₂ l₃`. -/
theorem finrank : Module.finrank ℝ (Milnor3 l₁ l₂ l₃) = 3 :=
  (euclideanEquiv l₁ l₂ l₃).toLinearEquiv.finrank_eq.trans
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))

/-- Verification on bi-invariant $\mathrm{SU}(2)$ (`Milnor3 2 2 2`): $K(e_0, e_1) = +1$. -/
theorem su2_metricSectionalNum_zero_one :
    metricSectionalNum (orthonormalBasis 2 2 2 0) (orthonormalBasis 2 2 2 1) = 1 := by
  rw [(isMilnorBasis 2 2 2).metricSectionalNum_zero_one]
  norm_num [milnorMu_zero, milnorMu_one, milnorMu_two]

/-- Verification on bi-invariant $\mathrm{SU}(2)$ (`Milnor3 2 2 2`):
$\mathrm{Ric}(e_0, e_0) = +2$. -/
theorem su2_metricRicci_zero_zero :
    metricRicci (orthonormalBasis 2 2 2 0) (orthonormalBasis 2 2 2 0) = 2 := by
  rw [(isMilnorBasis 2 2 2).metricRicci_zero_zero]
  norm_num [milnorMu_one, milnorMu_two]

end Milnor3

/-- The three-dimensional non-unimodular metric Lie algebra
$\mathfrak{aff}(1, \mathbb{R}) \oplus \mathbb{R}$ on `EuclideanSpace ℝ (Fin 3)`, serving as a
sharpness witness for unimodularity in Milnor's theorem. -/
def AffineLineProdReal : Type :=
  EuclideanSpace ℝ (Fin 3)

namespace AffineLineProdReal

/-- Underlying Euclidean coordinate vector of an element of `AffineLineProdReal`. -/
def toEuclidean (u : AffineLineProdReal) : EuclideanSpace ℝ (Fin 3) := u

/-- Construct an element of `AffineLineProdReal` from `EuclideanSpace ℝ (Fin 3)`. -/
def ofEuclidean (u : EuclideanSpace ℝ (Fin 3)) : AffineLineProdReal := u

@[ext]
theorem ext {u v : AffineLineProdReal} (h : ∀ i : Fin 3, u.toEuclidean i = v.toEuclidean i) :
    u = v :=
  PiLp.ext h

/-- Normed Lie ring structure on `AffineLineProdReal`. -/
instance instNormedLieRing : PaperLib.NormedLieRing AffineLineProdReal :=
  let instN : NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)) := inferInstance
  let br (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![0, u 0 * v 1 - u 1 * v 0, 0]
  let B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ br u v
          map_add' := fun v w ↦ by
            refine PiLp.ext fun i ↦ ?_
            fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
          map_smul' := fun c v ↦ by
            refine PiLp.ext fun i ↦ ?_
            fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
                              dsimp; ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> · simp only [br, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
                          dsimp; ring }
  { toNormedAddCommGroup := instN
    bracket := fun u v ↦ ofEuclidean (br u.toEuclidean v.toEuclidean)
    add_lie := fun u v w ↦ by
      refine ext fun i ↦ ?_
      change (br (u.toEuclidean + v.toEuclidean) w.toEuclidean) i =
        (br u.toEuclidean w.toEuclidean) i + (br v.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_add := fun u v w ↦ by
      refine ext fun i ↦ ?_
      change (br u.toEuclidean (v.toEuclidean + w.toEuclidean)) i =
        (br u.toEuclidean v.toEuclidean) i + (br u.toEuclidean w.toEuclidean) i
      fin_cases i <;> · simp only [br, PiLp.add_apply]; dsimp; ring
    lie_self := fun u ↦ by
      refine ext fun i ↦ ?_
      change (br u.toEuclidean u.toEuclidean) i = 0
      fin_cases i
      · rfl
      · change u.toEuclidean 0 * u.toEuclidean 1 - u.toEuclidean 1 * u.toEuclidean 0 = 0; ring
      · rfl
    leibniz_lie := fun u v w ↦ by
      refine ext fun i ↦ ?_
      change (br u.toEuclidean (br v.toEuclidean w.toEuclidean)) i =
        (br (br u.toEuclidean v.toEuclidean) w.toEuclidean) i +
        (br v.toEuclidean (br u.toEuclidean w.toEuclidean)) i
      fin_cases i <;> · dsimp [br]; ring
    exists_norm_lie_le := PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B }

/-- Inner product Lie algebra structure on `AffineLineProdReal`. -/
instance instInnerProductLieAlgebra : InnerProductLieAlgebra ℝ AffineLineProdReal :=
  let instIPS : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 3)) := inferInstance
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun c u v ↦ by
      refine ext fun i ↦ ?_
      fin_cases i
      · change (0 : ℝ) = c * 0; ring
      · change u.toEuclidean 0 * (c * v.toEuclidean 1) -
            u.toEuclidean 1 * (c * v.toEuclidean 0) =
          c * (u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0)
        ring
      · change (0 : ℝ) = c * 0; ring }

/-- Canonical linear isometry between `AffineLineProdReal` and `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanEquiv : AffineLineProdReal ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := toEuclidean, invFun := ofEuclidean, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    AffineLineProdReal ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).isometryOfInner fun _ _ ↦ rfl

/-- Finite-dimensionality of `AffineLineProdReal`. -/
instance instFiniteDimensional : FiniteDimensional ℝ AffineLineProdReal :=
  euclideanEquiv.symm.toLinearEquiv.finiteDimensional

/-- Nontriviality of `AffineLineProdReal`. -/
instance instNontrivial : Nontrivial AffineLineProdReal :=
  inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 3)))

@[simp]
theorem toEuclidean_lie_zero (u v : AffineLineProdReal) :
    (⁅u, v⁆ : AffineLineProdReal).toEuclidean 0 = 0 := rfl

@[simp]
theorem toEuclidean_lie_one (u v : AffineLineProdReal) :
    (⁅u, v⁆ : AffineLineProdReal).toEuclidean 1 =
      u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0 := rfl

@[simp]
theorem toEuclidean_lie_two (u v : AffineLineProdReal) :
    (⁅u, v⁆ : AffineLineProdReal).toEuclidean 2 = 0 := rfl

/-- Dimension of `AffineLineProdReal`. -/
theorem finrank : Module.finrank ℝ AffineLineProdReal = 3 :=
  euclideanEquiv.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))

/-- `AffineLineProdReal` is not unimodular: $\mathrm{tr}(\mathrm{ad}_{e_0}) = 1 \ne 0$. -/
theorem not_isUnimodular : ¬ IsUnimodular ℝ AffineLineProdReal := by
  intro h
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).map euclideanEquiv.symm
  have htr := trace_ad_eq_zero ℝ AffineLineProdReal (b 0)
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_three] at htr
  have hb (i j : Fin 3) : (b i).toEuclidean j = if j = i then 1 else 0 := by
    rw [OrthonormalBasis.map_apply]
    change (EuclideanSpace.basisFun (Fin 3) ℝ i) j = _
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  have h0 : ⟪b 0, ad ℝ AffineLineProdReal (b 0) (b 0)⟫ = 0 := by
    rw [ad_apply, _root_.lie_self, inner_zero_right]
  have h1 : ⟪b 1, ad ℝ AffineLineProdReal (b 0) (b 1)⟫ = 1 := by
    rw [ad_apply]
    change ⟪(b 1).toEuclidean, ⁅b 0, b 1⁆.toEuclidean⟫ = 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [hb]
  have h2 : ⟪b 2, ad ℝ AffineLineProdReal (b 0) (b 2)⟫ = 0 := by
    rw [ad_apply]
    change ⟪(b 2).toEuclidean, ⁅b 0, b 2⁆.toEuclidean⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [hb]
  linarith

/-- Sharpness of unimodularity: `AffineLineProdReal` admits no Milnor basis. -/
theorem not_exists_isMilnorBasis :
    ¬ ∃ (e : OrthonormalBasis (Fin 3) ℝ AffineLineProdReal) (l₁ l₂ l₃ : ℝ),
        IsMilnorBasis e l₁ l₂ l₃ := by
  rintro ⟨e, l₁, l₂, l₃, he⟩
  exact not_isUnimodular he.isUnimodular

end AffineLineProdReal

end LieAlgebra
