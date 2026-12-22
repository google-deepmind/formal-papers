module

public import PaperLib.Geometry.Contact.Paracontact
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sol.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import TauCeti.Geometry.Manifold.Riemannian.Sol.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Smooth Riemannian Para-Sasakian Manifolds and Quarter-Symmetric Metric Connections

Smooth Riemannian almost paracontact structures `(φ, ξ, η, g)`, para-Sasakian and special
para-Sasakian (SP-Sasakian) manifolds, unconditional arbitrary-dimension Levi-Civita curvature and
Ricci identities (including `φ`-commutation and `Ric(φ u, φ v) = Ric(u, v) + (dim M - 1) η u η v`),
the canonical quarter-symmetric metric connection `∇̃_X Y = ∇_X Y + η(Y) φ X - ⟪φ X, Y⟫ ξ` with its
curvature and Ricci formulas, and smooth witnesses on `TauCeti.Sol`, `TauCeti.UpperHalfSpace`, and
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `TauCeti.Manifold.AlmostParacontactMetricStructure`: smooth metric-compatible `(φ, ξ, η)`.
- `TauCeti.Manifold.AlmostParacontactMetricStructure.IsParaSasakian`, `IsSpecialParaSasakian`,
  `IsParaSasakian.covDeriv_ξ`, `IsParaSasakian.covDerivEta_eq`, `IsParaSasakian.twoDEta_eq_zero`,
  `IsParaSasakian.covDerivEta_eq_neg_inner_add_η_mul_η_iff`: para-Sasakian and SP-Sasakian theory.
- `TauCeti.Manifold.AlmostParacontactMetricStructure.IsParaSasakian.curvatureTensor_ξ_right`,
  `η_curvatureTensor`, `curvatureTensor_ξ_left`, `curvatureTensor_ξ_mid`, `curvatureTensor_φ`,
  `ricciTensor_ξ_right`, `ricciTensor_ξ_left`, `ricciTensor_φ_left`, `ricciTensor_φ_φ`:
  unconditional Levi-Civita curvature and Ricci identities.
- `TauCeti.Manifold.AlmostParacontactMetricStructure.qsmcOneForm`, `qsmcConnection`,
  `contMDiffCovariantDerivative_qsmcConnection`, `qsmcConnection_isMetricCompatible`,
  `qsmcConnection_torsion`, `IsParaSasakian.curvatureTensor_qsmcConnection`,
  `IsParaSasakian.ricciTensor_qsmcConnection`, `IsParaSasakian.ricciTensor_qsmcConnection_comm`,
  `IsParaSasakian.curvatureTensor_qsmcConnection_cyclic_eq_zero`,
  `IsParaSasakian.inner_curvatureTensor_qsmcConnection_swap_pairs`:
  quarter-symmetric metric connection theory.
- `TauCeti.Manifold.solParaSasakianStructure`,
  `TauCeti.Manifold.upperHalfSpaceSpecialParaSasakianStructure`,
  `TauCeti.Manifold.hyperbolicSpecialParaSasakian3`, `TauCeti.Manifold.flatAlmostParacontactR3`:
  smooth witnesses separating almost paracontact, para-Sasakian, and special para-Sasakian
  manifolds.
-/

public section

open Bundle CovariantDerivative Real VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-! ### Smooth Riemannian Almost Paracontact Structures -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian almost paracontact structure `(φ, ξ, η, g)` on a Riemannian manifold `M`
assigns to each `x : M` a pointwise `TauCeti.ParacontactStructure (TangentSpace I x)` such that `ξ`
is smooth, `φ` preserves smooth vector fields, and `⟪φ u, φ v⟫ = ⟪u, v⟫ - η u * η v`. -/
structure AlmostParacontactMetricStructure where
  /-- The underlying pointwise almost paracontact structure at each point. -/
  toParacontact : ∀ x : M, TauCeti.ParacontactStructure (TangentSpace I x)
  /-- Smoothness of the characteristic (Reeb) vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toParacontact x).ξ)
  /-- Smoothness of the `(1, 1)`-tensor field `φ`, acting on smooth vector fields. -/
  contMDiff_φ_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (toParacontact x).φ (X x))
  /-- Metric compatibility `⟪φ u, φ v⟫ = ⟪u, v⟫ - η u * η v`. -/
  inner_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    inner ℝ ((toParacontact x).φ u) ((toParacontact x).φ v) =
      inner ℝ u v - (toParacontact x).η u * (toParacontact x).η v

end Definition

namespace AlmostParacontactMetricStructure

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The `(1, 1)`-tensor field `φ` of a Riemannian almost paracontact structure at `x : M`. -/
@[expose] def φ (S : AlmostParacontactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toParacontact x).φ

/-- The characteristic vector field `ξ` of a Riemannian almost paracontact structure. -/
@[expose] def ξ (S : AlmostParacontactMetricStructure I M) (x : M) : TangentSpace I x :=
  (S.toParacontact x).ξ

/-- The `1`-form `η` of a Riemannian almost paracontact structure at `x : M`. -/
@[expose] def η (S : AlmostParacontactMetricStructure I M) (x : M) :
    Module.Dual ℝ (TangentSpace I x) := (S.toParacontact x).η

/-- Unfolding lemma for `AlmostParacontactMetricStructure.φ`. -/
theorem φ_def (S : AlmostParacontactMetricStructure I M) (x : M) : S.φ x = (S.toParacontact x).φ :=
  rfl

/-- Unfolding lemma for `AlmostParacontactMetricStructure.ξ`. -/
theorem ξ_def (S : AlmostParacontactMetricStructure I M) (x : M) : S.ξ x = (S.toParacontact x).ξ :=
  rfl

/-- Unfolding lemma for `AlmostParacontactMetricStructure.η`. -/
theorem η_def (S : AlmostParacontactMetricStructure I M) (x : M) : S.η x = (S.toParacontact x).η :=
  rfl

/-- Two Riemannian almost paracontact structures with the same pointwise `(φ, ξ, η)` are equal. -/
@[ext] theorem ext {S₁ S₂ : AlmostParacontactMetricStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  funext x; exact TauCeti.ParacontactStructure.ext (hφ x) (hξ x) (hη x)

/-- Defining almost paracontact identity `φ (φ u) = u - η u • ξ`. -/
@[simp, grind =] theorem φ_apply_φ (S : AlmostParacontactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : S.φ x (S.φ x u) = u - S.η x u • S.ξ x :=
  (S.toParacontact x).φ_apply_φ u

/-- Normalization `η ξ = 1`. -/
@[simp, grind =] theorem η_ξ (S : AlmostParacontactMetricStructure I M) (x : M) :
    S.η x (S.ξ x) = 1 := (S.toParacontact x).η_ξ

/-- Metric compatibility `⟪φ u, φ v⟫ = ⟪u, v⟫ - η u * η v`. -/
theorem inner_φ_φ' (S : AlmostParacontactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) (S.φ x v) = inner ℝ u v - S.η x u * S.η x v := S.inner_φ_φ x u v

/-- The endomorphism `φ` annihilates the characteristic vector `ξ`. -/
@[simp, grind =] theorem φ_ξ (S : AlmostParacontactMetricStructure I M) (x : M) :
    S.φ x (S.ξ x) = 0 := (S.toParacontact x).φ_ξ

/-- The `1`-form `η` annihilates the image of `φ`. -/
@[simp, grind =] theorem η_φ (S : AlmostParacontactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : S.η x (S.φ x u) = 0 := (S.toParacontact x).η_φ u

/-- Metric duality `⟪u, ξ⟫ = η u`. -/
@[simp, grind =] theorem inner_ξ_right (S : AlmostParacontactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : inner ℝ u (S.ξ x) = S.η x u := by
  have h := S.inner_φ_φ' x u (S.ξ x); rw [S.φ_ξ, inner_zero_right, S.η_ξ, mul_one] at h; linarith

/-- Metric duality `⟪ξ, u⟫ = η u`. -/
@[simp, grind =] theorem inner_ξ_left (S : AlmostParacontactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : inner ℝ (S.ξ x) u = S.η x u := by rw [real_inner_comm, S.inner_ξ_right]

/-- The characteristic vector `ξ` has unit squared length `⟪ξ, ξ⟫ = 1`. -/
@[grind =] theorem inner_ξ_ξ (S : AlmostParacontactMetricStructure I M) (x : M) :
    inner ℝ (S.ξ x) (S.ξ x) = 1 := by rw [S.inner_ξ_right, S.η_ξ]

/-- The characteristic vector `ξ` is a unit vector `‖ξ‖ = 1`. -/
@[simp, grind =] theorem norm_ξ (S : AlmostParacontactMetricStructure I M) (x : M) :
    ‖S.ξ x‖ = 1 := by
  have h : ‖S.ξ x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, S.inner_ξ_ξ]
  nlinarith [norm_nonneg (S.ξ x)]

/-- Self-adjointness of `φ`: `⟪φ u, v⟫ = ⟪u, φ v⟫`. -/
theorem inner_φ_left (S : AlmostParacontactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) v = inner ℝ u (S.φ x v) := by
  have h := S.inner_φ_φ' x u (S.φ x v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, inner_sub_right, inner_smul_right,
    S.inner_ξ_right, S.η_φ, mul_zero, sub_zero] at h; linarith

/-- Self-adjointness of `φ` in the right slot: `⟪u, φ v⟫ = ⟪φ u, v⟫`. -/
theorem inner_φ_right (S : AlmostParacontactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ u (S.φ x v) = inner ℝ (S.φ x u) v := (S.inner_φ_left x u v).symm

/-- Symmetry of the bilinear form `(u, v) ↦ ⟪φ u, v⟫`. -/
theorem inner_φ_comm (S : AlmostParacontactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) v = inner ℝ (S.φ x v) u := by rw [S.inner_φ_left, real_inner_comm]

/-- Smoothness of `x ↦ η_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_η_apply [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostParacontactMetricStructure I M) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  have hfun : (fun x ↦ S.η x (X x)) = fun x ↦ inner ℝ (X x) (S.ξ x) :=
    funext fun x ↦ (S.inner_ξ_right x (X x)).symm
  rw [hfun]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX
    S.contMDiff_ξ

/-- Differentiability at `x` of the vector field `y ↦ φ_y (X y)`. -/
theorem mdifferentiableAt_φ_apply (S : AlmostParacontactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDifferentiableAt I I.tangent (T% fun y ↦ S.φ y (X y)) x :=
  (S.contMDiff_φ_apply hX).contMDiffAt.mdifferentiableAt (by simp)

/-- Differentiability at `x` of the scalar function `y ↦ η_y (X y)`. -/
theorem mdifferentiableAt_η_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostParacontactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S.η y (X y)) x :=
  (S.contMDiff_η_apply hX).contMDiffAt.mdifferentiableAt (by simp)

/-- Differentiability at `x` of the characteristic vector field `ξ`. -/
theorem mdifferentiableAt_ξ (S : AlmostParacontactMetricStructure I M) (x : M) :
    MDifferentiableAt I I.tangent (T% S.ξ) x :=
  S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)

private theorem cmdiff_ξ (S : AlmostParacontactMetricStructure I M) : CMDiff ∞ (T% S.ξ) :=
  S.contMDiff_ξ

private theorem cmdiff_φ (S : AlmostParacontactMetricStructure I M) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX

/-- Twice the exterior derivative `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])`. -/
@[expose] def twoDEta (S : AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)

/-- Unfolding lemma for `AlmostParacontactMetricStructure.twoDEta`. -/
theorem twoDEta_def (S : AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.twoDEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) := rfl

end Pointwise

private theorem sum_inner_basis {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (p q : TangentSpace I x) :
    ∑ i, inner ℝ (b i) p * inner ℝ (b i) q = inner ℝ p q := by
  simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner p q

private theorem card_fin_finrank {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (x : M) : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) := by rw [Fintype.card_fin]; rfl

private theorem contMDiff_inner_tangent {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (U y) (V y)) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hV

/-! ### Covariant Derivatives, Para-Sasakian, and Special Para-Sasakian Structures -/

section ParaSasakian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The covariant derivative `(∇_X φ)(Y) = ∇_X (φ Y) - φ (∇_X Y)` under the Levi-Civita
connection `∇`. -/
@[expose] def covDerivPhi (S : AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
    S.φ x (leviCivitaConnection I M Y x (X x))

/-- Unfolding lemma for `AlmostParacontactMetricStructure.covDerivPhi`. -/
theorem covDerivPhi_def (S : AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivPhi X Y x = leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
      S.φ x (leviCivitaConnection I M Y x (X x)) := rfl

/-- The covariant derivative `(∇_X η)(Y) = X(η Y) - η(∇_X Y)` under the Levi-Civita
connection `∇`. -/
@[expose] def covDerivEta (S : AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - S.η x (leviCivitaConnection I M Y x (X x))

/-- Unfolding lemma for `AlmostParacontactMetricStructure.covDerivEta`. -/
theorem covDerivEta_def (S : AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      S.η x (leviCivitaConnection I M Y x (X x)) := rfl

/-- For smooth `Y`, `(∇_X η)(Y) = ⟪∇_X ξ, Y⟫` by metric compatibility of `∇`. -/
theorem covDerivEta_eq_inner_covDeriv_ξ (S : AlmostParacontactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = inner ℝ (leviCivitaConnection I M S.ξ x (X x)) (Y x) := by
  have hmetric := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    X (hY.mdifferentiableAt (by simp)) (S.mdifferentiableAt_ξ x)
  dsimp only at hmetric
  have hfun : (fun y ↦ S.η y (Y y)) = fun y ↦ inner ℝ (Y y) (S.ξ y) :=
    funext fun y ↦ (S.inner_ξ_right y (Y y)).symm
  rw [covDerivEta_def, hfun, hmetric, S.inner_ξ_right, add_sub_cancel_left, real_inner_comm]

/-- Since `‖ξ‖ = 1`, `∇_u ξ` is orthogonal to `ξ`: `η(∇_u ξ) = 0`. -/
@[simp, grind =] theorem η_covDeriv_ξ [T2Space M] (S : AlmostParacontactMetricStructure I M)
    (x : M) (u : TangentSpace I x) : S.η x (leviCivitaConnection I M S.ξ x u) = 0 := by
  obtain ⟨X, -, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hmetric := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    X (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_ξ x)
  dsimp only at hmetric
  have hconst : (fun y ↦ inner ℝ (S.ξ y) (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.inner_ξ_ξ
  rw [hconst, mvfderiv_const, zero_apply, hXu, S.inner_ξ_right, S.inner_ξ_left] at hmetric
  linarith

/-- Tensoriality of `covDerivPhi` under addition of smooth fields in the second argument. -/
theorem covDerivPhi_add_right (S : AlmostParacontactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.covDerivPhi X (Y + Z) x = S.covDerivPhi X Y x + S.covDerivPhi X Z x := by
  have hφ : (fun y ↦ S.φ y ((Y + Z) y)) = (fun y ↦ S.φ y (Y y)) + (fun y ↦ S.φ y (Z y)) :=
    funext fun y ↦ map_add (S.φ y) (Y y) (Z y)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [covDerivPhi_def, hφ, hcov.add (S.mdifferentiableAt_φ_apply hY x)
      (S.mdifferentiableAt_φ_apply hZ x),
    hcov.add (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    add_apply, add_apply, map_add, covDerivPhi_def, covDerivPhi_def]
  abel

/-- Tensoriality of `covDerivPhi` under `C^∞`-function scalar multiplication in the second
argument. -/
theorem covDerivPhi_smul_right (S : AlmostParacontactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {f : M → ℝ} {Y : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X (f • Y) x = f x • S.covDerivPhi X Y x := by
  have hφ : (fun y ↦ S.φ y ((f • Y) y)) = f • (fun y ↦ S.φ y (Y y)) :=
    funext fun y ↦ map_smul (S.φ y) (f y) (Y y)
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  rw [covDerivPhi_def, hφ,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply
      (S.mdifferentiableAt_φ_apply hY x) hfd (X x),
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply
      (hY.mdifferentiableAt (by simp)) hfd (X x),
    map_add, map_smul, map_smul, covDerivPhi_def, smul_sub]
  abel

private theorem leviCivita_torsion_free {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hU hV

/-- Torsion-free expression for `2 dη(X, Y)` in terms of `covDerivEta`. -/
theorem twoDEta_eq_covDerivEta (S : AlmostParacontactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.twoDEta X Y x = S.covDerivEta X Y x - S.covDerivEta Y X x := by
  rw [twoDEta_def, ← leviCivita_torsion_free (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp)), map_sub, covDerivEta_def, covDerivEta_def]; ring

/-- A smooth Riemannian almost paracontact structure `S` is **para-Sasakian** if for all smooth
vector fields `X, Y`, `(∇_X φ)(Y) = -⟪X, Y⟫ ξ - η(Y) X + 2 η(X) η(Y) ξ`. -/
@[expose] def IsParaSasakian (S : AlmostParacontactMetricStructure I M) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
    S.covDerivPhi X Y x =
      -(inner ℝ (X x) (Y x) • S.ξ x) - S.η x (Y x) • X x +
        (2 * S.η x (X x) * S.η x (Y x)) • S.ξ x

/-- Unpacked characterization of `IsParaSasakian`. -/
@[simp, grind =] theorem isParaSasakian_iff (S : AlmostParacontactMetricStructure I M) :
    S.IsParaSasakian ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x = -(inner ℝ (X x) (Y x) • S.ξ x) - S.η x (Y x) • X x +
          (2 * S.η x (X x) * S.η x (Y x)) • S.ξ x := Iff.rfl

/-- A smooth Riemannian almost paracontact structure `S` is **special para-Sasakian**
(SP-Sasakian) if it is para-Sasakian and satisfies `φ u = -u + η(u) ξ` everywhere. -/
@[expose] def IsSpecialParaSasakian (S : AlmostParacontactMetricStructure I M) : Prop :=
  S.IsParaSasakian ∧ ∀ (x : M) (u : TangentSpace I x), S.φ x u = -u + S.η x u • S.ξ x

/-- Unpacked characterization of `IsSpecialParaSasakian`. -/
@[simp, grind =] theorem isSpecialParaSasakian_iff (S : AlmostParacontactMetricStructure I M) :
    S.IsSpecialParaSasakian ↔
      S.IsParaSasakian ∧ ∀ (x : M) (u : TangentSpace I x), S.φ x u = -u + S.η x u • S.ξ x :=
  Iff.rfl

/-- Every special para-Sasakian structure is para-Sasakian. -/
theorem IsSpecialParaSasakian.isParaSasakian {S : AlmostParacontactMetricStructure I M}
    (h : S.IsSpecialParaSasakian) : S.IsParaSasakian := h.1

/-- On a special para-Sasakian manifold, `φ u = -u + η(u) ξ`. -/
theorem IsSpecialParaSasakian.φ_eq {S : AlmostParacontactMetricStructure I M}
    (h : S.IsSpecialParaSasakian) (x : M) (u : TangentSpace I x) :
    S.φ x u = -u + S.η x u • S.ξ x := h.2 x u

/-- Any Riemannian almost paracontact structure with `φ u = -u + η(u) ξ` and `∇_u ξ = φ u`
is automatically special para-Sasakian. -/
theorem isSpecialParaSasakian_of_φ_eq_of_covDeriv_ξ {S : AlmostParacontactMetricStructure I M}
    (hφ : ∀ (x : M) (u : TangentSpace I x), S.φ x u = -u + S.η x u • S.ξ x)
    (hξ : ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M S.ξ x u = S.φ x u) :
    S.IsSpecialParaSasakian := by
  refine ⟨fun X Y _ hY x ↦ ?_, hφ⟩
  have hηYd := S.mdifferentiableAt_η_apply hY x
  have hfun : (fun y ↦ S.φ y (Y y)) = (fun y ↦ S.η y (Y y)) • S.ξ - Y := by
    funext y; simp [hφ y (Y y), sub_eq_add_neg, add_comm]
  have hderivEta : mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      inner ℝ (S.φ x (X x)) (Y x) + S.η x (leviCivitaConnection I M Y x (X x)) := by
    have h := S.covDerivEta_eq_inner_covDeriv_ξ X hY x
    rw [covDerivEta_def, hξ] at h; linarith
  rw [covDerivPhi_def, hfun, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.sub
      (hηYd.smul_section (S.mdifferentiableAt_ξ x)) (hY.mdifferentiableAt (by simp)), sub_apply,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply
      (S.mdifferentiableAt_ξ x) hηYd (X x), hderivEta, hξ, hφ x (X x),
    hφ x (leviCivitaConnection I M Y x (X x)), inner_add_left, inner_neg_left,
    real_inner_smul_left, S.inner_ξ_left]
  module

namespace IsParaSasakian

/-- On a para-Sasakian manifold, `∇_u ξ = φ u`. -/
theorem covDeriv_ξ [T2Space M] {S : AlmostParacontactMetricStructure I M} (h : S.IsParaSasakian)
    (x : M) (u : TangentSpace I x) : leviCivitaConnection I M S.ξ x u = S.φ x u := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hφ := h hX S.cmdiff_ξ x
  have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  rw [covDerivPhi_def, hzero, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero,
    zero_apply, zero_sub, hXu, S.inner_ξ_right, S.η_ξ, one_smul, mul_one] at hφ
  have hφ' : S.φ x (leviCivitaConnection I M S.ξ x u) = u - S.η x u • S.ξ x := by
    have := congrArg Neg.neg hφ; rw [neg_neg] at this; rw [this]; module
  have hφ2 := congrArg (S.φ x) hφ'
  rwa [S.φ_apply_φ, S.η_covDeriv_ξ, zero_smul, sub_zero, map_sub, map_smul, S.φ_ξ, smul_zero,
    sub_zero] at hφ2

/-- On a para-Sasakian manifold, `(∇_X η)(Y) = ⟪φ X, Y⟫`. -/
theorem covDerivEta_eq [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = inner ℝ (S.φ x (X x)) (Y x) := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY x, h.covDeriv_ξ]

/-- On a para-Sasakian manifold, the `1`-form `η` is closed (`2 dη = 0`). -/
theorem twoDEta_eq_zero [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) : S.twoDEta X Y x = 0 := by
  rw [S.twoDEta_eq_covDerivEta hX hY x, h.covDerivEta_eq X hY x, h.covDerivEta_eq Y hX x,
    S.inner_φ_comm, sub_self]

/-- On a para-Sasakian manifold, the stronger identity `(∇_X η)(Y) = -⟪X, Y⟫ + η(X) η(Y)` holds
for all smooth vector fields `X, Y` if and only if the structure is special para-Sasakian. -/
theorem covDerivEta_eq_neg_inner_add_η_mul_η_iff [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (h : S.IsParaSasakian) :
    (∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.covDerivEta X Y x = -inner ℝ (X x) (Y x) + S.η x (X x) * S.η x (Y x)) ↔
      S.IsSpecialParaSasakian := by
  constructor
  · intro hη
    refine ⟨h, fun x u ↦ ext_inner_right ℝ fun v ↦ ?_⟩
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have heq := hη hX hY x
    rw [h.covDerivEta_eq X hY x, hXu, hYv] at heq
    rw [heq, inner_add_left, inner_neg_left, real_inner_smul_left, S.inner_ξ_left]
  · intro hsp X Y _ hY x
    rw [h.covDerivEta_eq X hY x, hsp.φ_eq, inner_add_left, inner_neg_left, real_inner_smul_left,
      S.inner_ξ_left]

/-! ### Unconditional Para-Sasakian Curvature and Ricci Identities -/

section Curvature

variable [T2Space M] {S : AlmostParacontactMetricStructure I M}

private theorem mvfderiv_η_apply (h : S.IsParaSasakian) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      inner ℝ (S.φ x (X x)) (Y x) + S.η x (leviCivitaConnection I M Y x (X x)) := by
  have he := h.covDerivEta_eq X hY x; rw [covDerivEta_def] at he; linarith

private theorem covDeriv_φ_apply (h : S.IsParaSasakian) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x u =
      S.φ x (leviCivitaConnection I M Y x u) - inner ℝ u (Y x) • S.ξ x -
        S.η x (Y x) • u + (2 * S.η x u * S.η x (Y x)) • S.ξ x := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hc := h hX hY x; rw [covDerivPhi_def, hXu, sub_eq_iff_eq_add] at hc; rw [hc]; abel

/-- **Para-Sasakian Reeb curvature identity**: `R(u, v) ξ = η(u) • v - η(v) • u`. -/
theorem curvatureTensor_ξ_right (h : S.IsParaSasakian) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x u • v - S.η x v • u := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have htor : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
      mlieBracket I X Y x :=
    leviCivita_torsion_free (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have hcovY : (fun y ↦ leviCivitaConnection I M S.ξ y (Y y)) = fun y ↦ S.φ y (Y y) :=
    funext fun y ↦ h.covDeriv_ξ y (Y y)
  have hcovX : (fun y ↦ leviCivitaConnection I M S.ξ y (X y)) = fun y ↦ S.φ y (X y) :=
    funext fun y ↦ h.covDeriv_ξ y (X y)
  rw [← hXu, ← hYv, (leviCivitaConnection I M).curvatureTensor_apply x hX hY S.cmdiff_ξ,
    (leviCivitaConnection I M).curvatureOperator_apply, hcovY, hcovX,
    h.covDeriv_φ_apply hY x (X x), h.covDeriv_φ_apply hX x (Y x),
    h.covDeriv_ξ x (mlieBracket I X Y x), ← htor, map_sub, real_inner_comm (Y x) (X x)]
  module

/-- **Para-Sasakian `η`-curvature identity**: `η (R(u, v) w) = ⟪u, w⟫ η(v) - ⟪v, w⟫ η(u)`. -/
theorem η_curvatureTensor (h : S.IsParaSasakian) (x : M) (u v w : TangentSpace I x) :
    S.η x ((leviCivitaConnection I M).curvatureTensor x u v w) =
      inner ℝ u w * S.η x v - inner ℝ v w * S.η x u := by
  rw [← S.inner_ξ_right,
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg x u v w (S.ξ x),
    h.curvatureTensor_ξ_right x u v, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm w u, real_inner_comm w v]
  ring

/-- **Para-Sasakian Reeb-left curvature identity**: `R(ξ, u) v = η(v) • u - ⟪u, v⟫ • ξ`. -/
theorem curvatureTensor_ξ_left (h : S.IsParaSasakian) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v =
      S.η x v • u - inner ℝ u v • S.ξ x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
      (torsion_leviCivitaConnection_eq_zero I) x (S.ξ x) u v z, h.curvatureTensor_ξ_right x v z]
  simp only [inner_sub_left, real_inner_smul_left, S.inner_ξ_left,
    real_inner_comm z u, real_inner_comm v u]
  ring

/-- **Para-Sasakian Reeb-middle curvature identity**: `R(u, ξ) v = ⟪u, v⟫ • ξ - η(v) • u`. -/
theorem curvatureTensor_ξ_mid (h : S.IsParaSasakian) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) v =
      inner ℝ u v • S.ξ x - S.η x v • u := by
  rw [(leviCivitaConnection I M).curvatureTensor_antisymm x u (S.ξ x),
    LinearMap.neg_apply, h.curvatureTensor_ξ_left x u v, neg_sub]

/-- **Para-Sasakian Ricci curvature along `ξ`** (right slot):
`Ric(u, ξ) = -(dim M - 1) * η(u)`. -/
theorem ricciTensor_ξ_right (h : S.IsParaSasakian) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      -((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u (S.ξ x)]
  have hterm : ∀ i,
      inner ℝ (b i) ((leviCivitaConnection I M).curvatureTensor x (b i) u (S.ξ x)) =
      inner ℝ (b i) (S.ξ x) * inner ℝ (b i) u - S.η x u := fun i ↦ by
    rw [h.curvatureTensor_ξ_right x (b i) u, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, b.inner_eq_one, mul_one, S.inner_ξ_right x (b i)]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_inner_basis b (S.ξ x) u, S.inner_ξ_left, card_fin_finrank (I := I) x]; ring

/-- **Para-Sasakian Ricci curvature along `ξ`** (left slot):
`Ric(ξ, u) = -(dim M - 1) * η(u)`. -/
theorem ricciTensor_ξ_left (h : S.IsParaSasakian) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) u =
      -((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  rw [IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x
    (S.ξ x) u, h.ricciTensor_ξ_right x u]

private theorem covDeriv_covDeriv_φ (h : S.IsParaSasakian)
    {X Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M (fun z ↦ S.φ z (Z z)) y (Y y))
        x (X x) =
      S.φ x (leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M Z y (Y y)) x (X x)) -
        inner ℝ (X x) (leviCivitaConnection I M Z x (Y x)) • S.ξ x -
        S.η x (leviCivitaConnection I M Z x (Y x)) • X x +
        (2 * S.η x (X x) * S.η x (leviCivitaConnection I M Z x (Y x))) • S.ξ x -
        inner ℝ (leviCivitaConnection I M Y x (X x)) (Z x) • S.ξ x -
        inner ℝ (Y x) (leviCivitaConnection I M Z x (X x)) • S.ξ x -
        inner ℝ (Y x) (Z x) • S.φ x (X x) - inner ℝ (S.φ x (X x)) (Z x) • Y x -
        S.η x (leviCivitaConnection I M Z x (X x)) • Y x -
        S.η x (Z x) • leviCivitaConnection I M Y x (X x) +
        (2 * (inner ℝ (S.φ x (X x)) (Y x) + S.η x (leviCivitaConnection I M Y x (X x))) *
          S.η x (Z x)) • S.ξ x +
        (2 * S.η x (Y x) * (inner ℝ (S.φ x (X x)) (Z x) +
          S.η x (leviCivitaConnection I M Z x (X x)))) • S.ξ x +
        (2 * S.η x (Y x) * S.η x (Z x)) • S.φ x (X x) := by
  let cov := leviCivitaConnection I M
  let W : Π y : M, TangentSpace I y := fun y ↦ cov Z y (Y y)
  have hW : CMDiff ∞ (T% W) := cov.contMDiff_apply hY hZ
  have hfYZ := contMDiff_inner_tangent hY hZ
  have hgYZ := (S.contMDiff_η_apply hY).mul (S.contMDiff_η_apply hZ)
  let f1 : M → ℝ := -(fun y ↦ inner ℝ (Y y) (Z y)) +
    ((fun y ↦ S.η y (Y y)) * (fun y ↦ S.η y (Z y)) + (fun y ↦ S.η y (Y y)) * (fun y ↦ S.η y (Z y)))
  let f2 : M → ℝ := -(fun y ↦ S.η y (Z y))
  have hf1 : ContMDiff I 𝓘(ℝ) ∞ f1 := hfYZ.neg.add (hgYZ.add hgYZ)
  have hf2 : ContMDiff I 𝓘(ℝ) ∞ f2 := (S.contMDiff_η_apply hZ).neg
  have hf1d : MDiffAt f1 x := hf1.contMDiffAt.mdifferentiableAt (by simp)
  have hf2d : MDiffAt f2 x := hf2.contMDiffAt.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ cov (fun z ↦ S.φ z (Z z)) y (Y y)) =
      (fun y ↦ S.φ y (W y)) + ((f1 • S.ξ) + (f2 • Y)) := funext fun y ↦ by
    change _ = S.φ y (W y) + (f1 y • S.ξ y + f2 y • Y y)
    rw [h.covDeriv_φ_apply hZ y (Y y)]
    simp only [f1, f2, W, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; module
  have hd_f1 : mvfderiv I f1 x (X x) =
      -(inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x))) +
        2 * ((inner ℝ (S.φ x (X x)) (Y x) + S.η x (cov Y x (X x))) * S.η x (Z x) +
          S.η x (Y x) * (inner ℝ (S.φ x (X x)) (Z x) + S.η x (cov Z x (X x)))) := by
    have hfYZd := (hfYZ.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hgYZd := (hgYZ.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    rw [mvfderiv_add hfYZd.neg (hgYZd.add hgYZd), add_apply, mvfderiv_neg, neg_apply,
      (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X
        (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
      mvfderiv_add hgYZd hgYZd, add_apply, mvfderiv_mul (S.mdifferentiableAt_η_apply hY x)
        (S.mdifferentiableAt_η_apply hZ x), add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, h.mvfderiv_η_apply X hY x, h.mvfderiv_η_apply X hZ x]; dsimp only; ring
  have hd_f2 : mvfderiv I f2 x (X x) = -(inner ℝ (S.φ x (X x)) (Z x) + S.η x (cov Z x (X x))) := by
    rw [mvfderiv_neg, neg_apply, h.mvfderiv_η_apply X hZ x]
  change cov (fun y ↦ cov (fun z ↦ S.φ z (Z z)) y (Y y)) x (X x) = _
  rw [hfun, cov.isCovariantDerivativeOnUniv.add (S.mdifferentiableAt_φ_apply hW x)
      (((hf1.smul_section S.cmdiff_ξ).add_section (hf2.smul_section hY)).contMDiffAt
        |>.mdifferentiableAt (by simp)), add_apply,
    cov.isCovariantDerivativeOnUniv.add (hf1d.smul_section (S.mdifferentiableAt_ξ x))
      (hf2d.smul_section (hY.mdifferentiableAt (by simp))), add_apply,
    cov.isCovariantDerivativeOnUniv.leibniz_apply (S.mdifferentiableAt_ξ x) hf1d (X x),
    cov.isCovariantDerivativeOnUniv.leibniz_apply (hY.mdifferentiableAt (by simp)) hf2d (X x),
    h.covDeriv_φ_apply hW x (X x), h.covDeriv_ξ x (X x), hd_f1, hd_f2]
  simp only [f1, f2, W, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; module

/-- **Para-Sasakian `φ`-commutation curvature identity** (arbitrary dimension):
`R(u, v) (φ w) = φ (R(u, v) w) - ⟪v, w⟫ φ u + ⟪u, w⟫ φ v - ⟪φ u, w⟫ v + ⟪φ v, w⟫ u`
`+ (2 η(v) ⟪φ u, w⟫ - 2 η(u) ⟪φ v, w⟫) ξ + 2 η(v) η(w) φ u - 2 η(u) η(w) φ v`. -/
theorem curvatureTensor_φ (h : S.IsParaSasakian) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.φ x w) =
      S.φ x ((leviCivitaConnection I M).curvatureTensor x u v w) -
        inner ℝ v w • S.φ x u + inner ℝ u w • S.φ x v -
        inner ℝ (S.φ x u) w • v + inner ℝ (S.φ x v) w • u +
        (2 * S.η x v * inner ℝ (S.φ x u) w - 2 * S.η x u * inner ℝ (S.φ x v) w) • S.ξ x +
        (2 * S.η x v * S.η x w) • S.φ x u - (2 * S.η x u * S.η x w) • S.φ x v := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have htor := leviCivita_torsion_free (y := x) (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp))
  rw [← hXu, ← hYv, ← hZw, (leviCivitaConnection I M).curvatureTensor_apply x hX hY (S.cmdiff_φ hZ),
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    (leviCivitaConnection I M).curvatureOperator_apply,
    (leviCivitaConnection I M).curvatureOperator_apply, h.covDeriv_covDeriv_φ hY hZ x,
    h.covDeriv_covDeriv_φ hX hZ x, h.covDeriv_φ_apply hZ x (mlieBracket I X Y x), ← htor]
  simp only [map_sub, inner_sub_left]; rw [S.inner_φ_comm x (Y x) (X x)]; module

/-- **Para-Sasakian Ricci `φ`-symmetry** (unconditional in arbitrary dimension):
`Ric(φ u, v) = Ric(u, φ v)`. -/
theorem ricciTensor_φ_left (h : S.IsParaSasakian) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) v =
      (leviCivitaConnection I M).ricciTensor x u (S.φ x v) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let T (a c : TangentSpace I x) : ℝ := ∑ i, inner ℝ (b i) (S.φ x (cov.curvatureTensor x (b i) a c))
  have hT_symm (a c : TangentSpace I x) : T a c = T c a := by
    have h1 (i) : inner ℝ (b i) (S.φ x (cov.curvatureTensor x (b i) a c)) =
        ∑ j, inner ℝ (b j) (S.φ x (b i)) * inner ℝ (b i) (cov.curvatureTensor x (b j) c a) := by
      rw [S.inner_φ_right, real_inner_comm (cov.curvatureTensor x (b i) a c),
        hmc.inner_curvatureTensor_swap_pairs ht x (b i) a c (S.φ x (b i)),
        cov.curvatureTensor_antisymm x c (S.φ x (b i)), LinearMap.neg_apply, inner_neg_left,
        hmc.inner_curvatureTensor_eq_neg x (S.φ x (b i)) c (b i) a, neg_neg]
      conv_lhs => rw [← b.sum_repr' (S.φ x (b i))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        inner_sum, real_inner_smul_right]; rfl
    calc T a c = ∑ i, ∑ j, inner ℝ (b j) (S.φ x (b i)) *
            inner ℝ (b i) (cov.curvatureTensor x (b j) c a) := Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = ∑ j, ∑ i, inner ℝ (b i) (S.φ x (b j)) *
            inner ℝ (b i) (cov.curvatureTensor x (b j) c a) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
            by rw [S.inner_φ_right, real_inner_comm (S.φ x (b j)) (b i)]
      _ = T c a := Finset.sum_congr rfl fun j _ ↦ by
          rw [sum_inner_basis b (S.φ x (b j)) (cov.curvatureTensor x (b j) c a), S.inner_φ_left]
  have hcontract (a c : TangentSpace I x) :
      cov.ricciTensor x a (S.φ x c) - T a c =
        (-inner ℝ a c + 2 * S.η x a * S.η x c) * LinearMap.trace ℝ (TangentSpace I x) (S.φ x) +
          ((Module.finrank ℝ E : ℝ) - 2) * inner ℝ (S.φ x a) c := by
    rw [cov.ricciTensor_eq_sum_inner x b a (S.φ x c), ← Finset.sum_sub_distrib]
    have htr : ∑ i, inner ℝ (b i) (S.φ x (b i)) = LinearMap.trace ℝ (TangentSpace I x) (S.φ x) :=
      (LinearMap.trace_eq_sum_inner (S.φ x) b).symm
    have hη_sq : ∑ i, S.η x (b i) * S.η x (b i) = 1 := by
      simpa only [S.inner_ξ_right, S.inner_ξ_left, S.η_ξ] using sum_inner_basis b (S.ξ x) (S.ξ x)
    have hη_φ1 : ∑ i, inner ℝ (b i) (S.φ x c) * S.η x (b i) = 0 := by
      simpa only [S.inner_ξ_right, S.η_φ] using sum_inner_basis b (S.φ x c) (S.ξ x)
    have hη_φ2 : ∑ i, S.η x (b i) * inner ℝ (b i) (S.φ x a) = 0 := by
      simpa only [S.inner_ξ_right, S.inner_ξ_left, S.η_φ] using sum_inner_basis b (S.ξ x) (S.φ x a)
    have hterm (i) : inner ℝ (b i) (cov.curvatureTensor x (b i) a (S.φ x c)) -
          inner ℝ (b i) (S.φ x (cov.curvatureTensor x (b i) a c)) =
        (-inner ℝ a c + 2 * S.η x a * S.η x c) * inner ℝ (b i) (S.φ x (b i)) +
          inner ℝ (b i) c * inner ℝ (b i) (S.φ x a) -
          inner ℝ (b i) (S.φ x c) * inner ℝ (b i) a + inner ℝ (S.φ x a) c +
          2 * S.η x a * (inner ℝ (b i) (S.φ x c) * S.η x (b i)) -
          2 * inner ℝ (S.φ x a) c * (S.η x (b i) * S.η x (b i)) -
          2 * S.η x c * (S.η x (b i) * inner ℝ (b i) (S.φ x a)) := by
      rw [h.curvatureTensor_φ x (b i) a c]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right, b.inner_eq_one,
        S.inner_ξ_right, S.inner_φ_left x (b i) c]; ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htr,
      sum_inner_basis b, hη_sq, hη_φ1, hη_φ2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_fin_finrank (I := I), S.inner_φ_comm x c a, real_inner_comm c (S.φ x a)]; ring
  have h1 := hcontract u v; have h2 := hcontract v u
  have hsymm_ric := IsMetricCompatible.ricciTensor_comm (cov := cov) hmc ht x (S.φ x u) v
  rw [← hsymm_ric, hT_symm v u, real_inner_comm u v, S.inner_φ_comm x v u] at h2; linarith

/-- **Para-Sasakian Ricci `φ`-invariance identity** (unconditional in arbitrary dimension):
`Ric(φ u, φ v) = Ric(u, v) + (dim M - 1) * η(u) * η(v)`. -/
theorem ricciTensor_φ_φ (h : S.IsParaSasakian) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) (S.φ x v) =
      (leviCivitaConnection I M).ricciTensor x u v +
        ((Module.finrank ℝ E : ℝ) - 1) * S.η x u * S.η x v := by
  rw [h.ricciTensor_φ_left x u (S.φ x v), S.φ_apply_φ, map_sub, map_smul, smul_eq_mul,
    h.ricciTensor_ξ_right x u]; ring

end Curvature

end IsParaSasakian

end ParaSasakian

/-! ### Quarter-Symmetric Metric Connection on a Para-Sasakian Manifold -/

section QSMC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The endomorphism-valued one-form `A(y₀, x₀) = η(y₀) • φ(x₀) - ⟪φ x₀, y₀⟫ • ξ` defining the
quarter-symmetric metric connection `∇̃_X Y = ∇_X Y + η(Y) φ X - ⟪φ X, Y⟫ ξ`. -/
@[expose] def qsmcOneForm (S : AlmostParacontactMetricStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.η x).toContinuousLinearMap.smulRight (S.φ x).toContinuousLinearMap -
    (ContinuousLinearMap.compL ℝ (TangentSpace I x) ℝ (TangentSpace I x)
        (ContinuousLinearMap.toSpanSingleton ℝ (S.ξ x)) ∘L
      (innerSL ℝ (E := TangentSpace I x) ∘L (S.φ x).toContinuousLinearMap)).flip

/-- Pointwise evaluation of `AlmostParacontactMetricStructure.qsmcOneForm`. -/
@[simp, grind =] theorem qsmcOneForm_apply (S : AlmostParacontactMetricStructure I M) (x : M)
    (y₀ x₀ : TangentSpace I x) :
    S.qsmcOneForm x y₀ x₀ = S.η x y₀ • S.φ x x₀ - inner ℝ (S.φ x x₀) y₀ • S.ξ x := by
  simp only [qsmcOneForm, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.toSpanSingleton_apply, LinearMap.coe_toContinuousLinearMap']
  rw [innerSL_apply_apply]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The canonical **quarter-symmetric metric connection** on a Riemannian almost paracontact
manifold: `∇̃_X Y = ∇_X Y + η(Y) φ X - ⟪φ X, Y⟫ ξ`. -/
@[expose] def qsmcConnection (S : AlmostParacontactMetricStructure I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm S.qsmcOneForm

/-- Unfolding lemma for `AlmostParacontactMetricStructure.qsmcConnection`. -/
theorem qsmcConnection_def (S : AlmostParacontactMetricStructure I M) :
    S.qsmcConnection = (leviCivitaConnection I M).addOneForm S.qsmcOneForm := rfl

/-- Pointwise evaluation of `qsmcConnection` on a vector field and tangent direction. -/
@[simp] theorem qsmcConnection_apply (S : AlmostParacontactMetricStructure I M)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    S.qsmcConnection Y x v =
      leviCivitaConnection I M Y x v + S.η x (Y x) • S.φ x v -
        inner ℝ (S.φ x v) (Y x) • S.ξ x := by
  simp only [qsmcConnection, addOneForm_apply, add_apply, qsmcOneForm_apply, add_sub_assoc]

/-- The quarter-symmetric metric connection `qsmcConnection` is a smooth covariant derivative. -/
theorem contMDiffCovariantDerivative_qsmcConnection [T2Space M]
    (S : AlmostParacontactMetricStructure I M) :
    ContMDiffCovariantDerivative S.qsmcConnection ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ S.qsmcConnection σ x)).2 fun X hX ↦ ?_
  have hφX := S.cmdiff_φ hX
  refine ((((leviCivitaConnection I M).contMDiff_apply hX (by simpa using hσ')).add_section
      ((S.contMDiff_η_apply hσ').smul_section hφX)).sub_section
    ((contMDiff_inner_tangent hφX hσ').smul_section S.cmdiff_ξ)).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1; simp [qsmcConnection_apply]

/-- Smoothness instance for `AlmostParacontactMetricStructure.qsmcConnection`. -/
instance instContMDiffCovariantDerivativeQsmcConnection [T2Space M]
    (S : AlmostParacontactMetricStructure I M) :
    ContMDiffCovariantDerivative S.qsmcConnection ∞ :=
  S.contMDiffCovariantDerivative_qsmcConnection

/-- The quarter-symmetric metric connection `qsmcConnection` is metric-compatible. -/
theorem qsmcConnection_isMetricCompatible (S : AlmostParacontactMetricStructure I M) :
    CovariantDerivative.IsMetricCompatible
      (V := fun x : M ↦ TangentSpace I x) S.qsmcConnection := by
  rw [qsmcConnection, (isMetricCompatible_leviCivitaConnection I).addOneForm_iff]
  intro x X u v
  simp only [qsmcOneForm_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right,
    S.inner_φ_left x X u, S.inner_φ_left x X v]
  rw [real_inner_comm (S.φ x X) u, S.inner_φ_left x X u]; ring

/-- The torsion tensor of `qsmcConnection` is `T̃(u, v) = η(v) • φ u - η(u) • φ v`. -/
theorem qsmcConnection_torsion (S : AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    S.qsmcConnection.torsion x u v = S.η x v • S.φ x u - S.η x u • S.φ x v := by
  have hLC : (leviCivitaConnection I M).torsion x u v = 0 := by
    rw [torsion_leviCivitaConnection_eq_zero I]; simp
  rw [torsion_apply_eq_extend] at hLC ⊢
  simp only [FiberBundle.extend_apply_self, qsmcConnection_apply] at hLC ⊢
  have hsym := S.inner_φ_comm x v u
  calc _ = (leviCivitaConnection I M (FiberBundle.extend E v) x u -
        leviCivitaConnection I M (FiberBundle.extend E u) x v -
        mlieBracket I (FiberBundle.extend E u) (FiberBundle.extend E v) x) +
        (S.η x v • S.φ x u - S.η x u • S.φ x v) +
        (inner ℝ (S.φ x v) u - inner ℝ (S.φ x u) v) • S.ξ x := by rw [sub_smul]; abel
    _ = S.η x v • S.φ x u - S.η x u • S.φ x v := by
        rw [hLC, hsym, sub_self, zero_smul, zero_add, add_zero]

namespace IsParaSasakian

variable [T2Space M] {S : AlmostParacontactMetricStructure I M}

private theorem leviCivitaConnection_qsmcOneForm (h : S.IsParaSasakian)
    {X Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    leviCivitaConnection I M (fun y ↦ S.qsmcOneForm y (Z y) (Y y)) x (X x) -
        S.qsmcOneForm x (leviCivitaConnection I M Z x (X x)) (Y x) -
        S.qsmcOneForm x (Z x) (leviCivitaConnection I M Y x (X x)) =
      inner ℝ (S.φ x (X x)) (Z x) • S.φ x (Y x) - inner ℝ (S.φ x (Y x)) (Z x) • S.φ x (X x) -
        (S.η x (Y x) * S.η x (Z x)) • X x + (S.η x (Y x) * inner ℝ (X x) (Z x)) • S.ξ x := by
  let cov := leviCivitaConnection I M
  have hφY := S.contMDiff_φ_apply hY
  have hφYd : MDiffAt (T% (fun y ↦ S.φ y (Y y))) x := hφY.mdifferentiableAt (by simp)
  have hf1 : MDiffAt (fun y ↦ S.η y (Z y)) x := S.mdifferentiableAt_η_apply hZ x
  have hf2 : MDiffAt (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) x :=
    (contMDiff_inner_tangent hφY hZ).contMDiffAt.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ S.qsmcOneForm y (Z y) (Y y)) =
      (fun y ↦ S.η y (Z y)) • (fun y ↦ S.φ y (Y y)) -
      (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) • S.ξ := by funext y; simp [qsmcOneForm_apply]
  have hd_f2 : mvfderiv I (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) x (X x) =
      inner ℝ (S.φ x (cov Y x (X x))) (Z x) - inner ℝ (X x) (Y x) * S.η x (Z x) -
        S.η x (Y x) * inner ℝ (X x) (Z x) + 2 * S.η x (X x) * S.η x (Y x) * S.η x (Z x) +
        inner ℝ (S.φ x (Y x)) (cov Z x (X x)) := by
    rw [(isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X hφYd
      (hZ.mdifferentiableAt (by simp))]
    dsimp only
    rw [h.covDeriv_φ_apply hY x (X x), inner_add_left, inner_sub_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, S.inner_ξ_left]
  rw [hfun]
  change cov ((fun y ↦ S.η y (Z y)) • (fun y ↦ S.φ y (Y y)) -
      (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) • S.ξ) x (X x) - _ - _ = _
  rw [cov.isCovariantDerivativeOnUniv.sub (hf1.smul_section hφYd)
      (hf2.smul_section (S.mdifferentiableAt_ξ x)), sub_apply,
    cov.isCovariantDerivativeOnUniv.leibniz_apply hφYd hf1 (X x),
    cov.isCovariantDerivativeOnUniv.leibniz_apply (S.mdifferentiableAt_ξ x) hf2 (X x),
    h.mvfderiv_η_apply X hZ x, hd_f2, h.covDeriv_φ_apply hY x (X x), h.covDeriv_ξ x (X x)]
  simp only [qsmcOneForm_apply]; module

/-- **Curvature tensor of the quarter-symmetric metric connection** on a para-Sasakian manifold:
`R̃(u, v) w = R(u, v) w + 3 ⟪φ u, w⟫ φ v - 3 ⟪φ v, w⟫ φ u + η(w) (η(u) v - η(v) u)`
`- (⟪v, w⟫ η(u) - η(v) ⟪u, w⟫) ξ`. -/
theorem curvatureTensor_qsmcConnection (h : S.IsParaSasakian) (x : M)
    (u v w : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        (3 * inner ℝ (S.φ x u) w) • S.φ x v - (3 * inner ℝ (S.φ x v) w) • S.φ x u +
        S.η x w • (S.η x u • v - S.η x v • u) -
        (inner ℝ v w * S.η x u - S.η x v * inner ℝ u w) • S.ξ x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hA {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
      MDiffAt (T% (fun y ↦ S.qsmcOneForm y (Z y) (U y))) x :=
    ((((S.contMDiff_η_apply hZ).smul_section (S.contMDiff_φ_apply hU)).sub_section
      ((contMDiff_inner_tangent (S.contMDiff_φ_apply hU) hZ).smul_section S.contMDiff_ξ)).congr
      fun y ↦ congrArg (TotalSpace.mk' E y) (S.qsmcOneForm_apply y (Z y) (U y))).mdifferentiableAt
      (by simp)
  have hquad : S.qsmcOneForm x (S.qsmcOneForm x (Z x) (Y x)) (X x) -
      S.qsmcOneForm x (S.qsmcOneForm x (Z x) (X x)) (Y x) =
      inner ℝ (S.φ x (X x)) (Z x) • S.φ x (Y x) - inner ℝ (S.φ x (Y x)) (Z x) • S.φ x (X x) := by
    simp only [qsmcOneForm_apply, map_sub, map_smul, sub_apply, smul_apply, S.η_φ, S.η_ξ,
      S.inner_ξ_right]; rw [real_inner_comm (S.φ x (X x)) (S.φ x (Y x))]; module
  rw [S.qsmcConnection.curvatureTensor_apply x hX hY hZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ, qsmcConnection,
    curvatureOperator_addOneForm_of_torsion_eq_zero (leviCivitaConnection I M)
      (torsion_leviCivitaConnection_eq_zero I) S.qsmcOneForm (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp))
      (((leviCivitaConnection I M).contMDiff_apply hX hZ).mdifferentiableAt (by simp))
      (((leviCivitaConnection I M).contMDiff_apply hY hZ).mdifferentiableAt (by simp))
      (hA hX) (hA hY),
    h.leviCivitaConnection_qsmcOneForm hY hZ x, h.leviCivitaConnection_qsmcOneForm hX hZ x, hquad]
  module

/-- **Quarter-symmetric Reeb curvature identity** (right slot):
`R̃(u, v) ξ = 2 • (η(u) • v - η(v) • u)`. -/
theorem curvatureTensor_qsmcConnection_ξ_right (h : S.IsParaSasakian) (x : M)
    (u v : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u v (S.ξ x) = (2 : ℝ) • (S.η x u • v - S.η x v • u) := by
  rw [h.curvatureTensor_qsmcConnection x u v (S.ξ x), h.curvatureTensor_ξ_right x u v,
    S.inner_ξ_right, S.inner_ξ_right, S.inner_ξ_right, S.inner_ξ_right, S.η_φ, S.η_φ, S.η_ξ]; module

/-- **Quarter-symmetric Reeb curvature identity** (left slot):
`R̃(ξ, u) v = 2 • (η(v) • u - ⟪u, v⟫ • ξ)`. -/
theorem curvatureTensor_qsmcConnection_ξ_left (h : S.IsParaSasakian) (x : M)
    (u v : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x (S.ξ x) u v =
      (2 : ℝ) • (S.η x v • u - inner ℝ u v • S.ξ x) := by
  rw [h.curvatureTensor_qsmcConnection x (S.ξ x) u v, h.curvatureTensor_ξ_left x u v,
    S.φ_ξ, S.η_ξ, S.inner_ξ_left]
  simp only [inner_zero_left, mul_zero, zero_smul, smul_zero]; module

/-- **Quarter-symmetric Reeb curvature identity** (middle slot):
`R̃(u, ξ) v = 2 • (⟪u, v⟫ • ξ - η(v) • u)`. -/
theorem curvatureTensor_qsmcConnection_ξ_mid (h : S.IsParaSasakian) (x : M)
    (u v : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u (S.ξ x) v =
      (2 : ℝ) • (inner ℝ u v • S.ξ x - S.η x v • u) := by
  rw [S.qsmcConnection.curvatureTensor_antisymm x u (S.ξ x), LinearMap.neg_apply,
    h.curvatureTensor_qsmcConnection_ξ_left x u v]; module

/-- **Quarter-symmetric `η`-curvature identity**:
`η(R̃(u, v) w) = 2 * (⟪u, w⟫ η(v) - ⟪v, w⟫ η(u))`. -/
theorem η_curvatureTensor_qsmcConnection (h : S.IsParaSasakian) (x : M)
    (u v w : TangentSpace I x) :
    S.η x (S.qsmcConnection.curvatureTensor x u v w) =
      2 * (inner ℝ u w * S.η x v - inner ℝ v w * S.η x u) := by
  rw [h.curvatureTensor_qsmcConnection x u v w]
  simp only [map_sub, map_add, map_smul, S.η_φ, S.η_ξ, smul_eq_mul]
  rw [h.η_curvatureTensor x u v w]; ring

/-- **First Bianchi identity for `qsmcConnection`** on a para-Sasakian manifold:
`R̃(u, v) w + R̃(v, w) u + R̃(w, u) v = 0`. -/
theorem curvatureTensor_qsmcConnection_cyclic_eq_zero (h : S.IsParaSasakian) (x : M)
    (u v w : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u v w + S.qsmcConnection.curvatureTensor x v w u +
      S.qsmcConnection.curvatureTensor x w u v = 0 := by
  let _ : IsManifold I 3 M := IsManifold.of_le (m := 3) (n := ∞) (by simp)
  have hB := (leviCivitaConnection I M).curvatureTensor_cyclic_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) x u v w
  rw [h.curvatureTensor_qsmcConnection x u v w, h.curvatureTensor_qsmcConnection x v w u,
    h.curvatureTensor_qsmcConnection x w u v, S.inner_φ_comm x w u, S.inner_φ_comm x v u,
    S.inner_φ_comm x w v, real_inner_comm u w, real_inner_comm u v, real_inner_comm v w]
  calc _ = ((leviCivitaConnection I M).curvatureTensor x u v w +
        (leviCivitaConnection I M).curvatureTensor x v w u +
        (leviCivitaConnection I M).curvatureTensor x w u v) := by module
    _ = 0 := hB

/-- **Pair symmetry for `qsmcConnection`** on a para-Sasakian manifold:
`⟪R̃(u, v) w, z⟫ = ⟪R̃(w, z) u, v⟫`. -/
theorem inner_curvatureTensor_qsmcConnection_swap_pairs (h : S.IsParaSasakian) (x : M)
    (u v w z : TangentSpace I x) :
    inner ℝ (S.qsmcConnection.curvatureTensor x u v w) z =
      inner ℝ (S.qsmcConnection.curvatureTensor x w z u) v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hLC := (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
    (torsion_leviCivitaConnection_eq_zero I) x u v w z
  rw [h.curvatureTensor_qsmcConnection x u v w, h.curvatureTensor_qsmcConnection x w z u]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, S.inner_ξ_left]
  rw [hLC, S.inner_φ_comm x z u, S.inner_φ_comm x w u, S.inner_φ_comm x z v, S.inner_φ_comm x w v,
    real_inner_comm u z, real_inner_comm u w, real_inner_comm z v, real_inner_comm w v]; ring

/-- **Ricci tensor of the quarter-symmetric metric connection** on a para-Sasakian manifold:
`Ric̃(v, w) = Ric(v, w) + 2 ⟪v, w⟫ - (dim M + 1) η(v) η(w) - 3 tr(φ) ⟪φ v, w⟫`. -/
theorem ricciTensor_qsmcConnection (h : S.IsParaSasakian) (x : M) (v w : TangentSpace I x) :
    S.qsmcConnection.ricciTensor x v w =
      (leviCivitaConnection I M).ricciTensor x v w + 2 * inner ℝ v w -
        ((Module.finrank ℝ E : ℝ) + 1) * S.η x v * S.η x w -
        3 * LinearMap.trace ℝ (TangentSpace I x) (S.φ x) * inner ℝ (S.φ x v) w := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : ∑ i, inner ℝ (b i) (S.φ x (b i)) = LinearMap.trace ℝ (TangentSpace I x) (S.φ x) :=
    (LinearMap.trace_eq_sum_inner (S.φ x) b).symm
  have hη_sq : ∑ i, S.η x (b i) * S.η x (b i) = 1 := by
    simpa only [S.inner_ξ_right, S.inner_ξ_left, S.η_ξ] using sum_inner_basis b (S.ξ x) (S.ξ x)
  have hη_v : ∑ i, S.η x (b i) * inner ℝ (b i) v = S.η x v := by
    simpa only [S.inner_ξ_right, S.inner_ξ_left] using sum_inner_basis b (S.ξ x) v
  have hη_w : ∑ i, inner ℝ (b i) w * S.η x (b i) = S.η x w := by
    simpa only [S.inner_ξ_right] using sum_inner_basis b w (S.ξ x)
  rw [S.qsmcConnection.ricciTensor_eq_sum_inner x b v w,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b v w]
  have hterm (i) : inner ℝ (b i) (S.qsmcConnection.curvatureTensor x (b i) v w) =
      inner ℝ (b i) ((leviCivitaConnection I M).curvatureTensor x (b i) v w) +
        3 * (inner ℝ (b i) (S.φ x w) * inner ℝ (b i) (S.φ x v)) -
        3 * inner ℝ (S.φ x v) w * inner ℝ (b i) (S.φ x (b i)) +
        S.η x w * (S.η x (b i) * inner ℝ (b i) v) - S.η x w * S.η x v -
        inner ℝ v w * (S.η x (b i) * S.η x (b i)) +
        S.η x v * (inner ℝ (b i) w * S.η x (b i)) := by
    rw [h.curvatureTensor_qsmcConnection x (b i) v w]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, b.inner_eq_one,
      S.inner_ξ_right, S.inner_φ_left x (b i) w]; ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_inner_basis b,
    htr, hη_sq, hη_v, hη_w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_fin_finrank (I := I), S.inner_φ_φ', real_inner_comm w v]; ring

/-- **Symmetry of `Ric̃`** on a para-Sasakian manifold: `Ric̃(u, v) = Ric̃(v, u)`. -/
theorem ricciTensor_qsmcConnection_comm (h : S.IsParaSasakian) (x : M) (u v : TangentSpace I x) :
    S.qsmcConnection.ricciTensor x u v = S.qsmcConnection.ricciTensor x v u := by
  have hsymm := IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x u v
  rw [h.ricciTensor_qsmcConnection x u v, h.ricciTensor_qsmcConnection x v u, hsymm,
    real_inner_comm u v, S.inner_φ_comm x u v]; ring

/-- **Quarter-symmetric Ricci curvature along `ξ`** (right slot):
`Ric̃(u, ξ) = -2 (dim M - 1) η(u)`. -/
theorem ricciTensor_qsmcConnection_ξ_right (h : S.IsParaSasakian) (x : M) (u : TangentSpace I x) :
    S.qsmcConnection.ricciTensor x u (S.ξ x) = -2 * ((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  rw [h.ricciTensor_qsmcConnection x u (S.ξ x), h.ricciTensor_ξ_right x u,
    S.inner_ξ_right, S.inner_ξ_right, S.η_φ, S.η_ξ]; ring

/-- **Quarter-symmetric Ricci curvature along `ξ`** (left slot):
`Ric̃(ξ, u) = -2 (dim M - 1) η(u)`. -/
theorem ricciTensor_qsmcConnection_ξ_left (h : S.IsParaSasakian) (x : M) (u : TangentSpace I x) :
    S.qsmcConnection.ricciTensor x (S.ξ x) u = -2 * ((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  rw [h.ricciTensor_qsmcConnection_comm x (S.ξ x) u, h.ricciTensor_qsmcConnection_ξ_right x u]

end IsParaSasakian

end QSMC

end AlmostParacontactMetricStructure

/-! ### Smooth Witnesses: `Sol`, `UpperHalfSpace`, and `EuclideanSpace ℝ (Fin 3)` -/

section SolWitness

local notation "R3" => ℝ × ℝ × ℝ

private theorem contMDiff_sol_z : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ) ∞ (fun p : Sol ↦ p.z) := by
  let zL : R3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have heq : (fun p : Sol ↦ p.z) = zL ∘ Sol.toProdDiffeomorph := by
    funext p; simp [zL, Sol.coe_toProdDiffeomorph]
  rw [heq]; exact zL.contDiff.contMDiff.comp (Sol.toProdDiffeomorph.contMDiff (n := ∞))

private theorem contMDiff_sol_exp (c : ℝ) :
    ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ) ∞ (fun p : Sol ↦ exp (c * p.z)) :=
  contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_sol_z)

private def solFrame (p : Sol) : Fin 3 → TangentSpace 𝓘(ℝ, R3) p
  | 0 => exp (-1 * p.z) • Sol.constantField (1, 0, 0) p
  | 1 => exp (1 * p.z) • Sol.constantField (0, 1, 0) p
  | 2 => Sol.constantField (0, 0, 1) p

private theorem contMDiff_solFrame (i : Fin 3) :
    ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% fun p : Sol ↦ solFrame p i) := by
  fin_cases i
  · exact (contMDiff_sol_exp (-1)).smul_section (Sol.contMDiff_constantField (1, 0, 0))
  · exact (contMDiff_sol_exp 1).smul_section (Sol.contMDiff_constantField (0, 1, 0))
  · exact Sol.contMDiff_constantField (0, 0, 1)

private theorem contMDiff_sol_inner {V : Π p : Sol, TangentSpace 𝓘(ℝ, R3) p}
    (hV : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% V)) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ) ∞ (fun p : Sol ↦ inner ℝ (V p) (solFrame p i)) :=
  ContMDiff.inner_bundle (IB := 𝓘(ℝ, R3)) (F := R3) (E := fun q : Sol ↦ TangentSpace 𝓘(ℝ, R3) q)
    hV (contMDiff_solFrame i)

private def solPhi (p : Sol) : TangentSpace 𝓘(ℝ, R3) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, R3) p where
  toFun v :=
    let u := tangentSpaceCastModel 𝓘(ℝ, R3) p v
    (tangentSpaceCastModel 𝓘(ℝ, R3) p).symm (u.1, -u.2.1, 0)
  map_add' _ _ := by
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add,
      Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨trivial, by ring, by ring⟩
  map_smul' _ _ := by
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd,
      Prod.smul_mk, smul_eq_mul, RingHom.id_apply, Prod.mk.injEq]
    exact ⟨trivial, by ring, by ring⟩

private def solEta (p : Sol) : Module.Dual ℝ (TangentSpace 𝓘(ℝ, R3) p) where
  toFun v := (tangentSpaceCastModel 𝓘(ℝ, R3) p v).2.2
  map_add' _ _ := by simp only [map_add, Prod.snd_add]
  map_smul' _ _ := by simp only [map_smul, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]

private theorem sol_exp_pos (t : ℝ) : exp (2 * t) * exp (-1 * t) * exp (-1 * t) = 1 := by
  rw [mul_assoc, ← exp_add, ← exp_add]; ring_nf; exact exp_zero

private theorem sol_exp_neg (t : ℝ) : exp (-2 * t) * exp (1 * t) * exp (1 * t) = 1 := by
  rw [mul_assoc, ← exp_add, ← exp_add]; ring_nf; exact exp_zero

private theorem sol_decomp (p : Sol) (v : TangentSpace 𝓘(ℝ, R3) p) :
    v = (exp (-1 * p.z) * inner ℝ v (solFrame p 0)) • Sol.constantField (1, 0, 0) p +
      ((exp (1 * p.z) * inner ℝ v (solFrame p 1)) • Sol.constantField (0, 1, 0) p +
        inner ℝ v (solFrame p 2) • Sol.constantField (0, 0, 1) p) := by
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
  simp only [solFrame, Sol.inner_def, Sol.constantField_apply, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ (by simp))
  · simp only [mul_one, mul_zero, add_zero]
    linear_combination (tangentSpaceCastModel 𝓘(ℝ, R3) p v).1 * (sol_exp_pos p.z).symm
  · simp only [mul_zero, mul_one, zero_add, add_zero]
    linear_combination (tangentSpaceCastModel 𝓘(ℝ, R3) p v).2.1 * (sol_exp_neg p.z).symm

private theorem solPhi_eq_frame (p : Sol) (v : TangentSpace 𝓘(ℝ, R3) p) :
    solPhi p v = inner ℝ v (solFrame p 0) • solFrame p 0 -
      inner ℝ v (solFrame p 1) • solFrame p 1 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
  simp only [solPhi, solFrame, Sol.inner_def, Sol.constantField_apply, LinearMap.coe_mk,
    AddHom.coe_mk, map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk,
    Prod.mk_sub_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ (by simp))
  · simp only [mul_one, mul_zero, add_zero, sub_zero]
    linear_combination (tangentSpaceCastModel 𝓘(ℝ, R3) p v).1 * (sol_exp_pos p.z).symm
  · simp only [mul_zero, mul_one, zero_add, add_zero, zero_sub]
    linear_combination -(tangentSpaceCastModel 𝓘(ℝ, R3) p v).2.1 * (sol_exp_neg p.z).symm

/-- Smooth Riemannian almost paracontact structure on Thurston's model geometry `TauCeti.Sol`
(`e^{2z} dx² + e^{-2z} dy² + dz²`) with `ξ = ∂_z`, `η = dz`, and `φ(∂_x) = ∂_x`, `φ(∂_y) = -∂_y`,
`φ(∂_z) = 0`. -/
def solParaSasakianStructure : AlmostParacontactMetricStructure 𝓘(ℝ, ℝ × ℝ × ℝ) Sol where
  toParacontact p :=
    { φ := solPhi p
      ξ := Sol.constantField (0, 0, 1) p
      η := solEta p
      η_ξ := by simp [solEta]
      φ_apply_φ v := by
        apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
        simp only [solPhi, solEta, Sol.constantField_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_eq_mul]
        exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
  contMDiff_ξ := Sol.contMDiff_constantField (0, 0, 1)
  contMDiff_φ_apply X hX := by
    convert ((contMDiff_sol_inner hX 0).smul_section (contMDiff_solFrame 0)).sub_section
      ((contMDiff_sol_inner hX 1).smul_section (contMDiff_solFrame 1)) using 1
    exact funext fun p ↦ congrArg (TotalSpace.mk' R3 p) (solPhi_eq_frame p (X p))
  inner_φ_φ p u v := by
    rw [Sol.inner_def, Sol.inner_def]
    simp only [solPhi, solEta, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply]; ring

private theorem sol_covDerivPhi_const (a b : R3) (p : Sol) :
    solParaSasakianStructure.covDerivPhi (Sol.constantField a) (Sol.constantField b) p =
      -(inner ℝ (Sol.constantField a p) (Sol.constantField b p) • solParaSasakianStructure.ξ p) -
        solParaSasakianStructure.η p (Sol.constantField b p) • Sol.constantField a p +
        (2 * solParaSasakianStructure.η p (Sol.constantField a p) *
          solParaSasakianStructure.η p (Sol.constantField b p)) •
          solParaSasakianStructure.ξ p := by
  have hφb : (fun q ↦ solParaSasakianStructure.φ q (Sol.constantField b q)) =
      Sol.constantField (b.1, -b.2.1, 0) := funext fun q ↦ by
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) q).injective
    simp [AlmostParacontactMetricStructure.φ_def, solParaSasakianStructure, solPhi]
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
  rw [AlmostParacontactMetricStructure.covDerivPhi_def, hφb]
  simp only [map_sub, map_add, map_neg, map_smul, Sol.constantField_apply,
    Sol.leviCivitaConnection_const_apply, solParaSasakianStructure, solPhi, solEta,
    AlmostParacontactMetricStructure.ξ_def, AlmostParacontactMetricStructure.η_def,
    AlmostParacontactMetricStructure.φ_def, Sol.inner_def, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, Prod.mk_sub_mk, Prod.neg_mk, smul_eq_mul]
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp; ring))

/-- Thurston's model geometry `TauCeti.Sol` with `solParaSasakianStructure` is a Riemannian
para-Sasakian manifold. -/
theorem isParaSasakian_solParaSasakianStructure : solParaSasakianStructure.IsParaSasakian := by
  intro X Y _ hY p
  have hY' : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% Y) := hY
  let c₀ : Sol → ℝ := fun q ↦ exp (-1 * q.z) * inner ℝ (Y q) (solFrame q 0)
  let c₁ : Sol → ℝ := fun q ↦ exp (1 * q.z) * inner ℝ (Y q) (solFrame q 1)
  let c₂ : Sol → ℝ := fun q ↦ inner ℝ (Y q) (solFrame q 2)
  have hc₀ : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ) ∞ c₀ :=
    (contMDiff_sol_exp (-1)).mul (contMDiff_sol_inner hY' 0)
  have hc₁ : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ) ∞ c₁ :=
    (contMDiff_sol_exp 1).mul (contMDiff_sol_inner hY' 1)
  have hc₂ : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ) ∞ c₂ := contMDiff_sol_inner hY' 2
  have h0 := hc₀.smul_section (Sol.contMDiff_constantField (1, 0, 0))
  have h1 := hc₁.smul_section (Sol.contMDiff_constantField (0, 1, 0))
  have h2 := hc₂.smul_section (Sol.contMDiff_constantField (0, 0, 1))
  have hY_eq : Y = c₀ • Sol.constantField (1, 0, 0) +
      (c₁ • Sol.constantField (0, 1, 0) + c₂ • Sol.constantField (0, 0, 1)) :=
    funext fun q ↦ sol_decomp q (Y q)
  let a : R3 := tangentSpaceCastModel 𝓘(ℝ, R3) p (X p)
  have hXp : X p = Sol.constantField a p := by simp [a]
  have hcov_eq : solParaSasakianStructure.covDerivPhi X Y p =
      solParaSasakianStructure.covDerivPhi (Sol.constantField a) Y p := by
    simp only [AlmostParacontactMetricStructure.covDerivPhi_def, hXp]
  have hsmul : ∀ (f : Sol → ℝ) (V : Π q : Sol, TangentSpace 𝓘(ℝ, R3) q),
      (f • V) p = f p • V p := fun _ _ ↦ rfl
  rw [hcov_eq, hY_eq, solParaSasakianStructure.covDerivPhi_add_right _ h0 (h1.add_section h2) p,
    solParaSasakianStructure.covDerivPhi_add_right _ h1 h2 p,
    solParaSasakianStructure.covDerivPhi_smul_right _ hc₀ (Sol.contMDiff_constantField _) p,
    solParaSasakianStructure.covDerivPhi_smul_right _ hc₁ (Sol.contMDiff_constantField _) p,
    solParaSasakianStructure.covDerivPhi_smul_right _ hc₂ (Sol.contMDiff_constantField _) p,
    sol_covDerivPhi_const a (1, 0, 0) p, sol_covDerivPhi_const a (0, 1, 0) p,
    sol_covDerivPhi_const a (0, 0, 1) p]
  simp only [hXp, Pi.add_apply, hsmul, inner_add_right, inner_smul_right, map_add, map_smul]; module

/-- `solParaSasakianStructure` on `TauCeti.Sol` is **not** special para-Sasakian (since `φ` has
both `+1` and `-1` horizontal eigenvalues). -/
theorem not_isSpecialParaSasakian_solParaSasakianStructure :
    ¬ solParaSasakianStructure.IsSpecialParaSasakian := by
  intro hsp
  have h := congrArg (fun v ↦ (tangentSpaceCastModel 𝓘(ℝ, R3) (1 : Sol) v).1)
    (hsp.φ_eq 1 (Sol.constantField (1, 0, 0) 1))
  simp only [AlmostParacontactMetricStructure.φ_def, AlmostParacontactMetricStructure.η_def,
    AlmostParacontactMetricStructure.ξ_def, solParaSasakianStructure, solPhi, solEta,
    Sol.constantField_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg, map_smul,
    ContinuousLinearEquiv.apply_symm_apply] at h
  norm_num at h

/-- On the para-Sasakian manifold `TauCeti.Sol`, there exist smooth vector fields `X, Y` and a
point `p` where `(∇_X η)(Y) ≠ -⟪X, Y⟫ + η(X) η(Y)`. -/
theorem exists_covDerivEta_ne_neg_inner_add_η_mul_η_sol :
    ∃ (X Y : Π p : Sol, TangentSpace 𝓘(ℝ, R3) p),
      ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% X) ∧
      ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% Y) ∧
      ∃ p : Sol, solParaSasakianStructure.covDerivEta X Y p ≠
        -inner ℝ (X p) (Y p) +
          solParaSasakianStructure.η p (X p) * solParaSasakianStructure.η p (Y p) := by
  refine ⟨Sol.constantField (1, 0, 0), Sol.constantField (1, 0, 0),
    Sol.contMDiff_constantField (1, 0, 0), Sol.contMDiff_constantField (1, 0, 0), 1, ?_⟩
  rw [isParaSasakian_solParaSasakianStructure.covDerivEta_eq _
    (Sol.contMDiff_constantField (1, 0, 0)) 1]
  have hφ : solParaSasakianStructure.φ 1 (Sol.constantField (1, 0, 0) 1) =
      Sol.constantField (1, 0, 0) 1 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) (1 : Sol)).injective
    simp [AlmostParacontactMetricStructure.φ_def, solParaSasakianStructure, solPhi]
  rw [hφ, Sol.inner_def]
  simp [AlmostParacontactMetricStructure.η_def, solParaSasakianStructure, solEta]; norm_num

end SolWitness

section UpperHalfSpaceWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "HP" => WithLp 2 (E × ℝ)

private def uhsXi (x : UpperHalfSpace E) : TangentSpace 𝓘(ℝ, HP) x :=
  x.height • UpperHalfSpace.constantField (WithLp.toLp 2 (0, 1)) x

private def uhsEta (x : UpperHalfSpace E) : Module.Dual ℝ (TangentSpace 𝓘(ℝ, HP) x) where
  toFun v := (tangentSpaceCastModel 𝓘(ℝ, HP) x v).snd / x.height
  map_add' _ _ := by simp only [map_add, WithLp.add_snd]; ring
  map_smul' _ _ := by simp only [map_smul, WithLp.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

private def uhsPhi (x : UpperHalfSpace E) : TangentSpace 𝓘(ℝ, HP) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, HP) x :=
  -LinearMap.id + LinearMap.toSpanSingleton ℝ _ (uhsXi x) ∘ₗ uhsEta x

omit [FiniteDimensional ℝ E] in
private theorem uhsEta_xi (x : UpperHalfSpace E) : uhsEta x (uhsXi x) = 1 := by
  simp only [uhsEta, uhsXi, UpperHalfSpace.constantField_apply, LinearMap.coe_mk, AddHom.coe_mk,
    map_smul, ContinuousLinearEquiv.apply_symm_apply, WithLp.toLp_snd, smul_eq_mul]
  field_simp [(UpperHalfSpace.height_pos x).ne']

omit [FiniteDimensional ℝ E] in
private theorem uhs_inner_xi_right (x : UpperHalfSpace E) (u : TangentSpace 𝓘(ℝ, HP) x) :
    inner ℝ u (uhsXi x) = uhsEta x u := by
  have hsnd : ((tangentSpaceCastModel 𝓘(ℝ, HP) x u).ofLp).2 =
      (tangentSpaceCastModel 𝓘(ℝ, HP) x u).snd := rfl
  rw [UpperHalfSpace.inner_def]
  simp only [uhsEta, uhsXi, UpperHalfSpace.constantField_apply, LinearMap.coe_mk, AddHom.coe_mk,
    map_smul, ContinuousLinearEquiv.apply_symm_apply, WithLp.prod_inner_apply, WithLp.ofLp_smul,
    Prod.smul_fst, Prod.smul_snd, smul_zero, inner_zero_right, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, mul_one, zero_add, hsnd]
  field_simp [(UpperHalfSpace.height_pos x).ne']

variable (E)

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_uhsHeight :
    ContMDiff 𝓘(ℝ, HP) 𝓘(ℝ) ∞ (fun x : UpperHalfSpace E ↦ x.height) := by
  have h : (fun x : UpperHalfSpace E ↦ x.height) = (WithLp.sndL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe :=
    funext fun x ↦ (UpperHalfSpace.snd_coe x).symm
  rw [h]
  exact (WithLp.sndL 2 ℝ E ℝ).contDiff.contMDiff.comp (UpperHalfSpace.contMDiff_coe.of_le le_top)

private theorem contMDiff_uhsXi :
    ContMDiff 𝓘(ℝ, HP) 𝓘(ℝ, HP).tangent ∞ (T% fun x : UpperHalfSpace E ↦ uhsXi x) :=
  (contMDiff_uhsHeight E).smul_section
    (UpperHalfSpace.contMDiff_constantField (WithLp.toLp 2 (0, 1)))

/-- Canonical **special para-Sasakian** structure on the upper half-space model
`TauCeti.UpperHalfSpace E` (`(‖dx‖² + dt²) / t²`) with `ξ = t ∂_t`, `η = dt / t`, and
`φ(u) = -u + η(u) ξ`. -/
def upperHalfSpaceSpecialParaSasakianStructure :
    AlmostParacontactMetricStructure 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) where
  toParacontact x :=
    { φ := uhsPhi x
      ξ := uhsXi x
      η := uhsEta x
      η_ξ := uhsEta_xi x
      φ_apply_φ v := by
        simp only [uhsPhi, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.id_apply,
          LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_add, map_neg, map_smul,
          uhsEta_xi x]; module }
  contMDiff_ξ := contMDiff_uhsXi E
  contMDiff_φ_apply X hX := by
    have hX' : ContMDiff 𝓘(ℝ, HP) 𝓘(ℝ, HP).tangent ∞ (T% X) := hX
    have hηX : ContMDiff 𝓘(ℝ, HP) 𝓘(ℝ) ∞ (fun x : UpperHalfSpace E ↦ uhsEta x (X x)) := by
      have heq : (fun x : UpperHalfSpace E ↦ uhsEta x (X x)) = fun x ↦ inner ℝ (X x) (uhsXi x) :=
        funext fun x ↦ (uhs_inner_xi_right x (X x)).symm
      rw [heq]
      exact AlmostParacontactMetricStructure.contMDiff_inner_tangent hX' (contMDiff_uhsXi E)
    refine ((hηX.smul_section (contMDiff_uhsXi E)).add_section
      ((contMDiff_const (c := (-1 : ℝ))).smul_section hX')).congr fun x ↦
      congrArg (TotalSpace.mk' HP x) ?_
    change uhsPhi x (X x) = uhsEta x (X x) • uhsXi x + (-1 : ℝ) • X x
    simp only [uhsPhi, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]; module
  inner_φ_φ x u v := by
    have hξu := uhs_inner_xi_right x u
    have hξv' : inner ℝ (uhsXi x) v = uhsEta x v := by rw [real_inner_comm, uhs_inner_xi_right]
    have hξξ : inner ℝ (uhsXi x) (uhsXi x) = 1 := by rw [uhs_inner_xi_right, uhsEta_xi]
    simp only [uhsPhi, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      hξu, hξv', hξξ]; ring

/-- The upper half-space model `TauCeti.UpperHalfSpace E` with
`upperHalfSpaceSpecialParaSasakianStructure E` is a **special para-Sasakian** manifold. -/
theorem isSpecialParaSasakian_upperHalfSpaceSpecialParaSasakianStructure :
    (upperHalfSpaceSpecialParaSasakianStructure E).IsSpecialParaSasakian := by
  apply AlmostParacontactMetricStructure.isSpecialParaSasakian_of_φ_eq_of_covDeriv_ξ
  · intro x u
    simp [AlmostParacontactMetricStructure.φ_def, AlmostParacontactMetricStructure.η_def,
      AlmostParacontactMetricStructure.ξ_def, upperHalfSpaceSpecialParaSasakianStructure, uhsPhi]
  · intro x u
    let v : HP := tangentSpaceCastModel 𝓘(ℝ, HP) x u
    have hu : u = (tangentSpaceCastModel 𝓘(ℝ, HP) x).symm v := by simp [v]
    let eₜ : HP := WithLp.toLp 2 (0, 1)
    have ht : x.height ≠ 0 := (UpperHalfSpace.height_pos x).ne'
    have hhd : MDifferentiableAt 𝓘(ℝ, HP) 𝓘(ℝ) (fun y : UpperHalfSpace E ↦ y.height) x :=
      ((contMDiff_uhsHeight E).contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt 𝓘(ℝ, HP) 𝓘(ℝ, HP).tangent
        (T% fun y : UpperHalfSpace E ↦ UpperHalfSpace.constantField eₜ y) x :=
      ((UpperHalfSpace.contMDiff_constantField eₜ).contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hmv : mvfderiv 𝓘(ℝ, HP) (fun y : UpperHalfSpace E ↦ y.height) x u = v.snd := by
      let g : UpperHalfSpace E → ℝ := fun y ↦
        inner ℝ (UpperHalfSpace.constantField eₜ y) (UpperHalfSpace.constantField eₜ y)
      have hg_val : ∀ y : UpperHalfSpace E, g y = (y.height ^ 2)⁻¹ := fun y ↦ by
        simp [g, eₜ, div_eq_inv_mul]
      have hgd : MDifferentiableAt 𝓘(ℝ, HP) 𝓘(ℝ) g x :=
        (AlmostParacontactMetricStructure.contMDiff_inner_tangent
          (UpperHalfSpace.contMDiff_constantField eₜ)
          (UpperHalfSpace.contMDiff_constantField eₜ)).contMDiffAt.mdifferentiableAt (by simp)
      have hdg : mvfderiv 𝓘(ℝ, HP) g x u = -2 * v.snd / x.height ^ 3 := by
        have hm := (isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, HP))
          (M := UpperHalfSpace E)).mvfderiv_inner_eq (UpperHalfSpace.constantField v) hcd hcd
        have hXv : UpperHalfSpace.constantField v x = u := by
          rw [UpperHalfSpace.constantField_apply, ← hu]
        dsimp only at hm; rw [hXv] at hm; change mvfderiv 𝓘(ℝ, HP) g x u = _
        rw [hm, real_inner_comm (UpperHalfSpace.constantField eₜ x), UpperHalfSpace.inner_def, hu]
        have hsnd : v.ofLp.2 = v.snd := rfl
        simp only [UpperHalfSpace.leviCivitaConnection_const_apply,
          UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply, eₜ,
          WithLp.prod_inner_apply, inner_zero_right, inner_zero_left, RCLike.inner_apply,
          conj_trivial, zero_add, WithLp.toLp_snd, one_smul, WithLp.ofLp_smul, WithLp.ofLp_sub,
          Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hsnd]
        field_simp [ht]; ring
      have hprod : ((fun y : UpperHalfSpace E ↦ y.height) *
          ((fun y : UpperHalfSpace E ↦ y.height) * g)) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
        simp only [Pi.mul_apply, hg_val y]; field_simp [(UpperHalfSpace.height_pos y).ne']
      have hderiv : mvfderiv 𝓘(ℝ, HP) ((fun y : UpperHalfSpace E ↦ y.height) *
          ((fun y : UpperHalfSpace E ↦ y.height) * g)) x u = 0 := by
        rw [hprod, mvfderiv_const]; rfl
      rw [mvfderiv_mul hhd (hhd.mul hgd), add_apply, smul_apply, smul_apply,
        mvfderiv_mul hhd hgd, add_apply, smul_apply, smul_apply] at hderiv
      simp only [Pi.mul_apply, smul_eq_mul, hg_val x, hdg] at hderiv
      field_simp [ht] at hderiv; linarith
    change leviCivitaConnection 𝓘(ℝ, HP) (UpperHalfSpace E)
      ((fun y : UpperHalfSpace E ↦ y.height) •
        fun y : UpperHalfSpace E ↦ UpperHalfSpace.constantField eₜ y) x u = _
    rw [(leviCivitaConnection 𝓘(ℝ, HP) (UpperHalfSpace E)).isCovariantDerivativeOnUniv.leibniz_apply
      hcd hhd u, hmv]
    apply (tangentSpaceCastModel 𝓘(ℝ, HP) x).injective
    rw [hu]
    have hsnd : v.ofLp.2 = v.snd := rfl
    simp only [map_add, map_smul, UpperHalfSpace.leviCivitaConnection_const_apply,
      UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      upperHalfSpaceSpecialParaSasakianStructure, AlmostParacontactMetricStructure.φ_def,
      uhsPhi, uhsXi, uhsEta, eₜ, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_neg, WithLp.prod_inner_apply, inner_zero_right, RCLike.inner_apply,
      conj_trivial, zero_add, WithLp.toLp_snd, one_smul, one_mul, hsnd]
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul, sub_self, zero_sub, smul_smul,
      div_mul_cancel₀ _ ht, add_comm]

/-- Hyperbolic `3`-space in the upper half-space model
`UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`. -/
abbrev HyperbolicParaSasakian3 : Type := UpperHalfSpace (EuclideanSpace ℝ (Fin 2))

/-- Smooth **special para-Sasakian** structure on hyperbolic `3`-space `HyperbolicParaSasakian3`. -/
def hyperbolicSpecialParaSasakian3 :
    AlmostParacontactMetricStructure 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      HyperbolicParaSasakian3 :=
  upperHalfSpaceSpecialParaSasakianStructure (EuclideanSpace ℝ (Fin 2))

/-- `hyperbolicSpecialParaSasakian3` is a smooth `3`-dimensional special para-Sasakian structure. -/
theorem isSpecialParaSasakian_hyperbolicSpecialParaSasakian3 :
    hyperbolicSpecialParaSasakian3.IsSpecialParaSasakian :=
  isSpecialParaSasakian_upperHalfSpaceSpecialParaSasakianStructure (EuclideanSpace ℝ (Fin 2))

end UpperHalfSpaceWitness

section EuclideanNonParaSasakianWitness

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def flatPhiLinear : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) -
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)

private def flatEtaLinear : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

/-- Constant smooth Riemannian almost paracontact structure on flat `EuclideanSpace ℝ (Fin 3)`
with `ξ = e₂`, `η = dx₂`, and `φ(x₀, x₁, x₂) = (x₀, -x₁, 0)`. -/
def flatAlmostParacontactR3 : AlmostParacontactMetricStructure 𝓘(ℝ, E3) E3 where
  toParacontact x :=
    { φ := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm.toLinearMap ∘ₗ flatPhiLinear.toLinearMap ∘ₗ
        (tangentSpaceCastModel 𝓘(ℝ, E3) x).toLinearMap
      ξ := (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (EuclideanSpace.single (2 : Fin 3) 1)
      η := flatEtaLinear.toLinearMap ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, E3) x).toLinearMap
      η_ξ := by simp [flatEtaLinear]
      φ_apply_φ v := by
        apply (tangentSpaceCastModel 𝓘(ℝ, E3) x).injective
        ext i; fin_cases i <;> simp [flatPhiLinear, flatEtaLinear] }
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ_apply X hX := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (flatPhiLinear.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX))
  inner_φ_φ x u v := by
    let u' : E3 := tangentSpaceCastModel 𝓘(ℝ, E3) x u
    let v' : E3 := tangentSpaceCastModel 𝓘(ℝ, E3) x v
    change inner ℝ (flatPhiLinear u') (flatPhiLinear v') =
      inner ℝ u' v' - flatEtaLinear u' * flatEtaLinear v'
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [flatPhiLinear, flatEtaLinear, sub_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    norm_num; ring

/-- The constant almost paracontact metric structure `flatAlmostParacontactR3` on flat `ℝ³` is
**not** para-Sasakian (since `∇ξ = 0` while `φ(e₀) = e₀ ≠ 0`). -/
theorem not_isParaSasakian_flatAlmostParacontactR3 :
    ¬ flatAlmostParacontactR3.IsParaSasakian := by
  intro hps
  let e0 : TangentSpace 𝓘(ℝ, E3) (0 : E3) :=
    (tangentSpaceCastModel 𝓘(ℝ, E3) (0 : E3)).symm (EuclideanSpace.single (0 : Fin 3) 1)
  have hcov := hps.covDeriv_ξ (0 : E3) e0
  have hzero : leviCivitaConnection 𝓘(ℝ, E3) E3 flatAlmostParacontactR3.ξ (0 : E3) e0 = 0 :=
    congrArg (fun L ↦ L e0) (TauCeti.Manifold.leviCivitaConnection_const_model_space
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (0 : E3))
  rw [hzero] at hcov
  have h0 := congrArg (fun w : TangentSpace 𝓘(ℝ, E3) (0 : E3) ↦
    ((tangentSpaceCastModel 𝓘(ℝ, E3) (0 : E3) w) : E3).ofLp (0 : Fin 3)) hcov
  simp [AlmostParacontactMetricStructure.φ_def, flatAlmostParacontactR3, flatPhiLinear, e0] at h0

end EuclideanNonParaSasakianWitness

end TauCeti.Manifold
