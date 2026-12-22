module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Lorentzian Concircular Structure Manifolds and Quarter-Symmetric Metric Connections

This module develops the intrinsic differential-geometric theory of smooth Lorentzian concircular
structure (`(LCS)_n`) manifolds without assuming `[RiemannianBundle]`, working directly over
canonical smooth nondegenerate metrics (`TauCeti.Manifold.ContMDiffNondegenerateMetric`) of
Lorentzian signature `(dim M - 1, 1)` (`TauCeti.Manifold.IsLorentzianMetric`).

We prove the complete algebraic and first-order covariant-derivative identities of the structure
tensors `(η, φ, ρ)`, the Levi-Civita curvature and Ricci formulas along the characteristic unit
timelike concircular vector field `ξ`, the existence and Hayden-type uniqueness of the canonical
quarter-symmetric metric connection `∇̄_X Y = ∇_X Y + η(Y) φ X - g(φ X, Y) ξ`, its explicit
curvature tensor, Ricci tensor, scalar curvature, Ricci operator, Reeb curvature formulas, and all
four algebraic curvature symmetries (first Bianchi identity, antisymmetry in both pairs, and
pair-interchange symmetry), and the canonical generalized Robertson--Walker (GRW) warped-product
constructor together with explicit exponential-warping witnesses on `ℝ × ℝ³` separating the
LP-Sasakian specialization (`α = 1`) from general `(LCS)_n` structures (`α ≠ 1`).

## Main declarations

- `TauCeti.Manifold.LorentzianConcircularStructure`: smooth `(LCS)_n` structure `(g, ξ, α)` on a
  finite-dimensional smooth manifold.
- `TauCeti.Manifold.LorentzianConcircularStructure.η`, `φ`, `ρ`, `η_ξ`, `φ_ξ`, `η_φ`,
  `g_φ_left`, `g_φ_comm`, `g_φ_φ`, `φ_apply_φ`, `φ_apply_φ_eq_φ`, `trace_φ`, `pos_of_ortho_ξ`,
  `covDerivEta_eq`, `covDerivPhi_eq`: pointwise tensor identities and first-order covariant
  derivatives.
- `TauCeti.Manifold.LorentzianConcircularStructure.curvatureTensor_ξ_right`,
  `curvatureTensor_ξ_left`, `ricciTensor_ξ_right`, `ricciOp_ξ`, `curvatureTensor_eq_φ_sub`:
  Levi-Civita curvature and Ricci identities.
- `TauCeti.Manifold.LorentzianConcircularStructure.IsQuarterSymmetricMetricConnection`,
  `qsmcOneForm`, `qsmcConnection`, `contMDiffCovariantDerivative_qsmcConnection`,
  `qsmcConnection_isMetricCompatible`, `qsmcConnection_torsion`,
  `isQuarterSymmetricMetricConnection_qsmcConnection`,
  `eq_qsmcConnection_of_isQuarterSymmetricMetric`, `qsmcConnection_ξ`: existence, smoothness, and
  uniqueness of the quarter-symmetric metric connection.
- `TauCeti.Manifold.LorentzianConcircularStructure.curvatureTensor_qsmcConnection`,
  `ricciTensor_qsmcConnection`, `scalarCurvature_qsmcConnection`, `ricciOp_qsmcConnection`,
  `curvatureTensor_qsmcConnection_ξ_right`, `curvatureTensor_qsmcConnection_ξ_mid`,
  `curvatureTensor_qsmcConnection_ξ_left`, `ricciTensor_qsmcConnection_ξ_right`,
  `ricciTensor_qsmcConnection_comm`, `ricciOp_qsmcConnection_ξ`,
  `curvatureTensor_qsmcConnection_cyclic_eq_zero`, `g_curvatureTensor_qsmcConnection_skew_left`,
  `g_curvatureTensor_qsmcConnection_skew_right`, `g_curvatureTensor_qsmcConnection_swap_pairs`:
  curvature, Ricci, scalar curvature, and all four algebraic symmetries of `qsmcConnection`.
- `TauCeti.Manifold.grwLorentzianConcircularStructure`, `grwLorentzianConcircularStructure_α`,
  `grwLorentzianConcircularStructure_ξ`, `expGrwLorentzianConcircularStructure`,
  `expGrwLorentzianConcircularStructure_α`, `expGrwLorentzianConcircularStructure_ρ`,
  `exists_lorentzianConcircularStructure_lpSasakian_and_nonLpSasakian`: canonical GRW constructor
  and concrete witnesses on `Set.univ × EuclideanSpace ℝ (Fin 3)`.

## References

* Shyamal Kumar Hui, Laurian-Ioan Piscoran, Tanumoy Pal, *Invariant submanifolds of
  (LCS)n-Manifolds with respect to quarter symmetric metric connection*, arXiv:1706.09159 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

/-! ### 1. Definition of a Lorentzian Concircular Structure `(LCS)_n` -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **Lorentzian concircular structure** (`(LCS)_n`-structure) on a finite-dimensional
smooth manifold `M` consists of a smooth Lorentzian metric `g` of signature `(dim M - 1, 1)`, a
smooth unit timelike vector field `ξ` (`g(ξ, ξ) = -1`), and a smooth nowhere-vanishing scalar
function `α : M → ℝ` satisfying the concircular covariant derivative law
`∇_u ξ = α (u + g(u, ξ) ξ)` and the gradient condition `dα(u) = -(ξ α) g(u, ξ)`. -/
@[ext]
structure LorentzianConcircularStructure where
  /-- The underlying smooth symmetric nondegenerate metric. -/
  g : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Signature `(dim M - 1, 1)` certifying that `g` is Lorentzian. -/
  isLorentzian : IsLorentzianMetric (Module.finrank ℝ E - 1) g
  /-- The characteristic unit timelike concircular vector field `ξ`. -/
  ξ : Π x : M, TangentSpace I x
  /-- Smoothness of the characteristic vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% ξ)
  /-- Unit timelike normalization `g(ξ, ξ) = -1`. -/
  g_ξ_ξ : ∀ x, g x (ξ x) (ξ x) = -1
  /-- The nowhere-vanishing concircular factor `α`. -/
  α : M → ℝ
  /-- Smoothness of the concircular factor `α`. -/
  contMDiff_α : ContMDiff I 𝓘(ℝ) ∞ α
  /-- Nowhere-vanishing condition `α(x) ≠ 0`. -/
  α_ne_zero : ∀ x, α x ≠ 0
  /-- Concircular covariant derivative identity `∇_u ξ = α (u + g(u, ξ) ξ)`. -/
  leviCivita_ξ : ∀ x u, g.leviCivitaConnection ξ x u = α x • (u + g x u (ξ x) • ξ x)
  /-- Concircular gradient identity `dα(u) = -(ξ α) g(u, ξ)`. -/
  mvfderiv_α : ∀ x u, mvfderiv I α x u = -(mvfderiv I α x (ξ x)) * g x u (ξ x)

end Definition

namespace LorentzianConcircularStructure

/-! ### 2. Structure Tensors `(η, φ, ρ)`, Algebraic Identities, and First-Order Derivatives -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : LorentzianConcircularStructure I M)

/-- The smooth metric-dual `1`-form `η_x(u) = g_x(u, ξ_x) = g_x(ξ_x, u)`. -/
def η (x : M) : TangentSpace I x →L[ℝ] ℝ := S.g x (S.ξ x)

/-- Propositional unfolding of `LorentzianConcircularStructure.η`. -/
theorem η_def (x : M) : S.η x = S.g x (S.ξ x) := by rfl

/-- Pointwise evaluation `η_x(u) = g_x(u, ξ_x)`. -/
@[grind =]
theorem η_apply (x : M) (u : TangentSpace I x) : S.η x u = S.g x u (S.ξ x) := by
  rw [η_def, S.g.apply_comm]

/-- The symmetric `(1, 1)` structure tensor `φ_x(u) = u + η_x(u) • ξ_x`. -/
def φ (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) + (S.η x).smulRight (S.ξ x)

/-- Propositional unfolding of `LorentzianConcircularStructure.φ`. -/
theorem φ_def (x : M) :
    S.φ x = ContinuousLinearMap.id ℝ (TangentSpace I x) + (S.η x).smulRight (S.ξ x) := by rfl

/-- Pointwise evaluation `φ_x(u) = u + η_x(u) • ξ_x`. -/
@[grind =]
theorem φ_apply (x : M) (u : TangentSpace I x) : S.φ x u = u + S.η x u • S.ξ x := by rfl

/-- The auxiliary smooth scalar function `ρ(x) = -(ξ α)(x)`. -/
def ρ (x : M) : ℝ := -(mvfderiv I S.α x (S.ξ x))

/-- Propositional unfolding of `LorentzianConcircularStructure.ρ`. -/
theorem ρ_def (x : M) : S.ρ x = -(mvfderiv I S.α x (S.ξ x)) := by rfl

/-- Normalization `η(ξ) = -1`. -/
@[simp, grind =]
theorem η_ξ (x : M) : S.η x (S.ξ x) = -1 := by
  rw [η_apply, S.g_ξ_ξ]

/-- The structure tensor `φ` annihilates `ξ`: `φ(ξ) = 0`. -/
@[simp, grind =]
theorem φ_ξ (x : M) : S.φ x (S.ξ x) = 0 := by
  simp only [φ_apply, η_ξ, neg_smul, one_smul, add_neg_cancel]

/-- The `1`-form `η` annihilates the image of `φ`: `η(φ u) = 0`. -/
@[simp, grind =]
theorem η_φ (x : M) (u : TangentSpace I x) : S.η x (S.φ x u) = 0 := by
  simp only [φ_apply, map_add, map_smul, η_ξ, smul_eq_mul]; ring

/-- Metric pairing with `ξ` on the right equals `η(u)`. -/
@[simp, grind =]
theorem g_ξ_right (x : M) (u : TangentSpace I x) : S.g x u (S.ξ x) = S.η x u :=
  (S.η_apply x u).symm

/-- Metric pairing with `ξ` on the left equals `η(u)`. -/
@[simp, grind =]
theorem g_ξ_left (x : M) (u : TangentSpace I x) : S.g x (S.ξ x) u = S.η x u := by
  rw [η_def]

/-- Self-adjointness of `φ` with respect to `g`: `g(φ u, v) = g(u, φ v)`. -/
theorem g_φ_left (x : M) (u v : TangentSpace I x) : S.g x (S.φ x u) v = S.g x u (S.φ x v) := by
  simp only [φ_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g_ξ_left,
    g_ξ_right]; ring

/-- Symmetry of the bilinear form `(u, v) ↦ g(φ u, v)`. -/
theorem g_φ_comm (x : M) (u v : TangentSpace I x) : S.g x (S.φ x u) v = S.g x (S.φ x v) u := by
  rw [S.g_φ_left, S.g.apply_comm]

/-- Metric compatibility of `φ`: `g(φ u, φ v) = g(u, v) + η(u) η(v)`. -/
theorem g_φ_φ (x : M) (u v : TangentSpace I x) :
    S.g x (S.φ x u) (S.φ x v) = S.g x u v + S.η x u * S.η x v := by
  simp only [φ_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g_ξ_left,
    g_ξ_right, S.g_ξ_ξ]; ring

/-- Metric evaluation `g(φ u, v) = g(u, v) + η(u) η(v)`. -/
theorem g_φ_eq_add (x : M) (u v : TangentSpace I x) :
    S.g x (S.φ x u) v = S.g x u v + S.η x u * S.η x v := by
  simp only [φ_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g_ξ_left]

/-- Idempotence of `φ` in standard `(LCS)_n` form: `φ(φ u) = u + η(u) • ξ`. -/
@[grind =]
theorem φ_apply_φ (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = u + S.η x u • S.ξ x := by
  simp only [φ_apply, map_add, map_smul, η_ξ]; module

/-- Idempotence of `φ`: `φ(φ u) = φ u`. -/
@[simp, grind =]
theorem φ_apply_φ_eq_φ (x : M) (u : TangentSpace I x) : S.φ x (S.φ x u) = S.φ x u :=
  S.φ_apply_φ x u

/-- Trace of the structure tensor: `tr(φ) = dim M - 1`. -/
@[simp, grind =]
theorem trace_φ (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (S.φ x).toLinearMap = (Module.finrank ℝ E : ℝ) - 1 := by
  have hlin : (S.φ x).toLinearMap =
      LinearMap.id + (S.η x).toLinearMap.smulRight (S.ξ x) := by
    ext u; rfl
  rw [hlin, map_add, LinearMap.trace_id, LinearMap.trace_smulRight]
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := rfl
  rw [hdim]
  change (Module.finrank ℝ E : ℝ) + S.η x (S.ξ x) = (Module.finrank ℝ E : ℝ) - 1
  rw [S.η_ξ]; ring

/-- Positive definiteness of `g` on the orthogonal complement `ξ^\perp`: every nonzero vector `v`
with `η(v) = 0` satisfies `0 < g(v, v)`. -/
theorem pos_of_ortho_ξ (x : M) {v : TangentSpace I x} (hv0 : v ≠ 0) (hη : S.η x v = 0) :
    0 < S.g x v v :=
  S.isLorentzian.pos_of_ortho_timelike (T := S.ξ x) (by rw [S.g_ξ_ξ]; norm_num)
    (by rw [S.g_ξ_left]; exact hη) hv0

/-- Smoothness of the Levi-Civita connection `S.g.leviCivitaConnection`. -/
instance instContMDiffCovariantDerivativeLeviCivita :
    ContMDiffCovariantDerivative S.g.leviCivitaConnection ∞ :=
  S.g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Smoothness of the scalar function `y ↦ η_y (X y)` for a smooth vector field `X`. -/
theorem contMDiff_η_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) :=
  (contMDiff_metric_apply S.g hX S.contMDiff_ξ).congr fun x ↦ S.η_apply x (X x)

/-- Smoothness of the vector field `y ↦ φ_y (X y)` for a smooth vector field `X`. -/
theorem contMDiff_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.φ x (X x)) :=
  hX.add_section ((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ)

/-- Smoothness of the scalar function `ρ = -(ξ α)`. -/
theorem contMDiff_ρ : ContMDiff I 𝓘(ℝ) ∞ S.ρ :=
  (S.contMDiff_α.mvfderiv S.contMDiff_ξ le_rfl).neg

/-- Gradient law `dα(u) = ρ η(u)`. -/
theorem mvfderiv_α_eq (x : M) (u : TangentSpace I x) :
    mvfderiv I S.α x u = S.ρ x * S.η x u := by
  rw [S.mvfderiv_α x u, ρ_def, S.g_ξ_right]

/-- Rewriting the concircular derivative law as `∇_u ξ = α φ(u)`. -/
theorem leviCivita_ξ_eq_α_smul_φ (x : M) (u : TangentSpace I x) :
    S.g.leviCivitaConnection S.ξ x u = S.α x • S.φ x u := by
  rw [S.leviCivita_ξ x u, φ_apply, S.g_ξ_right]

/-- Expressing `φ` from the concircular derivative law: `φ(u) = α⁻¹ • ∇_u ξ`. -/
theorem φ_eq_inv_α_smul_leviCivita_ξ (x : M) (u : TangentSpace I x) :
    S.φ x u = (S.α x)⁻¹ • S.g.leviCivitaConnection S.ξ x u := by
  rw [S.leviCivita_ξ_eq_α_smul_φ, inv_smul_smul₀ (S.α_ne_zero x)]

/-- Differentiability of `y ↦ η_y (X y)` at `x`. -/
theorem mdifferentiableAt_η_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDiffAt (fun y ↦ S.η y (X y)) x :=
  (S.contMDiff_η_apply hX x).mdifferentiableAt (by simp)

/-- Differentiability of `y ↦ φ_y (X y)` at `x`. -/
theorem mdifferentiableAt_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDiffAt (T% fun y ↦ S.φ y (X y)) x :=
  (S.contMDiff_φ_apply hX x).mdifferentiableAt (by simp)

/-- Differentiability of `ξ` at `x`. -/
theorem mdifferentiableAt_ξ (x : M) : MDiffAt (T% S.ξ) x :=
  (S.contMDiff_ξ x).mdifferentiableAt (by simp)

/-- Differentiability of `α` at `x`. -/
theorem mdifferentiableAt_α (x : M) : MDiffAt S.α x :=
  (S.contMDiff_α x).mdifferentiableAt (by simp)

/-- First-order covariant derivative of `η`:
`(∇_u η)(Y) = α (g(u, Y) + η(u) η(Y))`. -/
theorem covDerivEta_eq {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.g.leviCivitaConnection Y x u) =
      S.α x * (S.g x u (Y x) + S.η x u * S.η x (Y x)) := by
  have hm := S.g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (hY.mdifferentiable (by simp) x) (S.mdifferentiableAt_ξ x) u
  have hfun : (fun y ↦ S.η y (Y y)) = fun y ↦ S.g y (Y y) (S.ξ y) :=
    funext fun y ↦ S.η_apply y (Y y)
  rw [hfun, hm, S.g_ξ_right, add_sub_cancel_left, S.leviCivita_ξ, map_smul, smul_eq_mul,
    map_add, map_smul, smul_eq_mul, S.g.apply_comm x (Y x) u, S.g_ξ_right, S.g_ξ_right]

/-- Scalar derivative of `η(Y)` along `u`: `u(η(Y)) = α (g(u, Y) + η(u) η(Y)) + η(∇_u Y)`. -/
private theorem mvfderiv_η_apply {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u =
      S.α x * (S.g x u (Y x) + S.η x u * S.η x (Y x)) + S.η x (S.g.leviCivitaConnection Y x u) := by
  linarith [S.covDerivEta_eq hY x u]

/-- First-order covariant derivative of `φ`:
`(∇_u φ)(Y) = α (g(u, Y) ξ + 2 η(u) η(Y) ξ + η(Y) u)`. -/
theorem covDerivPhi_eq {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) (u : TangentSpace I x) :
    S.g.leviCivitaConnection (fun y ↦ S.φ y (Y y)) x u -
        S.φ x (S.g.leviCivitaConnection Y x u) =
      S.α x • (S.g x u (Y x) • S.ξ x + (2 * S.η x u * S.η x (Y x)) • S.ξ x +
        S.η x (Y x) • u) := by
  let cov := S.g.leviCivitaConnection
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  have hηYd : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY x
  have hfun : (fun y ↦ S.φ y (Y y)) = Y + (fun y ↦ S.η y (Y y)) • S.ξ := by
    funext y; rfl
  change cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (cov Y x u) = _
  rw [hfun, cov.isCovariantDerivativeOnUniv.add hYd (hηYd.smul_section (S.mdifferentiableAt_ξ x)),
    add_apply, cov.isCovariantDerivativeOnUniv.leibniz_apply (S.mdifferentiableAt_ξ x) hηYd u,
    S.mvfderiv_η_apply hY x u, S.leviCivita_ξ, S.φ_apply, S.g_ξ_right]
  module

/-- Expanded Levi-Civita derivative of `φ(Y)`. -/
private theorem leviCivita_φ_apply {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) (u : TangentSpace I x) :
    S.g.leviCivitaConnection (fun y ↦ S.φ y (Y y)) x u =
      S.φ x (S.g.leviCivitaConnection Y x u) +
        S.α x • (S.g x u (Y x) • S.ξ x + (2 * S.η x u * S.η x (Y x)) • S.ξ x +
          S.η x (Y x) • u) := by
  have h := S.covDerivPhi_eq hY x u
  exact eq_add_of_sub_eq' h

end Basic

/-! ### 3. Levi-Civita Curvature and Ricci Identities -/

section LeviCivitaCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : LorentzianConcircularStructure I M)

/-- **Reeb curvature identity** (right slot):
`R(u, v) ξ = (α² - ρ) (η(v) u - η(u) v)`. -/
theorem curvatureTensor_ξ_right (x : M) (u v : TangentSpace I x) :
    S.g.leviCivitaConnection.curvatureTensor x u v (S.ξ x) =
      (S.α x ^ 2 - S.ρ x) • (S.η x v • u - S.η x u • v) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let cov := S.g.leviCivitaConnection
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have htor : cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x :=
    (cov.torsion_eq_zero_iff.mp S.g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  have hcovY : (fun y ↦ cov S.ξ y (Y y)) = S.α • fun y ↦ S.φ y (Y y) :=
    funext fun y ↦ S.leviCivita_ξ_eq_α_smul_φ y (Y y)
  have hcovX : (fun y ↦ cov S.ξ y (X y)) = S.α • fun y ↦ S.φ y (X y) :=
    funext fun y ↦ S.leviCivita_ξ_eq_α_smul_φ y (X y)
  rw [cov.curvatureTensor_apply x hX hY S.contMDiff_ξ, cov.curvatureOperator_apply,
    hcovY, hcovX,
    cov.isCovariantDerivativeOnUniv.leibniz_apply
      (S.mdifferentiableAt_φ_apply hY x) (S.mdifferentiableAt_α x) (X x),
    cov.isCovariantDerivativeOnUniv.leibniz_apply
      (S.mdifferentiableAt_φ_apply hX x) (S.mdifferentiableAt_α x) (Y x),
    S.leviCivita_ξ_eq_α_smul_φ x (mlieBracket I X Y x),
    S.leviCivita_φ_apply hY x (X x), S.leviCivita_φ_apply hX x (Y x),
    S.mvfderiv_α_eq x (X x), S.mvfderiv_α_eq x (Y x), ← htor, map_sub,
    S.φ_apply x (Y x), S.φ_apply x (X x), S.g.apply_comm x (Y x) (X x)]
  module

/-- **Reeb curvature identity** (left slot):
`R(ξ, v) w = (α² - ρ) (g(v, w) ξ - η(w) v)`. -/
theorem curvatureTensor_ξ_left (x : M) (v w : TangentSpace I x) :
    S.g.leviCivitaConnection.curvatureTensor x (S.ξ x) v w =
      (S.α x ^ 2 - S.ρ x) • (S.g x v w • S.ξ x - S.η x w • v) := by
  have hLC := S.g.isLeviCivitaConnection_leviCivitaConnection
  rw [← sub_eq_zero]
  refine (S.g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply,
    hLC.apply_curvatureTensor_swap_pairs x (S.ξ x) v w z,
    S.g.apply_comm x (S.g.leviCivitaConnection.curvatureTensor x w z (S.ξ x)) v,
    S.curvatureTensor_ξ_right x w z]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, S.g_ξ_left,
    S.g.apply_comm x v w, S.g.apply_comm x v z]
  ring

/-- **Reeb curvature identity** (middle slot):
`R(u, ξ) w = (α² - ρ) (η(w) u - g(u, w) ξ)`. -/
theorem curvatureTensor_ξ_mid (x : M) (u w : TangentSpace I x) :
    S.g.leviCivitaConnection.curvatureTensor x u (S.ξ x) w =
      (S.α x ^ 2 - S.ρ x) • (S.η x w • u - S.g x u w • S.ξ x) := by
  rw [S.g.leviCivitaConnection.curvatureTensor_antisymm x u (S.ξ x), LinearMap.neg_apply,
    S.curvatureTensor_ξ_left x u w]
  module

/-- **`η`-component of Levi-Civita curvature**:
`η(R(u, v) w) = (α² - ρ) (g(v, w) η(u) - g(u, w) η(v))`. -/
theorem η_curvatureTensor (x : M) (u v w : TangentSpace I x) :
    S.η x (S.g.leviCivitaConnection.curvatureTensor x u v w) =
      (S.α x ^ 2 - S.ρ x) * (S.g x v w * S.η x u - S.g x u w * S.η x v) := by
  rw [← S.g_ξ_right,
    S.g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x u v w (S.ξ x),
    S.curvatureTensor_ξ_right x u v]
  simp only [map_smul, map_sub, smul_eq_mul, S.g.apply_comm x w u, S.g.apply_comm x w v]
  ring

/-- **Orthogonal decomposition of the Levi-Civita curvature tensor**:
`R(u, v) w = φ(R(u, v) w) - (α² - ρ) (g(v, w) η(u) - g(u, w) η(v)) ξ`. -/
theorem curvatureTensor_eq_φ_sub (x : M) (u v w : TangentSpace I x) :
    S.g.leviCivitaConnection.curvatureTensor x u v w =
      S.φ x (S.g.leviCivitaConnection.curvatureTensor x u v w) -
        ((S.α x ^ 2 - S.ρ x) * (S.g x v w * S.η x u - S.g x u w * S.η x v)) • S.ξ x := by
  rw [S.φ_apply, S.η_curvatureTensor x u v w]
  module

/-- **Levi-Civita Ricci curvature along `ξ`** (right slot):
`Ric(u, ξ) = (dim M - 1) (α² - ρ) η(u)`. -/
theorem ricciTensor_ξ_right (x : M) (u : TangentSpace I x) :
    S.g.leviCivitaConnection.ricciTensor x u (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * (S.α x ^ 2 - S.ρ x) * S.η x u := by
  rw [S.g.leviCivitaConnection.ricciTensor_apply x u (S.ξ x)]
  have hlin : (((S.g.leviCivitaConnection.curvatureTensor x).flip u).flip (S.ξ x)) =
      ((S.α x ^ 2 - S.ρ x) * S.η x u) • LinearMap.id -
        (S.α x ^ 2 - S.ρ x) • (S.η x).toLinearMap.smulRight u := by
    ext w
    change S.g.leviCivitaConnection.curvatureTensor x w u (S.ξ x) = _
    rw [S.curvatureTensor_ξ_right x w u]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe]
    module
  rw [hlin, map_sub, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := rfl
  rw [hdim]
  change ((S.α x ^ 2 - S.ρ x) * S.η x u) * (Module.finrank ℝ E : ℝ) -
      (S.α x ^ 2 - S.ρ x) * S.η x u = _
  ring

/-- **Levi-Civita Ricci curvature along `ξ`** (left slot):
`Ric(ξ, u) = (dim M - 1) (α² - ρ) η(u)`. -/
theorem ricciTensor_ξ_left (x : M) (u : TangentSpace I x) :
    S.g.leviCivitaConnection.ricciTensor x (S.ξ x) u =
      ((Module.finrank ℝ E : ℝ) - 1) * (S.α x ^ 2 - S.ρ x) * S.η x u := by
  rw [S.g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x (S.ξ x) u,
    S.ricciTensor_ξ_right x u]

/-- **Levi-Civita Ricci operator on `ξ`**:
`Q ξ = ((dim M - 1) (α² - ρ)) • ξ`. -/
theorem ricciOp_ξ (x : M) :
    S.g.ricciOp S.g.leviCivitaConnection x (S.ξ x) =
      (((Module.finrank ℝ E : ℝ) - 1) * (S.α x ^ 2 - S.ρ x)) • S.ξ x := by
  rw [← sub_eq_zero]
  refine (S.g.nondegenerate x).1 _ fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply,
    S.g.apply_ricciOp_apply S.g.leviCivitaConnection x (S.ξ x) v, S.ricciTensor_ξ_left x v,
    map_smul, smul_apply, smul_eq_mul, S.g_ξ_left, sub_self]

end LeviCivitaCurvature

/-! ### 4. Quarter-Symmetric Metric Connection: Existence, Uniqueness, and Curvature -/

section QSMC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : LorentzianConcircularStructure I M)

/-- A covariant derivative `cov` on `TM` is a **quarter-symmetric metric connection** for the
`(LCS)_n`-structure `S` if it is compatible with `S.g` and has torsion
`T(u, v) = η(v) φ(u) - η(u) φ(v)`. -/
def IsQuarterSymmetricMetricConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  S.g.IsMetricCompatible cov ∧
    ∀ (x : M) (u v : TangentSpace I x), cov.torsion x u v = S.η x v • S.φ x u - S.η x u • S.φ x v

/-- Propositional unfolding of `IsQuarterSymmetricMetricConnection`. -/
theorem isQuarterSymmetricMetricConnection_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    S.IsQuarterSymmetricMetricConnection cov ↔
      S.g.IsMetricCompatible cov ∧
        ∀ (x : M) (u v : TangentSpace I x),
          cov.torsion x u v = S.η x v • S.φ x u - S.η x u • S.φ x v :=
  Iff.rfl

/-- Characterization of `IsQuarterSymmetricMetricConnection`. -/
@[simp, grind =]
theorem isQuarterSymmetricMetricConnection_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    S.IsQuarterSymmetricMetricConnection cov ↔
      S.g.IsMetricCompatible cov ∧
        ∀ (x : M) (u v : TangentSpace I x),
          cov.torsion x u v = S.η x v • S.φ x u - S.η x u • S.φ x v :=
  Iff.rfl

/-- The endomorphism-valued `1`-form `U(y₀, x₀) = η(y₀) φ(x₀) - g(φ x₀, y₀) ξ` generating the
canonical quarter-symmetric metric connection `∇̄_X Y = ∇_X Y + η(Y) φ X - g(φ X, Y) ξ`. -/
def qsmcOneForm (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  (S.η x).smulRight (S.φ x) -
    (ContinuousLinearMap.compL ℝ (TangentSpace I x) ℝ (TangentSpace I x)
        (ContinuousLinearMap.toSpanSingleton ℝ (S.ξ x)) ∘L
      (S.g x ∘L S.φ x)).flip

/-- Pointwise evaluation `qsmcOneForm x y₀ x₀ = η(y₀) φ(x₀) - g(φ x₀, y₀) ξ`. -/
@[simp, grind =]
theorem qsmcOneForm_apply (x : M) (y₀ x₀ : TangentSpace I x) :
    S.qsmcOneForm x y₀ x₀ = S.η x y₀ • S.φ x x₀ - S.g x (S.φ x x₀) y₀ • S.ξ x := by
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  simp only [qsmcOneForm, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.toSpanSingleton_apply]

/-- The canonical **quarter-symmetric metric connection** on an `(LCS)_n`-manifold:
`∇̄_X Y = ∇_X Y + η(Y) φ X - g(φ X, Y) ξ`. -/
def qsmcConnection : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  S.g.leviCivitaConnection.addOneForm S.qsmcOneForm

/-- Propositional unfolding of `LorentzianConcircularStructure.qsmcConnection`. -/
theorem qsmcConnection_def :
    S.qsmcConnection = S.g.leviCivitaConnection.addOneForm S.qsmcOneForm := by rfl

/-- Pointwise evaluation of `qsmcConnection` on a vector field and tangent vector. -/
@[simp]
theorem qsmcConnection_apply (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    S.qsmcConnection Y x v =
      S.g.leviCivitaConnection Y x v + S.η x (Y x) • S.φ x v -
        S.g x (S.φ x v) (Y x) • S.ξ x := by
  simp only [qsmcConnection, addOneForm_apply, add_apply, qsmcOneForm_apply, add_sub_assoc]

/-- Smoothness of `qsmcConnection`. -/
theorem contMDiffCovariantDerivative_qsmcConnection [T2Space M] :
    ContMDiffCovariantDerivative S.qsmcConnection ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ S.qsmcConnection σ x)).2 fun X hX ↦ ?_
  have hφX := S.contMDiff_φ_apply hX
  refine ((((S.g.leviCivitaConnection.contMDiff_apply hX (by simpa using hσ')).add_section
      ((S.contMDiff_η_apply hσ').smul_section hφX)).sub_section
    ((contMDiff_metric_apply S.g hφX hσ').smul_section S.contMDiff_ξ)).congr fun x ↦ ?_)
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1; simp [qsmcConnection_apply]

/-- Smoothness instance for `qsmcConnection`. -/
instance instContMDiffCovariantDerivativeQsmcConnection [T2Space M] :
    ContMDiffCovariantDerivative S.qsmcConnection ∞ :=
  S.contMDiffCovariantDerivative_qsmcConnection

/-- Metric compatibility of `qsmcConnection` with `S.g`. -/
theorem qsmcConnection_isMetricCompatible : S.g.IsMetricCompatible S.qsmcConnection := by
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ u
  have hm := S.g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ u
  rw [hm, S.qsmcConnection_apply, S.qsmcConnection_apply]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.g_ξ_left, S.g_ξ_right, S.g.apply_comm x (Y x) (S.φ x u)]
  ring

/-- Torsion tensor of `qsmcConnection`: `T̄(u, v) = η(v) φ(u) - η(u) φ(v)`. -/
theorem qsmcConnection_torsion (x : M) (u v : TangentSpace I x) :
    S.qsmcConnection.torsion x u v = S.η x v • S.φ x u - S.η x u • S.φ x v := by
  have hLC : S.g.leviCivitaConnection.torsion x u v = 0 := by
    rw [S.g.isLeviCivitaConnection_leviCivitaConnection.torsion]; simp
  rw [torsion_apply_eq_extend] at hLC ⊢
  simp only [extend_apply_self, qsmcConnection_apply] at hLC ⊢
  have hsym := S.g_φ_comm x v u
  calc _ = (S.g.leviCivitaConnection (extend E v) x u -
        S.g.leviCivitaConnection (extend E u) x v -
        mlieBracket I (extend E u) (extend E v) x) +
        (S.η x v • S.φ x u - S.η x u • S.φ x v) +
        (S.g x (S.φ x v) u - S.g x (S.φ x u) v) • S.ξ x := by rw [sub_smul]; abel
    _ = S.η x v • S.φ x u - S.η x u • S.φ x v := by
        rw [hLC, hsym, sub_self, zero_smul, zero_add, add_zero]

/-- `qsmcConnection` is a quarter-symmetric metric connection for `S`. -/
theorem isQuarterSymmetricMetricConnection_qsmcConnection :
    S.IsQuarterSymmetricMetricConnection S.qsmcConnection :=
  ⟨S.qsmcConnection_isMetricCompatible, S.qsmcConnection_torsion⟩

/-- **Hayden uniqueness of the quarter-symmetric metric connection**: any metric-compatible
connection on `M` with quarter-symmetric torsion `T(u, v) = η(v) φ(u) - η(u) φ(v)` coincides with
`qsmcConnection` on every vector field differentiable at `x`. -/
theorem eq_qsmcConnection_of_isQuarterSymmetricMetric
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : S.IsQuarterSymmetricMetricConnection cov) {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    cov Y x u = S.qsmcConnection Y x u := by
  let U : TangentSpace I x → TangentSpace I x → TangentSpace I x := fun a b ↦
    cov (extend E b) x a - S.g.leviCivitaConnection (extend E b) x a
  have hcov_eq : cov Y x u - S.g.leviCivitaConnection Y x u = U u (Y x) := by
    have h1 := congrArg (fun L ↦ L u) (cov.difference_apply S.g.leviCivitaConnection hY)
    have h2 := congrArg (fun L ↦ L u) (cov.difference_apply_eq_extend S.g.leviCivitaConnection x
      (Y x))
    simpa only [sub_apply] using h1.symm.trans h2
  have hskew : ∀ a b c : TangentSpace I x, S.g x (U a b) c + S.g x b (U a c) = 0 := by
    intro a b c
    have h1 := hcov.1.mvfderiv_eq (mdifferentiableAt_extend I E b)
      (mdifferentiableAt_extend I E c) a
    have h2 := S.g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      (mdifferentiableAt_extend I E b) (mdifferentiableAt_extend I E c) a
    simp only [extend_apply_self] at h1 h2
    simp only [U, map_sub, sub_apply]
    linarith
  have htors : ∀ a b : TangentSpace I x,
      U a b - U b a = S.η x b • S.φ x a - S.η x a • S.φ x b := by
    intro a b
    have hLC : S.g.leviCivitaConnection.torsion x a b = 0 := by
      rw [S.g.isLeviCivitaConnection_leviCivitaConnection.torsion]; simp
    have hsub : U a b - U b a = cov.torsion x a b - S.g.leviCivitaConnection.torsion x a b := by
      rw [torsion_apply_eq_extend, torsion_apply_eq_extend]
      simp only [extend_apply_self, U]; abel
    rw [hsub, hcov.2 x a b, hLC, sub_zero]
  have hU_eq : U u (Y x) = S.qsmcOneForm x (Y x) u := by
    rw [← sub_eq_zero]
    refine (S.g.nondegenerate x).1 _ fun z ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply]
    have hs1 := hskew u (Y x) z
    have hs2 := hskew (Y x) z u
    have hs3 := hskew z u (Y x)
    have ht1 : S.g x (U u (Y x)) z - S.g x (U (Y x) u) z =
        S.η x (Y x) * S.g x (S.φ x u) z - S.η x u * S.g x (S.φ x (Y x)) z := by
      have := congrArg (fun w ↦ S.g x w z) (htors u (Y x))
      simpa only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] using this
    have ht2 : S.g x (U (Y x) z) u - S.g x (U z (Y x)) u =
        S.η x z * S.g x (S.φ x (Y x)) u - S.η x (Y x) * S.g x (S.φ x z) u := by
      have := congrArg (fun w ↦ S.g x w u) (htors (Y x) z)
      simpa only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] using this
    have ht3 : S.g x (U z u) (Y x) - S.g x (U u z) (Y x) =
        S.η x u * S.g x (S.φ x z) (Y x) - S.η x z * S.g x (S.φ x u) (Y x) := by
      have := congrArg (fun w ↦ S.g x w (Y x)) (htors z u)
      simpa only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] using this
    have hcomm1 : S.g x (Y x) (U u z) = S.g x (U u z) (Y x) := S.g.apply_comm x _ _
    have hcomm2 : S.g x z (U (Y x) u) = S.g x (U (Y x) u) z := S.g.apply_comm x _ _
    have hcomm3 : S.g x u (U z (Y x)) = S.g x (U z (Y x)) u := S.g.apply_comm x _ _
    have hφ1 := S.g_φ_comm x z u
    have hφ2 := S.g_φ_comm x z (Y x)
    have hφ3 := S.g_φ_comm x (Y x) u
    change S.g x (U u (Y x)) z - S.g x (S.qsmcOneForm x (Y x) u) z = 0
    rw [S.qsmcOneForm_apply]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.g_ξ_left]
    rw [hφ1, hφ3] at ht2
    rw [hφ2] at ht3
    rw [hcomm1] at hs1
    rw [hcomm2] at hs2
    rw [hcomm3] at hs3
    linear_combination (hs1 + hs2 - hs3 + ht1 - ht2 + ht3) / 2
  rw [S.qsmcConnection_def, addOneForm_apply, add_apply]
  exact eq_add_of_sub_eq' (hcov_eq.trans hU_eq)

/-- Covariant derivative of `ξ` under the quarter-symmetric metric connection:
`∇̄_u ξ = (α - 1) φ(u)`. -/
theorem qsmcConnection_ξ (x : M) (u : TangentSpace I x) :
    S.qsmcConnection S.ξ x u = (S.α x - 1) • S.φ x u := by
  rw [S.qsmcConnection_apply, S.leviCivita_ξ_eq_α_smul_φ, S.η_ξ, S.g_ξ_right, S.η_φ]
  module

/-- Helper computing the Levi-Civita covariant derivative of `qsmcOneForm`. -/
private theorem leviCivitaConnection_qsmcOneForm
    {X Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.g.leviCivitaConnection (fun y ↦ S.qsmcOneForm y (Z y) (Y y)) x (X x) -
        S.qsmcOneForm x (S.g.leviCivitaConnection Z x (X x)) (Y x) -
        S.qsmcOneForm x (Z x) (S.g.leviCivitaConnection Y x (X x)) =
      S.α x • ((S.g x (X x) (Z x) + S.η x (X x) * S.η x (Z x)) • S.φ x (Y x) -
        S.g x (S.φ x (Y x)) (Z x) • S.φ x (X x) +
        (S.η x (Y x) * S.η x (Z x)) • X x -
        (S.η x (Y x) * S.g x (X x) (Z x)) • S.ξ x) := by
  let cov := S.g.leviCivitaConnection
  have hφY := S.contMDiff_φ_apply hY
  have hφYd : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := hφY.mdifferentiable (by simp) x
  have hf1 : MDiffAt (fun y ↦ S.η y (Z y)) x := S.mdifferentiableAt_η_apply hZ x
  have hf2 : MDiffAt (fun y ↦ S.g y (S.φ y (Y y)) (Z y)) x :=
    (contMDiff_metric_apply S.g hφY hZ x).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ S.qsmcOneForm y (Z y) (Y y)) =
      (fun y ↦ S.η y (Z y)) • (fun y ↦ S.φ y (Y y)) -
      (fun y ↦ S.g y (S.φ y (Y y)) (Z y)) • S.ξ := by
    funext y; simp [qsmcOneForm_apply]
  have hd_f2 : mvfderiv I (fun y ↦ S.g y (S.φ y (Y y)) (Z y)) x (X x) =
      S.g x (S.φ x (cov Y x (X x))) (Z x) +
        S.α x * (S.g x (X x) (Y x) * S.η x (Z x) +
          2 * S.η x (X x) * S.η x (Y x) * S.η x (Z x) +
          S.η x (Y x) * S.g x (X x) (Z x)) +
        S.g x (S.φ x (Y x)) (cov Z x (X x)) := by
    rw [S.g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        hφYd (hZ.mdifferentiable (by simp) x) (X x),
      S.leviCivita_φ_apply hY x (X x)]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.g_ξ_left]
    ring
  change cov (fun y ↦ S.qsmcOneForm y (Z y) (Y y)) x (X x) - _ - _ = _
  rw [hfun,
    cov.isCovariantDerivativeOnUniv.sub (hf1.smul_section hφYd)
      (hf2.smul_section (S.mdifferentiableAt_ξ x)),
    sub_apply,
    cov.isCovariantDerivativeOnUniv.leibniz_apply hφYd hf1 (X x),
    cov.isCovariantDerivativeOnUniv.leibniz_apply (S.mdifferentiableAt_ξ x) hf2 (X x),
    S.mvfderiv_η_apply hZ x (X x), hd_f2, S.leviCivita_φ_apply hY x (X x),
    S.leviCivita_ξ_eq_α_smul_φ x (X x)]
  simp only [qsmcOneForm_apply]
  module

section QSMCCurvature

variable [T2Space M]

/-- **Curvature tensor of the quarter-symmetric metric connection**:
`R̄(u, v) w = R(u, v) w + (2 α - 1) (g(φ u, w) φ v - g(φ v, w) φ u)`
`+ α η(w) (η(v) u - η(u) v) + α (g(v, w) η(u) - g(u, w) η(v)) ξ`. -/
theorem curvatureTensor_qsmcConnection (x : M) (u v w : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u v w =
      S.g.leviCivitaConnection.curvatureTensor x u v w +
        (2 * S.α x - 1) • (S.g x (S.φ x u) w • S.φ x v - S.g x (S.φ x v) w • S.φ x u) +
        S.α x • (S.η x w • (S.η x v • u - S.η x u • v)) +
        S.α x • ((S.g x v w * S.η x u - S.g x u w * S.η x v) • S.ξ x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hA {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
      MDiffAt (T% fun y ↦ S.qsmcOneForm y (Z y) (U y)) x :=
    ((((S.contMDiff_η_apply hZ).smul_section (S.contMDiff_φ_apply hU)).sub_section
      ((contMDiff_metric_apply S.g (S.contMDiff_φ_apply hU) hZ).smul_section S.contMDiff_ξ)).congr
      fun y ↦ congrArg (TotalSpace.mk' E y) (S.qsmcOneForm_apply y (Z y) (U y))).mdifferentiable
      (by simp) x
  have hquad : S.qsmcOneForm x (S.qsmcOneForm x (Z x) (Y x)) (X x) -
      S.qsmcOneForm x (S.qsmcOneForm x (Z x) (X x)) (Y x) =
      S.g x (S.φ x (Y x)) (Z x) • S.φ x (X x) - S.g x (S.φ x (X x)) (Z x) • S.φ x (Y x) := by
    simp only [qsmcOneForm_apply, map_sub, map_smul, sub_apply, smul_apply, S.η_φ, S.η_ξ,
      S.g_ξ_right, S.g.apply_comm x (S.φ x (X x)) (S.φ x (Y x))]
    module
  rw [S.qsmcConnection.curvatureTensor_apply x hX hY hZ,
    S.g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ, qsmcConnection_def,
    curvatureOperator_addOneForm_of_torsion_eq_zero S.g.leviCivitaConnection
      S.g.isLeviCivitaConnection_leviCivitaConnection.torsion S.qsmcOneForm
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
      ((S.g.leviCivitaConnection.contMDiff_apply hX hZ).mdifferentiable (by simp) x)
      ((S.g.leviCivitaConnection.contMDiff_apply hY hZ).mdifferentiable (by simp) x)
      (hA hX) (hA hY),
    S.leviCivitaConnection_qsmcOneForm hY hZ x, S.leviCivitaConnection_qsmcOneForm hX hZ x,
    hquad, S.g_φ_eq_add x (X x) (Z x), S.g_φ_eq_add x (Y x) (Z x)]
  module

/-- **Ricci tensor of the quarter-symmetric metric connection**:
`Ric̄(v, w) = Ric(v, w) + (α - 1) g(v, w) + (n α - 1) η(v) η(w) - (2 α - 1) tr(φ) g(φ v, w)`. -/
theorem ricciTensor_qsmcConnection (x : M) (v w : TangentSpace I x) :
    S.qsmcConnection.ricciTensor x v w =
      S.g.leviCivitaConnection.ricciTensor x v w +
        (S.α x - 1) * S.g x v w +
        ((Module.finrank ℝ E : ℝ) * S.α x - 1) * S.η x v * S.η x w -
        (2 * S.α x - 1) * LinearMap.trace ℝ (TangentSpace I x) (S.φ x).toLinearMap *
          S.g x (S.φ x v) w := by
  rw [S.qsmcConnection.ricciTensor_apply x v w,
    S.g.leviCivitaConnection.ricciTensor_apply x v w]
  let gw : TangentSpace I x →ₗ[ℝ] ℝ := (S.g x w).toLinearMap
  have hL : (((S.qsmcConnection.curvatureTensor x).flip v).flip w) =
      (((S.g.leviCivitaConnection.curvatureTensor x).flip v).flip w) +
        (2 * S.α x - 1) • ((gw ∘ₗ (S.φ x).toLinearMap).smulRight (S.φ x v) -
          S.g x (S.φ x v) w • (S.φ x).toLinearMap) +
        S.α x • (S.η x w • (S.η x v • LinearMap.id - (S.η x).toLinearMap.smulRight v)) +
        S.α x • ((S.g x v w • (S.η x).toLinearMap - S.η x v • gw).smulRight (S.ξ x)) := by
    ext u
    change S.qsmcConnection.curvatureTensor x u v w = _
    rw [S.curvatureTensor_qsmcConnection x u v w]
    change _ = S.g.leviCivitaConnection.curvatureTensor x u v w +
        (2 * S.α x - 1) • (S.g x w (S.φ x u) • S.φ x v - S.g x (S.φ x v) w • S.φ x u) +
        S.α x • (S.η x w • (S.η x v • u - S.η x u • v)) +
        S.α x • ((S.g x v w * S.η x u - S.η x v * S.g x w u) • S.ξ x)
    rw [S.g.apply_comm x w u, S.g.apply_comm x w (S.φ x u)]
    module
  rw [hL]
  simp only [map_add, map_sub, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id,
    smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, gw]
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := rfl
  rw [hdim, S.φ_apply_φ_eq_φ, S.g.apply_comm x w (S.φ x v), S.η_ξ, S.g_ξ_right,
    S.g_φ_eq_add x v w]
  ring

/-- **Ricci operator of the quarter-symmetric metric connection**:
`Q̄ v = Q v + (α - 1) v + ((n α - 1) η(v)) ξ - ((2 α - 1) tr(φ)) φ v`. -/
theorem ricciOp_qsmcConnection (x : M) (v : TangentSpace I x) :
    S.g.ricciOp S.qsmcConnection x v =
      S.g.ricciOp S.g.leviCivitaConnection x v + (S.α x - 1) • v +
        (((Module.finrank ℝ E : ℝ) * S.α x - 1) * S.η x v) • S.ξ x -
        ((2 * S.α x - 1) * LinearMap.trace ℝ (TangentSpace I x) (S.φ x).toLinearMap) •
          S.φ x v := by
  rw [← sub_eq_zero]
  refine (S.g.nondegenerate x).1 _ fun w ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply,
    S.g.apply_ricciOp_apply S.qsmcConnection x v w, S.ricciTensor_qsmcConnection x v w]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.g.apply_ricciOp_apply S.g.leviCivitaConnection x v w, S.g_ξ_left]
  ring

/-- **Scalar curvature of the quarter-symmetric metric connection**:
`r̄ = r - (2 α - 1) (tr φ)² - (dim M - 1)`. -/
theorem scalarCurvature_qsmcConnection (x : M) :
    S.g.scalarCurvature S.qsmcConnection x =
      S.g.scalarCurvature S.g.leviCivitaConnection x -
        (2 * S.α x - 1) * (LinearMap.trace ℝ (TangentSpace I x) (S.φ x).toLinearMap) ^ 2 -
        ((Module.finrank ℝ E : ℝ) - 1) := by
  rw [S.g.scalarCurvature_eq_trace_ricciOp S.qsmcConnection x,
    S.g.scalarCurvature_eq_trace_ricciOp S.g.leviCivitaConnection x]
  have hQ : S.g.ricciOp S.qsmcConnection x =
      S.g.ricciOp S.g.leviCivitaConnection x + (S.α x - 1) • LinearMap.id +
        ((Module.finrank ℝ E : ℝ) * S.α x - 1) • (S.η x).toLinearMap.smulRight (S.ξ x) -
        ((2 * S.α x - 1) * LinearMap.trace ℝ (TangentSpace I x) (S.φ x).toLinearMap) •
          (S.φ x).toLinearMap := by
    ext v
    rw [S.ricciOp_qsmcConnection x v]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, mul_smul]
  rw [hQ]
  simp only [map_sub, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    smul_eq_mul, ContinuousLinearMap.coe_coe, S.η_ξ]
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := rfl
  rw [hdim, S.trace_φ]
  ring

/-- **Reeb curvature identity for `qsmcConnection`** (right slot):
`R̄(u, v) ξ = (α² - α - ρ) (η(v) u - η(u) v)`. -/
theorem curvatureTensor_qsmcConnection_ξ_right (x : M) (u v : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u v (S.ξ x) =
      (S.α x ^ 2 - S.α x - S.ρ x) • (S.η x v • u - S.η x u • v) := by
  rw [S.curvatureTensor_qsmcConnection x u v (S.ξ x), S.curvatureTensor_ξ_right x u v,
    S.g_ξ_right, S.g_ξ_right, S.g_ξ_right, S.g_ξ_right, S.η_φ, S.η_φ, S.η_ξ]
  module

/-- **Reeb curvature identity for `qsmcConnection`** (left slot):
`R̄(ξ, v) w = (α² - α - ρ) (g(v, w) ξ - η(w) v)`. -/
theorem curvatureTensor_qsmcConnection_ξ_left (x : M) (v w : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x (S.ξ x) v w =
      (S.α x ^ 2 - S.α x - S.ρ x) • (S.g x v w • S.ξ x - S.η x w • v) := by
  rw [S.curvatureTensor_qsmcConnection x (S.ξ x) v w, S.curvatureTensor_ξ_left x v w,
    S.φ_ξ, S.η_ξ, S.g_ξ_left]
  simp only [map_zero, zero_apply, zero_smul, smul_zero]
  module

/-- **Reeb curvature identity for `qsmcConnection`** (middle slot):
`R̄(u, ξ) w = (α² - α - ρ) (η(w) u - g(u, w) ξ)`. -/
theorem curvatureTensor_qsmcConnection_ξ_mid (x : M) (u w : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u (S.ξ x) w =
      (S.α x ^ 2 - S.α x - S.ρ x) • (S.η x w • u - S.g x u w • S.ξ x) := by
  rw [S.qsmcConnection.curvatureTensor_antisymm x u (S.ξ x), LinearMap.neg_apply,
    S.curvatureTensor_qsmcConnection_ξ_left x u w]
  module

/-- **Symmetry of the Ricci tensor of `qsmcConnection`**: `Ric̄(u, v) = Ric̄(v, u)`. -/
theorem ricciTensor_qsmcConnection_comm (x : M) (u v : TangentSpace I x) :
    S.qsmcConnection.ricciTensor x u v = S.qsmcConnection.ricciTensor x v u := by
  rw [S.ricciTensor_qsmcConnection x u v, S.ricciTensor_qsmcConnection x v u,
    S.g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v,
    S.g.apply_comm x u v, S.g_φ_comm x u v]
  ring

/-- **Ricci curvature of `qsmcConnection` along `ξ`** (right slot):
`Ric̄(u, ξ) = (dim M - 1) (α² - α - ρ) η(u)`. -/
theorem ricciTensor_qsmcConnection_ξ_right (x : M) (u : TangentSpace I x) :
    S.qsmcConnection.ricciTensor x u (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * (S.α x ^ 2 - S.α x - S.ρ x) * S.η x u := by
  rw [S.ricciTensor_qsmcConnection x u (S.ξ x), S.ricciTensor_ξ_right x u,
    S.g_ξ_right, S.g_ξ_right, S.η_φ, S.η_ξ]
  ring

/-- **Ricci operator of `qsmcConnection` on `ξ`**:
`Q̄ ξ = ((dim M - 1) (α² - α - ρ)) • ξ`. -/
theorem ricciOp_qsmcConnection_ξ (x : M) :
    S.g.ricciOp S.qsmcConnection x (S.ξ x) =
      (((Module.finrank ℝ E : ℝ) - 1) * (S.α x ^ 2 - S.α x - S.ρ x)) • S.ξ x := by
  rw [S.ricciOp_qsmcConnection x (S.ξ x), S.ricciOp_ξ x, S.φ_ξ, S.η_ξ]
  module

/-- **First Bianchi identity for `qsmcConnection`**:
`R̄(u, v) w + R̄(v, w) u + R̄(w, u) v = 0`. -/
theorem curvatureTensor_qsmcConnection_cyclic_eq_zero (x : M) (u v w : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u v w + S.qsmcConnection.curvatureTensor x v w u +
      S.qsmcConnection.curvatureTensor x w u v = 0 := by
  let _ : IsManifold I 3 M := IsManifold.of_le (m := 3) (n := ∞) (by simp)
  have hB := S.g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero
    S.g.isLeviCivitaConnection_leviCivitaConnection.torsion x u v w
  rw [S.curvatureTensor_qsmcConnection x u v w, S.curvatureTensor_qsmcConnection x v w u,
    S.curvatureTensor_qsmcConnection x w u v, S.g_φ_comm x w u, S.g_φ_comm x v u,
    S.g_φ_comm x w v, S.g.apply_comm x u w, S.g.apply_comm x u v, S.g.apply_comm x v w]
  calc _ = (S.g.leviCivitaConnection.curvatureTensor x u v w +
        S.g.leviCivitaConnection.curvatureTensor x v w u +
        S.g.leviCivitaConnection.curvatureTensor x w u v) := by module
    _ = 0 := hB

/-- **First-pair antisymmetry for `qsmcConnection`**:
`g(R̄(u, v) w, z) + g(R̄(v, u) w, z) = 0`. -/
theorem g_curvatureTensor_qsmcConnection_skew_left (x : M) (u v w z : TangentSpace I x) :
    S.g x (S.qsmcConnection.curvatureTensor x u v w) z +
      S.g x (S.qsmcConnection.curvatureTensor x v u w) z = 0 := by
  rw [S.qsmcConnection.curvatureTensor_antisymm x v u, LinearMap.neg_apply, map_neg,
    neg_apply, add_neg_cancel]

/-- **Second-pair antisymmetry for `qsmcConnection`**:
`g(R̄(u, v) w, z) + g(R̄(u, v) z, w) = 0`. -/
theorem g_curvatureTensor_qsmcConnection_skew_right (x : M) (u v w z : TangentSpace I x) :
    S.g x (S.qsmcConnection.curvatureTensor x u v w) z +
      S.g x (S.qsmcConnection.curvatureTensor x u v z) w = 0 := by
  have h := S.qsmcConnection_isMetricCompatible.apply_curvatureTensor_eq_neg x u v w z
  rw [S.g.apply_comm x w] at h
  linarith

/-- **Pair-interchange symmetry for `qsmcConnection`**:
`g(R̄(u, v) w, z) - g(R̄(w, z) u, v) = 0`. -/
theorem g_curvatureTensor_qsmcConnection_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.g x (S.qsmcConnection.curvatureTensor x u v w) z -
      S.g x (S.qsmcConnection.curvatureTensor x w z u) v = 0 := by
  have hLC := S.g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs
    x u v w z
  rw [S.curvatureTensor_qsmcConnection x u v w, S.curvatureTensor_qsmcConnection x w z u]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, S.g_ξ_left]
  rw [hLC, S.g_φ_comm x z u, S.g_φ_comm x w u, S.g_φ_comm x z v, S.g_φ_comm x w v,
    S.g.apply_comm x u z, S.g.apply_comm x u w, S.g.apply_comm x z v, S.g.apply_comm x w v]
  ring

end QSMCCurvature

end QSMC

end LorentzianConcircularStructure

/-! ### 5. Canonical GRW Warped-Product `(LCS)_n` Constructor and Witnesses -/

section GRWConstructor

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

/-- **Canonical GRW warped-product `(LCS)_n` structure** on `U ×_f F`: for an open subset
`U : Opens ℝ`, a smooth positive warping function `f : U → ℝ` with everywhere-nonzero time
derivative `f'(t) ≠ 0`, and a smooth Riemannian manifold `(F, gF)`, the GRW metric
`-dt² + f(t)² g_F` with unit time field `ξ = ∂_t` and concircular factor `α(t, y) = f'(t) / f(t)`
is a smooth Lorentzian concircular structure manifold. -/
def grwLorentzianConcircularStructure (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf'_ne : ∀ t : U, timeDeriv U f t ≠ 0)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod JF) (U × F) where
  g := grwWarpedMetric U f hf hf_pos gF
  isLorentzian := by
    have hdim : Module.finrank ℝ (ℝ × EF) - 1 = Module.finrank ℝ EF := by
      rw [Module.finrank_prod, Module.finrank_self]; omega
    rw [hdim]
    exact isLorentzianMetric_grwWarpedMetric U f hf hf_pos gF
  ξ := grwUnitTimeField (JF := JF) U F
  contMDiff_ξ := contMDiff_grwUnitTimeField (JF := JF) U
  g_ξ_ξ p := grwWarpedMetric_grwUnitTimeField_self U f hf hf_pos gF p
  α p := timeDeriv U f p.1 / f p.1
  contMDiff_α :=
    ((contMDiff_timeDeriv hf).div₀ hf fun t ↦ (hf_pos t).ne').comp contMDiff_fst
  α_ne_zero p := div_ne_zero (hf'_ne p.1) (hf_pos p.1).ne'
  leviCivita_ξ p u := by
    apply (tangentSpaceProdEquiv p).injective
    rw [leviCivitaConnection_grwUnitTimeField U f hf hf_pos gF p u]
    have hgξ : grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) =
        -(NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)) := by
      rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
        fromTangentSpace_openRealUnitField]
      simp
    rw [hgξ, map_smul, map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField]
    refine Prod.ext ?_ ?_
    · set c : ℝ := NormedSpace.fromTangentSpace p.1.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)
      have hdecomp : (tangentSpaceProdEquiv p u).1 = c • openRealUnitField U p.1 :=
        eq_smul_openRealUnitField U p.1 (tangentSpaceProdEquiv p u).1
      change (0 : TangentSpace 𝓘(ℝ, ℝ) p.1) =
        (timeDeriv U f p.1 / f p.1) •
          ((tangentSpaceProdEquiv p u).1 + (-c) • openRealUnitField U p.1)
      rw [hdecomp, neg_smul, add_neg_cancel, smul_zero]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_zero, add_zero]
  mvfderiv_α p u := by
    let α₁ : U → ℝ := fun t ↦ timeDeriv U f t / f t
    have hα_eq : (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) = α₁ ∘ Prod.fst := rfl
    have hξ_def : grwUnitTimeField (JF := JF) U F p =
        prodVectorField (openRealUnitField U) (fun _ : F ↦ 0) p := by
      rw [grwUnitTimeField_def]
    have hgξ : grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) =
        -(NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)) := by
      rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
        fromTangentSpace_openRealUnitField]
      simp
    have hmv_u : mvfderiv (𝓘(ℝ, ℝ).prod JF) (α₁ ∘ Prod.fst) p u =
        mvfderiv 𝓘(ℝ, ℝ) α₁ p.1 (tangentSpaceProdEquiv p u).1 := by
      rw [TauCeti.mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply]
    have hmv_ξ : mvfderiv (𝓘(ℝ, ℝ).prod JF) (α₁ ∘ Prod.fst) p (grwUnitTimeField (JF := JF) U F p) =
        timeDeriv U α₁ p.1 := by
      rw [hξ_def, TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, ← timeDeriv_def]
    rw [hα_eq, hmv_u, hmv_ξ, mvfderiv_openReal_eq_mul_timeDeriv, hgξ]
    ring

/-- The concircular factor of `grwLorentzianConcircularStructure` is `f'(t) / f(t)`. -/
@[simp, grind =]
theorem grwLorentzianConcircularStructure_α (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf'_ne : ∀ t : U, timeDeriv U f t ≠ 0)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F) :
    (grwLorentzianConcircularStructure U f hf hf_pos hf'_ne gF).α p =
      timeDeriv U f p.1 / f p.1 := by rfl

/-- The underlying metric of `grwLorentzianConcircularStructure` is `grwWarpedMetric`. -/
@[simp, grind =]
theorem grwLorentzianConcircularStructure_g (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf'_ne : ∀ t : U, timeDeriv U f t ≠ 0)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    (grwLorentzianConcircularStructure U f hf hf_pos hf'_ne gF).g =
      grwWarpedMetric U f hf hf_pos gF := by rfl

/-- The characteristic vector field of `grwLorentzianConcircularStructure` is `grwUnitTimeField`. -/
@[simp, grind =]
theorem grwLorentzianConcircularStructure_ξ (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf'_ne : ∀ t : U, timeDeriv U f t ≠ 0)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    (grwLorentzianConcircularStructure U f hf hf_pos hf'_ne gF).ξ =
      grwUnitTimeField (JF := JF) U F := by rfl

end GRWConstructor

section Witnesses

/-- Exponentially warped `4`-dimensional GRW `(LCS)_4`-structure on
`(Set.univ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)` with warping function `f(t) = exp (c * t)` for
`c ≠ 0`. Its concircular factor is constant `α = c` and `ρ = 0`. -/
def expGrwLorentzianConcircularStructure (c : ℝ) (hc : c ≠ 0) :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :=
  grwLorentzianConcircularStructure (⊤ : Opens ℝ)
    (fun t : (⊤ : Opens ℝ) ↦ Real.exp (c * t.val))
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_subtypeVal)
    (fun t ↦ Real.exp_pos _)
    (fun t ↦ by
      have hdiff : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (c * r)) t.val :=
        ((differentiableAt_id.const_mul c).exp)
      have htd : timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ Real.exp (c * s.val)) t =
          deriv (fun r : ℝ ↦ Real.exp (c * r)) t.val :=
        timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := fun r : ℝ ↦ Real.exp (c * r)) hdiff
      have hderiv : deriv (fun r : ℝ ↦ Real.exp (c * r)) t.val = Real.exp (c * t.val) * c := by
        have hhd : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * t.val) * c) t.val := by
          simpa using ((hasDerivAt_id t.val).const_mul c).exp
        exact hhd.deriv
      rw [htd, hderiv]
      exact mul_ne_zero (Real.exp_pos _).ne' hc)
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (by simp))

/-- Pointwise evaluation of `(expGrwLorentzianConcircularStructure c hc).g`. -/
@[simp, grind =]
theorem expGrwLorentzianConcircularStructure_g_apply (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    (expGrwLorentzianConcircularStructure c hc).g p v w =
      -(NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        Real.exp (c * p.1.val) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
            (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [expGrwLorentzianConcircularStructure, grwLorentzianConcircularStructure_g,
    grwWarpedMetric_apply, ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- On `expGrwLorentzianConcircularStructure c hc`, the characteristic vector field is
`grwUnitTimeField`. -/
@[simp, grind =]
theorem expGrwLorentzianConcircularStructure_ξ (c : ℝ) (hc : c ≠ 0) :
    (expGrwLorentzianConcircularStructure c hc).ξ =
      grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) := by
  rw [expGrwLorentzianConcircularStructure, grwLorentzianConcircularStructure_ξ]

/-- On `expGrwLorentzianConcircularStructure c hc`, the concircular factor is identically `c`. -/
@[simp, grind =]
theorem expGrwLorentzianConcircularStructure_α (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (expGrwLorentzianConcircularStructure c hc).α p = c := by
  rw [expGrwLorentzianConcircularStructure, grwLorentzianConcircularStructure_α]
  have hdiff : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (c * r)) p.1.val :=
    (differentiableAt_id.const_mul c).exp
  have htd : timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ Real.exp (c * s.val)) p.1 =
      deriv (fun r : ℝ ↦ Real.exp (c * r)) p.1.val :=
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := fun r : ℝ ↦ Real.exp (c * r)) hdiff
  have hderiv : deriv (fun r : ℝ ↦ Real.exp (c * r)) p.1.val = Real.exp (c * p.1.val) * c := by
    have hhd : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * p.1.val) * c) p.1.val := by
      simpa using ((hasDerivAt_id p.1.val).const_mul c).exp
    exact hhd.deriv
  rw [htd, hderiv, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- On `expGrwLorentzianConcircularStructure c hc`, the scalar function `ρ` vanishes identically. -/
@[simp, grind =]
theorem expGrwLorentzianConcircularStructure_ρ (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (expGrwLorentzianConcircularStructure c hc).ρ p = 0 := by
  rw [LorentzianConcircularStructure.ρ_def]
  have hconst : (expGrwLorentzianConcircularStructure c hc).α = fun _ ↦ c :=
    funext (expGrwLorentzianConcircularStructure_α c hc)
  rw [hconst, mvfderiv_const, zero_apply, neg_zero]

/-- **Non-vacuity and LP-Sasakian separation witnesses** on `ℝ × ℝ³`: taking `f(t) = exp(t)` gives
an LP-Sasakian (`α = 1`, `ρ = 0`) `(LCS)_4`-structure, whereas taking `f(t) = exp(2 t)` gives a
strictly non-LP-Sasakian (`α = 2 ≠ 1`, `ρ = 0`) `(LCS)_4`-structure. -/
theorem exists_lorentzianConcircularStructure_lpSasakian_and_nonLpSasakian :
    ∃ (S₁ S₂ : LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))),
      (∀ p, S₁.α p = 1 ∧ S₁.ρ p = 0) ∧
      (∀ p, S₂.α p = 2 ∧ S₂.α p ≠ 1 ∧ S₂.ρ p = 0) :=
  ⟨expGrwLorentzianConcircularStructure 1 one_ne_zero,
   expGrwLorentzianConcircularStructure 2 (by norm_num),
   fun p ↦ ⟨expGrwLorentzianConcircularStructure_α 1 one_ne_zero p,
            expGrwLorentzianConcircularStructure_ρ 1 one_ne_zero p⟩,
   fun p ↦ ⟨expGrwLorentzianConcircularStructure_α 2 (by norm_num) p,
            by rw [expGrwLorentzianConcircularStructure_α]; norm_num,
            expGrwLorentzianConcircularStructure_ρ 2 (by norm_num) p⟩⟩

end Witnesses

end TauCeti.Manifold
