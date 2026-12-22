module

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Yamabe Solitons, Gradient Yamabe Solitons, and Quasi-Yamabe Solitons

This module develops general and gradient Yamabe solitons together with quasi-Yamabe and gradient
quasi-Yamabe solitons on smooth Riemannian manifolds $(M, g)$, directly over the metric Lie
derivative tensor `TauCeti.Manifold.lieDerivMetric`:

1. **Yamabe and gradient Yamabe solitons**: `RiemannianGeometry.IsYamabeSoliton`
   ($\frac{1}{2}\mathcal{L}_V g = (\mathrm{Scal} - \lambda) g$) and
   `RiemannianGeometry.IsGradientYamabeSoliton` ($\mathrm{Hess}\,f = (\mathrm{Scal} - \lambda) g$),
   together with the conformal Killing equivalence
   `RiemannianGeometry.isYamabeSoliton_iff_isConformalKillingFieldWith`, Killing scalar-curvature
   rigidity, divergence and Laplacian trace laws, and the gradient-soliton bridge.
2. **Metric Lie-derivative rescaling and unit-field orthogonality**: the Leibniz rescaling identity
   `RiemannianGeometry.lieDerivMetric_smul` for $\mathcal{L}_{b W} g$ and automatic vanishing of
   $(\mathcal{L}_\xi g)(\xi, \xi)$ for smooth unit vector fields $\xi$.
3. **Quasi-Yamabe and gradient quasi-Yamabe solitons**:
   `RiemannianGeometry.IsQuasiYamabeSoliton`
   ($\frac{1}{2}\mathcal{L}_V g = (\mathrm{Scal} - \lambda) g + \alpha\,V^\flat \otimes V^\flat$)
   and `RiemannianGeometry.IsGradientQuasiYamabeSoliton`
   ($\mathrm{Hess}\,f = (\mathrm{Scal} - \lambda) g + \alpha\,df \otimes df$), reduction to Yamabe
   solitons at $\alpha = 0$, zero-field constant scalar curvature characterization, divergence and
   Laplacian trace formulas, the collinear directional derivative formula along $V = b\,\xi$, and
   the gradient bridge.
4. **Euclidean witnesses**: radial Yamabe solitons, quadratic gradient Yamabe solitons, an
   anisotropic linear non-soliton on $\mathbb{R}^3$, and a zero-field quasi-Yamabe soliton with
   nonconstant $\alpha(x) = \|x\|^2$ on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `RiemannianGeometry.IsYamabeSoliton`, `RiemannianGeometry.isYamabeSoliton_iff`,
  `RiemannianGeometry.isYamabeSoliton_iff_isConformalKillingFieldWith`,
  `RiemannianGeometry.IsYamabeSoliton.isConformalKillingFieldWith`,
  `RiemannianGeometry.IsYamabeSoliton.scalarCurvature_eq_of_isKillingField`,
  `RiemannianGeometry.IsYamabeSoliton.divergence_eq`: general Yamabe solitons, conformal Killing
  bridge, Killing reduction, and divergence identity.
- `RiemannianGeometry.IsGradientYamabeSoliton`, `RiemannianGeometry.isGradientYamabeSoliton_iff`,
  `RiemannianGeometry.isGradientYamabeSoliton_iff_isYamabeSoliton_mgradient`,
  `RiemannianGeometry.IsGradientYamabeSoliton.laplaceBeltrami_eq`: gradient Yamabe solitons and
  gradient-to-general bridge.
- `RiemannianGeometry.lieDerivMetric_smul`,
  `RiemannianGeometry.inner_leviCivitaConnection_self_eq_zero_of_inner_eq_one`,
  `RiemannianGeometry.lieDerivMetric_self_eq_zero_of_inner_eq_one`: metric Lie-derivative rescaling
  and unit-field identities.
- `RiemannianGeometry.IsQuasiYamabeSoliton`, `RiemannianGeometry.isQuasiYamabeSoliton_iff`,
  `RiemannianGeometry.isYamabeSoliton_iff_isQuasiYamabeSoliton_zero`,
  `RiemannianGeometry.isQuasiYamabeSoliton_zero_iff`,
  `RiemannianGeometry.IsQuasiYamabeSoliton.scalarCurvature_eq_of_zero`,
  `RiemannianGeometry.IsQuasiYamabeSoliton.divergence_eq`,
  `RiemannianGeometry.IsQuasiYamabeSoliton.mvfderiv_collinear_self`: quasi-Yamabe solitons,
  reductions, divergence trace, and collinear derivative formula.
- `RiemannianGeometry.IsGradientQuasiYamabeSoliton`,
  `RiemannianGeometry.isGradientQuasiYamabeSoliton_iff`,
  `RiemannianGeometry.isGradientYamabeSoliton_iff_isGradientQuasiYamabeSoliton_zero`,
  `RiemannianGeometry.isGradientQuasiYamabeSoliton_iff_isQuasiYamabeSoliton_mgradient`,
  `RiemannianGeometry.IsGradientQuasiYamabeSoliton.laplaceBeltrami_eq`: gradient quasi-Yamabe
  solitons and bridge.
- `RiemannianGeometry.isYamabeSoliton_euclideanRadial`,
  `RiemannianGeometry.isGradientYamabeSoliton_euclideanQuadratic`,
  `RiemannianGeometry.not_isYamabeSoliton_euclideanAnisotropic`,
  `RiemannianGeometry.isQuasiYamabeSoliton_euclideanZero_nonconst`: Euclidean soliton and
  non-soliton witnesses.

## References

* Dibakar Dey, Pradip Majhi, *Almost Kenmotsu metric as quasi Yamabe soliton*, arXiv:2005.01552
  (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Yamabe and gradient Yamabe solitons -/

section YamabeSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section Definitions

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **Yamabe soliton** on a smooth Riemannian manifold $(M, g)$: a smooth vector field `V` and
constant `λ : ℝ` solving `(1 / 2) 𝓛_V g = (Scal - λ) g`. -/
structure IsYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise Yamabe soliton equation `(1 / 2) 𝓛_V g = (Scal - λ) g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v =
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v

/-- A **gradient Yamabe soliton** on a smooth Riemannian manifold $(M, g)$: a smooth potential
function `f : M → ℝ` and constant `λ : ℝ` solving `Hess f = (Scal - λ) g`. -/
structure IsGradientYamabeSoliton (f : M → ℝ) (lam : ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Pointwise gradient Yamabe soliton equation `Hess f = (Scal - λ) g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v =
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v

end Definitions

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unpacked characterization of `IsYamabeSoliton`. -/
@[simp, grind =]
theorem isYamabeSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsYamabeSoliton I V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v =
          ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) *
            inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsGradientYamabeSoliton`. -/
@[simp, grind =]
theorem isGradientYamabeSoliton_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientYamabeSoliton I f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v =
          ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) *
            inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Conformal Killing characterization of Yamabe solitons**: `V` is a Yamabe soliton with
constant `λ` if and only if `V` is a conformal Killing vector field with conformal factor
`Scal - λ`. -/
theorem isYamabeSoliton_iff_isConformalKillingFieldWith {V : Π x : M, TangentSpace I x}
    {lam : ℝ} :
    IsYamabeSoliton I V lam ↔
      IsConformalKillingFieldWith I
        (fun x ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) V := by
  rw [isYamabeSoliton_iff, isConformalKillingFieldWith_iff_lieDerivMetric_eq]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  constructor <;> intro h <;> linarith

/-- Every Yamabe soliton `(V, λ)` is a conformal Killing vector field with conformal factor
`Scal - λ`. -/
theorem IsYamabeSoliton.isConformalKillingFieldWith {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsYamabeSoliton I V lam) :
    IsConformalKillingFieldWith I
      (fun x ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) V :=
  isYamabeSoliton_iff_isConformalKillingFieldWith.1 hsol

/-- **Killing reduction for Yamabe solitons**: on a positive-dimensional Riemannian manifold, if
`(V, λ)` is a Yamabe soliton with a Killing potential field `V`, then `Scal(x) = λ` everywhere. -/
theorem IsYamabeSoliton.scalarCurvature_eq_of_isKillingField {V : Π x : M, TangentSpace I x}
    {lam : ℝ} (hsol : IsYamabeSoliton I V lam) (hK : IsKillingField I V)
    (hdim : 0 < Module.finrank ℝ E) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = lam := by
  have heq := hsol.isConformalKillingFieldWith.conformalFactor_unique
    hK.isConformalKillingFieldWith_zero hdim
  have hx := congrFun heq x
  dsimp only [Pi.zero_apply] at hx
  linarith

/-- **Divergence identity for Yamabe solitons**: `div V(x) = dim(E) * (Scal(x) - λ)`. -/
theorem IsYamabeSoliton.divergence_eq {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsYamabeSoliton I V lam) (x : M) :
    divergence I V x =
      (Module.finrank ℝ E : ℝ) *
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) :=
  hsol.isConformalKillingFieldWith.divergence_eq x

/-- **Gradient Yamabe soliton bridge**: a smooth function `f` defines a gradient Yamabe soliton
`IsGradientYamabeSoliton I f lam` iff `IsYamabeSoliton I (mgradient I f) lam`. -/
theorem isGradientYamabeSoliton_iff_isYamabeSoliton_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} :
    IsGradientYamabeSoliton I f lam ↔ IsYamabeSoliton I (mgradient I f) lam := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  rw [isGradientYamabeSoliton_iff, isYamabeSoliton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hG, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hf, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v]; have hx := h x u v; linarith
  · have hx := h x u v; rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v] at hx; linarith

/-- **Laplace–Beltrami trace identity for gradient Yamabe solitons**:
`Δ f(x) = dim(E) * (Scal(x) - λ)`. -/
theorem IsGradientYamabeSoliton.laplaceBeltrami_eq {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientYamabeSoliton I f lam) (x : M) :
    laplaceBeltrami I f x =
      (Module.finrank ℝ E : ℝ) *
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) := by
  rw [laplaceBeltrami_def]
  exact ((isGradientYamabeSoliton_iff_isYamabeSoliton_mgradient hsol.contMDiff).1
    hsol).divergence_eq x

end YamabeSoliton

/-! ### 2. Metric Lie-derivative rescaling and unit-field identities -/

section MetricLieRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Metric Lie-derivative rescaling identity**: for a smooth scalar function `b : M → ℝ` and a
smooth vector field `W`,
`(𝓛_{b W} g)_x(u, v) = db_x(u) ⟪W x, v⟫ + db_x(v) ⟪W x, u⟫ + b(x) (𝓛_W g)_x(u, v)`. -/
theorem lieDerivMetric_smul (b : M → ℝ) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (W : Π x : M, TangentSpace I x) (hW : CMDiff ∞ (T% W))
    (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I (b • W) x u v =
      mvfderiv I b x u * inner ℝ (W x) v + mvfderiv I b x v * inner ℝ (W x) u +
        b x * lieDerivMetric I W x u v := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz
    (hW.mdifferentiableAt (x := x) (by simp)) (hb.mdifferentiableAt (x := x) (by simp))
  have hcu : cov (b • W) x u = b x • cov W x u + mvfderiv I b x u • W x := by
    have hu := congrArg (fun L ↦ L u) hleib
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hu
  have hcv : cov (b • W) x v = b x • cov W x v + mvfderiv I b x v • W x := by
    have hv := congrArg (fun L ↦ L v) hleib
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hv
  rw [lieDerivMetric_apply, lieDerivMetric_apply]
  change inner ℝ (cov (b • W) x u) v + inner ℝ u (cov (b • W) x v) = _
  rw [hcu, hcv, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm u (W x)]
  ring

/-- For a smooth vector field `ξ` of constant unit squared length (`∀ y, ⟪ξ y, ξ y⟫ = 1`),
metric compatibility implies `⟪∇_u ξ, ξ x⟫ = 0` for every `x : M` and `u ∈ T_x M`. -/
theorem inner_leviCivitaConnection_self_eq_zero_of_inner_eq_one
    {ξ : Π x : M, TangentSpace I x} (hξ : CMDiff ∞ (T% ξ))
    (hunit : ∀ y : M, inner ℝ (ξ y) (ξ y) = 1) (x : M) (u : TangentSpace I x) :
    inner ℝ (CovariantDerivative.leviCivitaConnection I M ξ x u) (ξ x) = 0 := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have hm := hcov.mvfderiv_inner_eq (FiberBundle.extend E u)
    (hξ.mdifferentiableAt (x := x) (by simp)) (hξ.mdifferentiableAt (x := x) (by simp))
  simp only [FiberBundle.extend_apply_self] at hm
  have hconst : (fun y ↦ inner ℝ (ξ y) (ξ y)) = fun _ : M ↦ (1 : ℝ) := funext hunit
  rw [hconst, mvfderiv_const, zero_apply, real_inner_comm (ξ x)] at hm
  rw [real_inner_comm]
  linarith

/-- For a smooth vector field `ξ` of constant unit squared length (`∀ y, ⟪ξ y, ξ y⟫ = 1`),
`(𝓛_ξ g)_x(ξ x, ξ x) = 0` at every point `x : M`. -/
theorem lieDerivMetric_self_eq_zero_of_inner_eq_one
    {ξ : Π x : M, TangentSpace I x} (hξ : CMDiff ∞ (T% ξ))
    (hunit : ∀ y : M, inner ℝ (ξ y) (ξ y) = 1) (x : M) :
    lieDerivMetric I ξ x (ξ x) (ξ x) = 0 := by
  have h0 := inner_leviCivitaConnection_self_eq_zero_of_inner_eq_one hξ hunit x (ξ x)
  rw [lieDerivMetric_apply, h0, zero_add, real_inner_comm, h0]

end MetricLieRescaling

/-! ### 3. Quasi-Yamabe and gradient quasi-Yamabe solitons -/

section QuasiYamabeSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section Definitions

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **quasi-Yamabe soliton** on a smooth Riemannian manifold $(M, g)$: a smooth vector field `V`,
constant `λ : ℝ`, and smooth scalar weight `α : M → ℝ` solving
`(1 / 2) 𝓛_V g = (Scal - λ) g + α (V♭ ⊗ V♭)`. -/
structure IsQuasiYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- The weight function `α` is smooth. -/
  contMDiff_alpha : ContMDiff I 𝓘(ℝ) ∞ alpha
  /-- Pointwise quasi-Yamabe soliton equation
  `(1 / 2) 𝓛_V g = (Scal - λ) g + α (V♭ ⊗ V♭)`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v =
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
        alpha x * inner ℝ (V x) u * inner ℝ (V x) v

/-- A **gradient quasi-Yamabe soliton** on a smooth Riemannian manifold $(M, g)$: a smooth
potential `f : M → ℝ`, constant `λ : ℝ`, and smooth scalar weight `α : M → ℝ` solving
`Hess f = (Scal - λ) g + α (df ⊗ df)`. -/
structure IsGradientQuasiYamabeSoliton (f : M → ℝ) (lam : ℝ) (alpha : M → ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- The weight function `α` is smooth. -/
  contMDiff_alpha : ContMDiff I 𝓘(ℝ) ∞ alpha
  /-- Pointwise gradient quasi-Yamabe soliton equation
  `Hess f = (Scal - λ) g + α (df ⊗ df)`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v =
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
        alpha x * mvfderiv I f x u * mvfderiv I f x v

end Definitions

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unpacked characterization of `IsQuasiYamabeSoliton`. -/
@[simp, grind =]
theorem isQuasiYamabeSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ} :
    IsQuasiYamabeSoliton I V lam alpha ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ alpha ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v =
          ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) *
            inner ℝ u v + alpha x * inner ℝ (V x) u * inner ℝ (V x) v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.contMDiff_alpha, h.soliton_eq⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Unpacked characterization of `IsGradientQuasiYamabeSoliton`. -/
@[simp, grind =]
theorem isGradientQuasiYamabeSoliton_iff {f : M → ℝ} {lam : ℝ} {alpha : M → ℝ} :
    IsGradientQuasiYamabeSoliton I f lam alpha ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ContMDiff I 𝓘(ℝ) ∞ alpha ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v =
          ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) *
            inner ℝ u v + alpha x * mvfderiv I f x u * mvfderiv I f x v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.contMDiff_alpha, h.soliton_eq⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A quasi-Yamabe soliton with weight `α = 0` is equivalent to a Yamabe soliton. -/
theorem isYamabeSoliton_iff_isQuasiYamabeSoliton_zero {V : Π x : M, TangentSpace I x}
    {lam : ℝ} :
    IsYamabeSoliton I V lam ↔ IsQuasiYamabeSoliton I V lam 0 := by
  have h0 : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const (c := (0 : ℝ))
  simp only [isYamabeSoliton_iff, isQuasiYamabeSoliton_iff, h0, true_and,
    Pi.zero_apply, zero_mul, add_zero]

/-- A gradient quasi-Yamabe soliton with weight `α = 0` is equivalent to a gradient Yamabe
soliton. -/
theorem isGradientYamabeSoliton_iff_isGradientQuasiYamabeSoliton_zero {f : M → ℝ} {lam : ℝ} :
    IsGradientYamabeSoliton I f lam ↔ IsGradientQuasiYamabeSoliton I f lam 0 := by
  have h0 : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const (c := (0 : ℝ))
  simp only [isGradientYamabeSoliton_iff, isGradientQuasiYamabeSoliton_iff, h0, true_and,
    Pi.zero_apply, zero_mul, add_zero]

/-- **Zero-field characterization of quasi-Yamabe solitons**: on a positive-dimensional Riemannian
manifold, `(0, λ, α)` is a quasi-Yamabe soliton if and only if `α` is smooth and the scalar
curvature is constant equal to `λ`. -/
theorem isQuasiYamabeSoliton_zero_iff (hdim : 0 < Module.finrank ℝ E) {lam : ℝ}
    {alpha : M → ℝ} :
    IsQuasiYamabeSoliton I (0 : Π x : M, TangentSpace I x) lam alpha ↔
      ContMDiff I 𝓘(ℝ) ∞ alpha ∧
        ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = lam := by
  rw [isQuasiYamabeSoliton_iff]
  have hV0 : CMDiff ∞ (T% (0 : Π x : M, TangentSpace I x)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  refine ⟨fun ⟨_, ha, h⟩ ↦ ⟨ha, fun x ↦ ?_⟩, fun ⟨ha, h⟩ ↦ ⟨hV0, ha, fun x u v ↦ ?_⟩⟩
  · let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
      rwa [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
    let i₀ : Fin (Module.finrank ℝ (TangentSpace I x)) := ⟨0, hpos⟩
    have hx := h x (b i₀) (b i₀)
    simp only [lieDerivMetric_zero, zero_apply, mul_zero, Pi.zero_apply, inner_zero_left,
      add_zero, b.inner_eq_one, mul_one] at hx
    linarith
  · simp [h x]

/-- On a positive-dimensional Riemannian manifold, any quasi-Yamabe soliton with zero potential
field `V = 0` has constant scalar curvature `Scal(x) = λ`. -/
theorem IsQuasiYamabeSoliton.scalarCurvature_eq_of_zero {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I (0 : Π x : M, TangentSpace I x) lam alpha)
    (hdim : 0 < Module.finrank ℝ E) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = lam :=
  ((isQuasiYamabeSoliton_zero_iff hdim).1 hsol).2 x

/-- **Divergence identity for quasi-Yamabe solitons**:
`div V(x) = dim(E) * (Scal(x) - λ) + α(x) ⟪V x, V x⟫`. -/
theorem IsQuasiYamabeSoliton.divergence_eq {V : Π x : M, TangentSpace I x} {lam : ℝ}
    {alpha : M → ℝ} (hsol : IsQuasiYamabeSoliton I V lam alpha) (x : M) :
    divergence I V x =
      (Module.finrank ℝ E : ℝ) *
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) +
        alpha x * inner ℝ (V x) (V x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (1 / 2 : ℝ) * lieDerivMetric I V x (b i) (b i) =
      ∑ i, (((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) *
        inner ℝ (b i) (b i) + alpha x * inner ℝ (V x) (b i) * inner ℝ (V x) (b i)) :=
    Finset.sum_congr rfl fun i _ ↦ hsol.soliton_eq x (b i) (b i)
  rw [← Finset.mul_sum, sum_lieDerivMetric_eq_two_mul_divergence V x b, Finset.sum_add_distrib]
    at hsum
  have hparseval : ∑ i, inner ℝ (V x) (b i) * inner ℝ (V x) (b i) = inner ℝ (V x) (V x) := by
    calc ∑ i, inner ℝ (V x) (b i) * inner ℝ (V x) (b i)
        = ∑ i, inner ℝ (V x) (inner ℝ (b i) (V x) • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, real_inner_comm (b i)]
      _ = inner ℝ (V x) (∑ i, inner ℝ (b i) (V x) • b i) := by rw [inner_sum]
      _ = inner ℝ (V x) (V x) := by rw [b.sum_repr']
  have htr : ∑ i, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) *
      inner ℝ (b i) (b i) =
      (Module.finrank ℝ E : ℝ) *
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) := by
    simp only [b.inner_eq_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, nsmul_eq_mul]
  have hquad : ∑ i, alpha x * inner ℝ (V x) (b i) * inner ℝ (V x) (b i) =
      alpha x * inner ℝ (V x) (V x) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hparseval]
  rw [htr, hquad] at hsum; linarith

/-- **Collinear directional derivative formula for quasi-Yamabe solitons**: if `V = b • ξ` where
`b` is smooth and `ξ` is a smooth unit vector field (`∀ y, ⟪ξ y, ξ y⟫ = 1`), then
`db_x(ξ x) = Scal(x) - λ + α(x) b(x)²`. -/
theorem IsQuasiYamabeSoliton.mvfderiv_collinear_self {V : Π x : M, TangentSpace I x}
    {lam : ℝ} {alpha : M → ℝ} (hsol : IsQuasiYamabeSoliton I V lam alpha)
    {b : M → ℝ} {ξ : Π x : M, TangentSpace I x} (hV : V = b • ξ)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hξ : CMDiff ∞ (T% ξ))
    (hunit : ∀ y : M, inner ℝ (ξ y) (ξ y) = 1) (x : M) :
    mvfderiv I b x (ξ x) =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam +
        alpha x * (b x) ^ 2 := by
  have hsolx := hsol.soliton_eq x (ξ x) (ξ x)
  have hbx : (b • ξ) x = b x • ξ x := rfl
  rw [hV, lieDerivMetric_smul b hb ξ hξ x (ξ x) (ξ x),
    lieDerivMetric_self_eq_zero_of_inner_eq_one hξ hunit x, hunit x,
    hbx, real_inner_smul_left, hunit x] at hsolx
  simp only [mul_one, mul_zero, add_zero] at hsolx
  rw [show alpha x * b x * b x = alpha x * (b x) ^ 2 by ring] at hsolx
  linarith

/-- **Gradient quasi-Yamabe soliton bridge**: a smooth function `f` defines a gradient
quasi-Yamabe soliton `IsGradientQuasiYamabeSoliton I f lam alpha` iff
`IsQuasiYamabeSoliton I (mgradient I f) lam alpha`. -/
theorem isGradientQuasiYamabeSoliton_iff_isQuasiYamabeSoliton_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} {alpha : M → ℝ} :
    IsGradientQuasiYamabeSoliton I f lam alpha ↔
      IsQuasiYamabeSoliton I (mgradient I f) lam alpha := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  rw [isGradientQuasiYamabeSoliton_iff, isQuasiYamabeSoliton_iff]
  refine ⟨fun ⟨_, ha, h⟩ ↦ ⟨hG, ha, fun x u v ↦ ?_⟩,
    fun ⟨_, ha, h⟩ ↦ ⟨hf, ha, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v, inner_mgradient, inner_mgradient]
    have hx := h x u v; linarith
  · have hx := h x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v,
      inner_mgradient, inner_mgradient] at hx
    linarith

/-- **Laplace–Beltrami trace identity for gradient quasi-Yamabe solitons**:
`Δ f(x) = dim(E) * (Scal(x) - λ) + α(x) ‖∇ f(x)‖²`. -/
theorem IsGradientQuasiYamabeSoliton.laplaceBeltrami_eq {f : M → ℝ} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsGradientQuasiYamabeSoliton I f lam alpha) (x : M) :
    laplaceBeltrami I f x =
      (Module.finrank ℝ E : ℝ) *
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - lam) +
        alpha x * ‖mgradient I f x‖ ^ 2 := by
  rw [laplaceBeltrami_def, ← real_inner_self_eq_norm_sq]
  exact ((isGradientQuasiYamabeSoliton_iff_isQuasiYamabeSoliton_mgradient hsol.contMDiff).1
    hsol).divergence_eq x

end QuasiYamabeSoliton

/-! ### 4. Euclidean witnesses -/

section EuclideanWitnesses

private theorem lieDerivMetric_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Π y : F, TangentSpace 𝓘(ℝ, F) y} {x : F} (hV : DifferentiableAt ℝ V x)
    (u v : TangentSpace 𝓘(ℝ, F) x) :
    lieDerivMetric 𝓘(ℝ, F) V x u v =
      inner ℝ (fderiv ℝ V x (tangentSpaceCastModel 𝓘(ℝ, F) x u))
          (tangentSpaceCastModel 𝓘(ℝ, F) x v) +
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x u)
          (fderiv ℝ V x (tangentSpaceCastModel 𝓘(ℝ, F) x v)) := by
  rw [lieDerivMetric_apply, inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]
  have hu := leviCivitaConnection_eq_fderiv_model_space (V := V) hV
    (tangentSpaceCastModel 𝓘(ℝ, F) x u)
  have hv := leviCivitaConnection_eq_fderiv_model_space (V := V) hV
    (tangentSpaceCastModel 𝓘(ℝ, F) x v)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hu hv
  change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x _) (tangentSpaceCastModel 𝓘(ℝ, F) x v) +
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x _) = _
  rw [hu, hv]

/-- **Euclidean radial Yamabe soliton**: on `EuclideanSpace ℝ (Fin d)`, the radial vector field
`V(x) = (-λ) • x` satisfies `IsYamabeSoliton` with constant `λ`. -/
theorem isYamabeSoliton_euclideanRadial (d : ℕ) (lam : ℝ) :
    IsYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm ((-lam) • x)) lam := by
  have hR := isRicciSoliton_euclideanRadial d (-lam)
  refine ⟨hR.contMDiff, fun x u v ↦ ?_⟩
  have hx := hR.soliton_eq x u v
  rw [ricciTensor_leviCivitaConnection_model_space x, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero] at hx
  rw [scalarCurvature_leviCivitaConnection_model_space, zero_sub]
  exact hx

/-- **Euclidean quadratic gradient Yamabe soliton**: on `EuclideanSpace ℝ (Fin d)`, the quadratic
potential `f(x) = (-λ / 2) * ‖x‖²` satisfies `IsGradientYamabeSoliton` with constant `λ`. -/
theorem isGradientYamabeSoliton_euclideanQuadratic (d : ℕ) (lam : ℝ) :
    IsGradientYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (-lam / 2) * ‖x‖ ^ 2) lam := by
  have hR := isGradientRicciSoliton_gaussian_euclideanSpace d (-lam)
  refine ⟨hR.contMDiff, fun x u v ↦ ?_⟩
  have hx := hR.bakryEmeryRicci_eq x u v
  rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space x,
    LinearMap.zero_apply, LinearMap.zero_apply, zero_add] at hx
  rw [scalarCurvature_leviCivitaConnection_model_space, zero_sub]
  exact hx

/-- **Anisotropic linear non-soliton witness**: on `EuclideanSpace ℝ (Fin 3)`, the anisotropic
linear vector field `(x₀, 2 x₁, 0)` fails to be a Yamabe soliton for any `λ : ℝ`. -/
theorem not_isYamabeSoliton_euclideanAnisotropic (lam : ℝ) :
    ¬ IsYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
          (x 0 • EuclideanSpace.single 0 1 + (2 * x 1) • EuclideanSpace.single 1 1))
      lam := by
  intro hsol
  let F := EuclideanSpace ℝ (Fin 3)
  let e₀ : F := EuclideanSpace.single 0 1
  let e₁ : F := EuclideanSpace.single 1 1
  let A : F →L[ℝ] F :=
    (EuclideanSpace.proj (0 : Fin 3)).smulRight e₀ +
      ((2 : ℝ) • EuclideanSpace.proj (1 : Fin 3)).smulRight e₁
  let V : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (y 0 • e₀ + (2 * y 1) • e₁)
  have hhas : HasFDerivAt (V : F → F) A (0 : F) := A.hasFDerivAt
  have heval (w : F) : inner ℝ (A w) w = (-lam) * inner ℝ w w := by
    let wT : TangentSpace 𝓘(ℝ, F) (0 : F) := (tangentSpaceCastModel 𝓘(ℝ, F) (0 : F)).symm w
    have h := hsol.soliton_eq (0 : F) wT wT
    rw [lieDerivMetric_model_space hhas.differentiableAt, hhas.fderiv,
      scalarCurvature_leviCivitaConnection_model_space (0 : F), zero_sub] at h
    have hin : inner ℝ wT wT = inner ℝ w w := by
      rw [inner_tangentSpace_vectorSpace]
      simp [wT, NormedSpace.fromTangentSpace]
    rw [hin] at h; simp only [wT, ContinuousLinearEquiv.apply_symm_apply] at h
    have hcomm := real_inner_comm (A w) w; linarith
  have h0 := heval e₀
  have h1 := heval e₁
  have hAe0 : A e₀ = e₀ := by change e₀ 0 • e₀ + ((2 : ℝ) * e₀ 1) • e₁ = e₀; simp [e₀]
  have hAe1 : A e₁ = (2 : ℝ) • e₁ := by
    change e₁ 0 • e₀ + ((2 : ℝ) * e₁ 1) • e₁ = (2 : ℝ) • e₁; simp [e₁]
  have he0_inner : inner ℝ e₀ e₀ = (1 : ℝ) := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have he1_inner : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  rw [hAe0, he0_inner, mul_one] at h0
  rw [hAe1, real_inner_smul_left, he1_inner, mul_one, mul_one] at h1
  linarith

/-- **Zero-field quasi-Yamabe soliton with nonconstant weight**: on `EuclideanSpace ℝ (Fin 3)`,
the zero vector field with `λ = 0` and nonconstant smooth weight `α(x) = ‖x‖²` satisfies
`IsQuasiYamabeSoliton`. -/
theorem isQuasiYamabeSoliton_euclideanZero_nonconst :
    IsQuasiYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (0 : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
      0 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp [finrank_euclideanSpace]
  rw [isQuasiYamabeSoliton_zero_iff hdim]
  exact ⟨(contDiff_norm_sq ℝ).contMDiff, scalarCurvature_leviCivitaConnection_model_space⟩

end EuclideanWitnesses

end RiemannianGeometry
