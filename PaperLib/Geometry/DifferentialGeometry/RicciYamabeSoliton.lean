module

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Ricci–Yamabe Maps, Flows, and Solitons

This module develops Güler–Crasmareanu $(\alpha, \beta)$-Ricci–Yamabe geometry on smooth
Riemannian manifolds over `PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus`:

1. **Güler–Crasmareanu $(\alpha, \beta)$-Ricci–Yamabe map and geometric flows**: the $(0, 2)$-tensor
   $\mathrm{RY}^{(\alpha, \beta)} = 2\alpha\,\mathrm{Ric} + \beta\,\mathrm{Scal}\,g$, Yamabe
   flow families `IsYamabeFlowFamily` ($\partial_t g = -\mathrm{Scal}_g\,g$), and
   $(\alpha, \beta)$-Ricci–Yamabe flow families `IsRicciYamabeFlowFamily`
   ($\partial_t g + 2\alpha\,\mathrm{Ric}_g + \beta\,\mathrm{Scal}_g\,g = 0$), with $(1, 0)$ and
   $(0, 1)$ reductions to Ricci and Yamabe flows and stationary Euclidean witnesses.
2. **Ricci–Yamabe, gradient, and almost solitons**: `IsRicciYamabeSoliton`,
   `IsGradientRicciYamabeSoliton`, `IsAlmostRicciYamabeSoliton`, and
   `IsAlmostGradientRicciYamabeSoliton`, together with Yamabe solitons (`IsYamabeSoliton`,
   `IsGradientYamabeSoliton`), Einstein solitons (`IsEinsteinSoliton`,
   `IsGradientEinsteinSoliton`), $\rho$-Einstein solitons (`IsRhoEinsteinSoliton`,
   `IsGradientRhoEinsteinSoliton`), and proper parameter predicate (`IsProperRicciYamabeSoliton`).
3. **Bridges and Killing/constant-potential reductions**: gradient soliton equivalences, exact
   parameter specializations at $(1, 0)$, $(0, 1)$, $(1, -1)$, and $(1, -2\rho)$, and Einstein
   reductions for Killing vector fields and constant potential functions.
4. **Trace, Yano connection, and GRYS curvature identities**: trace identities for general,
   gradient, and almost solitons; covariant derivative
   $(\nabla_w \mathcal{L}_V g)(u, v) = -2\alpha\,(\nabla_w \mathrm{Ric})(u, v) -
   \beta\,d\mathrm{Scal}(w)\langle u, v\rangle$ and Yano's connection formula
   $\mathcal{L}_V \nabla$ for Ricci–Yamabe solitons; and the gradient Ricci–Yamabe curvature
   formula $\langle R(u, v)\nabla f, w\rangle$ with its constant-scalar-curvature specialization
   and contracted Bianchi identity $2\,\mathrm{Ric}(u, \nabla f) =
   (\alpha + (n - 1)\beta)\,d\mathrm{Scal}(u)$.
5. **Euclidean witnesses**: radial solitons $V(x) = \lambda x$ and Gaussian potentials
   $f(x) = \frac{\lambda}{2}\|x\|^2$ for all $(\lambda, \alpha, \beta)$ (including proper
   parameters $\alpha = 2$), versus anisotropic linear and quartic non-soliton witnesses.

## Main declarations

- `TauCeti.Manifold.ricciYamabeMap`, `TauCeti.Manifold.IsYamabeFlowFamily`,
  `TauCeti.Manifold.IsRicciYamabeFlowFamily`: Güler–Crasmareanu tensor and flow families.
- `TauCeti.Manifold.IsRicciYamabeSoliton`, `TauCeti.Manifold.IsGradientRicciYamabeSoliton`,
  `TauCeti.Manifold.IsAlmostRicciYamabeSoliton`,
  `TauCeti.Manifold.IsAlmostGradientRicciYamabeSoliton`: general, gradient, and almost
  $(\alpha, \beta)$-Ricci–Yamabe solitons.
- `TauCeti.Manifold.IsYamabeSoliton`, `TauCeti.Manifold.IsGradientYamabeSoliton`,
  `TauCeti.Manifold.IsEinsteinSoliton`, `TauCeti.Manifold.IsGradientEinsteinSoliton`,
  `TauCeti.Manifold.IsRhoEinsteinSoliton`, `TauCeti.Manifold.IsGradientRhoEinsteinSoliton`:
  Yamabe, Einstein, and $\rho$-Einstein solitons.
- `TauCeti.Manifold.IsProperRicciYamabeSoliton`: proper $(\alpha, \beta)$-Ricci–Yamabe parameter
  predicate ($\alpha \neq 0 \land \alpha \neq 1$).
- `TauCeti.Manifold.IsRicciYamabeSoliton.two_mul_divergence_add_two_mul_scalarCurvature`,
  `TauCeti.Manifold.IsGradientRicciYamabeSoliton.laplaceBeltrami_add_scalarCurvature`,
  `TauCeti.Manifold.IsRicciYamabeSoliton.derivBilinearTensor_lieDerivMetric_eq`,
  `TauCeti.Manifold.IsRicciYamabeSoliton.inner_lieDerivConnTensor_eq`,
  `IsRicciYamabeSoliton.inner_lieDerivConnTensor_of_mvfderiv_scalarCurvature_eq_zero`,
  `TauCeti.Manifold.IsGradientRicciYamabeSoliton.inner_curvatureTensor_mgradient`,
  `IsGradientRicciYamabeSoliton.inner_curvatureTensor_mgradient_of_const_scalarCurvature`,
  `TauCeti.Manifold.IsGradientRicciYamabeSoliton.two_mul_ricciTensor_mgradient`: trace, Yano, and
  curvature identities.
- `TauCeti.Manifold.isRicciYamabeSoliton_euclideanRadial`,
  `TauCeti.Manifold.isGradientRicciYamabeSoliton_gaussian_euclideanSpace`,
  `TauCeti.Manifold.not_isRicciYamabeSoliton_euclideanAnisotropic`,
  `TauCeti.Manifold.not_isGradientRicciYamabeSoliton_norm_pow_four_euclideanSpace`: Euclidean
  soliton and non-soliton witnesses.

## References

* Dibakar Dey, *Almost Kenmotsu metric as Ricci-Yamabe soliton*, arXiv:2005.02322 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

private theorem mvfderiv_add_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) (d : TangentSpace I x) :
    mvfderiv I (fun y ↦ f y + g y) x d = mvfderiv I f x d + mvfderiv I g x d := by
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L d) (mvfderiv_fun_add hf hg)
  simpa only [add_apply] using h

private theorem mvfderiv_mul_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) (d : TangentSpace I x) :
    mvfderiv I (fun y ↦ f y * g y) x d = f x * mvfderiv I g x d + g x * mvfderiv I f x d := by
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L d) (mvfderiv_fun_mul hf hg)
  simpa only [add_apply, smul_apply, smul_eq_mul] using h

/-! ### 1. Güler–Crasmareanu `(α, β)`-Ricci–Yamabe map and flow families -/

section RicciYamabeMapAndFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section Map

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **Güler–Crasmareanu $(\alpha, \beta)$-Ricci–Yamabe tensor** at `x : M`:
$\mathrm{RY}^{(\alpha, \beta)}_x(u, v) = 2\alpha\,\mathrm{Ric}_x(u, v) +
\beta\,\mathrm{Scal}(x)\,\langle u, v \rangle$. -/
def ricciYamabeMap (alpha beta : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((2 * alpha) • (CovariantDerivative.leviCivitaConnection I M).ricciTensor x +
    (beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) •
      innerₗ (TangentSpace I x)).toContinuousBilinearMap

end Map

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Definitional unfolding of `ricciYamabeMap`. -/
theorem ricciYamabeMap_def (alpha beta : ℝ) (x : M) :
    ricciYamabeMap I alpha beta x =
      ((2 * alpha) • (CovariantDerivative.leviCivitaConnection I M).ricciTensor x +
        (beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) •
          innerₗ (TangentSpace I x)).toContinuousBilinearMap :=
  rfl

/-- Pointwise evaluation formula for `ricciYamabeMap`:
`ricciYamabeMap I alpha beta x u v = 2 * alpha * Ric_x(u, v) + beta * Scal(x) * ⟪u, v⟫`. -/
@[simp, grind =]
theorem ricciYamabeMap_apply (alpha beta : ℝ) (x : M) (u v : TangentSpace I x) :
    ricciYamabeMap I alpha beta x u v =
      2 * alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
        beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * inner ℝ u v := by
  simp only [ricciYamabeMap_def, LinearMap.toContinuousBilinearMap_apply, LinearMap.add_apply,
    LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]

/-- Symmetry of the Ricci–Yamabe tensor:
`ricciYamabeMap I alpha beta x u v = ricciYamabeMap I alpha beta x v u`. -/
theorem ricciYamabeMap_comm (alpha beta : ℝ) (x : M) (u v : TangentSpace I x) :
    ricciYamabeMap I alpha beta x u v = ricciYamabeMap I alpha beta x v u := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  simp only [ricciYamabeMap_apply, hcov.ricciTensor_comm _ ht x u v, real_inner_comm]

/-- Specialization of `ricciYamabeMap` at `(1, 0)` equals `2 Ric`. -/
theorem ricciYamabeMap_one_zero (x : M) (u v : TangentSpace I x) :
    ricciYamabeMap I 1 0 x u v =
      2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v := by simp

/-- Specialization of `ricciYamabeMap` at `(0, 1)` equals `Scal * g`. -/
theorem ricciYamabeMap_zero_one (x : M) (u v : TangentSpace I x) :
    ricciYamabeMap I 0 1 x u v =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * inner ℝ u v := by simp

/-- Metric trace of the Ricci–Yamabe tensor in any orthonormal basis `b` of `T_x M`. -/
theorem sum_ricciYamabeMap {ι : Type*} [Fintype ι] (alpha beta : ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ricciYamabeMap I alpha beta x (b i) (b i) =
      (2 * alpha + (Module.finrank ℝ E : ℝ) * beta) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank ℝ E : ℝ) := by
    have h1 := Module.finrank_eq_card_basis b.toBasis
    have h2 : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
    exact_mod_cast h1.symm.trans h2
  simp only [ricciYamabeMap_apply, b.inner_eq_one, mul_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← (CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  ring

/-- Pairing `ricciYamabeMap` with tangent sections differentiable at `x` yields a function
differentiable at `x`. -/
theorem mdifferentiableAt_ricciYamabeMap_apply (alpha beta : ℝ)
    {σ τ : Π y : M, TangentSpace I y} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ ricciYamabeMap I alpha beta y (σ y) (τ y)) x := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hfun : (fun y ↦ ricciYamabeMap I alpha beta y (σ y) (τ y)) =
      fun y ↦ 2 * alpha * cov.ricciTensor y (σ y) (τ y) +
        beta * cov.scalarCurvature y * inner ℝ (σ y) (τ y) :=
    funext fun y ↦ ricciYamabeMap_apply alpha beta y (σ y) (τ y)
  rw [hfun]
  exact (mdifferentiableAt_const.mul (cov.mdifferentiableAt_ricciTensor_apply hσ hτ)).add
    ((mdifferentiableAt_const.mul
        ((cov.contMDiff_scalarCurvature (n := ⊤)).mdifferentiableAt (by simp))).mul
      (mdifferentiableAt_inner hσ hτ))

/-- Shared directional derivative helper for linear combinations of `g`, `Scal * g`, and `Ric`
evaluated on sections differentiable at `x`. -/
private theorem mvfderiv_scalarCurvature_mul_inner_add_ricci
    (c₀ c₁ c₂ : ℝ) {A B : Π y : M, TangentSpace I y} {x : M}
    (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (d : TangentSpace I x) :
    mvfderiv I (fun y ↦
        (c₀ + c₁ * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature y) *
          inner ℝ (A y) (B y) +
        c₂ * (CovariantDerivative.leviCivitaConnection I M).ricciTensor y (A y) (B y)) x d =
      c₁ * mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x d *
          inner ℝ (A x) (B x) +
        (c₀ + c₁ * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) *
          (inner ℝ ((CovariantDerivative.leviCivitaConnection I M) A x d) (B x) +
            inner ℝ (A x) ((CovariantDerivative.leviCivitaConnection I M) B x d)) +
        c₂ * ((CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x (A x) (B x) d +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
            ((CovariantDerivative.leviCivitaConnection I M) A x d) (B x) +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
            (A x) ((CovariantDerivative.leviCivitaConnection I M) B x d)) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hR : MDiffAt (fun y ↦ cov.ricciTensor y (A y) (B y)) x :=
    cov.mdifferentiableAt_ricciTensor_apply hA hB
  have hS : MDiffAt cov.scalarCurvature x :=
    (cov.contMDiff_scalarCurvature (n := ⊤)).mdifferentiableAt (by simp)
  have hI : MDiffAt (fun y ↦ inner ℝ (A y) (B y)) x := mdifferentiableAt_inner hA hB
  have hS1 : MDiffAt (fun y ↦ c₁ * cov.scalarCurvature y) x :=
    (mdifferentiableAt_const (c := c₁)).mul hS
  have hcS : MDiffAt (fun y ↦ c₀ + c₁ * cov.scalarCurvature y) x :=
    (mdifferentiableAt_const (c := c₀)).add hS1
  have hcSI : MDiffAt (fun y ↦ (c₀ + c₁ * cov.scalarCurvature y) * inner ℝ (A y) (B y)) x :=
    hcS.mul hI
  have hcR : MDiffAt (fun y ↦ c₂ * cov.ricciTensor y (A y) (B y)) x :=
    (mdifferentiableAt_const (c := c₂)).mul hR
  have hd_S1 : mvfderiv I (fun y ↦ c₁ * cov.scalarCurvature y) x d =
      c₁ * mvfderiv I cov.scalarCurvature x d := by
    rw [mvfderiv_mul_apply (mdifferentiableAt_const (c := c₁)) hS d, mvfderiv_const,
      zero_apply, mul_zero, add_zero]
  have hd_coeff : mvfderiv I (fun y ↦ c₀ + c₁ * cov.scalarCurvature y) x d =
      c₁ * mvfderiv I cov.scalarCurvature x d := by
    rw [mvfderiv_add_apply (mdifferentiableAt_const (c := c₀)) hS1 d, mvfderiv_const,
      zero_apply, zero_add, hd_S1]
  have hd_ric : mvfderiv I (fun y ↦ c₂ * cov.ricciTensor y (A y) (B y)) x d =
      c₂ * mvfderiv I (fun y ↦ cov.ricciTensor y (A y) (B y)) x d := by
    rw [mvfderiv_mul_apply (mdifferentiableAt_const (c := c₂)) hR d, mvfderiv_const,
      zero_apply, mul_zero, add_zero]
  have hm := hcov.mvfderiv_inner_eq (FiberBundle.extend E d) hA hB
  simp only [FiberBundle.extend_apply_self] at hm
  rw [mvfderiv_add_apply hcSI hcR d, mvfderiv_mul_apply hcS hI d, hd_coeff, hm, hd_ric,
    cov.derivRicciTensor_apply hA hB d]
  ring

/-- Covariant derivative of the Güler–Crasmareanu Ricci–Yamabe tensor:
`(∇_w RY^{(α, β)})(u, v) = 2 α (∇_w Ric)(u, v) + β dScal(w) ⟪u, v⟫`. -/
theorem derivBilinearTensor_ricciYamabeMap (alpha beta : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
        (ricciYamabeMap I alpha beta) x u v w =
      2 * alpha * (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u v w +
        beta * mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x w *
          inner ℝ u v := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ ricciYamabeMap I alpha beta y (U y) (W y)) =
      fun y ↦ (0 + beta * cov.scalarCurvature y) * inner ℝ (U y) (W y) +
        (2 * alpha) * cov.ricciTensor y (U y) (W y) :=
    funext fun y ↦ by rw [ricciYamabeMap_apply]; ring
  rw [cov.derivBilinearTensor_apply
      (fun _ _ hσ hτ ↦ mdifferentiableAt_ricciYamabeMap_apply alpha beta hσ hτ) hUd hWd w,
    hfun, mvfderiv_scalarCurvature_mul_inner_add_ricci 0 beta (2 * alpha) hUd hWd w,
    ricciYamabeMap_apply, ricciYamabeMap_apply]
  ring

section GeometricFlows

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]

/-- **Hamilton's Yamabe flow** on a time set `s : Set ℝ`: a one-parameter family
`g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I)` solving `∂_t g(t) = -Scal_{g(t)} g(t)`
pointwise on `s`. -/
def IsYamabeFlowFamily
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-(g t).scalarCurvature x * (g t).inner x u v) t

/-- Definitional characterization of `IsYamabeFlowFamily`. -/
@[simp, grind =]
theorem isYamabeFlowFamily_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)} {s : Set ℝ} :
    IsYamabeFlowFamily g s ↔
      ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(g t).scalarCurvature x * (g t).inner x u v) t := Iff.rfl

/-- **Güler–Crasmareanu $(\alpha, \beta)$-Ricci–Yamabe flow** on a time set `s : Set ℝ`: a
one-parameter family `g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I)` solving
`∂_t g(t) + 2 α Ric_{g(t)} + β Scal_{g(t)} g(t) = 0` pointwise on `s`. -/
def IsRicciYamabeFlowFamily
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (alpha beta : ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-2 * alpha * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) -
        beta * (g t).scalarCurvature x * (g t).inner x u v) t

/-- Definitional characterization of `IsRicciYamabeFlowFamily`. -/
@[simp, grind =]
theorem isRicciYamabeFlowFamily_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)}
    {alpha beta : ℝ} {s : Set ℝ} :
    IsRicciYamabeFlowFamily g alpha beta s ↔
      ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-2 * alpha * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
              ⟨(g t).toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) -
            beta * (g t).scalarCurvature x * (g t).inner x u v) t := Iff.rfl

/-- Characterization of `IsRicciYamabeFlowFamily` in terms of `ricciYamabeMap`:
`∂_t g(t) = -RY^{(α, β)}_{g(t)}`. -/
theorem isRicciYamabeFlowFamily_iff_ricciYamabeMap
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)}
    {alpha beta : ℝ} {s : Set ℝ} :
    IsRicciYamabeFlowFamily g alpha beta s ↔
      ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩;
            let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y) :=
              ⟨_, (g t).contMDiff, fun _ _ _ ↦ rfl⟩;
            ricciYamabeMap I alpha beta x u v)) t := by
  rw [isRicciYamabeFlowFamily_iff]
  refine forall₂_congr fun t _ ↦ forall₃_congr fun x u v ↦ ?_
  have hScal : (g t).scalarCurvature x =
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y) :=
          ⟨_, (g t).contMDiff, fun _ _ _ ↦ rfl⟩;
        (CovariantDerivative.leviCivitaConnection I N).scalarCurvature x) :=
    (g t).scalarCurvature_def x
  have hEq :
      -2 * alpha * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) -
        beta * (g t).scalarCurvature x * (g t).inner x u v =
      -(let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y) :=
          ⟨_, (g t).contMDiff, fun _ _ _ ↦ rfl⟩;
        ricciYamabeMap I alpha beta x u v) := by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y) :=
      ⟨_, (g t).contMDiff, fun _ _ _ ↦ rfl⟩
    rw [ricciYamabeMap_apply, hScal]
    change _ = -(2 * alpha * _ + beta * _ * (g t).inner x u v); ring
  rw [hEq]

/-- A `(1, 0)`-Ricci–Yamabe flow is precisely Hamilton's Ricci flow `IsRicciFlowFamily`. -/
theorem isRicciYamabeFlowFamily_one_zero_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)} {s : Set ℝ} :
    IsRicciYamabeFlowFamily g 1 0 s ↔ IsRicciFlowFamily g s := by
  rw [isRicciYamabeFlowFamily_iff, isRicciFlowFamily_iff]
  refine forall₂_congr fun t _ ↦ forall₃_congr fun x u v ↦ ?_
  have hEq :
      -2 * (1 : ℝ) * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) -
        0 * (g t).scalarCurvature x * (g t).inner x u v =
      -2 * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) := by ring
  rw [hEq]

/-- A `(0, 1)`-Ricci–Yamabe flow is precisely Hamilton's Yamabe flow `IsYamabeFlowFamily`. -/
theorem isRicciYamabeFlowFamily_zero_one_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)} {s : Set ℝ} :
    IsRicciYamabeFlowFamily g 0 1 s ↔ IsYamabeFlowFamily g s := by
  rw [isRicciYamabeFlowFamily_iff, isYamabeFlowFamily_iff]
  refine forall₂_congr fun t _ ↦ forall₃_congr fun x u v ↦ ?_
  have hEq :
      -2 * (0 : ℝ) * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) -
        1 * (g t).scalarCurvature x * (g t).inner x u v =
      -(g t).scalarCurvature x * (g t).inner x u v := by ring
  rw [hEq]

/-- **Stationary Yamabe-flow characterization**: a constant metric family `t ↦ g₀` solves
`IsYamabeFlowFamily` on `Set.univ` iff `g₀` is scalar-flat. -/
theorem isYamabeFlowFamily_const_iff
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    IsYamabeFlowFamily (fun _ ↦ g₀) Set.univ ↔ ∀ x : N, g₀.scalarCurvature x = 0 := by
  rw [isYamabeFlowFamily_iff]
  refine ⟨fun h x ↦ ?_, fun h t _ x u v ↦ ?_⟩
  · have hderiv (u v : TangentSpace I x) : g₀.scalarCurvature x * g₀.inner x u v = 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) (g₀.inner x u v)).unique (h 0 (Set.mem_univ 0) x u v)
      linarith
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with hn | hn
    · let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y) :=
        ⟨_, g₀.contMDiff, fun _ _ _ ↦ rfl⟩
      have hdim : Module.finrank ℝ E ≤ 1 := by
        rw [← (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]; linarith
      rw [g₀.scalarCurvature_def x]
      set cov := CovariantDerivative.leviCivitaConnection I N
      exact cov.scalarCurvature_eq_zero_of_ricciTensor_eq_zero x
        (cov.ricciTensor_eq_zero_of_finrank_le_one x hdim)
    · let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      have h0 := hderiv (b ⟨0, hn⟩) (b ⟨0, hn⟩)
      have hb : g₀.inner x (b ⟨0, hn⟩) (b ⟨0, hn⟩) = 1 := b.inner_eq_one ⟨0, hn⟩
      rw [hb, mul_one] at h0; exact h0
  · rw [h x, neg_zero, zero_mul]; exact hasDerivAt_const t (g₀.inner x u v)

/-- **Stationary Ricci–Yamabe-flow characterization**: a constant metric family `t ↦ g₀` solves
`IsRicciYamabeFlowFamily` on `Set.univ` iff `2 α Ric_{g₀} + β Scal_{g₀} g₀ = 0`. -/
theorem isRicciYamabeFlowFamily_const_iff
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (alpha beta : ℝ) :
    IsRicciYamabeFlowFamily (fun _ ↦ g₀) alpha beta Set.univ ↔
      ∀ (x : N) (u v : TangentSpace I x),
        2 * alpha * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
            ⟨g₀.toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) +
          beta * g₀.scalarCurvature x * g₀.inner x u v = 0 := by
  rw [isRicciYamabeFlowFamily_iff]
  refine ⟨fun h x u v ↦ ?_, fun h t _ x u v ↦ ?_⟩
  · have h0 := (hasDerivAt_const (0 : ℝ) (g₀.inner x u v)).unique (h 0 (Set.mem_univ 0) x u v)
    linarith
  · have hval :
        -2 * alpha * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
            ⟨g₀.toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) -
          beta * g₀.scalarCurvature x * g₀.inner x u v = 0 := by linarith [h x u v]
    rw [hval]; exact hasDerivAt_const t (g₀.inner x u v)

end GeometricFlows

end RicciYamabeMapAndFlows

/-! ### 2. Ricci–Yamabe, gradient, almost, Yamabe, Einstein, and ρ-Einstein solitons -/

section SolitonDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section Predicates

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **$(\alpha, \beta)$-Ricci–Yamabe soliton** (Güler–Crasmareanu): a smooth vector field `V`
and constants `λ, α, β : ℝ` solving `𝓛_V g + 2 α Ric = (2 λ - β Scal) g`. -/
structure IsRicciYamabeSoliton (V : Π x : M, TangentSpace I x)
    (lam alpha beta : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise $(\alpha, \beta)$-Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I V x u v +
      2 * alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      (2 * lam - beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) *
        inner ℝ u v

/-- A **gradient $(\alpha, \beta)$-Ricci–Yamabe soliton**: a smooth potential function `f : M → ℝ`
and constants `λ, α, β : ℝ` solving `Hess f + α Ric = (λ - (1 / 2) β Scal) g`. -/
structure IsGradientRicciYamabeSoliton (f : M → ℝ) (lam alpha beta : ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Pointwise gradient $(\alpha, \beta)$-Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v +
      alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      (lam - (1 / 2 : ℝ) * beta *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v

/-- An **almost $(\alpha, \beta)$-Ricci–Yamabe soliton**: a smooth vector field `V` and smooth
functions `λ, α, β : M → ℝ` solving `𝓛_V g + 2 α(x) Ric = (2 λ(x) - β(x) Scal) g`. -/
structure IsAlmostRicciYamabeSoliton (V : Π x : M, TangentSpace I x)
    (lam alpha beta : M → ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- The soliton function `λ` is smooth. -/
  contMDiff_lam : ContMDiff I 𝓘(ℝ) ∞ lam
  /-- The Ricci coefficient function `α` is smooth. -/
  contMDiff_alpha : ContMDiff I 𝓘(ℝ) ∞ alpha
  /-- The scalar-curvature coefficient function `β` is smooth. -/
  contMDiff_beta : ContMDiff I 𝓘(ℝ) ∞ beta
  /-- Pointwise almost $(\alpha, \beta)$-Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I V x u v +
      2 * alpha x * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      (2 * lam x - beta x *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v

/-- An **almost gradient $(\alpha, \beta)$-Ricci–Yamabe soliton**: a smooth potential `f` and
smooth functions `λ, α, β : M → ℝ` solving `Hess f + α(x) Ric = (λ(x) - (1 / 2) β(x) Scal) g`. -/
structure IsAlmostGradientRicciYamabeSoliton (f : M → ℝ) (lam alpha beta : M → ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- The soliton function `λ` is smooth. -/
  contMDiff_lam : ContMDiff I 𝓘(ℝ) ∞ lam
  /-- The Ricci coefficient function `α` is smooth. -/
  contMDiff_alpha : ContMDiff I 𝓘(ℝ) ∞ alpha
  /-- The scalar-curvature coefficient function `β` is smooth. -/
  contMDiff_beta : ContMDiff I 𝓘(ℝ) ∞ beta
  /-- Pointwise almost gradient $(\alpha, \beta)$-Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v +
      alpha x * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      (lam x - (1 / 2 : ℝ) * beta x *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v

/-- A **Yamabe soliton** associated with Yamabe flow `∂_t g = -Scal g`: a smooth vector field `V`
and constant `λ : ℝ` solving `(1 / 2) 𝓛_V g = (λ - (1 / 2) Scal) g` (equivalently
`𝓛_V g + Scal g = 2 λ g`). -/
structure IsYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise Yamabe soliton equation `(1 / 2) 𝓛_V g = (λ - (1 / 2) Scal) g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v =
      (lam - (1 / 2 : ℝ) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v

/-- A **gradient Yamabe soliton** associated with Yamabe flow `∂_t g = -Scal g`: a smooth
potential `f : M → ℝ` and constant `λ : ℝ` solving `Hess f = (λ - (1 / 2) Scal) g`. -/
structure IsGradientYamabeSoliton (f : M → ℝ) (lam : ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Pointwise gradient Yamabe soliton equation `Hess f = (λ - (1 / 2) Scal) g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v =
      (lam - (1 / 2 : ℝ) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v

/-- An **Einstein soliton** (Catino–Mazzieri): a smooth vector field `V` and constant `λ : ℝ`
solving `(1 / 2) 𝓛_V g + Ric - (1 / 2) Scal g = λ g`. -/
structure IsEinsteinSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise Einstein soliton equation `(1 / 2) 𝓛_V g + Ric - (1 / 2) Scal g = λ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
      (1 / 2 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
        inner ℝ u v =
      lam * inner ℝ u v

/-- A **gradient Einstein soliton** (Catino–Mazzieri): a smooth potential `f : M → ℝ` and constant
`λ : ℝ` solving `Hess f + Ric - (1 / 2) Scal g = λ g`. -/
structure IsGradientEinsteinSoliton (f : M → ℝ) (lam : ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Pointwise gradient Einstein soliton equation `Hess f + Ric - (1 / 2) Scal g = λ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
      (1 / 2 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
        inner ℝ u v =
      lam * inner ℝ u v

/-- A **$\rho$-Einstein soliton** (Catino–Mazzieri): a smooth vector field `V` and constants
`λ, ρ : ℝ` solving `(1 / 2) 𝓛_V g + Ric - ρ Scal g = λ g`. -/
structure IsRhoEinsteinSoliton (V : Π x : M, TangentSpace I x) (lam rho : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise $\rho$-Einstein soliton equation `(1 / 2) 𝓛_V g + Ric - ρ Scal g = λ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
      rho * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * inner ℝ u v =
      lam * inner ℝ u v

/-- A **gradient $\rho$-Einstein soliton** (Catino–Mazzieri): a smooth potential `f : M → ℝ` and
constants `λ, ρ : ℝ` solving `Hess f + Ric - ρ Scal g = λ g`. -/
structure IsGradientRhoEinsteinSoliton (f : M → ℝ) (lam rho : ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Pointwise gradient $\rho$-Einstein soliton equation `Hess f + Ric - ρ Scal g = λ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
      rho * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * inner ℝ u v =
      lam * inner ℝ u v

end Predicates

/-- A **proper $(\alpha, \beta)$-Ricci–Yamabe soliton** parameter: `α ≠ 0 ∧ α ≠ 1`. -/
def IsProperRicciYamabeSoliton (alpha : ℝ) : Prop := alpha ≠ 0 ∧ alpha ≠ 1

/-- Definitional unfolding of `IsProperRicciYamabeSoliton`. -/
theorem isProperRicciYamabeSoliton_def (alpha : ℝ) :
    IsProperRicciYamabeSoliton alpha = (alpha ≠ 0 ∧ alpha ≠ 1) := rfl

/-- Characterization of `IsProperRicciYamabeSoliton`. -/
@[simp, grind =]
theorem isProperRicciYamabeSoliton_iff (alpha : ℝ) :
    IsProperRicciYamabeSoliton alpha ↔ alpha ≠ 0 ∧ alpha ≠ 1 := Iff.rfl

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unpacked characterization of `IsRicciYamabeSoliton`. -/
@[simp, grind =]
theorem isRicciYamabeSoliton_iff {V : Π x : M, TangentSpace I x} {lam alpha beta : ℝ} :
    IsRicciYamabeSoliton I V lam alpha beta ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v +
          2 * alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam - beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) *
            inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Ricci–Yamabe soliton characterization using `ricciYamabeMap`. -/
theorem isRicciYamabeSoliton_iff_ricciYamabeMap {V : Π x : M, TangentSpace I x}
    {lam alpha beta : ℝ} :
    IsRicciYamabeSoliton I V lam alpha beta ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + ricciYamabeMap I alpha beta x u v = 2 * lam * inner ℝ u v := by
  rw [isRicciYamabeSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  rw [ricciYamabeMap_apply]
  constructor <;> intro h <;> linarith

/-- Unpacked characterization of `IsGradientRicciYamabeSoliton`. -/
@[simp, grind =]
theorem isGradientRicciYamabeSoliton_iff {f : M → ℝ} {lam alpha beta : ℝ} :
    IsGradientRicciYamabeSoliton I f lam alpha beta ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v +
          alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          (lam - (1 / 2 : ℝ) * beta *
            (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsAlmostRicciYamabeSoliton`. -/
@[simp, grind =]
theorem isAlmostRicciYamabeSoliton_iff {V : Π x : M, TangentSpace I x}
    {lam alpha beta : M → ℝ} :
    IsAlmostRicciYamabeSoliton I V lam alpha beta ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ lam ∧ ContMDiff I 𝓘(ℝ) ∞ alpha ∧
        ContMDiff I 𝓘(ℝ) ∞ beta ∧ ∀ (x : M) (u v : TangentSpace I x),
          lieDerivMetric I V x u v +
            2 * alpha x * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
            (2 * lam x - beta x *
              (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.contMDiff_lam, h.contMDiff_alpha, h.contMDiff_beta, h.soliton_eq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Unpacked characterization of `IsAlmostGradientRicciYamabeSoliton`. -/
@[simp, grind =]
theorem isAlmostGradientRicciYamabeSoliton_iff {f : M → ℝ} {lam alpha beta : M → ℝ} :
    IsAlmostGradientRicciYamabeSoliton I f lam alpha beta ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ContMDiff I 𝓘(ℝ) ∞ lam ∧ ContMDiff I 𝓘(ℝ) ∞ alpha ∧
        ContMDiff I 𝓘(ℝ) ∞ beta ∧ ∀ (x : M) (u v : TangentSpace I x),
          hessian I f x u v +
            alpha x * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
            (lam x - (1 / 2 : ℝ) * beta x *
              (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.contMDiff_lam, h.contMDiff_alpha, h.contMDiff_beta, h.soliton_eq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Unpacked characterization of `IsYamabeSoliton`. -/
@[simp, grind =]
theorem isYamabeSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsYamabeSoliton I V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v =
          (lam - (1 / 2 : ℝ) *
            (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsGradientYamabeSoliton`. -/
@[simp, grind =]
theorem isGradientYamabeSoliton_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientYamabeSoliton I f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v =
          (lam - (1 / 2 : ℝ) *
            (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsEinsteinSoliton`. -/
@[simp, grind =]
theorem isEinsteinSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsEinsteinSoliton I V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
          (1 / 2 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
            inner ℝ u v =
          lam * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsGradientEinsteinSoliton`. -/
@[simp, grind =]
theorem isGradientEinsteinSoliton_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientEinsteinSoliton I f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
          (1 / 2 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
            inner ℝ u v =
          lam * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsRhoEinsteinSoliton`. -/
@[simp, grind =]
theorem isRhoEinsteinSoliton_iff {V : Π x : M, TangentSpace I x} {lam rho : ℝ} :
    IsRhoEinsteinSoliton I V lam rho ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
          rho * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * inner ℝ u v =
          lam * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsGradientRhoEinsteinSoliton`. -/
@[simp, grind =]
theorem isGradientRhoEinsteinSoliton_iff {f : M → ℝ} {lam rho : ℝ} :
    IsGradientRhoEinsteinSoliton I f lam rho ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
          rho * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * inner ℝ u v =
          lam * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- An almost Ricci–Yamabe soliton with constant parameter functions reduces to
`IsRicciYamabeSoliton`. -/
theorem isAlmostRicciYamabeSoliton_const_iff {V : Π x : M, TangentSpace I x}
    {lam alpha beta : ℝ} :
    IsAlmostRicciYamabeSoliton I V (fun _ ↦ lam) (fun _ ↦ alpha) (fun _ ↦ beta) ↔
      IsRicciYamabeSoliton I V lam alpha beta := by
  simp [contMDiff_const]

/-- An almost gradient Ricci–Yamabe soliton with constant parameter functions reduces to
`IsGradientRicciYamabeSoliton`. -/
theorem isAlmostGradientRicciYamabeSoliton_const_iff {f : M → ℝ} {lam alpha beta : ℝ} :
    IsAlmostGradientRicciYamabeSoliton I f (fun _ ↦ lam) (fun _ ↦ alpha) (fun _ ↦ beta) ↔
      IsGradientRicciYamabeSoliton I f lam alpha beta := by
  simp [contMDiff_const]

end SolitonDefinitions

/-! ### 3. Bridges, specializations, and Killing/constant-potential reductions -/

section BridgesAndReductions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Gradient RYS bridge**: a smooth function `f` defines a gradient $(\alpha, \beta)$-Ricci–Yamabe
soliton iff `mgradient I f` defines an $(\alpha, \beta)$-Ricci–Yamabe soliton. -/
theorem isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam alpha beta : ℝ} :
    IsGradientRicciYamabeSoliton I f lam alpha beta ↔
      IsRicciYamabeSoliton I (mgradient I f) lam alpha beta := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  rw [isGradientRicciYamabeSoliton_iff, isRicciYamabeSoliton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hG, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hf, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v]; linarith [h x u v]
  · have hx := h x u v; rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v] at hx; linarith

/-- **Almost gradient RYS bridge**: for smooth functions `f, λ, α, β`, `f` defines an almost
gradient RYS iff `mgradient I f` defines an almost RYS. -/
theorem isAlmostGradientRicciYamabeSoliton_iff_isAlmostRicciYamabeSoliton_mgradient
    {f lam alpha beta : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hlam : ContMDiff I 𝓘(ℝ) ∞ lam) (halpha : ContMDiff I 𝓘(ℝ) ∞ alpha)
    (hbeta : ContMDiff I 𝓘(ℝ) ∞ beta) :
    IsAlmostGradientRicciYamabeSoliton I f lam alpha beta ↔
      IsAlmostRicciYamabeSoliton I (mgradient I f) lam alpha beta := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  rw [isAlmostGradientRicciYamabeSoliton_iff, isAlmostRicciYamabeSoliton_iff]
  refine ⟨fun ⟨_, _, _, _, h⟩ ↦ ⟨hG, hlam, halpha, hbeta, fun x u v ↦ ?_⟩,
    fun ⟨_, _, _, _, h⟩ ↦ ⟨hf, hlam, halpha, hbeta, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v]; linarith [h x u v]
  · have hx := h x u v; rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v] at hx; linarith

/-- Specialization at `(1, 0)`: `IsRicciYamabeSoliton I V lam 1 0 ↔ IsRicciSoliton I V lam`. -/
theorem isRicciYamabeSoliton_one_zero_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciYamabeSoliton I V lam 1 0 ↔ IsRicciSoliton I V lam := by
  simp only [isRicciYamabeSoliton_iff, isRicciSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Gradient specialization at `(1, 0)`:
`IsGradientRicciYamabeSoliton I f lam 1 0 ↔ IsGradientRicciSoliton I f lam`. -/
theorem isGradientRicciYamabeSoliton_one_zero_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientRicciYamabeSoliton I f lam 1 0 ↔ IsGradientRicciSoliton I f lam := by
  simp only [isGradientRicciYamabeSoliton_iff, isGradientRicciSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Specialization at `(0, 1)`: `IsRicciYamabeSoliton I V lam 0 1 ↔ IsYamabeSoliton I V lam`. -/
theorem isRicciYamabeSoliton_zero_one_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciYamabeSoliton I V lam 0 1 ↔ IsYamabeSoliton I V lam := by
  simp only [isRicciYamabeSoliton_iff, isYamabeSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Gradient specialization at `(0, 1)`:
`IsGradientRicciYamabeSoliton I f lam 0 1 ↔ IsGradientYamabeSoliton I f lam`. -/
theorem isGradientRicciYamabeSoliton_zero_one_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientRicciYamabeSoliton I f lam 0 1 ↔ IsGradientYamabeSoliton I f lam := by
  simp only [isGradientRicciYamabeSoliton_iff, isGradientYamabeSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Specialization at `(0, 2)` corresponds to the doubled-scalar Yamabe soliton convention
`(1 / 2) 𝓛_V g = (λ - Scal) g`. -/
theorem isRicciYamabeSoliton_zero_two_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciYamabeSoliton I V lam 0 2 ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v =
          (lam - (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) *
            inner ℝ u v := by
  simp only [isRicciYamabeSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Specialization at `(1, -1)`:
`IsRicciYamabeSoliton I V lam 1 (-1) ↔ IsEinsteinSoliton I V lam`. -/
theorem isRicciYamabeSoliton_one_neg_one_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciYamabeSoliton I V lam 1 (-1) ↔ IsEinsteinSoliton I V lam := by
  simp only [isRicciYamabeSoliton_iff, isEinsteinSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Gradient specialization at `(1, -1)`:
`IsGradientRicciYamabeSoliton I f lam 1 (-1) ↔ IsGradientEinsteinSoliton I f lam`. -/
theorem isGradientRicciYamabeSoliton_one_neg_one_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientRicciYamabeSoliton I f lam 1 (-1) ↔ IsGradientEinsteinSoliton I f lam := by
  simp only [isGradientRicciYamabeSoliton_iff, isGradientEinsteinSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Specialization at `(1, -2 ρ)`:
`IsRicciYamabeSoliton I V lam 1 (-2 * rho) ↔ IsRhoEinsteinSoliton I V lam rho`. -/
theorem isRicciYamabeSoliton_one_neg_two_mul_iff {V : Π x : M, TangentSpace I x}
    {lam rho : ℝ} :
    IsRicciYamabeSoliton I V lam 1 (-2 * rho) ↔ IsRhoEinsteinSoliton I V lam rho := by
  simp only [isRicciYamabeSoliton_iff, isRhoEinsteinSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Gradient specialization at `(1, -2 ρ)`:
`IsGradientRicciYamabeSoliton I f lam 1 (-2 * rho) ↔ IsGradientRhoEinsteinSoliton I f lam rho`. -/
theorem isGradientRicciYamabeSoliton_one_neg_two_mul_iff {f : M → ℝ} {lam rho : ℝ} :
    IsGradientRicciYamabeSoliton I f lam 1 (-2 * rho) ↔
      IsGradientRhoEinsteinSoliton I f lam rho := by
  simp only [isGradientRicciYamabeSoliton_iff, isGradientRhoEinsteinSoliton_iff]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `(1 / 2)`-Einstein solitons coincide with Einstein solitons. -/
theorem isRhoEinsteinSoliton_half_iff_isEinsteinSoliton {V : Π x : M, TangentSpace I x}
    {lam : ℝ} :
    IsRhoEinsteinSoliton I V lam (1 / 2) ↔ IsEinsteinSoliton I V lam := by
  rw [← isRicciYamabeSoliton_one_neg_two_mul_iff, ← isRicciYamabeSoliton_one_neg_one_iff,
    show (-2 : ℝ) * (1 / 2) = -1 by norm_num]

/-- `0`-Einstein solitons coincide with Ricci solitons. -/
theorem isRhoEinsteinSoliton_zero_iff_isRicciSoliton {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRhoEinsteinSoliton I V lam 0 ↔ IsRicciSoliton I V lam := by
  rw [← isRicciYamabeSoliton_one_neg_two_mul_iff, mul_zero,
    isRicciYamabeSoliton_one_zero_iff]

/-- Gradient Yamabe soliton bridge. -/
theorem isGradientYamabeSoliton_iff_isYamabeSoliton_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} :
    IsGradientYamabeSoliton I f lam ↔ IsYamabeSoliton I (mgradient I f) lam := by
  rw [← isGradientRicciYamabeSoliton_zero_one_iff, ← isRicciYamabeSoliton_zero_one_iff]
  exact isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient hf

/-- Gradient Einstein soliton bridge. -/
theorem isGradientEinsteinSoliton_iff_isEinsteinSoliton_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} :
    IsGradientEinsteinSoliton I f lam ↔ IsEinsteinSoliton I (mgradient I f) lam := by
  rw [← isGradientRicciYamabeSoliton_one_neg_one_iff, ← isRicciYamabeSoliton_one_neg_one_iff]
  exact isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient hf

/-- Gradient $\rho$-Einstein soliton bridge. -/
theorem isGradientRhoEinsteinSoliton_iff_isRhoEinsteinSoliton_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam rho : ℝ} :
    IsGradientRhoEinsteinSoliton I f lam rho ↔
      IsRhoEinsteinSoliton I (mgradient I f) lam rho := by
  rw [← isGradientRicciYamabeSoliton_one_neg_two_mul_iff,
    ← isRicciYamabeSoliton_one_neg_two_mul_iff]
  exact isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient hf

/-- Every Yamabe soliton vector field is conformal Killing with factor `λ - (1 / 2) Scal`. -/
theorem IsYamabeSoliton.isConformalKillingFieldWith {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsYamabeSoliton I V lam) :
    IsConformalKillingFieldWith I
      (fun x ↦ lam - (1 / 2 : ℝ) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) V := by
  rw [isConformalKillingFieldWith_iff_lieDerivMetric_eq]
  exact ⟨hsol.contMDiff, fun x u v ↦ by linarith [hsol.soliton_eq x u v]⟩

/-- If `(V, λ, α, β)` is a Ricci–Yamabe soliton and `V` is a Killing vector field with `α ≠ 0`,
then `Ric_x(u, v) = ((2 λ - β Scal(x)) / (2 α)) ⟪u, v⟫`. -/
theorem IsRicciYamabeSoliton.ricciTensor_eq_of_isKillingField {V : Π x : M, TangentSpace I x}
    {lam alpha beta : ℝ} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hK : IsKillingField I V) (halpha : alpha ≠ 0) (x : M) (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      ((2 * lam - beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) /
        (2 * alpha)) * inner ℝ u v := by
  have hzero := (isKillingField_iff_lieDerivMetric_eq_zero.1 hK).2 x
  have h := hsol.soliton_eq x u v
  rw [hzero, zero_apply, zero_apply, zero_add] at h
  have h2a : 2 * alpha ≠ 0 := mul_ne_zero two_ne_zero halpha
  rw [div_mul_eq_mul_div, eq_div_iff h2a]
  linarith

/-- If `(V, λ, α, β)` is a Ricci–Yamabe soliton with `α ≠ 0` and `V` is Killing, then the
Levi-Civita connection is Einstein (`CovariantDerivative.IsEinstein`). -/
theorem IsRicciYamabeSoliton.isEinstein_of_isKillingField {V : Π x : M, TangentSpace I x}
    {lam alpha beta : ℝ} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hK : IsKillingField I V) (halpha : alpha ≠ 0) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  rw [cov.isEinstein_iff]
  intro x
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with hn | hn
  · rw [cov.isEinsteinAt_iff]
    ext u v
    have hsub : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp hn
    rw [hsub.elim u 0]; simp
  · rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x hn]
    exact ⟨(2 * lam - beta * cov.scalarCurvature x) / (2 * alpha),
      by ext u v; exact hsol.ricciTensor_eq_of_isKillingField hK halpha x u v⟩

/-- Constant-potential characterization of `IsGradientRicciYamabeSoliton`. -/
theorem isGradientRicciYamabeSoliton_const_iff (c lam alpha beta : ℝ) :
    IsGradientRicciYamabeSoliton I (fun _ : M ↦ c) lam alpha beta ↔
      ∀ (x : M) (u v : TangentSpace I x),
        alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          (lam - (1 / 2 : ℝ) * beta *
            (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v := by
  simp [contMDiff_const]

/-- A gradient Ricci–Yamabe soliton with constant potential and `α ≠ 0` is Einstein. -/
theorem IsGradientRicciYamabeSoliton.isEinstein_of_const {c lam alpha beta : ℝ}
    (hsol : IsGradientRicciYamabeSoliton I (fun _ : M ↦ c) lam alpha beta)
    (halpha : alpha ≠ 0) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein := by
  rw [isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient contMDiff_const,
    mgradient_const (I := I) c] at hsol
  exact hsol.isEinstein_of_isKillingField isKillingField_zero halpha

/-- On a Ricci–Yamabe soliton with a Killing potential field `V`, the scalar curvature satisfies
`(2 α + n β) Scal = 2 n λ`. -/
theorem IsRicciYamabeSoliton.scalarCurvature_eq_of_isKillingField {V : Π x : M, TangentSpace I x}
    {lam alpha beta : ℝ} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hK : IsKillingField I V) (x : M) :
    (2 * alpha + (Module.finrank ℝ E : ℝ) * beta) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      2 * (Module.finrank ℝ E : ℝ) * lam := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hzero := (isKillingField_iff_lieDerivMetric_eq_zero.1 hK).2 x
  have hdiv : divergence I V x = 0 := by
    have hsum := sum_lieDerivMetric_eq_two_mul_divergence V x b
    simp only [hzero, zero_apply, Finset.sum_const_zero] at hsum
    linarith
  have htr : ∑ i, (lieDerivMetric I V x (b i) (b i) +
      2 * alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i)) =
      (Module.finrank ℝ E : ℝ) *
        (2 * lam - beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        lieDerivMetric I V x (b i) (b i) +
          2 * alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i) =
          2 * lam - beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
      simpa [b.inner_eq_one] using hsol.soliton_eq x (b i) (b i)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, sum_lieDerivMetric_eq_two_mul_divergence V x b, hdiv, mul_zero,
    zero_add, ← Finset.mul_sum,
    ← (CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b] at htr
  linarith

end BridgesAndReductions

/-! ### 4. Trace, Yano connection, and GRYS curvature identities -/

section TraceYanoAndCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Almost-RYS trace identity**: for any almost $(\alpha, \beta)$-Ricci–Yamabe soliton,
`2 div V(x) + 2 α(x) Scal(x) = n (2 λ(x) - β(x) Scal(x))`. -/
theorem IsAlmostRicciYamabeSoliton.two_mul_divergence_add_two_mul_scalarCurvature
    {V : Π x : M, TangentSpace I x} {lam alpha beta : M → ℝ}
    (hsol : IsAlmostRicciYamabeSoliton I V lam alpha beta) (x : M) :
    2 * divergence I V x +
      2 * alpha x * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) *
        (2 * lam x -
          beta x * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : ∑ i, (lieDerivMetric I V x (b i) (b i) +
      2 * alpha x * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i)) =
      (Module.finrank ℝ E : ℝ) *
        (2 * lam x - beta x *
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        lieDerivMetric I V x (b i) (b i) +
          2 * alpha x * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i) =
          2 * lam x -
            beta x * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
      simpa [b.inner_eq_one] using hsol.soliton_eq x (b i) (b i)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, sum_lieDerivMetric_eq_two_mul_divergence V x b, ← Finset.mul_sum,
    ← (CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b] at htr
  exact htr

/-- **RYS trace identity**: for any $(\alpha, \beta)$-Ricci–Yamabe soliton,
`2 div V(x) + 2 α Scal(x) = n (2 λ - β Scal(x))`. -/
theorem IsRicciYamabeSoliton.two_mul_divergence_add_two_mul_scalarCurvature
    {V : Π x : M, TangentSpace I x} {lam alpha beta : ℝ}
    (hsol : IsRicciYamabeSoliton I V lam alpha beta) (x : M) :
    2 * divergence I V x +
      2 * alpha * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) *
        (2 * lam - beta * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :=
  (isAlmostRicciYamabeSoliton_const_iff.2 hsol).two_mul_divergence_add_two_mul_scalarCurvature x

/-- **RYS divergence identity**: for any $(\alpha, \beta)$-Ricci–Yamabe soliton,
`div V(x) = n λ - (α + (1 / 2) n β) Scal(x)`. -/
theorem IsRicciYamabeSoliton.divergence_eq {V : Π x : M, TangentSpace I x}
    {lam alpha beta : ℝ} (hsol : IsRicciYamabeSoliton I V lam alpha beta) (x : M) :
    divergence I V x =
      (Module.finrank ℝ E : ℝ) * lam -
        (alpha + (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) * beta) *
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
  linarith [hsol.two_mul_divergence_add_two_mul_scalarCurvature x]

/-- **GRYS trace identity**: for any gradient $(\alpha, \beta)$-Ricci–Yamabe soliton,
`Δf(x) + α Scal(x) = n (λ - (1 / 2) β Scal(x))`. -/
theorem IsGradientRicciYamabeSoliton.laplaceBeltrami_add_scalarCurvature {f : M → ℝ}
    {lam alpha beta : ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta) (x : M) :
    laplaceBeltrami I f x +
      alpha * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) *
        (lam - (1 / 2 : ℝ) * beta *
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) := by
  have htr := ((isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient
    hsol.contMDiff).1 hsol).two_mul_divergence_add_two_mul_scalarCurvature x
  rw [← laplaceBeltrami_def] at htr; linarith

/-- **Yamabe soliton trace identity**: `div V(x) = n (λ - (1 / 2) Scal(x))`. -/
theorem IsYamabeSoliton.divergence_eq {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsYamabeSoliton I V lam) (x : M) :
    divergence I V x =
      (Module.finrank ℝ E : ℝ) *
        (lam - (1 / 2 : ℝ) *
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) := by
  have hsol' := isRicciYamabeSoliton_zero_one_iff.2 hsol
  linarith [hsol'.two_mul_divergence_add_two_mul_scalarCurvature x]

/-- **Gradient Yamabe soliton trace identity**: `Δf(x) = n (λ - (1 / 2) Scal(x))`. -/
theorem IsGradientYamabeSoliton.laplaceBeltrami_eq {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientYamabeSoliton I f lam) (x : M) :
    laplaceBeltrami I f x =
      (Module.finrank ℝ E : ℝ) *
        (lam - (1 / 2 : ℝ) *
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) := by
  have hsol' := isGradientRicciYamabeSoliton_zero_one_iff.2 hsol
  linarith [hsol'.laplaceBeltrami_add_scalarCurvature x]

/-- **$\rho$-Einstein soliton trace identity**: `div V(x) + (1 - n ρ) Scal(x) = n λ`. -/
theorem IsRhoEinsteinSoliton.divergence_add_scalarCurvature {V : Π x : M, TangentSpace I x}
    {lam rho : ℝ} (hsol : IsRhoEinsteinSoliton I V lam rho) (x : M) :
    divergence I V x +
      (1 - (Module.finrank ℝ E : ℝ) * rho) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * lam := by
  linarith [(isRicciYamabeSoliton_one_neg_two_mul_iff.2 hsol).divergence_eq x]

/-- **Covariant derivative of `𝓛_V g` for a Ricci–Yamabe soliton**:
`(∇_w (𝓛_V g))_x(u, v) = -2 α (∇_w Ric)_x(u, v) - β dScal_x(w) ⟪u, v⟫`. -/
theorem IsRicciYamabeSoliton.derivBilinearTensor_lieDerivMetric_eq
    {V : Π x : M, TangentSpace I x} {lam alpha beta : ℝ}
    (hsol : IsRicciYamabeSoliton I V lam alpha beta) (x : M) (u v w : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
        (lieDerivMetric I V) x u v w =
      -2 * alpha * (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u v w -
        beta * mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x w *
          inner ℝ u v := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ lieDerivMetric I V y (U y) (W y)) =
      fun y ↦ (2 * lam + (-beta) * cov.scalarCurvature y) * inner ℝ (U y) (W y) +
        (-2 * alpha) * cov.ricciTensor y (U y) (W y) :=
    funext fun y ↦ by linarith [hsol.soliton_eq y (U y) (W y)]
  rw [cov.derivBilinearTensor_apply
      (fun _ _ hσ hτ ↦ mdifferentiableAt_lieDerivMetric_apply hsol.contMDiff hσ hτ) hUd hWd w,
    hfun, mvfderiv_scalarCurvature_mul_inner_add_ricci (2 * lam) (-beta) (-2 * alpha) hUd hWd w]
  have hL1 := hsol.soliton_eq x (cov U x w) (W x)
  have hL2 := hsol.soliton_eq x (U x) (cov W x w); linarith

/-- **Constant-scalar-curvature covariant derivative of `𝓛_V g`**: when `dScal_x = 0`,
`(∇_w (𝓛_V g))_x(u, v) = -2 α (∇_w Ric)_x(u, v)`. -/
theorem IsRicciYamabeSoliton.derivBilinearTensor_lieDerivMetric_of_mvfderiv_scalarCurvature_eq_zero
    {V : Π x : M, TangentSpace I x} {lam alpha beta : ℝ}
    (hsol : IsRicciYamabeSoliton I V lam alpha beta) {x : M}
    (hScal : mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = 0)
    (u v w : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
        (lieDerivMetric I V) x u v w =
      -2 * alpha * (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u v w := by
  rw [hsol.derivBilinearTensor_lieDerivMetric_eq x u v w, hScal, zero_apply]; ring

/-- **Yano connection Lie-derivative formula for a Ricci–Yamabe soliton**:
`⟪(𝓛_V ∇)_x(u, v), w⟫ = α ((∇_w Ric)(u, v) - (∇_u Ric)(v, w) - (∇_v Ric)(w, u)) +
(β / 2) (dScal(w) ⟪u, v⟫ - dScal(u) ⟪v, w⟫ - dScal(v) ⟪w, u⟫)`. -/
theorem IsRicciYamabeSoliton.inner_lieDerivConnTensor_eq
    {V : Π x : M, TangentSpace I x} {lam alpha beta : ℝ}
    (hsol : IsRicciYamabeSoliton I V lam alpha beta) (x : M) (u v w : TangentSpace I x) :
    inner ℝ (lieDerivConnTensor I V x u v) w =
      alpha * ((CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u v w -
          (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x v w u -
          (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x w u v) +
        (beta / 2) *
          (mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x w *
              inner ℝ u v -
            mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x u *
              inner ℝ v w -
            mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x v *
              inner ℝ w u) := by
  have hkoszul := two_mul_inner_lieDerivConnTensor hsol.contMDiff x u v w
  rw [hsol.derivBilinearTensor_lieDerivMetric_eq x v w u,
    hsol.derivBilinearTensor_lieDerivMetric_eq x w u v,
    hsol.derivBilinearTensor_lieDerivMetric_eq x u v w] at hkoszul; linarith

/-- **Yano connection Lie-derivative formula at constant scalar curvature**: when `dScal_x = 0`,
`⟪(𝓛_V ∇)_x(u, v), w⟫ = α ((∇_w Ric)(u, v) - (∇_u Ric)(v, w) - (∇_v Ric)(w, u))`. -/
theorem IsRicciYamabeSoliton.inner_lieDerivConnTensor_of_mvfderiv_scalarCurvature_eq_zero
    {V : Π x : M, TangentSpace I x} {lam alpha beta : ℝ}
    (hsol : IsRicciYamabeSoliton I V lam alpha beta) {x : M}
    (hScal : mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = 0)
    (u v w : TangentSpace I x) :
    inner ℝ (lieDerivConnTensor I V x u v) w =
      alpha * ((CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u v w -
          (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x v w u -
          (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x w u v) := by
  rw [hsol.inner_lieDerivConnTensor_eq x u v w, hScal]; simp

/-- **Gradient RYS covariant-derivative formula**:
`⟪∇_u (grad f), v⟫ = (λ - (1 / 2) β Scal(x)) ⟪u, v⟫ - α Ric(u, v)`. -/
theorem IsGradientRicciYamabeSoliton.inner_leviCivitaConnection_mgradient {f : M → ℝ}
    {lam alpha beta : ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (mgradient I f) x u) v =
      (lam - (1 / 2 : ℝ) * beta *
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v -
        alpha * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v := by
  have h := hsol.soliton_eq x u v
  rw [← ModelWithCorners.hessianForm_apply, ModelWithCorners.hessianForm_def,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  linarith

/-- **GRYS curvature identity**: for any gradient $(\alpha, \beta)$-Ricci–Yamabe soliton,
`⟪R(u, v)(grad f), w⟫ = α ((∇_v Ric)(u, w) - (∇_u Ric)(v, w)) +
(β / 2) (dScal(v) ⟪u, w⟫ - dScal(u) ⟪v, w⟫)`. -/
theorem IsGradientRicciYamabeSoliton.inner_curvatureTensor_mgradient {f : M → ℝ}
    {lam alpha beta : ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v
        (mgradient I f x)) w =
      alpha * ((CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u w v -
          (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x v w u) +
        (beta / 2) *
          (mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x v *
              inner ℝ u w -
            mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x u *
              inner ℝ v w) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hstep {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (d : TangentSpace I x) :
      mvfderiv I (fun y ↦ hessian I f y (A y) (B y)) x d -
          hessian I f x (cov A x d) (B x) - hessian I f x (A x) (cov B x d) =
        -(1 / 2 : ℝ) * beta * mvfderiv I cov.scalarCurvature x d * inner ℝ (A x) (B x) -
          alpha * cov.derivRicciTensor x (A x) (B x) d := by
    have hfun : (fun y ↦ hessian I f y (A y) (B y)) =
        fun y ↦ (lam + (-(1 / 2 : ℝ) * beta) * cov.scalarCurvature y) * inner ℝ (A y) (B y) +
          (-alpha) * cov.ricciTensor y (A y) (B y) :=
      funext fun y ↦ by linarith [hsol.soliton_eq y (A y) (B y)]
    rw [hfun, mvfderiv_scalarCurvature_mul_inner_add_ricci lam (-(1 / 2 : ℝ) * beta) (-alpha)
      (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp)) d]
    have hH1 := hsol.soliton_eq x (cov A x d) (B x)
    have hH2 := hsol.soliton_eq x (A x) (cov B x d); linarith
  have hcurv := mvfderiv_hessian_sub_swap hsol.contMDiff hX hY hZ x
  have h1 := hstep hX hY (Z x); have h2 := hstep hX hZ (Y x)
  rw [hcov.derivRicciTensor_comm ht x (X x) (Y x), real_inner_comm (Y x) (X x)] at h1
  rw [hcov.derivRicciTensor_comm ht x (X x) (Z x), real_inner_comm (Z x) (X x)] at h2
  simp only [cov] at hcurv h1 h2; linarith

/-- **GRYS curvature identity at constant scalar curvature**: when `dScal_x = 0`,
`⟪R(u, v)(grad f), w⟫ = α ((∇_v Ric)(u, w) - (∇_u Ric)(v, w))`. -/
theorem
    IsGradientRicciYamabeSoliton.inner_curvatureTensor_mgradient_of_mvfderiv_scalarCurvature_eq_zero
    {f : M → ℝ} {lam alpha beta : ℝ}
    (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta) {x : M}
    (hScal : mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = 0)
    (u v w : TangentSpace I x) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v
        (mgradient I f x)) w =
      alpha * ((CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u w v -
          (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x v w u) := by
  rw [hsol.inner_curvatureTensor_mgradient x u v w, hScal]; simp

/-- **GRYS curvature identity for constant scalar curvature manifolds**: if `Scal ≡ r₀`, then
`⟪R(u, v)(grad f), w⟫ = α ((∇_v Ric)(u, w) - (∇_u Ric)(v, w))`. -/
theorem IsGradientRicciYamabeSoliton.inner_curvatureTensor_mgradient_of_const_scalarCurvature
    {f : M → ℝ} {lam alpha beta r₀ : ℝ}
    (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (hScal : (CovariantDerivative.leviCivitaConnection I M).scalarCurvature = fun _ ↦ r₀)
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v
        (mgradient I f x)) w =
      alpha * ((CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x u w v -
          (CovariantDerivative.leviCivitaConnection I M).derivRicciTensor x v w u) := by
  refine hsol.inner_curvatureTensor_mgradient_of_mvfderiv_scalarCurvature_eq_zero ?_ u v w
  rw [hScal]; ext z; simp [mvfderiv]

/-- **Contracted Bianchi identity for gradient Ricci–Yamabe solitons**:
`2 Ric(u, grad f) = (α + (n - 1) β) dScal(u)` at every `x ∈ M` and `u ∈ T_x M`. -/
theorem IsGradientRicciYamabeSoliton.two_mul_ricciTensor_mgradient {f : M → ℝ}
    {lam alpha beta : ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (x : M) (u : TangentSpace I x) :
    2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u (mgradient I f x) =
      (alpha + ((Module.finrank ℝ E : ℝ) - 1) * beta) *
        mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x u := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hRic : cov.ricciTensor x u (mgradient I f x) =
      -∑ i, inner ℝ (cov.curvatureTensor x u (b i) (mgradient I f x)) (b i) := by
    rw [cov.ricciTensor_eq_sum_inner x b u (mgradient I f x), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cov.curvatureTensor_antisymm x (b i) u, LinearMap.neg_apply, inner_neg_right,
      real_inner_comm (b i)]
  have hsum_curv :
      ∑ i, inner ℝ (cov.curvatureTensor x u (b i) (mgradient I f x)) (b i) =
        alpha * (∑ i, cov.derivRicciTensor x u (b i) (b i) -
            ∑ i, cov.derivRicciTensor x (b i) (b i) u) +
          (beta / 2) * (∑ i, mvfderiv I cov.scalarCurvature x (b i) * inner ℝ u (b i) -
            ∑ i, mvfderiv I cov.scalarCurvature x u * inner ℝ (b i) (b i)) := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (cov.curvatureTensor x u (b i) (mgradient I f x)) (b i) =
          alpha * (cov.derivRicciTensor x u (b i) (b i) -
              cov.derivRicciTensor x (b i) (b i) u) +
            (beta / 2) * (mvfderiv I cov.scalarCurvature x (b i) * inner ℝ u (b i) -
              mvfderiv I cov.scalarCurvature x u * inner ℝ (b i) (b i)) :=
      hsol.inner_curvatureTensor_mgradient x u (b i) (b i)
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdivRic : ∑ i, cov.derivRicciTensor x u (b i) (b i) =
      (1 / 2 : ℝ) * mvfderiv I cov.scalarCurvature x u := by
    have h := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b u
    have hswap : (fun i ↦ cov.derivRicciTensor x (b i) u (b i)) =
        fun i ↦ cov.derivRicciTensor x u (b i) (b i) :=
      funext fun i ↦ by rw [hcov.derivRicciTensor_comm ht x (b i) u]
    rw [hswap] at h; linarith
  have htrRic : ∑ i, cov.derivRicciTensor x (b i) (b i) u = mvfderiv I cov.scalarCurvature x u :=
    hcov.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b u
  have hrepro : ∑ i, mvfderiv I cov.scalarCurvature x (b i) * inner ℝ u (b i) =
      mvfderiv I cov.scalarCurvature x u := by
    conv_rhs => rw [← b.sum_repr' u]
    simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm u]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdim : ∑ i, mvfderiv I cov.scalarCurvature x u * inner ℝ (b i) (b i) =
      (Module.finrank ℝ E : ℝ) * mvfderiv I cov.scalarCurvature x u := by
    simp only [b.inner_eq_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, nsmul_eq_mul]
  rw [hRic, hsum_curv, hdivRic, htrRic, hrepro, hdim]; ring

end TraceYanoAndCurvature

/-! ### 5. Domain-authentic Euclidean witnesses -/

section EuclideanWitnesses

/-- **Stationary Euclidean Ricci–Yamabe flow witness**: the constant Euclidean metric on
`EuclideanSpace ℝ (Fin d)` is a stationary solution to `IsRicciYamabeFlowFamily` on `Set.univ`
for all `α, β : ℝ`. -/
theorem isRicciYamabeFlowFamily_const_euclideanSpace (d : ℕ) (alpha beta : ℝ) :
    IsRicciYamabeFlowFamily (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ∞) (F := EuclideanSpace ℝ (Fin d))
        (V := fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x))
      alpha beta Set.univ := by
  let F := EuclideanSpace ℝ (Fin d)
  let g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  have hg₀ : (RiemannianBundle.g (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)) =
      g₀.toRiemannianMetric := by
    cases h : (RiemannianBundle.g (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)) with
    | mk i s p c b =>
      cases h2 : g₀.toRiemannianMetric with
      | mk i2 s2 p2 c2 b2 =>
        congr 1; funext y; ext w₁ w₂
        have heq := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
          (IB := 𝓘(ℝ, F)) (n := ∞) (F := F) (V := fun z : F ↦ TangentSpace 𝓘(ℝ, F) z) y w₁ w₂
        change (g₀.toRiemannianMetric).inner y w₁ w₂ =
          (RiemannianBundle.g (E := fun z : F ↦ TangentSpace 𝓘(ℝ, F) z)).inner y w₁ w₂ at heq
        rw [h, h2] at heq; exact heq.symm
  have hcurv (x : F) (w u v : TangentSpace 𝓘(ℝ, F) x) :
      (let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g₀.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).curvatureTensor x w u v) = 0 := by
    have htr :=
      ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq
        (I := 𝓘(ℝ, F)) (M := F) hg₀ x
    rw [congr($(htr) w u v)]; simp [curvatureTensor_leviCivitaConnection_model_space]
  have hRic0 (x : F) (u v : TangentSpace 𝓘(ℝ, F) x) :
      (let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g₀.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor x u v) = 0 := by
    let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g₀.toRiemannianMetric⟩
    rw [CovariantDerivative.ricciTensor_apply]
    have hzero :
        (((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).curvatureTensor x).flip u).flip v =
          0 := by ext w; exact hcurv x w u v
    rw [hzero, map_zero]
  have hScal0 (x : F) : g₀.scalarCurvature x = 0 := by
    rw [g₀.scalarCurvature_def x]
    let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g₀.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
      ⟨_, g₀.contMDiff, fun _ _ _ ↦ rfl⟩
    set cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F
    exact cov.scalarCurvature_eq_zero_of_ricciTensor_eq_zero x (by ext u v; exact hRic0 x u v)
  rw [isRicciYamabeFlowFamily_const_iff]
  intro x u v; rw [hRic0 x u v, hScal0 x]; ring

/-- **Stationary Euclidean Yamabe flow witness**: the constant Euclidean metric on
`EuclideanSpace ℝ (Fin d)` is a stationary solution to `IsYamabeFlowFamily` on `Set.univ`. -/
theorem isYamabeFlowFamily_const_euclideanSpace (d : ℕ) :
    IsYamabeFlowFamily (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ∞) (F := EuclideanSpace ℝ (Fin d))
        (V := fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x))
      Set.univ :=
  isRicciYamabeFlowFamily_zero_one_iff.1 (isRicciYamabeFlowFamily_const_euclideanSpace d 0 1)

/-- **Euclidean radial Ricci–Yamabe soliton**: on `EuclideanSpace ℝ (Fin d)`, the radial vector
field `V(x) = λ • x` satisfies `IsRicciYamabeSoliton` for every `λ, α, β : ℝ`. -/
theorem isRicciYamabeSoliton_euclideanRadial (d : ℕ) (lam alpha beta : ℝ) :
    IsRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm (lam • x))
      lam alpha beta where
  contMDiff := (isRicciSoliton_euclideanRadial d lam).contMDiff
  soliton_eq x u v := by
    let F := EuclideanSpace ℝ (Fin d)
    let V : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (lam • y)
    have hR := (isRicciSoliton_euclideanRadial d lam).soliton_eq x u v
    change (1 / 2 : ℝ) * lieDerivMetric 𝓘(ℝ, F) V x u v +
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor x u v =
      lam * inner ℝ u v at hR
    rw [ricciTensor_leviCivitaConnection_model_space x] at hR ⊢
    rw [scalarCurvature_leviCivitaConnection_model_space x]
    simp only [LinearMap.zero_apply, add_zero, mul_zero, sub_zero] at hR ⊢; linarith

/-- **Euclidean Gaussian gradient Ricci–Yamabe soliton**: on `EuclideanSpace ℝ (Fin d)`, the
quadratic potential `f(x) = (λ / 2) * ‖x‖ ^ 2` satisfies `IsGradientRicciYamabeSoliton` for every
`λ, α, β : ℝ`. -/
theorem isGradientRicciYamabeSoliton_gaussian_euclideanSpace (d : ℕ) (lam alpha beta : ℝ) :
    IsGradientRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖x‖ ^ 2) lam alpha beta := by
  have hg := isGradientRicciSoliton_gaussian_euclideanSpace d lam
  rw [isGradientRicciYamabeSoliton_iff]
  refine ⟨hg.contMDiff, fun x u v ↦ ?_⟩
  have hx := hg.bakryEmeryRicci_eq x u v
  rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space x] at hx
  rw [ricciTensor_leviCivitaConnection_model_space x,
    scalarCurvature_leviCivitaConnection_model_space x]
  simp only [LinearMap.zero_apply, zero_add] at hx
  simp only [LinearMap.zero_apply, mul_zero, add_zero, sub_zero]
  exact hx

/-- Non-vacuity witness for proper Ricci–Yamabe solitons (`α = 2`, `IsProperRicciYamabeSoliton 2`)
on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`): for every `λ ≠ 0`, the Gaussian potential gives a
proper gradient `(2, 3)`-Ricci–Yamabe soliton with nonvanishing gradient. -/
theorem exists_proper_isGradientRicciYamabeSoliton_euclideanSpace (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : lam ≠ 0) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (alpha beta : ℝ),
      IsProperRicciYamabeSoliton alpha ∧
        IsGradientRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f lam alpha beta ∧
        mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f ≠ 0 :=
  ⟨fun x ↦ (lam / 2) * ‖x‖ ^ 2, 2, 3, ⟨by norm_num, by norm_num⟩,
    isGradientRicciYamabeSoliton_gaussian_euclideanSpace d lam 2 3,
    mgradient_gaussian_euclideanSpace_ne_zero (Nat.pos_of_ne_zero (NeZero.ne d)) hlam⟩

/-- **Anisotropic linear non-RYS witness**: on `EuclideanSpace ℝ (Fin 3)`, the anisotropic linear
vector field `V(x) = (x 0) • e₀` fails to be an `(α, β)`-Ricci–Yamabe soliton for every
`λ, α, β : ℝ`. -/
theorem not_isRicciYamabeSoliton_euclideanAnisotropic (lam alpha beta : ℝ) :
    ¬ IsRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
          (x 0 • EuclideanSpace.single 0 1)) lam alpha beta := by
  intro hsol
  apply not_isRicciSoliton_euclideanAnisotropic lam
  refine ⟨hsol.contMDiff, fun x u v ↦ ?_⟩
  have hx := hsol.soliton_eq x u v
  rw [ricciTensor_leviCivitaConnection_model_space x] at hx ⊢
  rw [scalarCurvature_leviCivitaConnection_model_space x] at hx
  simp only [LinearMap.zero_apply, mul_zero, add_zero, sub_zero] at hx ⊢; linarith

/-- **Quartic non-GRYS witness**: on `EuclideanSpace ℝ (Fin d)` with `0 < d`, the quartic
potential `f(x) = ‖x‖ ^ 4` is not a gradient $(\alpha, \beta)$-Ricci–Yamabe soliton for any
`λ, α, β : ℝ`. -/
theorem not_isGradientRicciYamabeSoliton_norm_pow_four_euclideanSpace {d : ℕ} (hd : 0 < d)
    (lam alpha beta : ℝ) :
    ¬ IsGradientRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4) lam alpha beta := by
  intro hsol
  apply not_isGradientRicciSoliton_norm_pow_four_euclideanSpace hd lam
  rw [isGradientRicciSoliton_iff]
  refine ⟨hsol.contMDiff, fun x u v ↦ ?_⟩
  have hx := hsol.soliton_eq x u v
  rw [ricciTensor_leviCivitaConnection_model_space x] at hx ⊢
  rw [scalarCurvature_leviCivitaConnection_model_space x] at hx
  simp only [LinearMap.zero_apply, zero_add, mul_zero, sub_zero] at hx ⊢; linarith

end EuclideanWitnesses

end TauCeti.Manifold
