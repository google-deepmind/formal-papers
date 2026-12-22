module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Pseudo-Riemannian Gradient, Hessian, Conformal Killing Fields, and Skew Endomorphisms

Domain-agnostic pseudo-Riemannian first- and second-order calculus on smooth finite-dimensional
manifolds equipped with a smooth nondegenerate symmetric bilinear metric `g` and a covariant
derivative `cov`, without positivity (`[RiemannianBundle]`) assumptions.

## Main declarations

- `PseudoRiemannian.grad`, `apply_grad_apply`, `apply_apply_grad`, `eq_grad_iff`,
  `contMDiff_grad`, `mdifferentiableAt_grad`, `grad_const`, `grad_zero`, `grad_add`, `grad_smul`:
  sharp gradient of a real-valued function and its algebraic and regularity API.
- `PseudoRiemannian.hessian`, `hessian_apply`, `hessian_eq_mvfderiv_sub`, `hessian_comm`,
  `hessian_isSymm`, `lieDerivMetric_grad_eq_two_mul_hessian`, `hessian_const`, `hessian_zero`,
  `hessian_add`, `hessian_smul`, `PseudoRiemannian.laplaceBeltrami`,
  `laplaceBeltrami_eq_metricTrace_hessian`, `laplaceBeltrami_const`, `laplaceBeltrami_zero`,
  `laplaceBeltrami_add`, `laplaceBeltrami_smul`: covariant Hessian bilinear form and
  Laplace–Beltrami / d'Alembertian wave operator.
- `PseudoRiemannian.IsEinsteinWith`, `IsEinstein`, `IsEinsteinConst`,
  `PseudoRiemannian.IsConformalKillingWith`, `IsConformalKilling`, `IsHomotheticWith`,
  `IsHomothetic`, `IsProperHomothetic`, `IsProperConformalKilling`,
  `IsConformalKillingWith.conformalFactor_eq_div`, `conformalFactor_unique`,
  `contMDiff_conformalFactor`, `isHomothetic_iff`, `isProperConformalKilling_iff`:
  Einstein and conformal Killing / homothetic hierarchy and smoothness of the conformal factor.
- `PseudoRiemannian.skewEndo`, `apply_apply_skewEndo`, `apply_skewEndo_apply`,
  `apply_skewEndo_self`, `skewEndo_zero`, `contMDiff_skewEndo`,
  `PseudoRiemannian.divSkewEndo`, `divSkewEndo_eq_metricTrace`, `divSkewEndo_eq_sum_dualBasis`,
  `divSkewEndo_eq_sum_pseudoOrthonormal`, `apply_hom_skewEndo_comm`,
  `skewEndo_cyclic_sum_eq_zero`, `mvfderiv_self_add_two_apply_skewEndo_sub_lieDerivMetric`:
  skew-self-adjoint part of `∇V`, its divergence, closedness cyclic identity, and pointwise
  squared-norm identity.

## References

- B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapters 3 and 9.
- W. Kühnel and H.-B. Rademacher, *Conformal vector fields on pseudo-Riemannian spaces*,
  Differential Geom. Appl. 7 (1997), 237–250.
* Soumendu Roy, Santu Dey, Arindam Bhattacharyya, *Geometrical structure in a perfect fluid
  spacetime with conformal Ricci-Yamabe soliton*, arXiv:2105.11142 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Pseudo-Riemannian Sharp Gradient -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **pseudo-Riemannian sharp gradient** `grad g f x ∈ T_x M` of a real-valued function `f`
with respect to a smooth nondegenerate metric `g`, obtained by raising the index of `df_x`. -/
def grad (f : M → ℝ) (x : M) : TangentSpace I x :=
  g.sharp x (mvfderiv I f x).toLinearMap

theorem grad_def (f : M → ℝ) (x : M) :
    grad g f x = g.sharp x (mvfderiv I f x).toLinearMap := by rfl

@[simp, grind =] theorem apply_grad_apply (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x (grad g f x) v = mvfderiv I f x v := by
  rw [grad_def]; exact g.apply_sharp_apply x (mvfderiv I f x).toLinearMap v

/-- Symmetric pairing identity: `g_x (v, grad g f x) = df_x v`. -/
theorem apply_apply_grad (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x v (grad g f x) = mvfderiv I f x v := by rw [g.apply_comm, apply_grad_apply]

/-- Uniqueness characterization of `grad g f x` by pairing against all tangent vectors. -/
theorem eq_grad_iff (f : M → ℝ) (x : M) (u : TangentSpace I x) :
    u = grad g f x ↔ ∀ v, g x u v = mvfderiv I f x v := by
  rw [grad_def]; exact g.eq_sharp_iff x u (mvfderiv I f x).toLinearMap

private theorem contMDiffAt_grad_aux {n m : ℕ∞ω} (hm : m ≤ ∞) (hmn : m + 1 ≤ n) {f : M → ℝ}
    {x : M} (hf : ContMDiffAt I 𝓘(ℝ) n f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) m (fun y ↦ TotalSpace.mk' E y (grad g f y)) x := by
  have hdf : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (mvfderiv I f y)) x := by
    rw [TauCeti.contMDiffAt_hom_bundle_iff]
    intro v
    let _ : IsManifold I (m + 1) M :=
      IsManifold.of_le (m := m + 1) (n := ∞) (by simpa using add_le_add_left hm 1)
    exact (contMDiffAt_totalSpace_iff (F := ℝ) (E := Trivial M ℝ)).2
      ⟨contMDiffAt_proj (TangentSpace I), hf.contMDiffAt_mvfderiv_apply (p := ⟨x, v⟩) hmn⟩
  simpa only [grad_def] using g.contMDiffAt_sharp hm hdf

/-- The pseudo-Riemannian gradient of a smooth function is a smooth vector field. -/
theorem contMDiff_grad {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) : CMDiff ∞ (T% (grad g f)) :=
  fun x ↦ contMDiffAt_grad_aux g le_rfl (by simp) (hf x)

/-- The pseudo-Riemannian gradient of a `C²` function at `x` is differentiable at `x`. -/
theorem mdifferentiableAt_grad {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    MDiffAt (T% (grad g f)) x :=
  (contMDiffAt_grad_aux g (m := 1) (by simp) (by norm_num) hf).mdifferentiableAt (by simp)

@[simp] theorem grad_const (c : ℝ) (x : M) : grad g (fun _ : M ↦ c) x = 0 := by
  rw [grad_def, mvfderiv_const]; simp

@[simp] theorem grad_zero (x : M) : grad g (0 : M → ℝ) x = 0 := grad_const g 0 x

/-- Additivity of `grad` at a point where both functions are differentiable. -/
theorem grad_add {f₁ f₂ : M → ℝ} {x : M} (hf₁ : MDiffAt f₁ x) (hf₂ : MDiffAt f₂ x) :
    grad g (f₁ + f₂) x = grad g f₁ x + grad g f₂ x := by
  rw [grad_def, mvfderiv_add hf₁ hf₂, ContinuousLinearMap.toLinearMap_add, map_add]; rfl

@[simp] theorem grad_smul (c : ℝ) (f : M → ℝ) (x : M) : grad g (c • f) x = c • grad g f x := by
  rw [grad_def, TauCeti.mvfderiv_const_smul_field, ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl

end Gradient

/-! ### 2. Pseudo-Riemannian Hessian and Laplace–Beltrami Operator -/

section HessianLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Explicit

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The **pseudo-Riemannian Hessian** of a real-valued function `f` at `x` with respect to
`(g, cov)`, defined as `(u, v) ↦ g_x (∇_u (grad g f), v)`. -/
def hessian (f : M → ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.compLeft (cov (grad g f) x).toLinearMap

theorem hessian_def (f : M → ℝ) (x : M) :
    hessian g cov f x = (g x).toBilinForm.compLeft (cov (grad g f) x).toLinearMap := by rfl

@[simp, grind =] theorem hessian_apply (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    hessian g cov f x u v = g x (cov (grad g f) x u) v := by rfl

@[simp] theorem hessian_const (c : ℝ) (x : M) : hessian g cov (fun _ : M ↦ c) x = 0 := by
  have hgrad : grad g (fun _ : M ↦ c) = 0 := funext (grad_const g c)
  ext u v; rw [hessian_apply, hgrad, cov.zero]; simp

@[simp] theorem hessian_zero (x : M) : hessian g cov (0 : M → ℝ) x = 0 :=
  hessian_const g cov 0 x

private theorem cov_grad_add {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : ContMDiffAt I 𝓘(ℝ) 2 f₁ x) (hf₂ : ContMDiffAt I 𝓘(ℝ) 2 f₂ x) :
    cov (grad g (f₁ + f₂)) x = cov (grad g f₁) x + cov (grad g f₂) x := by
  rcases (contMDiffWithinAt_univ.2 hf₁).contMDiffOn' (m := 2) le_rfl (by simp) with
    ⟨u₁, hu₁, hx₁, hfu₁⟩
  rcases (contMDiffWithinAt_univ.2 hf₂).contMDiffOn' (m := 2) le_rfl (by simp) with
    ⟨u₂, hu₂, hx₂, hfu₂⟩
  simp only [Set.insert_eq_of_mem, Set.mem_univ, Set.univ_inter] at hfu₁ hfu₂
  have heq : grad g (f₁ + f₂) =ᶠ[𝓝 x] grad g f₁ + grad g f₂ := by
    filter_upwards [(hu₁.inter hu₂).mem_nhds ⟨hx₁, hx₂⟩] with y hy
    exact grad_add g
      (((hfu₁ y hy.1).contMDiffAt (hu₁.mem_nhds hy.1)).mdifferentiableAt (by simp))
      (((hfu₂ y hy.2).contMDiffAt (hu₂.mem_nhds hy.2)).mdifferentiableAt (by simp))
  have h1 := mdifferentiableAt_grad g hf₁; have h2 := mdifferentiableAt_grad g hf₂
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (mdifferentiableAt_grad g (hf₁.add hf₂))
    (mdifferentiableAt_add_section h1 h2) Filter.univ_mem heq,
    cov.isCovariantDerivativeOnUniv.add h1 h2]

/-- Additivity of the pseudo-Riemannian Hessian for functions that are `C²` at `x`. -/
theorem hessian_add {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : ContMDiffAt I 𝓘(ℝ) 2 f₁ x) (hf₂ : ContMDiffAt I 𝓘(ℝ) 2 f₂ x) :
    hessian g cov (f₁ + f₂) x = hessian g cov f₁ x + hessian g cov f₂ x := by
  ext u v
  simp only [hessian_apply, LinearMap.BilinForm.add_apply, cov_grad_add g cov hf₁ hf₂,
    add_apply, map_add]

/-- Scaling the input function by a real constant scales its pseudo-Riemannian Hessian. -/
theorem hessian_smul (c : ℝ) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    hessian g cov (c • f) x = c • hessian g cov f x := by
  have hgrad : grad g (c • f) = c • grad g f := funext (grad_smul g c f)
  ext u v
  simp only [hessian_apply, LinearMap.smul_apply, smul_eq_mul, hgrad,
    cov.isCovariantDerivativeOnUniv.smul_const c (mdifferentiableAt_grad g hf),
    smul_apply, map_smul]

/-- The **pseudo-Riemannian Laplace–Beltrami (wave) operator** `Δ_g f = div (grad g f)`. -/
def laplaceBeltrami (f : M → ℝ) (x : M) : ℝ := divVec cov (grad g f) x

theorem laplaceBeltrami_def (f : M → ℝ) (x : M) :
    laplaceBeltrami g cov f x = divVec cov (grad g f) x := by rfl

/-- The pseudo-Riemannian Laplace–Beltrami operator equals the metric trace of the Hessian. -/
theorem laplaceBeltrami_eq_metricTrace_hessian (f : M → ℝ) (x : M) :
    laplaceBeltrami g cov f x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (hessian g cov f x) := by
  rw [laplaceBeltrami_def, divVec_def, hessian_def, LinearMap.BilinForm.metricTrace_compLeft]

@[simp] theorem laplaceBeltrami_const (c : ℝ) (x : M) :
    laplaceBeltrami g cov (fun _ : M ↦ c) x = 0 := by
  rw [laplaceBeltrami_eq_metricTrace_hessian, hessian_const, LinearMap.BilinForm.metricTrace_zero]

@[simp] theorem laplaceBeltrami_zero (x : M) : laplaceBeltrami g cov (0 : M → ℝ) x = 0 :=
  laplaceBeltrami_const g cov 0 x

/-- Additivity of `laplaceBeltrami` for functions that are `C²` at `x`. -/
theorem laplaceBeltrami_add {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : ContMDiffAt I 𝓘(ℝ) 2 f₁ x) (hf₂ : ContMDiffAt I 𝓘(ℝ) 2 f₂ x) :
    laplaceBeltrami g cov (f₁ + f₂) x =
      laplaceBeltrami g cov f₁ x + laplaceBeltrami g cov f₂ x := by
  rw [laplaceBeltrami_eq_metricTrace_hessian, hessian_add g cov hf₁ hf₂,
    LinearMap.BilinForm.metricTrace_add, ← laplaceBeltrami_eq_metricTrace_hessian,
    ← laplaceBeltrami_eq_metricTrace_hessian]

/-- Constant real homogeneity of `laplaceBeltrami` for a function that is `C²` at `x`. -/
theorem laplaceBeltrami_smul (c : ℝ) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplaceBeltrami g cov (c • f) x = c * laplaceBeltrami g cov f x := by
  rw [laplaceBeltrami_eq_metricTrace_hessian, hessian_smul g cov c hf,
    LinearMap.BilinForm.metricTrace_smul, ← laplaceBeltrami_eq_metricTrace_hessian]

end Explicit

section Symmetry

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- For a metric-compatible connection `cov`, a `C²` function `f`, and a differentiable vector field
`V`, the Hessian satisfies `Hess_f(u, V_x) = u(V f) - (∇_u V) f`. -/
theorem hessian_eq_mvfderiv_sub (hcov : g.IsMetricCompatible cov) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I x) :
    hessian g cov f x u (V x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - mvfderiv I f x (cov V x u) := by
  have hm := hcov.mvfderiv_eq (mdifferentiableAt_grad g hf) hV u
  have hfun : (fun y ↦ g y (grad g f y) (V y)) = fun y ↦ mvfderiv I f y (V y) :=
    funext fun y ↦ apply_grad_apply g f y (V y)
  rw [hfun, apply_grad_apply] at hm
  rw [hessian_apply]; linarith

/-- Symmetry of the pseudo-Riemannian Hessian for the Levi-Civita connection of `g`. -/
theorem hessian_comm (hcov : g.IsLeviCivitaConnection cov) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (u v : TangentSpace I x) :
    hessian g cov f x u v = hessian g cov f x v u := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let U : Π y : M, TangentSpace I y := FiberBundle.extend E u
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hUV := hessian_eq_mvfderiv_sub hcov.isMetricCompatible hf hV (U x)
  have hVU := hessian_eq_mvfderiv_sub hcov.isMetricCompatible hf hU (V x)
  have hcomm := mvfderiv_mlieBracket hf (by simp) hU hV
  have htor_df := congrArg (mvfderiv I f x) ((torsion_eq_zero_iff cov).1 hcov.torsion hU hV)
  simp only [map_sub, U, V, FiberBundle.extend_apply_self] at hUV hVU hcomm htor_df
  rw [hUV, hVU]; linarith [hcomm, htor_df]

/-- Bundled symmetry of `hessian g cov f x` for a Levi-Civita connection of `g`. -/
theorem hessian_isSymm (hcov : g.IsLeviCivitaConnection cov) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) : (hessian g cov f x).IsSymm := ⟨hessian_comm hcov hf⟩

/-- The Lie derivative of `g` along the gradient of a `C²` function equals twice its Hessian
for the Levi-Civita connection of `g`. -/
theorem lieDerivMetric_grad_eq_two_mul_hessian (hcov : g.IsLeviCivitaConnection cov)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (u v : TangentSpace I x) :
    g.lieDerivMetric cov (grad g f) x u v = 2 * hessian g cov f x u v := by
  rw [g.lieDerivMetric_apply, g.apply_comm x u, ← hessian_apply, ← hessian_apply,
    hessian_comm hcov hf v u]; ring

end Symmetry

end HessianLaplacian

/-! ### 3. Einstein Condition and Conformal Killing / Homothetic Hierarchy -/

section EinsteinAndConformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Definitions

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

section Einstein

variable [FiniteDimensional ℝ E] [ContMDiffCovariantDerivative cov ∞] [T2Space M]

/-- A pseudo-Riemannian manifold `(M, g, cov)` satisfies the **Einstein condition with factor `θ`**
if `Ric_x(u, v) = θ(x) g_x(u, v)` at every point `x` and for all `u, v ∈ T_x M`. -/
def IsEinsteinWith (θ : M → ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = θ x * g x u v

theorem isEinsteinWith_iff (θ : M → ℝ) :
    IsEinsteinWith g cov θ ↔
      ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = θ x * g x u v := Iff.rfl

/-- A pseudo-Riemannian manifold `(M, g, cov)` is **Einstein** if `Ric = θ g` for some scalar
function `θ : M → ℝ`. -/
def IsEinstein : Prop := ∃ θ : M → ℝ, IsEinsteinWith g cov θ

theorem isEinstein_iff : IsEinstein g cov ↔ ∃ θ : M → ℝ, IsEinsteinWith g cov θ := Iff.rfl

/-- A pseudo-Riemannian manifold `(M, g, cov)` is **constant-factor Einstein** if `Ric = c g` for a
global real constant `c`. -/
def IsEinsteinConst : Prop := ∃ c : ℝ, IsEinsteinWith g cov (fun _ ↦ c)

theorem isEinsteinConst_iff :
    IsEinsteinConst g cov ↔ ∃ c : ℝ, IsEinsteinWith g cov (fun _ ↦ c) := Iff.rfl

end Einstein

/-- A smooth vector field `V` is a **conformal Killing field with conformal factor `Φ`** for
`(g, cov)` if `𝓛_V g = 2 Φ g`. -/
structure IsConformalKillingWith (Φ : M → ℝ) (V : Π x : M, TangentSpace I x) : Prop where
  /-- The conformal Killing vector field is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- The Lie derivative of the metric along `V` equals `2 Φ g`. -/
  lieDerivMetric_eq :
    ∀ (x : M) (u v : TangentSpace I x), g.lieDerivMetric cov V x u v = 2 * Φ x * g x u v

theorem isConformalKillingWith_iff (Φ : M → ℝ) (V : Π x : M, TangentSpace I x) :
    IsConformalKillingWith g cov Φ V ↔
      CMDiff ∞ (T% V) ∧
        ∀ (x : M) (u v : TangentSpace I x), g.lieDerivMetric cov V x u v = 2 * Φ x * g x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.lieDerivMetric_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A vector field `V` is a **conformal Killing field** if `𝓛_V g = 2 Φ g` for some factor `Φ`. -/
@[expose] def IsConformalKilling (V : Π x : M, TangentSpace I x) : Prop :=
  ∃ Φ : M → ℝ, IsConformalKillingWith g cov Φ V

theorem isConformalKilling_iff (V : Π x : M, TangentSpace I x) :
    IsConformalKilling g cov V ↔ ∃ Φ : M → ℝ, IsConformalKillingWith g cov Φ V := Iff.rfl

/-- A vector field `V` is **homothetic with constant `c`** if `𝓛_V g = 2 c g`. -/
@[expose] def IsHomotheticWith (c : ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  IsConformalKillingWith g cov (fun _ ↦ c) V

theorem isHomotheticWith_iff (c : ℝ) (V : Π x : M, TangentSpace I x) :
    IsHomotheticWith g cov c V ↔ IsConformalKillingWith g cov (fun _ ↦ c) V := Iff.rfl

/-- A vector field `V` is **homothetic** if it is homothetic for some real constant `c`. -/
@[expose] def IsHomothetic (V : Π x : M, TangentSpace I x) : Prop :=
  ∃ c : ℝ, IsHomotheticWith g cov c V

theorem isHomothetic_iff (V : Π x : M, TangentSpace I x) :
    IsHomothetic g cov V ↔ ∃ c : ℝ, IsHomotheticWith g cov c V := Iff.rfl

/-- A vector field `V` is **proper homothetic** if it is homothetic with a nonzero constant `c`. -/
@[expose] def IsProperHomothetic (V : Π x : M, TangentSpace I x) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ IsHomotheticWith g cov c V

theorem isProperHomothetic_iff (V : Π x : M, TangentSpace I x) :
    IsProperHomothetic g cov V ↔ ∃ c : ℝ, c ≠ 0 ∧ IsHomotheticWith g cov c V := Iff.rfl

/-- A vector field `V` is **proper conformal Killing** (non-homothetic conformal Killing) if it is
conformal Killing and not homothetic. -/
@[expose] def IsProperConformalKilling (V : Π x : M, TangentSpace I x) : Prop :=
  IsConformalKilling g cov V ∧ ¬ IsHomothetic g cov V

theorem isProperConformalKilling_iff (V : Π x : M, TangentSpace I x) :
    IsProperConformalKilling g cov V ↔ IsConformalKilling g cov V ∧ ¬ IsHomothetic g cov V :=
  Iff.rfl

end Definitions

section ConformalFactor

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {Φ Φ₁ Φ₂ : M → ℝ} {c c₁ c₂ : ℝ} {V V₁ V₂ : Π x : M, TangentSpace I x}

/-- Pointwise equal conformal factors yield equivalent `IsConformalKillingWith` witnesses. -/
theorem IsConformalKillingWith.congr (h : IsConformalKillingWith g cov Φ₁ V)
    (hΦ : ∀ x, Φ₁ x = Φ₂ x) : IsConformalKillingWith g cov Φ₂ V :=
  ⟨h.contMDiff, fun x u v ↦ by rw [← hΦ x]; exact h.lieDerivMetric_eq x u v⟩

theorem IsConformalKillingWith.isConformalKilling (h : IsConformalKillingWith g cov Φ V) :
    IsConformalKilling g cov V := ⟨Φ, h⟩

theorem IsHomotheticWith.isConformalKillingWith (h : IsHomotheticWith g cov c V) :
    IsConformalKillingWith g cov (fun _ ↦ c) V := h

theorem IsHomotheticWith.isHomothetic (h : IsHomotheticWith g cov c V) :
    IsHomothetic g cov V := ⟨c, h⟩

theorem IsHomothetic.isConformalKilling (h : IsHomothetic g cov V) :
    IsConformalKilling g cov V :=
  let ⟨_, hc⟩ := h
  hc.isConformalKillingWith.isConformalKilling

variable (g cov) in
@[simp, grind =] theorem isConformalKillingWith_zero_iff (V : Π x : M, TangentSpace I x) :
    IsConformalKillingWith g cov 0 V ↔ CMDiff ∞ (T% V) ∧ g.IsKillingField cov V := by
  rw [isConformalKillingWith_iff, g.isKillingField_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x u v ↦ ?_⟩
  · ext u v; simpa using h x u v
  · simp [h x]

variable (g cov) in
@[simp, grind =] theorem isHomotheticWith_zero_iff (V : Π x : M, TangentSpace I x) :
    IsHomotheticWith g cov 0 V ↔ CMDiff ∞ (T% V) ∧ g.IsKillingField cov V := by
  rw [isHomotheticWith_iff, show (fun _ : M ↦ (0 : ℝ)) = 0 from rfl]
  exact isConformalKillingWith_zero_iff g cov V

variable (g cov) in
theorem isConformalKillingWith_zero :
    IsConformalKillingWith g cov 0 (0 : Π x : M, TangentSpace I x) :=
  (isConformalKillingWith_zero_iff g cov 0).2
    ⟨Bundle.contMDiff_zeroSection ℝ (TangentSpace I), g.isKillingField_zero cov⟩

variable (g cov) in
theorem isHomotheticWith_zero :
    IsHomotheticWith g cov 0 (0 : Π x : M, TangentSpace I x) :=
  (isHomotheticWith_iff g cov 0 0).2 (isConformalKillingWith_zero g cov)

private theorem lieDerivMetric_add_of_mdiff {x : M} (hV₁ : MDiffAt (T% V₁) x)
    (hV₂ : MDiffAt (T% V₂) x) (u v : TangentSpace I x) :
    g.lieDerivMetric cov (V₁ + V₂) x u v =
      g.lieDerivMetric cov V₁ x u v + g.lieDerivMetric cov V₂ x u v := by
  simp only [ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    cov.isCovariantDerivativeOnUniv.add hV₁ hV₂, _root_.add_apply, map_add]
  ring

private theorem lieDerivMetric_const_smul_of_mdiff (r : ℝ) {x : M} (hV : MDiffAt (T% V) x)
    (u v : TangentSpace I x) :
    g.lieDerivMetric cov (r • V) x u v = r * g.lieDerivMetric cov V x u v := by
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz (g := fun _ : M ↦ r) hV
    mdifferentiableAt_const (Set.mem_univ x)
  have hr : (fun _ : M ↦ r) • V = r • V := rfl
  rw [hr, mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hleib
  simp only [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hleib, _root_.smul_apply,
    map_smul, smul_eq_mul]
  ring

theorem IsConformalKillingWith.const_smul (h : IsConformalKillingWith g cov Φ V) (r : ℝ) :
    IsConformalKillingWith g cov (r • Φ) (r • V) where
  contMDiff := (contMDiff_const (c := r)).smul_section h.contMDiff
  lieDerivMetric_eq x u v := by
    rw [lieDerivMetric_const_smul_of_mdiff r ((h.contMDiff x).mdifferentiableAt (by simp)) u v,
      h.lieDerivMetric_eq x u v, Pi.smul_apply, smul_eq_mul]
    ring

theorem IsConformalKillingWith.neg (h : IsConformalKillingWith g cov Φ V) :
    IsConformalKillingWith g cov (-Φ) (-V) := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℝ)

theorem IsConformalKillingWith.add (h₁ : IsConformalKillingWith g cov Φ₁ V₁)
    (h₂ : IsConformalKillingWith g cov Φ₂ V₂) :
    IsConformalKillingWith g cov (Φ₁ + Φ₂) (V₁ + V₂) where
  contMDiff := h₁.contMDiff.add_section h₂.contMDiff
  lieDerivMetric_eq x u v := by
    rw [lieDerivMetric_add_of_mdiff ((h₁.contMDiff x).mdifferentiableAt (by simp))
        ((h₂.contMDiff x).mdifferentiableAt (by simp)) u v,
      h₁.lieDerivMetric_eq x u v, h₂.lieDerivMetric_eq x u v, Pi.add_apply]
    ring

theorem IsConformalKillingWith.sub (h₁ : IsConformalKillingWith g cov Φ₁ V₁)
    (h₂ : IsConformalKillingWith g cov Φ₂ V₂) :
    IsConformalKillingWith g cov (Φ₁ - Φ₂) (V₁ - V₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsHomotheticWith.const_smul (h : IsHomotheticWith g cov c V) (r : ℝ) :
    IsHomotheticWith g cov (r * c) (r • V) :=
  (isHomotheticWith_iff g cov _ _).2 (h.isConformalKillingWith.const_smul r)

theorem IsHomotheticWith.neg (h : IsHomotheticWith g cov c V) :
    IsHomotheticWith g cov (-c) (-V) := by
  simpa using h.const_smul (-1 : ℝ)

theorem IsHomotheticWith.add (h₁ : IsHomotheticWith g cov c₁ V₁)
    (h₂ : IsHomotheticWith g cov c₂ V₂) : IsHomotheticWith g cov (c₁ + c₂) (V₁ + V₂) :=
  (isHomotheticWith_iff g cov _ _).2 (h₁.isConformalKillingWith.add h₂.isConformalKillingWith)

theorem IsHomotheticWith.sub (h₁ : IsHomotheticWith g cov c₁ V₁)
    (h₂ : IsHomotheticWith g cov c₂ V₂) : IsHomotheticWith g cov (c₁ - c₂) (V₁ - V₂) :=
  (isHomotheticWith_iff g cov _ _).2 (h₁.isConformalKillingWith.sub h₂.isConformalKillingWith)

variable [FiniteDimensional ℝ E]

private theorem contMDiff_divVec (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (divVec cov V) := by
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov V y)) Set.univ :=
    ContMDiffCovariantDerivative.contMDiff.contMDiff (by simpa using hV.contMDiffOn)
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y ↦ (eh ⟨y, cov V y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact hA.mono (by simp)
  have ht : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ TauCeti.traceCLM ℝ E ((eh ⟨y, cov V y⟩).2)) e.baseSet :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  have hEq (y : M) (hy : y ∈ e.baseSet) :
      TauCeti.traceCLM ℝ E ((eh ⟨y, cov V y⟩).2) = divVec cov V y := by
    let L := e.continuousLinearEquivAt ℝ y hy
    have hconj : (eh ⟨y, cov V y⟩).2 =
        L.toContinuousLinearMap.comp ((cov V y).comp L.symm.toContinuousLinearMap) := by
      ext v
      simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy]
    rw [hconj, TauCeti.traceCLM_apply, divVec_def]
    have hcomp :
        (L.toContinuousLinearMap.comp ((cov V y).comp L.symm.toContinuousLinearMap)).toLinearMap =
          L.toLinearEquiv.conj (cov V y).toLinearMap := by ext v; rfl
    rw [hcomp, LinearMap.trace_conj']
  refine (ht.congr fun y hy ↦ (hEq y hy).symm).contMDiffAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))

/-- In positive dimension `n = dim M > 0`, the conformal factor of a conformal Killing field equals
`(div V) / n`. -/
theorem IsConformalKillingWith.conformalFactor_eq_div (hV : IsConformalKillingWith g cov Φ V)
    (hdim : 0 < Module.finrank ℝ E) (x : M) :
    Φ x = divVec cov V x / (Module.finrank ℝ E : ℝ) := by
  have hL : g.lieDerivMetric cov V x = (2 * Φ x) • (g x).toBilinForm := by
    ext u v
    simpa only [LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply] using hV.lieDerivMetric_eq x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hL
  rw [g.metricTrace_lieDerivMetric cov V x, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace] at htr
  have hne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hdim.ne'
  field_simp [hne]; linarith

/-- In positive dimension, the conformal factor of a conformal Killing field is unique. -/
theorem IsConformalKillingWith.conformalFactor_unique {Φ₁ Φ₂ : M → ℝ}
    (h₁ : IsConformalKillingWith g cov Φ₁ V) (h₂ : IsConformalKillingWith g cov Φ₂ V)
    (hdim : 0 < Module.finrank ℝ E) : Φ₁ = Φ₂ :=
  funext fun x ↦ (h₁.conformalFactor_eq_div hdim x).trans (h₂.conformalFactor_eq_div hdim x).symm

/-- In positive dimension and for a smooth connection `cov`, the conformal factor of any conformal
Killing field is smooth. -/
theorem IsConformalKillingWith.contMDiff_conformalFactor [ContMDiffCovariantDerivative cov ∞]
    (hV : IsConformalKillingWith g cov Φ V) (hdim : 0 < Module.finrank ℝ E) :
    ContMDiff I 𝓘(ℝ) ∞ Φ := by
  have hEq : Φ = fun x ↦ divVec cov V x / (Module.finrank ℝ E : ℝ) :=
    funext (hV.conformalFactor_eq_div hdim)
  rw [hEq]; exact (contMDiff_divVec cov hV.contMDiff).div_const _

/-- In positive dimension, a conformal Killing field with factor `Φ` is homothetic iff `Φ` is
globally constant. -/
theorem IsConformalKillingWith.isHomothetic_iff (hV : IsConformalKillingWith g cov Φ V)
    (hdim : 0 < Module.finrank ℝ E) : IsHomothetic g cov V ↔ ∃ c : ℝ, ∀ x, Φ x = c :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ congrFun (hV.conformalFactor_unique hc hdim) x⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, hV.congr hc⟩⟩

/-- In positive dimension, a conformal Killing field with factor `Φ` is proper conformal Killing
iff `Φ` is non-constant. -/
theorem IsConformalKillingWith.isProperConformalKilling_iff (hV : IsConformalKillingWith g cov Φ V)
    (hdim : 0 < Module.finrank ℝ E) :
    IsProperConformalKilling g cov V ↔ ¬ ∃ c : ℝ, ∀ x, Φ x = c := by
  rw [PseudoRiemannian.isProperConformalKilling_iff, hV.isHomothetic_iff hdim]
  exact and_iff_right ⟨Φ, hV⟩

end ConformalFactor

end EinsteinAndConformal

/-! ### 4. Skew-Self-Adjoint Endomorphism, Closedness Cycle, and Norm Identity -/

section SkewEndo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section SkewBase

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The **skew-self-adjoint covariant-derivative endomorphism** `F_V = skewEndo g cov V` associated
to a vector field `V`, uniquely characterized in finite dimension by
`g_x(u, F_V v) = (1/2) (g_x(∇_u V, v) - g_x(∇_v V, u))` (equivalently `2 g(u, F_V v) = d(V♭)(u, v)`
for the Levi-Civita connection). -/
def skewEndo (V : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) •
    ((g x).inverse.comp ((ContinuousLinearMap.precomp ℝ (cov V x)).comp (g x)) - cov V x)

theorem skewEndo_def (V : Π x : M, TangentSpace I x) (x : M) :
    skewEndo g cov V x =
      (1 / 2 : ℝ) •
        ((g x).inverse.comp ((ContinuousLinearMap.precomp ℝ (cov V x)).comp (g x)) - cov V x) := by
  rfl

@[simp] theorem skewEndo_zero (x : M) : skewEndo g cov (0 : Π y : M, TangentSpace I y) x = 0 := by
  rw [skewEndo_def, cov.zero]; ext v; simp

end SkewBase

section SkewFiniteDim

variable [FiniteDimensional ℝ E]

section SkewDefs

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

@[simp, grind =] theorem apply_apply_skewEndo (V : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    g x u (skewEndo g cov V x v) = (1 / 2 : ℝ) * (g x (cov V x u) v - g x (cov V x v) u) := by
  rw [skewEndo_def]
  simp only [smul_apply, sub_apply, map_smul, map_sub, smul_eq_mul,
    ContinuousLinearMap.comp_apply, g.inverse_apply, g.apply_apply_sharp,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.precomp_apply]
  rw [g.apply_comm x v (cov V x u), g.apply_comm x u (cov V x v)]

/-- `skewEndo g cov V x` is `g`-skew-self-adjoint. -/
theorem apply_skewEndo_apply (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    g x (skewEndo g cov V x u) v = -g x u (skewEndo g cov V x v) := by
  rw [g.apply_comm x (skewEndo g cov V x u) v, apply_apply_skewEndo, apply_apply_skewEndo]; ring

@[simp] theorem apply_skewEndo_self (V : Π x : M, TangentSpace I x) (x : M)
    (u : TangentSpace I x) : g x (skewEndo g cov V x u) u = 0 := by
  have h := apply_skewEndo_apply g cov V x u u
  rw [g.apply_comm x u (skewEndo g cov V x u)] at h; linarith

/-- For a smooth connection `cov` and smooth vector field `V`, `skewEndo g cov V` is a smooth
section of the endomorphism bundle `End(TM)`. -/
theorem contMDiff_skewEndo [ContMDiffCovariantDerivative cov ∞]
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (skewEndo g cov V x)) := by
  let _ (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
    (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  have hcovV : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (cov V x)) :=
    contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff
      (by simpa using hV.contMDiffOn))
  have hB := g.contMDiff.clm_bundle_comp hcovV
  have hadj := g.isStrong.contMDiff_inverse.clm_bundle_comp hB.clm_bundle_flip
  have hflip_eq (x : M) :
      ((g x).comp (cov V x)).flip = (ContinuousLinearMap.precomp ℝ (cov V x)).comp (g x) := by
    ext v u; simp [ContinuousLinearMap.precomp_apply, g.apply_comm x v]
  refine ((hadj.sub_section hcovV).const_smul_section (a := (1 / 2 : ℝ))).congr fun x ↦ ?_
  refine congrArg (TotalSpace.mk' (E →L[ℝ] E) x) ?_
  simp only [Pi.smul_apply, Pi.sub_apply, skewEndo_def, ← hflip_eq x]

/-- The **divergence covector of `skewEndo g cov V`**, sending `y ∈ T_x M` to
`tr(w ↦ (∇_w F_V) y)`. -/
def divSkewEndo (V : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ (TangentSpace I x)).comp
    (cov.hom cov (skewEndo g cov V) x).toLinearMap₁₂.flip

theorem divSkewEndo_def (V : Π x : M, TangentSpace I x) (x : M) (y : TangentSpace I x) :
    divSkewEndo g cov V x y =
      LinearMap.trace ℝ (TangentSpace I x)
        ((cov.hom cov (skewEndo g cov V) x).toLinearMap₁₂.flip y) := by rfl

/-- Basis-free metric-trace representation of `divSkewEndo`. -/
theorem divSkewEndo_eq_metricTrace (V : Π x : M, TangentSpace I x) (x : M) (y : TangentSpace I x) :
    divSkewEndo g cov V x y =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        ((g x).toBilinForm.compRight
          ((cov.hom cov (skewEndo g cov V) x).toLinearMap₁₂.flip y)) := by
  rw [divSkewEndo_def, LinearMap.BilinForm.metricTrace_compRight (g.symm x)]

/-- Dual-basis formula for `divSkewEndo`: `(div F_V)(y) = ∑ i, g_x(d_i, (∇_{b_i} F_V) y)`. -/
theorem divSkewEndo_eq_sum_dualBasis (V : Π x : M, TangentSpace I x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (y : TangentSpace I x) :
    divSkewEndo g cov V x y =
      ∑ i, g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
        (cov.hom cov (skewEndo g cov V) x (b i) y) := by
  rw [divSkewEndo_eq_metricTrace,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl

/-- Pseudo-orthonormal basis formula for `divSkewEndo`:
`(div F_V)(y) = ∑ i, ε_i g_x(b_i, (∇_{b_i} F_V) y)`. -/
theorem divSkewEndo_eq_sum_pseudoOrthonormal (V : Π x : M, TangentSpace I x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (y : TangentSpace I x) :
    divSkewEndo g cov V x y =
      ∑ i, ε i * g x (b i) (cov.hom cov (skewEndo g cov V) x (b i) y) := by
  rw [divSkewEndo_eq_metricTrace,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]; rfl

end SkewDefs

section SkewIdentities

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- For a smooth metric-compatible connection `cov` and smooth `V`, the covariant derivative
`∇_w F_V` is again `g`-skew-self-adjoint. -/
theorem apply_hom_skewEndo_comm [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (w u v : TangentSpace I x) :
    g x (cov.hom cov (skewEndo g cov V) x w u) v =
      -g x u (cov.hom cov (skewEndo g cov V) x w v) := by
  let F := skewEndo g cov V
  have hF : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (F y)) x :=
    (contMDiff_skewEndo g cov hV).mdifferentiable (by simp) x
  let U := FiberBundle.extend E u; let W := FiberBundle.extend E v
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I E u
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E v
  have hskew : (fun y ↦ g y (F y (U y)) (W y)) = fun y ↦ -(g y (U y) (F y (W y))) :=
    funext fun y ↦ apply_skewEndo_apply g cov V y (U y) (W y)
  have hd := congrArg (fun φ : M → ℝ ↦ mvfderiv I φ x w) hskew
  rw [mvfderiv_fun_neg, neg_apply, hcov.mvfderiv_eq (hF.clm_bundle_apply hU) hW w,
    hcov.mvfderiv_eq hU (hF.clm_bundle_apply hW) w] at hd
  have hhomU_g := congrArg (fun z ↦ g x z v) (cov.hom_apply cov hF hU w)
  have hhomW_g := congrArg (fun z ↦ g x u z) (cov.hom_apply cov hF hW w)
  simp only [U, W, FiberBundle.extend_apply_self, map_sub, sub_apply] at hd hhomU_g hhomW_g
  have h1 := apply_skewEndo_apply g cov V x (cov U x w) v
  have h2 := apply_skewEndo_apply g cov V x u (cov W x w)
  change g x (cov.hom cov F x w u) v = -g x u (cov.hom cov F x w v); linarith

private theorem two_mul_apply_skewEndo_eq_exterior (hcov : g.IsLeviCivitaConnection cov)
    {V X Y : Π y : M, TangentSpace I y} {y : M}
    (hV : MDiffAt (T% V) y) (hX : MDiffAt (T% X) y) (hY : MDiffAt (T% Y) y) :
    2 * g y (X y) (skewEndo g cov V y (Y y)) =
      mvfderiv I (fun z ↦ g z (V z) (Y z)) y (X y) -
        mvfderiv I (fun z ↦ g z (V z) (X z)) y (Y y) -
        g y (V y) (mlieBracket I X Y y) := by
  have hmX := hcov.isMetricCompatible.mvfderiv_eq hV hY (X y)
  have hmY := hcov.isMetricCompatible.mvfderiv_eq hV hX (Y y)
  have htor_g := congrArg (fun z ↦ g y (V y) z) ((torsion_eq_zero_iff cov).1 hcov.torsion hX hY)
  simp only [map_sub] at htor_g
  rw [apply_apply_skewEndo]; linarith

private theorem mvfderiv_apply_skewEndo [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) {V X Y : Π y : M, TangentSpace I y} {x : M}
    (hV : CMDiff ∞ (T% V)) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (z : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (X y) (skewEndo g cov V y (Y y))) x z =
      g x (X x) (cov.hom cov (skewEndo g cov V) x z (Y x)) +
        g x (cov X x z) (skewEndo g cov V x (Y x)) -
        g x (cov Y x z) (skewEndo g cov V x (X x)) := by
  let F := skewEndo g cov V
  have hF : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y' : M ↦ TangentSpace I y' →L[ℝ] TangentSpace I y') y (F y)) x :=
    (contMDiff_skewEndo g cov hV).mdifferentiable (by simp) x
  have hm := hcov.mvfderiv_eq hX (hF.clm_bundle_apply hY) z
  have hhom := congrArg (fun q ↦ g x (X x) q) (cov.hom_apply cov hF hY z)
  simp only [map_sub] at hhom
  have hskew := apply_skewEndo_apply g cov V x (X x) (cov Y x z)
  have hcomm := g.apply_comm x (skewEndo g cov V x (X x)) (cov Y x z)
  change mvfderiv I (fun y ↦ g y (X y) (F y (Y y))) x z =
    g x (X x) (cov.hom cov F x z (Y x)) + g x (cov X x z) (F x (Y x)) -
      g x (cov Y x z) (F x (X x))
  linarith

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_apply_metric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (x : M) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (A y) (B y)) x := by
  simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hA x) (hB x))).2

private theorem mvfderiv_two_mul_apply_skewEndo (hcov : g.IsLeviCivitaConnection cov)
    {V X Y : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) {x : M} (z : TangentSpace I x) :
    2 * mvfderiv I (fun y ↦ g y (X y) (skewEndo g cov V y (Y y))) x z =
      mvfderiv I (fun y ↦ mvfderiv I (fun p ↦ g p (V p) (Y p)) y (X y)) x z -
        mvfderiv I (fun y ↦ mvfderiv I (fun p ↦ g p (V p) (X p)) y (Y y)) x z -
        mvfderiv I (fun y ↦ g y (V y) (mlieBracket I X Y y)) x z := by
  have heq : ((2 : ℝ) • fun y ↦ g y (X y) (skewEndo g cov V y (Y y))) =
      ((fun y ↦ mvfderiv I (fun p ↦ g p (V p) (Y p)) y (X y)) -
        (fun y ↦ mvfderiv I (fun p ↦ g p (V p) (X p)) y (Y y))) -
        (fun y ↦ g y (V y) (mlieBracket I X Y y)) :=
    funext fun y ↦ two_mul_apply_skewEndo_eq_exterior hcov
      (hV.mdifferentiable (by simp) y) (hX.mdifferentiable (by simp) y)
      (hY.mdifferentiable (by simp) y)
  have hd1 := ((contMDiffAt_apply_metric g hV hY x).mvfderiv (hX x) (by simp)).mdifferentiableAt
    (by simp)
  have hd2 := ((contMDiffAt_apply_metric g hV hX x).mvfderiv (hY x) (by simp)).mdifferentiableAt
    (by simp)
  have hd3 := (contMDiffAt_apply_metric g hV (VectorField.contMDiff_mlieBracket hX hY)
    x).mdifferentiableAt (by simp)
  have hlhs := congrArg (fun φ : M → ℝ ↦ mvfderiv I φ x z) heq
  rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    mvfderiv_sub (hd1.sub hd2) hd3, sub_apply, mvfderiv_sub hd1 hd2, sub_apply] at hlhs
  exact hlhs

/-- **Closedness cyclic identity** for the covariant derivative of `skewEndo`: for the Levi-Civita
connection of `g` and a smooth vector field `V`, the exterior derivative of the closed 2-form
`2 g(·, F_V ·) = d(V♭)` vanishes, yielding
`g(u, (∇_w F_V) v) + g(v, (∇_u F_V) w) + g(w, (∇_v F_V) u) = 0`. -/
theorem skewEndo_cyclic_sum_eq_zero [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    (hcov : g.IsLeviCivitaConnection cov) {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (u v w : TangentSpace I x) :
    g x u (cov.hom cov (skewEndo g cov V) x w v) +
      g x v (cov.hom cov (skewEndo g cov V) x u w) +
      g x w (cov.hom cov (skewEndo g cov V) x v u) = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hXd := hX.mdifferentiable (by simp) x; have hYd := hY.mdifferentiable (by simp) x
  have hZd := hZ.mdifferentiable (by simp) x; have hVd := hV.mdifferentiable (by simp) x
  have hXYd := (VectorField.contMDiff_mlieBracket hX hY).mdifferentiable (by simp) x
  have hYZd := (VectorField.contMDiff_mlieBracket hY hZ).mdifferentiable (by simp) x
  have hZXd := (VectorField.contMDiff_mlieBracket hZ hX).mdifferentiable (by simp) x
  have hdXY := mvfderiv_apply_skewEndo hcov.isMetricCompatible hV hXd hYd (Z x)
  have hdYZ := mvfderiv_apply_skewEndo hcov.isMetricCompatible hV hYd hZd (X x)
  have hdZX := mvfderiv_apply_skewEndo hcov.isMetricCompatible hV hZd hXd (Y x)
  have htorXY := congrArg (fun q ↦ g x q (skewEndo g cov V x (Z x)))
    ((torsion_eq_zero_iff cov).1 hcov.torsion hXd hYd)
  have htorYZ := congrArg (fun q ↦ g x q (skewEndo g cov V x (X x)))
    ((torsion_eq_zero_iff cov).1 hcov.torsion hYd hZd)
  have htorZX := congrArg (fun q ↦ g x q (skewEndo g cov V x (Y x)))
    ((torsion_eq_zero_iff cov).1 hcov.torsion hZd hXd)
  simp only [map_sub, sub_apply] at htorXY htorYZ htorZX
  have heXY := mvfderiv_two_mul_apply_skewEndo hcov hV hX hY (Z x)
  have heYZ := mvfderiv_two_mul_apply_skewEndo hcov hV hY hZ (X x)
  have heZX := mvfderiv_two_mul_apply_skewEndo hcov hV hZ hX (Y x)
  have hbXY := two_mul_apply_skewEndo_eq_exterior hcov hVd hXYd hZd
  have hbYZ := two_mul_apply_skewEndo_eq_exterior hcov hVd hYZd hXd
  have hbZX := two_mul_apply_skewEndo_eq_exterior hcov hVd hZXd hYd
  have hcZ := mvfderiv_mlieBracket (contMDiffAt_apply_metric g hV hZ x) (by simp) hXd hYd
  have hcX := mvfderiv_mlieBracket (contMDiffAt_apply_metric g hV hX x) (by simp) hYd hZd
  have hcY := mvfderiv_mlieBracket (contMDiffAt_apply_metric g hV hY x) (by simp) hZd hXd
  have hjac := congrArg (fun q ↦ g x (V x) q) <|
    VectorField.jacobi_identity_mlieBracket_apply
      ((hX x).of_le (by simp)) ((hY x).of_le (by simp)) ((hZ x).of_le (by simp))
  simp only [map_add, map_zero] at hjac
  have hs1 : mlieBracket I (mlieBracket I X Y) Z x = -mlieBracket I Z (mlieBracket I X Y) x :=
    mlieBracket_swap_apply ..
  have hs2 : mlieBracket I (mlieBracket I Y Z) X x = -mlieBracket I X (mlieBracket I Y Z) x :=
    mlieBracket_swap_apply ..
  have hs3 : mlieBracket I (mlieBracket I Z X) Y x = -mlieBracket I Y (mlieBracket I Z X) x :=
    mlieBracket_swap_apply ..
  rw [hs1, map_neg] at hbXY; rw [hs2, map_neg] at hbYZ; rw [hs3, map_neg] at hbZX
  linarith

/-- **Pointwise squared-norm identity** relating the differential of `g(V, V)`, the skew
endomorphism `F_V`, and the metric Lie derivative `𝓛_V g`:
`u(g(V, V)) + 2 g(F_V u, V) - (𝓛_V g)(u, V) = 0`. -/
theorem mvfderiv_self_add_two_apply_skewEndo_sub_lieDerivMetric
    (hcov : g.IsMetricCompatible cov) {V : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (V y) (V y)) x u +
      2 * g x (skewEndo g cov V x u) (V x) -
      g.lieDerivMetric cov V x u (V x) = 0 := by
  rw [hcov.mvfderiv_eq hV hV u, apply_skewEndo_apply, apply_apply_skewEndo,
    g.lieDerivMetric_apply, g.apply_comm x (V x) (cov V x u),
    g.apply_comm x u (cov V x (V x))]
  ring

end SkewIdentities

end SkewFiniteDim

end SkewEndo

end PseudoRiemannian

end
