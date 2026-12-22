module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Shared Vector-Calculus, Dipole, and Exterior Stress-Energy Foundations

This module provides the shared differential-calculus, dipole-derivative, and exterior
stress-energy Liouville foundations used across the Stokes and Oseen exterior-flow chapter
(`PaperLib/Analysis/StokesOseenExterior/`).

## Main declarations

* `TauCeti.PDE.pointwiseDiv_gradient`: unconditional identity $\mathrm{div}(\nabla \varphi) =
  \Delta \varphi$ on a finite-dimensional real inner product space.
* `TauCeti.PDE.pointwiseDiv_smul`: product rule
  $\mathrm{div}(\varphi u) = \langle \nabla \varphi, u \rangle + \varphi\,\mathrm{div}\,u$.
* `TauCeti.PDE.continuousOn_pointwiseDiv`: continuity of $\mathrm{div}\,W$ on an open set for a
  $C^1$ vector field $W$.
* `TauCeti.PDE.integral_pointwiseDiv_eq_zero_of_hasCompactSupport`: vanishing of the integral of
  $\mathrm{div}\,Z$ against an additive Haar measure for a compactly supported $C^1$ vector field.
* `TauCeti.PDE.inner_fderiv_gradient_eq`: unconditional identification
  $\langle D(\nabla S)(x)(u), v \rangle = D^2 S(x)(u, v)$.
* `TauCeti.PDE.laplacian_fderiv_apply_eq`, `TauCeti.PDE.laplacian_gradient_of_contDiffAt`:
  commutation of the Laplacian with directional derivatives and gradients for $C^3$ maps.
* `TauCeti.PDE.hasFDerivAt_dipole`, `TauCeti.PDE.hasGradientAt_dipole`: Fréchet derivative and
  gradient of radial-dipole potentials $y \mapsto c \|y\|^p \langle y, v \rangle$ away from $0$.
* `TauCeti.PDE.isClosed_annulus`, `TauCeti.PDE.isCompact_annulus`,
  `TauCeti.PDE.uniqueDiffOn_Ici_norm`: topological and differentiability regularity of closed
  annuli and exterior complements of open balls.
* `TauCeti.PDE.adjoint_fderiv_apply_self`, `TauCeti.PDE.pointwiseDiv_stress_energy`,
  `TauCeti.PDE.contDiffOn_stress_energy`, `TauCeti.PDE.abs_inner_stress_energy_le`:
  pointwise identity, divergence dissipation formula, $C^1$ regularity, and unit-normal bound for
  the Stokes stress-energy flux field $W(x) = \nu (D u(x))^* u(x) - p(x) u(x)$.
* `TauCeti.PDE.exterior_stokes_liouville_of_annulus_flux`: dimension-independent exterior Stokes
  Liouville theorem driven by an abstract annulus-flux divergence identity.

## Source correspondence

* — coordinate-free differential calculus conventions
  (`pointwiseDiv_gradient`, `pointwiseDiv_smul`, `continuousOn_pointwiseDiv`,
  `integral_pointwiseDiv_eq_zero_of_hasCompactSupport`, `inner_fderiv_gradient_eq`,
  `laplacian_fderiv_apply_eq`, `laplacian_gradient_of_contDiffAt`).
* — radial-dipole derivative and gradient formulas
  (`hasFDerivAt_dipole`, `hasGradientAt_dipole`).
* — exterior annulus regularity, Stokes
  stress-energy dissipation identity, and abstract flux-driven exterior Stokes Liouville theorem
  (`isClosed_annulus`, `isCompact_annulus`, `uniqueDiffOn_Ici_norm`, `adjoint_fderiv_apply_self`,
  `pointwiseDiv_stress_energy`, `contDiffOn_stress_energy`, `abs_inner_stress_energy_le`,
  `exterior_stokes_liouville_of_annulus_flux`).

## References

* Long Li, Bruno Deremble, Noé Lahaye, Etienne Mémin, *Stochastic data-driven parameterization
  of unresolved mesoscale eddies*, arXiv:2207.12281 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Pointwise divergence and Laplacian calculus -/

section VectorCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Unconditional Hessian identification.** On a complete real inner product space $E$, the
inner product $\langle D(\nabla S)(x)(u), v \rangle$ coincides with $D^2 S(x)(u, v)$ for every
scalar function $S : E \to \mathbb{R}$ and all $x, u, v \in E$, without differentiability
hypotheses. -/
theorem inner_fderiv_gradient_eq [CompleteSpace E] (S : E → ℝ) (x u v : E) :
    ⟪fderiv ℝ (∇ S) x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ S) x u v := by
  have hgrad : ∇ S = (toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ S := by
    funext y
    simp only [gradient, Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hgrad, ContinuousLinearEquiv.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, toDual_symm_apply]

variable [FiniteDimensional ℝ E]

/-- **Divergence of a gradient equals the Laplacian.** On a finite-dimensional real inner product
space $E$, $\mathrm{div}(\nabla \varphi)(x) = \Delta \varphi(x)$ holds unconditionally for every
$\varphi : E \to \mathbb{R}$ and $x \in E$. -/
theorem pointwiseDiv_gradient (φ : E → ℝ) (x : E) :
    pointwiseDiv (∇ φ) x = Δ φ x := by
  rw [pointwiseDiv_apply, TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

/-- **Product rule for pointwise divergence.** At a point $x$ where $\varphi : E \to \mathbb{R}$
and $u : E \to E$ are differentiable,
$\mathrm{div}(\varphi u)(x) = \langle \nabla \varphi(x), u(x) \rangle +
\varphi(x)\,\mathrm{div}\,u(x)$. -/
theorem pointwiseDiv_smul {φ : E → ℝ} {u : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    pointwiseDiv (fun y ↦ φ y • u y) x = ⟪∇ φ x, u x⟫_ℝ + φ x * pointwiseDiv u x := by
  rw [pointwiseDiv_apply, pointwiseDiv_apply, TauCeti.trace_fderiv_smul hφ hu,
    inner_gradient_left, add_comm]

/-- The pointwise divergence of a $C^1$ vector field on an open subset $\Omega \subseteq E$ is
continuous on $\Omega$. -/
theorem continuousOn_pointwiseDiv {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E}
    (hW : ContDiffOn ℝ 1 W Ω) : ContinuousOn (pointwiseDiv W) Ω := by
  have heq : pointwiseDiv W = TauCeti.traceCLM ℝ E ∘ fderiv ℝ W :=
    funext fun x ↦ by simp [pointwiseDiv_apply]
  rw [heq]
  exact (TauCeti.traceCLM ℝ E).continuous.comp_continuousOn
    (hW.continuousOn_fderiv_of_isOpen hΩ le_rfl)

/-- **Whole-space divergence theorem for compactly supported $C^1$ fields.** For any additive Haar
measure $\mu$ on a finite-dimensional real inner product space $E$ and any compactly supported
$C^1$ vector field $Z : E \to E$, $\int_E \mathrm{div}\,Z \, d\mu = 0$. -/
theorem integral_pointwiseDiv_eq_zero_of_hasCompactSupport [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hZcs : HasCompactSupport Z) :
    (∫ x, pointwiseDiv Z x ∂μ) = 0 := by
  have hint : Integrable (fderiv ℝ Z) μ :=
    (hZ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hZcs.fderiv (𝕜 := ℝ))
  have hcomm := (TauCeti.traceCLM ℝ E).integral_comp_comm hint
  simpa [pointwiseDiv_apply, TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hZ hZcs] using
    hcomm

/-- **Commutation of the Laplacian with a directional derivative.** For any $F$-valued map $g$
that is $C^3$ at $x \in E$ and any direction $v \in E$,
$\Delta(y \mapsto D g(y)(v))(x) = D(\Delta g)(x)(v)$. -/
theorem laplacian_fderiv_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} (hg : ContDiffAt ℝ 3 g x) (v : E) :
    Δ (fun y ↦ fderiv ℝ g y v) x = fderiv ℝ (Δ g) x v := by
  have hg2 : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (m := 2) (by norm_num)
  have hcomp := hg2.laplacian_CLM_comp_left (l := ContinuousLinearMap.apply ℝ F v)
  simpa [Function.comp_def, hg.laplacian_fderiv] using hcomp

/-- **Commutation of the Laplacian with the gradient.** For any scalar function $\varphi$ that is
$C^3$ at $x \in E$, $\Delta(\nabla \varphi)(x) = \nabla(\Delta \varphi)(x)$. -/
theorem laplacian_gradient_of_contDiffAt {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x) :
    Δ (∇ φ) x = ∇ (Δ φ) x := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_gradient_right]
  have hgrad_cd2 : ContDiffAt ℝ 2 (∇ φ) x := hφ.gradient_right (by norm_num)
  have hcomp := (hgrad_cd2.laplacian_CLM_comp_left (l := innerSL ℝ v)).symm
  simp only [Function.comp_def, innerSL_apply_apply] at hcomp
  have hfun : (fun y ↦ ⟪v, ∇ φ y⟫_ℝ) = fun y ↦ fderiv ℝ φ y v :=
    funext fun y ↦ by rw [real_inner_comm, inner_gradient_left]
  rw [hcomp, hfun]
  exact laplacian_fderiv_apply_eq hφ v

end VectorCalculus

/-! ### Dipole derivative and gradient formulas -/

section DipoleCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fréchet derivative of a radial dipole potential.** Away from the origin ($x \ne 0$), the
potential $y \mapsto \|y\|^p \langle y, v \rangle$ has Fréchet derivative
$(p \|x\|^{p - 2} \langle x, v \rangle)\,\langle x, \cdot \rangle +
\|x\|^p\,\langle v, \cdot \rangle$. -/
theorem hasFDerivAt_dipole (p : ℝ) (v : E) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p * ⟪y, v⟫_ℝ)
      ((p * ‖x‖ ^ (p - 2) * ⟪x, v⟫_ℝ) • innerSL ℝ x + ‖x‖ ^ p • innerSL ℝ v) x := by
  have hlin : HasFDerivAt (fun y : E ↦ ⟪y, v⟫_ℝ) (innerSL ℝ v) x := by
    have hfun : (fun y : E ↦ ⟪y, v⟫_ℝ) = fun y ↦ ⟪v, y⟫_ℝ := funext fun y ↦ real_inner_comm v y
    rw [hfun]
    exact (innerSL ℝ v).hasFDerivAt
  refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne p hx).mul hlin).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **Gradient of a scaled radial dipole potential.** On a complete real inner product space $E$
and away from the origin ($x \ne 0$), the potential $y \mapsto c \|y\|^p \langle y, v \rangle$ has
gradient $c (\|x\|^p v + (p \|x\|^{p - 2} \langle x, v \rangle) x)$. -/
theorem hasGradientAt_dipole [CompleteSpace E] (p c : ℝ) (v : E) {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ c * (‖y‖ ^ p * ⟪y, v⟫_ℝ))
      (c • (‖x‖ ^ p • v + (p * ‖x‖ ^ (p - 2) * ⟪x, v⟫_ℝ) • x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_dipole p v hx).const_mul c).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, innerSL_apply_apply, toDual_apply_apply, smul_eq_mul,
    inner_smul_left, inner_add_left, RCLike.conj_to_real]
  ring

end DipoleCalculus

/-! ### Exterior annulus regularity and stress-energy Liouville theorem -/

section AnnulusTopology

/-- Closedness of the closed spherical annulus $\{x \in E : r_1 \le \|x\| \le R\}$. -/
theorem isClosed_annulus {E : Type*} [NormedAddCommGroup E] (r₁ R : ℝ) :
    IsClosed {x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R} :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- Compactness of the closed spherical annulus $\{x \in E : r_1 \le \|x\| \le R\}$ in a proper
normed group. -/
theorem isCompact_annulus {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (r₁ R : ℝ) :
    IsCompact {x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R} :=
  (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_annulus r₁ R)
    fun _ hx ↦ by simpa [mem_closedBall, dist_zero_right] using hx.2

/-- Every exterior domain $\{x \in E : \|x\| \ge a\}$ with $a > 0$ in a real inner product space
has the `UniqueDiffOn` property (supporting outward tangent half-spaces at boundary points). -/
theorem uniqueDiffOn_Ici_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) : UniqueDiffOn ℝ {x : E | a ≤ ‖x‖} := by
  intro x hx
  have hopen : IsOpen {y : E | a < ‖y‖} := isOpen_lt continuous_const continuous_norm
  by_cases hgt : a < ‖x‖
  · exact (hopen.uniqueDiffWithinAt (𝕜 := ℝ) hgt).mono fun _ (hy : a < _) ↦ show a ≤ _ from hy.le
  · have hxa : ‖x‖ = a := le_antisymm (not_lt.mp hgt) hx
    let C : Set E := {y | 0 ≤ ⟪x, y - x⟫_ℝ}
    have hconv : Convex ℝ C := fun y hy z hz α β hα hβ hαβ ↦ by
      simp only [C, mem_ofPred_eq] at hy hz ⊢
      have hlin : α • y + β • z - x = α • (y - x) + β • (z - x) := by
        calc α • y + β • z - x = α • y + β • z - (α + β) • x := by rw [hαβ, one_smul]
          _ = α • (y - x) + β • (z - x) := by module
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_nonneg (mul_nonneg hα hy) (mul_nonneg hβ hz)
    have hint : (interior C).Nonempty := by
      refine ⟨(2 : ℝ) • x, mem_interior_iff_mem_nhds.mpr ?_⟩
      have hopen_C : IsOpen {y : E | 0 < ⟪x, y - x⟫_ℝ} :=
        isOpen_lt continuous_const
          (Continuous.inner (𝕜 := ℝ) continuous_const (continuous_id.sub continuous_const))
      have hmem_2x : (2 : ℝ) • x ∈ {y : E | 0 < ⟪x, y - x⟫_ℝ} := by
        simp only [mem_ofPred_eq, show (2 : ℝ) • x - x = x by module,
          real_inner_self_eq_norm_sq, hxa]
        positivity
      exact Filter.mem_of_superset (hopen_C.mem_nhds hmem_2x)
        fun _ (hy : 0 < ⟪x, _ - x⟫_ℝ) ↦ show 0 ≤ _ from hy.le
    refine (uniqueDiffOn_convex hconv hint x (by simp [C])).mono fun y (hy : 0 ≤ ⟪x, y - x⟫_ℝ) ↦ ?_
    have hsq : a ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [show ‖y‖ ^ 2 = ‖x + (y - x)‖ ^ 2 by simp, norm_add_sq_real, hxa]
      nlinarith [sq_nonneg ‖y - x‖]
    change a ≤ ‖y‖
    nlinarith [norm_nonneg y, ha]

end AnnulusTopology

section StressEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Adjoint-derivative kinetic-energy identity.** For a vector field $u : E \to E$
differentiable at $x$ in a complete real inner product space,
$(D u(x))^* u(x) = \frac{1}{2} \nabla(\|u(\cdot)\|^2)(x)$. -/
theorem adjoint_fderiv_apply_self [CompleteSpace E] {u : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) :
    (fderiv ℝ u x).adjoint (u x) = (1 / 2 : ℝ) • ∇ (fun y ↦ ‖u y‖ ^ 2) x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left, inner_gradient_left,
    hu.hasFDerivAt.norm_sq.fderiv]
  simp

/-- **Unit-normal bound on the Stokes stress-energy flux.** For $\nu > 0$ and any unit vector
$z \in E$ ($\|z\| = 1$),
$|\langle \nu (D u(x))^* u(x) - p(x) u(x), z \rangle| \le (\nu \|D u(x)\| + |p(x)|) \|u(x)\|$. -/
theorem abs_inner_stress_energy_le [CompleteSpace E] {ν : ℝ} (hν : 0 < ν) {u : E → E} {p : E → ℝ}
    (x : E) {z : E} (hz : ‖z‖ = 1) :
    |⟪ν • (fderiv ℝ u x).adjoint (u x) - p x • u x, z⟫_ℝ| ≤
      (ν * ‖fderiv ℝ u x‖ + |p x|) * ‖u x‖ := by
  simp only [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  have h1 : |ν * ⟪u x, fderiv ℝ u x z⟫_ℝ| ≤ ν * ‖fderiv ℝ u x‖ * ‖u x‖ := by
    rw [abs_mul, abs_of_pos hν]
    have hcs := (abs_real_inner_le_norm (u x) (fderiv ℝ u x z)).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm z) (norm_nonneg (u x)))
    rw [hz, mul_one] at hcs
    nlinarith
  have h2 : |p x * ⟪u x, z⟫_ℝ| ≤ |p x| * ‖u x‖ := by
    rw [abs_mul]
    have hcs := abs_real_inner_le_norm (u x) z
    rw [hz, mul_one] at hcs
    exact mul_le_mul_of_nonneg_left hcs (abs_nonneg (p x))
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

variable [FiniteDimensional ℝ E]

/-- **Pointwise stress-energy divergence dissipation identity.** At a point $x \in E$ where
$(u, p)$ solves the homogeneous Stokes equations ($\mathrm{div}\,u(x) = 0$ and
$-\nu \Delta u(x) + \nabla p(x) = 0$) with $u$ being $C^2$ at $x$ and $p$ differentiable at $x$,
the divergence of the stress-energy flux $W(y) = \nu (D u(y))^* u(y) - p(y) u(y)$ equals the
pointwise viscous dissipation $\nu \sum_i \|D u(x)(b_i)\|^2$ in any orthonormal basis $b$. -/
theorem pointwiseDiv_stress_energy {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ν : ℝ} {u : E → E} {p : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hp : DifferentiableAt ℝ p x)
    (hdiv : pointwiseDiv u x = 0) (hstokes : -(ν • Δ u x) + ∇ p x = 0) :
    pointwiseDiv (fun y ↦ ν • (fderiv ℝ u y).adjoint (u y) - p y • u y) x =
      ν * ∑ i : ι, ‖fderiv ℝ u x (b i)‖ ^ 2 := by
  let V : E → E := (ν / 2) • ∇ (fun z ↦ ‖u z‖ ^ 2)
  have hev : (fun y ↦ ν • (fderiv ℝ u y).adjoint (u y) - p y • u y) =ᶠ[𝓝 x]
      V - fun y ↦ p y • u y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    simp only [V, Pi.sub_apply, Pi.smul_apply,
      adjoint_fderiv_apply_self (hy.differentiableAt (by norm_num)), smul_smul]
    exact congrArg (· - p y • u y) (congrArg (· • ∇ (fun z ↦ ‖u z‖ ^ 2) y) (by ring))
  have hgrad_diff : DifferentiableAt ℝ (∇ (fun z ↦ ‖u z‖ ^ 2)) x :=
    ((hu.norm_sq ℝ).gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hV_diff : DifferentiableAt ℝ V x := hgrad_diff.const_smul (ν / 2)
  have hpu_diff : DifferentiableAt ℝ (fun y ↦ p y • u y) x :=
    hp.smul (hu.differentiableAt (by norm_num))
  rw [pointwiseDiv_apply, hev.fderiv_eq, fderiv_sub hV_diff hpu_diff,
    ContinuousLinearMap.toLinearMap_sub, map_sub,
    show fderiv ℝ V x = (ν / 2) • fderiv ℝ (∇ (fun z ↦ ‖u z‖ ^ 2)) x from
      fderiv_const_smul hgrad_diff (ν / 2),
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    ← pointwiseDiv_apply, ← pointwiseDiv_apply, pointwiseDiv_gradient,
    pointwiseDiv_smul hp (hu.differentiableAt (by norm_num)), hdiv, mul_zero, add_zero,
    hu.laplacian_norm_sq b]
  have hgrad_p : ∇ p x = ν • Δ u x :=
    eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hstokes)
  rw [hgrad_p, real_inner_smul_left, real_inner_comm (Δ u x)]
  ring

/-- **$C^1$ regularity of the Stokes stress-energy flux.** On $\{x \in E : \|x\| > a\}$, if
$u \in C^2$, $p$ is differentiable, and $-\nu \Delta u + \nabla p = 0$, then $p$ is automatically
$C^1$ and the stress-energy flux $x \mapsto \nu (D u(x))^* u(x) - p(x) u(x)$ is $C^1$. -/
theorem contDiffOn_stress_energy {a ν : ℝ} {u : E → E} {p : E → ℝ}
    (hu2 : ContDiffOn ℝ 2 u {x | a < ‖x‖}) (hp_diff : DifferentiableOn ℝ p {x | a < ‖x‖})
    (hstokes : ∀ x, a < ‖x‖ → -(ν • Δ u x) + ∇ p x = 0) :
    ContDiffOn ℝ 1 (fun x ↦ ν • (fderiv ℝ u x).adjoint (u x) - p x • u x) {x | a < ‖x‖} := by
  let Ω : Set E := {x | a < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hp_cd1 : ContDiffOn ℝ 1 p Ω := fun x hx ↦
    (contDiffAt_one_iff.mpr ⟨_, Ω, hΩ_open.mem_nhds hx,
      (toDual ℝ E).continuous.comp_continuousOn
        ((hu2.continuousOn_laplacian hΩ_open).const_smul ν), fun y hy ↦ by
      have hd := (hp_diff.differentiableAt (hΩ_open.mem_nhds hy)).hasFDerivAt
      have hgp : ∇ p y = ν • Δ u y :=
        eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hstokes y hy)
      rwa [← toDual_gradient, hgp] at hd⟩).contDiffWithinAt
  have hgrad_cd1 : ContDiffOn ℝ 1 (∇ (fun z ↦ ‖u z‖ ^ 2)) Ω :=
    (toDual ℝ E).symm.contDiff.comp_contDiffOn
      ((hu2.norm_sq ℝ).fderiv_of_isOpen hΩ_open (by norm_num))
  refine ((hgrad_cd1.const_smul (ν / 2)).sub (hp_cd1.smul (hu2.of_le (by norm_num)))).congr
    fun x hx ↦ ?_
  have hu_diff := (hu2.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt (by norm_num)
  simp only [adjoint_fderiv_apply_self hu_diff, smul_smul]
  exact congrArg (· - p x • u x) (congrArg (· • ∇ (fun z ↦ ‖u z‖ ^ 2) x) (by ring))

/-- **Dimension-independent exterior Stokes Liouville theorem from an annulus flux identity.**
On a finite-dimensional real inner product space $E$ with $\mathrm{rank}_\mathbb{R} E > 1$ equipped
with an additive Haar measure $\mu$, let $a > 0$ and $\nu > 0$, and let $(u, p)$ solve the
homogeneous Stokes equations on $\{x : \|x\| > a\}$ with $u$ continuous on $\{x : \|x\| \ge a\}$
and vanishing on $\|x\| = a$. If the annulus integral of the stress-energy divergence equals
$\mathrm{Flux}(R) - \mathrm{Flux}(r_1)$ for every $a < r_1 \le R$, with
$\mathrm{Flux}(r_1) \to 0$ as $r_1 \to a^+$ and $\mathrm{Flux}(R) \to 0$ as $R \to +\infty$, then
$D u = 0$ on $\{x : \|x\| > a\}$ and $u = 0$ on $\{x : \|x\| \ge a\}$. -/
theorem exterior_stokes_liouville_of_annulus_flux
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E)
    {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {u : E → E} {p : E → ℝ}
    (hu2 : ContDiffOn ℝ 2 u {x | a < ‖x‖})
    (hp_diff : DifferentiableOn ℝ p {x | a < ‖x‖})
    (hu_cont : ContinuousOn u {x | a ≤ ‖x‖})
    (hdiv : ∀ x, a < ‖x‖ → pointwiseDiv u x = 0)
    (hstokes : ∀ x, a < ‖x‖ → -(ν • Δ u x) + ∇ p x = 0)
    (hbc : ∀ x, ‖x‖ = a → u x = 0)
    {Flux : ℝ → ℝ}
    (hFlux_annulus : ∀ {r₁ R}, a < r₁ → r₁ ≤ R →
      ∫ x in {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R},
        pointwiseDiv (fun y ↦ ν • (fderiv ℝ u y).adjoint (u y) - p y • u y) x ∂μ =
        Flux R - Flux r₁)
    (hFlux_in : Tendsto Flux (𝓝[>] a) (𝓝 0))
    (hFlux_out : Tendsto Flux atTop (𝓝 0)) :
    (∀ x, a < ‖x‖ → fderiv ℝ u x = 0) ∧ (∀ x, a ≤ ‖x‖ → u x = 0) := by
  let Ω : Set E := {x | a < ‖x‖}
  let Ωbar : Set E := {x | a ≤ ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  let b := stdOrthonormalBasis ℝ E
  let D_fun : E → ℝ := fun x ↦ ∑ i, ‖fderiv ℝ u x (b i)‖ ^ 2
  have hD_nonneg : ∀ x, 0 ≤ D_fun x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_cont : ContinuousOn D_fun Ω := by
    have hfd_cont : ContinuousOn (fderiv ℝ u) Ω :=
      (hu2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousOn_fderiv_of_isOpen hΩ_open le_rfl
    exact continuousOn_finsetSum _ fun i _ ↦
      ((hfd_cont.clm_apply continuousOn_const).norm).pow 2
  have hfderiv_zero : ∀ x₀, a < ‖x₀‖ → fderiv ℝ u x₀ = 0 := by
    intro x₀ hx₀
    let r₀ : ℝ := (a + ‖x₀‖) / 2
    let R₀ : ℝ := ‖x₀‖ + 1
    have har₀ : a < r₀ := by dsimp [r₀]; linarith
    have hr₀_x₀ : r₀ < ‖x₀‖ := by dsimp [r₀]; linarith
    have hx₀_R₀ : ‖x₀‖ < R₀ := by dsimp [R₀]; linarith
    let A₀ : Set E := {x | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R₀}
    have hint_le : ∀ R, R₀ ≤ R → (∫ x in A₀, ν * D_fun x ∂μ) ≤ Flux R := fun R hR ↦ by
      refine ge_of_tendsto (by simpa using tendsto_const_nhds.sub hFlux_in) ?_
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds har₀))]
        with r₁ ⟨har₁, hr₁_r₀⟩
      have hr₁R : r₁ ≤ R := hr₁_r₀.le.trans ((hr₀_x₀.trans hx₀_R₀).le.trans hR)
      let A₁ : Set E := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R}
      have hA₁_sub : A₁ ⊆ Ω := fun _ hx ↦ har₁.trans_le hx.1
      have hint_eq : (∫ x in A₁, ν * D_fun x ∂μ) = Flux R - Flux r₁ := by
        rw [setIntegral_congr_fun (isClosed_annulus r₁ R).measurableSet fun x hx ↦
          (pointwiseDiv_stress_energy b (hu2.contDiffAt (hΩ_open.mem_nhds (hA₁_sub hx)))
            (hp_diff.differentiableAt (hΩ_open.mem_nhds (hA₁_sub hx)))
            (hdiv x (hA₁_sub hx)) (hstokes x (hA₁_sub hx))).symm]
        exact hFlux_annulus har₁ hr₁R
      exact (setIntegral_mono_set
        (((continuousOn_const.mul hD_cont).mono hA₁_sub).integrableOn_compact
          (isCompact_annulus r₁ R))
        (ae_of_all _ fun x ↦ mul_nonneg hν.le (hD_nonneg x))
        (show A₀ ⊆ A₁ from fun _ hx ↦ ⟨hr₁_r₀.le.trans hx.1,
          hx.2.trans hR⟩).eventuallySubset).trans_eq
        hint_eq
    have hint_nonpos : (∫ x in A₀, ν * D_fun x ∂μ) ≤ 0 :=
      ge_of_tendsto hFlux_out ((eventually_ge_atTop R₀).mono hint_le)
    have hDx₀ : D_fun x₀ = 0 := by
      by_contra hne
      have hpos : 0 < D_fun x₀ := lt_of_le_of_ne (hD_nonneg x₀) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hr₀_x₀, hx₀_R₀⟩)
          ((hD_cont.continuousAt (hΩ_open.mem_nhds hx₀)).preimage_mem_nhds
            (Ioi_mem_nhds (half_lt_self hpos))))
      have hball_A₀ : ball x₀ δ ⊆ A₀ := fun _ hy ↦ ⟨(hball_sub hy).1.1.le, (hball_sub hy).1.2.le⟩
      have hint_A₀ : IntegrableOn (fun x ↦ ν * D_fun x) A₀ μ :=
        ((continuousOn_const.mul hD_cont).mono
          (show A₀ ⊆ Ω from fun _ hx ↦ har₀.trans_le hx.1)).integrableOn_compact
          (isCompact_annulus r₀ R₀)
      have hball_ge : (∫ _ : E in ball x₀ δ, ν * (D_fun x₀ / 2) ∂μ) ≤
          ∫ x in ball x₀ δ, ν * D_fun x ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hint_A₀.mono_set hball_A₀) measurableSet_ball
          fun _ hy ↦ mul_le_mul_of_nonneg_left (hball_sub hy).2.le hν.le
      have hmono_A₀ : (∫ x in ball x₀ δ, ν * D_fun x ∂μ) ≤ ∫ x in A₀, ν * D_fun x ∂μ :=
        setIntegral_mono_set hint_A₀ (ae_of_all _ fun x ↦ mul_nonneg hν.le (hD_nonneg x))
          hball_A₀.eventuallySubset
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hball_ge
      have hvol_pos : 0 < (μ (ball x₀ δ)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos μ x₀ hδ_pos).ne' measure_ball_lt_top.ne
      linarith [mul_pos hvol_pos (show 0 < ν * (D_fun x₀ / 2) by positivity)]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i ↦ ‖fderiv ℝ u x₀ (b i)‖ ^ 2)
      fun _ _ ↦ sq_nonneg _).mp hDx₀
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [← b.sum_repr v, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero i (Finset.mem_univ i))), smul_zero]
  refine ⟨hfderiv_zero, ?_⟩
  have hΩ_preconn : IsPreconnected Ω := by
    rw [show Ω = (closedBall 0 a)ᶜ by ext x; simp [Ω, mem_closedBall, dist_zero_right]]
    exact (TauCeti.isPathConnected_compl_closedBall hrank 0 a).isConnected.isPreconnected
  have hu_diff_Ω : DifferentiableOn ℝ u Ω := fun x hx ↦
    ((hu2.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt (by norm_num)).differentiableWithinAt
  have hconst_Ω : ∀ x ∈ Ω, ∀ y ∈ Ω, u x = u y := fun x hx y hy ↦
    hΩ_open.is_const_of_fderiv_eq_zero hΩ_preconn hu_diff_Ω hfderiv_zero hx hy
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hrank)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, norm_smul, hv₀]
  let x_bd : E := a • e₀
  have hx_bd_norm : ‖x_bd‖ = a := by rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ha.le]
  let γ : ℕ → E := fun n ↦ (a + ((n : ℝ) + 1)⁻¹) • e₀
  have hγ_Ω : ∀ n, a < ‖γ n‖ := fun n ↦ by
    have hpos : 0 < a + ((n : ℝ) + 1)⁻¹ := by positivity
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hpos.le]
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hγ_tend : Tendsto γ atTop (𝓝[Ωbar] x_bd) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hγ_Ω n).le⟩
    have hc : Tendsto (fun n : ℕ ↦ a + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [γ, x_bd] using hc.smul_const e₀
  have hu_cont_at : Tendsto u (𝓝[Ωbar] x_bd) (𝓝 (u x_bd)) :=
    hu_cont x_bd (show a ≤ ‖x_bd‖ from hx_bd_norm.ge)
  intro x hx
  by_cases hgt : a < ‖x‖
  · exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hconst_Ω x hgt (γ n) (hγ_Ω n))
      (by simpa [Function.comp_def, hbc x_bd hx_bd_norm] using hu_cont_at.comp hγ_tend)
  · exact hbc x (le_antisymm (not_lt.mp hgt) hx)

end StressEnergy

end TauCeti.PDE

end

end
