module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.RectangleSpectrum

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# Zero-Trace Sobolev Divergence Pairing and Parabolic Energy Coercivity

This module establishes domain-agnostic integration by parts, Dirichlet $L^2(\Omega)$ Poincaré
inequalities, and quantitative elliptic–advection–reaction energy coercivity estimates without any
geometric boundary regularity assumptions on the open set $\Omega$:

1. **Zero-trace Sobolev $W^{1,p}_0(\Omega)$ weak divergence theorem**: on any open subset
   `Omega : Opens E` of a finite-dimensional real inner product space `E` equipped with an additive
   Haar measure `mu`, distributional divergence integration by parts extends along continuous
   Hölder pairings (`ContinuousLinearMap.lpPairing`) from compactly supported smooth test functions
   to all of `TauCeti.w1p0Submodule mu Omega p`.
2. **Classical zero-frontier embedding and Green–divergence pairing**: on any bounded open set
   `Ω : Opens (EuclideanSpace ℝ (Fin d))`, every scalar function continuous on `closure Ω`,
   vanishing on `frontier Ω`, and $C^1$ on `Ω` with $L^p(\Omega)$ gradient embeds via level-set
   truncation into `TauCeti.w1p0Submodule volume Ω p` (`1 ≤ p < ∞`), yielding the zero-boundary
   Green–divergence formula `∫ x in Ω, w x * spatialDiv g x = -∫ x in Ω, ⟪spatialGrad w x, g x⟫_ℝ`.
3. **Arbitrary-domain Dirichlet $L^2(\Omega)$ Poincaré inequalities**: slab, ball, and universal
   bounded-open Poincaré inequalities on `EuclideanSpace ℝ (Fin d)` (`0 < d`) for zero-frontier
   functions and `W^{1,2}_0(Ω)`.
4. **Uniformly elliptic diffusion, compressible advection, and semilinear parabolic operators**:
   operator and matrix diffusion coercivity, the advective divergence identity
   `∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ = -(1 / 2) * ∫ x in Ω, spatialDiv b x * (w x) ^ 2`,
   the divergence-form semilinear spatial operator `PDE.semilinearParabolicOp`, dissipative
   $L^2(\Omega)$ difference pairing bounds under one-sided reaction monotonicity or Lipschitz
   bounds, and steady-state Dirichlet uniqueness.
5. **Non-vacuity and sharpness witnesses**: explicit evaluation on the fundamental Dirichlet sine
   mode on $(0, 1) \subset \mathbb{R}^1$ together with constant-function counterexamples certifying
   sharpness of the homogeneous frontier condition.

## Main declarations

- `PDE.hasWeakFDerivOn_restrict_iff`,
  `PDE.w1p_integrableOn_value_mul_of_memLp`,
  `PDE.w1p_integrableOn_inner_gradient_of_memLp`,
  `PDE.w1p_setIntegral_value_mul_trace_eq_neg_setIntegral_inner_gradient`,
  `PDE.w1p_setIntegral_value_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient`,
  `PDE.w1p_setIntegral_value_mul_trace_eq_neg_setIntegral_inner_gradient_two`: zero-trace
  Sobolev $W^{1,p}_0(\Omega)$ weak divergence pairing on general finite-dimensional inner product
  spaces.
- `PDE.exists_mem_w1p0Submodule_of_eq_zero_on_frontier`,
  `PDE.setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad_of_holder`,
  `PDE.setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad`: zero-frontier
  embedding into $W^{1,p}_0(\Omega)$ and Green–divergence pairing on arbitrary bounded open sets.
- `PDE.setIntegral_sq_le_mul_setIntegral_norm_spatialGrad_sq_of_subset_slab`,
  `PDE.setIntegral_sq_le_mul_setIntegral_norm_spatialGrad_sq_of_subset_ball`,
  `PDE.exists_poincare_constant_w1p0_of_isBounded`,
  `PDE.exists_poincare_constant_of_isBounded`: slab, ball, and universal bounded-domain
  Dirichlet $L^2(\Omega)$ Poincaré inequalities for `0 < d`.
- `PDE.setIntegral_mul_spatialDiv_apply_spatialGrad_eq_neg`,
  `PDE.setIntegral_mul_spatialDiv_apply_spatialGrad_le_neg_mul_norm_sq`,
  `PDE.setIntegral_mul_spatialDiv_apply_spatialGrad_le_neg_div_mul_sq`,
  `PDE.setIntegral_mul_spatialDiv_toEuclideanLin_spatialGrad_le`: uniformly elliptic
  operator and matrix diffusion coercivity bounds.
- `PDE.setIntegral_mul_inner_spatialGrad_eq_neg_half_spatialDiv_mul_sq`,
  `PDE.setIntegral_mul_inner_spatialGrad_le_of_neg_le_spatialDiv`,
  `PDE.setIntegral_mul_inner_spatialGrad_le_of_abs_spatialDiv_le`: advective divergence
  skew-pairing identity and one-sided compressibility bounds.
- `PDE.semilinearParabolicOp`, `PDE.semilinearParabolicOp_def`,
  `PDE.semilinearParabolicOp_apply`,
  `PDE.setIntegral_sub_mul_semilinearParabolicOp_sub_le`,
  `PDE.setIntegral_sub_mul_semilinearParabolicOp_sub_le_of_continuousOn`,
  `PDE.setIntegral_sub_mul_semilinearParabolicOp_sub_le_of_lipschitz`,
  `PDE.eqOn_closure_of_semilinearParabolicOp_eqOn`: divergence-form semilinear spatial
  parabolic operator, dissipative $L^2(\Omega)$ difference estimates, and steady-state uniqueness.
- `PDE.setIntegral_norm_spatialGrad_sq_normalizedBoxSineMode_one`,
  `PDE.setIntegral_mul_semilinearParabolicOp_normalizedBoxSineMode_one_lt_zero`,
  `PDE.not_exists_poincare_const_one_openBox`,
  `PDE.setIntegral_const_one_mul_spatialDiv_id_ne_neg_inner_openBox`: positive Dirichlet
  sine-mode witnesses and boundary-vanishing sharpness counterexamples on $(0, 1)$.

## References

* Nathan Gaby, Xiaojing Ye, Haomin Zhou, *Neural Control of Parametric Solutions for
  High-dimensional Evolution PDEs*, arXiv:2302.00045 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

/-! ### Zero-Trace Sobolev $W^{1,p}_0(\Omega)$ Weak Divergence Pairing -/

namespace PDE

open InnerProductSpace _root_.MeasureTheory PaperLib.Analysis.PDE Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

section WeakDerivRestrict

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} {Omega : Opens E}

/-- Weak Fréchet differentiability on an open set `Omega` with respect to the restricted measure
`mu.restrict Omega` is equivalent to weak Fréchet differentiability with respect to `mu`. -/
theorem hasWeakFDerivOn_restrict_iff {u : E → F} {U : E → E →L[ℝ] F} :
    HasWeakFDerivOn (mu.restrict Omega) Omega u U ↔ HasWeakFDerivOn mu Omega u U := by
  rw [hasWeakFDerivOn_iff, hasWeakFDerivOn_iff]
  refine forall_congr' fun v ↦ ?_
  rw [hasWeakLineDerivOn_iff_testFunction, hasWeakLineDerivOn_iff_testFunction]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hu, hU, hφ⟩ ↦ ?_, fun ⟨hu, hU, hφ⟩ ↦ ?_⟩
  · refine ⟨hu.mono_measure' ?_, hU.mono_measure' ?_, fun φ ↦ ?_⟩
    · rw [Measure.restrict_restrict Omega.isOpen.measurableSet, inter_self]
    · rw [Measure.restrict_restrict Omega.isOpen.measurableSet, inter_self]
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ v,
      ← setIntegral_smul_eq_integral_smul φ]
    exact hφ φ
  · refine ⟨hu.mono_measure Measure.restrict_le_self,
      hU.mono_measure Measure.restrict_le_self, fun φ ↦ ?_⟩
    rw [setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ v,
      setIntegral_smul_eq_integral_smul φ]
    exact hφ φ

end WeakDerivRestrict

section ZeroTraceDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

omit [FiniteDimensional ℝ E] in
/-- For Hölder conjugate exponents `p` and `q`, the value of `u : W1p mu Omega p` multiplied by any
`f ∈ L^q(Omega, mu)` is integrable on `Omega`. -/
theorem w1p_integrableOn_value_mul_of_memLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (u : W1p mu Omega p) {f : E → ℝ} (hf : MemLp f q (mu.restrict Omega)) :
    IntegrableOn (fun x ↦ W1p.value u x * f x) Omega mu :=
  (Lp.memLp (W1p.value u)).integrable_mul hf

omit [FiniteDimensional ℝ E] in
/-- For Hölder conjugate exponents `p` and `q`, the inner product of the weak gradient of
`u : W1p mu Omega p` with any vector field `g ∈ L^q(Omega, mu; E)` is integrable on `Omega`. -/
theorem w1p_integrableOn_inner_gradient_of_memLp {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (u : W1p mu Omega p) {g : E → E}
    (hg : MemLp g q (mu.restrict Omega)) :
    IntegrableOn (fun x ↦ ⟪W1p.gradient u x, g x⟫_ℝ) Omega mu :=
  MeasureTheory.memLp_one_iff_integrable.mp <|
    (innerSL ℝ (E := E)).memLp_of_bilin 1 (Lp.memLp (W1p.gradient u)) hg

/-- **Zero-trace Sobolev $W^{1,p}_0(\Omega)$ weak divergence theorem.** On any open subset `Omega`
of a finite-dimensional real inner product space `E` with additive Haar measure `mu`, if `p` and `q`
are Hölder conjugate exponents, `u ∈ w1p0Submodule mu Omega p`, and `g : E → E` has weak derivative
`G : E → E →L[ℝ] E` on `Omega` with `g` and `x ↦ LinearMap.trace ℝ E (G x)` in `L^q(Omega, mu)`,
then `∫ x in Omega, W1p.value u x * tr (G x) ∂mu = -∫ x in Omega, ⟪W1p.gradient u x, g x⟫_ℝ ∂mu`.
No boundedness or boundary regularity of `Omega` is assumed. -/
theorem w1p_setIntegral_value_mul_trace_eq_neg_setIntegral_inner_gradient
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p)
    {g : E → E} {G : E → E →L[ℝ] E} (hG : HasWeakFDerivOn mu Omega g G)
    (hg : MemLp g q (mu.restrict Omega))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (G x)) q (mu.restrict Omega)) :
    ∫ x in Omega, W1p.value u x * LinearMap.trace ℝ E (G x) ∂mu =
      -∫ x in Omega, ⟪W1p.gradient u x, g x⟫_ℝ ∂mu := by
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let D : Lp ℝ p (mu.restrict Omega) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) q p (hdiv.toLp _)
  let B : Lp E p (mu.restrict Omega) →L[ℝ] ℝ :=
    (innerSL ℝ (E := E)).lpPairing (mu.restrict Omega) q p (hg.toLp _)
  let Φ : W1p mu Omega p →L[ℝ] ℝ := D.comp W1p.value + B.comp W1p.gradient
  have hΦ : ∀ w : W1p mu Omega p,
      Φ w = (∫ x in Omega, W1p.value w x * LinearMap.trace ℝ E (G x) ∂mu) +
        ∫ x in Omega, ⟪W1p.gradient w x, g x⟫_ℝ ∂mu := fun w ↦ by
    simp only [Φ, D, B, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hdiv.coeFn_toLp] with x hx
      rw [ContinuousLinearMap.mul_apply', hx, mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [innerSL_apply_apply, hx, real_inner_comm]
  have htest : ∀ phi : 𝓓(Omega, ℝ), W1p.ofTestFunctionₗ mu Omega p phi ∈ Φ.ker := by
    intro phi
    change Φ (W1p.ofTestFunctionₗ mu Omega p phi) = 0
    rw [hΦ]
    have h1 : ∫ x in Omega,
        W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) x * LinearMap.trace ℝ E (G x) ∂mu =
        ∫ x, (phi : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂mu := by
      rw [← setIntegral_smul_eq_integral_smul phi]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := p) phi]
        with x hx
      rw [hx, smul_eq_mul]
    have h2 : ∫ x in Omega,
        ⟪W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi) x, g x⟫_ℝ ∂mu =
        ∫ x, ⟪∇ (phi : E → ℝ) x, g x⟫_ℝ ∂mu := by
      have hgrad_ae : W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi) =ᵐ[mu.restrict Omega]
          ∇ (phi : E → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) p phi
      calc ∫ x in Omega, ⟪W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi) x, g x⟫_ℝ ∂mu
          = ∫ x in (Omega : Set E), ⟪g x, ∇ (phi : E → ℝ) x⟫_ℝ ∂mu := by
            refine integral_congr_ae ?_
            filter_upwards [hgrad_ae] with x hx
            rw [hx, real_inner_comm]
        _ = ∫ x, ⟪g x, ∇ (phi : E → ℝ) x⟫_ℝ ∂mu :=
            TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient phi g
              phi.tsupport_subset
        _ = ∫ x, ⟪∇ (phi : E → ℝ) x, g x⟫_ℝ ∂mu :=
            integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    rw [h1, h2, hG.integral_inner_gradient_eq_neg_integral_smul_trace phi, add_neg_cancel]
  have h0 : Φ u = 0 :=
    w1p0Submodule_subset_of_isClosed (ContinuousLinearMap.isClosed_ker Φ) htest hu
  linarith [hΦ u]

/-- Specialization of `PDE.w1p_setIntegral_value_mul_trace_eq_neg_setIntegral_inner_gradient`
to a classically $C^1$ vector field `g` on `Omega`. -/
theorem w1p_setIntegral_value_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p)
    {g : E → E} (hg_diff : ContDiffOn ℝ 1 g Omega)
    (hg : MemLp g q (mu.restrict Omega))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E)) q
      (mu.restrict Omega)) :
    ∫ x in Omega, W1p.value u x * LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) ∂mu =
      -∫ x in Omega, ⟪W1p.gradient u x, g x⟫_ℝ ∂mu := by
  have hweak : HasWeakFDerivOn mu Omega g (fderiv ℝ g) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hg_diff.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).locallyIntegrableOn
        Omega.isOpen.measurableSet)
      fun x hx ↦ (hg_diff.differentiableOn one_ne_zero).differentiableAt (Omega.isOpen.mem_nhds hx)
  exact w1p_setIntegral_value_mul_trace_eq_neg_setIntegral_inner_gradient hu hweak hg hdiv

/-- $L^2$ specialization (`p = q = 2`) of the zero-trace Sobolev weak divergence theorem on an
arbitrary open set `Omega`. -/
theorem w1p_setIntegral_value_mul_trace_eq_neg_setIntegral_inner_gradient_two
    {u : W1p mu Omega 2} (hu : u ∈ w1p0Submodule mu Omega 2)
    {g : E → E} {G : E → E →L[ℝ] E} (hG : HasWeakFDerivOn mu Omega g G)
    (hg : MemLp g 2 (mu.restrict Omega))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (G x)) 2 (mu.restrict Omega)) :
    ∫ x in Omega, W1p.value u x * LinearMap.trace ℝ E (G x) ∂mu =
      -∫ x in Omega, ⟪W1p.gradient u x, g x⟫_ℝ ∂mu :=
  w1p_setIntegral_value_mul_trace_eq_neg_setIntegral_inner_gradient hu hG hg hdiv

end ZeroTraceDivergence

/-! ### Classical-to-$W^{1,2}_0(\Omega)$ Green Pairing, Poincaré, and Parabolic Coercivity -/

open Bornology Filter Laplacian Metric
open scoped ENNReal Gradient Matrix Real RealInnerProductSpace Topology

section ZeroFrontierGreen

variable {d : ℕ}

/-- On any bounded open set `Ω : Opens (EuclideanSpace ℝ (Fin d))` and exponent `1 ≤ p < ∞`, a
scalar function `w` continuous on `closure Ω`, vanishing on `frontier Ω`, and $C^1$ on `Ω` with
`MemLp (spatialGrad w) p (volume.restrict Ω)` defines an element `U ∈ w1p0Submodule volume Ω p`
whose value and weak gradient agree a.e. on `Ω` with `w` and `spatialGrad w`. -/
theorem exists_mem_w1p0Submodule_of_eq_zero_on_frontier
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) p (volume.restrict Ω)) :
    ∃ U : W1p volume Ω p, U ∈ w1p0Submodule volume Ω p ∧
      W1p.value U =ᵐ[volume.restrict Ω] w ∧
      W1p.gradient U =ᵐ[volume.restrict Ω] spatialGrad w := by
  have hw_lp : MemLp w p (volume.restrict Ω) :=
    hw_cont.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure p
  have hgrad_eq : ∇ w = spatialGrad w := funext fun x ↦ (spatialGrad_eq_gradient w x).symm
  have hgrad_lp : MemLp (∇ w) p (volume.restrict Ω) := hgrad_eq ▸ hw_grad
  obtain ⟨U, hU_val, hU_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn hw_diff hw_lp hgrad_lp
  refine ⟨U, W1p.mem_w1p0Submodule_of_continuousOn_closure hp hΩ hw_cont hw_zero hU_val,
    hU_val, ?_⟩
  simpa only [hgrad_eq] using hU_grad

/-- **Zero-frontier Green–divergence pairing (`L^p`–`L^q` form)** on an arbitrary bounded open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` without boundary regularity assumptions. -/
theorem setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad_of_holder
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) p (volume.restrict Ω))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_diff : ContDiffOn ℝ 1 g Ω)
    (hg_lp : MemLp g q (volume.restrict Ω))
    (hdiv_lp : MemLp (spatialDiv g) q (volume.restrict Ω)) :
    ∫ x in Ω, w x * spatialDiv g x = -∫ x in Ω, ⟪spatialGrad w x, g x⟫_ℝ := by
  obtain ⟨U, hU0, hU_val, hU_grad⟩ :=
    exists_mem_w1p0Submodule_of_eq_zero_on_frontier hp hΩ hw_cont hw_zero hw_diff hw_grad
  have htr_ae :
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ g x : _ →ₗ[ℝ] _)) =ᵐ[
        volume.restrict Ω] spatialDiv g := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (spatialDiv_eq_trace_fderiv
      ((hg_diff.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx))).symm
  have htr_lp :
      MemLp (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ g x : _ →ₗ[ℝ] _)) q
        (volume.restrict Ω) :=
    hdiv_lp.ae_eq htr_ae.symm
  have hibp := w1p_setIntegral_value_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient hU0
    hg_diff hg_lp htr_lp
  have hL : ∫ x in Ω, w x * spatialDiv g x =
      ∫ x in Ω, W1p.value U x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ g x : _ →ₗ[ℝ] _) := by
    refine integral_congr_ae ?_
    filter_upwards [hU_val, htr_ae] with x hxv hxt
    rw [hxv, hxt]
  have hR : ∫ x in Ω, ⟪spatialGrad w x, g x⟫_ℝ = ∫ x in Ω, ⟪W1p.gradient U x, g x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hU_grad] with x hxg
    rw [hxg]
  rw [hL, hR, hibp]

/-- **Zero-frontier $L^2(\Omega)$ Green–divergence pairing** on an arbitrary bounded open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` without boundary regularity assumptions. -/
theorem setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_diff : ContDiffOn ℝ 1 g Ω)
    (hg_lp : MemLp g 2 (volume.restrict Ω))
    (hdiv_lp : MemLp (spatialDiv g) 2 (volume.restrict Ω)) :
    ∫ x in Ω, w x * spatialDiv g x = -∫ x in Ω, ⟪spatialGrad w x, g x⟫_ℝ :=
  setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad_of_holder ENNReal.ofNat_ne_top
    hΩ hw_cont hw_zero hw_diff hw_grad hg_diff hg_lp hdiv_lp

end ZeroFrontierGreen

/-! ### Classical Dirichlet $L^2(\Omega)$ Poincaré Inequalities on Bounded Open Sets -/

section Poincare

variable {d : ℕ}

/-- **Slab Dirichlet $L^2(\Omega)$ Poincaré inequality** on a bounded open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` whose `i`-th coordinate lies in `Set.Icc a b`. -/
theorem setIntegral_sq_le_mul_setIntegral_norm_spatialGrad_sq_of_subset_slab
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {i : Fin d} {a b : ℝ}
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), x i ∈ Icc a b)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω)) :
    ∫ x in Ω, (w x) ^ 2 ≤ (b - a) ^ 2 * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rcases lt_or_ge b a with hba | hab
  · have hempty : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ hba.not_ge ((hslab x hx).1.trans (hslab x hx).2)
    simp [hempty]
  obtain ⟨U, hU0, hU_val, hU_grad⟩ :=
    exists_mem_w1p0Submodule_of_eq_zero_on_frontier (p := 2) ENNReal.ofNat_ne_top hΩ hw_cont
      hw_zero hw_diff hw_grad
  have hnorm := W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab hU0
  have hsq : ‖W1p.value U‖ ^ 2 ≤ (b - a) ^ 2 * ‖W1p.gradient U‖ ^ 2 := by
    calc ‖W1p.value U‖ ^ 2 ≤ ((b - a) * ‖W1p.gradient U‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (b - a) ^ 2 * ‖W1p.gradient U‖ ^ 2 := mul_pow _ _ 2
  have hval_eq : ∫ x in Ω, (w x) ^ 2 = ‖W1p.value U‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [hU_val] with x hx
    rw [← hx]
  have hgrad_eq : ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 = ‖W1p.gradient U‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    filter_upwards [hU_grad] with x hx
    rw [← hx]
  rwa [hval_eq, hgrad_eq]

/-- **Ball Dirichlet $L^2(\Omega)$ Poincaré inequality** on any open set
`Ω ⊆ Metric.ball c R ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`). -/
theorem setIntegral_sq_le_mul_setIntegral_norm_spatialGrad_sq_of_subset_ball
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball c R)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω)) :
    ∫ x in Ω, (w x) ^ 2 ≤ (2 * R) ^ 2 * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      x (0 : Fin (n + 1)) ∈ Icc (c 0 - R) (c 0 + R) := fun x hx ↦ by
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall]
    exact (PiLp.dist_apply_le x c 0).trans (Metric.mem_ball.mp (hball hx)).le
  have hwidth : (c 0 + R) - (c 0 - R) = 2 * R := by ring
  simpa only [hwidth] using
    setIntegral_sq_le_mul_setIntegral_norm_spatialGrad_sq_of_subset_slab
      (Metric.isBounded_ball.subset hball) hslab hw_cont hw_zero hw_diff hw_grad

/-- **Universal $W^{1,2}_0(\Omega)$ Poincaré constant** on any bounded open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`), without boundary regularity assumptions. -/
theorem exists_poincare_constant_w1p0_of_isBounded
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_p > 0, ∀ u ∈ w1p0Submodule volume Ω 2,
      ∫ x in Ω, (W1p.value u x) ^ 2 ≤ C_p * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hΩ
  let R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  have hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hM x hx).trans_lt (by dsimp only [R]; linarith [le_max_left M 0])
  refine ⟨(2 * R) ^ 2, by positivity, fun u hu ↦ ?_⟩
  have hnorm := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hu
  rw [W1p.integral_value_sq_eq_norm_value_sq, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  calc ‖W1p.value u‖ ^ 2 ≤ (2 * R * ‖W1p.gradient u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (2 * R) ^ 2 * ‖W1p.gradient u‖ ^ 2 := mul_pow _ _ 2

/-- **Universal classical Dirichlet $L^2(\Omega)$ Poincaré constant** on any bounded open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`): there exists `C_p > 0` depending only on `Ω` such that
`∫ x in Ω, (w x) ^ 2 ≤ C_p * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2` for all zero-frontier `w`. -/
theorem exists_poincare_constant_of_isBounded
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_p > 0, ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
      ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0) →
      ContDiffOn ℝ 1 w Ω →
      MemLp (spatialGrad w) 2 (volume.restrict Ω) →
      ∫ x in Ω, (w x) ^ 2 ≤ C_p * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := exists_poincare_constant_w1p0_of_isBounded hd hΩ
  refine ⟨C_p, hCp_pos, fun {w} hw_cont hw_zero hw_diff hw_grad ↦ ?_⟩
  obtain ⟨U, hU0, hU_val, hU_grad⟩ :=
    exists_mem_w1p0Submodule_of_eq_zero_on_frontier (p := 2) ENNReal.ofNat_ne_top hΩ hw_cont
      hw_zero hw_diff hw_grad
  have hval_eq : ∫ x in Ω, (w x) ^ 2 = ∫ x in Ω, (W1p.value U x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hU_val] with x hx
    rw [← hx]
  have hgrad_eq : ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 = ∫ x in Ω, ‖W1p.gradient U x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hU_grad] with x hx
    rw [← hx]
  rw [hval_eq, hgrad_eq]
  exact hCp U hU0

end Poincare

/-! ### Uniformly Elliptic Diffusion and Advection Energy Bounds -/

section DiffusionAndAdvection

variable {d : ℕ}

/-- **Zero-frontier divergence-form diffusion identity**: on any bounded open set `Ω`,
`∫ x in Ω, w x * spatialDiv (A · (spatialGrad w ·)) x` equals
`-∫ x in Ω, ⟪spatialGrad w x, A x (spatialGrad w x)⟫_ℝ`. -/
theorem setIntegral_mul_spatialDiv_apply_spatialGrad_eq_neg
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    (hflux_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad w y)) Ω)
    (hflux_lp : MemLp (fun y ↦ A y (spatialGrad w y)) 2 (volume.restrict Ω))
    (hdiv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad w y))) 2 (volume.restrict Ω)) :
    ∫ x in Ω, w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x =
      -∫ x in Ω, ⟪spatialGrad w x, A x (spatialGrad w x)⟫_ℝ :=
  setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad hΩ hw_cont hw_zero hw_diff
    hw_grad hflux_diff hflux_lp hdiv_lp

/-- **Uniformly elliptic diffusion gradient coercivity**: if `⟪ξ, A x ξ⟫_ℝ ≥ lam * ‖ξ‖ ^ 2` on `Ω`,
then `∫ x in Ω, w x * spatialDiv (A · (spatialGrad w ·)) x` is at most
`-lam * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2`. -/
theorem setIntegral_mul_spatialDiv_apply_spatialGrad_le_neg_mul_norm_sq
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {lam : ℝ}
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    (hflux_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad w y)) Ω)
    (hflux_lp : MemLp (fun y ↦ A y (spatialGrad w y)) 2 (volume.restrict Ω))
    (hdiv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad w y))) 2 (volume.restrict Ω)) :
    ∫ x in Ω, w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x ≤
      -lam * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 := by
  rw [setIntegral_mul_spatialDiv_apply_spatialGrad_eq_neg hΩ A hw_cont hw_zero hw_diff hw_grad
    hflux_diff hflux_lp hdiv_lp]
  have hint_sq : Integrable (fun x ↦ ‖spatialGrad w x‖ ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hw_grad.aestronglyMeasurable).mp hw_grad
  have hint_inner :
      Integrable (fun x ↦ ⟪spatialGrad w x, A x (spatialGrad w x)⟫_ℝ) (volume.restrict Ω) :=
    MeasureTheory.memLp_one_iff_integrable.mp <|
      (innerSL ℝ).memLp_of_bilin 1 hw_grad hflux_lp
  have hle : lam * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 ≤
      ∫ x in Ω, ⟪spatialGrad w x, A x (spatialGrad w x)⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_sq.const_mul lam) hint_inner ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hellip x hx (spatialGrad w x)
  linarith

/-- **Uniformly elliptic diffusion $L^2(\Omega)$ Poincaré coercivity**: under ellipticity
`lam ≥ 0` and a Poincaré bound with constant `C_p > 0`,
`∫ x in Ω, w x * spatialDiv (A · (spatialGrad w ·)) x ≤ -(lam / C_p) * ∫ x in Ω, (w x) ^ 2`. -/
theorem setIntegral_mul_spatialDiv_apply_spatialGrad_le_neg_div_mul_sq
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {lam C_p : ℝ} (hlam : 0 ≤ lam) (hCp : 0 < C_p)
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    (hflux_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad w y)) Ω)
    (hflux_lp : MemLp (fun y ↦ A y (spatialGrad w y)) 2 (volume.restrict Ω))
    (hdiv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad w y))) 2 (volume.restrict Ω))
    (hpoinc : ∫ x in Ω, (w x) ^ 2 ≤ C_p * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2) :
    ∫ x in Ω, w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x ≤
      -(lam / C_p) * ∫ x in Ω, (w x) ^ 2 := by
  have h1 := setIntegral_mul_spatialDiv_apply_spatialGrad_le_neg_mul_norm_sq hΩ hellip hw_cont
    hw_zero hw_diff hw_grad hflux_diff hflux_lp hdiv_lp
  have hdiv : (1 / C_p) * ∫ x in Ω, (w x) ^ 2 ≤ ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 := by
    rwa [one_div_mul_eq_div, div_le_iff₀' hCp]
  have hmul : lam * ((1 / C_p) * ∫ x in Ω, (w x) ^ 2) ≤
      lam * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdiv hlam
  calc ∫ x in Ω, w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x
      ≤ -lam * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2 := h1
    _ ≤ -(lam * ((1 / C_p) * ∫ x in Ω, (w x) ^ 2)) := by linarith
    _ = -(lam / C_p) * ∫ x in Ω, (w x) ^ 2 := by ring

/-- **Matrix-valued diffusion coercivity bridge** via `Matrix.toEuclideanLin`: for a matrix field
`M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ` satisfying
`lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, (M x).toEuclideanLin ξ⟫_ℝ` on `Ω`, the divergence pairing is bounded above by
`-(lam / C_p) * ∫ x in Ω, (w x) ^ 2`. -/
theorem setIntegral_mul_spatialDiv_toEuclideanLin_spatialGrad_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam C_p : ℝ} (hlam : 0 ≤ lam) (hCp : 0 < C_p)
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, (M x).toEuclideanLin ξ⟫_ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    (hflux_diff : ContDiffOn ℝ 1 (fun y ↦ (M y).toEuclideanLin (spatialGrad w y)) Ω)
    (hflux_lp : MemLp (fun y ↦ (M y).toEuclideanLin (spatialGrad w y)) 2 (volume.restrict Ω))
    (hdiv_lp : MemLp (spatialDiv (fun y ↦ (M y).toEuclideanLin (spatialGrad w y))) 2
      (volume.restrict Ω))
    (hpoinc : ∫ x in Ω, (w x) ^ 2 ≤ C_p * ∫ x in Ω, ‖spatialGrad w x‖ ^ 2) :
    ∫ x in Ω, w x * spatialDiv (fun y ↦ (M y).toEuclideanLin (spatialGrad w y)) x ≤
      -(lam / C_p) * ∫ x in Ω, (w x) ^ 2 :=
  setIntegral_mul_spatialDiv_apply_spatialGrad_le_neg_div_mul_sq
    (A := fun y ↦ (M y).toEuclideanLin.toContinuousLinearMap)
    hΩ hlam hCp hellip hw_cont hw_zero hw_diff hw_grad hflux_diff hflux_lp hdiv_lp hpoinc

private lemma spatialGrad_sq_eq_two_mul_smul {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : DifferentiableAt ℝ w x) :
    spatialGrad (fun y ↦ (w y) ^ 2) x = (2 * w x) • spatialGrad w x := by
  ext i
  have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (w y) ^ 2) = fun y ↦ w y * w y :=
    funext fun y ↦ sq (w y)
  rw [spatialGrad_apply, hsq, partialDeriv_fun_mul i hw hw, PiLp.smul_apply, smul_eq_mul,
    spatialGrad_apply]
  ring

/-- **Zero-frontier advection divergence identity** on an arbitrary bounded open set `Ω`:
`∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ = -(1 / 2) * ∫ x in Ω, spatialDiv b x * (w x) ^ 2`. -/
theorem setIntegral_mul_inner_spatialGrad_eq_neg_half_spatialDiv_mul_sq
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_lp : MemLp b 2 (volume.restrict Ω))
    (hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω)) :
    ∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x in Ω, spatialDiv b x * (w x) ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (w x) ^ 2
  have hψ_cont : ContinuousOn ψ (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hw_cont.pow 2
  have hψ_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ x = 0 := fun x hx ↦ by
    simp [ψ, hw_zero x hx]
  have hψ_diff : ContDiffOn ℝ 1 ψ Ω := hw_diff.pow 2
  have h2w_inf : MemLp (fun x ↦ 2 * w x) ∞ (volume.restrict Ω) :=
    (continuousOn_const.mul hw_cont).memLp_restrict_of_subset_isCompact hΩ.isCompact_closure
      Ω.isOpen.measurableSet subset_closure ∞
  have hψ_grad_ae : spatialGrad ψ =ᵐ[volume.restrict Ω] fun x ↦ (2 * w x) • spatialGrad w x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact spatialGrad_sq_eq_two_mul_smul
      ((hw_diff.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx))
  have hψ_grad_lp : MemLp (spatialGrad ψ) 2 (volume.restrict Ω) :=
    (h2w_inf.smul hw_grad).ae_eq hψ_grad_ae.symm
  have hibp := setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad hΩ hψ_cont hψ_zero
    hψ_diff hψ_grad_lp hb_diff hb_lp hdivb_lp
  have hL : ∫ x in Ω, ψ x * spatialDiv b x = ∫ x in Ω, spatialDiv b x * (w x) ^ 2 :=
    integral_congr_ae (.of_forall fun x ↦ mul_comm (ψ x) (spatialDiv b x))
  have hR : ∫ x in Ω, ⟪spatialGrad ψ x, b x⟫_ℝ =
      2 * ∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hψ_grad_ae] with x hx
    rw [hx, real_inner_smul_left, real_inner_comm]
    ring
  rw [hL, hR] at hibp
  linarith

/-- **One-sided compressibility advection bound**: if `-B ≤ spatialDiv b x` for all `x ∈ Ω`, then
`∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ ≤ (B / 2) * ∫ x in Ω, (w x) ^ 2`. -/
theorem setIntegral_mul_inner_spatialGrad_le_of_neg_le_spatialDiv
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_lp : MemLp b 2 (volume.restrict Ω))
    (hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω))
    (hdivb_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -B ≤ spatialDiv b x) :
    ∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ ≤ (B / 2) * ∫ x in Ω, (w x) ^ 2 := by
  rw [setIntegral_mul_inner_spatialGrad_eq_neg_half_spatialDiv_mul_sq hΩ hw_cont hw_zero hw_diff
    hw_grad hb_diff hb_lp hdivb_lp]
  have hw2_lp : MemLp (fun x ↦ (w x) ^ 2) 2 (volume.restrict Ω) :=
    (hw_cont.pow 2).memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure 2
  have hw2_inf : MemLp (fun x ↦ (w x) ^ 2) ∞ (volume.restrict Ω) :=
    (hw_cont.pow 2).memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure ∞
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hint_w2 : Integrable (fun x ↦ (w x) ^ 2) (volume.restrict Ω) :=
    hw2_lp.integrable one_le_two
  have hint_div : Integrable (fun x ↦ spatialDiv b x * (w x) ^ 2) (volume.restrict Ω) :=
    ((hdivb_lp.integrable one_le_two).smul_of_top_left hw2_inf).congr
      (.of_forall fun x ↦ by change spatialDiv b x * (w x) ^ 2 = spatialDiv b x * (w x) ^ 2; rfl)
  have hge : (-B) * ∫ x in Ω, (w x) ^ 2 ≤ ∫ x in Ω, spatialDiv b x * (w x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_w2.const_mul (-B)) hint_div ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (hdivb_ge x hx) (sq_nonneg (w x))
  linarith

/-- **Symmetric divergence advection bound**: if `|spatialDiv b x| ≤ B` for all `x ∈ Ω` and `b` is
$C^1$ on `Ω` with `MemLp b 2 (volume.restrict Ω)`, then `MemLp (spatialDiv b) 2` holds
automatically on bounded `Ω` and
`∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ ≤ (B / 2) * ∫ x in Ω, (w x) ^ 2`. -/
theorem setIntegral_mul_inner_spatialGrad_le_of_abs_spatialDiv_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0)
    (hw_diff : ContDiffOn ℝ 1 w Ω)
    (hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_lp : MemLp b 2 (volume.restrict Ω))
    (hdivb_abs : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |spatialDiv b x| ≤ B) :
    ∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ ≤ (B / 2) * ∫ x in Ω, (w x) ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hdiv_cont : ContinuousOn (spatialDiv b) Ω := by
    rw [funext fun x ↦ spatialDiv_def b x]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hbi : ContDiffOn ℝ 1 (fun y ↦ b y i) Ω :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hb_diff
    exact (ContDiffOn.partialDeriv hbi Ω.isOpen (m := 0) (by norm_num) i).continuousOn
  have hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω) := by
    refine MemLp.of_bound (hdiv_cont.aestronglyMeasurable Ω.isOpen.measurableSet) B ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hdivb_abs x hx
  exact setIntegral_mul_inner_spatialGrad_le_of_neg_le_spatialDiv hΩ hw_cont hw_zero hw_diff
    hw_grad hb_diff hb_lp hdivb_lp fun x hx ↦ neg_le_of_abs_le (hdivb_abs x hx)

end DiffusionAndAdvection

/-! ### Divergence-Form Semilinear Spatial Parabolic Operator and Dissipative $L^2$ Pairing -/

section SemilinearParabolic

variable {d : ℕ}

/-- The divergence-form semilinear spatial parabolic operator
`spatialDiv (y ↦ A y (spatialGrad u y)) x + ⟪b x, spatialGrad u x⟫_ℝ + f x (u x)`. -/
def semilinearParabolicOp
    (A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  spatialDiv (fun y ↦ A y (spatialGrad u y)) x + ⟪b x, spatialGrad u x⟫_ℝ + f x (u x)

theorem semilinearParabolicOp_def
    (A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    semilinearParabolicOp A b f u = fun x ↦
      spatialDiv (fun y ↦ A y (spatialGrad u y)) x + ⟪b x, spatialGrad u x⟫_ℝ + f x (u x) := rfl

@[simp, grind =]
theorem semilinearParabolicOp_apply
    (A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    semilinearParabolicOp A b f u x =
      spatialDiv (fun y ↦ A y (spatialGrad u y)) x + ⟪b x, spatialGrad u x⟫_ℝ + f x (u x) := rfl

private lemma spatialGrad_sub_on_open {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    spatialGrad (fun y ↦ u y - v y) x = spatialGrad u x - spatialGrad v x := by
  ext i
  have hux : DifferentiableAt ℝ u x :=
    (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hvx : DifferentiableAt ℝ v x :=
    (hv.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  rw [spatialGrad_apply, PiLp.sub_apply, spatialGrad_apply, spatialGrad_apply,
    partialDeriv_sub i hux hvx]

/-- **Dissipative $L^2(\Omega)$ difference pairing inequality** for `semilinearParabolicOp` on an
arbitrary bounded open set `Ω` for two functions `u, v` agreeing on `frontier Ω`, under uniform
ellipticity `lam ≥ 0`, one-sided compressibility `-B ≤ spatialDiv b`, Poincaré constant `C_p > 0`,
and one-sided reaction monotonicity
`(u x - v x) * (f x (u x) - f x (v x)) ≤ L_f * (u x - v x) ^ 2`. -/
theorem setIntegral_sub_mul_semilinearParabolicOp_sub_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {lam B C_p L_f : ℝ} (hlam : 0 ≤ lam) (hCp : 0 < C_p)
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_lp : MemLp b 2 (volume.restrict Ω))
    (hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω))
    (hdivb_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -B ≤ spatialDiv b x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv_cont : ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = v x)
    (hu_diff : ContDiffOn ℝ 1 u Ω) (hv_diff : ContDiffOn ℝ 1 v Ω)
    (hu_grad : MemLp (spatialGrad u) 2 (volume.restrict Ω))
    (hv_grad : MemLp (spatialGrad v) 2 (volume.restrict Ω))
    (hAu_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad u y)) Ω)
    (hAv_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad v y)) Ω)
    (hAu_lp : MemLp (fun y ↦ A y (spatialGrad u y)) 2 (volume.restrict Ω))
    (hAv_lp : MemLp (fun y ↦ A y (spatialGrad v y)) 2 (volume.restrict Ω))
    (hdivAu_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad u y))) 2 (volume.restrict Ω))
    (hdivAv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad v y))) 2 (volume.restrict Ω))
    (hpoinc : ∫ x in Ω, (u x - v x) ^ 2 ≤
      C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u y - v y) x‖ ^ 2)
    (hf_int : IntegrableOn (fun x ↦ (u x - v x) * (f x (u x) - f x (v x))) Ω volume)
    (hf_mono : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (u x - v x) * (f x (u x) - f x (v x)) ≤ L_f * (u x - v x) ^ 2) :
    ∫ x in Ω, (u x - v x) *
        (semilinearParabolicOp A b f u x - semilinearParabolicOp A b f v x) ≤
      (L_f + B / 2 - lam / C_p) * ∫ x in Ω, (u x - v x) ^ 2 := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u y - v y
  have hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hu_cont.sub hv_cont
  have hw_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), w x = 0 := fun x hx ↦
    sub_eq_zero.mpr (hbc x hx)
  have hw_diff : ContDiffOn ℝ 1 w Ω := hu_diff.sub hv_diff
  have hw_grad_eq : EqOn (spatialGrad w) (fun y ↦ spatialGrad u y - spatialGrad v y) Ω :=
    fun y hy ↦ spatialGrad_sub_on_open hu_diff hv_diff hy
  have hw_grad_ae : spatialGrad w =ᵐ[volume.restrict Ω]
      fun y ↦ spatialGrad u y - spatialGrad v y :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hw_grad_eq hy
  have hw_grad : MemLp (spatialGrad w) 2 (volume.restrict Ω) :=
    (hu_grad.sub hv_grad).ae_eq hw_grad_ae.symm
  have hflux_eq : EqOn (fun y ↦ A y (spatialGrad w y))
      (fun y ↦ A y (spatialGrad u y) - A y (spatialGrad v y)) Ω := fun y hy ↦ by
    change A y (spatialGrad w y) = A y (spatialGrad u y) - A y (spatialGrad v y)
    rw [hw_grad_eq hy, map_sub]
  have hflux_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad w y)) Ω :=
    (hAu_diff.sub hAv_diff).congr hflux_eq
  have hflux_lp : MemLp (fun y ↦ A y (spatialGrad w y)) 2 (volume.restrict Ω) :=
    (hAu_lp.sub hAv_lp).ae_eq ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦
      (hflux_eq hy).symm)
  have hdiv_eq : EqOn (spatialDiv (fun y ↦ A y (spatialGrad w y)))
      (fun y ↦ spatialDiv (fun z ↦ A z (spatialGrad u z)) y -
        spatialDiv (fun z ↦ A z (spatialGrad v z)) y) Ω := fun x hx ↦ by
    change spatialDiv (fun y ↦ A y (spatialGrad w y)) x =
      spatialDiv (fun z ↦ A z (spatialGrad u z)) x -
        spatialDiv (fun z ↦ A z (spatialGrad v z)) x
    rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnhds : (fun y ↦ A y (spatialGrad w y) i) =ᶠ[𝓝 x]
        fun y ↦ A y (spatialGrad u y) i - A y (spatialGrad v y) i := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      have hy' : A y (spatialGrad w y) = A y (spatialGrad u y) - A y (spatialGrad v y) :=
        hflux_eq hy
      rw [hy', PiLp.sub_apply]
    have hAui : DifferentiableAt ℝ (fun y ↦ A y (spatialGrad u y) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        ((hAu_diff.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx))
    have hAvi : DifferentiableAt ℝ (fun y ↦ A y (spatialGrad v y) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        ((hAv_diff.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx))
    rw [partialDeriv_congr_nhds i hnhds, partialDeriv_sub i hAui hAvi]
  have hdiv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad w y))) 2 (volume.restrict Ω) :=
    (hdivAu_lp.sub hdivAv_lp).ae_eq
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ (hdiv_eq hy).symm)
  have hw_lp : MemLp w 2 (volume.restrict Ω) :=
    hw_cont.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure 2
  have hw_inf : MemLp w ∞ (volume.restrict Ω) :=
    hw_cont.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure ∞
  have hint_diff : Integrable (fun x ↦ w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x)
      (volume.restrict Ω) :=
    hw_lp.integrable_mul hdiv_lp
  have hint_adv : Integrable (fun x ↦ w x * ⟪b x, spatialGrad w x⟫_ℝ) (volume.restrict Ω) := by
    have hinner : Integrable (fun x ↦ ⟪b x, spatialGrad w x⟫_ℝ) (volume.restrict Ω) :=
      MeasureTheory.memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1 hb_lp hw_grad
    exact (hinner.smul_of_top_left hw_inf).congr (.of_forall fun x ↦ mul_comm _ _)
  have hint_w2 : Integrable (fun x ↦ (w x) ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hw_lp.aestronglyMeasurable).mp hw_lp |>.congr
      (.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hsplit : ∫ x in Ω, (u x - v x) *
      (semilinearParabolicOp A b f u x - semilinearParabolicOp A b f v x) =
      (∫ x in Ω, w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x) +
      (∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ) +
      ∫ x in Ω, w x * (f x (u x) - f x (v x)) := by
    have hint_sum : Integrable (fun x ↦
        w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x + w x * ⟪b x, spatialGrad w x⟫_ℝ)
        (volume.restrict Ω) := hint_diff.add hint_adv
    have hadd1 : (∫ x in Ω, w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x) +
        (∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ) =
        ∫ x in Ω, (w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x +
          w x * ⟪b x, spatialGrad w x⟫_ℝ) :=
      (integral_add hint_diff hint_adv).symm
    have hadd2 : (∫ x in Ω, (w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x +
          w x * ⟪b x, spatialGrad w x⟫_ℝ)) +
        ∫ x in Ω, w x * (f x (u x) - f x (v x)) =
        ∫ x in Ω, (w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x +
          w x * ⟪b x, spatialGrad w x⟫_ℝ + w x * (f x (u x) - f x (v x))) :=
      (integral_add hint_sum hf_int).symm
    rw [hadd1, hadd2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp only [semilinearParabolicOp_apply]
    have hinner_sub : ⟪b x, spatialGrad u x⟫_ℝ - ⟪b x, spatialGrad v x⟫_ℝ =
        ⟪b x, spatialGrad w x⟫_ℝ := by
      rw [hw_grad_eq hx, inner_sub_right]
    have hdiv_sub : spatialDiv (fun y ↦ A y (spatialGrad u y)) x -
        spatialDiv (fun y ↦ A y (spatialGrad v y)) x =
        spatialDiv (fun y ↦ A y (spatialGrad w y)) x := (hdiv_eq hx).symm
    dsimp only [w] at hinner_sub hdiv_sub ⊢
    linear_combination (u x - v x) * hdiv_sub + (u x - v x) * hinner_sub
  have h1 := setIntegral_mul_spatialDiv_apply_spatialGrad_le_neg_div_mul_sq hΩ hlam hCp hellip
    hw_cont hw_zero hw_diff hw_grad hflux_diff hflux_lp hdiv_lp hpoinc
  have h2 := setIntegral_mul_inner_spatialGrad_le_of_neg_le_spatialDiv hΩ hw_cont hw_zero hw_diff
    hw_grad hb_diff hb_lp hdivb_lp hdivb_ge
  have h3 : ∫ x in Ω, w x * (f x (u x) - f x (v x)) ≤ L_f * ∫ x in Ω, (w x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae hf_int (hint_w2.const_mul L_f) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hf_mono x hx
  rw [hsplit]
  calc (∫ x in Ω, w x * spatialDiv (fun y ↦ A y (spatialGrad w y)) x) +
        (∫ x in Ω, w x * ⟪b x, spatialGrad w x⟫_ℝ) +
        ∫ x in Ω, w x * (f x (u x) - f x (v x))
      ≤ -(lam / C_p) * (∫ x in Ω, (w x) ^ 2) + (B / 2) * (∫ x in Ω, (w x) ^ 2) +
          L_f * ∫ x in Ω, (w x) ^ 2 := by linarith
    _ = (L_f + B / 2 - lam / C_p) * ∫ x in Ω, (u x - v x) ^ 2 := by ring

/-- Specialization of `PDE.setIntegral_sub_mul_semilinearParabolicOp_sub_le` when
`(x, r) ↦ f x r` is continuous on `closure Ω × ℝ` and one-sided monotone in `r` (covering
polynomial reactions such as Allen–Cahn `r - r^3` without global Lipschitz assumptions). -/
theorem setIntegral_sub_mul_semilinearParabolicOp_sub_le_of_continuousOn
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {lam B C_p L_f : ℝ} (hlam : 0 ≤ lam) (hCp : 0 < C_p)
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_lp : MemLp b 2 (volume.restrict Ω))
    (hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω))
    (hdivb_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -B ≤ spatialDiv b x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv_cont : ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = v x)
    (hu_diff : ContDiffOn ℝ 1 u Ω) (hv_diff : ContDiffOn ℝ 1 v Ω)
    (hu_grad : MemLp (spatialGrad u) 2 (volume.restrict Ω))
    (hv_grad : MemLp (spatialGrad v) 2 (volume.restrict Ω))
    (hAu_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad u y)) Ω)
    (hAv_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad v y)) Ω)
    (hAu_lp : MemLp (fun y ↦ A y (spatialGrad u y)) 2 (volume.restrict Ω))
    (hAv_lp : MemLp (fun y ↦ A y (spatialGrad v y)) 2 (volume.restrict Ω))
    (hdivAu_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad u y))) 2 (volume.restrict Ω))
    (hdivAv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad v y))) 2 (volume.restrict Ω))
    (hpoinc : ∫ x in Ω, (u x - v x) ^ 2 ≤
      C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u y - v y) x‖ ^ 2)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ univ))
    (hf_mono : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ r₁ r₂ : ℝ,
      (r₁ - r₂) * (f x r₁ - f x r₂) ≤ L_f * (r₁ - r₂) ^ 2) :
    ∫ x in Ω, (u x - v x) *
        (semilinearParabolicOp A b f u x - semilinearParabolicOp A b f v x) ≤
      (L_f + B / 2 - lam / C_p) * ∫ x in Ω, (u x - v x) ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hfu_cont : ContinuousOn (fun x ↦ f x (u x))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hf_cont.comp (continuousOn_id.prodMk hu_cont) fun x hx ↦ ⟨hx, trivial⟩
  have hfv_cont : ContinuousOn (fun x ↦ f x (v x))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hf_cont.comp (continuousOn_id.prodMk hv_cont) fun x hx ↦ ⟨hx, trivial⟩
  have hf_int : IntegrableOn (fun x ↦ (u x - v x) * (f x (u x) - f x (v x))) Ω volume :=
    (((hu_cont.sub hv_cont).mul (hfu_cont.sub hfv_cont)).memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 1).integrable le_rfl
  exact setIntegral_sub_mul_semilinearParabolicOp_sub_le hΩ hlam hCp hellip hb_diff hb_lp
    hdivb_lp hdivb_ge hu_cont hv_cont hbc hu_diff hv_diff hu_grad hv_grad hAu_diff hAv_diff
    hAu_lp hAv_lp hdivAu_lp hdivAv_lp hpoinc hf_int fun x hx ↦ hf_mono x hx (u x) (v x)

/-- **Lipschitz reaction corollary** for `semilinearParabolicOp`: if
`|f x r₁ - f x r₂| ≤ L_f * |r₁ - r₂|` for all `x ∈ Ω` and `r₁, r₂ : ℝ` (with measurable difference
`x ↦ f x (u x) - f x (v x)` on `Ω`), both integrability and one-sided monotonicity hold
automatically. -/
theorem setIntegral_sub_mul_semilinearParabolicOp_sub_le_of_lipschitz
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {lam B C_p L_f : ℝ} (hlam : 0 ≤ lam) (hCp : 0 < C_p)
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_lp : MemLp b 2 (volume.restrict Ω))
    (hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω))
    (hdivb_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -B ≤ spatialDiv b x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv_cont : ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = v x)
    (hu_diff : ContDiffOn ℝ 1 u Ω) (hv_diff : ContDiffOn ℝ 1 v Ω)
    (hu_grad : MemLp (spatialGrad u) 2 (volume.restrict Ω))
    (hv_grad : MemLp (spatialGrad v) 2 (volume.restrict Ω))
    (hAu_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad u y)) Ω)
    (hAv_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad v y)) Ω)
    (hAu_lp : MemLp (fun y ↦ A y (spatialGrad u y)) 2 (volume.restrict Ω))
    (hAv_lp : MemLp (fun y ↦ A y (spatialGrad v y)) 2 (volume.restrict Ω))
    (hdivAu_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad u y))) 2 (volume.restrict Ω))
    (hdivAv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad v y))) 2 (volume.restrict Ω))
    (hpoinc : ∫ x in Ω, (u x - v x) ^ 2 ≤
      C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u y - v y) x‖ ^ 2)
    (hf_meas : AEStronglyMeasurable (fun x ↦ f x (u x) - f x (v x)) (volume.restrict Ω))
    (hf_lip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ r₁ r₂ : ℝ,
      |f x r₁ - f x r₂| ≤ L_f * |r₁ - r₂|) :
    ∫ x in Ω, (u x - v x) *
        (semilinearParabolicOp A b f u x - semilinearParabolicOp A b f v x) ≤
      (L_f + B / 2 - lam / C_p) * ∫ x in Ω, (u x - v x) ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hw2_int : Integrable (fun x ↦ (u x - v x) ^ 2) (volume.restrict Ω) :=
    (((hu_cont.sub hv_cont).pow 2).memLp_restrict_of_subset_isCompact hΩ.isCompact_closure
      Ω.isOpen.measurableSet subset_closure 1).integrable le_rfl
  have hw_meas : AEStronglyMeasurable (fun x ↦ u x - v x) (volume.restrict Ω) :=
    ((hu_cont.sub hv_cont).mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
  have hf_int : IntegrableOn (fun x ↦ (u x - v x) * (f x (u x) - f x (v x))) Ω volume := by
    refine Integrable.mono' (hw2_int.const_mul |L_f|) (hw_meas.mul hf_meas) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |u x - v x| * |f x (u x) - f x (v x)|
        ≤ |u x - v x| * (L_f * |u x - v x|) :=
          mul_le_mul_of_nonneg_left (hf_lip x hx (u x) (v x)) (abs_nonneg _)
      _ ≤ |u x - v x| * (|L_f| * |u x - v x|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_abs_self L_f) (abs_nonneg _)) (abs_nonneg _)
      _ = |L_f| * (u x - v x) ^ 2 := by rw [← sq_abs (u x - v x)]; ring
  have hf_mono : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (u x - v x) * (f x (u x) - f x (v x)) ≤ L_f * (u x - v x) ^ 2 := fun x hx ↦ by
    calc (u x - v x) * (f x (u x) - f x (v x))
        ≤ |(u x - v x) * (f x (u x) - f x (v x))| := le_abs_self _
      _ = |u x - v x| * |f x (u x) - f x (v x)| := abs_mul _ _
      _ ≤ |u x - v x| * (L_f * |u x - v x|) :=
          mul_le_mul_of_nonneg_left (hf_lip x hx (u x) (v x)) (abs_nonneg _)
      _ = L_f * (u x - v x) ^ 2 := by rw [← sq_abs (u x - v x)]; ring
  exact setIntegral_sub_mul_semilinearParabolicOp_sub_le hΩ hlam hCp hellip hb_diff hb_lp
    hdivb_lp hdivb_ge hu_cont hv_cont hbc hu_diff hv_diff hu_grad hv_grad hAu_diff hAv_diff
    hAu_lp hAv_lp hdivAu_lp hdivAv_lp hpoinc hf_int hf_mono

/-- **Steady-state Dirichlet uniqueness** in the strictly dissipative regime
`L_f + B / 2 < lam / C_p`: if `u` and `v` agree on `frontier Ω` and
`semilinearParabolicOp A b f u = semilinearParabolicOp A b f v` on `Ω`, then `u = v` on
`closure Ω`. -/
theorem eqOn_closure_of_semilinearParabolicOp_eqOn
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {A : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {lam B C_p L_f : ℝ} (hlam : 0 ≤ lam) (hCp : 0 < C_p)
    (hdiss : L_f + B / 2 < lam / C_p)
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_lp : MemLp b 2 (volume.restrict Ω))
    (hdivb_lp : MemLp (spatialDiv b) 2 (volume.restrict Ω))
    (hdivb_ge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -B ≤ spatialDiv b x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv_cont : ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = v x)
    (hu_diff : ContDiffOn ℝ 1 u Ω) (hv_diff : ContDiffOn ℝ 1 v Ω)
    (hu_grad : MemLp (spatialGrad u) 2 (volume.restrict Ω))
    (hv_grad : MemLp (spatialGrad v) 2 (volume.restrict Ω))
    (hAu_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad u y)) Ω)
    (hAv_diff : ContDiffOn ℝ 1 (fun y ↦ A y (spatialGrad v y)) Ω)
    (hAu_lp : MemLp (fun y ↦ A y (spatialGrad u y)) 2 (volume.restrict Ω))
    (hAv_lp : MemLp (fun y ↦ A y (spatialGrad v y)) 2 (volume.restrict Ω))
    (hdivAu_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad u y))) 2 (volume.restrict Ω))
    (hdivAv_lp : MemLp (spatialDiv (fun y ↦ A y (spatialGrad v y))) 2 (volume.restrict Ω))
    (hpoinc : ∫ x in Ω, (u x - v x) ^ 2 ≤
      C_p * ∫ x in Ω, ‖spatialGrad (fun y ↦ u y - v y) x‖ ^ 2)
    (hf_int : IntegrableOn (fun x ↦ (u x - v x) * (f x (u x) - f x (v x))) Ω volume)
    (hf_mono : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (u x - v x) * (f x (u x) - f x (v x)) ≤ L_f * (u x - v x) ^ 2)
    (heq : EqOn (semilinearParabolicOp A b f u) (semilinearParabolicOp A b f v) Ω) :
    EqOn u v (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hpair := setIntegral_sub_mul_semilinearParabolicOp_sub_le hΩ hlam hCp hellip hb_diff hb_lp
    hdivb_lp hdivb_ge hu_cont hv_cont hbc hu_diff hv_diff hu_grad hv_grad hAu_diff hAv_diff
    hAu_lp hAv_lp hdivAu_lp hdivAv_lp hpoinc hf_int hf_mono
  have hlhs0 : ∫ x in Ω, (u x - v x) *
      (semilinearParabolicOp A b f u x - semilinearParabolicOp A b f v x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    change (u x - v x) *
      (semilinearParabolicOp A b f u x - semilinearParabolicOp A b f v x) = 0
    rw [heq hx, sub_self, mul_zero]
  rw [hlhs0] at hpair
  have hnonneg : 0 ≤ ∫ x in Ω, (u x - v x) ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg (u x - v x)
  have hint0 : ∫ x in Ω, (u x - v x) ^ 2 = 0 := by nlinarith
  have hw2_int : Integrable (fun x ↦ (u x - v x) ^ 2) (volume.restrict Ω) :=
    (((hu_cont.sub hv_cont).pow 2).memLp_restrict_of_subset_isCompact hΩ.isCompact_closure
      Ω.isOpen.measurableSet subset_closure 1).integrable le_rfl
  have hae0 : ∀ᵐ x ∂volume.restrict Ω, (u x - v x) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ sq_nonneg _) hw2_int).mp hint0
  have heq_open : EqOn u v Ω := by
    intro x hx
    by_contra hne
    have hcont_sub : ContinuousOn (fun y ↦ u y - v y) Ω :=
      (hu_cont.sub hv_cont).mono subset_closure
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | u y - v y ≠ 0}
    have hU_open : IsOpen U := by
      have hpre := hcont_sub.isOpen_inter_preimage Ω.isOpen (isOpen_ne (x := (0 : ℝ)))
      simpa only [U, preimage, inter_def, mem_ofPred_eq] using hpre
    have hxU : x ∈ U := ⟨hx, sub_ne_zero.mpr hne⟩
    have hpos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
    have hzero : volume U = 0 := by
      have hsub : U ⊆ {y | ¬(u y - v y) ^ 2 = 0} ∩ Ω := fun y ⟨hyΩ, hyne⟩ ↦
        ⟨pow_ne_zero 2 hyne, hyΩ⟩
      have hm : NullMeasurableSet {y | ¬(u y - v y) ^ 2 = 0} (volume.restrict (Ω : Set _)) :=
        NullMeasurableSet.of_null (ae_iff.mp hae0)
      have hnull : volume ({y | ¬(u y - v y) ^ 2 = 0} ∩ Ω) = 0 := by
        rw [← Measure.restrict_apply₀ hm, ← ae_iff]
        exact hae0
      exact measure_mono_null hsub hnull
    exact hpos.ne' hzero
  intro x hx
  rw [closure_eq_interior_union_frontier, Ω.isOpen.interior_eq] at hx
  rcases hx with hxΩ | hxfr
  · exact heq_open hxΩ
  · exact hbc x hxfr

end SemilinearParabolic

/-! ### Non-Vacuity and Boundary-Condition Sharpness Witnesses on $(0, 1)$ -/

section Witnesses

private lemma volume_unitOpenBox_fin1 :
    volume (openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
  have hpre : e ⁻¹' (univ.pi fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1) =
      (openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x
    simp [e, coe_openBox]
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp

/-- **Positive Dirichlet Green–Poincaré witness** on the unit interval box
`Q₁ = openBox 0 1 ⊆ EuclideanSpace ℝ (Fin 1)`: the fundamental normalized sine mode
`φ₁(x) = √2 sin(π x₀)` has unit $L^2(Q_1)$ norm and exact Dirichlet energy
`∫ x in Q₁, ‖spatialGrad φ₁ x‖ ^ 2 = π ^ 2` (so `∫ φ₁^2 = 1 ≤ (1 - 0)^2 * π^2`). -/
theorem setIntegral_norm_spatialGrad_sq_normalizedBoxSineMode_one :
    let Q₁ := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let φ₁ := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    (∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), φ₁ x ^ 2 = 1) ∧
      (∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), ‖spatialGrad φ₁ x‖ ^ 2 = π ^ 2) := by
  intro Q₁ φ₁
  have hab : ∀ i : Fin 1, (0 : Fin 1 → ℝ) i < (fun _ : Fin 1 ↦ (1 : ℝ)) i := fun _ ↦ zero_lt_one
  have hk : ∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℕ)) i := fun _ ↦ zero_lt_one
  have hsq : ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), φ₁ x ^ 2 = 1 :=
    setIntegral_sq_normalizedBoxSineMode hab hk
  have hsmooth : ContDiff ℝ ⊤ φ₁ := contDiff_normalizedBoxSineMode _ _ _
  have hgrad_smooth : ContDiff ℝ ⊤ (spatialGrad φ₁) := by
    rw [funext (spatialGrad_eq_gradient φ₁)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.contDiff.comp
      (hsmooth.fderiv_right le_top)
  have hQ_bdd : IsBounded (Q₁ : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_openBox _ _
  have hgrad_lp : MemLp (spatialGrad φ₁) 2 (volume.restrict Q₁) :=
    hgrad_smooth.continuous.continuousOn.memLp_restrict_of_subset_isCompact hQ_bdd.isCompact_closure
      Q₁.isOpen.measurableSet subset_closure 2
  have hdiv_eq : ∀ x, spatialDiv (spatialGrad φ₁) x = -π ^ 2 * φ₁ x := fun x ↦ by
    rw [spatialDiv_spatialGrad ((hsmooth.of_le le_top : ContDiff ℝ 2 φ₁).contDiffAt),
      laplacian_normalizedBoxSineMode]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Nat.cast_one, one_mul, Pi.zero_apply,
      sub_zero, div_one, Finset.sum_singleton]
    rfl
  have hdiv_lp : MemLp (spatialDiv (spatialGrad φ₁)) 2 (volume.restrict Q₁) := by
    rw [funext hdiv_eq]
    exact (hsmooth.continuous.const_mul (-π ^ 2)).continuousOn.memLp_restrict_of_subset_isCompact
      hQ_bdd.isCompact_closure Q₁.isOpen.measurableSet subset_closure 2
  have hibp := setIntegral_mul_spatialDiv_eq_neg_setIntegral_inner_spatialGrad hQ_bdd
    hsmooth.continuous.continuousOn (fun x hx ↦ normalizedBoxSineMode_eq_zero_on_frontier hab _ hx)
    (hsmooth.of_le le_top).contDiffOn hgrad_lp (hgrad_smooth.of_le le_top).contDiffOn hgrad_lp
    hdiv_lp
  refine ⟨hsq, ?_⟩
  have hnorm_inner : ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), ‖spatialGrad φ₁ x‖ ^ 2 =
      ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), ⟪spatialGrad φ₁ x, spatialGrad φ₁ x⟫_ℝ :=
    integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
  have hdiv_int : ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))),
      φ₁ x * spatialDiv (spatialGrad φ₁) x = -π ^ 2 := by
    have heq : (fun x ↦ φ₁ x * spatialDiv (spatialGrad φ₁) x) = fun x ↦ -π ^ 2 * φ₁ x ^ 2 := by
      ext x
      rw [hdiv_eq x]
      ring
    rw [heq, integral_const_mul, hsq, mul_one]
  rw [hnorm_inner]
  linarith

/-- **Active dissipative semilinear parabolic witness** on `Q₁ = openBox 0 1 ⊆ ℝ¹`: for
`A = id`, `b = 0`, and reaction `f(x, r) = r` (`lam = 1`, `B = 0`, `L_f = 1`, `C_p = 1`), the
fundamental sine mode `φ₁` satisfies
`∫ x in Q₁, φ₁ x * semilinearParabolicOp A 0 f φ₁ x = 1 - π ^ 2 < 0`. -/
theorem setIntegral_mul_semilinearParabolicOp_normalizedBoxSineMode_one_lt_zero :
    let Q₁ := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let φ₁ := normalizedBoxSineMode (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
    let A : EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))),
        φ₁ x * semilinearParabolicOp A 0 (fun _ r ↦ r) φ₁ x = 1 - π ^ 2 ∧
      1 - π ^ 2 < 0 := by
  intro Q₁ φ₁ A
  have hsq : ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), φ₁ x ^ 2 = 1 :=
    (setIntegral_norm_spatialGrad_sq_normalizedBoxSineMode_one).1
  have hsmooth : ContDiff ℝ ⊤ φ₁ := contDiff_normalizedBoxSineMode _ _ _
  have hop : ∀ x, φ₁ x * semilinearParabolicOp A 0 (fun _ r ↦ r) φ₁ x =
      (1 - π ^ 2) * φ₁ x ^ 2 := fun x ↦ by
    simp only [semilinearParabolicOp_apply, A, ContinuousLinearMap.id_apply, Pi.zero_apply,
      inner_zero_left, add_zero]
    rw [spatialDiv_spatialGrad ((hsmooth.of_le le_top : ContDiff ℝ 2 φ₁).contDiffAt),
      laplacian_normalizedBoxSineMode]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Nat.cast_one, one_mul, Pi.zero_apply,
      sub_zero, div_one, Finset.sum_singleton]
    dsimp only [φ₁]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hop]
    rw [integral_const_mul, hsq, mul_one]
  · have hpi : 3 < π := Real.pi_gt_three
    nlinarith

/-- **Sharpness of the homogeneous frontier condition in Dirichlet Poincaré**: the smooth constant
function `w = 1` on `Q₁ = openBox 0 1 ⊆ EuclideanSpace ℝ (Fin 1)` satisfies `spatialGrad w = 0`
and `∫ x in Q₁, (w x) ^ 2 = 1`, refuting `∫ w^2 ≤ C_p * ∫ ‖spatialGrad w‖^2` for every `C_p : ℝ`
when `w = 0` on `frontier Ω` is omitted. -/
theorem not_exists_poincare_const_one_openBox :
    let Q₁ := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    ContinuousOn w (closure (Q₁ : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      ContDiffOn ℝ 1 w Q₁ ∧
      MemLp (spatialGrad w) 2 (volume.restrict Q₁) ∧
      ¬∃ C_p : ℝ,
        ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), (w x) ^ 2 ≤
          C_p * ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), ‖spatialGrad w x‖ ^ 2 := by
  intro Q₁ w
  have hgrad0 : spatialGrad w = 0 := by
    ext x i
    simp [w, spatialGrad_apply]
  refine ⟨continuousOn_const, contDiffOn_const, by rw [hgrad0]; exact MemLp.zero, ?_⟩
  rintro ⟨C_p, hle⟩
  have hgrad_int : ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), ‖spatialGrad w x‖ ^ 2 = 0 := by
    simp [hgrad0]
  have hval_int : ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), (w x) ^ 2 = 1 := by
    simp only [w, one_pow, setIntegral_const, Measure.real, Q₁, volume_unitOpenBox_fin1,
      ENNReal.toReal_one, smul_eq_mul, mul_one]
  rw [hval_int, hgrad_int, mul_zero] at hle
  linarith

/-- **Sharpness of the homogeneous frontier condition in Green–divergence pairing**: on
`Q₁ = openBox 0 1 ⊆ EuclideanSpace ℝ (Fin 1)`, taking `w = 1` and `g = id` gives
`∫ x in Q₁, w x * spatialDiv g x = 1 ≠ 0 = -∫ x in Q₁, ⟪spatialGrad w x, g x⟫_ℝ`. -/
theorem setIntegral_const_one_mul_spatialDiv_id_ne_neg_inner_openBox :
    let Q₁ := openBox (0 : Fin 1 → ℝ) (fun _ ↦ 1)
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), w x * spatialDiv g x ≠
      -∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), ⟪spatialGrad w x, g x⟫_ℝ := by
  intro Q₁ w g
  have hgrad0 : spatialGrad w = 0 := by
    ext x i
    simp [w, spatialGrad_apply]
  have hdiv1 : ∀ x : EuclideanSpace ℝ (Fin 1), spatialDiv g x = 1 := fun x ↦ by
    rw [spatialDiv_eq_trace_fderiv differentiableAt_id, fderiv_id]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1)) LinearMap.id = 1
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  have hL : ∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), w x * spatialDiv g x = 1 := by
    simp only [w, hdiv1, mul_one, setIntegral_const, Measure.real, Q₁, volume_unitOpenBox_fin1,
      ENNReal.toReal_one, smul_eq_mul]
  have hR : -∫ x in (Q₁ : Set (EuclideanSpace ℝ (Fin 1))), ⟪spatialGrad w x, g x⟫_ℝ = 0 := by
    simp [hgrad0]
  rw [hL, hR]
  exact one_ne_zero

end Witnesses

end PDE
