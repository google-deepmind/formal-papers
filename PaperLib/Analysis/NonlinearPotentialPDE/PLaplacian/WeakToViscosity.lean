module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow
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
# Unconditional Weak-to-Viscosity Equivalence for the Superquadratic `p`-Laplacian

For every finite exponent `2 < p < ∞`, the vector `p`-Laplace nonlinearity
`J_p(ξ) = ‖ξ‖ ^ (p - 2) • ξ` is globally `C¹` on any real inner product space `E`, with vanishing
derivative at `0`. Consequently, for any `C²` test function `φ`, the flux `x ↦ J_p(∇φ(x))` is `C¹`
and its divergence equals the classical expanded `p`-Laplacian

`pLaplaceDiv p φ x = ‖∇φ(x)‖ ^ (p - 2) tr(D²φ(x)) + (p - 2) ‖∇φ(x)‖ ^ (p - 4) ⟪D²φ(x) ∇φ(x), ∇φ(x)⟫`

at every point `x` (including critical points `∇φ(x) = 0`), and integrates by parts against every
`w ∈ W^{1,p}_0(U)` on bounded subdomains `U` with `closure U ⊆ V`.

Using this integration-by-parts identity together with positive truncation in `W^{1,p}_0`, zero
extension, and monotonicity of `J_p`, we prove unconditionally that every continuous weak
supersolution (respectively subsolution) `u ∈ W^{1,p}(Ω)` of `-Δ_p u = g(u)` with continuous
reaction term `g` is a viscosity supersolution (respectively subsolution) in `Ω`.

## Main declarations

* `TauCeti.PDE.pLaplaceVecDeriv`, `TauCeti.PDE.hasFDerivAt_pLaplaceVec`,
  `TauCeti.PDE.fderiv_pLaplaceVec`, `TauCeti.PDE.contDiff_one_pLaplaceVec`.
* `TauCeti.PDE.pLaplaceDiv`, `TauCeti.PDE.pLaplaceDiv_add_const`, `TauCeti.PDE.pLaplaceDiv_neg`,
  `TauCeti.PDE.pLaplaceDiv_const`, `TauCeti.PDE.trace_fderiv_pLaplaceVec_comp_gradient`,
  `TauCeti.PDE.continuousAt_pLaplaceDiv`, `TauCeti.PDE.continuousOn_pLaplaceDiv`.
* `TauCeti.PDE.integral_inner_pLaplaceVec_gradient_eq_neg`.
* `TauCeti.PDE.IsWeakPLaplaceSubsolOn`, `TauCeti.PDE.IsWeakPLaplaceSupersolOn`,
  `TauCeti.PDE.IsWeakPLaplaceSolOn`, `TauCeti.PDE.isWeakPLaplaceSolOn_iff_sub_and_super`,
  `TauCeti.PDE.isWeakPLaplaceSubsolOn_neg_iff`, `TauCeti.PDE.isWeakPLaplaceSupersolOn_neg_iff`,
  `TauCeti.PDE.isWeakPLaplaceSolOn_neg_iff`.
* `TauCeti.PDE.isWeakPLaplaceSupersolOn_viscosity_of_eventually_continuousAt`,
  `TauCeti.PDE.isWeakPLaplaceSupersolOn_viscosity`,
  `TauCeti.PDE.isWeakPLaplaceSubsolOn_viscosity_of_eventually_continuousAt`,
  `TauCeti.PDE.isWeakPLaplaceSubsolOn_viscosity`.
* `TauCeti.PDE.exists_isWeakPLaplaceSolOn_witness`,
  `TauCeti.PDE.not_isWeakPLaplaceSupersolOn_zero_const_one`,
  `TauCeti.PDE.not_isWeakPLaplaceSubsolOn_zero_const_neg_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace TauCeti.PDE

/-! ### `C¹` regularity and divergence of the superquadratic `p`-Laplace flux -/

section VectorDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fréchet derivative of `pLaplaceVec p` at `ξ`, given by
`v ↦ ‖ξ‖ ^ (p - 2) • v + ((p - 2) * ‖ξ‖ ^ (p - 4) * ⟪ξ, v⟫) • ξ`. -/
def pLaplaceVecDeriv (p : ℝ) (ξ : E) : E →L[ℝ] E :=
  ‖ξ‖ ^ (p - 2) • ContinuousLinearMap.id ℝ E +
    ((p - 2) * ‖ξ‖ ^ (p - 4)) • (innerSL ℝ ξ).smulRight ξ

/-- Definitional unfolding of `pLaplaceVecDeriv p ξ`. -/
theorem pLaplaceVecDeriv_def (p : ℝ) (ξ : E) :
    pLaplaceVecDeriv p ξ =
      ‖ξ‖ ^ (p - 2) • ContinuousLinearMap.id ℝ E +
        ((p - 2) * ‖ξ‖ ^ (p - 4)) • (innerSL ℝ ξ).smulRight ξ := by rfl

/-- Pointwise evaluation of `pLaplaceVecDeriv p ξ` on a vector `v`. -/
@[simp, grind =] theorem pLaplaceVecDeriv_apply (p : ℝ) (ξ v : E) :
    pLaplaceVecDeriv p ξ v =
      ‖ξ‖ ^ (p - 2) • v + ((p - 2) * ‖ξ‖ ^ (p - 4) * ⟪ξ, v⟫_ℝ) • ξ := by
  simp only [pLaplaceVecDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- For `2 < p`, the Fréchet derivative `pLaplaceVecDeriv p` vanishes at `0`. -/
@[simp, grind =] theorem pLaplaceVecDeriv_zero {p : ℝ} (hp : 2 < p) :
    pLaplaceVecDeriv p (0 : E) = 0 := by
  ext v
  simp [pLaplaceVecDeriv_apply, Real.zero_rpow (sub_pos.mpr hp).ne']

/-- For `2 < p`, `pLaplaceVec p` is Fréchet differentiable at every `ξ : E` (including `ξ = 0`),
with derivative `pLaplaceVecDeriv p ξ`. -/
theorem hasFDerivAt_pLaplaceVec {p : ℝ} (hp : 2 < p) (ξ : E) :
    HasFDerivAt (pLaplaceVec p) (pLaplaceVecDeriv p ξ) ξ := by
  have hp1 : 1 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [pLaplaceVecDeriv_zero hp, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt (fun h : E ↦ ‖h‖ ^ (p - 2)) 0 :=
      continuousAt_id.norm.rpow_const (Or.inr hp2.le)
    have hlt : ∀ᶠ h : E in 𝓝 0, ‖h‖ ^ (p - 2) < c :=
      hcont.eventually (gt_mem_nhds (by simpa [Real.zero_rpow hp2.ne'] using hc))
    filter_upwards [hlt] with h hh
    simp only [zero_add, pLaplaceVec_zero, sub_zero, zero_apply, norm_pLaplaceVec hp1]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [Real.zero_rpow (sub_pos.mpr hp1).ne']
    · have hpow : ‖h‖ ^ (p - 1) = ‖h‖ ^ (p - 2) * ‖h‖ := by
        rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hh0) (p - 2)]; congr 1; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  · have hfun : pLaplaceVec p = (fun y : E ↦ ‖y‖ ^ (p - 2)) • (id : E → E) :=
      funext (pLaplaceVec_def p)
    rw [hfun]
    refine ((hasFDerivAt_norm_rpow_of_ne (p - 2) hξ).smul (hasFDerivAt_id ξ)).congr_fderiv ?_
    ext v
    simp only [pLaplaceVecDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
    rw [show p - 2 - 2 = p - 4 by ring]

/-- The Fréchet derivative of `pLaplaceVec p` equals `pLaplaceVecDeriv p` everywhere for `2 < p`. -/
theorem fderiv_pLaplaceVec {p : ℝ} (hp : 2 < p) (ξ : E) :
    fderiv ℝ (pLaplaceVec p) ξ = pLaplaceVecDeriv p ξ :=
  (hasFDerivAt_pLaplaceVec hp ξ).fderiv

private lemma norm_pLaplaceVecDeriv_le {p : ℝ} (hp : 2 < p) (ξ : E) :
    ‖pLaplaceVecDeriv p ξ‖ ≤ (p - 1) * ‖ξ‖ ^ (p - 2) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hp1 : 0 ≤ p - 1 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [pLaplaceVecDeriv_apply]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow hp2.ne']
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hpow : ‖ξ‖ ^ (p - 4) * ‖ξ‖ * ‖ξ‖ = ‖ξ‖ ^ (p - 2) := by
      rw [mul_assoc, ← sq, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_add hpos]
      congr 1; push_cast; ring
    have h1 : ‖‖ξ‖ ^ (p - 2) • v‖ = ‖ξ‖ ^ (p - 2) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    have h2 : ‖((p - 2) * ‖ξ‖ ^ (p - 4) * ⟪ξ, v⟫_ℝ) • ξ‖ ≤ (p - 2) * ‖ξ‖ ^ (p - 2) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp2,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      calc (p - 2) * ‖ξ‖ ^ (p - 4) * |⟪ξ, v⟫_ℝ| * ‖ξ‖
          ≤ (p - 2) * ‖ξ‖ ^ (p - 4) * (‖ξ‖ * ‖v‖) * ‖ξ‖ := by
              gcongr; exact abs_real_inner_le_norm ξ v
        _ = (p - 2) * (‖ξ‖ ^ (p - 4) * ‖ξ‖ * ‖ξ‖) * ‖v‖ := by ring
        _ = (p - 2) * ‖ξ‖ ^ (p - 2) * ‖v‖ := by rw [hpow]
    calc ‖‖ξ‖ ^ (p - 2) • v + ((p - 2) * ‖ξ‖ ^ (p - 4) * ⟪ξ, v⟫_ℝ) • ξ‖
        ≤ ‖‖ξ‖ ^ (p - 2) • v‖ + ‖((p - 2) * ‖ξ‖ ^ (p - 4) * ⟪ξ, v⟫_ℝ) • ξ‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ ^ (p - 2) * ‖v‖ + (p - 2) * ‖ξ‖ ^ (p - 2) * ‖v‖ := by linarith
      _ = (p - 1) * ‖ξ‖ ^ (p - 2) * ‖v‖ := by ring

/-- For `2 < p`, the vector `p`-Laplace nonlinearity `pLaplaceVec p : E → E` is globally `C¹`. -/
theorem contDiff_one_pLaplaceVec {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 1 (pLaplaceVec p : E → E) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun ξ ↦ (hasFDerivAt_pLaplaceVec hp ξ).differentiableAt, ?_⟩
  have heq : fderiv ℝ (pLaplaceVec p : E → E) = pLaplaceVecDeriv p :=
    funext (fderiv_pLaplaceVec hp)
  rw [heq, continuous_iff_continuousAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [ContinuousAt, pLaplaceVecDeriv_zero hp]
    refine squeeze_zero_norm (norm_pLaplaceVecDeriv_le hp) ?_
    have hcont : ContinuousAt (fun y : E ↦ (p - 1) * ‖y‖ ^ (p - 2)) 0 :=
      continuousAt_const.mul (continuousAt_id.norm.rpow_const (Or.inr hp2.le))
    simpa [Real.zero_rpow hp2.ne'] using hcont.tendsto
  · have h1 : ContinuousAt (fun y : E ↦ ‖y‖ ^ (p - 2) • ContinuousLinearMap.id ℝ E) ξ :=
      (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hξ))).smul continuousAt_const
    have h2 : ContinuousAt (fun y : E ↦ (p - 2) * ‖y‖ ^ (p - 4)) ξ :=
      continuousAt_const.mul (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hξ)))
    have h3 : ContinuousAt (fun y : E ↦ (innerSL ℝ y).smulRight y) ξ :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous.continuousAt.comp
        (ContinuousLinearMap.continuous (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).continuousAt).clm_apply
        continuousAt_id
    exact h1.add (h2.smul h3)

end VectorDerivative

/-! ### Classical expanded `p`-Laplacian and divergence identity -/

section ClassicalDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The classical expanded `p`-Laplacian of a function `φ : E → ℝ` at `x`:
`‖∇φ(x)‖ ^ (p - 2) * tr(D²φ(x)) + (p - 2) * ‖∇φ(x)‖ ^ (p - 4) * ⟪D²φ(x) ∇φ(x), ∇φ(x)⟫`. -/
def pLaplaceDiv (p : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  ‖∇ φ x‖ ^ (p - 2) * LinearMap.trace ℝ E (hessianOperator φ x) +
    (p - 2) * ‖∇ φ x‖ ^ (p - 4) * ⟪hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ

/-- Definitional unfolding of `pLaplaceDiv p φ x`. -/
theorem pLaplaceDiv_def (p : ℝ) (φ : E → ℝ) (x : E) :
    pLaplaceDiv p φ x =
      ‖∇ φ x‖ ^ (p - 2) * LinearMap.trace ℝ E (hessianOperator φ x) +
        (p - 2) * ‖∇ φ x‖ ^ (p - 4) * ⟪hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ := by rfl

/-- Adding a constant to `φ` does not change `pLaplaceDiv p φ`. -/
@[simp] theorem pLaplaceDiv_add_const (p : ℝ) (φ : E → ℝ) (c : ℝ) (x : E) :
    pLaplaceDiv p (fun y ↦ φ y + c) x = pLaplaceDiv p φ x := by
  have hgrad : ∇ (fun y ↦ φ y + c) = ∇ φ := by
    funext y; simp [gradient, fderiv_add_const]
  have hhess : hessianOperator (fun y ↦ φ y + c) x = hessianOperator φ x := by
    rw [← fderiv_gradient, ← fderiv_gradient, hgrad]
  simp only [pLaplaceDiv, hgrad, hhess]

/-- Negation oddness of `pLaplaceDiv`: `pLaplaceDiv p (-φ) x = -pLaplaceDiv p φ x`. -/
@[simp] theorem pLaplaceDiv_neg (p : ℝ) (φ : E → ℝ) (x : E) :
    pLaplaceDiv p (-φ) x = -pLaplaceDiv p φ x := by
  have hgrad : ∇ (-φ) = -∇ φ := by
    funext y
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (-φ) y) =
      -((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y))
    rw [fderiv_neg, map_neg]
  have hhess : hessianOperator (-φ) x = -hessianOperator φ x := by
    rw [← fderiv_gradient, ← fderiv_gradient, hgrad, fderiv_neg]
  have htr : LinearMap.trace ℝ E ((-hessianOperator φ x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      -LinearMap.trace ℝ E (hessianOperator φ x : E →ₗ[ℝ] E) := by
    change LinearMap.trace ℝ E (-(hessianOperator φ x : E →ₗ[ℝ] E)) = _
    rw [map_neg]
  simp only [pLaplaceDiv, hgrad, Pi.neg_apply, norm_neg, hhess, htr, neg_apply, map_neg, neg_neg,
    inner_neg_right]
  ring

/-- For `2 < p`, `pLaplaceDiv p` vanishes on every constant function. -/
@[simp] theorem pLaplaceDiv_const {p : ℝ} (hp : 2 < p) (c : ℝ) (x : E) :
    pLaplaceDiv p (fun _ ↦ c) x = 0 := by
  have hgrad : ∇ (fun _ : E ↦ c) x = 0 := by simp [gradient]
  simp [pLaplaceDiv, hgrad, Real.zero_rpow (sub_pos.mpr hp).ne']

/-- For `2 < p` and any `φ` that is `C²` at `x`, the divergence of the `p`-Laplace flux
`y ↦ J_p(∇φ(y))` at `x` equals `pLaplaceDiv p φ x` (including when `∇φ(x) = 0`). -/
theorem trace_fderiv_pLaplaceVec_comp_gradient {p : ℝ} (hp : 2 < p) {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ pLaplaceVec p (∇ φ y)) x) =
      pLaplaceDiv p φ x := by
  have hcomp : HasFDerivAt (fun y ↦ pLaplaceVec p (∇ φ y))
      ((pLaplaceVecDeriv p (∇ φ x)).comp (hessianOperator φ x)) x :=
    (hasFDerivAt_pLaplaceVec hp (∇ φ x)).comp x hφ.hasFDerivAt_gradient
  rw [hcomp.fderiv]
  set g := ∇ φ x
  set H := hessianOperator φ x
  have hlin : ((pLaplaceVecDeriv p g).comp H : E →ₗ[ℝ] E) =
      ‖g‖ ^ (p - 2) • (H : E →ₗ[ℝ] E) +
        ((p - 2) * ‖g‖ ^ (p - 4)) • (((innerSL ℝ g).comp H : E →ₗ[ℝ] ℝ).smulRight g) := by
    ext v
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      pLaplaceVecDeriv_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  rw [hlin, map_add, map_smul, map_smul, LinearMap.trace_smulRight]
  simp only [smul_eq_mul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm g (H g), pLaplaceDiv, g, H]

private lemma gradient_eq_toDual_symm_comp_fderiv (φ : E → ℝ) :
    ∇ φ = (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ φ := by
  funext y
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact ((InnerProductSpace.toDual ℝ E).eq_symm_apply.2 toDual_gradient).symm

/-- For `2 < p` and `φ` twice continuously differentiable at `x`, `pLaplaceDiv p φ` is continuous
at `x` (even when `∇φ(x) = 0`). -/
theorem continuousAt_pLaplaceDiv {p : ℝ} (hp : 2 < p) {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) : ContinuousAt (pLaplaceDiv p φ) x := by
  have hgrad_c1 : ContDiffAt ℝ 1 (∇ φ) x := by
    rw [gradient_eq_toDual_symm_comp_fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hφ.fderiv_right (m := 1) le_rfl)
  have hflux_c1 : ContDiffAt ℝ 1 (fun y ↦ pLaplaceVec p (∇ φ y)) x :=
    (contDiff_one_pLaplaceVec hp).contDiffAt.comp x hgrad_c1
  have hfd_cont : ContinuousAt (fderiv ℝ (fun y ↦ pLaplaceVec p (∇ φ y))) x :=
    (hflux_c1.fderiv_right (m := 0) le_rfl).continuousAt
  set b := stdOrthonormalBasis ℝ E
  have htr_cont : ContinuousAt
      (fun y ↦ LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ pLaplaceVec p (∇ φ z)) y)) x := by
    rw [show (fun y ↦ LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ pLaplaceVec p (∇ φ z)) y)) =
        fun y ↦ ∑ i, ⟪b i, fderiv ℝ (fun z ↦ pLaplaceVec p (∇ φ z)) y (b i)⟫_ℝ from
      funext fun _ ↦ LinearMap.trace_eq_sum_inner _ b]
    have htr_map : Continuous (fun A : E →L[ℝ] E ↦ ∑ i, ⟪b i, A (b i)⟫_ℝ) := by fun_prop
    exact htr_map.continuousAt.comp hfd_cont
  refine htr_cont.congr ?_
  filter_upwards [hφ.eventually (by simp)] with y hy
  exact trace_fderiv_pLaplaceVec_comp_gradient hp hy

/-- For `2 < p` and `φ` twice continuously differentiable on an open set `V`, `pLaplaceDiv p φ` is
continuous on `V`. -/
theorem continuousOn_pLaplaceDiv {p : ℝ} (hp : 2 < p) {φ : E → ℝ} {V : Set E}
    (hV : IsOpen V) (hφ : ContDiffOn ℝ 2 φ V) : ContinuousOn (pLaplaceDiv p φ) V :=
  fun _ hx ↦ (continuousAt_pLaplaceDiv hp (hφ.contDiffAt (hV.mem_nhds hx))).continuousWithinAt

omit [FiniteDimensional ℝ E] in
private lemma contDiff_norm_sub_pow_four (x₀ : E) :
    ContDiff ℝ 2 (fun x : E ↦ (‖x - x₀‖ ^ 2) ^ 2) :=
  (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).pow 2).of_le le_top

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_norm_sub_sq (x₀ x : E) :
    HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
  simpa [Function.comp_def, two_smul] using
    (hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_norm_sub_pow_four_self (x₀ : E) :
    fderiv ℝ (fun x : E ↦ (‖x - x₀‖ ^ 2) ^ 2) x₀ = 0 ∧
      fderiv ℝ (fderiv ℝ (fun x : E ↦ (‖x - x₀‖ ^ 2) ^ 2)) x₀ = 0 := by
  have hfd : fderiv ℝ (fun x : E ↦ (‖x - x₀‖ ^ 2) ^ 2) =
      fun x ↦ (4 * ‖x - x₀‖ ^ 2) • innerSL ℝ (x - x₀) := funext fun x ↦ by
    rw [((hasFDerivAt_norm_sub_sq x₀ x).pow 2).fderiv]
    ext v; simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]; ring
  refine ⟨by rw [hfd]; simp, ?_⟩
  have h1 : HasFDerivAt (fun x : E ↦ 4 * ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa [sub_self] using (hasFDerivAt_norm_sub_sq x₀ x₀).const_mul 4
  have h2 : HasFDerivAt (fun x : E ↦ innerSL ℝ (x - x₀)) (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x₀ := by
    simpa [Function.comp_def] using (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).sub_const x₀)
  have hsm := h1.smul h2
  have hfun : ((fun x : E ↦ 4 * ‖x - x₀‖ ^ 2) • fun x : E ↦ innerSL ℝ (x - x₀)) =
      fun x : E ↦ (4 * ‖x - x₀‖ ^ 2) • innerSL ℝ (x - x₀) := rfl
  rw [hfun] at hsm
  simpa [hfd, sub_self] using hsm.fderiv

private lemma pLaplaceDiv_sub_norm_pow_four_self (p : ℝ) {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    pLaplaceDiv p (fun x ↦ φ x - (‖x - x₀‖ ^ 2) ^ 2) x₀ = pLaplaceDiv p φ x₀ := by
  set q : E → ℝ := fun x ↦ (‖x - x₀‖ ^ 2) ^ 2
  obtain ⟨hq1, hq2⟩ := fderiv_norm_sub_pow_four_self x₀
  have hq : ContDiffAt ℝ 2 q x₀ := (contDiff_norm_sub_pow_four x₀).contDiffAt
  have hgrad : ∇ (fun x ↦ φ x - q x) x₀ = ∇ φ x₀ := by
    simp [gradient, fderiv_fun_sub (hφ.differentiableAt (by norm_num))
      (hq.differentiableAt (by norm_num)), q, hq1]
  have hhess : hessianOperator (fun x ↦ φ x - q x) x₀ = hessianOperator φ x₀ := by
    have hfd_ev : fderiv ℝ (fun x ↦ φ x - q x) =ᶠ[𝓝 x₀] fun x ↦ fderiv ℝ φ x - fderiv ℝ q x := by
      filter_upwards [hφ.eventually (by simp)] with x hx
      exact fderiv_fun_sub (hx.differentiableAt (by norm_num))
        ((contDiff_norm_sub_pow_four x₀).differentiable (by norm_num) x)
    have h2 : fderiv ℝ (fderiv ℝ (fun x ↦ φ x - q x)) x₀ =
        fderiv ℝ (fderiv ℝ φ) x₀ - fderiv ℝ (fderiv ℝ q) x₀ := by
      rw [hfd_ev.fderiv_eq]
      exact fderiv_fun_sub (hφ.hasFDerivAt_fderiv le_rfl).differentiableAt
        (hq.hasFDerivAt_fderiv le_rfl).differentiableAt
    simp only [hessianOperator_eq_continuousLinearMapOfBilin, h2, q, hq2, sub_zero]
  change pLaplaceDiv p (fun x ↦ φ x - q x) x₀ = pLaplaceDiv p φ x₀
  simp only [pLaplaceDiv, hgrad, hhess]

end ClassicalDivergence

/-! ### Classical `p`-Laplace integration by parts against `W^{1,p}_0` -/

section ClassicalIBP

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- **Integration by parts for the classical `p`-Laplacian.** Let `U` be a bounded open set,
`2 < p < ∞`, `φ` be `C²` on an open neighborhood `V` of `closure U`, and `w ∈ W^{1,p}_0(U, m)`.
Then `∫_U ⟪J_p(∇φ), ∇w⟫ dm = -∫_U (pLaplaceDiv p φ) * w dm`. -/
theorem integral_inner_pLaplaceVec_gradient_eq_neg {U : Opens E}
    (hU : Bornology.IsBounded (U : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) {V : Set E} (hV : IsOpen V)
    (hUV : closure (U : Set E) ⊆ V) {φ : E → ℝ} (hφ : ContDiffOn ℝ 2 φ V)
    (w : W1p0 m U p) :
    ∫ x in U, ⟪pLaplaceVec p.toReal (∇ φ x), W1p.gradient (w : W1p m U p) x⟫_ℝ ∂m =
      -∫ x in U, pLaplaceDiv p.toReal φ x * W1p.value (w : W1p m U p) x ∂m := by
  have hp1 : 1 < p := by
    have h1 : (1 : ℝ≥0∞).toReal < p.toReal := by simpa using one_lt_two.trans hp2
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mp h1
  let q := ENNReal.conjExponent p
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let g : E → E := fun x ↦ pLaplaceVec p.toReal (∇ φ x)
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ φ) V := by
    rw [gradient_eq_toDual_symm_comp_fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hφ.fderiv_of_isOpen hV (by norm_num))
  have hg_c1 : ContDiffOn ℝ 1 g V := (contDiff_one_pLaplaceVec hp2).comp_contDiffOn hgrad_c1
  have hg_lp : MemLp g q (m.restrict U) :=
    (hg_c1.continuousOn.mono hUV).memLp_restrict_of_subset_isCompact hU.isCompact_closure
      U.isOpen.measurableSet subset_closure q
  have hdiv_lp : MemLp (pLaplaceDiv p.toReal φ) q (m.restrict U) :=
    ((continuousOn_pLaplaceDiv hp2 hV hφ).mono hUV).memLp_restrict_of_subset_isCompact
      hU.isCompact_closure U.isOpen.measurableSet subset_closure q
  -- Assemble the continuous linear functional whose kernel characterizes the identity.
  let Φ : W1p m U p →L[ℝ] ℝ :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing (m.restrict U) q p (hg_lp.toLp g)).comp
      W1p.gradient +
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (m.restrict U) q p (hdiv_lp.toLp _)).comp
      W1p.value
  have hΦ : ∀ v : W1p m U p, Φ v =
      (∫ x in U, ⟪g x, W1p.gradient v x⟫_ℝ ∂m) +
        ∫ x in U, pLaplaceDiv p.toReal φ x * W1p.value v x ∂m := fun v ↦ by
    simp only [Φ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    congr 1
    · refine integral_congr_ae (hg_lp.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, innerSL_apply_apply]
    · refine integral_congr_ae (hdiv_lp.coeFn_toLp.mono fun x hx ↦ ?_)
      simp only [hx, ContinuousLinearMap.mul_apply']
  -- Verify `Φ` vanishes on every smooth compactly supported test function in `U`.
  have htest : ∀ η : 𝓓(U, ℝ), Φ (W1p.ofTestFunctionₗ m U p η) = 0 := fun η ↦ by
    have hUV' : (U : Set E) ⊆ V := subset_closure.trans hUV
    have hg_weak : HasWeakFDerivOn m U g (fderiv ℝ g) :=
      hasWeakFDerivOn_of_differentiableOn
        (((hg_c1.continuousOn_fderiv_of_isOpen hV le_rfl).mono hUV').locallyIntegrableOn
          U.isOpen.measurableSet)
        fun x hx ↦ (hg_c1.differentiableOn one_ne_zero x (hUV' hx)).differentiableAt
          (hV.mem_nhds (hUV' hx))
    have hibp := hg_weak.integral_inner_gradient_eq_neg_integral_smul_trace η
    have hsupp_val : ∀ x ∉ (U : Set E), pLaplaceDiv p.toReal φ x * (η : E → ℝ) x = 0 :=
      fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (η.tsupport_subset h)), mul_zero]
    have hsupp_grad : ∀ x ∉ (U : Set E), ⟪g x, ∇ (η : E → ℝ) x⟫_ℝ = 0 := fun x hx ↦ by
      have h0 : ∇ (η : E → ℝ) x = 0 := by
        by_contra hne
        exact hx (support_gradient_testFunction_subset η hne)
      rw [h0, inner_zero_right]
    have he1 : ∫ x in U, ⟪g x, W1p.gradient (W1p.ofTestFunctionₗ m U p η) x⟫_ℝ ∂m =
        ∫ x, ⟪∇ (η : E → ℝ) x, g x⟫_ℝ ∂m := by
      have hae : (fun x ↦ ⟪g x, W1p.gradient (W1p.ofTestFunctionₗ m U p η) x⟫_ℝ) =ᵐ[m.restrict U]
          fun x ↦ ⟪g x, ∇ (η : E → ℝ) x⟫_ℝ := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact (gradientTestFunctionLp_apply_ae p η).mono fun x hx ↦ by simp only [hx]
      rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_grad]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have he2 : ∫ x in U, pLaplaceDiv p.toReal φ x *
          W1p.value (W1p.ofTestFunctionₗ m U p η) x ∂m =
        ∫ x, (η : E → ℝ) x • LinearMap.trace ℝ E (fderiv ℝ g x) ∂m := by
      have hae : (fun x ↦ pLaplaceDiv p.toReal φ x *
            W1p.value (W1p.ofTestFunctionₗ m U p η) x) =ᵐ[m.restrict U]
          fun x ↦ pLaplaceDiv p.toReal φ x * (η : E → ℝ) x :=
        (W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := U) (p := p) η).mono fun x hx ↦ by
          dsimp only; rw [hx]
      rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_val]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (U : Set E)
      · dsimp only [g]
        rw [trace_fderiv_pLaplaceVec_comp_gradient hp2 (hφ.contDiffAt (hV.mem_nhds (hUV' hx))),
          smul_eq_mul, mul_comm]
      · have hη0 : (η : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hx (η.tsupport_subset h))
        simp [hη0]
    rw [hΦ, he1, he2, hibp, neg_add_cancel]
  have hzero : Φ (w : W1p m U p) = 0 :=
    w1p0Submodule_subset_of_isClosed (ContinuousLinearMap.isClosed_ker Φ) htest w.property
  linarith [hΦ (w : W1p m U p)]

end ClassicalIBP

/-! ### Weak `p`-Laplace subsolutions, supersolutions, and solutions with reaction term -/

section WeakReactionPredicates

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- A function `u ∈ W^{1,p}(Ω, m)` is a weak subsolution of `-Δ_p u = g(u)` on `Ω` if
`A_p(u, η) ≤ ∫_Ω g(u) η dm` for every `m`-a.e. nonnegative `η ∈ W^{1,p}_0(Ω, m)`. -/
def IsWeakPLaplaceSubsolOn (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : ℝ → ℝ) (u : W1p m Ω p) : Prop :=
  ∀ η : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x) →
    pLaplacePairing u (η : W1p m Ω p) ≤
      ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m

/-- Definitional unfolding of `IsWeakPLaplaceSubsolOn`. -/
theorem isWeakPLaplaceSubsolOn_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : ℝ → ℝ) (u : W1p m Ω p) :
    IsWeakPLaplaceSubsolOn m Ω p g u ↔
      ∀ η : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x) →
        pLaplacePairing u (η : W1p m Ω p) ≤
          ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m := by rfl

/-- A function `u ∈ W^{1,p}(Ω, m)` is a weak supersolution of `-Δ_p u = g(u)` on `Ω` if
`∫_Ω g(u) η dm ≤ A_p(u, η)` for every `m`-a.e. nonnegative `η ∈ W^{1,p}_0(Ω, m)`. -/
def IsWeakPLaplaceSupersolOn (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : ℝ → ℝ) (u : W1p m Ω p) : Prop :=
  ∀ η : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x) →
    ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m ≤
      pLaplacePairing u (η : W1p m Ω p)

/-- Definitional unfolding of `IsWeakPLaplaceSupersolOn`. -/
theorem isWeakPLaplaceSupersolOn_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : ℝ → ℝ) (u : W1p m Ω p) :
    IsWeakPLaplaceSupersolOn m Ω p g u ↔
      ∀ η : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x) →
        ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m ≤
          pLaplacePairing u (η : W1p m Ω p) := by rfl

/-- A function `u ∈ W^{1,p}(Ω, m)` is a weak solution of `-Δ_p u = g(u)` on `Ω` if
`A_p(u, η) = ∫_Ω g(u) η dm` for every `η ∈ W^{1,p}_0(Ω, m)`. -/
def IsWeakPLaplaceSolOn (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : ℝ → ℝ) (u : W1p m Ω p) : Prop :=
  ∀ η : W1p0 m Ω p,
    pLaplacePairing u (η : W1p m Ω p) =
      ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m

/-- Definitional unfolding of `IsWeakPLaplaceSolOn`. -/
theorem isWeakPLaplaceSolOn_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : ℝ → ℝ) (u : W1p m Ω p) :
    IsWeakPLaplaceSolOn m Ω p g u ↔
      ∀ η : W1p0 m Ω p,
        pLaplacePairing u (η : W1p m Ω p) =
          ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m := by rfl

section API

variable {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {g : ℝ → ℝ} {u : W1p m Ω p}

@[grind =] theorem isWeakPLaplaceSubsolOn_iff :
    IsWeakPLaplaceSubsolOn m Ω p g u ↔
      ∀ η : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x) →
        pLaplacePairing u (η : W1p m Ω p) ≤
          ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m := by rfl

@[grind =] theorem isWeakPLaplaceSupersolOn_iff :
    IsWeakPLaplaceSupersolOn m Ω p g u ↔
      ∀ η : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x) →
        ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m ≤
          pLaplacePairing u (η : W1p m Ω p) := by rfl

@[grind =] theorem isWeakPLaplaceSolOn_iff :
    IsWeakPLaplaceSolOn m Ω p g u ↔
      ∀ η : W1p0 m Ω p,
        pLaplacePairing u (η : W1p m Ω p) =
          ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m := by rfl

/-- Every weak solution of `-Δ_p u = g(u)` is a weak subsolution. -/
theorem IsWeakPLaplaceSolOn.isWeakPLaplaceSubsolOn (hu : IsWeakPLaplaceSolOn m Ω p g u) :
    IsWeakPLaplaceSubsolOn m Ω p g u := fun η _ ↦ (hu η).le

/-- Every weak solution of `-Δ_p u = g(u)` is a weak supersolution. -/
theorem IsWeakPLaplaceSolOn.isWeakPLaplaceSupersolOn (hu : IsWeakPLaplaceSolOn m Ω p g u) :
    IsWeakPLaplaceSupersolOn m Ω p g u := fun η _ ↦ (hu η).ge

/-- For `1 < p < ∞`, assuming the reaction pairing `g(u) η` is integrable for all `η ∈ W^{1,p}_0`,
`u` is a weak solution of `-Δ_p u = g(u)` if and only if it is both a weak subsolution and a weak
supersolution. -/
theorem isWeakPLaplaceSolOn_iff_sub_and_super (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hint : ∀ η : W1p0 m Ω p,
      Integrable (fun x ↦ g (W1p.value u x) * W1p.value (η : W1p m Ω p) x) (m.restrict Ω)) :
    IsWeakPLaplaceSolOn m Ω p g u ↔
      IsWeakPLaplaceSubsolOn m Ω p g u ∧ IsWeakPLaplaceSupersolOn m Ω p g u := by
  refine ⟨fun hu ↦ ⟨hu.isWeakPLaplaceSubsolOn, hu.isWeakPLaplaceSupersolOn⟩,
    fun ⟨hsub, hsup⟩ η ↦ ?_⟩
  let η_pos : W1p0 m Ω p :=
      ⟨W1p.posPart hp_top η.val, W1p.posPart_mem_w1p0Submodule hp_top η.property⟩
  let η_neg : W1p0 m Ω p :=
    ⟨W1p.posPart hp_top (-η.val), W1p.posPart_mem_w1p0Submodule hp_top
        (Submodule.neg_mem _ η.property)⟩
  have hpos_ae := value_posPart_nonneg_ae hp_top η.val
  have hneg_ae := value_posPart_nonneg_ae hp_top (-η.val)
  have hval_decomp : (W1p.value η.val : E → ℝ) =ᵐ[m.restrict Ω]
      fun x ↦ W1p.value η_pos.val x - W1p.value η_neg.val x := by
    filter_upwards [W1p.value_posPart hp_top η.val ▸ Lp.coeFn_posPart (W1p.value η.val),
      W1p.value_posPart hp_top (-η.val) ▸ Lp.coeFn_posPart (W1p.value (-η.val)),
      W1p.value_neg_ae η.val] with x hp_x hn_x hneg_x
    rw [hp_x, hn_x, hneg_x, Pi.neg_apply]
    rcases le_total 0 (W1p.value η.val x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hdecomp : (η : W1p m Ω p) = η_pos.val - η_neg.val := W1p.ext_value <| Lp.ext <| by
    filter_upwards [hval_decomp, W1p.value_sub_ae η_pos.val η_neg.val] with x hx hsub_x
    rw [hx, hsub_x, Pi.sub_apply]
  have heq_pos := le_antisymm (hsub η_pos hpos_ae) (hsup η_pos hpos_ae)
  have heq_neg := le_antisymm (hsub η_neg hneg_ae) (hsup η_neg hneg_ae)
  conv_lhs => rw [hdecomp]
  rw [pLaplacePairing_sub_right hp1 hp_top, heq_pos, heq_neg,
    ← integral_sub (hint η_pos) (hint η_neg)]
  exact integral_congr_ae (hval_decomp.mono fun x hx ↦ by dsimp only; rw [hx, mul_sub])

private lemma integral_reaction_neg (g : ℝ → ℝ) (u : W1p m Ω p) (η : W1p0 m Ω p) :
    ∫ x in Ω, (-g (-W1p.value (-u) x)) * W1p.value (η : W1p m Ω p) x ∂m =
      -∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m := by
  rw [← integral_neg]
  exact integral_congr_ae ((W1p.value_neg_ae u).mono fun _ hx ↦ by
    simp only [hx, Pi.neg_apply, neg_neg, neg_mul])

/-- Exact negation duality: `u` is a weak subsolution of `-Δ_p u = g(u)` if and only if `-u` is a
weak supersolution of `-Δ_p v = -g(-v)`. -/
theorem isWeakPLaplaceSubsolOn_neg_iff :
    IsWeakPLaplaceSubsolOn m Ω p g u ↔
      IsWeakPLaplaceSupersolOn m Ω p (fun s ↦ -g (-s)) (-u) := by
  simp only [isWeakPLaplaceSubsolOn_iff, isWeakPLaplaceSupersolOn_iff, pLaplacePairing_neg_left,
    integral_reaction_neg, neg_le_neg_iff]

/-- Exact negation duality: `u` is a weak supersolution of `-Δ_p u = g(u)` if and only if `-u` is a
weak subsolution of `-Δ_p v = -g(-v)`. -/
theorem isWeakPLaplaceSupersolOn_neg_iff :
    IsWeakPLaplaceSupersolOn m Ω p g u ↔
      IsWeakPLaplaceSubsolOn m Ω p (fun s ↦ -g (-s)) (-u) := by
  simp only [isWeakPLaplaceSupersolOn_iff, isWeakPLaplaceSubsolOn_iff, pLaplacePairing_neg_left,
    integral_reaction_neg, neg_le_neg_iff]

/-- Exact negation duality for weak solutions of `-Δ_p u = g(u)`. -/
theorem isWeakPLaplaceSolOn_neg_iff :
    IsWeakPLaplaceSolOn m Ω p g u ↔ IsWeakPLaplaceSolOn m Ω p (fun s ↦ -g (-s)) (-u) := by
  simp only [isWeakPLaplaceSolOn_iff, pLaplacePairing_neg_left, integral_reaction_neg, neg_inj]

/-- With zero source `g = 0`, `IsWeakPLaplaceSubsolOn` reduces to `IsWeakPSubsolution`. -/
theorem isWeakPLaplaceSubsolOn_zero_iff :
    IsWeakPLaplaceSubsolOn m Ω p 0 u ↔ IsWeakPSubsolution u := by
  simp [isWeakPLaplaceSubsolOn_iff, isWeakPSubsolution_iff]

/-- With zero source `g = 0`, `IsWeakPLaplaceSupersolOn` reduces to `IsWeakPSupersolution`. -/
theorem isWeakPLaplaceSupersolOn_zero_iff :
    IsWeakPLaplaceSupersolOn m Ω p 0 u ↔ IsWeakPSupersolution u := by
  simp [isWeakPLaplaceSupersolOn_iff, isWeakPSupersolution_iff]

/-- With zero source `g = 0`, `IsWeakPLaplaceSolOn` reduces to `IsWeakPHarmonic`. -/
theorem isWeakPLaplaceSolOn_zero_iff :
    IsWeakPLaplaceSolOn m Ω p 0 u ↔ IsWeakPHarmonic u := by
  simp [isWeakPLaplaceSolOn_iff, isWeakPHarmonic_iff]

end API

end WeakReactionPredicates

/-! ### Unconditional weak-to-viscosity theorems (`2 < p < ∞`) -/

section WeakToViscosity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma isWeakPLaplaceSupersolOn_test_subopen {m : Measure E} [m.IsAddHaarMeasure]
    {Ω B : Opens E} (hBΩ : B ≤ Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℝ → ℝ} {u : W1p m Ω p}
    (hu : IsWeakPLaplaceSupersolOn m Ω p g u) {u_c : E → ℝ}
    (huc_eq : W1p.value u =ᵐ[m.restrict Ω] u_c) (w₀ : W1p0 m B p)
    (hw_nn : ∀ᵐ x ∂m.restrict B, 0 ≤ W1p.value (w₀ : W1p m B p) x) :
    ∫ x in B, g (u_c x) * W1p.value (w₀ : W1p m B p) x ∂m ≤
      ∫ x in B, ⟪pLaplaceVec p.toReal (W1p.gradient (W1p.restrictL hBΩ u) x),
        W1p.gradient (w₀ : W1p m B p) x⟫_ℝ ∂m := by
  let η : W1p0 m Ω p := W1p0.extendByZeroL hBΩ w₀
  have hη_val : (W1p.value (η : W1p m Ω p) : E → ℝ) =ᵐ[m.restrict Ω]
      (B : Set E).indicator (W1p.value (w₀ : W1p m B p) : E → ℝ) := by
    rw [W1p0.value_extendByZeroL]; exact coeFn_extendByZeroLpₗᵢ _ _ _ _
  have hη_grad : (W1p.gradient (η : W1p m Ω p) : E → E) =ᵐ[m.restrict Ω]
      (B : Set E).indicator (W1p.gradient (w₀ : W1p m B p) : E → E) := by
    rw [W1p0.gradient_extendByZeroL]; exact coeFn_extendByZeroLpₗᵢ _ _ _ _
  have hη_nonneg : ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x := by
    have hnn_ind : ∀ᵐ x ∂m.restrict Ω,
        0 ≤ (B : Set E).indicator (W1p.value (w₀ : W1p m B p) : E → ℝ) x := by
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [(ae_restrict_iff' B.isOpen.measurableSet).mp hw_nn] with x hx _
      by_cases hxB : x ∈ (B : Set E)
      · rw [Set.indicator_of_mem hxB]; exact hx hxB
      · rw [Set.indicator_of_notMem hxB]
    filter_upwards [hη_val, hnn_ind] with x h1 h2
    rw [h1]; exact h2
  have hsup := hu η hη_nonneg
  have hLHS : ∫ x in Ω, g (W1p.value u x) * W1p.value (η : W1p m Ω p) x ∂m =
      ∫ x in B, g (u_c x) * W1p.value (w₀ : W1p m B p) x ∂m := by
    have hae : (fun x ↦ g (W1p.value u x) * W1p.value (η : W1p m Ω p) x) =ᵐ[m.restrict Ω]
        (B : Set E).indicator (fun x ↦ g (u_c x) * W1p.value (w₀ : W1p m B p) x) := by
      filter_upwards [huc_eq, hη_val] with x h1 h2
      by_cases hxB : x ∈ (B : Set E)
      · simp [Set.indicator_of_mem hxB, h1, h2]
      · simp [Set.indicator_of_notMem hxB, h2]
    rw [integral_congr_ae hae, integral_indicator B.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hBΩ)]
  have hRHS : pLaplacePairing u (η : W1p m Ω p) =
      ∫ x in B, ⟪pLaplaceVec p.toReal (W1p.gradient (W1p.restrictL hBΩ u) x),
        W1p.gradient (w₀ : W1p m B p) x⟫_ℝ ∂m := by
    rw [pLaplacePairing_def]
    have hae : (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x),
          W1p.gradient (η : W1p m Ω p) x⟫_ℝ) =ᵐ[m.restrict Ω]
        (B : Set E).indicator (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x),
          W1p.gradient (w₀ : W1p m B p) x⟫_ℝ) := by
      filter_upwards [hη_grad] with x hx
      by_cases hxB : x ∈ (B : Set E)
      · simp [Set.indicator_of_mem hxB, hx]
      · simp [Set.indicator_of_notMem hxB, hx]
    rw [integral_congr_ae hae, integral_indicator B.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hBΩ)]
    refine integral_congr_ae ((W1p.gradient_restrictL_ae hBΩ u).mono fun x hx ↦ ?_)
    simp only [hx]
  rwa [hLHS, hRHS] at hsup

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma setIntegral_pos_of_continuousAt_pos {m : Measure E} [m.IsAddHaarMeasure]
    {B : Opens E} {D : E → ℝ} (hD_nn : ∀ᵐ x ∂m.restrict B, 0 ≤ D x)
    (hD_int : Integrable D (m.restrict B)) {x₀ : E} (hx₀ : x₀ ∈ (B : Set E))
    (hD_cont : ContinuousAt D x₀) (hDx₀ : 0 < D x₀) :
    0 < ∫ x in B, D x ∂m := by
  rw [integral_pos_iff_support_of_nonneg_ae hD_nn hD_int]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem (B.isOpen.mem_nhds hx₀) (hD_cont.eventually (lt_mem_nhds hDx₀)))
  have hsub : ball x₀ δ ⊆ Function.support D ∩ (B : Set E) := fun x hx ↦
    ⟨(hδ_sub hx).2.ne', (hδ_sub hx).1⟩
  calc (0 : ℝ≥0∞) < m (ball x₀ δ) := measure_ball_pos m x₀ hδ_pos
    _ ≤ m (Function.support D ∩ (B : Set E)) := measure_mono hsub
    _ = m.restrict B (Function.support D) := (Measure.restrict_apply' B.isOpen.measurableSet).symm

private lemma integral_inner_pLaplaceVec_posPart_le {m : Measure E} [m.IsAddHaarMeasure]
    {B : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (v u : W1p m B p) {g : E → E} (hg : W1p.gradient v =ᵐ[m.restrict B] g) :
    ∫ x in B, ⟪pLaplaceVec p.toReal (W1p.gradient u x),
        W1p.gradient (W1p.posPart hp_top (v - u)) x⟫_ℝ ∂m ≤
      ∫ x in B, ⟪pLaplaceVec p.toReal (g x),
        W1p.gradient (W1p.posPart hp_top (v - u)) x⟫_ℝ ∂m := by
  set w := W1p.posPart hp_top (v - u)
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hint_g : Integrable (fun x ↦ ⟪pLaplaceVec p.toReal (g x), W1p.gradient w x⟫_ℝ)
      (m.restrict B) :=
    (integrable_inner_pLaplaceVec_gradient hp1 hp_top v w).congr
      (hg.mono fun _ hx ↦ by simp only [hx])
  have hint_u := integrable_inner_pLaplaceVec_gradient hp1 hp_top u w
  have hsub_grad : (W1p.gradient (v - u) : E → E) =ᵐ[m.restrict B]
      (W1p.gradient v : E → E) - (W1p.gradient u : E → E) := by
    simpa only [map_sub] using Lp.coeFn_sub (W1p.gradient v) (W1p.gradient u)
  have hnn : 0 ≤ ∫ x in B, (⟪pLaplaceVec p.toReal (g x), W1p.gradient w x⟫_ℝ -
      ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient w x⟫_ℝ) ∂m := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [W1p.gradient_posPart_ae hp_top (v - u), hsub_grad, hg] with x hgw hsg hgv
    dsimp only [Pi.zero_apply]
    rw [← inner_sub_left, hgw]
    by_cases hpos : 0 < W1p.value (v - u) x
    · rw [Set.indicator_of_mem hpos, hsg, Pi.sub_apply, hgv]
      exact inner_pLaplaceVec_sub_nonneg hp_gt _ _
    · rw [Set.indicator_of_notMem hpos, inner_zero_right]
  rw [integral_sub hint_g hint_u] at hnn
  linarith

/-- **Unconditional weak-to-viscosity supersolution theorem (local continuity form).**
For `2 < p < ∞`, let `u ∈ W^{1,p}(Ω, m)` be a weak supersolution of `-Δ_p u = g(u)` on `Ω`,
represented almost everywhere on `Ω` by `u_c` which is continuous in a neighborhood of `x₀ ∈ Ω`,
with `g` continuous in a neighborhood of `u_c x₀`. If `φ` is `C²` at `x₀` and touches `u_c` from
below at `x₀`, then `-pLaplaceDiv p.toReal φ x₀ ≥ g (φ x₀)`. -/
theorem isWeakPLaplaceSupersolOn_viscosity_of_eventually_continuousAt [Nontrivial E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) {g : ℝ → ℝ} {u : W1p m Ω p}
    (hu : IsWeakPLaplaceSupersolOn m Ω p g u) {u_c : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ (Ω : Set E)) (huc_eq : W1p.value u =ᵐ[m.restrict Ω] u_c)
    (huc_cont : ∀ᶠ x in 𝓝 x₀, ContinuousAt u_c x)
    (hg_cont : ∀ᶠ y in 𝓝 (u_c x₀), ContinuousAt g y) {φ : E → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x₀) (htouch_eq : u_c x₀ = φ x₀)
    (htouch_le : ∀ᶠ x in 𝓝 x₀, φ x ≤ u_c x) :
    g (φ x₀) ≤ -pLaplaceDiv p.toReal φ x₀ := by
  have hp1 : 1 < p := by
    have h1 : (1 : ℝ≥0∞).toReal < p.toReal := by simpa using one_lt_two.trans hp2
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mp h1
  by_contra hnot
  push Not at hnot
  -- Strict-touching quartic perturbation preserving the 2-jet at `x₀`.
  let φ_tilde : E → ℝ := fun x ↦ φ x - (‖x - x₀‖ ^ 2) ^ 2
  have hlt0 : -pLaplaceDiv p.toReal φ_tilde x₀ < g (u_c x₀) := by
    rw [pLaplaceDiv_sub_norm_pow_four_self p.toReal hφ, htouch_eq]; exact hnot
  obtain ⟨U₀, hU₀_mem, hU₀_c2⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  set V : Set E := interior U₀
  have hV_open : IsOpen V := isOpen_interior
  have hx₀V : x₀ ∈ V := mem_interior_iff_mem_nhds.mpr hU₀_mem
  have hφt_c2 : ContDiffOn ℝ 2 φ_tilde V :=
    (hU₀_c2.mono interior_subset).sub (contDiff_norm_sub_pow_four x₀).contDiffOn
  have huc_at : ContinuousAt u_c x₀ := huc_cont.self_of_nhds
  have hgu_cont : ∀ᶠ x in 𝓝 x₀, ContinuousAt (fun z ↦ g (u_c z)) x := by
    filter_upwards [huc_cont, huc_at.eventually hg_cont] with x hxu hxg using hxg.comp hxu
  have hdiv_at : ContinuousAt (fun z ↦ -pLaplaceDiv p.toReal φ_tilde z) x₀ :=
    (continuousAt_pLaplaceDiv hp2 (hφt_c2.contDiffAt (hV_open.mem_nhds hx₀V))).neg
  -- Choose `r > 0` so all local conditions hold on `closedBall x₀ r`.
  have hball_mem : (Ω : Set E) ∩ V ∩ {x | ContinuousAt u_c x} ∩
      {x | ContinuousAt (fun z ↦ g (u_c z)) x} ∩ {x | φ x ≤ u_c x} ∩
      {x | -pLaplaceDiv p.toReal φ_tilde x < g (u_c x)} ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem (Ω.isOpen.mem_nhds hx₀) (hV_open.mem_nhds hx₀V))
      huc_cont) hgu_cont) htouch_le) (hdiv_at.eventually_lt hgu_cont.self_of_nhds hlt0)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hball_mem
  have hK_Ω : closedBall x₀ r ⊆ (Ω : Set E) := fun _ hx ↦ (hr_sub hx).1.1.1.1.1
  have hK_V : closedBall x₀ r ⊆ V := fun _ hx ↦ (hr_sub hx).1.1.1.1.2
  have hK_uc : ContinuousOn u_c (closedBall x₀ r) :=
    fun _ hx ↦ (hr_sub hx).1.1.1.2.continuousWithinAt
  have hK_gu : ContinuousOn (fun z ↦ g (u_c z)) (closedBall x₀ r) :=
    fun _ hx ↦ (hr_sub hx).1.1.2.continuousWithinAt
  have hK_lt : ∀ x ∈ closedBall x₀ r, -pLaplaceDiv p.toReal φ_tilde x < g (u_c x) :=
    fun _ hx ↦ (hr_sub hx).2
  -- Positive gap on the compact nonempty sphere `sphere x₀ r`.
  obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
    (isCompact_sphere x₀ r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr_pos.le)
      ((hK_uc.mono sphere_subset_closedBall).sub
        ((hφt_c2.continuousOn.mono hK_V).mono sphere_subset_closedBall))
  set m₀ : ℝ := u_c x_min - φ_tilde x_min
  have hm₀_pos : 0 < m₀ := by
    have hnorm : ‖x_min - x₀‖ = r := by simpa [dist_eq_norm] using hx_min_mem
    have hle : φ x_min ≤ u_c x_min := (hr_sub (sphere_subset_closedBall hx_min_mem)).1.2
    have hr4 : 0 < (r ^ 2) ^ 2 := by positivity
    dsimp only [m₀, φ_tilde]; rw [hnorm]; linarith
  -- Shift `φ_tilde` upward by `m₀ / 2` to obtain a positive `W^{1,p}_0(B)` test function.
  let Ψ : E → ℝ := fun x ↦ φ_tilde x + m₀ / 2
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ V := hφt_c2.add contDiffOn_const
  have hΨ_div : ∀ x, pLaplaceDiv p.toReal Ψ x = pLaplaceDiv p.toReal φ_tilde x :=
    fun x ↦ pLaplaceDiv_add_const p.toReal φ_tilde (m₀ / 2) x
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := fun _ hx ↦ hK_Ω (ball_subset_closedBall hx)
  obtain ⟨Ψ_W1p, hΨ_val, hΨ_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := m) (Omega := B) (p := p)
      hV_open (hΨ_c2.of_le one_le_two) (isCompact_closedBall x₀ r) ball_subset_closedBall hK_V
  let u_B : W1p m B p := W1p.restrictL hBΩ u
  have huB_val : W1p.value u_B =ᵐ[m.restrict B] u_c :=
    (W1p.value_restrictL_ae hBΩ u).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hBΩ) huc_eq)
  let w : W1p m B p := W1p.posPart hp_top (Ψ_W1p - u_B)
  have hw_val_ae : W1p.value w =ᵐ[m.restrict B] fun x ↦ max (Ψ x - u_c x) 0 := by
    filter_upwards [W1p.value_posPart hp_top (Ψ_W1p - u_B) ▸
      Lp.coeFn_posPart (W1p.value (Ψ_W1p - u_B)), W1p.value_sub_ae Ψ_W1p u_B,
      hΨ_val, huB_val] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have hf_cont : ContinuousOn (fun x ↦ max (Ψ x - u_c x) 0) (closure (B : Set E)) := by
    rw [show closure (B : Set E) = closedBall x₀ r from closure_ball x₀ hr_pos.ne']
    exact ((hΨ_c2.continuousOn.mono hK_V).sub hK_uc).sup continuousOn_const
  have hf_zero : ∀ x ∈ frontier (B : Set E), max (Ψ x - u_c x) 0 = 0 := by
    rw [show frontier (B : Set E) = sphere x₀ r from frontier_ball x₀ hr_pos.ne']
    intro x hx
    have hgap : m₀ ≤ u_c x - φ_tilde x := hx_min_le hx
    exact max_eq_right (by dsimp only [Ψ]; linarith)
  let w₀ : W1p0 m B p := ⟨w,
    W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top isBounded_ball hf_cont hf_zero hw_val_ae⟩
  -- Compare weak supersolution pairing, classical `p`-Laplace IBP, and monotonicity on `B`.
  have hsup_B := isWeakPLaplaceSupersolOn_test_subopen hBΩ hu huc_eq w₀
    (value_posPart_nonneg_ae hp_top (Ψ_W1p - u_B))
  have hibp_B : ∫ x in B, ⟪pLaplaceVec p.toReal (∇ Ψ x), W1p.gradient w x⟫_ℝ ∂m =
      ∫ x in B, (-pLaplaceDiv p.toReal Ψ x) * W1p.value w x ∂m := by
    have hB_sub_V : closure (B : Set E) ⊆ V := by
      rw [show closure (B : Set E) = closedBall x₀ r from closure_ball x₀ hr_pos.ne']; exact hK_V
    have h := integral_inner_pLaplaceVec_gradient_eq_neg (m := m) (U := B) isBounded_ball
      hp2 hp_top hV_open hB_sub_V hΨ_c2 w₀
    simpa only [← integral_neg, neg_mul] using h
  have hmono_B := integral_inner_pLaplaceVec_posPart_le hp1 hp_top Ψ_W1p u_B hΨ_grad
  let q := ENNReal.conjExponent p
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hint_div : Integrable (fun x ↦ (-pLaplaceDiv p.toReal Ψ x) * W1p.value w x) (m.restrict B) :=
    (((continuousOn_pLaplaceDiv hp2 hV_open hΨ_c2).neg.mono hK_V).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall x₀ r) B.isOpen.measurableSet ball_subset_closedBall q).integrable_mul
      (Lp.memLp (W1p.value w))
  have hint_g : Integrable (fun x ↦ g (u_c x) * W1p.value w x) (m.restrict B) :=
    (hK_gu.memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ r)
      B.isOpen.measurableSet ball_subset_closedBall q).integrable_mul (Lp.memLp (W1p.value w))
  set D : E → ℝ := fun x ↦ (g (u_c x) - (-pLaplaceDiv p.toReal Ψ x)) * max (Ψ x - u_c x) 0
  have hD_ae : (fun x ↦ g (u_c x) * W1p.value w x -
      (-pLaplaceDiv p.toReal Ψ x) * W1p.value w x) =ᵐ[m.restrict B] D :=
    hw_val_ae.mono fun x hx ↦ by dsimp only [D]; rw [hx]; ring
  have hstrict : ∫ x in B, (-pLaplaceDiv p.toReal Ψ x) * W1p.value w x ∂m <
      ∫ x in B, g (u_c x) * W1p.value w x ∂m := by
    rw [← sub_pos, ← integral_sub hint_g hint_div, integral_congr_ae hD_ae]
    refine setIntegral_pos_of_continuousAt_pos ?_ ((hint_g.sub hint_div).congr hD_ae)
      (mem_ball_self hr_pos) ?_ ?_
    · filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hx
      refine mul_nonneg (sub_nonneg.mpr ?_) (le_max_right _ _)
      rw [hΨ_div x]; exact (hK_lt x (ball_subset_closedBall hx)).le
    · exact (hgu_cont.self_of_nhds.sub (by simpa only [hΨ_div] using hdiv_at)).mul
        ((((hΨ_c2.contDiffAt (hV_open.mem_nhds hx₀V)).continuousAt).sub huc_at).max
          continuousAt_const)
    · have h2 : Ψ x₀ - u_c x₀ = m₀ / 2 := by
        dsimp only [Ψ, φ_tilde]; rw [sub_self, norm_zero, zero_pow two_ne_zero,
          zero_pow two_ne_zero, sub_zero, htouch_eq]; ring
      dsimp only [D]
      rw [h2, max_eq_left (half_pos hm₀_pos).le, hΨ_div x₀]
      exact mul_pos (sub_pos.mpr hlt0) (half_pos hm₀_pos)
  linarith

/-- **Unconditional weak-to-viscosity supersolution theorem.** For `2 < p < ∞`, let
`u ∈ W^{1,p}(Ω, m)` be a weak supersolution of `-Δ_p u = g(u)` with continuous source `g` and
continuous representative `u_c` on `Ω`. If `φ` is `C²` at `x₀ ∈ Ω` and touches `u_c` from below
at `x₀`, then `-pLaplaceDiv p.toReal φ x₀ ≥ g (φ x₀)`. -/
theorem isWeakPLaplaceSupersolOn_viscosity [Nontrivial E] {m : Measure E} [m.IsAddHaarMeasure]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞)
    {g : ℝ → ℝ} (hg : Continuous g) {u : W1p m Ω p} (hu : IsWeakPLaplaceSupersolOn m Ω p g u)
    {u_c : E → ℝ} (huc_eq : W1p.value u =ᵐ[m.restrict Ω] u_c) (huc_cont : ContinuousOn u_c Ω)
    {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E)) {φ : E → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀)
    (htouch_eq : u_c x₀ = φ x₀) (htouch_le : ∀ᶠ x in 𝓝 x₀, φ x ≤ u_c x) :
    g (φ x₀) ≤ -pLaplaceDiv p.toReal φ x₀ :=
  isWeakPLaplaceSupersolOn_viscosity_of_eventually_continuousAt hp2 hp_top hu hx₀ huc_eq
    (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx₀) fun _ hx ↦
      huc_cont.continuousAt (Ω.isOpen.mem_nhds hx))
    (Eventually.of_forall fun _ ↦ hg.continuousAt) hφ htouch_eq htouch_le

/-- **Unconditional weak-to-viscosity subsolution theorem (local continuity form).**
For `2 < p < ∞`, let `u ∈ W^{1,p}(Ω, m)` be a weak subsolution of `-Δ_p u = g(u)` on `Ω`,
represented almost everywhere on `Ω` by `u_c` which is continuous in a neighborhood of `x₀ ∈ Ω`,
with `g` continuous in a neighborhood of `u_c x₀`. If `φ` is `C²` at `x₀` and touches `u_c` from
above at `x₀`, then `-pLaplaceDiv p.toReal φ x₀ ≤ g (φ x₀)`. -/
theorem isWeakPLaplaceSubsolOn_viscosity_of_eventually_continuousAt [Nontrivial E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) {g : ℝ → ℝ} {u : W1p m Ω p}
    (hu : IsWeakPLaplaceSubsolOn m Ω p g u) {u_c : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ (Ω : Set E)) (huc_eq : W1p.value u =ᵐ[m.restrict Ω] u_c)
    (huc_cont : ∀ᶠ x in 𝓝 x₀, ContinuousAt u_c x)
    (hg_cont : ∀ᶠ y in 𝓝 (u_c x₀), ContinuousAt g y) {φ : E → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x₀) (htouch_eq : u_c x₀ = φ x₀)
    (htouch_ge : ∀ᶠ x in 𝓝 x₀, u_c x ≤ φ x) :
    -pLaplaceDiv p.toReal φ x₀ ≤ g (φ x₀) := by
  have hsup : IsWeakPLaplaceSupersolOn m Ω p (fun s ↦ -g (-s)) (-u) :=
    isWeakPLaplaceSubsolOn_neg_iff.mp hu
  have hneg_eq : W1p.value (-u) =ᵐ[m.restrict Ω] -u_c := by
    filter_upwards [W1p.value_neg_ae u, huc_eq] with x h1 h2
    rw [h1, Pi.neg_apply, Pi.neg_apply, h2]
  have hneg_uc : ∀ᶠ x in 𝓝 x₀, ContinuousAt (-u_c) x :=
    huc_cont.mono fun _ hx ↦ hx.neg
  have hneg_g : ∀ᶠ y in 𝓝 ((-u_c) x₀), ContinuousAt (fun s ↦ -g (-s)) y := by
    have htend : Tendsto (fun s : ℝ ↦ -s) (𝓝 (-u_c x₀)) (𝓝 (u_c x₀)) := by
      simpa using (continuous_neg.tendsto (-u_c x₀))
    filter_upwards [htend.eventually hg_cont] with y hy
    exact (hy.comp continuousAt_neg).neg
  have hres := isWeakPLaplaceSupersolOn_viscosity_of_eventually_continuousAt hp2 hp_top hsup
    hx₀ hneg_eq hneg_uc hneg_g (φ := -φ) hφ.neg (by simp [htouch_eq])
    (htouch_ge.mono fun _ hx ↦ neg_le_neg hx)
  simp only [Pi.neg_apply, neg_neg, pLaplaceDiv_neg] at hres
  linarith

/-- **Unconditional weak-to-viscosity subsolution theorem.** For `2 < p < ∞`, let
`u ∈ W^{1,p}(Ω, m)` be a weak subsolution of `-Δ_p u = g(u)` with continuous source `g` and
continuous representative `u_c` on `Ω`. If `φ` is `C²` at `x₀ ∈ Ω` and touches `u_c` from above
at `x₀`, then `-pLaplaceDiv p.toReal φ x₀ ≤ g (φ x₀)`. -/
theorem isWeakPLaplaceSubsolOn_viscosity [Nontrivial E] {m : Measure E} [m.IsAddHaarMeasure]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞)
    {g : ℝ → ℝ} (hg : Continuous g) {u : W1p m Ω p} (hu : IsWeakPLaplaceSubsolOn m Ω p g u)
    {u_c : E → ℝ} (huc_eq : W1p.value u =ᵐ[m.restrict Ω] u_c) (huc_cont : ContinuousOn u_c Ω)
    {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E)) {φ : E → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀)
    (htouch_eq : u_c x₀ = φ x₀) (htouch_ge : ∀ᶠ x in 𝓝 x₀, u_c x ≤ φ x) :
    -pLaplaceDiv p.toReal φ x₀ ≤ g (φ x₀) :=
  isWeakPLaplaceSubsolOn_viscosity_of_eventually_continuousAt hp2 hp_top hu hx₀ huc_eq
    (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx₀) fun _ hx ↦
      huc_cont.continuousAt (Ω.isOpen.mem_nhds hx))
    (Eventually.of_forall fun _ ↦ hg.continuousAt) hφ htouch_eq htouch_ge

end WeakToViscosity

/-! ### Non-vacuity and non-tautology witnesses -/

section NonVacuity

private lemma value_zero_ae_unitBall {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p.value (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (Metric.ball 0 1)]
      (0 : EuclideanSpace ℝ (Fin 1) → ℝ) := by
  rw [map_zero]
  exact Lp.coeFn_zero ℝ p _

/-- Concrete non-vacuity witness on the unit ball of `EuclideanSpace ℝ (Fin 1)`: for every
`1 ≤ p` (in particular `p = 3`), the zero Sobolev function is a weak solution of `-Δ_p u = 0`
with continuous representative `0`. -/
theorem exists_isWeakPLaplaceSolOn_witness {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p,
      IsWeakPLaplaceSolOn (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p 0 u ∧
        W1p.value u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
          (Metric.ball 0 1)] (0 : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  ⟨0, isWeakPLaplaceSolOn_zero_iff.mpr isWeakPHarmonic_zero, value_zero_ae_unitBall⟩

/-- Concrete non-tautology witness on the unit ball of `EuclideanSpace ℝ (Fin 1)`: for every
`2 < p < ∞` (in particular `p = 3`), the zero Sobolev function is not a weak supersolution of
`-Δ_p u = 1`. -/
theorem not_isWeakPLaplaceSupersolOn_zero_const_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) :
    ¬ IsWeakPLaplaceSupersolOn (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p (fun _ ↦ 1)
        (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
          ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p) := by
  intro hsup
  have hvisc := isWeakPLaplaceSupersolOn_viscosity (m := volume)
    (Ω := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (p := p) hp2 hp_top continuous_const hsup
    value_zero_ae_unitBall continuousOn_const (mem_ball_self zero_lt_one)
    (contDiffAt_const (c := (0 : ℝ))) rfl (Eventually.of_forall fun _ ↦ le_rfl)
  rw [pLaplaceDiv_const hp2] at hvisc
  linarith

/-- Concrete non-tautology witness on the unit ball of `EuclideanSpace ℝ (Fin 1)`: for every
`2 < p < ∞` (in particular `p = 3`), the zero Sobolev function is not a weak subsolution of
`-Δ_p u = -1`. -/
theorem not_isWeakPLaplaceSubsolOn_zero_const_neg_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) :
    ¬ IsWeakPLaplaceSubsolOn (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p (fun _ ↦ -1)
        (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
          ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p) := by
  simpa [isWeakPLaplaceSubsolOn_neg_iff] using
    not_isWeakPLaplaceSupersolOn_zero_const_one (p := p) hp2 hp_top

end NonVacuity

end TauCeti.PDE
