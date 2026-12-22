module

public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Parametrized Boundary Sobolev Functionals and Stabilized Coercive Forms

Layer 3 infrastructure for two-dimensional boundary element methods on parametrized planar curves
$\gamma : \mathbb{R} \to \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`):

1. **Parametrized boundary $L^2$, $H^1$, and Sobolev–Slobodeckij $H^{1/2}$ functionals**:
   weighted arclength inner product `boundaryL2Inner`, local and interval $L^2$ squared norms
   `boundaryL2NormSqOn` / `boundaryL2NormSq`, boundary mean `boundaryMeanL2`, squared $H^1(\Gamma)$
   norm `boundaryH1NormSq` (with its chain-rule identity via `arclengthDerivParam`), the
   $H^1(\Gamma) \hookrightarrow C^0(\Gamma)$ oscillation bound
   `oscillation_comp_curve_le_integral_abs_deriv`, and the Slobodeckij kernel, local/cross/global
   seminorms, scaling, subset monotonicity, and two-subset **union-additivity**
   `slobodeckijSeminormSqOn_union_eq` used by the Faermann estimator.
2. **Support-restricted ($\widetilde{H}$) and zero-mean ($H_0$) boundary spaces**:
   `MemTildeBoundarySpace`, `tildeBoundarySubmodule`, `MemZeroMeanBoundarySpace`,
   `zeroMeanBoundarySubspace`, and direct-sum decomposition `E = ker μ ⊕ ℝ ∙ e₀` via
   `zeroMeanProjection`, `eq_zeroMeanProjection_add_smul`, uniqueness, and idempotence.
3. **Stabilized coercive bilinear forms bridged to `IsCoercive`, `FiniteElement.Galerkin`, and
   `Matrix.galerkinStiffness`**:
   bundled `stabilizedForm B μ α (u, v) = B u v + α * μ u * μ v`, symmetry preservation, full-space
   coercivity `isCoercive_stabilizedForm`, automatic zero-mean Galerkin property
   `mean_galerkinSolution_stabilizedForm_eq_zero`, unstabilized variational identity
   `apply_galerkinSolution_stabilizedForm_eq`, and SPD / invertibility stiffness matrix bridge.

## Main declarations

* **Boundary $L^2$, $H^1$, and Slobodeckij $H^{1/2}$ functionals**:
  `BoundaryElement.boundaryL2Inner`, `BoundaryElement.boundaryL2NormSqOn`,
  `BoundaryElement.boundaryL2NormSq`, `BoundaryElement.boundaryMeanL2`,
  `BoundaryElement.boundaryH1NormSq`, `BoundaryElement.boundaryH1NormSq_eq_add_arclengthDerivParam`,
  `BoundaryElement.oscillation_comp_curve_le_integral_abs_deriv`,
  `BoundaryElement.slobodeckijKernel`, `BoundaryElement.slobodeckijIntegrand`,
  `BoundaryElement.slobodeckijSeminormSqOn`, `BoundaryElement.slobodeckijCrossIntegral`,
  `BoundaryElement.slobodeckijSeminormSq`, `BoundaryElement.boundaryHHalfNormSq`,
  `BoundaryElement.slobodeckijSeminormSqOn_union_eq`,
  `BoundaryElement.slobodeckijSeminormSq_split_eq`.
* **Support-restricted and zero-mean boundary spaces**:
  `BoundaryElement.MemTildeBoundarySpace`, `BoundaryElement.tildeBoundarySubmodule`,
  `BoundaryElement.MemZeroMeanBoundarySpace`, `BoundaryElement.zeroMeanBoundarySubspace`,
  `BoundaryElement.zeroMeanProjection`, `BoundaryElement.eq_zeroMeanProjection_add_smul`,
  `BoundaryElement.coeff_eq_div_of_eq_add_smul`,
  `BoundaryElement.eq_zeroMeanProjection_of_eq_add_smul`,
  `BoundaryElement.isCompl_zeroMeanBoundarySubspace_span`.
* **Stabilized coercive forms and Galerkin / stiffness bridge**:
  `BoundaryElement.stabilizedForm`, `BoundaryElement.isCoercive_stabilizedForm_of_add_sq`,
  `BoundaryElement.isCoercive_stabilizedForm`,
  `BoundaryElement.mean_galerkinSolution_stabilizedForm_eq_zero`,
  `BoundaryElement.apply_galerkinSolution_stabilizedForm_eq`,
  `BoundaryElement.galerkinStiffness_stabilizedForm_eq`,
  `BoundaryElement.posDef_galerkinStiffness_stabilizedForm`,
  `BoundaryElement.isUnit_galerkinStiffness_stabilizedForm`,
  `BoundaryElement.exists_stabilizedForm_galerkin_witness`,
  `BoundaryElement.exists_not_isCoercive_unstabilized_witness`.
-/

@[expose] public section

open MeasureTheory Set

namespace BoundaryElement

/-! ### Section 1: Parametrized Boundary $L^2$, $H^1$, and Slobodeckij $H^{1/2}$ Functionals -/

section BoundarySobolev

variable (γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2))

/-- Parametrized boundary $L^2$ inner product
$\langle u, v \rangle_\Gamma = \int_a^b u(t)\,v(t)\,\|\gamma'(t)\|\,\mathrm{d}t$. -/
noncomputable def boundaryL2Inner (a b : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, u t * v t * ‖γDeriv t‖

theorem boundaryL2Inner_def (a b : ℝ) (u v : ℝ → ℝ) :
    boundaryL2Inner γDeriv a b u v = ∫ t in a..b, u t * v t * ‖γDeriv t‖ := rfl

@[simp, grind =]
theorem boundaryL2Inner_apply (a b : ℝ) (u v : ℝ → ℝ) :
    boundaryL2Inner γDeriv a b u v = ∫ t in a..b, u t * v t * ‖γDeriv t‖ := rfl

/-- Symmetry of the parametrized boundary $L^2$ inner product. -/
theorem boundaryL2Inner_comm (a b : ℝ) (u v : ℝ → ℝ) :
    boundaryL2Inner γDeriv a b u v = boundaryL2Inner γDeriv a b v u :=
  intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Scalar linearity in the left argument of `boundaryL2Inner`. -/
theorem boundaryL2Inner_smul_left (a b c : ℝ) (u v : ℝ → ℝ) :
    boundaryL2Inner γDeriv a b (fun t ↦ c * u t) v = c * boundaryL2Inner γDeriv a b u v := by
  simp only [boundaryL2Inner_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Scalar linearity in the right argument of `boundaryL2Inner`. -/
theorem boundaryL2Inner_smul_right (a b c : ℝ) (u v : ℝ → ℝ) :
    boundaryL2Inner γDeriv a b u (fun t ↦ c * v t) = c * boundaryL2Inner γDeriv a b u v := by
  rw [boundaryL2Inner_comm, boundaryL2Inner_smul_left, boundaryL2Inner_comm]

/-- Left additivity of `boundaryL2Inner` for interval-integrable products. -/
theorem boundaryL2Inner_add_left (a b : ℝ) (u₁ u₂ v : ℝ → ℝ)
    (h₁ : IntervalIntegrable (fun t ↦ u₁ t * v t * ‖γDeriv t‖) volume a b)
    (h₂ : IntervalIntegrable (fun t ↦ u₂ t * v t * ‖γDeriv t‖) volume a b) :
    boundaryL2Inner γDeriv a b (fun t ↦ u₁ t + u₂ t) v =
      boundaryL2Inner γDeriv a b u₁ v + boundaryL2Inner γDeriv a b u₂ v := by
  simp only [boundaryL2Inner_def, ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Parametrized squared $L^2(\omega)$ norm $\int_\omega u(t)^2 \|\gamma'(t)\|\,\mathrm{d}t$ over a
parameter subset $\omega \subseteq \mathbb{R}$. -/
noncomputable def boundaryL2NormSqOn (ω : Set ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in ω, (u t) ^ 2 * ‖γDeriv t‖

theorem boundaryL2NormSqOn_def (ω : Set ℝ) (u : ℝ → ℝ) :
    boundaryL2NormSqOn γDeriv ω u = ∫ t in ω, (u t) ^ 2 * ‖γDeriv t‖ := rfl

@[simp, grind =]
theorem boundaryL2NormSqOn_apply (ω : Set ℝ) (u : ℝ → ℝ) :
    boundaryL2NormSqOn γDeriv ω u = ∫ t in ω, (u t) ^ 2 * ‖γDeriv t‖ := rfl

/-- Nonnegativity of `boundaryL2NormSqOn`. -/
theorem boundaryL2NormSqOn_nonneg (ω : Set ℝ) (u : ℝ → ℝ) :
    0 ≤ boundaryL2NormSqOn γDeriv ω u :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
    mul_nonneg (sq_nonneg _) (norm_nonneg _))

/-- Quadratic scaling of `boundaryL2NormSqOn`. -/
theorem boundaryL2NormSqOn_smul (ω : Set ℝ) (c : ℝ) (u : ℝ → ℝ) :
    boundaryL2NormSqOn γDeriv ω (fun t ↦ c * u t) = c ^ 2 * boundaryL2NormSqOn γDeriv ω u := by
  simp only [boundaryL2NormSqOn_def, ← integral_const_mul]; congr 1 with t; ring

/-- Subset monotonicity of `boundaryL2NormSqOn` for integrable squares. -/
theorem boundaryL2NormSqOn_mono {ω₁ ω₂ : Set ℝ} (hsub : ω₁ ⊆ ω₂) (u : ℝ → ℝ)
    (hint : IntegrableOn (fun t ↦ (u t) ^ 2 * ‖γDeriv t‖) ω₂ volume) :
    boundaryL2NormSqOn γDeriv ω₁ u ≤ boundaryL2NormSqOn γDeriv ω₂ u :=
  setIntegral_mono_set hint
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _))
    (Filter.Eventually.of_forall hsub)

/-- Finite additivity of `boundaryL2NormSqOn` over disjoint parameter subsets. -/
theorem boundaryL2NormSqOn_union {ω₁ ω₂ : Set ℝ}
    (hdisj : Disjoint ω₁ ω₂) (hω₂ : MeasurableSet ω₂) (u : ℝ → ℝ)
    (h₁ : IntegrableOn (fun t ↦ (u t) ^ 2 * ‖γDeriv t‖) ω₁ volume)
    (h₂ : IntegrableOn (fun t ↦ (u t) ^ 2 * ‖γDeriv t‖) ω₂ volume) :
    boundaryL2NormSqOn γDeriv (ω₁ ∪ ω₂) u =
      boundaryL2NormSqOn γDeriv ω₁ u + boundaryL2NormSqOn γDeriv ω₂ u :=
  setIntegral_union hdisj hω₂ h₁ h₂

/-- Oriented squared $L^2(\Gamma)$ norm $\int_a^b u(t)^2 \|\gamma'(t)\|\,\mathrm{d}t$. -/
noncomputable def boundaryL2NormSq (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, (u t) ^ 2 * ‖γDeriv t‖

theorem boundaryL2NormSq_def (a b : ℝ) (u : ℝ → ℝ) :
    boundaryL2NormSq γDeriv a b u = ∫ t in a..b, (u t) ^ 2 * ‖γDeriv t‖ := rfl

@[simp, grind =]
theorem boundaryL2NormSq_apply (a b : ℝ) (u : ℝ → ℝ) :
    boundaryL2NormSq γDeriv a b u = ∫ t in a..b, (u t) ^ 2 * ‖γDeriv t‖ := rfl

/-- `boundaryL2NormSq` equals the diagonal of `boundaryL2Inner`. -/
theorem boundaryL2NormSq_eq_inner_self (a b : ℝ) (u : ℝ → ℝ) :
    boundaryL2NormSq γDeriv a b u = boundaryL2Inner γDeriv a b u u :=
  intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- For $a \le b$, `boundaryL2NormSq` equals `boundaryL2NormSqOn` on $(a, b]$. -/
theorem boundaryL2NormSq_eq_on_Ioc {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    boundaryL2NormSq γDeriv a b u = boundaryL2NormSqOn γDeriv (Ioc a b) u :=
  intervalIntegral.integral_of_le hab

/-- Nonnegativity of `boundaryL2NormSq` for $a \le b$. -/
theorem boundaryL2NormSq_nonneg {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    0 ≤ boundaryL2NormSq γDeriv a b u :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)

/-- Quadratic scaling of `boundaryL2NormSq`. -/
theorem boundaryL2NormSq_smul (a b c : ℝ) (u : ℝ → ℝ) :
    boundaryL2NormSq γDeriv a b (fun t ↦ c * u t) = c ^ 2 * boundaryL2NormSq γDeriv a b u := by
  simp only [boundaryL2NormSq_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Parametrized boundary $L^2$ integral mean
$\langle u, 1 \rangle_\Gamma = \int_a^b u(t)\,\|\gamma'(t)\|\,\mathrm{d}t$. -/
noncomputable def boundaryMeanL2 (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  boundaryL2Inner γDeriv a b u (fun _ ↦ 1)

theorem boundaryMeanL2_def (a b : ℝ) (u : ℝ → ℝ) :
    boundaryMeanL2 γDeriv a b u = boundaryL2Inner γDeriv a b u (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem boundaryMeanL2_apply (a b : ℝ) (u : ℝ → ℝ) :
    boundaryMeanL2 γDeriv a b u = ∫ t in a..b, u t * ‖γDeriv t‖ := by
  simp [boundaryMeanL2_def]

/-- The boundary mean of the constant function $1$ equals the curve arclength. -/
theorem boundaryMeanL2_const_one (a b : ℝ) :
    boundaryMeanL2 γDeriv a b (fun _ ↦ 1) = curveArclength γDeriv a b := by
  simp [boundaryMeanL2_apply]

/-- Parametrized squared $H^1(\Gamma)$ norm
$\|u\|_{H^1(\Gamma)}^2 = \|u\|_{L^2(\Gamma)}^2 + \|\partial_\Gamma u\|_{L^2(\Gamma)}^2$
for a parameter-side function `u` and its arclength derivative `dΓu` along $\gamma$. -/
noncomputable def boundaryH1NormSq (a b : ℝ) (u dΓu : ℝ → ℝ) : ℝ :=
  boundaryL2NormSq γDeriv a b u + boundaryL2NormSq γDeriv a b dΓu

theorem boundaryH1NormSq_def (a b : ℝ) (u dΓu : ℝ → ℝ) :
    boundaryH1NormSq γDeriv a b u dΓu =
      boundaryL2NormSq γDeriv a b u + boundaryL2NormSq γDeriv a b dΓu := rfl

@[simp, grind =]
theorem boundaryH1NormSq_apply (a b : ℝ) (u dΓu : ℝ → ℝ) :
    boundaryH1NormSq γDeriv a b u dΓu =
      boundaryL2NormSq γDeriv a b u + boundaryL2NormSq γDeriv a b dΓu := rfl

/-- Nonnegativity of `boundaryH1NormSq` for $a \le b$. -/
theorem boundaryH1NormSq_nonneg {a b : ℝ} (hab : a ≤ b) (u dΓu : ℝ → ℝ) :
    0 ≤ boundaryH1NormSq γDeriv a b u dΓu :=
  add_nonneg (boundaryL2NormSq_nonneg γDeriv hab u) (boundaryL2NormSq_nonneg γDeriv hab dΓu)

/-- Quadratic scaling of `boundaryH1NormSq`. -/
theorem boundaryH1NormSq_smul (a b c : ℝ) (u dΓu : ℝ → ℝ) :
    boundaryH1NormSq γDeriv a b (fun t ↦ c * u t) (fun t ↦ c * dΓu t) =
      c ^ 2 * boundaryH1NormSq γDeriv a b u dΓu := by
  rw [boundaryH1NormSq_def, boundaryH1NormSq_def, boundaryL2NormSq_smul, boundaryL2NormSq_smul]
  ring

/-- Parametrized arclength-derivative formula for `boundaryH1NormSq`: when
`dΓu t = arclengthDerivParam u' γDeriv t = u' t / ‖γDeriv t‖`,
$\|u\|_{H^1(\Gamma)}^2 = \|u\|_{L^2(\Gamma)}^2 + \int_a^b (u'(t))^2 / \|\gamma'(t)\|\,\mathrm{d}t$.
-/
theorem boundaryH1NormSq_eq_add_arclengthDerivParam (a b : ℝ) (u dΓu u' : ℝ → ℝ)
    (hdΓ : ∀ t ∈ uIcc a b, dΓu t = arclengthDerivParam u' γDeriv t) :
    boundaryH1NormSq γDeriv a b u dΓu =
      boundaryL2NormSq γDeriv a b u + ∫ t in a..b, (u' t) ^ 2 / ‖γDeriv t‖ := by
  rw [boundaryH1NormSq_def, boundaryL2NormSq_def γDeriv a b dΓu]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [hdΓ t ht, arclengthDerivParam_def]
  by_cases hn : ‖γDeriv t‖ = 0
  · rw [hn, div_zero, zero_pow two_ne_zero, zero_mul, div_zero]
  · rw [div_pow, sq ‖γDeriv t‖, div_mul_eq_mul_div, mul_div_mul_right _ _ hn]

/-- $H^1(\Gamma) \hookrightarrow C^0(\Gamma)$ oscillation bound: if $u : \mathbb{R} \to \mathbb{R}$
has interval-integrable derivative $u'$ on $[a, b]$ ($a \le b$), then for all $s, t \in [a, b]$,
$|u(s) - u(t)| \le \int_a^b |u'(\tau)|\,\mathrm{d}\tau$. -/
theorem oscillation_comp_curve_le_integral_abs_deriv
    (u u' : ℝ → ℝ) {a b s t : ℝ} (hab : a ≤ b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hderiv : ∀ τ ∈ Icc a b, HasDerivAt u (u' τ) τ)
    (hint : IntervalIntegrable u' volume a b) :
    |u s - u t| ≤ ∫ τ in a..b, |u' τ| := by
  have hsub : uIcc t s ⊆ Icc a b := uIcc_subset_Icc ht hs
  have hint_ts : IntervalIntegrable u' volume t s := hint.mono_set (by rwa [uIcc_of_le hab])
  have hftc : ∫ τ in t..s, u' τ = u s - u t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hderiv τ (hsub hτ)) hint_ts
  have hmono_Ioc : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ b →
      ∫ τ in p..q, |u' τ| ≤ ∫ τ in a..b, |u' τ| := fun hap hpq hqb ↦ by
    rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hint.abs.1
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc hap hqb))
  rw [← hftc]
  rcases le_total t s with hts | hst
  · exact (intervalIntegral.abs_integral_le_integral_abs hts).trans (hmono_Ioc ht.1 hts hs.2)
  · rw [intervalIntegral.integral_symm s t, abs_neg]
    exact (intervalIntegral.abs_integral_le_integral_abs hst).trans (hmono_Ioc hs.1 hst ht.2)

/-- Sobolev–Slobodeckij $H^{1/2}$ kernel $(u(s) - u(t))^2 / \|\gamma(s) - \gamma(t)\|^2$ along a
curve parametrization $\gamma$. On the diagonal $\gamma(s) = \gamma(t)$, Lean's division-by-zero
convention assigns `0`. -/
noncomputable def slobodeckijKernel (u : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (u s - u t) ^ 2 / ‖γ s - γ t‖ ^ 2

theorem slobodeckijKernel_def (u : ℝ → ℝ) (s t : ℝ) :
    slobodeckijKernel γ u s t = (u s - u t) ^ 2 / ‖γ s - γ t‖ ^ 2 := rfl

@[simp, grind =]
theorem slobodeckijKernel_apply (u : ℝ → ℝ) (s t : ℝ) :
    slobodeckijKernel γ u s t = (u s - u t) ^ 2 / ‖γ s - γ t‖ ^ 2 := rfl

/-- Nonnegativity of `slobodeckijKernel`. -/
theorem slobodeckijKernel_nonneg (u : ℝ → ℝ) (s t : ℝ) : 0 ≤ slobodeckijKernel γ u s t :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Symmetry of `slobodeckijKernel` in `(s, t)`. -/
theorem slobodeckijKernel_comm (u : ℝ → ℝ) (s t : ℝ) :
    slobodeckijKernel γ u s t = slobodeckijKernel γ u t s := by
  rw [slobodeckijKernel_def, slobodeckijKernel_def, norm_sub_rev]; congr 1; ring

/-- Vanishing of `slobodeckijKernel` on the diagonal `s = t`. -/
theorem slobodeckijKernel_self (u : ℝ → ℝ) (t : ℝ) : slobodeckijKernel γ u t t = 0 := by simp

/-- Vanishing of `slobodeckijKernel` on constant functions. -/
theorem slobodeckijKernel_const (c s t : ℝ) : slobodeckijKernel γ (fun _ ↦ c) s t = 0 := by simp

/-- Quadratic scaling of `slobodeckijKernel`. -/
theorem slobodeckijKernel_smul (c : ℝ) (u : ℝ → ℝ) (s t : ℝ) :
    slobodeckijKernel γ (fun τ ↦ c * u τ) s t = c ^ 2 * slobodeckijKernel γ u s t := by
  rw [slobodeckijKernel_def, slobodeckijKernel_def,
    show (c * u s - c * u t) ^ 2 = c ^ 2 * (u s - u t) ^ 2 by ring, mul_div_assoc]

/-- Weighted Slobodeckij integrand on $\mathbb{R} \times \mathbb{R}$,
$\frac{(u(s) - u(t))^2}{\|\gamma(s) - \gamma(t)\|^2} \|\gamma'(s)\| \|\gamma'(t)\|$. -/
noncomputable def slobodeckijIntegrand (u : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  slobodeckijKernel γ u p.1 p.2 * ‖γDeriv p.1‖ * ‖γDeriv p.2‖

theorem slobodeckijIntegrand_def (u : ℝ → ℝ) (p : ℝ × ℝ) :
    slobodeckijIntegrand γ γDeriv u p =
      slobodeckijKernel γ u p.1 p.2 * ‖γDeriv p.1‖ * ‖γDeriv p.2‖ := rfl

@[simp, grind =]
theorem slobodeckijIntegrand_apply (u : ℝ → ℝ) (s t : ℝ) :
    slobodeckijIntegrand γ γDeriv u (s, t) =
      slobodeckijKernel γ u s t * ‖γDeriv s‖ * ‖γDeriv t‖ := rfl

/-- Nonnegativity of `slobodeckijIntegrand`. -/
theorem slobodeckijIntegrand_nonneg (u : ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ slobodeckijIntegrand γ γDeriv u p :=
  mul_nonneg (mul_nonneg (slobodeckijKernel_nonneg γ u p.1 p.2) (norm_nonneg _)) (norm_nonneg _)

/-- Symmetry of `slobodeckijIntegrand` under `Prod.swap`. -/
theorem slobodeckijIntegrand_swap (u : ℝ → ℝ) (p : ℝ × ℝ) :
    slobodeckijIntegrand γ γDeriv u p.swap = slobodeckijIntegrand γ γDeriv u p := by
  rcases p with ⟨s, t⟩
  simp only [Prod.swap_prod_mk, slobodeckijIntegrand_apply, slobodeckijKernel_comm γ u t s]; ring

/-- Local squared Sobolev–Slobodeckij seminorm $|u|_{H^{1/2}(\omega)}^2$ over $\omega \subseteq
\mathbb{R}$. -/
noncomputable def slobodeckijSeminormSqOn (ω : Set ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ s in ω, ∫ t in ω, slobodeckijIntegrand γ γDeriv u (s, t)

theorem slobodeckijSeminormSqOn_def (ω : Set ℝ) (u : ℝ → ℝ) :
    slobodeckijSeminormSqOn γ γDeriv ω u =
      ∫ s in ω, ∫ t in ω, slobodeckijIntegrand γ γDeriv u (s, t) := rfl

@[simp, grind =]
theorem slobodeckijSeminormSqOn_apply (ω : Set ℝ) (u : ℝ → ℝ) :
    slobodeckijSeminormSqOn γ γDeriv ω u =
      ∫ s in ω, ∫ t in ω, slobodeckijIntegrand γ γDeriv u (s, t) := rfl

/-- Cross-interaction Slobodeckij integral between two parameter subsets $\omega_1, \omega_2$. -/
noncomputable def slobodeckijCrossIntegral (ω₁ ω₂ : Set ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ s in ω₁, ∫ t in ω₂, slobodeckijIntegrand γ γDeriv u (s, t)

theorem slobodeckijCrossIntegral_def (ω₁ ω₂ : Set ℝ) (u : ℝ → ℝ) :
    slobodeckijCrossIntegral γ γDeriv ω₁ ω₂ u =
      ∫ s in ω₁, ∫ t in ω₂, slobodeckijIntegrand γ γDeriv u (s, t) := rfl

@[simp, grind =]
theorem slobodeckijCrossIntegral_apply (ω₁ ω₂ : Set ℝ) (u : ℝ → ℝ) :
    slobodeckijCrossIntegral γ γDeriv ω₁ ω₂ u =
      ∫ s in ω₁, ∫ t in ω₂, slobodeckijIntegrand γ γDeriv u (s, t) := rfl

/-- Nonnegativity of `slobodeckijSeminormSqOn`. -/
theorem slobodeckijSeminormSqOn_nonneg (ω : Set ℝ) (u : ℝ → ℝ) :
    0 ≤ slobodeckijSeminormSqOn γ γDeriv ω u :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
      slobodeckijIntegrand_nonneg γ γDeriv u _))

/-- Nonnegativity of `slobodeckijCrossIntegral`. -/
theorem slobodeckijCrossIntegral_nonneg (ω₁ ω₂ : Set ℝ) (u : ℝ → ℝ) :
    0 ≤ slobodeckijCrossIntegral γ γDeriv ω₁ ω₂ u :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
      slobodeckijIntegrand_nonneg γ γDeriv u _))

/-- Vanishing of `slobodeckijSeminormSqOn` on constants. -/
theorem slobodeckijSeminormSqOn_const (ω : Set ℝ) (c : ℝ) :
    slobodeckijSeminormSqOn γ γDeriv ω (fun _ ↦ c) = 0 := by simp [slobodeckijIntegrand_apply]

/-- Quadratic scaling of `slobodeckijSeminormSqOn`. -/
theorem slobodeckijSeminormSqOn_smul (ω : Set ℝ) (c : ℝ) (u : ℝ → ℝ) :
    slobodeckijSeminormSqOn γ γDeriv ω (fun τ ↦ c * u τ) =
      c ^ 2 * slobodeckijSeminormSqOn γ γDeriv ω u := by
  simp only [slobodeckijSeminormSqOn_def, slobodeckijIntegrand_apply, slobodeckijKernel_smul]
  rw [← integral_const_mul]; congr 1 with s; rw [← integral_const_mul]; congr 1 with t; ring

/-- Symmetry of `slobodeckijCrossIntegral` for integrable cross-terms via Fubini's theorem. -/
theorem slobodeckijCrossIntegral_comm {ω₁ ω₂ : Set ℝ} (u : ℝ → ℝ)
    (hint : IntegrableOn (slobodeckijIntegrand γ γDeriv u) (ω₁ ×ˢ ω₂) (volume.prod volume)) :
    slobodeckijCrossIntegral γ γDeriv ω₁ ω₂ u = slobodeckijCrossIntegral γ γDeriv ω₂ ω₁ u := by
  have hint' : Integrable (slobodeckijIntegrand γ γDeriv u)
      ((volume.restrict ω₁).prod (volume.restrict ω₂)) := by rwa [Measure.prod_restrict]
  rw [slobodeckijCrossIntegral_def, slobodeckijCrossIntegral_def,
    ← integral_prod _ hint', integral_prod_symm _ hint']
  congr 1 with t; congr 1 with s; exact (slobodeckijIntegrand_swap γ γDeriv u (s, t)).symm

/-- Subset monotonicity of `slobodeckijSeminormSqOn`. -/
theorem slobodeckijSeminormSqOn_mono (u : ℝ → ℝ) {ω₁ ω₂ : Set ℝ} (hsub : ω₁ ⊆ ω₂)
    (hint : IntegrableOn (slobodeckijIntegrand γ γDeriv u) (ω₂ ×ˢ ω₂) (volume.prod volume)) :
    slobodeckijSeminormSqOn γ γDeriv ω₁ u ≤ slobodeckijSeminormSqOn γ γDeriv ω₂ u := by
  rw [slobodeckijSeminormSqOn_def, slobodeckijSeminormSqOn_def,
    ← setIntegral_prod _ (hint.mono_set (prod_mono hsub hsub)), ← setIntegral_prod _ hint]
  exact setIntegral_mono_set hint
    (Filter.Eventually.of_forall (slobodeckijIntegrand_nonneg γ γDeriv u))
    (Filter.Eventually.of_forall (prod_mono hsub hsub))

/-- **Union-additivity of the Slobodeckij seminorm** (Faermann two-element patch splitting):
for disjoint measurable subsets $\omega_1, \omega_2 \subseteq \mathbb{R}$ on whose union the
Slobodeckij integrand is integrable,
$|u|_{H^{1/2}(\omega_1 \cup \omega_2)}^2 =
|u|_{H^{1/2}(\omega_1)}^2 + |u|_{H^{1/2}(\omega_2)}^2 +
2\,\mathrm{slobodeckijCrossIntegral}(\omega_1, \omega_2)$. -/
theorem slobodeckijSeminormSqOn_union_eq (u : ℝ → ℝ)
    {ω₁ ω₂ : Set ℝ} (hdisj : Disjoint ω₁ ω₂)
    (hω₁ : MeasurableSet ω₁) (hω₂ : MeasurableSet ω₂)
    (hint : IntegrableOn (slobodeckijIntegrand γ γDeriv u)
      ((ω₁ ∪ ω₂) ×ˢ (ω₁ ∪ ω₂)) (volume.prod volume)) :
    slobodeckijSeminormSqOn γ γDeriv (ω₁ ∪ ω₂) u =
      slobodeckijSeminormSqOn γ γDeriv ω₁ u +
      slobodeckijSeminormSqOn γ γDeriv ω₂ u +
      2 * slobodeckijCrossIntegral γ γDeriv ω₁ ω₂ u := by
  have h11 := hint.mono_set (prod_mono subset_union_left subset_union_left)
  have h12 := hint.mono_set (prod_mono subset_union_left subset_union_right)
  have h21 := hint.mono_set (prod_mono subset_union_right subset_union_left)
  have h22 := hint.mono_set (prod_mono subset_union_right subset_union_right)
  have h1u := hint.mono_set (prod_mono subset_union_left subset_rfl)
  have h2u := hint.mono_set (prod_mono subset_union_right subset_rfl)
  have hd_outer : Disjoint (ω₁ ×ˢ (ω₁ ∪ ω₂)) (ω₂ ×ˢ (ω₁ ∪ ω₂)) :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ Set.disjoint_left.mp hdisj hp1.1 hp2.1
  have hd_1 : Disjoint (ω₁ ×ˢ ω₁) (ω₁ ×ˢ ω₂) :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ Set.disjoint_left.mp hdisj hp1.2 hp2.2
  have hd_2 : Disjoint (ω₂ ×ˢ ω₁) (ω₂ ×ˢ ω₂) :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ Set.disjoint_left.mp hdisj hp1.2 hp2.2
  rw [slobodeckijSeminormSqOn_def, ← setIntegral_prod _ hint, union_prod,
    setIntegral_union hd_outer (hω₂.prod (hω₁.union hω₂)) h1u h2u,
    prod_union, setIntegral_union hd_1 (hω₁.prod hω₂) h11 h12,
    prod_union, setIntegral_union hd_2 (hω₂.prod hω₂) h21 h22,
    setIntegral_prod _ h11, setIntegral_prod _ h12,
    setIntegral_prod _ h21, setIntegral_prod _ h22]
  change slobodeckijSeminormSqOn γ γDeriv ω₁ u + slobodeckijCrossIntegral γ γDeriv ω₁ ω₂ u +
      (slobodeckijCrossIntegral γ γDeriv ω₂ ω₁ u + slobodeckijSeminormSqOn γ γDeriv ω₂ u) = _
  rw [← slobodeckijCrossIntegral_comm γ γDeriv u h12]; ring

/-- Global squared Sobolev–Slobodeckij seminorm on $(a, b]$. -/
noncomputable def slobodeckijSeminormSq (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  slobodeckijSeminormSqOn γ γDeriv (Ioc a b) u

theorem slobodeckijSeminormSq_def (a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijSeminormSq γ γDeriv a b u = slobodeckijSeminormSqOn γ γDeriv (Ioc a b) u := rfl

@[simp, grind =]
theorem slobodeckijSeminormSq_apply (a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijSeminormSq γ γDeriv a b u = slobodeckijSeminormSqOn γ γDeriv (Ioc a b) u := rfl

/-- Nonnegativity of `slobodeckijSeminormSq`. -/
theorem slobodeckijSeminormSq_nonneg (a b : ℝ) (u : ℝ → ℝ) :
    0 ≤ slobodeckijSeminormSq γ γDeriv a b u :=
  slobodeckijSeminormSqOn_nonneg γ γDeriv (Ioc a b) u

/-- Interval splitting identity for `slobodeckijSeminormSq`: for $a \le b \le c$,
$|u|_{H^{1/2}(a, c]}^2 = |u|_{H^{1/2}(a, b]}^2 + |u|_{H^{1/2}(b, c]}^2 +
2\,\mathrm{slobodeckijCrossIntegral}((a, b], (b, c])$. -/
theorem slobodeckijSeminormSq_split_eq (u : ℝ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hint : IntegrableOn (slobodeckijIntegrand γ γDeriv u)
      (Ioc a c ×ˢ Ioc a c) (volume.prod volume)) :
    slobodeckijSeminormSq γ γDeriv a c u =
      slobodeckijSeminormSq γ γDeriv a b u +
      slobodeckijSeminormSq γ γDeriv b c u +
      2 * slobodeckijCrossIntegral γ γDeriv (Ioc a b) (Ioc b c) u := by
  have hunion : Ioc a b ∪ Ioc b c = Ioc a c := Ioc_union_Ioc_eq_Ioc hab hbc
  have hdisj : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
  rw [slobodeckijSeminormSq_def, slobodeckijSeminormSq_def, slobodeckijSeminormSq_def, ← hunion]
  exact slobodeckijSeminormSqOn_union_eq γ γDeriv u hdisj measurableSet_Ioc measurableSet_Ioc
    (hunion ▸ hint)

/-- Squared Sobolev–Slobodeckij $H^{1/2}(\Gamma)$ norm
$\|u\|_{H^{1/2}(\Gamma)}^2 = \|u\|_{L^2(\Gamma)}^2 + |u|_{H^{1/2}(\Gamma)}^2$. -/
noncomputable def boundaryHHalfNormSq (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  boundaryL2NormSq γDeriv a b u + slobodeckijSeminormSq γ γDeriv a b u

theorem boundaryHHalfNormSq_def (a b : ℝ) (u : ℝ → ℝ) :
    boundaryHHalfNormSq γ γDeriv a b u =
      boundaryL2NormSq γDeriv a b u + slobodeckijSeminormSq γ γDeriv a b u := rfl

@[simp, grind =]
theorem boundaryHHalfNormSq_apply (a b : ℝ) (u : ℝ → ℝ) :
    boundaryHHalfNormSq γ γDeriv a b u =
      boundaryL2NormSq γDeriv a b u + slobodeckijSeminormSq γ γDeriv a b u := rfl

/-- Nonnegativity of `boundaryHHalfNormSq` for $a \le b$. -/
theorem boundaryHHalfNormSq_nonneg {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    0 ≤ boundaryHHalfNormSq γ γDeriv a b u :=
  add_nonneg (boundaryL2NormSq_nonneg γDeriv hab u) (slobodeckijSeminormSq_nonneg γ γDeriv a b u)

/-- Quadratic scaling of `boundaryHHalfNormSq`. -/
theorem boundaryHHalfNormSq_smul (a b c : ℝ) (u : ℝ → ℝ) :
    boundaryHHalfNormSq γ γDeriv a b (fun τ ↦ c * u τ) =
      c ^ 2 * boundaryHHalfNormSq γ γDeriv a b u := by
  rw [boundaryHHalfNormSq_def, boundaryHHalfNormSq_def, boundaryL2NormSq_smul,
    slobodeckijSeminormSq_def, slobodeckijSeminormSq_def, slobodeckijSeminormSqOn_smul]; ring

end BoundarySobolev

/-! ### Section 2: Support-Restricted ($\widetilde{H}$) and Zero-Mean ($H_0$) Boundary Spaces -/

section BoundarySubspaces

/-- Membership in the support-restricted boundary space $\widetilde{H}(\Gamma)$: a function
$u : \alpha \to \mathbb{R}$ vanishes identically outside $\Gamma \subseteq \alpha$. -/
def MemTildeBoundarySpace {α : Type*} (Γ : Set α) (u : α → ℝ) : Prop :=
  ∀ x, x ∉ Γ → u x = 0

theorem memTildeBoundarySpace_def {α : Type*} (Γ : Set α) (u : α → ℝ) :
    MemTildeBoundarySpace Γ u ↔ ∀ x, x ∉ Γ → u x = 0 := Iff.rfl

@[simp, grind =]
theorem memTildeBoundarySpace_iff {α : Type*} (Γ : Set α) (u : α → ℝ) :
    MemTildeBoundarySpace Γ u ↔ ∀ x, x ∉ Γ → u x = 0 := Iff.rfl

/-- Equivalently, `MemTildeBoundarySpace Γ u` means `Function.support u ⊆ Γ`. -/
theorem memTildeBoundarySpace_iff_support_subset {α : Type*} (Γ : Set α) (u : α → ℝ) :
    MemTildeBoundarySpace Γ u ↔ Function.support u ⊆ Γ :=
  ⟨fun h x hx ↦ by by_contra hxΓ; exact hx (h x hxΓ),
   fun h x hxΓ ↦ by by_contra hu; exact hxΓ (h hu)⟩

/-- On a closed boundary $\Gamma = \mathrm{Set.univ}$, every function belongs to
`MemTildeBoundarySpace Set.univ`. -/
theorem memTildeBoundarySpace_univ {α : Type*} (u : α → ℝ) :
    MemTildeBoundarySpace (Set.univ : Set α) u :=
  fun _ h ↦ (h (Set.mem_univ _)).elim

/-- Support-restricted functions vanishing outside $\Gamma$ form an $\mathbb{R}$-submodule of
$\alpha \to \mathbb{R}$. -/
def tildeBoundarySubmodule {α : Type*} (Γ : Set α) : Submodule ℝ (α → ℝ) where
  carrier := {u | MemTildeBoundarySpace Γ u}
  zero_mem' _ _ := rfl
  add_mem' hu hv x hx := by simp [hu x hx, hv x hx]
  smul_mem' _ _ hu x hx := by simp [hu x hx]

@[simp, grind =]
theorem mem_tildeBoundarySubmodule {α : Type*} (Γ : Set α) (u : α → ℝ) :
    u ∈ tildeBoundarySubmodule Γ ↔ MemTildeBoundarySpace Γ u := Iff.rfl

/-- Monotonicity of `tildeBoundarySubmodule` in $\Gamma$. -/
theorem tildeBoundarySubmodule_mono {α : Type*} {Γ₁ Γ₂ : Set α} (hsub : Γ₁ ⊆ Γ₂) :
    tildeBoundarySubmodule Γ₁ ≤ tildeBoundarySubmodule Γ₂ :=
  fun _ hu x hx₂ ↦ hu x fun hx₁ ↦ hx₂ (hsub hx₁)

section ZeroMean

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Membership in the zero-mean boundary space $H_0 = \{u \in E : \mu(u) = 0\}$ for a linear mean
functional $\mu : E \to_\ell \mathbb{R}$. -/
def MemZeroMeanBoundarySpace (μ : E →ₗ[ℝ] ℝ) (u : E) : Prop :=
  μ u = 0

theorem memZeroMeanBoundarySpace_def (μ : E →ₗ[ℝ] ℝ) (u : E) :
    MemZeroMeanBoundarySpace μ u ↔ μ u = 0 := Iff.rfl

@[simp, grind =]
theorem memZeroMeanBoundarySpace_iff (μ : E →ₗ[ℝ] ℝ) (u : E) :
    MemZeroMeanBoundarySpace μ u ↔ μ u = 0 := Iff.rfl

/-- The zero-mean boundary subspace $H_0 = \ker \mu$ as a `Submodule ℝ E`. -/
def zeroMeanBoundarySubspace (μ : E →ₗ[ℝ] ℝ) : Submodule ℝ E :=
  LinearMap.ker μ

theorem zeroMeanBoundarySubspace_def (μ : E →ₗ[ℝ] ℝ) :
    zeroMeanBoundarySubspace μ = LinearMap.ker μ := rfl

@[simp, grind =]
theorem mem_zeroMeanBoundarySubspace (μ : E →ₗ[ℝ] ℝ) (u : E) :
    u ∈ zeroMeanBoundarySubspace μ ↔ μ u = 0 := Iff.rfl

/-- Algebraic zero-mean projection along a reference vector $e_0$:
$P_0(u) = u - \frac{\mu(u)}{\mu(e_0)} e_0$. -/
noncomputable def zeroMeanProjection (μ : E →ₗ[ℝ] ℝ) (e₀ : E) : E →ₗ[ℝ] E :=
  LinearMap.id - ((μ e₀)⁻¹ • μ).smulRight e₀

theorem zeroMeanProjection_def (μ : E →ₗ[ℝ] ℝ) (e₀ : E) :
    zeroMeanProjection μ e₀ = LinearMap.id - ((μ e₀)⁻¹ • μ).smulRight e₀ := rfl

@[simp, grind =]
theorem zeroMeanProjection_apply (μ : E →ₗ[ℝ] ℝ) (e₀ u : E) :
    zeroMeanProjection μ e₀ u = u - (μ u / μ e₀) • e₀ := by
  simp only [zeroMeanProjection_def, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- When $\mu(e_0) \ne 0$, `zeroMeanProjection μ e₀ u` has zero mean. -/
theorem mean_zeroMeanProjection_eq_zero (μ : E →ₗ[ℝ] ℝ) {e₀ : E} (he₀ : μ e₀ ≠ 0) (u : E) :
    μ (zeroMeanProjection μ e₀ u) = 0 := by
  rw [zeroMeanProjection_apply, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he₀, sub_self]

/-- `zeroMeanProjection μ e₀ u` belongs to `zeroMeanBoundarySubspace μ` whenever $\mu(e_0) \ne 0$.
-/
theorem zeroMeanProjection_mem (μ : E →ₗ[ℝ] ℝ) {e₀ : E} (he₀ : μ e₀ ≠ 0) (u : E) :
    zeroMeanProjection μ e₀ u ∈ zeroMeanBoundarySubspace μ :=
  mean_zeroMeanProjection_eq_zero μ he₀ u

/-- Direct-sum decomposition $u = P_0(u) + (\mu(u)/\mu(e_0))\,e_0$ of every $u \in E$. -/
theorem eq_zeroMeanProjection_add_smul (μ : E →ₗ[ℝ] ℝ) (e₀ u : E) :
    u = zeroMeanProjection μ e₀ u + (μ u / μ e₀) • e₀ := by
  rw [zeroMeanProjection_apply, sub_add_cancel]

/-- Uniqueness of the scalar coefficient in $u = u_0 + c e_0$ with $u_0 \in \ker \mu$. -/
theorem coeff_eq_div_of_eq_add_smul (μ : E →ₗ[ℝ] ℝ) {e₀ u u₀ : E} {c : ℝ}
    (he₀ : μ e₀ ≠ 0) (hu₀ : μ u₀ = 0) (hdecomp : u = u₀ + c • e₀) :
    c = μ u / μ e₀ := by
  have hμu : μ u = c * μ e₀ := by rw [hdecomp, map_add, map_smul, smul_eq_mul, hu₀, zero_add]
  rw [hμu, mul_div_cancel_right₀ c he₀]

/-- Uniqueness of the zero-mean component in $u = u_0 + c e_0$ with $u_0 \in \ker \mu$. -/
theorem eq_zeroMeanProjection_of_eq_add_smul (μ : E →ₗ[ℝ] ℝ) {e₀ u u₀ : E} {c : ℝ}
    (he₀ : μ e₀ ≠ 0) (hu₀ : μ u₀ = 0) (hdecomp : u = u₀ + c • e₀) :
    u₀ = zeroMeanProjection μ e₀ u := by
  rw [zeroMeanProjection_apply, ← coeff_eq_div_of_eq_add_smul μ he₀ hu₀ hdecomp, hdecomp,
    add_sub_cancel_right]

/-- Idempotence of `zeroMeanProjection` when $\mu(e_0) \ne 0$. -/
theorem zeroMeanProjection_idem (μ : E →ₗ[ℝ] ℝ) {e₀ : E} (he₀ : μ e₀ ≠ 0) (u : E) :
    zeroMeanProjection μ e₀ (zeroMeanProjection μ e₀ u) = zeroMeanProjection μ e₀ u := by
  rw [zeroMeanProjection_apply, mean_zeroMeanProjection_eq_zero μ he₀ u,
    zero_div, zero_smul, sub_zero]

/-- Fixed-point characterization: `zeroMeanProjection μ e₀ u = u ↔ μ u = 0` when $\mu(e_0) \ne 0$.
-/
theorem zeroMeanProjection_eq_self_iff (μ : E →ₗ[ℝ] ℝ) {e₀ : E} (he₀ : μ e₀ ≠ 0) (u : E) :
    zeroMeanProjection μ e₀ u = u ↔ μ u = 0 :=
  ⟨fun h ↦ h ▸ mean_zeroMeanProjection_eq_zero μ he₀ u,
   fun hu ↦ by rw [zeroMeanProjection_apply, hu, zero_div, zero_smul, sub_zero]⟩

/-- Complementarity $E = \ker \mu \oplus \mathbb{R} \cdot e_0$ when $\mu(e_0) \ne 0$. -/
theorem isCompl_zeroMeanBoundarySubspace_span (μ : E →ₗ[ℝ] ℝ) {e₀ : E} (he₀ : μ e₀ ≠ 0) :
    IsCompl (zeroMeanBoundarySubspace μ) (Submodule.span ℝ {e₀}) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro u ⟨hu0, huspan⟩
    change u ∈ Submodule.span ℝ {e₀} at huspan
    rcases Submodule.mem_span_singleton.mp huspan with ⟨c, rfl⟩
    have hc : c * μ e₀ = 0 := by
      simpa only [SetLike.mem_coe, mem_zeroMeanBoundarySubspace, map_smul, smul_eq_mul] using hu0
    simp [(mul_eq_zero.mp hc).resolve_right he₀]
  · rw [codisjoint_iff, eq_top_iff]
    intro u _
    rw [eq_zeroMeanProjection_add_smul μ e₀ u]
    exact Submodule.add_mem_sup (zeroMeanProjection_mem μ he₀ u)
      (Submodule.mem_span_singleton.mpr ⟨μ u / μ e₀, rfl⟩)

end ZeroMean

end BoundarySubspaces

/-! ### Section 3: Stabilized Coercive Bilinear Forms and Galerkin / Stiffness Matrix Bridge -/

section StabilizedForms

section ContinuousForm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rank-one stabilized continuous bilinear form
$B_{\mu,\alpha}(u, v) = B(u, v) + \alpha\,\mu(u)\,\mu(v)$ bundled as a `ContinuousLinearMap`. -/
noncomputable def stabilizedForm
    (B : E →L[ℝ] E →L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (α : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  B + α • (μ.smulRight μ)

theorem stabilizedForm_def (B : E →L[ℝ] E →L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (α : ℝ) :
    stabilizedForm B μ α = B + α • (μ.smulRight μ) := rfl

@[simp, grind =]
theorem stabilizedForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (α : ℝ) (u v : E) :
    stabilizedForm B μ α u v = B u v + α * μ u * μ v := by
  simp only [stabilizedForm_def, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- On the diagonal, `stabilizedForm B μ α u u = B u u + α * (μ u) ^ 2`. -/
theorem stabilizedForm_apply_self (B : E →L[ℝ] E →L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (α : ℝ) (u : E) :
    stabilizedForm B μ α u u = B u u + α * (μ u) ^ 2 := by rw [stabilizedForm_apply]; ring

/-- Symmetry preservation: if `B` is symmetric, then `stabilizedForm B μ α` is symmetric. -/
theorem stabilizedForm_symm {B : E →L[ℝ] E →L[ℝ] ℝ} (hSymm : ∀ u v : E, B u v = B v u)
    (μ : E →L[ℝ] ℝ) (α : ℝ) (u v : E) :
    stabilizedForm B μ α u v = stabilizedForm B μ α v u := by
  rw [stabilizedForm_apply, stabilizedForm_apply, hSymm u v]; ring

/-- Coercivity of `stabilizedForm B μ α` from a Gårding-type inequality
$c \|u\|^2 \le B(u, u) + C (\mu(u))^2$ with $c > 0$, $C \ge 0$, $B(u, u) \ge 0$, and $\alpha > 0$.
-/
theorem isCoercive_stabilizedForm_of_add_sq
    {B : E →L[ℝ] E →L[ℝ] ℝ} {μ : E →L[ℝ] ℝ} {α c C : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hC : 0 ≤ C)
    (hpsd : ∀ u : E, 0 ≤ B u u)
    (hgard : ∀ u : E, c * ‖u‖ ^ 2 ≤ B u u + C * (μ u) ^ 2) :
    IsCoercive (stabilizedForm B μ α) := by
  set β : ℝ := min 1 (α / (C + 1))
  have hβ_pos : 0 < β := lt_min one_pos (div_pos hα (by positivity))
  have hβ_le_one : β ≤ 1 := min_le_left _ _
  have hβC : β * C ≤ α := by
    have h1 : β * (C + 1) ≤ α :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).mp (min_le_right _ _)
    nlinarith
  refine ⟨β * c, mul_pos hβ_pos hc, fun u ↦ ?_⟩
  rw [stabilizedForm_apply_self, show β * c * ‖u‖ * ‖u‖ = β * (c * ‖u‖ ^ 2) by ring]
  have h2 := mul_le_mul_of_nonneg_left (hgard u) hβ_pos.le
  have h3 : β * B u u ≤ B u u := by nlinarith [hpsd u]
  have h4 : (β * C) * (μ u) ^ 2 ≤ α * (μ u) ^ 2 :=
    mul_le_mul_of_nonneg_right hβC (sq_nonneg _)
  linarith

/-- **Full-space coercivity of the stabilized bilinear form** (closed-boundary hyper-singular
stabilization): if $B$ is symmetric, annihilates a reference vector $e_0$ with $\mu(e_0) \ne 0$,
and is $\alpha_0$-coercive on $\ker \mu$ with $\alpha_0 > 0$, then for every $\alpha > 0$,
`stabilizedForm B μ α` satisfies Mathlib's `IsCoercive` on all of $E$. -/
theorem isCoercive_stabilizedForm
    {B : E →L[ℝ] E →L[ℝ] ℝ} {μ : E →L[ℝ] ℝ} {e₀ : E} {α α₀ : ℝ}
    (hSymm : ∀ u v : E, B u v = B v u)
    (hBe₀ : ∀ v : E, B e₀ v = 0)
    (he₀ : μ e₀ ≠ 0)
    (hα : 0 < α) (hα₀ : 0 < α₀)
    (hcoer : ∀ u₀ : E, μ u₀ = 0 → α₀ * ‖u₀‖ ^ 2 ≤ B u₀ u₀) :
    IsCoercive (stabilizedForm B μ α) := by
  have hB_eq : ∀ u : E, B u u = B (zeroMeanProjection μ.toLinearMap e₀ u)
      (zeroMeanProjection μ.toLinearMap e₀ u) := fun u ↦ by
    have hBe₀R : ∀ v : E, B v e₀ = 0 := fun v ↦ (hSymm v e₀).trans (hBe₀ v)
    conv_lhs => rw [eq_zeroMeanProjection_add_smul μ.toLinearMap e₀ u]
    simp only [map_add, FunLike.coe_add, Pi.add_apply, map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hBe₀, hBe₀R, mul_zero, add_zero]
  have hpsd : ∀ u : E, 0 ≤ B u u := fun u ↦ by
    rw [hB_eq u]
    exact (mul_nonneg hα₀.le (sq_nonneg _)).trans
      (hcoer _ (mean_zeroMeanProjection_eq_zero μ.toLinearMap he₀ u))
  refine isCoercive_stabilizedForm_of_add_sq hα (half_pos hα₀)
    (by positivity : (0 : ℝ) ≤ α₀ * ‖e₀‖ ^ 2 / (μ e₀) ^ 2) hpsd fun u ↦ ?_
  set u₀ := zeroMeanProjection μ.toLinearMap e₀ u
  have hnorm : ‖u‖ ≤ ‖u₀‖ + |μ u / μ e₀| * ‖e₀‖ := by
    calc ‖u‖ = ‖u₀ + (μ u / μ e₀) • e₀‖ :=
          congrArg norm (eq_zeroMeanProjection_add_smul μ.toLinearMap e₀ u)
      _ ≤ ‖u₀‖ + ‖(μ u / μ e₀) • e₀‖ := norm_add_le _ _
      _ = ‖u₀‖ + |μ u / μ e₀| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖u‖ ^ 2 ≤ 2 * ‖u₀‖ ^ 2 + 2 * (μ u) ^ 2 * ‖e₀‖ ^ 2 / (μ e₀) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg u) hnorm 2
    have h2 : (‖u₀‖ + |μ u / μ e₀| * ‖e₀‖) ^ 2 ≤
        2 * ‖u₀‖ ^ 2 + 2 * (|μ u / μ e₀| * ‖e₀‖) ^ 2 := by
      nlinarith [sq_nonneg (‖u₀‖ - |μ u / μ e₀| * ‖e₀‖)]
    have h3 : 2 * (|μ u / μ e₀| * ‖e₀‖) ^ 2 = 2 * (μ u) ^ 2 * ‖e₀‖ ^ 2 / (μ e₀) ^ 2 := by
      rw [mul_pow, sq_abs, div_pow]; ring
    linarith
  have hcoer_u : α₀ * ‖u₀‖ ^ 2 ≤ B u u :=
    (hB_eq u).symm ▸ hcoer u₀ (mean_zeroMeanProjection_eq_zero μ.toLinearMap he₀ u)
  have hmul := mul_le_mul_of_nonneg_left hsq (half_pos hα₀).le
  have hrhs : (α₀ / 2) * (2 * ‖u₀‖ ^ 2 + 2 * (μ u) ^ 2 * ‖e₀‖ ^ 2 / (μ e₀) ^ 2) =
      α₀ * ‖u₀‖ ^ 2 + (α₀ * ‖e₀‖ ^ 2 / (μ e₀) ^ 2) * (μ u) ^ 2 := by ring
  linarith

end ContinuousForm

section GalerkinZeroMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Automatic zero-mean property of the stabilized Galerkin solution**:
if $e_0 \in V$ lies in the right kernel of $B$ ($B(v, e_0) = 0$ for all $v \in V$),
$\mu(e_0) \ne 0$, $\alpha \ne 0$, and $\ell(e_0) = 0$, then `u_V = hS.galerkinSolution V ℓ`
satisfies $\mu(u_V) = 0$. -/
theorem mean_galerkinSolution_stabilizedForm_eq_zero
    {B : E →L[ℝ] E →L[ℝ] ℝ} {μ : E →L[ℝ] ℝ} {α : ℝ}
    (hS : IsCoercive (stabilizedForm B μ α)) (V : Submodule ℝ E) [CompleteSpace V]
    {e₀ : E} (he₀V : e₀ ∈ V) (hBe₀ : ∀ v ∈ V, B v e₀ = 0)
    (hμe₀ : μ e₀ ≠ 0) (hα : α ≠ 0) {ℓ : StrongDual ℝ E} (hℓe₀ : ℓ e₀ = 0) :
    μ (hS.galerkinSolution V ℓ) = 0 := by
  have hvar := hS.apply_galerkinSolution_eq V ℓ he₀V
  rw [stabilizedForm_apply, hBe₀ _ (hS.galerkinSolution V ℓ).property, zero_add, hℓe₀] at hvar
  have hmul : (α * μ e₀) * μ (hS.galerkinSolution V ℓ) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hα hμe₀)

/-- **Unstabilized variational equation for the stabilized Galerkin solution**:
under the hypotheses of `mean_galerkinSolution_stabilizedForm_eq_zero`, the stabilized Galerkin
solution `u_V = hS.galerkinSolution V ℓ` solves $B(u_V, v) = \ell(v)$ for all $v \in V$. -/
theorem apply_galerkinSolution_stabilizedForm_eq
    {B : E →L[ℝ] E →L[ℝ] ℝ} {μ : E →L[ℝ] ℝ} {α : ℝ}
    (hS : IsCoercive (stabilizedForm B μ α)) (V : Submodule ℝ E) [CompleteSpace V]
    {e₀ : E} (he₀V : e₀ ∈ V) (hBe₀ : ∀ v ∈ V, B v e₀ = 0)
    (hμe₀ : μ e₀ ≠ 0) (hα : α ≠ 0) {ℓ : StrongDual ℝ E} (hℓe₀ : ℓ e₀ = 0) {v : E} (hv : v ∈ V) :
    B (hS.galerkinSolution V ℓ) v = ℓ v := by
  have hvar := hS.apply_galerkinSolution_eq V ℓ hv
  rw [stabilizedForm_apply,
    mean_galerkinSolution_stabilizedForm_eq_zero hS V he₀V hBe₀ hμe₀ hα hℓe₀,
    mul_zero, zero_mul, add_zero] at hvar
  exact hvar

/-- Underlying linear bilinear form `E →ₗ[ℝ] E →ₗ[ℝ] ℝ` of a continuous bilinear form
`B : E →L[ℝ] E →L[ℝ] ℝ`, for direct use with `Matrix.galerkinStiffness`. -/
def toBilinearLinearMap (B : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ B u v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem toBilinearLinearMap_def (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    toBilinearLinearMap B u v = B u v := rfl

@[simp, grind =]
theorem toBilinearLinearMap_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    toBilinearLinearMap B u v = B u v := rfl

/-- Rank-one decomposition of the Galerkin stiffness matrix of `stabilizedForm B μ α`:
`K_{B_{μ,α}, Φ} = K_{B, Φ} + α • Matrix.of (fun i j ↦ μ (Φ i) * μ (Φ j))`. -/
theorem galerkinStiffness_stabilizedForm_eq {I : Type*}
    (B : E →L[ℝ] E →L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (α : ℝ) (Φ : I → E) :
    Matrix.galerkinStiffness (toBilinearLinearMap (stabilizedForm B μ α)) Φ =
      Matrix.galerkinStiffness (toBilinearLinearMap B) Φ +
        α • Matrix.of (fun i j ↦ μ (Φ i) * μ (Φ j)) := by
  ext i j
  simp only [Matrix.galerkinStiffness_apply, toBilinearLinearMap_apply, stabilizedForm_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring

/-- Symmetric positive definiteness (`Matrix.PosDef`) of the Galerkin stiffness matrix of
`stabilizedForm B μ α` via `Matrix.posDef_galerkinStiffness`. -/
theorem posDef_galerkinStiffness_stabilizedForm {I : Type*} [Finite I]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {μ : E →L[ℝ] ℝ} {α : ℝ} {Φ : I → E}
    (hli : LinearIndependent ℝ Φ) (hSymm : ∀ u v : E, B u v = B v u)
    (hS : IsCoercive (stabilizedForm B μ α)) :
    (Matrix.galerkinStiffness (toBilinearLinearMap (stabilizedForm B μ α)) Φ).PosDef := by
  obtain ⟨c, hc, hcoer⟩ := hS
  refine Matrix.posDef_galerkinStiffness hli
    (fun u _ v _ ↦ stabilizedForm_symm hSymm μ α u v) hc fun w _ ↦ ?_
  rw [toBilinearLinearMap_apply]; linarith [hcoer w, show c * ‖w‖ ^ 2 = c * ‖w‖ * ‖w‖ by ring]

/-- Nonsingularity (`IsUnit`) of the Galerkin stiffness matrix of `stabilizedForm B μ α` via
`Matrix.isUnit_galerkinStiffness`. -/
theorem isUnit_galerkinStiffness_stabilizedForm {I : Type*} [Fintype I] [DecidableEq I]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {μ : E →L[ℝ] ℝ} {α : ℝ} {Φ : I → E}
    (hli : LinearIndependent ℝ Φ) (hS : IsCoercive (stabilizedForm B μ α)) :
    IsUnit (Matrix.galerkinStiffness (toBilinearLinearMap (stabilizedForm B μ α)) Φ) := by
  obtain ⟨c, hc, hcoer⟩ := hS
  refine Matrix.isUnit_galerkinStiffness hli hc fun w _ ↦ ?_
  rw [toBilinearLinearMap_apply]; linarith [hcoer w, show c * ‖w‖ ^ 2 = c * ‖w‖ * ‖w‖ by ring]

end GalerkinZeroMean

end StabilizedForms

/-! ### Section 4: Domain-Authentic Non-Vacuity and Negative Witnesses -/

section Witnesses

private noncomputable def planarDiffFunctional : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) 0 - EuclideanSpace.proj (𝕜 := ℝ) 1

private theorem planarDiffFunctional_apply (u : EuclideanSpace ℝ (Fin 2)) :
    planarDiffFunctional u = u 0 - u 1 := by
  simp only [planarDiffFunctional, FunLike.coe_sub, Pi.sub_apply, EuclideanSpace.coe_proj]

/-- Positive witness for `stabilizedForm`, `isCoercive_stabilizedForm`,
`mean_galerkinSolution_stabilizedForm_eq_zero`, and `posDef_galerkinStiffness_stabilizedForm` on
`EuclideanSpace ℝ (Fin 2)`: with $B(u, v) = (u_0 - u_1)(v_0 - v_1)$ (annihilating $e_0 = (1, 1)$),
mean functional $\mu(u) = u_0 + u_1$, stabilization $\alpha = 1$, and zero-mean forcing
$\ell(v) = v_0 - v_1$, the stabilized form is coercive, its Galerkin solution on $V = \top$ has
zero mean and solves $B(u, v) = \ell(v)$, and its standard-basis stiffness matrix is `PosDef`. -/
theorem exists_stabilizedForm_galerkin_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (μ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (hS : IsCoercive (stabilizedForm B μ 1)),
      μ (hS.galerkinSolution ⊤ ℓ) = 0 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), B (hS.galerkinSolution ⊤ ℓ) v = ℓ v) ∧
      (Matrix.galerkinStiffness (toBilinearLinearMap (stabilizedForm B μ 1))
        (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ))).PosDef := by
  let μ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    planarDiffFunctional.smulRight planarDiffFunctional
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hB_apply : ∀ u v : EuclideanSpace ℝ (Fin 2), B u v = (u 0 - u 1) * (v 0 - v 1) :=
    fun u v ↦ by simp [B, ContinuousLinearMap.smulRight_apply, planarDiffFunctional_apply]
  have hμ_apply : ∀ u : EuclideanSpace ℝ (Fin 2), μ u = u 0 + u 1 := fun u ↦ by
    simp only [μ, FunLike.coe_add, Pi.add_apply, EuclideanSpace.coe_proj]
  have hSymm : ∀ u v, B u v = B v u := fun u v ↦ by rw [hB_apply, hB_apply]; ring
  have hBe₀ : ∀ v, B e₀ v = 0 := fun v ↦ by rw [hB_apply]; simp [e₀]
  have he₀ : μ e₀ ≠ 0 := by rw [hμ_apply]; simp [e₀]
  have hcoer : ∀ u₀ : EuclideanSpace ℝ (Fin 2), μ u₀ = 0 → (2 : ℝ) * ‖u₀‖ ^ 2 ≤ B u₀ u₀ := by
    intro u₀ hμ0
    rw [hμ_apply] at hμ0
    rw [hB_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith
  have hS : IsCoercive (stabilizedForm B μ 1) :=
    isCoercive_stabilizedForm hSymm hBe₀ he₀ one_pos two_pos hcoer
  have hℓe₀ : planarDiffFunctional e₀ = 0 := by simp [planarDiffFunctional_apply, e₀]
  have hBe₀R : ∀ v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))), B v e₀ = 0 := fun v _ ↦ by
    rw [hSymm, hBe₀]
  have hli : LinearIndependent ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun (congrArg WithLp.ofLp hc) i
    fin_cases i <;> simpa [Fin.sum_univ_two] using hi
  refine ⟨B, μ, planarDiffFunctional, hS,
    mean_galerkinSolution_stabilizedForm_eq_zero hS ⊤ Submodule.mem_top hBe₀R he₀ one_ne_zero hℓe₀,
    fun v ↦ apply_galerkinSolution_stabilizedForm_eq hS ⊤ Submodule.mem_top hBe₀R he₀ one_ne_zero
      hℓe₀ Submodule.mem_top,
    posDef_galerkinStiffness_stabilizedForm hli hSymm hS⟩

/-- Negative witness: without stabilization ($\alpha = 0$), the singular form
$B(u, v) = (u_0 - u_1)(v_0 - v_1)$ on `EuclideanSpace ℝ (Fin 2)` is not coercive because it
vanishes on the nonzero constant vector $(1, 1)$. -/
theorem exists_not_isCoercive_unstabilized_witness :
    ∃ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧ (∀ u, 0 ≤ B u u) ∧ ¬ IsCoercive B := by
  let B := planarDiffFunctional.smulRight planarDiffFunctional
  have hB_apply : ∀ u v : EuclideanSpace ℝ (Fin 2), B u v = (u 0 - u 1) * (v 0 - v 1) :=
    fun u v ↦ by simp [B, ContinuousLinearMap.smulRight_apply, planarDiffFunctional_apply]
  refine ⟨B, fun u v ↦ by rw [hB_apply, hB_apply]; ring,
    fun u ↦ by rw [hB_apply]; exact mul_self_nonneg _, fun hC ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [e₀] at this
  have hpos := IsCoercive.apply_self_pos hC he₀_ne
  rw [hB_apply] at hpos
  simp [e₀] at hpos

end Witnesses

end BoundaryElement
