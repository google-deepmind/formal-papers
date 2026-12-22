module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.IntegralOperator.WeightedSchur
import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousOn

/-!
# Scale-Dependent $(1+1)$-Dimensional Phong--Stein Oscillatory Integral Estimates

This module establishes the scale-dependent $L^2(\mathbb{R}) \to L^2(\mathbb{R})$ operator norm
bound for one-dimensional oscillatory integral operators
\[
  (\mathcal{T}_\lambda g)(x)
  = \int_{\mathbb{R}} e^{i \lambda \mathcal{S}(x, t)} \psi(x, t) g(t)\,\mathrm{d}t,
  \qquad \lambda > 0,
\]
when $\psi \in C^2(\mathbb{R}^2; \mathbb{C})$ is supported in a product rectangle $J \times I$
with $|I| \le \delta$, satisfies uniform $t$-derivative bounds $|\partial_t^N \psi(x, t)| \le
C \delta^{-N}$ ($N = 0, 1, 2$), $t \mapsto \mathcal{S}(x, t)$ agrees on $I$ with a real polynomial
of degree at most $d$, and the mixed Hessian satisfies
$0 < \mu \le |\partial_{xt}^2 \mathcal{S}(x, t)| \le A \mu$ throughout $J \times I$.

## Main declarations

* `MeasureTheory.oscillatoryIntegral1D`: pointwise $(1+1)$-dimensional oscillatory integral
  $\int_{\mathbb{R}} e^{i \lambda \mathcal{S}(x, t)} \psi(x, t) g(t)\,\mathrm{d}t$.
* `MeasureTheory.phongSteinOp`: bundled continuous linear operator on `Lp ℂ 2 volume` induced by a
  continuous compactly supported amplitude $\psi$ and continuous phase $\mathcal{S}$.
* `MeasureTheory.phongSteinConst`: explicit constant $C'(d, A, C) \ge 0$ depending only on the
  polynomial degree bound $d$, mixed-derivative ratio $A \ge 0$, and amplitude bound $C$.
* `MeasureTheory.phongStein_L2_bound`: scale-dependent operator norm estimate
  `‖phongSteinOp S ψ lam ...‖ ≤ phongSteinConst d A C * (lam * μ) ^ (-(1 / 2 : ℝ))`.

## References

* Chu-hee Cho, Jin Bong Lee, Chan Woo Yang, *Sharp $L^2$ Estimates for $(2+1)$-dimensional
  oscillatory integral operators with homogeneous binomial phases*, arXiv:2608.08683 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set Filter
open scoped ContDiff ENNReal NNReal Topology Interval

namespace MeasureTheory

/-! ### Oscillatory integral operator on `L²(ℝ)` -/

section OperatorDef

/-- Pointwise $(1+1)$-dimensional oscillatory integral
$\int_{\mathbb{R}} e^{i \lambda \mathcal{S}(x, t)} \psi(x, t) g(t)\,\mathrm{d}t$. -/
@[expose]
def oscillatoryIntegral1D (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (lam : ℝ)
    (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (((lam * S x t : ℝ) : ℂ) * Complex.I) * ψ x t * g t

lemma oscillatoryIntegral1D_def (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (lam : ℝ)
    (g : ℝ → ℂ) (x : ℝ) :
    oscillatoryIntegral1D S ψ lam g x =
      ∫ t : ℝ, Complex.exp (((lam * S x t : ℝ) : ℂ) * Complex.I) * ψ x t * g t :=
  rfl

private def phongSteinKernel (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (lam : ℝ)
    (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((lam * S p.1 p.2 : ℝ) : ℂ) * Complex.I) * ψ p.1 p.2

private lemma continuous_phongSteinKernel {S : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} (lam : ℝ)
    (hS : Continuous (Function.uncurry S)) (hψ : Continuous (Function.uncurry ψ)) :
    Continuous (phongSteinKernel S ψ lam) := by
  refine Continuous.mul ?_ hψ
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul hS)).mul continuous_const)

private lemma hasCompactSupport_phongSteinKernel {S : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} (lam : ℝ)
    (hsupp : HasCompactSupport (Function.uncurry ψ)) :
    HasCompactSupport (phongSteinKernel S ψ lam) :=
  hsupp.mul_left

private def phongSteinKernelLp (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (lam : ℝ)
    (hS : Continuous (Function.uncurry S)) (hψ : Continuous (Function.uncurry ψ))
    (hsupp : HasCompactSupport (Function.uncurry ψ)) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  ((continuous_phongSteinKernel lam hS hψ).memLp_of_hasCompactSupport
    (hasCompactSupport_phongSteinKernel lam hsupp)).toLp (phongSteinKernel S ψ lam)

/-- Bundled continuous linear operator on $L^2(\mathbb{R}; \mathbb{C})$ defined by
$(\mathcal{T}_\lambda g)(x) = \int_{\mathbb{R}} e^{i \lambda \mathcal{S}(x, t)} \psi(x, t)
g(t)\,\mathrm{d}t$ for continuous $\mathcal{S}$ and continuous compactly supported $\psi$. -/
def phongSteinOp (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (lam : ℝ)
    (hS : Continuous (Function.uncurry S)) (hψ : Continuous (Function.uncurry ψ))
    (hsupp : HasCompactSupport (Function.uncurry ψ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hilbertSchmidtIntegralCLM (phongSteinKernelLp S ψ lam hS hψ hsupp)

@[simp]
lemma phongSteinOp_proof_irrel (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (lam : ℝ)
    (hS₁ hS₂ : Continuous (Function.uncurry S))
    (hψ₁ hψ₂ : Continuous (Function.uncurry ψ))
    (hsupp₁ hsupp₂ : HasCompactSupport (Function.uncurry ψ)) :
    phongSteinOp S ψ lam hS₁ hψ₁ hsupp₁ = phongSteinOp S ψ lam hS₂ hψ₂ hsupp₂ := by
  rfl

/-- Almost-everywhere pointwise action of `phongSteinOp`. -/
theorem coeFn_phongSteinOp (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (lam : ℝ)
    (hS : Continuous (Function.uncurry S)) (hψ : Continuous (Function.uncurry ψ))
    (hsupp : HasCompactSupport (Function.uncurry ψ)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (phongSteinOp S ψ lam hS hψ hsupp g : ℝ → ℂ) =ᵐ[volume]
      oscillatoryIntegral1D S ψ lam g := by
  have hK : phongSteinKernelLp S ψ lam hS hψ hsupp =ᵐ[volume.prod volume]
      phongSteinKernel S ψ lam :=
    MemLp.coeFn_toLp _
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (phongSteinKernelLp S ψ lam hS hψ hsupp) g,
    Measure.ae_ae_of_ae_prod hK] with x hx hKx
  dsimp only [phongSteinOp]
  rw [hx, oscillatoryIntegral1D_def]
  refine integral_congr_ae (hKx.mono fun t ht ↦ ?_)
  dsimp only
  rw [ht, phongSteinKernel]

end OperatorDef

/-! ### Explicit Phong--Stein constant and calculus/IBP helpers -/

section Helpers

/-- Explicit scale-independent constant $C'(d, A, C) \ge 0$ in the $(1+1)$-dimensional
Phong--Stein estimate, depending only on the polynomial degree bound $d$, non-degeneracy ratio
$A \ge 0$, and amplitude derivative bound $C$. -/
@[expose]
def phongSteinConst (d : ℕ) (A C : ℝ) : ℝ :=
  Real.sqrt (2 * C ^ 2 + 2 * (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A +
    12 * (d : ℝ) ^ 4 * A ^ 2 + 4 * (d : ℝ) ^ 4 * A)))

lemma phongSteinConst_def (d : ℕ) (A C : ℝ) :
    phongSteinConst d A C =
      Real.sqrt (2 * C ^ 2 + 2 * (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A +
        12 * (d : ℝ) ^ 4 * A ^ 2 + 4 * (d : ℝ) ^ 4 * A))) :=
  rfl

lemma phongSteinConst_nonneg (d : ℕ) (A C : ℝ) : 0 ≤ phongSteinConst d A C :=
  Real.sqrt_nonneg _

lemma phongSteinConst_mono {d₁ d₂ : ℕ} {A₁ A₂ C₁ C₂ : ℝ}
    (hd : d₁ ≤ d₂) (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    phongSteinConst d₁ A₁ C₁ ≤ phongSteinConst d₂ A₂ C₂ := by
  unfold phongSteinConst
  refine Real.sqrt_le_sqrt ?_
  have hd' : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr hd
  gcongr

private lemma norm_complex_exp_mul_I (r : ℝ) :
    ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

private lemma mixed_deriv_eq_fderiv {S : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (x t : ℝ) :
    HasDerivAt (fun z ↦ deriv (fun s ↦ S z s) t)
      (fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry S) p (0, 1)) (x, t) (1, 0)) x := by
  have hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry S) p (0, 1)) :=
    (hS.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hFdiff : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry S) p (0, 1)) (x, t) :=
    (hF.differentiable (by norm_num)).differentiableAt
  have hline : HasDerivAt (fun z : ℝ ↦ (z, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hcomp := hFdiff.hasFDerivAt.comp_hasDerivAt x hline
  refine hcomp.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  have hSdiff : DifferentiableAt ℝ (Function.uncurry S) (z, t) :=
    (hS.differentiable (by norm_num)).differentiableAt
  have hline2 : HasDerivAt (fun s : ℝ ↦ (z, s)) (0, 1) t :=
    (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
  exact (hSdiff.hasFDerivAt.comp_hasDerivAt t hline2).deriv

private lemma continuous_mixed_deriv {S : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ 2 (Function.uncurry S)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ deriv (fun s ↦ S z s) p.2) p.1) := by
  have hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry S) p (0, 1)) :=
    (hS.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDF : Continuous (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry S) q (0, 1)) p (1, 0)) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine hDF.congr fun p ↦ ?_
  exact (mixed_deriv_eq_fderiv hS p.1 p.2).deriv.symm

private lemma poly_deriv_eq_on_Icc {S : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ 2 (Function.uncurry S)) {x a b : ℝ} (hab : a < b)
    {P : ℝ[X]} (hP : ∀ t ∈ Set.Icc a b, S x t = P.eval t) :
    ∀ t ∈ Set.Icc a b, deriv (fun s ↦ S x s) t = P.derivative.eval t := by
  have hcont1 : Continuous (fun t ↦ deriv (fun s ↦ S x s) t) := by
    have h1 : ContDiff ℝ 1 (fun s ↦ S x s) :=
      hS.of_le (by norm_num) |>.comp (contDiff_const.prodMk contDiff_id)
    exact h1.continuous_deriv (by norm_num)
  have heqOn : Set.EqOn (fun t ↦ deriv (fun s ↦ S x s) t)
      (fun t ↦ P.derivative.eval t) (Set.Ioo a b) := by
    intro t ht
    have hev : (fun s ↦ S x s) =ᶠ[𝓝 t] fun s ↦ P.eval s :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hP s ⟨hs.1.le, hs.2.le⟩
    dsimp only
    rw [hev.deriv_eq, Polynomial.deriv]
  intro t ht
  exact (closure_Ioo hab.ne ▸ heqOn.closure hcont1 P.derivative.continuous) ht

private lemma poly_coeff_zero_of_natDegree_le {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d) :
    ∀ j > d, P.coeff j = 0 :=
  fun _ hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)

private lemma diff_poly_deriv_bounds {S : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ 2 (Function.uncurry S))
    {x₁ x₂ a b μ A : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hmix : ∀ x ∈ Set.Icc x₁ x₂, ∀ t ∈ Set.Icc a b,
      μ ≤ ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ∧
      ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ≤ A * μ)
    {d : ℕ} (hpoly : ∀ x ∈ Set.Icc x₁ x₂, ∃ P : ℝ[X], P.natDegree ≤ d ∧
      ∀ t ∈ Set.Icc a b, S x t = P.eval t)
    {x y : ℝ} (hx : x ∈ Set.Icc x₁ x₂) (hy : y ∈ Set.Icc x₁ x₂) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧
      (∀ t ∈ Set.Icc a b, S x t - S y t = P.eval t) ∧
      (∀ t ∈ Set.Icc a b, μ * |x - y| ≤ |P.derivative.eval t| ∧
        |P.derivative.eval t| ≤ A * μ * |x - y|) ∧
      (∀ t ∈ Set.Icc a b,
        |(derivative^[2] P).eval t| ≤ 2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|)) ∧
      (∀ t ∈ Set.Icc a b,
        |(derivative^[3] P).eval t| ≤ 4 * (d : ℝ) ^ 4 / (b - a) ^ 2 * (A * μ * |x - y|)) := by
  obtain ⟨Px, hPx_deg, hPx_eq⟩ := hpoly x hx
  obtain ⟨Py, hPy_deg, hPy_eq⟩ := hpoly y hy
  have hPdeg : (Px - Py).natDegree ≤ d := (natDegree_sub_le Px Py).trans (max_le hPx_deg hPy_deg)
  have hupper_fn : ∀ t ∈ Set.Icc a b, |(Px - Py).derivative.eval t| ≤ A * μ * |x - y| := by
    intro t ht
    have hdP : (Px - Py).derivative.eval t =
        deriv (fun s ↦ S x s) t - deriv (fun s ↦ S y s) t := by
      rw [derivative_sub, eval_sub, poly_deriv_eq_on_Icc hS hab hPx_eq t ht,
        poly_deriv_eq_on_Icc hS hab hPy_eq t ht]
    rw [hdP]
    have hconv : Convex ℝ (Set.Icc x₁ x₂) := convex_Icc x₁ x₂
    simpa [Real.dist_eq, mul_comm] using hconv.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (mixed_deriv_eq_fderiv hS z t).differentiableAt)
      (fun z hz ↦ (hmix z hz t ht).2) hy hx
  refine ⟨Px - Py, hPdeg, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [hPx_eq t ht, hPy_eq t ht]
  · refine ⟨?_, hupper_fn t ht⟩
    have hdP : (Px - Py).derivative.eval t =
        deriv (fun s ↦ S x s) t - deriv (fun s ↦ S y s) t := by
      rw [derivative_sub, eval_sub, poly_deriv_eq_on_Icc hS hab hPx_eq t ht,
        poly_deriv_eq_on_Icc hS hab hPy_eq t ht]
    rw [hdP]
    set g : ℝ → ℝ := fun z ↦ deriv (fun s ↦ S z s) t
    have hg_diff : ∀ z, DifferentiableAt ℝ g z := fun z ↦
      (mixed_deriv_eq_fderiv hS z t).differentiableAt
    have hconn : IsPreconnected (Set.Icc x₁ x₂) := isPreconnected_Icc
    have hcont : ContinuousOn (deriv g) (Set.Icc x₁ x₂) :=
      ((continuous_mixed_deriv hS).comp (continuous_id.prodMk continuous_const)).continuousOn
    have hne0 : ∀ z ∈ Set.Icc x₁ x₂, deriv g z ≠ 0 := fun z hz h0 ↦ by
      have hle := (hmix z hz t ht).1
      rw [h0, norm_zero] at hle
      exact not_lt_of_ge hle hμ
    have hsign : (∀ z ∈ Set.Icc x₁ x₂, μ ≤ deriv g z) ∨
        (∀ z ∈ Set.Icc x₁ x₂, deriv g z ≤ -μ) := by
      rcases lt_or_gt_of_ne (hne0 x hx) with hneg | hpos
      · refine Or.inr fun z hz ↦ ?_
        have hz_neg : deriv g z < 0 := by
          by_contra hge
          push Not at hge
          obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value₂ hx hz hcont continuousOn_const
            hneg.le hge
          exact hne0 w hw hw0
        have hnorm := (hmix z hz t ht).1
        rw [Real.norm_of_nonpos hz_neg.le] at hnorm
        linarith
      · refine Or.inl fun z hz ↦ ?_
        have hz_pos : 0 < deriv g z := by
          by_contra hle
          push Not at hle
          obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value₂ hz hx hcont continuousOn_const
            hle hpos.le
          exact hne0 w hw hw0
        have hnorm := (hmix z hz t ht).1
        rw [Real.norm_of_nonneg hz_pos.le] at hnorm
        exact hnorm
    rcases le_total y x with hyx | hxy
    · have hseg : Set.Icc y x ⊆ Set.Icc x₁ x₂ := Set.Icc_subset_Icc hy.1 hx.2
      have hg_cont : ContinuousOn g (Set.Icc y x) :=
        fun z _ ↦ (hg_diff z).continuousAt.continuousWithinAt
      have hg_d : DifferentiableOn ℝ g (interior (Set.Icc y x)) :=
        fun z _ ↦ (hg_diff z).differentiableWithinAt
      rcases hsign with hpos | hneg
      · have hmvt : μ * (x - y) ≤ g x - g y :=
          (convex_Icc y x).mul_sub_le_image_sub_of_le_deriv hg_cont hg_d
            (fun z hz ↦ hpos z (hseg (interior_subset hz))) y ⟨le_rfl, hyx⟩ x ⟨hyx, le_rfl⟩ hyx
        rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hmvt.trans (le_abs_self _)
      · have hmvt : g x - g y ≤ (-μ) * (x - y) :=
          (convex_Icc y x).image_sub_le_mul_sub_of_deriv_le hg_cont hg_d
            (fun z hz ↦ hneg z (hseg (interior_subset hz))) y ⟨le_rfl, hyx⟩ x ⟨hyx, le_rfl⟩ hyx
        rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        have hle : μ * (x - y) ≤ -(g x - g y) := by linarith
        exact hle.trans (neg_le_abs _)
    · have hseg : Set.Icc x y ⊆ Set.Icc x₁ x₂ := Set.Icc_subset_Icc hx.1 hy.2
      have hg_cont : ContinuousOn g (Set.Icc x y) :=
        fun z _ ↦ (hg_diff z).continuousAt.continuousWithinAt
      have hg_d : DifferentiableOn ℝ g (interior (Set.Icc x y)) :=
        fun z _ ↦ (hg_diff z).differentiableWithinAt
      rcases hsign with hpos | hneg
      · have hmvt : μ * (y - x) ≤ g y - g x :=
          (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hg_cont hg_d
            (fun z hz ↦ hpos z (hseg (interior_subset hz))) x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
        rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
          abs_sub_comm (deriv (fun s ↦ S x s) t) (deriv (fun s ↦ S y s) t)]
        exact hmvt.trans (le_abs_self _)
      · have hmvt : g y - g x ≤ (-μ) * (y - x) :=
          (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hg_cont hg_d
            (fun z hz ↦ hneg z (hseg (interior_subset hz))) x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
        rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
          abs_sub_comm (deriv (fun s ↦ S x s) t) (deriv (fun s ↦ S y s) t)]
        have hle : μ * (y - x) ≤ -(g y - g x) := by linarith
        exact hle.trans (neg_le_abs _)
  · have hd1deg : ∀ j > d, (Px - Py).derivative.coeff j = 0 :=
      poly_coeff_zero_of_natDegree_le
        (((natDegree_derivative_le (Px - Py)).trans tsub_le_self).trans hPdeg)
    have hmk := Polynomial.abs_eval_derivative_le_two_mul_sq_div_sub_mul hd1deg hab hupper_fn ht
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hmk
  · have hd1deg : ∀ j > d, (Px - Py).derivative.coeff j = 0 :=
      poly_coeff_zero_of_natDegree_le
        (((natDegree_derivative_le (Px - Py)).trans tsub_le_self).trans hPdeg)
    have hd2deg : ∀ j > d, (Px - Py).derivative.derivative.coeff j = 0 :=
      poly_coeff_zero_of_natDegree_le
        (((natDegree_derivative_le (Px - Py).derivative).trans tsub_le_self).trans
          (((natDegree_derivative_le (Px - Py)).trans tsub_le_self).trans hPdeg))
    have hbnd2 : ∀ s ∈ Set.Icc a b,
        |(Px - Py).derivative.derivative.eval s| ≤
          2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|) :=
      fun s hs ↦ Polynomial.abs_eval_derivative_le_two_mul_sq_div_sub_mul hd1deg hab hupper_fn hs
    have hmk := Polynomial.abs_eval_derivative_le_two_mul_sq_div_sub_mul hd2deg hab hbnd2 ht
    have hne_ba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hring : 2 * (d : ℝ) ^ 2 / (b - a) *
        (2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|)) =
        4 * (d : ℝ) ^ 4 / (b - a) ^ 2 * (A * μ * |x - y|) := by
      field_simp
      ring
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hring] using hmk

private lemma amp_slice_deriv_bounds {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    {x₁ x₂ a b δ C : ℝ} (hab : a < b) (hIδ : b - a ≤ δ)
    (hsupp : tsupport (Function.uncurry ψ) ⊆ Set.Icc x₁ x₂ ×ˢ Set.Icc a b)
    (hderiv : ∀ (x t : ℝ) (N : ℕ), N ≤ 2 →
      ‖iteratedDeriv N (fun s ↦ ψ x s) t‖ ≤ C * δ⁻¹ ^ N)
    (x y : ℝ) :
    let Ψ : ℝ → ℂ := fun t ↦ ψ x t * starRingEnd ℂ (ψ y t)
    let Ψ' : ℝ → ℂ := fun t ↦
      deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t) +
        ψ x t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)
    let Ψ'' : ℝ → ℂ := fun t ↦
      iteratedDeriv 2 (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t) +
        2 * deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t) +
        ψ x t * starRingEnd ℂ (iteratedDeriv 2 (fun s ↦ ψ y s) t)
    (∀ t, HasDerivAt Ψ (Ψ' t) t) ∧
      (∀ t, HasDerivAt Ψ' (Ψ'' t) t) ∧
      Continuous Ψ'' ∧
      Ψ a = 0 ∧ Ψ b = 0 ∧ Ψ' a = 0 ∧ Ψ' b = 0 ∧
      (∀ t ∈ Set.Icc a b, ‖Ψ t‖ ≤ C ^ 2) ∧
      (∀ t ∈ Set.Icc a b, ‖Ψ' t‖ ≤ 2 * C ^ 2 / (b - a)) ∧
      (∀ t ∈ Set.Icc a b, ‖Ψ'' t‖ ≤ 4 * C ^ 2 / (b - a) ^ 2) := by
  intro Ψ Ψ' Ψ''
  have hC0 : 0 ≤ C := by
    have h0 := hderiv 0 0 0 (by norm_num)
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hba : 0 < b - a := sub_pos.mpr hab
  have hδinv : δ⁻¹ ≤ (b - a)⁻¹ := inv_anti₀ hba hIδ
  have hslice : ∀ z : ℝ, ContDiff ℝ 2 (fun s ↦ ψ z s) := fun z ↦
    hψ.comp (contDiff_const.prodMk contDiff_id)
  have hd0 : ∀ z t, HasDerivAt (fun s ↦ ψ z s) (deriv (fun s ↦ ψ z s) t) t := fun z t ↦
    ((hslice z).differentiable (by norm_num) t).hasDerivAt
  have hd1 : ∀ z t, HasDerivAt (fun s ↦ deriv (fun u ↦ ψ z u) s)
      (iteratedDeriv 2 (fun s ↦ ψ z s) t) t := fun z t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hslice z).differentiable_deriv_two t).hasDerivAt
  have hΨ_deriv : ∀ t, HasDerivAt Ψ (Ψ' t) t := fun t ↦ by
    have hc : HasDerivAt (fun s ↦ starRingEnd ℂ (ψ y s))
        (starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)) t := by
      simpa only [starRingEnd_apply] using (hd0 y t).star
    convert (hd0 x t).mul hc using 1
  have hΨ'_deriv : ∀ t, HasDerivAt Ψ' (Ψ'' t) t := fun t ↦ by
    have hc0 : HasDerivAt (fun s ↦ starRingEnd ℂ (ψ y s))
        (starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)) t := by
      simpa only [starRingEnd_apply] using (hd0 y t).star
    have hc1 : HasDerivAt (fun s ↦ starRingEnd ℂ (deriv (fun u ↦ ψ y u) s))
        (starRingEnd ℂ (iteratedDeriv 2 (fun s ↦ ψ y s) t)) t := by
      simpa only [starRingEnd_apply] using (hd1 y t).star
    have h1 := (hd1 x t).mul hc0
    have h2 := (hd0 x t).mul hc1
    convert h1.add h2 using 1
    simp only [Ψ'']
    ring
  have hcont_d2 : ∀ z : ℝ, Continuous (fun t ↦ iteratedDeriv 2 (fun s ↦ ψ z s) t) := fun z ↦
    (hslice z).continuous_iteratedDeriv 2 le_rfl
  have hcont_d1 : ∀ z : ℝ, Continuous (fun t ↦ deriv (fun s ↦ ψ z s) t) := fun z ↦
    (hslice z).continuous_deriv (by norm_num)
  have hΨ''_cont : Continuous Ψ'' := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact (hcont_d2 x).mul (continuous_star.comp (hslice y).continuous)
    · exact (continuous_const.mul (hcont_d1 x)).mul (continuous_star.comp (hcont_d1 y))
    · exact (hslice x).continuous.mul (continuous_star.comp (hcont_d2 y))
  have hvan_out : ∀ z t, t ∉ Set.Icc a b → ψ z t = 0 ∧ deriv (fun s ↦ ψ z s) t = 0 := by
    intro z t ht
    have hnot : (z, t) ∉ tsupport (Function.uncurry ψ) := fun hmem ↦ ht (hsupp hmem).2
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have hnot' : ∀ᶠ p in 𝓝 (z, t), Function.uncurry ψ p = 0 := hnot
    have hev : (fun s ↦ ψ z s) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      rw [eventually_nhds_iff] at hnot'
      obtain ⟨U, hU0, hUopen, hzt⟩ := hnot'
      exact eventually_nhds_iff.mpr ⟨{s : ℝ | (z, s) ∈ U}, fun s hs ↦ hU0 (z, s) hs,
        hUopen.preimage (continuous_const.prodMk continuous_id), hzt⟩
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
  have hvan_end : ∀ z, ψ z a = 0 ∧ ψ z b = 0 ∧
      deriv (fun s ↦ ψ z s) a = 0 ∧ deriv (fun s ↦ ψ z s) b = 0 := by
    intro z
    have hleft0 : Tendsto (fun t ↦ ψ z t) (𝓝[<] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
        (hvan_out z t fun h ↦ not_lt_of_ge h.1 ht).1.symm)
    have ha0 : ψ z a = 0 :=
      tendsto_nhds_unique ((hslice z).continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) hleft0
    have hright0 : Tendsto (fun t ↦ ψ z t) (𝓝[>] b) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
        (hvan_out z t fun h ↦ not_lt_of_ge h.2 ht).1.symm)
    have hb0 : ψ z b = 0 :=
      tendsto_nhds_unique ((hslice z).continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) hright0
    have hleft1 : Tendsto (fun t ↦ deriv (fun s ↦ ψ z s) t) (𝓝[<] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
        (hvan_out z t fun h ↦ not_lt_of_ge h.1 ht).2.symm)
    have ha1 : deriv (fun s ↦ ψ z s) a = 0 :=
      tendsto_nhds_unique ((hcont_d1 z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hleft1
    have hright1 : Tendsto (fun t ↦ deriv (fun s ↦ ψ z s) t) (𝓝[>] b) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
        (hvan_out z t fun h ↦ not_lt_of_ge h.2 ht).2.symm)
    have hb1 : deriv (fun s ↦ ψ z s) b = 0 :=
      tendsto_nhds_unique ((hcont_d1 z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hright1
    exact ⟨ha0, hb0, ha1, hb1⟩
  obtain ⟨hxa0, hxb0, hxa1, hxb1⟩ := hvan_end x
  obtain ⟨hya0, hyb0, hya1, hyb1⟩ := hvan_end y
  have hδ_pos : 0 < δ := hba.trans_le hIδ
  refine ⟨hΨ_deriv, hΨ'_deriv, hΨ''_cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Ψ, hxa0]
  · simp [Ψ, hxb0]
  · simp [Ψ', hxa0, hxa1]
  · simp [Ψ', hxb0, hxb1]
  · intro t _
    have hx0 := hderiv x t 0 (by norm_num)
    have hy0 := hderiv y t 0 (by norm_num)
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at hx0 hy0
    rw [norm_mul, starRingEnd_apply, norm_star]
    nlinarith [norm_nonneg (ψ x t), norm_nonneg (ψ y t)]
  · intro t _
    have hx0 := hderiv x t 0 (by norm_num)
    have hy0 := hderiv y t 0 (by norm_num)
    have hx1 := hderiv x t 1 (by norm_num)
    have hy1 := hderiv y t 1 (by norm_num)
    simp only [iteratedDeriv_zero, pow_zero, mul_one, iteratedDeriv_one,
      pow_one] at hx0 hy0 hx1 hy1
    have h1 : ‖deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t)‖ ≤ C ^ 2 * δ⁻¹ := by
      rw [norm_mul, starRingEnd_apply, norm_star]
      calc ‖deriv (fun s ↦ ψ x s) t‖ * ‖ψ y t‖
          ≤ (C * δ⁻¹) * C := mul_le_mul hx1 hy0 (norm_nonneg _) (by positivity)
        _ = C ^ 2 * δ⁻¹ := by ring
    have h2 : ‖ψ x t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)‖ ≤ C ^ 2 * δ⁻¹ := by
      rw [norm_mul, starRingEnd_apply, norm_star]
      calc ‖ψ x t‖ * ‖deriv (fun s ↦ ψ y s) t‖
          ≤ C * (C * δ⁻¹) := mul_le_mul hx0 hy1 (norm_nonneg _) hC0
        _ = C ^ 2 * δ⁻¹ := by ring
    calc ‖Ψ' t‖
        ≤ ‖deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t)‖ +
            ‖ψ x t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)‖ := norm_add_le _ _
      _ ≤ C ^ 2 * δ⁻¹ + C ^ 2 * δ⁻¹ := add_le_add h1 h2
      _ = 2 * C ^ 2 * δ⁻¹ := by ring
      _ ≤ 2 * C ^ 2 * (b - a)⁻¹ := by gcongr
      _ = 2 * C ^ 2 / (b - a) := by ring
  · intro t _
    have hx0 := hderiv x t 0 (by norm_num)
    have hy0 := hderiv y t 0 (by norm_num)
    have hx1 := hderiv x t 1 (by norm_num)
    have hy1 := hderiv y t 1 (by norm_num)
    have hx2 := hderiv x t 2 (by norm_num)
    have hy2 := hderiv y t 2 (by norm_num)
    simp only [iteratedDeriv_zero, pow_zero, mul_one, iteratedDeriv_one,
      pow_one] at hx0 hy0 hx1 hy1 hx2 hy2
    have h1 : ‖iteratedDeriv 2 (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t)‖ ≤ C ^ 2 * δ⁻¹ ^ 2 := by
      rw [norm_mul, starRingEnd_apply, norm_star]
      calc ‖iteratedDeriv 2 (fun s ↦ ψ x s) t‖ * ‖ψ y t‖
          ≤ (C * δ⁻¹ ^ 2) * C := mul_le_mul hx2 hy0 (norm_nonneg _) (by positivity)
        _ = C ^ 2 * δ⁻¹ ^ 2 := by ring
    have h2 : ‖2 * deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)‖ ≤
        2 * C ^ 2 * δ⁻¹ ^ 2 := by
      rw [norm_mul, norm_mul, starRingEnd_apply, norm_star, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc 2 * ‖deriv (fun s ↦ ψ x s) t‖ * ‖deriv (fun s ↦ ψ y s) t‖
          ≤ 2 * (C * δ⁻¹) * (C * δ⁻¹) := by gcongr
        _ = 2 * C ^ 2 * δ⁻¹ ^ 2 := by ring
    have h3 : ‖ψ x t * starRingEnd ℂ (iteratedDeriv 2 (fun s ↦ ψ y s) t)‖ ≤ C ^ 2 * δ⁻¹ ^ 2 := by
      rw [norm_mul, starRingEnd_apply, norm_star]
      calc ‖ψ x t‖ * ‖iteratedDeriv 2 (fun s ↦ ψ y s) t‖
          ≤ C * (C * δ⁻¹ ^ 2) := mul_le_mul hx0 hy2 (norm_nonneg _) hC0
        _ = C ^ 2 * δ⁻¹ ^ 2 := by ring
    have hδinv0 : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ_pos).le
    have hsq : δ⁻¹ ^ 2 ≤ (b - a)⁻¹ ^ 2 := sq_le_sq' (by linarith) hδinv
    calc ‖Ψ'' t‖
        ≤ ‖iteratedDeriv 2 (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t) +
            2 * deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)‖ +
            ‖ψ x t * starRingEnd ℂ (iteratedDeriv 2 (fun s ↦ ψ y s) t)‖ := norm_add_le _ _
      _ ≤ (‖iteratedDeriv 2 (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t)‖ +
            ‖2 * deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)‖) +
            ‖ψ x t * starRingEnd ℂ (iteratedDeriv 2 (fun s ↦ ψ y s) t)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (C ^ 2 * δ⁻¹ ^ 2 + 2 * C ^ 2 * δ⁻¹ ^ 2) + C ^ 2 * δ⁻¹ ^ 2 :=
          add_le_add (add_le_add h1 h2) h3
      _ = 4 * C ^ 2 * δ⁻¹ ^ 2 := by ring
      _ ≤ 4 * C ^ 2 * (b - a)⁻¹ ^ 2 := by gcongr
      _ = 4 * C ^ 2 / (b - a) ^ 2 := by
          have hne_ba : b - a ≠ 0 := hba.ne'
          field_simp

private lemma ibp_oscillatory_step {P : ℝ[X]} {lam a b : ℝ} (hlam : lam ≠ 0) (hab : a ≤ b)
    (hP' : ∀ t ∈ Set.Icc a b, P.derivative.eval t ≠ 0)
    {F F' : ℝ → ℂ} (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ContinuousOn F' (Set.Icc a b)) (hFa : F a = 0) (hFb : F b = 0) :
    (∫ t in a..b, Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) * F t) =
      -(1 / (((lam : ℂ) * Complex.I))) * ∫ t in a..b,
        Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) *
          (F' t / ((P.derivative.eval t : ℝ) : ℂ) -
            F t * (((derivative^[2] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 2) := by
  have hab_eq : [[a, b]] = Set.Icc a b := Set.uIcc_of_le hab
  set E : ℝ → ℂ := fun t ↦ Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I)
  set Q : ℝ → ℂ := fun t ↦ F t / (((lam : ℂ) * Complex.I) * ((P.derivative.eval t : ℝ) : ℂ))
  set Q' : ℝ → ℂ := fun t ↦
    (F' t / ((P.derivative.eval t : ℝ) : ℂ) -
      F t * (((derivative^[2] P).eval t : ℝ) : ℂ) / ((P.derivative.eval t : ℝ) : ℂ) ^ 2) /
      ((lam : ℂ) * Complex.I)
  have hE_deriv : ∀ t, HasDerivAt E
      (E t * (((lam : ℂ) * Complex.I) * ((P.derivative.eval t : ℝ) : ℂ))) t := by
    intro t
    have hp : HasDerivAt (fun s ↦ (((lam * P.eval s : ℝ) : ℂ) * Complex.I))
        (((lam : ℂ) * Complex.I) * ((P.derivative.eval t : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s ↦ lam * P.eval s) (lam * P.derivative.eval t) t :=
        (P.hasDerivAt t).const_mul lam
      convert h1.ofReal_comp.mul_const Complex.I using 1
      push_cast
      ring
    exact hp.cexp
  have hQ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt Q (Q' t) t := by
    intro t ht
    have hP't : ((lam : ℂ) * Complex.I) * ((P.derivative.eval t : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (hP' t ht))
    have hden : HasDerivAt (fun s ↦ ((lam : ℂ) * Complex.I) * ((P.derivative.eval s : ℝ) : ℂ))
        (((lam : ℂ) * Complex.I) * (((derivative^[2] P).eval t : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s ↦ ((P.derivative.eval s : ℝ) : ℂ))
          (((derivative^[2] P).eval t : ℝ) : ℂ) t :=
        (P.derivative.hasDerivAt t).ofReal_comp
      exact h1.const_mul ((lam : ℂ) * Complex.I)
    convert (hF t ht).div hden hP't using 1
    simp only [Q']
    have hne1 : ((P.derivative.eval t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hP' t ht)
    have hne2 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    field_simp
  have hE'_int : IntervalIntegrable
      (fun t ↦ E t * (((lam : ℂ) * Complex.I) * ((P.derivative.eval t : ℝ) : ℂ)))
      volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul P.continuous)).mul
        continuous_const)).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp P.derivative.continuous))
  have hQ'_cont : ContinuousOn Q' (Set.Icc a b) := by
    have hne : ∀ t ∈ Set.Icc a b, ((P.derivative.eval t : ℝ) : ℂ) ≠ 0 := fun t ht ↦
      Complex.ofReal_ne_zero.mpr (hP' t ht)
    refine ContinuousOn.div ?_ continuousOn_const
      (fun _ _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) Complex.I_ne_zero)
    refine ContinuousOn.sub (hF'.div (Complex.continuous_ofReal.comp
        P.derivative.continuous).continuousOn hne) ?_
    refine ((ContinuousOn.mul (fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt)
      (Complex.continuous_ofReal.comp
        (derivative^[2] P).continuous).continuousOn)).div ?_ ?_
    · exact ((Complex.continuous_ofReal.comp P.derivative.continuous).pow 2).continuousOn
    · intro t ht; exact pow_ne_zero 2 (hne t ht)
  have hQ'_int : IntervalIntegrable Q' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hQ'_cont.integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := Q) (v := E)
    (u' := Q') (v' := fun t ↦ E t * (((lam : ℂ) * Complex.I) * ((P.derivative.eval t : ℝ) : ℂ)))
    (fun t ht ↦ (hQ_deriv t (hab_eq ▸ ht)).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hE_deriv t).continuousAt.continuousWithinAt)
    (fun t ht ↦ hQ_deriv t (hab_eq ▸ Ioo_subset_Icc_self ht))
    (fun t _ ↦ hE_deriv t)
    hQ'_int hE'_int
  have hLHS : ∫ t in a..b, E t * F t =
      ∫ t in a..b, Q t * (E t * (((lam : ℂ) * Complex.I) * ((P.derivative.eval t : ℝ) : ℂ))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hne1 : ((P.derivative.eval t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hP' t (hab_eq ▸ ht))
    have hne2 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    dsimp only [Q]
    field_simp
  rw [hLHS, hibp]
  have hQa : Q a = 0 := by simp [Q, hFa]
  have hQb : Q b = 0 := by simp [Q, hFb]
  rw [hQa, hQb, zero_mul, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg]
  conv_rhs => rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Q']
  ring

private lemma ttStar_kernel_far_bound {S : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ}
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    {x₁ x₂ a b δ μ A C : ℝ} (hab : a < b) (hIδ : b - a ≤ δ) (hμ : 0 < μ)
    (hsupp : tsupport (Function.uncurry ψ) ⊆ Set.Icc x₁ x₂ ×ˢ Set.Icc a b)
    (hderiv : ∀ (x t : ℝ) (N : ℕ), N ≤ 2 →
      ‖iteratedDeriv N (fun s ↦ ψ x s) t‖ ≤ C * δ⁻¹ ^ N)
    {d : ℕ} (hpoly : ∀ x ∈ Set.Icc x₁ x₂, ∃ P : ℝ[X], P.natDegree ≤ d ∧
      ∀ t ∈ Set.Icc a b, S x t = P.eval t)
    (hmix : ∀ x ∈ Set.Icc x₁ x₂, ∀ t ∈ Set.Icc a b,
      μ ≤ ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ∧
      ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ≤ A * μ)
    {lam : ℝ} (hlam : 0 < lam) {x y : ℝ} (hx : x ∈ Set.Icc x₁ x₂) (hy : y ∈ Set.Icc x₁ x₂)
    (hxy : x ≠ y) :
    ‖∫ t in a..b, Complex.exp (((lam * (S x t - S y t) : ℝ) : ℂ) * Complex.I) *
        (ψ x t * starRingEnd ℂ (ψ y t))‖ ≤
      (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
        4 * (d : ℝ) ^ 4 * A)) / (lam ^ 2 * (b - a) * μ ^ 2 * (x - y) ^ 2) := by
  have hC0 : 0 ≤ C := by
    have h0 := hderiv 0 0 0 (by norm_num)
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hA0 : 0 ≤ A := by
    have h1 := (hmix x hx a ⟨le_rfl, hab.le⟩).1
    have h2 := (hmix x hx a ⟨le_rfl, hab.le⟩).2
    nlinarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hxy_abs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨P, _, hP_eq, hP', hP'', hP'''⟩ :=
    diff_poly_deriv_bounds hS hab hμ hmix hpoly hx hy
  obtain ⟨hΨ_d, hΨ'_d, hΨ''_c, hΨa, hΨb, hΨ'a, hΨ'b, hΨ_b, hΨ'_b, hΨ''_b⟩ :=
    amp_slice_deriv_bounds hψ hab hIδ hsupp hderiv x y
  set Ψ : ℝ → ℂ := fun t ↦ ψ x t * starRingEnd ℂ (ψ y t)
  set Ψ' : ℝ → ℂ := fun t ↦
    deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t) +
      ψ x t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t)
  set Ψ'' : ℝ → ℂ := fun t ↦
    iteratedDeriv 2 (fun s ↦ ψ x s) t * starRingEnd ℂ (ψ y t) +
      2 * deriv (fun s ↦ ψ x s) t * starRingEnd ℂ (deriv (fun s ↦ ψ y s) t) +
      ψ x t * starRingEnd ℂ (iteratedDeriv 2 (fun s ↦ ψ y s) t)
  have hP'_ne : ∀ t ∈ Set.Icc a b, P.derivative.eval t ≠ 0 := fun t ht ↦ by
    have hl := (hP' t ht).1
    intro h0
    rw [h0, abs_zero] at hl
    exact not_lt_of_ge hl (mul_pos hμ hxy_abs)
  have hrew : (∫ t in a..b, Complex.exp (((lam * (S x t - S y t) : ℝ) : ℂ) * Complex.I) * Ψ t) =
      ∫ t in a..b, Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) * Ψ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hP_eq t (Set.uIcc_of_le hab.le ▸ ht)]
  rw [hrew]
  have hibp1 := ibp_oscillatory_step hlam.ne' hab.le hP'_ne
    (fun t _ ↦ hΨ_d t) (fun t _ ↦ (hΨ'_d t).continuousAt.continuousWithinAt) hΨa hΨb
  set G : ℝ → ℂ := fun t ↦
    Ψ' t / ((P.derivative.eval t : ℝ) : ℂ) -
      Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) / ((P.derivative.eval t : ℝ) : ℂ) ^ 2
  set G' : ℝ → ℂ := fun t ↦
    (Ψ'' t / ((P.derivative.eval t : ℝ) : ℂ) -
      Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) / ((P.derivative.eval t : ℝ) : ℂ) ^ 2) -
    (((Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) +
        Ψ t * (((derivative^[3] P).eval t : ℝ) : ℂ)) * ((P.derivative.eval t : ℝ) : ℂ) ^ 2 -
      Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) *
        (2 * ((P.derivative.eval t : ℝ) : ℂ) * (((derivative^[2] P).eval t : ℝ) : ℂ))) /
      ((P.derivative.eval t : ℝ) : ℂ) ^ 4)
  have hG_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t := by
    intro t ht
    have hne : ((P.derivative.eval t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hP'_ne t ht)
    have hdP1 : HasDerivAt (fun s ↦ ((P.derivative.eval s : ℝ) : ℂ))
        (((derivative^[2] P).eval t : ℝ) : ℂ) t :=
      (P.derivative.hasDerivAt t).ofReal_comp
    have hdP2 : HasDerivAt (fun s ↦ (((derivative^[2] P).eval s : ℝ) : ℂ))
        (((derivative^[3] P).eval t : ℝ) : ℂ) t :=
      ((derivative^[2] P).hasDerivAt t).ofReal_comp
    convert ((hΨ'_d t).div hdP1 hne).sub
        (((hΨ_d t).mul hdP2).div (hdP1.pow 2) (pow_ne_zero 2 hne)) using 1
    dsimp only [G', Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  have hG'_cont : ContinuousOn G' (Set.Icc a b) := by
    have hne : ∀ t ∈ Set.Icc a b, ((P.derivative.eval t : ℝ) : ℂ) ≠ 0 := fun t ht ↦
      Complex.ofReal_ne_zero.mpr (hP'_ne t ht)
    have hc1 : ContinuousOn (fun t ↦ ((P.derivative.eval t : ℝ) : ℂ)) (Set.Icc a b) :=
      (Complex.continuous_ofReal.comp P.derivative.continuous).continuousOn
    have hc2 : ContinuousOn (fun t ↦ (((derivative^[2] P).eval t : ℝ) : ℂ)) (Set.Icc a b) :=
      (Complex.continuous_ofReal.comp (derivative^[2] P).continuous).continuousOn
    have hc3 : ContinuousOn (fun t ↦ (((derivative^[3] P).eval t : ℝ) : ℂ)) (Set.Icc a b) :=
      (Complex.continuous_ofReal.comp (derivative^[3] P).continuous).continuousOn
    have hcΨ : ContinuousOn Ψ (Set.Icc a b) :=
      fun t _ ↦ (hΨ_d t).continuousAt.continuousWithinAt
    have hcΨ' : ContinuousOn Ψ' (Set.Icc a b) :=
      fun t _ ↦ (hΨ'_d t).continuousAt.continuousWithinAt
    have hcΨ'' : ContinuousOn Ψ'' (Set.Icc a b) := hΨ''_c.continuousOn
    refine ContinuousOn.sub ?_ ?_
    · exact (hcΨ''.div hc1 hne).sub
        ((hcΨ'.mul hc2).div (hc1.pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht))
    · refine (((hcΨ'.mul hc2).add (hcΨ.mul hc3)).mul (hc1.pow 2) |>.sub
        ((hcΨ.mul hc2).mul
          (((continuousOn_const (c := (2 : ℂ))).mul hc1).mul hc2))).div
        (hc1.pow 4) fun t ht ↦ pow_ne_zero 4 (hne t ht)
  have hGa : G a = 0 := by simp [G, hΨa, hΨ'a]
  have hGb : G b = 0 := by simp [G, hΨb, hΨ'b]
  have hibp2 := ibp_oscillatory_step hlam.ne' hab.le hP'_ne hG_deriv hG'_cont hGa hGb
  rw [hibp1, hibp2]
  set H : ℝ → ℂ := fun t ↦
    G' t / ((P.derivative.eval t : ℝ) : ℂ) -
      G t * (((derivative^[2] P).eval t : ℝ) : ℂ) / ((P.derivative.eval t : ℝ) : ℂ) ^ 2
  have hpref : ‖-(1 / ((lam : ℂ) * Complex.I)) *
      (-(1 / ((lam : ℂ) * Complex.I)) *
        ∫ t in a..b, Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) * H t)‖ =
      (1 / lam ^ 2) *
        ‖∫ t in a..b, Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) * H t‖ := by
    rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hlam.le, Complex.norm_I, mul_one]
    ring
  rw [hpref]
  have hH_bnd : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤
      (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
        4 * (d : ℝ) ^ 4 * A)) / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
    intro t ht
    have hP't : P.derivative.eval t ≠ 0 := hP'_ne t ht
    have hH_eq : H t =
        Ψ'' t / ((P.derivative.eval t : ℝ) : ℂ) ^ 2 -
        3 * Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) / ((P.derivative.eval t : ℝ) : ℂ) ^ 3 +
        3 * Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) ^ 2 /
          ((P.derivative.eval t : ℝ) : ℂ) ^ 4 -
        Ψ t * (((derivative^[3] P).eval t : ℝ) : ℂ) / ((P.derivative.eval t : ℝ) : ℂ) ^ 3 := by
      simp only [H, G, G']
      have hne : ((P.derivative.eval t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP't
      field_simp
      ring
    rw [hH_eq]
    set p1 : ℝ := |P.derivative.eval t|
    have hp1_low : μ * |x - y| ≤ p1 := (hP' t ht).1
    have hp2 : |(derivative^[2] P).eval t| ≤
        2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|) := hP'' t ht
    have hp3 : |(derivative^[3] P).eval t| ≤
        4 * (d : ℝ) ^ 4 / (b - a) ^ 2 * (A * μ * |x - y|) := hP''' t ht
    have hnorm_P' : ∀ n : ℕ, ‖((P.derivative.eval t : ℝ) : ℂ) ^ n‖ = p1 ^ n := fun n ↦ by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have ht1 : ‖Ψ'' t / ((P.derivative.eval t : ℝ) : ℂ) ^ 2‖ ≤
        4 * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
      rw [norm_div, hnorm_P' 2]
      calc ‖Ψ'' t‖ / p1 ^ 2
          ≤ (4 * C ^ 2 / (b - a) ^ 2) / (μ * |x - y|) ^ 2 :=
            div_le_div₀ (by positivity) (hΨ''_b t ht) (by positivity)
              (pow_le_pow_left₀ (by positivity) hp1_low 2)
        _ = 4 * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
            have hne_ba : b - a ≠ 0 := hba.ne'
            have hne_mu : μ ≠ 0 := hμ.ne'
            have hne_xy : x - y ≠ 0 := sub_ne_zero.mpr hxy
            rw [mul_pow, sq_abs]
            field_simp
    have ht2 : ‖3 * Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) /
          ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖ ≤
        12 * (d : ℝ) ^ 2 * A * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
      rw [norm_div, hnorm_P' 3, norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
        Complex.norm_real, Real.norm_eq_abs]
      have hnum : 3 * ‖Ψ' t‖ * |(derivative^[2] P).eval t| ≤
          3 * (2 * C ^ 2 / (b - a)) * (2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hΨ'_b t ht) (by norm_num)) hp2
          (abs_nonneg _) (by positivity)
      have hden : (μ * |x - y|) ^ 3 ≤ p1 ^ 3 :=
        pow_le_pow_left₀ (by positivity) hp1_low 3
      calc 3 * ‖Ψ' t‖ * |(derivative^[2] P).eval t| / p1 ^ 3
          ≤ (3 * (2 * C ^ 2 / (b - a)) * (2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|))) /
              (μ * |x - y|) ^ 3 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 12 * (d : ℝ) ^ 2 * A * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
            have hne_ba : b - a ≠ 0 := hba.ne'
            have hne_mu : μ ≠ 0 := hμ.ne'
            have hne_xy : |x - y| ≠ 0 := hxy_abs.ne'
            rw [← sq_abs (x - y)]
            field_simp
            ring
    have ht3 : ‖3 * Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) ^ 2 /
          ((P.derivative.eval t : ℝ) : ℂ) ^ 4‖ ≤
        12 * (d : ℝ) ^ 4 * A ^ 2 * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
      rw [norm_div, hnorm_P' 4, norm_mul, norm_mul, norm_pow,
        show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_real, Real.norm_eq_abs]
      have hp2_sq : |(derivative^[2] P).eval t| ^ 2 ≤
          (2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hp2 2
      have hnum : 3 * ‖Ψ t‖ * |(derivative^[2] P).eval t| ^ 2 ≤
          3 * C ^ 2 * (2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hΨ_b t ht) (by norm_num)) hp2_sq
          (sq_nonneg _) (by positivity)
      have hden : (μ * |x - y|) ^ 4 ≤ p1 ^ 4 :=
        pow_le_pow_left₀ (by positivity) hp1_low 4
      calc 3 * ‖Ψ t‖ * |(derivative^[2] P).eval t| ^ 2 / p1 ^ 4
          ≤ (3 * C ^ 2 * (2 * (d : ℝ) ^ 2 / (b - a) * (A * μ * |x - y|)) ^ 2) /
              (μ * |x - y|) ^ 4 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 12 * (d : ℝ) ^ 4 * A ^ 2 * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
            have hne_ba : b - a ≠ 0 := hba.ne'
            have hne_mu : μ ≠ 0 := hμ.ne'
            have hne_xy : |x - y| ≠ 0 := hxy_abs.ne'
            rw [← sq_abs (x - y)]
            field_simp
            ring
    have ht4 : ‖Ψ t * (((derivative^[3] P).eval t : ℝ) : ℂ) /
          ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖ ≤
        4 * (d : ℝ) ^ 4 * A * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
      rw [norm_div, hnorm_P' 3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnum : ‖Ψ t‖ * |(derivative^[3] P).eval t| ≤
          C ^ 2 * (4 * (d : ℝ) ^ 4 / (b - a) ^ 2 * (A * μ * |x - y|)) :=
        mul_le_mul (hΨ_b t ht) hp3 (abs_nonneg _) (sq_nonneg C)
      have hden : (μ * |x - y|) ^ 3 ≤ p1 ^ 3 :=
        pow_le_pow_left₀ (by positivity) hp1_low 3
      calc ‖Ψ t‖ * |(derivative^[3] P).eval t| / p1 ^ 3
          ≤ (C ^ 2 * (4 * (d : ℝ) ^ 4 / (b - a) ^ 2 * (A * μ * |x - y|))) / (μ * |x - y|) ^ 3 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 4 * (d : ℝ) ^ 4 * A * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
            have hne_ba : b - a ≠ 0 := hba.ne'
            have hne_mu : μ ≠ 0 := hμ.ne'
            have hne_xy : |x - y| ≠ 0 := hxy_abs.ne'
            rw [← sq_abs (x - y)]
            field_simp
    have htri :
        ‖Ψ'' t / ((P.derivative.eval t : ℝ) : ℂ) ^ 2 -
            3 * Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3 +
            3 * Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) ^ 2 /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 4 -
            Ψ t * (((derivative^[3] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖ ≤
          ‖Ψ'' t / ((P.derivative.eval t : ℝ) : ℂ) ^ 2‖ +
            ‖3 * Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖ +
            ‖3 * Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) ^ 2 /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 4‖ +
            ‖Ψ t * (((derivative^[3] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖ := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      exact add_le_add (norm_sub_le _ _) le_rfl
    calc ‖Ψ'' t / ((P.derivative.eval t : ℝ) : ℂ) ^ 2 -
            3 * Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3 +
            3 * Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) ^ 2 /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 4 -
            Ψ t * (((derivative^[3] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖
        ≤ ‖Ψ'' t / ((P.derivative.eval t : ℝ) : ℂ) ^ 2‖ +
            ‖3 * Ψ' t * (((derivative^[2] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖ +
            ‖3 * Ψ t * (((derivative^[2] P).eval t : ℝ) : ℂ) ^ 2 /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 4‖ +
            ‖Ψ t * (((derivative^[3] P).eval t : ℝ) : ℂ) /
              ((P.derivative.eval t : ℝ) : ℂ) ^ 3‖ := htri
      _ ≤ 4 * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) +
            12 * (d : ℝ) ^ 2 * A * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) +
            12 * (d : ℝ) ^ 4 * A ^ 2 * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) +
            4 * (d : ℝ) ^ 4 * A * C ^ 2 / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) :=
          add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
      _ = (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
            4 * (d : ℝ) ^ 4 * A)) / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := by
          ring
  have hbnd_integrand : ∀ t ∈ Set.uIoc a b,
      ‖Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) * H t‖ ≤
        (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
          4 * (d : ℝ) ^ 4 * A)) / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) := fun t ht ↦ by
    rw [norm_mul, norm_complex_exp_mul_I, one_mul]
    exact hH_bnd t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab.le ▸ ht))
  have hint_bnd' : ‖∫ t in a..b, Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) * H t‖ ≤
      (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
        4 * (d : ℝ) ^ 4 * A)) / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) * (b - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd_integrand
    rwa [abs_of_nonneg hba.le] at h
  calc (1 / lam ^ 2) *
        ‖∫ t in a..b, Complex.exp (((lam * P.eval t : ℝ) : ℂ) * Complex.I) * H t‖
      ≤ (1 / lam ^ 2) *
          ((C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
            4 * (d : ℝ) ^ 4 * A)) / ((b - a) ^ 2 * μ ^ 2 * (x - y) ^ 2) * (b - a)) :=
        mul_le_mul_of_nonneg_left hint_bnd' (by positivity)
    _ = (C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
          4 * (d : ℝ) ^ 4 * A)) / (lam ^ 2 * (b - a) * μ ^ 2 * (x - y) ^ 2) := by
        have hne_ba : b - a ≠ 0 := hba.ne'
        field_simp

end Helpers

/-! ### Main Phong--Stein Theorem and Witnesses -/

section MainTheorem

private lemma ttStar_kernel_row_integral_le {S : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ}
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    {x₁ x₂ a b δ μ A C : ℝ} (hab : a < b) (hIδ : b - a ≤ δ) (hμ : 0 < μ)
    (hsupp : tsupport (Function.uncurry ψ) ⊆ Set.Icc x₁ x₂ ×ˢ Set.Icc a b)
    (hderiv : ∀ (x t : ℝ) (N : ℕ), N ≤ 2 →
      ‖iteratedDeriv N (fun s ↦ ψ x s) t‖ ≤ C * δ⁻¹ ^ N)
    {d : ℕ} (hpoly : ∀ x ∈ Set.Icc x₁ x₂, ∃ P : ℝ[X], P.natDegree ≤ d ∧
      ∀ t ∈ Set.Icc a b, S x t = P.eval t)
    (hmix : ∀ x ∈ Set.Icc x₁ x₂, ∀ t ∈ Set.Icc a b,
      μ ≤ ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ∧
      ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ≤ A * μ)
    {lam : ℝ} (hlam : 0 < lam) :
    let Ktt : ℝ → ℝ → ℂ := fun x y ↦
      ∫ t : ℝ, Complex.exp (((lam * (S x t - S y t) : ℝ) : ℂ) * Complex.I) *
        (ψ x t * starRingEnd ℂ (ψ y t))
    (∀ x : ℝ, Integrable (fun y ↦ ‖Ktt x y‖) volume) ∧
      (∀ x : ℝ, ∫ y : ℝ, ‖Ktt x y‖ ∂volume ≤ phongSteinConst d A C ^ 2 / (lam * μ)) := by
  intro Ktt
  have hC0 : 0 ≤ C := by
    have h0 := hderiv 0 0 0 (by norm_num)
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  by_cases hx12 : x₁ ≤ x₂
  swap
  · push Not at hx12
    have hK0 : ∀ x y, Ktt x y = 0 := fun x y ↦ by
      refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
      have hnot : (x, t) ∉ tsupport (Function.uncurry ψ) := fun hm ↦
        not_le_of_gt hx12 ((hsupp hm).1.1.trans (hsupp hm).1.2)
      have h0 : ψ x t = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      simp [h0]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp_rw [hK0, norm_zero]
      exact integrable_zero _ _ _
    · simp_rw [hK0, norm_zero, integral_zero]
      exact div_nonneg (sq_nonneg _) (mul_pos hlam hμ).le
  have hA0 : 0 ≤ A := by
    have h1 := (hmix x₁ ⟨le_rfl, hx12⟩ a ⟨le_rfl, hab.le⟩).1
    have h2 := (hmix x₁ ⟨le_rfl, hx12⟩ a ⟨le_rfl, hab.le⟩).2
    nlinarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hK_vanish : ∀ x y, (x ∉ Set.Icc x₁ x₂ ∨ y ∉ Set.Icc x₁ x₂) → Ktt x y = 0 := by
    intro x y hxy
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    rcases hxy with hx | hy
    · have hnot : (x, t) ∉ tsupport (Function.uncurry ψ) := fun hm ↦ hx (hsupp hm).1
      have h0 : ψ x t = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      simp [h0]
    · have hnot : (y, t) ∉ tsupport (Function.uncurry ψ) := fun hm ↦ hy (hsupp hm).1
      have h0 : ψ y t = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      simp [h0]
  have hK_eq_Icc : ∀ x y, Ktt x y =
      ∫ t in a..b, Complex.exp (((lam * (S x t - S y t) : ℝ) : ℂ) * Complex.I) *
        (ψ x t * starRingEnd ℂ (ψ y t)) := by
    intro x y
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hnot : (x, t) ∉ tsupport (Function.uncurry ψ) := fun hm ↦ ht (hsupp hm).2
    have h0 : ψ x t = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
    simp [h0]
  have hK_cont : Continuous (Function.uncurry Ktt) := by
    have hker_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        Complex.exp (((lam * (S p.1.1 p.2 - S p.1.2 p.2) : ℝ) : ℂ) * Complex.I) *
          (ψ p.1.1 p.2 * starRingEnd ℂ (ψ p.1.2 p.2))) := by
      refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
      · refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((hS.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).sub
            (hS.continuous.comp (continuous_fst.snd.prodMk continuous_snd))))).mul
          continuous_const)
      · exact hψ.continuous.comp (continuous_fst.fst.prodMk continuous_snd)
      · exact continuous_star.comp (hψ.continuous.comp (continuous_fst.snd.prodMk continuous_snd))
    have hker_supp : ∀ p : ℝ × ℝ, ∀ t ∉ Set.Icc a b,
        Complex.exp (((lam * (S p.1 t - S p.2 t) : ℝ) : ℂ) * Complex.I) *
          (ψ p.1 t * starRingEnd ℂ (ψ p.2 t)) = 0 := by
      intro p t ht
      have hnot : (p.1, t) ∉ tsupport (Function.uncurry ψ) := fun hm ↦ ht (hsupp hm).2
      have h0 : ψ p.1 t = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      simp [h0]
    exact continuousOn_univ.mp <|
      continuousOn_integral_of_compact_support isCompact_Icc hker_cont.continuousOn
        fun p t _ ht ↦ hker_supp p t ht
  have hK_near : ∀ x y, ‖Ktt x y‖ ≤ C ^ 2 * (b - a) := by
    intro x y
    rw [hK_eq_Icc]
    have hbnd : ∀ t ∈ Set.Ioc a b,
        ‖Complex.exp (((lam * (S x t - S y t) : ℝ) : ℂ) * Complex.I) *
          (ψ x t * starRingEnd ℂ (ψ y t))‖ ≤ C ^ 2 := by
      intro t _
      rw [norm_mul, norm_complex_exp_mul_I, one_mul, norm_mul, starRingEnd_apply, norm_star]
      have hx0 := hderiv x t 0 (by norm_num)
      have hy0 := hderiv y t 0 (by norm_num)
      simp only [iteratedDeriv_zero, pow_zero, mul_one] at hx0 hy0
      nlinarith [norm_nonneg (ψ x t), norm_nonneg (ψ y t)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C ^ 2) (Set.uIoc_of_le hab.le ▸ hbnd)
    rwa [abs_of_nonneg hba.le] at h
  set C₂ : ℝ := C ^ 2 * (4 + 12 * (d : ℝ) ^ 2 * A + 12 * (d : ℝ) ^ 4 * A ^ 2 +
    4 * (d : ℝ) ^ 4 * A)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hK_far : ∀ x y, x ≠ y →
      ‖Ktt x y‖ ≤ C₂ / (lam ^ 2 * (b - a) * μ ^ 2 * (x - y) ^ 2) := by
    intro x y hxy
    by_cases hmem : x ∈ Set.Icc x₁ x₂ ∧ y ∈ Set.Icc x₁ x₂
    · rw [hK_eq_Icc]
      exact ttStar_kernel_far_bound hS hψ hab hIδ hμ hsupp hderiv hpoly hmix hlam
        hmem.1 hmem.2 hxy
    · rw [not_and_or] at hmem
      rw [hK_vanish x y hmem, norm_zero]
      positivity
  set r : ℝ := (lam * μ * (b - a))⁻¹
  have hr : 0 < r := inv_pos.mpr (mul_pos (mul_pos hlam hμ) hba)
  let Snear : ℝ → Set ℝ := fun x ↦ Set.Icc (x - r) (x + r)
  have hSnear_meas : ∀ x : ℝ, MeasurableSet (Snear x) := fun _ ↦ measurableSet_Icc
  have hint_near : ∀ x : ℝ, IntegrableOn (fun y ↦ ‖Ktt x y‖) (Snear x) volume := fun x ↦
    ((hK_cont.comp (continuous_const.prodMk continuous_id)).norm).continuousOn.integrableOn_Icc
  have hioi : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Ioi r) volume := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr
    refine h0.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu_pos : 0 < u := hr.trans hu
    rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le]
    norm_num
  have hiic : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Iio (-r)) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi r = Set.Iio (-r) := by
      ext u
      simp [lt_neg]
    have hneg : IntegrableOn (fun u : ℝ ↦ ((-u) ^ 2)⁻¹) (Set.Iio (-r)) volume := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun u : ℝ ↦ (u ^ 2)⁻¹) (s := Set.Ioi r)
        (MeasurableEquiv.neg ℝ).measurableEmbedding
      rw [hpre] at h
      exact h.mpr hioi
    refine hneg.congr_fun (fun u _ ↦ ?_) measurableSet_Iio
    ring
  have hunion : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Iio (-r) ∪ Set.Ioi r) volume :=
    hiic.union hioi
  have htrans : ∀ x : ℝ, IntegrableOn (fun y : ℝ ↦ ((y - x) ^ 2)⁻¹)
      ((fun y : ℝ ↦ y - x) ⁻¹' (Set.Iio (-r) ∪ Set.Ioi r)) volume := fun x ↦
    ((measurePreserving_sub_right (volume : Measure ℝ) x).integrableOn_comp_preimage
      (MeasurableEquiv.subRight x).measurableEmbedding).mpr hunion
  have hsub : ∀ x : ℝ, (Snear x)ᶜ ⊆ (fun y : ℝ ↦ y - x) ⁻¹' (Set.Iio (-r) ∪ Set.Ioi r) := by
    intro x y hy
    simp only [Snear, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le,
      Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ioi] at hy ⊢
    rcases hy with hy | hy
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hint_far : ∀ x : ℝ, IntegrableOn (fun y ↦ ‖Ktt x y‖) (Snear x)ᶜ volume := by
    intro x
    have hmeas : AEStronglyMeasurable (fun y ↦ ‖Ktt x y‖) (volume.restrict (Snear x)ᶜ) :=
      (hK_cont.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable
    refine ((htrans x |>.mono_set (hsub x)).const_mul
      (C₂ / (lam ^ 2 * (b - a) * μ ^ 2))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (hSnear_meas x).compl] with y hy
    simp only [Snear, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
    have hxy : x ≠ y := by rcases hy with hy | hy <;> linarith
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (hK_far x y hxy).trans_eq ?_
    dsimp only [C₂]
    have hne_ba : b - a ≠ 0 := hba.ne'
    have hne_lam : lam ≠ 0 := hlam.ne'
    have hne_mu : μ ≠ 0 := hμ.ne'
    have hne_yx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
    field_simp
  have hint_all : ∀ x : ℝ, Integrable (fun y ↦ ‖Ktt x y‖) volume := by
    intro x
    rw [← integrableOn_univ, ← Set.union_compl_self (Snear x)]
    exact (hint_near x).union (hint_far x)
  refine ⟨hint_all, fun x ↦ ?_⟩
  have hsplit : ∫ y : ℝ, ‖Ktt x y‖ ∂volume =
      (∫ y in Snear x, ‖Ktt x y‖ ∂volume) + (∫ y in (Snear x)ᶜ, ‖Ktt x y‖ ∂volume) :=
    (integral_add_compl (hSnear_meas x) (hint_all x)).symm
  have hnear_val : ∫ y in Snear x, ‖Ktt x y‖ ∂volume ≤ 2 * C ^ 2 / (lam * μ) := by
    calc ∫ y in Snear x, ‖Ktt x y‖ ∂volume
        ≤ ∫ _ in Snear x, (C ^ 2 * (b - a) : ℝ) ∂volume :=
          setIntegral_mono_on (hint_near x) (integrableOn_const (by simp [Snear]))
            (hSnear_meas x) fun y _ ↦ hK_near x y
      _ = (volume.real (Snear x)) * (C ^ 2 * (b - a)) := setIntegral_const _
      _ = ((x + r) - (x - r)) * (C ^ 2 * (b - a)) := by
          rw [Real.volume_real_Icc_of_le (by linarith)]
      _ = 2 * C ^ 2 / (lam * μ) := by
          dsimp only [r]
          have hne_lam : lam ≠ 0 := hlam.ne'
          have hne_mu : μ ≠ 0 := hμ.ne'
          have hne_ba : b - a ≠ 0 := hba.ne'
          ring_nf
          field_simp
  have hfar_val : ∫ y in (Snear x)ᶜ, ‖Ktt x y‖ ∂volume ≤ 2 * C₂ / (lam * μ) := by
    have hle1 : ∫ y in (Snear x)ᶜ, ‖Ktt x y‖ ∂volume ≤
        (C₂ / (lam ^ 2 * (b - a) * μ ^ 2)) *
          ∫ y in (fun y : ℝ ↦ y - x) ⁻¹' (Set.Iio (-r) ∪ Set.Ioi r),
            ((y - x) ^ 2)⁻¹ ∂volume := by
      rw [← integral_const_mul]
      refine le_trans
        (setIntegral_mono_on (hint_far x) (((htrans x).mono_set (hsub x)).const_mul _)
          (hSnear_meas x).compl fun y hy ↦ ?_)
        (setIntegral_mono_set ((htrans x).const_mul _)
          (.of_forall fun y ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _)))
          (ae_of_all _ (hsub x)))
      simp only [Snear, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
      have hxy : x ≠ y := by rcases hy with hy | hy <;> linarith
      refine (hK_far x y hxy).trans_eq ?_
      dsimp only [C₂]
      have hne_ba : b - a ≠ 0 := hba.ne'
      have hne_lam : lam ≠ 0 := hlam.ne'
      have hne_mu : μ ≠ 0 := hμ.ne'
      have hne_yx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
      rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
      field_simp
    have hval_ioi : ∫ u in Set.Ioi r, (u ^ 2)⁻¹ ∂volume = r⁻¹ := by
      have hcongr : ∫ u in Set.Ioi r, (u ^ 2)⁻¹ ∂volume =
          ∫ u in Set.Ioi r, u ^ (-2 : ℝ) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu_pos : 0 < u := hr.trans hu
        rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le]
        norm_num
      rw [hcongr, integral_Ioi_rpow_of_lt (a := -2) (c := r) (by norm_num) hr]
      have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [h1, Real.rpow_neg_one]
      ring
    have hval_iic : ∫ u in Set.Iio (-r), (u ^ 2)⁻¹ ∂volume = r⁻¹ := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi r = Set.Iio (-r) := by
        ext u
        simp [lt_neg]
      have hneg : ∫ u in Set.Iio (-r), ((-u) ^ 2)⁻¹ ∂volume =
          ∫ u in Set.Ioi r, (u ^ 2)⁻¹ ∂volume := by
        have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Ioi r)
        simpa only [hpre] using h
      rw [← hval_ioi, ← hneg]
      refine setIntegral_congr_fun measurableSet_Iio fun u _ ↦ ?_
      ring
    have hdisj : Disjoint (Set.Iio (-r)) (Set.Ioi r) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      linarith [Set.mem_Iio.mp hu1, Set.mem_Ioi.mp hu2]
    have hval_union : ∫ y in (fun y : ℝ ↦ y - x) ⁻¹' (Set.Iio (-r) ∪ Set.Ioi r),
        ((y - x) ^ 2)⁻¹ ∂volume = 2 * r⁻¹ := by
      have hch :=
        (measurePreserving_sub_right (volume : Measure ℝ) x).setIntegral_preimage_emb
          (MeasurableEquiv.subRight x).measurableEmbedding (fun u : ℝ ↦ (u ^ 2)⁻¹)
          (Set.Iio (-r) ∪ Set.Ioi r)
      rw [hch, setIntegral_union hdisj measurableSet_Ioi hiic hioi, hval_iic, hval_ioi, two_mul]
    calc ∫ y in (Snear x)ᶜ, ‖Ktt x y‖ ∂volume
        ≤ (C₂ / (lam ^ 2 * (b - a) * μ ^ 2)) * (2 * r⁻¹) := hle1.trans_eq (by rw [hval_union])
      _ = 2 * C₂ / (lam * μ) := by
          dsimp only [r]
          rw [inv_inv]
          have hne_lam : lam ≠ 0 := hlam.ne'
          have hne_mu : μ ≠ 0 := hμ.ne'
          have hne_ba : b - a ≠ 0 := hba.ne'
          field_simp
  calc ∫ y : ℝ, ‖Ktt x y‖ ∂volume
      = (∫ y in Snear x, ‖Ktt x y‖ ∂volume) + (∫ y in (Snear x)ᶜ, ‖Ktt x y‖ ∂volume) := hsplit
    _ ≤ 2 * C ^ 2 / (lam * μ) + 2 * C₂ / (lam * μ) := add_le_add hnear_val hfar_val
    _ = phongSteinConst d A C ^ 2 / (lam * μ) := by
        rw [phongSteinConst, Real.sq_sqrt (by positivity)]
        ring

/-- **Scale-dependent $(1+1)$-dimensional Phong--Stein estimate**: if $\psi \in C^2(\mathbb{R}^2;
\mathbb{C})$ is supported in a product rectangle $J \times I = [x_1, x_2] \times [a, b]$ with
$|I| = b - a \le \delta$, satisfies $|\partial_t^N \psi(x, t)| \le C \delta^{-N}$ ($N = 0, 1, 2$),
$t \mapsto \mathcal{S}(x, t)$ agrees on $I$ with a real polynomial of degree at most $d$ for every
$x \in J$, and $\mu \le |\partial_{xt}^2 \mathcal{S}(x, t)| \le A \mu$ throughout $J \times I$,
then for all $\lambda > 0$,
\[
  \|\mathcal{T}_\lambda\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})}
  \le C'(d, A, C)\,(\lambda \mu)^{-1/2}.
\] -/
theorem phongStein_L2_bound {S : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ}
    (hS : ContDiff ℝ 2 (Function.uncurry S)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    {x₁ x₂ a b δ μ A C : ℝ} (hab : a ≤ b) (hIδ : b - a ≤ δ) (hμ : 0 < μ)
    (hsupp : tsupport (Function.uncurry ψ) ⊆ Set.Icc x₁ x₂ ×ˢ Set.Icc a b)
    (hderiv : ∀ (x t : ℝ) (N : ℕ), N ≤ 2 →
      ‖iteratedDeriv N (fun s ↦ ψ x s) t‖ ≤ C * δ⁻¹ ^ N)
    {d : ℕ} (hpoly : ∀ x ∈ Set.Icc x₁ x₂, ∃ P : ℝ[X], P.natDegree ≤ d ∧
      ∀ t ∈ Set.Icc a b, S x t = P.eval t)
    (hmix : ∀ x ∈ Set.Icc x₁ x₂, ∀ t ∈ Set.Icc a b,
      μ ≤ ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ∧
      ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ≤ A * μ)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖phongSteinOp S ψ lam hS.continuous hψ.continuous
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
          ((subset_tsupport _).trans hsupp))‖ ≤
      phongSteinConst d A C * (lam * μ) ^ (-(1 / 2 : ℝ)) := by
  have hsupp_cpt : HasCompactSupport (Function.uncurry ψ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      ((subset_tsupport _).trans hsupp)
  set T := phongSteinOp S ψ lam hS.continuous hψ.continuous hsupp_cpt
  have hC_nn : 0 ≤ phongSteinConst d A C := phongSteinConst_nonneg d A C
  have hrhs_nn : 0 ≤ phongSteinConst d A C * (lam * μ) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg hC_nn (Real.rpow_nonneg (mul_pos hlam hμ).le _)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hψ0 : ∀ x t : ℝ, ψ x t = 0 := by
      intro x t
      have hsub_slice : tsupport (fun u ↦ ψ x u) ⊆
          {u | (x, u) ∈ tsupport (Function.uncurry ψ)} :=
        closure_minimal (fun u hu ↦ subset_tsupport _ hu)
          ((isClosed_tsupport (Function.uncurry ψ)).preimage
            (continuous_const.prodMk continuous_id))
      by_cases ht : t = a
      · subst ht
        have hleft : Tendsto (fun s ↦ ψ x s) (𝓝[<] t) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
            (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ by
              have hmem := (hsupp (hsub_slice hm)).2
              rw [Set.Icc_self, Set.mem_singleton_iff] at hmem
              exact hs.ne hmem).eq_of_nhds.symm)
        have hcont_at : ContinuousAt (fun s ↦ ψ x s) t :=
          (hψ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        exact tendsto_nhds_unique (hcont_at.tendsto.mono_left nhdsWithin_le_nhds) hleft
      · exact (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ by
          have hmem := (hsupp (hsub_slice hm)).2
          rw [Set.Icc_self, Set.mem_singleton_iff] at hmem
          exact ht hmem).eq_of_nhds
    have hK0 : phongSteinKernelLp S ψ lam hS.continuous hψ.continuous hsupp_cpt = 0 := by
      refine Lp.ext (MemLp.coeFn_toLp _ |>.trans (.of_forall fun p ↦ ?_))
      simp [phongSteinKernel, hψ0 p.1 p.2]
    have hT0 : T = 0 := by
      dsimp only [T, phongSteinOp]
      rw [hK0, map_zero]
    rw [hT0, norm_zero]
    exact hrhs_nn
  · obtain ⟨hint_row, hrow_le⟩ :=
      ttStar_kernel_row_integral_le hS hψ hab_lt hIδ hμ hsupp hderiv hpoly hmix hlam
    set K := phongSteinKernelLp S ψ lam hS.continuous hψ.continuous hsupp_cpt
    set G := compKernelL2 K (adjointKernelL2 K)
    have hTT_eq : T.comp (ContinuousLinearMap.adjoint T) = hilbertSchmidtIntegralCLM G := by
      dsimp only [T, phongSteinOp, G]
      rw [adjoint_hilbertSchmidtIntegralCLM, ← hilbertSchmidtIntegralCLM_compKernelL2]
    set Ktt : ℝ → ℝ → ℂ := fun x y ↦
      ∫ t : ℝ, Complex.exp (((lam * (S x t - S y t) : ℝ) : ℂ) * Complex.I) *
        (ψ x t * starRingEnd ℂ (ψ y t))
    have hG_ae : G =ᵐ[volume.prod volume] Function.uncurry Ktt := by
      have hK_ae : K =ᵐ[volume.prod volume] phongSteinKernel S ψ lam := MemLp.coeFn_toLp _
      have hadj_ae : adjointKernelL2 K =ᵐ[volume.prod volume]
          fun q : ℝ × ℝ ↦ starRingEnd ℂ (phongSteinKernel S ψ lam q.swap) := by
        filter_upwards [coeFn_adjointKernelL2 K,
          (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
            (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hK_ae] with q h1 h2
        dsimp only [Function.comp_apply] at h2
        rw [h1, h2]
      have hq1 : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2))
          ((volume.prod volume).prod volume) (volume.prod volume) :=
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).prodMap
          (QuasiMeasurePreserving.id (μ := (volume : Measure ℝ)))
      have hq2 : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.2))
          ((volume.prod volume).prod volume) (volume.prod volume) :=
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).quasiMeasurePreserving.comp
          ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
            (ν := (volume : Measure ℝ))).prodMap
            (QuasiMeasurePreserving.id (μ := (volume : Measure ℝ))))
      filter_upwards [coeFn_compKernelL2 K (adjointKernelL2 K),
        Measure.ae_ae_of_ae_prod (hq1.ae_eq_comp hK_ae),
        Measure.ae_ae_of_ae_prod (hq2.ae_eq_comp hadj_ae)] with p hp hp1 hp2
      rw [hp]
      refine integral_congr_ae ((hp1.and hp2).mono fun t ⟨ht1, ht2⟩ ↦ ?_)
      dsimp only [Function.comp_apply] at ht1 ht2 ⊢
      rw [ht1, ht2, Prod.swap_prod_mk, phongSteinKernel, phongSteinKernel]
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      have hmul :
          Complex.exp (((lam * S p.1 t : ℝ) : ℂ) * Complex.I) * ψ p.1 t *
            (Complex.exp (-(((lam * S p.2 t : ℝ) : ℂ) * Complex.I)) *
              starRingEnd ℂ (ψ p.2 t)) =
          (Complex.exp (((lam * S p.1 t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((lam * S p.2 t : ℝ) : ℂ) * Complex.I))) *
            (ψ p.1 t * starRingEnd ℂ (ψ p.2 t)) := by
        ring
      rw [hmul, ← Complex.exp_add]
      have hexp : (((lam * S p.1 t : ℝ) : ℂ) * Complex.I +
          -(((lam * S p.2 t : ℝ) : ℂ) * Complex.I)) =
          (((lam * (S p.1 t - S p.2 t) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hexp]
    set M : ℝ := phongSteinConst d A C ^ 2 / (lam * μ)
    have hM_nn : 0 ≤ M := div_nonneg (sq_nonneg _) (mul_pos hlam hμ).le
    have hTT_norm : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤ M := by
      rw [hTT_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun u ↦ ?_
      have hsymm : ∀ x y : ℝ, ‖Ktt x y‖ = ‖Ktt y x‖ := fun x y ↦ by
        have hconj : starRingEnd ℂ (Ktt x y) = Ktt y x := by
          dsimp only [Ktt]
          rw [← integral_conj]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
            starRingEnd_self_apply]
          have hexp : (((lam * (S x t - S y t) : ℝ) : ℂ) * -Complex.I) =
              (((lam * (S y t - S x t) : ℝ) : ℂ) * Complex.I) := by
            push_cast
            ring
          rw [hexp]
          ring
        rw [← hconj, starRingEnd_apply, norm_star]
      have hK_meas : AEStronglyMeasurable (Function.uncurry fun x y ↦ ‖Ktt x y‖)
          (volume.prod volume) :=
        ((Lp.aestronglyMeasurable G).congr hG_ae).norm
      have hK_nn : ∀ᵐ p ∂(volume.prod volume), 0 ≤ (Function.uncurry fun x y ↦ ‖Ktt x y‖) p :=
        .of_forall fun p ↦ norm_nonneg _
      have hschur := eLpNorm_integral_mul_le_weighted hK_meas hK_nn
        (p := 2) (p' := 2) (q := 2) (by norm_num) le_rfl (by norm_num)
        (δ₁ := 1 / 2) (δ₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (h₁ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (.of_forall fun _ ↦ zero_lt_one)
        (h₂ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (.of_forall fun _ ↦ zero_le_one)
        hM_nn hM_nn
        (.of_forall fun x ↦ by
          simpa only [show (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 by norm_num, Real.rpow_one,
            Real.one_rpow, mul_one] using hint_row x)
        (.of_forall fun x ↦ by
          simpa only [show (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 by norm_num, Real.rpow_one,
            Real.one_rpow, mul_one] using hrow_le x)
        (.of_forall fun y ↦ by
          simpa only [show (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 by norm_num, Real.rpow_one,
            Real.one_rpow, mul_one, hsymm] using hint_row y)
        (.of_forall fun y ↦ by
          simpa only [show (1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal = 1 by norm_num, Real.rpow_one,
            Real.one_rpow, mul_one, hsymm] using hrow_le y)
        (g := fun y ↦ ‖u y‖) (Lp.aestronglyMeasurable u).norm
      have hGu_le : eLpNorm (hilbertSchmidtIntegralCLM G u) 2 volume ≤
          eLpNorm (fun x ↦ ∫ y, ‖Ktt x y‖ * ‖u y‖ ∂volume) 2 volume := by
        refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) ?_
        filter_upwards [coeFn_hilbertSchmidtIntegralCLM G u,
          Measure.ae_ae_of_ae_prod hG_ae] with x hx hGx
        rw [hx]
        calc ‖∫ y, G (x, y) * u y ∂volume‖
            ≤ ∫ y, ‖G (x, y) * u y‖ ∂volume := norm_integral_le_integral_norm _
          _ = ∫ y, ‖Ktt x y‖ * ‖u y‖ ∂volume := by
              refine integral_congr_ae (hGx.mono fun y hy ↦ ?_)
              dsimp only
              rw [hy, Function.uncurry_apply_pair, norm_mul]
      have hrhs_eq : ENNReal.ofReal (M ^ (1 / (2 : ℝ≥0∞).toReal) *
          M ^ (1 / (2 : ℝ≥0∞).toReal)) * eLpNorm (fun y ↦ ‖u y‖) 2 volume =
          ENNReal.ofReal M * eLpNorm u 2 volume := by
        have hM_mul : M ^ (1 / (2 : ℝ≥0∞).toReal) * M ^ (1 / (2 : ℝ≥0∞).toReal) = M := by
          simp only [ENNReal.toReal_ofNat]
          rw [← Real.rpow_add' hM_nn (by norm_num)]
          norm_num
        rw [hM_mul, eLpNorm_norm _ (Lp.aestronglyMeasurable u)]
      have heLp_le : eLpNorm (hilbertSchmidtIntegralCLM G u) 2 volume ≤
          ENNReal.ofReal M * eLpNorm u 2 volume :=
        hGu_le.trans (hschur.trans_eq hrhs_eq)
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hM_nn, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) heLp_le
    have hT_sq : ‖T‖ ^ 2 ≤ M := by
      have hnorm_sq : ‖T‖ ^ 2 = ‖T.comp (ContinuousLinearMap.adjoint T)‖ := by
        have hadj := ContinuousLinearMap.norm_adjoint_comp_self (ContinuousLinearMap.adjoint T)
        rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint.norm_map] at hadj
        rw [sq, hadj]
      exact hnorm_sq ▸ hTT_norm
    calc ‖T‖ = Real.sqrt (‖T‖ ^ 2) := (Real.sqrt_sq (norm_nonneg T)).symm
      _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hT_sq
      _ = phongSteinConst d A C * (lam * μ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [M]
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hC_nn,
            Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (mul_pos hlam hμ).le]

end MainTheorem

end MeasureTheory
