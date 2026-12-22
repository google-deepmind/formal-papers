module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.BrownianMotion.Multivariate
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Martingale.ContinuousStopping

/-!
# Dynkin's formula for multivariate Brownian motion

This module establishes the martingale characterization of the infinitesimal generator of a
filtered `ι`-dimensional Brownian motion with positive semidefinite covariance matrix `K` and
derives Dynkin's formula for bounded stopping times under standard Lean axioms.

For a `C²` test function `f : EuclideanSpace ℝ ι → ℝ`, the infinitesimal generator is
`brownianGenerator K f x = (1 / 2) ∑_{i, j} K_{ij} (D² f x)(e_i, e_j)`. When `f`, `D f`, and
`D² f` are globally bounded and `D² f` is uniformly continuous, a dyadic-partition second-order
Taylor expansion and dominated convergence prove that
`M_t = f(B_t) - ∫_0^t (L f)(B_u) du` is a continuous martingale, yielding Dynkin's formula via
optional sampling. Localization with a smooth bump function extends Dynkin's formula to arbitrary
`C²` functions whenever the stopped process remains inside a deterministic ball up to `τ`.

## Main definitions

* `PaperLib.Probability.brownianGenerator`: the second-order differential operator
  `(1 / 2) ∑_{i, j} K_{ij} (D² f x)(e_i, e_j)` (with characterization `brownianGenerator_eq_sum`).

## Main results

* `PaperLib.Probability.IsFilteredBrownian.martingale_sub_integral_brownianGenerator`:
  `f(B_t) - ∫_0^t (L f)(B_u) du` is a martingale for bounded `C²` functions with uniformly
  continuous Hessian.
* `PaperLib.Probability.IsFilteredBrownian.dynkin_formula_of_bounded_hessian`: Dynkin's formula
  for bounded `C²` functions with uniformly continuous Hessian at any bounded stopping time.
* `PaperLib.Probability.IsFilteredBrownian.dynkin_formula_of_contDiff_of_stopped_bounded`:
  Dynkin's formula for arbitrary `C²` functions when `‖B_s‖ ≤ R` for all `s ≤ τ`.

## References

* B. Øksendal, *Stochastic Differential Equations*, 6th edition, Springer, 2003,
  Theorem 7.4.1 (Dynkin's formula), doi:10.1007/978-3-642-14394-6.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd edition, Springer,
  1991, Chapter 3, §3.3, doi:10.1007/978-1-4612-0949-2.
* Xinyu Wu, *A Stochastic Calculus Approach to the Oracle Separation of BQP and PH*,
  doi:10.4086/toc.2022.v018a017 (2022) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal Matrix RealInnerProductSpace

namespace PaperLib.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **infinitesimal generator** of a multivariate Brownian motion with covariance matrix `K`
acting on `f : EuclideanSpace ℝ ι → ℝ`:
`(L f)(x) = (1 / 2) ∑_{i, j} K_{ij} (D² f x)(e_i, e_j)`. -/
@[expose] def brownianGenerator (K : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
    K i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ j)

omit [DecidableEq ι] in
theorem brownianGenerator_eq_sum (K : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    brownianGenerator K f x =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        K i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ j) := by
  rfl

omit [DecidableEq ι] in
theorem brownianGenerator_congr_of_eventuallyEq {K : Matrix ι ι ℝ}
    {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (h : f =ᶠ[𝓝 x] g) :
    brownianGenerator K f x = brownianGenerator K g x := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  have h2 : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := h1.fderiv_eq
  simp only [brownianGenerator, h2]

omit [DecidableEq ι] in
theorem continuous_brownianGenerator {K : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (brownianGenerator K f) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  have hsum_cont : ∀ (s : Finset ι) (g : ι → EuclideanSpace ℝ ι → ℝ),
      (∀ a ∈ s, Continuous (g a)) → Continuous (fun x ↦ ∑ a ∈ s, g a x) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
  unfold brownianGenerator
  refine continuous_const.mul (hsum_cont Finset.univ
    (fun i x ↦ ∑ j : ι, K i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ j)) fun i _ ↦
    hsum_cont Finset.univ
      (fun j x ↦ K i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ j)) fun j _ ↦ ?_)
  exact continuous_const.mul ((hD2.clm_apply continuous_const).clm_apply continuous_const)

omit [DecidableEq ι] in
theorem abs_brownianGenerator_le {K : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {C₂ : ℝ}
    (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) (x : EuclideanSpace ℝ ι) :
    |brownianGenerator K f x| ≤
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |K i j|) * max C₂ 0 := by
  unfold brownianGenerator
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum : |∑ i : ι, ∑ j : ι, K i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)| ≤
      (∑ i : ι, ∑ j : ι, |K i j|) * max C₂ 0 := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    have hbi : ‖EuclideanSpace.basisFun ι ℝ i‖ = 1 :=
      (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
    have hbj : ‖EuclideanSpace.basisFun ι ℝ j‖ = 1 :=
      (EuclideanSpace.basisFun ι ℝ).orthonormal.1 j
    have hD2 : |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ j)| ≤ max C₂ 0 := by
      calc |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)
              (EuclideanSpace.basisFun ι ℝ j)|
          = ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)
              (EuclideanSpace.basisFun ι ℝ j)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun ι ℝ i)‖ *
              ‖EuclideanSpace.basisFun ι ℝ j‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖EuclideanSpace.basisFun ι ℝ i‖) *
              ‖EuclideanSpace.basisFun ι ℝ j‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by rw [hbi, hbj, mul_one, mul_one]
        _ ≤ C₂ := hC₂ x
        _ ≤ max C₂ 0 := le_max_left _ _
    exact mul_le_mul_of_nonneg_left hD2 (abs_nonneg _)
  linarith

/-! ### Second-order Taylor expansion with integral remainder -/

/-- Exact integral-remainder second-order Taylor formula for `C²` real-valued functions on a
normed real vector space. -/
private lemma taylor_second_order_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x h : E) :
    f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h =
      ∫ θ in (0 : ℝ)..1, (1 - θ) *
        (fderiv ℝ (fderiv ℝ f) (x + θ • h) h h - fderiv ℝ (fderiv ℝ f) x h h) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  let γ : ℝ → E := fun θ ↦ x + θ • h
  have hγ_deriv (θ : ℝ) : HasDerivAt γ h θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • h) h θ := by
      simpa using (hasDerivAt_id θ).smul_const h
    exact h1.const_add x
  have h1_deriv (θ : ℝ) : HasDerivAt (fun t ↦ f (γ t)) (fderiv ℝ f (γ θ) h) θ := by
    have hfd : HasFDerivAt f (fderiv ℝ f (γ θ)) (γ θ) :=
      (hf1.differentiable one_ne_zero (γ θ)).hasFDerivAt
    exact hfd.comp_hasDerivAt θ (hγ_deriv θ)
  have h2_deriv (θ : ℝ) :
      HasDerivAt (fun t ↦ fderiv ℝ f (γ t) h) (fderiv ℝ (fderiv ℝ f) (γ θ) h h) θ := by
    have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ θ)) (γ θ) :=
      (hDf1.differentiable one_ne_zero (γ θ)).hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) (γ θ) h) θ :=
      hfd.comp_hasDerivAt θ (hγ_deriv θ)
    simpa using hcomp.clm_apply (hasDerivAt_const θ h)
  let φ : ℝ → ℝ := fun θ ↦ f (γ θ) + (1 - θ) * fderiv ℝ f (γ θ) h
  have hφ_deriv (θ : ℝ) : HasDerivAt φ ((1 - θ) * fderiv ℝ (fderiv ℝ f) (γ θ) h h) θ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := by
      have h := (hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)
      rw [zero_sub] at h
      exact h
    have hprod := hsub.mul (h2_deriv θ)
    have hsum := (h1_deriv θ).add hprod
    convert hsum using 1
    ring
  have hD2_cont : Continuous (fun θ : ℝ ↦ fderiv ℝ (fderiv ℝ f) (γ θ) h h) := by
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact ((hDf1.continuous_fderiv one_ne_zero).comp hγc |>.clm_apply continuous_const).clm_apply
      continuous_const
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * fderiv ℝ (fderiv ℝ f) (γ θ) h h)
      volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hD2_cont).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * fderiv ℝ (fderiv ℝ f) x h h)
      volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hftc : ∫ θ in (0 : ℝ)..1, (1 - θ) * fderiv ℝ (fderiv ℝ f) (γ θ) h h = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hφ_deriv θ) hint1
  have hconst : ∫ θ in (0 : ℝ)..1, (1 - θ) * fderiv ℝ (fderiv ℝ f) x h h =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h := by
    have hint_id : IntervalIntegrable (fun θ : ℝ ↦ θ) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hint_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hsub_eq : (fun θ : ℝ ↦ (1 - θ) *
      (fderiv ℝ (fderiv ℝ f) (γ θ) h h - fderiv ℝ (fderiv ℝ f) x h h)) =
      fun θ ↦ (1 - θ) * fderiv ℝ (fderiv ℝ f) (γ θ) h h -
        (1 - θ) * fderiv ℝ (fderiv ℝ f) x h h := by
    ext θ; ring
  rw [hsub_eq, intervalIntegral.integral_sub hint1 hint2, hftc, hconst]
  simp [φ, γ]
  ring

/-- Uniform quadratic+quartic error bound for the second-order Taylor remainder when `D² f` is
bounded and uniformly continuous in operator norm. -/
private lemma taylor_second_order_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂)
    (huc : ∀ ε > 0, ∃ η > 0, ∀ x y, ‖x - y‖ < η →
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ x h : E,
      |f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h| ≤
        (ε / 2) * ‖h‖ ^ 2 + C₄ * ‖h‖ ^ 4 := by
  obtain ⟨η, hη_pos, hη⟩ := huc ε hε
  refine ⟨C₂ / η ^ 2, by positivity, fun x h ↦ ?_⟩
  rw [taylor_second_order_remainder hf x h]
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - θ) * (fderiv ℝ (fderiv ℝ f) (x + θ • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖ ≤
        (1 - θ) * (ε * ‖h‖ ^ 2 + (2 * C₂ / η ^ 2) * ‖h‖ ^ 4) := by
    intro θ hθ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ1]
    refine mul_le_mul_of_nonneg_left ?_ hθ1
    have hdiff_op : |fderiv ℝ (fderiv ℝ f) (x + θ • h) h h - fderiv ℝ (fderiv ℝ f) x h h| ≤
        ‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ ^ 2 := by
      have h1 : fderiv ℝ (fderiv ℝ f) (x + θ • h) h h - fderiv ℝ (fderiv ℝ f) x h h =
          (fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x) h h := rfl
      rw [h1, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x) h h‖
          ≤ ‖(fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x) h‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖) * ‖h‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ ^ 2 := by ring
    refine hdiff_op.trans ?_
    by_cases hh : ‖h‖ < η
    · have hdist : ‖(x + θ • h) - x‖ < η := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
        calc θ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
          _ = ‖h‖ := one_mul _
          _ < η := hh
      have hlt : ‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ < ε :=
        hη (x + θ • h) x hdist
      have hnn : 0 ≤ (2 * C₂ / η ^ 2) * ‖h‖ ^ 4 := by positivity
      have h1 : ‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ ^ 2 ≤
          ε * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
      linarith
    · push Not at hh
      have h1 := hC₂ (x + θ • h)
      have h2 := hC₂ x
      have htri : ‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 * C₂ :=
        (norm_sub_le (fderiv ℝ (fderiv ℝ f) (x + θ • h)) (fderiv ℝ (fderiv ℝ f) x)).trans
          (by linarith)
      have hratio : (1 : ℝ) ≤ ‖h‖ ^ 2 / η ^ 2 := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ hη_pos.le hh 2
      have hnn : 0 ≤ ε * ‖h‖ ^ 2 := by positivity
      have h2 : ‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ ^ 2 ≤
          (2 * C₂ / η ^ 2) * ‖h‖ ^ 4 := by
        calc ‖fderiv ℝ (fderiv ℝ f) (x + θ • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ ^ 2
            ≤ (2 * C₂) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right htri (sq_nonneg _)
          _ = (2 * C₂) * ‖h‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ (2 * C₂) * ‖h‖ ^ 2 * (‖h‖ ^ 2 / η ^ 2) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (2 * C₂ / η ^ 2) * ‖h‖ ^ 4 := by ring
      linarith
  have hbound_ae : ∀ᵐ θ ∂volume, θ ∈ Ioc (0 : ℝ) 1 →
      ‖(1 - θ) * (fderiv ℝ (fderiv ℝ f) (x + θ • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖ ≤
        (1 - θ) * (ε * ‖h‖ ^ 2 + (2 * C₂ / η ^ 2) * ‖h‖ ^ 4) :=
    Filter.Eventually.of_forall fun θ hθ ↦
      hbound θ (by rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)])
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
    (by norm_num) hbound_ae
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans_eq ?_
  have hint_id : IntervalIntegrable (fun θ : ℝ ↦ θ) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const hint_id,
    intervalIntegral.integral_const, integral_id]
  ring

/-! ### Riemann sum convergence for continuous functions -/

private lemma tendsto_riemann_sum_left {g : ℝ → ℝ} (hg : Continuous g) {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (n + 1),
      ((t - s) / (n + 1 : ℝ)) * g (s + (r : ℝ) * ((t - s) / (n + 1 : ℝ))))
      atTop (𝓝 (∫ u in s..t, g u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_lt_of_le hst with rfl | hlt
  · refine ⟨0, fun n _ ↦ ?_⟩
    simp [hε]
  have hts : 0 < t - s := sub_pos.2 hlt
  have huc : UniformContinuousOn g (Icc s t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (t - s))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  set h : ℝ := (t - s) / ((n + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    have hn1 : (t - s) / δ < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      push_cast
      linarith
    rw [div_lt_iff₀ hδ_pos] at hn1
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  let a : ℕ → ℝ := fun r ↦ s + (r : ℝ) * h
  have ha0 : a 0 = s := by simp [a]
  have han : a (n + 1) = t := by
    simp only [a, h, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  have hsplit : ∫ u in s..t, g u = ∑ r ∈ Finset.range (n + 1), ∫ u in a r..a (r + 1), g u := by
    rw [← ha0, ← han]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun r _ ↦ hg.intervalIntegrable _ _)).symm
  rw [Real.dist_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm (r : ℕ) (hr : r ∈ Finset.range (n + 1)) :
      |h * g (a r) - ∫ u in a r..a (r + 1), g u| ≤ h * (ε / (2 * (t - s))) := by
    have hr_lt : r < n + 1 := Finset.mem_range.1 hr
    have har_le : a r ≤ a (r + 1) := by
      simp only [a, Nat.cast_add, Nat.cast_one]
      nlinarith
    have hconst : h * g (a r) = ∫ _ in a r..a (r + 1), g (a r) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : a (r + 1) - a r = h := by
        simp only [a, Nat.cast_add, Nat.cast_one]; ring
      rw [hdiff]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hg.intervalIntegrable _ _)]
    have hbound : ∀ u ∈ Set.uIoc (a r) (a (r + 1)), ‖g (a r) - g u‖ ≤ ε / (2 * (t - s)) := by
      intro u hu
      rw [Set.uIoc_of_le har_le] at hu
      have har_mem : a r ∈ Icc s t := by
        refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) hh_pos.le), ?_⟩
        have hr1 : (r : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hr_lt.le
        have : (r : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hr1 hh_pos.le
        have hnh : ((n + 1 : ℕ) : ℝ) * h = t - s := mul_div_cancel₀ _ (by positivity)
        simp only [a]; linarith
      have hu_mem : u ∈ Icc s t := by
        refine ⟨le_trans har_mem.1 hu.1.le, le_trans hu.2 ?_⟩
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hr_lt
        have : ((r + 1 : ℕ) : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right hr1 hh_pos.le
        have hnh : ((n + 1 : ℕ) : ℝ) * h = t - s := mul_div_cancel₀ _ (by positivity)
        simp only [a]; linarith
      have hdu : dist (a r) u < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.1.le)]
        have hdiff : a (r + 1) - a r = h := by simp only [a, Nat.cast_add, Nat.cast_one]; ring
        linarith [hu.2]
      have hlt := hδ (a r) har_mem u hu_mem hdu
      simpa only [Real.dist_eq, Real.norm_eq_abs] using hlt.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a r) (b := a (r + 1))
      hbound
    have hdiff : a (r + 1) - a r = h := by simp only [a, Nat.cast_add, Nat.cast_one]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 har_le), hdiff, mul_comm] at hle
    exact hle
  calc |∑ r ∈ Finset.range (n + 1), (((t - s) / (n + 1 : ℝ)) *
          g (s + (r : ℝ) * ((t - s) / (n + 1 : ℝ))) - ∫ u in a r..a (r + 1), g u)|
      = |∑ r ∈ Finset.range (n + 1), (h * g (a r) - ∫ u in a r..a (r + 1), g u)| := by
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [h, a]
    _ ≤ ∑ r ∈ Finset.range (n + 1), |h * g (a r) - ∫ u in a r..a (r + 1), g u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range (n + 1), h * (ε / (2 * (t - s))) := Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * (h * (ε / (2 * (t - s)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 2 := by
        have hnh : ((n + 1 : ℕ) : ℝ) * h = t - s := mul_div_cancel₀ _ (by positivity)
        rw [← mul_assoc, hnh]
        field_simp [hts.ne']
    _ < ε := half_lt_self hε

/-! ### Moment bounds and generator martingale for multivariate Brownian motion -/

namespace IsFilteredBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
  {K : Matrix ι ι ℝ} {P : Measure Ω}

/-- Fourth-moment bound for increments of a multivariate Brownian motion:
`E[‖B_t - B_s‖⁴] ≤ 3 |ι| (∑_i K_{ii}²) (t - s)²`. -/
theorem integral_norm_sub_pow_four_le (hB : IsFilteredBrownian ℱ B K P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 4 ∂P ≤
      (3 * (Fintype.card ι : ℝ) * ∑ i : ι, K i i ^ 2) * ((t : ℝ) - s) ^ 2 := by
  have hP := hB.isProbabilityMeasure
  have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hcoord4 (i : ι) :
      ∫ ω, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 4 ∂P = 3 * (((t : ℝ) - s) * K i i) ^ 2 := by
    have hKii : 0 ≤ K i i := hB.posSemidef.diag_nonneg
    have hlaw := hB.hasLaw_coord_sub hst i
    have hmap := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0
      ((((t : ℝ) - s) * K i i).toNNReal)
    simp only [sub_zero, Real.coe_toNNReal _ (mul_nonneg hts hKii)] at h4
    simpa only [Function.comp_def] using hmap.trans h4
  have hint_coord4 (i : ι) : Integrable (fun ω ↦ ((B t ω).ofLp i - (B s ω).ofLp i) ^ 4) P := by
    have h4 : MemLp (fun ω ↦ (B t ω).ofLp i - (B s ω).ofLp i) 4 P :=
      (hB.memLp_coord t i (by simp)).sub (hB.memLp_coord s i (by simp))
    have h2 : MemLp (fun ω ↦ ((B t ω).ofLp i - (B s ω).ofLp i) ^ 2) 2 P := by
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [pow_two, Pi.mul_def] using h4.mul h4
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using h2.integrable_sq
  have hpt (ω : Ω) : ‖B t ω - B s ω‖ ^ 4 ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 4 := by
    have hnsq : ‖B t ω - B s ω‖ ^ 2 = ∑ i : ι, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    calc ‖B t ω - B s ω‖ ^ 4 = (‖B t ω - B s ω‖ ^ 2) ^ 2 := by ring
      _ = (∑ i : ι, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 2) ^ 2 := by rw [hnsq]
      _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (((B t ω).ofLp i - (B s ω).ofLp i) ^ 2) ^ 2 := by
          simpa [Finset.card_univ] using
            sq_sum_le_card_mul_sum_sq (s := Finset.univ)
              (f := fun i : ι ↦ ((B t ω).ofLp i - (B s ω).ofLp i) ^ 2)
      _ = (Fintype.card ι : ℝ) * ∑ i : ι, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 4 := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_lhs : Integrable (fun ω ↦ ‖B t ω - B s ω‖ ^ 4) P := by
    have hmeas : Measurable (fun ω ↦ ‖B t ω - B s ω‖ ^ 4) :=
      (((hB.adapted.measurable (i := t)).sub (hB.adapted.measurable (i := s))).norm).pow_const 4
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ ↦ hint_coord4 i).const_mul
      (Fintype.card ι : ℝ)) hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt ω
  calc ∫ ω, ‖B t ω - B s ω‖ ^ 4 ∂P
      ≤ ∫ ω, (Fintype.card ι : ℝ) * ∑ i : ι, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 4 ∂P :=
        integral_mono hint_lhs
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint_coord4 i).const_mul _) hpt
    _ = (Fintype.card ι : ℝ) * ∑ i : ι, ∫ ω, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 4 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord4 i]
    _ = (Fintype.card ι : ℝ) * ∑ i : ι, 3 * (((t : ℝ) - s) * K i i) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ hcoord4 i
    _ = (3 * (Fintype.card ι : ℝ) * ∑ i : ι, K i i ^ 2) * ((t : ℝ) - s) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Second-moment identity for increments of a multivariate Brownian motion:
`E[‖B_t - B_s‖²] = tr(K) * (t - s)`. -/
theorem integral_norm_sub_sq (hB : IsFilteredBrownian ℱ B K P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 2 ∂P = K.trace * ((t : ℝ) - s) := by
  have hint (i : ι) : Integrable (fun ω ↦ ((B t ω).ofLp i - (B s ω).ofLp i) ^ 2) P := by
    have h2 : MemLp (fun ω ↦ (B t ω).ofLp i - (B s ω).ofLp i) 2 P :=
      (hB.memLp_coord t i (by simp)).sub (hB.memLp_coord s i (by simp))
    exact h2.integrable_sq
  have hnsq (ω : Ω) : ‖B t ω - B s ω‖ ^ 2 = ∑ i : ι, ((B t ω).ofLp i - (B s ω).ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnsq]
  rw [integral_finsetSum _ fun i _ ↦ hint i, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := hB.integral_coord_sub_mul_coord_sub hst i i
  simpa only [sq, Matrix.diag_apply, mul_comm] using h

/-- **Generator martingale of multivariate Brownian motion**: for a filtered Brownian motion `B`
with everywhere-continuous paths and covariance `K`, and a `C²` function `f` with globally bounded
value, gradient, and Hessian and operator-norm uniformly continuous Hessian, the compensated process
`M_t = f(B_t) - ∫_0^t (brownianGenerator K f)(B_u) du` is a martingale relative to `ℱ`. -/
theorem martingale_sub_integral_brownianGenerator (hB : IsFilteredBrownian ℱ B K P)
    (hcont : ∀ ω, Continuous (B · ω)) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |f x| ≤ C₀) (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂)
    (huc : ∀ ε > 0, ∃ η > 0, ∀ x y, ‖x - y‖ < η →
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ < ε) :
    Martingale (fun t ω ↦ f (B t ω) -
      ∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) ℱ P := by
  have hP := hB.isProbabilityMeasure
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg (f 0)).trans (hC₀ 0)
  have hC₁_nn : 0 ≤ C₁ := (ContinuousLinearMap.opNorm_nonneg _).trans (hC₁ 0)
  have hC₂_nn : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hC₂ 0)
  have hL_cont : Continuous (brownianGenerator K f) := continuous_brownianGenerator hf
  have hL_bound : ∀ x, |brownianGenerator K f x| ≤
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |K i j|) * C₂ := by
    intro x
    simpa [max_eq_left hC₂_nn] using abs_brownianGenerator_le hC₂ x
  set M_L : ℝ := (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |K i j|) * C₂
  have hML_nn : 0 ≤ M_L := by positivity
  -- Measurability of the time integral `ω ↦ ∫_0^t L f (B_u ω) du` w.r.t. `ℱ t` via Riemann sums.
  have hint_adapted (t : ℝ≥0) :
      StronglyMeasurable[ℱ t]
        (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) := by
    let : MeasurableSpace Ω := ℱ t
    let R : ℕ → Ω → ℝ := fun n ω ↦
      ∑ r ∈ Finset.range (n + 1),
        ((t : ℝ) / (n + 1 : ℝ)) *
          brownianGenerator K f (B ((r : ℝ) * ((t : ℝ) / (n + 1 : ℝ))).toNNReal ω)
    have hR_meas (n : ℕ) : Measurable[ℱ t] (R n) := by
      refine Finset.measurable_sum _ fun r hr ↦ measurable_const.mul ?_
      have hr_lt : r < n + 1 := Finset.mem_range.1 hr
      have hu_le : ((r : ℝ) * ((t : ℝ) / (n + 1 : ℝ))).toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]
        have hfrac : (r : ℝ) / (n + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hr_lt.le
        calc (r : ℝ) * ((t : ℝ) / (n + 1 : ℝ)) = ((r : ℝ) / (n + 1 : ℝ)) * (t : ℝ) := by ring
          _ ≤ 1 * (t : ℝ) := mul_le_mul_of_nonneg_right hfrac t.coe_nonneg
          _ = t := one_mul _
      exact hL_cont.measurable.comp ((hB.adapted _).mono (ℱ.mono hu_le) le_rfl)
    have hR_lim (ω : Ω) : Tendsto (fun n ↦ R n ω) atTop
        (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω))) := by
      have hg : Continuous (fun u : ℝ ↦ brownianGenerator K f (B u.toNNReal ω)) :=
        hL_cont.comp ((hcont ω).comp continuous_real_toNNReal)
      simpa only [R, sub_zero, zero_add] using tendsto_riemann_sum_left hg t.coe_nonneg
    exact (measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.2 hR_lim)).stronglyMeasurable
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
    f (B t ω) - ∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)
  have hadapt : StronglyAdapted ℱ M := fun t ↦
    ((hf.continuous.measurable.comp (hB.adapted t)).stronglyMeasurable).sub (hint_adapted t)
  have hM_int (t : ℝ≥0) : Integrable (M t) P := by
    refine Integrable.of_bound ((hadapt t).mono (ℱ.le t)).aestronglyMeasurable
      (C₀ + M_L * (t : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |f (B t ω)| ≤ C₀ := hC₀ (B t ω)
    have h2 : |∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)| ≤
        M_L * (t : ℝ) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ ↦ brownianGenerator K f (B u.toNNReal ω)) (a := (0 : ℝ)) (b := (t : ℝ))
        (C := M_L) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hL_bound _)
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] using hle
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  refine ⟨hadapt, fun {s t} hst ↦ ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int t)
    (fun A _ _ ↦ (hM_int s).integrableOn) (fun A hA _ ↦ ?_) (hadapt s).aestronglyMeasurable
  -- Show `∫ ω in A, M t ω ∂P = ∫ ω in A, M s ω ∂P` by partitioning `[s, t]` into `n + 1` steps.
  have hgoal : ∫ ω in A, (f (B t ω) - f (B s ω)) ∂P =
      ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) ∂P := by
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    have hts_pos : 0 < (t : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst_lt)
    have htr_nn : 0 ≤ K.trace := hB.posSemidef.trace_nonneg
    have hA_m : MeasurableSet A := ℱ.le s A hA
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    have hDf_cont : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
    have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv one_ne_zero
    -- Helper: for any `s ≤ u ≤ v`, first-order term has zero integral over `A` and second-order
    -- term integrates to `(v - u) * ∫_A brownianGenerator K f (B u) ∂P`.
    have hstep_first (u v : ℝ≥0) (hsu : s ≤ u) (huv : u ≤ v) :
        ∫ ω in A, fderiv ℝ f (B u ω) (B v ω - B u ω) ∂P = 0 := by
      have hAu : MeasurableSet[ℱ u] A := ℱ.mono hsu A hA
      have hexp (ω : Ω) : fderiv ℝ f (B u ω) (B v ω - B u ω) =
          ∑ i : ι, fderiv ℝ f (B u ω) (EuclideanSpace.basisFun ι ℝ i) *
            ((B v ω).ofLp i - (B u ω).ofLp i) := by
        have hvec : B v ω - B u ω =
            ∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) • EuclideanSpace.basisFun ι ℝ i := by
          ext j
          simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
        conv_lhs => rw [hvec]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      simp_rw [hexp]
      have hterm_int (i : ι) : Integrable
          (fun ω ↦ fderiv ℝ f (B u ω) (EuclideanSpace.basisFun ι ℝ i) *
            ((B v ω).ofLp i - (B u ω).ofLp i)) P := by
        have hcoeff_m : Measurable
            (fun ω ↦ fderiv ℝ f (B u ω) (EuclideanSpace.basisFun ι ℝ i)) :=
          ((hDf_cont.clm_apply continuous_const).measurable.comp (hB.adapted.measurable (i := u)))
        have hΔ_m : Measurable (fun ω ↦ (B v ω).ofLp i - (B u ω).ofLp i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
            ((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i := u)))
        have hcoeff_b : ∀ ω, ‖fderiv ℝ f (B u ω) (EuclideanSpace.basisFun ι ℝ i)‖ ≤ C₁ := fun ω ↦ by
          have hbi : ‖EuclideanSpace.basisFun ι ℝ i‖ = 1 :=
            (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
          calc ‖fderiv ℝ f (B u ω) (EuclideanSpace.basisFun ι ℝ i)‖
              ≤ ‖fderiv ℝ f (B u ω)‖ * ‖EuclideanSpace.basisFun ι ℝ i‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ f (B u ω)‖ := by rw [hbi, mul_one]
            _ ≤ C₁ := hC₁ _
        have hΔ_int : Integrable (fun ω ↦ |(B v ω).ofLp i - (B u ω).ofLp i|) P :=
          (((hB.memLp_coord v i (by simp)).sub (hB.memLp_coord u i (by simp))).integrable
            one_le_two).abs
        refine Integrable.mono' (hΔ_int.const_mul C₁) (hcoeff_m.mul hΔ_m).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hcoeff_b ω)
          (abs_nonneg _)
      rw [integral_finsetSum _ fun i _ ↦ (hterm_int i).integrableOn]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← integral_indicator hA_m]
      have hind_eq : A.indicator (fun ω ↦ fderiv ℝ f (B u ω) (EuclideanSpace.basisFun ι ℝ i) *
            ((B v ω).ofLp i - (B u ω).ofLp i)) =
          fun ω ↦ A.indicator (fun ω' ↦ fderiv ℝ f (B u ω') (EuclideanSpace.basisFun ι ℝ i)) ω *
            ((B v ω).ofLp i - (B u ω).ofLp i) := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hind_eq]
      have hleft_m : Measurable[ℱ u]
          (A.indicator (fun ω' ↦ fderiv ℝ f (B u ω') (EuclideanSpace.basisFun ι ℝ i))) :=
        ((hDf_cont.clm_apply continuous_const).measurable.comp (hB.adapted u)).indicator hAu
      have hright_m : Measurable[.comap (B v - B u) inferInstance]
          (fun ω ↦ (B v ω).ofLp i - (B u ω).ofLp i) := by
        have hcomp : (fun ω ↦ (B v ω).ofLp i - (B u ω).ofLp i) =
            (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ (B v - B u) := by
          ext ω; simp [Pi.sub_apply]
        rw [hcomp]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (comap_measurable (B v - B u))
      have hindep : IndepFun
          (A.indicator (fun ω' ↦ fderiv ℝ f (B u ω') (EuclideanSpace.basisFun ι ℝ i)))
          (fun ω ↦ (B v ω).ofLp i - (B u ω).ofLp i) P :=
        (IndepFun_iff_Indep _ _ _).2
          (indep_of_indep_of_le_right (indep_of_indep_of_le_left (hB.indep_sub huv).symm
            hleft_m.comap_le) hright_m.comap_le)
      have hmul_eq := hindep.integral_mul_eq_mul_integral
        ((hleft_m.mono (ℱ.le u) le_rfl).aestronglyMeasurable)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
          ((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i :=
            u)))).aestronglyMeasurable)
      rw [show (∫ ω, A.indicator (fun ω' ↦ fderiv ℝ f (B u ω') (EuclideanSpace.basisFun ι ℝ i)) ω *
            ((B v ω).ofLp i - (B u ω).ofLp i) ∂P) =
          ∫ ω, (A.indicator (fun ω' ↦ fderiv ℝ f (B u ω') (EuclideanSpace.basisFun ι ℝ i)) *
            (fun ω' ↦ (B v ω').ofLp i - (B u ω').ofLp i)) ω ∂P from rfl,
        hmul_eq, hB.integral_coord_sub huv i, mul_zero]
    have hstep_second (u v : ℝ≥0) (hsu : s ≤ u) (huv : u ≤ v) :
        ∫ ω in A, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (B u ω) (B v ω - B u ω) (B v ω - B u ω) ∂P =
          ((v : ℝ) - u) * ∫ ω in A, brownianGenerator K f (B u ω) ∂P := by
      have hAu : MeasurableSet[ℱ u] A := ℱ.mono hsu A hA
      have hexp (ω : Ω) : fderiv ℝ (fderiv ℝ f) (B u ω) (B v ω - B u ω) (B v ω - B u ω) =
          ∑ i : ι, ∑ j : ι,
            fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)
              (EuclideanSpace.basisFun ι ℝ j) *
            (((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j)) := by
        have hvec : B v ω - B u ω =
            ∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) • EuclideanSpace.basisFun ι ℝ i := by
          ext j; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
        conv_lhs => arg 1; arg 2; rw [hvec]
        rw [map_sum]
        have hsum_clm (g : ι → EuclideanSpace ℝ ι →L[ℝ] ℝ) (w : EuclideanSpace ℝ ι) :
            (∑ x : ι, g x) w = ∑ x : ι, g x w :=
          map_sum (ContinuousLinearMap.apply ℝ ℝ w) g Finset.univ
        rw [hsum_clm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_apply]
        conv_lhs => arg 2; arg 2; rw [hvec]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hterm_int (i j : ι) : Integrable
          (fun ω ↦ fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)
              (EuclideanSpace.basisFun ι ℝ j) *
            (((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j))) P := by
        have hcoeff_m : Measurable (fun ω ↦ fderiv ℝ (fderiv ℝ f) (B u ω)
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) :=
          (((hD2_cont.clm_apply continuous_const).clm_apply continuous_const).measurable.comp
            (hB.adapted.measurable (i := u)))
        have hΔij_m : Measurable (fun ω ↦
            ((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.mul
            (EuclideanSpace.proj (𝕜 := ℝ) j).measurable).comp
            ((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i := u)))
        have hcoeff_b : ∀ ω, ‖fderiv ℝ (fderiv ℝ f) (B u ω)
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)‖ ≤ C₂ := fun ω ↦ by
          have hbi : ‖EuclideanSpace.basisFun ι ℝ i‖ = 1 :=
            (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
          have hbj : ‖EuclideanSpace.basisFun ι ℝ j‖ = 1 :=
            (EuclideanSpace.basisFun ι ℝ).orthonormal.1 j
          calc ‖fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)
                  (EuclideanSpace.basisFun ι ℝ j)‖
              ≤ ‖fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)‖ *
                  ‖EuclideanSpace.basisFun ι ℝ j‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ f) (B u ω)‖ * ‖EuclideanSpace.basisFun ι ℝ i‖) *
                  ‖EuclideanSpace.basisFun ι ℝ j‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ (fderiv ℝ f) (B u ω)‖ := by rw [hbi, hbj, mul_one, mul_one]
            _ ≤ C₂ := hC₂ _
        have hΔi : MemLp (fun ω ↦ (B v ω).ofLp i - (B u ω).ofLp i) 2 P :=
          (hB.memLp_coord v i (by simp)).sub (hB.memLp_coord u i (by simp))
        have hΔj : MemLp (fun ω ↦ (B v ω).ofLp j - (B u ω).ofLp j) 2 P :=
          (hB.memLp_coord v j (by simp)).sub (hB.memLp_coord u j (by simp))
        refine Integrable.mono' ((hΔi.integrable_mul hΔj).abs.const_mul C₂)
          (hcoeff_m.mul hΔij_m).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hcoeff_b ω)
          (abs_nonneg _)
      have hcoeff_int (i j : ι) : IntegrableOn
          (fun ω ↦ K i j * fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)
            (EuclideanSpace.basisFun ι ℝ j)) A P := by
        have hm : Measurable (fun ω ↦ K i j * fderiv ℝ (fderiv ℝ f) (B u ω)
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) :=
          measurable_const.mul ((((hD2_cont.clm_apply continuous_const).clm_apply
            continuous_const).measurable.comp (hB.adapted.measurable (i := u))))
        refine (Integrable.of_bound hm.aestronglyMeasurable
          (|K i j| * C₂) (Filter.Eventually.of_forall fun ω ↦ ?_)).integrableOn
        have hbi : ‖EuclideanSpace.basisFun ι ℝ i‖ = 1 :=
          (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
        have hbj : ‖EuclideanSpace.basisFun ι ℝ j‖ = 1 :=
          (EuclideanSpace.basisFun ι ℝ).orthonormal.1 j
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)
                (EuclideanSpace.basisFun ι ℝ j)‖
            ≤ ‖fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)‖ *
                ‖EuclideanSpace.basisFun ι ℝ j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) (B u ω)‖ * ‖EuclideanSpace.basisFun ι ℝ i‖) *
                ‖EuclideanSpace.basisFun ι ℝ j‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (fderiv ℝ f) (B u ω)‖ := by rw [hbi, hbj, mul_one, mul_one]
          _ ≤ C₂ := hC₂ _
      rw [integral_const_mul]
      simp_rw [hexp]
      rw [integral_finsetSum _ fun i _ ↦
        (integrable_finsetSum _ fun j _ ↦ hterm_int i j).integrableOn]
      have hrhs : ∫ ω in A, brownianGenerator K f (B u ω) ∂P =
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
            ∫ ω in A, K i j * fderiv ℝ (fderiv ℝ f) (B u ω) (EuclideanSpace.basisFun ι ℝ i)
              (EuclideanSpace.basisFun ι ℝ j) ∂P := by
        unfold brownianGenerator
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hcoeff_int i j]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦
          integral_finsetSum _ fun j _ ↦ hcoeff_int i j
      rw [hrhs, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hterm_int i j).integrableOn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_indicator hA_m]
      have hind_eq : A.indicator (fun ω ↦ fderiv ℝ (fderiv ℝ f) (B u ω)
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) *
            (((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j))) =
          fun ω ↦ A.indicator (fun ω' ↦ fderiv ℝ (fderiv ℝ f) (B u ω')
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) ω *
            (((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j)) := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hind_eq]
      have hleft_m : Measurable[ℱ u] (A.indicator (fun ω' ↦ fderiv ℝ (fderiv ℝ f) (B u ω')
          (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j))) :=
        (((hD2_cont.clm_apply continuous_const).clm_apply continuous_const).measurable.comp
          (hB.adapted u)).indicator hAu
      have hright_m : Measurable[.comap (B v - B u) inferInstance]
          (fun ω ↦ ((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j)) := by
        have hcomp : (fun ω ↦ ((B v ω).ofLp i - (B u ω).ofLp i) *
              ((B v ω).ofLp j - (B u ω).ofLp j)) =
            (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i * x.ofLp j) ∘ (B v - B u) := by
          ext ω; simp [Pi.sub_apply]
        rw [hcomp]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).measurable).comp (comap_measurable (B v - B u)))
      have hindep : IndepFun
          (A.indicator (fun ω' ↦ fderiv ℝ (fderiv ℝ f) (B u ω')
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)))
          (fun ω ↦ ((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j)) P :=
        (IndepFun_iff_Indep _ _ _).2
          (indep_of_indep_of_le_right (indep_of_indep_of_le_left (hB.indep_sub huv).symm
            hleft_m.comap_le) hright_m.comap_le)
      have hmul_eq := hindep.integral_mul_eq_mul_integral
        ((hleft_m.mono (ℱ.le u) le_rfl).aestronglyMeasurable)
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).measurable).comp
            ((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i :=
              u)))).aestronglyMeasurable)
      rw [show (∫ ω, A.indicator (fun ω' ↦ fderiv ℝ (fderiv ℝ f) (B u ω')
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) ω *
            (((B v ω).ofLp i - (B u ω).ofLp i) * ((B v ω).ofLp j - (B u ω).ofLp j)) ∂P) =
          ∫ ω, (A.indicator (fun ω' ↦ fderiv ℝ (fderiv ℝ f) (B u ω')
            (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) *
            fun ω' ↦ ((B v ω').ofLp i - (B u ω').ofLp i) * ((B v ω').ofLp j - (B u ω').ofLp j)) ω ∂P
          from rfl,
        hmul_eq, hB.integral_coord_sub_mul_coord_sub huv i j, integral_indicator hA_m,
        integral_const_mul]
      ring
    -- Now prove `|LHS - RHS| ≤ ε` for every `ε > 0`.
    suffices hzero : |∫ ω in A, (f (B t ω) - f (B s ω)) ∂P -
        ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) ∂P| = 0 by
      exact sub_eq_zero.1 (abs_eq_zero.1 hzero)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    rw [zero_add]
    set δ_err : ℝ := ε / (K.trace * ((t : ℝ) - s) + 1)
    have hδ_err_pos : 0 < δ_err := by positivity
    obtain ⟨C₄, hC₄_nn, hTaylor⟩ := taylor_second_order_bound hf hC₂_nn hC₂ huc hδ_err_pos
    set C_K : ℝ := 3 * (Fintype.card ι : ℝ) * ∑ i : ι, K i i ^ 2
    have hCK_nn : 0 ≤ C_K := by positivity
    -- Riemann sum sequence on `n + 1` equal subintervals of `[s, t]`.
    let step : ℕ → ℝ := fun n ↦ ((t : ℝ) - s) / (n + 1 : ℝ)
    let grid : ℕ → ℕ → ℝ≥0 := fun n r ↦ s + ((r : ℝ) * step n).toNNReal
    let RS : ℕ → Ω → ℝ := fun n ω ↦
      ∑ r ∈ Finset.range (n + 1), step n * brownianGenerator K f (B (grid n r) ω)
    have hgrid_coe (n r : ℕ) : (grid n r : ℝ) = (s : ℝ) + (r : ℝ) * step n := by
      simp only [grid, NNReal.coe_add, Real.coe_toNNReal _ (by positivity : 0 ≤ (r : ℝ) * step n)]
    have hgrid_0 (n : ℕ) : grid n 0 = s := by
      ext; simp [hgrid_coe]
    have hgrid_end (n : ℕ) : grid n (n + 1) = t := by
      ext
      rw [hgrid_coe]
      simp only [step, Nat.cast_add, Nat.cast_one]
      rw [mul_div_cancel₀ _ (by positivity)]
      ring
    have hgrid_mono (n r : ℕ) : grid n r ≤ grid n (r + 1) := by
      rw [← NNReal.coe_le_coe, hgrid_coe, hgrid_coe]
      have hs_pos : 0 ≤ step n := by positivity
      push_cast
      nlinarith
    have hgrid_ge_s (n r : ℕ) : s ≤ grid n r := by
      rw [← NNReal.coe_le_coe, hgrid_coe]
      have hs_pos : 0 ≤ step n := by positivity
      nlinarith
    have hgrid_diff (n r : ℕ) : (grid n (r + 1) : ℝ) - (grid n r : ℝ) = step n := by
      rw [hgrid_coe, hgrid_coe]
      push_cast
      ring
    have hRS_bound (n : ℕ) :
        |∫ ω in A, (f (B t ω) - f (B s ω)) ∂P - ∫ ω in A, RS n ω ∂P| ≤
          (δ_err / 2) * K.trace * ((t : ℝ) - s) +
            C₄ * C_K * ((t : ℝ) - s) ^ 2 / (n + 1 : ℝ) := by
      have htel (ω : Ω) : f (B t ω) - f (B s ω) =
          ∑ r ∈ Finset.range (n + 1), (f (B (grid n (r + 1)) ω) - f (B (grid n r) ω)) := by
        have h := Finset.sum_range_sub (fun r ↦ f (B (grid n r) ω)) (n + 1)
        rw [hgrid_end, hgrid_0] at h
        exact h.symm
      have hint_f (r : ℕ) : IntegrableOn (fun ω ↦ f (B (grid n r) ω)) A P :=
        (Integrable.of_bound
          ((hf.continuous.measurable.comp (hB.adapted.measurable (i :=
            grid n r))).aestronglyMeasurable)
          C₀ (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hC₀ _)).integrableOn
      have hint_RS_term (r : ℕ) : IntegrableOn
          (fun ω ↦ step n * brownianGenerator K f (B (grid n r) ω)) A P := by
        have hm : Measurable (fun ω ↦ step n * brownianGenerator K f (B (grid n r) ω)) :=
          measurable_const.mul (hL_cont.measurable.comp (hB.adapted.measurable (i := grid n r)))
        refine (Integrable.of_bound hm.aestronglyMeasurable
          (step n * M_L) (Filter.Eventually.of_forall fun ω ↦ ?_)).integrableOn
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < step n)]
        exact mul_le_mul_of_nonneg_left (hL_bound _) (by positivity)
      have hdiff_eq :
          ∫ ω in A, (f (B t ω) - f (B s ω)) ∂P - ∫ ω in A, RS n ω ∂P =
          ∑ r ∈ Finset.range (n + 1),
            (∫ ω in A, (f (B (grid n (r + 1)) ω) - f (B (grid n r) ω)) ∂P -
              step n * ∫ ω in A, brownianGenerator K f (B (grid n r) ω) ∂P) := by
        simp_rw [htel]
        have hsub_f (r : ℕ) :
            IntegrableOn (fun ω ↦ f (B (grid n (r + 1)) ω) - f (B (grid n r) ω)) A P :=
          (hint_f (r + 1)).sub (hint_f r)
        rw [integral_finsetSum _ fun r _ ↦ hsub_f r]
        have hRS_int : ∫ ω in A, RS n ω ∂P =
            ∑ r ∈ Finset.range (n + 1),
              step n * ∫ ω in A, brownianGenerator K f (B (grid n r) ω) ∂P := by
          unfold RS
          rw [integral_finsetSum _ fun r _ ↦ hint_RS_term r]
          refine Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
        rw [hRS_int, Finset.sum_sub_distrib]
      rw [hdiff_eq]
      have hterm_le (r : ℕ) :
          |∫ ω in A, (f (B (grid n (r + 1)) ω) - f (B (grid n r) ω)) ∂P -
            step n * ∫ ω in A, brownianGenerator K f (B (grid n r) ω) ∂P| ≤
          (δ_err / 2) * K.trace * step n + C₄ * C_K * (step n) ^ 2 := by
        set u := grid n r
        set v := grid n (r + 1)
        have huv : u ≤ v := hgrid_mono n r
        have hsu : s ≤ u := hgrid_ge_s n r
        have hvu : (v : ℝ) - u = step n := hgrid_diff n r
        let rem : Ω → ℝ := fun ω ↦
          f (B v ω) - f (B u ω) - fderiv ℝ f (B u ω) (B v ω - B u ω) -
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (B u ω) (B v ω - B u ω) (B v ω - B u ω)
        have h1 := hstep_first u v hsu huv
        have h2 := hstep_second u v hsu huv
        rw [hvu] at h2
        have hint_1 : IntegrableOn (fun ω ↦ fderiv ℝ f (B u ω) (B v ω - B u ω)) A P := by
          have hm : Measurable (fun ω ↦ fderiv ℝ f (B u ω) (B v ω - B u ω)) :=
            ((hDf_cont.comp continuous_fst).clm_apply continuous_snd).measurable.comp
              ((hB.adapted.measurable (i := u)).prodMk
                ((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i := u))))
          have hnorm_int : Integrable (fun ω ↦ ‖B v ω - B u ω‖) P := by
            have h2m : Integrable (fun ω ↦ ‖B v ω - B u ω‖ ^ 2) P := by
              have hnsq : (fun ω ↦ ‖B v ω - B u ω‖ ^ 2) =
                  fun ω ↦ ∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) ^ 2 := by
                ext ω; rw [EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
              rw [hnsq]
              exact integrable_finsetSum Finset.univ fun i _ ↦
                ((hB.memLp_coord v i (by simp)).sub (hB.memLp_coord u i (by simp))).integrable_sq
            refine Integrable.mono' (h2m.add (integrable_const 1))
              (((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i :=
                u))).norm).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (‖B v ω - B u ω‖ - 1)]
          refine (Integrable.mono' (hnorm_int.const_mul C₁) hm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)).integrableOn
          calc ‖fderiv ℝ f (B u ω) (B v ω - B u ω)‖
              ≤ ‖fderiv ℝ f (B u ω)‖ * ‖B v ω - B u ω‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ C₁ * ‖B v ω - B u ω‖ := mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _)
        have hint_2 : IntegrableOn
            (fun ω ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (B u ω) (B v ω - B u ω) (B v ω - B u ω))
            A P := by
          have hm : Measurable
              (fun ω ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (B u ω) (B v ω - B u ω) (B v ω -
                B u ω)) :=
            measurable_const.mul
              ((((Continuous.clm_apply (hD2_cont.comp continuous_fst) continuous_snd).clm_apply
                continuous_snd).measurable).comp
                ((hB.adapted.measurable (i := u)).prodMk
                  ((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i := u)))))
          have hnsq_int : Integrable (fun ω ↦ ‖B v ω - B u ω‖ ^ 2) P := by
            have hnsq : (fun ω ↦ ‖B v ω - B u ω‖ ^ 2) =
                fun ω ↦ ∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) ^ 2 := by
              ext ω; rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
            rw [hnsq]
            exact integrable_finsetSum Finset.univ fun i _ ↦
              ((hB.memLp_coord v i (by simp)).sub (hB.memLp_coord u i (by simp))).integrable_sq
          refine (Integrable.mono' (hnsq_int.const_mul ((1 / 2 : ℝ) * C₂)) hm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)).integrableOn
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc ‖fderiv ℝ (fderiv ℝ f) (B u ω) (B v ω - B u ω) (B v ω - B u ω)‖
              ≤ ‖fderiv ℝ (fderiv ℝ f) (B u ω) (B v ω - B u ω)‖ * ‖B v ω - B u ω‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ f) (B u ω)‖ * ‖B v ω - B u ω‖) * ‖B v ω - B u ω‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ C₂ * ‖B v ω - B u ω‖ ^ 2 := by
                have := hC₂ (B u ω); nlinarith [sq_nonneg ‖B v ω - B u ω‖]
        have hrem_int_eq :
            ∫ ω in A, (f (B v ω) - f (B u ω)) ∂P -
              step n * ∫ ω in A, brownianGenerator K f (B u ω) ∂P =
            ∫ ω in A, rem ω ∂P := by
          have hf_sub : IntegrableOn (fun ω ↦ f (B v ω) - f (B u ω)) A P :=
            (hint_f (r + 1)).sub (hint_f r)
          have hf_sub1 : IntegrableOn
              (fun ω ↦ f (B v ω) - f (B u ω) - fderiv ℝ f (B u ω) (B v ω - B u ω)) A P :=
            hf_sub.sub hint_1
          rw [← h2, ← sub_zero (∫ ω in A, (f (B v ω) - f (B u ω)) ∂P), ← h1,
            ← integral_sub hf_sub hint_1, ← integral_sub hf_sub1 hint_2]
        rw [hrem_int_eq]
        have h2i : Integrable (fun ω ↦ ‖B v ω - B u ω‖ ^ 2) P := by
          have hnsq : (fun ω ↦ ‖B v ω - B u ω‖ ^ 2) =
              fun ω ↦ ∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) ^ 2 := by
            ext ω; rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
          rw [hnsq]
          exact integrable_finsetSum Finset.univ fun i _ ↦
            ((hB.memLp_coord v i (by simp)).sub (hB.memLp_coord u i (by simp))).integrable_sq
        have h4i : Integrable (fun ω ↦ ‖B v ω - B u ω‖ ^ 4) P := by
          have hcoord4 (i : ι) : Integrable (fun ω ↦ ((B v ω).ofLp i - (B u ω).ofLp i) ^ 4) P := by
            have h4 : MemLp (fun ω ↦ (B v ω).ofLp i - (B u ω).ofLp i) 4 P :=
              (hB.memLp_coord v i (by simp)).sub (hB.memLp_coord u i (by simp))
            have h2m : MemLp (fun ω ↦ ((B v ω).ofLp i - (B u ω).ofLp i) ^ 2) 2 P := by
              let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
              simpa only [pow_two, Pi.mul_def] using h4.mul h4
            simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
              h2m.integrable_sq
          have hmeas : Measurable (fun ω ↦ ‖B v ω - B u ω‖ ^ 4) :=
            (((hB.adapted.measurable (i := v)).sub (hB.adapted.measurable (i :=
              u))).norm).pow_const 4
          refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord4 i).const_mul
            (Fintype.card ι : ℝ)) hmeas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hnsq : ‖B v ω - B u ω‖ ^ 2 = ∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
          calc ‖B v ω - B u ω‖ ^ 4 = (‖B v ω - B u ω‖ ^ 2) ^ 2 := by ring
            _ = (∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) ^ 2) ^ 2 := by rw [hnsq]
            _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (((B v ω).ofLp i - (B u ω).ofLp i) ^ 2) ^ 2 := by
                simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
                  (f := fun i : ι ↦ ((B v ω).ofLp i - (B u ω).ofLp i) ^ 2)
            _ = (Fintype.card ι : ℝ) * ∑ i : ι, ((B v ω).ofLp i - (B u ω).ofLp i) ^ 4 := by
                congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hdom_int : Integrable
            (fun ω ↦ (δ_err / 2) * ‖B v ω - B u ω‖ ^ 2 + C₄ * ‖B v ω - B u ω‖ ^ 4) P :=
          (h2i.const_mul _).add (h4i.const_mul _)
        have hrem_pt (ω : Ω) : |rem ω| ≤
            (δ_err / 2) * ‖B v ω - B u ω‖ ^ 2 + C₄ * ‖B v ω - B u ω‖ ^ 4 := by
          have h := hTaylor (B u ω) (B v ω - B u ω)
          simpa only [add_sub_cancel, rem] using h
        have hrem_int : IntegrableOn rem A P :=
          ((hint_f (r + 1)).sub (hint_f r)).sub hint_1 |>.sub hint_2
        calc |∫ ω in A, rem ω ∂P|
            ≤ ∫ ω in A, |rem ω| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ ω in A, ((δ_err / 2) * ‖B v ω - B u ω‖ ^ 2 + C₄ * ‖B v ω - B u ω‖ ^ 4) ∂P :=
              integral_mono hrem_int.abs hdom_int.integrableOn hrem_pt
          _ ≤ ∫ ω, ((δ_err / 2) * ‖B v ω - B u ω‖ ^ 2 + C₄ * ‖B v ω - B u ω‖ ^ 4) ∂P :=
              setIntegral_le_integral hdom_int
                (Filter.Eventually.of_forall fun ω ↦ by positivity)
          _ = (δ_err / 2) * ∫ ω, ‖B v ω - B u ω‖ ^ 2 ∂P +
                C₄ * ∫ ω, ‖B v ω - B u ω‖ ^ 4 ∂P := by
              rw [integral_add (h2i.const_mul _) (h4i.const_mul _), integral_const_mul,
                integral_const_mul]
          _ ≤ (δ_err / 2) * (K.trace * ((v : ℝ) - u)) + C₄ * (C_K * ((v : ℝ) - u) ^ 2) := by
              rw [hB.integral_norm_sub_sq huv]
              gcongr
              exact hB.integral_norm_sub_pow_four_le huv
          _ = (δ_err / 2) * K.trace * step n + C₄ * C_K * (step n) ^ 2 := by
              rw [hvu]; ring
      calc |∑ r ∈ Finset.range (n + 1),
              (∫ ω in A, (f (B (grid n (r + 1)) ω) - f (B (grid n r) ω)) ∂P -
                step n * ∫ ω in A, brownianGenerator K f (B (grid n r) ω) ∂P)|
          ≤ ∑ r ∈ Finset.range (n + 1),
              |∫ ω in A, (f (B (grid n (r + 1)) ω) - f (B (grid n r) ω)) ∂P -
                step n * ∫ ω in A, brownianGenerator K f (B (grid n r) ω) ∂P| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (n + 1),
              ((δ_err / 2) * K.trace * step n + C₄ * C_K * (step n) ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ hterm_le r
        _ = ((n + 1 : ℕ) : ℝ) * ((δ_err / 2) * K.trace * step n + C₄ * C_K * (step n) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (δ_err / 2) * K.trace * ((t : ℝ) - s) +
              C₄ * C_K * ((t : ℝ) - s) ^ 2 / (n + 1 : ℝ) := by
            simp only [step, Nat.cast_add, Nat.cast_one]
            field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    -- Pass to the limit `n → ∞` using DCT for `RS n` on `P.restrict A`.
    have hRS_tendsto : Tendsto (fun n ↦ ∫ ω in A, RS n ω ∂P) atTop
        (𝓝 (∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_L * ((t : ℝ) - s)) ?_
        (integrable_const _) ?_ ?_
      · intro n
        exact (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
          (hL_cont.measurable.comp (hB.adapted.measurable (i := grid n r)))).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs]
        calc |RS n ω|
            ≤ ∑ r ∈ Finset.range (n + 1), |step n * brownianGenerator K f (B (grid n r) ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.range (n + 1), step n * M_L := Finset.sum_le_sum fun r _ ↦ by
              rw [abs_mul, abs_of_pos (by positivity : 0 < step n)]
              exact mul_le_mul_of_nonneg_left (hL_bound _) (by positivity)
          _ = M_L * ((t : ℝ) - s) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              simp only [step, Nat.cast_add, Nat.cast_one]
              field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      · refine Filter.Eventually.of_forall fun ω ↦ ?_
        have hg : Continuous (fun u : ℝ ↦ brownianGenerator K f (B u.toNNReal ω)) :=
          hL_cont.comp ((hcont ω).comp continuous_real_toNNReal)
        have hlim := tendsto_riemann_sum_left hg (NNReal.coe_le_coe.2 hst)
        refine hlim.congr fun n ↦ ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 2
        have hgr : ((s : ℝ) + (r : ℝ) * step n).toNNReal = grid n r := by
          ext
          rw [Real.coe_toNNReal _ (by positivity), hgrid_coe]
        rw [hgr]
    have hlim_lhs : Tendsto
        (fun n ↦ |∫ ω in A, (f (B t ω) - f (B s ω)) ∂P - ∫ ω in A, RS n ω ∂P|) atTop
        (𝓝 |∫ ω in A, (f (B t ω) - f (B s ω)) ∂P -
          ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) ∂P|) :=
      (tendsto_const_nhds.sub hRS_tendsto).abs
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ (δ_err / 2) * K.trace * ((t : ℝ) - s) +
          C₄ * C_K * ((t : ℝ) - s) ^ 2 / (n + 1 : ℝ)) atTop
        (𝓝 ((δ_err / 2) * K.trace * ((t : ℝ) - s))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ ↦ C₄ * C_K * ((t : ℝ) - s) ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero, one_mul] using
          h0.const_mul (C₄ * C_K * ((t : ℝ) - s) ^ 2)
      simpa only [add_zero] using tendsto_const_nhds.add h1
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hRS_bound)
    refine hle.trans ?_
    have hfrac : K.trace * ((t : ℝ) - s) / (K.trace * ((t : ℝ) - s) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc (δ_err / 2) * K.trace * ((t : ℝ) - s)
        = (ε / 2) * (K.trace * ((t : ℝ) - s) / (K.trace * ((t : ℝ) - s) + 1)) := by
          simp only [δ_err]; ring
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ ε := by linarith
  have hint_ft : IntegrableOn (fun ω ↦ f (B t ω)) A P :=
    (Integrable.of_bound ((hf.continuous.measurable.comp
      (hB.adapted.measurable (i := t))).aestronglyMeasurable) C₀
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC₀ _)).integrableOn
  have hint_fs : IntegrableOn (fun ω ↦ f (B s ω)) A P :=
    (Integrable.of_bound ((hf.continuous.measurable.comp
      (hB.adapted.measurable (i := s))).aestronglyMeasurable) C₀
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC₀ _)).integrableOn
  have hint_it : IntegrableOn
      (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) A P :=
    (Integrable.of_bound ((hint_adapted t).mono (ℱ.le t)).aestronglyMeasurable (M_L * (t : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u : ℝ ↦ brownianGenerator K f (B u.toNNReal ω)) (a := (0 : ℝ)) (b := (t : ℝ))
          (C := M_L) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hL_bound _)
        simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg,
          mul_comm] using hle)).integrableOn
  have hint_is : IntegrableOn
      (fun ω ↦ ∫ u in (0 : ℝ)..(s : ℝ), brownianGenerator K f (B u.toNNReal ω)) A P :=
    (Integrable.of_bound ((hint_adapted s).mono (ℱ.le s)).aestronglyMeasurable (M_L * (s : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u : ℝ ↦ brownianGenerator K f (B u.toNNReal ω)) (a := (0 : ℝ)) (b := (s : ℝ))
          (C := M_L) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hL_bound _)
        simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg s.coe_nonneg,
          mul_comm] using hle)).integrableOn
  have hsplit_int (ω : Ω) :
      (∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..(s : ℝ), brownianGenerator K f (B u.toNNReal ω)) =
      ∫ u in (s : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω) := by
    have hg : Continuous (fun u : ℝ ↦ brownianGenerator K f (B u.toNNReal ω)) :=
      hL_cont.comp ((hcont ω).comp continuous_real_toNNReal)
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (0 : ℝ) (s : ℝ))
      (hg.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ))]
  rw [integral_sub hint_fs hint_is, integral_sub hint_ft hint_it]
  rw [integral_sub hint_ft hint_fs] at hgoal
  have hdiff_int :
      (∫ ω in A, (∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) ∂P) -
        (∫ ω in A, (∫ u in (0 : ℝ)..(s : ℝ), brownianGenerator K f (B u.toNNReal ω)) ∂P) =
      ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)) ∂P := by
    rw [← integral_sub hint_it hint_is]
    exact setIntegral_congr_fun (ℱ.le s A hA) fun ω _ ↦ hsplit_int ω
  linarith [hgoal, hdiff_int]

/-- **Dynkin's formula for bounded `C²` functions with uniformly continuous Hessian**:
for a filtered `ι`-dimensional Brownian motion `B` with everywhere-continuous paths and covariance
`K`, and any bounded stopping time `τ ≤ T`,
`E[f(B_τ)] = f(0) + E[∫_0^τ (brownianGenerator K f)(B_u) du]`. -/
theorem dynkin_formula_of_bounded_hessian (hB : IsFilteredBrownian ℱ B K P)
    (hcont : ∀ ω, Continuous (B · ω)) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |f x| ≤ C₀) (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂)
    (huc : ∀ ε > 0, ∃ η > 0, ∀ x y, ‖x - y‖ < η →
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ < ε)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    ∫ ω, f (stoppedValue B τ ω) ∂P =
      f 0 + ∫ ω, (∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
        brownianGenerator K f (B u.toNNReal ω)) ∂P := by
  have hP := hB.isProbabilityMeasure
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg (f 0)).trans (hC₀ 0)
  have hC₂_nn : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hC₂ 0)
  have hL_cont : Continuous (brownianGenerator K f) := continuous_brownianGenerator hf
  set M_L : ℝ := (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |K i j|) * C₂
  have hL_bound : ∀ x, |brownianGenerator K f x| ≤ M_L := fun x ↦ by
    simpa [M_L, max_eq_left hC₂_nn] using abs_brownianGenerator_le hC₂ x
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
    f (B t ω) - ∫ u in (0 : ℝ)..(t : ℝ), brownianGenerator K f (B u.toNNReal ω)
  have hM : Martingale M ℱ P :=
    hB.martingale_sub_integral_brownianGenerator hcont hf hC₀ hC₁ hC₂ huc
  have hMcont : ∀ ω, Continuous (M · ω) := by
    intro ω
    have hg : Continuous (fun u : ℝ ↦ brownianGenerator K f (B u.toNNReal ω)) :=
      hL_cont.comp ((hcont ω).comp continuous_real_toNNReal)
    have hint_c : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r,
        brownianGenerator K f (B u.toNNReal ω)) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
    exact (hf.continuous.comp (hcont ω)).sub (hint_c.comp NNReal.continuous_coe)
  have hMprog : IsStronglyProgressive ℱ M :=
    hM.stronglyAdapted.isStronglyProgressive_of_continuous hMcont
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ M t ω) :=
    Filter.Eventually.of_forall fun ω t ↦ (hMcont ω).continuousAt.continuousWithinAt
  have hstop := hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    hMprog hMrc hτ hb
  have hint_M : Integrable (stoppedValue M τ) P := by
    rw [integrable_congr hstop]
    exact integrable_condExp
  have hBprog : IsStronglyProgressive ℱ B :=
    hB.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hcont
  have hBstop_meas : Measurable (stoppedValue B τ) :=
    (measurable_stoppedValue hBprog hτ).mono hτ.measurableSpace_le le_rfl
  have hint_fB : Integrable (fun ω ↦ f (stoppedValue B τ ω)) P :=
    Integrable.of_bound (hf.continuous.measurable.comp hBstop_meas).aestronglyMeasurable C₀
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC₀ _)
  have hM_eq : stoppedValue M τ = fun ω ↦
      f (stoppedValue B τ ω) -
        ∫ u in (0 : ℝ)..((τ ω).untopA : ℝ), brownianGenerator K f (B u.toNNReal ω) := by
    ext ω
    simp only [M, stoppedValue]
  have hint_int : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
      brownianGenerator K f (B u.toNNReal ω)) P := by
    have hsub := hint_fB.sub hint_M
    refine hsub.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.sub_apply, hM_eq]
    ring
  have hMT0 : ∫ ω, M T ω ∂P = ∫ ω, M 0 ω ∂P := by
    have h := hM.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simpa only [setIntegral_univ, bot_eq_zero] using h.symm
  have hM0_eq : ∫ ω, M 0 ω ∂P = f 0 := by
    have hM0 : M 0 =ᵐ[P] fun _ ↦ f 0 := by
      filter_upwards [hB.ae_zero] with ω hω
      simp [M, hω]
    rw [integral_congr_ae hM0, integral_const]
    simp
  have hEq : ∫ ω, stoppedValue M τ ω ∂P = f 0 := by
    rw [integral_congr_ae hstop, integral_condExp hτ.measurableSpace_le, hMT0, hM0_eq]
  rw [hM_eq, integral_sub hint_fB hint_int] at hEq
  linarith

omit [DecidableEq ι] in
/-- Boundedness on a seminormed space for a continuous function vanishing outside a closed ball. -/
private lemma exists_bound_of_vanish_outside_ball {F : Type*} [SeminormedAddCommGroup F]
    {h : EuclideanSpace ℝ ι → F} (hc : Continuous h) {R : ℝ} (hzero : ∀ x, R < ‖x‖ → ‖h x‖ = 0) :
    ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have hx' : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    exact (hC x hx').trans (le_max_left C 0)
  · push Not at hx
    rw [hzero x hx]
    exact le_max_right C 0

omit [DecidableEq ι] in
/-- Uniform continuity for a continuous function vanishing outside a closed ball. -/
private lemma uniformContinuous_of_vanish_outside_ball {F : Type*} [SeminormedAddCommGroup F]
    {h : EuclideanSpace ℝ ι → F} (hc : Continuous h) {R : ℝ} (hzero : ∀ x, R < ‖x‖ → ‖h x‖ = 0) :
    ∀ ε > 0, ∃ η > 0, ∀ x y, ‖x - y‖ < η → ‖h x - h y‖ < ε := by
  intro ε hε
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ ι) (R + 1)) :=
    isCompact_closedBall _ _
  have huc_ball := hcomp.uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_ball
  obtain ⟨δ, hδ_pos, hδ⟩ := huc_ball ε hε
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxy_δ : dist x y < δ := by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy_1 : ‖x - y‖ < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  by_cases hx : ‖x‖ ≤ R + 1
  · by_cases hy : ‖y‖ ≤ R + 1
    · have hx' : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx
      have hy' : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hy
      have hlt := hδ x hx' y hy' hxy_δ
      rwa [dist_eq_norm] at hlt
    · push Not at hy
      have hx2 : R < ‖x‖ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      exact (norm_sub_le _ _).trans_lt (by
        rw [hzero x hx2, hzero y (by linarith), add_zero]; exact hε)
  · push Not at hx
    have hy2 : R < ‖y‖ := by
      have := norm_sub_norm_le x y
      linarith
    exact (norm_sub_le _ _).trans_lt (by
      rw [hzero x (by linarith), hzero y hy2, add_zero]; exact hε)

omit [DecidableEq ι] in
/-- Smooth compactly supported localization of a `C²` function `f` via a given `ContDiffBump`. -/
private lemma bump_localization_props (χ : ContDiffBump (0 : EuclideanSpace ℝ ι))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C₀ C₁ C₂ : ℝ,
      ContDiff ℝ 2 (fun x ↦ χ x * f x) ∧
      (∀ x, |χ x * f x| ≤ C₀) ∧
      (∀ x, ‖fderiv ℝ (fun y ↦ χ y * f y) x‖ ≤ C₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y ↦ χ y * f y)) x‖ ≤ C₂) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x y, ‖x - y‖ < η →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ χ z * f z)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ χ z * f z)) y‖ < ε) := by
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ χ x * f x
  have hg_cd : ContDiff ℝ 2 g := χ.contDiff.mul hf
  have hg_cont : Continuous g := hg_cd.continuous
  have hDg_cont : Continuous (fderiv ℝ g) :=
    (hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero
  have hD2g_cont : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  have hg_zero_nhds : ∀ x, χ.rOut < ‖x‖ → g =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    intro x hx
    have hopen : IsOpen {y : EuclideanSpace ℝ ι | χ.rOut < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hd : χ.rOut ≤ dist y 0 := by rw [dist_zero_right]; exact hy.le
    change χ y * f y = 0
    rw [χ.zero_of_le_dist hd, zero_mul]
  have hg_zero : ∀ x, χ.rOut < ‖x‖ → ‖g x‖ = 0 := fun x hx ↦ by
    rw [(hg_zero_nhds x hx).self_of_nhds, norm_zero]
  have hDg_zero : ∀ x, χ.rOut < ‖x‖ → ‖fderiv ℝ g x‖ = 0 := fun x hx ↦ by
    rw [(hg_zero_nhds x hx).fderiv_eq, fderiv_const_apply, norm_zero]
  have hD2g_zero : ∀ x, χ.rOut < ‖x‖ → ‖fderiv ℝ (fderiv ℝ g) x‖ = 0 := fun x hx ↦ by
    have h1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) :=
      (hg_zero_nhds x hx).fderiv
    have hzero_fderiv : fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext y v; simp
    rw [h1.fderiv_eq, hzero_fderiv, fderiv_const_apply, ContinuousLinearMap.opNorm_zero]
  obtain ⟨C₀, hC₀⟩ := exists_bound_of_vanish_outside_ball (F := ℝ) hg_cont hg_zero
  obtain ⟨C₁, hC₁⟩ :=
    exists_bound_of_vanish_outside_ball (F := EuclideanSpace ℝ ι →L[ℝ] ℝ) hDg_cont hDg_zero
  obtain ⟨C₂, hC₂⟩ := exists_bound_of_vanish_outside_ball
    (F := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) hD2g_cont hD2g_zero
  have huc := uniformContinuous_of_vanish_outside_ball
    (F := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) hD2g_cont hD2g_zero
  exact ⟨C₀, C₁, C₂, hg_cd, fun x ↦ by simpa only [Real.norm_eq_abs] using hC₀ x, hC₁, hC₂, huc⟩

/-- **Dynkin's formula for arbitrary `C²` functions on a bounded stopped trajectory**:
if `f : EuclideanSpace ℝ ι → ℝ` is `C²` and the stopped trajectory `B_s` remains inside
`Metric.closedBall 0 R` for every `0 ≤ s ≤ τ ω` (e.g. up to the exit time from a bounded box),
then `E[f(B_τ)] = f(0) + E[∫_0^τ (brownianGenerator K f)(B_u) du]`. -/
theorem dynkin_formula_of_contDiff_of_stopped_bounded (hB : IsFilteredBrownian ℱ B K P)
    (hcont : ∀ ω, Continuous (B · ω)) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T)
    {R : ℝ} (hbound : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → ‖B s ω‖ ≤ R) :
    ∫ ω, f (stoppedValue B τ ω) ∂P =
      f 0 + ∫ ω, (∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
        brownianGenerator K f (B u.toNNReal ω)) ∂P := by
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  let χ : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
    { rIn := R' + 1
      rOut := R' + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  obtain ⟨C₀, C₁, C₂, hg_cd, hC₀, hC₁, hC₂, huc⟩ := bump_localization_props χ hf
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ χ x * f x
  have hgf_nhds (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ R) : g =ᶠ[𝓝 x] f := by
    have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) χ.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      have hRR' : R ≤ R' := le_max_left R 0
      change ‖x‖ < R' + 1
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hmem] with y hy
    simp [g, hy]
  have hg0 : g 0 = f 0 := by
    have hmem : (0 : EuclideanSpace ℝ ι) ∈ Metric.closedBall 0 χ.rIn := by
      rw [Metric.mem_closedBall, dist_self]
      exact χ.rIn_pos.le
    simp [g, χ.one_of_mem_closedBall hmem]
  have hdyn := hB.dynkin_formula_of_bounded_hessian hcont hg_cd hC₀ hC₁ hC₂ huc hτ hb
  have hfg_stop (ω : Ω) : g (stoppedValue B τ ω) = f (stoppedValue B τ ω) := by
    have hle : ((τ ω).untopA : WithTop ℝ≥0) ≤ τ ω := by
      cases h : τ ω with
      | top => exact absurd (h ▸ hb ω) (not_le.2 (WithTop.coe_lt_top T))
      | coe r => exact le_rfl
    exact (hgf_nhds (stoppedValue B τ ω) (hbound ω (τ ω).untopA hle)).self_of_nhds
  have hfg_gen (ω : Ω) :
      ∫ u in (0 : ℝ)..((τ ω).untopA : ℝ), brownianGenerator K g (B u.toNNReal ω) =
      ∫ u in (0 : ℝ)..((τ ω).untopA : ℝ), brownianGenerator K f (B u.toNNReal ω) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hu
    have hu_le : (u.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
      cases h : τ ω with
      | top => exact absurd (h ▸ hb ω) (not_le.2 (WithTop.coe_lt_top T))
      | coe r =>
        rw [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
        have hu' : u ≤ (r : ℝ) := by
          have := hu.2
          rw [h] at this
          exact this
        exact hu'
    exact brownianGenerator_congr_of_eventuallyEq (hgf_nhds _ (hbound ω u.toNNReal hu_le))
  have hdyn' : ∫ ω, g (stoppedValue B τ ω) ∂P =
      g 0 + ∫ ω, (∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
        brownianGenerator K g (B u.toNNReal ω)) ∂P := hdyn
  simp_rw [hfg_stop, hg0, hfg_gen] at hdyn'
  exact hdyn'

end IsFilteredBrownian

end PaperLib.Probability
