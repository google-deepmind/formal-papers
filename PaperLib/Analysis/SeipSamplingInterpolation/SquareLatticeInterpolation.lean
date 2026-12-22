module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeSigma

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Calculus.DSlope

/-!
# Sharp Subcritical Square-Lattice Interpolation in Bargmann–Fock Space

This module closes the subcritical square-lattice interpolation gap in
`Complex.BargmannFockSpace α` (`α > 0`) for all scaled Gaussian lattices
`Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` with `Real.pi / α < ‖a‖ ^ 2` (equivalently
`Real.sqrt (Real.pi / α) < ‖a‖`), bridging the Ramanathan–Steger necessity threshold and the
quantitative Schur criterion (`18 ≤ α * ‖a‖ ^ 2`).

1. **Lattice derivative periodicity**: proves `Complex.deriv_squareLatticeSigma_lattice_ne_zero`
   and `Complex.norm_deriv_squareLatticeSigma_lattice` from the public `SquareLatticeSigma` API.
2. **Weighted Weierstrass–Lagrange basis (`α = 1`, real `a > √π`)**: builds localized entire
   Lagrange functions via `dslope (squareLatticeSigma a) γ` with Gaussian decay `-ε * ‖z - γ‖²`
   (`ε = (1 - π / a²) / 2 > 0`), obtaining uniform `L²(μ₁)` control on finite sums via
   Cauchy–Schwarz, Tonelli, and `isBesselFamily_fockNormKernel_tfae`, then extending to all
   `ℓ²` sequences by completeness of `BargmannFockSpace 1`.
3. **Full complex & weight-generalization**: transfers to arbitrary `α > 0` and `a : ℂ` with
   `π / α < ‖a‖ ^ 2` via `isInterpolatingSet_bargmannFock_image_mul_left_iff`, deduces the Riesz
   sequence characterization, and constructs uniformly discrete interpolating sets of every
   subcritical uniform Beurling density `d ∈ (0, α / π)`.

## Main declarations

- `Complex.norm_deriv_squareLatticeSigma_lattice`,
  `Complex.deriv_squareLatticeSigma_lattice_ne_zero`: Gaussian-weighted derivative periodicity and
  nonvanishing of `squareLatticeSigma a` at lattice points `squareLatticePoint a p`.
- `Complex.exists_isInterpolatingSet_bargmannFock_span_int_I_mul`,
  `Complex.exists_isInterpolatingSet_bargmannFock_span_int_I_mul_of_sqrt_div_lt`,
  `Complex.infinite_and_exists_isInterpolatingSet_bargmannFock_span_int_I_mul_of_sqrt_div_lt`,
  `Complex.exists_isRieszSequence_fockNormKernel_span_int_I_mul`: sharp subcritical square-lattice
  interpolation and Riesz-sequence sufficiency whenever `Real.pi / α < ‖a‖ ^ 2`.
- `Complex.exists_uniformlyDiscrete_isInterpolatingSet_bargmannFock_of_lt_density`: existence of
  infinite uniformly discrete interpolating sets in `BargmannFockSpace α` of every uniform
  Beurling density `d ∈ (0, α / Real.pi)`.

## References

* Karlheinz Gröchenig, Joaquim Ortega-Cerdà, *Marcinkiewicz-Zygmund Inequalities for Polynomials
  in Fock Space*, arXiv:2109.11825 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate lp

namespace Complex

/-! ### 1. Lattice Derivative Nonvanishing and Gaussian Periodicity -/

section SigmaDerivative

/-- Every lattice zero `squareLatticePoint a p` of `squareLatticeSigma a` (`a > 0`) is simple, so
its complex derivative does not vanish there. -/
theorem deriv_squareLatticeSigma_lattice_ne_zero {a : ℝ} (ha : 0 < a) (p : ℤ × ℤ) :
    deriv (squareLatticeSigma a) (squareLatticePoint a p) ≠ 0 := by
  set γ : ℂ := squareLatticePoint a p
  have han : AnalyticAt ℂ (squareLatticeSigma a) γ :=
    ((differentiable_squareLatticeSigma a).differentiableOn.analyticOnNhd isOpen_univ)
      γ (mem_univ _)
  have hord : analyticOrderAt (squareLatticeSigma a) γ = (1 : ℕ) :=
    (analyticOrderAt_squareLatticeSigma_lattice ha p).trans Nat.cast_one.symm
  obtain ⟨g, hgan, hg0, hfg⟩ := han.analyticOrderAt_eq_natCast.mp hord
  have hd : HasDerivAt (fun z : ℂ ↦ (z - γ) ^ 1 • g z) (g γ) γ := by
    simpa using ((hasDerivAt_id γ).sub_const γ).fun_mul hgan.differentiableAt.hasDerivAt
  rwa [(hd.congr_of_eventuallyEq hfg).deriv]

/-- Exact lattice periodicity of the Gaussian-weighted derivative modulus of
`Complex.squareLatticeSigma a` (`a > 0`). -/
theorem norm_deriv_squareLatticeSigma_lattice {a : ℝ} (ha : 0 < a) (p : ℤ × ℤ) :
    ‖deriv (squareLatticeSigma a) (squareLatticePoint a p)‖ *
        Real.exp (-(π / (2 * a ^ 2)) * ‖squareLatticePoint a p‖ ^ 2) =
      ‖deriv (squareLatticeSigma a) 0‖ := by
  have hlim : ∀ w : ℂ, Tendsto (fun t : ℂ ↦
      ‖(squareLatticeSigma a (w + t) - squareLatticeSigma a w) / t‖ *
        Real.exp (-(π / (2 * a ^ 2)) * ‖w + t‖ ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖deriv (squareLatticeSigma a) w‖ * Real.exp (-(π / (2 * a ^ 2)) * ‖w‖ ^ 2))) :=
    fun w ↦ by
      have hd : HasDerivAt (fun t ↦ squareLatticeSigma a (w + t))
          (deriv (squareLatticeSigma a) w) 0 := by
        simpa [Function.comp_def, add_zero] using
          (differentiable_squareLatticeSigma a (w + 0)).hasDerivAt.comp 0
            ((hasDerivAt_id (0 : ℂ)).const_add w)
      have hc : ContinuousAt
          (fun t : ℂ ↦ Real.exp (-(π / (2 * a ^ 2)) * ‖w + t‖ ^ 2)) 0 := by fun_prop
      exact ((hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ by simp [slope_def_field]).norm.mul
        (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h0z : squareLatticeSigma a 0 = 0 :=
    (squareLatticeSigma_eq_zero_iff ha 0).mpr ⟨(0, 0), by simp⟩
  have hpz : squareLatticeSigma a (squareLatticePoint a p) = 0 :=
    (squareLatticeSigma_eq_zero_iff ha _).mpr ⟨p, rfl⟩
  simpa using tendsto_nhds_unique ((hlim (squareLatticePoint a p)).congr fun t ↦ by
    rw [hpz, h0z, sub_zero, sub_zero, zero_add, norm_div, norm_div, div_mul_eq_mul_div,
      div_mul_eq_mul_div, add_comm (squareLatticePoint a p) t,
      norm_squareLatticeSigma_mul_exp_add_lattice ha t p]) (hlim 0)

end SigmaDerivative

/-! ### 2. Weighted Weierstrass–Lagrange Basis and Interpolation for `α = 1`, `a > √π` -/

section LagrangeInterpolation

private def lagrangeKernel (a ε : ℝ) (p : ℤ × ℤ) (z : ℂ) : ℂ :=
  let γ := squareLatticePoint a p
  (dslope (squareLatticeSigma a) γ z / deriv (squareLatticeSigma a) γ) *
    Complex.exp (((2 * ε : ℝ) : ℂ) * starRingEnd ℂ γ * (z - γ) +
      (((1 / 2 : ℝ) * ‖γ‖ ^ 2 : ℝ) : ℂ))

private lemma differentiable_lagrangeKernel (a ε : ℝ) (p : ℤ × ℤ) :
    Differentiable ℂ (lagrangeKernel a ε p) := by
  have han : AnalyticOnNhd ℂ (squareLatticeSigma a) univ :=
    (differentiable_squareLatticeSigma a).differentiableOn.analyticOnNhd isOpen_univ
  have hdslope : Differentiable ℂ (dslope (squareLatticeSigma a) (squareLatticePoint a p)) :=
    differentiableOn_univ.mp (han.dslope (squareLatticePoint a p)).differentiableOn
  change Differentiable ℂ (fun z : ℂ ↦
    (dslope (squareLatticeSigma a) (squareLatticePoint a p) z /
      deriv (squareLatticeSigma a) (squareLatticePoint a p)) *
      Complex.exp (((2 * ε : ℝ) : ℂ) * starRingEnd ℂ (squareLatticePoint a p) *
        (z - squareLatticePoint a p) +
        (((1 / 2 : ℝ) * ‖squareLatticePoint a p‖ ^ 2 : ℝ) : ℂ)))
  fun_prop

private lemma lagrangeKernel_self {a : ℝ} (ha : 0 < a) (ε : ℝ) (p : ℤ × ℤ) :
    lagrangeKernel a ε p (squareLatticePoint a p) =
      Complex.exp ((((1 / 2 : ℝ) * ‖squareLatticePoint a p‖ ^ 2 : ℝ) : ℂ)) := by
  dsimp only [lagrangeKernel]
  rw [dslope_same, div_self (deriv_squareLatticeSigma_lattice_ne_zero ha p), one_mul, sub_self,
    mul_zero, zero_add]

private lemma lagrangeKernel_of_ne {a : ℝ} (ha : 0 < a) (ε : ℝ) {p q : ℤ × ℤ} (hpq : q ≠ p) :
    lagrangeKernel a ε p (squareLatticePoint a q) = 0 := by
  have hne : squareLatticePoint a q ≠ squareLatticePoint a p :=
    fun h ↦ hpq (squareLatticePoint_injective ha h)
  have hzq : squareLatticeSigma a (squareLatticePoint a q) = 0 :=
    (squareLatticeSigma_eq_zero_iff ha _).mpr ⟨q, rfl⟩
  have hzp : squareLatticeSigma a (squareLatticePoint a p) = 0 :=
    (squareLatticeSigma_eq_zero_iff ha _).mpr ⟨p, rfl⟩
  dsimp only [lagrangeKernel]
  rw [dslope_of_ne _ hne, slope_def_field, hzq, hzp, sub_zero, zero_div, zero_div, zero_mul]

private lemma norm_dslope_squareLatticeSigma_le {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 < c₂)
    (hc₂_bound : ∀ z : ℂ, ‖squareLatticeSigma a z‖ ≤
      c₂ * ‖z - squareLatticePoint a (nearestSquareLattice a z)‖ *
        Real.exp ((π / (2 * a ^ 2)) * ‖z‖ ^ 2))
    (p : ℤ × ℤ) (z : ℂ) :
    ‖dslope (squareLatticeSigma a) (squareLatticePoint a p) z‖ ≤
      (2 * c₂) * Real.exp ((π / (2 * a ^ 2)) * ‖z‖ ^ 2) := by
  set γ : ℂ := squareLatticePoint a p
  have hzp : squareLatticeSigma a γ = 0 := (squareLatticeSigma_eq_zero_iff ha _).mpr ⟨p, rfl⟩
  have hne_bound : ∀ w : ℂ, w ≠ γ →
      ‖dslope (squareLatticeSigma a) γ w‖ ≤
        (2 * c₂) * Real.exp ((π / (2 * a ^ 2)) * ‖w‖ ^ 2) := fun w hw ↦ by
    rw [dslope_of_ne _ hw, slope_def_field, hzp, sub_zero, norm_div]
    have hdist_pos : 0 < ‖w - γ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    rw [div_le_iff₀ hdist_pos]
    set q : ℤ × ℤ := nearestSquareLattice a w
    have hratio : ‖w - squareLatticePoint a q‖ ≤ 2 * ‖w - γ‖ := by
      by_cases hqp : q = p
      · subst hqp; linarith [norm_nonneg (w - γ)]
      · have hnr := norm_sub_nearestSquareLattice_re_im ha w
        have h1 : ‖w - squareLatticePoint a q‖ ≤ a :=
          (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hnr.1, hnr.2])
        have h2 : a / 2 ≤ ‖w - γ‖ := le_norm_sub_of_ne_nearestSquareLattice ha w (Ne.symm hqp)
        linarith
    calc ‖squareLatticeSigma a w‖
        ≤ c₂ * ‖w - squareLatticePoint a q‖ * Real.exp ((π / (2 * a ^ 2)) * ‖w‖ ^ 2) :=
          hc₂_bound w
      _ ≤ c₂ * (2 * ‖w - γ‖) * Real.exp ((π / (2 * a ^ 2)) * ‖w‖ ^ 2) := by gcongr
      _ = (2 * c₂) * Real.exp ((π / (2 * a ^ 2)) * ‖w‖ ^ 2) * ‖w - γ‖ := by ring
  by_cases hz : z = γ
  · rw [hz]
    have han : AnalyticOnNhd ℂ (squareLatticeSigma a) univ :=
      (differentiable_squareLatticeSigma a).differentiableOn.analyticOnNhd isOpen_univ
    have hdslope : Continuous (dslope (squareLatticeSigma a) γ) :=
      (differentiableOn_univ.mp (han.dslope γ).differentiableOn).continuous
    have ht1 : Tendsto (fun w : ℂ ↦ ‖dslope (squareLatticeSigma a) γ w‖) (𝓝[≠] γ)
        (𝓝 ‖dslope (squareLatticeSigma a) γ γ‖) := hdslope.norm.continuousAt.continuousWithinAt
    have ht2 : Tendsto (fun w : ℂ ↦ (2 * c₂) * Real.exp ((π / (2 * a ^ 2)) * ‖w‖ ^ 2)) (𝓝[≠] γ)
        (𝓝 ((2 * c₂) * Real.exp ((π / (2 * a ^ 2)) * ‖γ‖ ^ 2))) :=
      (by fun_prop : Continuous _).continuousAt.continuousWithinAt
    exact le_of_tendsto_of_tendsto ht1 ht2
      (eventually_nhdsWithin_of_forall fun w hw ↦ hne_bound w (mem_compl_singleton_iff.mp hw))
  · exact hne_bound z hz

private lemma norm_lagrangeKernel_mul_exp_le {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 < c₂)
    (hc₂_bound : ∀ z : ℂ, ‖squareLatticeSigma a z‖ ≤
      c₂ * ‖z - squareLatticePoint a (nearestSquareLattice a z)‖ *
        Real.exp ((π / (2 * a ^ 2)) * ‖z‖ ^ 2))
    (p : ℤ × ℤ) (z : ℂ) :
    let ε := (1 - π / a ^ 2) / 2
    ‖lagrangeKernel a ε p z‖ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) ≤
      ((2 * c₂) / ‖deriv (squareLatticeSigma a) 0‖) *
        Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2) := by
  intro ε
  set γ : ℂ := squareLatticePoint a p
  have hε_eq : π / (2 * a ^ 2) = 1 / 2 - ε := by dsimp only [ε]; ring
  have hd0_pos : 0 < ‖deriv (squareLatticeSigma a) 0‖ :=
    norm_pos_iff.mpr (by simpa using deriv_squareLatticeSigma_lattice_ne_zero ha (0, 0))
  have hderiv_inv : ‖deriv (squareLatticeSigma a) γ‖⁻¹ =
      ‖deriv (squareLatticeSigma a) 0‖⁻¹ * Real.exp (-(1 / 2 - ε) * ‖γ‖ ^ 2) := by
    have hnorm := norm_deriv_squareLatticeSigma_lattice ha p
    have hdp : ‖deriv (squareLatticeSigma a) γ‖ =
        ‖deriv (squareLatticeSigma a) 0‖ * Real.exp ((1 / 2 - ε) * ‖γ‖ ^ 2) := by
      have h1 := congrArg (· * Real.exp ((1 / 2 - ε) * ‖γ‖ ^ 2)) hnorm
      rw [mul_assoc, ← Real.exp_add, show -(π / (2 * a ^ 2)) * ‖γ‖ ^ 2 + (1 / 2 - ε) * ‖γ‖ ^ 2 =
        0 by rw [hε_eq]; ring, Real.exp_zero, mul_one] at h1
      exact h1
    rw [hdp, mul_inv, ← Real.exp_neg, neg_mul]
  have hexp_norm : ‖Complex.exp (((2 * ε : ℝ) : ℂ) * starRingEnd ℂ γ * (z - γ) +
        (((1 / 2 : ℝ) * ‖γ‖ ^ 2 : ℝ) : ℂ))‖ =
      Real.exp (ε * ‖z‖ ^ 2 + (1 / 2 - ε) * ‖γ‖ ^ 2 - ε * ‖z - γ‖ ^ 2) := by
    rw [Complex.norm_exp]; congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hdslope_le := norm_dslope_squareLatticeSigma_le ha hc₂ hc₂_bound p z
  rw [hε_eq] at hdslope_le
  have hker_norm : ‖lagrangeKernel a ε p z‖ =
      ‖dslope (squareLatticeSigma a) γ z‖ * ‖deriv (squareLatticeSigma a) γ‖⁻¹ *
        Real.exp (ε * ‖z‖ ^ 2 + (1 / 2 - ε) * ‖γ‖ ^ 2 - ε * ‖z - γ‖ ^ 2) := by
    dsimp only [lagrangeKernel]; rw [norm_mul, norm_div, div_eq_mul_inv, hexp_norm]
  calc ‖lagrangeKernel a ε p z‖ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)
      ≤ ((2 * c₂) * Real.exp ((1 / 2 - ε) * ‖z‖ ^ 2)) * ‖deriv (squareLatticeSigma a) γ‖⁻¹ *
          Real.exp (ε * ‖z‖ ^ 2 + (1 / 2 - ε) * ‖γ‖ ^ 2 - ε * ‖z - γ‖ ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
        rw [hker_norm]; gcongr
    _ = ((2 * c₂) / ‖deriv (squareLatticeSigma a) 0‖) *
          (Real.exp ((1 / 2 - ε) * ‖z‖ ^ 2) * Real.exp (-(1 / 2 - ε) * ‖γ‖ ^ 2) *
            Real.exp (ε * ‖z‖ ^ 2 + (1 / 2 - ε) * ‖γ‖ ^ 2 - ε * ‖z - γ‖ ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
        rw [hderiv_inv, div_eq_mul_inv]; ring
    _ = ((2 * c₂) / ‖deriv (squareLatticeSigma a) 0‖) * Real.exp (-ε * ‖z - γ‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma integrable_and_integral_exp_neg_mul_norm_sub_sq {ε : ℝ} (hε : 0 < ε) (γ : ℂ) :
    Integrable (fun z : ℂ ↦ Real.exp (-ε * ‖z - γ‖ ^ 2)) volume ∧
      (∫ z : ℂ, Real.exp (-ε * ‖z - γ‖ ^ 2)) = π / ε := by
  have hint0 : Integrable (fun w : ℂ ↦ Real.exp (-ε * ‖w‖ ^ 2)) volume := by
    have h1 := (integrable_gaussianPlanarMeasure_iff hε.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hε 0)
    refine (h1.const_mul ((ε / π)⁻¹)).congr (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [pow_zero, smul_eq_mul, mul_one, inv_mul_cancel_left₀ (by positivity)]
  have hprob : IsProbabilityMeasure (gaussianPlanarMeasure ε) := ⟨gaussianPlanarMeasure_univ hε⟩
  have h1 : (∫ _, (1 : ℝ) ∂gaussianPlanarMeasure ε) = 1 := by simp
  rw [integral_gaussianPlanarMeasure hε.le] at h1
  simp_rw [smul_eq_mul, mul_one] at h1
  rw [integral_const_mul] at h1
  have hmass : (∫ w : ℂ, Real.exp (-ε * ‖w‖ ^ 2)) = π / ε := by
    have hmul := congrArg ((ε / π)⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, mul_one] at hmul
    rw [hmul]; field_simp [hε.ne', Real.pi_pos.ne']
  refine ⟨hint0.comp_sub_right γ, ?_⟩
  rw [integral_sub_right_eq_self (fun w : ℂ ↦ Real.exp (-ε * ‖w‖ ^ 2)) γ, hmass]

private lemma finite_lagrange_interpolant {a : ℝ} (ha : 0 < a) (hpi : π < a ^ 2) :
    ∃ M₁ > 0, ∀ (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ),
      ∃ f : BargmannFockSpace 1,
        (∀ p ∈ S, f (squareLatticePoint a p) /
          (‖fockKernel 1 (squareLatticePoint a p)‖ : ℂ) = b p) ∧
        (∀ p ∉ S, f (squareLatticePoint a p) = 0) ∧
        (∀ z : ℂ, f z = ∑ p ∈ S, b p * lagrangeKernel a ((1 - π / a ^ 2) / 2) p z) ∧
        ‖f‖ ^ 2 ≤ M₁ ^ 2 * ∑ p ∈ S, ‖b p‖ ^ 2 := by
  let ε : ℝ := (1 - π / a ^ 2) / 2
  have hε : 0 < ε := by
    have hlt : π / a ^ 2 < 1 := (div_lt_one (sq_pos_of_pos ha)).mpr hpi
    dsimp only [ε]; linarith
  have hε_fact : Fact (0 < ε) := ⟨hε⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hc_bounds⟩ := exists_two_sided_bounds_squareLatticeSigma ha
  have hc₂_bound : ∀ z : ℂ, ‖squareLatticeSigma a z‖ ≤
      c₂ * ‖z - squareLatticePoint a (nearestSquareLattice a z)‖ *
        Real.exp ((π / (2 * a ^ 2)) * ‖z‖ ^ 2) := fun z ↦ (hc_bounds z).2
  let Λ : Set ℂ := Set.range (squareLatticePoint a)
  have hΛ_eq : Λ = (Submodule.span ℤ ({(a : ℂ), Complex.I * (a : ℂ)} : Set ℂ) : Set ℂ) := by
    ext z; simp only [Λ, Set.mem_range, SetLike.mem_coe, mem_span_int_pair_iff]
    constructor
    · rintro ⟨⟨m, n⟩, rfl⟩; exact ⟨m, n, by simp [squareLatticePoint_apply]; ring⟩
    · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), by simp [squareLatticePoint_apply]; ring⟩
  have hΛ_cnt : HasBoundedDiskCounts Λ :=
    hΛ_eq ▸ hasBoundedDiskCounts_span_int_I_mul (Complex.ofReal_ne_zero.mpr ha.ne')
  obtain ⟨C_ker, hC_ker, hker_sum⟩ :=
    ((isBesselFamily_fockNormKernel_tfae (α := ε) Λ).out 3 2).mp hΛ_cnt
  have hker_p : ∀ z : ℂ, Summable (fun p : ℤ × ℤ ↦ Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2))
      ∧ (∑' p : ℤ × ℤ, Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2)) ≤ C_ker := fun z ↦ by
    have h := hker_sum z
    have heq : (fun p : ℤ × ℤ ↦ Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2)) =
        (fun x : Λ ↦ Real.exp (-ε * ‖(x : ℂ) - z‖ ^ 2)) ∘
          (Equiv.ofInjective (squareLatticePoint a) (squareLatticePoint_injective ha)) := by
      ext p; simp [norm_sub_rev]
    rw [heq]
    exact ⟨(Equiv.summable_iff _).mpr h.1, (Equiv.tsum_eq _ _).le.trans h.2⟩
  have hd0_pos : 0 < ‖deriv (squareLatticeSigma a) 0‖ :=
    norm_pos_iff.mpr (by simpa using deriv_squareLatticeSigma_lattice_ne_zero ha (0, 0))
  let C_lag : ℝ := (2 * c₂) / ‖deriv (squareLatticeSigma a) 0‖
  have hC_lag : 0 < C_lag := div_pos (by positivity) hd0_pos
  let M₁ : ℝ := Real.sqrt (C_lag ^ 2 * (C_ker + 1) / ε)
  refine ⟨M₁, Real.sqrt_pos.mpr (by positivity), fun S b ↦ ?_⟩
  let F : ℂ → ℂ := fun z ↦ ∑ p ∈ S, b p * lagrangeKernel a ε p z
  have hF_diff : Differentiable ℂ F :=
    Differentiable.fun_sum fun p _ ↦ (differentiable_lagrangeKernel a ε p).const_mul (b p)
  have hpt : ∀ z : ℂ, ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ C_lag ^ 2 * (C_ker + 1) *
      ∑ p ∈ S, ‖b p‖ ^ 2 * Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2) :=
    fun z ↦ by
      let u : ℤ × ℤ → ℝ := fun p ↦ ‖b p‖ * Real.exp (-(ε / 2) * ‖z - squareLatticePoint a p‖ ^ 2)
      let v : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-(ε / 2) * ‖z - squareLatticePoint a p‖ ^ 2)
      have huv : ∀ p, u p * v p = ‖b p‖ * Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2) :=
        fun p ↦ by dsimp only [u, v]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hu2 : ∀ p, u p ^ 2 = ‖b p‖ ^ 2 * Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2) :=
        fun p ↦ by dsimp only [u]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      have hv2 : ∀ p, v p ^ 2 = Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2) :=
        fun p ↦ by dsimp only [v]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hlin : ‖F z‖ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) ≤ C_lag * ∑ p ∈ S, u p * v p := by
        calc ‖F z‖ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)
            ≤ (∑ p ∈ S, ‖b p * lagrangeKernel a ε p z‖) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (norm_sum_le S _) (Real.exp_pos _).le
          _ = ∑ p ∈ S, ‖b p‖ * (‖lagrangeKernel a ε p z‖ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [norm_mul]; ring
          _ ≤ ∑ p ∈ S, ‖b p‖ * (C_lag * Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2)) :=
              Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
                (norm_lagrangeKernel_mul_exp_le ha hc₂ hc₂_bound p z) (norm_nonneg _)
          _ = C_lag * ∑ p ∈ S, u p * v p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [huv p]; ring
      have hsq_eq : ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) =
          (‖F z‖ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) ^ 2 := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
      have hv_sum : ∑ p ∈ S, v p ^ 2 ≤ C_ker + 1 := by
        simp_rw [hv2]
        exact ((hker_p z).1.sum_le_tsum S fun _ _ ↦ (Real.exp_pos _).le).trans
          (by linarith [(hker_p z).2])
      calc ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
          = (‖F z‖ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) ^ 2 := hsq_eq
        _ ≤ (C_lag * ∑ p ∈ S, u p * v p) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
        _ = C_lag ^ 2 * (∑ p ∈ S, u p * v p) ^ 2 := mul_pow _ _ 2
        _ ≤ C_lag ^ 2 * ((∑ p ∈ S, u p ^ 2) * (∑ p ∈ S, v p ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg C_lag)
        _ ≤ C_lag ^ 2 * ((∑ p ∈ S, u p ^ 2) * (C_ker + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_sum
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg C_lag)
        _ = C_lag ^ 2 * (C_ker + 1) *
              ∑ p ∈ S, ‖b p‖ ^ 2 * Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2) := by
            simp_rw [hu2]; ring
  let R : ℂ → ℝ := fun z ↦ (1 / π) * (C_lag ^ 2 * (C_ker + 1) *
    ∑ p ∈ S, ‖b p‖ ^ 2 * Real.exp (-ε * ‖z - squareLatticePoint a p‖ ^ 2))
  have hR_int : Integrable R volume :=
    ((integrable_finsetSum S fun p _ ↦
      ((integrable_and_integral_exp_neg_mul_norm_sub_sq hε
        (squareLatticePoint a p)).1.const_mul (‖b p‖ ^ 2))).const_mul _).const_mul _
  have hdens_int : Integrable (fun z : ℂ ↦ ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) • ‖F z‖ ^ 2)
      volume := by
    refine hR_int.mono' (by have := hF_diff.continuous; fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity), smul_eq_mul,
      show ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) * ‖F z‖ ^ 2 =
        (1 / π) * (‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) by ring_nf]
    exact mul_le_mul_of_nonneg_left (hpt z) (by positivity)
  have hF_memLp : MemLp F 2 (gaussianPlanarMeasure 1) := by
    rw [memLp_two_iff_integrable_sq_norm hF_diff.continuous.aestronglyMeasurable,
      integrable_gaussianPlanarMeasure_iff zero_le_one]
    exact hdens_int
  let f : BargmannFockSpace 1 := BargmannFockSpace.ofEntire hF_diff hF_memLp
  refine ⟨f, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun z ↦ BargmannFockSpace.ofEntire_apply hF_diff hF_memLp z, ?_⟩
  · have hf_val : f (squareLatticePoint a p) =
        b p * Complex.exp ((((1 / 2 : ℝ) * ‖squareLatticePoint a p‖ ^ 2 : ℝ) : ℂ)) := by
      rw [BargmannFockSpace.ofEntire_apply hF_diff hF_memLp]
      dsimp only [F]
      rw [Finset.sum_eq_single p
        (fun q _ hqp ↦ by rw [lagrangeKernel_of_ne ha ε hqp.symm, mul_zero])
        (fun h ↦ (h hp).elim), lagrangeKernel_self ha ε p]
    rw [hf_val, norm_fockKernel, Complex.ofReal_exp, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  · rw [BargmannFockSpace.ofEntire_apply hF_diff hF_memLp]
    exact Finset.sum_eq_zero fun q hq ↦ by
      rw [lagrangeKernel_of_ne ha ε (fun heq ↦ hp (by subst heq; exact hq)), mul_zero]
  · rw [f.norm_sq_eq_integral, integral_gaussianPlanarMeasure zero_le_one]
    have hint_f := (integrable_gaussianPlanarMeasure_iff zero_le_one).mp f.integrable_norm_sq
    calc ∫ z : ℂ, ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) • ‖f z‖ ^ 2
        ≤ ∫ z : ℂ, R z := integral_mono hint_f hR_int fun z ↦ by
          rw [BargmannFockSpace.ofEntire_apply hF_diff hF_memLp, smul_eq_mul,
            show (1 / π) * Real.exp (-1 * ‖z‖ ^ 2) * ‖F z‖ ^ 2 =
              (1 / π) * (‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) by ring_nf]
          exact mul_le_mul_of_nonneg_left (hpt z) (by positivity)
      _ = (1 / π) * (C_lag ^ 2 * (C_ker + 1) * ∑ p ∈ S, ‖b p‖ ^ 2 * (π / ε)) := by
          dsimp only [R]
          rw [integral_const_mul, integral_const_mul,
            integral_finsetSum S fun p _ ↦
              ((integrable_and_integral_exp_neg_mul_norm_sub_sq hε
                (squareLatticePoint a p)).1.const_mul (‖b p‖ ^ 2))]
          congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [integral_const_mul, (integrable_and_integral_exp_neg_mul_norm_sub_sq hε
            (squareLatticePoint a p)).2]
      _ = M₁ ^ 2 * ∑ p ∈ S, ‖b p‖ ^ 2 := by
          rw [← Finset.sum_mul, Real.sq_sqrt (by positivity)]
          field_simp [Real.pi_pos.ne', hε.ne']

private lemma exists_isInterpolatingSet_bargmannFock_one_real {a : ℝ} (ha : 0 < a)
    (hpi : π < a ^ 2) :
    ∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace 1)
      (Submodule.span ℤ ({(a : ℂ), Complex.I * (a : ℂ)} : Set ℂ) : Set ℂ) M := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨M₁, hM₁, hfin_interp⟩ := finite_lagrange_interpolant ha hpi
  let Λ : Set ℂ := Submodule.span ℤ ({(a : ℂ), Complex.I * (a : ℂ)} : Set ℂ)
  have hker : ∀ z ∈ Λ, RKHS.scalarKer (BargmannFockSpace 1) z ≠ 0 :=
    fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero 1 z
  have hΛ_eq : Λ = Set.range (squareLatticePoint a) := by
    ext z; simp only [Λ, SetLike.mem_coe, mem_span_int_pair_iff, Set.mem_range]
    constructor
    · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), by simp [squareLatticePoint_apply]; ring⟩
    · rintro ⟨⟨m, n⟩, rfl⟩; exact ⟨m, n, by simp [squareLatticePoint_apply]; ring⟩
  let e : (ℤ × ℤ) ≃ Λ := (Equiv.ofInjective (squareLatticePoint a)
    (squareLatticePoint_injective ha)).trans (Set.equivOfEq hΛ_eq.symm)
  refine ⟨M₁, (RKHS.isInterpolatingSet_iff).mpr ⟨hM₁, hker, fun c ↦ ?_⟩⟩
  let b : ℤ × ℤ → ℂ := fun p ↦ c (e p)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum_c : Summable (fun x : Λ ↦ ‖c x‖ ^ 2) := by
    have hs := (lp.memℓp c).summable (by rw [h2]; positivity)
    exact hs.congr fun x ↦ by rw [h2, Real.rpow_two]
  have hsum_b : Summable (fun p : ℤ × ℤ ↦ ‖b p‖ ^ 2) := (e.summable_iff).mpr hsum_c
  have htsum_b : (∑' p : ℤ × ℤ, ‖b p‖ ^ 2) = ‖c‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
    rw [h2, Real.rpow_two] at hnorm
    have heq : (∑' p : ℤ × ℤ, ‖b p‖ ^ 2) = ∑' x : Λ, ‖c x‖ ^ (2 : ℝ) :=
      (e.tsum_eq (fun x : Λ ↦ ‖c x‖ ^ 2)).trans
        (tsum_congr fun x ↦ (Real.rpow_two ‖c x‖).symm)
    exact heq.trans hnorm.symm
  let box (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N
  have hbox_mono : ∀ {m n : ℕ}, m ≤ n → box m ⊆ box n := fun {m n} hmn ↦
    Finset.product_subset_product (Finset.Icc_subset_Icc (by omega) (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega))
  have hbox_cov : ∀ p : ℤ × ℤ, ∃ N : ℕ, p ∈ box N := fun p ↦
    ⟨max p.1.natAbs p.2.natAbs, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  let fSeq : ℕ → BargmannFockSpace 1 := fun N ↦ (hfin_interp (box N) b).choose
  have hfSeq_spec : ∀ (N : ℕ),
      (∀ p ∈ box N, fSeq N (squareLatticePoint a p) /
        (‖fockKernel 1 (squareLatticePoint a p)‖ : ℂ) = b p) ∧
      (∀ z : ℂ, fSeq N z = ∑ p ∈ box N, b p * lagrangeKernel a ((1 - π / a ^ 2) / 2) p z) ∧
      ‖fSeq N‖ ^ 2 ≤ M₁ ^ 2 * ∑ p ∈ box N, ‖b p‖ ^ 2 := fun N ↦
    ⟨(hfin_interp (box N) b).choose_spec.1,
      (hfin_interp (box N) b).choose_spec.2.2.1,
      (hfin_interp (box N) b).choose_spec.2.2.2⟩
  have hfSeq_diff : ∀ {m n : ℕ}, m ≤ n →
      ‖fSeq n - fSeq m‖ ^ 2 ≤ M₁ ^ 2 * ∑ p ∈ box n \ box m, ‖b p‖ ^ 2 := fun {m n} hmn ↦ by
    obtain ⟨g, -, -, hg_eq, hg_norm⟩ := hfin_interp (box n \ box m) b
    have hfg : fSeq n - fSeq m = g := RKHS.ext fun z ↦ by
      rw [RKHS.coe_sub, Pi.sub_apply, (hfSeq_spec n).2.1 z, (hfSeq_spec m).2.1 z, hg_eq z,
        ← Finset.sum_sdiff (hbox_mono hmn)]
      ring
    rwa [hfg]
  have hcauchy : CauchySeq fSeq := Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
    let η : ℝ := (δ / M₁) ^ 2
    have hη : 0 < η := by positivity
    obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp (hsum_b.hasSum) (η / 2) (by positivity)
    let N₀ : ℕ := F₀.sup fun p ↦ max p.1.natAbs p.2.natAbs
    have hF₀_sub : F₀ ⊆ box N₀ := fun p hp ↦ by
      have hle : max p.1.natAbs p.2.natAbs ≤ N₀ :=
        Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff_box : ∀ {k l : ℕ}, N₀ ≤ k → k ≤ l → ‖fSeq l - fSeq k‖ < δ := fun {k l} hk hkl ↦ by
      have hk_sum := hF₀ (box k) (hF₀_sub.trans (hbox_mono hk))
      have hl_sum := hF₀ (box l) (hF₀_sub.trans (hbox_mono (hk.trans hkl)))
      rw [Real.dist_eq, abs_lt] at hk_sum hl_sum
      have hsdiff_eq : ∑ p ∈ box l \ box k, ‖b p‖ ^ 2 =
          (∑ p ∈ box l, ‖b p‖ ^ 2) - (∑ p ∈ box k, ‖b p‖ ^ 2) :=
        eq_sub_of_add_eq (Finset.sum_sdiff (hbox_mono hkl))
      have hlt_η : ∑ p ∈ box l \ box k, ‖b p‖ ^ 2 < η := by linarith
      have hsq : ‖fSeq l - fSeq k‖ ^ 2 < δ ^ 2 := by
        calc ‖fSeq l - fSeq k‖ ^ 2 ≤ M₁ ^ 2 * ∑ p ∈ box l \ box k, ‖b p‖ ^ 2 := hfSeq_diff hkl
          _ < M₁ ^ 2 * η := mul_lt_mul_of_pos_left hlt_η (sq_pos_of_pos hM₁)
          _ = δ ^ 2 := by dsimp only [η]; field_simp [hM₁.ne']
      exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hsq
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; exact hdiff_box hm hmn
    · exact hdiff_box hn hnm
  obtain ⟨f, hf_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, fun x ↦ ?_, ?_⟩
  · let p : ℤ × ℤ := e.symm x
    have hx_eq : e p = x := e.apply_symm_apply x
    have hxp : (x : ℂ) = squareLatticePoint a p := by
      have hval := congrArg Subtype.val hx_eq
      exact hval.symm
    obtain ⟨N₀, hN₀⟩ := hbox_cov p
    have hev : ∀ᶠ N in atTop,
        fSeq N (x : ℂ) / (‖RKHS.scalarKer (BargmannFockSpace 1) (x : ℂ)‖ : ℂ) = c x := by
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hpN : p ∈ box N := hbox_mono hN hN₀
      rw [scalarKer_bargmannFockSpace, hxp, (hfSeq_spec N).1 p hpN]
      dsimp only [b]; rw [hx_eq]
    have hpt_lim : Tendsto (fun N ↦ fSeq N (x : ℂ)) atTop (𝓝 (f (x : ℂ))) := by
      rw [Metric.tendsto_atTop] at hf_lim ⊢
      intro ε hε
      let C : ℝ := Real.exp (1 / 2 * ‖(x : ℂ)‖ ^ 2)
      obtain ⟨N, hN⟩ := hf_lim (ε / C) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← Pi.sub_apply, ← RKHS.coe_sub]
      calc ‖(fSeq n - f) (x : ℂ)‖ ≤ C * ‖fSeq n - f‖ := (fSeq n - f).norm_apply_le (x : ℂ)
        _ < C * (ε / C) := mul_lt_mul_of_pos_left
            (by rw [← dist_eq_norm]; exact hN n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hdiv_lim : Tendsto
        (fun N ↦ fSeq N (x : ℂ) / (‖RKHS.scalarKer (BargmannFockSpace 1) (x : ℂ)‖ : ℂ))
        atTop (𝓝 (f (x : ℂ) / (‖RKHS.scalarKer (BargmannFockSpace 1) (x : ℂ)‖ : ℂ))) :=
      hpt_lim.div_const _
    exact tendsto_nhds_unique hdiv_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · have hnorm_le : ∀ N : ℕ, ‖fSeq N‖ ≤ M₁ * ‖c‖ := fun N ↦ by
      have hsq : ‖fSeq N‖ ^ 2 ≤ (M₁ * ‖c‖) ^ 2 := by
        calc ‖fSeq N‖ ^ 2 ≤ M₁ ^ 2 * ∑ p ∈ box N, ‖b p‖ ^ 2 := (hfSeq_spec N).2.2
          _ ≤ M₁ ^ 2 * ∑' p : ℤ × ℤ, ‖b p‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hsum_b.sum_le_tsum (box N) fun _ _ ↦ sq_nonneg _)
                (sq_nonneg M₁)
          _ = (M₁ * ‖c‖) ^ 2 := by rw [htsum_b, mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact le_of_tendsto hf_lim.norm (Eventually.of_forall hnorm_le)

end LagrangeInterpolation

/-! ### 3. Sharp Subcritical Square-Lattice Interpolation for General `α > 0` and `a : ℂ` -/

section SubcriticalSquareLattice

/-- **Sharp subcritical square-lattice interpolation**: for any `α > 0` and any `a : ℂ` with
`Real.pi / α < ‖a‖ ^ 2`, the scaled Gaussian lattice `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)`
is an `M`-interpolating set for `BargmannFockSpace α` for some `M > 0`. -/
theorem exists_isInterpolatingSet_bargmannFock_span_int_I_mul {α : ℝ} [hα : Fact (0 < α)]
    {a : ℂ} (ha : Real.pi / α < ‖a‖ ^ 2) :
    ∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α)
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) M := by
  have hpos : 0 < α := hα.out
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := (by positivity : 0 < π / α).trans ha
  have ha_norm_pos : 0 < ‖a‖ :=
    lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp ha_sq_pos).symm
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_norm_pos.ne'
  let r : ℝ := Real.sqrt α * ‖a‖
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr hpos) ha_norm_pos
  have hr_pi : π < r ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt hpos.le]
    exact (div_lt_iff₀' hpos).mp ha
  obtain ⟨M, hM_interp⟩ := exists_isInterpolatingSet_bargmannFock_one_real hr hr_pi
  let c : ℂ := ((Real.sqrt α : ℝ) : ℂ) * ((‖a‖ : ℂ) / a)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
      (div_ne_zero (Complex.ofReal_ne_zero.mpr ha_norm_pos.ne') ha_ne)
  have hc_inst : NeZero c := ⟨hc_ne⟩
  have hca : c * a = (r : ℂ) := by
    dsimp only [c, r]
    rw [mul_assoc, div_mul_cancel₀ _ ha_ne, Complex.ofReal_mul]
  have hc_norm : ‖c‖ = Real.sqrt α := by
    dsimp only [c]
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg α), Real.norm_of_nonneg (norm_nonneg a),
      div_self ha_norm_pos.ne', mul_one]
  have hα_div : α / ‖c‖ ^ 2 = 1 := by
    rw [hc_norm, Real.sq_sqrt hpos.le, div_self hpos.ne']
  have himg : (c * ·) '' (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) =
      (Submodule.span ℤ ({(r : ℂ), Complex.I * (r : ℂ)} : Set ℂ) : Set ℂ) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, mem_span_int_pair_iff]
    constructor
    · rintro ⟨w, ⟨m, n, rfl⟩, rfl⟩
      refine ⟨m, n, ?_⟩
      rw [mul_add, mul_left_comm c (m : ℂ) a, hca, mul_left_comm c (n : ℂ),
        mul_left_comm c Complex.I a, hca]
    · rintro ⟨m, n, rfl⟩
      refine ⟨(m : ℂ) * a + (n : ℂ) * (Complex.I * a), ⟨m, n, rfl⟩, ?_⟩
      rw [mul_add, mul_left_comm c (m : ℂ) a, hca, mul_left_comm c (n : ℂ),
        mul_left_comm c Complex.I a, hca]
  have htrans : ∀ {β₁ β₂ : ℝ} [Fact (0 < β₁)] [Fact (0 < β₂)], β₁ = β₂ →
      RKHS.IsInterpolatingSet (BargmannFockSpace β₁)
        ((c * ·) '' (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ)) M →
      RKHS.IsInterpolatingSet (BargmannFockSpace β₂)
        ((c * ·) '' (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ)) M := by
    rintro β _ _ _ rfl h; exact h
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ⟨M, (isInterpolatingSet_bargmannFock_image_mul_left_iff _ c M).mp ?_⟩
  exact htrans hα_div.symm (himg ▸ hM_interp)

/-- Square-root threshold form of `exists_isInterpolatingSet_bargmannFock_span_int_I_mul`:
when `Real.sqrt (Real.pi / α) < ‖a‖`, the scaled Gaussian lattice
`Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is an interpolating set for
`BargmannFockSpace α`. -/
theorem exists_isInterpolatingSet_bargmannFock_span_int_I_mul_of_sqrt_div_lt {α : ℝ}
    [hα : Fact (0 < α)] {a : ℂ} (ha : Real.sqrt (Real.pi / α) < ‖a‖) :
    ∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α)
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) M := by
  have hpos : 0 < α := hα.out
  have hsq_pos : 0 ≤ Real.sqrt (π / α) := Real.sqrt_nonneg _
  have hsq : π / α < ‖a‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ ha hsq_pos two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  exact exists_isInterpolatingSet_bargmannFock_span_int_I_mul hsq

/-- For `Real.sqrt (Real.pi / α) < ‖a‖`, the scaled Gaussian lattice is infinite and an
interpolating set for `BargmannFockSpace α`. -/
theorem infinite_and_exists_isInterpolatingSet_bargmannFock_span_int_I_mul_of_sqrt_div_lt
    {α : ℝ} [hα : Fact (0 < α)] {a : ℂ} (ha : Real.sqrt (Real.pi / α) < ‖a‖) :
    (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ).Infinite ∧
      ∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α)
        (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) M := by
  have hpos : 0 < α := hα.out
  have ha_pos : 0 < ‖a‖ := (Real.sqrt_pos.mpr (by positivity)).trans ha
  exact ⟨infinite_span_int_I_mul (norm_ne_zero_iff.mp ha_pos.ne'),
    exists_isInterpolatingSet_bargmannFock_span_int_I_mul_of_sqrt_div_lt ha⟩

/-- Coherent-state Riesz-sequence formulation of sharp subcritical square-lattice interpolation:
when `Real.pi / α < ‖a‖ ^ 2`, the normalized reproducing kernels on
`Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` form an `(A, B)`-Riesz sequence in
`BargmannFockSpace α`. -/
theorem exists_isRieszSequence_fockNormKernel_span_int_I_mul {α : ℝ} [Fact (0 < α)] {a : ℂ}
    (ha : Real.pi / α < ‖a‖ ^ 2) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (fun x : (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) ↦ fockNormKernel α x)
      A B :=
  (exists_isInterpolatingSet_bargmannFock_iff_exists_isRieszSequence _).mp
    (exists_isInterpolatingSet_bargmannFock_span_int_I_mul ha)

/-- **Subcritical density realization by interpolating sets**: for every `α > 0` and every
`d ∈ (0, α / Real.pi)`, there exists an infinite uniformly discrete set `Λ ⊆ ℂ` of uniform
Beurling density `lowerBeurlingDensity Λ = d` and `upperBeurlingDensity Λ = d` that is an
interpolating set for `BargmannFockSpace α`. -/
theorem exists_uniformlyDiscrete_isInterpolatingSet_bargmannFock_of_lt_density {α : ℝ}
    [hα : Fact (0 < α)] {d : ℝ} (hd₀ : 0 < d) (hd : d < α / Real.pi) :
    ∃ Λ : Set ℂ, Λ.Infinite ∧ Metric.IsUniformlyDiscrete Λ ∧
      lowerBeurlingDensity Λ = d ∧ upperBeurlingDensity Λ = d ∧
      ∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M := by
  have hpos : 0 < α := hα.out
  let a : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
  have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hd₀).ne')
  have ha_norm : ‖a‖ = (Real.sqrt d)⁻¹ := by
    dsimp only [a]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ha_sq : ‖a‖ ^ 2 = d⁻¹ := by rw [ha_norm, inv_pow, Real.sq_sqrt hd₀.le]
  have hpi : π / α < ‖a‖ ^ 2 := by
    rw [ha_sq]
    have hinv := inv_strictAnti₀ hd₀ hd
    rwa [inv_div] at hinv
  have hdens : ‖a‖⁻¹ ^ 2 = d := by rw [inv_pow, ha_sq, inv_inv]
  exact ⟨(Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ),
    infinite_span_int_I_mul ha_ne,
    (isUniformlyDiscreteWith_span_int_I_mul ha_ne).isUniformlyDiscrete,
    (lowerBeurlingDensity_span_int_I_mul ha_ne).trans hdens,
    (upperBeurlingDensity_span_int_I_mul ha_ne).trans hdens,
    exists_isInterpolatingSet_bargmannFock_span_int_I_mul hpi⟩

end SubcriticalSquareLattice

end Complex
