/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.SphericalKhinchin.IsotropicGaussian

import PaperLib.Probability.Moments.SphericalKhinchin.KonigKwapien
import PaperLib.Probability.Moments.SphericalKhinchin.PlanarBessel
import PaperLib.Probability.Moments.SphericalKhinchin.PlanarHaagerup
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Universal Spherical--Gaussian Lower Khinchin Inequality

This module establishes the universal lower Khinchin inequality for weighted sums of independent
random vectors in a real inner product space $E$ of dimension $d \ge 2$ whose summands each have
either the ambient uniform spherical law $\tilde{\mu}_{S(E)}$ or the isotropic spherical Gaussian
law $\gamma_{S(E)}$:
$$
  \frac{77}{100} \left(\sum_{i} a_i^2\right)^{q/2}
  \le \mathbb{E}\left\|\sum_{i} a_i X_i\right\|^q
  \qquad (q > 0).
$$
The proof reduces all exponents $q > 0$ to $q = 1$ via Jensen and H\"older inequalities, handles
dimensions $d \ge 3$ via the K\"onig--Kwapie\'n lower Gaussian comparison and Wendel's Gamma
inequality, and resolves the planar dimension $d = 2$ by combining a quadratic shifted first-moment
lower bound for large weights ($|a_j| \ge 1/\sqrt{2}$) with a Fourier--Bessel / Haagerup
weighted AM--GM estimate for small weights ($|a_j| \le 1/\sqrt{2}$). Finally, it records the
explicit one-dimensional Rademacher sharpness counterexample showing that the hypothesis $d \ge 2$
cannot be relaxed to $d = 1$.

## Main declarations

* `ProbabilityTheory.planarShiftedFirstMoment_ge_quadratic`: quadratic lower bound
  $1 + \frac{1}{4} u - \frac{37}{10000} u^2 \le
  \int_{S(E)} \|e + \sqrt{u}\,\xi\|\,\mathrm{d}\mu_{S(E)}(\xi)$
  in dimension $d = 2$ for every $u \ge 0$.
* `ProbabilityTheory.lower_khinchin_sphere_hybrid`: universal spherical--Gaussian lower Khinchin
  inequality with constant $77 / 100$ for all $d \ge 2$ and $q > 0$.
* `ProbabilityTheory.lower_khinchin_sphere`: pure-spherical specialization for independent uniform
  random vectors on $S(E)$.
* `ProbabilityTheory.lower_khinchin_dim_one_sharpness`: explicit $d = 1$ Rademacher counterexample
  with $n = 2$, $a_1 = a_2 = 1/\sqrt{2}$, achieving $1/\sqrt{2} < 77/100$.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Planar Shifted Radial First-Moment Lower Bound -/

section PlanarShiftedFirstMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise symmetry of the Euclidean norm for unit vectors: for any $e, \xi \in S(E)$ and
$r \in \mathbb{R}$, $\|r e + \xi\| = \|e + r \xi\|$. -/
private lemma norm_smul_add_eq_add_smul_of_mem_sphere (e ξ : sphere (0 : E) 1) (r : ℝ) :
    ‖r • (e : E) + (ξ : E)‖ = ‖(e : E) + r • (ξ : E)‖ := by
  have hsq : ‖r • (e : E) + (ξ : E)‖ ^ 2 = ‖(e : E) + r • (ξ : E)‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs, mul_one,
      real_inner_smul_right, real_inner_comm]
    ring
  nlinarith [norm_nonneg (r • (e : E) + (ξ : E)), norm_nonneg ((e : E) + r • (ξ : E))]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `finrank ℝ E = 2`, `δ > 0`, and `x : E`, `Δ (regRadialPow 1 δ) x` is uniformly bounded
between `0` and `2 * δ ^ (-(1 / 2 : ℝ))`. -/
private lemma laplacian_regRadialPow_one_dim_two_bounds (hd : finrank ℝ E = 2) {δ : ℝ}
    (hδ : 0 < δ) (x : E) :
    0 ≤ Δ (regRadialPow 1 δ : E → ℝ) x ∧
      Δ (regRadialPow 1 δ : E → ℝ) x ≤ 2 * δ ^ (-(1 / 2 : ℝ)) := by
  have hw : 0 < ‖x‖ ^ 2 + δ := by positivity
  have hlap : Δ (regRadialPow 1 δ : E → ℝ) x =
      (‖x‖ ^ 2 + δ) ^ (-(3 / 2 : ℝ)) * (‖x‖ ^ 2 + 2 * δ) := by
    rw [laplacian_regRadialPow 1 hδ x, hd]
    norm_num
  rw [hlap]
  refine ⟨by positivity, ?_⟩
  have hnum : ‖x‖ ^ 2 + 2 * δ ≤ 2 * (‖x‖ ^ 2 + δ) := by linarith [sq_nonneg ‖x‖]
  have hmul : (‖x‖ ^ 2 + δ) ^ (-(3 / 2 : ℝ)) * (‖x‖ ^ 2 + δ) =
      (‖x‖ ^ 2 + δ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add_one hw.ne']
    congr 1; norm_num
  have hdec : (‖x‖ ^ 2 + δ) ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hδ (by linarith [sq_nonneg ‖x‖]) (by norm_num)
  calc (‖x‖ ^ 2 + δ) ^ (-(3 / 2 : ℝ)) * (‖x‖ ^ 2 + 2 * δ)
      ≤ (‖x‖ ^ 2 + δ) ^ (-(3 / 2 : ℝ)) * (2 * (‖x‖ ^ 2 + δ)) := by gcongr
    _ = 2 * ((‖x‖ ^ 2 + δ) ^ (-(3 / 2 : ℝ)) * (‖x‖ ^ 2 + δ)) := by ring
    _ = 2 * (‖x‖ ^ 2 + δ) ^ (-(1 / 2 : ℝ)) := by rw [hmul]
    _ ≤ 2 * δ ^ (-(1 / 2 : ℝ)) := by gcongr

omit [MeasurableSpace E] [BorelSpace E] in
/-- In dimension $2$, `Δ² (regRadialPow 1 δ) y ≥ 0` whenever `8 * δ ^ 2 ≤ ‖y‖ ^ 4`. -/
private lemma biharmonic_regRadialPow_one_dim_two_nonneg (hd : finrank ℝ E = 2) {δ : ℝ}
    (hδ : 0 < δ) {y : E} (hy : 8 * δ ^ 2 ≤ ‖y‖ ^ 4) :
    0 ≤ Δ (Δ (regRadialPow 1 δ : E → ℝ)) y := by
  have hw : 0 < ‖y‖ ^ 2 + δ := by positivity
  rw [laplacian_laplacian_regRadialPow 1 hδ y, hd]
  have hrew : (1 : ℝ) * (1 - 2) * (‖y‖ ^ 2 + δ) ^ ((1 - 8) / 2 : ℝ) *
      ((1 + (2 : ℕ) - 2) * (1 + (2 : ℕ) - 4) * ‖y‖ ^ 4 +
        2 * ((2 : ℕ) + 2) * (1 + (2 : ℕ) - 4) * δ * ‖y‖ ^ 2 +
        (2 : ℕ) * ((2 : ℕ) + 2) * δ ^ 2) =
      (‖y‖ ^ 2 + δ) ^ (-(7 / 2 : ℝ)) * (‖y‖ ^ 4 + 8 * δ * ‖y‖ ^ 2 - 8 * δ ^ 2) := by
    norm_num
    ring
  rw [hrew]
  refine mul_nonneg (Real.rpow_nonneg hw.le _) ?_
  nlinarith [sq_nonneg ‖y‖]

/-- Linear lower bound `1 + (1 / 4) * u ≤ shiftedSphereMoment (e : E) 1 u` for `u ∈ (0, 1)` in
dimension $2$, obtained by regularizing `‖·‖` to `regRadialPow 1 δ`, showing convexity on
`[0, u]` for small `δ > 0`, and sending `δ → 0⁺`. -/
private lemma planarShiftedFirstMoment_ge_linear_Ioo (hd : finrank ℝ E = 2) (e : sphere (0 : E) 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    1 + (1 / 4 : ℝ) * u ≤ shiftedSphereMoment (e : E) 1 u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hsqrt_lt : Real.sqrt u < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hu1
  have hgap : 0 < 1 - Real.sqrt u := sub_pos.mpr hsqrt_lt
  set δ₀ : ℝ := (1 - Real.sqrt u) ^ 2 / 3
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hreg_bound : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      (1 + δ) ^ (1 / 2 : ℝ) +
          (1 / 4 : ℝ) * ((1 + δ) ^ (-(3 / 2 : ℝ)) * (1 + 2 * δ)) * u ≤
        shiftedSphereRegMoment (e : E) 1 δ u := by
    intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have h8δ : 8 * δ ^ 2 ≤ (1 - Real.sqrt u) ^ 4 := by
      have h1 : 3 * δ ≤ (1 - Real.sqrt u) ^ 2 := by dsimp only [δ₀] at hδ; linarith [hδ.2]
      have h2 : 9 * δ ^ 2 ≤ (1 - Real.sqrt u) ^ 4 := by nlinarith [sq_nonneg (1 - Real.sqrt u)]
      nlinarith [sq_nonneg δ]
    set g : ℝ → ℝ := shiftedSphereRegMoment (e : E) 1 δ
    have hΨ4 : ContDiff ℝ 4 (regRadialPow 1 δ : E → ℝ) := contDiff_regRadialPow 1 hδ_pos
    have hΨ2 : ContDiff ℝ 2 (regRadialPow 1 δ : E → ℝ) := contDiff_regRadialPow 1 hδ_pos
    have hg_eq : g = fun s ↦ ∫ ξ : sphere (0 : E) 1,
        regRadialPow 1 δ ((e : E) + Real.sqrt s • (ξ : E)) ∂uniformSphereMeasure E :=
      funext (shiftedSphereRegMoment_eq_integral_regRadialPow (e : E) 1 δ)
    have hderiv1 : ∀ t > 0, HasDerivAt g ((1 / 4 : ℝ) *
        ∫ x, Δ (regRadialPow 1 δ : E → ℝ) ((e : E) + Real.sqrt t • x)
          ∂uniformBallMeasure (0 : E) 1) t := fun t ht ↦ by
      rw [hg_eq]
      have h := hasDerivAt_integral_uniformSphereMeasure_shift_sqrt hΨ2 (e : E) ht
      rw [hd] at h
      simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using h
    have hderiv2 : ∀ t > 0, HasDerivAt (deriv g) ((1 / 8 : ℝ) *
        ∫ r in Ioo (0 : ℝ) 1, r ^ 3 *
          ∫ x, Δ (Δ (regRadialPow 1 δ : E → ℝ)) ((e : E) + (r * Real.sqrt t) • x)
            ∂uniformBallMeasure (0 : E) 1) t := fun t ht ↦ by
      rw [hg_eq]
      have h := hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt hΨ4 (e : E) ht
      rw [hd] at h
      simpa only [Nat.cast_ofNat, show (4 : ℝ) * 2 = 8 by norm_num,
        show (2 : ℕ) + 1 = 3 by norm_num] using h
    have hmono_deriv : MonotoneOn (deriv g) (Ioo 0 u) := by
      have hdiff_on : DifferentiableOn ℝ (deriv g) (Ioo 0 u) :=
        fun t ht ↦ (hderiv2 t ht.1).differentiableAt.differentiableWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 u) hdiff_on.continuousOn
        (by rw [interior_Ioo]; exact hdiff_on) ?_
      · intro t ht
        rw [interior_Ioo] at ht
        rw [(hderiv2 t ht.1).deriv]
        refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_)
        refine mul_nonneg (pow_nonneg hr.1.le 3) (integral_nonneg_of_ae ?_)
        filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) one_pos] with x hx
        have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hshift : ‖(r * Real.sqrt t) • x‖ ≤ Real.sqrt u := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.sqrt_nonneg _))]
          have hst : Real.sqrt t ≤ Real.sqrt u := Real.sqrt_le_sqrt ht.2.le
          calc r * Real.sqrt t * ‖x‖
              ≤ 1 * Real.sqrt u * 1 := by gcongr; exact hr.2.le
            _ = Real.sqrt u := by ring
        have hnorm_ge : 1 - Real.sqrt u ≤ ‖(e : E) + (r * Real.sqrt t) • x‖ := by
          have htri : ‖(e : E)‖ ≤
              ‖(e : E) + (r * Real.sqrt t) • x‖ + ‖-((r * Real.sqrt t) • x)‖ := by
            simpa only [add_neg_cancel_right] using
              norm_add_le ((e : E) + (r * Real.sqrt t) • x) (-((r * Real.sqrt t) • x))
          rw [norm_eq_of_mem_sphere e, norm_neg] at htri
          linarith
        have hpow4 : (1 - Real.sqrt u) ^ 4 ≤ ‖(e : E) + (r * Real.sqrt t) • x‖ ^ 4 :=
          pow_le_pow_left₀ hgap.le hnorm_ge 4
        exact biharmonic_regRadialPow_one_dim_two_nonneg hd hδ_pos (h8δ.trans hpow4)
    have hlap_cont : Continuous (Δ (regRadialPow 1 δ : E → ℝ)) := by
      have heq : (Δ (regRadialPow 1 δ : E → ℝ)) =
          fun y : E ↦ (‖y‖ ^ 2 + δ) ^ (-(3 / 2 : ℝ)) * (‖y‖ ^ 2 + 2 * δ) := by
        funext y; rw [laplacian_regRadialPow 1 hδ_pos y, hd]; norm_num
      rw [heq]
      refine ((continuous_norm.pow 2 |>.add continuous_const).rpow_const fun y ↦
        Or.inl (by positivity : ‖y‖ ^ 2 + δ ≠ 0)).mul
        ((continuous_norm.pow 2).add continuous_const)
    set c : ℝ := (1 / 4 : ℝ) * ((1 + δ) ^ (-(3 / 2 : ℝ)) * (1 + 2 * δ))
    have hlap_e : Δ (regRadialPow 1 δ : E → ℝ) (e : E) =
        (1 + δ) ^ (-(3 / 2 : ℝ)) * (1 + 2 * δ) := by
      rw [laplacian_regRadialPow 1 hδ_pos (e : E), hd, norm_eq_of_mem_sphere e]
      norm_num
    have htend_deriv : Tendsto (deriv g) (𝓝[>] 0) (𝓝 c) := by
      have heq_f : deriv g =ᶠ[𝓝[>] 0] fun t ↦ (1 / 4 : ℝ) *
          ∫ x, Δ (regRadialPow 1 δ : E → ℝ) ((e : E) + Real.sqrt t • x)
            ∂uniformBallMeasure (0 : E) 1 :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hderiv1 t ht).deriv
      have hdom : Tendsto (fun t ↦ ∫ x, Δ (regRadialPow 1 δ : E → ℝ) ((e : E) + Real.sqrt t • x)
            ∂uniformBallMeasure (0 : E) 1)
          (𝓝[>] 0) (𝓝 (∫ _x, Δ (regRadialPow 1 δ : E → ℝ) (e : E)
            ∂uniformBallMeasure (0 : E) 1)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (bound := fun _ ↦ 2 * δ ^ (-(1 / 2 : ℝ)))
          (Eventually.of_forall fun t ↦
            (hlap_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
              |>.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
            have hb := laplacian_regRadialPow_one_dim_two_bounds hd hδ_pos
              ((e : E) + Real.sqrt t • x)
            rw [Real.norm_of_nonneg hb.1]
            exact hb.2)
          (integrable_const _)
          (ae_of_all _ fun x ↦ by
            have ht0 : Tendsto (fun t : ℝ ↦ (e : E) + Real.sqrt t • x) (𝓝[>] 0) (𝓝 (e : E)) := by
              have h1 : Tendsto (fun t : ℝ ↦ (e : E) + Real.sqrt t • x) (𝓝 0)
                  (𝓝 ((e : E) + Real.sqrt 0 • x)) :=
                (continuous_const.add (Real.continuous_sqrt.smul continuous_const)).tendsto 0
              simp only [Real.sqrt_zero, zero_smul, add_zero] at h1
              exact h1.mono_left nhdsWithin_le_nhds
            exact (hlap_cont.tendsto (e : E)).comp ht0)
      have hconst : ∫ _x, Δ (regRadialPow 1 δ : E → ℝ) (e : E) ∂uniformBallMeasure (0 : E) 1 =
          (1 + δ) ^ (-(3 / 2 : ℝ)) * (1 + 2 * δ) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hlap_e]
      rw [hconst] at hdom
      exact (hdom.const_mul (1 / 4 : ℝ)).congr' heq_f.symm
    have hderiv_ge : ∀ t ∈ Ioo 0 u, c ≤ deriv g t := fun t ht ↦ by
      refine le_of_tendsto htend_deriv ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      exact hmono_deriv ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
    have hmono_sub : MonotoneOn (fun t ↦ g t - c * t) (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (((continuousOn_shiftedSphereRegMoment (e : E) 1 hδ_pos).mono Icc_subset_Ici_self).sub
          (continuous_const.mul continuous_id).continuousOn) ?_ ?_
      · rw [interior_Icc]
        intro t ht
        exact ((hderiv1 t ht.1).fun_sub ((hasDerivAt_id' t).const_mul c)).differentiableAt
          |>.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hsub : HasDerivAt (fun s ↦ g s - c * s) (deriv g t - c) t := by
          have hg' : HasDerivAt g (deriv g t) t :=
            (hderiv1 t ht.1).differentiableAt.hasDerivAt
          simpa only [mul_one] using hg'.fun_sub ((hasDerivAt_id' t).const_mul c)
        rw [hsub.deriv]
        linarith [hderiv_ge t ht]
    have h0u := hmono_sub (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0.le
    have hg0 : g 0 = (1 + δ) ^ (1 / 2 : ℝ) := by
      simp [g, norm_eq_of_mem_sphere e]
    dsimp only at h0u
    rw [hg0, mul_zero, sub_zero] at h0u
    linarith
  have htend_lhs : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ (1 / 2 : ℝ) +
        (1 / 4 : ℝ) * ((1 + δ) ^ (-(3 / 2 : ℝ)) * (1 + 2 * δ)) * u)
      (𝓝[>] 0) (𝓝 (1 + (1 / 4 : ℝ) * u)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 ((1 + 0) ^ (1 / 2 : ℝ))) :=
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).tendsto
    have h2 : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ (-(3 / 2 : ℝ)) * (1 + 2 * δ))
        (𝓝 0) (𝓝 ((1 + 0) ^ (-(3 / 2 : ℝ)) * (1 + 2 * 0))) :=
      (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).mul
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).tendsto
    have hcomb := (h1.add ((h2.const_mul (1 / 4 : ℝ)).mul_const u)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [add_zero, mul_zero, Real.one_rpow, mul_one] using hcomb
  exact le_of_tendsto_of_tendsto htend_lhs
    (tendsto_shiftedSphereRegMoment_nhdsGT_zero (e : E) zero_le_one u)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₀_pos) hreg_bound)

/-- Linear lower bound `1 + (1 / 4) * u ≤ shiftedSphereMoment (e : E) 1 u` for all `u ∈ [0, 1]`
in dimension $2$. -/
private lemma planarShiftedFirstMoment_ge_linear_Icc (hd : finrank ℝ E = 2) (e : sphere (0 : E) 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 + (1 / 4 : ℝ) * u ≤ shiftedSphereMoment (e : E) 1 u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rcases eq_or_lt_of_le hu0 with rfl | hu0'
  · simp [norm_eq_of_mem_sphere e]
  rcases eq_or_lt_of_le hu1 with rfl | hu1'
  · have hlhs : Tendsto (fun s : ℝ ↦ 1 + (1 / 4 : ℝ) * s) (𝓝[<] 1) (𝓝 (1 + (1 / 4 : ℝ) * 1)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    have hrhs : Tendsto (shiftedSphereMoment (e : E) 1) (𝓝[<] 1)
        (𝓝 (shiftedSphereMoment (e : E) 1 1)) :=
      ((continuous_shiftedSphereMoment (e : E) zero_le_one).tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact planarShiftedFirstMoment_ge_linear_Ioo hd e hs.1 hs.2
  · exact planarShiftedFirstMoment_ge_linear_Ioo hd e hu0' hu1'

/-- **Planar shifted radial first-moment quadratic lower bound.** Let $E$ be a two-dimensional
real inner product space and $e \in S(E)$. Then for every $u \ge 0$,
$1 + \frac{1}{4} u - \frac{37}{10000} u^2 \le
\int_{S(E)} \|e + \sqrt{u}\,\xi\|\,\mathrm{d}\mu_{S(E)}(\xi)$. -/
theorem planarShiftedFirstMoment_ge_quadratic (hd : finrank ℝ E = 2) (e : sphere (0 : E) 1)
    {u : ℝ} (hu : 0 ≤ u) :
    1 + (1 / 4 : ℝ) * u - (37 / 10000 : ℝ) * u ^ 2 ≤
      ∫ ξ : sphere (0 : E) 1, ‖(e : E) + Real.sqrt u • (ξ : E)‖ ∂uniformSphereMeasure E := by
  have hmoment : ∫ ξ : sphere (0 : E) 1, ‖(e : E) + Real.sqrt u • (ξ : E)‖ ∂uniformSphereMeasure E =
      shiftedSphereMoment (e : E) 1 u := by
    simp_rw [shiftedSphereMoment_def, Real.rpow_one]
  rw [hmoment]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlin := planarShiftedFirstMoment_ge_linear_Icc hd e hu hu1
    nlinarith [sq_nonneg u]
  · set r : ℝ := Real.sqrt u
    have hr1 : 1 < r := by rw [Real.lt_sqrt zero_le_one]; simpa using hu1
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hr2 : r ^ 2 = u := Real.sq_sqrt hu
    have hinv_le : r⁻¹ ^ 2 ≤ 1 := by
      have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
      nlinarith [inv_pos.mpr hr0]
    have hscale : shiftedSphereMoment (e : E) 1 u =
        r * shiftedSphereMoment (e : E) 1 (r⁻¹ ^ 2) := by
      simp_rw [shiftedSphereMoment_def, Real.rpow_one, Real.sqrt_sq (inv_pos.mpr hr0).le]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have hfactor : (e : E) + r • (ξ : E) = r • (r⁻¹ • (e : E) + (ξ : E)) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      rw [hfactor, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_smul_add_eq_add_smul_of_mem_sphere e ξ r⁻¹]
    have hlin := planarShiftedFirstMoment_ge_linear_Icc hd e (sq_nonneg r⁻¹) hinv_le
    have hstep1 : r + 1 / (4 * r) ≤ shiftedSphereMoment (e : E) 1 u := by
      rw [hscale]
      have hmul : r * (1 + (1 / 4 : ℝ) * r⁻¹ ^ 2) ≤ r * shiftedSphereMoment (e : E) 1 (r⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hlin hr0.le
      have halg : r * (1 + (1 / 4 : ℝ) * r⁻¹ ^ 2) = r + 1 / (4 * r) := by
        field_simp [hr0.ne']
      linarith
    have hpoly : 1 + (1 / 4 : ℝ) * u - (37 / 10000 : ℝ) * u ^ 2 ≤ r + 1 / (4 * r) := by
      rw [← hr2]
      set t : ℝ := r - 1
      have ht : 0 ≤ t := by dsimp only [t]; linarith
      have hnum_nonneg : 0 ≤ 37 * r ^ 5 - 2500 * r ^ 3 + 10000 * r ^ 2 - 10000 * r + 2500 := by
        have hdecomp : 37 * r ^ 5 - 2500 * r ^ 3 + 10000 * r ^ 2 - 10000 * r + 2500 =
            (t - 189 / 58) ^ 2 * (37 * t ^ 3 + (12358 / 29) * t ^ 2 +
              (855651 / 3364) * t + 263641 / 97556) +
              (19394985 / 11316496) * t + 2725080047 / 328178384 := by
          dsimp only [t]; ring
        rw [hdecomp]
        positivity
      have hdiff : r + 1 / (4 * r) - (1 + (1 / 4 : ℝ) * r ^ 2 - (37 / 10000 : ℝ) * (r ^ 2) ^ 2) =
          (37 * r ^ 5 - 2500 * r ^ 3 + 10000 * r ^ 2 - 10000 * r + 2500) / (10000 * r) := by
        field_simp [hr0.ne']; ring
      have hge : 0 ≤ r + 1 / (4 * r) -
          (1 + (1 / 4 : ℝ) * r ^ 2 - (37 / 10000 : ℝ) * (r ^ 2) ^ 2) := by
        rw [hdiff]; exact div_nonneg hnum_nonneg (by positivity)
      linarith
    exact hpoly.trans hstep1

end PlanarShiftedFirstMoment

/-! ### 2. Reduction from $q > 0$ to $q = 1$ and High-Dimensional Case $d \ge 3$ -/

section LowerKhinchinHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Step 1 of the universal lower Khinchin inequality: if $\mathbb{E}\|S\|^2 = 1$ and
$\mathbb{E}\|S\| \ge \sqrt{77 / 100}$, then $\mathbb{E}\|S\|^q \ge 77 / 100$ for every $q > 0$. -/
private lemma rpow_ge_77_div_100_of_norm_ge_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → E} {q : ℝ} (hq : 0 < q)
    (hS_int : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω ↦ ‖S ω‖ ^ r) P)
    (hS2 : ∫ ω, ‖S ω‖ ^ 2 ∂P = 1) (hS1 : Real.sqrt (77 / 100) ≤ ∫ ω, ‖S ω‖ ∂P) :
    (77 / 100 : ℝ) ≤ ∫ ω, ‖S ω‖ ^ q ∂P := by
  have hS1_int : Integrable (fun ω ↦ ‖S ω‖) P := by
    simpa only [Real.rpow_one] using hS_int 1 zero_le_one
  have hS2_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P := by
    simpa only [Real.rpow_two] using hS_int 2 zero_le_two
  rcases le_or_gt 2 q with hq2 | hq_lt2
  · have hq2_half : 1 ≤ q / 2 := by linarith
    have hcomp : (fun ω ↦ (‖S ω‖ ^ 2) ^ (q / 2)) = fun ω ↦ ‖S ω‖ ^ q := by
      funext ω
      rw [← Real.rpow_natCast ‖S ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hjensen := (convexOn_rpow hq2_half).map_integral_le
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ q / 2)).continuousOn
      isClosed_Ici (ae_of_all _ fun ω ↦ Set.mem_Ici.mpr (sq_nonneg ‖S ω‖))
      hS2_int (by simpa only [Function.comp_def, hcomp] using hS_int q hq.le)
    rw [hS2, Real.one_rpow, hcomp] at hjensen
    linarith
  · rcases le_or_gt 1 q with hq1 | hq_lt1
    · have hjensen := (convexOn_rpow hq1).map_integral_le
        (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).continuousOn
        isClosed_Ici (ae_of_all _ fun ω ↦ Set.mem_Ici.mpr (norm_nonneg (S ω)))
        hS1_int (hS_int q hq.le)
      have hpow1 : (77 / 100 : ℝ) ≤ (Real.sqrt (77 / 100)) ^ q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 77 / 100),
          show (1 / 2 : ℝ) * q = q / 2 by ring]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (by norm_num : (0 : ℝ) < 77 / 100) (by norm_num) (by linarith : q / 2 ≤ 1)
      have hpow2 : (Real.sqrt (77 / 100)) ^ q ≤ (∫ ω, ‖S ω‖ ∂P) ^ q :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hS1 hq.le
      exact hpow1.trans (hpow2.trans hjensen)
    · set Iq : ℝ := ∫ ω, ‖S ω‖ ^ q ∂P
      have hIq_nn : 0 ≤ Iq := integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hIq_pos : 0 < Iq := by
        refine lt_of_le_of_ne hIq_nn ?_
        intro hzero
        have hae_q : (fun ω ↦ ‖S ω‖ ^ q) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (hS_int q hq.le)).mp hzero.symm
        have hae_sq : (fun ω ↦ ‖S ω‖ ^ 2) =ᵐ[P] 0 := by
          filter_upwards [hae_q] with ω hω
          dsimp only [Pi.zero_apply] at hω ⊢
          have hn : ‖S ω‖ = 0 := by
            by_contra hne
            exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) q).ne' hω
          simp [hn]
        have h0 : ∫ ω, ‖S ω‖ ^ 2 ∂P = 0 := by
          simp [integral_congr_ae hae_sq]
        linarith [hS2]
      set w₁ : ℝ := 1 / (2 - q)
      set w₂ : ℝ := (1 - q) / (2 - q)
      have h2q : 0 < 2 - q := by linarith
      have hw1 : 0 ≤ w₁ := by positivity
      have hw2 : 0 ≤ w₂ := by positivity
      have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [h2q.ne']; ring
      have hpt : ∀ ω : Ω, ‖S ω‖ / Iq ^ w₁ ≤ w₁ * (‖S ω‖ ^ q / Iq) + w₂ * ‖S ω‖ ^ 2 := by
        intro ω
        have hprod : ‖S ω‖ / Iq ^ w₁ = (‖S ω‖ ^ q / Iq) ^ w₁ * (‖S ω‖ ^ 2) ^ w₂ := by
          rcases eq_or_lt_of_le (norm_nonneg (S ω)) with hn | hn
          · rw [← hn, zero_div, Real.zero_rpow hq.ne', zero_div,
              Real.zero_rpow (by positivity : w₁ ≠ 0), zero_mul]
          · rw [Real.div_rpow (Real.rpow_nonneg hn.le q) hIq_pos.le,
              ← Real.rpow_mul hn.le, ← Real.rpow_natCast ‖S ω‖ 2, ← Real.rpow_mul hn.le,
              div_mul_eq_mul_div, ← Real.rpow_add hn]
            congr 1
            have hexp : q * w₁ + ((2 : ℕ) : ℝ) * w₂ = 1 := by
              dsimp only [w₁, w₂]; push_cast; field_simp [h2q.ne']; ring
            rw [hexp, Real.rpow_one]
        rw [hprod]
        exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2
          (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hIq_pos.le) (sq_nonneg _) hw
      have hmono : ∫ ω, ‖S ω‖ / Iq ^ w₁ ∂P ≤
          ∫ ω, (w₁ * (‖S ω‖ ^ q / Iq) + w₂ * ‖S ω‖ ^ 2) ∂P :=
        integral_mono (hS1_int.div_const _)
          ((((hS_int q hq.le).div_const Iq).const_mul w₁).add (hS2_int.const_mul w₂)) hpt
      have hrhs_eq : ∫ ω, (w₁ * (‖S ω‖ ^ q / Iq) + w₂ * ‖S ω‖ ^ 2) ∂P = 1 := by
        rw [integral_add (((hS_int q hq.le).div_const Iq).const_mul w₁) (hS2_int.const_mul w₂),
          integral_const_mul, integral_const_mul, integral_div, hS2, mul_one,
          div_self hIq_pos.ne', mul_one, hw]
      rw [integral_div, hrhs_eq, div_le_one (Real.rpow_pos_of_pos hIq_pos w₁)] at hmono
      have hpow_le : (∫ ω, ‖S ω‖ ∂P) ^ (2 - q) ≤ Iq := by
        calc (∫ ω, ‖S ω‖ ∂P) ^ (2 - q)
            ≤ (Iq ^ w₁) ^ (2 - q) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hmono h2q.le
          _ = Iq ^ (w₁ * (2 - q)) := (Real.rpow_mul hIq_pos.le w₁ (2 - q)).symm
          _ = Iq := by
              dsimp only [w₁]; rw [one_div_mul_cancel h2q.ne', Real.rpow_one]
      have hconst_le : (77 / 100 : ℝ) ≤ (Real.sqrt (77 / 100)) ^ (2 - q) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 77 / 100),
          show (1 / 2 : ℝ) * (2 - q) = (2 - q) / 2 by ring]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (by norm_num : (0 : ℝ) < 77 / 100) (by norm_num) (by linarith : (2 - q) / 2 ≤ 1)
      exact hconst_le.trans
        ((Real.rpow_le_rpow (Real.sqrt_nonneg _) hS1 h2q.le).trans hpow_le)

/-- Step 2 of the universal lower Khinchin inequality: for $d \ge 3$,
$\sqrt{77 / 100} \le \int_E \|z\|\,\mathrm{d}\gamma_{S(E)}(z)$. -/
private lemma sqrt_77_div_100_le_integral_norm_isotropicSphereGaussian (hd : 3 ≤ finrank ℝ E) :
    Real.sqrt (77 / 100) ≤ ∫ z : E, ‖z‖ ∂isotropicSphereGaussian E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hd_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hint := integral_rpow_norm_isotropicSphereGaussian (E := E) (q := 1) (by linarith)
  simp only [Real.rpow_one] at hint
  rw [hint]
  rcases eq_or_lt_of_le hd with hd3 | hd4
  · rw [← hd3]
    have hG2 : Real.Gamma (((3 : ℕ) + (1 : ℝ)) / 2) = 1 := by
      rw [show ((3 : ℕ) + (1 : ℝ)) / 2 = 2 by norm_num,
        show (2 : ℝ) = ((1 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG32 : Real.Gamma ((3 : ℕ) / (2 : ℝ)) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    rw [hG2, hG32, mul_one, ← Real.sqrt_eq_rpow]
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have h8 : 77 / 100 ≤ 8 / (3 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hsq : Real.sqrt (2 / ((3 : ℕ) : ℝ)) / ((1 / 2 : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (8 / (3 * Real.pi)) := by
      have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hnum : (2 : ℝ) * Real.sqrt (2 / 3) = Real.sqrt (8 / 3) := by
        calc (2 : ℝ) * Real.sqrt (2 / 3)
            = Real.sqrt 4 * Real.sqrt (2 / 3) := by rw [hsqrt4]
          _ = Real.sqrt (4 * (2 / 3)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (8 / 3) := by norm_num
      calc Real.sqrt (2 / ((3 : ℕ) : ℝ)) / ((1 / 2 : ℝ) * Real.sqrt Real.pi)
          = (2 * Real.sqrt (2 / 3)) / Real.sqrt Real.pi := by push_cast; ring
        _ = Real.sqrt (8 / 3) / Real.sqrt Real.pi := by rw [hnum]
        _ = Real.sqrt (8 / 3 / Real.pi) := (Real.sqrt_div (by norm_num) _).symm
        _ = Real.sqrt (8 / (3 * Real.pi)) := by congr 1; ring
    rw [hsq]
    exact Real.sqrt_le_sqrt h8
  · have hd4' : (4 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hd4
    set d : ℝ := (finrank ℝ E : ℝ)
    have hwendel := Real.rpow_div_le_Gamma_add_div_rpow_mul_Gamma
      (x := d / 2) (s := 1 / 2) (by positivity) (by norm_num) (by norm_num)
    have hlhs : ((d / 2) / (d / 2 + 1 / 2)) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (d / (d + 1)) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      congr 1; field_simp
    have hrhs : Real.Gamma (d / 2 + 1 / 2) / ((d / 2) ^ (1 / 2 : ℝ) * Real.Gamma (d / 2)) =
        (2 / d) ^ (1 / 2 : ℝ) * Real.Gamma ((d + 1) / 2) / Real.Gamma (d / 2) := by
      have hinv : (2 / d) ^ (1 / 2 : ℝ) = ((d / 2) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [hinv, show d / 2 + 1 / 2 = (d + 1) / 2 by ring]
      ring
    rw [hlhs, hrhs] at hwendel
    have hratio : (77 / 100 : ℝ) ≤ d / (d + 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact (Real.sqrt_le_sqrt hratio).trans hwendel

/-! ### 3. Planar ($d = 2$) Large-Weight Subcase -/

/-- Pointwise quadratic lower bound for the inner spherical integral in dimension $2$. -/
private lemma planar_inner_sphere_ge_quadratic (hd : finrank ℝ E = 2) {a : ℝ} (ha : a ≠ 0)
    (w : E) :
    |a| * (1 + (1 / 4 : ℝ) * (‖w‖ ^ 2 / a ^ 2) - (37 / 10000 : ℝ) * (‖w‖ ^ 4 / a ^ 4)) ≤
      ∫ x : E, ‖w + a • x‖ ∂uniformSphereAmbientMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hcont : Continuous fun x : E ↦ ‖w + a • x‖ :=
    continuous_norm.comp (continuous_const.add (continuous_const.smul continuous_id))
  rw [uniformSphereAmbientMeasure_def,
    integral_map measurable_subtypeVal.aemeasurable hcont.aestronglyMeasurable]
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [norm_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 4 ≠ 0), zero_div,
      mul_zero, add_zero, sub_zero, mul_one, zero_add]
    have hpt : (fun ξ : sphere (0 : E) 1 ↦ ‖a • (ξ : E)‖) = fun _ ↦ |a| := by
      funext ξ; rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_eq_abs]
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    set v : E := a⁻¹ • w
    have hv_ne : v ≠ 0 := smul_ne_zero (inv_ne_zero ha) hw
    have hv_norm : ‖v‖ = ‖w‖ / |a| := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e : sphere (0 : E) 1 :=
      ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])⟩
    set u : ℝ := ‖w‖ ^ 2 / a ^ 2
    have hu : 0 ≤ u := by positivity
    have hsqrt_u : Real.sqrt u = ‖v‖ := by
      rw [hv_norm, show u = (‖w‖ / |a|) ^ 2 by dsimp only [u]; rw [div_pow, sq_abs],
        Real.sqrt_sq (div_nonneg (norm_nonneg w) ha_pos.le)]
    have heq : (∫ ξ : sphere (0 : E) 1, ‖w + a • (ξ : E)‖ ∂uniformSphereMeasure E) =
        |a| * ∫ ξ : sphere (0 : E) 1, ‖(e : E) + Real.sqrt u • (ξ : E)‖
          ∂uniformSphereMeasure E := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have hfac : w + a • (ξ : E) = a • (v + (ξ : E)) := by
        dsimp only [v]; rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
      have hv_eq : v = Real.sqrt u • (e : E) := by
        rw [hsqrt_u]
        change v = ‖v‖ • (‖v‖⁻¹ • v)
        rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [hfac, norm_smul, Real.norm_eq_abs, hv_eq,
        norm_smul_add_eq_add_smul_of_mem_sphere e ξ (Real.sqrt u)]
    rw [heq]
    have hq := planarShiftedFirstMoment_ge_quadratic hd e hu
    have hu2 : u ^ 2 = ‖w‖ ^ 4 / a ^ 4 := by dsimp only [u]; ring
    rw [← hu2]
    exact mul_le_mul_of_nonneg_left hq ha_pos.le

/-- Subcase 3a of the universal lower Khinchin inequality ($d = 2$, $q = 1$, $\sum a_i^2 = 1$,
and some spherical coordinate carries weight $|a_j| \ge 1 / \sqrt{2}$). -/
private lemma lower_khinchin_planar_large_weight {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : finrank ℝ E = 2) {X : Fin n → Ω → E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) {j : Fin n}
    (hXj : HasLaw (X j) (uniformSphereAmbientMeasure E) P) (haj : 1 / Real.sqrt 2 ≤ |a j|) :
    Real.sqrt (77 / 100) ≤ ∫ ω, ‖∑ i, a i • X i ω‖ ∂P := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have haj_pos : 0 < |a j| := lt_of_lt_of_le (by positivity) haj
  have haj_ne : a j ≠ 0 := abs_pos.mp haj_pos
  have haj_sq_ge : 1 / 2 ≤ a j ^ 2 := by
    have h := mul_self_le_mul_self (by positivity) haj
    rw [← sq, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two, sq_abs] at h
    exact h
  have haj_sq_le : a j ^ 2 ≤ 1 := by
    calc a j ^ 2 ≤ ∑ i, a i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i)) (Finset.mem_univ j)
      _ = 1 := ha
  let S : Finset (Fin n) := Finset.univ.erase j
  let W : Ω → E := fun ω ↦ ∑ k : S, a k.val • X k.val ω
  have hS_sum_sq : ∑ k : S, a k.val ^ 2 = 1 - a j ^ 2 := by
    have h1 : ∑ k : S, a k.val ^ 2 = ∑ k ∈ S, a k ^ 2 := Finset.sum_coe_sort S fun k ↦ a k ^ 2
    rw [h1, Finset.sum_erase_eq_sub (Finset.mem_univ j), ha]
  have hS_split : ∀ ω : Ω, ∑ i, a i • X i ω = W ω + a j • X j ω := fun ω ↦ by
    have h1 : W ω = ∑ k ∈ S, a k • X k ω := Finset.sum_coe_sort S fun k ↦ a k • X k ω
    rw [h1, add_comm, ← Finset.add_sum_erase Finset.univ (fun i ↦ a i • X i ω) (Finset.mem_univ j)]
  have hX_meas : ∀ i, AEMeasurable (X i) P :=
    fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable
  have hind_S : iIndepFun (fun k : S ↦ X k.val) P := hind.precomp Subtype.val_injective
  have hX_S : ∀ k : S, HasLaw (X k.val) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X k.val) (isotropicSphereGaussian E) P := fun k ↦ hX k.val
  have hW_meas : AEMeasurable W P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hX_meas k.val).const_smul (a k.val)
  have hind_WXj : IndepFun W (X j) P := by
    have hdisj : Disjoint S {j} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j _)
    have hfin := hind.indepFun_finset₀ S {j} hdisj hX_meas
    let g₁ : (S → E) → E := fun y ↦ ∑ k : S, a k.val • y k
    let j0 : ({j} : Finset (Fin n)) := ⟨j, Finset.mem_singleton_self j⟩
    let g₂ : (({j} : Finset (Fin n)) → E) → E := fun y ↦ y j0
    have hg₁ : Measurable g₁ :=
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_smul (a k.val)
    have hg₂ : Measurable g₂ := measurable_pi_apply j0
    exact hfin.comp hg₁ hg₂
  have hmap_prod : P.map (fun ω ↦ (W ω, X j ω)) =
      (P.map W).prod (uniformSphereAmbientMeasure E) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW_meas hXj.aemeasurable).mp hind_WXj, hXj.map_eq]
  have hW_int : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω ↦ ‖W ω‖ ^ r) P := fun r hr ↦
    integrable_rpow_norm_sum_smul_hybrid hX_S (fun k : S ↦ a k.val) hr
  have hW_int1 : Integrable (fun ω ↦ ‖W ω‖) P := by
    simpa only [Real.rpow_one] using hW_int 1 zero_le_one
  have hW_int2 : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P := by
    simpa only [Real.rpow_two] using hW_int 2 zero_le_two
  have hW_int4 : Integrable (fun ω ↦ ‖W ω‖ ^ 4) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      hW_int 4 (by norm_num)
  have hW2 : ∫ ω, ‖W ω‖ ^ 2 ∂P = 1 - a j ^ 2 := by
    rw [integral_norm_sq_sum_smul_hybrid (by omega) hind_S hX_S (fun k : S ↦ a k.val), hS_sum_sq]
  have hW4 : ∫ ω, ‖W ω‖ ^ 4 ∂P ≤ 2 * (1 - a j ^ 2) ^ 2 := by
    have hkk := integral_rpow_norm_sum_smul_le_isotropicSphereGaussian (by omega) hind_S hX_S
      (fun k : S ↦ a k.val) (p := 4) (by norm_num)
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hkk
    rw [hS_sum_sq, show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      integral_norm_pow_four_isotropicSphereGaussian, hd] at hkk
    norm_num at hkk
    change ∫ ω, ‖W ω‖ ^ 4 ∂P ≤ (1 - a j ^ 2) ^ 2 * 2 at hkk
    linarith
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas).mpr inferInstance
  have hnorm_prod_int : Integrable (fun p : E × E ↦ ‖p.1 + a j • p.2‖)
      ((P.map W).prod (uniformSphereAmbientMeasure E)) := by
    have hmeas_p : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 + a j • p.2‖)
        ((P.map W).prod (uniformSphereAmbientMeasure E)) :=
      (continuous_norm.comp (continuous_fst.add (continuous_const.smul continuous_snd)))
        |>.aestronglyMeasurable
    have h1 : Integrable (fun w : E ↦ ‖w‖) (P.map W) :=
      (integrable_map_measure continuous_norm.aestronglyMeasurable hW_meas).mpr hW_int1
    have h2 : Integrable (fun x : E ↦ |a j| * ‖x‖) (uniformSphereAmbientMeasure E) := by
      refine ((integrable_const (|a j| : ℝ)).congr ?_)
      filter_upwards [ae_norm_eq_one_uniformSphereAmbientMeasure (E := E)] with x hx
      rw [hx, mul_one]
    refine ((h1.comp_fst (ν := uniformSphereAmbientMeasure E)).add
      (h2.comp_snd (μ := P.map W))).mono' hmeas_p (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖p.1 + a j • p.2‖ ≤ ‖p.1‖ + ‖a j • p.2‖ := norm_add_le _ _
      _ = ‖p.1‖ + |a j| * ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hLHS_eq : ∫ ω, ‖∑ i, a i • X i ω‖ ∂P =
      ∫ w : E, (∫ x : E, ‖w + a j • x‖ ∂uniformSphereAmbientMeasure E) ∂P.map W := by
    simp_rw [hS_split]
    have hpair_meas : AEMeasurable (fun ω ↦ (W ω, X j ω)) P := hW_meas.prodMk hXj.aemeasurable
    have hcont : Continuous fun p : E × E ↦ ‖p.1 + a j • p.2‖ :=
      continuous_norm.comp (continuous_fst.add (continuous_const.smul continuous_snd))
    rw [← integral_prod _ hnorm_prod_int, ← hmap_prod,
      integral_map hpair_meas hcont.aestronglyMeasurable]
  set f_lb : E → ℝ := fun w ↦
    |a j| * (1 + (1 / 4 : ℝ) * (‖w‖ ^ 2 / a j ^ 2) - (37 / 10000 : ℝ) * (‖w‖ ^ 4 / a j ^ 4))
  have hf_lb_int : Integrable f_lb (P.map W) := by
    have hf_cont : Continuous f_lb := by
      dsimp only [f_lb]
      fun_prop
    rw [integrable_map_measure hf_cont.aestronglyMeasurable hW_meas]
    exact (((integrable_const (1 : ℝ)).add ((hW_int2.div_const (a j ^ 2)).const_mul (1 / 4))).sub
      ((hW_int4.div_const (a j ^ 4)).const_mul (37 / 10000))).const_mul |a j|
  have hlb1 : ∫ w : E, f_lb w ∂P.map W ≤ ∫ ω, ‖∑ i, a i • X i ω‖ ∂P := by
    rw [hLHS_eq]
    exact integral_mono hf_lb_int hnorm_prod_int.integral_prod_left fun w ↦
      planar_inner_sphere_ge_quadratic hd haj_ne w
  have hf_lb_eval : ∫ w : E, f_lb w ∂P.map W =
      |a j| * (1 + (1 / 4 : ℝ) * ((1 - a j ^ 2) / a j ^ 2) -
        (37 / 10000 : ℝ) * ((∫ ω, ‖W ω‖ ^ 4 ∂P) / a j ^ 4)) := by
    have hf_cont : Continuous f_lb := by dsimp only [f_lb]; fun_prop
    rw [integral_map hW_meas hf_cont.aestronglyMeasurable]
    dsimp only [f_lb]
    have hterm2 : Integrable (fun ω ↦ (1 / 4 : ℝ) * (‖W ω‖ ^ 2 / a j ^ 2)) P :=
      (hW_int2.div_const (a j ^ 2)).const_mul (1 / 4)
    have hterm4 : Integrable (fun ω ↦ (37 / 10000 : ℝ) * (‖W ω‖ ^ 4 / a j ^ 4)) P :=
      (hW_int4.div_const (a j ^ 4)).const_mul (37 / 10000)
    rw [integral_const_mul,
      integral_sub (f := fun ω ↦ 1 + (1 / 4 : ℝ) * (‖W ω‖ ^ 2 / a j ^ 2))
        ((integrable_const (1 : ℝ)).add hterm2) hterm4,
      integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) hterm2,
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_const_mul, integral_const_mul, integral_div, integral_div, hW2]
  set u₀ : ℝ := (1 - a j ^ 2) / a j ^ 2
  have hu₀_nn : 0 ≤ u₀ := div_nonneg (sub_nonneg.mpr haj_sq_le) (sq_nonneg _)
  have hu₀_le1 : u₀ ≤ 1 := by
    dsimp only [u₀]; rw [div_le_one (sq_pos_of_ne_zero haj_ne)]; linarith
  have hlb2 : |a j| * (1 + (1 / 4 : ℝ) * u₀ - (37 / 5000 : ℝ) * u₀ ^ 2) ≤
      ∫ w : E, f_lb w ∂P.map W := by
    rw [hf_lb_eval]
    refine mul_le_mul_of_nonneg_left ?_ haj_pos.le
    have h4 : (∫ ω, ‖W ω‖ ^ 4 ∂P) / a j ^ 4 ≤ 2 * u₀ ^ 2 := by
      rw [show 2 * u₀ ^ 2 = (2 * (1 - a j ^ 2) ^ 2) / a j ^ 4 by dsimp only [u₀]; ring]
      exact div_le_div_of_nonneg_right hW4 (by positivity)
    linarith
  have hnum_ge : Real.sqrt (77 / 100) ≤
      |a j| * (1 + (1 / 4 : ℝ) * u₀ - (37 / 5000 : ℝ) * u₀ ^ 2) := by
    have hfac_nn : 0 ≤ 1 + (1 / 4 : ℝ) * u₀ - (37 / 5000 : ℝ) * u₀ ^ 2 := by nlinarith
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg haj_pos.le hfac_nn, ?_⟩
    rw [mul_pow, sq_abs]
    have h1u : 1 + u₀ = (a j ^ 2)⁻¹ := by
      dsimp only [u₀]; field_simp [haj_ne]; ring
    have hgoal : (77 / 100 : ℝ) * (1 + u₀) ≤
        (1 + (1 / 4 : ℝ) * u₀ - (37 / 5000 : ℝ) * u₀ ^ 2) ^ 2 := by
      set s : ℝ := 1 - u₀
      have hs : 0 ≤ s := by dsimp only [s]; linarith
      have hid : 25000000 * ((1 + (1 / 4 : ℝ) * u₀ - (37 / 5000 : ℝ) * u₀ ^ 2) ^ 2 -
          (77 / 100 : ℝ) * (1 + u₀)) =
          101369 + 4637024 * s + 923214 * s ^ 2 + 87024 * s ^ 3 + 1369 * s ^ 4 := by
        dsimp only [s]; ring
      nlinarith [show (0 : ℝ) ≤ 101369 + 4637024 * s + 923214 * s ^ 2 +
          87024 * s ^ 3 + 1369 * s ^ 4 by positivity]
    have hmul := mul_le_mul_of_nonneg_left hgoal (sq_nonneg (a j))
    rw [show a j ^ 2 * ((77 / 100 : ℝ) * (1 + u₀)) = 77 / 100 by
      rw [h1u]; field_simp [haj_ne]] at hmul
    exact hmul
  exact hnum_ge.trans (hlb2.trans hlb1)

/-! ### 4. Planar ($d = 2$) Small-Weight Subcase via Bessel/Haagerup AM--GM -/

/-- Rotational invariance of a weighted sum of independent hybrid spherical--Gaussian vectors. -/
private lemma hasLaw_isometry_sum_smul_hybrid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : Fin n → ℝ) (U : E ≃ₗᵢ[ℝ] E) :
    P.map (fun ω ↦ U (∑ i, a i • X i ω)) = P.map (fun ω ↦ ∑ i, a i • X i ω) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX_meas : ∀ i, AEMeasurable (X i) P :=
    fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable
  have hUX_law : ∀ i, HasLaw (fun ω ↦ U (X i ω)) (P.map (X i)) P := fun i ↦ by
    have hU_pres : (P.map (X i)).map U = P.map (X i) := by
      rcases hX i with hS | hG
      · rw [hS.map_eq, map_linearIsometryEquiv_uniformSphereAmbientMeasure]
      · rw [hG.map_eq, map_linearIsometryEquiv_isotropicSphereGaussian]
    exact (HasLaw.mk U.continuous.measurable.aemeasurable hU_pres).fun_comp (hasLaw_map (hX_meas i))
  have hind_U : iIndepFun (fun i ω ↦ U (X i ω)) P :=
    hind.comp (fun _ ↦ U) (fun _ ↦ U.continuous.measurable)
  have hpi1 : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i)) P :=
    hind.hasLaw_pi fun i ↦ hasLaw_map (hX_meas i)
  have hpi2 : HasLaw (fun ω i ↦ U (X i ω)) (Measure.pi fun i ↦ P.map (X i)) P :=
    hind_U.hasLaw_pi hUX_law
  let F : (Fin n → E) → E := fun y ↦ ∑ i, a i • y i
  have hF : Measurable F := Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_smul _
  have hlin : (fun ω ↦ U (∑ i, a i • X i ω)) = F ∘ fun ω i ↦ U (X i ω) := by
    funext ω; simp only [Function.comp_apply, F, map_sum, map_smul]
  rw [hlin, ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpi2.aemeasurable,
    hpi2.map_eq, ← hpi1.map_eq,
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpi1.aemeasurable]
  rfl

/-- Planar projection identity: for an independent hybrid spherical--Gaussian sum $S$ in dimension
$2$ and any unit vector $e \in S(E)$,
$\mathbb{E}\|S\| = \frac{\pi}{2} \mathbb{E}|\langle S, e \rangle|$. -/
private lemma integral_norm_eq_pi_div_two_mul_integral_abs_inner_dim_two {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hd : finrank ℝ E = 2) {X : Fin n → Ω → E}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : Fin n → ℝ) (e : sphere (0 : E) 1) :
    ∫ ω, ‖∑ i, a i • X i ω‖ ∂P = (Real.pi / 2) * ∫ ω, |⟪∑ i, a i • X i ω, (e : E)⟫| ∂P := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set S : Ω → E := fun ω ↦ ∑ i, a i • X i ω
  have hX_meas : ∀ i, AEMeasurable (X i) P :=
    fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable
  have hS_meas : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX_meas i).const_smul (a i)
  have hS_int1 : Integrable (fun ω ↦ ‖S ω‖) P := by
    simpa only [Real.rpow_one] using integrable_rpow_norm_sum_smul_hybrid hX a zero_le_one
  have hrot : ∀ η : sphere (0 : E) 1,
      ∫ ω, |⟪S ω, (η : E)⟫| ∂P = ∫ ω, |⟪S ω, (e : E)⟫| ∂P := fun η ↦ by
    let U := (Submodule.orthogonal (ℝ ∙ ((e : E) - (η : E)))).reflection
    have hUe : U (e : E) = (η : E) :=
      Submodule.reflection_sub ((norm_eq_of_mem_sphere e).trans (norm_eq_of_mem_sphere η).symm)
    have hU_law := hasLaw_isometry_sum_smul_hybrid hind hX a U.symm
    have hg : Continuous fun x : E ↦ |⟪x, (e : E)⟫| :=
      continuous_abs.comp (continuous_id.inner continuous_const)
    calc ∫ ω, |⟪S ω, (η : E)⟫| ∂P
        = ∫ ω, |⟪U.symm (S ω), (e : E)⟫| ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [← hUe, ← U.inner_map_map (U.symm (S ω)) (e : E), U.apply_symm_apply]
      _ = ∫ x : E, |⟪x, (e : E)⟫| ∂P.map (fun ω ↦ U.symm (S ω)) :=
          (integral_map (U.symm.continuous.measurable.comp_aemeasurable hS_meas)
            hg.aestronglyMeasurable).symm
      _ = ∫ x : E, |⟪x, (e : E)⟫| ∂P.map S := by rw [hU_law]
      _ = ∫ ω, |⟪S ω, (e : E)⟫| ∂P := integral_map hS_meas hg.aestronglyMeasurable
  have hprod_int : Integrable (fun p : Ω × sphere (0 : E) 1 ↦ |⟪S p.1, (p.2 : E)⟫|)
      (P.prod (uniformSphereMeasure E)) := by
    have hmeas : AEStronglyMeasurable (fun p : Ω × sphere (0 : E) 1 ↦ |⟪S p.1, (p.2 : E)⟫|)
        (P.prod (uniformSphereMeasure E)) :=
      (continuous_abs.measurable.comp_aemeasurable
        (continuous_inner.measurable.comp_aemeasurable
          ((hS_meas.comp_fst (ν := uniformSphereMeasure E)).prodMk
            (measurable_subtypeVal.comp measurable_snd).aemeasurable))).aestronglyMeasurable
    refine (hS_int1.comp_fst (ν := uniformSphereMeasure E)).mono' hmeas (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |⟪S p.1, (p.2 : E)⟫| ≤ ‖S p.1‖ * ‖(p.2 : E)‖ := abs_real_inner_le_norm _ _
      _ = ‖S p.1‖ := by rw [norm_eq_of_mem_sphere p.2, mul_one]
  have havg : ∫ ω, |⟪S ω, (e : E)⟫| ∂P = (2 / Real.pi) * ∫ ω, ‖S ω‖ ∂P := by
    calc ∫ ω, |⟪S ω, (e : E)⟫| ∂P
        = ∫ η : sphere (0 : E) 1, (∫ ω, |⟪S ω, (η : E)⟫| ∂P) ∂uniformSphereMeasure E := by
          simp_rw [hrot, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = ∫ ω, (∫ η : sphere (0 : E) 1, |⟪S ω, (η : E)⟫| ∂uniformSphereMeasure E) ∂P := by
          rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
      _ = ∫ ω, (2 / Real.pi) * ‖S ω‖ ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦
            integral_abs_inner_uniformSphereMeasure_dim_two hd (S ω))
      _ = (2 / Real.pi) * ∫ ω, ‖S ω‖ ∂P := integral_const_mul _ _
  change ∫ ω, ‖S ω‖ ∂P = (Real.pi / 2) * ∫ ω, |⟪S ω, (e : E)⟫| ∂P
  rw [havg]
  field_simp [Real.pi_ne_zero]

/-- Cosine characteristic function of an independent hybrid spherical--Gaussian sum in dimension
$2$. -/
private lemma integral_cos_inner_sum_smul_hybrid_dim_two {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : finrank ℝ E = 2) {X : Fin n → Ω → E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    {ψ : Fin n → ℝ → ℝ}
    (hψS : ∀ j, P.map (X j) = uniformSphereAmbientMeasure E → ψ j = Real.besselJ 0)
    (hψG : ∀ j, P.map (X j) = isotropicSphereGaussian E →
      ψ j = fun u ↦ Real.exp (-(u ^ 2) / 4))
    (a : Fin n → ℝ) (e : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) :
    ∫ ω, Real.cos (t * ⟪∑ i, a i • X i ω, (e : E)⟫) ∂P =
      ∏ j ∈ Finset.univ.filter (fun j ↦ a j ≠ 0), ψ j (|a j| * t) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX_meas : ∀ i, AEMeasurable (X i) P :=
    fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable
  have hμ_prob : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦ by
    rcases hX i with hS | hG
    · rw [hS.map_eq]; infer_instance
    · rw [hG.map_eq]; infer_instance
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i)) P :=
    hind.hasLaw_pi fun i ↦ hasLaw_map (hX_meas i)
  have hfactor : ∀ i : Fin n,
      ∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I) ∂P.map (X i) =
        ((ψ i (|a i| * t) : ℝ) : ℂ) := by
    intro i
    have hint_c : Integrable (fun x : E ↦
        Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)) (P.map (X i)) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    have him : (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
        ∂P.map (X i)).im = 0 := by
      have hneg_pres : (P.map (X i)).map (LinearIsometryEquiv.neg ℝ (E := E)) = P.map (X i) := by
        rcases hX i with hS | hG
        · rw [hS.map_eq, map_linearIsometryEquiv_uniformSphereAmbientMeasure]
        · rw [hG.map_eq, map_linearIsometryEquiv_isotropicSphereGaussian]
      have hsin_eq : (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
            ∂P.map (X i)).im =
          ∫ x : E, Real.sin ((t * a i) * ⟪x, (e : E)⟫) ∂P.map (X i) := by
        rw [show (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
              ∂P.map (X i)).im =
            RCLike.im (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
              ∂P.map (X i)) from rfl, ← integral_im hint_c]
        exact integral_congr_ae (ae_of_all _ fun x ↦ Complex.exp_ofReal_mul_I_im _)
      rw [hsin_eq]
      have hsin_neg : ∫ x : E, Real.sin ((t * a i) * ⟪x, (e : E)⟫) ∂P.map (X i) =
          -(∫ x : E, Real.sin ((t * a i) * ⟪x, (e : E)⟫) ∂P.map (X i)) := by
        conv_lhs => rw [← hneg_pres]
        rw [integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable
          (by fun_prop), ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [LinearIsometryEquiv.coe_neg, inner_neg_left, mul_neg, Real.sin_neg]
      linarith
    have hre : (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
          ∂P.map (X i)).re = ψ i (|a i| * t) := by
      have hcos_eq : (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
            ∂P.map (X i)).re =
          ∫ x : E, Real.cos ((t * a i) * ⟪x, (e : E)⟫) ∂P.map (X i) := by
        rw [show (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
              ∂P.map (X i)).re =
            RCLike.re (∫ x : E, Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I)
              ∂P.map (X i)) from rfl, ← integral_re hint_c]
        exact integral_congr_ae (ae_of_all _ fun x ↦ Complex.exp_ofReal_mul_I_re _)
      rw [hcos_eq]
      have habs : |t * a i| = |a i| * t := by rw [abs_mul, abs_of_pos ht, mul_comm]
      rcases hX i with hS | hG
      · rw [hψS i hS.map_eq, hS.map_eq, uniformSphereAmbientMeasure_def,
          integral_map measurable_subtypeVal.aemeasurable (by fun_prop),
          integral_cos_inner_uniformSphereMeasure_dim_two hd (norm_eq_of_mem_sphere e) (t * a i),
          ← habs]
        rcases le_or_gt 0 (t * a i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.even_besselJ_zero (t * a i)]
      · rw [hψG i hG.map_eq, hG.map_eq,
          integral_cos_inner_isotropicSphereGaussian_dim_two hd (norm_eq_of_mem_sphere e) (t * a i),
          ← habs]
        dsimp only
        rw [sq_abs]
    exact Complex.ext (by simpa using hre) (by simpa using him)
  have hcf_prod : ∫ ω, Complex.exp (↑(t * ⟪∑ i, a i • X i ω, (e : E)⟫) * Complex.I) ∂P =
      ((∏ i : Fin n, ψ i (|a i| * t) : ℝ) : ℂ) := by
    let G : (Fin n → E) → ℂ := fun y ↦
      Complex.exp (↑(t * ⟪∑ i, a i • y i, (e : E)⟫) * Complex.I)
    have hG_cont : Continuous G := by dsimp only [G]; fun_prop
    have h1 : ∫ ω, Complex.exp (↑(t * ⟪∑ i, a i • X i ω, (e : E)⟫) * Complex.I) ∂P =
        ∫ y : Fin n → E, G y ∂Measure.pi (fun i ↦ P.map (X i)) :=
      hpi.integral_comp hG_cont.aestronglyMeasurable
    rw [h1]
    have hG_prod : G = fun y : Fin n → E ↦
        ∏ i : Fin n, Complex.exp (↑((t * a i) * ⟪y i, (e : E)⟫) * Complex.I) := by
      funext y
      simp only [G, sum_inner, real_inner_smul_left, Finset.mul_sum, Complex.ofReal_sum,
        Finset.sum_mul, Complex.exp_sum, mul_assoc]
    rw [hG_prod,
      integral_fintype_prod_eq_prod
        (f := fun i x ↦ Complex.exp (↑((t * a i) * ⟪x, (e : E)⟫) * Complex.I))]
    simp_rw [hfactor, Complex.ofReal_prod]
  have hint_total : Integrable (fun ω ↦
      Complex.exp (↑(t * ⟪∑ i, a i • X i ω, (e : E)⟫) * Complex.I)) P := by
    have hS_meas : AEMeasurable (fun ω ↦ ∑ i, a i • X i ω) P :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX_meas i).const_smul (a i)
    have hcont : Continuous fun x : E ↦ Complex.exp (↑(t * ⟪x, (e : E)⟫) * Complex.I) := by
      fun_prop
    exact Integrable.of_bound (hcont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre_total : ∫ ω, Real.cos (t * ⟪∑ i, a i • X i ω, (e : E)⟫) ∂P =
      ∏ i : Fin n, ψ i (|a i| * t) := by
    have h := congrArg Complex.re hcf_prod
    rw [Complex.ofReal_re] at h
    rw [← h, show (∫ ω, Complex.exp (↑(t * ⟪∑ i, a i • X i ω, (e : E)⟫) * Complex.I) ∂P).re =
        RCLike.re (∫ ω, Complex.exp (↑(t * ⟪∑ i, a i • X i ω, (e : E)⟫) * Complex.I) ∂P) from rfl,
      ← integral_re hint_total]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (Complex.exp_ofReal_mul_I_re _).symm)
  rw [hre_total]
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have haj0 : a j = 0 := by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  rw [haj0, abs_zero, zero_mul]
  rcases hX j with hS | hG
  · rw [hψS j hS.map_eq, Real.besselJ_zero_zero]
  · rw [hψG j hG.map_eq]; simp

/-- Subcase 3b of the universal lower Khinchin inequality ($d = 2$, $q = 1$, $\sum a_i^2 = 1$,
and every spherical coordinate carries weight $|a_j| \le 1 / \sqrt{2}$). -/
private lemma lower_khinchin_planar_small_weights {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : finrank ℝ E = 2) {X : Fin n → Ω → E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hsmall : ∀ j, HasLaw (X j) (uniformSphereAmbientMeasure E) P → |a j| ≤ 1 / Real.sqrt 2) :
    Real.sqrt (77 / 100) ≤ ∫ ω, ‖∑ i, a i • X i ω‖ ∂P := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  obtain ⟨e₀, he₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  let e : sphere (0 : E) 1 := ⟨e₀, he₀⟩
  set S : Ω → E := fun ω ↦ ∑ i, a i • X i ω
  have hX_meas : ∀ i, AEMeasurable (X i) P :=
    fun i ↦ (hX i).elim HasLaw.aemeasurable HasLaw.aemeasurable
  have hS_meas : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX_meas i).const_smul (a i)
  have hS_int1 : Integrable (fun ω ↦ ‖S ω‖) P := by
    simpa only [Real.rpow_one] using integrable_rpow_norm_sum_smul_hybrid hX a zero_le_one
  let F : Ω × ℝ → ℝ := fun p ↦ (1 - Real.cos (p.2 * ⟪S p.1, (e : E)⟫)) / p.2 ^ 2
  have hF_meas : AEStronglyMeasurable F (P.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hinner : AEMeasurable (fun p : Ω × ℝ ↦ p.2 * ⟪S p.1, (e : E)⟫)
        (P.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      measurable_snd.aemeasurable.mul
        ((continuous_id.inner continuous_const).measurable.comp_aemeasurable
          (hS_meas.comp_fst (ν := volume.restrict (Ioi (0 : ℝ)))))
    exact ((aemeasurable_const.sub (Real.continuous_cos.measurable.comp_aemeasurable hinner)).div
      (measurable_snd.pow_const 2).aemeasurable).aestronglyMeasurable
  have hF_int : Integrable F (P.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ fun ω ↦ integrableOn_one_sub_cos_div_sq ⟪S ω, (e : E)⟫, ?_⟩
    have hnorm_eq : (fun ω ↦ ∫ t in Ioi (0 : ℝ), ‖F (ω, t)‖) =
        fun ω ↦ (Real.pi / 2) * |⟪S ω, (e : E)⟫| := by
      funext ω
      have hnn : (fun t : ℝ ↦ ‖F (ω, t)‖) =
          fun t ↦ (1 - Real.cos (t * ⟪S ω, (e : E)⟫)) / t ^ 2 := by
        funext t
        exact Real.norm_of_nonneg (div_nonneg (by linarith [Real.cos_le_one (t * ⟪S ω, (e : E)⟫)])
          (sq_nonneg t))
      rw [hnn, integral_one_sub_cos_div_sq_Ioi]
    rw [hnorm_eq]
    have habs_meas : AEStronglyMeasurable (fun ω ↦ (Real.pi / 2) * |⟪S ω, (e : E)⟫|) P :=
      ((continuous_const.mul (continuous_abs.comp (continuous_id.inner continuous_const)))
        |>.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable
    refine (hS_int1.const_mul (Real.pi / 2)).mono' habs_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    have hcs : |⟪S ω, (e : E)⟫| ≤ ‖S ω‖ := by
      calc |⟪S ω, (e : E)⟫| ≤ ‖S ω‖ * ‖(e : E)‖ := abs_real_inner_le_norm _ _
        _ = ‖S ω‖ := by rw [norm_eq_of_mem_sphere e, mul_one]
    gcongr
  set I : Finset (Fin n) := Finset.univ.filter (fun j ↦ a j ≠ 0)
  have hI_sum : ∑ j ∈ I, a j ^ 2 = 1 := by
    rw [← ha, Finset.sum_subset (Finset.filter_subset _ _)]
    intro j _ hj
    have h0 : a j = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [h0]
  have hSG_ne : uniformSphereAmbientMeasure E ≠ isotropicSphereGaussian E := by
    intro h
    have h4 : ∫ x : E, ‖x‖ ^ 4 ∂uniformSphereAmbientMeasure E =
        ∫ x : E, ‖x‖ ^ 4 ∂isotropicSphereGaussian E := by rw [h]
    have hS4 : ∫ x : E, ‖x‖ ^ 4 ∂uniformSphereAmbientMeasure E = 1 := by
      have hae : (fun x : E ↦ ‖x‖ ^ 4) =ᵐ[uniformSphereAmbientMeasure E] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_norm_eq_one_uniformSphereAmbientMeasure (E := E)] with x hx
        rw [hx, one_pow]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [hS4, integral_norm_pow_four_isotropicSphereGaussian, hd] at h4
    norm_num at h4
  set ψ : Fin n → ℝ → ℝ := fun j u ↦
    if P.map (X j) = uniformSphereAmbientMeasure E then Real.besselJ 0 u
    else Real.exp (-(u ^ 2) / 4)
  have hψS : ∀ j, P.map (X j) = uniformSphereAmbientMeasure E → ψ j = Real.besselJ 0 :=
    fun j h ↦ by funext u; simp only [ψ, h, ↓reduceIte]
  have hψG : ∀ j, P.map (X j) = isotropicSphereGaussian E →
      ψ j = fun u ↦ Real.exp (-(u ^ 2) / 4) :=
    fun j h ↦ by
      funext u
      have hne : P.map (X j) ≠ uniformSphereAmbientMeasure E := by rw [h]; exact hSG_ne.symm
      simp only [ψ, hne, ↓reduceIte]
  have hslice_eq : ∀ t ∈ Ioi (0 : ℝ),
      (∫ ω, F (ω, t) ∂P) = (1 - ∏ j ∈ I, ψ j (|a j| * t)) / t ^ 2 := fun t ht ↦ by
    dsimp only [F]
    have hcos_int : Integrable (fun ω ↦ Real.cos (t * ⟪S ω, (e : E)⟫)) P :=
      Integrable.of_bound
        ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const)))
          |>.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hcos_int, integral_const,
      probReal_univ, smul_eq_mul, mul_one,
      integral_cos_inner_sum_smul_hybrid_dim_two hd hind hX hψS hψG a e ht]
  have hLHS_int : ∫ ω, ‖S ω‖ ∂P =
      ∫ t in Ioi (0 : ℝ), (1 - ∏ j ∈ I, ψ j (|a j| * t)) / t ^ 2 := by
    rw [integral_norm_eq_pi_div_two_mul_integral_abs_inner_dim_two hd hind hX a e,
      ← integral_const_mul]
    have h1 : ∫ ω, (Real.pi / 2) * |⟪S ω, (e : E)⟫| ∂P =
        ∫ ω, (∫ t in Ioi (0 : ℝ), F (ω, t)) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ (integral_one_sub_cos_div_sq_Ioi _).symm)
    rw [h1, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
    exact setIntegral_congr_fun measurableSet_Ioi hslice_eq
  have hRHS_integrable : IntegrableOn (fun t : ℝ ↦ (1 - ∏ j ∈ I, ψ j (|a j| * t)) / t ^ 2)
      (Ioi 0) :=
    IntegrableOn.congr_fun hF_int.integral_prod_right hslice_eq measurableSet_Ioi
  let g : Fin n → ℝ → ℝ := fun j t ↦
    (1 - |ψ j (|a j| * t)| ^ (1 / a j ^ 2)) / t ^ 2
  have hg_int_and_lb : ∀ j ∈ I,
      IntegrableOn (g j) (Ioi 0) ∧
        Real.sqrt Real.pi / 2 ≤ ∫ t in Ioi (0 : ℝ), g j t := by
    intro j hj
    have haj0 : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    set s : ℝ := |a j|
    have hs : 0 < s := abs_pos.mpr haj0
    have hs2 : s ^ 2 = a j ^ 2 := sq_abs (a j)
    by_cases hS_eq : P.map (X j) = uniformSphereAmbientMeasure E
    · let h : ℝ → ℝ := fun u ↦ (1 - |Real.besselJ 0 u| ^ (1 / s ^ 2)) / u ^ 2
      have hgj_eq : g j = fun t ↦ s ^ 2 * h (s * t) := by
        funext t
        dsimp only [g, h, ψ]
        simp only [hS_eq, ↓reduceIte, ← hs2]
        rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]
      have hint_u : IntegrableOn h (Ioi 0) :=
        PaperLib.ProbabilityTheory.integrableOn_one_sub_abs_besselJ_zero_rpow_div_sq hs
      have hint_t : IntegrableOn (g j) (Ioi 0) := by
        rw [hgj_eq]
        have hcomp : IntegrableOn (fun t ↦ h (s * t)) (Ioi 0) :=
          (integrableOn_Ioi_comp_mul_left_iff h 0 hs).mpr (by simpa only [mul_zero] using hint_u)
        exact Integrable.const_mul hcomp (s ^ 2)
      have hval : ∫ t in Ioi (0 : ℝ), g j t = PaperLib.ProbabilityTheory.planarHaagerupFun s := by
        rw [hgj_eq, integral_const_mul, integral_comp_mul_left_Ioi h 0 hs, mul_zero, smul_eq_mul,
          ← mul_assoc, show s ^ 2 * s⁻¹ = s by field_simp [hs.ne'],
          PaperLib.ProbabilityTheory.planarHaagerupFun_def]
      refine ⟨hint_t, ?_⟩
      rw [hval]
      exact PaperLib.ProbabilityTheory.sqrt_pi_div_two_le_planarHaagerupFun hs
        (hsmall j ⟨hX_meas j, hS_eq⟩)
    · let h : ℝ → ℝ := fun u ↦ (1 - Real.exp (-(u ^ 2) / (4 * s ^ 2))) / u ^ 2
      have hgj_eq : g j = fun t ↦ s ^ 2 * h (s * t) := by
        funext t
        dsimp only [g, h, ψ]
        simp only [hS_eq, ↓reduceIte, ← hs2, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
        have hexp : -((s * t) ^ 2) / 4 * (1 / s ^ 2) = -((s * t) ^ 2) / (4 * s ^ 2) := by ring
        rw [hexp, mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]
      have hint_u : IntegrableOn h (Ioi 0) :=
        PaperLib.ProbabilityTheory.integrableOn_one_sub_exp_neg_div_sq hs
      have hint_t : IntegrableOn (g j) (Ioi 0) := by
        rw [hgj_eq]
        have hcomp : IntegrableOn (fun t ↦ h (s * t)) (Ioi 0) :=
          (integrableOn_Ioi_comp_mul_left_iff h 0 hs).mpr (by simpa only [mul_zero] using hint_u)
        exact Integrable.const_mul hcomp (s ^ 2)
      have hval : ∫ t in Ioi (0 : ℝ), g j t = Real.sqrt Real.pi / 2 := by
        rw [hgj_eq, integral_const_mul, integral_comp_mul_left_Ioi h 0 hs, mul_zero, smul_eq_mul,
          ← mul_assoc, show s ^ 2 * s⁻¹ = s by field_simp [hs.ne'],
          PaperLib.ProbabilityTheory.integral_Ioi_one_sub_exp_neg_div_sq hs]
      exact ⟨hint_t, hval.ge⟩
  have hpt_amgm : ∀ t ∈ Ioi (0 : ℝ),
      ∑ j ∈ I, a j ^ 2 * g j t ≤ (1 - ∏ j ∈ I, ψ j (|a j| * t)) / t ^ 2 := by
    intro t ht
    have hprod_le : ∏ j ∈ I, ψ j (|a j| * t) ≤
        ∑ j ∈ I, a j ^ 2 * |ψ j (|a j| * t)| ^ (1 / a j ^ 2) := by
      calc ∏ j ∈ I, ψ j (|a j| * t)
          ≤ |∏ j ∈ I, ψ j (|a j| * t)| := le_abs_self _
        _ = ∏ j ∈ I, |ψ j (|a j| * t)| := Finset.abs_prod _ _
        _ = ∏ j ∈ I, (|ψ j (|a j| * t)| ^ (1 / a j ^ 2)) ^ (a j ^ 2) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have haj0 : a j ≠ 0 := (Finset.mem_filter.mp hj).2
            rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (pow_ne_zero 2 haj0),
              Real.rpow_one]
        _ ≤ ∑ j ∈ I, a j ^ 2 * |ψ j (|a j| * t)| ^ (1 / a j ^ 2) :=
            Real.geom_mean_le_arith_mean_weighted I (fun j ↦ a j ^ 2)
              (fun j ↦ |ψ j (|a j| * t)| ^ (1 / a j ^ 2))
              (fun j _ ↦ sq_nonneg (a j)) hI_sum
              (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hrew : ∑ j ∈ I, a j ^ 2 * g j t =
        (1 - ∑ j ∈ I, a j ^ 2 * |ψ j (|a j| * t)| ^ (1 / a j ^ 2)) / t ^ 2 := by
      dsimp only [g]
      simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, mul_one, Finset.sum_sub_distrib, hI_sum]
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ I, a j ^ 2 * g j t) (Ioi 0) :=
    integrable_finsetSum I fun j hj ↦ (hg_int_and_lb j hj).1.const_mul (a j ^ 2)
  have hstep_int : ∫ t in Ioi (0 : ℝ), (∑ j ∈ I, a j ^ 2 * g j t) ≤
      ∫ t in Ioi (0 : ℝ), (1 - ∏ j ∈ I, ψ j (|a j| * t)) / t ^ 2 :=
    setIntegral_mono_on hsum_int hRHS_integrable measurableSet_Ioi hpt_amgm
  have hsum_eval : ∫ t in Ioi (0 : ℝ), (∑ j ∈ I, a j ^ 2 * g j t) =
      ∑ j ∈ I, a j ^ 2 * ∫ t in Ioi (0 : ℝ), g j t := by
    rw [integral_finsetSum I fun j hj ↦ (hg_int_and_lb j hj).1.const_mul (a j ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hlb_pi : Real.sqrt Real.pi / 2 ≤ ∑ j ∈ I, a j ^ 2 * ∫ t in Ioi (0 : ℝ), g j t := by
    calc Real.sqrt Real.pi / 2
        = ∑ j ∈ I, a j ^ 2 * (Real.sqrt Real.pi / 2) := by rw [← Finset.sum_mul, hI_sum, one_mul]
      _ ≤ ∑ j ∈ I, a j ^ 2 * ∫ t in Ioi (0 : ℝ), g j t :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hg_int_and_lb j hj).2 (sq_nonneg (a j))
  have h77_le_pi : Real.sqrt (77 / 100) ≤ Real.sqrt Real.pi / 2 := by
    have hpi : (77 / 100 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_gt_d4]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [show Real.sqrt Real.pi / 2 = Real.sqrt (Real.pi / 4) by
      rw [Real.sqrt_div Real.pi_pos.le, hsqrt4]]
    exact Real.sqrt_le_sqrt hpi
  rw [hLHS_int]
  exact h77_le_pi.trans (hlb_pi.trans (hsum_eval ▸ hstep_int))

end LowerKhinchinHelpers

/-! ### 5. Universal Spherical--Gaussian Lower Khinchin Inequalities -/

section LowerKhinchin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Universal spherical--Gaussian lower Khinchin inequality.** Let $E$ be a finite-dimensional
real inner product space of dimension $d \ge 2$, let $(\Omega, \mathcal{F}, \mathbb{P})$ be a
probability space, and let $X_1, \dots, X_n : \Omega \to E$ be independent random vectors each
having either the ambient uniform spherical law `uniformSphereAmbientMeasure E` or the isotropic
spherical Gaussian law `isotropicSphereGaussian E`. Then for every $q > 0$ and all
$a_1, \dots, a_n \in \mathbb{R}$,
$\frac{77}{100} \left(\sum_i a_i^2\right)^{q/2} \le \mathbb{E}\left\|\sum_i a_i X_i\right\|^q$. -/
theorem lower_khinchin_sphere_hybrid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {X : Fin n → Ω → E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformSphereAmbientMeasure E) P ∨
      HasLaw (X i) (isotropicSphereGaussian E) P)
    (a : Fin n → ℝ) {q : ℝ} (hq : 0 < q) :
    (77 / 100 : ℝ) * (∑ i, a i ^ 2) ^ (q / 2) ≤ ∫ ω, ‖∑ i, a i • X i ω‖ ^ q ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set S₂ : ℝ := ∑ i, a i ^ 2
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  rcases eq_or_lt_of_le hS₂_nn with hS₂0 | hS₂_pos
  · rw [← hS₂0, Real.zero_rpow (by positivity), mul_zero]
    exact integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) q
  · set σ : ℝ := Real.sqrt S₂
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hS₂_pos
    let b : Fin n → ℝ := fun i ↦ a i / σ
    have hb_sum : ∑ i, b i ^ 2 = 1 := by
      have hσ2 : σ ^ 2 = S₂ := Real.sq_sqrt hS₂_nn
      dsimp only [b]
      simp_rw [div_pow, ← Finset.sum_div, hσ2]
      exact div_self hS₂_pos.ne'
    have hscale : ∫ ω, ‖∑ i, a i • X i ω‖ ^ q ∂P =
        S₂ ^ (q / 2) * ∫ ω, ‖∑ i, b i • X i ω‖ ^ q ∂P := by
      have hpt : ∀ ω : Ω, ‖∑ i, a i • X i ω‖ ^ q = S₂ ^ (q / 2) * ‖∑ i, b i • X i ω‖ ^ q := by
        intro ω
        have hvec : ∑ i, a i • X i ω = σ • ∑ i, b i • X i ω := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [b]; rw [smul_smul, mul_div_cancel₀ _ hσ_pos.ne']
        have hσ_rpow : σ ^ q = S₂ ^ (q / 2) := by
          rw [show σ = S₂ ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow S₂, ← Real.rpow_mul hS₂_nn,
            show (1 / 2 : ℝ) * q = q / 2 by ring]
        rw [hvec, norm_smul, Real.norm_of_nonneg hσ_pos.le,
          Real.mul_rpow hσ_pos.le (norm_nonneg _), hσ_rpow]
      simp_rw [hpt, integral_const_mul]
    rw [hscale, mul_comm (77 / 100 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hS₂_nn _)
    have hnorm1 : Real.sqrt (77 / 100) ≤ ∫ ω, ‖∑ i, b i • X i ω‖ ∂P := by
      rcases eq_or_lt_of_le hd with hd2 | hd3
      · by_cases hbig : ∃ j, HasLaw (X j) (uniformSphereAmbientMeasure E) P ∧
            1 / Real.sqrt 2 ≤ |b j|
        · obtain ⟨j, hXj, hbj⟩ := hbig
          exact lower_khinchin_planar_large_weight hd2.symm hind hX hb_sum hXj hbj
        · push Not at hbig
          exact lower_khinchin_planar_small_weights hd2.symm hind hX hb_sum
            fun j hXj ↦ (hbig j hXj).le
      · have hkk := isotropicSphereGaussian_le_integral_rpow_norm_sum_smul hd3 hind hX b
          (q := 1) le_rfl (by norm_num)
        simp only [hb_sum, Real.one_rpow, one_mul, Real.rpow_one] at hkk
        exact (sqrt_77_div_100_le_integral_norm_isotropicSphereGaussian hd3).trans hkk
    exact rpow_ge_77_div_100_of_norm_ge_sqrt hq
      (fun r hr ↦ integrable_rpow_norm_sum_smul_hybrid hX b hr)
      (by rw [integral_norm_sq_sum_smul_hybrid (by omega) hind hX b, hb_sum])
      hnorm1

/-- **Pure-spherical universal lower Khinchin inequality.** Let $E$ be a finite-dimensional real
inner product space of dimension $d \ge 2$ and let $\xi_1, \dots, \xi_n$ be independent uniformly
distributed unit vectors on $S(E)$. Then for every $q > 0$ and all $a_1, \dots, a_n \in \mathbb{R}$,
$\frac{77}{100} \left(\sum_i a_i^2\right)^{q/2} \le \mathbb{E}\left\|\sum_i a_i \xi_i\right\|^q$. -/
theorem lower_khinchin_sphere {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) (a : Fin n → ℝ) {q : ℝ} (hq : 0 < q) :
    (77 / 100 : ℝ) * (∑ i, a i ^ 2) ^ (q / 2) ≤ ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ q ∂P :=
  lower_khinchin_sphere_hybrid hd
    (hind.comp (fun _ ↦ Subtype.val) (fun _ ↦ measurable_subtypeVal))
    (fun i ↦ Or.inl
      ((HasLaw.mk measurable_subtypeVal.aemeasurable
        (uniformSphereAmbientMeasure_def E).symm).fun_comp (hξ i))) a hq

end LowerKhinchin

/-! ### 6. One-Dimensional Rademacher Sharpness -/

section DimOneSharpness

/-- Direct integral formula for `uniformSphereMeasure ℝ` as the balanced two-point measure on
$\{-1, 1\}$. -/
private lemma integral_uniformSphereMeasure_real (f : sphere (0 : ℝ) 1 → ℝ) (hf : Continuous f) :
    ∫ u : sphere (0 : ℝ) 1, f u ∂uniformSphereMeasure ℝ =
      (1 / 2 : ℝ) * f ⟨1, by simp⟩ + (1 / 2 : ℝ) * f ⟨-1, by simp⟩ := by
  let e1 : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  have hneg : (-e1 : sphere (0 : ℝ) 1) = ⟨-1, by simp⟩ := Subtype.ext rfl
  have hhalf_ne : ((1 / 2 : ℝ≥0∞)) ≠ ⊤ := by simp
  have hint1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac e1) :=
    (integrable_dirac (by simp)).smul_measure hhalf_ne
  have hint2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac ⟨-1, by simp⟩) :=
    (integrable_dirac (by simp)).smul_measure hhalf_ne
  rw [uniformSphereMeasure_eq_of_finrank_eq_one (Module.finrank_self ℝ) e1, hneg,
    integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
  simp [e1]

/-- Direct product-measure computation for two independent uniform vectors on $S(\mathbb{R})$ with
weights $(1 / \sqrt{2}, 1 / \sqrt{2})$. -/
private lemma integral_prod_uniformSphereMeasure_real_rademacher :
    ∫ p : sphere (0 : ℝ) 1 × sphere (0 : ℝ) 1,
        ‖(Real.sqrt 2)⁻¹ • (p.1 : ℝ) + (Real.sqrt 2)⁻¹ • (p.2 : ℝ)‖
        ∂((uniformSphereMeasure ℝ).prod (uniformSphereMeasure ℝ)) = (Real.sqrt 2)⁻¹ := by
  let g : sphere (0 : ℝ) 1 × sphere (0 : ℝ) 1 → ℝ :=
    fun p ↦ ‖(Real.sqrt 2)⁻¹ • (p.1 : ℝ) + (Real.sqrt 2)⁻¹ • (p.2 : ℝ)‖
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_int : Integrable g ((uniformSphereMeasure ℝ).prod (uniformSphereMeasure ℝ)) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ p, g p ∂((uniformSphereMeasure ℝ).prod (uniformSphereMeasure ℝ)) = (Real.sqrt 2)⁻¹
  rw [integral_prod g hg_int]
  have hinner : ∀ u : sphere (0 : ℝ) 1,
      (∫ v : sphere (0 : ℝ) 1, g (u, v) ∂uniformSphereMeasure ℝ) =
        (1 / 2 : ℝ) * g (u, ⟨1, by simp⟩) + (1 / 2 : ℝ) * g (u, ⟨-1, by simp⟩) := fun u ↦
    integral_uniformSphereMeasure_real (fun v ↦ g (u, v))
      (hg_cont.comp (continuous_const.prodMk continuous_id))
  simp_rw [hinner]
  rw [integral_uniformSphereMeasure_real _ (by
    exact (continuous_const.mul (hg_cont.comp (continuous_id.prodMk continuous_const))).add
      (continuous_const.mul (hg_cont.comp (continuous_id.prodMk continuous_const))))]
  have hpos : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  dsimp only [g]
  simp only [smul_eq_mul, mul_one, mul_neg, Real.norm_eq_abs, add_neg_cancel, neg_add_cancel,
    abs_zero]
  rw [show -(Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹ = -((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) by ring,
    abs_neg, abs_of_nonneg (add_nonneg hpos hpos)]
  ring

/-- **One-dimensional Rademacher sharpness of the dimension hypothesis.** In dimension $d = 1$
($E = \mathbb{R}$), for two independent uniform random vectors $\xi_0, \xi_1$ on $S(\mathbb{R})$
with equal weights $a_0 = a_1 = 1 / \sqrt{2}$, one has $\sum_i a_i^2 = 1$ and
$\mathbb{E}|a_0 \xi_0 + a_1 \xi_1| = 1 / \sqrt{2} < 77 / 100$. -/
theorem lower_khinchin_dim_one_sharpness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Fin 2 → Ω → sphere (0 : ℝ) 1} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure ℝ) P) :
    (∑ _i : Fin 2, ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1) ∧
    (∫ ω, ‖∑ i : Fin 2, (Real.sqrt 2)⁻¹ • (ξ i ω : ℝ)‖ ∂P = (Real.sqrt 2)⁻¹) ∧
    (Real.sqrt 2)⁻¹ < (77 / 100 : ℝ) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  · have hind01 : IndepFun (ξ 0) (ξ 1) P := hind.indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hmap : P.map (fun ω ↦ (ξ 0 ω, ξ 1 ω)) =
        (uniformSphereMeasure ℝ).prod (uniformSphereMeasure ℝ) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hξ 0).aemeasurable (hξ 1).aemeasurable).mp hind01,
        (hξ 0).map_eq, (hξ 1).map_eq]
    have hcont : Continuous fun p : sphere (0 : ℝ) 1 × sphere (0 : ℝ) 1 ↦
        ‖(Real.sqrt 2)⁻¹ • (p.1 : ℝ) + (Real.sqrt 2)⁻¹ • (p.2 : ℝ)‖ := by fun_prop
    calc ∫ ω, ‖∑ i : Fin 2, (Real.sqrt 2)⁻¹ • (ξ i ω : ℝ)‖ ∂P
        = ∫ ω, ‖(Real.sqrt 2)⁻¹ • (ξ 0 ω : ℝ) + (Real.sqrt 2)⁻¹ • (ξ 1 ω : ℝ)‖ ∂P := by
          simp_rw [Fin.sum_univ_two]
      _ = ∫ p : sphere (0 : ℝ) 1 × sphere (0 : ℝ) 1,
            ‖(Real.sqrt 2)⁻¹ • (p.1 : ℝ) + (Real.sqrt 2)⁻¹ • (p.2 : ℝ)‖
            ∂P.map (fun ω ↦ (ξ 0 ω, ξ 1 ω)) :=
          (integral_map ((hξ 0).aemeasurable.prodMk (hξ 1).aemeasurable)
            hcont.aestronglyMeasurable).symm
      _ = (Real.sqrt 2)⁻¹ := by rw [hmap, integral_prod_uniformSphereMeasure_real_rademacher]
  · rw [inv_lt_iff_one_lt_mul₀' (Real.sqrt_pos.mpr zero_lt_two)]
    have hsq : (100 / 77 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

end DimOneSharpness

end ProbabilityTheory
