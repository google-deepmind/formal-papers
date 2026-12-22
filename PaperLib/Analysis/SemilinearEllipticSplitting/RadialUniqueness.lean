module

public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundStateRegularity
public import PaperLib.Analysis.SemilinearEllipticSplitting.MovingPlanes
public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueness

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Second Variation, Radial Test Functions, and Frequency Rescaling of Minimizers

This module establishes the variational second-variation infrastructure needed to connect
mass-sphere minimization (`MassMinimization`, `EulerLagrange`, `GroundStateRegularity`,
`MovingPlanes`) with Kwong's radial ODE uniqueness theory (`KwongUniqueness`).

## Main declarations

* `TauCeti.secondVariation_nonneg_of_minimizer`: nonnegativity of the second variation quadratic
  form on $L^2$-orthogonal bounded compactly supported perturbations at any positive mass-sphere
  minimizer.
* `TauCeti.exists_w1p0_radial_of_lipschitz`, `TauCeti.radial_integral_eq`: lifting compactly
  supported radial Lipschitz functions on $[0, \infty)$ to $H_0^1(\mathbb{R}^{n+1})$ and polar
  integration formula.
* `TauCeti.autonomousEnergy_smul_dilateUniv`, `TauCeti.rescaled_minimizer_lam_one`: exact
  mass-sphere and energy scaling rescaling any positive radial minimizer to frequency $\lambda = 1$.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Second variation at a positive mass-sphere minimizer -/

section SecondVariation

private lemma secondDeriv_nonneg_of_isLocalMin {E E' : ℝ → ℝ} {E'' δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ t ∈ Ioo (-δ) δ, E 0 ≤ E t)
    (hE' : ∀ t ∈ Ioo (-δ) δ, HasDerivAt E (E' t) t)
    (hE'0 : E' 0 = 0) (hE'' : HasDerivAt E' E'' 0) :
    0 ≤ E'' := by
  by_contra hneg; push Not at hneg
  have hev := hE''.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hball⟩ := hev
  set ε : ℝ := min (δ / 2) (ε₀ / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hε₀)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
  have hE'_neg : ∀ t ∈ Ioo (0 : ℝ) ε, E' t < 0 := fun t ht ↦ by
    have hdist : dist t 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_trans ht.2 hε_lt_ε₀
    have hs := hball hdist ht.1
    simp only [zero_add, hE'0, sub_zero, smul_eq_mul, inv_mul_eq_div] at hs
    have hmul := mul_neg_of_neg_of_pos hs ht.1
    rwa [div_mul_cancel₀ _ ht.1.ne'] at hmul
  have hcont : ContinuousOn E (Icc 0 ε) := fun t ht ↦
    (hE' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ E (Ioo 0 ε) := fun t ht ↦
    (hE' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E E' hε hcont
    (fun t ht ↦ hE' t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hlt := hE'_neg c hc
  rw [hslope] at hlt
  have hE_lt : E ε < E 0 := by
    have := mul_neg_of_neg_of_pos hlt hε
    rw [sub_zero, div_mul_cancel₀ _ hε.ne'] at this
    linarith
  linarith [hmin ε ⟨by linarith, hε_lt_δ⟩]

private lemma hasDerivAt_pot_first_second {N : ℕ} {p R M : ℝ} (hp : 2 < p)
    {g h : ℝ^[N] → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hg_int : Integrable (fun x : ℝ^[N] ↦ |g x| ^ p) volume)
    (hh_meas : AEStronglyMeasurable h volume) (hR : 0 < R) (hM : 0 ≤ M)
    (hh_bd : ∀ x : ℝ^[N], |h x| ≤ M) (hh_supp : ∀ x : ℝ^[N], R ≤ ‖x‖ → h x = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Ioo (-δ) δ,
        HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ^[N], |g x + s * h x| ^ p)
          (p * ∫ x : ℝ^[N], (g x + t * h x) ^ (p - 1) * h x) t) ∧
      HasDerivAt (fun t : ℝ ↦ p * ∫ x : ℝ^[N], (g x + t * h x) ^ (p - 1) * h x)
        (p * (p - 1) * ∫ x : ℝ^[N], (g x) ^ (p - 2) * (h x) ^ 2) 0 := by
  have hcb_ne : (closedBall (0 : ℝ^[N]) R).Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨x_min, hx_min, hg_min⟩ :=
    (isCompact_closedBall (0 : ℝ^[N]) R).exists_isMinOn hcb_ne hg_cont.continuousOn
  obtain ⟨x_max, hx_max, hg_max⟩ :=
    (isCompact_closedBall (0 : ℝ^[N]) R).exists_isMaxOn hcb_ne hg_cont.continuousOn
  set c_min : ℝ := g x_min
  set c_max : ℝ := g x_max
  have hc_min : 0 < c_min := hg_pos x_min
  have hc_max : 0 < c_max := hg_pos x_max
  set δ : ℝ := c_min / (4 * (M + 1))
  have hδ : 0 < δ := div_pos hc_min (by positivity)
  have hpos_on : ∀ t ∈ closedBall (0 : ℝ) (2 * δ), ∀ x ∈ closedBall (0 : ℝ^[N]) R,
      c_min / 2 ≤ g x + t * h x ∧ g x + t * h x ≤ c_max + c_min / 2 := fun t ht x hx ↦ by
    have ht_abs : |t| ≤ 2 * δ := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    have hth : |t * h x| ≤ c_min / 2 := by
      rw [abs_mul]
      calc |t| * |h x| ≤ (2 * δ) * (M + 1) :=
            mul_le_mul ht_abs ((hh_bd x).trans (by linarith)) (abs_nonneg _) (by positivity)
        _ = c_min / 2 := by dsimp only [δ]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; ring
    have h1 := (abs_le.mp hth).1
    have h2 := (abs_le.mp hth).2
    have hgx_lo : c_min ≤ g x := hg_min hx
    have hgx_hi : g x ≤ c_max := hg_max hx
    exact ⟨by linarith, by linarith⟩
  have hind_int : Integrable (fun x : ℝ^[N] ↦ (closedBall (0 : ℝ^[N]) R).indicator
      (fun _ ↦ (1 : ℝ)) x) volume :=
    (integrableOn_const
      (hs := (isCompact_closedBall (0 : ℝ^[N]) R).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hdiff_eq : ∀ s : ℝ,
      (∫ x : ℝ^[N], |g x + s * h x| ^ p) =
        (∫ x : ℝ^[N], (|g x + s * h x| ^ p - |g x| ^ p)) + ∫ x : ℝ^[N], |g x| ^ p := by
    intro s
    have hsub_int : Integrable (fun x : ℝ^[N] ↦ |g x + s * h x| ^ p - |g x| ^ p) volume := by
      refine Integrable.mono' (hind_int.const_mul
        ((c_max + |s| * M) ^ p + c_max ^ p)) ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (((((hg_cont.aestronglyMeasurable.add
          (hh_meas.const_mul s)).norm).aemeasurable.pow_const p).aestronglyMeasurable).sub
          ((hg_cont.aestronglyMeasurable.norm).aemeasurable.pow_const p).aestronglyMeasurable)
      · by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
        · rw [Set.indicator_of_mem hx, mul_one, Real.norm_eq_abs]
          have hgx_le : g x ≤ c_max := hg_max hx
          have hgx_pos : 0 < g x := hg_pos x
          have h1 : |g x + s * h x| ≤ c_max + |s| * M := by
            calc |g x + s * h x| ≤ |g x| + |s| * |h x| := by
                  rw [← abs_mul]; exact abs_add_le _ _
              _ ≤ c_max + |s| * M := by
                  rw [abs_of_pos hgx_pos]
                  exact add_le_add hgx_le (mul_le_mul_of_nonneg_left (hh_bd x) (abs_nonneg _))
          have h2 : |g x + s * h x| ^ p ≤ (c_max + |s| * M) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
          have h3 : |g x| ^ p ≤ c_max ^ p := by
            rw [abs_of_pos hgx_pos]; exact Real.rpow_le_rpow hgx_pos.le hgx_le (by linarith)
          calc |(|g x + s * h x| ^ p) - |g x| ^ p|
              ≤ |g x + s * h x| ^ p + |g x| ^ p := by
                have := abs_sub (|g x + s * h x| ^ p) (|g x| ^ p)
                rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                  abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at this
            _ ≤ (c_max + |s| * M) ^ p + c_max ^ p := add_le_add h2 h3
        · have hx_ge : R ≤ ‖x‖ := by
            simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
          rw [Set.indicator_of_notMem hx, mul_zero, hh_supp x hx_ge, mul_zero, add_zero,
            sub_self, norm_zero]
    have hadd := integral_add hsub_int hg_int
    simpa only [sub_add_cancel] using hadd
  -- Step 1: First derivative of `s ↦ ∫ (|g + s h|^p - |g|^p)` for `|t| < δ`.
  set B₁ : ℝ := p * (c_max + c_min / 2) ^ (p - 1) * M
  have hfirst : ∀ t ∈ Ioo (-δ) δ,
      HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ^[N], |g x + s * h x| ^ p)
        (p * ∫ x : ℝ^[N], (g x + t * h x) ^ (p - 1) * h x) t := fun t ht ↦ by
    have hcb_nhds : closedBall (0 : ℝ) (2 * δ) ∈ 𝓝 t :=
      Metric.closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hF_meas : ∀ s : ℝ, AEStronglyMeasurable
        (fun x : ℝ^[N] ↦ |g x + s * h x| ^ p - |g x| ^ p) volume := fun s ↦
      ((((hg_cont.aestronglyMeasurable.add
        (hh_meas.const_mul s)).norm).aemeasurable.pow_const p).aestronglyMeasurable).sub
        ((hg_cont.aestronglyMeasurable.norm).aemeasurable.pow_const p).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun x : ℝ^[N] ↦ p * (g x + t * h x) ^ (p - 1) * h x) volume :=
      ((((hg_cont.aestronglyMeasurable.add
        (hh_meas.const_mul t)).aemeasurable.pow_const (p - 1)).aestronglyMeasurable).const_mul
        p).mul hh_meas
    have hF_int_t : Integrable (fun x : ℝ^[N] ↦ |g x + t * h x| ^ p - |g x| ^ p) volume := by
      refine Integrable.mono' (hind_int.const_mul
        ((c_max + c_min / 2) ^ p + c_max ^ p)) (hF_meas t) (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
      · rw [Set.indicator_of_mem hx, mul_one, Real.norm_eq_abs]
        have hpos := hpos_on t (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) x hx
        have h1 : |g x + t * h x| ^ p ≤ (c_max + c_min / 2) ^ p := by
          rw [abs_of_pos (by linarith)]
          exact Real.rpow_le_rpow (by linarith) hpos.2 (by linarith)
        have h2 : |g x| ^ p ≤ c_max ^ p := by
          rw [abs_of_pos (hg_pos x)]
          exact Real.rpow_le_rpow (hg_pos x).le (hg_max hx) (by linarith)
        calc |(|g x + t * h x| ^ p) - |g x| ^ p|
            ≤ |g x + t * h x| ^ p + |g x| ^ p := by
              have := abs_sub (|g x + t * h x| ^ p) (|g x| ^ p)
              rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at this
          _ ≤ (c_max + c_min / 2) ^ p + c_max ^ p := add_le_add h1 h2
      · have hx_ge : R ≤ ‖x‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
        rw [Set.indicator_of_notMem hx, mul_zero, hh_supp x hx_ge, mul_zero, add_zero,
          sub_self, norm_zero]
    have hbd : ∀ x : ℝ^[N], ∀ s ∈ closedBall (0 : ℝ) (2 * δ),
        ‖p * (g x + s * h x) ^ (p - 1) * h x‖ ≤
          B₁ * (closedBall (0 : ℝ^[N]) R).indicator (fun _ ↦ (1 : ℝ)) x := fun x s hs ↦ by
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
      · rw [Set.indicator_of_mem hx, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by linarith : 0 < p)]
        have hpos := hpos_on s hs x hx
        rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        have h1 : (g x + s * h x) ^ (p - 1) ≤ (c_max + c_min / 2) ^ (p - 1) :=
          Real.rpow_le_rpow (by linarith) hpos.2 (by linarith)
        dsimp only [B₁]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) (hh_bd x)
          (abs_nonneg _) (by positivity)
      · have hx_ge : R ≤ ‖x‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
        rw [Set.indicator_of_notMem hx, mul_zero, hh_supp x hx_ge, mul_zero, norm_zero]
    have hdiff : ∀ x : ℝ^[N], ∀ s ∈ closedBall (0 : ℝ) (2 * δ),
        HasDerivAt (fun u : ℝ ↦ |g x + u * h x| ^ p - |g x| ^ p)
          (p * (g x + s * h x) ^ (p - 1) * h x) s := fun x s hs ↦ by
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
      · have hpos := hpos_on s hs x hx
        have hlin : HasDerivAt (fun u : ℝ ↦ g x + u * h x) (h x) s := by
          simpa using ((hasDerivAt_id s).mul_const (h x)).const_add (g x)
        have hpow : HasDerivAt (fun u : ℝ ↦ (g x + u * h x) ^ p - |g x| ^ p)
            (p * (g x + s * h x) ^ (p - 1) * h x) s := by
          have hd := (Real.hasDerivAt_rpow_const (p := p) (x := g x + s * h x)
            (Or.inl (ne_of_gt (by linarith)))).comp s hlin
          simpa only [Function.comp_def, mul_assoc] using hd.sub_const (|g x| ^ p)
        refine hpow.congr_of_eventuallyEq ?_
        have hopen : IsOpen {u : ℝ | 0 < g x + u * h x} :=
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
        filter_upwards [hopen.mem_nhds (by linarith : 0 < g x + s * h x)] with u hu
        rw [abs_of_pos hu]
      · have hx_ge : R ≤ ‖x‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
        simp only [hh_supp x hx_ge, mul_zero, add_zero, sub_self]
        exact hasDerivAt_const s (0 : ℝ)
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hcb_nhds
      (Eventually.of_forall hF_meas) hF_int_t hF'_meas
      (Eventually.of_forall hbd) (hind_int.const_mul B₁) (Eventually.of_forall hdiff)).2
    have hmain' := hmain.add_const (∫ x : ℝ^[N], |g x| ^ p)
    have hcongr : (fun s : ℝ ↦ ∫ x : ℝ^[N], |g x + s * h x| ^ p) =
        fun s : ℝ ↦ (∫ x : ℝ^[N], (|g x + s * h x| ^ p - |g x| ^ p)) +
          ∫ x : ℝ^[N], |g x| ^ p := funext hdiff_eq
    rw [hcongr]
    refine hmain'.congr_deriv ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  -- Step 2: Second derivative at `t = 0`.
  set B₂ : ℝ := (p - 1) * (c_max + c_min / 2) ^ (p - 2) * M ^ 2
  have hsecond : HasDerivAt (fun t : ℝ ↦ p * ∫ x : ℝ^[N], (g x + t * h x) ^ (p - 1) * h x)
      (p * (p - 1) * ∫ x : ℝ^[N], (g x) ^ (p - 2) * (h x) ^ 2) 0 := by
    have hcb_nhds : closedBall (0 : ℝ) (2 * δ) ∈ 𝓝 (0 : ℝ) :=
      closedBall_mem_nhds (0 : ℝ) (by positivity)
    have hG_meas : ∀ t : ℝ, AEStronglyMeasurable
        (fun x : ℝ^[N] ↦ (g x + t * h x) ^ (p - 1) * h x) volume := fun t ↦
      (((hg_cont.aestronglyMeasurable.add
        (hh_meas.const_mul t)).aemeasurable.pow_const (p - 1)).aestronglyMeasurable).mul hh_meas
    have hG_int0 : Integrable (fun x : ℝ^[N] ↦ (g x + 0 * h x) ^ (p - 1) * h x) volume := by
      refine Integrable.mono' (hind_int.const_mul (c_max ^ (p - 1) * M))
        (hG_meas 0) (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
      · rw [Set.indicator_of_mem hx, mul_one, zero_mul, add_zero, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (hg_pos x) _)]
        exact mul_le_mul (Real.rpow_le_rpow (hg_pos x).le (hg_max hx) (by linarith))
          (hh_bd x) (abs_nonneg _) (by positivity)
      · have hx_ge : R ≤ ‖x‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
        rw [Set.indicator_of_notMem hx, mul_zero, hh_supp x hx_ge, mul_zero, norm_zero]
    have hG'_meas : AEStronglyMeasurable
        (fun x : ℝ^[N] ↦ (p - 1) * (g x + 0 * h x) ^ (p - 2) * (h x) ^ 2) volume :=
      ((((hg_cont.aestronglyMeasurable.add
        (hh_meas.const_mul 0)).aemeasurable.pow_const (p - 2)).aestronglyMeasurable).const_mul
        (p - 1)).mul (hh_meas.pow 2)
    have hbd2 : ∀ x : ℝ^[N], ∀ s ∈ closedBall (0 : ℝ) (2 * δ),
        ‖(p - 1) * (g x + s * h x) ^ (p - 2) * (h x) ^ 2‖ ≤
          B₂ * (closedBall (0 : ℝ^[N]) R).indicator (fun _ ↦ (1 : ℝ)) x := fun x s hs ↦ by
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
      · rw [Set.indicator_of_mem hx, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by linarith : 0 < p - 1)]
        have hpos := hpos_on s hs x hx
        rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), abs_of_nonneg (sq_nonneg _)]
        have h1 : (g x + s * h x) ^ (p - 2) ≤ (c_max + c_min / 2) ^ (p - 2) :=
          Real.rpow_le_rpow (by linarith) hpos.2 (by linarith)
        have h2 : (h x) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (h x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd x) 2
        dsimp only [B₂]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) h2 (sq_nonneg _)
          (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      · have hx_ge : R ≤ ‖x‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
        simp [Set.indicator_of_notMem hx, hh_supp x hx_ge]
    have hdiff2 : ∀ x : ℝ^[N], ∀ s ∈ closedBall (0 : ℝ) (2 * δ),
        HasDerivAt (fun u : ℝ ↦ (g x + u * h x) ^ (p - 1) * h x)
          ((p - 1) * (g x + s * h x) ^ (p - 2) * (h x) ^ 2) s := fun x s hs ↦ by
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) R
      · have hpos := hpos_on s hs x hx
        have hlin : HasDerivAt (fun u : ℝ ↦ g x + u * h x) (h x) s := by
          simpa using ((hasDerivAt_id s).mul_const (h x)).const_add (g x)
        have hd := ((Real.hasDerivAt_rpow_const (p := p - 1) (x := g x + s * h x)
          (Or.inl (ne_of_gt (by linarith)))).comp s hlin).mul_const (h x)
        refine hd.congr_deriv ?_
        rw [show p - 1 - 1 = p - 2 by ring]; ring
      · have hx_ge : R ≤ ‖x‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
        simp only [hh_supp x hx_ge, mul_zero, sq]
        exact hasDerivAt_const s (0 : ℝ)
    have hmain := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hcb_nhds
      (Eventually.of_forall hG_meas) hG_int0 hG'_meas (Eventually.of_forall hbd2)
      (hind_int.const_mul B₂) (Eventually.of_forall hdiff2)).2).const_mul p
    refine hmain.congr_deriv ?_
    simp only [zero_mul, add_zero]
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  exact ⟨δ, hδ, hfirst, hsecond⟩

private lemma secondDeriv_proj_nonneg {p a G₀ G₁ G₂ V₂ δ F0 F2 : ℝ} {F F' : ℝ → ℝ}
    (hp0 : 0 < p) (ha : 0 ≤ a) (hδ : 0 < δ)
    (hE_ge : ∀ t : ℝ,
      (1 / 2 : ℝ) * G₀ - (1 / p) * F 0 ≤
        (1 / 2 : ℝ) * (1 + a * t ^ 2)⁻¹ * (G₀ + 2 * t * G₁ + t ^ 2 * G₂) -
          (1 / p) * (1 + a * t ^ 2) ^ (-p / 2) * F t)
    (hF0 : F 0 = F0) (hF'0 : F' 0 = p * G₁)
    (hF_d1 : ∀ t ∈ Ioo (-δ) δ, HasDerivAt F (F' t) t)
    (hF_d2 : HasDerivAt F' (p * (p - 1) * F2) 0)
    (ha_mul : a * F0 - a * G₀ = V₂) :
    0 ≤ G₂ + V₂ - (p - 1) * F2 := by
  set q : ℝ → ℝ := fun t ↦ 1 + a * t ^ 2
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by dsimp only [q]; positivity
  have hq_d : ∀ t : ℝ, HasDerivAt q (2 * a * t) t := fun t ↦ by
    refine (((hasDerivAt_pow 2 t).const_mul a).const_add (1 : ℝ)).congr_deriv ?_
    ring
  set φ₁ : ℝ → ℝ := fun t ↦ (q t)⁻¹
  set φ₁' : ℝ → ℝ := fun t ↦ -(2 * a * t) * ((q t) ^ 2)⁻¹
  have hφ₁_d : ∀ t : ℝ, HasDerivAt φ₁ (φ₁' t) t := fun t ↦ by
    refine ((hq_d t).inv (hq_pos t).ne').congr_deriv ?_
    dsimp only [φ₁']; rw [div_eq_mul_inv]
  set φ₂ : ℝ → ℝ := fun t ↦ (q t) ^ (-p / 2)
  set φ₂' : ℝ → ℝ := fun t ↦ (-p * a * t) * (q t) ^ (-p / 2 - 1)
  have hφ₂_d : ∀ t : ℝ, HasDerivAt φ₂ (φ₂' t) t := fun t ↦ by
    have hd := (Real.hasDerivAt_rpow_const (p := -p / 2) (x := q t)
      (Or.inl (hq_pos t).ne')).comp t (hq_d t)
    refine hd.congr_deriv ?_
    dsimp only [φ₂']; ring
  set Q : ℝ → ℝ := fun t ↦ G₀ + 2 * t * G₁ + t ^ 2 * G₂
  set Q' : ℝ → ℝ := fun t ↦ 2 * G₁ + 2 * t * G₂
  have hQ_d : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * G₁) (2 * G₁) t :=
      (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const G₁).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * G₂) (2 * t * G₂) t :=
      ((hasDerivAt_pow 2 t).mul_const G₂).congr_deriv (by ring)
    exact (((hasDerivAt_const t G₀).add h1).add h2).congr_deriv (by dsimp only [Q']; ring)
  set E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (φ₁ t * Q t) - (1 / p) * (φ₂ t * F t)
  set E' : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (φ₁' t * Q t + φ₁ t * Q' t) - (1 / p) * (φ₂' t * F t + φ₂ t * F' t)
  have hE_d : ∀ t ∈ Ioo (-δ) δ, HasDerivAt E (E' t) t := fun t ht ↦
    (((hφ₁_d t).mul (hQ_d t)).const_mul (1 / 2 : ℝ)).sub
      (((hφ₂_d t).mul (hF_d1 t ht)).const_mul (1 / p))
  have hE'0 : E' 0 = 0 := by
    dsimp only [E', φ₁, φ₁', φ₂, φ₂', Q, Q', q]
    simp only [sq, mul_zero, add_zero, inv_one, Real.one_rpow, zero_mul, neg_zero, one_mul, hF'0]
    field_simp [hp0.ne']; ring
  have hφ₁'_d0 : HasDerivAt φ₁' (-2 * a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * a * t)) (-(2 * a)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((q t) ^ 2)⁻¹) 0 0 :=
      (((hq_d 0).pow 2).inv (pow_ne_zero 2 (hq_pos 0).ne')).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [q]; norm_num
  have hφ₂'_d0 : HasDerivAt φ₂' (-p * a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -p * a * t) (-p * a) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (-p * a)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (q t) ^ (-p / 2 - 1)) 0 0 :=
      ((Real.hasDerivAt_rpow_const (p := -p / 2 - 1) (x := q 0)
        (Or.inl (hq_pos 0).ne')).comp 0 (hq_d 0)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [q]; simp [Real.one_rpow]
  have hQ'_d0 : HasDerivAt Q' (2 * G₂) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * G₂) (2 * G₂) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const G₂).congr_deriv (by ring)
    exact ((hasDerivAt_const (0 : ℝ) (2 * G₁)).add h2).congr_deriv (by ring)
  have hE''_d : HasDerivAt E' (G₂ + V₂ - (p - 1) * F2) 0 := by
    have hA1 := hφ₁'_d0.mul (hQ_d 0)
    have hA2 := (hφ₁_d 0).mul hQ'_d0
    have hB1 := hφ₂'_d0.mul (hF_d1 0 ⟨neg_lt_zero.mpr hδ, hδ⟩)
    have hB2 := (hφ₂_d 0).mul hF_d2
    have hd := ((hA1.add hA2).const_mul (1 / 2 : ℝ)).sub ((hB1.add hB2).const_mul (1 / p))
    refine hd.congr_deriv ?_
    dsimp only [φ₁, φ₁', φ₂, φ₂', Q, Q', q]
    simp only [sq, mul_zero, add_zero, inv_one, Real.one_rpow, zero_mul, neg_zero, one_mul, hF0]
    have hcomb :
        (1 / 2 : ℝ) * (-2 * a * G₀ + 2 * G₂) -
          (1 / p) * (-p * a * F0 + p * (p - 1) * F2) =
        G₂ + (a * F0 - a * G₀) - (p - 1) * F2 := by
      field_simp [hp0.ne']; ring
    linarith [hcomb, ha_mul]
  have hE_min : ∀ t ∈ Ioo (-δ) δ, E 0 ≤ E t := fun t _ ↦ by
    have h0 : E 0 = (1 / 2 : ℝ) * G₀ - (1 / p) * F 0 := by
      dsimp only [E, φ₁, φ₂, Q, q]; simp [Real.one_rpow]
    have ht : E t = (1 / 2 : ℝ) * (1 + a * t ^ 2)⁻¹ * (G₀ + 2 * t * G₁ + t ^ 2 * G₂) -
        (1 / p) * (1 + a * t ^ 2) ^ (-p / 2) * F t := by
      dsimp only [E, φ₁, φ₂, Q, q]; ring
    rw [h0, ht]
    exact hE_ge t
  exact secondDeriv_nonneg_of_isLocalMin hδ hE_min hE_d hE'0 hE''_d

private lemma norm_smul_add_smul_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y : F) (s t : ℝ) :
    ‖s • (x + t • y)‖ ^ 2 = s ^ 2 * (‖x‖ ^ 2 + 2 * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma exists_w1p0_lincomb_top {N : ℕ} (s t : ℝ) (u v : H₀¹(⊤Ω[N])) :
    ∃ w : H₀¹(⊤Ω[N]),
      W1p.value (w : H¹(⊤Ω[N])) =
        s • (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N]))) ∧
      W1p.gradient (w : H¹(⊤Ω[N])) =
        s • (W1p.gradient (u : H¹(⊤Ω[N])) + t • W1p.gradient (v : H¹(⊤Ω[N]))) := by
  refine ⟨⟨s • ((u : H¹(⊤Ω[N])) + t • (v : H¹(⊤Ω[N]))),
    Submodule.smul_mem _ s (Submodule.add_mem _ u.property
        (Submodule.smul_mem _ t v.property))⟩, ?_, ?_⟩
  · change W1p.value (s • ((u : H¹(⊤Ω[N])) + t • (v : H¹(⊤Ω[N])))) = _
    rw [map_smul, map_add, map_smul]
  · change W1p.gradient (s • ((u : H¹(⊤Ω[N])) + t • (v : H¹(⊤Ω[N])))) = _
    rw [map_smul, map_add, map_smul]

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

private lemma rpow_neg_half_rpow {x p : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ p = x ^ (-p / 2) := by
  rw [← Real.rpow_mul hx.le]
  congr 1; ring

private lemma setIntegral_top_eq {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma ae_eq_volume_of_restrict_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma restrict_top_ae_eq_of_volume {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume] g) : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma autonomousEnergy_top_eq {N : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p u =
      (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  rw [autonomousEnergy_def]
  exact congrArg (fun I : ℝ ↦ (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 - (1 / p) * I)
    (setIntegral_top_eq _)

private lemma value_ae_of_eq_lincomb {N : ℕ} {s t : ℝ} {w u v : H₀¹(⊤Ω[N])}
    (hval : W1p.value (w : H¹(⊤Ω[N])) =
      s • (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N])))) :
    (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ s * (W1p.value (u : H¹(⊤Ω[N])) x + t * W1p.value (v : H¹(⊤Ω[N])) x) := by
  rw [hval]
  have hs := ae_eq_volume_of_restrict_top
    (Lp.coeFn_smul s (W1p.value (u : H¹(⊤Ω[N])) + t • W1p.value (v : H¹(⊤Ω[N]))))
  have ha := ae_eq_volume_of_restrict_top
    (Lp.coeFn_add (W1p.value (u : H¹(⊤Ω[N]))) (t • W1p.value (v : H¹(⊤Ω[N]))))
  have ht := ae_eq_volume_of_restrict_top
    (Lp.coeFn_smul t (W1p.value (v : H¹(⊤Ω[N]))))
  filter_upwards [hs, ha, ht] with x hsx hax htx
  rw [hsx, Pi.smul_apply, smul_eq_mul, hax, Pi.add_apply, htx, Pi.smul_apply, smul_eq_mul]

private lemma energy_proj_ge_of_minimizer {N : ℕ} {p ρ : ℝ} (hp : IsMassSubcritical N p)
    (hρ : 0 < ρ) {u ψ : H₀¹(⊤Ω[N])} (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))
    (horth : ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (ψ : H¹(⊤Ω[N]))⟫_ℝ = 0)
    {g h : ℝ^[N] → ℝ} (hgu : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g)
    (hh_ae : (W1p.value (ψ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] h) (t : ℝ) :
    (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * (∫ x : ℝ^[N], |g x + 0 * h x| ^ p) ≤
      (1 / 2 : ℝ) * (1 + (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * t ^ 2)⁻¹ *
          (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
            2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
            t ^ 2 * ‖W1p.gradient (ψ : H¹(⊤Ω[N]))‖ ^ 2) -
        (1 / p) * (1 + (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * t ^ 2) ^ (-p / 2) *
          (∫ x : ℝ^[N], |g x + t * h x| ^ p) := by
  let a : ℝ := ‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2
  have ha_nn : 0 ≤ a := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hden_pos : 0 < 1 + a * t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg ha_nn (sq_nonneg t))
  let s : ℝ := (1 + a * t ^ 2) ^ (-(1 / 2 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hden_pos _
  have hs_sq : s ^ 2 = (1 + a * t ^ 2)⁻¹ := rpow_neg_half_sq hden_pos
  have hs_pow : s ^ p = (1 + a * t ^ 2) ^ (-p / 2) := rpow_neg_half_rpow hden_pos
  have hu_norm_sq : ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 = ρ ^ 2 := by
    rw [mem_massSphere_iff.mp hu_sph]
  obtain ⟨w, hw_val, hw_grad⟩ := exists_w1p0_lincomb_top s t u ψ
  have hw_sph : w ∈ massSphere ⊤Ω[N] ρ := by
    rw [mem_massSphere_iff]
    refine (sq_eq_sq₀ (norm_nonneg _) hρ.le).mp ?_
    rw [hw_val, norm_smul_add_smul_sq, hs_sq, horth, hu_norm_sq]
    have hfac : ρ ^ 2 + 2 * t * 0 + t ^ 2 * ‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 =
        ρ ^ 2 * (1 + a * t ^ 2) := by
      change ρ ^ 2 + 2 * t * 0 + t ^ 2 * ‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 =
        ρ ^ 2 * (1 + (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * t ^ 2)
      have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
      field_simp [hρ2]; ring
    rw [hfac, inv_mul_eq_div, mul_div_cancel_right₀ _ hden_pos.ne']
  have hw_ae : (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ s * (g x + t * h x) := by
    filter_upwards [value_ae_of_eq_lincomb hw_val, hgu, hh_ae] with x h1 h2 h3
    rw [h1, h2, h3]
  have hw_grad_sq : ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 =
      (1 + a * t ^ 2)⁻¹ * (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
        2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
        t ^ 2 * ‖W1p.gradient (ψ : H¹(⊤Ω[N]))‖ ^ 2) :=
    calc ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2
        = ‖s • (W1p.gradient (u : H¹(⊤Ω[N])) + t • W1p.gradient (ψ : H¹(⊤Ω[N])))‖ ^ 2 :=
          congrArg (fun z ↦ ‖z‖ ^ 2) hw_grad
      _ = s ^ 2 * (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
            2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
            t ^ 2 * ‖W1p.gradient (ψ : H¹(⊤Ω[N]))‖ ^ 2) :=
          norm_smul_add_smul_sq _ _ s t
      _ = _ := congrArg (· * _) hs_sq
  have hw_pot : (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) =
      (1 + a * t ^ 2) ^ (-p / 2) * (∫ x : ℝ^[N], |g x + t * h x| ^ p) := by
    calc (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p)
        = ∫ x : ℝ^[N], s ^ p * |g x + t * h x| ^ p :=
          integral_congr_ae (hw_ae.mono fun x hx ↦ by
            dsimp only; rw [hx, abs_mul, abs_of_pos hs_pos,
              Real.mul_rpow hs_pos.le (abs_nonneg _)])
      _ = s ^ p * (∫ x : ℝ^[N], |g x + t * h x| ^ p) := integral_const_mul _ _
      _ = (1 + a * t ^ 2) ^ (-p / 2) * (∫ x : ℝ^[N], |g x + t * h x| ^ p) := by rw [hs_pow]
  have hE_eq : autonomousEnergy ⊤Ω[N] p w =
      (1 / 2 : ℝ) * (1 + a * t ^ 2)⁻¹ *
          (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
            2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
            t ^ 2 * ‖W1p.gradient (ψ : H¹(⊤Ω[N]))‖ ^ 2) -
        (1 / p) * (1 + a * t ^ 2) ^ (-p / 2) * (∫ x : ℝ^[N], |g x + t * h x| ^ p) :=
    calc autonomousEnergy ⊤Ω[N] p w
        = (1 / 2 : ℝ) * ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 -
            (1 / p) * ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p :=
          autonomousEnergy_top_eq p w
      _ = (1 / 2 : ℝ) * ((1 + a * t ^ 2)⁻¹ *
            (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
              2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
              t ^ 2 * ‖W1p.gradient (ψ : H¹(⊤Ω[N]))‖ ^ 2)) -
            (1 / p) * ((1 + a * t ^ 2) ^ (-p / 2) * (∫ x : ℝ^[N], |g x + t * h x| ^ p)) :=
          congrArg₂ (fun x y : ℝ ↦ (1 / 2 : ℝ) * x - (1 / p) * y) hw_grad_sq hw_pot
      _ = (1 / 2 : ℝ) * (1 + a * t ^ 2)⁻¹ *
            (‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
              2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ +
              t ^ 2 * ‖W1p.gradient (ψ : H¹(⊤Ω[N]))‖ ^ 2) -
            (1 / p) * (1 + a * t ^ 2) ^ (-p / 2) * (∫ x : ℝ^[N], |g x + t * h x| ^ p) :=
          congrArg₂ (· - ·) (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
  have hE0_eq : autonomousEnergy ⊤Ω[N] p u =
      (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * (∫ x : ℝ^[N], |g x + 0 * h x| ^ p) := by
    rw [autonomousEnergy_top_eq]
    have hpot0 : (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) =
        ∫ x : ℝ^[N], |g x + 0 * h x| ^ p :=
      integral_congr_ae (hgu.mono fun x hx ↦ by dsimp only; rw [hx, zero_mul, add_zero])
    exact congrArg (fun I : ℝ ↦ (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 - (1 / p) * I)
      hpot0
  have hmin : autonomousEnergy ⊤Ω[N] p u ≤ autonomousEnergy ⊤Ω[N] p w := by
    rw [hu_min]
    exact csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ) ⟨w, hw_sph, rfl⟩
  exact le_of_eq_of_le hE0_eq.symm (hmin.trans_eq hE_eq)

/-- **Second variation inequality** at a positive mass-sphere minimizer `u`: for every bounded,
compactly supported perturbation `ψ ∈ H₀¹(ℝ^N)` that is `L²`-orthogonal to `u`,
`‖∇ψ‖² + λ ‖ψ‖² - (p - 1) ∫ g^{p-2} h² ≥ 0`. -/
theorem secondVariation_nonneg_of_minimizer {N : ℕ} {p ρ lam : ℝ} (hp : IsMassSubcritical N p)
    (hρ : 0 < ρ) {u : H₀¹(⊤Ω[N])} (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))
    (hsol : IsAutonomousLimitSol p lam u)
    {g : ℝ^[N] → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hgu : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g)
    {ψ : H₀¹(⊤Ω[N])} (horth : ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (ψ : H¹(⊤Ω[N]))⟫_ℝ = 0)
    {h : ℝ^[N] → ℝ} (hh_ae : (W1p.value (ψ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] h)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hh_bd : ∀ x : ℝ^[N], |h x| ≤ M) (hh_supp : ∀ x : ℝ^[N], R ≤ ‖x‖ → h x = 0) :
    0 ≤ ‖W1p.gradient (ψ : H¹(⊤Ω[N]))‖ ^ 2 + lam * ‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 -
      (p - 1) * ∫ x : ℝ^[N], (g x) ^ (p - 2) * (h x) ^ 2 := by
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hu_norm_sq : ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 = ρ ^ 2 := by
    rw [mem_massSphere_iff.mp hu_sph]
  have hu_lp_int : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume := by
    have hmem := memLp_value_of_isMassSubcritical hp u
    simpa only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs,
      ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hg_int : Integrable (fun x : ℝ^[N] ↦ |g x| ^ p) volume :=
    hu_lp_int.congr (hgu.mono fun x hx ↦ by dsimp only; rw [hx])
  have hh_meas : AEStronglyMeasurable h volume := by
    have hm : AEStronglyMeasurable (W1p.value (ψ : H¹(⊤Ω[N]))) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.value (ψ : H¹(⊤Ω[N])))
    exact hm.congr hh_ae
  have hEL_u : ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 + lam * ρ ^ 2 = ∫ x : ℝ^[N], |g x| ^ p := by
    have htest := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol) u).2.2
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top, setIntegral_univ,
      real_inner_self_eq_norm_sq, hu_norm_sq] at htest
    rw [htest]
    refine integral_congr_ae (hgu.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, abs_of_pos (hg_pos x)]
    conv_rhs => rw [show p = (p - 2) + 1 + 1 by ring, Real.rpow_add (hg_pos x),
      Real.rpow_add (hg_pos x), Real.rpow_one]
  have hEL_ψ : ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x : ℝ^[N], (g x) ^ (p - 1) * h x := by
    have htest := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol) ψ).2.2
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top, setIntegral_univ,
      horth, mul_zero] at htest
    rw [htest]
    refine integral_congr_ae (hgu.mp (hh_ae.mono fun x hx1 hx2 ↦ ?_))
    dsimp only; rw [hx1, hx2, abs_of_pos (hg_pos x)]
    have hpow : (g x) ^ (p - 2) * g x = (g x) ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (hg_pos x), Real.rpow_one]
    rw [hpow]
  obtain ⟨δ, hδ, hF_d1, hF_d2⟩ := hasDerivAt_pot_first_second hp2 hg_cont hg_pos hg_int hh_meas
    hR hM hh_bd hh_supp
  have hF0 : (∫ x : ℝ^[N], |g x + 0 * h x| ^ p) = ∫ x : ℝ^[N], |g x| ^ p := by
    simp only [zero_mul, add_zero]
  have hF'0 : p * ∫ x : ℝ^[N], (g x + 0 * h x) ^ (p - 1) * h x =
      p * ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (ψ : H¹(⊤Ω[N]))⟫_ℝ := by
    simp only [zero_mul, add_zero]; rw [hEL_ψ]
  have ha_mul :
      (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * (∫ x : ℝ^[N], |g x| ^ p) -
        (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 =
      lam * ‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 := by
    have hdiff : (∫ x : ℝ^[N], |g x| ^ p) - ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 = lam * ρ ^ 2 := by
      linarith [hEL_u]
    calc (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * (∫ x : ℝ^[N], |g x| ^ p) -
            (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2
        = (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) *
            ((∫ x : ℝ^[N], |g x| ^ p) - ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2) := by ring
      _ = (‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 / ρ ^ 2) * (lam * ρ ^ 2) := by rw [hdiff]
      _ = lam * ‖W1p.value (ψ : H¹(⊤Ω[N]))‖ ^ 2 := by field_simp [pow_ne_zero 2 hρ.ne']
  exact secondDeriv_proj_nonneg hp0 (div_nonneg (sq_nonneg _) (sq_nonneg _)) hδ
    (energy_proj_ge_of_minimizer hp hρ hu_sph hu_min horth hgu hh_ae)
    hF0 hF'0 hF_d1 hF_d2 ha_mul

end SecondVariation

/-! ### Compactly supported radial Lipschitz test functions in `H₀¹(ℝ^N)` -/

section RadialTestFunctions

/-- Every compactly supported radial Lipschitz function `f : ℝ → ℝ` with measurable bounded
derivative `f'` away from a finite set `S` lifts to `H₀¹(ℝ^{n+1})` with exact a.e. value
`x ↦ f ‖x‖` and a.e. weak gradient `x ↦ (f' ‖x‖ / ‖x‖) • x`. -/
theorem exists_w1p0_radial_of_lipschitz {n : ℕ} {f f' : ℝ → ℝ} {R : ℝ} {K : ℝ≥0}
    {S : Finset ℝ} (hR : 0 < R) (hf_lip : LipschitzWith K f)
    (hf_supp : ∀ r : ℝ, R ≤ r → f r = 0)
    (hf'_meas : Measurable f') (hf'_bd : ∀ r : ℝ, |f' r| ≤ K)
    (hf'_supp : ∀ r : ℝ, R ≤ r → f' r = 0)
    (hf_deriv : ∀ r : ℝ, 0 < r → r ∉ S → HasDerivAt f (f' r) r) :
    ∃ ψ : H₀¹(⊤Ω[n + 1]),
      (W1p.value (ψ : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] (fun x ↦ f ‖x‖) ∧
      (W1p.gradient (ψ : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ^[n + 1]) =ᵐ[volume]
        (fun x ↦ (f' ‖x‖ / ‖x‖) • x) := by
  let F : ℝ^[n + 1] → ℝ := fun x ↦ f ‖x‖
  let G : ℝ^[n + 1] → ℝ^[n + 1] := fun x ↦ (f' ‖x‖ / ‖x‖) • x
  let D : ℝ^[n + 1] → ℝ^[n + 1] →L[ℝ] ℝ := fun x ↦ innerSL ℝ (G x)
  have hF_lip : LipschitzWith K F :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hnorm : dist ‖x‖ ‖y‖ ≤ dist x y := by
        rw [Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le x y
      exact (hf_lip.dist_le_mul ‖x‖ ‖y‖).trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
  have hF_loc : LocallyLipschitzOn (⊤Ω[n + 1] : Set ℝ^[n + 1]) F :=
    fun x _ ↦ ⟨K, univ, Filter.univ_mem, hF_lip.lipschitzOnWith⟩
  have hnull : volume ({(0 : ℝ^[n + 1])} ∪ ⋃ r ∈ S, sphere (0 : ℝ^[n + 1]) r) = 0 := by
    rw [measure_union_null_iff]
    refine ⟨measure_singleton 0, ?_⟩
    exact measure_biUnion_null_iff S.countable_toSet |>.mpr fun r _ ↦
      Measure.addHaar_sphere volume 0 r
  have hae_fderiv : ∀ᵐ x ∂volume, x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]) → HasFDerivAt F (D x) x := by
    have hcomp := compl_mem_ae_iff.mpr hnull
    filter_upwards [hcomp] with x hx _
    have hx_ne : x ≠ 0 := fun h0 ↦ hx (Or.inl h0)
    have hx_notS : ‖x‖ ∉ S := fun hmem ↦
      hx (Or.inr (Set.mem_biUnion hmem (by simp)))
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have h1 := (hf_deriv ‖x‖ hnorm_pos hx_notS).comp_hasFDerivAt x (hasFDerivAt_norm_of_ne hx_ne)
    refine h1.congr_fderiv ?_
    ext v
    simp only [D, G, smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, div_eq_mul_inv]
    ring
  have hweak : HasWeakFDerivOn volume ⊤Ω[n + 1] F D := hF_loc.hasWeakFDerivOn hae_fderiv
  have hF_bd : ∀ x : ℝ^[n + 1], |F x| ≤ K * R := fun x ↦ by
    by_cases hx : ‖x‖ < R
    · have h0 := hf_supp R le_rfl
      have h1 := hf_lip.dist_le_mul ‖x‖ R
      rw [Real.dist_eq, Real.dist_eq, h0, sub_zero,
        abs_of_neg (by linarith : ‖x‖ - R < 0)] at h1
      have hle : -(‖x‖ - R) ≤ R := by linarith [norm_nonneg x]
      exact h1.trans (mul_le_mul_of_nonneg_left hle K.coe_nonneg)
    · push Not at hx
      rw [show F x = 0 from hf_supp ‖x‖ hx, abs_zero]
      positivity
  have hG_bd : ∀ x : ℝ^[n + 1], ‖G x‖ ≤ K := fun x ↦ by
    by_cases hx : x = 0
    · simp [G, hx]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      simp only [G, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn,
        div_mul_cancel₀ _ hn.ne']
      exact hf'_bd ‖x‖
  have hind_memLp : MemLp
      (fun x : ℝ^[n + 1] ↦ (closedBall (0 : ℝ^[n + 1]) R).indicator (fun _ ↦ (1 : ℝ)) x)
      2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
      (Or.inr (isCompact_closedBall (0 : ℝ^[n + 1]) R).measure_lt_top.ne)
  have hF_memLp : MemLp F 2 (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    refine (hind_memLp.const_mul (K * R)).mono' hF_lip.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : ℝ^[n + 1]) R
    · rw [Set.indicator_of_mem hx, mul_one, Real.norm_eq_abs]; exact hF_bd x
    · have hx_ge : R ≤ ‖x‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
      rw [Set.indicator_of_notMem hx, mul_zero, show F x = 0 from hf_supp ‖x‖ hx_ge, norm_zero]
  have hG_meas : Measurable G :=
    ((hf'_meas.comp continuous_norm.measurable).div continuous_norm.measurable).smul measurable_id
  have hD_meas : AEStronglyMeasurable D volume :=
    ((InnerProductSpace.toDual ℝ ℝ^[n + 1]).continuous.comp_aestronglyMeasurable
      hG_meas.aestronglyMeasurable)
  have hD_memLp : MemLp D 2 (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    refine (hind_memLp.const_mul (K : ℝ)).mono' hD_meas (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : ℝ^[n + 1]) R
    · rw [Set.indicator_of_mem hx, mul_one]
      have hnorm : ‖D x‖ = ‖G x‖ := by
        change ‖(InnerProductSpace.toDual ℝ ℝ^[n + 1]) (G x)‖ = ‖G x‖
        exact LinearIsometryEquiv.norm_map _ _
      rw [hnorm]; exact hG_bd x
    · have hx_ge : R ≤ ‖x‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
      rw [Set.indicator_of_notMem hx, mul_zero]
      have hGx : G x = 0 := by simp [G, hf'_supp ‖x‖ hx_ge]
      simp [D, hGx]
  obtain ⟨v, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hF_memLp hD_memLp hweak
  simp only [Opens.coe_top, Measure.restrict_univ] at hv_val hv_grad
  refine ⟨⟨v, W1p.mem_w1p0Submodule_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v⟩, hv_val, ?_⟩
  filter_upwards [hv_grad] with x hx
  rw [hx]
  change (InnerProductSpace.toDual ℝ ℝ^[n + 1]).symm ((InnerProductSpace.toDual ℝ ℝ^[n + 1]) (G x))
    = G x
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- Polar integration identity for radial functions on `ℝ^{n+1}`. -/
theorem radial_integral_eq {n : ℕ} (f : ℝ → ℝ) :
    (∫ x : ℝ^[n + 1], f ‖x‖) =
      ((n + 1 : ℕ) : ℝ) * volume.real (ball (0 : ℝ^[n + 1]) 1) *
        ∫ r in Ioi (0 : ℝ), r ^ n * f r := by
  have h := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure ℝ^[n + 1])) f
  have hdim : Module.finrank ℝ ℝ^[n + 1] = n + 1 := finrank_euclideanSpace_fin
  rw [hdim] at h
  simpa only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, mul_assoc] using h

end RadialTestFunctions

/-! ### Rescaling a positive radial mass-sphere minimizer to frequency `λ = 1` -/

section RescalingToLamOne

private lemma integral_comp_smul_real {N : ℕ} {t : ℝ} (ht : 0 < t) (g : ℝ^[N] → ℝ) :
    (∫ x : ℝ^[N], g (t • x)) = t ^ (-(N : ℝ)) * ∫ x : ℝ^[N], g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g t (hR := ht.le), finrank_euclideanSpace_fin,
    smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma value_smul_dilateUniv_ae {N : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    (W1p.value ((c • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[volume] fun x ↦ c * W1p.value (u : H¹(⊤Ω[N])) (t • x) := by
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hval : W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      c • W1p.value (v : H¹(⊤Ω[N])) :=
    map_smul W1p.value c (v : H¹(⊤Ω[N]))
  change (W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] _
  rw [hval]
  have hsm := ae_eq_volume_of_restrict_top (Lp.coeFn_smul c (W1p.value (v : H¹(⊤Ω[N]))))
  filter_upwards [hsm, W1p0.value_dilateUniv_ae (N := N) t ht u] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

private lemma gradient_smul_dilateUniv_ae {N : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    (W1p.gradient ((c • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) :
        ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (c * t) • W1p.gradient (u : H¹(⊤Ω[N])) (t • x) := by
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hgrad : W1p.gradient ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      c • W1p.gradient (v : H¹(⊤Ω[N])) :=
    map_smul W1p.gradient c (v : H¹(⊤Ω[N]))
  change (W1p.gradient ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] _
  rw [hgrad]
  have hsm := ae_eq_volume_of_restrict_top (Lp.coeFn_smul c (W1p.gradient (v : H¹(⊤Ω[N]))))
  filter_upwards [hsm, W1p0.gradient_dilateUniv_ae (N := N) t ht u] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_smul]

private lemma integral_abs_rpow_smul_dilate {N : ℕ} {c t p : ℝ} (hc : 0 < c) (ht : 0 < t)
    {f g : ℝ^[N] → ℝ} (hae : f =ᵐ[volume] fun x ↦ c * g (t • x)) :
    (∫ x : ℝ^[N], |f x| ^ p) = (c ^ p * t ^ (-(N : ℝ))) * ∫ x : ℝ^[N], |g x| ^ p := by
  have heq : (fun x : ℝ^[N] ↦ |f x| ^ p) =ᵐ[volume] fun x ↦ c ^ p * |g (t • x)| ^ p :=
    hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [integral_congr_ae heq, integral_const_mul,
    integral_comp_smul_real ht (fun x ↦ |g x| ^ p), ← mul_assoc]

private lemma scale_energy_eq {p k a b x y : ℝ} (hx : x = k * a) (hy : y = k * b) :
    (1 / 2 : ℝ) * x - (1 / p) * y = k * ((1 / 2 : ℝ) * a - (1 / p) * b) := by
  rw [hx, hy]; ring

private lemma inner_l2_scale_real {N : ℕ} {c t : ℝ} (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))}
    (hf : (f₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ c * f₂ (t • x))
    (hg : (g₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ g₂ (t • x)) :
    ⟪f₁, g₁⟫_ℝ = (c * t ^ (-(N : ℝ))) * ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    setIntegral_top_eq, setIntegral_top_eq]
  have hae : (fun x : ℝ^[N] ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ c * ⟪f₂ (t • x), g₂ (t • x)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only at hxf hxg ⊢
      rw [hxf, hxg, ← smul_eq_mul c, real_inner_smul_left])
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_real ht (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ), ← mul_assoc]

private lemma inner_gradient_scale_vec {N : ℕ} {c t : ℝ} (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : Lp ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))}
    (hf : (f₁ : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ (c * t) • f₂ (t • x))
    (hg : (g₁ : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ t • g₂ (t • x)) :
    ⟪f₁, g₁⟫_ℝ = (c * t ^ 2 * t ^ (-(N : ℝ))) * ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    setIntegral_top_eq, setIntegral_top_eq]
  have hae : (fun x : ℝ^[N] ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ (c * t ^ 2) * ⟪f₂ (t • x), g₂ (t • x)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only at hxf hxg ⊢
      rw [hxf, hxg, real_inner_smul_left, real_inner_smul_right]; ring)
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_real ht (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ), ← mul_assoc]

private lemma integrable_and_integral_nonlin_scale {N : ℕ} {p c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : ℝ^[N] → ℝ}
    (hf : f₁ =ᵐ[volume] fun x ↦ c * f₂ (t • x))
    (hg : g₁ =ᵐ[volume] fun x ↦ g₂ (t • x))
    (hint : Integrable (fun x : ℝ^[N] ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x) volume) :
    Integrable (fun x : ℝ^[N] ↦ |f₁ x| ^ (p - 2) * f₁ x * g₁ x) volume ∧
      (∫ x : ℝ^[N], |f₁ x| ^ (p - 2) * f₁ x * g₁ x) =
        (c ^ (p - 1) * t ^ (-(N : ℝ))) * ∫ x : ℝ^[N], |f₂ x| ^ (p - 2) * f₂ x * g₂ x := by
  have hc_pow : c ^ (p - 2) * c = c ^ (p - 1) := by
    calc c ^ (p - 2) * c = c ^ (p - 2) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = c ^ ((p - 2) + 1) := (Real.rpow_add hc (p - 2) 1).symm
      _ = c ^ (p - 1) := by congr 1; ring
  have hae : (fun x : ℝ^[N] ↦ |f₁ x| ^ (p - 2) * f₁ x * g₁ x) =ᵐ[volume]
      fun x ↦ c ^ (p - 1) * (|f₂ (t • x)| ^ (p - 2) * f₂ (t • x) * g₂ (t • x)) :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only
      rw [hxf, hxg, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _), ← hc_pow]
      ring)
  refine ⟨((hint.comp_smul ht.ne').const_mul (c ^ (p - 1))).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_real ht (fun x ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x), ← mul_assoc]

private lemma weak_scale_one_alg {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ lam c t rN : ℝ}
    (htl : t ^ 2 * lam = 1)
    (ha : a₁ = c * t ^ 2 * rN * a₂) (hb : b₁ = c * rN * b₂)
    (hc1 : c₁ = 0) (hc2 : c₂ = 0) (hd : d₁ = c * t ^ 2 * rN * d₂)
    (h0 : a₂ + lam * b₂ + c₂ = d₂) :
    a₁ + 1 * b₁ + c₁ = d₁ := by
  rw [ha, hb, hc1, hd]
  rw [hc2, add_zero] at h0
  rw [← h0]
  have hmul : c * rN * b₂ = c * (t ^ 2 * lam) * rN * b₂ := by rw [htl, mul_one]
  linarith

/-- Exact $L^2$-norm and autonomous-energy scaling under the frequency-normalizing dilation
`c • D_t u` with `c = λ^{-1/(p-2)}` and `t = (√λ)⁻¹`. -/
theorem autonomousEnergy_smul_dilateUniv {N : ℕ} {p lam : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (u : H₀¹(⊤Ω[N])) :
    let c : ℝ := lam ^ (-(1 / (p - 2)))
    let t : ℝ := (√lam)⁻¹
    let ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
    ‖W1p.value ((c • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ =
      lam ^ ((N : ℝ) / 4 - 1 / (p - 2)) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ∧
    autonomousEnergy ⊤Ω[N] p (c • W1p0.dilateUniv (N := N) t ht u) =
      (c ^ p * t ^ (-(N : ℝ))) * autonomousEnergy ⊤Ω[N] p u := by
  intro c t ht
  have hc : 0 < c := Real.rpow_pos_of_pos hlam _
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have ht_eq : t = lam ^ (-(1 / 2 : ℝ)) := by
    dsimp only [t]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
  have ht_sq : t ^ 2 = lam⁻¹ := by
    dsimp only [t]; rw [inv_pow, Real.sq_sqrt hlam.le]
  have hc_p2 : c ^ (p - 2) = lam⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul hlam.le, show -(1 / (p - 2)) * (p - 2) = -1 by field_simp [hp2],
      Real.rpow_neg_one]
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  constructor
  · have hval : W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
        c • W1p.value (v : H¹(⊤Ω[N])) :=
      map_smul W1p.value c (v : H¹(⊤Ω[N]))
    change ‖W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ = _
    rw [hval, norm_smul, Real.norm_of_nonneg hc.le, W1p0.norm_value_dilateUniv (N := N) t ht u,
      ← mul_assoc]
    congr 1
    rw [ht_eq, ← Real.rpow_mul hlam.le]
    dsimp only [c]
    rw [← Real.rpow_add hlam]
    congr 1; ring
  · have hgrad : ‖W1p.gradient ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 =
        (c ^ p * t ^ (-(N : ℝ))) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
      have hg : W1p.gradient ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
          c • W1p.gradient (v : H¹(⊤Ω[N])) :=
        map_smul W1p.gradient c (v : H¹(⊤Ω[N]))
      rw [hg, norm_smul, Real.norm_of_nonneg hc.le, W1p0.norm_gradient_dilateUniv (N := N) t ht u,
        ← mul_assoc, mul_pow]
      congr 1
      rw [mul_pow, ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.le]
      have ht_split : t ^ ((1 - (N : ℝ) / 2) * (2 : ℕ)) = t ^ 2 * t ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring
      have hc_split : c ^ 2 * t ^ 2 = c ^ p := by
        rw [ht_sq, ← hc_p2, ← Real.rpow_natCast c 2, ← Real.rpow_add hc]; congr 1; push_cast; ring
      rw [ht_split, ← mul_assoc, hc_split]
    have hpot : (∫ x : ℝ^[N], |W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =
        (c ^ p * t ^ (-(N : ℝ))) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
      integral_abs_rpow_smul_dilate hc ht (value_smul_dilateUniv_ae c ht u)
    calc autonomousEnergy ⊤Ω[N] p (c • v)
        = (1 / 2 : ℝ) * ‖W1p.gradient ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 -
            (1 / p) * ∫ x : ℝ^[N], |W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p :=
          autonomousEnergy_top_eq p (c • v)
      _ = (c ^ p * t ^ (-(N : ℝ))) *
            ((1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 -
              (1 / p) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) :=
          scale_energy_eq hgrad hpot
      _ = (c ^ p * t ^ (-(N : ℝ))) * autonomousEnergy ⊤Ω[N] p u :=
          congrArg ((c ^ p * t ^ (-(N : ℝ))) * ·) (autonomousEnergy_top_eq p u).symm

private lemma eq_dilate_inv {N : ℕ} {t : ℝ} (ht : 0 < t) (φ : H₀¹(⊤Ω[N])) :
    φ = W1p0.dilateUniv (N := N) t ht (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) φ) := by
  simpa only [W1p0.dilateUniv_symm] using
    ((W1p0.dilateUniv (N := N) t ht).apply_symm_apply φ).symm

private lemma value_eq_ae_dilate_inv {N : ℕ} {t : ℝ} (ht : 0 < t) (φ : H₀¹(⊤Ω[N])) :
    (W1p.value (φ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) φ : H¹(⊤Ω[N])) (t • x) := by
  have h := congrArg (fun z : H₀¹(⊤Ω[N]) ↦ (W1p.value (z : H¹(⊤Ω[N])) : ℝ^[N] → ℝ))
    (eq_dilate_inv ht φ)
  rw [h]
  exact W1p0.value_dilateUniv_ae (N := N) t ht (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) φ)

private lemma gradient_eq_ae_dilate_inv {N : ℕ} {t : ℝ} (ht : 0 < t) (φ : H₀¹(⊤Ω[N])) :
    (W1p.gradient (φ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ t • W1p.gradient (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) φ : H¹(⊤Ω[N]))
        (t • x) := by
  have h := congrArg (fun z : H₀¹(⊤Ω[N]) ↦ (W1p.gradient (z : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]))
    (eq_dilate_inv ht φ)
  rw [h]
  exact W1p0.gradient_dilateUniv_ae (N := N) t ht (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) φ)

private lemma isAutonomousLimitSol_of_smul_dilate_ae {N : ℕ} {p lam c t : ℝ} (hc : 0 < c)
    (ht : 0 < t) (htl : t ^ 2 * lam = 1) (hc_p1 : c ^ (p - 1) = c * t ^ 2)
    {w v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam w)
    (hv_val : (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ c * W1p.value (w : H¹(⊤Ω[N])) (t • x))
    (hv_grad : (W1p.gradient (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (c * t) • W1p.gradient (w : H¹(⊤Ω[N])) (t • x)) :
    IsAutonomousLimitSol p 1 v := by
  refine isAutonomousLimitSol_iff.mpr <| isWeakSchrodingerSol_iff.mpr fun φ ↦ ?_
  let ψ : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) φ
  have hφ_val : (W1p.value (φ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (ψ : H¹(⊤Ω[N])) (t • x) := value_eq_ae_dilate_inv ht φ
  have hφ_grad : (W1p.gradient (φ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ t • W1p.gradient (ψ : H¹(⊤Ω[N])) (t • x) := gradient_eq_ae_dilate_inv ht φ
  obtain ⟨_, hint_ψ, heq_ψ⟩ := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)) ψ
  have hint_ψ_vol : Integrable (fun x : ℝ^[N] ↦ |W1p.value (w : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (ψ : H¹(⊤Ω[N])) x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hint_ψ
  have hnonlin := integrable_and_integral_nonlin_scale hc ht hv_val hφ_val hint_ψ_vol
  have hgrad_eq := inner_gradient_scale_vec ht hv_grad hφ_grad
  have hval_eq := inner_l2_scale_real ht hv_val hφ_val
  have hrhs_eq : (∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x) =
      (c * t ^ 2 * t ^ (-(N : ℝ))) *
        ∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (w : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (ψ : H¹(⊤Ω[N])) x := by
    rw [setIntegral_top_eq, setIntegral_top_eq]
    exact hnonlin.2.trans (congrArg (· * _) (congrArg (· * t ^ (-(N : ℝ))) hc_p1))
  refine ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero ℝ^[N] ℝ _,
    hnonlin.1.integrableOn, ?_⟩
  have h0v : (∫ x in (⊤Ω[N] : Set ℝ^[N]), (0 : ℝ^[N] → ℝ) x *
      W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x) = 0 := by
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  have h0w : (∫ x in (⊤Ω[N] : Set ℝ^[N]), (0 : ℝ^[N] → ℝ) x *
      W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (ψ : H¹(⊤Ω[N])) x) = 0 := by
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  exact weak_scale_one_alg htl hgrad_eq hval_eq h0v h0w hrhs_eq heq_ψ

private lemma isAutonomousLimitSol_one_of_rescaled {N : ℕ} {p lam : ℝ} (hp : 2 < p)
    (hlam : 0 < lam) {w : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam w) :
    IsAutonomousLimitSol p 1
      ((lam ^ (-(1 / (p - 2)))) • W1p0.dilateUniv (N := N) (√lam)⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr hlam)) w) := by
  let c : ℝ := lam ^ (-(1 / (p - 2)))
  let t : ℝ := (√lam)⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
  have hc : 0 < c := Real.rpow_pos_of_pos hlam _
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have ht_sq : t ^ 2 = lam⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hlam.le]
  have hc_p2 : c ^ (p - 2) = lam⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul hlam.le, show -(1 / (p - 2)) * (p - 2) = -1 by field_simp [hp2],
      Real.rpow_neg_one]
  have hc_p1 : c ^ (p - 1) = c * t ^ 2 := by
    calc c ^ (p - 1) = c ^ ((1 : ℝ) + (p - 2)) := by congr 1; ring
      _ = c ^ (1 : ℝ) * c ^ (p - 2) := Real.rpow_add hc _ _
      _ = c * t ^ 2 := by rw [Real.rpow_one, hc_p2, ht_sq]
  have htl : t ^ 2 * lam = 1 := by rw [ht_sq, inv_mul_cancel₀ hlam.ne']
  exact isAutonomousLimitSol_of_smul_dilate_ae hc ht htl hc_p1 hsol
    (value_smul_dilateUniv_ae c ht w) (gradient_smul_dilateUniv_ae c ht w)

/-- Rescaling a positive strictly-decreasing $C^2$ radial mass-sphere minimizer at frequency
$\lambda > 0$ produces a radial mass-sphere minimizer at frequency $\lambda = 1$ on the rescaled
sphere of radius $\rho' = \lambda^{N/4 - 1/(p-2)} \rho$. -/
theorem rescaled_minimizer_lam_one {N : ℕ} {p ρ lam : ℝ} (hp : IsMassSubcritical N p)
    (hρ : 0 < ρ) (hlam : 0 < lam) {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    (hw_sph : w ∈ massSphere ⊤Ω[N] ρ)
    (hw_min : autonomousEnergy ⊤Ω[N] p w =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ))
    (hw_sol : IsAutonomousLimitSol p lam w)
    (hw_c2 : ContDiff ℝ 2 w_rad) (hw_pos : ∀ r : ℝ, 0 ≤ r → 0 < w_rad r)
    (hw_anti : StrictAntiOn w_rad (Ici 0)) (hw_d0 : deriv w_rad 0 = 0)
    (hw_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv w_rad) r) - ((N : ℝ) - 1) / r * deriv w_rad r + lam * w_rad r =
        (w_rad r) ^ (p - 1))
    (hw_ae : (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) :
    let c : ℝ := lam ^ (-(1 / (p - 2)))
    let t : ℝ := (√lam)⁻¹
    let ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
    let v : H₀¹(⊤Ω[N]) := c • W1p0.dilateUniv (N := N) t ht w
    let v_rad : ℝ → ℝ := fun r ↦ c * w_rad (t * r)
    let ρ' : ℝ := lam ^ ((N : ℝ) / 4 - 1 / (p - 2)) * ρ
    0 < ρ' ∧ v ∈ massSphere ⊤Ω[N] ρ' ∧
      autonomousEnergy ⊤Ω[N] p v = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ') ∧
      IsAutonomousLimitSol p 1 v ∧ ContDiff ℝ 2 v_rad ∧
      (∀ r : ℝ, 0 ≤ r → 0 < v_rad r) ∧ StrictAntiOn v_rad (Ici 0) ∧ deriv v_rad 0 = 0 ∧
      (∀ r : ℝ, 0 < r →
        -(deriv (deriv v_rad) r) - ((N : ℝ) - 1) / r * deriv v_rad r + v_rad r =
          (v_rad r) ^ (p - 1)) ∧
      ((W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ v_rad ‖x‖) := by
  intro c t ht v v_rad ρ'
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have hc : 0 < c := Real.rpow_pos_of_pos hlam _
  have hρ' : 0 < ρ' := mul_pos (Real.rpow_pos_of_pos hlam _) hρ
  have hscale_w := autonomousEnergy_smul_dilateUniv hp2 hlam w
  have hv_sph : v ∈ massSphere ⊤Ω[N] ρ' := by
    rw [mem_massSphere_iff]
    exact hscale_w.1.trans (congrArg _ (mem_massSphere_iff.mp hw_sph))
  have hv_min : autonomousEnergy ⊤Ω[N] p v =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ') := by
    refine le_antisymm ?_ (csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ') ⟨v, hv_sph, rfl⟩)
    refine le_csInf ⟨autonomousEnergy ⊤Ω[N] p v, v, hv_sph, rfl⟩ ?_
    rintro _ ⟨u', hu'_sph, rfl⟩
    let u : H₀¹(⊤Ω[N]) := c⁻¹ • W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) u'
    have hu'_eq : c • W1p0.dilateUniv (N := N) t ht u = u' := by
      refine W1p0.ext_value (Lp.ext (restrict_top_ae_eq_of_volume ?_))
      have h1 := value_smul_dilateUniv_ae c ht u
      have h2 := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ^[N]))
        ht.ne').ae_eq_comp (value_smul_dilateUniv_ae c⁻¹ (inv_pos.mpr ht) u')
      filter_upwards [h1, h2] with x hx1 hx2
      dsimp only [Function.comp_apply] at hx2
      rw [hx1, hx2, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, inv_smul_smul₀ ht.ne']
    have hscale_u := autonomousEnergy_smul_dilateUniv hp2 hlam u
    have hu_sph : u ∈ massSphere ⊤Ω[N] ρ := by
      rw [mem_massSphere_iff]
      have h1 := hscale_u.1
      rw [hu'_eq, mem_massSphere_iff.mp hu'_sph] at h1
      exact mul_left_cancel₀ (Real.rpow_pos_of_pos hlam _).ne' h1.symm
    have hle : autonomousEnergy ⊤Ω[N] p w ≤ autonomousEnergy ⊤Ω[N] p u := by
      rw [hw_min]; exact csInf_le (bddBelow_autonomousEnergy_massSphere hp hρ) ⟨u, hu_sph, rfl⟩
    rw [hscale_w.2, ← hu'_eq, hscale_u.2]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.rpow_nonneg hc.le _)
      (Real.rpow_nonneg ht.le _))
  have hv_c2 : ContDiff ℝ 2 v_rad :=
    contDiff_const.mul (hw_c2.comp (contDiff_const.mul contDiff_id))
  have hv_d1 : ∀ r : ℝ, deriv v_rad r = c * t * deriv w_rad (t * r) := fun r ↦ by
    have hd : HasDerivAt v_rad (c * (deriv w_rad (t * r) * t)) r := by
      have h1 := (hw_c2.differentiable (by norm_num) (t * r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul t)
      simpa only [Function.comp_def, id_eq, mul_one] using h1.const_mul c
    rw [hd.deriv]; ring
  have hv_d2 : ∀ r : ℝ, deriv (deriv v_rad) r = c * t ^ 2 * deriv (deriv w_rad) (t * r) :=
    fun r ↦ by
      have hfun : deriv v_rad = fun s ↦ (c * t) * deriv w_rad (t * s) := funext hv_d1
      rw [hfun]
      have hd_w : ContDiff ℝ 1 (deriv w_rad) := (contDiff_succ_iff_deriv.mp hw_c2).2.2
      have h1 := (hd_w.differentiable one_ne_zero (t * r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul t)
      have hd : HasDerivAt (fun s ↦ (c * t) * deriv w_rad (t * s))
          ((c * t) * (deriv (deriv w_rad) (t * r) * t)) r := by
        simpa only [Function.comp_def, id_eq, mul_one] using h1.const_mul (c * t)
      rw [hd.deriv]; ring
  have hv_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv v_rad) r) - ((N : ℝ) - 1) / r * deriv v_rad r + v_rad r =
        (v_rad r) ^ (p - 1) := fun r hr ↦ by
    have htr : 0 < t * r := mul_pos ht hr
    have hode := hw_ode (t * r) htr
    have ht_sq : t ^ 2 = lam⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hlam.le]
    have htl : t ^ 2 * lam = 1 := by rw [ht_sq, inv_mul_cancel₀ hlam.ne']
    have hc_p1 : c ^ (p - 1) = c * t ^ 2 := by
      have hc_p2 : c ^ (p - 2) = lam⁻¹ := by
        dsimp only [c]
        rw [← Real.rpow_mul hlam.le,
          show -(1 / (p - 2)) * (p - 2) = -1 by field_simp [(sub_pos.mpr hp2).ne'],
          Real.rpow_neg_one]
      calc c ^ (p - 1) = c ^ ((1 : ℝ) + (p - 2)) := by congr 1; ring
        _ = c ^ (1 : ℝ) * c ^ (p - 2) := Real.rpow_add hc _ _
        _ = c * t ^ 2 := by rw [Real.rpow_one, hc_p2, ht_sq]
    rw [hv_d2 r, hv_d1 r]
    dsimp only [v_rad]
    rw [Real.mul_rpow hc.le (hw_pos (t * r) htr.le).le, hc_p1]
    have hfac : -(c * t ^ 2 * deriv (deriv w_rad) (t * r)) -
          ((N : ℝ) - 1) / r * (c * t * deriv w_rad (t * r)) + c * w_rad (t * r) =
        c * t ^ 2 * (-(deriv (deriv w_rad) (t * r)) -
          ((N : ℝ) - 1) / (t * r) * deriv w_rad (t * r) + lam * w_rad (t * r)) := by
      have h1 : c * t ^ 2 * (lam * w_rad (t * r)) = c * w_rad (t * r) := by
        calc c * t ^ 2 * (lam * w_rad (t * r)) = c * (t ^ 2 * lam) * w_rad (t * r) := by ring
          _ = c * w_rad (t * r) := by rw [htl, mul_one]
      have h2 : c * t ^ 2 * (((N : ℝ) - 1) / (t * r) * deriv w_rad (t * r)) =
          ((N : ℝ) - 1) / r * (c * t * deriv w_rad (t * r)) := by
        field_simp [ht.ne', hr.ne']
      linarith
    rw [hfac, hode]
  have hv_ae : (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ v_rad ‖x‖ := by
    have hcomp := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ^[N]))
      ht.ne').ae_eq_comp hw_ae
    filter_upwards [value_smul_dilateUniv_ae c ht w, hcomp] with x hx1 hx2
    dsimp only [v_rad, Function.comp_apply] at hx1 hx2 ⊢
    rw [hx1, hx2, norm_smul, Real.norm_of_nonneg ht.le]
  exact ⟨hρ', hv_sph, hv_min, isAutonomousLimitSol_one_of_rescaled hp2 hlam hw_sol, hv_c2,
    fun r hr ↦ mul_pos hc (hw_pos (t * r) (mul_nonneg ht.le hr)),
    fun a ha b hb hab ↦ mul_lt_mul_of_pos_left
      (hw_anti (mul_nonneg ht.le ha) (mul_nonneg ht.le hb) (mul_lt_mul_of_pos_left hab ht)) hc,
    by rw [hv_d1 0, mul_zero, hw_d0, mul_zero], hv_ode, hv_ae⟩

end RescalingToLamOne

end TauCeti
