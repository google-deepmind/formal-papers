/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Caputo Fractional Derivative Extremum Principles

Establishes the one-dimensional global extremum principles (Alikhanov–Luchko inequality and
sign principles) for the left-sided Caputo fractional derivative
$({}^C D_{a^+}^\alpha v)(x) = (I_{a^+}^{1 - \alpha} v')(x)$ of order $\alpha \in (0, 1)$ on a
compact interval $[a, x]$:

- negation compatibility `PaperLib.MeasureTheory.caputoDeriv_neg'`;
- quantitative lower bound
  $({}^C D_{a^+}^\alpha v)(x) \ge \frac{(x - a)^{-\alpha}}{\Gamma(1 - \alpha)}(v(x) - v(a))$
  when $v$ attains its global maximum on $[a, x]$ at $x$, together with nonnegativity
  $({}^C D_{a^+}^\alpha v)(x) \ge 0$ and strict positivity $({}^C D_{a^+}^\alpha v)(x) > 0$
  whenever $v(a) < v(x)$, under either `RiemannLiouvilleIntegrable` or `ContinuousOn (deriv v)`;
- symmetric quantitative upper bound, nonpositivity, and strict negativity principles when $v$
  attains its global minimum on $[a, x]$ at $x$;
- concrete positivity and negativity examples on $v = \mathrm{id}$ and $v = -\mathrm{id}$ over
  $[0, 1]$, together with sharpness counterexamples showing failure when the global maximum
  condition is weakened to a strict local maximum near $x$ or when $x = a$.

## Main results

- `PaperLib.MeasureTheory.caputoDeriv_neg'`: commutation of `caputoDeriv` with pointwise negation.
- `PaperLib.MeasureTheory.div_gamma_mul_sub_le_caputoDeriv_of_isMaxOn`: quantitative lower bound at
  a global maximum on $[a, x]$.
- `PaperLib.MeasureTheory.caputoDeriv_nonneg_of_isMaxOn'`,
  `PaperLib.MeasureTheory.caputoDeriv_pos_of_isMaxOn_of_lt`,
  `PaperLib.MeasureTheory.caputoDeriv_nonneg_of_isMaxOn_continuousOn_deriv`,
  `PaperLib.MeasureTheory.caputoDeriv_pos_of_isMaxOn_continuousOn_deriv`: global maximum
  nonnegativity and strict positivity principles for `caputoDeriv`.
- `PaperLib.MeasureTheory.caputoDeriv_le_div_gamma_mul_sub_of_isMinOn`: quantitative upper bound at
  a global minimum on $[a, x]$.
- `PaperLib.MeasureTheory.caputoDeriv_nonpos_of_isMinOn'`,
  `PaperLib.MeasureTheory.caputoDeriv_neg_of_isMinOn_of_lt`,
  `PaperLib.MeasureTheory.caputoDeriv_nonpos_of_isMinOn_continuousOn_deriv`,
  `PaperLib.MeasureTheory.caputoDeriv_neg_of_isMinOn_continuousOn_deriv`: global minimum
  nonpositivity and strict negativity principles for `caputoDeriv`.
- `PaperLib.MeasureTheory.caputoDeriv_id_one_pos`,
  `PaperLib.MeasureTheory.caputoDeriv_neg_id_one_neg`,
  `PaperLib.MeasureTheory.caputoDeriv_half_quadratic_local_isMaxOn`,
  `PaperLib.MeasureTheory.exists_strictMonoOn_local_isMaxOn_caputoDeriv_neg`,
  `PaperLib.MeasureTheory.caputoDeriv_id_self_eq_zero`: positivity/negativity and sharpness
  theorems.

## References

- Y. Luchko, *Maximum principle for the generalized time-fractional diffusion equation*,
  J. Math. Anal. Appl. **351** (2009), no. 1, 218–223, `doi:10.1016/j.jmaa.2008.10.018`.
- Y. Luchko, *Maximum principle and its application for the time-fractional diffusion equations*,
  Fract. Calc. Appl. Anal. **14** (2011), no. 1, 110–124, `doi:10.2478/s13540-011-0008-6`.
- C. Li, D. Qian, and Y. Q. Chen, *On Riemann–Liouville and Caputo derivatives*,
  Discrete Dyn. Nat. Soc. (2011), Art. ID 562494, `doi:10.1155/2011/562494`.
- W. Walter, *Differential and Integral Inequalities*, Springer, Berlin, 1970,
  `doi:10.1007/978-3-642-86405-6`.
- T. M. Atanacković, S. Pilipović, B. Stanković, and D. Zorica,
  *Fractional Calculus with Applications in Mechanics*, Wiley, 2014,
  `doi:10.1002/9781118577530`.
* Bingyin Zhang, Hong Wang, Hongfei Fu, *High-order nonuniform time-stepping and MBP-preserving
  linear schemes for the time-fractional Allen-Cahn equation*, arXiv:2508.19965 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace PaperLib.MeasureTheory

/-! ### Negation Compatibility and Analytic Helper Lemmas -/

/-- `caputoDeriv` commutes with pointwise negation on any real normed space. -/
@[simp, grind =] theorem caputoDeriv_neg' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDeriv α a (-f) x = -caputoDeriv α a f x := by
  rw [caputoDeriv_def, caputoDeriv_def]
  have hneg : deriv (-f) = -deriv f := by ext t; exact deriv.neg
  rw [hneg, riemannLiouvilleIntegral_neg]

private lemma integrableOn_rpow_neg_mul_deriv {α a x : ℝ} {v : ℝ → ℝ} (hα1 : α < 1)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (-α) * deriv v t) (Ioo a x) := by
  rw [riemannLiouvilleIntegrable_iff] at hint
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hint_mul : IntegrableOn
      (fun t : ℝ ↦
        Real.Gamma (1 - α) * (((x - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv v t))
      (Ioo a x) := Integrable.const_mul hint (Real.Gamma (1 - α))
  refine hint_mul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]
  field_simp [hG.ne']

private lemma real_gamma_mul_caputoDeriv_eq {α a x : ℝ} {v : ℝ → ℝ} (hα1 : α < 1) :
    Real.Gamma (1 - α) * caputoDeriv α a v x =
      ∫ t in Ioo a x, (x - t) ^ (-α) * deriv v t := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]
  field_simp [hG.ne']

private lemma intervalIntegrable_deriv_subinterval {α a x A B : ℝ} {v : ℝ → ℝ}
    (haA : a < A) (hAB : A ≤ B) (hBx : B < x)
    (hint : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (-α) * deriv v t) (Ioo a x)) :
    IntervalIntegrable (deriv v) volume A B := by
  have hsub : Ioo A B ⊆ Ioo a x := Ioo_subset_Ioo haA.le hBx.le
  have hint_AB : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (-α) * deriv v t) volume A B :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hAB).mpr (hint.mono_set hsub)
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ (x - t) ^ α) [[A, B]] := by
    rw [uIcc_of_le hAB]
    refine (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ ?_
    exact Or.inl (sub_pos.mpr (ht.2.trans_lt hBx)).ne'
  refine (hint_AB.continuousOn_mul hcont_pow).congr fun t ht ↦ ?_
  rw [uIoc_of_le hAB] at ht
  have hxt : 0 < x - t := sub_pos.mpr (ht.2.trans_lt hBx)
  rw [← mul_assoc, ← Real.rpow_add hxt, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma subinterval_ibp_ineq {α a x ε δ : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hε : 0 < ε) (hδ : 0 < δ) (hεδ : a + ε ≤ x - δ)
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hint : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (-α) * deriv v t) (Ioo a x))
    (hmax : IsMaxOn v (Icc a x) x) :
    δ ^ (-α) * (v (x - δ) - v x) + (x - a - ε) ^ (-α) * (v x - v (a + ε)) ≤
      ∫ t in (a + ε)..(x - δ), (x - t) ^ (-α) * deriv v t := by
  let A : ℝ := a + ε
  let B : ℝ := x - δ
  have haA : a < A := by dsimp [A]; linarith
  have hAB : A ≤ B := hεδ
  have hBx : B < x := by dsimp [B]; linarith
  let u : ℝ → ℝ := fun t ↦ -(x - t) ^ (-α)
  let u' : ℝ → ℝ := fun t ↦ -α * (x - t) ^ (-α - 1)
  let w : ℝ → ℝ := fun t ↦ v t - v x
  have hu : ∀ t ∈ [[A, B]], HasDerivAt u (u' t) t := by
    intro t ht
    rw [uIcc_of_le hAB] at ht
    have hxt : 0 < x - t := sub_pos.mpr (ht.2.trans_lt hBx)
    have hd1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t :=
      ((hasDerivAt_const t x).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (-α)) ((-α) * (x - t) ^ (-α - 1)) (x - t) :=
      Real.hasDerivAt_rpow_const (Or.inl hxt.ne')
    exact ((hd2.comp t hd1).neg).congr_deriv (by ring)
  have hw : ∀ t ∈ [[A, B]], HasDerivAt w (deriv v t) t := by
    intro t ht
    rw [uIcc_of_le hAB] at ht
    have ht_Ioo : t ∈ Ioo a x := ⟨haA.trans_le ht.1, ht.2.trans_lt hBx⟩
    exact ((hdiff t ht_Ioo).differentiableAt (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2)).hasDerivAt.sub_const
      (v x)
  have hu' : IntervalIntegrable u' volume A B := by
    refine ContinuousOn.intervalIntegrable_of_Icc hAB ?_
    refine continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ ?_)
    exact Or.inl (sub_pos.mpr (ht.2.trans_lt hBx)).ne'
  have hw' : IntervalIntegrable (deriv v) volume A B :=
    intervalIntegrable_deriv_subinterval haA hAB hBx hint
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hw hu' hw'
  have hlhs : ∫ t in A..B, u t * deriv v t = -∫ t in A..B, (x - t) ^ (-α) * deriv v t := by
    simp_rw [u, neg_mul, intervalIntegral.integral_neg]
  have hrhs_int : ∫ t in A..B, u' t * w t =
      -α * ∫ t in A..B, (x - t) ^ (-α - 1) * (v t - v x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u', w]
    ring
  have hrem_nn : 0 ≤ ∫ t in A..B, (x - t) ^ (-α - 1) * (v x - v t) := by
    refine intervalIntegral.integral_nonneg hAB fun t ht ↦ ?_
    have hxt : 0 ≤ x - t := by linarith [ht.2, hBx]
    have ht_Icc : t ∈ Icc a x := ⟨by linarith [ht.1, haA], by linarith [ht.2, hBx]⟩
    exact mul_nonneg (Real.rpow_nonneg hxt _) (sub_nonneg.mpr (hmax ht_Icc))
  have hrem_eq : ∫ t in A..B, (x - t) ^ (-α - 1) * (v t - v x) =
      -∫ t in A..B, (x - t) ^ (-α - 1) * (v x - v t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hlhs, hrhs_int, hrem_eq] at hibp
  have hxB : x - B = δ := by dsimp [B]; ring
  have hxA : x - A = x - a - ε := by dsimp [A]; ring
  have hid : ∫ t in A..B, (x - t) ^ (-α) * deriv v t =
      δ ^ (-α) * (v (x - δ) - v x) + (x - a - ε) ^ (-α) * (v x - v (a + ε)) +
        α * ∫ t in A..B, (x - t) ^ (-α - 1) * (v x - v t) := by
    dsimp only [u, w] at hibp
    rw [hxB, hxA] at hibp
    linarith
  change δ ^ (-α) * (v (x - δ) - v x) + (x - a - ε) ^ (-α) * (v x - v (a + ε)) ≤
    ∫ t in A..B, (x - t) ^ (-α) * deriv v t
  linarith [mul_nonneg hα0.le hrem_nn]

private lemma tendsto_rpow_neg_mul_sub_nhdsGT_zero {α x : ℝ} {v : ℝ → ℝ} (hα1 : α < 1)
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x) :
    Tendsto (fun δ : ℝ ↦ δ ^ (-α) * (v (x - δ) - v x)) (𝓝[>] 0) (𝓝 0) := by
  have hslope : Tendsto (slope v x) (𝓝[Iic x \ {x}] x) (𝓝 (derivWithin v (Iic x) x)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdiff_at.hasDerivWithinAt
  have hmap : Tendsto (fun δ : ℝ ↦ x - δ) (𝓝[>] 0) (𝓝[Iic x \ {x}] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using
        ((tendsto_const_nhds (x := x)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      refine ⟨sub_le_self x hδ.le, fun h ↦ ?_⟩
      rw [mem_singleton_iff] at h
      linarith
  have hslope_comp : Tendsto (fun δ : ℝ ↦ slope v x (x - δ)) (𝓝[>] 0)
      (𝓝 (derivWithin v (Iic x) x)) := hslope.comp hmap
  have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    simpa [Real.zero_rpow h1α.ne'] using
      ((Real.continuous_rpow_const h1α.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun δ : ℝ ↦ -(δ ^ (1 - α)) * slope v x (x - δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hrpow.neg.mul hslope_comp
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [slope_def_field, show (x - δ) - x = -δ by ring]
  have hpow_eq : δ ^ (1 - α) * δ⁻¹ = δ ^ (-α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hδ, show 1 - α + -1 = -α by ring]
  calc -(δ ^ (1 - α)) * ((v (x - δ) - v x) / -δ)
      = (δ ^ (1 - α) * δ⁻¹) * (v (x - δ) - v x) := by ring
    _ = δ ^ (-α) * (v (x - δ) - v x) := by rw [hpow_eq]

private lemma tendsto_setIntegral_Ioo_shrink {A B : ℝ} {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo A B)) (hs_meas : ∀ ε, MeasurableSet (s ε))
    (hs_sub : ∀ᶠ ε in 𝓝[>] 0, s ε ⊆ Ioo A B)
    (hs_mem : ∀ t ∈ Ioo A B, ∀ᶠ ε in 𝓝[>] 0, t ∈ s ε) :
    Tendsto (fun ε : ℝ ↦ ∫ t in s ε, g t) (𝓝[>] 0) (𝓝 (∫ t in Ioo A B, g t)) := by
  let μ : Measure ℝ := volume.restrict (Ioo A B)
  let F : ℝ → ℝ → ℝ := fun ε t ↦ (s ε).indicator g t
  have hdom : Tendsto (fun ε : ℝ ↦ ∫ t, F ε t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, g t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖) ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun ε ↦ hg.aestronglyMeasurable.indicator (hs_meas ε)
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦
        norm_indicator_le_norm_self g t
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs_mem t ht] with ε hε
      exact (indicator_of_mem hε g).symm
  refine hdom.congr' ?_
  filter_upwards [hs_sub] with ε hsub
  dsimp only [F, μ]
  rw [integral_indicator (hs_meas ε), Measure.restrict_restrict_of_subset hsub]

private lemma tendsto_setIntegral_Ioo_sub_right {A x : ℝ} {g : ℝ → ℝ}
    (hAx : A < x) (hg : IntegrableOn g (Ioo A x)) :
    Tendsto (fun δ : ℝ ↦ ∫ t in Ioo A (x - δ), g t) (𝓝[>] 0) (𝓝 (∫ t in Ioo A x, g t)) := by
  refine tendsto_setIntegral_Ioo_shrink hg (fun _ ↦ measurableSet_Ioo) ?_ fun t ht ↦ ?_
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hAx)] with δ hδ
    exact Ioo_subset_Ioo_right (by linarith [hδ.1])
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with δ hδ
    exact ⟨ht.1, by linarith [hδ.2]⟩

private lemma tendsto_setIntegral_Ioo_add_left {a x : ℝ} {g : ℝ → ℝ}
    (hax : a < x) (hg : IntegrableOn g (Ioo a x)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioo (a + ε) x, g t) (𝓝[>] 0) (𝓝 (∫ t in Ioo a x, g t)) := by
  refine tendsto_setIntegral_Ioo_shrink hg (fun _ ↦ measurableSet_Ioo) ?_ fun t ht ↦ ?_
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hax)] with ε hε
    exact Ioo_subset_Ioo_left (by linarith [hε.1])
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.1)] with ε hε
    exact ⟨by linarith [hε.2], ht.2⟩

/-! ### Global Maximum Principles for the Caputo Fractional Derivative -/

/-- **Alikhanov–Luchko quantitative Caputo extremum inequality**: if $0 < \alpha < 1$, $a < x$,
$v : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, x]$, differentiable on $(a, x)$,
left-differentiable at $x$, has $(1 - \alpha)$-Riemann–Liouville integrable derivative on $(a, x)$,
and attains its global maximum on $[a, x]$ at $x$, then
$\frac{(x - a)^{-\alpha}}{\Gamma(1 - \alpha)}(v(x) - v(a)) \le ({}^C D_{a^+}^\alpha v)(x)$. -/
theorem div_gamma_mul_sub_le_caputoDeriv_of_isMaxOn {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x)
    (hmax : IsMaxOn v (Icc a x) x) :
    ((x - a) ^ (-α) / Real.Gamma (1 - α)) * (v x - v a) ≤ caputoDeriv α a v x := by
  have hint_pow : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (-α) * deriv v t) (Ioo a x) :=
    integrableOn_rpow_neg_mul_deriv hα1 hint
  -- Step 1: Pass to the limit `δ → 0⁺` for fixed `ε ∈ (0, x - a)`.
  have hstep_eps : ∀ ε ∈ Ioo 0 (x - a),
      (x - a - ε) ^ (-α) * (v x - v (a + ε)) ≤
        ∫ t in Ioo (a + ε) x, (x - t) ^ (-α) * deriv v t := by
    intro ε hε
    have haεx : a + ε < x := by linarith [hε.2]
    have hlhs : Tendsto
        (fun δ : ℝ ↦ δ ^ (-α) * (v (x - δ) - v x) + (x - a - ε) ^ (-α) * (v x - v (a + ε)))
        (𝓝[>] 0) (𝓝 ((x - a - ε) ^ (-α) * (v x - v (a + ε)))) := by
      simpa using (tendsto_rpow_neg_mul_sub_nhdsGT_zero hα1 hdiff_at).add
        (tendsto_const_nhds (x := (x - a - ε) ^ (-α) * (v x - v (a + ε))))
    have hrhs_ioo : Tendsto
        (fun δ : ℝ ↦ ∫ t in Ioo (a + ε) (x - δ), (x - t) ^ (-α) * deriv v t)
        (𝓝[>] 0) (𝓝 (∫ t in Ioo (a + ε) x, (x - t) ^ (-α) * deriv v t)) :=
      tendsto_setIntegral_Ioo_sub_right haεx
        (hint_pow.mono_set (Ioo_subset_Ioo_left (by linarith [hε.1])))
    have hrhs : Tendsto
        (fun δ : ℝ ↦ ∫ t in (a + ε)..(x - δ), (x - t) ^ (-α) * deriv v t)
        (𝓝[>] 0) (𝓝 (∫ t in Ioo (a + ε) x, (x - t) ^ (-α) * deriv v t)) := by
      refine hrhs_ioo.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr haεx)] with δ hδ
      rw [intervalIntegral.integral_of_le (by linarith [hδ.2]), integral_Ioc_eq_integral_Ioo]
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr haεx)] with δ hδ
    exact subinterval_ibp_ineq hα0 hε.1 hδ.1 (by linarith [hδ.2]) hdiff hint_pow hmax
  -- Step 2: Pass to the limit `ε → 0⁺` and divide by `Γ(1 - α) > 0`.
  have hrpow_a : Tendsto (fun ε : ℝ ↦ (x - a - ε) ^ (-α)) (𝓝[>] 0) (𝓝 ((x - a) ^ (-α))) := by
    have hsub : Tendsto (fun ε : ℝ ↦ x - a - ε) (𝓝 0) (𝓝 (x - a)) := by
      simpa using (tendsto_const_nhds (x := x - a)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    have hcont_rpow : ContinuousAt (fun y : ℝ ↦ y ^ (-α)) (x - a) :=
      Real.continuousAt_rpow_const (x - a) (-α) (Or.inl (sub_pos.mpr hax).ne')
    exact (hcont_rpow.tendsto.comp hsub).mono_left nhdsWithin_le_nhds
  have hva : Tendsto (fun ε : ℝ ↦ v (a + ε)) (𝓝[>] 0) (𝓝 (v a)) := by
    have hwithin : ContinuousWithinAt v (Icc a x) a := hcont a ⟨le_rfl, hax.le⟩
    have hmap : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝[Icc a x] a) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using
          ((tendsto_const_nhds (x := a)).add (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hax)] with ε hε
        exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    exact hwithin.tendsto.comp hmap
  have hlhs_a : Tendsto (fun ε : ℝ ↦ (x - a - ε) ^ (-α) * (v x - v (a + ε)))
      (𝓝[>] 0) (𝓝 ((x - a) ^ (-α) * (v x - v a))) :=
    hrpow_a.mul (tendsto_const_nhds.sub hva)
  have hrhs_a : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo (a + ε) x, (x - t) ^ (-α) * deriv v t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioo a x, (x - t) ^ (-α) * deriv v t)) :=
    tendsto_setIntegral_Ioo_add_left hax hint_pow
  have hineq : (x - a) ^ (-α) * (v x - v a) ≤ ∫ t in Ioo a x, (x - t) ^ (-α) * deriv v t :=
    le_of_tendsto_of_tendsto hlhs_a hrhs_a (Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hax))
      hstep_eps)
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  rw [← real_gamma_mul_caputoDeriv_eq hα1] at hineq
  rw [div_mul_eq_mul_div, div_le_iff₀ hG, mul_comm (caputoDeriv α a v x)]
  exact hineq

/-- **Caputo fractional extremum principle (global maximum, nonnegativity)**: if $0 < \alpha < 1$,
$a < x$, $v : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, x]$, differentiable on $(a, x)$,
left-differentiable at $x$, has $(1 - \alpha)$-Riemann–Liouville integrable derivative on $(a, x)$,
and attains its global maximum on $[a, x]$ at $x$, then $0 \le ({}^C D_{a^+}^\alpha v)(x)$. -/
theorem caputoDeriv_nonneg_of_isMaxOn' {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x)
    (hmax : IsMaxOn v (Icc a x) x) : 0 ≤ caputoDeriv α a v x := by
  have hle :=
    div_gamma_mul_sub_le_caputoDeriv_of_isMaxOn hα0 hα1 hax hcont hdiff hdiff_at hint hmax
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hax.le
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hsub : 0 ≤ v x - v a := sub_nonneg.mpr (hmax ⟨le_rfl, hax.le⟩)
  exact le_trans (mul_nonneg (div_nonneg (Real.rpow_nonneg hxa _) hG.le) hsub) hle

/-- **Caputo fractional extremum principle (global maximum, strict positivity)**:
if $0 < \alpha < 1$, $a < x$, $v : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, x]$,
differentiable on $(a, x)$, left-differentiable at $x$, has $(1 - \alpha)$-Riemann–Liouville
integrable derivative on $(a, x)$, attains its global maximum on $[a, x]$ at $x$, and satisfies
$v(a) < v(x)$, then $0 < ({}^C D_{a^+}^\alpha v)(x)$. -/
theorem caputoDeriv_pos_of_isMaxOn_of_lt {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x)
    (hmax : IsMaxOn v (Icc a x) x) (hlt : v a < v x) : 0 < caputoDeriv α a v x := by
  have hle :=
    div_gamma_mul_sub_le_caputoDeriv_of_isMaxOn hα0 hα1 hax hcont hdiff hdiff_at hint hmax
  have hxa : 0 < x - a := sub_pos.mpr hax
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hsub : 0 < v x - v a := sub_pos.mpr hlt
  exact lt_of_lt_of_le (mul_pos (div_pos (Real.rpow_pos_of_pos hxa _) hG) hsub) hle

/-- Convenience form of `PaperLib.MeasureTheory.caputoDeriv_nonneg_of_isMaxOn'` assuming
`ContinuousOn (deriv v) (Icc a x)`. -/
theorem caputoDeriv_nonneg_of_isMaxOn_continuousOn_deriv {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hderiv : ContinuousOn (deriv v) (Icc a x))
    (hmax : IsMaxOn v (Icc a x) x) : 0 ≤ caputoDeriv α a v x :=
  caputoDeriv_nonneg_of_isMaxOn' hα0 hα1 hax hcont hdiff hdiff_at
    (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1) hderiv) hmax

/-- Convenience form of `PaperLib.MeasureTheory.caputoDeriv_pos_of_isMaxOn_of_lt` assuming
`ContinuousOn (deriv v) (Icc a x)`. -/
theorem caputoDeriv_pos_of_isMaxOn_continuousOn_deriv {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hderiv : ContinuousOn (deriv v) (Icc a x))
    (hmax : IsMaxOn v (Icc a x) x) (hlt : v a < v x) : 0 < caputoDeriv α a v x :=
  caputoDeriv_pos_of_isMaxOn_of_lt hα0 hα1 hax hcont hdiff hdiff_at
    (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1) hderiv) hmax hlt

/-! ### Global Minimum Principles for the Caputo Fractional Derivative -/

private lemma riemannLiouvilleIntegrable_deriv_neg {α a x : ℝ} {v : ℝ → ℝ}
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x) :
    RiemannLiouvilleIntegrable (1 - α) a (deriv (-v)) x := by
  have hneg : deriv (-v) = -deriv v := by ext t; exact deriv.neg
  rw [hneg]
  exact hint.neg

/-- Quantitative upper bound at a global minimum on $[a, x]$: under the regularity hypotheses of
`PaperLib.MeasureTheory.div_gamma_mul_sub_le_caputoDeriv_of_isMaxOn`, if $v$ attains its global
minimum on $[a, x]$ at $x$, then
$({}^C D_{a^+}^\alpha v)(x) \le \frac{(x - a)^{-\alpha}}{\Gamma(1 - \alpha)}(v(x) - v(a))$. -/
theorem caputoDeriv_le_div_gamma_mul_sub_of_isMinOn {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x)
    (hmin : IsMinOn v (Icc a x) x) :
    caputoDeriv α a v x ≤ ((x - a) ^ (-α) / Real.Gamma (1 - α)) * (v x - v a) := by
  have hle := div_gamma_mul_sub_le_caputoDeriv_of_isMaxOn hα0 hα1 hax hcont.neg hdiff.neg
    hdiff_at.neg (riemannLiouvilleIntegrable_deriv_neg hint)
    (fun y hy ↦ neg_le_neg (hmin hy))
  rw [caputoDeriv_neg'] at hle
  dsimp only [Pi.neg_apply] at hle
  linarith

/-- **Caputo fractional extremum principle (global minimum, nonpositivity)**: if $0 < \alpha < 1$,
$a < x$, $v : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, x]$, differentiable on $(a, x)$,
left-differentiable at $x$, has $(1 - \alpha)$-Riemann–Liouville integrable derivative on $(a, x)$,
and attains its global minimum on $[a, x]$ at $x$, then $({}^C D_{a^+}^\alpha v)(x) \le 0$. -/
theorem caputoDeriv_nonpos_of_isMinOn' {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x)
    (hmin : IsMinOn v (Icc a x) x) : caputoDeriv α a v x ≤ 0 := by
  have hnonneg := caputoDeriv_nonneg_of_isMaxOn' hα0 hα1 hax hcont.neg hdiff.neg hdiff_at.neg
    (riemannLiouvilleIntegrable_deriv_neg hint) (fun y hy ↦ neg_le_neg (hmin hy))
  rw [caputoDeriv_neg', neg_nonneg] at hnonneg
  exact hnonneg

/-- **Caputo fractional extremum principle (global minimum, strict negativity)**:
if $0 < \alpha < 1$, $a < x$, $v : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, x]$,
differentiable on $(a, x)$, left-differentiable at $x$, has $(1 - \alpha)$-Riemann–Liouville
integrable derivative on $(a, x)$, attains its global minimum on $[a, x]$ at $x$, and satisfies
$v(x) < v(a)$, then $({}^C D_{a^+}^\alpha v)(x) < 0$. -/
theorem caputoDeriv_neg_of_isMinOn_of_lt {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv v) x)
    (hmin : IsMinOn v (Icc a x) x) (hlt : v x < v a) : caputoDeriv α a v x < 0 := by
  have hpos := caputoDeriv_pos_of_isMaxOn_of_lt hα0 hα1 hax hcont.neg hdiff.neg hdiff_at.neg
    (riemannLiouvilleIntegrable_deriv_neg hint) (fun y hy ↦ neg_le_neg (hmin hy)) (neg_lt_neg hlt)
  rw [caputoDeriv_neg', neg_pos] at hpos
  exact hpos

/-- Convenience form of `PaperLib.MeasureTheory.caputoDeriv_nonpos_of_isMinOn'` assuming
`ContinuousOn (deriv v) (Icc a x)`. -/
theorem caputoDeriv_nonpos_of_isMinOn_continuousOn_deriv {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hderiv : ContinuousOn (deriv v) (Icc a x))
    (hmin : IsMinOn v (Icc a x) x) : caputoDeriv α a v x ≤ 0 :=
  caputoDeriv_nonpos_of_isMinOn' hα0 hα1 hax hcont hdiff hdiff_at
    (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1) hderiv) hmin

/-- Convenience form of `PaperLib.MeasureTheory.caputoDeriv_neg_of_isMinOn_of_lt` assuming
`ContinuousOn (deriv v) (Icc a x)`. -/
theorem caputoDeriv_neg_of_isMinOn_continuousOn_deriv {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) (hcont : ContinuousOn v (Icc a x))
    (hdiff : DifferentiableOn ℝ v (Ioo a x))
    (hdiff_at : DifferentiableWithinAt ℝ v (Iic x) x)
    (hderiv : ContinuousOn (deriv v) (Icc a x))
    (hmin : IsMinOn v (Icc a x) x) (hlt : v x < v a) : caputoDeriv α a v x < 0 :=
  caputoDeriv_neg_of_isMinOn_of_lt hα0 hα1 hax hcont hdiff hdiff_at
    (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1) hderiv) hmin hlt

/-! ### Positivity, Negativity, and Sharpness Theorems -/

/-- Positivity on $v = \mathrm{id}$ over $[0, 1]$: all hypotheses of
`PaperLib.MeasureTheory.caputoDeriv_pos_of_isMaxOn_continuousOn_deriv` hold and yield
$0 < ({}^C D_{0^+}^\alpha \mathrm{id})(1)$ for every $\alpha \in (0, 1)$. -/
theorem caputoDeriv_id_one_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < caputoDeriv α 0 (id : ℝ → ℝ) 1 := by
  refine caputoDeriv_pos_of_isMaxOn_continuousOn_deriv hα0 hα1 zero_lt_one continuousOn_id
    differentiableOn_id differentiableWithinAt_id ?_ (fun _ ht ↦ ht.2) zero_lt_one
  rw [deriv_id']
  exact continuousOn_const

/-- Negativity on $v = -\mathrm{id}$ over $[0, 1]$: all hypotheses of
`PaperLib.MeasureTheory.caputoDeriv_neg_of_isMinOn_continuousOn_deriv` hold and yield
$({}^C D_{0^+}^\alpha (-\mathrm{id}))(1) < 0$ for every $\alpha \in (0, 1)$. -/
theorem caputoDeriv_neg_id_one_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    caputoDeriv α 0 (-id : ℝ → ℝ) 1 < 0 := by
  refine caputoDeriv_neg_of_isMinOn_continuousOn_deriv hα0 hα1 zero_lt_one continuousOn_id.neg
    differentiableOn_id.neg differentiableWithinAt_id.neg ?_
    (fun _ ht ↦ neg_le_neg ht.2) (by norm_num)
  have hneg : deriv (-id : ℝ → ℝ) = fun _ ↦ -1 := by
    ext t
    rw [deriv.neg, deriv_id']
  rw [hneg]
  exact continuousOn_const

/-- Explicit smooth sharpness theorem for the global maximum condition:
$v(t) = t^2 - \frac{3}{2} t \in C^\infty(\mathbb{R})$ is strictly increasing on $[3/4, 1]$ and
attains its local maximum on $[3/4, 1]$ at $1$, yet fails to attain a global maximum on $[0, 1]$
at $1$ ($v(0) = 0 > -1/2 = v(1)$) and satisfies
$({}^C D_{0^+}^{1/2} v)(1) = -\frac{1}{6\,\Gamma(3/2)} < 0$. -/
theorem caputoDeriv_half_quadratic_local_isMaxOn :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ 2 - (3 / 2 : ℝ) * t) ∧
      StrictMonoOn (fun t : ℝ ↦ t ^ 2 - (3 / 2 : ℝ) * t) (Icc (3 / 4 : ℝ) 1) ∧
      IsMaxOn (fun t : ℝ ↦ t ^ 2 - (3 / 2 : ℝ) * t) (Icc (3 / 4 : ℝ) 1) 1 ∧
      ¬ IsMaxOn (fun t : ℝ ↦ t ^ 2 - (3 / 2 : ℝ) * t) (Icc 0 1) 1 ∧
      caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ 2 - (3 / 2 : ℝ) * t) 1 =
        -1 / (6 * Real.Gamma (3 / 2)) ∧
      caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ 2 - (3 / 2 : ℝ) * t) 1 < 0 := by
  let v : ℝ → ℝ := fun t ↦ t ^ 2 - (3 / 2 : ℝ) * t
  have hval : caputoDeriv (1 / 2) 0 v 1 = -1 / (6 * Real.Gamma (3 / 2)) := by
    have hder : deriv v = (fun t : ℝ ↦ 2 * t) - (fun _ : ℝ ↦ (3 / 2 : ℝ)) := by
      ext t
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hd2 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s) (3 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id' t).const_mul (3 / 2 : ℝ)
      exact (hd1.sub hd2).deriv
    have hint1 : RiemannLiouvilleIntegrable (1 - (1 / 2 : ℝ)) 0 (fun t : ℝ ↦ 2 * t) 1 :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
        (continuousOn_const.mul continuousOn_id)
    have hint2 : RiemannLiouvilleIntegrable (1 - (1 / 2 : ℝ)) 0 (fun _ : ℝ ↦ (3 / 2 : ℝ)) 1 :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const
    rw [caputoDeriv_def, hder, riemannLiouvilleIntegral_sub hint1 hint2]
    have hterm1 : riemannLiouvilleIntegral (1 - (1 / 2 : ℝ)) 0 (fun t : ℝ ↦ 2 * t) 1 =
        (4 / 3 : ℝ) / Real.Gamma (3 / 2) := by
      have hsmul : (fun t : ℝ ↦ 2 * t) = (2 : ℝ) • (fun t : ℝ ↦ (t - 0) ^ (1 : ℝ)) := by
        ext t
        simp [smul_eq_mul]
      rw [hsmul, riemannLiouvilleIntegral_const_smul,
        riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) zero_lt_one]
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
      have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
        simpa [show (3 / 2 : ℝ) + 1 = 5 / 2 by ring] using
          Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
      have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      rw [show (1 : ℝ) + 1 = 2 by ring,
        show (1 : ℝ) - 1 / 2 + 1 + 1 = 5 / 2 by ring,
        show (1 : ℝ) - 1 / 2 + 1 = 3 / 2 by ring,
        show (1 : ℝ) - 0 = 1 by ring, Real.one_rpow, mul_one, hG2, hG52, smul_eq_mul]
      field_simp [hG32.ne']
      norm_num
    have hterm2 : riemannLiouvilleIntegral (1 - (1 / 2 : ℝ)) 0 (fun _ : ℝ ↦ (3 / 2 : ℝ)) 1 =
        (3 / 2 : ℝ) / Real.Gamma (3 / 2) := by
      rw [riemannLiouvilleIntegral_const (by norm_num) zero_le_one (3 / 2 : ℝ),
        sub_zero, Real.one_rpow, smul_eq_mul, show (1 : ℝ) - 1 / 2 + 1 = 3 / 2 by ring]
      ring
    rw [hterm1, hterm2, ← sub_div]
    ring
  refine ⟨(contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id), ?_, ?_, ?_, hval, ?_⟩
  · intro s hs t ht hst
    have hfact : v t - v s = (t - s) * (t + s - 3 / 2) := by dsimp [v]; ring
    have h1 : 0 < t - s := sub_pos.mpr hst
    have h2 : 0 < t + s - 3 / 2 := by linarith [hs.1, ht.1, hst]
    change v s < v t
    rw [← sub_pos, hfact]
    exact mul_pos h1 h2
  · intro s hs
    have hfact : v 1 - v s = (1 - s) * (s - 1 / 2) := by dsimp [v]; ring
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have h2 : 0 ≤ s - 1 / 2 := by linarith [hs.1]
    change v s ≤ v 1
    rw [← sub_nonneg, hfact]
    exact mul_nonneg h1 h2
  · intro hmax
    have hle : v 0 ≤ v 1 := hmax ⟨le_rfl, zero_le_one⟩
    dsimp only [v] at hle
    norm_num at hle
  · rw [hval]
    have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) hG32)

/-- Existential sharpness corollary of
`PaperLib.MeasureTheory.caputoDeriv_half_quadratic_local_isMaxOn`: there exists
$v : \mathbb{R} \to \mathbb{R}$ strictly increasing and attaining a local maximum on $[3/4, 1]$ at
$1$ that fails to attain a global maximum on $[0, 1]$ at $1$ and satisfies
$({}^C D_{0^+}^{1/2} v)(1) < 0$. -/
theorem exists_strictMonoOn_local_isMaxOn_caputoDeriv_neg :
    ∃ v : ℝ → ℝ, StrictMonoOn v (Icc (3 / 4 : ℝ) 1) ∧ IsMaxOn v (Icc (3 / 4 : ℝ) 1) 1 ∧
      ¬ IsMaxOn v (Icc 0 1) 1 ∧ caputoDeriv (1 / 2) 0 v 1 < 0 :=
  let ⟨_, hmono, hloc, hnot, _, hneg⟩ := caputoDeriv_half_quadratic_local_isMaxOn
  ⟨_, hmono, hloc, hnot, hneg⟩

/-- Endpoint sharpness at $x = a$: on the nonempty singleton $[a, a]$, $v = \mathrm{id}$
attains its global maximum at $a$, yet $({}^C D_{a^+}^\alpha \mathrm{id})(a) = 0$. -/
theorem caputoDeriv_id_self_eq_zero (α a : ℝ) :
    IsMaxOn (id : ℝ → ℝ) (Icc a a) a ∧ caputoDeriv α a (id : ℝ → ℝ) a = 0 :=
  ⟨fun _ ht ↦ ht.2, by rw [caputoDeriv_def, riemannLiouvilleIntegral_same]⟩

end PaperLib.MeasureTheory
