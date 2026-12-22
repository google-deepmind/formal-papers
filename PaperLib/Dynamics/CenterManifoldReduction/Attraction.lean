module

public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Transverse Slaving Equation and Exponential Attraction to Invariant Center Graphs

Transverse displacement calculus, finite-horizon Duhamel representation, and local/global
exponential attraction estimates for trajectories of coupled semilinear differential equations
$z' = V(z) = (A_c u + f_c(u, v), A_h v + f_h(u, v))$ near an invariant graph $v = h(u)$ with
exponentially decaying hyperbolic linear flow $\|e^{t A_h}\| \le K_h e^{-\alpha t}$.

## Main declarations

* `Dynamics.transverseSlavingForcing`, `Dynamics.transverseSlavingForcing_def`,
  `Dynamics.transverseSlavingForcing_apply`, `Dynamics.norm_transverseSlavingForcing_le`:
  the transverse slaving forcing term driving $w(t) = v(t) - h(u(t))$ and its Lipschitz norm
  estimate $\|g_w(t)\| \le (L_h + \ell_h L_c) \|w(t)\|$.
* `Dynamics.eq_exp_smul_add_integral_of_hasDerivWithinAt`,
  `Dynamics.norm_le_mul_exp_of_hasDerivWithinAt_add`: finite-horizon Duhamel identity and
  integral-Grönwall exponential estimate on $[0, T]$ for inhomogeneous linear differential
  equations $w' = A_h w + g$ with $\|g(t)\| \le M \|w(t)\|$.
* `Dynamics.hasDerivWithinAt_sub_comp_coupledVectorField`,
  `Dynamics.hasDerivAt_sub_comp_coupledVectorField`: transverse slaving differential equation
  $w'(t) = A_h w(t) + g_w(t)$ along trajectories of `Dynamics.coupledVectorField` whenever
  `Dynamics.invarianceDefect` vanishes.
* `Dynamics.sub_comp_eq_exp_smul_add_integral_transverseSlavingForcing`,
  `Dynamics.norm_sub_comp_le_exp_of_hasDerivWithinAt`,
  `Dynamics.eq_comp_of_hasDerivWithinAt_of_eq_zero`,
  `Dynamics.norm_snd_le_of_coupledVectorField`: local Duhamel representation, local exponential
  attraction bound $\|v(t) - h(u(t))\| \le K_h e^{-\beta t} \|v(0) - h(u(0))\|$ with
  $\beta = \alpha - K_h (L_h + \ell_h L_c)$, local positive graph invariance, and vertical
  confinement estimate on $[0, T]$.
* `Dynamics.norm_sub_comp_le_exp_of_isIntegralCurveOn`,
  `Dynamics.norm_sub_comp_le_exp_of_hasDerivAt_Icc`,
  `Dynamics.norm_sub_comp_le_exp_global_Icc`,
  `Dynamics.norm_sub_comp_le_exp_of_hasDerivWithinAt_Ici`,
  `Dynamics.norm_sub_comp_le_exp_of_isIntegralCurve`,
  `Dynamics.tendsto_sub_comp_zero_of_isIntegralCurveOn_Ici`: `IsIntegralCurveOn`, `HasDerivAt`,
  `LipschitzWith`, global forward-time, and $t \to \infty$ attraction corollaries.
* `Dynamics.planarQuadratic_attraction_of_hasDerivWithinAt`,
  `Dynamics.planarQuadratic_exists_trajectory_and_attraction`,
  `Dynamics.coupledLinear_global_attraction`,
  `Dynamics.planarZero_not_invarianceDefect_and_not_attraction`: positive and negative non-vacuity
  witnesses on $\mathbb{R} \times \mathbb{R}$.

## References

* Eric Forgoston, Lora Billings, Ira B. Schwartz, *Model Reduction in Stochastic Environments*,
  arXiv:1711.07842 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory NormedSpace Set Topology
open scoped NNReal

/-! ### Part 1: Transverse slaving forcing and Lipschitz estimates -/

section TransverseSlavingForcing
variable {Ec Eh : Type*}

/-- The **transverse slaving forcing**
`(fh (u t, v t) - fh (u t, h (u t))) - h' (u t) (fc (u t, v t) - fc (u t, h (u t)))`
driving the transverse displacement `w t = v t - h (u t)` along a trajectory `(u, v)` relative to
an invariant graph `h` with derivative `h'`. -/
def transverseSlavingForcing [TopologicalSpace Ec] [AddCommGroup Ec] [Module ℝ Ec]
    [TopologicalSpace Eh] [AddCommGroup Eh] [Module ℝ Eh]
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) (h : Ec → Eh) (h' : Ec → Ec →L[ℝ] Eh)
    (u : ℝ → Ec) (v : ℝ → Eh) (t : ℝ) : Eh :=
  (fh (u t, v t) - fh (u t, h (u t))) - h' (u t) (fc (u t, v t) - fc (u t, h (u t)))

section BasicForcing
variable [TopologicalSpace Ec] [AddCommGroup Ec] [Module ℝ Ec]
  [TopologicalSpace Eh] [AddCommGroup Eh] [Module ℝ Eh]

/-- Definitional expansion of `Dynamics.transverseSlavingForcing`. -/
lemma transverseSlavingForcing_def (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh)
    (h : Ec → Eh) (h' : Ec → Ec →L[ℝ] Eh) (u : ℝ → Ec) (v : ℝ → Eh) :
    transverseSlavingForcing fc fh h h' u v = fun t ↦
      (fh (u t, v t) - fh (u t, h (u t))) - h' (u t) (fc (u t, v t) - fc (u t, h (u t))) := rfl

/-- Pointwise evaluation of `Dynamics.transverseSlavingForcing`. -/
@[simp, grind =] lemma transverseSlavingForcing_apply (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh)
    (h : Ec → Eh) (h' : Ec → Ec →L[ℝ] Eh) (u : ℝ → Ec) (v : ℝ → Eh) (t : ℝ) :
    transverseSlavingForcing fc fh h h' u v t =
      (fh (u t, v t) - fh (u t, h (u t))) - h' (u t) (fc (u t, v t) - fc (u t, h (u t))) := rfl

/-- With zero nonlinearities `fc = 0` and `fh = 0`, `Dynamics.transverseSlavingForcing` vanishes
identically. -/
@[simp] lemma transverseSlavingForcing_zero (h : Ec → Eh) (h' : Ec → Ec →L[ℝ] Eh)
    (u : ℝ → Ec) (v : ℝ → Eh) :
    transverseSlavingForcing (0 : Ec × Eh → Ec) (0 : Ec × Eh → Eh) h h' u v = 0 := by
  ext t; simp

/-- At any time `t` where `(u t, v t)` lies on the graph `v t = h (u t)`,
`Dynamics.transverseSlavingForcing` vanishes. -/
lemma transverseSlavingForcing_eq_zero_of_eq (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh)
    {h : Ec → Eh} (h' : Ec → Ec →L[ℝ] Eh) {u : ℝ → Ec} {v : ℝ → Eh} {t : ℝ} (ht : v t = h (u t)) :
    transverseSlavingForcing fc fh h h' u v t = 0 := by simp [ht]
end BasicForcing

section NormedForcing
variable [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]

/-- Pointwise norm estimate for `Dynamics.transverseSlavingForcing` from vertical difference bounds
on `fc`, `fh` at time `t` and derivative bound `‖h' (u t)‖ ≤ lh`. -/
theorem norm_transverseSlavingForcing_le_of_vertical
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh} {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh}
    {u : ℝ → Ec} {v : ℝ → Eh} {Lc Lh lh : ℝ} {t : ℝ} (hnorm : ‖h' (u t)‖ ≤ lh)
    (hfc : ‖fc (u t, v t) - fc (u t, h (u t))‖ ≤ Lc * ‖v t - h (u t)‖)
    (hfh : ‖fh (u t, v t) - fh (u t, h (u t))‖ ≤ Lh * ‖v t - h (u t)‖) :
    ‖transverseSlavingForcing fc fh h h' u v t‖ ≤ (Lh + lh * Lc) * ‖v t - h (u t)‖ := by
  have hlh : 0 ≤ lh := (norm_nonneg _).trans hnorm
  have hterm : ‖h' (u t) (fc (u t, v t) - fc (u t, h (u t)))‖ ≤ lh * (Lc * ‖v t - h (u t)‖) := by
    calc ‖h' (u t) (fc (u t, v t) - fc (u t, h (u t)))‖
        ≤ ‖h' (u t)‖ * ‖fc (u t, v t) - fc (u t, h (u t))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ lh * ‖fc (u t, v t) - fc (u t, h (u t))‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ ≤ lh * (Lc * ‖v t - h (u t)‖) := mul_le_mul_of_nonneg_left hfc hlh
  rw [transverseSlavingForcing_apply]
  calc ‖(fh (u t, v t) - fh (u t, h (u t))) - h' (u t) (fc (u t, v t) - fc (u t, h (u t)))‖
      ≤ ‖fh (u t, v t) - fh (u t, h (u t))‖ +
          ‖h' (u t) (fc (u t, v t) - fc (u t, h (u t)))‖ := norm_sub_le _ _
    _ ≤ Lh * ‖v t - h (u t)‖ + lh * (Lc * ‖v t - h (u t)‖) := add_le_add hfh hterm
    _ = (Lh + lh * Lc) * ‖v t - h (u t)‖ := by ring

/-- Pointwise norm estimate for `Dynamics.transverseSlavingForcing` when `fc`, `fh` are `Lc`- and
`Lh`-Lipschitz on `Uc ×ˢ Uh` containing `(u t, v t)` and `(u t, h (u t))`, and `‖h' (u t)‖ ≤ lh`. -/
theorem norm_transverseSlavingForcing_le
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh} {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh}
    {Uc : Set Ec} {Uh : Set Eh} {u : ℝ → Ec} {v : ℝ → Eh} {Lc Lh lh : ℝ} {t : ℝ}
    (hmem : (u t, v t) ∈ Uc ×ˢ Uh) (hmemh : (u t, h (u t)) ∈ Uc ×ˢ Uh)
    (hnorm : ‖h' (u t)‖ ≤ lh)
    (hfc : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖) :
    ‖transverseSlavingForcing fc fh h h' u v t‖ ≤ (Lh + lh * Lc) * ‖v t - h (u t)‖ := by
  have hdiff : ‖(u t, v t) - (u t, h (u t))‖ = ‖v t - h (u t)‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_transverseSlavingForcing_le_of_vertical hnorm
    (by simpa only [hdiff] using hfc _ hmem _ hmemh)
    (by simpa only [hdiff] using hfh _ hmem _ hmemh)
end NormedForcing
end TransverseSlavingForcing

/-! ### Part 2: Finite-horizon Duhamel identity and integral-Grönwall estimate -/

section LinearDuhamelAndGronwall

variable {Eh : Type*} [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]

/-- **Finite-horizon Duhamel representation on `[0, T]`.** If `w` solves the inhomogeneous linear
differential equation `w'(t) = Ah (w t) + g t` within `Icc 0 T` and `‖g t‖ ≤ M * ‖w t‖` on
`Icc 0 T`, then `w t = exp (t • Ah) (w 0) + ∫ s in 0..t, exp ((t - s) • Ah) (g s)` for every
`t ∈ Icc 0 T`. No continuity hypothesis on `g` is required beyond the linear norm bound. -/
theorem eq_exp_smul_add_integral_of_hasDerivWithinAt
    {Ah : Eh →L[ℝ] Eh} {w g : ℝ → Eh} {T M : ℝ}
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (Ah (w t) + g t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ M * ‖w t‖) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t = NormedSpace.exp (t • Ah) (w 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Ah) (g s) := by
  have hw_cont : ContinuousOn w (Icc 0 T) := fun s hs ↦ (hw s hs).continuousWithinAt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let F : ℝ → Eh := fun s ↦ NormedSpace.exp ((t - s) • Ah) (w s)
  let F' : ℝ → Eh := fun s ↦ NormedSpace.exp ((t - s) • Ah) (g s)
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • Ah) :=
    (differentiable_exp_smul_const ℝ Ah).continuous.comp (continuous_const.sub continuous_id)
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    hexp_cont.continuousOn.clm_apply (hw_cont.mono hsub)
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (F' s) s := by
    intro s hs
    have hws : HasDerivAt w (Ah (w s) + g s) s :=
      (hw s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hexp_d : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • Ah))
        (-(NormedSpace.exp ((t - s) • Ah) * Ah)) s := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hasDerivAt_exp_smul_const Ah (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    refine (hexp_d.clm_apply hws).congr_deriv ?_
    simp only [F', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply, map_add]
    abel
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ioc 0 t)) := by
    refine (aestronglyMeasurable_deriv F (volume.restrict (Ioc 0 t))).congr ?_
    rw [Filter.EventuallyEq, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun s hs ↦ (hF_deriv s hs).deriv
  have hdom_cont : ContinuousOn (fun s ↦ ‖NormedSpace.exp ((t - s) • Ah)‖ * (M * ‖w s‖))
      (Icc 0 t) :=
    hexp_cont.norm.continuousOn.mul (continuousOn_const.mul (hw_cont.mono hsub).norm)
  have hF'_int_Ioc : IntegrableOn F' (Ioc 0 t) := by
    refine (hdom_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' hF'_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hg s (hsub (Ioc_subset_Icc_self hs))) (norm_nonneg _))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 hF'_int_Ioc)
  have hFt : F t = w t := by simp [F]
  have hF0 : F 0 = NormedSpace.exp (t • Ah) (w 0) := by simp [F]
  rw [hFt, hF0] at hFTC
  exact sub_eq_iff_eq_add'.1 hFTC.symm

/-- **Finite-horizon exponential Grönwall estimate on `[0, T]`.** If `w` satisfies
`w'(t) = Ah (w t) + g t` within `Icc 0 T`, `‖g t‖ ≤ M * ‖w t‖` on `Icc 0 T` with `0 ≤ M`, and
`‖exp (τ • Ah)‖ ≤ Kh * exp (-α * τ)` for all `τ ≥ 0` with `0 ≤ Kh`, then
`‖w t‖ ≤ Kh * Real.exp (-(α - Kh * M) * t) * ‖w 0‖` for all `t ∈ Icc 0 T`. -/
theorem norm_le_mul_exp_of_hasDerivWithinAt_add
    {Ah : Eh →L[ℝ] Eh} {w g : ℝ → Eh} {T Kh α M : ℝ} (hKh : 0 ≤ Kh) (hM : 0 ≤ M)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (Ah (w t) + g t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ M * ‖w t‖) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w t‖ ≤ Kh * Real.exp (-(α - Kh * M) * t) * ‖w 0‖ := by
  have hw_cont : ContinuousOn w (Icc 0 T) := fun s hs ↦ (hw s hs).continuousWithinAt
  let φ : ℝ → ℝ := fun s ↦ Real.exp (α * s) * ‖w s‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_cont.norm
  have hgron_hyp : ∀ r ∈ Icc 0 T, φ r ≤ Kh * ‖w 0‖ + (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hφ_int : IntervalIntegrable φ volume 0 r :=
      (hφ_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hfirst : ‖NormedSpace.exp (r • Ah) (w 0)‖ ≤ Kh * Real.exp (-α * r) * ‖w 0‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hAh r hr.1) (norm_nonneg _))
    have hsec : ‖∫ s in (0 : ℝ)..r, NormedSpace.exp ((r - s) • Ah) (g s)‖ ≤
        Real.exp (-α * r) * (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall fun s hs ↦ ?_)
        (hφ_int.const_mul _)
      calc ‖NormedSpace.exp ((r - s) • Ah) (g s)‖
          ≤ ‖NormedSpace.exp ((r - s) • Ah)‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Kh * Real.exp (-α * (r - s))) * (M * ‖w s‖) := mul_le_mul
            (hAh (r - s) (sub_nonneg.2 hs.2)) (hg s ⟨hs.1.le, hs.2.trans hr.2⟩)
            (norm_nonneg _) (by positivity)
        _ = Real.exp (-α * r) * (Kh * M) * φ s := by
            have hexp : Real.exp (-α * (r - s)) = Real.exp (-α * r) * Real.exp (α * s) := by
              rw [← Real.exp_add]; congr 1; ring
            simp only [φ, hexp]; ring
    have hwr : ‖w r‖ ≤ Kh * Real.exp (-α * r) * ‖w 0‖ +
        Real.exp (-α * r) * (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
      rw [eq_exp_smul_add_integral_of_hasDerivWithinAt hw hg hr]
      exact (norm_add_le _ _).trans (add_le_add hfirst hsec)
    have hcancel : Real.exp (α * r) * Real.exp (-α * r) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc φ r = Real.exp (α * r) * ‖w r‖ := rfl
      _ ≤ Real.exp (α * r) * (Kh * Real.exp (-α * r) * ‖w 0‖ +
            Real.exp (-α * r) * (Kh * M) * ∫ s in (0 : ℝ)..r, φ s) :=
          mul_le_mul_of_nonneg_left hwr (Real.exp_pos (α * r)).le
      _ = Kh * ‖w 0‖ + (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
          linear_combination (Kh * ‖w 0‖ + (Kh * M) * ∫ s in (0 : ℝ)..r, φ s) * hcancel
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc
    (mul_nonneg hKh hM) (ae_restrict_of_forall_mem measurableSet_Icc hgron_hyp) ht (hgron_hyp t ht)
  rw [sub_zero] at hgron
  have hcancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hexp : Real.exp (-α * t) * Real.exp (Kh * M * t) = Real.exp (-(α - Kh * M) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖w t‖ = (Real.exp (-α * t) * Real.exp (α * t)) * ‖w t‖ := by rw [hcancel, one_mul]
    _ = Real.exp (-α * t) * φ t := by simp only [φ]; ring
    _ ≤ Real.exp (-α * t) * (Kh * ‖w 0‖ * Real.exp (Kh * M * t)) :=
        mul_le_mul_of_nonneg_left hgron (Real.exp_pos (-α * t)).le
    _ = Kh * Real.exp (-(α - Kh * M) * t) * ‖w 0‖ := by rw [← hexp]; ring

end LinearDuhamelAndGronwall

/-! ### Part 3: Transverse slaving ODE and local exponential attraction -/

section TransverseSlavingODE

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]

private lemma transverseSlaving_deriv_eq
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {u : ℝ → Ec} {v : ℝ → Eh} {t : ℝ}
    (hdef : invarianceDefect Ac Ah fc fh h (h' (u t)) (u t) = 0) :
    (Ah (v t) + fh (u t, v t)) - h' (u t) (Ac (u t) + fc (u t, v t)) =
      Ah (v t - h (u t)) + transverseSlavingForcing fc fh h h' u v t := by
  have hinv := eq_of_invarianceDefect_eq_zero hdef
  rw [reducedVectorField_apply] at hinv
  have hlin : h' (u t) (Ac (u t) + fc (u t, v t)) - h' (u t) (Ac (u t) + fc (u t, h (u t))) =
      h' (u t) (fc (u t, v t) - fc (u t, h (u t))) := by
    rw [← map_sub]; congr 1; abel
  rw [map_sub, transverseSlavingForcing_apply]
  calc (Ah (v t) + fh (u t, v t)) - h' (u t) (Ac (u t) + fc (u t, v t))
      = (Ah (v t) + fh (u t, v t)) - (h' (u t) (Ac (u t) + fc (u t, h (u t))) +
          h' (u t) (fc (u t, v t) - fc (u t, h (u t)))) := by rw [← hlin]; abel
    _ = (Ah (v t) + fh (u t, v t)) - ((Ah (h (u t)) + fh (u t, h (u t))) +
          h' (u t) (fc (u t, v t) - fc (u t, h (u t)))) := by rw [hinv]
    _ = (Ah (v t) - Ah (h (u t))) + ((fh (u t, v t) - fh (u t, h (u t))) -
          h' (u t) (fc (u t, v t) - fc (u t, h (u t)))) := by abel

/-- **Transverse slaving differential equation on an arbitrary time set `s`.** Along any curve
`z(t) = (u t, v t)` solving `z' = coupledVectorField Ac Ah fc fh z` within `s` with `u t ∈ Uc`, if
`h` has Fréchet derivative `h' x` and `invarianceDefect Ac Ah fc fh h (h' x) x = 0` on `Uc`, then
`w(t) = v t - h (u t)` satisfies `w'(t) = Ah (w t) + transverseSlavingForcing fc fh h h' u v t`
within `s`. -/
theorem hasDerivWithinAt_sub_comp_coupledVectorField
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {Uc : Set Ec} {s : Set ℝ} {u : ℝ → Ec} {v : ℝ → Eh}
    (hz : ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField Ac Ah fc fh (u t, v t)) s t)
    (hu : ∀ t ∈ s, u t ∈ Uc) (hh' : ∀ x ∈ Uc, HasFDerivAt h (h' x) x)
    (hdef : ∀ x ∈ Uc, invarianceDefect Ac Ah fc fh h (h' x) x = 0) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ v τ - h (u τ))
      (Ah (v t - h (u t)) + transverseSlavingForcing fc fh h h' u v t) s t := by
  have hut : HasDerivWithinAt u (Ac (u t) + fc (u t, v t)) s t :=
    (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hvt : HasDerivWithinAt v (Ah (v t) + fh (u t, v t)) s t :=
    (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hht : HasDerivWithinAt (fun τ ↦ h (u τ)) (h' (u t) (Ac (u t) + fc (u t, v t))) s t :=
    (hh' (u t) (hu t ht)).comp_hasDerivWithinAt t hut
  exact (hvt.sub hht).congr_deriv (transverseSlaving_deriv_eq (hdef (u t) (hu t ht)))

/-- Pointwise `HasDerivAt` version of the transverse slaving differential equation at time `t`. -/
theorem hasDerivAt_sub_comp_coupledVectorField
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {u : ℝ → Ec} {v : ℝ → Eh} {t : ℝ}
    (hz : HasDerivAt (fun τ ↦ (u τ, v τ)) (coupledVectorField Ac Ah fc fh (u t, v t)) t)
    (hh' : HasFDerivAt h (h' (u t)) (u t))
    (hdef : invarianceDefect Ac Ah fc fh h (h' (u t)) (u t) = 0) :
    HasDerivAt (fun τ ↦ v τ - h (u τ))
      (Ah (v t - h (u t)) + transverseSlavingForcing fc fh h h' u v t) t := by
  have hut : HasDerivAt u (Ac (u t) + fc (u t, v t)) t :=
    (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t hz
  have hvt : HasDerivAt v (Ah (v t) + fh (u t, v t)) t :=
    (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t hz
  have hht : HasDerivAt (fun τ ↦ h (u τ)) (h' (u t) (Ac (u t) + fc (u t, v t))) t :=
    hh'.comp_hasDerivAt t hut
  exact (hvt.sub hht).congr_deriv (transverseSlaving_deriv_eq hdef)

end TransverseSlavingODE

section LocalExponentialAttraction

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]

/-- **Duhamel representation of the transverse displacement on `[0, T]`.** Along a trajectory
`(u, v)` of `coupledVectorField Ac Ah fc fh` on `Icc 0 T` with `(u t, v t)` and `(u t, h (u t))`
in `Uc ×ˢ Uh`, where `h` is differentiable with `‖h' x‖ ≤ lh`, `invarianceDefect = 0` on `Uc`, and
`fc`, `fh` are `Lc`-, `Lh`-Lipschitz on `Uc ×ˢ Uh`, the displacement `w t = v t - h (u t)` satisfies
`w t = exp (t • Ah) (w 0) + ∫ s in 0..t, exp ((t - s) • Ah) (transverseSlavingForcing ... s)`. -/
theorem sub_comp_eq_exp_smul_add_integral_transverseSlavingForcing
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {Uc : Set Ec} {Uh : Set Eh} {u : ℝ → Ec} {v : ℝ → Eh}
    {T Lc Lh lh : ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField Ac Ah fc fh (u t, v t)) (Icc 0 T) t)
    (hmem : ∀ t ∈ Icc 0 T, (u t, v t) ∈ Uc ×ˢ Uh)
    (hmemh : ∀ t ∈ Icc 0 T, (u t, h (u t)) ∈ Uc ×ˢ Uh)
    (hh' : ∀ x ∈ Uc, HasFDerivAt h (h' x) x) (hnorm : ∀ x ∈ Uc, ‖h' x‖ ≤ lh)
    (hdef : ∀ x ∈ Uc, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    v t - h (u t) = NormedSpace.exp (t • Ah) (v 0 - h (u 0)) +
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • Ah) (transverseSlavingForcing fc fh h h' u v s) :=
  eq_exp_smul_add_integral_of_hasDerivWithinAt
    (fun _ hs ↦ hasDerivWithinAt_sub_comp_coupledVectorField hz
      (fun τ hτ ↦ (hmem τ hτ).1) hh' hdef hs)
    (fun s hs ↦ norm_transverseSlavingForcing_le (hmem s hs) (hmemh s hs)
      (hnorm (u s) (hmem s hs).1) hfc hfh) ht

/-- **Local exponential attraction to an invariant center graph on `[0, T]`.** Under the hypotheses
of `sub_comp_eq_exp_smul_add_integral_transverseSlavingForcing`, if
`‖exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ)` for all `τ ≥ 0` with `0 ≤ Kh`, `0 ≤ Lc`, `0 ≤ Lh`, and
`0 ≤ lh`, then for `β := α - Kh * (Lh + lh * Lc)` and every `t ∈ Icc 0 T`,
`‖v t - h (u t)‖ ≤ Kh * Real.exp (-β * t) * ‖v 0 - h (u 0)‖`. -/
theorem norm_sub_comp_le_exp_of_hasDerivWithinAt
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {Uc : Set Ec} {Uh : Set Eh} {u : ℝ → Ec} {v : ℝ → Eh}
    {T Kh α Lc Lh lh : ℝ} (hKh : 0 ≤ Kh) (hLc : 0 ≤ Lc) (hLh : 0 ≤ Lh) (hlh : 0 ≤ lh)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField Ac Ah fc fh (u t, v t)) (Icc 0 T) t)
    (hmem : ∀ t ∈ Icc 0 T, (u t, v t) ∈ Uc ×ˢ Uh)
    (hmemh : ∀ t ∈ Icc 0 T, (u t, h (u t)) ∈ Uc ×ˢ Uh)
    (hh' : ∀ x ∈ Uc, HasFDerivAt h (h' x) x) (hnorm : ∀ x ∈ Uc, ‖h' x‖ ≤ lh)
    (hdef : ∀ x ∈ Uc, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t - h (u t)‖ ≤ Kh * Real.exp (-(α - Kh * (Lh + lh * Lc)) * t) * ‖v 0 - h (u 0)‖ :=
  norm_le_mul_exp_of_hasDerivWithinAt_add hKh (by positivity) hAh
    (fun _ hs ↦ hasDerivWithinAt_sub_comp_coupledVectorField hz
      (fun τ hτ ↦ (hmem τ hτ).1) hh' hdef hs)
    (fun s hs ↦ norm_transverseSlavingForcing_le (hmem s hs) (hmemh s hs)
      (hnorm (u s) (hmem s hs).1) hfc hfh) ht

/-- **Local positive invariance of an invariant center graph on `[0, T]`.** Without requiring
decay of `Ah`, any trajectory `(u, v)` of `coupledVectorField Ac Ah fc fh` staying in `Uc ×ˢ Uh`
with `v 0 = h (u 0)` satisfies `v t = h (u t)` for all `t ∈ Icc 0 T`. -/
theorem eq_comp_of_hasDerivWithinAt_of_eq_zero
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {Uc : Set Ec} {Uh : Set Eh} {u : ℝ → Ec} {v : ℝ → Eh}
    {T Lc Lh lh : ℝ} (hLc : 0 ≤ Lc) (hLh : 0 ≤ Lh) (hlh : 0 ≤ lh)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField Ac Ah fc fh (u t, v t)) (Icc 0 T) t)
    (hmem : ∀ t ∈ Icc 0 T, (u t, v t) ∈ Uc ×ˢ Uh)
    (hmemh : ∀ t ∈ Icc 0 T, (u t, h (u t)) ∈ Uc ×ˢ Uh)
    (hh' : ∀ x ∈ Uc, HasFDerivAt h (h' x) x) (hnorm : ∀ x ∈ Uc, ‖h' x‖ ≤ lh)
    (hdef : ∀ x ∈ Uc, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖)
    (h0 : v 0 = h (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) : v t = h (u t) := by
  have hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ 1 * Real.exp (-(-‖Ah‖) * τ) :=
    fun τ hτ ↦ by simpa only [one_mul, neg_neg, Real.norm_of_nonneg hτ] using
      TauCeti.norm_exp_smul_le (ContinuousLinearMap.norm_id_le : ‖(1 : Eh →L[ℝ] Eh)‖ ≤ 1) Ah τ
  have hbound := norm_sub_comp_le_exp_of_hasDerivWithinAt zero_le_one hLc hLh hlh hAh
    hz hmem hmemh hh' hnorm hdef hfc hfh ht
  rw [h0, sub_self, norm_zero, mul_zero] at hbound
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hbound)

/-- **Vertical confinement bound on a convex center neighborhood.** Under the local attraction
hypotheses, if `Uc` is convex, `0 ∈ Uc`, and `h 0 = 0`, then every trajectory satisfies
`‖v t‖ ≤ lh * ‖u t‖ + Kh * Real.exp (-(α - Kh * (Lh + lh * Lc)) * t) * ‖v 0 - h (u 0)‖`
for all `t ∈ Icc 0 T`. -/
theorem norm_snd_le_of_coupledVectorField
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {Uc : Set Ec} {Uh : Set Eh} {u : ℝ → Ec} {v : ℝ → Eh}
    {T Kh α Lc Lh lh : ℝ} (hKh : 0 ≤ Kh) (hLc : 0 ≤ Lc) (hLh : 0 ≤ Lh) (hlh : 0 ≤ lh)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hUc : Convex ℝ Uc) (h0Uc : (0 : Ec) ∈ Uc) (hh0 : h 0 = 0)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField Ac Ah fc fh (u t, v t)) (Icc 0 T) t)
    (hmem : ∀ t ∈ Icc 0 T, (u t, v t) ∈ Uc ×ˢ Uh)
    (hmemh : ∀ t ∈ Icc 0 T, (u t, h (u t)) ∈ Uc ×ˢ Uh)
    (hh' : ∀ x ∈ Uc, HasFDerivAt h (h' x) x) (hnorm : ∀ x ∈ Uc, ‖h' x‖ ≤ lh)
    (hdef : ∀ x ∈ Uc, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ lh * ‖u t‖ + Kh * Real.exp (-(α - Kh * (Lh + lh * Lc)) * t) * ‖v 0 - h (u 0)‖ := by
  have hhu : ‖h (u t)‖ ≤ lh * ‖u t‖ := by
    simpa only [hh0, sub_zero] using hUc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx ↦ (hh' x hx).hasFDerivWithinAt) hnorm h0Uc (hmem t ht).1
  have htrans := norm_sub_comp_le_exp_of_hasDerivWithinAt hKh hLc hLh hlh hAh
    hz hmem hmemh hh' hnorm hdef hfc hfh ht
  calc ‖v t‖ = ‖h (u t) + (v t - h (u t))‖ := by abel_nf
    _ ≤ ‖h (u t)‖ + ‖v t - h (u t)‖ := norm_add_le _ _
    _ ≤ lh * ‖u t‖ + Kh * Real.exp (-(α - Kh * (Lh + lh * Lc)) * t) * ‖v 0 - h (u 0)‖ :=
        add_le_add hhu htrans

end LocalExponentialAttraction

/-! ### Part 4: `IsIntegralCurveOn`, `HasDerivAt`, global, and asymptotic corollaries -/

section Corollaries

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]

/-- Local exponential attraction on `[0, T]` formulated directly for an `IsIntegralCurveOn`
trajectory `z : ℝ → Ec × Eh` of `coupledVectorField Ac Ah fc fh`. -/
theorem norm_sub_comp_le_exp_of_isIntegralCurveOn
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {Uc : Set Ec} {Uh : Set Eh} {z : ℝ → Ec × Eh}
    {T Kh α Lc Lh lh : ℝ} (hKh : 0 ≤ Kh) (hLc : 0 ≤ Lc) (hLh : 0 ≤ Lh) (hlh : 0 ≤ lh)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hz : IsIntegralCurveOn z (fun _ ↦ coupledVectorField Ac Ah fc fh) (Icc 0 T))
    (hmem : ∀ t ∈ Icc 0 T, z t ∈ Uc ×ˢ Uh)
    (hmemh : ∀ t ∈ Icc 0 T, ((z t).1, h (z t).1) ∈ Uc ×ˢ Uh)
    (hh' : ∀ x ∈ Uc, HasFDerivAt h (h' x) x) (hnorm : ∀ x ∈ Uc, ‖h' x‖ ≤ lh)
    (hdef : ∀ x ∈ Uc, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(z t).2 - h (z t).1‖ ≤
      Kh * Real.exp (-(α - Kh * (Lh + lh * Lc)) * t) * ‖(z 0).2 - h (z 0).1‖ :=
  norm_sub_comp_le_exp_of_hasDerivWithinAt hKh hLc hLh hlh hAh
    (fun s hs ↦ hz s hs) hmem hmemh hh' hnorm hdef hfc hfh ht

/-- Local exponential attraction on `[0, T]` when `z = (u, v)` satisfies two-sided `HasDerivAt`
at every point of `Icc 0 T`. -/
theorem norm_sub_comp_le_exp_of_hasDerivAt_Icc
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {Uc : Set Ec} {Uh : Set Eh} {u : ℝ → Ec} {v : ℝ → Eh}
    {T Kh α Lc Lh lh : ℝ} (hKh : 0 ≤ Kh) (hLc : 0 ≤ Lc) (hLh : 0 ≤ Lh) (hlh : 0 ≤ lh)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField Ac Ah fc fh (u t, v t)) t)
    (hmem : ∀ t ∈ Icc 0 T, (u t, v t) ∈ Uc ×ˢ Uh)
    (hmemh : ∀ t ∈ Icc 0 T, (u t, h (u t)) ∈ Uc ×ˢ Uh)
    (hh' : ∀ x ∈ Uc, HasFDerivAt h (h' x) x) (hnorm : ∀ x ∈ Uc, ‖h' x‖ ≤ lh)
    (hdef : ∀ x ∈ Uc, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ ∈ Uc ×ˢ Uh, ∀ z₂ ∈ Uc ×ˢ Uh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t - h (u t)‖ ≤ Kh * Real.exp (-(α - Kh * (Lh + lh * Lc)) * t) * ‖v 0 - h (u 0)‖ :=
  norm_sub_comp_le_exp_of_hasDerivWithinAt hKh hLc hLh hlh hAh
    (fun s hs ↦ (hz s hs).hasDerivWithinAt) hmem hmemh hh' hnorm hdef hfc hfh ht

/-- **Global finite-horizon exponential attraction on `[0, T]`** (`Uc = univ`, `Uh = univ`) with
globally `LipschitzWith` nonlinearities `fc`, `fh`. -/
theorem norm_sub_comp_le_exp_global_Icc
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {z : ℝ → Ec × Eh} {T Kh α lh : ℝ} {Lc Lh : ℝ≥0}
    (hKh : 0 ≤ Kh) (hlh : 0 ≤ lh)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hz : IsIntegralCurveOn z (fun _ ↦ coupledVectorField Ac Ah fc fh) (Icc 0 T))
    (hh' : ∀ x : Ec, HasFDerivAt h (h' x) x) (hnorm : ∀ x : Ec, ‖h' x‖ ≤ lh)
    (hdef : ∀ x : Ec, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(z t).2 - h (z t).1‖ ≤
      Kh * Real.exp (-(α - Kh * ((Lh : ℝ) + lh * (Lc : ℝ))) * t) * ‖(z 0).2 - h (z 0).1‖ :=
  norm_sub_comp_le_exp_of_isIntegralCurveOn (Uc := univ) (Uh := univ)
    hKh Lc.coe_nonneg Lh.coe_nonneg hlh hAh hz
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
    (fun x _ ↦ hh' x) (fun x _ ↦ hnorm x) (fun x _ ↦ hdef x)
    (fun z₁ _ z₂ _ ↦ by simpa only [dist_eq_norm] using hfc.dist_le_mul z₁ z₂)
    (fun z₁ _ z₂ _ ↦ by simpa only [dist_eq_norm] using hfh.dist_le_mul z₁ z₂) ht

/-- **Global forward-time exponential attraction on `[0, ∞)`.** For any forward integral curve
`z = (u, v)` of `coupledVectorField Ac Ah fc fh` on `Ici 0` with globally Lipschitz `fc`, `fh` and
globally invariant graph `h`, the exponential attraction inequality holds for all `t ≥ 0`. -/
theorem norm_sub_comp_le_exp_of_hasDerivWithinAt_Ici
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {u : ℝ → Ec} {v : ℝ → Eh} {Kh α Lc Lh lh : ℝ}
    (hKh : 0 ≤ Kh) (hLc : 0 ≤ Lc) (hLh : 0 ≤ Lh) (hlh : 0 ≤ lh)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hz : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField Ac Ah fc fh (u t, v t)) (Ici 0) t)
    (hh' : ∀ x : Ec, HasFDerivAt h (h' x) x) (hnorm : ∀ x : Ec, ‖h' x‖ ≤ lh)
    (hdef : ∀ x : Ec, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ z₂ : Ec × Eh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ z₂ : Ec × Eh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖v t - h (u t)‖ ≤ Kh * Real.exp (-(α - Kh * (Lh + lh * Lc)) * t) * ‖v 0 - h (u 0)‖ :=
  norm_sub_comp_le_exp_of_hasDerivWithinAt (Uc := univ) (Uh := univ) (T := t)
    hKh hLc hLh hlh hAh (fun s hs ↦ (hz s hs.1).mono Icc_subset_Ici_self)
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
    (fun x _ ↦ hh' x) (fun x _ ↦ hnorm x) (fun x _ ↦ hdef x)
    (fun z₁ _ z₂ _ ↦ hfc z₁ z₂) (fun z₁ _ z₂ _ ↦ hfh z₁ z₂) ⟨ht, le_rfl⟩

/-- **Global `IsIntegralCurve` exponential attraction** for globally `LipschitzWith` `fc`, `fh` and
every `t ≥ 0`. -/
theorem norm_sub_comp_le_exp_of_isIntegralCurve
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {z : ℝ → Ec × Eh} {Kh α lh : ℝ} {Lc Lh : ℝ≥0}
    (hKh : 0 ≤ Kh) (hlh : 0 ≤ lh)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hz : IsIntegralCurve z (fun _ ↦ coupledVectorField Ac Ah fc fh))
    (hh' : ∀ x : Ec, HasFDerivAt h (h' x) x) (hnorm : ∀ x : Ec, ‖h' x‖ ≤ lh)
    (hdef : ∀ x : Ec, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh) {t : ℝ} (ht : 0 ≤ t) :
    ‖(z t).2 - h (z t).1‖ ≤
      Kh * Real.exp (-(α - Kh * ((Lh : ℝ) + lh * (Lc : ℝ))) * t) * ‖(z 0).2 - h (z 0).1‖ :=
  norm_sub_comp_le_exp_of_hasDerivWithinAt_Ici hKh Lc.coe_nonneg Lh.coe_nonneg hlh hAh
    (fun s _ ↦ (hz s).hasDerivWithinAt) hh' hnorm hdef
    (fun z₁ z₂ ↦ by simpa only [dist_eq_norm] using hfc.dist_le_mul z₁ z₂)
    (fun z₁ z₂ ↦ by simpa only [dist_eq_norm] using hfh.dist_le_mul z₁ z₂) ht

/-- **Asymptotic convergence to the center manifold as `t → +∞`.** When
`β := α - Kh * (Lh + lh * Lc) > 0`, every global forward trajectory `z` on `Ici 0` satisfies
`(z t).2 - h (z t).1 → 0` as `t → +∞`. -/
theorem tendsto_sub_comp_zero_of_isIntegralCurveOn_Ici
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {h : Ec → Eh} {h' : Ec → Ec →L[ℝ] Eh} {z : ℝ → Ec × Eh} {Kh α Lc Lh lh : ℝ}
    (hKh : 0 ≤ Kh) (hLc : 0 ≤ Lc) (hLh : 0 ≤ Lh) (hlh : 0 ≤ lh)
    (hβ : 0 < α - Kh * (Lh + lh * Lc))
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • Ah)‖ ≤ Kh * Real.exp (-α * τ))
    (hz : IsIntegralCurveOn z (fun _ ↦ coupledVectorField Ac Ah fc fh) (Ici 0))
    (hh' : ∀ x : Ec, HasFDerivAt h (h' x) x) (hnorm : ∀ x : Ec, ‖h' x‖ ≤ lh)
    (hdef : ∀ x : Ec, invarianceDefect Ac Ah fc fh h (h' x) x = 0)
    (hfc : ∀ z₁ z₂ : Ec × Eh, ‖fc z₁ - fc z₂‖ ≤ Lc * ‖z₁ - z₂‖)
    (hfh : ∀ z₁ z₂ : Ec × Eh, ‖fh z₁ - fh z₂‖ ≤ Lh * ‖z₁ - z₂‖) :
    Tendsto (fun t ↦ (z t).2 - h (z t).1) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  set β : ℝ := α - Kh * (Lh + lh * Lc)
  have hbound : Tendsto (fun t : ℝ ↦ Kh * Real.exp (-β * t) * ‖(z 0).2 - h (z 0).1‖)
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hβ) tendsto_id)
    simpa only [mul_zero, zero_mul] using (hexp.const_mul Kh).mul_const ‖(z 0).2 - h (z 0).1‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_sub_comp_le_exp_of_hasDerivWithinAt_Ici hKh hLc hLh hlh hAh
    (fun s hs ↦ hz s hs) hh' hnorm hdef hfc hfh ht

end Corollaries

/-! ### Part 5: Positive and negative non-vacuity witnesses on `ℝ × ℝ` -/

section PlanarWitnesses

private lemma norm_exp_smul_id_le (c τ : ℝ) :
    ‖NormedSpace.exp (τ • (c • ContinuousLinearMap.id ℝ ℝ))‖ ≤ Real.exp (c * τ) := by
  let +nondep : NormedAlgebra ℚ (ℝ →L[ℝ] ℝ) := .restrictScalars ℚ ℝ _
  have hid : (ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) = 1 := rfl
  rw [hid, smul_smul, NormedSpace.exp_real_smul_one, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm τ c]
  have h1 : ‖(1 : ℝ →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (c * τ))

private lemma abs_linear_pair_le (a b : ℝ) (z₁ z₂ : ℝ × ℝ) :
    |(a * z₁.1 + b * z₁.2) - (a * z₂.1 + b * z₂.2)| ≤ (|a| + |b|) * ‖z₁ - z₂‖ := by
  have h1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
  have h2 : |z₁.2 - z₂.2| ≤ ‖z₁ - z₂‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (z₁ - z₂)
  rw [show (a * z₁.1 + b * z₁.2) - (a * z₂.1 + b * z₂.2) =
    a * (z₁.1 - z₂.1) + b * (z₁.2 - z₂.2) by ring]
  calc |a * (z₁.1 - z₂.1) + b * (z₁.2 - z₂.2)|
      ≤ |a * (z₁.1 - z₂.1)| + |b * (z₁.2 - z₂.2)| := abs_add_le _ _
    _ = |a| * |z₁.1 - z₂.1| + |b| * |z₁.2 - z₂.2| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ‖z₁ - z₂‖ + |b| * ‖z₁ - z₂‖ := add_le_add
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg a)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg b))
    _ = (|a| + |b|) * ‖z₁ - z₂‖ := by ring

/-- **Positive non-vacuity witness on `ℝ × ℝ` (`u' = 0`, `v' = -v + u^2`, `h(u) = u^2`).**
Every finite-horizon trajectory `(u, v)` of `u' = 0`, `v' = -v + u^2` on `[0, T]` satisfies the
sharp exponential attraction bound `|v t - (u t) ^ 2| ≤ Real.exp (-t) * |v 0 - (u 0) ^ 2|`,
established directly from `norm_sub_comp_le_exp_of_hasDerivWithinAt`. -/
theorem planarQuadratic_attraction_of_hasDerivWithinAt {u v : ℝ → ℝ} {T : ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ (u τ, v τ))
      (coupledVectorField (0 : ℝ →L[ℝ] ℝ) (-ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 ^ 2) (u t, v t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : |v t - (u t) ^ 2| ≤ Real.exp (-t) * |v 0 - (u 0) ^ 2| := by
  have hu_const : ∀ s ∈ Icc 0 T, u s = u 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le (ht.1.trans ht.2) with hT0 | hTpos
    · rw [← hT0] at hs; rw [le_antisymm hs.2 hs.1]
    · have hud : ∀ r ∈ Icc 0 T, HasDerivWithinAt u 0 (Icc 0 T) r := fun r hr ↦ by
        have hfst : HasDerivWithinAt u ((0 : ℝ →L[ℝ] ℝ) (u r) + 0) (Icc 0 T) r :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r (hz r hr)
        simpa only [zero_apply, add_zero] using hfst
      exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
        (fun r hr ↦ (hud r hr).differentiableWithinAt)
        (fun r hr ↦ by
          rw [(hud r hr).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hTpos) r hr)]
          exact ContinuousLinearMap.ext fun _ ↦ by simp) hs ⟨le_rfl, hTpos.le⟩
  have hAh : ∀ τ : ℝ, 0 ≤ τ →
      ‖NormedSpace.exp (τ • (-ContinuousLinearMap.id ℝ ℝ))‖ ≤ 1 * Real.exp (-1 * τ) := fun τ _ ↦ by
    rw [← neg_one_smul ℝ (ContinuousLinearMap.id ℝ ℝ), one_mul]; exact norm_exp_smul_id_le (-1) τ
  have hh' : ∀ x ∈ ({u 0} : Set ℝ),
      HasFDerivAt (fun r : ℝ ↦ r ^ 2) ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x := fun x _ ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (2 * x) =
        (2 * x) • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun r ↦ by simp [mul_comm]
    exact hclm ▸ hd.hasFDerivAt
  have hnorm : ∀ x ∈ ({u 0} : Set ℝ),
      ‖(2 * x) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 2 * |u 0| := fun x hx ↦ by
    rw [mem_singleton_iff.1 hx, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1) (by positivity)
  have hbound := norm_sub_comp_le_exp_of_hasDerivWithinAt (Ac := (0 : ℝ →L[ℝ] ℝ))
    (Ah := -ContinuousLinearMap.id ℝ ℝ) (fc := fun _ : ℝ × ℝ ↦ (0 : ℝ))
    (fh := fun p : ℝ × ℝ ↦ p.1 ^ 2) (h := fun r : ℝ ↦ r ^ 2)
    (h' := fun r ↦ (2 * r) • ContinuousLinearMap.id ℝ ℝ) (Uc := {u 0}) (Uh := univ)
    (Lc := 0) (Lh := 0) (lh := 2 * |u 0|) (Kh := 1) (α := 1)
    zero_le_one le_rfl le_rfl (by positivity) hAh hz
    (fun s hs ↦ ⟨mem_singleton_iff.2 (hu_const s hs), mem_univ _⟩)
    (fun s hs ↦ ⟨mem_singleton_iff.2 (hu_const s hs), mem_univ _⟩)
    hh' hnorm (fun x _ ↦ (invarianceDefect_planarQuadratic_eq_zero x).1) (fun _ _ _ _ ↦ by simp)
    (fun z₁ hz₁ z₂ hz₂ ↦ by rw [mem_prod, mem_singleton_iff] at hz₁ hz₂; simp [hz₁.1, hz₂.1]) ht
  simpa only [Real.norm_eq_abs, mul_zero, add_zero, sub_zero, one_mul, neg_one_mul] using hbound

/-- Explicit global trajectory witness for `u' = 0`, `v' = -v + u^2` from every initial state
`(x₀, y₀)` together with its exponential attraction to the invariant parabola `v = u^2`. -/
theorem planarQuadratic_exists_trajectory_and_attraction (x₀ y₀ : ℝ) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = (x₀, y₀) ∧
      IsIntegralCurve z (fun _ ↦ coupledVectorField (0 : ℝ →L[ℝ] ℝ) (-ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 ^ 2)) ∧
      ∀ t : ℝ, 0 ≤ t → |(z t).2 - (z t).1 ^ 2| ≤ Real.exp (-t) * |y₀ - x₀ ^ 2| := by
  let z : ℝ → ℝ × ℝ := fun t ↦ (x₀, x₀ ^ 2 + (y₀ - x₀ ^ 2) * Real.exp (-t))
  have hz : IsIntegralCurve z (fun _ ↦ coupledVectorField (0 : ℝ →L[ℝ] ℝ)
      (-ContinuousLinearMap.id ℝ ℝ) (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 ^ 2)) := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ x₀ ^ 2 + (y₀ - x₀ ^ 2) * Real.exp (-s))
        (-(x₀ ^ 2 + (y₀ - x₀ ^ 2) * Real.exp (-t)) + x₀ ^ 2) t :=
      ((hasDerivAt_const t (x₀ ^ 2)).add (hexp.const_mul (y₀ - x₀ ^ 2))).congr_deriv (by ring)
    simpa only [z, coupledVectorField_apply, zero_apply, add_zero, neg_apply,
      ContinuousLinearMap.id_apply] using (hasDerivAt_const t x₀).prodMk h2
  refine ⟨z, by simp [z], hz, fun t ht ↦ ?_⟩
  simpa only [z, neg_zero, Real.exp_zero, mul_one, add_sub_cancel_left] using
    planarQuadratic_attraction_of_hasDerivWithinAt (u := fun s ↦ (z s).1) (v := fun s ↦ (z s).2)
      (T := t) (fun s _ ↦ (hz s).hasDerivWithinAt) ⟨ht, le_rfl⟩

/-- **Genuinely coupled global positive witness on `ℝ × ℝ`** with strictly positive Lipschitz
constants `Lc = 3/8`, `Lh = 9/8`, `lh = 1/2`, `Kh = 1`, `α = 2`, and `β = 11/16 > 0`:
for `u' = (1/4) v - (1/8) u`, `v' = -2 v + (7/8) u + (1/4) v`, the invariant line `h(u) = (1/2) u`
attracts every global trajectory exponentially and admits an explicit off-manifold trajectory
starting at `(0, 1)`. -/
theorem coupledLinear_global_attraction :
    (∀ z : ℝ → ℝ × ℝ, IsIntegralCurve z (fun _ ↦ coupledVectorField (0 : ℝ →L[ℝ] ℝ)
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (fun p : ℝ × ℝ ↦ (1 / 4 : ℝ) * p.2 - (1 / 8 : ℝ) * p.1)
        (fun p : ℝ × ℝ ↦ (7 / 8 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2)) →
      ∀ t : ℝ, 0 ≤ t → |(z t).2 - (1 / 2 : ℝ) * (z t).1| ≤
        Real.exp (-(11 / 16 : ℝ) * t) * |(z 0).2 - (1 / 2 : ℝ) * (z 0).1|) ∧
    (∃ z : ℝ → ℝ × ℝ, z 0 = (0, 1) ∧ IsIntegralCurve z (fun _ ↦ coupledVectorField (0 : ℝ →L[ℝ] ℝ)
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (fun p : ℝ × ℝ ↦ (1 / 4 : ℝ) * p.2 - (1 / 8 : ℝ) * p.1)
        (fun p : ℝ × ℝ ↦ (7 / 8 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2))) := by
  let fc : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * p.2 - (1 / 8 : ℝ) * p.1
  let fh : ℝ × ℝ → ℝ := fun p ↦ (7 / 8 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2
  let h : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let h' : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  constructor
  · intro z hz t ht
    have hAh : ∀ τ : ℝ, 0 ≤ τ →
        ‖NormedSpace.exp (τ • ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))‖ ≤ 1 * Real.exp (-2 * τ) :=
      fun τ _ ↦ by simpa only [one_mul] using norm_exp_smul_id_le (-2) τ
    have hh' : ∀ x : ℝ, HasFDerivAt h (h' x) x := fun x ↦ by
      have hd : HasDerivAt h (1 / 2 : ℝ) x := by
        simpa only [h, id_eq, mul_one] using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
      have hclm : ContinuousLinearMap.toSpanSingleton ℝ (1 / 2 : ℝ) = h' x :=
        ContinuousLinearMap.ext fun r ↦ by simp [h', mul_comm]
      exact hclm ▸ hd.hasFDerivAt
    have hnorm : ∀ x : ℝ, ‖h' x‖ ≤ (1 / 2 : ℝ) := fun x ↦ by
      rw [show h' x = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ from rfl, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1) (by norm_num)
    have hdef : ∀ x : ℝ, invarianceDefect (0 : ℝ →L[ℝ] ℝ) ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        fc fh h (h' x) x = 0 := fun x ↦ by
      simp only [invarianceDefect_apply, zero_apply, zero_add, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, fc, fh, h, h']; ring
    have hfc : ∀ z₁ z₂ : ℝ × ℝ, ‖fc z₁ - fc z₂‖ ≤ (3 / 8 : ℝ) * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      have hle := abs_linear_pair_le (-(1 / 8 : ℝ)) (1 / 4 : ℝ) z₁ z₂
      have hconst : |-(1 / 8 : ℝ)| + |(1 / 4 : ℝ)| = (3 / 8 : ℝ) := by norm_num
      have heq : fc z₁ - fc z₂ = (-(1 / 8 : ℝ) * z₁.1 + (1 / 4 : ℝ) * z₁.2) -
          (-(1 / 8 : ℝ) * z₂.1 + (1 / 4 : ℝ) * z₂.2) := by simp only [fc]; ring
      rw [Real.norm_eq_abs, heq]; rwa [hconst] at hle
    have hfh : ∀ z₁ z₂ : ℝ × ℝ, ‖fh z₁ - fh z₂‖ ≤ (9 / 8 : ℝ) * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      have hconst : |(7 / 8 : ℝ)| + |(1 / 4 : ℝ)| = (9 / 8 : ℝ) := by norm_num
      rw [Real.norm_eq_abs]
      simpa only [fh, hconst] using abs_linear_pair_le (7 / 8 : ℝ) (1 / 4 : ℝ) z₁ z₂
    have hbound := norm_sub_comp_le_exp_of_hasDerivWithinAt_Ici (Ac := (0 : ℝ →L[ℝ] ℝ))
      (Ah := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fc := fc) (fh := fh) (h := h) (h' := h')
      (u := fun s ↦ (z s).1) (v := fun s ↦ (z s).2) (Kh := 1) (α := 2) (Lc := 3 / 8)
      (Lh := 9 / 8) (lh := 1 / 2) zero_le_one (by norm_num) (by norm_num) (by norm_num) hAh
      (fun s _ ↦ (hz s).hasDerivWithinAt) hh' hnorm hdef hfc hfh ht
    have hrate : -(2 - (9 / 8 + 1 / 2 * (3 / 8 : ℝ))) = -(11 / 16 : ℝ) := by norm_num
    simpa only [h, Real.norm_eq_abs, one_mul, hrate] using hbound
  · let z : ℝ → ℝ × ℝ := fun t ↦ ((2 / 15 : ℝ) * (1 - Real.exp (-(15 / 8 : ℝ) * t)),
      (1 / 15 : ℝ) * (1 - Real.exp (-(15 / 8 : ℝ) * t)) + Real.exp (-(15 / 8 : ℝ) * t))
    refine ⟨z, by simp [z], fun t ↦ ?_⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ -(15 / 8 : ℝ) * s) (-(15 / 8 : ℝ)) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-(15 / 8 : ℝ))
    have hexp := hlin.exp
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 / 15 : ℝ) * (1 - Real.exp (-(15 / 8 : ℝ) * s)))
        ((1 / 4 : ℝ) * (z t).2 - (1 / 8 : ℝ) * (z t).1) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (2 / 15 : ℝ)).congr_deriv
        (by simp only [z]; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 15 : ℝ) * (1 - Real.exp (-(15 / 8 : ℝ) * s)) +
          Real.exp (-(15 / 8 : ℝ) * s))
        ((-2 : ℝ) * (z t).2 + ((7 / 8 : ℝ) * (z t).1 + (1 / 4 : ℝ) * (z t).2)) t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (1 / 15 : ℝ)).add hexp).congr_deriv
        (by simp only [z]; ring)
    simpa only [z, coupledVectorField_apply, zero_apply, zero_add, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using h1.prodMk h2

/-- **Negative non-vacuity witness on `ℝ × ℝ` (`h(u) = 0` for `u' = 0`, `v' = -v + u^2`).**
The flat graph `h(u) = 0` fails `invarianceDefect = 0` at `x = 1`, and along the equilibrium
trajectory `z t = (1, 1)` the exponential attraction bound `|(z t).2 - 0| ≤ exp (-t) |(z 0).2 - 0|`
fails for every `t > 0`. -/
theorem planarZero_not_invarianceDefect_and_not_attraction :
    invarianceDefect (0 : ℝ →L[ℝ] ℝ) (-ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) 1 ≠ 0 ∧
    IsIntegralCurve (fun _ : ℝ ↦ ((1 : ℝ), (1 : ℝ)))
      (fun _ ↦ coupledVectorField (0 : ℝ →L[ℝ] ℝ) (-ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 ^ 2)) ∧
    ∀ t : ℝ, 0 < t → ¬(|(1 : ℝ) - 0| ≤ Real.exp (-t) * |(1 : ℝ) - 0|) := by
  refine ⟨invarianceDefect_planarZero_ne_zero one_ne_zero, fun t ↦ ?_, fun t ht hle ↦ ?_⟩
  · have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    simpa only [coupledVectorField_apply, zero_apply, add_zero, neg_apply,
      ContinuousLinearMap.id_apply, one_pow, neg_add_cancel] using h1.prodMk h1
  · have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
    simp only [sub_zero, abs_one, mul_one] at hle
    linarith

end PlanarWitnesses

end Dynamics
