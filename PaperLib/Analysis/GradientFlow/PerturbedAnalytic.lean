module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.GradientFlow.AnalyticLojasiewicz
import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Order.Monotone.Convergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Convergence of Exponentially Perturbed Real-Analytic Gradient Systems

Proves asymptotic trajectory convergence (`ODE.exists_tendsto_of_perturbed_gradient_analytic`) for
exponentially perturbed real-analytic gradient systems
`x'(t) = -gradient V (x t) + f t` (`t > 0`) on any finite-dimensional real inner product space `E`:
if `x` is continuous on `[0, ∞)` and stays in a compact set `K ⊆ E` on which `V` is real-analytic
(`AnalyticOnNhd ℝ V K`), the external forcing satisfies `‖f t‖ ≤ C * Real.exp (-lam * t)` (`C > 0`,
`lam > 0`), and `t ↦ ‖gradient V (x t)‖ ^ 2` is uniformly continuous on `[0, ∞)`, then `x(t)` has
integrable velocity on a ray `(T₀, ∞)` and converges to a critical point `x_inf ∈ K` (`gradient V
x_inf = 0`) as `t → +∞`.

Also provides an active exponential-forcing witness on `ℝ`
(`ODE.exists_tendsto_perturbed_gradient_quadratic_witness`) and a planar unit-circle logarithmic
spiral counterexample (`ODE.not_exists_tendsto_perturbed_gradient_slow_forcing`) showing that
algebraically decaying forcing `O(1 / (t + 1))` can fail to converge.

## Main declarations

- `ODE.exists_tendsto_of_perturbed_gradient_analytic`: convergence of bounded trajectories of
  exponentially perturbed real-analytic gradient systems.
- `ODE.exists_tendsto_perturbed_gradient_quadratic_witness`: active witness on `ℝ`.
- `ODE.not_exists_tendsto_perturbed_gradient_slow_forcing`: slow-forcing sharpness counterexample
  on `EuclideanSpace ℝ (Fin 2)`.

## References

* Seung-Yeal Ha, Hansol Park, Seoyeon Yang, *Relaxation dynamics of SIR-flocks with random
  epidemic states*, arXiv:2110.15539 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace ODE

section PerturbedAnalyticGradientFlow

/-- **Convergence of Exponentially Perturbed Real-Analytic Gradient Systems**
(Ha–Jung–Kim–Park–Zhang / Łojasiewicz): let `E` be a finite-dimensional real inner product space,
`V : E → ℝ` a potential real-analytic on a compact set `K ⊆ E`, and `x, f : ℝ → E` curves such that
`x` is continuous on `[0, ∞)` with `x t ∈ K` for all `t ≥ 0`, `x'(t) = -∇ V (x t) + f t` for all
`t > 0`, `‖f t‖ ≤ C * Real.exp (-lam * t)` for all `t > 0` (`C > 0`, `lam > 0`), and
`t ↦ ‖∇ V (x t)‖ ^ 2` is uniformly continuous on `[0, ∞)`. Then there exists `x_inf ∈ K` such that
`∇ V x_inf = 0` and `x t → x_inf` as `t → +∞`. -/
theorem exists_tendsto_of_perturbed_gradient_analytic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → ℝ} {f x : ℝ → E} {K : Set E} {C lam : ℝ}
    (hC : 0 < C) (hlam : 0 < lam)
    (hf : ∀ t > (0 : ℝ), ‖f t‖ ≤ C * Real.exp (-lam * t))
    (hK : IsCompact K) (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ K)
    (hV_an : AnalyticOnNhd ℝ V K)
    (hgrad_uc : UniformContinuousOn (fun t : ℝ ↦ ‖∇ V (x t)‖ ^ 2) (Ici 0))
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_ode : ∀ t > (0 : ℝ), HasDerivAt x (-∇ V (x t) + f t) t) :
    ∃ x_inf ∈ K, ∇ V x_inf = 0 ∧ Tendsto x atTop (𝓝 x_inf) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  -- Step 1: Continuity and uniform bounds for `V` and `∇ V` on `K`.
  have hV_cont_K : ContinuousOn V K := hV_an.continuousOn
  have hgrad_cont_K : ContinuousOn (∇ V) K := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hV_an y hy).eventually_analyticAt
    have hopen : IsOpen (Metric.ball y r) := Metric.isOpen_ball
    have han_ball : AnalyticOnNhd ℝ V (Metric.ball y r) := hball
    have hfd_an : AnalyticAt ℝ (fderiv ℝ V) y :=
      han_ball.fderiv_of_isOpen hopen y (mem_ball_self hr)
    have hgrad_eq : ∇ V = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ V := by
      ext z; rfl
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      hfd_an.continuousAt).continuousWithinAt
  obtain ⟨M_V, hMV_le⟩ := hK.exists_bound_of_continuousOn hV_cont_K
  -- Step 2: Chain rule for `V ∘ x` on `(0, ∞)` and energy dissipation identity.
  have hVx_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0) :=
    hV_cont_K.comp hx_cont fun t ht ↦ hx_mem t ht
  have hVx_deriv : ∀ t > (0 : ℝ),
      HasDerivAt (fun s ↦ V (x s)) (-‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t)) t := by
    intro t ht
    have hV_diff : HasFDerivAt V (fderiv ℝ V (x t)) (x t) :=
      (hV_an (x t) (hx_mem t ht.le)).differentiableAt.hasFDerivAt
    have hcomp := hV_diff.comp_hasDerivAt t (hx_ode t ht)
    have hval : fderiv ℝ V (x t) (-∇ V (x t) + f t) =
        -‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t) := by
      rw [← inner_gradient_left, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
    exact hval ▸ hcomp
  let E_aux : ℝ → ℝ := fun t ↦ V (x t) + (C ^ 2 / (2 * lam)) * Real.exp (-2 * lam * t)
  let dE : ℝ → ℝ := fun t ↦
    -‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t) - C ^ 2 * Real.exp (-2 * lam * t)
  have hE_aux_cont : ContinuousOn E_aux (Ici 0) :=
    hVx_cont.add (Continuous.continuousOn (by fun_prop))
  have hE_aux_deriv : ∀ t > (0 : ℝ), HasDerivAt E_aux (dE t) t := by
    intro t ht
    have hd_exp : HasDerivAt (fun s : ℝ ↦ (C ^ 2 / (2 * lam)) * Real.exp (-2 * lam * s))
        (-(C ^ 2 * Real.exp (-2 * lam * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * lam * s) (-2 * lam) t := by
        simpa using (hasDerivAt_id' t).const_mul (-2 * lam)
      have h2 : HasDerivAt (fun s : ℝ ↦ (C ^ 2 / (2 * lam)) * Real.exp (-2 * lam * s))
          ((C ^ 2 / (2 * lam)) * (Real.exp (-2 * lam * t) * (-2 * lam))) t :=
        ((Real.hasDerivAt_exp (-2 * lam * t)).comp t h1).const_mul (C ^ 2 / (2 * lam))
      have heq : (C ^ 2 / (2 * lam)) * (Real.exp (-2 * lam * t) * (-2 * lam)) =
          -(C ^ 2 * Real.exp (-2 * lam * t)) := by
        field_simp [hlam.ne']
      rwa [heq] at h2
    have hsum : HasDerivAt E_aux
        ((-‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t)) +
          (-(C ^ 2 * Real.exp (-2 * lam * t)))) t :=
      (hVx_deriv t ht).add hd_exp
    have hdE_eq : (-‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t)) +
        (-(C ^ 2 * Real.exp (-2 * lam * t))) = dE t := by dsimp [dE]; ring
    rwa [hdE_eq] at hsum
  have hE_aux_dissip : ∀ t > (0 : ℝ), dE t ≤ -(1 / 2 : ℝ) * ‖∇ V (x t)‖ ^ 2 := by
    intro t ht
    dsimp only [dE]
    have hcs : inner ℝ (∇ V (x t)) (f t) ≤ ‖∇ V (x t)‖ * (C * Real.exp (-lam * t)) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _))
    have hyoung : ‖∇ V (x t)‖ * (C * Real.exp (-lam * t)) ≤
        (1 / 2 : ℝ) * ‖∇ V (x t)‖ ^ 2 + (1 / 2 : ℝ) * (C * Real.exp (-lam * t)) ^ 2 := by
      nlinarith [sq_nonneg (‖∇ V (x t)‖ - C * Real.exp (-lam * t))]
    have hexp_sq : (C * Real.exp (-lam * t)) ^ 2 = C ^ 2 * Real.exp (-2 * lam * t) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hexp_pos : 0 ≤ C ^ 2 * Real.exp (-2 * lam * t) := by positivity
    linarith
  have hE_aux_anti : AntitoneOn E_aux (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hE_aux_cont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hE_aux_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hE_aux_deriv t ht).deriv]
      linarith [hE_aux_dissip t ht, sq_nonneg ‖∇ V (x t)‖]
  have hE_aux_bdd : BddBelow (E_aux '' Ici 0) := by
    refine ⟨-M_V, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hVt : |V (x t)| ≤ M_V := by simpa [Real.norm_eq_abs] using hMV_le (x t) (hx_mem t ht)
    have hexp_nn : 0 ≤ (C ^ 2 / (2 * lam)) * Real.exp (-2 * lam * t) := by positivity
    dsimp only [E_aux]
    linarith [(abs_le.mp hVt).1]
  have hE_aux_lim : Tendsto E_aux atTop (𝓝 (⨅ t : ↥(Ici (0 : ℝ)), E_aux t)) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hE_aux_anti hE_aux_bdd
  set V_inf : ℝ := ⨅ t : ↥(Ici (0 : ℝ)), E_aux t
  have hexp2_lim : Tendsto (fun t : ℝ ↦ (C ^ 2 / (2 * lam)) * Real.exp (-2 * lam * t))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(2 * lam * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))
    have h2 : (fun t : ℝ ↦ (C ^ 2 / (2 * lam)) * Real.exp (-2 * lam * t)) =
        fun t ↦ (C ^ 2 / (2 * lam)) * Real.exp (-(2 * lam * t)) := by ext t; ring_nf
    rw [h2]
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C ^ 2 / (2 * lam))
  have hVx_lim : Tendsto (fun t ↦ V (x t)) atTop (𝓝 V_inf) := by
    have hsub := hE_aux_lim.sub hexp2_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun t ↦ by simp [E_aux]
  -- Step 3: Integrability of `dE` on `(0, ∞)` and Barbalat vanishing `‖∇ V (x t)‖ → 0`.
  have hdE_int : IntegrableOn dE (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonpos (hE_aux_cont 0 le_rfl)
      (fun t ht ↦ hE_aux_deriv t ht)
      (fun t ht ↦ by linarith [hE_aux_dissip t ht, sq_nonneg ‖∇ V (x t)‖])
      hE_aux_lim
  have hgrad_sq_cont : ContinuousOn (fun t : ℝ ↦ ‖∇ V (x t)‖ ^ 2) (Ici 0) :=
    (continuous_norm.pow 2).comp_continuousOn (hgrad_cont_K.comp hx_cont hx_mem)
  have hgrad_sq_int_Ioi : IntegrableOn (fun t : ℝ ↦ ‖∇ V (x t)‖ ^ 2) (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' (hdE_int.const_mul (-2))
      ((hgrad_sq_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t (ht : 0 < t) ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      linarith [hE_aux_dissip t ht]
  have hgrad_sq_int_Ici : IntegrableOn (fun t : ℝ ↦ ‖∇ V (x t)‖ ^ 2) (Ici (0 : ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hgrad_sq_int_Ioi
  have hgrad_sq_lim : Tendsto (fun t : ℝ ↦ ‖∇ V (x t)‖ ^ 2) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hgrad_sq_int_Ici hgrad_uc
  have hgrad_lim : Tendsto (fun t : ℝ ↦ ‖∇ V (x t)‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hgrad_sq_lim
    rw [Real.sqrt_zero] at h
    exact h.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  -- Step 4: Measurability of `f` on `(0, ∞)`, properties of the ω-limit set `Ω`, and Łojasiewicz.
  have hf_meas_Ioi : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
    have hx_meas : AEStronglyMeasurable (deriv x) (volume.restrict (Ioi (0 : ℝ))) :=
      aestronglyMeasurable_deriv x _
    have hg_meas : AEStronglyMeasurable (fun t ↦ ∇ V (x t)) (volume.restrict (Ioi (0 : ℝ))) :=
      ((hgrad_cont_K.comp hx_cont hx_mem).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    refine (hx_meas.add hg_meas).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp [(hx_ode t ht).deriv]
  have hx_maps : MapsTo x (Ici 0) K := fun t ht ↦ hx_mem t ht
  have hbdd_x : Bornology.IsBounded (x '' Ici 0) := hK.isBounded.subset hx_maps.image_subset
  have hΩ_ne : (omegaLimitSet x).Nonempty := nonempty_omegaLimitSet_of_isBounded hbdd_x
  have hΩ_comp : IsCompact (omegaLimitSet x) := isCompact_omegaLimitSet_of_isBounded hbdd_x
  have hΩ_sub_K : omegaLimitSet x ⊆ K := by
    intro z hz
    rw [omegaLimitSet_eq_iInter_closure, mem_iInter] at hz
    exact closure_minimal hx_maps.image_subset hK.isClosed (hz 0)
  have hΩ_const_and_crit : ∀ z ∈ omegaLimitSet x, V z = V_inf ∧ ∇ V z = 0 := by
    intro z hz
    obtain ⟨t_seq, ht_top, hxt_lim⟩ := mem_omegaLimitSet_iff_exists_seq.1 hz
    have ht_nn : ∀ᶠ k in atTop, 0 ≤ t_seq k := ht_top.eventually (eventually_ge_atTop 0)
    have hVz_lim : Tendsto (fun k ↦ V (x (t_seq k))) atTop (𝓝 (V z)) := by
      have h1 := (hV_cont_K z (hΩ_sub_K hz)).tendsto
      exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hxt_lim, ht_nn.mono fun k hk ↦ hx_mem (t_seq k) hk⟩)
    have hV_eq : V z = V_inf := tendsto_nhds_unique hVz_lim (hVx_lim.comp ht_top)
    have hgz_lim : Tendsto (fun k ↦ ‖∇ V (x (t_seq k))‖) atTop (𝓝 ‖∇ V z‖) := by
      have h1 := (hgrad_cont_K z (hΩ_sub_K hz)).tendsto
      exact (continuous_norm.tendsto _).comp (h1.comp (tendsto_nhdsWithin_iff.2
        ⟨hxt_lim, ht_nn.mono fun k hk ↦ hx_mem (t_seq k) hk⟩))
    have hgz_zero : ‖∇ V z‖ = 0 := tendsto_nhds_unique hgz_lim (hgrad_lim.comp ht_top)
    exact ⟨hV_eq, norm_eq_zero.1 hgz_zero⟩
  obtain ⟨ε_L, hε_L, C_L, hC_L, θ_L, hθ_L, hloj⟩ :=
    AnalyticAt.exists_uniform_lojasiewicz_gradient_of_isCompact hΩ_comp hΩ_ne
      (fun z hz ↦ (hΩ_const_and_crit z hz).1) (fun z hz ↦ hV_an z (hΩ_sub_K hz))
  -- Step 5: Desingularize `H t = V (x t) - V_inf + A_p * exp (-ν * t)` with `θ' = max θ_L (3/4)`.
  let θ' : ℝ := max θ_L (3 / 4)
  have hθ'_mem : θ' ∈ Ico (3 / 4 : ℝ) 1 := ⟨le_max_right _ _, max_lt hθ_L.2 (by norm_num)⟩
  have hθ'_ge : θ_L ≤ θ' := le_max_left _ _
  have h1_sub_θ' : 0 < 1 - θ' := sub_pos.2 hθ'_mem.2
  have hθ'_pos : 0 < θ' := by linarith [hθ'_mem.1]
  let ν : ℝ := lam / θ'
  have hν_pos : 0 < ν := div_pos hlam hθ'_pos
  have hν_lt_2lam : ν < 2 * lam := by
    dsimp [ν]
    rw [div_lt_iff₀ hθ'_pos]
    nlinarith [hθ'_mem.1]
  have hν_eq : ν * θ' = lam := div_mul_cancel₀ lam hθ'_pos.ne'
  let A_p : ℝ := (C ^ 2 + 2) / (2 * ν)
  have hAp_pos : 0 < A_p := div_pos (by positivity) (by positivity)
  let H : ℝ → ℝ := fun t ↦ V (x t) - V_inf + A_p * Real.exp (-ν * t)
  let dH : ℝ → ℝ := fun t ↦
    -‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t) - (C ^ 2 / 2 + 1) * Real.exp (-ν * t)
  have hH_cont : ContinuousOn H (Ici 0) :=
    (hVx_cont.sub continuousOn_const).add (Continuous.continuousOn (by fun_prop))
  have hH_deriv : ∀ t > (0 : ℝ), HasDerivAt H (dH t) t := by
    intro t ht
    have hd_exp : HasDerivAt (fun s : ℝ ↦ A_p * Real.exp (-ν * s))
        (-((C ^ 2 / 2 + 1) * Real.exp (-ν * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -ν * s) (-ν) t := by
        simpa using (hasDerivAt_id' t).const_mul (-ν)
      have h2 : HasDerivAt (fun s : ℝ ↦ A_p * Real.exp (-ν * s))
          (A_p * (Real.exp (-ν * t) * (-ν))) t :=
        ((Real.hasDerivAt_exp (-ν * t)).comp t h1).const_mul A_p
      have heq_val : A_p * (Real.exp (-ν * t) * (-ν)) =
          -((C ^ 2 / 2 + 1) * Real.exp (-ν * t)) := by
        have hAp_mul : A_p * ν = C ^ 2 / 2 + 1 := by
          dsimp [A_p]; field_simp [hν_pos.ne']
        calc A_p * (Real.exp (-ν * t) * (-ν))
            = -(A_p * ν) * Real.exp (-ν * t) := by ring
          _ = -((C ^ 2 / 2 + 1) * Real.exp (-ν * t)) := by rw [hAp_mul]; ring
      rwa [heq_val] at h2
    have hsum : HasDerivAt H
        ((-‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t)) +
          (-((C ^ 2 / 2 + 1) * Real.exp (-ν * t)))) t :=
      ((hVx_deriv t ht).sub_const V_inf).add hd_exp
    have hdH_eq : (-‖∇ V (x t)‖ ^ 2 + inner ℝ (∇ V (x t)) (f t)) +
        (-((C ^ 2 / 2 + 1) * Real.exp (-ν * t))) = dH t := by dsimp [dH]; ring
    rwa [hdH_eq] at hsum
  have hdH_le : ∀ t > (0 : ℝ), dH t ≤ -(1 / 2 : ℝ) * ‖∇ V (x t)‖ ^ 2 - Real.exp (-ν * t) := by
    intro t ht
    dsimp only [dH]
    have hcs : inner ℝ (∇ V (x t)) (f t) ≤ ‖∇ V (x t)‖ * (C * Real.exp (-lam * t)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _))
    have hyoung : ‖∇ V (x t)‖ * (C * Real.exp (-lam * t)) ≤
        (1 / 2 : ℝ) * ‖∇ V (x t)‖ ^ 2 + (C ^ 2 / 2) * Real.exp (-2 * lam * t) := by
      have hexp_sq : (C * Real.exp (-lam * t)) ^ 2 = C ^ 2 * Real.exp (-2 * lam * t) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      nlinarith [sq_nonneg (‖∇ V (x t)‖ - C * Real.exp (-lam * t)), hexp_sq]
    have hexp_le : Real.exp (-2 * lam * t) ≤ Real.exp (-ν * t) :=
      Real.exp_le_exp.2 (by nlinarith [hν_lt_2lam, ht])
    nlinarith [sq_pos_of_pos hC]
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    have hexp_ν_lim : Tendsto (fun t : ℝ ↦ A_p * Real.exp (-ν * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(ν * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hν_pos)
      have h2 : (fun t : ℝ ↦ A_p * Real.exp (-ν * t)) = fun t ↦ A_p * Real.exp (-(ν * t)) := by
        ext t; ring_nf
      rw [h2]
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A_p
    simpa [H] using (hVx_lim.sub_const V_inf).add hexp_ν_lim
  have hH_anti : AntitoneOn H (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hH_cont ?_ ?_
    · intro t ht; rw [interior_Ici] at ht
      exact (hH_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hH_deriv t ht).deriv]
      linarith [hdH_le t ht, sq_nonneg ‖∇ V (x t)‖, Real.exp_pos (-ν * t)]
  have hH_pos : ∀ t ≥ (0 : ℝ), 0 < H t := by
    intro t ht
    have hlt : H (t + 1) < H t := by
      have hsub : Icc t (t + 1) ⊆ Ici 0 := fun s hs ↦ ht.trans hs.1
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope H (lt_add_one t)
        (hH_cont.mono hsub)
        (fun s hs ↦ (hH_deriv s (ht.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
      have hc_neg : deriv H c < 0 := by
        rw [(hH_deriv c (ht.trans_lt hc_mem.1)).deriv]
        linarith [hdH_le c (ht.trans_lt hc_mem.1), sq_nonneg ‖∇ V (x c)‖, Real.exp_pos (-ν * c)]
      rw [add_sub_cancel_left, div_one] at hc_eq
      linarith
    have hge0 : 0 ≤ H (t + 1) := by
      refine le_of_tendsto_of_tendsto hH_lim tendsto_const_nhds ?_
      filter_upwards [eventually_ge_atTop (t + 1)] with s (hs : t + 1 ≤ s)
      have ht1 : t + 1 ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
      have hs0 : s ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
      exact hH_anti ht1 hs0 hs
    linarith
  have hinfDist_lim : Tendsto (fun t ↦ Metric.infDist (x t) (omegaLimitSet x)) atTop (𝓝 0) :=
    tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd_x
  have hVdiff_lim : Tendsto (fun t ↦ |V (x t) - V_inf|) atTop (𝓝 0) := by
    simpa using (hVx_lim.sub_const V_inf).abs
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 <|
    (hinfDist_lim.eventually (Iio_mem_nhds hε_L)).and
      (hVdiff_lim.eventually (Iio_mem_nhds one_pos))
  let T₀ : ℝ := max T₁ 1
  have hT₀_ge1 : 1 ≤ T₀ := le_max_right _ _
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge1
  let K₁ : ℝ := 2 * max C_L (A_p ^ θ')
  have hK₁_pos : 0 < K₁ := mul_pos two_pos (lt_max_of_lt_left hC_L)
  have hH_rpow_le : ∀ t ≥ T₀, (H t) ^ θ' ≤ K₁ * (‖∇ V (x t)‖ + Real.exp (-lam * t)) := by
    intro t ht
    obtain ⟨hdist_t, hV_lt1_t⟩ := hT₁ t ((le_max_left _ _).trans ht)
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hH_le_sum : H t ≤ |V (x t) - V_inf| + A_p * Real.exp (-ν * t) := by
      dsimp only [H]; linarith [le_abs_self (V (x t) - V_inf)]
    let a := |V (x t) - V_inf|
    let b := A_p * Real.exp (-ν * t)
    have ha_nn : 0 ≤ a := abs_nonneg _
    have hb_nn : 0 ≤ b := by positivity
    have hsum_rpow : (a + b) ^ θ' ≤ 2 * (a ^ θ' + b ^ θ') := by
      have hmax : a + b ≤ 2 * max a b := by
        rcases le_total a b with h | h <;>
          [simp [max_eq_right h]; simp [max_eq_left h]] <;> linarith
      calc (a + b) ^ θ'
          ≤ (2 * max a b) ^ θ' := Real.rpow_le_rpow (add_nonneg ha_nn hb_nn) hmax hθ'_pos.le
        _ = 2 ^ θ' * (max a b) ^ θ' := Real.mul_rpow zero_le_two (le_max_of_le_left ha_nn)
        _ ≤ 2 * (max a b) ^ θ' := by
            have h2pow : (2 : ℝ) ^ θ' ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hθ'_mem.2.le
            rw [Real.rpow_one] at h2pow
            exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (le_max_of_le_left ha_nn) _)
        _ ≤ 2 * (a ^ θ' + b ^ θ') := by
            rcases le_total a b with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha_nn θ']
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb_nn θ']
    have ha_loj : a ^ θ' ≤ C_L * ‖∇ V (x t)‖ := by
      by_cases ha0 : V (x t) - V_inf = 0
      · dsimp [a]; rw [ha0, abs_zero, Real.zero_rpow hθ'_pos.ne']
        exact mul_nonneg hC_L.le (norm_nonneg _)
      · calc a ^ θ' ≤ a ^ θ_L :=
              Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha0) hV_lt1_t.le hθ'_ge
          _ ≤ C_L * ‖∇ V (x t)‖ := hloj (x t) hdist_t hV_lt1_t
    have hb_exp : b ^ θ' = A_p ^ θ' * Real.exp (-lam * t) := by
      dsimp [b]
      rw [Real.mul_rpow hAp_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      calc -ν * t * θ' = -(ν * θ') * t := by ring
        _ = -lam * t := by rw [hν_eq]
    calc (H t) ^ θ'
        ≤ (a + b) ^ θ' := Real.rpow_le_rpow (hH_pos t ht_pos.le).le hH_le_sum hθ'_pos.le
      _ ≤ 2 * (a ^ θ' + b ^ θ') := hsum_rpow
      _ ≤ 2 * (C_L * ‖∇ V (x t)‖ + A_p ^ θ' * Real.exp (-lam * t)) := by
          rw [hb_exp]; linarith
      _ ≤ 2 * (max C_L (A_p ^ θ') * ‖∇ V (x t)‖ + max C_L (A_p ^ θ') * Real.exp (-lam * t)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = K₁ * (‖∇ V (x t)‖ + Real.exp (-lam * t)) := by dsimp [K₁]; ring
  let Ψ : ℝ → ℝ := fun t ↦ -((H t) ^ (1 - θ'))
  let dΨ : ℝ → ℝ := fun t ↦ (1 - θ') * (H t) ^ (-θ') * (-dH t)
  have hΨ_cont : ContinuousWithinAt Ψ (Ici T₀) T₀ := by
    have hsub_T₀ : Ici T₀ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.2 hT₀_pos.le
    have h1 : ContinuousWithinAt H (Ici T₀) T₀ := (hH_cont.mono hsub_T₀) T₀ self_mem_Ici
    exact ((Real.continuousAt_rpow_const _ _
      (Or.inl (hH_pos T₀ hT₀_pos.le).ne')).comp_continuousWithinAt h1).neg
  have hΨ_deriv : ∀ t ∈ Ioi T₀, HasDerivAt Ψ (dΨ t) t := by
    intro t (ht : T₀ < t)
    have ht_pos : 0 < t := hT₀_pos.trans ht
    have hHt_pos : 0 < H t := hH_pos t ht_pos.le
    have h1 := (hH_deriv t ht_pos).rpow_const (p := 1 - θ') (Or.inl hHt_pos.ne')
    have h2 := h1.neg
    convert h2 using 1
    dsimp [dΨ]
    rw [show 1 - θ' - 1 = -θ' by ring]
    ring
  have hdΨ_nn : ∀ t ∈ Ioi T₀, 0 ≤ dΨ t := by
    intro t (ht : T₀ < t)
    have ht_pos : 0 < t := hT₀_pos.trans ht
    have hneg_dH_nn : 0 ≤ -dH t := by
      linarith [hdH_le t ht_pos, sq_nonneg ‖∇ V (x t)‖, Real.exp_pos (-ν * t)]
    have hpow_pos : 0 ≤ (H t) ^ (-θ') := (Real.rpow_pos_of_pos (hH_pos t ht_pos.le) _).le
    exact mul_nonneg (mul_nonneg h1_sub_θ'.le hpow_pos) hneg_dH_nn
  have hΨ_lim : Tendsto Ψ atTop (𝓝 0) := by
    have h1 := ((Real.continuous_rpow_const h1_sub_θ'.le).tendsto 0).comp hH_lim
    rw [Real.zero_rpow h1_sub_θ'.ne'] at h1
    simpa [Ψ] using h1.neg
  have hdΨ_int : IntegrableOn dΨ (Ioi T₀) volume :=
    integrableOn_Ioi_deriv_of_nonneg hΨ_cont hΨ_deriv hdΨ_nn hΨ_lim
  have hgrad_le_dΨ : ∀ t ∈ Ioi T₀,
      ‖∇ V (x t)‖ ≤ Real.exp (-lam * t) + (4 * K₁ / (1 - θ')) * dΨ t := by
    intro t (ht : T₀ < t)
    have ht_pos : 0 < t := hT₀_pos.trans ht
    by_cases hsmall : ‖∇ V (x t)‖ ≤ Real.exp (-lam * t)
    · have hnonneg : 0 ≤ (4 * K₁ / (1 - θ')) * dΨ t :=
        mul_nonneg (div_nonneg (by positivity) h1_sub_θ'.le) (hdΨ_nn t ht)
      linarith
    · push Not at hsmall
      have hHt_pos : 0 < H t := hH_pos t ht_pos.le
      have hrpow_bound : (H t) ^ θ' ≤ 2 * K₁ * ‖∇ V (x t)‖ := by
        calc (H t) ^ θ'
            ≤ K₁ * (‖∇ V (x t)‖ + Real.exp (-lam * t)) := hH_rpow_le t ht.le
          _ ≤ K₁ * (‖∇ V (x t)‖ + ‖∇ V (x t)‖) :=
              mul_le_mul_of_nonneg_left (by linarith) hK₁_pos.le
          _ = 2 * K₁ * ‖∇ V (x t)‖ := by ring
      have hmul_inv : 1 ≤ 2 * K₁ * ‖∇ V (x t)‖ * (H t) ^ (-θ') := by
        have h1 := mul_le_mul_of_nonneg_right hrpow_bound (Real.rpow_pos_of_pos hHt_pos (-θ')).le
        rw [← Real.rpow_add hHt_pos, add_neg_cancel, Real.rpow_zero] at h1
        exact h1
      have hneg_dH : (1 / 2 : ℝ) * ‖∇ V (x t)‖ ^ 2 ≤ -dH t := by
        linarith [hdH_le t ht_pos, Real.exp_pos (-ν * t)]
      have hstep : ‖∇ V (x t)‖ ≤ (4 * K₁ / (1 - θ')) * dΨ t := by
        have hgnorm_pos : 0 < ‖∇ V (x t)‖ := (Real.exp_pos _).trans hsmall
        have h2 := mul_le_mul_of_nonneg_left hmul_inv hgnorm_pos.le
        have h3 : ‖∇ V (x t)‖ ≤ 2 * K₁ * ‖∇ V (x t)‖ ^ 2 * (H t) ^ (-θ') := by nlinarith
        have h4 : ‖∇ V (x t)‖ ^ 2 ≤ 2 * (-dH t) := by linarith
        have h5 : ‖∇ V (x t)‖ ≤ 4 * K₁ * (-dH t) * (H t) ^ (-θ') := by
          have hp : 0 ≤ (H t) ^ (-θ') := (Real.rpow_pos_of_pos hHt_pos (-θ')).le
          have h4' := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * K₁)) hp
          linarith
        have h6 : 4 * K₁ * (-dH t) * (H t) ^ (-θ') = (4 * K₁ / (1 - θ')) * dΨ t := by
          dsimp [dΨ]; field_simp [h1_sub_θ'.ne']
        exact h5.trans_eq h6
      linarith [Real.exp_pos (-lam * t)]
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Ioi T₀) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) T₀
  have hgrad_int : IntegrableOn (fun t : ℝ ↦ -∇ V (x t)) (Ioi T₀) volume := by
    have hcont_sub : ContinuousOn (fun t : ℝ ↦ -∇ V (x t)) (Ioi T₀) :=
      ((hgrad_cont_K.comp hx_cont hx_mem).neg).mono (fun s (hs : T₀ < s) ↦ (hT₀_pos.trans hs).le)
    refine Integrable.mono' (hexp_int.add (hdΨ_int.const_mul (4 * K₁ / (1 - θ'))))
      (hcont_sub.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht ↦ by
      rw [norm_neg]
      exact hgrad_le_dΨ t ht
  have hf_int : IntegrableOn f (Ioi T₀) volume := by
    refine Integrable.mono' (hexp_int.const_mul C)
      (hf_meas_Ioi.mono_set (Ioi_subset_Ioi hT₀_pos.le)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t (ht : T₀ < t) ↦ hf t (hT₀_pos.trans ht)
  have hx'_int : IntegrableOn (fun t ↦ -∇ V (x t) + f t) (Ioi T₀) volume :=
    hgrad_int.add hf_int
  have hx_tendsto : Tendsto x atTop (𝓝 (limUnder atTop x)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun t (ht : T₀ < t) ↦ hx_ode t (hT₀_pos.trans ht)) hx'_int
  let x_inf : E := limUnder atTop x
  have hx_inf_mem_Ω : x_inf ∈ omegaLimitSet x := mem_omegaLimitSet_of_tendsto hx_tendsto
  exact ⟨x_inf, hΩ_sub_K hx_inf_mem_Ω, (hΩ_const_and_crit x_inf hx_inf_mem_Ω).2, hx_tendsto⟩

end PerturbedAnalyticGradientFlow

section Witnesses

/-- **Active witness**: for the quadratic potential `V(z) = z ^ 2 / 2` on `ℝ` and exponentially
decaying forcing `f(t) = Real.exp (-2 * t)`, the trajectory
`x(t) = Real.exp (-t) - Real.exp (-2 * t)` stays in the compact interval `[-1, 1]`, solves
`x'(t) = -∇ V (x t) + f t`, has uniformly continuous squared gradient norm on `[0, ∞)`, and
converges to the critical point `0 ∈ [-1, 1]`. -/
theorem exists_tendsto_perturbed_gradient_quadratic_witness :
    let V : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    let f : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t) - Real.exp (-2 * t)
    (∀ t ≥ (0 : ℝ), x t ∈ Icc (-1 : ℝ) 1) ∧
    (∀ t > (0 : ℝ), HasDerivAt x (-∇ V (x t) + f t) t) ∧
    ∃ x_inf ∈ Icc (-1 : ℝ) 1, ∇ V x_inf = 0 ∧ Tendsto x atTop (𝓝 x_inf) := by
  intro V f x
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Icc (-1 : ℝ) 1 := fun t ht ↦ by
    have h1 : 0 < Real.exp (-t) := Real.exp_pos _
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have h4 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    dsimp [x]
    exact ⟨by linarith, by linarith⟩
  have hgrad_V : ∀ z : ℝ, ∇ V z = z := fun z ↦ by
    have h := TauCeti.gradient_mul_norm_sq_add (E := ℝ) 1 0 z
    have hfun : (fun y : ℝ ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = V := by
      ext y; simp [V, Real.norm_eq_abs, sq_abs]; ring
    rw [hfun, one_smul] at h
    exact h
  have hd_exp1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h
  have hd_exp2 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2)
    have h := (Real.hasDerivAt_exp (-2 * t)).comp t hlin
    have heq : Real.exp (-2 * t) * (-2) = -2 * Real.exp (-2 * t) := by ring
    exact heq ▸ h
  have hx_ode : ∀ t > (0 : ℝ), HasDerivAt x (-∇ V (x t) + f t) t := fun t _ ↦ by
    have hsub := (hd_exp1 t).sub (hd_exp2 t)
    have heq : -Real.exp (-t) - (-2 * Real.exp (-2 * t)) = -∇ V (x t) + f t := by
      rw [hgrad_V]; dsimp [x, f]; ring
    exact heq ▸ hsub
  have hV_an : AnalyticOnNhd ℝ V (Icc (-1 : ℝ) 1) := fun z _ ↦
    (analyticAt_id.pow 2).mul analyticAt_const
  have hgrad_uc : UniformContinuousOn (fun t : ℝ ↦ ‖∇ V (x t)‖ ^ 2) (Ici 0) := by
    have hderiv_bdd : ∀ t ∈ Ici (0 : ℝ),
        ‖deriv (fun s : ℝ ↦ ‖∇ V (x s)‖ ^ 2) t‖ ≤ 8 := fun t ht ↦ by
      have hsq_eq : (fun s : ℝ ↦ ‖∇ V (x s)‖ ^ 2) = fun s ↦ (x s) ^ 2 := by
        ext s; rw [hgrad_V, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      have hd_sq : HasDerivAt (fun s ↦ (x s) ^ 2)
          (2 * x t * (-Real.exp (-t) - (-2 * Real.exp (-2 * t)))) t := by
        have h1 := ((hd_exp1 t).sub (hd_exp2 t)).pow 2
        convert h1 using 1; dsimp [x]; ring
      rw [hd_sq.deriv, Real.norm_eq_abs]
      have hxt := hx_mem t ht
      have ht0 : 0 ≤ t := ht
      have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have he2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h1 : |x t| ≤ 1 := abs_le.2 hxt
      have h2 : |-Real.exp (-t) - -2 * Real.exp (-2 * t)| ≤ 3 := by
        rw [abs_le]
        exact ⟨by linarith [Real.exp_pos (-t), Real.exp_pos (-2 * t)],
          by linarith [Real.exp_pos (-t), Real.exp_pos (-2 * t)]⟩
      calc |2 * x t * (-Real.exp (-t) - -2 * Real.exp (-2 * t))|
          = 2 * |x t| * |-Real.exp (-t) - -2 * Real.exp (-2 * t)| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * 1 * 3 := by gcongr
        _ ≤ 8 := by norm_num
    refine ((convex_Ici 0).lipschitzOnWith_of_nnNorm_deriv_le
      (f := fun s : ℝ ↦ ‖∇ V (x s)‖ ^ 2) (C := 8) ?_ fun t ht ↦ ?_).uniformContinuousOn
    · intro t _
      have hsq_eq : (fun s : ℝ ↦ ‖∇ V (x s)‖ ^ 2) = fun s ↦ (x s) ^ 2 := by
        ext s; rw [hgrad_V, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]; fun_prop
    · exact NNReal.coe_le_coe.1 (by simpa using hderiv_bdd t ht)
  refine ⟨hx_mem, hx_ode, exists_tendsto_of_perturbed_gradient_analytic
    one_pos two_pos (fun t _ ↦ by simp [f]) isCompact_Icc hx_mem hV_an hgrad_uc
    (Continuous.continuousOn (by fun_prop)) hx_ode⟩

/-- **Sharpness counterexample (slow non-integrable forcing)**: for the analytic zero potential
`V = 0` on `EuclideanSpace ℝ (Fin 2)`, the unit-circle logarithmic spiral
`x(t) = (cos (log (t + 1)), sin (log (t + 1)))` stays in the compact closed unit ball, satisfies
`x'(t) = -∇ V (x t) + f t` on `(0, ∞)` with `‖f t‖ = 1 / (t + 1) → 0`, and has uniformly continuous
`t ↦ ‖∇ V (x t)‖ ^ 2 = 0`, yet `x(t)` does not converge as `t → +∞` because `f` decays only
algebraically as `O(t⁻¹)` rather than exponentially. -/
theorem not_exists_tendsto_perturbed_gradient_slow_forcing :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![Real.cos (Real.log (t + 1)), Real.sin (Real.log (t + 1))]
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![-(Real.sin (Real.log (t + 1))) / (t + 1),
        Real.cos (Real.log (t + 1)) / (t + 1)]
    (∀ t ≥ (0 : ℝ), x t ∈ Metric.closedBall 0 1) ∧
    AnalyticOnNhd ℝ V (Metric.closedBall 0 1) ∧
    UniformContinuousOn (fun t : ℝ ↦ ‖∇ V (x t)‖ ^ 2) (Ici 0) ∧
    Tendsto (fun t : ℝ ↦ ‖f t‖) atTop (𝓝 0) ∧
    (∀ t > (0 : ℝ), HasDerivAt x (-∇ V (x t) + f t) t) ∧
    ¬ ∃ x_inf : EuclideanSpace ℝ (Fin 2), Tendsto x atTop (𝓝 x_inf) := by
  intro V x f
  have hgrad0 : ∀ z : EuclideanSpace ℝ (Fin 2), ∇ V z = 0 := fun z ↦ by
    simp [V, gradient, fderiv_const_apply]
  have hnorm_cs : ∀ θ : ℝ, ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :
      EuclideanSpace ℝ (Fin 2))‖ = 1 := fun θ ↦ by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  refine ⟨?_, fun _ _ ↦ analyticAt_const, ?_, ?_, ?_, ?_⟩
  · intro t _
    rw [mem_closedBall_zero_iff, hnorm_cs]
  · simp_rw [hgrad0, norm_zero, zero_pow two_ne_zero]
    exact uniformContinuous_const.uniformContinuousOn
  · refine Metric.tendsto_atTop.2 fun ε hε ↦ ⟨1 / ε, fun t ht ↦ ?_⟩
    have ht1 : 0 < t + 1 := by
      have hpos : 0 < 1 / ε := one_div_pos.2 hε
      linarith
    have hnorm_f : ‖f t‖ = 1 / (t + 1) := by
      rw [EuclideanSpace.norm_eq]
      simp only [f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, div_pow, neg_sq]
      rw [← add_div, Real.sin_sq_add_cos_sq, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_sq ht1.le]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hnorm_f]
    have hgt : 1 / ε < t + 1 := by linarith
    rw [div_lt_iff₀ ht1]
    have hmul := (div_lt_iff₀ hε).1 hgt
    linarith
  · intro t ht
    have ht1 : 0 < t + 1 := by linarith
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) ((t + 1)⁻¹) t := by
      have h := (Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id' t).add_const 1)
      simpa [Function.comp_def] using h
    have hd0 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.log (s + 1)))
        (-(Real.sin (Real.log (t + 1))) / (t + 1)) t := by
      have h := (Real.hasDerivAt_cos (Real.log (t + 1))).comp t hd_log
      have heq : -Real.sin (Real.log (t + 1)) * (t + 1)⁻¹ =
          -(Real.sin (Real.log (t + 1))) / (t + 1) := by ring
      exact heq ▸ h
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.log (s + 1)))
        (Real.cos (Real.log (t + 1)) / (t + 1)) t := by
      have h := (Real.hasDerivAt_sin (Real.log (t + 1))).comp t hd_log
      have heq : Real.cos (Real.log (t + 1)) * (t + 1)⁻¹ =
          Real.cos (Real.log (t + 1)) / (t + 1) := by ring
      exact heq ▸ h
    rw [hgrad0, neg_zero, zero_add]
    have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.cos (Real.log (s + 1)), Real.sin (Real.log (s + 1))])
        ![-(Real.sin (Real.log (t + 1))) / (t + 1), Real.cos (Real.log (t + 1)) / (t + 1)] t :=
      hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> [exact hd0; exact hd1]
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hpi
  · rintro ⟨x_inf, hx_lim⟩
    have h0_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have h0_lim : Tendsto (fun t : ℝ ↦ (x t).ofLp 0) atTop (𝓝 (x_inf.ofLp 0)) :=
      (h0_cont.tendsto x_inf).comp hx_lim
    let t_seq : ℕ → ℝ := fun n ↦ Real.exp (2 * (n : ℝ) * Real.pi) - 1
    let s_seq : ℕ → ℝ := fun n ↦ Real.exp ((2 * (n : ℝ) + 1) * Real.pi) - 1
    have hc_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have ht_top : Tendsto t_seq atTop atTop := by
      refine Tendsto.atTop_add (Real.tendsto_exp_atTop.comp ?_) tendsto_const_nhds
      have h1 := tendsto_natCast_atTop_atTop (R := ℝ).const_mul_atTop hc_pos
      exact h1.congr fun n ↦ by ring
    have hs_top : Tendsto s_seq atTop atTop := by
      refine Tendsto.atTop_add (Real.tendsto_exp_atTop.comp ?_) tendsto_const_nhds
      have h1 := (tendsto_natCast_atTop_atTop (R := ℝ).const_mul_atTop hc_pos).atTop_add
        (tendsto_const_nhds (x := Real.pi))
      exact h1.congr fun n ↦ by ring
    have ht_val : ∀ n : ℕ, (x (t_seq n)).ofLp 0 = 1 := fun n ↦ by
      dsimp [x, t_seq]
      rw [sub_add_cancel, Real.log_exp,
        show 2 * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
    have hs_val : ∀ n : ℕ, (x (s_seq n)).ofLp 0 = -1 := fun n ↦ by
      dsimp [x, s_seq]
      rw [sub_add_cancel, Real.log_exp,
        show (2 * (n : ℝ) + 1) * Real.pi = Real.pi + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have h1 : x_inf.ofLp 0 = 1 :=
      tendsto_nhds_unique (h0_lim.comp ht_top)
        (by simp_rw [Function.comp_def, ht_val]; exact tendsto_const_nhds)
    have h2 : x_inf.ofLp 0 = -1 :=
      tendsto_nhds_unique (h0_lim.comp hs_top)
        (by simp_rw [Function.comp_def, hs_val]; exact tendsto_const_nhds)
    linarith

end Witnesses

end ODE
