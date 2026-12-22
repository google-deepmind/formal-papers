module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.ClassicalSolutions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Energy Bounds, Uniqueness, and Forcing Regularity for Coupled Parabolic--ODE Systems

Energy-based overlapping-interval uniqueness, linear-growth a priori bounds, scalar left-endpoint
limits, and continuity and local Hölder propagation of coupled forcing for one-dimensional
semilinear parabolic--ODE systems on $(0, l)$ ($l > 0$):
$$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y), \qquad
  \dot{y} = c^2 y + f_2(t, x, y), \qquad x(0, t) = x(l, t) = 0.$$

All declarations in this file are proved under standard Lean axioms.

## Main declarations

* `PaperLib.SemilinearParabolicODE.classical_uniqueness_coupledParabolicODE`:
  overlapping-interval uniqueness of classical solutions.
* `PaperLib.SemilinearParabolicODE.apriori_bound_of_linear_growth_coupledParabolicODE`: uniform
  a priori state and forcing bounds under linear growth on $[t_0, T)$.
* `PaperLib.SemilinearParabolicODE.tendsto_y_of_bounded_coupledParabolicODE`: left-endpoint limit
  $\lim_{t \to T^-} y(t)$ for bounded scalar state and forcing.
* `PaperLib.SemilinearParabolicODE.continuousOn_forcing_of_isLocHolderLocLipCoupledOn` and
  `PaperLib.SemilinearParabolicODE.exists_holderOn_forcing_of_holder_state`: continuity and local
  Hölder propagation of composed coupled forcing.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open SemilinearParabolicODE

namespace PaperLib.SemilinearParabolicODE

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped InnerProductSpace Real Topology

/-! ### 1. Coupled $H_0^1 \times \mathbb{R}$ Energy Bound -/

section GronwallAndEnergy

/-- Pointwise $H_0^1(0, l)$ squared-norm time derivative along a $W^{2,2}(0, l)$ parabolic
evolution identity. -/
private lemma hasDerivAt_norm_sq_parabolic {l a : ℝ} (hl : 0 < l)
    {u : ℝ → DirichletH10Space l} {u' g : DirichletH10Space l} {s : ℝ}
    (hu : HasDerivAt u u' s)
    {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hw_lo : ((u s).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w)
    (hw_pde : dirichletH10ToL2L l u' =
      a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) + dirichletH10ToL2L l g) :
    HasDerivAt (fun r ↦ ‖u r‖ ^ 2)
      (-2 * a ^ 2 * (∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2) +
        2 * ⟪u s, g⟫_ℝ) s := by
  have hnsq := hasDerivAt_norm_sq_dirichletH10_of_wkp hl hu hw_lo
  have hgrad_mem : MemLp (fun z ↦ Wkp.iteratedGradient 1 w z 1) 2 (volume.restrict (Ioo 0 l)) :=
    (Lp.memLp (W1p.gradient (Wkp.derivW1pL 0 l 2 w))).ae_eq (Wkp.gradient_derivW1pL_ae w)
  have hint_sq : Integrable (fun z ↦ a ^ 2 * (Wkp.iteratedGradient 1 w z 1) ^ 2)
      (volume.restrict (Ioo 0 l)) := by
    simpa only [Pi.mul_apply, ← sq] using (hgrad_mem.integrable_mul hgrad_mem).const_mul (a ^ 2)
  have hint_g : Integrable (fun z ↦ (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l g z)
      (volume.restrict (Ioo 0 l)) := hgrad_mem.integrable_mul (Lp.memLp (dirichletH10ToL2L l g))
  have hae : (fun z ↦ (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l u' z)
      =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦ a ^ 2 * (Wkp.iteratedGradient 1 w z 1) ^ 2 +
          (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l g z := by
    filter_upwards [hw_pde ▸ Lp.coeFn_add (a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w))
      (dirichletH10ToL2L l g), Lp.coeFn_smul (a ^ 2) (W1p.gradient (Wkp.derivW1pL 0 l 2 w)),
      Wkp.gradient_derivW1pL_ae w] with z h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, h3]; ring
  have hint_eq : ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l u' z =
      a ^ 2 * (∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2) +
        ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l g z := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae, integral_add hint_sq hint_g, integral_const_mul]
  have hval : -2 * (∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l u' z) =
      -2 * a ^ 2 * (∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2) + 2 * ⟪u s, g⟫_ℝ := by
    rw [hint_eq, wkp_dirichlet_ibp_dirichletH10Space hl hw_lo g]; ring
  rwa [hval] at hnsq

/-- Coupled $H_0^1(0, l) \times \mathbb{R}$ energy derivative inequality combining parabolic
dissipation, Cauchy--Schwarz, and the scalar ODE. -/
private lemma hasDerivAt_coupled_energy_le {l a c : ℝ} (hl : 0 < l)
    {u : ℝ → DirichletH10Space l} {v : ℝ → ℝ} {u' g₁ : DirichletH10Space l} {v' g₂ s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s)
    {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hw_lo : ((u s).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w)
    (hw_pde : dirichletH10ToL2L l u' =
      a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) + dirichletH10ToL2L l g₁)
    (hw_ode : v' = c ^ 2 * v s + g₂) :
    ∃ d : ℝ, HasDerivAt (fun r ↦ ‖u r‖ ^ 2 + (v r) ^ 2) d s ∧
      d ≤ 2 * c ^ 2 * (v s) ^ 2 + 2 * (‖u s‖ + |v s|) * (‖g₁‖ + |g₂|) := by
  have hdu := hasDerivAt_norm_sq_parabolic hl hu hw_lo hw_pde
  have hdv : HasDerivAt (fun r ↦ (v r) ^ 2) (2 * c ^ 2 * (v s) ^ 2 + 2 * v s * g₂) s := by
    have hpow := hv.pow 2
    rw [hw_ode] at hpow
    convert hpow using 1; ring
  refine ⟨_, hdu.add hdv, ?_⟩
  have hint_nn : 0 ≤ ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2 :=
    intervalIntegral.integral_nonneg hl.le fun _ _ ↦ sq_nonneg _
  have hdiff_np : -2 * a ^ 2 * (∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg a]
  have hcs : ⟪u s, g₁⟫_ℝ ≤ ‖u s‖ * ‖g₁‖ := real_inner_le_norm (u s) g₁
  have hprod : v s * g₂ ≤ |v s| * |g₂| := by simpa only [abs_mul] using le_abs_self (v s * g₂)
  nlinarith [norm_nonneg (u s), abs_nonneg (v s), norm_nonneg g₁, abs_nonneg g₂]

private lemma energy_deriv_lip_bound {c L U V G d : ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hG : G ≤ L * (U + V))
    (hd : d ≤ 2 * c ^ 2 * V ^ 2 + 2 * (U + V) * G) :
    d ≤ (2 * c ^ 2 + 4 * L) * (U ^ 2 + V ^ 2) := by
  have hmul : (U + V) * G ≤ L * (U + V) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hG (add_nonneg hU hV)]
  nlinarith [sq_nonneg c, sq_nonneg (U - V), mul_nonneg hL (sq_nonneg (U - V))]

private lemma energy_deriv_growth_bound {c C U V G d : ℝ}
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V) (hG : G ≤ C * (1 + U + V))
    (hd : d ≤ 2 * c ^ 2 * V ^ 2 + 2 * (U + V) * G) :
    d ≤ (2 * c ^ 2 + 6 * C) * (1 + (U ^ 2 + V ^ 2)) := by
  have hmul : (U + V) * G ≤ C * ((U + V) * (1 + U + V)) := by
    nlinarith [mul_le_mul_of_nonneg_left hG (add_nonneg hU hV)]
  have hq : 2 * ((U + V) * (1 + U + V)) ≤ 6 * (1 + (U ^ 2 + V ^ 2)) := by
    nlinarith [sq_nonneg (U - V), sq_nonneg (U - 1), sq_nonneg (V - 1)]
  have hCq := mul_le_mul_of_nonneg_left hq hC
  nlinarith [sq_nonneg c, sq_nonneg U]

end GronwallAndEnergy

/-! ### 2. Overlapping-Interval Uniqueness of Classical Solutions -/

section Uniqueness

/-- **Overlapping-interval uniqueness of classical coupled parabolic--ODE solutions**: under
local Hölder-in-time and local Lipschitz-in-state forcing on `[t₀, ∞)`, any two classical
solutions sharing the same initial datum `(x₀, y₀)` agree on the overlap `[t₀, min T₁ T₂)`. -/
theorem classical_uniqueness_coupledParabolicODE
    {l a c t₀ : ℝ} (hl : 0 < l)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    {x₀ : DirichletH10Space l} {y₀ : ℝ} {T₁ T₂ : WithTop ℝ}
    {x₁ x₂ : ℝ → DirichletH10Space l} {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsClassicalCoupledParabolicODESol l a c t₀ T₁ f₁ f₂ x₀ y₀ x₁ y₁)
    (h₂ : IsClassicalCoupledParabolicODESol l a c t₀ T₂ f₁ f₂ x₀ y₀ x₂ y₂)
    {t : ℝ} (ht₀ : t₀ ≤ t) (ht₁ : (t : WithTop ℝ) < T₁) (ht₂ : (t : WithTop ℝ) < T₂) :
    x₁ t = x₂ t ∧ y₁ t = y₂ t := by
  rcases eq_or_lt_of_le ht₀ with rfl | _
  · exact ⟨h₁.init_x.trans h₂.init_x.symm, h₁.init_y.trans h₂.init_y.symm⟩
  let E : ℝ → ℝ := fun s ↦ ‖x₁ s - x₂ s‖ ^ 2 + (y₁ s - y₂ s) ^ 2
  have hE_nonneg : ∀ s, 0 ≤ E s := fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE_eq_zero : ∀ s, E s = 0 → x₁ s = x₂ s ∧ y₁ s = y₂ s := by
    intro s hs
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg (y₁ s - y₂ s)])),
      sub_eq_zero.mp (by nlinarith [sq_nonneg ‖x₁ s - x₂ s‖])⟩
  by_contra hne
  have hEt_pos : 0 < E t := lt_of_le_of_ne (hE_nonneg t) (fun h ↦ hne (hE_eq_zero t h.symm))
  have hsub₁ : Set.Icc t₀ t ⊆ {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < T₁} := fun _ ⟨h1, h2⟩ ↦
    ⟨h1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr h2) ht₁⟩
  have hsub₂ : Set.Icc t₀ t ⊆ {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < T₂} := fun _ ⟨h1, h2⟩ ↦
    ⟨h1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr h2) ht₂⟩
  have hx₁_cont := h₁.continuousOn_x.mono hsub₁
  have hx₂_cont := h₂.continuousOn_x.mono hsub₂
  have hy₁_cont := h₁.continuousOn_y.mono hsub₁
  have hy₂_cont := h₂.continuousOn_y.mono hsub₂
  have hE_cont : ContinuousOn E (Set.Icc t₀ t) :=
    ((hx₁_cont.sub hx₂_cont).norm.pow 2).add ((hy₁_cont.sub hy₂_cont).pow 2)
  have hEt₀ : E t₀ = 0 := by
    simp only [E, h₁.init_x, h₂.init_x, h₁.init_y, h₂.init_y, sub_self, norm_zero,
      zero_pow two_ne_zero, add_zero]
  let S : Set ℝ := {s ∈ Set.Icc t₀ t | 0 < E s}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht₀, le_rfl⟩, hEt_pos⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let tStar : ℝ := sInf S
  have ht₀_le_star : t₀ ≤ tStar := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have hstar_le_t : tStar ≤ t := csInf_le hS_bdd ⟨⟨ht₀, le_rfl⟩, hEt_pos⟩
  have hstar_mem : tStar ∈ Set.Icc t₀ t := ⟨ht₀_le_star, hstar_le_t⟩
  have hEstar : E tStar = 0 := by
    by_contra hne_star
    have hpos_star : 0 < E tStar := lt_of_le_of_ne (hE_nonneg tStar) (Ne.symm hne_star)
    have ht₀_lt_star : t₀ < tStar :=
      lt_of_le_of_ne ht₀_le_star fun heq ↦ lt_irrefl (0 : ℝ) (by rwa [← heq, hEt₀] at hpos_star)
    obtain ⟨η, hη, hη_pos⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hE_cont tStar hstar_mem).eventually (Ioi_mem_nhds hpos_star)))
    let m := min (η / 2) ((tStar - t₀) / 2)
    have hm_pos : 0 < m := lt_min (half_pos hη) (half_pos (sub_pos.mpr ht₀_lt_star))
    have hs₀_mem : tStar - m ∈ Set.Icc t₀ t :=
      ⟨by linarith [min_le_right (η / 2) ((tStar - t₀) / 2)], by linarith⟩
    have hs₀_dist : dist (tStar - m) tStar < η := by
      rw [Real.dist_eq, show tStar - m - tStar = -m by ring, abs_neg, abs_of_pos hm_pos]
      linarith [min_le_left (η / 2) ((tStar - t₀) / 2)]
    linarith [csInf_le hS_bdd ⟨hs₀_mem, hη_pos hs₀_dist hs₀_mem⟩]
  have hstar_lt_t : tStar < t := lt_of_le_of_ne hstar_le_t fun heq ↦ by linarith [heq ▸ hEstar]
  obtain ⟨hx_star, hy_star⟩ := hE_eq_zero tStar hEstar
  obtain ⟨ρ, hρ, L, hL, ν, hν, hbd⟩ :=
    (isLocHolderLocLipCoupledOn_iff ..).mp hf_reg tStar ht₀_le_star (x₁ tStar) (y₁ tStar)
  have hx₁_ev : ∀ᶠ s in 𝓝[Set.Icc t₀ t] tStar, ‖x₁ s - x₁ tStar‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      (hx₁_cont tStar hstar_mem).eventually (Metric.ball_mem_nhds (x₁ tStar) hρ)
  have hx₂_ev : ∀ᶠ s in 𝓝[Set.Icc t₀ t] tStar, ‖x₂ s - x₁ tStar‖ < ρ := by
    rw [hx_star]; simpa [Metric.mem_ball, dist_eq_norm] using
      (hx₂_cont tStar hstar_mem).eventually (Metric.ball_mem_nhds (x₂ tStar) hρ)
  have hy₁_ev : ∀ᶠ s in 𝓝[Set.Icc t₀ t] tStar, |y₁ s - y₁ tStar| < ρ := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      (hy₁_cont tStar hstar_mem).eventually (Metric.ball_mem_nhds (y₁ tStar) hρ)
  have hy₂_ev : ∀ᶠ s in 𝓝[Set.Icc t₀ t] tStar, |y₂ s - y₁ tStar| < ρ := by
    rw [hy_star]; simpa [Metric.mem_ball, Real.dist_eq] using
      (hy₂_cont tStar hstar_mem).eventually (Metric.ball_mem_nhds (y₂ tStar) hρ)
  obtain ⟨r, hr_pos, hr_bd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hx₁_ev.and (hx₂_ev.and (hy₁_ev.and hy₂_ev))))
  let δ : ℝ := min (min r ρ / 2) (t - tStar)
  have hδ_pos : 0 < δ := lt_min (half_pos (lt_min hr_pos hρ)) (sub_pos.mpr hstar_lt_t)
  have hδ_le_t : tStar + δ ≤ t := by linarith [min_le_right (min r ρ / 2) (t - tStar)]
  have hδ_lt_r : δ < r := by linarith [min_le_left (min r ρ / 2) (t - tStar), min_le_left r ρ]
  have hδ_lt_ρ : δ < ρ := by linarith [min_le_left (min r ρ / 2) (t - tStar), min_le_right r ρ]
  have hsub_star : Set.Icc tStar (tStar + δ) ⊆ Set.Icc t₀ t := fun _ ⟨h1, h2⟩ ↦
    ⟨ht₀_le_star.trans h1, h2.trans hδ_le_t⟩
  let K : ℝ := 2 * c ^ 2 + 4 * L
  have hstep : ∀ s ∈ Set.Ioo tStar (tStar + δ), ∃ d : ℝ, HasDerivAt E d s ∧ d ≤ K * E s := by
    intro s hs
    have hs₀ : t₀ < s := lt_of_le_of_lt ht₀_le_star hs.1
    have hs₁ : (s : WithTop ℝ) < T₁ :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hs.2.le.trans hδ_le_t)) ht₁
    have hs₂ : (s : WithTop ℝ) < T₂ :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hs.2.le.trans hδ_le_t)) ht₂
    obtain ⟨w₁, hw₁_lo, hw₁_pde, hw₁_ode⟩ := h₁.evolution_at hs₀ hs₁
    obtain ⟨w₂, hw₂_lo, hw₂_pde, hw₂_ode⟩ := h₂.evolution_at hs₀ hs₂
    let w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2 := w₁ - w₂
    have hw_lo : ((x₁ s - x₂ s).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) =
        Wkp.lowerOrder 1 w := by
      rw [toW1p0_sub, Submodule.coe_sub, hw₁_lo, hw₂_lo, ← Wkp.lowerOrderL_apply 1 w₁,
        ← Wkp.lowerOrderL_apply 1 w₂, ← Wkp.lowerOrderL_apply 1 w, map_sub]
      rfl
    have hw_pde : dirichletH10ToL2L l (deriv x₁ s - deriv x₂ s) =
        a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) +
          dirichletH10ToL2L l (f₁ s (x₁ s) (y₁ s) - f₁ s (x₂ s) (y₂ s)) := by
      have hgrad_sub : W1p.gradient (Wkp.derivW1pL 0 l 2 w) =
          W1p.gradient (Wkp.derivW1pL 0 l 2 w₁) - W1p.gradient (Wkp.derivW1pL 0 l 2 w₂) := by
        rw [map_sub, map_sub]
      rw [map_sub, hw₁_pde, hw₂_pde, hgrad_sub, map_sub, smul_sub]
      abel
    have hw_ode : deriv y₁ s - deriv y₂ s =
        c ^ 2 * (y₁ s - y₂ s) + (f₂ s (x₁ s) (y₁ s) - f₂ s (x₂ s) (y₂ s)) := by
      rw [hw₁_ode, hw₂_ode]; ring
    obtain ⟨d, hd, hd_le⟩ := hasDerivAt_coupled_energy_le hl
      ((h₁.hasDerivAt_x hs₀ hs₁).sub (h₂.hasDerivAt_x hs₀ hs₂))
      ((h₁.hasDerivAt_y hs₀ hs₁).sub (h₂.hasDerivAt_y hs₀ hs₂)) hw_lo hw_pde hw_ode
    refine ⟨d, hd, ?_⟩
    have hs_dist_r : dist s tStar < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
    have hs_dist_ρ : |s - tStar| < ρ := by
      rw [abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
    obtain ⟨hx1b, hx2b, hy1b, hy2b⟩ := hr_bd hs_dist_r (hsub_star ⟨hs.1.le, hs.2.le⟩)
    have hlip := hbd s hs₀.le s hs₀.le (x₁ s) (x₂ s) (y₁ s) (y₂ s)
      hs_dist_ρ hx1b hy1b hs_dist_ρ hx2b hy2b
    rw [sub_self, abs_zero, Real.zero_rpow hν.1.ne', zero_add] at hlip
    simp only [Pi.sub_apply] at hd_le
    have hVsq : (y₁ s - y₂ s) ^ 2 = |y₁ s - y₂ s| ^ 2 := (sq_abs _).symm
    change d ≤ (2 * c ^ 2 + 4 * L) * (‖x₁ s - x₂ s‖ ^ 2 + (y₁ s - y₂ s) ^ 2)
    rw [hVsq] at hd_le ⊢
    exact energy_deriv_lip_bound hL (norm_nonneg _) (abs_nonneg _) hlip hd_le
  have hzero : Set.EqOn E (fun _ ↦ 0) (Set.Icc tStar (tStar + δ)) :=
    TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := K) (hE_cont.mono hsub_star)
      (fun s hs ↦ let ⟨_, hd, _⟩ := hstep s hs; hd.differentiableAt)
      hEstar (fun s _ ↦ hE_nonneg s)
      (fun s hs ↦ let ⟨_, hd, hle⟩ := hstep s hs; by rw [hd.deriv]; exact hle)
  obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ_pos)
  have hEs : E s = 0 := hzero ⟨csInf_le hS_bdd hsS, hs_lt.le⟩
  linarith [hsS.2]

end Uniqueness

/-! ### 3. Linear-Growth A Priori Bound and Scalar Left-Endpoint Limit -/

section APrioriAndLimits

/-- **Linear-growth a priori bound**: if a classical solution `(x, y)` on a finite horizon
`[t₀, T)` satisfies linear growth `‖f₁‖ + |f₂| ≤ C * (1 + ‖x‖ + |y|)` along the trajectory,
then `‖x t‖`, `|y t|`, and `‖f₁‖ + |f₂|` remain uniformly bounded on `[t₀, T)`. -/
theorem apriori_bound_of_linear_growth_coupledParabolicODE
    {l a c t₀ T : ℝ} (hl : 0 < l) (hT : t₀ < T)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    {x₀ : DirichletH10Space l} {y₀ : ℝ}
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y)
    {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ t : ℝ, t₀ ≤ t → t < T →
      ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|)) :
    ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧
      ∀ t : ℝ, t₀ ≤ t → t < T →
        ‖x t‖ ≤ R ∧ |y t| ≤ R ∧ ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ M := by
  let E : ℝ → ℝ := fun s ↦ 1 + (‖x s‖ ^ 2 + (y s) ^ 2)
  let K : ℝ := 2 * c ^ 2 + 6 * C
  have hK_nn : 0 ≤ K := by positivity
  have hE₀_nn : 0 ≤ E t₀ := by positivity
  let B : ℝ := Real.exp (K * (T - t₀)) * E t₀
  have hB_nn : 0 ≤ B :=
    mul_nonneg (zero_le_one.trans
      (Real.one_le_exp (mul_nonneg hK_nn (sub_nonneg.mpr hT.le)))) hE₀_nn
  let R : ℝ := Real.sqrt B
  let M : ℝ := C * (1 + 2 * R)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg B
  refine ⟨R, M, hR_nn, mul_nonneg hC (by linarith), fun t ht₀ htT ↦ ?_⟩
  have hsub : Set.Icc t₀ t ⊆ {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < (T : WithTop ℝ)} :=
    fun _ ⟨hs1, hs2⟩ ↦ ⟨hs1, WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hs2 htT)⟩
  have hE_cont : ContinuousOn E (Set.Icc t₀ t) :=
    continuousOn_const.add (((hsol.continuousOn_x.mono hsub).norm.pow 2).add
      ((hsol.continuousOn_y.mono hsub).pow 2))
  have hstep : ∀ s ∈ Set.Ioo t₀ t, ∃ d : ℝ, HasDerivAt E d s ∧ d ≤ K * E s := by
    intro s hs
    have hsT_r : s < T := lt_of_le_of_lt hs.2.le htT
    have hsT : (s : WithTop ℝ) < (T : WithTop ℝ) := WithTop.coe_lt_coe.mpr hsT_r
    obtain ⟨w, hw_lo, hw_pde, hw_ode⟩ := hsol.evolution_at hs.1 hsT
    obtain ⟨d, hd, hd_le⟩ := hasDerivAt_coupled_energy_le hl
      (hsol.hasDerivAt_x hs.1 hsT) (hsol.hasDerivAt_y hs.1 hsT) hw_lo hw_pde hw_ode
    refine ⟨0 + d, (hasDerivAt_const s (1 : ℝ)).add hd, ?_⟩
    rw [zero_add]
    have hVsq : (y s) ^ 2 = |y s| ^ 2 := (sq_abs _).symm
    change d ≤ (2 * c ^ 2 + 6 * C) * (1 + (‖x s‖ ^ 2 + (y s) ^ 2))
    rw [hVsq] at hd_le ⊢
    exact energy_deriv_growth_bound hC (norm_nonneg _) (abs_nonneg _)
      (hgrowth s hs.1.le hsT_r) hd_le
  have hgron : E t ≤ Real.exp (K * (t - t₀)) * E t₀ := by
    have h := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ K) ht₀ hE_cont
      continuousOn_const intervalIntegrable_const
      (fun s hs ↦ let ⟨_, hd, _⟩ := hstep s hs; hd.differentiableAt.hasDerivAt)
      (fun s hs ↦ let ⟨_, hd, hle⟩ := hstep s hs; by rw [hd.deriv]; exact hle)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hEt_le_B : E t ≤ B := hgron.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right htT.le t₀) hK_nn)) hE₀_nn)
  have hx_le : ‖x t‖ ≤ R := le_of_sq_le_sq
    (by rw [Real.sq_sqrt hB_nn]; dsimp only [E] at hEt_le_B; linarith [sq_nonneg (y t)]) hR_nn
  have hy_le : |y t| ≤ R := le_of_sq_le_sq
    (by rw [Real.sq_sqrt hB_nn,
      sq_abs]; dsimp only [E] at hEt_le_B; linarith [sq_nonneg ‖x t‖]) hR_nn
  exact ⟨hx_le, hy_le, (hgrowth t ht₀ htT).trans (by
    calc C * (1 + ‖x t‖ + |y t|) ≤ C * (1 + R + R) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ = M := by ring)⟩

/-- **Left-endpoint limit of the scalar component**: if a classical solution `(x, y)` on
`[t₀, T)` has uniformly bounded `|y t| ≤ R` and `|f₂ t (x t) (y t)| ≤ M`, then `y` has a finite
left limit as `t → T⁻`. -/
theorem tendsto_y_of_bounded_coupledParabolicODE
    {l a c t₀ T : ℝ} (hT : t₀ < T)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    {x₀ : DirichletH10Space l} {y₀ : ℝ}
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y)
    {R M : ℝ}
    (hbdd : ∀ t : ℝ, t₀ ≤ t → t < T → |y t| ≤ R ∧ |f₂ t (x t) (y t)| ≤ M) :
    ∃ yStar : ℝ, Tendsto y (𝓝[<] T) (𝓝 yStar) := by
  have hR_nn : 0 ≤ R := (abs_nonneg (y t₀)).trans (hbdd t₀ le_rfl hT).1
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hbdd t₀ le_rfl hT).2
  let K : ℝ := c ^ 2 * R + M
  have hK_nn : 0 ≤ K := by positivity
  have hlip : ∀ s₁ ∈ Set.Ioo t₀ T, ∀ s₂ ∈ Set.Ioo t₀ T, ‖y s₁ - y s₂‖ ≤ K * ‖s₁ - s₂‖ := by
    intro s₁ hs₁ s₂ hs₂
    refine (convex_Ioo t₀ T).norm_image_sub_le_of_norm_deriv_le (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      hs₂ hs₁
    · exact (hsol.hasDerivAt_y hs.1 (WithTop.coe_lt_coe.mpr hs.2)).differentiableAt
    · obtain ⟨_, _, _, hw_ode⟩ := hsol.evolution_at hs.1 (WithTop.coe_lt_coe.mpr hs.2)
      obtain ⟨hy_bd, hf₂_bd⟩ := hbdd s hs.1.le hs.2
      rw [hw_ode, Real.norm_eq_abs]
      calc |c ^ 2 * y s + f₂ s (x s) (y s)|
          ≤ |c ^ 2 * y s| + |f₂ s (x s) (y s)| := abs_add_le _ _
        _ = c ^ 2 * |y s| + |f₂ s (x s) (y s)| := by rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
        _ ≤ c ^ 2 * R + M := add_le_add (mul_le_mul_of_nonneg_left hy_bd (sq_nonneg c)) hf₂_bd
  have hne : Filter.NeBot (𝓝[<] T) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨hne.map y, fun ε hε ↦ ?_⟩)
  let δ : ℝ := ε / (K + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  let a₀ : ℝ := max t₀ (T - δ)
  have ha₀_lt : a₀ < T := max_lt hT (sub_lt_self T hδ_pos)
  refine ⟨y '' Set.Ioo a₀ T, ?_, ?_⟩
  · rw [Filter.mem_map]
    have hIoo : Set.Ioo a₀ T ∈ 𝓝[<] T :=
      mem_nhdsWithin.mpr ⟨Set.Ioi a₀, isOpen_Ioi, ha₀_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    exact Filter.mem_of_superset hIoo (Set.subset_preimage_image y _)
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hdist_s : |s₁ - s₂| < δ := abs_lt.mpr
      ⟨by linarith [lt_of_le_of_lt (le_max_right t₀ (T - δ)) hs₁.1, hs₂.2],
       by linarith [lt_of_le_of_lt (le_max_right t₀ (T - δ)) hs₂.1, hs₁.2]⟩
    rw [dist_eq_norm]
    calc ‖y s₁ - y s₂‖
        ≤ K * ‖s₁ - s₂‖ :=
          hlip s₁ ⟨lt_of_le_of_lt (le_max_left _ _) hs₁.1, hs₁.2⟩
            s₂ ⟨lt_of_le_of_lt (le_max_left _ _) hs₂.1, hs₂.2⟩
      _ = K * |s₁ - s₂| := by rw [Real.norm_eq_abs]
      _ ≤ K * δ := mul_le_mul_of_nonneg_left hdist_s.le hK_nn
      _ < (K + 1) * δ := by nlinarith
      _ = ε := mul_div_cancel₀ ε (by linarith)

end APrioriAndLimits

/-! ### 4. Continuity and Local Hölder Propagation of Coupled Forcing -/

section ForcingPropagation

/-- **Continuity propagation for coupled forcing**: if `(f₁, f₂)` is locally Hölder-in-time and
locally Lipschitz-in-state on `I`, `S ⊆ I`, and `(x, y)` is continuous on `S`, then both composed
forcing maps `t ↦ f₁ t (x t) (y t)` and `t ↦ f₂ t (x t) (y t)` are continuous on `S`. -/
theorem continuousOn_forcing_of_isLocHolderLocLipCoupledOn
    {l : ℝ} {I S : Set ℝ}
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l I f₁ f₂)
    (hSI : S ⊆ I)
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hx : ContinuousOn x S) (hy : ContinuousOn y S) :
    ContinuousOn (fun t ↦ f₁ t (x t) (y t)) S ∧
      ContinuousOn (fun t ↦ f₂ t (x t) (y t)) S := by
  have hpoint : ∀ tStar ∈ S,
      ContinuousWithinAt (fun t ↦ f₁ t (x t) (y t)) S tStar ∧
        ContinuousWithinAt (fun t ↦ f₂ t (x t) (y t)) S tStar := by
    intro tStar htStar
    obtain ⟨ρ, hρ, L, _, ν, hν, hbd⟩ :=
      (isLocHolderLocLipCoupledOn_iff ..).mp hf_reg tStar (hSI htStar) (x tStar) (y tStar)
    have ht_ev : ∀ᶠ t in 𝓝[S] tStar, |t - tStar| < ρ :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (Metric.ball_mem_nhds tStar hρ)) fun _ ht ↦ by
        simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hx_ev : ∀ᶠ t in 𝓝[S] tStar, ‖x t - x tStar‖ < ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (hx tStar htStar).eventually (Metric.ball_mem_nhds (x tStar) hρ)
    have hy_ev : ∀ᶠ t in 𝓝[S] tStar, |y t - y tStar| < ρ := by
      simpa [Metric.mem_ball, Real.dist_eq] using
        (hy tStar htStar).eventually (Metric.ball_mem_nhds (y tStar) hρ)
    have hdom_ev : ∀ᶠ t in 𝓝[S] tStar,
        ‖f₁ t (x t) (y t) - f₁ tStar (x tStar) (y tStar)‖ +
          |f₂ t (x t) (y t) - f₂ tStar (x tStar) (y tStar)| ≤
          L * (|t - tStar| ^ ν + ‖x t - x tStar‖ + |y t - y tStar|) := by
      filter_upwards [self_mem_nhdsWithin, ht_ev, hx_ev, hy_ev] with t htS ht_d hx_d hy_d
      exact hbd t (hSI htS) tStar (hSI htStar) (x t) (x tStar) (y t) (y tStar)
        ht_d hx_d hy_d (by simpa using hρ) (by simpa using hρ) (by simpa using hρ)
    have ht_zero : Tendsto (fun t ↦ |t - tStar| ^ ν) (𝓝[S] tStar) (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ |t - tStar|) (𝓝[S] tStar) (𝓝 0) := by
        simpa using ((continuous_id.sub (continuous_const (y := tStar))).abs.tendsto
          tStar).mono_left (nhdsWithin_le_nhds (s := S))
      simpa [Function.comp_def, Real.zero_rpow hν.1.ne'] using
        ((Real.continuous_rpow_const hν.1.le).tendsto 0).comp h1
    have hx_zero : Tendsto (fun t ↦ ‖x t - x tStar‖) (𝓝[S] tStar) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hx tStar htStar)
    have hy_zero : Tendsto (fun t ↦ |y t - y tStar|) (𝓝[S] tStar) (𝓝 0) := by
      simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp (hy tStar htStar)
    have hrhs_zero : Tendsto (fun t ↦ L * (|t - tStar| ^ ν + ‖x t - x tStar‖ + |y t - y tStar|))
        (𝓝[S] tStar) (𝓝 0) := by
      simpa using ((ht_zero.add hx_zero).add hy_zero).const_mul L
    constructor
    · rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hdom_ev.mono fun _ ht ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans ht) hrhs_zero
    · rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun t ↦ |f₂ t (x t) (y t) - f₂ tStar (x tStar) (y tStar)|)
          (𝓝[S] tStar) (𝓝 0) :=
        squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hdom_ev.mono fun _ ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans ht) hrhs_zero
      simpa only [Real.norm_eq_abs] using hlim
  exact ⟨fun t ht ↦ (hpoint t ht).1, fun t ht ↦ (hpoint t ht).2⟩

/-- **Local Hölder propagation for parabolic forcing**: if `(f₁, f₂)` is locally Hölder-in-time
and locally Lipschitz-in-state on `[t₀, ∞)`, `(x, y)` is continuous on `[t₀, T)` and locally
`1/2`-Hölder on compact subintervals of `(t₀, T)`, then around every interior time
`tStar ∈ (t₀, T)` there is a compact neighborhood `[t₁, t₂] ⊆ (t₀, T)` on which
`s ↦ f₁ s (x s) (y s)` is Hölder continuous of some exponent `γ ∈ (0, 1]`. -/
theorem exists_holderOn_forcing_of_holder_state
    {l t₀ tStar T : ℝ}
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    (ht₀ : t₀ < tStar) (htT : tStar < T)
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ico t₀ T)) (hy : ContinuousOn y (Set.Ico t₀ T))
    (hholder : ∀ a b : ℝ, t₀ < a → a < b → b < T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b,
        ‖x s₁ - x s₂‖ + |y s₁ - y s₂| ≤ C * Real.sqrt |s₁ - s₂|) :
    ∃ t₁ t₂ : ℝ, t₀ < t₁ ∧ t₁ < tStar ∧ tStar < t₂ ∧ t₂ < T ∧
      ∃ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
        ∀ s₁ ∈ Set.Icc t₁ t₂, ∀ s₂ ∈ Set.Icc t₁ t₂,
          ‖f₁ s₁ (x s₁) (y s₁) - f₁ s₂ (x s₂) (y s₂)‖ ≤ K * |s₁ - s₂| ^ γ := by
  obtain ⟨ρ, hρ, L, hL, ν, hν, hbd⟩ :=
    (isLocHolderLocLipCoupledOn_iff ..).mp hf_reg tStar ht₀.le (x tStar) (y tStar)
  have hIco_nhds : Set.Ico t₀ T ∈ 𝓝 tStar := Ico_mem_nhds_iff.mpr ⟨ht₀, htT⟩
  have hx_ev : ∀ᶠ s in 𝓝 tStar, ‖x s - x tStar‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      (hx.continuousAt hIco_nhds).eventually (Metric.ball_mem_nhds (x tStar) hρ)
  have hy_ev : ∀ᶠ s in 𝓝 tStar, |y s - y tStar| < ρ := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      (hy.continuousAt hIco_nhds).eventually (Metric.ball_mem_nhds (y tStar) hρ)
  obtain ⟨r, hr_pos, hr_bd⟩ := Metric.eventually_nhds_iff.mp (hx_ev.and hy_ev)
  let M₀ : ℝ := min (min (min r ρ) (1 / 2)) (min (tStar - t₀) (T - tStar))
  let δ : ℝ := M₀ / 2
  have hδ_eq : δ = M₀ / 2 := rfl
  have hδ_pos : 0 < δ := half_pos (lt_min (lt_min (lt_min hr_pos hρ) (by norm_num))
    (lt_min (sub_pos.mpr ht₀) (sub_pos.mpr htT)))
  have hM₀_r : M₀ ≤ r := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hM₀_ρ : M₀ ≤ ρ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hM₀_half : M₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hM₀_l : M₀ ≤ tStar - t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hM₀_r2 : M₀ ≤ T - tStar := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    hholder (tStar - δ) (tStar + δ) (by linarith) (by linarith) (by linarith)
  let γ : ℝ := min ν (1 / 2)
  have hγ_pos : 0 < γ := lt_min hν.1 (by norm_num)
  refine ⟨tStar - δ, tStar + δ, by linarith, by linarith, by linarith, by linarith,
    γ, ⟨hγ_pos, (min_le_left _ _).trans hν.2⟩, L * (1 + C), mul_nonneg hL (by linarith), ?_⟩
  intro s₁ hs₁ s₂ hs₂
  have hmem_ball : ∀ s ∈ Set.Icc (tStar - δ) (tStar + δ),
      s ∈ Set.Ici t₀ ∧ |s - tStar| < ρ ∧ ‖x s - x tStar‖ < ρ ∧ |y s - y tStar| < ρ := by
    intro s hs
    have hs_dist : |s - tStar| ≤ δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_r : dist s tStar < r := by rw [Real.dist_eq]; linarith
    obtain ⟨hxs, hys⟩ := hr_bd hs_r
    exact ⟨Set.mem_Ici.mpr (by linarith [hs.1]), by linarith, hxs, hys⟩
  obtain ⟨hs₁_I, hs₁_t, hs₁_x, hs₁_y⟩ := hmem_ball s₁ hs₁
  obtain ⟨hs₂_I, hs₂_t, hs₂_x, hs₂_y⟩ := hmem_ball s₂ hs₂
  have hlip := hbd s₁ hs₁_I s₂ hs₂_I (x s₁) (x s₂) (y s₁) (y s₂)
    hs₁_t hs₁_x hs₁_y hs₂_t hs₂_x hs₂_y
  have hd_le_one : |s₁ - s₂| ≤ 1 := by
    have : |s₁ - s₂| ≤ 2 * δ := abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
    linarith
  have hrpow_mono : ∀ α : ℝ, γ ≤ α → |s₁ - s₂| ^ α ≤ |s₁ - s₂| ^ γ := by
    intro α hγα
    rcases eq_or_lt_of_le (abs_nonneg (s₁ - s₂)) with h0 | hpos
    · rw [← h0, Real.zero_rpow (lt_of_lt_of_le hγ_pos hγα).ne', Real.zero_rpow hγ_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hd_le_one hγα
  have hst := hC_bd s₁ hs₁ s₂ hs₂
  calc ‖f₁ s₁ (x s₁) (y s₁) - f₁ s₂ (x s₂) (y s₂)‖
      ≤ ‖f₁ s₁ (x s₁) (y s₁) - f₁ s₂ (x s₂) (y s₂)‖ +
          |f₂ s₁ (x s₁) (y s₁) - f₂ s₂ (x s₂) (y s₂)| :=
        le_add_of_nonneg_right (abs_nonneg _)
    _ ≤ L * (|s₁ - s₂| ^ ν + ‖x s₁ - x s₂‖ + |y s₁ - y s₂|) := hlip
    _ ≤ L * (|s₁ - s₂| ^ ν + C * Real.sqrt |s₁ - s₂|) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ L * (|s₁ - s₂| ^ γ + C * |s₁ - s₂| ^ γ) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hrpow_mono ν (min_le_left _ _)) ?_) hL
        exact mul_le_mul_of_nonneg_left
          ((Real.sqrt_eq_rpow _).trans_le (hrpow_mono (1 / 2) (min_le_right _ _))) hC_nn
    _ = L * (1 + C) * |s₁ - s₂| ^ γ := by ring

end ForcingPropagation

end PaperLib.SemilinearParabolicODE

end
