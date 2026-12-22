module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Dynamics.Flow.PoincareSection
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.ODE.Gronwall

/-!
# Lyapunov Comparison Principles, Riccati Quotients, LaSalle Invariance, and Switched Flows

Continuous-time and hybrid Lyapunov comparison tools on real inner product and Banach spaces,
reusing `NormedSpace.normTangentPos`, `TauCeti.flowOfLipschitz`, and
`PaperLib.Dynamics.Flow.PoincareSection`.

## Main declarations

* `ODE.hasDerivWithinAt_norm_sq`, `ODE.hasDerivWithinAt_norm`: norm right-derivative bridge.
* `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`, `ODE.quadraticLyapunov_exp_decay`,
  `ODE.piecewise_le_mul_exp_of_hasDerivWithinAt`: right-derivative and piecewise Lyapunov decay.
* `ODE.riccatiComparisonPsi`, `ODE.riccatiThresholdTau`, `ODE.norm_le_riccatiComparisonPsi_mul`:
  Riccati scalar and vector norm comparison principles.
* `ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt`, `ODE.tendsto_of_lasalle`:
  Barbalat's lemma and LaSalle invariance principle.
* `ODE.inter_event_time_ge`, `ODE.not_exists_strictMono_events_of_finite_agent_gap`,
  `ODE.gluedSwitchTrajectory`: affine-growth Zeno exclusion and glued switched flows.
* `ODE.dampedOscillator_tendsto_zero`, `ODE.not_exp_decay_without_neg_rate`: active and sharpness
  witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace ODE

/-! ### 1. Norm Right-Derivative Bridge -/

section NormBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, `NormedSpace.normTangentPos x y` equals `⟪x, y⟫ / ‖x‖`
whenever `x ≠ 0`. -/
theorem normTangentPos_eq_inner_div_norm {x : E} (hx : x ≠ 0) (y : E) :
    NormedSpace.normTangentPos x y = ⟪x, y⟫ / ‖x‖ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hnorm : HasFDerivAt norm (‖x‖⁻¹ • innerSL ℝ x) (x + (0 : ℝ) • y) := by
    simpa using TauCeti.hasFDerivAt_norm_of_ne hx
  have hcomp : HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) ((‖x‖⁻¹ • innerSL ℝ x) y) 0 :=
    hnorm.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t) (𝓝[>] 0)
      (𝓝 ((‖x‖⁻¹ • innerSL ℝ x) y)) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (ht : 0 < _) ↦ ne_of_gt ht
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
    refine h0.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have heq := tendsto_nhds_unique (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero x y) hslope
  simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using heq

/-- Right-hand derivative of the squared norm `‖f u‖ ^ 2`. -/
theorem hasDerivWithinAt_norm_sq {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t) t) :
    HasDerivWithinAt (fun u ↦ ‖f u‖ ^ 2) (2 * ⟪f t, f'⟫) (Ici t) t := by
  have hsq : HasDerivWithinAt (fun u ↦ ‖f u‖ ^ 2) (⟪f t, f'⟫ + ⟪f', f t⟫) (Ici t) t := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hf hf
  exact hsq.congr_deriv (by rw [real_inner_comm f' (f t), two_mul])

/-- Unconditional right-hand derivative of `u ↦ ‖f u‖` via `NormedSpace.normTangentPos`, valid
both at `f t ≠ 0` and at `f t = 0`. -/
theorem hasDerivWithinAt_norm {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t) t) :
    HasDerivWithinAt (fun u ↦ ‖f u‖) (NormedSpace.normTangentPos (f t) f') (Ici t) t := by
  by_cases hft : f t = 0
  · rw [hft, NormedSpace.normTangentPos_zero_left]
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf ⊢
    intro c hc
    filter_upwards [hf hc, self_mem_nhdsWithin] with u hu htu
    have hsm : (u - t) • ‖f'‖ = ‖(u - t) • f'‖ := by
      rw [smul_eq_mul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr htu)]
    have hbound : ‖‖f u‖ - ‖f t‖ - (u - t) • ‖f'‖‖ ≤ ‖f u - f t - (u - t) • f'‖ := by
      rw [hft, norm_zero, sub_zero, hsm, Real.norm_eq_abs]
      simpa only [hft, sub_zero] using abs_norm_sub_norm_le (f u) ((u - t) • f')
    exact hbound.trans hu
  · rw [normTangentPos_eq_inner_div_norm hft f']
    exact ((TauCeti.hasFDerivAt_norm_of_ne hft).comp_hasDerivWithinAt t hf).congr_deriv <| by
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]

end NormBridge

/-! ### 2. Right-Derivative Lyapunov Comparison Principles -/

section RightDerivComparison

private lemma exists_first_nonneg_of_continuousOn {g : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hg : ContinuousOn g (Icc a u)) (hga : g a < 0) (hgu : 0 ≤ g u) :
    ∃ tstar ∈ Ioc a u, g tstar = 0 ∧ ∀ s ∈ Ico a tstar, g s < 0 := by
  let S : Set ℝ := {s ∈ Icc a u | 0 ≤ g s}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨u, ⟨hau, le_rfl⟩, hgu⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Ico a tstar, g s < 0 := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : g tstar ≤ 0 := by
    have hcont : ContinuousWithinAt g (Ico a tstar) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Ico a tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩

private lemma exists_last_nonpos_of_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ tstar ∈ Ico a b, g tstar = 0 ∧ ∀ s ∈ Icc tstar b, 0 ≤ g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar b, 0 ≤ g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hge : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hpos s hs)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hge) fun hgt ↦ hpos s ⟨hgt, hs.2⟩

/-- Right-derivative exponential comparison on `[a, b]`: extending
`TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul` to right-hand derivatives and arbitrary `lam`. -/
theorem le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc {V V' : ℝ → ℝ} {a b lam : ℝ}
    (hV : ContinuousOn V (Icc a b))
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, V' s ≤ -lam * V s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    V t ≤ V a * Real.exp (-(lam * (t - a))) := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := V) (f' := V') (δ := V a) (K := -lam)
    (ε := 0) (a := a) (b := b) hV (fun s hs _ hr ↦ (hVd s hs).liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ by linarith [hle s hs]) t ht
  simpa only [gronwallBound_ε0, neg_mul] using h

/-- Affine right-derivative comparison on `[a, T)`: if `V' s ≤ -μ * V s + c` with `0 < μ`, then
`V t ≤ V a * exp (-μ * (t - a)) + (c / μ) * (1 - exp (-μ * (t - a)))`. -/
theorem le_affine_exp_of_hasDerivWithinAt_le_Ico {V V' : ℝ → ℝ} {a T μ c : ℝ}
    (hμ : 0 < μ) (hV : ContinuousOn V (Ico a T))
    (hVd : ∀ s ∈ Ico a T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a T, V' s ≤ -μ * V s + c) {t : ℝ} (ht : t ∈ Ico a T) :
    V t ≤ V a * Real.exp (-μ * (t - a)) + (c / μ) * (1 - Real.exp (-μ * (t - a))) := by
  have hsub : Icc a t ⊆ Ico a T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hW : ContinuousOn (fun s ↦ V s - c / μ) (Icc a t) := (hV.mono hsub).sub continuousOn_const
  have hWd : ∀ s ∈ Ico a t, HasDerivWithinAt (fun s ↦ V s - c / μ) (V' s) (Ici s) s :=
    fun s hs ↦ (hVd s (hsub (Ico_subset_Icc_self hs))).sub_const (c / μ)
  have hWle : ∀ s ∈ Ico a t, V' s ≤ -μ * (V s - c / μ) := fun s hs ↦ by
    have hc : -μ * (V s - c / μ) = -μ * V s + c := by field_simp [hμ.ne']; ring
    linarith [hle s (hsub (Ico_subset_Icc_self hs))]
  have hbound := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW hWd hWle ⟨ht.1, le_rfl⟩
  rw [← neg_mul] at hbound; linarith

/-- Affine right-derivative comparison on `[a, ∞)`. -/
theorem le_affine_exp_of_hasDerivWithinAt_le {V V' : ℝ → ℝ} {a μ c : ℝ}
    (hμ : 0 < μ) (hV : ContinuousOn V (Ici a))
    (hVd : ∀ s ∈ Ici a, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ici a, V' s ≤ -μ * V s + c) {t : ℝ} (ht : a ≤ t) :
    V t ≤ V a * Real.exp (-μ * (t - a)) + (c / μ) * (1 - Real.exp (-μ * (t - a))) :=
  le_affine_exp_of_hasDerivWithinAt_le_Ico hμ (hV.mono Ico_subset_Ici_self)
    (fun s hs ↦ hVd s hs.1) (fun s hs ↦ hle s hs.1) ⟨ht, lt_add_one t⟩

/-- Global `[0, ∞)` affine right-derivative comparison. -/
theorem le_affine_exp_of_hasDerivWithinAt_le_nonneg {V V' : ℝ → ℝ} {μ c : ℝ}
    (hμ : 0 < μ) (hV : ContinuousOn V (Ici 0))
    (hVd : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ici 0, V' s ≤ -μ * V s + c) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t)) := by
  simpa using le_affine_exp_of_hasDerivWithinAt_le hμ hV hVd hle ht

/-- Finite `[0, T)` affine right-derivative comparison. -/
theorem le_affine_exp_of_hasDerivWithinAt_le_Ico_zero {V V' : ℝ → ℝ} {T μ c : ℝ}
    (hμ : 0 < μ) (hV : ContinuousOn V (Ico 0 T))
    (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico 0 T, V' s ≤ -μ * V s + c) {t : ℝ} (ht : t ∈ Ico 0 T) :
    V t ≤ V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t)) := by
  simpa using le_affine_exp_of_hasDerivWithinAt_le_Ico hμ hV hVd hle ht

/-- **Quadratic Lyapunov exponential decay**: from
`c₁ ‖p s‖^2 ≤ V s ≤ c₂ ‖p s‖^2` (`0 < c₁`, `0 < c₂`) and `V' s ≤ -c₃ ‖p s‖^2` (`0 ≤ c₃`) on
`[a, ∞)`, deduce exponential decay of both `V` and `‖p‖`. -/
theorem quadraticLyapunov_exp_decay {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ → E} {V V' : ℝ → ℝ} {a c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hV : ContinuousOn V (Ici a))
    (hVd : ∀ s ∈ Ici a, HasDerivWithinAt V (V' s) (Ici s) s)
    (hlow : ∀ s ∈ Ici a, c₁ * ‖p s‖ ^ 2 ≤ V s) (hup : ∀ s ∈ Ici a, V s ≤ c₂ * ‖p s‖ ^ 2)
    (hdec : ∀ s ∈ Ici a, V' s ≤ -c₃ * ‖p s‖ ^ 2) {t : ℝ} (ht : a ≤ t) :
    V t ≤ V a * Real.exp (-(c₃ / c₂) * (t - a)) ∧
      ‖p t‖ ≤ Real.sqrt (c₂ / c₁) * ‖p a‖ * Real.exp (-(c₃ / (2 * c₂)) * (t - a)) := by
  have hle : ∀ s ∈ Ici a, V' s ≤ -(c₃ / c₂) * V s := fun s hs ↦ by
    have hdiv : V s / c₂ ≤ ‖p s‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup s hs)
    calc V' s ≤ -c₃ * ‖p s‖ ^ 2 := hdec s hs
      _ ≤ -c₃ * (V s / c₂) := mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr hc₃)
      _ = -(c₃ / c₂) * V s := by ring
  have hVt : V t ≤ V a * Real.exp (-(c₃ / c₂) * (t - a)) := by
    simpa only [neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV hVd hle ht
  refine ⟨hVt, le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 : c₁ * ‖p t‖ ^ 2 ≤ c₂ * ‖p a‖ ^ 2 * Real.exp (-(c₃ / c₂) * (t - a)) :=
    (hlow t ht).trans (hVt.trans (by gcongr; exact hup a le_rfl))
  have h2 : ‖p t‖ ^ 2 ≤ (c₂ / c₁) * ‖p a‖ ^ 2 * Real.exp (-(c₃ / c₂) * (t - a)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  have hsq_exp : (Real.exp (-(c₃ / (2 * c₂)) * (t - a))) ^ 2 =
      Real.exp (-(c₃ / c₂) * (t - a)) := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp [hc₂.ne']; ring
  calc ‖p t‖ ^ 2 ≤ (c₂ / c₁) * ‖p a‖ ^ 2 * Real.exp (-(c₃ / c₂) * (t - a)) := h2
    _ = (Real.sqrt (c₂ / c₁) * ‖p a‖ * Real.exp (-(c₃ / (2 * c₂)) * (t - a))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le, hsq_exp]

/-- **Barrier forward invariance**: if `V` is continuous on `[a, ∞)`, `V a < B`, and
`V s ≤ B → V' s ≤ 0` for all `s ≥ a`, then `V s < B` on `[a, ∞)` and `V` is antitone on `[a, ∞)`. -/
theorem antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier {V V' : ℝ → ℝ} {a B : ℝ}
    (hV : ContinuousOn V (Ici a)) (hVd : ∀ s ∈ Ici a, HasDerivWithinAt V (V' s) (Ici s) s)
    (hVa : V a < B) (hdec : ∀ s ∈ Ici a, V s ≤ B → V' s ≤ 0) :
    (∀ t ≥ a, V t < B) ∧ AntitoneOn V (Ici a) := by
  have hlt : ∀ t ≥ a, V t < B := fun t ht ↦ by
    by_contra hnot
    have hg : ContinuousOn (fun s ↦ V s - B) (Icc a t) :=
      (hV.mono Icc_subset_Ici_self).sub continuousOn_const
    obtain ⟨tstar, htstar, hVstar, hneg⟩ := exists_first_nonneg_of_continuousOn ht
      hg (by linarith) (by linarith [not_lt.mp hnot])
    have hV_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hV.mono (fun _ hs ↦ hs.1)) (fun s hs ↦ hVd s hs.1)
      (fun s hs ↦ by simpa using hdec s hs.1 (by linarith [hneg s hs])) ⟨htstar.1.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_le; linarith
  refine ⟨hlt, fun s hs t _ hst ↦ ?_⟩
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV.mono (fun _ hr ↦ hs.trans hr.1)) (fun r hr ↦ hVd r (hs.trans hr.1))
    (fun r hr ↦ by simpa using hdec r (hs.trans hr.1) (hlt r (hs.trans hr.1)).le) ⟨hst, le_rfl⟩
  simpa using hle

/-- **Barrier exponential decay**: if `0 < μ`, `0 < B`, `V a ≤ B`, and `V s ≤ B → V' s ≤ -μ * V s`
on `[a, ∞)`, then `V t ≤ B` and `V t ≤ V a * exp (-μ * (t - a))` for all `t ≥ a`. -/
theorem le_of_hasDerivWithinAt_le_neg_below_barrier {V V' : ℝ → ℝ} {a B μ : ℝ}
    (hμ : 0 < μ) (hB : 0 < B) (hV : ContinuousOn V (Ici a))
    (hVd : ∀ s ∈ Ici a, HasDerivWithinAt V (V' s) (Ici s) s)
    (hVa : V a ≤ B) (hdec : ∀ s ∈ Ici a, V s ≤ B → V' s ≤ -μ * V s)
    {t : ℝ} (ht : a ≤ t) :
    V t ≤ B ∧ V t ≤ V a * Real.exp (-μ * (t - a)) := by
  have hlt_case : ∀ {a₀ : ℝ}, a ≤ a₀ → V a₀ < B → ∀ u ≥ a₀, V u < B := fun {a₀} ha₀ hVa₀ u hu ↦ by
    by_contra hnot
    have hsub₀ : Icc a₀ u ⊆ Ici a := fun _ hr ↦ ha₀.trans hr.1
    have hg : ContinuousOn (fun s ↦ V s - B) (Icc a₀ u) := (hV.mono hsub₀).sub continuousOn_const
    obtain ⟨tstar, htstar, hVstar, hneg⟩ := exists_first_nonneg_of_continuousOn hu
      hg (by linarith) (by linarith [not_lt.mp hnot])
    have hVstar_eq : V tstar = B := by linarith
    have hcont : ContinuousWithinAt V (Ici a₀) tstar :=
      (hV tstar (ha₀.trans htstar.1.le)).mono (fun _ hs ↦ ha₀.trans hs)
    obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousWithinAt_iff.mp hcont (B / 2) (half_pos hB)
    let c := max a₀ (tstar - δ / 2)
    have hct : c < tstar := max_lt htstar.1 (by linarith)
    have hca₀ : a₀ ≤ c := le_max_left _ _
    have hV_nonneg : ∀ s ∈ Ico c tstar, 0 ≤ V s := fun s hs ↦ by
      have hdist : dist s tstar < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le)]
        linarith [hs.1, le_max_right a₀ (tstar - δ / 2)]
      have hVs := hVδ (hca₀.trans hs.1) hdist
      rw [Real.dist_eq, hVstar_eq] at hVs; linarith [(abs_lt.mp hVs).1]
    have hV_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hV.mono (fun _ hs ↦ ha₀.trans (hca₀.trans hs.1)))
      (fun s hs ↦ hVd s (ha₀.trans (hca₀.trans hs.1)))
      (fun s hs ↦ by
        have hs' : s ∈ Ico a₀ tstar := ⟨hca₀.trans hs.1, hs.2⟩
        simpa using (hdec s (ha₀.trans hs'.1) (by linarith [hneg s hs'])).trans
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (hV_nonneg s hs)))
      ⟨hct.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_le
    linarith [hneg c ⟨hca₀, hct⟩, hVstar_eq]
  have hall_le : ∀ u ≥ a, V u ≤ B := fun u hu ↦ by
    rcases hVa.lt_or_eq with hVa_lt | hVa_eq
    · exact (hlt_case le_rfl hVa_lt u hu).le
    · rcases hu.eq_or_lt with rfl | hau
      · exact hVa
      · have hslope : Tendsto (slope V a) (𝓝[>] a) (𝓝 (V' a)) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp (hVd a le_rfl)).mono_left
            (nhdsWithin_mono a (fun _ (hs : a < _) ↦ ⟨hs.le, hs.ne'⟩))
        have hV'a : V' a < 0 := by linarith [hVa_eq ▸ hdec a le_rfl hVa, mul_pos hμ hB]
        obtain ⟨a', ha'neg, ha't⟩ :=
          ((hslope.eventually (Iio_mem_nhds hV'a)).and (Ioo_mem_nhdsGT hau)).exists
        have hs0 : (V a' - V a) / (a' - a) < 0 := by simpa [slope_def_field] using ha'neg
        have hVa' : V a' < B := by
          linarith [(div_neg_iff.mp hs0).elim (fun h ↦ by linarith [ha't.1, h.2]) (·.1)]
        exact (hlt_case ha't.1.le hVa' u ha't.2.le).le
  refine ⟨hall_le t ht, by
    simpa only [neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV hVd
      (fun s hs ↦ hdec s hs (hall_le s hs)) ht⟩

/-- **Finite-prefix piecewise exponential decay**: across a monotone schedule `t : ℕ → ℝ`
(`t 0 = t₀`), if `V` is continuous on `[t₀, t K]` and `V' s ≤ -μ * V s` on each `[t k, t (k + 1))`
(`k < K`), then `V s ≤ V t₀ * exp (-μ * (s - t₀))` on `[t₀, t K]`. -/
theorem piecewise_le_mul_exp_of_hasDerivWithinAt_fin {V V' : ℝ → ℝ} {t : ℕ → ℝ} {t₀ μ : ℝ}
    {K : ℕ} (ht_mono : Monotone t) (ht₀ : t 0 = t₀) (hV : ContinuousOn V (Icc t₀ (t K)))
    (hVd : ∀ k < K, ∀ s ∈ Ico (t k) (t (k + 1)), HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ k < K, ∀ s ∈ Ico (t k) (t (k + 1)), V' s ≤ -μ * V s) :
    ∀ s ∈ Icc t₀ (t K), V s ≤ V t₀ * Real.exp (-(μ * (s - t₀))) := by
  induction K with
  | zero => intro s hs; rw [ht₀] at hs; simp [le_antisymm hs.2 hs.1]
  | succ k ih =>
      have hk_sub : Icc t₀ (t k) ⊆ Icc t₀ (t (k + 1)) :=
        Icc_subset_Icc_right (ht_mono (Nat.le_succ k))
      have ihk := ih (hV.mono hk_sub) (fun j hj ↦ hVd j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hle j (Nat.lt_succ_of_lt hj))
      have hVk := ihk (t k) ⟨ht₀ ▸ ht_mono (Nat.zero_le k), le_rfl⟩
      intro s hs
      rcases le_total s (t k) with hsk | hks
      · exact ihk s ⟨hs.1, hsk⟩
      · have hseg_sub : Icc (t k) (t (k + 1)) ⊆ Icc t₀ (t (k + 1)) :=
          Icc_subset_Icc_left (ht₀ ▸ ht_mono (Nat.zero_le k))
        have hVs := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (hV.mono hseg_sub)
          (hVd k (Nat.lt_succ_self k)) (hle k (Nat.lt_succ_self k)) ⟨hks, hs.2⟩
        calc V s ≤ V (t k) * Real.exp (-(μ * (s - t k))) := hVs
          _ ≤ (V t₀ * Real.exp (-(μ * (t k - t₀)))) * Real.exp (-(μ * (s - t k))) := by gcongr
          _ = V t₀ * Real.exp (-(μ * (s - t₀))) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Global piecewise exponential decay**: across an unbounded monotone schedule `t : ℕ → ℝ`
(`t 0 = t₀`), `V' s ≤ -μ * V s` on each `[t k, t (k + 1))` implies
`V s ≤ V t₀ * exp (-μ * (s - t₀))` for all `s ≥ t₀`. -/
theorem piecewise_le_mul_exp_of_hasDerivWithinAt {V V' : ℝ → ℝ} {t : ℕ → ℝ} {t₀ μ : ℝ}
    (ht_mono : Monotone t) (ht_top : Tendsto t atTop atTop) (ht₀ : t 0 = t₀)
    (hV : ContinuousOn V (Ici t₀))
    (hVd : ∀ k, ∀ s ∈ Ico (t k) (t (k + 1)), HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ k, ∀ s ∈ Ico (t k) (t (k + 1)), V' s ≤ -μ * V s) {s : ℝ} (hs : t₀ ≤ s) :
    V s ≤ V t₀ * Real.exp (-(μ * (s - t₀))) := by
  obtain ⟨K, hK⟩ := (ht_top.eventually_ge_atTop s).exists
  exact piecewise_le_mul_exp_of_hasDerivWithinAt_fin ht_mono ht₀
    (hV.mono Icc_subset_Ici_self) (fun k _ ↦ hVd k) (fun k _ ↦ hle k) s ⟨hs, hK⟩

end RightDerivComparison

/-! ### 3. Riccati Comparison -/

section RiccatiComparison

/-- Riccati comparison function
`ψ(a, b, t) = ((a + b) * (exp (a * t) - 1)) / (a + b - b * exp (a * t))`. -/
noncomputable def riccatiComparisonPsi (a b t : ℝ) : ℝ :=
  ((a + b) * (Real.exp (a * t) - 1)) / (a + b - b * Real.exp (a * t))

/-- Riccati threshold dwell time `τ(a, b, ζ) = a⁻¹ * log (1 + (a * ζ) / (a + b * (1 + ζ)))`. -/
noncomputable def riccatiThresholdTau (a b ζ : ℝ) : ℝ :=
  a⁻¹ * Real.log (1 + (a * ζ) / (a + b * (1 + ζ)))

/-- Definitional equation for `ODE.riccatiComparisonPsi`. -/
lemma riccatiComparisonPsi_def (a b t : ℝ) : riccatiComparisonPsi a b t =
    ((a + b) * (Real.exp (a * t) - 1)) / (a + b - b * Real.exp (a * t)) := rfl

/-- Definitional equation for `ODE.riccatiThresholdTau`. -/
lemma riccatiThresholdTau_def (a b ζ : ℝ) :
    riccatiThresholdTau a b ζ = a⁻¹ * Real.log (1 + (a * ζ) / (a + b * (1 + ζ))) := rfl

/-- `ODE.riccatiComparisonPsi` vanishes at `t = 0`. -/
@[simp, grind =]
theorem riccatiComparisonPsi_zero (a b : ℝ) : riccatiComparisonPsi a b 0 = 0 := by
  simp [riccatiComparisonPsi_def]

/-- `ODE.riccatiThresholdTau` vanishes at `ζ = 0`. -/
@[simp, grind =]
theorem riccatiThresholdTau_zero (a b : ℝ) : riccatiThresholdTau a b 0 = 0 := by
  simp [riccatiThresholdTau_def]

/-- Positivity of `ODE.riccatiThresholdTau a b ζ` for `0 < a`, `0 ≤ b`, and `0 < ζ`. -/
theorem riccatiThresholdTau_pos {a b ζ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 < ζ) :
    0 < riccatiThresholdTau a b ζ := by
  have hden : 0 < a + b * (1 + ζ) := by positivity
  exact mul_pos (inv_pos.mpr ha) (Real.log_pos (lt_add_of_pos_right _ (by positivity)))

/-- Exponential identity `exp (a * τ(a, b, ζ)) = 1 + (a * ζ) / (a + b * (1 + ζ))`. -/
theorem exp_mul_riccatiThresholdTau {a b ζ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) :
    Real.exp (a * riccatiThresholdTau a b ζ) = 1 + (a * ζ) / (a + b * (1 + ζ)) := by
  have hden : 0 < a + b * (1 + ζ) := by positivity
  have hpos : 0 < 1 + (a * ζ) / (a + b * (1 + ζ)) := by positivity
  rw [riccatiThresholdTau_def, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, Real.exp_log hpos]

/-- Positivity of the denominator `a + b - b * exp (a * t)` for `t ≤ riccatiThresholdTau`. -/
theorem riccatiComparisonPsi_denom_pos {a b ζ t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) (ht : t ≤ riccatiThresholdTau a b ζ) :
    0 < a + b - b * Real.exp (a * t) := by
  have hden0 : 0 < a + b * (1 + ζ) := by positivity
  have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht ha.le)
  have htau : a + b - b * Real.exp (a * riccatiThresholdTau a b ζ) =
      a * (a + b) / (a + b * (1 + ζ)) := by
    rw [exp_mul_riccatiThresholdTau ha hb hζ]; field_simp [hden0.ne']; ring
  have hpos_tau : 0 < a + b - b * Real.exp (a * riccatiThresholdTau a b ζ) := by
    rw [htau]; positivity
  nlinarith

/-- `ODE.riccatiComparisonPsi a b` attains `ζ` at `ODE.riccatiThresholdTau a b ζ`. -/
@[simp, grind =]
theorem riccatiComparisonPsi_tau {a b ζ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) :
    riccatiComparisonPsi a b (riccatiThresholdTau a b ζ) = ζ := by
  have hden0 : 0 < a + b * (1 + ζ) := by positivity
  have hab : 0 < a + b := by positivity
  rw [riccatiComparisonPsi_def, exp_mul_riccatiThresholdTau ha hb hζ]
  have hnum : (a + b) * (1 + a * ζ / (a + b * (1 + ζ)) - 1) =
      (a + b) * (a * ζ) / (a + b * (1 + ζ)) := by ring
  have hden : a + b - b * (1 + a * ζ / (a + b * (1 + ζ))) =
      a * (a + b) / (a + b * (1 + ζ)) := by field_simp [hden0.ne']; ring
  rw [hnum, hden]; field_simp [ha.ne', hab.ne', hden0.ne']

/-- Rational form of `1 + ODE.riccatiComparisonPsi a b t` away from the blowup pole. -/
theorem one_add_riccatiComparisonPsi {a b t : ℝ} (hden : a + b - b * Real.exp (a * t) ≠ 0) :
    1 + riccatiComparisonPsi a b t = (a * Real.exp (a * t)) / (a + b - b * Real.exp (a * t)) := by
  rw [riccatiComparisonPsi_def]; field_simp [hden]; ring

/-- Nonnegativity of `ODE.riccatiComparisonPsi a b t` on `[0, riccatiThresholdTau a b ζ]`. -/
theorem riccatiComparisonPsi_nonneg {a b ζ t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) (ht0 : 0 ≤ t) (ht : t ≤ riccatiThresholdTau a b ζ) :
    0 ≤ riccatiComparisonPsi a b t := by
  rw [riccatiComparisonPsi_def]
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
    (riccatiComparisonPsi_denom_pos ha hb hζ ht).le

/-- Strict positivity of `ODE.riccatiComparisonPsi a b t` on `(0, riccatiThresholdTau a b ζ]`. -/
theorem riccatiComparisonPsi_pos {a b ζ t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) (ht0 : 0 < t) (ht : t ≤ riccatiThresholdTau a b ζ) :
    0 < riccatiComparisonPsi a b t := by
  rw [riccatiComparisonPsi_def]
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha ht0))))
    (riccatiComparisonPsi_denom_pos ha hb hζ ht)

/-- `ODE.riccatiComparisonPsi a b` solves `ψ' = a * (1 + ψ) + b * (1 + ψ) ^ 2`. -/
theorem hasDerivAt_riccatiComparisonPsi {a b t : ℝ} (hden : a + b - b * Real.exp (a * t) ≠ 0) :
    HasDerivAt (riccatiComparisonPsi a b)
      (a * (1 + riccatiComparisonPsi a b t) + b * (1 + riccatiComparisonPsi a b t) ^ 2) t := by
  have he : HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
  change HasDerivAt (fun s ↦ ((a + b) * (Real.exp (a * s) - 1)) /
    (a + b - b * Real.exp (a * s))) _ t
  refine (((he.sub_const 1).const_mul (a + b)).div
    ((he.const_mul b).const_sub (a + b)) hden).congr_deriv ?_
  rw [one_add_riccatiComparisonPsi hden]; field_simp [hden]; ring

/-- `ODE.riccatiComparisonPsi a b` is strictly increasing on `[0, riccatiThresholdTau a b ζ]`. -/
theorem riccatiComparisonPsi_strictMonoOn {a b ζ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) :
    StrictMonoOn (riccatiComparisonPsi a b) (Icc 0 (riccatiThresholdTau a b ζ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (riccatiThresholdTau a b ζ))
  · exact fun t ht ↦ (hasDerivAt_riccatiComparisonPsi
      (riccatiComparisonPsi_denom_pos ha hb hζ ht.2).ne').continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hasDerivAt_riccatiComparisonPsi
      (riccatiComparisonPsi_denom_pos ha hb hζ (interior_subset ht).2).ne').hasDerivWithinAt
  · intro t ht
    have hden_pos := riccatiComparisonPsi_denom_pos ha hb hζ (interior_subset ht).2
    rw [one_add_riccatiComparisonPsi hden_pos.ne']
    have h1 : 0 < a * Real.exp (a * t) / (a + b - b * Real.exp (a * t)) :=
      div_pos (mul_pos ha (Real.exp_pos _)) hden_pos
    nlinarith [sq_nonneg (a * Real.exp (a * t) / (a + b - b * Real.exp (a * t)))]

/-- Strict bound `riccatiComparisonPsi a b Δ < ζ` for `0 ≤ Δ < riccatiThresholdTau a b ζ`. -/
theorem riccatiComparisonPsi_lt_of_lt_tau {a b ζ Δ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ < riccatiThresholdTau a b ζ) :
    riccatiComparisonPsi a b Δ < ζ :=
  (riccatiComparisonPsi_strictMonoOn ha hb hζ ⟨hΔ0, hΔ.le⟩ ⟨(hΔ0.trans_lt hΔ).le, le_rfl⟩
    hΔ).trans_eq (riccatiComparisonPsi_tau ha hb hζ)

/-- Scalar Riccati differential comparison via barrier-zero Grönwall reduction: if `q` is
continuous on `[t₀, t₀ + Δ]` with `0 ≤ Δ ≤ τ(a, b, ζ)`, `q t₀ ≤ 0`, and
`q' t ≤ a * (1 + q t) + b * (1 + q t)^2` on `[t₀, t₀ + Δ)`, then `q t ≤ ψ(a, b, t - t₀)`. -/
theorem scalar_le_riccatiComparisonPsi {q q' : ℝ → ℝ} {a b ζ t₀ Δ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ riccatiThresholdTau a b ζ)
    (hq : ContinuousOn q (Icc t₀ (t₀ + Δ)))
    (hqd : ∀ t ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt q (q' t) (Ici t) t) (hq₀ : q t₀ ≤ 0)
    (hq_le : ∀ t ∈ Ico t₀ (t₀ + Δ), q' t ≤ a * (1 + q t) + b * (1 + q t) ^ 2)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + Δ)) :
    q t ≤ riccatiComparisonPsi a b (t - t₀) := by
  have hpsi_d : ∀ s ∈ Icc t₀ (t₀ + Δ), HasDerivAt (fun r ↦ riccatiComparisonPsi a b (r - t₀))
      (a * (1 + riccatiComparisonPsi a b (s - t₀)) +
        b * (1 + riccatiComparisonPsi a b (s - t₀)) ^ 2) s := fun s hs ↦ by
    have hden := (riccatiComparisonPsi_denom_pos ha hb hζ
      (show s - t₀ ≤ riccatiThresholdTau a b ζ by linarith [hs.2, hΔ])).ne'
    simpa [Function.comp_def] using
      (hasDerivAt_riccatiComparisonPsi hden).comp s ((hasDerivAt_id' s).sub_const t₀)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hq).bddAbove
  let K₀ : ℝ := a + b * (2 + max M 0 + riccatiComparisonPsi a b Δ)
  let L : ℝ := K₀ + 1
  have hε : ∀ ε > 0, q t ≤ riccatiComparisonPsi a b (t - t₀) + ε * Real.exp (L * (t - t₀)) := by
    intro ε hε
    let u : ℝ → ℝ := fun s ↦ q s - riccatiComparisonPsi a b (s - t₀) - ε * Real.exp (L * (s - t₀))
    have hu_cont : ContinuousOn u (Icc t₀ (t₀ + Δ)) :=
      (hq.sub (fun s hs ↦ (hpsi_d s hs).continuousAt.continuousWithinAt)).sub
        (Continuous.continuousOn (by fun_prop))
    by_contra hnot
    have hut : 0 < u t := by dsimp [u]; linarith
    have hu_t₀ : u t₀ ≤ 0 := by
      simp only [u, sub_self, riccatiComparisonPsi_zero, mul_zero, Real.exp_zero, mul_one]; linarith
    obtain ⟨t₂, ht₂, hut₂_eq, hu_nonneg⟩ := exists_last_nonpos_of_continuousOn ht.1
      (hu_cont.mono (Icc_subset_Icc_right ht.2)) hu_t₀ hut
    let u' : ℝ → ℝ := fun s ↦ q' s - (a * (1 + riccatiComparisonPsi a b (s - t₀)) +
      b * (1 + riccatiComparisonPsi a b (s - t₀)) ^ 2) - ε * (L * Real.exp (L * (s - t₀)))
    have hu_deriv : ∀ s ∈ Ico t₂ t, HasDerivWithinAt u (u' s) (Ici s) s := fun s hs ↦ by
      have hs_mem : s ∈ Ico t₀ (t₀ + Δ) := ⟨ht₂.1.trans hs.1, hs.2.trans_le ht.2⟩
      have hexp : HasDerivAt (fun r ↦ ε * Real.exp (L * (r - t₀)))
          (ε * (L * Real.exp (L * (s - t₀)))) s :=
        ((((hasDerivAt_id' s).sub_const t₀).const_mul L).exp).const_mul ε |>.congr_deriv
          (by simp [mul_comm])
      exact ((hqd s hs_mem).sub (hpsi_d s (Ico_subset_Icc_self hs_mem)).hasDerivWithinAt).sub
        hexp.hasDerivWithinAt
    have hu_le : ∀ s ∈ Ico t₂ t, u' s ≤ -(-K₀) * u s := fun s hs ↦ by
      have hs_mem : s ∈ Ico t₀ (t₀ + Δ) := ⟨ht₂.1.trans hs.1, hs.2.trans_le ht.2⟩
      have hq_nn : 0 ≤ q s - riccatiComparisonPsi a b (s - t₀) := by
        have := hu_nonneg s (Ico_subset_Icc_self hs)
        dsimp [u] at this; linarith [mul_pos hε (Real.exp_pos (L * (s - t₀)))]
      have hpsi_bd : riccatiComparisonPsi a b (s - t₀) ≤ riccatiComparisonPsi a b Δ :=
        StrictMonoOn.monotoneOn (riccatiComparisonPsi_strictMonoOn ha hb hζ)
          ⟨sub_nonneg.mpr hs_mem.1, by linarith [hs_mem.2, hΔ]⟩ ⟨hΔ0, hΔ⟩ (by linarith [hs_mem.2])
      have hslope_bd : a + b * (2 + q s + riccatiComparisonPsi a b (s - t₀)) ≤ K₀ := by
        have hqs : q s ≤ max M 0 :=
          (hM ⟨s, Ico_subset_Icc_self hs_mem, rfl⟩).trans (le_max_left M 0)
        dsimp [K₀]; nlinarith
      have hmain : q' s - (a * (1 + riccatiComparisonPsi a b (s - t₀)) +
          b * (1 + riccatiComparisonPsi a b (s - t₀)) ^ 2) ≤
          K₀ * (q s - riccatiComparisonPsi a b (s - t₀)) := by
        have h1 : q' s - (a * (1 + riccatiComparisonPsi a b (s - t₀)) +
            b * (1 + riccatiComparisonPsi a b (s - t₀)) ^ 2) ≤
            (a + b * (2 + q s + riccatiComparisonPsi a b (s - t₀))) *
              (q s - riccatiComparisonPsi a b (s - t₀)) := by
          linarith [hq_le s hs_mem, show (a * (1 + q s) + b * (1 + q s) ^ 2) -
              (a * (1 + riccatiComparisonPsi a b (s - t₀)) +
                b * (1 + riccatiComparisonPsi a b (s - t₀)) ^ 2) =
              (a + b * (2 + q s + riccatiComparisonPsi a b (s - t₀))) *
                (q s - riccatiComparisonPsi a b (s - t₀)) by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right hslope_bd hq_nn)
      have hL : K₀ * (ε * Real.exp (L * (s - t₀))) ≤ ε * (L * Real.exp (L * (s - t₀))) := by
        dsimp [L]; nlinarith [mul_pos hε (Real.exp_pos (L * (s - t₀)))]
      rw [neg_neg]; dsimp [u', u]; linarith
    have hfin := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (a := t₂) (b := t) (lam := -K₀)
      (hu_cont.mono (fun _ hr ↦ ⟨ht₂.1.trans hr.1, hr.2.trans ht.2⟩)) hu_deriv hu_le
      ⟨ht₂.2.le, le_rfl⟩
    rw [hut₂_eq, zero_mul] at hfin; linarith
  have htend : Tendsto (fun ε : ℝ ↦ riccatiComparisonPsi a b (t - t₀) +
      ε * Real.exp (L * (t - t₀))) (𝓝[>] 0) (𝓝 (riccatiComparisonPsi a b (t - t₀))) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.add (hid.mul_const (Real.exp (L * (t - t₀))))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ hε ε hε_pos)

/-- **Vector Riccati comparison bound** via $\eta$-regularization (division-by-zero-free):
on `[t₀, t₀ + Δ]` (`0 ≤ Δ ≤ τ(a, b, ζ)`), if `e t₀ = 0`,
`NormedSpace.normTangentPos (e t) (e' t) ≤ ‖p' t‖`, and
`‖p' t‖ ≤ a * ‖p t‖ + b * (‖p t‖ + ‖e t‖)`, then
`‖e t‖ ≤ riccatiComparisonPsi a b (t - t₀) * ‖p t‖ ≤ riccatiComparisonPsi a b Δ * ‖p t‖`. -/
theorem norm_le_riccatiComparisonPsi_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p p' e e' : ℝ → E} {a b ζ t₀ Δ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ riccatiThresholdTau a b ζ)
    (hp : ContinuousOn p (Icc t₀ (t₀ + Δ))) (he : ContinuousOn e (Icc t₀ (t₀ + Δ)))
    (hp' : ∀ t ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt p (p' t) (Ici t) t)
    (he' : ∀ t ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt e (e' t) (Ici t) t)
    (he₀ : e t₀ = 0)
    (he_le : ∀ t ∈ Ico t₀ (t₀ + Δ), NormedSpace.normTangentPos (e t) (e' t) ≤ ‖p' t‖)
    (hp_le : ∀ t ∈ Ico t₀ (t₀ + Δ), ‖p' t‖ ≤ a * ‖p t‖ + b * (‖p t‖ + ‖e t‖))
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + Δ)) :
    ‖e t‖ ≤ riccatiComparisonPsi a b (t - t₀) * ‖p t‖ ∧
      ‖e t‖ ≤ riccatiComparisonPsi a b Δ * ‖p t‖ := by
  have hη : ∀ η > 0, ‖e t‖ ≤ riccatiComparisonPsi a b (t - t₀) * (‖p t‖ + η) := fun η hη_pos ↦ by
    let P : ℝ → ℝ := fun s ↦ Real.sqrt (‖p s‖ ^ 2 + η ^ 2)
    let q : ℝ → ℝ := fun s ↦ ‖e s‖ / P s
    have hP_pos : ∀ s, 0 < P s := fun s ↦ hη_pos.trans_le <|
      (Real.sqrt_sq hη_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
    have hP_norm : ∀ s, ‖p s‖ ≤ P s := fun s ↦ (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have hP_up : P t ≤ ‖p t‖ + η := le_of_sq_le_sq (by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [norm_nonneg (p t)]) (by positivity)
    have hq_cont : ContinuousOn q (Icc t₀ (t₀ + Δ)) :=
      he.norm.div (((hp.norm.pow 2).add continuousOn_const).sqrt) (fun s _ ↦ (hP_pos s).ne')
    let q' : ℝ → ℝ := fun s ↦
      (NormedSpace.normTangentPos (e s) (e' s) * P s - ‖e s‖ * (⟪p s, p' s⟫ / P s)) / (P s) ^ 2
    have hq_deriv : ∀ s ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt q (q' s) (Ici s) s := fun s hs ↦ by
      have hP_d : HasDerivWithinAt P (⟪p s, p' s⟫ / P s) (Ici s) s := by
        refine (((hasDerivWithinAt_norm_sq (hp' s hs)).add_const (η ^ 2)).sqrt
          (by positivity)).congr_deriv ?_
        dsimp [P]; field_simp [(hP_pos s).ne']
      exact (hasDerivWithinAt_norm (he' s hs)).div hP_d (hP_pos s).ne'
    have hq_le : ∀ s ∈ Ico t₀ (t₀ + Δ), q' s ≤ a * (1 + q s) + b * (1 + q s) ^ 2 := fun s hs ↦ by
      have hPs := hP_pos s
      have hinner : |⟪p s, p' s⟫| ≤ P s * ‖p' s‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hP_norm s) (norm_nonneg _))
      have h1 : q' s ≤ (‖p' s‖ / P s) * (1 + q s) := by
        have hnum : NormedSpace.normTangentPos (e s) (e' s) * P s -
            ‖e s‖ * (⟪p s, p' s⟫ / P s) ≤ ‖p' s‖ * P s + ‖e s‖ * ‖p' s‖ := by
          have hs1 := mul_le_mul_of_nonneg_right (he_le s hs) hPs.le
          have hs2 : -(‖e s‖ * (⟪p s, p' s⟫ / P s)) ≤ ‖e s‖ * ‖p' s‖ := by
            calc -(‖e s‖ * (⟪p s, p' s⟫ / P s)) = (‖e s‖ * (-⟪p s, p' s⟫)) / P s := by ring
              _ ≤ (‖e s‖ * (P s * ‖p' s‖)) / P s := div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hinner).1]) (norm_nonneg _))
                  hPs.le
              _ = ‖e s‖ * ‖p' s‖ := by field_simp [hPs.ne']
          linarith
        calc q' s ≤ (‖p' s‖ * P s + ‖e s‖ * ‖p' s‖) / P s ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
          _ = (‖p' s‖ / P s) * (1 + q s) := by dsimp [q]; field_simp [hPs.ne']
      have h2 : ‖p' s‖ / P s ≤ a + b * (1 + q s) := by
        rw [div_le_iff₀ hPs]
        calc ‖p' s‖ ≤ a * ‖p s‖ + b * (‖p s‖ + ‖e s‖) := hp_le s hs
          _ ≤ a * P s + b * (P s + ‖e s‖) := by gcongr <;> exact hP_norm s
          _ = (a + b * (1 + ‖e s‖ / P s)) * P s := by field_simp [hPs.ne']
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
    have hbound := scalar_le_riccatiComparisonPsi ha hb hζ hΔ0 hΔ hq_cont hq_deriv
      (by simp [q, he₀]) hq_le ht
    have hpsi_nn := riccatiComparisonPsi_nonneg ha hb hζ (sub_nonneg.mpr ht.1)
      (by linarith [ht.2, hΔ])
    calc ‖e t‖ = q t * P t := by dsimp [q]; field_simp [(hP_pos t).ne']
      _ ≤ riccatiComparisonPsi a b (t - t₀) * P t := mul_le_mul_of_nonneg_right hbound (hP_pos t).le
      _ ≤ riccatiComparisonPsi a b (t - t₀) * (‖p t‖ + η) := mul_le_mul_of_nonneg_left hP_up hpsi_nn
  have htend : Tendsto (fun η : ℝ ↦ riccatiComparisonPsi a b (t - t₀) * (‖p t‖ + η))
      (𝓝[>] 0) (𝓝 (riccatiComparisonPsi a b (t - t₀) * ‖p t‖)) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hid)
  have hmain : ‖e t‖ ≤ riccatiComparisonPsi a b (t - t₀) * ‖p t‖ :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun η hη_pos ↦ hη η hη_pos)
  refine ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact StrictMonoOn.monotoneOn (riccatiComparisonPsi_strictMonoOn ha hb hζ)
    ⟨sub_nonneg.mpr ht.1, by linarith [ht.2, hΔ]⟩ ⟨hΔ0, hΔ⟩ (by linarith [ht.2])

/-- **Strict Riccati norm comparison before blowup**: whenever `0 ≤ Δ < riccatiThresholdTau a b ζ`
and `p t₀ ≠ 0`, `‖p t‖ > 0` and `‖e t‖ < ζ * ‖p t‖` hold on all of `[t₀, t₀ + Δ]`. -/
theorem norm_lt_mul_of_lt_riccatiThresholdTau {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p p' e e' : ℝ → E} {a b ζ t₀ Δ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hζ : 0 < ζ) (hΔ0 : 0 ≤ Δ) (hΔ : Δ < riccatiThresholdTau a b ζ)
    (hp : ContinuousOn p (Icc t₀ (t₀ + Δ))) (he : ContinuousOn e (Icc t₀ (t₀ + Δ)))
    (hp' : ∀ t ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt p (p' t) (Ici t) t)
    (he' : ∀ t ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt e (e' t) (Ici t) t)
    (he₀ : e t₀ = 0) (hp₀ : p t₀ ≠ 0)
    (he_le : ∀ t ∈ Ico t₀ (t₀ + Δ), NormedSpace.normTangentPos (e t) (e' t) ≤ ‖p' t‖)
    (hp_le : ∀ t ∈ Ico t₀ (t₀ + Δ), ‖p' t‖ ≤ a * ‖p t‖ + b * (‖p t‖ + ‖e t‖))
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + Δ)) :
    0 < ‖p t‖ ∧ ‖e t‖ < ζ * ‖p t‖ := by
  have hpsi_lt := riccatiComparisonPsi_lt_of_lt_tau ha hb hζ.le hΔ0 hΔ
  have hbound : ∀ s ∈ Icc t₀ (t₀ + Δ), ‖e s‖ ≤ riccatiComparisonPsi a b Δ * ‖p s‖ :=
    fun s hs ↦ (norm_le_riccatiComparisonPsi_mul ha hb hζ.le hΔ0 hΔ.le hp he hp' he' he₀ he_le
      hp_le hs).2
  let C : ℝ := a + b * (1 + riccatiComparisonPsi a b Δ)
  have hC : 0 ≤ C := by
    have := riccatiComparisonPsi_nonneg ha hb hζ.le hΔ0 hΔ.le; dsimp [C]; positivity
  have hneg_sq := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -(‖p s‖ ^ 2))
    (V' := fun s ↦ -(2 * ⟪p s, p' s⟫)) (a := t₀) (b := t₀ + Δ) (lam := 2 * C)
    ((hp.norm.pow 2).neg) (fun s hs ↦ (hasDerivWithinAt_norm_sq (hp' s hs)).neg)
    (fun s hs ↦ by
      have hp's : ‖p' s‖ ≤ C * ‖p s‖ := by
        calc ‖p' s‖ ≤ a * ‖p s‖ + b * (‖p s‖ + ‖e s‖) := hp_le s hs
          _ ≤ a * ‖p s‖ + b * (‖p s‖ + riccatiComparisonPsi a b Δ * ‖p s‖) := by
              gcongr; exact hbound s (Ico_subset_Icc_self hs)
          _ = C * ‖p s‖ := by dsimp [C]; ring
      have hsq : |⟪p s, p' s⟫| ≤ C * ‖p s‖ ^ 2 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hp's (norm_nonneg _)).trans_eq (by ring))
      linarith [(abs_le.mp hsq).1]) ht
  have hp_pos : 0 < ‖p t‖ := by
    have h0 : 0 < ‖p t₀‖ ^ 2 * Real.exp (-(2 * C * (t - t₀))) :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hp₀)) (Real.exp_pos _)
    exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp (by linarith)).symm
  refine ⟨hp_pos, (hbound t ht).trans_lt (mul_lt_mul_of_pos_right hpsi_lt hp_pos)⟩

end RiccatiComparison

/-! ### 4. Barbalat's Lemma and LaSalle's Invariance Principle -/

section BarbalatLaSalle

/-- **Barbalat convergence criterion** (right-derivative form): if `g : ℝ → E` is continuous on
`[a, ∞)`, converges at `+∞`, and has a uniformly continuous right derivative `g'` on `[a, ∞)`,
then `g' t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : ℝ → E} {a : ℝ} {L : E}
    (hg_cont : ContinuousOn g (Ici a)) (hg_lim : Tendsto g atTop (𝓝 L))
    (hg_deriv : ∀ t ≥ a, HasDerivWithinAt g (g' t) (Ici t) t)
    (hg'_uc : UniformContinuousOn g' (Ici a)) :
    Tendsto g' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hg'_uc (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_lim (ε * δ / 16) (by positivity)
  refine ⟨max a T, fun t ht ↦ ?_⟩
  have hta : a ≤ t := (le_max_left _ _).trans ht
  by_contra hnot
  have hge : ε ≤ ‖g' t‖ := not_lt.mp (by simpa [dist_zero_right] using hnot)
  let h : ℝ → E := fun s ↦ g s - g t - (s - t) • g' t
  have hsub : Icc t (t + δ / 2) ⊆ Ici a := fun _ hs ↦ hta.trans hs.1
  have hh_cont : ContinuousOn h (Icc t (t + δ / 2)) :=
    ((hg_cont.mono hsub).sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
  have hh_deriv : ∀ s ∈ Ico t (t + δ / 2), HasDerivWithinAt h (g' s - g' t) (Ici s) s :=
    fun s hs ↦ ((hg_deriv s (hta.trans hs.1)).sub_const (g t)).sub
      (by simpa using (((hasDerivAt_id s).sub_const t).smul_const (g' t)).hasDerivWithinAt)
  have hh_bd : ∀ s ∈ Ico t (t + δ / 2), ‖g' s - g' t‖ ≤ 0 * ‖h s‖ + ε / 2 := fun s hs ↦ by
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    simpa [zero_mul, zero_add, dist_eq_norm] using (huc s (hta.trans hs.1) t hta hdist).le
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := 0) (ε := ε / 2)
    hh_cont hh_deriv (by simp [h]) hh_bd (t + δ / 2) ⟨by linarith, le_rfl⟩
  rw [gronwallBound_K0, add_sub_cancel_left] at hgr; dsimp at hgr
  have hgt_diff : ‖g (t + δ / 2) - g t‖ < ε * δ / 8 := by
    calc ‖g (t + δ / 2) - g t‖ = dist (g (t + δ / 2)) (g t) := (dist_eq_norm _ _).symm
      _ ≤ dist (g (t + δ / 2)) L + dist (g t) L := by
          rw [dist_comm (g t) L]; exact dist_triangle _ _ _
      _ < ε * δ / 16 + ε * δ / 16 :=
          add_lt_add (hT (t + δ / 2) (by linarith [(le_max_right a T).trans ht]))
            (hT t ((le_max_right a T).trans ht))
      _ = ε * δ / 8 := by ring
  have hsm : ε * (δ / 2) ≤ ‖(δ / 2) • g' t‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
  have htri : ‖(δ / 2) • g' t‖ ≤ ‖g (t + δ / 2) - g t‖ + ‖h (t + δ / 2)‖ := by
    have heq : (δ / 2) • g' t = (g (t + δ / 2) - g t) - h (t + δ / 2) := by
      dsimp [h]; simp only [add_sub_cancel_left]; abel
    rw [heq]; exact norm_sub_le _ _
  nlinarith

/-- **Barbalat convergence criterion** on `[0, ∞)` (two-sided derivative form). -/
theorem tendsto_zero_of_uniformContinuousOn_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : ℝ → E} {L : E}
    (hg_lim : Tendsto g atTop (𝓝 L)) (hg_deriv : ∀ t ≥ 0, HasDerivAt g (g' t) t)
    (hg'_uc : UniformContinuousOn g' (Ici 0)) :
    Tendsto g' atTop (𝓝 0) :=
  tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) hg_lim
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg'_uc

private lemma eq_zero_of_rightDeriv_le_neg {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {x z_tilde : ℝ → E} {τ : ℕ → ℝ} {M : ℝ} {V V' : ℝ → ℝ} {W : E → ℝ}
    (hxK : ∀ t ≥ 0, x t ∈ K) (hztK : ∀ t ≥ 0, z_tilde t ∈ K) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : Tendsto τ atTop atTop)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (z_tilde t)))
    (hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s|)
    (hVcont : ContinuousOn V (Ici 0)) (hVbdd : BddBelow (V '' Ici 0))
    (hVd : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici t) t) (hVle : ∀ t ≥ 0, V' t ≤ -W (x t))
    (hWcont : ContinuousOn W K) (hWnonneg : ∀ y ∈ K, 0 ≤ W y) {t : ℝ} (ht : 0 ≤ t) :
    W (z_tilde t) = 0 := by
  have hanti : AntitoneOn V (Ici 0) := fun a ha _ _ hab ↦ by
    simpa using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hVcont.mono (fun _ hs ↦ ha.trans hs)) (fun s hs ↦ hVd s (ha.trans hs))
      (fun s hs ↦ by
        simpa using (hVle s (ha.trans hs)).trans
          (neg_nonpos.mpr (hWnonneg _ (hxK _ (ha.trans hs))))) hab
  let L : ℝ := sInf (V '' Ici 0)
  have hV_tendsto : Tendsto V atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (V '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image V ⟨0, mem_Ici.mpr le_rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hVbdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]
  by_contra hne
  have hpos : 0 < W (z_tilde t) := lt_of_le_of_ne (hWnonneg _ (hztK t ht)) (Ne.symm hne)
  set c : ℝ := W (z_tilde t) / 2
  obtain ⟨η, hη, hWη⟩ := Metric.continuousOn_iff.mp hWcont (z_tilde t) (hztK t ht) c (half_pos hpos)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := η / (2 * max M 1)
  have hδ : 0 < δ := div_pos hη (mul_pos zero_lt_two hM'pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim t ht) (η / 2) (half_pos hη)
  have hev_drop : ∀ᶠ k in atTop, V (τ k + t + δ) - V (τ k + t) ≤ -c * δ :=
    eventually_atTop.mpr ⟨N, fun k hk ↦ by
      have ha0 : 0 ≤ τ k + t := add_nonneg (hτ0 k) ht
      have hsub : Icc (τ k + t) (τ k + t + δ) ⊆ Ici 0 := fun _ hs ↦ ha0.trans hs.1
      have hg := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ V s + c * s)
        (V' := fun s ↦ V' s + c) (lam := 0)
        ((hVcont.mono hsub).add (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ (hVd s (ha0.trans hs.1)).add
          (by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := ha0.trans hs.1
          have hdist : ‖x s - z_tilde t‖ < η := by
            calc ‖x s - z_tilde t‖ ≤ ‖x s - x (τ k + t)‖ + ‖x (τ k + t) - z_tilde t‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ max M 1 * |s - (τ k + t)| + ‖x (τ k + t) - z_tilde t‖ := by
                  gcongr; exact (hxLip (τ k + t) ha0 s hs0).trans (mul_le_mul_of_nonneg_right
                    (le_max_left M 1) (abs_nonneg _))
              _ < max M 1 * δ + η / 2 := by
                  have habs : |s - (τ k + t)| ≤ δ := by
                    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
                  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left habs hM'pos.le)
                    (by simpa [dist_eq_norm] using hN k hk)
              _ = η := by dsimp [δ]; field_simp [hM'pos.ne']; ring
          have hclose := hWη (x s) (hxK s hs0) (by simpa [dist_eq_norm] using hdist)
          rw [Real.dist_eq] at hclose
          have hc_eq : W (z_tilde t) - c = c := by dsimp [c]; ring
          linarith [(abs_lt.mp hclose).1, hVle s hs0, hc_eq])
        ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hg; linarith⟩
  have hτt : Tendsto (fun k ↦ τ k + t) atTop atTop := tendsto_atTop_add_const_right atTop t hτ
  have hdiff : Tendsto (fun k ↦ V (τ k + t + δ) - V (τ k + t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hV_tendsto.comp (tendsto_atTop_add_const_right atTop δ hτt)).sub (hV_tendsto.comp hτt)
  have hle0 : (0 : ℝ) ≤ -c * δ := le_of_tendsto hdiff hev_drop
  nlinarith [show 0 < c from half_pos hpos]

private lemma exists_shiftedLimitCurve_subseq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {x : ℝ → E} {M : ℝ} (hxK : ∀ t ≥ 0, x t ∈ K)
    (hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s|)
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hs_top : Tendsto s atTop atTop) :
    ∃ z_bar ∈ K, ∃ φ : ℕ → ℕ, (∀ k, 0 ≤ s (φ k)) ∧
      Tendsto (fun k ↦ s (φ k)) atTop atTop ∧ ∀ v₀ : E,
      Dynamics.shiftedLimitCurve x (s ∘ φ) v₀ 0 = z_bar ∧
      (∀ t ≥ 0, Dynamics.shiftedLimitCurve x (s ∘ φ) v₀ t ∈ K ∧
        Tendsto (fun k ↦ x ((s ∘ φ) k + t)) atTop
          (𝓝 (Dynamics.shiftedLimitCurve x (s ∘ φ) v₀ t))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun n : ℕ ↦ fun q : {q : ℚ // 0 ≤ (q : ℝ)} ↦
      (⟨x (s n + (q : ℝ)), hxK _ (add_nonneg (hs0 n) q.property)⟩ : K))
  let τ : ℕ → ℝ := s ∘ φ
  have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ hs0 (φ k)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hconv : ∀ t ≥ 0, ∃ y ∈ K, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 y) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_isComplete hK.isComplete
      (fun k ↦ hxK _ (add_nonneg (hτ0 k) ht)) (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hgap_pos : 0 < ε / ((3 : ℝ) * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hgap_pos)
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hqt.le
    have hstep : ∀ k, dist (x (τ k + t)) (x (τ k + (q : ℝ))) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖x (τ k + t) - x (τ k + (q : ℝ))‖ ≤ M * |t - (q : ℝ)| := by
            simpa only [add_sub_add_left_eq_sub] using
              hxLip (τ k + (q : ℝ)) (add_nonneg (hτ0 k) hq0) (τ k + t) (add_nonneg (hτ0 k) ht)
        _ ≤ max M 1 * |t - (q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]; linarith) hM'pos
        _ = ε / 3 := by field_simp [hM'pos.ne']
    have hrat :=
      continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) ⟨q, hq0⟩)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hrat.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hq_dist : dist (x (τ m + (q : ℝ))) (x (τ n + (q : ℝ))) < ε / 3 := hN m hm n hn
    linarith [dist_triangle4 (x (τ m + t)) (x (τ m + (q : ℝ))) (x (τ n + (q : ℝ))) (x (τ n + t)),
      hstep m, hq_dist, dist_comm (x (τ n + (q : ℝ))) (x (τ n + t)) ▸ hstep n]
  obtain ⟨z_bar, hz_bar_K, hz_bar_lim⟩ := hconv 0 le_rfl
  refine ⟨z_bar, hz_bar_K, φ, hτ0, hs_top.comp hφ.tendsto_atTop, fun v₀ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact Dynamics.shiftedLimitCurve_zero_eq_of_tendsto v₀
      (by simpa only [τ, Function.comp_apply, add_zero] using hz_bar_lim)
  · obtain ⟨y, hyK, hy⟩ := hconv t ht
    have heq := Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg v₀ ht hy
    exact ⟨heq ▸ hyK, heq ▸ hy⟩

private lemma lasalle_trajectory_setup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : ℝ → E} {V W : E → ℝ} {vd : ℝ → ℝ}
    (hf : Continuous f) (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hV : Continuous V) (hK : IsCompact {y : E | V y ≤ V (x 0)})
    (hW_nonneg : ∀ y, 0 ≤ W y) (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t)) :
    AntitoneOn (V ∘ x) (Ici 0) ∧ (∀ t ≥ 0, x t ∈ {y : E | V y ≤ V (x 0)}) ∧
      BddBelow ((V ∘ x) '' Ici 0) ∧ ∃ M : ℝ, ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s| := by
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV.continuousOn.comp (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt) (mapsTo_univ _ _)
  have hanti : AntitoneOn (V ∘ x) (Ici 0) := fun s hs t _ hst ↦ by
    simpa using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hVx_cont.mono (fun _ hr ↦ hs.trans hr)) (fun r hr ↦ hVd r (hs.trans hr))
      (fun r hr ↦ by simpa using (hVd_le r (hs.trans hr)).trans (neg_nonpos.mpr (hW_nonneg _)))
      hst
  have hxK : ∀ t ≥ 0, x t ∈ {y : E | V y ≤ V (x 0)} := fun t ht ↦ hanti le_rfl ht ht
  have hVbdd : BddBelow ((V ∘ x) '' Ici 0) := by
    obtain ⟨m, hm⟩ := (hK.image hV).bddBelow
    exact ⟨m, fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ hm ⟨x t, hxK t ht, rfl⟩⟩
  obtain ⟨M, hMK⟩ := (hK.image hf).isBounded.exists_norm_le
  refine ⟨hanti, hxK, hVbdd, M, fun s hs t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hx r hr).hasDerivWithinAt) (fun r hr ↦ hMK (f (x r)) ⟨x r, hxK r hr, rfl⟩)
      hs ht

/-- **Existence of an $\omega$-limit ODE solution in the zero-dissipation set** (via
`Dynamics.exists_shiftedLimitCurve_hasDerivAt_of_autonomous` and
`Dynamics.lasalle_constancy_of_antitoneOn`). -/
theorem exists_omegaLimit_hasDerivAt_of_lasalle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : ℝ → E} {V W : E → ℝ} {vd : ℝ → ℝ}
    (hf : Continuous f) (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hV : Continuous V) (hK : IsCompact {y : E | V y ≤ V (x 0)})
    (hW : Continuous W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t)) :
    ∃ z_tilde : ℝ → E, (∀ t ≥ 0, HasDerivAt z_tilde (f (z_tilde t)) t) ∧
      (∀ t ≥ 0, z_tilde t ∈ {y : E | V y ≤ V (x 0) ∧ W y = 0}) ∧
      (∀ t ≥ 0, V (z_tilde t) = V (z_tilde 0)) := by
  obtain ⟨hanti, hxK, hVbdd, M, hxLip⟩ := lasalle_trajectory_setup hf hx hV hK hW_nonneg hVd hVd_le
  obtain ⟨z_bar, -, τ, hτ0, -, hτ_top, _, hcl, hlim, -, hz_deriv⟩ :=
    Dynamics.exists_shiftedLimitCurve_hasDerivAt_of_autonomous hK hxK hf.continuousOn
      (fun t ht ↦ (hx t ht).hasDerivWithinAt)
  let z_tilde := Dynamics.shiftedLimitCurve x τ (f z_bar)
  have hztK : ∀ t ≥ 0, z_tilde t ∈ {y : E | V y ≤ V (x 0)} := fun t ht ↦ (hcl t ht).2
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV.continuousOn.comp (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt) (mapsTo_univ _ _)
  refine ⟨z_tilde, hz_deriv, fun t ht ↦ ⟨hztK t ht, ?_⟩, fun t ht ↦ ?_⟩
  · exact eq_zero_of_rightDeriv_le_neg hxK hztK hτ0 hτ_top hlim hxLip hVx_cont hVbdd hVd hVd_le
      hW.continuousOn (fun y _ ↦ hW_nonneg y) ht
  · exact Dynamics.lasalle_constancy_of_antitoneOn hxK hztK hτ0 hτ_top hlim hV.continuousOn hanti ht

/-- **LaSalle's invariance principle**: if a continuous autonomous ODE `x' = f(x)` has compact
sublevel `K = {y | V y ≤ V (x 0)}` on which `(V ∘ x)' ≤ -W (x t) ≤ 0`, and every forward solution
staying in `{y ∈ K | W y = 0}` equals `eqPt`, then `x t → eqPt` as `t → +∞`. -/
theorem tendsto_of_lasalle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : ℝ → E} {V W : E → ℝ} {vd : ℝ → ℝ} {eqPt : E}
    (hf : Continuous f) (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hV : Continuous V) (hK : IsCompact {y : E | V y ≤ V (x 0)})
    (hW : Continuous W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y : E | V y ≤ V (x 0) ∧ W y = 0}) → ∀ t ≥ 0, z t = eqPt) :
    Tendsto x atTop (𝓝 eqPt) := by
  obtain ⟨_, hxK, hVbdd, M, hxLip⟩ := lasalle_trajectory_setup hf hx hV hK hW_nonneg hVd hVd_le
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV.continuousOn.comp (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt) (mapsTo_univ _ _)
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun k : ℕ ↦ hfreq (k : ℝ)
  obtain ⟨z_bar, -, φ, hτ0, hτ_top, hlim_all⟩ := exists_shiftedLimitCurve_subseq hK hxK hxLip
    (fun k ↦ (Nat.cast_nonneg k).trans (hs_ge k))
    (tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop)
  obtain ⟨hz0, hzt⟩ := hlim_all (f z_bar)
  let τ := s ∘ φ
  let z_tilde := Dynamics.shiftedLimitCurve x τ (f z_bar)
  have hlim : ∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (z_tilde t)) :=
    fun t ht ↦ (hzt t ht).2
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z_tilde (f (z_tilde t)) t := fun t ht ↦
    Dynamics.hasDerivAt_shiftedLimitCurve_of_autonomous hK hxK hτ0 hf.continuousOn
      (fun u hu ↦ (hx u hu).hasDerivWithinAt) hz0 hlim ht
  have hz_in : ∀ t ≥ 0, z_tilde t ∈ {y : E | V y ≤ V (x 0) ∧ W y = 0} := fun t ht ↦
    ⟨(hzt t ht).1, eq_zero_of_rightDeriv_le_neg hxK (fun u hu ↦ (hzt u hu).1) hτ0 hτ_top hlim
      hxLip hVx_cont hVbdd hVd hVd_le hW.continuousOn (fun y _ ↦ hW_nonneg y) ht⟩
  have hlim0 : Tendsto (fun k ↦ x (τ k)) atTop (𝓝 eqPt) := by
    simpa [z_tilde, hinv z_tilde hz_deriv hz_in 0 le_rfl] using hlim 0 le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
  exact not_lt_of_ge (hs_dist (φ N)) (hN N le_rfl)

/-- **LaSalle's invariance principle on proper spaces** from boundedness of the sublevel
`{y | V y ≤ V (x 0)}`. -/
theorem tendsto_of_lasalle_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} {x : ℝ → E} {V W : E → ℝ} {vd : ℝ → ℝ} {eqPt : E}
    (hf : Continuous f) (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hV : Continuous V) (hbdd : Bornology.IsBounded {y : E | V y ≤ V (x 0)})
    (hW : Continuous W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y : E | V y ≤ V (x 0) ∧ W y = 0}) → ∀ t ≥ 0, z t = eqPt) :
    Tendsto x atTop (𝓝 eqPt) :=
  tendsto_of_lasalle hf hx hV
    (Metric.isCompact_of_isClosed_isBounded (isClosed_le hV continuous_const) hbdd)
    hW hW_nonneg hVd hVd_le hinv

end BarbalatLaSalle

/-! ### 5. Affine-Growth Zeno Exclusion and Glued Piecewise Lipschitz Flows -/

section ZenoAndGluedFlow

/-- **Affine-growth norm bound**: if `e` is continuous on `[t₀, t₁]`, `e t₀ = 0`, and
`NormedSpace.normTangentPos (e s) (e' s) ≤ a * ‖e s‖ + c` (`0 < a`) on `[t₀, t₁)`, then
`‖e t‖ ≤ (c / a) * (exp (a * (t - t₀)) - 1)` for all `t ∈ [t₀, t₁]`. -/
theorem norm_le_affine_growth_exp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e e' : ℝ → E} {a c t₀ t₁ : ℝ} (ha : 0 < a) (he : ContinuousOn e (Icc t₀ t₁))
    (he' : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt e (e' s) (Ici s) s) (he₀ : e t₀ = 0)
    (hle : ∀ s ∈ Ico t₀ t₁, NormedSpace.normTangentPos (e s) (e' s) ≤ a * ‖e s‖ + c)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖e t‖ ≤ (c / a) * (Real.exp (a * (t - t₀)) - 1) := by
  have hWle : ∀ s ∈ Ico t₀ t₁,
      NormedSpace.normTangentPos (e s) (e' s) ≤ -(-a) * (‖e s‖ + c / a) := fun s hs ↦ by
    have heq : -(-a) * (‖e s‖ + c / a) = a * ‖e s‖ + c := by field_simp [ha.ne']
    linarith [hle s hs]
  have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (he.norm.add continuousOn_const)
    (fun s hs ↦ (hasDerivWithinAt_norm (he' s hs)).add_const (c / a)) hWle ht
  have hgr' : ‖e t‖ + c / a ≤ (c / a) * Real.exp (a * (t - t₀)) := by
    simpa only [Pi.add_apply, he₀, norm_zero, zero_add, neg_mul, neg_neg] using hgr
  linarith

/-- **Logarithmic inter-event time lower bound**: under affine error growth `a * ‖e s‖ + c`
(`0 < a`, `0 < c`) with `e t₀ = 0` and trigger threshold `δ ≤ ‖e t₁‖`, the elapsed
time satisfies `t₁ - t₀ ≥ a⁻¹ * log (1 + a * δ / c)`. -/
theorem inter_event_time_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e e' : ℝ → E} {a c δ t₀ t₁ : ℝ} (ha : 0 < a) (hc : 0 < c) (hδ : 0 ≤ δ) (ht₀₁ : t₀ ≤ t₁)
    (he : ContinuousOn e (Icc t₀ t₁))
    (he' : ∀ s ∈ Ico t₀ t₁, HasDerivWithinAt e (e' s) (Ici s) s) (he₀ : e t₀ = 0)
    (hle : ∀ s ∈ Ico t₀ t₁, NormedSpace.normTangentPos (e s) (e' s) ≤ a * ‖e s‖ + c)
    (htrig : δ ≤ ‖e t₁‖) :
    a⁻¹ * Real.log (1 + a * δ / c) ≤ t₁ - t₀ := by
  have h1 := htrig.trans (norm_le_affine_growth_exp ha he he' he₀ hle ⟨ht₀₁, le_rfl⟩)
  have h2 : a * δ / c ≤ Real.exp (a * (t₁ - t₀)) - 1 := by
    rw [div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_left h1 ha.le
    have heq : a * (c / a * (Real.exp (a * (t₁ - t₀)) - 1)) =
        c * (Real.exp (a * (t₁ - t₀)) - 1) := by field_simp [ha.ne']
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 + a * δ / c)
    (show 1 + a * δ / c ≤ Real.exp (a * (t₁ - t₀)) by linarith)
  rw [Real.log_exp] at hlog
  simpa [div_eq_inv_mul, mul_comm] using (div_le_iff₀' ha).mpr hlog

/-- Positivity of the logarithmic inter-event dwell lower bound `a⁻¹ * log (1 + a * δ / c)`. -/
theorem inter_event_time_bound_pos {a c δ : ℝ} (ha : 0 < a) (hc : 0 < c) (hδ : 0 < δ) :
    0 < a⁻¹ * Real.log (1 + a * δ / c) :=
  mul_pos (inv_pos.mpr ha) (Real.log_pos (lt_add_of_pos_right _ (by positivity)))

/-- **Finite-agent gap divergence**: if `t : ℕ → ℝ` is monotone and every pair of events owned by
the same agent `i` in a finite index type `ι` has gap at least `τ i > 0`, then `t k → +∞`. -/
theorem tendsto_atTop_of_finite_agent_gap {ι : Type*} [Finite ι] {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) {t : ℕ → ℝ} (ht : Monotone t) {owner : ℕ → ι}
    (hgap : ∀ k₁ k₂, k₁ < k₂ → owner k₁ = owner k₂ → τ (owner k₁) ≤ t k₂ - t k₁) :
    Tendsto t atTop atTop := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber owner
  have hi' : (owner ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
  let nextIdx (n : ℕ) : ℕ := Classical.choose (hi'.exists_gt n)
  have hnext (n : ℕ) : nextIdx n ∈ owner ⁻¹' {i} ∧ n < nextIdx n :=
    Classical.choose_spec (hi'.exists_gt n)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hi'.nonempty) (fun _ prev ↦ nextIdx prev)
  have hφ_mem : ∀ j : ℕ, owner (φ j) = i
    | 0 => Classical.choose_spec hi'.nonempty
    | j + 1 => (hnext (φ j)).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ (hnext (φ j)).2
  have hstep : ∀ j : ℕ, t (φ 0) + (j : ℝ) * τ i ≤ t (φ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
        have hg := hgap (φ j) (φ (j + 1)) (hφ_mono (Nat.lt_succ_self j))
          (by rw [hφ_mem j, hφ_mem (j + 1)])
        rw [hφ_mem j] at hg; push_cast; linarith
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨j, hj⟩ := exists_nat_gt ((M - t (φ 0)) / τ i)
  refine ⟨φ j, fun k hk ↦ ?_⟩
  have hM : M < t (φ 0) + (j : ℝ) * τ i := by linarith [(div_lt_iff₀ (hτ i)).mp hj]
  exact hM.le.trans ((hstep j).trans (ht hk))

/-- **Pigeonhole Zeno exclusion**: with finitely many agents `Fin N` each enforcing a positive
inter-event gap `τ i > 0`, there cannot exist an infinite strictly increasing aggregate event
sequence remaining inside `[0, T)`. -/
theorem not_exists_strictMono_events_of_finite_agent_gap {N : ℕ} {τ : Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (T : ℝ) :
    ¬ ∃ (t : ℕ → ℝ) (owner : ℕ → Fin N), StrictMono t ∧ (∀ k, t k ∈ Ico 0 T) ∧
      (∀ k₁ k₂, k₁ < k₂ → owner k₁ = owner k₂ → τ (owner k₁) ≤ t k₂ - t k₁) := by
  rintro ⟨t, owner, ht, ht_mem, hgap⟩
  obtain ⟨k, hk⟩ := ((tendsto_atTop_of_finite_agent_gap hτ ht.monotone hgap).eventually_ge_atTop
    T).exists
  exact (not_le_of_gt (ht_mem k).2) hk

/-- Interval index `k` such that `ts k ≤ t < ts (k + 1)` along a switching schedule `ts`. -/
noncomputable def gluedSwitchIndex (ts : ℕ → ℝ) (t : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℕ, t < ts (k + 1) then Nat.find h else 0

/-- Definitional equation for `ODE.gluedSwitchIndex`. -/
lemma gluedSwitchIndex_def (ts : ℕ → ℝ) (t : ℝ) :
    gluedSwitchIndex ts t =
      let _ := Classical.propDecidable
      if h : ∃ k : ℕ, t < ts (k + 1) then Nat.find h else 0 := rfl

/-- On `[ts k, ts (k + 1))` of a strictly increasing schedule, `ODE.gluedSwitchIndex ts t = k`. -/
lemma gluedSwitchIndex_eq {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    {k : ℕ} {t : ℝ} (ht₁ : ts k ≤ t) (ht₂ : t < ts (k + 1)) :
    gluedSwitchIndex ts t = k := by
  classical
  have h : ∃ j : ℕ, t < ts (j + 1) := ⟨k, ht₂⟩
  simp only [gluedSwitchIndex_def, h, ↓reduceDIte]
  refine le_antisymm (Nat.find_le ht₂) ?_
  by_contra hlt
  linarith [Nat.find_spec h, hts_mono.monotone (not_le.mp hlt)]

/-- Every `t ≥ 0` lies in `[ts k, ts (k + 1))` for `k = ODE.gluedSwitchIndex ts t`. -/
lemma mem_Ico_gluedSwitchIndex {ts : ℕ → ℝ} (ht₀ : ts 0 = 0) (hts_mono : StrictMono ts)
    (hts_top : Tendsto ts atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Ico (ts (gluedSwitchIndex ts t)) (ts (gluedSwitchIndex ts t + 1)) := by
  classical
  obtain ⟨m, hm⟩ := (hts_top.eventually_gt_atTop t).exists
  have h : ∃ k : ℕ, t < ts (k + 1) := ⟨m, hm.trans (hts_mono (Nat.lt_succ_self m))⟩
  simp only [gluedSwitchIndex_def, h, ↓reduceDIte]
  refine ⟨?_, Nat.find_spec h⟩
  cases hfind : Nat.find h with
  | zero => rw [ht₀]; exact ht
  | succ j => exact not_lt.mp (Nat.find_min h (hfind ▸ Nat.lt_succ_self j))

section GluedFlow

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Recursive anchor `(x (ts k), s k)` for a piecewise switched `TauCeti.flowOfLipschitz`
trajectory across switching schedule `ts : ℕ → ℝ`. -/
noncomputable def gluedSwitchAnchor (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) : ℕ → E × S
  | 0 => (x₀, s₀)
  | k + 1 =>
      let p := gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ k
      let xNext := TauCeti.flowOfLipschitz (vf p.2) (hvf p.2) (ts (k + 1) - ts k) p.1
      (xNext, nextParam p.2 xNext)

/-- Piecewise switching parameter sequence `k ↦ s k` at switching times `ts k`. -/
noncomputable def gluedSwitchParam (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) (k : ℕ) : S :=
  (gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ k).2

/-- Globally continuous piecewise trajectory glued from `TauCeti.flowOfLipschitz` segments on
each `[ts k, ts (k + 1)]`. -/
noncomputable def gluedSwitchTrajectory (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) (t : ℝ) : E :=
  if t < ts 0 then
    TauCeti.flowOfLipschitz (vf s₀) (hvf s₀) (t - ts 0) x₀
  else
    let k := gluedSwitchIndex ts t
    let p := gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ k
    TauCeti.flowOfLipschitz (vf p.2) (hvf p.2) (t - ts k) p.1

/-- Initial anchor `ODE.gluedSwitchAnchor ... 0 = (x₀, s₀)`. -/
@[simp, grind =]
theorem gluedSwitchAnchor_zero (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) :
    gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ 0 = (x₀, s₀) := rfl

/-- Recursive step equation for `ODE.gluedSwitchAnchor` at `k + 1`. -/
theorem gluedSwitchAnchor_succ (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) (k : ℕ) :
    gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ (k + 1) =
      let p := gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ k
      let xNext := TauCeti.flowOfLipschitz (vf p.2) (hvf p.2) (ts (k + 1) - ts k) p.1
      (xNext, nextParam p.2 xNext) := rfl

/-- Definitional equation for `ODE.gluedSwitchParam`. -/
lemma gluedSwitchParam_def (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) (k : ℕ) :
    gluedSwitchParam ts vf hvf nextParam s₀ x₀ k =
      (gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ k).2 := rfl

/-- Definitional equation for `ODE.gluedSwitchTrajectory`. -/
lemma gluedSwitchTrajectory_def (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) (t : ℝ) :
    gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ t =
      if t < ts 0 then TauCeti.flowOfLipschitz (vf s₀) (hvf s₀) (t - ts 0) x₀
      else
        let k := gluedSwitchIndex ts t
        let p := gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ k
        TauCeti.flowOfLipschitz (vf p.2) (hvf p.2) (t - ts k) p.1 := rfl

/-- Initial switching parameter `ODE.gluedSwitchParam ... 0 = s₀`. -/
@[simp, grind =]
theorem gluedSwitchParam_zero (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) :
    gluedSwitchParam ts vf hvf nextParam s₀ x₀ 0 = s₀ := rfl

/-- Initial value `ODE.gluedSwitchTrajectory ... 0 = x₀` when `ts 0 = 0`. -/
@[simp, grind =]
theorem gluedSwitchTrajectory_zero {ts : ℕ → ℝ} (ht₀ : ts 0 = 0) (hts_mono : StrictMono ts)
    (vf : S → E → E) {K : ℝ≥0} (hvf : ∀ s, LipschitzWith K (vf s))
    (nextParam : S → E → S) (s₀ : S) (x₀ : E) :
    gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ 0 = x₀ := by
  have hk0 : gluedSwitchIndex ts 0 = 0 :=
    gluedSwitchIndex_eq hts_mono (by rw [ht₀]) (by rw [← ht₀]; exact hts_mono Nat.zero_lt_one)
  rw [gluedSwitchTrajectory_def]
  split_ifs with h0
  · linarith [ht₀]
  · simp [hk0, ht₀]

/-- At switching time `ts k`, `ODE.gluedSwitchTrajectory` equals the `k`-th anchor state. -/
theorem gluedSwitchTrajectory_at_schedule {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (vf : S → E → E) {K : ℝ≥0} (hvf : ∀ s, LipschitzWith K (vf s))
    (nextParam : S → E → S) (s₀ : S) (x₀ : E) (k : ℕ) :
    gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ (ts k) =
      (gluedSwitchAnchor ts vf hvf nextParam s₀ x₀ k).1 := by
  have hk_not : ¬ ts k < ts 0 := not_lt.mpr (hts_mono.monotone (Nat.zero_le k))
  have hk_idx : gluedSwitchIndex ts (ts k) = k :=
    gluedSwitchIndex_eq hts_mono le_rfl (hts_mono (Nat.lt_succ_self k))
  simp [gluedSwitchTrajectory_def, hk_not, hk_idx]

/-- Recursive update of `ODE.gluedSwitchParam` at switching step `k + 1`. -/
@[simp, grind =]
theorem gluedSwitchParam_succ {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (vf : S → E → E) {K : ℝ≥0} (hvf : ∀ s, LipschitzWith K (vf s))
    (nextParam : S → E → S) (s₀ : S) (x₀ : E) (k : ℕ) :
    gluedSwitchParam ts vf hvf nextParam s₀ x₀ (k + 1) =
      nextParam (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k)
        (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ (ts (k + 1))) := by
  rw [gluedSwitchTrajectory_at_schedule hts_mono]; rfl

/-- On `[ts k, ts (k + 1)]`, `ODE.gluedSwitchTrajectory` agrees with the `k`-th Lipschitz flow. -/
theorem gluedSwitchTrajectory_eq_flow_of_mem_Icc {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (vf : S → E → E) {K : ℝ≥0} (hvf : ∀ s, LipschitzWith K (vf s))
    (nextParam : S → E → S) (s₀ : S) (x₀ : E) {k : ℕ} {t : ℝ} (ht : t ∈ Icc (ts k) (ts (k + 1))) :
    gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ t =
      TauCeti.flowOfLipschitz (vf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k))
        (hvf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k)) (t - ts k)
        (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ (ts k)) := by
  rw [gluedSwitchTrajectory_at_schedule hts_mono]
  have ht0 : ¬ t < ts 0 := not_lt.mpr ((hts_mono.monotone (Nat.zero_le k)).trans ht.1)
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · rw [gluedSwitchTrajectory_at_schedule hts_mono]; rfl
  · have hidx : gluedSwitchIndex ts t = k := gluedSwitchIndex_eq hts_mono ht.1 ht_lt
    simp only [gluedSwitchTrajectory_def, ht0, ↓reduceIte, hidx, gluedSwitchParam_def]

/-- Continuity of `ODE.gluedSwitchTrajectory` on `ℝ`. -/
theorem continuous_gluedSwitchTrajectory {ts : ℕ → ℝ} (ht₀ : ts 0 = 0) (hts_mono : StrictMono ts)
    (hts_top : Tendsto ts atTop atTop) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) :
    Continuous (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀) := by
  let x := gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀
  let s := gluedSwitchParam ts vf hvf nextParam s₀ x₀
  have hflow_cont : ∀ u : S, ∀ y : E,
      Continuous (fun t ↦ TauCeti.flowOfLipschitz (vf u) (hvf u) t y) := fun u y ↦
    (TauCeti.flowOfLipschitz (vf u) (hvf u)).continuous continuous_id continuous_const
  have hseg : ∀ k, ContinuousOn x (Icc (ts k) (ts (k + 1))) := fun k ↦ by
    have hc : Continuous (fun t ↦ TauCeti.flowOfLipschitz (vf (s k)) (hvf (s k))
        (t - ts k) (x (ts k))) :=
      (hflow_cont (s k) (x (ts k))).comp (continuous_id.sub continuous_const)
    exact hc.continuousOn.congr (fun t ht ↦ gluedSwitchTrajectory_eq_flow_of_mem_Icc
      hts_mono vf hvf nextParam s₀ x₀ ht)
  rw [continuous_iff_continuousAt]; intro t₀
  rcases lt_or_ge t₀ 0 with ht₀_neg | ht₀_nonneg
  · have hev : x =ᶠ[𝓝 t₀] fun t ↦ TauCeti.flowOfLipschitz (vf s₀) (hvf s₀) (t - ts 0) x₀ := by
      filter_upwards [Iio_mem_nhds (ht₀.symm ▸ ht₀_neg)] with t ht
      simp only [x, gluedSwitchTrajectory_def, show t < ts 0 from ht, ↓reduceIte]
    exact ContinuousAt.congr_of_eventuallyEq
      ((hflow_cont s₀ x₀).comp (continuous_id.sub continuous_const)).continuousAt hev
  · have hk := mem_Ico_gluedSwitchIndex ht₀ hts_mono hts_top ht₀_nonneg
    generalize gluedSwitchIndex ts t₀ = k at hk
    rcases hk.1.eq_or_lt with hleft | hgt
    · cases k with
      | zero =>
          have heq : ∀ t < ts 1, x t = TauCeti.flowOfLipschitz (vf s₀) (hvf s₀) t x₀ := by
            intro t ht
            rcases lt_or_ge t 0 with ht_neg | ht_nn
            · simp only [x, gluedSwitchTrajectory_def, ht₀, ht_neg, ↓reduceIte, sub_zero]
            · have hcc := gluedSwitchTrajectory_eq_flow_of_mem_Icc hts_mono vf hvf nextParam s₀ x₀
                (k := 0) ⟨ht₀.symm ▸ ht_nn, ht.le⟩
              simpa [x, s, ht₀, gluedSwitchTrajectory_zero ht₀ hts_mono] using hcc
          exact (hflow_cont s₀ x₀).continuousAt.congr
            (Eventually.mono (Iio_mem_nhds hk.2) fun t ht ↦ (heq t ht).symm)
      | succ m =>
          have hUnion : ContinuousOn x (Icc (ts m) (ts (m + 1)) ∪ Icc (ts (m + 1)) (ts (m + 2))) :=
            (hseg m).union_of_isClosed (hseg (m + 1)) isClosed_Icc isClosed_Icc
          have hIoo : Ioo (ts m) (ts (m + 2)) ∈ 𝓝 t₀ :=
            isOpen_Ioo.mem_nhds ⟨hleft ▸ hts_mono (Nat.lt_succ_self m), hk.2⟩
          refine (hUnion.continuousWithinAt (Or.inr ⟨hleft.le, hk.2.le⟩)).continuousAt
            (Filter.mem_of_superset hIoo fun t ht ↦ (le_total t (ts (m + 1))).elim
              (fun h1 ↦ Or.inl ⟨ht.1.le, h1⟩) fun h2 ↦ Or.inr ⟨h2, ht.2.le⟩)
    · exact ((hseg k).continuousWithinAt ⟨hk.1, hk.2.le⟩).continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hgt, hk.2⟩) Ioo_subset_Icc_self)

private lemma gluedSwitch_segment_hasDerivAt (ts : ℕ → ℝ) (vf : S → E → E) {K : ℝ≥0}
    (hvf : ∀ s, LipschitzWith K (vf s)) (nextParam : S → E → S) (s₀ : S) (x₀ : E) (k : ℕ)
    (t : ℝ) :
    HasDerivAt
      (fun u ↦ TauCeti.flowOfLipschitz (vf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k))
        (hvf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k)) (u - ts k)
        (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ (ts k)))
      (vf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k)
        (TauCeti.flowOfLipschitz (vf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k))
          (hvf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k)) (t - ts k)
          (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ (ts k)))) t := by
  simpa [Function.comp_def] using (TauCeti.hasDerivAt_flowOfLipschitz
    (hvf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k))
    (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ (ts k)) (t - ts k)).scomp t
    ((hasDerivAt_id' t).sub_const (ts k))

/-- Right-hand ODE derivative of `ODE.gluedSwitchTrajectory` on `[ts k, ts (k + 1))`. -/
theorem hasDerivWithinAt_gluedSwitchTrajectory {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (vf : S → E → E) {K : ℝ≥0} (hvf : ∀ s, LipschitzWith K (vf s))
    (nextParam : S → E → S) (s₀ : S) (x₀ : E) {k : ℕ} {t : ℝ} (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    HasDerivWithinAt (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀)
      (vf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k)
        (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ t)) (Ici t) t := by
  let s := gluedSwitchParam ts vf hvf nextParam s₀ x₀ k
  let x := gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀
  let seg : ℝ → E := fun u ↦ TauCeti.flowOfLipschitz (vf s) (hvf s) (u - ts k) (x (ts k))
  have heq_t : seg t = x t :=
    (gluedSwitchTrajectory_eq_flow_of_mem_Icc hts_mono vf hvf nextParam s₀ x₀
      (Ico_subset_Icc_self ht)).symm
  have hev : seg =ᶠ[𝓝[Ici t] t] x := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with u hu htu
    exact (gluedSwitchTrajectory_eq_flow_of_mem_Icc hts_mono vf hvf nextParam s₀ x₀
      ⟨ht.1.trans htu, hu.le⟩).symm
  exact ((gluedSwitch_segment_hasDerivAt ts vf hvf nextParam s₀ x₀ k t).hasDerivWithinAt.congr_deriv
    (congrArg (vf s) heq_t)).congr_of_eventuallyEq hev.symm heq_t.symm

/-- Two-sided ODE derivative of `ODE.gluedSwitchTrajectory` on `(ts k, ts (k + 1))`. -/
theorem hasDerivAt_gluedSwitchTrajectory {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (vf : S → E → E) {K : ℝ≥0} (hvf : ∀ s, LipschitzWith K (vf s))
    (nextParam : S → E → S) (s₀ : S) (x₀ : E) {k : ℕ} {t : ℝ} (ht : t ∈ Ioo (ts k) (ts (k + 1))) :
    HasDerivAt (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀)
      (vf (gluedSwitchParam ts vf hvf nextParam s₀ x₀ k)
        (gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀ t)) t := by
  let s := gluedSwitchParam ts vf hvf nextParam s₀ x₀ k
  let x := gluedSwitchTrajectory ts vf hvf nextParam s₀ x₀
  let seg : ℝ → E := fun u ↦ TauCeti.flowOfLipschitz (vf s) (hvf s) (u - ts k) (x (ts k))
  have heq_t : seg t = x t :=
    (gluedSwitchTrajectory_eq_flow_of_mem_Icc hts_mono vf hvf nextParam s₀ x₀
      (Ioo_subset_Icc_self ht)).symm
  have hev : seg =ᶠ[𝓝 t] x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (gluedSwitchTrajectory_eq_flow_of_mem_Icc hts_mono vf hvf nextParam s₀ x₀
      (Ioo_subset_Icc_self hu)).symm
  exact ((gluedSwitch_segment_hasDerivAt ts vf hvf nextParam s₀ x₀ k t).congr_deriv
    (congrArg (vf s) heq_t)).congr_of_eventuallyEq hev.symm

end GluedFlow

end ZenoAndGluedFlow

/-! ### 6. Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- **LaSalle non-vacuity witness**: the damped harmonic oscillator `x'' + x' + x = 0` on
`EuclideanSpace ℝ (Fin 2)` has a nontrivial global solution converging to `0` by
`ODE.tendsto_of_lasalle_of_isBounded`. -/
theorem dampedOscillator_tendsto_zero :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      x 0 ≠ 0 ∧ (∀ t, HasDerivAt x (f (x t)) t) ∧ Tendsto x atTop (𝓝 0) := by
  let fLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![y 1, -(y 0) - y 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp; ring }
  let L := fLin.toContinuousLinearMap
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ TauCeti.flowOfLipschitz L L.lipschitzWith t x₀
  have hx0 : x 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x, x₀] at h0
  have hxDeriv : ∀ t, HasDerivAt x (L (x t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz L.lipschitzWith x₀
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 1) ^ 2
  have hVcont : Continuous V := (continuous_norm.pow 2).div_const 2
  have hWcont : Continuous W := (PiLp.continuous_apply 2 _ 1).pow 2
  have hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (-W (x t)) (Ici t) t := fun t _ ↦ by
    refine ((hasDerivWithinAt_norm_sq (hxDeriv t).hasDerivWithinAt).div_const 2).congr_deriv ?_
    have hinner : ⟪x t, L (x t)⟫ = -(x t 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [L, fLin]; ring
    simp [W, hinner]; ring
  have hbdd : Bornology.IsBounded {y : EuclideanSpace ℝ (Fin 2) | V y ≤ V (x 0)} := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * ‖x 0‖ + 1, fun u hu v hv ↦ ?_⟩
    have hnu : ‖u‖ ≤ ‖x 0‖ := le_of_sq_le_sq (by dsimp [V] at hu; linarith) (norm_nonneg _)
    have hnv : ‖v‖ ≤ ‖x 0‖ := le_of_sq_le_sq (by dsimp [V] at hv; linarith) (norm_nonneg _)
    exact (dist_le_norm_add_norm u v).trans (by linarith)
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 _ 1 }
  have hinv : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2), (∀ t ≥ 0, HasDerivAt z (L (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y | V y ≤ V (x 0) ∧ W y = 0}) → ∀ t ≥ 0, z t = 0 := by
    intro z hz_d hz_in t ht
    have hz1 : ∀ s ≥ 0, z s 1 = 0 := fun s hs ↦ sq_eq_zero_iff.mp (hz_in s hs).2
    have hz_cont : ContinuousOn z (Ici 0) := fun s hs ↦ (hz_d s hs).continuousAt.continuousWithinAt
    have hz0 : ∀ s > 0, z s 0 = 0 := fun s hs ↦ by
      have hconst : HasDerivAt (proj1 ∘ z) 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hs) fun r hr ↦ hz1 r hr.le)
      have hproj : HasDerivAt (proj1 ∘ z) (proj1 (L (z s))) s :=
        proj1.hasFDerivAt.comp_hasDerivAt s (hz_d s hs.le)
      have heq : 0 = -(z s 0) - z s 1 := by
        have hu : (0 : ℝ) = (L (z s)) 1 := hconst.unique hproj
        simpa [L, fLin] using hu
      rw [hz1 s hs.le, sub_zero] at heq; linarith
    have hz0_all : ∀ s ≥ 0, z s 0 = 0 := fun s hs ↦ by
      rcases hs.eq_or_lt with rfl | hs_pos
      · have htend : Tendsto (fun r ↦ z r 0) (𝓝[>] 0) (𝓝 (z 0 0)) :=
          (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp
            ((hz_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 (fun _ (hr : 0 < _) ↦ hr.le)))
        exact tendsto_nhds_unique htend
          (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hz0 r hr).symm))
      · exact hz0 s hs_pos
    ext i; fin_cases i; exacts [hz0_all t ht, hz1 t ht]
  exact ⟨L, x, hx0, hxDeriv,
    tendsto_of_lasalle_of_isBounded L.continuous (fun t _ ↦ hxDeriv t) hVcont hbdd hWcont
      (fun y ↦ sq_nonneg _) hVd (fun _ _ ↦ le_rfl) hinv⟩

/-- **Riccati non-vacuity witness**: on `[0, 1/4]`, `p t = exp t` and `e t = exp t - 1` satisfy the
Riccati comparison hypotheses with `a = 1`, `b = 1`, `ζ = 1`, yielding `0 < ‖p t‖` and
`‖e t‖ < ‖p t‖`. -/
theorem riccatiComparison_active_witness :
    (1 / 4 : ℝ) < riccatiThresholdTau 1 1 1 ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 < ‖Real.exp t‖ ∧ ‖Real.exp t - 1‖ < 1 * ‖Real.exp t‖ := by
  have htau : (1 / 4 : ℝ) < riccatiThresholdTau 1 1 1 := by
    rw [riccatiThresholdTau_def, inv_one, one_mul]
    have hexp : Real.exp (1 / 4 : ℝ) < 1 + 1 * 1 / (1 + 1 * (1 + 1)) := by
      have h1 := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)
      norm_num at h1 ⊢; exact h1
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  refine ⟨htau, fun t ht ↦ ?_⟩
  exact norm_lt_mul_of_lt_riccatiThresholdTau (t₀ := 0) (Δ := 1 / 4) (a := 1) (b := 1) (ζ := 1)
    zero_lt_one zero_le_one zero_lt_one (by norm_num) htau Real.continuous_exp.continuousOn
    (Real.continuous_exp.sub continuous_const).continuousOn
    (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
    (fun s _ ↦ ((Real.hasDerivAt_exp s).sub_const 1).hasDerivWithinAt)
    (by simp) (by positivity) (fun s _ ↦ NormedSpace.normTangentPos_le_norm _ _)
    (fun s _ ↦ by dsimp; linarith [abs_nonneg (Real.exp s), abs_nonneg (Real.exp s - 1)])
    ⟨ht.1, by linarith [ht.2]⟩

/-- **Zeno-free finite-gap witness and Zeno counterexample**: alternating unit-step times
`t k = k` between two agents diverge to `+∞`, whereas `1 - 1 / (k + 1)` is strictly increasing in
`[0, 1)` when positive per-agent dwell gaps fail. -/
theorem zenoFree_finite_gap_witness :
    Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop ∧
      (StrictMono (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) ∧
        ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 1)) ∈ Ico (0 : ℝ) 1) := by
  refine ⟨tendsto_atTop_of_finite_agent_gap (τ := fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    Nat.mono_cast (owner := fun k ↦ ⟨k % 2, Nat.mod_lt _ (by decide)⟩) (fun k₁ k₂ hlt heq ↦ ?_),
    fun k₁ k₂ hlt ↦ ?_, fun k ↦ ?_⟩
  · have hmod : (k₁ % 2 : ℕ) = k₂ % 2 := Fin.val_eq_of_eq heq
    have : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast (show k₁ + 2 ≤ k₂ by omega)
    linarith
  · have hk : (k₁ : ℝ) + 1 < (k₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hlt
    linarith [div_lt_div_of_pos_left zero_lt_one (by positivity : (0 : ℝ) < (k₁ : ℝ) + 1) hk]
  · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hpos.le
    exact ⟨by linarith, by linarith [div_pos zero_lt_one hpos]⟩

/-- **Negative sharpness witness**: `V t = 1` satisfies `V' t ≤ 0` without a negative decay rate
and fails exponential decay; `V t = t ^ 2` satisfies `V 0 ≤ 0` and `∀ t ≥ 0, V t ≤ 0 → V' t ≤ 0`
yet is not antitone on `[0, ∞)` (showing strict `V a < B` is needed in the barrier bound). -/
theorem not_exp_decay_without_neg_rate :
    (¬ ∀ t ≥ (0 : ℝ), (1 : ℝ) ≤ 1 * Real.exp (-1 * t)) ∧
      ((∀ t ≥ (0 : ℝ), t ^ 2 ≤ 0 → 2 * t ≤ 0) ∧
        ¬ AntitoneOn (fun t : ℝ ↦ t ^ 2) (Ici 0)) := by
  refine ⟨fun h ↦ ?_, fun t _ hle ↦ by nlinarith [sq_nonneg t], fun hanti ↦ ?_⟩
  · have h1 := h 1 zero_le_one; norm_num at h1
  · have h1 := hanti zero_le_one (by norm_num : (0 : ℝ) ≤ 2) (by norm_num); norm_num at h1

end Witnesses

end ODE
