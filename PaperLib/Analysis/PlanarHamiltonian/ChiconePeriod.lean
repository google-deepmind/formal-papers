/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Quadrature

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chicone's Monotonicity Criterion for Hamiltonian Period Functions

Theory of Chicone's criterion (Chicone 1987, *J. Differential Equations* 69,
310–321) for strict monotonicity of the period function of a scalar Hamiltonian system
`(1 / 2) * (v') ^ 2 + W v = E` around a nondegenerate center `v₀`.

## Main declarations

* **Chicone rational invariants**: `ODE.chiconeAux`, `ODE.chiconeAuxDeriv`,
  `ODE.chiconeAuxDerivExt`, `ODE.chiconeNumerator`, `ODE.hasDerivAt_chiconeAux`,
  `ODE.hasDerivAt_chiconeAuxDeriv`, `ODE.tendsto_chiconeAux_center`,
  `ODE.tendsto_chiconeAuxDeriv_center`, `ODE.strictMonoOn_chiconeAuxDerivExt`.
* **Signed square-root coordinate & inverse**: `ODE.chiconeCoord`, `ODE.chiconeCoordDeriv`,
  `ODE.chiconeInv`, `ODE.chiconeInvDeriv`, `ODE.chiconeInvSecondDeriv`, `ODE.IsHamiltonianWell`,
  `ODE.chiconeInv_mem_Ioo`, `ODE.chiconeInv_sq`, `ODE.strictMonoOn_chiconeInv`,
  `ODE.hasDerivAt_chiconeInv`, `ODE.hasDerivAt_chiconeInvDeriv`,
  `ODE.strictMonoOn_chiconeInvSecondDeriv`, `ODE.strictAntiOn_chiconeInvSecondDeriv`.
* **Hamiltonian period & Chicone's theorem**: `ODE.hamiltonianPeriod`,
  `ODE.hamiltonianPeriod_eq_two_mul_quadratureTime`, `ODE.hamiltonianPeriod_eq_integral_deriv`,
  `ODE.tendsto_hamiltonianPeriod_zero`, `ODE.chiconePeriodDeriv`, `ODE.chicone_hasDerivAt_pos`,
  `ODE.chicone_strictMonoOn`, `ODE.chicone_hasDerivAt_neg`, `ODE.chicone_strictAntiOn`,
  `ODE.chicone_hasDerivAt_pos_shifted`, `ODE.chicone_strictMonoOn_shifted`.
* **Non-vacuity & sharpness witnesses**: `ODE.chiconeNumerator_harmonicOscillator`,
  `ODE.hamiltonianPeriod_harmonicOscillator`, `ODE.chiconeNumerator_pendulum_pos`,
  `ODE.pendulum_period_hasDerivAt_pos`, `ODE.pendulum_period_strictMonoOn`,
  `ODE.chiconeNumerator_quartic_neg`, `ODE.quartic_period_strictAntiOn`.

## References

* Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi, *Tropical QFT and the
  sine-Gordon model*, arXiv:2610.12653 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Section 1: Chicone's auxiliary function, derivative, numerator, and center limits -/

/-- Chicone's auxiliary function `W(v) / W'(v) ^ 2` measuring local anharmonicity of `W`. -/
noncomputable def chiconeAux (W W' : ℝ → ℝ) (v : ℝ) : ℝ := W v / (W' v) ^ 2

theorem chiconeAux_def (W W' : ℝ → ℝ) : chiconeAux W W' = fun v ↦ W v / (W' v) ^ 2 := rfl

@[simp, grind =] theorem chiconeAux_apply (W W' : ℝ → ℝ) (v : ℝ) :
    chiconeAux W W' v = W v / (W' v) ^ 2 := rfl

/-- First derivative `(W'(v) ^ 2 - 2 * W(v) * W''(v)) / W'(v) ^ 3` of `chiconeAux W W'`. -/
noncomputable def chiconeAuxDeriv (W W' W'' : ℝ → ℝ) (v : ℝ) : ℝ :=
  ((W' v) ^ 2 - 2 * W v * W'' v) / (W' v) ^ 3

theorem chiconeAuxDeriv_def (W W' W'' : ℝ → ℝ) :
    chiconeAuxDeriv W W' W'' = fun v ↦ ((W' v) ^ 2 - 2 * W v * W'' v) / (W' v) ^ 3 := rfl

@[simp, grind =] theorem chiconeAuxDeriv_apply (W W' W'' : ℝ → ℝ) (v : ℝ) :
    chiconeAuxDeriv W W' W'' v = ((W' v) ^ 2 - 2 * W v * W'' v) / (W' v) ^ 3 := rfl

/-- Continuous extension of `chiconeAuxDeriv` across a nondegenerate center `v₀`. -/
noncomputable def chiconeAuxDerivExt (W W' W'' W''' : ℝ → ℝ) (v₀ v : ℝ) : ℝ :=
  if v = v₀ then -W''' v₀ / (3 * (W'' v₀) ^ 2) else chiconeAuxDeriv W W' W'' v

theorem chiconeAuxDerivExt_def (W W' W'' W''' : ℝ → ℝ) (v₀ : ℝ) :
    chiconeAuxDerivExt W W' W'' W''' v₀ =
      fun v ↦ if v = v₀ then -W''' v₀ / (3 * (W'' v₀) ^ 2) else chiconeAuxDeriv W W' W'' v := rfl

@[simp, grind =] theorem chiconeAuxDerivExt_apply (W W' W'' W''' : ℝ → ℝ) (v₀ v : ℝ) :
    chiconeAuxDerivExt W W' W'' W''' v₀ v =
      if v = v₀ then -W''' v₀ / (3 * (W'' v₀) ^ 2) else chiconeAuxDeriv W W' W'' v := rfl

/-- Chicone's third-order numerator
`N(v) = 6 * W(v) * W''(v) ^ 2 - 3 * W'(v) ^ 2 * W''(v) - 2 * W(v) * W'(v) * W'''(v)`. -/
def chiconeNumerator (W W' W'' W''' : ℝ → ℝ) (v : ℝ) : ℝ :=
  6 * W v * (W'' v) ^ 2 - 3 * (W' v) ^ 2 * W'' v - 2 * W v * W' v * W''' v

theorem chiconeNumerator_def (W W' W'' W''' : ℝ → ℝ) :
    chiconeNumerator W W' W'' W''' =
      fun v ↦ 6 * W v * (W'' v) ^ 2 - 3 * (W' v) ^ 2 * W'' v - 2 * W v * W' v * W''' v := rfl

@[simp, grind =] theorem chiconeNumerator_apply (W W' W'' W''' : ℝ → ℝ) (v : ℝ) :
    chiconeNumerator W W' W'' W''' v =
      6 * W v * (W'' v) ^ 2 - 3 * (W' v) ^ 2 * W'' v - 2 * W v * W' v * W''' v := rfl

/-- Quotient-rule identity `(W / (W') ^ 2)' = chiconeAuxDeriv W W' W''` wherever `W' v ≠ 0`. -/
theorem hasDerivAt_chiconeAux {W W' W'' : ℝ → ℝ} {v : ℝ}
    (hW : HasDerivAt W (W' v) v) (hW' : HasDerivAt W' (W'' v) v) (hne : W' v ≠ 0) :
    HasDerivAt (chiconeAux W W') (chiconeAuxDeriv W W' W'' v) v :=
  (hW.fun_div (hW'.fun_pow 2) (pow_ne_zero 2 hne)).congr_deriv
    (by rw [chiconeAuxDeriv_apply]; field_simp [hne]; ring)

/-- Differentiation identity `(chiconeAuxDeriv W W' W'')' = chiconeNumerator / (W') ^ 4` wherever
`W' v ≠ 0`. -/
theorem hasDerivAt_chiconeAuxDeriv {W W' W'' W''' : ℝ → ℝ} {v : ℝ}
    (hW : HasDerivAt W (W' v) v) (hW' : HasDerivAt W' (W'' v) v)
    (hW'' : HasDerivAt W'' (W''' v) v) (hne : W' v ≠ 0) :
    HasDerivAt (chiconeAuxDeriv W W' W'') (chiconeNumerator W W' W'' W''' v / (W' v) ^ 4) v := by
  have hnum := ((hW'.fun_pow 2).fun_sub ((hW.const_mul 2).fun_mul hW'')).congr_deriv
    (show 2 * W' v ^ (2 - 1) * W'' v - (2 * W' v * W'' v + 2 * W v * W''' v) =
      -2 * W v * W''' v by ring)
  have hden := (hW'.fun_pow 3).congr_deriv
    (show 3 * W' v ^ (3 - 1) * W'' v = 3 * (W' v) ^ 2 * W'' v by ring)
  exact (hnum.fun_div hden (pow_ne_zero 3 hne)).congr_deriv
    (by rw [chiconeNumerator_apply]; field_simp [hne]; ring)

private lemma tendsto_deriv_div_sub_center {W' W'' : ℝ → ℝ} {v₀ : ℝ}
    (hW'0 : W' v₀ = 0) (hW'v₀ : HasDerivAt W' (W'' v₀) v₀) :
    Tendsto (fun v ↦ W' v / (v - v₀)) (𝓝[≠] v₀) (𝓝 (W'' v₀)) :=
  (hasDerivAt_iff_tendsto_slope.mp hW'v₀).congr fun _ ↦ by rw [slope_def_field, hW'0, sub_zero]

private lemma tendsto_pot_div_sq_center {W W' W'' : ℝ → ℝ} {v₀ : ℝ}
    (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ᶠ v in 𝓝 v₀, HasDerivAt W (W' v) v) (hW'v₀ : HasDerivAt W' (W'' v₀) v₀) :
    Tendsto (fun v ↦ W v / (v - v₀) ^ 2) (𝓝[≠] v₀) (𝓝 (W'' v₀ / 2)) := by
  have hg : ∀ᶠ v in 𝓝[≠] v₀, HasDerivAt (fun x ↦ (x - v₀) ^ 2) (2 * (v - v₀)) v :=
    Eventually.of_forall fun v ↦
      (((hasDerivAt_id v).sub_const v₀).fun_pow 2).congr_deriv (by dsimp only [id_eq]; ring)
  have hg' : ∀ᶠ v in 𝓝[≠] v₀, 2 * (v - v₀) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with v (hv : v ≠ v₀)
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hv)
  have hslope : Tendsto (fun v ↦ W' v / (2 * (v - v₀))) (𝓝[≠] v₀) (𝓝 (W'' v₀ / 2)) := by
    have h := (tendsto_deriv_div_sub_center hW'0 hW'v₀).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * W'' v₀ = W'' v₀ / 2 by ring] at h
    exact h.congr fun v ↦ by rw [one_div, inv_mul_eq_div, div_div, mul_comm 2]
  refine HasDerivAt.lhopital_zero_nhdsNE (hW.filter_mono nhdsWithin_le_nhds) hg hg'
    (by simpa [hW0] using hW.self_of_nhds.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := {v₀}ᶜ))) ?_ hslope
  have hc : Continuous (fun x : ℝ ↦ (x - v₀) ^ 2) := (continuous_id.sub continuous_const).pow 2
  simpa only [sub_self, zero_pow two_ne_zero] using
    (hc.tendsto v₀).mono_left (nhdsWithin_le_nhds (s := {v₀}ᶜ))

/-- Center limit of Chicone's auxiliary function: `W(v) / W'(v) ^ 2 → 1 / (2 * W'' v₀)`. -/
theorem tendsto_chiconeAux_center {W W' W'' : ℝ → ℝ} {v₀ : ℝ}
    (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0) (hW''0 : W'' v₀ ≠ 0)
    (hW : ∀ᶠ v in 𝓝 v₀, HasDerivAt W (W' v) v) (hW'v₀ : HasDerivAt W' (W'' v₀) v₀) :
    Tendsto (chiconeAux W W') (𝓝[≠] v₀) (𝓝 (1 / (2 * W'' v₀))) := by
  have hdiv := (tendsto_pot_div_sq_center hW0 hW'0 hW hW'v₀).div
    ((tendsto_deriv_div_sub_center hW'0 hW'v₀).pow 2) (pow_ne_zero 2 hW''0)
  rw [← show (W'' v₀ / 2) / (W'' v₀) ^ 2 = 1 / (2 * W'' v₀) by field_simp [hW''0]]
  refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with v (hv : v ≠ v₀)
  dsimp only [Pi.div_apply]; rw [chiconeAux_apply, div_pow]; field_simp [sub_ne_zero.mpr hv]

/-- Center limit of `chiconeAuxDeriv`: `chiconeAuxDeriv W W' W'' v → -W''' v₀ / (3 * W'' v₀ ^ 2)`.
-/
theorem tendsto_chiconeAuxDeriv_center {W W' W'' W''' : ℝ → ℝ} {v₀ : ℝ}
    (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0) (hW''0 : W'' v₀ ≠ 0)
    (hW : ∀ᶠ v in 𝓝 v₀, HasDerivAt W (W' v) v) (hW' : ∀ᶠ v in 𝓝 v₀, HasDerivAt W' (W'' v) v)
    (hW'' : ∀ᶠ v in 𝓝 v₀, HasDerivAt W'' (W''' v) v) (hW'''_cont : ContinuousAt W''' v₀) :
    Tendsto (chiconeAuxDeriv W W' W'') (𝓝[≠] v₀) (𝓝 (-W''' v₀ / (3 * (W'' v₀) ^ 2))) := by
  let num : ℝ → ℝ := fun v ↦ (W' v) ^ 2 - 2 * W v * W'' v
  let den : ℝ → ℝ := fun v ↦ (W' v) ^ 3
  let num' : ℝ → ℝ := fun v ↦ -2 * W v * W''' v
  let den' : ℝ → ℝ := fun v ↦ 3 * (W' v) ^ 2 * W'' v
  have hW'v₀ := hW'.self_of_nhds; have hW''v₀ := hW''.self_of_nhds
  have hnf : ∀ᶠ v in 𝓝[≠] v₀, HasDerivAt num (num' v) v := by
    filter_upwards [(hW.and (hW'.and hW'')).filter_mono nhdsWithin_le_nhds] with v ⟨h1, h2, h3⟩
    exact ((h2.fun_pow 2).fun_sub ((h1.const_mul 2).fun_mul h3)).congr_deriv (by dsimp [num']; ring)
  have hdg : ∀ᶠ v in 𝓝[≠] v₀, HasDerivAt den (den' v) v := by
    filter_upwards [hW'.filter_mono nhdsWithin_le_nhds] with v h2
    exact (h2.fun_pow 3).congr_deriv (by dsimp [den'])
  have hden'_ne : ∀ᶠ v in 𝓝[≠] v₀, den' v ≠ 0 := by
    filter_upwards [(tendsto_deriv_div_sub_center hW'0 hW'v₀).eventually_ne hW''0,
      (hW''v₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hW''0] with v h1 h2
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 fun h0 ↦ h1 (by simp [h0]))) h2
  have hlim : Tendsto (fun v ↦ num' v / den' v) (𝓝[≠] v₀)
      (𝓝 (-W''' v₀ / (3 * (W'' v₀) ^ 2))) := by
    have hp := ((tendsto_pot_div_sq_center hW0 hW'0 hW hW'v₀).const_mul (-2)).mul
      (hW'''_cont.tendsto.mono_left nhdsWithin_le_nhds)
    have hq := (((tendsto_deriv_div_sub_center hW'0 hW'v₀).pow 2).const_mul 3).mul
      (hW''v₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hdiv := hp.div hq (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hW''0)) hW''0)
    rw [← show (-2 * (W'' v₀ / 2) * W''' v₀) / (3 * (W'' v₀) ^ 2 * W'' v₀) =
        -W''' v₀ / (3 * (W'' v₀) ^ 2) by field_simp [hW''0]]
    refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with v (hv : v ≠ v₀)
    dsimp only [Pi.div_apply, num', den']; rw [div_pow]; field_simp [sub_ne_zero.mpr hv]
  have hc_num : ContinuousAt num v₀ := (hW'v₀.continuousAt.fun_pow 2).sub
    ((continuousAt_const.mul hW.self_of_nhds.continuousAt).mul hW''v₀.continuousAt)
  exact HasDerivAt.lhopital_zero_nhdsNE hnf hdg hden'_ne
    (by simpa [num, hW0, hW'0] using hc_num.tendsto.mono_left (nhdsWithin_le_nhds (s := {v₀}ᶜ)))
    (by simpa [den, hW'0] using (hW'v₀.continuousAt.fun_pow 3).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {v₀}ᶜ))) hlim

/-! ### Section 2: Potential well hypotheses, signed square-root coordinate, and `C²` inverse -/

private lemma continuousAt_of_tendsto_nhdsNE {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto f (𝓝[≠] c) (𝓝 (f c))) : ContinuousAt f c := by
  rw [ContinuousAt, ← nhdsWithin_univ, ← compl_union_self {c}, nhdsWithin_union]
  exact h.sup (tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : x = c); rw [hx]))

private lemma hasDerivAt_of_hasDerivAt_ne_Ioo {f g : ℝ → ℝ} {a b c : ℝ}
    (hac : a < c) (hcb : c < b) (hcont : ContinuousOn f (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (g x) x)
    (htend : Tendsto g (𝓝[≠] c) (𝓝 (g c))) : HasDerivAt f (g c) c := by
  let r := min (c - a) (b - c)
  have hsub_r : Ioo (c - r) (c + r) ⊆ Ioo a b := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left (c - a) (b - c)],
      by linarith [hx.2, min_le_right (c - a) (b - c)]⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((Metric.tendsto_nhds.mp htend) ε hε)) with ⟨δ₁, hδ₁, hclose⟩
  have hr_pos : 0 < min r δ₁ := lt_min (lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb)) hδ₁
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨min r δ₁, hr_pos, fun x hx (hne : x ≠ c) ↦ ?_⟩)
  have hdist : |x - c| < min r δ₁ := by simpa [Real.dist_eq] using hx
  have hxr := abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))
  have hxδ : |x - c| < δ₁ := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc x c ⊆ Ioo (c - r) (c + r) :=
      fun u hu ↦ ⟨by linarith [hxr.1, hu.1], by linarith [hu.2]⟩
    rcases exists_hasDerivAt_eq_slope f g hlt ((hcont.mono hsub_r).mono hsub)
      (fun u hu ↦ hderiv u (hsub_r (hsub (Ioo_subset_Icc_self hu))) hu.2.ne) with ⟨ξ, hξ, hξeq⟩
    rw [show slope f c x = g ξ by
      rw [slope_def_field, hξeq]; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring]
    refine hclose ?_ hξ.2.ne; rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
    rw [abs_of_neg (sub_neg.mpr hlt)] at hxδ; linarith [hξ.1]
  · have hsub : Icc c x ⊆ Ioo (c - r) (c + r) :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hxr.2, hu.2]⟩
    rcases exists_hasDerivAt_eq_slope f g hgt ((hcont.mono hsub_r).mono hsub)
      (fun u hu ↦ hderiv u (hsub_r (hsub (Ioo_subset_Icc_self hu))) hu.1.ne') with ⟨ξ, hξ, hξeq⟩
    rw [slope_def_field, ← hξeq]; refine hclose ?_ hξ.1.ne'
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
    rw [abs_of_pos (sub_pos.mpr hgt)] at hxδ; linarith [hξ.2]

private lemma strictMonoOn_of_deriv_pos_off_center {f f' : ℝ → ℝ} {a b c : ℝ}
    (hac : a < c) (hcb : c < b)
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, x ≠ c → 0 < f' x)
    (hlim : Tendsto f (𝓝[≠] c) (𝓝 (f c))) : StrictMonoOn f (Ioo a b) := by
  have hleft : StrictMonoOn f (Ioo a c) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a c)
      (fun x hx ↦ (hderiv x ⟨hx.1, hx.2.trans hcb⟩ hx.2.ne).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ioo] at hx; rw [(hderiv x ⟨hx.1, hx.2.trans hcb⟩ hx.2.ne).deriv]
        exact hpos x ⟨hx.1, hx.2.trans hcb⟩ hx.2.ne
  have hright : StrictMonoOn f (Ioo c b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo c b)
      (fun x hx ↦ (hderiv x ⟨hac.trans hx.1, hx.2⟩ hx.1.ne').continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ioo] at hx; rw [(hderiv x ⟨hac.trans hx.1, hx.2⟩ hx.1.ne').deriv]
        exact hpos x ⟨hac.trans hx.1, hx.2⟩ hx.1.ne'
  have hlim_l : Tendsto f (𝓝[<] c) (𝓝 (f c)) :=
    hlim.mono_left (nhdsWithin_mono c fun _ hx ↦ (mem_Iio.mp hx).ne)
  have hlim_r : Tendsto f (𝓝[>] c) (𝓝 (f c)) :=
    hlim.mono_left (nhdsWithin_mono c fun _ hx ↦ (mem_Ioi.mp hx).ne')
  have hlt_c : ∀ x ∈ Ioo a c, f x < f c := fun x ⟨hx1, hx2⟩ ↦ by
    have hm : (x + c) / 2 ∈ Ioo a c := ⟨by linarith, by linarith⟩
    refine (hleft ⟨hx1, hx2⟩ hm (by linarith)).trans_le (ge_of_tendsto hlim_l ?_)
    filter_upwards [Ioo_mem_nhdsLT hm.2] with t ht
    exact (hleft hm ⟨hm.1.trans ht.1, ht.2⟩ ht.1).le
  have hgt_c : ∀ y ∈ Ioo c b, f c < f y := fun y ⟨hy1, hy2⟩ ↦ by
    have hm : (c + y) / 2 ∈ Ioo c b := ⟨by linarith, by linarith⟩
    refine (le_of_tendsto hlim_r ?_).trans_lt (hright hm ⟨hy1, hy2⟩ (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hm.1] with t ht
    exact (hright ⟨ht.1, ht.2.trans hm.2⟩ hm ht.2).le
  intro x hx y hy hxy
  rcases lt_trichotomy x c with hxc | rfl | hxc
  · rcases lt_trichotomy y c with hyc | rfl | hyc
    · exact hleft ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩ hxy
    · exact hlt_c x ⟨hx.1, hxc⟩
    · exact (hlt_c x ⟨hx.1, hxc⟩).trans (hgt_c y ⟨hyc, hy.2⟩)
  · exact hgt_c y ⟨hxy, hy.2⟩
  · exact hright ⟨hxc, hx.2⟩ ⟨hxc.trans hxy, hy.2⟩ hxy

/-- Strict monotonicity of `chiconeAuxDerivExt` across `v₀` when `chiconeNumerator > 0`. -/
theorem strictMonoOn_chiconeAuxDerivExt {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0) (hW''0 : W'' v₀ ≠ 0)
    (hW : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W (W' v) v)
    (hW' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' v) v)
    (hW'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' v) v) (hW'''_cont : ContinuousAt W''' v₀)
    (hW'_ne : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → W' v ≠ 0)
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → 0 < chiconeNumerator W W' W'' W''' v) :
    StrictMonoOn (chiconeAuxDerivExt W W' W'' W''' v₀) (Ioo v_lo v_hi) := by
  refine strictMonoOn_of_deriv_pos_off_center hlo hhi
    (fun v hv hne ↦ (hasDerivAt_chiconeAuxDeriv (hW v hv) (hW' v hv) (hW'' v hv)
      (hW'_ne v hv hne)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds hne] with u hu; simp [hu]))
    (fun v hv hne ↦ div_pos (hnum v hv hne)
      (by have := sq_pos_of_ne_zero (hW'_ne v hv hne); nlinarith)) ?_
  simp only [chiconeAuxDerivExt_apply, ↓reduceIte]
  refine (tendsto_chiconeAuxDeriv_center hW0 hW'0 hW''0
    (eventually_of_mem (Ioo_mem_nhds hlo hhi) hW) (eventually_of_mem (Ioo_mem_nhds hlo hhi) hW')
    (eventually_of_mem (Ioo_mem_nhds hlo hhi) hW'') hW'''_cont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ v₀); simp [hx]

/-- Hypothesis bundle for a `C³` scalar Hamiltonian potential well on `(v_lo, v_hi)` with a
nondegenerate center at `v₀ ∈ (v_lo, v_hi)` trapping periodic orbits up to energy `E_max > 0`. -/
structure IsHamiltonianWell (W W' W'' W''' : ℝ → ℝ) (v_lo v_hi v₀ E_max : ℝ) : Prop where
  v_lo_lt : v_lo < v₀
  v₀_lt : v₀ < v_hi
  E_max_pos : 0 < E_max
  pot_center : W v₀ = 0
  deriv1_center : W' v₀ = 0
  deriv2_center_pos : 0 < W'' v₀
  hasDerivAt_pot : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W (W' v) v
  hasDerivAt_deriv1 : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' v) v
  hasDerivAt_deriv2 : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' v) v
  continuousOn_deriv3 : ContinuousOn W''' (Ioo v_lo v_hi)
  deriv1_neg : ∀ v ∈ Ioo v_lo v₀, W' v < 0
  deriv1_pos : ∀ v ∈ Ioo v₀ v_hi, 0 < W' v
  exists_left_turning : ∀ E ∈ Ioo 0 E_max, ∃ y ∈ Ioo v_lo v₀, W y = E
  exists_right_turning : ∀ E ∈ Ioo 0 E_max, ∃ z ∈ Ioo v₀ v_hi, W z = E

theorem isHamiltonianWell_iff {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ} :
    IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max ↔
      v_lo < v₀ ∧ v₀ < v_hi ∧ 0 < E_max ∧ W v₀ = 0 ∧ W' v₀ = 0 ∧ 0 < W'' v₀ ∧
      (∀ v ∈ Ioo v_lo v_hi, HasDerivAt W (W' v) v) ∧
      (∀ v ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' v) v) ∧
      (∀ v ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' v) v) ∧ ContinuousOn W''' (Ioo v_lo v_hi) ∧
      (∀ v ∈ Ioo v_lo v₀, W' v < 0) ∧ (∀ v ∈ Ioo v₀ v_hi, 0 < W' v) ∧
      (∀ E ∈ Ioo 0 E_max, ∃ y ∈ Ioo v_lo v₀, W y = E) ∧
      (∀ E ∈ Ioo 0 E_max, ∃ z ∈ Ioo v₀ v_hi, W z = E) :=
  ⟨fun h ↦ ⟨h.v_lo_lt, h.v₀_lt, h.E_max_pos, h.pot_center, h.deriv1_center, h.deriv2_center_pos,
    h.hasDerivAt_pot, h.hasDerivAt_deriv1, h.hasDerivAt_deriv2, h.continuousOn_deriv3, h.deriv1_neg,
      h.deriv1_pos, h.exists_left_turning, h.exists_right_turning⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

/-- Chicone's signed square-root coordinate `u(v) = sgn(v - v₀) * √(W v)`. -/
noncomputable def chiconeCoord (W : ℝ → ℝ) (v₀ v : ℝ) : ℝ :=
  if v < v₀ then -Real.sqrt (W v) else Real.sqrt (W v)

theorem chiconeCoord_def (W : ℝ → ℝ) (v₀ : ℝ) :
    chiconeCoord W v₀ = fun v ↦ if v < v₀ then -Real.sqrt (W v) else Real.sqrt (W v) := rfl

@[simp, grind =] theorem chiconeCoord_apply (W : ℝ → ℝ) (v₀ v : ℝ) :
    chiconeCoord W v₀ v = if v < v₀ then -Real.sqrt (W v) else Real.sqrt (W v) := rfl

/-- First derivative of `chiconeCoord`: `W'(v) / (2 * u(v))` for `v ≠ v₀` and `√(W''(v₀) / 2)`
at `v = v₀`. -/
noncomputable def chiconeCoordDeriv (W W' W'' : ℝ → ℝ) (v₀ v : ℝ) : ℝ :=
  if v = v₀ then Real.sqrt (W'' v₀ / 2) else W' v / (2 * chiconeCoord W v₀ v)

theorem chiconeCoordDeriv_def (W W' W'' : ℝ → ℝ) (v₀ : ℝ) :
    chiconeCoordDeriv W W' W'' v₀ =
      fun v ↦ if v = v₀ then Real.sqrt (W'' v₀ / 2) else W' v / (2 * chiconeCoord W v₀ v) := rfl

@[simp, grind =] theorem chiconeCoordDeriv_apply (W W' W'' : ℝ → ℝ) (v₀ v : ℝ) :
    chiconeCoordDeriv W W' W'' v₀ v =
      if v = v₀ then Real.sqrt (W'' v₀ / 2) else W' v / (2 * chiconeCoord W v₀ v) := rfl

/-- Inverse `g : ℝ → ℝ` of `chiconeCoord W v₀` on `(v_lo, v_hi)`, mapping `u ∈ (-√E_max, √E_max)`
to the unique `v ∈ (v_lo, v_hi)` with `chiconeCoord W v₀ v = u` (so `W(g u) = u ^ 2`). -/
noncomputable def chiconeInv (W : ℝ → ℝ) (v_lo v_hi v₀ u : ℝ) : ℝ := by
  classical
  exact if h : ∃ v ∈ Ioo v_lo v_hi, chiconeCoord W v₀ v = u then Classical.choose h else v₀

theorem chiconeInv_def (W : ℝ → ℝ) (v_lo v_hi v₀ u : ℝ)
    [Decidable (∃ v ∈ Ioo v_lo v_hi, chiconeCoord W v₀ v = u)] :
    chiconeInv W v_lo v_hi v₀ u =
      if h : ∃ v ∈ Ioo v_lo v_hi, chiconeCoord W v₀ v = u then Classical.choose h else v₀ := by
  dsimp only [chiconeInv]; convert rfl

/-- Explicit first derivative `g'(u)` of `chiconeInv`: `2 * u / W'(g u)` for `u ≠ 0` and
`√(2 / W''(v₀))` at `u = 0`. -/
noncomputable def chiconeInvDeriv (W W' W'' : ℝ → ℝ) (v_lo v_hi v₀ u : ℝ) : ℝ :=
  if u = 0 then Real.sqrt (2 / W'' v₀) else 2 * u / W' (chiconeInv W v_lo v_hi v₀ u)

theorem chiconeInvDeriv_def (W W' W'' : ℝ → ℝ) (v_lo v_hi v₀ : ℝ) :
    chiconeInvDeriv W W' W'' v_lo v_hi v₀ =
      fun u ↦ if u = 0 then Real.sqrt (2 / W'' v₀) else 2 * u / W' (chiconeInv W v_lo v_hi v₀ u) :=
  rfl

@[simp, grind =] theorem chiconeInvDeriv_apply (W W' W'' : ℝ → ℝ) (v_lo v_hi v₀ u : ℝ) :
    chiconeInvDeriv W W' W'' v_lo v_hi v₀ u =
      if u = 0 then Real.sqrt (2 / W'' v₀) else 2 * u / W' (chiconeInv W v_lo v_hi v₀ u) := rfl

/-- Explicit second derivative `g''(u) = 2 * chiconeAuxDerivExt W W' W'' W''' v₀ (g u)`. -/
noncomputable def chiconeInvSecondDeriv (W W' W'' W''' : ℝ → ℝ) (v_lo v_hi v₀ u : ℝ) : ℝ :=
  2 * chiconeAuxDerivExt W W' W'' W''' v₀ (chiconeInv W v_lo v_hi v₀ u)

theorem chiconeInvSecondDeriv_def (W W' W'' W''' : ℝ → ℝ) (v_lo v_hi v₀ : ℝ) :
    chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ = fun u ↦
      2 * chiconeAuxDerivExt W W' W'' W''' v₀ (chiconeInv W v_lo v_hi v₀ u) := rfl

@[simp, grind =] theorem chiconeInvSecondDeriv_apply
    (W W' W'' W''' : ℝ → ℝ) (v_lo v_hi v₀ u : ℝ) :
    chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ u =
      2 * chiconeAuxDerivExt W W' W'' W''' v₀ (chiconeInv W v_lo v_hi v₀ u) := rfl

section WellProperties
variable {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
  (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max)
include hw

theorem IsHamiltonianWell.continuousOn_pot : ContinuousOn W (Ioo v_lo v_hi) :=
  fun v hv ↦ (hw.hasDerivAt_pot v hv).continuousAt.continuousWithinAt

theorem IsHamiltonianWell.strictAntiOn_left : StrictAntiOn W (Ioc v_lo v₀) :=
  strictAntiOn_of_deriv_neg (convex_Ioc v_lo v₀)
    (hw.continuousOn_pot.mono fun _ hv ↦ ⟨hv.1, hv.2.trans_lt hw.v₀_lt⟩) fun v hv ↦ by
      rw [interior_Ioc] at hv
      rw [(hw.hasDerivAt_pot v ⟨hv.1, hv.2.trans hw.v₀_lt⟩).deriv]; exact hw.deriv1_neg v hv

theorem IsHamiltonianWell.strictMonoOn_right : StrictMonoOn W (Ico v₀ v_hi) :=
  strictMonoOn_of_deriv_pos (convex_Ico v₀ v_hi)
    (hw.continuousOn_pot.mono fun _ hv ↦ ⟨hw.v_lo_lt.trans_le hv.1, hv.2⟩) fun v hv ↦ by
      rw [interior_Ico] at hv
      rw [(hw.hasDerivAt_pot v ⟨hw.v_lo_lt.trans hv.1, hv.2⟩).deriv]; exact hw.deriv1_pos v hv

theorem IsHamiltonianWell.pot_pos_of_ne {v : ℝ} (hv : v ∈ Ioo v_lo v_hi) (hne : v ≠ v₀) :
    0 < W v := by
  rw [← hw.pot_center]
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hw.strictAntiOn_left ⟨hv.1, h.le⟩ ⟨hw.v_lo_lt, le_rfl⟩ h)
    (fun h ↦ hw.strictMonoOn_right ⟨le_rfl, hw.v₀_lt⟩ ⟨h.le, hv.2⟩ h)

theorem IsHamiltonianWell.pot_nonneg {v : ℝ} (hv : v ∈ Ioo v_lo v_hi) : 0 ≤ W v :=
  (eq_or_ne v v₀).elim (fun h ↦ (h ▸ hw.pot_center).symm.le) (fun h ↦ (hw.pot_pos_of_ne hv h).le)

theorem IsHamiltonianWell.deriv1_ne_zero {v : ℝ} (hv : v ∈ Ioo v_lo v_hi) (hne : v ≠ v₀) :
    W' v ≠ 0 :=
  (lt_or_gt_of_ne hne).elim (fun h ↦ (hw.deriv1_neg v ⟨hv.1, h⟩).ne)
    (fun h ↦ (hw.deriv1_pos v ⟨h, hv.2⟩).ne')

private lemma IsHamiltonianWell.tendsto_auxDeriv_center :
    Tendsto (chiconeAuxDeriv W W' W'') (𝓝[≠] v₀) (𝓝 (-W''' v₀ / (3 * (W'' v₀) ^ 2))) :=
  tendsto_chiconeAuxDeriv_center hw.pot_center hw.deriv1_center hw.deriv2_center_pos.ne'
    (eventually_of_mem (Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt) hw.hasDerivAt_pot)
    (eventually_of_mem (Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt) hw.hasDerivAt_deriv1)
    (eventually_of_mem (Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt) hw.hasDerivAt_deriv2)
    (hw.continuousOn_deriv3.continuousAt (Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt))

theorem chiconeCoord_center : chiconeCoord W v₀ v₀ = 0 := by simp [hw.pot_center]

theorem chiconeCoord_sq {v : ℝ} (hv : v ∈ Ioo v_lo v_hi) : (chiconeCoord W v₀ v) ^ 2 = W v := by
  rw [chiconeCoord_apply]; split_ifs <;> simp [Real.sq_sqrt (hw.pot_nonneg hv)]

theorem strictMonoOn_chiconeCoord : StrictMonoOn (chiconeCoord W v₀) (Ioo v_lo v_hi) := by
  have hneg : ∀ {v}, v ∈ Ioo v_lo v₀ → chiconeCoord W v₀ v < 0 := fun hv ↦ by
    simp only [chiconeCoord_apply, hv.2, ↓reduceIte]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (hw.pot_pos_of_ne ⟨hv.1, hv.2.trans hw.v₀_lt⟩ hv.2.ne))
  have hpos : ∀ {v}, v ∈ Ioo v₀ v_hi → 0 < chiconeCoord W v₀ v := fun hv ↦ by
    simp only [chiconeCoord_apply, hv.1.not_gt, ↓reduceIte]
    exact Real.sqrt_pos.mpr (hw.pot_pos_of_ne ⟨hw.v_lo_lt.trans hv.1, hv.2⟩ hv.1.ne')
  intro x hx y hy hxy; rcases lt_trichotomy x v₀ with hxv | rfl | hxv
  · rcases lt_trichotomy y v₀ with hyv | rfl | hyv
    · simp only [chiconeCoord_apply, hxv, hyv, ↓reduceIte, neg_lt_neg_iff]
      exact Real.sqrt_lt_sqrt (hw.pot_nonneg hy)
        (hw.strictAntiOn_left ⟨hx.1, hxv.le⟩ ⟨hy.1, hyv.le⟩ hxy)
    · rw [chiconeCoord_center hw]; exact hneg ⟨hx.1, hxv⟩
    · exact (hneg ⟨hx.1, hxv⟩).trans (hpos ⟨hyv, hy.2⟩)
  · rw [chiconeCoord_center hw]; exact hpos ⟨hxy, hy.2⟩
  · simp only [chiconeCoord_apply, hxv.not_gt, (hxv.trans hxy).not_gt, ↓reduceIte]
    exact Real.sqrt_lt_sqrt (hw.pot_nonneg hx)
      (hw.strictMonoOn_right ⟨hxv.le, hx.2⟩ ⟨(hxv.trans hxy).le, hy.2⟩ hxy)

theorem continuousOn_chiconeCoord : ContinuousOn (chiconeCoord W v₀) (Ioo v_lo v_hi) := by
  intro v hv; rcases lt_trichotomy v v₀ with hlt | rfl | hgt
  · refine (((hw.hasDerivAt_pot v hv).continuousAt.sqrt.neg).congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hlt] with x (hx : x < v₀); simp [chiconeCoord_apply, hx]
  · rw [ContinuousWithinAt, chiconeCoord_center hw]
    have hlim : Tendsto (fun x ↦ Real.sqrt (W x)) (𝓝 v) (𝓝 0) := by
      simpa [hw.pot_center] using (hw.hasDerivAt_pot v hv).continuousAt.sqrt.tendsto
    refine (tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt] with x _
    rw [Real.norm_eq_abs, chiconeCoord_apply]
    split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  · refine (((hw.hasDerivAt_pot v hv).continuousAt.sqrt).congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hgt] with x (hx : v₀ < x); simp [chiconeCoord_apply, hx.not_gt]

private lemma tendsto_chiconeCoordDeriv_center :
    Tendsto (chiconeCoordDeriv W W' W'' v₀) (𝓝[≠] v₀) (𝓝 (Real.sqrt (W'' v₀ / 2))) := by
  have hW'v₀ := hw.hasDerivAt_deriv1 v₀ ⟨hw.v_lo_lt, hw.v₀_lt⟩
  have hsl2 := (tendsto_pot_div_sq_center hw.pot_center hw.deriv1_center
    (eventually_of_mem (Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt) hw.hasDerivAt_pot) hW'v₀).sqrt
  have hpos2 : 0 < Real.sqrt (W'' v₀ / 2) :=
    Real.sqrt_pos.mpr (div_pos hw.deriv2_center_pos two_pos)
  have hdiv := (tendsto_deriv_div_sub_center hw.deriv1_center hW'v₀).div
    (hsl2.const_mul 2) (mul_ne_zero two_ne_zero hpos2.ne')
  rw [← show W'' v₀ / (2 * Real.sqrt (W'' v₀ / 2)) = Real.sqrt (W'' v₀ / 2) by
    have hsq := Real.mul_self_sqrt (div_pos hw.deriv2_center_pos two_pos).le
    field_simp [hpos2.ne']; linarith]
  refine hdiv.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt),
    self_mem_nhdsWithin] with x hx (hne : x ≠ v₀)
  dsimp only [Pi.div_apply]
  simp only [chiconeCoordDeriv_apply, hne, ↓reduceIte, Real.sqrt_div (hw.pot_nonneg hx),
    Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : x - v₀ < 0 := sub_neg.mpr hlt
    simp only [abs_of_neg hsub, chiconeCoord_apply, hlt, ↓reduceIte]
    field_simp [hsub.ne, (Real.sqrt_pos.mpr (hw.pot_pos_of_ne hx hne)).ne']
  · have hsub : 0 < x - v₀ := sub_pos.mpr hgt
    simp only [abs_of_pos hsub, chiconeCoord_apply, hgt.not_gt, ↓reduceIte]
    field_simp [hsub.ne', (Real.sqrt_pos.mpr (hw.pot_pos_of_ne hx hne)).ne']

theorem hasDerivAt_chiconeCoord {v : ℝ} (hv : v ∈ Ioo v_lo v_hi) :
    HasDerivAt (chiconeCoord W v₀) (chiconeCoordDeriv W W' W'' v₀ v) v := by
  have hderiv_ne : ∀ x ∈ Ioo v_lo v_hi, x ≠ v₀ →
      HasDerivAt (chiconeCoord W v₀) (chiconeCoordDeriv W W' W'' v₀ x) x := fun x hx hne ↦ by
    have hsq := (hw.hasDerivAt_pot x hx).sqrt (hw.pot_pos_of_ne hx hne).ne'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine (hsq.neg.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Iio_mem_nhds hlt] with z (hz : z < v₀); simp [chiconeCoord_apply, hz]
      · simp only [chiconeCoordDeriv_apply, hne, chiconeCoord_apply, hlt, ↓reduceIte]; ring
    · refine (hsq.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hgt] with z (hz : v₀ < z); simp [chiconeCoord_apply, hz.not_gt]
      · simp only [chiconeCoordDeriv_apply, hne, chiconeCoord_apply, hgt.not_gt, ↓reduceIte]
  rcases eq_or_ne v v₀ with rfl | hne
  · exact hasDerivAt_of_hasDerivAt_ne_Ioo hw.v_lo_lt hw.v₀_lt (continuousOn_chiconeCoord hw)
      hderiv_ne (by simpa [chiconeCoordDeriv_apply] using tendsto_chiconeCoordDeriv_center hw)
  · exact hderiv_ne v hv hne

theorem chiconeCoordDeriv_pos {v : ℝ} (hv : v ∈ Ioo v_lo v_hi) :
    0 < chiconeCoordDeriv W W' W'' v₀ v := by
  rw [chiconeCoordDeriv_apply]; split_ifs with heq
  · exact Real.sqrt_pos.mpr (div_pos hw.deriv2_center_pos two_pos)
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · simp only [chiconeCoord_apply, hlt, ↓reduceIte]
      exact div_pos_of_neg_of_neg (hw.deriv1_neg v ⟨hv.1, hlt⟩)
        (mul_neg_of_pos_of_neg two_pos
          (neg_neg_of_pos (Real.sqrt_pos.mpr (hw.pot_pos_of_ne hv heq))))
    · simp only [chiconeCoord_apply, hgt.not_gt, ↓reduceIte]
      exact div_pos (hw.deriv1_pos v ⟨hgt, hv.2⟩)
        (mul_pos two_pos (Real.sqrt_pos.mpr (hw.pot_pos_of_ne hv heq)))

theorem existsUnique_chiconeCoord_eq {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    ∃! v : ℝ, v ∈ Ioo v_lo v_hi ∧ chiconeCoord W v₀ v = u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hu_lt : -u < Real.sqrt E_max := by linarith [hu.1]
    have hsq := mul_self_lt_mul_self (by linarith : 0 ≤ -u) hu_lt
    rw [show (-u) * (-u) = u ^ 2 by ring, Real.mul_self_sqrt hw.E_max_pos.le] at hsq
    obtain ⟨y, hy, hWy⟩ := hw.exists_left_turning (u ^ 2) ⟨sq_pos_of_neg hlt, hsq⟩
    have hy_m : y ∈ Ioo v_lo v_hi := ⟨hy.1, hy.2.trans hw.v₀_lt⟩
    have hc : chiconeCoord W v₀ y = u := by
      simp [chiconeCoord_apply, hy.2, hWy, Real.sqrt_sq_eq_abs, abs_of_neg hlt]
    exact ⟨y, ⟨hy_m, hc⟩, fun v ⟨hv, hveq⟩ ↦
      (strictMonoOn_chiconeCoord hw).injOn hv hy_m (hveq.trans hc.symm)⟩
  · exact ⟨v₀, ⟨⟨hw.v_lo_lt, hw.v₀_lt⟩, chiconeCoord_center hw⟩, fun v ⟨hv, hveq⟩ ↦
      (strictMonoOn_chiconeCoord hw).injOn hv ⟨hw.v_lo_lt, hw.v₀_lt⟩
        (hveq.trans (chiconeCoord_center hw).symm)⟩
  · have hsq := mul_self_lt_mul_self hgt.le hu.2
    rw [show u * u = u ^ 2 by ring, Real.mul_self_sqrt hw.E_max_pos.le] at hsq
    obtain ⟨z, hz, hWz⟩ := hw.exists_right_turning (u ^ 2) ⟨sq_pos_of_pos hgt, hsq⟩
    have hz_m : z ∈ Ioo v_lo v_hi := ⟨hw.v_lo_lt.trans hz.1, hz.2⟩
    have hc : chiconeCoord W v₀ z = u := by simp [chiconeCoord_apply, hz.1.not_gt, hWz, hgt.le]
    exact ⟨z, ⟨hz_m, hc⟩, fun v ⟨hv, hveq⟩ ↦
      (strictMonoOn_chiconeCoord hw).injOn hv hz_m (hveq.trans hc.symm)⟩

/-- Specification of `chiconeInv`: `g(u) ∈ (v_lo, v_hi)` and `chiconeCoord W v₀ (g u) = u`. -/
theorem chiconeInv_spec {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    chiconeInv W v_lo v_hi v₀ u ∈ Ioo v_lo v_hi ∧
      chiconeCoord W v₀ (chiconeInv W v_lo v_hi v₀ u) = u := by
  have hex : ∃ v ∈ Ioo v_lo v_hi, chiconeCoord W v₀ v = u :=
    let ⟨v, hv, _⟩ := existsUnique_chiconeCoord_eq hw hu; ⟨v, hv.1, hv.2⟩
  rw [chiconeInv]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

theorem chiconeInv_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    chiconeInv W v_lo v_hi v₀ u ∈ Ioo v_lo v_hi := (chiconeInv_spec hw hu).1

theorem chiconeCoord_chiconeInv {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    chiconeCoord W v₀ (chiconeInv W v_lo v_hi v₀ u) = u := (chiconeInv_spec hw hu).2

theorem chiconeInv_eq_of_coord_eq {u v : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max))
    (hv : v ∈ Ioo v_lo v_hi) (heq : chiconeCoord W v₀ v = u) :
    chiconeInv W v_lo v_hi v₀ u = v :=
  (existsUnique_chiconeCoord_eq hw hu).unique (chiconeInv_spec hw hu) ⟨hv, heq⟩

theorem chiconeInv_zero : chiconeInv W v_lo v_hi v₀ 0 = v₀ := by
  have hr : 0 < Real.sqrt E_max := Real.sqrt_pos.mpr hw.E_max_pos
  exact chiconeInv_eq_of_coord_eq hw ⟨by linarith, hr⟩ ⟨hw.v_lo_lt, hw.v₀_lt⟩
    (chiconeCoord_center hw)

/-- Fundamental defining relation `W(g(u)) = u ^ 2` for `u ∈ (-√E_max, √E_max)`. -/
theorem chiconeInv_sq {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    W (chiconeInv W v_lo v_hi v₀ u) = u ^ 2 := by
  rw [← chiconeCoord_sq hw (chiconeInv_mem_Ioo hw hu), chiconeCoord_chiconeInv hw hu]

/-- Strict monotonicity of the signed square-root inverse `g` on `(-√E_max, √E_max)`. -/
theorem strictMonoOn_chiconeInv :
    StrictMonoOn (chiconeInv W v_lo v_hi v₀) (Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :=
  fun _ hu₁ _ hu₂ hlt ↦ ((strictMonoOn_chiconeCoord hw).lt_iff_lt
    (chiconeInv_mem_Ioo hw hu₁) (chiconeInv_mem_Ioo hw hu₂)).mp
    (by rwa [chiconeCoord_chiconeInv hw hu₁, chiconeCoord_chiconeInv hw hu₂])

theorem continuousOn_chiconeInv :
    ContinuousOn (chiconeInv W v_lo v_hi v₀) (Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :=
  strictMono_inv_continuousOn (strictMonoOn_chiconeCoord hw) (fun _ hu ↦ chiconeInv_mem_Ioo hw hu)
    (fun _ hu ↦ chiconeCoord_chiconeInv hw hu) (convex_Ioo v_lo v_hi)

private lemma chiconeInv_ne_center {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max))
    (hne : u ≠ 0) : chiconeInv W v_lo v_hi v₀ u ≠ v₀ := fun h ↦ by
  have hc := chiconeCoord_chiconeInv hw hu; rw [h, chiconeCoord_center hw] at hc; exact hne hc.symm

private lemma chiconeInvDeriv_eq_inv_coordDeriv {u : ℝ}
    (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    chiconeInvDeriv W W' W'' v_lo v_hi v₀ u =
      (chiconeCoordDeriv W W' W'' v₀ (chiconeInv W v_lo v_hi v₀ u))⁻¹ := by
  rw [chiconeInvDeriv_apply, chiconeCoordDeriv_apply]
  rcases eq_or_ne u 0 with rfl | hne
  · simp only [chiconeInv_zero hw, ↓reduceIte]; rw [← Real.sqrt_inv, inv_div]
  · simp only [hne, chiconeInv_ne_center hw hu hne, ↓reduceIte,
      chiconeCoord_chiconeInv hw hu, inv_div]

/-- First-derivative formula for `chiconeInv` on `(-√E_max, √E_max)`. -/
theorem hasDerivAt_chiconeInv {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    HasDerivAt (chiconeInv W v_lo v_hi v₀) (chiconeInvDeriv W W' W'' v_lo v_hi v₀ u) u := by
  have hmem := chiconeInv_mem_Ioo hw hu
  have hleft : ∀ᶠ s in 𝓝 u, chiconeCoord W v₀ (chiconeInv W v_lo v_hi v₀ s) = s := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs; exact chiconeCoord_chiconeInv hw hs
  exact ((hasDerivAt_chiconeCoord hw hmem).of_local_left_inverse
    ((continuousOn_chiconeInv hw).continuousAt (Ioo_mem_nhds hu.1 hu.2))
    (chiconeCoordDeriv_pos hw hmem).ne' hleft).congr_deriv
    (chiconeInvDeriv_eq_inv_coordDeriv hw hu).symm

theorem chiconeInvDeriv_pos {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    0 < chiconeInvDeriv W W' W'' v_lo v_hi v₀ u := by
  rw [chiconeInvDeriv_eq_inv_coordDeriv hw hu]
  exact inv_pos.mpr (chiconeCoordDeriv_pos hw (chiconeInv_mem_Ioo hw hu))

/-- Second-derivative formula for `chiconeInv` on `(-√E_max, √E_max)`. -/
theorem hasDerivAt_chiconeInvDeriv {u : ℝ} (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    HasDerivAt (chiconeInvDeriv W W' W'' v_lo v_hi v₀)
      (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ u) u := by
  have hr : 0 < Real.sqrt E_max := Real.sqrt_pos.mpr hw.E_max_pos
  have hderiv_ne : ∀ s ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max), s ≠ 0 →
      HasDerivAt (chiconeInvDeriv W W' W'' v_lo v_hi v₀)
        (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ s) s := fun s hs hne ↦ by
    have hv_mem := chiconeInv_mem_Ioo hw hs; have hv_ne := chiconeInv_ne_center hw hs hne
    have hW'_ne := hw.deriv1_ne_zero hv_mem hv_ne
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    have hden := (hw.hasDerivAt_deriv1 _ hv_mem).comp s (hasDerivAt_chiconeInv hw hs)
    refine ((hnum.fun_div hden hW'_ne).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds hne] with t ht; simp [chiconeInvDeriv_apply, ht]
    · dsimp only [Function.comp_apply]
      simp only [chiconeInvSecondDeriv_apply, chiconeAuxDerivExt_apply, hv_ne,
        chiconeAuxDeriv_apply, chiconeInvDeriv_apply, hne, ↓reduceIte, chiconeInv_sq hw hs]
      field_simp [hW'_ne]
  rcases eq_or_ne u 0 with rfl | hne
  · refine hasDerivAt_of_hasDerivAt_ne_Ioo (neg_neg_of_pos hr) hr ?_ hderiv_ne ?_
    · intro s hs; rcases eq_or_ne s 0 with rfl | hs_ne
      · have hc_cont : ContinuousAt (chiconeCoordDeriv W W' W'' v₀)
            (chiconeInv W v_lo v_hi v₀ 0) := by
          rw [chiconeInv_zero hw]; exact continuousAt_of_tendsto_nhdsNE
            (by simpa [chiconeCoordDeriv_apply] using tendsto_chiconeCoordDeriv_center hw)
        have hcomp := (hc_cont.comp ((continuousOn_chiconeInv hw).continuousAt
          (Ioo_mem_nhds (neg_neg_of_pos hr) hr))).inv₀ (by
            rw [Function.comp_apply, chiconeInv_zero hw]
            exact (chiconeCoordDeriv_pos hw ⟨hw.v_lo_lt, hw.v₀_lt⟩).ne')
        refine (hcomp.congr ?_).continuousWithinAt
        filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hr) hr] with t ht
        exact (chiconeInvDeriv_eq_inv_coordDeriv hw ht).symm
      · exact (hderiv_ne s hs hs_ne).continuousAt.continuousWithinAt
    · have hg_tend : Tendsto (chiconeInv W v_lo v_hi v₀) (𝓝[≠] 0) (𝓝[≠] v₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [chiconeInv_zero hw] using ((continuousOn_chiconeInv hw).continuousAt
                (Ioo_mem_nhds (neg_neg_of_pos hr) hr)).tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos hr) hr),
                self_mem_nhdsWithin] with s hs hne; exact chiconeInv_ne_center hw hs hne)
      simp only [chiconeInvSecondDeriv_apply, chiconeInv_zero hw, chiconeAuxDerivExt_apply,
        ↓reduceIte]
      refine ((hw.tendsto_auxDeriv_center.comp hg_tend).const_mul 2).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos hr) hr),
        self_mem_nhdsWithin] with s hs hne
      dsimp only [Function.comp_apply]
      simp [chiconeInvSecondDeriv_apply, chiconeAuxDerivExt_apply, chiconeInv_ne_center hw hs hne]
  · exact hderiv_ne u hu hne

theorem continuousOn_chiconeInvDeriv :
    ContinuousOn (chiconeInvDeriv W W' W'' v_lo v_hi v₀)
      (Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :=
  fun _ hu ↦ (hasDerivAt_chiconeInvDeriv hw hu).continuousAt.continuousWithinAt

theorem continuousOn_chiconeInvSecondDeriv :
    ContinuousOn (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀)
      (Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) := by
  have hcont_ext : ContinuousOn (chiconeAuxDerivExt W W' W'' W''' v₀) (Ioo v_lo v_hi) := by
    intro v hv; rcases eq_or_ne v v₀ with rfl | hne
    · refine (continuousAt_of_tendsto_nhdsNE ?_).continuousWithinAt
      simp only [chiconeAuxDerivExt_apply, ↓reduceIte]
      exact hw.tendsto_auxDeriv_center.congr'
        (by filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ v); simp [hx])
    · have hrat : ContinuousAt (chiconeAuxDeriv W W' W'') v :=
        (((hw.hasDerivAt_deriv1 v hv).continuousAt.fun_pow 2).sub
          ((continuousAt_const.mul (hw.hasDerivAt_pot v hv).continuousAt).mul
            (hw.hasDerivAt_deriv2 v hv).continuousAt)).div
          ((hw.hasDerivAt_deriv1 v hv).continuousAt.fun_pow 3)
          (pow_ne_zero 3 (hw.deriv1_ne_zero hv hne))
      refine (hrat.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds hne] with x hx; simp [chiconeAuxDerivExt_apply, hx]
  exact continuousOn_const.mul
    (hcont_ext.comp (continuousOn_chiconeInv hw) fun _ hu ↦ chiconeInv_mem_Ioo hw hu)

/-- When `chiconeNumerator > 0` on `(v_lo, v_hi) \ {v₀}`, `g''` is strictly increasing on
`(-√E_max, √E_max)`. -/
theorem strictMonoOn_chiconeInvSecondDeriv
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → 0 < chiconeNumerator W W' W'' W''' v) :
    StrictMonoOn (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀)
      (Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) := by
  have hmono_ext := strictMonoOn_chiconeAuxDerivExt hw.v_lo_lt hw.v₀_lt
    hw.pot_center hw.deriv1_center hw.deriv2_center_pos.ne'
    hw.hasDerivAt_pot hw.hasDerivAt_deriv1 hw.hasDerivAt_deriv2
    (hw.continuousOn_deriv3.continuousAt (Ioo_mem_nhds hw.v_lo_lt hw.v₀_lt))
    (fun _ hv hne ↦ hw.deriv1_ne_zero hv hne) hnum
  intro u₁ hu₁ u₂ hu₂ hlt; rw [chiconeInvSecondDeriv_apply, chiconeInvSecondDeriv_apply]
  exact mul_lt_mul_of_pos_left (hmono_ext (chiconeInv_mem_Ioo hw hu₁)
    (chiconeInv_mem_Ioo hw hu₂) (strictMonoOn_chiconeInv hw hu₁ hu₂ hlt)) two_pos

/-- Dual strict antitonicity: when `chiconeNumerator < 0` on `(v_lo, v_hi) \ {v₀}`, `g''` is
strictly decreasing on `(-√E_max, √E_max)`. -/
theorem strictAntiOn_chiconeInvSecondDeriv
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → chiconeNumerator W W' W'' W''' v < 0) :
    StrictAntiOn (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀)
      (Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) := by
  set ψ := chiconeAuxDerivExt W W' W'' W''' v₀
  have hmono_neg : StrictMonoOn (fun x ↦ -ψ x) (Ioo v_lo v_hi) := by
    refine strictMonoOn_of_deriv_pos_off_center hw.v_lo_lt hw.v₀_lt
      (fun v hv hne ↦ ((hasDerivAt_chiconeAuxDeriv (hw.hasDerivAt_pot v hv)
        (hw.hasDerivAt_deriv1 v hv) (hw.hasDerivAt_deriv2 v hv)
        (hw.deriv1_ne_zero hv hne)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ne.mem_nhds hne] with u hu; simp [ψ, hu])).neg)
      (fun v hv hne ↦ neg_pos.mpr (div_neg_of_neg_of_pos (hnum v hv hne)
        (by have := sq_pos_of_ne_zero (hw.deriv1_ne_zero hv hne); nlinarith))) ?_
    simp only [ψ, chiconeAuxDerivExt_apply, ↓reduceIte]
    exact hw.tendsto_auxDeriv_center.neg.congr'
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ v₀); simp [hx])
  intro u₁ hu₁ u₂ hu₂ hlt; rw [chiconeInvSecondDeriv_apply, chiconeInvSecondDeriv_apply]
  have hneg := hmono_neg (chiconeInv_mem_Ioo hw hu₁) (chiconeInv_mem_Ioo hw hu₂)
    (strictMonoOn_chiconeInv hw hu₁ hu₂ hlt)
  linarith

end WellProperties

/-! ### Section 3: Hamiltonian period function, nonsingular integral, and Chicone's theorem -/

/-- Period of a closed periodic orbit of `(1 / 2) * (v') ^ 2 + W v = E` between `y < z`:
`T(E) = 2 * ∫ v in y..z, (Real.sqrt (2 * (E - W v)))⁻¹`. -/
noncomputable def hamiltonianPeriod (W : ℝ → ℝ) (E y z : ℝ) : ℝ :=
  2 * ∫ v in y..z, (Real.sqrt (2 * (E - W v)))⁻¹

theorem hamiltonianPeriod_def (W : ℝ → ℝ) :
    hamiltonianPeriod W = fun E y z ↦ 2 * ∫ v in y..z, (Real.sqrt (2 * (E - W v)))⁻¹ := rfl

@[simp, grind =] theorem hamiltonianPeriod_apply (W : ℝ → ℝ) (E y z : ℝ) :
    hamiltonianPeriod W E y z = 2 * ∫ v in y..z, (Real.sqrt (2 * (E - W v)))⁻¹ := rfl

/-- Exact bridge between `hamiltonianPeriod` for `(1 / 2) * (v') ^ 2 + W v = E` and
`ODE.quadratureTime` for `(v') ^ 2 + 2 * W v = 2 * E`. -/
theorem hamiltonianPeriod_eq_two_mul_quadratureTime (W : ℝ → ℝ) (E y z : ℝ) :
    hamiltonianPeriod W E y z = 2 * quadratureTime (fun v ↦ 2 * W v) (2 * E) y z := by
  rw [hamiltonianPeriod_apply, quadratureTime_def]; congr 1
  exact intervalIntegral.integral_congr fun v _ ↦ by
    rw [show 2 * E - 2 * W v = 2 * (E - W v) by ring]

/-- Explicit derivative formula `T'(E)` of `E ↦ hamiltonianPeriod W E (g(-√E)) (g(√E))`. -/
noncomputable def chiconePeriodDeriv (W W' W'' W''' : ℝ → ℝ) (v_lo v_hi v₀ E : ℝ) : ℝ :=
  (Real.sqrt (2 * E))⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ (Real.sqrt E * Real.sin θ) -
      chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ (-(Real.sqrt E * Real.sin θ))) * Real.sin θ

theorem chiconePeriodDeriv_def (W W' W'' W''' : ℝ → ℝ) (v_lo v_hi v₀ : ℝ) :
    chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ = fun E ↦
      (Real.sqrt (2 * E))⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ (Real.sqrt E * Real.sin θ) -
          chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ (-(Real.sqrt E * Real.sin θ))) *
          Real.sin θ := rfl

@[simp, grind =] theorem chiconePeriodDeriv_apply
    (W W' W'' W''' : ℝ → ℝ) (v_lo v_hi v₀ E : ℝ) :
    chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E =
      (Real.sqrt (2 * E))⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ (Real.sqrt E * Real.sin θ) -
          chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀ (-(Real.sqrt E * Real.sin θ))) *
          Real.sin θ := rfl

private lemma image_sin_Ioo_neg_pi_div_two :
    Real.sin '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
  ext y; refine ⟨fun ⟨θ, hθ, h⟩ ↦ h ▸ ?_, fun hy ↦ ?_⟩
  · have hm : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2.le⟩
    have hl : -(Real.pi / 2) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hr : Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], le_rfl⟩
    refine ⟨?_, by simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin hm hr hθ.2⟩
    have h1 := Real.strictMonoOn_sin hl hm (by linarith [hθ.1])
    rwa [Real.sin_neg, Real.sin_pi_div_two] at h1
  · refine ⟨Real.arcsin y, ⟨?_, Real.arcsin_lt_pi_div_two.mpr hy.2⟩,
      Real.sin_arcsin hy.1.le hy.2.le⟩
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]; exact Real.neg_pi_div_two_lt_arcsin.mpr hy.1

private lemma mul_sin_mem_Icc {s r₂ : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ r₂) (θ : ℝ) :
    s * Real.sin θ ∈ Icc (-r₂) r₂ :=
  ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩

private lemma neg_mul_sin_mem_Icc {s r₂ : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ r₂) (θ : ℝ) :
    -(s * Real.sin θ) ∈ Icc (-r₂) r₂ :=
  ⟨by nlinarith [Real.sin_le_one θ], by nlinarith [Real.neg_one_le_sin θ]⟩

private lemma integral_pos_of_pos_on_Ioo_pi_div_two {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 (Real.pi / 2)))
    (hpos : ∀ θ ∈ Ioo 0 (Real.pi / 2), 0 < f θ) :
    0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
  have hpi2 : 0 < Real.pi / 2 := div_pos Real.pi_pos two_pos
  rw [intervalIntegral.integral_of_le hpi2.le, integral_Ioc_eq_integral_Ioo]
  have hint : IntegrableOn f (Ioo 0 (Real.pi / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi2.le).mp
      (hcont.intervalIntegrable_of_Icc hpi2.le)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ; exact (hpos θ hθ).le)
    hint).mpr ?_
  have hvol : 0 < volume (Ioo (0 : ℝ) (Real.pi / 2)) := by simp [hpi2]
  exact hvol.trans_le (measure_mono fun θ hθ ↦ ⟨(hpos θ hθ).ne', hθ⟩)

section PeriodAndChicone
variable {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
  (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max)
include hw

/-- Nonsingular trigonometric integral representation of the Hamiltonian period function:
`hamiltonianPeriod W E (g(-√E)) (g(√E)) = √2 * ∫ θ in (-π / 2)..(π / 2), g'(√E * sin θ)`. -/
theorem hamiltonianPeriod_eq_integral_deriv {E : ℝ} (hE : E ∈ Ioo 0 E_max) :
    hamiltonianPeriod W E (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E))
      (chiconeInv W v_lo v_hi v₀ (Real.sqrt E)) =
      Real.sqrt 2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        chiconeInvDeriv W W' W'' v_lo v_hi v₀ (Real.sqrt E * Real.sin θ) := by
  set r := Real.sqrt E; set r_max := Real.sqrt E_max
  have hr : 0 < r := Real.sqrt_pos.mpr hE.1
  have hr_lt : r < r_max := Real.sqrt_lt_sqrt hE.1.le hE.2
  set g := chiconeInv W v_lo v_hi v₀; set g' := chiconeInvDeriv W W' W'' v_lo v_hi v₀
  let φ : ℝ → ℝ := fun θ ↦ g (r * Real.sin θ)
  let φ' : ℝ → ℝ := fun θ ↦ g' (r * Real.sin θ) * (r * Real.cos θ)
  have hmem_θ : ∀ θ, r * Real.sin θ ∈ Ioo (-r_max) r_max := fun θ ↦
    ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩
  have hr_neg : -r ∈ Ioo (-r_max) r_max := ⟨by linarith, by linarith⟩
  have hr_pos : r ∈ Ioo (-r_max) r_max := ⟨by linarith, hr_lt⟩
  have himg : φ '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo (g (-r)) (g r) := by
    ext v; refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨θ, hθ, rfl⟩
      have hs : Real.sin θ ∈ Ioo (-1 : ℝ) 1 := image_sin_Ioo_neg_pi_div_two ▸ ⟨θ, hθ, rfl⟩
      exact ⟨strictMonoOn_chiconeInv hw hr_neg (hmem_θ θ) (by nlinarith [hs.1]),
        strictMonoOn_chiconeInv hw (hmem_θ θ) hr_pos (by nlinarith [hs.2])⟩
    · have hgv : v ∈ Ioo v_lo v_hi :=
        ⟨(chiconeInv_mem_Ioo hw hr_neg).1.trans hv.1, hv.2.trans (chiconeInv_mem_Ioo hw hr_pos).2⟩
      set u := chiconeCoord W v₀ v
      have h1 := strictMonoOn_chiconeCoord hw (chiconeInv_mem_Ioo hw hr_neg) hgv hv.1
      have h2 := strictMonoOn_chiconeCoord hw hgv (chiconeInv_mem_Ioo hw hr_pos) hv.2
      rw [chiconeCoord_chiconeInv hw hr_neg] at h1; rw [chiconeCoord_chiconeInv hw hr_pos] at h2
      have hrat : u / r ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_lt_one hr).mpr h2⟩
      rw [← image_sin_Ioo_neg_pi_div_two] at hrat; obtain ⟨θ, hθ, hsθ⟩ := hrat
      refine ⟨θ, hθ, ?_⟩; dsimp only [φ]; rw [hsθ, mul_div_cancel₀ _ hr.ne']
      exact chiconeInv_eq_of_coord_eq hw ⟨by linarith, h2.trans hr_lt⟩ hgv rfl
  have hinj : InjOn φ (Ioo (-Real.pi / 2) (Real.pi / 2)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    Real.strictMonoOn_sin.injOn ⟨by linarith [hθ₁.1], hθ₁.2.le⟩ ⟨by linarith [hθ₂.1], hθ₂.2.le⟩
      (mul_left_cancel₀ hr.ne' ((strictMonoOn_chiconeInv hw).injOn (hmem_θ θ₁) (hmem_θ θ₂) heq))
  have hderiv : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivWithinAt φ (φ' θ) (Ioo (-Real.pi / 2) (Real.pi / 2)) θ := fun θ _ ↦ by
    have h1 := hasDerivAt_chiconeInv hw (hmem_θ θ)
    have h2 : HasDerivAt (fun t ↦ r * Real.sin t) (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    exact (h1.comp θ h2).hasDerivWithinAt
  have heqOn : EqOn (fun θ ↦ |φ' θ| • (Real.sqrt (2 * (E - W (φ θ))))⁻¹)
      (fun θ ↦ (Real.sqrt 2)⁻¹ * g' (r * Real.sin θ)) (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    fun θ hθ ↦ by
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
      have hφ'_pos : 0 < φ' θ := mul_pos (chiconeInvDeriv_pos hw (hmem_θ θ)) (mul_pos hr hcos)
      have hsub : 2 * (E - W (φ θ)) = 2 * (r * Real.cos θ) ^ 2 := by
        dsimp only [φ]; rw [chiconeInv_sq hw (hmem_θ θ), mul_pow, ← Real.sq_sqrt hE.1.le,
          show r ^ 2 - r ^ 2 * Real.sin θ ^ 2 = r ^ 2 * (1 - Real.sin θ ^ 2) by ring,
          ← Real.cos_sq', mul_pow]
      dsimp only [smul_eq_mul]
      rw [abs_of_pos hφ'_pos, hsub, Real.sqrt_mul two_pos.le, Real.sqrt_sq (mul_pos hr hcos).le]
      dsimp only [φ']; field_simp [(mul_pos hr hcos).ne', (Real.sqrt_pos.mpr two_pos).ne']
  rw [hamiltonianPeriod_apply,
    intervalIntegral.integral_of_le (strictMonoOn_chiconeInv hw hr_neg hr_pos (by linarith)).le,
    integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioo heqOn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const_mul, ← mul_assoc,
    show 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 by
      have hsq := Real.mul_self_sqrt two_pos.le
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith]

/-- Small-oscillation limit of the Hamiltonian period function: as `E → 0⁺`,
`hamiltonianPeriod W E (g(-√E)) (g(√E)) → 2 * π / √(W'' v₀)`. -/
theorem tendsto_hamiltonianPeriod_zero :
    Tendsto (fun E ↦ hamiltonianPeriod W E (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E)))
      (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (W'' v₀))) := by
  set g' := chiconeInvDeriv W W' W'' v_lo v_hi v₀; set r_max := Real.sqrt E_max
  have hr_max : 0 < r_max := Real.sqrt_pos.mpr hw.E_max_pos
  let r₀ := r_max / 2
  have hsub_c : Icc (-r₀) r₀ ⊆ Ioo (-r_max) r_max :=
    fun u hu ↦ ⟨by dsimp [r₀] at hu; linarith [hu.1], by dsimp [r₀] at hu; linarith [hu.2]⟩
  have hg'_unif := isCompact_Icc.uniformContinuousOn_of_continuous
    ((continuousOn_chiconeInvDeriv hw).mono hsub_c)
  have hint_lim : Tendsto (fun r ↦ ∫ θ in (-Real.pi / 2)..(Real.pi / 2), g' (r * Real.sin θ))
      (𝓝[>] 0) (𝓝 (Real.pi * g' 0)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    rcases Metric.uniformContinuousOn_iff.mp hg'_unif (ε / (2 * Real.pi))
      (div_pos hε (mul_pos two_pos Real.pi_pos)) with ⟨δ, hδ, hclose⟩
    refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨min r₀ δ, lt_min (half_pos hr_max) hδ, fun r hr_dist (hr_pos : 0 < r) ↦ ?_⟩)
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    have hr_le : r ≤ r₀ := (hr_dist.trans_le (min_le_left _ _)).le
    have hcont_θ : ContinuousOn (fun θ ↦ g' (r * Real.sin θ))
        (uIcc (-Real.pi / 2) (Real.pi / 2)) :=
      ((continuousOn_chiconeInvDeriv hw).mono hsub_c).comp
        (continuous_const.mul Real.continuous_sin).continuousOn fun θ _ ↦
          mul_sin_mem_Icc hr_pos.le hr_le θ
    rw [Real.dist_eq, show Real.pi * g' 0 = ∫ _ in (-Real.pi / 2)..(Real.pi / 2), g' 0 by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring,
      ← intervalIntegral.integral_sub hcont_θ.intervalIntegrable intervalIntegrable_const]
    have hbnd : ∀ θ ∈ uIoc (-Real.pi / 2) (Real.pi / 2),
        ‖g' (r * Real.sin θ) - g' 0‖ ≤ ε / (2 * Real.pi) := fun θ _ ↦ by
      have hd : dist (r * Real.sin θ) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr_pos]
        exact (mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ)).trans_lt
          (hr_dist.trans_le (min_le_right _ _))
      exact (Real.dist_eq _ _ ▸ hclose _ (mul_sin_mem_Icc hr_pos.le hr_le θ)
        0 ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩ hd).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [Real.norm_eq_abs, show Real.pi / 2 - (-Real.pi / 2) = Real.pi by ring,
      abs_of_pos Real.pi_pos, show ε / (2 * Real.pi) * Real.pi = ε / 2 by
        field_simp [Real.pi_ne_zero]] at hnorm
    exact hnorm.trans_lt (half_lt_self hε)
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt
      (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (by filter_upwards [self_mem_nhdsWithin] with E (hE : 0 < E); exact Real.sqrt_pos.mpr hE)
  rw [← show Real.sqrt 2 * (Real.pi * g' 0) = 2 * Real.pi / Real.sqrt (W'' v₀) by
    simp only [g', chiconeInvDeriv_apply, ↓reduceIte, Real.sqrt_div two_pos.le]
    have hsq2 := Real.mul_self_sqrt two_pos.le
    field_simp [(Real.sqrt_pos.mpr hw.deriv2_center_pos).ne']; linarith]
  refine ((hint_lim.comp hsqrt_tend).const_mul (Real.sqrt 2)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hw.E_max_pos] with E hE
  exact (hamiltonianPeriod_eq_integral_deriv hw hE).symm

private lemma hasDerivAt_hamiltonianPeriod_core {E : ℝ} (hE : E ∈ Ioo 0 E_max) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod W E' (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E'))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E')))
      (chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E) E := by
  set r := Real.sqrt E; set r_max := Real.sqrt E_max
  have hr : r ∈ Ioo 0 r_max := ⟨Real.sqrt_pos.mpr hE.1, Real.sqrt_lt_sqrt hE.1.le hE.2⟩
  set g' := chiconeInvDeriv W W' W'' v_lo v_hi v₀
  set g'' := chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀
  let r₁ := r / 2; let r₂ := (r + r_max) / 2
  have hr₁ : 0 < r₁ := half_pos hr.1
  have hr_mem : r ∈ Ioo r₁ r₂ := ⟨by dsimp [r₁]; linarith [hr.1], by dsimp [r₂]; linarith [hr.2]⟩
  have hsub_c : Icc (-r₂) r₂ ⊆ Ioo (-r_max) r_max :=
    fun u hu ↦ ⟨by dsimp [r₂] at hu; linarith [hu.1, hr.2],
      by dsimp [r₂] at hu; linarith [hu.2, hr.2]⟩
  have hg''_cont : ContinuousOn g'' (Icc (-r₂) r₂) :=
    (continuousOn_chiconeInvSecondDeriv hw).mono hsub_c
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg''_cont
  let B : ℝ := max M 0
  let F : ℝ → ℝ → ℝ := fun s θ ↦ g' (s * Real.sin θ)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦ g'' (s * Real.sin θ) * Real.sin θ
  have hF_cont : ∀ {s : ℝ}, 0 ≤ s → s ≤ r₂ →
      ContinuousOn (F s) (uIcc (-Real.pi / 2) (Real.pi / 2)) := fun hs0 hs2 ↦
    ((continuousOn_chiconeInvDeriv hw).mono hsub_c).comp
      (continuous_const.mul Real.continuous_sin).continuousOn fun θ _ ↦ mul_sin_mem_Icc hs0 hs2 θ
  have hF_meas : ∀ᶠ s in 𝓝 r,
      AEStronglyMeasurable (F s) (volume.restrict (uIoc (-Real.pi / 2) (Real.pi / 2))) := by
    filter_upwards [Ioo_mem_nhds hr_mem.1 hr_mem.2] with s hs
    exact ((hF_cont (hr₁.trans hs.1).le hs.2.le).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  have hF'_cont : ContinuousOn (F' r) (uIcc (-Real.pi / 2) (Real.pi / 2)) :=
    (hg''_cont.comp (continuous_const.mul Real.continuous_sin).continuousOn fun θ _ ↦
      mul_sin_mem_Icc hr.1.le hr_mem.2.le θ).mul Real.continuous_sin.continuousOn
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi / 2) (Real.pi / 2) → ∀ s ∈ Ioo r₁ r₂,
      ‖F' s θ‖ ≤ B := Eventually.of_forall fun θ _ s hs ↦ by
    have hb1 := (hM _ (mul_sin_mem_Icc (hr₁.trans hs.1).le hs.2.le θ)).trans (le_max_left M 0)
    dsimp only [F']; rw [norm_mul, Real.norm_eq_abs (Real.sin θ)]
    exact (mul_le_mul hb1 (Real.abs_sin_le_one θ) (abs_nonneg _) (le_max_right M 0)).trans_eq
      (mul_one B)
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi / 2) (Real.pi / 2) → ∀ s ∈ Ioo r₁ r₂,
      HasDerivAt (fun x ↦ F x θ) (F' s θ) s := Eventually.of_forall fun θ _ s hs ↦ by
    have hd1 := hasDerivAt_chiconeInvDeriv hw
      (hsub_c (mul_sin_mem_Icc (hr₁.trans hs.1).le hs.2.le θ))
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * Real.sin θ) (Real.sin θ) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.sin θ)
    exact hd1.comp s hd2
  obtain ⟨hint_F', hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hr_mem.1 hr_mem.2) hF_meas (hF_cont hr.1.le hr_mem.2.le).intervalIntegrable
    ((hF'_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) h_bound
    intervalIntegrable_const h_diff
  have hd_r : HasDerivAt (fun s ↦ Real.sqrt 2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F s θ)
      (Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (g'' (r * Real.sin θ) - g'' (-(r * Real.sin θ))) * Real.sin θ) r := by
    refine (hd.const_mul (Real.sqrt 2)).congr_deriv ?_; congr 1
    have h0_mem : (0 : ℝ) ∈ uIcc (-Real.pi / 2) (Real.pi / 2) := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hint_l := hint_F'.mono_set (uIcc_subset_uIcc left_mem_uIcc h0_mem)
    have hint_r := hint_F'.mono_set (uIcc_subset_uIcc h0_mem right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
    have hneg : ∫ θ in (-Real.pi / 2)..0, F' r θ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), -(g'' (-(r * Real.sin θ)) * Real.sin θ) := by
      have hc := intervalIntegral.integral_comp_neg (f := F' r) (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [neg_zero, show -(Real.pi / 2) = -Real.pi / 2 by ring] at hc; rw [← hc]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [F']; rw [Real.sin_neg, mul_neg, mul_neg]
    have hneg_c : ContinuousOn (fun θ ↦ -(g'' (-(r * Real.sin θ)) * Real.sin θ))
        (uIcc 0 (Real.pi / 2)) :=
      ((hg''_cont.comp (Continuous.neg (continuous_const.mul Real.continuous_sin)).continuousOn
        fun θ _ ↦ neg_mul_sin_mem_Icc hr.1.le hr_mem.2.le θ).mul
        Real.continuous_sin.continuousOn).neg
    rw [hneg, ← intervalIntegral.integral_add hneg_c.intervalIntegrable hint_r]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [F']; ring
  refine ((hd_r.comp E (Real.hasDerivAt_sqrt hE.1.ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hE.1 hE.2] with E' hE'
    exact hamiltonianPeriod_eq_integral_deriv hw hE'
  · rw [chiconePeriodDeriv_apply, Real.sqrt_mul two_pos.le]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    dsimp only [r]; field_simp [h2, hr.1.ne']; rw [Real.sq_sqrt two_pos.le]

/-- **Chicone's Monotonicity Criterion (Derivative Form)**:
If `0 < chiconeNumerator W W' W'' W''' v` for all `v ∈ (v_lo, v_hi) \ {v₀}`, then at every
`E ∈ (0, E_max)` the Hamiltonian period function `E ↦ hamiltonianPeriod W E (g(-√E)) (g(√E))` is
differentiable with strictly positive derivative `chiconePeriodDeriv > 0`. -/
theorem chicone_hasDerivAt_pos
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → 0 < chiconeNumerator W W' W'' W''' v)
    {E : ℝ} (hE : E ∈ Ioo 0 E_max) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod W E' (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E'))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E')))
      (chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E) E ∧
      0 < chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E := by
  refine ⟨hasDerivAt_hamiltonianPeriod_core hw hE, ?_⟩
  set r := Real.sqrt E; set r_max := Real.sqrt E_max
  have hr : r ∈ Ioo 0 r_max := ⟨Real.sqrt_pos.mpr hE.1, Real.sqrt_lt_sqrt hE.1.le hE.2⟩
  rw [chiconePeriodDeriv_apply]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hE.1))) ?_
  have hmono_g'' := strictMonoOn_chiconeInvSecondDeriv hw hnum
  have hg''_c := (continuousOn_chiconeInvSecondDeriv hw).mono fun u (hu : u ∈ Icc (-r) r) ↦
    (⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩ : u ∈ Ioo (-r_max) r_max)
  refine integral_pos_of_pos_on_Ioo_pi_div_two
    (((hg''_c.comp (continuous_const.mul Real.continuous_sin).continuousOn
      fun θ _ ↦ mul_sin_mem_Icc hr.1.le le_rfl θ).sub
      (hg''_c.comp (Continuous.neg (continuous_const.mul Real.continuous_sin)).continuousOn
        fun θ _ ↦ neg_mul_sin_mem_Icc hr.1.le le_rfl θ)).mul Real.continuous_sin.continuousOn)
    fun θ hθ ↦ ?_
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hrθ_lt := (mul_le_of_le_one_right hr.1.le (Real.sin_le_one θ)).trans_lt hr.2
  have hrθ := mul_pos hr.1 hsin
  exact mul_pos (sub_pos.mpr (hmono_g'' ⟨by linarith, by linarith⟩ ⟨by linarith, hrθ_lt⟩
    (by linarith))) hsin

/-- **Chicone's Monotonicity Criterion (Strict Monotonicity Form)**:
If `0 < chiconeNumerator W W' W'' W''' v` for all `v ∈ (v_lo, v_hi) \ {v₀}`, then the Hamiltonian
period function `E ↦ hamiltonianPeriod W E (g(-√E)) (g(√E))` is strictly increasing on
`(0, E_max)`. -/
theorem chicone_strictMonoOn
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → 0 < chiconeNumerator W W' W'' W''' v) :
    StrictMonoOn (fun E ↦ hamiltonianPeriod W E (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E))) (Ioo 0 E_max) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 E_max)
    (fun _ hE ↦ (chicone_hasDerivAt_pos hw hnum hE).1.continuousAt.continuousWithinAt)
    fun _ hE ↦ by
      rw [interior_Ioo] at hE; obtain ⟨hd, hp⟩ := chicone_hasDerivAt_pos hw hnum hE; rwa [hd.deriv]

/-- Dual negative-numerator criterion: if `chiconeNumerator < 0` on `(v_lo, v_hi) \ {v₀}`, then
`T'(E) < 0` at every `E ∈ (0, E_max)`. -/
theorem chicone_hasDerivAt_neg
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → chiconeNumerator W W' W'' W''' v < 0)
    {E : ℝ} (hE : E ∈ Ioo 0 E_max) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod W E' (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E'))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E')))
      (chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E) E ∧
      chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E < 0 := by
  refine ⟨hasDerivAt_hamiltonianPeriod_core hw hE, ?_⟩
  set r := Real.sqrt E; set r_max := Real.sqrt E_max
  have hr : r ∈ Ioo 0 r_max := ⟨Real.sqrt_pos.mpr hE.1, Real.sqrt_lt_sqrt hE.1.le hE.2⟩
  rw [chiconePeriodDeriv_apply]
  refine mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hE.1))) ?_
  have hanti_g'' := strictAntiOn_chiconeInvSecondDeriv hw hnum
  set g'' := chiconeInvSecondDeriv W W' W'' W''' v_lo v_hi v₀
  have hg''_c := (continuousOn_chiconeInvSecondDeriv hw).mono fun u (hu : u ∈ Icc (-r) r) ↦
    (⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩ : u ∈ Ioo (-r_max) r_max)
  have hneg_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (g'' (r * Real.sin θ) - g'' (-(r * Real.sin θ))) * Real.sin θ =
      -∫ θ in (0 : ℝ)..(Real.pi / 2),
        (g'' (-(r * Real.sin θ)) - g'' (r * Real.sin θ)) * Real.sin θ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg_eq, neg_lt_zero]
  refine integral_pos_of_pos_on_Ioo_pi_div_two
    (((hg''_c.comp (Continuous.neg (continuous_const.mul Real.continuous_sin)).continuousOn
      fun θ _ ↦ neg_mul_sin_mem_Icc hr.1.le le_rfl θ).sub
      (hg''_c.comp (continuous_const.mul Real.continuous_sin).continuousOn
        fun θ _ ↦ mul_sin_mem_Icc hr.1.le le_rfl θ)).mul Real.continuous_sin.continuousOn)
    fun θ hθ ↦ ?_
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hrθ_lt := (mul_le_of_le_one_right hr.1.le (Real.sin_le_one θ)).trans_lt hr.2
  have hrθ := mul_pos hr.1 hsin
  exact mul_pos (sub_pos.mpr (hanti_g'' ⟨by linarith, by linarith⟩ ⟨by linarith, hrθ_lt⟩
    (by linarith))) hsin

/-- Dual strict antitonicity of the Hamiltonian period function when `chiconeNumerator < 0`. -/
theorem chicone_strictAntiOn
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → chiconeNumerator W W' W'' W''' v < 0) :
    StrictAntiOn (fun E ↦ hamiltonianPeriod W E (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E))) (Ioo 0 E_max) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 E_max)
    (fun _ hE ↦ (chicone_hasDerivAt_neg hw hnum hE).1.continuousAt.continuousWithinAt)
    fun _ hE ↦ by
      rw [interior_Ioo] at hE; obtain ⟨hd, hn⟩ := chicone_hasDerivAt_neg hw hnum hE; rwa [hd.deriv]

end PeriodAndChicone

/-! ### Section 4: Shifted-potential packaging for unnormalized potentials `V` -/

/-- Packaging of `IsHamiltonianWell` for an unshifted `C³` potential `V` with nondegenerate minimum
`V(v₀)` at `v₀ ∈ (v_lo, v_hi)`, shifting `W(v) := V(v) - V(v₀)` and `E_shift := E_max - V(v₀)`. -/
theorem isHamiltonianWell_sub_center {V V' V'' V''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hE_max : V v₀ < E_max)
    (hV'0 : V' v₀ = 0) (hV''0 : 0 < V'' v₀)
    (hV : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V (V' v) v)
    (hV' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V' (V'' v) v)
    (hV'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V'' (V''' v) v)
    (hV''' : ContinuousOn V''' (Ioo v_lo v_hi))
    (hneg : ∀ v ∈ Ioo v_lo v₀, V' v < 0) (hpos : ∀ v ∈ Ioo v₀ v_hi, 0 < V' v)
    (hleft : ∀ E ∈ Ioo (V v₀) E_max, ∃ y ∈ Ioo v_lo v₀, V y = E)
    (hright : ∀ E ∈ Ioo (V v₀) E_max, ∃ z ∈ Ioo v₀ v_hi, V z = E) :
    IsHamiltonianWell (fun v ↦ V v - V v₀) V' V'' V''' v_lo v_hi v₀ (E_max - V v₀) :=
  ⟨hlo, hhi, sub_pos.mpr hE_max, sub_self _, hV'0, hV''0,
    fun v hv ↦ (hV v hv).sub_const (V v₀), hV', hV'', hV''', hneg, hpos,
    fun d hd ↦ let ⟨y, hy, hVy⟩ := hleft (d + V v₀) ⟨by linarith [hd.1], by linarith [hd.2]⟩
      ⟨y, hy, by linarith⟩,
    fun d hd ↦ let ⟨z, hz, hVz⟩ := hright (d + V v₀) ⟨by linarith [hd.1], by linarith [hd.2]⟩
      ⟨z, hz, by linarith⟩⟩

/-- Direct Chicone derivative positivity theorem for an unshifted potential `V` on energy levels
`E ∈ Ioo (V v₀) E_max`, setting `W(v) = V(v) - V(v₀)`. -/
theorem chicone_hasDerivAt_pos_shifted {V V' V'' V''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hE_max : V v₀ < E_max)
    (hV'0 : V' v₀ = 0) (hV''0 : 0 < V'' v₀)
    (hV : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V (V' v) v)
    (hV' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V' (V'' v) v)
    (hV'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V'' (V''' v) v)
    (hV''' : ContinuousOn V''' (Ioo v_lo v_hi))
    (hneg : ∀ v ∈ Ioo v_lo v₀, V' v < 0) (hpos : ∀ v ∈ Ioo v₀ v_hi, 0 < V' v)
    (hleft : ∀ E ∈ Ioo (V v₀) E_max, ∃ y ∈ Ioo v_lo v₀, V y = E)
    (hright : ∀ E ∈ Ioo (V v₀) E_max, ∃ z ∈ Ioo v₀ v_hi, V z = E)
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ →
      0 < chiconeNumerator (fun x ↦ V x - V v₀) V' V'' V''' v)
    {E : ℝ} (hE : E ∈ Ioo (V v₀) E_max) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod V E'
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (-Real.sqrt (E' - V v₀)))
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (Real.sqrt (E' - V v₀))))
      (chiconePeriodDeriv (fun x ↦ V x - V v₀) V' V'' V''' v_lo v_hi v₀ (E - V v₀)) E ∧
      0 < chiconePeriodDeriv (fun x ↦ V x - V v₀) V' V'' V''' v_lo v_hi v₀ (E - V v₀) := by
  have hw := isHamiltonianWell_sub_center hlo hhi hE_max hV'0 hV''0 hV hV' hV'' hV'''
    hneg hpos hleft hright
  obtain ⟨hd, hpos_d⟩ := chicone_hasDerivAt_pos hw hnum ⟨sub_pos.mpr hE.1, sub_lt_sub_right hE.2 _⟩
  refine ⟨((hd.comp E ((hasDerivAt_id E).sub_const (V v₀))).congr_deriv
    (mul_one _)).congr_of_eventuallyEq ?_, hpos_d⟩
  filter_upwards [Ioo_mem_nhds hE.1 hE.2] with E' _
  simp only [Function.comp_apply, id_eq, hamiltonianPeriod_apply]; congr 1
  exact intervalIntegral.integral_congr fun v _ ↦ by
    rw [show E' - V v₀ - (V v - V v₀) = E' - V v by ring]

/-- Direct Chicone strict monotonicity theorem for an unshifted potential `V` on
`Ioo (V v₀) E_max`. -/
theorem chicone_strictMonoOn_shifted {V V' V'' V''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hE_max : V v₀ < E_max)
    (hV'0 : V' v₀ = 0) (hV''0 : 0 < V'' v₀)
    (hV : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V (V' v) v)
    (hV' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V' (V'' v) v)
    (hV'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V'' (V''' v) v)
    (hV''' : ContinuousOn V''' (Ioo v_lo v_hi))
    (hneg : ∀ v ∈ Ioo v_lo v₀, V' v < 0) (hpos : ∀ v ∈ Ioo v₀ v_hi, 0 < V' v)
    (hleft : ∀ E ∈ Ioo (V v₀) E_max, ∃ y ∈ Ioo v_lo v₀, V y = E)
    (hright : ∀ E ∈ Ioo (V v₀) E_max, ∃ z ∈ Ioo v₀ v_hi, V z = E)
    (hnum : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ →
      0 < chiconeNumerator (fun x ↦ V x - V v₀) V' V'' V''' v) :
    StrictMonoOn (fun E ↦ hamiltonianPeriod V E
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (-Real.sqrt (E - V v₀)))
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (Real.sqrt (E - V v₀))))
      (Ioo (V v₀) E_max) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hE ↦ (chicone_hasDerivAt_pos_shifted hlo hhi hE_max hV'0 hV''0 hV hV' hV'' hV'''
      hneg hpos hleft hright hnum hE).1.continuousAt.continuousWithinAt)
    fun _ hE ↦ by
      rw [interior_Ioo] at hE
      obtain ⟨hd, hp⟩ := chicone_hasDerivAt_pos_shifted hlo hhi hE_max hV'0 hV''0 hV hV' hV'' hV'''
        hneg hpos hleft hright hnum hE
      rwa [hd.deriv]

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

/-- Isochronous harmonic oscillator `W(v) = v ^ 2 / 2`: `chiconeNumerator` vanishes identically. -/
theorem chiconeNumerator_harmonicOscillator (v : ℝ) :
    chiconeNumerator (fun x ↦ x ^ 2 / 2) (fun x ↦ x) (fun _ ↦ 1) (fun _ ↦ 0) v = 0 := by
  rw [chiconeNumerator_apply]; ring

/-- Isochronous harmonic oscillator `W(v) = v ^ 2 / 2`: for every `E > 0`, the period between
`-√(2 * E)` and `√(2 * E)` equals `2 * π`. -/
theorem hamiltonianPeriod_harmonicOscillator {E : ℝ} (hE : 0 < E) :
    hamiltonianPeriod (fun v ↦ v ^ 2 / 2) E (-Real.sqrt (2 * E)) (Real.sqrt (2 * E)) =
      2 * Real.pi := by
  set v_hi := Real.sqrt (2 * (E + 1))
  have hw : IsHamiltonianWell (fun v ↦ v ^ 2 / 2) (fun v ↦ v) (fun _ ↦ 1) (fun _ ↦ 0)
      (-v_hi) v_hi 0 (E + 1) := by
    have hR : 0 < v_hi := Real.sqrt_pos.mpr (by linarith)
    refine ⟨by linarith, hR, by linarith, by ring, rfl, zero_lt_one,
      fun v _ ↦ (((hasDerivAt_id v).fun_pow 2).div_const 2).congr_deriv (by dsimp; ring),
      fun v _ ↦ hasDerivAt_id v, fun v _ ↦ hasDerivAt_const v 1, continuousOn_const,
      fun _ hv ↦ hv.2, fun _ hv ↦ hv.1,
      fun d hd ↦ ⟨-Real.sqrt (2 * d),
        ⟨neg_lt_neg (Real.sqrt_lt_sqrt (by linarith [hd.1]) (by linarith [hd.2])),
          neg_neg_of_pos (Real.sqrt_pos.mpr (by linarith [hd.1]))⟩,
        by rw [neg_sq, Real.sq_sqrt (by linarith [hd.1])]; ring⟩,
      fun d hd ↦ ⟨Real.sqrt (2 * d), ⟨Real.sqrt_pos.mpr (by linarith [hd.1]),
        Real.sqrt_lt_sqrt (by linarith [hd.1]) (by linarith [hd.2])⟩,
        by rw [Real.sq_sqrt (by linarith [hd.1])]; ring⟩⟩
  have hgu : ∀ u ∈ Ioo (-Real.sqrt (E + 1)) (Real.sqrt (E + 1)),
      chiconeInv (fun v ↦ v ^ 2 / 2) (-v_hi) v_hi 0 u = Real.sqrt 2 * u := fun u hu ↦ by
    have hmem_v : Real.sqrt 2 * u ∈ Ioo (-v_hi) v_hi := by
      have hv_eq : v_hi = Real.sqrt 2 * Real.sqrt (E + 1) := Real.sqrt_mul two_pos.le _
      rw [hv_eq]; exact ⟨by nlinarith [hu.1, Real.sqrt_pos.mpr two_pos],
        by nlinarith [hu.2, Real.sqrt_pos.mpr two_pos]⟩
    refine chiconeInv_eq_of_coord_eq hw hu hmem_v ?_
    rw [chiconeCoord_apply, show (Real.sqrt 2 * u) ^ 2 / 2 = u ^ 2 by
      rw [mul_pow, Real.sq_sqrt two_pos.le, mul_div_cancel_left₀ _ two_ne_zero],
      Real.sqrt_sq_eq_abs]
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · simp [mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) hlt, abs_of_neg hlt]
    · simp
    · simp [(mul_pos (Real.sqrt_pos.mpr two_pos) hgt).not_gt, abs_of_pos hgt]
  have hrE : Real.sqrt E < Real.sqrt (E + 1) := Real.sqrt_lt_sqrt hE.le (by linarith)
  have hr_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hg_neg : chiconeInv (fun v ↦ v ^ 2 / 2) (-v_hi) v_hi 0 (-Real.sqrt E) =
      -Real.sqrt (2 * E) := by
    rw [hgu (-Real.sqrt E) ⟨by linarith, by linarith⟩, mul_neg, ← Real.sqrt_mul two_pos.le]
  have hg_pos : chiconeInv (fun v ↦ v ^ 2 / 2) (-v_hi) v_hi 0 (Real.sqrt E) =
      Real.sqrt (2 * E) := by
    rw [hgu (Real.sqrt E) ⟨by linarith, hrE⟩, ← Real.sqrt_mul two_pos.le]
  rw [← hg_neg, ← hg_pos, hamiltonianPeriod_eq_integral_deriv hw ⟨hE, by linarith⟩]
  have hcongr : ∀ θ ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
      chiconeInvDeriv (fun v ↦ v ^ 2 / 2) (fun v ↦ v) (fun _ ↦ 1) (-v_hi) v_hi 0
        (Real.sqrt E * Real.sin θ) = Real.sqrt 2 := fun θ _ ↦ by
    set u := Real.sqrt E * Real.sin θ
    rw [chiconeInvDeriv_apply]; split_ifs with hu0
    · simp
    · rw [hgu u ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩]
      field_simp [hu0, (Real.sqrt_pos.mpr two_pos).ne']; linarith [Real.mul_self_sqrt two_pos.le]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hsq2 := Real.mul_self_sqrt two_pos.le; nlinarith [Real.pi_pos]

/-- Mathematical pendulum potential `W(v) = 1 - cos v` on `(-π, π)` satisfies `IsHamiltonianWell`
with center `0` and energy cap `E_max = 2`. -/
theorem isHamiltonianWell_pendulum :
    IsHamiltonianWell (fun v ↦ 1 - Real.cos v) Real.sin Real.cos (fun v ↦ -Real.sin v)
      (-Real.pi) Real.pi 0 2 := by
  refine ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos, two_pos, by simp, Real.sin_zero,
    by simp, fun v _ ↦ ((hasDerivAt_const v 1).sub (Real.hasDerivAt_cos v)).congr_deriv (by ring),
    fun v _ ↦ Real.hasDerivAt_sin v, fun v _ ↦ Real.hasDerivAt_cos v,
    Real.continuous_sin.neg.continuousOn,
    fun v hv ↦ ?_, fun v hv ↦ Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2,
    fun E hE ↦ ⟨-Real.arccos (1 - E), ?_, ?_⟩, fun E hE ↦ ⟨Real.arccos (1 - E), ?_, ?_⟩⟩
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hv.2) (by linarith [hv.1])
    rwa [Real.sin_neg, neg_pos] at hpos
  · exact ⟨by linarith [Real.arccos_lt_pi.mpr (by linarith [hE.2] : -1 < 1 - E)],
      by linarith [Real.arccos_pos.mpr (by linarith [hE.1] : 1 - E < 1)]⟩
  · rw [Real.cos_neg, Real.cos_arccos (by linarith [hE.2]) (by linarith [hE.1])]; ring
  · exact ⟨Real.arccos_pos.mpr (by linarith [hE.1]), Real.arccos_lt_pi.mpr (by linarith [hE.2])⟩
  · rw [Real.cos_arccos (by linarith [hE.2]) (by linarith [hE.1])]; ring

/-- Exact factorization `(1 - cos v) ^ 2 * (2 - cos v) > 0` of `chiconeNumerator` for the
mathematical pendulum `W(v) = 1 - cos v` on `(-π, π) \ {0}`. -/
theorem chiconeNumerator_pendulum_pos {v : ℝ} (hv : v ∈ Ioo (-Real.pi) Real.pi) (hne : v ≠ 0) :
    0 < chiconeNumerator (fun x ↦ 1 - Real.cos x) Real.sin Real.cos (fun x ↦ -Real.sin x) v := by
  rw [show chiconeNumerator (fun x ↦ 1 - Real.cos x) Real.sin Real.cos (fun x ↦ -Real.sin x) v =
      (1 - Real.cos v) ^ 2 * (2 - Real.cos v) by
    rw [chiconeNumerator_apply]
    calc 6 * (1 - Real.cos v) * Real.cos v ^ 2 - 3 * Real.sin v ^ 2 * Real.cos v -
          2 * (1 - Real.cos v) * Real.sin v * -Real.sin v
        = 6 * (1 - Real.cos v) * Real.cos v ^ 2 - 3 * (1 - Real.cos v ^ 2) * Real.cos v +
          2 * (1 - Real.cos v) * (1 - Real.cos v ^ 2) := by rw [← Real.sin_sq]; ring
      _ = (1 - Real.cos v) ^ 2 * (2 - Real.cos v) := by ring]
  have hcos_lt : Real.cos v < 1 := by
    by_contra hge; push Not at hge
    have hc1 : Real.cos v = 1 := le_antisymm (Real.cos_le_one v) hge
    exact (isHamiltonianWell_pendulum.deriv1_ne_zero hv hne)
      (by nlinarith [Real.sin_sq_add_cos_sq v, hc1])
  exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith [Real.cos_le_one v])

/-- Positive derivative `T'(E) > 0` of the pendulum period on `E ∈ (0, 2)` via Chicone's
monotonicity criterion. -/
theorem pendulum_period_hasDerivAt_pos {E : ℝ} (hE : E ∈ Ioo 0 2) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod (fun v ↦ 1 - Real.cos v) E'
        (chiconeInv (fun v ↦ 1 - Real.cos v) (-Real.pi) Real.pi 0 (-Real.sqrt E'))
        (chiconeInv (fun v ↦ 1 - Real.cos v) (-Real.pi) Real.pi 0 (Real.sqrt E')))
      (chiconePeriodDeriv (fun v ↦ 1 - Real.cos v) Real.sin Real.cos (fun v ↦ -Real.sin v)
        (-Real.pi) Real.pi 0 E) E ∧
      0 < chiconePeriodDeriv (fun v ↦ 1 - Real.cos v) Real.sin Real.cos (fun v ↦ -Real.sin v)
        (-Real.pi) Real.pi 0 E :=
  chicone_hasDerivAt_pos isHamiltonianWell_pendulum (fun _ hv hne ↦
    chiconeNumerator_pendulum_pos hv hne) hE

/-- Strict monotonicity of the mathematical pendulum period function on `E ∈ (0, 2)`. -/
theorem pendulum_period_strictMonoOn :
    StrictMonoOn (fun E ↦ hamiltonianPeriod (fun v ↦ 1 - Real.cos v) E
        (chiconeInv (fun v ↦ 1 - Real.cos v) (-Real.pi) Real.pi 0 (-Real.sqrt E))
        (chiconeInv (fun v ↦ 1 - Real.cos v) (-Real.pi) Real.pi 0 (Real.sqrt E)))
      (Ioo 0 2) :=
  chicone_strictMonoOn isHamiltonianWell_pendulum fun _ hv hne ↦
    chiconeNumerator_pendulum_pos hv hne

/-- Negative-sign sharpness witness: the hardening Duffing potential `W(v) = v ^ 2 / 2 + v ^ 4 / 4`
has `chiconeNumerator = -(3 / 2) * v ^ 4 * (1 - 4 * v ^ 2 - v ^ 4) < 0` on `(-2 / 5, 2 / 5) \ {0}`.
-/
theorem chiconeNumerator_quartic_neg {v : ℝ} (hv : v ∈ Ioo (-2 / 5 : ℝ) (2 / 5)) (hne : v ≠ 0) :
    chiconeNumerator (fun x ↦ x ^ 2 / 2 + x ^ 4 / 4) (fun x ↦ x + x ^ 3)
      (fun x ↦ 1 + 3 * x ^ 2) (fun x ↦ 6 * x) v < 0 := by
  rw [show chiconeNumerator (fun x ↦ x ^ 2 / 2 + x ^ 4 / 4) (fun x ↦ x + x ^ 3)
      (fun x ↦ 1 + 3 * x ^ 2) (fun x ↦ 6 * x) v =
      -(3 / 2 : ℝ) * v ^ 4 * (1 - 4 * v ^ 2 - v ^ 4) by rw [chiconeNumerator_apply]; ring]
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hne
  have hv2_lt : v ^ 2 < 4 / 25 := by nlinarith [hv.1, hv.2]
  have hv4_pos : 0 < v ^ 4 := by nlinarith
  have hpoly_pos : 0 < 1 - 4 * v ^ 2 - v ^ 4 := by nlinarith [sq_nonneg (v ^ 2)]
  nlinarith

/-- The hardening Duffing oscillator `W(v) = v ^ 2 / 2 + v ^ 4 / 4` has strictly decreasing period
on `E ∈ (0, 54 / 625)`. -/
theorem quartic_period_strictAntiOn :
    StrictAntiOn (fun E ↦ hamiltonianPeriod (fun v ↦ v ^ 2 / 2 + v ^ 4 / 4) E
        (chiconeInv (fun v ↦ v ^ 2 / 2 + v ^ 4 / 4) (-2 / 5) (2 / 5) 0 (-Real.sqrt E))
        (chiconeInv (fun v ↦ v ^ 2 / 2 + v ^ 4 / 4) (-2 / 5) (2 / 5) 0 (Real.sqrt E)))
      (Ioo 0 (54 / 625)) := by
  let W : ℝ → ℝ := fun v ↦ v ^ 2 / 2 + v ^ 4 / 4
  have hW_cont : Continuous W := by fun_prop
  have hw : IsHamiltonianWell W (fun v ↦ v + v ^ 3) (fun v ↦ 1 + 3 * v ^ 2) (fun v ↦ 6 * v)
      (-2 / 5) (2 / 5) 0 (54 / 625) :=
    ⟨by norm_num, by norm_num, by norm_num, by simp [W], by ring, by norm_num,
      fun v _ ↦ ((((hasDerivAt_id v).fun_pow 2).div_const 2).add
        (((hasDerivAt_id v).fun_pow 4).div_const 4)).congr_deriv (by dsimp; ring),
      fun v _ ↦ ((hasDerivAt_id v).add ((hasDerivAt_id v).fun_pow 3)).congr_deriv (by dsimp; ring),
      fun v _ ↦ ((hasDerivAt_const v 1).add (((hasDerivAt_id v).fun_pow 2).const_mul 3)
        ).congr_deriv (by dsimp; ring),
      (continuous_const.mul continuous_id).continuousOn,
      fun v hv ↦ by nlinarith [hv.2, sq_nonneg v], fun v hv ↦ by nlinarith [hv.1, sq_nonneg v],
      fun E hE ↦ intermediate_value_Ioo' (a := (-2 / 5 : ℝ)) (b := 0) (by norm_num)
        hW_cont.continuousOn (by simp only [W]; norm_num at hE ⊢; exact hE),
      fun E hE ↦ intermediate_value_Ioo (a := (0 : ℝ)) (b := 2 / 5) (by norm_num)
        hW_cont.continuousOn (by simp only [W]; norm_num at hE ⊢; exact hE)⟩
  exact chicone_strictAntiOn hw fun _ hv hne ↦ chiconeNumerator_quartic_neg hv hne

end ODE
