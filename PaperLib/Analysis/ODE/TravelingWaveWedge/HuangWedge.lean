module

public import PaperLib.Analysis.ODE.TravelingWaveWedge.Basic

import PaperLib.Analysis.ODE.TravelingWaveWedge.CriticalLimit
import PaperLib.Analysis.ODE.TravelingWaveWedge.WedgeShooting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Huang's Four-Dimensional Traveling-Wave Wedge Theorem and Speed-Threshold Sharpness

This module proves W. Huang's geometric wedge existence theorem for two-species reaction–diffusion
traveling-wave systems via `ODE.travWave4DField`, derives its general second-order `C²`
traveling-wave corollary, and establishes backward-time invariance of the linear wedge sector,
sharpness of the minimum wave-speed threshold `2 √(d g(u₁, 0))`, and satisfaction of all
hypotheses on an explicit cubic-Allee predator–prey model.

## Main results

* `ODE.huang_predatorPrey_wedge_orbit`: geometric wedge existence theorem (Huang 2016) producing a
  global 4D trajectory `Φ` of `ODE.travWave4DField` confined to `a ≤ X(t) ≤ u₁`,
  `0 < W(t) ≤ 2 m W₀`, `W(t) / 2 ≤ Z(t) ≤ m W(t)` with uniformly bounded `|Y(t)|` and
  `Φ(t) → (u₁, u₁, 0, 0)` as `t → -∞`.
* `ODE.exists_secondOrder_travelingWave_of_huangWedge`: corollary combining
  `ODE.huang_predatorPrey_wedge_orbit` with `ODE.secondOrder_of_hasDerivAt_travWave4DField` to
  obtain global `C²` traveling-wave profiles `(U, V)` with bounded `|U'|` and
  `(U, U', V, V') → (u₁, 0, 0, 0)` as `ξ → -∞`.
* `ODE.huangLinearWedge_backward_invariant`: backward-time invariance of
  `{0 < W, W / 2 ≤ Z ≤ m W}` under `ODE.huangLinearWedgeField`.
* `ODE.not_exists_positive_travelingWave_below_minSpeed_general`: hypothesis-sharpness theorem
  ruling out nonnegative nontrivial `C²` predator profiles connecting to `(u₁, 0)` at `ξ → -∞`
  when `0 < c < 2 √(d g(u₁, 0))`.
* `ODE.exists_cubicAllee_wedge_witness`: joint non-vacuity theorem verifying every hypothesis of
  `ODE.huang_predatorPrey_wedge_orbit` simultaneously on a concrete cubic-Allee and
  linear-predation pair.

## References

* W. Huang, *A geometric approach in the study of traveling wave solutions for some classes of
  non-monotone reaction–diffusion systems*, J. Differential Equations **260**(3) (2016),
  2190–2224, doi:10.1016/j.jde.2015.09.060.
* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

open Filter Set Topology

noncomputable section

namespace ODE

open PaperLib.ODE

/-! ### 1. Huang's Four-Dimensional Geometric Wedge Theorem and `C²` Wave Corollary -/

section WedgeTheorem

/-- **Huang's four-dimensional traveling-wave wedge orbit theorem** (Huang, *J. Differential
Equations* 260(3) (2016), 2190–2224, Theorem 2.1). Given `C¹` reaction functions `F₁, g` on an
open neighborhood `Ω` of `[a, u₁] × [0, 2 m W₀]` (`m = huangWedgeSlope c d`) satisfying the prey
barrier conditions on `X = a` and `X = u₁`, predator invasion positivity `0 < g(u₁, 0)` with
supercritical wave speed `4 d g(u₁, 0) ≤ c²`, and predator ceiling `g(X, W) ≤ 0` for `W ≥ W₀`,
there exists a global differentiable trajectory `Φ(t) = (X(t), Y(t), W(t), Z(t))` of
`ODE.travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d` such that
`a ≤ X(t) ≤ u₁`, `0 < W(t) ≤ 2 m W₀`, `W(t) / 2 ≤ Z(t) ≤ m W(t)` for all `t : ℝ`, `|Y(t)|` is
uniformly bounded, and `Φ(t) → (u₁, u₁, 0, 0)` as `t → -∞`. -/
public theorem huang_predatorPrey_wedge_orbit (F₁ g : ℝ × ℝ → ℝ) {d c a u₁ W₀ : ℝ}
    {Ω : Set (ℝ × ℝ)}
    (hd : 0 < d) (hc : 0 < c) (ha : 0 < a) (hau : a < u₁) (hW₀ : 0 < W₀)
    (hΩ_open : IsOpen Ω)
    (hΩ_sub : Icc a u₁ ×ˢ Icc 0 (2 * huangWedgeSlope c d * W₀) ⊆ Ω)
    (hF₁_cd : ContDiffOn ℝ 1 F₁ Ω) (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hF₁_left : ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀), 0 < F₁ (a, W))
    (hF₁_bot : ∀ X ∈ Ico a u₁, 0 < F₁ (X, 0))
    (hF₁_zero : F₁ (u₁, 0) = 0)
    (hF₁_deriv : deriv (fun u ↦ F₁ (u, 0)) u₁ < 0)
    (hF₁_right : ∀ W ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀), F₁ (u₁, W) < 0)
    (hg_pos : 0 < g (u₁, 0))
    (hg_speed : 4 * d * g (u₁, 0) ≤ c ^ 2)
    (hg_bounds : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀),
      -1 < g (X, W) ∧ g (X, W) ≤ g (u₁, 0))
    -- Retained verbatim for signature compatibility with Huang (2016) Theorem 2.1 and callers;
    -- the supercritical shooting + `c' ↓ c` compactness proof does not require strict inequality.
    (_hg_lt : ∀ X ∈ Ico a u₁, ∀ W ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀),
      g (X, W) < g (u₁, 0))
    (hg_nonpos : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc W₀ (2 * huangWedgeSlope c d * W₀),
      g (X, W) ≤ 0) :
    ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt Φ
        (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t) ∧
      (∀ t : ℝ, (Φ t).1 ∈ Icc a u₁ ∧
        (Φ t).2.2.1 ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀) ∧
        (Φ t).2.2.2 ∈ Icc ((Φ t).2.2.1 / 2) (huangWedgeSlope c d * (Φ t).2.2.1)) ∧
      (∃ B : ℝ, ∀ t : ℝ, |(Φ t).2.1| ≤ B) ∧
      Tendsto Φ atBot (nhds (u₁, u₁, 0, 0)) := by
  refine huangWedge_critical_limit F₁ g hd hc ha hau hW₀ hΩ_open hΩ_sub hF₁_cd hg_cd
    hF₁_bot hF₁_zero hg_pos ?_
  intro c' hcc'
  have hc' : 0 < c' := hc.trans hcc'
  have hm_le : huangWedgeSlope c' d ≤ huangWedgeSlope c d :=
    (huangWedgeSlope_strictAnti_left hd hc hcc').le
  have hW_le : 2 * huangWedgeSlope c' d * W₀ ≤ 2 * huangWedgeSlope c d * W₀ := by
    nlinarith [hW₀]
  have hspeed' : 4 * d * g (u₁, 0) < c' ^ 2 :=
    hg_speed.trans_lt (by nlinarith [hc, hcc'])
  exact huang_predatorPrey_wedge_orbit_strict F₁ g hd hc' ha hau hW₀ hΩ_open
    (fun q hq ↦ hΩ_sub ⟨hq.1, ⟨hq.2.1, hq.2.2.trans hW_le⟩⟩)
    hF₁_cd hg_cd
    (fun W hW ↦ hF₁_left W ⟨hW.1, hW.2.trans hW_le⟩)
    hF₁_bot hF₁_zero hF₁_deriv
    (fun W hW ↦ hF₁_right W ⟨hW.1, hW.2.trans hW_le⟩)
    hg_pos hspeed'
    (fun X hX W hW ↦ hg_bounds X hX W ⟨hW.1, hW.2.trans hW_le⟩)
    (fun X hX W hW ↦ hg_nonpos X hX W ⟨hW.1, hW.2.trans hW_le⟩)

/-- **Second-order `C²` traveling-wave existence from Huang's wedge** (Huang 2016). Under the
hypotheses of `ODE.huang_predatorPrey_wedge_orbit`, there exist global `C²` profiles
`U V : ℝ → ℝ` solving `c U'(ξ) = U''(ξ) + F₁(U(ξ), V(ξ))` and
`c V'(ξ) = d V''(ξ) + V(ξ) g(U(ξ), V(ξ))` with `a ≤ U(ξ) ≤ u₁`,
`0 < V(ξ) ≤ 2 * huangWedgeSlope c d * W₀`, uniformly bounded `|U'(ξ)|`, and
`(U(ξ), U'(ξ), V(ξ), V'(ξ)) → (u₁, 0, 0, 0)` as `ξ → -∞`. -/
public theorem exists_secondOrder_travelingWave_of_huangWedge
    (F₁ g : ℝ × ℝ → ℝ) {d c a u₁ W₀ : ℝ}
    {Ω : Set (ℝ × ℝ)}
    (hd : 0 < d) (hc : 0 < c) (ha : 0 < a) (hau : a < u₁) (hW₀ : 0 < W₀)
    (hΩ_open : IsOpen Ω)
    (hΩ_sub : Icc a u₁ ×ˢ Icc 0 (2 * huangWedgeSlope c d * W₀) ⊆ Ω)
    (hF₁_cd : ContDiffOn ℝ 1 F₁ Ω) (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hF₁_left : ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀), 0 < F₁ (a, W))
    (hF₁_bot : ∀ X ∈ Ico a u₁, 0 < F₁ (X, 0))
    (hF₁_zero : F₁ (u₁, 0) = 0)
    (hF₁_deriv : deriv (fun u ↦ F₁ (u, 0)) u₁ < 0)
    (hF₁_right : ∀ W ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀), F₁ (u₁, W) < 0)
    (hg_pos : 0 < g (u₁, 0))
    (hg_speed : 4 * d * g (u₁, 0) ≤ c ^ 2)
    (hg_bounds : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 (2 * huangWedgeSlope c d * W₀),
      -1 < g (X, W) ∧ g (X, W) ≤ g (u₁, 0))
    (hg_lt : ∀ X ∈ Ico a u₁, ∀ W ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀),
      g (X, W) < g (u₁, 0))
    (hg_nonpos : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc W₀ (2 * huangWedgeSlope c d * W₀),
      g (X, W) ≤ 0) :
    ∃ U V : ℝ → ℝ,
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀ ξ : ℝ, c * deriv U ξ = deriv (deriv U) ξ + F₁ (U ξ, V ξ)) ∧
      (∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + V ξ * g (U ξ, V ξ)) ∧
      (∀ ξ : ℝ, a ≤ U ξ ∧ U ξ ≤ u₁ ∧ 0 < V ξ ∧ V ξ ≤ 2 * huangWedgeSlope c d * W₀) ∧
      (∃ B : ℝ, ∀ ξ : ℝ, |deriv U ξ| ≤ B) ∧
      Tendsto (fun ξ ↦ (U ξ, deriv U ξ, V ξ, deriv V ξ)) atBot (nhds (u₁, 0, 0, 0)) := by
  obtain ⟨Φ, hΦ_ode, hΦ_box, ⟨B, hB⟩, hΦ_bot⟩ :=
    huang_predatorPrey_wedge_orbit F₁ g hd hc ha hau hW₀ hΩ_open hΩ_sub hF₁_cd hg_cd
      hF₁_left hF₁_bot hF₁_zero hF₁_deriv hF₁_right hg_pos hg_speed hg_bounds hg_lt hg_nonpos
  let U : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).1
  let V : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).2.2.1
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ_ode t).continuousAt
  have hX_cont : Continuous (fun t ↦ (Φ t).1) := continuous_fst.comp hΦ_cont
  have hW_cont : Continuous (fun t ↦ (Φ t).2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hΦ_cont))
  have hXW_mem : ∀ t : ℝ, ((Φ t).1, (Φ t).2.2.1) ∈ Ω := fun t ↦ by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _, _⟩ := hΦ_box t
    exact hΩ_sub ⟨⟨h1, h2⟩, ⟨h3.le, h4⟩⟩
  have hF₁_cont : Continuous (fun t ↦ F₁ ((Φ t).1, (Φ t).2.2.1)) :=
    hF₁_cd.continuousOn.comp_continuous (hX_cont.prodMk hW_cont) hXW_mem
  have hF₂_cont : Continuous (fun t ↦ (Φ t).2.2.1 * g ((Φ t).1, (Φ t).2.2.1)) :=
    hW_cont.mul (hg_cd.continuousOn.comp_continuous (hX_cont.prodMk hW_cont) hXW_mem)
  obtain ⟨hU_cd, hV_cd, hU_ode, hV_ode⟩ :=
    secondOrder_of_hasDerivAt_travWave4DField hc.ne' hd.ne' hΦ_ode hF₁_cont hF₂_cont
  have hX_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) t :=
    fun t ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ_ode t)
  have hW_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (Φ s).2.2.1) ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2)) t :=
    fun t ↦ by
      have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ_ode t)
      have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h3
  have hdU_eq : ∀ ξ : ℝ, deriv U ξ = c * ((Φ (ξ / c)).1 - (Φ (ξ / c)).2.1) := fun ξ ↦ by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) ξ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ξ).div_const c
    refine (((hX_deriv (ξ / c)).comp ξ hdiv).congr_deriv ?_).deriv
    field_simp [hc.ne']
  have hdV_eq : ∀ ξ : ℝ, deriv V ξ = (c / d) * ((Φ (ξ / c)).2.2.1 - (Φ (ξ / c)).2.2.2) :=
    fun ξ ↦ by
      have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) ξ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' ξ).div_const c
      refine (((hW_deriv (ξ / c)).comp ξ hdiv).congr_deriv ?_).deriv
      field_simp [hc.ne', hd.ne']
  refine ⟨U, V, hU_cd, hV_cd, hU_ode, hV_ode, fun ξ ↦ ?_, ⟨c * (u₁ + |B|), fun ξ ↦ ?_⟩, ?_⟩
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _, _⟩ := hΦ_box (ξ / c)
    exact ⟨h1, h2, h3, h4⟩
  · rw [hdU_eq ξ, abs_mul, abs_of_pos hc]
    obtain ⟨⟨hXa, hXu⟩, _, _⟩ := hΦ_box (ξ / c)
    have hX_abs : |(Φ (ξ / c)).1| ≤ u₁ := by
      rw [abs_of_pos (ha.trans_le hXa)]
      exact hXu
    have hY_abs : |(Φ (ξ / c)).2.1| ≤ |B| := (hB (ξ / c)).trans (le_abs_self B)
    have hsub : |(Φ (ξ / c)).1 - (Φ (ξ / c)).2.1| ≤ u₁ + |B| :=
      (abs_sub _ _).trans (add_le_add hX_abs hY_abs)
    exact mul_le_mul_of_nonneg_left hsub hc.le
  · let L : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun p ↦
      (p.1, c * (p.1 - p.2.1), p.2.2.1, (c / d) * (p.2.2.1 - p.2.2.2))
    have hL_cont : Continuous L :=
      continuous_fst.prodMk
        ((continuous_const.mul (continuous_fst.sub (continuous_fst.comp continuous_snd))).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
            (continuous_const.mul
              ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    have hL_eq : (fun ξ ↦ (U ξ, deriv U ξ, V ξ, deriv V ξ)) = fun ξ ↦ L (Φ (ξ / c)) := by
      funext ξ
      simp only [U, V, L, hdU_eq ξ, hdV_eq ξ]
    have hL_pt : L (u₁, u₁, 0, 0) = (u₁, 0, 0, 0) := by simp [L]
    have hdiv_bot : Tendsto (fun ξ : ℝ ↦ ξ / c) atBot atBot := tendsto_id.atBot_div_const hc
    rw [hL_eq, ← hL_pt]
    exact (hL_cont.tendsto (u₁, u₁, 0, 0)).comp (hΦ_bot.comp hdiv_bot)

end WedgeTheorem

/-! ### 2. Linear Wedge Invariance, Speed-Threshold Sharpness, and Cubic-Allee Example -/

section LinearWedgeAndSharpness

/-- **Linear wedge backward invariance**: any global solution `q(t) = (W(t), Z(t))` of
`ODE.huangLinearWedgeField c d` (`0 < c`, `0 < d`) whose terminal state `q(t₀)` lies in the wedge
sector `{0 < W, W / 2 ≤ Z ≤ m * W}` (`m = huangWedgeSlope c d`) remains inside
`{0 < W, W / 2 ≤ Z ≤ m * W}` for all backward times `t ≤ t₀` (with strict inequality
`W(t) / 2 < Z(t)` for every `t < t₀`). -/
public theorem huangLinearWedge_backward_invariant {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {q : ℝ → ℝ × ℝ} (hq : ∀ t : ℝ, HasDerivAt q (huangLinearWedgeField c d (q t)) t)
    {t₀ : ℝ} (hW₀ : 0 < (q t₀).1) (hZlo : (q t₀).1 / 2 ≤ (q t₀).2)
    (hZhi : (q t₀).2 ≤ huangWedgeSlope c d * (q t₀).1) :
    ∀ t ≤ t₀, 0 < (q t).1 ∧ (q t).1 / 2 ≤ (q t).2 ∧
      (q t).2 ≤ huangWedgeSlope c d * (q t).1 ∧ (t < t₀ → (q t).1 / 2 < (q t).2) := by
  let m : ℝ := huangWedgeSlope c d
  let A : ℝ := c ^ 2 / d
  let B : ℝ := 1 + c ^ 2 / (4 * d)
  let μ : ℝ := Real.sqrt (A * B)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hμ : 0 < μ := Real.sqrt_pos.mpr (mul_pos hA hB)
  have hW_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ (q x).1) ((c ^ 2 / d) * ((q s).1 - (q s).2)) s :=
    fun s ↦ by
      have h := hq s
      rw [huangLinearWedgeField_apply] at h
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hZ_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ (q x).2) (-(q s).1) s := fun s ↦ by
    have h := hq s
    rw [huangLinearWedgeField_apply] at h
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  let r : ℝ := c ^ 2 * m / d
  let G : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * ((q s).2 - m * (q s).1)
  have hm_eq : c ^ 2 * m * (m - 1) = d := by
    have h := huangWedgeSlope_eq hc hd
    field_simp [hd.ne'] at h
    exact h
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (-r * x)) (-r * Real.exp (-r * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-r)).exp
    have hΔ := (hZ_deriv s).sub ((hW_deriv s).const_mul m)
    refine (hexp.mul hΔ).congr_deriv ?_
    have hd0 : d ≠ 0 := hd.ne'
    calc (-r * Real.exp (-r * s)) * ((q s).2 - m * (q s).1) +
          Real.exp (-r * s) * (-(q s).1 - m * ((c ^ 2 / d) * ((q s).1 - (q s).2)))
        = Real.exp (-r * s) * ((c ^ 2 * m * (m - 1) - d) * (q s).1 / d) := by
            dsimp only [r]; field_simp [hd0]; ring
      _ = 0 := by rw [hm_eq, sub_self, zero_mul, zero_div, mul_zero]
  have hG_const : ∀ s : ℝ, G s = G t₀ := fun s ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hG_deriv x).differentiableAt)
      (fun x ↦ (hG_deriv x).deriv) s t₀
  let w : ℝ → ℝ := fun u ↦ (q (t₀ - u)).1
  let δ : ℝ → ℝ := fun u ↦ (q (t₀ - u)).2 - (q (t₀ - u)).1 / 2
  have hw_deriv : ∀ u : ℝ, HasDerivAt w (-(c ^ 2 / (2 * d)) * w u + A * δ u) u := fun u ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ t₀ - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub t₀
    refine ((hW_deriv (t₀ - u)).comp u hsub).congr_deriv ?_
    dsimp only [w, δ, A]
    field_simp [hd.ne']
    ring
  have hδ_deriv : ∀ u : ℝ, HasDerivAt δ (B * w u - (c ^ 2 / (2 * d)) * δ u) u := fun u ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ t₀ - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub t₀
    have hZ' := (hZ_deriv (t₀ - u)).comp u hsub
    have hW' := ((hW_deriv (t₀ - u)).comp u hsub).div_const 2
    refine (hZ'.sub hW').congr_deriv ?_
    dsimp only [w, δ, B]
    field_simp [hd.ne']
    ring
  let E : ℝ → ℝ := fun u ↦ Real.exp ((c ^ 2 / (2 * d)) * u)
  let P : ℝ → ℝ := fun u ↦ E u * (Real.sqrt B * w u + Real.sqrt A * δ u)
  let Q : ℝ → ℝ := fun u ↦ E u * (Real.sqrt B * w u - Real.sqrt A * δ u)
  have hE_deriv : ∀ u : ℝ, HasDerivAt E ((c ^ 2 / (2 * d)) * E u) u := fun u ↦ by
    have h := ((hasDerivAt_id' u).const_mul (c ^ 2 / (2 * d))).exp
    refine h.congr_deriv ?_
    dsimp only [E]; ring
  have hAB_eq : Real.sqrt B * A = μ * Real.sqrt A := by
    dsimp only [μ]
    rw [Real.sqrt_mul hA.le]
    calc Real.sqrt B * A = Real.sqrt B * (Real.sqrt A * Real.sqrt A) := by
          rw [Real.mul_self_sqrt hA.le]
      _ = Real.sqrt A * Real.sqrt B * Real.sqrt A := by ring
  have hBA_eq : Real.sqrt A * B = μ * Real.sqrt B := by
    dsimp only [μ]
    rw [Real.sqrt_mul hA.le]
    calc Real.sqrt A * B = Real.sqrt A * (Real.sqrt B * Real.sqrt B) := by
          rw [Real.mul_self_sqrt hB.le]
      _ = Real.sqrt A * Real.sqrt B * Real.sqrt B := by ring
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (μ * P u) u := fun u ↦ by
    have hlin : HasDerivAt (fun x ↦ Real.sqrt B * w x + Real.sqrt A * δ x)
        (Real.sqrt B * (-(c ^ 2 / (2 * d)) * w u + A * δ u) +
          Real.sqrt A * (B * w u - (c ^ 2 / (2 * d)) * δ u)) u :=
      ((hw_deriv u).const_mul (Real.sqrt B)).add ((hδ_deriv u).const_mul (Real.sqrt A))
    refine ((hE_deriv u).mul hlin).congr_deriv ?_
    dsimp only [P]
    calc (c ^ 2 / (2 * d) * E u) * (Real.sqrt B * w u + Real.sqrt A * δ u) +
          E u * (Real.sqrt B * (-(c ^ 2 / (2 * d)) * w u + A * δ u) +
            Real.sqrt A * (B * w u - c ^ 2 / (2 * d) * δ u))
        = E u * (Real.sqrt B * A * δ u + Real.sqrt A * B * w u) := by ring
      _ = E u * (μ * Real.sqrt A * δ u + μ * Real.sqrt B * w u) := by rw [hAB_eq, hBA_eq]
      _ = μ * (E u * (Real.sqrt B * w u + Real.sqrt A * δ u)) := by ring
  have hQ_deriv : ∀ u : ℝ, HasDerivAt Q (-(μ * Q u)) u := fun u ↦ by
    have hlin : HasDerivAt (fun x ↦ Real.sqrt B * w x - Real.sqrt A * δ x)
        (Real.sqrt B * (-(c ^ 2 / (2 * d)) * w u + A * δ u) -
          Real.sqrt A * (B * w u - (c ^ 2 / (2 * d)) * δ u)) u :=
      ((hw_deriv u).const_mul (Real.sqrt B)).sub ((hδ_deriv u).const_mul (Real.sqrt A))
    refine ((hE_deriv u).mul hlin).congr_deriv ?_
    dsimp only [Q]
    calc (c ^ 2 / (2 * d) * E u) * (Real.sqrt B * w u - Real.sqrt A * δ u) +
          E u * (Real.sqrt B * (-(c ^ 2 / (2 * d)) * w u + A * δ u) -
            Real.sqrt A * (B * w u - c ^ 2 / (2 * d) * δ u))
        = E u * (Real.sqrt B * A * δ u - Real.sqrt A * B * w u) := by ring
      _ = E u * (μ * Real.sqrt A * δ u - μ * Real.sqrt B * w u) := by rw [hAB_eq, hBA_eq]
      _ = -(μ * (E u * (Real.sqrt B * w u - Real.sqrt A * δ u))) := by ring
  have hP_eq : ∀ u : ℝ, P u = P 0 * Real.exp (μ * u) := fun u ↦ by
    have hder : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.exp (-μ * y) * P y) 0 x := fun x ↦ by
      have hexp : HasDerivAt (fun y ↦ Real.exp (-μ * y)) (-μ * Real.exp (-μ * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-μ)).exp
      refine (hexp.mul (hP_deriv x)).congr_deriv ?_
      ring
    have hc := is_const_of_deriv_eq_zero (fun x ↦ (hder x).differentiableAt)
      (fun x ↦ (hder x).deriv) u 0
    simp only [mul_zero, Real.exp_zero, one_mul] at hc
    calc P u = Real.exp (μ * u) * (Real.exp (-μ * u) * P u) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (μ * u) * P 0 := by rw [hc]
      _ = P 0 * Real.exp (μ * u) := by ring
  have hQ_eq : ∀ u : ℝ, Q u = Q 0 * Real.exp (-μ * u) := fun u ↦ by
    have hder : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.exp (μ * y) * Q y) 0 x := fun x ↦ by
      have hexp : HasDerivAt (fun y ↦ Real.exp (μ * y)) (μ * Real.exp (μ * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul μ).exp
      refine (hexp.mul (hQ_deriv x)).congr_deriv ?_
      ring
    have hc := is_const_of_deriv_eq_zero (fun x ↦ (hder x).differentiableAt)
      (fun x ↦ (hder x).deriv) u 0
    simp only [mul_zero, Real.exp_zero, one_mul] at hc
    calc Q u = Real.exp (-μ * u) * (Real.exp (μ * u) * Q u) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-μ * u) * Q 0 := by rw [hc]
      _ = Q 0 * Real.exp (-μ * u) := by ring
  have hδ₀ : 0 ≤ δ 0 := by dsimp only [δ]; simp only [sub_zero]; linarith
  have hw₀ : 0 < w 0 := by dsimp only [w]; simpa using hW₀
  have hP₀ : 0 < P 0 := by
    dsimp only [P, E]
    rw [mul_zero, Real.exp_zero, one_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (Real.sqrt_pos.mpr hB) hw₀)
      (mul_nonneg (Real.sqrt_pos.mpr hA).le hδ₀)
  have hPQ_add : 0 < P 0 + Q 0 := by
    have heq : P 0 + Q 0 = 2 * Real.sqrt B * w 0 := by
      dsimp only [P, Q, E]; rw [mul_zero, Real.exp_zero]; ring
    rw [heq]
    exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hB)) hw₀
  have hPQ_sub : 0 ≤ P 0 - Q 0 := by
    have heq : P 0 - Q 0 = 2 * Real.sqrt A * δ 0 := by
      dsimp only [P, Q, E]; rw [mul_zero, Real.exp_zero]; ring
    rw [heq]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_pos.mpr hA).le) hδ₀
  intro t ht
  let u : ℝ := t₀ - t
  have hu_nn : 0 ≤ u := sub_nonneg.mpr ht
  have htu : t₀ - u = t := by dsimp only [u]; ring
  have hexp_le : Real.exp (-μ * u) ≤ Real.exp (μ * u) :=
    Real.exp_le_exp.mpr (by nlinarith [hμ, hu_nn])
  have hW_pos_t : 0 < (q t).1 := by
    have hsum : P u + Q u = 2 * E u * Real.sqrt B * w u := by
      dsimp only [P, Q]; ring
    have hpos_sum : 0 < P u + Q u := by
      rw [hP_eq u, hQ_eq u]
      have h1 : (P 0 + Q 0) * Real.exp (-μ * u) ≤
          P 0 * Real.exp (μ * u) + Q 0 * Real.exp (-μ * u) := by
        linarith [mul_le_mul_of_nonneg_left hexp_le hP₀.le]
      exact lt_of_lt_of_le (mul_pos hPQ_add (Real.exp_pos _)) h1
    rw [hsum] at hpos_sum
    have hfac : 0 < 2 * E u * Real.sqrt B := by
      dsimp only [E]
      exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (Real.sqrt_pos.mpr hB)
    have hw_pos : 0 < w u := (mul_pos_iff_of_pos_left hfac).mp hpos_sum
    simpa only [w, htu] using hw_pos
  have hZlo_t : (q t).1 / 2 ≤ (q t).2 := by
    have hdiff : P u - Q u = 2 * E u * Real.sqrt A * δ u := by
      dsimp only [P, Q]; ring
    have hnn_diff : 0 ≤ P u - Q u := by
      rw [hP_eq u, hQ_eq u]
      have h1 : (P 0 - Q 0) * Real.exp (-μ * u) ≤
          P 0 * Real.exp (μ * u) - Q 0 * Real.exp (-μ * u) := by
        linarith [mul_le_mul_of_nonneg_left hexp_le hP₀.le]
      exact le_trans (mul_nonneg hPQ_sub (Real.exp_pos _).le) h1
    rw [hdiff] at hnn_diff
    have hfac : 0 < 2 * E u * Real.sqrt A := by
      dsimp only [E]
      exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (Real.sqrt_pos.mpr hA)
    have hδ_nn : 0 ≤ δ u := nonneg_of_mul_nonneg_right hnn_diff hfac
    dsimp only [δ] at hδ_nn
    rw [htu] at hδ_nn
    linarith
  have hZhi_t : (q t).2 ≤ m * (q t).1 := by
    have hGt := hG_const t
    have hGt₀ : G t₀ ≤ 0 := by
      dsimp only [G]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hZhi)
    have hΔt : (q t).2 - m * (q t).1 ≤ 0 :=
      nonpos_of_mul_nonpos_right (hGt ▸ hGt₀) (Real.exp_pos _)
    exact sub_nonpos.mp hΔt
  refine ⟨hW_pos_t, hZlo_t, hZhi_t, fun hlt ↦ ?_⟩
  have hu_pos : 0 < u := sub_pos.mpr hlt
  have hexp_lt : Real.exp (-μ * u) < Real.exp (μ * u) :=
    Real.exp_lt_exp.mpr (by nlinarith [hμ, hu_pos])
  have hdiff : P u - Q u = 2 * E u * Real.sqrt A * δ u := by
    dsimp only [P, Q]; ring
  have hpos_diff : 0 < P u - Q u := by
    rw [hP_eq u, hQ_eq u]
    have h1 : (P 0 - Q 0) * Real.exp (-μ * u) <
        P 0 * Real.exp (μ * u) - Q 0 * Real.exp (-μ * u) := by
      linarith [mul_lt_mul_of_pos_left hexp_lt hP₀]
    exact lt_of_le_of_lt (mul_nonneg hPQ_sub (Real.exp_pos _).le) h1
  rw [hdiff] at hpos_diff
  have hfac : 0 < 2 * E u * Real.sqrt A := by
    dsimp only [E]
    exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (Real.sqrt_pos.mpr hA)
  have hδ_pos : 0 < δ u := (mul_pos_iff_of_pos_left hfac).mp hpos_diff
  dsimp only [δ] at hδ_pos
  rw [htu] at hδ_pos
  linarith

/-- **Sharpness of the minimum wave-speed threshold**: for any continuous per-capita predator
growth function `g : ℝ × ℝ → ℝ` with `0 < g (u₁, 0)`, diffusivity `0 < d`, and subcritical wave
speed `0 < c < 2 * Real.sqrt (d * g (u₁, 0))` (equivalently `c ^ 2 < 4 * d * g (u₁, 0)`,
violating `hg_speed` in `ODE.huang_predatorPrey_wedge_orbit`), no continuous prey profile `U` and
nonnegative `C²` predator profile `V` with `(U(ξ), V(ξ)) → (u₁, 0)` as `ξ → -∞` and
`∃ ξ₀, 0 < V ξ₀` can solve `c * deriv V ξ = d * deriv (deriv V) ξ + V ξ * g (U ξ, V ξ)`. -/
public theorem not_exists_positive_travelingWave_below_minSpeed_general {g : ℝ × ℝ → ℝ}
    {d c u₁ : ℝ} (hd : 0 < d) (hc : 0 < c) (hg_cont : Continuous g)
    (hg_pos : 0 < g (u₁, 0)) (hspeed : c < 2 * Real.sqrt (d * g (u₁, 0))) :
    ¬ ∃ U V : ℝ → ℝ,
      Continuous U ∧ ContDiff ℝ 2 V ∧
      (∀ ξ : ℝ, 0 ≤ V ξ) ∧
      (∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + V ξ * g (U ξ, V ξ)) ∧
      Tendsto (fun ξ ↦ (U ξ, V ξ)) atBot (nhds (u₁, 0)) ∧
      ∃ ξ₀ : ℝ, 0 < V ξ₀ := by
  rintro ⟨U, V, hU_cont, hV_cd, hV_nn, hV_ode, hUV_bot, ξ₀, hVξ₀⟩
  let M : ℝ := g (u₁, 0) / d
  have hM : 0 < M := div_pos hg_pos hd
  have hspeed' : c < 2 * d * Real.sqrt M := by
    have heq : 2 * Real.sqrt (d * g (u₁, 0)) = 2 * d * Real.sqrt M := by
      have hd_eq : d * g (u₁, 0) = d ^ 2 * M := by
        dsimp only [M]; field_simp [hd.ne']
      rw [hd_eq, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
      ring
    rwa [← heq]
  let g' : ℝ → ℝ → ℝ := fun u v ↦ g (u, v)
  have hunc : Function.uncurry g' = g := funext fun ⟨_, _⟩ ↦ rfl
  have hg_at : ContinuousAt (Function.uncurry g') (u₁, 0) := by
    rw [hunc]
    exact hg_cont.continuousAt
  have hV_cont : Continuous V := (hV_cd.differentiable (by simp)).continuous
  have hg_comp : Continuous (fun ξ ↦ g' (U ξ) (V ξ)) :=
    hg_cont.comp (hU_cont.prodMk hV_cont)
  have hg_lim : g' u₁ 0 = d * M := by
    dsimp only [g', M]
    exact (mul_div_cancel₀ _ hd.ne').symm
  have hU_bot : Tendsto U atBot (nhds u₁) := (continuous_fst.tendsto (u₁, 0)).comp hUV_bot
  have hV_bot : Tendsto V atBot (nhds 0) := (continuous_snd.tendsto (u₁, 0)).comp hUV_bot
  have hV_zero := eq_zero_of_subcritical_waveSpeed hd hc hM hspeed' hV_cd hg_at hg_comp hg_lim
    hV_ode hU_bot hV_bot hV_nn ξ₀
  linarith

/-- **Cubic-Allee predator–prey model verification**: the concrete cubic strong-Allee prey
reaction `F₁(u, v) = 32 * u * (u - 1/4) * (1 - u) - u * v` and linear predator per-capita growth
`g(u, v) = (2 * u - 1 - v) / 5` with `d = 1`, `c = 3/2` (`m = 4/3`), `a = 1/2`, `u₁ = 1`,
`W₀ = 1`, and `Ω = Set.univ` satisfy every hypothesis of `ODE.huang_predatorPrey_wedge_orbit`
simultaneously. -/
public theorem exists_cubicAllee_wedge_witness :
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ 32 * p.1 * (p.1 - 1 / 4) * (1 - p.1) - p.1 * p.2
    let g : ℝ × ℝ → ℝ := fun p ↦ (2 * p.1 - 1 - p.2) / 5
    let d : ℝ := 1
    let c : ℝ := 3 / 2
    let a : ℝ := 1 / 2
    let u₁ : ℝ := 1
    let W₀ : ℝ := 1
    let Ω : Set (ℝ × ℝ) := Set.univ
    let m : ℝ := huangWedgeSlope c d
    0 < d ∧ 0 < c ∧ 0 < a ∧ a < u₁ ∧ 0 < W₀ ∧
      m = 4 / 3 ∧
      IsOpen Ω ∧
      Icc a u₁ ×ˢ Icc 0 (2 * m * W₀) ⊆ Ω ∧
      ContDiffOn ℝ 1 F₁ Ω ∧
      ContDiffOn ℝ 1 g Ω ∧
      (∀ W ∈ Icc 0 (2 * m * W₀), 0 < F₁ (a, W)) ∧
      (∀ X ∈ Ico a u₁, 0 < F₁ (X, 0)) ∧
      F₁ (u₁, 0) = 0 ∧
      deriv (fun u ↦ F₁ (u, 0)) u₁ < 0 ∧
      (∀ W ∈ Ioc 0 (2 * m * W₀), F₁ (u₁, W) < 0) ∧
      0 < g (u₁, 0) ∧
      4 * d * g (u₁, 0) ≤ c ^ 2 ∧
      (∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 (2 * m * W₀), -1 < g (X, W) ∧ g (X, W) ≤ g (u₁, 0)) ∧
      (∀ X ∈ Ico a u₁, ∀ W ∈ Ioc 0 (2 * m * W₀), g (X, W) < g (u₁, 0)) ∧
      (∀ X ∈ Icc a u₁, ∀ W ∈ Icc W₀ (2 * m * W₀), g (X, W) ≤ 0) := by
  intro F₁ g d c a u₁ W₀ Ω m
  have hm : m = 4 / 3 := by
    dsimp only [m, c, d]
    rw [huangWedgeSlope_def]
    have hsqrt : Real.sqrt ((3 / 2 : ℝ) ^ 4 + 4 * 1 * (3 / 2) ^ 2) = 15 / 4 := by
      rw [show (3 / 2 : ℝ) ^ 4 + 4 * 1 * (3 / 2) ^ 2 = (15 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hF₁_cd : ContDiffOn ℝ 1 F₁ Ω :=
    ((((contDiffOn_const.mul contDiffOn_fst).mul
      (contDiffOn_fst.sub contDiffOn_const)).mul
        (contDiffOn_const.sub contDiffOn_fst)).sub
          (contDiffOn_fst.mul contDiffOn_snd))
  have hg_cd : ContDiffOn ℝ 1 g Ω :=
    (((contDiffOn_const.mul contDiffOn_fst).sub contDiffOn_const).sub
      contDiffOn_snd).div_const 5
  have hF₁_deriv : deriv (fun u ↦ F₁ (u, 0)) u₁ < 0 := by
    have hfun : (fun u ↦ F₁ (u, 0)) = fun u : ℝ ↦ -32 * u ^ 3 + 40 * u ^ 2 - 8 * u := by
      funext u; dsimp only [F₁]; ring
    have hd3 : HasDerivAt (fun u : ℝ ↦ -32 * u ^ 3) (-32 * (3 * u₁ ^ 2)) u₁ := by
      simpa using (hasDerivAt_pow 3 u₁).const_mul (-32 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 40 * u ^ 2) (40 * (2 * u₁ ^ 1)) u₁ := by
      simpa using (hasDerivAt_pow 2 u₁).const_mul (40 : ℝ)
    have hd1 : HasDerivAt (fun u : ℝ ↦ 8 * u) 8 u₁ := by
      simpa using (hasDerivAt_id u₁).const_mul (8 : ℝ)
    have htot : HasDerivAt (fun u : ℝ ↦ -32 * u ^ 3 + 40 * u ^ 2 - 8 * u)
        (-32 * (3 * u₁ ^ 2) + 40 * (2 * u₁ ^ 1) - 8) u₁ :=
      (hd3.add hd2).sub hd1
    rw [hfun, htot.deriv]
    dsimp only [u₁]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hm, isOpen_univ,
    subset_univ _, hF₁_cd, hg_cd, ?_, ?_, ?_, hF₁_deriv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    rw [hm] at hW
    dsimp only [F₁, a, W₀] at hW ⊢
    linarith [hW.2]
  · intro X hX
    dsimp only [F₁, a, u₁] at hX ⊢
    have h1 : 0 < X := by linarith [hX.1]
    have h2 : 0 < X - 1 / 4 := by linarith [hX.1]
    have h3 : 0 < 1 - X := by linarith [hX.2]
    have hprod : 0 < 32 * X * (X - 1 / 4) * (1 - X) :=
      mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3
    linarith
  · dsimp only [F₁, u₁]; norm_num
  · intro W hW
    dsimp only [F₁, u₁]
    linarith [hW.1]
  · dsimp only [g, u₁]; norm_num
  · dsimp only [g, d, c, u₁]; norm_num
  · intro X hX W hW
    rw [hm] at hW
    dsimp only [g, a, u₁, W₀] at hX hW ⊢
    exact ⟨by linarith [hX.1, hW.2], by linarith [hX.2, hW.1]⟩
  · intro X hX W hW
    dsimp only [g, a, u₁] at hX hW ⊢
    linarith [hX.2, hW.1]
  · intro X hX W hW
    dsimp only [g, a, u₁, W₀] at hX hW ⊢
    linarith [hX.2, hW.1]

end LinearWedgeAndSharpness

end ODE
