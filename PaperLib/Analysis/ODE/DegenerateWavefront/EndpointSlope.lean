/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.Gluing

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Endpoint Slope Asymptotics at Degenerate Diffusivity Zeros

Asymptotic slope formulas for the flux quotient `z(r) / D(r)` and reconstructed profile derivative
`φ'(ξ)` as `φ(ξ) → γ` at a degenerate diffusivity zero `D(γ) = 0` with `g(γ) ≠ 0`:

1. When `z(q) < 0` and `D(q) = 0`, `z(r) / D(r) → -∞` (vertical slope).
2. When `z(q) = 0`, `D(q) = 0`, `g(q) > 0`, and `d = D'(q⁻) < 0`,
   `z(r) / (r - q) → s_+(q, c)` and `z(r) / D(r) → g(q) / s_-(q, c)`.
3. When `z(q) = 0`, `D(q) = 0`, `g(q) > 0`, and `D'(r) → 0` as `r → q⁻`:
   - if `c > h(q)`, `z(r) / D(r) → g(q) / (h(q) - c) = g(q) / s_-(q, c)`;
   - if `c ≤ h(q)`, `z(r) / D(r) → -∞`.
4. Unified `C¹` theorem `ODE.tendsto_flux_div_diffusivity_of_contDiffOn`, profile-coordinate
   translations via `ODE.tendsto_comp_invFunOn_*`, and reflected left-endpoint counterparts at `p`
   when `g(p) < 0`.

## Main declarations

* `ODE.tendsto_flux_div_sub_of_hasDerivWithinAt_neg`
* `ODE.tendsto_flux_div_diffusivity_of_hasDerivWithinAt_neg`
* `ODE.tendsto_flux_div_diffusivity_atBot_of_lt`
* `ODE.tendsto_flux_div_diffusivity_of_deriv_tendsto_zero_gt`
* `ODE.tendsto_flux_div_diffusivity_atBot_of_deriv_tendsto_zero_le`
* `ODE.tendsto_flux_div_diffusivity_of_contDiffOn`
* `ODE.tendsto_deriv_of_isClassicalTWOn_right_finite`,
  `ODE.tendsto_deriv_of_isClassicalTWOn_right_infinite`
* `ODE.tendsto_flux_div_diffusivity_left_of_contDiffOn`

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

section EndpointSlope

private lemma barrier_lt {a b L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ico a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ (f x = L → d < 0)) (ha : f a < L) :
    ∀ x ∈ Ico a b, f x < L := by
  by_contra h; push Not at h; obtain ⟨x₁, hx₁, hfx₁⟩ := h
  let S : Set ℝ := Icc a x₁ ∩ f ⁻¹' Ici L
  have hS_cl : IsClosed S :=
    (hf.mono (Icc_subset_Ico_right hx₁.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨x₁, ⟨hx₁.1, le_rfl⟩, hfx₁⟩
  have hS_bb : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  let x₀ := sInf S
  have hx₀_S : x₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bb
  have hax₀ : a < x₀ := lt_of_le_of_ne hx₀_S.1.1 fun h' ↦ by
    have hL : L ≤ f a := h' ▸ hx₀_S.2; linarith
  have hx₀b : x₀ < b := hx₀_S.1.2.trans_lt hx₁.2
  have hlt_left : ∀ t ∈ Ico a x₀, f t < L := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact ht.2.not_ge (csInf_le hS_bb ⟨⟨ht.1, ht.2.le.trans hx₀_S.1.2⟩, hge⟩)
  have hfx₀_le : f x₀ ≤ L := isClosed_Iic.mem_of_tendsto
    ((hf.continuousAt (Ico_mem_nhds hax₀ hx₀b)).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT hax₀) fun t ht ↦ (hlt_left t ⟨ht.1.le, ht.2⟩).le)
  have hfx₀ : f x₀ = L := le_antisymm hfx₀_le hx₀_S.2
  obtain ⟨d, hfd, hdn⟩ := hd x₀ ⟨hax₀, hx₀b⟩
  have hslope_pos : ∀ᶠ t in 𝓝[<] x₀, (0 : ℝ) ≤ (f t - f x₀) / (t - x₀) :=
    eventually_of_mem (Ioo_mem_nhdsLT hax₀) fun t ht ↦
      div_nonneg_of_nonpos (sub_nonpos.mpr ((hlt_left t ⟨ht.1.le, ht.2⟩).le.trans hfx₀.symm.le))
        (sub_nonpos.mpr ht.2.le)
  have hlim : Tendsto (fun t ↦ (f t - f x₀) / (t - x₀)) (𝓝[<] x₀) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hfd).mono_left
      (nhdsWithin_mono x₀ (s := Iio x₀) (t := {x₀}ᶜ) fun _ (ht : _ < x₀) ↦ ht.ne)).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hax₀) fun t _ ↦ by simp only [slope_def_field])
  exact (hdn hfx₀).not_ge (ge_of_tendsto hlim hslope_pos)

private lemma barrier_gt {a b L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ico a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ (f x = L → 0 < d)) (ha : L < f a) :
    ∀ x ∈ Ico a b, L < f x := fun x hx ↦ by
  have h := barrier_lt hf.neg (fun x hx' ↦ by
    obtain ⟨d, hfd, hdp⟩ := hd x hx'
    exact ⟨-d, hfd.neg, fun heq ↦ neg_lt_zero.mpr (hdp (by
      have h1 : (-f) x = -L := heq; dsimp at h1; linarith))⟩) (by dsimp; linarith) x hx
  have h1 : (-f) x < -L := h; dsimp at h1; linarith

private lemma tendsto_atTop_of_deriv_ge_inv {r₀ q C : ℝ} {f : ℝ → ℝ} (hrq : r₀ < q) (hC : 0 < C)
    (hf : ContinuousOn f (Ico r₀ q))
    (hd : ∀ r ∈ Ioo r₀ q, ∃ d, HasDerivAt f d r ∧ C / (q - r) ≤ d) :
    Tendsto f (𝓝[<] q) atTop := by
  have hbound : ∀ r ∈ Ico r₀ q, f r₀ + C * Real.log (q - r₀) - C * Real.log (q - r) ≤ f r := by
    intro r hr; rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · linarith
    · let g : ℝ → ℝ := fun t ↦ f t + C * Real.log (q - t)
      have hg_c : ContinuousOn g (Icc r₀ r) :=
        (hf.mono (Icc_subset_Ico_right hr.2)).add (continuousOn_const.mul
          (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
            fun t ht ↦ sub_ne_zero.mpr (ht.2.trans_lt hr.2).ne'))
      have hg_mono : MonotoneOn g (Icc r₀ r) := monotoneOn_of_deriv_nonneg (convex_Icc r₀ r) hg_c
        (fun t ht ↦ by
          have ht' : t ∈ Ioo r₀ r := by simpa only [interior_Icc] using ht
          obtain ⟨d, hfd, _⟩ := hd t ⟨ht'.1, ht'.2.trans hr.2⟩
          exact (hfd.add (((((hasDerivAt_id t).const_sub q).log
            (sub_ne_zero.mpr (ht'.2.trans hr.2).ne')).const_mul C))
            ).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Ioo r₀ r := by simpa only [interior_Icc] using ht
          obtain ⟨d, hfd, hle⟩ := hd t ⟨ht'.1, ht'.2.trans hr.2⟩
          have hgd : HasDerivAt g (d + C * (-1 / (q - t))) t := hfd.add
            ((((hasDerivAt_id t).const_sub q).log
              (sub_ne_zero.mpr (ht'.2.trans hr.2).ne')).const_mul C)
          rw [hgd.deriv]; have h1 : C * (-1 / (q - t)) = -(C / (q - t)) := by ring
          linarith
      have hle := hg_mono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
      dsimp only [g] at hle; linarith
  have hlim : Tendsto (fun r ↦ f r₀ + C * Real.log (q - r₀) - C * Real.log (q - r))
      (𝓝[<] q) atTop := by
    have hq0_0 : Tendsto (fun r ↦ q - r) (𝓝[<] q) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ q - r) (𝓝 q) (𝓝 (q - q)) :=
        (continuousAt_const (y := q)).sub (continuousAt_id : ContinuousAt (fun r : ℝ ↦ r) q)
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hq0 : Tendsto (fun r ↦ q - r) (𝓝[<] q) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨hq0_0, eventually_of_mem self_mem_nhdsWithin fun r (hr : r < q) ↦ sub_pos.mpr hr⟩
    have hneg := (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hq0)).const_mul_atTop hC
    refine (tendsto_const_nhds (x := f r₀ + C * Real.log (q - r₀))).add_atTop hneg |>.congr'
      (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_def]; ring
  exact tendsto_atTop_mono' (𝓝[<] q) (eventually_of_mem (Ico_mem_nhdsLT hrq) hbound) hlim

private lemma tendsto_atBot_of_deriv_le_inv {r₀ q C : ℝ} {f : ℝ → ℝ} (hrq : r₀ < q) (hC : 0 < C)
    (hf : ContinuousOn f (Ico r₀ q))
    (hd : ∀ r ∈ Ioo r₀ q, ∃ d, HasDerivAt f d r ∧ d ≤ -C / (q - r)) :
    Tendsto f (𝓝[<] q) atBot := by
  have h := tendsto_atTop_of_deriv_ge_inv hrq hC hf.neg fun r hr ↦ by
    obtain ⟨d, hfd, hle⟩ := hd r hr
    exact ⟨-d, hfd.neg, by rw [neg_div] at hle; linarith⟩
  simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using tendsto_neg_atTop_atBot.comp h

private lemma bound_flux_div_sub {h D g z : ℝ → ℝ} {c p q r₀ C_D : ℝ} (hr₀ : r₀ ∈ Ioo p q)
    (hh : ContinuousOn h (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hz : IsFirstOrderFluxSol h D g c p q z) (hzq : z q = 0) (hCD : 0 ≤ C_D)
    (hD_bnd : ∀ r ∈ Ico r₀ q, |D r| ≤ C_D * (q - r)) :
    ∃ C > 0, ∀ r ∈ Ico r₀ q, |z r| ≤ C * (q - r) := by
  obtain ⟨r₁, -, hr₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hr₀.1.trans hr₀.2).le)
    (f := fun x ↦ |h x - c|) (continuous_abs.comp_continuousOn (hh.sub continuousOn_const))
  obtain ⟨r₂, -, hr₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hr₀.1.trans hr₀.2).le)
    (f := fun x ↦ |g x|) (continuous_abs.comp_continuousOn hg)
  let M : ℝ := |h r₁ - c|; let G : ℝ := |g r₂|
  have hM : 0 ≤ M := abs_nonneg _; have hG : 0 ≤ G := abs_nonneg _
  let C : ℝ := M + Real.sqrt (M ^ 2 + C_D * G) + 1
  refine ⟨C, by positivity, fun r hr ↦ ?_⟩
  have hIcc_rq : Icc r q ⊆ Icc p q := fun t ht ↦ ⟨(hr₀.1.le.trans hr.1).trans ht.1, ht.2⟩
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.2.le)
    (f := fun x ↦ |z x|) (continuous_abs.comp_continuousOn (hz.continuousOn.mono hIcc_rq))
  let S : ℝ := |z s₀|
  have hrS : |z r| ≤ S := hs₀_max ⟨le_rfl, hr.2.le⟩
  rcases eq_or_lt_of_le hs₀.2 with hsq | hsq
  · have hS0 : S = 0 := by dsimp [S]; rw [hsq, hzq, abs_zero]
    rw [hS0] at hrS; exact hrS.trans (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le))
  · let Φ : ℝ → ℝ := fun t ↦ z t ^ 2 / 2 - M * S * (q - t) - (C_D * G / 2) * (q - t) ^ 2
    have hIcc_sq : Icc s₀ q ⊆ Icc p q := fun t ht ↦ hIcc_rq ⟨hs₀.1.trans ht.1, ht.2⟩
    have hΦ_c : ContinuousOn Φ (Icc s₀ q) :=
      ((((hz.continuousOn.mono hIcc_sq).pow 2).div_const 2).sub
        (continuousOn_const.mul (continuous_const.sub continuous_id).continuousOn)).sub
        (continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.pow 2))
    have hΦ_d : ∀ t ∈ Ioo s₀ q, HasDerivAt Φ ((h t - c) * z t - D t * g t - M * S * (-1) -
        (C_D * G / 2) * (2 * (q - t) ^ 1 * (-1))) t := fun t ht ↦ by
      have hp_r : p < r := hr₀.1.trans_le hr.1
      have hr_t : r < t := hs₀.1.trans_lt ht.1
      have ht_pq : t ∈ Ioo p q := ⟨hp_r.trans hr_t, ht.2⟩
      have h1 := hz.hasDerivAt_half_sq ht_pq
      have h2 := ((hasDerivAt_id t).const_sub q).const_mul (M * S)
      have h3 := ((((hasDerivAt_id t).const_sub q).pow 2).const_mul (C_D * G / 2)).congr_deriv
        (by ring : (C_D * G / 2) * (2 * (q - t) ^ (2 - 1) * (-1)) =
          (C_D * G / 2) * (2 * (q - t) ^ 1 * (-1)))
      exact (h1.sub h2).sub h3
    have hΦ_mono : MonotoneOn Φ (Icc s₀ q) := monotoneOn_of_deriv_nonneg (convex_Icc s₀ q) hΦ_c
      (fun t ht ↦
        (hΦ_d t (by simpa only [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo s₀ q := by simpa only [interior_Icc] using ht
        have ht_rq : t ∈ Icc r q := ⟨hs₀.1.trans ht'.1.le, ht'.2.le⟩
        rw [(hΦ_d t ht').deriv]
        have h1 : -(M * S) ≤ (h t - c) * z t := (abs_le.mp (by
          rw [abs_mul]; exact mul_le_mul (hr₁ (hIcc_rq ht_rq)) (hs₀_max ht_rq) (abs_nonneg _) hM)).1
        have h2 : D t * g t ≤ C_D * G * (q - t) := (abs_le.mp (by
          rw [abs_mul]; exact (mul_le_mul (hD_bnd t ⟨hr.1.trans (hs₀.1.trans_lt ht'.1).le, ht'.2⟩)
            (hr₂ (hIcc_rq ht_rq)) (abs_nonneg _)
            (mul_nonneg hCD (sub_nonneg.mpr ht'.2.le))).trans_eq (by ring))).2
        have h3 : (h t - c) * z t - D t * g t - M * S * (-1) -
            (C_D * G / 2) * (2 * (q - t) ^ 1 * (-1)) =
            ((h t - c) * z t + M * S) + (C_D * G * (q - t) - D t * g t) := by ring
        linarith)
    have hΦ_le := hΦ_mono (left_mem_Icc.mpr hsq.le) (right_mem_Icc.mpr hsq.le) hsq.le
    dsimp only [Φ] at hΦ_le
    have hΦ_q : 0 ^ 2 / 2 - M * S * (q - q) - C_D * G / 2 * (q - q) ^ 2 = 0 := by ring
    rw [hzq, hΦ_q] at hΦ_le
    have hS2 : S ^ 2 / 2 ≤ M * S * (q - r) + (C_D * G / 2) * (q - r) ^ 2 := by
      have hSsq : S ^ 2 = z s₀ ^ 2 := by dsimp [S]; rw [sq_abs]
      rw [hSsq]
      have hqt : q - s₀ ≤ q - r := by linarith [hs₀.1]
      have hqt_nn : 0 ≤ q - s₀ := sub_nonneg.mpr hsq.le
      nlinarith [mul_le_mul_of_nonneg_left hqt (mul_nonneg hM (abs_nonneg (z s₀))),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqt_nn hqt 2) (by positivity : 0 ≤ C_D * G / 2)]
    have hquad : (S - M * (q - r)) ^ 2 ≤ (Real.sqrt (M ^ 2 + C_D * G) * (q - r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    have hS_le := (abs_le_of_sq_le_sq' hquad (mul_nonneg (Real.sqrt_nonneg _)
      (sub_nonneg.mpr hr.2.le))).2
    calc |z r| ≤ S := hrS
      _ ≤ (M + Real.sqrt (M ^ 2 + C_D * G)) * (q - r) := by linarith
      _ ≤ C * (q - r) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sub_nonneg.mpr hr.2.le)

private lemma absurd_bound_of_deriv_tendsto_atTop {h D g : ℝ → ℝ} {c p q r₀ C : ℝ} {z : ℝ → ℝ}
    (hr₀ : r₀ ∈ Ioo p q) (hz : IsFirstOrderFluxSol h D g c p q z) (hzq : z q = 0)
    (hbnd : ∀ r ∈ Ico r₀ q, |z r| ≤ C * (q - r))
    (hbig : ∃ r₁ ∈ Ico r₀ q, ∀ r ∈ Ioo r₁ q, C + 1 < h r - c - D r * g r / z r) : False := by
  obtain ⟨r₁, hr₁, hr_big⟩ := hbig
  let r := (r₁ + q) / 2
  have hrq : r < q := by dsimp [r]; linarith [hr₁.2]
  have hrr₁ : r₁ < r := by dsimp [r]; linarith [hr₁.2]
  have hIcc : Icc r q ⊆ Icc p q :=
    fun s hs ↦ ⟨(hr₀.1.le.trans hr₁.1).trans (hrr₁.le.trans hs.1), hs.2⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope z (fun s ↦ h s - c - D s * g s / z s) hrq
    (hz.continuousOn.mono hIcc)
    fun s hs ↦ hz.hasDerivAt ⟨(hr₀.1.trans_le hr₁.1).trans (hrr₁.trans hs.1), hs.2⟩
  have h1 : C + 1 < (z q - z r) / (q - r) := by
    rw [← hslope]; exact hr_big ξ ⟨hrr₁.trans hξ.1, hξ.2⟩
  have h2 := hbnd r ⟨hr₁.1.trans hrr₁.le, hrq⟩
  rw [hzq, zero_sub] at h1
  rw [abs_of_neg (hz.neg ⟨(hr₀.1.trans_le hr₁.1).trans hrr₁, hrq⟩)] at h2
  have hq : 0 < q - r := sub_pos.mpr hrq
  rw [lt_div_iff₀ hq] at h1; linarith

private lemma tendsto_nhdsLT_of_continuousOn_Icc {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) : Tendsto f (𝓝[<] q) (𝓝 (f q)) :=
  (hf.continuousWithinAt (right_mem_Icc.mpr hpq.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))

/-- **Endpoint quotient limit for `d = D'(q⁻) < 0`**: `z r / (r - q) → s_+(q, c)` as `r → q⁻`. -/
theorem tendsto_flux_div_sub_of_hasDerivWithinAt_neg {h D g z : ℝ → ℝ} {c p q d : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hz : IsFirstOrderFluxSol h D g c p q z) (hDq : D q = 0) (hzq : z q = 0) (hgq : 0 < g q)
    (hd_neg : d < 0) (hd : HasDerivWithinAt D d (Iic q) q) :
    Tendsto (fun r ↦ z r / (r - q)) (𝓝[<] q) (𝓝 (quadRootPlus d (g q) (h q) c)) := by
  let k : ℝ → ℝ := fun r ↦ z r / (r - q)
  have hD_lim : Tendsto (fun r ↦ D r / (r - q)) (𝓝[<] q) (𝓝 d) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono q (s := Iio q) (t := Iic q \ {q})
        fun _ hr ↦ ⟨le_of_lt hr, ne_of_lt hr⟩)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r (_ : r < q) ↦ by
        simp [slope_def_field, hDq, div_eq_inv_mul])
  obtain ⟨r₀', hr₀', hD_r₀'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (hD_lim.eventually (Metric.ball_mem_nhds d one_pos))
  let r₀ := max ((p + q) / 2) r₀'
  have hr₀ : r₀ ∈ Ioo p q := ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) hr₀'⟩
  have hD_bnd : ∀ r ∈ Ico r₀ q, |D r| ≤ (|d| + 1) * (q - r) := fun r hr ↦ by
    have hball := Metric.mem_ball.mp (hD_r₀' ⟨(le_max_right _ _).trans hr.1, hr.2⟩)
    rw [Real.dist_eq] at hball
    have h1 : |D r / (r - q)| ≤ |d| + 1 := by linarith [abs_sub_abs_le_abs_sub (D r / (r - q)) d]
    rw [abs_div, abs_of_neg (sub_neg.mpr hr.2), neg_sub, div_le_iff₀ (sub_pos.mpr hr.2)] at h1
    exact h1
  obtain ⟨C, hC, hk_bnd⟩ := bound_flux_div_sub hr₀ hh hg hz hzq (by positivity) hD_bnd
  have hk_d : ∀ r ∈ Ioo p q, HasDerivAt k
      ((k r ^ 2 - (h r - c) * k r + (D r / (r - q)) * g r) / (k r * (q - r))) r := fun r hr ↦ by
    have hne : r - q ≠ 0 := sub_ne_zero.mpr hr.2.ne
    have hne2 : q - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have hne3 : -r + q ≠ 0 := by linarith [hr.2]
    have hk_ne : k r ≠ 0 := div_ne_zero (hz.ne_zero hr) hne
    refine ((hz.hasDerivAt hr).div ((hasDerivAt_id r).sub_const q) hne).congr_deriv ?_
    have hk_eq : z r = k r * (r - q) := by dsimp [k]; field_simp
    dsimp only [id]; rw [hk_eq]; field_simp; ring
  have hk_c : ∀ a ∈ Ioo p q, ContinuousOn k (Ico a q) := fun a ha r hr ↦
    ((hz.continuousOn.continuousAt (Icc_mem_nhds (ha.1.trans_le hr.1) hr.2)).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hr.2.ne)).continuousWithinAt
  have hk_pos : ∀ r ∈ Ioo p q, 0 < k r := fun r hr ↦
    div_pos_of_neg_of_neg (hz.neg hr) (sub_neg.mpr hr.2)
  have hk_leC : ∀ r ∈ Ico r₀ q, k r ≤ C := fun r hr ↦ by
    have h1 := hk_bnd r hr
    rw [abs_of_neg (hz.neg ⟨hr₀.1.trans_le hr.1, hr.2⟩)] at h1
    rw [show k r = (-z r) / (q - r) by dsimp [k]; rw [neg_div, ← div_neg, neg_sub]]
    exact (div_le_iff₀ (sub_pos.mpr hr.2)).mpr (by linarith)
  have hdisc : 4 * d * g q ≤ (h q - c) ^ 2 := by nlinarith [mul_neg_of_neg_of_pos hd_neg hgq]
  let sM := quadRootMinus d (g q) (h q) c; let sP := quadRootPlus d (g q) (h q) c
  have hs_neg : sM < 0 := quadRootMinus_neg (Or.inr (mul_neg_of_neg_of_pos hd_neg hgq))
  have hs_mul : sM * sP = d * g q := quadRootMinus_mul_quadRootPlus hdisc
  have hs_sum : sM + sP = h q - c := quadRootMinus_add_quadRootPlus d (g q) (h q) c
  have hs_pos : 0 < sP := pos_of_mul_neg_right
    (by rw [hs_mul]; exact mul_neg_of_neg_of_pos hd_neg hgq) hs_neg.le
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' := min ε (sP / 2); have hε' : 0 < ε' := lt_min hε (half_pos hs_pos)
  let δ_q := min ((sP - sM) * (ε' / 4)) ((-sM) * (ε' / 4))
  have hδ_q : 0 < δ_q := lt_min (mul_pos (sub_pos.mpr (hs_neg.trans hs_pos)) (by positivity))
    (mul_pos (neg_pos.mpr hs_neg) (by positivity))
  let δ := min (1 / 2) (min (δ_q / (6 * (C + sP + 1))) (δ_q / (6 * (|g q| + |d| + 1))))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (div_pos hδ_q (by positivity))
    (div_pos hδ_q (by positivity)))
  have h_ev : ∀ᶠ r in 𝓝[<] q, |h r - h q| < δ ∧ |D r / (r - q) - d| < δ ∧ |g r - g q| < δ :=
    (((tendsto_nhdsLT_of_continuousOn_Icc hpq hh).eventually (Metric.ball_mem_nhds (h q) hδ)).and
      ((hD_lim.eventually (Metric.ball_mem_nhds d hδ)).and
      ((tendsto_nhdsLT_of_continuousOn_Icc hpq hg).eventually (Metric.ball_mem_nhds (g q) hδ)))
    ).mono fun r ⟨h1, h2, h3⟩ ↦
      ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2,
       by simpa [Real.dist_eq] using h3⟩
  obtain ⟨r₁', hr₁', hsub_ev⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h_ev
  let r₁ := max r₀ r₁'
  have hr₁_oo : r₁ ∈ Ioo p q := ⟨hr₀.1.trans_le (le_max_left _ _), max_lt hr₀.2 hr₁'⟩
  have hquad_err : ∀ r ∈ Ico r₁ q, ∀ s : ℝ, 0 ≤ s → s ≤ C + sP + 1 →
      |(s ^ 2 - (h r - c) * s + (D r / (r - q)) * g r) - (s - sM) * (s - sP)| ≤ δ_q / 2 := by
    intro r hr s hs0 hsC
    obtain ⟨hh_e, hD_e, hg_e⟩ := hsub_ev ⟨(le_max_right _ _).trans hr.1, hr.2⟩
    have hid : (s - sM) * (s - sP) = s ^ 2 - (h q - c) * s + d * g q := by
      rw [← hs_sum, ← hs_mul]; ring
    rw [hid, show s ^ 2 - (h r - c) * s + (D r / (r - q)) * g r -
        (s ^ 2 - (h q - c) * s + d * g q) =
        -(h r - h q) * s + (D r / (r - q) - d) * g q + (D r / (r - q)) * (g r - g q) by ring]
    have hδ0 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ1 : δ ≤ δ_q / (6 * (C + sP + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ δ_q / (6 * (|g q| + |d| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hDr_le : |D r / (r - q)| ≤ |d| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (D r / (r - q)) d]
    have ht1 : |-(h r - h q) * s| ≤ δ_q / 6 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hs0]
      exact (mul_le_mul hh_e.le hsC hs0 (by positivity)).trans (by
        calc δ * (C + sP + 1) ≤ (δ_q / (6 * (C + sP + 1))) * (C + sP + 1) :=
              mul_le_mul_of_nonneg_right hδ1 (by positivity)
          _ = δ_q / 6 := by field_simp)
    have ht2 : |(D r / (r - q) - d) * g q| ≤ δ_q / 6 := by
      rw [abs_mul]; exact (mul_le_mul hD_e.le le_rfl (abs_nonneg _) (by positivity)).trans (by
        calc δ * |g q| ≤ (δ_q / (6 * (|g q| + |d| + 1))) * (|g q| + |d| + 1) :=
              mul_le_mul hδ2 (by linarith [abs_nonneg d]) (abs_nonneg _) (by positivity)
          _ = δ_q / 6 := by field_simp)
    have ht3 : |(D r / (r - q)) * (g r - g q)| ≤ δ_q / 6 := by
      rw [abs_mul]; exact (mul_le_mul hDr_le hg_e.le (abs_nonneg _) (by positivity)).trans (by
        calc (|d| + 1) * δ ≤ (|g q| + |d| + 1) * (δ_q / (6 * (|g q| + |d| + 1))) :=
              mul_le_mul (by linarith [abs_nonneg (g q)]) hδ2 hδ.le (by positivity)
          _ = δ_q / 6 := by field_simp)
    linarith [abs_add_le (-(h r - h q) * s + (D r / (r - q) - d) * g q)
        (D r / (r - q) * (g r - g q)),
      abs_add_le (-(h r - h q) * s) ((D r / (r - q) - d) * g q)]
  refine eventually_of_mem (Ico_mem_nhdsLT hr₁_oo.2) fun r hr ↦ ?_
  have hr_oo : r ∈ Ioo p q := ⟨hr₁_oo.1.trans_le hr.1, hr.2⟩
  have hk_r_leC : k r ≤ C := hk_leC r ⟨(le_max_left _ _).trans hr.1, hr.2⟩
  have hnot_hi : ¬ (sP + ε' / 2 ≤ k r) := by
    intro hge; let L := sP + ε' / 4
    have hL_gt : L < k r := by dsimp [L]; linarith
    have hL_leC : L ≤ C + sP + 1 := by dsimp [L]; linarith [show ε' ≤ sP / 2 from min_le_right _ _]
    have h_bar : ∀ t ∈ Ico r q, L < k t := barrier_gt (hk_c r hr_oo) (fun t ht ↦ by
      have ht_oo : t ∈ Ioo p q := ⟨hr_oo.1.trans ht.1, ht.2⟩
      refine ⟨_, hk_d t ht_oo, fun hkt ↦ ?_⟩
      have herr := hquad_err t ⟨hr.1.trans ht.1.le, ht.2⟩ (k t) (hk_pos t ht_oo).le
        (hkt ▸ hL_leC)
      have h1 : L - sP = ε' / 4 := by dsimp [L]; ring
      have h2 : sP - sM ≤ L - sM := by dsimp [L]; linarith
      have hfac : δ_q ≤ (k t - sM) * (k t - sP) := by
        rw [hkt, h1]; exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hnum : δ_q / 2 ≤ k t ^ 2 - (h t - c) * k t + (D t / (t - q)) * g t := by
        linarith [(abs_le.mp herr).1]
      exact div_pos (by linarith) (mul_pos (hk_pos t ht_oo) (sub_pos.mpr ht.2))) hL_gt
    have h_atTop : Tendsto k (𝓝[<] q) atTop := tendsto_atTop_of_deriv_ge_inv hr.2
      (div_pos (half_pos hδ_q) hC) (hk_c r hr_oo) fun t ht ↦ by
      have ht_oo : t ∈ Ioo p q := ⟨hr_oo.1.trans ht.1, ht.2⟩
      have ht_leC : k t ≤ C := hk_leC t ⟨(le_max_left _ _).trans (hr.1.trans ht.1.le), ht.2⟩
      have herr := hquad_err t ⟨hr.1.trans ht.1.le, ht.2⟩ (k t) (hk_pos t ht_oo).le (by linarith)
      have hLt : sP + ε' / 4 < k t := h_bar t ⟨ht.1.le, ht.2⟩
      have hfac : δ_q ≤ (k t - sM) * (k t - sP) := (min_le_left _ _).trans
        (mul_le_mul (by linarith [hs_neg]) (by linarith) (by positivity)
          (by linarith [hs_neg, hk_pos t ht_oo]))
      have hnum : δ_q / 2 ≤ k t ^ 2 - (h t - c) * k t + (D t / (t - q)) * g t := by
        linarith [(abs_le.mp herr).1]
      refine ⟨_, hk_d t ht_oo, ?_⟩
      rw [div_div, div_le_div_iff₀ (mul_pos hC (sub_pos.mpr ht.2))
        (mul_pos (hk_pos t ht_oo) (sub_pos.mpr ht.2))]
      have hm1 := mul_le_mul_of_nonneg_right hnum (mul_pos hC (sub_pos.mpr ht.2)).le
      have hm2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht_leC (sub_pos.mpr ht.2).le) (half_pos hδ_q).le
      exact hm2.trans hm1
    obtain ⟨t, ht_gt, ht_r₀⟩ := (h_atTop.eventually (eventually_gt_atTop C) |>.and
      (Ico_mem_nhdsLT hr₀.2)).exists
    exact ht_gt.not_ge (hk_leC t ht_r₀)
  have hnot_lo : ¬ (k r ≤ sP - ε' / 2) := by
    intro hle; let L := sP - ε' / 4
    have hL_pos : 0 < L := by dsimp [L]; linarith [show ε' ≤ sP / 2 from min_le_right _ _]
    have hL_lt : k r < L := by dsimp [L]; linarith
    have h_bar : ∀ t ∈ Ico r q, k t < L := barrier_lt (hk_c r hr_oo) (fun t ht ↦ by
      have ht_oo : t ∈ Ioo p q := ⟨hr_oo.1.trans ht.1, ht.2⟩
      refine ⟨_, hk_d t ht_oo, fun hkt ↦ ?_⟩
      have herr := hquad_err t ⟨hr.1.trans ht.1.le, ht.2⟩ (k t) (hk_pos t ht_oo).le
        (by rw [hkt]; dsimp [L]; linarith)
      have h1 : (L - sM) * (L - sP) = -(L - sM) * (sP - L) := by ring
      have hL1 : sP - L = ε' / 4 := by dsimp [L]; ring
      have hL2 : -sM ≤ L - sM := by dsimp [L]; linarith [hL_pos]
      have hfac : (k t - sM) * (k t - sP) ≤ -δ_q := by
        rw [hkt, h1, hL1]
        have h2 := min_le_right ((sP - sM) * (ε' / 4)) ((-sM) * (ε' / 4))
        dsimp [δ_q] at h2 ⊢; nlinarith [hs_neg]
      have hnum : k t ^ 2 - (h t - c) * k t + (D t / (t - q)) * g t ≤ -δ_q / 2 := by
        linarith [(abs_le.mp herr).2]
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos (hk_pos t ht_oo) (sub_pos.mpr ht.2))) hL_lt
    have h_atBot : Tendsto k (𝓝[<] q) atBot := tendsto_atBot_of_deriv_le_inv hr.2
      (div_pos (half_pos hδ_q) hC) (hk_c r hr_oo) fun t ht ↦ by
      have ht_oo : t ∈ Ioo p q := ⟨hr_oo.1.trans ht.1, ht.2⟩
      have ht_leC : k t ≤ C := hk_leC t ⟨(le_max_left _ _).trans (hr.1.trans ht.1.le), ht.2⟩
      have herr := hquad_err t ⟨hr.1.trans ht.1.le, ht.2⟩ (k t) (hk_pos t ht_oo).le (by linarith)
      have htL : k t < sP - ε' / 4 := h_bar t ⟨ht.1.le, ht.2⟩
      have hfac : (k t - sM) * (k t - sP) ≤ -δ_q := by
        have h1 : (k t - sM) * (k t - sP) = -(k t - sM) * (sP - k t) := by ring
        rw [h1]; have h2 := min_le_right ((sP - sM) * (ε' / 4)) ((-sM) * (ε' / 4))
        dsimp [δ_q] at h2 ⊢; nlinarith [hs_neg, hk_pos t ht_oo]
      have hnum : k t ^ 2 - (h t - c) * k t + (D t / (t - q)) * g t ≤ -δ_q / 2 := by
        linarith [(abs_le.mp herr).2]
      refine ⟨_, hk_d t ht_oo, ?_⟩
      rw [show -(δ_q / 2 / C) / (q - t) = (-(δ_q / 2)) / (C * (q - t)) by field_simp,
        div_le_div_iff₀ (mul_pos (hk_pos t ht_oo) (sub_pos.mpr ht.2))
          (mul_pos hC (sub_pos.mpr ht.2))]
      have hm1 := mul_le_mul_of_nonneg_right hnum (mul_pos hC (sub_pos.mpr ht.2)).le
      have hm2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht_leC (sub_pos.mpr ht.2).le) (half_pos hδ_q).le
      linarith [hm1, hm2]
    obtain ⟨t, ht_neg, ht_pq⟩ := (h_atBot.eventually (eventually_lt_atBot 0) |>.and
      (Ioo_mem_nhdsLT hpq)).exists
    exact ht_neg.not_ge (hk_pos t ht_pq).le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [show ε' ≤ ε from min_le_left _ _],
    by linarith [show ε' ≤ ε from min_le_left _ _]⟩

/-- **Endpoint quotient limit `z / D → g(q) / s_-(q, c)` for `d = D'(q⁻) < 0`**. -/
theorem tendsto_flux_div_diffusivity_of_hasDerivWithinAt_neg {h D g z : ℝ → ℝ} {c p q d : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) (hDq : D q = 0)
    (hzq : z q = 0) (hgq : 0 < g q) (hd_neg : d < 0) (hd : HasDerivWithinAt D d (Iic q) q) :
    Tendsto (fun r ↦ z r / D r) (𝓝[<] q) (𝓝 (g q / quadRootMinus d (g q) (h q) c)) := by
  have hD_lim : Tendsto (fun r ↦ D r / (r - q)) (𝓝[<] q) (𝓝 d) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono q (s := Iio q) (t := Iic q \ {q})
        fun _ hr ↦ ⟨le_of_lt hr, ne_of_lt hr⟩)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r (_ : r < q) ↦ by
        simp [slope_def_field, hDq, div_eq_inv_mul])
  have hk_lim := tendsto_flux_div_sub_of_hasDerivWithinAt_neg hpq hh hg hz hDq hzq hgq hd_neg hd
  have hdisc : 4 * d * g q ≤ (h q - c) ^ 2 := by nlinarith [mul_neg_of_neg_of_pos hd_neg hgq]
  have hs_mul := quadRootMinus_mul_quadRootPlus hdisc
  have hs_neg : quadRootMinus d (g q) (h q) c ≠ 0 :=
    (quadRootMinus_neg (Or.inr (mul_neg_of_neg_of_pos hd_neg hgq))).ne
  have heq_lim : quadRootPlus d (g q) (h q) c / d = g q / quadRootMinus d (g q) (h q) c := by
    field_simp [hd_neg.ne, hs_neg]; linarith
  rw [← heq_lim]
  refine (hk_lim.div hD_lim hd_neg.ne).congr'
    (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦ ?_)
  dsimp only [Pi.div_apply]
  have hne : r - q ≠ 0 := sub_ne_zero.mpr hr.2.ne
  have hDne : D r ≠ 0 := (hD_pos r hr).ne'
  field_simp

/-- **Vertical endpoint slope `z / D → -∞` whenever `z q < 0` and `D q = 0`**. -/
theorem tendsto_flux_div_diffusivity_atBot_of_lt {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hDq : D q = 0) (hzq_lt : z q < 0) :
    Tendsto (fun r ↦ z r / D r) (𝓝[<] q) atBot := by
  have hD_0 : Tendsto D (𝓝[<] q) (𝓝 0) := by
    simpa only [hDq] using (hD.continuousWithinAt (right_mem_Icc.mpr hpq.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))
  have hD_lim : Tendsto D (𝓝[<] q) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hD_0, eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦ hD_pos r hr⟩
  have hz_lim : Tendsto z (𝓝[<] q) (𝓝 (z q)) :=
    (hz.continuousOn.continuousWithinAt (right_mem_Icc.mpr hpq.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))
  simpa only [div_eq_mul_inv, Function.comp_def] using
    hz_lim.neg_mul_atTop hzq_lt (tendsto_inv_nhdsGT_zero.comp hD_lim)

private lemma flux_ratio_setup_and_not_lt {h D D' g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hDq : D q = 0) (hzq : z q = 0) (hgq : 0 < g q)
    (hD' : ∀ r ∈ Ioo p q, HasDerivAt D (D' r) r) (hD'_lim : Tendsto D' (𝓝[<] q) (𝓝 0)) :
    ∃ r₀ ∈ Ioo p q, ∃ C > 0, (∀ r ∈ Ico r₀ q, |z r| ≤ C * (q - r)) ∧
      (∀ r ∈ Ioo p q, HasDerivAt (fun t ↦ D t / z t)
        ((g r * (D r / z r) ^ 2 - (h r - c) * (D r / z r) + D' r) / z r) r) ∧
      (∀ {r₁ L η : ℝ}, r₁ ∈ Ico r₀ q → L < 0 → 0 < η →
        (∀ t ∈ Ico r₁ q, g q / 2 ≤ g t) →
        (∀ t ∈ Ico r₁ q, D t / z t ≤ L →
          η ≤ g t * (D t / z t) ^ 2 - (h t - c) * (D t / z t) + D' t) →
        ∀ r ∈ Ico r₁ q, L ≤ D r / z r) := by
  obtain ⟨r₀', hr₀', hD'_b⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (hD'_lim.eventually (Metric.ball_mem_nhds 0 one_pos))
  let r₀ := max ((p + q) / 2) r₀'
  have hr₀ : r₀ ∈ Ioo p q := ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) hr₀'⟩
  have hD_bnd : ∀ r ∈ Ico r₀ q, |D r| ≤ 1 * (q - r) := fun r hr ↦ by
    have hIcc : Icc r q ⊆ Icc p q := fun t ht ↦ ⟨(hr₀.1.le.trans hr.1).trans ht.1, ht.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope D D' hr.2 (hD.mono hIcc)
      fun t ht ↦ hD' t ⟨(hr₀.1.trans_le hr.1).trans ht.1, ht.2⟩
    have hball := Metric.mem_ball.mp (hD'_b ⟨(le_max_right _ _).trans (hr.1.trans hξ.1.le), hξ.2⟩)
    rw [Real.dist_eq, sub_zero] at hball
    rw [hDq, zero_sub] at hslope
    have h1 : |D r / (q - r)| = |D' ξ| := by
      rw [show D r / (q - r) = -(-D r / (q - r)) by ring, ← hslope, abs_neg]
    rw [abs_div, abs_of_pos (sub_pos.mpr hr.2), div_eq_iff (sub_pos.mpr hr.2).ne'] at h1
    have h2 : |D' ξ| < 1 := hball
    nlinarith [abs_nonneg (D r), sub_pos.mpr hr.2]
  obtain ⟨C, hC, hz_bnd⟩ := bound_flux_div_sub hr₀ hh hg hz hzq zero_le_one hD_bnd
  let v : ℝ → ℝ := fun t ↦ D t / z t
  have hv_d : ∀ r ∈ Ioo p q, HasDerivAt v ((g r * v r ^ 2 - (h r - c) * v r + D' r) / z r) r :=
    fun r hr ↦ by
      have hne := hz.ne_zero hr
      refine ((hD' r hr).div (hz.hasDerivAt hr) hne).congr_deriv ?_
      dsimp [v]; field_simp; ring
  refine ⟨r₀, hr₀, C, hC, hz_bnd, hv_d, fun {r₁ L η} hr₁ hL hη hg_lo hquad r hr ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hp_r : p < r := (hr₀.1.trans_le hr₁.1).trans_le hr.1
  have hvc : ContinuousOn v (Ico r q) := fun t ht ↦
    ((hD' t ⟨hp_r.trans_le ht.1, ht.2⟩).continuousAt.div
      (hz.continuousOn.continuousAt (Icc_mem_nhds (hp_r.trans_le ht.1) ht.2))
      (hz.ne_zero ⟨hp_r.trans_le ht.1, ht.2⟩)).continuousWithinAt
  have hbar : ∀ t ∈ Ico r q, v t < L := barrier_lt hvc (fun t ht ↦ by
    have ht_oo : t ∈ Ioo p q := ⟨hp_r.trans ht.1, ht.2⟩
    refine ⟨_, hv_d t ht_oo, fun hvt ↦ ?_⟩
    have hnum := hquad t ⟨hr.1.trans ht.1.le, ht.2⟩ hvt.le
    exact div_neg_of_pos_of_neg (by linarith) (hz.neg ht_oo)) hlt
  have hv_atBot : Tendsto v (𝓝[<] q) atBot := tendsto_atBot_of_deriv_le_inv hr.2
    (div_pos hη hC) hvc fun t ht ↦ by
      have ht_oo : t ∈ Ioo p q := ⟨hp_r.trans ht.1, ht.2⟩
      have hvt := hbar t ⟨ht.1.le, ht.2⟩
      have hnum := hquad t ⟨hr.1.trans ht.1.le, ht.2⟩ hvt.le
      have hzt := hz_bnd t ⟨hr₁.1.trans (hr.1.trans ht.1.le), ht.2⟩
      rw [abs_of_neg (hz.neg ht_oo)] at hzt
      refine ⟨_, hv_d t ht_oo, ?_⟩
      have hz_neg : z t < 0 := hz.neg ht_oo
      have h1 : (g t * v t ^ 2 - (h t - c) * v t + D' t) / z t ≤ η / z t :=
        div_le_div_of_nonpos_of_le hz_neg.le hnum
      have h2 : η / z t ≤ -(η / C) / (q - t) := by
        rw [show -(η / C) / (q - t) = (-η) / (C * (q - t)) by field_simp,
          show η / z t = (-η) / (-z t) by ring,
          div_le_div_iff₀ (neg_pos.mpr hz_neg) (mul_pos hC (sub_pos.mpr ht.2))]
        have hm := mul_le_mul_of_nonneg_left hzt hη.le
        linarith
      exact h1.trans h2
  obtain ⟨r₂', hr₂', hbig⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    ((hv_atBot.eventually (eventually_le_atBot (-(|h q - c| + C + 3) / (g q / 2)))).and
      (hh.continuousWithinAt (right_mem_Icc.mpr hpq.le) |>.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))
        |>.eventually (Metric.ball_mem_nhds (h q) one_pos)))
  let r₂ := max r r₂'
  have hr₂ : r₂ ∈ Ico r₀ q := ⟨hr₁.1.trans (hr.1.trans (le_max_left _ _)), max_lt hr.2 hr₂'⟩
  refine absurd_bound_of_deriv_tendsto_atTop hr₀ hz hzq hz_bnd ⟨r₂, hr₂, fun t ht ↦ ?_⟩
  obtain ⟨hv_le, hh_b⟩ := hbig ⟨(le_max_right _ _).trans ht.1.le, ht.2⟩
  have hh_dist : |h t - h q| < 1 := by simpa [Real.dist_eq] using hh_b
  have hgt : g q / 2 ≤ g t := hg_lo t ⟨hr.1.trans ((le_max_left _ _).trans ht.1.le), ht.2⟩
  have h1 : D t * g t / z t = g t * v t := by dsimp [v]; ring
  rw [h1]
  have h2 : g t * v t ≤ (g q / 2) * (-(|h q - c| + C + 3) / (g q / 2)) := by
    calc g t * v t ≤ g t * (-(|h q - c| + C + 3) / (g q / 2)) :=
          mul_le_mul_of_nonneg_left hv_le (by linarith)
      _ ≤ (g q / 2) * (-(|h q - c| + C + 3) / (g q / 2)) :=
          mul_le_mul_of_nonpos_right hgt (div_nonpos_of_nonpos_of_nonneg
            (by linarith [abs_nonneg (h q - c)]) (by positivity))
  have h3 : (g q / 2) * (-(|h q - c| + C + 3) / (g q / 2)) = -(|h q - c| + C + 3) := by field_simp
  have h5 : h t - c = (h q - c) + (h t - h q) := by ring
  have h6 : -(h q - c) ≤ |h q - c| := neg_le_abs _
  linarith [(abs_lt.mp hh_dist).1]

/-- **Finite endpoint slope `z / D → g(q) / (h q - c)` when `D' → 0` and `c > h q`**. -/
theorem tendsto_flux_div_diffusivity_of_deriv_tendsto_zero_gt {h D D' g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hDq : D q = 0) (hzq : z q = 0) (hgq : 0 < g q)
    (hhc : h q < c) (hD' : ∀ r ∈ Ioo p q, HasDerivAt D (D' r) r)
    (hD'_lim : Tendsto D' (𝓝[<] q) (𝓝 0)) :
    Tendsto (fun r ↦ z r / D r) (𝓝[<] q) (𝓝 (g q / quadRootMinus 0 (g q) (h q) c)) := by
  rw [quadRootMinus_eq_sub_of_zero hhc]
  obtain ⟨r₀, hr₀, C, hC, hz_bnd, hv_d, hnot_lt⟩ :=
    flux_ratio_setup_and_not_lt hpq hh hD hg hz hDq hzq hgq hD' hD'_lim
  let v : ℝ → ℝ := fun r ↦ D r / z r
  let vS : ℝ := (h q - c) / g q
  have hvS_neg : vS < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hhc) hgq
  have hv_lim : Tendsto v (𝓝[<] q) (𝓝 vS) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let ε' := min ε (-vS / 4); have hε' : 0 < ε' := lt_min hε (by linarith)
    let vM := vS / 4; have hvM_neg : vM < 0 := by dsimp [vM]; linarith
    have hvM_gt : vS + ε' < vM := by dsimp [vM]; linarith [show ε' ≤ -vS / 4 from min_le_right _ _]
    let η₁ := g q * (ε' / 4) * (-vS)
    let η₂ := g q * (ε' / 4) * (-vM)
    have hη₁ : 0 < η₁ := mul_pos (mul_pos hgq (by positivity)) (neg_pos.mpr hvS_neg)
    have hη₂ : 0 < η₂ := mul_pos (mul_pos hgq (by positivity)) (neg_pos.mpr hvM_neg)
    let η := min (g q) (min η₁ η₂); have hη : 0 < η := lt_min hgq (lt_min hη₁ hη₂)
    let K_v := 3 * |vS| + 2
    let δ := min (min (g q / 2) ((c - h q) / 4))
      (min (η / (6 * K_v ^ 2)) (min (η / (6 * K_v)) (η / 6)))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hgq) (by linarith))
      (lt_min (div_pos hη (by dsimp [K_v]; positivity))
        (lt_min (div_pos hη (by dsimp [K_v]; positivity)) (by positivity)))
    obtain ⟨r₁', hr₁', hev⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
      (((tendsto_nhdsLT_of_continuousOn_Icc hpq hh).eventually (Metric.ball_mem_nhds (h q) hδ)).and
        (((tendsto_nhdsLT_of_continuousOn_Icc hpq hg).eventually
          (Metric.ball_mem_nhds (g q) hδ)).and
        (hD'_lim.eventually (Metric.ball_mem_nhds 0 hδ))))
    let r₁ := max r₀ r₁'; have hr₁ : r₁ ∈ Ico r₀ q := ⟨le_max_left _ _, max_lt hr₀.2 hr₁'⟩
    have hg_lo : ∀ t ∈ Ico r₁ q, g q / 2 ≤ g t := fun t ht ↦ by
      have hb : dist (g t) (g q) < δ := (hev ⟨(le_max_right _ _).trans ht.1, ht.2⟩).2.1
      rw [Real.dist_eq] at hb
      have hδg : δ ≤ g q / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hb).1]
    have hh_hi : ∀ t ∈ Ico r₁ q, h t - c ≤ (h q - c) / 2 := fun t ht ↦ by
      have hb : dist (h t) (h q) < δ := (hev ⟨(le_max_right _ _).trans ht.1, ht.2⟩).1
      rw [Real.dist_eq] at hb
      have hδh : δ ≤ (c - h q) / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [(abs_lt.mp hb).2]
    have hh_lo : ∀ t ∈ Ico r₁ q, (h q - c) - (c - h q) / 4 ≤ h t - c := fun t ht ↦ by
      have hb : dist (h t) (h q) < δ := (hev ⟨(le_max_right _ _).trans ht.1, ht.2⟩).1
      rw [Real.dist_eq] at hb
      have hδh : δ ≤ (c - h q) / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [(abs_lt.mp hb).1]
    have h_err : ∀ t ∈ Ico r₁ q, ∀ s : ℝ, |s| ≤ K_v →
        |(g t * s ^ 2 - (h t - c) * s + D' t) - g q * s * (s - vS)| ≤ η / 2 := fun t ht s hs ↦ by
      obtain ⟨hh_b, hg_b, hD'_b⟩ := hev ⟨(le_max_right _ _).trans ht.1, ht.2⟩
      have hh_e : |h t - h q| < δ := by simpa [Real.dist_eq] using hh_b
      have hg_e : |g t - g q| < δ := by simpa [Real.dist_eq] using hg_b
      have hD'_e : |D' t| < δ := by simpa [Real.dist_eq] using hD'_b
      have hid : g q * s * (s - vS) = g q * s ^ 2 - (h q - c) * s := by
        dsimp [vS]; field_simp [hgq.ne']
      rw [hid, show g t * s ^ 2 - (h t - c) * s + D' t - (g q * s ^ 2 - (h q - c) * s) =
          (g t - g q) * s ^ 2 + (-(h t - h q) * s + D' t) by ring]
      have hKv : 0 < K_v := by dsimp [K_v]; positivity
      have hδ1 : δ ≤ η / (6 * K_v ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ η / (6 * K_v) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hδ3 : δ ≤ η / 6 :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have hs2 : s ^ 2 ≤ K_v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      have ht1 : |(g t - g q) * s ^ 2| ≤ η / 6 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact (mul_le_mul hg_e.le hs2 (sq_nonneg s) hδ.le).trans (by
          calc δ * K_v ^ 2 ≤ (η / (6 * K_v ^ 2)) * K_v ^ 2 :=
                mul_le_mul_of_nonneg_right hδ1 (by positivity)
            _ = η / 6 := by field_simp)
      have ht2 : |-(h t - h q) * s| ≤ η / 6 := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul hh_e.le hs (abs_nonneg s) hδ.le).trans (by
          calc δ * K_v ≤ (η / (6 * K_v)) * K_v := mul_le_mul_of_nonneg_right hδ2 hKv.le
            _ = η / 6 := by field_simp)
      linarith [abs_add_le ((g t - g q) * s ^ 2) (-(h t - h q) * s + D' t),
        abs_add_le (-(h t - h q) * s) (D' t)]
    have hlo := hnot_lt hr₁ (by linarith : vS - ε' / 2 < 0) (half_pos hη) hg_lo fun t ht hvt ↦ by
      by_cases hbig_s : |v t| ≤ K_v
      · have herr := h_err t ht (v t) hbig_s
        have hfac : η ≤ g q * v t * (v t - vS) := by
          have h1 : g q * v t * (v t - vS) = g q * (-v t) * (vS - v t) := by ring
          rw [h1]
          have h2 : -vS ≤ -v t := by linarith
          have h3 : ε' / 2 ≤ vS - v t := by linarith
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by
            dsimp [η₁]
            calc g q * (ε' / 4) * (-vS) = g q * (-vS) * (ε' / 4) := by ring
              _ ≤ g q * (-vS) * (ε' / 2) :=
                mul_le_mul_of_nonneg_left (by linarith)
                  (mul_nonneg hgq.le (neg_nonneg.mpr hvS_neg.le))
              _ ≤ g q * (-v t) * (vS - v t) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2 hgq.le) h3 (by positivity)
                  (mul_nonneg hgq.le (by linarith)))
        linarith [(abs_le.mp herr).1]
      · push Not at hbig_s
        have hvt_neg : v t < 0 := hvt.trans_lt (by linarith)
        rw [abs_of_neg hvt_neg] at hbig_s
        have hgt := hg_lo t ht; have hht_lo := hh_lo t ht
        have hD'_e : |D' t| < δ :=
          by simpa [Real.dist_eq] using (hev ⟨(le_max_right _ _).trans ht.1, ht.2⟩).2.2
        have hδ3 : δ ≤ η / 6 :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        have h1 : -v t ≥ 3 * (-vS) + 2 := by
          dsimp [K_v] at hbig_s; rw [abs_of_neg hvS_neg] at hbig_s; linarith
        have h2 : g t * v t ^ 2 - (h t - c) * v t = (-v t) * (g t * (-v t) + (h t - c)) := by ring
        have h3 : g t * (-v t) + (h t - c) ≥ g q := by
          have ha : (g q / 2) * (3 * (-vS) + 2) ≤ g t * (-v t) :=
            mul_le_mul hgt h1 (by linarith [hvS_neg]) (by linarith)
          have h4 : (g q / 2) * (3 * (-vS)) = (3 / 2) * (c - h q) := by
            dsimp [vS]; field_simp [hgq.ne']; ring
          linarith [ha, hht_lo, h4, hhc]
        have h5 : (-v t) * (g t * (-v t) + (h t - c)) ≥ 2 * g q := by
          have hc' : -v t ≥ 2 := by linarith [hvS_neg]
          nlinarith [hgq]
        have hη_le : η ≤ g q := min_le_left _ _
        have hneg : g t * v t ^ 2 - (h t - c) * v t + D' t ≥ 2 * g q - δ := by
          rw [h2]; linarith [(abs_lt.mp hD'_e).1]
        linarith
    refine eventually_of_mem (Ico_mem_nhdsLT hr₁.2) fun r hr ↦ ?_
    have hlo_r : vS - ε' / 2 ≤ v r := hlo r hr
    have hhi_r : v r ≤ vS + ε' / 2 := by
      by_contra hgt; push Not at hgt
      let L := vS + ε' / 4
      have hr_oo : r ∈ Ioo p q := ⟨(hr₀.1.trans_le hr₁.1).trans_le hr.1, hr.2⟩
      have hvc : ContinuousOn v (Ico r q) := fun t ht ↦
        ((hD' t ⟨hr_oo.1.trans_le ht.1, ht.2⟩).continuousAt.div
          (hz.continuousOn.continuousAt (Icc_mem_nhds (hr_oo.1.trans_le ht.1) ht.2))
          (hz.ne_zero ⟨hr_oo.1.trans_le ht.1, ht.2⟩)).continuousWithinAt
      have hv_lt_neg : ∀ t ∈ Ico r q, v t < 0 := fun t ht ↦
        div_neg_of_pos_of_neg (hD_pos t ⟨hr_oo.1.trans_le ht.1, ht.2⟩)
          (hz.neg ⟨hr_oo.1.trans_le ht.1, ht.2⟩)
      have hmid_neg : ∀ {t}, t ∈ Ico r₁ q → v t ∈ Icc L vM →
          g t * v t ^ 2 - (h t - c) * v t + D' t ≤ -η / 2 := fun {t} ht hv_mem ↦ by
        have h_abs : |v t| ≤ K_v := by
          rw [abs_of_neg (hv_mem.2.trans_lt hvM_neg)]
          dsimp [K_v]; rw [abs_of_neg hvS_neg]; dsimp [L] at hv_mem
          linarith [hv_mem.1, hε']
        have herr := h_err t ht (v t) h_abs
        have hfac : g q * v t * (v t - vS) ≤ -η := by
          have h1 : g q * v t * (v t - vS) = -(g q * (-v t) * (v t - vS)) := by ring
          rw [h1]
          have h2 : -vM ≤ -v t := by linarith [hv_mem.2]
          have h3 : ε' / 4 ≤ v t - vS := by dsimp [L] at hv_mem; linarith [hv_mem.1]
          have h4 : η ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
          have h5 : η₂ ≤ g q * (-v t) * (v t - vS) := by
            dsimp [η₂]
            calc g q * (ε' / 4) * (-vM) = g q * (-vM) * (ε' / 4) := by ring
              _ ≤ g q * (-v t) * (v t - vS) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2 hgq.le) h3 (by positivity)
                  (mul_nonneg hgq.le (by linarith [hvM_neg]))
          linarith
        linarith [(abs_le.mp herr).2]
      by_cases hcross : ∃ r₂ ∈ Ico r q, vM < v r₂
      · obtain ⟨r₂, hr₂, hr₂_gt⟩ := hcross
        have hbar2 : ∀ t ∈ Ico r₂ q, vM < v t := barrier_gt
          (hvc.mono (Ico_subset_Ico_left hr₂.1)) (fun t ht ↦ by
            have ht_oo : t ∈ Ioo p q := ⟨hr_oo.1.trans (hr₂.1.trans_lt ht.1), ht.2⟩
            refine ⟨_, hv_d t ht_oo, fun hvt ↦ ?_⟩
            have hnum := hmid_neg ⟨hr.1.trans (hr₂.1.trans ht.1.le), ht.2⟩
              ⟨by rw [hvt]; dsimp [L, vM]; linarith [show ε' ≤ -vS / 4 from min_le_right _ _],
               by rw [hvt]⟩
            exact div_pos_of_neg_of_neg (by linarith) (hz.neg ht_oo)) hr₂_gt
        have hIcc : Icc r₂ q ⊆ Icc p q := fun t ht ↦ ⟨(hr_oo.1.trans_le hr₂.1).le.trans ht.1, ht.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope z (fun s ↦ h s - c - D s * g s / z s)
          hr₂.2 (hz.continuousOn.mono hIcc)
          fun t ht ↦ hz.hasDerivAt ⟨hr_oo.1.trans (hr₂.1.trans_lt ht.1), ht.2⟩
        have hvξ_gt : vM < v ξ := hbar2 ξ ⟨hξ.1.le, hξ.2⟩
        have hvξ_neg : v ξ < 0 := hv_lt_neg ξ ⟨hr₂.1.trans hξ.1.le, hξ.2⟩
        have hξ_r₁ : ξ ∈ Ico r₁ q := ⟨hr.1.trans (hr₂.1.trans hξ.1.le), hξ.2⟩
        have hh_ξ := hh_hi ξ hξ_r₁
        have hg_ξ_pos : 0 < g ξ := by linarith [hg_lo ξ hξ_r₁]
        have hg_ξ : g ξ < (3 / 2) * g q := by
          have hb : dist (g ξ) (g q) < δ := (hev ⟨(le_max_right _ _).trans hξ_r₁.1, hξ_r₁.2⟩).2.1
          rw [Real.dist_eq] at hb
          have hδg : δ ≤ g q / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith [(abs_lt.mp hb).2]
        have hneg_sl : h ξ - c - D ξ * g ξ / z ξ < 0 := by
          rw [show D ξ * g ξ / z ξ = g ξ * v ξ by dsimp [v]; ring]
          have h1 : g ξ * (-v ξ) < (3 / 2) * g q * (-vM) :=
            mul_lt_mul'' hg_ξ (by linarith) hg_ξ_pos.le (by linarith)
          have h2 : (3 / 2) * g q * (-vM) = (3 / 8) * (c - h q) := by
            dsimp [vM, vS]; field_simp [hgq.ne']; ring
          linarith [hhc]
        rw [hslope, hzq, zero_sub] at hneg_sl
        have hpos_sl := div_pos (neg_pos.mpr (hz.neg ⟨hr_oo.1.trans_le hr₂.1, hr₂.2⟩))
          (sub_pos.mpr hr₂.2)
        linarith
      · push Not at hcross
        have hbar1 : ∀ t ∈ Ico r q, L < v t := barrier_gt hvc (fun t ht ↦ by
          have ht_oo : t ∈ Ioo p q := ⟨hr_oo.1.trans ht.1, ht.2⟩
          refine ⟨_, hv_d t ht_oo, fun hvt ↦ ?_⟩
          have hnum := hmid_neg ⟨hr.1.trans ht.1.le, ht.2⟩
            ⟨by rw [hvt], by rw [hvt]; dsimp [L, vM]; linarith [min_le_right ε (-vS / 4)]⟩
          exact div_pos_of_neg_of_neg (by linarith) (hz.neg ht_oo)) (by dsimp [L]; linarith)
        have h_atTop : Tendsto v (𝓝[<] q) atTop := tendsto_atTop_of_deriv_ge_inv hr.2
          (div_pos (half_pos hη) hC) hvc fun t ht ↦ by
            have ht_oo : t ∈ Ioo p q := ⟨hr_oo.1.trans ht.1, ht.2⟩
            have hvt_m : v t ∈ Icc L vM := ⟨(hbar1 t ⟨ht.1.le, ht.2⟩).le, hcross t ⟨ht.1.le, ht.2⟩⟩
            have hnum := hmid_neg ⟨hr.1.trans ht.1.le, ht.2⟩ hvt_m
            have hzt := hz_bnd t ⟨hr₁.1.trans (hr.1.trans ht.1.le), ht.2⟩
            rw [abs_of_neg (hz.neg ht_oo)] at hzt
            refine ⟨_, hv_d t ht_oo, ?_⟩
            have hz_neg : z t < 0 := hz.neg ht_oo
            have h1 : (η / 2) / (-z t) ≤ (g t * v t ^ 2 - (h t - c) * v t + D' t) / z t := by
              rw [show (η / 2) / (-z t) = (-(η / 2)) / z t by ring]
              exact div_le_div_of_nonpos_of_le hz_neg.le (by linarith [hnum])
            have h2 : (η / 2 / C) / (q - t) ≤ (η / 2) / (-z t) := by
              rw [show (η / 2 / C) / (q - t) = (η / 2) / (C * (q - t)) by field_simp,
                div_le_div_iff₀ (mul_pos hC (sub_pos.mpr ht.2)) (neg_pos.mpr hz_neg)]
              exact mul_le_mul_of_nonneg_left hzt (half_pos hη).le
            exact h2.trans h1
        obtain ⟨t, ht_gt, ht_r⟩ := (h_atTop.eventually (eventually_gt_atTop 0) |>.and
          (Ico_mem_nhdsLT hr.2)).exists
        exact ht_gt.not_ge (hv_lt_neg t ht_r).le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [show ε' ≤ ε from min_le_left _ _],
      by linarith [show ε' ≤ ε from min_le_left _ _]⟩
  have h1 : Tendsto (fun r ↦ (1 : ℝ) / v r) (𝓝[<] q) (𝓝 (1 / vS)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hv_lim hvS_neg.ne
  rw [show (1 : ℝ) / vS = g q / (h q - c) by dsimp [vS]; field_simp [hgq.ne']] at h1
  exact h1.congr' (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r _ ↦ by
    dsimp only [v]; rw [one_div, inv_div])

/-- **Vertical endpoint slope `z / D → -∞` when `D' → 0` and `c ≤ h q`**. -/
theorem tendsto_flux_div_diffusivity_atBot_of_deriv_tendsto_zero_le {h D D' g z : ℝ → ℝ}
    {c p q : ℝ} (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hDq : D q = 0) (hzq : z q = 0) (hgq : 0 < g q)
    (hch : c ≤ h q) (hD' : ∀ r ∈ Ioo p q, HasDerivAt D (D' r) r)
    (hD'_lim : Tendsto D' (𝓝[<] q) (𝓝 0)) :
    Tendsto (fun r ↦ z r / D r) (𝓝[<] q) atBot := by
  obtain ⟨r₀, hr₀, _, _, _, hv_d, hnot_lt⟩ :=
    flux_ratio_setup_and_not_lt hpq hh hD hg hz hDq hzq hgq hD' hD'_lim
  let v : ℝ → ℝ := fun r ↦ D r / z r
  have hv_lim : Tendsto v (𝓝[<] q) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_,
      eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦
        div_neg_of_pos_of_neg (hD_pos r hr) (hz.neg hr)⟩
    let L := -ε / 2; have hL : L < 0 := by dsimp [L]; linarith
    let η := g q * L ^ 2 / 4; have hη : 0 < η := mul_pos (mul_pos hgq (sq_pos_of_ne_zero hL.ne))
      (by norm_num)
    let δ := min (g q / 2) (min (η / (4 * (|L| + 1))) (η / 4))
    have hδ : 0 < δ := lt_min (half_pos hgq) (lt_min (div_pos hη (by positivity)) (by positivity))
    obtain ⟨r₁', hr₁', hev⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
      (((tendsto_nhdsLT_of_continuousOn_Icc hpq hh).eventually (Metric.ball_mem_nhds (h q) hδ)).and
        (((tendsto_nhdsLT_of_continuousOn_Icc hpq hg).eventually
          (Metric.ball_mem_nhds (g q) hδ)).and
        (hD'_lim.eventually (Metric.ball_mem_nhds 0 hδ))))
    let r₁ := max r₀ r₁'; have hr₁ : r₁ ∈ Ico r₀ q := ⟨le_max_left _ _, max_lt hr₀.2 hr₁'⟩
    have hg_lo : ∀ t ∈ Ico r₁ q, g q / 2 ≤ g t := fun t ht ↦ by
      have hb : dist (g t) (g q) < δ := (hev ⟨(le_max_right _ _).trans ht.1, ht.2⟩).2.1
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1, min_le_left (g q / 2)
        (min (η / (4 * (|L| + 1))) (η / 4))]
    have hquad : ∀ t ∈ Ico r₁ q, v t ≤ L → η ≤ g t * v t ^ 2 - (h t - c) * v t + D' t := by
      intro t ht hvt
      obtain ⟨hh_b, hg_b, hD'_b⟩ := hev ⟨(le_max_right _ _).trans ht.1, ht.2⟩
      have hh_e : |h t - h q| < δ := by simpa [Real.dist_eq] using hh_b
      have hD'_e : |D' t| < δ := by simpa [Real.dist_eq] using hD'_b
      have hgt := hg_lo t ht
      have hv_neg : v t < 0 := hvt.trans_lt hL
      have hδ1 : δ ≤ η / (4 * (|L| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have h4 : g t * v t ^ 2 - (h t - c) * v t + D' t =
          (-v t) * (g t * (-v t) + (h q - c) + (h t - h q)) + D' t := by ring
      have h5 : g t * (-v t) + (h t - h q) ≥ (g q / 2) * (-L) - δ := by
        have : -L ≤ -v t := by linarith
        nlinarith [hgq, (abs_lt.mp hh_e).1]
      have h6 : δ * (-L) ≤ η / 4 := by
        have : -L ≤ |L| + 1 := by rw [abs_of_neg hL]; linarith
        calc δ * (-L) ≤ (η / (4 * (|L| + 1))) * (|L| + 1) :=
              mul_le_mul hδ1 this (by linarith) (by positivity)
          _ = η / 4 := by field_simp
      have h_pos : 0 ≤ (g q / 2) * (-L) - δ := by
        have : 0 < (-L) := by linarith
        nlinarith [show η = (g q / 2) * (-L) * (-L) / 2 by dsimp [η]; ring]
      have h7 : (-v t) * (g t * (-v t) + (h q - c) + (h t - h q)) ≥
          (-L) * ((g q / 2) * (-L) - δ) :=
        mul_le_mul (by linarith) (by nlinarith [sub_nonneg.mpr hch]) h_pos (by linarith)
      have h8 : (-L) * ((g q / 2) * (-L) - δ) = 2 * η - δ * (-L) := by dsimp [η]; ring
      linarith [(abs_lt.mp hD'_e).1]
    have hlo := hnot_lt hr₁ hL hη hg_lo hquad
    refine eventually_of_mem (Ico_mem_nhdsLT hr₁.2) fun r hr ↦ ?_
    have hr_oo : r ∈ Ioo p q := ⟨(hr₀.1.trans_le hr₁.1).trans_le hr.1, hr.2⟩
    have hv_neg : v r < 0 := div_neg_of_pos_of_neg (hD_pos r hr_oo) (hz.neg hr_oo)
    rw [Real.dist_eq, sub_zero, abs_of_neg hv_neg]
    have hlo_r : L ≤ v r := hlo r hr
    dsimp [L] at hlo_r; linarith
  have hinv := tendsto_inv_nhdsLT_zero.comp hv_lim
  exact hinv.congr' (Eventually.of_forall fun r ↦ by
    dsimp only [Function.comp_def, v]; rw [inv_div])

/-- **Unified `C¹` endpoint slope theorem** at `D q = 0, g q > 0`: covers `z q < 0` (vertical),
`z q = 0, D'(q) < 0` (`g q / s_-(q, c)`), `z q = 0, D'(q) = 0, h q < c` (`g q / (h q - c)`), and
`z q = 0, D'(q) = 0, c ≤ h q` (`-∞`). -/
theorem tendsto_flux_div_diffusivity_of_contDiffOn {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hDq : D q = 0) (hgq : 0 < g q) :
    let d := derivWithin D (Icc p q) q
    (z q < 0 → Tendsto (fun r ↦ z r / D r) (𝓝[<] q) atBot) ∧
    (z q = 0 → d < 0 → Tendsto (fun r ↦ z r / D r) (𝓝[<] q)
      (𝓝 (g q / quadRootMinus d (g q) (h q) c))) ∧
    (z q = 0 → d = 0 → h q < c → Tendsto (fun r ↦ z r / D r) (𝓝[<] q)
      (𝓝 (g q / quadRootMinus 0 (g q) (h q) c))) ∧
    (z q = 0 → d = 0 → c ≤ h q → Tendsto (fun r ↦ z r / D r) (𝓝[<] q) atBot) := by
  intro d
  have hD_cont := hD.continuousOn
  have hD_diff : ∀ r ∈ Icc p q, DifferentiableWithinAt ℝ D (Icc p q) r :=
    hD.differentiableOn one_ne_zero
  have hd_within : HasDerivWithinAt D d (Icc p q) q :=
    (hD_diff q (right_mem_Icc.mpr hpq.le)).hasDerivWithinAt
  have hd_Iic : HasDerivWithinAt D d (Iic q) q := by
    refine hd_within.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]; refine ⟨Ioi p, isOpen_Ioi, hpq, fun r ⟨hrp, hrq⟩ ↦ ⟨hrp.le, hrq⟩⟩
  have hD'_Ioo : ∀ r ∈ Ioo p q, HasDerivAt D (derivWithin D (Icc p q) r) r := fun r hr ↦ by
    have hda := (hD_diff r (Ioo_subset_Icc_self hr)).hasDerivWithinAt
    exact hda.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hD'_cont : ContinuousOn (derivWithin D (Icc p q)) (Icc p q) :=
    hD.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl
  refine ⟨fun hzq_lt ↦ tendsto_flux_div_diffusivity_atBot_of_lt hpq hD_cont hD_pos hz hDq hzq_lt,
    fun hzq hd_neg ↦ tendsto_flux_div_diffusivity_of_hasDerivWithinAt_neg hpq hh hg hD_pos hz hDq
      hzq hgq hd_neg hd_Iic,
    fun hzq hd0 hhc ↦ ?_, fun hzq hd0 hch ↦ ?_⟩
  · have hD'_lim : Tendsto (derivWithin D (Icc p q)) (𝓝[<] q) (𝓝 0) := by
      rw [← hd0]; exact (hD'_cont.continuousWithinAt (right_mem_Icc.mpr hpq.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))
    exact tendsto_flux_div_diffusivity_of_deriv_tendsto_zero_gt hpq hh hD_cont hg hD_pos hz hDq
      hzq hgq hhc hD'_Ioo hD'_lim
  · have hD'_lim : Tendsto (derivWithin D (Icc p q)) (𝓝[<] q) (𝓝 0) := by
      rw [← hd0]; exact (hD'_cont.continuousWithinAt (right_mem_Icc.mpr hpq.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))
    exact tendsto_flux_div_diffusivity_atBot_of_deriv_tendsto_zero_le hpq hh hD_cont hg hD_pos hz
      hDq hzq hgq hch hD'_Ioo hD'_lim

/-- **Profile derivative limit at finite left endpoint `ξ_q = inf I`** when `φ(ξ_q⁺) = q`,
translating `z / D → ℓ` into `φ' → ℓ` as `ξ → ξ_q⁺`. -/
theorem tendsto_deriv_of_isClassicalTWOn_right_finite {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξq ℓ : ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (him : φ '' I = Ioo p q) (hbb : BddBelow I) (hξq : sInf I = ξq)
    (hφ_deriv_neg : ∀ ξ ∈ I, deriv φ ξ < 0)
    (hlim : Tendsto (fun r ↦ (D (Function.invFunOn φ I r |> φ) *
      deriv φ (Function.invFunOn φ I r)) / D (Function.invFunOn φ I r |> φ)) (𝓝[<] q) (𝓝 ℓ)) :
    Tendsto (deriv φ) (𝓝[>] ξq) (𝓝 ℓ) := by
  have hanti := strictAntiOn_of_isConnected_deriv_neg hIc hφ.2.1 hφ_deriv_neg
  have h1 := (tendsto_comp_invFunOn_nhdsLT_iff_of_bddBelow
    (F := fun ξ ↦ D (φ ξ) * deriv φ ξ / D (φ ξ)) (l := 𝓝 ℓ) hI hIc hanti him hbb).mp
    (by simpa only [Function.comp_def] using hlim)
  rw [hξq] at h1
  obtain ⟨y, hy⟩ := hIc.nonempty
  have hξq_lt_y : ξq < y := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hI y hy
    exact hξq ▸ (csInf_le hbb (hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      linarith : y - δ / 2 ∈ Metric.ball y δ))).trans_lt (sub_lt_self _ (half_pos hδ))
  refine h1.congr' (eventually_of_mem (Ioo_mem_nhdsGT hξq_lt_y) fun ξ hξ ↦ ?_)
  obtain ⟨x, hx, hlt⟩ := (isGLB_lt_iff (isGLB_csInf hIc.nonempty hbb)).mp (hξq ▸ hξ.1)
  have hφξ : φ ξ ∈ Ioo p q := him ▸ ⟨ξ, hIc.Icc_subset hx hy ⟨hlt.le, hξ.2.le⟩, rfl⟩
  rw [mul_div_cancel_left₀ _ (hD_pos _ hφξ).ne']

/-- **Profile derivative divergence at finite left endpoint `ξ_q = inf I`** when `φ(ξ_q⁺) = q`,
translating `z / D → -∞` into `φ' → -∞` as `ξ → ξ_q⁺`. -/
theorem tendsto_deriv_of_isClassicalTWOn_right_infinite {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξq : ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (him : φ '' I = Ioo p q) (hbb : BddBelow I) (hξq : sInf I = ξq)
    (hφ_deriv_neg : ∀ ξ ∈ I, deriv φ ξ < 0)
    (hlim : Tendsto (fun r ↦ (D (Function.invFunOn φ I r |> φ) *
      deriv φ (Function.invFunOn φ I r)) / D (Function.invFunOn φ I r |> φ)) (𝓝[<] q) atBot) :
    Tendsto (deriv φ) (𝓝[>] ξq) atBot := by
  have hanti := strictAntiOn_of_isConnected_deriv_neg hIc hφ.2.1 hφ_deriv_neg
  have h1 := (tendsto_comp_invFunOn_nhdsLT_iff_of_bddBelow
    (F := fun ξ ↦ D (φ ξ) * deriv φ ξ / D (φ ξ)) (l := atBot) hI hIc hanti him hbb).mp
    (by simpa only [Function.comp_def] using hlim)
  rw [hξq] at h1
  obtain ⟨y, hy⟩ := hIc.nonempty
  have hξq_lt_y : ξq < y := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hI y hy
    exact hξq ▸ (csInf_le hbb (hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      linarith : y - δ / 2 ∈ Metric.ball y δ))).trans_lt (sub_lt_self _ (half_pos hδ))
  refine h1.congr' (eventually_of_mem (Ioo_mem_nhdsGT hξq_lt_y) fun ξ hξ ↦ ?_)
  obtain ⟨x, hx, hlt⟩ := (isGLB_lt_iff (isGLB_csInf hIc.nonempty hbb)).mp (hξq ▸ hξ.1)
  have hφξ : φ ξ ∈ Ioo p q := him ▸ ⟨ξ, hIc.Icc_subset hx hy ⟨hlt.le, hξ.2.le⟩, rfl⟩
  rw [mul_div_cancel_left₀ _ (hD_pos _ hφξ).ne']

/-- **Reflected left-endpoint slope theorem** at `p` when `D p = 0` and `g p < 0`. -/
theorem tendsto_flux_div_diffusivity_left_of_contDiffOn {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hDp : D p = 0) (hgp : g p < 0) :
    let d := derivWithin D (Icc p q) p
    (z p < 0 → Tendsto (fun r ↦ z r / D r) (𝓝[>] p) atBot) ∧
    (z p = 0 → 0 < d → Tendsto (fun r ↦ z r / D r) (𝓝[>] p)
      (𝓝 (g p / quadRootPlus d (g p) (h p) c))) ∧
    (z p = 0 → d = 0 → c < h p → Tendsto (fun r ↦ z r / D r) (𝓝[>] p)
      (𝓝 (g p / quadRootPlus 0 (g p) (h p) c))) ∧
    (z p = 0 → d = 0 → h p ≤ c → Tendsto (fun r ↦ z r / D r) (𝓝[>] p) atBot) := by
  intro d; let s := p + q
  have hs_map : MapsTo (fun r ↦ s - r) (Icc p q) (Icc p q) := fun r hr ↦
    ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩
  let Dbar : ℝ → ℝ := fun r ↦ D (s - r)
  let gbar : ℝ → ℝ := fun r ↦ -g (s - r)
  let hbar : ℝ → ℝ := fun r ↦ -h (s - r)
  let u : ℝ → ℝ := fun r ↦ z (s - r)
  have hDbar_c : ContDiffOn ℝ 1 Dbar (Icc p q) :=
    hD.comp (contDiff_const.sub contDiff_id).contDiffOn hs_map
  have hh_bar : ContinuousOn hbar (Icc p q) :=
    (hh.comp (continuous_const.sub continuous_id).continuousOn hs_map).neg
  have hg_bar : ContinuousOn gbar (Icc p q) :=
    (hg.comp (continuous_const.sub continuous_id).continuousOn hs_map).neg
  have hDbar_pos : ∀ r ∈ Ioo p q, 0 < Dbar r := fun r hr ↦
    hD_pos (s - r) ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩
  have hu : IsFirstOrderFluxSol hbar Dbar gbar (-c) p q u := by
    refine ⟨hz.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hs_map,
      fun r hr ↦ ⟨hz.neg ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩, ?_⟩⟩
    have hr' : s - r ∈ Ioo p q := ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩
    refine ((hz.hasDerivAt hr').comp r ((hasDerivAt_id r).const_sub s)).congr_deriv ?_
    dsimp only [hbar, Dbar, gbar, u]; ring
  have hDbar_q : Dbar q = 0 := by dsimp [Dbar]; rw [show s - q = p by dsimp [s]; ring, hDp]
  have hgbar_q : 0 < gbar q := by dsimp [gbar]; rw [show s - q = p by dsimp [s]; ring]; linarith
  have h_all := tendsto_flux_div_diffusivity_of_contDiffOn hpq hh_bar hDbar_c hg_bar hDbar_pos hu
    hDbar_q hgbar_q
  have hd_eq : derivWithin Dbar (Icc p q) q = -d := by
    have hda : HasDerivWithinAt D d (Icc p q) p :=
      ((hD.differentiableOn one_ne_zero) p (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt
    have hd_comp : HasDerivWithinAt Dbar (d * (-1)) (Icc p q) q :=
      HasDerivWithinAt.comp q (by rw [show s - q = p by dsimp [s]; ring]; exact hda)
        ((hasDerivAt_id q).const_sub s).hasDerivWithinAt hs_map
    rw [hd_comp.derivWithin ((uniqueDiffOn_Icc hpq) q (right_mem_Icc.mpr hpq.le))]
    ring
  have h_refl_lim : Tendsto (fun r ↦ s - r) (𝓝[>] p) (𝓝[<] q) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, eventually_of_mem self_mem_nhdsWithin
      fun r (hr : r ∈ Ioi p) ↦ by dsimp [s]; rw [mem_Iio]; linarith [mem_Ioi.mp hr]⟩
    have h1 : Tendsto (fun r : ℝ ↦ s - r) (𝓝 p) (𝓝 (s - p)) :=
      (continuousAt_const (y := s)).sub (continuousAt_id : ContinuousAt (fun r : ℝ ↦ r) p)
    rw [show s - p = q by dsimp [s]; ring] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h_ratio : ∀ r, u (s - r) / Dbar (s - r) = z r / D r := fun r ↦ by
    dsimp [u, Dbar]; rw [sub_sub_cancel]
  have huq : u q = z p := by dsimp [u]; rw [show s - q = p by dsimp [s]; ring]
  have hbar_q : hbar q = -h p := by dsimp [hbar]; rw [show s - q = p by dsimp [s]; ring]
  have gbar_q : gbar q = -g p := by dsimp [gbar]; rw [show s - q = p by dsimp [s]; ring]
  have h_qrm_dual : ∀ d' : ℝ,
      -g p / quadRootMinus (-d') (-g p) (-h p) (-c) = g p / quadRootPlus d' (g p) (h p) c :=
    fun d' ↦ by
      rw [quadRootMinus_def, quadRootPlus_def]
      have hsq : (-h p - -c) ^ 2 - 4 * (-d') * (-g p) = (h p - c) ^ 2 - 4 * d' * g p := by ring
      rw [hsq, show (-h p - -c - Real.sqrt ((h p - c) ^ 2 - 4 * d' * g p)) / 2 =
        -((h p - c + Real.sqrt ((h p - c) ^ 2 - 4 * d' * g p)) / 2) by ring, div_neg, neg_div,
        neg_neg]
  refine ⟨fun hzp ↦ ?_, fun hzp hd_pos ↦ ?_, fun hzp hd0 hch ↦ ?_, fun hzp hd0 hhc ↦ ?_⟩
  · simpa only [Function.comp_def, h_ratio] using (h_all.1 (huq ▸ hzp)).comp h_refl_lim
  · have h1 := (h_all.2.1 (huq ▸ hzp) (hd_eq ▸ neg_lt_zero.mpr hd_pos)).comp h_refl_lim
    rw [hd_eq, gbar_q, hbar_q, h_qrm_dual] at h1
    simpa only [Function.comp_def, h_ratio] using h1
  · have h1 := (h_all.2.2.1 (huq ▸ hzp) (hd_eq ▸ neg_eq_zero.mpr hd0)
      (by rw [hbar_q]; linarith)).comp h_refl_lim
    rw [gbar_q, hbar_q, show (0 : ℝ) = -0 from neg_zero.symm, h_qrm_dual 0] at h1
    simpa only [Function.comp_def, h_ratio] using h1
  · have h1 := (h_all.2.2.2 (huq ▸ hzp) (hd_eq ▸ neg_eq_zero.mpr hd0)
      (by rw [hbar_q]; linarith)).comp h_refl_lim
    simpa only [Function.comp_def, h_ratio] using h1

end EndpointSlope

end ODE

end
