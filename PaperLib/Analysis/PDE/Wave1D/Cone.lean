/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Wave1D.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated Characteristic Cone Energy and Domain-of-Dependence Uniqueness

This module develops the truncated characteristic cone energy method for classical $C^2$ solutions
`Wave1D.IsWave1DSolOn` of the variable-speed one-dimensional wave equation
$\partial_t^2 u = a^2 \partial_x^2 u$ on closed space-time rectangles $[t_0, t_1] \times [X_A, X_B]$
and semi-infinite strips $[t_0, \infty) \times [X_A, X_B]$.

Using Schwarz mixed-partial symmetry on $C^2$ product sets and the moving-boundary Leibniz rule,
we establish energy monotonicity along characteristic cones (`Wave1D.coneEnergy_antitoneOn`) and
deduce domain-of-dependence uniqueness on left boundary cones, right boundary cones, interior
characteristic cones, and full bounded or semi-infinite initial-boundary value rectangles.

## Main declarations

* `Wave1D.coneEnergy`, `Wave1D.coneEnergy_def`, `Wave1D.coneEnergy_nonneg`:
  truncated energy functional over moving spatial intervals $[r(t), s(t)]$.
* `Wave1D.coneEnergy_antitoneOn`: energy dissipation along characteristic cones satisfying the
  boundary-flux inequalities.
* `Wave1D.eq_zero_of_isWave1DSolOn_leftCone`,
  `Wave1D.spaceDerivWithin_eq_zero_of_isWave1DSolOn_leftCone`,
  `Wave1D.eq_zero_of_isWave1DSolOn_rightCone`,
  `Wave1D.spaceDerivWithin_eq_zero_of_isWave1DSolOn_rightCone`,
  `Wave1D.eq_zero_of_isWave1DSolOn_interiorCone`,
  `Wave1D.spaceDerivWithin_eq_zero_of_isWave1DSolOn_interiorCone`:
  domain-of-dependence vanishing for $u$ and $\partial_x u$ on left, right, and interior cones.
* `Wave1D.eq_zero_of_isWave1DSolOn_zero_bc`, `Wave1D.eq_zero_of_isWave1DSolOn_Ici_zero_bc`,
  and two-solution difference forms `Wave1D.eqOn_leftCone_of_isWave1DSolOn`,
  `Wave1D.eqOn_rightCone_of_isWave1DSolOn`, `Wave1D.eqOn_interiorCone_of_isWave1DSolOn`,
  `Wave1D.eqOn_of_isWave1DSolOn_eq_bc`, `Wave1D.eqOn_Ici_of_isWave1DSolOn_eq_bc`:
  bounded-interval and semi-infinite initial-boundary value uniqueness under arbitrary combinations
  of Dirichlet and Neumann boundary conditions.
* `Wave1D.isWave1DSolOn_cos_sin_witness`, `Wave1D.not_isWave1DSolOn_sq_time_witness`:
  sharpness and non-vacuity witnesses under standard Lean axioms.

## References

* Fei Wei, Anna Zhao, *A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for
  Wave Equation*, arXiv:2203.10477 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Wave1D

open Filter Function MeasureTheory Set Topology

/-! ### 1. Truncated Characteristic Cone Energy Inequality -/

section ConeEnergy

/-- Truncated characteristic cone energy at time `t` over `[r t, s t]`:
$E(t) = \frac{1}{2} \int_{r(t)}^{s(t)} ((\partial_t u(t, x))^2 + a^2 (\partial_x u(t, x))^2)\,dx$.
-/
@[expose] def coneEnergy (a : ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) (r s : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (r t)..(s t),
    timeDerivWithin I u t x ^ 2 + a ^ 2 * spaceDerivWithin Ω u t x ^ 2

/-- Definitional unfolding of `coneEnergy`. -/
theorem coneEnergy_def (a : ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) (r s : ℝ → ℝ) (t : ℝ) :
    coneEnergy a I Ω u r s t = (1 / 2 : ℝ) * ∫ x in (r t)..(s t),
      timeDerivWithin I u t x ^ 2 + a ^ 2 * spaceDerivWithin Ω u t x ^ 2 :=
  rfl

/-- Nonnegativity of `coneEnergy` whenever `r t ≤ s t`. -/
theorem coneEnergy_nonneg {a : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ} {r s : ℝ → ℝ} {t : ℝ}
    (hrs : r t ≤ s t) :
    0 ≤ coneEnergy a I Ω u r s t := by
  rw [coneEnergy_def]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hrs fun x _ ↦ by positivity)

/-- **Cone energy dissipation theorem**: let `u` solve $\partial_t^2 u = a^2 \partial_x^2 u$ on
`[t₀, t₁] ×ˢ [X_A, X_B]` with `t₀ < t₁` and `X_A < X_B`. Suppose moving endpoints `r`
and `s` stay inside `[X_A, X_B]` on `[t₀, t₁]`, are continuous on `[t₀, t₁]`, differentiable on
`(t₀, t₁)`, and satisfy the characteristic boundary-flux inequalities at both endpoints on
`(t₀, t₁)`. Then `t ↦ coneEnergy a [t₀, t₁] [X_A, X_B] u r s t` is antitone on `[t₀, t₁]`. -/
theorem coneEnergy_antitoneOn {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ} {r s : ℝ → ℝ}
    (ht₀₁ : t₀ < t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hr_mem : ∀ t ∈ Icc t₀ t₁, r t ∈ Icc X_A X_B)
    (hs_mem : ∀ t ∈ Icc t₀ t₁, s t ∈ Icc X_A X_B)
    (hr_cont : ContinuousOn r (Icc t₀ t₁))
    (hs_cont : ContinuousOn s (Icc t₀ t₁))
    (hr_diff : ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ r t)
    (hs_diff : ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ s t)
    (hr_flux : ∀ t ∈ Ioo t₀ t₁,
      -a ^ 2 * (timeDerivWithin (Icc t₀ t₁) u t (r t) *
        spaceDerivWithin (Icc X_A X_B) u t (r t)) ≤
        deriv r t * ((1 / 2 : ℝ) * (timeDerivWithin (Icc t₀ t₁) u t (r t) ^ 2 +
          a ^ 2 * spaceDerivWithin (Icc X_A X_B) u t (r t) ^ 2)))
    (hs_flux : ∀ t ∈ Ioo t₀ t₁,
      deriv s t * ((1 / 2 : ℝ) * (timeDerivWithin (Icc t₀ t₁) u t (s t) ^ 2 +
          a ^ 2 * spaceDerivWithin (Icc X_A X_B) u t (s t) ^ 2)) +
        a ^ 2 * (timeDerivWithin (Icc t₀ t₁) u t (s t) *
          spaceDerivWithin (Icc X_A X_B) u t (s t)) ≤ 0) :
    AntitoneOn (coneEnergy a (Icc t₀ t₁) (Icc X_A X_B) u r s) (Icc t₀ t₁) := by
  let I := Icc t₀ t₁
  let Ω := Icc X_A X_B
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc ht₀₁
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_Icc hAB
  let ut := timeDerivWithin I u
  let ux := spaceDerivWithin Ω u
  let utt := timeDerivWithin I ut
  let uxt := timeDerivWithin I ux
  let utx := spaceDerivWithin Ω ut
  let uxx := spaceDerivWithin Ω ux
  let F : ℝ → ℝ → ℝ := fun x t ↦ (1 / 2 : ℝ) * (ut t x ^ 2 + a ^ 2 * ux t x ^ 2)
  let Ft : ℝ → ℝ → ℝ := fun x t ↦ ut t x * utt t x + a ^ 2 * (ux t x * uxt t x)
  have hut_c : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.2 p.1) (Ω ×ˢ I) :=
    (continuousOn_timeDerivWithin hu.1 hI hΩ).comp (continuousOn_snd.prodMk continuousOn_fst)
      fun ⟨_, _⟩ ⟨hx, ht⟩ ↦ ⟨ht, hx⟩
  have hux_c : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.2 p.1) (Ω ×ˢ I) :=
    (continuousOn_spaceDerivWithin hu.1 hI hΩ).comp (continuousOn_snd.prodMk continuousOn_fst)
      fun ⟨_, _⟩ ⟨hx, ht⟩ ↦ ⟨ht, hx⟩
  have hutt_c : ContinuousOn (fun p : ℝ × ℝ ↦ utt p.2 p.1) (Ω ×ˢ I) :=
    (continuousOn_timeDerivWithin_timeDerivWithin hu.1 hI hΩ).comp
      (continuousOn_snd.prodMk continuousOn_fst) fun ⟨_, _⟩ ⟨hx, ht⟩ ↦ ⟨ht, hx⟩
  have huxt_c : ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.2 p.1) (Ω ×ˢ I) :=
    (continuousOn_timeDerivWithin_spaceDerivWithin hu.1 hI hΩ).comp
      (continuousOn_snd.prodMk continuousOn_fst) fun ⟨_, _⟩ ⟨hx, ht⟩ ↦ ⟨ht, hx⟩
  have hF_c : ContinuousOn (Function.uncurry F) (Ω ×ˢ I) :=
    continuousOn_const.mul ((hut_c.pow 2).add (continuousOn_const.mul (hux_c.pow 2)))
  have hFt_c : ContinuousOn (Function.uncurry Ft) (Ω ×ˢ I) :=
    (hut_c.mul hutt_c).add (continuousOn_const.mul (hux_c.mul huxt_c))
  have hF_cont_t : ContinuousOn (coneEnergy a I Ω u r s) I := by
    have heq : coneEnergy a I Ω u r s = fun t ↦ ∫ x in (r t)..(s t), F x t := by
      ext t
      rw [coneEnergy_def, ← intervalIntegral.integral_const_mul]
    rw [heq]
    exact intervalIntegral.continuousOn_integral_of_continuousOn hF_c hr_cont hs_cont
      (fun t ht ↦ hr_mem t ht) (fun t ht ↦ hs_mem t ht)
  have hderiv_all : ∀ t ∈ interior I, HasDerivWithinAt (coneEnergy a I Ω u r s)
      (F (s t) t * deriv s t - F (r t) t * deriv r t + ∫ x in (r t)..(s t), Ft x t)
      (interior I) t := by
    rw [interior_Icc]
    intro t ht
    have htI : t ∈ I := Ioo_subset_Icc_self ht
    have hderiv_F : ∀ x ∈ Ω, ∀ τ ∈ I,
        HasDerivWithinAt (fun σ ↦ F x σ) (Ft x τ) I τ := by
      intro x hx τ hτ
      have hdt := hasDerivWithinAt_timeDerivWithin_time hu.1 hI hΩ hτ hx
      have hdx := hasDerivWithinAt_spaceDerivWithin_time hu.1 hI hΩ hτ hx
      have hsq1 : HasDerivWithinAt (fun σ ↦ ut σ x ^ 2) (2 * ut τ x * utt τ x) I τ :=
        ((hdt.mul hdt).congr (fun σ _ ↦ sq (ut σ x)) (sq (ut τ x))).congr_deriv (by ring)
      have hsq2 : HasDerivWithinAt (fun σ ↦ ux σ x ^ 2) (2 * ux τ x * uxt τ x) I τ :=
        ((hdx.mul hdx).congr (fun σ _ ↦ sq (ux σ x)) (sq (ux τ x))).congr_deriv (by ring)
      have hsum := (hsq1.add (hsq2.const_mul (a ^ 2))).const_mul (1 / 2 : ℝ)
      refine hsum.congr_deriv ?_
      simp only [Ft]
      ring
    have hr_nhds : ∀ᶠ τ in 𝓝[I] t, r τ ∈ Ω :=
      eventually_nhdsWithin_of_forall fun τ hτ ↦ hr_mem τ hτ
    have hs_nhds : ∀ᶠ τ in 𝓝[I] t, s τ ∈ Ω :=
      eventually_nhdsWithin_of_forall fun τ hτ ↦ hs_mem τ hτ
    have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF_c hFt_c hderiv_F
      htI hr_nhds hs_nhds (hr_diff t ht).hasDerivAt.hasDerivWithinAt
      (hs_diff t ht).hasDerivAt.hasDerivWithinAt
    have heq_fn : coneEnergy a I Ω u r s = fun τ ↦ ∫ x in (r τ)..(s τ), F x τ := by
      ext τ
      rw [coneEnergy_def, ← intervalIntegral.integral_const_mul]
    rw [heq_fn]
    exact hleib.mono Ioo_subset_Icc_self
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hF_cont_t hderiv_all ?_
  rw [interior_Icc]
  intro t ht
  have htI : t ∈ I := Ioo_subset_Icc_self ht
  have hrt : r t ∈ Ω := hr_mem t htI
  have hst : s t ∈ Ω := hs_mem t htI
  have hcl_rect : ∀ x ∈ Ω, (t, x) ∈ closure (interior (I ×ˢ Ω)) := by
    intro x hx
    have hcl : closure (interior (I ×ˢ Ω)) = I ×ˢ Ω := by
      rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
        closure_Ioo ht₀₁.ne, closure_Ioo hAB.ne]
    rw [hcl]
    exact ⟨htI, hx⟩
  have hFt_eq : ∀ x ∈ Ω,
      Ft x t = a ^ 2 * (ut t x * uxx t x + ux t x * utx t x) := by
    intro x hx
    have hpde := hu.2 t htI x hx
    have hschwarz : uxt t x = utx t x :=
      timeDerivWithin_spaceDerivWithin_eq hu.1 hI hΩ htI hx (hcl_rect x hx)
    simp only [Ft, uxx, utx, utt]
    rw [hpde, hschwarz]
    ring
  have hFt_deriv : ∀ x ∈ Ω,
      HasDerivWithinAt (fun y ↦ a ^ 2 * (ut t y * ux t y)) (Ft x t) Ω x := by
    intro x hx
    rw [hFt_eq x hx]
    have h1 := hasDerivWithinAt_timeDerivWithin_space hu.1 hI hΩ htI hx
    have h2 := hasDerivWithinAt_spaceDerivWithin_space hu.1 hI hΩ htI hx
    exact ((h1.mul h2).const_mul (a ^ 2)).congr_deriv (by ring)
  have hFt_cont_x : ContinuousOn (fun x ↦ Ft x t) Ω :=
    hFt_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, htI⟩
  have hflux_int : ∫ x in (r t)..(s t), Ft x t =
      a ^ 2 * (ut t (s t) * ux t (s t)) - a ^ 2 * (ut t (r t) * ux t (r t)) := by
    have hcont_g : ContinuousOn (fun x ↦ a ^ 2 * (ut t x * ux t x)) (uIcc (r t) (s t)) := by
      refine (continuousOn_const.mul ?_).mono (uIcc_subset_Icc hrt hst)
      exact ((continuousOn_timeDerivWithin hu.1 hI hΩ).comp
        (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨htI, hx⟩).mul
        ((continuousOn_spaceDerivWithin hu.1 hI hΩ).comp
          (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨htI, hx⟩)
    have hderiv_g : ∀ x ∈ Ioo (min (r t) (s t)) (max (r t) (s t)),
        HasDerivAt (fun y ↦ a ^ 2 * (ut t y * ux t y)) (Ft x t) x := by
      intro x hx
      have hx1 : x ∈ uIcc (r t) (s t) := Ioo_subset_Icc_self hx
      have hsub : uIcc (r t) (s t) ⊆ Ω := uIcc_subset_Icc hrt hst
      have hxΩ : x ∈ Ω := hsub hx1
      have hxIoo : x ∈ Ioo X_A X_B := by
        rcases le_total (r t) (s t) with hrs | hsr
        · rw [min_eq_left hrs, max_eq_right hrs] at hx
          exact ⟨hrt.1.trans_lt hx.1, hx.2.trans_le hst.2⟩
        · rw [min_eq_right hsr, max_eq_left hsr] at hx
          exact ⟨hst.1.trans_lt hx.1, hx.2.trans_le hrt.2⟩
      exact (hFt_deriv x hxΩ).hasDerivAt (Icc_mem_nhds hxIoo.1 hxIoo.2)
    have hint_Ft : IntervalIntegrable (fun x ↦ Ft x t) volume (r t) (s t) :=
      (hFt_cont_x.mono (uIcc_subset_Icc hrt hst)).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g
      (fun x hx ↦ (hderiv_g x hx).hasDerivWithinAt) hint_Ft
    linarith
  have h1 := hr_flux t ht
  have h2 := hs_flux t ht
  rw [hflux_int]
  simp only [F, ut, ux] at h1 h2 ⊢
  linarith

end ConeEnergy

/-! ### 2. Characteristic Cones of Dependence -/

section CharacteristicCones

private lemma eqOn_zero_of_integral_eq_zero {f : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hcont : ContinuousOn f (Icc c d)) (hnonneg : ∀ y ∈ Icc c d, 0 ≤ f y)
    (hint : (∫ y in c..d, f y) = 0) :
    EqOn f 0 (Icc c d) := by
  have hae : f =ᵐ[volume.restrict (Ioc c d)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hcd.le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hnonneg y (Ioc_subset_Icc_self hy))
      (uIcc_of_le hcd.le ▸ hcont).intervalIntegrable).mp hint
  have hopen : EqOn f 0 (Ioo c d) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
      isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) continuousOn_const
  exact hopen.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hcd.ne])

private lemma coneEnergy_eq_zero_of_initial_zero {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    {r s : ℝ → ℝ} (hAB : X_A < X_B)
    (hr0 : r t₀ = X_A) (hs0 : s t₀ = X_B)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0) :
    coneEnergy a (Icc t₀ t₁) (Icc X_A X_B) u r s t₀ = 0 := by
  rw [coneEnergy_def]
  have hint : ∫ x in (r t₀)..(s t₀),
      timeDerivWithin (Icc t₀ t₁) u t₀ x ^ 2 +
        a ^ 2 * spaceDerivWithin (Icc X_A X_B) u t₀ x ^ 2 = 0 := by
    have hcongr : ∫ x in (r t₀)..(s t₀),
        timeDerivWithin (Icc t₀ t₁) u t₀ x ^ 2 +
          a ^ 2 * spaceDerivWithin (Icc X_A X_B) u t₀ x ^ 2 =
        ∫ _ in (r t₀)..(s t₀), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [hr0, hs0, uIcc_of_le hAB.le] at hx
      rw [hut0 x hx, spaceDerivWithin_eq_zero_of_eq_zero_slice hu0 hx]
      ring
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint, mul_zero]

private lemma eq_zero_of_timeDerivWithin_Icc_eq_zero {t₀ t₁ X_A X_B t x : ℝ}
    {u : ℝ → ℝ → ℝ} (ht₀₁ : t₀ < t₁)
    (hu : ContDiffOn ℝ 2 (uncurry u) (Icc t₀ t₁ ×ˢ Icc X_A X_B))
    (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hu0 : u t₀ x = 0)
    (hut : ∀ τ ∈ Icc t₀ t, timeDerivWithin (Icc t₀ t₁) u τ x = 0) :
    u t x = 0 := by
  have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
  have hderiv : ∀ τ ∈ Icc t₀ t, HasDerivWithinAt (fun σ ↦ u σ x) 0 (Icc t₀ t) τ := by
    intro τ hτ
    have hd := (hasDerivWithinAt_timeDerivWithin hu (uniqueDiffOn_Icc ht₀₁) (hsub hτ) hx).mono hsub
    rwa [hut τ hτ] at hd
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (fun _ _ ↦ le_rfl)
    (convex_Icc t₀ t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  rw [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt.trans hu0

private lemma left_bc_flux_nonpos {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_A = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_A = 0))
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    -a ^ 2 * (timeDerivWithin (Icc t₀ t₁) u t X_A *
      spaceDerivWithin (Icc X_A X_B) u t X_A) ≤
      deriv (fun _ : ℝ ↦ X_A) t * ((1 / 2 : ℝ) * (timeDerivWithin (Icc t₀ t₁) u t X_A ^ 2 +
        a ^ 2 * spaceDerivWithin (Icc X_A X_B) u t X_A ^ 2)) := by
  rcases hbc with hdir | hneu
  · have hut : timeDerivWithin (Icc t₀ t₁) u t X_A = 0 :=
      timeDerivWithin_eq_zero_of_eq_zero_boundary hdir (Ioo_subset_Icc_self ht)
    simp [hut]
  · have hux : spaceDerivWithin (Icc X_A X_B) u t X_A = 0 := hneu t (Ioo_subset_Icc_self ht)
    simp [hux]

private lemma right_bc_flux_nonpos {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_B = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_B = 0))
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    deriv (fun _ : ℝ ↦ X_B) t * ((1 / 2 : ℝ) * (timeDerivWithin (Icc t₀ t₁) u t X_B ^ 2 +
        a ^ 2 * spaceDerivWithin (Icc X_A X_B) u t X_B ^ 2)) +
      a ^ 2 * (timeDerivWithin (Icc t₀ t₁) u t X_B *
        spaceDerivWithin (Icc X_A X_B) u t X_B) ≤ 0 := by
  rcases hbc with hdir | hneu
  · have hut : timeDerivWithin (Icc t₀ t₁) u t X_B = 0 :=
      timeDerivWithin_eq_zero_of_eq_zero_boundary hdir (Ioo_subset_Icc_self ht)
    simp [hut]
  · have hux : spaceDerivWithin (Icc X_A X_B) u t X_B = 0 := hneu t (Ioo_subset_Icc_self ht)
    simp [hux]

private lemma left_char_flux_bound {a t₀ X_A : ℝ} (ha : 0 ≤ a)
    (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    -a ^ 2 * (timeDerivWithin I u t (X_A + a * (t - t₀)) *
      spaceDerivWithin Ω u t (X_A + a * (t - t₀))) ≤
      deriv (fun τ ↦ X_A + a * (τ - t₀)) t *
        ((1 / 2 : ℝ) * (timeDerivWithin I u t (X_A + a * (t - t₀)) ^ 2 +
          a ^ 2 * spaceDerivWithin Ω u t (X_A + a * (t - t₀)) ^ 2)) := by
  have hd : deriv (fun τ ↦ X_A + a * (τ - t₀)) t = a := by
    have h : HasDerivAt (fun τ ↦ X_A + a * (τ - t₀)) a t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul a).const_add X_A
    exact h.deriv
  rw [hd]
  have hsq : 0 ≤ (1 / 2 : ℝ) * a *
      (timeDerivWithin I u t (X_A + a * (t - t₀)) +
        a * spaceDerivWithin Ω u t (X_A + a * (t - t₀))) ^ 2 := by positivity
  linarith

private lemma right_char_flux_bound {a t₀ X_B : ℝ} (ha : 0 ≤ a)
    (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    deriv (fun τ ↦ X_B - a * (τ - t₀)) t *
      ((1 / 2 : ℝ) * (timeDerivWithin I u t (X_B - a * (t - t₀)) ^ 2 +
        a ^ 2 * spaceDerivWithin Ω u t (X_B - a * (t - t₀)) ^ 2)) +
      a ^ 2 * (timeDerivWithin I u t (X_B - a * (t - t₀)) *
        spaceDerivWithin Ω u t (X_B - a * (t - t₀))) ≤ 0 := by
  have hd : deriv (fun τ ↦ X_B - a * (τ - t₀)) t = -a := by
    have h : HasDerivAt (fun τ ↦ X_B - a * (τ - t₀)) (-a) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul a).const_sub X_B
    exact h.deriv
  rw [hd]
  have hsq : 0 ≤ (1 / 2 : ℝ) * a *
      (timeDerivWithin I u t (X_B - a * (t - t₀)) -
        a * spaceDerivWithin Ω u t (X_B - a * (t - t₀))) ^ 2 := by positivity
  linarith

private lemma leftCone_aux {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_A = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_A = 0))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : x + a * (t - t₀) ≤ X_B) :
    u t x = 0 ∧ spaceDerivWithin (Icc X_A X_B) u t x = 0 := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact ⟨hu0 x hx, spaceDerivWithin_eq_zero_of_eq_zero_slice hu0 hx⟩
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · let r : ℝ → ℝ := fun _ ↦ X_A
      let s : ℝ → ℝ := fun _ ↦ X_B
      have hE0 : coneEnergy 0 (Icc t₀ t₁) (Icc X_A X_B) u r s t₀ = 0 :=
        coneEnergy_eq_zero_of_initial_zero hAB rfl rfl hu0 hut0
      have hant : AntitoneOn (coneEnergy 0 (Icc t₀ t₁) (Icc X_A X_B) u r s) (Icc t₀ t₁) :=
        coneEnergy_antitoneOn ht₀₁' hAB hu
          (fun _ _ ↦ ⟨le_rfl, hAB.le⟩) (fun _ _ ↦ ⟨hAB.le, le_rfl⟩)
          continuousOn_const continuousOn_const
          (fun _ _ ↦ differentiableAt_const X_A) (fun _ _ ↦ differentiableAt_const X_B)
          (fun _ hτ ↦ left_bc_flux_nonpos hbc hτ) (fun _ _ ↦ by simp [s])
      have hut_all : ∀ τ ∈ Icc t₀ t₁, ∀ y ∈ Icc X_A X_B,
          timeDerivWithin (Icc t₀ t₁) u τ y = 0 := by
        intro τ hτ y hy
        have hEτ : coneEnergy 0 (Icc t₀ t₁) (Icc X_A X_B) u r s τ = 0 :=
          le_antisymm ((hant ⟨le_rfl, ht₀₁'.le⟩ hτ hτ.1).trans hE0.le)
            (coneEnergy_nonneg hAB.le)
        rw [coneEnergy_def] at hEτ
        have hint : ∫ z in X_A..X_B,
            timeDerivWithin (Icc t₀ t₁) u τ z ^ 2 +
              0 ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2 = 0 :=
          (mul_eq_zero.mp hEτ).resolve_left (by norm_num)
        have hcont : ContinuousOn (fun z ↦ timeDerivWithin (Icc t₀ t₁) u τ z ^ 2 +
            0 ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2) (Icc X_A X_B) :=
          (((continuousOn_timeDerivWithin hu.1 hI hΩ).comp
            (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hτ, hz⟩).pow 2).add
            (continuousOn_const.mul
              (((continuousOn_spaceDerivWithin hu.1 hI hΩ).comp
                (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hτ, hz⟩).pow 2))
        have hz := eqOn_zero_of_integral_eq_zero hAB hcont (fun _ _ ↦ by positivity) hint hy
        simp only [Pi.zero_apply, zero_pow two_ne_zero, zero_mul, add_zero, sq_eq_zero_iff] at hz
        exact hz
      have hu_slice : ∀ y ∈ Icc X_A X_B, u t y = 0 := fun y hy ↦
        eq_zero_of_timeDerivWithin_Icc_eq_zero ht₀₁' hu.1 ht hy (hu0 y hy)
          fun τ hτ ↦ hut_all τ (Icc_subset_Icc_right ht.2 hτ) y hy
      exact ⟨hu_slice x hx, spaceDerivWithin_eq_zero_of_eq_zero_slice hu_slice hx⟩
    · set T_max : ℝ := min t₁ (t₀ + (X_B - X_A) / a)
      have ht₀T : t₀ < T_max :=
        lt_min ht₀₁' (lt_add_of_pos_right t₀ (div_pos (sub_pos.mpr hAB) ha_pos))
      have hTI : Icc t₀ T_max ⊆ Icc t₀ t₁ := Icc_subset_Icc_right (min_le_left _ _)
      have hIT : UniqueDiffOn ℝ (Icc t₀ T_max) := uniqueDiffOn_Icc ht₀T
      have hu' : IsWave1DSolOn a (Icc t₀ T_max) (Icc X_A X_B) u :=
        hu.mono hIT hI hΩ hΩ hTI Subset.rfl
      have hut0' : ∀ y ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ T_max) u t₀ y = 0 := by
        intro y hy
        rw [timeDerivWithin_mono hu.1 hIT hI hTI ⟨le_rfl, ht₀T.le⟩ hy]
        exact hut0 y hy
      have hbc' : (∀ τ ∈ Icc t₀ T_max, u τ X_A = 0) ∨
          (∀ τ ∈ Icc t₀ T_max, spaceDerivWithin (Icc X_A X_B) u τ X_A = 0) :=
        hbc.imp (fun h τ hτ ↦ h τ (hTI hτ)) (fun h τ hτ ↦ h τ (hTI hτ))
      let r : ℝ → ℝ := fun _ ↦ X_A
      let s : ℝ → ℝ := fun τ ↦ X_B - a * (τ - t₀)
      have hrs_le : ∀ τ ∈ Icc t₀ T_max, r τ ≤ s τ := by
        intro τ hτ
        have h1 : τ - t₀ ≤ (X_B - X_A) / a := by
          linarith [hτ.2.trans (min_le_right t₁ (t₀ + (X_B - X_A) / a))]
        have h2 : a * (τ - t₀) ≤ X_B - X_A := (le_div_iff₀' ha_pos).mp h1
        dsimp [r, s]
        linarith
      have hrs_lt : ∀ τ ∈ Ico t₀ T_max, r τ < s τ := by
        intro τ hτ
        have h1 : τ - t₀ < (X_B - X_A) / a := by
          linarith [lt_of_lt_of_le hτ.2 (min_le_right t₁ (t₀ + (X_B - X_A) / a))]
        have h2 : a * (τ - t₀) < X_B - X_A := (lt_div_iff₀' ha_pos).mp h1
        dsimp [r, s]
        linarith
      have hE0 : coneEnergy a (Icc t₀ T_max) (Icc X_A X_B) u r s t₀ = 0 :=
        coneEnergy_eq_zero_of_initial_zero hAB rfl (by simp [s]) hu0 hut0'
      have hant : AntitoneOn (coneEnergy a (Icc t₀ T_max) (Icc X_A X_B) u r s) (Icc t₀ T_max) :=
        coneEnergy_antitoneOn ht₀T hAB hu'
          (fun _ _ ↦ ⟨le_rfl, hAB.le⟩)
          (fun τ hτ ↦ ⟨hrs_le τ hτ, by dsimp [s]; nlinarith [hτ.1]⟩)
          continuousOn_const
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          (fun _ _ ↦ differentiableAt_const X_A)
          (fun τ _ ↦ (differentiableAt_const X_B).sub
            ((differentiableAt_id.sub (differentiableAt_const t₀)).const_mul a))
          (fun _ hτ ↦ left_bc_flux_nonpos hbc' hτ)
          (fun τ _ ↦ right_char_flux_bound ha_pos.le _ _ u τ)
      have hIco_zero : ∀ τ ∈ Ico t₀ T_max, ∀ y ∈ Icc X_A (s τ),
          timeDerivWithin (Icc t₀ T_max) u τ y = 0 ∧
            spaceDerivWithin (Icc X_A X_B) u τ y = 0 := by
        intro τ hτ y hy
        have hτ_mem : τ ∈ Icc t₀ T_max := Ico_subset_Icc_self hτ
        have hEτ : coneEnergy a (Icc t₀ T_max) (Icc X_A X_B) u r s τ = 0 :=
          le_antisymm ((hant ⟨le_rfl, ht₀T.le⟩ hτ_mem hτ.1).trans hE0.le)
            (coneEnergy_nonneg (hrs_le τ hτ_mem))
        rw [coneEnergy_def] at hEτ
        have hint : ∫ z in (r τ)..(s τ),
            timeDerivWithin (Icc t₀ T_max) u τ z ^ 2 +
              a ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2 = 0 := by linarith
        have hsub_Ω : Icc (r τ) (s τ) ⊆ Icc X_A X_B :=
          fun z hz ↦ ⟨hz.1, hz.2.trans (by dsimp [s]; nlinarith [hτ.1])⟩
        have hcont : ContinuousOn (fun z ↦ timeDerivWithin (Icc t₀ T_max) u τ z ^ 2 +
            a ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2) (Icc (r τ) (s τ)) :=
          ((((continuousOn_timeDerivWithin hu'.1 hIT hΩ).comp
            (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hτ_mem, hz⟩).pow 2).add
            (continuousOn_const.mul
              (((continuousOn_spaceDerivWithin hu'.1 hIT hΩ).comp
                (continuousOn_const.prodMk continuousOn_id)
                fun z hz ↦ ⟨hτ_mem, hz⟩).pow 2))).mono hsub_Ω
        have hz := eqOn_zero_of_integral_eq_zero (hrs_lt τ hτ) hcont (fun _ _ ↦ by positivity)
          hint hy
        simp only [Pi.zero_apply] at hz
        have hut_z : timeDerivWithin (Icc t₀ T_max) u τ y = 0 := by
          have : timeDerivWithin (Icc t₀ T_max) u τ y ^ 2 ≤ 0 := by
            nlinarith [sq_nonneg (spaceDerivWithin (Icc X_A X_B) u τ y), sq_nonneg a]
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
        have hux_z : spaceDerivWithin (Icc X_A X_B) u τ y = 0 := by
          rw [hut_z, zero_pow two_ne_zero, zero_add, mul_eq_zero, sq_eq_zero_iff,
            sq_eq_zero_iff] at hz
          exact hz.resolve_left ha_pos.ne'
        exact ⟨hut_z, hux_z⟩
      have hIcc_zero : ∀ τ ∈ Icc t₀ T_max, ∀ y ∈ Icc X_A (s τ),
          timeDerivWithin (Icc t₀ T_max) u τ y = 0 ∧
            spaceDerivWithin (Icc X_A X_B) u τ y = 0 := by
        intro τ hτ y hy
        rcases eq_or_lt_of_le hτ.1 with rfl | ht₀τ
        · exact ⟨hut0' y ⟨hy.1, hy.2.trans (by simp [s])⟩,
            spaceDerivWithin_eq_zero_of_eq_zero_slice hu0 ⟨hy.1, hy.2.trans (by simp [s])⟩⟩
        · have hyΩ : y ∈ Icc X_A X_B := ⟨hy.1, hy.2.trans (by dsimp [s]; nlinarith [hτ.1])⟩
          have hsub_I : Icc t₀ τ ⊆ Icc t₀ T_max := Icc_subset_Icc_right hτ.2
          have hcont_t : ContinuousOn (fun σ ↦ timeDerivWithin (Icc t₀ T_max) u σ y) (Icc t₀ τ) :=
            ((continuousOn_timeDerivWithin hu'.1 hIT hΩ).comp
              (continuousOn_id.prodMk continuousOn_const)
              fun σ hσ ↦ ⟨hsub_I hσ, hyΩ⟩)
          have hcont_x : ContinuousOn (fun σ ↦ spaceDerivWithin (Icc X_A X_B) u σ y) (Icc t₀ τ) :=
            ((continuousOn_spaceDerivWithin hu'.1 hIT hΩ).comp
              (continuousOn_id.prodMk continuousOn_const)
              fun σ hσ ↦ ⟨hsub_I hσ, hyΩ⟩)
          have heq_t : EqOn (fun σ ↦ timeDerivWithin (Icc t₀ T_max) u σ y) 0 (Ico t₀ τ) := by
            intro σ hσ
            have hσT : σ ∈ Ico t₀ T_max := ⟨hσ.1, lt_of_lt_of_le hσ.2 hτ.2⟩
            have hyσ : y ∈ Icc X_A (s σ) :=
              ⟨hy.1, hy.2.trans (by dsimp [s]; nlinarith [hσ.2])⟩
            exact (hIco_zero σ hσT y hyσ).1
          have heq_x : EqOn (fun σ ↦ spaceDerivWithin (Icc X_A X_B) u σ y) 0 (Ico t₀ τ) := by
            intro σ hσ
            have hσT : σ ∈ Ico t₀ T_max := ⟨hσ.1, lt_of_lt_of_le hσ.2 hτ.2⟩
            have hyσ : y ∈ Icc X_A (s σ) :=
              ⟨hy.1, hy.2.trans (by dsimp [s]; nlinarith [hσ.2])⟩
            exact (hIco_zero σ hσT y hyσ).2
          refine ⟨?_, ?_⟩
          · exact heq_t.of_subset_closure hcont_t continuousOn_const Ico_subset_Icc_self
              (by rw [closure_Ico ht₀τ.ne]) ⟨ht₀τ.le, le_rfl⟩
          · exact heq_x.of_subset_closure hcont_x continuousOn_const Ico_subset_Icc_self
              (by rw [closure_Ico ht₀τ.ne]) ⟨ht₀τ.le, le_rfl⟩
      have htT : t ∈ Icc t₀ T_max := by
        refine ⟨ht.1, le_min ht.2 ?_⟩
        have h1 : a * (t - t₀) ≤ X_B - X_A := by linarith [hx.1, hcone]
        linarith [(le_div_iff₀' ha_pos).mpr h1]
      have hxs : x ∈ Icc X_A (s t) := ⟨hx.1, by dsimp [s]; linarith⟩
      refine ⟨?_, (hIcc_zero t htT x hxs).2⟩
      refine eq_zero_of_timeDerivWithin_Icc_eq_zero ht₀T hu'.1 htT hx (hu0 x hx) ?_
      intro σ hσ
      have hσT : σ ∈ Icc t₀ T_max := Icc_subset_Icc_right htT.2 hσ
      have hxσ : x ∈ Icc X_A (s σ) := ⟨hx.1, hxs.2.trans (by dsimp [s]; nlinarith [hσ.2])⟩
      exact (hIcc_zero σ hσT x hxσ).1

/-- **Left-boundary characteristic cone uniqueness (`u = 0`)**: on `[t₀, t₁] ×ˢ [X_A, X_B]`
(`t₀ ≤ t₁`, `X_A < X_B`, `0 ≤ a`), if `u` and $\partial_t u$ vanish at `t₀` and either `u` or
$\partial_x u$ vanishes along the left boundary `x = X_A`, then `u t x = 0` throughout the
left characteristic cone $x + a(t - t_0) \le X_B$. -/
theorem eq_zero_of_isWave1DSolOn_leftCone {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_A = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_A = 0))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : x + a * (t - t₀) ≤ X_B) :
    u t x = 0 :=
  (leftCone_aux ha ht₀₁ hAB hu hu0 hut0 hbc ht hx hcone).1

/-- **Left-boundary characteristic cone gradient uniqueness ($\partial_x u = 0$)**: under the
hypotheses of `eq_zero_of_isWave1DSolOn_leftCone`, `spaceDerivWithin (Icc X_A X_B) u t x = 0`
throughout the left characteristic cone $x + a(t - t_0) \le X_B$ (including at the boundary
$x = X_A$ and at the apex $X_A + a(t - t_0) = X_B$). -/
theorem spaceDerivWithin_eq_zero_of_isWave1DSolOn_leftCone {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_A = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_A = 0))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : x + a * (t - t₀) ≤ X_B) :
    spaceDerivWithin (Icc X_A X_B) u t x = 0 :=
  (leftCone_aux ha ht₀₁ hAB hu hu0 hut0 hbc ht hx hcone).2

private lemma rightCone_aux {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_B = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_B = 0))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : X_A + a * (t - t₀) ≤ x) :
    u t x = 0 ∧ spaceDerivWithin (Icc X_A X_B) u t x = 0 := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact ⟨hu0 x hx, spaceDerivWithin_eq_zero_of_eq_zero_slice hu0 hx⟩
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hmap : MapsTo (X_A + X_B - ·) (Icc X_A X_B) (Icc X_A X_B) :=
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    let v : ℝ → ℝ → ℝ := fun τ y ↦ u τ (X_A + X_B - y)
    have hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v :=
      hu.comp_sub_space hI hΩ hΩ hmap
    have hv0 : ∀ y ∈ Icc X_A X_B, v t₀ y = 0 := fun y hy ↦ hu0 _ (hmap hy)
    have hvt0 : ∀ y ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) v t₀ y = 0 := fun y hy ↦ by
      rw [timeDerivWithin_comp_sub_space]
      exact hut0 _ (hmap hy)
    have hbc_v : (∀ τ ∈ Icc t₀ t₁, v τ X_A = 0) ∨
        (∀ τ ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) v τ X_A = 0) := by
      rcases hbc with hdir | hneu
      · left
        intro τ hτ
        dsimp [v]
        have heq : X_A + X_B - X_A = X_B := by ring
        rw [heq]
        exact hdir τ hτ
      · right
        intro τ hτ
        rw [spaceDerivWithin_comp_sub_space hu.1 hΩ hΩ hmap hτ ⟨le_rfl, hAB.le⟩]
        have heq : X_A + X_B - X_A = X_B := by ring
        rw [heq, hneu τ hτ, neg_zero]
    have hres := leftCone_aux ha ht₀₁'.le hAB hv hv0 hvt0 hbc_v ht (hmap hx) (by linarith)
    have hrefl : X_A + X_B - (X_A + X_B - x) = x := by ring
    refine ⟨?_, ?_⟩
    · have h1 := hres.1
      dsimp [v] at h1
      rwa [hrefl] at h1
    · have h2 := hres.2
      rw [spaceDerivWithin_comp_sub_space hu.1 hΩ hΩ hmap ht (hmap hx), hrefl, neg_eq_zero] at h2
      exact h2

/-- **Right-boundary characteristic cone uniqueness (`u = 0`)**: on `[t₀, t₁] ×ˢ [X_A, X_B]`
(`t₀ ≤ t₁`, `X_A < X_B`, `0 ≤ a`), if `u` and $\partial_t u$ vanish at `t₀` and either `u` or
$\partial_x u$ vanishes along the right boundary `x = X_B`, then `u t x = 0` throughout the
right characteristic cone $X_A + a(t - t_0) \le x$. -/
theorem eq_zero_of_isWave1DSolOn_rightCone {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_B = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_B = 0))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : X_A + a * (t - t₀) ≤ x) :
    u t x = 0 :=
  (rightCone_aux ha ht₀₁ hAB hu hu0 hut0 hbc ht hx hcone).1

/-- **Right-boundary characteristic cone gradient uniqueness ($\partial_x u = 0$)**: under the
hypotheses of `eq_zero_of_isWave1DSolOn_rightCone`, `spaceDerivWithin (Icc X_A X_B) u t x = 0`
throughout the right characteristic cone $X_A + a(t - t_0) \le x$. -/
theorem spaceDerivWithin_eq_zero_of_isWave1DSolOn_rightCone {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_B = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_B = 0))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : X_A + a * (t - t₀) ≤ x) :
    spaceDerivWithin (Icc X_A X_B) u t x = 0 :=
  (rightCone_aux ha ht₀₁ hAB hu hu0 hut0 hbc ht hx hcone).2

private lemma interiorCone_aux {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hconeL : X_A + a * (t - t₀) ≤ x) (hconeR : x + a * (t - t₀) ≤ X_B) :
    u t x = 0 ∧ spaceDerivWithin (Icc X_A X_B) u t x = 0 := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact ⟨hu0 x hx, spaceDerivWithin_eq_zero_of_eq_zero_slice hu0 hx⟩
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hbc0 : (∀ τ ∈ Icc t₀ t₁, u τ X_A = 0) ∨
          (∀ τ ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u τ X_A = 0) := by
        left
        intro τ hτ
        have hE0 : coneEnergy 0 (Icc t₀ t₁) (Icc X_A X_B) u (fun _ ↦ X_A) (fun _ ↦ X_B) t₀ = 0 :=
          coneEnergy_eq_zero_of_initial_zero hAB rfl rfl hu0 hut0
        have hant := coneEnergy_antitoneOn ht₀₁' hAB hu
          (fun _ _ ↦ ⟨le_rfl, hAB.le⟩) (fun _ _ ↦ ⟨hAB.le, le_rfl⟩)
          continuousOn_const continuousOn_const
          (fun _ _ ↦ differentiableAt_const X_A) (fun _ _ ↦ differentiableAt_const X_B)
          (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        have hut_all : ∀ σ ∈ Icc t₀ τ, timeDerivWithin (Icc t₀ t₁) u σ X_A = 0 := by
          intro σ hσ
          have hσI : σ ∈ Icc t₀ t₁ := Icc_subset_Icc_right hτ.2 hσ
          have hEσ : coneEnergy 0 (Icc t₀ t₁) (Icc X_A X_B) u
              (fun _ ↦ X_A) (fun _ ↦ X_B) σ = 0 :=
            le_antisymm ((hant ⟨le_rfl, ht₀₁'.le⟩ hσI hσ.1).trans hE0.le)
              (coneEnergy_nonneg hAB.le)
          rw [coneEnergy_def] at hEσ
          have hint : ∫ z in X_A..X_B,
              timeDerivWithin (Icc t₀ t₁) u σ z ^ 2 +
                0 ^ 2 * spaceDerivWithin (Icc X_A X_B) u σ z ^ 2 = 0 :=
            (mul_eq_zero.mp hEσ).resolve_left (by norm_num)
          have hcont : ContinuousOn (fun z ↦ timeDerivWithin (Icc t₀ t₁) u σ z ^ 2 +
              0 ^ 2 * spaceDerivWithin (Icc X_A X_B) u σ z ^ 2) (Icc X_A X_B) :=
            (((continuousOn_timeDerivWithin hu.1 hI hΩ).comp
              (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hσI, hz⟩).pow 2).add
              (continuousOn_const.mul
                (((continuousOn_spaceDerivWithin hu.1 hI hΩ).comp
                  (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hσI, hz⟩).pow 2))
          have hz := eqOn_zero_of_integral_eq_zero hAB hcont (fun _ _ ↦ by positivity) hint
            ⟨le_rfl, hAB.le⟩
          simp only [Pi.zero_apply, zero_pow two_ne_zero, zero_mul, add_zero, sq_eq_zero_iff] at hz
          exact hz
        exact eq_zero_of_timeDerivWithin_Icc_eq_zero ht₀₁' hu.1 hτ ⟨le_rfl, hAB.le⟩
          (hu0 X_A ⟨le_rfl, hAB.le⟩) hut_all
      exact leftCone_aux le_rfl ht₀₁'.le hAB hu hu0 hut0 hbc0 ht hx hconeR
    · set T_max : ℝ := min t₁ (t₀ + (X_B - X_A) / (2 * a))
      have ht₀T : t₀ < T_max :=
        lt_min ht₀₁' (lt_add_of_pos_right t₀ (div_pos (sub_pos.mpr hAB) (by positivity)))
      have hTI : Icc t₀ T_max ⊆ Icc t₀ t₁ := Icc_subset_Icc_right (min_le_left _ _)
      have hIT : UniqueDiffOn ℝ (Icc t₀ T_max) := uniqueDiffOn_Icc ht₀T
      have hu' : IsWave1DSolOn a (Icc t₀ T_max) (Icc X_A X_B) u :=
        hu.mono hIT hI hΩ hΩ hTI Subset.rfl
      have hut0' : ∀ y ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ T_max) u t₀ y = 0 := by
        intro y hy
        rw [timeDerivWithin_mono hu.1 hIT hI hTI ⟨le_rfl, ht₀T.le⟩ hy]
        exact hut0 y hy
      let r : ℝ → ℝ := fun τ ↦ X_A + a * (τ - t₀)
      let s : ℝ → ℝ := fun τ ↦ X_B - a * (τ - t₀)
      have hrs_le : ∀ τ ∈ Icc t₀ T_max, r τ ≤ s τ := by
        intro τ hτ
        have h1 : τ - t₀ ≤ (X_B - X_A) / (2 * a) := by
          linarith [hτ.2.trans (min_le_right t₁ (t₀ + (X_B - X_A) / (2 * a)))]
        have h2 : 2 * a * (τ - t₀) ≤ X_B - X_A := (le_div_iff₀' (by positivity)).mp h1
        dsimp [r, s]
        linarith
      have hrs_lt : ∀ τ ∈ Ico t₀ T_max, r τ < s τ := by
        intro τ hτ
        have h1 : τ - t₀ < (X_B - X_A) / (2 * a) := by
          linarith [lt_of_lt_of_le hτ.2 (min_le_right t₁ (t₀ + (X_B - X_A) / (2 * a)))]
        have h2 : 2 * a * (τ - t₀) < X_B - X_A := (lt_div_iff₀' (by positivity)).mp h1
        dsimp [r, s]
        linarith
      have hr_mem : ∀ τ ∈ Icc t₀ T_max, r τ ∈ Icc X_A X_B := fun τ hτ ↦
        ⟨by dsimp [r]; nlinarith [hτ.1], (hrs_le τ hτ).trans (by dsimp [s]; nlinarith [hτ.1])⟩
      have hs_mem : ∀ τ ∈ Icc t₀ T_max, s τ ∈ Icc X_A X_B := fun τ hτ ↦
        ⟨(by dsimp [r]; nlinarith [hτ.1] : X_A ≤ r τ).trans (hrs_le τ hτ),
          by dsimp [s]; nlinarith [hτ.1]⟩
      have hE0 : coneEnergy a (Icc t₀ T_max) (Icc X_A X_B) u r s t₀ = 0 :=
        coneEnergy_eq_zero_of_initial_zero hAB (by simp [r]) (by simp [s]) hu0 hut0'
      have hant : AntitoneOn (coneEnergy a (Icc t₀ T_max) (Icc X_A X_B) u r s) (Icc t₀ T_max) :=
        coneEnergy_antitoneOn ht₀T hAB hu' hr_mem hs_mem
          (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          (fun τ _ ↦ (differentiableAt_const X_A).add
            ((differentiableAt_id.sub (differentiableAt_const t₀)).const_mul a))
          (fun τ _ ↦ (differentiableAt_const X_B).sub
            ((differentiableAt_id.sub (differentiableAt_const t₀)).const_mul a))
          (fun τ _ ↦ left_char_flux_bound ha_pos.le _ _ u τ)
          (fun τ _ ↦ right_char_flux_bound ha_pos.le _ _ u τ)
      have hIco_zero : ∀ τ ∈ Ico t₀ T_max, ∀ y ∈ Icc (r τ) (s τ),
          timeDerivWithin (Icc t₀ T_max) u τ y = 0 ∧
            spaceDerivWithin (Icc X_A X_B) u τ y = 0 := by
        intro τ hτ y hy
        have hτ_mem : τ ∈ Icc t₀ T_max := Ico_subset_Icc_self hτ
        have hEτ : coneEnergy a (Icc t₀ T_max) (Icc X_A X_B) u r s τ = 0 :=
          le_antisymm ((hant ⟨le_rfl, ht₀T.le⟩ hτ_mem hτ.1).trans hE0.le)
            (coneEnergy_nonneg (hrs_le τ hτ_mem))
        rw [coneEnergy_def] at hEτ
        have hint : ∫ z in (r τ)..(s τ),
            timeDerivWithin (Icc t₀ T_max) u τ z ^ 2 +
              a ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2 = 0 := by linarith
        have hsub_Ω : Icc (r τ) (s τ) ⊆ Icc X_A X_B :=
          fun z hz ↦ ⟨(hr_mem τ hτ_mem).1.trans hz.1, hz.2.trans (hs_mem τ hτ_mem).2⟩
        have hcont : ContinuousOn (fun z ↦ timeDerivWithin (Icc t₀ T_max) u τ z ^ 2 +
            a ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2) (Icc (r τ) (s τ)) :=
          ((((continuousOn_timeDerivWithin hu'.1 hIT hΩ).comp
            (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hτ_mem, hz⟩).pow 2).add
            (continuousOn_const.mul
              (((continuousOn_spaceDerivWithin hu'.1 hIT hΩ).comp
                (continuousOn_const.prodMk continuousOn_id)
                fun z hz ↦ ⟨hτ_mem, hz⟩).pow 2))).mono hsub_Ω
        have hz := eqOn_zero_of_integral_eq_zero (hrs_lt τ hτ) hcont (fun _ _ ↦ by positivity)
          hint hy
        simp only [Pi.zero_apply] at hz
        have hut_z : timeDerivWithin (Icc t₀ T_max) u τ y = 0 := by
          have : timeDerivWithin (Icc t₀ T_max) u τ y ^ 2 ≤ 0 := by
            nlinarith [sq_nonneg (spaceDerivWithin (Icc X_A X_B) u τ y), sq_nonneg a]
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
        have hux_z : spaceDerivWithin (Icc X_A X_B) u τ y = 0 := by
          rw [hut_z, zero_pow two_ne_zero, zero_add, mul_eq_zero, sq_eq_zero_iff,
            sq_eq_zero_iff] at hz
          exact hz.resolve_left ha_pos.ne'
        exact ⟨hut_z, hux_z⟩
      have hIcc_zero : ∀ τ ∈ Icc t₀ T_max, ∀ y ∈ Icc (r τ) (s τ),
          timeDerivWithin (Icc t₀ T_max) u τ y = 0 ∧
            spaceDerivWithin (Icc X_A X_B) u τ y = 0 := by
        intro τ hτ y hy
        rcases eq_or_lt_of_le hτ.1 with rfl | ht₀τ
        · have hyΩ : y ∈ Icc X_A X_B := ⟨by simpa [r] using hy.1, by simpa [s] using hy.2⟩
          exact ⟨hut0' y hyΩ, spaceDerivWithin_eq_zero_of_eq_zero_slice hu0 hyΩ⟩
        · have hyΩ : y ∈ Icc X_A X_B :=
            ⟨(hr_mem τ hτ).1.trans hy.1, hy.2.trans (hs_mem τ hτ).2⟩
          have hsub_I : Icc t₀ τ ⊆ Icc t₀ T_max := Icc_subset_Icc_right hτ.2
          have hcont_t : ContinuousOn (fun σ ↦ timeDerivWithin (Icc t₀ T_max) u σ y) (Icc t₀ τ) :=
            ((continuousOn_timeDerivWithin hu'.1 hIT hΩ).comp
              (continuousOn_id.prodMk continuousOn_const)
              fun σ hσ ↦ ⟨hsub_I hσ, hyΩ⟩)
          have hcont_x : ContinuousOn (fun σ ↦ spaceDerivWithin (Icc X_A X_B) u σ y) (Icc t₀ τ) :=
            ((continuousOn_spaceDerivWithin hu'.1 hIT hΩ).comp
              (continuousOn_id.prodMk continuousOn_const)
              fun σ hσ ↦ ⟨hsub_I hσ, hyΩ⟩)
          have heq_t : EqOn (fun σ ↦ timeDerivWithin (Icc t₀ T_max) u σ y) 0 (Ico t₀ τ) := by
            intro σ hσ
            have hσT : σ ∈ Ico t₀ T_max := ⟨hσ.1, lt_of_lt_of_le hσ.2 hτ.2⟩
            have hyσ : y ∈ Icc (r σ) (s σ) :=
              ⟨(by dsimp [r]; nlinarith [hσ.2] : r σ ≤ r τ).trans hy.1,
                hy.2.trans (by dsimp [s]; nlinarith [hσ.2])⟩
            exact (hIco_zero σ hσT y hyσ).1
          have heq_x : EqOn (fun σ ↦ spaceDerivWithin (Icc X_A X_B) u σ y) 0 (Ico t₀ τ) := by
            intro σ hσ
            have hσT : σ ∈ Ico t₀ T_max := ⟨hσ.1, lt_of_lt_of_le hσ.2 hτ.2⟩
            have hyσ : y ∈ Icc (r σ) (s σ) :=
              ⟨(by dsimp [r]; nlinarith [hσ.2] : r σ ≤ r τ).trans hy.1,
                hy.2.trans (by dsimp [s]; nlinarith [hσ.2])⟩
            exact (hIco_zero σ hσT y hyσ).2
          refine ⟨?_, ?_⟩
          · exact heq_t.of_subset_closure hcont_t continuousOn_const Ico_subset_Icc_self
              (by rw [closure_Ico ht₀τ.ne]) ⟨ht₀τ.le, le_rfl⟩
          · exact heq_x.of_subset_closure hcont_x continuousOn_const Ico_subset_Icc_self
              (by rw [closure_Ico ht₀τ.ne]) ⟨ht₀τ.le, le_rfl⟩
      have htT : t ∈ Icc t₀ T_max := by
        refine ⟨ht.1, le_min ht.2 ?_⟩
        have h1 : 2 * a * (t - t₀) ≤ X_B - X_A := by linarith
        linarith [(le_div_iff₀' (by positivity : 0 < 2 * a)).mpr h1]
      have hxrs : x ∈ Icc (r t) (s t) := ⟨hconeL, by dsimp [s]; linarith⟩
      refine ⟨?_, (hIcc_zero t htT x hxrs).2⟩
      refine eq_zero_of_timeDerivWithin_Icc_eq_zero ht₀T hu'.1 htT hx (hu0 x hx) ?_
      intro σ hσ
      have hσT : σ ∈ Icc t₀ T_max := Icc_subset_Icc_right htT.2 hσ
      have hxσ : x ∈ Icc (r σ) (s σ) :=
        ⟨(by dsimp [r]; nlinarith [hσ.2] : r σ ≤ r t).trans hxrs.1,
          hxrs.2.trans (by dsimp [s]; nlinarith [hσ.2])⟩
      exact (hIcc_zero σ hσT x hxσ).1

/-- **Interior characteristic cone uniqueness (`u = 0`)**: on `[t₀, t₁] ×ˢ [X_A, X_B]`
(`t₀ ≤ t₁`, `X_A < X_B`, `0 ≤ a`), zero Cauchy data at `t₀` implies `u t x = 0` throughout the
interior characteristic dependence cone $X_A + a(t - t_0) \le x \le X_B - a(t - t_0)$, without
requiring any boundary conditions at $X_A$ or $X_B$. -/
theorem eq_zero_of_isWave1DSolOn_interiorCone {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hconeL : X_A + a * (t - t₀) ≤ x) (hconeR : x + a * (t - t₀) ≤ X_B) :
    u t x = 0 :=
  (interiorCone_aux ha ht₀₁ hAB hu hu0 hut0 ht hx hconeL hconeR).1

/-- **Interior characteristic cone gradient uniqueness ($\partial_x u = 0$)**: under the
hypotheses of `eq_zero_of_isWave1DSolOn_interiorCone`, `spaceDerivWithin (Icc X_A X_B) u t x = 0`
throughout the interior dependence cone $X_A + a(t - t_0) \le x \le X_B - a(t - t_0)$. -/
theorem spaceDerivWithin_eq_zero_of_isWave1DSolOn_interiorCone {a t₀ t₁ X_A X_B : ℝ}
    {u : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hconeL : X_A + a * (t - t₀) ≤ x) (hconeR : x + a * (t - t₀) ≤ X_B) :
    spaceDerivWithin (Icc X_A X_B) u t x = 0 :=
  (interiorCone_aux ha ht₀₁ hAB hu hu0 hut0 ht hx hconeL hconeR).2

end CharacteristicCones

/-! ### 3. Bounded-Interval and Semi-Infinite IBVP Uniqueness -/

section IBVPUniqueness

/-- **Bounded-interval IBVP uniqueness (`u = 0`)**: for any speed `a : ℝ`, if `u` solves
$\partial_t^2 u = a^2 \partial_x^2 u$ on `[t₀, t₁] ×ˢ [X_A, X_B]` (`t₀ ≤ t₁`, `X_A < X_B`) with
zero initial position and velocity at `t₀` and either homogeneous Dirichlet or homogeneous Neumann
boundary conditions at each endpoint `X_A` and `X_B`, then `u t x = 0` on the entire rectangle. -/
theorem eq_zero_of_isWave1DSolOn_zero_bc {a t₀ t₁ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ x = 0)
    (hbcA : (∀ t ∈ Icc t₀ t₁, u t X_A = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_A = 0))
    (hbcB : (∀ t ∈ Icc t₀ t₁, u t X_B = 0) ∨
      (∀ t ∈ Icc t₀ t₁, spaceDerivWithin (Icc X_A X_B) u t X_B = 0))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B) :
    u t x = 0 := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact hu0 x hx
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hE0 : coneEnergy a (Icc t₀ t₁) (Icc X_A X_B) u (fun _ ↦ X_A) (fun _ ↦ X_B) t₀ = 0 :=
      coneEnergy_eq_zero_of_initial_zero hAB rfl rfl hu0 hut0
    have hant := coneEnergy_antitoneOn ht₀₁' hAB hu
      (fun _ _ ↦ ⟨le_rfl, hAB.le⟩) (fun _ _ ↦ ⟨hAB.le, le_rfl⟩)
      continuousOn_const continuousOn_const
      (fun _ _ ↦ differentiableAt_const X_A) (fun _ _ ↦ differentiableAt_const X_B)
      (fun _ hτ ↦ left_bc_flux_nonpos hbcA hτ) (fun _ hτ ↦ right_bc_flux_nonpos hbcB hτ)
    refine eq_zero_of_timeDerivWithin_Icc_eq_zero ht₀₁' hu.1 ht hx (hu0 x hx) ?_
    intro τ hτ
    have hτI : τ ∈ Icc t₀ t₁ := Icc_subset_Icc_right ht.2 hτ
    have hEτ : coneEnergy a (Icc t₀ t₁) (Icc X_A X_B) u (fun _ ↦ X_A) (fun _ ↦ X_B) τ = 0 :=
      le_antisymm ((hant ⟨le_rfl, ht₀₁'.le⟩ hτI hτ.1).trans hE0.le) (coneEnergy_nonneg hAB.le)
    rw [coneEnergy_def] at hEτ
    have hint : ∫ z in X_A..X_B,
        timeDerivWithin (Icc t₀ t₁) u τ z ^ 2 +
          a ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2 = 0 := by linarith
    have hcont : ContinuousOn (fun z ↦ timeDerivWithin (Icc t₀ t₁) u τ z ^ 2 +
        a ^ 2 * spaceDerivWithin (Icc X_A X_B) u τ z ^ 2) (Icc X_A X_B) :=
      (((continuousOn_timeDerivWithin hu.1 hI hΩ).comp
        (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hτI, hz⟩).pow 2).add
        (continuousOn_const.mul
          (((continuousOn_spaceDerivWithin hu.1 hI hΩ).comp
            (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hτI, hz⟩).pow 2))
    have hz := eqOn_zero_of_integral_eq_zero hAB hcont (fun _ _ ↦ by positivity) hint hx
    simp only [Pi.zero_apply] at hz
    have hsq : timeDerivWithin (Icc t₀ t₁) u τ x ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (spaceDerivWithin (Icc X_A X_B) u τ x), sq_nonneg a]
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- **Semi-infinite IBVP uniqueness (`u = 0`)**: on `[t₀, ∞) ×ˢ [X_A, X_B]` (`X_A < X_B`), zero
initial position and velocity at `t₀` together with homogeneous Dirichlet or Neumann boundary
conditions at `X_A` and `X_B` imply `u t x = 0` for all `t ≥ t₀` and `x ∈ [X_A, X_B]`. -/
theorem eq_zero_of_isWave1DSolOn_Ici_zero_bc {a t₀ X_A X_B : ℝ} {u : ℝ → ℝ → ℝ}
    (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Ici t₀) (Icc X_A X_B) u)
    (hu0 : ∀ x ∈ Icc X_A X_B, u t₀ x = 0)
    (hut0 : ∀ x ∈ Icc X_A X_B, timeDerivWithin (Ici t₀) u t₀ x = 0)
    (hbcA : (∀ t ∈ Ici t₀, u t X_A = 0) ∨
      (∀ t ∈ Ici t₀, spaceDerivWithin (Icc X_A X_B) u t X_A = 0))
    (hbcB : (∀ t ∈ Ici t₀, u t X_B = 0) ∨
      (∀ t ∈ Ici t₀, spaceDerivWithin (Icc X_A X_B) u t X_B = 0))
    {t x : ℝ} (ht : t ∈ Ici t₀) (hx : x ∈ Icc X_A X_B) :
    u t x = 0 := by
  set t₁ : ℝ := max t (t₀ + 1)
  have ht₀₁ : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_right t (t₀ + 1))
  have hsub : Icc t₀ t₁ ⊆ Ici t₀ := Icc_subset_Ici_self
  have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  have hu' : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u :=
    hu.mono hI (uniqueDiffOn_Ici t₀) hΩ hΩ hsub Subset.rfl
  have hut0' : ∀ y ∈ Icc X_A X_B, timeDerivWithin (Icc t₀ t₁) u t₀ y = 0 := by
    intro y hy
    rw [timeDerivWithin_mono hu.1 hI (uniqueDiffOn_Ici t₀) hsub ⟨le_rfl, ht₀₁.le⟩ hy]
    exact hut0 y hy
  exact eq_zero_of_isWave1DSolOn_zero_bc ht₀₁.le hAB hu' hu0 hut0'
    (hbcA.imp (fun h τ hτ ↦ h τ (hsub hτ)) (fun h τ hτ ↦ h τ (hsub hτ)))
    (hbcB.imp (fun h τ hτ ↦ h τ (hsub hτ)) (fun h τ hτ ↦ h τ (hsub hτ)))
    ⟨ht, le_max_left t (t₀ + 1)⟩ hx

private lemma sub_timeDerivWithin_eq_zero {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hv : ContDiffOn ℝ 2 (uncurry v) (I ×ˢ Ω))
    (hI : UniqueDiffOn ℝ I) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    (h : timeDerivWithin I u t x = timeDerivWithin I v t x) :
    timeDerivWithin I (u - v) t x = 0 := by
  rw [timeDerivWithin_sub hu hv hI ht hx, sub_eq_zero]
  exact h

private lemma sub_spaceDerivWithin_eq_zero {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hv : ContDiffOn ℝ 2 (uncurry v) (I ×ˢ Ω))
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    (h : spaceDerivWithin Ω u t x = spaceDerivWithin Ω v t x) :
    spaceDerivWithin Ω (u - v) t x = 0 := by
  rw [spaceDerivWithin_sub hu hv hΩ ht hx, sub_eq_zero]
  exact h

/-- Two-solution left-boundary characteristic cone uniqueness (`u = v`). -/
theorem eqOn_leftCone_of_isWave1DSolOn {a t₀ t₁ X_A X_B : ℝ} {u v : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Icc t₀ t₁) u t₀ x = timeDerivWithin (Icc t₀ t₁) v t₀ x)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_A = v t X_A) ∨
      (∀ t ∈ Icc t₀ t₁,
        spaceDerivWithin (Icc X_A X_B) u t X_A = spaceDerivWithin (Icc X_A X_B) v t X_A))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : x + a * (t - t₀) ≤ X_B) :
    u t x = v t x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact huv0 x hx
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hdiff := eq_zero_of_isWave1DSolOn_leftCone ha ht₀₁'.le hAB (hu.sub hv hI hΩ)
      (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
      (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 hI ⟨le_rfl, ht₀₁'.le⟩ hy (huvt0 y hy))
      (hbc.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
        (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨le_rfl, hAB.le⟩ (h τ hτ)))
      ht hx hcone
    exact sub_eq_zero.mp hdiff

/-- Two-solution left-boundary characteristic cone gradient uniqueness
($\partial_x u = \partial_x v$). -/
theorem spaceDerivWithin_eqOn_leftCone_of_isWave1DSolOn {a t₀ t₁ X_A X_B : ℝ} {u v : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Icc t₀ t₁) u t₀ x = timeDerivWithin (Icc t₀ t₁) v t₀ x)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_A = v t X_A) ∨
      (∀ t ∈ Icc t₀ t₁,
        spaceDerivWithin (Icc X_A X_B) u t X_A = spaceDerivWithin (Icc X_A X_B) v t X_A))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : x + a * (t - t₀) ≤ X_B) :
    spaceDerivWithin (Icc X_A X_B) u t x = spaceDerivWithin (Icc X_A X_B) v t x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact spaceDerivWithin_congrOn hx huv0
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hdiff := spaceDerivWithin_eq_zero_of_isWave1DSolOn_leftCone ha ht₀₁'.le hAB
      (hu.sub hv hI hΩ)
      (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
      (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 hI ⟨le_rfl, ht₀₁'.le⟩ hy (huvt0 y hy))
      (hbc.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
        (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨le_rfl, hAB.le⟩ (h τ hτ)))
      ht hx hcone
    rw [spaceDerivWithin_sub hu.1 hv.1 hΩ ht hx, sub_eq_zero] at hdiff
    exact hdiff

/-- Two-solution right-boundary characteristic cone uniqueness (`u = v`). -/
theorem eqOn_rightCone_of_isWave1DSolOn {a t₀ t₁ X_A X_B : ℝ} {u v : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Icc t₀ t₁) u t₀ x = timeDerivWithin (Icc t₀ t₁) v t₀ x)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_B = v t X_B) ∨
      (∀ t ∈ Icc t₀ t₁,
        spaceDerivWithin (Icc X_A X_B) u t X_B = spaceDerivWithin (Icc X_A X_B) v t X_B))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : X_A + a * (t - t₀) ≤ x) :
    u t x = v t x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact huv0 x hx
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hdiff := eq_zero_of_isWave1DSolOn_rightCone ha ht₀₁'.le hAB (hu.sub hv hI hΩ)
      (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
      (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 hI ⟨le_rfl, ht₀₁'.le⟩ hy (huvt0 y hy))
      (hbc.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
        (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨hAB.le, le_rfl⟩ (h τ hτ)))
      ht hx hcone
    exact sub_eq_zero.mp hdiff

/-- Two-solution right-boundary characteristic cone gradient uniqueness
($\partial_x u = \partial_x v$). -/
theorem spaceDerivWithin_eqOn_rightCone_of_isWave1DSolOn {a t₀ t₁ X_A X_B : ℝ} {u v : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Icc t₀ t₁) u t₀ x = timeDerivWithin (Icc t₀ t₁) v t₀ x)
    (hbc : (∀ t ∈ Icc t₀ t₁, u t X_B = v t X_B) ∨
      (∀ t ∈ Icc t₀ t₁,
        spaceDerivWithin (Icc X_A X_B) u t X_B = spaceDerivWithin (Icc X_A X_B) v t X_B))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hcone : X_A + a * (t - t₀) ≤ x) :
    spaceDerivWithin (Icc X_A X_B) u t x = spaceDerivWithin (Icc X_A X_B) v t x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact spaceDerivWithin_congrOn hx huv0
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hdiff := spaceDerivWithin_eq_zero_of_isWave1DSolOn_rightCone ha ht₀₁'.le hAB
      (hu.sub hv hI hΩ)
      (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
      (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 hI ⟨le_rfl, ht₀₁'.le⟩ hy (huvt0 y hy))
      (hbc.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
        (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨hAB.le, le_rfl⟩ (h τ hτ)))
      ht hx hcone
    rw [spaceDerivWithin_sub hu.1 hv.1 hΩ ht hx, sub_eq_zero] at hdiff
    exact hdiff

/-- Two-solution interior characteristic cone uniqueness (`u = v`). -/
theorem eqOn_interiorCone_of_isWave1DSolOn {a t₀ t₁ X_A X_B : ℝ} {u v : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Icc t₀ t₁) u t₀ x = timeDerivWithin (Icc t₀ t₁) v t₀ x)
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hconeL : X_A + a * (t - t₀) ≤ x) (hconeR : x + a * (t - t₀) ≤ X_B) :
    u t x = v t x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact huv0 x hx
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hdiff := eq_zero_of_isWave1DSolOn_interiorCone ha ht₀₁'.le hAB (hu.sub hv hI hΩ)
      (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
      (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 hI ⟨le_rfl, ht₀₁'.le⟩ hy (huvt0 y hy))
      ht hx hconeL hconeR
    exact sub_eq_zero.mp hdiff

/-- Two-solution interior characteristic cone gradient uniqueness
($\partial_x u = \partial_x v$). -/
theorem spaceDerivWithin_eqOn_interiorCone_of_isWave1DSolOn {a t₀ t₁ X_A X_B : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Icc t₀ t₁) u t₀ x = timeDerivWithin (Icc t₀ t₁) v t₀ x)
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B)
    (hconeL : X_A + a * (t - t₀) ≤ x) (hconeR : x + a * (t - t₀) ≤ X_B) :
    spaceDerivWithin (Icc X_A X_B) u t x = spaceDerivWithin (Icc X_A X_B) v t x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact spaceDerivWithin_congrOn hx huv0
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hdiff := spaceDerivWithin_eq_zero_of_isWave1DSolOn_interiorCone ha ht₀₁'.le hAB
      (hu.sub hv hI hΩ)
      (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
      (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 hI ⟨le_rfl, ht₀₁'.le⟩ hy (huvt0 y hy))
      ht hx hconeL hconeR
    rw [spaceDerivWithin_sub hu.1 hv.1 hΩ ht hx, sub_eq_zero] at hdiff
    exact hdiff

/-- Two-solution bounded-interval IBVP uniqueness (`u = v` on `[t₀, t₁] ×ˢ [X_A, X_B]`). -/
theorem eqOn_of_isWave1DSolOn_eq_bc {a t₀ t₁ X_A X_B : ℝ} {u v : ℝ → ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Icc t₀ t₁) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Icc t₀ t₁) u t₀ x = timeDerivWithin (Icc t₀ t₁) v t₀ x)
    (hbcA : (∀ t ∈ Icc t₀ t₁, u t X_A = v t X_A) ∨
      (∀ t ∈ Icc t₀ t₁,
        spaceDerivWithin (Icc X_A X_B) u t X_A = spaceDerivWithin (Icc X_A X_B) v t X_A))
    (hbcB : (∀ t ∈ Icc t₀ t₁, u t X_B = v t X_B) ∨
      (∀ t ∈ Icc t₀ t₁,
        spaceDerivWithin (Icc X_A X_B) u t X_B = spaceDerivWithin (Icc X_A X_B) v t X_B))
    {t x : ℝ} (ht : t ∈ Icc t₀ t₁) (hx : x ∈ Icc X_A X_B) :
    u t x = v t x := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁'
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact huv0 x hx
  · have hI : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁'
    have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
    have hdiff := eq_zero_of_isWave1DSolOn_zero_bc ht₀₁'.le hAB (hu.sub hv hI hΩ)
      (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
      (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 hI ⟨le_rfl, ht₀₁'.le⟩ hy (huvt0 y hy))
      (hbcA.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
        (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨le_rfl, hAB.le⟩ (h τ hτ)))
      (hbcB.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
        (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨hAB.le, le_rfl⟩ (h τ hτ)))
      ht hx
    exact sub_eq_zero.mp hdiff

/-- Two-solution semi-infinite IBVP uniqueness (`u = v` on `[t₀, ∞) ×ˢ [X_A, X_B]`). -/
theorem eqOn_Ici_of_isWave1DSolOn_eq_bc {a t₀ X_A X_B : ℝ} {u v : ℝ → ℝ → ℝ}
    (hAB : X_A < X_B)
    (hu : IsWave1DSolOn a (Ici t₀) (Icc X_A X_B) u)
    (hv : IsWave1DSolOn a (Ici t₀) (Icc X_A X_B) v)
    (huv0 : ∀ x ∈ Icc X_A X_B, u t₀ x = v t₀ x)
    (huvt0 : ∀ x ∈ Icc X_A X_B,
      timeDerivWithin (Ici t₀) u t₀ x = timeDerivWithin (Ici t₀) v t₀ x)
    (hbcA : (∀ t ∈ Ici t₀, u t X_A = v t X_A) ∨
      (∀ t ∈ Ici t₀,
        spaceDerivWithin (Icc X_A X_B) u t X_A = spaceDerivWithin (Icc X_A X_B) v t X_A))
    (hbcB : (∀ t ∈ Ici t₀, u t X_B = v t X_B) ∨
      (∀ t ∈ Ici t₀,
        spaceDerivWithin (Icc X_A X_B) u t X_B = spaceDerivWithin (Icc X_A X_B) v t X_B))
    {t x : ℝ} (ht : t ∈ Ici t₀) (hx : x ∈ Icc X_A X_B) :
    u t x = v t x := by
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  have hdiff := eq_zero_of_isWave1DSolOn_Ici_zero_bc hAB (hu.sub hv (uniqueDiffOn_Ici t₀) hΩ)
    (fun y hy ↦ sub_eq_zero.mpr (huv0 y hy))
    (fun y hy ↦ sub_timeDerivWithin_eq_zero hu.1 hv.1 (uniqueDiffOn_Ici t₀) le_rfl hy (huvt0 y hy))
    (hbcA.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
      (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨le_rfl, hAB.le⟩ (h τ hτ)))
    (hbcB.imp (fun h τ hτ ↦ sub_eq_zero.mpr (h τ hτ))
      (fun h τ hτ ↦ sub_spaceDerivWithin_eq_zero hu.1 hv.1 hΩ hτ ⟨hAB.le, le_rfl⟩ (h τ hτ)))
    ht hx
  exact sub_eq_zero.mp hdiff

end IBVPUniqueness

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Standing-wave sharpness witness: `(t, x) ↦ Real.cos (a * t) * Real.sin x` is a nontrivial
classical wave solution on any `UniqueDiffOn` product domain `I ×ˢ Ω`, demonstrating that nonzero
initial displacement produces a nonzero solution. -/
theorem isWave1DSolOn_cos_sin_witness (a : ℝ) {I Ω : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (fun t x ↦ Real.cos (a * t) * Real.sin x) ∧
      (fun t x ↦ Real.cos (a * t) * Real.sin x) 0 (Real.pi / 2) = 1 := by
  refine ⟨?_, by simp⟩
  have hcd : ContDiff ℝ 2 (uncurry fun t x ↦ Real.cos (a * t) * Real.sin x) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_sin.comp contDiff_snd)
  refine isWave1DSolOn_of_contDiff hcd (fun t x ↦ ?_) hI hΩ
  have ht1 : ∀ τ, deriv (fun σ ↦ Real.cos (a * σ) * Real.sin x) τ =
      -a * Real.sin (a * τ) * Real.sin x := by
    intro τ
    have h1 : HasDerivAt (fun σ ↦ Real.cos (a * σ)) (-Real.sin (a * τ) * a) τ :=
      (Real.hasDerivAt_cos (a * τ)).comp τ (by simpa using (hasDerivAt_id τ).const_mul a)
    exact (h1.mul_const (Real.sin x)).congr_deriv (by ring) |>.deriv
  have ht2 : deriv (fun τ ↦ deriv (fun σ ↦ Real.cos (a * σ) * Real.sin x) τ) t =
      -a ^ 2 * Real.cos (a * t) * Real.sin x := by
    rw [funext ht1]
    have h1 : HasDerivAt (fun τ ↦ Real.sin (a * τ)) (Real.cos (a * t) * a) t :=
      (Real.hasDerivAt_sin (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
    exact ((h1.const_mul (-a)).mul_const (Real.sin x)).congr_deriv (by ring) |>.deriv
  have hx1 : ∀ y, deriv (fun z ↦ Real.cos (a * t) * Real.sin z) y =
      Real.cos (a * t) * Real.cos y := by
    intro y
    exact ((Real.hasDerivAt_sin y).const_mul (Real.cos (a * t))).deriv
  have hx2 : deriv (deriv (fun z ↦ Real.cos (a * t) * Real.sin z)) x =
      -(Real.cos (a * t) * Real.sin x) := by
    rw [funext hx1]
    exact ((Real.hasDerivAt_cos x).const_mul (Real.cos (a * t))).congr_deriv (by ring) |>.deriv
  rw [ht2, hx2]
  ring

/-- Non-solution witness: `(t, x) ↦ t ^ 2` is not a classical wave solution on any nonempty
`UniqueDiffOn` product domain `I ×ˢ Ω`. -/
theorem not_isWave1DSolOn_sq_time_witness (a : ℝ) {I Ω : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hneI : I.Nonempty) (hneΩ : Ω.Nonempty) :
    ¬ IsWave1DSolOn a I Ω (fun t _ ↦ t ^ 2) := by
  intro hsol
  rcases hneI with ⟨t₀, ht₀⟩
  rcases hneΩ with ⟨x₀, hx₀⟩
  have ht1 : ∀ τ ∈ I, timeDerivWithin I (fun σ _ ↦ σ ^ 2) τ x₀ = 2 * τ := by
    intro τ hτ
    have hd : HasDerivAt (fun σ : ℝ ↦ σ ^ 2) (2 * τ) τ := by
      simp only [sq]
      exact ((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).congr_deriv (by ring)
    rw [timeDerivWithin_def, hd.hasDerivWithinAt.derivWithin (hI τ hτ)]
  have ht2 : timeDerivWithin I (timeDerivWithin I (fun σ _ ↦ σ ^ 2)) t₀ x₀ = 2 := by
    rw [timeDerivWithin_congrOn (v := fun σ _ ↦ 2 * σ) ht₀ ht1]
    have hd : HasDerivAt (fun σ : ℝ ↦ 2 * σ) 2 t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul (2 : ℝ)
    rw [timeDerivWithin_def, hd.hasDerivWithinAt.derivWithin (hI t₀ ht₀)]
  have hx1 : ∀ y ∈ Ω, spaceDerivWithin Ω (fun σ _ ↦ σ ^ 2) t₀ y = 0 := fun _ _ ↦
    spaceDerivWithin_const Ω (t₀ ^ 2) t₀ _
  have hx2 : spaceDerivWithin Ω (spaceDerivWithin Ω (fun σ _ ↦ σ ^ 2)) t₀ x₀ = 0 := by
    rw [spaceDerivWithin_congrOn (v := 0) hx₀ hx1, spaceDerivWithin_zero]
  have hpde := hsol.2 t₀ ht₀ x₀ hx₀
  rw [ht2, hx2, mul_zero] at hpde
  norm_num at hpde

end Witnesses

end Wave1D
