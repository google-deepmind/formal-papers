/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.Duhamel1D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Converse Duhamel Representation, Backward Light-Cone Uniqueness, and 1D Huygens Wake

This module continues `PaperLib.Analysis.Wave.Duhamel1D` by establishing the converse
representation theory, backward light-cone unique continuation, and one-dimensional Huygens wake
phenomena for the 1D wave operator `∂_t² - ∂_x²`:
1. **Converse Duhamel representation** (`PDE.eq_dAlembert_add_waveDuhamel1D_of_contDiffOn`):
   every `C²` function `u` on `[0, T) × ℝ` (`0 < T`) satisfies
   `u t x = dAlembert (u 0) v₀ t x + waveDuhamel1D box t x`, where `v₀ y = ∂_t u(0, y)` within
   `[0, T)` and `box s y = ∂_t² u(s, y) - ∂_x² u(s, y)`.
2. **Backward light-cone unique continuation**
   (`PDE.eq_zero_on_lightCone_of_norm_waveOp_le`):
   if `u ∈ C²([0, T) × ℝ; E)` vanishes with its initial velocity on `[x₀ - t₀, x₀ + t₀]` and
   satisfies `‖□u s y‖ ≤ K * ‖u s y‖` throughout the backward light-cone `Δ(t₀, x₀)`, then
   `u s y = 0` throughout `Δ(t₀, x₀)` via factorial Volterra iteration `B * (K * t₀ * s) ^ n / n!`.
3. **Exterior support vanishing, interior wake plateau, conditional Huygens principle, and
   tent-velocity persistent wake** (`PDE.dAlembert_eq_zero_of_lt_abs`,
   `PDE.dAlembert_eq_half_integral_of_le_sub_abs`,
   `PDE.dAlembert_eq_zero_of_integral_eq_zero`,
   `PDE.dAlembert_eq_zero_outside_characteristics`,
   `PDE.dAlembert_tent_eq_half_of_le_sub_abs`).

## Main declarations

* `PDE.eq_dAlembert_add_waveDuhamel1D_of_contDiffOn`
* `PDE.eq_zero_on_lightCone_of_norm_waveOp_le`
* `PDE.dAlembert_eq_zero_of_lt_abs`
* `PDE.dAlembert_eq_half_integral_of_le_sub_abs`
* `PDE.dAlembert_eq_zero_of_integral_eq_zero`
* `PDE.dAlembert_eq_zero_outside_characteristics`
* `PDE.dAlembert_tent_eq_half_of_le_sub_abs`

## References

* Shunsuke Kitamura, Katsuaki Morisawa, Hiroyuki Takamura, *The lifespan of classical solutions
  of semilinear wave equations with spatial weights and compactly supported data in one space
  dimension*, arXiv:2103.08156 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Function Filter MeasureTheory Metric Set TauCeti.PDE intervalIntegral
open scoped ContDiff Interval Topology

/-! ### Section 5: Converse Duhamel representation and backward light-cone uniqueness -/

section RepresentationAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma triangle_integral_eq_waveDuhamel1D {t : ℝ} (ht : 0 ≤ t) (x : ℝ) {box : ℝ → ℝ → E}
    (hbox_cont : ContinuousOn (uncurry box) (Icc 0 t ×ˢ univ)) :
    IntervalIntegrable (fun s ↦ ∫ τ in (0 : ℝ)..s, box τ (x - t + 2 * s - τ)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, box τ (x - t + 2 * s - τ)) =
        waveDuhamel1D box t x := by
  let G : ℝ → ℝ → E := fun s τ ↦ if τ ≤ s then box τ (x - t + 2 * s - τ) else 0
  have hbox_rect : ContinuousOn (fun q : ℝ × ℝ ↦ box q.2 (x - t + 2 * q.1 - q.2))
      (Icc 0 t ×ˢ Icc 0 t) :=
    hbox_cont.comp (continuous_snd.prodMk
      ((continuous_const.add
        (continuous_const.mul continuous_fst)).sub continuous_snd)).continuousOn
      fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hT_meas : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hG_int : Integrable (uncurry G)
      ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t))) := by
    rw [Measure.prod_restrict]
    have hG_eq : uncurry G = {q : ℝ × ℝ | q.2 ≤ q.1}.indicator
        (fun q ↦ box q.2 (x - t + 2 * q.1 - q.2)) := by
      ext ⟨s, τ⟩; simp [G, indicator]
    rw [hG_eq]
    exact (hbox_rect.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hT_meas
  have hinner_eq_fub : EqOn (fun s ↦ ∫ τ in (0 : ℝ)..s, box τ (x - t + 2 * s - τ))
      (fun s ↦ ∫ τ in Icc 0 t, G s τ) (Icc 0 t) := by
    intro s hs
    dsimp only
    rw [integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
    have hset : Icc 0 t ∩ Iic s = Icc 0 s := by
      ext τ; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    have hind : ∀ τ, G s τ = (Iic s).indicator (fun τ ↦ box τ (x - t + 2 * s - τ)) τ := by
      intro τ; simp [G, indicator]
    simp_rw [hind]
    rw [setIntegral_indicator measurableSet_Iic, hset]
  have hinner_int : IntervalIntegrable
      (fun s ↦ ∫ τ in (0 : ℝ)..s, box τ (x - t + 2 * s - τ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, ← integrableOn_Icc_iff_integrableOn_Ioc]
    have hG_left : IntegrableOn (fun s ↦ ∫ τ in Icc 0 t, G s τ) (Icc 0 t) :=
      hG_int.integral_prod_left
    exact hG_left.congr_fun (fun s hs ↦ (hinner_eq_fub hs).symm) measurableSet_Icc
  refine ⟨hinner_int, ?_⟩
  rw [integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc hinner_eq_fub,
    MeasureTheory.integral_integral_swap hG_int, waveDuhamel1D_def]
  have hrhs_swap : (∫ τ in Icc 0 t, ∫ s in Icc 0 t, G s τ) =
      ∫ τ in (0 : ℝ)..t, (2 : ℝ)⁻¹ • ∫ y in (x - (t - τ))..(x + (t - τ)), box τ y := by
    rw [integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
    have hset : Icc 0 t ∩ Ici τ = Icc τ t := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hτ.1.trans h.1, h.2⟩, h.1⟩⟩
    have hind : ∀ s, G s τ = (Ici τ).indicator (fun s ↦ box τ (x - t + 2 * s - τ)) s := by
      intro s; simp [G, indicator]
    simp_rw [hind]
    rw [setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← integral_of_le hτ.2]
    have hsub : (fun s ↦ box τ (x - t + 2 * s - τ)) =
        fun s ↦ (box τ) (2 * s + (x - t - τ)) := by
      ext s; congr 1; ring
    rw [hsub, integral_comp_mul_add (box τ) two_ne_zero]
    have h1 : 2 * τ + (x - t - τ) = x - (t - τ) := by ring
    have h2 : 2 * t + (x - t - τ) = x + (t - τ) := by ring
    rw [h1, h2]
  rw [hrhs_swap, intervalIntegral.integral_smul]

variable [CompleteSpace E]

private lemma characteristic_transport_split {T : ℝ} {u : ℝ → ℝ → E}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    let S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
    let D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderivWithin ℝ (uncurry u) S
    let box : ℝ → ℝ → E := fun s y ↦
      derivWithin (fun r ↦ derivWithin (fun q ↦ u q y) (Ico 0 T) r) (Ico 0 T) s -
        deriv (deriv (u s)) y
    ContinuousOn D S ∧ ContinuousOn (uncurry box) S ∧
      (∀ y : ℝ, derivWithin (fun s ↦ u s y) (Ico 0 T) 0 = D (0, y) (1, 0)) ∧
      (∀ y : ℝ, HasDerivAt (u 0) (D (0, y) (0, 1)) y) ∧
      u t x = u 0 (x - t) + ∫ s in (0 : ℝ)..t, D (s, x - t + s) (1, 1) ∧
      ∀ s ∈ Icc 0 t, D (s, x - t + s) (1, 1) =
        D (0, 2 * s + (x - t)) (1, 1) + ∫ τ in (0 : ℝ)..s, box τ (x - t + 2 * s - τ) := by
  intro S D box
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hS_clos : ∀ p ∈ S, p ∈ closure (interior S) := fun p hp ↦ by
    have hcl : closure (interior S) = Icc 0 T ×ˢ (univ : Set ℝ) := by
      simp only [S, interior_prod_eq, interior_Ico, interior_univ, closure_prod_eq, closure_univ]
      rw [closure_Ioo hT.ne]
    rw [hcl]; exact ⟨⟨hp.1.1, hp.1.2.le⟩, mem_univ _⟩
  let U : ℝ × ℝ → E := uncurry u
  have hD_c1 : ContDiffOn ℝ 1 D S := hu.fderivWithin hS_uniq (m := 1) (by norm_num)
  have hU_diff : ∀ p ∈ S, HasFDerivWithinAt U (D p) S p := fun p hp ↦
    (hu.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hD_diff : ∀ p ∈ S, HasFDerivWithinAt D (fderivWithin ℝ D S p) S p := fun p hp ↦
    (hD_c1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hsymm : ∀ p ∈ S, IsSymmSndFDerivWithinAt ℝ U S p := fun p hp ↦
    (hu.contDiffWithinAt hp).isSymmSndFDerivWithinAt (by simp) hS_uniq (hS_clos p hp) hp
  have hdt1 : ∀ r ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivWithinAt (fun q ↦ u q y) (D (r, y) (1, 0)) (Ico 0 T) r := fun r hr y ↦ by
    have hcomp := (hU_diff (r, y) ⟨hr, mem_univ y⟩).comp_hasDerivWithinAt r
      (TauCeti.hasDerivAt_prodMk_left r y).hasDerivWithinAt
      (by intro q hq; exact ⟨hq, mem_univ y⟩)
    exact hcomp
  have hdt2 : ∀ s ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivWithinAt (fun r ↦ derivWithin (fun q ↦ u q y) (Ico 0 T) r)
        (fderivWithin ℝ D S (s, y) (1, 0) (1, 0)) (Ico 0 T) s := fun s hs y ↦ by
    have hcomp := (hD_diff (s, y) ⟨hs, mem_univ y⟩).comp_hasDerivWithinAt s
      (TauCeti.hasDerivAt_prodMk_left s y).hasDerivWithinAt
      (by intro r hr; exact ⟨hr, mem_univ y⟩)
    have hev : (fun r ↦ derivWithin (fun q ↦ u q y) (Ico 0 T) r) =ᶠ[𝓝[Ico 0 T] s]
        fun r ↦ D (r, y) (1, 0) :=
      eventually_nhdsWithin_of_forall fun r hr ↦
        (hdt1 r hr y).derivWithin (uniqueDiffOn_Ico 0 T r hr)
    exact ((ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp_hasDerivWithinAt s
      hcomp).congr_of_eventuallyEq hev ((hdt1 s hs y).derivWithin (uniqueDiffOn_Ico 0 T s hs))
  have hdx1 : ∀ s ∈ Ico 0 T, ∀ y : ℝ, HasDerivAt (u s) (D (s, y) (0, 1)) y := fun s hs y ↦
    hasDerivWithinAt_univ.mp ((hU_diff (s, y) ⟨hs, mem_univ y⟩).comp_hasDerivWithinAt y
      (TauCeti.hasDerivAt_prodMk_right s y).hasDerivWithinAt (s := univ)
      (fun _ _ ↦ ⟨hs, mem_univ _⟩))
  have hdx2 : ∀ s ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivAt (deriv (u s)) (fderivWithin ℝ D S (s, y) (0, 1) (0, 1)) y := fun s hs y ↦ by
    have hcomp : HasDerivWithinAt (fun z ↦ D (s, z))
        ((fderivWithin ℝ D S (s, y)) (0, 1)) univ y :=
      (hD_diff (s, y) ⟨hs, mem_univ y⟩).comp_hasDerivWithinAt y
        (TauCeti.hasDerivAt_prodMk_right s y).hasDerivWithinAt (s := univ)
        (fun _ _ ↦ ⟨hs, mem_univ _⟩)
    rw [show deriv (u s) = fun z ↦ D (s, z) (0, 1) from funext fun z ↦ (hdx1 s hs z).deriv]
    exact hasDerivWithinAt_univ.mp
      ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt y hcomp)
  have hbox_D2 : ∀ s ∈ Ico 0 T, ∀ y : ℝ,
      box s y = fderivWithin ℝ D S (s, y) (1, 0) (1, 0) -
        fderivWithin ℝ D S (s, y) (0, 1) (0, 1) := fun s hs y ↦ by
    dsimp only [box]
    rw [(hdt2 s hs y).derivWithin (uniqueDiffOn_Ico 0 T s hs), (hdx2 s hs y).deriv]
  have hD2_cont : ContinuousOn (fderivWithin ℝ D S) S :=
    hD_c1.continuousOn_fderivWithin hS_uniq le_rfl
  have hbox_cont : ContinuousOn (uncurry box) S :=
    (((hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const)).congr
      fun p hp ↦ hbox_D2 p.1 hp.1 p.2
  have hD_cont : ContinuousOn D S := hu.continuousOn_fderivWithin hS_uniq (by norm_num)
  let w : ℝ × ℝ → E := fun p ↦ D p (1, 1)
  have hw_deriv : ∀ z : ℝ, ∀ τ ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ w (r, z - r)) (box τ (z - τ)) (Icc 0 t) τ := fun z τ hτ ↦ by
    have hτ_S : (τ, z - τ) ∈ S := ⟨⟨hτ.1, hτ.2.trans_lt ht.2⟩, mem_univ _⟩
    have hline : HasDerivWithinAt (fun r : ℝ ↦ (r, z - r)) ((1 : ℝ), (-1 : ℝ)) (Icc 0 t) τ :=
      ((hasDerivAt_id τ).prodMk ((hasDerivAt_const τ z).sub (hasDerivAt_id τ))).congr_deriv
        (by ext <;> norm_num) |>.hasDerivWithinAt
    have hD_τ : HasFDerivWithinAt D (fderivWithin ℝ D S (τ, z - τ)) (Icc 0 t ×ˢ univ) (τ, z - τ) :=
      (hD_diff (τ, z - τ) hτ_S).mono
        (by intro q hq; exact ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, mem_univ _⟩)
    have hcomp := hD_τ.comp_hasDerivWithinAt τ hline (by intro r hr; exact ⟨hr, mem_univ _⟩)
    refine ((ContinuousLinearMap.apply ℝ E (1, 1)).hasFDerivAt.comp_hasDerivWithinAt
      τ hcomp).congr_deriv ?_
    have he1 : ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) := by ext <;> norm_num
    have he2 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> norm_num
    change fderivWithin ℝ D S (τ, z - τ) (1, -1) (1, 1) = box τ (z - τ)
    rw [he1, he2, map_sub, sub_apply, map_add, map_add,
      hbox_D2 τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩ (z - τ),
      show fderivWithin ℝ D S (τ, z - τ) (0, 1) (1, 0) =
        fderivWithin ℝ D S (τ, z - τ) (1, 0) (0, 1) by
        simpa [D] using (hsymm (τ, z - τ) hτ_S (1, 0) (0, 1)).symm]
    abel
  have hw_eq : ∀ z : ℝ, ∀ s ∈ Icc 0 t,
      w (s, z - s) = w (0, z) + ∫ τ in (0 : ℝ)..s, box τ (z - τ) := fun z s hs ↦ by
    have hint : IntervalIntegrable (fun τ ↦ box τ (z - τ)) volume 0 s :=
      (hbox_cont.comp (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn
        fun τ hτ ↦ by
          rw [uIcc_of_le hs.1] at hτ
          exact ⟨⟨hτ.1, (hτ.2.trans hs.2).trans_lt ht.2⟩, mem_univ _⟩).intervalIntegrable
    have hsub : (Ioo (0 : ℝ) s) ⊆ Icc 0 t := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (fun τ hτ ↦ ((hw_deriv z τ ⟨hτ.1, hτ.2.trans hs.2⟩).mono
        (Icc_subset_Icc_right hs.2)).continuousWithinAt)
      (fun τ hτ ↦ ((hw_deriv z τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).mono hsub).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2))) hint
    exact eq_add_of_sub_eq' (by simpa only [sub_zero] using hftc.symm)
  have hψ_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ u r (x - t + r)) (w (s, x - t + s)) (Icc 0 t) s := fun s hs ↦ by
    have hline : HasDerivWithinAt (fun r : ℝ ↦ (r, x - t + r)) ((1 : ℝ), (1 : ℝ)) (Icc 0 t) s :=
      ((hasDerivAt_id s).prodMk ((hasDerivAt_const s (x - t)).add (hasDerivAt_id s))).congr_deriv
        (by ext <;> norm_num) |>.hasDerivWithinAt
    have hU_s : HasFDerivWithinAt U (D (s, x - t + s)) (Icc 0 t ×ˢ univ) (s, x - t + s) :=
      (hU_diff (s, x - t + s) ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, mem_univ _⟩).mono
        (by intro q hq; exact ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, mem_univ _⟩)
    exact hU_s.comp_hasDerivWithinAt s hline (by intro r hr; exact ⟨hr, mem_univ _⟩)
  have hψ_int : IntervalIntegrable (fun s ↦ w (s, x - t + s)) volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ w (s, x - t + s)) (Icc 0 t) :=
      (hD_cont.clm_apply continuousOn_const).comp
        (continuous_id.prodMk ((continuous_const (y := x - t)).add continuous_id)).continuousOn
        (fun s hs ↦ ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, mem_univ _⟩)
    rw [← uIcc_of_le ht.1] at hcont; exact hcont.intervalIntegrable
  have hftc_u := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun s hs ↦ (hψ_deriv s hs).continuousWithinAt)
    (fun s hs ↦ ((hψ_deriv s ⟨hs.1.le, hs.2.le⟩).mono Ioo_subset_Icc_self).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2))) hψ_int
  refine ⟨hD_cont, hbox_cont, fun y ↦
      (hdt1 0 ⟨le_rfl, hT⟩ y).derivWithin (uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩),
    hdx1 0 ⟨le_rfl, hT⟩, eq_add_of_sub_eq' (by simpa [sub_add_cancel] using hftc_u.symm),
    fun s hs ↦ ?_⟩
  have h := hw_eq (x - t + 2 * s) s hs
  dsimp only [w] at h
  have h1 : x - t + 2 * s - s = x - t + s := by ring
  have h2 : D (0, x - t + 2 * s) (1, 1) = D (0, 2 * s + (x - t)) (1, 1) := by
    congr 2; ring_nf
  rwa [h1, h2] at h

/-- **Converse Duhamel representation on `[0, T) × ℝ`**: every `C²` function `u` on `[0, T) × ℝ`
(`0 < T`) is reconstructed from its Cauchy data `(u 0, ∂_t u(0, ·))` and wave forcing
`□u = ∂_t² u - ∂_x² u` by `u t x = dAlembert (u 0) v₀ t x + waveDuhamel1D □u t x`.
-/
theorem eq_dAlembert_add_waveDuhamel1D_of_contDiffOn {T : ℝ} {u : ℝ → ℝ → E}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    let v₀ : ℝ → E := fun y ↦ derivWithin (fun s ↦ u s y) (Ico 0 T) 0
    let box : ℝ → ℝ → E := fun s y ↦
      derivWithin (fun r ↦ derivWithin (fun q ↦ u q y) (Ico 0 T) r) (Ico 0 T) s -
        deriv (deriv (u s)) y
    u t x = dAlembert (u 0) v₀ t x + waveDuhamel1D box t x := by
  intro v₀ box
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  let S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  let D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderivWithin ℝ (uncurry u) S
  obtain ⟨hD_cont, hbox_cont, hv₀_eq, hdx0, hu_eq_add, hw_split⟩ :=
    characteristic_transport_split hu ht x
  let w : ℝ × ℝ → E := fun p ↦ D p (1, 1)
  have hslice_cont : ∀ v : ℝ × ℝ, Continuous fun z ↦ D (0, z) v := fun v ↦
    continuous_iff_continuousAt.mpr fun z ↦
      ((hD_cont.clm_apply continuousOn_const).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨⟨le_rfl, hT⟩, mem_univ _⟩).continuousAt Filter.univ_mem
  have hw0_int : IntervalIntegrable (fun s ↦ w (0, 2 * s + (x - t))) volume 0 t :=
    ((hslice_cont (1, 1)).comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 t
  obtain ⟨hinner_int, hduh_term⟩ := triangle_integral_eq_waveDuhamel1D ht.1 x
    (hbox_cont.mono fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, hq.2⟩)
  have hsplit_main : (∫ s in (0 : ℝ)..t, w (s, x - t + s)) =
      (∫ s in (0 : ℝ)..t, w (0, 2 * s + (x - t))) +
        ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, box τ (x - t + 2 * s - τ) := by
    rw [← intervalIntegral.integral_add hw0_int hinner_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact hw_split s hs
  have hw0_term : u 0 (x - t) + ∫ s in (0 : ℝ)..t, w (0, 2 * s + (x - t)) =
      dAlembert (u 0) v₀ t x := by
    have h_w0_eq : (fun z ↦ w (0, z)) = fun z ↦ v₀ z + D (0, z) (0, 1) := by
      ext z; dsimp only [w, v₀]; rw [hv₀_eq z, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hv₀_cont : Continuous v₀ := by
      rw [show v₀ = fun y ↦ D (0, y) (1, 0) from funext hv₀_eq]; exact hslice_cont (1, 0)
    have hDx_cont : Continuous fun z ↦ D (0, z) (0, 1) := hslice_cont (0, 1)
    have hsub : ∫ y in (x - t)..(x + t), D (0, y) (0, 1) = u 0 (x + t) - u 0 (x - t) :=
      integral_eq_sub_of_hasDerivAt (fun z _ ↦ hdx0 z) (hDx_cont.intervalIntegrable _ _)
    have hcomp : ∫ s in (0 : ℝ)..t, w (0, 2 * s + (x - t)) =
        (2 : ℝ)⁻¹ • ((∫ y in (x - t)..(x + t), v₀ y) + (u 0 (x + t) - u 0 (x - t))) := by
      rw [integral_comp_mul_add (fun z ↦ w (0, z)) two_ne_zero, mul_zero, zero_add,
        show 2 * t + (x - t) = x + t by ring, h_w0_eq,
        intervalIntegral.integral_add (hv₀_cont.intervalIntegrable _ _)
          (hDx_cont.intervalIntegrable _ _), hsub]
    rw [hcomp, dAlembert_def]; module
  rw [hu_eq_add, hsplit_main, ← add_assoc, hw0_term, hduh_term]

/-- **Backward light-cone unique continuation**: if `u ∈ C²([0, T) × ℝ; E)` satisfies
`u 0 y = 0` and `∂_t u(0, y) = 0` for all `y ∈ [x₀ - t₀, x₀ + t₀]` (`t₀ ∈ [0, T)`) and
`‖□u s y‖ ≤ K * ‖u s y‖` on the backward light-cone `Δ(t₀, x₀)`, then `u s y = 0` for every
`(s, y) ∈ Δ(t₀, x₀)`. -/
theorem eq_zero_on_lightCone_of_norm_waveOp_le {T : ℝ} {u : ℝ → ℝ → E}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Ico 0 T ×ˢ univ))
    {t₀ x₀ K : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hK : 0 ≤ K)
    (hu0 : ∀ y ∈ Icc (x₀ - t₀) (x₀ + t₀), u 0 y = 0)
    (hv0 : ∀ y ∈ Icc (x₀ - t₀) (x₀ + t₀), derivWithin (fun s ↦ u s y) (Ico 0 T) 0 = 0)
    (hbound : ∀ s ∈ Icc 0 t₀, ∀ y : ℝ, |y - x₀| ≤ t₀ - s →
      ‖derivWithin (fun r ↦ derivWithin (fun q ↦ u q y) (Ico 0 T) r) (Ico 0 T) s -
          deriv (deriv (u s)) y‖ ≤ K * ‖u s y‖)
    {s y : ℝ} (hs : s ∈ Icc 0 t₀) (hy : |y - x₀| ≤ t₀ - s) :
    u s y = 0 := by
  let v₀ : ℝ → E := fun z ↦ derivWithin (fun r ↦ u r z) (Ico 0 T) 0
  let box : ℝ → ℝ → E := fun r z ↦
    derivWithin (fun p ↦ derivWithin (fun q ↦ u q z) (Ico 0 T) p) (Ico 0 T) r -
      deriv (deriv (u r)) z
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc 0 t₀ ∧ |p.2 - x₀| ≤ t₀ - p.1}
  have hcone_sub : ∀ p ∈ Δ, Icc (p.2 - p.1) (p.2 + p.1) ⊆ Icc (x₀ - t₀) (x₀ + t₀) := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩ w hw
    have hzx : -(t₀ - r) ≤ z - x₀ ∧ z - x₀ ≤ t₀ - r := abs_le.mp hz
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hrep_cone : ∀ p ∈ Δ, u p.1 p.2 = waveDuhamel1D box p.1 p.2 := by
    rintro ⟨r, z⟩ hp
    have hr_T : r ∈ Ico 0 T := ⟨hp.1.1, hp.1.2.trans_lt ht₀.2⟩
    have hdA : dAlembert (u 0) v₀ r z = 0 := by
      have h0 : EqOn (u 0) (fun _ ↦ 0) (uIcc (z - r) (z + r)) := fun w hw ↦ by
        rw [uIcc_of_le (by linarith [hp.1.1])] at hw
        exact hu0 w (hcone_sub (r, z) hp hw)
      have h1 : EqOn v₀ (fun _ ↦ 0) (uIcc (z - r) (z + r)) := fun w hw ↦ by
        rw [uIcc_of_le (by linarith [hp.1.1])] at hw
        exact hv0 w (hcone_sub (r, z) hp hw)
      rw [dAlembert_congr h0 h1, dAlembert_def]
      simp
    rw [eq_dAlembert_add_waveDuhamel1D_of_contDiffOn hu hr_T z, hdA, zero_add]
  let Krect : Set (ℝ × ℝ) := Icc 0 t₀ ×ˢ Icc (x₀ - t₀) (x₀ + t₀)
  have hK_comp : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  have hu_K : ContinuousOn (uncurry u) Krect :=
    hu.continuousOn.mono fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans_lt ht₀.2⟩, mem_univ _⟩
  obtain ⟨B₀, hB₀⟩ := hK_comp.exists_bound_of_continuousOn hu_K
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hiter : ∀ n : ℕ, ∀ p ∈ Δ,
      ‖u p.1 p.2‖ ≤ B * (K * t₀ * p.1) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have hp_K : p ∈ Krect := ⟨hp.1, hcone_sub p hp ⟨by linarith [hp.1.1], by linarith [hp.1.1]⟩⟩
      have hbd0 : ‖u p.1 p.2‖ ≤ B₀ := hB₀ p hp_K
      have hle : ‖u p.1 p.2‖ ≤ B := hbd0.trans (le_max_left B₀ 0)
      simpa using hle
    | succ n ih =>
      rintro ⟨r, z⟩ hp
      have hr0 : 0 ≤ r := hp.1.1
      have hrt₀ : r ≤ t₀ := hp.1.2
      rw [hrep_cone (r, z) hp, waveDuhamel1D_def]
      have hsub_cone : ∀ τ ∈ Icc 0 r, ∀ w ∈ Icc (z - (r - τ)) (z + (r - τ)),
          (τ, w) ∈ Δ := by
        intro τ hτ w hw
        have hzx : -(t₀ - r) ≤ z - x₀ ∧ z - x₀ ≤ t₀ - r := abs_le.mp hp.2
        refine ⟨⟨hτ.1, hτ.2.trans hrt₀⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [hw.1, hw.2]
      have hbox_le : ∀ τ ∈ Ioc 0 r,
          ‖∫ w in (z - (r - τ))..(z + (r - τ)), box τ w‖ ≤
            (2 * t₀) * (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) := by
        intro τ hτ
        have hτr : τ ≤ r := hτ.2
        have hlen : |(z + (r - τ)) - (z - (r - τ))| ≤ 2 * t₀ := by
          have hdiff : (z + (r - τ)) - (z - (r - τ)) = 2 * (r - τ) := by ring
          rw [hdiff, abs_of_nonneg (by linarith)]
          linarith [hτ.1]
        have hbd : ∀ w ∈ uIoc (z - (r - τ)) (z + (r - τ)),
            ‖box τ w‖ ≤ K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ) := by
          intro w hw
          rw [uIoc_of_le (by linarith)] at hw
          have hcone_w : (τ, w) ∈ Δ := hsub_cone τ ⟨hτ.1.le, hτr⟩ w ⟨hw.1.le, hw.2⟩
          have hb1 := hbound τ hcone_w.1 w hcone_w.2
          have hb2 := ih (τ, w) hcone_w
          calc ‖box τ w‖
              ≤ K * ‖u τ w‖ := hb1
            _ ≤ K * (B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hb2 hK
            _ = K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ) := by ring
        have ht₀0 : 0 ≤ t₀ := hr0.trans hrt₀
        have hnonneg_c : 0 ≤ K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ) :=
          div_nonneg (mul_nonneg (mul_nonneg hK hB)
            (pow_nonneg (mul_nonneg (mul_nonneg hK ht₀0) hτ.1.le) n)) (Nat.cast_nonneg _)
        calc ‖∫ w in (z - (r - τ))..(z + (r - τ)), box τ w‖
            ≤ (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) *
                |(z + (r - τ)) - (z - (r - τ))| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ ≤ (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) * (2 * t₀) :=
              mul_le_mul_of_nonneg_left hlen hnonneg_c
          _ = (2 * t₀) * (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) := by ring
      have hint_rhs : IntervalIntegrable
          (fun τ : ℝ ↦ (2 * t₀) * (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ))) volume 0 r :=
        (by fun_prop : Continuous _).intervalIntegrable 0 r
      have hle_out : ‖(2 : ℝ)⁻¹ • ∫ τ in (0 : ℝ)..r,
            ∫ w in (z - (r - τ))..(z + (r - τ)), box τ w‖ ≤
          (2 : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..r,
            (2 * t₀) * (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact intervalIntegral.norm_integral_le_of_norm_le hr0
          (ae_of_all _ fun τ hτ ↦ hbox_le τ hτ) hint_rhs
      have hpow_int : ∫ τ in (0 : ℝ)..r, (τ : ℝ) ^ n = r ^ (n + 1) / ((n : ℝ) + 1) := by
        rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      have hrhs_eval : (2 : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..r,
            (2 * t₀) * (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) =
          B * (K * t₀ * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hfact : ∀ τ : ℝ,
            (2 * t₀) * (K * B * (K * t₀ * τ) ^ n / (n.factorial : ℝ)) =
              ((2 * t₀) * K * B * (K * t₀) ^ n / (n.factorial : ℝ)) * τ ^ n := fun τ ↦ by
          rw [mul_pow]; ring
        simp_rw [hfact, intervalIntegral.integral_const_mul, hpow_int, Nat.factorial_succ]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          div_mul_div_comm, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity),
          mul_pow, mul_pow, pow_succ]
        ring
      exact hle_out.trans_eq hrhs_eval
  have htend : Tendsto (fun n : ℕ ↦ B * (K * t₀ * s) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have hpow := FloorSemiring.tendsto_pow_div_factorial_atTop (K * t₀ * s)
    simpa [mul_div_assoc] using hpow.const_mul B
  have hnorm_zero : ‖u s y‖ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hiter n (s, y) ⟨hs, hy⟩)
      (norm_nonneg _)
  exact norm_eq_zero.mp hnorm_zero

end RepresentationAndUniqueness

/-! ### Section 6: 1D exterior vanishing, wake plateau, conditional Huygens, and tent witness -/

section Huygens1D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exterior support vanishing**: if `0 ≤ t`, `t + R < |x|`, and both `f` and `g` vanish for
`|y| > R`, then `dAlembert f g t x = 0`. -/
theorem dAlembert_eq_zero_of_lt_abs {f g : ℝ → E} {t x R : ℝ} (ht : 0 ≤ t)
    (hx : t + R < |x|) (hf : ∀ y, R < |y| → f y = 0) (hg : ∀ y, R < |y| → g y = 0) :
    dAlembert f g t x = 0 := by
  have hxp : R < |x + t| := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg hx0] at hx; rcases le_or_gt 0 (x + t) with h1 | h1
      · rw [abs_of_nonneg h1]; linarith
      · rw [abs_of_neg h1]; linarith
  have hxm : R < |x - t| := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx; rcases le_or_gt 0 (x - t) with h1 | h1
      · rw [abs_of_nonneg h1]; linarith
      · rw [abs_of_neg h1]; linarith
    · rw [abs_of_neg hx0] at hx; rw [abs_of_neg (by linarith)]; linarith
  have hg_zero : ∀ y ∈ uIoc (x - t) (x + t), g y = 0 := fun y hy ↦ by
    rw [uIoc_of_le (by linarith)] at hy
    refine hg y ?_
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hx0] at hx; rw [abs_of_nonneg hy0]; linarith [hy.1]
    · rw [abs_of_nonneg hx0] at hx; rw [abs_of_neg hy0]; linarith [hy.1]
    · rw [abs_of_neg hx0] at hx; rw [abs_of_nonneg hy0]; linarith [hy.2]
    · rw [abs_of_neg hx0] at hx; rw [abs_of_neg hy0]; linarith [hy.2]
  rw [dAlembert_def, hf (x + t) hxp, hf (x - t) hxm,
    intervalIntegral.integral_zero_ae (ae_of_all _ hg_zero)]
  simp

/-- **Interior 1D wake plateau**: if `0 ≤ R`, `R + |x| ≤ t`, `f` is continuous and vanishes for
`|y| > R`, and `g` vanishes for `|y| > R`, then
`dAlembert f g t x = (2 : ℝ)⁻¹ • ∫ y, g y`. -/
theorem dAlembert_eq_half_integral_of_le_sub_abs {f g : ℝ → E} {t x R : ℝ}
    (hR : 0 ≤ R) (hx : R + |x| ≤ t) (hf_cont : Continuous f)
    (hf : ∀ y, R < |y| → f y = 0) (hg : ∀ y, R < |y| → g y = 0) :
    dAlembert f g t x = (2 : ℝ)⁻¹ • ∫ y : ℝ, g y := by
  have hxm : x - t ≤ -R := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx; linarith
    · rw [abs_of_neg hx0] at hx; linarith
  have hxp : R ≤ x + t := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx; linarith
    · rw [abs_of_neg hx0] at hx; linarith
  have ht : 0 ≤ t := hR.trans ((le_add_of_nonneg_right (abs_nonneg x)).trans hx)
  have hf_le : ∀ z, R ≤ |z| → f z = 0 := by
    intro z hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact hf z hlt
    · have htend : Tendsto (fun n : ℕ ↦ f (z + (1 / ((n : ℝ) + 1)) * (if 0 ≤ z then 1 else -1)))
          atTop (𝓝 (f z)) := by
        refine hf_cont.continuousAt.tendsto.comp ?_
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds (x := z)).add
          (hinv.mul (tendsto_const_nhds (x := if (0 : ℝ) ≤ z then (1 : ℝ) else -1)))
      have hzero : ∀ n : ℕ,
          f (z + (1 / ((n : ℝ) + 1)) * (if 0 ≤ z then 1 else -1)) = 0 := fun n ↦ by
        refine hf _ ?_
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        split_ifs with hz0
        · rw [abs_of_nonneg hz0] at heq
          rw [mul_one, abs_of_pos (by linarith)]
          linarith
        · have hz_neg : z < 0 := lt_of_not_ge hz0
          rw [abs_of_neg hz_neg] at heq
          rw [mul_neg_one, abs_of_neg (by linarith)]
          linarith
      simp_rw [hzero] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
  have hfp : f (x + t) = 0 := hf_le (x + t) (by rw [abs_of_nonneg (by linarith)]; exact hxp)
  have hfm : f (x - t) = 0 := hf_le (x - t) (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hIoc_eq : ∫ y in (x - t)..(x + t), g y = ∫ y : ℝ, g y := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    have hg_ind : g = (Icc (x - t) (x + t)).indicator g := by
      ext y
      by_cases hy : y ∈ Icc (x - t) (x + t)
      · simp [indicator_of_mem hy]
      · simp only [indicator_of_notMem hy]
        refine hg y ?_
        rw [mem_Icc, not_and_or, not_le] at hy
        rcases hy with hlt | hgt
        · exact lt_of_lt_of_le (by linarith [hR, hxm, hlt]) (neg_le_abs y)
        · exact lt_of_lt_of_le (by linarith [hR, hxp, hgt]) (le_abs_self y)
    calc ∫ y in Icc (x - t) (x + t), g y
        = ∫ y, (Icc (x - t) (x + t)).indicator g y := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
      _ = ∫ y, g y := by rw [← hg_ind]
  rw [dAlembert_def, hfp, hfm, hIoc_eq]
  simp

/-- **Conditional 1D Huygens principle**: under the hypotheses of
`dAlembert_eq_half_integral_of_le_sub_abs`, if the initial velocity has zero total integral
`∫ y, g y = 0`, then `dAlembert f g t x = 0` inside the forward cone `R + |x| ≤ t`. -/
theorem dAlembert_eq_zero_of_integral_eq_zero {f g : ℝ → E} {t x R : ℝ}
    (hR : 0 ≤ R) (hx : R + |x| ≤ t) (hf_cont : Continuous f)
    (hf : ∀ y, R < |y| → f y = 0) (hg : ∀ y, R < |y| → g y = 0)
    (hmean : ∫ y : ℝ, g y = 0) :
    dAlembert f g t x = 0 := by
  rw [dAlembert_eq_half_integral_of_le_sub_abs hR hx hf_cont hf hg, hmean, smul_zero]

/-- **Combined outside-characteristics vanishing under zero velocity integral**: if `0 ≤ R`,
`0 ≤ t`, `f` is continuous and vanishes for `|y| > R`, `g` vanishes for `|y| > R`
with `∫ y, g y = 0`, then `dAlembert f g t x = 0` whenever either `t + R < |x|` (exterior) or
`R + |x| ≤ t` (interior wake). -/
theorem dAlembert_eq_zero_outside_characteristics {f g : ℝ → E} {t x R : ℝ}
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hf_cont : Continuous f)
    (hf : ∀ y, R < |y| → f y = 0) (hg : ∀ y, R < |y| → g y = 0)
    (hmean : ∫ y : ℝ, g y = 0) (hcone : t + R < |x| ∨ R + |x| ≤ t) :
    dAlembert f g t x = 0 := by
  rcases hcone with h_ext | h_int
  · exact dAlembert_eq_zero_of_lt_abs ht h_ext hf hg
  · exact dAlembert_eq_zero_of_integral_eq_zero hR h_int hf_cont hf hg hmean

/-- **Nonzero-momentum wake witness**: for zero initial displacement `f = 0` and the compactly
supported tent velocity `g₀ y = max (1 - |y|) 0`, every spacetime point `(t, x)` in the interior
wake `1 + |x| ≤ t` satisfies `dAlembert 0 g₀ t x = 2⁻¹ ≠ 0`. -/
theorem dAlembert_tent_eq_half_of_le_sub_abs {t x : ℝ} (hx : 1 + |x| ≤ t) :
    dAlembert (0 : ℝ → ℝ) (fun y : ℝ ↦ max (1 - |y|) 0) t x = (2 : ℝ)⁻¹ := by
  let g₀ : ℝ → ℝ := fun y ↦ max (1 - |y|) 0
  have hg₀_cont : Continuous g₀ := (continuous_const.sub continuous_abs).max continuous_const
  have hg₀_supp : ∀ y, (1 : ℝ) < |y| → g₀ y = 0 := fun y hy ↦ by
    simp [g₀, max_eq_right (by linarith : 1 - |y| ≤ 0)]
  have hint_left : ∫ y in (-1 : ℝ)..0, g₀ y = 2⁻¹ := by
    have hcongr : EqOn g₀ (fun y ↦ 1 + y) (uIcc (-1 : ℝ) 0) := by
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      simp only [g₀, abs_of_nonpos hy.2, sub_neg_eq_add]
      exact max_eq_left (by linarith [hy.1])
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ y ∈ uIcc (-1 : ℝ) 0,
        HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2) (1 + y) y := fun y _ ↦ by
      have h := (hasDerivAt_id y).add ((hasDerivAt_pow 2 y).div_const 2)
      refine h.congr_deriv ?_
      simp [two_mul]
    have hint : IntervalIntegrable (fun y : ℝ ↦ 1 + y) volume (-1) 0 :=
      (continuous_const.add continuous_id).intervalIntegrable (-1) 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
    norm_num
  have hint_right : ∫ y in (0 : ℝ)..1, g₀ y = 2⁻¹ := by
    have hcongr : EqOn g₀ (fun y ↦ 1 - y) (uIcc (0 : ℝ) 1) := by
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      simp only [g₀, abs_of_nonneg hy.1]
      exact max_eq_left (by linarith [hy.2])
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - y) y := fun y _ ↦ by
      have h := (hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)
      refine h.congr_deriv ?_
      simp [two_mul]
    have hint : IntervalIntegrable (fun y : ℝ ↦ 1 - y) volume 0 1 :=
      (continuous_const.sub continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
    norm_num
  have hg₀_total : ∫ y : ℝ, g₀ y = 1 := by
    have heq_Icc : ∫ y : ℝ, g₀ y = ∫ y in (-1 : ℝ)..1, g₀ y := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      have hind : g₀ = (Icc (-1 : ℝ) 1).indicator g₀ := by
        ext y
        by_cases hy : y ∈ Icc (-1 : ℝ) 1
        · simp [indicator_of_mem hy]
        · simp only [indicator_of_notMem hy]
          refine hg₀_supp y ?_
          rw [mem_Icc, not_and_or, not_le] at hy
          rcases hy with hlt | hgt
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs y)
          · exact lt_of_lt_of_le (by linarith) (le_abs_self y)
      calc ∫ y : ℝ, g₀ y
          = ∫ y : ℝ, (Icc (-1 : ℝ) 1).indicator g₀ y := by rw [← hind]
        _ = ∫ y in Icc (-1 : ℝ) 1, g₀ y :=
            MeasureTheory.integral_indicator measurableSet_Icc
    rw [heq_Icc, ← intervalIntegral.integral_add_adjacent_intervals
      (hg₀_cont.intervalIntegrable (-1) 0) (hg₀_cont.intervalIntegrable 0 1),
      hint_left, hint_right]
    norm_num
  have hres := dAlembert_eq_half_integral_of_le_sub_abs (f := (0 : ℝ → ℝ)) (g := g₀)
    zero_le_one hx continuous_const (fun _ _ ↦ rfl) hg₀_supp
  rw [hres, hg₀_total, smul_eq_mul, mul_one]

end Huygens1D

end PDE
