/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Semilinear Flows and Radial Closed-Ball Lipschitz Extensions

Global classical well-posedness on `ℝ` for semilinear nonautonomous ODEs
`x'(t) = A(t) x(t) + f(t, x(t))` with jointly continuous `(A, f)` and locally integrable spatial
Lipschitz rate `r : ℝ → ℝ`, cocycle and Grönwall comparison estimates, and radial closed-ball
Lipschitz extension (`2`-Lipschitz on normed spaces and `1`-Lipschitz on inner-product spaces).

## Main declarations

* `ODE.nonautSemilinearSol`: unique global classical solution `X(t, t₀, x₀)` on `ℝ` of
  `x'(t) = A(t) x(t) + f(t, x(t))`, `x(t₀) = x₀`.
* `ODE.nonautSemilinearSol_init`, `ODE.hasDerivAt_nonautSemilinearSol`,
  `ODE.eq_nonautSemilinearSol_of_hasDerivAt`, `ODE.nonautSemilinearSol_comp`,
  `ODE.norm_nonautSemilinearSol_sub_le`: initial condition, classical differentiability, whole-line
  uniqueness, cocycle identity, and Grönwall stability bound.
* `ODE.lipschitzWith_one_radialRetraction_inner`: sharp `1`-Lipschitz property of
  `TauCeti.radialRetraction` on a real inner-product space (needed for the factor `2 r(t)` rather
  than `4 r(t)` when extending from a closed ball).
* `ODE.radialBallExtend`, `ODE.radialBallExtend_of_norm_le`, `ODE.continuous_radialBallExtend`,
  `ODE.norm_radialBallExtend_sub_le`, `ODE.norm_radialBallExtend_sub_le_of_inner`,
  `ODE.norm_radialBallExtend_le_of_zero`: closed-ball radial cutoff extension and its continuity,
  Lipschitz, and boundedness properties.

## References

* Weijie Lu, Manuel Pinto, Y-H Xia, *Higher regularity of homeomorphisms in the Hartman-Grobman
  theorem and a conjecture on its sharpness*, arXiv:2201.12945 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology NNReal

namespace ODE

/-! ### 1. Global Classical Semilinear Flows -/

section GlobalSemilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def semilinearVec (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (t : ℝ) (x : E) : E :=
  A t x + f t x

private lemma continuous_semilinearVec {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (semilinearVec A f)) :=
  (hA.comp continuous_fst).clm_apply continuous_snd |>.add hf

private lemma isCaratheodoryLipschitzOn_semilinear {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {r : ℝ → ℝ} (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hf_lip : ∀ t : ℝ, ∀ x y : E, ‖f t x - f t y‖ ≤ r t * ‖x - y‖)
    {a b : ℝ} (hab : a ≤ b) :
    IsCaratheodoryLipschitzOn (semilinearVec A f) a b (fun t ↦ ‖A t‖ + r t) := by
  have hF : Continuous (Function.uncurry (semilinearVec A f)) := continuous_semilinearVec hA hf
  have hF_t (x : E) : Continuous fun t ↦ semilinearVec A f t x :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hk_int : IntegrableOn (fun t ↦ ‖A t‖ + r t) (Icc a b) :=
    (hA.norm.integrableOn_Icc).add (hr_loc.integrableOn_isCompact isCompact_Icc)
  refine ⟨hab, hk_int, .of_forall fun t ↦ add_nonneg (norm_nonneg _) (hr₀ t),
    fun x ↦ (hF_t x).aestronglyMeasurable, (hF_t 0).integrableOn_Icc, .of_forall fun t x y ↦ ?_⟩
  calc ‖semilinearVec A f t x - semilinearVec A f t y‖
      = ‖A t (x - y) + (f t x - f t y)‖ := by
          dsimp only [semilinearVec]; rw [map_sub]; abel_nf
    _ ≤ ‖A t (x - y)‖ + ‖f t x - f t y‖ := norm_add_le _ _
    _ ≤ ‖A t‖ * ‖x - y‖ + r t * ‖x - y‖ := add_le_add ((A t).le_opNorm _) (hf_lip t x y)
    _ = (‖A t‖ + r t) * ‖x - y‖ := by ring

private lemma eq_of_hasDerivAt_semilinear_Icc [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hf_lip : ∀ t : ℝ, ∀ x y : E, ‖f t x - f t y‖ ≤ r t * ‖x - y‖)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₁ x₂ : ℝ → E}
    (hx₁ : ∀ t ∈ Icc a b, HasDerivAt x₁ (semilinearVec A f t (x₁ t)) t)
    (hx₂ : ∀ t ∈ Icc a b, HasDerivAt x₂ (semilinearVec A f t (x₂ t)) t)
    (hinit : x₁ t₀ = x₂ t₀) :
    EqOn x₁ x₂ (Icc a b) := by
  have hF_cont : Continuous (Function.uncurry (semilinearVec A f)) := continuous_semilinearVec hA hf
  have hx₁_c : ContinuousOn x₁ (Icc a b) := fun t ht ↦ (hx₁ t ht).continuousAt.continuousWithinAt
  have hx₂_c : ContinuousOn x₂ (Icc a b) := fun t ht ↦ (hx₂ t ht).continuousAt.continuousWithinAt
  have hfwd_eq (u : ℝ → E) (hu_c : ContinuousOn u (Icc a b))
      (hu : ∀ t ∈ Icc a b, HasDerivAt u (semilinearVec A f t (u t)) t) :
      ∀ t ∈ Icc t₀ b, u t = u t₀ + ∫ s in t₀..t, semilinearVec A f s (u s) := fun t ht ↦ by
    have hcomp_c : ContinuousOn (fun s ↦ semilinearVec A f s (u s)) (Icc t₀ t) :=
      hF_cont.comp_continuousOn ((continuousOn_id).prodMk (hu_c.mono (Icc_subset_Icc ht₀.1 ht.2)))
    have hint : IntervalIntegrable (fun s ↦ semilinearVec A f s (u s)) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hcomp_c.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hu s ⟨ht₀.1.trans (uIcc_of_le ht.1 ▸ hs).1,
        (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩) hint, add_sub_cancel]
  have hbwd_eq (u : ℝ → E) (hu_c : ContinuousOn u (Icc a b))
      (hu : ∀ t ∈ Icc a b, HasDerivAt u (semilinearVec A f t (u t)) t) :
      ∀ t ∈ Icc a t₀, u t = u t₀ - ∫ s in t..t₀, semilinearVec A f s (u s) := fun t ht ↦ by
    have hcomp_c : ContinuousOn (fun s ↦ semilinearVec A f s (u s)) (Icc t t₀) :=
      hF_cont.comp_continuousOn ((continuousOn_id).prodMk (hu_c.mono (Icc_subset_Icc ht.1 ht₀.2)))
    have hint : IntervalIntegrable (fun s ↦ semilinearVec A f s (u s)) volume t t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr hcomp_c.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hu s ⟨ht.1.trans (uIcc_of_le ht.2 ▸ hs).1,
        (uIcc_of_le ht.2 ▸ hs).2.trans ht₀.2⟩) hint, sub_sub_cancel]
  have hfc_fwd := isCaratheodoryLipschitzOn_semilinear hA hf hr_loc hr₀ hf_lip ht₀.2
  have hfc_bwd := isCaratheodoryLipschitzOn_semilinear hA hf hr_loc hr₀ hf_lip ht₀.1
  have hR1 := hfc_fwd.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hx₁_c.mono (Icc_subset_Icc_left ht₀.1)) (hfwd_eq x₁ hx₁_c hx₁)
  have hR2 := hfc_fwd.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hx₂_c.mono (Icc_subset_Icc_left ht₀.1)) fun t ht ↦ by
      simpa only [← hinit] using hfwd_eq x₂ hx₂_c hx₂ t ht
  have hL1 := hfc_bwd.eqOn_backwardSol_of_eq_sub_intervalIntegral
    (hx₁_c.mono (Icc_subset_Icc_right ht₀.2)) (hbwd_eq x₁ hx₁_c hx₁)
  have hL2 := hfc_bwd.eqOn_backwardSol_of_eq_sub_intervalIntegral
    (hx₂_c.mono (Icc_subset_Icc_right ht₀.2)) fun t ht ↦ by
      simpa only [← hinit] using hbwd_eq x₂ hx₂_c hx₂ t ht
  intro t ht
  rcases le_total t₀ t with ht' | ht'
  · exact (hR1 ⟨ht', ht.2⟩).trans (hR2 ⟨ht', ht.2⟩).symm
  · exact (hL1 ⟨ht.1, ht'⟩).trans (hL2 ⟨ht.1, ht'⟩).symm

private lemma exists_semilinear_sol_on_Icc [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hf_lip : ∀ t : ℝ, ∀ x y : E, ‖f t x - f t y‖ ≤ r t * ‖x - y‖)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∃ x : ℝ → E, ContinuousOn x (Icc a b) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Icc a b, HasDerivAt x (semilinearVec A f t (x t)) t) := by
  have hF_cont : Continuous (Function.uncurry (semilinearVec A f)) :=
    continuous_semilinearVec hA hf
  have ht₀' : t₀ ∈ Icc (a - 1) (b + 1) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hfc1 := isCaratheodoryLipschitzOn_semilinear hA hf hr_loc hr₀ hf_lip ht₀'.2
  have hfc2 := isCaratheodoryLipschitzOn_semilinear hA hf hr_loc hr₀ hf_lip ht₀'.1
  let yf := hfc1.forwardSol x₀
  let yb := hfc2.backwardSol x₀
  let y : ℝ → E := fun t ↦ if t₀ ≤ t then yf t else yb t
  have hy₀ : y t₀ = x₀ := by simp only [y, le_refl, ite_true, yf, hfc1.forwardSol_initial]
  have hy_fwd : EqOn y yf (Icc t₀ (b + 1)) := fun t ht ↦ by simp only [y, ht.1, ite_true]
  have hy_bwd : EqOn y yb (Icc (a - 1) t₀) := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp only [y, le_refl, ite_true, yf, hfc1.forwardSol_initial, yb,
        hfc2.backwardSol_terminal]
    · simp only [y, not_le_of_gt hlt, ite_false]
  have hy_cont : ContinuousOn y (Icc (a - 1) (b + 1)) := by
    rw [show Icc (a - 1) (b + 1) = Icc (a - 1) t₀ ∪ Icc t₀ (b + 1) from
      (Icc_union_Icc_eq_Icc ht₀'.1 ht₀'.2).symm]
    exact ContinuousOn.union_of_isClosed
      ((hfc2.continuousOn_backwardSol x₀).congr hy_bwd)
      ((hfc1.continuousOn_forwardSol x₀).congr hy_fwd) isClosed_Icc isClosed_Icc
  have hy_int : ∀ t ∈ Icc (a - 1) (b + 1),
      y t = x₀ + ∫ s in t₀..t, semilinearVec A f s (y s) := fun t ht ↦ by
    rcases le_total t₀ t with hle | hle
    · have hht : t ∈ Icc t₀ (b + 1) := ⟨hle, ht.2⟩
      change y t = _
      rw [hy_fwd hht]
      simpa only [yf, hfc1.forwardSol_eq_add_intervalIntegral x₀ t hht] using
        congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
          have hs' : s ∈ Icc t₀ (b + 1) :=
            ⟨(uIcc_of_le hle ▸ hs).1, (uIcc_of_le hle ▸ hs).2.trans ht.2⟩
          rw [hy_fwd hs'])
    · have hht : t ∈ Icc (a - 1) t₀ := ⟨ht.1, hle⟩
      change y t = _
      rw [hy_bwd hht]
      dsimp only [yb]
      rw [hfc2.backwardSol_eq_sub_intervalIntegral x₀ t hht,
        intervalIntegral.integral_symm t t₀, sub_eq_add_neg]
      exact congrArg (fun z : E ↦ x₀ + -z) (intervalIntegral.integral_congr fun s hs ↦ by
        have hs' : s ∈ Icc (a - 1) t₀ :=
          ⟨ht.1.trans (uIcc_of_le hle ▸ hs).1, (uIcc_of_le hle ▸ hs).2⟩
        rw [hy_bwd hs'])
  have hy_comp : ContinuousOn (fun s ↦ semilinearVec A f s (y s)) (Icc (a - 1) (b + 1)) :=
    hF_cont.comp_continuousOn (continuousOn_id.prodMk hy_cont)
  let g' : ℝ → E := fun s ↦ semilinearVec A f
    (projIcc (a - 1) (b + 1) (ht₀'.1.trans ht₀'.2) s)
    (y (projIcc (a - 1) (b + 1) (ht₀'.1.trans ht₀'.2) s))
  have hg'_cont : Continuous g' :=
    hy_comp.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun s ↦
      (projIcc (a - 1) (b + 1) (ht₀'.1.trans ht₀'.2) s).property
  have hy_deriv : ∀ t ∈ Icc (a - 1) (b + 1),
      HasDerivWithinAt y (semilinearVec A f t (y t)) (Icc (a - 1) (b + 1)) t := fun t ht ↦ by
    have hprim : HasDerivAt (fun r ↦ x₀ + ∫ s in t₀..r, g' s) (semilinearVec A f t (y t)) t := by
      simpa only [g', projIcc_of_mem (ht₀'.1.trans ht₀'.2) ht] using
        (hg'_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add x₀
    refine hprim.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
    · rw [hy_int r hr]
      exact congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
        simp only [g', projIcc_of_mem (ht₀'.1.trans ht₀'.2) (uIcc_subset_Icc ht₀' hr hs)])
    · rw [hy_int t ht]
      exact congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
        simp only [g', projIcc_of_mem (ht₀'.1.trans ht₀'.2) (uIcc_subset_Icc ht₀' ht hs)])
  refine ⟨y, hy_cont.mono (Icc_subset_Icc (by linarith) (by linarith)), hy₀, fun t ht ↦ ?_⟩
  have ht_oo : t ∈ Ioo (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hy_deriv t (Ioo_subset_Icc_self ht_oo)).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)

/-- **Global classical semilinear flow** `X(t, t₀, x₀)` on `ℝ`: the value at time `t` of the
unique global classical solution of `x'(t) = A(t) x(t) + f(t, x(t))` with `x(t₀) = x₀`. -/
def nonautSemilinearSol (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (_r : ℝ → ℝ) (t t₀ : ℝ)
    (x₀ : E) : E :=
  @dite _ (∃ x : ℝ → E, ContinuousOn x (Icc (min t₀ t) (max t₀ t)) ∧ x t₀ = x₀ ∧
      (∀ τ ∈ Icc (min t₀ t) (max t₀ t), HasDerivAt x (A τ (x τ) + f τ (x τ)) τ))
    (Classical.propDecidable _)
    (fun h ↦ h.choose t)
    (fun _ ↦ x₀)

/-- Definitional unfolding of `ODE.nonautSemilinearSol`. -/
theorem nonautSemilinearSol_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (r : ℝ → ℝ)
    (t t₀ : ℝ) (x₀ : E) :
    nonautSemilinearSol A f r t t₀ x₀ =
      @dite _ (∃ x : ℝ → E, ContinuousOn x (Icc (min t₀ t) (max t₀ t)) ∧ x t₀ = x₀ ∧
          (∀ τ ∈ Icc (min t₀ t) (max t₀ t), HasDerivAt x (A τ (x τ) + f τ (x τ)) τ))
        (Classical.propDecidable _)
        (fun h ↦ h.choose t)
        (fun _ ↦ x₀) := rfl

/-- Initial condition for `ODE.nonautSemilinearSol`: `X(t₀, t₀, x₀) = x₀`. -/
@[simp, grind =]
theorem nonautSemilinearSol_init (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (r : ℝ → ℝ) (t₀ : ℝ)
    (x₀ : E) :
    nonautSemilinearSol A f r t₀ t₀ x₀ = x₀ := by
  rw [nonautSemilinearSol_def]
  by_cases h : ∃ x : ℝ → E, ContinuousOn x (Icc (min t₀ t₀) (max t₀ t₀)) ∧ x t₀ = x₀ ∧
      (∀ τ ∈ Icc (min t₀ t₀) (max t₀ t₀), HasDerivAt x (A τ (x τ) + f τ (x τ)) τ)
  · rw [dite_eq_left h]
    exact h.choose_spec.2.1
  · rw [dite_eq_right h]

variable [CompleteSpace E]

private lemma nonautSemilinearSol_eqOn_Icc {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s : ℝ, ∀ x y : E, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₀ : E} {x : ℝ → E}
    (hx_init : x t₀ = x₀)
    (hx_deriv : ∀ t ∈ Icc a b, HasDerivAt x (A t (x t) + f t (x t)) t) :
    EqOn x (fun t ↦ nonautSemilinearSol A f r t t₀ x₀) (Icc a b) := by
  intro t ht
  dsimp only
  have hex : ∃ y : ℝ → E, ContinuousOn y (Icc (min t₀ t) (max t₀ t)) ∧ y t₀ = x₀ ∧
      (∀ τ ∈ Icc (min t₀ t) (max t₀ t), HasDerivAt y (A τ (y τ) + f τ (y τ)) τ) :=
    exists_semilinear_sol_on_Icc hA hf hr_loc hr₀ hf_lip
      ⟨min_le_left t₀ t, le_max_left t₀ t⟩ x₀
  rw [nonautSemilinearSol_def, dite_eq_left hex]
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Icc a b :=
    Icc_subset_Icc (le_min ht₀.1 ht.1) (max_le ht₀.2 ht.2)
  exact eq_of_hasDerivAt_semilinear_Icc hA hf hr_loc hr₀ hf_lip
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩
    (fun s hs ↦ hx_deriv s (hsub hs)) hex.choose_spec.2.2 (hx_init.trans hex.choose_spec.2.1.symm)
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩

/-- **Global whole-line uniqueness** for `ODE.nonautSemilinearSol`: any global classical solution
`x` of `x'(t) = A(t) x(t) + f(t, x(t))` with `x(t₀) = x₀` equals `t ↦ X(t, t₀, x₀)` on `ℝ`. -/
theorem eq_nonautSemilinearSol_of_hasDerivAt {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s : ℝ, ∀ x y : E, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    {t₀ : ℝ} {x₀ : E} {x : ℝ → E} (hx_init : x t₀ = x₀)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (A t (x t) + f t (x t)) t) (t : ℝ) :
    x t = nonautSemilinearSol A f r t t₀ x₀ :=
  nonautSemilinearSol_eqOn_Icc hA hf hr_loc hr₀ hf_lip
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ hx_init (fun s _ ↦ hx_deriv s)
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩

/-- **Global classical differentiability**: `t ↦ nonautSemilinearSol A f r t t₀ x₀` solves
`x'(t) = A(t) x(t) + f(t, x(t))` everywhere on `ℝ`. -/
theorem hasDerivAt_nonautSemilinearSol {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s : ℝ, ∀ x y : E, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ nonautSemilinearSol A f r s t₀ x₀)
      (A t (nonautSemilinearSol A f r t t₀ x₀) +
        f t (nonautSemilinearSol A f r t t₀ x₀)) t := by
  let a : ℝ := min t₀ t - 1
  let b : ℝ := max t₀ t + 1
  have ht₀ : t₀ ∈ Icc a b := ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  obtain ⟨y, _, hy0, hy_deriv⟩ := exists_semilinear_sol_on_Icc hA hf hr_loc hr₀ hf_lip ht₀ x₀
  have hy_eq : EqOn y (fun s ↦ nonautSemilinearSol A f r s t₀ x₀) (Icc a b) :=
    nonautSemilinearSol_eqOn_Icc hA hf hr_loc hr₀ hf_lip ht₀ hy0 hy_deriv
  have hd_y : HasDerivAt y (A t (y t) + f t (y t)) t := hy_deriv t (Ioo_subset_Icc_self ht)
  refine (hd_y.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hy_eq hs).symm
  · rw [hy_eq (Ioo_subset_Icc_self ht)]

/-- **Continuity in time** of `t ↦ nonautSemilinearSol A f r t t₀ x₀` on `ℝ`. -/
theorem continuous_nonautSemilinearSol {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s : ℝ, ∀ x y : E, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    (t₀ : ℝ) (x₀ : E) :
    Continuous (fun t ↦ nonautSemilinearSol A f r t t₀ x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_nonautSemilinearSol hA hf hr_loc hr₀ hf_lip t₀ x₀ t).continuousAt

/-- **Flow cocycle identity** for `ODE.nonautSemilinearSol`:
`X(t, s, X(s, t₀, x₀)) = X(t, t₀, x₀)`. -/
theorem nonautSemilinearSol_comp {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s : ℝ, ∀ x y : E, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    (t s t₀ : ℝ) (x₀ : E) :
    nonautSemilinearSol A f r t s (nonautSemilinearSol A f r s t₀ x₀) =
      nonautSemilinearSol A f r t t₀ x₀ := by
  let x : ℝ → E := fun τ ↦ nonautSemilinearSol A f r τ t₀ x₀
  exact (eq_nonautSemilinearSol_of_hasDerivAt hA hf hr_loc hr₀ hf_lip (t₀ := s) (x₀ := x s)
    rfl (fun τ ↦ hasDerivAt_nonautSemilinearSol hA hf hr_loc hr₀ hf_lip t₀ x₀ τ) t).symm

/-- **Global Grönwall stability bound** for `ODE.nonautSemilinearSol`:
`‖X(t, t₀, x₀) - X(t, t₀, y₀)‖ ≤ ‖x₀ - y₀‖ * exp |∫ s in t₀..t, (‖A s‖ + r s)|`. -/
theorem norm_nonautSemilinearSol_sub_le {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {r : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hf_lip : ∀ s : ℝ, ∀ x y : E, ‖f s x - f s y‖ ≤ r s * ‖x - y‖)
    (t t₀ : ℝ) (x₀ y₀ : E) :
    ‖nonautSemilinearSol A f r t t₀ x₀ - nonautSemilinearSol A f r t t₀ y₀‖ ≤
      ‖x₀ - y₀‖ * Real.exp |∫ s in t₀..t, (‖A s‖ + r s)| := by
  let x : ℝ → E := fun τ ↦ nonautSemilinearSol A f r τ t₀ x₀
  let y : ℝ → E := fun τ ↦ nonautSemilinearSol A f r τ t₀ y₀
  have hF_cont := continuous_semilinearVec hA hf
  have hint_eq (z : ℝ → E) (z₀ : E) (hz_init : z t₀ = z₀)
      (hz_deriv : ∀ τ : ℝ, HasDerivAt z (semilinearVec A f τ (z τ)) τ)
      {a b : ℝ} (ht₀ : t₀ ∈ Icc a b) :
      (∀ τ ∈ Icc t₀ b, z τ = z₀ + ∫ s in t₀..τ, semilinearVec A f s (z s)) ∧
      (∀ τ ∈ Icc a t₀, z τ = z₀ - ∫ s in τ..t₀, semilinearVec A f s (z s)) := by
    have hz_c : Continuous z := continuous_iff_continuousAt.mpr fun τ ↦ (hz_deriv τ).continuousAt
    have hcomp_c : Continuous fun s ↦ semilinearVec A f s (z s) :=
      hF_cont.comp (continuous_id.prodMk hz_c)
    refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · rw [← hz_init, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hz_deriv s) (hcomp_c.intervalIntegrable t₀ τ), add_sub_cancel]
    · rw [← hz_init, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hz_deriv s) (hcomp_c.intervalIntegrable τ t₀), sub_sub_cancel]
  have hx_deriv : ∀ τ : ℝ, HasDerivAt x (semilinearVec A f τ (x τ)) τ :=
    hasDerivAt_nonautSemilinearSol hA hf hr_loc hr₀ hf_lip t₀ x₀
  have hy_deriv : ∀ τ : ℝ, HasDerivAt y (semilinearVec A f τ (y τ)) τ :=
    hasDerivAt_nonautSemilinearSol hA hf hr_loc hr₀ hf_lip t₀ y₀
  have hx_c : Continuous x :=
    continuous_nonautSemilinearSol hA hf hr_loc hr₀ hf_lip t₀ x₀
  have hy_c : Continuous y :=
    continuous_nonautSemilinearSol hA hf hr_loc hr₀ hf_lip t₀ y₀
  have hx_eq := hint_eq x x₀ (nonautSemilinearSol_init A f r t₀ x₀) hx_deriv
    (a := min t₀ t) (b := max t₀ t) ⟨min_le_left _ _, le_max_left _ _⟩
  have hy_eq := hint_eq y y₀ (nonautSemilinearSol_init A f r t₀ y₀) hy_deriv
    (a := min t₀ t) (b := max t₀ t) ⟨min_le_left _ _, le_max_left _ _⟩
  rcases le_total t₀ t with hle | hle
  · have hfc := isCaratheodoryLipschitzOn_semilinear hA hf hr_loc hr₀ hf_lip hle
    have hpert := norm_sub_le_of_eq_add_intervalIntegral hfc hx_c.continuousOn hy_c.continuousOn
      (hfc.integrableOn_comp hy_c.continuousOn)
      (fun τ hτ ↦ by
        simpa only [x, nonautSemilinearSol_init] using
          hx_eq.1 τ ⟨hτ.1, hτ.2.trans (le_max_right _ _)⟩)
      (fun τ hτ ↦ by
        simpa only [y, nonautSemilinearSol_init] using
          hy_eq.1 τ ⟨hτ.1, hτ.2.trans (le_max_right _ _)⟩)
      t ⟨hle, le_rfl⟩
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero] at hpert
    have hnn : 0 ≤ ∫ s in t₀..t, (‖A s‖ + r s) :=
      intervalIntegral.integral_nonneg hle fun s _ ↦ add_nonneg (norm_nonneg _) (hr₀ s)
    rw [abs_of_nonneg hnn]
    simpa only [x, y, nonautSemilinearSol_init] using hpert
  · have hfc := isCaratheodoryLipschitzOn_semilinear hA hf hr_loc hr₀ hf_lip hle
    have hpert := norm_sub_le_of_eq_sub_intervalIntegral hfc hx_c.continuousOn hy_c.continuousOn
      (hfc.integrableOn_comp hy_c.continuousOn)
      (fun τ hτ ↦ by
        simpa only [x, nonautSemilinearSol_init] using
          hx_eq.2 τ ⟨(min_le_right _ _).trans hτ.1, hτ.2⟩)
      (fun τ hτ ↦ by
        simpa only [y, nonautSemilinearSol_init] using
          hy_eq.2 τ ⟨(min_le_right _ _).trans hτ.1, hτ.2⟩)
      t ⟨le_rfl, hle⟩
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero] at hpert
    have hnn : 0 ≤ ∫ s in t..t₀, (‖A s‖ + r s) :=
      intervalIntegral.integral_nonneg hle fun s _ ↦ add_nonneg (norm_nonneg _) (hr₀ s)
    rw [intervalIntegral.integral_symm t t₀, abs_neg, abs_of_nonneg hnn]
    simpa only [x, y, nonautSemilinearSol_init] using hpert

end GlobalSemilinear

/-! ### 2. Inner-Product `1`-Lipschitz Radial Retraction and Closed-Ball Extensions -/

section RadialExtensions

section InnerProductRetraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_sub_radialRetraction_nonpos {R : ℝ} (hR : 0 ≤ R) {x z : E} (hz : ‖z‖ ≤ R) :
    inner ℝ (x - TauCeti.radialRetraction R x) (z - TauCeti.radialRetraction R x) ≤ 0 := by
  by_cases hxR : ‖x‖ ≤ R
  · rw [TauCeti.radialRetraction_of_norm_le hxR, sub_self, inner_zero_left]
  · have hlt : R < ‖x‖ := lt_of_not_ge hxR
    have hpos : 0 < ‖x‖ := hR.trans_lt hlt
    let α : ℝ := R / ‖x‖
    have hα_le : α ≤ 1 := (div_le_one hpos).mpr hlt.le
    have hxp : x - TauCeti.radialRetraction R x = (1 - α) • x := by
      rw [TauCeti.radialRetraction_of_le_norm hlt.le, sub_smul, one_smul]
    have hzp : z - TauCeti.radialRetraction R x = z - α • x := by
      rw [TauCeti.radialRetraction_of_le_norm hlt.le]
    rw [hxp, hzp, inner_smul_left, RCLike.conj_to_real]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα_le) ?_
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hαx : α * ‖x‖ ^ 2 = R * ‖x‖ := by dsimp only [α]; field_simp [hpos.ne']
    have hcs : inner ℝ x z ≤ ‖x‖ * R :=
      (real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg x))
    linarith

/-- On a real inner-product space, `TauCeti.radialRetraction R` (`0 ≤ R`) is `1`-Lipschitz
(nonexpansive). This strengthens `TauCeti.lipschitzWith_radialRetraction` (`2`-Lipschitz on
arbitrary normed spaces) to give the sharp factor `1`. -/
theorem lipschitzWith_one_radialRetraction_inner {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (TauCeti.radialRetraction (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set px := TauCeti.radialRetraction R x
  set py := TauCeti.radialRetraction R y
  have hpx_norm : ‖px‖ ≤ R := (TauCeti.norm_radialRetraction hR x).trans_le (min_le_right _ _)
  have hpy_norm : ‖py‖ ≤ R := (TauCeti.norm_radialRetraction hR y).trans_le (min_le_right _ _)
  have h1 : inner ℝ (x - px) (py - px) ≤ 0 := inner_sub_radialRetraction_nonpos hR hpy_norm
  have h2 : inner ℝ (y - py) (px - py) ≤ 0 := inner_sub_radialRetraction_nonpos hR hpx_norm
  have hsum : inner ℝ (px - py) (px - py) ≤ inner ℝ (x - y) (px - py) := by
    have heq : inner ℝ (x - px) (py - px) + inner ℝ (y - py) (px - py) =
        inner ℝ (px - py) (px - py) - inner ℝ (x - y) (px - py) := by
      rw [show py - px = -(px - py) by abel, inner_neg_right, ← inner_neg_left,
        ← inner_add_left]
      have hvec : -(x - px) + (y - py) = (px - py) - (x - y) := by abel
      rw [hvec, inner_sub_left]
    linarith
  rw [real_inner_self_eq_norm_sq] at hsum
  have hbound : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
    hsum.trans (real_inner_le_norm (x - y) (px - py))
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end InnerProductRetraction

section RadialBallExtend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial closed-ball cutoff extension of a time-dependent vector field `F : ℝ → E → E`:
`radialBallExtend ε F t x = F t (TauCeti.radialRetraction ε x)`, agreeing with `F t x` on
`‖x‖ ≤ ε` and radially projecting exterior points to `ε x / ‖x‖`. -/
def radialBallExtend (ε : ℝ) (F : ℝ → E → E) (t : ℝ) (x : E) : E :=
  F t (TauCeti.radialRetraction ε x)

/-- Definitional unfolding of `ODE.radialBallExtend`. -/
theorem radialBallExtend_def (ε : ℝ) (F : ℝ → E → E) (t : ℝ) (x : E) :
    radialBallExtend ε F t x = F t (TauCeti.radialRetraction ε x) := rfl

@[simp, grind =]
theorem radialBallExtend_of_norm_le {ε : ℝ} (F : ℝ → E → E) {t : ℝ} {x : E} (hx : ‖x‖ ≤ ε) :
    radialBallExtend ε F t x = F t x := by
  rw [radialBallExtend_def, TauCeti.radialRetraction_of_norm_le hx]

/-- Joint continuity on `ℝ × E` of `ODE.radialBallExtend ε F` (`0 ≤ ε`) whenever `F` is jointly
continuous on `ℝ × closedBall 0 ε` (in particular, whenever `F` is globally continuous). -/
theorem continuous_radialBallExtend {ε : ℝ} (hε : 0 ≤ ε) {F : ℝ → E → E}
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Metric.closedBall 0 ε)) :
    Continuous (Function.uncurry (radialBallExtend ε F)) :=
  hF.comp_continuous
    (continuous_fst.prodMk
      ((TauCeti.lipschitzWith_radialRetraction hε).continuous.comp continuous_snd))
    fun p ↦ ⟨mem_univ p.1, TauCeti.radialRetraction_mem_closedBall hε p.2⟩

/-- Global `2 r(t)`-Lipschitz bound in any real normed space for `ODE.radialBallExtend ε F`
when `F(t, ·)` is `r(t)`-Lipschitz on `closedBall 0 ε` (`0 ≤ ε`). -/
theorem norm_radialBallExtend_sub_le {ε : ℝ} (hε : 0 ≤ ε) {F : ℝ → E → E} {r : ℝ → ℝ}
    (hr : ∀ t : ℝ, 0 ≤ r t)
    (hF_lip : ∀ t : ℝ, ∀ x y : E, ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖F t x - F t y‖ ≤ r t * ‖x - y‖)
    (t : ℝ) (x y : E) :
    ‖radialBallExtend ε F t x - radialBallExtend ε F t y‖ ≤ 2 * r t * ‖x - y‖ := by
  have hx : ‖TauCeti.radialRetraction ε x‖ ≤ ε :=
    (TauCeti.norm_radialRetraction hε x).trans_le (min_le_right _ _)
  have hy : ‖TauCeti.radialRetraction ε y‖ ≤ ε :=
    (TauCeti.norm_radialRetraction hε y).trans_le (min_le_right _ _)
  have hret := (TauCeti.lipschitzWith_radialRetraction hε).dist_le_mul x y
  simp only [NNReal.coe_ofNat, dist_eq_norm] at hret
  calc ‖radialBallExtend ε F t x - radialBallExtend ε F t y‖
      = ‖F t (TauCeti.radialRetraction ε x) - F t (TauCeti.radialRetraction ε y)‖ := rfl
    _ ≤ r t * ‖TauCeti.radialRetraction ε x - TauCeti.radialRetraction ε y‖ :=
        hF_lip t _ _ hx hy
    _ ≤ r t * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hret (hr t)
    _ = 2 * r t * ‖x - y‖ := by ring

/-- Global norm bound `‖radialBallExtend ε F t x‖ ≤ r t * ε` whenever `F(t, 0) = 0` and
`F(t, ·)` is `r(t)`-Lipschitz on `closedBall 0 ε` (`0 ≤ ε`). -/
theorem norm_radialBallExtend_le_of_zero {ε : ℝ} (hε : 0 ≤ ε) {F : ℝ → E → E} {r : ℝ → ℝ}
    (hr : ∀ t : ℝ, 0 ≤ r t)
    (hF_zero : ∀ t : ℝ, F t 0 = 0)
    (hF_lip : ∀ t : ℝ, ∀ x y : E, ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖F t x - F t y‖ ≤ r t * ‖x - y‖)
    (t : ℝ) (x : E) :
    ‖radialBallExtend ε F t x‖ ≤ r t * ε := by
  have hx : ‖TauCeti.radialRetraction ε x‖ ≤ ε :=
    (TauCeti.norm_radialRetraction hε x).trans_le (min_le_right _ _)
  calc ‖radialBallExtend ε F t x‖
      = ‖F t (TauCeti.radialRetraction ε x) - F t 0‖ := by
        rw [radialBallExtend_def, hF_zero t, sub_zero]
    _ ≤ r t * ‖TauCeti.radialRetraction ε x - 0‖ := hF_lip t _ 0 hx (by simp [hε])
    _ = r t * ‖TauCeti.radialRetraction ε x‖ := by rw [sub_zero]
    _ ≤ r t * ε := mul_le_mul_of_nonneg_left hx (hr t)

end RadialBallExtend

section RadialBallExtendInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global sharp `r(t)`-Lipschitz bound on a real inner-product space for `ODE.radialBallExtend ε F`
when `F(t, ·)` is `r(t)`-Lipschitz on `closedBall 0 ε` (`0 ≤ ε`). -/
theorem norm_radialBallExtend_sub_le_of_inner {ε : ℝ} (hε : 0 ≤ ε) {F : ℝ → E → E} {r : ℝ → ℝ}
    (hr : ∀ t : ℝ, 0 ≤ r t)
    (hF_lip : ∀ t : ℝ, ∀ x y : E, ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖F t x - F t y‖ ≤ r t * ‖x - y‖)
    (t : ℝ) (x y : E) :
    ‖radialBallExtend ε F t x - radialBallExtend ε F t y‖ ≤ r t * ‖x - y‖ := by
  have hx : ‖TauCeti.radialRetraction ε x‖ ≤ ε :=
    (TauCeti.norm_radialRetraction hε x).trans_le (min_le_right _ _)
  have hy : ‖TauCeti.radialRetraction ε y‖ ≤ ε :=
    (TauCeti.norm_radialRetraction hε y).trans_le (min_le_right _ _)
  have hret := (lipschitzWith_one_radialRetraction_inner (E := E) hε).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hret
  calc ‖radialBallExtend ε F t x - radialBallExtend ε F t y‖
      = ‖F t (TauCeti.radialRetraction ε x) - F t (TauCeti.radialRetraction ε y)‖ := rfl
    _ ≤ r t * ‖TauCeti.radialRetraction ε x - TauCeti.radialRetraction ε y‖ :=
        hF_lip t _ _ hx hy
    _ ≤ r t * ‖x - y‖ := mul_le_mul_of_nonneg_left hret (hr t)

end RadialBallExtendInner

end RadialExtensions

end ODE
