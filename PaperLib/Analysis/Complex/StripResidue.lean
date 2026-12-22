/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Horizontal strip contour shifting via the rectangular residue theorem

This module shifts improper real-axis contour integrals along horizontal strips
`{z : 0 ≤ z.im ≤ η}` using `TauCeti.Contour.classicalResidueTheorem_nullHomologous` on expanding
rectangles `[-R, R] × [0, η]`, together with a simple-pole residue formula `g(z₀) / h'(z₀)`.

## Main declarations

* `Complex.meromorphicAt_div_of_analyticAt`: quotient of functions analytic at `z₀` is meromorphic.
* `Complex.residue_div_simple_zero`: simple-pole residue `g(z₀) / deriv h z₀` when `h z₀ = 0` and
  `deriv h z₀ ≠ 0`.
* `Complex.strip_contour_shift_residue`: contour-shift formula
  `∫ x, f x - ∫ x, f (x + η * I) = 2πi * ∑ s ∈ S, residue f s`
  under vertical-edge decay as `R → ∞`.

## References

* Parameshwar R. Pasnoori, Patrick Azaria, *Interplay between Symmetry Breaking and Interactions
  in a Symmetry Protected Topological Phase*, arXiv:2506.19771 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.Contour
open scoped Interval

namespace Complex

/-- A quotient of two functions analytic at `z₀` is meromorphic at `z₀`. -/
theorem meromorphicAt_div_of_analyticAt {g h : ℂ → ℂ} {z₀ : ℂ}
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    MeromorphicAt (fun z ↦ g z / h z) z₀ :=
  hg.meromorphicAt.div hh.meromorphicAt

/-- At a simple zero `z₀` of an analytic denominator `h` (`h z₀ = 0`, `deriv h z₀ ≠ 0`), the
residue of `g / h` equals `g z₀ / deriv h z₀`. -/
theorem residue_div_simple_zero {g h : ℂ → ℂ} {z₀ : ℂ}
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ = 0) (hh' : deriv h z₀ ≠ 0) :
    residue (fun z ↦ g z / h z) z₀ = g z₀ / deriv h z₀ :=
  TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh hh0 hh'

/-- Vertical-side integral decay from a uniform bound `∀ y ∈ Icc 0 η, ‖f (x + y * I)‖ ≤ M x`
with `M x → 0`. -/
theorem tendsto_vertical_integral_of_norm_le {f : ℂ → ℂ} {η : ℝ} (hη : 0 ≤ η)
    {M : ℝ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ᶠ (R : ℝ) in atTop, ∀ y ∈ Icc (0 : ℝ) η, ‖f ((R : ℂ) + y * I)‖ ≤ M R) :
    Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..η, f ((R : ℂ) + y * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using hM.mul_const η)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hbound] with R hB
  have hle : ‖∫ y in (0 : ℝ)..η, f ((R : ℂ) + y * I)‖ ≤ M R * |η - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [uIoc_of_le hη] at hy
    exact hB y ⟨hy.1.le, hy.2⟩
  simpa [abs_of_nonneg hη, mul_comm] using hle

/-- **Horizontal strip contour shift via Cauchy's residue theorem.** If `f : ℂ → ℂ` is holomorphic
on an open neighborhood `U` of the closed strip `{z : 0 ≤ z.im ≤ η}` away from a finite set `S`
of meromorphic points in the open strip `{0 < z.im < η}`, is integrable along both boundary lines
`Im z = 0` and `Im z = η`, and its vertical integrals on `Re z = ±R` tend to `0` as `R → +∞`, then
the difference of real-line integrals equals `2πi` times the sum of residues over `S`. -/
theorem strip_contour_shift_residue {f : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    {U : Set ℂ} (hU : IsOpen U) (hstrip : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ η → z ∈ U)
    {S : Finset ℂ} (hS : ∀ s ∈ S, 0 < s.im ∧ s.im < η)
    (hf_diff : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (_hf_mero : ∀ s ∈ S, MeromorphicAt f s)
    (hf_bot : Integrable (fun x : ℝ ↦ f x))
    (hf_top : Integrable (fun x : ℝ ↦ f (x + η * I)))
    (hf_right : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..η, f ((R : ℂ) + y * I)) atTop (𝓝 0))
    (hf_left : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..η, f ((-R : ℝ) + y * I)) atTop (𝓝 0)) :
    (∫ x : ℝ, f x) - (∫ x : ℝ, f (x + η * I)) =
      2 * (Real.pi : ℂ) * I * ∑ s ∈ S, residue f s := by
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ s ∈ S, |s.re| < R₀ := by
    by_cases hne : S.Nonempty
    · refine ⟨(S.sup' hne fun s ↦ |s.re|) + 1, ?_, fun s hs ↦ ?_⟩
      · have := Finset.le_sup' (fun s : ℂ ↦ |s.re|) hne.choose_spec
        linarith [abs_nonneg hne.choose.re]
      · exact lt_add_of_le_of_pos (Finset.le_sup' (fun s : ℂ ↦ |s.re|) hs) one_pos
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨1, one_pos, fun _ hs ↦ by simp at hs⟩
  have hRect_eq : ∀ R : ℝ, R₀ ≤ R →
      (∫ x in (-R)..R, f x) - (∫ x in (-R)..R, f (x + η * I)) +
        I * (∫ y in (0 : ℝ)..η, f ((R : ℂ) + y * I)) -
        I * (∫ y in (0 : ℝ)..η, f ((-R : ℝ) + y * I)) =
        2 * (Real.pi : ℂ) * I * ∑ s ∈ S, residue f s := by
    intro R hR
    let z : ℂ := ((-R : ℝ) : ℂ)
    let w : ℂ := (R : ℂ) + η * I
    have hz_re : z.re = -R := by simp [z]
    have hz_im : z.im = 0 := by simp [z]
    have hw_re : w.re = R := by simp [w]
    have hw_im : w.im = η := by simp [w]
    have hRect_sub : Rectangle z w ⊆ U := by
      intro p hp
      rw [Rectangle, mem_reProdIm, hz_im, hw_im, uIcc_of_le hη.le] at hp
      exact hstrip p hp.2.1 hp.2.2
    have hFront_off : ∀ p ∈ frontier (Rectangle z w), p ∉ (S : Set ℂ) := by
      intro p hp hs
      have hmem : p ∈ S := Finset.mem_coe.mp hs
      have hs_im := hS p hmem
      have hs_re : |p.re| < R := lt_of_lt_of_le (hR₀.2 p hmem) hR
      rw [frontier_rectangle, hz_re, hz_im, hw_re, hw_im] at hp
      rcases hp with hp | hp
      · rcases hp.2 with h0 | hη' <;> (try rw [mem_singleton_iff] at *) <;>
          linarith [hs_im.1, hs_im.2]
      · rcases hp.1 with hneg | hpos <;> (try rw [mem_singleton_iff] at *)
        · linarith [(abs_lt.mp hs_re).1]
        · linarith [(abs_lt.mp hs_re).2]
    have hCont_front : ContinuousOn f (frontier (Rectangle z w)) :=
      (hf_diff.continuousOn).mono fun p hp ↦
        ⟨hRect_sub ((isClosed_rectangle z w).frontier_subset hp), hFront_off p hp⟩
    have hres := classicalResidueTheorem_nullHomologous hU hf_diff
      (isPiecewiseC1On_rectBoundary z w).absolutelyContinuousOnInterval
      (fun t _ ↦ hRect_sub (rectBoundary_mem_rectangle t))
      ((rectBoundary_zero z w).trans (rectBoundary_four z w).symm)
      (fun t _ ↦ hFront_off _ (rectBoundary_mem_frontier t))
      (isNullHomologous_rectBoundary hRect_sub)
    have hint := integral_rectBoundary (z := z) (w := w) hCont_front
    rw [hz_re, hz_im, hw_re, hw_im] at hint
    have hsum : (∑ s ∈ S, windingNumber (rectBoundary z w) 0 4 s • residue f s) =
        ∑ s ∈ S, residue f s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hwin : windingNumber (rectBoundary z w) 0 4 s = 1 := by
        refine windingNumber_rectBoundary_eq_one ?_
        rw [hz_re, hz_im, hw_re, hw_im]
        exact ⟨abs_lt.mp (lt_of_lt_of_le (hR₀.2 s hs) hR), hS s hs⟩
      simp [hwin]
    rw [hsum] at hres
    simpa [smul_eq_mul] using hint.symm.trans hres
  have hLim_bot : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f x) atTop (𝓝 (∫ x : ℝ, f x)) :=
    intervalIntegral_tendsto_integral hf_bot tendsto_neg_atTop_atBot tendsto_id
  have hLim_top : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f (x + η * I))
      atTop (𝓝 (∫ x : ℝ, f (x + η * I))) :=
    intervalIntegral_tendsto_integral hf_top tendsto_neg_atTop_atBot tendsto_id
  have hLim_all : Tendsto (fun R : ℝ ↦
      (∫ x in (-R)..R, f x) - (∫ x in (-R)..R, f (x + η * I)) +
        I * (∫ y in (0 : ℝ)..η, f ((R : ℂ) + y * I)) -
        I * (∫ y in (0 : ℝ)..η, f ((-R : ℝ) + y * I)))
      atTop (𝓝 ((∫ x : ℝ, f x) - (∫ x : ℝ, f (x + η * I)))) := by
    have h1 := (hLim_bot.sub hLim_top).add ((tendsto_const_nhds (x := I)).mul hf_right)
    have h2 := h1.sub ((tendsto_const_nhds (x := I)).mul hf_left)
    simpa using h2
  have hConst : Tendsto (fun R : ℝ ↦
      (∫ x in (-R)..R, f x) - (∫ x in (-R)..R, f (x + η * I)) +
        I * (∫ y in (0 : ℝ)..η, f ((R : ℂ) + y * I)) -
        I * (∫ y in (0 : ℝ)..η, f ((-R : ℝ) + y * I)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I * ∑ s ∈ S, residue f s)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R₀, fun R hR ↦ (hRect_eq R hR).symm⟩)
  exact tendsto_nhds_unique hLim_all hConst

end Complex

end
