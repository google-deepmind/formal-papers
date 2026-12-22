module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Rectangular Contour Residue Calculus, Horizontal-Strip Shifts, and Periodic Strip Integrals

Counterclockwise rectangular contour residue formulas on `Complex.Rectangle z w`, horizontal-strip
contour-shifting theorems as vertical segments at `±R` vanish, imaginary-periodic strip integral
evaluations via multiplication by `z`, affine and parity rules for `TauCeti.Contour.residue`, and
explicit residue formulas at squared simple zeros of the denominator, under standard Lean axioms.

## Main declarations

- `Complex.contourIntegral_rectBoundary_eq_two_pi_I_sum_residue`,
  `Complex.edgeIntegral_rectBoundary_eq_two_pi_I_sum_residue`,
  `Complex.edgeIntegral_rectBoundary_eq_two_pi_I_sum_residue_of_mem_interior`.
- `Complex.tendsto_verticalSegment_atTop_zero_of_bound`,
  `Complex.tendsto_verticalSegment_atBot_zero_of_bound`,
  `Complex.tendsto_verticalSegment_neg_atTop_zero_of_bound`,
  `Complex.integral_horizontal_shift_eq_two_pi_I_sum_residue`,
  `Complex.integral_horizontal_shift_eq_integral_of_differentiableOn`.
- `Complex.integrable_horizontalLine_of_strip_exp_decay`,
  `Complex.two_pi_I_mul_sum_residue_mul_id_periodic_strip`,
  `Complex.integral_periodic_strip_eq_neg_div_mul_sum_residue`.
- `Complex.residue_comp_mul_add`, `Complex.residue_comp_neg`,
  `Complex.residue_even_add_neg_eq_zero`, `Complex.residue_even_zero_eq_zero`,
  `Complex.residue_mul_id_even_neg`, `Complex.residue_div_sq_of_simple_zero`,
  `Complex.residue_inv_sq_of_simple_zero`, `Complex.residue_id_div_sinh_sq_zero`,
  `Complex.residue_one_div_sinh_sq_zero`, `Complex.residue_id_div_cosh_sq_pi_div_two_I`,
  `Complex.integral_one_div_cosh_sq_eq_two`.

## References

* Francisco Correa, Andreas Fring, Takanobu Taira, *Moduli spaces for PT-regularized solitons*,
  arXiv:2208.03199 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Complex

/-! ### Rectangular Contour and Four-Edge Residue Theorems -/

section RectangularResidue

private lemma windingNumber_rectBoundary_eq_ite {z w s : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hfr : s ∉ frontier (Rectangle z w)) [Decidable (s ∈ Rectangle z w)] :
    TauCeti.Contour.windingNumber (rectBoundary z w) 0 4 s =
      if s ∈ Rectangle z w then 1 else 0 := by
  split_ifs with hs
  · exact TauCeti.Contour.windingNumber_rectBoundary_eq_one
      (mem_Ioo_reProdIm_of_mem_rectangle hre him hs hfr)
  · exact TauCeti.Contour.windingNumber_rectBoundary_eq_zero hs

private lemma frontier_rectangle_subset_diff {S : Finset ℂ} {U : Set ℂ} {z w : ℂ}
    (hRU : Rectangle z w ⊆ U) (hS : ∀ s ∈ S, s ∉ frontier (Rectangle z w)) :
    frontier (Rectangle z w) ⊆ U \ (S : Set ℂ) := fun p hp ↦
  ⟨hRU ((isClosed_rectangle z w).frontier_subset hp), fun hpS ↦ hS p (Finset.mem_coe.mp hpS) hp⟩

/-- **Rectangular contour residue theorem.** On `Rectangle z w ⊆ U` (`z.re ≤ w.re`, `z.im ≤ w.im`),
for `f` holomorphic on `U \ S` and meromorphic on `S ∩ U` with `S` off `frontier (Rectangle z w)`,
the integral along `rectBoundary z w` equals `2πi` times the sum of residues in `Rectangle z w`. -/
theorem contourIntegral_rectBoundary_eq_two_pi_I_sum_residue
    {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hU : IsOpen U) (hRU : Rectangle z w ⊆ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hS : ∀ s ∈ S, s ∉ frontier (Rectangle z w)) :
    ∫ t in (0 : ℝ)..4, deriv (rectBoundary z w) t • f (rectBoundary z w t) =
      2 * Real.pi * I * ∑ s ∈ @Finset.filter ℂ (· ∈ Rectangle z w) (Classical.decPred _) S,
        TauCeti.Contour.residue f s := by
  classical
  let _ := hmero
  rw [TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hf
    (isPiecewiseC1On_rectBoundary z w).absolutelyContinuousOnInterval
    (fun t _ ↦ hRU (rectBoundary_mem_rectangle t)) (by simp)
    (fun _ _ hs ↦ hS _ (Finset.mem_coe.mp hs) (rectBoundary_mem_frontier _))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU), smul_eq_mul, Finset.sum_filter]
  refine congrArg _ (Finset.sum_congr rfl fun s hs ↦ ?_)
  rw [windingNumber_rectBoundary_eq_ite hre him (hS s hs)]; split_ifs <;> simp

/-- **Four-edge rectangular residue theorem.** Under the hypotheses of
`contourIntegral_rectBoundary_eq_two_pi_I_sum_residue`, the signed sum of the four edge integrals
around `Rectangle z w` equals `2πi` times the sum of residues of `f` in `S ∩ Rectangle z w`. -/
theorem edgeIntegral_rectBoundary_eq_two_pi_I_sum_residue
    {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hU : IsOpen U) (hRU : Rectangle z w ⊆ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hS : ∀ s ∈ S, s ∉ frontier (Rectangle z w)) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
        I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
        I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) =
      2 * Real.pi * I * ∑ s ∈ @Finset.filter ℂ (· ∈ Rectangle z w) (Classical.decPred _) S,
        TauCeti.Contour.residue f s := by
  have hedge := integral_rectBoundary (hf.mono (frontier_rectangle_subset_diff hRU hS)).continuousOn
  simp only [smul_eq_mul] at hedge; rw [← hedge]
  exact contourIntegral_rectBoundary_eq_two_pi_I_sum_residue hre him hU hRU hf hmero hS

/-- **Four-edge rectangular residue theorem for strictly interior singularities.** When every
`s ∈ S` lies in `Ioo z.re w.re ×ℂ Ioo z.im w.im`, the four-edge integral equals `2πi` times the
unfiltered sum of residues over `S`. -/
theorem edgeIntegral_rectBoundary_eq_two_pi_I_sum_residue_of_mem_interior
    {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hU : IsOpen U) (hRU : Rectangle z w ⊆ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hS : ∀ s ∈ S, s ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
        I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
        I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) =
      2 * Real.pi * I * ∑ s ∈ S, TauCeti.Contour.residue f s := by
  classical
  have hint : ∀ s ∈ S, s ∈ interior (Rectangle z w) := fun s hs ↦ by
    rw [interior_rectangle hre him]; exact hS s hs
  rw [edgeIntegral_rectBoundary_eq_two_pi_I_sum_residue hre him hU hRU hf
    (fun s hs _ ↦ hmero s hs) (fun s hs ↦ disjoint_left.mp disjoint_interior_frontier (hint s hs)),
    Finset.filter_true_of_mem fun s hs ↦ interior_subset (hint s hs)]

end RectangularResidue

/-! ### Vertical-Segment Vanishing and Horizontal-Strip Contour Shifting -/

section HorizontalShift

private lemma tendsto_verticalSegment_zero_of_bound_filter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {x : ℝ → ℂ} {B : ℝ → ℝ} {l : Filter ℝ} {y₁ y₂ : ℝ}
    (hbound : ∀ᶠ R : ℝ in l, ∀ y ∈ Set.uIcc y₁ y₂, ‖f (x R + (y : ℂ) * I)‖ ≤ B R)
    (hB : Filter.Tendsto B l (nhds 0)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ y in y₁..y₂, f (x R + (y : ℂ) * I)) l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hbound.mono fun R hR ↦ intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      hR y (uIoc_subset_uIcc hy)) ?_
  simpa using hB.mul_const |y₂ - y₁|

/-- **Right vertical segment vanishing from uniform decay.** If `‖f (R + y * I)‖ ≤ B R` on
`uIcc y₁ y₂` eventually as `R → ∞` and `B R → 0`, then `∫ y in y₁..y₂, f (R + y * I) → 0`. -/
theorem tendsto_verticalSegment_atTop_zero_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {B : ℝ → ℝ} {y₁ y₂ : ℝ}
    (hbound : ∀ᶠ R : ℝ in Filter.atTop, ∀ y ∈ Set.uIcc y₁ y₂, ‖f ((R : ℂ) + (y : ℂ) * I)‖ ≤ B R)
    (hB : Filter.Tendsto B Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ y in y₁..y₂, f ((R : ℂ) + (y : ℂ) * I)) Filter.atTop (nhds 0) :=
  tendsto_verticalSegment_zero_of_bound_filter hbound hB

/-- **Left vertical segment vanishing along `atBot` from uniform decay.** -/
theorem tendsto_verticalSegment_atBot_zero_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {B : ℝ → ℝ} {y₁ y₂ : ℝ}
    (hbound : ∀ᶠ R : ℝ in Filter.atBot, ∀ y ∈ Set.uIcc y₁ y₂, ‖f ((R : ℂ) + (y : ℂ) * I)‖ ≤ B R)
    (hB : Filter.Tendsto B Filter.atBot (nhds 0)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ y in y₁..y₂, f ((R : ℂ) + (y : ℂ) * I)) Filter.atBot (nhds 0) :=
  tendsto_verticalSegment_zero_of_bound_filter hbound hB

/-- **Left vertical segment vanishing at `-R` as `R → ∞`.** -/
theorem tendsto_verticalSegment_neg_atTop_zero_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {B : ℝ → ℝ} {y₁ y₂ : ℝ}
    (hbound : ∀ᶠ R : ℝ in Filter.atTop, ∀ y ∈ Set.uIcc y₁ y₂, ‖f (-(R : ℂ) + (y : ℂ) * I)‖ ≤ B R)
    (hB : Filter.Tendsto B Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ y in y₁..y₂, f (-(R : ℂ) + (y : ℂ) * I)) Filter.atTop (nhds 0) :=
  tendsto_verticalSegment_zero_of_bound_filter hbound hB

private lemma eventually_forall_abs_re_lt (S : Finset ℂ) :
    ∀ᶠ R : ℝ in Filter.atTop, ∀ s ∈ S, |s.re| < R := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T _ ih =>
    filter_upwards [Filter.eventually_gt_atTop |a.re|, ih] with R ha hT s hs
    exact (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ ha) (hT s)

private lemma eventually_rect_encloses_strip_poles {U : Set ℂ} {S : Finset ℂ} {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) (hstrip : {z : ℂ | z.im ∈ Set.Icc y₁ y₂} ⊆ U)
    (hS : ∀ s ∈ S, y₁ < s.im ∧ s.im < y₂) :
    ∀ᶠ R : ℝ in Filter.atTop,
      (-(R : ℂ) + (y₁ : ℂ) * I).re ≤ ((R : ℂ) + (y₂ : ℂ) * I).re ∧
      (-(R : ℂ) + (y₁ : ℂ) * I).im ≤ ((R : ℂ) + (y₂ : ℂ) * I).im ∧
      Rectangle (-(R : ℂ) + (y₁ : ℂ) * I) ((R : ℂ) + (y₂ : ℂ) * I) ⊆ U ∧
      ∀ s ∈ S, s ∈ Set.Ioo (-(R : ℂ) + (y₁ : ℂ) * I).re ((R : ℂ) + (y₂ : ℂ) * I).re ×ℂ
        Set.Ioo (-(R : ℂ) + (y₁ : ℂ) * I).im ((R : ℂ) + (y₂ : ℂ) * I).im := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), eventually_forall_abs_re_lt S]
    with R hR0 hSR
  refine ⟨by simp; linarith, by simpa using hy, fun p hp ↦ hstrip ?_, fun s hs ↦ ?_⟩
  · have hpim := hp.2
    simp only [add_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, neg_zero, zero_add, uIcc_of_le hy] at hpim
    exact hpim
  · exact ⟨by simpa using abs_lt.mp (hSR s hs), by simpa using hS s hs⟩

/-- **Horizontal-strip contour-shift residue theorem.** For `y₁ ≤ y₂`, `{z | z.im ∈ [y₁, y₂]} ⊆ U`
open, `S` strictly inside the open strip, `f` holomorphic on `U \ S`, meromorphic on `S`, integrable
on `Im z = y₁` and `Im z = y₂`, and with vanishing vertical segment integrals at `±R`, the
difference of the two horizontal line integrals equals `2πi * ∑ s ∈ S, residue f s`. -/
theorem integral_horizontal_shift_eq_two_pi_I_sum_residue
    {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ} {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) (hU : IsOpen U) (hstrip : {z : ℂ | z.im ∈ Set.Icc y₁ y₂} ⊆ U)
    (hS : ∀ s ∈ S, y₁ < s.im ∧ s.im < y₂) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hint₁ : MeasureTheory.Integrable (fun x : ℝ ↦ f ((x : ℂ) + (y₁ : ℂ) * I)))
    (hint₂ : MeasureTheory.Integrable (fun x : ℝ ↦ f ((x : ℂ) + (y₂ : ℂ) * I)))
    (hright : Filter.Tendsto
      (fun R : ℝ ↦ ∫ y : ℝ in y₁..y₂, f ((R : ℂ) + (y : ℂ) * I)) Filter.atTop (nhds 0))
    (hleft : Filter.Tendsto
      (fun R : ℝ ↦ ∫ y : ℝ in y₁..y₂, f (-(R : ℂ) + (y : ℂ) * I)) Filter.atTop (nhds 0)) :
    (∫ x : ℝ, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x : ℝ, f ((x : ℂ) + (y₂ : ℂ) * I)) =
      2 * Real.pi * I * ∑ s ∈ S, TauCeti.Contour.residue f s := by
  set edgeSum : ℝ → ℂ := fun R ↦
    (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (y₂ : ℂ) * I)) +
      I * (∫ y : ℝ in y₁..y₂, f ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in y₁..y₂, f (-(R : ℂ) + (y : ℂ) * I))
  have hlim₁ := MeasureTheory.intervalIntegral_tendsto_integral hint₁
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hlim₂ := MeasureTheory.intervalIntegral_tendsto_integral hint₂
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hlim : Filter.Tendsto edgeSum Filter.atTop
      (nhds ((∫ x : ℝ, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x : ℝ, f ((x : ℂ) + (y₂ : ℂ) * I)))) := by
    simpa [edgeSum] using ((hlim₁.sub hlim₂).add (hright.const_mul I)).sub (hleft.const_mul I)
  have hev : edgeSum =ᶠ[Filter.atTop]
      fun _ ↦ 2 * Real.pi * I * ∑ s ∈ S, TauCeti.Contour.residue f s := by
    filter_upwards [eventually_rect_encloses_strip_poles hy hstrip hS] with R ⟨hre, him, hRU, hSR⟩
    simpa [edgeSum] using edgeIntegral_rectBoundary_eq_two_pi_I_sum_residue_of_mem_interior
      hre him hU hRU hf hmero hSR
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

/-- **Pole-free Cauchy horizontal-strip contour shift.** -/
theorem integral_horizontal_shift_eq_integral_of_differentiableOn
    {f : ℂ → ℂ} {U : Set ℂ} {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) (hU : IsOpen U) (hstrip : {z : ℂ | z.im ∈ Set.Icc y₁ y₂} ⊆ U)
    (hf : DifferentiableOn ℂ f U)
    (hint₁ : MeasureTheory.Integrable (fun x : ℝ ↦ f ((x : ℂ) + (y₁ : ℂ) * I)))
    (hint₂ : MeasureTheory.Integrable (fun x : ℝ ↦ f ((x : ℂ) + (y₂ : ℂ) * I)))
    (hright : Filter.Tendsto
      (fun R : ℝ ↦ ∫ y : ℝ in y₁..y₂, f ((R : ℂ) + (y : ℂ) * I)) Filter.atTop (nhds 0))
    (hleft : Filter.Tendsto
      (fun R : ℝ ↦ ∫ y : ℝ in y₁..y₂, f (-(R : ℂ) + (y : ℂ) * I)) Filter.atTop (nhds 0)) :
    (∫ x : ℝ, f ((x : ℂ) + (y₁ : ℂ) * I)) = ∫ x : ℝ, f ((x : ℂ) + (y₂ : ℂ) * I) := by
  have h := integral_horizontal_shift_eq_two_pi_I_sum_residue (S := ∅) hy hU hstrip
    (by simp) (by simpa using hf) (by simp) hint₁ hint₂ hright hleft
  rw [Finset.sum_empty, mul_zero] at h; exact sub_eq_zero.mp h

end HorizontalShift

/-! ### Imaginary-Periodic Strip Integral via Multiplication by `z` -/

section PeriodicStrip

private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-α * |x|)) := by
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    MeasureTheory.integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic hα 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi⟩

private lemma continuous_horizontalLine_of_notMem_poles {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    {y : ℝ} (hyU : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ∈ U)
    (hyS : ∀ s ∈ S, s.im ≠ y) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) :
    Continuous (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) :=
  hf.continuousOn.comp_continuous (continuous_ofReal.add continuous_const) fun x ↦
    ⟨hyU x, fun hxS ↦ hyS _ (Finset.mem_coe.mp hxS) (by simp)⟩

private lemma tendsto_add_const_mul_exp_neg_mul_atTop {M C α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun R : ℝ ↦ (R + M) * (C * Real.exp (-α * R))) Filter.atTop (nhds 0) := by
  have hscale : Filter.Tendsto (fun R : ℝ ↦ α * R) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id
  have hpow1 : Filter.Tendsto (fun R : ℝ ↦ (α * R) * Real.exp (-(α * R))) Filter.atTop (nhds 0) :=
    by simpa [Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
  have hpow0 : Filter.Tendsto (fun R : ℝ ↦ Real.exp (-(α * R))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hscale
  have hRexp : Filter.Tendsto (fun R : ℝ ↦ R * Real.exp (-α * R)) Filter.atTop (nhds 0) := by
    have hmul := hpow1.const_mul α⁻¹; simp only [mul_zero] at hmul
    exact hmul.congr fun R ↦ by rw [neg_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hα.ne',
      one_mul]
  have hexp : Filter.Tendsto (fun R : ℝ ↦ Real.exp (-α * R)) Filter.atTop (nhds 0) :=
    hpow0.congr fun R ↦ by rw [neg_mul]
  have hcomb := (hRexp.const_mul C).add (hexp.const_mul (M * C))
  simp only [mul_zero, add_zero] at hcomb
  exact hcomb.congr fun R ↦ by ring

private lemma norm_mul_id_le_on_vertical {f : ℂ → ℂ} {y₀ T R₀ C α x y : ℝ}
    (hT : 0 < T) (hR₀ : 0 ≤ R₀)
    (hbound : ∀ u v : ℝ, R₀ ≤ |u| → v ∈ Set.Icc y₀ (y₀ + T) →
      ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.exp (-α * |u|))
    (hx : R₀ ≤ |x|) (hy : y ∈ Set.uIcc y₀ (y₀ + T)) :
    ‖((x : ℂ) + (y : ℂ) * I) * f ((x : ℂ) + (y : ℂ) * I)‖ ≤
      (|x| + max |y₀| |y₀ + T|) * (C * Real.exp (-α * |x|)) := by
  have hyIcc : y ∈ Set.Icc y₀ (y₀ + T) := by rwa [uIcc_of_le (by linarith)] at hy
  have hy_abs : |y| ≤ max |y₀| |y₀ + T| := abs_le.mpr
    ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le y₀) hyIcc.1),
      le_trans hyIcc.2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hnorm_z : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ |x| + max |y₀| |y₀ + T| := by
    calc ‖(x : ℂ) + (y : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp
      _ ≤ |x| + max |y₀| |y₀ + T| := add_le_add_right hy_abs |x|
  rw [norm_mul]
  exact mul_le_mul hnorm_z (hbound x y hx hyIcc) (norm_nonneg _)
    (add_nonneg (hR₀.trans hx) (le_trans (abs_nonneg y₀) (le_max_left _ _)))

/-- **Integrability on the lower horizontal boundary of an exponentially decaying strip.** -/
theorem integrable_horizontalLine_of_strip_exp_decay
    {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ} {y₀ T : ℝ}
    (hT : 0 < T) (hU : IsOpen U) (hstrip : {z : ℂ | z.im ∈ Set.Icc y₀ (y₀ + T)} ⊆ U)
    (hS : ∀ s ∈ S, y₀ < s.im ∧ s.im < y₀ + T) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hdecay : ∃ R₀ C α : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ 0 < α ∧
      ∀ x y : ℝ, R₀ ≤ |x| → y ∈ Set.Icc y₀ (y₀ + T) →
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-α * |x|)) :
    MeasureTheory.Integrable (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * I)) := by
  let _ := hU
  obtain ⟨R₀, C, α, _, _, hα, hbound⟩ := hdecay
  have hy₀_mem : y₀ ∈ Set.Icc y₀ (y₀ + T) := ⟨le_rfl, by linarith⟩
  have hcont : Continuous (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * I)) :=
    continuous_horizontalLine_of_notMem_poles
      (fun _ ↦ hstrip (by simpa using hy₀_mem)) (fun s hs ↦ (hS s hs).1.ne') hf
  rw [← MeasureTheory.integrableOn_univ,
    show (Set.univ : Set ℝ) = Set.Icc (-R₀) R₀ ∪ (Set.Icc (-R₀) R₀)ᶜ by simp,
    MeasureTheory.integrableOn_union]
  refine ⟨hcont.integrableOn_Icc,
    (((integrable_exp_neg_mul_abs hα).const_mul C).integrableOn).mono'
      hcont.aestronglyMeasurable.restrict ?_⟩
  rw [MeasureTheory.ae_restrict_iff' isClosed_Icc.measurableSet.compl]
  exact Eventually.of_forall fun x hx ↦ hbound x y₀
    (le_of_lt (not_le.mp fun hle ↦ hx (abs_le.mp hle))) hy₀_mem

/-- **Linear-weight residue identity for imaginary-periodic strip functions.** For `T > 0`, `f`
periodic (`f (z + T * I) = f z`) along `Im z = y₀`, holomorphic on `U \ S` with `S` inside the open
strip `y₀ < Im z < y₀ + T`, meromorphic on `S`, and decaying exponentially as `|Re z| → ∞`,
`2πi * ∑ s ∈ S, residue (fun z ↦ z * f z) s = -T * I * ∫ x : ℝ, f (x + y₀ * I)`. -/
theorem two_pi_I_mul_sum_residue_mul_id_periodic_strip
    {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ} {y₀ T : ℝ}
    (hT : 0 < T) (hU : IsOpen U) (hstrip : {z : ℂ | z.im ∈ Set.Icc y₀ (y₀ + T)} ⊆ U)
    (hS : ∀ s ∈ S, y₀ < s.im ∧ s.im < y₀ + T) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt f s) (hper : ∀ z : ℂ, z.im = y₀ → f (z + (T : ℂ) * I) = f z)
    (hdecay : ∃ R₀ C α : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ 0 < α ∧
      ∀ x y : ℝ, R₀ ≤ |x| → y ∈ Set.Icc y₀ (y₀ + T) →
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-α * |x|)) :
    2 * (Real.pi : ℂ) * I * (∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ z * f z) s) =
      -(T : ℂ) * I * ∫ x : ℝ, f ((x : ℂ) + (y₀ : ℂ) * I) := by
  have hint_f := integrable_horizontalLine_of_strip_exp_decay hT hU hstrip hS hf hdecay
  obtain ⟨R₀, C, α, hR₀, _, hα, hbound⟩ := hdecay
  set g : ℂ → ℂ := fun z ↦ z * f z
  have hy : y₀ ≤ y₀ + T := by linarith
  have hg_diff : DifferentiableOn ℂ g (U \ (S : Set ℂ)) := differentiableOn_id.mul hf
  have hg_mero : ∀ s ∈ S, MeromorphicAt g s := fun s hs ↦
    analyticAt_id.meromorphicAt.mul (hmero s hs)
  have hcont_bot := continuous_horizontalLine_of_notMem_poles
    (fun _ ↦ hstrip ⟨by simp, by simp [hT.le]⟩) (fun s hs ↦ (hS s hs).1.ne') hg_diff
  have hcont_top := continuous_horizontalLine_of_notMem_poles
    (fun _ ↦ hstrip ⟨by simp [hT.le], by simp⟩) (fun s hs ↦ (hS s hs).2.ne) hg_diff
  have hhoriz_diff : ∀ R : ℝ,
      (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (y₀ : ℂ) * I)) -
        (∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((y₀ + T : ℝ) : ℂ) * I)) =
      -(T : ℂ) * I * ∫ x : ℝ in (-R)..R, f ((x : ℂ) + (y₀ : ℂ) * I) := fun R ↦ by
    rw [← intervalIntegral.integral_sub (hcont_bot.intervalIntegrable _ _)
      (hcont_top.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hshift : (x : ℂ) + ((y₀ + T : ℝ) : ℂ) * I = ((x : ℂ) + (y₀ : ℂ) * I) + (T : ℂ) * I := by
      push_cast; ring
    rw [hshift]; dsimp only [g]; rw [hper _ (by simp)]; ring
  have hB_lim := tendsto_add_const_mul_exp_neg_mul_atTop (M := max |y₀| |y₀ + T|) (C := C) hα
  have hright : Filter.Tendsto (fun R : ℝ ↦ ∫ y : ℝ in y₀..(y₀ + T), g ((R : ℂ) + (y : ℂ) * I))
      Filter.atTop (nhds 0) := by
    refine tendsto_verticalSegment_atTop_zero_of_bound ?_ hB_lim
    filter_upwards [Filter.eventually_ge_atTop R₀] with R hR y hy_mem
    have hR0 : 0 ≤ R := hR₀.trans hR
    have hb := norm_mul_id_le_on_vertical hT hR₀ hbound (by rwa [abs_of_nonneg hR0]) hy_mem
    rwa [abs_of_nonneg hR0] at hb
  have hleft : Filter.Tendsto (fun R : ℝ ↦ ∫ y : ℝ in y₀..(y₀ + T), g (-(R : ℂ) + (y : ℂ) * I))
      Filter.atTop (nhds 0) := by
    refine tendsto_verticalSegment_neg_atTop_zero_of_bound ?_ hB_lim
    filter_upwards [Filter.eventually_ge_atTop R₀] with R hR y hy_mem
    have hR0 : 0 ≤ R := hR₀.trans hR
    have hb := norm_mul_id_le_on_vertical hT hR₀ hbound (x := -R)
      (by rwa [abs_neg, abs_of_nonneg hR0]) hy_mem
    rwa [ofReal_neg, abs_neg, abs_of_nonneg hR0] at hb
  set edgeSum : ℝ → ℂ := fun R ↦
    (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (y₀ : ℂ) * I)) -
      (∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((y₀ + T : ℝ) : ℂ) * I)) +
      I * (∫ y : ℝ in y₀..(y₀ + T), g ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in y₀..(y₀ + T), g (-(R : ℂ) + (y : ℂ) * I))
  have hlim_horiz := (MeasureTheory.intervalIntegral_tendsto_integral hint_f
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).const_mul (-(T : ℂ) * I)
  have hlim : Filter.Tendsto edgeSum Filter.atTop
      (nhds (-(T : ℂ) * I * ∫ x : ℝ, f ((x : ℂ) + (y₀ : ℂ) * I))) := by
    have hcomb := (hlim_horiz.add (hright.const_mul I)).sub (hleft.const_mul I)
    simp only [mul_zero, add_zero, sub_zero] at hcomb
    exact hcomb.congr fun R ↦ by simp only [edgeSum, id_eq, hhoriz_diff R]
  have hev : edgeSum =ᶠ[Filter.atTop]
      fun _ ↦ 2 * (Real.pi : ℂ) * I * ∑ s ∈ S, TauCeti.Contour.residue g s := by
    filter_upwards [eventually_rect_encloses_strip_poles hy hstrip hS] with R ⟨hre, him, hRU, hSR⟩
    simpa [edgeSum] using edgeIntegral_rectBoundary_eq_two_pi_I_sum_residue_of_mem_interior
      hre him hU hRU hg_diff hg_mero hSR
  exact (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)).symm

/-- **Evaluation of an imaginary-periodic strip integral via multiplication by `z`.** Under the
hypotheses of `two_pi_I_mul_sum_residue_mul_id_periodic_strip`,
`∫ x : ℝ, f (x + y₀ * I) = -(2π / T) * ∑ s ∈ S, residue (fun z ↦ z * f z) s`. -/
theorem integral_periodic_strip_eq_neg_div_mul_sum_residue
    {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ} {y₀ T : ℝ}
    (hT : 0 < T) (hU : IsOpen U) (hstrip : {z : ℂ | z.im ∈ Set.Icc y₀ (y₀ + T)} ⊆ U)
    (hS : ∀ s ∈ S, y₀ < s.im ∧ s.im < y₀ + T) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt f s) (hper : ∀ z : ℂ, z.im = y₀ → f (z + (T : ℂ) * I) = f z)
    (hdecay : ∃ R₀ C α : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ 0 < α ∧
      ∀ x y : ℝ, R₀ ≤ |x| → y ∈ Set.Icc y₀ (y₀ + T) →
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-α * |x|)) :
    ∫ x : ℝ, f ((x : ℂ) + (y₀ : ℂ) * I) =
      -((2 * Real.pi / T : ℝ) : ℂ) *
        ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ z * f z) s := by
  have hrel := two_pi_I_mul_sum_residue_mul_id_periodic_strip hT hU hstrip hS hf hmero hper hdecay
  have hT_ne : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hT_ne) I_ne_zero)
  rw [← hrel]; push_cast; field_simp [hT_ne]

end PeriodicStrip

/-! ### Affine Change of Variables, Parity Cancellation, and Squared-Zero Quotient Residue -/

section ResidueCalculus

/-- **Affine change of variables for residues** (`a = 0` included unconditionally). -/
theorem residue_comp_mul_add (f : ℂ → ℂ) (a b z₀ : ℂ) :
    TauCeti.Contour.residue (fun z ↦ f (a * z + b)) z₀ =
      a⁻¹ * TauCeti.Contour.residue f (a * z₀ + b) := by
  simpa only [TauCeti.Contour.residue_comp_add_const] using
    TauCeti.Contour.residue_comp_const_mul (fun w ↦ f (w + b)) a z₀

/-- **Reflection rule for residues:** `residue (fun z ↦ f (-z)) z₀ = -residue f (-z₀)`. -/
theorem residue_comp_neg (f : ℂ → ℂ) (z₀ : ℂ) :
    TauCeti.Contour.residue (fun z ↦ f (-z)) z₀ = -TauCeti.Contour.residue f (-z₀) := by
  simpa using TauCeti.Contour.residue_comp_const_mul f (-1) z₀

/-- **Opposite-point residue cancellation for even functions.** -/
theorem residue_even_add_neg_eq_zero {f : ℂ → ℂ} (hf : ∀ z, f (-z) = f z) (z₀ : ℂ) :
    TauCeti.Contour.residue f z₀ + TauCeti.Contour.residue f (-z₀) = 0 := by
  have hneg := residue_comp_neg f z₀; rw [funext hf] at hneg; linear_combination hneg

/-- **Vanishing residue at `0` for even functions.** -/
theorem residue_even_zero_eq_zero {f : ℂ → ℂ} (hf : ∀ z, f (-z) = f z) :
    TauCeti.Contour.residue f 0 = 0 := by
  have h := residue_even_add_neg_eq_zero hf 0
  rw [neg_zero, ← two_mul] at h; exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- **Symmetry of linear-weighted residues for even functions.** -/
theorem residue_mul_id_even_neg {f : ℂ → ℂ} (hf : ∀ z, f (-z) = f z) (z₀ : ℂ) :
    TauCeti.Contour.residue (fun z ↦ z * f z) (-z₀) =
      TauCeti.Contour.residue (fun z ↦ z * f z) z₀ := by
  set g : ℂ → ℂ := fun z ↦ z * f z
  have hneg := residue_comp_neg g z₀
  have hg_odd : (fun z ↦ g (-z)) = fun z ↦ (-1 : ℂ) * g z := funext fun z ↦ by simp [g, hf z]
  rw [hg_odd, TauCeti.Contour.residue_const_mul] at hneg; linear_combination hneg

private lemma jet_sq_of_zero {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (hh0 : h z₀ = 0) :
    (h z₀) ^ 2 = 0 ∧
      deriv (fun z ↦ (h z) ^ 2) z₀ = 0 ∧
      iteratedDeriv 2 (fun z ↦ (h z) ^ 2) z₀ = 2 * (deriv h z₀) ^ 2 ∧
      iteratedDeriv 3 (fun z ↦ (h z) ^ 2) z₀ = 6 * deriv h z₀ * iteratedDeriv 2 h z₀ := by
  set H : ℂ → ℂ := fun z ↦ (h z) ^ 2
  have hd1_ev : deriv H =ᶠ[𝓝 z₀] fun z ↦ 2 * (h z * deriv h z) := by
    filter_upwards [hh.eventually_analyticAt] with z hz
    dsimp only [H]; rw [(hz.differentiableAt.hasDerivAt.fun_pow 2).deriv]; ring
  have hd2_ev : iteratedDeriv 2 H =ᶠ[𝓝 z₀]
      fun z ↦ 2 * ((deriv h z) ^ 2 + h z * iteratedDeriv 2 h z) := by
    have hstep : iteratedDeriv 2 H =ᶠ[𝓝 z₀] deriv (fun z ↦ 2 * (h z * deriv h z)) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; exact hd1_ev.deriv
    refine hstep.trans ?_
    filter_upwards [hh.eventually_analyticAt] with z hz
    have hd := ((hz.differentiableAt.hasDerivAt.fun_mul
      hz.deriv.differentiableAt.hasDerivAt).const_mul 2).deriv
    rw [hd, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hH3 : iteratedDeriv 3 H z₀ = 6 * deriv h z₀ * iteratedDeriv 2 h z₀ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2_ev.deriv.self_of_nhds]
    have hd2h : AnalyticAt ℂ (iteratedDeriv 2 h) z₀ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact hh.deriv.deriv
    have hd := (((hh.deriv.differentiableAt.hasDerivAt.fun_pow 2).fun_add
      (hh.differentiableAt.hasDerivAt.fun_mul
        hd2h.differentiableAt.hasDerivAt)).const_mul 2).deriv
    rw [hd, hh0, zero_mul, add_zero, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]; ring
  exact ⟨by simp [hh0], by rw [hd1_ev.self_of_nhds]; dsimp only; rw [hh0, zero_mul, mul_zero],
    by rw [hd2_ev.self_of_nhds]; dsimp only; rw [hh0, zero_mul, add_zero], hH3⟩

/-- **Residue of `g / h ^ 2` at a simple zero of `h`.** -/
theorem residue_div_sq_of_simple_zero {g h : ℂ → ℂ} {z₀ : ℂ}
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ = 0) (hh1 : deriv h z₀ ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ g z / (h z) ^ 2) z₀ =
      (deriv g z₀ * deriv h z₀ - g z₀ * iteratedDeriv 2 h z₀) / (deriv h z₀) ^ 3 := by
  obtain ⟨hH0, hH1, hH2, hH3⟩ := jet_sq_of_zero hh hh0
  have hH2_ne : iteratedDeriv 2 (fun z ↦ (h z) ^ 2) z₀ ≠ 0 := by
    rw [hH2]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hh1)
  rw [TauCeti.Contour.residue_div_of_double_zero hg (hh.fun_pow 2) hH0 hH1 hH2_ne, hH2, hH3]
  field_simp [hh1]; ring

/-- **Residue of `(h z ^ 2)⁻¹` at a simple zero of `h`.** -/
theorem residue_inv_sq_of_simple_zero {h : ℂ → ℂ} {z₀ : ℂ}
    (hh : AnalyticAt ℂ h z₀) (hh0 : h z₀ = 0) (hh1 : deriv h z₀ ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ ((h z) ^ 2)⁻¹) z₀ =
      -iteratedDeriv 2 h z₀ / (deriv h z₀) ^ 3 := by
  simpa only [one_div, deriv_const, zero_mul, zero_sub, one_mul] using
    residue_div_sq_of_simple_zero (g := fun _ ↦ 1) analyticAt_const hh hh0 hh1

end ResidueCalculus

/-! ### Non-Degenerate Hyperbolic Sanity Witnesses -/

section HyperbolicWitnesses

private lemma iteratedDeriv_two_sinh : iteratedDeriv 2 Complex.sinh = Complex.sinh := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_sinh,
    Complex.deriv_cosh]

private lemma iteratedDeriv_two_cosh : iteratedDeriv 2 Complex.cosh = Complex.cosh := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_cosh,
    Complex.deriv_sinh]

/-- **Sanity witness:** `z / sinh(z) ^ 2` has residue `1` at `0`. -/
theorem residue_id_div_sinh_sq_zero :
    TauCeti.Contour.residue (fun z : ℂ ↦ z / (Complex.sinh z) ^ 2) 0 = 1 := by
  rw [residue_div_sq_of_simple_zero (g := fun z : ℂ ↦ z) (h := Complex.sinh) (z₀ := 0)
    analyticAt_id Complex.analyticAt_sinh Complex.sinh_zero (by simp),
    deriv_id'', Complex.deriv_sinh, Complex.cosh_zero, iteratedDeriv_two_sinh, Complex.sinh_zero]
  norm_num

/-- **Sanity witness:** `1 / sinh(z) ^ 2` is even and has residue `0` at `0`. -/
theorem residue_one_div_sinh_sq_zero :
    TauCeti.Contour.residue (fun z : ℂ ↦ (1 : ℂ) / (Complex.sinh z) ^ 2) 0 = 0 := by
  rw [residue_div_sq_of_simple_zero (g := fun _ : ℂ ↦ (1 : ℂ)) (h := Complex.sinh) (z₀ := 0)
    analyticAt_const Complex.analyticAt_sinh Complex.sinh_zero (by simp),
    deriv_const, Complex.deriv_sinh, Complex.cosh_zero, iteratedDeriv_two_sinh, Complex.sinh_zero]
  norm_num

/-- **Sanity witness:** `z / cosh(z) ^ 2` has residue `-1` at `πi / 2`. -/
theorem residue_id_div_cosh_sq_pi_div_two_I :
    TauCeti.Contour.residue (fun z : ℂ ↦ z / (Complex.cosh z) ^ 2) ((Real.pi / 2 : ℝ) * I) = -1 :=
  by
  set z₀ : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * I
  have hz₀_cos : Complex.cosh z₀ = 0 := by simp [z₀, Complex.cosh_mul_I]
  have hz₀_sin : Complex.sinh z₀ = I := by simp [z₀, Complex.sinh_mul_I]
  have hd_ne : deriv Complex.cosh z₀ ≠ 0 := by rw [Complex.deriv_cosh, hz₀_sin]; exact I_ne_zero
  rw [residue_div_sq_of_simple_zero (g := fun z : ℂ ↦ z) (h := Complex.cosh) (z₀ := z₀)
    analyticAt_id Complex.analyticAt_cosh hz₀_cos hd_ne,
    deriv_id'', Complex.deriv_cosh, hz₀_sin, iteratedDeriv_two_cosh, hz₀_cos]
  simp [pow_three, I_mul_I]

private lemma cosh_ofReal_add_mul_I (x y : ℝ) :
    Complex.cosh ((x : ℂ) + (y : ℂ) * I) =
      ((Real.cosh x * Real.cos y : ℝ) : ℂ) + ((Real.sinh x * Real.sin y : ℝ) : ℂ) * I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring

private lemma cosh_eq_zero_in_open_strip_iff {z : ℂ}
    (hlo : -(Real.pi / 4) < z.im) (hhi : z.im < 5 * Real.pi / 4) :
    Complex.cosh z = 0 ↔ z = ((Real.pi / 2 : ℝ) : ℂ) * I := by
  refine ⟨fun hz ↦ ?_, fun h ↦ by rw [h]; simp [Complex.cosh_mul_I]⟩
  rw [← Complex.re_add_im z, cosh_ofReal_add_mul_I] at hz
  have hre0 : Real.cosh z.re * Real.cos z.im = 0 := by
    simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, zero_re] using congrArg re hz
  have him0 : Real.sinh z.re * Real.sin z.im = 0 := by
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, zero_im] using congrArg im hz
  have hzre : z.re = 0 := (mul_eq_zero.mp him0).elim Real.sinh_eq_zero.mp fun hsin ↦ by
    have hcos_ne : Real.cos z.im ≠ 0 := fun hcos ↦ by
      have hsq := Real.sin_sq_add_cos_sq z.im; rw [hsin, hcos] at hsq; norm_num at hsq
    exact absurd ((mul_eq_zero.mp hre0).resolve_right hcos_ne) (Real.cosh_pos z.re).ne'
  have hcos0 : Real.cos z.im = 0 := (mul_eq_zero.mp hre0).resolve_left (Real.cosh_pos z.re).ne'
  have hzim : z.im = Real.pi / 2 := by
    rcases lt_trichotomy z.im (Real.pi / 2) with hlt | heq | hgt
    · exact absurd hcos0 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
    · exact heq
    · have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [Real.pi_pos])
      have hsh := Real.cos_add_pi_div_two (z.im - Real.pi / 2)
      rw [sub_add_cancel] at hsh; linarith
  exact Complex.ext (by simp [hzre]) (by simp [hzim])

private lemma norm_inv_cosh_sq_le_of_one_le_abs {x y : ℝ} (hx : 1 ≤ |x|) :
    ‖(1 : ℂ) / (Complex.cosh ((x : ℂ) + (y : ℂ) * I)) ^ 2‖ ≤ 16 * Real.exp (-2 * |x|) := by
  have hnorm_sq : ‖Complex.cosh ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      (Real.cos y) ^ 2 + (Real.sinh x) ^ 2 := by
    rw [Complex.sq_norm, cosh_ofReal_add_mul_I, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    linear_combination (Real.cos y) ^ 2 * Real.cosh_sq_sub_sinh_sq x +
      (Real.sinh x) ^ 2 * Real.sin_sq_add_cos_sq y
  have hexpx : 2 ≤ Real.exp |x| :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr hx)
  have hexp_inv : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  have hsinh_lb : Real.exp |x| / 4 ≤ Real.sinh |x| := by rw [Real.sinh_eq]; linarith
  have hsinh_abs : (Real.sinh |x|) ^ 2 = (Real.sinh x) ^ 2 := by
    rcases le_total 0 x with hx0 | hx0 <;> simp [abs_of_nonneg, abs_of_nonpos, *]
  have hlb_sq : (Real.exp |x| / 4) ^ 2 ≤ ‖Complex.cosh ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [hnorm_sq, ← hsinh_abs]
    exact (pow_le_pow_left₀ (by positivity) hsinh_lb 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [norm_div, norm_one, norm_pow]
  refine (one_div_le_one_div_of_le (by positivity) hlb_sq).trans (le_of_eq ?_)
  have : 1 / (Real.exp |x| / 4) ^ 2 = 16 / (Real.exp |x|) ^ 2 := by ring
  rw [this, div_eq_mul_inv, ← Real.exp_natCast_mul, ← Real.exp_neg]; ring_nf

/-- **Strip-integral sanity witness:** `∫ x : ℝ, 1 / cosh(x) ^ 2 = 2`. -/
theorem integral_one_div_cosh_sq_eq_two :
    (∫ x : ℝ, (1 : ℂ) / (Complex.cosh (x : ℂ)) ^ 2) = 2 := by
  set U : Set ℂ := {z : ℂ | -(Real.pi / 4) < z.im ∧ z.im < 5 * Real.pi / 4}
  set s₀ : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * I
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hstrip : {z : ℂ | z.im ∈ Set.Icc (0 : ℝ) (0 + Real.pi)} ⊆ U := fun _ hz ↦
    ⟨by linarith [hz.1, Real.pi_pos], by linarith [hz.2, Real.pi_pos]⟩
  have hS : ∀ s ∈ ({s₀} : Finset ℂ), 0 < s.im ∧ s.im < 0 + Real.pi := fun s hs ↦ by
    rw [Finset.mem_singleton.mp hs]; refine ⟨?_, ?_⟩ <;> simp [s₀] <;> linarith [Real.pi_pos]
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ (1 : ℂ) / (Complex.cosh z) ^ 2)
      (U \ (({s₀} : Finset ℂ) : Set ℂ)) := fun z hz ↦
    ((differentiableAt_const (1 : ℂ)).div (Complex.differentiable_cosh.differentiableAt.pow 2)
      (pow_ne_zero 2 fun h0 ↦ hz.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr
        ((cosh_eq_zero_in_open_strip_iff hz.1.1 hz.1.2).mp h0))))).differentiableWithinAt
  have hmero : ∀ s ∈ ({s₀} : Finset ℂ),
      MeromorphicAt (fun z : ℂ ↦ (1 : ℂ) / (Complex.cosh z) ^ 2) s := fun _ _ ↦
    analyticAt_const.meromorphicAt.div (Complex.analyticAt_cosh.meromorphicAt.pow 2)
  have hper : ∀ z : ℂ, z.im = 0 →
      (1 : ℂ) / (Complex.cosh (z + (Real.pi : ℂ) * I)) ^ 2 = (1 : ℂ) / (Complex.cosh z) ^ 2 := by
    intro z _
    have hcosh : Complex.cosh (z + (Real.pi : ℂ) * I) = -Complex.cosh z := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]; simp
    rw [hcosh, neg_sq]
  have heval := integral_periodic_strip_eq_neg_div_mul_sum_residue Real.pi_pos hU hstrip hS hf
    hmero hper ⟨1, 16, 2, by norm_num, by norm_num, by norm_num,
      fun _ _ hx _ ↦ norm_inv_cosh_sq_le_of_one_le_abs hx⟩
  simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_singleton, mul_one_div] at heval
  rw [residue_id_div_cosh_sq_pi_div_two_I] at heval; rw [heval]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

end HyperbolicWitnesses

end Complex
