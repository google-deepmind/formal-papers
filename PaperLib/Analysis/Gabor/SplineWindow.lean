/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Lagrange

/-!
# Gabor Spline Windows: Centered B-Splines and Exponential B-Splines

Centered convolution B-splines `PaperLib.Gabor.centeredBSpline`, general exponential B-splines
`PaperLib.Gabor.expBSplineRaw`, the Christensen--Massopust closed-form formula for injective
parameters, the normalized order-3 symmetric exponential B-spline `PaperLib.Gabor.expBSpline3`,
and periodized square-sum sandwich bounds from compactly supported partitions of unity.

## Main declarations

- Centered B-splines: `centeredBSpline`, `centeredBSpline_{zero,one,succ,succ_apply}`,
  `convolution_centeredBSpline_one`, `centeredBSpline_{nonneg,le_one,even,eq_zero_of_notMem}`,
  `centeredBSpline_{pos_on_Ioo,eq_zero_of_notMem_Ioo}`, `tsupport_centeredBSpline`,
  `{hasCompactSupport,integrable,integral,continuous,contDiff}_centeredBSpline`,
  `{hasDerivAt,deriv}_centeredBSpline_succ`,
  `memLp_centeredBSpline_two`, `memWienerShiftSpace_centeredBSpline`,
  `centeredBSpline_{two_eq_max,two_eq,three_eq}`, `{summable,sum}_centeredBSpline_int_shift`,
  `ae_sum_centeredBSpline_one_{int,sq}_shift`.
- Exponential B-splines: `expBox`, `expBSplineRaw`, `expBSplineRaw_{zero,one,succ}`,
  `convolution_expBox`, `expBSplineRaw_{nonneg,le,eq_zero_of_notMem,pos_on_Ioo,comp_equiv}`,
  `{tsupport,hasCompactSupport,integrable,continuous}_expBSplineRaw`,
  `expBSplineRaw_eq_zero_of_notMem_Ioo`, `memLp_expBSplineRaw_two`,
  `memWienerShiftSpace_expBSplineRaw`, `expBSplineRaw_eq_piecewise_of_{injective,strictMono}`,
  `expBSplineRaw_three_symm_{perm,eq,reflect}`, `expBSpline3`,
  `expBSpline3_{nonneg,le_one,reflect}`,
  `expBSpline3_{eq_zero_of_notMem,eq_zero_of_notMem_Ioo,pos_on_Ioo}`,
  `{tsupport,hasCompactSupport,continuous}_expBSpline3`, `memLp_expBSpline3_two`,
  `memWienerShiftSpace_expBSpline3`, `{summable,sum}_expBSpline3_int_shift`.
- Square-sum bounds: `periodizedSqSum_bounds_of_partitionOfUnity{,_Icc}`,
  `summable_{centeredBSpline,expBSpline3}_sq_shift`,
  `{centeredBSpline,expBSpline3}_periodizedSqSum_bounds`.

## References

* Sruthi Raghoothaman, Noufal Asharaf, *Performance Assessment and Construction of Compactly
  Supported Dual Windows for B-spline and Exponential B-spline Gabor Frames*, arXiv:2511.01726
  (2025) (source licensed under CC BY 4.0). -/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Convolution

open Gabor (MemWienerShiftSpace memWienerShiftSpace_iff)

namespace PaperLib.Gabor

/-! ### Common helpers -/

private lemma convolution_mul_neg_of_even {f g : ℝ → ℝ}
    (hf : ∀ t : ℝ, f (-t) = f t) (hg : ∀ t : ℝ, g (-t) = g t) (x : ℝ) :
    MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume (-x) =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  simp_rw [MeasureTheory.convolution_mul]
  rw [← integral_neg_eq_self (fun t : ℝ ↦ f t * g (-x - t))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [hf, show -x - -t = -(x - t) by ring, hg]

private lemma setIntegral_Ioc_pos_of_nonneg_of_pos_on_Ioo {f : ℝ → ℝ}
    (hfint : Integrable f volume) (hf0 : ∀ t : ℝ, 0 ≤ f t) {a b a' b' : ℝ}
    (hab' : a' < b') (ha : a ≤ a') (hb : b' ≤ b) (hpos : ∀ t ∈ Set.Ioo a' b', 0 < f t) :
    0 < ∫ t in Set.Ioc a b, f t ∂volume := by
  have hsub : Set.Ioo a' b' ⊆ Set.Ioc a b := fun t ht ↦ ⟨ha.trans_lt ht.1, ht.2.le.trans hb⟩
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hfint.integrableOn (.of_forall hf0) (.of_forall
    hsub))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hf0) hfint.integrableOn,
    Set.inter_eq_self_of_subset_right fun t ht ↦ (hpos t ht).ne', Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab')

private lemma convolution_mul_le_of_le {f g : ℝ → ℝ} {If M : ℝ} (hf : Integrable f volume)
    (hf0 : ∀ t : ℝ, 0 ≤ f t) (hIf : ∫ t : ℝ, f t ∂volume ≤ If) (hg : Integrable g volume)
    (hg0 : ∀ t : ℝ, 0 ≤ g t) (hgM : ∀ t : ℝ, g t ≤ M) (hM : 0 ≤ M) (x : ℝ) :
    MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x ≤ If * M := by
  rw [MeasureTheory.convolution_mul]
  calc ∫ t : ℝ, f t * g (x - t) ∂volume ≤ ∫ t : ℝ, f t * M ∂volume :=
        integral_mono ((hf.mul_const M).mono' (hf.aestronglyMeasurable.mul
          (hg.comp_sub_left x).aestronglyMeasurable) (.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hf0 t) (hg0 _))]
            exact mul_le_mul_of_nonneg_left (hgM _) (hf0 t)))
          (hf.mul_const M) (fun t ↦ mul_le_mul_of_nonneg_left (hgM _) (hf0 t))
    _ = (∫ t : ℝ, f t ∂volume) * M := integral_mul_const _ _
    _ ≤ If * M := mul_le_mul_of_nonneg_right hIf hM

private lemma memWienerShiftSpace_of_bdd_Icc {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    {M a b : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x : ℝ, |g x| ≤ M)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → g x = 0) : MemWienerShiftSpace (fun x ↦ (g x : ℂ)) := by
  let S : Finset ℤ := Finset.Icc (⌊a⌋ - 1) (⌈b⌉ + 1)
  refine memWienerShiftSpace_iff.mpr ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hg,
    fun k ↦ if k ∈ S then M else 0, fun k ↦ by dsimp only; split_ifs <;> linarith,
    summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp only [hk, ↓reduceIte], fun k x hx ↦ ?_⟩
  simp only [Complex.norm_real, Real.norm_eq_abs]; by_cases hmem : x + (k : ℝ) ∈ Set.Icc a b
  · have hk1 : ⌊a⌋ - 1 ≤ k := by exact_mod_cast (by push_cast; linarith [Int.floor_le a,
      hmem.1, hx.2] : ((⌊a⌋ - 1 : ℤ) : ℝ) < (k : ℝ)).le
    have hk2 : k ≤ ⌈b⌉ + 1 := by exact_mod_cast (by push_cast; linarith [Int.le_ceil b,
      hmem.2, hx.1] : (k : ℝ) ≤ ((⌈b⌉ + 1 : ℤ) : ℝ))
    dsimp only [S]; simp only [Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ↓reduceIte]; exact hbdd (x + k)
  · rw [hsupp _ hmem, abs_zero]; split_ifs <;> linarith

private lemma memLp_two_of_integrable_bdd {g : ℝ → ℝ} (hg : Integrable g volume)
    {M : ℝ} (hbdd : ∀ x : ℝ, ‖g x‖ ≤ M) : MemLp g 2 volume := by
  refine memLp_two_iff_integrable_sq hg.aestronglyMeasurable |>.mpr <| (hg.norm.const_mul M).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self (g x), mul_comm M]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbdd x) (abs_nonneg _)

private lemma tsum_shift_eq_finset_sum_of_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → g y = 0) (x : ℝ) : Summable (fun n : ℤ ↦ g (x - n)) ∧
      (∑' n : ℤ, g (x - n)) = ∑ n ∈ Finset.Icc ⌊x - b⌋ ⌈x - a⌉, g (x - n) := by
  let S : Finset ℤ := Finset.Icc ⌊x - b⌋ ⌈x - a⌉
  have hzero : ∀ n ∉ S, g (x - n) = 0 := fun n hn ↦ hsupp (x - n) fun ⟨h1, h2⟩ ↦ hn <|
    Finset.mem_Icc.mpr ⟨(Int.floor_mono (by linarith)).trans_eq (Int.floor_intCast n),
      (Int.ceil_intCast n).symm.trans_le (Int.ceil_mono (by linarith))⟩
  exact ⟨summable_of_ne_finset_zero hzero, tsum_eq_sum hzero⟩

private lemma integral_exp_mul_real {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.exp (c * t) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have D : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (c * y) / c) (Real.exp (c * t)) t := by
    intro t; rw [← mul_div_cancel_right₀ (Real.exp (c * t)) hc]
    have hm : HasDerivAt (fun y : ℝ ↦ c * y) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact ((Real.hasDerivAt_exp _).comp t hm).div_const c
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun t ↦ (D t).deriv)
    (fun t _ ↦ (D t).differentiableAt) (by fun_prop)]; ring

private lemma eq_zero_of_notMem_Ioo_of_continuous {f : ℝ → ℝ} (hcont : Continuous f) {a b : ℝ}
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0) {x : ℝ} (hx : x ∉ Set.Ioo a b) : f x = 0 := by
  by_cases hIcc : x ∈ Set.Icc a b
  · rcases eq_or_lt_of_le hIcc.1 with ha | h1
    · rw [← ha]; refine tendsto_nhds_unique (hcont.continuousAt.continuousWithinAt (s := Set.Iio a))
        (tendsto_const_nhds.congr' ?_); filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hsupp t fun h ↦ absurd ht (not_lt.mpr h.1)).symm
    · rcases eq_or_lt_of_le hIcc.2 with hb | h2
      · rw [hb]; refine tendsto_nhds_unique (hcont.continuousAt.continuousWithinAt (s := Set.Ioi b))
          (tendsto_const_nhds.congr' ?_); filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hsupp t fun h ↦ absurd ht (not_lt.mpr h.2)).symm
      · exact (hx ⟨h1, h2⟩).elim
  · exact hsupp x hIcc

/-! ### Centered convolution B-splines `PaperLib.Gabor.centeredBSpline` -/

/-- Centered convolution B-spline `B_N` on `ℝ`: `B_0 = 0`, `B_1 = 1_{[-1/2, 1/2]}`, and
`B_{N+1} = B_N ⋆ B_1` for `N ≥ 1`. -/
def centeredBSpline : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => Set.indicator (Set.Icc (-(1 : ℝ) / 2) (1 / 2)) (fun _ ↦ (1 : ℝ))
  | n + 2 => MeasureTheory.convolution (centeredBSpline (n + 1))
      (Set.indicator (Set.Icc (-(1 : ℝ) / 2) (1 / 2)) (fun _ ↦ (1 : ℝ)))
      (ContinuousLinearMap.mul ℝ ℝ) volume
theorem centeredBSpline_zero : centeredBSpline 0 = 0 := by rfl
@[simp, grind =] theorem centeredBSpline_zero_apply (x : ℝ) : centeredBSpline 0 x = 0 := by rfl
theorem centeredBSpline_one : centeredBSpline 1 =
    Set.indicator (Set.Icc (-(1 : ℝ) / 2) (1 / 2)) (fun _ ↦ (1 : ℝ)) := by rfl
@[simp, grind =] theorem centeredBSpline_one_apply (x : ℝ) : centeredBSpline 1 x =
    Set.indicator (Set.Icc (-(1 : ℝ) / 2) (1 / 2)) (fun _ ↦ (1 : ℝ)) x := by rfl
/-- Recursive convolution step `B_{N+1} = B_N ⋆ B_1` for `1 ≤ N`. -/
theorem centeredBSpline_succ {N : ℕ} (hN : 1 ≤ N) :
    centeredBSpline (N + 1) = MeasureTheory.convolution (centeredBSpline N) (centeredBSpline 1)
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
  cases N with | zero => omega | succ n => rw [centeredBSpline_one]; rfl
/-- Every centered B-spline `centeredBSpline N` is Lebesgue integrable on `ℝ`. -/
theorem integrable_centeredBSpline : ∀ N : ℕ, Integrable (centeredBSpline N) volume
  | 0 => by rw [centeredBSpline_zero]; exact integrable_zero _ _ _
  | 1 => by rw [centeredBSpline_one, integrable_indicator_iff measurableSet_Icc]
            exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  | n + 2 => by rw [centeredBSpline_succ (by omega)]; exact (integrable_centeredBSpline
      (n + 1)).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (integrable_centeredBSpline 1)
/-- Sliding-average identity for convolution with `centeredBSpline 1`. -/
theorem convolution_centeredBSpline_one (f : ℝ → ℝ) (x : ℝ) :
    MeasureTheory.convolution f (centeredBSpline 1) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ t in (x - 1 / 2)..(x + 1 / 2), f t := by
  have hint : ∀ t : ℝ, f t * centeredBSpline 1 (x - t) =
      Set.indicator (Set.Icc (x - 1 / 2) (x + 1 / 2)) f t := fun t ↦ by
    rw [centeredBSpline_one_apply]; by_cases ht : t ∈ Set.Icc (x - 1 / 2) (x + 1 / 2)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (s := Set.Icc (-(1 : ℝ) / 2) (1 / 2))
        ⟨by linarith [ht.2], by linarith [ht.1]⟩, mul_one]
    · have hxt : x - t ∉ Set.Icc (-(1 : ℝ) / 2) (1 / 2) := fun ⟨h1, h2⟩ ↦ ht ⟨by linarith,
        by linarith⟩
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hxt, mul_zero]
  simp_rw [MeasureTheory.convolution_mul, hint]
  rw [integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : x - 1 / 2 ≤ x + 1 / 2)]
/-- Sliding-average formula `B_{N+1}(x) = ∫ t in (x - 1/2)..(x + 1/2), B_N(t)` for `1 ≤ N`. -/
theorem centeredBSpline_succ_apply {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    centeredBSpline (N + 1) x = ∫ t in (x - 1 / 2)..(x + 1 / 2), centeredBSpline N t := by
  rw [centeredBSpline_succ hN]
  exact convolution_centeredBSpline_one (centeredBSpline N) x
private lemma support_centeredBSpline_subset : ∀ {N : ℕ}, 1 ≤ N →
    Function.support (centeredBSpline N) ⊆ Set.Icc (-(N : ℝ) / 2) ((N : ℝ) / 2)
  | 0, hN => by omega
  | 1, _ => by
      rw [centeredBSpline_one]; simpa only [Nat.cast_one] using Set.support_indicator_subset
  | n + 2, _ => by
      rw [centeredBSpline_succ (by omega)]
      refine (MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans <|
        (Set.add_subset_add (support_centeredBSpline_subset (by omega))
          (support_centeredBSpline_subset le_rfl)).trans fun x ⟨a, ha, b, hb, h⟩ ↦ ?_
      subst h; push_cast at ha hb ⊢; exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
/-- For `1 ≤ N`, `centeredBSpline N` vanishes outside `[-(N / 2), N / 2]`. -/
theorem centeredBSpline_eq_zero_of_notMem {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∉ Set.Icc (-(N : ℝ) / 2) ((N : ℝ) / 2)) : centeredBSpline N x = 0 :=
  Function.notMem_support.mp fun h ↦ hx (support_centeredBSpline_subset hN h)
/-- Every centered B-spline `centeredBSpline N` has compact support. -/
theorem hasCompactSupport_centeredBSpline : ∀ N : ℕ, HasCompactSupport (centeredBSpline N)
  | 0 => by rw [centeredBSpline_zero]; exact HasCompactSupport.zero
  | n + 1 => HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (support_centeredBSpline_subset (by omega))
/-- Every centered B-spline `centeredBSpline N` is pointwise nonnegative. -/
theorem centeredBSpline_nonneg : ∀ (N : ℕ) (x : ℝ), 0 ≤ centeredBSpline N x
  | 0, x => by rw [centeredBSpline_zero_apply]
  | 1, x => by rw [centeredBSpline_one_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  | n + 2, x => by rw [centeredBSpline_succ (by omega), MeasureTheory.convolution_mul]
                   exact integral_nonneg fun t ↦ mul_nonneg (centeredBSpline_nonneg _ t)
                     (centeredBSpline_nonneg _ _)
/-- For `1 ≤ N`, `centeredBSpline N` has unit integral `∫ x, centeredBSpline N x = 1`. -/
theorem integral_centeredBSpline {N : ℕ} (hN : 1 ≤ N) :
    ∫ x : ℝ, centeredBSpline N x ∂volume = 1 := by
  induction N, hN using Nat.le_induction with
  | base => rw [centeredBSpline_one, integral_indicator measurableSet_Icc, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
            norm_num
  | succ k hk ih =>
      rw [centeredBSpline_succ hk, MeasureTheory.integral_convolution
        (ContinuousLinearMap.mul ℝ ℝ) (integrable_centeredBSpline k)
        (integrable_centeredBSpline 1), ContinuousLinearMap.mul_apply', ih, one_mul,
        centeredBSpline_one, integral_indicator measurableSet_Icc, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
/-- Every centered B-spline `centeredBSpline N` is bounded above by `1`. -/
theorem centeredBSpline_le_one : ∀ (N : ℕ) (x : ℝ), centeredBSpline N x ≤ 1
  | 0, x => by rw [centeredBSpline_zero_apply]; exact zero_le_one
  | 1, x => by rw [centeredBSpline_one_apply]
               exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x
  | n + 2, x => by
      rw [centeredBSpline_succ (by omega)]
      simpa only [mul_one] using convolution_mul_le_of_le (integrable_centeredBSpline (n + 1))
        (centeredBSpline_nonneg _) (integral_centeredBSpline (by omega)).le
        (integrable_centeredBSpline 1) (centeredBSpline_nonneg 1) (centeredBSpline_le_one 1)
        zero_le_one x
/-- Every centered B-spline `centeredBSpline N` is an even function. -/
theorem centeredBSpline_even : ∀ (N : ℕ) (x : ℝ), centeredBSpline N (-x) = centeredBSpline N x
  | 0, x => by simp only [centeredBSpline_zero_apply]
  | 1, x => by simp only [centeredBSpline_one_apply, Set.indicator_apply, Set.mem_Icc]; congr 1
               exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
                 fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  | n + 2, x => by rw [centeredBSpline_succ (by omega)]
                   exact convolution_mul_neg_of_even (centeredBSpline_even _)
                     (centeredBSpline_even 1) x
/-- For `1 ≤ N`, `centeredBSpline N` is strictly positive on `(-(N/2), N/2)`. -/
theorem centeredBSpline_pos_on_Ioo {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(N : ℝ) / 2) ((N : ℝ) / 2)) : 0 < centeredBSpline N x := by
  induction N, hN using Nat.le_induction generalizing x with
  | base => simp only [Nat.cast_one] at hx; rw [centeredBSpline_one_apply, Set.indicator_of_mem
      (s := Set.Icc (-(1 : ℝ) / 2) (1 / 2)) ⟨hx.1.le, hx.2.le⟩]; exact zero_lt_one
  | succ k hk ih =>
      rw [centeredBSpline_succ_apply hk,
        intervalIntegral.integral_of_le (by linarith : x - 1 / 2 ≤ x + 1 / 2)]; push_cast at hx
      have hab' : max (-(k : ℝ) / 2) (x - 1 / 2) < min ((k : ℝ) / 2) (x + 1 / 2) := by
        simp only [lt_min_iff, max_lt_iff]; have : (0 : ℝ) < k := by positivity
        exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
      exact setIntegral_Ioc_pos_of_nonneg_of_pos_on_Ioo (integrable_centeredBSpline k)
        (centeredBSpline_nonneg k) hab' (le_max_right _ _) (min_le_right _ _) fun t ht ↦
          ih (x := t) ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
/-- For `1 ≤ N`, `tsupport (centeredBSpline N) = Set.Icc (-(N / 2)) (N / 2)`. -/
theorem tsupport_centeredBSpline {N : ℕ} (hN : 1 ≤ N) :
    tsupport (centeredBSpline N) = Set.Icc (-(N : ℝ) / 2) ((N : ℝ) / 2) := by
  refine subset_antisymm (closure_minimal (support_centeredBSpline_subset hN) isClosed_Icc) ?_
  have hne : -(N : ℝ) / 2 ≠ (N : ℝ) / 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    linarith
  rw [← closure_Ioo hne]; exact closure_mono fun x hx ↦ (centeredBSpline_pos_on_Ioo hN hx).ne'
/-- For `2 ≤ N`, `centeredBSpline N` is continuous on `ℝ`. -/
theorem continuous_centeredBSpline {N : ℕ} (hN : 2 ≤ N) : Continuous (centeredBSpline N) := by
  cases N with
  | zero => omega
  | succ k =>
      have hk : 1 ≤ k := by omega
      rw [show centeredBSpline (k + 1) = fun x : ℝ ↦ (∫ t in (0 : ℝ)..(x + 1 / 2),
          centeredBSpline k t) - ∫ t in (0 : ℝ)..(x - 1 / 2), centeredBSpline k t from funext
          fun x ↦ by rw [centeredBSpline_succ_apply hk, intervalIntegral.integral_interval_sub_left
            (integrable_centeredBSpline k).intervalIntegrable
            (integrable_centeredBSpline k).intervalIntegrable]]
      have hprim := (integrable_centeredBSpline k).continuous_primitive 0
      exact (hprim.comp (continuous_id.add continuous_const)).sub
        (hprim.comp (continuous_id.sub continuous_const))
/-- Derivative identity `B_{N+1}'(x) = B_N(x + 1/2) - B_N(x - 1/2)` for `2 ≤ N`. -/
theorem hasDerivAt_centeredBSpline_succ {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    HasDerivAt (centeredBSpline (N + 1))
      (centeredBSpline N (x + 1 / 2) - centeredBSpline N (x - 1 / 2)) x := by
  have hcont := continuous_centeredBSpline hN
  have h1 : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..(u + 1 / 2), centeredBSpline N t)
      (centeredBSpline N (x + 1 / 2)) x := by
    have hp := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 (x + 1 / 2))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (x + 1 / 2)))
      hcont.continuousAt
    simpa only [Function.comp_def, id_eq, mul_one] using
      hp.comp x ((hasDerivAt_id x).add_const (1 / 2 : ℝ))
  have h2 : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..(u - 1 / 2), centeredBSpline N t)
      (centeredBSpline N (x - 1 / 2)) x := by
    have hp := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 (x - 1 / 2))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (x - 1 / 2)))
      hcont.continuousAt
    simpa only [Function.comp_def, id_eq, mul_one] using
      hp.comp x ((hasDerivAt_id x).sub_const (1 / 2 : ℝ))
  have heq : centeredBSpline (N + 1) = fun u : ℝ ↦
      (∫ t in (0 : ℝ)..(u + 1 / 2), centeredBSpline N t) -
        ∫ t in (0 : ℝ)..(u - 1 / 2), centeredBSpline N t := funext fun u ↦ by
    rw [centeredBSpline_succ_apply (by omega), intervalIntegral.integral_interval_sub_left
      (integrable_centeredBSpline N).intervalIntegrable
      (integrable_centeredBSpline N).intervalIntegrable]
  rw [heq]; exact h1.sub h2
/-- Pointwise `deriv` formula for `centeredBSpline (N + 1)` when `2 ≤ N`. -/
theorem deriv_centeredBSpline_succ {N : ℕ} (hN : 2 ≤ N) :
    deriv (centeredBSpline (N + 1)) =
      fun x : ℝ ↦ centeredBSpline N (x + 1 / 2) - centeredBSpline N (x - 1 / 2) :=
  funext fun x ↦ (hasDerivAt_centeredBSpline_succ hN x).deriv
/-- Smoothness regularity `centeredBSpline N ∈ C^{N - 2}(ℝ)` for `2 ≤ N`. -/
theorem contDiff_centeredBSpline {N : ℕ} (hN : 2 ≤ N) :
    ContDiff ℝ ((N - 2 : ℕ) : WithTop ℕ∞) (centeredBSpline N) := by
  induction N, hN using Nat.le_induction with
  | base => simpa only [Nat.sub_self, Nat.cast_zero, contDiff_zero] using
      continuous_centeredBSpline le_rfl
  | succ k hk ih =>
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_centeredBSpline_succ hk x).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [deriv_centeredBSpline_succ hk]
      simpa only [Function.comp_def, id_eq] using
        (ih.comp (contDiff_id.add (contDiff_const : ContDiff ℝ _ (fun _ : ℝ ↦ (1 / 2 : ℝ))))).sub
          (ih.comp (contDiff_id.sub (contDiff_const : ContDiff ℝ _ (fun _ : ℝ ↦ (1 / 2 : ℝ)))))
/-- For `2 ≤ N`, `centeredBSpline N` vanishes outside `(-(N / 2), N / 2)`. -/
theorem centeredBSpline_eq_zero_of_notMem_Ioo {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∉ Set.Ioo (-(N : ℝ) / 2) ((N : ℝ) / 2)) : centeredBSpline N x = 0 :=
  eq_zero_of_notMem_Ioo_of_continuous (continuous_centeredBSpline hN)
    (fun _ hy ↦ centeredBSpline_eq_zero_of_notMem (by omega) hy) hx
/-- Every centered B-spline `centeredBSpline N` belongs to `L²(ℝ, ℝ)`. -/
theorem memLp_centeredBSpline_two (N : ℕ) : MemLp (centeredBSpline N) 2 volume :=
  memLp_two_of_integrable_bdd (integrable_centeredBSpline N) fun x ↦ by
    rw [Real.norm_of_nonneg (centeredBSpline_nonneg N x)]; exact centeredBSpline_le_one N x
/-- Every centered B-spline `centeredBSpline N` (complexified) lies in `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_centeredBSpline (N : ℕ) :
    MemWienerShiftSpace (fun x ↦ (centeredBSpline N x : ℂ)) := by
  cases N with
  | zero =>
      exact memWienerShiftSpace_of_bdd_Icc (integrable_centeredBSpline 0).aestronglyMeasurable
        (a := 0) (b := 0) zero_le_one (fun x ↦ by rw [centeredBSpline_zero_apply, abs_zero]
                                                  exact zero_le_one)
        (fun x _ ↦ centeredBSpline_zero_apply x)
  | succ k =>
      exact memWienerShiftSpace_of_bdd_Icc
        (integrable_centeredBSpline (k + 1)).aestronglyMeasurable (a := -((k + 1 : ℕ) : ℝ) / 2)
        (b := ((k + 1 : ℕ) : ℝ) / 2) zero_le_one (fun x ↦ by
          rw [abs_of_nonneg (centeredBSpline_nonneg _ x)]; exact centeredBSpline_le_one _ x)
        (fun x hx ↦ centeredBSpline_eq_zero_of_notMem (by omega) hx)

/-! ### Explicit piecewise formulas for `centeredBSpline 2` and `centeredBSpline 3` -/

/-- Closed-form tent evaluation `centeredBSpline 2 x = max 0 (1 - |x|)`. -/
theorem centeredBSpline_two_eq_max (x : ℝ) : centeredBSpline 2 x = max 0 (1 - |x|) := by
  rw [centeredBSpline_succ_apply le_rfl]; simp_rw [centeredBSpline_one_apply]
  have hind : ∀ a b c d : ℝ, a ≤ b → ∫ t in a..b, Set.indicator (Set.Icc c d)
      (fun _ ↦ (1 : ℝ)) t = max 0 (min b d - max a c) := fun a b c d hab ↦ by
    rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have h1 : Set.Ioo (max a c) (min b d) ⊆ Set.Ioc a b ∩ Set.Icc c d := fun t ⟨ht1, ht2⟩ ↦
      ⟨⟨(le_max_left a c).trans_lt ht1, ht2.le.trans (min_le_left b d)⟩,
        ⟨(le_max_right a c).trans_lt ht1 |>.le, ht2.le.trans (min_le_right b d)⟩⟩
    have h2 : Set.Ioc a b ∩ Set.Icc c d ⊆ Set.Icc (max a c) (min b d) :=
      fun t ⟨⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩ ↦ ⟨max_le ht1.le ht3, le_min ht2 ht4⟩
    rw [le_antisymm ((measure_mono h2).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono h1)), ENNReal.toReal_ofReal', max_comm]
  rw [hind _ _ _ _ (by linarith : x - 1 / 2 ≤ x + 1 / 2)]; rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, show min (x + 1 / 2) (1 / 2) = x + 1 / 2 from min_eq_left (by linarith),
      show max (x - 1 / 2) (-1 / 2) = -1 / 2 from max_eq_right (by linarith)]; ring_nf
  · rw [abs_of_nonneg hx, show min (x + 1 / 2) (1 / 2) = 1 / 2 from min_eq_right (by linarith),
      show max (x - 1 / 2) (-1 / 2) = x - 1 / 2 from max_eq_left (by linarith)]; ring_nf
/-- Explicit piecewise formula for `centeredBSpline 2`. -/
theorem centeredBSpline_two_eq (x : ℝ) : centeredBSpline 2 x =
    if x ∈ Set.Icc (-1 : ℝ) 0 then 1 + x else if x ∈ Set.Icc (0 : ℝ) 1 then 1 - x else 0 := by
  rw [centeredBSpline_two_eq_max]; simp only [Set.mem_Icc]; split_ifs with h1 h2
  · rw [abs_of_nonpos h1.2, max_eq_right (by linarith [h1.1])]; ring
  · rw [abs_of_nonneg h2.1, max_eq_right (by linarith [h2.2])]
  · rw [max_eq_left]; rcases lt_or_ge x 0 with hlt | hge
    · rw [abs_of_nonpos hlt.le]; linarith [show x < -1 by by_contra h; exact h1 ⟨not_lt.mp h,
        hlt.le⟩]
    · rw [abs_of_nonneg hge]; linarith [show 1 < x by by_contra h; exact h2 ⟨hge, not_lt.mp h⟩]
/-- On `[-1, 0]`, `centeredBSpline 2 x = 1 + x`. -/
theorem centeredBSpline_two_eq_of_mem_Icc_neg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    centeredBSpline 2 x = 1 + x := by rw [centeredBSpline_two_eq]; simp only [hx, ↓reduceIte]
/-- On `[0, 1]`, `centeredBSpline 2 x = 1 - x`. -/
theorem centeredBSpline_two_eq_of_mem_Icc_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    centeredBSpline 2 x = 1 - x := by
  rw [centeredBSpline_two_eq]; split_ifs with h1
  · linarith [h1.2, hx.1]
  · rfl
/-- Outside `[-1, 1]`, `centeredBSpline 2 x = 0`. -/
theorem centeredBSpline_two_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    centeredBSpline 2 x = 0 := centeredBSpline_eq_zero_of_notMem (by omega) (by simpa using hx)
private lemma integral_one_add_sub (a b : ℝ) :
    (∫ t in a..b, (1 + t) = (b - a) + (b ^ 2 - a ^ 2) / 2) ∧
      (∫ t in a..b, (1 - t) = (b - a) - (b ^ 2 - a ^ 2) / 2) :=
  ⟨by rw [intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one],
   by rw [intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one]⟩
private lemma centeredBSpline_three_left {x : ℝ} (hx : x ∈ Set.Icc (-3 / 2 : ℝ) (-1 / 2)) :
    centeredBSpline 3 x = (1 / 2) * x ^ 2 + (3 / 2) * x + 9 / 8 := by
  rw [centeredBSpline_succ_apply (by omega)]
  have hi (u v : ℝ) := (integrable_centeredBSpline 2).intervalIntegrable (a := u) (b := v)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-1)) (hi (-1) _)]
  have h0 : ∫ t in (x - 1 / 2)..(-1 : ℝ), centeredBSpline 2 t = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith [hx.2])] at ht; by_cases hteq : t = -1
      · rw [hteq, centeredBSpline_two_eq_of_mem_Icc_neg ⟨le_rfl, by norm_num⟩]; norm_num
      · exact centeredBSpline_two_eq_zero_of_notMem fun h ↦ hteq (le_antisymm ht.2 h.1))
  have h1 : ∫ t in (-1 : ℝ)..(x + 1 / 2), centeredBSpline 2 t =
      ∫ t in (-1 : ℝ)..(x + 1 / 2), (1 + t) := intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith [hx.1])] at ht
    exact centeredBSpline_two_eq_of_mem_Icc_neg ⟨ht.1, by linarith [ht.2, hx.2]⟩
  rw [h0, zero_add, h1, (integral_one_add_sub _ _).1]; ring
/-- Explicit piecewise quadratic formula for `centeredBSpline 3`. -/
theorem centeredBSpline_three_eq (x : ℝ) : centeredBSpline 3 x =
    if x ∈ Set.Icc (-3 / 2 : ℝ) (-1 / 2) then (1 / 2) * x ^ 2 + (3 / 2) * x + 9 / 8
    else if x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then -x ^ 2 + 3 / 4
    else if x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) then (1 / 2) * x ^ 2 - (3 / 2) * x + 9 / 8 else 0 := by
  split_ifs with h1 h2 h3
  · exact centeredBSpline_three_left h1
  · rw [centeredBSpline_succ_apply (by omega)]
    have hi (u v : ℝ) := (integrable_centeredBSpline 2).intervalIntegrable (a := u) (b := v)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _)]
    have hL : ∫ t in (x - 1 / 2)..(0 : ℝ), centeredBSpline 2 t =
        ∫ t in (x - 1 / 2)..(0 : ℝ), (1 + t) := intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith [h2.2])] at ht
      exact centeredBSpline_two_eq_of_mem_Icc_neg ⟨by linarith [ht.1, h2.1], ht.2⟩
    have hR : ∫ t in (0 : ℝ)..(x + 1 / 2), centeredBSpline 2 t =
        ∫ t in (0 : ℝ)..(x + 1 / 2), (1 - t) := intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith [h2.1])] at ht
      exact centeredBSpline_two_eq_of_mem_Icc_pos ⟨ht.1, by linarith [ht.2, h2.2]⟩
    rw [hL, hR, (integral_one_add_sub _ _).1, (integral_one_add_sub _ _).2]; ring
  · rw [← centeredBSpline_even 3 x,
      centeredBSpline_three_left ⟨by linarith [h3.2], by linarith [h3.1]⟩]; ring
  · refine centeredBSpline_eq_zero_of_notMem (by omega) fun hx ↦ ?_; norm_num at hx
    rcases le_or_gt x (-1 / 2) with hle1 | hgt1
    · exact h1 ⟨by linarith [hx.1], hle1⟩
    · rcases le_or_gt x (1 / 2) with hle2 | hgt2
      · exact h2 ⟨hgt1.le, hle2⟩
      · exact h3 ⟨hgt2.le, hx.2⟩

/-! ### Integer-shift partition of unity for centered B-splines -/

/-- Summability of `n ↦ centeredBSpline N (x - n)`. -/
theorem summable_centeredBSpline_int_shift (N : ℕ) (x : ℝ) :
    Summable (fun n : ℤ ↦ centeredBSpline N (x - n)) := by
  cases N with | zero => simp [summable_zero] | succ k => exact (tsum_shift_eq_finset_sum_of_Icc
    (fun _ hy ↦ centeredBSpline_eq_zero_of_notMem (by omega) hy) x).1
/-- Global partition of unity: for `2 ≤ N` and all `x : ℝ`,
`∑' n : ℤ, centeredBSpline N (x - n) = 1`. -/
theorem sum_centeredBSpline_int_shift {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    (∑' n : ℤ, centeredBSpline N (x - n)) = 1 := by
  induction N, hN using Nat.le_induction generalizing x with
  | base =>
      let k : ℤ := ⌊x⌋
      have hsub : ∀ n ∉ ({k, k + 1} : Finset ℤ), centeredBSpline 2 (x - n) = 0 := fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rcases lt_or_gt_of_ne hn.1 with hlt | hgt
        · have : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : n ≤ k - 1)
          rcases eq_or_lt_of_le (by linarith [Int.floor_le x] : 1 ≤ x - n) with heq | hgt1
          · rw [← heq, centeredBSpline_two_eq_of_mem_Icc_pos ⟨zero_le_one, le_rfl⟩]; norm_num
          · exact centeredBSpline_two_eq_zero_of_notMem fun h ↦ absurd h.2 (not_le.mpr hgt1)
        · have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
          exact centeredBSpline_two_eq_zero_of_notMem fun h ↦
            absurd h.1 (not_le.mpr (by linarith [Int.lt_floor_add_one x]))
      rw [tsum_eq_sum hsub, Finset.sum_pair (by omega : k ≠ k + 1)]
      have h0 : x - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le x), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩
      rw [centeredBSpline_two_eq_of_mem_Icc_pos h0, centeredBSpline_two_eq_of_mem_Icc_neg
        (by push_cast; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩)]; push_cast; ring
  | succ m hm ih =>
      let S : Finset ℤ := Finset.Icc ⌊x - 1 / 2 - (m : ℝ) / 2⌋ ⌈x + 1 / 2 + (m : ℝ) / 2⌉
      have hshift : ∀ n : ℤ, centeredBSpline (m + 1) (x - n) =
          ∫ t in (x - 1 / 2)..(x + 1 / 2), centeredBSpline m (t - n) := fun n ↦ by
        rw [centeredBSpline_succ_apply (by omega),
          intervalIntegral.integral_comp_sub_right _ (n : ℝ)]; ring_nf
      have hzero_S : ∀ t ∈ Set.Icc (x - 1 / 2) (x + 1 / 2), ∀ n ∉ S,
          centeredBSpline m (t - n) = 0 := fun t ht n hn ↦
        centeredBSpline_eq_zero_of_notMem (by omega) fun ⟨h1, h2⟩ ↦ hn <| Finset.mem_Icc.mpr
          ⟨(Int.floor_mono (by linarith [ht.1])).trans_eq (Int.floor_intCast n),
            (Int.ceil_intCast n).symm.trans_le (Int.ceil_mono (by linarith [ht.2]))⟩
      have hzero_m1 : ∀ n ∉ S, centeredBSpline (m + 1) (x - n) = 0 := fun n hn ↦ by
        rw [hshift n]; exact intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht; exact hzero_S t ⟨ht.1.le, ht.2⟩ n hn)
      rw [tsum_eq_sum hzero_m1]; simp_rw [hshift]
      rw [← intervalIntegral.integral_finsetSum (f := fun (n : ℤ) (t : ℝ) ↦
          centeredBSpline m (t - n)) fun n _ ↦
            (integrable_centeredBSpline m).comp_sub_right (n : ℝ) |>.intervalIntegrable]
      have hcongr : ∫ t in (x - 1 / 2)..(x + 1 / 2), (∑ n ∈ S, centeredBSpline m (t - n)) =
          ∫ t in (x - 1 / 2)..(x + 1 / 2), (1 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        have hts : (∑' n : ℤ, centeredBSpline m (t - n)) = ∑ n ∈ S, centeredBSpline m (t - n) :=
          tsum_eq_sum (hzero_S t ht)
        rw [← hts, ih t]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
/-- Almost-everywhere partition of unity for `centeredBSpline 1`. -/
theorem ae_sum_centeredBSpline_one_int_shift :
    ∀ᵐ x : ℝ ∂volume, (∑' n : ℤ, centeredBSpline 1 (x - n)) = 1 := by
  filter_upwards [compl_mem_ae_iff.mpr
    ((Set.countable_range (fun k : ℤ ↦ (k : ℝ) + 1 / 2)).measure_zero volume)] with x hx
  have hne : ∀ k : ℤ, x ≠ (k : ℝ) + 1 / 2 := fun k hk ↦ hx ⟨k, hk.symm⟩
  let n₀ : ℤ := ⌊x + 1 / 2⌋
  have hn₀1 : (n₀ : ℝ) < x + 1 / 2 :=
    lt_of_le_of_ne (Int.floor_le _) (fun h ↦ hne (n₀ - 1) (by push_cast; linarith))
  have hn₀2 : x + 1 / 2 < (n₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hzero : ∀ n ≠ n₀, centeredBSpline 1 (x - n) = 0 := fun n hn ↦
    centeredBSpline_eq_zero_of_notMem le_rfl fun ⟨h1, h2⟩ ↦ by
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have : (n : ℝ) ≤ (n₀ : ℝ) - 1 := by exact_mod_cast (by omega : n ≤ n₀ - 1)
        linarith
      · have : (n₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : n₀ + 1 ≤ n)
        linarith
  rw [tsum_eq_single n₀ hzero, centeredBSpline_one_apply, Set.indicator_of_mem]
  exact ⟨by linarith, by linarith⟩
/-- Almost-everywhere periodized square sum `(∑' n : ℤ, centeredBSpline 1 (x - n) ^ 2) = 1`. -/
theorem ae_sum_centeredBSpline_one_sq_shift :
    ∀ᵐ x : ℝ ∂volume, (∑' n : ℤ, centeredBSpline 1 (x - n) ^ 2) = 1 := by
  have hsq : ∀ y : ℝ, centeredBSpline 1 y ^ 2 = centeredBSpline 1 y := fun y ↦ by
    rw [centeredBSpline_one_apply]
    by_cases hy : y ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2)
    · rw [Set.indicator_of_mem hy, one_pow]
    · rw [Set.indicator_of_notMem hy, zero_pow two_ne_zero]
  simpa only [hsq] using ae_sum_centeredBSpline_one_int_shift

/-! ### General exponential B-splines `PaperLib.Gabor.expBox` and `PaperLib.Gabor.expBSplineRaw` -/

/-- Exponential box window `x ↦ exp (c * x) * 1_{[0, 1]}(x)` on `ℝ`. -/
def expBox (c : ℝ) : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.exp (c * x))
theorem expBox_def (c : ℝ) :
    expBox c = Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.exp (c * x)) := by rfl
@[simp, grind =] theorem expBox_apply (c x : ℝ) :
    expBox c x = Set.indicator (Set.Icc (0 : ℝ) 1) (fun t ↦ Real.exp (c * t)) x := by rfl
private lemma expBox_nonneg (c x : ℝ) : 0 ≤ expBox c x := by
  rw [expBox_apply]; exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
private lemma expBox_le (c x : ℝ) : expBox c x ≤ max 1 (Real.exp c) := by
  rw [expBox_apply]; refine Set.indicator_le' (fun t ht ↦ ?_)
    (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) x
  rcases le_total c 0 with hc | hc
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc ht.1)).trans (le_max_left _ _)
  · exact (Real.exp_le_exp.mpr (by nlinarith [ht.2])).trans (le_max_right _ _)
private lemma integrable_expBox (c : ℝ) : Integrable (expBox c) volume := by
  rw [expBox_def, integrable_indicator_iff measurableSet_Icc]
  exact (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc

/-- Non-normalized exponential B-spline `M_a` on `ℝ` built by iterated convolution of
exponential boxes `expBox (a i)`. -/
def expBSplineRaw : ∀ {N : ℕ}, (Fin N → ℝ) → ℝ → ℝ
  | 0, _ => 0
  | 1, a => expBox (a 0)
  | n + 2, a => MeasureTheory.convolution (expBSplineRaw (Fin.init a))
      (expBox (a (Fin.last (n + 1)))) (ContinuousLinearMap.mul ℝ ℝ) volume
theorem expBSplineRaw_zero (a : Fin 0 → ℝ) : expBSplineRaw a = 0 := by rfl
@[simp, grind =] theorem expBSplineRaw_zero_apply (a : Fin 0 → ℝ) (x : ℝ) :
    expBSplineRaw a x = 0 := by rfl
theorem expBSplineRaw_one (a : Fin 1 → ℝ) : expBSplineRaw a = expBox (a 0) := by rfl
@[simp, grind =] theorem expBSplineRaw_one_apply (a : Fin 1 → ℝ) (x : ℝ) :
    expBSplineRaw a x = expBox (a 0) x := by rfl
/-- Recursive convolution step for `expBSplineRaw` when `1 ≤ N`. -/
theorem expBSplineRaw_succ {N : ℕ} (hN : 1 ≤ N) (a : Fin (N + 1) → ℝ) :
    expBSplineRaw a = MeasureTheory.convolution (expBSplineRaw (Fin.init a))
      (expBox (a (Fin.last N))) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  cases N with | zero => omega | succ n => rfl
/-- Sliding-integral identity `(f ⋆ expBox c) x = ∫ t in (x - 1)..x, f t * exp (c * (x - t))`. -/
theorem convolution_expBox (f : ℝ → ℝ) (c x : ℝ) :
    MeasureTheory.convolution f (expBox c) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ t in (x - 1)..x, f t * Real.exp (c * (x - t)) := by
  have hint : ∀ t : ℝ, f t * expBox c (x - t) =
      Set.indicator (Set.Icc (x - 1) x) (fun u ↦ f u * Real.exp (c * (x - u))) t := fun t ↦ by
    rw [expBox_apply]; by_cases ht : t ∈ Set.Icc (x - 1) x
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    · have hxt : x - t ∉ Set.Icc (0 : ℝ) 1 := fun ⟨h1, h2⟩ ↦ ht ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hxt, mul_zero]
  simp_rw [MeasureTheory.convolution_mul, hint]
  rw [integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x)]
/-- Every exponential B-spline `expBSplineRaw a` is Lebesgue integrable on `ℝ`. -/
theorem integrable_expBSplineRaw : ∀ {N : ℕ} (a : Fin N → ℝ), Integrable (expBSplineRaw a) volume
  | 0, a => by rw [expBSplineRaw_zero]; exact integrable_zero _ _ _
  | 1, a => by rw [expBSplineRaw_one]; exact integrable_expBox (a 0)
  | n + 2, a => by rw [expBSplineRaw_succ (by omega)]; exact (integrable_expBSplineRaw
      (Fin.init a)).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (integrable_expBox _)
private lemma support_expBSplineRaw_subset :
    ∀ {N : ℕ}, 1 ≤ N → ∀ (a : Fin N → ℝ), Function.support (expBSplineRaw a) ⊆ Set.Icc (0 : ℝ) N
  | 0, hN, _ => by omega
  | 1, _, a => by rw [expBSplineRaw_one, expBox_def]; simp
  | n + 2, _, a => by
      rw [expBSplineRaw_succ (by omega)]
      have h2 : Function.support (expBox (a (Fin.last (n + 1)))) ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [expBox_def]; exact Set.support_indicator_subset
      refine (MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans <|
        (Set.add_subset_add (support_expBSplineRaw_subset (by omega) (Fin.init a)) h2).trans
          fun x ⟨u, hu, v, hv, h⟩ ↦ ?_
      subst h; push_cast at hu hv ⊢; exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
/-- For `1 ≤ N`, `expBSplineRaw a` vanishes outside `[0, N]`. -/
theorem expBSplineRaw_eq_zero_of_notMem {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) N) : expBSplineRaw a x = 0 :=
  Function.notMem_support.mp fun h ↦ hx (support_expBSplineRaw_subset hN a h)
/-- Every exponential B-spline `expBSplineRaw a` has compact support. -/
theorem hasCompactSupport_expBSplineRaw :
    ∀ {N : ℕ} (a : Fin N → ℝ), HasCompactSupport (expBSplineRaw a)
  | 0, a => by rw [expBSplineRaw_zero]; exact HasCompactSupport.zero
  | n + 1, a => HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (support_expBSplineRaw_subset (by omega) a)
/-- Every exponential B-spline `expBSplineRaw a` is pointwise nonnegative. -/
theorem expBSplineRaw_nonneg : ∀ {N : ℕ} (a : Fin N → ℝ) (x : ℝ), 0 ≤ expBSplineRaw a x
  | 0, a, x => by rw [expBSplineRaw_zero_apply]
  | 1, a, x => by rw [expBSplineRaw_one_apply]; exact expBox_nonneg (a 0) x
  | n + 2, a, x => by rw [expBSplineRaw_succ (by omega), MeasureTheory.convolution_mul]
                      exact integral_nonneg fun t ↦ mul_nonneg (expBSplineRaw_nonneg _ t)
                        (expBox_nonneg _ _)
private lemma expBSplineRaw_bound : ∀ {N : ℕ} (a : Fin N → ℝ),
    (∫ x : ℝ, expBSplineRaw a x ∂volume ≤ ∏ i : Fin N, max 1 (Real.exp (a i))) ∧
      (∀ x : ℝ, expBSplineRaw a x ≤ ∏ i : Fin N, max 1 (Real.exp (a i)))
  | 0, a => ⟨by rw [expBSplineRaw_zero]; simp, fun x ↦ by rw [expBSplineRaw_zero_apply]; simp⟩
  | 1, a => by
      have hi : ∫ x : ℝ, expBox (a 0) x ∂volume ≤ max 1 (Real.exp (a 0)) := by
        calc ∫ x : ℝ, expBox (a 0) x ∂volume
              = ∫ x in Set.Icc (0 : ℝ) 1, expBox (a 0) x ∂volume := by
              rw [← integral_indicator measurableSet_Icc]; congr 1; ext x; rw [expBox_apply]
              by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
          _ ≤ ∫ _ in Set.Icc (0 : ℝ) 1, max 1 (Real.exp (a 0)) ∂volume := setIntegral_mono_on
              (integrable_expBox _).integrableOn (integrableOn_const (by
                rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)) measurableSet_Icc
              (fun x _ ↦ expBox_le _ x)
          _ = max 1 (Real.exp (a 0)) := by rw [setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
      exact ⟨by simpa [expBSplineRaw_one, Fin.prod_univ_one] using hi,
        fun x ↦ by rw [expBSplineRaw_one_apply, Fin.prod_univ_one]; exact expBox_le (a 0) x⟩
  | n + 2, a => by
      have ih := expBSplineRaw_bound (Fin.init a); set c := a (Fin.last (n + 1))
      set M := max 1 (Real.exp c); have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
      have hIc : ∫ t : ℝ, expBox c t ∂volume ≤ M := by
        simpa only [expBSplineRaw_one, Fin.prod_univ_one, Matrix.cons_val_zero] using
          (expBSplineRaw_bound ![c]).1
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [expBSplineRaw_succ (by omega), MeasureTheory.integral_convolution
          (ContinuousLinearMap.mul ℝ ℝ) (integrable_expBSplineRaw _) (integrable_expBox _),
          ContinuousLinearMap.mul_apply', Fin.prod_univ_castSucc]
        exact mul_le_mul ih.1 hIc (integral_nonneg fun t ↦ expBox_nonneg _ t)
          (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _))
      · rw [expBSplineRaw_succ (by omega), Fin.prod_univ_castSucc]
        exact convolution_mul_le_of_le (integrable_expBSplineRaw _) (expBSplineRaw_nonneg _) ih.1
          (integrable_expBox c) (expBox_nonneg c) (expBox_le c) hM x
/-- Pointwise upper bound `expBSplineRaw a x ≤ ∏ i, max 1 (Real.exp (a i))`. -/
theorem expBSplineRaw_le {N : ℕ} (a : Fin N → ℝ) (x : ℝ) :
    expBSplineRaw a x ≤ ∏ i : Fin N, max 1 (Real.exp (a i)) := (expBSplineRaw_bound a).2 x
private lemma integrable_mul_exp_of_support_Icc {f : ℝ → ℝ} (hf : Integrable f volume) {b : ℝ}
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) b → f t = 0) (c : ℝ) :
    Integrable (fun t : ℝ ↦ f t * Real.exp (c * t)) volume := by
  refine (hf.norm.const_mul (max 1 (Real.exp (c * b)))).mono' (hf.aestronglyMeasurable.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc (0 : ℝ) b
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (max 1 (Real.exp (c * b)))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total c 0 with hc | hc
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc ht.1)).trans
        (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)).trans (le_max_right _ _)
  · rw [hsupp t ht, zero_mul, norm_zero]; positivity
/-- For `1 ≤ N`, `expBSplineRaw a` is strictly positive on `(0, N)`. -/
theorem expBSplineRaw_pos_on_Ioo {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) N) : 0 < expBSplineRaw a x := by
  induction N, hN using Nat.le_induction generalizing x with
  | base => simp only [Nat.cast_one] at hx; rw [expBSplineRaw_one_apply, expBox_apply,
      Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hx.1.le, hx.2.le⟩]; exact Real.exp_pos _
  | succ k hk ih =>
      rw [expBSplineRaw_succ hk, convolution_expBox,
        intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x)]; push_cast at hx
      have hab' : max 0 (x - 1) < min (k : ℝ) x := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨by positivity, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
      have hint : Integrable (fun t ↦ expBSplineRaw (Fin.init a) t *
          Real.exp (a (Fin.last k) * (x - t))) volume := by
        have h1 := integrable_mul_exp_of_support_Icc (integrable_expBSplineRaw (Fin.init a))
          (fun _ hy ↦ expBSplineRaw_eq_zero_of_notMem hk (Fin.init a) hy) (-a (Fin.last k))
        refine (h1.const_mul (Real.exp (a (Fin.last k) * x))).congr (.of_forall fun t ↦ ?_)
        dsimp only; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      exact setIntegral_Ioc_pos_of_nonneg_of_pos_on_Ioo hint
        (fun t ↦ mul_nonneg (expBSplineRaw_nonneg _ t) (Real.exp_pos _).le)
        hab' (le_max_right _ _) (min_le_right _ _) fun t ht ↦ mul_pos
          (ih (Fin.init a) ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩)
          (Real.exp_pos _)
/-- For `1 ≤ N`, `tsupport (expBSplineRaw a) = Set.Icc 0 N`. -/
theorem tsupport_expBSplineRaw {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) :
    tsupport (expBSplineRaw a) = Set.Icc (0 : ℝ) N := by
  refine subset_antisymm (closure_minimal (support_expBSplineRaw_subset hN a) isClosed_Icc) ?_
  rw [← closure_Ioo (by exact_mod_cast hN : (0 : ℝ) < N).ne]
  exact closure_mono fun x hx ↦ (expBSplineRaw_pos_on_Ioo hN a hx).ne'
/-- For `2 ≤ N`, `expBSplineRaw a` is continuous on `ℝ`. -/
theorem continuous_expBSplineRaw {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℝ) :
    Continuous (expBSplineRaw a) := by
  cases N with
  | zero => omega
  | succ k =>
      have hk : 1 ≤ k := by omega
      let c := a (Fin.last k); let g : ℝ → ℝ := fun t ↦ expBSplineRaw (Fin.init a) t *
        Real.exp (-c * t)
      have hg : Integrable g volume := integrable_mul_exp_of_support_Icc
        (integrable_expBSplineRaw (Fin.init a))
        (fun _ hy ↦ expBSplineRaw_eq_zero_of_notMem hk (Fin.init a) hy) (-c)
      rw [show expBSplineRaw a = fun x : ℝ ↦ Real.exp (c * x) * ((∫ t in (0 : ℝ)..x, g t) -
          ∫ t in (0 : ℝ)..(x - 1), g t) from funext fun x ↦ by
        rw [expBSplineRaw_succ hk, convolution_expBox, intervalIntegral.integral_interval_sub_left
          hg.intervalIntegrable hg.intervalIntegrable, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only [g]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
      have hprim := hg.continuous_primitive 0
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hprim.sub (hprim.comp (continuous_id.sub continuous_const)))
/-- For `2 ≤ N`, `expBSplineRaw a` vanishes outside `(0, N)`. -/
theorem expBSplineRaw_eq_zero_of_notMem_Ioo {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℝ) {x : ℝ}
    (hx : x ∉ Set.Ioo (0 : ℝ) N) : expBSplineRaw a x = 0 :=
  eq_zero_of_notMem_Ioo_of_continuous (continuous_expBSplineRaw hN a)
    (fun _ hy ↦ expBSplineRaw_eq_zero_of_notMem (by omega) a hy) hx
/-- Every exponential B-spline `expBSplineRaw a` belongs to `L²(ℝ, ℝ)`. -/
theorem memLp_expBSplineRaw_two {N : ℕ} (a : Fin N → ℝ) : MemLp (expBSplineRaw a) 2 volume :=
  memLp_two_of_integrable_bdd (integrable_expBSplineRaw a) fun x ↦ by
    rw [Real.norm_of_nonneg (expBSplineRaw_nonneg a x)]; exact expBSplineRaw_le a x
/-- Every exponential B-spline `expBSplineRaw a` (complexified) lies in `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_expBSplineRaw {N : ℕ} (a : Fin N → ℝ) :
    MemWienerShiftSpace (fun x ↦ (expBSplineRaw a x : ℂ)) := by
  cases N with
  | zero =>
      exact memWienerShiftSpace_of_bdd_Icc (integrable_expBSplineRaw a).aestronglyMeasurable
        (a := 0) (b := 0) zero_le_one
        (fun x ↦ by rw [expBSplineRaw_zero_apply, abs_zero]; exact zero_le_one)
        (fun x _ ↦ expBSplineRaw_zero_apply a x)
  | succ k =>
      exact memWienerShiftSpace_of_bdd_Icc
        (integrable_expBSplineRaw a).aestronglyMeasurable (a := 0) (b := ((k + 1 : ℕ) : ℝ))
        (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _))
        (fun x ↦ by rw [abs_of_nonneg (expBSplineRaw_nonneg a x)]; exact expBSplineRaw_le a x)
        (fun x hx ↦ expBSplineRaw_eq_zero_of_notMem (by omega) a hx)
private lemma convolution_expBox_swap {f : ℝ → ℝ} (hf : Integrable f volume) (c₁ c₂ : ℝ) :
    MeasureTheory.convolution (MeasureTheory.convolution f (expBox c₁)
        (ContinuousLinearMap.mul ℝ ℝ) volume) (expBox c₂) (ContinuousLinearMap.mul ℝ ℝ) volume =
      MeasureTheory.convolution (MeasureTheory.convolution f (expBox c₂)
        (ContinuousLinearMap.mul ℝ ℝ) volume) (expBox c₁) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hexpBox_meas : ∀ c : ℝ, Measurable (expBox c) := fun c ↦
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).indicator
      measurableSet_Icc
  have hassoc : ∀ (d₁ d₂ x : ℝ),
      MeasureTheory.convolution (MeasureTheory.convolution f (expBox d₁)
          (ContinuousLinearMap.mul ℝ ℝ) volume) (expBox d₂) (ContinuousLinearMap.mul ℝ ℝ) volume x =
        MeasureTheory.convolution f (MeasureTheory.convolution (expBox d₁) (expBox d₂)
          (ContinuousLinearMap.mul ℝ ℝ) volume) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    intro d₁ d₂ x
    let M₂ := max 1 (Real.exp d₂)
    have hM₂ : 0 ≤ M₂ := zero_le_one.trans (le_max_left _ _)
    have hF_meas : AEStronglyMeasurable
        (Function.uncurry fun t y : ℝ ↦ f t * expBox d₁ (y - t) * expBox d₂ (x - y))
        (volume.prod volume) :=
      ((hf.aestronglyMeasurable.comp_fst.mul
        ((hexpBox_meas d₁).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable).mul
        ((hexpBox_meas d₂).comp (measurable_const.sub measurable_snd)).aestronglyMeasurable)
    have h_le : ∀ t y : ℝ,
        ‖f t * expBox d₁ (y - t) * expBox d₂ (x - y)‖ ≤ (‖f t‖ * M₂) * expBox d₁ (y - t) :=
      fun t y ↦ by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (expBox_nonneg d₂ _),
          Real.norm_of_nonneg (expBox_nonneg d₁ _), mul_assoc ‖f t‖ M₂, mul_comm M₂, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (expBox_le d₂ _) (mul_nonneg (norm_nonneg _)
          (expBox_nonneg d₁ _))
    have hF_row : ∀ t : ℝ, Integrable (fun y : ℝ ↦ f t * expBox d₁ (y - t) * expBox d₂ (x - y))
        volume := fun t ↦ by
      refine (((integrable_expBox d₁).comp_sub_right t).const_mul (‖f t‖ * M₂)).mono' ?_
        (.of_forall (h_le t))
      exact ((measurable_const.mul ((hexpBox_meas d₁).comp (measurable_sub_const t))).mul
        ((hexpBox_meas d₂).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    have hF_col : Integrable (fun t : ℝ ↦ ∫ y : ℝ, ‖f t * expBox d₁ (y - t) * expBox d₂ (x - y)‖
        ∂volume) volume := by
      let I₁ := ∫ u : ℝ, expBox d₁ u ∂volume
      refine (hf.norm.const_mul (M₂ * I₁)).mono'
        (AEStronglyMeasurable.integral_prod_right' hF_meas.norm) (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ y : ℝ, ‖f t * expBox d₁ (y - t) * expBox d₂ (x - y)‖ ∂volume
            ≤ ∫ y : ℝ, (‖f t‖ * M₂) * expBox d₁ (y - t) ∂volume :=
              integral_mono (hF_row t).norm (((integrable_expBox d₁).comp_sub_right t).const_mul _)
                (h_le t)
        _ = (‖f t‖ * M₂) * ∫ y : ℝ, expBox d₁ (y - t) ∂volume := integral_const_mul _ _
        _ = (M₂ * I₁) * ‖f t‖ := by rw [integral_sub_right_eq_self (expBox d₁) t]; ring
    have hF_int : Integrable
        (Function.uncurry fun t y : ℝ ↦ f t * expBox d₁ (y - t) * expBox d₂ (x - y))
        (volume.prod volume) :=
      (integrable_prod_iff hF_meas).mpr ⟨.of_forall hF_row, hF_col⟩
    simp_rw [MeasureTheory.convolution_mul]
    calc ∫ y : ℝ, (∫ t : ℝ, f t * expBox d₁ (y - t) ∂volume) * expBox d₂ (x - y) ∂volume
          = ∫ y : ℝ, ∫ t : ℝ, f t * expBox d₁ (y - t) * expBox d₂ (x - y) ∂volume :=
            integral_congr_ae (.of_forall fun y ↦ (integral_mul_const _ _).symm)
        _ = ∫ t : ℝ, ∫ y : ℝ, f t * expBox d₁ (y - t) * expBox d₂ (x - y) ∂volume :=
            (integral_integral_swap hF_int).symm
        _ = ∫ t : ℝ, f t * ∫ y : ℝ, expBox d₁ (y - t) * expBox d₂ (x - y) ∂volume := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            simp_rw [mul_assoc]; exact integral_const_mul _ _
        _ = ∫ t : ℝ, f t * ∫ u : ℝ, expBox d₁ u * expBox d₂ (x - t - u) ∂volume := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            dsimp only; congr 1
            rw [← integral_add_right_eq_self (fun y ↦ expBox d₁ (y - t) * expBox d₂ (x - y)) t]
            refine integral_congr_ae (.of_forall fun u ↦ ?_)
            dsimp only; rw [add_sub_cancel_right]; ring_nf
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
    exact mul_comm y x
  ext x; rw [hassoc c₁ c₂ x, hassoc c₂ c₁ x,
    MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℝ ℝ) hflip (f := expBox c₁)
      (f' := expBox c₂)]
/-- Permutation invariance of `expBSplineRaw`. -/
theorem expBSplineRaw_comp_equiv :
    ∀ {N : ℕ} (a : Fin N → ℝ) (σ : Equiv.Perm (Fin N)), expBSplineRaw (a ∘ σ) = expBSplineRaw a
  | 0, a, σ => by rw [show a ∘ σ = a from funext fun i ↦ Fin.elim0 i]
  | 1, a, σ => by rw [show a ∘ σ = a from funext fun i ↦ by
      rw [Fin.eq_zero i, Function.comp_apply, Fin.eq_zero (σ 0)]]
  | n + 2, a, σ => by
      let last : Fin (n + 2) := Fin.last (n + 1); let prev : Fin (n + 2) := (Fin.last n).castSucc
      have hfix : ∀ (b : Fin (n + 2) → ℝ) (π : Equiv.Perm (Fin (n + 2))),
          π last = last → expBSplineRaw (b ∘ π) = expBSplineRaw b := fun b π hπ ↦ by
        let π' : Equiv.Perm (Fin (n + 1)) :=
          { toFun := fun i ↦ (π i.castSucc).castPred
              (fun h ↦ Fin.castSucc_ne_last i (π.injective (h.trans hπ.symm)))
            invFun := fun i ↦ (π.symm i.castSucc).castPred (fun h ↦ by
              have h1 := congrArg π h; rw [π.apply_symm_apply, hπ] at h1
              exact Fin.castSucc_ne_last i h1)
            left_inv := fun i ↦ by ext; simp
            right_inv := fun i ↦ by ext; simp }
        conv_lhs => rw [expBSplineRaw_succ (by omega)]
        conv_rhs => rw [expBSplineRaw_succ (by omega)]
        rw [show Fin.init (b ∘ π) = (Fin.init b) ∘ π' from funext fun i ↦ by simp [Fin.init, π'],
          expBSplineRaw_comp_equiv (Fin.init b) π']; simp [last, hπ]
      let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap prev last
      have hswap : ∀ b : Fin (n + 2) → ℝ, expBSplineRaw (b ∘ τ) = expBSplineRaw b := fun b ↦ by
        cases n with
        | zero =>
            have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
              apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
              exact mul_comm y x
            rw [expBSplineRaw_succ le_rfl, expBSplineRaw_succ le_rfl, expBSplineRaw_one,
              expBSplineRaw_one]
            simpa [Fin.init, τ, prev, last] using MeasureTheory.convolution_symm
              (ContinuousLinearMap.mul ℝ ℝ) hflip (f := expBox (b 1)) (f' := expBox (b 0))
        | succ m =>
            conv_lhs => rw [expBSplineRaw_succ (by omega), expBSplineRaw_succ (by omega)]
            conv_rhs => rw [expBSplineRaw_succ (by omega), expBSplineRaw_succ (by omega)]
            have hinit2 : Fin.init (Fin.init (b ∘ τ)) = Fin.init (Fin.init b) := funext fun i ↦ by
              have hne1 : i.castSucc.castSucc ≠ prev := Fin.ne_of_lt <| Fin.lt_def.mpr (by
                simp only [prev, Fin.val_castSucc, Fin.val_last]; omega)
              have hne2 : i.castSucc.castSucc ≠ last := Fin.ne_of_lt <| Fin.lt_def.mpr (by
                simp only [last, Fin.val_castSucc, Fin.val_last]; omega)
              simp [Fin.init, τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            rw [hinit2, show Fin.init (b ∘ τ) (Fin.last (m + 1)) = b (Fin.last (m + 2)) by
                simp [Fin.init, τ, prev, last], show (b ∘ τ) (Fin.last (m + 2)) =
                b ((Fin.last (m + 1)).castSucc) by simp [τ, prev, last],
              show Fin.init b (Fin.last (m + 1)) = b ((Fin.last (m + 1)).castSucc) from rfl]
            exact convolution_expBox_swap (integrable_expBSplineRaw (Fin.init (Fin.init b))) _ _
      by_cases hσ : σ last = last
      · exact hfix a σ hσ
      · let ρ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (σ.symm last) prev
        have hρ : ρ last = last := Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hσ (by simpa using congrArg σ h)) (Fin.castSucc_ne_last (Fin.last n)).symm
        let π : Equiv.Perm (Fin (n + 2)) := σ * ρ * τ
        have hπ : π last = last := by simp [π, Equiv.Perm.mul_apply, τ, ρ, prev, last]
        have hcomp : a ∘ σ = ((a ∘ π) ∘ τ) ∘ ρ := by ext i; simp [π, τ, ρ]
        rw [hcomp, hfix _ ρ hρ, hswap, hfix a π hπ]

/-! ### Christensen--Massopust closed-form formula (`2 ≤ N`, `Function.Injective a`) -/

private def expWeight {N : ℕ} (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (1 / (a i - a j))
private def expGreen {N : ℕ} (a : Fin N → ℝ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ ∑ i : Fin N, expWeight a i * Real.exp (a i * t)) x
private lemma expGreen_of_nonneg {N : ℕ} (a : Fin N → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    expGreen a x = ∑ i : Fin N, expWeight a i * Real.exp (a i * x) := by
  rw [expGreen, Set.indicator_of_mem hx]
private lemma expGreen_of_neg {N : ℕ} (a : Fin N → ℝ) {x : ℝ} (hx : x < 0) :
    expGreen a x = 0 := by rw [expGreen, Set.indicator_of_notMem (not_le.mpr hx)]
private lemma intervalIntegrable_expGreen_shift_mul {N : ℕ} (b : Fin N → ℝ) (d c x u v : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ expGreen b (t - d) * Real.exp (c * (x - t))) volume u v := by
  have heq : (fun t : ℝ ↦ expGreen b (t - d) * Real.exp (c * (x - t))) = Set.indicator (Set.Ici d)
      (fun t : ℝ ↦ (∑ i : Fin N, expWeight b i * Real.exp (b i * (t - d))) *
        Real.exp (c * (x - t))) := by
    ext t; by_cases ht : d ≤ t
    · rw [Set.indicator_of_mem ht, expGreen_of_nonneg b (sub_nonneg.mpr ht)]
    · rw [Set.indicator_of_notMem ht, expGreen_of_neg b (sub_neg.mpr (not_le.mp ht)), zero_mul]
  rw [heq]; have hc : Continuous (fun t : ℝ ↦ (∑ i : Fin N, expWeight b i *
      Real.exp (b i * (t - d))) * Real.exp (c * (x - t))) := by fun_prop
  exact ⟨(hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Ici,
    (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici⟩
private lemma sum_expWeight_eq_zero {N : ℕ} (hN : 2 ≤ N) {a : Fin N → ℝ}
    (ha : Function.Injective a) : (∑ i : Fin N, expWeight a i) = 0 := by
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin N)), Lagrange.basis Finset.univ a i = 1 :=
    Lagrange.sum_basis ha.injOn ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ (Polynomial.lcoeff ℝ (N - 1)) p) hsum
  simp_rw [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_one] at hcoeff
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hcoeff
  rw [← hcoeff]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg : (Lagrange.basis Finset.univ a i).natDegree = N - 1 := by
    rw [Lagrange.natDegree_basis ha.injOn (Finset.mem_univ i), Finset.card_fin]
  rw [← hdeg, ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis ha.injOn (Finset.mem_univ i)]
  simp only [expWeight, one_div, Finset.prod_inv_distrib]
private lemma expGreen_zero_of_two_le {N : ℕ} (hN : 2 ≤ N) {a : Fin N → ℝ}
    (ha : Function.Injective a) : expGreen a 0 = 0 := by
  rw [expGreen_of_nonneg a le_rfl]; simp only [mul_zero, Real.exp_zero, mul_one]
  exact sum_expWeight_eq_zero hN ha
private lemma expWeight_snoc_castSucc {N : ℕ} (b : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    expWeight (Fin.snoc b c) i.castSucc = expWeight b i * (1 / (b i - c)) := by
  have her : Finset.univ.erase i.castSucc =
      insert (Fin.last N) ((Finset.univ.erase i).map Fin.castSuccEmb) := by
    ext j; refine Fin.lastCases ?_ ?_ j
    · simp [Fin.ne_of_gt (Fin.castSucc_lt_last i)]
    · intro k; simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
  rw [expWeight, her, Finset.prod_insert (by simp [Fin.castSucc_ne_last]), Finset.prod_map,
    Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp [Fin.snoc_castSucc]
private lemma convolution_expGreen_expBox {N : ℕ} (hN : 1 ≤ N) {b : Fin N → ℝ} {c : ℝ}
    (ha : Function.Injective (Fin.snoc b c)) (x : ℝ) :
    MeasureTheory.convolution (expGreen b) (expBox c) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      expGreen (Fin.snoc b c) x - Real.exp c * expGreen (Fin.snoc b c) (x - 1) := by
  let a : Fin (N + 1) → ℝ := Fin.snoc b c
  have hbc : ∀ i : Fin N, b i - c ≠ 0 := fun i ↦ sub_ne_zero.mpr <| by
    have hne : a i.castSucc ≠ a (Fin.last N) := ha.ne (Fin.castSucc_ne_last i)
    simpa only [a, Fin.snoc_castSucc, Fin.snoc_last] using hne
  have hsum_w : (∑ i : Fin N, expWeight a i.castSucc) = -expWeight a (Fin.last N) := by
    have h0 := sum_expWeight_eq_zero (by omega : 2 ≤ N + 1) ha
    rw [Fin.sum_univ_castSucc] at h0; linarith
  have hsplit : ∀ y : ℝ, 0 ≤ y → expGreen a y =
      (∑ i : Fin N, expWeight a i.castSucc * Real.exp (b i * y)) +
        expWeight a (Fin.last N) * Real.exp (c * y) := fun y hy ↦ by
    rw [expGreen_of_nonneg a hy, Fin.sum_univ_castSucc]
    simp only [a, Fin.snoc_castSucc, Fin.snoc_last]
  have hint0 : ∀ u v : ℝ, u ≤ v → v ≤ 0 →
      ∫ t in u..v, expGreen b t * Real.exp (c * (x - t)) = 0 := fun u v huv hv0 ↦ by
    rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [expGreen_of_neg b (ht.2.trans_le hv0), zero_mul]
  have hint_pos : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      ∫ t in u..v, expGreen b t * Real.exp (c * (x - t)) = ∑ i : Fin N, expWeight a i.castSucc *
        (Real.exp (b i * v + c * (x - v)) - Real.exp (b i * u + c * (x - u))) := fun u v hu huv ↦ by
    have hcongr : ∫ t in u..v, expGreen b t * Real.exp (c * (x - t)) = ∫ t in u..v, ∑ i : Fin N,
        (expWeight b i * Real.exp (c * x)) * Real.exp ((b i - c) * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le huv] at ht; rw [expGreen_of_nonneg b (hu.trans ht.1), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc (expWeight b i), ← Real.exp_add, mul_assoc (expWeight b i), ← Real.exp_add]
        congr 2; ring
    rw [hcongr, intervalIntegral.integral_finsetSum fun i _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
      (expWeight b i * Real.exp (c * x)) * Real.exp ((b i - c) * t)).intervalIntegrable u v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_real (hbc i),
      expWeight_snoc_castSucc b c i, show Real.exp (b i * v + c * (x - v)) =
        Real.exp (c * x) * Real.exp ((b i - c) * v) by rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (b i * u + c * (x - u)) = Real.exp (c * x) * Real.exp ((b i - c) * u) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  rw [convolution_expBox]; rcases le_or_gt x 0 with hx0 | hx0
  · rw [hint0 (x - 1) x (by linarith) hx0]; rcases eq_or_lt_of_le hx0 with rfl | hlt
    · rw [expGreen_zero_of_two_le (by omega) ha, expGreen_of_neg a (by norm_num),
        mul_zero, sub_zero]
    · rw [expGreen_of_neg a hlt, expGreen_of_neg a (by linarith), mul_zero, sub_zero]
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (by simpa only [sub_zero] using intervalIntegrable_expGreen_shift_mul b 0 c x (x - 1) 0)
        (by simpa only [sub_zero] using intervalIntegrable_expGreen_shift_mul b 0 c x 0 x),
        hint0 (x - 1) 0 (by linarith) le_rfl, zero_add, hint_pos 0 x le_rfl hx0.le, hsplit x hx0.le]
      have hx1_zero : expGreen a (x - 1) = 0 := by
        rcases eq_or_lt_of_le hx1 with rfl | hlt1
        · simpa using expGreen_zero_of_two_le (by omega) ha
        · exact expGreen_of_neg a (by linarith)
      rw [hx1_zero, mul_zero, sub_zero]; simp only [sub_self, mul_zero, sub_zero, add_zero,
        zero_add, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_w]; ring
    · rw [hint_pos (x - 1) x (by linarith) (by linarith), hsplit x (by linarith),
        hsplit (x - 1) (by linarith)]
      have hlast : expWeight a (Fin.last N) * Real.exp (c * x) -
          Real.exp c * (expWeight a (Fin.last N) * Real.exp (c * (x - 1))) = 0 := by
        rw [show c * x = c + c * (x - 1) by ring, Real.exp_add]; ring
      have hsub : ∀ i : Fin N, expWeight a i.castSucc * (Real.exp (b i * x + c * (x - x)) -
            Real.exp (b i * (x - 1) + c * (x - (x - 1)))) = expWeight a i.castSucc *
            Real.exp (b i * x) - Real.exp c * (expWeight a i.castSucc *
            Real.exp (b i * (x - 1))) := fun i ↦ by
        rw [sub_self, mul_zero, add_zero, show x - (x - 1) = 1 by ring, mul_one, Real.exp_add]
        ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
private def finsetSnocEquiv (N : ℕ) :
    Finset (Fin N) ⊕ Finset (Fin N) ≃ Finset (Fin (N + 1)) where
  toFun
    | Sum.inl S => S.map Fin.castSuccEmb
    | Sum.inr S => insert (Fin.last N) (S.map Fin.castSuccEmb)
  invFun T :=
    let S := Finset.univ.filter (fun i : Fin N ↦ i.castSucc ∈ T)
    if Fin.last N ∈ T then Sum.inr S else Sum.inl S
  left_inv
    | Sum.inl S => by simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
    | Sum.inr S => by simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
  right_inv T := by dsimp only; split_ifs with hin <;> ext j <;> refine Fin.lastCases ?_ ?_ j <;>
    simp [hin, Fin.castSucc_ne_last, Fin.castSucc_inj]
private lemma expGreen_shift_conv_expBox {N : ℕ} (hN : 1 ≤ N) {b : Fin N → ℝ} {c : ℝ}
    (ha : Function.Injective (Fin.snoc b c)) (d x : ℝ) :
    ∫ t in (x - 1)..x, expGreen b (t - d) * Real.exp (c * (x - t)) =
      expGreen (Fin.snoc b c) (x - d) - Real.exp c * expGreen (Fin.snoc b c) (x - (d + 1)) := by
  rw [show ∫ t in (x - 1)..x, expGreen b (t - d) * Real.exp (c * (x - t)) =
      ∫ t in (x - 1)..x, expGreen b (t - d) * Real.exp (c * (x - d - (t - d))) from
      intervalIntegral.integral_congr fun t _ ↦ by ring_nf,
    intervalIntegral.integral_comp_sub_right (fun t ↦ expGreen b t * Real.exp (c * (x - d - t))) d,
    show x - 1 - d = (x - d) - 1 by ring, ← convolution_expBox (expGreen b) c (x - d),
    convolution_expGreen_expBox hN ha (x - d)]; ring_nf
private lemma expBSplineRaw_eq_sum_expGreen :
    ∀ {N : ℕ}, 2 ≤ N → ∀ {a : Fin N → ℝ}, Function.Injective a → ∀ x : ℝ,
      expBSplineRaw a x = ∑ S : Finset (Fin N),
        (-1 : ℝ) ^ S.card * (∏ j ∈ S, Real.exp (a j)) * expGreen a (x - S.card)
  | 0, hN, _, _, _ | 1, hN, _, _, _ => by omega
  | 2, _, a, ha, x => by
      let b := Fin.init a; let c := a (Fin.last 1)
      have ha_snoc : Fin.snoc b c = a := Fin.snoc_init_self a
      have ha' : Function.Injective (Fin.snoc b c) := ha_snoc.symm ▸ ha
      have hae : expBox (b 0) =ᵐ[volume]
          fun t : ℝ ↦ expGreen b t - Real.exp (b 0) * expGreen b (t - 1) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht
        have hne : t ≠ 1 := fun h ↦ ht h; rcases lt_or_ge t 0 with ht0 | ht0
        · have hnot : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ absurd h.1 (not_le.mpr ht0)
          rw [expBox_apply, Set.indicator_of_notMem hnot, expGreen_of_neg b ht0,
            expGreen_of_neg b (by linarith), mul_zero, sub_zero]
        · rcases lt_or_gt_of_ne hne with ht1 | ht1
          · rw [expBox_apply, Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨ht0, ht1.le⟩,
              expGreen_of_nonneg b ht0, expGreen_of_neg b (by linarith)]; simp [expWeight]
          · have hnot : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ absurd h.2 (not_le.mpr ht1)
            rw [expBox_apply, Set.indicator_of_notMem hnot, expGreen_of_nonneg b ht0,
              expGreen_of_nonneg b (by linarith)]
            simp_rw [Fin.sum_univ_one]
            have he : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
            simp_rw [expWeight, he, Finset.prod_empty, one_mul]
            rw [show b 0 * t = b 0 + b 0 * (t - 1) by ring, Real.exp_add, sub_self]
      have hconv := congrFun (MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ) hae
        (ae_eq_refl (expBox c))) x
      rw [expBSplineRaw_succ le_rfl, expBSplineRaw_one]
      change MeasureTheory.convolution (expBox (b 0)) (expBox c) _ volume x = _
      rw [hconv, convolution_expBox]
      have heq1 : ∫ t in (x - 1)..x,
          (expGreen b t - Real.exp (b 0) * expGreen b (t - 1)) * Real.exp (c * (x - t)) =
          (∫ t in (x - 1)..x, expGreen b (t - 0) * Real.exp (c * (x - t))) -
            Real.exp (b 0) * ∫ t in (x - 1)..x, expGreen b (t - 1) * Real.exp (c * (x - t)) := by
        simp_rw [sub_mul, sub_zero]; rw [intervalIntegral.integral_sub
          (by simpa only [sub_zero] using intervalIntegrable_expGreen_shift_mul b 0 c x (x - 1) x)
          (by simpa only [← mul_assoc] using
            (intervalIntegrable_expGreen_shift_mul b 1 c x (x - 1) x).const_mul (Real.exp (b 0))),
          ← intervalIntegral.integral_const_mul]; congr 2; ext t; ring
      rw [heq1, expGreen_shift_conv_expBox le_rfl ha' 0 x,
        expGreen_shift_conv_expBox le_rfl ha' 1 x, ha_snoc]
      have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, one_mul, Nat.cast_zero,
        sub_zero, Finset.card_singleton, pow_one, Finset.prod_singleton, Nat.cast_one,
        Finset.card_insert_of_notMem (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
        Finset.prod_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
      rw [show b 0 = a 0 from rfl, show c = a 1 from rfl]; push_cast
      simp only [zero_add, one_add_one_eq_two]; ring
  | k + 3, _, a, ha, x => by
      let b := Fin.init a; let c := a (Fin.last (k + 2))
      have ha_snoc : Fin.snoc b c = a := Fin.snoc_init_self a
      have ha' : Function.Injective (Fin.snoc b c) := ha_snoc.symm ▸ ha
      have hb : Function.Injective b := fun i j hij ↦
        Fin.castSucc_inj.mp (ha (by simpa [b, Fin.init] using hij))
      rw [expBSplineRaw_succ (by omega), convolution_expBox, show ∫ t in (x - 1)..x,
        expBSplineRaw b t * Real.exp (c * (x - t)) = ∫ t in (x - 1)..x, ∑ S : Finset (Fin (k + 2)),
          ((-1 : ℝ) ^ S.card * ∏ j ∈ S, Real.exp (b j)) *
            (expGreen b (t - S.card) * Real.exp (c * (x - t))) from
        intervalIntegral.integral_congr (fun t _ ↦ by
          rw [expBSplineRaw_eq_sum_expGreen (by omega) hb t, Finset.sum_mul]
          exact Finset.sum_congr rfl fun S _ ↦ by ring),
        intervalIntegral.integral_finsetSum fun S _ ↦
          (intervalIntegrable_expGreen_shift_mul b S.card c x (x - 1) x).const_mul _]
      simp_rw [intervalIntegral.integral_const_mul, expGreen_shift_conv_expBox (by omega) ha',
        ha_snoc]
      rw [← Equiv.sum_comp (finsetSnocEquiv (k + 2)), Fintype.sum_sum_type]
      simp only [finsetSnocEquiv, Equiv.coe_fn_mk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hnot : Fin.last (k + 2) ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot, Finset.card_map,
        Finset.prod_map, show ∏ j ∈ S, Real.exp (a (Fin.castSuccEmb j)) = ∏ j ∈ S, Real.exp (b j)
          from Finset.prod_congr rfl fun j _ ↦ by simp [b, Fin.init], pow_succ]
      push_cast; simp only [c]; ring
private lemma powersetCard_alternating_cancel {N k : ℕ} (hk : 1 ≤ k) (a : Fin N → ℝ)
    (i : Fin N) (x : ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card < k),
        (-1 : ℝ) ^ S.card * (∏ j ∈ S, Real.exp (a j)) * Real.exp (a i * (x - S.card)) =
      (-1 : ℝ) ^ (k - 1) * (∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1),
        ∏ j ∈ S, Real.exp (a j)) * Real.exp (a i * (x - (k : ℝ) + 1)) := by
  let term : Finset (Fin N) → ℝ := fun S ↦
    (-1 : ℝ) ^ S.card * (∏ j ∈ S, Real.exp (a j)) * Real.exp (a i * (x - S.card))
  let T := Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card < k)
  let T₁ := T.filter (fun S ↦ i ∈ S); let T₀ := T.filter (fun S ↦ i ∉ S)
  let T₀_eq := T₀.filter (fun S ↦ S.card = k - 1); let T₀_lt := T₀.filter (fun S ↦ S.card ≠ k - 1)
  change ∑ S ∈ T, term S = _; rw [← Finset.sum_filter_add_sum_filter_not T (fun S ↦ i ∈ S) term]
  change (∑ S ∈ T₁, term S) + ∑ S ∈ T₀, term S = _
  rw [← Finset.sum_filter_add_sum_filter_not T₀ (fun S ↦ S.card = k - 1) term]
  change (∑ S ∈ T₁, term S) + ((∑ S ∈ T₀_eq, term S) + ∑ S ∈ T₀_lt, term S) = _
  have hcancel : ∑ S ∈ T₁, term S = -∑ S ∈ T₀_lt, term S := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_bij (fun U _ ↦ U.erase i) ?_ ?_ ?_ ?_
    · intro U hU; simp only [T₁, T, Finset.mem_filter, Finset.mem_univ, true_and] at hU
      have hcard : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hU.2
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hU.2⟩
      simp only [T₀_lt, T₀, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨by omega, Finset.notMem_erase i U⟩, by omega⟩
    · intro U₁ hU₁ U₂ hU₂ heq; simp only [T₁, Finset.mem_filter] at hU₁ hU₂
      rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
    · intro S hS; simp only [T₀_lt, T₀, T, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨insert i S, ?_, Finset.erase_insert hS.1.2⟩
      simp only [T₁, T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.card_insert_of_notMem hS.1.2]; exact ⟨by omega, Finset.mem_insert_self i S⟩
    · intro U hU; simp only [T₁, Finset.mem_filter] at hU
      have hcard : U.card = (U.erase i).card + 1 := (Finset.card_erase_add_one hU.2).symm
      have hprod : ∏ j ∈ U, Real.exp (a j) = Real.exp (a i) * ∏ j ∈ U.erase i, Real.exp (a j) :=
        by rw [← Finset.mul_prod_erase U _ hU.2]
      simp only [term, hcard, hprod, pow_succ]; push_cast
      rw [show a i * (x - ((U.erase i).card + 1 : ℝ)) =
        a i * (x - (U.erase i).card) - a i by ring, Real.exp_sub]
      field_simp [(Real.exp_pos (a i)).ne']
  have heq_set : T₀_eq = (Finset.univ.erase i).powersetCard (k - 1) := by
    ext S; simp only [T₀_eq, T₀, T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase, ne_eq, and_true]
    exact ⟨fun ⟨⟨_, hni⟩, hcard⟩ ↦ ⟨fun j hj hji ↦ hni (hji ▸ hj), hcard⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨⟨by omega, fun hi ↦ hsub hi rfl⟩, hcard⟩⟩
  rw [hcancel, add_left_comm, neg_add_cancel, add_zero, heq_set, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  dsimp only [term]; rw [(Finset.mem_powersetCard.mp hS).2, Nat.cast_sub hk, Nat.cast_one,
    show x - ((k : ℝ) - 1) = x - (k : ℝ) + 1 by ring]
/-- Christensen--Massopust closed-form piecewise evaluation for `expBSplineRaw a`
when `2 ≤ N`, `a : Fin N → ℝ` is injective, and `1 ≤ k`. -/
theorem expBSplineRaw_eq_piecewise_of_injective {N : ℕ} (hN : 2 ≤ N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {k : ℕ} (hk1 : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) - 1) k) :
    expBSplineRaw a x = (-1 : ℝ) ^ (k - 1) * ∑ i : Fin N,
      ((∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ j ∈ S, Real.exp (a j)) *
        ∏ j ∈ Finset.univ.erase i, (1 / (a i - a j))) * Real.exp (a i * (x - (k : ℝ) + 1)) := by
  rw [expBSplineRaw_eq_sum_expGreen hN ha x]
  let T := Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card < k)
  rw [← Finset.sum_subset (s₁ := T) (Finset.filter_subset _ Finset.univ)]
  · have hgreen : ∑ S ∈ T, (-1 : ℝ) ^ S.card * (∏ j ∈ S, Real.exp (a j)) *
        expGreen a (x - S.card) = ∑ S ∈ T, ∑ i : Fin N, (-1 : ℝ) ^ S.card *
          (∏ j ∈ S, Real.exp (a j)) * (expWeight a i * Real.exp (a i * (x - S.card))) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcard : S.card ≤ k - 1 := Nat.lt_succ_iff.mp (by
        have := (Finset.mem_filter.mp hS).2; omega)
      have hxS : 0 ≤ x - (S.card : ℝ) := by
        have hle : (S.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        rw [Nat.cast_sub hk1, Nat.cast_one] at hle; linarith [hx.1]
      rw [expGreen_of_nonneg a hxS, Finset.mul_sum]
    rw [hgreen, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpull : ∑ S ∈ T, (-1 : ℝ) ^ S.card * (∏ j ∈ S, Real.exp (a j)) *
          (expWeight a i * Real.exp (a i * (x - S.card))) = expWeight a i * ∑ S ∈ T,
          (-1 : ℝ) ^ S.card * (∏ j ∈ S, Real.exp (a j)) * Real.exp (a i * (x - S.card)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hpull, powersetCard_alternating_cancel hk1 a i x]; simp only [expWeight]; ring
  · intro S _ hS; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hS
    have hxS : x - (S.card : ℝ) ≤ 0 := by
      have hle : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
      linarith [hx.2]
    rcases eq_or_lt_of_le hxS with heq | hlt
    · rw [heq, expGreen_zero_of_two_le hN ha, mul_zero]
    · rw [expGreen_of_neg a hlt, mul_zero]
/-- Christensen--Massopust closed-form piecewise evaluation specialized to `StrictMono a`. -/
theorem expBSplineRaw_eq_piecewise_of_strictMono {N : ℕ} (hN : 2 ≤ N) {a : Fin N → ℝ}
    (ha : StrictMono a) {k : ℕ} (hk1 : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc ((k : ℝ) - 1) k) :
    expBSplineRaw a x = (-1 : ℝ) ^ (k - 1) * ∑ i : Fin N,
      ((∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ j ∈ S, Real.exp (a j)) *
        ∏ j ∈ Finset.univ.erase i, (1 / (a i - a j))) * Real.exp (a i * (x - (k : ℝ) + 1)) :=
  expBSplineRaw_eq_piecewise_of_injective hN ha.injective hk1 hx

/-! ### Order-3 symmetric exponential B-spline `PaperLib.Gabor.expBSpline3` and square-sum bounds -/

/-- Symmetry under reordering `![-p, 0, p]` vs `![0, p, -p]` for order-3 exponential B-splines. -/
theorem expBSplineRaw_three_symm_perm (p : ℝ) :
    expBSplineRaw ![-p, 0, p] = expBSplineRaw ![0, p, -p] := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1], invFun := ![1, 2, 0], left_inv := by decide, right_inv := by decide }
  rw [show ![-p, 0, p] = ![0, p, -p] ∘ σ from funext fun i ↦ by fin_cases i <;> rfl]
  exact expBSplineRaw_comp_equiv ![0, p, -p] σ
private lemma expBSplineRaw_three_symm_sum {p : ℝ} (hp : 0 < p) {k : ℕ} (hk1 : 1 ≤ k)
    {x : ℝ} (hx : x ∈ Set.Icc ((k : ℝ) - 1) k) :
    expBSplineRaw ![0, p, -p] x = (-1 : ℝ) ^ (k - 1) *
      ((∑ S ∈ ({1, 2} : Finset (Fin 3)).powersetCard (k - 1),
          ∏ j ∈ S, Real.exp (![0, p, -p] j)) * (-1 / p ^ 2) +
        (∑ S ∈ ({0, 2} : Finset (Fin 3)).powersetCard (k - 1),
          ∏ j ∈ S, Real.exp (![0, p, -p] j)) * Real.exp (p * (x - k + 1)) / (2 * p ^ 2) +
        (∑ S ∈ ({0, 1} : Finset (Fin 3)).powersetCard (k - 1),
          ∏ j ∈ S, Real.exp (![0, p, -p] j)) * Real.exp (-p * (x - k + 1)) / (2 * p ^ 2)) := by
  have ha : Function.Injective ![0, p, -p] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  rw [expBSplineRaw_eq_piecewise_of_injective (by omega) ha hk1 hx, Fin.sum_univ_three,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, Real.exp_zero, mul_one]
  field_simp [hp.ne']; ring
/-- Explicit closed-form piecewise evaluation of `expBSplineRaw ![0, p, -p]` for `0 < p`. -/
theorem expBSplineRaw_three_symm_eq {p : ℝ} (hp : 0 < p) (x : ℝ) :
    expBSplineRaw ![0, p, -p] x =
      if x ∈ Set.Icc (0 : ℝ) 1 then (Real.exp (p * x) + Real.exp (-p * x) - 2) / (2 * p ^ 2)
      else if x ∈ Set.Icc (1 : ℝ) 2 then (Real.exp p + Real.exp (-p)) / p ^ 2 -
        (1 + Real.exp (-p)) * Real.exp (p * (x - 1)) / (2 * p ^ 2) -
        (1 + Real.exp p) * Real.exp (-p * (x - 1)) / (2 * p ^ 2)
      else if x ∈ Set.Icc (2 : ℝ) 3 then -1 / p ^ 2 +
        Real.exp (-p) * Real.exp (p * (x - 2)) / (2 * p ^ 2) +
        Real.exp p * Real.exp (-p * (x - 2)) / (2 * p ^ 2)
      else 0 := by
  split_ifs with h1 h2 h3
  · rw [expBSplineRaw_three_symm_sum hp le_rfl ⟨by push_cast; linarith [h1.1],
      by push_cast; linarith [h1.2]⟩]
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.prod_empty, Nat.cast_one, show x - 1 + 1 = x by ring]; ring
  · rw [expBSplineRaw_three_symm_sum hp (k := 2) (by omega)
      ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩]
    simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat,
      show ({1, 2} : Finset (Fin 3)).powersetCard 1 = {{1}, {2}} by decide,
      show ({0, 2} : Finset (Fin 3)).powersetCard 1 = {{0}, {2}} by decide,
      show ({0, 1} : Finset (Fin 3)).powersetCard 1 = {{0}, {1}} by decide,
      Finset.sum_pair (by decide : ({1} : Finset (Fin 3)) ≠ {2}),
      Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {2}),
      Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {1}),
      Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.exp_zero, show x - 2 + 1 = x - 1 by ring]; ring
  · rw [expBSplineRaw_three_symm_sum hp (k := 3) (by omega)
      ⟨by push_cast; linarith [h3.1], by push_cast; linarith [h3.2]⟩]
    simp only [show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat,
      show ({1, 2} : Finset (Fin 3)).powersetCard 2 = {{1, 2}} by decide,
      show ({0, 2} : Finset (Fin 3)).powersetCard 2 = {{0, 2}} by decide,
      show ({0, 1} : Finset (Fin 3)).powersetCard 2 = {{0, 1}} by decide,
      Finset.sum_singleton, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.exp_zero]
    simp_rw [mul_assoc, ← Real.exp_add]
    rw [← mul_assoc (Real.exp p), ← Real.exp_add, show p + -p = 0 by ring, Real.exp_zero,
      show x - 3 + 1 = x - 2 by ring]; ring
  · refine expBSplineRaw_eq_zero_of_notMem (by omega) ![0, p, -p] fun hx ↦ ?_; norm_num at hx
    rcases le_or_gt x 1 with hle1 | hgt1
    · exact h1 ⟨hx.1, hle1⟩
    · rcases le_or_gt x 2 with hle2 | hgt2
      · exact h2 ⟨hgt1.le, hle2⟩
      · exact h3 ⟨hgt2.le, hx.2⟩
/-- Reflection symmetry `expBSplineRaw ![0, p, -p] (3 - x) = expBSplineRaw ![0, p, -p] x`. -/
theorem expBSplineRaw_three_symm_reflect {p : ℝ} (hp : 0 < p) (x : ℝ) :
    expBSplineRaw ![0, p, -p] (3 - x) = expBSplineRaw ![0, p, -p] x := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 3
  · rw [expBSplineRaw_three_symm_eq hp (3 - x), expBSplineRaw_three_symm_eq hp x]
    rcases lt_or_ge x 1 with hx1 | hx1
    · have hL1 : 3 - x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
      have hL2 : 3 - x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.2]
      have hL3 : 3 - x ∈ Set.Icc (2 : ℝ) 3 := ⟨by linarith, by linarith [hx.1]⟩
      have hR1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx1.le⟩
      simp only [hL1, hL2, hL3, hR1, ↓reduceIte]
      have he1 : Real.exp (-p) * Real.exp (p * (3 - x - 2)) = Real.exp (-p * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp p * Real.exp (-p * (3 - x - 2)) = Real.exp (p * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he1, he2]; ring
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · simp only [show (3 - 1 : ℝ) ∉ Set.Icc (0 : ℝ) 1 by norm_num,
          show (3 - 1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 by norm_num,
          show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num, ↓reduceIte]
        rw [show (3 - 1 - 1 : ℝ) = 1 by norm_num]
        simp only [mul_one, Real.exp_neg]; field_simp [(Real.exp_pos p).ne']; ring
      · rcases lt_or_ge x 2 with hx2 | hx2
        · have hL1 : 3 - x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
          have hL2 : 3 - x ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
          have hR1 : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
          have hR2 : x ∈ Set.Icc (1 : ℝ) 2 := ⟨hx1'.le, hx2.le⟩
          simp only [hL1, hL2, hR1, hR2, ↓reduceIte]
          have he1 : (1 + Real.exp (-p)) * Real.exp (p * (3 - x - 1)) =
              (1 + Real.exp p) * Real.exp (-p * (x - 1)) := by
            rw [add_mul, one_mul, ← Real.exp_add, add_mul, one_mul, ← Real.exp_add,
              show p * (3 - x - 1) = p + -p * (x - 1) by ring,
              show -p + (p + -p * (x - 1)) = -p * (x - 1) by ring, Real.exp_add]; ring
          have he2 : (1 + Real.exp p) * Real.exp (-p * (3 - x - 1)) =
              (1 + Real.exp (-p)) * Real.exp (p * (x - 1)) := by
            rw [add_mul, one_mul, ← Real.exp_add, add_mul, one_mul, ← Real.exp_add,
              show -p * (3 - x - 1) = -p + p * (x - 1) by ring,
              show p + (-p + p * (x - 1)) = p * (x - 1) by ring, Real.exp_add]; ring
          rw [he1, he2]; ring
        · rcases eq_or_lt_of_le hx2 with rfl | hx2'
          · simp only [show (3 - 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num,
              show (2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 by norm_num,
              show (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 by norm_num, ↓reduceIte]
            rw [show (3 - 2 : ℝ) = 1 by norm_num, show (2 - 1 : ℝ) = 1 by norm_num]
            simp only [mul_one, Real.exp_neg]; field_simp [(Real.exp_pos p).ne']; ring
          · have hL1 : 3 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith⟩
            have hR1 : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
            have hR2 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.2]
            have hR3 : x ∈ Set.Icc (2 : ℝ) 3 := ⟨hx2'.le, hx.2⟩
            simp only [hL1, hR1, hR2, hR3, ↓reduceIte]
            have he1 : Real.exp (-p) * Real.exp (p * (x - 2)) = Real.exp (-p * (3 - x)) := by
              rw [← Real.exp_add]; congr 1; ring
            have he2 : Real.exp p * Real.exp (-p * (x - 2)) = Real.exp (p * (3 - x)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [he1, he2]; ring
  · have hx' : 3 - x ∉ Set.Icc (0 : ℝ) 3 := fun ⟨h1, h2⟩ ↦ hx ⟨by linarith, by linarith⟩
    rw [expBSplineRaw_eq_zero_of_notMem (by omega) ![0, p, -p] (by simpa using hx'),
      expBSplineRaw_eq_zero_of_notMem (by omega) ![0, p, -p] (by simpa using hx)]
/-- Normalized symmetric order-3 exponential B-spline `ε_3` on `ℝ` with parameter `p`. -/
def expBSpline3 (p x : ℝ) : ℝ :=
  (p ^ 2 * Real.exp p / (Real.exp p - 1) ^ 2) * expBSplineRaw ![0, p, -p] x
theorem expBSpline3_def (p : ℝ) : expBSpline3 p = fun x ↦
    (p ^ 2 * Real.exp p / (Real.exp p - 1) ^ 2) * expBSplineRaw ![0, p, -p] x := by rfl
@[simp, grind =] theorem expBSpline3_apply (p x : ℝ) : expBSpline3 p x =
    (p ^ 2 * Real.exp p / (Real.exp p - 1) ^ 2) * expBSplineRaw ![0, p, -p] x := by rfl
/-- The normalized order-3 exponential B-spline is pointwise nonnegative. -/
theorem expBSpline3_nonneg (p x : ℝ) : 0 ≤ expBSpline3 p x := by
  rw [expBSpline3_apply]; exact mul_nonneg (by positivity) (expBSplineRaw_nonneg ![0, p, -p] x)
/-- Reflection symmetry `expBSpline3 p (3 - x) = expBSpline3 p x` for `0 < p`. -/
theorem expBSpline3_reflect {p : ℝ} (hp : 0 < p) (x : ℝ) :
    expBSpline3 p (3 - x) = expBSpline3 p x := by
  simp only [expBSpline3_apply, expBSplineRaw_three_symm_reflect hp x]
/-- Outside `[0, 3]`, `expBSpline3 p x = 0`. -/
theorem expBSpline3_eq_zero_of_notMem (p : ℝ) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 3) :
    expBSpline3 p x = 0 := by
  rw [expBSpline3_apply, expBSplineRaw_eq_zero_of_notMem (by omega) ![0, p, -p] (by simpa using hx),
    mul_zero]
/-- `expBSpline3 p` has compact support. -/
theorem hasCompactSupport_expBSpline3 (p : ℝ) : HasCompactSupport (expBSpline3 p) := by
  rw [expBSpline3_def]; exact (hasCompactSupport_expBSplineRaw ![0, p, -p]).comp_left (mul_zero _)
/-- `expBSpline3 p` is continuous on `ℝ`. -/
theorem continuous_expBSpline3 (p : ℝ) : Continuous (expBSpline3 p) := by
  rw [expBSpline3_def]; exact continuous_const.mul (continuous_expBSplineRaw (by omega) ![0, p, -p])
/-- Outside `(0, 3)`, `expBSpline3 p x = 0`. -/
theorem expBSpline3_eq_zero_of_notMem_Ioo (p : ℝ) {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 3) :
    expBSpline3 p x = 0 := eq_zero_of_notMem_Ioo_of_continuous (continuous_expBSpline3 p)
  (fun _ hy ↦ expBSpline3_eq_zero_of_notMem p hy) hx
/-- For `0 < p`, `expBSpline3 p` is strictly positive on `(0, 3)`. -/
theorem expBSpline3_pos_on_Ioo {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 3) :
    0 < expBSpline3 p x := by
  have hne : Real.exp p - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hp).ne'
  rw [expBSpline3_apply]; exact mul_pos (by positivity)
    (expBSplineRaw_pos_on_Ioo (by omega) ![0, p, -p] (by simpa using hx))
/-- For `0 < p`, `tsupport (expBSpline3 p) = Set.Icc 0 3`. -/
theorem tsupport_expBSpline3 {p : ℝ} (hp : 0 < p) :
    tsupport (expBSpline3 p) = Set.Icc (0 : ℝ) 3 := by
  refine subset_antisymm (closure_minimal (fun x hx ↦ by
    by_contra hnot; exact hx (expBSpline3_eq_zero_of_notMem p hnot)) isClosed_Icc) ?_
  rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 3)]
  exact closure_mono fun x hx ↦ (expBSpline3_pos_on_Ioo hp hx).ne'
/-- Summability of `n ↦ expBSpline3 p (x - n)`. -/
theorem summable_expBSpline3_int_shift (p x : ℝ) : Summable (fun n : ℤ ↦ expBSpline3 p (x - n)) :=
  (tsum_shift_eq_finset_sum_of_Icc (fun _ hy ↦ expBSpline3_eq_zero_of_notMem p hy) x).1
/-- Global partition of unity for `expBSpline3 p` (`0 < p`):
`∑' n : ℤ, expBSpline3 p (x - n) = 1`. -/
theorem sum_expBSpline3_int_shift {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (∑' n : ℤ, expBSpline3 p (x - n)) = 1 := by
  let k : ℤ := ⌊x⌋; have hk1 : (k : ℝ) ≤ x := Int.floor_le x
  have hk2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hzero : ∀ n ∉ ({k - 2, k - 1, k} : Finset ℤ), expBSpline3 p (x - n) = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    refine expBSpline3_eq_zero_of_notMem_Ioo p fun hIoo ↦ ?_
    have hlo : k - 3 < n := by exact_mod_cast (by push_cast; linarith [hIoo.2] :
      ((k - 3 : ℤ) : ℝ) < n)
    have hhi : n < k + 1 := by exact_mod_cast (by push_cast; linarith [hIoo.1] :
      (n : ℝ) < ((k + 1 : ℤ) : ℝ))
    omega
  rw [tsum_eq_sum hzero, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  let u : ℝ := x - k; have hu0 : 0 ≤ u := sub_nonneg.mpr hk1
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr hk2
  have hsub0 : Real.exp p - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hp).ne'
  simp only [expBSpline3_apply, show x - ((k - 2 : ℤ) : ℝ) = u + 2 by push_cast; ring,
    show x - ((k - 1 : ℤ) : ℝ) = u + 1 by push_cast; ring, show x - (k : ℝ) = u from rfl,
    expBSplineRaw_three_symm_eq hp]
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · simp only [← hu_eq, zero_add, show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num,
      show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num, show (2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 by norm_num,
      show (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 by norm_num, ↓reduceIte, mul_zero, Real.exp_zero,
      show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
    rw [Real.exp_neg p]; field_simp [hp.ne', (Real.exp_pos p).ne', hsub0]; ring
  · have h1u : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, hu1.le⟩
    have h1n : u + 1 ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ absurd h.2 (not_le.mpr (by linarith))
    have h2u : u + 1 ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have h2n1 : u + 2 ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ absurd h.2 (not_le.mpr (by linarith))
    have h2n2 : u + 2 ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ absurd h.2 (not_le.mpr (by linarith))
    have h3u : u + 2 ∈ Set.Icc (2 : ℝ) 3 := ⟨by linarith, by linarith⟩
    simp only [h1u, h1n, h2u, h2n1, h2n2, h3u, ↓reduceIte, add_sub_cancel_right]
    rw [Real.exp_neg p]; field_simp [hp.ne', (Real.exp_pos p).ne', hsub0]; ring
/-- For `0 < p`, `expBSpline3 p` is bounded above by `1`. -/
theorem expBSpline3_le_one {p : ℝ} (hp : 0 < p) (x : ℝ) : expBSpline3 p x ≤ 1 := by
  calc expBSpline3 p x = expBSpline3 p (x - ((0 : ℤ) : ℝ)) := by simp
    _ ≤ ∑' n : ℤ, expBSpline3 p (x - n) :=
        (summable_expBSpline3_int_shift p x).le_tsum 0 fun n _ ↦ expBSpline3_nonneg p _
    _ = 1 := sum_expBSpline3_int_shift hp x
/-- `expBSpline3 p` belongs to `L²(ℝ, ℝ)`. -/
theorem memLp_expBSpline3_two (p : ℝ) : MemLp (expBSpline3 p) 2 volume := by
  rw [expBSpline3_def]; exact (memLp_expBSplineRaw_two ![0, p, -p]).const_mul _
/-- `expBSpline3 p` (complexified) belongs to `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_expBSpline3 (p : ℝ) :
    MemWienerShiftSpace (fun x ↦ (expBSpline3 p x : ℂ)) := by
  simpa only [expBSpline3_def, Complex.ofReal_mul] using
    (memWienerShiftSpace_expBSplineRaw ![0, p, -p]).const_mul
      ((p ^ 2 * Real.exp p / (Real.exp p - 1) ^ 2 : ℝ) : ℂ)

/-! ### Periodized square-sum sandwich bounds from partitions of unity -/

private lemma periodizedSqSum_bounds_of_finset {g : ℝ → ℝ} (S : Finset ℤ) (hS : 0 < S.card)
    {x : ℝ} (hg0 : ∀ y : ℝ, 0 ≤ g y) (hzero : ∀ n ∉ S, g (x - n) = 0)
    (hsum : (∑' n : ℤ, g (x - n)) = 1) :
    (1 / (S.card : ℝ)) ≤ (∑' n : ℤ, g (x - n) ^ 2) ∧ (∑' n : ℤ, g (x - n) ^ 2) ≤ 1 := by
  rw [tsum_eq_sum hzero] at hsum
  rw [tsum_eq_sum (fun n hn ↦ by rw [hzero n hn, zero_pow two_ne_zero])]
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hpos, mul_comm]
    calc (1 : ℝ) = (∑ n ∈ S, g (x - n)) ^ 2 := by rw [hsum, one_pow]
      _ ≤ (S.card : ℝ) * ∑ n ∈ S, g (x - n) ^ 2 := sq_sum_le_card_mul_sum_sq
  · calc ∑ n ∈ S, g (x - n) ^ 2 ≤ ∑ n ∈ S, g (x - n) := Finset.sum_le_sum fun n hn ↦ by
          have hle : g (x - n) ≤ ∑ m ∈ S, g (x - m) :=
            Finset.single_le_sum (fun (m : ℤ) _ ↦ hg0 (x - m)) hn
          rw [hsum] at hle; rw [sq]; exact mul_le_of_le_one_left (hg0 (x - n)) hle
      _ = 1 := hsum
/-- Periodized square-sum sandwich bound for any nonnegative partition of unity supported in an
open interval `(c, c + N)` (`1 ≤ N`): `1 / N ≤ ∑' n, g (x - n) ^ 2 ≤ 1`. -/
theorem periodizedSqSum_bounds_of_partitionOfUnity {g : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (c : ℝ) (hg0 : ∀ y : ℝ, 0 ≤ g y) (hsupp : ∀ y ∉ Set.Ioo c (c + N), g y = 0)
    {x : ℝ} (hsum : (∑' n : ℤ, g (x - n)) = 1) :
    (1 / (N : ℝ)) ≤ (∑' n : ℤ, g (x - n) ^ 2) ∧ (∑' n : ℤ, g (x - n) ^ 2) ≤ 1 := by
  let S : Finset ℤ := Finset.Icc (⌈x - c⌉ - N) (⌈x - c⌉ - 1)
  have hcard : S.card = N := by rw [Int.card_Icc]; omega
  have hzero : ∀ n ∉ S, g (x - n) = 0 := fun n hn ↦ hsupp (x - n) fun ⟨h1, h2⟩ ↦ hn <| by
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have hlt : ⌈x - c⌉ - 1 - (N : ℤ) < n := by
        exact_mod_cast (by push_cast; linarith [Int.ceil_lt_add_one (x - c)] :
          ((⌈x - c⌉ - 1 - N : ℤ) : ℝ) < n)
      omega
    · have hlt : n < ⌈x - c⌉ := by exact_mod_cast (by linarith [Int.le_ceil (x - c)] :
        (n : ℝ) < (⌈x - c⌉ : ℝ))
      omega
  simpa only [hcard] using periodizedSqSum_bounds_of_finset S (by omega) hg0 hzero hsum
/-- Periodized square-sum sandwich bound for any nonnegative partition of unity supported in a
closed interval `[c, c + N]`: `1 / (N + 1) ≤ ∑' n, g (x - n) ^ 2 ≤ 1`. -/
theorem periodizedSqSum_bounds_of_partitionOfUnity_Icc {g : ℝ → ℝ} (N : ℕ) (c : ℝ)
    (hg0 : ∀ y : ℝ, 0 ≤ g y) (hsupp : ∀ y ∉ Set.Icc c (c + N), g y = 0)
    {x : ℝ} (hsum : (∑' n : ℤ, g (x - n)) = 1) :
    (1 / ((N : ℝ) + 1)) ≤ (∑' n : ℤ, g (x - n) ^ 2) ∧ (∑' n : ℤ, g (x - n) ^ 2) ≤ 1 := by
  let S : Finset ℤ := Finset.Icc (⌊x - c⌋ - N) ⌊x - c⌋
  have hcard : S.card = N + 1 := by rw [Int.card_Icc]; omega
  have hzero : ∀ n ∉ S, g (x - n) = 0 := fun n hn ↦ hsupp (x - n) fun ⟨h1, h2⟩ ↦ hn <|
    Finset.mem_Icc.mpr ⟨by exact_mod_cast (by push_cast; linarith [Int.floor_le (x - c)] :
      ((⌊x - c⌋ - (N : ℤ) : ℤ) : ℝ) ≤ (n : ℝ)), Int.le_floor.mpr (by linarith [h1])⟩
  simpa only [hcard, Nat.cast_add, Nat.cast_one] using
    periodizedSqSum_bounds_of_finset S (by omega) hg0 hzero hsum
/-- Summability of `n ↦ centeredBSpline N (x - n) ^ 2`. -/
theorem summable_centeredBSpline_sq_shift (N : ℕ) (x : ℝ) :
    Summable (fun n : ℤ ↦ centeredBSpline N (x - n) ^ 2) := by
  cases N with | zero => simp [summable_zero] | succ k => exact (tsum_shift_eq_finset_sum_of_Icc
    (g := fun y ↦ centeredBSpline (k + 1) y ^ 2) (fun y hy ↦ by
      rw [centeredBSpline_eq_zero_of_notMem (by omega) hy, zero_pow two_ne_zero]) x).1
/-- Sharp periodized square-sum sandwich `1 / N ≤ ∑' n, centeredBSpline N (x - n) ^ 2 ≤ 1`. -/
theorem centeredBSpline_periodizedSqSum_bounds {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    (1 / (N : ℝ)) ≤ (∑' n : ℤ, centeredBSpline N (x - n) ^ 2) ∧
      (∑' n : ℤ, centeredBSpline N (x - n) ^ 2) ≤ 1 :=
  periodizedSqSum_bounds_of_partitionOfUnity (by omega) (-(N : ℝ) / 2)
    (centeredBSpline_nonneg N) (fun _ hy ↦ centeredBSpline_eq_zero_of_notMem_Ioo hN (by
      simpa only [show -(N : ℝ) / 2 + (N : ℝ) = (N : ℝ) / 2 by ring] using hy))
    (sum_centeredBSpline_int_shift hN x)
/-- Summability of `n ↦ expBSpline3 p (x - n) ^ 2`. -/
theorem summable_expBSpline3_sq_shift (p x : ℝ) :
    Summable (fun n : ℤ ↦ expBSpline3 p (x - n) ^ 2) :=
  (tsum_shift_eq_finset_sum_of_Icc (g := fun y ↦ expBSpline3 p y ^ 2)
    (fun y hy ↦ by rw [expBSpline3_eq_zero_of_notMem p hy, zero_pow two_ne_zero]) x).1
/-- Sharp periodized square-sum sandwich `1 / 3 ≤ ∑' n, expBSpline3 p (x - n) ^ 2 ≤ 1`. -/
theorem expBSpline3_periodizedSqSum_bounds {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (1 / (3 : ℝ)) ≤ (∑' n : ℤ, expBSpline3 p (x - n) ^ 2) ∧
      (∑' n : ℤ, expBSpline3 p (x - n) ^ 2) ≤ 1 :=
  periodizedSqSum_bounds_of_partitionOfUnity (N := 3) (by omega) 0
    (expBSpline3_nonneg p) (fun _ hy ↦ expBSpline3_eq_zero_of_notMem_Ioo p (by
      simpa only [zero_add, Nat.cast_ofNat] using hy))
    (sum_expBSpline3_int_shift hp x)

end PaperLib.Gabor
