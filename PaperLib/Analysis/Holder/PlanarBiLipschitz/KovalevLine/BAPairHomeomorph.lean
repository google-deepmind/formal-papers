/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Topology of the Beurling–Ahlfors averaging coordinates

The pair of interval averages is proper and injective on the entire plane. Invariance of
domain gives a global homeomorphism.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set MeasureTheory Complex
open scoped Interval

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The average of the parameter function on the oriented segment from x to x + y. -/
noncomputable def baAverage (ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in 0..1, ψ (x + t * y)

/-- Integral formula for the average on an oriented segment. -/
lemma baAverage_def (ψ : ℝ → ℝ) (x y : ℝ) :
    baAverage ψ x y = ∫ t in 0..1, ψ (x + t * y) := (rfl)

private lemma continuous_baAverage {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (fun p : ℝ × ℝ ↦ baAverage ψ p.1 p.2) := by
  have h : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ψ (p.1.1 + p.2 * p.1.2)) :=
    hψ.comp (by fun_prop)
  exact contDiff_zero.mp ((contDiff_zero.mpr h).parametric_intervalIntegral
    (μ := volume) (a := 0) (b := 1))

lemma baAverage_zero (ψ : ℝ → ℝ) (x : ℝ) : baAverage ψ x 0 = ψ x := by
  simp [baAverage, intervalIntegral.integral_const]

private lemma baAverage_strictMono_left {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hm : StrictMono ψ) (y : ℝ) : StrictMono (fun x ↦ baAverage ψ x y) := by
  intro a b hab
  unfold baAverage
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    ((hψ.comp (by fun_prop)).continuousOn)
    ((hψ.comp (by fun_prop)).continuousOn)
  · intro t _
    apply hm.monotone
    change a + t*y ≤ b + t*y
    linarith
  · refine ⟨1, right_mem_Icc.mpr zero_le_one, hm ?_⟩
    linarith

lemma baAverage_strictMono_right {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hm : StrictMono ψ) (x : ℝ) : StrictMono (baAverage ψ x) := by
  intro a b hab
  unfold baAverage
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    ((hψ.comp (by fun_prop)).continuousOn)
    ((hψ.comp (by fun_prop)).continuousOn)
  · intro t ht
    apply hm.monotone
    change x+t*a ≤ x+t*b
    linarith [mul_le_mul_of_nonneg_left hab.le ht.1.le]
  · refine ⟨1, right_mem_Icc.mpr zero_le_one, hm ?_⟩
    change x+1*a < x+1*b
    simp only [one_mul]
    linarith

private lemma baAverage_lower_half {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : Monotone ψ)
    (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (ψ x + ψ (x + y / 2)) / 2 ≤ baAverage ψ x y := by
  have hf : Continuous (fun t ↦ ψ (x + t * y)) := hψ.comp (by fun_prop)
  have hleft : (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), ψ x) ≤
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ (x + t * y) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro t ht
    apply hm
    linarith [mul_nonneg ht.1 hy]
  have hright : (∫ _ in (1 / 2 : ℝ)..(1 : ℝ), ψ (x + y / 2)) ≤
      ∫ t in (1 / 2 : ℝ)..(1 : ℝ), ψ (x + t * y) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro t ht
    apply hm
    have hh := mul_le_mul_of_nonneg_right ht.1 hy
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 (1/2)) (hf.intervalIntegrable (1/2) 1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hleft hright
  change _ + _ = baAverage ψ x y at hsplit
  linarith

/-- The two oriented averages, encoded as the real and imaginary parts of a complex number. -/
noncomputable def baPair (ψ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (baAverage ψ z.re z.im : ℂ) + (baAverage ψ z.re (-z.im) : ℂ) * I

lemma baPair_re (ψ : ℝ → ℝ) (z : ℂ) :
    (baPair ψ z).re = baAverage ψ z.re z.im := by simp [baPair, Complex.mul_re]

lemma baPair_im (ψ : ℝ → ℝ) (z : ℂ) :
    (baPair ψ z).im = baAverage ψ z.re (-z.im) := by simp [baPair, Complex.mul_im]

lemma continuous_baPair {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (baPair ψ) := by
  unfold baPair
  have h := continuous_baAverage hψ
  have hp : Continuous (fun z : ℂ ↦ baAverage ψ z.re z.im) :=
    h.comp (Complex.continuous_re.prodMk Complex.continuous_im)
  have hn : Continuous (fun z : ℂ ↦ baAverage ψ z.re (-z.im)) :=
    h.comp (Complex.continuous_re.prodMk Complex.continuous_im.neg)
  exact (Complex.continuous_ofReal.comp hp).add
    ((Complex.continuous_ofReal.comp hn).mul continuous_const)

private lemma baPair_injective {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : StrictMono ψ) :
    Function.Injective (baPair ψ) := by
  have hnot (z w : ℂ) (h : baPair ψ z = baPair ψ w) : ¬ z.re < w.re := by
    intro hlt
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [baPair_re, baPair_re] at hr
    rw [baPair_im, baPair_im] at hi
    rcases le_total z.im w.im with hys | hys
    · have hx := baAverage_strictMono_left hψ hm z.im hlt
      have hy := (baAverage_strictMono_right hψ hm w.re).monotone hys
      exact (ne_of_lt (hx.trans_le hy)) hr
    · have hx := baAverage_strictMono_left hψ hm (-z.im) hlt
      have hy := (baAverage_strictMono_right hψ hm w.re).monotone (neg_le_neg hys)
      exact (ne_of_lt (hx.trans_le hy)) hi
  intro z w h
  have hRe : z.re = w.re :=
    le_antisymm (le_of_not_gt (hnot w z h.symm)) (le_of_not_gt (hnot z w h))
  have hIm := congrArg Complex.re h
  rw [baPair_re, baPair_re, hRe] at hIm
  exact Complex.ext hRe ((baAverage_strictMono_right hψ hm w.re).injective hIm)

/-- Bounded output of the averaging pair controls both coordinates uniformly.
In particular no issue occurs for y=0 or negative y. -/
private lemma baPair_normBound_preimage {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hm : StrictMono ψ) (hsurj : Function.Surjective ψ)
    (K : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, ‖baPair ψ z‖ ≤ K → ‖z‖ ≤ M := by
  obtain ⟨l, hl⟩ := hsurj (-K)
  obtain ⟨u, hu⟩ := hsurj K
  obtain ⟨u₃, hu₃⟩ := hsurj (3*K)
  refine ⟨max |l| |u| + 2 * (u₃ - l), ?_⟩
  intro z hz
  have hA : |baAverage ψ z.re z.im| ≤ K := by
    rw [← baPair_re]
    exact (Complex.abs_re_le_norm _).trans hz
  have hB : |baAverage ψ z.re (-z.im)| ≤ K := by
    rw [← baPair_im]
    exact (Complex.abs_im_le_norm _).trans hz
  have hplus : baAverage ψ z.re |z.im| ≤ K := by
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h]
      exact (abs_le.mp hA).2
    · rw [abs_of_nonpos h]
      exact (abs_le.mp hB).2
  have hminus : -K ≤ baAverage ψ z.re (-|z.im|) := by
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h]
      exact (abs_le.mp hB).1
    · rw [abs_of_nonpos h, neg_neg]
      exact (abs_le.mp hA).1
  have hψlo : -K ≤ ψ z.re := by
    have h := (baAverage_strictMono_right hψ hm z.re).monotone
      (neg_nonpos.mpr (abs_nonneg z.im))
    rw [baAverage_zero] at h
    exact hminus.trans h
  have hψhi : ψ z.re ≤ K := by
    have h := (baAverage_strictMono_right hψ hm z.re).monotone (abs_nonneg z.im)
    rw [baAverage_zero] at h
    exact h.trans hplus
  have hxl : l ≤ z.re := hm.le_iff_le.mp (by rw [hl]; exact hψlo)
  have hxu : z.re ≤ u := hm.le_iff_le.mp (by rw [hu]; exact hψhi)
  have hhalf := baAverage_lower_half hψ hm.monotone z.re (abs_nonneg z.im)
  have hψ3 : ψ (z.re + |z.im|/2) ≤ 3*K := by linarith
  have hx3 : z.re + |z.im|/2 ≤ u₃ := hm.le_iff_le.mp (by rw [hu₃]; exact hψ3)
  have himBound : |z.im| ≤ 2*(u₃-l) := by linarith
  have hreBound : |z.re| ≤ max |l| |u| := by
    apply abs_le.mpr
    constructor
    · have ha := neg_le_neg (le_max_left |l| |u|)
      exact ha.trans ((neg_abs_le l).trans hxl)
    · exact hxu.trans ((le_abs_self u).trans (le_max_right _ _))
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hreBound himBound)

/-- The two averaging coordinates give a homeomorphism of the entire complex plane. -/
theorem exists_baPair_homeomorph {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hm : StrictMono ψ) (hsurj : Function.Surjective ψ) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = baPair ψ z := by
  let F := baPair ψ
  have hF : Continuous F := continuous_baPair hψ
  have hinj : Function.Injective F := baPair_injective hψ hm
  have hProper : IsProperMap F := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hF, fun K hK ↦ ?_⟩
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    obtain ⟨M, hM⟩ := baPair_normBound_preimage hψ hm hsurj (max C 0)
    apply Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hF)
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨M, fun z hz ↦ hM z ((hC (F z) hz).trans (le_max_left _ _))⟩
  have hOpen : IsOpenMap F := fun U hU ↦
    hU.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ) hF.continuousOn hinj.injOn rfl
  have hClosedRange : IsClosed (range F) := by
    simpa only [image_univ] using hProper.isClosedMap univ isClosed_univ
  have hRange : range F = univ :=
    IsClopen.eq_univ ⟨hClosedRange, hOpen.isOpen_range⟩ ⟨F 0, mem_range_self 0⟩
  let e := Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective F ⟨hinj, Set.range_eq_univ.mp hRange⟩) hF hOpen
  exact ⟨e, fun _ ↦ rfl⟩

end PaperLib.EuclideanSpace.KovalevLine
