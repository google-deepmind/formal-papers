module

public import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Meromorphic.Counting.Jensen

/-!
# Backlund Horizontal Argument Bounds and Odd-Multiple-of-`π` Crossings

This module proves Jensen–Backlund bounds on the continuous argument variation of a holomorphic
function along horizontal segments (`Complex.abs_sub_argLift_le_backlund`) and the lower bound on
open-interval odd-multiple-of-`π` crossings (`Complex.natFloor_div_two_pi_le_ncard_odd_pi`).

## Main declarations

* `Complex.abs_sub_argLift_le_pi_mul_add_one_of_finite_re_zeros`
* `Complex.abs_sub_argLift_le_backlund`
* `Complex.natFloor_div_two_pi_le_ncard_odd_pi`

## References

* Arindam Roy, Kevin You, *Non-zero values of a family of approximations of a class of
  $L$-functions*, arXiv:2411.08364 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Complex

/-! ### 4. Backlund Horizontal Argument Bound via Jensen's Formula -/

private lemma abs_im_integral_logDeriv_le_pi_of_re_nonneg {F F' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hcont : ContinuousOn F' (Icc a b))
    (hnz : ∀ x ∈ Icc a b, F x ≠ 0) (hnn : ∀ x ∈ Icc a b, 0 ≤ (F x).re) :
    |(∫ x in a..b, F' x / F x).im| ≤ π := by
  have hF_cont : ContinuousOn F (Icc a b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hcont_div : ContinuousOn (fun x ↦ F' x / F x) (Icc a b) :=
    hcont.div hF_cont fun x hx ↦ hnz x hx
  have hslit : ∀ x ∈ uIcc a b, F x ∈ slitPlane := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le (hnn x hx) with h0 | hgt
    · exact Or.inr fun him0 ↦ hnz x hx (Complex.ext h0.symm him0)
    · exact Or.inl hgt
  have hint : ∫ x in a..b, F' x / F x = Complex.log (F b) - Complex.log (F a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by
        have hd := (Complex.hasDerivAt_log (hslit x hx)).comp x (hderiv x (uIcc_of_le hab ▸ hx))
        simpa [div_eq_mul_inv, mul_comm] using hd)
      (by rw [← uIcc_of_le hab] at hcont_div; exact hcont_div.intervalIntegrable)
  rw [hint, sub_im, Complex.log_im, Complex.log_im]
  have ha_arg : |(F a).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (hnn a ⟨le_rfl, hab⟩)
  have hb_arg : |(F b).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (hnn b ⟨hab, le_rfl⟩)
  calc |(F b).arg - (F a).arg| ≤ |(F b).arg| + |(F a).arg| := abs_sub _ _
    _ ≤ π / 2 + π / 2 := add_le_add hb_arg ha_arg
    _ = π := add_halves π

private lemma nonneg_on_Icc_of_pos_on_Ioo {g : ℝ → ℝ} {a b : ℝ} (hlt : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ x ∈ Ioo a b, 0 < g x) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  by_contra hlt0
  push Not at hlt0
  have hnhds : ∀ᶠ y in 𝓝[Ioo a b] x, g y < 0 :=
    ((hg x hx).eventually (Iio_mem_nhds hlt0)).filter_mono (nhdsWithin_mono x Ioo_subset_Icc_self)
  have hne : (𝓝[Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact hx)
  obtain ⟨y, hy_lt, hy_mem⟩ := (hnhds.and self_mem_nhdsWithin).exists
  exact lt_asymm hy_lt (hpos y hy_mem)

private lemma abs_im_integral_logDeriv_le_of_finset_re_zeros {F F' : ℝ → ℂ} {Z : Finset ℝ}
    {n : ℕ} :
    ∀ {a b : ℝ}, a ≤ b →
      (∀ x ∈ Icc a b, HasDerivAt F (F' x) x) →
      ContinuousOn F' (Icc a b) →
      (∀ x ∈ Icc a b, F x ≠ 0) →
      (∀ x ∈ Ioo a b, (F x).re = 0 → x ∈ Z) →
      (Z.filter (fun x ↦ x ∈ Ioo a b)).card ≤ n →
      |(∫ x in a..b, F' x / F x).im| ≤
        ((Z.filter (fun x ↦ x ∈ Ioo a b)).card + 1 : ℝ) * π := by
  induction n with
  | zero =>
    intro a b hab hderiv hcont hnz hZ hcard
    have hcard0 : (Z.filter (fun x ↦ x ∈ Ioo a b)).card = 0 := Nat.eq_zero_of_le_zero hcard
    rw [hcard0, Nat.cast_zero, zero_add, one_mul]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [Real.pi_pos.le]
    have hnozero : ∀ x ∈ Ioo a b, (F x).re ≠ 0 := fun x hx h0 ↦ by
      have hpos : 0 < (Z.filter (fun x ↦ x ∈ Ioo a b)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hZ x hx h0, hx⟩⟩
      omega
    have hF_cont : ContinuousOn F (Icc a b) := fun x hx ↦
      (hderiv x hx).continuousAt.continuousWithinAt
    have hre_cont : ContinuousOn (fun x ↦ (F x).re) (Icc a b) :=
      Complex.continuous_re.comp_continuousOn hF_cont
    have hsign : (∀ x ∈ Ioo a b, 0 < (F x).re) ∨ (∀ x ∈ Ioo a b, (F x).re < 0) := by
      set m := (a + b) / 2
      have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      rcases lt_or_gt_of_ne (hnozero m hm) with hneg | hpos
      · right
        intro x hx
        by_contra hge; push Not at hge
        have hxpos : 0 < (F x).re := lt_of_le_of_ne hge (hnozero x hx).symm
        have hsub : uIcc m x ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hm hx
        obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc
          (hre_cont.mono (hsub.trans Ioo_subset_Icc_self))
          (by rw [uIcc_of_le (by linarith : (F m).re ≤ (F x).re)]; exact ⟨hneg.le, hxpos.le⟩)
        exact hnozero y (hsub hy) hy0
      · left
        intro x hx
        by_contra hle; push Not at hle
        have hxneg : (F x).re < 0 := lt_of_le_of_ne hle (hnozero x hx)
        have hsub : uIcc x m ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hm
        obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc
          (hre_cont.mono (hsub.trans Ioo_subset_Icc_self))
          (by rw [uIcc_of_le (by linarith : (F x).re ≤ (F m).re)]; exact ⟨hxneg.le, hpos.le⟩)
        exact hnozero y (hsub hy) hy0
    rcases hsign with hpos | hneg
    · exact abs_im_integral_logDeriv_le_pi_of_re_nonneg hab hderiv hcont hnz
        (nonneg_on_Icc_of_pos_on_Ioo hlt hre_cont hpos)
    · have hnn := nonneg_on_Icc_of_pos_on_Ioo hlt hre_cont.neg
        (fun x hx ↦ neg_pos.mpr (hneg x hx))
      have hbd := abs_im_integral_logDeriv_le_pi_of_re_nonneg (F := fun x ↦ -F x)
        (F' := fun x ↦ -F' x) hab (fun x hx ↦ (hderiv x hx).neg) hcont.neg
        (fun x hx ↦ neg_ne_zero.mpr (hnz x hx)) (fun x hx ↦ by simpa using hnn x hx)
      simpa [neg_div_neg_eq] using hbd
  | succ n ih =>
    intro a b hab hderiv hcont hnz hZ hcard
    set Z0 := Z.filter (fun x ↦ x ∈ Ioo a b)
    rcases Z0.eq_empty_or_nonempty with hemp | ⟨c, hc⟩
    · have h0 : Z0.card = 0 := Finset.card_eq_zero.mpr hemp
      exact ih hab hderiv hcont hnz hZ
        (by rw [show Z.filter (fun x ↦ x ∈ Ioo a b) = Z0 from rfl, h0]; omega)
    · have hc_ioo : c ∈ Ioo a b := (Finset.mem_filter.mp hc).2
      have hac : a ≤ c := hc_ioo.1.le
      have hcb : c ≤ b := hc_ioo.2.le
      set Z1 := Z.filter (fun x ↦ x ∈ Ioo a c)
      set Z2 := Z.filter (fun x ↦ x ∈ Ioo c b)
      have hdisj : Disjoint Z1 Z2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        linarith [(Finset.mem_filter.mp hx1).2.2, (Finset.mem_filter.mp hx2).2.1]
      have hsub : Z1 ∪ Z2 ⊆ Z0.erase c := by
        intro x hx
        rw [Finset.mem_erase]
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨hxZ, hxI⟩ := Finset.mem_filter.mp h1
          exact ⟨hxI.2.ne, Finset.mem_filter.mpr ⟨hxZ, hxI.1, hxI.2.trans hc_ioo.2⟩⟩
        · obtain ⟨hxZ, hxI⟩ := Finset.mem_filter.mp h2
          exact ⟨hxI.1.ne', Finset.mem_filter.mpr ⟨hxZ, hc_ioo.1.trans hxI.1, hxI.2⟩⟩
      have hcard_sum : Z1.card + Z2.card + 1 ≤ Z0.card := by
        have h1 : (Z1 ∪ Z2).card ≤ (Z0.erase c).card := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hc] at h1
        have hpos : 0 < Z0.card := Finset.card_pos.mpr ⟨c, hc⟩
        omega
      have hZ0_le : Z0.card ≤ n + 1 := hcard
      have hZ1_le : Z1.card ≤ n := by omega
      have hZ2_le : Z2.card ≤ n := by omega
      have hsub1 : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
      have hsub2 : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac
      have hbd1 := ih hac (fun x hx ↦ hderiv x (hsub1 hx)) (hcont.mono hsub1)
        (fun x hx ↦ hnz x (hsub1 hx))
        (fun x hx h0 ↦ hZ x ⟨hx.1, hx.2.trans hc_ioo.2⟩ h0) hZ1_le
      have hbd2 := ih hcb (fun x hx ↦ hderiv x (hsub2 hx)) (hcont.mono hsub2)
        (fun x hx ↦ hnz x (hsub2 hx))
        (fun x hx h0 ↦ hZ x ⟨hc_ioo.1.trans hx.1, hx.2⟩ h0) hZ2_le
      have hcont_div : ContinuousOn (fun x ↦ F' x / F x) (Icc a b) :=
        hcont.div (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ hnz x hx
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := a) (b := c)
        (c := b)
        (hcont_div.mono (by rw [uIcc_of_le hac]; exact hsub1)).intervalIntegrable
        (hcont_div.mono (by rw [uIcc_of_le hcb]; exact hsub2)).intervalIntegrable
      rw [← hadd, add_im]
      have hcard_real : ((Z1.card + 1 : ℝ) + (Z2.card + 1 : ℝ)) ≤ (Z0.card + 1 : ℝ) := by
        exact_mod_cast (show Z1.card + 1 + (Z2.card + 1) ≤ Z0.card + 1 by omega)
      calc |(∫ x in a..c, F' x / F x).im + (∫ x in c..b, F' x / F x).im|
          ≤ |(∫ x in a..c, F' x / F x).im| + |(∫ x in c..b, F' x / F x).im| := abs_add_le _ _
        _ ≤ ((Z1.card + 1 : ℝ) + (Z2.card + 1 : ℝ)) * π := by linarith
        _ ≤ (Z0.card + 1 : ℝ) * π :=
          mul_le_mul_of_nonneg_right hcard_real Real.pi_pos.le

/-- **Continuous-argument Backlund bound from real-part zeros on `[a, b]`.**
Let `g : ℝ → ℂ` be given by `g t = f ((t : ℂ) + (T : ℂ) * I)` with `f` analytic on an open set
containing the segment `[a, b] × {T}` (`a ≤ b`) and nonvanishing along it. If `θ` is a continuous
argument lift of `g` on `[a, b]` and the rotated real part `Re (g t * exp (-α * I))` vanishes
only inside a finite set `Z`, then
`|θ b - θ a| ≤ ((Z.filter (· ∈ Ioo a b)).card + 1) * π`. -/
theorem abs_sub_argLift_le_pi_mul_add_one_of_finite_re_zeros
    {f : ℂ → ℂ} {a b T α : ℝ} {θ : ℝ → ℝ} {Z : Finset ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f ((x : ℂ) + (T : ℂ) * I))
    (hnz : ∀ x ∈ Icc a b, f ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (hθ : IsArgLift (fun x ↦ f ((x : ℂ) + (T : ℂ) * I)) a b θ)
    (hZ : ∀ x ∈ Ioo a b, (f ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)).re = 0 →
      x ∈ Z) :
    |θ b - θ a| ≤ ((Z.filter (fun x ↦ x ∈ Ioo a b)).card + 1 : ℝ) * π := by
  let F : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)
  let F' : ℝ → ℂ := fun x ↦ deriv f ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)
  have hF_deriv : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x := fun x hx ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) 1 x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((T : ℂ) * I)).congr_deriv (by
        simp [Complex.ofRealCLM_apply])
    have hcomp := ((hf x hx).differentiableAt.hasDerivAt.comp x hline).mul_const
      (Complex.exp (-(α : ℂ) * I))
    simpa [F, F', mul_one] using hcomp
  have hF'_cont : ContinuousOn F' (Icc a b) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    intro x hx
    have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hd_at : ContinuousAt (deriv f) ((x : ℂ) + (T : ℂ) * I) := (hf x hx).deriv.continuousAt
    exact (hd_at.comp (f := fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I)
      hline.continuousAt).continuousWithinAt
  have hF_nz : ∀ x ∈ Icc a b, F x ≠ 0 := fun x hx ↦
    mul_ne_zero (hnz x hx) (Complex.exp_ne_zero _)
  have hbd := abs_im_integral_logDeriv_le_of_finset_re_zeros hab hF_deriv hF'_cont hF_nz hZ le_rfl
  have hint_eq : (∫ x in a..b, F' x / F x) =
      ∫ x in a..b, logDeriv f ((x : ℂ) + (T : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [F, F', logDeriv_apply]
    rw [mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
  have him_eq : (∫ x in a..b, logDeriv f ((x : ℂ) + (T : ℂ) * I)).im = θ b - θ a :=
    im_integral_logDeriv_horiz hab hf hnz hθ
  rwa [hint_eq, him_eq] at hbd

/-- **Jensen–Backlund bound on continuous argument variation along a horizontal segment.**
Suppose `f` is analytic and nonvanishing at every point `(x : ℂ) + T * I` on `x ∈ [a, b]`
(`a ≤ b`), `θ` is a continuous argument lift of `x ↦ f (x + T * I)` on `[a, b]`, and `h : ℂ → ℂ`
is an analytic extension of `x ↦ Re (f (x + T * I) * exp (-α * I))` to `closedBall c R`
(`0 < r < R`), meaning:
* `h` is analytic on `closedBall c R` with `h c ≠ 0` and `∀ z ∈ sphere c R, ‖h z‖ ≤ M` (`M ≥ 1`),
* `∀ x ∈ Icc a b, (x : ℂ) ∈ closedBall c r ∧`
  `h (x : ℂ) = ((f ((x : ℂ) + T * I) * exp (-α * I)).re : ℂ)`.
Then
`|θ b - θ a| ≤ (Real.log (M / ‖h c‖) / Real.log (R / r) + 1) * π`. -/
theorem abs_sub_argLift_le_backlund
    {f h : ℂ → ℂ} {a b T α : ℝ} {c : ℂ} {r R M : ℝ} {θ : ℝ → ℝ}
    (hab : a ≤ b) (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f ((x : ℂ) + (T : ℂ) * I))
    (hnz : ∀ x ∈ Icc a b, f ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (hθ : IsArgLift (fun x ↦ f ((x : ℂ) + (T : ℂ) * I)) a b θ)
    (hh_an : AnalyticOnNhd ℂ h (closedBall c R))
    (hhc : h c ≠ 0)
    (hh_bd : ∀ z ∈ sphere c R, ‖h z‖ ≤ M)
    (hsub : ∀ x ∈ Icc a b, (x : ℂ) ∈ closedBall c r)
    (hmatch : ∀ x ∈ Icc a b,
      h (x : ℂ) = ((f ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)).re : ℂ)) :
    |θ b - θ a| ≤ (Real.log (M / ‖h c‖) / Real.log (R / r) + 1) * π := by
  classical
  let S_c : Set ℂ := {z ∈ closedBall c r | h z = 0}
  have hR_pos : 0 < R := hr.trans hrR
  have hc_mem : c ∈ closedBall c R := mem_closedBall_self hR_pos.le
  have hS_fin : S_c.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hh_an
      (convex_closedBall c R).isPreconnected hc_mem hhc
      (isCompact_closedBall c r) (closedBall_subset_closedBall hrR.le)
  let Z : Finset ℝ := (hS_fin.toFinset.filter fun w : ℂ ↦ w.im = 0).image Complex.re
  have hZ : ∀ x ∈ Ioo a b,
      (f ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)).re = 0 → x ∈ Z := by
    intro x hx h0
    refine Finset.mem_image.mpr ⟨(x : ℂ), Finset.mem_filter.mpr ⟨?_, Complex.ofReal_im x⟩,
      Complex.ofReal_re x⟩
    rw [hS_fin.mem_toFinset]
    exact ⟨hsub x (Ioo_subset_Icc_self hx),
      by rw [hmatch x (Ioo_subset_Icc_self hx), h0, Complex.ofReal_zero]⟩
  have hbd1 := abs_sub_argLift_le_pi_mul_add_one_of_finite_re_zeros hab hf hnz hθ hZ
  have hfin_zc : (closedBall c r ∩ Function.support fun z ↦
      (MeromorphicOn.divisor h (closedBall c R) z).toNat).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support isBounded_closedBall
        (by rw [closure_closedBall]; exact closedBall_subset_closedBall hrR.le))
  let W_fin : Finset ℂ := (Z.filter (fun x ↦ x ∈ Ioo a b)).image (fun x : ℝ ↦ (x : ℂ))
  have hW_sub : W_fin ⊆ hfin_zc.toFinset := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hxZ, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxZ
    obtain ⟨hyS, hyim⟩ := Finset.mem_filter.mp hy
    have hy_eq : (y.re : ℂ) = y := Complex.ext rfl hyim.symm
    rw [hS_fin.mem_toFinset] at hyS
    rw [hfin_zc.mem_toFinset, mem_inter_iff, Function.mem_support, ne_eq]
    refine ⟨hy_eq ▸ hyS.1, ?_⟩
    have hyR : (y.re : ℂ) ∈ closedBall c R := closedBall_subset_closedBall hrR.le (hy_eq ▸ hyS.1)
    have han := hh_an _ hyR
    have hne_top : analyticOrderAt h (y.re : ℂ) ≠ ⊤ :=
      hh_an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
        hc_mem hyR (by rw [(hh_an c hc_mem).analyticOrderAt_eq_zero.mpr hhc]; simp)
    have hpos_ord : 1 ≤ analyticOrderNatAt h (y.re : ℂ) := by
      have hne0 : analyticOrderAt h (y.re : ℂ) ≠ 0 := by
        rw [ne_eq, han.analyticOrderAt_eq_zero, hy_eq]
        exact not_not.mpr hyS.2
      have hnat0 : analyticOrderNatAt h (y.re : ℂ) ≠ 0 := by
        intro h0
        have hcoe : (analyticOrderNatAt h (y.re : ℂ) : ℕ∞) = analyticOrderAt h (y.re : ℂ) :=
          ENat.natCast_toNat hne_top
        rw [h0, Nat.cast_zero] at hcoe
        exact hne0 hcoe.symm
      exact Nat.pos_of_ne_zero hnat0
    rw [hh_an.meromorphicOn.divisor_eq_analyticOrderNatAt han hyR, Int.toNat_natCast]
    omega
  have hcard_le : (Z.filter (fun x ↦ x ∈ Ioo a b)).card ≤
      TauCeti.zeroCount h (closedBall c R) (closedBall c r) := by
    have hcard_eq : W_fin.card = (Z.filter (fun x ↦ x ∈ Ioo a b)).card :=
      Finset.card_image_of_injective _ Complex.ofReal_injective
    have hsum1 : W_fin.card = ∑ _w ∈ W_fin, 1 := by rw [Finset.card_eq_sum_ones]
    calc (Z.filter (fun x ↦ x ∈ Ioo a b)).card = W_fin.card := hcard_eq.symm
      _ = ∑ _w ∈ W_fin, 1 := hsum1
      _ ≤ ∑ w ∈ W_fin, (MeromorphicOn.divisor h (closedBall c R) w).toNat := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hw_mem := hfin_zc.mem_toFinset.mp (hW_sub hw)
          exact Nat.pos_of_ne_zero (Function.mem_support.mp hw_mem.2)
      _ ≤ ∑ w ∈ hfin_zc.toFinset, (MeromorphicOn.divisor h (closedBall c R) w).toNat :=
          Finset.sum_le_sum_of_subset hW_sub
      _ = TauCeti.zeroCount h (closedBall c R) (closedBall c r) := by
          rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin_zc]
  have hjen := hh_an.zeroCount_le hr hrR hM hhc hh_bd (closedBall c R) Subset.rfl
  have hcard_real : ((Z.filter (fun x ↦ x ∈ Ioo a b)).card : ℝ) ≤
      Real.log (M / ‖h c‖) / Real.log (R / r) :=
    (Nat.cast_le.mpr hcard_le).trans hjen
  exact hbd1.trans (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)

/-! ### 5. Crossing Lower Bound for Odd Multiples of `π` -/

/-- If `θ : ℝ → ℝ` is continuous on `[a, b]` (`a ≤ b`), then the number of open-interval points
`t ∈ Set.Ioo a b` where `Complex.exp ((θ t : ℂ) * I) = -1` (i.e. `θ t = (2k + 1) * π` for some
`k : ℤ`) satisfies `⌊|θ b - θ a| / (2 * π)⌋₊ ≤ S.ncard + 1`. -/
theorem natFloor_div_two_pi_le_ncard_odd_pi {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b))
    (hfin : {t ∈ Ioo a b | Complex.exp ((θ t : ℂ) * I) = -1}.Finite) :
    Nat.floor (|θ b - θ a| / (2 * π)) ≤
      ({t ∈ Ioo a b | Complex.exp ((θ t : ℂ) * I) = -1}).ncard + 1 := by
  let S := {t ∈ Ioo a b | Complex.exp ((θ t : ℂ) * I) = -1}
  by_cases h0 : Nat.floor (|θ b - θ a| / (2 * π)) ≤ 1
  · exact h0.trans (Nat.le_add_left 1 _)
  push Not at h0
  set N := Nat.floor (|θ b - θ a| / (2 * π))
  have hN2 : 2 ≤ N := h0
  have h_le : (N : ℝ) * (2 * π) ≤ |θ b - θ a| :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp
      (Nat.floor_le (div_nonneg (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * π)))
  have h_cross : ∀ y : ℝ, y ∈ Ioo (min (θ a) (θ b)) (max (θ a) (θ b)) →
      Complex.exp ((y : ℂ) * I) = -1 →
      ∃ t ∈ S, θ t = y := by
    intro y hy hexp
    have hy_mem : y ∈ uIcc (θ a) (θ b) := by
      rw [← Set.Icc_min_max]; exact Ioo_subset_Icc_self hy
    obtain ⟨t, ht_in, ht_eq⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hab]) hy_mem
    rw [uIcc_of_le hab] at ht_in
    have hta : t ≠ a := fun h ↦ by
      have hya : θ a = y := h ▸ ht_eq
      rcases le_total (θ a) (θ b) with hab' | hba'
      · rw [min_eq_left hab', max_eq_right hab'] at hy
        linarith [hya, hy.1]
      · rw [min_eq_right hba', max_eq_left hba'] at hy
        linarith [hya, hy.2]
    have htb : t ≠ b := fun h ↦ by
      have hyb : θ b = y := h ▸ ht_eq
      rcases le_total (θ a) (θ b) with hab' | hba'
      · rw [min_eq_left hab', max_eq_right hab'] at hy
        linarith [hyb, hy.2]
      · rw [min_eq_right hba', max_eq_left hba'] at hy
        linarith [hyb, hy.1]
    refine ⟨t, ⟨⟨lt_of_le_of_ne ht_in.1 hta.symm, lt_of_le_of_ne ht_in.2 htb⟩, ?_⟩, ht_eq⟩
    show Complex.exp ((θ t : ℂ) * I) = -1
    rw [ht_eq, hexp]
  let L := min (θ a) (θ b)
  let R := max (θ a) (θ b)
  have hRL : R - L = |θ b - θ a| := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
  let k₀ : ℤ := Int.floor (L / (2 * π) - 1 / 2) + 1
  let y : ℕ → ℝ := fun j ↦ (2 * ((k₀ + j : ℤ) : ℝ) + 1) * π
  have hy_mem : ∀ j ∈ Finset.range (N - 1), y j ∈ Ioo L R := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hk₀_gt : L / (2 * π) - 1 / 2 < (k₀ : ℝ) := by
      dsimp [k₀]
      push_cast
      exact Int.lt_floor_add_one _
    have hk₀_le : (k₀ : ℝ) ≤ L / (2 * π) - 1 / 2 + 1 := by
      dsimp [k₀]
      push_cast
      linarith [Int.floor_le (L / (2 * π) - 1 / 2)]
    have hy_lo : L < y j := by
      dsimp [y]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1 : L / (2 * π) < ((k₀ + j : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
      have := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 * π)
      rw [div_mul_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at this
      linarith
    have hy_hi : y j < R := by
      dsimp [y]
      have hjN : (j : ℝ) + 1 ≤ (N : ℝ) - 1 := by
        have hlt : j + 1 ≤ N - 1 := hj
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
      have h1 : ((k₀ + j : ℤ) : ℝ) + 1 / 2 ≤ L / (2 * π) + (j : ℝ) + 1 := by
        push_cast; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * π)
      have h2' : ((k₀ + j : ℤ) : ℝ) * (2 * π) + 1 / 2 * (2 * π) ≤
          L + ((j : ℝ) + 1) * (2 * π) := by
        calc ((k₀ + j : ℤ) : ℝ) * (2 * π) + 1 / 2 * (2 * π)
            = (((k₀ + j : ℤ) : ℝ) + 1 / 2) * (2 * π) := by ring
          _ ≤ (L / (2 * π) + (j : ℝ) + 1) * (2 * π) := h2
          _ = L + ((j : ℝ) + 1) * (2 * π) := by field_simp [Real.pi_ne_zero]; ring
      have h3 : L + ((j : ℝ) + 1) * (2 * π) ≤ L + ((N : ℝ) - 1) * (2 * π) := by gcongr
      have h4 : L + ((N : ℝ) - 1) * (2 * π) < L + (N : ℝ) * (2 * π) := by
        linarith [Real.pi_pos]
      have h5 : y j = ((k₀ + j : ℤ) : ℝ) * (2 * π) + 1 / 2 * (2 * π) := by
        dsimp [y]; ring
      linarith [hRL, h_le]
    exact ⟨hy_lo, hy_hi⟩
  have hy_exp : ∀ j, Complex.exp ((y j : ℂ) * I) = -1 := fun j ↦ by
    dsimp only [y]
    have harg : (((2 * ((k₀ + j : ℤ) : ℝ) + 1) * π : ℝ) : ℂ) * I =
        π * I + ((k₀ + j : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    dsimp [y] at hij
    have h1 : (2 * ((k₀ + i : ℤ) : ℝ) + 1) = (2 * ((k₀ + j : ℤ) : ℝ) + 1) :=
      mul_right_cancel₀ Real.pi_ne_zero hij
    have h2 : (i : ℝ) = (j : ℝ) := by
      have h3 : ((k₀ + (i : ℤ) : ℤ) : ℝ) = ((k₀ + (j : ℤ) : ℤ) : ℝ) := by linarith
      push_cast at h3
      linarith
    exact Nat.cast_injective h2
  have hS_inj : ∀ j ∈ Finset.range (N - 1), ∃ t ∈ S, θ t = y j := fun j hj ↦
    h_cross (y j) (hy_mem j hj) (hy_exp j)
  choose t_fn htS htθ using hS_inj
  let T_set : Finset ℝ := (Finset.range (N - 1)).attach.image fun j ↦ t_fn j.val j.property
  have hT_sub : (T_set : Set ℝ) ⊆ S := by
    rintro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨⟨j, hj⟩, -, rfl⟩ := hx
    exact htS j hj
  have hT_card : T_set.card = N - 1 := by
    rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have h1 : θ (t_fn i hi) = θ (t_fn j hj) := congrArg θ hij
    rw [htθ i hi, htθ j hj] at h1
    exact Subtype.ext (hy_inj h1)
  have hncard : N - 1 ≤ S.ncard := by
    rw [← hT_card, ← Set.ncard_coe_finset T_set]
    exact Set.ncard_le_ncard hT_sub hfin
  change N ≤ S.ncard + 1
  omega

end Complex
