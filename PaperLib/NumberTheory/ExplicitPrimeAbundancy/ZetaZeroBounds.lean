module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Explicit Backlund–Jensen Zero-Count Bounds

Building on `ZetaZeroCount`, this module proves explicit upper bounds on the argument term `S(T)`
and the zero-counting function `N(T)` for all `10 ≤ T`:

1. `abs_zetaZeroCount_sub_le`: `|N(T) - (θ(T) / π + 1)| ≤ 4 log T + 20`.
2. `abs_zetaZeroCount_sub_main_le`:
   `|N(T) - ((T / (2π)) log (T / (2π)) - T / (2π) + 7 / 8)| ≤ 4 log T + 21`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ExplicitPrimeAbundancy

public section

private theorem hasDerivAt_im_horiz {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * I)).im) f'.im x := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.scomp x hpath)
  have hfun : (⇑Complex.imCLM ∘ f ∘ fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) =
      fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * I)).im := by
    ext t; simp [Complex.imCLM_apply]
  have hval : Complex.imCLM ((1 : ℂ) • f') = f'.im := by simp [Complex.imCLM_apply]
  rwa [hfun, hval] at hcomp

private theorem abs_integral_logDeriv_zeta_subinterval_le {T a b : ℝ}
    (hT : 0 < T) (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (hne : ∀ x ∈ Icc a b, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (hre_ne : ∀ x ∈ Ioo a b, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re ≠ 0) :
    |∫ x in a..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤ π := by
  have hcont_ζ :
      ContinuousOn (fun x : ℝ ↦ riemannZeta ((x : ℂ) + (T : ℂ) * I)) (Icc a b) := by
    intro x _
    have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    exact ((differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) hline.continuousAt).continuousWithinAt
  have hcont_ld := continuousOn_logDeriv_zeta_horiz hT hne
  have hsign : (∀ x ∈ Ioo a b, 0 < (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re) ∨
      (∀ x ∈ Ioo a b, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re < 0) := by
    set m : ℝ := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have hcont_re : ContinuousOn (fun x : ℝ ↦ (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re)
        (Ioo a b) :=
      Complex.continuous_re.comp_continuousOn (hcont_ζ.mono Ioo_subset_Icc_self)
    rcases lt_or_gt_of_ne (hre_ne m hm) with hneg | hpos
    · right
      intro x hx
      by_contra hge
      push Not at hge
      have h0 :
          (0 : ℝ) ∈ (fun t : ℝ ↦ (riemannZeta ((t : ℂ) + (T : ℂ) * I)).re) '' Ioo a b := by
        rcases le_total m x with hmx | hxm
        · have hivt := intermediate_value_Icc hmx
            (hcont_re.mono (Icc_subset_Ioo hm.1 hx.2))
          obtain ⟨c, hc, hc0⟩ := hivt ⟨hneg.le, hge⟩
          exact ⟨c, ⟨lt_of_lt_of_le hm.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩, hc0⟩
        · have hivt := intermediate_value_Icc' hxm
            (hcont_re.mono (Icc_subset_Ioo hx.1 hm.2))
          obtain ⟨c, hc, hc0⟩ := hivt ⟨hneg.le, hge⟩
          exact ⟨c, ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hm.2⟩, hc0⟩
      obtain ⟨c, hc, hc0⟩ := h0
      exact hre_ne c hc hc0
    · left
      intro x hx
      by_contra hle
      push Not at hle
      have h0 :
          (0 : ℝ) ∈ (fun t : ℝ ↦ (riemannZeta ((t : ℂ) + (T : ℂ) * I)).re) '' Ioo a b := by
        rcases le_total m x with hmx | hxm
        · have hivt := intermediate_value_Icc' hmx
            (hcont_re.mono (Icc_subset_Ioo hm.1 hx.2))
          obtain ⟨c, hc, hc0⟩ := hivt ⟨hle, hpos.le⟩
          exact ⟨c, ⟨lt_of_lt_of_le hm.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩, hc0⟩
        · have hivt := intermediate_value_Icc hxm
            (hcont_re.mono (Icc_subset_Ioo hx.1 hm.2))
          obtain ⟨c, hc, hc0⟩ := hivt ⟨hle, hpos.le⟩
          exact ⟨c, ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hm.2⟩, hc0⟩
      obtain ⟨c, hc, hc0⟩ := h0
      exact hre_ne c hc hc0
  have hinterior : ∀ δ : ℝ, 0 < δ → a + δ < b - δ →
      |∫ x in (a + δ)..(b - δ),
        (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤ π := by
    intro δ hδ habδ
    have hsub : Icc (a + δ) (b - δ) ⊆ Ioo a b :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hint_sub : IntervalIntegrable
        (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im)
        volume (a + δ) (b - δ) :=
      (hcont_ld.mono (hsub.trans Ioo_subset_Icc_self)).intervalIntegrable_of_Icc habδ.le
    rcases hsign with hpos | hneg
    · have hd : ∀ x ∈ uIcc (a + δ) (b - δ), HasDerivAt
          (fun t : ℝ ↦ (Complex.log (riemannZeta ((t : ℂ) + (T : ℂ) * I))).im)
          (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im x := by
        intro x hx
        rw [uIcc_of_le habδ.le] at hx
        have hslit : riemannZeta ((x : ℂ) + (T : ℂ) * I) ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (hpos x (hsub hx)))
        have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        have hlogd : HasDerivAt (fun z : ℂ ↦ Complex.log (riemannZeta z))
            (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) ((x : ℂ) + (T : ℂ) * I) := by
          rw [logDeriv_apply]
          exact (differentiableAt_riemannZeta hne1).hasDerivAt.clog hslit
        exact hasDerivAt_im_horiz hlogd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_sub]
      simp only [Complex.log_im]
      have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (hpos (b - δ) (hsub ⟨habδ.le, le_rfl⟩)))
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (hpos (a + δ) (hsub ⟨le_rfl, habδ.le⟩)))
      calc |(riemannZeta (((b - δ : ℝ) : ℂ) + (T : ℂ) * I)).arg -
            (riemannZeta (((a + δ : ℝ) : ℂ) + (T : ℂ) * I)).arg|
          ≤ |(riemannZeta (((b - δ : ℝ) : ℂ) + (T : ℂ) * I)).arg| +
            |(riemannZeta (((a + δ : ℝ) : ℂ) + (T : ℂ) * I)).arg| := abs_sub _ _
        _ ≤ π := by linarith
    · have hd : ∀ x ∈ uIcc (a + δ) (b - δ), HasDerivAt
          (fun t : ℝ ↦ (Complex.log (-riemannZeta ((t : ℂ) + (T : ℂ) * I))).im)
          (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im x := by
        intro x hx
        rw [uIcc_of_le habδ.le] at hx
        have hslit : -riemannZeta ((x : ℂ) + (T : ℂ) * I) ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr
            (Or.inl (by rw [Complex.neg_re]; linarith [hneg x (hsub hx)]))
        have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        have hlogd : HasDerivAt (fun z : ℂ ↦ Complex.log (-riemannZeta z))
            (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) ((x : ℂ) + (T : ℂ) * I) := by
          have h1 := (differentiableAt_riemannZeta hne1).hasDerivAt.neg.clog hslit
          simp only [Pi.neg_apply, neg_div_neg_eq, ← logDeriv_apply] at h1
          exact h1
        exact hasDerivAt_im_horiz hlogd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_sub]
      simp only [Complex.log_im]
      have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (by rw [Complex.neg_re]; linarith [hneg (b - δ) (hsub ⟨habδ.le, le_rfl⟩)]))
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (by rw [Complex.neg_re]; linarith [hneg (a + δ) (hsub ⟨le_rfl, habδ.le⟩)]))
      calc |(-riemannZeta (((b - δ : ℝ) : ℂ) + (T : ℂ) * I)).arg -
            (-riemannZeta (((a + δ : ℝ) : ℂ) + (T : ℂ) * I)).arg|
          ≤ |(-riemannZeta (((b - δ : ℝ) : ℂ) + (T : ℂ) * I)).arg| +
            |(-riemannZeta (((a + δ : ℝ) : ℂ) + (T : ℂ) * I)).arg| := abs_sub _ _
        _ ≤ π := by linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ld
  set C : ℝ := max M 0 + 1
  have hCpos : 0 < C := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min ((b - a) / 3) (ε / (2 * C))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  have habδ : a + δ < b - δ := by
    have h1 : δ ≤ (b - a) / 3 := min_le_left _ _
    linarith
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) volume a (a + δ) :=
    (hcont_ld.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im)
      volume (a + δ) (b - δ) :=
    (hcont_ld.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc habδ.le
  have hint3 : IntervalIntegrable
      (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) volume (b - δ) b :=
    (hcont_ld.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hsplit : ∫ x in a..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im =
      (∫ x in a..(a + δ), (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) +
      (∫ x in (a + δ)..(b - δ), (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) +
      (∫ x in (b - δ)..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3]
  have hbd1 :
      |∫ x in a..(a + δ), (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤ C * δ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (a := a) (b := a + δ)
      (f := fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) fun x hx ↦ by
        rw [uIoc_of_le (by linarith : a ≤ a + δ)] at hx
        exact (hM x ⟨hx.1.le, by linarith [hx.2]⟩).trans
          (by simp [C]; linarith [le_max_left M 0])
    simpa [Real.norm_eq_abs, abs_of_pos hδ_pos] using h1
  have hbd3 :
      |∫ x in (b - δ)..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤ C * δ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (a := b - δ) (b := b)
      (f := fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) fun x hx ↦ by
        rw [uIoc_of_le (by linarith : b - δ ≤ b)] at hx
        exact (hM x ⟨by linarith [hx.1], hx.2⟩).trans
          (by simp [C]; linarith [le_max_left M 0])
    simpa [Real.norm_eq_abs, abs_of_pos hδ_pos] using h1
  have h2Cδ : 2 * C * δ ≤ ε := by
    have h1 : δ ≤ ε / (2 * C) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  rw [hsplit]
  calc |(∫ x in a..(a + δ), (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) +
        (∫ x in (a + δ)..(b - δ), (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) +
        (∫ x in (b - δ)..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im)|
      ≤ |∫ x in a..(a + δ), (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| +
        |∫ x in (a + δ)..(b - δ), (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| +
        |∫ x in (b - δ)..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C * δ + π + C * δ := by linarith [hbd1, hinterior δ hδ_pos habδ, hbd3]
    _ ≤ π + ε := by linarith [h2Cδ]

private theorem abs_integral_logDeriv_zeta_le_of_finset {T : ℝ} (hT : 0 < T)
    (hne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (Z : Finset ℝ)
    (hZ : ∀ x ∈ Ioo (1 / 2 : ℝ) 2,
      (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re = 0 → x ∈ Z) :
    ∀ n : ℕ, ∀ a b : ℝ, 1 / 2 ≤ a → a < b → b ≤ 2 →
      (Z.filter (fun x ↦ a < x ∧ x < b)).card ≤ n →
      |∫ x in a..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| ≤
        ((n : ℝ) + 1) * π := by
  intro n
  induction n with
  | zero =>
    intro a b ha hab hb hcard
    have hempty : Z.filter (fun x ↦ a < x ∧ x < b) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hre_ne : ∀ x ∈ Ioo a b, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re ≠ 0 := by
      intro x hx h0
      have hxZ := hZ x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩ h0
      have hmem : x ∈ Z.filter (fun y ↦ a < y ∧ y < b) := Finset.mem_filter.mpr ⟨hxZ, hx⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    simpa using abs_integral_logDeriv_zeta_subinterval_le hT ha hab hb
      (fun x hx ↦ hne x ⟨ha.trans hx.1, hx.2.trans hb⟩) hre_ne
  | succ n ih =>
    intro a b ha hab hb hcard
    set S := Z.filter (fun x ↦ a < x ∧ x < b)
    rcases S.eq_empty_or_nonempty with hemp | hneS
    · have h0 : S.card ≤ n := by rw [hemp, Finset.card_empty]; exact Nat.zero_le n
      refine (ih a b ha hab hb h0).trans ?_
      have : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right this Real.pi_pos.le
    · set m : ℝ := S.min' hneS
      have hmS : m ∈ S := Finset.min'_mem S hneS
      have hma : a < m := (Finset.mem_filter.mp hmS).2.1
      have hmb : m < b := (Finset.mem_filter.mp hmS).2.2
      have hleft_empty : ∀ x ∈ Ioo a m, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re ≠ 0 := by
        intro x hx h0
        have hxS : x ∈ S := Finset.mem_filter.mpr
          ⟨hZ x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le (hx.2.trans hmb) hb⟩ h0,
            hx.1, hx.2.trans hmb⟩
        exact (not_lt_of_ge (Finset.min'_le S x hxS)) hx.2
      have hleft := abs_integral_logDeriv_zeta_subinterval_le hT ha hma (hmb.le.trans hb)
        (fun x hx ↦ hne x ⟨ha.trans hx.1, hx.2.trans (hmb.le.trans hb)⟩) hleft_empty
      have hright_card : (Z.filter (fun x ↦ m < x ∧ x < b)).card ≤ n := by
        have hsub : Z.filter (fun x ↦ m < x ∧ x < b) ⊆ S.erase m := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_erase]
          exact ⟨hx.2.1.ne', Finset.mem_filter.mpr ⟨hx.1, hma.trans hx.2.1, hx.2.2⟩⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmS] at h1
        omega
      have hright := ih m b (ha.trans hma.le) hmb hb hright_card
      have hcont_ld := continuousOn_logDeriv_zeta_horiz hT hne
      have hint1 : IntervalIntegrable
          (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) volume a m :=
        (hcont_ld.mono (Icc_subset_Icc ha (hmb.le.trans hb))).intervalIntegrable_of_Icc hma.le
      have hint2 : IntervalIntegrable
          (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) volume m b :=
        (hcont_ld.mono (Icc_subset_Icc (ha.trans hma.le) hb)).intervalIntegrable_of_Icc hmb.le
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      calc |(∫ x in a..m, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) +
            (∫ x in m..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im)|
          ≤ |∫ x in a..m, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| +
            |∫ x in m..b, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| := abs_add_le _ _
        _ ≤ π + ((n : ℝ) + 1) * π := add_le_add hleft hright
        _ = (((n + 1 : ℕ) : ℝ) + 1) * π := by push_cast; ring

private theorem card_re_zeta_zeros_le {T : ℝ} (hT : 10 ≤ T) :
    ∃ Z : Finset ℝ, (Z.card : ℝ) ≤ 4 * Real.log T + 16 ∧
      ∀ x ∈ Ioo (1 / 2 : ℝ) 2, (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re = 0 → x ∈ Z := by
  set g : ℂ → ℂ :=
    fun z ↦ (riemannZeta (z + (T : ℂ) * I) + riemannZeta (z - (T : ℂ) * I)) / 2
  have hg_real :
      ∀ x : ℝ, g (x : ℂ) = ((riemannZeta ((x : ℂ) + (T : ℂ) * I)).re : ℂ) := by
    intro x
    have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hconj_pt : (x : ℂ) - (T : ℂ) * I = conj ((x : ℂ) + (T : ℂ) * I) := by
      apply Complex.ext <;> simp
    simp only [g, hconj_pt, riemannZeta_conj hne1, Complex.add_conj]
    push_cast
    ring
  have hg_anal : AnalyticOnNhd ℂ g (Metric.closedBall (2 : ℂ) (5 / 2)) := by
    have hdiff : DifferentiableOn ℂ g (Metric.ball (2 : ℂ) 3) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzim : |z.im| < 3 := by
        have h1 := Complex.abs_im_le_norm (z - 2)
        simpa using h1.trans_lt hz
      have h1 : z + (T : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith [(abs_lt.mp hzim).1]
      have h2 : z - (T : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith [(abs_lt.mp hzim).2]
      have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (w + (T : ℂ) * I)) z :=
        (differentiableAt_riemannZeta h1).comp z
          (differentiableAt_id.add (differentiableAt_const _))
      have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (w - (T : ℂ) * I)) z :=
        (differentiableAt_riemannZeta h2).comp z
          (differentiableAt_id.sub (differentiableAt_const _))
      exact ((hd1.add hd2).div_const 2).differentiableWithinAt
    exact (hdiff.analyticOnNhd Metric.isOpen_ball).mono
      (Metric.closedBall_subset_ball (by norm_num : (5 / 2 : ℝ) < 3))
  have hg2_lb : (1 / 3 : ℝ) ≤ ‖g 2‖ := by
    have h2 : g 2 = ((riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re : ℂ) := by
      simpa using hg_real 2
    have hre := third_le_re_riemannZeta_of_two_le_re (s := (2 : ℂ) + (T : ℂ) * I) (by simp)
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hre
  have hg2_ne : g 2 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hg2_lb; linarith
  have hg_ub : ∀ z ∈ Metric.sphere (2 : ℂ) (5 / 2), ‖g z‖ ≤ 800 * T ^ 2 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre_z : -(1 / 2 : ℝ) ≤ z.re := by
      have h1 := Complex.abs_re_le_norm (z - 2)
      simp only [Complex.sub_re, Complex.re_ofNat, hz] at h1
      linarith [(abs_le.mp h1).1]
    have him_z : |z.im| ≤ 5 / 2 := by
      have h1 := Complex.abs_im_le_norm (z - 2)
      simpa [hz] using h1
    have hbound1 : ‖riemannZeta (z + (T : ℂ) * I)‖ ≤ 800 * T ^ 2 := by
      have him1 : 2 ≤ |(z + (T : ℂ) * I).im| := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        rw [abs_of_pos (by linarith [(abs_le.mp him_z).1])]
        linarith [(abs_le.mp him_z).1]
      refine (norm_riemannZeta_le_of_neg_half_le_re (by simpa using hre_z) him1).trans ?_
      have him_ub : |(z + (T : ℂ) * I).im| + 2 ≤ 2 * T := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        rw [abs_of_pos (by linarith [(abs_le.mp him_z).1])]
        linarith [(abs_le.mp him_z).2]
      have hsq : (|(z + (T : ℂ) * I).im| + 2) ^ 2 ≤ (2 * T) ^ 2 := by
        nlinarith [abs_nonneg (z + (T : ℂ) * I).im]
      nlinarith
    have hbound2 : ‖riemannZeta (z - (T : ℂ) * I)‖ ≤ 800 * T ^ 2 := by
      have him2 : 2 ≤ |(z - (T : ℂ) * I).im| := by
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        rw [abs_of_neg (by linarith [(abs_le.mp him_z).2])]
        linarith [(abs_le.mp him_z).2]
      refine (norm_riemannZeta_le_of_neg_half_le_re (by simpa using hre_z) him2).trans ?_
      have him_ub : |(z - (T : ℂ) * I).im| + 2 ≤ 2 * T := by
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        rw [abs_of_neg (by linarith [(abs_le.mp him_z).2])]
        linarith [(abs_le.mp him_z).1]
      have hsq : (|(z - (T : ℂ) * I).im| + 2) ^ 2 ≤ (2 * T) ^ 2 := by
        nlinarith [abs_nonneg (z - (T : ℂ) * I).im]
      nlinarith
    calc ‖g z‖
        = ‖riemannZeta (z + (T : ℂ) * I) + riemannZeta (z - (T : ℂ) * I)‖ / 2 := by
          simp [g]
      _ ≤ (‖riemannZeta (z + (T : ℂ) * I)‖ + ‖riemannZeta (z - (T : ℂ) * I)‖) / 2 := by
          gcongr; exact norm_add_le _ _
      _ ≤ 800 * T ^ 2 := by linarith
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (2 : ℂ)) (r := (3 / 2 : ℝ))
    (R := (5 / 2 : ℝ)) (M := 800 * T ^ 2)
    (by norm_num) (by norm_num) (by nlinarith)
    (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] using hg_anal)
    hg2_ne
    (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] using hg_ub)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hjensen
  have hjensen_ub : Real.log (800 * T ^ 2 / ‖g 2‖) / Real.log ((5 / 2 : ℝ) / (3 / 2)) ≤
      4 * Real.log T + 16 := by
    have hlog53 : (1 / 2 : ℝ) < Real.log ((5 / 2 : ℝ) / (3 / 2)) := by
      have hrat : (5 / 2 : ℝ) / (3 / 2) = 5 / 3 := by norm_num
      rw [hrat]
      have hexp : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
        have he := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_lt_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    have hlog2400 : Real.log 2400 < 8 := by
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2400 : ℝ) < Real.exp 8 := by
        have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
        have h1 : (2400 : ℝ) < (27 / 10 : ℝ) ^ 8 := by norm_num
        have h2 : (27 / 10 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        linarith
      have := Real.log_lt_log (by norm_num) hpow
      rwa [Real.log_exp] at this
    have hnum_le : Real.log (800 * T ^ 2 / ‖g 2‖) ≤ 2 * Real.log T + 8 := by
      have hdiv_le : 800 * T ^ 2 / ‖g 2‖ ≤ 2400 * T ^ 2 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hg2_lb)]
        nlinarith [hg2_lb]
      calc Real.log (800 * T ^ 2 / ‖g 2‖)
          ≤ Real.log (2400 * T ^ 2) := Real.log_le_log (by positivity) hdiv_le
        _ = Real.log 2400 + 2 * Real.log T := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
        _ ≤ 2 * Real.log T + 8 := by linarith
    calc Real.log (800 * T ^ 2 / ‖g 2‖) / Real.log ((5 / 2 : ℝ) / (3 / 2))
        ≤ (2 * Real.log T + 8) / (1 / 2) :=
          div_le_div₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)])
            hnum_le (by norm_num) hlog53.le
      _ = 4 * Real.log T + 16 := by ring
  set D := MeromorphicOn.divisor g (Metric.closedBall (2 : ℂ) (3 / 2))
  have hD_fin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hD_nn : ∀ u : ℂ, 0 ≤ D u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (hg_anal.mono (Metric.closedBall_subset_closedBall (by norm_num)))
  have hD_pos_of_zero : ∀ x ∈ Ioo (1 / 2 : ℝ) 2,
      (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re = 0 → 1 ≤ D (x : ℂ) := by
    intro x hx h0
    have hx_mem : (x : ℂ) ∈ Metric.closedBall (2 : ℂ) (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hx.2])]
      linarith [hx.1]
    have hg_anal_small : AnalyticOnNhd ℂ g (Metric.closedBall (2 : ℂ) (3 / 2)) :=
      hg_anal.mono (Metric.closedBall_subset_closedBall (by norm_num))
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hg_anal_small.meromorphicOn
      (hg_anal_small (x : ℂ) hx_mem) hx_mem]
    have hne_top : analyticOrderAt g (x : ℂ) ≠ ⊤ := by
      intro htop
      have hev := analyticOrderAt_eq_top.mp htop
      have hconn : IsPreconnected (Metric.closedBall (2 : ℂ) (5 / 2)) :=
        (convex_closedBall (2 : ℂ) (5 / 2)).isPreconnected
      have heq := hg_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
        (Metric.closedBall_subset_closedBall (by norm_num) hx_mem) hev
      exact hg2_ne (heq (Metric.mem_closedBall_self (by norm_num)))
    have hg0 : g (x : ℂ) = 0 := by rw [hg_real x, h0, Complex.ofReal_zero]
    have hne0 : analyticOrderAt g (x : ℂ) ≠ 0 := by
      rw [ne_eq, (hg_anal_small (x : ℂ) hx_mem).analyticOrderAt_eq_zero]
      exact not_not.mpr hg0
    have hnat : analyticOrderNatAt g (x : ℂ) ≠ 0 := fun hz ↦
      hne0 (by rw [← Nat.cast_analyticOrderNatAt hne_top, hz, Nat.cast_zero])
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnat
  have hZ_fin : {x : ℝ | x ∈ Ioo (1 / 2 : ℝ) 2 ∧
      (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re = 0}.Finite := by
    refine (hD_fin.preimage (Complex.ofReal_injective.injOn)).subset ?_
    intro x ⟨hx, h0⟩
    simp only [Set.mem_preimage, Function.mem_support, ne_eq]
    have h1 := hD_pos_of_zero x hx h0
    omega
  refine ⟨hZ_fin.toFinset, ?_, fun x hx h0 ↦ hZ_fin.mem_toFinset.mpr ⟨hx, h0⟩⟩
  set Z : Finset ℝ := hZ_fin.toFinset
  have hZ_sub : (Z.image (fun x : ℝ ↦ (x : ℂ)) : Set ℂ) ⊆ Function.support D := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨hxI, hx0⟩ := hZ_fin.mem_toFinset.mp hx
    have h1 := hD_pos_of_zero x hxI hx0
    simp only [Function.mem_support, ne_eq]; omega
  have hsum_int : (Z.card : ℤ) ≤ ∑ᶠ u, D u := by
    have hcard_eq : Z.card = (Z.image (fun x : ℝ ↦ (x : ℂ))).card :=
      (Finset.card_image_of_injective Z Complex.ofReal_injective).symm
    rw [hcard_eq, finsum_eq_sum_of_support_subset _ hD_fin.coe_toFinset.symm.subset]
    calc ((Z.image (fun x : ℝ ↦ (x : ℂ))).card : ℤ)
        = ∑ _u ∈ Z.image (fun x : ℝ ↦ (x : ℂ)), (1 : ℤ) := by simp
      _ ≤ ∑ u ∈ Z.image (fun x : ℝ ↦ (x : ℂ)), D u := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hxI, hx0⟩ := hZ_fin.mem_toFinset.mp hx
          exact hD_pos_of_zero x hxI hx0
      _ ≤ ∑ u ∈ hD_fin.toFinset, D u :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ hD_fin.mem_toFinset.mpr (hZ_sub hu))
            (fun u _ _ ↦ hD_nn u)
  have hcast : (Z.card : ℝ) ≤ (∑ᶠ u, D u : ℤ) := by exact_mod_cast hsum_int
  exact hcast.trans (hjensen.trans hjensen_ub)

private theorem abs_zetaZeroCount_sub_le_of_no_zeros {T : ℝ} (hT : 10 ≤ T)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T) :
    |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| ≤ 4 * Real.log T + 18 := by
  have hT_pos : 0 < T := by linarith
  obtain ⟨Z, hZ_card, hZ_mem⟩ := card_re_zeta_zeros_le hT
  have hζne_horiz :
      ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro x hx h0
    have hre_pos : 0 < ((x : ℂ) + (T : ℂ) * I).re := by simp; linarith [hx.1]
    have him_eq : ((x : ℂ) + (T : ℂ) * I).im = T := by simp
    exact hno _ (zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero h0 hre_pos) him_eq
  have hhoriz_bd := abs_integral_logDeriv_zeta_le_of_finset hT_pos hζne_horiz Z hZ_mem
    Z.card (1 / 2) 2 le_rfl (by norm_num) le_rfl (Finset.card_filter_le Z _)
  have hid := pi_mul_zetaZeroCount_eq hT_pos hno
  have harg2 : |(riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (lt_of_lt_of_le (by norm_num)
        (third_le_re_riemannZeta_of_two_le_re (s := (2 : ℂ) + (T : ℂ) * I) (by simp))))
  have hpi_eq : π * ((zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)) =
      (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg -
        ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im := by
    have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne]
    linarith [hid]
  have habs_mul : π * |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| ≤
      ((Z.card : ℝ) + 3 / 2) * π := by
    have h1 : π * |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| =
        |π * ((zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1))| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [h1, hpi_eq]
    calc |(riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg -
          ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im|
        ≤ |(riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg| +
          |∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im| :=
            abs_sub _ _
      _ ≤ π / 2 + ((Z.card : ℝ) + 1) * π := add_le_add harg2.le hhoriz_bd
      _ = ((Z.card : ℝ) + 3 / 2) * π := by ring
  have hdiv :
      |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| ≤ (Z.card : ℝ) + 3 / 2 :=
    le_of_mul_le_mul_right (by linarith [habs_mul]) Real.pi_pos
  linarith [hdiv, hZ_card]

/-- Explicit Backlund–Jensen bound for the zero-counting function: for all `10 ≤ T`,
`|N(T) - (θ(T) / π + 1)| ≤ 4 log T + 20`. -/
theorem abs_zetaZeroCount_sub_le {T : ℝ} (hT : 10 ≤ T) :
    |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| ≤ 4 * Real.log T + 20 := by
  have hfin := finite_zeros_zetaEntireCompletion_strip (T + 1)
  set S_above : Finset ℝ :=
    (hfin.toFinset.image Complex.im).filter (fun y ↦ T < y ∧ y ≤ T + 1)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp (continuous_riemannSiegelTheta.continuousAt (x := T)) π Real.pi_pos
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < min (1 / 2) δ ∧
      ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
        ¬(T < ρ.im ∧ ρ.im ≤ T + ε) := by
    have hm_pos : 0 < min (1 / 2 : ℝ) δ := lt_min (by norm_num) hδ_pos
    rcases S_above.eq_empty_or_nonempty with hemp | hne
    · refine ⟨min (1 / 2) δ / 2, by positivity, by linarith, ?_⟩
      intro ρ hρ ⟨hgt, hle⟩
      have hε_le : min (1 / 2) δ / 2 ≤ 1 / 4 := by linarith [min_le_left (1 / 2 : ℝ) δ]
      have hρ_mem : ρ ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨hρ, by rw [abs_of_pos (by linarith)]; linarith⟩
      have hmem : ρ.im ∈ S_above :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρ_mem, hgt, by linarith⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    · set y₀ := S_above.min' hne
      have hy₀_gt : T < y₀ := (Finset.mem_filter.mp (Finset.min'_mem S_above hne)).2.1
      set ε : ℝ := min (min (1 / 2) δ) (y₀ - T) / 2
      have hε_pos : 0 < ε := by
        have h2 : 0 < min (min (1 / 2) δ) (y₀ - T) := lt_min hm_pos (by linarith)
        simp only [ε]; linarith
      refine ⟨ε, hε_pos, ?_, ?_⟩
      · have h1 : min (min (1 / 2) δ) (y₀ - T) ≤ min (1 / 2) δ := min_le_left _ _
        simp only [ε]; linarith
      · intro ρ hρ ⟨hgt, hle⟩
        have hε_lt : ε < y₀ - T := by
          have h1 : min (min (1 / 2) δ) (y₀ - T) ≤ y₀ - T := min_le_right _ _
          simp only [ε]; linarith
        have hε_le1 : ε ≤ 1 / 4 := by
          have h1 : min (min (1 / 2) δ) (y₀ - T) ≤ min (1 / 2) δ := min_le_left _ _
          have h2 : min (1 / 2) δ ≤ 1 / 2 := min_le_left _ _
          simp only [ε]; linarith
        have hρ_mem : ρ ∈ hfin.toFinset :=
          hfin.mem_toFinset.mpr ⟨hρ, by rw [abs_of_pos (by linarith)]; linarith⟩
        have hmem : ρ.im ∈ S_above :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρ_mem, hgt, by linarith⟩
        exact (not_lt_of_ge (Finset.min'_le S_above ρ.im hmem)) (by linarith)
  obtain ⟨ε, hε_pos, hε_lt, hno_int⟩ := hex_eps
  set T' : ℝ := T + ε
  have hN_eq : zetaZeroCount T = zetaZeroCount T' :=
    zetaZeroCount_eq_of_no_zeros (by linarith) hno_int
  have hno_T' : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T' :=
    fun ρ hρ heq ↦ hno_int ρ hρ ⟨by linarith, heq.le⟩
  have hbd_T' := abs_zetaZeroCount_sub_le_of_no_zeros (by linarith : 10 ≤ T') hno_T'
  have hθ_diff : |riemannSiegelTheta T' - riemannSiegelTheta T| < π := by
    have hdist : dist T' T < δ := by
      rw [Real.dist_eq, show T' - T = ε by simp [T'], abs_of_pos hε_pos]
      exact lt_of_lt_of_le hε_lt (min_le_right _ _)
    simpa [Real.dist_eq] using hδ_cont hdist
  have hθ_div : |riemannSiegelTheta T' / π - riemannSiegelTheta T / π| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    exact hθ_diff.le
  have hlog_diff : Real.log T' ≤ Real.log T + 1 / 10 := by
    have hε_half : ε ≤ 1 / 2 := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
    have hratio : T' / T ≤ 1 + 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hlog_r : Real.log (T' / T) ≤ 1 / 10 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < T' / T)
      linarith
    rw [Real.log_div (by linarith) (by linarith)] at hlog_r
    linarith
  rw [hN_eq]
  have htri : |(zetaZeroCount T' : ℝ) - (riemannSiegelTheta T / π + 1)| ≤
      |(zetaZeroCount T' : ℝ) - (riemannSiegelTheta T' / π + 1)| +
        |riemannSiegelTheta T' / π - riemannSiegelTheta T / π| := by
    have h1 : (zetaZeroCount T' : ℝ) - (riemannSiegelTheta T / π + 1) =
        ((zetaZeroCount T' : ℝ) - (riemannSiegelTheta T' / π + 1)) +
          (riemannSiegelTheta T' / π - riemannSiegelTheta T / π) := by ring
    rw [h1]
    exact abs_add_le _ _
  linarith [htri, hbd_T', hθ_div, hlog_diff]

/-- Stirling-expanded explicit bound for `N(T)`: for all `10 ≤ T`,
`|N(T) - ((T / (2π)) log (T / (2π)) - T / (2π) + 7 / 8)| ≤ 4 log T + 21`. -/
theorem abs_zetaZeroCount_sub_main_le {T : ℝ} (hT : 10 ≤ T) :
    |(zetaZeroCount T : ℝ) -
      ((T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
      4 * Real.log T + 21 := by
  have hN := abs_zetaZeroCount_sub_le hT
  have hθ := abs_riemannSiegelTheta_sub_le (by linarith : 1 ≤ T)
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  have hmain : ((T / 2) * Real.log (T / (2 * π)) - T / 2 - π / 8) / π + 1 =
      (T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8 := by
    field_simp [hpi_ne]; ring
  have hθ_div : |(riemannSiegelTheta T / π + 1) -
      ((T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤ 1 := by
    rw [← hmain]
    have h1 : (riemannSiegelTheta T / π + 1) -
        (((T / 2) * Real.log (T / (2 * π)) - T / 2 - π / 8) / π + 1) =
        (riemannSiegelTheta T - ((T / 2) * Real.log (T / (2 * π)) - T / 2 - π / 8)) / π := by
      ring
    rw [h1, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    have h5T : 5 / T ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [hθ, h5T, Real.pi_gt_three]
  have htri : |(zetaZeroCount T : ℝ) -
      ((T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
      |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| +
        |(riemannSiegelTheta T / π + 1) -
          ((T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| := by
    have h1 : (zetaZeroCount T : ℝ) -
        ((T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8) =
        ((zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)) +
          ((riemannSiegelTheta T / π + 1) -
            ((T / (2 * π)) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)) := by ring
    rw [h1]
    exact abs_add_le _ _
  linarith [htri, hN, hθ_div]

end

end ExplicitPrimeAbundancy
