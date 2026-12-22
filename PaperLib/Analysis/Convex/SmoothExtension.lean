module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Convex Extensions, Breakpoint Gluing, and Exhaustions on `ℝ`

This module provides reusable one-dimensional convex-analysis and measure-theoretic utilities on
real intervals:

1. **Global $C^2$ convex extension (`ConvexOn.exists_contDiff_two_extend_Icc`)**: every function
   `f : ℝ → ℝ` that is convex and $C^2$ on a compact interval `Set.Icc p q` (`p < q`) extends to a
   globally $C^2$, globally convex function `F : ℝ → ℝ` agreeing with `f` on `Set.Icc p q`.
2. **Breakpoint convexity gluing (`ConvexOn.of_breakpoint`)**: glues convexity across an interior
   point `c ∈ (a, b)` admitting a supporting affine line on `Set.Icc a b`.
3. **Secant Lipschitz bound (`ConvexOn.lipschitzOn_Icc`)**: explicit secant Lipschitz constant on a
   compact subinterval `Set.Icc p q` strictly inside a convex set `U ⊆ ℝ`.
4. **Bi-infinite interval exhaustion (`Convex.exists_int_exhaustion`)**: strictly increasing
   `ℤ`-indexed exhaustion `(α k)_{k ∈ ℤ}` of any nonempty open convex set `U ⊆ ℝ`.
5. **Measure-theoretic witness extraction (`MeasureTheory.exists_mem_of_measure_sdiff_lt`)**:
   extracts a point in `Set.Icc p q ∩ F` whenever
   `MeasureTheory.volume (Set.Icc p q \ F) < ENNReal.ofReal (q - p)`.

## Main declarations

* `ConvexOn.exists_contDiff_two_extend_Icc`
* `ConvexOn.of_breakpoint`
* `ConvexOn.lipschitzOn_Icc`
* `Convex.exists_int_exhaustion`
* `MeasureTheory.exists_mem_of_measure_sdiff_lt`

## References

* Paweł Goldstein, Piotr Hajłasz, *$\mathbf{C^2}$-Lusin approximation of convex functions: one
  variable case*, arXiv:2505.22975 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Global $C^2$ Convex Extension from a Compact Interval -/

section SmoothExtension

private lemma convexOn_slope_le_left {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x y z : ℝ} (hxs : x ∈ s) (hys : y ∈ s) (hzs : z ∈ s) (hxy : x < y) (hyz : y ≤ z) :
    (f y - f x) / (y - x) ≤ (f z - f x) / (z - x) := by
  simpa only [slope_def_field] using
    hf.monotoneOn_slope_gt hxs ⟨hys, hxy⟩ ⟨hzs, hxy.trans_le hyz⟩ hyz

private lemma convexOn_slope_le_right {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x y z : ℝ} (hxs : x ∈ s) (hys : y ∈ s) (hzs : z ∈ s) (hxy : x ≤ y) (hyz : y < z) :
    (f z - f x) / (z - x) ≤ (f z - f y) / (z - y) := by
  have h1 := hf.monotoneOn_slope_lt hzs ⟨hxs, hxy.trans_lt hyz⟩ ⟨hys, hyz⟩ hxy
  rw [slope_def_field, slope_def_field] at h1
  have hzx : z - x ≠ 0 := (sub_pos.mpr (hxy.trans_lt hyz)).ne'
  have hxz : x - z ≠ 0 := (sub_neg.mpr (hxy.trans_lt hyz)).ne
  have hzy : z - y ≠ 0 := (sub_pos.mpr hyz).ne'
  have hyz' : y - z ≠ 0 := (sub_neg.mpr hyz).ne
  rwa [show (f z - f x) / (z - x) = (f x - f z) / (x - z) by field_simp; ring,
    show (f z - f y) / (z - y) = (f y - f z) / (y - z) by field_simp; ring]

private lemma convexOn_slope_le_of_lt {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x y z : ℝ} (hxs : x ∈ s) (hys : y ∈ s) (hzs : z ∈ s) (hxy : x < y) (hyz : y < z) :
    (f y - f x) / (y - x) ≤ (f z - f y) / (z - y) :=
  (convexOn_slope_le_left hf hxs hys hzs hxy hyz.le).trans
    (convexOn_slope_le_right hf hxs hys hzs hxy.le hyz)

private lemma deriv_le_slope_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x z : ℝ} (hxs : x ∈ s) (hzs : z ∈ s) (hdiff : DifferentiableAt ℝ f x) (hxz : x < z) :
    deriv f x ≤ (f z - f x) / (z - x) := by
  have hsl : Tendsto (fun n : ℕ ↦ slope f x (x + (z - x) / ((n : ℝ) + 2))) atTop
      (𝓝 (deriv f x)) :=
    hdiff.hasDerivAt.tendsto_slope.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (α := ℝ) (β := ℕ) (fun n : ℕ ↦ x + (z - x) / ((n : ℝ) + 2))
        (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
        (Eventually.of_forall fun n : ℕ ↦
          ne_of_gt (lt_add_of_pos_right x (div_pos (sub_pos.mpr hxz) (by positivity)))))
  exact le_of_tendsto hsl (Eventually.of_forall fun n ↦ by
    set y : ℝ := x + (z - x) / ((n : ℝ) + 2)
    have hxy : x < y := lt_add_of_pos_right x (div_pos (sub_pos.mpr hxz) (by positivity))
    have hyz : y ≤ z := by
      have h1 : (z - x) / ((n : ℝ) + 2) ≤ z - x :=
        div_le_self (sub_nonneg.mpr hxz.le) (by linarith)
      dsimp [y]; linarith
    have hys : y ∈ s := hf.1.ordConnected.out hxs hzs ⟨hxy.le, hyz⟩
    rw [slope_def_field]
    exact convexOn_slope_le_left hf hxs hys hzs hxy hyz)

private lemma slope_le_deriv_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {z x : ℝ} (hzs : z ∈ s) (hxs : x ∈ s) (hdiff : DifferentiableAt ℝ f x) (hzx : z < x) :
    (f z - f x) / (z - x) ≤ deriv f x := by
  have hslope : (f z - f x) / (z - x) = (f x - f z) / (x - z) := by
    have hne1 : z - x ≠ 0 := sub_ne_zero.mpr hzx.ne
    have hne2 : x - z ≠ 0 := sub_ne_zero.mpr hzx.ne'
    field_simp; ring
  rw [hslope]
  have hsl : Tendsto (fun n : ℕ ↦ slope f x (x - (x - z) / ((n : ℝ) + 2))) atTop
      (𝓝 (deriv f x)) :=
    hdiff.hasDerivAt.tendsto_slope.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (α := ℝ) (β := ℕ) (fun n : ℕ ↦ x - (x - z) / ((n : ℝ) + 2))
        (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
        (Eventually.of_forall fun n : ℕ ↦
          ne_of_lt (sub_lt_self x (div_pos (sub_pos.mpr hzx) (by positivity)))))
  exact ge_of_tendsto hsl (Eventually.of_forall fun n ↦ by
    set y : ℝ := x - (x - z) / ((n : ℝ) + 2)
    have hzy : z ≤ y := by
      have h1 : (x - z) / ((n : ℝ) + 2) ≤ x - z :=
        div_le_self (sub_nonneg.mpr hzx.le) (by linarith)
      dsimp [y]; linarith
    have hyx : y < x := sub_lt_self x (div_pos (sub_pos.mpr hzx) (by positivity))
    have hys : y ∈ s := hf.1.ordConnected.out hzs hxs ⟨hzy, hyx.le⟩
    rw [slope_comm, slope_def_field]
    exact convexOn_slope_le_right hf hzs hys hxs hzy hyx)

/-- **Global $C^2$ convex extension from a compact interval**: given `p < q` and a convex
$C^2$ function `f` on `Set.Icc p q`, there exists a globally $C^2$, globally convex function
`F : ℝ → ℝ` (`ContDiff ℝ 2 F ∧ ConvexOn ℝ Set.univ F`) that agrees with `f` everywhere on
`Set.Icc p q`. -/
theorem ConvexOn.exists_contDiff_two_extend_Icc {p q : ℝ} (hpq : p < q) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Icc p q) f) (hf_cd : ContDiffOn ℝ 2 f (Set.Icc p q)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ ConvexOn ℝ Set.univ F ∧ Set.EqOn F f (Set.Icc p q) := by
  set s : Set ℝ := Set.Icc p q
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hpq
  set d₁ : ℝ → ℝ := derivWithin f s
  set d₂ : ℝ → ℝ := derivWithin d₁ s
  have hf_cont : ContinuousOn f s := hf_cd.continuousOn
  have hd₁_cd : ContDiffOn ℝ 1 d₁ s := hf_cd.derivWithin hs (by norm_num)
  have hd₁_cont : ContinuousOn d₁ s := hd₁_cd.continuousOn
  have hd₂_cont : ContinuousOn d₂ s := hd₁_cd.continuousOn_derivWithin hs (by norm_num)
  have hd₁_Ioo : Set.EqOn d₁ (deriv f) (Set.Ioo p q) := fun z hz ↦
    derivWithin_of_mem_nhds
      (mem_nhds_iff.mpr ⟨Set.Ioo p q, Set.Ioo_subset_Icc_self, isOpen_Ioo, hz⟩)
  have hf_diff_Ioo : ∀ z ∈ Set.Ioo p q, DifferentiableAt ℝ f z := fun z hz ↦
    ((hf_cd.contDiffWithinAt (Set.Ioo_subset_Icc_self hz)).contDiffAt
      (mem_nhds_iff.mpr ⟨Set.Ioo p q, Set.Ioo_subset_Icc_self, isOpen_Ioo, hz⟩)).differentiableAt
      (by norm_num)
  have hd₁_mono_Ioo : MonotoneOn d₁ (Set.Ioo p q) := by
    intro x hx y hy hxy
    rw [hd₁_Ioo hx, hd₁_Ioo hy]
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hm : (x + y) / 2 ∈ Set.Ioo p q := ⟨by linarith [hx.1], by linarith [hy.2]⟩
      have hxs := Set.Ioo_subset_Icc_self hx
      have hms := Set.Ioo_subset_Icc_self hm
      have hys := Set.Ioo_subset_Icc_self hy
      have hslope_le := convexOn_slope_le_of_lt hf_conv hxs hms hys (by linarith) (by linarith)
      have hleft := deriv_le_slope_of_convexOn hf_conv hxs hms (hf_diff_Ioo x hx) (by linarith)
      have hright := slope_le_deriv_of_convexOn hf_conv hms hys (hf_diff_Ioo y hy) (by linarith)
      have hdiv_eq : (f y - f ((x + y) / 2)) / (y - (x + y) / 2) =
          (f ((x + y) / 2) - f y) / ((x + y) / 2 - y) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact hleft.trans (hslope_le.trans (hdiv_eq.symm ▸ hright))
  have hd₂_nonneg_Ioo : ∀ z ∈ Set.Ioo p q, 0 ≤ d₂ z := fun z hz ↦ by
    have heq : d₂ z = derivWithin d₁ (Set.Ioo p q) z :=
      (derivWithin_of_mem_nhds (mem_nhds_iff.mpr
        ⟨Set.Ioo p q, Set.Ioo_subset_Icc_self, isOpen_Ioo, hz⟩)).trans
        (derivWithin_of_isOpen isOpen_Ioo hz).symm
    rw [heq]
    exact MonotoneOn.derivWithin_nonneg hd₁_mono_Ioo
  set π : ℝ → ℝ := fun x ↦ max p (min q x)
  have hπ_cont : Continuous π := continuous_const.max (continuous_const.min continuous_id)
  have hπ_mem : ∀ x, π x ∈ s := fun x ↦ ⟨le_max_left p _, max_le hpq.le (min_le_left q x)⟩
  have hπ_Ioo : ∀ z ∈ Set.Ioo p q, π z = z := fun z hz ↦ by
    dsimp [π]; rw [min_eq_right hz.2.le, max_eq_right hz.1.le]
  set φ : ℝ → ℝ := fun x ↦ max 0 (d₂ (π x))
  have hφ_cont : Continuous φ := continuous_const.max (hd₂_cont.comp_continuous hπ_cont hπ_mem)
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun _ ↦ le_max_left 0 _
  have hφ_Ioo : ∀ z ∈ Set.Ioo p q, φ z = d₂ z := fun z hz ↦ by
    dsimp [φ]; rw [hπ_Ioo z hz, max_eq_right (hd₂_nonneg_Ioo z hz)]
  set G₁ : ℝ → ℝ := fun x ↦ d₁ p + ∫ t in p..x, φ t
  have hG₁_deriv : ∀ x, HasDerivAt G₁ (φ x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable p x)
      hφ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hφ_cont.continuousAt).const_add _
  have hG₁_cont : Continuous G₁ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hG₁_deriv x).continuousAt
  have hG₁_cd : ContDiff ℝ 1 G₁ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hG₁_deriv x).differentiableAt, ?_⟩
    rw [funext fun x ↦ (hG₁_deriv x).deriv]
    exact hφ_cont
  set F : ℝ → ℝ := fun x ↦ f p + ∫ t in p..x, G₁ t
  have hF_deriv : ∀ x, HasDerivAt F (G₁ x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hG₁_cont.intervalIntegrable p x)
      hG₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hG₁_cont.continuousAt).const_add _
  have hF_cd : ContDiff ℝ 2 F := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hF_deriv x).differentiableAt, by simp, ?_⟩
    rw [funext fun x ↦ (hF_deriv x).deriv]
    exact hG₁_cd
  have hF_conv : ConvexOn ℝ Set.univ F := by
    refine convexOn_of_deriv2_nonneg' convex_univ
      (fun x _ ↦ (hF_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ ?_) fun x _ ↦ ?_
    · rw [funext fun z ↦ (hF_deriv z).deriv]
      exact (hG₁_deriv x).differentiableAt.differentiableWithinAt
    · change deriv (deriv F) x ≥ 0
      rw [funext fun z ↦ (hF_deriv z).deriv, (hG₁_deriv x).deriv]
      exact hφ_nonneg x
  have hd₁_deriv_Ioo : ∀ z ∈ Set.Ioo p q, HasDerivAt d₁ (d₂ z) z := fun z hz ↦ by
    have hd : DifferentiableAt ℝ d₁ z :=
      ((hd₁_cd.contDiffWithinAt (Set.Ioo_subset_Icc_self hz)).contDiffAt
        (mem_nhds_iff.mpr ⟨Set.Ioo p q, Set.Ioo_subset_Icc_self, isOpen_Ioo, hz⟩)).differentiableAt
        (by norm_num)
    have hdd : deriv d₁ z = d₂ z :=
      (derivWithin_of_mem_nhds (mem_nhds_iff.mpr
        ⟨Set.Ioo p q, Set.Ioo_subset_Icc_self, isOpen_Ioo, hz⟩)).symm
    exact hdd ▸ hd.hasDerivAt
  have hd₁_eq_G₁ : ∀ x ∈ s, d₁ x = G₁ x := fun x hx ↦ by
    have hint : IntervalIntegrable φ volume p x := hφ_cont.intervalIntegrable p x
    have hint_d₂ : IntervalIntegrable d₂ volume p x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1] at hint
      have hcongr : Set.EqOn φ d₂ (Set.Ioo p x) :=
        fun z hz ↦ hφ_Ioo z ⟨hz.1, hz.2.trans_le hx.2⟩
      exact ((hint.mono_set Set.Ioo_subset_Ioc_self).congr_fun hcongr
        measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hd₁_cont.mono (Set.Icc_subset_Icc_right hx.2))
      (fun z hz ↦ hd₁_deriv_Ioo z ⟨hz.1, hz.2.trans_le hx.2⟩) hint_d₂
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      hG₁_cont.continuousOn (fun z _ ↦ hG₁_deriv z) hint
    have hint_eq : ∫ t in p..x, d₂ t = ∫ t in p..x, φ t := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo
        fun z hz ↦ (hφ_Ioo z ⟨hz.1, hz.2.trans_le hx.2⟩).symm
    have hG₁_p : G₁ p = d₁ p := by simp [G₁]
    linarith
  refine ⟨F, hF_cd, hF_conv, fun x hx ↦ ?_⟩
  have hint_G₁ : IntervalIntegrable G₁ volume p x := hG₁_cont.intervalIntegrable p x
  have hint_d₁ : IntervalIntegrable d₁ volume p x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1] at hint_G₁
    exact hint_G₁.congr_fun
      (fun z hz ↦ (hd₁_eq_G₁ z ⟨hz.1.le, hz.2.trans hx.2⟩).symm) measurableSet_Ioc
  have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf_cont.mono (Set.Icc_subset_Icc_right hx.2))
    (fun z hz ↦ by
      have hzIoo : z ∈ Set.Ioo p q := ⟨hz.1, hz.2.trans_le hx.2⟩
      rw [hd₁_Ioo hzIoo]
      exact (hf_diff_Ioo z hzIoo).hasDerivAt)
    hint_d₁
  have hftc_F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    hF_cd.continuous.continuousOn (fun z _ ↦ hF_deriv z) hint_G₁
  have hint_eq : ∫ t in p..x, d₁ t = ∫ t in p..x, G₁ t := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo
      fun z hz ↦ hd₁_eq_G₁ z ⟨hz.1.le, hz.2.le.trans hx.2⟩
  have hFp : F p = f p := by simp [F]
  linarith

end SmoothExtension

/-! ### 2. Breakpoint Gluing, Secant Lipschitz Bound, and Measure Witness -/

/-- Breakpoint convexity gluing: if `a < c < b`, `g` is convex on `Set.Icc a c` and on
`Set.Icc c b`, and `g c + m * (w - c) ≤ g w` for all `w ∈ Set.Icc a b`, then `g` is convex on
`Set.Icc a b`. -/
lemma ConvexOn.of_breakpoint {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {g : ℝ → ℝ} (hL : ConvexOn ℝ (Set.Icc a c) g) (hR : ConvexOn ℝ (Set.Icc c b) g)
    {m : ℝ} (hsupp : ∀ w ∈ Set.Icc a b, g c + m * (w - c) ≤ g w) :
    ConvexOn ℝ (Set.Icc a b) g := by
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y u v
  · rw [add_comm (u • x), add_comm (u • g x)]
    exact this y hy x hx v u hv hu (add_comm u v ▸ huv) (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · simp only [smul_eq_mul, ← add_mul, huv, one_mul, le_rfl]
  rcases le_total y c with hyc | hcy
  · exact hL.2 ⟨hx.1, hxy.trans hyc⟩ ⟨hy.1, hyc⟩ hu hv huv
  rcases le_total c x with hcx | hxc
  · exact hR.2 ⟨hcx, hx.2⟩ ⟨hcx.trans hxy, hy.2⟩ hu hv huv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1
    simp only [smul_eq_mul, zero_mul, zero_add, one_mul, le_rfl]
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hu1 : u = 1 := by linarith
    subst hu1
    simp only [smul_eq_mul, zero_mul, add_zero, one_mul, le_rfl]
  set z : ℝ := u * x + v * y
  have hzx_lt : x < z := by
    have h1 : x = u * x + v * x := by rw [← add_mul, huv, one_mul]
    have h2 : v * x < v * y := mul_lt_mul_of_pos_left hxy_lt hv_pos
    dsimp [z]; linarith
  have hzy_lt : z < y := by
    have h1 : y = u * y + v * y := by rw [← add_mul, huv, one_mul]
    have h2 : u * x < u * y := mul_lt_mul_of_pos_left hxy_lt hu_pos
    dsimp [z]; linarith
  have hcx_nonneg : 0 ≤ c - x := sub_nonneg.mpr hxc
  have hyc_nonneg : 0 ≤ y - c := sub_nonneg.mpr hcy
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy_lt
  set γ : ℝ := (y - c) / (y - x)
  set δ : ℝ := (c - x) / (y - x)
  have hγ : 0 ≤ γ := div_nonneg hyc_nonneg hyx_pos.le
  have hδ : 0 ≤ δ := div_nonneg hcx_nonneg hyx_pos.le
  have hγδ : γ + δ = 1 := by
    dsimp [γ, δ]; rw [← add_div, sub_add_sub_cancel, div_self hyx_pos.ne']
  have hγδ_eq : γ * x + δ * y = c := by
    dsimp [γ, δ]; field_simp [hyx_pos.ne']; ring
  have hc_supp : g c ≤ γ * g x + δ * g y := by
    have h1 := hsupp x hx
    have h2 := hsupp y hy
    have hlin : γ * (g c + m * (x - c)) + δ * (g c + m * (y - c)) = g c := by
      calc γ * (g c + m * (x - c)) + δ * (g c + m * (y - c))
          = (γ + δ) * g c + m * (γ * x + δ * y - (γ + δ) * c) := by ring
        _ = g c := by rw [hγδ, hγδ_eq]; ring
    nlinarith
  rcases le_total z c with hzc | hcz
  · have hx_lt_c : x < c := hzx_lt.trans_le hzc
    have hcx_pos : 0 < c - x := sub_pos.mpr hx_lt_c
    set α : ℝ := (c - z) / (c - x)
    set β : ℝ := (z - x) / (c - x)
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hzc) hcx_pos.le
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hzx_lt.le) hcx_pos.le
    have hαβ : α + β = 1 := by
      dsimp [α, β]; rw [← add_div, sub_add_sub_cancel, div_self hcx_pos.ne']
    have hz_eq : α * x + β * c = z := by
      dsimp [α, β]; field_simp [hcx_pos.ne']; ring
    have hconv1 : g z ≤ α * g x + β * g c := by
      simpa only [smul_eq_mul, hz_eq] using
        hL.2 ⟨hx.1, hx_lt_c.le⟩ ⟨hac.le, le_rfl⟩ hα hβ hαβ
    have hu_eq : α + β * γ = u := by
      have hv1 : v = 1 - u := by linarith
      dsimp [α, β, γ]
      rw [div_mul_div_comm, ← mul_div_mul_right (c - z) (c - x) hyx_pos.ne',
        ← add_div, div_eq_iff (mul_ne_zero hcx_pos.ne' hyx_pos.ne')]
      calc (c - z) * (y - x) + (z - x) * (y - c)
          = ((c - x) - (z - x)) * (y - x) + (z - x) * (y - c) := by ring
        _ = (c - x) * (y - x) - (z - x) * (c - x) := by ring
        _ = (c - x) * (y - x) - (v * (y - x)) * (c - x) := by
            congr 1; dsimp [z]; rw [hv1]; ring
        _ = u * ((c - x) * (y - x)) := by rw [hv1]; ring
    have hv_eq : β * δ = v := by
      dsimp [β, δ]
      rw [div_mul_div_cancel₀ hcx_pos.ne', div_eq_iff hyx_pos.ne']
      have hu1 : u = 1 - v := by linarith
      dsimp [z]; rw [hu1]; ring
    have h2 : β * g c ≤ β * (γ * g x + δ * g y) := mul_le_mul_of_nonneg_left hc_supp hβ
    have h3 : α * g x + β * (γ * g x + δ * g y) = u * g x + v * g y := by
      calc α * g x + β * (γ * g x + δ * g y)
          = (α + β * γ) * g x + (β * δ) * g y := by ring
        _ = u * g x + v * g y := by rw [hu_eq, hv_eq]
    simpa only [smul_eq_mul] using hconv1.trans ((by linarith : α * g x + β * g c ≤
      α * g x + β * (γ * g x + δ * g y)).trans_eq h3)
  · have hc_lt_y : c < y := hcz.trans_lt hzy_lt
    have hyc_pos : 0 < y - c := sub_pos.mpr hc_lt_y
    set α : ℝ := (y - z) / (y - c)
    set β : ℝ := (z - c) / (y - c)
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hzy_lt.le) hyc_pos.le
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hcz) hyc_pos.le
    have hαβ : α + β = 1 := by
      dsimp [α, β]; rw [← add_div, sub_add_sub_cancel, div_self hyc_pos.ne']
    have hz_eq : α * c + β * y = z := by
      dsimp [α, β]; field_simp [hyc_pos.ne']; ring
    have hconv1 : g z ≤ α * g c + β * g y := by
      simpa only [smul_eq_mul, hz_eq] using
        hR.2 ⟨le_rfl, hcb.le⟩ ⟨hc_lt_y.le, hy.2⟩ hα hβ hαβ
    have hu_eq : α * γ = u := by
      dsimp [α, γ]
      rw [div_mul_div_cancel₀ hyc_pos.ne', div_eq_iff hyx_pos.ne']
      have hv1 : v = 1 - u := by linarith
      dsimp [z]; rw [hv1]; ring
    have hv_eq : α * δ + β = v := by
      have hu1 : u = 1 - v := by linarith
      dsimp [α, β, δ]
      rw [div_mul_div_comm, ← mul_div_mul_right (z - c) (y - c) hyx_pos.ne',
        ← add_div, div_eq_iff (mul_ne_zero hyc_pos.ne' hyx_pos.ne')]
      calc (y - z) * (c - x) + (z - c) * (y - x)
          = (y - z) * ((y - x) - (y - c)) + ((y - c) - (y - z)) * (y - x) := by ring
        _ = (y - c) * (y - x) - (y - z) * (y - c) := by ring
        _ = (y - c) * (y - x) - (u * (y - x)) * (y - c) := by
            congr 1; dsimp [z]; rw [hu1]; ring
        _ = v * ((y - c) * (y - x)) := by rw [hu1]; ring
    have h2 : α * g c ≤ α * (γ * g x + δ * g y) := mul_le_mul_of_nonneg_left hc_supp hα
    have h3 : α * (γ * g x + δ * g y) + β * g y = u * g x + v * g y := by
      calc α * (γ * g x + δ * g y) + β * g y
          = (α * γ) * g x + (α * δ + β) * g y := by ring
        _ = u * g x + v * g y := by rw [hu_eq, hv_eq]
    simpa only [smul_eq_mul] using hconv1.trans ((by linarith : α * g c + β * g y ≤
      α * (γ * g x + δ * g y) + β * g y).trans_eq h3)

/-- Explicit secant Lipschitz bound for a convex function on `Set.Icc p q` inside `U` when
`p₀ < p` and `q < q₀` with `p₀, p, q, q₀ ∈ U`. -/
lemma ConvexOn.lipschitzOn_Icc {U : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ U f)
    {p₀ p q q₀ : ℝ} (hp₀ : p₀ ∈ U) (hp : p ∈ U) (hq : q ∈ U) (hq₀ : q₀ ∈ U)
    (hp0p : p₀ < p) (hqq0 : q < q₀) :
    ∀ u ∈ Set.Icc p q, ∀ v ∈ Set.Icc p q,
      |f u - f v| ≤
        (max |(f p - f p₀) / (p - p₀)| |(f q₀ - f q) / (q₀ - q)| + 1) * |u - v| := by
  set L : ℝ := max |(f p - f p₀) / (p - p₀)| |(f q₀ - f q) / (q₀ - q)| + 1
  have hsub : Set.Icc p q ⊆ U := fun z hz ↦ hf.1.ordConnected.out hp hq hz
  have hpair : ∀ u v : ℝ, u ∈ Set.Icc p q → v ∈ Set.Icc p q → u < v →
      |f v - f u| ≤ L * (v - u) := by
    intro u v hu hv huv
    have hlow_slope : slope f p₀ p ≤ slope f u v := by
      have h1 : slope f p₀ p ≤ slope f p₀ v :=
        hf.monotoneOn_slope_gt hp₀ ⟨hp, hp0p⟩ ⟨hsub hv, hp0p.trans (hu.1.trans_lt huv)⟩
          (hu.1.trans huv.le)
      have h2 : slope f p₀ v ≤ slope f u v := by
        rw [slope_comm f p₀ v, slope_comm f u v]
        exact hf.monotoneOn_slope_lt (hsub hv)
          ⟨hp₀, hp0p.trans (hu.1.trans_lt huv)⟩ ⟨hsub hu, huv⟩ (hp0p.le.trans hu.1)
      exact h1.trans h2
    have hhigh_slope : slope f u v ≤ slope f q q₀ := by
      have h1 : slope f u v ≤ slope f u q₀ :=
        hf.monotoneOn_slope_gt (hsub hu) ⟨hsub hv, huv⟩
          ⟨hq₀, huv.trans (hv.2.trans_lt hqq0)⟩ (hv.2.trans hqq0.le)
      have h2 : slope f u q₀ ≤ slope f q q₀ := by
        rw [slope_comm f u q₀, slope_comm f q q₀]
        exact hf.monotoneOn_slope_lt hq₀
          ⟨hsub hu, huv.trans (hv.2.trans_lt hqq0)⟩ ⟨hq, hqq0⟩ (huv.le.trans hv.2)
      exact h1.trans h2
    rw [slope_def_field, slope_def_field] at hlow_slope hhigh_slope
    have hlow_L : -L ≤ (f v - f u) / (v - u) := by
      have hle : |(f p - f p₀) / (p - p₀)| ≤ L := by
        dsimp [L]
        linarith [le_max_left |(f p - f p₀) / (p - p₀)| |(f q₀ - f q) / (q₀ - q)|]
      linarith [neg_abs_le ((f p - f p₀) / (p - p₀))]
    have hhigh_L : (f v - f u) / (v - u) ≤ L := by
      have hle : |(f q₀ - f q) / (q₀ - q)| ≤ L := by
        dsimp [L]
        linarith [le_max_right |(f p - f p₀) / (p - p₀)| |(f q₀ - f q) / (q₀ - q)|]
      linarith [le_abs_self ((f q₀ - f q) / (q₀ - q))]
    have hvu : 0 < v - u := sub_pos.mpr huv
    rw [abs_le]
    refine ⟨?_, (div_le_iff₀ hvu).mp hhigh_L⟩
    have h1 : -L * (v - u) ≤ f v - f u := by
      calc -L * (v - u) = -(L * (v - u)) := neg_mul _ _
        _ ≤ -(f u - f v) := by linarith [(le_div_iff₀ hvu).mp hlow_L]
        _ = f v - f u := neg_sub _ _
    linarith
  intro u hu v hv
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [abs_sub_comm u v, abs_sub_comm (f u) (f v), abs_of_pos (sub_pos.mpr huv)]
    exact hpair u v hu hv huv
  · simp
  · rw [abs_of_pos (sub_pos.mpr hvu)]
    exact hpair v u hv hu hvu

/-- Existence of a point of `F` inside any interval `Set.Icc p q` whose complement in
`Set.Icc p q` has Lebesgue measure strictly less than `ENNReal.ofReal (q - p)`. -/
lemma MeasureTheory.exists_mem_of_measure_sdiff_lt {p q : ℝ} (F : Set ℝ)
    (hmeas : MeasureTheory.volume (Set.Icc p q \ F) < ENNReal.ofReal (q - p)) :
    ∃ z ∈ Set.Icc p q, z ∈ F := by
  by_contra! hnot
  have hsub : Set.Icc p q ⊆ Set.Icc p q \ F := fun z hz ↦ ⟨hz, hnot z hz⟩
  have hvol : ENNReal.ofReal (q - p) ≤ MeasureTheory.volume (Set.Icc p q \ F) := by
    rw [← Real.volume_Icc]
    exact MeasureTheory.measure_mono hsub
  exact absurd (hvol.trans_lt hmeas) (lt_irrefl _)

/-! ### 3. Bi-Infinite Exhaustion of Open Convex Subsets of `ℝ` -/

section Exhaustion

private noncomputable def rightExhaust (U : Set ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
      let prev := rightExhaust U x₀ n
      let _ := Classical.propDecidable
      if BddAbove U then (prev + sSup U) / 2 else prev + 1

private lemma rightExhaust_zero (U : Set ℝ) (x₀ : ℝ) : rightExhaust U x₀ 0 = x₀ := rfl

private lemma rightExhaust_succ_of_bddAbove {U : Set ℝ} (_h : BddAbove U) (x₀ : ℝ) (n : ℕ) :
    rightExhaust U x₀ (n + 1) = (rightExhaust U x₀ n + sSup U) / 2 := by
  dsimp [rightExhaust]; split_ifs; rfl

private lemma rightExhaust_succ_of_not_bddAbove {U : Set ℝ} (_h : ¬ BddAbove U) (x₀ : ℝ) (n : ℕ) :
    rightExhaust U x₀ (n + 1) = rightExhaust U x₀ n + 1 := by
  dsimp [rightExhaust]; split_ifs; rfl

private lemma exists_nat_right_exhaustion {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    ∃ R : ℕ → ℝ, R 0 = x₀ ∧ (∀ n, R n < R (n + 1)) ∧ (∀ n, R n ∈ U) ∧
      (∀ y ∈ U, ∃ n, y < R n) := by
  have hmem : ∀ n, rightExhaust U x₀ n ∈ U := by
    intro n
    induction n with
    | zero => simpa [rightExhaust_zero] using hx₀
    | succ n ih =>
      by_cases hbdd : BddAbove U
      · rw [rightExhaust_succ_of_bddAbove hbdd]
        obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hU_open _ ih
        have hmid : rightExhaust U x₀ n + r / 2 ∈ U := hr_ball (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
          exact half_lt_self hr)
        have hlt_sup : rightExhaust U x₀ n < sSup U :=
          lt_of_lt_of_le (by linarith) (le_csSup hbdd hmid)
        obtain ⟨y, hyU, hy⟩ := exists_lt_of_lt_csSup ⟨_, ih⟩
          (by linarith : (rightExhaust U x₀ n + sSup U) / 2 < sSup U)
        exact hU_conv.ordConnected.out ih hyU ⟨by linarith, hy.le⟩
      · rw [rightExhaust_succ_of_not_bddAbove hbdd]
        obtain ⟨y, hyU, hy⟩ := not_bddAbove_iff.mp hbdd (rightExhaust U x₀ n + 1)
        exact hU_conv.ordConnected.out ih hyU ⟨by linarith, hy.le⟩
  have hlt : ∀ n, rightExhaust U x₀ n < rightExhaust U x₀ (n + 1) := by
    intro n
    by_cases hbdd : BddAbove U
    · rw [rightExhaust_succ_of_bddAbove hbdd]
      obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hU_open _ (hmem n)
      have hmid : rightExhaust U x₀ n + r / 2 ∈ U := hr_ball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        exact half_lt_self hr)
      have hlt_sup : rightExhaust U x₀ n < sSup U :=
        lt_of_lt_of_le (by linarith) (le_csSup hbdd hmid)
      linarith
    · rw [rightExhaust_succ_of_not_bddAbove hbdd]
      linarith
  refine ⟨rightExhaust U x₀, rightExhaust_zero U x₀, hlt, hmem, fun y hyU ↦ ?_⟩
  by_cases hbdd : BddAbove U
  · obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hU_open y hyU
    have hy_mid : y + r / 2 ∈ U := hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    have hy_sup : y < sSup U := lt_of_lt_of_le (by linarith) (le_csSup hbdd hy_mid)
    have hgap : ∀ n : ℕ, sSup U - rightExhaust U x₀ n = (sSup U - x₀) / (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp [rightExhaust_zero]
      | succ n ih =>
        rw [rightExhaust_succ_of_bddAbove hbdd]
        have h2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ 2 n
        rw [h2, ← div_div, ← ih]
        ring
    have hpos_gap : 0 < sSup U - y := sub_pos.mpr hy_sup
    have hx₀_sup : 0 ≤ sSup U - x₀ := sub_nonneg.mpr (le_csSup hbdd hx₀)
    have hpow : ∀ m : ℕ, ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ihk =>
        have h1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast; linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < (sSup U - y) / (sSup U - x₀ + 1))
    refine ⟨N, ?_⟩
    have h1 : (sSup U - x₀) / (2 : ℝ) ^ N < sSup U - y := by
      have hdiv1 : (sSup U - x₀) / (2 : ℝ) ^ N ≤ (sSup U - x₀) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left hx₀_sup (by positivity) (hpow N)
      have hdiv2 : (sSup U - x₀) / ((N : ℝ) + 1) < sSup U - y := by
        calc (sSup U - x₀) / ((N : ℝ) + 1)
            ≤ (sSup U - x₀ + 1) / ((N : ℝ) + 1) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (sSup U - x₀ + 1) * (1 / ((N : ℝ) + 1)) := by ring
          _ < (sSup U - x₀ + 1) * ((sSup U - y) / (sSup U - x₀ + 1)) :=
              mul_lt_mul_of_pos_left hN (by positivity)
          _ = sSup U - y := by field_simp
      exact hdiv1.trans_lt hdiv2
    linarith [hgap N]
  · have hform : ∀ n : ℕ, rightExhaust U x₀ n = x₀ + n := by
      intro n
      induction n with
      | zero => simp [rightExhaust_zero]
      | succ n ih =>
        rw [rightExhaust_succ_of_not_bddAbove hbdd, ih]
        push_cast; ring
    obtain ⟨N, hN⟩ := exists_nat_gt (y - x₀)
    refine ⟨N, ?_⟩
    rw [hform N]
    linarith

/-- Exhausts any nonempty open convex set `U : Set ℝ` by a bi-infinite strictly increasing
sequence `α : ℤ → ℝ` (`StrictMono α`, `∀ k, α k ∈ U`, and `∀ y ∈ U, ∃ k, α k ≤ y ∧ y < α (k + 1)`).
-/
lemma Convex.exists_int_exhaustion {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) :
    ∃ α : ℤ → ℝ, StrictMono α ∧ (∀ k : ℤ, α k ∈ U) ∧
      ∀ y ∈ U, ∃ k : ℤ, α k ≤ y ∧ y < α (k + 1) := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨R, hR0, hR_lt, hR_mem, hR_exh⟩ := exists_nat_right_exhaustion hU_open hU_conv hx₀
  obtain ⟨L_neg, hL0, hL_lt, hL_mem, hL_exh⟩ :=
    exists_nat_right_exhaustion hU_open.neg hU_conv.neg (neg_mem_neg.mpr hx₀)
  let L : ℕ → ℝ := fun n ↦ - L_neg n
  have hL_anti : ∀ n : ℕ, L (n + 1) < L n := fun n ↦ neg_lt_neg (hL_lt n)
  have hL_in_U : ∀ n : ℕ, L n ∈ U := fun n ↦ by dsimp [L]; simpa using hL_mem n
  have hL_exh' : ∀ y ∈ U, ∃ n : ℕ, L n < y := fun y hy ↦ by
    obtain ⟨n, hn⟩ := hL_exh (-y) (neg_mem_neg.mpr hy)
    exact ⟨n, by dsimp [L]; linarith⟩
  let α : ℤ → ℝ := fun k ↦ match k with
    | Int.ofNat n => R n
    | Int.negSucc n => L (n + 1)
  have hstep : ∀ k : ℤ, α k < α (k + 1) := by
    intro k
    cases k with
    | ofNat n => exact hR_lt n
    | negSucc n =>
      cases n with
      | zero =>
        change L 1 < R 0
        rw [hR0, show x₀ = L 0 by dsimp [L]; rw [hL0, neg_neg]]
        exact hL_anti 0
      | succ m => exact hL_anti (m + 1)
  have hmono : StrictMono α := strictMono_int_of_lt_succ hstep
  have hmem : ∀ k : ℤ, α k ∈ U := fun k ↦ match k with
    | Int.ofNat n => hR_mem n
    | Int.negSucc n => hL_in_U (n + 1)
  refine ⟨α, hmono, hmem, fun y hy ↦ ?_⟩
  rcases le_or_gt x₀ y with hxy | hyx
  · obtain ⟨N, hN⟩ := hR_exh y hy
    have hex_nat : ∀ M : ℕ, x₀ ≤ y → y < R M → ∃ m : ℕ, R m ≤ y ∧ y < R (m + 1) := by
      intro M
      induction M with
      | zero => intro h1 h2; linarith [hR0 ▸ h2]
      | succ k ih =>
        intro h1 h2
        rcases le_or_gt (R k) y with hky | hyk
        · exact ⟨k, hky, h2⟩
        · exact ih h1 hyk
    obtain ⟨m, hm1, hm2⟩ := hex_nat N hxy hN
    exact ⟨(m : ℤ), hm1, hm2⟩
  · obtain ⟨N, hN⟩ := hL_exh' y hy
    have hex_neg : ∀ M : ℕ, L M ≤ y → ∃ m : ℕ, L (m + 1) ≤ y ∧ y < L m := by
      intro M
      induction M with
      | zero =>
        intro h1
        have h0 : L 0 = x₀ := by dsimp [L]; rw [hL0, neg_neg]
        linarith
      | succ k ih =>
        intro h1
        rcases lt_or_ge y (L k) with hyk | hky
        · exact ⟨k, h1, hyk⟩
        · exact ih hky
    obtain ⟨m, hm1, hm2⟩ := hex_neg N hN.le
    refine ⟨Int.negSucc m, hm1, ?_⟩
    cases m with
    | zero =>
      change y < R 0
      rw [hR0]
      exact hyx
    | succ k =>
      change y < L (k + 1)
      exact hm2

end Exhaustion

end
