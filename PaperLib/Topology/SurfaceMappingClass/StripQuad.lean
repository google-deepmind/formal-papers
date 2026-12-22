module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusBrickWall

import Mathlib.Analysis.Convex.Segment

/-!
# Non-Crossing Strip Spanning Arcs and Strip Quadrilaterals

Planar topological primitives on the horizontal strip `ℝ × [0, 1] ⊆ ℂ`:

- `TopologicalSpace.dirPath`: direction path `t ↦ γ t / ‖γ t‖` in `Circle` for a
  nonvanishing planar path.
- `TopologicalSpace.strip_spanning_arcs_top_lt`: two disjoint simple arcs spanning `ℝ × [0, 1]`
  from `y = 0` to `y = 1` preserve their left-to-right order from bottom to top.
- `TopologicalSpace.stripQuadBdy`, `TopologicalSpace.stripQuad_isJordanCurve`,
  `TopologicalSpace.stripQuad_jordanInside_im_mem_Ioo`,
  `TopologicalSpace.stripQuad_arc_subset_jordanOutside`, and
  `TopologicalSpace.stripQuad_filledHull_inter_disjoint`: the Jordan quadrilateral bounded by two
  consecutive spanning arcs in `ℝ × [0, 1]` and its pairwise disjointness across ordered families
  of spanning arcs.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

section StripSpanning

private lemma stripArc_im_mem_Icc {α : C(I, ℂ)}
    (h0 : (α 0).im = 0) (h1 : (α 1).im = 1)
    (hopen : ∀ t ∈ Ioo (0 : I) 1, (α t).im ∈ Ioo (0 : ℝ) 1) (t : I) :
    (α t).im ∈ Icc (0 : ℝ) 1 := by
  by_cases ht0 : t = 0
  · subst ht0; simp [h0]
  · by_cases ht1 : t = 1
    · subst ht1; simp [h1]
    · have ht := hopen t ⟨lt_of_le_of_ne t.property.1
        (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
      exact ⟨ht.1.le, ht.2.le⟩

private lemma stripArc_eq_zero_of_im_eq_zero {α : C(I, ℂ)}
    (h1 : (α 1).im = 1) (hopen : ∀ t ∈ Ioo (0 : I) 1, (α t).im ∈ Ioo (0 : ℝ) 1)
    {t : I} (ht : (α t).im = 0) : t = 0 := by
  by_contra h0
  by_cases ht1 : t = 1
  · subst ht1; linarith
  · linarith [(hopen t ⟨lt_of_le_of_ne t.property.1
      (Ne.symm h0), lt_of_le_of_ne t.property.2 ht1⟩).1]

private lemma stripArc_eq_one_of_im_eq_one {α : C(I, ℂ)}
    (h0 : (α 0).im = 0) (hopen : ∀ t ∈ Ioo (0 : I) 1, (α t).im ∈ Ioo (0 : ℝ) 1)
    {t : I} (ht : (α t).im = 1) : t = 1 := by
  by_contra h1
  by_cases ht0 : t = 0
  · subst ht0; linarith
  · linarith [(hopen t ⟨lt_of_le_of_ne t.property.1
      (Ne.symm ht0), lt_of_le_of_ne t.property.2 h1⟩).2]

/-- Construct an element of `Circle` from a complex number of unit norm. -/
def mkCircle (z : ℂ) (hz : ‖z‖ = 1) : Circle :=
  ⟨z, by simp [Submonoid.unitSphere, hz]⟩

/-- Direction path `t ↦ γ t / ‖γ t‖` in `Circle` for a nonvanishing planar path. -/
def dirPath {a b : ℂ} (γ : Path a b) (h0 : ∀ t, γ t ≠ 0) :
    Path (mkCircle (a / ‖a‖) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (γ.source ▸ h0 0))]))
      (mkCircle (b / ‖b‖) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (γ.target ▸ h0 1))])) where
  toFun t := mkCircle (γ t / ‖γ t‖) (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (h0 t))])
  continuous_toFun :=
    (γ.continuous.div (Complex.continuous_ofReal.comp γ.continuous.norm)
      fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h0 t))).subtype_mk _
  source' := Subtype.ext (by simp [mkCircle, γ.source])
  target' := Subtype.ext (by simp [mkCircle, γ.target])

@[simp]
theorem coe_dirPath_apply {a b : ℂ} (γ : Path a b) (h0 : ∀ t, γ t ≠ 0) (t : I) :
    (dirPath γ h0 t : ℂ) = γ t / ‖γ t‖ := rfl

private lemma dirPath_trans_apply {a b c : ℂ} (p : Path a b) (q : Path b c)
    (hp : ∀ t, p t ≠ 0) (hq : ∀ t, q t ≠ 0) (hpq : ∀ t, (p.trans q) t ≠ 0) (t : I) :
    dirPath (p.trans q) hpq t = ((dirPath p hp).trans (dirPath q hq)) t := by
  apply Subtype.ext
  rw [coe_dirPath_apply, Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

private lemma angleChange_dirPath_pos_of_re_pos {a b : ℂ} (γ : Path a b)
    (hre : ∀ t, 0 < (γ t).re) (ha_im : a.im < 0) (hb_im : 0 < b.im) :
    0 < Circle.angleChange (dirPath γ fun t h ↦ by have := hre t; simp [h] at this) := by
  have h0 : ∀ t, γ t ≠ 0 := fun t h ↦ by have := hre t; simp [h] at this
  have hcont : Continuous fun t : I ↦ Complex.arg (γ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hre t)))).comp
      γ.continuous.continuousAt
  have hexp : ∀ t : I, Circle.exp (Complex.arg (γ t)) = dirPath γ h0 t := by
    intro t
    apply Subtype.ext
    rw [Circle.coe_exp, coe_dirPath_apply]
    have hmul := Complex.norm_mul_exp_arg_mul_I (γ t)
    have hn : (‖γ t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h0 t))
    exact eq_div_of_mul_eq hn (by rw [mul_comm, hmul])
  rw [Circle.angleChange_eq_sub _ hcont hexp, γ.source, γ.target]
  have harg_a : Complex.arg a < 0 := Complex.arg_neg_iff.mpr ha_im
  have harg_b : 0 < Complex.arg b := by
    have hnn : 0 ≤ Complex.arg b := Complex.arg_nonneg_iff.mpr hb_im.le
    have hne : Complex.arg b ≠ 0 := fun h ↦ by
      have hsin := Complex.sin_arg b
      rw [h, Real.sin_zero] at hsin
      have hbn : 0 < ‖b‖ := norm_pos_iff.mpr (γ.target ▸ h0 1)
      have : b.im = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right hbn.ne'
      linarith
    exact lt_of_le_of_ne hnn hne.symm
  linarith

private lemma angleChange_dirPath_mul_circle {a b : ℂ} (γ : Path a b) (h0 : ∀ t, γ t ≠ 0)
    (c : Circle) :
    Circle.angleChange (dirPath (γ.map (continuous_const_mul (c : ℂ)))
      fun t h ↦ mul_ne_zero (Circle.coe_ne_zero c) (h0 t) h) =
    Circle.angleChange (dirPath γ h0) := by
  obtain ⟨θ, hθ⟩ := Circle.exists_lift (dirPath γ h0)
  rw [Circle.angleChange_eq_sub _ θ.continuous hθ]
  let θ' : I → ℝ := fun t ↦ Complex.arg (c : ℂ) + θ t
  have hθ' : Continuous θ' := continuous_const.add θ.continuous
  have hexp : ∀ t : I, Circle.exp (θ' t) =
      dirPath (γ.map (continuous_const_mul (c : ℂ)))
        (fun t h ↦ mul_ne_zero (Circle.coe_ne_zero c) (h0 t) h) t := by
    intro t
    dsimp only [θ']
    rw [Circle.exp_add, Circle.exp_arg, hθ t]
    apply Subtype.ext
    change (c : ℂ) * (γ t / ‖γ t‖) = ((c : ℂ) * γ t) / ‖(c : ℂ) * γ t‖
    rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  rw [Circle.angleChange_eq_sub _ hθ' hexp]
  dsimp only [θ']; ring

private lemma mem_jordanInside_of_four_halfPlanes {p₀ a b c d : ℂ}
    (γ₁ : Path a b) (γ₂ : Path b c) (γ₃ : Path c d) (γ₄ : Path d a)
    (hJ : IsJordanCurve (range ((γ₁.trans γ₂).trans (γ₃.trans γ₄))))
    (h1 : ∀ t, p₀.re < (γ₁ t).re) (h2 : ∀ t, p₀.im < (γ₂ t).im)
    (h3 : ∀ t, (γ₃ t).re < p₀.re) (h4 : ∀ t, (γ₄ t).im < p₀.im) :
    p₀ ∈ jordanInside (range ((γ₁.trans γ₂).trans (γ₃.trans γ₄))) := by
  let shift : ℂ ≃ₜ ℂ := Homeomorph.subRight p₀
  let γ : Path a a := (γ₁.trans γ₂).trans (γ₃.trans γ₄)
  let δ : Path (a - p₀) (a - p₀) := γ.map shift.continuous
  have hδ_range : range δ = shift '' range γ := by
    ext z
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨γ t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  have hδJ : IsJordanCurve (range δ) := hδ_range ▸ hJ.image_homeomorph shift
  let δ₁ : Path (a - p₀) (b - p₀) := γ₁.map shift.continuous
  let δ₂ : Path (b - p₀) (c - p₀) := γ₂.map shift.continuous
  let δ₃ : Path (c - p₀) (d - p₀) := γ₃.map shift.continuous
  let δ₄ : Path (d - p₀) (a - p₀) := γ₄.map shift.continuous
  have h1_0 : ∀ t, δ₁ t ≠ 0 := fun t h ↦ by
    have := h1 t; have hre := congrArg Complex.re h
    change (γ₁ t - p₀).re = 0 at hre; simp at hre; linarith
  have h2_0 : ∀ t, δ₂ t ≠ 0 := fun t h ↦ by
    have := h2 t; have him := congrArg Complex.im h
    change (γ₂ t - p₀).im = 0 at him; simp at him; linarith
  have h3_0 : ∀ t, δ₃ t ≠ 0 := fun t h ↦ by
    have := h3 t; have hre := congrArg Complex.re h
    change (γ₃ t - p₀).re = 0 at hre; simp at hre; linarith
  have h4_0 : ∀ t, δ₄ t ≠ 0 := fun t h ↦ by
    have := h4 t; have him := congrArg Complex.im h
    change (γ₄ t - p₀).im = 0 at him; simp at him; linarith
  have h12_0 : ∀ t, (δ₁.trans δ₂) t ≠ 0 := fun t ↦ by
    rw [Path.trans_apply]; split_ifs <;> [exact h1_0 _; exact h2_0 _]
  have h34_0 : ∀ t, (δ₃.trans δ₄) t ≠ 0 := fun t ↦ by
    rw [Path.trans_apply]; split_ifs <;> [exact h3_0 _; exact h4_0 _]
  have hδ_eq : ∀ t, δ t = ((δ₁.trans δ₂).trans (δ₃.trans δ₄)) t := fun t ↦ by
    change shift (γ t) = _
    dsimp only [γ]
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h
    · rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl
    · rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl
  have hδ_0 : ∀ t, δ t ≠ 0 := fun t ↦ by
    rw [hδ_eq t, Path.trans_apply]; split_ifs <;> [exact h12_0 _; exact h34_0 _]
  have ha_im : (a - p₀).im < 0 := by
    have := h4 1; rw [γ₄.target] at this; simp; linarith
  have hb_im : 0 < (b - p₀).im := by
    have := h2 0; rw [γ₂.source] at this; simp; linarith
  have hb_re : 0 < (b - p₀).re := by
    have := h1 1; rw [γ₁.target] at this; simp; linarith
  have hc_re : (c - p₀).re < 0 := by
    have := h3 0; rw [γ₃.source] at this; simp; linarith
  have hc_im : 0 < (c - p₀).im := by
    have := h2 1; rw [γ₂.target] at this; simp; linarith
  have hd_im : (d - p₀).im < 0 := by
    have := h4 0; rw [γ₄.source] at this; simp; linarith
  have hd_re : (d - p₀).re < 0 := by
    have := h3 1; rw [γ₃.target] at this; simp; linarith
  have ha_re : 0 < (a - p₀).re := by
    have := h1 0; rw [γ₁.source] at this; simp; linarith
  have hp1 : 0 < Circle.angleChange (dirPath δ₁ h1_0) :=
    angleChange_dirPath_pos_of_re_pos δ₁
      (fun t ↦ by change 0 < (γ₁ t - p₀).re; simp; linarith [h1 t]) ha_im hb_im
  simp only [sub_re, sub_im] at ha_im hb_im hb_re hc_re hc_im hd_im hd_re ha_re
  have hp2 : 0 < Circle.angleChange (dirPath δ₂ h2_0) := by
    let c2 : Circle := mkCircle (-Complex.I) (by simp)
    rw [← angleChange_dirPath_mul_circle δ₂ h2_0 c2]
    exact angleChange_dirPath_pos_of_re_pos _
      (fun t ↦ by change 0 < ((-Complex.I) * (γ₂ t - p₀)).re; simp; linarith [h2 t])
      (by change ((-Complex.I) * (b - p₀)).im < 0; simp; linarith)
      (by change 0 < ((-Complex.I) * (c - p₀)).im; simp; linarith)
  have hp3 : 0 < Circle.angleChange (dirPath δ₃ h3_0) := by
    let c3 : Circle := mkCircle (-1) (by simp)
    rw [← angleChange_dirPath_mul_circle δ₃ h3_0 c3]
    exact angleChange_dirPath_pos_of_re_pos _
      (fun t ↦ by change 0 < ((-1 : ℂ) * (γ₃ t - p₀)).re; simp; linarith [h3 t])
      (by change ((-1 : ℂ) * (c - p₀)).im < 0; simp; linarith)
      (by change 0 < ((-1 : ℂ) * (d - p₀)).im; simp; linarith)
  have hp4 : 0 < Circle.angleChange (dirPath δ₄ h4_0) := by
    let c4 : Circle := mkCircle Complex.I (by simp)
    rw [← angleChange_dirPath_mul_circle δ₄ h4_0 c4]
    exact angleChange_dirPath_pos_of_re_pos _
      (fun t ↦ by change 0 < (Complex.I * (γ₄ t - p₀)).re; simp; linarith [h4 t])
      (by change (Complex.I * (d - p₀)).im < 0; simp; linarith)
      (by change 0 < (Complex.I * (a - p₀)).im; simp; linarith)
  have hu_eq : Circle.angleChange (dirPath δ hδ_0) =
      Circle.angleChange (dirPath δ₁ h1_0) + Circle.angleChange (dirPath δ₂ h2_0) +
      Circle.angleChange (dirPath δ₃ h3_0) + Circle.angleChange (dirPath δ₄ h4_0) := by
    have hcongr := Circle.angleChange_congr (dirPath δ hδ_0)
      (((dirPath δ₁ h1_0).trans (dirPath δ₂ h2_0)).trans
        ((dirPath δ₃ h3_0).trans (dirPath δ₄ h4_0))) (fun t ↦ by
        have hstep1 : dirPath δ hδ_0 t =
            dirPath ((δ₁.trans δ₂).trans (δ₃.trans δ₄))
              (fun s ↦ hδ_eq s ▸ hδ_0 s) t :=
          Subtype.ext (by simp only [coe_dirPath_apply, hδ_eq t])
        rw [hstep1, dirPath_trans_apply _ _ h12_0 h34_0]
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs with hs
        · exact dirPath_trans_apply δ₁ δ₂ h1_0 h2_0 h12_0 _
        · exact dirPath_trans_apply δ₃ δ₄ h3_0 h4_0 h34_0 _)
    rw [hcongr, Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_trans]
    ring
  have hdeg_ne : Circle.degree (dirPath δ hδ_0) ≠ 0 := by
    intro hzero
    have h0' := Circle.angleChange_eq_degree_mul (dirPath δ hδ_0)
    rw [hzero, Int.cast_zero, zero_mul, hu_eq] at h0'
    linarith
  have h0in : (0 : ℂ) ∈ jordanInside (range δ) :=
    mem_jordanInside_of_degree_ne_zero δ hδJ hδ_0 (dirPath δ hδ_0) (fun _ ↦ rfl) hdeg_ne
  have hsp : shift p₀ = 0 := by simp [shift]
  rw [← hsp, hδ_range, mem_jordanInside_image_homeomorph_iff] at h0in
  exact h0in

/-- Coordinate bounds along a planar line segment. -/
theorem mem_segment_re_im_bounds {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    min a.re b.re ≤ z.re ∧ z.re ≤ max a.re b.re ∧
    min a.im b.im ≤ z.im ∧ z.im ≤ max a.im b.im := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im,
    mul_im, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [min_le_left a.re b.re, min_le_right a.re b.re]
  · nlinarith [le_max_left a.re b.re, le_max_right a.re b.re]
  · nlinarith [min_le_left a.im b.im, min_le_right a.im b.im]
  · nlinarith [le_max_left a.im b.im, le_max_right a.im b.im]

/-- Constant real part along a vertical segment. -/
theorem mem_segment_re_eq {a b z : ℂ} (hz : z ∈ segment ℝ a b) (h : a.re = b.re) :
    z.re = a.re := by
  have hb := mem_segment_re_im_bounds hz
  rw [h, min_self, max_self] at hb
  linarith [hb.1, hb.2.1]

/-- Constant imaginary part along a horizontal segment. -/
theorem mem_segment_im_eq {a b z : ℂ} (hz : z ∈ segment ℝ a b) (h : a.im = b.im) :
    z.im = a.im := by
  have hb := mem_segment_re_im_bounds hz
  rw [h, min_self, max_self] at hb
  linarith [hb.2.2.1, hb.2.2.2]

private lemma mem_jordanOutside_of_im_lt {C : Set ℂ} (hC : IsJordanCurve C) {y₀ : ℝ}
    (hCy : ∀ z ∈ C, y₀ ≤ z.im) {w : ℂ} (hw : w.im < y₀) : w ∈ jordanOutside C := by
  let U : Set ℂ := {z : ℂ | z.im < y₀}
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change (a • x + b • y).im < y₀
    simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hx' : x.im < y₀ := hx
    have hy' : y.im < y₀ := hy
    by_cases ha0 : a = 0
    · subst ha0; have : b = 1 := by linarith
      subst this; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc a * x.im + b * y.im < a * y₀ + b * y₀ :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha_pos)
              (mul_le_mul_of_nonneg_left hy'.le hb)
        _ = (a + b) * y₀ := by ring
        _ = y₀ := by rw [hab, one_mul]
  have hU_disj : Disjoint U C := disjoint_left.mpr fun z hz hzc ↦
    not_lt_of_ge (hCy z hzc) hz
  rcases hC.subset_jordanInside_or_jordanOutside hU_conv.isPreconnected hU_disj with hin | hout
  · exfalso
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hC.isBounded_jordanInside
    set m : ℝ := min (y₀ - 1) (-(|R| + 1))
    let z₀ : ℂ := (m : ℂ) * Complex.I
    have hz₀U : z₀ ∈ U := by
      change z₀.im < y₀
      simp only [z₀, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hnorm := hR z₀ (hin hz₀U)
    have hm_le : m ≤ -(|R| + 1) := min_le_right _ _
    have hm_np : m ≤ 0 := by linarith [abs_nonneg R]
    have hnz : |R| + 1 ≤ ‖z₀‖ := by
      rw [show ‖z₀‖ = |m| by simp [z₀], abs_of_nonpos hm_np]
      linarith
    linarith [le_abs_self R]
  · exact hout hw

private lemma mem_jordanOutside_of_im_gt {C : Set ℂ} (hC : IsJordanCurve C) {y₀ : ℝ}
    (hCy : ∀ z ∈ C, z.im ≤ y₀) {w : ℂ} (hw : y₀ < w.im) : w ∈ jordanOutside C := by
  have hC' : IsJordanCurve ((Homeomorph.neg ℂ) '' C) := hC.image_homeomorph (Homeomorph.neg ℂ)
  have hneg : (Homeomorph.neg ℂ) w ∈ jordanOutside ((Homeomorph.neg ℂ) '' C) := by
    refine mem_jordanOutside_of_im_lt hC' (y₀ := -y₀) ?_ (by simp; linarith)
    rintro z ⟨u, hu, rfl⟩
    change -y₀ ≤ (-u).im
    simp; linarith [hCy u hu]
  rwa [mem_jordanOutside_image_homeomorph_iff] at hneg

/-- **Non-crossing order in the horizontal strip**: two disjoint injective arcs spanning
`ℝ × [0, 1]` from `y = 0` to `y = 1` preserve their left-to-right order at `y = 1`. -/
theorem strip_spanning_arcs_top_lt {α₁ α₂ : C(I, ℂ)}
    (hα₁_inj : Function.Injective α₁) (_hα₂_inj : Function.Injective α₂)
    (hα₁0 : (α₁ 0).im = 0) (hα₁1 : (α₁ 1).im = 1)
    (hα₁_open : ∀ t ∈ Ioo (0 : I) 1, (α₁ t).im ∈ Ioo (0 : ℝ) 1)
    (hα₂0 : (α₂ 0).im = 0) (hα₂1 : (α₂ 1).im = 1)
    (hα₂_open : ∀ t ∈ Ioo (0 : I) 1, (α₂ t).im ∈ Ioo (0 : ℝ) 1)
    (hdisj : Disjoint (range α₁) (range α₂))
    (hbot : (α₁ 0).re < (α₂ 0).re) :
    (α₁ 1).re < (α₂ 1).re := by
  by_contra hle
  push Not at hle
  have htop_ne : (α₂ 1).re ≠ (α₁ 1).re := fun heq ↦
    disjoint_left.mp hdisj (mem_range_self 1)
      (by rw [show α₁ 1 = α₂ 1 from Complex.ext heq.symm (hα₁1.trans hα₂1.symm)]
          exact mem_range_self 1)
  have htop : (α₂ 1).re < (α₁ 1).re := lt_of_le_of_ne hle htop_ne
  set a : ℝ := (α₁ 0).re
  set b : ℝ := (α₁ 1).re
  set c : ℝ := (α₂ 0).re
  set d : ℝ := (α₂ 1).re
  have hα₁_im : ∀ t : I, (α₁ t).im ∈ Icc (0 : ℝ) 1 :=
    stripArc_im_mem_Icc hα₁0 hα₁1 hα₁_open
  have hα₂_im : ∀ t : I, (α₂ t).im ∈ Icc (0 : ℝ) 1 :=
    stripArc_im_mem_Icc hα₂0 hα₂1 hα₂_open
  have hcomp : IsCompact (range α₁ ∪ range α₂) :=
    (isCompact_range α₁.continuous).union (isCompact_range α₂.continuous)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  set L : ℝ := -(|R| + 1)
  have hL_lt : ∀ z ∈ range α₁ ∪ range α₂, L < z.re := fun z hz ↦ by
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : ‖z‖ ≤ R := hR z hz
    have h3 : -z.re ≤ |z.re| := neg_le_abs z.re
    linarith [le_abs_self R]
  have hLa : L < a := hL_lt (α₁ 0) (Or.inl (mem_range_self 0))
  have hLb : L < b := hL_lt (α₁ 1) (Or.inl (mem_range_self 1))
  have hLc : L < c := hL_lt (α₂ 0) (Or.inr (mem_range_self 0))
  have hLd : L < d := hL_lt (α₂ 1) (Or.inr (mem_range_self 1))
  have hα₁0_eq : α₁ 0 = (a : ℂ) := Complex.ext rfl (by simpa using hα₁0)
  have hα₁1_eq : α₁ 1 = (b : ℂ) + Complex.I := Complex.ext (by simp [b]) (by simp [hα₁1])
  have hα₂0_eq : α₂ 0 = (c : ℂ) := Complex.ext rfl (by simpa using hα₂0)
  have hα₂1_eq : α₂ 1 = (d : ℂ) + Complex.I := Complex.ext (by simp [d]) (by simp [hα₂1])
  let α₁p : Path (a : ℂ) ((b : ℂ) + Complex.I) := ⟨α₁, hα₁0_eq, hα₁1_eq⟩
  let γ₁ : Path ((b : ℂ) + Complex.I) ((b : ℂ) + 2 * Complex.I) :=
    segPath ((b : ℂ) + Complex.I) ((b : ℂ) + 2 * Complex.I)
  let γ₂ : Path ((b : ℂ) + 2 * Complex.I) ((L : ℂ) + 2 * Complex.I) :=
    segPath ((b : ℂ) + 2 * Complex.I) ((L : ℂ) + 2 * Complex.I)
  let γ₃ : Path ((L : ℂ) + 2 * Complex.I) ((L : ℂ) - Complex.I) :=
    segPath ((L : ℂ) + 2 * Complex.I) ((L : ℂ) - Complex.I)
  let s₁ : Path ((L : ℂ) - Complex.I) ((a : ℂ) - Complex.I) :=
    segPath ((L : ℂ) - Complex.I) ((a : ℂ) - Complex.I)
  let s₂ : Path ((a : ℂ) - Complex.I) (a : ℂ) :=
    segPath ((a : ℂ) - Complex.I) (a : ℂ)
  let γ₄ : Path ((L : ℂ) - Complex.I) ((b : ℂ) + Complex.I) := s₁.trans (s₂.trans α₁p)
  let p_top : Path ((b : ℂ) + Complex.I) ((L : ℂ) + 2 * Complex.I) := γ₁.trans γ₂
  let p_bot : Path ((L : ℂ) + 2 * Complex.I) ((b : ℂ) + Complex.I) := γ₃.trans γ₄
  have hγ₁_inj : Function.Injective γ₁ := segPath_injective fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hγ₂_inj : Function.Injective γ₂ := segPath_injective fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hγ₃_inj : Function.Injective γ₃ := segPath_injective fun h ↦ by
    have := congrArg Complex.im h; simp at this; norm_num at this
  have hs₁_inj : Function.Injective s₁ := segPath_injective fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hs₂_inj : Function.Injective s₂ := segPath_injective fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hp_top_inj : Function.Injective p_top := by
    refine path_trans_injective hγ₁_inj hγ₂_inj ?_
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, γ₁, γ₂, segPath_range]
    constructor
    · rintro ⟨h1, h2⟩
      have hre := mem_segment_re_eq h1 (by simp)
      have him := mem_segment_im_eq h2 (by simp)
      exact Complex.ext (by simpa using hre) (by simpa using him)
    · rintro rfl; exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have hs₂α_inj : Function.Injective (s₂.trans α₁p) := by
    refine path_trans_injective hs₂_inj hα₁_inj ?_
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, s₂, segPath_range]
    constructor
    · rintro ⟨h1, ⟨t, rfl⟩⟩
      have hb1 : (α₁ t).im ≤ 0 := by
        simpa [α₁p] using (mem_segment_re_im_bounds h1).2.2.2
      have him0 : (α₁ t).im = 0 := le_antisymm hb1 (hα₁_im t).1
      rw [stripArc_eq_zero_of_im_eq_zero hα₁1 hα₁_open him0, α₁p.source]
    · rintro rfl; exact ⟨right_mem_segment ℝ _ _, ⟨0, α₁p.source⟩⟩
  have hγ₄_inj : Function.Injective γ₄ := by
    refine path_trans_injective hs₁_inj hs₂α_inj ?_
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, Path.trans_range, s₁, s₂, segPath_range]
    constructor
    · rintro ⟨h1, h2 | ⟨t, rfl⟩⟩
      · have him := mem_segment_im_eq h1 (by simp)
        have hre := mem_segment_re_eq h2 (by simp)
        exact Complex.ext (by simpa using hre) (by simpa using him)
      · have him := mem_segment_im_eq h1 (by simp)
        change (α₁ t).im = _ at him; simp at him
        linarith [(hα₁_im t).1]
    · rintro rfl; exact ⟨right_mem_segment ℝ _ _, Or.inl (left_mem_segment ℝ _ _)⟩
  have hp_bot_inj : Function.Injective p_bot := by
    refine path_trans_injective hγ₃_inj hγ₄_inj ?_
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, γ₃, γ₄, Path.trans_range, s₁, s₂,
      segPath_range]
    constructor
    · rintro ⟨h3, h1 | h2 | ⟨t, rfl⟩⟩
      · have hre := mem_segment_re_eq h3 (by simp)
        have him := mem_segment_im_eq h1 (by simp)
        exact Complex.ext (by simpa using hre) (by simpa using him)
      · have hre3 := mem_segment_re_eq h3 (by simp)
        have hre2 := mem_segment_re_eq h2 (by simp)
        simp at hre3 hre2; linarith
      · have hre3 := mem_segment_re_eq h3 (by simp)
        change (α₁ t).re = _ at hre3; simp at hre3
        linarith [hL_lt (α₁ t) (Or.inl (mem_range_self t))]
    · rintro rfl; exact ⟨right_mem_segment ℝ _ _, Or.inl (left_mem_segment ℝ _ _)⟩
  have hmeet : range p_top ∩ range p_bot.symm =
      {(b : ℂ) + Complex.I, (L : ℂ) + 2 * Complex.I} := by
    rw [Path.symm_range]
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, p_top, p_bot, γ₄,
      Path.trans_range, γ₁, γ₂, γ₃, s₁, s₂, segPath_range]
    constructor
    · rintro ⟨h1 | h2, h3 | h4 | h5 | ⟨t, rfl⟩⟩
      · have r1 := mem_segment_re_eq h1 (by simp)
        have r3 := mem_segment_re_eq h3 (by simp)
        simp at r1 r3; linarith
      · have i1 := (mem_segment_re_im_bounds h1).2.2.1
        have i4 := mem_segment_im_eq h4 (by simp)
        simp at i1 i4; linarith
      · have i1 := (mem_segment_re_im_bounds h1).2.2.1
        have i5 := (mem_segment_re_im_bounds h5).2.2.2
        simp at i1 i5; linarith
      · have i1 : 1 ≤ (α₁ t).im := by
          simpa [α₁p] using (mem_segment_re_im_bounds h1).2.2.1
        have him1 : (α₁ t).im = 1 := le_antisymm (hα₁_im t).2 i1
        left; exact (stripArc_eq_one_of_im_eq_one hα₁0 hα₁_open him1) ▸ α₁p.target
      · have i2 := mem_segment_im_eq h2 (by simp)
        have r3 := mem_segment_re_eq h3 (by simp)
        right; exact Complex.ext (by simpa using r3) (by simpa using i2)
      · have i2 := mem_segment_im_eq h2 (by simp)
        have i4 := mem_segment_im_eq h4 (by simp)
        simp at i2 i4; linarith
      · have i2 := mem_segment_im_eq h2 (by simp)
        have i5 := (mem_segment_re_im_bounds h5).2.2.2
        simp at i2 i5; linarith
      · have i2 := mem_segment_im_eq h2 (by simp)
        change (α₁ t).im = _ at i2; simp at i2
        linarith [(hα₁_im t).2]
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (left_mem_segment ℝ _ _),
          Or.inr (Or.inr (Or.inr ⟨1, α₁p.target⟩))⟩
      · exact ⟨Or.inr (right_mem_segment ℝ _ _), Or.inl (left_mem_segment ℝ _ _)⟩
  have hJ : IsJordanCurve (range (p_top.trans p_bot)) := by
    rw [Path.trans_range, ← Path.symm_range (γ := p_bot)]
    refine isJordanCurve_range_union_range_of_inter_eq_pair hp_top_inj ?_ hmeet
    intro s t hst
    have hst' := hp_bot_inj hst
    have hval := congrArg Subtype.val hst'
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq] at hval
    exact Subtype.ext (by linarith)
  set C : Set ℂ := range (p_top.trans p_bot)
  set p₀ : ℂ := (d : ℂ) + (3 / 2 : ℝ) * Complex.I
  have hp₀_re : p₀.re = d := by simp [p₀]
  have hp₀_im : p₀.im = 3 / 2 := by simp [p₀]
  have hp₀_in : p₀ ∈ jordanInside C := by
    refine mem_jordanInside_of_four_halfPlanes γ₁ γ₂ γ₃ γ₄ hJ ?_ ?_ ?_ ?_
    · intro t
      have ht : γ₁ t ∈ segment ℝ ((b : ℂ) + Complex.I) ((b : ℂ) + 2 * Complex.I) :=
        segPath_range _ _ ▸ mem_range_self t
      have hre := mem_segment_re_eq ht (by simp)
      simp at hre; rw [hp₀_re]; linarith
    · intro t
      have ht : γ₂ t ∈ segment ℝ ((b : ℂ) + 2 * Complex.I) ((L : ℂ) + 2 * Complex.I) :=
        segPath_range _ _ ▸ mem_range_self t
      have him := mem_segment_im_eq ht (by simp)
      simp at him; rw [hp₀_im]; linarith
    · intro t
      have ht : γ₃ t ∈ segment ℝ ((L : ℂ) + 2 * Complex.I) ((L : ℂ) - Complex.I) :=
        segPath_range _ _ ▸ mem_range_self t
      have hre := mem_segment_re_eq ht (by simp)
      simp at hre; rw [hp₀_re]; linarith
    · intro t
      have hmem : γ₄ t ∈ range s₁ ∪ (range s₂ ∪ range α₁p) := by
        rw [← Path.trans_range, ← Path.trans_range]; exact mem_range_self t
      simp only [mem_union, s₁, s₂, segPath_range] at hmem
      rw [hp₀_im]
      rcases hmem with h | h | ⟨s, hs⟩
      · have him := mem_segment_im_eq h (by simp); simp at him; linarith
      · have him := (mem_segment_re_im_bounds h).2.2.2; simp at him; linarith
      · have him := (hα₁_im s).2; rw [← hs]; change (α₁ s).im < 3 / 2; linarith
  have hC_decomp : C = segment ℝ ((b : ℂ) + Complex.I) ((b : ℂ) + 2 * Complex.I) ∪
      segment ℝ ((b : ℂ) + 2 * Complex.I) ((L : ℂ) + 2 * Complex.I) ∪
      (segment ℝ ((L : ℂ) + 2 * Complex.I) ((L : ℂ) - Complex.I) ∪
      (segment ℝ ((L : ℂ) - Complex.I) ((a : ℂ) - Complex.I) ∪
      (segment ℝ ((a : ℂ) - Complex.I) (a : ℂ) ∪ range α₁))) := by
    simp only [C, p_top, p_bot, γ₄, Path.trans_range, γ₁, γ₂, γ₃, s₁, s₂,
      segPath_range]
    rfl
  have hα₂1_in : α₂ 1 ∈ jordanInside C := by
    have hdisj_seg : Disjoint (segment ℝ (α₂ 1) p₀) C := by
      rw [disjoint_left]
      intro z hz hzc
      have hre := mem_segment_re_eq hz (by rw [hp₀_re])
      have him := mem_segment_re_im_bounds hz
      have hre' : z.re = d := by simpa [d] using hre
      have him_lo : 1 ≤ z.im := by
        have h1 := him.2.2.1; rw [hα₂1, hp₀_im] at h1
        have : min (1 : ℝ) (3 / 2) = 1 := min_eq_left (by norm_num)
        linarith
      have him_hi : z.im ≤ 3 / 2 := by
        have h2 := him.2.2.2; rw [hα₂1, hp₀_im] at h2
        have : max (1 : ℝ) (3 / 2) = 3 / 2 := max_eq_right (by norm_num)
        linarith
      rw [hC_decomp] at hzc
      rcases hzc with ((h | h) | (h | h | h | ⟨t, rfl⟩))
      · have r1 := mem_segment_re_eq h (by simp); simp at r1; linarith
      · have i2 := mem_segment_im_eq h (by simp); simp at i2; linarith
      · have r3 := mem_segment_re_eq h (by simp); simp at r3; linarith
      · have i4 := mem_segment_im_eq h (by simp); simp at i4; linarith
      · have i5 := (mem_segment_re_im_bounds h).2.2.2; simp at i5; linarith
      · have him1 : (α₁ t).im = 1 := le_antisymm (hα₁_im t).2 him_lo
        have ht1 := stripArc_eq_one_of_im_eq_one hα₁0 hα₁_open him1
        subst ht1; linarith [show (α₁ 1).re = b from rfl]
    rcases hJ.subset_jordanInside_or_jordanOutside (convex_segment (α₂ 1) p₀).isPreconnected
        hdisj_seg with hin | hout
    · exact hin (left_mem_segment ℝ _ _)
    · exact (disjoint_left.mp (disjoint_jordanInside_jordanOutside C) hp₀_in
        (hout (right_mem_segment ℝ _ _))).elim
  have hα₂0_out : α₂ 0 ∈ jordanOutside C := by
    have hC_ge : ∀ z ∈ C, (-1 : ℝ) ≤ z.im := by
      intro z hz
      rw [hC_decomp] at hz
      rcases hz with ((h | h) | (h | h | h | ⟨t, rfl⟩))
      · have := (mem_segment_re_im_bounds h).2.2.1; simp at this; linarith
      · have := mem_segment_im_eq h (by simp); simp at this; linarith
      · have h := (mem_segment_re_im_bounds h).2.2.1
        simp only [add_im, ofReal_im, mul_im, I_im, mul_one, I_re, mul_zero, add_zero, zero_add,
          sub_im, Complex.re_ofNat, Complex.im_ofNat, zero_sub] at h
        rw [min_eq_right (by norm_num : (-1 : ℝ) ≤ 2)] at h; exact h
      · have := mem_segment_im_eq h (by simp); simp at this; linarith
      · have := (mem_segment_re_im_bounds h).2.2.1; simp at this; linarith
      · linarith [(hα₁_im t).1]
    have hlow_out : (c : ℂ) - 2 * Complex.I ∈ jordanOutside C :=
      mem_jordanOutside_of_im_lt hJ hC_ge (by simp)
    have hdisj_seg : Disjoint (segment ℝ (α₂ 0) ((c : ℂ) - 2 * Complex.I)) C := by
      rw [disjoint_left]
      intro z hz hzc
      have hre := mem_segment_re_eq hz (by simp [c])
      have him := mem_segment_re_im_bounds hz
      have hre' : z.re = c := by simpa [c] using hre
      have him_hi : z.im ≤ 0 := by
        have h2 := him.2.2.2; rw [hα₂0] at h2
        have hcm : ((c : ℂ) - 2 * Complex.I).im = -2 := by simp
        rw [hcm, max_eq_left (by norm_num : (-2 : ℝ) ≤ 0)] at h2
        exact h2
      rw [hC_decomp] at hzc
      rcases hzc with ((h | h) | (h | h | h | ⟨t, rfl⟩))
      · have i1 := (mem_segment_re_im_bounds h).2.2.1; simp at i1; linarith
      · have i2 := mem_segment_im_eq h (by simp); simp at i2; linarith
      · have r3 := mem_segment_re_eq h (by simp); simp at r3; linarith
      · have r4 := (mem_segment_re_im_bounds h).2.1
        have hrL : ((L : ℂ) - Complex.I).re = L := by simp
        have hra : ((a : ℂ) - Complex.I).re = a := by simp
        rw [hrL, hra, max_eq_right hLa.le] at r4; linarith
      · have r5 := mem_segment_re_eq h (by simp); simp at r5; linarith
      · have him0 : (α₁ t).im = 0 := le_antisymm him_hi (hα₁_im t).1
        have ht0 := stripArc_eq_zero_of_im_eq_zero hα₁1 hα₁_open him0
        subst ht0; linarith [show (α₁ 0).re = a from rfl]
    rcases hJ.subset_jordanInside_or_jordanOutside
        (convex_segment (α₂ 0) ((c : ℂ) - 2 * Complex.I)).isPreconnected
        hdisj_seg with hin | hout
    · exact (disjoint_left.mp (disjoint_jordanInside_jordanOutside C)
        (hin (right_mem_segment ℝ _ _)) hlow_out).elim
    · exact hout (left_mem_segment ℝ _ _)
  have hα₂_disj_C : Disjoint (range α₂) C := by
    rw [disjoint_left]
    rintro z ⟨t, rfl⟩ hzc
    rw [hC_decomp] at hzc
    have him := hα₂_im t
    have hreL := hL_lt (α₂ t) (Or.inr (mem_range_self t))
    rcases hzc with ((h | h) | (h | h | h | hα₁mem))
    · have i1 : 1 ≤ (α₂ t).im := by simpa using (mem_segment_re_im_bounds h).2.2.1
      have r1 : (α₂ t).re = b := by simpa using mem_segment_re_eq h (by simp)
      have ht1 := stripArc_eq_one_of_im_eq_one hα₂0 hα₂_open (le_antisymm him.2 i1)
      subst ht1; linarith [show (α₂ 1).re = d from rfl]
    · have i2 := mem_segment_im_eq h (by simp); simp at i2; linarith [him.2]
    · have r3 := mem_segment_re_eq h (by simp); simp at r3; linarith
    · have i4 := mem_segment_im_eq h (by simp); simp at i4; linarith [him.1]
    · have i5 : (α₂ t).im ≤ 0 := by simpa using (mem_segment_re_im_bounds h).2.2.2
      have r5 : (α₂ t).re = a := by simpa using mem_segment_re_eq h (by simp)
      have ht0 := stripArc_eq_zero_of_im_eq_zero hα₂1 hα₂_open (le_antisymm i5 him.1)
      subst ht0; linarith [show (α₂ 0).re = c from rfl]
    · exact disjoint_left.mp hdisj hα₁mem (mem_range_self t)
  rcases hJ.subset_jordanInside_or_jordanOutside
      (isConnected_range α₂.continuous).isPreconnected hα₂_disj_C with hin | hout
  · exact disjoint_left.mp (disjoint_jordanInside_jordanOutside C)
      (hin (mem_range_self 0)) hα₂0_out
  · exact disjoint_left.mp (disjoint_jordanInside_jordanOutside C)
      hα₂1_in (hout (mem_range_self 1))

/-- The four-sided boundary of the strip quadrilateral between two spanning arcs `α₁, α₂`. -/
def stripQuadBdy (α₁ α₂ : C(I, ℂ)) : Set ℂ :=
  segment ℝ (α₁ 0) (α₂ 0) ∪ segment ℝ (α₁ 1) (α₂ 1) ∪
    range α₁ ∪ range α₂

/-- Explicit unfolding of `stripQuadBdy`. -/
theorem stripQuadBdy_def (α₁ α₂ : C(I, ℂ)) :
    stripQuadBdy α₁ α₂ =
      segment ℝ (α₁ 0) (α₂ 0) ∪ segment ℝ (α₁ 1) (α₂ 1) ∪
        range α₁ ∪ range α₂ := rfl

/-- Translation equivariance of `stripQuadBdy`. -/
theorem translate_stripQuadBdy (α₁ α₂ : C(I, ℂ)) (m : ℤ) :
    stripQuadBdy
      (⟨fun t ↦ α₁ t + (m : ℝ), α₁.continuous.add continuous_const⟩ : C(I, ℂ))
      (⟨fun t ↦ α₂ t + (m : ℝ), α₂.continuous.add continuous_const⟩ : C(I, ℂ)) =
    (Homeomorph.addRight ((m : ℝ) : ℂ)) '' stripQuadBdy α₁ α₂ := by
  ext z
  simp only [stripQuadBdy, Homeomorph.coe_addRight, mem_image, mem_union]
  have hseg : ∀ a b : ℂ, z ∈ segment ℝ (a + (m : ℝ)) (b + (m : ℝ)) ↔
      ∃ w ∈ segment ℝ a b, w + (m : ℝ) = z := by
    intro a b
    rw [segment_eq_image, segment_eq_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, ?_⟩
      simp only [Complex.real_smul]; push_cast; ring
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simp only [Complex.real_smul]; push_cast; ring
  constructor
  · rintro (((h | h) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := (hseg _ _).mp h
      exact ⟨w, Or.inl (Or.inl (Or.inl hw)), rfl⟩
    · obtain ⟨w, hw, rfl⟩ := (hseg _ _).mp h
      exact ⟨w, Or.inl (Or.inl (Or.inr hw)), rfl⟩
    · exact ⟨α₁ t, Or.inl (Or.inr (mem_range_self t)), rfl⟩
    · exact ⟨α₂ t, Or.inr (mem_range_self t), rfl⟩
  · rintro ⟨w, (((h | h) | ⟨t, rfl⟩) | ⟨t, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl (Or.inl ((hseg _ _).mpr ⟨w, h, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ((hseg _ _).mpr ⟨w, h, rfl⟩)))
    · exact Or.inl (Or.inr ⟨t, rfl⟩)
    · exact Or.inr ⟨t, rfl⟩

/-- The boundary `stripQuadBdy α₁ α₂` of two disjoint strip-spanning arcs is a Jordan
curve. -/
theorem stripQuad_isJordanCurve {α₁ α₂ : C(I, ℂ)}
    (hα₁_inj : Function.Injective α₁) (hα₂_inj : Function.Injective α₂)
    (hα₁0 : (α₁ 0).im = 0) (hα₁1 : (α₁ 1).im = 1)
    (hα₁_open : ∀ t ∈ Ioo (0 : I) 1, (α₁ t).im ∈ Ioo (0 : ℝ) 1)
    (hα₂0 : (α₂ 0).im = 0) (hα₂1 : (α₂ 1).im = 1)
    (hα₂_open : ∀ t ∈ Ioo (0 : I) 1, (α₂ t).im ∈ Ioo (0 : ℝ) 1)
    (hdisj : Disjoint (range α₁) (range α₂)) :
    IsJordanCurve (stripQuadBdy α₁ α₂) := by
  let bot : Path (α₁ 0) (α₂ 0) := segPath (α₁ 0) (α₂ 0)
  let top : Path (α₁ 1) (α₂ 1) := segPath (α₁ 1) (α₂ 1)
  let lft : Path (α₁ 0) (α₁ 1) := ⟨α₁, rfl, rfl⟩
  let rgt : Path (α₂ 0) (α₂ 1) := ⟨α₂, rfl, rfl⟩
  have hbot_inj : Function.Injective bot := segPath_injective fun h ↦
    disjoint_left.mp hdisj (mem_range_self 0) (h ▸ mem_range_self 0)
  have htop_inj : Function.Injective top := segPath_injective fun h ↦
    disjoint_left.mp hdisj (mem_range_self 1) (h ▸ mem_range_self 1)
  have hp1_inj : Function.Injective (lft.trans top) := by
    refine path_trans_injective hα₁_inj htop_inj ?_
    ext z; simp only [mem_inter_iff, mem_singleton_iff, top, segPath_range]
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      have him := mem_segment_im_eq ht (hα₁1.trans hα₂1.symm)
      rw [hα₁1] at him
      have ht1 := stripArc_eq_one_of_im_eq_one hα₁0 hα₁_open him
      subst ht1; rfl
    · rintro rfl; exact ⟨⟨1, rfl⟩, left_mem_segment ℝ _ _⟩
  have hp2_inj : Function.Injective (bot.trans rgt) := by
    refine path_trans_injective hbot_inj hα₂_inj ?_
    ext z; simp only [mem_inter_iff, mem_singleton_iff, bot, segPath_range]
    constructor
    · rintro ⟨hb, ⟨t, rfl⟩⟩
      have him := mem_segment_im_eq hb (hα₁0.trans hα₂0.symm)
      rw [hα₁0] at him
      have ht0 := stripArc_eq_zero_of_im_eq_zero hα₂1 hα₂_open him
      subst ht0; rfl
    · rintro rfl; exact ⟨right_mem_segment ℝ _ _, ⟨0, rfl⟩⟩
  have hmeet : range (lft.trans top) ∩ range (bot.trans rgt) = {α₁ 0, α₂ 1} := by
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Path.trans_range, bot, top,
      segPath_range]
    constructor
    · rintro ⟨⟨t, rfl⟩ | ht, hb | ⟨s, hs⟩⟩
      · have him := mem_segment_im_eq hb (hα₁0.trans hα₂0.symm)
        rw [hα₁0] at him
        have ht0 := stripArc_eq_zero_of_im_eq_zero hα₁1 hα₁_open him
        subst ht0; left; rfl
      · exact (disjoint_left.mp hdisj (mem_range_self t) (hs ▸ mem_range_self s)).elim
      · have i1 := mem_segment_im_eq ht (hα₁1.trans hα₂1.symm)
        have i0 := mem_segment_im_eq hb (hα₁0.trans hα₂0.symm)
        linarith [hα₁0, hα₁1]
      · have him := mem_segment_im_eq ht (hα₁1.trans hα₂1.symm)
        rw [hα₁1, ← hs] at him
        have hs1 := stripArc_eq_one_of_im_eq_one hα₂0 hα₂_open him
        subst hs1; right; exact hs.symm
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨0, rfl⟩, Or.inl (left_mem_segment ℝ _ _)⟩
      · exact ⟨Or.inr (right_mem_segment ℝ _ _), Or.inr ⟨1, rfl⟩⟩
  have hrange : stripQuadBdy α₁ α₂ = range (lft.trans top) ∪ range (bot.trans rgt) := by
    ext z
    simp only [stripQuadBdy, Path.trans_range, bot, top, segPath_range, mem_union]
    change _ ↔ (z ∈ range α₁ ∨ z ∈ segment ℝ (α₁ 1) (α₂ 1)) ∨
      (z ∈ segment ℝ (α₁ 0) (α₂ 0) ∨ z ∈ range α₂)
    tauto
  rw [hrange]
  exact isJordanCurve_range_union_range_of_inter_eq_pair hp1_inj hp2_inj hmeet

private lemma stripQuad_im_bounds {α₁ α₂ : C(I, ℂ)}
    (hα₁0 : (α₁ 0).im = 0) (hα₁1 : (α₁ 1).im = 1)
    (hα₁_open : ∀ t ∈ Ioo (0 : I) 1, (α₁ t).im ∈ Ioo (0 : ℝ) 1)
    (hα₂0 : (α₂ 0).im = 0) (hα₂1 : (α₂ 1).im = 1)
    (hα₂_open : ∀ t ∈ Ioo (0 : I) 1, (α₂ t).im ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ stripQuadBdy α₁ α₂) : z.im ∈ Icc (0 : ℝ) 1 := by
  rcases hz with (((h | h) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
  · rw [mem_segment_im_eq h (hα₁0.trans hα₂0.symm), hα₁0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [mem_segment_im_eq h (hα₁1.trans hα₂1.symm), hα₁1]; exact ⟨zero_le_one, le_rfl⟩
  · exact stripArc_im_mem_Icc hα₁0 hα₁1 hα₁_open t
  · exact stripArc_im_mem_Icc hα₂0 hα₂1 hα₂_open t

private lemma stripQuad_out_bot {α₁ α₂ : C(I, ℂ)}
    (hJ : IsJordanCurve (stripQuadBdy α₁ α₂))
    (hα₁0 : (α₁ 0).im = 0) (hα₁1 : (α₁ 1).im = 1)
    (hα₁_open : ∀ t ∈ Ioo (0 : I) 1, (α₁ t).im ∈ Ioo (0 : ℝ) 1)
    (hα₂0 : (α₂ 0).im = 0) (hα₂1 : (α₂ 1).im = 1)
    (hα₂_open : ∀ t ∈ Ioo (0 : I) 1, (α₂ t).im ∈ Ioo (0 : ℝ) 1)
    (hbot_lt : (α₁ 0).re < (α₂ 0).re)
    {x : ℝ} (hx : x < (α₁ 0).re ∨ (α₂ 0).re < x) :
    (x : ℂ) ∈ jordanOutside (stripQuadBdy α₁ α₂) := by
  have hQ_ge : ∀ z ∈ stripQuadBdy α₁ α₂, (0 : ℝ) ≤ z.im := fun z hz ↦
    (stripQuad_im_bounds hα₁0 hα₁1 hα₁_open hα₂0 hα₂1 hα₂_open hz).1
  have hlow : (x : ℂ) - Complex.I ∈ jordanOutside (stripQuadBdy α₁ α₂) :=
    mem_jordanOutside_of_im_lt hJ hQ_ge (by simp)
  have hdisj : Disjoint (segment ℝ (x : ℂ) ((x : ℂ) - Complex.I))
      (stripQuadBdy α₁ α₂) := by
    rw [disjoint_left]
    intro z hz hzq
    have hre : z.re = x := by simpa using mem_segment_re_eq hz (by simp)
    have him : z.im ≤ 0 := by simpa using (mem_segment_re_im_bounds hz).2.2.2
    have him0 : z.im = 0 := le_antisymm him (hQ_ge z hzq)
    rcases hzq with (((h | h) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · have hb := mem_segment_re_im_bounds h
      rw [min_eq_left hbot_lt.le, max_eq_right hbot_lt.le] at hb
      rcases hx with hlt | hgt <;> linarith [hb.1, hb.2.1]
    · have := mem_segment_im_eq h (hα₁1.trans hα₂1.symm); linarith [hα₁1]
    · have ht0 := stripArc_eq_zero_of_im_eq_zero hα₁1 hα₁_open him0
      subst ht0; rcases hx with hlt | hgt <;> linarith
    · have ht0 := stripArc_eq_zero_of_im_eq_zero hα₂1 hα₂_open him0
      subst ht0; rcases hx with hlt | hgt <;> linarith
  rcases hJ.subset_jordanInside_or_jordanOutside
      (convex_segment (x : ℂ) ((x : ℂ) - Complex.I)).isPreconnected hdisj with hin | hout
  · exact (disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
      (hin (right_mem_segment ℝ _ _)) hlow).elim
  · exact hout (left_mem_segment ℝ _ _)

private lemma stripQuad_out_top {α₁ α₂ : C(I, ℂ)}
    (hJ : IsJordanCurve (stripQuadBdy α₁ α₂))
    (hα₁0 : (α₁ 0).im = 0) (hα₁1 : (α₁ 1).im = 1)
    (hα₁_open : ∀ t ∈ Ioo (0 : I) 1, (α₁ t).im ∈ Ioo (0 : ℝ) 1)
    (hα₂0 : (α₂ 0).im = 0) (hα₂1 : (α₂ 1).im = 1)
    (hα₂_open : ∀ t ∈ Ioo (0 : I) 1, (α₂ t).im ∈ Ioo (0 : ℝ) 1)
    (htop_lt : (α₁ 1).re < (α₂ 1).re)
    {x : ℝ} (hx : x < (α₁ 1).re ∨ (α₂ 1).re < x) :
    (x : ℂ) + Complex.I ∈ jordanOutside (stripQuadBdy α₁ α₂) := by
  have hQ_le : ∀ z ∈ stripQuadBdy α₁ α₂, z.im ≤ (1 : ℝ) := fun z hz ↦
    (stripQuad_im_bounds hα₁0 hα₁1 hα₁_open hα₂0 hα₂1 hα₂_open hz).2
  have hhi : (x : ℂ) + 2 * Complex.I ∈ jordanOutside (stripQuadBdy α₁ α₂) :=
    mem_jordanOutside_of_im_gt hJ hQ_le (by simp)
  have hdisj : Disjoint (segment ℝ ((x : ℂ) + Complex.I) ((x : ℂ) + 2 * Complex.I))
      (stripQuadBdy α₁ α₂) := by
    rw [disjoint_left]
    intro z hz hzq
    have hre : z.re = x := by simpa using mem_segment_re_eq hz (by simp)
    have him : 1 ≤ z.im := by simpa using (mem_segment_re_im_bounds hz).2.2.1
    have him1 : z.im = 1 := le_antisymm (hQ_le z hzq) him
    rcases hzq with (((h | h) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · have := mem_segment_im_eq h (hα₁0.trans hα₂0.symm); linarith [hα₁0]
    · have hb := mem_segment_re_im_bounds h
      rw [min_eq_left htop_lt.le, max_eq_right htop_lt.le] at hb
      rcases hx with hlt | hgt <;> linarith [hb.1, hb.2.1]
    · have ht1 := stripArc_eq_one_of_im_eq_one hα₁0 hα₁_open him1
      subst ht1; rcases hx with hlt | hgt <;> linarith
    · have ht1 := stripArc_eq_one_of_im_eq_one hα₂0 hα₂_open him1
      subst ht1; rcases hx with hlt | hgt <;> linarith
  rcases hJ.subset_jordanInside_or_jordanOutside
      (convex_segment ((x : ℂ) + Complex.I) ((x : ℂ) + 2 * Complex.I)).isPreconnected
      hdisj with hin | hout
  · exact (disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
      (hin (right_mem_segment ℝ _ _)) hhi).elim
  · exact hout (left_mem_segment ℝ _ _)

/-- Every point in the Jordan inside of `stripQuadBdy α₁ α₂` lies in `ℝ × (0, 1)`. -/
theorem stripQuad_jordanInside_im_mem_Ioo {α₁ α₂ : C(I, ℂ)}
    (hJ : IsJordanCurve (stripQuadBdy α₁ α₂))
    (hα₁0 : (α₁ 0).im = 0) (hα₁1 : (α₁ 1).im = 1)
    (hα₁_open : ∀ t ∈ Ioo (0 : I) 1, (α₁ t).im ∈ Ioo (0 : ℝ) 1)
    (hα₂0 : (α₂ 0).im = 0) (hα₂1 : (α₂ 1).im = 1)
    (hα₂_open : ∀ t ∈ Ioo (0 : I) 1, (α₂ t).im ∈ Ioo (0 : ℝ) 1)
    (hbot_lt : (α₁ 0).re < (α₂ 0).re) (htop_lt : (α₁ 1).re < (α₂ 1).re)
    {z : ℂ} (hz : z ∈ jordanInside (stripQuadBdy α₁ α₂)) :
    z.im ∈ Ioo (0 : ℝ) 1 := by
  have hQ_ge : ∀ w ∈ stripQuadBdy α₁ α₂, (0 : ℝ) ≤ w.im := fun w hw ↦
    (stripQuad_im_bounds hα₁0 hα₁1 hα₁_open hα₂0 hα₂1 hα₂_open hw).1
  have hQ_le : ∀ w ∈ stripQuadBdy α₁ α₂, w.im ≤ (1 : ℝ) := fun w hw ↦
    (stripQuad_im_bounds hα₁0 hα₁1 hα₁_open hα₂0 hα₂1 hα₂_open hw).2
  have hge0 : 0 ≤ z.im := by
    by_contra hlt; push Not at hlt
    exact disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hz
      (mem_jordanOutside_of_im_lt hJ hQ_ge hlt)
  have hle1 : z.im ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hz
      (mem_jordanOutside_of_im_gt hJ hQ_le hgt)
  refine ⟨lt_of_le_of_ne hge0 (Ne.symm fun him0 ↦ ?_),
    lt_of_le_of_ne hle1 fun him1 ↦ ?_⟩
  · have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him0)
    by_cases hin : z.re ∈ Icc (α₁ 0).re (α₂ 0).re
    · have hzbot : z ∈ segment ℝ (α₁ 0) (α₂ 0) := by
        rw [segment_eq_image]
        let t : ℝ := (z.re - (α₁ 0).re) / ((α₂ 0).re - (α₁ 0).re)
        refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hin.1) (sub_pos.mpr hbot_lt).le,
          (div_le_one (sub_pos.mpr hbot_lt)).mpr (by linarith [hin.2])⟩, ?_⟩
        apply Complex.ext
        · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          dsimp [t]; field_simp [(sub_pos.mpr hbot_lt).ne']; ring
        · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
            hα₁0, hα₂0, mul_zero, him0]
      exact (mem_jordanInside_iff.mp hz).2 (Or.inl (Or.inl (Or.inl hzbot)))
    · rw [mem_Icc, not_and_or] at hin; push Not at hin
      exact disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hz
        (hzeq ▸ stripQuad_out_bot hJ hα₁0 hα₁1 hα₁_open
          hα₂0 hα₂1 hα₂_open hbot_lt hin)
  · have hzeq : z = (z.re : ℂ) + Complex.I := Complex.ext (by simp) (by simpa using him1)
    by_cases hin : z.re ∈ Icc (α₁ 1).re (α₂ 1).re
    · have hztop : z ∈ segment ℝ (α₁ 1) (α₂ 1) := by
        rw [segment_eq_image]
        let t : ℝ := (z.re - (α₁ 1).re) / ((α₂ 1).re - (α₁ 1).re)
        refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hin.1) (sub_pos.mpr htop_lt).le,
          (div_le_one (sub_pos.mpr htop_lt)).mpr (by linarith [hin.2])⟩, ?_⟩
        apply Complex.ext
        · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          dsimp [t]; field_simp [(sub_pos.mpr htop_lt).ne']; ring
        · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
            hα₁1, hα₂1, mul_one, him1]; ring
      exact (mem_jordanInside_iff.mp hz).2 (Or.inl (Or.inl (Or.inr hztop)))
    · rw [mem_Icc, not_and_or] at hin; push Not at hin
      exact disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hz
        (hzeq ▸ stripQuad_out_top hJ hα₁0 hα₁1 hα₁_open
          hα₂0 hα₂1 hα₂_open htop_lt hin)

/-- Any spanning arc disjoint from `α₁, α₂` whose endpoints lie strictly outside
`[(α₁ 0).re, (α₂ 0).re]` and `[(α₁ 1).re, (α₂ 1).re]` lies in `jordanOutside`. -/
theorem stripQuad_arc_subset_jordanOutside {α₁ α₂ ρ : C(I, ℂ)}
    (hJ : IsJordanCurve (stripQuadBdy α₁ α₂))
    (hα₁0 : (α₁ 0).im = 0) (hα₁1 : (α₁ 1).im = 1)
    (hα₁_open : ∀ t ∈ Ioo (0 : I) 1, (α₁ t).im ∈ Ioo (0 : ℝ) 1)
    (hα₂0 : (α₂ 0).im = 0) (hα₂1 : (α₂ 1).im = 1)
    (hα₂_open : ∀ t ∈ Ioo (0 : I) 1, (α₂ t).im ∈ Ioo (0 : ℝ) 1)
    (hρ0 : (ρ 0).im = 0) (hρ1 : (ρ 1).im = 1)
    (hρ_open : ∀ t ∈ Ioo (0 : I) 1, (ρ t).im ∈ Ioo (0 : ℝ) 1)
    (hbot_lt : (α₁ 0).re < (α₂ 0).re) (htop_lt : (α₁ 1).re < (α₂ 1).re)
    (hdisj₁ : Disjoint (range ρ) (range α₁)) (hdisj₂ : Disjoint (range ρ) (range α₂))
    (hρ_bot : (ρ 0).re < (α₁ 0).re ∨ (α₂ 0).re < (ρ 0).re)
    (hρ_top : (ρ 1).re < (α₁ 1).re ∨ (α₂ 1).re < (ρ 1).re) :
    range ρ ⊆ jordanOutside (stripQuadBdy α₁ α₂) := by
  have hdisj_Q : Disjoint (range ρ) (stripQuadBdy α₁ α₂) := by
    rw [disjoint_left]
    rintro z ⟨t, rfl⟩ (((h | h) | h) | h)
    · have him := mem_segment_im_eq h (hα₁0.trans hα₂0.symm)
      rw [hα₁0] at him
      have ht0 := stripArc_eq_zero_of_im_eq_zero hρ1 hρ_open him
      subst ht0
      have hb := mem_segment_re_im_bounds h
      rw [min_eq_left hbot_lt.le, max_eq_right hbot_lt.le] at hb
      rcases hρ_bot with hlt | hgt <;> linarith [hb.1, hb.2.1]
    · have him := mem_segment_im_eq h (hα₁1.trans hα₂1.symm)
      rw [hα₁1] at him
      have ht1 := stripArc_eq_one_of_im_eq_one hρ0 hρ_open him
      subst ht1
      have hb := mem_segment_re_im_bounds h
      rw [min_eq_left htop_lt.le, max_eq_right htop_lt.le] at hb
      rcases hρ_top with hlt | hgt <;> linarith [hb.1, hb.2.1]
    · exact disjoint_left.mp hdisj₁ (mem_range_self t) h
    · exact disjoint_left.mp hdisj₂ (mem_range_self t) h
  have hρ0_eq : ρ 0 = ((ρ 0).re : ℂ) := Complex.ext rfl (by simpa using hρ0)
  have hρ0_out : ρ 0 ∈ jordanOutside (stripQuadBdy α₁ α₂) :=
    hρ0_eq ▸ stripQuad_out_bot hJ hα₁0 hα₁1 hα₁_open
      hα₂0 hα₂1 hα₂_open hbot_lt hρ_bot
  rcases hJ.subset_jordanInside_or_jordanOutside
      (isConnected_range ρ.continuous).isPreconnected hdisj_Q with hin | hout
  · exact (disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
      (hin (mem_range_self 0)) hρ0_out).elim
  · exact hout

/-- Pairwise disjointness and adjacent-side intersection for strip quadrilaterals of an ordered
`ℤ`-indexed family of pairwise disjoint spanning arcs. -/
theorem stripQuad_filledHull_inter_disjoint {β : ℤ → C(I, ℂ)}
    (hβ_inj : ∀ n, Function.Injective (β n))
    (hβ0 : ∀ n, (β n 0).im = 0) (hβ1 : ∀ n, (β n 1).im = 1)
    (hβ_open : ∀ n, ∀ t ∈ Ioo (0 : I) 1, (β n t).im ∈ Ioo (0 : ℝ) 1)
    (hβ_disj : ∀ n m, n ≠ m → Disjoint (range (β n)) (range (β m)))
    (hβ_bot : ∀ n m, n < m → (β n 0).re < (β m 0).re)
    (hβ_top : ∀ n m, n < m → (β n 1).re < (β m 1).re)
    {k l : ℤ} (hkl : k < l) :
    Disjoint (jordanInside (stripQuadBdy (β k) (β (k + 1))))
      (filledHull (stripQuadBdy (β l) (β (l + 1)))) ∧
    (k + 1 < l → Disjoint (filledHull (stripQuadBdy (β k) (β (k + 1))))
      (filledHull (stripQuadBdy (β l) (β (l + 1))))) ∧
    (l = k + 1 → filledHull (stripQuadBdy (β k) (β (k + 1))) ∩
      filledHull (stripQuadBdy (β l) (β (l + 1))) ⊆ range (β (k + 1))) := by
  have hJk : IsJordanCurve (stripQuadBdy (β k) (β (k + 1))) :=
    stripQuad_isJordanCurve (hβ_inj k) (hβ_inj (k + 1)) (hβ0 k) (hβ1 k) (hβ_open k)
      (hβ0 (k + 1)) (hβ1 (k + 1)) (hβ_open (k + 1)) (hβ_disj k (k + 1) (by omega))
  have hJl : IsJordanCurve (stripQuadBdy (β l) (β (l + 1))) :=
    stripQuad_isJordanCurve (hβ_inj l) (hβ_inj (l + 1)) (hβ0 l) (hβ1 l) (hβ_open l)
      (hβ0 (l + 1)) (hβ1 (l + 1)) (hβ_open (l + 1)) (hβ_disj l (l + 1) (by omega))
  have hβk0_out_l : β k 0 ∈ jordanOutside (stripQuadBdy (β l) (β (l + 1))) := by
    have heq : β k 0 = ((β k 0).re : ℂ) := Complex.ext rfl (by simpa using hβ0 k)
    rw [heq]
    exact stripQuad_out_bot hJl (hβ0 l) (hβ1 l) (hβ_open l) (hβ0 (l + 1)) (hβ1 (l + 1))
      (hβ_open (l + 1)) (hβ_bot l (l + 1) (by omega)) (Or.inl (hβ_bot k l hkl))
  have hQl_compl_in_out_k :
      stripQuadBdy (β l) (β (l + 1)) \ range (β (k + 1)) ⊆
        jordanOutside (stripQuadBdy (β k) (β (k + 1))) := by
    rintro z ⟨(((hb | ht) | hl) | hl1), hnot⟩
    · have hzm : z.im = 0 := by
        rw [mem_segment_im_eq hb ((hβ0 l).trans (hβ0 (l + 1)).symm), hβ0 l]
      have hre_ge : (β l 0).re ≤ z.re := by
        have := (mem_segment_re_im_bounds hb).1
        rwa [min_eq_left (hβ_bot l (l + 1) (by omega)).le] at this
      have hgt : (β (k + 1) 0).re < z.re := by
        by_cases heq : l = k + 1
        · subst heq
          refine lt_of_le_of_ne hre_ge (Ne.symm fun hre ↦ hnot ?_)
          have : z = β (k + 1) 0 := Complex.ext hre (hzm.trans (hβ0 (k + 1)).symm)
          exact this ▸ mem_range_self 0
        · exact lt_of_lt_of_le (hβ_bot (k + 1) l (by omega)) hre_ge
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzm)
      rw [hzeq]
      exact stripQuad_out_bot hJk (hβ0 k) (hβ1 k) (hβ_open k) (hβ0 (k + 1)) (hβ1 (k + 1))
        (hβ_open (k + 1)) (hβ_bot k (k + 1) (by omega)) (Or.inr hgt)
    · have hzm : z.im = 1 := by
        rw [mem_segment_im_eq ht ((hβ1 l).trans (hβ1 (l + 1)).symm), hβ1 l]
      have hre_ge : (β l 1).re ≤ z.re := by
        have := (mem_segment_re_im_bounds ht).1
        rwa [min_eq_left (hβ_top l (l + 1) (by omega)).le] at this
      have hgt : (β (k + 1) 1).re < z.re := by
        by_cases heq : l = k + 1
        · subst heq
          refine lt_of_le_of_ne hre_ge (Ne.symm fun hre ↦ hnot ?_)
          have : z = β (k + 1) 1 := Complex.ext hre (hzm.trans (hβ1 (k + 1)).symm)
          exact this ▸ mem_range_self 1
        · exact lt_of_lt_of_le (hβ_top (k + 1) l (by omega)) hre_ge
      have hzeq : z = (z.re : ℂ) + Complex.I := Complex.ext (by simp) (by simpa using hzm)
      rw [hzeq]
      exact stripQuad_out_top hJk (hβ0 k) (hβ1 k) (hβ_open k) (hβ0 (k + 1)) (hβ1 (k + 1))
        (hβ_open (k + 1)) (hβ_top k (k + 1) (by omega)) (Or.inr hgt)
    · by_cases heq : l = k + 1
      · exact (hnot (heq ▸ hl)).elim
      · exact stripQuad_arc_subset_jordanOutside hJk (hβ0 k) (hβ1 k) (hβ_open k)
          (hβ0 (k + 1)) (hβ1 (k + 1)) (hβ_open (k + 1)) (hβ0 l) (hβ1 l) (hβ_open l)
          (hβ_bot k (k + 1) (by omega)) (hβ_top k (k + 1) (by omega))
          (hβ_disj l k (by omega)) (hβ_disj l (k + 1) (by omega))
          (Or.inr (hβ_bot (k + 1) l (by omega))) (Or.inr (hβ_top (k + 1) l (by omega))) hl
    · exact stripQuad_arc_subset_jordanOutside hJk (hβ0 k) (hβ1 k) (hβ_open k)
        (hβ0 (k + 1)) (hβ1 (k + 1)) (hβ_open (k + 1))
        (hβ0 (l + 1)) (hβ1 (l + 1)) (hβ_open (l + 1))
        (hβ_bot k (k + 1) (by omega)) (hβ_top k (k + 1) (by omega))
        (hβ_disj (l + 1) k (by omega)) (hβ_disj (l + 1) (k + 1) (by omega))
        (Or.inr (hβ_bot (k + 1) (l + 1) (by omega)))
        (Or.inr (hβ_top (k + 1) (l + 1) (by omega))) hl1
  have hdisj_in_Ql :
      Disjoint (jordanInside (stripQuadBdy (β k) (β (k + 1))))
        (stripQuadBdy (β l) (β (l + 1))) := by
    rw [disjoint_left]
    intro z hzin hzl
    by_cases hmem : z ∈ range (β (k + 1))
    · exact (mem_jordanInside_iff.mp hzin).2 (Or.inr hmem)
    · exact disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hzin
        (hQl_compl_in_out_k ⟨hzl, hmem⟩)
  have hink_outl :
      jordanInside (stripQuadBdy (β k) (β (k + 1))) ⊆
        jordanOutside (stripQuadBdy (β l) (β (l + 1))) := by
    rcases hJl.subset_jordanInside_or_jordanOutside
        hJk.isConnected_jordanInside.isPreconnected hdisj_in_Ql with hin | hout
    · exfalso
      have hcl : filledHull (stripQuadBdy (β k) (β (k + 1))) ⊆
          filledHull (stripQuadBdy (β l) (β (l + 1))) := by
        rw [← hJk.closure_jordanInside, ← hJl.closure_jordanInside]
        exact closure_mono hin
      exact mem_jordanOutside_iff.mp hβk0_out_l
        (hcl (subset_filledHull (Or.inl (Or.inr (mem_range_self 0)))))
    · exact hout
  have hpart1 : Disjoint (jordanInside (stripQuadBdy (β k) (β (k + 1))))
      (filledHull (stripQuadBdy (β l) (β (l + 1)))) :=
    disjoint_left.mpr fun z hz hfl ↦ mem_jordanOutside_iff.mp (hink_outl hz) hfl
  have hQk_compl_in_out_l :
      stripQuadBdy (β k) (β (k + 1)) \ range (β l) ⊆
        jordanOutside (stripQuadBdy (β l) (β (l + 1))) := by
    rintro z ⟨(((hb | ht) | hk) | hk1), hnot⟩
    · have hzm : z.im = 0 := by
        rw [mem_segment_im_eq hb ((hβ0 k).trans (hβ0 (k + 1)).symm), hβ0 k]
      have hre_le : z.re ≤ (β (k + 1) 0).re := by
        have := (mem_segment_re_im_bounds hb).2.1
        rwa [max_eq_right (hβ_bot k (k + 1) (by omega)).le] at this
      have hlt : z.re < (β l 0).re := by
        by_cases heq : l = k + 1
        · subst heq
          refine lt_of_le_of_ne hre_le fun hre ↦ hnot ?_
          have : z = β (k + 1) 0 := Complex.ext hre (hzm.trans (hβ0 (k + 1)).symm)
          exact this ▸ mem_range_self 0
        · exact lt_of_le_of_lt hre_le (hβ_bot (k + 1) l (by omega))
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzm)
      rw [hzeq]
      exact stripQuad_out_bot hJl (hβ0 l) (hβ1 l) (hβ_open l) (hβ0 (l + 1)) (hβ1 (l + 1))
        (hβ_open (l + 1)) (hβ_bot l (l + 1) (by omega)) (Or.inl hlt)
    · have hzm : z.im = 1 := by
        rw [mem_segment_im_eq ht ((hβ1 k).trans (hβ1 (k + 1)).symm), hβ1 k]
      have hre_le : z.re ≤ (β (k + 1) 1).re := by
        have := (mem_segment_re_im_bounds ht).2.1
        rwa [max_eq_right (hβ_top k (k + 1) (by omega)).le] at this
      have hlt : z.re < (β l 1).re := by
        by_cases heq : l = k + 1
        · subst heq
          refine lt_of_le_of_ne hre_le fun hre ↦ hnot ?_
          have : z = β (k + 1) 1 := Complex.ext hre (hzm.trans (hβ1 (k + 1)).symm)
          exact this ▸ mem_range_self 1
        · exact lt_of_le_of_lt hre_le (hβ_top (k + 1) l (by omega))
      have hzeq : z = (z.re : ℂ) + Complex.I := Complex.ext (by simp) (by simpa using hzm)
      rw [hzeq]
      exact stripQuad_out_top hJl (hβ0 l) (hβ1 l) (hβ_open l) (hβ0 (l + 1)) (hβ1 (l + 1))
        (hβ_open (l + 1)) (hβ_top l (l + 1) (by omega)) (Or.inl hlt)
    · exact stripQuad_arc_subset_jordanOutside hJl (hβ0 l) (hβ1 l) (hβ_open l)
        (hβ0 (l + 1)) (hβ1 (l + 1)) (hβ_open (l + 1)) (hβ0 k) (hβ1 k) (hβ_open k)
        (hβ_bot l (l + 1) (by omega)) (hβ_top l (l + 1) (by omega))
        (hβ_disj k l (by omega)) (hβ_disj k (l + 1) (by omega))
        (Or.inl (hβ_bot k l hkl)) (Or.inl (hβ_top k l hkl)) hk
    · by_cases heq : l = k + 1
      · exact (hnot (heq ▸ hk1)).elim
      · exact stripQuad_arc_subset_jordanOutside hJl (hβ0 l) (hβ1 l) (hβ_open l)
          (hβ0 (l + 1)) (hβ1 (l + 1)) (hβ_open (l + 1)) (hβ0 (k + 1)) (hβ1 (k + 1))
          (hβ_open (k + 1)) (hβ_bot l (l + 1) (by omega)) (hβ_top l (l + 1) (by omega))
          (hβ_disj (k + 1) l (by omega)) (hβ_disj (k + 1) (l + 1) (by omega))
          (Or.inl (hβ_bot (k + 1) l (by omega))) (Or.inl (hβ_top (k + 1) l (by omega))) hk1
  refine ⟨hpart1, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · rw [disjoint_left]
    intro z hzk hzl
    by_cases hzin : z ∈ jordanInside (stripQuadBdy (β k) (β (k + 1)))
    · exact disjoint_left.mp hpart1 hzin hzl
    · have hzbdy : z ∈ stripQuadBdy (β k) (β (k + 1)) := by
        by_contra hnot
        exact hzin (mem_jordanInside_iff.mpr ⟨hzk, hnot⟩)
      have hnot_l : z ∉ range (β l) := fun hmem ↦ by
        have hout := stripQuad_arc_subset_jordanOutside hJk (hβ0 k) (hβ1 k) (hβ_open k)
          (hβ0 (k + 1)) (hβ1 (k + 1)) (hβ_open (k + 1)) (hβ0 l) (hβ1 l) (hβ_open l)
          (hβ_bot k (k + 1) (by omega)) (hβ_top k (k + 1) (by omega))
          (hβ_disj l k (by omega)) (hβ_disj l (k + 1) (by omega))
          (Or.inr (hβ_bot (k + 1) l hlt)) (Or.inr (hβ_top (k + 1) l hlt)) hmem
        exact mem_jordanOutside_iff.mp hout hzk
      exact mem_jordanOutside_iff.mp (hQk_compl_in_out_l ⟨hzbdy, hnot_l⟩) hzl
  · intro z ⟨hzk, hzl⟩
    by_contra hnot
    by_cases hzin : z ∈ jordanInside (stripQuadBdy (β k) (β (k + 1)))
    · exact disjoint_left.mp hpart1 hzin hzl
    · have hzbdy : z ∈ stripQuadBdy (β k) (β (k + 1)) := by
        by_contra hnb; exact hzin (mem_jordanInside_iff.mpr ⟨hzk, hnb⟩)
      exact mem_jordanOutside_iff.mp (hQk_compl_in_out_l ⟨hzbdy, heq ▸ hnot⟩) hzl

end StripSpanning

end TopologicalSpace
