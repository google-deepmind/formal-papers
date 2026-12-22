module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusSeamIsotopy
public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
public import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# The Two-Dimensional Annulus Theorem and Single-Seam-Crossing Annulus Isotopy

This module builds on the boundary-prescribed planar Schoenflies and disk-crosscut machinery in
`PlanarSchoenflies` and `PlanarPolygonal` to establish:

1. **The 2D Annulus Theorem**:
   - `TauCeti.exists_homeomorph_annulus_of_jordanCurves`: given nested planar Jordan curves
     `J₁ ⊆ filledHull J₂ \ J₂`, the closed annular region `filledHull J₂ \ (filledHull J₁ \ J₁)`
     is homeomorphic to `Circle × I` with `Circle × {0}` mapping onto `J₁` and `Circle × {1}`
     mapping onto `J₂`.
   - `TauCeti.exists_homeomorph_compactAnnulus_of_jordanCurves`: the same statement parametrized
     by the repository's model annulus `TopologicalSpace.CompactAnnulus`.

2. **Annulus crosscut isotopy and single-seam-crossing curve isotopy**:
   - `TauCeti.annulusQuotMap`: the standard seam-gluing quotient map `I × I → Circle × I` sending
     `(u, v) ↦ (Circle.exp (2 * π * u), v)`.
   - `TauCeti.exists_ambientIsotopy_annulus_of_crosscut`: any two simple crosscuts of `I × I`
     joining `(0, s₀)` to `(1, s₀)` through `Ioo 0 1 ×ˢ Ioo 0 1` are carried onto one another
     by an ambient isotopy of `Circle × I` fixing the boundary circles and the seam `{1} × I`
     pointwise.
   - `TauCeti.exists_ambientIsotopy_annulus_of_single_seam_crossing`: any essential simple closed
     curve `J ⊆ Circle × Ioo 0 1` meeting the seam `{1} × I` in a single point `(1, s₀)` is
     ambiently isotopic on `Circle × I`, relative to `Circle × {0, 1}` and the seam `{1} × I`,
     to the core circle `Circle × {s₀}`.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace TauCeti

/-! ### 1. Semicircle Decomposition of `Circle` -/

section Semicircles

private def upperSemicircle : Set Circle := {z : Circle | 0 ≤ (z : ℂ).im}

private def lowerSemicircle : Set Circle := {z : Circle | (z : ℂ).im ≤ 0}

private lemma isClosed_upperSemicircle : IsClosed upperSemicircle :=
  isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtypeVal)

private lemma isClosed_lowerSemicircle : IsClosed lowerSemicircle :=
  isClosed_le (Complex.continuous_im.comp continuous_subtypeVal) continuous_const

private lemma upperSemicircle_union_lowerSemicircle :
    upperSemicircle ∪ lowerSemicircle = univ := by
  ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ le_total 0 (z : ℂ).im⟩

private lemma circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h1 : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at h1
  nlinarith

private lemma circle_re_mem_Icc (z : Circle) : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
  have hsq := circle_re_sq_add_im_sq z
  have him : 0 ≤ (z : ℂ).im ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma arccos_re_div_pi_mem_I (z : Circle) :
    Real.arccos (z : ℂ).re / Real.pi ∈ I :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩

private noncomputable def upperSemicircleHomeo : I ≃ₜ upperSemicircle where
  toFun s := ⟨Circle.exp (Real.pi * (s : ℝ)), by
    change 0 ≤ (Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I)).im
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le s.property.2)⟩
  invFun z := ⟨Real.arccos (z.val : ℂ).re / Real.pi, arccos_re_div_pi_mem_I z.val⟩
  left_inv s := Subtype.ext <| by
    change Real.arccos (Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I)).re / Real.pi = s
    rw [Complex.exp_ofReal_mul_I_re, Real.arccos_cos (mul_nonneg Real.pi_pos.le s.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le s.property.2), mul_div_cancel_left₀ _ Real.pi_ne_zero]
  right_inv z := Subtype.ext <| Subtype.ext <| Complex.ext (by
    change (Complex.exp ((Real.pi * (Real.arccos (z.val : ℂ).re / Real.pi) : ℝ) * Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re, mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.cos_arccos (circle_re_mem_Icc z.val).1 (circle_re_mem_Icc z.val).2]) (by
    change (Complex.exp ((Real.pi * (Real.arccos (z.val : ℂ).re / Real.pi) : ℝ) * Complex.I)).im = _
    rw [Complex.exp_ofReal_mul_I_im, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos]
    have hsq : 1 - (z.val : ℂ).re ^ 2 = (z.val : ℂ).im ^ 2 := by
        linarith [circle_re_sq_add_im_sq z.val]
    rw [hsq, Real.sqrt_sq z.property])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_arccos.comp
      (Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_subtypeVal))).div_const _

private noncomputable def lowerSemicircleHomeo : I ≃ₜ lowerSemicircle where
  toFun s := ⟨Circle.exp (-(Real.pi * (s : ℝ))), by
    change (Complex.exp ((-(Real.pi * (s : ℝ)) : ℝ) * Complex.I)).im ≤ 0
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le s.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le s.property.2))⟩
  invFun z := ⟨Real.arccos (z.val : ℂ).re / Real.pi, arccos_re_div_pi_mem_I z.val⟩
  left_inv s := Subtype.ext <| by
    change Real.arccos (Complex.exp ((-(Real.pi * (s : ℝ)) : ℝ) * Complex.I)).re / Real.pi = s
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Real.arccos_cos (mul_nonneg Real.pi_pos.le s.property.1)
        (mul_le_of_le_one_right Real.pi_pos.le s.property.2),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  right_inv z := Subtype.ext <| Subtype.ext <| Complex.ext (by
    change (Complex.exp ((-(Real.pi * (Real.arccos (z.val : ℂ).re / Real.pi)) : ℝ) *
      Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.cos_arccos (circle_re_mem_Icc z.val).1 (circle_re_mem_Icc z.val).2]) (by
    change (Complex.exp ((-(Real.pi * (Real.arccos (z.val : ℂ).re / Real.pi)) : ℝ) *
      Complex.I)).im = _
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.sin_arccos]
    have hsq : 1 - (z.val : ℂ).re ^ 2 = (-(z.val : ℂ).im) ^ 2 := by
      linarith [circle_re_sq_add_im_sq z.val]
    rw [hsq, Real.sqrt_sq (neg_nonneg.mpr z.property), neg_neg])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal).neg
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_arccos.comp
      (Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_subtypeVal))).div_const _

private lemma upperSemicircleHomeo_symm_eq_lower (z : Circle)
    (hu : z ∈ upperSemicircle) (hl : z ∈ lowerSemicircle) :
    upperSemicircleHomeo.symm ⟨z, hu⟩ = lowerSemicircleHomeo.symm ⟨z, hl⟩ := rfl

private lemma upperSemicircleHomeo_zero : (upperSemicircleHomeo 0 : Circle) = 1 := by
  change Circle.exp (Real.pi * 0) = 1
  simp [Circle.exp_zero]

private lemma upperSemicircleHomeo_one : (upperSemicircleHomeo 1 : Circle) = -1 := by
  apply Subtype.ext
  change Complex.exp ((Real.pi * 1 : ℝ) * Complex.I) = -1
  simp [Complex.exp_pi_mul_I]

private lemma lowerSemicircleHomeo_zero : (lowerSemicircleHomeo 0 : Circle) = 1 := by
  change Circle.exp (-(Real.pi * 0)) = 1
  simp [Circle.exp_zero]

private lemma lowerSemicircleHomeo_one : (lowerSemicircleHomeo 1 : Circle) = -1 := by
  apply Subtype.ext
  change Complex.exp ((-(Real.pi * 1) : ℝ) * Complex.I) = -1
  simp [Complex.exp_neg, Complex.exp_pi_mul_I]

private lemma mem_upper_and_lower_iff (z : Circle) :
    (z ∈ upperSemicircle ∧ z ∈ lowerSemicircle) ↔ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨hu, hl⟩
    have him : (z : ℂ).im = 0 := le_antisymm hl hu
    have hre2 : (z : ℂ).re ^ 2 = 1 := by nlinarith [circle_re_sq_add_im_sq z, him]
    rcases sq_eq_one_iff.mp hre2 with h1 | h1
    · exact Or.inl (Subtype.ext (Complex.ext h1 him))
    · exact Or.inr (Subtype.ext (Complex.ext (by simpa using h1) (by simpa using him)))
  · rintro (rfl | rfl) <;> simp [upperSemicircle, lowerSemicircle]

end Semicircles

/-! ### 2. The Two-Dimensional Annulus Theorem -/

section AnnulusTheorem

private lemma filledHull_subset_re_band {J : Set ℂ} (hJ : IsJordanCurve J)
    {p₁ q₁ : ℂ} (hp₁ : ∀ z ∈ J, z.re ≤ p₁.re) (hq₁ : ∀ z ∈ J, q₁.re ≤ z.re) :
    (∀ z ∈ filledHull J, q₁.re ≤ z.re ∧ z.re ≤ p₁.re) ∧ q₁.re < p₁.re := by
  have hle : ∀ z ∈ filledHull J, z.re ≤ p₁.re := by
    intro z hz
    by_contra hlt
    push Not at hlt
    let H : Set ℂ := {w : ℂ | p₁.re < w.re}
    have hH_sub : H ⊆ Jᶜ := fun w hw hwJ ↦ not_le_of_gt hw (hp₁ w hwJ)
    have hH_pre : IsPreconnected H := by
      have hconv : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        change p₁.re < (a • x + b • y).re
        have hx' : p₁.re < x.re := hx; have hy' : p₁.re < y.re := hy
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ha with rfl | hap
        · rw [zero_add] at hab; subst hab; linarith
        · have h1 := mul_lt_mul_of_pos_left hx' hap
          have h2 := mul_le_mul_of_nonneg_left hy'.le hb
          have h3 : a * p₁.re + b * p₁.re = p₁.re := by rw [← add_mul, hab, one_mul]
          linarith
      exact hconv.isPreconnected
    have hH_cc : H ⊆ connectedComponentIn Jᶜ z :=
      hH_pre.subset_connectedComponentIn hlt hH_sub
    have hH_unbdd : ¬ Bornology.IsBounded H := by
      intro hbdd
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      let w : ℂ := ⟨max p₁.re 0 + |C| + 1, 0⟩
      have hwH : w ∈ H := by
        change p₁.re < max p₁.re 0 + |C| + 1; linarith [le_max_left p₁.re 0, abs_nonneg C]
      have hwn : ‖w‖ ≤ C := hC w hwH
      have hnorm : ‖w‖ = max p₁.re 0 + |C| + 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hpos : 0 ≤ max p₁.re 0 + |C| + 1 := by linarith [le_max_right p₁.re 0, abs_nonneg C]
        simpa [w, ← sq] using Real.sqrt_sq hpos
      linarith [le_abs_self C, le_max_right p₁.re 0]
    have hz_notJ : z ∉ J := fun hzJ ↦ not_le_of_gt hlt (hp₁ z hzJ)
    have hbdd_cc : Bornology.IsBounded (connectedComponentIn Jᶜ z) := by
      rw [← hJ.filledHull_sdiff_eq_connectedComponentIn ⟨hz, hz_notJ⟩]
      exact (isBounded_filledHull.mpr hJ.isCompact.isBounded).subset sdiff_subset
    exact hH_unbdd (hbdd_cc.subset hH_cc)
  have hge : ∀ z ∈ filledHull J, q₁.re ≤ z.re := by
    intro z hz
    by_contra hlt
    push Not at hlt
    let H : Set ℂ := {w : ℂ | w.re < q₁.re}
    have hH_sub : H ⊆ Jᶜ := fun w hw hwJ ↦ not_le_of_gt hw (hq₁ w hwJ)
    have hH_pre : IsPreconnected H := by
      have hconv : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        change (a • x + b • y).re < q₁.re
        have hx' : x.re < q₁.re := hx; have hy' : y.re < q₁.re := hy
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ha with rfl | hap
        · rw [zero_add] at hab; subst hab; linarith
        · have h1 := mul_lt_mul_of_pos_left hx' hap
          have h2 := mul_le_mul_of_nonneg_left hy'.le hb
          have h3 : a * q₁.re + b * q₁.re = q₁.re := by rw [← add_mul, hab, one_mul]
          linarith
      exact hconv.isPreconnected
    have hH_cc : H ⊆ connectedComponentIn Jᶜ z :=
      hH_pre.subset_connectedComponentIn hlt hH_sub
    have hH_unbdd : ¬ Bornology.IsBounded H := by
      intro hbdd
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      let w : ℂ := ⟨min q₁.re 0 - |C| - 1, 0⟩
      have hwH : w ∈ H := by
        change min q₁.re 0 - |C| - 1 < q₁.re; linarith [min_le_left q₁.re 0, abs_nonneg C]
      have hwn : ‖w‖ ≤ C := hC w hwH
      have hnorm : ‖w‖ = -(min q₁.re 0 - |C| - 1) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hneg : 0 ≤ -(min q₁.re 0 - |C| - 1) := by linarith [min_le_right q₁.re 0, abs_nonneg C]
        have hsq : (min q₁.re 0 - |C| - 1) * (min q₁.re 0 - |C| - 1) + 0 * 0 =
            (-(min q₁.re 0 - |C| - 1)) ^ 2 := by ring
        dsimp only [w]; rw [hsq, Real.sqrt_sq hneg]
      linarith [le_abs_self C, min_le_right q₁.re 0]
    have hz_notJ : z ∉ J := fun hzJ ↦ not_le_of_gt hlt (hq₁ z hzJ)
    have hbdd_cc : Bornology.IsBounded (connectedComponentIn Jᶜ z) := by
      rw [← hJ.filledHull_sdiff_eq_connectedComponentIn ⟨hz, hz_notJ⟩]
      exact (isBounded_filledHull.mpr hJ.isCompact.isBounded).subset sdiff_subset
    exact hH_unbdd (hbdd_cc.subset hH_cc)
  refine ⟨fun z hz ↦ ⟨hge z hz, hle z hz⟩, ?_⟩
  obtain ⟨w, hw⟩ := hJ.nonempty_filledHull_sdiff
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ.isClosed.isOpen_filledHull_sdiff w hw
  have hwR : (w + (r / 2 : ℝ)) ∈ filledHull J :=
    (hball (by
      rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      linarith)).1
  have hwL : (w - (r / 2 : ℝ)) ∈ filledHull J :=
    (hball (by
      rw [mem_ball, Complex.dist_eq, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      linarith)).1
  have h1 := hle _ hwR
  have h2 := hge _ hwL
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h1 h2
  linarith

private theorem exists_homeomorph_annulus_inside_unitBall {J : Set ℂ} (hJ : IsJordanCurve J)
    (hJball : J ⊆ ball (0 : ℂ) 1) :
    ∃ e : (Circle × I) ≃ₜ ↥(closedBall (0 : ℂ) 1 \ (filledHull J \ J)),
      (∀ z : Circle, (e (z, 0) : ℂ) ∈ J) ∧
      (∀ z : Circle, (e (z, 1) : ℂ) ∈ sphere (0 : ℂ) 1) ∧
      ((fun p : Circle × I ↦ (e p : ℂ)) '' (univ ×ˢ {(0 : I)}) = J) ∧
      ((fun p : Circle × I ↦ (e p : ℂ)) '' (univ ×ˢ {(1 : I)}) = sphere (0 : ℂ) 1) := by
  -- Step 1: extremal points `p₁, q₁ ∈ J` for `Complex.re`.
  obtain ⟨p₁, hp₁J, hp₁max⟩ :=
    hJ.isCompact.exists_isMaxOn hJ.nonempty Complex.continuous_re.continuousOn
  obtain ⟨q₁, hq₁J, hq₁min⟩ :=
    hJ.isCompact.exists_isMinOn hJ.nonempty Complex.continuous_re.continuousOn
  obtain ⟨hband, hq_lt_p⟩ :=
    filledHull_subset_re_band hJ (fun z hz ↦ hp₁max hz) (fun z hz ↦ hq₁min hz)
  have hp₁_norm : p₁.re ^ 2 + p₁.im ^ 2 < 1 := by
    have hlt : ‖p₁‖ < 1 := mem_ball_zero_iff.mp (hJball hp₁J)
    have hsq : Complex.normSq p₁ = ‖p₁‖ ^ 2 := Complex.normSq_eq_norm_sq p₁
    rw [Complex.normSq_apply] at hsq
    nlinarith [norm_nonneg p₁]
  have hq₁_norm : q₁.re ^ 2 + q₁.im ^ 2 < 1 := by
    have hlt : ‖q₁‖ < 1 := mem_ball_zero_iff.mp (hJball hq₁J)
    have hsq : Complex.normSq q₁ = ‖q₁‖ ^ 2 := Complex.normSq_eq_norm_sq q₁
    rw [Complex.normSq_apply] at hsq
    nlinarith [norm_nonneg q₁]
  -- Step 2: horizontal rays `rP` (right from `p₁`) and `rQ` (left from `q₁`) to `sphere 0 1`.
  let p₂ : ℂ := ⟨Real.sqrt (1 - p₁.im ^ 2), p₁.im⟩
  let q₂ : ℂ := ⟨-Real.sqrt (1 - q₁.im ^ 2), q₁.im⟩
  have hp₂_re_sq : p₂.re ^ 2 = 1 - p₁.im ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq₂_re_sq : q₂.re ^ 2 = 1 - q₁.im ^ 2 := by
    change (-Real.sqrt (1 - q₁.im ^ 2)) ^ 2 = 1 - q₁.im ^ 2
    rw [neg_sq, Real.sq_sqrt (by nlinarith)]
  have hp₂_sph : p₂ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖p₂‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change p₂.re * p₂.re + p₁.im * p₁.im = 1; nlinarith
    nlinarith [norm_nonneg p₂]
  have hq₂_sph : q₂ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖q₂‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change q₂.re * q₂.re + q₁.im * q₁.im = 1; nlinarith
    nlinarith [norm_nonneg q₂]
  have hp₁_lt_p₂ : p₁.re < p₂.re := by
    have hp₂_nonneg : 0 ≤ p₂.re := Real.sqrt_nonneg _
    nlinarith
  have hq₂_lt_q₁ : q₂.re < q₁.re := by
    have hq₂_nonpos : q₂.re ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
    nlinarith
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun h ↦ hp₁_lt_p₂.ne (congrArg Complex.re h)
  have hq₁_ne_q₂ : q₁ ≠ q₂ := fun h ↦ hq₂_lt_q₁.ne' (congrArg Complex.re h)
  have hp₁_ne_q₁ : p₁ ≠ q₁ := fun h ↦ hq_lt_p.ne' (congrArg Complex.re h)
  have hp₂_ne_q₂ : p₂ ≠ q₂ := fun h ↦ (lt_trans hq₂_lt_q₁ (lt_trans hq_lt_p hp₁_lt_p₂)).ne'
    (congrArg Complex.re h)
  let rP : Path p₁ p₂ := complexSegmentPath p₁ p₂
  let rQ : Path q₁ q₂ := complexSegmentPath q₁ q₂
  have hrP_inj : Injective rP := injective_segmentPath hp₁_ne_p₂
  have hrQ_inj : Injective rQ := injective_segmentPath hq₁_ne_q₂
  have hrP_re (t : I) : (rP t).re = p₁.re + (t : ℝ) * (p₂.re - p₁.re) := by
    simp only [rP, complexSegmentPath_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hrP_im (t : I) : (rP t).im = p₁.im := by
    simp only [rP, complexSegmentPath_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, p₂]; ring
  have hrQ_re (t : I) : (rQ t).re = q₁.re - (t : ℝ) * (q₁.re - q₂.re) := by
    simp only [rQ, complexSegmentPath_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hrQ_im (t : I) : (rQ t).im = q₁.im := by
    simp only [rQ, complexSegmentPath_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, q₂]; ring
  have hrP_ball : ∀ t : I, (t : ℝ) < 1 → rP t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff]
    have hre_lt : (rP t).re < p₂.re := by rw [hrP_re]; nlinarith
    have hre_gt : -p₂.re < (rP t).re := by
      have hp₂_pos : 0 < p₂.re := by nlinarith [Real.sqrt_nonneg (1 - p₁.im ^ 2)]
      have h1 : -p₂.re < p₁.re := by nlinarith
      rw [hrP_re]; nlinarith [t.property.1]
    have hsq : ‖rP t‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hrP_im]; nlinarith
    nlinarith [norm_nonneg (rP t)]
  have hrQ_ball : ∀ t : I, (t : ℝ) < 1 → rQ t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff]
    have hre_gt : q₂.re < (rQ t).re := by rw [hrQ_re]; nlinarith
    have hre_lt : (rQ t).re < -q₂.re := by
      have h1 : q₁.re < -q₂.re := by nlinarith [Real.sqrt_nonneg (1 - q₁.im ^ 2)]
      rw [hrQ_re]; nlinarith [t.property.1]
    have hsq : ‖rQ t‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hrQ_im]; nlinarith
    nlinarith [norm_nonneg (rQ t)]
  have hrP_inter_fill : range rP ∩ filledHull J = {p₁} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]
      exact ⟨rP.source_mem_range, subset_filledHull hp₁J⟩)
    rintro z ⟨⟨t, rfl⟩, hz⟩
    have hle := (hband (rP t) hz).2
    rw [hrP_re] at hle
    have ht0 : (t : ℝ) = 0 := by nlinarith [t.property.1]
    have : t = 0 := Subtype.ext ht0
    rw [this, rP.source]; rfl
  have hrQ_inter_fill : range rQ ∩ filledHull J = {q₁} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]
      exact ⟨rQ.source_mem_range, subset_filledHull hq₁J⟩)
    rintro z ⟨⟨t, rfl⟩, hz⟩
    have hge := (hband (rQ t) hz).1
    rw [hrQ_re] at hge
    have ht0 : (t : ℝ) = 0 := by nlinarith [t.property.1]
    have : t = 0 := Subtype.ext ht0
    rw [this, rQ.source]; rfl
  have hrP_inter_sph : range rP ∩ sphere (0 : ℂ) 1 = {p₂} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨rP.target_mem_range, hp₂_sph⟩)
    rintro z ⟨⟨t, rfl⟩, hzs⟩
    have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 <| by
      by_contra hlt; push Not at hlt
      have h1 : ‖rP t‖ = 1 := mem_sphere_zero_iff_norm.mp hzs
      have h2 : ‖rP t‖ < 1 := mem_ball_zero_iff.mp (hrP_ball t hlt)
      linarith
    have : t = 1 := Subtype.ext ht1
    rw [this, rP.target]; rfl
  have hrQ_inter_sph : range rQ ∩ sphere (0 : ℂ) 1 = {q₂} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨rQ.target_mem_range, hq₂_sph⟩)
    rintro z ⟨⟨t, rfl⟩, hzs⟩
    have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 <| by
      by_contra hlt; push Not at hlt
      have h1 : ‖rQ t‖ = 1 := mem_sphere_zero_iff_norm.mp hzs
      have h2 : ‖rQ t‖ < 1 := mem_ball_zero_iff.mp (hrQ_ball t hlt)
      linarith
    have : t = 1 := Subtype.ext ht1
    rw [this, rQ.target]; rfl
  have hrPQ_disj : Disjoint (range rP) (range rQ) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨t, rfl⟩ ⟨s, hs⟩
    have h1 : p₁.re ≤ (rP t).re := by rw [hrP_re]; nlinarith [t.property.1]
    have h2 : (rQ s).re ≤ q₁.re := by rw [hrQ_re]; nlinarith [s.property.1]
    rw [hs] at h2; linarith
  -- Step 3: split `J` and `sphere 0 1` into arcs.
  obtain ⟨α₁, α₂, hα₁, hα₂, hαU, hαI⟩ := exists_jordan_arcs_of_ne hJ hp₁J hq₁J hp₁_ne_q₁
  obtain ⟨β₁₀, β₂₀, hβ₁₀, hβ₂₀, hβ₀U, hβ₀I⟩ := exists_sphere_arcs_of_ne hp₂_sph hq₂_sph hp₂_ne_q₂
  have hrP_α (α : Path p₁ q₁) (hsub : range α ⊆ J) : range rP ∩ range α = {p₁} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨rP.source_mem_range, α.source_mem_range⟩)
    exact (inter_subset_inter_right _ (hsub.trans subset_filledHull)).trans hrP_inter_fill.subset
  have hrQ_α (α : Path p₁ q₁) (hsub : range α ⊆ J) : range rQ ∩ range α = {q₁} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨rQ.source_mem_range, α.target_mem_range⟩)
    exact (inter_subset_inter_right _ (hsub.trans subset_filledHull)).trans hrQ_inter_fill.subset
  have hrP_β (β : Path p₂ q₂) (hsub : range β ⊆ sphere (0 : ℂ) 1) : range rP ∩ range β = {p₂} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨rP.target_mem_range, β.source_mem_range⟩)
    exact (inter_subset_inter_right _ hsub).trans hrP_inter_sph.subset
  have hrQ_β (β : Path p₂ q₂) (hsub : range β ⊆ sphere (0 : ℂ) 1) : range rQ ∩ range β = {q₂} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨rQ.target_mem_range, β.target_mem_range⟩)
    exact (inter_subset_inter_right _ hsub).trans hrQ_inter_sph.subset
  have hα₁_sub : range α₁ ⊆ J := hαU ▸ subset_union_left
  have hα₂_sub : range α₂ ⊆ J := hαU ▸ subset_union_right
  -- Build the interior crosscut `γ₁ : Path p₂ q₂` of `closedBall 0 1`.
  let γ₁ : Path p₂ q₂ := rP.symm.trans (α₁.trans rQ)
  have hγ₁_range : range γ₁ = range rP ∪ range α₁ ∪ range rQ := by
    simp only [γ₁, Path.trans_range, Path.symm_range, union_assoc]
  have hα₁rQ_inj : Injective (α₁.trans rQ) :=
    injective_path_trans_of_inter_singleton hα₁ hrQ_inj
      (inter_comm _ _ ▸ hrQ_α α₁ hα₁_sub)
  have hγ₁_inj : Injective γ₁ := by
    refine injective_path_trans_of_inter_singleton
      (hrP_inj.comp (Function.Involutive.injective unitInterval.symm_symm)) hα₁rQ_inj ?_
    rw [Path.symm_range, Path.trans_range, inter_union_distrib_left,
      hrP_α α₁ hα₁_sub, hrPQ_disj.inter_eq, union_empty]
  have hγ₁_int : γ₁ '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro z ⟨t, ht, rfl⟩
    by_contra hnb
    have hmem : γ₁ t ∈ range rP ∪ range α₁ ∪ range rQ := hγ₁_range ▸ mem_range_self t
    have hnorm1 : ‖γ₁ t‖ = 1 := by
      have hle : ‖γ₁ t‖ ≤ 1 := by
        rcases hmem with (⟨s, hs⟩ | hzα) | ⟨s, hs⟩
        · rw [← hs]; rcases eq_or_lt_of_le s.property.2 with hs1 | hs1
          · have : s = 1 := Subtype.ext hs1; rw [this, rP.target]
            exact le_of_eq (mem_sphere_zero_iff_norm.mp hp₂_sph)
          · exact (mem_ball_zero_iff.mp (hrP_ball s hs1)).le
        · exact (mem_ball_zero_iff.mp (hJball (hα₁_sub hzα))).le
        · rw [← hs]; rcases eq_or_lt_of_le s.property.2 with hs1 | hs1
          · have : s = 1 := Subtype.ext hs1; rw [this, rQ.target]
            exact le_of_eq (mem_sphere_zero_iff_norm.mp hq₂_sph)
          · exact (mem_ball_zero_iff.mp (hrQ_ball s hs1)).le
      exact le_antisymm hle (not_lt.mp (by simpa [mem_ball_zero_iff] using hnb))
    have hsph : γ₁ t ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hnorm1
    rcases hmem with (hzP | hzα) | hzQ
    · have hp : γ₁ t = p₂ := mem_singleton_iff.mp (hrP_inter_sph ▸ ⟨hzP, hsph⟩)
      exact ht.1.ne' (hγ₁_inj (hp.trans γ₁.source.symm))
    · have hlt : ‖γ₁ t‖ < 1 := mem_ball_zero_iff.mp (hJball (hα₁_sub hzα))
      linarith
    · have hq : γ₁ t = q₂ := mem_singleton_iff.mp (hrQ_inter_sph ▸ ⟨hzQ, hsph⟩)
      exact ht.2.ne (hγ₁_inj (hq.trans γ₁.target.symm))
  -- Step 4: orient `(β₁, β₂)` so that `α₂ '' Ioo 0 1 ⊆ jordanInside (range β₂ ∪ range γ₁)`.
  have hchoose_β : ∃ β₁ β₂ : Path p₂ q₂,
      Injective β₁ ∧ Injective β₂ ∧
      range β₁ ∪ range β₂ = sphere (0 : ℂ) 1 ∧
      range β₁ ∩ range β₂ = {p₂, q₂} ∧
      α₂ '' Ioo (0 : I) 1 ⊆ filledHull (range β₂ ∪ range γ₁) \ (range β₂ ∪ range γ₁) := by
    have hβ₁₀_sub : range β₁₀ ⊆ sphere (0 : ℂ) 1 := hβ₀U ▸ subset_union_left
    have hβ₂₀_sub : range β₂₀ ⊆ sphere (0 : ℂ) 1 := hβ₀U ▸ subset_union_right
    have hT0 : IsThetaTriad β₁₀ γ₁ β₂₀ := by
      refine isThetaTriad_iff.mpr ⟨hβ₁₀, hγ₁_inj, hβ₂₀, ?_, ?_, hβ₀I⟩
      · rw [hγ₁_range]
        refine Subset.antisymm ?_ (by
          rintro z (rfl | rfl)
          · exact ⟨β₁₀.source_mem_range, Or.inl (Or.inl rP.target_mem_range)⟩
          · exact ⟨β₁₀.target_mem_range, Or.inr rQ.target_mem_range⟩)
        rintro z ⟨hzβ, (hzP | hzα) | hzQ⟩
        · exact Or.inl (mem_singleton_iff.mp (hrP_β β₁₀ hβ₁₀_sub ▸ ⟨hzP, hzβ⟩))
        · have h1 := mem_sphere_zero_iff_norm.mp (hβ₁₀_sub hzβ)
          have h2 := mem_ball_zero_iff.mp (hJball (hα₁_sub hzα))
          linarith
        · exact Or.inr (mem_singleton_iff.mp (hrQ_β β₁₀ hβ₁₀_sub ▸ ⟨hzQ, hzβ⟩))
      · rw [hγ₁_range]
        refine Subset.antisymm ?_ (by
          rintro z (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rP.target_mem_range), β₂₀.source_mem_range⟩
          · exact ⟨Or.inr rQ.target_mem_range, β₂₀.target_mem_range⟩)
        rintro z ⟨(hzP | hzα) | hzQ, hzβ⟩
        · exact Or.inl (mem_singleton_iff.mp (hrP_β β₂₀ hβ₂₀_sub ▸ ⟨hzP, hzβ⟩))
        · have h1 := mem_sphere_zero_iff_norm.mp (hβ₂₀_sub hzβ)
          have h2 := mem_ball_zero_iff.mp (hJball (hα₁_sub hzα))
          linarith
        · exact Or.inr (mem_singleton_iff.mp (hrQ_β β₂₀ hβ₂₀_sub ▸ ⟨hzQ, hzβ⟩))
    have hcross0 : γ₁ '' Ioo (0 : I) 1 ⊆
        filledHull (range β₁₀ ∪ range β₂₀) \ (range β₁₀ ∪ range β₂₀) := by
      rw [hβ₀U, filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]; exact hγ₁_int
    have hcut := hT0.inside_sdiff_range_eq_union_of_crosscut hcross0
    rw [hβ₀U, filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere] at hcut
    have hα₂_sub_cut : α₂ '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 \ range γ₁ := by
      rintro z ⟨t, ht, rfl⟩
      refine ⟨hJball (hα₂_sub (mem_range_self t)), fun hmem ↦ ?_⟩
      rw [hγ₁_range] at hmem
      rcases hmem with (hzP | hzα₁) | hzQ
      · have hp : α₂ t = p₁ := mem_singleton_iff.mp (hrP_α α₂ hα₂_sub ▸ ⟨hzP, mem_range_self t⟩)
        exact ht.1.ne' (hα₂ (hp.trans α₂.source.symm))
      · have hpq : α₂ t ∈ ({p₁, q₁} : Set ℂ) := hαI ▸ ⟨hzα₁, mem_range_self t⟩
        rcases hpq with hp | hq
        · exact ht.1.ne' (hα₂ (hp.trans α₂.source.symm))
        · exact ht.2.ne (hα₂ (hq.trans α₂.target.symm))
      · have hq : α₂ t = q₁ := mem_singleton_iff.mp (hrQ_α α₂ hα₂_sub ▸ ⟨hzQ, mem_range_self t⟩)
        exact ht.2.ne (hα₂ (hq.trans α₂.target.symm))
    have hα₂_pre : IsPreconnected (α₂ '' Ioo (0 : I) 1) :=
      (isPreconnected_Ioo (a := (0 : I)) (b := 1)).image α₂ α₂.continuous.continuousOn
    rcases hα₂_pre.subset_or_subset hT0.isJordanCurve_union_left.isClosed.isOpen_filledHull_sdiff
        hT0.symm₂₃.isJordanCurve_union_mid.isClosed.isOpen_filledHull_sdiff
        (hT0.disjoint_inside_of_crosscut hcross0) (hα₂_sub_cut.trans hcut.subset) with h1 | h2
    · exact ⟨β₂₀, β₁₀, hβ₂₀, hβ₁₀, union_comm _ _ ▸ hβ₀U, inter_comm _ _ ▸ hβ₀I, h1⟩
    · exact ⟨β₁₀, β₂₀, hβ₁₀, hβ₂₀, hβ₀U, hβ₀I, h2⟩
  obtain ⟨β₁, β₂, hβ₁, hβ₂, hβU, hβI, hα₂_in_side⟩ := hchoose_β
  have hβ₁_sub : range β₁ ⊆ sphere (0 : ℂ) 1 := hβU ▸ subset_union_left
  have hβ₂_sub : range β₂ ⊆ sphere (0 : ℂ) 1 := hβU ▸ subset_union_right
  -- Step 5: set up both theta triads and prove `D₁ ∪ D₂ = closedBall 0 1 \ jordanInside J` and
  -- `D₁ ∩ D₂ = range rP ∪ range rQ`.
  let δ : Path p₁ q₁ := rP.trans (β₂.trans rQ.symm)
  have hδ_range : range δ = range rP ∪ range β₂ ∪ range rQ := by
    simp only [δ, Path.trans_range, Path.symm_range, union_assoc]
  have hβ₂rQ_inj : Injective (β₂.trans rQ.symm) :=
    injective_path_trans_of_inter_singleton hβ₂
      (hrQ_inj.comp (Function.Involutive.injective unitInterval.symm_symm))
      (by rw [Path.symm_range, inter_comm]; exact hrQ_β β₂ hβ₂_sub)
  have hδ_inj : Injective δ := by
    refine injective_path_trans_of_inter_singleton hrP_inj hβ₂rQ_inj ?_
    rw [Path.trans_range, Path.symm_range, inter_union_distrib_left,
      hrP_β β₂ hβ₂_sub, hrPQ_disj.inter_eq, union_empty]
  have hC_mid_eq : range α₁ ∪ range δ = range β₂ ∪ range γ₁ := by
    rw [hδ_range, hγ₁_range]; ext z; simp only [mem_union]; tauto
  have hT₁ : IsThetaTriad β₁ γ₁ β₂ := by
    refine isThetaTriad_iff.mpr ⟨hβ₁, hγ₁_inj, hβ₂, ?_, ?_, hβI⟩
    · rw [hγ₁_range]
      refine Subset.antisymm ?_ (by
        rintro z (rfl | rfl)
        · exact ⟨β₁.source_mem_range, Or.inl (Or.inl rP.target_mem_range)⟩
        · exact ⟨β₁.target_mem_range, Or.inr rQ.target_mem_range⟩)
      rintro z ⟨hzβ, (hzP | hzα) | hzQ⟩
      · exact Or.inl (mem_singleton_iff.mp (hrP_β β₁ hβ₁_sub ▸ ⟨hzP, hzβ⟩))
      · have h1 := mem_sphere_zero_iff_norm.mp (hβ₁_sub hzβ)
        have h2 := mem_ball_zero_iff.mp (hJball (hα₁_sub hzα)); linarith
      · exact Or.inr (mem_singleton_iff.mp (hrQ_β β₁ hβ₁_sub ▸ ⟨hzQ, hzβ⟩))
    · rw [hγ₁_range]
      refine Subset.antisymm ?_ (by
        rintro z (rfl | rfl)
        · exact ⟨Or.inl (Or.inl rP.target_mem_range), β₂.source_mem_range⟩
        · exact ⟨Or.inr rQ.target_mem_range, β₂.target_mem_range⟩)
      rintro z ⟨(hzP | hzα) | hzQ, hzβ⟩
      · exact Or.inl (mem_singleton_iff.mp (hrP_β β₂ hβ₂_sub ▸ ⟨hzP, hzβ⟩))
      · have h1 := mem_sphere_zero_iff_norm.mp (hβ₂_sub hzβ)
        have h2 := mem_ball_zero_iff.mp (hJball (hα₁_sub hzα)); linarith
      · exact Or.inr (mem_singleton_iff.mp (hrQ_β β₂ hβ₂_sub ▸ ⟨hzQ, hzβ⟩))
  have hcross₁ : γ₁ '' Ioo (0 : I) 1 ⊆
      filledHull (range β₁ ∪ range β₂) \ (range β₁ ∪ range β₂) := by
    rw [hβU, filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]; exact hγ₁_int
  have hT₂ : IsThetaTriad α₁ α₂ δ := by
    refine isThetaTriad_iff.mpr ⟨hα₁, hα₂, hδ_inj, hαI, ?_, ?_⟩
    · rw [hδ_range]
      refine Subset.antisymm ?_ (by
        rintro z (rfl | rfl)
        · exact ⟨α₂.source_mem_range, Or.inl (Or.inl rP.source_mem_range)⟩
        · exact ⟨α₂.target_mem_range, Or.inr rQ.source_mem_range⟩)
      rintro z ⟨hzα, (hzP | hzβ) | hzQ⟩
      · exact Or.inl (mem_singleton_iff.mp (hrP_α α₂ hα₂_sub ▸ ⟨hzP, hzα⟩))
      · have h1 := mem_sphere_zero_iff_norm.mp (hβ₂_sub hzβ)
        have h2 := mem_ball_zero_iff.mp (hJball (hα₂_sub hzα)); linarith
      · exact Or.inr (mem_singleton_iff.mp (hrQ_α α₂ hα₂_sub ▸ ⟨hzQ, hzα⟩))
    · rw [hδ_range]
      refine Subset.antisymm ?_ (by
        rintro z (rfl | rfl)
        · exact ⟨α₁.source_mem_range, Or.inl (Or.inl rP.source_mem_range)⟩
        · exact ⟨α₁.target_mem_range, Or.inr rQ.source_mem_range⟩)
      rintro z ⟨hzα, (hzP | hzβ) | hzQ⟩
      · exact Or.inl (mem_singleton_iff.mp (hrP_α α₁ hα₁_sub ▸ ⟨hzP, hzα⟩))
      · have h1 := mem_sphere_zero_iff_norm.mp (hβ₂_sub hzβ)
        have h2 := mem_ball_zero_iff.mp (hJball (hα₁_sub hzα)); linarith
      · exact Or.inr (mem_singleton_iff.mp (hrQ_α α₁ hα₁_sub ▸ ⟨hzQ, hzα⟩))
  have hcross₂ : α₂ '' Ioo (0 : I) 1 ⊆
      filledHull (range α₁ ∪ range δ) \ (range α₁ ∪ range δ) := hC_mid_eq ▸ hα₂_in_side
  let K₁ : Set ℂ := range α₁ ∪ range β₁ ∪ range rP ∪ range rQ
  let K₂ : Set ℂ := range α₂ ∪ range β₂ ∪ range rP ∪ range rQ
  have hK₁_eq : K₁ = range β₁ ∪ range γ₁ := by
    dsimp only [K₁]; rw [hγ₁_range]; ext z; simp only [mem_union]; tauto
  have hK₂_eq : K₂ = range δ ∪ range α₂ := by
    dsimp only [K₂]; rw [hδ_range]; ext z; simp only [mem_union]; tauto
  let D₁ : Set ℂ := filledHull K₁
  let D₂ : Set ℂ := filledHull K₂
  have hD₁_eq : D₁ = filledHull (range β₁ ∪ range γ₁) := congrArg filledHull hK₁_eq
  have hD₂_eq : D₂ = filledHull (range δ ∪ range α₂) := congrArg filledHull hK₂_eq
  have hD₁_cup_mid : D₁ ∪ filledHull (range β₂ ∪ range γ₁) = closedBall (0 : ℂ) 1 := by
    rw [hD₁_eq, ← hT₁.filledHull_eq_union_of_crosscut hcross₁, hβU, filledHull_sphere 0 zero_le_one]
  have hD₁_cap_mid : D₁ ∩ filledHull (range β₂ ∪ range γ₁) = range γ₁ := by
    rw [hD₁_eq]; exact hT₁.filledHull_inter_filledHull_of_crosscut hcross₁
  have hJ_cup_D₂ : filledHull J ∪ D₂ = filledHull (range β₂ ∪ range γ₁) := by
    rw [hD₂_eq, ← hαU, ← hC_mid_eq]
    exact (hT₂.filledHull_eq_union_of_crosscut hcross₂).symm
  have hJ_cap_D₂ : filledHull J ∩ D₂ = range α₂ := by
    rw [hD₂_eq, ← hαU]
    exact hT₂.filledHull_inter_filledHull_of_crosscut hcross₂
  have hD₁_disj_inJ : Disjoint D₁ (filledHull J \ J) := by
    refine disjoint_left.mpr fun z hz1 ⟨hzfJ, hznJ⟩ ↦ ?_
    have hzmid : z ∈ filledHull (range β₂ ∪ range γ₁) := hJ_cup_D₂ ▸ Or.inl hzfJ
    have hzγ₁ : z ∈ range γ₁ := hD₁_cap_mid ▸ ⟨hz1, hzmid⟩
    rw [hγ₁_range] at hzγ₁
    rcases hzγ₁ with (hzP | hzα₁) | hzQ
    · have hzp : z = p₁ := mem_singleton_iff.mp (hrP_inter_fill ▸ ⟨hzP, hzfJ⟩)
      exact hznJ (hzp ▸ hp₁J)
    · exact hznJ (hα₁_sub hzα₁)
    · have hzq : z = q₁ := mem_singleton_iff.mp (hrQ_inter_fill ▸ ⟨hzQ, hzfJ⟩)
      exact hznJ (hzq ▸ hq₁J)
  have hD₂_disj_inJ : Disjoint D₂ (filledHull J \ J) := by
    refine disjoint_left.mpr fun z hz2 ⟨hzfJ, hznJ⟩ ↦ ?_
    have hzα₂ : z ∈ range α₂ := hJ_cap_D₂ ▸ ⟨hzfJ, hz2⟩
    exact hznJ (hα₂_sub hzα₂)
  have hD_union : D₁ ∪ D₂ = closedBall (0 : ℂ) 1 \ (filledHull J \ J) := by
    refine Subset.antisymm ?_ ?_
    · rintro z (hz1 | hz2)
      · exact ⟨hD₁_cup_mid ▸ Or.inl hz1, disjoint_left.mp hD₁_disj_inJ hz1⟩
      · have hzmid : z ∈ filledHull (range β₂ ∪ range γ₁) := hJ_cup_D₂ ▸ Or.inr hz2
        exact ⟨hD₁_cup_mid ▸ Or.inr hzmid, disjoint_left.mp hD₂_disj_inJ hz2⟩
    · rintro z ⟨hzB, hznIn⟩
      rcases (hD₁_cup_mid.symm ▸ hzB : z ∈ D₁ ∪ filledHull (range β₂ ∪ range γ₁)) with hz1 | hzmid
      · exact Or.inl hz1
      · rcases (hJ_cup_D₂.symm ▸ hzmid : z ∈ filledHull J ∪ D₂) with hzfJ | hz2
        · have hzJ : z ∈ J := by_contra fun hnJ ↦ hznIn ⟨hzfJ, hnJ⟩
          rcases (hαU.symm ▸ hzJ : z ∈ range α₁ ∪ range α₂) with h1 | h2
          · exact Or.inl (subset_filledHull (Or.inl (Or.inl (Or.inl h1))))
          · exact Or.inr (subset_filledHull (Or.inl (Or.inl (Or.inl h2))))
        · exact Or.inr hz2
  have hD_inter : D₁ ∩ D₂ = range rP ∪ range rQ := by
    refine Subset.antisymm ?_ (subset_inter
      (union_subset ((subset_union_right.trans subset_union_left).trans subset_filledHull)
        (subset_union_right.trans subset_filledHull))
      (union_subset ((subset_union_right.trans subset_union_left).trans subset_filledHull)
        (subset_union_right.trans subset_filledHull)))
    rintro z ⟨hz1, hz2⟩
    have hzmid : z ∈ filledHull (range β₂ ∪ range γ₁) := hJ_cup_D₂ ▸ Or.inr hz2
    have hzγ₁ : z ∈ range γ₁ := hD₁_cap_mid ▸ ⟨hz1, hzmid⟩
    rw [hγ₁_range] at hzγ₁
    rcases hzγ₁ with (hzP | hzα₁) | hzQ
    · exact Or.inl hzP
    · have hzα₂ : z ∈ range α₂ := hJ_cap_D₂ ▸ ⟨subset_filledHull (hα₁_sub hzα₁), hz2⟩
      rcases (hαI ▸ ⟨hzα₁, hzα₂⟩ : z ∈ ({p₁, q₁} : Set ℂ)) with rfl | rfl
      · exact Or.inl rP.source_mem_range
      · exact Or.inr rQ.source_mem_range
    · exact Or.inr hzQ
  -- Step 6: four-arc Schoenflies on each half, then glue along the two semicircles!
  have hdisj_αβ (α : Path p₁ q₁) (β : Path p₂ q₂) (hαs : range α ⊆ J)
      (hβs : range β ⊆ sphere (0 : ℂ) 1) : Disjoint (range α) (range β) :=
    disjoint_left.mpr fun z hzα hzβ ↦ by
      have h1 := mem_ball_zero_iff.mp (hJball (hαs hzα))
      have h2 := mem_sphere_zero_iff_norm.mp (hβs hzβ); linarith
  obtain ⟨hJK₁, e₁, he₁B, he₁T, he₁L, he₁R⟩ :=
    exists_homeomorph_unitSquare_filledHull_of_fourArcs hα₁ hβ₁ hrP_inj hrQ_inj
      (hdisj_αβ α₁ β₁ hα₁_sub hβ₁_sub) hrPQ_disj
      (inter_comm _ _ ▸ hrP_α α₁ hα₁_sub) (inter_comm _ _ ▸ hrQ_α α₁ hα₁_sub)
      (inter_comm _ _ ▸ hrP_β β₁ hβ₁_sub) (inter_comm _ _ ▸ hrQ_β β₁ hβ₁_sub)
  obtain ⟨hJK₂, e₂, he₂B, he₂T, he₂L, he₂R⟩ :=
    exists_homeomorph_unitSquare_filledHull_of_fourArcs hα₂ hβ₂ hrP_inj hrQ_inj
      (hdisj_αβ α₂ β₂ hα₂_sub hβ₂_sub) hrPQ_disj
      (inter_comm _ _ ▸ hrP_α α₂ hα₂_sub) (inter_comm _ _ ▸ hrQ_α α₂ hα₂_sub)
      (inter_comm _ _ ▸ hrP_β β₂ hβ₂_sub) (inter_comm _ _ ▸ hrQ_β β₂ hβ₂_sub)
  let A₁ : Set (Circle × I) := upperSemicircle ×ˢ univ
  let A₂ : Set (Circle × I) := lowerSemicircle ×ˢ univ
  have hA₁ : IsClosed A₁ := isClosed_upperSemicircle.prod isClosed_univ
  have hA₂ : IsClosed A₂ := isClosed_lowerSemicircle.prod isClosed_univ
  have hA_union : A₁ ∪ A₂ = univ := by
    ext ⟨z, t⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ (le_total 0 (z : ℂ).im).imp (fun h ↦ ⟨h, trivial⟩)
      (fun h ↦ ⟨h, trivial⟩)⟩
  let toSq₁ : ↥A₁ ≃ₜ (I × I) :=
    { toFun := fun p ↦ (upperSemicircleHomeo.symm ⟨p.val.1, p.property.1⟩, p.val.2)
      invFun := fun q ↦ ⟨(upperSemicircleHomeo q.1, q.2),
          (upperSemicircleHomeo q.1).property, trivial⟩
      left_inv := fun ⟨⟨z, t⟩, hz, _⟩ ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val (upperSemicircleHomeo.apply_symm_apply ⟨z, hz⟩)) rfl)
      right_inv := fun ⟨s, t⟩ ↦ Prod.ext (upperSemicircleHomeo.symm_apply_apply s) rfl
      continuous_toFun := (upperSemicircleHomeo.symm.continuous.comp
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _)).prodMk
        (continuous_snd.comp continuous_subtypeVal)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtypeVal.comp
          (upperSemicircleHomeo.continuous.comp continuous_fst)).prodMk continuous_snd }
  let toSq₂ : ↥A₂ ≃ₜ (I × I) :=
    { toFun := fun p ↦ (lowerSemicircleHomeo.symm ⟨p.val.1, p.property.1⟩, p.val.2)
      invFun := fun q ↦ ⟨(lowerSemicircleHomeo q.1, q.2),
          (lowerSemicircleHomeo q.1).property, trivial⟩
      left_inv := fun ⟨⟨z, t⟩, hz, _⟩ ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val (lowerSemicircleHomeo.apply_symm_apply ⟨z, hz⟩)) rfl)
      right_inv := fun ⟨s, t⟩ ↦ Prod.ext (lowerSemicircleHomeo.symm_apply_apply s) rfl
      continuous_toFun := (lowerSemicircleHomeo.symm.continuous.comp
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _)).prodMk
        (continuous_snd.comp continuous_subtypeVal)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtypeVal.comp
          (lowerSemicircleHomeo.continuous.comp continuous_fst)).prodMk continuous_snd }
  let g₁ : ↥A₁ ≃ₜ ↥D₁ := toSq₁.trans e₁
  let g₂ : ↥A₂ ≃ₜ ↥D₂ := toSq₂.trans e₂
  have hagree : ∀ p (h1 : p ∈ A₁) (h2 : p ∈ A₂), (g₁ ⟨p, h1⟩ : ℂ) = g₂ ⟨p, h2⟩ := by
    intro ⟨z, t⟩ h1 h2
    have h12 : z = 1 ∨ z = -1 := (mem_upper_and_lower_iff z).mp ⟨h1.1, h2.1⟩
    rcases h12 with rfl | rfl
    · have hu0 : upperSemicircleHomeo.symm ⟨1, h1.1⟩ = 0 :=
        upperSemicircleHomeo.injective (Subtype.ext (by
          rw [congrArg Subtype.val (upperSemicircleHomeo.apply_symm_apply ⟨1, h1.1⟩),
            upperSemicircleHomeo_zero]))
      have hl0 : lowerSemicircleHomeo.symm ⟨1, h2.1⟩ = 0 :=
        lowerSemicircleHomeo.injective (Subtype.ext (by
          rw [congrArg Subtype.val (lowerSemicircleHomeo.apply_symm_apply ⟨1, h2.1⟩),
            lowerSemicircleHomeo_zero]))
      change (e₁ (upperSemicircleHomeo.symm ⟨1, h1.1⟩, t) : ℂ) =
        e₂ (lowerSemicircleHomeo.symm ⟨1, h2.1⟩, t)
      rw [hu0, hl0, he₁L t, he₂L t]
    · have hu1 : upperSemicircleHomeo.symm ⟨-1, h1.1⟩ = 1 :=
        upperSemicircleHomeo.injective (Subtype.ext (by
          rw [congrArg Subtype.val (upperSemicircleHomeo.apply_symm_apply ⟨-1, h1.1⟩),
            upperSemicircleHomeo_one]))
      have hl1 : lowerSemicircleHomeo.symm ⟨-1, h2.1⟩ = 1 :=
        lowerSemicircleHomeo.injective (Subtype.ext (by
          rw [congrArg Subtype.val (lowerSemicircleHomeo.apply_symm_apply ⟨-1, h2.1⟩),
            lowerSemicircleHomeo_one]))
      change (e₁ (upperSemicircleHomeo.symm ⟨-1, h1.1⟩, t) : ℂ) =
        e₂ (lowerSemicircleHomeo.symm ⟨-1, h2.1⟩, t)
      rw [hu1, hl1, he₁R t, he₂R t]
  have hmem₁ : ∀ p (h1 : p ∈ A₁), (g₁ ⟨p, h1⟩ : ℂ) ∈ D₂ → p ∈ A₂ := by
    intro ⟨z, t⟩ h1 hzD₂
    have hmem : (g₁ ⟨(z, t), h1⟩ : ℂ) ∈ range rP ∪ range rQ :=
      hD_inter.subset ⟨(g₁ ⟨(z, t), h1⟩).property, hzD₂⟩
    set s := upperSemicircleHomeo.symm ⟨z, h1.1⟩
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
    · have heq : e₁ (s, t) = e₁ (0, u) := Subtype.ext (hu.symm.trans (he₁L u).symm)
      have hs0 : s = 0 := congrArg Prod.fst (e₁.injective heq)
      have hz1 : z = 1 := by
        have := congrArg (fun x ↦ (upperSemicircleHomeo x : Circle)) hs0
        simpa [s, upperSemicircleHomeo_zero] using this
      rw [hz1]; exact ⟨(mem_upper_and_lower_iff 1).mpr (Or.inl rfl) |>.2, trivial⟩
    · have heq : e₁ (s, t) = e₁ (1, u) := Subtype.ext (hu.symm.trans (he₁R u).symm)
      have hs1 : s = 1 := congrArg Prod.fst (e₁.injective heq)
      have hz1 : z = -1 := by
        have := congrArg (fun x ↦ (upperSemicircleHomeo x : Circle)) hs1
        simpa [s, upperSemicircleHomeo_one] using this
      rw [hz1]; exact ⟨(mem_upper_and_lower_iff (-1)).mpr (Or.inr rfl) |>.2, trivial⟩
  have hmem₂ : ∀ p (h2 : p ∈ A₂), (g₂ ⟨p, h2⟩ : ℂ) ∈ D₁ → p ∈ A₁ := by
    intro ⟨z, t⟩ h2 hzD₁
    have hmem : (g₂ ⟨(z, t), h2⟩ : ℂ) ∈ range rP ∪ range rQ :=
      hD_inter.subset ⟨hzD₁, (g₂ ⟨(z, t), h2⟩).property⟩
    set s := lowerSemicircleHomeo.symm ⟨z, h2.1⟩
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
    · have heq : e₂ (s, t) = e₂ (0, u) := Subtype.ext (hu.symm.trans (he₂L u).symm)
      have hs0 : s = 0 := congrArg Prod.fst (e₂.injective heq)
      have hz1 : z = 1 := by
        have := congrArg (fun x ↦ (lowerSemicircleHomeo x : Circle)) hs0
        simpa [s, lowerSemicircleHomeo_zero] using this
      rw [hz1]; exact ⟨(mem_upper_and_lower_iff 1).mpr (Or.inl rfl) |>.1, trivial⟩
    · have heq : e₂ (s, t) = e₂ (1, u) := Subtype.ext (hu.symm.trans (he₂R u).symm)
      have hs1 : s = 1 := congrArg Prod.fst (e₂.injective heq)
      have hz1 : z = -1 := by
        have := congrArg (fun x ↦ (lowerSemicircleHomeo x : Circle)) hs1
        simpa [s, lowerSemicircleHomeo_one] using this
      rw [hz1]; exact ⟨(mem_upper_and_lower_iff (-1)).mpr (Or.inr rfl) |>.1, trivial⟩
  let hGlued : ↥(A₁ ∪ A₂) ≃ₜ ↥(D₁ ∪ D₂) :=
    homeomorphUnionOfClosed hA₁ hA₂ hJK₁.isClosed.isClosed_filledHull
      hJK₂.isClosed.isClosed_filledHull g₁ g₂ hagree hmem₁ hmem₂
  let e : (Circle × I) ≃ₜ ↥(closedBall (0 : ℂ) 1 \ (filledHull J \ J)) :=
    (Homeomorph.Set.univ (Circle × I)).symm.trans <|
      (Homeomorph.setCongr hA_union.symm).trans <|
        hGlued.trans (Homeomorph.setCongr hD_union)
  have he_upper (s t : I) : (e (upperSemicircleHomeo s, t) : ℂ) = e₁ (s, t) := by
    have hm : ((upperSemicircleHomeo s : Circle), t) ∈ A₁ :=
        ⟨(upperSemicircleHomeo s).property, trivial⟩
    change (hGlued ⟨((upperSemicircleHomeo s : Circle), t), Or.inl hm⟩ : ℂ) = e₁ (s, t)
    rw [coe_homeomorphUnionOfClosed_left (h₁ := hm)]
    change (e₁ (upperSemicircleHomeo.symm (upperSemicircleHomeo s), t) : ℂ) = e₁ (s, t)
    rw [upperSemicircleHomeo.symm_apply_apply]
  have he_lower (s t : I) : (e (lowerSemicircleHomeo s, t) : ℂ) = e₂ (s, t) := by
    have hm : ((lowerSemicircleHomeo s : Circle), t) ∈ A₂ :=
        ⟨(lowerSemicircleHomeo s).property, trivial⟩
    change (hGlued ⟨((lowerSemicircleHomeo s : Circle), t), Or.inr hm⟩ : ℂ) = e₂ (s, t)
    rw [coe_homeomorphUnionOfClosed_right (h₂ := hm)]
    change (e₂ (lowerSemicircleHomeo.symm (lowerSemicircleHomeo s), t) : ℂ) = e₂ (s, t)
    rw [lowerSemicircleHomeo.symm_apply_apply]
  have he0 : ∀ z : Circle, (e (z, 0) : ℂ) ∈ J := by
    intro z
    rcases le_total 0 (z : ℂ).im with hz | hz
    · set s := upperSemicircleHomeo.symm ⟨z, hz⟩
      have hzs : (upperSemicircleHomeo s : Circle) = z :=
        congrArg Subtype.val (upperSemicircleHomeo.apply_symm_apply ⟨z, hz⟩)
      rw [← hzs, he_upper, he₁B]; exact hα₁_sub (mem_range_self s)
    · set s := lowerSemicircleHomeo.symm ⟨z, hz⟩
      have hzs : (lowerSemicircleHomeo s : Circle) = z :=
        congrArg Subtype.val (lowerSemicircleHomeo.apply_symm_apply ⟨z, hz⟩)
      rw [← hzs, he_lower, he₂B]; exact hα₂_sub (mem_range_self s)
  have he1 : ∀ z : Circle, (e (z, 1) : ℂ) ∈ sphere (0 : ℂ) 1 := by
    intro z
    rcases le_total 0 (z : ℂ).im with hz | hz
    · set s := upperSemicircleHomeo.symm ⟨z, hz⟩
      have hzs : (upperSemicircleHomeo s : Circle) = z :=
        congrArg Subtype.val (upperSemicircleHomeo.apply_symm_apply ⟨z, hz⟩)
      rw [← hzs, he_upper, he₁T]; exact hβ₁_sub (mem_range_self s)
    · set s := lowerSemicircleHomeo.symm ⟨z, hz⟩
      have hzs : (lowerSemicircleHomeo s : Circle) = z :=
        congrArg Subtype.val (lowerSemicircleHomeo.apply_symm_apply ⟨z, hz⟩)
      rw [← hzs, he_lower, he₂T]; exact hβ₂_sub (mem_range_self s)
  refine ⟨e, he0, he1, ?_, ?_⟩
  · refine Subset.antisymm (by rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩; cases ht; exact he0 z) ?_
    intro w hwJ
    rcases (hαU.symm ▸ hwJ : w ∈ range α₁ ∪ range α₂) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨(upperSemicircleHomeo s, 0), ⟨trivial, rfl⟩, by dsimp only; rw [he_upper, he₁B]⟩
    · exact ⟨(lowerSemicircleHomeo s, 0), ⟨trivial, rfl⟩, by dsimp only; rw [he_lower, he₂B]⟩
  · refine Subset.antisymm (by rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩; cases ht; exact he1 z) ?_
    intro w hwS
    rcases (hβU.symm ▸ hwS : w ∈ range β₁ ∪ range β₂) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨(upperSemicircleHomeo s, 1), ⟨trivial, rfl⟩, by dsimp only; rw [he_upper, he₁T]⟩
    · exact ⟨(lowerSemicircleHomeo s, 1), ⟨trivial, rfl⟩, by dsimp only; rw [he_lower, he₂T]⟩

/-- **The 2D Annulus Theorem.** Given two planar Jordan curves `J₁, J₂ ⊆ ℂ` with `J₁` contained
in the open Jordan interior `filledHull J₂ \ J₂` of `J₂`, the closed annular region
`filledHull J₂ \ (filledHull J₁ \ J₁)` is homeomorphic to `Circle × I`, sending `Circle × {0}`
onto `J₁` and `Circle × {1}` onto `J₂`. -/
theorem exists_homeomorph_annulus_of_jordanCurves {J₁ J₂ : Set ℂ}
    (hJ₁ : IsJordanCurve J₁) (hJ₂ : IsJordanCurve J₂) (hsub : J₁ ⊆ filledHull J₂ \ J₂) :
    ∃ e : (Circle × I) ≃ₜ ↥(filledHull J₂ \ (filledHull J₁ \ J₁)),
      ((fun p : Circle × I ↦ (e p : ℂ)) '' (univ ×ˢ {(0 : I)}) = J₁) ∧
      ((fun p : Circle × I ↦ (e p : ℂ)) '' (univ ×ˢ {(1 : I)}) = J₂) := by
  obtain ⟨E, hES, hEB, hED⟩ := hJ₂.exists_homeomorph_image_sphere
  let J₁' : Set ℂ := E.symm '' J₁
  have hJ₁' : IsJordanCurve J₁' := hJ₁.image_homeomorph E.symm
  have hJ₁'_ball : J₁' ⊆ ball (0 : ℂ) 1 := by
    rintro w ⟨z, hz, rfl⟩
    have hzB : z ∈ E '' ball (0 : ℂ) 1 := hEB.symm ▸ hsub hz
    rcases hzB with ⟨u, hu, rfl⟩
    simpa using hu
  obtain ⟨e₀, -, -, he₀0, he₀1⟩ := exists_homeomorph_annulus_inside_unitBall hJ₁' hJ₁'_ball
  have hE_J₁' : E '' J₁' = J₁ := by simp [J₁', image_image]
  have hins_img : E '' (filledHull J₁' \ J₁') = filledHull J₁ \ J₁ := by
    have hfront : frontier (E '' (filledHull J₁' \ J₁')) = J₁ := by
      rw [← E.image_frontier, hJ₁'.frontier_filledHull_sdiff, hE_J₁']
    have hopen : IsOpen (E '' (filledHull J₁' \ J₁')) :=
      E.isOpenMap _ hJ₁'.isClosed.isOpen_filledHull_sdiff
    have hbdd : Bornology.IsBounded (E '' (filledHull J₁' \ J₁')) :=
      (((Metric.isCompact_iff_isClosed_bounded.mpr
          ⟨hJ₁'.isClosed.isClosed_filledHull,
            isBounded_filledHull.mpr hJ₁'.isCompact.isBounded⟩).image
        E.continuous).isBounded.subset (image_mono sdiff_subset))
    have heq := (hfront.symm ▸ hJ₁).eq_filledHull_sdiff_of_isOpen_of_isBounded hopen hbdd
    rwa [hfront] at heq
  have hreg_img : E '' (closedBall (0 : ℂ) 1 \ (filledHull J₁' \ J₁')) =
      filledHull J₂ \ (filledHull J₁ \ J₁) := by
    rw [image_sdiff E.injective, hED, hins_img]
  let e : (Circle × I) ≃ₜ ↥(filledHull J₂ \ (filledHull J₁ \ J₁)) :=
    e₀.trans ((E.image _).trans (Homeomorph.setCongr hreg_img))
  refine ⟨e, ?_, ?_⟩
  · have hcomp : (fun p : Circle × I ↦ (e p : ℂ)) = E ∘ (fun p ↦ (e₀ p : ℂ)) := rfl
    rw [hcomp, image_comp, he₀0, hE_J₁']
  · have hcomp : (fun p : Circle × I ↦ (e p : ℂ)) = E ∘ (fun p ↦ (e₀ p : ℂ)) := rfl
    rw [hcomp, image_comp, he₀1, hES]

/-- **The 2D Annulus Theorem (model `CompactAnnulus` form).** Under the hypotheses of
`TauCeti.exists_homeomorph_annulus_of_jordanCurves`, the closed annular region between `J₁` and
`J₂` is homeomorphic to `TopologicalSpace.CompactAnnulus`, sending the two boundary components onto
`J₁` and `J₂`. -/
theorem exists_homeomorph_compactAnnulus_of_jordanCurves {J₁ J₂ : Set ℂ}
    (hJ₁ : IsJordanCurve J₁) (hJ₂ : IsJordanCurve J₂) (hsub : J₁ ⊆ filledHull J₂ \ J₂) :
    ∃ e : TopologicalSpace.CompactAnnulus ≃ₜ ↥(filledHull J₂ \ (filledHull J₁ \ J₁)),
      ((fun p : TopologicalSpace.CompactAnnulus ↦ (e p : ℂ)) '' (univ ×ˢ {(0 : I)}) = J₁) ∧
      ((fun p : TopologicalSpace.CompactAnnulus ↦ (e p : ℂ)) '' (univ ×ˢ {(1 : I)}) = J₂) := by
  obtain ⟨e₀, he₀0, he₀1⟩ := exists_homeomorph_annulus_of_jordanCurves hJ₁ hJ₂ hsub
  let cHomeo : TopologicalSpace.CompactAnnulus ≃ₜ (Circle × I) :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).prodCongr (Homeomorph.refl I)
  refine ⟨cHomeo.trans e₀, ?_, ?_⟩
  · have hcomp : (fun p : TopologicalSpace.CompactAnnulus ↦ ((cHomeo.trans e₀) p : ℂ)) =
        (fun q : Circle × I ↦ (e₀ q : ℂ)) ∘ cHomeo := rfl
    rw [hcomp, image_comp]
    have himg : (cHomeo : TopologicalSpace.CompactAnnulus → Circle × I) '' (univ ×ˢ {(0 : I)}) =
        univ ×ˢ {(0 : I)} := by
      ext ⟨z, t⟩
      simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and]
      refine ⟨by rintro ⟨⟨a, s⟩, rfl, h⟩; exact (Prod.mk.inj h).2.symm, fun ht ↦ ?_⟩
      refine ⟨((AddCircle.homeomorphCircle one_ne_zero).symm z, 0), rfl, ?_⟩
      exact Prod.ext ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z) ht.symm
    rw [himg, he₀0]
  · have hcomp : (fun p : TopologicalSpace.CompactAnnulus ↦ ((cHomeo.trans e₀) p : ℂ)) =
        (fun q : Circle × I ↦ (e₀ q : ℂ)) ∘ cHomeo := rfl
    rw [hcomp, image_comp]
    have himg : (cHomeo : TopologicalSpace.CompactAnnulus → Circle × I) '' (univ ×ˢ {(1 : I)}) =
        univ ×ˢ {(1 : I)} := by
      ext ⟨z, t⟩
      simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and]
      refine ⟨by rintro ⟨⟨a, s⟩, rfl, h⟩; exact (Prod.mk.inj h).2.symm, fun ht ↦ ?_⟩
      refine ⟨((AddCircle.homeomorphCircle one_ne_zero).symm z, 1), rfl, ?_⟩
      exact Prod.ext ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z) ht.symm
    rw [himg, he₀1]

end AnnulusTheorem

end TauCeti
