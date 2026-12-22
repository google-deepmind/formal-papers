module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCollapse

import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
import TauCeti.Analysis.Normed.Module.FilledHull
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Boundary-Arc Collapse and Star-Cone Geometry

Norm-preserving boundary-arc collapse (`arcCollapse`) together with explicit upper-semicircle and
diameter paths for outer-face quotient constructions, and the star-cone geometry (`starSeg`,
`starOuterCurve`) used in the Chen--Yu planar circumference proof.
-/

public section

namespace ChenYuPlanar

open Complex Filter Function Metric Real Set TauCeti
open scoped Topology unitInterval

private lemma exp_arg_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

private lemma arg_exp_of_mem_Ioc {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  simpa [Circle.coe_exp] using Circle.arg_exp h1 h2

/-! ### 4. Boundary-Arc Collapse (`arcCollapse`) and Semicircle/Diameter Paths -/

section ArcCollapse

private noncomputable def arcAnglePos (s θ : ℝ) : ℝ :=
  if θ ≤ π / 4 then s * θ
  else if θ ≤ π / 2 then s * (π / 4) + (2 - s) * (θ - π / 4)
  else θ

private noncomputable def arcAngleMap (s θ : ℝ) : ℝ :=
  if 0 ≤ θ then arcAnglePos s θ else -arcAnglePos s (-θ)

private lemma continuous_arcAnglePos : Continuous (fun p : ℝ × ℝ ↦ arcAnglePos p.1 p.2) := by
  unfold arcAnglePos
  refine Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd continuous_const fun p hp ↦ ?_)
    continuous_snd continuous_const fun p hp ↦ ?_
  · rw [hp]; ring
  · rw [hp]
    have hle : π / 4 ≤ π / 2 := by linarith [Real.pi_pos]
    simp only [hle, ↓reduceIte]
    ring

private lemma continuous_arcAngleMap : Continuous (fun p : ℝ × ℝ ↦ arcAngleMap p.1 p.2) := by
  unfold arcAngleMap
  refine Continuous.if_le continuous_arcAnglePos
    (continuous_arcAnglePos.comp (continuous_fst.prodMk continuous_snd.neg)).neg
    continuous_const continuous_snd fun p hp ↦ ?_
  have h0 : p.2 = 0 := hp.symm
  rw [h0, neg_zero]
  unfold arcAnglePos
  have hle : (0 : ℝ) ≤ π / 4 := by linarith [Real.pi_pos]
  simp only [hle, ↓reduceIte]
  ring

private lemma arcAnglePos_one (θ : ℝ) : arcAnglePos 1 θ = θ := by
  unfold arcAnglePos
  split_ifs <;> ring

private lemma arcAngleMap_one (θ : ℝ) : arcAngleMap 1 θ = θ := by
  unfold arcAngleMap
  rw [arcAnglePos_one, arcAnglePos_one]
  split_ifs <;> ring

private lemma arcAngleMap_pi_div_two (s : ℝ) : arcAngleMap s (π / 2) = π / 2 := by
  unfold arcAngleMap arcAnglePos
  have h1 : (0 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  have h2 : ¬ π / 2 ≤ π / 4 := by linarith [Real.pi_pos]
  simp only [h1, h2, le_refl, ↓reduceIte]
  ring

private lemma arcAngleMap_neg_pi_div_two (s : ℝ) : arcAngleMap s (-(π / 2)) = -(π / 2) := by
  unfold arcAngleMap arcAnglePos
  have h1 : ¬ (0 : ℝ) ≤ -(π / 2) := by linarith [Real.pi_pos]
  have h2 : ¬ π / 2 ≤ π / 4 := by linarith [Real.pi_pos]
  simp only [h1, neg_neg, h2, le_refl, ↓reduceIte]
  ring

private lemma arcAngleMap_zero_of_abs_le {θ : ℝ} (hθ : |θ| ≤ π / 4) :
    arcAngleMap 0 θ = 0 := by
  rcases abs_le.mp hθ with ⟨h1, h2⟩
  unfold arcAngleMap arcAnglePos
  by_cases h0 : 0 ≤ θ
  · simp only [h0, h2, ↓reduceIte]; ring
  · have hneg : -θ ≤ π / 4 := by linarith
    simp only [h0, hneg, ↓reduceIte]; ring

private lemma arcAnglePos_bounds {s θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < π / 2) :
    0 ≤ arcAnglePos s θ ∧ arcAnglePos s θ < π / 2 := by
  unfold arcAnglePos
  by_cases h1 : θ ≤ π / 4
  · simp only [h1, ↓reduceIte]
    exact ⟨mul_nonneg hs0 hθ0, by nlinarith [Real.pi_pos]⟩
  · push Not at h1
    simp only [not_le.mpr h1, hθ1.le, ↓reduceIte]
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma abs_arcAngleMap_lt_pi_div_two {s θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hθ : |θ| < π / 2) : |arcAngleMap s θ| < π / 2 := by
  rcases abs_lt.mp hθ with ⟨h1, h2⟩
  unfold arcAngleMap
  by_cases h0 : 0 ≤ θ
  · simp only [h0, ↓reduceIte]
    have hb := arcAnglePos_bounds hs0 hs1 h0 h2
    rw [abs_of_nonneg hb.1]; exact hb.2
  · push Not at h0
    simp only [not_le.mpr h0, ↓reduceIte, abs_neg]
    have hb := arcAnglePos_bounds hs0 hs1 (by linarith : 0 ≤ -θ) (by linarith : -θ < π / 2)
    rw [abs_of_nonneg hb.1]; exact hb.2

private lemma arcAnglePos_strictMono {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h2 : θ₂ < π / 2) :
    arcAnglePos s θ₁ < arcAnglePos s θ₂ := by
  unfold arcAnglePos
  by_cases ha : θ₁ ≤ π / 4
  · simp only [ha, ↓reduceIte]
    by_cases hb : θ₂ ≤ π / 4
    · simp only [hb, ↓reduceIte]; nlinarith
    · push Not at hb
      simp only [not_le.mpr hb, h2.le, ↓reduceIte]; nlinarith
  · push Not at ha
    have hb : ¬ θ₂ ≤ π / 4 := not_le.mpr (ha.trans h12)
    simp only [not_le.mpr ha, (h12.trans h2).le, hb, h2.le, ↓reduceIte]
    nlinarith

private lemma arcAngleMap_inj_of_pos {s θ₁ θ₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (h₁ : |θ₁| < π / 2) (h₂ : |θ₂| < π / 2)
    (hEq : arcAngleMap s θ₁ = arcAngleMap s θ₂) : θ₁ = θ₂ := by
  have hstrict : ∀ {x y : ℝ}, |x| < π / 2 → |y| < π / 2 → x < y →
      arcAngleMap s x < arcAngleMap s y := by
    intro x y hx hy hxy
    rcases abs_lt.mp hx with ⟨hx1, hx2⟩
    rcases abs_lt.mp hy with ⟨hy1, hy2⟩
    unfold arcAngleMap
    by_cases hx0 : 0 ≤ x
    · simp only [hx0, hx0.trans hxy.le, ↓reduceIte]
      exact arcAnglePos_strictMono hs0 hs1 hxy hy2
    · push Not at hx0
      simp only [not_le.mpr hx0, ↓reduceIte]
      by_cases hy0 : 0 ≤ y
      · simp only [hy0, ↓reduceIte]
        have hx_pos : 0 < arcAnglePos s (-x) := by
          have := arcAnglePos_strictMono hs0 hs1 (by linarith : (0 : ℝ) < -x)
            (by linarith : -x < π / 2)
          have h0 : arcAnglePos s 0 = 0 := by
            unfold arcAnglePos
            have hle : (0 : ℝ) ≤ π / 4 := by linarith [Real.pi_pos]
            simp only [hle, ↓reduceIte]; ring
          linarith
        have hy_nn : 0 ≤ arcAnglePos s y := (arcAnglePos_bounds hs0.le hs1 hy0 hy2).1
        linarith
      · push Not at hy0
        simp only [not_le.mpr hy0, ↓reduceIte]
        have := arcAnglePos_strictMono hs0 hs1 (by linarith : -y < -x)
          (by linarith : -x < π / 2)
        linarith
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · exact absurd hEq (ne_of_lt (hstrict h₁ h₂ hlt))
  · rfl
  · exact absurd hEq (ne_of_gt (hstrict h₂ h₁ hgt))

private lemma arcAngleMap_zero_of_gt_pi_div_four {θ : ℝ} (h1 : π / 4 < θ) (h2 : θ < π / 2) :
    arcAngleMap 0 θ = 2 * (θ - π / 4) := by
  unfold arcAngleMap arcAnglePos
  have h0 : 0 ≤ θ := by linarith [Real.pi_pos]
  simp only [h0, not_le.mpr h1, h2.le, ↓reduceIte]
  ring

private lemma arcAngleMap_zero_of_lt_neg_pi_div_four {θ : ℝ}
    (h1 : -(π / 2) < θ) (h2 : θ < -(π / 4)) :
    arcAngleMap 0 θ = 2 * (θ + π / 4) := by
  unfold arcAngleMap arcAnglePos
  have h0 : ¬ 0 ≤ θ := by linarith [Real.pi_pos]
  have h3 : ¬ -θ ≤ π / 4 := by linarith
  have h4 : -θ ≤ π / 2 := by linarith
  simp only [h0, h3, h4, ↓reduceIte]
  ring

private lemma arcAngleMap_zero_inj {θ₁ θ₂ : ℝ}
    (h₁ : π / 4 < |θ₁|) (h₁' : |θ₁| < π / 2)
    (h₂ : π / 4 < |θ₂|) (h₂' : |θ₂| < π / 2)
    (hEq : arcAngleMap 0 θ₁ = arcAngleMap 0 θ₂) : θ₁ = θ₂ := by
  rcases abs_lt.mp h₁' with ⟨h1a, h1b⟩
  rcases abs_lt.mp h₂' with ⟨h2a, h2b⟩
  have h1ne : θ₁ ≠ 0 := by intro h0; simp [h0] at h₁; linarith [Real.pi_pos]
  have h2ne : θ₂ ≠ 0 := by intro h0; simp [h0] at h₂; linarith [Real.pi_pos]
  rcases lt_or_gt_of_ne h1ne with h1neg | h1pos
  · have h1' : θ₁ < -(π / 4) := by rw [abs_of_neg h1neg] at h₁; linarith
    rw [arcAngleMap_zero_of_lt_neg_pi_div_four h1a h1'] at hEq
    rcases lt_or_gt_of_ne h2ne with h2neg | h2pos
    · have h2' : θ₂ < -(π / 4) := by rw [abs_of_neg h2neg] at h₂; linarith
      rw [arcAngleMap_zero_of_lt_neg_pi_div_four h2a h2'] at hEq
      linarith
    · have h2' : π / 4 < θ₂ := by rw [abs_of_pos h2pos] at h₂; linarith
      rw [arcAngleMap_zero_of_gt_pi_div_four h2' h2b] at hEq
      linarith
  · have h1' : π / 4 < θ₁ := by rw [abs_of_pos h1pos] at h₁; linarith
    rw [arcAngleMap_zero_of_gt_pi_div_four h1' h1b] at hEq
    rcases lt_or_gt_of_ne h2ne with h2neg | h2pos
    · have h2' : θ₂ < -(π / 4) := by rw [abs_of_neg h2neg] at h₂; linarith
      rw [arcAngleMap_zero_of_lt_neg_pi_div_four h2a h2'] at hEq
      linarith
    · have h2' : π / 4 < θ₂ := by rw [abs_of_pos h2pos] at h₂; linarith
      rw [arcAngleMap_zero_of_gt_pi_div_four h2' h2b] at hEq
      linarith

private lemma arcAngleMap_surj_pos {s φ : ℝ} (hs1 : s ≤ 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < π / 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < π / 2 ∧ arcAnglePos s θ = φ := by
  by_cases h0 : φ = 0
  · refine ⟨0, le_rfl, by linarith [Real.pi_pos], ?_⟩
    unfold arcAnglePos
    have hle : (0 : ℝ) ≤ π / 4 := by linarith [Real.pi_pos]
    simp only [hle, h0, ↓reduceIte]; ring
  have hφ_pos : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm h0)
  by_cases hle : φ ≤ s * (π / 4)
  · have hs_pos : 0 < s := by nlinarith [Real.pi_pos]
    let θ := φ / s
    have hθ_nn : 0 ≤ θ := div_nonneg hφ0 hs_pos.le
    have hθ_le : θ ≤ π / 4 := (div_le_iff₀ hs_pos).mpr (by linarith)
    refine ⟨θ, hθ_nn, by linarith [Real.pi_pos], ?_⟩
    unfold arcAnglePos
    simp only [hθ_le, ↓reduceIte]
    exact mul_div_cancel₀ φ hs_pos.ne'
  · push Not at hle
    have h2s : 0 < 2 - s := by linarith
    let θ := π / 4 + (φ - s * (π / 4)) / (2 - s)
    have hθ_gt : π / 4 < θ := by
      have : 0 < (φ - s * (π / 4)) / (2 - s) := div_pos (by linarith) h2s
      dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by
      have : (φ - s * (π / 4)) / (2 - s) < π / 4 := (div_lt_iff₀ h2s).mpr (by nlinarith)
      dsimp only [θ]; linarith
    refine ⟨θ, by linarith [Real.pi_pos], hθ_lt, ?_⟩
    unfold arcAnglePos
    simp only [not_le.mpr hθ_gt, hθ_lt.le, ↓reduceIte]
    have hsub : θ - π / 4 = (φ - s * (π / 4)) / (2 - s) := by dsimp only [θ]; ring
    rw [hsub, mul_div_cancel₀ _ h2s.ne']
    ring

private lemma arcAngleMap_surj_Ioo {s φ : ℝ} (hs1 : s ≤ 1) (hφ : |φ| < π / 2) :
    ∃ θ : ℝ, |θ| < π / 2 ∧ arcAngleMap s θ = φ := by
  rcases abs_lt.mp hφ with ⟨h1, h2⟩
  by_cases h0 : 0 ≤ φ
  · obtain ⟨θ, hθ0, hθ1, hEq⟩ := arcAngleMap_surj_pos hs1 h0 h2
    refine ⟨θ, abs_lt.mpr ⟨by linarith [Real.pi_pos], hθ1⟩, ?_⟩
    unfold arcAngleMap; simp only [hθ0, ↓reduceIte]; exact hEq
  · push Not at h0
    obtain ⟨θ, hθ0, hθ1, hEq⟩ :=
      arcAngleMap_surj_pos hs1 (by linarith : 0 ≤ -φ) (by linarith : -φ < π / 2)
    have hθ_pos : 0 < θ := by
      refine lt_of_le_of_ne hθ0 fun hEq0 ↦ ?_
      rw [← hEq0] at hEq
      unfold arcAnglePos at hEq
      have hle : (0 : ℝ) ≤ π / 4 := by linarith [Real.pi_pos]
      simp only [hle, ↓reduceIte, mul_zero] at hEq
      linarith
    refine ⟨-θ, abs_lt.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩, ?_⟩
    unfold arcAngleMap
    have hneg : ¬ 0 ≤ -θ := by linarith
    simp only [hneg, ↓reduceIte, neg_neg, hEq]

/-- Norm-preserving plane map collapsing `stdArc (π / 4)` to `1`, fixing `{z | z.re ≤ 0}`, and
acting injectively on `(stdArc (π / 4))ᶜ`. -/
noncomputable def arcCollapse (z : ℂ) : ℂ :=
  if 0 < z.re then
    (‖z‖ : ℂ) * Complex.exp
      ((arcAngleMap (min (2 * |‖z‖ - 1|) 1) (Complex.arg z) : ℂ) * Complex.I)
  else z

@[simp]
lemma norm_arcCollapse (z : ℂ) : ‖arcCollapse z‖ = ‖z‖ := by
  unfold arcCollapse
  by_cases h : 0 < z.re
  · simp only [h, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · simp only [h, ↓reduceIte]

lemma arcCollapse_of_re_le_zero {z : ℂ} (hz : z.re ≤ 0) : arcCollapse z = z := by
  unfold arcCollapse; simp only [not_lt.mpr hz, ↓reduceIte]

@[simp]
lemma arcCollapse_neg_one : arcCollapse (-1) = -1 :=
  arcCollapse_of_re_le_zero (by simp)

lemma arcCollapse_of_mem_stdArc {z : ℂ} (hz : z ∈ stdArc (π / 4)) : arcCollapse z = 1 := by
  obtain ⟨hnorm, harg⟩ := mem_stdArc_iff.mp hz
  have hre_pos : 0 < z.re := by
    have hne : z ≠ 0 := by intro h0; simp [h0] at hnorm
    have hcos := Complex.cos_arg hne
    rw [hnorm, div_one] at hcos
    rw [← hcos, ← Real.cos_abs (Complex.arg z)]
    have hlt : |Complex.arg z| < π / 2 := lt_of_le_of_lt harg (by linarith [Real.pi_pos])
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (Complex.arg z), Real.pi_pos], hlt⟩
  unfold arcCollapse
  simp only [hre_pos, ↓reduceIte, hnorm, sub_self, abs_zero, mul_zero, min_eq_left zero_le_one,
    arcAngleMap_zero_of_abs_le harg]
  simp

private lemma arcCollapse_re_pos_iff (z : ℂ) : 0 < (arcCollapse z).re ↔ 0 < z.re := by
  by_cases h : 0 < z.re
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    unfold arcCollapse
    simp only [h, ↓reduceIte]
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at h)
    have harg : |Complex.arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
    have hs0 : 0 ≤ min (2 * |‖z‖ - 1|) 1 := le_min (by positivity) zero_le_one
    have hs1 : min (2 * |‖z‖ - 1|) 1 ≤ 1 := min_le_right _ _
    have hφ := abs_arcAngleMap_lt_pi_div_two hs0 hs1 harg
    have hcos : 0 < Real.cos (arcAngleMap (min (2 * |‖z‖ - 1|) 1) (Complex.arg z)) :=
      Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
    have hre : ((‖z‖ : ℂ) * Complex.exp
        ((arcAngleMap (min (2 * |‖z‖ - 1|) 1) (Complex.arg z) : ℂ) * Complex.I)).re =
        ‖z‖ * Real.cos (arcAngleMap (min (2 * |‖z‖ - 1|) 1) (Complex.arg z)) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre]
    exact mul_pos hnz hcos
  · rw [arcCollapse_of_re_le_zero (not_lt.mp h)]

private lemma continuous_arcCollapse : Continuous arcCollapse := by
  let F₁ : Set ℂ := closedBall 0 (1 / 2)
  let F₂ : Set ℂ := {z : ℂ | z.re ≤ 0}
  let F₃ : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 1 / 2 ≤ ‖z‖}
  have hF₁_cl : IsClosed F₁ := isClosed_closedBall
  have hF₂_cl : IsClosed F₂ := isClosed_le Complex.continuous_re continuous_const
  have hF₃_cl : IsClosed F₃ :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const (continuous_norm : Continuous fun z : ℂ ↦ ‖z‖))
  have hF₁_eq : EqOn arcCollapse id F₁ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    by_cases hre : 0 < z.re
    · unfold arcCollapse
      simp only [hre, ↓reduceIte]
      have habs : 1 ≤ 2 * |‖z‖ - 1| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      rw [min_eq_right habs, arcAngleMap_one, Complex.norm_mul_exp_arg_mul_I]
      rfl
    · rw [arcCollapse_of_re_le_zero (not_lt.mp hre)]; rfl
  have hF₁_cont : ContinuousOn arcCollapse F₁ := continuousOn_id.congr hF₁_eq
  have hF₂_cont : ContinuousOn arcCollapse F₂ :=
    continuousOn_id.congr fun z hz ↦ arcCollapse_of_re_le_zero hz
  let g : ℂ → ℂ := fun z ↦
    (‖z‖ : ℂ) * Complex.exp
      ((arcAngleMap (min (2 * |‖z‖ - 1|) 1) (Complex.arg z) : ℂ) * Complex.I)
  have hF₃_slit : F₃ ⊆ Complex.slitPlane := fun z ⟨hre, hnorm⟩ ↦ by
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le hre with hre0 | hre_pos
    · right
      intro him0
      have hz0 : z = 0 := Complex.ext (by simpa using hre0.symm) (by simpa using him0)
      rw [hz0, norm_zero] at hnorm; linarith
    · exact Or.inl hre_pos
  have hg_cont : ContinuousOn g F₃ := by
    have hnorm : ContinuousOn (fun z : ℂ ↦ (‖z‖ : ℂ)) F₃ :=
      (Complex.continuous_ofReal.comp
        (continuous_norm : Continuous fun z : ℂ ↦ ‖z‖)).continuousOn
    have hs : ContinuousOn (fun z : ℂ ↦ min (2 * |‖z‖ - 1|) 1) F₃ := by
      have : Continuous (fun z : ℂ ↦ min (2 * |‖z‖ - 1|) 1) := by fun_prop
      exact this.continuousOn
    have harg : ContinuousOn Complex.arg F₃ := Complex.continuousOn_arg.mono hF₃_slit
    have hang : ContinuousOn
        (fun z : ℂ ↦ arcAngleMap (min (2 * |‖z‖ - 1|) 1) (Complex.arg z)) F₃ :=
      continuous_arcAngleMap.comp_continuousOn (hs.prodMk harg)
    exact hnorm.mul
      (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hang).mul continuousOn_const))
  have hF₃_eq : EqOn arcCollapse g F₃ := fun z ⟨hre, hnorm⟩ ↦ by
    rcases eq_or_lt_of_le hre with hre0 | hre_pos
    · rw [arcCollapse_of_re_le_zero hre0.symm.le]
      have hne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
      have him_ne : z.im ≠ 0 := fun him0 ↦
        hne (Complex.ext (by simpa using hre0.symm) (by simpa using him0))
      dsimp only [g]
      rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
      · have harg : Complex.arg z = -(π / 2) :=
          Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre0.symm, him_neg⟩
        rw [harg, arcAngleMap_neg_pi_div_two, ← harg, Complex.norm_mul_exp_arg_mul_I]
      · have harg : Complex.arg z = π / 2 :=
          Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0.symm, him_pos⟩
        rw [harg, arcAngleMap_pi_div_two, ← harg, Complex.norm_mul_exp_arg_mul_I]
    · unfold arcCollapse; simp only [hre_pos, ↓reduceIte]; rfl
  have hF₃_cont : ContinuousOn arcCollapse F₃ := hg_cont.congr hF₃_eq
  have hcov : F₁ ∪ (F₂ ∪ F₃) = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    by_cases h1 : ‖z‖ ≤ 1 / 2
    · exact Or.inl (mem_closedBall_zero_iff.mpr h1)
    · by_cases h2 : z.re ≤ 0
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  refine continuousOn_univ.mp ?_
  rw [← hcov]
  exact (continuousOn_union_iff_of_isClosed hF₁_cl (hF₂_cl.union hF₃_cl)).mpr
    ⟨hF₁_cont,
      (continuousOn_union_iff_of_isClosed hF₂_cl hF₃_cl).mpr ⟨hF₂_cont, hF₃_cont⟩⟩

theorem isQuotientCollapse_arcCollapse :
    IsQuotientCollapse arcCollapse (stdArc (π / 4)) 1 where
  continuous := continuous_arcCollapse
  surjective := fun w ↦ by
    by_cases hw : w.re ≤ 0
    · exact ⟨w, arcCollapse_of_re_le_zero hw⟩
    · push Not at hw
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw
      have hw_arg : |Complex.arg w| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
      let s : ℝ := min (2 * |‖w‖ - 1|) 1
      have hs1 : s ≤ 1 := min_le_right _ _
      obtain ⟨θ, hθ_lt, hθ_eq⟩ := arcAngleMap_surj_Ioo hs1 hw_arg
      let z : ℂ := (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = ‖w‖ := by
        simp [z, Complex.norm_exp_ofReal_mul_I]
      have hz_re : 0 < z.re := by
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ_lt)
        have : z.re = ‖w‖ * Real.cos θ := by
          simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
        rw [this]; exact mul_pos hwn hcos
      have hz_arg : Complex.arg z = θ := by
        have h1 : Complex.arg z = Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) := by
          simp only [z]
          exact Complex.arg_ofReal_mul hwn _
        rw [h1, arg_exp_of_mem_Ioc (by linarith [(abs_lt.mp hθ_lt).1, Real.pi_pos])
          (by linarith [(abs_lt.mp hθ_lt).2, Real.pi_pos])]
      refine ⟨z, ?_⟩
      unfold arcCollapse
      simp only [hz_re, ↓reduceIte, hz_norm, hz_arg]
      change (‖w‖ : ℂ) * Complex.exp ((arcAngleMap s θ : ℂ) * Complex.I) = w
      rw [hθ_eq, Complex.norm_mul_exp_arg_mul_I]
  isBounded_preimage_closedBall := fun r ↦ by
    refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r) |>.subset fun z hz ↦ ?_
    rw [mem_preimage, mem_closedBall_zero_iff, norm_arcCollapse] at hz
    exact mem_closedBall_zero_iff.mpr hz
  isClosed_base := isClosed_stdArc (by linarith [Real.pi_pos])
  maps_base := fun _ hz ↦ arcCollapse_of_mem_stdArc hz
  ne_of_notMem := fun z hz h1 ↦ by
    have hnorm : ‖z‖ = 1 := by
      have := norm_arcCollapse z; rw [h1, norm_one] at this; exact this.symm
    have hre : 0 < z.re := (arcCollapse_re_pos_iff z).mp (by rw [h1]; simp)
    have harg_lt : |Complex.arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have harg_gt : π / 4 < |Complex.arg z| := by
      by_contra hle; exact hz (mem_stdArc_iff.mpr ⟨hnorm, not_lt.mp hle⟩)
    unfold arcCollapse at h1
    simp only [hre, ↓reduceIte, hnorm, sub_self, abs_zero, mul_zero, min_eq_left zero_le_one,
      Complex.ofReal_one, one_mul] at h1
    have hφ_lt : |arcAngleMap 0 (Complex.arg z)| < π / 2 :=
      abs_arcAngleMap_lt_pi_div_two le_rfl zero_le_one harg_lt
    have hφ_zero : arcAngleMap 0 (Complex.arg z) = 0 := by
      have harg_eq := congrArg Complex.arg h1
      rw [arg_exp_of_mem_Ioc (by linarith [(abs_lt.mp hφ_lt).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hφ_lt).2, Real.pi_pos]), Complex.arg_one] at harg_eq
      exact harg_eq
    have hne0 : Complex.arg z ≠ 0 := by
      intro h0; rw [h0, abs_zero] at harg_gt; linarith [Real.pi_pos]
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hlt : Complex.arg z < -(π / 4) := by rw [abs_of_neg hneg] at harg_gt; linarith
      rw [arcAngleMap_zero_of_lt_neg_pi_div_four (abs_lt.mp harg_lt).1 hlt] at hφ_zero
      linarith
    · have hgt : π / 4 < Complex.arg z := by rw [abs_of_pos hpos] at harg_gt; linarith
      rw [arcAngleMap_zero_of_gt_pi_div_four hgt (abs_lt.mp harg_lt).2] at hφ_zero
      linarith
  injOn_compl := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hnorm : ‖z₁‖ = ‖z₂‖ := by
      have := congrArg norm hEq; simpa [norm_arcCollapse] using this
    by_cases hre1 : 0 < z₁.re
    · have hre2 : 0 < z₂.re :=
        (arcCollapse_re_pos_iff z₂).mp (hEq ▸ (arcCollapse_re_pos_iff z₁).mpr hre1)
      have hnz : 0 < ‖z₁‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre1
      have harg1 : |Complex.arg z₁| < π / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
      have harg2 : |Complex.arg z₂| < π / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
      let s := min (2 * |‖z₁‖ - 1|) 1
      have hs0 : 0 ≤ s := le_min (by positivity) zero_le_one
      have hs1 : s ≤ 1 := min_le_right _ _
      unfold arcCollapse at hEq
      simp only [hre1, hre2, ↓reduceIte, ← hnorm] at hEq
      have hexp : Complex.exp ((arcAngleMap s (Complex.arg z₁) : ℂ) * Complex.I) =
          Complex.exp ((arcAngleMap s (Complex.arg z₂) : ℂ) * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hnz.ne') hEq
      have hφ1 := abs_arcAngleMap_lt_pi_div_two hs0 hs1 harg1
      have hφ2 := abs_arcAngleMap_lt_pi_div_two hs0 hs1 harg2
      have hang_eq : arcAngleMap s (Complex.arg z₁) = arcAngleMap s (Complex.arg z₂) := by
        have := congrArg Complex.arg hexp
        rwa [arg_exp_of_mem_Ioc (by linarith [(abs_lt.mp hφ1).1, Real.pi_pos])
          (by linarith [(abs_lt.mp hφ1).2, Real.pi_pos]),
          arg_exp_of_mem_Ioc (by linarith [(abs_lt.mp hφ2).1, Real.pi_pos])
          (by linarith [(abs_lt.mp hφ2).2, Real.pi_pos])] at this
      have harg_eq : Complex.arg z₁ = Complex.arg z₂ := by
        by_cases hn1 : ‖z₁‖ = 1
        · have hs_zero : s = 0 := by simp [s, hn1]
          rw [hs_zero] at hang_eq
          have h1gt : π / 4 < |Complex.arg z₁| := by
            by_contra hle; exact hz₁ (mem_stdArc_iff.mpr ⟨hn1, not_lt.mp hle⟩)
          have h2gt : π / 4 < |Complex.arg z₂| := by
            by_contra hle; exact hz₂ (mem_stdArc_iff.mpr ⟨hnorm ▸ hn1, not_lt.mp hle⟩)
          exact arcAngleMap_zero_inj h1gt harg1 h2gt harg2 hang_eq
        · have hs_pos : 0 < s := lt_min (by positivity [sub_ne_zero.mpr hn1]) zero_lt_one
          exact arcAngleMap_inj_of_pos hs_pos hs1 harg1 harg2 hang_eq
      rw [← Complex.norm_mul_exp_arg_mul_I z₁, ← Complex.norm_mul_exp_arg_mul_I z₂,
        hnorm, harg_eq]
    · have hre2 : ¬ 0 < z₂.re := fun h2 ↦
        hre1 ((arcCollapse_re_pos_iff z₁).mp (hEq.symm ▸ (arcCollapse_re_pos_iff z₂).mpr h2))
      rw [arcCollapse_of_re_le_zero (not_lt.mp hre1),
        arcCollapse_of_re_le_zero (not_lt.mp hre2)] at hEq
      exact hEq

lemma arcCollapse_image_closedBall : arcCollapse '' closedBall (0 : ℂ) 1 = closedBall 0 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, norm_arcCollapse]
    exact mem_closedBall_zero_iff.mp hz
  · intro hw
    obtain ⟨z, rfl⟩ := isQuotientCollapse_arcCollapse.surjective w
    have hw' : ‖arcCollapse z‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    exact ⟨z, mem_closedBall_zero_iff.mpr (by simpa [norm_arcCollapse] using hw'), rfl⟩

lemma arcCollapse_image_sphere : arcCollapse '' sphere (0 : ℂ) 1 = sphere 0 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_arcCollapse]
    exact mem_sphere_zero_iff_norm.mp hz
  · intro hw
    obtain ⟨z, rfl⟩ := isQuotientCollapse_arcCollapse.surjective w
    have hw' : ‖arcCollapse z‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    exact ⟨z, mem_sphere_zero_iff_norm.mpr (by simpa [norm_arcCollapse] using hw'), rfl⟩

lemma arcCollapse_image_upperArc :
    arcCollapse '' {z ∈ sphere (0 : ℂ) 1 | π / 4 ≤ Complex.arg z} =
      {z ∈ sphere (0 : ℂ) 1 | 0 ≤ z.im} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz_sph, hz_arg⟩, rfl⟩
    have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
    refine ⟨mem_sphere_zero_iff_norm.mpr (by rw [norm_arcCollapse, hz_norm]), ?_⟩
    by_cases hre : 0 < z.re
    · unfold arcCollapse
      simp only [hre, ↓reduceIte, hz_norm, sub_self, abs_zero, mul_zero, min_eq_left zero_le_one,
        Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_im]
      have harg_lt : Complex.arg z < π / 2 :=
        (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2
      have hval : arcAngleMap 0 (Complex.arg z) = 2 * (Complex.arg z - π / 4) := by
        rcases eq_or_lt_of_le hz_arg with hEq | hgt
        · rw [← hEq, arcAngleMap_zero_of_abs_le
            (by rw [abs_of_pos (by linarith [Real.pi_pos])])]
          ring
        · exact arcAngleMap_zero_of_gt_pi_div_four hgt harg_lt
      rw [hval]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    · rw [arcCollapse_of_re_le_zero (not_lt.mp hre)]
      have hsin := Complex.sin_arg z
      rw [hz_norm, div_one] at hsin
      rw [← hsin]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (Complex.arg_le_pi z)
  · rintro ⟨hw_sph, hw_im⟩
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    by_cases hre : w.re ≤ 0
    · refine ⟨w, ⟨hw_sph, ?_⟩, arcCollapse_of_re_le_zero hre⟩
      have harg_nn : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr hw_im
      have habs : π / 2 ≤ |Complex.arg w| := by
        by_contra hlt
        push Not at hlt
        rcases Complex.abs_arg_lt_pi_div_two_iff.mp hlt with hpos | h0
        · linarith
        · simp [h0] at hw_norm
      rw [abs_of_nonneg harg_nn] at habs
      linarith [Real.pi_pos]
    · push Not at hre
      have hw_arg_nn : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr hw_im
      have hw_arg_lt : Complex.arg w < π / 2 :=
        (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2
      let θ : ℝ := π / 4 + Complex.arg w / 2
      have hθ_ge : π / 4 ≤ θ := by dsimp only [θ]; linarith
      have hθ_lt : θ < π / 2 := by dsimp only [θ]; linarith
      let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hz_arg : Complex.arg z = θ :=
        arg_exp_of_mem_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hz_re : 0 < z.re := by
        have hre_eq : z.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
        rw [hre_eq]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
      refine ⟨z, ⟨mem_sphere_zero_iff_norm.mpr hz_norm, by rwa [hz_arg]⟩, ?_⟩
      unfold arcCollapse
      simp only [hz_re, ↓reduceIte, hz_norm, sub_self, abs_zero, mul_zero,
        min_eq_left zero_le_one, Complex.ofReal_one, one_mul, hz_arg]
      have hval : arcAngleMap 0 θ = Complex.arg w := by
        rcases eq_or_lt_of_le hθ_ge with hEq | hgt
        · rw [← hEq, arcAngleMap_zero_of_abs_le
            (by rw [abs_of_pos (by linarith [Real.pi_pos])])]
          dsimp only [θ] at hEq
          linarith
        · rw [arcAngleMap_zero_of_gt_pi_div_four hgt hθ_lt]; dsimp only [θ]; ring
      rw [hval, exp_arg_of_norm_one hw_norm]

/-- Upper-left quarter-circle path from `-1` to `I`. -/
noncomputable def upperSemicircleLeft : _root_.Path (-1 : ℂ) Complex.I where
  toFun t := Complex.exp ((((1 - (t : ℝ) / 2) * π : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [Complex.exp_pi_mul_I]
  target' := by
    change Complex.exp ((((1 - (1 : ℝ) / 2) * π : ℝ) : ℂ) * Complex.I) = Complex.I
    have hEq : (((1 - (1 : ℝ) / 2) * π : ℝ) : ℂ) * Complex.I =
        (π / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [hEq, Complex.exp_pi_div_two_mul_I]

/-- Upper-right quarter-circle path from `I` to `1`. -/
noncomputable def upperSemicircleRight : _root_.Path Complex.I (1 : ℂ) where
  toFun t := Complex.exp (((((1 - (t : ℝ)) / 2) * π : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by
    change Complex.exp (((((1 - (0 : ℝ)) / 2) * π : ℝ) : ℂ) * Complex.I) = Complex.I
    have hEq : ((((1 - (0 : ℝ)) / 2) * π : ℝ) : ℂ) * Complex.I =
        (π / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [hEq, Complex.exp_pi_div_two_mul_I]
  target' := by simp

/-- Straight diameter path from `-1` to `1` through `ball 0 1`. -/
noncomputable def diameterPath : _root_.Path (-1 : ℂ) (1 : ℂ) where
  toFun t := ((2 * (t : ℝ) - 1 : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

lemma injective_upperSemicircleLeft : Injective upperSemicircleLeft := fun s t hst ↦ by
  have hs := arg_exp_of_mem_Ioc (θ := (1 - (s : ℝ) / 2) * π)
    (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
        (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
  have ht := arg_exp_of_mem_Ioc (θ := (1 - (t : ℝ) / 2) * π)
    (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
        (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
  have hEq : (1 - (s : ℝ) / 2) * π = (1 - (t : ℝ) / 2) * π := by
    rw [← hs, ← ht]; exact congrArg Complex.arg hst
  apply Subtype.ext
  nlinarith [Real.pi_pos]

lemma injective_upperSemicircleRight : Injective upperSemicircleRight := fun s t hst ↦ by
  have hs := arg_exp_of_mem_Ioc (θ := ((1 - (s : ℝ)) / 2) * π)
    (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
        (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
  have ht := arg_exp_of_mem_Ioc (θ := ((1 - (t : ℝ)) / 2) * π)
    (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
        (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
  have hEq : ((1 - (s : ℝ)) / 2) * π = ((1 - (t : ℝ)) / 2) * π := by
    rw [← hs, ← ht]; exact congrArg Complex.arg hst
  apply Subtype.ext
  nlinarith [Real.pi_pos]

lemma injective_diameterPath : Injective diameterPath := fun s t hst ↦ by
  have hEq : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 := Complex.ofReal_injective hst
  apply Subtype.ext; linarith

lemma range_upperSemicircleLeft_union_right :
    range upperSemicircleLeft ∪ range upperSemicircleRight =
      {z ∈ sphere (0 : ℂ) 1 | 0 ≤ z.im} := by
  ext z
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I _), ?_⟩
      change 0 ≤ (Complex.exp ((((1 - (t : ℝ) / 2) * π : ℝ) : ℂ) * Complex.I)).im
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
        (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
    · refine ⟨mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I _), ?_⟩
      change 0 ≤ (Complex.exp (((((1 - (t : ℝ)) / 2) * π : ℝ) : ℂ) * Complex.I)).im
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
        (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
  · rintro ⟨hz_sph, hz_im⟩
    have hnorm := mem_sphere_zero_iff_norm.mp hz_sph
    have harg_nn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hz_im
    have harg_le : Complex.arg z ≤ π := Complex.arg_le_pi z
    by_cases hmid : π / 2 ≤ Complex.arg z
    · left
      let t : I := ⟨2 * (1 - Complex.arg z / π),
        ⟨by nlinarith [Real.pi_pos, (div_le_one Real.pi_pos).mpr harg_le],
          by
            have : 1 / 2 ≤ Complex.arg z / π := by
              rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith
            linarith⟩⟩
      refine ⟨t, ?_⟩
      change Complex.exp ((((1 - (t : ℝ) / 2) * π : ℝ) : ℂ) * Complex.I) = z
      have hθ : (1 - (t : ℝ) / 2) * π = Complex.arg z := by
        change (1 - 2 * (1 - Complex.arg z / π) / 2) * π = Complex.arg z
        field_simp [Real.pi_ne_zero]
        ring
      rw [hθ, exp_arg_of_norm_one hnorm]
    · right
      push Not at hmid
      let t : I := ⟨1 - 2 * Complex.arg z / π,
        ⟨by
            have : 2 * Complex.arg z / π ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith)
            linarith,
          by
            have : 0 ≤ 2 * Complex.arg z / π := div_nonneg (by linarith) Real.pi_pos.le
            linarith⟩⟩
      refine ⟨t, ?_⟩
      change Complex.exp (((((1 - (t : ℝ)) / 2) * π : ℝ) : ℂ) * Complex.I) = z
      have hθ : ((1 - (t : ℝ)) / 2) * π = Complex.arg z := by
        change ((1 - (1 - 2 * Complex.arg z / π)) / 2) * π = Complex.arg z
        field_simp [Real.pi_ne_zero]
        ring
      rw [hθ, exp_arg_of_norm_one hnorm]

lemma range_upperSemicircleLeft_inter_right :
    range upperSemicircleLeft ∩ range upperSemicircleRight = {Complex.I} := by
  ext z
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have hs := arg_exp_of_mem_Ioc (θ := (1 - (s : ℝ) / 2) * π)
      (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
          (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
    have ht' := arg_exp_of_mem_Ioc (θ := ((1 - (t : ℝ)) / 2) * π)
      (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
          (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
    have hEq : (1 - (s : ℝ) / 2) * π = ((1 - (t : ℝ)) / 2) * π := by
      rw [← hs, ← ht']; exact congrArg Complex.arg ht.symm
    have hs1 : (s : ℝ) = 1 := by nlinarith [s.property.2, t.property.1, Real.pi_pos]
    have hseq : s = 1 := Subtype.ext hs1
    rw [hseq, upperSemicircleLeft.target]
    rfl
  · rintro rfl
    exact ⟨upperSemicircleLeft.target_mem_range, upperSemicircleRight.source_mem_range⟩

lemma diameterPath_image_Ioo_subset_ball :
    diameterPath '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
  rintro _ ⟨t, ht, rfl⟩
  have ht1 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht2 : (t : ℝ) < 1 := ht.2
  rw [mem_ball_zero_iff]
  change ‖((2 * (t : ℝ) - 1 : ℝ) : ℂ)‖ < 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith, by linarith⟩

end ArcCollapse

/-! ### 5. Star Cone Geometry (`starSeg` and `starOuterCurve`) -/

section StarCone

/-- Straight-line path from `2` to `z`. -/
@[expose] noncomputable def starSeg (z : ℂ) : _root_.Path (2 : ℂ) z where
  toFun t := ((1 - (t : ℝ)) : ℝ) • (2 : ℂ) + (t : ℝ) • z
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp]
lemma starSeg_apply (z : ℂ) (t : I) :
    starSeg z t = ((1 - (t : ℝ)) : ℝ) • (2 : ℂ) + (t : ℝ) • z := rfl

lemma injective_starSeg {z : ℂ} (hz : z ≠ 2) : Injective (starSeg z) := fun s t hst ↦ by
  have hEq : ((t : ℝ) - (s : ℝ)) • (z - 2) = 0 := by
    have hst' : ((1 - (s : ℝ)) : ℂ) * 2 + (s : ℝ) * z =
        ((1 - (t : ℝ)) : ℂ) * 2 + (t : ℝ) * z := by
      simpa [starSeg, Complex.real_smul] using hst
    have h1 : (2 : ℂ) + (s : ℝ) • (z - 2) = (2 : ℂ) + (t : ℝ) • (z - 2) := by
      simp only [Complex.real_smul]
      linear_combination hst'
    have h2 : (s : ℝ) • (z - 2) = (t : ℝ) • (z - 2) := add_left_cancel h1
    rw [sub_smul, sub_eq_zero]; exact h2.symm
  rcases smul_eq_zero.mp hEq with hts | hz2
  · exact Subtype.ext (by linarith)
  · exact (hz (sub_eq_zero.mp hz2)).elim

lemma re_gt_four_fifths_of_mem_stdArc_pi_div_six {z : ℂ} (hz : z ∈ stdArc (π / 6)) :
    (4 / 5 : ℝ) < z.re := by
  obtain ⟨hnorm, harg⟩ := mem_stdArc_iff.mp hz
  have hne : z ≠ 0 := by intro h0; simp [h0] at hnorm
  have hcos := Complex.cos_arg hne
  rw [hnorm, div_one] at hcos
  have hge : Real.cos (π / 6) ≤ z.re := by
    rw [← hcos, ← Real.cos_abs (Complex.arg z)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_six] at hge
  have hsqrt : (8 / 5 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma norm_gt_one_starSeg {z : ℂ} (hz : z ∈ stdArc (π / 6)) {t : I} (ht : t ≠ 1) :
    1 < ‖starSeg z t‖ := by
  have hnorm : ‖z‖ = 1 := (mem_stdArc_iff.mp hz).1
  have hsq_z : z.re ^ 2 + z.im ^ 2 = 1 :=
    Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hnorm)
  have hre : (4 / 5 : ℝ) < z.re := re_gt_four_fifths_of_mem_stdArc_pi_div_six hz
  have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h ↦ ht (Subtype.ext h))
  have ht_nn : 0 ≤ (t : ℝ) := t.property.1
  have hre_s : (starSeg z t).re = 2 * (1 - (t : ℝ)) + (t : ℝ) * z.re := by
    simp [starSeg]; ring
  have him_s : (starSeg z t).im = (t : ℝ) * z.im := by
    simp [starSeg]
  have hsq : 1 < ‖starSeg z t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre_s, him_s]
    have hid :
        (2 * (1 - (t : ℝ)) + (t : ℝ) * z.re) * (2 * (1 - (t : ℝ)) + (t : ℝ) * z.re) +
          (t : ℝ) * z.im * ((t : ℝ) * z.im) - 1 =
          (1 - (t : ℝ)) * (3 * (1 - (t : ℝ)) + 4 * (t : ℝ) * (z.re - 1 / 2)) := by
      linear_combination (t : ℝ) ^ 2 * hsq_z
    have hpos :
        0 < (1 - (t : ℝ)) * (3 * (1 - (t : ℝ)) + 4 * (t : ℝ) * (z.re - 1 / 2)) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  nlinarith [norm_nonneg (starSeg z t)]

lemma starSeg_inter_eq_two {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ stdArc (π / 6)) (h₂ : z₂ ∈ stdArc (π / 6))
    (hne : z₁ ≠ z₂) : range (starSeg z₁) ∩ range (starSeg z₂) = {2} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨(starSeg z₁).source_mem_range, (starSeg z₂).source_mem_range⟩)
  rintro w ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
  rw [mem_singleton_iff]
  by_cases h0 : (t₁ : ℝ) = 0
  · have : t₁ = 0 := Subtype.ext h0; rw [this, (starSeg z₁).source]
  by_cases h0' : (t₂ : ℝ) = 0
  · have : t₂ = 0 := Subtype.ext h0'; rw [← ht₂, this, (starSeg z₂).source]
  exfalso
  have ht1_pos : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.property.1 (Ne.symm h0)
  have ht2_pos : 0 < (t₂ : ℝ) := lt_of_le_of_ne t₂.property.1 (Ne.symm h0')
  let lam : ℝ := (t₂ : ℝ) / (t₁ : ℝ)
  have hlam_ne : lam ≠ 1 := by
    intro h1
    have ht_eq : (t₂ : ℝ) = (t₁ : ℝ) := by
      have := (div_eq_one_iff_eq ht1_pos.ne').mp h1; exact this
    have hre_eq := congrArg Complex.re ht₂
    have him_eq := congrArg Complex.im ht₂
    simp only [starSeg_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at hre_eq him_eq
    rw [ht_eq] at hre_eq him_eq
    have hre_z : z₁.re = z₂.re := by nlinarith
    have him_z : z₁.im = z₂.im := by nlinarith
    exact hne (Complex.ext hre_z him_z)
  have hre_eq := congrArg Complex.re ht₂
  have him_eq := congrArg Complex.im ht₂
  simp only [starSeg_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at hre_eq him_eq
  have hz1_re : z₁.re = 2 + lam * (z₂.re - 2) := by
    have : (t₁ : ℝ) * (z₁.re - 2) = (t₂ : ℝ) * (z₂.re - 2) := by linarith
    have : z₁.re - 2 = lam * (z₂.re - 2) := by
      dsimp only [lam]; rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ ht1_pos.ne']
    linarith
  have hz1_im : z₁.im = lam * z₂.im := by
    have : (t₁ : ℝ) * z₁.im = (t₂ : ℝ) * z₂.im := by linarith
    dsimp only [lam]; rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ ht1_pos.ne']
  have hsq1 : z₁.re ^ 2 + z₁.im ^ 2 = 1 :=
    Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr (mem_stdArc_iff.mp h₁).1)
  have hsq2 : z₂.re ^ 2 + z₂.im ^ 2 = 1 :=
    Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr (mem_stdArc_iff.mp h₂).1)
  have hquad : (lam - 1) * (lam * (5 - 4 * z₂.re) - 3) = 0 := by
    have hsub : z₁.re ^ 2 + z₁.im ^ 2 - 1 = 0 := by linarith
    rw [hz1_re, hz1_im] at hsub
    linear_combination hsub - lam ^ 2 * hsq2
  have hfac : lam * (5 - 4 * z₂.re) = 3 := by
    rcases mul_eq_zero.mp hquad with h | h
    · exact (hlam_ne (sub_eq_zero.mp h)).elim
    · linarith
  have hr1 : (4 / 5 : ℝ) < z₁.re := re_gt_four_fifths_of_mem_stdArc_pi_div_six h₁
  have hr2 : (4 / 5 : ℝ) < z₂.re := re_gt_four_fifths_of_mem_stdArc_pi_div_six h₂
  have h2le1 : z₂.re ≤ 1 := by nlinarith [sq_nonneg z₂.im]
  nlinarith

/-- Upper endpoint `exp (π / 6 * I)` of `stdArc (π / 6)`. -/
@[expose] noncomputable def starTopPt : ℂ := Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I)

/-- Lower endpoint `exp (-π / 6 * I)` of `stdArc (π / 6)`. -/
@[expose] noncomputable def starBotPt : ℂ := Complex.exp (((-(π / 6) : ℝ) : ℂ) * Complex.I)

/-- Outer boundary of the star cone over `stdArc (π / 6)`. -/
@[expose] noncomputable def starOuterCurve : Set ℂ :=
  (range (starSeg starTopPt) ∪ range (starSeg starBotPt)) ∪ stdComplArc (π / 6)

lemma starTopPt_def : starTopPt = Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I) := rfl

lemma starBotPt_def : starBotPt = Complex.exp (((-(π / 6) : ℝ) : ℂ) * Complex.I) := rfl

lemma starOuterCurve_def :
    starOuterCurve =
      (range (starSeg starTopPt) ∪ range (starSeg starBotPt)) ∪ stdComplArc (π / 6) := rfl

private lemma starTopPt_mem_stdArc : starTopPt ∈ stdArc (π / 6) := by
  rw [mem_stdArc_iff, starTopPt, Complex.norm_exp_ofReal_mul_I,
    arg_exp_of_mem_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    abs_of_pos (by linarith [Real.pi_pos])]
  exact ⟨rfl, le_rfl⟩

private lemma starBotPt_mem_stdArc : starBotPt ∈ stdArc (π / 6) := by
  rw [mem_stdArc_iff, starBotPt, Complex.norm_exp_ofReal_mul_I,
    arg_exp_of_mem_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
  exact ⟨rfl, le_rfl⟩

private lemma starTopPt_ne_starBotPt : starTopPt ≠ starBotPt := by
  intro h
  have harg := congrArg Complex.arg h
  rw [starTopPt, starBotPt,
    arg_exp_of_mem_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    arg_exp_of_mem_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at harg
  linarith [Real.pi_pos]

private noncomputable def starTopPath : _root_.Path starTopPt starBotPt :=
  (starSeg starTopPt).symm.trans (starSeg starBotPt)

private noncomputable def starMidPath : _root_.Path starTopPt starBotPt where
  toFun t := Complex.exp ((((1 - 2 * (t : ℝ)) * (π / 6) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [starTopPt]
  target' := by
    change Complex.exp ((((1 - 2 * (1 : ℝ)) * (π / 6) : ℝ) : ℂ) * Complex.I) = starBotPt
    have hEq : (((1 - 2 * (1 : ℝ)) * (π / 6) : ℝ) : ℂ) * Complex.I =
        (((-(π / 6) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hEq, starBotPt]

private noncomputable def starBotPath : _root_.Path starTopPt starBotPt where
  toFun t := Complex.exp ((((π / 6 + (t : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp [starTopPt]
  target' := by
    change Complex.exp ((((π / 6 + (1 : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I) = starBotPt
    have hEq : (((π / 6 + (1 : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I =
        (((-(π / 6) : ℝ) : ℂ) * Complex.I) + (2 * π * Complex.I) := by
      push_cast; ring
    rw [hEq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, starBotPt]

private lemma range_starMidPath : range starMidPath = stdArc (π / 6) := by
  ext z
  rw [mem_stdArc_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
    change |Complex.arg
        (Complex.exp ((((1 - 2 * (t : ℝ)) * (π / 6) : ℝ) : ℂ) * Complex.I))| ≤ π / 6
    rw [arg_exp_of_mem_Ioc (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
      (by nlinarith [t.property.1, t.property.2, Real.pi_pos]), abs_le]
    exact ⟨by nlinarith [t.property.1, t.property.2, Real.pi_pos], by nlinarith [t.property.1,
        t.property.2, Real.pi_pos]⟩
  · rintro ⟨hnorm, harg⟩
    rcases abs_le.mp harg with ⟨h1, h2⟩
    let t : I := ⟨(1 - Complex.arg z / (π / 6)) / 2,
      ⟨by
          have : Complex.arg z / (π / 6) ≤ 1 := (div_le_one (by linarith [Real.pi_pos])).mpr h2
          linarith,
        by
          have : -1 ≤ Complex.arg z / (π / 6) :=
            (le_div_iff₀ (by linarith [Real.pi_pos])).mpr (by linarith)
          linarith⟩⟩
    refine ⟨t, ?_⟩
    change Complex.exp ((((1 - 2 * (t : ℝ)) * (π / 6) : ℝ) : ℂ) * Complex.I) = z
    have hθ : (1 - 2 * (t : ℝ)) * (π / 6) = Complex.arg z := by
      change (1 - 2 * ((1 - Complex.arg z / (π / 6)) / 2)) * (π / 6) = Complex.arg z
      field_simp [Real.pi_ne_zero]
      ring
    rw [hθ, exp_arg_of_norm_one hnorm]

private lemma range_starBotPath : range starBotPath = stdComplArc (π / 6) := by
  ext z
  rw [mem_stdComplArc_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
    let θ : ℝ := π / 6 + (t : ℝ) * (5 * π / 3)
    change π / 6 ≤ |Complex.arg (Complex.exp ((θ : ℂ) * Complex.I))|
    by_cases hle : θ ≤ π
    · rw [arg_exp_of_mem_Ioc (by dsimp [θ]; nlinarith [t.property.1, Real.pi_pos]) hle,
        abs_of_pos (by dsimp [θ]; nlinarith [t.property.1, Real.pi_pos])]
      dsimp [θ]; nlinarith [t.property.1, Real.pi_pos]
    · push Not at hle
      have hEq : Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (((θ - 2 * π : ℝ) : ℂ) * Complex.I) := by
        have hargEq : ((θ : ℂ) * Complex.I) =
            (((θ - 2 * π : ℝ) : ℂ) * Complex.I) + 2 * π * Complex.I := by push_cast; ring
        rw [hargEq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hEq, arg_exp_of_mem_Ioc (by linarith)
          (by dsimp [θ]; nlinarith [t.property.2, Real.pi_pos]),
        abs_of_neg (by dsimp [θ]; nlinarith [t.property.2, Real.pi_pos])]
      dsimp [θ]; nlinarith [t.property.2, Real.pi_pos]
  · rintro ⟨hnorm, harg⟩
    rcases le_or_gt 0 (Complex.arg z) with hnn | hneg
    · have hge : π / 6 ≤ Complex.arg z := by rwa [abs_of_nonneg hnn] at harg
      have hle : Complex.arg z ≤ π := Complex.arg_le_pi z
      let t : I := ⟨(Complex.arg z - π / 6) / (5 * π / 3),
        ⟨div_nonneg (by linarith) (by linarith [Real.pi_pos]),
          (div_le_one (by linarith [Real.pi_pos])).mpr (by linarith [Real.pi_pos])⟩⟩
      refine ⟨t, ?_⟩
      change Complex.exp ((((π / 6 + (t : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I) = z
      have hθ : π / 6 + (t : ℝ) * (5 * π / 3) = Complex.arg z := by
        change π / 6 + (Complex.arg z - π / 6) / (5 * π / 3) * (5 * π / 3) = Complex.arg z
        rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos])]; ring
      rw [hθ, exp_arg_of_norm_one hnorm]
    · have hle : Complex.arg z ≤ -(π / 6) := by rw [abs_of_neg hneg] at harg; linarith
      have hgt : -π < Complex.arg z := Complex.neg_pi_lt_arg z
      let t : I := ⟨(Complex.arg z + 2 * π - π / 6) / (5 * π / 3),
        ⟨div_nonneg (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
          (div_le_one (by linarith [Real.pi_pos])).mpr (by linarith [Real.pi_pos])⟩⟩
      refine ⟨t, ?_⟩
      change Complex.exp ((((π / 6 + (t : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I) = z
      have hθ : π / 6 + (t : ℝ) * (5 * π / 3) = Complex.arg z + 2 * π := by
        change π / 6 + (Complex.arg z + 2 * π - π / 6) / (5 * π / 3) * (5 * π / 3) =
          Complex.arg z + 2 * π
        rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos])]; ring
      rw [hθ]
      have hEq : (((Complex.arg z + 2 * π : ℝ) : ℂ) * Complex.I) =
          ((Complex.arg z : ℂ) * Complex.I) + 2 * π * Complex.I := by push_cast; ring
      rw [hEq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, exp_arg_of_norm_one hnorm]

private lemma starTriad : IsThetaTriad starTopPath starMidPath starBotPath := by
  have hinj_top : Injective starTopPath := by
    have htop_ne2 : starTopPt ≠ 2 := fun hEq ↦ by
      have h := congrArg norm hEq
      rw [starTopPt, Complex.norm_exp_ofReal_mul_I] at h
      norm_num at h
    have hbot_ne2 : starBotPt ≠ 2 := fun hEq ↦ by
      have h := congrArg norm hEq
      rw [starBotPt, Complex.norm_exp_ofReal_mul_I] at h
      norm_num at h
    have h1 : Injective (starSeg starTopPt).symm :=
      (injective_starSeg htop_ne2).comp unitInterval.symm_bijective.injective
    have h2 : Injective (starSeg starBotPt) := injective_starSeg hbot_ne2
    have hinter : range (starSeg starTopPt).symm ∩ range (starSeg starBotPt) = {2} := by
      rw [Path.symm_range]
      exact starSeg_inter_eq_two starTopPt_mem_stdArc starBotPt_mem_stdArc starTopPt_ne_starBotPt
    intro s t hst
    simp only [starTopPath, Path.trans_apply] at hst
    split_ifs at hst with hs ht ht
    · have h2st := congrArg Subtype.val (h1 hst)
      exact Subtype.ext (by dsimp at h2st; linarith)
    · let s' : I := ⟨2 * (s : ℝ), ⟨by linarith [s.property.1], by linarith⟩⟩
      have hmem : (starSeg starTopPt).symm s' ∈ ({2} : Set ℂ) :=
        hinter ▸ ⟨mem_range_self _, hst ▸ mem_range_self _⟩
      have h1s := congrArg Subtype.val (h1 (mem_singleton_iff.mp hmem |>.trans
        (starSeg starTopPt).symm.target.symm))
      have h2t := congrArg Subtype.val (h2 ((mem_singleton_iff.mp hmem).symm.trans hst |>.symm.trans
        (starSeg starBotPt).source.symm))
      exact Subtype.ext (by dsimp [s'] at h1s h2t; linarith)
    · let t' : I := ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
      have hmem : (starSeg starTopPt).symm t' ∈ ({2} : Set ℂ) :=
        hinter ▸ ⟨mem_range_self _, hst.symm ▸ mem_range_self _⟩
      have h1t := congrArg Subtype.val (h1 (mem_singleton_iff.mp hmem |>.trans
        (starSeg starTopPt).symm.target.symm))
      have h2s := congrArg Subtype.val (h2 ((mem_singleton_iff.mp hmem).symm.trans hst.symm
        |>.symm.trans (starSeg starBotPt).source.symm))
      exact Subtype.ext (by dsimp [t'] at h1t h2s; linarith)
    · have h2st := congrArg Subtype.val (h2 hst)
      exact Subtype.ext (by dsimp at h2st; linarith)
  have hinj_mid : Injective starMidPath := fun s t hst ↦ by
    have hs := arg_exp_of_mem_Ioc (θ := (1 - 2 * (s : ℝ)) * (π / 6))
      (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
          (by nlinarith [s.property.1, s.property.2, Real.pi_pos])
    have ht := arg_exp_of_mem_Ioc (θ := (1 - 2 * (t : ℝ)) * (π / 6))
      (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
          (by nlinarith [t.property.1, t.property.2, Real.pi_pos])
    have hEq : (1 - 2 * (s : ℝ)) * (π / 6) = (1 - 2 * (t : ℝ)) * (π / 6) := by
      rw [← hs, ← ht]; exact congrArg Complex.arg hst
    exact Subtype.ext (by nlinarith [Real.pi_pos])
  have hinj_bot : Injective starBotPath := fun s t hst ↦ by
    have hsub : Complex.exp ((((t : ℝ) - (s : ℝ)) * (5 * π / 3) : ℝ) * Complex.I) = 1 := by
      have hst' : Complex.exp ((((π / 6 + (s : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((((π / 6 + (t : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I) := hst
      have h1 : Complex.exp ((((π / 6 + (t : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((((π / 6 + (s : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I))⁻¹ =
          1 := by
        rw [hst', mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      rw [← Complex.exp_neg, ← Complex.exp_add] at h1
      convert h1 using 2
      push_cast; ring
    have hlt : |((t : ℝ) - (s : ℝ)) * (5 * π / 3)| < 2 * π := by
      rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 5 * π / 3)]
      have : |(t : ℝ) - (s : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [s.property.2, t.property.1], by linarith [s.property.1,
            t.property.2]⟩
      nlinarith [Real.pi_pos]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
    have hk_real : ((t : ℝ) - (s : ℝ)) * (5 * π / 3) = (k : ℝ) * (2 * π) := by
      have him := congrArg Complex.im hk
      simp [Complex.mul_im, Complex.mul_re] at him
      linarith
    have hk0 : k = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2pi : 0 < 2 * π := by linarith [Real.pi_pos]
      have : 2 * π ≤ |((t : ℝ) - (s : ℝ)) * (5 * π / 3)| := by
        rw [hk_real, abs_mul, abs_of_pos h2pi]
        nlinarith
      linarith
    rw [hk0, Int.cast_zero, zero_mul] at hk_real
    exact Subtype.ext (by nlinarith [Real.pi_pos])
  have htop_sph : range starTopPath ∩ sphere (0 : ℂ) 1 = {starTopPt, starBotPt} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨starTopPath.source_mem_range,
          mem_sphere_zero_iff_norm.mpr (mem_stdArc_iff.mp starTopPt_mem_stdArc).1⟩
      · exact ⟨starTopPath.target_mem_range,
          mem_sphere_zero_iff_norm.mpr (mem_stdArc_iff.mp starBotPt_mem_stdArc).1⟩)
    rintro z ⟨hz_top, hz_sph⟩
    have hnorm := mem_sphere_zero_iff_norm.mp hz_sph
    rw [starTopPath, Path.trans_range, Path.symm_range] at hz_top
    rcases hz_top with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · by_cases ht : t = 1
      · exact Or.inl (by rw [ht, (starSeg starTopPt).target])
      · linarith [norm_gt_one_starSeg starTopPt_mem_stdArc ht]
    · by_cases ht : t = 1
      · exact Or.inr (by rw [ht, (starSeg starBotPt).target]; rfl)
      · linarith [norm_gt_one_starSeg starBotPt_mem_stdArc ht]
  have hmid_bot : range starMidPath ∩ range starBotPath = {starTopPt, starBotPt} := by
    rw [range_starMidPath, range_starBotPath]
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨starTopPt_mem_stdArc, mem_stdComplArc_iff.mpr
          ⟨(mem_stdArc_iff.mp starTopPt_mem_stdArc).1,
            by rw [starTopPt, arg_exp_of_mem_Ioc (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos]), abs_of_pos (by linarith [Real.pi_pos])]⟩⟩
      · exact ⟨starBotPt_mem_stdArc, mem_stdComplArc_iff.mpr
          ⟨(mem_stdArc_iff.mp starBotPt_mem_stdArc).1,
            by rw [starBotPt, arg_exp_of_mem_Ioc (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos]), abs_neg, abs_of_pos (by linarith [Real.pi_pos])]⟩⟩)
    rintro z ⟨h1, h2⟩
    have hnorm := (mem_stdArc_iff.mp h1).1
    have habs : |Complex.arg z| = π / 6 :=
      le_antisymm (mem_stdArc_iff.mp h1).2 (mem_stdComplArc_iff.mp h2).2
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · left; rw [← exp_arg_of_norm_one hnorm, hpos]; rfl
    · right; rw [← exp_arg_of_norm_one hnorm, hneg]; rfl
  rw [isThetaTriad_iff]
  refine ⟨hinj_top, hinj_mid, hinj_bot, ?_, hmid_bot, ?_⟩
  · refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨starTopPath.source_mem_range, starMidPath.source_mem_range⟩
      · exact ⟨starTopPath.target_mem_range, starMidPath.target_mem_range⟩)
    rintro z ⟨hz1, hz2⟩
    have hz_sph : z ∈ sphere (0 : ℂ) 1 := by
      rw [range_starMidPath] at hz2; exact mem_sphere_zero_iff_norm.mpr (mem_stdArc_iff.mp hz2).1
    exact htop_sph ▸ ⟨hz1, hz_sph⟩
  · refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨starTopPath.source_mem_range, starBotPath.source_mem_range⟩
      · exact ⟨starTopPath.target_mem_range, starBotPath.target_mem_range⟩)
    rintro z ⟨hz1, hz2⟩
    have hz_sph : z ∈ sphere (0 : ℂ) 1 := by
      rw [range_starBotPath] at hz2
      exact mem_sphere_zero_iff_norm.mpr (mem_stdComplArc_iff.mp hz2).1
    exact htop_sph ▸ ⟨hz1, hz_sph⟩

private lemma starMid_crosscut :
    starMidPath '' Ioo (0 : I) 1 ⊆
      filledHull (range starTopPath ∪ range starBotPath) \
        (range starTopPath ∪ range starBotPath) := by
  have htriad := starTriad
  rcases htriad.crosscut_trichotomy with hmid | hbot | htop
  · exact hmid
  · exfalso
    -- Every point of `range starTopPath ∪ range starMidPath` has `re > 0`, whereas `-1` lies on
    -- `starBotPath '' Ioo 0 1` and connects to infinity along the nonpositive real ray.
    have hre_pos : ∀ z ∈ range starTopPath ∪ range starMidPath, 0 < z.re := by
      rintro z (hz | hz)
      · rw [starTopPath, Path.trans_range, Path.symm_range] at hz
        rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have hre := re_gt_four_fifths_of_mem_stdArc_pi_div_six starTopPt_mem_stdArc
          have : (starSeg starTopPt t).re = 2 * (1 - (t : ℝ)) + (t : ℝ) * starTopPt.re := by
            simp [starSeg]; ring
          rw [this]; nlinarith [t.property.1, t.property.2]
        · have hre := re_gt_four_fifths_of_mem_stdArc_pi_div_six starBotPt_mem_stdArc
          have : (starSeg starBotPt t).re = 2 * (1 - (t : ℝ)) + (t : ℝ) * starBotPt.re := by
            simp [starSeg]; ring
          rw [this]; nlinarith [t.property.1, t.property.2]
      · rw [range_starMidPath] at hz
        linarith [re_gt_four_fifths_of_mem_stdArc_pi_div_six hz]
    let ray : Set ℂ := (fun r : ℝ ↦ (r : ℂ)) '' Iic (-1)
    have hray_disj : Disjoint ray (range starTopPath ∪ range starMidPath) := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨r, hr, rfl⟩ hz
      have hpos := hre_pos _ hz
      simp only [Complex.ofReal_re] at hpos
      linarith [mem_Iic.mp hr]
    have hray_conn : IsPreconnected ray :=
      (convex_Iic (-1 : ℝ)).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
    have hray_unbd : ¬ Bornology.IsBounded ray := by
      intro hbd
      obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
      have hmem := hR ⟨-(max R 0 + 2), mem_Iic.mpr (by linarith [le_max_right R 0]), rfl⟩
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith [le_max_right R 0])] at hmem
      linarith [le_max_left R 0]
    have hJC : IsJordanCurve (range starTopPath ∪ range starMidPath) :=
      htriad.isJordanCurve_union_left
    have hray_out : ray ⊆ jordanOutside (range starTopPath ∪ range starMidPath) := by
      rcases hJC.subset_jordanInside_or_jordanOutside hray_conn hray_disj with hin | hout
      · exact (hray_unbd (hJC.isBounded_jordanInside.subset hin)).elim
      · exact hout
    have hneg1_mem : (-1 : ℂ) ∈ starBotPath '' Ioo (0 : I) 1 := by
      let t0 : I := ⟨1 / 2, by norm_num⟩
      refine ⟨t0, ⟨Subtype.mk_lt_mk.mpr (by norm_num),
        Subtype.mk_lt_mk.mpr (by norm_num)⟩, ?_⟩
      change Complex.exp ((((π / 6 + (1 / 2 : ℝ) * (5 * π / 3)) : ℝ) : ℂ) * Complex.I) = -1
      have hθ : (π / 6 + (1 / 2 : ℝ) * (5 * π / 3) : ℝ) = π := by ring
      rw [hθ, Complex.exp_pi_mul_I]
    have hneg1_in : (-1 : ℂ) ∈ filledHull (range starTopPath ∪ range starMidPath) :=
      (hbot hneg1_mem).1
    have hneg1_out : (-1 : ℂ) ∈ jordanOutside (range starTopPath ∪ range starMidPath) :=
      hray_out ⟨-1, le_rfl, by simp⟩
    exact mem_jordanOutside_iff.mp hneg1_out hneg1_in
  · exfalso
    have hsph : range starMidPath ∪ range starBotPath = sphere (0 : ℂ) 1 := by
      rw [range_starMidPath, range_starBotPath]
      ext z
      simp only [mem_union, mem_stdArc_iff, mem_stdComplArc_iff, mem_sphere_zero_iff_norm]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_total |Complex.arg z| (π / 6) with hle | hge
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hge⟩
    have h2_mem : (2 : ℂ) ∈ starTopPath '' Ioo (0 : I) 1 := by
      let t0 : I := ⟨1 / 2, by norm_num⟩
      refine ⟨t0, ⟨Subtype.mk_lt_mk.mpr (by norm_num),
        Subtype.mk_lt_mk.mpr (by norm_num)⟩, ?_⟩
      simp [starTopPath, Path.trans_apply, t0]
    have h2_in := (htop h2_mem).1
    rw [hsph, filledHull_sphere 0 zero_le_one, mem_closedBall_zero_iff] at h2_in
    norm_num at h2_in

private lemma starOuterCurve_eq_union :
    starOuterCurve = range starTopPath ∪ range starBotPath := by
  rw [starOuterCurve, starTopPath, Path.trans_range, Path.symm_range, range_starBotPath]

theorem isJordanCurve_starOuterCurve : IsJordanCurve starOuterCurve := by
  rw [starOuterCurve_eq_union]
  exact starTriad.isJordanCurve_union_right

theorem closedBall_subset_filledHull_starOuterCurve :
    closedBall (0 : ℂ) 1 ⊆ filledHull starOuterCurve := by
  rw [starOuterCurve_eq_union]
  have hfh := starTriad.filledHull_thetaSet_eq_of_crosscut_left_right starMid_crosscut
  rw [← hfh, ← filledHull_sphere 0 zero_le_one]
  refine filledHull_mono fun z hz ↦ ?_
  have hnorm := mem_sphere_zero_iff_norm.mp hz
  rcases le_total |Complex.arg z| (π / 6) with hle | hge
  · exact range_mid_subset_thetaSet _ _ _
      (range_starMidPath.symm ▸ mem_stdArc_iff.mpr ⟨hnorm, hle⟩)
  · exact range_right_subset_thetaSet _ _ _
      (range_starBotPath.symm ▸ mem_stdComplArc_iff.mpr ⟨hnorm, hge⟩)

theorem starSeg_range_subset_filledHull_starOuterCurve {z : ℂ} (hz : z ∈ stdArc (π / 6)) :
    range (starSeg z) ⊆ filledHull starOuterCurve := by
  by_cases htop : z = starTopPt
  · subst htop
    exact (subset_union_left.trans subset_union_left).trans subset_filledHull
  by_cases hbot : z = starBotPt
  · subst hbot
    exact (subset_union_right.trans subset_union_left).trans subset_filledHull
  have hJC : IsJordanCurve starOuterCurve := isJordanCurve_starOuterCurve
  have hz_ioo : z ∈ starMidPath '' Ioo (0 : I) 1 := by
    have hmem : z ∈ range starMidPath := range_starMidPath.symm ▸ hz
    obtain ⟨t, rfl⟩ := hmem
    refine ⟨t, ?_, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
    · exact (htop starMidPath.source).elim
    · exact (hbot starMidPath.target).elim
    · exact ht
  have hz_in : z ∈ jordanInside starOuterCurve := by
    rw [starOuterCurve_eq_union, jordanInside_def]
    exact starMid_crosscut hz_ioo
  have hdisj : Disjoint (starSeg z '' Ioo (0 : I) 1) starOuterCurve := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨t, ht, rfl⟩ hmem
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : t ≠ 1 := ne_of_lt ht.2
    have hne2 : starSeg z t ≠ 2 := fun hEq ↦
      ht0 (injective_starSeg (by
        intro h2; have := (mem_stdArc_iff.mp hz).1; rw [h2] at this; norm_num at this)
        (hEq.trans (starSeg z).source.symm))
    rcases hmem with (hseg | hseg) | hcompl
    · have := starSeg_inter_eq_two hz starTopPt_mem_stdArc htop
      have h2 : starSeg z t ∈ ({2} : Set ℂ) := this ▸ ⟨mem_range_self t, hseg⟩
      exact hne2 (mem_singleton_iff.mp h2)
    · have := starSeg_inter_eq_two hz starBotPt_mem_stdArc hbot
      have h2 : starSeg z t ∈ ({2} : Set ℂ) := this ▸ ⟨mem_range_self t, hseg⟩
      exact hne2 (mem_singleton_iff.mp h2)
    · linarith [norm_gt_one_starSeg hz ht1, (mem_stdComplArc_iff.mp hcompl).1]
  have hconn : IsPreconnected (starSeg z '' Ioo (0 : I) 1) :=
    (isConnected_Ioo (by norm_num : (0 : I) < 1)).isPreconnected.image _
      (starSeg z).continuous.continuousOn
  have hioo_in : starSeg z '' Ioo (0 : I) 1 ⊆ jordanInside starOuterCurve := by
    rcases hJC.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
    · exact hin
    · exfalso
      have hcl : z ∈ closure (starSeg z '' Ioo (0 : I) 1) := by
        have h1_cl : (1 : I) ∈ closure (Ioo (0 : I) 1) := by
          refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2),
            ⟨by have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one this).mpr (by linarith)
                linarith,
             by have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
                linarith⟩⟩, fun n ↦ ⟨Subtype.mk_lt_mk.mpr (by
              have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one this).mpr (by linarith)
              linarith), Subtype.mk_lt_mk.mpr (by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
              linarith)⟩, ?_⟩
          rw [tendsto_subtype_rng]
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          simpa using tendsto_const_nhds.sub h0
        have hcl1 := image_closure_subset_closure_image (starSeg z).continuous ⟨1, h1_cl, rfl⟩
        rwa [(starSeg z).target] at hcl1
      have hcl_out : z ∈ starOuterCurve ∪ jordanOutside starOuterCurve := by
        rw [← hJC.closure_jordanOutside_eq_union]
        exact closure_mono hout hcl
      rcases hcl_out with hC | hO
      · exact (mem_jordanInside_iff.mp hz_in).2 hC
      · exact mem_jordanOutside_iff.mp hO (mem_jordanInside_iff.mp hz_in).1
  rintro _ ⟨t, rfl⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
  · rw [(starSeg z).source]
    exact subset_filledHull (Or.inl (Or.inl (starSeg starTopPt).source_mem_range))
  · rw [(starSeg z).target]
    exact (mem_jordanInside_iff.mp hz_in).1
  · exact (mem_jordanInside_iff.mp (hioo_in ⟨t, ht, rfl⟩)).1

end StarCone

end ChenYuPlanar
