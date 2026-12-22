module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexJordan
public import PaperLib.Probability.SpinGlassConformalKPZ.VoronoiCrossing

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Topology.Circle.AddCircle

/-!
# Topological Crossing Intersection on Hexagonal Jordan Domains

This module constructs `diskToUnitSquare` and `addCircleFourArcHomeo`, proves the four-arc
Jordan crossing intersection theorem `jordan_crossing_inter` via the Schoenflies theorem and
`continuous_square_crossing_inter`, and deduces `primal_crossings_intersect` on any hexagonal
Jordan domain.
-/

@[expose] public section

namespace ProbabilityTheory

open Set Metric Topology Filter Complex
open scoped Real

/-! ### Section 3: Crossing intersection inside a Jordan domain -/

section JordanCrossing

/-- Continuous injective map from `closedBall (0 : ℂ) 1` into `[0, 1] × [0, 1]` sending the four
quarter-circles (`Re ≥ |Im|`, `Im ≥ |Re|`, `Re ≤ -|Im|`, `Im ≤ -|Re|`) into the four sides
(Right, Top, Left, Bottom) of `[0, 1]²`. -/
noncomputable def diskToUnitSquare (z : ℂ) : ℝ × ℝ :=
  if z = 0 then (1 / 2, 1 / 2)
  else
    let m := max |z.re| |z.im|
    (1 / 2 + (‖z‖ / m) * (z.re / 2), 1 / 2 + (‖z‖ / m) * (z.im / 2))

@[simp] theorem diskToUnitSquare_zero : diskToUnitSquare 0 = (1 / 2, 1 / 2) := by
  simp [diskToUnitSquare]

private lemma max_abs_re_im_pos {z : ℂ} (hz : z ≠ 0) : 0 < max |z.re| |z.im| := by
  by_contra h; push Not at h
  have h1 : |z.re| ≤ 0 := (le_max_left _ _).trans h
  have h2 : |z.im| ≤ 0 := (le_max_right _ _).trans h
  exact hz (Complex.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2))

private lemma norm_le_sqrt2_mul_max (z : ℂ) : ‖z‖ ≤ Real.sqrt 2 * max |z.re| |z.im| := by
  set m := max |z.re| |z.im|
  have hm : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hre : |z.re| ≤ m := le_max_left _ _
  have him : |z.im| ≤ m := le_max_right _ _
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * m) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
    have h1 : z.re * z.re ≤ m ^ 2 := by
      rw [← sq, ← sq_abs]; exact sq_le_sq.mpr (by rw [abs_of_nonneg hm, abs_abs]; exact hre)
    have h2 : z.im * z.im ≤ m ^ 2 := by
      rw [← sq, ← sq_abs]; exact sq_le_sq.mpr (by rw [abs_of_nonneg hm, abs_abs]; exact him)
    linarith
  nlinarith [norm_nonneg z, mul_nonneg (Real.sqrt_nonneg 2) hm]

theorem continuous_diskToUnitSquare : Continuous diskToUnitSquare := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by linarith, fun w hw ↦ ?_⟩
    rw [dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simp [hw0, hε]
    · have hmpos := max_abs_re_im_pos hw0
      have h1 : |(‖w‖ / max |w.re| |w.im|) * (w.re / 2)| ≤ ‖w‖ / 2 := by
        rw [abs_mul, abs_of_pos (div_pos (norm_pos_iff.mpr hw0) hmpos), abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |w.re| ≤ max |w.re| |w.im| := le_max_left _ _
        calc (‖w‖ / max |w.re| |w.im|) * (|w.re| / 2)
            ≤ (‖w‖ / max |w.re| |w.im|) * (max |w.re| |w.im| / 2) := by gcongr
          _ = ‖w‖ / 2 := by field_simp [hmpos.ne']
      have h2 : |(‖w‖ / max |w.re| |w.im|) * (w.im / 2)| ≤ ‖w‖ / 2 := by
        rw [abs_mul, abs_of_pos (div_pos (norm_pos_iff.mpr hw0) hmpos), abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |w.im| ≤ max |w.re| |w.im| := le_max_right _ _
        calc (‖w‖ / max |w.re| |w.im|) * (|w.im| / 2)
            ≤ (‖w‖ / max |w.re| |w.im|) * (max |w.re| |w.im| / 2) := by gcongr
          _ = ‖w‖ / 2 := by field_simp [hmpos.ne']
      rw [Prod.dist_eq]
      simp only [diskToUnitSquare, hw0, ↓reduceIte, Real.dist_eq, add_sub_cancel_left]
      exact max_lt (by linarith) (by linarith)
  · have hm_cont : Continuous (fun w : ℂ ↦ max |w.re| |w.im|) :=
      (continuous_abs.comp Complex.continuous_re).max (continuous_abs.comp Complex.continuous_im)
    have hformula : ContinuousAt (fun w : ℂ ↦
        (1 / 2 + (‖w‖ / max |w.re| |w.im|) * (w.re / 2),
         1 / 2 + (‖w‖ / max |w.re| |w.im|) * (w.im / 2))) z :=
      (continuousAt_const.add ((continuous_norm.continuousAt.div hm_cont.continuousAt
        (max_abs_re_im_pos hz).ne').mul (Complex.continuous_re.continuousAt.div_const 2))).prodMk
      (continuousAt_const.add ((continuous_norm.continuousAt.div hm_cont.continuousAt
        (max_abs_re_im_pos hz).ne').mul (Complex.continuous_im.continuousAt.div_const 2)))
    refine hformula.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    simp [diskToUnitSquare, show w ≠ 0 from hw]

theorem diskToUnitSquare_mem_Icc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (diskToUnitSquare z).1 ∈ Icc (0 : ℝ) 1 ∧ (diskToUnitSquare z).2 ∈ Icc (0 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff] at hz
  by_cases hz0 : z = 0
  · simp [diskToUnitSquare, hz0]; norm_num
  · have hmpos := max_abs_re_im_pos hz0
    have hre : |z.re| ≤ max |z.re| |z.im| := le_max_left _ _
    have him : |z.im| ≤ max |z.re| |z.im| := le_max_right _ _
    have h1 : |(‖z‖ / max |z.re| |z.im|) * (z.re / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (div_pos (norm_pos_iff.mpr hz0) hmpos), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc (‖z‖ / max |z.re| |z.im|) * (|z.re| / 2)
          ≤ (‖z‖ / max |z.re| |z.im|) * (max |z.re| |z.im| / 2) := by gcongr
        _ = ‖z‖ / 2 := by field_simp [hmpos.ne']
        _ ≤ 1 / 2 := by linarith
    have h2 : |(‖z‖ / max |z.re| |z.im|) * (z.im / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (div_pos (norm_pos_iff.mpr hz0) hmpos), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc (‖z‖ / max |z.re| |z.im|) * (|z.im| / 2)
          ≤ (‖z‖ / max |z.re| |z.im|) * (max |z.re| |z.im| / 2) := by gcongr
        _ = ‖z‖ / 2 := by field_simp [hmpos.ne']
        _ ≤ 1 / 2 := by linarith
    simp only [diskToUnitSquare, hz0, ↓reduceIte, mem_Icc]
    exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
           ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩⟩

theorem diskToUnitSquare_injective : Function.Injective diskToUnitSquare := by
  intro z w h
  by_cases hz : z = 0 <;> by_cases hw : w = 0
  · rw [hz, hw]
  · exfalso
    simp only [diskToUnitSquare, hz, hw, ↓reduceIte, Prod.mk.injEq] at h
    have h1 : (‖w‖ / max |w.re| |w.im|) * (w.re / 2) = 0 := by linarith [h.1]
    have h2 : (‖w‖ / max |w.re| |w.im|) * (w.im / 2) = 0 := by linarith [h.2]
    have hpos : ‖w‖ / max |w.re| |w.im| ≠ 0 :=
      (div_pos (norm_pos_iff.mpr hw) (max_abs_re_im_pos hw)).ne'
    have hwre : w.re / 2 = 0 := (mul_eq_zero.mp h1).resolve_left hpos
    have hwim : w.im / 2 = 0 := (mul_eq_zero.mp h2).resolve_left hpos
    exact hw (Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith))
  · exfalso
    simp only [diskToUnitSquare, hz, hw, ↓reduceIte, Prod.mk.injEq] at h
    have h1 : (‖z‖ / max |z.re| |z.im|) * (z.re / 2) = 0 := by linarith [h.1]
    have h2 : (‖z‖ / max |z.re| |z.im|) * (z.im / 2) = 0 := by linarith [h.2]
    have hpos : ‖z‖ / max |z.re| |z.im| ≠ 0 :=
      (div_pos (norm_pos_iff.mpr hz) (max_abs_re_im_pos hz)).ne'
    have hzre : z.re / 2 = 0 := (mul_eq_zero.mp h1).resolve_left hpos
    have hzim : z.im / 2 = 0 := (mul_eq_zero.mp h2).resolve_left hpos
    exact hz (Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith))
  · simp only [diskToUnitSquare, hz, hw, ↓reduceIte, Prod.mk.injEq] at h
    set rz := ‖z‖ / max |z.re| |z.im|
    set rw_ := ‖w‖ / max |w.re| |w.im|
    have hrz : 0 < rz := div_pos (norm_pos_iff.mpr hz) (max_abs_re_im_pos hz)
    have hrw : 0 < rw_ := div_pos (norm_pos_iff.mpr hw) (max_abs_re_im_pos hw)
    have hre : rz * z.re = rw_ * w.re := by linarith [h.1]
    have him : rz * z.im = rw_ * w.im := by linarith [h.2]
    have hmax : max |rz * z.re| |rz * z.im| = max |rw_ * w.re| |rw_ * w.im| := by rw [hre, him]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hrz, abs_of_pos hrw,
      ← mul_max_of_nonneg _ _ hrz.le, ← mul_max_of_nonneg _ _ hrw.le] at hmax
    have hnorm_eq : ‖z‖ = ‖w‖ := by
      have hz1 : rz * max |z.re| |z.im| = ‖z‖ :=
        div_mul_cancel₀ _ (max_abs_re_im_pos hz).ne'
      have hw1 : rw_ * max |w.re| |w.im| = ‖w‖ :=
        div_mul_cancel₀ _ (max_abs_re_im_pos hw).ne'
      linarith
    have hsq : (rz * ‖z‖) ^ 2 = (rw_ * ‖w‖) ^ 2 := by
      rw [mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply]
      linear_combination (rz * z.re + rw_ * w.re) * hre + (rz * z.im + rw_ * w.im) * him
    have hr_eq : rz = rw_ := by
      have h1 : rz * ‖z‖ = rw_ * ‖w‖ := by
        nlinarith [mul_nonneg hrz.le (norm_nonneg z), mul_nonneg hrw.le (norm_nonneg w)]
      rw [hnorm_eq] at h1
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hw) h1
    rw [hr_eq] at hre him
    exact Complex.ext (mul_left_cancel₀ hrw.ne' hre) (mul_left_cancel₀ hrw.ne' him)

theorem addCircle_coe_inj_of_mem_Ico {p a x y : ℝ} [Fact (0 < p)]
    (hx : x ∈ Ico a (a + p)) (hy : y ∈ Ico a (a + p))
    (h : (x : AddCircle p) = (y : AddCircle p)) : x = y := by
  have h1 := congrArg (AddCircle.equivIco p a) h
  rw [AddCircle.equivIco_coe_eq hx, AddCircle.equivIco_coe_eq hy] at h1
  exact congrArg Subtype.val h1

/-- Piecewise-linear homeomorphism `AddCircle p ≃ₜ sphere (0 : ℂ) 1` sending four cyclic intervals
`[t₁, t₂], [t₂, t₃], [t₃, t₄], [t₄, t₁ + p]` onto the four quarter-circles Right, Top, Left,
Bottom. -/
noncomputable def addCircleFourArcHomeo {p t₁ t₂ t₃ t₄ : ℝ}
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h41 : t₄ < t₁ + p) :
    AddCircle p ≃ₜ sphere (0 : ℂ) 1 := by
  have hp : 0 < p := by linarith
  have : Fact (0 < p) := ⟨hp⟩
  let ψ : ℝ → ℝ := fun t ↦
    if t ≤ t₂ then -(1 : ℝ) / 2 + (t - t₁) / (t₂ - t₁)
    else if t ≤ t₃ then (1 : ℝ) / 2 + (t - t₂) / (t₃ - t₂)
    else if t ≤ t₄ then (3 : ℝ) / 2 + (t - t₃) / (t₄ - t₃)
    else (5 : ℝ) / 2 + (t - t₄) / (t₁ + p - t₄)
  have hψ_cont : ContinuousOn ψ (Icc t₁ (t₁ + p)) := by
    have h1 : ContinuousOn ψ (Icc t₁ t₂) := by
      have hc : ContinuousOn (fun t : ℝ ↦ -(1 : ℝ) / 2 + (t - t₁) / (t₂ - t₁)) (Icc t₁ t₂) := by
        fun_prop
      exact hc.congr fun t ht ↦ by simp [ψ, ht.2]
    have h2 : ContinuousOn ψ (Icc t₂ t₃) := by
      have hc : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / 2 + (t - t₂) / (t₃ - t₂)) (Icc t₂ t₃) := by
        fun_prop
      refine hc.congr fun t ht ↦ ?_
      by_cases h : t ≤ t₂
      · have heq : t = t₂ := le_antisymm h ht.1
        subst heq; simp only [ψ, le_refl, ↓reduceIte, div_self (sub_pos.mpr h12).ne', sub_self,
          zero_div, add_zero]; norm_num
      · simp [ψ, h, ht.2]
    have h3 : ContinuousOn ψ (Icc t₃ t₄) := by
      have hc : ContinuousOn (fun t : ℝ ↦ (3 : ℝ) / 2 + (t - t₃) / (t₄ - t₃)) (Icc t₃ t₄) := by
        fun_prop
      refine hc.congr fun t ht ↦ ?_
      have hnot2 : ¬(t ≤ t₂) := by linarith [ht.1]
      by_cases h : t ≤ t₃
      · have heq : t = t₃ := le_antisymm h ht.1
        subst heq; simp only [ψ, hnot2, le_refl, ↓reduceIte, div_self (sub_pos.mpr h23).ne',
          sub_self, zero_div, add_zero]; norm_num
      · simp [ψ, hnot2, h, ht.2]
    have h4 : ContinuousOn ψ (Icc t₄ (t₁ + p)) := by
      have hc : ContinuousOn
          (fun t : ℝ ↦ (5 : ℝ) / 2 + (t - t₄) / (t₁ + p - t₄)) (Icc t₄ (t₁ + p)) := by
        fun_prop
      refine hc.congr fun t ht ↦ ?_
      have hnot2 : ¬(t ≤ t₂) := by linarith [ht.1]
      have hnot3 : ¬(t ≤ t₃) := by linarith [ht.1]
      by_cases h : t ≤ t₄
      · have heq : t = t₄ := le_antisymm h ht.1
        subst heq; simp only [ψ, hnot2, hnot3, le_refl, ↓reduceIte, div_self (sub_pos.mpr h34).ne',
          sub_self, zero_div, add_zero]; norm_num
      · simp [ψ, hnot2, hnot3, h]
    have hU : Icc t₁ (t₁ + p) = ((Icc t₁ t₂ ∪ Icc t₂ t₃) ∪ Icc t₃ t₄) ∪ Icc t₄ (t₁ + p) := by
      ext t; simp only [mem_Icc, mem_union]; constructor
      · intro h
        by_cases h1 : t ≤ t₂
        · exact Or.inl (Or.inl (Or.inl ⟨h.1, h1⟩))
        · by_cases h2 : t ≤ t₃
          · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩))
          · by_cases h3 : t ≤ t₄
            · exact Or.inl (Or.inr ⟨le_of_not_ge h2, h3⟩)
            · exact Or.inr ⟨le_of_not_ge h3, h.2⟩
      · rintro (((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩) <;> constructor <;> linarith
    rw [hU]
    exact (((h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed h4
      ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc)
  have hψ_strict : StrictMonoOn ψ (Icc t₁ (t₁ + p)) := by
    intro a ha b hb hab
    have hrange : ∀ t ∈ Icc t₁ (t₁ + p),
        (t ≤ t₂ → ψ t ∈ Icc (-(1 : ℝ) / 2) (1 / 2)) ∧
        (t₂ < t → t ≤ t₃ → ψ t ∈ Ioc (1 / 2) (3 / 2)) ∧
        (t₃ < t → t ≤ t₄ → ψ t ∈ Ioc (3 / 2) (5 / 2)) ∧
        (t₄ < t → ψ t ∈ Ioc (5 / 2) (7 / 2)) := by
      intro t ht
      refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
      · simp only [ψ, h, ↓reduceIte, mem_Icc]
        have hd1 : 0 ≤ (t - t₁) / (t₂ - t₁) := div_nonneg (by linarith [ht.1]) (by linarith)
        have hd2 : (t - t₁) / (t₂ - t₁) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        constructor <;> linarith
      · simp only [ψ, not_le.mpr h1, h2, ↓reduceIte, mem_Ioc]
        have hd1 : 0 < (t - t₂) / (t₃ - t₂) := div_pos (by linarith) (by linarith)
        have hd2 : (t - t₂) / (t₃ - t₂) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        constructor <;> linarith
      · simp only [ψ, not_le.mpr (h23.trans h1), not_le.mpr h1, h2, ↓reduceIte, mem_Ioc]
        have hd1 : 0 < (t - t₃) / (t₄ - t₃) := div_pos (by linarith) (by linarith)
        have hd2 : (t - t₃) / (t₄ - t₃) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        constructor <;> linarith
      · simp only [ψ, not_le.mpr (h23.trans (h34.trans h1)),
          not_le.mpr (h34.trans h1), not_le.mpr h1, ↓reduceIte, mem_Ioc]
        have hd1 : 0 < (t - t₄) / (t₁ + p - t₄) := div_pos (by linarith) (by linarith)
        have hd2 : (t - t₄) / (t₁ + p - t₄) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith [ht.2])
        constructor <;> linarith
    by_cases ha2 : a ≤ t₂ <;> by_cases hb2 : b ≤ t₂
    · simp only [ψ, ha2, hb2, ↓reduceIte]; gcongr
    · have har := (hrange a ha).1 ha2
      by_cases hb3 : b ≤ t₃
      · have hbr := (hrange b hb).2.1 (not_le.mp hb2) hb3; linarith [har.2, hbr.1]
      · by_cases hb4 : b ≤ t₄
        · have hbr := (hrange b hb).2.2.1 (not_le.mp hb3) hb4; linarith [har.2, hbr.1]
        · have hbr := (hrange b hb).2.2.2 (not_le.mp hb4); linarith [har.2, hbr.1]
    · linarith
    · by_cases ha3 : a ≤ t₃ <;> by_cases hb3 : b ≤ t₃
      · simp only [ψ, ha2, hb2, ha3, hb3, ↓reduceIte]; gcongr
      · have har := (hrange a ha).2.1 (not_le.mp ha2) ha3
        by_cases hb4 : b ≤ t₄
        · have hbr := (hrange b hb).2.2.1 (not_le.mp hb3) hb4; linarith [har.2, hbr.1]
        · have hbr := (hrange b hb).2.2.2 (not_le.mp hb4); linarith [har.2, hbr.1]
      · linarith
      · by_cases ha4 : a ≤ t₄ <;> by_cases hb4 : b ≤ t₄
        · simp only [ψ, ha2, hb2, ha3, hb3, ha4, hb4, ↓reduceIte]; gcongr
        · have har := (hrange a ha).2.2.1 (not_le.mp ha3) ha4
          have hbr := (hrange b hb).2.2.2 (not_le.mp hb4); linarith [har.2, hbr.1]
        · linarith
        · simp only [ψ, ha2, hb2, ha3, hb3, ha4, hb4, ↓reduceIte]; gcongr
  have hψ_t1 : ψ t₁ = -(1 : ℝ) / 2 := by simp [ψ, h12.le]
  have hψ_end : ψ (t₁ + p) = 7 / 2 := by
    simp only [ψ, show ¬(t₁ + p ≤ t₂) by linarith, show ¬(t₁ + p ≤ t₃) by linarith,
      show ¬(t₁ + p ≤ t₄) by linarith, ↓reduceIte, div_self (sub_pos.mpr h41).ne']
    norm_num
  let f : ℝ → AddCircle (4 : ℝ) := fun t ↦ (ψ t : AddCircle (4 : ℝ))
  have hf_end : f t₁ = f (t₁ + p) := by
    simp only [f, hψ_t1, hψ_end]
    have : (7 / 2 : ℝ) = -(1 : ℝ) / 2 + 4 := by norm_num
    rw [this, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hf_cont : ContinuousOn f (Icc t₁ (t₁ + p)) :=
    (continuous_quotient_mk'
      (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (4 : ℝ)))).continuousOn.comp
      hψ_cont (Set.mapsTo_univ _ _)
  let g : AddCircle p → AddCircle (4 : ℝ) := AddCircle.liftIco p t₁ f
  have hg_cont : Continuous g := AddCircle.liftIco_continuous hf_end hf_cont
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      have hx := (AddCircle.equivIco p t₁ x).property
      have hy := (AddCircle.equivIco p t₁ y).property
      have heq : f (AddCircle.equivIco p t₁ x : ℝ) = f (AddCircle.equivIco p t₁ y : ℝ) := hxy
      have hψ_in : ∀ t ∈ Ico t₁ (t₁ + p), ψ t ∈ Ico (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 4) := by
        intro t ht
        refine ⟨?_, ?_⟩
        · rcases ht.1.eq_or_lt with rfl | hlt
          · rw [hψ_t1]
          · rw [← hψ_t1]; exact (hψ_strict ⟨le_rfl, by linarith⟩ ⟨ht.1, ht.2.le⟩ hlt).le
        · rw [show -(1 : ℝ) / 2 + 4 = 7 / 2 by norm_num, ← hψ_end]
          exact hψ_strict ⟨ht.1, ht.2.le⟩ ⟨by linarith, le_rfl⟩ ht.2
      have hψ_eq : ψ (AddCircle.equivIco p t₁ x : ℝ) = ψ (AddCircle.equivIco p t₁ y : ℝ) :=
        addCircle_coe_inj_of_mem_Ico (hψ_in _ hx) (hψ_in _ hy) heq
      have hval : (AddCircle.equivIco p t₁ x : ℝ) = (AddCircle.equivIco p t₁ y : ℝ) :=
        hψ_strict.injOn ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hψ_eq
      exact (AddCircle.equivIco p t₁).injective (Subtype.ext hval)
    · intro w
      have hw := (AddCircle.equivIco (4 : ℝ) (-(1 : ℝ) / 2) w).property
      set s := (AddCircle.equivIco (4 : ℝ) (-(1 : ℝ) / 2) w : ℝ)
      have hs : s ∈ Icc (ψ t₁) (ψ (t₁ + p)) := by
        rw [hψ_t1, hψ_end]
        exact ⟨hw.1, by linarith [hw.2]⟩
      obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc (by linarith : t₁ ≤ t₁ + p) hψ_cont hs
      rcases ht.2.eq_or_lt with rfl | hlt
      · exfalso; rw [hψ_end] at hψt; linarith [hw.2]
      · refine ⟨(t : AddCircle p), ?_⟩
        change f (AddCircle.equivIco p t₁ (t : AddCircle p) : ℝ) = w
        rw [AddCircle.equivIco_coe_eq ⟨ht.1, hlt⟩]
        simp only [f, hψt, s]
        exact AddCircle.coe_equivIco
  have hg_homeo : AddCircle p ≃ₜ AddCircle (4 : ℝ) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont
  exact hg_homeo.trans ((AddCircle.homeomorphCircle (by norm_num : (4 : ℝ) ≠ 0)).trans
    Circle.homeomorphSphere)

private lemma addCircleFourArcHomeo_coe_apply {p t₁ t₂ t₃ t₄ : ℝ}
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h41 : t₄ < t₁ + p)
    {r : ℝ} (hr : r ∈ Ico t₁ (t₁ + p)) :
    (addCircleFourArcHomeo h12 h23 h34 h41 (r : AddCircle p) : ℂ) =
      (AddCircle.toCircle ((
        if r ≤ t₂ then -(1 : ℝ) / 2 + (r - t₁) / (t₂ - t₁)
        else if r ≤ t₃ then (1 : ℝ) / 2 + (r - t₂) / (t₃ - t₂)
        else if r ≤ t₄ then (3 : ℝ) / 2 + (r - t₃) / (t₄ - t₃)
        else (5 : ℝ) / 2 + (r - t₄) / (t₁ + p - t₄) : ℝ) : AddCircle (4 : ℝ)) : ℂ) := by
  have hp : 0 < p := by linarith
  have : Fact (0 < p) := ⟨hp⟩
  simp only [addCircleFourArcHomeo, Homeomorph.trans_apply, Circle.coe_homeomorphSphere_apply,
    AddCircle.homeomorphCircle_apply]
  change (AddCircle.toCircle (AddCircle.liftIco p t₁ (fun t ↦ ((
    if t ≤ t₂ then -(1 : ℝ) / 2 + (t - t₁) / (t₂ - t₁)
    else if t ≤ t₃ then (1 : ℝ) / 2 + (t - t₂) / (t₃ - t₂)
    else if t ≤ t₄ then (3 : ℝ) / 2 + (t - t₃) / (t₄ - t₃)
    else (5 : ℝ) / 2 + (t - t₄) / (t₁ + p - t₄) : ℝ) : AddCircle (4 : ℝ)))
    (r : AddCircle p)) : ℂ) = _
  rw [AddCircle.liftIco_coe_apply hr]

/-- **Four-Arc Jordan Crossing Intersection Theorem**:
Given a homeomorphism `γ : AddCircle p ≃ₜ J` onto a Jordan curve `J ⊆ ℂ` and four strictly
ordered parameters `t₁ < t₂ < t₃ < t₄ < t₁ + p`, any two continuous curves in `filledHull J`
connecting opposite boundary arcs (`[t₁, t₂]` to `[t₃, t₄]`, and `[t₂, t₃]` to `[t₄, t₁ + p]`)
must intersect. -/
theorem jordan_crossing_inter {J : Set ℂ} {p t₁ t₂ t₃ t₄ : ℝ}
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h41 : t₄ < t₁ + p)
    (γ : AddCircle p ≃ₜ J)
    {α β : ℝ → ℂ} (hαc : ContinuousOn α (Icc 0 1)) (hβc : ContinuousOn β (Icc 0 1))
    (hαF : ∀ s ∈ Icc 0 1, α s ∈ TauCeti.filledHull J)
    (hβF : ∀ t ∈ Icc 0 1, β t ∈ TauCeti.filledHull J)
    (hα0 : ∃ r ∈ Icc t₁ t₂, α 0 = (γ (r : AddCircle p) : ℂ))
    (hα1 : ∃ r ∈ Icc t₃ t₄, α 1 = (γ (r : AddCircle p) : ℂ))
    (hβ0 : ∃ r ∈ Icc t₂ t₃, β 0 = (γ (r : AddCircle p) : ℂ))
    (hβ1 : ∃ r ∈ Icc t₄ (t₁ + p), β 1 = (γ (r : AddCircle p) : ℂ)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, α s = β t := by
  have hp : 0 < p := by linarith
  have hJ : TauCeti.IsJordanCurve J :=
    TauCeti.isJordanCurve_iff.mpr ⟨γ.symm.trans (AddCircle.homeomorphCircle hp.ne')⟩
  obtain ⟨e, heS, -, heC⟩ := hJ.exists_homeomorph_image_sphere
  let τ : AddCircle p ≃ₜ sphere (0 : ℂ) 1 := addCircleFourArcHomeo h12 h23 h34 h41
  -- Build a circle homeomorphism `σ : sphere 0 1 ≃ₜ sphere 0 1` with `e (σ (τ x)) = γ x`.
  let eS : sphere (0 : ℂ) 1 ≃ₜ J :=
    (e.image (sphere (0 : ℂ) 1)).trans (Homeomorph.setCongr heS)
  let σ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := τ.symm.trans (γ.trans eS.symm)
  let E : ℂ ≃ₜ ℂ := σ.sphereCone.trans e
  have hE_closedBall : E '' closedBall (0 : ℂ) 1 = TauCeti.filledHull J := by
    rw [show (E : ℂ → ℂ) = e ∘ σ.sphereCone from rfl, Set.image_comp,
      (σ.bijOn_sphereCone_closedBall 1).image_eq, heC]
  have hE_arc : ∀ x : AddCircle p, E (τ x : ℂ) = (γ x : ℂ) := by
    intro x
    change e (σ.sphereCone (τ x : ℂ)) = (γ x : ℂ)
    rw [Homeomorph.sphereCone_apply_coe]
    have : σ (τ x) = eS.symm (γ x) := by simp [σ]
    rw [this]
    have happly := eS.apply_symm_apply (γ x)
    exact congrArg Subtype.val happly
  -- Transport `α, β` to `[0, 1]²` via `diskToUnitSquare ∘ E.symm`.
  let F : ℂ → ℝ × ℝ := diskToUnitSquare ∘ E.symm
  have hE_pre : ∀ z ∈ TauCeti.filledHull J, E.symm z ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [← hE_closedBall] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simpa using hw
  have hα_sq : ∀ s ∈ Icc (0 : ℝ) 1,
      (F (α s)).1 ∈ Icc (0 : ℝ) 1 ∧ (F (α s)).2 ∈ Icc (0 : ℝ) 1 :=
    fun s hs ↦ diskToUnitSquare_mem_Icc (hE_pre (α s) (hαF s hs))
  have hβ_sq : ∀ t ∈ Icc (0 : ℝ) 1,
      (F (β t)).1 ∈ Icc (0 : ℝ) 1 ∧ (F (β t)).2 ∈ Icc (0 : ℝ) 1 :=
    fun t ht ↦ diskToUnitSquare_mem_Icc (hE_pre (β t) (hβF t ht))
  -- Helper: evaluate `diskToUnitSquare (τ r)` on each of the 4 arcs!
  have hτ_val : ∀ (r : ℝ), r ∈ Ico t₁ (t₁ + p) →
      ∃ s : ℝ, (τ (r : AddCircle p) : ℂ) =
        ⟨Real.cos (Real.pi / 2 * s), Real.sin (Real.pi / 2 * s)⟩ ∧
        (r ≤ t₂ → s ∈ Icc (-(1 : ℝ) / 2) (1 / 2)) ∧
        (t₂ ≤ r → r ≤ t₃ → s ∈ Icc (1 / 2) (3 / 2)) ∧
        (t₃ ≤ r → r ≤ t₄ → s ∈ Icc (3 / 2) (5 / 2)) ∧
        (t₄ ≤ r → s ∈ Icc (5 / 2) (7 / 2)) := by
    intro r hr
    let s : ℝ :=
      if r ≤ t₂ then -(1 : ℝ) / 2 + (r - t₁) / (t₂ - t₁)
      else if r ≤ t₃ then (1 : ℝ) / 2 + (r - t₂) / (t₃ - t₂)
      else if r ≤ t₄ then (3 : ℝ) / 2 + (r - t₃) / (t₄ - t₃)
      else (5 : ℝ) / 2 + (r - t₄) / (t₁ + p - t₄)
    refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
    · have hcoe : (τ (r : AddCircle p) : ℂ) =
          (AddCircle.toCircle (s : AddCircle (4 : ℝ)) : ℂ) :=
        addCircleFourArcHomeo_coe_apply h12 h23 h34 h41 hr
      rw [hcoe]
      apply Complex.ext
      · rw [AddCircle.re_toCircle_coe]; congr 1; ring
      · rw [AddCircle.im_toCircle_coe]; congr 1; ring
    · intro h
      simp only [s, h, ↓reduceIte, mem_Icc]
      have hd1 : 0 ≤ (r - t₁) / (t₂ - t₁) := div_nonneg (by linarith [hr.1]) (by linarith)
      have hd2 : (r - t₁) / (t₂ - t₁) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      constructor <;> linarith
    · intro h1 h2
      by_cases he : r = t₂
      · subst he
        simp only [s, le_refl, ↓reduceIte, div_self (sub_pos.mpr h12).ne', mem_Icc]
        constructor <;> norm_num
      · have hgt : ¬(r ≤ t₂) := not_le.mpr (lt_of_le_of_ne h1 (Ne.symm he))
        simp only [s, hgt, h2, ↓reduceIte, mem_Icc]
        have hd1 : 0 ≤ (r - t₂) / (t₃ - t₂) := div_nonneg (by linarith) (by linarith)
        have hd2 : (r - t₂) / (t₃ - t₂) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        constructor <;> linarith
    · intro h1 h2
      have hnot2 : ¬(r ≤ t₂) := by linarith
      by_cases he : r = t₃
      · subst he
        simp only [s, hnot2, le_refl, ↓reduceIte, div_self (sub_pos.mpr h23).ne', mem_Icc]
        constructor <;> norm_num
      · have hgt : ¬(r ≤ t₃) := not_le.mpr (lt_of_le_of_ne h1 (Ne.symm he))
        simp only [s, hnot2, hgt, h2, ↓reduceIte, mem_Icc]
        have hd1 : 0 ≤ (r - t₃) / (t₄ - t₃) := div_nonneg (by linarith) (by linarith)
        have hd2 : (r - t₃) / (t₄ - t₃) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        constructor <;> linarith
    · intro h1
      have hnot2 : ¬(r ≤ t₂) := by linarith
      have hnot3 : ¬(r ≤ t₃) := by linarith
      by_cases he : r = t₄
      · subst he
        simp only [s, hnot2, hnot3, le_refl, ↓reduceIte, div_self (sub_pos.mpr h34).ne', mem_Icc]
        constructor <;> norm_num
      · have hgt : ¬(r ≤ t₄) := not_le.mpr (lt_of_le_of_ne h1 (Ne.symm he))
        simp only [s, hnot2, hnot3, hgt, ↓reduceIte, mem_Icc]
        have hd1 : 0 ≤ (r - t₄) / (t₁ + p - t₄) := div_nonneg (by linarith) (by linarith)
        have hd2 : (r - t₄) / (t₁ + p - t₄) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith [hr.2])
        constructor <;> linarith
  -- Evaluate `diskToUnitSquare` on the four quarter-circles.
  have hsq_R : ∀ z : ℂ, ‖z‖ = 1 → |z.im| ≤ z.re → (diskToUnitSquare z).1 = 1 := by
    intro z hn hle
    have hpos : 0 < z.re := by
      by_contra h; push Not at h
      have hz0 : z = 0 := Complex.ext (le_antisymm h (le_trans (abs_nonneg _) hle))
        (abs_nonpos_iff.mp (hle.trans h))
      simp [hz0] at hn
    have hz : z ≠ 0 := fun h0 ↦ by simp [h0] at hn
    have hm : max |z.re| |z.im| = z.re := by
      rw [abs_of_pos hpos, max_eq_left hle]
    simp only [diskToUnitSquare, hz, ↓reduceIte, hn, hm]
    field_simp [hpos.ne']; ring
  have hsq_L : ∀ z : ℂ, ‖z‖ = 1 → |z.im| ≤ -z.re → (diskToUnitSquare z).1 = 0 := by
    intro z hn hle
    have hneg : z.re < 0 := by
      by_contra h; push Not at h
      have hre0 : z.re = 0 := le_antisymm (by linarith [abs_nonneg z.im, hle]) h
      have him0 : z.im = 0 := abs_nonpos_iff.mp (by linarith)
      have hz0 : z = 0 := Complex.ext (by simp [hre0]) (by simp [him0])
      simp [hz0] at hn
    have hz : z ≠ 0 := fun h0 ↦ by simp [h0] at hn
    have hm : max |z.re| |z.im| = -z.re := by
      rw [abs_of_neg hneg, max_eq_left hle]
    simp only [diskToUnitSquare, hz, ↓reduceIte, hn, hm]
    field_simp [hneg.ne]; ring
  have hsq_T : ∀ z : ℂ, ‖z‖ = 1 → |z.re| ≤ z.im → (diskToUnitSquare z).2 = 1 := by
    intro z hn hle
    have hpos : 0 < z.im := by
      by_contra h; push Not at h
      have hz0 : z = 0 := Complex.ext (abs_nonpos_iff.mp (hle.trans h))
        (le_antisymm h (le_trans (abs_nonneg _) hle))
      simp [hz0] at hn
    have hz : z ≠ 0 := fun h0 ↦ by simp [h0] at hn
    have hm : max |z.re| |z.im| = z.im := by
      rw [abs_of_pos hpos, max_eq_right hle]
    simp only [diskToUnitSquare, hz, ↓reduceIte, hn, hm]
    field_simp [hpos.ne']; ring
  have hsq_B : ∀ z : ℂ, ‖z‖ = 1 → |z.re| ≤ -z.im → (diskToUnitSquare z).2 = 0 := by
    intro z hn hle
    have hneg : z.im < 0 := by
      by_contra h; push Not at h
      have him0 : z.im = 0 := le_antisymm (by linarith [abs_nonneg z.re, hle]) h
      have hre0 : z.re = 0 := abs_nonpos_iff.mp (by linarith)
      have hz0 : z = 0 := Complex.ext (by simp [hre0]) (by simp [him0])
      simp [hz0] at hn
    have hz : z ≠ 0 := fun h0 ↦ by simp [h0] at hn
    have hm : max |z.re| |z.im| = -z.im := by
      rw [abs_of_neg hneg, max_eq_right hle]
    simp only [diskToUnitSquare, hz, ↓reduceIte, hn, hm]
    field_simp [hneg.ne]; ring
  -- Trig inequalities on the 4 quarter-circles `θ = (π/2) s`:
  have htrig_R : ∀ θ : ℝ, θ ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) →
      |Real.sin θ| ≤ Real.cos θ := by
    intro θ hθ
    rw [abs_le]
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2); linarith
    have h1 : 0 ≤ Real.cos θ - Real.sin θ := by
      have : Real.cos θ - Real.sin θ = Real.sqrt 2 * Real.sin (Real.pi / 4 - θ) := by
        rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
        linear_combination -(Real.cos θ - Real.sin θ) * hsq2
      rw [this]
      exact mul_nonneg (Real.sqrt_nonneg 2)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos]))
    have h2 : 0 ≤ Real.cos θ + Real.sin θ := by
      have : Real.cos θ + Real.sin θ = Real.sqrt 2 * Real.sin (Real.pi / 4 + θ) := by
        rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
        linear_combination -(Real.cos θ + Real.sin θ) * hsq2
      rw [this]
      exact mul_nonneg (Real.sqrt_nonneg 2)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
    exact ⟨by linarith, by linarith⟩
  -- Check the 4 boundary endpoints under `F = diskToUnitSquare ∘ E.symm`:
  have hF_γ : ∀ r : AddCircle p, F (γ r : ℂ) = diskToUnitSquare (τ r : ℂ) := by
    intro r
    simp only [F, Function.comp_apply, ← hE_arc r, Homeomorph.symm_apply_apply]
  have hα0_1 : (F (α 0)).1 = 1 := by
    obtain ⟨r, hr, hαr⟩ := hα0
    rw [hαr, hF_γ]
    obtain ⟨s, hτs, hs, -, -, -⟩ := hτ_val r ⟨hr.1, hr.2.trans_lt (h23.trans (h34.trans h41))⟩
    have hs' := hs hr.2
    refine hsq_R _ (norm_eq_of_mem_sphere _) ?_
    rw [hτs]
    exact htrig_R (Real.pi / 2 * s)
      ⟨by nlinarith [hs'.1, Real.pi_pos], by nlinarith [hs'.2, Real.pi_pos]⟩
  have hα1_0 : (F (α 1)).1 = 0 := by
    obtain ⟨r, hr, hαr⟩ := hα1
    rw [hαr, hF_γ]
    obtain ⟨s, hτs, -, -, hs, -⟩ := hτ_val r ⟨h12.le.trans (h23.le.trans hr.1), hr.2.trans_lt h41⟩
    have hs' := hs hr.1 hr.2
    refine hsq_L _ (norm_eq_of_mem_sphere _) ?_
    rw [hτs]
    have hshift := htrig_R (Real.pi / 2 * s - Real.pi)
      ⟨by nlinarith [hs'.1, Real.pi_pos], by nlinarith [hs'.2, Real.pi_pos]⟩
    simpa [Real.sin_sub_pi, Real.cos_sub_pi, abs_neg] using hshift
  have hβ0_1 : (F (β 0)).2 = 1 := by
    obtain ⟨r, hr, hβr⟩ := hβ0
    rw [hβr, hF_γ]
    obtain ⟨s, hτs, -, hs, -, -⟩ := hτ_val r ⟨h12.le.trans hr.1, hr.2.trans_lt (h34.trans h41)⟩
    have hs' := hs hr.1 hr.2
    refine hsq_T _ (norm_eq_of_mem_sphere _) ?_
    rw [hτs]
    have hshift := htrig_R (Real.pi / 2 * s - Real.pi / 2)
      ⟨by nlinarith [hs'.1, Real.pi_pos], by nlinarith [hs'.2, Real.pi_pos]⟩
    simpa [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, abs_neg] using hshift
  have hβ1_0 : (F (β 1)).2 = 0 := by
    obtain ⟨r, hr, hβr⟩ := hβ1
    rcases hr.2.eq_or_lt with rfl | hlt
    · have heq : ((t₁ + p : ℝ) : AddCircle p) = (t₁ : AddCircle p) := by
        rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      rw [hβr, heq, hF_γ]
      have hτ1 : (τ (t₁ : AddCircle p) : ℂ) =
          ⟨Real.cos (-(Real.pi / 4)), Real.sin (-(Real.pi / 4))⟩ := by
        have hcoe : (τ (t₁ : AddCircle p) : ℂ) =
            (AddCircle.toCircle ((-(1 : ℝ) / 2 : ℝ) : AddCircle (4 : ℝ)) : ℂ) := by
          rw [addCircleFourArcHomeo_coe_apply h12 h23 h34 h41 ⟨le_rfl, by linarith⟩]
          simp [h12.le]
        rw [hcoe]
        apply Complex.ext
        · rw [AddCircle.re_toCircle_coe]; congr 1; ring
        · rw [AddCircle.im_toCircle_coe]; congr 1; ring
      refine hsq_B _ (norm_eq_of_mem_sphere _) ?_
      rw [hτ1, Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg, Real.sin_pi_div_four,
        neg_neg, abs_of_pos (by positivity)]
    · rw [hβr, hF_γ]
      obtain ⟨s, hτs, -, -, -, hs⟩ :=
        hτ_val r ⟨h12.le.trans (h23.le.trans (h34.le.trans hr.1)), hlt⟩
      have hs' := hs hr.1
      refine hsq_B _ (norm_eq_of_mem_sphere _) ?_
      rw [hτs]
      have hshift := htrig_R (Real.pi / 2 * s - 3 * Real.pi / 2)
        ⟨by nlinarith [hs'.1, Real.pi_pos], by nlinarith [hs'.2, Real.pi_pos]⟩
      have hsin : Real.sin (Real.pi / 2 * s - 3 * Real.pi / 2) = Real.cos (Real.pi / 2 * s) := by
        rw [show Real.pi / 2 * s - 3 * Real.pi / 2 =
              (Real.pi / 2 * s + Real.pi / 2) - 2 * Real.pi by ring,
          Real.sin_sub_two_pi, Real.sin_add_pi_div_two]
      have hcos : Real.cos (Real.pi / 2 * s - 3 * Real.pi / 2) =
          -Real.sin (Real.pi / 2 * s) := by
        rw [show Real.pi / 2 * s - 3 * Real.pi / 2 =
              (Real.pi / 2 * s + Real.pi / 2) - 2 * Real.pi by ring,
          Real.cos_sub_two_pi, Real.cos_add_pi_div_two]
      rw [hsin, hcos] at hshift
      exact hshift
  -- Apply `continuous_square_crossing_inter` to reversed curves `s ↦ F (α (1 - s))` and
  -- `t ↦ F (β (1 - t))`.
  let γ₁ : ℝ → ℝ × ℝ := fun s ↦ F (α (1 - s))
  let γ₂ : ℝ → ℝ × ℝ := fun t ↦ F (β (1 - t))
  have hγ₁c : ContinuousOn γ₁ (Icc 0 1) :=
    (continuous_diskToUnitSquare.comp E.symm.continuous).continuousOn.comp
      (hαc.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)) (mapsTo_univ _ _)
  have hγ₂c : ContinuousOn γ₂ (Icc 0 1) :=
    (continuous_diskToUnitSquare.comp E.symm.continuous).continuousOn.comp
      (hβc.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (mapsTo_univ _ _)
  obtain ⟨s, hs, t, ht, hEq⟩ := continuous_square_crossing_inter
    hγ₁c hγ₂c
    (fun s hs ↦ hα_sq (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun t ht ↦ hβ_sq (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by simp [γ₁, hα1_0]) (by simp [γ₁, hα0_1])
    (by simp [γ₂, hβ1_0]) (by simp [γ₂, hβ0_1])
  refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
    1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  exact E.symm.injective (diskToUnitSquare_injective hEq)

/-- Faces of `D` incident to a boundary edge set `E ⊆ bdryEdges D`. -/
def edgeFaces (E : Finset HexDirEdge) : Finset (ℤ × ℤ) :=
  E.image hexLeft

@[simp] theorem mem_edgeFaces {E : Finset HexDirEdge} {u : ℤ × ℤ} :
    u ∈ edgeFaces E ↔ ∃ e ∈ E, hexLeft e = u := by
  simp [edgeFaces]

/-- **Primal Crossing Intersection on Any Hexagonal Jordan Domain**:
Given a hexagonal Jordan domain `D`, a base boundary edge `e₀ ∈ bdryEdges D` with cycle length `N`,
and four strictly ordered cycle indices `0 ≤ k₁ < k₂ < k₃ < k₄ ≤ N`, any primal walk in `D`
between faces of boundary edges in `[k₁, k₂)` and `[k₃, k₄)` must share a lattice vertex with any
primal walk in `D` between faces of boundary edges in `[k₂, k₃)` and `[k₄, k₁ + N)`. -/
theorem primal_crossings_intersect {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ k₃ k₄ : ℕ} (h12 : k₁ < k₂) (h23 : k₂ < k₃) (h34 : k₃ < k₄)
    (h4N : k₄ ≤ bdryOrbitLen D e₀)
    {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : k₁ ≤ a₁ ∧ a₁ < k₂) (ha₂ : k₃ ≤ a₂ ∧ a₂ < k₄)
    (hb₁ : k₂ ≤ b₁ ∧ b₁ < k₃) (hb₂ : k₄ ≤ b₂ ∧ b₂ < k₁ + bdryOrbitLen D e₀)
    (w₁ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[a₁] e₀))
      (hexLeft ((bdryNext D)^[a₂] e₀)))
    (hw₁ : ∀ p ∈ w₁.support, p ∈ D)
    (w₂ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[b₁] e₀))
      (hexLeft ((bdryNext D)^[b₂] e₀)))
    (hw₂ : ∀ p ∈ w₂.support, p ∈ D) :
    ∃ p : ℤ × ℤ, p ∈ w₁.support ∧ p ∈ w₂.support := by
  by_contra hdisj
  push Not at hdisj
  set N := bdryOrbitLen D e₀
  obtain ⟨-, hfill, hin, -⟩ := bdryEdges_single_cycle hD he₀
  -- Helper: extend a walk `w` in `D` between `hexLeft e_start` and `hexLeft e_end` to their
  -- boundary edge midpoints `hexMidpoint e_start` and `hexMidpoint e_end`.
  let extCurve : ∀ {u v : ℤ × ℤ}, SimpleGraph.triangularLatticeGraph.Walk u v →
      HexDirEdge → HexDirEdge → ℝ → ℂ := fun {u v} w ea eb t ↦
    if t ≤ 1 / 4 then
      ((1 - 4 * t : ℝ) : ℂ) * hexMidpoint ea + ((4 * t : ℝ) : ℂ) * triangularEmbed u
    else if t ≤ 3 / 4 then
      walkEmbed w (2 * t - 1 / 2)
    else
      ((4 - 4 * t : ℝ) : ℂ) * triangularEmbed v + ((4 * t - 3 : ℝ) : ℂ) * hexMidpoint eb
  let ea₁ := (bdryNext D)^[a₁] e₀
  let ea₂ := (bdryNext D)^[a₂] e₀
  let eb₁ := (bdryNext D)^[b₁] e₀
  let eb₂ := (bdryNext D)^[b₂] e₀
  let α := extCurve w₁ ea₁ ea₂
  let β := extCurve w₂ eb₁ eb₂
  have hext_cont : ∀ {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
      (ea eb : HexDirEdge), ContinuousOn (extCurve w ea eb) (Icc 0 1) := by
    intro u v w ea eb
    have h1 : ContinuousOn (extCurve w ea eb) (Icc 0 (1 / 4)) := by
      have hc1 : ContinuousOn (fun t : ℝ ↦
          ((1 - 4 * t : ℝ) : ℂ) * hexMidpoint ea + ((4 * t : ℝ) : ℂ) * triangularEmbed u)
          (Icc 0 (1 / 4)) := by fun_prop
      exact hc1.congr fun t ht ↦ by simp only [extCurve, ht.2, ↓reduceIte]
    have h2 : ContinuousOn (extCurve w ea eb) (Icc (1 / 4) (3 / 4)) := by
      have hc2 : ContinuousOn (fun t : ℝ ↦ walkEmbed w (2 * t - 1 / 2)) (Icc (1 / 4) (3 / 4)) :=
        (continuousOn_walkEmbed w).comp (by fun_prop)
          (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      refine hc2.congr fun t ht ↦ ?_
      by_cases h : t ≤ 1 / 4
      · have heq : t = 1 / 4 := le_antisymm h ht.1
        subst heq; simp only [extCurve, le_refl, ↓reduceIte]; norm_num [walkEmbed_zero]
      · simp only [extCurve, h, ht.2, ↓reduceIte]
    have h3 : ContinuousOn (extCurve w ea eb) (Icc (3 / 4) 1) := by
      have hc3 : ContinuousOn (fun t : ℝ ↦
          ((4 - 4 * t : ℝ) : ℂ) * triangularEmbed v + ((4 * t - 3 : ℝ) : ℂ) * hexMidpoint eb)
          (Icc (3 / 4) 1) := by fun_prop
      refine hc3.congr fun t ht ↦ ?_
      have hnot1 : ¬(t ≤ 1 / 4) := by linarith [ht.1]
      by_cases h : t ≤ 3 / 4
      · have heq : t = 3 / 4 := le_antisymm h ht.1
        subst heq; simp only [extCurve, hnot1, le_refl, ↓reduceIte]; norm_num [walkEmbed_one]
      · simp only [extCurve, hnot1, h, ↓reduceIte]
    have hU : Icc (0 : ℝ) 1 = (Icc 0 (1 / 4) ∪ Icc (1 / 4) (3 / 4)) ∪ Icc (3 / 4) 1 := by
      ext t; simp only [mem_Icc, mem_union]; constructor
      · intro h
        by_cases h1 : t ≤ 1 / 4
        · exact Or.inl (Or.inl ⟨h.1, h1⟩)
        · by_cases h2 : t ≤ 3 / 4
          · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨le_of_not_ge h2, h.2⟩
      · rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> constructor <;> linarith
    rw [hU]
    exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have hext_fill : ∀ {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
      (hw : ∀ p ∈ w.support, p ∈ D) {ea eb : HexDirEdge}
      (hea : hexLeft ea = u) (heb : hexLeft eb = v),
      ∀ t ∈ Icc (0 : ℝ) 1, extCurve w ea eb t ∈ TauCeti.filledHull (hexCycleCurve D e₀) := by
    intro u v w hw ea eb hea heb t ht
    rw [hfill]; simp only [mem_iUnion, exists_prop]
    by_cases h1 : t ≤ 1 / 4
    · refine ⟨u, hw u (SimpleGraph.Walk.start_mem_support w), ?_⟩
      simp only [extCurve, h1, ↓reduceIte]
      have hm : hexMidpoint ea ∈ triangularVoronoiCell 1 u := by
        rw [← hea]; exact dualSeg_subset_voronoi_left ea
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
            by simp [hexMidpoint_def, smul_add]⟩
      have hu : triangularEmbed u ∈ triangularVoronoiCell 1 u := by
        intro q; simp [dist_eq_norm]
      have hconv := (convex_triangularVoronoiCell 1 u) hm hu (by linarith : 0 ≤ 1 - 4 * t)
        (by linarith [ht.1] : 0 ≤ 4 * t) (by ring)
      simpa [Complex.real_smul] using hconv
    · by_cases h2 : t ≤ 3 / 4
      · simp only [extCurve, h1, h2, ↓reduceIte]
        rcases walkEmbed_mem_primalSeg w (⟨by linarith, by linarith⟩ : 2 * t - 1 / 2 ∈ Icc 0 1) with
          ⟨heq, hmem⟩ | ⟨x, y, hadj, hx, hy, hseg⟩
        · refine ⟨u, hw u hmem, ?_⟩; rw [heq]; intro q; simp [dist_eq_norm]
        · obtain ⟨p, hp⟩ := exists_mem_triangularVoronoiCell (walkEmbed w (2 * t - 1 / 2))
          rcases primalSeg_mem_voronoi_subset hadj hseg hp with rfl | rfl
          · exact ⟨p, hw p hx, hp⟩
          · exact ⟨p, hw p hy, hp⟩
      · refine ⟨v, hw v (SimpleGraph.Walk.end_mem_support w), ?_⟩
        simp only [extCurve, h1, h2, ↓reduceIte]
        have hm : hexMidpoint eb ∈ triangularVoronoiCell 1 v := by
          rw [← heb]; exact dualSeg_subset_voronoi_left eb
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
              by simp [hexMidpoint_def, smul_add]⟩
        have hv : triangularEmbed v ∈ triangularVoronoiCell 1 v := by
          intro q; simp [dist_eq_norm]
        have hconv := (convex_triangularVoronoiCell 1 v) hv hm (by linarith [ht.2] : 0 ≤ 4 - 4 * t)
          (by linarith : 0 ≤ 4 * t - 3) (by ring)
        simpa [Complex.real_smul] using hconv
  -- Helper: `(k + 1/2 : AddCircle N) = (k % N + 1/2 : AddCircle N)`.
  have hmod_coe : ∀ k : ℕ, (((k : ℝ) + 1 / 2 : ℝ) : AddCircle (N : ℝ)) =
      ((((k % N : ℕ) : ℝ) + 1 / 2 : ℝ) : AddCircle (N : ℝ)) := by
    have hmul : ∀ (q : ℕ) (x : ℝ), (((q : ℝ) * (N : ℝ) + x : ℝ) : AddCircle (N : ℝ)) =
        (x : AddCircle (N : ℝ)) := by
      intro q x
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm (N : ℝ) x, ← add_assoc,
          QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, ih]
    intro k
    have hdiv : (k : ℝ) = ((k / N : ℕ) : ℝ) * (N : ℝ) + ((k % N : ℕ) : ℝ) := by
      have : k = (k / N) * N + k % N := by rw [mul_comm]; exact (Nat.div_add_mod k N).symm
      exact_mod_cast this
    rw [hdiv, add_assoc]
    exact hmul (k / N) (((k % N : ℕ) : ℝ) + 1 / 2)
  -- Midpoint parameter on `AddCircle N`: `hexMidpoint ((bdryNext D)^[k] e₀)` equals `γ (k + 1/2)`.
  have hmid_param : ∀ k : ℕ,
      hexMidpoint ((bdryNext D)^[k] e₀) =
        (hexCycleAddCircleHomeo he₀ (((k : ℝ) + 1 / 2 : ℝ) : AddCircle (N : ℝ)) : ℂ) := by
    intro k
    set r := k % N
    have hr_lt : r < N := Nat.mod_lt k (bdryOrbitLen_spec he₀).1
    rw [hmod_coe k]
    have hr_in : (r : ℝ) + 1 / 2 ∈ Ico 0 (N : ℝ) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) r], by
        have : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr_lt
        linarith⟩
    have hval : (hexCycleAddCircleHomeo he₀ (((r : ℝ) + 1 / 2 : ℝ) : AddCircle (N : ℝ)) : ℂ) =
        hexCycleParam D e₀ ((r : ℝ) + 1 / 2) :=
      hexCycleAddCircleHomeo_coe_apply he₀ hr_in
    rw [hval, hexCycleParam_apply_Ico he₀ hr_lt (by linarith) (by linarith),
      bdryNext_iterate_mod he₀ k]
    simp only [hexMidpoint_def, Complex.real_smul, add_sub_cancel_left]
    push_cast; ring
  have hα0_val : α 0 = hexMidpoint ea₁ := by
    simp only [α, extCurve, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]; norm_num
  have hα1_val : α 1 = hexMidpoint ea₂ := by
    simp only [α, extCurve, show ¬((1 : ℝ) ≤ 1 / 4) by norm_num,
      show ¬((1 : ℝ) ≤ 3 / 4) by norm_num, ↓reduceIte]; norm_num
  have hβ0_val : β 0 = hexMidpoint eb₁ := by
    simp only [β, extCurve, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]; norm_num
  have hβ1_val : β 1 = hexMidpoint eb₂ := by
    simp only [β, extCurve, show ¬((1 : ℝ) ≤ 1 / 4) by norm_num,
      show ¬((1 : ℝ) ≤ 3 / 4) by norm_num, ↓reduceIte]; norm_num
  -- Apply `jordan_crossing_inter`!
  obtain ⟨s, hs, t, ht, hst⟩ := jordan_crossing_inter
    (p := (N : ℝ)) (t₁ := (k₁ : ℝ)) (t₂ := (k₂ : ℝ)) (t₃ := (k₃ : ℝ)) (t₄ := (k₄ : ℝ))
    (by exact_mod_cast h12) (by exact_mod_cast h23) (by exact_mod_cast h34)
    (by have : k₄ < k₁ + N := by omega
        exact_mod_cast this)
    (hexCycleAddCircleHomeo he₀)
    (hext_cont w₁ ea₁ ea₂) (hext_cont w₂ eb₁ eb₂)
    (hext_fill w₁ hw₁ rfl rfl) (hext_fill w₂ hw₂ rfl rfl)
    ⟨(a₁ : ℝ) + 1 / 2, ⟨by linarith [show (k₁ : ℝ) ≤ a₁ by exact_mod_cast ha₁.1],
        by linarith [show (a₁ : ℝ) + 1 ≤ k₂ by exact_mod_cast ha₁.2]⟩,
      hα0_val.trans (hmid_param a₁)⟩
    ⟨(a₂ : ℝ) + 1 / 2, ⟨by linarith [show (k₃ : ℝ) ≤ a₂ by exact_mod_cast ha₂.1],
        by linarith [show (a₂ : ℝ) + 1 ≤ k₄ by exact_mod_cast ha₂.2]⟩,
      hα1_val.trans (hmid_param a₂)⟩
    ⟨(b₁ : ℝ) + 1 / 2, ⟨by linarith [show (k₂ : ℝ) ≤ b₁ by exact_mod_cast hb₁.1],
        by linarith [show (b₁ : ℝ) + 1 ≤ k₃ by exact_mod_cast hb₁.2]⟩,
      hβ0_val.trans (hmid_param b₁)⟩
    ⟨(b₂ : ℝ) + 1 / 2, ⟨by linarith [show (k₄ : ℝ) ≤ b₂ by exact_mod_cast hb₂.1],
        by have hle : (b₂ : ℝ) + 1 ≤ ((k₁ + N : ℕ) : ℝ) := by exact_mod_cast hb₂.2
           push_cast at hle; linarith⟩,
      hβ1_val.trans (hmid_param b₂)⟩
  -- Deduce a contradiction from `α s = β t` because `w₁` and `w₂` are vertex-disjoint!
  have hpoint_prop : ∀ {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
      (hw : ∀ p ∈ w.support, p ∈ D)
      {ea eb : HexDirEdge} (hea : hexLeft ea = u) (heb : hexLeft eb = v)
      {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1),
      (extCurve w ea eb r = hexMidpoint ea ∨ extCurve w ea eb r = hexMidpoint eb) ∨
      (extCurve w ea eb r ∉ hexCycleCurve D e₀ ∧
        ∀ q : ℤ × ℤ, extCurve w ea eb r ∈ triangularVoronoiCell 1 q → q ∈ w.support) := by
    intro u v w hw ea eb hea heb r hr
    by_cases h1 : r ≤ 1 / 4
    · rcases hr.1.eq_or_lt with rfl | hrpos
      · left; left; simp only [extCurve, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]; norm_num
      · right
        have hm : hexMidpoint ea ∈ triangularVoronoiCell 1 u := by
          rw [← hea]; exact dualSeg_subset_voronoi_left ea
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
              by simp [hexMidpoint_def, smul_add]⟩
        have hrew : extCurve w ea eb r =
            (1 - 4 * r) • hexMidpoint ea + (4 * r) • triangularEmbed u := by
          simp only [extCurve, h1, ↓reduceIte, Complex.real_smul]
        rw [hrew]
        refine ⟨fun hJ ↦ ?_, fun q hq ↦ ?_⟩
        · rw [hexCycleCurve_eq_biUnion he₀, mem_iUnion] at hJ
          obtain ⟨k, hk⟩ := hJ
          exact convex_toward_center_notMem_dualSeg hm ⟨by linarith, by linarith⟩ _ hk
        · by_cases hqu : q = u
          · exact hqu ▸ SimpleGraph.Walk.start_mem_support w
          · exfalso
            have hlt := norm_sub_lt_of_mem_voronoi_convex (Ne.symm hqu) hm
              (t := 4 * r) ⟨by linarith, by linarith⟩
            have hge :
                ‖((1 - 4 * r) • hexMidpoint ea + (4 * r) • triangularEmbed u) -
                  triangularEmbed q‖ ≤
                ‖((1 - 4 * r) • hexMidpoint ea + (4 * r) • triangularEmbed u) -
                  triangularEmbed u‖ := by
              simpa [dist_eq_norm] using hq u
            linarith
    · by_cases h2 : r ≤ 3 / 4
      · right
        simp only [extCurve, h1, h2, ↓reduceIte]
        have hr' : 2 * r - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rcases walkEmbed_mem_primalSeg w hr' with ⟨heq, hu⟩ | ⟨x, y, hadj, hx, hy, hseg⟩
        · refine ⟨fun hJ ↦ ?_, fun q hq ↦ ?_⟩
          · rw [heq, hexCycleCurve_eq_biUnion he₀, mem_iUnion] at hJ
            obtain ⟨k, hk⟩ := hJ
            have hmem := convex_toward_center_notMem_dualSeg
              (fun w' ↦ by simp [dist_eq_norm] : triangularEmbed u ∈ triangularVoronoiCell 1 u)
              (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Ioc 0 1) ((bdryNext D)^[k.val] e₀)
            simp only [sub_self, zero_smul, zero_add, one_smul] at hmem
            exact hmem hk
          · rw [heq] at hq
            have hle : dist (triangularEmbed u) (triangularEmbed q) ≤ 0 := by
              simpa using hq u
            have hqu : q = u := triangularEmbed_injective (dist_le_zero.mp hle).symm
            exact hqu ▸ hu
        · refine ⟨fun hJ ↦ ?_, fun q hq ↦ ?_⟩
          · rw [hexCycleCurve_eq_biUnion he₀, mem_iUnion] at hJ
            obtain ⟨k, hk⟩ := hJ
            have hkm := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k.val)
            have hne : ({hexLeft ((bdryNext D)^[k.val] e₀), hexRight ((bdryNext D)^[k.val] e₀)} :
                Set (ℤ × ℤ)) ≠ {x, y} := by
              intro hset
              have hR : hexRight ((bdryNext D)^[k.val] e₀) ∈ ({x, y} : Set (ℤ × ℤ)) :=
                hset ▸ mem_insert_of_mem _ rfl
              rcases hR with hR | hR
              · exact hkm.2 (hR ▸ hw x hx)
              · exact hkm.2 (hR ▸ hw y hy)
            exact Set.disjoint_left.mp (primalSeg_disjoint_dualSeg hadj _ hne) hseg hk
          · rcases primalSeg_mem_voronoi_subset hadj hseg hq with rfl | rfl
            · exact hx
            · exact hy
      · rcases hr.2.eq_or_lt with rfl | hrlt
        · left; right
          simp only [extCurve, show ¬((1 : ℝ) ≤ 1 / 4) by norm_num,
            show ¬((1 : ℝ) ≤ 3 / 4) by norm_num, ↓reduceIte]; norm_num
        · right
          have hm : hexMidpoint eb ∈ triangularVoronoiCell 1 v := by
            rw [← heb]; exact dualSeg_subset_voronoi_left eb
              ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
                by simp [hexMidpoint_def, smul_add]⟩
          have hrew : extCurve w ea eb r =
              (1 - (4 - 4 * r)) • hexMidpoint eb + (4 - 4 * r) • triangularEmbed v := by
            simp only [extCurve, h1, h2, ↓reduceIte, Complex.real_smul]; push_cast; ring
          rw [hrew]
          refine ⟨fun hJ ↦ ?_, fun q hq ↦ ?_⟩
          · rw [hexCycleCurve_eq_biUnion he₀, mem_iUnion] at hJ
            obtain ⟨k, hk⟩ := hJ
            exact convex_toward_center_notMem_dualSeg hm ⟨by linarith, by linarith⟩ _ hk
          · by_cases hqv : q = v
            · exact hqv ▸ SimpleGraph.Walk.end_mem_support w
            · exfalso
              have hlt := norm_sub_lt_of_mem_voronoi_convex (Ne.symm hqv) hm
                (t := 4 - 4 * r) ⟨by linarith, by linarith⟩
              have hge : ‖((1 - (4 - 4 * r)) • hexMidpoint eb + (4 - 4 * r) • triangularEmbed v) -
                  triangularEmbed q‖ ≤
                  ‖((1 - (4 - 4 * r)) • hexMidpoint eb + (4 - 4 * r) • triangularEmbed v) -
                  triangularEmbed v‖ := by
                simpa [dist_eq_norm] using hq v
              linarith
  have hmid_ne : ∀ i j : ℕ, i % N ≠ j % N →
      hexMidpoint ((bdryNext D)^[i] e₀) ≠ hexMidpoint ((bdryNext D)^[j] e₀) := by
    intro i j hij hmeq
    rw [hmid_param i, hmid_param j] at hmeq
    have hcoe := (hexCycleAddCircleHomeo he₀).injective (Subtype.ext hmeq)
    have : Fact (0 < (N : ℝ)) := ⟨by exact_mod_cast (bdryOrbitLen_spec he₀).1⟩
    rw [hmod_coe i, hmod_coe j] at hcoe
    have hi_in : ((i % N : ℕ) : ℝ) + 1 / 2 ∈ Ico 0 (0 + (N : ℝ)) :=
      ⟨by positivity, by
        have : ((i % N : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast Nat.mod_lt i (bdryOrbitLen_spec he₀).1
        linarith⟩
    have hj_in : ((j % N : ℕ) : ℝ) + 1 / 2 ∈ Ico 0 (0 + (N : ℝ)) :=
      ⟨by positivity, by
        have : ((j % N : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast Nat.mod_lt j (bdryOrbitLen_spec he₀).1
        linarith⟩
    have hreq := addCircle_coe_inj_of_mem_Ico hi_in hj_in hcoe
    have : ((i % N : ℕ) : ℝ) = ((j % N : ℕ) : ℝ) := by linarith
    exact hij (by exact_mod_cast this)
  have hmid_memJ : ∀ k : ℕ, hexMidpoint ((bdryNext D)^[k] e₀) ∈ hexCycleCurve D e₀ := by
    intro k; rw [hmid_param k]; exact (hexCycleAddCircleHomeo he₀ _).property
  rcases hpoint_prop w₁ hw₁ rfl rfl hs with (hαm | hαm) | ⟨hαnotJ, hαv⟩
  · rcases hpoint_prop w₂ hw₂ rfl rfl ht with (hβm | hβm) | ⟨hβnotJ, -⟩
    · exact hmid_ne a₁ b₁ (by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        (hαm.symm.trans (hst.trans hβm))
    · exact hmid_ne a₁ b₂ (by
        rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hlt : b₂ < N
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : b₂ % N = b₂ - N := by
            rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
          rw [this]; omega)
        (hαm.symm.trans (hst.trans hβm))
    · exact hβnotJ (hst ▸ hαm.symm ▸ hmid_memJ a₁)
  · rcases hpoint_prop w₂ hw₂ rfl rfl ht with (hβm | hβm) | ⟨hβnotJ, -⟩
    · exact hmid_ne a₂ b₁ (by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        (hαm.symm.trans (hst.trans hβm))
    · exact hmid_ne a₂ b₂ (by
        rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hlt : b₂ < N
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : b₂ % N = b₂ - N := by
            rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
          rw [this]; omega)
        (hαm.symm.trans (hst.trans hβm))
    · exact hβnotJ (hst ▸ hαm.symm ▸ hmid_memJ a₂)
  · rcases hpoint_prop w₂ hw₂ rfl rfl ht with (hβm | hβm) | ⟨-, hβv⟩
    · exact hαnotJ (hst.symm ▸ hβm.symm ▸ hmid_memJ b₁)
    · exact hαnotJ (hst.symm ▸ hβm.symm ▸ hmid_memJ b₂)
    · obtain ⟨q, hq⟩ := exists_mem_triangularVoronoiCell (α s)
      exact hdisj q (hαv q hq) (hβv q (hst ▸ hq))

end JordanCrossing

end ProbabilityTheory
