/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Disc
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGlue
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.EdgeLens
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ForestRegions

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final

/-!
# Proof of Graph Minors XV, (3.5): Adding a Handle

This file proves `(3.5)` (`theorem_3_5` : `GM15Theorem35Statement`) of N. Robertson and P. D.
Seymour,
*Graph Minors. XV. Giant steps*, J. Combin. Theory Ser. B 68 (1996) 112–148 (pages 123–124):
- Section 1 constructs striped closed discs inside `ClosedCylinder` obtained by removing a narrow
  open sector around one missed radial segment `Icc 1 2 ×ˢ {w i₀}`.
- Section 2 constructs the unpinched and pinched handle splits on the glued closed surface
  `S' = GluedSpace hb_inj` obtained by gluing `ClosedCylinder` onto `univ \ (Λ₁ ∪ Λ₂)`.
- Section 3 combines `exists_glued_span_of_lines`, Graph Minors XII (5.1)
(`GM12Theorem51Statement`),
  and Graph Minors XV (3.2) (`theorem_3_2`) with Claim (1) (`theorem_3_5_claim_1`) to prove
  `theorem_3_5`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM15

open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14

universe u v w

/-! ## 1. Striped Closed Discs in `ClosedCylinder` -/

/-- Clamp a real number into `Icc 1 2`. -/
def cylClamp (r : ℝ) : ℝ := max 1 (min 2 r)

theorem continuous_cylClamp : Continuous cylClamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem cylClamp_mem (r : ℝ) : cylClamp r ∈ Icc (1 : ℝ) 2 :=
  ⟨le_max_left 1 (min 2 r), max_le (by norm_num) (min_le_left 2 r)⟩

theorem cylClamp_of_mem {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) : cylClamp r = r := by
  dsimp [cylClamp]
  rw [min_eq_right hr.2, max_eq_right hr.1]

/-- Map from `ℂ` into `ClosedCylinder` sending `x + iy` to `(cylClamp x, Circle.exp y)`. -/
noncomputable def cylRectMap (z : ℂ) : ClosedCylinder :=
  ⟨(cylClamp z.re, Circle.exp z.im), cylClamp_mem z.re, mem_univ _⟩

theorem continuous_cylRectMap : Continuous cylRectMap := by
  unfold cylRectMap
  refine Continuous.subtype_mk ?_ _
  exact (continuous_cylClamp.comp Complex.continuous_re).prodMk
    (Circle.exp.continuous.comp Complex.continuous_im)

/-- `Circle.exp` is injective on any open interval of length `2π`. -/
theorem circle_exp_injOn_Ioo (θ₀ : ℝ) :
    InjOn Circle.exp (Ioo θ₀ (θ₀ + 2 * Real.pi)) := by
  intro x hx y hy hxy
  let c : ℝ := θ₀ + Real.pi
  have hx' : x - c ∈ Ioo (-Real.pi) Real.pi := ⟨by dsimp [c]; linarith [hx.1],
      by dsimp [c]; linarith [hx.2]⟩
  have hy' : y - c ∈ Ioo (-Real.pi) Real.pi := ⟨by dsimp [c]; linarith [hy.1],
      by dsimp [c]; linarith [hy.2]⟩
  have hshift : Circle.exp (x - c) = Circle.exp (y - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Circle.exp_add, Circle.exp_add, hxy]
  have hcis : cis' (x - c) = cis' (y - c) := congrArg Subtype.val hshift
  have hsub := cis'_injOn hx' hy' hcis
  linarith

/-- `Circle.exp` maps `[θ₀, θ₀ + 2π]` onto `Circle`. -/
theorem circle_exp_surjOn_Icc (θ₀ : ℝ) :
    Circle.exp '' Icc θ₀ (θ₀ + 2 * Real.pi) = univ := by
  rw [eq_univ_iff_forall]
  intro w
  obtain ⟨t, rfl⟩ := ee_surjective w
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let u₀ : ℝ := θ₀ / (2 * Real.pi)
  let u : ℝ := u₀ + Int.fract (t - u₀)
  have hu_eq : ee u = ee t := by
    apply ee_eq_iff.mpr
    refine ⟨-⌊t - u₀⌋, ?_⟩
    dsimp [u]
    have h := Int.self_sub_floor (t - u₀)
    push_cast
    linarith
  refine ⟨2 * Real.pi * u, ⟨?_, ?_⟩, ?_⟩
  · have h1 : 0 ≤ Int.fract (t - u₀) := Int.fract_nonneg (t - u₀)
    have h2 : 2 * Real.pi * u₀ = θ₀ := mul_div_cancel₀ θ₀ hpi.ne'
    nlinarith
  · have h1 : Int.fract (t - u₀) ≤ 1 := (Int.fract_lt_one (t - u₀)).le
    have h2 : 2 * Real.pi * u₀ = θ₀ := mul_div_cancel₀ θ₀ hpi.ne'
    nlinarith
  · exact hu_eq

theorem injOn_cylRectMap (θ₀ ε : ℝ) (hε : 0 < ε) :
    InjOn cylRectMap (Icc 1 2 ×ℂ Icc (θ₀ + ε) (θ₀ + 2 * Real.pi - ε)) := by
  intro z₁ hz₁ z₂ hz₂ h
  obtain ⟨hz₁_re, hz₁_im⟩ := Complex.mem_reProdIm.mp hz₁
  obtain ⟨hz₂_re, hz₂_im⟩ := Complex.mem_reProdIm.mp hz₂
  have h1 := Prod.ext_iff.mp (congrArg Subtype.val h)
  have hre : z₁.re = z₂.re := by
    have hclamp : cylClamp z₁.re = cylClamp z₂.re := h1.1
    rwa [cylClamp_of_mem hz₁_re, cylClamp_of_mem hz₂_re] at hclamp
  have him : z₁.im = z₂.im := by
    refine circle_exp_injOn_Ioo θ₀ ⟨by linarith [hz₁_im.1], by linarith [hz₁_im.2]⟩
      ⟨by linarith [hz₂_im.1], by linarith [hz₂_im.2]⟩ h1.2
  exact Complex.ext hre him

theorem isClosedDisc_image_cylRectMap (θ₀ ε : ℝ) (hε0 : 0 < ε) (hεpi : ε < Real.pi) :
    IsClosedDisc (cylRectMap '' (Icc 1 2 ×ℂ Icc (θ₀ + ε) (θ₀ + 2 * Real.pi - ε))) ∧
      discBd (cylRectMap '' (Icc 1 2 ×ℂ Icc (θ₀ + ε) (θ₀ + 2 * Real.pi - ε))) =
        cylRectMap '' frontier (Icc 1 2 ×ℂ Icc (θ₀ + ε) (θ₀ + 2 * Real.pi - ε)) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hcd : θ₀ + ε < θ₀ + 2 * Real.pi - ε := by linarith
  obtain ⟨hD_rect, hbd_rect⟩ := isClosedDisc_rect h12 hcd
  obtain ⟨hD_img, hbd_img⟩ := hD_rect.image_injOn
    continuous_cylRectMap.continuousOn (injOn_cylRectMap θ₀ ε hε0)
  exact ⟨hD_img, hbd_img.trans (congrArg (cylRectMap '' ·) hbd_rect)⟩

theorem reProdIm_mem_frontier_of_re_eq {a b c d : ℝ} {z : ℂ}
    (hz : z ∈ Icc a b ×ℂ Icc c d) (hre : z.re = a ∨ z.re = b) :
    z ∈ frontier (Icc a b ×ℂ Icc c d) := by
  have hcl : IsClosed (Icc a b ×ℂ Icc c d) :=
    (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  rw [hcl.frontier_eq]
  refine ⟨hz, fun hint => ?_⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  rcases hre with hre_a | hre_b
  · let z' : ℂ := z - (r / 2 : ℝ)
    have hz'_ball : z' ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - z = -(r / 2 : ℝ) := by dsimp [z']; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hz'_re : a ≤ z'.re := (Complex.mem_reProdIm.mp (hball hz'_ball)).1.1
    have hcalc : z'.re = a - r / 2 := by
      simp [z', hre_a]
    linarith
  · let z' : ℂ := z + (r / 2 : ℝ)
    have hz'_ball : z' ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - z = (r / 2 : ℝ) := by dsimp [z']; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hz'_re : z'.re ≤ b := (Complex.mem_reProdIm.mp (hball hz'_ball)).1.2
    have hcalc : z'.re = b + r / 2 := by
      simp [z', hre_b]
    linarith

theorem re_eq_of_mem_frontier_reProdIm {a b c d : ℝ} {z : ℂ}
    (hz : z ∈ frontier (Icc a b ×ℂ Icc c d)) (him : z.im ∈ Ioo c d) :
    z.re = a ∨ z.re = b := by
  have hcl : IsClosed (Icc a b ×ℂ Icc c d) :=
    (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  rw [hcl.frontier_eq] at hz
  obtain ⟨hz_mem, hz_not_int⟩ := hz
  obtain ⟨hz_re, _⟩ := Complex.mem_reProdIm.mp hz_mem
  have hopen : IsOpen (Ioo a b ×ℂ Ioo c d) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hsub : Ioo a b ×ℂ Ioo c d ⊆ interior (Icc a b ×ℂ Icc c d) :=
    interior_maximal
      (fun w hw => Complex.mem_reProdIm.mpr
        ⟨Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hw).1,
         Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hw).2⟩)
      hopen
  have hnot_re : z.re ∉ Ioo a b := fun hre_in =>
    hz_not_int (hsub (Complex.mem_reProdIm.mpr ⟨hre_in, him⟩))
  rcases eq_or_lt_of_le hz_re.1 with h1 | h1
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le hz_re.2 with h2 | h2
    · exact Or.inr h2
    · exact (hnot_re ⟨h1, h2⟩).elim

/-- Given `θ₀ : ℝ` and a closed set `K_all ⊆ ClosedCylinder` disjoint from the radial segment
`{p : ClosedCylinder | p.1.2 = Circle.exp θ₀}`, there is a closed disc `D_cyl ⊆ ClosedCylinder`
containing `K_all` such that `D_cyl ∩ bd ↥ClosedCylinder ⊆ discBd D_cyl` and every radial segment
`{p : ClosedCylinder | p.1.2 = w_j} ⊆ K_all` meets `discBd D_cyl` only at its two endpoints. -/
theorem exists_striped_disc_in_closedCylinder (θ₀ : ℝ) {K_all : Set ClosedCylinder}
    (hK_cl : IsClosed K_all)
    (hK_disj : Disjoint K_all {p : ClosedCylinder | p.val.2 = Circle.exp θ₀}) :
    ∃ D_cyl : Set ClosedCylinder,
      IsClosedDisc D_cyl ∧
      K_all ⊆ D_cyl ∧
      Disjoint D_cyl {p : ClosedCylinder | p.val.2 = Circle.exp θ₀} ∧
      D_cyl ∩ bd ↥ClosedCylinder ⊆ discBd D_cyl ∧
      ∀ w_j : Circle, {p : ClosedCylinder | p.val.2 = w_j} ⊆ K_all →
        {p : ClosedCylinder | p.val.2 = w_j} ⊆ D_cyl ∧
        {p : ClosedCylinder | p.val.2 = w_j} ∩ discBd D_cyl =
          {cylEnd 1 (by norm_num) w_j, cylEnd 2 (by norm_num) w_j} := by
  let Q : Set ℂ := Icc 1 2 ×ℂ Icc θ₀ (θ₀ + 2 * Real.pi)
  have hQ_comp : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  let K' : Set ℂ := Q ∩ cylRectMap ⁻¹' K_all
  have hK'_comp : IsCompact K' :=
    hQ_comp.of_isClosed_subset (hQ_comp.isClosed.inter (hK_cl.preimage continuous_cylRectMap))
      inter_subset_left
  let d : ℂ → ℝ := fun z => min (z.im - θ₀) (θ₀ + 2 * Real.pi - z.im)
  have hd_cont : Continuous d :=
    (Complex.continuous_im.sub continuous_const).min (continuous_const.sub Complex.continuous_im)
  have hd_pos : ∀ z ∈ K', 0 < d z := by
    intro z ⟨hzQ, hzK⟩
    obtain ⟨_, hz_im⟩ := Complex.mem_reProdIm.mp hzQ
    have hnot_exp : Circle.exp z.im ≠ Circle.exp θ₀ := fun heq =>
      Set.disjoint_left.mp hK_disj hzK heq
    have hne1 : z.im ≠ θ₀ := fun h => hnot_exp (congrArg Circle.exp h)
    have hne2 : z.im ≠ θ₀ + 2 * Real.pi := fun h => by
      apply hnot_exp
      rw [h, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have hlt1 : θ₀ < z.im := lt_of_le_of_ne hz_im.1 hne1.symm
    have hlt2 : z.im < θ₀ + 2 * Real.pi := lt_of_le_of_ne hz_im.2 hne2
    exact lt_min (by linarith) (by linarith)
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 2 ∧ ∀ z ∈ K', ε < d z := by
    by_cases hne : K'.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK'_comp.exists_isMinOn hne hd_cont.continuousOn
      have hd₀ : 0 < d z₀ := hd_pos z₀ hz₀
      refine ⟨min (d z₀ / 2) (Real.pi / 4), lt_min (by linarith) (by positivity),
        lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun z hz => ?_⟩
      have hle : d z₀ ≤ d z := hmin hz
      have hlt : min (d z₀ / 2) (Real.pi / 4) ≤ d z₀ / 2 := min_le_left _ _
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], ?_⟩
      intro z hz
      rw [hne] at hz
      exact hz.elim
  obtain ⟨ε, hε0, hε_pi2, hε_lt⟩ := hex_ε
  have hε_pi : ε < Real.pi := by linarith [Real.pi_pos]
  let R_ε : Set ℂ := Icc 1 2 ×ℂ Icc (θ₀ + ε) (θ₀ + 2 * Real.pi - ε)
  let U_ε : Set ℂ := Icc 1 2 ×ℂ Ioo (θ₀ + ε) (θ₀ + 2 * Real.pi - ε)
  let D_cyl : Set ClosedCylinder := cylRectMap '' R_ε
  obtain ⟨hD_disc, hD_bd⟩ := isClosedDisc_image_cylRectMap θ₀ ε hε0 hε_pi
  have hK_sub_U : K_all ⊆ cylRectMap '' U_ε := by
    intro p hp
    have hsurj := circle_exp_surjOn_Icc θ₀
    obtain ⟨t, ht, h_exp⟩ : p.val.2 ∈ Circle.exp '' Icc θ₀ (θ₀ + 2 * Real.pi) :=
      hsurj ▸ mem_univ p.val.2
    let z : ℂ := ⟨p.val.1, t⟩
    have hzQ : z ∈ Q := Complex.mem_reProdIm.mpr ⟨p.property.1, ht⟩
    have hmap : cylRectMap z = p := by
      apply Subtype.ext
      apply Prod.ext
      · dsimp [cylRectMap, z]
        exact cylClamp_of_mem p.property.1
      · exact h_exp
    have hzK' : z ∈ K' := ⟨hzQ, by change cylRectMap z ∈ K_all; rwa [hmap]⟩
    have hd_z : ε < d z := hε_lt z hzK'
    have ht_Ioo : t ∈ Ioo (θ₀ + ε) (θ₀ + 2 * Real.pi - ε) := by
      obtain ⟨h1, h2⟩ := lt_min_iff.mp hd_z
      exact ⟨by dsimp [z] at h1; linarith, by dsimp [z] at h2; linarith⟩
    exact ⟨z, Complex.mem_reProdIm.mpr ⟨p.property.1, ht_Ioo⟩, hmap⟩
  have hU_sub_R : U_ε ⊆ R_ε := fun z hz =>
    Complex.mem_reProdIm.mpr
      ⟨(Complex.mem_reProdIm.mp hz).1, Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hz).2⟩
  have hK_sub_D : K_all ⊆ D_cyl := hK_sub_U.trans (image_mono hU_sub_R)
  have hbd_sub : D_cyl ∩ bd ↥ClosedCylinder ⊆ discBd D_cyl := by
    rw [hD_bd, bd_cylinder]
    rintro _ ⟨⟨z, hzR, rfl⟩, hbd⟩
    obtain ⟨hz_re, _⟩ := Complex.mem_reProdIm.mp hzR
    have hre_12 : z.re = 1 ∨ z.re = 2 := by
      rcases hbd with ⟨w, hw⟩ | ⟨w, hw⟩
      · left
        have h1 : (cylEnd 1 (by norm_num) w).val.1 = (cylRectMap z).val.1 :=
          congrArg (fun q : ClosedCylinder => q.val.1) hw
        dsimp [cylEnd, cylRectMap] at h1
        rw [cylClamp_of_mem hz_re] at h1
        exact h1.symm
      · right
        have h2 : (cylEnd 2 (by norm_num) w).val.1 = (cylRectMap z).val.1 :=
          congrArg (fun q : ClosedCylinder => q.val.1) hw
        dsimp [cylEnd, cylRectMap] at h2
        rw [cylClamp_of_mem hz_re] at h2
        exact h2.symm
    exact ⟨z, reProdIm_mem_frontier_of_re_eq hzR hre_12, rfl⟩
  have hD_disj : Disjoint D_cyl {p : ClosedCylinder | p.val.2 = Circle.exp θ₀} := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hzR, rfl⟩ heq
    obtain ⟨_, hz_im⟩ := Complex.mem_reProdIm.mp hzR
    have h_exp : Circle.exp z.im = Circle.exp θ₀ := heq
    by_cases h_le : z.im ≤ θ₀ + Real.pi
    · have h1 : z.im ∈ Ioo (θ₀ - Real.pi / 2) (θ₀ - Real.pi / 2 + 2 * Real.pi) :=
        ⟨by linarith [hz_im.1, hε0, Real.pi_pos], by linarith [h_le, Real.pi_pos]⟩
      have h2 : θ₀ ∈ Ioo (θ₀ - Real.pi / 2) (θ₀ - Real.pi / 2 + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have heq_im := circle_exp_injOn_Ioo (θ₀ - Real.pi / 2) h1 h2 h_exp
      linarith [hz_im.1, hε0]
    · have h1 : z.im ∈ Ioo (θ₀ + Real.pi / 2) (θ₀ + Real.pi / 2 + 2 * Real.pi) :=
        ⟨by linarith [h_le, Real.pi_pos], by linarith [hz_im.2, hε0, Real.pi_pos]⟩
      have h2 : θ₀ + 2 * Real.pi ∈ Ioo (θ₀ + Real.pi / 2) (θ₀ + Real.pi / 2 + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h_exp2 : Circle.exp z.im = Circle.exp (θ₀ + 2 * Real.pi) := by
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one, h_exp]
      have heq_im := circle_exp_injOn_Ioo (θ₀ + Real.pi / 2) h1 h2 h_exp2
      linarith [hz_im.2, hε0]
  refine ⟨D_cyl, hD_disc, hK_sub_D, hD_disj, hbd_sub, fun w_j hw_j => ?_⟩
  have hw_sub_D : {p : ClosedCylinder | p.val.2 = w_j} ⊆ D_cyl := hw_j.trans hK_sub_D
  refine ⟨hw_sub_D, Subset.antisymm ?_ ?_⟩
  · rintro p ⟨hp_w, hp_bd⟩
    obtain ⟨z₁, hz₁U, h₁⟩ := hK_sub_U (hw_j hp_w)
    rw [hD_bd] at hp_bd
    obtain ⟨z₂, hz₂_fr, h₂⟩ := hp_bd
    have hz₂R : z₂ ∈ R_ε :=
      ((isCompact_Icc.reProdIm isCompact_Icc).isClosed.frontier_eq ▸ hz₂_fr).1
    have hz_eq : z₁ = z₂ :=
      injOn_cylRectMap θ₀ ε hε0 (hU_sub_R hz₁U) hz₂R (h₁.trans h₂.symm)
    subst hz_eq
    obtain ⟨hz₁_re, hz₁_im⟩ := Complex.mem_reProdIm.mp hz₁U
    have hre : z₁.re = 1 ∨ z₁.re = 2 := re_eq_of_mem_frontier_reProdIm hz₂_fr hz₁_im
    have hp_re : p.val.1 = z₁.re := by
      have h := congrArg (fun q : ClosedCylinder => q.val.1) h₁.symm
      dsimp [cylRectMap] at h
      rwa [cylClamp_of_mem hz₁_re] at h
    rcases hre with hre1 | hre2
    · left
      exact Subtype.ext (Prod.ext (hp_re.trans hre1) hp_w)
    · right
      exact Subtype.ext (Prod.ext (hp_re.trans hre2) hp_w)
  · rintro p (rfl | rfl)
    · refine ⟨rfl, hbd_sub ⟨hw_sub_D rfl, ?_⟩⟩
      rw [bd_cylinder]
      exact Or.inl ⟨w_j, rfl⟩
    · refine ⟨rfl, hbd_sub ⟨hw_sub_D rfl, ?_⟩⟩
      rw [bd_cylinder]
      exact Or.inr ⟨w_j, rfl⟩

/-! ## 2. Unpinched and Pinched Handle Splits -/

theorem isOpenDisc_of_isClosedDisc_closure {S : Type w} [TopologicalSpace S]
    (hS : IsClosedSurface S)
    {D : Set S} (hD_open : IsOpen D) (hCD : IsClosedDisc (closure D))
    (hout : ∀ x ∈ closure D \ D, x ∈ closure (closure D)ᶜ) :
    IsOpenDisc D := by
  have hDiff : closure D \ subBd (closure D) = D := by
    ext x
    constructor
    · rintro ⟨hx_cl, hx_not_bd⟩
      by_contra hxD
      exact hx_not_bd ⟨subset_closure hx_cl, compl_eq_univ_sdiff (closure D) ▸ hout x ⟨hx_cl, hxD⟩⟩
    · intro hxD
      refine ⟨subset_closure hxD, fun ⟨_, hx_out⟩ => ?_⟩
      obtain ⟨w, hwD, hwc⟩ := mem_closure_iff.mp hx_out D hD_open hxD
      exact hwc.2 (subset_closure hwD)
  exact hDiff ▸ (GM14.IsClosedDisc.isOpenDisc_diff_subBd hS hCD).1

/-- Forward map of `pinchCylHomeo`. -/
def pinchCylMap (δ₁ δ₂ : Circle → ℝ)
    (hδ₁_bd : ∀ z, 0 ≤ δ₁ z ∧ δ₁ z ≤ 1 / 4)
    (hδ₂_bd : ∀ z, 0 ≤ δ₂ z ∧ δ₂ z ≤ 1 / 4)
    (p : ClosedCylinder) :
    ↥{q : ClosedCylinder | 1 + δ₁ q.val.2 ≤ q.val.1 ∧ q.val.1 ≤ 2 - δ₂ q.val.2} :=
  have hr := p.property.1
  have h1 := hδ₁_bd p.val.2
  have h2 := hδ₂_bd p.val.2
  ⟨⟨((1 + δ₁ p.val.2) + (p.val.1 - 1) * (1 - δ₁ p.val.2 - δ₂ p.val.2), p.val.2),
    ⟨⟨by nlinarith [hr.1, hr.2, h1.1, h1.2, h2.1, h2.2],
      by nlinarith [hr.1, hr.2, h1.1, h1.2, h2.1, h2.2]⟩, mem_univ _⟩⟩,
   ⟨by dsimp; nlinarith [hr.1, hr.2, h1.1, h1.2, h2.1, h2.2],
    by dsimp; nlinarith [hr.1, hr.2, h1.1, h1.2, h2.1, h2.2]⟩⟩

/-- Homeomorphism between `ClosedCylinder` and the pinched cylinder
`{p : ClosedCylinder | 1 + δ₁ p.1.2 ≤ p.1.1 ∧ p.1.1 ≤ 2 - δ₂ p.1.2}`. -/
noncomputable def pinchCylHomeo {δ₁ δ₂ : Circle → ℝ}
    (hδ₁_cont : Continuous δ₁) (hδ₂_cont : Continuous δ₂)
    (hδ₁_bd : ∀ z, 0 ≤ δ₁ z ∧ δ₁ z ≤ 1 / 4)
    (hδ₂_bd : ∀ z, 0 ≤ δ₂ z ∧ δ₂ z ≤ 1 / 4) :
    ClosedCylinder ≃ₜ ↥{p : ClosedCylinder | 1 + δ₁ p.val.2 ≤ p.val.1 ∧
        p.val.1 ≤ 2 - δ₂ p.val.2} := by
  have : CompactSpace ClosedCylinder :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  let f := pinchCylMap δ₁ δ₂ hδ₁_bd hδ₂_bd
  have hf_cont : Continuous f := by
    unfold f pinchCylMap
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have h1 := Prod.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val hpq))
      have hz : p.val.2 = q.val.2 := h1.2
      have hpos : 0 < 1 - δ₁ p.val.2 - δ₂ p.val.2 := by
        linarith [(hδ₁_bd p.val.2).2, (hδ₂_bd p.val.2).2]
      have hr_eq : (1 + δ₁ p.val.2) + (p.val.1 - 1) * (1 - δ₁ p.val.2 - δ₂ p.val.2) =
          (1 + δ₁ p.val.2) + (q.val.1 - 1) * (1 - δ₁ p.val.2 - δ₂ p.val.2) := by
        have h1_fst := h1.1
        dsimp [f, pinchCylMap] at h1_fst
        rw [← hz] at h1_fst
        exact h1_fst
      have hr : p.val.1 = q.val.1 := by nlinarith
      exact Subtype.ext (Prod.ext hr hz)
    · rintro ⟨q, hq1, hq2⟩
      obtain ⟨h10, h14⟩ := hδ₁_bd q.val.2
      obtain ⟨h20, h24⟩ := hδ₂_bd q.val.2
      have hpos : 0 < 1 - δ₁ q.val.2 - δ₂ q.val.2 := by linarith
      let r : ℝ := 1 + (q.val.1 - (1 + δ₁ q.val.2)) / (1 - δ₁ q.val.2 - δ₂ q.val.2)
      have hr_mem : r ∈ Icc (1 : ℝ) 2 := by
        dsimp [r]
        constructor
        · have : 0 ≤ (q.val.1 - (1 + δ₁ q.val.2)) / (1 - δ₁ q.val.2 - δ₂ q.val.2) :=
            div_nonneg (by linarith) hpos.le
          linarith
        · have : (q.val.1 - (1 + δ₁ q.val.2)) / (1 - δ₁ q.val.2 - δ₂ q.val.2) ≤ 1 :=
            (div_le_one hpos).mpr (by linarith)
          linarith
      refine ⟨⟨(r, q.val.2), hr_mem, mem_univ _⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · dsimp [f, pinchCylMap, r]
        rw [add_sub_cancel_left, div_mul_cancel₀ _ hpos.ne']
        ring
      · rfl
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

@[simp]
theorem pinchCylHomeo_apply {δ₁ δ₂ : Circle → ℝ}
    (hδ₁_cont : Continuous δ₁) (hδ₂_cont : Continuous δ₂)
    (hδ₁_bd : ∀ z, 0 ≤ δ₁ z ∧ δ₁ z ≤ 1 / 4)
    (hδ₂_bd : ∀ z, 0 ≤ δ₂ z ∧ δ₂ z ≤ 1 / 4) (p : ClosedCylinder) :
    pinchCylHomeo hδ₁_cont hδ₂_cont hδ₁_bd hδ₂_bd p =
      pinchCylMap δ₁ δ₂ hδ₁_bd hδ₂_bd p := rfl

theorem pinchCylHomeo_cylEnd_one {δ₁ δ₂ : Circle → ℝ}
    (hδ₁_cont : Continuous δ₁) (hδ₂_cont : Continuous δ₂)
    (hδ₁_bd : ∀ z, 0 ≤ δ₁ z ∧ δ₁ z ≤ 1 / 4)
    (hδ₂_bd : ∀ z, 0 ≤ δ₂ z ∧ δ₂ z ≤ 1 / 4) (z : Circle) :
    ((pinchCylHomeo hδ₁_cont hδ₂_cont hδ₁_bd hδ₂_bd (cylEnd 1 (by norm_num) z)).val :
        ClosedCylinder).val =
      (1 + δ₁ z, z) := by
  rw [pinchCylHomeo_apply]
  ext <;> simp [pinchCylMap, cylEnd]

theorem pinchCylHomeo_cylEnd_two {δ₁ δ₂ : Circle → ℝ}
    (hδ₁_cont : Continuous δ₁) (hδ₂_cont : Continuous δ₂)
    (hδ₁_bd : ∀ z, 0 ≤ δ₁ z ∧ δ₁ z ≤ 1 / 4)
    (hδ₂_bd : ∀ z, 0 ≤ δ₂ z ∧ δ₂ z ≤ 1 / 4) (z : Circle) :
    ((pinchCylHomeo hδ₁_cont hδ₂_cont hδ₁_bd hδ₂_bd (cylEnd 2 (by norm_num) z)).val :
        ClosedCylinder).val =
      (2 - δ₂ z, z) := by
  rw [pinchCylHomeo_apply]
  ext
  · dsimp [pinchCylMap, cylEnd]
    ring
  · rfl

/-- If the closure of a region `r ∈ H.R` meets `subBd Λ` (where `Λ ∈ H.R` has `IsOArc (subBd Λ)`),
then `closure r` meets `H.V ∩ subBd Λ`. -/
theorem closure_region_inter_V_subBd_nonempty_of_inter_subBd_nonempty
    {S : Type w} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : Drawing S} {r Λ : Set S}
    (hr : r ∈ H.R) (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ))
    (hne : (closure r ∩ subBd Λ).Nonempty) :
    (closure r ∩ (H.V ∩ subBd Λ)).Nonempty := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨hC, hU, hV⟩ := interSet_subBd_isCircuit_and_U_eq hS hΛ hOArc
  obtain ⟨z, hzr, hz_bd⟩ := hne
  by_cases hzV : z ∈ H.V
  · exact ⟨z, hzr, hzV, hz_bd⟩
  · have hz_not_V : z ∉ (H.interSet (subBd Λ)).V := fun h => hzV (hV ▸ h).1
    obtain ⟨e, he, hze⟩ := (H.interSet (subBd Λ)).exists_edge_of_mem (hU.symm ▸ hz_bd) hz_not_V
    have he_pair : e ∈ H.E ∧ e ⊆ subBd Λ := by
      have h := he
      rwa [interSet_E H (subBd Λ)] at h
    have he_cl_r : e ⊆ closure r :=
      GM11.edge_subset_closure_of_incident hS he_pair.1 hr ⟨z, hze, hzr⟩
    have hcl_e_sub : closure e ⊆ closure r := isClosed_closure.closure_subset_iff.mpr he_cl_r
    obtain ⟨u, W, _, _, hCV, hCE⟩ := hC
    have he_W : e ∈ W.edges := by
      have h := he
      rwa [hCE] at h
    have hex_end : ∀ {a b : S} (W' : GraphWalk (H.interSet (subBd Λ)).toGraph a b),
        e ∈ W'.edges → ∃ w ∈ W'.support, w ∈ closure e := by
      intro a b W' hmem
      induction W' with
      | nil _ => simp [GraphWalk.edges] at hmem
      | @cons a y b e' hl rest ih =>
        rcases List.mem_cons.mp hmem with rfl | hmem
        · refine ⟨a, (GraphWalk.cons hl rest).start_mem_support, ?_⟩
          have ha_mem : a ∈ closure e ∩ (H.interSet (subBd Λ)).V := by
            rw [hl.2.2.2]
            exact mem_insert a {y}
          exact ha_mem.1
        · obtain ⟨w, hw1, hw2⟩ := ih hmem
          exact ⟨w, List.mem_cons_of_mem _ hw1, hw2⟩
    obtain ⟨w, hw_supp, hw_cl_e⟩ := hex_end W he_W
    have hw_V : w ∈ H.V ∩ subBd Λ := by
      rw [← hV, hCV]
      exact hw_supp
    exact ⟨w, hcl_e_sub hw_cl_e, hw_V⟩

/-- Pigeonhole principle for `3 ≤ φ` pairwise disjoint sets `L i` whose intersections with `K`
lie in a finite set `Z` of cardinality `≤ 2`. -/
theorem exists_disjoint_of_three_le {X : Type*} {φ : ℕ} (hφ : 3 ≤ φ)
    {K Z : Set X} (hZ_fin : Z.Finite) (hZ_card : Z.ncard ≤ 2)
    {L : Fin φ → Set X}
    (hL_disj : Pairwise (fun i j => Disjoint (L i) (L j)))
    (hKL_sub : ∀ i, K ∩ L i ⊆ Z) :
    ∃ i₀ : Fin φ, Disjoint K (L i₀) := by
  by_contra h
  have hne : ∀ i : Fin φ, (K ∩ L i).Nonempty := fun i =>
    Set.not_disjoint_iff_nonempty_inter.mp fun hd => h ⟨i, hd⟩
  let i0 : Fin φ := ⟨0, by omega⟩
  let i1 : Fin φ := ⟨1, by omega⟩
  let i2 : Fin φ := ⟨2, by omega⟩
  obtain ⟨x0, hx0⟩ := hne i0
  obtain ⟨x1, hx1⟩ := hne i1
  obtain ⟨x2, hx2⟩ := hne i2
  have h01 : x0 ≠ x1 := fun heq =>
    Set.disjoint_left.mp (hL_disj (fun h_eq => by
      have : (0 : ℕ) = 1 := congrArg Fin.val h_eq
      omega)) hx0.2 (heq ▸ hx1.2)
  have h02 : x0 ≠ x2 := fun heq =>
    Set.disjoint_left.mp (hL_disj (fun h_eq => by
      have : (0 : ℕ) = 2 := congrArg Fin.val h_eq
      omega)) hx0.2 (heq ▸ hx2.2)
  have h12 : x1 ≠ x2 := fun heq =>
    Set.disjoint_left.mp (hL_disj (fun h_eq => by
      have : (1 : ℕ) = 2 := congrArg Fin.val h_eq
      omega)) hx1.2 (heq ▸ hx2.2)
  have hsub : ({x0, x1, x2} : Set X) ⊆ Z := by
    rintro x (rfl | rfl | rfl)
    · exact hKL_sub i0 hx0
    · exact hKL_sub i1 hx1
    · exact hKL_sub i2 hx2
  have hcard3 : ({x0, x1, x2} : Set X).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02]),
      Set.ncard_pair h12]
  have hle := Set.ncard_le_ncard hsub hZ_fin
  omega

/-- Gluing map from `bd ↥ClosedCylinder` to `univ \ (Λ₁ ∪ Λ₂)` sending the `r = 1` boundary circle
to `subBd Λ₁` via `g₁` and the `r = 2` boundary circle to `subBd Λ₂` via `g₂`. -/
noncomputable def handleGlueMap {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (p : ↥(bd ↥ClosedCylinder)) : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) :=
  ⟨if p.val.val.1 ≤ 3 / 2 then (g₁ p.val.val.2).val else (g₂ p.val.val.2).val, by
    split_ifs with hp
    · have hmem : (g₁ p.val.val.2).val ∈ closure Λ₁ \ Λ₁ := by
        rw [← hΛ₁_open.frontier_eq, ← subBd_eq_frontier]
        exact (g₁ p.val.val.2).property
      refine ⟨mem_univ _, fun h => ?_⟩
      rcases h with h1 | h2
      · exact hmem.2 h1
      · exact Set.disjoint_left.mp hd hmem.1 (subset_closure h2)
    · have hmem : (g₂ p.val.val.2).val ∈ closure Λ₂ \ Λ₂ := by
        rw [← hΛ₂_open.frontier_eq, ← subBd_eq_frontier]
        exact (g₂ p.val.val.2).property
      refine ⟨mem_univ _, fun h => ?_⟩
      rcases h with h1 | h2
      · exact Set.disjoint_left.mp hd (subset_closure h1) hmem.1
      · exact hmem.2 h2⟩

theorem handleGlueMap_fst_eq_one_or_two (p : ↥(bd ↥ClosedCylinder)) :
    p.val.val.1 = 1 ∨ p.val.val.1 = 2 := by
  obtain ⟨q, hq⟩ := p
  rw [bd_cylinder] at hq
  rcases hq with ⟨z, hz⟩ | ⟨z, hz⟩
  · left
    exact (congrArg (fun x : ClosedCylinder => x.val.1) hz).symm
  · right
    exact (congrArg (fun x : ClosedCylinder => x.val.1) hz).symm

@[simp]
theorem handleGlueMap_cylEnd_one {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂)) (z : Circle) :
    (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
      ⟨cylEnd 1 (by norm_num) z, by rw [bd_cylinder]; exact .inl ⟨z, rfl⟩⟩).val = (g₁ z).val := by
  dsimp [handleGlueMap, cylEnd]
  have hle : (1 : ℝ) ≤ 3 / 2 := by norm_num
  simp only [hle, ↓reduceIte]

@[simp]
theorem handleGlueMap_cylEnd_two {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂)) (z : Circle) :
    (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
      ⟨cylEnd 2 (by norm_num) z, by rw [bd_cylinder]; exact .inr ⟨z, rfl⟩⟩).val = (g₂ z).val := by
  dsimp [handleGlueMap, cylEnd]
  have hnot : ¬ ((2 : ℝ) ≤ 3 / 2) := by norm_num
  simp only [hnot, ↓reduceIte]

theorem continuous_handleGlueMap {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂)) :
    Continuous (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂) := by
  refine Continuous.subtype_mk ?_ _
  rw [← continuousOn_univ]
  let A₁ : Set ↥(bd ↥ClosedCylinder) := {p | p.val.val.1 ≤ 3 / 2}
  let A₂ : Set ↥(bd ↥ClosedCylinder) := {p | 3 / 2 ≤ p.val.val.1}
  have hA₁_cl : IsClosed A₁ :=
    isClosed_le (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
        continuous_const
  have hA₂_cl : IsClosed A₂ :=
    isClosed_le continuous_const (continuous_fst.comp (continuous_subtypeVal.comp
        continuous_subtypeVal))
  have hunion : A₁ ∪ A₂ = univ := by
    ext p
    exact ⟨fun _ => mem_univ _, fun _ => le_total p.val.val.1 (3 / 2)⟩
  rw [← hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA₁_cl hA₂_cl
  · refine (continuous_subtypeVal.comp (g₁.continuous.comp
      (continuous_snd.comp (continuous_subtypeVal.comp
          continuous_subtypeVal)))).continuousOn.congr ?_
    intro p hp
    have hp' : p.val.val.1 ≤ 3 / 2 := hp
    simp only [hp', ↓reduceIte]
    rfl
  · refine (continuous_subtypeVal.comp (g₂.continuous.comp
      (continuous_snd.comp (continuous_subtypeVal.comp
          continuous_subtypeVal)))).continuousOn.congr ?_
    intro p hp
    have hp_not : ¬ p.val.val.1 ≤ 3 / 2 := by
      rcases handleGlueMap_fst_eq_one_or_two p with h1 | h2 <;> linarith [ show (3 / 2 : ℝ) ≤
          p.val.val.1 from hp ]
    simp only [hp_not, ↓reduceIte]
    rfl

theorem injective_handleGlueMap {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂)) :
    Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂) := by
  have hsub₁ : subBd Λ₁ ⊆ closure Λ₁ := by
    rw [subBd_eq_frontier, hΛ₁_open.frontier_eq]
    exact sdiff_subset
  have hsub₂ : subBd Λ₂ ⊆ closure Λ₂ := by
    rw [subBd_eq_frontier, hΛ₂_open.frontier_eq]
    exact sdiff_subset
  intro p q hpq
  have hval := congrArg Subtype.val hpq
  dsimp [handleGlueMap] at hval
  by_cases hp1 : p.val.val.1 ≤ 3 / 2 <;> by_cases hq1 : q.val.val.1 ≤ 3 / 2
  · simp only [hp1, hq1, ↓reduceIte] at hval
    have hz : p.val.val.2 = q.val.val.2 := g₁.injective (Subtype.ext hval)
    have hr_p : p.val.val.1 = 1 := by
      rcases handleGlueMap_fst_eq_one_or_two p with h | h <;> linarith
    have hr_q : q.val.val.1 = 1 := by
      rcases handleGlueMap_fst_eq_one_or_two q with h | h <;> linarith
    exact Subtype.ext (Subtype.ext (Prod.ext (hr_p.trans hr_q.symm) hz))
  · simp only [hp1, hq1, ↓reduceIte] at hval
    exfalso
    exact Set.disjoint_left.mp hd (hsub₁ (g₁ p.val.val.2).property) (hval.symm ▸ hsub₂
        (g₂ q.val.val.2).property)
  · simp only [hp1, hq1, ↓reduceIte] at hval
    exfalso
    exact Set.disjoint_left.mp hd (hval ▸ hsub₁ (g₁ q.val.val.2).property) (hsub₂
        (g₂ p.val.val.2).property)
  · simp only [hp1, hq1, ↓reduceIte] at hval
    have hz : p.val.val.2 = q.val.val.2 := g₂.injective (Subtype.ext hval)
    have hr_p : p.val.val.1 = 2 := by
      rcases handleGlueMap_fst_eq_one_or_two p with h | h <;> linarith
    have hr_q : q.val.val.1 = 2 := by
      rcases handleGlueMap_fst_eq_one_or_two q with h | h <;> linarith
    exact Subtype.ext (Subtype.ext (Prod.ext (hr_p.trans hr_q.symm) hz))

@[nolint unusedArguments] theorem range_handleGlueMap {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S]
    (hS : IsClosedSurface S) {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hout₁ : ∀ x ∈ closure Λ₁ \ Λ₁, x ∈ closure (closure Λ₁)ᶜ)
    (hout₂ : ∀ x ∈ closure Λ₂ \ Λ₂, x ∈ closure (closure Λ₂)ᶜ)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂)) :
    range (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂) =
      bd ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) := by
  obtain ⟨_, _, hbd_eq⟩ :=
    compl_two_open_isSurface hS hΛ₁_open hΛ₂_open hOArc₁ hOArc₂ hout₁ hout₂ hd
  rw [hbd_eq]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    change (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂ p).val ∈ subBd Λ₁ ∪ subBd Λ₂
    dsimp [handleGlueMap]
    split_ifs
    · exact .inl (g₁ p.val.val.2).property
    · exact .inr (g₂ p.val.val.2).property
  · intro hx
    rcases hx with hx1 | hx2
    · let z := g₁.symm ⟨x.val, hx1⟩
      refine ⟨⟨cylEnd 1 (by norm_num) z, by rw [bd_cylinder]; exact .inl ⟨z, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      rw [handleGlueMap_cylEnd_one]
      exact congrArg Subtype.val (g₁.apply_symm_apply ⟨x.val, hx1⟩)
    · let z := g₂.symm ⟨x.val, hx2⟩
      refine ⟨⟨cylEnd 2 (by norm_num) z, by rw [bd_cylinder]; exact .inr ⟨z, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      rw [handleGlueMap_cylEnd_two]
      exact congrArg Subtype.val (g₂.apply_symm_apply ⟨x.val, hx2⟩)

/-- Radial line `{p : ClosedCylinder | p.1.2 = z}` in `ClosedCylinder` from `cylEnd 1 m1 z` to
`cylEnd 2 m2 z`. -/
theorem isLineWithEnds_cylRadial (z : Circle) :
    IsLineWithEnds {p : ClosedCylinder | p.val.2 = z}
      (cylEnd 1 (by norm_num) z) (cylEnd 2 (by norm_num) z) := by
  let f : unitInterval → ↥{p : ClosedCylinder | p.val.2 = z} := fun t =>
    ⟨⟨(1 + (t : ℝ), z), ⟨⟨by linarith [t.property.1], by linarith [t.property.2]⟩, mem_univ _⟩⟩,
        rfl⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  have hf_bij : Function.Bijective f := by
    refine ⟨fun t₁ t₂ h => ?_, fun ⟨p, hp⟩ => ?_⟩
    · have h1 := Prod.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val h))
      exact Subtype.ext (by dsimp [f] at h1; linarith [h1.1])
    · refine ⟨⟨p.val.1 - 1, ⟨by linarith [p.property.1.1], by linarith [p.property.1.2]⟩⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · dsimp [f]; ring
      · exact hp.symm
  let e : unitInterval ≃ₜ ↥{p : ClosedCylinder | p.val.2 = z} :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  refine ⟨e, ?_, ?_⟩
  · change (f 0).val = cylEnd 1 (by norm_num) z
    ext <;> simp [f, cylEnd]
  · change (f 1).val = cylEnd 2 (by norm_num) z
    ext
    · dsimp [f, cylEnd]; norm_num
    · rfl

/-- The unpinched handle split on `GluedSpace hb_inj`, where `S₁ = range (GluedSpace.inl hb_inj)`
and `S₂ = range (GluedSpace.inr hb_inj)`. -/
theorem isCappedSplit_handle_unpinched {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hΛ₁ : IsOpenDisc Λ₁) (hΛ₂ : IsOpenDisc Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hout₁ : ∀ x ∈ closure Λ₁ \ Λ₁, x ∈ closure (closure Λ₁)ᶜ)
    (hout₂ : ∀ x ∈ closure Λ₂ \ Λ₂, x ∈ closure (closure Λ₂)ᶜ)
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (hb_inj : Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂)) :
    let S' := GluedSpace hb_inj
    let S₁ : Set S' := range (GluedSpace.inl hb_inj)
    let S₂ : Set S' := range (GluedSpace.inr hb_inj)
    ∃ (C_unp : Fin 2 → Set S') (ι_unp : ↥S₁ → S),
      IsClosedSurface S' ∧ ConnectedSpace S' ∧ IsObtainedByAddingHandle S S' ∧
      GM12.IsCappedSplit C_unp S₁ S₂ ι_unp ![Λ₁, Λ₂] ∧
      C_unp 0 = GluedSpace.inr hb_inj '' range (cylEnd 1 (by norm_num)) ∧
      C_unp 1 = GluedSpace.inr hb_inj '' range (cylEnd 2 (by norm_num)) ∧
      S₁ ∩ S₂ = GluedSpace.inl hb_inj '' (Subtype.val ⁻¹' (subBd Λ₁ ∪ subBd Λ₂)) ∧
      (∀ y : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S), ι_unp ⟨GluedSpace.inl hb_inj y, ⟨y, rfl⟩⟩ = y.val) := by
  have : CompactSpace S := hS.1
  have hX_closed : IsClosed (univ \ (Λ₁ ∪ Λ₂) : Set S) :=
    isClosed_univ.sdiff (hΛ₁_open.union hΛ₂_open)
  have : CompactSpace ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) :=
    isCompact_iff_compactSpace.mp hX_closed.isCompact
  have : CompactSpace ClosedCylinder :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  let b := handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have hb_cont := continuous_handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have hb_range := range_handleGlueMap hS hΛ₁_open hΛ₂_open hOArc₁ hOArc₂ hout₁ hout₂ hd g₁ g₂
  have : T2Space (GluedSpace hb_inj) :=
    GluedSpace.t2Space (isClosed_bd ↥ClosedCylinder) hb_cont hb_inj
  obtain ⟨hS', hConn', hHandle, hS₁_surf, hS₂_surf, hU_eq, h1_bd, h2_bd⟩ :=
    isClosedSurface_of_handle_glue hS hΛ₁ hΛ₂ hd hOArc₁ hOArc₂ hout₁ hout₂ hb_cont hb_inj hb_range
  obtain ⟨_, _, hX_bd⟩ :=
    compl_two_open_isSurface hS hΛ₁_open hΛ₂_open hOArc₁ hOArc₂ hout₁ hout₂ hd
  let S' := GluedSpace hb_inj
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  have m1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have m2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  let C_unp : Fin 2 → Set S' :=
    ![GluedSpace.inr hb_inj '' range (cylEnd 1 m1),
      GluedSpace.inr hb_inj '' range (cylEnd 2 m2)]
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  let e₁ : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) ≃ₜ ↥S₁ := hinl_emb.isEmbedding.toHomeomorph
  let ι_unp : ↥S₁ → S := Subtype.val ∘ e₁.symm
  have hι_emb : IsEmbedding ι_unp :=
    hX_closed.isClosedEmbedding_subtypeVal.isEmbedding.comp e₁.symm.isEmbedding
  have hι_inl : ∀ y : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S),
      ι_unp ⟨GluedSpace.inl hb_inj y, ⟨y, rfl⟩⟩ = y.val := by
    intro y
    change (e₁.symm (e₁ y)).val = y.val
    rw [e₁.symm_apply_apply]
  have hι_range : range ι_unp = univ \ (Λ₁ ∪ Λ₂) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e₁.symm z).property
    · intro hx
      exact ⟨⟨GluedSpace.inl hb_inj ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩, hι_inl ⟨x, hx⟩⟩
  have hC0_inl : C_unp 0 = GluedSpace.inl hb_inj '' (Subtype.val ⁻¹' subBd Λ₁) := by
    change GluedSpace.inr hb_inj '' range (cylEnd 1 m1) = _
    ext p
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      have hmem : cylEnd 1 m1 z ∈ bd ↥ClosedCylinder := by
        rw [bd_cylinder]
        exact .inl ⟨z, rfl⟩
      refine ⟨b ⟨cylEnd 1 m1 z, hmem⟩, ?_, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hmem, rfl⟩⟩
      change (b ⟨cylEnd 1 m1 z, hmem⟩).val ∈ subBd Λ₁
      rw [handleGlueMap_cylEnd_one]
      exact (g₁ z).property
    · rintro ⟨y, hy, rfl⟩
      let z := g₁.symm ⟨y.val, hy⟩
      have hmem : cylEnd 1 m1 z ∈ bd ↥ClosedCylinder := by
        rw [bd_cylinder]
        exact .inl ⟨z, rfl⟩
      have hby : y = b ⟨cylEnd 1 m1 z, hmem⟩ := by
        apply Subtype.ext
        rw [handleGlueMap_cylEnd_one]
        exact (congrArg Subtype.val (g₁.apply_symm_apply ⟨y.val, hy⟩)).symm
      exact ⟨cylEnd 1 m1 z, ⟨z, rfl⟩, ((GluedSpace.inl_eq_inr hb_inj).mpr ⟨hmem, hby⟩).symm⟩
  have hC1_inl : C_unp 1 = GluedSpace.inl hb_inj '' (Subtype.val ⁻¹' subBd Λ₂) := by
    change GluedSpace.inr hb_inj '' range (cylEnd 2 m2) = _
    ext p
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      have hmem : cylEnd 2 m2 z ∈ bd ↥ClosedCylinder := by
        rw [bd_cylinder]
        exact .inr ⟨z, rfl⟩
      refine ⟨b ⟨cylEnd 2 m2 z, hmem⟩, ?_, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hmem, rfl⟩⟩
      change (b ⟨cylEnd 2 m2 z, hmem⟩).val ∈ subBd Λ₂
      rw [handleGlueMap_cylEnd_two]
      exact (g₂ z).property
    · rintro ⟨y, hy, rfl⟩
      let z := g₂.symm ⟨y.val, hy⟩
      have hmem : cylEnd 2 m2 z ∈ bd ↥ClosedCylinder := by
        rw [bd_cylinder]
        exact .inr ⟨z, rfl⟩
      have hby : y = b ⟨cylEnd 2 m2 z, hmem⟩ := by
        apply Subtype.ext
        rw [handleGlueMap_cylEnd_two]
        exact (congrArg Subtype.val (g₂.apply_symm_apply ⟨y.val, hy⟩)).symm
      exact ⟨cylEnd 2 m2 z, ⟨z, rfl⟩, ((GluedSpace.inl_eq_inr hb_inj).mpr ⟨hmem, hby⟩).symm⟩
  have hiUnion2 : ∀ {α : Type w} (f : Fin 2 → Set α), (⋃ i : Fin 2, f i) = f 0 ∪ f 1 := by
    intro α f
    ext x
    simp [Fin.exists_fin_two]
  have hCu_eq : (⋃ i : Fin 2, C_unp i) = S₁ ∩ S₂ := by
    rw [hiUnion2 C_unp, GluedSpace.range_inl_inter_range_inr_eq_inr hb_inj,
      congrArg (GluedSpace.inr hb_inj '' ·) bd_cylinder, image_union]
    rfl
  have hS12_inl : S₁ ∩ S₂ = GluedSpace.inl hb_inj '' (Subtype.val ⁻¹' (subBd Λ₁ ∪ subBd Λ₂)) := by
    rw [GluedSpace.range_inl_inter_range_inr hb_inj, hb_range, hX_bd]
  refine ⟨C_unp, ι_unp, hS', hConn', hHandle, ?_, rfl, rfl, hS12_inl, hι_inl⟩
  refine
    { surface := ⟨hS', hConn'⟩
      isOArc := ?_
      disjoint := ?_
      manifold₁ := hS₁_surf
      manifold₂ := hS₂_surf
      union := hU_eq
      inter := hCu_eq.symm
      bd₁ := h1_bd.symm.trans hCu_eq.symm
      bd₂ := h2_bd.symm.trans hCu_eq.symm
      surface_hat := hS
      isEmbedding := hι_emb
      isOpenDisc := fun i => by fin_cases i <;> [exact hΛ₁; exact hΛ₂]
      bounds := ?_
      disjoint_D := fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hd.mono subset_closure subset_closure
        · exact hd.symm.mono subset_closure subset_closure
        · exact (hij rfl).elim
      compl := ?_ }
  · intro i
    fin_cases i
    · exact isOArc_image hinr_emb.isEmbedding ⟨(isEmbedding_cylEnd 1 m1).toHomeomorph⟩
    · exact isOArc_image hinr_emb.isEmbedding ⟨(isEmbedding_cylEnd 2 m2).toHomeomorph⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨z₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, rfl⟩, he⟩
      have h1 := GluedSpace.inr_injective hb_inj he
      have h2 : (2 : ℝ) = 1 := congrArg (fun p : ClosedCylinder => p.val.1) h1
      norm_num at h2
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨z₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, rfl⟩, he⟩
      have h1 := GluedSpace.inr_injective hb_inj he
      have h2 : (1 : ℝ) = 2 := congrArg (fun p : ClosedCylinder => p.val.1) h1
      norm_num at h2
    · exact (hij rfl).elim
  · intro i
    fin_cases i
    · change subBd Λ₁ = ι_unp '' (Subtype.val ⁻¹' (C_unp 0))
      rw [hC0_inl]
      ext x
      constructor
      · intro hx
        have hx_mem : x ∈ univ \ (Λ₁ ∪ Λ₂) := by
          have hmem : x ∈ closure Λ₁ \ Λ₁ := by
            rw [← hΛ₁_open.frontier_eq, ← subBd_eq_frontier]
            exact hx
          refine ⟨mem_univ _, fun h => ?_⟩
          rcases h with h1 | h2
          · exact hmem.2 h1
          · exact Set.disjoint_left.mp hd hmem.1 (subset_closure h2)
        refine ⟨⟨GluedSpace.inl hb_inj ⟨x, hx_mem⟩, ⟨⟨x, hx_mem⟩, rfl⟩⟩, ?_, hι_inl ⟨x, hx_mem⟩⟩
        exact ⟨⟨x, hx_mem⟩, hx, rfl⟩
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, ⟨y', hy', he⟩, rfl⟩
        have hyy' : y = y' := GluedSpace.inl_injective hb_inj he.symm
        subst hyy'
        rw [hι_inl y]
        exact hy'
    · change subBd Λ₂ = ι_unp '' (Subtype.val ⁻¹' (C_unp 1))
      rw [hC1_inl]
      ext x
      constructor
      · intro hx
        have hx_mem : x ∈ univ \ (Λ₁ ∪ Λ₂) := by
          have hmem : x ∈ closure Λ₂ \ Λ₂ := by
            rw [← hΛ₂_open.frontier_eq, ← subBd_eq_frontier]
            exact hx
          refine ⟨mem_univ _, fun h => ?_⟩
          rcases h with h1 | h2
          · exact Set.disjoint_left.mp hd (subset_closure h1) hmem.1
          · exact hmem.2 h2
        refine ⟨⟨GluedSpace.inl hb_inj ⟨x, hx_mem⟩, ⟨⟨x, hx_mem⟩, rfl⟩⟩, ?_, hι_inl ⟨x, hx_mem⟩⟩
        exact ⟨⟨x, hx_mem⟩, hx, rfl⟩
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, ⟨y', hy', he⟩, rfl⟩
        have hyy' : y = y' := GluedSpace.inl_injective hb_inj he.symm
        subst hyy'
        rw [hι_inl y]
        exact hy'
  · rw [hiUnion2 ![Λ₁, Λ₂], hι_range]
    ext x
    simp only [mem_compl_iff, mem_sdiff, mem_univ, mem_union, true_and, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    tauto

/-- Map from `GluedSpace hb_inj` to `S` that equals the inclusion on `S₁` and maps the two halves
of `ClosedCylinder` via `cMap₁` and `cMap₂`. -/
noncomputable def handlePinchRetract {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (hb_inj : Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂))
    (cMap₁ cMap₂ : ℝ × Circle → S)
    (hcMap₁_zero : ∀ z : Circle, cMap₁ (0, z) = (g₁ z).val)
    (hcMap₂_zero : ∀ z : Circle, cMap₂ (0, z) = (g₂ z).val) :
    GluedSpace hb_inj → S :=
  Quotient.lift
    (fun a => match a with
      | .inl x => x.val
      | .inr q =>
        if q.down.val.1 ≤ 3 / 2 then cMap₁ (q.down.val.1 - 1, q.down.val.2)
        else cMap₂ (2 - q.down.val.1, q.down.val.2))
    (by
      have hagree : ∀ z : ↥(bd ↥ClosedCylinder),
          (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂ z).val =
            if z.val.val.1 ≤ 3 / 2 then cMap₁ (z.val.val.1 - 1, z.val.val.2)
            else cMap₂ (2 - z.val.val.1, z.val.val.2) := by
        intro z
        rcases handleGlueMap_fst_eq_one_or_two z with h1 | h2
        · have hle : (1 : ℝ) ≤ 3 / 2 := by norm_num
          change (if z.val.val.1 ≤ 3 / 2 then (g₁ z.val.val.2).val else (g₂ z.val.val.2).val) = _
          simp only [h1, hle, ↓reduceIte, sub_self, hcMap₁_zero]
        · have hnot : ¬ ((2 : ℝ) ≤ 3 / 2) := by norm_num
          change (if z.val.val.1 ≤ 3 / 2 then (g₁ z.val.val.2).val else (g₂ z.val.val.2).val) = _
          simp only [h2, hnot, ↓reduceIte, sub_self, hcMap₂_zero]
      rintro a a' (rfl | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
      · rfl
      · exact hagree z
      · exact (hagree z).symm)

@[simp]
theorem handlePinchRetract_inl {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (hb_inj : Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂))
    (cMap₁ cMap₂ : ℝ × Circle → S)
    (hcMap₁_zero : ∀ z : Circle, cMap₁ (0, z) = (g₁ z).val)
    (hcMap₂_zero : ∀ z : Circle, cMap₂ (0, z) = (g₂ z).val)
    (x : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S)) :
    handlePinchRetract hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj cMap₁ cMap₂
      hcMap₁_zero hcMap₂_zero (GluedSpace.inl hb_inj x) = x.val := rfl

theorem handlePinchRetract_inr_one {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (hb_inj : Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂))
    (cMap₁ cMap₂ : ℝ × Circle → S)
    (hcMap₁_zero : ∀ z : Circle, cMap₁ (0, z) = (g₁ z).val)
    (hcMap₂_zero : ∀ z : Circle, cMap₂ (0, z) = (g₂ z).val)
    (q : ClosedCylinder) (hq : q.val.1 ≤ 3 / 2) :
    handlePinchRetract hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj cMap₁ cMap₂
      hcMap₁_zero hcMap₂_zero (GluedSpace.inr hb_inj q) = cMap₁ (q.val.1 - 1, q.val.2) := by
  change (if q.val.1 ≤
      3 / 2 then cMap₁ (q.val.1 - 1, q.val.2) else cMap₂ (2 - q.val.1, q.val.2)) = _
  simp only [hq, ↓reduceIte]

theorem handlePinchRetract_inr_two {S : Type w} [TopologicalSpace S] {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (hb_inj : Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂))
    (cMap₁ cMap₂ : ℝ × Circle → S)
    (hcMap₁_zero : ∀ z : Circle, cMap₁ (0, z) = (g₁ z).val)
    (hcMap₂_zero : ∀ z : Circle, cMap₂ (0, z) = (g₂ z).val)
    (q : ClosedCylinder) (hq : ¬ q.val.1 ≤ 3 / 2) :
    handlePinchRetract hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj cMap₁ cMap₂
      hcMap₁_zero hcMap₂_zero (GluedSpace.inr hb_inj q) = cMap₂ (2 - q.val.1, q.val.2) := by
  change (if q.val.1 ≤
      3 / 2 then cMap₁ (q.val.1 - 1, q.val.2) else cMap₂ (2 - q.val.1, q.val.2)) = _
  simp only [hq, ↓reduceIte]

end PaperLib.GraphMinor.GM15
end
