/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S6Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S7Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8Proved

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Menger.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscArcs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PasteCuff
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ArcDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.MarkCross
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ReplaceDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CutArcPaint
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionBoundary

/-!
# Graph Minors XVII: proved deductions of Section9

The portrayal deductions use the existing painting proofs. The definitions and
independent geometric lemmas are imported from `Section9`.
-/

public section

namespace PaperLib.GraphMinor.GM17

open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph

universe u v

local notation "𝕀" => unitInterval

/-! ## 1. Internal Cell Connectivity: (9.1) (Page 183) -/

private theorem norm_convex_combo_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (u : ℝ) :
    ‖(1 - (u : ℂ)) * z + (u : ℂ) * w‖ ^ 2 + u * (1 - u) * ‖z - w‖ ^ 2 = 1 := by
  have h1 : ∀ a : ℂ, ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := fun a => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← h1 z, hz, one_pow]
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← h1 w, hw, one_pow]
  rw [h1, h1]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (1 - u) * hz2 + u * hw2

theorem exists_chord_in_closedDisc {S : Type*} [TopologicalSpace S] [T2Space S]
    {D : Set S} (hD : IsClosedDisc D) {s t : S} (hs : s ∈ discBd D) (ht : t ∈ discBd D)
    (hst : s ≠ t) :
    ∃ F : Set S, F ⊆ D ∧ IsLineWithEnds F s t ∧ F ∩ discBd D = {s, t} ∧
      IsConnected (F \ {t}) := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  have hs_D : s ∈ D := discBd_subset D hs
  have ht_D : t ∈ D := discBd_subset D ht
  have hzs : h s ∈ sphere (0 : ℂ) 1 := by rw [← c.bd]; exact mem_image_of_mem h hs
  have hzt : h t ∈ sphere (0 : ℂ) 1 := by rw [← c.bd]; exact mem_image_of_mem h ht
  have hzs_norm : ‖h s‖ = 1 := mem_sphere_zero_iff_norm.mp hzs
  have hzt_norm : ‖h t‖ = 1 := mem_sphere_zero_iff_norm.mp hzt
  have hz_ne : h s ≠ h t := fun hEq => hst (c.gh.injOn hs_D ht_D hEq)
  let ℓ : 𝕀 → ℂ := fun u => (1 - (u : ℝ) : ℂ) * h s + (u : ℝ) * h t
  have hℓ_cont : Continuous ℓ :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtypeVal)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)
  have hℓ_ball : ∀ u : 𝕀, ℓ u ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff]
    have hid := norm_convex_combo_eq hzs_norm hzt_norm (u : ℝ)
    have hnonneg : 0 ≤ (u : ℝ) * (1 - (u : ℝ)) * ‖h s - h t‖ ^ 2 :=
      mul_nonneg (mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)) (sq_nonneg _)
    have hsq : ‖ℓ u‖ ^ 2 ≤ 1 ^ 2 := by dsimp [ℓ]; linarith
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hℓ_sphere : ∀ u : 𝕀, ℓ u ∈ sphere (0 : ℂ) 1 → u = 0 ∨ u = 1 := fun u hu => by
    have hn : ‖ℓ u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hid := norm_convex_combo_eq hzs_norm hzt_norm (u : ℝ)
    change ‖ℓ u‖ ^ 2 + (u : ℝ) * (1 - (u : ℝ)) * ‖h s - h t‖ ^ 2 = 1 at hid
    rw [hn, one_pow] at hid
    have hdiff_ne : ‖h s - h t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hmul : (u : ℝ) * (1 - (u : ℝ)) = 0 := by
      have h0 : (u : ℝ) * (1 - (u : ℝ)) * ‖h s - h t‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hdiff_ne)
    rcases mul_eq_zero.mp hmul with hu0 | hu1
    · exact Or.inl (Subtype.ext hu0)
    · have h1 : (u : ℝ) = 1 := by linarith
      exact Or.inr (Subtype.ext h1)
  have hℓ_inj : Function.Injective ℓ := fun u₁ u₂ hEq => by
    have hsub : ((u₁ : ℝ) - (u₂ : ℝ) : ℂ) * (h t - h s) = 0 := by
      calc ((u₁ : ℝ) - (u₂ : ℝ) : ℂ) * (h t - h s)
        _ = ℓ u₁ - ℓ u₂ := by dsimp [ℓ]; ring
        _ = 0 := sub_eq_zero.mpr hEq
    have hdiff : h t - h s ≠ 0 := sub_ne_zero.mpr hz_ne.symm
    have hu : ((u₁ : ℝ) - (u₂ : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hsub).resolve_right hdiff
    have hu' : (u₁ : ℝ) - (u₂ : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by simpa using hu)
    exact Subtype.ext (sub_eq_zero.mp hu')
  let φ : 𝕀 → S := fun u => g (ℓ u)
  have hφ_cont : Continuous φ := c.gc.comp_continuous hℓ_cont hℓ_ball
  have hφ_inj : Function.Injective φ := fun u₁ u₂ hEq =>
    hℓ_inj (c.injOn (hℓ_ball u₁) (hℓ_ball u₂) hEq)
  have hφ0 : φ 0 = s := by
    change g (ℓ 0) = s
    simp only [ℓ, Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact c.gh hs_D
  have hφ1 : φ 1 = t := by
    change g (ℓ 1) = t
    simp only [ℓ, Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add]
    exact c.gh ht_D
  set F := range φ
  have hF_sub : F ⊆ D := by
    rintro _ ⟨u, rfl⟩
    exact c.gm (hℓ_ball u)
  let ev : 𝕀 ≃ₜ F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective φ hφ_inj)
      hφ_cont.rangeFactorization
  have hF_line : IsLineWithEnds F s t := ⟨ev, hφ0, hφ1⟩
  have hF_bd : F ∩ discBd D = {s, t} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, rfl⟩, hbd⟩
      have hlu_sphere : ℓ u ∈ sphere (0 : ℂ) 1 := by
        rw [← c.bd, ← c.hg (hℓ_ball u)]
        exact mem_image_of_mem h hbd
      rcases hℓ_sphere u hlu_sphere with rfl | rfl
      · exact Or.inl hφ0
      · exact Or.inr hφ1
    · rintro x (rfl | rfl)
      · exact ⟨⟨0, hφ0⟩, hs⟩
      · exact ⟨⟨1, hφ1⟩, ht⟩
  have hF_conn : IsConnected (F \ {t}) := by
    have hEq : F \ {t} = φ '' {u : 𝕀 | (u : ℝ) < 1} := by
      ext x
      simp only [F, mem_sdiff, mem_range, mem_singleton_iff, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u, rfl⟩, hne⟩
        have hu1 : u ≠ 1 := fun h => hne (h ▸ hφ1)
        exact ⟨u, lt_of_le_of_ne u.property.2 (Subtype.ext_iff.not.mp hu1), rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨u, rfl⟩, fun hEq => ?_⟩
        have hu1 : u = 1 := hφ_inj (hEq.trans hφ1.symm)
        exact hu.ne (congrArg Subtype.val hu1)
    rw [hEq]
    have hpre : IsConnected {u : 𝕀 | (u : ℝ) < 1} := by
      refine ⟨⟨0, by simp⟩, ?_⟩
      exact isPreconnected_iff_preconnectedSpace.mpr (Subtype.preconnectedSpace (by
        have hconv : Convex ℝ (Ico (0 : ℝ) 1) := convex_Ico 0 1
        have hEq2 : {u : 𝕀 | (u : ℝ) < 1} = Subtype.val ⁻¹' Ico (0 : ℝ) 1 := by
          ext u; simp [u.property.1]
        rw [hEq2]
        exact (IsInducing.subtypeVal.isPreconnected_image.mp (by
          rw [Subtype.image_preimage_coe]
          have hinter : (Icc (0 : ℝ) 1) ∩ Ico 0 1 = Ico 0 1 :=
            inter_eq_right.mpr Ico_subset_Icc_self
          rw [hinter]
          exact hconv.isPreconnected))))
    exact hpre.image φ hφ_cont.continuousOn
  exact ⟨F, hF_sub, hF_line, hF_bd, hF_conn⟩

private theorem exists_two_discs_touching_at_point {S : Type*} [TopologicalSpace S] [T2Space S]
    {D : Set S} (hD : IsClosedDisc D) {n₁ n₂ n₃ : S}
    (hn₁ : n₁ ∈ discBd D) (hn₂ : n₂ ∈ discBd D) (hn₃ : n₃ ∈ discBd D)
    (h12 : n₁ ≠ n₂) (h13 : n₁ ≠ n₃) (h23 : n₂ ≠ n₃) :
    ∃ Δ₁ Δ₂ : Set S, IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧
      Δ₁ ⊆ D ∧ Δ₂ ⊆ D ∧
      n₁ ∈ Δ₁ ∧ n₃ ∈ Δ₁ ∧ n₂ ∉ Δ₁ ∧
      n₂ ∈ Δ₂ ∧ n₃ ∈ Δ₂ ∧ n₁ ∉ Δ₂ ∧
      Δ₁ ∩ Δ₂ = {n₃} := by
  obtain ⟨F₁, hF₁_sub, hF₁_line, hF₁_bd, hF₁_conn⟩ :=
    exists_chord_in_closedDisc hD hn₁ hn₃ h13
  obtain ⟨A₁, A₂, E₁, E₂, -, -, hE₁_disc, hE₂_disc, hE_union, hE_inter, hE₁_bd, hE₂_bd, -⟩ :=
    disc_iArc D F₁ n₁ n₃ hD hF₁_sub h13 hF₁_line hF₁_bd
  have hn₁_F₁ : n₁ ∈ F₁ := by
    have : n₁ ∈ F₁ ∩ discBd D := by rw [hF₁_bd]; exact Or.inl rfl
    exact this.1
  have hn₃_F₁ : n₃ ∈ F₁ := by
    have : n₃ ∈ F₁ ∩ discBd D := by rw [hF₁_bd]; exact Or.inr rfl
    exact this.1
  have hn₂_not_F₁ : n₂ ∉ F₁ := by
    intro hmem
    have : n₂ ∈ F₁ ∩ discBd D := ⟨hmem, hn₂⟩
    rw [hF₁_bd] at this
    rcases this with hEq | hEq
    · exact h12 hEq.symm
    · exact h23 hEq
  have hn₂_D : n₂ ∈ E₁ ∪ E₂ := hE_union.symm ▸ discBd_subset D hn₂
  have hhalf : ∃ Δ₁ D' : Set S, IsClosedDisc Δ₁ ∧ IsClosedDisc D' ∧
      Δ₁ ⊆ D ∧ D' ⊆ D ∧ Δ₁ ∩ D' = F₁ ∧ F₁ ⊆ Δ₁ ∧ F₁ ⊆ discBd D' ∧
      n₂ ∉ Δ₁ ∧ n₂ ∈ discBd D' := by
    rcases hn₂_D with hn₂_E₁ | hn₂_E₂
    · have hn₂_not_E₂ : n₂ ∉ E₂ := fun h => hn₂_not_F₁ (hE_inter ▸ ⟨hn₂_E₁, h⟩)
      have hE₁_sub : E₁ ⊆ D := hE_union ▸ subset_union_left
      have hE₂_sub : E₂ ⊆ D := hE_union ▸ subset_union_right
      refine ⟨E₂, E₁, hE₂_disc, hE₁_disc, hE₂_sub, hE₁_sub, ?_, ?_, ?_, hn₂_not_E₂, ?_⟩
      · rw [Set.inter_comm, hE_inter]
      · rw [← hE_inter]; exact inter_subset_right
      · rw [hE₁_bd]; exact subset_union_right
      · exact disc_inter_discBd_subset_discBd hD hE₁_disc hE₁_sub ⟨hn₂_E₁, hn₂⟩
    · have hn₂_not_E₁ : n₂ ∉ E₁ := fun h => hn₂_not_F₁ (hE_inter ▸ ⟨h, hn₂_E₂⟩)
      have hE₁_sub : E₁ ⊆ D := hE_union ▸ subset_union_left
      have hE₂_sub : E₂ ⊆ D := hE_union ▸ subset_union_right
      refine ⟨E₁, E₂, hE₁_disc, hE₂_disc, hE₁_sub, hE₂_sub, hE_inter, ?_, ?_, hn₂_not_E₁, ?_⟩
      · rw [← hE_inter]; exact inter_subset_left
      · rw [hE₂_bd]; exact subset_union_right
      · exact disc_inter_discBd_subset_discBd hD hE₂_disc hE₂_sub ⟨hn₂_E₂, hn₂⟩
  obtain ⟨Δ₁, D', hΔ₁_disc, hD'_disc, hΔ₁_sub, hD'_sub, hΔ₁D'_inter, hF₁_Δ₁,
    hF₁_bdD', hn₂_not_Δ₁, hn₂_bdD'⟩ := hhalf
  have hn₃_bdD' : n₃ ∈ discBd D' := hF₁_bdD' hn₃_F₁
  obtain ⟨F₂, hF₂_sub, hF₂_line, hF₂_bd, -⟩ :=
    exists_chord_in_closedDisc hD'_disc hn₂_bdD' hn₃_bdD' h23
  obtain ⟨B₁, B₂, G₁, G₂, hB_ne, hB_comp, hG₁_disc, hG₂_disc, hG_union, hG_inter,
    hG₁_bd, hG₂_bd, -⟩ :=
    disc_iArc D' F₂ n₂ n₃ hD'_disc hF₂_sub h23 hF₂_line hF₂_bd
  have hn₂_F₂ : n₂ ∈ F₂ := by
    have : n₂ ∈ F₂ ∩ discBd D' := by rw [hF₂_bd]; exact Or.inl rfl
    exact this.1
  have hn₃_F₂ : n₃ ∈ F₂ := by
    have : n₃ ∈ F₂ ∩ discBd D' := by rw [hF₂_bd]; exact Or.inr rfl
    exact this.1
  have hF₁_sub_bdD' : F₁ \ {n₃} ⊆ discBd D' \ {n₂, n₃} := by
    rintro x ⟨hxF₁, hxn₃⟩
    refine ⟨hF₁_bdD' hxF₁, ?_⟩
    rintro (rfl | rfl)
    · exact hn₂_not_F₁ hxF₁
    · exact hxn₃ rfl
  have hn₁_mem_diff : n₁ ∈ discBd D' \ {n₂, n₃} := hF₁_sub_bdD' ⟨hn₁_F₁, h13⟩
  have hcomp_mem : connectedComponentIn (discBd D' \ {n₂, n₃}) n₁ ∈ ({B₁, B₂} : Set (Set S)) := by
    rw [← hB_comp]
    exact ⟨n₁, hn₁_mem_diff, rfl⟩
  have hF₁_in_comp : F₁ \ {n₃} ⊆ connectedComponentIn (discBd D' \ {n₂, n₃}) n₁ :=
    hF₁_conn.isPreconnected.subset_connectedComponentIn ⟨hn₁_F₁, h13⟩ hF₁_sub_bdD'
  have hB₁_mem : B₁ ∈ componentsIn (discBd D' \ {n₂, n₃}) := by rw [hB_comp]; exact Or.inl rfl
  have hB₂_mem : B₂ ∈ componentsIn (discBd D' \ {n₂, n₃}) := by rw [hB_comp]; exact Or.inr rfl
  have hB_disj : Disjoint B₁ B₂ := by
    rcases hB₁_mem with ⟨x₁, hx₁, rfl⟩
    rcases hB₂_mem with ⟨x₂, hx₂, rfl⟩
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hB_ne ?_
    rw [connectedComponentIn_eq hz₁, connectedComponentIn_eq hz₂]
  have hchoose_G : ∃ B Δ₂ : Set S, IsClosedDisc Δ₂ ∧ Δ₂ ⊆ D' ∧ F₂ ⊆ Δ₂ ∧
      discBd Δ₂ = B ∪ F₂ ∧ Disjoint B (F₁ \ {n₃}) := by
    rcases hcomp_mem with hEq | hEq
    · refine ⟨B₂, G₂, hG₂_disc, hG_union ▸ subset_union_right, ?_, hG₂_bd, ?_⟩
      · rw [← hG_inter]; exact inter_subset_right
      · exact hB_disj.symm.mono_right (hEq ▸ hF₁_in_comp)
    · have hEq' : connectedComponentIn (discBd D' \ {n₂, n₃}) n₁ = B₂ := hEq
      refine ⟨B₁, G₁, hG₁_disc, hG_union ▸ subset_union_left, ?_, hG₁_bd, ?_⟩
      · rw [← hG_inter]; exact inter_subset_left
      · exact hB_disj.mono_right (hEq' ▸ hF₁_in_comp)
  obtain ⟨B, Δ₂, hΔ₂_disc, hΔ₂_sub', hF₂_Δ₂, hΔ₂_bd, hB_disj_F₁⟩ := hchoose_G
  have hΔ₂_sub : Δ₂ ⊆ D := hΔ₂_sub'.trans hD'_sub
  have hinter : Δ₁ ∩ Δ₂ = {n₃} := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx₁, hx₂⟩
      have hxF₁ : x ∈ F₁ := by
        rw [← hΔ₁D'_inter]
        exact ⟨hx₁, hΔ₂_sub' hx₂⟩
      by_cases hxn₃ : x = n₃
      · exact hxn₃
      · exfalso
        have hx_bdΔ₂ : x ∈ discBd Δ₂ :=
          disc_inter_discBd_subset_discBd hD'_disc hΔ₂_disc hΔ₂_sub' ⟨hx₂, hF₁_bdD' hxF₁⟩
        rw [hΔ₂_bd] at hx_bdΔ₂
        rcases hx_bdΔ₂ with hxB | hxF₂
        · exact Set.disjoint_left.mp hB_disj_F₁ hxB ⟨hxF₁, hxn₃⟩
        · have hx_bd : x ∈ F₂ ∩ discBd D' := ⟨hxF₂, hF₁_bdD' hxF₁⟩
          rw [hF₂_bd] at hx_bd
          rcases hx_bd with rfl | rfl
          · exact hn₂_not_F₁ hxF₁
          · exact hxn₃ rfl
    · rintro x rfl
      exact ⟨hF₁_Δ₁ hn₃_F₁, hF₂_Δ₂ hn₃_F₂⟩
  have hn₁_not_Δ₂ : n₁ ∉ Δ₂ := by
    intro h
    have : n₁ ∈ Δ₁ ∩ Δ₂ := ⟨hF₁_Δ₁ hn₁_F₁, h⟩
    rw [hinter] at this
    exact h13 this
  exact ⟨Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub,
    hF₁_Δ₁ hn₁_F₁, hF₁_Δ₁ hn₃_F₁, hn₂_not_Δ₁,
    hF₂_Δ₂ hn₂_F₂, hF₂_Δ₂ hn₃_F₂, hn₁_not_Δ₂, hinter⟩

private theorem exists_third_point_in_discBd {S : Type*} [TopologicalSpace S]
    {D : Set S} (hD : IsClosedDisc D) (n₁ n₂ : S) :
    ∃ n₃ ∈ discBd D, n₁ ≠ n₃ ∧ n₂ ≠ n₃ := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  have h1_sp : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hm1_sp : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hI_sp : Complex.I ∈ sphere (0 : ℂ) 1 := by simp
  have h1_ball : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall h1_sp
  have hm1_ball : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hm1_sp
  have hI_ball : Complex.I ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hI_sp
  have hg_bd : ∀ z ∈ sphere (0 : ℂ) 1, g z ∈ discBd D := by
    intro z hz
    have hzD : g z ∈ D := c.gm (sphere_subset_closedBall hz)
    have hhz : h (g z) ∈ h '' discBd D := by
      rw [c.bd, c.hg (sphere_subset_closedBall hz)]
      exact hz
    rcases hhz with ⟨x, hx_bd, hEq⟩
    rwa [c.gh.injOn hzD (discBd_subset D hx_bd) hEq.symm]
  have hne_1_m1 : g 1 ≠ g (-1) := fun hEq => by
    have : (1 : ℂ) = -1 := c.injOn h1_ball hm1_ball hEq
    norm_num at this
  have hne_1_I : g 1 ≠ g Complex.I := fun hEq => by
    have : (1 : ℂ) = Complex.I := c.injOn h1_ball hI_ball hEq
    have := congrArg Complex.im this
    norm_num at this
  have hne_m1_I : g (-1) ≠ g Complex.I := fun hEq => by
    have : (-1 : ℂ) = Complex.I := c.injOn hm1_ball hI_ball hEq
    have := congrArg Complex.im this
    norm_num at this
  by_cases h1 : n₁ ≠ g 1 ∧ n₂ ≠ g 1
  · exact ⟨g 1, hg_bd 1 h1_sp, h1.1, h1.2⟩
  by_cases hm1 : n₁ ≠ g (-1) ∧ n₂ ≠ g (-1)
  · exact ⟨g (-1), hg_bd (-1) hm1_sp, hm1.1, hm1.2⟩
  refine ⟨g Complex.I, hg_bd Complex.I hI_sp, ?_, ?_⟩
  · intro hEq1
    rcases not_and_or.mp h1 with h1' | h1' <;> rcases not_and_or.mp hm1 with hm1' | hm1'
    · push Not at h1' hm1'; exact hne_1_m1 (h1'.symm.trans hm1')
    · push Not at h1'; exact hne_1_I (h1'.symm.trans hEq1)
    · push Not at hm1'; exact hne_m1_I (hm1'.symm.trans hEq1)
    · push Not at h1' hm1'; exact hne_1_m1 (h1'.symm.trans hm1')
  · intro hEq2
    rcases not_and_or.mp h1 with h1' | h1' <;> rcases not_and_or.mp hm1 with hm1' | hm1'
    · push Not at h1' hm1'; exact hne_1_m1 (h1'.symm.trans hm1')
    · push Not at hm1'; exact hne_m1_I (hm1'.symm.trans hEq2)
    · push Not at h1'; exact hne_1_I (h1'.symm.trans hEq2)
    · push Not at h1' hm1'; exact hne_1_m1 (h1'.symm.trans hm1')

private theorem exists_two_disjoint_discs {S : Type*} [TopologicalSpace S] [T2Space S]
    {D : Set S} (hD : IsClosedDisc D) {n₁ n₂ : S}
    (hn₁ : n₁ ∈ discBd D) (hn₂ : n₂ ∈ discBd D) (h12 : n₁ ≠ n₂) :
    ∃ Δ₁ Δ₂ : Set S, IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧
      Δ₁ ⊆ D ∧ Δ₂ ⊆ D ∧
      n₁ ∈ Δ₁ ∧ n₂ ∉ Δ₁ ∧
      n₂ ∈ Δ₂ ∧ n₁ ∉ Δ₂ ∧
      Δ₁ ∩ Δ₂ = ∅ := by
  obtain ⟨p₃, hp₃, h13, h23⟩ := exists_third_point_in_discBd hD n₁ n₂
  obtain ⟨Δ₁, D', hΔ₁_disc, hD'_disc, hΔ₁_sub, hD'_sub,
    hn₁_Δ₁, _, hn₂_not_Δ₁, hn₂_D', hp₃_D', hn₁_not_D', hinter1⟩ :=
    exists_two_discs_touching_at_point hD hn₁ hn₂ hp₃ h12 h13 h23
  have hn₂_bdD' : n₂ ∈ discBd D' :=
    disc_inter_discBd_subset_discBd hD hD'_disc hD'_sub ⟨hn₂_D', hn₂⟩
  have hp₃_bdD' : p₃ ∈ discBd D' :=
    disc_inter_discBd_subset_discBd hD hD'_disc hD'_sub ⟨hp₃_D', hp₃⟩
  obtain ⟨p₄, hp₄, h24, h34⟩ := exists_third_point_in_discBd hD'_disc n₂ p₃
  obtain ⟨Δ₂, _, hΔ₂_disc, _, hΔ₂_sub', _,
    hn₂_Δ₂, _, hp₃_not_Δ₂, _, _, _, _⟩ :=
    exists_two_discs_touching_at_point hD'_disc hn₂_bdD' hp₃_bdD' hp₄ h23 h24 h34
  have hΔ₂_sub : Δ₂ ⊆ D := hΔ₂_sub'.trans hD'_sub
  have hn₁_not_Δ₂ : n₁ ∉ Δ₂ := fun h => hn₁_not_D' (hΔ₂_sub' h)
  have hinter : Δ₁ ∩ Δ₂ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx₁, hx₂⟩
    have hxp₃ : x ∈ Δ₁ ∩ D' := ⟨hx₁, hΔ₂_sub' hx₂⟩
    rw [hinter1] at hxp₃
    exact hp₃_not_Δ₂ (hxp₃ ▸ hx₂)
  exact ⟨Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub,
    hn₁_Δ₁, hn₂_not_Δ₁, hn₂_Δ₂, hn₁_not_Δ₂, hinter⟩

/-- The painting obtained from `Γ` by splitting the internal cell `c₀` into the two cells
`Δ₁ \ N'` and `Δ₂ \ N'`, with node set `N'`. -/
@[expose] noncomputable def splitInternalCell {S : Type} [TopologicalSpace S] [T2Space S]
    (Γ : Painting S) {c₀ Δ₁ Δ₂ N' : Set S} (hc₀ : c₀ ∈ Γ.C) (hint₀ : ¬ (c₀ ∩ bd S).Nonempty)
    (hΔ₁_disc : IsClosedDisc Δ₁) (hΔ₂_disc : IsClosedDisc Δ₂)
    (hΔ₁_sub : Δ₁ ⊆ closure c₀) (hΔ₂_sub : Δ₂ ⊆ closure c₀)
    (hN_sub : Γ.N ⊆ N') (hN'_fin : N'.Finite) (hN'_diff : N' \ Γ.N ⊆ Δ₁ ∩ Δ₂)
    (hΔ_inter : Δ₁ ∩ Δ₂ ⊆ N')
    (hΔ₁_bd : Δ₁ ∩ N' ⊆ discBd Δ₁) (hΔ₂_bd : Δ₂ ∩ N' ⊆ discBd Δ₂)
    (hΔ₁_card : (Δ₁ ∩ N').ncard ≤ 3) (hΔ₂_card : (Δ₂ ∩ N').ncard ≤ 3) :
    Painting S := by
  classical
  let c₁ : Set S := Δ₁ \ N'
  let c₂ : Set S := Δ₂ \ N'
  let U' : Set S := (Γ.U \ c₀) ∪ Δ₁ ∪ Δ₂
  let I₀ : Set (Set S) := Γ.C \ {c₀}
  let I : Set (Set S) := insert c₁ (insert c₂ I₀)
  have hI₀_fin : I₀.Finite := Γ.finite_cells.subset sdiff_subset
  have hI_fin : I.Finite := (hI₀_fin.insert c₂).insert c₁
  have hc₁_sub_c₀ : c₁ ⊆ c₀ := by
    rw [← Γ.closure_cell_diff_N hc₀]
    exact fun x ⟨hx₁, hxN'⟩ => ⟨hΔ₁_sub hx₁, fun hxN => hxN' (hN_sub hxN)⟩
  have hc₂_sub_c₀ : c₂ ⊆ c₀ := by
    rw [← Γ.closure_cell_diff_N hc₀]
    exact fun x ⟨hx₂, hxN'⟩ => ⟨hΔ₂_sub hx₂, fun hxN => hxN' (hN_sub hxN)⟩
  have hc₁_diff_fin : (Δ₁ \ c₁).Finite :=
    hN'_fin.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩
  have hc₂_diff_fin : (Δ₂ \ c₂).Finite :=
    hN'_fin.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩
  have hc₁_pc : IsPathConnected c₁ :=
    isPathConnected_of_isClosedDisc_finite_diff hΔ₁_disc sdiff_subset hc₁_diff_fin
  have hc₂_pc : IsPathConnected c₂ :=
    isPathConnected_of_isClosedDisc_finite_diff hΔ₂_disc sdiff_subset hc₂_diff_fin
  have hcl_c₁ : closure c₁ = Δ₁ :=
    closure_eq_of_isClosedDisc_finite_diff hΔ₁_disc sdiff_subset hc₁_diff_fin
  have hcl_c₂ : closure c₂ = Δ₂ :=
    closure_eq_of_isClosedDisc_finite_diff hΔ₂_disc sdiff_subset hc₂_diff_fin
  have htc₁ : tilde c₁ = Δ₁ ∩ N' :=
    tilde_diff_eq_of_isClosedDisc_finite hΔ₁_disc hN'_fin
  have htc₂ : tilde c₂ = Δ₂ ∩ N' :=
    tilde_diff_eq_of_isClosedDisc_finite hΔ₂_disc hN'_fin
  have hc₁_disj_c₂ : Disjoint c₁ c₂ := by
    refine Set.disjoint_left.mpr fun x ⟨hx₁, hxN⟩ ⟨hx₂, _⟩ => hxN (hΔ_inter ⟨hx₁, hx₂⟩)
  have hcell_disj_N' : ∀ c ∈ I₀, ∀ x ∈ c, x ∉ N' := by
    rintro c ⟨hc, hne⟩ x hxc hxN'
    by_cases hxN : x ∈ Γ.N
    · exact (Γ.cell_subset_diff hc hxc).2 hxN
    · have hx_c₀ : x ∈ c₀ := by
        rw [← Γ.closure_cell_diff_N hc₀]
        exact ⟨hΔ₁_sub (hN'_diff ⟨hxN', hxN⟩).1, hxN⟩
      exact Set.disjoint_left.mp (Γ.cell_disjoint hc hc₀ hne) hxc hx_c₀
  have hcl_sub_I₀ : ∀ c ∈ I₀, closure c ⊆ Γ.U \ c₀ := by
    rintro c ⟨hc, hne⟩ x hxcl
    refine ⟨Γ.closure_cell_subset_U hc hxcl, fun hxc₀ => ?_⟩
    by_cases hxc : x ∈ c
    · exact Set.disjoint_left.mp (Γ.cell_disjoint hc hc₀ hne) hxc hxc₀
    · exact (Γ.cell_subset_diff hc₀ hxc₀).2 (Γ.tilde_subset_N hc ⟨hxcl, hxc⟩)
  have hU₀_eq : Γ.U \ c₀ = Γ.N ∪ ⋃ c ∈ I₀, closure c := by
    ext x
    simp only [I₀, mem_sdiff, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hxU, hx_not_c₀⟩
      rw [Γ.U_eq_N_union_biUnion_closure] at hxU
      rcases hxU with hxN | hcl
      · exact Or.inl hxN
      · rw [mem_iUnion₂] at hcl
        rcases hcl with ⟨c, hc, hxcl⟩
        by_cases hcc₀ : c = c₀
        · subst hcc₀
          exact Or.inl (Γ.tilde_subset_N hc₀ ⟨hxcl, hx_not_c₀⟩)
        · exact Or.inr ⟨c, ⟨hc, hcc₀⟩, hxcl⟩
    · rintro (hxN | ⟨c, hcI, hxcl⟩)
      · exact ⟨Γ.N_subset hxN, fun hxc₀ => (Γ.cell_subset_diff hc₀ hxc₀).2 hxN⟩
      · exact hcl_sub_I₀ c hcI hxcl
  have hU'_closed : IsClosed U' := by
    have hU₀_cl : IsClosed (Γ.U \ c₀) := by
      rw [hU₀_eq]
      exact Γ.finite_N.isClosed.union (hI₀_fin.isClosed_biUnion fun _ _ => isClosed_closure)
    exact (hU₀_cl.union (isClosed_of_isClosedDisc hΔ₁_disc)).union
        (isClosed_of_isClosedDisc hΔ₂_disc)
  have hcov : ⋃₀ I = U' \ N' := by
    ext x
    simp only [I, U', sUnion_insert, mem_union, mem_sUnion, mem_sdiff]
    constructor
    · rintro (hxc₁ | hxc₂ | ⟨c, ⟨hc, hne⟩, hxc⟩)
      · exact ⟨Or.inl (Or.inr hxc₁.1), hxc₁.2⟩
      · exact ⟨Or.inr hxc₂.1, hxc₂.2⟩
      · exact ⟨Or.inl (Or.inl ⟨Γ.cell_subset_U hc hxc,
          Set.disjoint_left.mp (Γ.cell_disjoint hc hc₀ hne) hxc⟩),
          hcell_disj_N' c ⟨hc, hne⟩ x hxc⟩
    · rintro ⟨((⟨hxU, hx_not_c₀⟩ | hxΔ₁) | hxΔ₂), hx_not_N'⟩
      · have hx_not_N : x ∉ Γ.N := fun hxN => hx_not_N' (hN_sub hxN)
        have hx_cells : x ∈ ⋃₀ Γ.C := Γ.sUnion_cells.symm ▸ ⟨hxU, hx_not_N⟩
        rcases hx_cells with ⟨c, hc, hxc⟩
        have hne : c ≠ c₀ := fun h => hx_not_c₀ (h ▸ hxc)
        exact Or.inr (Or.inr ⟨c, ⟨hc, hne⟩, hxc⟩)
      · exact Or.inl ⟨hxΔ₁, hx_not_N'⟩
      · exact Or.inr (Or.inl ⟨hxΔ₂, hx_not_N'⟩)
  have hC'_eq : arcComponentsIn (U' \ N') = I := by
    apply arcComponentsIn_eq_of_finite_cover hI_fin hcov
    · rintro c (rfl | rfl | hcI)
      · exact hc₁_pc.nonempty
      · exact hc₂_pc.nonempty
      · exact Γ.cell_nonempty hcI.1
    · rintro c (rfl | rfl | hcI)
      · exact hc₁_pc
      · exact hc₂_pc
      · exact Γ.cell_isPathConnected hcI.1
    · rintro c (rfl | rfl | hcI) c' (rfl | rfl | hc'I) hne
      · exact (hne rfl).elim
      · exact hc₁_disj_c₂
      · exact (Γ.cell_disjoint hc'I.1 hc₀ hc'I.2).symm.mono_left hc₁_sub_c₀
      · exact hc₁_disj_c₂.symm
      · exact (hne rfl).elim
      · exact (Γ.cell_disjoint hc'I.1 hc₀ hc'I.2).symm.mono_left hc₂_sub_c₀
      · exact (Γ.cell_disjoint hcI.1 hc₀ hcI.2).mono_right hc₁_sub_c₀
      · exact (Γ.cell_disjoint hcI.1 hc₀ hcI.2).mono_right hc₂_sub_c₀
      · exact Γ.cell_disjoint hcI.1 hc'I.1 hne
    · intro c hcI_all
      refine Subset.antisymm ?_ (fun x hxc => ⟨subset_closure hxc, hcov ▸ ⟨c, hcI_all, hxc⟩⟩)
      rintro x ⟨hxcl, hxUN⟩
      rcases hcI_all with rfl | rfl | hcI
      · rw [hcl_c₁] at hxcl
        exact ⟨hxcl, hxUN.2⟩
      · rw [hcl_c₂] at hxcl
        exact ⟨hxcl, hxUN.2⟩
      · rw [← Γ.closure_cell_diff_N hcI.1]
        exact ⟨hxcl, fun hxN => hxUN.2 (hN_sub hxN)⟩
  refine
    { U := U'
      N := N'
      isClosed_U := hU'_closed
      finite_N := hN'_fin
      N_subset := fun x hxN' => by
        by_cases hxN : x ∈ Γ.N
        · exact Or.inl (Or.inl ⟨Γ.N_subset hxN,
            fun hxc₀ => (Γ.cell_subset_diff hc₀ hxc₀).2 hxN⟩)
        · exact Or.inl (Or.inr (hN'_diff ⟨hxN', hxN⟩).1)
      finite_cells := hC'_eq ▸ hI_fin
      cell_disc := ?_
      bd_subset := fun x hxbd => Or.inl (Or.inl ⟨Γ.bd_subset hxbd,
        fun hxc₀ => hint₀ ⟨x, hxc₀, hxbd⟩⟩)
      border_cell := ?_ }
  · intro c hc
    rw [hC'_eq] at hc
    rcases hc with rfl | rfl | hcI
    · rw [hcl_c₁, htc₁]
      exact ⟨hΔ₁_disc, hΔ₁_bd, hN'_fin.inter_of_right Δ₁, hΔ₁_card⟩
    · rw [hcl_c₂, htc₂]
      exact ⟨hΔ₂_disc, hΔ₂_bd, hN'_fin.inter_of_right Δ₂, hΔ₂_card⟩
    · exact Γ.cell_disc c hcI.1
  · intro c hc hbd
    rw [hC'_eq] at hc
    rcases hc with rfl | rfl | hcI
    · exact False.elim (hint₀ (hbd.mono (inter_subset_inter_left _ hc₁_sub_c₀)))
    · exact False.elim (hint₀ (hbd.mono (inter_subset_inter_left _ hc₂_sub_c₀)))
    · exact Γ.border_cell c hcI.1 hbd

theorem splitInternalCell_C {S : Type} [TopologicalSpace S] [T2Space S]
    (Γ : Painting S) {c₀ Δ₁ Δ₂ N' : Set S} (hc₀ : c₀ ∈ Γ.C) (hint₀ : ¬ (c₀ ∩ bd S).Nonempty)
    (hΔ₁_disc : IsClosedDisc Δ₁) (hΔ₂_disc : IsClosedDisc Δ₂)
    (hΔ₁_sub : Δ₁ ⊆ closure c₀) (hΔ₂_sub : Δ₂ ⊆ closure c₀)
    (hN_sub : Γ.N ⊆ N') (hN'_fin : N'.Finite) (hN'_diff : N' \ Γ.N ⊆ Δ₁ ∩ Δ₂)
    (hΔ_inter : Δ₁ ∩ Δ₂ ⊆ N')
    (hΔ₁_bd : Δ₁ ∩ N' ⊆ discBd Δ₁) (hΔ₂_bd : Δ₂ ∩ N' ⊆ discBd Δ₂)
    (hΔ₁_card : (Δ₁ ∩ N').ncard ≤ 3) (hΔ₂_card : (Δ₂ ∩ N').ncard ≤ 3) :
    (splitInternalCell Γ hc₀ hint₀ hΔ₁_disc hΔ₂_disc hΔ₁_sub hΔ₂_sub
      hN_sub hN'_fin hN'_diff hΔ_inter hΔ₁_bd hΔ₂_bd hΔ₁_card hΔ₂_card).C =
      insert (Δ₁ \ N') (insert (Δ₂ \ N') (Γ.C \ {c₀})) := by
  classical
  let c₁ : Set S := Δ₁ \ N'
  let c₂ : Set S := Δ₂ \ N'
  let U' : Set S := (Γ.U \ c₀) ∪ Δ₁ ∪ Δ₂
  let I₀ : Set (Set S) := Γ.C \ {c₀}
  let I : Set (Set S) := insert c₁ (insert c₂ I₀)
  have hI₀_fin : I₀.Finite := Γ.finite_cells.subset sdiff_subset
  have hI_fin : I.Finite := (hI₀_fin.insert c₂).insert c₁
  have hc₁_sub_c₀ : c₁ ⊆ c₀ := by
    rw [← Γ.closure_cell_diff_N hc₀]
    exact fun x ⟨hx₁, hxN'⟩ => ⟨hΔ₁_sub hx₁, fun hxN => hxN' (hN_sub hxN)⟩
  have hc₂_sub_c₀ : c₂ ⊆ c₀ := by
    rw [← Γ.closure_cell_diff_N hc₀]
    exact fun x ⟨hx₂, hxN'⟩ => ⟨hΔ₂_sub hx₂, fun hxN => hxN' (hN_sub hxN)⟩
  have hc₁_diff_fin : (Δ₁ \ c₁).Finite :=
    hN'_fin.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩
  have hc₂_diff_fin : (Δ₂ \ c₂).Finite :=
    hN'_fin.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩
  have hc₁_pc : IsPathConnected c₁ :=
    isPathConnected_of_isClosedDisc_finite_diff hΔ₁_disc sdiff_subset hc₁_diff_fin
  have hc₂_pc : IsPathConnected c₂ :=
    isPathConnected_of_isClosedDisc_finite_diff hΔ₂_disc sdiff_subset hc₂_diff_fin
  have hcl_c₁ : closure c₁ = Δ₁ :=
    closure_eq_of_isClosedDisc_finite_diff hΔ₁_disc sdiff_subset hc₁_diff_fin
  have hcl_c₂ : closure c₂ = Δ₂ :=
    closure_eq_of_isClosedDisc_finite_diff hΔ₂_disc sdiff_subset hc₂_diff_fin
  have hc₁_disj_c₂ : Disjoint c₁ c₂ := by
    refine Set.disjoint_left.mpr fun x ⟨hx₁, hxN⟩ ⟨hx₂, _⟩ => hxN (hΔ_inter ⟨hx₁, hx₂⟩)
  have hcell_disj_N' : ∀ c ∈ I₀, ∀ x ∈ c, x ∉ N' := by
    rintro c ⟨hc, hne⟩ x hxc hxN'
    by_cases hxN : x ∈ Γ.N
    · exact (Γ.cell_subset_diff hc hxc).2 hxN
    · have hx_c₀ : x ∈ c₀ := by
        rw [← Γ.closure_cell_diff_N hc₀]
        exact ⟨hΔ₁_sub (hN'_diff ⟨hxN', hxN⟩).1, hxN⟩
      exact Set.disjoint_left.mp (Γ.cell_disjoint hc hc₀ hne) hxc hx_c₀
  have hcov : ⋃₀ I = U' \ N' := by
    ext x
    simp only [I, U', sUnion_insert, mem_union, mem_sUnion, mem_sdiff]
    constructor
    · rintro (hxc₁ | hxc₂ | ⟨c, ⟨hc, hne⟩, hxc⟩)
      · exact ⟨Or.inl (Or.inr hxc₁.1), hxc₁.2⟩
      · exact ⟨Or.inr hxc₂.1, hxc₂.2⟩
      · exact ⟨Or.inl (Or.inl ⟨Γ.cell_subset_U hc hxc,
          Set.disjoint_left.mp (Γ.cell_disjoint hc hc₀ hne) hxc⟩),
          hcell_disj_N' c ⟨hc, hne⟩ x hxc⟩
    · rintro ⟨((⟨hxU, hx_not_c₀⟩ | hxΔ₁) | hxΔ₂), hx_not_N'⟩
      · have hx_not_N : x ∉ Γ.N := fun hxN => hx_not_N' (hN_sub hxN)
        have hx_cells : x ∈ ⋃₀ Γ.C := Γ.sUnion_cells.symm ▸ ⟨hxU, hx_not_N⟩
        rcases hx_cells with ⟨c, hc, hxc⟩
        have hne : c ≠ c₀ := fun h => hx_not_c₀ (h ▸ hxc)
        exact Or.inr (Or.inr ⟨c, ⟨hc, hne⟩, hxc⟩)
      · exact Or.inl ⟨hxΔ₁, hx_not_N'⟩
      · exact Or.inr (Or.inl ⟨hxΔ₂, hx_not_N'⟩)
  apply arcComponentsIn_eq_of_finite_cover hI_fin hcov
  · rintro c (rfl | rfl | hcI)
    · exact hc₁_pc.nonempty
    · exact hc₂_pc.nonempty
    · exact Γ.cell_nonempty hcI.1
  · rintro c (rfl | rfl | hcI)
    · exact hc₁_pc
    · exact hc₂_pc
    · exact Γ.cell_isPathConnected hcI.1
  · rintro c (rfl | rfl | hcI) c' (rfl | rfl | hc'I) hne
    · exact (hne rfl).elim
    · exact hc₁_disj_c₂
    · exact (Γ.cell_disjoint hc'I.1 hc₀ hc'I.2).symm.mono_left hc₁_sub_c₀
    · exact hc₁_disj_c₂.symm
    · exact (hne rfl).elim
    · exact (Γ.cell_disjoint hc'I.1 hc₀ hc'I.2).symm.mono_left hc₂_sub_c₀
    · exact (Γ.cell_disjoint hcI.1 hc₀ hcI.2).mono_right hc₁_sub_c₀
    · exact (Γ.cell_disjoint hcI.1 hc₀ hcI.2).mono_right hc₂_sub_c₀
    · exact Γ.cell_disjoint hcI.1 hc'I.1 hne
  · intro c hcI_all
    refine Subset.antisymm ?_ (fun x hxc => ⟨subset_closure hxc, hcov ▸ ⟨c, hcI_all, hxc⟩⟩)
    rintro x ⟨hxcl, hxUN⟩
    rcases hcI_all with rfl | rfl | hcI
    · rw [hcl_c₁] at hxcl
      exact ⟨hxcl, hxUN.2⟩
    · rw [hcl_c₂] at hxcl
      exact ⟨hxcl, hxUN.2⟩
    · rw [← Γ.closure_cell_diff_N hcI.1]
      exact ⟨hxcl, fun hxN => hxUN.2 (hN_sub hxN)⟩

private theorem exists_discs_for_splitInternalCell {S : Type} [TopologicalSpace S] [T2Space S]
    (Γ : Painting S) {c₀ : Set S} (hc₀ : c₀ ∈ Γ.C)
    (htc₀_ge2 : 2 ≤ (tilde c₀).ncard)
    {n₁ n₂ : S} (hn₁ : n₁ ∈ tilde c₀) (hn₂ : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂) :
    ∃ Δ₁ Δ₂ : Set S, IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧
      Δ₁ ⊆ closure c₀ ∧ Δ₂ ⊆ closure c₀ ∧
      Δ₁ ∩ Δ₂ = tilde c₀ \ {n₁, n₂} ∧
      tilde (Δ₁ \ Γ.N) = tilde c₀ \ {n₂} ∧
      tilde (Δ₂ \ Γ.N) = tilde c₀ \ {n₁} := by
  have hD : IsClosedDisc (closure c₀) := Γ.isClosedDisc_closure_cell hc₀
  have htc₀_bd : tilde c₀ ⊆ discBd (closure c₀) := (Γ.cell_disc c₀ hc₀).2.1
  have htc₀_fin : (tilde c₀).Finite := Γ.finite_tilde_cell hc₀
  have htc₀_le3 : (tilde c₀).ncard ≤ 3 := Γ.ncard_tilde_cell_le hc₀
  have htc_diff : ∀ Δ : Set S, IsClosedDisc Δ → Δ ⊆ closure c₀ → tilde (Δ \ Γ.N) = Δ ∩ tilde c₀ :=
      by
    intro Δ hΔ hΔ_sub
    rw [tilde_diff_eq_of_isClosedDisc_finite hΔ Γ.finite_N]
    ext x
    simp only [mem_inter_iff, tilde, mem_sdiff]
    exact ⟨fun ⟨hxΔ, hxN⟩ => ⟨hxΔ, hΔ_sub hxΔ, fun hxc₀ => (Γ.cell_subset_diff hc₀ hxc₀).2 hxN⟩,
      fun ⟨hxΔ, hxtc₀⟩ => ⟨hxΔ, Γ.tilde_subset_N hc₀ hxtc₀⟩⟩
  by_cases hex₃ : (tilde c₀ \ {n₁, n₂}).Nonempty
  · obtain ⟨n₃, hn₃_tc, hn₃_not_pair⟩ := hex₃
    have h13 : n₁ ≠ n₃ := fun h => hn₃_not_pair (Or.inl h.symm)
    have h23 : n₂ ≠ n₃ := fun h => hn₃_not_pair (Or.inr h.symm)
    have hsub3 : ({n₁, n₂, n₃} : Set S) ⊆ tilde c₀ := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have hcard3 : ({n₁, n₂, n₃} : Set S).ncard = 3 := by
      rw [ncard_insert_of_notMem, ncard_pair h23]
      rintro (rfl | rfl)
      · exact hne rfl
      · exact h13 rfl
    have htc₀_eq : tilde c₀ = {n₁, n₂, n₃} :=
      (eq_of_subset_of_ncard_le hsub3 (by omega) htc₀_fin).symm
    obtain ⟨Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub,
      hn₁_Δ₁, hn₃_Δ₁, hn₂_not_Δ₁, hn₂_Δ₂, hn₃_Δ₂, hn₁_not_Δ₂, hinter⟩ :=
      exists_two_discs_touching_at_point hD (htc₀_bd hn₁) (htc₀_bd hn₂) (htc₀_bd hn₃_tc) hne h13 h23
    refine ⟨Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub, ?_, ?_, ?_⟩
    · rw [hinter, htc₀_eq]
      ext x
      simp only [mem_singleton_iff, mem_sdiff, mem_insert_iff]
      constructor
      · rintro rfl
        refine ⟨Or.inr (Or.inr rfl), fun h => ?_⟩
        rcases h with rfl | rfl
        · exact h13 rfl
        · exact h23 rfl
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact (hnot (Or.inr rfl)).elim
        · rfl
    · rw [htc_diff Δ₁ hΔ₁_disc hΔ₁_sub, htc₀_eq]
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro ⟨hxΔ₁, rfl | rfl | rfl⟩
        · exact ⟨Or.inl rfl, hne⟩
        · exact (hn₂_not_Δ₁ hxΔ₁).elim
        · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact ⟨hn₁_Δ₁, Or.inl rfl⟩
        · exact (hnot rfl).elim
        · exact ⟨hn₃_Δ₁, Or.inr (Or.inr rfl)⟩
    · rw [htc_diff Δ₂ hΔ₂_disc hΔ₂_sub, htc₀_eq]
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro ⟨hxΔ₂, rfl | rfl | rfl⟩
        · exact (hn₁_not_Δ₂ hxΔ₂).elim
        · exact ⟨Or.inr (Or.inl rfl), hne.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), h13.symm⟩
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact (hnot rfl).elim
        · exact ⟨hn₂_Δ₂, Or.inr (Or.inl rfl)⟩
        · exact ⟨hn₃_Δ₂, Or.inr (Or.inr rfl)⟩
  · have htc₀_diff_empty : tilde c₀ \ {n₁, n₂} = ∅ := not_nonempty_iff_eq_empty.mp hex₃
    have htc₀_eq : tilde c₀ = {n₁, n₂} := by
      refine Subset.antisymm (sdiff_eq_empty.mp htc₀_diff_empty) ?_
      rintro x (rfl | rfl) <;> assumption
    obtain ⟨Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub,
      hn₁_Δ₁, hn₂_not_Δ₁, hn₂_Δ₂, hn₁_not_Δ₂, hinter⟩ :=
      exists_two_disjoint_discs hD (htc₀_bd hn₁) (htc₀_bd hn₂) hne
    refine ⟨Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub, ?_, ?_, ?_⟩
    · rw [hinter, htc₀_diff_empty]
    · rw [htc_diff Δ₁ hΔ₁_disc hΔ₁_sub, htc₀_eq]
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro ⟨hxΔ₁, rfl | rfl⟩
        · exact ⟨Or.inl rfl, hne⟩
        · exact (hn₂_not_Δ₁ hxΔ₁).elim
      · rintro ⟨rfl | rfl, hnot⟩
        · exact ⟨hn₁_Δ₁, Or.inl rfl⟩
        · exact (hnot rfl).elim
    · rw [htc_diff Δ₂ hΔ₂_disc hΔ₂_sub, htc₀_eq]
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro ⟨hxΔ₂, rfl | rfl⟩
        · exact (hn₁_not_Δ₂ hxΔ₂).elim
        · exact ⟨Or.inr rfl, hne.symm⟩
      · rintro ⟨rfl | rfl, hnot⟩
        · exact (hnot rfl).elim
        · exact ⟨hn₂_Δ₂, Or.inr rfl⟩

theorem exists_truer_of_splitInternalCell
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (hθ : 3 < θ)
    (π : Portrayal G) (hcentral : π.IsCentral 𝒯) (hdom : π.domγ = π.Γ.N)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) (hint₀ : ¬ (c₀ ∩ bd π.S).Nonempty)
    (htc₀_ge2 : 2 ≤ (tilde c₀).ncard)
    {n₁ n₂ : π.S} (hn₁ : n₁ ∈ tilde c₀) (hn₂ : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂)
    {A₁ A₂ : Hypergraph α β} (hA₁_le : A₁ ≤ π.cellGraph c₀) (hA₂_le : A₂ ≤ π.cellGraph c₀)
    (hA_union_V : A₁.vertexSet ∪ A₂.vertexSet = (π.cellGraph c₀).vertexSet)
    (hA_union_E : A₁.edgeSet ∪ A₂.edgeSet = (π.cellGraph c₀).edgeSet)
    (hA_disj_E : Disjoint A₁.edgeSet A₂.edgeSet)
    (hA₁_tc : ∀ n ∈ tilde c₀ \ {n₂}, π.nodeVertex n ∈ A₁.vertexSet)
    (hA₂_tc : ∀ n ∈ tilde c₀ \ {n₁}, π.nodeVertex n ∈ A₂.vertexSet)
    (hA₁_not_n₂ : π.nodeVertex n₂ ∉ A₁.vertexSet)
    (hA₂_not_n₁ : π.nodeVertex n₁ ∉ A₂.vertexSet)
    (hA_inter_V : A₁.vertexSet ∩ A₂.vertexSet ⊆ π.nodeVertex '' (tilde c₀ \ {n₁, n₂})) :
    ∃ π' : Portrayal G, π'.IsCentral 𝒯 ∧ π'.Resembles π ∧ π'.IsTruer π ∧
      ((tilde c₀).ncard = 3 → π'.truth 0 < π.truth 0 ∧
        ∀ w : Set π.S → ℕ, (∀ Θ ∈ cuffs π.S, π.warpAt Θ = w Θ) →
          ∃ ψ : π'.S ≃ₜ π.S, ∀ Θ ∈ cuffs π'.S, π'.warpAt Θ = w (ψ '' Θ)) := by
  classical
  have : T2Space π.S := π.isSurface.2.1
  obtain ⟨Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub, hΔ_inter, htc₁, htc₂⟩ :=
    exists_discs_for_splitInternalCell π.Γ hc₀ htc₀_ge2 hn₁ hn₂ hne
  have hΔ_inter_N : Δ₁ ∩ Δ₂ ⊆ π.Γ.N := by
    rw [hΔ_inter]
    exact sdiff_subset.trans (π.Γ.tilde_subset_N hc₀)
  let c₁ : Set π.S := Δ₁ \ π.Γ.N
  let c₂ : Set π.S := Δ₂ \ π.Γ.N
  have hΔ₁_N_eq : Δ₁ ∩ π.Γ.N = tilde c₀ \ {n₂} := by
    rw [← tilde_diff_eq_of_isClosedDisc_finite hΔ₁_disc π.Γ.finite_N, htc₁]
  have hΔ₂_N_eq : Δ₂ ∩ π.Γ.N = tilde c₀ \ {n₁} := by
    rw [← tilde_diff_eq_of_isClosedDisc_finite hΔ₂_disc π.Γ.finite_N, htc₂]
  have hΔ₁_bd : Δ₁ ∩ π.Γ.N ⊆ discBd Δ₁ := by
    intro x hx
    have hxtc₀ : x ∈ tilde c₀ := (hΔ₁_N_eq ▸ hx).1
    exact disc_inter_discBd_subset_discBd (π.Γ.isClosedDisc_closure_cell hc₀) hΔ₁_disc hΔ₁_sub
      ⟨hx.1, (π.Γ.cell_disc c₀ hc₀).2.1 hxtc₀⟩
  have hΔ₂_bd : Δ₂ ∩ π.Γ.N ⊆ discBd Δ₂ := by
    intro x hx
    have hxtc₀ : x ∈ tilde c₀ := (hΔ₂_N_eq ▸ hx).1
    exact disc_inter_discBd_subset_discBd (π.Γ.isClosedDisc_closure_cell hc₀) hΔ₂_disc hΔ₂_sub
      ⟨hx.1, (π.Γ.cell_disc c₀ hc₀).2.1 hxtc₀⟩
  have hΔ₁_card : (Δ₁ ∩ π.Γ.N).ncard ≤ 3 := by
    rw [hΔ₁_N_eq]
    exact (ncard_le_ncard sdiff_subset (π.Γ.finite_tilde_cell hc₀)).trans
        (π.Γ.ncard_tilde_cell_le hc₀)
  have hΔ₂_card : (Δ₂ ∩ π.Γ.N).ncard ≤ 3 := by
    rw [hΔ₂_N_eq]
    exact (ncard_le_ncard sdiff_subset (π.Γ.finite_tilde_cell hc₀)).trans
        (π.Γ.ncard_tilde_cell_le hc₀)
  let Γ' : Painting π.S :=
    splitInternalCell π.Γ hc₀ hint₀ hΔ₁_disc hΔ₂_disc hΔ₁_sub hΔ₂_sub
      Subset.rfl π.Γ.finite_N (by simp) hΔ_inter_N hΔ₁_bd hΔ₂_bd hΔ₁_card hΔ₂_card
  have hC' : Γ'.C = insert c₁ (insert c₂ (π.Γ.C \ {c₀})) :=
    splitInternalCell_C π.Γ hc₀ hint₀ hΔ₁_disc hΔ₂_disc hΔ₁_sub hΔ₂_sub
      Subset.rfl π.Γ.finite_N (by simp) hΔ_inter_N hΔ₁_bd hΔ₂_bd hΔ₁_card hΔ₂_card
  have hc₁_sub_c₀ : c₁ ⊆ c₀ := by
    rw [← π.Γ.closure_cell_diff_N hc₀]
    exact sdiff_le_sdiff_right hΔ₁_sub
  have hc₂_sub_c₀ : c₂ ⊆ c₀ := by
    rw [← π.Γ.closure_cell_diff_N hc₀]
    exact sdiff_le_sdiff_right hΔ₂_sub
  have hc₁_ne : c₁.Nonempty :=
    (isPathConnected_of_isClosedDisc_finite_diff hΔ₁_disc sdiff_subset
      (π.Γ.finite_N.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩)).nonempty
  have hc₂_ne : c₂.Nonempty :=
    (isPathConnected_of_isClosedDisc_finite_diff hΔ₂_disc sdiff_subset
      (π.Γ.finite_N.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩)).nonempty
  have hc₁_disj_c₂ : Disjoint c₁ c₂ :=
    Set.disjoint_left.mpr fun x ⟨hx₁, hxN⟩ ⟨hx₂, _⟩ => hxN (hΔ_inter_N ⟨hx₁, hx₂⟩)
  have hc₁_ne_c₂ : c₁ ≠ c₂ := by
    rcases hc₁_ne with ⟨x, hx⟩
    exact fun h => Set.disjoint_left.mp hc₁_disj_c₂ hx (h ▸ hx)
  have hc₁_not_I₀ : ∀ d ∈ π.Γ.C \ {c₀}, d ≠ c₁ := by
    rintro d ⟨hd, hne₀⟩ rfl
    rcases hc₁_ne with ⟨x, hx⟩
    exact Set.disjoint_left.mp (π.Γ.cell_disjoint hd hc₀ hne₀) hx (hc₁_sub_c₀ hx)
  have hc₂_not_I₀ : ∀ d ∈ π.Γ.C \ {c₀}, d ≠ c₂ := by
    rintro d ⟨hd, hne₀⟩ rfl
    rcases hc₂_ne with ⟨x, hx⟩
    exact Set.disjoint_left.mp (π.Γ.cell_disjoint hd hc₀ hne₀) hx (hc₂_sub_c₀ hx)
  have hint₁ : ¬ (c₁ ∩ bd π.S).Nonempty :=
    fun h => hint₀ (h.mono (inter_subset_inter_left _ hc₁_sub_c₀))
  have hint₂ : ¬ (c₂ ∩ bd π.S).Nonempty :=
    fun h => hint₀ (h.mono (inter_subset_inter_left _ hc₂_sub_c₀))
  have hc₁_C' : c₁ ∈ Γ'.C := hC'.symm ▸ Or.inl rfl
  have hc₂_C' : c₂ ∈ Γ'.C := hC'.symm ▸ Or.inr (Or.inl rfl)
  let cellG : Set π.S → Hypergraph α β := fun c =>
    if c = c₁ then A₁ else if c = c₂ then A₂ else π.cellGraph c
  have hcellG_c₁ : cellG c₁ = A₁ := by simp [cellG]
  have hcellG_c₂ : cellG c₂ = A₂ := by simp [cellG, hc₁_ne_c₂.symm]
  have hcellG_other : ∀ d ∈ π.Γ.C \ {c₀}, cellG d = π.cellGraph d := fun d hd => by
    simp [cellG, hc₁_not_I₀ d hd, hc₂_not_I₀ d hd]
  have hcellG_le : ∀ c ∈ Γ'.C, cellG c ≤ G := by
    intro c hc
    rw [hC'] at hc
    rcases hc with rfl | rfl | hd
    · rw [hcellG_c₁]; exact hA₁_le.trans (π.cellGraph_le c₀ hc₀)
    · rw [hcellG_c₂]; exact hA₂_le.trans (π.cellGraph_le c₀ hc₀)
    · rw [hcellG_other c hd]; exact π.cellGraph_le c hd.1
  have hp5_aux : ∀ c ∈ Γ'.C, ¬ (c ∩ bd π.S).Nonempty → ∀ v ∈ (cellG c).vertexSet,
      (∃ d ∈ Γ'.C, d ≠ c ∧ v ∈ (cellG d).vertexSet) → v ∈ π.nodeVertex '' (tilde c ∩ π.domγ) := by
    intro c hc hint v hvc ⟨d, hd, hne_dc, hvd⟩
    rw [hC'] at hc hd
    rcases hc with rfl | rfl | hcI
    · rw [hcellG_c₁] at hvc
      change v ∈ π.nodeVertex '' (tilde c₁ ∩ π.domγ)
      rw [htc₁, hdom, inter_eq_left.mpr (sdiff_subset.trans (π.Γ.tilde_subset_N hc₀))]
      rcases hd with rfl | rfl | hdI
      · exact (hne_dc rfl).elim
      · rw [hcellG_c₂] at hvd
        obtain ⟨n, ⟨hn_tc, hn_not_pair⟩, rfl⟩ := hA_inter_V ⟨hvc, hvd⟩
        exact ⟨n, ⟨hn_tc, fun h => hn_not_pair (Or.inr h)⟩, rfl⟩
      · rw [hcellG_other d hdI] at hvd
        obtain ⟨n, ⟨hn_tc, _⟩, rfl⟩ :=
          π.p5 c₀ hc₀ hint₀ v (hA₁_le.vertexSet_subset hvc) ⟨d, hdI.1, hdI.2, hvd⟩
        have hnn₂ : n ≠ n₂ := fun h => hA₁_not_n₂ (h ▸ hvc)
        exact ⟨n, ⟨hn_tc, hnn₂⟩, rfl⟩
    · rw [hcellG_c₂] at hvc
      change v ∈ π.nodeVertex '' (tilde c₂ ∩ π.domγ)
      rw [htc₂, hdom, inter_eq_left.mpr (sdiff_subset.trans (π.Γ.tilde_subset_N hc₀))]
      rcases hd with rfl | rfl | hdI
      · rw [hcellG_c₁] at hvd
        obtain ⟨n, ⟨hn_tc, hn_not_pair⟩, rfl⟩ := hA_inter_V ⟨hvd, hvc⟩
        exact ⟨n, ⟨hn_tc, fun h => hn_not_pair (Or.inl h)⟩, rfl⟩
      · exact (hne_dc rfl).elim
      · rw [hcellG_other d hdI] at hvd
        obtain ⟨n, ⟨hn_tc, _⟩, rfl⟩ :=
          π.p5 c₀ hc₀ hint₀ v (hA₂_le.vertexSet_subset hvc) ⟨d, hdI.1, hdI.2, hvd⟩
        have hnn₁ : n ≠ n₁ := fun h => hA₂_not_n₁ (h ▸ hvc)
        exact ⟨n, ⟨hn_tc, hnn₁⟩, rfl⟩
    · rw [hcellG_other c hcI] at hvc
      rcases hd with rfl | rfl | hdI
      · rw [hcellG_c₁] at hvd
        exact π.p5 c hcI.1 hint v hvc ⟨c₀, hc₀, Ne.symm hcI.2, hA₁_le.vertexSet_subset hvd⟩
      · rw [hcellG_c₂] at hvd
        exact π.p5 c hcI.1 hint v hvc ⟨c₀, hc₀, Ne.symm hcI.2, hA₂_le.vertexSet_subset hvd⟩
      · rw [hcellG_other d hdI] at hvd
        exact π.p5 c hcI.1 hint v hvc ⟨d, hdI.1, hne_dc, hvd⟩
  let π' : Portrayal G :=
    { S := π.S
      top := π.top
      isSurface := π.isSurface
      connected := π.connected
      Γ := Γ'
      cellGraph := cellG
      borderSet := π.borderSet
      domγ := π.domγ
      nodeVertex := π.nodeVertex
      cellGraph_le := hcellG_le
      borderSet_subset := π.borderSet_subset
      domγ_subset := π.domγ_subset
      nodeVertex_mem := π.nodeVertex_mem
      nodeVertex_injOn := π.nodeVertex_injOn
      p1_vertex := fun v hv => by
        obtain ⟨c, hc, hvc⟩ := π.p1_vertex v hv
        by_cases hcc₀ : c = c₀
        · subst hcc₀
          rw [← hA_union_V] at hvc
          rcases hvc with hv₁ | hv₂
          · exact ⟨c₁, hc₁_C', hcellG_c₁.symm ▸ hv₁⟩
          · exact ⟨c₂, hc₂_C', hcellG_c₂.symm ▸ hv₂⟩
        · exact ⟨c, hC'.symm ▸ Or.inr (Or.inr ⟨hc, hcc₀⟩),
            (hcellG_other c ⟨hc, hcc₀⟩).symm ▸ hvc⟩
      p1_edge := fun e he => by
        obtain ⟨c, hc, hec⟩ := π.p1_edge e he
        by_cases hcc₀ : c = c₀
        · subst hcc₀
          rw [← hA_union_E] at hec
          rcases hec with he₁ | he₂
          · exact ⟨c₁, hc₁_C', hcellG_c₁.symm ▸ he₁⟩
          · exact ⟨c₂, hc₂_C', hcellG_c₂.symm ▸ he₂⟩
        · exact ⟨c, hC'.symm ▸ Or.inr (Or.inr ⟨hc, hcc₀⟩),
            (hcellG_other c ⟨hc, hcc₀⟩).symm ▸ hec⟩
      p1_disjoint := fun d₁ hd₁ d₂ hd₂ hne => by
        rw [hC'] at hd₁ hd₂
        rcases hd₁ with rfl | rfl | hd₁I <;> rcases hd₂ with rfl | rfl | hd₂I
        · exact (hne rfl).elim
        · rw [hcellG_c₁, hcellG_c₂]; exact hA_disj_E
        · rw [hcellG_c₁, hcellG_other d₂ hd₂I]
          exact (π.p1_disjoint c₀ hc₀ d₂ hd₂I.1 (Ne.symm hd₂I.2)).mono_left hA₁_le.edgeSet_subset
        · rw [hcellG_c₂, hcellG_c₁]; exact hA_disj_E.symm
        · exact (hne rfl).elim
        · rw [hcellG_c₂, hcellG_other d₂ hd₂I]
          exact (π.p1_disjoint c₀ hc₀ d₂ hd₂I.1 (Ne.symm hd₂I.2)).mono_left hA₂_le.edgeSet_subset
        · rw [hcellG_other d₁ hd₁I, hcellG_c₁]
          exact (π.p1_disjoint d₁ hd₁I.1 c₀ hc₀ hd₁I.2).mono_right hA₁_le.edgeSet_subset
        · rw [hcellG_other d₁ hd₁I, hcellG_c₂]
          exact (π.p1_disjoint d₁ hd₁I.1 c₀ hc₀ hd₁I.2).mono_right hA₂_le.edgeSet_subset
        · rw [hcellG_other d₁ hd₁I, hcellG_other d₂ hd₂I]
          exact π.p1_disjoint d₁ hd₁I.1 d₂ hd₂I.1 hne
      p2 := fun c hc n hn => by
        rw [hC'] at hc
        rcases hc with rfl | rfl | hcI
        · rw [hcellG_c₁]
          exact hA₁_tc n (htc₁ ▸ hn.1)
        · rw [hcellG_c₂]
          exact hA₂_tc n (htc₂ ▸ hn.1)
        · rw [hcellG_other c hcI]
          exact π.p2 c hcI.1 n hn
      p3_notMem := π.p3_notMem
      p3_subset := fun c hc hbd n hn => by
        rw [hC'] at hc
        rcases hc with rfl | rfl | hcI
        · exact (hint₁ hbd).elim
        · exact (hint₂ hbd).elim
        · rw [hcellG_other c hcI]
          exact π.p3_subset c hcI.1 hbd n hn
      p4_disjoint := π.p4_disjoint
      p4_notMem := π.p4_notMem
      p5 := hp5_aux
      p6 := fun c hc hbd v hvc ⟨d, hd, hne_dc, hvd⟩ => by
        rw [hC'] at hc hd
        rcases hc with rfl | rfl | hcI
        · exact (hint₁ hbd).elim
        · exact (hint₂ hbd).elim
        · rw [hcellG_other c hcI] at hvc
          rcases hd with rfl | rfl | hdI
          · rw [hcellG_c₁] at hvd
            exact π.p6 c hcI.1 hbd v hvc ⟨c₀, hc₀, Ne.symm hcI.2, hA₁_le.vertexSet_subset hvd⟩
          · rw [hcellG_c₂] at hvd
            exact π.p6 c hcI.1 hbd v hvc ⟨c₀, hc₀, Ne.symm hcI.2, hA₂_le.vertexSet_subset hvd⟩
          · rw [hcellG_other d hdI] at hvd
            exact π.p6 c hcI.1 hbd v hvc ⟨d, hdI.1, hne_dc, hvd⟩
      p7 := π.p7 }
  have hπ'_central : π'.IsCentral 𝒯 := by
    intro c hc
    change IsSmallWrt 𝒯 (cellG c)
    have hcases : c ∈ insert c₁ (insert c₂ (π.Γ.C \ {c₀})) := hC' ▸ hc
    rcases hcases with rfl | rfl | hcI
    · have hatt_sub : attachments G (cellG c₁) ⊆ π.nodeVertex '' (tilde c₁ ∩ π.domγ) := by
        rintro v ⟨hvc₁, e, ⟨heG, he_not⟩, hinc⟩
        obtain ⟨d, hd, hed⟩ := π'.p1_edge e heG
        have hd_ne : d ≠ c₁ := fun h => he_not (h ▸ hed)
        have hvd : v ∈ (cellG d).vertexSet := by
          have hends := (π'.cellGraph_le d hd).ends_eq e hed
          exact (cellG d).vertex_mem_of_inc
              (by change v ∈ (cellG d).ends e; rw [← hends]; exact hinc)
        exact hp5_aux c₁ hc₁_C' hint₁ v hvc₁ ⟨d, hd, hd_ne, hvd⟩
      have hfin_tc₁ : (tilde c₁).Finite := Γ'.finite_tilde_cell hc₁_C'
      have hfin_dom : (tilde c₁ ∩ π.domγ).Finite := hfin_tc₁.inter_of_left _
      have hatt_lt : (attachments G (cellG c₁)).ncard < θ := by
        have h1 := ncard_le_ncard hatt_sub (hfin_dom.image π.nodeVertex)
        have h2 := ncard_image_le (f := π.nodeVertex) hfin_dom
        have h3 := ncard_le_ncard (inter_subset_left : tilde c₁ ∩ π.domγ ⊆ tilde c₁) hfin_tc₁
        have h4 := Γ'.ncard_tilde_cell_le hc₁_C'
        omega
      exact IsSmallWrt.mono h𝒯 (hcentral c₀ hc₀) (hcellG_c₁ ▸ hA₁_le) hatt_lt
    · have hatt_sub : attachments G (cellG c₂) ⊆ π.nodeVertex '' (tilde c₂ ∩ π.domγ) := by
        rintro v ⟨hvc₂, e, ⟨heG, he_not⟩, hinc⟩
        obtain ⟨d, hd, hed⟩ := π'.p1_edge e heG
        have hd_ne : d ≠ c₂ := fun h => he_not (h ▸ hed)
        have hvd : v ∈ (cellG d).vertexSet := by
          have hends := (π'.cellGraph_le d hd).ends_eq e hed
          exact (cellG d).vertex_mem_of_inc
              (by change v ∈ (cellG d).ends e; rw [← hends]; exact hinc)
        exact hp5_aux c₂ hc₂_C' hint₂ v hvc₂ ⟨d, hd, hd_ne, hvd⟩
      have hfin_tc₂ : (tilde c₂).Finite := Γ'.finite_tilde_cell hc₂_C'
      have hfin_dom : (tilde c₂ ∩ π.domγ).Finite := hfin_tc₂.inter_of_left _
      have hatt_lt : (attachments G (cellG c₂)).ncard < θ := by
        have h1 := ncard_le_ncard hatt_sub (hfin_dom.image π.nodeVertex)
        have h2 := ncard_image_le (f := π.nodeVertex) hfin_dom
        have h3 := ncard_le_ncard (inter_subset_left : tilde c₂ ∩ π.domγ ⊆ tilde c₂) hfin_tc₂
        have h4 := Γ'.ncard_tilde_cell_le hc₂_C'
        omega
      exact IsSmallWrt.mono h𝒯 (hcentral c₀ hc₀) (hcellG_c₂ ▸ hA₂_le) hatt_lt
    · rw [hcellG_other c hcI]
      exact hcentral c hcI.1
  have hπ'_warpAt : ∀ Θ ∈ cuffs π.S, π'.warpAt Θ = π.warpAt Θ := by
    intro Θ hΘ
    have hΘ_bd : Θ ⊆ bd π.S := by
      rcases hΘ with ⟨x₀, _, rfl⟩
      exact connectedComponentIn_subset (bd π.S) x₀
    have hcw_eq : ∀ c ∈ π.Γ.C \ {c₀}, (c ∩ Θ).Nonempty → π'.cellWarp c = π.cellWarp c := by
      intro c hcI _
      change sInf {q | π'.CellWarpLE c q} = sInf {q | π.CellWarpLE c q}
      congr 1; ext q
      change (∀ n₁ ∈ tilde c, ∀ n₂ ∈ tilde c, n₁ ≠ n₂ →
          (π.borderSet n₁).ncard ≤ q ∧ (π.borderSet n₂).ncard ≤ q ∧
          ((π.borderPlus n₁).ncard = q + 1 → (π.borderPlus n₂).ncard = q + 1 →
            Portrayal.LinkagePairs (cellG c).skeleton (π.borderPlus n₁) (π.borderPlus n₂)
              (q + 1) (π.nodeVertex n₁) (π.nodeVertex n₂))) ↔ _
      rw [hcellG_other c hcI]
      rfl
    change sSup {p | ∃ c ∈ Γ'.C, (c ∩ Θ).Nonempty ∧ p = π'.cellWarp c} =
      sSup {p | ∃ c ∈ π.Γ.C, (c ∩ Θ).Nonempty ∧ p = π.cellWarp c}
    congr 1; ext q
    constructor
    · rintro ⟨c, hc', hcΘ, rfl⟩
      have hbd_c : (c ∩ bd π.S).Nonempty := hcΘ.mono (inter_subset_inter_right _ hΘ_bd)
      rw [hC'] at hc'
      rcases hc' with rfl | rfl | hcI
      · exact (hint₁ hbd_c).elim
      · exact (hint₂ hbd_c).elim
      · exact ⟨c, hcI.1, hcΘ, hcw_eq c hcI hcΘ⟩
    · rintro ⟨c, hc_C, hcΘ, rfl⟩
      have hbd_c : (c ∩ bd π.S).Nonempty := hcΘ.mono (inter_subset_inter_right _ hΘ_bd)
      have hcc₀ : c ≠ c₀ := fun h => hint₀ (h ▸ hbd_c)
      exact ⟨c, hC'.symm ▸ Or.inr (Or.inr ⟨hc_C, hcc₀⟩), hcΘ, (hcw_eq c ⟨hc_C, hcc₀⟩ hcΘ).symm⟩
  have hπ'_res : π'.Resembles π := by
    refine ⟨Homeomorph.refl π.S, fun Θ hΘ => ?_⟩
    rw [Homeomorph.refl_apply, image_id]
    exact hπ'_warpAt Θ hΘ
  have htc₀_le3 : (tilde c₀).ncard ≤ 3 := π.Γ.ncard_tilde_cell_le hc₀
  let k₀ : Fin 6 := ⟨3 - (tilde c₀).ncard, by omega⟩
  have hk₀_lt : π'.truth k₀ < π.truth k₀ := by
    have htc₁_card : (tilde c₁).ncard = (tilde c₀).ncard - 1 := by
      rw [show tilde c₁ = tilde c₀ \ {n₂} from htc₁, ncard_sdiff_singleton_of_mem hn₂]
    have htc₂_card : (tilde c₂).ncard = (tilde c₀).ncard - 1 := by
      rw [show tilde c₂ = tilde c₀ \ {n₁} from htc₂, ncard_sdiff_singleton_of_mem hn₁]
    have hk₀_lt4 : k₀.val < 4 := by dsimp [k₀]; omega
    simp only [Portrayal.truth, π', hk₀_lt4, ↓reduceIte]
    have hm_eq : 3 - k₀.val = (tilde c₀).ncard := by dsimp [k₀]; omega
    have hset_eq :
        {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀.val} =
        {c ∈ π.Γ.C \ {c₀} | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀.val} := by
      rw [hC']
      ext d
      simp only [mem_sep_iff, mem_insert_iff]
      constructor
      · rintro ⟨rfl | rfl | hdI, hint_d, hcard_d⟩
        · omega
        · omega
        · exact ⟨hdI, hint_d, hcard_d⟩
      · rintro ⟨hdI, hint_d, hcard_d⟩
        exact ⟨Or.inr (Or.inr hdI), hint_d, hcard_d⟩
    rw [hset_eq]
    have hssub : {c ∈ π.Γ.C \ {c₀} | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀.val} ⊂
        {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀.val} := by
      refine ⟨fun d hd => ⟨hd.1.1, hd.2⟩, fun h => ?_⟩
      have hc₀_mem : c₀ ∈ {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀.val} :=
        ⟨hc₀, hint₀, hm_eq.symm⟩
      exact (h hc₀_mem).1.2 rfl
    exact ncard_lt_ncard hssub (π.Γ.finite_cells.subset fun _ hd => hd.1)
  have hπ'_truer : π'.IsTruer π := by
    have htc₁_card : (tilde c₁).ncard = (tilde c₀).ncard - 1 := by
      rw [show tilde c₁ = tilde c₀ \ {n₂} from htc₁, ncard_sdiff_singleton_of_mem hn₂]
    have htc₂_card : (tilde c₂).ncard = (tilde c₀).ncard - 1 := by
      rw [show tilde c₂ = tilde c₀ \ {n₁} from htc₂, ncard_sdiff_singleton_of_mem hn₁]
    have hset_eq : ∀ m : ℕ, (tilde c₀).ncard ≤ m →
        {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = m} =
        {c ∈ π.Γ.C \ {c₀} | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = m} := by
      intro m hm
      rw [hC']
      ext d
      simp only [mem_sep_iff, mem_insert_iff]
      constructor
      · rintro ⟨rfl | rfl | hdI, hint_d, hcard_d⟩
        · omega
        · omega
        · exact ⟨hdI, hint_d, hcard_d⟩
      · rintro ⟨hdI, hint_d, hcard_d⟩
        exact ⟨Or.inr (Or.inr hdI), hint_d, hcard_d⟩
    refine ⟨k₀, fun i hi => ?_, hk₀_lt⟩
    have hi_lt : i.val < 3 - (tilde c₀).ncard := hi
    have hi4 : i.val < 4 := by omega
    simp only [Portrayal.truth, π', hi4, ↓reduceIte]
    rw [hset_eq (3 - i.val) (by omega)]
    congr 1; ext d
    simp only [mem_sep_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨⟨hd, _⟩, h⟩ => ⟨hd, h⟩,
      fun ⟨hd, hint_d, hcard_d⟩ => ⟨⟨hd, fun hEq => by subst hEq; omega⟩, hint_d, hcard_d⟩⟩
  refine ⟨π', hπ'_central, hπ'_res, hπ'_truer, fun h3 => ⟨?_, fun w hw => ?_⟩⟩
  · have hk0 : k₀ = 0 := by ext; simp [k₀, h3]
    exact hk0 ▸ hk₀_lt
  · refine ⟨Homeomorph.refl π.S, fun Θ hΘ => ?_⟩
    rw [Homeomorph.refl_apply, image_id, hπ'_warpAt Θ hΘ, hw Θ hΘ]

/-- **Graph Minors XVII, (9.1)** (page 183):
"Let $c_0$ be an internal cell, and let $v_1, v_2 \in \gamma(\tilde{c}_0)$. Then there is a path in
$\alpha(c_0)^*$ from $v_1$ to $v_2$ with no other vertex in $\gamma(\tilde{c}_0)$." -/
theorem theorem_9_1_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) (hint₀ : ¬ (c₀ ∩ bd π.S).Nonempty)
    {n₁ n₂ : π.S} (hn₁ : n₁ ∈ tilde c₀) (hn₂ : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂) :
    ∃ L : PathFromTo (π.cellGraph c₀).skeleton {π.nodeVertex n₁} {π.nodeVertex n₂},
      ∀ z ∈ L.walk.support, z ∈ π.nodeVertex '' tilde c₀ →
        z = π.nodeVertex n₁ ∨ z = π.nodeVertex n₂ := by
  classical
  by_contra hno_path
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  obtain ⟨_, h82_card, _⟩ :=
    theorem_8_2_proof h𝒯 π htrue hred hwarp hθ
  have htc₀_ge2 : 2 ≤ (tilde c₀).ncard := h82_card c₀ hc₀
  have htc₀_dom : tilde c₀ ⊆ π.domγ := hdom ▸ π.Γ.tilde_subset_N hc₀
  set v₁ := π.nodeVertex n₁
  set v₂ := π.nodeVertex n₂
  have hv₁_mem : v₁ ∈ (π.cellGraph c₀).vertexSet :=
    π.p2 c₀ hc₀ n₁ ⟨hn₁, htc₀_dom hn₁⟩
  have hv₂_mem : v₂ ∈ (π.cellGraph c₀).vertexSet :=
    π.p2 c₀ hc₀ n₂ ⟨hn₂, htc₀_dom hn₂⟩
  let H₀ := π.cellGraph c₀
  let K : Set α := (π.nodeVertex '' tilde c₀) \ {v₁, v₂}
  have hK_sub : K ⊆ H₀.vertexSet := by
    rintro _ ⟨⟨n, hn_tc, rfl⟩, _⟩
    exact π.p2 c₀ hc₀ n ⟨hn_tc, htc₀_dom hn_tc⟩
  let X₁ : Set α :=
    {z ∈ H₀.vertexSet \ K | ∃ w : H₀.skeleton.Walk v₁ z, ∀ u ∈ w.support, u ∉ K}
  have hv₁_not_K : v₁ ∉ K := fun h => h.2 (Or.inl rfl)
  have hv₂_not_K : v₂ ∉ K := fun h => h.2 (Or.inr rfl)
  have hv₁_X₁ : v₁ ∈ X₁ := by
    refine ⟨⟨hv₁_mem, hv₁_not_K⟩, SimpleGraph.Walk.nil, ?_⟩
    intro u hu
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    subst hu
    exact hv₁_not_K
  have hv₂_not_X₁ : v₂ ∉ X₁ := by
    rintro ⟨_, w, hw⟩
    apply hno_path
    refine ⟨⟨v₁, v₂, w.toPath, w.toPath.property, rfl, rfl⟩, ?_⟩
    intro z hz hz_img
    by_contra hnot
    exact hw z (SimpleGraph.Walk.support_toPath_subset_support w hz) ⟨hz_img, hnot⟩
  have hedge_X₁ : ∀ e ∈ H₀.edgeSet, (∃ x ∈ X₁, H₀.Inc e x) →
      ∀ y, H₀.Inc e y → y ∈ X₁ ∪ K := by
    rintro e _ ⟨x, ⟨⟨hxV, hx_not_K⟩, w, hw⟩, hx_inc⟩ y hy_inc
    have hyV : y ∈ H₀.vertexSet := H₀.vertex_mem_of_inc hy_inc
    by_cases hyK : y ∈ K
    · exact Or.inr hyK
    · left
      by_cases hyx : y = x
      · subst hyx; exact ⟨⟨hxV, hx_not_K⟩, w, hw⟩
      · have hadj : H₀.skeleton.Adj x y := ⟨Ne.symm hyx, e, hx_inc, hy_inc⟩
        refine ⟨⟨hyV, hyK⟩, w.concat hadj, ?_⟩
        intro u hu
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
        rcases hu with huw | rfl
        · exact hw u huw
        · exact hyK
  let A₁ : Hypergraph α β :=
    { vertexSet := X₁ ∪ K
      edgeSet := {e ∈ H₀.edgeSet | ∃ x ∈ X₁, H₀.Inc e x}
      incSet := Hypergraph.incOf fun e y => (e ∈ H₀.edgeSet ∧ ∃ x ∈ X₁, H₀.Inc e x) ∧ H₀.Inc e y
      vertex_mem_of_inc := fun e y ⟨⟨he, hx⟩, hy⟩ => hedge_X₁ e he hx y hy
      edge_mem_of_inc := fun _ _ h => h.1
      vertexSet_finite := H₀.vertexSet_finite.subset (union_subset (fun _ hx => hx.1.1) hK_sub)
      edgeSet_finite := H₀.edgeSet_finite.subset (sep_subset _ _) }
  let A₂ : Hypergraph α β :=
    { vertexSet := H₀.vertexSet \ X₁
      edgeSet := {e ∈ H₀.edgeSet | ¬ ∃ x ∈ X₁, H₀.Inc e x}
      incSet := Hypergraph.incOf fun e y => (e ∈ H₀.edgeSet ∧ ¬ ∃ x ∈ X₁, H₀.Inc e x) ∧ H₀.Inc e y
      vertex_mem_of_inc := fun _ y ⟨⟨_, hnot⟩, hy⟩ => ⟨H₀.vertex_mem_of_inc hy, fun hyX₁ =>
          hnot ⟨y, hyX₁, hy⟩⟩
      edge_mem_of_inc := fun _ _ h => h.1
      vertexSet_finite := H₀.vertexSet_finite.subset sdiff_subset
      edgeSet_finite := H₀.edgeSet_finite.subset (sep_subset _ _) }
  have hA₁_le : A₁ ≤ H₀ :=
    ⟨union_subset (fun _ hx => hx.1.1) hK_sub, sep_subset _ _, fun e he => by
      ext y; exact ⟨fun hy => ⟨he, hy⟩, fun hy => hy.2⟩⟩
  have hA₂_le : A₂ ≤ H₀ :=
    ⟨sdiff_subset, sep_subset _ _, fun e he => by
      ext y; exact ⟨fun hy => ⟨he, hy⟩, fun hy => hy.2⟩⟩
  have hA_union_V : A₁.vertexSet ∪ A₂.vertexSet = H₀.vertexSet := by
    refine Subset.antisymm
        (union_subset hA₁_le.vertexSet_subset hA₂_le.vertexSet_subset) fun v hv => ?_
    by_cases hvX₁ : v ∈ X₁
    · exact Or.inl (Or.inl hvX₁)
    · exact Or.inr ⟨hv, hvX₁⟩
  have hA_union_E : A₁.edgeSet ∪ A₂.edgeSet = H₀.edgeSet := by
    ext e
    simp only [A₁, A₂, mem_union, mem_sep_iff]
    refine ⟨fun h => h.elim And.left And.left, fun he => ?_⟩
    by_cases h : ∃ x ∈ X₁, H₀.Inc e x
    · exact Or.inl ⟨he, h⟩
    · exact Or.inr ⟨he, h⟩
  have hA_disj_E : Disjoint A₁.edgeSet A₂.edgeSet :=
    Set.disjoint_left.mpr fun _ he₁ he₂ => he₂.2 he₁.2
  have hA₁_tc : ∀ n ∈ tilde c₀ \ {n₂}, π.nodeVertex n ∈ A₁.vertexSet := by
    rintro n ⟨hn_tc, hnn₂⟩
    by_cases hnn₁ : n = n₁
    · subst hnn₁; exact Or.inl hv₁_X₁
    · right
      refine ⟨⟨n, hn_tc, rfl⟩, ?_⟩
      rintro (hEq | hEq)
      · exact hnn₁ (π.nodeVertex_injOn (htc₀_dom hn_tc) (htc₀_dom hn₁) hEq)
      · exact hnn₂ (π.nodeVertex_injOn (htc₀_dom hn_tc) (htc₀_dom hn₂) hEq)
  have hA₂_tc : ∀ n ∈ tilde c₀ \ {n₁}, π.nodeVertex n ∈ A₂.vertexSet := by
    rintro n ⟨hn_tc, hnn₁⟩
    by_cases hnn₂ : n = n₂
    · subst hnn₂; exact ⟨hv₂_mem, hv₂_not_X₁⟩
    · have hnK : π.nodeVertex n ∈ K := by
        refine ⟨⟨n, hn_tc, rfl⟩, ?_⟩
        rintro (hEq | hEq)
        · exact hnn₁ (π.nodeVertex_injOn (htc₀_dom hn_tc) (htc₀_dom hn₁) hEq)
        · exact hnn₂ (π.nodeVertex_injOn (htc₀_dom hn_tc) (htc₀_dom hn₂) hEq)
      exact ⟨hK_sub hnK, fun hX₁ => hX₁.1.2 hnK⟩
  have hA₁_not_n₂ : π.nodeVertex n₂ ∉ A₁.vertexSet := by
    rintro (hX₁ | hK)
    · exact hv₂_not_X₁ hX₁
    · exact hv₂_not_K hK
  have hA₂_not_n₁ : π.nodeVertex n₁ ∉ A₂.vertexSet := fun h => h.2 hv₁_X₁
  have hA_inter_V : A₁.vertexSet ∩ A₂.vertexSet ⊆ π.nodeVertex '' (tilde c₀ \ {n₁, n₂}) := by
    rintro z ⟨hX₁ | ⟨⟨n, hn_tc, rfl⟩, hnot_pair⟩, _, hnot_X₁⟩
    · exact (hnot_X₁ hX₁).elim
    · refine ⟨n, ⟨hn_tc, ?_⟩, rfl⟩
      rintro (rfl | rfl)
      · exact hnot_pair (Or.inl rfl)
      · exact hnot_pair (Or.inr rfl)
  obtain ⟨π', hπ'_central, hπ'_res, hπ'_truer, _⟩ :=
    exists_truer_of_splitInternalCell h𝒯 (by omega) π htrue.1 hdom hc₀ hint₀ htc₀_ge2
      hn₁ hn₂ hne hA₁_le hA₂_le hA_union_V hA_union_E hA_disj_E
      hA₁_tc hA₂_tc hA₁_not_n₂ hA₂_not_n₁ hA_inter_V
  exact htrue.2.2 π' hπ'_central hπ'_truer hπ'_res

/-! ## 2. Three-Ended Internal Cell Separation: (9.2) (Page 184) -/

theorem exists_subdisc_inter_discBd_eq_pair {S : Type*} [TopologicalSpace S] [T2Space S]
    {D : Set S} (hD : IsClosedDisc D) {s t : S}
    (hs : s ∈ discBd D) (ht : t ∈ discBd D) (hst : s ≠ t) :
    ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ D ∧ s ∈ Δ ∧ t ∈ Δ ∧ Δ ∩ discBd D = {s, t} := by
  obtain ⟨F₁, hF₁_sub, hF₁_line, hF₁_bd, _⟩ :=
    exists_chord_in_closedDisc hD hs ht hst
  obtain ⟨B₁, B₂, G₁, G₂, _, hB_comp, hG₁_disc, _, hG_union, hG_inter, hG₁_bd, _, _⟩ :=
    disc_iArc D F₁ s t hD hF₁_sub hst hF₁_line hF₁_bd
  have hG₁_sub : G₁ ⊆ D := hG_union ▸ subset_union_left
  have hF₁_G₁ : F₁ ⊆ G₁ := hG_inter ▸ inter_subset_left
  have hs_F₁ : s ∈ F₁ := by
    have : s ∈ F₁ ∩ discBd D := by rw [hF₁_bd]; exact Or.inl rfl
    exact this.1
  have ht_F₁ : t ∈ F₁ := by
    have : t ∈ F₁ ∩ discBd D := by rw [hF₁_bd]; exact Or.inr rfl
    exact this.1
  have hs_bdG₁ : s ∈ discBd G₁ := hG₁_bd ▸ Or.inr hs_F₁
  have ht_bdG₁ : t ∈ discBd G₁ := hG₁_bd ▸ Or.inr ht_F₁
  have hB₁_mem : B₁ ∈ componentsIn (discBd D \ {s, t}) := by rw [hB_comp]; exact Or.inl rfl
  rcases hB₁_mem with ⟨x₁, hx₁_diff, hB₁_eq⟩
  have hB₁_sub_diff : B₁ ⊆ discBd G₁ \ {s, t} := by
    intro x hxB₁
    have hx_bdD : x ∈ discBd D \ {s, t} := by
      rw [← hB₁_eq] at hxB₁
      exact connectedComponentIn_subset (discBd D \ {s, t}) x₁ hxB₁
    exact ⟨hG₁_bd ▸ Or.inl hxB₁, hx_bdD.2⟩
  have hx₁_B₁ : x₁ ∈ B₁ := hB₁_eq ▸ mem_connectedComponentIn hx₁_diff
  have hB₁_preconn : IsPreconnected B₁ := hB₁_eq ▸ isPreconnected_connectedComponentIn
  obtain ⟨F₂, hF₂_sub, hF₂_line, hF₂_bd, _⟩ :=
    exists_chord_in_closedDisc hG₁_disc hs_bdG₁ ht_bdG₁ hst
  obtain ⟨C₁, C₂, H₁, H₂, hC_ne, hC_comp, hH₁_disc, hH₂_disc, hH_union, hH_inter,
    hH₁_bd, hH₂_bd, _⟩ :=
    disc_iArc G₁ F₂ s t hG₁_disc hF₂_sub hst hF₂_line hF₂_bd
  have hs_F₂ : s ∈ F₂ := by
    have : s ∈ F₂ ∩ discBd G₁ := by rw [hF₂_bd]; exact Or.inl rfl
    exact this.1
  have ht_F₂ : t ∈ F₂ := by
    have : t ∈ F₂ ∩ discBd G₁ := by rw [hF₂_bd]; exact Or.inr rfl
    exact this.1
  have hx₁_diffG₁ : x₁ ∈ discBd G₁ \ {s, t} := hB₁_sub_diff hx₁_B₁
  have hcomp_mem : connectedComponentIn (discBd G₁ \ {s, t}) x₁ ∈ ({C₁, C₂} : Set (Set S)) := by
    rw [← hC_comp]
    exact ⟨x₁, hx₁_diffG₁, rfl⟩
  have hB₁_in_comp : B₁ ⊆ connectedComponentIn (discBd G₁ \ {s, t}) x₁ :=
    hB₁_preconn.subset_connectedComponentIn hx₁_B₁ hB₁_sub_diff
  have hC₁_mem : C₁ ∈ componentsIn (discBd G₁ \ {s, t}) := by rw [hC_comp]; exact Or.inl rfl
  have hC₂_mem : C₂ ∈ componentsIn (discBd G₁ \ {s, t}) := by rw [hC_comp]; exact Or.inr rfl
  have hC_disj : Disjoint C₁ C₂ := by
    rcases hC₁_mem with ⟨y₁, hy₁, rfl⟩
    rcases hC₂_mem with ⟨y₂, hy₂, rfl⟩
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hC_ne ?_
    rw [connectedComponentIn_eq hz₁, connectedComponentIn_eq hz₂]
  have hchoose_H : ∃ C Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ G₁ ∧ F₂ ⊆ Δ ∧
      discBd Δ = C ∪ F₂ ∧ Disjoint C B₁ := by
    rcases hcomp_mem with hEq | hEq
    · refine ⟨C₂, H₂, hH₂_disc, hH_union ▸ subset_union_right, ?_, hH₂_bd, ?_⟩
      · rw [← hH_inter]; exact inter_subset_right
      · exact hC_disj.symm.mono_right (hEq ▸ hB₁_in_comp)
    · have hEq' : connectedComponentIn (discBd G₁ \ {s, t}) x₁ = C₂ := hEq
      refine ⟨C₁, H₁, hH₁_disc, hH_union ▸ subset_union_left, ?_, hH₁_bd, ?_⟩
      · rw [← hH_inter]; exact inter_subset_left
      · exact hC_disj.mono_right (hEq' ▸ hB₁_in_comp)
  obtain ⟨C, Δ, hΔ_disc, hΔ_sub_G₁, hF₂_Δ, hΔ_bd, hC_disj_B₁⟩ := hchoose_H
  have hΔ_sub : Δ ⊆ D := hΔ_sub_G₁.trans hG₁_sub
  refine ⟨Δ, hΔ_disc, hΔ_sub, hF₂_Δ hs_F₂, hF₂_Δ ht_F₂, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxΔ, hx_bdD⟩
    have hx_bdG₁ : x ∈ discBd G₁ :=
      disc_inter_discBd_subset_discBd hD hG₁_disc hG₁_sub ⟨hΔ_sub_G₁ hxΔ, hx_bdD⟩
    have hx_bdΔ : x ∈ discBd Δ :=
      disc_inter_discBd_subset_discBd hD hΔ_disc hΔ_sub ⟨hxΔ, hx_bdD⟩
    rw [hΔ_bd] at hx_bdΔ
    rcases hx_bdΔ with hxC | hxF₂
    · have hxF₁ : x ∈ F₁ := by
        rw [hG₁_bd] at hx_bdG₁
        exact hx_bdG₁.resolve_left (Set.disjoint_left.mp hC_disj_B₁ hxC)
      have : x ∈ F₁ ∩ discBd D := ⟨hxF₁, hx_bdD⟩
      rwa [hF₁_bd] at this
    · have : x ∈ F₂ ∩ discBd G₁ := ⟨hxF₂, hx_bdG₁⟩
      rwa [hF₂_bd] at this
  · rintro x (rfl | rfl)
    · exact ⟨hF₂_Δ hs_F₂, hs⟩
    · exact ⟨hF₂_Δ ht_F₂, ht⟩

end PaperLib.GraphMinor.GM17
end
