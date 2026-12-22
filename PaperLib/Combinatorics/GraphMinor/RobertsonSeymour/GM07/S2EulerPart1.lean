/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Base
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CapCoh
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Classification
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cuffs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SideCut
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SurfacePull
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.LocalCoh

/-!
# Graph Minors VII, Section 2: Euler's Formula for Seam Graphs ((2.2))

This file proves the Euler formula for the seam graph `J` of a net `N` on a surface `S ≃ₜ Σ(a, b,
c)`
used in the proof of `(2.2)` (page 216):
`|E(J)| + 1 = |V(J)| + 2a + b + c`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM07

open Set Topology Metric Filter PaperLib.GraphMinor.Surface

universe u

variable {S : Type u} [TopologicalSpace S]

namespace Net

/-! ## 1. Openness of seam interiors on `bd N.D` and disjointness from `bd S` -/

/-- Reversing the roles of `N.f` and `N.g` in a net `N : Net S` gives a net with the same `D`, `r`,
and `φ`. -/
def swapFG (N : Net S) : Net S where
  D := N.D
  isSurface_D := N.isSurface_D
  isClosedDisc_D := N.isClosedDisc_D
  r := N.r
  f := N.g
  g := N.f
  φ := N.φ
  injective_f := N.injective_g
  range_f_subset_bd := N.range_g_subset_bd
  injective_g := N.injective_f
  range_g_subset_bd := N.range_f_subset_bd
  internally_disjoint_ff := N.internally_disjoint_gg
  internally_disjoint_gg := N.internally_disjoint_ff
  internally_disjoint_fg := N.internally_disjoint_gf
  internally_disjoint_gf := N.internally_disjoint_fg
  quotientMap_φ := N.quotientMap_φ
  pasting_eq i x := (N.pasting_eq i x).symm
  interior_inj := N.interior_inj
  bd_eq_iff x y := by
    rw [N.bd_eq_iff x y]
    constructor <;> intro h <;> induction h with
    | rel a b hab =>
      rcases hab with ⟨i, t, rfl, rfl⟩
      exact .symm _ _ (.rel _ _ ⟨i, t, rfl, rfl⟩)
    | refl a => exact .refl a
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- For any net `N`, `i : Fin N.r`, and open interval `(a, b) ⊆ (0, 1)`, `N.f i '' Ioo a b` is open
in `bd N.D`: there is an open set `U ⊆ N.D` such that `U ∩ bd N.D = N.f i '' Ioo a b`. -/
theorem exists_isOpen_inter_bd_eq_image_Ioo_f (N : Net S) (i : Fin N.r)
    (a b : unitInterval) :
    ∃ U : Set N.D, IsOpen U ∧ U ∩ bd N.D = N.f i '' Ioo a b := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have hOArc : IsOArc (bd N.D) := N.isOArc_bd_D
  have hf0_bd : N.f i 0 ∈ bd N.D := N.range_f_subset_bd i ⟨0, rfl⟩
  have hf1_bd : N.f i 1 ∈ bd N.D := N.range_f_subset_bd i ⟨1, rfl⟩
  have hf01_ne : N.f i 0 ≠ N.f i 1 := fun h => zero_ne_one (N.injective_f i h)
  obtain ⟨B₁, B₂, hcomp, hdisj, hunion, ⟨h₁, _, _⟩, ⟨h₂, _, _⟩⟩ :=
    oArc_components_diff_pair hOArc hf0_bd hf1_bd hf01_ne
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t₀]
  have hIoo_pc : IsPathConnected (Ioo (0 : unitInterval) 1) := by
    have heq : projIcc (0 : ℝ) 1 zero_le_one '' Ioo (0 : ℝ) 1 = Ioo (0 : unitInterval) 1 := by
      ext x
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        have hval : (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r :=
          congr_arg Subtype.val (projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
        exact ⟨Subtype.coe_lt_coe.mp (by simpa [hval] using hr0),
          Subtype.coe_lt_coe.mp (by simpa [hval] using hr1)⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨x.val, ⟨Subtype.coe_lt_coe.mpr hx0, Subtype.coe_lt_coe.mpr hx1⟩, ?_⟩
        exact projIcc_val zero_le_one x
    rw [← heq]
    exact ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩).image
      continuous_projIcc
  have hfIoo_conn : IsPreconnected (N.f i '' Ioo (0 : unitInterval) 1) :=
    (hIoo_pc.image (N.f i).continuous).isConnected.isPreconnected
  have hf0_not : N.f i 0 ∉ N.f i '' Ioo (0 : unitInterval) 1 := by
    rintro ⟨s, hs, hs0⟩
    exact hs.1.ne (N.injective_f i hs0).symm
  have hf1_not : N.f i 1 ∉ N.f i '' Ioo (0 : unitInterval) 1 := by
    rintro ⟨s, hs, hs1⟩
    exact hs.2.ne (N.injective_f i hs1)
  have hfIoo_sub : N.f i '' Ioo (0 : unitInterval) 1 ⊆ bd N.D \ {N.f i 0, N.f i 1} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨N.range_f_subset_bd i ⟨s, rfl⟩, ?_⟩
    rintro (h0 | h1)
    · exact hf0_not ⟨s, hs, h0⟩
    · exact hf1_not ⟨s, hs, mem_singleton_iff.mp h1⟩
  let B := connectedComponentIn (bd N.D \ {N.f i 0, N.f i 1}) (N.f i t₀)
  have hB_mem : B ∈ componentsIn (bd N.D \ {N.f i 0, N.f i 1}) :=
    ⟨N.f i t₀, hfIoo_sub ⟨t₀, ht₀, rfl⟩, rfl⟩
  rw [hcomp] at hB_mem
  have hB_sub_fIoo : B ⊆ N.f i '' Ioo (0 : unitInterval) 1 :=
    (N.subset_image_Ioo_f_of_isPreconnected i isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (fun h => (connectedComponentIn_subset _ _ h).2 (Or.inl rfl))
      (fun h => (connectedComponentIn_subset _ _ h).2 (Or.inr rfl))
      ht₀ (mem_connectedComponentIn (hfIoo_sub ⟨t₀, ht₀, rfl⟩))).1
  have hB_eq : B = N.f i '' Ioo (0 : unitInterval) 1 :=
    Subset.antisymm hB_sub_fIoo
      (hfIoo_conn.subset_connectedComponentIn ⟨t₀, ht₀, rfl⟩ hfIoo_sub)
  have hK₁_closed : IsClosed (B₁ ∪ {N.f i 0, N.f i 1}) := by
    have hcomp₁ : IsCompact (range (Subtype.val ∘ h₁)) := isCompact_range (by fun_prop)
    have hrange₁ : range (Subtype.val ∘ h₁) = B₁ ∪ {N.f i 0, N.f i 1} := by
      ext x
      simp only [Function.comp_apply, mem_range]
      exact ⟨by rintro ⟨t, rfl⟩; exact (h₁ t).property, fun hx => ⟨h₁.symm ⟨x, hx⟩, by simp⟩⟩
    rw [← hrange₁]
    exact hcomp₁.isClosed
  have hK₂_closed : IsClosed (B₂ ∪ {N.f i 0, N.f i 1}) := by
    have hcomp₂ : IsCompact (range (Subtype.val ∘ h₂)) := isCompact_range (by fun_prop)
    have hrange₂ : range (Subtype.val ∘ h₂) = B₂ ∪ {N.f i 0, N.f i 1} := by
      ext x
      simp only [Function.comp_apply, mem_range]
      exact ⟨by rintro ⟨t, rfl⟩; exact (h₂ t).property, fun hx => ⟨h₂.symm ⟨x, hx⟩, by simp⟩⟩
    rw [← hrange₂]
    exact hcomp₂.isClosed
  have hex_U₀ : ∃ U₀ : Set N.D, IsOpen U₀ ∧ U₀ ∩ bd N.D = N.f i '' Ioo (0 : unitInterval) 1 := by
    rcases hB_mem with hB₁ | hB₂
    · refine ⟨(B₂ ∪ {N.f i 0, N.f i 1})ᶜ, hK₂_closed.isOpen_compl, ?_⟩
      rw [← hB_eq, hB₁]
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hxnot, hxbd⟩
        have hxdiff : x ∈ bd N.D \ {N.f i 0, N.f i 1} :=
          ⟨hxbd, fun h => hxnot (Or.inr h)⟩
        exact (hunion ▸ hxdiff).resolve_right fun h => hxnot (Or.inl h)
      · intro hxB₁
        have hxdiff : x ∈ bd N.D \ {N.f i 0, N.f i 1} := hunion ▸ Or.inl hxB₁
        refine ⟨?_, hxdiff.1⟩
        rintro (hxB₂ | hxends)
        · exact Disjoint.notMem_of_mem_left hdisj hxB₁ hxB₂
        · exact hxdiff.2 hxends
    · refine ⟨(B₁ ∪ {N.f i 0, N.f i 1})ᶜ, hK₁_closed.isOpen_compl, ?_⟩
      rw [← hB_eq, hB₂]
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hxnot, hxbd⟩
        have hxdiff : x ∈ bd N.D \ {N.f i 0, N.f i 1} :=
          ⟨hxbd, fun h => hxnot (Or.inr h)⟩
        exact (hunion ▸ hxdiff).resolve_left fun h => hxnot (Or.inl h)
      · intro hxB₂
        have hxdiff : x ∈ bd N.D \ {N.f i 0, N.f i 1} := hunion ▸ Or.inr hxB₂
        refine ⟨?_, hxdiff.1⟩
        rintro (hxB₁ | hxends)
        · exact Disjoint.notMem_of_mem_right hdisj hxB₂ hxB₁
        · exact hxdiff.2 hxends
  rcases hex_U₀ with ⟨U₀, hU₀_open, hU₀_eq⟩
  let K_left : Set N.D := N.f i '' Iic a
  let K_right : Set N.D := N.f i '' Ici b
  have hK_left : IsClosed K_left :=
    (isClosed_Iic.isCompact.image (N.f i).continuous).isClosed
  have hK_right : IsClosed K_right :=
    (isClosed_Ici.isCompact.image (N.f i).continuous).isClosed
  refine ⟨U₀ ∩ K_leftᶜ ∩ K_rightᶜ, (hU₀_open.inter hK_left.isOpen_compl).inter
      hK_right.isOpen_compl, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_compl_iff, K_left, K_right, mem_image, mem_Iic, mem_Ici, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hxU₀, hxl⟩, hxr⟩, hxbd⟩
    have hx_fIoo : x ∈ N.f i '' Ioo (0 : unitInterval) 1 := hU₀_eq ▸ ⟨hxU₀, hxbd⟩
    rcases hx_fIoo with ⟨s, _, rfl⟩
    refine ⟨s, ⟨?_, ?_⟩, rfl⟩
    · by_contra! hsa
      exact hxl ⟨s, hsa, rfl⟩
    · by_contra! hbs
      exact hxr ⟨s, hbs, rfl⟩
  · rintro ⟨s, ⟨has, hsb⟩, rfl⟩
    have hs0 : (0 : unitInterval) < s := lt_of_le_of_lt (Subtype.coe_le_coe.mp a.property.1) has
    have hs1 : s < (1 : unitInterval) := lt_of_lt_of_le hsb (Subtype.coe_le_coe.mp b.property.2)
    have hmem : N.f i s ∈ U₀ ∩ bd N.D := hU₀_eq.symm ▸ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨⟨⟨hmem.1, ?_⟩, ?_⟩, hmem.2⟩
    · rintro ⟨t, hta, htf⟩
      have hst : t = s := N.injective_f i htf
      exact (not_le_of_gt has) (hst ▸ hta)
    · rintro ⟨t, hbt, htf⟩
      have hst : t = s := N.injective_f i htf
      exact (not_le_of_gt hsb) (hst ▸ hbt)

/-- For any net `N`, `i : Fin N.r`, and open interval `(a, b) ⊆ (0, 1)`, `N.g i '' Ioo a b` is open
in `bd N.D`: there is an open set `U ⊆ N.D` such that `U ∩ bd N.D = N.g i '' Ioo a b`. -/
theorem exists_isOpen_inter_bd_eq_image_Ioo_g (N : Net S) (i : Fin N.r)
    (a b : unitInterval) :
    ∃ U : Set N.D, IsOpen U ∧ U ∩ bd N.D = N.g i '' Ioo a b :=
  N.swapFG.exists_isOpen_inter_bd_eq_image_Ioo_f i a b

/-- No interior point of any seam `N.f i '' Ioo 0 1` maps into `bd S`: for every `i : Fin N.r` and
`t ∈ Ioo (0 : unitInterval) 1`, `N.φ (N.f i t) ∉ bd S`. -/
theorem notMem_bd_of_mem_Ioo (hS : IsSurface S) (N : Net S) (i : Fin N.r)
    {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    N.φ (N.f i t) ∉ bd S := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have : T2Space S := hS.2.1
  intro hp_bd
  let p : S := N.φ (N.f i t)
  let x₁ : N.D := N.f i t
  let x₂ : N.D := N.g i t
  have hx12_ne : x₁ ≠ x₂ := fun h => N.internally_disjoint_fg i i t ht ⟨t, h.symm⟩
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hx₁V₁, hx₂V₂, hV_disj⟩ := t2_separation hx12_ne
  obtain ⟨Uf₀, hUf₀_open, hUf₀_bd⟩ := N.exists_isOpen_inter_bd_eq_image_Ioo_f i 0 1
  obtain ⟨Ug₀, hUg₀_open, hUg₀_bd⟩ := N.exists_isOpen_inter_bd_eq_image_Ioo_g i 0 1
  let U₁ : Set N.D := V₁ ∩ Uf₀
  let U₂ : Set N.D := V₂ ∩ Ug₀
  have hU₁_open : IsOpen U₁ := hV₁_open.inter hUf₀_open
  have hU₂_open : IsOpen U₂ := hV₂_open.inter hUg₀_open
  have hx₁U₁ : x₁ ∈ U₁ := by
    have hx₁Uf₀ : x₁ ∈ Uf₀ ∩ bd N.D := by
      rw [hUf₀_bd]
      exact ⟨t, ht, rfl⟩
    exact ⟨hx₁V₁, hx₁Uf₀.1⟩
  have hx₂U₂ : x₂ ∈ U₂ := by
    have hx₂Ug₀ : x₂ ∈ Ug₀ ∩ bd N.D := by
      rw [hUg₀_bd]
      exact ⟨t, ht, rfl⟩
    exact ⟨hx₂V₂, hx₂Ug₀.1⟩
  have hU_disj : Disjoint U₁ U₂ := hV_disj.mono inter_subset_left inter_subset_left
  have hφ_closed : IsClosedMap N.φ := N.quotientMap_φ.continuous.isClosedMap
  let W₀ : Set S := (N.φ '' (U₁ ∪ U₂)ᶜ)ᶜ
  have hW₀_open : IsOpen W₀ := (hφ_closed _ (hU₁_open.union hU₂_open).isClosed_compl).isOpen_compl
  have hpW₀ : p ∈ W₀ := by
    rintro ⟨y, hy, hyp⟩
    rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht hyp.symm with rfl | rfl
    · exact hy (Or.inl hx₁U₁)
    · exact hy (Or.inr hx₂U₂)
  have hW₀_seam : W₀ ∩ N.seamU ⊆ (N.φ ∘ N.f i) '' Ioo (0 : unitInterval) 1 := by
    rintro z ⟨hzW₀, x, hxbd, rfl⟩
    have hxU : x ∈ U₁ ∪ U₂ := by
      by_contra hxnot
      exact hzW₀ ⟨x, hxnot, rfl⟩
    rcases hxU with hxU₁ | hxU₂
    · have hxf : x ∈ N.f i '' Ioo (0 : unitInterval) 1 := hUf₀_bd ▸ ⟨hxU₁.2, hxbd⟩
      rcases hxf with ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
    · have hxg : x ∈ N.g i '' Ioo (0 : unitInterval) 1 := hUg₀_bd ▸ ⟨hxU₂.2, hxbd⟩
      rcases hxg with ⟨s, hs, rfl⟩
      exact ⟨s, hs, N.φ_f_eq_φ_g i s⟩
  -- Use a boundary chart around `p ∈ bd S` to find an open subinterval `(a, b)` around `t`
  -- mapped into `bd S`.
  obtain ⟨ψ, W₁, hψ_cont, hψ_inj, hW₁_open, hpW₁, hψ_Ioo, hψ_bd⟩ :=
    exists_boundary_chart (hS.2.2 p) hp_bd
  obtain ⟨s₀, hs₀_Ioo, hψs₀⟩ : p ∈ ψ '' Ioo (-1) 1 := hψ_Ioo.symm ▸ ⟨hpW₁, hp_bd⟩
  have hψ_nhds : ψ ⁻¹' W₀ ∈ 𝓝[Icc (-1 : ℝ) 1] s₀ :=
    (hψ_cont s₀ (Ioo_subset_Icc_self hs₀_Ioo)).preimage_mem_nhdsWithin
        (hW₀_open.mem_nhds (hψs₀ ▸ hpW₀))
  obtain ⟨δ₀, hδ₀, hball_ψ⟩ := Metric.mem_nhdsWithin_iff.mp hψ_nhds
  let δ : ℝ := min (δ₀ / 2) (min ((s₀ - (-1)) / 2) ((1 - s₀) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ₀) (lt_min (half_pos (sub_pos.mpr hs₀_Ioo.1))
        (half_pos (sub_pos.mpr hs₀_Ioo.2)))
  have hδ_le1 : δ ≤ δ₀ / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (s₀ - (-1)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let J_ivl : Set ℝ := Icc (s₀ - δ) (s₀ + δ)
  have hJ_sub_Ioo : J_ivl ⊆ Ioo (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJ_sub_Icc : J_ivl ⊆ Icc (-1 : ℝ) 1 := hJ_sub_Ioo.trans Ioo_subset_Icc_self
  have hψJ_sub_W₀ : ψ '' J_ivl ⊆ W₀ ∩ bd S := by
    rintro _ ⟨s, hs, rfl⟩
    have hs_ball : s ∈ ball s₀ δ₀ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, hs.2, hδ_le1], by linarith [hs.1, hs.2, hδ_le1]⟩
    exact ⟨hball_ψ ⟨hs_ball, hJ_sub_Icc hs⟩, hψ_bd ⟨s, hJ_sub_Icc hs, rfl⟩⟩
  let c : unitInterval → S := N.φ ∘ N.f i
  have hc_cont : Continuous c := N.quotientMap_φ.continuous.comp (N.f i).continuous
  have hIoo_pc : IsPathConnected (Ioo (0 : unitInterval) 1) := by
    have heq : projIcc (0 : ℝ) 1 zero_le_one '' Ioo (0 : ℝ) 1 = Ioo (0 : unitInterval) 1 := by
      ext x
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        have hval : (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r :=
          congr_arg Subtype.val (projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
        exact ⟨Subtype.coe_lt_coe.mp (by simpa [hval] using hr0),
          Subtype.coe_lt_coe.mp (by simpa [hval] using hr1)⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨x.val, ⟨Subtype.coe_lt_coe.mpr hx0, Subtype.coe_lt_coe.mpr hx1⟩, ?_⟩
        exact projIcc_val zero_le_one x
    rw [← heq]
    exact ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩).image
      continuous_projIcc
  have hc_inj_Ioo : InjOn c (Ioo (0 : unitInterval) 1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    have hU_conn : IsPreconnected (N.f i '' Ioo (0 : unitInterval) 1) :=
      (hIoo_pc.image (N.f i).continuous).isConnected.isPreconnected
    have hU_bd : N.f i '' Ioo (0 : unitInterval) 1 ⊆ bd N.D := by
      rintro _ ⟨u, _, rfl⟩; exact N.range_f_subset_bd i ⟨u, rfl⟩
    have hU_disj : Disjoint (N.f i '' Ioo (0 : unitInterval) 1) (N.φ ⁻¹' N.seamV) := by
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩
      exact N.notMem_seamV_of_mem_Ioo i hu
    exact N.injective_f i
      (N.injOn_φ_of_isPreconnected hU_conn hU_bd hU_disj ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ h12)
  let K_ψ : Set S := ψ '' J_ivl
  have hKψ_compact : IsCompact K_ψ := isCompact_Icc.image_of_continuousOn (hψ_cont.mono hJ_sub_Icc)
  have hKψ_sub_cIoo : K_ψ ⊆ c '' Ioo (0 : unitInterval) 1 := fun z hz => by
    have hz' := hψJ_sub_W₀ hz
    exact hW₀_seam ⟨hz'.1, N.bd_subset_seamU hz'.2⟩
  let T_ψ : Set unitInterval := c ⁻¹' K_ψ
  have hTψ_closed : IsClosed T_ψ := hKψ_compact.isClosed.preimage hc_cont
  have hTψ_compact : IsCompact T_ψ := hTψ_closed.isCompact
  have hTψ_sub_Ioo : T_ψ ⊆ Ioo (0 : unitInterval) 1 := by
    intro u hu
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo u with rfl | rfl | hu_Ioo
    · rcases hKψ_sub_cIoo hu with ⟨w, hw, hcw⟩
      exact False.elim (N.notMem_seamV_of_mem_Ioo i hw ⟨i, Or.inl hcw.symm⟩)
    · rcases hKψ_sub_cIoo hu with ⟨w, hw, hcw⟩
      exact False.elim (N.notMem_seamV_of_mem_Ioo i hw ⟨i, Or.inr hcw.symm⟩)
    · exact hu_Ioo
  have hc_Tψ_eq : c '' T_ψ = K_ψ := by
    apply Subset.antisymm (image_preimage_subset c K_ψ)
    intro z hz
    rcases hKψ_sub_cIoo hz with ⟨u, _, rfl⟩
    exact ⟨u, hz, rfl⟩
  obtain ⟨c_inv, hc_inv_cont, hc_inv_left⟩ :=
    exists_inv_of_compactOn hTψ_compact hc_cont.continuousOn (hc_inj_Ioo.mono hTψ_sub_Ioo)
  let τ : ℝ → ℝ := fun s => (c_inv (ψ s)).val
  have hτ_cont : ContinuousOn τ J_ivl := by
    refine continuous_subtypeVal.comp_continuousOn (hc_inv_cont.comp (hψ_cont.mono hJ_sub_Icc) ?_)
    intro s hs
    rw [hc_Tψ_eq]
    exact ⟨s, hs, rfl⟩
  have hτ_inj : InjOn τ J_ivl := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hc1 : c (c_inv (ψ s₁)) = ψ s₁ := by
      have hmem1 : ψ s₁ ∈ c '' T_ψ := by
        rw [hc_Tψ_eq]
        exact ⟨s₁, hs₁, rfl⟩
      rcases hmem1 with ⟨u₁, hu₁, hcu₁⟩
      rw [← hcu₁, hc_inv_left hu₁]
    have hc2 : c (c_inv (ψ s₂)) = ψ s₂ := by
      have hmem2 : ψ s₂ ∈ c '' T_ψ := by
        rw [hc_Tψ_eq]
        exact ⟨s₂, hs₂, rfl⟩
      rcases hmem2 with ⟨u₂, hu₂, hcu₂⟩
      rw [← hcu₂, hc_inv_left hu₂]
    have hψ_eq : ψ s₁ = ψ s₂ := by
      rw [← hc1, ← hc2, Subtype.ext h12]
    exact hψ_inj (hJ_sub_Icc hs₁) (hJ_sub_Icc hs₂) hψ_eq
  have ht_Tψ : t ∈ T_ψ := by
    change c t ∈ K_ψ
    have hct : c t = ψ s₀ := hψs₀.symm
    rw [hct]
    exact ⟨s₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hτ_s₀ : τ s₀ = t.val := by
    change (c_inv (ψ s₀)).val = t.val
    have hct : ψ s₀ = c t := hψs₀
    rw [hct]
    exact congr_arg Subtype.val (hc_inv_left ht_Tψ)
  have hs_left_mem : s₀ - δ ∈ J_ivl := ⟨le_rfl, by linarith⟩
  have hs_right_mem : s₀ + δ ∈ J_ivl := ⟨by linarith, le_rfl⟩
  have hs₀_mem : s₀ ∈ J_ivl := ⟨by linarith, by linarith⟩
  have hτ_left_ne : τ (s₀ - δ) ≠ t.val := by
    rw [← hτ_s₀]
    exact hτ_inj.ne hs_left_mem hs₀_mem (by linarith)
  have hτ_right_ne : τ (s₀ + δ) ≠ t.val := by
    rw [← hτ_s₀]
    exact hτ_inj.ne hs_right_mem hs₀_mem (by linarith)
  have h_between : (τ (s₀ - δ) < t.val ∧ t.val < τ (s₀ + δ)) ∨
      (τ (s₀ + δ) < t.val ∧ t.val < τ (s₀ - δ)) := by
    rcases lt_or_gt_of_ne hτ_left_ne with hl_lt | hl_gt <;>
      rcases lt_or_gt_of_ne hτ_right_ne with hr_lt | hr_gt
    · exfalso
      let m_val : ℝ := max (τ (s₀ - δ)) (τ (s₀ + δ))
      have hm_lt_t : m_val < t.val := max_lt hl_lt hr_lt
      have hm_in_L : m_val ∈ τ '' Icc (s₀ - δ) s₀ := by
        refine (isPreconnected_Icc.image τ (hτ_cont.mono
            (Icc_subset_Icc_right (by linarith)))).Icc_subset
          ⟨s₀ - δ, ⟨le_rfl, by linarith⟩, rfl⟩ ⟨s₀, ⟨by linarith, le_rfl⟩, hτ_s₀⟩ ?_
        exact ⟨le_max_left _ _, hm_lt_t.le⟩
      have hm_in_R : m_val ∈ τ '' Icc s₀ (s₀ + δ) := by
        refine (isPreconnected_Icc.image τ (hτ_cont.mono
            (Icc_subset_Icc_left (by linarith)))).Icc_subset
          ⟨s₀ + δ, ⟨by linarith, le_rfl⟩, rfl⟩ ⟨s₀, ⟨le_rfl, by linarith⟩, hτ_s₀⟩ ?_
        exact ⟨le_max_right _ _, hm_lt_t.le⟩
      rcases hm_in_L with ⟨s₁, hs₁, hs₁_eq⟩
      rcases hm_in_R with ⟨s₂, hs₂, hs₂_eq⟩
      have hs12 : s₁ = s₂ := hτ_inj ⟨hs₁.1, by linarith [hs₁.2]⟩ ⟨by linarith [hs₂.1], hs₂.2⟩
        (hs₁_eq.trans hs₂_eq.symm)
      have hs₁_s₀ : s₁ = s₀ := le_antisymm hs₁.2 (hs12 ▸ hs₂.1)
      subst hs₁_s₀
      exact hm_lt_t.ne (hs₁_eq.symm.trans hτ_s₀)
    · exact Or.inl ⟨hl_lt, hr_gt⟩
    · exact Or.inr ⟨hr_lt, hl_gt⟩
    · exfalso
      let m_val : ℝ := min (τ (s₀ - δ)) (τ (s₀ + δ))
      have ht_lt_m : t.val < m_val := lt_min hl_gt hr_gt
      have hm_in_L : m_val ∈ τ '' Icc (s₀ - δ) s₀ := by
        refine (isPreconnected_Icc.image τ (hτ_cont.mono
            (Icc_subset_Icc_right (by linarith)))).Icc_subset
          ⟨s₀, ⟨by linarith, le_rfl⟩, hτ_s₀⟩ ⟨s₀ - δ, ⟨le_rfl, by linarith⟩, rfl⟩ ?_
        exact ⟨ht_lt_m.le, min_le_left _ _⟩
      have hm_in_R : m_val ∈ τ '' Icc s₀ (s₀ + δ) := by
        refine (isPreconnected_Icc.image τ (hτ_cont.mono
            (Icc_subset_Icc_left (by linarith)))).Icc_subset
          ⟨s₀, ⟨le_rfl, by linarith⟩, hτ_s₀⟩ ⟨s₀ + δ, ⟨by linarith, le_rfl⟩, rfl⟩ ?_
        exact ⟨ht_lt_m.le, min_le_right _ _⟩
      rcases hm_in_L with ⟨s₁, hs₁, hs₁_eq⟩
      rcases hm_in_R with ⟨s₂, hs₂, hs₂_eq⟩
      have hs12 : s₁ = s₂ := hτ_inj ⟨hs₁.1, by linarith [hs₁.2]⟩ ⟨by linarith [hs₂.1], hs₂.2⟩
        (hs₁_eq.trans hs₂_eq.symm)
      have hs₁_s₀ : s₁ = s₀ := le_antisymm hs₁.2 (hs12 ▸ hs₂.1)
      subst hs₁_s₀
      exact ht_lt_m.ne (hτ_s₀.symm.trans hs₁_eq)
  let a_ivl : unitInterval := c_inv (ψ (if τ (s₀ - δ) < t.val then s₀ - δ else s₀ + δ))
  let b_ivl : unitInterval := c_inv (ψ (if τ (s₀ - δ) < t.val then s₀ + δ else s₀ - δ))
  have hat : a_ivl < t := by
    rw [← Subtype.coe_lt_coe]
    dsimp [a_ivl]
    split_ifs with hlt
    · exact hlt
    · exact (h_between.resolve_left fun h => hlt h.1).1
  have htb : t < b_ivl := by
    rw [← Subtype.coe_lt_coe]
    dsimp [b_ivl]
    split_ifs with hlt
    · exact (h_between.resolve_right fun h => not_lt_of_gt h.2 hlt).2
    · exact (h_between.resolve_left fun h => hlt h.1).2
  have hab_ivl : a_ivl < b_ivl := hat.trans htb
  have hIoo_ab_sub_bd : c '' Ioo a_ivl b_ivl ⊆ bd S := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_range : u.val ∈ τ '' J_ivl := by
      refine (isPreconnected_Icc.image τ hτ_cont).Icc_subset ?_ ?_
        ⟨Subtype.coe_le_coe.mpr hu.1.le, Subtype.coe_le_coe.mpr hu.2.le⟩
      · dsimp [a_ivl, τ]
        split_ifs
        · exact ⟨s₀ - δ, hs_left_mem, rfl⟩
        · exact ⟨s₀ + δ, hs_right_mem, rfl⟩
      · dsimp [b_ivl, τ]
        split_ifs
        · exact ⟨s₀ + δ, hs_right_mem, rfl⟩
        · exact ⟨s₀ - δ, hs_left_mem, rfl⟩
    rcases hu_range with ⟨s, hs, hτs⟩
    have hu_eq : u = c_inv (ψ s) := Subtype.ext hτs.symm
    obtain ⟨w, hw, hcw⟩ : ψ s ∈ c '' T_ψ := hc_Tψ_eq.symm ▸ ⟨s, hs, rfl⟩
    have hcu : c u = ψ s := by rw [hu_eq, ← hcw, hc_inv_left hw]
    rw [hcu]
    exact (hψJ_sub_W₀ ⟨s, hs, rfl⟩).2
  -- Shrink `U₁, U₂` so that `W' ∩ N.seamU ⊆ c '' Ioo a_ivl b_ivl ⊆ bd S`.
  obtain ⟨Uf₁, hUf₁_open, hUf₁_bd⟩ := N.exists_isOpen_inter_bd_eq_image_Ioo_f i a_ivl b_ivl
  obtain ⟨Ug₁, hUg₁_open, hUg₁_bd⟩ := N.exists_isOpen_inter_bd_eq_image_Ioo_g i a_ivl b_ivl
  let U₁' : Set N.D := U₁ ∩ Uf₁
  let U₂' : Set N.D := U₂ ∩ Ug₁
  have hU₁'_open : IsOpen U₁' := hU₁_open.inter hUf₁_open
  have hU₂'_open : IsOpen U₂' := hU₂_open.inter hUg₁_open
  have hx₁U₁' : x₁ ∈ U₁' := by
    have hx₁Uf₁ : x₁ ∈ Uf₁ ∩ bd N.D := by
      rw [hUf₁_bd]
      exact ⟨t, ⟨hat, htb⟩, rfl⟩
    exact ⟨hx₁U₁, hx₁Uf₁.1⟩
  have hx₂U₂' : x₂ ∈ U₂' := by
    have hx₂Ug₁ : x₂ ∈ Ug₁ ∩ bd N.D := by
      rw [hUg₁_bd]
      exact ⟨t, ⟨hat, htb⟩, rfl⟩
    exact ⟨hx₂U₂, hx₂Ug₁.1⟩
  have hU'_disj : Disjoint U₁' U₂' := hU_disj.mono inter_subset_left inter_subset_left
  let O₁ : Set S := N.φ '' (U₁' \ bd N.D)
  let O₂ : Set S := N.φ '' (U₂' \ bd N.D)
  have hopen_map_compl : ∀ U : Set N.D, IsOpen U → IsOpen (N.φ '' (U \ bd N.D)) := by
    intro U hU
    have hclosed_compl : IsClosed ((U \ bd N.D)ᶜ) := (hU.sdiff (isClosed_bd N.D)).isClosed_compl
    have heq : N.φ '' (U \ bd N.D) = (N.φ '' (U \ bd N.D)ᶜ)ᶜ := by
      ext z
      constructor
      · rintro ⟨x, ⟨hxU, hxbd⟩, rfl⟩ ⟨y, hy, hφy⟩
        have hxy : x = y := N.interior_inj x hxbd y hφy.symm
        subst hxy
        exact hy ⟨hxU, hxbd⟩
      · intro hz
        obtain ⟨x, rfl⟩ := N.quotientMap_φ.surjective z
        by_cases hx : x ∈ U \ bd N.D
        · exact ⟨x, hx, rfl⟩
        · exact False.elim (hz ⟨x, hx, rfl⟩)
    rw [heq]
    exact (hφ_closed _ hclosed_compl).isOpen_compl
  have hO₁_open : IsOpen O₁ := hopen_map_compl U₁' hU₁'_open
  have hO₂_open : IsOpen O₂ := hopen_map_compl U₂' hU₂'_open
  have hO_disj : Disjoint O₁ O₂ := by
    rw [disjoint_iff_forall_ne]
    rintro _ ⟨y₁, ⟨hy₁U, hy₁bd⟩, rfl⟩ _ ⟨y₂, ⟨hy₂U, _⟩, rfl⟩ heq
    have hy12 : y₁ = y₂ := N.interior_inj y₁ hy₁bd y₂ heq
    subst hy12
    exact hU'_disj.le_bot ⟨hy₁U, hy₂U⟩
  have hp_cl_O₁ : p ∈ closure O₁ := by
    have hx₁_cl : x₁ ∈ closure (U₁' \ bd N.D) := by
      rw [_root_.mem_closure_iff]
      intro V hV hx₁V
      exact _root_.mem_closure_iff.mp (mem_closure_compl_bd (N.isSurface_D.2.2 x₁))
        (V ∩ U₁') (hV.inter hU₁'_open) ⟨hx₁V, hx₁U₁'⟩
        |>.imp fun z ⟨⟨hzV, hzU⟩, hzbd⟩ => ⟨hzV, hzU, hzbd⟩
    have hsub : N.φ '' closure (U₁' \ bd N.D) ⊆ closure O₁ :=
      image_closure_subset_closure_image N.quotientMap_φ.continuous
    exact hsub ⟨x₁, hx₁_cl, rfl⟩
  have hp_cl_O₂ : p ∈ closure O₂ := by
    have hx₂_cl : x₂ ∈ closure (U₂' \ bd N.D) := by
      rw [_root_.mem_closure_iff]
      intro V hV hx₂V
      exact _root_.mem_closure_iff.mp (mem_closure_compl_bd (N.isSurface_D.2.2 x₂))
        (V ∩ U₂') (hV.inter hU₂'_open) ⟨hx₂V, hx₂U₂'⟩
        |>.imp fun z ⟨⟨hzV, hzU⟩, hzbd⟩ => ⟨hzV, hzU, hzbd⟩
    have hsub : N.φ '' closure (U₂' \ bd N.D) ⊆ closure O₂ :=
      image_closure_subset_closure_image N.quotientMap_φ.continuous
    exact hsub ⟨x₂, hx₂_cl, (N.φ_f_eq_φ_g i t).symm⟩
  let W' : Set S := (N.φ '' (U₁' ∪ U₂')ᶜ)ᶜ
  have hW'_open : IsOpen W' :=
    (hφ_closed _ (hU₁'_open.union hU₂'_open).isClosed_compl).isOpen_compl
  have hpW' : p ∈ W' := by
    rintro ⟨y, hy, hφy⟩
    rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht hφy.symm with rfl | rfl
    · exact hy (Or.inl hx₁U₁')
    · exact hy (Or.inr hx₂U₂')
  have hW'_sdiff_bd : W' \ bd S ⊆ O₁ ∪ O₂ := by
    rintro z ⟨hzW', hzbd⟩
    obtain ⟨y, rfl⟩ := N.quotientMap_φ.surjective z
    have hyU : y ∈ U₁' ∪ U₂' := by
      by_contra hny
      exact hzW' ⟨y, hny, rfl⟩
    by_cases hybd : y ∈ bd N.D
    · exfalso
      rcases hyU with hy₁ | hy₂
      · have hy_mem : y ∈ Uf₁ ∩ bd N.D := ⟨hy₁.2, hybd⟩
        rw [hUf₁_bd] at hy_mem
        rcases hy_mem with ⟨u, hu, rfl⟩
        exact hzbd (hIoo_ab_sub_bd ⟨u, hu, rfl⟩)
      · have hy_mem : y ∈ Ug₁ ∩ bd N.D := ⟨hy₂.2, hybd⟩
        rw [hUg₁_bd] at hy_mem
        rcases hy_mem with ⟨u, hu, rfl⟩
        have hgu : N.φ (N.g i u) = c u := (N.φ_f_eq_φ_g i u).symm
        exact hzbd (hIoo_ab_sub_bd ⟨u, hu, hgu.symm⟩)
    · rcases hyU with hy₁ | hy₂
      · exact Or.inl ⟨y, ⟨hy₁, hybd⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hy₂, hybd⟩, rfl⟩
  obtain ⟨V, P, hV_open, hpV, hVW', hPV, hP_pre, hP_int, hV_clP⟩ :=
    (hS.2.2 p).exists_half hW'_open hpW'
  have hP_union : P ⊆ O₁ ∪ O₂ := fun z hz => hW'_sdiff_bd
      ⟨hVW' (hPV hz), fun hbd => hbd (hP_int z hz)⟩
  rcases hP_pre.subset_or_subset hO₁_open hO₂_open hO_disj hP_union with hPO₁ | hPO₂
  · have hclP_disj : Disjoint (closure P) O₂ :=
      (Disjoint.mono_left hPO₁ hO_disj).closure_left hO₂_open
    have hV_disj : Disjoint V O₂ := hclP_disj.mono_left hV_clP
    obtain ⟨z, hzV, hzO₂⟩ := _root_.mem_closure_iff.mp hp_cl_O₂ V hV_open hpV
    exact hV_disj.le_bot ⟨hzV, hzO₂⟩
  · have hclP_disj : Disjoint (closure P) O₁ :=
      (Disjoint.mono_left hPO₂ hO_disj.symm).closure_left hO₁_open
    have hV_disj : Disjoint V O₁ := hclP_disj.mono_left hV_clP
    obtain ⟨z, hzV, hzO₁⟩ := _root_.mem_closure_iff.mp hp_cl_O₁ V hV_open hpV
    exact hV_disj.le_bot ⟨hzV, hzO₁⟩

/-! ## 2. Boundary cuffs and edge counting (`|E(J)| = r + |bd(S) ∩ V(J)|`) -/

/-- Every cuff `C ∈ cuffs S` of a surface `S` is closed in `S`. -/
theorem isClosed_of_mem_cuffs (hS : IsSurface S) {C : Set S} (hC : C ∈ cuffs S) :
    IsClosed C := by
  have : T2Space S := hS.2.1
  obtain ⟨e⟩ := (cuff_statement S hS).2.2 C hC
  have hcomp : IsCompact (range (Subtype.val ∘ e)) := isCompact_range (by fun_prop)
  have hrange : range (Subtype.val ∘ e) = C := by
    ext x
    simp only [Function.comp_apply, mem_range]
    exact ⟨by rintro ⟨t, rfl⟩; exact (e t).property, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [← hrange]
  exact hcomp.isClosed

/-- For every cuff `C ∈ cuffs S`, `bd S \ C` is closed in `S`. -/
theorem isClosed_bd_sdiff_cuff (hS : IsSurface S) {C : Set S} (hC : C ∈ cuffs S) :
    IsClosed (bd S \ C) := by
  have hfin : (cuffs S \ {C}).Finite := (cuff_statement S hS).2.1.sdiff
  have heq : bd S \ C = ⋃₀ (cuffs S \ {C}) := by
    ext x
    simp only [Set.mem_sdiff, mem_sUnion, mem_singleton_iff]
    constructor
    · rintro ⟨hxbd, hxC⟩
      rw [← sUnion_cuffs (S := S)] at hxbd
      rcases hxbd with ⟨C', hC', hxC'⟩
      refine ⟨C', ⟨hC', ?_⟩, hxC'⟩
      rintro rfl
      exact hxC hxC'
    · rintro ⟨C', ⟨hC', hne⟩, hxC'⟩
      have hxbd : x ∈ bd S := sUnion_cuffs (S := S) ▸ ⟨C', hC', hxC'⟩
      refine ⟨hxbd, fun hxC => ?_⟩
      exact Set.disjoint_left.mp (cuffs_disjoint hC' hC hne) hxC' hxC
  rw [heq]
  exact hfin.isClosed_sUnion fun C' hC' => isClosed_of_mem_cuffs hS hC'.1

/-- Every cuff `C ∈ cuffs S` of a surface `S` contains at least one vertex of `N.seamV` whenever
`0 < N.r`. -/
theorem cuff_inter_seamV_nonempty (hS : IsSurface S) (N : Net S) (hpos : 0 < N.r)
    {C : Set S} (hC : C ∈ cuffs S) :
    (C ∩ N.seamV).Nonempty := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have : T2Space S := hS.2.1
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let A₁ : Set N.D := bd N.D ∩ N.φ ⁻¹' C
  let A₂ : Set N.D := bd N.D \ N.φ ⁻¹' C
  have hA₁_closed : IsClosed A₁ :=
    (isClosed_bd N.D).inter ((isClosed_of_mem_cuffs hS hC).preimage N.quotientMap_φ.continuous)
  have hA₂_eq : A₂ =
      (⋃ i : Fin N.r, (range (N.f i) ∪ range (N.g i))) ∪
        (bd N.D ∩ N.φ ⁻¹' (bd S \ C)) := by
    ext x
    simp only [A₂, Set.mem_sdiff, mem_preimage, mem_union, mem_iUnion, mem_range, mem_inter_iff]
    constructor
    · rintro ⟨hxbd, hxC⟩
      by_cases hxbdS : N.φ x ∈ bd S
      · exact Or.inr ⟨hxbd, hxbdS, hxC⟩
      · by_cases hxV : N.φ x ∈ N.seamV
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (N.preimage_seamV_subset_endpoints hxV)
          simp only [mem_insert_iff, mem_singleton_iff] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨i, Or.inl ⟨0, rfl⟩⟩
          · exact Or.inl ⟨i, Or.inl ⟨1, rfl⟩⟩
          · exact Or.inl ⟨i, Or.inr ⟨0, rfl⟩⟩
          · exact Or.inl ⟨i, Or.inr ⟨1, rfl⟩⟩
        · obtain ⟨i, w, hw, -, hfib, -⟩ :=
            N.exists_mem_Ioo_of_mem_bd_of_notMem_bd_of_notMem_seamV hxbd hxbdS hxV
          have hx_mem : x ∈ N.φ ⁻¹' {N.φ x} := rfl
          rw [hfib, mem_insert_iff, mem_singleton_iff] at hx_mem
          rcases hx_mem with rfl | rfl
          · exact Or.inl ⟨i, Or.inl ⟨w, rfl⟩⟩
          · exact Or.inl ⟨i, Or.inr ⟨w, rfl⟩⟩
    · rintro (⟨i, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩ | ⟨hxbd, hxbdS, hxC⟩)
      · refine ⟨N.range_f_subset_bd i ⟨t, rfl⟩, fun hφC => ?_⟩
        rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact hemp.subset ⟨hφC, i, Or.inl rfl⟩
        · exact hemp.subset ⟨hφC, i, Or.inr rfl⟩
        · exact N.notMem_bd_of_mem_Ioo hS i ht (sUnion_cuffs (S := S) ▸ ⟨C, hC, hφC⟩)
      · refine ⟨N.range_g_subset_bd i ⟨t, rfl⟩, fun hφC => ?_⟩
        have hφf : N.φ (N.f i t) ∈ C := (N.φ_f_eq_φ_g i t).symm ▸ hφC
        rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact hemp.subset ⟨hφf, i, Or.inl rfl⟩
        · exact hemp.subset ⟨hφf, i, Or.inr rfl⟩
        · exact N.notMem_bd_of_mem_Ioo hS i ht (sUnion_cuffs (S := S) ▸ ⟨C, hC, hφf⟩)
      · exact ⟨hxbd, hxC⟩
  have hA₂_closed : IsClosed A₂ := by
    rw [hA₂_eq]
    refine (isClosed_iUnion_of_finite fun i => ?_).union
      ((isClosed_bd N.D).inter ((isClosed_bd_sdiff_cuff hS hC).preimage N.quotientMap_φ.continuous))
    exact (isCompact_range (N.f i).continuous).isClosed.union
      (isCompact_range (N.g i).continuous).isClosed
  have hA₁_ne : A₁.Nonempty := by
    obtain ⟨y, hybd, rfl⟩ := hC
    obtain ⟨x, rfl⟩ := N.quotientMap_φ.surjective y
    have hxbd : x ∈ bd N.D := by
      rw [← N.preimage_seamU]
      exact N.bd_subset_seamU hybd
    exact ⟨x, hxbd, mem_connectedComponentIn hybd⟩
  have hA₂_ne : A₂.Nonempty := by
    refine ⟨N.f ⟨0, hpos⟩ 0, ?_⟩
    rw [hA₂_eq]
    exact Or.inl (mem_iUnion.mpr ⟨⟨0, hpos⟩, Or.inl ⟨0, rfl⟩⟩)
  have hcov : bd N.D ⊆ A₁ ∪ A₂ := fun x hx => by
    by_cases hxC : N.φ x ∈ C
    · exact Or.inl ⟨hx, hxC⟩
    · exact Or.inr ⟨hx, hxC⟩
  obtain ⟨z, _, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp
    N.isOArc_bd_D.isPreconnected A₁ A₂ hA₁_closed hA₂_closed hcov
    ⟨hA₁_ne.some, hA₁_ne.some_mem.1, hA₁_ne.some_mem⟩
    ⟨hA₂_ne.some, hA₂_ne.some_mem.1, hA₂_ne.some_mem⟩
  exact hz₂.2 hz₁.2

/-- Whenever `N.IsSeamGraphFor J`, we have `0 < N.r` because `J.V = N.seamV` is nonempty. -/
theorem r_pos_of_isSeamGraphFor (N : Net S) {J : Drawing S} (hJ : N.IsSeamGraphFor J) :
    0 < N.r :=
  hJ.1

/-- For any finite nonempty subset `V ⊆ Circle`, the arc-wise connected components of `Vᶜ` are
precisely `nextSegment V v` for `v ∈ V`, and there are `V.ncard` of them. -/
theorem arcComponentsIn_compl_circle {V : Set Circle} (hV : V.Finite) (hne : V.Nonempty) :
    arcComponentsIn (Vᶜ) = (nextSegment V) '' V ∧
      (arcComponentsIn (Vᶜ)).ncard = V.ncard := by
  have hseg_pc : ∀ v ∈ V, IsPathConnected (nextSegment V v) := by
    intro v hv
    obtain ⟨e⟩ := nonempty_homeomorph_Ioo_nextSegment hV hv
    have : PathConnectedSpace (Ioo (0 : ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩)
    have heq : range (Subtype.val ∘ e) = nextSegment V v := by
      ext z
      simp only [Function.comp_apply, mem_range]
      exact ⟨by rintro ⟨t, rfl⟩; exact (e t).property, fun hz => ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
    rw [← heq]
    exact isPathConnected_range (continuous_subtypeVal.comp e.continuous)
  have hseg_mem : ∀ v ∈ V, nextSegment V v ∈ arcComponentsIn (Vᶜ) := by
    intro v hv
    obtain ⟨z, hz⟩ := nextSegment_nonempty hV hv
    refine ⟨⟨z, hz⟩, nextSegment_subset_compl, hseg_pc v hv, ?_⟩
    intro D hDV hDpc hsub
    apply Subset.antisymm _ hsub
    rw [← connectedComponentIn_compl_eq_nextSegment hV hv hz]
    exact hDpc.isConnected.isPreconnected.subset_connectedComponentIn (hsub hz) hDV
  have heq : arcComponentsIn (Vᶜ) = (nextSegment V) '' V := by
    ext E
    simp only [mem_image]
    constructor
    · intro hE
      obtain ⟨z, hzE⟩ := hE.1
      have hzV : z ∈ Vᶜ := hE.2.1 hzE
      obtain ⟨v, ⟨hv, hzv⟩, -⟩ := exists_unique_nextSegment_of_mem_compl hV hne hzV
      refine ⟨v, hv, ?_⟩
      have hsub : E ⊆ nextSegment V v := by
        rw [← connectedComponentIn_compl_eq_nextSegment hV hv hzv]
        exact hE.2.2.1.isConnected.isPreconnected.subset_connectedComponentIn hzE hE.2.1
      exact hE.2.2.2 (nextSegment V v) nextSegment_subset_compl (hseg_pc v hv) hsub
    · rintro ⟨v, hv, rfl⟩
      exact hseg_mem v hv
  have hinj : InjOn (nextSegment V) V := by
    intro v₁ hv₁ v₂ hv₂ h12
    obtain ⟨z, hz₁⟩ := nextSegment_nonempty hV hv₁
    have hz₂ : z ∈ nextSegment V v₂ := h12 ▸ hz₁
    have hzV : z ∈ Vᶜ := nextSegment_subset_compl hz₁
    obtain ⟨v, _, huniq⟩ := exists_unique_nextSegment_of_mem_compl hV hne hzV
    exact (huniq v₁ ⟨hv₁, hz₁⟩).trans (huniq v₂ ⟨hv₂, hz₂⟩).symm
  exact ⟨heq, by rw [heq, Set.InjOn.ncard_image hinj]⟩

/-- For each cuff `C ∈ cuffs S` and seam graph `J` of a net `N`, the number of arc-wise connected
components of `C \ J.V` equals `(C ∩ J.V).ncard` (and is finite). -/
theorem ncard_arcComponentsIn_cuff_sdiff (hS : IsSurface S) (N : Net S) {J : Drawing S}
    (hJ : N.IsSeamGraphFor J) {C : Set S} (hC : C ∈ cuffs S) :
    (arcComponentsIn (C \ J.V)).Finite ∧
      (arcComponentsIn (C \ J.V)).ncard = (C ∩ J.V).ncard := by
  have : T2Space S := hS.2.1
  obtain ⟨φ_C⟩ := (cuff_statement S hS).2.2 C hC
  let ι : Circle → S := Subtype.val ∘ φ_C
  have hι_cont : Continuous ι := continuous_subtypeVal.comp φ_C.continuous
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp φ_C.injective
  let V_C : Set Circle := ι ⁻¹' J.V
  have hVC_fin : V_C.Finite := J.finite_V.preimage hι_inj.injOn
  have hVC_ne : V_C.Nonempty := by
    obtain ⟨x, hxC, hxV⟩ := N.cuff_inter_seamV_nonempty hS hJ.1 hC
    refine ⟨φ_C.symm ⟨x, hxC⟩, ?_⟩
    rw [mem_preimage, hJ.2.2]
    simpa [ι] using hxV
  have hι_VC : ι '' V_C = C ∩ J.V := by
    ext x
    simp only [V_C, ι, Function.comp_apply, mem_image, mem_preimage, mem_inter_iff]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨(φ_C z).property, hz⟩,
      fun ⟨hxC, hxV⟩ => ⟨φ_C.symm ⟨x, hxC⟩, by simpa using hxV, by simp⟩⟩
  have hι_compl : ι '' (V_Cᶜ) = C \ J.V := by
    ext x
    simp only [V_C, ι, Function.comp_apply, mem_image, mem_compl_iff, mem_preimage, Set.mem_sdiff]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨(φ_C z).property, hz⟩,
      fun ⟨hxC, hxV⟩ => ⟨φ_C.symm ⟨x, hxC⟩, by simpa using hxV, by simp⟩⟩
  obtain ⟨g, hg_cont, hgi⟩ :=
    exists_inv_of_compactOn (isCompact_univ (X := Circle)) hι_cont.continuousOn hι_inj.injOn
  have harc_img : arcComponentsIn (C \ J.V) = image ι '' arcComponentsIn (V_Cᶜ) := by
    rw [← hι_compl]
    exact GM11.arcComponentsIn_image hι_cont.continuousOn
      (hg_cont.mono (image_mono (subset_univ _))) (fun z _ => hgi (mem_univ z))
  obtain ⟨harc_eq, hncard_VC⟩ := arcComponentsIn_compl_circle hVC_fin hVC_ne
  have harc_fin : (arcComponentsIn (V_Cᶜ)).Finite := by
    rw [harc_eq]
    exact hVC_fin.image _
  refine ⟨harc_img ▸ harc_fin.image _, ?_⟩
  rw [harc_img, ncard_image_of_injective _ (Set.image_injective.mpr hι_inj), hncard_VC,
    ← hι_VC, ncard_image_of_injective _ hι_inj]

/-- The number of arc-wise connected components of `bd S \ J.V` equals `(bd S ∩ J.V).ncard`. -/
theorem ncard_arcComponentsIn_bd_sdiff (hS : IsSurface S) (N : Net S) {J : Drawing S}
    (hJ : N.IsSeamGraphFor J) :
    (arcComponentsIn (bd S \ J.V)).Finite ∧
      (arcComponentsIn (bd S \ J.V)).ncard = (bd S ∩ J.V).ncard := by
  have : T2Space S := hS.2.1
  have hkey : ∀ 𝓐 : Set (Set S), 𝓐.Finite → 𝓐 ⊆ cuffs S →
      (arcComponentsIn ((⋃₀ 𝓐) \ J.V)).Finite ∧
        (arcComponentsIn ((⋃₀ 𝓐) \ J.V)).ncard = ((⋃₀ 𝓐) ∩ J.V).ncard := by
    intro 𝓐 h𝓐
    induction 𝓐, h𝓐 using Set.Finite.induction_on with
    | empty =>
      intro _
      have hemp : arcComponentsIn ((⋃₀ (∅ : Set (Set S))) \ J.V) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro E ⟨⟨x, hx⟩, hsub, _⟩
        exact absurd (hsub hx) (by simp)
      rw [hemp]
      simp
    | @insert C 𝓐 hC_not_mem h𝓐_fin ih =>
      intro hsub
      have hC_cuff : C ∈ cuffs S := hsub (mem_insert _ _)
      have h𝓐_sub : 𝓐 ⊆ cuffs S := (subset_insert _ _).trans hsub
      obtain ⟨hfin_𝓐, hncard_𝓐⟩ := ih h𝓐_sub
      obtain ⟨hfin_C, hncard_C⟩ := N.ncard_arcComponentsIn_cuff_sdiff hS hJ hC_cuff
      have hC_closed : IsClosed C := isClosed_of_mem_cuffs hS hC_cuff
      have h𝓐_closed : IsClosed (⋃₀ 𝓐) :=
        h𝓐_fin.isClosed_sUnion fun C' hC' => isClosed_of_mem_cuffs hS (h𝓐_sub hC')
      have hdisj_C_𝓐 : Disjoint C (⋃₀ 𝓐) := by
        rw [Set.disjoint_left]
        rintro x hxC ⟨C', hC', hxC'⟩
        have hne : C ≠ C' := fun h => hC_not_mem (h ▸ hC')
        exact Set.disjoint_left.mp (cuffs_disjoint hC_cuff (h𝓐_sub hC') hne) hxC hxC'
      have hsdiff_eq : (⋃₀ insert C 𝓐) \ J.V = (C \ J.V) ∪ ((⋃₀ 𝓐) \ J.V) := by
        rw [sUnion_insert, union_sdiff_distrib]
      have harc_union :
          arcComponentsIn ((⋃₀ insert C 𝓐) \ J.V) =
            arcComponentsIn (C \ J.V) ∪ arcComponentsIn ((⋃₀ 𝓐) \ J.V) := by
        rw [hsdiff_eq]
        exact GM11.arcComponentsIn_union hC_closed h𝓐_closed sdiff_subset sdiff_subset
          fun x _ hxC hx𝓐 => Set.disjoint_left.mp hdisj_C_𝓐 hxC hx𝓐
      have hdisj_arc : Disjoint (arcComponentsIn (C \ J.V)) (arcComponentsIn ((⋃₀ 𝓐) \ J.V)) := by
        rw [Set.disjoint_left]
        intro E hEC hE𝓐
        obtain ⟨x, hx⟩ := hEC.1
        exact Set.disjoint_left.mp hdisj_C_𝓐 (hEC.2.1 hx).1 (hE𝓐.2.1 hx).1
      have hinter_eq : (⋃₀ insert C 𝓐) ∩ J.V = (C ∩ J.V) ∪ ((⋃₀ 𝓐) ∩ J.V) := by
        rw [sUnion_insert, union_inter_distrib_right]
      have hdisj_V : Disjoint (C ∩ J.V) ((⋃₀ 𝓐) ∩ J.V) :=
        hdisj_C_𝓐.mono inter_subset_left inter_subset_left
      refine ⟨harc_union ▸ hfin_C.union hfin_𝓐, ?_⟩
      rw [harc_union, ncard_union_eq hdisj_arc hfin_C hfin_𝓐, hncard_C, hncard_𝓐,
        hinter_eq, ncard_union_eq hdisj_V (J.finite_V.subset inter_subset_right)
          (J.finite_V.subset inter_subset_right)]
  simpa [sUnion_cuffs] using hkey (cuffs S) (cuff_statement S hS).2.1 Subset.rfl

/-- For any seam graph `J` of a net `N` on a surface `S`,
`J.E.ncard = N.r + (bd S ∩ J.V).ncard`. -/
theorem ncard_E_seamGraph (hS : IsSurface S) (N : Net S) {J : Drawing S}
    (hJ : N.IsSeamGraphFor J) :
    J.E.ncard = N.r + (bd S ∩ J.V).ncard := by
  have : T2Space S := hS.2.1
  let c_int (i : Fin N.r) : C(unitInterval, S) :=
    ⟨N.φ ∘ N.f i, N.quotientMap_φ.continuous.comp (N.f i).continuous⟩
  let e_int (i : Fin N.r) : Set S := c_int i '' Ioo (0 : unitInterval) 1
  have he_int_mem : ∀ i : Fin N.r, e_int i ∈ J.E := by
    intro i
    refine (Drawing.eq_edge_of_injOn_Ioo J (c_int i) ?_ ?_ ?_ ?_).1
    · rw [hJ.2.2]
      exact ⟨i, Or.inl rfl⟩
    · rw [hJ.2.2]
      exact ⟨i, Or.inr rfl⟩
    · intro t ht
      rw [hJ.2.1, hJ.2.2]
      exact ⟨⟨N.f i t, N.range_f_subset_bd i ⟨t, rfl⟩, rfl⟩, N.notMem_seamV_of_mem_Ioo i ht⟩
    · intro t₁ ht₁ t₂ ht₂ h12
      rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht₁ h12 with hff | hfg
      · exact (N.injective_f i hff).symm
      · exact False.elim (N.internally_disjoint_gf i i t₁ ht₁ ⟨t₂, hfg⟩)
  have he_int_inj : Function.Injective e_int := by
    intro i j hij
    let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 := by
      constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t₀]
    have hmem : c_int i t₀ ∈ e_int j := hij ▸ ⟨t₀, ht₀, rfl⟩
    rcases hmem with ⟨s, hs, hs_eq⟩
    by_contra hne
    rcases N.eq_f_or_g_of_φ_eq_of_mem_Ioo i ht₀ hs_eq.symm with hff | hfg
    · exact N.internally_disjoint_ff i j hne t₀ ht₀ ⟨s, hff⟩
    · exact N.internally_disjoint_gf i j t₀ ht₀ ⟨s, hfg⟩
  let A : Set S := (J.U \ J.V) \ bd S
  let B : Set S := bd S \ J.V
  have hA_eq : A = ⋃ i : Fin N.r, e_int i := by
    ext p
    simp only [A, e_int, c_int, ContinuousMap.coe_mk, Function.comp_apply, Set.mem_sdiff,
      mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨hpU, hpV⟩, hpbd⟩
      rw [hJ.2.1] at hpU
      rw [hJ.2.2] at hpV
      obtain ⟨x, hxbd, rfl⟩ := hpU
      obtain ⟨i, w, hw, hφw, -, -⟩ :=
        N.exists_mem_Ioo_of_mem_bd_of_notMem_bd_of_notMem_seamV hxbd hpbd hpV
      exact ⟨i, w, hw, hφw⟩
    · rintro ⟨i, t, ht, rfl⟩
      rw [hJ.2.1, hJ.2.2]
      exact ⟨⟨⟨N.f i t, N.range_f_subset_bd i ⟨t, rfl⟩, rfl⟩,
        N.notMem_seamV_of_mem_Ioo i ht⟩, N.notMem_bd_of_mem_Ioo hS i ht⟩
  let U₁ : Set S := ⋃ i : Fin N.r, range (c_int i)
  have hU₁_closed : IsClosed U₁ :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (c_int i).continuous).isClosed
  have hA_sub_U₁ : A ⊆ U₁ := by
    rw [hA_eq]
    exact iUnion_mono fun i => image_subset_range _ _
  have hUV_eq : J.U \ J.V = A ∪ B := by
    ext p
    simp only [A, B, Set.mem_sdiff, mem_union]
    have hbd_sub : bd S ⊆ J.U := hJ.2.1 ▸ N.bd_subset_seamU
    by_cases hpbd : p ∈ bd S
    · exact ⟨fun ⟨_, hpV⟩ => Or.inr ⟨hpbd, hpV⟩,
        by rintro (⟨⟨hpU, hpV⟩, _⟩ | ⟨_, hpV⟩) <;> exact ⟨hbd_sub hpbd, hpV⟩⟩
    · constructor
      · intro hp
        exact Or.inl ⟨hp, hpbd⟩
      · rintro (⟨hp, _⟩ | ⟨hpbd', _⟩)
        · exact hp
        · exact False.elim (hpbd hpbd')
  have hAB_disj : ∀ x ∈ A ∪ B, x ∈ U₁ → x ∉ bd S := by
    intro x hx hu₁ hxbd
    rw [mem_iUnion] at hu₁
    rcases hu₁ with ⟨i, t, rfl⟩
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
    · rw [← hUV_eq] at hx
      exact hx.2 (hJ.2.2 ▸ ⟨i, Or.inl rfl⟩)
    · rw [← hUV_eq] at hx
      exact hx.2 (hJ.2.2 ▸ ⟨i, Or.inr rfl⟩)
    · exact N.notMem_bd_of_mem_Ioo hS i ht hxbd
  have harc_union : J.E = arcComponentsIn A ∪ arcComponentsIn B := by
    change arcComponentsIn (J.U \ J.V) = _
    rw [hUV_eq]
    exact GM11.arcComponentsIn_union hU₁_closed (isClosed_bd S) hA_sub_U₁ sdiff_subset hAB_disj
  have harc_A : arcComponentsIn A = range e_int := by
    ext E
    simp only [mem_range]
    constructor
    · intro hE
      have hEJ : E ∈ J.E := harc_union ▸ Or.inl hE
      obtain ⟨p, hpE⟩ := hE.1
      have hpA : p ∈ A := hE.2.1 hpE
      rw [hA_eq, mem_iUnion] at hpA
      obtain ⟨i, hpi⟩ := hpA
      exact ⟨i, J.edge_eq_of_mem (he_int_mem i) hEJ hpi hpE⟩
    · rintro ⟨i, rfl⟩
      rcases harc_union ▸ he_int_mem i with hEA | hEB
      · exact hEA
      · obtain ⟨p, hp⟩ := hEB.1
        have hpA : p ∈ A := by
          rw [hA_eq, mem_iUnion]
          exact ⟨i, hp⟩
        exact False.elim ( hpA.2 (hEB.2.1 hp).1 )
  have hdisj_arc : Disjoint (arcComponentsIn A) (arcComponentsIn B) := by
    rw [Set.disjoint_left]
    intro E hEA hEB
    obtain ⟨p, hp⟩ := hEA.1
    exact (hEA.2.1 hp).2 (hEB.2.1 hp).1
  obtain ⟨hfin_B, hncard_B⟩ := N.ncard_arcComponentsIn_bd_sdiff hS hJ
  have hfin_A : (arcComponentsIn A).Finite := by
    rw [harc_A]
    exact finite_range e_int
  have hncard_A : (arcComponentsIn A).ncard = N.r := by
    rw [harc_A, ncard_range_of_injective he_int_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [harc_union, ncard_union_eq hdisj_arc hfin_A hfin_B, hncard_A, hncard_B]

/-! ## 3. Cohomology of a net and Euler's formula ((2.2)) -/

local notation "K" => ZMod 2

/-- Universe-polymorphic local primitive of `φ : X → X → K` on `Φ : Set X`. -/
def Prim {X : Type u} [TopologicalSpace X] (φ : X → X → K) (Φ : Set X) (g : X → K) : Prop :=
  ∀ p ∈ Φ, ∃ W ∈ 𝓝 p, ∀ x ∈ W ∩ Φ, ∀ x' ∈ W ∩ Φ, φ x x' = g x + g x'

theorem exists_prim_disc {X : Type u} [TopologicalSpace X] {φ : X → X → K} (hφ : IsCoc φ)
    {Φ : Set X} (hD : IsClosedDisc Φ) : ∃ g, Prim φ Φ g := by
  obtain ⟨k, l, c⟩ := hD.exists_isChart
  obtain ⟨G, ε, hε, hG⟩ := exists_prim hφ c.gc
  refine ⟨G ∘ k, fun p hp => ?_⟩
  have hk : ContinuousWithinAt k Φ p := c.hc p hp
  have h1 : k ⁻¹' ball (k p) (ε / 2) ∈ 𝓝[Φ] p :=
    hk.preimage_mem_nhdsWithin (ball_mem_nhds _ (by positivity))
  obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h1
  refine ⟨W, hW, fun x hx x' hx' => ?_⟩
  have h2 := hG (k x) (c.hm hx.2) (k x') (c.hm hx'.2) (by
    have h3 : k x ∈ ball (k p) (ε / 2) := hWs hx
    have h4 : k x' ∈ ball (k p) (ε / 2) := hWs hx'
    rw [mem_ball, dist_eq_norm] at h3 h4
    have h5 : ‖k x - k x'‖ ≤ ‖k x - k p‖ + ‖k x' - k p‖ := by
      have : k x - k x' = (k x - k p) - (k x' - k p) := by ring
      rw [this]
      exact norm_sub_le _ _
    linarith)
  rw [c.gh hx.2, c.gh hx'.2] at h2
  rw [h2, CharTwo.neg_eq]
  rfl

theorem const_of_locally {X : Type u} [TopologicalSpace X] {C : Set X}
    (hC : IsPreconnected C)
    {u : X → K} (h : ∀ p ∈ C, ∃ W ∈ 𝓝 p, ∀ x ∈ W ∩ C, u x = u p)
    {a b : X} (ha : a ∈ C) (hb : b ∈ C) : u a = u b := by
  have hp : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  let f : C → K := fun x => u x
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨W, hW, h1⟩ := h x.val x.property
    have h2 : Subtype.val ⁻¹' W ∈ 𝓝 x :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hW
    exact Filter.mem_of_superset h2 fun y hy => h1 y.val ⟨hy, y.property⟩
  exact hf.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

theorem Prim.const {X : Type u} [TopologicalSpace X] {φ : X → X → K} {Φ Φ' C : Set X}
    {g g' : X → K} (h : Prim φ Φ g) (h' : Prim φ Φ' g') (hC : IsPreconnected C)
    (hs : C ⊆ Φ) (hs' : C ⊆ Φ') {a b : X} (ha : a ∈ C) (hb : b ∈ C) :
    g a + g' a = g b + g' b := by
  refine const_of_locally hC (u := fun x => g x + g' x) (fun p hp => ?_) ha hb
  obtain ⟨W, hW, h1⟩ := h p (hs hp)
  obtain ⟨W', hW', h2⟩ := h' p (hs' hp)
  refine ⟨W ∩ W', Filter.inter_mem hW hW', fun x hx => ?_⟩
  have h3 := h1 p ⟨mem_of_mem_nhds hW, hs hp⟩ x ⟨hx.1.1, hs hx.2⟩
  have h4 := h2 p ⟨mem_of_mem_nhds hW', hs' hp⟩ x ⟨hx.1.2, hs' hx.2⟩
  have h5 := h3.symm.trans h4
  have h6 : g x + g' x + (g p + g' p) = (g p + g x) + (g' p + g' x) := by ring
  have h7 : g x + g' x + (g p + g' p) = 0 := by
    rw [h6, h5]
    exact CharTwo.add_self_eq_zero _
  exact CharTwo.add_eq_zero.mp h7

/-- The vertex set `N.seamV` of a net `N` is finite. -/
theorem finite_seamV (N : Net S) : N.seamV.Finite := by
  refine (finite_iUnion fun i : Fin N.r =>
    (finite_singleton (N.φ (N.f i 1))).insert (N.φ (N.f i 0))).subset fun v hv => ?_
  rcases hv with ⟨i, h0 | h1⟩
  · exact mem_iUnion.mpr ⟨i, Or.inl h0.symm⟩
  · exact mem_iUnion.mpr ⟨i, Or.inr (mem_singleton_iff.mpr h1.symm)⟩

/-- Submodule of `N.seamV → K` consisting of functions that are constant on `C ∩ N.seamV` for each
cuff `C ∈ cuffs S`. -/
def wBd (N : Net S) : Submodule K (N.seamV → K) where
  carrier := {w : N.seamV → K |
    ∀ C ∈ cuffs S, ∀ x : N.seamV, x.val ∈ C → ∀ y : N.seamV, y.val ∈ C → w x = w y}
  add_mem' {w₁ w₂} hw₁ hw₂ C hC x hx y hy := by
    simp [hw₁ C hC x hx y hy, hw₂ C hC x hx y hy]
  zero_mem' _ _ _ _ _ _ := rfl
  smul_mem' c {w} hw C hC x hx y hy := by
    simp [hw C hC x hx y hy]

/-- The coboundary linear map `δ : N.wBd →ₗ[K] (Fin N.r → K)` sending `w` to
`i ↦ w(φ(f_i(0))) + w(φ(f_i(1)))`. -/
def δ (N : Net S) : N.wBd →ₗ[K] (Fin N.r → K) where
  toFun w i :=
    w.val ⟨N.φ (N.f i 0), i, Or.inl rfl⟩ + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩
  map_add' w₁ w₂ := by
    ext i
    change (w₁.val _ + w₂.val _) + (w₁.val _ + w₂.val _) =
        (w₁.val _ + w₁.val _) + (w₂.val _ + w₂.val _)
    ring
  map_smul' c w := by
    ext i
    change c * w.val _ + c * w.val _ = c * (w.val _ + w.val _)
    ring

/-- Helper constructing the cuff containing a boundary point `x ∈ bd S`. -/
private noncomputable def cuffOf {x : S} (hx : x ∈ bd S) : cuffs S :=
  ⟨connectedComponentIn (bd S) x, x, hx, rfl⟩

private theorem cuffOf_eq {C : cuffs S} {x : S} (hx : x ∈ C.val) (hxbd : x ∈ bd S) :
    cuffOf hxbd = C := by
  apply Subtype.ext
  obtain ⟨z, _, hC⟩ := C.property
  change connectedComponentIn (bd S) x = C.val
  rw [← hC] at hx ⊢
  exact (connectedComponentIn_eq hx).symm

/-- The dimension of `N.wBd` satisfies
`Module.finrank K N.wBd + (bd S ∩ N.seamV).ncard = N.seamV.ncard + (cuffs S).ncard`. -/
theorem finrank_wBd (hS : IsSurface S) (N : Net S) (hpos : 0 < N.r) :
    Module.finrank K N.wBd + (bd S ∩ N.seamV).ncard =
      N.seamV.ncard + (cuffs S).ncard := by
  classical
  have : T2Space S := hS.2.1
  have hfin_V : N.seamV.Finite := N.finite_seamV
  have hfin_cuffs : (cuffs S).Finite := (cuff_statement S hS).2.1
  have hfin_int : (N.seamV \ bd S).Finite := hfin_V.sdiff
  have hfin_bd : (bd S ∩ N.seamV).Finite := hfin_V.subset inter_subset_right
  let _ : Fintype N.seamV := hfin_V.fintype
  let _ : Fintype ↑(N.seamV \ bd S) := hfin_int.fintype
  let _ : Fintype ↑(cuffs S) := hfin_cuffs.fintype
  have hne_cuff : ∀ C : cuffs S, ∃ v : N.seamV, v.val ∈ C.val := by
    intro C
    obtain ⟨x, hxC, hxV⟩ := N.cuff_inter_seamV_nonempty hS hpos C.property
    exact ⟨⟨x, hxV⟩, hxC⟩
  choose v_C hv_C using hne_cuff
  let toFun : N.wBd → (↑(N.seamV \ bd S) → K) × (↑(cuffs S) → K) := fun w =>
    (fun x => w.val ⟨x.val, x.property.1⟩, fun C => w.val (v_C C))
  let invFun : (↑(N.seamV \ bd S) → K) × (↑(cuffs S) → K) → N.wBd := fun p =>
    ⟨fun x =>
      if hx : x.val ∈ bd S then
        p.2 (cuffOf hx)
      else
        p.1 ⟨x.val, x.property, hx⟩,
      by
        intro C hC x hxC y hyC
        have hxbd : x.val ∈ bd S := sUnion_cuffs (S := S) ▸ ⟨C, hC, hxC⟩
        have hybd : y.val ∈ bd S := sUnion_cuffs (S := S) ▸ ⟨C, hC, hyC⟩
        simp only [hxbd, hybd, ↓reduceDIte]
        rw [cuffOf_eq (C := ⟨C, hC⟩) hxC hxbd, cuffOf_eq (C := ⟨C, hC⟩) hyC hybd]⟩
  let e : N.wBd ≃ₗ[K] ((↑(N.seamV \ bd S) → K) × (↑(cuffs S) → K)) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun w₁ w₂ => by
        ext x <;> rfl
      map_smul' := fun c w => by
        ext x <;> rfl
      left_inv := fun w => by
        ext x
        dsimp only [toFun, invFun]
        split_ifs with hxbd
        · have hxC : x.val ∈ (cuffOf hxbd).val := mem_connectedComponentIn hxbd
          exact w.property (cuffOf hxbd).val (cuffOf hxbd).property (v_C (cuffOf hxbd)) (hv_C
              (cuffOf hxbd)) x hxC
        · rfl
      right_inv := fun p => by
        ext x
        · dsimp only [toFun, invFun]
          have hnot : ¬ (x.val : S) ∈ bd S := x.property.2
          simp only [hnot, ↓reduceDIte]
        · dsimp only [toFun, invFun]
          have hbd : (v_C x).val ∈ bd S := sUnion_cuffs (S := S) ▸ ⟨x.val, x.property, hv_C x⟩
          simp only [hbd, ↓reduceDIte]
          rw [cuffOf_eq (hv_C x) hbd] }
  have hfinrank : Module.finrank K N.wBd =
      (N.seamV \ bd S).ncard + (cuffs S).ncard := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hpart : (N.seamV \ bd S).ncard + (bd S ∩ N.seamV).ncard = N.seamV.ncard := by
    have hunion : (N.seamV \ bd S) ∪ (bd S ∩ N.seamV) = N.seamV := by
      ext x
      simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
      tauto
    have hdisj : Disjoint (N.seamV \ bd S) (bd S ∩ N.seamV) := by
      rw [Set.disjoint_left]
      exact fun _ hx hy => hx.2 hy.1
    rw [← ncard_union_eq hdisj hfin_int hfin_bd, hunion]
  omega

/-- Key connectedness lemma on `bd N.D`: if `d : N.D → K` and `w ∈ N.wBd` satisfy:
1. `d (N.f i 0) + d (N.f i 1) = N.δ w i` and `d (N.g i 0) + d (N.g i 1) = N.δ w i` for all `i`,
2. `d` is locally constant on `bd N.D ∩ N.φ ⁻¹' (bd S)`,
then `x ↦ d x + w.1 ⟨N.φ x, hx⟩` is constant on `N.φ ⁻¹' N.seamV`. -/
theorem bd_D_const_of_cuff_and_seam (hS : IsSurface S) (N : Net S) (hpos : 0 < N.r)
    (d : N.D → K) (w : N.wBd)
    (hdf : ∀ i : Fin N.r, d (N.f i 0) + d (N.f i 1) = N.δ w i)
    (hdg : ∀ i : Fin N.r, d (N.g i 0) + d (N.g i 1) = N.δ w i)
    (hloc : ∀ p ∈ bd N.D ∩ N.φ ⁻¹' (bd S),
      ∃ W ∈ 𝓝 p, ∀ x ∈ W ∩ (bd N.D ∩ N.φ ⁻¹' (bd S)), d x = d p)
    {x z : N.D} (hx : N.φ x ∈ N.seamV) (hz : N.φ z ∈ N.seamV) :
    d x + w.val ⟨N.φ x, hx⟩ = d z + w.val ⟨N.φ z, hz⟩ := by
  classical
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have : T2Space S := hS.2.1
  have hne_cuff : ∀ C : cuffs S, ∃ v : N.seamV, v.val ∈ C.val := by
    intro C
    obtain ⟨y, hyC, hyV⟩ := N.cuff_inter_seamV_nonempty hS hpos C.property
    exact ⟨⟨y, hyV⟩, hyC⟩
  choose v_C hv_C using hne_cuff
  let val_f (i : Fin N.r) : K := d (N.f i 0) + w.val ⟨N.φ (N.f i 0), i, Or.inl rfl⟩
  let val_g (i : Fin N.r) : K := d (N.g i 0) + w.val ⟨N.φ (N.g i 0), i, Or.inl (N.φ_f_eq_φ_g i 0)⟩
  have hval_f1 : ∀ i : Fin N.r,
      d (N.f i 1) + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩ = val_f i := by
    intro i
    have h1 := hdf i
    change d (N.f i 0) + d (N.f i 1) =
      w.val ⟨N.φ (N.f i 0), i, Or.inl rfl⟩ + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩ at h1
    have h2 : (d (N.f i 1) + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩) + val_f i =
        (d (N.f i 0) + d (N.f i 1)) +
          (w.val ⟨N.φ (N.f i 0), i, Or.inl rfl⟩ + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩) := by
      dsimp [val_f]; ring
    refine CharTwo.add_eq_zero.mp ?_
    rw [h2, h1, CharTwo.add_self_eq_zero]
  have hval_g1 : ∀ i : Fin N.r,
      d (N.g i 1) + w.val ⟨N.φ (N.g i 1), i, Or.inr (N.φ_f_eq_φ_g i 1)⟩ = val_g i := by
    intro i
    have h1 := hdg i
    change d (N.g i 0) + d (N.g i 1) =
      w.val ⟨N.φ (N.f i 0), i, Or.inl rfl⟩ + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩ at h1
    have hw0 : (⟨N.φ (N.g i 0), i, Or.inl (N.φ_f_eq_φ_g i 0)⟩ : N.seamV) =
        ⟨N.φ (N.f i 0), i, Or.inl rfl⟩ := Subtype.ext (N.φ_f_eq_φ_g i 0).symm
    have hw1 : (⟨N.φ (N.g i 1), i, Or.inr (N.φ_f_eq_φ_g i 1)⟩ : N.seamV) =
        ⟨N.φ (N.f i 1), i, Or.inr rfl⟩ := Subtype.ext (N.φ_f_eq_φ_g i 1).symm
    rw [hw1]
    have h2 : (d (N.g i 1) + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩) + val_g i =
        (d (N.g i 0) + d (N.g i 1)) +
          (w.val ⟨N.φ (N.f i 0), i, Or.inl rfl⟩ + w.val ⟨N.φ (N.f i 1), i, Or.inr rfl⟩) := by
      dsimp [val_g]; rw [hw0]; ring
    refine CharTwo.add_eq_zero.mp ?_
    rw [h2, h1, CharTwo.add_self_eq_zero]
  let u : N.D → K := fun y =>
    if hyV : N.φ y ∈ N.seamV then
      d y + w.val ⟨N.φ y, hyV⟩
    else if hyf : ∃ i : Fin N.r, y ∈ range (N.f i) then
      val_f hyf.choose
    else if hyg : ∃ i : Fin N.r, y ∈ range (N.g i) then
      val_g hyg.choose
    else if hybd : N.φ y ∈ bd S then
      d y + w.val (v_C (cuffOf hybd))
    else 0
  have hu_f : ∀ (i : Fin N.r) (t : unitInterval), u (N.f i t) = val_f i := by
    intro i t
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
    · have hV : N.φ (N.f i 0) ∈ N.seamV := ⟨i, Or.inl rfl⟩
      simp only [u, hV, ↓reduceDIte, val_f]
    · have hV : N.φ (N.f i 1) ∈ N.seamV := ⟨i, Or.inr rfl⟩
      simp only [u, hV, ↓reduceDIte]
      exact hval_f1 i
    · have hnV : N.φ (N.f i t) ∉ N.seamV := N.notMem_seamV_of_mem_Ioo i ht
      have hrf : ∃ j : Fin N.r, N.f i t ∈ range (N.f j) := ⟨i, t, rfl⟩
      simp only [u, hnV, hrf, ↓reduceDIte]
      obtain ⟨s, hs⟩ := hrf.choose_spec
      by_contra hne
      have hij : i ≠ hrf.choose := fun h => hne (h ▸ rfl)
      exact N.internally_disjoint_ff i hrf.choose hij t ht ⟨s, hs⟩
  have hu_g : ∀ (i : Fin N.r) (t : unitInterval), u (N.g i t) = val_g i := by
    intro i t
    rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
    · have hV : N.φ (N.g i 0) ∈ N.seamV := ⟨i, Or.inl (N.φ_f_eq_φ_g i 0)⟩
      simp only [u, hV, ↓reduceDIte, val_g]
    · have hV : N.φ (N.g i 1) ∈ N.seamV := ⟨i, Or.inr (N.φ_f_eq_φ_g i 1)⟩
      simp only [u, hV, ↓reduceDIte]
      exact hval_g1 i
    · have hnV : N.φ (N.g i t) ∉ N.seamV := by
        rw [← N.φ_f_eq_φ_g i t]
        exact N.notMem_seamV_of_mem_Ioo i ht
      have hnf : ¬ ∃ j : Fin N.r, N.g i t ∈ range (N.f j) := by
        rintro ⟨j, s, hs⟩
        exact N.internally_disjoint_gf i j t ht ⟨s, hs⟩
      have hrg : ∃ j : Fin N.r, N.g i t ∈ range (N.g j) := ⟨i, t, rfl⟩
      simp only [u, hnV, hnf, hrg, ↓reduceDIte]
      obtain ⟨s, hs⟩ := hrg.choose_spec
      by_contra hne
      have hij : i ≠ hrg.choose := fun h => hne (h ▸ rfl)
      exact N.internally_disjoint_gg i hrg.choose hij t ht ⟨s, hs⟩
  have hu_cuff : ∀ (C : cuffs S) (y : N.D), y ∈ bd N.D ∩ N.φ ⁻¹' C.val →
      u y = d y + w.val (v_C C) := by
    intro C y ⟨hybd_D, hyC⟩
    have hybdS : N.φ y ∈ bd S := sUnion_cuffs (S := S) ▸ ⟨C.val, C.property, hyC⟩
    by_cases hyV : N.φ y ∈ N.seamV
    · simp only [u, hyV, ↓reduceDIte]
      rw [w.property C.val C.property ⟨N.φ y, hyV⟩ hyC (v_C C) (hv_C C)]
    · have hnf : ¬ ∃ i : Fin N.r, y ∈ range (N.f i) := by
        rintro ⟨i, t, rfl⟩
        rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact hyV ⟨i, Or.inl rfl⟩
        · exact hyV ⟨i, Or.inr rfl⟩
        · exact N.notMem_bd_of_mem_Ioo hS i ht hybdS
      have hng : ¬ ∃ i : Fin N.r, y ∈ range (N.g i) := by
        rintro ⟨i, t, rfl⟩
        have hyV' : N.φ (N.f i t) ∉ N.seamV := by rwa [N.φ_f_eq_φ_g i t]
        have hybdS' : N.φ (N.f i t) ∈ bd S := by rwa [N.φ_f_eq_φ_g i t]
        rcases unitInterval_eq_zero_or_one_or_mem_Ioo t with rfl | rfl | ht
        · exact hyV' ⟨i, Or.inl rfl⟩
        · exact hyV' ⟨i, Or.inr rfl⟩
        · exact N.notMem_bd_of_mem_Ioo hS i ht hybdS'
      simp only [u, hyV, hnf, hng, hybdS, ↓reduceDIte]
      rw [cuffOf_eq hyC hybdS]
  have hu_loc : ∀ p ∈ bd N.D, ∃ W ∈ 𝓝 p, ∀ y ∈ W ∩ bd N.D, u y = u p := by
    intro p hp
    let F_f : Set N.D := ⋃ (i : Fin N.r) (_ : p ∉ range (N.f i)), range (N.f i)
    let F_g : Set N.D := ⋃ (i : Fin N.r) (_ : p ∉ range (N.g i)), range (N.g i)
    let F_c : Set N.D :=
      ⋃ (C ∈ cuffs S) (_ : p ∉ bd N.D ∩ N.φ ⁻¹' C), (bd N.D ∩ N.φ ⁻¹' C)
    have hFf_cl : IsClosed F_f :=
      isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        (isCompact_range (N.f i).continuous).isClosed
    have hFg_cl : IsClosed F_g :=
      isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        (isCompact_range (N.g i).continuous).isClosed
    have hFc_cl : IsClosed F_c := by
      refine (cuff_statement S hS).2.1.isClosed_biUnion fun C hC =>
        isClosed_iUnion_of_finite fun _ => (isClosed_bd N.D).inter ?_
      exact (isClosed_of_mem_cuffs hS hC).preimage N.quotientMap_φ.continuous
    have hp_not_F : p ∈ (F_f ∪ F_g ∪ F_c)ᶜ := by
      rintro ((h | h) | h)
      · obtain ⟨i, hni, hi⟩ := mem_iUnion₂.mp h
        exact hni hi
      · obtain ⟨i, hni, hi⟩ := mem_iUnion₂.mp h
        exact hni hi
      · obtain ⟨C, _, h⟩ := mem_iUnion₂.mp h
        obtain ⟨hni, hi⟩ := mem_iUnion.mp h
        exact hni hi
    have hW₁_mem : (F_f ∪ F_g ∪ F_c)ᶜ ∈ 𝓝 p :=
      ((hFf_cl.union hFg_cl).union hFc_cl).isOpen_compl.mem_nhds hp_not_F
    have hW₂_mem : ∃ W₂ ∈ 𝓝 p, p ∈ bd N.D ∩ N.φ ⁻¹' (bd S) →
        ∀ y ∈ W₂ ∩ (bd N.D ∩ N.φ ⁻¹' (bd S)), d y = d p := by
      by_cases hp_bd : p ∈ bd N.D ∩ N.φ ⁻¹' (bd S)
      · obtain ⟨W₂, hW₂, h2⟩ := hloc p hp_bd
        exact ⟨W₂, hW₂, fun _ => h2⟩
      · exact ⟨univ, univ_mem, fun h => False.elim (hp_bd h)⟩
    obtain ⟨W₂, hW₂, hW₂_eq⟩ := hW₂_mem
    refine ⟨(F_f ∪ F_g ∪ F_c)ᶜ ∩ W₂, Filter.inter_mem hW₁_mem hW₂, fun y ⟨⟨hyF, hyW₂⟩, hybd⟩ => ?_⟩
    by_cases hybdS : N.φ y ∈ bd S
    · obtain ⟨C, hC, hyC⟩ := sUnion_cuffs (S := S) ▸ hybdS
      have hpC : p ∈ bd N.D ∩ N.φ ⁻¹' C := by
        by_contra hnp
        exact hyF (Or.inr (mem_iUnion₂.mpr ⟨C, hC, mem_iUnion.mpr ⟨hnp, hybd, hyC⟩⟩))
      have hpbdS : N.φ p ∈ bd S := sUnion_cuffs (S := S) ▸ ⟨C, hC, hpC.2⟩
      rw [hu_cuff ⟨C, hC⟩ y ⟨hybd, hyC⟩, hu_cuff ⟨C, hC⟩ p hpC,
        hW₂_eq ⟨hp, hpbdS⟩ y ⟨hyW₂, hybd, hybdS⟩]
    · have hy_fg : ∃ i : Fin N.r, y ∈ range (N.f i) ∨ y ∈ range (N.g i) := by
        by_cases hyV : N.φ y ∈ N.seamV
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (N.preimage_seamV_subset_endpoints hyV)
          simp only [mem_insert_iff, mem_singleton_iff] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · exact ⟨i, Or.inl ⟨0, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨1, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨0, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨1, rfl⟩⟩
        · obtain ⟨i, w', _, _, hfib, -⟩ :=
            N.exists_mem_Ioo_of_mem_bd_of_notMem_bd_of_notMem_seamV hybd hybdS hyV
          have hy_mem : y ∈ N.φ ⁻¹' {N.φ y} := rfl
          rw [hfib, mem_insert_iff, mem_singleton_iff] at hy_mem
          rcases hy_mem with rfl | rfl
          · exact ⟨i, Or.inl ⟨w', rfl⟩⟩
          · exact ⟨i, Or.inr ⟨w', rfl⟩⟩
      rcases hy_fg with ⟨i, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩
      · have hpf : p ∈ range (N.f i) := by
          by_contra hnp
          exact hyF (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, hnp, t, rfl⟩)))
        rcases hpf with ⟨s, rfl⟩
        rw [hu_f i t, hu_f i s]
      · have hpg : p ∈ range (N.g i) := by
          by_contra hnp
          exact hyF (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hnp, t, rfl⟩)))
        rcases hpg with ⟨s, rfl⟩
        rw [hu_g i t, hu_g i s]
  have hxbd : x ∈ bd N.D := by
    rw [← N.preimage_seamU]
    rcases hx with ⟨i, h0 | h1⟩
    · exact ⟨N.f i 0, N.range_f_subset_bd i ⟨0, rfl⟩, h0⟩
    · exact ⟨N.f i 1, N.range_f_subset_bd i ⟨1, rfl⟩, h1⟩
  have hzbd : z ∈ bd N.D := by
    rw [← N.preimage_seamU]
    rcases hz with ⟨i, h0 | h1⟩
    · exact ⟨N.f i 0, N.range_f_subset_bd i ⟨0, rfl⟩, h0⟩
    · exact ⟨N.f i 1, N.range_f_subset_bd i ⟨1, rfl⟩, h1⟩
  have heq := const_of_locally N.isOArc_bd_D.isPreconnected hu_loc hxbd hzbd
  simpa only [u, hx, hz, ↓reduceDIte] using heq

/-- The rank of `N.δ` satisfies `Module.finrank K (LinearMap.range N.δ) + 1 = Module.finrank K
N.wBd`. -/
theorem finrank_range_δ (hS : IsSurface S) (N : Net S) (hpos : 0 < N.r) :
    Module.finrank K (LinearMap.range N.δ) + 1 = Module.finrank K N.wBd := by
  have : T2Space S := hS.2.1
  have hfin_V : N.seamV.Finite := N.finite_seamV
  let _ : Fintype N.seamV := hfin_V.fintype
  let _ : FiniteDimensional K N.wBd := inferInstance
  have h1 := LinearMap.finrank_range_add_finrank_ker N.δ
  rw [← h1]
  congr 1
  let one_W : N.wBd := ⟨fun _ => 1, fun _ _ _ _ _ _ => rfl⟩
  have hone_ker : one_W ∈ LinearMap.ker N.δ := by
    rw [LinearMap.mem_ker]
    ext i
    exact CharTwo.add_self_eq_zero 1
  have hker_eq : LinearMap.ker N.δ = Submodule.span K {one_W} := by
    refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hone_ker)
    rw [LinearMap.mem_ker] at hw
    let v₀ : N.seamV := ⟨N.φ (N.f ⟨0, hpos⟩ 0), ⟨0, hpos⟩, Or.inl rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨w.val v₀, ?_⟩
    ext v
    change w.val v₀ * 1 = w.val v
    rw [mul_one]
    obtain ⟨x, hx⟩ := N.quotientMap_φ.surjective v.val
    have hxV : N.φ x ∈ N.seamV := hx.symm ▸ v.property
    have hconst := N.bd_D_const_of_cuff_and_seam hS hpos 0 w
      (fun i => by simp [congr_fun hw i])
      (fun i => by simp [congr_fun hw i])
      (fun p _ => ⟨univ, univ_mem, fun _ _ => rfl⟩)
      (⟨⟨0, hpos⟩, Or.inl rfl⟩ : N.φ (N.f ⟨0, hpos⟩ 0) ∈ N.seamV) hxV
    simp only [Pi.zero_apply, zero_add] at hconst
    have hv_eq : (⟨N.φ x, hxV⟩ : N.seamV) = v := Subtype.ext hx
    rwa [hv_eq] at hconst
  rw [hker_eq]
  refine (finrank_span_singleton ?_).symm
  intro h0
  let v₀ : N.seamV := ⟨N.φ (N.f ⟨0, hpos⟩ 0), ⟨0, hpos⟩, Or.inl rfl⟩
  have : (1 : K) = 0 := congr_fun (congr_arg Subtype.val h0) v₀
  exact one_ne_zero this

end Net
end PaperLib.GraphMinor.GM07
end
