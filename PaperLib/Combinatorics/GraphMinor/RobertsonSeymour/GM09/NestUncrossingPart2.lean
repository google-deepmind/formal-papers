/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossingPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.PlanarNests
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscGrow

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossing`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossingPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
open PlanarNests (exists_first_hit_split not_isLink_self_of_mem_edges_of_isSimple)
universe u v
variable {α : Type u} {β : Type v}
open Topology Metric

private theorem IsLineWithEnds.isPreconnected_sdiff_left {L : Set EuclideanPlane}
    {a b : EuclideanPlane} (h : IsLineWithEnds L a b) : IsPreconnected (L \ {a}) := by
  obtain ⟨f, hf0, _⟩ := h
  have hEq : L \ {a} = (fun t => (f t).val) '' Ioc (0 : unitInterval) 1 := by
    ext x
    constructor
    · rintro ⟨hxL, hxa⟩
      obtain ⟨t, ht⟩ := f.surjective ⟨x, hxL⟩
      have hx' : (f t).val = x := congrArg Subtype.val ht
      refine ⟨t, ⟨lt_of_le_of_ne unitInterval.nonneg' ?_, unitInterval.le_one'⟩, hx'⟩
      rintro rfl
      exact hxa (hx'.symm.trans hf0)
    · rintro ⟨t, ⟨h0, _⟩, rfl⟩
      refine ⟨(f t).property, ?_⟩
      intro h'
      have := f.injective (Subtype.ext (h'.trans hf0.symm))
      exact h0.ne this.symm
  rw [hEq]
  exact isPreconnected_Ioc.image _ (by fun_prop)

private theorem IsLineWithEnds.isPreconnected {L : Set EuclideanPlane} {a b : EuclideanPlane}
    (h : IsLineWithEnds L a b) : IsPreconnected L := by
  obtain ⟨f, _, _⟩ := h
  have hEq : L = (fun t => (f t).val) '' univ := by
    ext x
    constructor
    · intro hxL
      obtain ⟨t, ht⟩ := f.surjective ⟨x, hxL⟩
      exact ⟨t, mem_univ t, congrArg Subtype.val ht⟩
    · rintro ⟨t, _, rfl⟩
      exact (f t).property
  rw [hEq]
  exact isPreconnected_univ.image _ (by fun_prop)

private theorem disc_mono_of_subset {Y D₁ D₂ : Set EuclideanPlane}
    (hY : IsClosedDisc Y) (hD₁Y : D₁ ⊆ Y) (hD₂Y : D₂ ⊆ Y)
    (hD₁ : IsClosedDisc D₁) (hD₂ : IsClosedDisc D₂)
    (hbd : discBd D₁ ⊆ D₂) : D₁ ⊆ D₂ := by
  obtain ⟨Δ, ⟨hΔD₂, hΔ_disc, hΔ_bd, -⟩, -⟩ :=
    disc_oArc D₂ (discBd D₁) hD₂ hbd hD₁.isOArc_discBd
  obtain ⟨Δ', ⟨-, -, -, -⟩, huniq⟩ :=
    disc_oArc Y (discBd D₁) hY ((Surface.discBd_subset D₁).trans hD₁Y) hD₁.isOArc_discBd
  have h1 : D₁ = Δ' := huniq D₁ hD₁Y hD₁ rfl
  have h2 : Δ = Δ' := huniq Δ (hΔD₂.trans hD₂Y) hΔ_disc hΔ_bd
  rw [h1, ← h2]
  exact hΔD₂

/-- If `L` is an outer chord of a closed disc `D ⊆ Y` (with `L ∩ D = {s, t}`), then one of the two
arcs `A₁, A₂` of `discBd D` between `s` and `t` forms with `L` the boundary of a closed disc
`Δ_k ⊆ Y` containing `D`. -/
private theorem outer_chord_disc_contains {Y D A₁ A₂ L : Set EuclideanPlane} {s t : EuclideanPlane}
    (hY : IsClosedDisc Y) (hD : IsClosedDisc D) (hDY : D ⊆ Y)
    (hA₁ : IsLineWithEnds A₁ s t) (hA₂ : IsLineWithEnds A₂ s t) (hL : IsLineWithEnds L s t)
    (hA_inter : A₁ ∩ A₂ = {s, t}) (hA_union : A₁ ∪ A₂ = discBd D)
    (hLY : L ⊆ Y) (hLD : L ∩ D = {s, t}) :
    (∃ Δ₁ ⊆ Y, IsClosedDisc Δ₁ ∧ discBd Δ₁ = L ∪ A₁ ∧ D ⊆ Δ₁) ∨
    (∃ Δ₂ ⊆ Y, IsClosedDisc Δ₂ ∧ discBd Δ₂ = L ∪ A₂ ∧ D ⊆ Δ₂) := by
  have hman : ∀ x : EuclideanPlane, IsManifoldPoint x := isManifoldPoint_plane
  have hbdD : discBd D ⊆ D := Surface.discBd_subset D
  have hA₁D : A₁ ⊆ discBd D := hA_union ▸ subset_union_left
  have hA₂D : A₂ ⊆ discBd D := hA_union ▸ subset_union_right
  have hs_in : s ∈ A₁ ∩ A₂ := by rw [hA_inter]; exact mem_insert s _
  have ht_in : t ∈ A₁ ∩ A₂ := by rw [hA_inter]; exact mem_insert_of_mem s rfl
  have hs_L : s ∈ L := by
    have : s ∈ L ∩ D := by rw [hLD]; exact mem_insert s _
    exact this.1
  have ht_L : t ∈ L := by
    have : t ∈ L ∩ D := by rw [hLD]; exact mem_insert_of_mem s rfl
    exact this.1
  have hLA₁_inter : L ∩ A₁ ⊆ {s, t} := by
    intro x ⟨hxL, hxA₁⟩
    have : x ∈ L ∩ D := ⟨hxL, hbdD (hA₁D hxA₁)⟩
    rwa [hLD] at this
  have hLA₂_inter : L ∩ A₂ ⊆ {s, t} := by
    intro x ⟨hxL, hxA₂⟩
    have : x ∈ L ∩ D := ⟨hxL, hbdD (hA₂D hxA₂)⟩
    rwa [hLD] at this
  have hO₁ : IsOArc (L ∪ A₁) := PaperLib.GraphMinor.GM14.isOArc_union hL hA₁ hLA₁_inter
  have hO₂ : IsOArc (L ∪ A₂) := PaperLib.GraphMinor.GM14.isOArc_union hL hA₂ hLA₂_inter
  have hLA₁_Y : L ∪ A₁ ⊆ Y := union_subset hLY ((hA₁D.trans hbdD).trans hDY)
  have hLA₂_Y : L ∪ A₂ ⊆ Y := union_subset hLY ((hA₂D.trans hbdD).trans hDY)
  obtain ⟨Δ₁, ⟨hΔ₁Y, hΔ₁, hΔ₁_bd, -⟩, -⟩ := disc_oArc Y (L ∪ A₁) hY hLA₁_Y hO₁
  obtain ⟨Δ₂, ⟨hΔ₂Y, hΔ₂, hΔ₂_bd, -⟩, hΔ₂_uniq⟩ := disc_oArc Y (L ∪ A₂) hY hLA₂_Y hO₂
  have hdisj : Disjoint (discInt D) (discBd Δ₁) := by
    rw [hΔ₁_bd, disjoint_left]
    rintro x ⟨hxD, hx_nbd⟩ (hxL | hxA₁)
    · have hx_st : x ∈ ({s, t} : Set EuclideanPlane) := by
        rw [← hLD]; exact ⟨hxL, hxD⟩
      rcases hx_st with rfl | rfl
      · exact hx_nbd (hA₁D hs_in.1)
      · exact hx_nbd (hA₁D ht_in.1)
    · exact hx_nbd (hA₁D hxA₁)
  rcases hΔ₁.side hman hD.isPreconnected_discInt hdisj with hin | hout
  · left
    refine ⟨Δ₁, hΔ₁Y, hΔ₁, hΔ₁_bd, ?_⟩
    exact hD.subset_closure_discInt.trans
      (closure_minimal (hin.trans (discInt_subset Δ₁)) hΔ₁.isClosed)
  · right
    have hA₂_out : Disjoint (A₂ \ {s, t}) Δ₁ := by
      rw [disjoint_left]
      rintro x ⟨hxA₂, hx_nst⟩ hxΔ₁
      have hxD : x ∈ D := hbdD (hA₂D hxA₂)
      have hx_not_bd₁ : x ∉ discBd Δ₁ := by
        rw [hΔ₁_bd]
        rintro (hxL | hxA₁)
        · have : x ∈ L ∩ D := ⟨hxL, hxD⟩
          rw [hLD] at this
          exact hx_nst this
        · have : x ∈ A₁ ∩ A₂ := ⟨hxA₁, hxA₂⟩
          rw [hA_inter] at this
          exact hx_nst this
      have hx_int₁ : x ∈ discInt Δ₁ := ⟨hxΔ₁, hx_not_bd₁⟩
      have hx_cl : x ∈ closure (discInt D) := hD.subset_closure_discInt hxD
      obtain ⟨w, hw₁, hwD⟩ := mem_closure_iff.mp hx_cl _ (hΔ₁.isOpen_discInt hman) hx_int₁
      exact disjoint_left.mp hout hwD hw₁.1
    have hinter : Δ₁ ∩ D = A₁ := by
      apply subset_antisymm
      · rintro x ⟨hxΔ₁, hxD⟩
        by_cases hx_bd : x ∈ discBd D
        · rw [← hA_union] at hx_bd
          rcases hx_bd with hxA₁ | hxA₂
          · exact hxA₁
          · by_cases hx_st : x ∈ ({s, t} : Set EuclideanPlane)
            · rcases hx_st with rfl | rfl
              · exact hs_in.1
              · exact ht_in.1
            · exact (disjoint_left.mp hA₂_out ⟨hxA₂, hx_st⟩ hxΔ₁).elim
        · exact (disjoint_left.mp hout ⟨hxD, hx_bd⟩ hxΔ₁).elim
      · intro x hxA₁
        exact ⟨(Surface.discBd_subset Δ₁) (hΔ₁_bd ▸ Or.inr hxA₁), hbdD (hA₁D hxA₁)⟩
    have hu := disc_union Δ₁ D A₁ s t hΔ₁ hD hA₁ hinter
      (hΔ₁_bd ▸ subset_union_right) hA₁D
    have hbd_union : discBd (Δ₁ ∪ D) = L ∪ A₂ := by
      rw [hu.2, hΔ₁_bd, ← hA_union]
      ext x
      constructor
      · rintro ⟨(hxL | hxA₁) | hxA₁ | hxA₂, hxn⟩
        · exact Or.inl hxL
        · by_cases hx_st : x ∈ ({s, t} : Set EuclideanPlane)
          · rcases hx_st with rfl | rfl
            · exact Or.inl hs_L
            · exact Or.inl ht_L
          · exact (hxn ⟨hxA₁, hx_st⟩).elim
        · by_cases hx_st : x ∈ ({s, t} : Set EuclideanPlane)
          · rcases hx_st with rfl | rfl
            · exact Or.inl hs_L
            · exact Or.inl ht_L
          · exact (hxn ⟨hxA₁, hx_st⟩).elim
        · exact Or.inr hxA₂
      · rintro (hxL | hxA₂)
        · refine ⟨Or.inl (Or.inl hxL), fun ⟨hxA₁, hx_nst⟩ => ?_⟩
          exact hx_nst (hLA₁_inter ⟨hxL, hxA₁⟩)
        · refine ⟨Or.inr (Or.inr hxA₂), fun ⟨hxA₁, hx_nst⟩ => ?_⟩
          have : x ∈ A₁ ∩ A₂ := ⟨hxA₁, hxA₂⟩
          rw [hA_inter] at this
          exact hx_nst this
    have heq : Δ₁ ∪ D = Δ₂ := hΔ₂_uniq (Δ₁ ∪ D) (union_subset hΔ₁Y hDY) hu.1 hbd_union
    exact ⟨Δ₂, hΔ₂Y, hΔ₂, hΔ₂_bd, heq ▸ subset_union_right⟩

/-- If `L ⊆ D` is an inner chord of a closed disc `D` (`L ∩ discBd D = {s, t}`) and `Δ₀ ⊆ D` is a
closed disc whose interior `discInt Δ₀` is disjoint from `L`, then for one of the two arcs `A₁, A₂`
of `discBd D` between `s` and `t`, every preconnected set `R ⊆ D \ L` meeting `A_k` is disjoint
from `Δ₀`. -/
theorem inner_chord_separates_from_core {D Δ₀ A₁ A₂ L : Set EuclideanPlane}
    {s t : EuclideanPlane}
    (hD : IsClosedDisc D) (hΔ₀ : IsClosedDisc Δ₀) (hΔ₀D : Δ₀ ⊆ D)
    (hA₁ : IsLineWithEnds A₁ s t) (hA₂ : IsLineWithEnds A₂ s t) (hL : IsLineWithEnds L s t)
    (hst : s ≠ t)
    (hA_inter : A₁ ∩ A₂ = {s, t}) (hA_union : A₁ ∪ A₂ = discBd D)
    (hLD : L ⊆ D) (hL_bd : L ∩ discBd D = {s, t})
    (hΔ₀_disj_L : Disjoint (discInt Δ₀) L) :
    (∀ R : Set EuclideanPlane, IsPreconnected R → R ⊆ D \ L →
      (R ∩ A₁).Nonempty → Disjoint R Δ₀) ∨
    (∀ R : Set EuclideanPlane, IsPreconnected R → R ⊆ D \ L →
      (R ∩ A₂).Nonempty → Disjoint R Δ₀) := by
  obtain ⟨B₁, B₂, Δ₁, Δ₂, _, hB_comp, hΔ₁, hΔ₂, hΔ_union, hΔ_inter, hΔ₁_bd, hΔ₂_bd, _⟩ :=
    disc_iArc D L s t hD hLD hst hL hL_bd
  have hsub_or_sub : ∀ {C : Set EuclideanPlane}, IsPreconnected C → C ⊆ D \ L →
      C ⊆ Δ₁ \ L ∨ C ⊆ Δ₂ \ L := by
    intro C hC hCDL
    by_contra hnot
    obtain ⟨hnot₁, hnot₂⟩ := not_or.mp hnot
    obtain ⟨x, hxC, hxn₁⟩ := not_subset.mp hnot₁
    obtain ⟨y, hyC, hyn₂⟩ := not_subset.mp hnot₂
    have hx₁_compl : x ∈ Δ₁ᶜ := fun hx₁ => hxn₁ ⟨hx₁, (hCDL hxC).2⟩
    have hy₂_compl : y ∈ Δ₂ᶜ := fun hy₂ => hyn₂ ⟨hy₂, (hCDL hyC).2⟩
    have hcov : C ⊆ Δ₂ᶜ ∪ Δ₁ᶜ := by
      intro z hz
      have hzDL := hCDL hz
      by_cases hz₂ : z ∈ Δ₂
      · refine Or.inr fun hz₁ => hzDL.2 ?_
        rw [← hΔ_inter]
        exact ⟨hz₁, hz₂⟩
      · exact Or.inl hz₂
    obtain ⟨z, hzC, hz₂, hz₁⟩ := hC Δ₂ᶜ Δ₁ᶜ hΔ₂.isClosed.isOpen_compl hΔ₁.isClosed.isOpen_compl
      hcov ⟨y, hyC, hy₂_compl⟩ ⟨x, hxC, hx₁_compl⟩
    have hzD : z ∈ Δ₁ ∪ Δ₂ := hΔ_union ▸ (hCDL hzC).1
    rcases hzD with h | h
    · exact hz₁ h
    · exact hz₂ h
  have hΔ₁₂_disj : Disjoint (Δ₁ \ L) (Δ₂ \ L) := by
    rw [disjoint_left]
    rintro x ⟨hx₁, hxn⟩ ⟨hx₂, _⟩
    exact hxn (hΔ_inter ▸ ⟨hx₁, hx₂⟩)
  have hsub_of_meet₁ : ∀ {C : Set EuclideanPlane}, IsPreconnected C → C ⊆ D \ L →
      (C ∩ (Δ₁ \ L)).Nonempty → C ⊆ Δ₁ \ L := by
    intro C hC hCDL ⟨x, hxC, hx₁⟩
    rcases hsub_or_sub hC hCDL with h | h
    · exact h
    · exact (disjoint_left.mp hΔ₁₂_disj hx₁ (h hxC)).elim
  have hsub_of_meet₂ : ∀ {C : Set EuclideanPlane}, IsPreconnected C → C ⊆ D \ L →
      (C ∩ (Δ₂ \ L)).Nonempty → C ⊆ Δ₂ \ L := by
    intro C hC hCDL ⟨x, hxC, hx₂⟩
    rcases hsub_or_sub hC hCDL with h | h
    · exact (disjoint_left.mp hΔ₁₂_disj (h hxC) hx₂).elim
    · exact h
  have hB₁_mem : B₁ ∈ componentsIn (discBd D \ {s, t}) := by
    rw [hB_comp]; exact mem_insert B₁ _
  have hB₂_mem : B₂ ∈ componentsIn (discBd D \ {s, t}) := by
    rw [hB_comp]; exact mem_insert_of_mem B₁ rfl
  obtain ⟨y₁, hy₁, hB₁_eq⟩ := hB₁_mem
  obtain ⟨y₂, hy₂, hB₂_eq⟩ := hB₂_mem
  have hB₁_ne : B₁.Nonempty := ⟨y₁, hB₁_eq ▸ mem_connectedComponentIn hy₁⟩
  have hB₂_ne : B₂.Nonempty := ⟨y₂, hB₂_eq ▸ mem_connectedComponentIn hy₂⟩
  have hB₁_sub : B₁ ⊆ discBd D \ {s, t} := hB₁_eq ▸ connectedComponentIn_subset _ _
  have hB₂_sub : B₂ ⊆ discBd D \ {s, t} := hB₂_eq ▸ connectedComponentIn_subset _ _
  have hB₁_in_Δ₁ : B₁ ⊆ Δ₁ \ L := by
    intro x hxB₁
    have hx_bd := hB₁_sub hxB₁
    refine ⟨(Surface.discBd_subset Δ₁) (hΔ₁_bd ▸ Or.inl hxB₁), fun hxL => hx_bd.2 ?_⟩
    rw [← hL_bd]
    exact ⟨hxL, hx_bd.1⟩
  have hB₂_in_Δ₂ : B₂ ⊆ Δ₂ \ L := by
    intro x hxB₂
    have hx_bd := hB₂_sub hxB₂
    refine ⟨(Surface.discBd_subset Δ₂) (hΔ₂_bd ▸ Or.inl hxB₂), fun hxL => hx_bd.2 ?_⟩
    rw [← hL_bd]
    exact ⟨hxL, hx_bd.1⟩
  have hC₁_sub : A₁ \ {s, t} ⊆ D \ L := by
    rintro x ⟨hxA₁, hx_nst⟩
    have hx_bd : x ∈ discBd D := hA_union ▸ Or.inl hxA₁
    refine ⟨(Surface.discBd_subset D) hx_bd, fun hxL => hx_nst ?_⟩
    rw [← hL_bd]
    exact ⟨hxL, hx_bd⟩
  have hC₂_sub : A₂ \ {s, t} ⊆ D \ L := by
    rintro x ⟨hxA₂, hx_nst⟩
    have hx_bd : x ∈ discBd D := hA_union ▸ Or.inr hxA₂
    refine ⟨(Surface.discBd_subset D) hx_bd, fun hxL => hx_nst ?_⟩
    rw [← hL_bd]
    exact ⟨hxL, hx_bd⟩
  have hbd_cov : discBd D \ {s, t} ⊆ (A₁ \ {s, t}) ∪ (A₂ \ {s, t}) := by
    rintro x ⟨hx_bd, hx_nst⟩
    rw [← hA_union] at hx_bd
    rcases hx_bd with h | h
    · exact Or.inl ⟨h, hx_nst⟩
    · exact Or.inr ⟨h, hx_nst⟩
  have hA₁_side := hsub_or_sub (PaperLib.GraphMinor.GM14.IsLineWithEnds.isPreconnected_sdiff_pair
      hA₁) hC₁_sub
  have hA₂_side := hsub_or_sub (PaperLib.GraphMinor.GM14.IsLineWithEnds.isPreconnected_sdiff_pair
      hA₂) hC₂_sub
  have hA_one_each :
      (A₁ \ {s, t} ⊆ Δ₁ \ L ∧ A₂ \ {s, t} ⊆ Δ₂ \ L) ∨
      (A₁ \ {s, t} ⊆ Δ₂ \ L ∧ A₂ \ {s, t} ⊆ Δ₁ \ L) := by
    rcases hA₁_side with h1 | h1 <;> rcases hA₂_side with h2 | h2
    · exfalso
      obtain ⟨b₂, hb₂⟩ := hB₂_ne
      have hb₂_cov := hbd_cov (hB₂_sub hb₂)
      have hb₂_in₁ : b₂ ∈ Δ₁ \ L := by
        rcases hb₂_cov with h | h
        · exact h1 h
        · exact h2 h
      exact disjoint_left.mp hΔ₁₂_disj hb₂_in₁ (hB₂_in_Δ₂ hb₂)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso
      obtain ⟨b₁, hb₁⟩ := hB₁_ne
      have hb₁_cov := hbd_cov (hB₁_sub hb₁)
      have hb₁_in₂ : b₁ ∈ Δ₂ \ L := by
        rcases hb₁_cov with h | h
        · exact h1 h
        · exact h2 h
      exact disjoint_left.mp hΔ₁₂_disj (hB₁_in_Δ₁ hb₁) hb₁_in₂
  have hΔ₀_int_sub : discInt Δ₀ ⊆ D \ L :=
    subset_sdiff.mpr ⟨(discInt_subset Δ₀).trans hΔ₀D, hΔ₀_disj_L⟩
  have hs_L : s ∈ L := by
    have : s ∈ L ∩ discBd D := by rw [hL_bd]; exact mem_insert s _
    exact this.1
  have ht_L : t ∈ L := by
    have : t ∈ L ∩ discBd D := by rw [hL_bd]; exact mem_insert_of_mem s rfl
    exact this.1
  rcases hsub_or_sub hΔ₀.isPreconnected_discInt hΔ₀_int_sub with hΔ₀_1 | hΔ₀_2
  · have hΔ₀_sub_Δ₁ : Δ₀ ⊆ Δ₁ :=
      hΔ₀.subset_closure_discInt.trans
        (closure_minimal (hΔ₀_1.trans sdiff_subset) hΔ₁.isClosed)
    have hdisj₂ : Disjoint (Δ₂ \ L) Δ₀ :=
      disjoint_of_subset_right hΔ₀_sub_Δ₁
        (disjoint_left.mpr fun x hx₂ hx₁ => hx₂.2 (hΔ_inter ▸ ⟨hx₁, hx₂.1⟩))
    rcases hA_one_each with ⟨_, hA₂_in₂⟩ | ⟨hA₁_in₂, _⟩
    · right
      intro R hR hRDL ⟨x, hxR, hxA₂⟩
      have hx_nst : x ∉ ({s, t} : Set EuclideanPlane) := by
        rintro (rfl | rfl)
        · exact (hRDL hxR).2 hs_L
        · exact (hRDL hxR).2 ht_L
      have hR_sub : R ⊆ Δ₂ \ L :=
        hsub_of_meet₂ hR hRDL ⟨x, hxR, hA₂_in₂ ⟨hxA₂, hx_nst⟩⟩
      exact disjoint_of_subset_left hR_sub hdisj₂
    · left
      intro R hR hRDL ⟨x, hxR, hxA₁⟩
      have hx_nst : x ∉ ({s, t} : Set EuclideanPlane) := by
        rintro (rfl | rfl)
        · exact (hRDL hxR).2 hs_L
        · exact (hRDL hxR).2 ht_L
      have hR_sub : R ⊆ Δ₂ \ L :=
        hsub_of_meet₂ hR hRDL ⟨x, hxR, hA₁_in₂ ⟨hxA₁, hx_nst⟩⟩
      exact disjoint_of_subset_left hR_sub hdisj₂
  · have hΔ₀_sub_Δ₂ : Δ₀ ⊆ Δ₂ :=
      hΔ₀.subset_closure_discInt.trans
        (closure_minimal (hΔ₀_2.trans sdiff_subset) hΔ₂.isClosed)
    have hdisj₁ : Disjoint (Δ₁ \ L) Δ₀ :=
      disjoint_of_subset_right hΔ₀_sub_Δ₂
        (disjoint_left.mpr fun x hx₁ hx₂ => hx₁.2 (hΔ_inter ▸ ⟨hx₁.1, hx₂⟩))
    rcases hA_one_each with ⟨hA₁_in₁, _⟩ | ⟨_, hA₂_in₁⟩
    · left
      intro R hR hRDL ⟨x, hxR, hxA₁⟩
      have hx_nst : x ∉ ({s, t} : Set EuclideanPlane) := by
        rintro (rfl | rfl)
        · exact (hRDL hxR).2 hs_L
        · exact (hRDL hxR).2 ht_L
      have hR_sub : R ⊆ Δ₁ \ L :=
        hsub_of_meet₁ hR hRDL ⟨x, hxR, hA₁_in₁ ⟨hxA₁, hx_nst⟩⟩
      exact disjoint_of_subset_left hR_sub hdisj₁
    · right
      intro R hR hRDL ⟨x, hxR, hxA₂⟩
      have hx_nst : x ∉ ({s, t} : Set EuclideanPlane) := by
        rintro (rfl | rfl)
        · exact (hRDL hxR).2 hs_L
        · exact (hRDL hxR).2 ht_L
      have hR_sub : R ⊆ Δ₁ \ L :=
        hsub_of_meet₁ hR hRDL ⟨x, hxR, hA₂_in₁ ⟨hxA₂, hx_nst⟩⟩
      exact disjoint_of_subset_left hR_sub hdisj₁

theorem graphDrawingSubgraphU_mono {G P₁ P₂ : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hle : P₁ ≤ P₂) :
    graphDrawingSubgraphU Γ P₁ ⊆ graphDrawingSubgraphU Γ P₂ :=
  union_subset_union (biUnion_mono hle.vertexSet_mono fun _ _ => Subset.rfl)
    (biUnion_mono hle.edgeSet_mono fun _ _ => Subset.rfl)

theorem graphDrawingSubgraphU_subset_U {G : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (P : Graph α β) :
    graphDrawingSubgraphU Γ P ⊆ Γ.drawing.U := by
  refine union_subset (iUnion₂_subset fun v _ x hx => ?_) (iUnion₂_subset fun e _ => ?_)
  · rcases hx with ⟨hvG, rfl⟩
    exact Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hvG⟩).property
  · by_cases heG : e ∈ E(G)
    · rw [graphDrawingEdgeSet_eq Γ heG]
      exact Γ.drawing.closure_subset_U (Γ.iso.edgeEquiv ⟨e, heG⟩).property
    · have hemp : graphDrawingEdgeSet Γ e = ∅ := by
        ext x; simp [graphDrawingEdgeSet, heG]
      rw [hemp, closure_empty]
      exact empty_subset _

theorem graphDrawingSubgraphU_subgraphUnion {G P₁ P₂ : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hP₁ : P₁ ≤ G) (hP₂ : P₂ ≤ G) :
    graphDrawingSubgraphU Γ (subgraphUnion G P₁ P₂) =
      graphDrawingSubgraphU Γ P₁ ∪ graphDrawingSubgraphU Γ P₂ := by
  simp only [graphDrawingSubgraphU, vertexSet_subgraphUnion, edgeSet_subgraphUnion hP₁ hP₂,
    biUnion_union]
  ext x
  simp only [mem_union]
  tauto

private theorem closure_inter_subset_V_drawing (Γ : Drawing EuclideanPlane)
    {e f : Set EuclideanPlane}
    (he : e ∈ Γ.E) (hf : f ∈ Γ.E) (hef : e ≠ f) : closure e ∩ closure f ⊆ Γ.V := by
  rintro y ⟨h₁, h₂⟩
  by_contra hy
  exact hef (Γ.edge_eq_of_mem he hf ((Γ.closure_diff_V he).subset ⟨h₁, hy⟩)
    ((Γ.closure_diff_V hf).subset ⟨h₂, hy⟩))

theorem graphDrawingSubgraphU_inter_V {G P : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hPG : P ≤ G) {x : EuclideanPlane}
    (hxP : x ∈ graphDrawingSubgraphU Γ P) (hxV : x ∈ Γ.drawing.V) :
    ∃ v ∈ V(P), x ∈ graphDrawingVertexSet Γ v := by
  let v₀ := Γ.iso.vertexEquiv.symm ⟨x, hxV⟩
  have hv₀_eq : (Γ.iso.vertexEquiv v₀).val = x :=
    congrArg Subtype.val (Γ.iso.vertexEquiv.apply_symm_apply ⟨x, hxV⟩)
  have hx_mem : x ∈ graphDrawingVertexSet Γ v₀.val := ⟨v₀.property, hv₀_eq⟩
  have hsub : graphDrawingVertexSet Γ v₀.val ⊆ graphDrawingSubgraphU Γ P := by
    rw [graphDrawingVertexSet_eq_singleton Γ v₀.property, hv₀_eq, singleton_subset_iff]
    exact hxP
  exact ⟨v₀.val, mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ hPG v₀.property hsub,
      hx_mem⟩

theorem graphDrawingSubgraphU_inter_of_disjoint_edgeSet {G P₁ P₂ : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hP₁ : P₁ ≤ G) (hP₂ : P₂ ≤ G)
    (hdisjE : Disjoint E(P₁) E(P₂)) :
    graphDrawingSubgraphU Γ P₁ ∩ graphDrawingSubgraphU Γ P₂ =
      ⋃ v ∈ V(P₁) ∩ V(P₂), graphDrawingVertexSet Γ v := by
  apply subset_antisymm
  · rintro x ⟨hx₁, hx₂⟩
    by_cases hxV : x ∈ Γ.drawing.V
    · obtain ⟨v₁, hv₁P₁, hxv₁⟩ := graphDrawingSubgraphU_inter_V Γ hP₁ hx₁ hxV
      obtain ⟨v₂, hv₂P₂, hxv₂⟩ := graphDrawingSubgraphU_inter_V Γ hP₂ hx₂ hxV
      obtain rfl : v₁ = v₂ := graphDrawingVertexSet_inj Γ hxv₁ hxv₂
      exact mem_iUnion₂.mpr ⟨v₁, ⟨hv₁P₁, hv₂P₂⟩, hxv₁⟩
    · exfalso
      have hnot_vert : ∀ {P : Graph α β}, x ∉ ⋃ v ∈ V(P), graphDrawingVertexSet Γ v := by
        rintro P hx
        obtain ⟨v, _, hvG, rfl⟩ := mem_iUnion₂.mp hx
        exact hxV (Γ.iso.vertexEquiv ⟨v, hvG⟩).property
      have hx₁E : x ∈ ⋃ e ∈ E(P₁), closure (graphDrawingEdgeSet Γ e) :=
        hx₁.resolve_left hnot_vert
      have hx₂E : x ∈ ⋃ e ∈ E(P₂), closure (graphDrawingEdgeSet Γ e) :=
        hx₂.resolve_left hnot_vert
      obtain ⟨e₁, he₁, hxe₁⟩ := mem_iUnion₂.mp hx₁E
      obtain ⟨e₂, he₂, hxe₂⟩ := mem_iUnion₂.mp hx₂E
      have he₁G : e₁ ∈ E(G) := hP₁.edgeSet_mono he₁
      have he₂G : e₂ ∈ E(G) := hP₂.edgeSet_mono he₂
      rw [graphDrawingEdgeSet_eq Γ he₁G] at hxe₁
      rw [graphDrawingEdgeSet_eq Γ he₂G] at hxe₂
      have hne : (Γ.iso.edgeEquiv ⟨e₁, he₁G⟩).val ≠ (Γ.iso.edgeEquiv ⟨e₂, he₂G⟩).val := by
        intro h
        have heq : e₁ = e₂ :=
          congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext h))
        exact disjoint_left.mp hdisjE he₁ (heq ▸ he₂)
      exact hxV (closure_inter_subset_V_drawing Γ.drawing
        (Γ.iso.edgeEquiv ⟨e₁, he₁G⟩).property
            (Γ.iso.edgeEquiv ⟨e₂, he₂G⟩).property hne ⟨hxe₁, hxe₂⟩)
  · refine iUnion₂_subset fun v ⟨hv₁, hv₂⟩ x hx =>
      ⟨graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv₁ hx,
       graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv₂ hx⟩

theorem nonempty_inter_vertexSet_of_nonempty_inter_subgraphU {G P₁ P₂ : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hP₁ : P₁ ≤ G) (hP₂ : P₂ ≤ G)
    (hne : (graphDrawingSubgraphU Γ P₁ ∩ graphDrawingSubgraphU Γ P₂).Nonempty) :
    (V(P₁) ∩ V(P₂)).Nonempty := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  by_cases hxV : x ∈ Γ.drawing.V
  · obtain ⟨v₁, hv₁P₁, hxv₁⟩ := graphDrawingSubgraphU_inter_V Γ hP₁ hx₁ hxV
    obtain ⟨v₂, hv₂P₂, hxv₂⟩ := graphDrawingSubgraphU_inter_V Γ hP₂ hx₂ hxV
    obtain rfl : v₁ = v₂ := graphDrawingVertexSet_inj Γ hxv₁ hxv₂
    exact ⟨v₁, hv₁P₁, hv₂P₂⟩
  · have hnot_vert : ∀ {P : Graph α β}, x ∉ ⋃ v ∈ V(P), graphDrawingVertexSet Γ v := by
      rintro P hx
      obtain ⟨v, _, hvG, rfl⟩ := mem_iUnion₂.mp hx
      exact hxV (Γ.iso.vertexEquiv ⟨v, hvG⟩).property
    obtain ⟨e₁, he₁, hxe₁⟩ := mem_iUnion₂.mp (hx₁.resolve_left hnot_vert)
    obtain ⟨e₂, he₂, hxe₂⟩ := mem_iUnion₂.mp (hx₂.resolve_left hnot_vert)
    have he₁G : e₁ ∈ E(G) := hP₁.edgeSet_mono he₁
    have he₂G : e₂ ∈ E(G) := hP₂.edgeSet_mono he₂
    rw [graphDrawingEdgeSet_eq Γ he₁G] at hxe₁
    rw [graphDrawingEdgeSet_eq Γ he₂G] at hxe₂
    by_cases heq : e₁ = e₂
    · subst heq
      obtain ⟨u₁, v₁, hl₁⟩ := P₁.exists_isLink_of_mem_edgeSet he₁
      obtain ⟨u₂, v₂, hl₂⟩ := P₂.exists_isLink_of_mem_edgeSet he₂
      rcases G.eq_or_eq_of_isLink_of_isLink (hl₂.mono hP₂) (hl₁.mono hP₁) with rfl | rfl
      · exact ⟨u₂, hl₁.left_mem, hl₂.left_mem⟩
      · exact ⟨u₂, hl₁.right_mem, hl₂.left_mem⟩
    · have hne_e : (Γ.iso.edgeEquiv ⟨e₁, he₁G⟩).val ≠ (Γ.iso.edgeEquiv ⟨e₂, he₂G⟩).val := fun h =>
        heq (congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext h)))
      exact (hxV (closure_inter_subset_V_drawing Γ.drawing
        (Γ.iso.edgeEquiv ⟨e₁, he₁G⟩).property
            (Γ.iso.edgeEquiv ⟨e₂, he₂G⟩).property hne_e ⟨hxe₁, hxe₂⟩)).elim

theorem disjoint_subgraphU_of_disjoint_vertexSet {G P₁ P₂ : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hP₁ : P₁ ≤ G) (hP₂ : P₂ ≤ G)
    (hdisj : Disjoint V(P₁) V(P₂)) :
    Disjoint (graphDrawingSubgraphU Γ P₁) (graphDrawingSubgraphU Γ P₂) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨v, hv₁, hv₂⟩ := nonempty_inter_vertexSet_of_nonempty_inter_subgraphU Γ hP₁ hP₂
    (ne_empty_iff_nonempty.mp hne)
  exact disjoint_left.mp hdisj hv₁ hv₂

private def mapWalkGraphDrawing {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane) :
    ∀ {u v : α} (W : GraphWalk G u v),
      GraphWalk Γ.drawing.toGraph
        (Γ.iso.vertexEquiv ⟨u, W.mem_vertexSet_of_mem_support W.start_mem_support⟩).val
        (Γ.iso.vertexEquiv ⟨v, W.mem_vertexSet_of_mem_support W.end_mem_support⟩).val
  | _, _, .nil hv => .nil (Γ.iso.vertexEquiv ⟨_, hv⟩).property
  | _, _, .cons hlink r =>
    .cons ((Γ.iso.isLink_iff ⟨_, hlink.edge_mem⟩ ⟨_, hlink.left_mem⟩ ⟨_, hlink.right_mem⟩).mp hlink)
      (mapWalkGraphDrawing Γ r)

private theorem mem_support_mapWalkGraphDrawing {G : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) {u v : α} (W : GraphWalk G u v) (x : EuclideanPlane) :
    x ∈ (mapWalkGraphDrawing Γ W).support ↔
      ∃ w ∈ W.support, x ∈ graphDrawingVertexSet Γ w := by
  induction W with
  | @nil u hv =>
    simp only [mapWalkGraphDrawing, GraphWalk.support, List.mem_singleton,
      graphDrawingVertexSet_eq_singleton Γ hv, mem_singleton_iff, exists_eq_left]
  | @cons u y v e hlink r ih =>
    simp only [mapWalkGraphDrawing, GraphWalk.support, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨w, hw, hxw⟩)
      · exact ⟨u, Or.inl rfl, ⟨hlink.left_mem, rfl⟩⟩
      · exact ⟨w, Or.inr hw, hxw⟩
    · rintro ⟨w, rfl | hw, hxw⟩
      · rw [graphDrawingVertexSet_eq_singleton Γ hlink.left_mem, mem_singleton_iff] at hxw
        exact Or.inl hxw
      · exact Or.inr ⟨w, hw, hxw⟩

private theorem mem_edges_mapWalkGraphDrawing {G : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) {u v : α} (W : GraphWalk G u v)
    (f : Set EuclideanPlane) :
    f ∈ (mapWalkGraphDrawing Γ W).edges ↔
      ∃ e ∈ W.edges, f = graphDrawingEdgeSet Γ e := by
  induction W with
  | nil _ =>
    simp [mapWalkGraphDrawing, GraphWalk.edges]
  | @cons u y v e hlink r ih =>
    simp only [mapWalkGraphDrawing, GraphWalk.edges, List.mem_cons, ih,
      ← graphDrawingEdgeSet_eq Γ hlink.edge_mem]
    constructor
    · rintro (rfl | ⟨e', he', rfl⟩)
      · exact ⟨e, Or.inl rfl, rfl⟩
      · exact ⟨e', Or.inr he', rfl⟩
    · rintro ⟨e', rfl | he', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e', he', rfl⟩

private theorem isSimple_mapWalkGraphDrawing {G : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) {u v : α} {W : GraphWalk G u v}
    (hW : W.IsSimple) : (mapWalkGraphDrawing Γ W).IsSimple := by
  induction W with
  | nil _ =>
    exact List.nodup_singleton _
  | @cons u y v e hlink r ih =>
    obtain ⟨hu_not, hr⟩ := List.nodup_cons.mp hW
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hr⟩
    obtain ⟨w, hw, hxw⟩ := (mem_support_mapWalkGraphDrawing Γ r _).mp hmem
    have huw : u = w := graphDrawingVertexSet_inj Γ ⟨hlink.left_mem, rfl⟩ hxw
    exact hu_not (huw ▸ hw)

theorem isLineWithEnds_graphDrawingSubgraphU {G P : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) {u v : α}
    (hP : IsGraphPathWithEnds G P u v) (huv : u ≠ v) :
    have huG : u ∈ V(G) := hP.le.vertexSet_mono hP.left_mem
    have hvG : v ∈ V(G) := hP.le.vertexSet_mono hP.right_mem
    IsLineWithEnds (graphDrawingSubgraphU Γ P)
      (Γ.iso.vertexEquiv ⟨u, huG⟩).val (Γ.iso.vertexEquiv ⟨v, hvG⟩).val ∧
    (Γ.iso.vertexEquiv ⟨u, huG⟩).val ≠ (Γ.iso.vertexEquiv ⟨v, hvG⟩).val := by
  have huG : u ∈ V(G) := hP.le.vertexSet_mono hP.left_mem
  have hvG : v ∈ V(G) := hP.le.vertexSet_mono hP.right_mem
  have hne : (Γ.iso.vertexEquiv ⟨u, huG⟩).val ≠ (Γ.iso.vertexEquiv ⟨v, hvG⟩).val := fun h =>
    huv (congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext h)))
  rcases hP with ⟨hPG, W, hW, hVP, hEP⟩
  obtain ⟨W_G, hs_G, he_G⟩ := exists_walk_up_of_le hPG W
  have hW_G_simple : W_G.IsSimple := by
    change W_G.support.Nodup
    rw [hs_G]
    exact hW
  have hline := PaperLib.GraphMinor.GM14.walk_isLine Γ.drawing (mapWalkGraphDrawing Γ W_G)
    (isSimple_mapWalkGraphDrawing Γ hW_G_simple) hne
  have hset_eq : ({x | x ∈ (mapWalkGraphDrawing Γ W_G).support} ∪
      ⋃ f ∈ {f | f ∈ (mapWalkGraphDrawing Γ W_G).edges}, closure f) =
      graphDrawingSubgraphU Γ P := by
    ext x
    simp only [graphDrawingSubgraphU, mem_union, mem_ofPred_eq, mem_support_mapWalkGraphDrawing,
      mem_iUnion, mem_edges_mapWalkGraphDrawing, hs_G, he_G, hVP, hEP]
    constructor
    · rintro (⟨w, hw, hxw⟩ | ⟨f, ⟨e, he, rfl⟩, hxf⟩)
      · exact Or.inl ⟨w, hw, hxw⟩
      · exact Or.inr ⟨e, he, hxf⟩
    · rintro (⟨w, hw, hxw⟩ | ⟨e, he, hxe⟩)
      · exact Or.inl ⟨w, hw, hxw⟩
      · exact Or.inr ⟨_, ⟨e, he, rfl⟩, hxe⟩
  rw [hset_eq] at hline
  exact ⟨hline, hne⟩

theorem isPreconnected_graphDrawingSubgraphU {G P : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) {u v : α}
    (hP : IsGraphPathWithEnds G P u v) :
    IsPreconnected (graphDrawingSubgraphU Γ P) := by
  by_cases huv : u = v
  · subst huv
    have huG : u ∈ V(G) := hP.le.vertexSet_mono hP.left_mem
    rcases hP with ⟨_, W, hW, hVP, hEP⟩
    cases W with
    | nil _ =>
      have hVP' : V(P) = {u} := by
        rw [hVP]; ext x; simp [GraphWalk.support]
      have hEP' : E(P) = ∅ := by
        rw [hEP]; ext e; simp [GraphWalk.edges]
      have heq : graphDrawingSubgraphU Γ P = {(Γ.iso.vertexEquiv ⟨u, huG⟩).val} := by
        simp [graphDrawingSubgraphU, hVP', hEP', graphDrawingVertexSet_eq_singleton Γ huG]
      rw [heq]
      exact isPreconnected_singleton
    | cons _ r =>
      exact ((List.nodup_cons.mp hW).1 r.end_mem_support).elim
  · exact IsLineWithEnds.isPreconnected (isLineWithEnds_graphDrawingSubgraphU Γ hP huv).1

theorem nonempty_inter_of_path_from_bar_to_disc {N : Neighborhood α β}
    (P_pres : Presentation N) {C R : Graph α β} {D : Set EuclideanPlane} {x z : α}
    (hCG : C ≤ N.G) (hD : IsClosedDisc D) (hD_sub : D ⊆ P_pres.Δ)
    (hD_bd : subBd D = graphDrawingSubgraphU P_pres.Γ C)
    (hR : IsGraphPathWithEnds N.G R x z) (hx : x ∈ N.Ω.bar)
    (hz : (P_pres.Γ.iso.vertexEquiv ⟨z, hR.le.vertexSet_mono hR.right_mem⟩).val ∈ D) :
    (V(R) ∩ V(C)).Nonempty := by
  have hxG : x ∈ V(N.G) := hR.le.vertexSet_mono hR.left_mem
  have hzG : z ∈ V(N.G) := hR.le.vertexSet_mono hR.right_mem
  set px := (P_pres.Γ.iso.vertexEquiv ⟨x, hxG⟩).val
  set pz := (P_pres.Γ.iso.vertexEquiv ⟨z, hzG⟩).val
  have hpx_bd : px ∈ subBd P_pres.Δ :=
    (P_pres.mem_bd_Δ_iff x hxG).mpr hx ⟨hxG, rfl⟩
  rw [PaperLib.GraphMinor.GM11.subBd_eq_frontier] at hpx_bd
  have hpx_not_int : px ∉ interior P_pres.Δ := hpx_bd.2
  have hpx_R : px ∈ graphDrawingSubgraphU P_pres.Γ R :=
    graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hR.left_mem ⟨hxG, rfl⟩
  have hpz_R : pz ∈ graphDrawingSubgraphU P_pres.Γ R :=
    graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hR.right_mem ⟨hzG, rfl⟩
  have hnot_disj : ¬ Disjoint (graphDrawingSubgraphU P_pres.Γ R) (frontier D) := by
    intro hdisj
    rcases PaperLib.GraphMinor.GM14.subset_or_disjoint_of_frontier hD.isClosed
        (isPreconnected_graphDrawingSubgraphU P_pres.Γ hR) hdisj with hin | hout
    · have hpx_fr : px ∈ frontier D :=
        ⟨subset_closure (hin hpx_R), fun hi => hpx_not_int (interior_mono hD_sub hi)⟩
      exact disjoint_left.mp hdisj hpx_R hpx_fr
    · exact disjoint_left.mp hout hpz_R hz
  rw [← PaperLib.GraphMinor.GM11.subBd_eq_frontier, hD_bd] at hnot_disj
  exact nonempty_inter_vertexSet_of_nonempty_inter_subgraphU P_pres.Γ hR.le hCG
    (not_disjoint_iff_nonempty_inter.mp hnot_disj)

theorem detour_dichotomy {G C P_sub : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) {D : Set EuclideanPlane} {v v' : α}
    (hCG : C ≤ G) (hD : IsClosedDisc D)
    (hD_bd : subBd D = graphDrawingSubgraphU Γ C)
    (hP_sub : IsGraphPathWithEnds G P_sub v v') (hvv' : v ≠ v')
    (hVC : V(P_sub) ∩ V(C) = {v, v'}) (hEC : Disjoint E(P_sub) E(C)) :
    have hvG : v ∈ V(G) := hP_sub.le.vertexSet_mono hP_sub.left_mem
    have hv'G : v' ∈ V(G) := hP_sub.le.vertexSet_mono hP_sub.right_mem
    let s_pt := (Γ.iso.vertexEquiv ⟨v, hvG⟩).val
    let t_pt := (Γ.iso.vertexEquiv ⟨v', hv'G⟩).val
    IsLineWithEnds (graphDrawingSubgraphU Γ P_sub) s_pt t_pt ∧
    s_pt ≠ t_pt ∧
    graphDrawingSubgraphU Γ P_sub ∩ discBd D = {s_pt, t_pt} ∧
    (graphDrawingSubgraphU Γ P_sub ∩ D = {s_pt, t_pt} ∨
      graphDrawingSubgraphU Γ P_sub ⊆ D) := by
  have hvG : v ∈ V(G) := hP_sub.le.vertexSet_mono hP_sub.left_mem
  have hv'G : v' ∈ V(G) := hP_sub.le.vertexSet_mono hP_sub.right_mem
  set s_pt := (Γ.iso.vertexEquiv ⟨v, hvG⟩).val
  set t_pt := (Γ.iso.vertexEquiv ⟨v', hv'G⟩).val
  obtain ⟨hline, hne⟩ := isLineWithEnds_graphDrawingSubgraphU Γ hP_sub hvv'
  have hbd_inter : graphDrawingSubgraphU Γ P_sub ∩ discBd D = {s_pt, t_pt} := by
    rw [← subBd_eq_discBd_plane hD, hD_bd,
      graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hP_sub.le hCG hEC, hVC,
      biUnion_insert, biUnion_singleton,
      graphDrawingVertexSet_eq_singleton Γ hvG, graphDrawingVertexSet_eq_singleton Γ hv'G,
      singleton_union]
  refine ⟨hline, hne, hbd_inter, ?_⟩
  have hpre : IsPreconnected (graphDrawingSubgraphU Γ P_sub \ {s_pt, t_pt}) :=
    PaperLib.GraphMinor.GM14.IsLineWithEnds.isPreconnected_sdiff_pair hline
  have hdisj_fr : Disjoint (graphDrawingSubgraphU Γ P_sub \ {s_pt, t_pt}) (frontier D) := by
    rw [frontier_eq_discBd_plane hD, disjoint_left]
    rintro x ⟨hxP, hx_nst⟩ hx_bd
    exact hx_nst (hbd_inter ▸ ⟨hxP, hx_bd⟩)
  have hs_in : s_pt ∈ graphDrawingSubgraphU Γ P_sub ∩ discBd D := by
    rw [hbd_inter]; exact mem_insert s_pt _
  have ht_in : t_pt ∈ graphDrawingSubgraphU Γ P_sub ∩ discBd D := by
    rw [hbd_inter]; exact mem_insert_of_mem s_pt rfl
  rcases PaperLib.GraphMinor.GM14.subset_or_disjoint_of_frontier hD.isClosed hpre hdisj_fr
      with hin | hout
  · right
    intro x hx
    by_cases hx_st : x ∈ ({s_pt, t_pt} : Set EuclideanPlane)
    · rcases hx_st with rfl | rfl
      · exact Surface.discBd_subset D hs_in.2
      · exact Surface.discBd_subset D ht_in.2
    · exact hin ⟨hx, hx_st⟩
  · left
    apply subset_antisymm
    · rintro x ⟨hxP, hxD⟩
      by_contra hx_nst
      exact disjoint_left.mp hout ⟨hxP, hx_nst⟩ hxD
    · rintro x (rfl | rfl)
      · exact ⟨hs_in.1, Surface.discBd_subset D hs_in.2⟩
      · exact ⟨ht_in.1, Surface.discBd_subset D ht_in.2⟩

theorem circuit_two_arcs_drawing {G C : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) {D : Set EuclideanPlane} {v v' : α}
    (hC : IsGraphCircuit G C) (hD : IsClosedDisc D)
    (hD_bd : subBd D = graphDrawingSubgraphU Γ C)
    (hvC : v ∈ V(C)) (hv'C : v' ∈ V(C)) (hvv' : v ≠ v') :
    have hvG : v ∈ V(G) := hC.1.vertexSet_mono hvC
    have hv'G : v' ∈ V(G) := hC.1.vertexSet_mono hv'C
    let s_pt := (Γ.iso.vertexEquiv ⟨v, hvG⟩).val
    let t_pt := (Γ.iso.vertexEquiv ⟨v', hv'G⟩).val
    ∃ Q₁ Q₂ : Graph α β,
      Q₁ ≤ C ∧ Q₂ ≤ C ∧
      IsGraphPathWithEnds G Q₁ v v' ∧ IsGraphPathWithEnds G Q₂ v v' ∧
      V(Q₁) ∩ V(Q₂) = {v, v'} ∧ Disjoint E(Q₁) E(Q₂) ∧
      subgraphUnion G Q₁ Q₂ = C ∧
      IsLineWithEnds (graphDrawingSubgraphU Γ Q₁) s_pt t_pt ∧
      IsLineWithEnds (graphDrawingSubgraphU Γ Q₂) s_pt t_pt ∧
      graphDrawingSubgraphU Γ Q₁ ∩ graphDrawingSubgraphU Γ Q₂ = {s_pt, t_pt} ∧
      graphDrawingSubgraphU Γ Q₁ ∪ graphDrawingSubgraphU Γ Q₂ = discBd D := by
  have hvG : v ∈ V(G) := hC.1.vertexSet_mono hvC
  have hv'G : v' ∈ V(G) := hC.1.vertexSet_mono hv'C
  set s_pt := (Γ.iso.vertexEquiv ⟨v, hvG⟩).val
  set t_pt := (Γ.iso.vertexEquiv ⟨v', hv'G⟩).val
  obtain ⟨Q₁, Q₂, hQ₁C, hQ₂C, hQ₁, hQ₂, _, _, hV, hE, hunion⟩ :=
    hC.exists_two_paths hvC hv'C hvv'
  obtain ⟨hline₁, _⟩ := isLineWithEnds_graphDrawingSubgraphU Γ hQ₁ hvv'
  obtain ⟨hline₂, _⟩ := isLineWithEnds_graphDrawingSubgraphU Γ hQ₂ hvv'
  have hinter : graphDrawingSubgraphU Γ Q₁ ∩ graphDrawingSubgraphU Γ Q₂ = {s_pt, t_pt} := by
    rw [graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hQ₁.le hQ₂.le hE, hV,
      biUnion_insert, biUnion_singleton,
      graphDrawingVertexSet_eq_singleton Γ hvG, graphDrawingVertexSet_eq_singleton Γ hv'G,
      singleton_union]
  have hunion_U : graphDrawingSubgraphU Γ Q₁ ∪ graphDrawingSubgraphU Γ Q₂ = discBd D := by
    rw [← graphDrawingSubgraphU_subgraphUnion Γ hQ₁.le hQ₂.le, hunion, ← hD_bd,
      subBd_eq_discBd_plane hD]
  exact ⟨Q₁, Q₂, hQ₁C, hQ₂C, hQ₁, hQ₂, hV, hE, hunion, hline₁, hline₂, hinter, hunion_U⟩

private theorem move2_replace_with_arc {N : Neighborhood α β} (P_pres : Presentation N)
    {s : ℕ} {X : Set α}
    {C : Fin s → Graph α β} {P : Fin X.ncard → Graph α β}
    {D : Fin s → Set EuclideanPlane}
    (hC_circ : ∀ m, IsGraphCircuit N.G (C m))
    (hC_disj : Pairwise (fun m₁ m₂ => Disjoint V(C m₁) V(C m₂)))
    (hD_disc : ∀ m, IsClosedDisc (D m) ∧ subBd (D m) = graphDrawingSubgraphU P_pres.Γ (C m))
    (hD_bounds : ∀ m, P_pres.Δ₀ ⊆ D m ∧ D m ⊆ P_pres.Δ)
    (hD_mono : ∀ m₁ m₂, m₁ ≤ m₂ → D m₁ ⊆ D m₂)
    (hP_path : ∀ k, IsFromToPath N.G (P k) X N.Ω₀.bar)
    (hP_disj : Pairwise (fun k₁ k₂ => Disjoint V(P k₁) V(P k₂)))
    {j : Fin s} {i' : Fin X.ncard} {P_sub Q_keep Q_drop : Graph α β} {v v' : α}
    {Δ_keep : Set EuclideanPlane}
    (hP_sub_le : P_sub ≤ P i')
    (hP_sub : IsGraphPathWithEnds N.G P_sub v v') (hvv' : v ≠ v')
    (hVC : V(P_sub) ∩ V(C j) = {v, v'}) (hEC : Disjoint E(P_sub) E(C j))
    (hQ_keepC : Q_keep ≤ C j) (hQ_dropC : Q_drop ≤ C j)
    (hQ_keep : IsGraphPathWithEnds N.G Q_keep v v')
    (hQ_drop : IsGraphPathWithEnds N.G Q_drop v v')
    (hQ_disjE : Disjoint E(Q_keep) E(Q_drop))
    (hΔ_keep_Y : Δ_keep ⊆ P_pres.Δ) (hΔ_keep : IsClosedDisc Δ_keep)
    (hΔ_keep_bd : discBd Δ_keep =
      graphDrawingSubgraphU P_pres.Γ P_sub ∪ graphDrawingSubgraphU P_pres.Γ Q_keep)
    (hDj_sub : D j ⊆ Δ_keep)
    (hP_sub_disj_C : ∀ m : Fin s, m ≠ j → Disjoint V(P_sub) V(C m))
    (hP_sub_in_D : ∀ m : Fin s, j < m → graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D m) :
    ∃ C' : Fin s → Graph α β,
      N.IsNest P_pres C' ∧
      totalUnionEdges C' P < totalUnionEdges C P := by
  classical
  let C_new := subgraphUnion N.G P_sub Q_keep
  let C' := Function.update C j C_new
  let D' := Function.update D j Δ_keep
  have hVP_Q : V(P_sub) ∩ V(Q_keep) = {v, v'} := by
    apply subset_antisymm
    · intro u ⟨huP, huQ⟩
      have : u ∈ V(P_sub) ∩ V(C j) := ⟨huP, hQ_keepC.vertexSet_mono huQ⟩
      rwa [hVC] at this
    · rintro u (rfl | rfl)
      · exact ⟨hP_sub.left_mem, hQ_keep.left_mem⟩
      · exact ⟨hP_sub.right_mem, hQ_keep.right_mem⟩
  have hEP_Q : Disjoint E(P_sub) E(Q_keep) :=
    disjoint_of_subset_right hQ_keepC.edgeSet_mono hEC
  have hC_new_circ : IsGraphCircuit N.G C_new :=
    isGraphCircuit_subgraphUnion hP_sub hQ_keep hvv' hVP_Q hEP_Q
  have hC'_nest : N.IsNest P_pres C' := by
    refine ⟨?_, ?_, D', ?_, ?_, ?_⟩
    · intro m
      by_cases hmj : m = j
      · subst hmj; simp only [C', Function.update_self]; exact hC_new_circ
      · simp only [C', Function.update_of_ne hmj]; exact hC_circ m
    · intro m₁ m₂ hm₁₂
      by_cases hm₁ : m₁ = j
      · subst hm₁
        have hm₂ : m₂ ≠ m₁ := hm₁₂.symm
        simp only [C', Function.update_self, Function.update_of_ne hm₂]
        have hsub : V(C_new) ⊆ V(P_sub) ∪ V(C m₁) :=
          union_subset_union Subset.rfl hQ_keepC.vertexSet_mono
        exact disjoint_of_subset_left hsub
          (disjoint_union_left.mpr ⟨hP_sub_disj_C m₂ hm₂, hC_disj hm₁₂⟩)
      · by_cases hm₂ : m₂ = j
        · subst hm₂
          simp only [C', Function.update_of_ne hm₁, Function.update_self]
          have hsub : V(C_new) ⊆ V(P_sub) ∪ V(C m₂) :=
            union_subset_union Subset.rfl hQ_keepC.vertexSet_mono
          exact disjoint_of_subset_right hsub
            (disjoint_union_right.mpr ⟨(hP_sub_disj_C m₁ hm₁).symm, hC_disj hm₁₂⟩)
        · simp only [C', Function.update_of_ne hm₁, Function.update_of_ne hm₂]
          exact hC_disj hm₁₂
    · intro m
      by_cases hmj : m = j
      · subst hmj
        simp only [D', C', C_new, Function.update_self]
        refine ⟨hΔ_keep, ?_⟩
        rw [subBd_eq_discBd_plane hΔ_keep, hΔ_keep_bd,
          graphDrawingSubgraphU_subgraphUnion P_pres.Γ hP_sub.le hQ_keep.le]
      · simp only [D', C', Function.update_of_ne hmj]
        exact hD_disc m
    · intro m
      by_cases hmj : m = j
      · subst hmj
        simp only [D', Function.update_self]
        exact ⟨(hD_bounds m).1.trans hDj_sub, hΔ_keep_Y⟩
      · simp only [D', Function.update_of_ne hmj]
        exact hD_bounds m
    · intro m₁ m₂ hm₁₂
      by_cases hm₁ : m₁ = j
      · subst hm₁
        by_cases hm₂ : m₂ = m₁
        · subst hm₂; exact Subset.rfl
        · simp only [D', Function.update_self, Function.update_of_ne hm₂]
          have hlt : m₁ < m₂ := lt_of_le_of_ne hm₁₂ (Ne.symm hm₂)
          refine disc_mono_of_subset P_pres.isClosedDisc_Δ hΔ_keep_Y (hD_bounds m₂).2
            hΔ_keep (hD_disc m₂).1 ?_
          rw [hΔ_keep_bd]
          refine union_subset (hP_sub_in_D m₂ hlt) ?_
          have hQ_sub : graphDrawingSubgraphU P_pres.Γ Q_keep ⊆ D m₁ := by
            refine (graphDrawingSubgraphU_mono P_pres.Γ hQ_keepC).trans ?_
            rw [← (hD_disc m₁).2, subBd_eq_discBd_plane (hD_disc m₁).1]
            exact Surface.discBd_subset (D m₁)
          exact hQ_sub.trans (hD_mono m₁ m₂ hm₁₂)
      · by_cases hm₂ : m₂ = j
        · subst hm₂
          simp only [D', Function.update_of_ne hm₁, Function.update_self]
          exact (hD_mono m₁ m₂ hm₁₂).trans hDj_sub
        · simp only [D', Function.update_of_ne hm₁, Function.update_of_ne hm₂]
          exact hD_mono m₁ m₂ hm₁₂
  have hPG : ∀ k, P k ≤ N.G := fun k => by
    obtain ⟨_, _, hft⟩ := hP_path k
    exact hft.1.le
  have hCG : ∀ m, C m ≤ N.G := fun m => (hC_circ m).1
  obtain ⟨x, y, hPi'_ft⟩ := hP_path i'
  obtain ⟨e₀, he₀_drop, he₀_not_P⟩ :=
    exists_edge_not_mem_iUnion_of_path hPG hP_disj hPi'_ft.1 hP_sub hP_sub_le hQ_drop hvv'
      (disjoint_of_subset_right hQ_dropC.edgeSet_mono hEC)
  have hlt := totalUnionEdges_lt_of_replace_circuit N.finite_E hCG hPG hC_disj
    hP_sub_le hQ_keepC hQ_dropC hQ_disjE he₀_drop
    (fun k hek => he₀_not_P (mem_iUnion.mpr ⟨k, hek⟩))
  exact ⟨C', hC'_nest, hlt⟩

theorem move2_outer_detour {N : Neighborhood α β} (P_pres : Presentation N)
    {s : ℕ} {X : Set α} (hX_sub : X ⊆ N.Ω.bar)
    {C : Fin s → Graph α β} {P : Fin X.ncard → Graph α β}
    {D : Fin s → Set EuclideanPlane}
    (hC_circ : ∀ m, IsGraphCircuit N.G (C m))
    (hC_disj : Pairwise (fun m₁ m₂ => Disjoint V(C m₁) V(C m₂)))
    (hD_disc : ∀ m, IsClosedDisc (D m) ∧ subBd (D m) = graphDrawingSubgraphU P_pres.Γ (C m))
    (hD_bounds : ∀ m, P_pres.Δ₀ ⊆ D m ∧ D m ⊆ P_pres.Δ)
    (hD_mono : ∀ m₁ m₂, m₁ ≤ m₂ → D m₁ ⊆ D m₂)
    (hP_path : ∀ k, IsFromToPath N.G (P k) X N.Ω₀.bar)
    (hP_disj : Pairwise (fun k₁ k₂ => Disjoint V(P k₁) V(P k₂)))
    {j : Fin s}
    (hafter : ∀ j' : Fin s, j < j' → ∀ k : Fin X.ncard,
      IsGraphPath N.G (subgraphInter N.G (P k) (C j')))
    {i' : Fin X.ncard} {P_sub : Graph α β} {v v' : α}
    (hP_sub_le : P_sub ≤ P i')
    (hP_sub : IsGraphPathWithEnds N.G P_sub v v') (hvv' : v ≠ v')
    (hVC : V(P_sub) ∩ V(C j) = {v, v'}) (hEC : Disjoint E(P_sub) E(C j))
    (houter : graphDrawingSubgraphU P_pres.Γ P_sub ∩ D j =
      {(P_pres.Γ.iso.vertexEquiv ⟨v, hP_sub.le.vertexSet_mono hP_sub.left_mem⟩).val,
       (P_pres.Γ.iso.vertexEquiv ⟨v', hP_sub.le.vertexSet_mono hP_sub.right_mem⟩).val}) :
    ∃ C' : Fin s → Graph α β,
      N.IsNest P_pres C' ∧
      totalUnionEdges C' P < totalUnionEdges C P := by
  have hvC : v ∈ V(C j) := by
    have : v ∈ V(P_sub) ∩ V(C j) := by rw [hVC]; exact mem_insert v _
    exact this.2
  have hv'C : v' ∈ V(C j) := by
    have : v' ∈ V(P_sub) ∩ V(C j) := by rw [hVC]; exact mem_insert_of_mem v rfl
    exact this.2
  have hvG : v ∈ V(N.G) := hP_sub.le.vertexSet_mono hP_sub.left_mem
  have hv'G : v' ∈ V(N.G) := hP_sub.le.vertexSet_mono hP_sub.right_mem
  set s_pt := (P_pres.Γ.iso.vertexEquiv ⟨v, hvG⟩).val
  set t_pt := (P_pres.Γ.iso.vertexEquiv ⟨v', hv'G⟩).val
  have hs_Dj : s_pt ∈ D j := by
    have : s_pt ∈ graphDrawingSubgraphU P_pres.Γ P_sub ∩ D j := by
      rw [houter]; exact mem_insert s_pt _
    exact this.2
  have ht_Dj : t_pt ∈ D j := by
    have : t_pt ∈ graphDrawingSubgraphU P_pres.Γ P_sub ∩ D j := by
      rw [houter]; exact mem_insert_of_mem s_pt rfl
    exact this.2
  have hP_sub_disj_C : ∀ m : Fin s, m ≠ j → Disjoint V(P_sub) V(C m) := by
    intro m hmj
    rcases lt_or_gt_of_ne hmj with hlt | hgt
    · refine disjoint_left.mpr fun w hwP hwCm => ?_
      have hwG : w ∈ V(N.G) := hP_sub.le.vertexSet_mono hwP
      let pw := (P_pres.Γ.iso.vertexEquiv ⟨w, hwG⟩).val
      have hpw_P : pw ∈ graphDrawingSubgraphU P_pres.Γ P_sub :=
        graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hwP ⟨hwG, rfl⟩
      have hpw_Cm : pw ∈ graphDrawingSubgraphU P_pres.Γ (C m) :=
        graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hwCm ⟨hwG, rfl⟩
      rw [← (hD_disc m).2, subBd_eq_discBd_plane (hD_disc m).1] at hpw_Cm
      have hpw_Dj : pw ∈ D j :=
        hD_mono m j (le_of_lt hlt) (Surface.discBd_subset (D m) hpw_Cm)
      have hpw_st : pw ∈ ({s_pt, t_pt} : Set EuclideanPlane) :=
        houter ▸ ⟨hpw_P, hpw_Dj⟩
      have hw_Cj : w ∈ V(C j) := by
        rcases hpw_st with h | h
        · have : w = v := congrArg Subtype.val (P_pres.Γ.iso.vertexEquiv.injective (Subtype.ext h))
          exact this ▸ hvC
        · have : w = v' := congrArg Subtype.val (P_pres.Γ.iso.vertexEquiv.injective (Subtype.ext h))
          exact this ▸ hv'C
      exact disjoint_left.mp (hC_disj hmj) hwCm hw_Cj
    · obtain ⟨x, y, hPi'_ft, hxX, _⟩ := hP_path i'
      have hx_bar : x ∈ N.Ω.bar := hX_sub (by
        have : x ∈ V(P i') ∩ X := by rw [hxX]; exact mem_singleton x
        exact this.2)
      obtain ⟨v₁, hv₁_eq, R₁, hR₁_le, hR₁, hR₁_inter⟩ :=
        exists_prefix_disjoint_subpath hPi'_ft hP_sub hP_sub_le
      have hv₁_Dm :
          (P_pres.Γ.iso.vertexEquiv ⟨v₁, hR₁.le.vertexSet_mono hR₁.right_mem⟩).val ∈ D m := by
        have hv₁_Dj : (P_pres.Γ.iso.vertexEquiv ⟨v₁, hR₁.le.vertexSet_mono hR₁.right_mem⟩).val ∈
            D j := by
          rcases hv₁_eq with rfl | rfl
          · exact hs_Dj
          · exact ht_Dj
        exact hD_mono j m (le_of_lt hgt) hv₁_Dj
      have hR₁_meet : (V(R₁) ∩ V(C m)).Nonempty :=
        nonempty_inter_of_path_from_bar_to_disc P_pres (hC_circ m).1 (hD_disc m).1
          (hD_bounds m).2 (hD_disc m).2 hR₁ hx_bar hv₁_Dm
      have hv_not : v ∉ V(C m) := disjoint_left.mp (hC_disj hmj.symm) hvC
      have hv'_not : v' ∉ V(C m) := disjoint_left.mp (hC_disj hmj.symm) hv'C
      exact disjoint_detour_of_isGraphPath_inter (hC_circ m).1 hPi'_ft hP_sub hP_sub_le hv₁_eq
        hR₁_le hR₁ hR₁_inter hv_not hv'_not (hafter m hgt i') hR₁_meet
  have hP_sub_in_D : ∀ m : Fin s, j < m → graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D m := by
    intro m hjm
    have hdisj_U := disjoint_subgraphU_of_disjoint_vertexSet P_pres.Γ hP_sub.le (hC_circ m).1
      (hP_sub_disj_C m (ne_of_gt hjm))
    rw [← (hD_disc m).2, PaperLib.GraphMinor.GM11.subBd_eq_frontier] at hdisj_U
    rcases PaperLib.GraphMinor.GM14.subset_or_disjoint_of_frontier (hD_disc m).1.isClosed
        (isPreconnected_graphDrawingSubgraphU P_pres.Γ hP_sub) hdisj_U with hin | hout
    · exact hin
    · exfalso
      have hs_P : s_pt ∈ graphDrawingSubgraphU P_pres.Γ P_sub :=
        graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hP_sub.left_mem ⟨hvG, rfl⟩
      exact disjoint_left.mp hout hs_P (hD_mono j m (le_of_lt hjm) hs_Dj)
  obtain ⟨hline_P, _, _, _⟩ :=
    detour_dichotomy P_pres.Γ (hC_circ j).1 (hD_disc j).1 (hD_disc j).2 hP_sub hvv' hVC hEC
  obtain ⟨Q₁, Q₂, hQ₁C, hQ₂C, hQ₁, hQ₂, _, hQ_E, _, hline₁, hline₂, hQ_inter_U, hQ_union_U⟩ :=
    circuit_two_arcs_drawing P_pres.Γ (hC_circ j) (hD_disc j).1 (hD_disc j).2 hvC hv'C hvv'
  have hP_sub_Y : graphDrawingSubgraphU P_pres.Γ P_sub ⊆ P_pres.Δ :=
    (graphDrawingSubgraphU_subset_U P_pres.Γ P_sub).trans (P_pres.U_subset.trans sdiff_subset)
  rcases outer_chord_disc_contains P_pres.isClosedDisc_Δ (hD_disc j).1 (hD_bounds j).2
      hline₁ hline₂ hline_P hQ_inter_U hQ_union_U hP_sub_Y houter with
    ⟨Δ₁, hΔ₁Y, hΔ₁, hΔ₁_bd, hDj_Δ₁⟩ | ⟨Δ₂, hΔ₂Y, hΔ₂, hΔ₂_bd, hDj_Δ₂⟩
  · exact move2_replace_with_arc P_pres hC_circ hC_disj hD_disc hD_bounds hD_mono hP_path hP_disj
      hP_sub_le hP_sub hvv' hVC hEC hQ₁C hQ₂C hQ₁ hQ₂ hQ_E hΔ₁Y hΔ₁ hΔ₁_bd hDj_Δ₁
      hP_sub_disj_C hP_sub_in_D
  · exact move2_replace_with_arc P_pres hC_circ hC_disj hD_disc hD_bounds hD_mono hP_path hP_disj
      hP_sub_le hP_sub hvv' hVC hEC hQ₂C hQ₁C hQ₂ hQ₁ hQ_E.symm hΔ₂Y hΔ₂ hΔ₂_bd hDj_Δ₂
      hP_sub_disj_C hP_sub_in_D

theorem isClosedDisc_Δ₀_and_mem_of_mem_bar₀ {N : Neighborhood α β}
    (P_pres : Presentation N) {y : α} (hy : y ∈ N.Ω₀.bar) :
    have hyG : y ∈ V(N.G) := N.bar₀_subset hy
    IsClosedDisc P_pres.Δ₀ ∧
    (P_pres.Γ.iso.vertexEquiv ⟨y, hyG⟩).val ∈ P_pres.Δ₀ := by
  have hyG : y ∈ V(N.G) := N.bar₀_subset hy
  rcases P_pres.agrees_Δ₀ with ⟨_, hbar_emp⟩ | ⟨hΔ₀_disc, _⟩
  · exact (Set.notMem_empty y (hbar_emp ▸ hy)).elim
  · refine ⟨hΔ₀_disc, ?_⟩
    have hpy_bd : (P_pres.Γ.iso.vertexEquiv ⟨y, hyG⟩).val ∈ subBd P_pres.Δ₀ :=
      (P_pres.mem_bd_Δ₀_iff y hyG).mpr hy ⟨hyG, rfl⟩
    rw [subBd_eq_discBd_plane hΔ₀_disc] at hpy_bd
    exact Surface.discBd_subset P_pres.Δ₀ hpy_bd

private theorem prop2_inner_walk {N : Neighborhood α β} (P_pres : Presentation N)
    {C_j P_i' : Graph α β} {D_j : Set EuclideanPlane} {y : α}
    (hC : IsGraphCircuit N.G C_j) (hD : IsClosedDisc D_j)
    (hD_bd : subBd D_j = graphDrawingSubgraphU P_pres.Γ C_j)
    (hΔ₀_sub : P_pres.Δ₀ ⊆ D_j) (hy : y ∈ N.Ω₀.bar)
    (hdetour_in : ∀ {u u' : α} {P_sub : Graph α β},
      P_sub ≤ P_i' → IsGraphPathWithEnds N.G P_sub u u' → u ≠ u' →
      V(P_sub) ∩ V(C_j) = {u, u'} → Disjoint E(P_sub) E(C_j) →
      graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D_j) :
    ∀ (n : ℕ) {v : α} (W : GraphWalk N.G v y),
      W.length = n → W.IsSimple → v ∈ V(C_j) → walkSubgraph W ≤ P_i' →
      graphDrawingSubgraphU P_pres.Γ (walkSubgraph W) ⊆ D_j := by
  have hyG : y ∈ V(N.G) := N.bar₀_subset hy
  obtain ⟨_, hpy_Δ₀⟩ := isClosedDisc_Δ₀_and_mem_of_mem_bar₀ P_pres hy
  have hpy_Dj : (P_pres.Γ.iso.vertexEquiv ⟨y, hyG⟩).val ∈ D_j := hΔ₀_sub hpy_Δ₀
  have hCj_Dj : graphDrawingSubgraphU P_pres.Γ C_j ⊆ D_j := by
    rw [← hD_bd, subBd_eq_discBd_plane hD]
    exact Surface.discBd_subset D_j
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v W hlen hW_s hvC hW_le
    cases W with
    | @nil v hvG =>
      refine union_subset (iUnion₂_subset fun u hu => ?_) (iUnion₂_subset fun e he => ?_)
      · rw [vertexSet_walkSubgraph, mem_ofPred_eq, GraphWalk.support_nil,
          List.mem_singleton] at hu
        subst hu
        exact (graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hvC).trans hCj_Dj
      · rw [edgeSet_walkSubgraph, mem_ofPred_eq, GraphWalk.edges_nil] at he
        exact (List.not_mem_nil he).elim
    | @cons v w _ e hl r =>
      have hv_not_r : v ∉ r.support := (List.nodup_cons.mp hW_s).1
      have hr_s : r.IsSimple := (List.nodup_cons.mp hW_s).2
      have hr_le_cons : walkSubgraph r ≤ walkSubgraph (GraphWalk.cons hl r) := by
        rw [(Compatible.of_le_le (walkSubgraph_le r) (walkSubgraph_le _)).le_iff,
          vertexSet_walkSubgraph, vertexSet_walkSubgraph,
          edgeSet_walkSubgraph, edgeSet_walkSubgraph]
        exact ⟨fun x hx => List.mem_cons_of_mem v hx, fun f hf => List.mem_cons_of_mem e hf⟩
      by_cases heC : e ∈ E(C_j)
      · have hlC : C_j.IsLink e v w := (hC.1.isLink_iff heC).mpr hl
        have hwC : w ∈ V(C_j) := hlC.right_mem
        have hlt : r.length < n := by
          rw [← hlen, GraphWalk.length_cons]
          omega
        have hr_Dj := ih r.length hlt r rfl hr_s hwC (hr_le_cons.trans hW_le)
        refine union_subset (iUnion₂_subset fun u hu => ?_) (iUnion₂_subset fun f hf => ?_)
        · rw [vertexSet_walkSubgraph, mem_ofPred_eq, GraphWalk.support_cons,
            List.mem_cons] at hu
          rcases hu with rfl | hur
          · exact (graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hvC).trans hCj_Dj
          · have hu_W : u ∈ V(walkSubgraph r) := by
              rw [vertexSet_walkSubgraph]; exact hur
            exact (graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hu_W).trans hr_Dj
        · rw [edgeSet_walkSubgraph, mem_ofPred_eq, GraphWalk.edges_cons,
            List.mem_cons] at hf
          rcases hf with rfl | hfr
          · intro x hx
            exact hCj_Dj (Or.inr (mem_iUnion₂.mpr ⟨f, heC, hx⟩))
          · intro x hx
            have hf_W : f ∈ E(walkSubgraph r) := by
              rw [edgeSet_walkSubgraph]; exact hfr
            exact hr_Dj (Or.inr (mem_iUnion₂.mpr ⟨f, hf_W, hx⟩))
      · by_cases hhit : ∃ x ∈ r.support, x ∈ V(C_j)
        · obtain ⟨v', hv'C, r₁, r₂, hsplit_r, hr₁_first⟩ := exists_first_hit_split r hhit
          have hr₁_s : r₁.IsSimple := (isSimple_of_append (hsplit_r ▸ hr_s)).1
          have hr₂_s : r₂.IsSimple := (isSimple_of_append (hsplit_r ▸ hr_s)).2
          have hv_not_r₁ : v ∉ r₁.support := fun hv_in =>
            hv_not_r (hsplit_r ▸ (GraphWalk.mem_support_append r₁ r₂).mpr (Or.inl hv_in))
          have hcons_r₁_s : (GraphWalk.cons hl r₁).IsSimple :=
            List.nodup_cons.mpr ⟨hv_not_r₁, hr₁_s⟩
          have hvv' : v ≠ v' := fun h => hv_not_r₁ (h ▸ r₁.end_mem_support)
          let P_sub := walkSubgraph (GraphWalk.cons hl r₁)
          have hP_sub_le : P_sub ≤ walkSubgraph (GraphWalk.cons hl r) := by
            rw [(Compatible.of_le_le (walkSubgraph_le _) (walkSubgraph_le _)).le_iff,
              vertexSet_walkSubgraph, vertexSet_walkSubgraph,
              edgeSet_walkSubgraph, edgeSet_walkSubgraph]
            refine ⟨fun x hx => ?_, fun f hf => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx₁
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem v
                  (hsplit_r ▸ (GraphWalk.mem_support_append r₁ r₂).mpr (Or.inl hx₁))
            · rcases List.mem_cons.mp hf with rfl | hf₁
              · exact List.mem_cons_self
              · refine List.mem_cons_of_mem e ?_
                rw [hsplit_r, GraphWalk.edges_append, List.mem_append]
                exact Or.inl hf₁
          have hr₁_no_edge : ∀ f ∈ r₁.edges, f ∉ E(C_j) := by
            intro f hf₁ hfC
            obtain ⟨x, z, hxzC⟩ := C_j.exists_isLink_of_mem_edgeSet hfC
            have hxzG : N.G.IsLink f x z := hxzC.mono hC.1
            have hx_s : x ∈ r₁.support := r₁.left_mem_support_of_mem_edges hf₁ hxzG
            have hz_s : z ∈ r₁.support := r₁.left_mem_support_of_mem_edges hf₁ hxzG.symm
            have hxv' : x = v' := hr₁_first x hx_s hxzC.left_mem
            have hzv' : z = v' := hr₁_first z hz_s hxzC.right_mem
            subst hxv' hzv'
            exact not_isLink_self_of_mem_edges_of_isSimple r₁ hr₁_s hf₁ hxzG
          have hVC_sub : V(P_sub) ∩ V(C_j) = {v, v'} := by
            rw [vertexSet_walkSubgraph]
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons,
              mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨rfl | hx₁, hxC⟩
              · exact Or.inl rfl
              · exact Or.inr (hr₁_first x hx₁ hxC)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hvC⟩
              · exact ⟨Or.inr r₁.end_mem_support, hv'C⟩
          have hEC_sub : Disjoint E(P_sub) E(C_j) := by
            rw [edgeSet_walkSubgraph]
            refine disjoint_left.mpr fun f hf hfC => ?_
            rcases List.mem_cons.mp hf with rfl | hf₁
            · exact heC hfC
            · exact hr₁_no_edge f hf₁ hfC
          have hP_sub_Dj : graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D_j :=
            hdetour_in (hP_sub_le.trans hW_le) (isGraphPathWithEnds_walkSubgraph hcons_r₁_s)
              hvv' hVC_sub hEC_sub
          have hr₂_le : walkSubgraph r₂ ≤ walkSubgraph (GraphWalk.cons hl r) := by
            rw [(Compatible.of_le_le (walkSubgraph_le _) (walkSubgraph_le _)).le_iff,
              vertexSet_walkSubgraph, vertexSet_walkSubgraph,
              edgeSet_walkSubgraph, edgeSet_walkSubgraph]
            refine ⟨fun x hx => List.mem_cons_of_mem v ?_, fun f hf => List.mem_cons_of_mem e ?_⟩
            · rw [hsplit_r, GraphWalk.mem_support_append]
              exact Or.inr hx
            · rw [hsplit_r, GraphWalk.edges_append, List.mem_append]
              exact Or.inr hf
          have hlt₂ : r₂.length < n := by
            rw [← hlen, GraphWalk.length_cons, hsplit_r, GraphWalk.length_append]
            omega
          have hr₂_Dj := ih r₂.length hlt₂ r₂ rfl hr₂_s hv'C (hr₂_le.trans hW_le)
          refine union_subset (iUnion₂_subset fun u hu => ?_) (iUnion₂_subset fun f hf => ?_)
          · rw [vertexSet_walkSubgraph, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons,
              hsplit_r, GraphWalk.mem_support_append] at hu
            rcases hu with rfl | hu₁ | hu₂
            · have hu_sub : u ∈ V(P_sub) := by
                rw [vertexSet_walkSubgraph]; exact List.mem_cons_self
              exact (graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hu_sub).trans hP_sub_Dj
            · have hu_sub : u ∈ V(P_sub) := by
                rw [vertexSet_walkSubgraph]; exact List.mem_cons_of_mem v hu₁
              exact (graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hu_sub).trans hP_sub_Dj
            · have hu_r₂ : u ∈ V(walkSubgraph r₂) := by
                rw [vertexSet_walkSubgraph]; exact hu₂
              exact (graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hu_r₂).trans hr₂_Dj
          · rw [edgeSet_walkSubgraph, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons,
              hsplit_r, GraphWalk.edges_append, List.mem_append] at hf
            rcases hf with rfl | hf₁ | hf₂
            · intro x hx
              have hf_sub : f ∈ E(P_sub) := by
                rw [edgeSet_walkSubgraph]; exact List.mem_cons_self
              exact hP_sub_Dj (Or.inr (mem_iUnion₂.mpr ⟨f, hf_sub, hx⟩))
            · intro x hx
              have hf_sub : f ∈ E(P_sub) := by
                rw [edgeSet_walkSubgraph]; exact List.mem_cons_of_mem e hf₁
              exact hP_sub_Dj (Or.inr (mem_iUnion₂.mpr ⟨f, hf_sub, hx⟩))
            · intro x hx
              have hf_r₂ : f ∈ E(walkSubgraph r₂) := by
                rw [edgeSet_walkSubgraph]; exact hf₂
              exact hr₂_Dj (Or.inr (mem_iUnion₂.mpr ⟨f, hf_r₂, hx⟩))
        · have hhit' : ∀ x ∈ r.support, x ∉ V(C_j) := fun x hx hxC => hhit ⟨x, hx, hxC⟩
          let R := walkSubgraph (GraphWalk.cons hl r)
          have hR_path : IsGraphPathWithEnds N.G R v y := isGraphPathWithEnds_walkSubgraph hW_s
          have hvy : v ≠ y := fun h => hhit' y r.end_mem_support (h ▸ hvC)
          have hVC_R : V(R) ∩ V(C_j) = {v} := by
            rw [vertexSet_walkSubgraph]
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons,
              mem_singleton_iff]
            constructor
            · rintro ⟨rfl | hxr, hxC⟩
              · rfl
              · exact (hhit' x hxr hxC).elim
            · rintro rfl
              exact ⟨Or.inl rfl, hvC⟩
          have hEC_R : Disjoint E(R) E(C_j) := by
            rw [edgeSet_walkSubgraph]
            refine disjoint_left.mpr fun f hf hfC => ?_
            rcases List.mem_cons.mp hf with rfl | hfr
            · exact heC hfC
            · obtain ⟨x, z, hxzC⟩ := C_j.exists_isLink_of_mem_edgeSet hfC
              have hxzG : N.G.IsLink f x z := hxzC.mono hC.1
              have hx_r : x ∈ r.support := r.left_mem_support_of_mem_edges hfr hxzG
              exact hhit' x hx_r hxzC.left_mem
          have hvG : v ∈ V(N.G) := hl.left_mem
          set pv := (P_pres.Γ.iso.vertexEquiv ⟨v, hvG⟩).val
          set py := (P_pres.Γ.iso.vertexEquiv ⟨y, hyG⟩).val
          obtain ⟨hline_R, hpvy_ne⟩ := isLineWithEnds_graphDrawingSubgraphU P_pres.Γ hR_path hvy
          have hbd_inter : graphDrawingSubgraphU P_pres.Γ R ∩ discBd D_j = {pv} := by
            rw [← subBd_eq_discBd_plane hD, hD_bd,
              graphDrawingSubgraphU_inter_of_disjoint_edgeSet P_pres.Γ hR_path.le hC.1 hEC_R,
              hVC_R, biUnion_singleton, graphDrawingVertexSet_eq_singleton P_pres.Γ hvG]
          have hpre_R : IsPreconnected (graphDrawingSubgraphU P_pres.Γ R \ {pv}) :=
            IsLineWithEnds.isPreconnected_sdiff_left hline_R
          have hdisj_fr : Disjoint (graphDrawingSubgraphU P_pres.Γ R \ {pv}) (frontier D_j) := by
            rw [frontier_eq_discBd_plane hD, disjoint_left]
            rintro x ⟨hxR, hx_npv⟩ hx_bd
            exact hx_npv (hbd_inter ▸ ⟨hxR, hx_bd⟩)
          rcases PaperLib.GraphMinor.GM14.subset_or_disjoint_of_frontier hD.isClosed hpre_R hdisj_fr
              with
            hin | hout
          · intro x hx
            by_cases hxpv : x = pv
            · subst hxpv
              have hpv_in : pv ∈ graphDrawingSubgraphU P_pres.Γ R ∩ discBd D_j := by
                rw [hbd_inter]; exact mem_singleton pv
              exact Surface.discBd_subset D_j hpv_in.2
            · exact hin ⟨hx, hxpv⟩
          · exfalso
            have hpy_R : py ∈ graphDrawingSubgraphU P_pres.Γ R :=
              graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hR_path.right_mem ⟨hyG, rfl⟩
            exact disjoint_left.mp hout ⟨hpy_R, hpvy_ne.symm⟩ hpy_Dj

private theorem prop2_inner_subpath {N : Neighborhood α β} (P_pres : Presentation N)
    {C_j P_i' : Graph α β} {D_j : Set EuclideanPlane} {x y v : α}
    (hC : IsGraphCircuit N.G C_j) (hD : IsClosedDisc D_j)
    (hD_bd : subBd D_j = graphDrawingSubgraphU P_pres.Γ C_j)
    (hΔ₀_sub : P_pres.Δ₀ ⊆ D_j)
    (hPi' : IsGraphPathWithEnds N.G P_i' x y) (hy : y ∈ N.Ω₀.bar)
    (hdetour_in : ∀ {u u' : α} {P_sub : Graph α β},
      P_sub ≤ P_i' → IsGraphPathWithEnds N.G P_sub u u' → u ≠ u' →
      V(P_sub) ∩ V(C_j) = {u, u'} → Disjoint E(P_sub) E(C_j) →
      graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D_j)
    (hvC : v ∈ V(C_j)) (hvP : v ∈ V(P_i')) :
    ∃ R : Graph α β, R ≤ P_i' ∧ IsGraphPathWithEnds N.G R v y ∧
      graphDrawingSubgraphU P_pres.Γ R ⊆ D_j := by
  obtain ⟨R, hR_le, _, hR⟩ := hPi'.exists_subpath hvP hPi'.right_mem
  refine ⟨R, hR_le, hR, ?_⟩
  rcases hR with ⟨hRG, W, hW_s, hVR, hER⟩
  obtain ⟨WG, hsG, heG⟩ := exists_walk_up_of_le hRG W
  have hWG_s : WG.IsSimple := by change WG.support.Nodup; rw [hsG]; exact hW_s
  have hR_eq : R = walkSubgraph WG := by
    refine (Compatible.of_le_le hRG (walkSubgraph_le WG)).ext ?_ ?_
    · rw [hVR, vertexSet_walkSubgraph, hsG]
    · rw [hER, edgeSet_walkSubgraph, heG]
  rw [hR_eq]
  exact prop2_inner_walk P_pres hC hD hD_bd hΔ₀_sub hy hdetour_in WG.length WG rfl hWG_s hvC
    (hR_eq ▸ hR_le)

theorem move3_reroute_with_arc {N : Neighborhood α β} (P_pres : Presentation N)
    {s : ℕ} {X : Set α}
    {C : Fin s → Graph α β} {P : Fin X.ncard → Graph α β}
    {D : Fin s → Set EuclideanPlane}
    (hC_circ : ∀ m, IsGraphCircuit N.G (C m))
    (hC_disj : Pairwise (fun m₁ m₂ => Disjoint V(C m₁) V(C m₂)))
    (hD_disc : ∀ m, IsClosedDisc (D m) ∧ subBd (D m) = graphDrawingSubgraphU P_pres.Γ (C m))
    (hD_bounds : ∀ m, P_pres.Δ₀ ⊆ D m ∧ D m ⊆ P_pres.Δ)
    (hP_path : ∀ k, IsFromToPath N.G (P k) X N.Ω₀.bar)
    (hP_disj : Pairwise (fun k₁ k₂ => Disjoint V(P k₁) V(P k₂)))
    {j : Fin s} {i : Fin X.ncard}
    (hdetour_in : ∀ {k : Fin X.ncard} {u u' : α} {P_sub : Graph α β},
      P_sub ≤ P k → IsGraphPathWithEnds N.G P_sub u u' → u ≠ u' →
      V(P_sub) ∩ V(C j) = {u, u'} → Disjoint E(P_sub) E(C j) →
      graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D j)
    {P_sub Q_k : Graph α β} {v v' w₁ : α} {e₁ : β}
    (hvC : v ∈ V(C j))
    (hP_sub_le : P_sub ≤ P i)
    (hP_sub : IsGraphPathWithEnds N.G P_sub v v')
    (hEC : Disjoint E(P_sub) E(C j))
    (he₁_sub : e₁ ∈ E(P_sub)) (hl₁ : N.G.IsLink e₁ v w₁)
    (hQ_kC : Q_k ≤ C j) (hQ_k : IsGraphPathWithEnds N.G Q_k v v')
    (hno_escape : ∀ R_set : Set EuclideanPlane, IsPreconnected R_set →
      R_set ⊆ D j \ graphDrawingSubgraphU P_pres.Γ P_sub →
      (R_set ∩ graphDrawingSubgraphU P_pres.Γ Q_k).Nonempty →
      Disjoint R_set P_pres.Δ₀) :
    ∃ P' : Fin X.ncard → Graph α β,
      ((∀ k, IsFromToPath N.G (P' k) X N.Ω₀.bar) ∧
        Pairwise (fun k₁ k₂ => Disjoint V(P' k₁) V(P' k₂))) ∧
      totalUnionEdges C P' < totalUnionEdges C P := by
  classical
  have hQ_disj_other : ∀ i' : Fin X.ncard, i' ≠ i → Disjoint V(Q_k) V(P i') := by
    intro i' hi'
    refine disjoint_left.mpr fun u huQ huPi' => ?_
    obtain ⟨x', y', hPi'_ft, _, hy'_eq⟩ := hP_path i'
    have hy' : y' ∈ N.Ω₀.bar := by
      have : y' ∈ V(P i') ∩ N.Ω₀.bar := by rw [hy'_eq]; exact mem_singleton y'
      exact this.2
    obtain ⟨R, hR_le, hR, hR_Dj⟩ :=
      prop2_inner_subpath P_pres (hC_circ j) (hD_disc j).1 (hD_disc j).2 (hD_bounds j).1
        hPi'_ft hy' hdetour_in (hQ_kC.vertexSet_mono huQ) huPi'
    have hdisj_RP : Disjoint V(R) V(P_sub) :=
      disjoint_of_subset hR_le.vertexSet_mono hP_sub_le.vertexSet_mono (hP_disj hi')
    have hdisj_U : Disjoint (graphDrawingSubgraphU P_pres.Γ R)
        (graphDrawingSubgraphU P_pres.Γ P_sub) :=
      disjoint_subgraphU_of_disjoint_vertexSet P_pres.Γ hR.le hP_sub.le hdisj_RP
    have hR_sdiff : graphDrawingSubgraphU P_pres.Γ R ⊆ D j \ graphDrawingSubgraphU P_pres.Γ P_sub :=
      subset_sdiff.mpr ⟨hR_Dj, hdisj_U⟩
    have huG : u ∈ V(N.G) := hR.le.vertexSet_mono hR.left_mem
    let pu := (P_pres.Γ.iso.vertexEquiv ⟨u, huG⟩).val
    have hpu_R : pu ∈ graphDrawingSubgraphU P_pres.Γ R :=
      graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hR.left_mem ⟨huG, rfl⟩
    have hpu_Q : pu ∈ graphDrawingSubgraphU P_pres.Γ Q_k :=
      graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ huQ ⟨huG, rfl⟩
    have hdisj_Δ₀ := hno_escape (graphDrawingSubgraphU P_pres.Γ R)
      (isPreconnected_graphDrawingSubgraphU P_pres.Γ hR) hR_sdiff ⟨pu, hpu_R, hpu_Q⟩
    obtain ⟨_, hpy'_Δ₀⟩ := isClosedDisc_Δ₀_and_mem_of_mem_bar₀ P_pres hy'
    have hy'G : y' ∈ V(N.G) := N.bar₀_subset hy'
    have hpy'_R : (P_pres.Γ.iso.vertexEquiv ⟨y', hy'G⟩).val ∈ graphDrawingSubgraphU P_pres.Γ R :=
      graphDrawingVertexSet_subset_subgraphU_of_mem P_pres.Γ hR.right_mem ⟨hy'G, rfl⟩
    exact disjoint_left.mp hdisj_Δ₀ hpy'_R hpy'_Δ₀
  obtain ⟨x_i, y_i, hPi_ft, hx_i_eq, hy_i_eq⟩ := hP_path i
  have hx_i : x_i ∈ X := by
    have : x_i ∈ V(P i) ∩ X := by rw [hx_i_eq]; exact mem_singleton x_i
    exact this.2
  have hy_i : y_i ∈ N.Ω₀.bar := by
    have : y_i ∈ V(P i) ∩ N.Ω₀.bar := by rw [hy_i_eq]; exact mem_singleton y_i
    exact this.2
  have hex_raw : ∃ P_raw : Graph α β,
      IsGraphPathWithEnds N.G P_raw x_i y_i ∧
      V(P_raw) ⊆ V(P i) ∪ V(Q_k) ∧
      E(P_raw) ⊆ (E(P i) \ E(P_sub)) ∪ E(Q_k) := by
    rcases exists_decomp_of_isGraphPathWithEnds_le hPi_ft hP_sub hP_sub_le with
      ⟨P₁, P₂, hP₁P, hP₂P, hP₁, hP₂, _, hE₁, hE₂⟩ |
      ⟨P₁, P₂, hP₁P, hP₂P, hP₁, hP₂, _, hE₁, hE₂⟩
    · exact reroute_path_along_arc hPi_ft hP_sub_le ⟨P₁, P₂, hP₁P, hP₂P, hP₁, hP₂, hE₁, hE₂⟩ hQ_k
    · exact reroute_path_along_arc hPi_ft hP_sub_le ⟨P₁, P₂, hP₁P, hP₂P, hP₁, hP₂, hE₁, hE₂⟩
        hQ_k.symm
  obtain ⟨P_raw, hP_raw, hP_raw_V, hP_raw_E⟩ := hex_raw
  obtain ⟨x_new, _, y_new, _, P'_i, hP'_i_le, hP'_i_ft⟩ :=
    hP_raw.exists_isFromToPathWithEnds hx_i hy_i
  have hP'_V : V(P'_i) ⊆ V(P i) ∪ V(Q_k) := hP'_i_le.vertexSet_mono.trans hP_raw_V
  have hP'_E : E(P'_i) ⊆ (E(P i) \ E(P_sub)) ∪ E(Q_k) := hP'_i_le.edgeSet_mono.trans hP_raw_E
  have hCG : ∀ m, C m ≤ N.G := fun m => (hC_circ m).1
  have hPG : ∀ k, P k ≤ N.G := fun k => by
    obtain ⟨_, _, hft⟩ := hP_path k
    exact hft.1.le
  have he₁_not_Cj : e₁ ∉ E(C j) := disjoint_left.mp hEC he₁_sub
  have he₁_not_C : ∀ m : Fin s, e₁ ∉ E(C m) :=
    not_mem_edgeSet_of_endpoint_mem_disjoint_family hCG hC_disj hl₁ hvC he₁_not_Cj
  obtain ⟨hP'_disj, hlt⟩ := totalUnionEdges_lt_of_reroute_path N.finite_E hCG hPG hP_disj
    hP_sub_le hQ_kC hP'_V hP'_E hQ_disj_other he₁_sub he₁_not_C
  refine ⟨Function.update P i P'_i, ⟨?_, hP'_disj⟩, hlt⟩
  intro k
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self]
    exact ⟨x_new, y_new, hP'_i_ft⟩
  · rw [Function.update_of_ne hki]
    exact hP_path k

end PaperLib.GraphMinor.GM09
end
