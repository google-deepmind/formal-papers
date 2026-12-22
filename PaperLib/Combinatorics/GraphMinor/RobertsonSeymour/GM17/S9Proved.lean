/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9ProvedPart1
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
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9Proved`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9ProvedPart1`.
-/

public section
namespace PaperLib.GraphMinor.GM17
open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph
universe u v
local notation "𝕀" => unitInterval

private theorem exists_discs_for_9_2 {S : Type} [TopologicalSpace S] [T2Space S]
    (Γ : Painting S) {c₀ : Set S} (hc₀ : c₀ ∈ Γ.C)
    {n₁ n₂ n₃ : S} (htc₀ : tilde c₀ = {n₁, n₂, n₃})
    (h12 : n₁ ≠ n₂) (h13 : n₁ ≠ n₃) (h23 : n₂ ≠ n₃) :
    ∃ n₀ ∈ c₀, ∃ Δ₁ Δ₂ : Set S,
      IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧
      Δ₁ ⊆ closure c₀ ∧ Δ₂ ⊆ closure c₀ ∧
      Δ₁ ∩ Δ₂ = {n₀} ∧
      Δ₁ ∩ insert n₀ Γ.N = {n₀, n₁, n₃} ∧
      Δ₂ ∩ insert n₀ Γ.N = {n₀, n₂} ∧
      Δ₁ ∩ insert n₀ Γ.N ⊆ discBd Δ₁ ∧
      Δ₂ ∩ insert n₀ Γ.N ⊆ discBd Δ₂ := by
  have hD : IsClosedDisc (closure c₀) := Γ.isClosedDisc_closure_cell hc₀
  have htc₀_bd : tilde c₀ ⊆ discBd (closure c₀) := (Γ.cell_disc c₀ hc₀).2.1
  have hn₁_tc : n₁ ∈ tilde c₀ := htc₀ ▸ Or.inl rfl
  have hn₂_tc : n₂ ∈ tilde c₀ := htc₀ ▸ Or.inr (Or.inl rfl)
  have hn₃_tc : n₃ ∈ tilde c₀ := htc₀ ▸ Or.inr (Or.inr rfl)
  have hn₁_bd : n₁ ∈ discBd (closure c₀) := htc₀_bd hn₁_tc
  have hn₂_bd : n₂ ∈ discBd (closure c₀) := htc₀_bd hn₂_tc
  have hn₃_bd : n₃ ∈ discBd (closure c₀) := htc₀_bd hn₃_tc
  obtain ⟨F₁, hF₁_sub, hF₁_line, hF₁_bd, _⟩ :=
    exists_chord_in_closedDisc hD hn₁_bd hn₃_bd h13
  obtain ⟨ev, hev0, hev1⟩ := hF₁_line
  let u₀ : 𝕀 := ⟨1 / 2, by constructor <;> norm_num⟩
  let n₀ : S := (ev u₀).val
  have hn₀_F₁ : n₀ ∈ F₁ := (ev u₀).property
  have hn₀_ne_n₁ : n₀ ≠ n₁ := fun h => by
    have hEq : ev u₀ = ev 0 := Subtype.ext (h.trans hev0.symm)
    have hval := congrArg Subtype.val (ev.injective hEq)
    norm_num [u₀] at hval
  have hn₀_ne_n₃ : n₀ ≠ n₃ := fun h => by
    have hEq : ev u₀ = ev 1 := Subtype.ext (h.trans hev1.symm)
    have hval := congrArg Subtype.val (ev.injective hEq)
    norm_num [u₀] at hval
  have hn₀_not_bd : n₀ ∉ discBd (closure c₀) := by
    intro hbd
    have : n₀ ∈ F₁ ∩ discBd (closure c₀) := ⟨hn₀_F₁, hbd⟩
    rw [hF₁_bd] at this
    rcases this with hEq | hEq
    · exact hn₀_ne_n₁ hEq
    · exact hn₀_ne_n₃ hEq
  have hn₀_c₀ : n₀ ∈ c₀ := by
    have hcl : n₀ ∈ closure c₀ := hF₁_sub hn₀_F₁
    by_contra hnot
    exact hn₀_not_bd (htc₀_bd ⟨hcl, hnot⟩)
  obtain ⟨A₁, A₂, E₁, E₂, _, _, hE₁_disc, hE₂_disc, hE_union, hE_inter, hE₁_bd, hE₂_bd, _⟩ :=
    disc_iArc (closure c₀) F₁ n₁ n₃ hD hF₁_sub h13 ⟨ev, hev0, hev1⟩ hF₁_bd
  have hn₁_F₁ : n₁ ∈ F₁ := by
    have : n₁ ∈ F₁ ∩ discBd (closure c₀) := by rw [hF₁_bd]; exact Or.inl rfl
    exact this.1
  have hn₃_F₁ : n₃ ∈ F₁ := by
    have : n₃ ∈ F₁ ∩ discBd (closure c₀) := by rw [hF₁_bd]; exact Or.inr rfl
    exact this.1
  have hn₂_not_F₁ : n₂ ∉ F₁ := by
    intro hmem
    have : n₂ ∈ F₁ ∩ discBd (closure c₀) := ⟨hmem, hn₂_bd⟩
    rw [hF₁_bd] at this
    rcases this with hEq | hEq
    · exact h12 hEq.symm
    · exact h23 hEq
  have hn₂_D : n₂ ∈ E₁ ∪ E₂ := hE_union.symm ▸ discBd_subset (closure c₀) hn₂_bd
  have hhalf : ∃ Δ₁ D' : Set S, IsClosedDisc Δ₁ ∧ IsClosedDisc D' ∧
      Δ₁ ⊆ closure c₀ ∧ D' ⊆ closure c₀ ∧ Δ₁ ∩ D' = F₁ ∧
      F₁ ⊆ discBd Δ₁ ∧ F₁ ⊆ discBd D' ∧
      n₂ ∉ Δ₁ ∧ n₂ ∈ discBd D' := by
    rcases hn₂_D with hn₂_E₁ | hn₂_E₂
    · have hn₂_not_E₂ : n₂ ∉ E₂ := fun h => hn₂_not_F₁ (hE_inter ▸ ⟨hn₂_E₁, h⟩)
      have hE₁_sub : E₁ ⊆ closure c₀ := hE_union ▸ subset_union_left
      have hE₂_sub : E₂ ⊆ closure c₀ := hE_union ▸ subset_union_right
      refine ⟨E₂, E₁, hE₂_disc, hE₁_disc, hE₂_sub, hE₁_sub, ?_, ?_, ?_, hn₂_not_E₂, ?_⟩
      · rw [Set.inter_comm, hE_inter]
      · rw [hE₂_bd]; exact subset_union_right
      · rw [hE₁_bd]; exact subset_union_right
      · exact disc_inter_discBd_subset_discBd hD hE₁_disc hE₁_sub ⟨hn₂_E₁, hn₂_bd⟩
    · have hn₂_not_E₁ : n₂ ∉ E₁ := fun h => hn₂_not_F₁ (hE_inter ▸ ⟨h, hn₂_E₂⟩)
      have hE₁_sub : E₁ ⊆ closure c₀ := hE_union ▸ subset_union_left
      have hE₂_sub : E₂ ⊆ closure c₀ := hE_union ▸ subset_union_right
      refine ⟨E₁, E₂, hE₁_disc, hE₂_disc, hE₁_sub, hE₂_sub, hE_inter, ?_, ?_, hn₂_not_E₁, ?_⟩
      · rw [hE₁_bd]; exact subset_union_right
      · rw [hE₂_bd]; exact subset_union_right
      · exact disc_inter_discBd_subset_discBd hD hE₂_disc hE₂_sub ⟨hn₂_E₂, hn₂_bd⟩
  obtain ⟨Δ₁, D', hΔ₁_disc, hD'_disc, hΔ₁_sub, hD'_sub, hΔ₁D'_inter, hF₁_bdΔ₁,
    hF₁_bdD', hn₂_not_Δ₁, hn₂_bdD'⟩ := hhalf
  have hF₁_Δ₁ : F₁ ⊆ Δ₁ := hF₁_bdΔ₁.trans (discBd_subset Δ₁)
  have hn₀_bdD' : n₀ ∈ discBd D' := hF₁_bdD' hn₀_F₁
  have h20 : n₂ ≠ n₀ := fun h => hn₀_not_bd (h ▸ hn₂_bd)
  obtain ⟨Δ₂, hΔ₂_disc, hΔ₂_sub', hn₂_Δ₂, hn₀_Δ₂, hΔ₂_bdD'_inter⟩ :=
    exists_subdisc_inter_discBd_eq_pair hD'_disc hn₂_bdD' hn₀_bdD' h20
  have hΔ₂_sub : Δ₂ ⊆ closure c₀ := hΔ₂_sub'.trans hD'_sub
  have hinter : Δ₁ ∩ Δ₂ = {n₀} := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx₁, hx₂⟩
      have hxF₁ : x ∈ F₁ := hΔ₁D'_inter ▸ ⟨hx₁, hΔ₂_sub' hx₂⟩
      have hx_pair : x ∈ ({n₂, n₀} : Set S) := hΔ₂_bdD'_inter ▸ ⟨hx₂, hF₁_bdD' hxF₁⟩
      rcases hx_pair with rfl | rfl
      · exact (hn₂_not_Δ₁ hx₁).elim
      · rfl
    · rintro x rfl
      exact ⟨hF₁_Δ₁ hn₀_F₁, hn₀_Δ₂⟩
  have hcl_inter_N : closure c₀ ∩ Γ.N = {n₁, n₂, n₃} := by
    rw [← htc₀]
    ext x
    simp only [mem_inter_iff, tilde, mem_sdiff]
    exact ⟨fun ⟨hxcl, hxN⟩ => ⟨hxcl, fun hxc₀ => (Γ.cell_subset_diff hc₀ hxc₀).2 hxN⟩,
      fun hxtc₀ => ⟨hxtc₀.1, Γ.tilde_subset_N hc₀ hxtc₀⟩⟩
  have hΔ₁_N' : Δ₁ ∩ insert n₀ Γ.N = {n₀, n₁, n₃} := by
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx₁, rfl | hxN⟩
      · exact Or.inl rfl
      · have hx3 : x ∈ ({n₁, n₂, n₃} : Set S) := hcl_inter_N ▸ ⟨hΔ₁_sub hx₁, hxN⟩
        rcases hx3 with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact (hn₂_not_Δ₁ hx₁).elim
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hF₁_Δ₁ hn₀_F₁, Or.inl rfl⟩
      · exact ⟨hF₁_Δ₁ hn₁_F₁, Or.inr (Γ.tilde_subset_N hc₀ hn₁_tc)⟩
      · exact ⟨hF₁_Δ₁ hn₃_F₁, Or.inr (Γ.tilde_subset_N hc₀ hn₃_tc)⟩
  have hΔ₂_N' : Δ₂ ∩ insert n₀ Γ.N = {n₀, n₂} := by
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx₂, hxn₀ | hxN⟩
      · exact Or.inl hxn₀
      · have hx3 : x ∈ ({n₁, n₂, n₃} : Set S) := hcl_inter_N ▸ ⟨hΔ₂_sub hx₂, hxN⟩
        rcases hx3 with hEq | hEq | hEq
        · have : n₁ ∈ Δ₁ ∩ Δ₂ := ⟨hF₁_Δ₁ hn₁_F₁, hEq ▸ hx₂⟩
          rw [hinter] at this
          exact (hn₀_ne_n₁ this.symm).elim
        · exact Or.inr hEq
        · have : n₃ ∈ Δ₁ ∩ Δ₂ := ⟨hF₁_Δ₁ hn₃_F₁, hEq ▸ hx₂⟩
          rw [hinter] at this
          exact (hn₀_ne_n₃ this.symm).elim
    · rintro (rfl | rfl)
      · exact ⟨hn₀_Δ₂, Or.inl rfl⟩
      · exact ⟨hn₂_Δ₂, Or.inr (Γ.tilde_subset_N hc₀ hn₂_tc)⟩
  have hΔ₁_bdN' : Δ₁ ∩ insert n₀ Γ.N ⊆ discBd Δ₁ := by
    rw [hΔ₁_N']
    rintro x (rfl | rfl | rfl)
    · exact hF₁_bdΔ₁ hn₀_F₁
    · exact hF₁_bdΔ₁ hn₁_F₁
    · exact hF₁_bdΔ₁ hn₃_F₁
  have hΔ₂_bdN' : Δ₂ ∩ insert n₀ Γ.N ⊆ discBd Δ₂ := by
    rw [hΔ₂_N']
    rintro x (rfl | rfl)
    · exact disc_inter_discBd_subset_discBd hD'_disc hΔ₂_disc hΔ₂_sub' ⟨hn₀_Δ₂, hn₀_bdD'⟩
    · exact disc_inter_discBd_subset_discBd hD'_disc hΔ₂_disc hΔ₂_sub' ⟨hn₂_Δ₂, hn₂_bdD'⟩
  exact ⟨n₀, hn₀_c₀, Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub, hinter,
    hΔ₁_N', hΔ₂_N', hΔ₁_bdN', hΔ₂_bdN'⟩

/-- **Graph Minors XVII, (9.2)** (page 184):
"Let $c_0$ be an internal cell with $|\tilde{c}_0| = 3$, and $\tilde{c}_0 = \{n_1, n_2, n_3\}$. Then
there
do not exist subhypergraphs $A_1, A_2, A_3 \subseteq \alpha(c_0)$ and $v \in V(\alpha(c_0))$ such
that
$\gamma(n_i) \in V(A_i)$ $(i = 1, 2, 3)$, $A_1 \cup A_2 \cup A_3 = \alpha(c_0)$, and for $1 \le i <
j \le 3$,
$E(A_i \cap A_j) = \emptyset$ and $V(A_i \cap A_j) = \{v\}$." -/
theorem theorem_9_2_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) (hint₀ : ¬ (c₀ ∩ bd π.S).Nonempty)
    {n₁ n₂ n₃ : π.S} (htc₀ : tilde c₀ = {n₁, n₂, n₃}) (hcard3 : (tilde c₀).ncard = 3)
    {A₁ A₂ A₃ : Hypergraph α β} {v : α}
    (hA₁_le : A₁ ≤ π.cellGraph c₀) (hA₂_le : A₂ ≤ π.cellGraph c₀) (hA₃_le : A₃ ≤ π.cellGraph c₀)
    (hv : v ∈ (π.cellGraph c₀).vertexSet)
    (hn₁_A₁ : π.nodeVertex n₁ ∈ A₁.vertexSet)
    (hn₂_A₂ : π.nodeVertex n₂ ∈ A₂.vertexSet)
    (hn₃_A₃ : π.nodeVertex n₃ ∈ A₃.vertexSet)
    (hA_union : A₁ ∪ A₂ ∪ A₃ = π.cellGraph c₀)
    (hE12 : (A₁ ∩ A₂).edgeSet = ∅) (hE13 : (A₁ ∩ A₃).edgeSet = ∅) (hE23 : (A₂ ∩ A₃).edgeSet = ∅)
    (hV12 : (A₁ ∩ A₂).vertexSet = {v}) (hV13 : (A₁ ∩ A₃).vertexSet = {v})
    (hV23 : (A₂ ∩ A₃).vertexSet = {v}) :
    False := by
  classical
  have : T2Space π.S := π.isSurface.2.1
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  have hn₁_tc : n₁ ∈ tilde c₀ := htc₀ ▸ Or.inl rfl
  have hn₂_tc : n₂ ∈ tilde c₀ := htc₀ ▸ Or.inr (Or.inl rfl)
  have hn₃_tc : n₃ ∈ tilde c₀ := htc₀ ▸ Or.inr (Or.inr rfl)
  have htc₀_dom : tilde c₀ ⊆ π.domγ := hdom ▸ π.Γ.tilde_subset_N hc₀
  have hpair_le : ∀ a b : π.S, ({a, b} : Set π.S).ncard ≤ 2 := fun a b => by
    have := ncard_insert_le a {b}
    rw [ncard_singleton] at this
    exact this
  have h12 : n₁ ≠ n₂ := by
    rintro rfl
    have : (tilde c₀).ncard ≤ 2 := by
      rw [htc₀, insert_idem]
      exact hpair_le n₁ n₃
    omega
  have h13 : n₁ ≠ n₃ := by
    rintro rfl
    have : (tilde c₀).ncard ≤ 2 := by
      rw [htc₀]
      have hEq : ({n₁, n₂, n₁} : Set π.S) = {n₁, n₂} := by ext; simp [or_comm]
      rw [hEq]
      exact hpair_le n₁ n₂
    omega
  have h23 : n₂ ≠ n₃ := by
    rintro rfl
    have : (tilde c₀).ncard ≤ 2 := by
      rw [htc₀]
      have hEq : ({n₁, n₂, n₂} : Set π.S) = {n₁, n₂} := by ext; simp
      rw [hEq]
      exact hpair_le n₁ n₂
    omega
  have hunion_le : ∀ {H₁ H₂ H : Hypergraph α β}, H₁ ≤ H → H₂ ≤ H → H₁ ∪ H₂ ≤ H :=
    fun {H₁ H₂ H} h₁ h₂ => ⟨union_subset h₁.vertexSet_subset h₂.vertexSet_subset, union_subset
        h₁.edgeSet_subset h₂.edgeSet_subset, fun e he => by
      ext x
      change x ∈ H.ends e ↔ x ∈ H₁.ends e ∨ x ∈ H₂.ends e
      exact ⟨fun hx => he.elim (fun he₁ => Or.inl ((h₁.ends_eq e he₁) ▸ hx))
          (fun he₂ => Or.inr ((h₂.ends_eq e he₂) ▸ hx)),
        fun hx => hx.elim (fun h => (h₁.ends_eq e (H₁.edge_mem_of_inc h)).symm ▸ h)
          (fun h => (h₂.ends_eq e (H₂.edge_mem_of_inc h)).symm ▸ h)⟩⟩
  have hA₁₃_le : A₁ ∪ A₃ ≤ π.cellGraph c₀ := hunion_le hA₁_le hA₃_le
  have hA₂₃_le : A₂ ∪ A₃ ≤ π.cellGraph c₀ := hunion_le hA₂_le hA₃_le
  have hsep_1_23 : (π.cellGraph c₀).IsSeparation A₁ (A₂ ∪ A₃) := by
    refine ⟨hA₁_le, hA₂₃_le, ?_, ?_⟩
    · rw [← hA_union]
      ext x
      · change x ∈ A₁.vertexSet ∪ (A₂.vertexSet ∪ A₃.vertexSet) ↔
          x ∈ (A₁.vertexSet ∪ A₂.vertexSet) ∪ A₃.vertexSet
        rw [Set.union_assoc]
      · change x ∈ A₁.edgeSet ∪ (A₂.edgeSet ∪ A₃.edgeSet) ↔
          x ∈ (A₁.edgeSet ∪ A₂.edgeSet) ∪ A₃.edgeSet
        rw [Set.union_assoc]
      · change A₁.Inc _ _ ∨ (A₂.Inc _ _ ∨ A₃.Inc _ _) ↔
          (A₁.Inc _ _ ∨ A₂.Inc _ _) ∨ A₃.Inc _ _
        tauto
    · change A₁.edgeSet ∩ (A₂.edgeSet ∪ A₃.edgeSet) = ∅
      rw [inter_union_distrib_left, show A₁.edgeSet ∩ A₂.edgeSet = ∅ from hE12,
        show A₁.edgeSet ∩ A₃.edgeSet = ∅ from hE13, union_empty]
  have hsep_13_2 : (π.cellGraph c₀).IsSeparation (A₁ ∪ A₃) A₂ := by
    refine ⟨hA₁₃_le, hA₂_le, ?_, ?_⟩
    · rw [← hA_union]
      ext x
      · change x ∈ (A₁.vertexSet ∪ A₃.vertexSet) ∪ A₂.vertexSet ↔
          x ∈ (A₁.vertexSet ∪ A₂.vertexSet) ∪ A₃.vertexSet
        rw [Set.union_right_comm]
      · change x ∈ (A₁.edgeSet ∪ A₃.edgeSet) ∪ A₂.edgeSet ↔
          x ∈ (A₁.edgeSet ∪ A₂.edgeSet) ∪ A₃.edgeSet
        rw [Set.union_right_comm]
      · change (A₁.Inc _ _ ∨ A₃.Inc _ _) ∨ A₂.Inc _ _ ↔
          (A₁.Inc _ _ ∨ A₂.Inc _ _) ∨ A₃.Inc _ _
        tauto
    · change (A₁.edgeSet ∪ A₃.edgeSet) ∩ A₂.edgeSet = ∅
      rw [union_inter_distrib_right, show A₁.edgeSet ∩ A₂.edgeSet = ∅ from hE12,
        inter_comm A₃.edgeSet, show A₂.edgeSet ∩ A₃.edgeSet = ∅ from hE23, union_empty]
  have hV_1_23 : (A₁ ∩ (A₂ ∪ A₃)).vertexSet = {v} := by
    change A₁.vertexSet ∩ (A₂.vertexSet ∪ A₃.vertexSet) = {v}
    rw [inter_union_distrib_left, show A₁.vertexSet ∩ A₂.vertexSet = {v} from hV12,
      show A₁.vertexSet ∩ A₃.vertexSet = {v} from hV13, Set.union_self]
  have hV_13_2 : ((A₁ ∪ A₃) ∩ A₂).vertexSet = {v} := by
    change (A₁.vertexSet ∪ A₃.vertexSet) ∩ A₂.vertexSet = {v}
    rw [union_inter_distrib_right, show A₁.vertexSet ∩ A₂.vertexSet = {v} from hV12,
      inter_comm A₃.vertexSet, show A₂.vertexSet ∩ A₃.vertexSet = {v} from hV23, Set.union_self]
  have hv_ne_n₁ : v ≠ π.nodeVertex n₁ := by
    intro hEq
    obtain ⟨L, hL⟩ :=
      theorem_9_1_proof h𝒯 π htrue hred hwarp hθ hc₀ hint₀ hn₃_tc hn₂_tc h23.symm
    have hfirst : L.first ∈ (A₁ ∪ A₃).vertexSet := by
      rw [mem_singleton_iff.mp L.first_mem]; exact Or.inr hn₃_A₃
    have hlast : L.last ∈ A₂.vertexSet := by
      rw [mem_singleton_iff.mp L.last_mem]; exact hn₂_A₂
    obtain ⟨z, hz_sup, hz_inter⟩ := walk_meets_separation hsep_13_2 L.walk hfirst hlast
    rw [hV_13_2, mem_singleton_iff] at hz_inter
    subst hz_inter
    rcases hL z hz_sup ⟨n₁, hn₁_tc, hEq.symm⟩ with h1 | h2
    · exact h13 (π.nodeVertex_injOn (htc₀_dom hn₁_tc) (htc₀_dom hn₃_tc) (hEq.symm.trans h1))
    · exact h12 (π.nodeVertex_injOn (htc₀_dom hn₁_tc) (htc₀_dom hn₂_tc) (hEq.symm.trans h2))
  have hv_ne_n₂ : v ≠ π.nodeVertex n₂ := by
    intro hEq
    obtain ⟨L, hL⟩ :=
      theorem_9_1_proof h𝒯 π htrue hred hwarp hθ hc₀ hint₀ hn₁_tc hn₃_tc h13
    have hfirst : L.first ∈ A₁.vertexSet := by
      rw [mem_singleton_iff.mp L.first_mem]; exact hn₁_A₁
    have hlast : L.last ∈ (A₂ ∪ A₃).vertexSet := by
      rw [mem_singleton_iff.mp L.last_mem]; exact Or.inr hn₃_A₃
    obtain ⟨z, hz_sup, hz_inter⟩ := walk_meets_separation hsep_1_23 L.walk hfirst hlast
    rw [hV_1_23, mem_singleton_iff] at hz_inter
    subst hz_inter
    rcases hL z hz_sup ⟨n₂, hn₂_tc, hEq.symm⟩ with h1 | h2
    · exact h12.symm (π.nodeVertex_injOn (htc₀_dom hn₂_tc) (htc₀_dom hn₁_tc) (hEq.symm.trans h1))
    · exact h23 (π.nodeVertex_injOn (htc₀_dom hn₂_tc) (htc₀_dom hn₃_tc) (hEq.symm.trans h2))
  have hv_ne_n₃ : v ≠ π.nodeVertex n₃ := by
    intro hEq
    obtain ⟨L, hL⟩ :=
      theorem_9_1_proof h𝒯 π htrue hred hwarp hθ hc₀ hint₀ hn₁_tc hn₂_tc h12
    have hfirst : L.first ∈ A₁.vertexSet := by
      rw [mem_singleton_iff.mp L.first_mem]; exact hn₁_A₁
    have hlast : L.last ∈ (A₂ ∪ A₃).vertexSet := by
      rw [mem_singleton_iff.mp L.last_mem]; exact Or.inl hn₂_A₂
    obtain ⟨z, hz_sup, hz_inter⟩ := walk_meets_separation hsep_1_23 L.walk hfirst hlast
    rw [hV_1_23, mem_singleton_iff] at hz_inter
    subst hz_inter
    rcases hL z hz_sup ⟨n₃, hn₃_tc, hEq.symm⟩ with h1 | h2
    · exact h13.symm (π.nodeVertex_injOn (htc₀_dom hn₃_tc) (htc₀_dom hn₁_tc) (hEq.symm.trans h1))
    · exact h23.symm (π.nodeVertex_injOn (htc₀_dom hn₃_tc) (htc₀_dom hn₂_tc) (hEq.symm.trans h2))
  have hv_not_tc₀ : ∀ n ∈ tilde c₀, v ≠ π.nodeVertex n := by
    rw [htc₀]
    rintro n (rfl | rfl | rfl)
    · exact hv_ne_n₁
    · exact hv_ne_n₂
    · exact hv_ne_n₃
  have hv_not_other : ∀ d ∈ π.Γ.C, d ≠ c₀ → v ∉ (π.cellGraph d).vertexSet := by
    intro d hd hne hvd
    obtain ⟨n, ⟨hn_tc, _⟩, hEq⟩ := π.p5 c₀ hc₀ hint₀ v hv ⟨d, hd, hne, hvd⟩
    exact hv_not_tc₀ n hn_tc hEq.symm
  have hv_not_nodeVertex : ∀ n ∈ π.Γ.N, v ≠ π.nodeVertex n := by
    intro n hn hEq
    by_cases hn_tc₀ : n ∈ tilde c₀
    · exact hv_not_tc₀ n hn_tc₀ hEq
    · have h87 :=
        (theorem_8_7_proof
          h𝒯 π htrue hred hwarp hθ hn).1
      have hne_star : {c ∈ π.Γ.CStar | n ∈ tilde c}.Nonempty :=
        nonempty_of_ncard_ne_zero (by omega)
      rcases hne_star with ⟨d, ⟨hd_C, _⟩, hn_td⟩
      have hd_ne : d ≠ c₀ := fun h => hn_tc₀ (h ▸ hn_td)
      exact hv_not_other d hd_C hd_ne (hEq ▸ π.p2 d hd_C n ⟨hn_td, hdom ▸ hn⟩)
  have hv_not_borderSet : ∀ n ∈ π.Γ.N ∩ bd π.S, v ∉ π.borderSet n := by
    rintro n ⟨hnN, hnbd⟩ hvb
    let Θ := connectedComponentIn (bd π.S) n
    have hΘ : Θ ∈ cuffs π.S := ⟨n, hnbd, rfl⟩
    have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
    set k := (π.Γ.N ∩ Θ).ncard
    obtain ⟨E⟩ : Nonempty (π.Γ.CuffEnumeration Θ k) := π.Γ.exists_cuffEnumeration hΘ hΘ_arc
    have hn_Θ : n ∈ π.Γ.N ∩ Θ := ⟨hnN, mem_connectedComponentIn hnbd⟩
    rw [← E.range_node] at hn_Θ
    rcases hn_Θ with ⟨i, hi_eq⟩
    let d := E.cell i
    have hd_mem : d ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := E.range_cell ▸ ⟨i, rfl⟩
    have hΘ_sub_bd : Θ ⊆ bd π.S := connectedComponentIn_subset (bd π.S) n
    have hd_bd : (d ∩ bd π.S).Nonempty := hd_mem.2.mono (inter_subset_inter_right _ hΘ_sub_bd)
    have hn_td : n ∈ tilde d := by
      rw [← hi_eq, E.cell_tilde i]
      exact Or.inl rfl
    have hd_ne : d ≠ c₀ := fun h => hint₀ (h ▸ hd_bd)
    exact hv_not_other d hd_mem.1 hd_ne (π.p3_subset d hd_mem.1 hd_bd n hn_td hvb)
  obtain ⟨n₀, hn₀_c₀, Δ₁, Δ₂, hΔ₁_disc, hΔ₂_disc, hΔ₁_sub, hΔ₂_sub, hΔ_inter,
    hΔ₁_N', hΔ₂_N', hΔ₁_bdN', hΔ₂_bdN'⟩ :=
    exists_discs_for_9_2 π.Γ hc₀ htc₀ h12 h13 h23
  have hn₀_not_N : n₀ ∉ π.Γ.N := (π.Γ.cell_subset_diff hc₀ hn₀_c₀).2
  have hn₀_not_bd : n₀ ∉ bd π.S := fun hbd => hint₀ ⟨n₀, hn₀_c₀, hbd⟩
  have hn₀_not_tc₀ : n₀ ∉ tilde c₀ := fun h => hn₀_not_N (π.Γ.tilde_subset_N hc₀ h)
  have hn₀_ne_n₁ : n₀ ≠ n₁ := fun h => hn₀_not_tc₀ (h ▸ hn₁_tc)
  have hn₀_ne_n₂ : n₀ ≠ n₂ := fun h => hn₀_not_tc₀ (h ▸ hn₂_tc)
  have hn₀_ne_n₃ : n₀ ≠ n₃ := fun h => hn₀_not_tc₀ (h ▸ hn₃_tc)
  let N' : Set π.S := insert n₀ π.Γ.N
  have hN_sub : π.Γ.N ⊆ N' := subset_insert n₀ π.Γ.N
  have hN'_fin : N'.Finite := π.Γ.finite_N.insert n₀
  have hN'_diff : N' \ π.Γ.N ⊆ Δ₁ ∩ Δ₂ := by
    rw [hΔ_inter]
    rintro x ⟨rfl | hxN, hx_not_N⟩
    · rfl
    · exact (hx_not_N hxN).elim
  have hΔ_inter_N' : Δ₁ ∩ Δ₂ ⊆ N' := by
    rw [hΔ_inter]
    rintro x rfl
    exact Or.inl rfl
  have hΔ₁_card : (Δ₁ ∩ N').ncard = 3 := by
    rw [hΔ₁_N', ncard_insert_of_notMem, ncard_pair h13]
    rintro (rfl | rfl)
    · exact hn₀_ne_n₁ rfl
    · exact hn₀_ne_n₃ rfl
  have hΔ₂_card : (Δ₂ ∩ N').ncard = 2 := by
    rw [hΔ₂_N', ncard_pair hn₀_ne_n₂]
  let c₁ : Set π.S := Δ₁ \ N'
  let c₂ : Set π.S := Δ₂ \ N'
  let Γ₁ : Painting π.S :=
    splitInternalCell π.Γ hc₀ hint₀ hΔ₁_disc hΔ₂_disc hΔ₁_sub hΔ₂_sub
      hN_sub hN'_fin hN'_diff hΔ_inter_N' hΔ₁_bdN' hΔ₂_bdN' hΔ₁_card.le (by omega)
  have hC₁ : Γ₁.C = insert c₁ (insert c₂ (π.Γ.C \ {c₀})) :=
    splitInternalCell_C π.Γ hc₀ hint₀ hΔ₁_disc hΔ₂_disc hΔ₁_sub hΔ₂_sub
      hN_sub hN'_fin hN'_diff hΔ_inter_N' hΔ₁_bdN' hΔ₂_bdN' hΔ₁_card.le (by omega)
  have htc₁ : tilde c₁ = {n₀, n₁, n₃} := by
    rw [tilde_diff_eq_of_isClosedDisc_finite hΔ₁_disc hN'_fin, hΔ₁_N']
  have htc₂ : tilde c₂ = {n₀, n₂} := by
    rw [tilde_diff_eq_of_isClosedDisc_finite hΔ₂_disc hN'_fin, hΔ₂_N']
  have hc₁_sub_c₀ : c₁ ⊆ c₀ := by
    rw [← π.Γ.closure_cell_diff_N hc₀]
    exact fun x ⟨hx₁, hxN'⟩ => ⟨hΔ₁_sub hx₁, fun hxN => hxN' (hN_sub hxN)⟩
  have hc₂_sub_c₀ : c₂ ⊆ c₀ := by
    rw [← π.Γ.closure_cell_diff_N hc₀]
    exact fun x ⟨hx₂, hxN'⟩ => ⟨hΔ₂_sub hx₂, fun hxN => hxN' (hN_sub hxN)⟩
  have hc₁_ne : c₁.Nonempty :=
    (isPathConnected_of_isClosedDisc_finite_diff hΔ₁_disc sdiff_subset
      (hN'_fin.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩)).nonempty
  have hc₂_ne : c₂.Nonempty :=
    (isPathConnected_of_isClosedDisc_finite_diff hΔ₂_disc sdiff_subset
      (hN'_fin.subset fun x hx => by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩)).nonempty
  have hc₁_disj_c₂ : Disjoint c₁ c₂ :=
    Set.disjoint_left.mpr fun x ⟨hx₁, hxN⟩ ⟨hx₂, _⟩ => hxN (hΔ_inter_N' ⟨hx₁, hx₂⟩)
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
  have hc₁_C₁ : c₁ ∈ Γ₁.C := hC₁.symm ▸ Or.inl rfl
  have hc₂_C₁ : c₂ ∈ Γ₁.C := hC₁.symm ▸ Or.inr (Or.inl rfl)
  let cellG₁ : Set π.S → Hypergraph α β := fun c =>
    if c = c₁ then A₁ ∪ A₃ else if c = c₂ then A₂ else π.cellGraph c
  let nodeV₁ : π.S → α := fun n => if n = n₀ then v else π.nodeVertex n
  have hcellG₁_c₁ : cellG₁ c₁ = A₁ ∪ A₃ := by simp [cellG₁]
  have hcellG₁_c₂ : cellG₁ c₂ = A₂ := by simp [cellG₁, hc₁_ne_c₂.symm]
  have hcellG₁_other : ∀ d ∈ π.Γ.C \ {c₀}, cellG₁ d = π.cellGraph d := fun d hd => by
    simp [cellG₁, hc₁_not_I₀ d hd, hc₂_not_I₀ d hd]
  have hnodeV₁_n₀ : nodeV₁ n₀ = v := by simp [nodeV₁]
  have hnodeV₁_other : ∀ n ∈ π.Γ.N, nodeV₁ n = π.nodeVertex n := fun n hn => by
    have hne : n ≠ n₀ := fun h => hn₀_not_N (h ▸ hn)
    simp [nodeV₁, hne]
  have hbd_N' : N' ∩ bd π.S = π.Γ.N ∩ bd π.S := by
    ext x
    simp only [N', mem_inter_iff, mem_insert_iff]
    exact ⟨fun ⟨h, hbd⟩ => ⟨h.resolve_left (fun hEq => hn₀_not_bd (hEq ▸ hbd)), hbd⟩,
      fun ⟨hxN, hbd⟩ => ⟨Or.inr hxN, hbd⟩⟩
  have hcellG₁_le : ∀ c ∈ Γ₁.C, cellG₁ c ≤ G := by
    intro c hc
    rw [hC₁] at hc
    rcases hc with rfl | rfl | hd
    · rw [hcellG₁_c₁]; exact hA₁₃_le.trans (π.cellGraph_le c₀ hc₀)
    · rw [hcellG₁_c₂]; exact hA₂_le.trans (π.cellGraph_le c₀ hc₀)
    · rw [hcellG₁_other c hd]; exact π.cellGraph_le c hd.1
  have hv_mem_A₁ : v ∈ A₁.vertexSet := by
    have : v ∈ (A₁ ∩ A₂).vertexSet := by rw [hV12]; rfl
    exact this.1
  have hv_mem_A₂ : v ∈ A₂.vertexSet := by
    have : v ∈ (A₁ ∩ A₂).vertexSet := by rw [hV12]; rfl
    exact this.2
  have hv_mem_A₃ : v ∈ A₃.vertexSet := by
    have : v ∈ (A₁ ∩ A₃).vertexSet := by rw [hV13]; rfl
    exact this.2
  have hp5_aux₁ : ∀ c ∈ Γ₁.C, ¬ (c ∩ bd π.S).Nonempty → ∀ w ∈ (cellG₁ c).vertexSet,
      (∃ d ∈ Γ₁.C, d ≠ c ∧ w ∈ (cellG₁ d).vertexSet) → w ∈ nodeV₁ '' (tilde c ∩ N') := by
    intro c hc hint w hwc ⟨d, hd, hne_dc, hwd⟩
    rw [hC₁] at hc hd
    rcases hc with rfl | rfl | hcI
    · rw [hcellG₁_c₁] at hwc
      rw [htc₁]
      rcases hd with rfl | rfl | hdI
      · exact (hne_dc rfl).elim
      · rw [hcellG₁_c₂] at hwd
        have hw_v : w = v := by
          have : w ∈ ((A₁ ∪ A₃) ∩ A₂).vertexSet := ⟨hwc, hwd⟩
          rwa [hV_13_2, mem_singleton_iff] at this
        subst hw_v
        exact ⟨n₀, ⟨Or.inl rfl, Or.inl rfl⟩, hnodeV₁_n₀⟩
      · rw [hcellG₁_other d hdI] at hwd
        obtain ⟨n, ⟨hn_tc₀, hn_dom⟩, hnw⟩ :=
          π.p5 c₀ hc₀ hint₀ w (hA₁₃_le.vertexSet_subset hwc) ⟨d, hdI.1, hdI.2, hwd⟩
        have hnN : n ∈ π.Γ.N := hdom ▸ hn_dom
        rw [htc₀] at hn_tc₀
        rcases hn_tc₀ with hEq | hEq | hEq
        · exact ⟨n, ⟨Or.inr (Or.inl hEq), Or.inr hnN⟩, (hnodeV₁_other n hnN).trans hnw⟩
        · exfalso
          have : π.nodeVertex n₂ ∈ ((A₁ ∪ A₃) ∩ A₂).vertexSet := ⟨hEq ▸ hnw ▸ hwc, hn₂_A₂⟩
          rw [hV_13_2, mem_singleton_iff] at this
          exact hv_ne_n₂ this.symm
        · exact ⟨n, ⟨Or.inr (Or.inr hEq), Or.inr hnN⟩, (hnodeV₁_other n hnN).trans hnw⟩
    · rw [hcellG₁_c₂] at hwc
      rw [htc₂]
      rcases hd with rfl | rfl | hdI
      · rw [hcellG₁_c₁] at hwd
        have hw_v : w = v := by
          have : w ∈ ((A₁ ∪ A₃) ∩ A₂).vertexSet := ⟨hwd, hwc⟩
          rwa [hV_13_2, mem_singleton_iff] at this
        subst hw_v
        exact ⟨n₀, ⟨Or.inl rfl, Or.inl rfl⟩, hnodeV₁_n₀⟩
      · exact (hne_dc rfl).elim
      · rw [hcellG₁_other d hdI] at hwd
        obtain ⟨n, ⟨hn_tc₀, hn_dom⟩, hnw⟩ :=
          π.p5 c₀ hc₀ hint₀ w (hA₂_le.vertexSet_subset hwc) ⟨d, hdI.1, hdI.2, hwd⟩
        have hnN : n ∈ π.Γ.N := hdom ▸ hn_dom
        rw [htc₀] at hn_tc₀
        rcases hn_tc₀ with hEq | hEq | hEq
        · exfalso
          have : π.nodeVertex n₁ ∈ (A₁ ∩ A₂).vertexSet := ⟨hn₁_A₁, hEq ▸ hnw ▸ hwc⟩
          rw [hV12, mem_singleton_iff] at this
          exact hv_ne_n₁ this.symm
        · exact ⟨n, ⟨Or.inr hEq, Or.inr hnN⟩, (hnodeV₁_other n hnN).trans hnw⟩
        · exfalso
          have : π.nodeVertex n₃ ∈ (A₂ ∩ A₃).vertexSet := ⟨hEq ▸ hnw ▸ hwc, hn₃_A₃⟩
          rw [hV23, mem_singleton_iff] at this
          exact hv_ne_n₃ this.symm
    · rw [hcellG₁_other c hcI] at hwc
      have hsub : π.nodeVertex '' (tilde c ∩ π.domγ) ⊆ nodeV₁ '' (tilde c ∩ N') := by
        rintro _ ⟨n, ⟨hn_tc, hn_dom⟩, rfl⟩
        have hnN : n ∈ π.Γ.N := hdom ▸ hn_dom
        exact ⟨n, ⟨hn_tc, Or.inr hnN⟩, hnodeV₁_other n hnN⟩
      apply hsub
      rcases hd with rfl | rfl | hdI
      · rw [hcellG₁_c₁] at hwd
        exact π.p5 c hcI.1 hint w hwc ⟨c₀, hc₀, Ne.symm hcI.2, hA₁₃_le.vertexSet_subset hwd⟩
      · rw [hcellG₁_c₂] at hwd
        exact π.p5 c hcI.1 hint w hwc ⟨c₀, hc₀, Ne.symm hcI.2, hA₂_le.vertexSet_subset hwd⟩
      · rw [hcellG₁_other d hdI] at hwd
        exact π.p5 c hcI.1 hint w hwc ⟨d, hdI.1, hne_dc, hwd⟩
  have hΘ_bd : ∀ Θ ∈ cuffs π.S, Θ ⊆ bd π.S := by
    rintro Θ ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hN'_Θ : ∀ Θ ∈ cuffs π.S, N' ∩ Θ = π.Γ.N ∩ Θ := by
    intro Θ hΘ
    ext x
    simp only [N', mem_inter_iff, mem_insert_iff]
    exact ⟨fun ⟨hx, hxΘ⟩ => ⟨hx.resolve_left (fun hEq => hn₀_not_bd (hEq ▸ hΘ_bd Θ hΘ hxΘ)), hxΘ⟩,
      fun ⟨hxN, hxΘ⟩ => ⟨Or.inr hxN, hxΘ⟩⟩
  let π₁ : Portrayal G :=
    { S := π.S
      top := π.top
      isSurface := π.isSurface
      connected := π.connected
      Γ := Γ₁
      cellGraph := cellG₁
      borderSet := π.borderSet
      domγ := N'
      nodeVertex := nodeV₁
      cellGraph_le := hcellG₁_le
      borderSet_subset := fun n hn => π.borderSet_subset n (hbd_N' ▸ hn)
      domγ_subset := Subset.rfl
      nodeVertex_mem := fun n hn => by
        rcases hn with rfl | hnN
        · rw [hnodeV₁_n₀]; exact (π.cellGraph_le c₀ hc₀).vertexSet_subset hv
        · rw [hnodeV₁_other n hnN]; exact π.nodeVertex_mem n (hdom ▸ hnN)
      nodeVertex_injOn := fun x hx y hy hEq => by
        rcases hx with rfl | hxN <;> rcases hy with rfl | hyN
        · rfl
        · rw [hnodeV₁_n₀, hnodeV₁_other y hyN] at hEq
          exact (hv_not_nodeVertex y hyN hEq).elim
        · rw [hnodeV₁_other x hxN, hnodeV₁_n₀] at hEq
          exact (hv_not_nodeVertex x hxN hEq.symm).elim
        · rw [hnodeV₁_other x hxN, hnodeV₁_other y hyN] at hEq
          exact π.nodeVertex_injOn (hdom ▸ hxN) (hdom ▸ hyN) hEq
      p1_vertex := fun w hw => by
        obtain ⟨c, hc, hwc⟩ := π.p1_vertex w hw
        by_cases hcc₀ : c = c₀
        · subst hcc₀
          have hwc_union : w ∈ (A₁ ∪ A₂ ∪ A₃).vertexSet := hA_union.symm ▸ hwc
          rcases hwc_union with (hw₁ | hw₂) | hw₃
          · exact ⟨c₁, hc₁_C₁, hcellG₁_c₁.symm ▸ Or.inl hw₁⟩
          · exact ⟨c₂, hc₂_C₁, hcellG₁_c₂.symm ▸ hw₂⟩
          · exact ⟨c₁, hc₁_C₁, hcellG₁_c₁.symm ▸ Or.inr hw₃⟩
        · exact ⟨c, hC₁.symm ▸ Or.inr (Or.inr ⟨hc, hcc₀⟩),
            (hcellG₁_other c ⟨hc, hcc₀⟩).symm ▸ hwc⟩
      p1_edge := fun e he => by
        obtain ⟨c, hc, hec⟩ := π.p1_edge e he
        by_cases hcc₀ : c = c₀
        · subst hcc₀
          have hec_union : e ∈ (A₁ ∪ A₂ ∪ A₃).edgeSet := hA_union.symm ▸ hec
          rcases hec_union with (he₁ | he₂) | he₃
          · exact ⟨c₁, hc₁_C₁, hcellG₁_c₁.symm ▸ Or.inl he₁⟩
          · exact ⟨c₂, hc₂_C₁, hcellG₁_c₂.symm ▸ he₂⟩
          · exact ⟨c₁, hc₁_C₁, hcellG₁_c₁.symm ▸ Or.inr he₃⟩
        · exact ⟨c, hC₁.symm ▸ Or.inr (Or.inr ⟨hc, hcc₀⟩),
            (hcellG₁_other c ⟨hc, hcc₀⟩).symm ▸ hec⟩
      p1_disjoint := fun d₁ hd₁ d₂ hd₂ hne => by
        rw [hC₁] at hd₁ hd₂
        rcases hd₁ with rfl | rfl | hd₁I <;> rcases hd₂ with rfl | rfl | hd₂I
        · exact (hne rfl).elim
        · rw [hcellG₁_c₁, hcellG₁_c₂]
          exact hsep_13_2.disjoint_edgeSet
        · rw [hcellG₁_c₁, hcellG₁_other d₂ hd₂I]
          exact (π.p1_disjoint c₀ hc₀ d₂ hd₂I.1 (Ne.symm hd₂I.2)).mono_left hA₁₃_le.edgeSet_subset
        · rw [hcellG₁_c₂, hcellG₁_c₁]
          exact hsep_13_2.disjoint_edgeSet.symm
        · exact (hne rfl).elim
        · rw [hcellG₁_c₂, hcellG₁_other d₂ hd₂I]
          exact (π.p1_disjoint c₀ hc₀ d₂ hd₂I.1 (Ne.symm hd₂I.2)).mono_left hA₂_le.edgeSet_subset
        · rw [hcellG₁_other d₁ hd₁I, hcellG₁_c₁]
          exact (π.p1_disjoint d₁ hd₁I.1 c₀ hc₀ hd₁I.2).mono_right hA₁₃_le.edgeSet_subset
        · rw [hcellG₁_other d₁ hd₁I, hcellG₁_c₂]
          exact (π.p1_disjoint d₁ hd₁I.1 c₀ hc₀ hd₁I.2).mono_right hA₂_le.edgeSet_subset
        · rw [hcellG₁_other d₁ hd₁I, hcellG₁_other d₂ hd₂I]
          exact π.p1_disjoint d₁ hd₁I.1 d₂ hd₂I.1 hne
      p2 := fun c hc n hn => by
        rw [hC₁] at hc
        rcases hc with rfl | rfl | hcI
        · rw [hcellG₁_c₁]
          have hntc₁ : n ∈ ({n₀, n₁, n₃} : Set π.S) := htc₁ ▸ hn.1
          rcases hntc₁ with hEq | hEq | hEq
          · rw [hEq, hnodeV₁_n₀]; exact Or.inl hv_mem_A₁
          · rw [hEq, hnodeV₁_other n₁ (π.Γ.tilde_subset_N hc₀ hn₁_tc)]; exact Or.inl hn₁_A₁
          · rw [hEq, hnodeV₁_other n₃ (π.Γ.tilde_subset_N hc₀ hn₃_tc)]; exact Or.inr hn₃_A₃
        · rw [hcellG₁_c₂]
          have hntc₂ : n ∈ ({n₀, n₂} : Set π.S) := htc₂ ▸ hn.1
          rcases hntc₂ with hEq | hEq
          · rw [hEq, hnodeV₁_n₀]; exact hv_mem_A₂
          · rw [hEq, hnodeV₁_other n₂ (π.Γ.tilde_subset_N hc₀ hn₂_tc)]; exact hn₂_A₂
        · rw [hcellG₁_other c hcI]
          have hnN : n ∈ π.Γ.N := π.Γ.tilde_subset_N hcI.1 hn.1
          rw [hnodeV₁_other n hnN]
          exact π.p2 c hcI.1 n ⟨hn.1, hdom ▸ hnN⟩
      p3_notMem := fun n hn => by
        have hn' : n ∈ π.Γ.N ∩ bd π.S := hbd_N' ▸ hn
        rw [hnodeV₁_other n hn'.1]
        exact π.p3_notMem n ⟨hdom ▸ hn'.1, hn'.2⟩
      p3_subset := fun c hc hbd n hn => by
        rw [hC₁] at hc
        rcases hc with rfl | rfl | hcI
        · exact (hint₁ hbd).elim
        · exact (hint₂ hbd).elim
        · rw [hcellG₁_other c hcI]
          exact π.p3_subset c hcI.1 hbd n hn
      p4_disjoint := fun Θ₁ hΘ₁ Θ₂ hΘ₂ hne m₁ hm₁ m₂ hm₂ =>
        π.p4_disjoint Θ₁ hΘ₁ Θ₂ hΘ₂ hne m₁ (hN'_Θ Θ₁ hΘ₁ ▸ hm₁) m₂ (hN'_Θ Θ₂ hΘ₂ ▸ hm₂)
      p4_notMem := fun Θ hΘ m₁ hm₁ m₂ hm₂ hnot => by
        have hm₁' : m₁ ∈ π.Γ.N ∩ Θ := hN'_Θ Θ hΘ ▸ hm₁
        rcases hm₂ with hEq | hm₂N
        · rw [hEq, hnodeV₁_n₀]
          exact hv_not_borderSet m₁ ⟨hm₁'.1, hΘ_bd Θ hΘ hm₁'.2⟩
        · rw [hnodeV₁_other m₂ hm₂N]
          exact π.p4_notMem Θ hΘ m₁ hm₁' m₂ (hdom ▸ hm₂N) hnot
      p5 := hp5_aux₁
      p6 := fun c hc hbd w hwc ⟨d, hd, hne_dc, hwd⟩ => by
        rw [hC₁] at hc hd
        rcases hc with rfl | rfl | hcI
        · exact (hint₁ hbd).elim
        · exact (hint₂ hbd).elim
        · rw [hcellG₁_other c hcI] at hwc
          have hw_bp : ∃ n ∈ tilde c, w ∈ π.borderSet n ∨ (n ∈ π.domγ ∧ w = π.nodeVertex n) := by
            rcases hd with rfl | rfl | hdI
            · rw [hcellG₁_c₁] at hwd
              exact π.p6 c hcI.1 hbd w hwc ⟨c₀, hc₀, Ne.symm hcI.2, hA₁₃_le.vertexSet_subset hwd⟩
            · rw [hcellG₁_c₂] at hwd
              exact π.p6 c hcI.1 hbd w hwc ⟨c₀, hc₀, Ne.symm hcI.2, hA₂_le.vertexSet_subset hwd⟩
            · rw [hcellG₁_other d hdI] at hwd
              exact π.p6 c hcI.1 hbd w hwc ⟨d, hdI.1, hne_dc, hwd⟩
          rcases hw_bp with ⟨n, hn_tc, hwn | ⟨hn_dom, hwn⟩⟩
          · exact ⟨n, hn_tc, Or.inl hwn⟩
          · have hnN : n ∈ π.Γ.N := hdom ▸ hn_dom
            exact ⟨n, hn_tc, Or.inr ⟨Or.inr hnN, hwn.trans (hnodeV₁_other n hnN).symm⟩⟩
      p7 := fun Θ hΘ m₁ hm₁ m₂ hm₂ m₃ hm₃ m₄ hm₄ hord w hw₁ hw₃ => by
        have hm₁' : m₁ ∈ π.Γ.N ∩ Θ := hN'_Θ Θ hΘ ▸ hm₁
        have hm₂' : m₂ ∈ π.Γ.N ∩ Θ := hN'_Θ Θ hΘ ▸ hm₂
        have hm₃' : m₃ ∈ π.Γ.N ∩ Θ := hN'_Θ Θ hΘ ▸ hm₃
        have hm₄' : m₄ ∈ π.Γ.N ∩ Θ := hN'_Θ Θ hΘ ▸ hm₄
        have hbp_iff : ∀ m ∈ π.Γ.N ∩ Θ,
            (w ∈ π.borderSet m ∨ (m ∈ N' ∧ w = nodeV₁ m)) ↔
            (w ∈ π.borderSet m ∨ (m ∈ π.domγ ∧ w = π.nodeVertex m)) := by
          rintro m ⟨hmN, _⟩
          have hmN' : m ∈ N' := Or.inr hmN
          have hmdom : m ∈ π.domγ := hdom ▸ hmN
          simp [hmN', hmdom, hnodeV₁_other m hmN]
        have hw₁' := (hbp_iff m₁ hm₁').mp hw₁
        have hw₃' := (hbp_iff m₃ hm₃').mp hw₃
        rcases π.p7 Θ hΘ m₁ hm₁' m₂ hm₂' m₃ hm₃' m₄ hm₄' hord w hw₁' hw₃' with hw₂' | hw₄'
        · exact Or.inl ((hbp_iff m₂ hm₂').mpr hw₂')
        · exact Or.inr ((hbp_iff m₄ hm₄').mpr hw₄') }
  have hπ₁_central : π₁.IsCentral 𝒯 := by
    intro c hc
    change IsSmallWrt 𝒯 (cellG₁ c)
    have hcases : c ∈ insert c₁ (insert c₂ (π.Γ.C \ {c₀})) := hC₁ ▸ hc
    rcases hcases with rfl | rfl | hcI
    · have hatt_sub : attachments G (cellG₁ c₁) ⊆ nodeV₁ '' (tilde c₁ ∩ N') := by
        rintro w ⟨hwc₁, e, ⟨heG, he_not⟩, hinc⟩
        obtain ⟨d, hd, hed⟩ := π₁.p1_edge e heG
        have hd_ne : d ≠ c₁ := fun h => he_not (h ▸ hed)
        have hwd : w ∈ (cellG₁ d).vertexSet := by
          have hends := (π₁.cellGraph_le d hd).ends_eq e hed
          exact (cellG₁ d).vertex_mem_of_inc
              (by change w ∈ (cellG₁ d).ends e; rw [← hends]; exact hinc)
        exact hp5_aux₁ c₁ hc₁_C₁ hint₁ w hwc₁ ⟨d, hd, hd_ne, hwd⟩
      have hfin_tc₁ : (tilde c₁).Finite := Γ₁.finite_tilde_cell hc₁_C₁
      have hfin_dom : (tilde c₁ ∩ N').Finite := hfin_tc₁.inter_of_left _
      have hatt_lt : (attachments G (cellG₁ c₁)).ncard < θ := by
        have h1 := ncard_le_ncard hatt_sub (hfin_dom.image nodeV₁)
        have h2 := ncard_image_le (f := nodeV₁) hfin_dom
        have h3 := ncard_le_ncard (inter_subset_left : tilde c₁ ∩ N' ⊆ tilde c₁) hfin_tc₁
        have h4 := Γ₁.ncard_tilde_cell_le hc₁_C₁
        omega
      exact IsSmallWrt.mono h𝒯 (htrue.1 c₀ hc₀) (hcellG₁_c₁ ▸ hA₁₃_le) hatt_lt
    · have hatt_sub : attachments G (cellG₁ c₂) ⊆ nodeV₁ '' (tilde c₂ ∩ N') := by
        rintro w ⟨hwc₂, e, ⟨heG, he_not⟩, hinc⟩
        obtain ⟨d, hd, hed⟩ := π₁.p1_edge e heG
        have hd_ne : d ≠ c₂ := fun h => he_not (h ▸ hed)
        have hwd : w ∈ (cellG₁ d).vertexSet := by
          have hends := (π₁.cellGraph_le d hd).ends_eq e hed
          exact (cellG₁ d).vertex_mem_of_inc
              (by change w ∈ (cellG₁ d).ends e; rw [← hends]; exact hinc)
        exact hp5_aux₁ c₂ hc₂_C₁ hint₂ w hwc₂ ⟨d, hd, hd_ne, hwd⟩
      have hfin_tc₂ : (tilde c₂).Finite := Γ₁.finite_tilde_cell hc₂_C₁
      have hfin_dom : (tilde c₂ ∩ N').Finite := hfin_tc₂.inter_of_left _
      have hatt_lt : (attachments G (cellG₁ c₂)).ncard < θ := by
        have h1 := ncard_le_ncard hatt_sub (hfin_dom.image nodeV₁)
        have h2 := ncard_image_le (f := nodeV₁) hfin_dom
        have h3 := ncard_le_ncard (inter_subset_left : tilde c₂ ∩ N' ⊆ tilde c₂) hfin_tc₂
        have h4 := Γ₁.ncard_tilde_cell_le hc₂_C₁
        omega
      exact IsSmallWrt.mono h𝒯 (htrue.1 c₀ hc₀) (hcellG₁_c₂ ▸ hA₂_le) hatt_lt
    · rw [hcellG₁_other c hcI]
      exact htrue.1 c hcI.1
  have hπ₁_warpAt : ∀ Θ ∈ cuffs π.S, π₁.warpAt Θ = π.warpAt Θ := by
    intro Θ hΘ
    have hcw_eq : ∀ c ∈ π.Γ.C \ {c₀}, (c ∩ Θ).Nonempty → π₁.cellWarp c = π.cellWarp c := by
      intro c hcI _
      change sInf {q | π₁.CellWarpLE c q} = sInf {q | π.CellWarpLE c q}
      congr 1; ext q
      have hbp_eq : ∀ n ∈ tilde c, π₁.borderPlus n = π.borderPlus n := by
        intro n hn_tc
        have hnN : n ∈ π.Γ.N := π.Γ.tilde_subset_N hcI.1 hn_tc
        have hnN' : n ∈ N' := Or.inr hnN
        have hndom : n ∈ π.domγ := hdom ▸ hnN
        ext w
        simp [Portrayal.borderPlus, π₁, hnN', hndom, hnodeV₁_other n hnN]
      have hnv_eq : ∀ n ∈ tilde c, nodeV₁ n = π.nodeVertex n :=
        fun n hn_tc => hnodeV₁_other n (π.Γ.tilde_subset_N hcI.1 hn_tc)
      constructor <;> intro h n₁' hn₁' n₂' hn₂' hne'
      · have h' := h n₁' hn₁' n₂' hn₂' hne'
        rw [hbp_eq n₁' hn₁', hbp_eq n₂' hn₂'] at h'
        refine ⟨h'.1, h'.2.1, fun h1 h2 => ?_⟩
        have hLP : Portrayal.LinkagePairs (cellG₁ c).skeleton (π.borderPlus n₁') (π.borderPlus n₂')
            (q + 1) (nodeV₁ n₁') (nodeV₁ n₂') := h'.2.2 h1 h2
        rw [hcellG₁_other c hcI, hnv_eq n₁' hn₁', hnv_eq n₂' hn₂'] at hLP
        exact hLP
      · have h' := h n₁' hn₁' n₂' hn₂' hne'
        rw [hbp_eq n₁' hn₁', hbp_eq n₂' hn₂']
        refine ⟨h'.1, h'.2.1, fun h1 h2 => ?_⟩
        have hLP := h'.2.2 h1 h2
        change Portrayal.LinkagePairs (cellG₁ c).skeleton (π.borderPlus n₁') (π.borderPlus n₂')
          (q + 1) (nodeV₁ n₁') (nodeV₁ n₂')
        rw [hcellG₁_other c hcI, hnv_eq n₁' hn₁', hnv_eq n₂' hn₂']
        exact hLP
    change sSup {p | ∃ c ∈ Γ₁.C, (c ∩ Θ).Nonempty ∧ p = π₁.cellWarp c} =
      sSup {p | ∃ c ∈ π.Γ.C, (c ∩ Θ).Nonempty ∧ p = π.cellWarp c}
    congr 1; ext q
    constructor
    · rintro ⟨c, hc', hcΘ, rfl⟩
      have hbd_c : (c ∩ bd π.S).Nonempty := hcΘ.mono (inter_subset_inter_right _ (hΘ_bd Θ hΘ))
      rw [hC₁] at hc'
      rcases hc' with rfl | rfl | hcI
      · exact (hint₁ hbd_c).elim
      · exact (hint₂ hbd_c).elim
      · exact ⟨c, hcI.1, hcΘ, hcw_eq c hcI hcΘ⟩
    · rintro ⟨c, hc_C, hcΘ, rfl⟩
      have hbd_c : (c ∩ bd π.S).Nonempty := hcΘ.mono (inter_subset_inter_right _ (hΘ_bd Θ hΘ))
      have hcc₀ : c ≠ c₀ := fun h => hint₀ (h ▸ hbd_c)
      exact ⟨c, hC₁.symm ▸ Or.inr (Or.inr ⟨hc_C, hcc₀⟩), hcΘ, (hcw_eq c ⟨hc_C, hcc₀⟩ hcΘ).symm⟩
  have htc₁_card : (tilde c₁).ncard = 3 := by
    rw [show tilde c₁ = Δ₁ ∩ N' from tilde_diff_eq_of_isClosedDisc_finite hΔ₁_disc hN'_fin,
        hΔ₁_card]
  have htc₂_card : (tilde c₂).ncard = 2 := by
    rw [show tilde c₂ = Δ₂ ∩ N' from tilde_diff_eq_of_isClosedDisc_finite hΔ₂_disc hN'_fin,
        hΔ₂_card]
  have hπ₁_truth0 : π₁.truth 0 = π.truth 0 := by
    let S₀ : Set (Set π.S) := {c ∈ π.Γ.C \ {c₀} | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3}
    have hS₀_fin : S₀.Finite := π.Γ.finite_cells.subset fun _ hd => hd.1.1
    have h1 : {c ∈ Γ₁.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3} = insert c₁ S₀ := by
      rw [hC₁]
      ext d
      simp only [S₀, mem_sep_iff, mem_insert_iff]
      constructor
      · rintro ⟨rfl | rfl | hdI, hint_d, hcard_d⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr ⟨hdI, hint_d, hcard_d⟩
      · rintro (rfl | ⟨hdI, hint_d, hcard_d⟩)
        · exact ⟨Or.inl rfl, hint₁, htc₁_card⟩
        · exact ⟨Or.inr (Or.inr hdI), hint_d, hcard_d⟩
    have h2 : {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3} = insert c₀ S₀ := by
      ext d
      simp only [S₀, mem_sep_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨hd, hint_d, hcard_d⟩
        by_cases h : d = c₀
        · exact Or.inl h
        · exact Or.inr ⟨⟨hd, h⟩, hint_d, hcard_d⟩
      · rintro (rfl | ⟨⟨hd, _⟩, hint_d, hcard_d⟩)
        · exact ⟨hc₀, hint₀, hcard3⟩
        · exact ⟨hd, hint_d, hcard_d⟩
    have hc₁_not_S₀ : c₁ ∉ S₀ := fun h => hc₁_not_I₀ c₁ h.1 rfl
    have hc₀_not_S₀ : c₀ ∉ S₀ := fun h => h.1.2 rfl
    simp only [Portrayal.truth, Fin.val_zero, Nat.sub_zero, Nat.zero_lt_succ, ↓reduceIte]
    change {c ∈ Γ₁.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3}.ncard =
      {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3}.ncard
    rw [h1, h2, ncard_insert_of_notMem hc₁_not_S₀ hS₀_fin,
        ncard_insert_of_notMem hc₀_not_S₀ hS₀_fin]
  have hn₁_tc₁ : n₁ ∈ tilde c₁ := htc₁ ▸ Or.inr (Or.inl rfl)
  have hn₃_tc₁ : n₃ ∈ tilde c₁ := htc₁ ▸ Or.inr (Or.inr rfl)
  have hA₁_le₁ : A₁ ≤ π₁.cellGraph c₁ := by
    change A₁ ≤ cellG₁ c₁
    rw [hcellG₁_c₁]
    refine ⟨subset_union_left, subset_union_left, fun e he => ?_⟩
    ext x
    exact ⟨fun hx => hx.elim id (fun hx₃ =>
        (hA₁_le.ends_eq e he ▸ (hA₃_le.ends_eq e (A₃.edge_mem_of_inc hx₃)).symm ▸ hx₃)),
      fun hx => Or.inl hx⟩
  have hA₃_le₁ : A₃ ≤ π₁.cellGraph c₁ := by
    change A₃ ≤ cellG₁ c₁
    rw [hcellG₁_c₁]
    refine ⟨subset_union_right, subset_union_right, fun e he => ?_⟩
    ext x
    exact ⟨fun hx => hx.elim (fun hx₁ =>
        (hA₃_le.ends_eq e he ▸ (hA₁_le.ends_eq e (A₁.edge_mem_of_inc hx₁)).symm ▸ hx₁)) id,
      fun hx => Or.inr hx⟩
  have hA₁₃_union_V : A₁.vertexSet ∪ A₃.vertexSet = (π₁.cellGraph c₁).vertexSet := by
    change A₁.vertexSet ∪ A₃.vertexSet = (cellG₁ c₁).vertexSet
    rw [hcellG₁_c₁]; rfl
  have hA₁₃_union_E : A₁.edgeSet ∪ A₃.edgeSet = (π₁.cellGraph c₁).edgeSet := by
    change A₁.edgeSet ∪ A₃.edgeSet = (cellG₁ c₁).edgeSet
    rw [hcellG₁_c₁]; rfl
  have hA₁₃_disj_E : Disjoint A₁.edgeSet A₃.edgeSet :=
    Set.disjoint_iff_inter_eq_empty.mpr hE13
  have hA₁_tc₁ : ∀ n ∈ tilde c₁ \ {n₃}, π₁.nodeVertex n ∈ A₁.vertexSet := by
    rw [htc₁]
    rintro n ⟨hEq | hEq | hEq, hnot⟩
    · change nodeV₁ n ∈ A₁.vertexSet; rw [hEq, hnodeV₁_n₀]; exact hv_mem_A₁
    · change nodeV₁ n ∈ A₁.vertexSet
      rw [hEq, hnodeV₁_other n₁ (π.Γ.tilde_subset_N hc₀ hn₁_tc)]; exact hn₁_A₁
    · exact (hnot hEq).elim
  have hA₃_tc₁ : ∀ n ∈ tilde c₁ \ {n₁}, π₁.nodeVertex n ∈ A₃.vertexSet := by
    rw [htc₁]
    rintro n ⟨hEq | hEq | hEq, hnot⟩
    · change nodeV₁ n ∈ A₃.vertexSet; rw [hEq, hnodeV₁_n₀]; exact hv_mem_A₃
    · exact (hnot hEq).elim
    · change nodeV₁ n ∈ A₃.vertexSet
      rw [hEq, hnodeV₁_other n₃ (π.Γ.tilde_subset_N hc₀ hn₃_tc)]; exact hn₃_A₃
  have hA₁_not_n₃ : π₁.nodeVertex n₃ ∉ A₁.vertexSet := by
    change nodeV₁ n₃ ∉ A₁.vertexSet
    rw [hnodeV₁_other n₃ (π.Γ.tilde_subset_N hc₀ hn₃_tc)]
    intro hmem
    have : π.nodeVertex n₃ ∈ (A₁ ∩ A₃).vertexSet := ⟨hmem, hn₃_A₃⟩
    rw [hV13, mem_singleton_iff] at this
    exact hv_ne_n₃ this.symm
  have hA₃_not_n₁ : π₁.nodeVertex n₁ ∉ A₃.vertexSet := by
    change nodeV₁ n₁ ∉ A₃.vertexSet
    rw [hnodeV₁_other n₁ (π.Γ.tilde_subset_N hc₀ hn₁_tc)]
    intro hmem
    have : π.nodeVertex n₁ ∈ (A₁ ∩ A₃).vertexSet := ⟨hn₁_A₁, hmem⟩
    rw [hV13, mem_singleton_iff] at this
    exact hv_ne_n₁ this.symm
  have hA₁₃_inter_V : A₁.vertexSet ∩ A₃.vertexSet ⊆ π₁.nodeVertex '' (tilde c₁ \ {n₁, n₃}) := by
    intro w hw
    have hw_v : w = v := by
      have : w ∈ (A₁ ∩ A₃).vertexSet := hw
      rwa [hV13, mem_singleton_iff] at this
    subst hw_v
    refine ⟨n₀, ⟨htc₁ ▸ Or.inl rfl, ?_⟩, hnodeV₁_n₀⟩
    rintro (hEq | hEq)
    · exact hn₀_ne_n₁ hEq
    · exact hn₀_ne_n₃ hEq
  obtain ⟨π', hπ'_central, _, _, hπ'_3⟩ :=
    exists_truer_of_splitInternalCell h𝒯 (by omega) π₁ hπ₁_central rfl hc₁_C₁ hint₁
      (by omega) hn₁_tc₁ hn₃_tc₁ h13 hA₁_le₁ hA₃_le₁ hA₁₃_union_V hA₁₃_union_E hA₁₃_disj_E
      hA₁_tc₁ hA₃_tc₁ hA₁_not_n₃ hA₃_not_n₁ hA₁₃_inter_V
  have hπ'_truer : π'.IsTruer π := by
    refine ⟨0, fun i hi => (Nat.not_lt_zero i.val hi).elim, ?_⟩
    exact (hπ'_3 htc₁_card).1.trans_eq hπ₁_truth0
  have hπ'_res : π'.Resembles π := (hπ'_3 htc₁_card).2 π.warpAt hπ₁_warpAt
  exact htrue.2.2 π' hπ'_central hπ'_truer hπ'_res

end PaperLib.GraphMinor.GM17
