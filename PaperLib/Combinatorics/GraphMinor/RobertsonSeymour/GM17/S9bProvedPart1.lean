/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S6Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S7Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9Proved

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ArcDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PasteCuff
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.MarkCross
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ReplaceDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CutArcPaint
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.IndentMain

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionBoundary

/-!
# Graph Minors XVII: proved deductions of Section9b

The portrayal deductions use the existing painting proofs. The definitions and
independent geometric lemmas are imported from `Section9b`.
-/

public section

namespace PaperLib.GraphMinor.GM17

open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph

universe u v

local notation "𝕀" => unitInterval

theorem indentedBorderPainting_props
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {Θ c₀ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Θ : (c₀ ∩ Θ).Nonempty)
    {n₁ n₂ : π.S} (hne : n₁ ≠ n₂) (htc₀ : tilde c₀ = {n₁, n₂}) :
    ((¬ ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ tilde c₀ ⊆ tilde c) →
      ∃ n₀ ∈ π.Γ.N \ bd π.S, ∃ Γ' : Painting π.S,
        IsIndentedBorderPainting π.Γ Θ c₀ n₁ n₂ n₀ {c₀} Γ') ∧
    (∀ c₃ ∈ π.Γ.C, ¬ (c₃ ∩ bd π.S).Nonempty → ∀ n₃ ∈ π.Γ.N \ bd π.S,
      tilde c₃ = {n₁, n₂, n₃} →
      ∃ Γ' : Painting π.S, IsIndentedBorderPainting π.Γ Θ c₀ n₁ n₂ n₃ {c₀, c₃} Γ') := by
  have : ConnectedSpace π.S := π.connected
  have hN_ge6 : 6 ≤ π.Γ.N.ncard := by
    have hge := (π.sub_two_mul_warp_le_ncard_domγ h𝒯 htrue.1 hwarp).2
    omega
  have h81 : ∀ r ∈ π.Γ.regions, IsOpenDisc r :=
    fun r hr => theorem_8_1_proof
      h𝒯 π htrue hred hwarp hθ hr
  obtain ⟨h82_1, h82_2, _⟩ :=
    theorem_8_2_proof
      h𝒯 π htrue hred hwarp hθ
  have h83 := fun (F : Set π.S) hL hnorm hFbd hcard =>
    theorem_8_3_proof h𝒯 π htrue hred hwarp hθ (F := F) hL hnorm hFbd hcard
  have h88 := fun (c₁ : Set π.S) hc₁ (c₂ : Set π.S) hc₂ hne_c hsub =>
    theorem_8_8_proof
      h𝒯 π htrue hred hwarp hθ (c₁ := c₁) (c₂ := c₂) hc₁ hc₂ hne_c hsub
  exact PaperLib.GraphMinor.GM17.indentedBorderPainting π.S π.isSurface π.Γ hN_ge6 h81 h82_1 h82_2
      h83 h88 Θ hΘ c₀ hc₀ hc₀_Θ n₁ n₂ hne htc₀

/-- **Graph Minors XVII, (9.3)** (page 184):
"Let $c_0$ be a cell bordering a cuff $\Theta$ with $\tilde{c}_0 = \{n_1, n_2\}$, and let
$\pi$ have warp $q$ at $\Theta$. Suppose that there is no internal cell $c$ with
$\tilde{c}_0 \subseteq \tilde{c}$. Then there are $q + 1$ mutually vertex-disjoint paths of
$\alpha(c_0)$ from $\beta(n_1 +)$ to $\beta(n_2 +)$, and in particular $|\beta(n_i)| = q$
$(i = 1, 2)$." -/
theorem theorem_9_3_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {Θ c₀ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc₀ : c₀ ∈ π.Γ.C) (hc₀_Θ : (c₀ ∩ Θ).Nonempty)
    {n₁ n₂ : π.S} (hn₁_tc : n₁ ∈ tilde c₀) (hn₂_tc : n₂ ∈ tilde c₀) (hne : n₁ ≠ n₂)
    (hno_int : ¬ ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ tilde c₀ ⊆ tilde c) :
    HasDisjointPaths (π.cellGraph c₀).skeleton (π.borderPlus n₁) (π.borderPlus n₂)
      (π.warpAt Θ + 1) ∧
    (π.borderSet n₁).ncard = π.warpAt Θ ∧
    (π.borderSet n₂).ncard = π.warpAt Θ := by
  have : T2Space π.S := π.isSurface.2.1
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  obtain ⟨_, _, hnode_cell⟩ :=
    theorem_8_2_proof
      h𝒯 π htrue hred hwarp hθ
  have hsub_cuff₀ := π.Γ.border_cell_subset_cuff hc₀ hΘ hc₀_Θ
  have hbd₀ : (c₀ ∩ bd π.S).Nonempty := hsub_cuff₀.2.1 ▸ hc₀_Θ
  obtain ⟨u₀, v₀, huv_ne, htc₀_uv, _, _, _, _⟩ := π.Γ.border_cell_exists_ends hc₀ hbd₀
  have htc₀ : tilde c₀ = {n₁, n₂} := by
    refine (eq_of_subset_of_ncard_le ?_ ?_ (π.Γ.finite_tilde_cell hc₀)).symm
    · rintro x (rfl | rfl) <;> assumption
    · rw [htc₀_uv, ncard_pair huv_ne, ncard_pair hne]
  have hn₁_Θ : n₁ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₁_tc
  have hn₂_Θ : n₂ ∈ π.Γ.N ∩ Θ := hsub_cuff₀.2.2.2.1 hn₂_tc
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁_Θ.1, hΘ_bd hn₁_Θ.2⟩
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂_Θ.1, hΘ_bd hn₂_Θ.2⟩
  have hbp₁_sub : π.borderPlus n₁ ⊆ (π.cellGraph c₀).vertexSet :=
    π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₁_tc
  have hbp₂_sub : π.borderPlus n₂ ⊆ (π.cellGraph c₀).vertexSet :=
    π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₂_tc
  have hcw₀ : π.CellWarpLE c₀ (π.warpAt Θ) :=
    (π.cellWarp_le_iff hc₀ hbd₀).mp (π.cellWarp_le_warpAt hc₀ hc₀_Θ)
  obtain ⟨hbs₁_le, hbs₂_le, _⟩ := hcw₀ n₁ hn₁_tc n₂ hn₂_tc hne
  have hpaths : HasDisjointPaths (π.cellGraph c₀).skeleton (π.borderPlus n₁) (π.borderPlus n₂)
      (π.warpAt Θ + 1) := by
    rw [← PaperLib.GraphMinor.menger (π.cellGraph c₀) (π.borderPlus n₁)
        (π.borderPlus n₂) hbp₁_sub hbp₂_sub
      (π.warpAt Θ + 1)]
    intro A₁ A₂ hsep hbp₁ hbp₂
    by_contra hlt
    push Not at hlt
    have hsep_le : (A₁.vertexSet ∩ A₂.vertexSet).ncard ≤ π.warpAt Θ :=
      Nat.lt_succ_iff.mp hlt
    obtain ⟨n₀, hn₀, Γ', hind⟩ :=
      (indentedBorderPainting_props h𝒯 π htrue hred hwarp hθ
        hΘ hc₀ hc₀_Θ hne htc₀).1 hno_int
    obtain ⟨c_star, hc_star, hn₀_tc_star⟩ := hnode_cell n₀ hn₀.1
    have hn₀_in_c_star : π.nodeVertex n₀ ∈ (π.cellGraph c_star).vertexSet :=
      π.p2 c_star hc_star n₀ ⟨hn₀_tc_star, hdom ▸ hn₀.1⟩
    have hn₀_in_G : π.nodeVertex n₀ ∈ G.vertexSet :=
      (π.cellGraph_le c_star hc_star).vertexSet_subset hn₀_in_c_star
    have hn₀_not_c₀ : π.nodeVertex n₀ ∉ (π.cellGraph c₀).vertexSet := by
      rw [internal_nodeVertex_mem_cellGraph_iff π hdom hnode_cell hn₀ hc₀, htc₀]
      rintro (rfl | rfl)
      · exact hn₀.2 hn₁_bd.2
      · exact hn₀.2 hn₂_bd.2
    let A₁' := addVertexSubhypergraph A₁ (π.nodeVertex n₀)
    let A₂' := addVertexSubhypergraph A₂ (π.nodeVertex n₀)
    have hA₁_le_G : A₁ ≤ G := hsep.left_le.trans (π.cellGraph_le c₀ hc₀)
    have hA₂_le_G : A₂ ≤ G := hsep.right_le.trans (π.cellGraph_le c₀ hc₀)
    have hA₁'_le : A₁' ≤ G := addVertexSubhypergraph_le hA₁_le_G hn₀_in_G
    have hA₂'_le : A₂' ≤ G := addVertexSubhypergraph_le hA₂_le_G hn₀_in_G
    have hcells_c₀_V : (π.cellsUnion {c₀}).vertexSet = (π.cellGraph c₀).vertexSet := by
      ext x
      simp only [Portrayal.cellsUnion, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun ⟨c, ⟨hcEq, _⟩, hx⟩ => hcEq ▸ hx, fun hx => ⟨c₀, ⟨rfl, hc₀⟩, hx⟩⟩
    have hcells_c₀_E : (π.cellsUnion {c₀}).edgeSet = (π.cellGraph c₀).edgeSet := by
      ext e
      simp only [Portrayal.cellsUnion, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun ⟨c, ⟨hcEq, _⟩, he⟩ => hcEq ▸ he, fun he => ⟨c₀, ⟨rfl, hc₀⟩, he⟩⟩
    have hV_union : (π.cellsUnion {c₀}).vertexSet ⊆ A₁'.vertexSet ∪ A₂'.vertexSet := by
      rw [hcells_c₀_V, ← hsep.vertexSet_union]
      rintro x (hx₁ | hx₂)
      · exact Or.inl (Or.inl hx₁)
      · exact Or.inr (Or.inl hx₂)
    have hV_sub : A₁'.vertexSet ∪ A₂'.vertexSet ⊆
        (π.cellsUnion {c₀}).vertexSet ∪ {π.nodeVertex n₀} := by
      rw [hcells_c₀_V]
      rintro x ((hx₁ | rfl) | (hx₂ | rfl))
      · exact Or.inl (hsep.left_le.vertexSet_subset hx₁)
      · exact Or.inr rfl
      · exact Or.inl (hsep.right_le.vertexSet_subset hx₂)
      · exact Or.inr rfl
    have hE_union : A₁'.edgeSet ∪ A₂'.edgeSet = (π.cellsUnion {c₀}).edgeSet := by
      rw [hcells_c₀_E]
      exact hsep.edgeSet_union
    have hE_disj : Disjoint A₁'.edgeSet A₂'.edgeSet :=
      Set.disjoint_iff_inter_eq_empty.mpr hsep.edgeSet_inter_eq
    have hbp₁' : π.borderPlus n₁ ⊆ A₁'.vertexSet := fun x hx => Or.inl (hbp₁ hx)
    have hbp₂' : π.borderPlus n₂ ⊆ A₂'.vertexSet := fun x hx => Or.inl (hbp₂ hx)
    have hn₀_mem_inter : π.nodeVertex n₀ ∈ A₁'.vertexSet ∩ A₂'.vertexSet :=
      ⟨Or.inr rfl, Or.inr rfl⟩
    have hinter_sdiff : (A₁'.vertexSet ∩ A₂'.vertexSet) \ {π.nodeVertex n₀} =
        A₁.vertexSet ∩ A₂.vertexSet := by
      ext x
      simp only [A₁', A₂', addVertexSubhypergraph, mem_sdiff, mem_inter_iff, mem_union,
        mem_singleton_iff]
      constructor
      · rintro ⟨⟨hx₁ | hEq₁, hx₂ | hEq₂⟩, hne₀⟩
        · exact ⟨hx₁, hx₂⟩
        · exact (hne₀ hEq₂).elim
        · exact (hne₀ hEq₁).elim
        · exact (hne₀ hEq₁).elim
      · rintro ⟨hx₁, hx₂⟩
        exact ⟨⟨Or.inl hx₁, Or.inl hx₂⟩, fun hEq => hn₀_not_c₀
            (hEq ▸ hsep.left_le.vertexSet_subset hx₁)⟩
    have hbs_sub : (A₁'.vertexSet ∩ A₂'.vertexSet) \ {π.nodeVertex n₀} ⊆
        (π.cellGraph c₀).vertexSet := by
      rw [hinter_sdiff]
      exact inter_subset_left.trans hsep.left_le.vertexSet_subset
    have hbs_star_le : ((A₁'.vertexSet ∩ A₂'.vertexSet) \ {π.nodeVertex n₀}).ncard ≤
        π.warpAt Θ := by
      rw [hinter_sdiff]
      exact hsep_le
    have hsmall_aux : ∀ A : Hypergraph α β, A ≤ π.cellGraph c₀ →
        (∀ x ∈ A.vertexSet, (∃ e ∈ (π.cellGraph c₀).edgeSet \ A.edgeSet,
          (π.cellGraph c₀).Inc e x) → x ∈ A₁.vertexSet ∩ A₂.vertexSet) →
        ∃ B, (addVertexSubhypergraph A (π.nodeVertex n₀), B) ∈ 𝒯 := by
      intro A hA_le hA_sep
      let A' := addVertexSubhypergraph A (π.nodeVertex n₀)
      have hle_union : A' ≤ π.cellGraph c₀ ∪ π.cellGraph c_star := by
        refine ⟨?_, hA_le.edgeSet_subset.trans subset_union_left, fun e he => ?_⟩
        · rintro x (hxA | rfl)
          · exact Or.inl (hA_le.vertexSet_subset hxA)
          · exact Or.inr hn₀_in_c_star
        · ext x
          change (π.cellGraph c₀).Inc e x ∨ (π.cellGraph c_star).Inc e x ↔ A.Inc e x
          have he₀ : e ∈ (π.cellGraph c₀).edgeSet := hA_le.edgeSet_subset he
          have hinc₀ : (π.cellGraph c₀).Inc e x ↔ A.Inc e x := by
            have := congrArg (x ∈ ·) (hA_le.ends_eq e he)
            exact this.to_iff
          refine ⟨fun h => h.elim hinc₀.mp (fun h_star => ?_), fun h => Or.inl (hinc₀.mpr h)⟩
          have he_star : e ∈ (π.cellGraph c_star).edgeSet :=
            (π.cellGraph c_star).edge_mem_of_inc h_star
          have hc₀_ne_star : c₀ ≠ c_star := fun hEq =>
            hn₀_not_c₀ (hEq ▸ hn₀_in_c_star)
          exact (Set.disjoint_left.mp (π.p1_disjoint c₀ hc₀ c_star hc_star hc₀_ne_star)
            he₀ he_star).elim
      have hatt_sub : attachments G A' ⊆
          (π.borderPlus n₁ ∪ π.borderPlus n₂) ∪ (A₁.vertexSet ∩ A₂.vertexSet) ∪
            {π.nodeVertex n₀} := by
        rintro x ⟨hxA | rfl, e, ⟨heG, he_not_A⟩, hinc⟩
        · by_cases he₀ : e ∈ (π.cellGraph c₀).edgeSet
          · have hinc₀ : (π.cellGraph c₀).Inc e x :=
              (inc_iff_of_le (π.cellGraph_le c₀ hc₀) he₀).2 hinc
            exact Or.inl (Or.inr (hA_sep x hxA ⟨e, ⟨he₀, he_not_A⟩, hinc₀⟩))
          · have hx_att₀ : x ∈ attachments G (π.cellGraph c₀) :=
              ⟨hA_le.vertexSet_subset hxA, e, ⟨heG, he₀⟩, hinc⟩
            have hx_ov := π.attachments_cellGraph_subset_otherVertices hc₀ hx_att₀
            rcases hx_ov.2 with ⟨d, hd, hdc₀, hxd⟩
            exact Or.inl (Or.inl (border_cell_vertex_mem_borderPlus_of_mem_other π
              hc₀ hbd₀ htc₀ hx_ov.1 hd hdc₀ hxd))
        · exact Or.inr rfl
      have hbp₁_fin : (π.borderPlus n₁).Finite :=
        (π.cellGraph c₀).vertexSet_finite.subset hbp₁_sub
      have hbp₂_fin : (π.borderPlus n₂).Finite :=
        (π.cellGraph c₀).vertexSet_finite.subset hbp₂_sub
      have hinter_fin : (A₁.vertexSet ∩ A₂.vertexSet).Finite :=
        A₁.vertexSet_finite.subset inter_subset_left
      have hfin_rhs : (((π.borderPlus n₁ ∪ π.borderPlus n₂) ∪
          (A₁.vertexSet ∩ A₂.vertexSet)) ∪ {π.nodeVertex n₀}).Finite :=
        ((hbp₁_fin.union hbp₂_fin).union hinter_fin).union (finite_singleton _)
      have hcard_att : (attachments G A').ncard < θ := by
        have h1 := ncard_le_ncard hatt_sub hfin_rhs
        have h2 := ncard_union_le ((π.borderPlus n₁ ∪ π.borderPlus n₂) ∪
          (A₁.vertexSet ∩ A₂.vertexSet)) {π.nodeVertex n₀}
        have h3 := ncard_union_le (π.borderPlus n₁ ∪ π.borderPlus n₂)
          (A₁.vertexSet ∩ A₂.vertexSet)
        have h4 := ncard_union_le (π.borderPlus n₁) (π.borderPlus n₂)
        have h5 := ncard_singleton (π.nodeVertex n₀)
        have hbp₁_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₁_Θ
        have hbp₂_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₂_Θ
        have hw_le : π.warpAt Θ ≤ p := (π.warpAt_le_warp hΘ).trans hwarp
        omega
      exact theorem_4_1_ii h𝒯 (htrue.1 c₀ hc₀) (htrue.1 c_star hc_star) hle_union hcard_att
    have hsmall₁ : ∃ B, (A₁', B) ∈ 𝒯 := by
      refine hsmall_aux A₁ hsep.left_le fun x hx₁ ⟨e, ⟨he₀, he_not₁⟩, hinc₀⟩ => ⟨hx₁, ?_⟩
      have he₂ : e ∈ A₂.edgeSet := (hsep.edgeSet_union ▸ he₀).resolve_left he_not₁
      have hinc₂ : A₂.Inc e x := (inc_iff_of_le hsep.right_le he₂).2 hinc₀
      exact A₂.vertex_mem_of_inc hinc₂
    have hsmall₂ : ∃ B, (A₂', B) ∈ 𝒯 := by
      refine hsmall_aux A₂ hsep.right_le fun x hx₂ ⟨e, ⟨he₀, he_not₂⟩, hinc₀⟩ => ⟨?_, hx₂⟩
      have he₁ : e ∈ A₁.edgeSet := (hsep.edgeSet_union ▸ he₀).resolve_right he_not₂
      have hinc₁ : A₁.Inc e x := (inc_iff_of_le hsep.left_le he₁).2 hinc₀
      exact A₁.vertex_mem_of_inc hinc₁
    have hinter_fin' : (A₁'.vertexSet ∩ A₂'.vertexSet).Finite :=
      A₁'.vertexSet_finite.subset inter_subset_left
    have hlp₁ : (π.borderPlus n₁).ncard = π.warpAt Θ + 1 →
        (A₁'.vertexSet ∩ A₂'.vertexSet).ncard = π.warpAt Θ + 1 →
        Portrayal.LinkagePairs A₁'.skeleton (π.borderPlus n₁) (A₁'.vertexSet ∩ A₂'.vertexSet)
          (π.warpAt Θ + 1) (π.nodeVertex n₁) (π.nodeVertex n₀) := by
      intro _ hcard₂ P hdisj
      obtain ⟨i₀, hi₀_last⟩ := exists_last_eq_of_ncard_le hinter_fin' hcard₂.le P hdisj
        hn₀_mem_inter
      have hn₀_not_A₁ : π.nodeVertex n₀ ∉ A₁.vertexSet :=
        fun h => hn₀_not_c₀ (hsep.left_le.vertexSet_subset h)
      have hn₀_sup : π.nodeVertex n₀ ∈ (P i₀).walk.support :=
        hi₀_last ▸ (P i₀).walk.end_mem_support
      obtain ⟨hfirst, _⟩ :=
        first_eq_last_of_mem_walk_not_mem_vertexSet A₁ hn₀_not_A₁ (P i₀).walk hn₀_sup
      exfalso
      exact hn₀_not_c₀ (hbp₁_sub (hfirst ▸ (P i₀).first_mem))
    have hlp₂ : (π.borderPlus n₂).ncard = π.warpAt Θ + 1 →
        (A₁'.vertexSet ∩ A₂'.vertexSet).ncard = π.warpAt Θ + 1 →
        Portrayal.LinkagePairs A₂'.skeleton (π.borderPlus n₂) (A₁'.vertexSet ∩ A₂'.vertexSet)
          (π.warpAt Θ + 1) (π.nodeVertex n₂) (π.nodeVertex n₀) := by
      intro _ hcard₂ P hdisj
      obtain ⟨i₀, hi₀_last⟩ := exists_last_eq_of_ncard_le hinter_fin' hcard₂.le P hdisj
        hn₀_mem_inter
      have hn₀_not_A₂ : π.nodeVertex n₀ ∉ A₂.vertexSet :=
        fun h => hn₀_not_c₀ (hsep.right_le.vertexSet_subset h)
      have hn₀_sup : π.nodeVertex n₀ ∈ (P i₀).walk.support :=
        hi₀_last ▸ (P i₀).walk.end_mem_support
      obtain ⟨hfirst, _⟩ :=
        first_eq_last_of_mem_walk_not_mem_vertexSet A₂ hn₀_not_A₂ (P i₀).walk hn₀_sup
      exfalso
      exact hn₀_not_c₀ (hbp₂_sub (hfirst ▸ (P i₀).first_mem))
    exact not_indentedPortrayal π htrue hdom hnode_cell hΘ hc₀ hc₀_Θ hne htc₀ hn₀
      (mem_singleton c₀) (singleton_subset_iff.mpr hc₀) (fun c hc => Or.inl hc) hind
      hA₁'_le hA₂'_le hV_union hV_sub hE_union hE_disj hbp₁' hbp₂' hn₀_mem_inter
      hbs_sub hsmall₁ hsmall₂ hbs₁_le hbs₂_le hbs_star_le hlp₁ hlp₂
  refine ⟨hpaths, ?_, ?_⟩
  · rcases hpaths with ⟨P, hdisj⟩
    have hbp₁_fin : (π.borderPlus n₁).Finite :=
      (π.cellGraph c₀).vertexSet_finite.subset hbp₁_sub
    have hge := le_ncard_of_disjoint_paths_first hbp₁_fin P hdisj
    have hle := π.ncard_borderPlus_le hn₁_bd
    omega
  · rcases hpaths with ⟨P, hdisj⟩
    have hbp₂_fin : (π.borderPlus n₂).Finite :=
      (π.cellGraph c₀).vertexSet_finite.subset hbp₂_sub
    have hge := le_ncard_of_disjoint_paths_last hbp₂_fin P hdisj
    have hle := π.ncard_borderPlus_le hn₂_bd
    omega

/-- **Graph Minors XVII, (9.4)** (page 185):
"Let $\pi$ have warp $q$ at a cuff $\Theta$; then $|\beta(n)| = q$ for all
$n \in N(\Gamma) \cap \Theta$."
Note: in the printed proof on page 185, the displayed definitions of
$\alpha'(c_1)$ and $\alpha'(c_2)$ are swapped relative to $\tilde{c}_1 = \{n_1, n_3\}$,
$\tilde{c}_2 = \{n_2, n_3\}$ and the verification on page 186; we assign the edgeless hypergraph
on $\beta(n_1+) \cup \{\gamma(n_3)\}$ to $c_1$ and $\alpha(c_0) \cup \alpha(c_3)$ to $c_2$, matching
the verification on page 186. -/
theorem theorem_9_4_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 3))
    (hwarp : π.warp ≤ p)
    (hθ : 4 * p + 5 < θ)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S) {n₁ : π.S} (hn₁ : n₁ ∈ π.Γ.N ∩ Θ) :
    (π.borderSet n₁).ncard = π.warpAt Θ := by
  have : T2Space π.S := π.isSurface.2.1
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred hwarp hθ
  obtain ⟨_, _, hnode_cell⟩ :=
    theorem_8_2_proof
      h𝒯 π htrue hred hwarp hθ
  have hΘ_arc : IsOArc Θ := (cuff_statement.{0} π.S π.isSurface).2.2 Θ hΘ
  have hΘ_bd : Θ ⊆ bd π.S := by
    rcases hΘ with ⟨x₀, _, rfl⟩
    exact connectedComponentIn_subset (bd π.S) x₀
  have hbs₁_le : (π.borderSet n₁).ncard ≤ π.warpAt Θ :=
    π.ncard_borderSet_le_warpAt hΘ hΘ_arc hn₁
  refine le_antisymm hbs₁_le ?_
  by_contra hlt_bs₁
  push Not at hlt_bs₁
  set k := (π.Γ.N ∩ Θ).ncard
  obtain ⟨E⟩ : Nonempty (π.Γ.CuffEnumeration Θ k) := π.Γ.exists_cuffEnumeration hΘ hΘ_arc
  have hn₁_range : n₁ ∈ range E.node := E.range_node ▸ hn₁
  rcases hn₁_range with ⟨idx, hidx_eq⟩
  have hk_ge2 : 2 ≤ k := E.two_le
  have hk_pos : 0 < k := by omega
  let idx' : Fin k := ⟨(idx.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hidx_ne : idx ≠ idx' := by
    intro hEq
    have hval : idx.val = (idx.val + 1) % k := congrArg Fin.val hEq
    have hi_lt : idx.val < k := idx.isLt
    by_cases hlast : idx.val + 1 = k
    · rw [hlast, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  let c₀ := E.cell idx
  let n₂ := E.node idx'
  have hc₀_mem : c₀ ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := E.range_cell ▸ ⟨idx, rfl⟩
  have hc₀ : c₀ ∈ π.Γ.C := hc₀_mem.1
  have hc₀_Θ : (c₀ ∩ Θ).Nonempty := hc₀_mem.2
  have hbd₀ : (c₀ ∩ bd π.S).Nonempty := hc₀_Θ.mono (inter_subset_inter_right _ hΘ_bd)
  have htc₀ : tilde c₀ = {n₁, n₂} := by
    change tilde (E.cell idx) = {n₁, E.node idx'}
    rw [E.cell_tilde idx, hidx_eq]
  have hne₁₂ : n₁ ≠ n₂ := by
    rw [← hidx_eq]
    exact E.injective_node.ne hidx_ne
  have hn₁_tc₀ : n₁ ∈ tilde c₀ := htc₀ ▸ Or.inl rfl
  have hn₂_tc₀ : n₂ ∈ tilde c₀ := htc₀ ▸ Or.inr rfl
  have hn₂_Θ : n₂ ∈ π.Γ.N ∩ Θ := E.range_node ▸ ⟨idx', rfl⟩
  have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S := ⟨hn₁.1, hΘ_bd hn₁.2⟩
  have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S := ⟨hn₂_Θ.1, hΘ_bd hn₂_Θ.2⟩
  have hbs₂_le : (π.borderSet n₂).ncard ≤ π.warpAt Θ :=
    π.ncard_borderSet_le_warpAt hΘ hΘ_arc hn₂_Θ
  have hex_c₃ : ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ tilde c₀ ⊆ tilde c := by
    by_contra hno_int
    have h93 := (theorem_9_3_proof h𝒯 π htrue hred hwarp hθ
      hΘ hc₀ hc₀_Θ hn₁_tc₀ hn₂_tc₀ hne₁₂ hno_int).2.1
    omega
  rcases hex_c₃ with ⟨c₃, hc₃, hint₃, htc₀_sub₃⟩
  have hc₀_ne_c₃ : c₀ ≠ c₃ := fun h => hint₃ (h ▸ hbd₀)
  have hcard₃ : (tilde c₃).ncard = 3 :=
    (theorem_8_8_proof
      h𝒯 π htrue hred hwarp hθ hc₀ hc₃ hc₀_ne_c₃ htc₀_sub₃).2
  have htc₃_fin : (tilde c₃).Finite := π.Γ.finite_tilde_cell hc₃
  have hdiff_ne : (tilde c₃ \ {n₁, n₂}).Nonempty := by
    by_contra hempty
    have hsub : tilde c₃ ⊆ {n₁, n₂} := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hempty)
    have hle := ncard_le_ncard hsub (finite_singleton n₂ |>.insert n₁)
    rw [ncard_pair hne₁₂] at hle
    omega
  rcases hdiff_ne with ⟨n₃, hn₃_tc₃, hn₃_not_pair⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn₃_not_pair
  have hn₁_ne_n₃ : n₁ ≠ n₃ := Ne.symm hn₃_not_pair.1
  have hn₂_ne_n₃ : n₂ ≠ n₃ := Ne.symm hn₃_not_pair.2
  have htc₃ : tilde c₃ = {n₁, n₂, n₃} := by
    have hsub : ({n₁, n₂, n₃} : Set π.S) ⊆ tilde c₃ := by
      rintro x (rfl | rfl | rfl)
      · exact htc₀_sub₃ hn₁_tc₀
      · exact htc₀_sub₃ hn₂_tc₀
      · exact hn₃_tc₃
    have h3_card : ({n₁, n₂, n₃} : Set π.S).ncard = 3 := by
      rw [ncard_insert_of_notMem, ncard_pair hn₂_ne_n₃]
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hne₁₂, hn₁_ne_n₃⟩
    exact (eq_of_subset_of_ncard_le hsub (by omega) htc₃_fin).symm
  have hn₃_N : n₃ ∈ π.Γ.N := π.Γ.tilde_subset_N hc₃ hn₃_tc₃
  have hn₃_not_bd : n₃ ∉ bd π.S := by
    intro hn₃_bd
    have hsub_cl : ({n₁, n₂, n₃} : Set π.S) ⊆ closure c₃ ∩ bd π.S := by
      rw [Painting.closure_cell_inter_bd_eq_tilde_inter_bd hint₃, htc₃]
      rintro x (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hn₁_bd.2⟩
      · exact ⟨Or.inr (Or.inl rfl), hn₂_bd.2⟩
      · exact ⟨Or.inr (Or.inr rfl), hn₃_bd⟩
    have hcl_fin : (closure c₃ ∩ bd π.S).Finite := by
      rw [Painting.closure_cell_inter_bd_eq_tilde_inter_bd hint₃]
      exact htc₃_fin.inter_of_left _
    have h3_card : ({n₁, n₂, n₃} : Set π.S).ncard = 3 := by rw [← htc₃, hcard₃]
    have hge3 : 3 ≤ (closure c₃ ∩ bd π.S).ncard := by
      rw [← h3_card]
      exact ncard_le_ncard hsub_cl hcl_fin
    have hle2 := (theorem_8_6_proof h𝒯 π htrue hred hwarp hθ hc₃ hint₃).1
    omega
  have hn₃ : n₃ ∈ π.Γ.N \ bd π.S := ⟨hn₃_N, hn₃_not_bd⟩
  obtain ⟨Γ', hind⟩ :=
    (indentedBorderPainting_props h𝒯 π htrue hred hwarp hθ
      hΘ hc₀ hc₀_Θ hne₁₂ htc₀).2 c₃ hc₃ hint₃ n₃ hn₃ htc₃
  have hbp₁_sub_c₀ : π.borderPlus n₁ ⊆ (π.cellGraph c₀).vertexSet :=
    π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₁_tc₀
  have hbp₂_sub_c₀ : π.borderPlus n₂ ⊆ (π.cellGraph c₀).vertexSet :=
    π.borderPlus_subset_cellGraph hc₀ hbd₀ hn₂_tc₀
  have hn₃_in_c₃ : π.nodeVertex n₃ ∈ (π.cellGraph c₃).vertexSet :=
    π.p2 c₃ hc₃ n₃ ⟨hn₃_tc₃, hdom ▸ hn₃_N⟩
  have hn₃_not_c₀ : π.nodeVertex n₃ ∉ (π.cellGraph c₀).vertexSet := by
    rw [internal_nodeVertex_mem_cellGraph_iff π hdom hnode_cell hn₃ hc₀, htc₀]
    rintro (hEq | hEq)
    · exact hn₁_ne_n₃ hEq.symm
    · exact hn₂_ne_n₃ hEq.symm
  let A₂' := π.cellsUnion {c₀, c₃}
  have hA₂'_le : A₂' ≤ G := π.cellsUnion_le {c₀, c₃}
  have hA₂'_eq : A₂' = π.cellGraph c₀ ∪ π.cellGraph c₃ := by
    apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq hA₂'_le
      (union_le (π.cellGraph_le c₀ hc₀) (π.cellGraph_le c₃ hc₃))
    · ext v
      simp only [A₂', Portrayal.cellsUnion, union_vertexSet, mem_union, mem_iUnion,
        mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨c, ⟨hEq | hEq, _⟩, hv⟩
        · exact Or.inl (hEq ▸ hv)
        · exact Or.inr (hEq ▸ hv)
      · rintro (hv | hv)
        · exact ⟨c₀, ⟨Or.inl rfl, hc₀⟩, hv⟩
        · exact ⟨c₃, ⟨Or.inr rfl, hc₃⟩, hv⟩
    · ext e
      simp only [A₂', Portrayal.cellsUnion, union_edgeSet, mem_union, mem_iUnion,
        mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨c, ⟨hEq | hEq, _⟩, he⟩
        · exact Or.inl (hEq ▸ he)
        · exact Or.inr (hEq ▸ he)
      · rintro (he | he)
        · exact ⟨c₀, ⟨Or.inl rfl, hc₀⟩, he⟩
        · exact ⟨c₃, ⟨Or.inr rfl, hc₃⟩, he⟩
  have hbp₁_n₃_sub_A₂' : π.borderPlus n₁ ∪ {π.nodeVertex n₃} ⊆ A₂'.vertexSet := by
    rw [hA₂'_eq]
    rintro x (hx₁ | rfl)
    · exact Or.inl (hbp₁_sub_c₀ hx₁)
    · exact Or.inr hn₃_in_c₃
  have hbp₁_n₃_sub_G : π.borderPlus n₁ ∪ {π.nodeVertex n₃} ⊆ G.vertexSet :=
    hbp₁_n₃_sub_A₂'.trans hA₂'_le.vertexSet_subset
  let A₁' := edgelessSubhypergraph G (π.borderPlus n₁ ∪ {π.nodeVertex n₃}) hbp₁_n₃_sub_G
  have hA₁'_le : A₁' ≤ G := edgelessSubhypergraph_le G _ hbp₁_n₃_sub_G
  have hV_union : (π.cellsUnion {c₀, c₃}).vertexSet ⊆ A₁'.vertexSet ∪ A₂'.vertexSet :=
    subset_union_right
  have hV_sub : A₁'.vertexSet ∪ A₂'.vertexSet ⊆
      (π.cellsUnion {c₀, c₃}).vertexSet ∪ {π.nodeVertex n₃} :=
    (union_subset hbp₁_n₃_sub_A₂' Subset.rfl).trans subset_union_left
  have hE_union : A₁'.edgeSet ∪ A₂'.edgeSet = (π.cellsUnion {c₀, c₃}).edgeSet :=
    empty_union _
  have hE_disj : Disjoint A₁'.edgeSet A₂'.edgeSet := disjoint_bot_left
  have hbp₁' : π.borderPlus n₁ ⊆ A₁'.vertexSet := subset_union_left
  have hbp₂' : π.borderPlus n₂ ⊆ A₂'.vertexSet := by
    rw [hA₂'_eq]
    exact fun x hx => Or.inl (hbp₂_sub_c₀ hx)
  have hinter_eq : A₁'.vertexSet ∩ A₂'.vertexSet = π.borderPlus n₁ ∪ {π.nodeVertex n₃} :=
    inter_eq_left.mpr hbp₁_n₃_sub_A₂'
  have hn₃_mem_inter : π.nodeVertex n₃ ∈ A₁'.vertexSet ∩ A₂'.vertexSet :=
    hinter_eq ▸ Or.inr rfl
  have hinter_sdiff : (A₁'.vertexSet ∩ A₂'.vertexSet) \ {π.nodeVertex n₃} = π.borderPlus n₁ := by
    rw [hinter_eq]
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx | hEq, hne⟩
      · exact hx
      · exact (hne hEq).elim
    · intro hx
      exact ⟨Or.inl hx, fun hEq => hn₃_not_c₀ (hEq ▸ hbp₁_sub_c₀ hx)⟩
  have hbs_sub : (A₁'.vertexSet ∩ A₂'.vertexSet) \ {π.nodeVertex n₃} ⊆
      (π.cellGraph c₀).vertexSet :=
    hinter_sdiff ▸ hbp₁_sub_c₀
  have hbp₁_le_q : (π.borderPlus n₁).ncard ≤ π.warpAt Θ := by
    have hle := π.ncard_borderPlus_le hn₁_bd
    omega
  have hbs_star_le : ((A₁'.vertexSet ∩ A₂'.vertexSet) \ {π.nodeVertex n₃}).ncard ≤ π.warpAt Θ :=
    hinter_sdiff ▸ hbp₁_le_q
  have hw_le : π.warpAt Θ ≤ p := (π.warpAt_le_warp hΘ).trans hwarp
  have hbp₁_fin : (π.borderPlus n₁).Finite :=
    (π.cellGraph c₀).vertexSet_finite.subset hbp₁_sub_c₀
  have hbp₂_fin : (π.borderPlus n₂).Finite :=
    (π.cellGraph c₀).vertexSet_finite.subset hbp₂_sub_c₀
  have hsmall₁ : ∃ B, (A₁', B) ∈ 𝒯 := by
    have hA₁'_le_union : A₁' ≤ π.cellGraph c₀ ∪ π.cellGraph c₃ := by
      rw [← hA₂'_eq]
      exact ⟨hbp₁_n₃_sub_A₂', empty_subset _, fun _ he => he.elim⟩
    have hatt_sub : attachments G A₁' ⊆ π.borderPlus n₁ ∪ {π.nodeVertex n₃} :=
      attachments_subset_vertexSet
    have hfin₁ : (π.borderPlus n₁ ∪ {π.nodeVertex n₃}).Finite :=
      hbp₁_fin.union (finite_singleton _)
    have hatt_lt : (attachments G A₁').ncard < θ := by
      have h1 := ncard_le_ncard hatt_sub hfin₁
      have h2 := ncard_union_le (π.borderPlus n₁) {π.nodeVertex n₃}
      have h3 := ncard_singleton (π.nodeVertex n₃)
      omega
    exact theorem_4_1_ii h𝒯 (htrue.1 c₀ hc₀) (htrue.1 c₃ hc₃) hA₁'_le_union hatt_lt
  have hsmall₂ : ∃ B, (A₂', B) ∈ 𝒯 := by
    rw [hA₂'_eq]
    have hatt_sub : attachments G (π.cellGraph c₀ ∪ π.cellGraph c₃) ⊆
        (π.borderPlus n₁ ∪ π.borderPlus n₂) ∪ {π.nodeVertex n₃} := by
      refine attachments_union_subset.trans ?_
      rintro x (hx₀ | hx₃)
      · have hx_ov := π.attachments_cellGraph_subset_otherVertices hc₀ hx₀
        rcases hx_ov.2 with ⟨d, hd, hdc₀, hxd⟩
        exact Or.inl (border_cell_vertex_mem_borderPlus_of_mem_other π hc₀ hbd₀ htc₀
          hx_ov.1 hd hdc₀ hxd)
      · have hx_ov := π.attachments_cellGraph_subset_otherVertices hc₃ hx₃
        obtain ⟨m, ⟨hm_tc₃, _⟩, rfl⟩ := π.p5 c₃ hc₃ hint₃ x hx_ov.1 hx_ov.2
        rw [htc₃] at hm_tc₃
        rcases hm_tc₃ with rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inr ⟨hdom ▸ hn₁.1, rfl⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨hdom ▸ hn₂_Θ.1, rfl⟩))
        · exact Or.inr rfl
    have hfin₂ : ((π.borderPlus n₁ ∪ π.borderPlus n₂) ∪ {π.nodeVertex n₃}).Finite :=
      (hbp₁_fin.union hbp₂_fin).union (finite_singleton _)
    have hatt_lt : (attachments G (π.cellGraph c₀ ∪ π.cellGraph c₃)).ncard < θ := by
      have h1 := ncard_le_ncard hatt_sub hfin₂
      have h2 := ncard_union_le (π.borderPlus n₁ ∪ π.borderPlus n₂) {π.nodeVertex n₃}
      have h3 := ncard_union_le (π.borderPlus n₁) (π.borderPlus n₂)
      have h4 := ncard_singleton (π.nodeVertex n₃)
      have hbp₂_c := ncard_borderPlus_le_warpAt_succ π hΘ hn₂_Θ
      omega
    exact theorem_4_1_ii h𝒯 (htrue.1 c₀ hc₀) (htrue.1 c₃ hc₃) le_rfl hatt_lt
  have hlp₁ : (π.borderPlus n₁).ncard = π.warpAt Θ + 1 →
      (A₁'.vertexSet ∩ A₂'.vertexSet).ncard = π.warpAt Θ + 1 →
      Portrayal.LinkagePairs A₁'.skeleton (π.borderPlus n₁) (A₁'.vertexSet ∩ A₂'.vertexSet)
        (π.warpAt Θ + 1) (π.nodeVertex n₁) (π.nodeVertex n₃) := by
    intro hbp₁_eq
    omega
  have hinter_fin' : (A₁'.vertexSet ∩ A₂'.vertexSet).Finite :=
    A₁'.vertexSet_finite.subset inter_subset_left
  have hlp₂ : (π.borderPlus n₂).ncard = π.warpAt Θ + 1 →
      (A₁'.vertexSet ∩ A₂'.vertexSet).ncard = π.warpAt Θ + 1 →
      Portrayal.LinkagePairs A₂'.skeleton (π.borderPlus n₂) (A₁'.vertexSet ∩ A₂'.vertexSet)
        (π.warpAt Θ + 1) (π.nodeVertex n₂) (π.nodeVertex n₃) := by
    intro hbp₂_eq hcard₂ P hdisj
    have hn₁_mem_inter : π.nodeVertex n₁ ∈ A₁'.vertexSet ∩ A₂'.vertexSet :=
      hinter_eq ▸ Or.inl (Or.inr ⟨hdom ▸ hn₁.1, rfl⟩)
    have hn₂_mem_bp₂ : π.nodeVertex n₂ ∈ π.borderPlus n₂ :=
      Or.inr ⟨hdom ▸ hn₂_Θ.1, rfl⟩
    obtain ⟨i₀, hi₀_last⟩ := exists_last_eq_of_ncard_le hinter_fin' hcard₂.le P hdisj hn₃_mem_inter
    obtain ⟨i₁, hi₁_last⟩ := exists_last_eq_of_ncard_le hinter_fin' hcard₂.le P hdisj hn₁_mem_inter
    obtain ⟨i₂, hi₂_first⟩ := exists_first_eq_of_ncard_le hbp₂_fin hbp₂_eq.le P hdisj hn₂_mem_bp₂
    have hi₀_ne_i₁ : i₀ ≠ i₁ := by
      intro hEq
      have hv_eq : π.nodeVertex n₃ = π.nodeVertex n₁ :=
        hi₀_last.symm.trans (hEq ▸ hi₁_last)
      exact hn₁_ne_n₃ (π.nodeVertex_injOn (hdom ▸ hn₁.1) (hdom ▸ hn₃_N) hv_eq.symm)
    refine ⟨i₀, ?_, hi₀_last⟩
    by_contra hfirst_ne
    have hi₀_ne_i₂ : i₀ ≠ i₂ := fun hEq => hfirst_ne (hEq ▸ hi₂_first)
    have hsep_A₂' : A₂'.IsSeparation (π.cellGraph c₀) (π.cellGraph c₃) := by
      have hle₀ : π.cellGraph c₀ ≤ A₂' := by
        rw [hA₂'_eq]
        refine ⟨subset_union_left, subset_union_left, fun e he => ?_⟩
        ext x
        exact ⟨fun hx => hx.elim id (fun hx₃ => (Set.disjoint_left.mp
            (π.p1_disjoint c₀ hc₀ c₃ hc₃ hc₀_ne_c₃) he
            ((π.cellGraph c₃).edge_mem_of_inc hx₃)).elim),
          fun hx => Or.inl hx⟩
      have hle₃ : π.cellGraph c₃ ≤ A₂' := by
        rw [hA₂'_eq]
        refine ⟨subset_union_right, subset_union_right, fun e he => ?_⟩
        ext x
        exact ⟨fun hx => hx.elim (fun hx₀ => (Set.disjoint_left.mp
            (π.p1_disjoint c₀ hc₀ c₃ hc₃ hc₀_ne_c₃)
            ((π.cellGraph c₀).edge_mem_of_inc hx₀) he).elim) id,
          fun hx => Or.inr hx⟩
      exact ⟨hle₀, hle₃, hA₂'_eq.symm,
        Set.disjoint_iff_inter_eq_empty.mp (π.p1_disjoint c₀ hc₀ c₃ hc₃ hc₀_ne_c₃)⟩
    have hfirst_c₀ : (P i₀).first ∈ (π.cellGraph c₀).vertexSet :=
      hbp₂_sub_c₀ (P i₀).first_mem
    have hlast_c₃ : (P i₀).last ∈ (π.cellGraph c₃).vertexSet :=
      hi₀_last ▸ hn₃_in_c₃
    obtain ⟨z, hz_sup, hz_c₀, hz_c₃⟩ :=
      walk_meets_separation hsep_A₂' (P i₀).walk hfirst_c₀ hlast_c₃
    obtain ⟨m, ⟨hm_tc₃, _⟩, rfl⟩ :=
      π.p5 c₃ hc₃ hint₃ z hz_c₃ ⟨c₀, hc₀, hc₀_ne_c₃, hz_c₀⟩
    rw [htc₃] at hm_tc₃
    rcases hm_tc₃ with hEq | hEq | hEq
    · rw [hEq] at hz_sup
      have hz_i₁ : π.nodeVertex n₁ ∈ (P i₁).walk.support :=
        hi₁_last ▸ (P i₁).walk.end_mem_support
      exact Set.disjoint_left.mp (hdisj hi₀_ne_i₁) hz_sup hz_i₁
    · rw [hEq] at hz_sup
      have hz_i₂ : π.nodeVertex n₂ ∈ (P i₂).walk.support :=
        hi₂_first ▸ (P i₂).walk.start_mem_support
      exact Set.disjoint_left.mp (hdisj hi₀_ne_i₂) hz_sup hz_i₂
    · rw [hEq] at hz_c₀
      exact hn₃_not_c₀ hz_c₀
  have hR_sub : ({c₀, c₃} : Set (Set π.S)) ⊆ π.Γ.C := by
    rintro c (rfl | rfl) <;> assumption
  have hR_cases : ∀ c ∈ ({c₀, c₃} : Set (Set π.S)),
      c = c₀ ∨ (¬ (c ∩ bd π.S).Nonempty ∧ tilde c = {n₁, n₂, n₃}) := by
    rintro c (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨hint₃, htc₃⟩
  exact not_indentedPortrayal π htrue hdom hnode_cell hΘ hc₀ hc₀_Θ hne₁₂ htc₀ hn₃
    (Or.inl rfl) hR_sub hR_cases hind hA₁'_le hA₂'_le hV_union hV_sub hE_union hE_disj
    hbp₁' hbp₂' hn₃_mem_inter hbs_sub hsmall₁ hsmall₂ hbs₁_le hbs₂_le hbs_star_le hlp₁ hlp₂

end PaperLib.GraphMinor.GM17
end
