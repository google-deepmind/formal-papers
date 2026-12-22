/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11bPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11b`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11bPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Topology Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
universe u v w
variable {α : Type u} {β : Type v}

/-- The argument of (11.5) of Graph Minors IX (pages 69-70), given a regular park of the rural part
`H₂` of a composition of `S`: the new society is the old one together with the park, and the new
rural neighborhood is the part of `H₂` outside the wall. -/
theorem composition_of_regular_park (S : Society α β) (hsimple : IsSimpleGraph S.G) {p : ℕ}
    {H₁ : Society α β} {H₂ : Neighborhood α β} (hcomp : S.IsComposition H₁ H₂)
    (hH₁_no : ∀ P_set : Set (Graph α β), H₁.IsTransaction P_set → P_set.ncard ≤ p)
    {P_pres : Presentation H₂} {N_star : Neighborhood α β}
    (hreg_park : IsRegularParkOf P_pres N_star)
    (hN₂_rural : (outerParkNeighborhood P_pres hreg_park.isParkOf).IsRural) :
    ∃ (S₁ : Society α β) (N₂ : Neighborhood α β),
      N₂.IsRural ∧
      N₂.Ω = S.Ω ∧
      N₂.Ω₀ = S₁.Ω ∧
      S₁.G ≤ S.G ∧
      N₂.G ≤ S.G ∧
      subgraphUnion S.G S₁.G N₂.G = S.G ∧
      V(subgraphInter S.G S₁.G N₂.G) = S₁.Ω.bar ∧
      (∀ Q_set : Set (Graph α β), S₁.IsTransaction Q_set → Q_set.ncard ≤ p + 2) ∧
      (∀ T : Graph α β, IsTriangle S.G T → T ≤ S₁.G ∨ T ≤ N₂.G) := by
  obtain ⟨⟨hsep_H, hbar_H₂⟩, hΩ_H₂, hΩ₀_H₂, hbar₀_inter⟩ := hcomp
  have hsimple_H₂ : IsSimpleGraph H₂.G := hsimple.mono hsep_H.2.1
  have hreg : IsRegularPresentation P_pres := hreg_park.isRegularPresentation
  have hpark : IsParkOf P_pres N_star := hreg_park.isParkOf
  have hGstar_le_H₂ : N_star.G ≤ H₂.G := hpark.2.2.2.2.1
  have hGstar_le_G : N_star.G ≤ S.G := hGstar_le_H₂.trans hsep_H.2.1
  -- Construct `S₁ = (H₁ ∪ G*, Ω*)` and `N₂ = outerParkNeighborhood P_pres hpark`.
  let G₁ : Graph α β := subgraphUnion S.G H₁.G N_star.G
  have hG₁_le_G : G₁ ≤ S.G := subgraphUnion_le hsep_H.1 hGstar_le_G
  have hH₁_le_G₁ : H₁.G ≤ G₁ := le_subgraphUnion_left hsep_H.1 hGstar_le_G
  have hGstar_le_G₁ : N_star.G ≤ G₁ := le_subgraphUnion_right hsep_H.1 hGstar_le_G
  let S₁ : Society α β := {
    G := G₁
    Ω := N_star.Ω
    finite_V := S.finite_V.subset hG₁_le_G.vertexSet_mono
    finite_E := S.finite_E.subset hG₁_le_G.edgeSet_mono
    bar_subset := N_star.bar_subset.trans hGstar_le_G₁.vertexSet_mono
  }
  let N₂ : Neighborhood α β := outerParkNeighborhood P_pres hpark
  have hN₂_le_H₂ : N₂.G ≤ H₂.G := outerParkGraph_le P_pres
  have hN₂_le_G : N₂.G ≤ S.G := hN₂_le_H₂.trans hsep_H.2.1
  -- Show that `H₂.Ω₀.bar ⊆ V(N_star.G)`.
  have hbar₀_sub_Gstar : H₂.Ω₀.bar ⊆ V(N_star.G) := by
    intro v hv_bar₀
    have hvH₂ : v ∈ V(H₂.G) := H₂.bar₀_subset hv_bar₀
    rw [hpark.2.2.1]
    refine ⟨hvH₂, ?_⟩
    have hv_bd₀ : graphDrawingVertexSet P_pres.Γ v ⊆ subBd P_pres.Δ₀ :=
      (P_pres.mem_bd_Δ₀_iff v hvH₂).mpr hv_bar₀
    have hbd₀_sub : subBd P_pres.Δ₀ ⊆ P_pres.Δ₀ := by
      rcases P_pres.agrees_Δ₀ with ⟨hΔ₀_empty, _⟩ | ⟨hΔ₀_disc, _⟩
      · rw [hΔ₀_empty, subBd, closure_empty, empty_inter]
      · exact subBd_subset_of_isClosed (isClosed_of_isClosedDisc hΔ₀_disc)
    exact hv_bd₀.trans (hbd₀_sub.trans subset_union_left)
  -- Show that `S₁` is the composition of `H₁` with the park `N_star`.
  have hcomp_S₁ : S₁.IsComposition H₁ N_star := by
    refine ⟨⟨⟨hH₁_le_G₁, hGstar_le_G₁, rfl, ?_, ?_⟩, N_star.bar_subset⟩,
      rfl, hpark.2.1.trans hΩ₀_H₂, ?_⟩
    · exact (edgeSet_subgraphUnion hsep_H.1 hGstar_le_G).symm
    · exact hsep_H.2.2.2.2.mono_right hGstar_le_H₂.edgeSet_mono
    · refine subset_antisymm ?_ ?_
      · intro v hv_bar
        refine ⟨H₁.bar_subset hv_bar, hbar₀_sub_Gstar (hΩ₀_H₂.symm ▸ hv_bar)⟩
      · intro v ⟨hvH₁, hvGstar⟩
        rw [hbar₀_inter]
        exact ⟨hvH₁, hGstar_le_H₂.vertexSet_mono hvGstar⟩
  -- Show `G* ∪ G₂ = H₂`.
  have hV_Gstar_union_G₂ : V(N_star.G) ∪ V(N₂.G) = V(H₂.G) := by
    refine subset_antisymm (union_subset hGstar_le_H₂.vertexSet_mono hN₂_le_H₂.vertexSet_mono) ?_
    intro v hvH₂
    let x := (P_pres.Γ.iso.vertexEquiv ⟨v, hvH₂⟩).val
    have hxv : graphDrawingVertexSet P_pres.Γ v = {x} :=
        graphDrawingVertexSet_eq_singleton P_pres.Γ hvH₂
    by_cases hx_wd : x ∈ wallDisc P_pres
    · left
      rw [hpark.2.2.1]
      exact ⟨hvH₂, by rw [hxv, singleton_subset_iff]; exact hx_wd⟩
    · right
      change v ∈ outerParkVerts P_pres
      have hx_V : x ∈ P_pres.Γ.drawing.V := (P_pres.Γ.iso.vertexEquiv ⟨v, hvH₂⟩).property
      have hx_U : x ∈ P_pres.Γ.drawing.U := P_pres.Γ.drawing.V_subset_U hx_V
      have hx_Δ : x ∈ P_pres.Δ := (P_pres.U_subset hx_U).1
      exact ⟨hvH₂, by rw [hxv, singleton_subset_iff]; exact Or.inr ⟨hx_Δ, hx_wd⟩⟩
  have hE_Gstar_union_G₂ : E(N_star.G) ∪ E(N₂.G) = E(H₂.G) := by
    refine subset_antisymm (union_subset hGstar_le_H₂.edgeSet_mono hN₂_le_H₂.edgeSet_mono) ?_
    intro e heH₂
    rcases hreg.edge_trichotomy e heH₂ with he_int | he_ext | he_wall
    · left
      rw [hpark.2.2.2.1]
      exact ⟨heH₂, he_int.2.trans interior_subset⟩
    · right
      change e ∈ E(outerParkGraph P_pres)
      rw [edgeSet_outerParkGraph]
      exact ⟨heH₂, Or.inr he_ext⟩
    · right
      change e ∈ E(outerParkGraph P_pres)
      rw [edgeSet_outerParkGraph]
      exact ⟨heH₂, Or.inl he_wall⟩
  refine ⟨S₁, N₂, hN₂_rural, hΩ_H₂, rfl, hG₁_le_G, hN₂_le_G, ?_, ?_, ?_, ?_⟩
  · -- (i.a) `G₁ ∪ G₂ = G`
    refine (Compatible.of_le_le (subgraphUnion_le hG₁_le_G hN₂_le_G) le_rfl).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, show V(S₁.G) = V(H₁.G) ∪ V(N_star.G) from rfl,
        union_assoc, hV_Gstar_union_G₂, hsep_H.2.2.1]
    · rw [edgeSet_subgraphUnion hG₁_le_G hN₂_le_G,
        show E(S₁.G) = E(H₁.G) ∪ E(N_star.G) from edgeSet_subgraphUnion hsep_H.1 hGstar_le_G,
        union_assoc, hE_Gstar_union_G₂, hsep_H.2.2.2.1]
  · -- (i.b) `V(G₁ ∩ G₂) = Ω̄₁`
    change (V(H₁.G) ∪ V(N_star.G)) ∩ outerParkVerts P_pres = N_star.Ω.bar
    have hGstar_inter : V(N_star.G) ∩ outerParkVerts P_pres = N_star.Ω.bar := by
      rw [hpark.2.2.1, hpark.2.2.2.2.2.1]
      ext v
      simp only [outerParkVerts, mem_inter_iff, mem_sep_iff]
      constructor
      · rintro ⟨⟨hvH₂, hv_wd⟩, _, hv_out⟩
        refine ⟨hvH₂, fun x hx => ?_⟩
        rcases hv_out hx with hx_wall | ⟨_, hx_not_wd⟩
        · exact hx_wall
        · exact (hx_not_wd (hv_wd hx)).elim
      · rintro ⟨hvH₂, hv_wall⟩
        exact ⟨⟨hvH₂, hv_wall.trans (wall_subset_wallDisc hreg)⟩,
          hvH₂, hv_wall.trans subset_union_left⟩
    have hH₁_inter : V(H₁.G) ∩ outerParkVerts P_pres ⊆ V(N_star.G) ∩ outerParkVerts P_pres := by
      rintro v ⟨hvH₁, hv_out⟩
      have hv_bar₀ : v ∈ H₂.Ω₀.bar := by
        rw [hΩ₀_H₂, hbar₀_inter]
        exact ⟨hvH₁, hv_out.1⟩
      exact ⟨hbar₀_sub_Gstar hv_bar₀, hv_out⟩
    rw [union_inter_distrib_right, union_eq_right.mpr hH₁_inter, hGstar_inter]
  · -- (ii) `(G₁, Ω₁)` has no transaction of cardinality `> p + 2`, by (11.4).
    intro Q_set hQ_set
    exact theorem_11_4_proof ⟨H₂, P_pres, hreg_park⟩ hcomp_S₁ hH₁_no hQ_set
  · -- (iii) For every triangle `T` of `G`, either `T ≤ G₁` or `T ≤ G₂`.
    intro T hT
    obtain ⟨v₁, v₂, v₃, e₁, e₂, e₃, hv₁₂, hv₂₃, hv₁₃, _, _, _, hVT, hET, hl₁T, hl₂T, hl₃T⟩ :=
      hT.exists_verts_and_edges
    -- Every vertex of `T` is incident with an edge of `T`.
    have hV_of_E : ∀ H : Graph α β, H ≤ S.G → E(T) ⊆ E(H) → T ≤ H := by
      intro H hHG hEH
      rw [(Compatible.of_le_le hT.1.1 hHG).le_iff]
      refine ⟨?_, hEH⟩
      rw [hVT]
      have hl₁H : H.IsLink e₁ v₂ v₃ := (hHG.isLink_iff (hEH (by rw [hET]; simp))).mpr
          (hl₁T.mono hT.1.1)
      have hl₂H : H.IsLink e₂ v₁ v₃ := (hHG.isLink_iff (hEH (by rw [hET]; simp))).mpr
          (hl₂T.mono hT.1.1)
      rintro v (rfl | rfl | rfl)
      · exact hl₂H.left_mem
      · exact hl₁H.left_mem
      · exact hl₁H.right_mem
    by_cases hT_H₂ : T ≤ H₂.G
    · -- Case 1: `T ≤ H₂.G`. By (11.3), `T` cannot have both an internal edge and an external edge.
      have hT_H₂' : IsTriangle H₂.G T := ⟨⟨hT_H₂, hT.1.2⟩, hT.2⟩
      by_cases hex_int : ∃ e ∈ E(T), IsInternalEdge P_pres e
      · left
        obtain ⟨e_int, he_int_T, he_int⟩ := hex_int
        apply hV_of_E S₁.G hG₁_le_G
        intro e heT
        have heH₂ : e ∈ E(H₂.G) := hT_H₂.edgeSet_mono heT
        have he_Gstar : e ∈ E(N_star.G) := by
          rw [hpark.2.2.2.1]
          refine ⟨heH₂, ?_⟩
          rcases hreg.edge_trichotomy e heH₂ with h_int | h_ext | h_wall
          · exact h_int.2.trans interior_subset
          · exact (theorem_11_3_proof hreg hsimple_H₂ hT_H₂' he_int_T heT he_int h_ext).elim
          · exact h_wall.2.trans (wall_subset_wallDisc hreg)
        exact hGstar_le_G₁.edgeSet_mono he_Gstar
      · right
        push Not at hex_int
        apply hV_of_E N₂.G hN₂_le_G
        intro e heT
        have heH₂ : e ∈ E(H₂.G) := hT_H₂.edgeSet_mono heT
        change e ∈ E(outerParkGraph P_pres)
        rw [edgeSet_outerParkGraph]
        refine ⟨heH₂, ?_⟩
        rcases hreg.edge_trichotomy e heH₂ with h_int | h_ext | h_wall
        · exact (hex_int e heT h_int).elim
        · exact Or.inr h_ext
        · exact Or.inl h_wall
    · -- Case 2: `¬ (T ≤ H₂.G)`. Then some edge of `T` is in `E(H₁.G)`, and `T ≤ G₁`.
      left
      have hex_E₁ : ∃ e ∈ E(T), e ∈ E(H₁.G) := by
        by_contra! hnot_E₁
        apply hT_H₂
        apply hV_of_E H₂.G hsep_H.2.1
        intro e heT
        have he_union : e ∈ E(H₁.G) ∪ E(H₂.G) := by
          rw [hsep_H.2.2.2.1]
          exact hT.1.1.edgeSet_mono heT
        exact he_union.resolve_left (hnot_E₁ e heT)
      -- Helper: any single edge `f ∈ E(H₂.G)` with both ends in `V(H₁.G)` belongs to `E(N_star.G)`.
      have hsingle_in_Gstar : ∀ f u w, H₂.G.IsLink f u w → u ∈ V(H₁.G) → w ∈ V(H₁.G) →
          f ∈ E(N_star.G) := by
        intro f u w hlf hu₁ hw₁
        have huw : u ≠ w := hsimple_H₂.ne_of_isLink hlf
        have hu_bar₀ : u ∈ H₂.Ω₀.bar := by
          rw [hΩ₀_H₂, hbar₀_inter]; exact ⟨hu₁, hlf.left_mem⟩
        have hw_bar₀ : w ∈ H₂.Ω₀.bar := by
          rw [hΩ₀_H₂, hbar₀_inter]; exact ⟨hw₁, hlf.right_mem⟩
        have hP : IsGraphPathWithEnds H₂.G (singleEdgeSubgraph H₂.G f) u w :=
          (isGraphPathWithEnds_singleEdgeSubgraph huw hlf).mono (singleEdgeSubgraph_le H₂.G f)
        have hdisj : Disjoint (V(singleEdgeSubgraph H₂.G f) \ {u, w}) H₂.Ω₀.bar := by
          rw [vertexSet_singleEdgeSubgraph_eq_pair hlf, sdiff_self]
          exact empty_disjoint _
        have hcard : E(singleEdgeSubgraph H₂.G f).ncard ≤ 2 := by
          rw [edgeSet_singleEdgeSubgraph hlf.edge_mem]; simp
        have hle_Gstar := short_path_le_park hreg hpark hP huw hu_bar₀ hw_bar₀ hdisj hcard
        exact hle_Gstar.edgeSet_mono
            (by rw [edgeSet_singleEdgeSubgraph hlf.edge_mem]; exact mem_singleton f)
      -- Helper: if one edge `f₃` of `T` (linking `u₁, u₂`) is in `E(H₁.G)` and the other two edges
      -- `f₁` (linking `u₂, u₃`) and `f₂` (linking `u₁, u₃`) are in `E(T)`, then `f₁, f₂ ∈ E(G₁)`.
      have htwo_other_edges : ∀ u₁ u₂ u₃ : α, ∀ f₁ f₂ f₃ : β,
          u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ →
          S.G.IsLink f₁ u₂ u₃ → S.G.IsLink f₂ u₁ u₃ → S.G.IsLink f₃ u₁ u₂ →
          f₃ ∈ E(H₁.G) → f₁ ∈ E(S₁.G) ∧ f₂ ∈ E(S₁.G) := by
        intro u₁ u₂ u₃ f₁ f₂ f₃ hu₁₂ hu₂₃ hu₁₃ hlf₁ hlf₂ hlf₃ hf₃_H₁
        have hlf₃_H₁ : H₁.G.IsLink f₃ u₁ u₂ := (hsep_H.1.isLink_iff hf₃_H₁).mpr hlf₃
        have hu₁_H₁ : u₁ ∈ V(H₁.G) := hlf₃_H₁.left_mem
        have hu₂_H₁ : u₂ ∈ V(H₁.G) := hlf₃_H₁.right_mem
        have hf₁_union : f₁ ∈ E(H₁.G) ∪ E(H₂.G) := by rw [hsep_H.2.2.2.1]; exact hlf₁.edge_mem
        have hf₂_union : f₂ ∈ E(H₁.G) ∪ E(H₂.G) := by rw [hsep_H.2.2.2.1]; exact hlf₂.edge_mem
        rcases hf₁_union with hf₁_H₁ | hf₁_H₂ <;> rcases hf₂_union with hf₂_H₁ | hf₂_H₂
        · exact ⟨hH₁_le_G₁.edgeSet_mono hf₁_H₁, hH₁_le_G₁.edgeSet_mono hf₂_H₁⟩
        · have hu₃_H₁ : u₃ ∈ V(H₁.G) := ((hsep_H.1.isLink_iff hf₁_H₁).mpr hlf₁).right_mem
          have hlf₂_H₂ : H₂.G.IsLink f₂ u₁ u₃ := (hsep_H.2.1.isLink_iff hf₂_H₂).mpr hlf₂
          exact ⟨hH₁_le_G₁.edgeSet_mono hf₁_H₁,
            hGstar_le_G₁.edgeSet_mono (hsingle_in_Gstar f₂ u₁ u₃ hlf₂_H₂ hu₁_H₁ hu₃_H₁)⟩
        · have hu₃_H₁ : u₃ ∈ V(H₁.G) := ((hsep_H.1.isLink_iff hf₂_H₁).mpr hlf₂).right_mem
          have hlf₁_H₂ : H₂.G.IsLink f₁ u₂ u₃ := (hsep_H.2.1.isLink_iff hf₁_H₂).mpr hlf₁
          exact ⟨hGstar_le_G₁.edgeSet_mono (hsingle_in_Gstar f₁ u₂ u₃ hlf₁_H₂ hu₂_H₁ hu₃_H₁),
            hH₁_le_G₁.edgeSet_mono hf₂_H₁⟩
        · have hlf₁_H₂ : H₂.G.IsLink f₁ u₂ u₃ := (hsep_H.2.1.isLink_iff hf₁_H₂).mpr hlf₁
          have hlf₂_H₂ : H₂.G.IsLink f₂ u₁ u₃ := (hsep_H.2.1.isLink_iff hf₂_H₂).mpr hlf₂
          by_cases hu₃_bar₀ : u₃ ∈ H₂.Ω₀.bar
          · have hu₃_H₁ : u₃ ∈ V(H₁.G) := by
              rw [hΩ₀_H₂, hbar₀_inter] at hu₃_bar₀; exact hu₃_bar₀.1
            exact ⟨hGstar_le_G₁.edgeSet_mono (hsingle_in_Gstar f₁ u₂ u₃ hlf₁_H₂ hu₂_H₁ hu₃_H₁),
              hGstar_le_G₁.edgeSet_mono (hsingle_in_Gstar f₂ u₁ u₃ hlf₂_H₂ hu₁_H₁ hu₃_H₁)⟩
          -- `f₂` and `f₁` form a 2-edge path `P` in `H₂.G` with ends `u₁, u₂ ∈ Ω̄₀` and middle `u₃
          -- ∉ Ω̄₀`.
          · have hu₁_bar₀ : u₁ ∈ H₂.Ω₀.bar := by
              rw [hΩ₀_H₂, hbar₀_inter]; exact ⟨hu₁_H₁, hlf₂_H₂.left_mem⟩
            have hu₂_bar₀ : u₂ ∈ H₂.Ω₀.bar := by
              rw [hΩ₀_H₂, hbar₀_inter]; exact ⟨hu₂_H₁, hlf₁_H₂.left_mem⟩
            obtain ⟨hP_path, _, hVP_diff, hEP, hP_card⟩ :=
              isGraphPathWithEnds_two_edges hlf₂_H₂ hlf₁_H₂.symm hu₁₃ hu₂₃.symm hu₁₂
            have hdisj : Disjoint (V(subgraphUnion H₂.G (singleEdgeSubgraph H₂.G f₂)
                (singleEdgeSubgraph H₂.G f₁)) \ {u₁, u₂})
                H₂.Ω₀.bar := by
              rw [hVP_diff, disjoint_singleton_left]; exact hu₃_bar₀
            have hle_Gstar := short_path_le_park hreg hpark hP_path hu₁₂ hu₁_bar₀ hu₂_bar₀ hdisj
                hP_card
            have hf₁_Gstar : f₁ ∈ E(N_star.G) :=
              hle_Gstar.edgeSet_mono (by rw [hEP]; exact mem_insert_of_mem _ (mem_singleton f₁))
            have hf₂_Gstar : f₂ ∈ E(N_star.G) :=
              hle_Gstar.edgeSet_mono (by rw [hEP]; exact mem_insert f₂ {f₁})
            exact ⟨hGstar_le_G₁.edgeSet_mono hf₁_Gstar, hGstar_le_G₁.edgeSet_mono hf₂_Gstar⟩
      apply hV_of_E S₁.G hG₁_le_G
      have hl₁ : S.G.IsLink e₁ v₂ v₃ := hl₁T.mono hT.1.1
      have hl₂ : S.G.IsLink e₂ v₁ v₃ := hl₂T.mono hT.1.1
      have hl₃ : S.G.IsLink e₃ v₁ v₂ := hl₃T.mono hT.1.1
      obtain ⟨e, heT, he_H₁⟩ := hex_E₁
      rw [hET] at heT ⊢
      rcases heT with h_eq | h_eq | h_eq
      · subst e
        have h23 := htwo_other_edges v₂ v₃ v₁ e₂ e₃ e₁ hv₂₃ hv₁₃.symm hv₁₂.symm hl₂.symm hl₃.symm
            hl₁ he_H₁
        rintro f (rfl | rfl | rfl)
        · exact hH₁_le_G₁.edgeSet_mono he_H₁
        · exact h23.1
        · exact h23.2
      · subst e
        have h13 := htwo_other_edges v₁ v₃ v₂ e₁ e₃ e₂ hv₁₃ hv₂₃.symm hv₁₂ hl₁.symm hl₃ hl₂ he_H₁
        rintro f (rfl | rfl | rfl)
        · exact h13.1
        · exact hH₁_le_G₁.edgeSet_mono he_H₁
        · exact h13.2
      · subst e
        have h12 := htwo_other_edges v₁ v₂ v₃ e₁ e₂ e₃ hv₁₂ hv₂₃ hv₁₃ hl₁ hl₂ hl₃ he_H₁
        rintro f (rfl | rfl | rfl)
        · exact h12.1
        · exact h12.2
        · exact hH₁_le_G₁.edgeSet_mono he_H₁

end PaperLib.GraphMinor.GM09
