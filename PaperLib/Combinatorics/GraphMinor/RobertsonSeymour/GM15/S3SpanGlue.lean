/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGluePart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ArcDrawings
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.PaintingCells
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.Walks
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.PathIsoCard
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.LineDrawingPath
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.PathDrawingOnLine
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.FiniteDrawingUnion
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM16.GraphDrawingSpanEmbedding
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcTools
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CutLift
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscArcs

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGlue`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGluePart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14 GM16
universe u v w
section InducedAcrossControl
variable {α : Type u} {β : Type v}
  {S' S_hat : Type w} [TopologicalSpace S'] [T2Space S']
  [TopologicalSpace S_hat] [T2Space S_hat]

omit [T2Space S'] in
/-- When `H` is a subdrawing of `H'` on the same surface `S'` and `2 ≤ θ`,
`GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ` equals
`GM12.inducedBySubgraph H'.toHypergraph H.toHypergraph θ T`, and if `T` is controlled by `T_star`
via `η` and `η'` agrees with `η` on `H.V` and `H.E`, then `GM10.inducedTangle` is controlled by
`T_star` via `η'`. -/
theorem inducedTangle_eq_and_isControlling_of_isSubdrawing
    {G : Graph α β} {H H' : Drawing S'} {η : SpanEmbedding H G} {η' : SpanEmbedding H' G}
    (hSub : H.IsSubdrawing H')
    (hη'_v : ∀ v ∈ H.V, η'.vMap v = η.vMap v)
    (hη'_e : ∀ e ∈ H.E, η'.eMap e = η.eMap e)
    {θ_star θ : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))}
    (hθ : 2 ≤ θ)
    (hCtrl : IsControllingTangle G H η θ_star θ T_star T) :
    GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ =
      GM12.inducedBySubgraph H'.toHypergraph H.toHypergraph θ T ∧
    IsTangle H'.toHypergraph θ (GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ) ∧
    IsControllingTangle G H' η' θ_star θ T_star
      (GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ) := by
  have hSubHyp : H.toHypergraph ≤ H'.toHypergraph := toHypergraph_le_of_isSubdrawing hSub
  have hT := hCtrl.isTangle_H
  have hEq : GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ =
      GM12.inducedBySubgraph H'.toHypergraph H.toHypergraph θ T := by
    ext ⟨A, B⟩
    constructor
    · rintro ⟨hsep, hord, ⟨C, D⟩, hCD, hCE⟩
      refine ⟨hsep, hord, ?_⟩
      obtain ⟨hsep₀, hle₀⟩ := isSeparation_inter_subhypergraph hSubHyp hsep
      have hord₀ : separationOrder (A ∩ H.toHypergraph) (B ∩ H.toHypergraph) < θ :=
        lt_of_le_of_lt hle₀ hord
      exact GM10.theorem_2_9_proof hT hCD hsep₀ hord₀
        (Or.inr (Or.inr ⟨hθ, subset_of_eq hCE.symm⟩))
    · rintro ⟨hsep, hord, hmem₀⟩
      exact ⟨hsep, hord, (A ∩ H.toHypergraph, B ∩ H.toHypergraph), hmem₀, rfl⟩
  have hT' : IsTangle H'.toHypergraph θ
      (GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ) := by
    rw [hEq]
    exact isTangle_inducedBySubgraph hSubHyp hT
  refine ⟨hEq, hT', ⟨hCtrl.theta_le, hCtrl.isTangle_star, hT', ?_⟩⟩
  have hV_star := hCtrl.isTangle_star.finite_V
  have hE_star := hCtrl.isTangle_star.finite_E
  have hForward : ∀ ⦃A B : Hypergraph α β⦄,
      (Hypergraph.ofGraph G hV_star hE_star).IsSeparation A B →
      separationOrder A B < θ →
      ∀ ⦃A_H' B_H' : Hypergraph S' (Set S')⦄,
        IsRestrictedSeparation H' G η' A B A_H' B_H' →
        (A, B) ∈ T_star →
        (A_H', B_H') ∈ GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ := by
    intro A B hsepAB hordAB A_H' B_H' hRestr' hAB_star
    have hRestr'_e : ∀ e' ∈ H'.E, e' ∈ A_H'.edgeSet ↔ η'.eMap e' ∈ A.edgeSet := by
      intro e' he'E
      constructor
      · intro he'A
        have : η'.eMap e' ∈ η'.eMap '' A_H'.edgeSet := ⟨e', he'A, rfl⟩
        rw [hRestr'.2.2.1] at this
        exact this.1
      · intro he'A
        have : η'.eMap e' ∈ A.edgeSet ∩ E(η'.imageGraph) := ⟨he'A, η'.bijOn_e.mapsTo he'E⟩
        rw [← hRestr'.2.2.1] at this
        obtain ⟨e'', he''A, heq⟩ := this
        have he''E : e'' ∈ H'.E := hRestr'.1.left_le.edgeSet_subset he''A
        exact η'.bijOn_e.injOn he''E he'E heq ▸ he''A
    have hord_le : separationOrder A_H' B_H' ≤ separationOrder A B := by
      have hsub_img : η'.vMap '' (A_H' ∩ B_H').vertexSet ⊆ (A ∩ B).vertexSet := by
        rintro a ⟨x, ⟨hxA, hxB⟩, rfl⟩
        have h1 : η'.vMap x ∈ η'.vMap '' A_H'.vertexSet := ⟨x, hxA, rfl⟩
        have h2 : η'.vMap x ∈ η'.vMap '' B_H'.vertexSet := ⟨x, hxB, rfl⟩
        rw [hRestr'.2.1] at h1
        rw [hRestr'.2.2.2.1] at h2
        exact ⟨h1.1, h2.1⟩
      have hinj : InjOn η'.vMap (A_H' ∩ B_H').vertexSet :=
        η'.bijOn_v.injOn.mono fun x ⟨hxA, _⟩ => hRestr'.1.left_le.vertexSet_subset hxA
      calc separationOrder A_H' B_H'
        _ = (η'.vMap '' (A_H' ∩ B_H').vertexSet).ncard := (hinj.ncard_image).symm
        _ ≤ separationOrder A B := Set.ncard_le_ncard hsub_img (A ∩ B).vertexSet_finite
    have hRestr_inter : IsRestrictedSeparation H G η A B
        (A_H' ∩ H.toHypergraph) (B_H' ∩ H.toHypergraph) := by
      refine ⟨(isSeparation_inter_subhypergraph hSubHyp hRestr'.1).1, ?_, ?_, ?_, ?_⟩
      · ext a
        constructor
        · rintro ⟨v, ⟨hvA', hvH⟩, rfl⟩
          rw [← hη'_v v hvH]
          have : η'.vMap v ∈ η'.vMap '' A_H'.vertexSet := ⟨v, hvA', rfl⟩
          rw [hRestr'.2.1] at this
          exact ⟨this.1, hη'_v v hvH ▸ η.bijOn_v.mapsTo hvH⟩
        · rintro ⟨haA, haIm⟩
          obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn haIm
          have hvA' : v ∈ A_H'.vertexSet := by
            have : η'.vMap v ∈ A.vertexSet ∩ V(η'.imageGraph) :=
              ⟨hη'_v v hvH ▸ haA, η'.bijOn_v.mapsTo (hSub.1 hvH)⟩
            rw [← hRestr'.2.1] at this
            obtain ⟨v', hv'A, heq⟩ := this
            exact η'.bijOn_v.injOn (hRestr'.1.left_le.vertexSet_subset hv'A) (hSub.1 hvH) heq ▸ hv'A
          exact ⟨v, ⟨hvA', hvH⟩, rfl⟩
      · ext b
        constructor
        · rintro ⟨e, ⟨heA', heH⟩, rfl⟩
          rw [← hη'_e e heH]
          exact ⟨(hRestr'_e e (hSub.2 heH)).mp heA', hη'_e e heH ▸ η.bijOn_e.mapsTo heH⟩
        · rintro ⟨hbA, hbIm⟩
          obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hbIm
          refine ⟨e, ⟨(hRestr'_e e (hSub.2 heH)).mpr (hη'_e e heH ▸ hbA), heH⟩, rfl⟩
      · ext a
        constructor
        · rintro ⟨v, ⟨hvB', hvH⟩, rfl⟩
          rw [← hη'_v v hvH]
          have : η'.vMap v ∈ η'.vMap '' B_H'.vertexSet := ⟨v, hvB', rfl⟩
          rw [hRestr'.2.2.2.1] at this
          exact ⟨this.1, hη'_v v hvH ▸ η.bijOn_v.mapsTo hvH⟩
        · rintro ⟨haB, haIm⟩
          obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn haIm
          have hvB' : v ∈ B_H'.vertexSet := by
            have : η'.vMap v ∈ B.vertexSet ∩ V(η'.imageGraph) :=
              ⟨hη'_v v hvH ▸ haB, η'.bijOn_v.mapsTo (hSub.1 hvH)⟩
            rw [← hRestr'.2.2.2.1] at this
            obtain ⟨v', hv'B, heq⟩ := this
            exact η'.bijOn_v.injOn (hRestr'.1.right_le.vertexSet_subset hv'B) (hSub.1 hvH) heq ▸
                hv'B
          exact ⟨v, ⟨hvB', hvH⟩, rfl⟩
      · ext b
        constructor
        · rintro ⟨e, ⟨heB', heH⟩, rfl⟩
          rw [← hη'_e e heH]
          have : η'.eMap e ∈ η'.eMap '' B_H'.edgeSet := ⟨e, heB', rfl⟩
          rw [hRestr'.2.2.2.2] at this
          exact ⟨this.1, hη'_e e heH ▸ η.bijOn_e.mapsTo heH⟩
        · rintro ⟨hbB, hbIm⟩
          obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hbIm
          have heB' : e ∈ B_H'.edgeSet := by
            have : η'.eMap e ∈ B.edgeSet ∩ E(η'.imageGraph) :=
              ⟨hη'_e e heH ▸ hbB, η'.bijOn_e.mapsTo (hSub.2 heH)⟩
            rw [← hRestr'.2.2.2.2] at this
            obtain ⟨e', he'B, heq⟩ := this
            exact η'.bijOn_e.injOn (hRestr'.1.right_le.edgeSet_subset he'B) (hSub.2 heH) heq ▸ he'B
          exact ⟨e, ⟨heB', heH⟩, rfl⟩
    have hMem_T : (A_H' ∩ H.toHypergraph, B_H' ∩ H.toHypergraph) ∈ T :=
      (hCtrl.controls hsepAB hordAB hRestr_inter).mp hAB_star
    exact ⟨hRestr'.1, lt_of_le_of_lt hord_le hordAB,
      (A_H' ∩ H.toHypergraph, B_H' ∩ H.toHypergraph), hMem_T, rfl⟩
  intro A B hsepAB hordAB A_H' B_H' hRestr'
  refine ⟨hForward hsepAB hordAB hRestr', fun hAB' => ?_⟩
  by_contra hnot
  have hord_star : separationOrder A B < θ_star := lt_of_lt_of_le hordAB hCtrl.theta_le
  have hBA_star : (B, A) ∈ T_star :=
    (hCtrl.isTangle_star.isTangle.axiom1 hsepAB hord_star).resolve_left hnot
  have hRestr'_symm : IsRestrictedSeparation H' G η' B A B_H' A_H' :=
    ⟨hRestr'.1.symm, hRestr'.2.2.2.1, hRestr'.2.2.2.2, hRestr'.2.1, hRestr'.2.2.1⟩
  have hBA' : (B_H', A_H') ∈ GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ :=
    hForward hsepAB.symm (by rwa [separationOrder_comm]) hRestr'_symm hBA_star
  exact GM10.theorem_2_1_proof hT' hAB' hBA'

end InducedAcrossControl

/-! ## 4. Dials and Chords in a Striped Closed Disc (for (3.2)(iii) and (3.2)(iv)) -/

section StripedDisc

variable {S' : Type w} [TopologicalSpace S'] [T2Space S']

omit [T2Space S'] in
/-- For any subdrawing `P` of `H'`, `P.U ⊆ H'.U`. -/
theorem isSubdrawing_U_subset {P H' : Drawing S'} (hSub : P.IsSubdrawing H') :
    P.U ⊆ H'.U := by
  rw [P.U_eq, H'.U_eq]
  refine union_subset (hSub.1.trans subset_union_left) ?_
  refine iUnion₂_subset fun e he => ?_
  exact (subset_iUnion₂ (s := fun e (_ : e ∈ H'.E) => closure e) e (hSub.2 he)).trans
    subset_union_right

omit [T2Space S'] in
/-- For any subdrawing `P` of `H'`, `P.U ∩ H'.V = P.V`. -/
theorem isSubdrawing_U_inter_V {P H' : Drawing S'} (hSub : P.IsSubdrawing H') :
    P.U ∩ H'.V = P.V := by
  refine Subset.antisymm ?_ (subset_inter P.V_subset_U hSub.1)
  rintro x ⟨hxU, hxV⟩
  rw [P.U_eq] at hxU
  rcases hxU with hxPV | hxPE
  · exact hxPV
  · obtain ⟨e, heP, hxe⟩ := mem_iUnion₂.mp hxPE
    by_cases hxe_in : x ∈ e
    · exact ((hSub.2 heP).2.1 hxe_in).2 hxV |>.elim
    · have hx_cl_V : x ∈ closure e ∩ H'.V := ⟨hxe, hxV⟩
      rw [← hSub.closure_inter_V heP] at hx_cl_V
      exact hx_cl_V.2

/-- Verification of condition (iv) of (3.2) inside a closed disc `D ⊆ S'` where `D ∩ H'.U` is
contained in `B_bd ∪ ⋃ j, (Q' j).U` with `B_bd ⊆ discBd D` and no path `P` containing both ends
`u' j, v' j` of any `Q' j`. -/
theorem openDisc_of_chord_in_striped_disc
    (hS' : IsClosedSurface S')
    {H' : Drawing S'} {D B_bd : Set S'} {m' : ℕ}
    {u' v' : Fin m' → S'} {Q' : Fin m' → Drawing S'}
    (hD : IsClosedDisc D)
    (hB_bd : B_bd ⊆ discBd D)
    (hD_U : D ∩ H'.U ⊆ B_bd ∪ ⋃ j : Fin m', (Q' j).U)
    (hQ'_line : ∀ j, IsLineWithEnds (Q' j).U (u' j) (v' j))
    (hQ'_sub : ∀ j, (Q' j).IsSubdrawing H')
    (hQ'_V : ∀ j, u' j ∈ (Q' j).V ∧ v' j ∈ (Q' j).V)
    (hQ'_bd : ∀ j, (Q' j).U ∩ discBd D = {u' j, v' j})
    {F : Set S'} {u v : S'} {P : Drawing S'}
    (hPU_D : P.U ⊆ D) (hF_D : F ⊆ D)
    (hPU_bd : P.U ⊆ discBd D)
    (hF_line : IsLineWithEnds F u v)
    (hF_U : F ∩ H'.U ⊆ {u, v})
    (hP_sub : P.IsSubdrawing H')
    (hP_path : P.IsPathBetween u v)
    (hNo_both : ∀ j : Fin m', ¬ (u' j ∈ P.V ∧ v' j ∈ P.V)) :
    ∃ U₀ : Set S', IsOpenDisc U₀ ∧ IsClosedDisc (closure U₀) ∧ U₀ ⊆ D ∧
      subBd U₀ = P.U ∪ F ∧ Disjoint U₀ H'.U := by
  have : LocallyConnectedSpace S' := IsClosedSurface.locallyConnectedSpace hS'
  obtain ⟨ψ_F, hψ_F0, hψ_F1⟩ := hF_line
  have huv : u ≠ v := fun heq => zero_ne_one
    (ψ_F.injective (Subtype.ext (hψ_F0.trans (heq.trans hψ_F1.symm))))
  have huF : u ∈ F := hψ_F0 ▸ (ψ_F 0).property
  have hvF : v ∈ F := hψ_F1 ▸ (ψ_F 1).property
  have hP_line : IsLineWithEnds P.U u v := GM14.isLine_of_isPathBetween hP_path huv
  obtain ⟨ψ_P, hψ_P0, hψ_P1⟩ := hP_line
  have huPU : u ∈ P.U := hψ_P0 ▸ (ψ_P 0).property
  have hvPU : v ∈ P.U := hψ_P1 ▸ (ψ_P 1).property
  have hPU_H'U : P.U ⊆ H'.U := isSubdrawing_U_subset hP_sub
  have hPF_inter : P.U ∩ F = {u, v} := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hxP, hxF⟩
      exact hF_U ⟨hxF, hPU_H'U hxP⟩
    · rintro x (rfl | rfl)
      · exact ⟨huPU, huF⟩
      · exact ⟨hvPU, hvF⟩
  let K : Set S' := P.U ∪ F
  have hK_oArc : IsOArc K := Surface.oArc_of_lines ⟨ψ_P, hψ_P0, hψ_P1⟩ ⟨ψ_F, hψ_F0, hψ_F1⟩ hPF_inter
  have hK_D : K ⊆ D := union_subset hPU_D hF_D
  obtain ⟨Δ, ⟨hΔ_sub_D, hΔ_disc, hΔ_discBd, -, hΔ_disj_bd, -⟩, -⟩ :=
    disc_oArc D K hD hK_D hK_oArc
  have hΔ_subBd : subBd Δ = K := (IsClosedDisc.subBd_eq_discBd hS' hΔ_disc).trans hΔ_discBd
  have hΔ_fr : frontier Δ = K := (subBd_eq_frontier Δ).symm.trans hΔ_subBd
  obtain ⟨hOD_U₀, hcl_U₀, hbd_U₀⟩ := IsClosedDisc.isOpenDisc_diff_subBd hS' hΔ_disc
  let U₀ : Set S' := Δ \ subBd Δ
  have hU₀_eq : U₀ = Δ \ K := by dsimp [U₀]; rw [hΔ_subBd]
  refine ⟨U₀, hOD_U₀, hcl_U₀.symm ▸ hΔ_disc, sdiff_subset.trans hΔ_sub_D,
    hbd_U₀.trans hΔ_subBd, ?_⟩
  rw [hU₀_eq]
  refine Set.disjoint_left.mpr fun z ⟨hzΔ, hz_not_K⟩ hzU => ?_
  have hz_not_bdD : z ∉ discBd D := Set.disjoint_left.mp hΔ_disj_bd ⟨hzΔ, hz_not_K⟩
  have hz_DU : z ∈ D ∩ H'.U := ⟨hΔ_sub_D hzΔ, hzU⟩
  rcases hD_U hz_DU with hzB | hzQ
  · exact hz_not_bdD (hB_bd hzB)
  · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzQ
    have huj_bd : u' j ∈ discBd D := by
      have hmem : u' j ∈ (Q' j).U ∩ discBd D := (hQ'_bd j).symm ▸ Or.inl rfl
      exact hmem.2
    have hvj_bd : v' j ∈ discBd D := by
      have hmem : v' j ∈ (Q' j).U ∩ discBd D := (hQ'_bd j).symm ▸ Or.inr rfl
      exact hmem.2
    have hz_not_uvj : z ∉ ({u' j, v' j} : Set S') := by
      rintro (rfl | rfl)
      · exact hz_not_bdD huj_bd
      · exact hz_not_bdD hvj_bd
    have hQj_H'U : (Q' j).U ⊆ H'.U := isSubdrawing_U_subset (hQ'_sub j)
    have hdisj_fr : Disjoint ((Q' j).U \ {u' j, v' j}) (frontier Δ) := by
      rw [hΔ_fr]
      refine Set.disjoint_left.mpr fun w hw hwK => hw.2 ?_
      have hw_bd : w ∈ discBd D := by
        rcases hwK with hwP | hwF
        · exact hPU_bd hwP
        · rcases hF_U ⟨hwF, hQj_H'U hw.1⟩ with rfl | rfl
          · exact hPU_bd huPU
          · exact hPU_bd hvPU
      exact hQ'_bd j ▸ ⟨hw.1, hw_bd⟩
    have hdiff_sub : (Q' j).U \ {u' j, v' j} ⊆ Δ :=
      GM14.subset_of_disjoint_frontier
        (GM11.isPathConnected_sdiff_pair (hQ'_line j)).isConnected.isPreconnected
        hΔ_disc.isClosed hdisj_fr ⟨hzj, hz_not_uvj⟩ hzΔ
    have hQj_sub_Δ : (Q' j).U ⊆ Δ :=
      (GM11.closure_sdiff_pair (hQ'_line j)).symm.subset.trans
        (hΔ_disc.isClosed.closure_subset_iff.mpr hdiff_sub)
    have huj_U : u' j ∈ (Q' j).U := (Q' j).V_subset_U (hQ'_V j).1
    have hvj_U : v' j ∈ (Q' j).U := (Q' j).V_subset_U (hQ'_V j).2
    have huj_K : u' j ∈ K := by
      by_contra hnot
      exact Set.disjoint_left.mp hΔ_disj_bd ⟨hQj_sub_Δ huj_U, hnot⟩ huj_bd
    have hvj_K : v' j ∈ K := by
      by_contra hnot
      exact Set.disjoint_left.mp hΔ_disj_bd ⟨hQj_sub_Δ hvj_U, hnot⟩ hvj_bd
    have hKU_sub_PU : K ∩ H'.U ⊆ P.U := by
      rintro w ⟨hwP | hwF, hwU⟩
      · exact hwP
      · rcases hF_U ⟨hwF, hwU⟩ with rfl | rfl
        · exact huPU
        · exact hvPU
    have huj_PU : u' j ∈ P.U := hKU_sub_PU ⟨huj_K, hQj_H'U huj_U⟩
    have hvj_PU : v' j ∈ P.U := hKU_sub_PU ⟨hvj_K, hQj_H'U hvj_U⟩
    have huj_PV : u' j ∈ P.V :=
      (isSubdrawing_U_inter_V hP_sub) ▸ ⟨huj_PU, (hQ'_sub j).1 (hQ'_V j).1⟩
    have hvj_PV : v' j ∈ P.V :=
      (isSubdrawing_U_inter_V hP_sub) ▸ ⟨hvj_PU, (hQ'_sub j).1 (hQ'_V j).2⟩
    exact hNo_both j ⟨huj_PV, hvj_PV⟩

/-- Verification of condition (iii) of (3.2) inside a closed disc `D ⊆ S'` where `D ∩ H'.U` is
contained in `B_bd ∪ ⋃ j, (Q' j).U` with `B_bd ⊆ discBd D`. -/
theorem dial_of_oArc_in_striped_disc
    (hS' : IsClosedSurface S')
    {H' : Drawing S'} {D B_bd : Set S'} {m' : ℕ}
    {u' v' : Fin m' → S'} {Q' : Fin m' → Drawing S'}
    (hD : IsClosedDisc D)
    (hB_bd : B_bd ⊆ discBd D)
    (hD_U : D ∩ H'.U ⊆ B_bd ∪ ⋃ j : Fin m', (Q' j).U)
    (_hQ'_D : ∀ j, (Q' j).U ⊆ D)
    (hQ'_line : ∀ j, IsLineWithEnds (Q' j).U (u' j) (v' j))
    (hQ'_sub : ∀ j, (Q' j).IsSubdrawing H')
    (hQ'_bd : ∀ j, (Q' j).U ∩ discBd D = {u' j, v' j})
    (hQ'_disj : Pairwise (fun i j => Disjoint (Q' i).U (Q' j).U))
    {F : Set S'}
    (hFD : F ⊆ D) (hF : IsOArc F) (hFU : F ∩ H'.U ⊆ H'.V) (hFV : (F ∩ H'.V).ncard ≤ 2) :
    ∃ Δ : Set S', Δ ⊆ D ∧ IsDial H' F Δ := by
  have : LocallyConnectedSpace S' := IsClosedSurface.locallyConnectedSpace hS'
  obtain ⟨Δ, ⟨hΔ_sub_D, hΔ_disc, hΔ_discBd, -, hΔ_disj_bd, -⟩, -⟩ :=
    disc_oArc D F hD hFD hF
  have hΔ_subBd : subBd Δ = F := (IsClosedDisc.subBd_eq_discBd hS' hΔ_disc).trans hΔ_discBd
  have hΔ_fr : frontier Δ = F := (subBd_eq_frontier Δ).symm.trans hΔ_subBd
  have hΔ_inter_U : (H'.interSet Δ).U = H'.U ∩ Δ :=
    (GM14.interSet_V_and_U hΔ_disc.isClosed (hΔ_subBd ▸ hFU)).2
  have hF_sub_Δ : F ⊆ Δ := hΔ_discBd ▸ Surface.discBd_subset Δ
  refine ⟨Δ, hΔ_sub_D, hΔ_disc, hΔ_subBd, ?_⟩
  by_cases hne : ((Δ \ F) ∩ H'.U).Nonempty
  · right
    obtain ⟨z₀, ⟨hz₀_Δ, hz₀_not_F⟩, hz₀_U⟩ := hne
    have hz₀_not_bdD : z₀ ∉ discBd D := Set.disjoint_left.mp hΔ_disj_bd ⟨hz₀_Δ, hz₀_not_F⟩
    have hz₀_DU : z₀ ∈ D ∩ H'.U := ⟨hΔ_sub_D hz₀_Δ, hz₀_U⟩
    have hz₀_Q : z₀ ∈ ⋃ j : Fin m', (Q' j).U := by
      rcases hD_U hz₀_DU with hzB | hzQ
      · exact (hz₀_not_bdD (hB_bd hzB)).elim
      · exact hzQ
    obtain ⟨j, hz₀_j⟩ := mem_iUnion.mp hz₀_Q
    have hQj_H'U : ∀ k, (Q' k).U ⊆ H'.U := fun k => isSubdrawing_U_subset (hQ'_sub k)
    have huj_bd : ∀ k, u' k ∈ discBd D := fun k => by
      have hmem : u' k ∈ (Q' k).U ∩ discBd D := (hQ'_bd k).symm ▸ Or.inl rfl
      exact hmem.2
    have hvj_bd : ∀ k, v' k ∈ discBd D := fun k => by
      have hmem : v' k ∈ (Q' k).U ∩ discBd D := (hQ'_bd k).symm ▸ Or.inr rfl
      exact hmem.2
    obtain ⟨a, ha, ha_range, ha0, ha1⟩ := (hQ'_line j).exists_arc
    obtain ⟨t₀, ht₀_eq⟩ : z₀ ∈ range a := ha_range ▸ hz₀_j
    let aR : ℝ → S' := extI a
    have haR_cont : Continuous aR := continuous_extI ha.1
    have haR_inj : InjOn aR (Icc (0 : ℝ) 1) := extI_injOn ha.2
    have haR_t₀ : aR t₀.val = z₀ := (extI_coe a t₀).trans ht₀_eq
    have haR_0 : aR 0 = u' j := (extI_coe a 0).trans ha0
    have haR_1 : aR 1 = v' j := (extI_coe a 1).trans ha1
    have haR_mem : ∀ t ∈ Icc (0 : ℝ) 1, aR t ∈ (Q' j).U := fun t ht => by
      rw [← ha_range]
      exact ⟨⟨t, ht⟩, (extI_of_mem a ht).symm⟩
    have hex_t₁ : ∃ t₁ ∈ Icc (0 : ℝ) t₀.val, aR t₁ ∈ F := by
      by_contra hnot
      have hnot' : ∀ t ∈ Icc (0 : ℝ) t₀.val, aR t ∉ F := fun t ht htF => hnot ⟨t, ht, htF⟩
      have hconn : IsPreconnected (aR '' Icc (0 : ℝ) t₀.val) :=
        (isConnected_Icc t₀.property.1).isPreconnected.image aR haR_cont.continuousOn
      have hdis : Disjoint (aR '' Icc (0 : ℝ) t₀.val) (frontier Δ) := by
        rw [hΔ_fr]
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨t, ht, rfl⟩ htF
        exact hnot' t ht htF
      have hsub_Δ : aR '' Icc (0 : ℝ) t₀.val ⊆ Δ :=
        GM14.subset_of_disjoint_frontier hconn hΔ_disc.isClosed hdis
          ⟨t₀.val, ⟨t₀.property.1, le_rfl⟩, rfl⟩ (haR_t₀.symm ▸ hz₀_Δ)
      have ha0_Δ : aR 0 ∈ Δ := hsub_Δ ⟨0, ⟨le_rfl, t₀.property.1⟩, rfl⟩
      have ha0_not_F : aR 0 ∉ F := hnot' 0 ⟨le_rfl, t₀.property.1⟩
      exact Set.disjoint_left.mp hΔ_disj_bd ⟨ha0_Δ, ha0_not_F⟩ (haR_0 ▸ huj_bd j)
    have hex_t₂ : ∃ t₂ ∈ Icc t₀.val 1, aR t₂ ∈ F := by
      by_contra hnot
      have hnot' : ∀ t ∈ Icc t₀.val 1, aR t ∉ F := fun t ht htF => hnot ⟨t, ht, htF⟩
      have hconn : IsPreconnected (aR '' Icc t₀.val 1) :=
        (isConnected_Icc t₀.property.2).isPreconnected.image aR haR_cont.continuousOn
      have hdis : Disjoint (aR '' Icc t₀.val 1) (frontier Δ) := by
        rw [hΔ_fr]
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨t, ht, rfl⟩ htF
        exact hnot' t ht htF
      have hsub_Δ : aR '' Icc t₀.val 1 ⊆ Δ :=
        GM14.subset_of_disjoint_frontier hconn hΔ_disc.isClosed hdis
          ⟨t₀.val, ⟨le_rfl, t₀.property.2⟩, rfl⟩ (haR_t₀.symm ▸ hz₀_Δ)
      have ha1_Δ : aR 1 ∈ Δ := hsub_Δ ⟨1, ⟨t₀.property.2, le_rfl⟩, rfl⟩
      have ha1_not_F : aR 1 ∉ F := hnot' 1 ⟨t₀.property.2, le_rfl⟩
      exact Set.disjoint_left.mp hΔ_disj_bd ⟨ha1_Δ, ha1_not_F⟩ (haR_1 ▸ hvj_bd j)
    obtain ⟨t₁, ht₁, ha_t₁_F⟩ := hex_t₁
    obtain ⟨t₂, ht₂, ha_t₂_F⟩ := hex_t₂
    have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1, ht₁.2.trans t₀.property.2⟩
    have ht₂_mem : t₂ ∈ Icc (0 : ℝ) 1 := ⟨t₀.property.1.trans ht₂.1, ht₂.2⟩
    have ht₁_lt : t₁ < t₀.val := lt_of_le_of_ne ht₁.2 fun h => hz₀_not_F (haR_t₀ ▸ h ▸ ha_t₁_F)
    have ht₂_gt : t₀.val < t₂ := lt_of_le_of_ne ht₂.1 fun h => hz₀_not_F (haR_t₀ ▸ h.symm ▸ ha_t₂_F)
    have ht₁₂ : t₁ < t₂ := ht₁_lt.trans ht₂_gt
    let u := aR t₁
    let v := aR t₂
    have huv : u ≠ v := fun h => ht₁₂.ne (haR_inj ht₁_mem ht₂_mem h)
    have hu_Qj : u ∈ (Q' j).U := haR_mem t₁ ht₁_mem
    have hv_Qj : v ∈ (Q' j).U := haR_mem t₂ ht₂_mem
    have hu_FV : u ∈ F ∩ H'.V := ⟨ha_t₁_F, hFU ⟨ha_t₁_F, hQj_H'U j hu_Qj⟩⟩
    have hv_FV : v ∈ F ∩ H'.V := ⟨ha_t₂_F, hFU ⟨ha_t₂_F, hQj_H'U j hv_Qj⟩⟩
    have hpair_sub : ({u, v} : Set S') ⊆ F ∩ H'.V := by
      rintro w (rfl | rfl)
      · exact hu_FV
      · exact hv_FV
    have hFV_eq : F ∩ H'.V = {u, v} := by
      refine (Set.eq_of_subset_of_ncard_le hpair_sub ?_
        (H'.finite_V.subset inter_subset_right)).symm
      rw [Set.ncard_pair huv]
      exact hFV
    have hFU_sub_FV : F ∩ H'.U ⊆ F ∩ H'.V := fun x hx => ⟨hx.1, hFU hx⟩
    have hFU_eq : F ∩ H'.U = {u, v} :=
      Subset.antisymm (hFU_sub_FV.trans hFV_eq.subset)
        (hFV_eq ▸ inter_subset_inter_right _ H'.V_subset_U)
    have ha_F_iff : ∀ t ∈ Icc (0 : ℝ) 1, aR t ∈ F ↔ t = t₁ ∨ t = t₂ := by
      intro t ht
      constructor
      · intro hatF
        have hat_Qj : aR t ∈ (Q' j).U := haR_mem t ht
        have hat_uv : aR t ∈ ({u, v} : Set S') := hFU_eq ▸ ⟨hatF, hQj_H'U j hat_Qj⟩
        rcases hat_uv with h1 | h2
        · exact Or.inl (haR_inj ht ht₁_mem h1)
        · exact Or.inr (haR_inj ht ht₂_mem h2)
      · rintro (rfl | rfl)
        · exact ha_t₁_F
        · exact ha_t₂_F
    have hIoo_sub_Δ : aR '' Ioo t₁ t₂ ⊆ Δ := by
      have hIoo_sub : Ioo t₁ t₂ ⊆ Icc 0 1 :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc ht₁_mem.1 ht₂_mem.2)
      have hconn : IsPreconnected (aR '' Ioo t₁ t₂) :=
        isPreconnected_Ioo.image aR haR_cont.continuousOn
      have hdis : Disjoint (aR '' Ioo t₁ t₂) (frontier Δ) := by
        rw [hΔ_fr]
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨t, ht, rfl⟩ htF
        rcases (ha_F_iff t (hIoo_sub ht)).mp htF with rfl | rfl
        · exact ht.1.ne rfl
        · exact ht.2.ne rfl
      exact GM14.subset_of_disjoint_frontier hconn hΔ_disc.isClosed hdis
        ⟨t₀.val, ⟨ht₁_lt, ht₂_gt⟩, rfl⟩ (haR_t₀.symm ▸ hz₀_Δ)
    have hIcc_sub_Δ : aR '' Icc t₁ t₂ ⊆ Δ := by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hgt1
      · exact hF_sub_Δ ha_t₁_F
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
        · exact hF_sub_Δ ha_t₂_F
        · exact hIoo_sub_Δ ⟨t, ⟨hgt1, hlt2⟩, rfl⟩
    have ha_Δ_iff : ∀ t ∈ Icc (0 : ℝ) 1, aR t ∈ Δ ↔ t ∈ Icc t₁ t₂ := by
      intro t ht
      refine ⟨fun hat_Δ => ?_, fun ht12 => hIcc_sub_Δ ⟨t, ht12, rfl⟩⟩
      constructor
      · by_contra hlt
        have hlt' : t < t₁ := lt_of_not_ge hlt
        have hI_sub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
        have hconn : IsPreconnected (aR '' Icc 0 t) :=
          (isConnected_Icc ht.1).isPreconnected.image aR haR_cont.continuousOn
        have hdis : Disjoint (aR '' Icc 0 t) (frontier Δ) := by
          rw [hΔ_fr]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨s, hs, rfl⟩ hsF
          rcases (ha_F_iff s (hI_sub hs)).mp hsF with rfl | rfl
          · linarith [hs.2]
          · linarith [hs.2, ht₁₂]
        have hsub0 : aR '' Icc 0 t ⊆ Δ :=
          GM14.subset_of_disjoint_frontier hconn hΔ_disc.isClosed hdis
            ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩ hat_Δ
        have ha0_Δ : aR 0 ∈ Δ := hsub0 ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩
        have ha0_F : aR 0 ∈ F := by
          by_contra hnot
          exact Set.disjoint_left.mp hΔ_disj_bd ⟨ha0_Δ, hnot⟩ (haR_0 ▸ huj_bd j)
        rcases (ha_F_iff 0 ⟨le_rfl, zero_le_one⟩).mp ha0_F with h1 | h2
        · linarith [ht.1]
        · linarith [ht.1, ht₁₂]
      · by_contra hgt
        have hgt' : t₂ < t := lt_of_not_ge hgt
        have hI_sub : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1
        have hconn : IsPreconnected (aR '' Icc t 1) :=
          (isConnected_Icc ht.2).isPreconnected.image aR haR_cont.continuousOn
        have hdis : Disjoint (aR '' Icc t 1) (frontier Δ) := by
          rw [hΔ_fr]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨s, hs, rfl⟩ hsF
          rcases (ha_F_iff s (hI_sub hs)).mp hsF with rfl | rfl
          · linarith [hs.1, ht₁₂]
          · linarith [hs.1]
        have hsub1 : aR '' Icc t 1 ⊆ Δ :=
          GM14.subset_of_disjoint_frontier hconn hΔ_disc.isClosed hdis
            ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩ hat_Δ
        have ha1_Δ : aR 1 ∈ Δ := hsub1 ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩
        have ha1_F : aR 1 ∈ F := by
          by_contra hnot
          exact Set.disjoint_left.mp hΔ_disj_bd ⟨ha1_Δ, hnot⟩ (haR_1 ▸ hvj_bd j)
        rcases (ha_F_iff 1 ⟨zero_le_one, le_rfl⟩).mp ha1_F with h1 | h2
        · linarith [ht.2, ht₁₂]
        · linarith [ht.2]
    have hdisj_other : ∀ k : Fin m', k ≠ j → Disjoint (Q' k).U Δ := by
      intro k hkj
      have hdis_fr : Disjoint (Q' k).U (frontier Δ) := by
        rw [hΔ_fr]
        refine Set.disjoint_left.mpr fun w hwk hwF => ?_
        have hw_uv : w ∈ ({u, v} : Set S') := hFU_eq ▸ ⟨hwF, hQj_H'U k hwk⟩
        rcases hw_uv with rfl | rfl
        · exact Set.disjoint_left.mp (hQ'_disj hkj) hwk hu_Qj
        · exact Set.disjoint_left.mp (hQ'_disj hkj) hwk hv_Qj
      refine Set.disjoint_left.mpr fun w hwk hwΔ => ?_
      obtain ⟨ψ_k, _, _⟩ := hQ'_line k
      have hconn_k : IsPreconnected (Q' k).U := by
        have hEq : (Q' k).U = range (fun s : unitInterval => (ψ_k s).val) := by
          ext x
          exact ⟨fun hx => ⟨ψ_k.symm ⟨x, hx⟩, by simp⟩, fun ⟨s, hs⟩ => hs ▸ (ψ_k s).property⟩
        rw [hEq]
        exact isPreconnected_range (continuous_subtypeVal.comp ψ_k.continuous)
      have hsub_k : (Q' k).U ⊆ Δ :=
        GM14.subset_of_disjoint_frontier hconn_k hΔ_disc.isClosed hdis_fr hwk hwΔ
      have huk_U : u' k ∈ (Q' k).U := by
        have hmem : u' k ∈ (Q' k).U ∩ discBd D := (hQ'_bd k).symm ▸ Or.inl rfl
        exact hmem.1
      have huk_F : u' k ∈ F := by
        by_contra hnot
        exact Set.disjoint_left.mp hΔ_disj_bd ⟨hsub_k huk_U, hnot⟩ (huj_bd k)
      exact Set.disjoint_left.mp hdis_fr huk_U (hΔ_fr.symm ▸ huk_F)
    have hU_eq_pieceA : (H'.interSet Δ).U = range (pieceA a t₁ t₂) := by
      rw [hΔ_inter_U, range_pieceA a ht₁_mem.1 ht₁₂.le ht₂_mem.2]
      ext x
      constructor
      · rintro ⟨hxU, hxΔ⟩
        rcases hD_U ⟨hΔ_sub_D hxΔ, hxU⟩ with hxB | hxQ
        · have hxF : x ∈ F := by
            by_contra hnot
            exact Set.disjoint_left.mp hΔ_disj_bd ⟨hxΔ, hnot⟩ (hB_bd hxB)
          have hx_uv : x ∈ ({u, v} : Set S') := hFU_eq ▸ ⟨hxF, hxU⟩
          rcases hx_uv with rfl | rfl
          · exact ⟨t₁, ⟨le_rfl, ht₁₂.le⟩, rfl⟩
          · exact ⟨t₂, ⟨ht₁₂.le, le_rfl⟩, rfl⟩
        · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxQ
          by_cases hkj : k = j
          · subst hkj
            obtain ⟨t, rfl⟩ : x ∈ range a := ha_range ▸ hxk
            have ht_Icc : t.val ∈ Icc (0 : ℝ) 1 := t.property
            have haR_t : aR t.val = a t := extI_coe a t
            exact ⟨t.val, (ha_Δ_iff t.val ht_Icc).mp (haR_t.symm ▸ hxΔ), haR_t⟩
          · exact (Set.disjoint_left.mp (hdisj_other k hkj) hxk hxΔ).elim
      · rintro ⟨t, ht, rfl⟩
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht₁_mem.1.trans ht.1, ht.2.trans ht₂_mem.2⟩
        exact ⟨hQj_H'U j (haR_mem t ht_mem), hIcc_sub_Δ ⟨t, ht, rfl⟩⟩
    have hLine_U : IsLineWithEnds (H'.interSet Δ).U u v := by
      rw [hU_eq_pieceA]
      have h := (isArcMap_pieceA ha ht₁_mem.1 ht₁₂ ht₂_mem.2).isLineWithEnds
      rwa [pieceA_zero, pieceA_one] at h
    have hu_interV : u ∈ (H'.interSet Δ).V := by
      rw [interSet_V_of_isClosed H' hΔ_disc.isClosed]
      exact ⟨hu_FV.2, hF_sub_Δ hu_FV.1⟩
    have hv_interV : v ∈ (H'.interSet Δ).V := by
      rw [interSet_V_of_isClosed H' hΔ_disc.isClosed]
      exact ⟨hv_FV.2, hF_sub_Δ hv_FV.1⟩
    exact ⟨u, v, huv, hFV_eq,
      GM16.drawing_isPathBetween_of_isLine_U hLine_U huv hu_interV hv_interV⟩
  · left
    rw [not_nonempty_iff_eq_empty] at hne
    intro x ⟨hxΔ, hxU⟩
    by_contra hx_not_F
    exact Set.eq_empty_iff_forall_notMem.mp hne x ⟨⟨hxΔ, hx_not_F⟩, hxU⟩

end StripedDisc

end PaperLib.GraphMinor.GM15
