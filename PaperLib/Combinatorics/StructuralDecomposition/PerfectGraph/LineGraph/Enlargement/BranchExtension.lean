/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.AddedEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.Colouring
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.Connectivity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.K33Enlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.LongTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.Promotion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.SixVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.MinDegreeThree
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The enlarged skeleton and its appearance

Let `H` be a subdivision of a 3-connected graph `J`, and let `D` be `H` with a new track between two
vertices on no common branch. This file shows that the skeleton with the new edge is an enlargement
`J'` of `J` subdivided by `D`. It also shows that `D` is bipartite when `L(D)` appears in a Berge
graph, and that the enlarged appearance is nondegenerate when `J'` is `K₃,₃`.

## Main results

* `exists_enlargement_of_branchExtension`: the enlarged skeleton
* `isBipartite_of_branchExtension`: the new graph is bipartite
* `nondegenerate_of_branchExtension`: the enlarged appearance is nondegenerate

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W Z : Type*}

private theorem list_eq_nil_of_not_ne_nil {A : Type*} (l : List A)
    (h : ¬ l ≠ []) : l = [] := by
  by_cases heq : l = []
  · exact heq
  · exact (h heq).elim

private theorem exists_mem_of_ne_nil {A : Type*} {l : List A} (h : l ≠ []) :
    ∃ a, a ∈ l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a l => exact ⟨a, by simp⟩

private theorem finTwo_not_three_pairwise (a b c : Fin 2) :
    ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

/-- Two vertices of a subdivision that lie on no common branch are distinct and nonadjacent. -/
theorem ne_and_not_adj_of_no_common_branch [Finite U] [Finite W]
    (J : SimpleGraph U) (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsSubdivision J H) (c₁ c₂ : W)
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    c₁ ≠ c₂ ∧ ¬ H.Adj c₁ c₂ := by
  have := Fintype.ofFinite U
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ
  have hbvLower : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices
      hι htrack hlen hdisj hnew hdeg
  have hbvUpper : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range
      htrack hrev hdisj hcover hedges
  have hbranch : ∀ u v : U, (huv : J.Adj u v) → IsBranch H (T u v) := by
    intro u v huv
    apply isBranch_of_ends_branch
      (htrack u v huv) (fun h => huv.ne (hι h))
    · intro w hw hwb
      exact hnew u v huv w hw (hbvUpper hwb)
    · exact hbvLower ⟨u, rfl⟩
    · exact hbvLower ⟨v, rfl⟩
  have hc₁ne : c₁ ≠ c₂ := by
    intro heq
    subst c₂
    rcases hcover c₁ with ⟨u, hu⟩ | ⟨u, v, huv, hc⟩
    · obtain ⟨v, huv⟩ :=
        exists_adj_of_three_connected J hJ u
      apply hnb
      refine ⟨T u v, hbranch u v huv, ?_, ?_⟩
      · rw [hu]
        exact List.mem_of_mem_head? (htrack u v huv).2.1
      · rw [hu]
        exact List.mem_of_mem_head? (htrack u v huv).2.1
    · apply hnb
      refine ⟨T u v, hbranch u v huv, ?_, ?_⟩
      · exact mem_track_of_mem_trackInterior hc
      · exact mem_track_of_mem_trackInterior hc
  refine ⟨hc₁ne, ?_⟩
  intro hc₁c₂
  have hedge : s(c₁, c₂) ∈ H.edgeSet :=
    (SimpleGraph.mem_edgeSet H).mpr hc₁c₂
  rw [hedges] at hedge
  simp only [Set.mem_iUnion] at hedge
  obtain ⟨u, v, huv, heT⟩ := hedge
  have hends := mem_of_mem_trackEdges heT
  exact hnb ⟨T u v, hbranch u v huv, hends.1, hends.2⟩

/-- Let `H` be a subdivision of a 3-connected graph `J`, and let `D` be `H` with a new track between
`c₁` and `c₂`, which lie on no common branch. Then `D` is a subdivision of some enlargement `J'` of
`J`, and if `J'` is `K₃,₃` then `J` is `K₄`. -/
theorem exists_enlargement_of_branchExtension [Finite U] [Finite W] [Finite Z]
    (J : SimpleGraph U) (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsSubdivision J H) (c₁ c₂ : W)
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (D : SimpleGraph Z) (rho : W → Z) (p : List Z)
    (hext : IsBranchExtension H c₁ c₂ D rho p) :
    ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement J J' ∧ IsSubdivision J' D ∧
        (Nonempty (J' ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
          Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have := Fintype.ofFinite Z
  classical
  have hc := ne_and_not_adj_of_no_common_branch J hJ H hsub c₁ c₂ hnb
  obtain ⟨m, B, a, b, ι, T, hJB, hs, ha, hb, hcover, hnbB⟩ :=
    promotion_of_no_common_branch
      J hJ H hsub c₁ c₂ hc.1 hnb
  have hab := ne_and_not_adj_of_no_common_branch J hJ B hJB a b hnbB
  have hcyclic : CyclicallyThreeConnected B :=
    ⟨Fintype.card U, J.overFin rfl,
      isKConnected_of_iso (J.overFinIso rfl)
          hJ,
      isSubdivision_of_iso_base
        (J.overFinIso rfl) hJB⟩
  let J' := B ⊔ SimpleGraph.edge a b
  have hJ' : IsKConnected J' 3 :=
    isKConnected_sup_edge_of_no_common_branch
      B hcyclic a b hab.1 hcover hnbB
  have henl : IsJEnlargement J J' := by
    refine ⟨hJ', ?_⟩
    let S : J'.Subgraph := SimpleGraph.toSubgraph B (show B ≤ J' from le_sup_left)
    refine ⟨S, ?_, m, B, hJB, ?_⟩
    · intro htop
      have hadj : S.Adj a b := by
        rw [htop]
        exact Or.inr (by simp [SimpleGraph.edge_adj, hab.1])
      exact hab.2 hadj
    · exact ⟨(SimpleGraph.toSubgraph B (show B ≤ J' from le_sup_left)).spanningCoeEquivCoeOfSpanning
        (SimpleGraph.toSubgraph.isSpanning B (show B ≤ J' from le_sup_left)) |>.symm⟩
  have hext' : IsBranchExtension H (ι a) (ι b) D rho p := by
    rwa [ha, hb]
  refine ⟨m, J', henl, ?_, ?_⟩
  · exact isSubdivision_sup_edge_of_branchExtension
      B H ι T hs a b hab.1 hab.2 D rho p hext'
  · exact nonempty_iso_k4_of_enlargement_k33 J hJ J' henl

/-- Let `G` be Berge, let `H` be a bipartite subdivision of a 3-connected graph `J`, and let `D` be
`H` with a new track between two vertices on no common branch. If `L(D)` is isomorphic to an induced
subgraph of `G`, then `D` is bipartite. -/
theorem isBipartite_of_branchExtension [Finite V] [Finite U]
    [Finite W] [Finite Z]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsBipartiteSubdivision J H) (c₁ c₂ : W)
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (D : SimpleGraph Z) (rho : W → Z) (p : List Z)
    (hext : IsBranchExtension H c₁ c₂ D rho p)
    (K' : Set V) (psi : D.lineGraph ≃g G.induce K') :
    D.IsBipartite := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have := Fintype.ofFinite Z
  classical
  have hc := ne_and_not_adj_of_no_common_branch J hJ H hsub.1 c₁ c₂ hnb
  have hcyclic : CyclicallyThreeConnected H :=
    ⟨Fintype.card U, J.overFin rfl,
      isKConnected_of_iso (J.overFinIso rfl)
          hJ,
      isSubdivision_of_iso_base
        (J.overFinIso rfl) hsub.1⟩
  obtain ⟨r, hr, hrlen⟩ :=
    exists_long_track
      hcyclic c₁ c₂ hc.1 hc.2 hnb
  obtain ⟨col⟩ :=
    exists_boolColoring_of_isBipartite
        hsub.2
  exact bipartite_of_parity hext
      col
    (even_trackLength_iff_of_branchExtension
      hG hext hc.2 hr hrlen psi col)

/-- A proper enlargement of a 3-connected graph cannot itself be `K₄`. -/
private theorem enlargementNotK4 [Finite U] {m : ℕ} (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (J' : SimpleGraph (Fin m))
    (henl : IsJEnlargement J J') :
    ¬ Nonempty (J' ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have := Fintype.ofFinite U
  classical
  intro hJ'4
  obtain ⟨isoJ'4⟩ := hJ'4
  obtain ⟨hJ'3, S, hSne, nD, Dg, hDsub, ⟨φD⟩⟩ := henl
  have hcardU : 3 < Fintype.card U := hJ.1.trans_eq Nat.card_eq_fintype_card
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R, hRsub⟩ :=
    exists_k4_subdivision_subgraph_of_min_degree_three
      J (three_le_degree_of_three_connected J
          hJ)
  have hmapinj : Function.Injective
      (Sym2.map (Subtype.val : R.verts → U)) :=
    Sym2.map.injective Subtype.val_injective
  have himage : Sym2.map (Subtype.val : R.verts → U) '' R.coe.edgeSet ⊆ J.edgeSet := by
    rintro e ⟨f, hf, rfl⟩
    induction f using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk]
      exact (SimpleGraph.mem_edgeSet J).mpr
        (R.adj_sub ((SimpleGraph.mem_edgeSet R.coe).mp hf))
  have hRle : R.coe.edgeSet.ncard ≤ J.edgeSet.ncard := by
    calc
      R.coe.edgeSet.ncard =
          (Sym2.map (Subtype.val : R.verts → U) '' R.coe.edgeSet).ncard :=
        (Set.ncard_image_of_injective _ hmapinj).symm
      _ ≤ J.edgeSet.ncard := Set.ncard_le_ncard himage (Set.toFinite _)
  have h0 : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard ≤ R.coe.edgeSet.ncard :=
    edgeSet_ncard_le_of_isSubdivision
      (⊤ : SimpleGraph (Fin 4)) R.coe hRsub
  have h1 : J.edgeSet.ncard ≤ Dg.edgeSet.ncard :=
    edgeSet_ncard_le_of_isSubdivision J Dg
        hDsub
  have h2 : Dg.edgeSet.ncard < J'.edgeSet.ncard :=
    edgeSet_ncard_lt_of_ne_top
      J' hJ'3 S hSne Dg φD
  have h3 : J'.edgeSet.ncard = (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr isoJ'4.mapEdgeSet
  omega

/-- A bipartite subdivision of `K₄` has at least six vertices. -/
private theorem six_le_card_of_bipartite_k4_subdivision [Finite U] [Fintype W]
    (J : SimpleGraph U) (H : SimpleGraph W)
    (hJ4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hH : IsBipartiteSubdivision J H) : 6 ≤ Fintype.card W := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨e⟩ := hJ4
  have hsub4 : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H :=
    isSubdivision_of_iso_base e hH.1
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub4
  have htop : ∀ u v : Fin 4, u ≠ v → (⊤ : SimpleGraph (Fin 4)).Adj u v := fun u v huv => by
    simpa using huv
  have hrangeCard : (Set.range ι).ncard = 4 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hι, Set.ncard_univ]
    simp
  by_contra hcard
  have hcardLe : Fintype.card W ≤ 5 := by omega
  have noTwoInteriors : ∀ (u v a b : Fin 4), u ≠ v → a ≠ b →
      s(u, v) ≠ s(a, b) → trackInterior (T u v) ≠ [] →
        trackInterior (T a b) ≠ [] → False := by
    intro u v a b huv hab hpairs huvi habi
    obtain ⟨w, hw⟩ := exists_mem_of_ne_nil huvi
    obtain ⟨z, hz⟩ := exists_mem_of_ne_nil habi
    have hwnew : w ∉ Set.range ι := hnew u v (htop u v huv) w hw
    have hznew : z ∉ Set.range ι := hnew a b (htop a b hab) z hz
    have hzT : z ∈ T a b :=
      mem_track_of_mem_trackInterior hz
    have hwz : w ≠ z := by
      intro hwzeq
      exact hdisj u v a b (htop u v huv) (htop a b hab) hpairs w hw (hwzeq ▸ hzT)
    have hwinsert : w ∉ (insert z (Set.range ι) : Set W) := by
      intro hmem
      exact hmem.elim hwz hwnew
    have hsetCard : (insert w (insert z (Set.range ι)) : Set W).ncard = 6 := by
      rw [Set.ncard_insert_of_notMem hwinsert (Set.toFinite _),
        Set.ncard_insert_of_notMem hznew (Set.toFinite _), hrangeCard]
    have hle := Set.ncard_le_ncard
      (Set.subset_univ (insert w (insert z (Set.range ι)) : Set W)) (Set.toFinite _)
    rw [hsetCard, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    omega
  have emptyOther : ∀ (u v a b : Fin 4), u ≠ v → a ≠ b →
      s(u, v) ≠ s(a, b) → trackInterior (T u v) ≠ [] →
        trackInterior (T a b) = [] := by
    intro u v a b huv hab hpairs hint
    apply list_eq_nil_of_not_ne_nil
    intro hint'
    exact noTwoInteriors u v a b huv hab hpairs hint hint'
  have directAdj : ∀ (u v : Fin 4), u ≠ v → trackInterior (T u v) = [] →
      H.Adj (ι u) (ι v) := by
    intro u v huv hinter
    have ht := htrack u v (htop u v huv)
    have htwo : 2 ≤ (T u v).length := by
      have := hlen u v (htop u v huv)
      simp only [trackLength] at this
      omega
    have hinterLen : (trackInterior (T u v)).length = 0 := by simp [hinter]
    have hlenTwo : (T u v).length = 2 := by
      simp only [trackInterior, List.length_dropLast, List.length_tail] at hinterLen
      omega
    have hadj := ht.1.2.2 0 (by omega)
    have hfirst : (T u v)[0]'(by omega) = ι u :=
      track_head ht (by omega)
    have hlast : (T u v)[1]'(by omega) = ι v := by
      have h := track_getLast ht (by omega)
      simpa [hlenTwo] using h
    rwa [hfirst, hlast] at hadj
  obtain ⟨color, hcolor⟩ := hH.2
  have noTriangle : ∀ a b c : Fin 4,
      H.Adj (ι a) (ι b) → H.Adj (ι b) (ι c) → H.Adj (ι c) (ι a) → False := by
    intro a b c hab hbc hca
    exact finTwo_not_three_pairwise (color (ι a)) (color (ι b)) (color (ι c))
      ⟨hcolor hab, hcolor hbc, hcolor hca⟩
  by_cases h01 : trackInterior (T 0 1) ≠ []
  · have h02 := emptyOther 0 1 0 2 (by decide) (by decide) (by decide) h01
    have h23 := emptyOther 0 1 2 3 (by decide) (by decide) (by decide) h01
    have h30 := emptyOther 0 1 3 0 (by decide) (by decide) (by decide) h01
    exact noTriangle 0 2 3
      (directAdj 0 2 (by decide) h02)
      (directAdj 2 3 (by decide) h23)
      (directAdj 3 0 (by decide) h30)
  · have he01 := list_eq_nil_of_not_ne_nil _ h01
    by_cases h02 : trackInterior (T 0 2) ≠ []
    · have h13 := emptyOther 0 2 1 3 (by decide) (by decide) (by decide) h02
      have h30 := emptyOther 0 2 3 0 (by decide) (by decide) (by decide) h02
      exact noTriangle 0 1 3
        (directAdj 0 1 (by decide) he01)
        (directAdj 1 3 (by decide) h13)
        (directAdj 3 0 (by decide) h30)
    · have he02 := list_eq_nil_of_not_ne_nil _ h02
      by_cases h12 : trackInterior (T 1 2) ≠ []
      · have h13 := emptyOther 1 2 1 3 (by decide) (by decide) (by decide) h12
        have h30 := emptyOther 1 2 3 0 (by decide) (by decide) (by decide) h12
        exact noTriangle 0 1 3
          (directAdj 0 1 (by decide) he01)
          (directAdj 1 3 (by decide) h13)
          (directAdj 3 0 (by decide) h30)
      · have he12 := list_eq_nil_of_not_ne_nil _ h12
        exact noTriangle 0 1 2
          (directAdj 0 1 (by decide) he01)
          (directAdj 1 2 (by decide) he12)
          (directAdj 2 0 (by decide) (by
            rw [hrev 0 2 (htop 0 2 (by decide))]
            simpa [trackInterior_reverse]
              using he02))

/-- **Deleting the added branch from a `K₃,₃` extension leaves a degenerate `K₄`
subdivision.** -/
private theorem k33ExtensionForcesOldDegenerate [Finite U] [Finite W] [Finite Z]
    (J : SimpleGraph U) (H : SimpleGraph W) (hsub : IsBipartiteSubdivision J H)
    (c₁ c₂ : W) (D : SimpleGraph Z) (rho : W → Z) (p : List Z)
    (hext : IsBranchExtension H c₁ c₂ D rho p)
    (hJ4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hD33 : Nonempty (D ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    DegenerateAppearance J H := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have := Fintype.ofFinite Z
  obtain ⟨isoD33⟩ := hD33
  have hZcard : Fintype.card Z = 6 := by
    have h := Fintype.card_congr isoD33.toEquiv
    simpa using h
  have hWle : Fintype.card W ≤ 6 := by
    have h := Fintype.card_le_of_injective rho hext.inj
    omega
  have hWge : 6 ≤ Fintype.card W :=
    six_le_card_of_bipartite_k4_subdivision J H hJ4 hsub
  have hWcard : Fintype.card W = 6 := by omega
  exact degenerateAppearance_of_six_vertices
    J H hJ4 hsub (Nat.card_eq_fintype_card.trans hWcard)

/-- Let `D` be `H` with a new track between two vertices on no common branch, and suppose `D`
subdivides an enlargement `J'` of the 3-connected graph `J`. Then the appearance given by `D` is
nondegenerate whenever it needs to be: `J'` is not `K₄`, and if `J'` is `K₃,₃` the degenerate case
cannot occur. -/
theorem nondegenerate_of_branchExtension [Finite U] [Finite W] [Finite Z] {m : ℕ}
    (J : SimpleGraph U) (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsSubdivision J H) (c₁ c₂ : W)
    (D : SimpleGraph Z) (rho : W → Z) (p : List Z)
    (hext : IsBranchExtension H c₁ c₂ D rho p)
    (J' : SimpleGraph (Fin m)) (henl : IsJEnlargement J J')
    (hclass : Nonempty (J' ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateAppearance J H) :
    NondegenerateAppearance J' D := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have := Fintype.ofFinite Z
  intro hdeg
  rcases hdeg with h4 | h33
  · exact enlargementNotK4 J hJ J' henl h4.1
  · have hJ4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := hclass h33.2.1
    exact hnd hJ4
      (k33ExtensionForcesOldDegenerate J H ⟨hsub,
        SimpleGraph.Colorable.of_hom
          ({ toFun := rho, map_rel' := by
              intro a b hab
              exact hext.oldAdj a b hab } : H →g D)
          (by
            obtain ⟨isoD33⟩ := h33.2.2
            exact SimpleGraph.Colorable.of_hom isoD33.toHom
              k33_bipartite)⟩
        c₁ c₂ D rho p hext hJ4 h33.2.2)

end PaperLib.PerfectGraph
