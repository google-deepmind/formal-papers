/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.NonlocalPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.VertexAttachmentTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.Incidence
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.NondegenerateChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Saturation.OneEdgeBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.SixOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# The saturation theorem for strip systems

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose the
system is nondegenerate if `J` is `K₄`. Let `X` be the set of neighbours of a vertex `y` outside the
system. This file states that if `X` saturates the line graph formed by one choice of rungs, then
`X` saturates the strip system, or some `J`-enlargement has a nondegenerate appearance, or `J` is
`K₄` and some appearance of `J` is overshadowed.

Suppose that `X` does not saturate the strip system. Then some choice of rungs is not saturated.
Changing a saturated choice into this one, one edge at a time, gives two choices `R` and `R'` that
differ on only one edge `ab`, where `R` is saturated and `R'` is not. Let `R'` form `L(H')`. We
apply the theorem on edge sets with no even track to the edges of `H'` that are sent into `X`. If
these are the edges at two vertices that are not on a common branch, then `y` gives an enlargement,
unless `J` is `K₄` and `R'` forms a degenerate line graph. Otherwise at most two branch-vertices of
`H'` have two edges sent into `X`. Every vertex of `J` other than `a` and `b` gives such a
branch-vertex, since `R` is saturated and agrees with `R'` there. So `J` has only four vertices, and
it is `K₄`. The theorem then gives a branch of odd length such that the edges sent into `X`, apart
from those of the branch, are the edges at its ends. If the branch has length at least three, then
`y` shows that this appearance is overshadowed. If the branch has one edge, then `R` forms a
degenerate line graph. In the cases with a degenerate line graph some appearance is overshadowed,
since the strip system is nondegenerate.

## Main results

* `saturatesStripSystem_or_enlargement_or_overshadowed`: the saturation theorem for strip systems

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {R R' : U → U → List V} {X : Set V} {y : V} {a b : U}

/-- If at most one vertex of the rungs in `N u` lies outside `X`, then at least two of them lie in
`X`, since the rungs at `u` have at least three different ends in `N u`. -/
private theorem nontrivial_inter_of_subsingleton [Finite V] [Finite U] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R) {u : U}
    (h : ((N u ∩ rungUnion J R) \ X).Subsingleton) : (N u ∩ rungUnion J R ∩ X).Nontrivial := by
  have hend : ∀ v : J.neighborSet u, ∃ x : ↥(N u ∩ rungUnion J R), (x : V) ∈ S u v := by
    rintro ⟨v, huv⟩
    obtain ⟨x, hxR, hxS, hxN, -⟩ := (hR.isUVRung u v huv).exists_head
    exact ⟨⟨x, hxN, mem_rungUnion.mpr ⟨u, v, huv, hxR⟩⟩, hxS⟩
  choose f hf using hend
  have hinj : Function.Injective f := fun v w hvw => Subtype.ext
    (hSN.eq_of_mem_stripSystemNuv v.property w.property ⟨(f v).property.1, hf v⟩
      ⟨(f v).property.1, hvw ▸ hf w⟩)
  have h₁ := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h₁
  have h₂ := hJ.three_le_ncard_neighborSet u
  have h₃ := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N u ∩ rungUnion J R) X
  have h₄ := Set.ncard_le_one_iff_subsingleton.mpr h
  exact Set.one_lt_ncard_iff_nontrivial.mp (by omega)

/-- Let a choice of rungs in a Berge graph form `L(H)`. Then `NoEvenTrackFinalOutcome` holds for the
edges of `H` sent to neighbours of `y`. -/
private theorem noEvenTrackFinalOutcome_of_formsLineGraph [Finite U] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) {n : ℕ} {H : SimpleGraph (Fin n)}
    (hForms : FormsLineGraph G J S N R H) (φ : H.lineGraph ≃g G.induce (rungUnion J R)) (y : V) :
    NoEvenTrackFinalOutcome H (edgePreimage φ (G.neighborSet y)) := by
  have := Fintype.ofFinite U
  have eJ := J.overFinIso rfl
  have hc3 : CyclicallyThreeConnected H :=
    ⟨_, _, eJ.isVertexConnected_iff.mpr hJ,
      hForms.isAppearance.isBipartiteSubdivision.1.of_iso_base eJ⟩
  exact (noEvenTrack_outcomes_and_count H hForms.isAppearance.isBipartiteSubdivision.2 hc3
    (edgePreimage φ (G.neighborSet y)) edgePreimage_subset_edgeSet
    (noEvenTrackBetweenEdges_of_vertex hG φ)).2

/-- Let `q` be a branch of odd length at least three with ends `b₁` and `b₂`. Suppose that every
edge at `b₁` or `b₂` that is not on `q` is sent to a neighbour of `y`. Then the appearance is
overshadowed. -/
private theorem isOvershadowedAppearance_of_branch {W : Type*} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {q : List W} {b₁ b₂ : W} (hq : IsBranch H q)
    (hqab : IsTrackFrom H q b₁ b₂) (hodd : Odd (pathLength q)) (hlen : 3 ≤ pathLength q)
    (hE : (H.incidenceSet b₁ ∪ H.incidenceSet b₂) \ trackEdges q ⊆
      edgePreimage φ (G.neighborSet y)) : IsOvershadowedAppearance G H K φ := by
  have hq2 : 2 ≤ q.length := by
    rw [pathLength] at hlen
    omega
  -- an edge at `b₁` or `b₂` that is not sent to a neighbour of `y` lies on `q`
  have hmem : ∀ e, e ∈ H.incidenceSet b₁ ∪ H.incidenceSet b₂ →
      e ∉ edgePreimage φ (G.neighborSet y) → e ∈ trackEdges q :=
    fun e he hey => not_not.mp fun h => hey (hE ⟨he, h⟩)
  refine ⟨q, b₁, b₂, y, hq, hqab, hodd, hlen, fun e he f hf => ?_, fun e he f hf => ?_⟩
  · exact (hqab.edge_eq_firstTrackEdge hq2 (hmem e (Or.inl he.1) he.2) he.1.2).trans
      (hqab.edge_eq_firstTrackEdge hq2 (hmem f (Or.inl hf.1) hf.2) hf.1.2).symm
  · exact (hqab.edge_eq_lastTrackEdge hq2 (hmem e (Or.inr he.1) he.2) he.1.2).trans
      (hqab.edge_eq_lastTrackEdge hq2 (hmem f (Or.inr hf.1) hf.2) hf.1.2).symm

/-- Let `R` and `R'` be choices of rungs that agree on every edge of `J` other than `ab`. Suppose
that for each `u`, a vertex `y` outside the system misses at most one vertex of `R` in `N u`, and
that this fails for `R'`. Then some `J`-enlargement has a nondegenerate appearance, or `J` is
isomorphic to `K₄` and some appearance of `J` is overshadowed. -/
private theorem enlargement_or_overshadowed_of_adjacent_choices [Finite V] [Finite U]
    (hG : IsBerge G) (hJ : J.IsVertexConnected 3) (hSN : IsJStripSystem G J S N)
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N)
    (hy : y ∉ stripSystemVertices J S) (hab : J.Adj a b) (hR : RungChoice G J S N R)
    (hR' : RungChoice G J S N R')
    (hsat : ∀ u, ((N u ∩ rungUnion J R) \ G.neighborSet y).Subsingleton)
    (hunsat : ¬ ∀ u, ((N u ∩ rungUnion J R') \ G.neighborSet y).Subsingleton)
    (hagree : ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v) :
    HasNondegenerateEnlargement G J ∨
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ HasOvershadowedAppearance G J) := by
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN hR
  obtain ⟨n', H', hForms'⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN hR'
  obtain ⟨φ⟩ := hForms'.isAppearance.nonempty_iso
  -- if some choice of rungs is degenerate, then some appearance of `J` is overshadowed
  have hover : ∀ {m : ℕ} {A : SimpleGraph (Fin m)} {T : U → U → List V},
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → FormsLineGraph G J S N T A →
        DegenerateAppearance J A → HasOvershadowedAppearance G J := fun hK4 hA hdeg =>
    not_not.mp fun hno =>
      nondegenerateAppearance_of_formsLineGraph hG hJ hSN (hnd hK4) hno hA hdeg
  -- at a vertex other than `a` and `b`, the two choices of rungs have the same ends
  have hfork : ∀ u, u ≠ a → u ≠ b →
      (N u ∩ rungUnion J R' ∩ G.neighborSet y).Nontrivial := by
    refine fun u hua hub => (nontrivial_inter_of_subsingleton hJ hSN hR (hsat u)).mono ?_
    rintro x ⟨⟨hxN, hxR⟩, hyx⟩
    obtain ⟨v, huv, hx⟩ := hR.exists_mem_of_mem_N hSN hxR hxN
    rw [hagree u v huv fun he => (Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left u v)).elim hua hub] at hx
    exact ⟨⟨hxN, mem_rungUnion.mpr ⟨u, v, huv, hx⟩⟩, hyx⟩
  rcases noEvenTrackFinalOutcome_of_formsLineGraph hG hJ hForms' φ y with
    (hs | ⟨c₁, c₂, -, hnb, hstars⟩) | ⟨hle, hbranch⟩
  · exact absurd ((saturatesLineGraph_iff_subsingleton hJ hSN hForms' φ _).mp hs) hunsat
  · by_cases hdeg : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H'
    · exact Or.inr ⟨hdeg.1, hover hdeg.1 hForms' hdeg.2⟩
    · exact Or.inl (exists_enlargement_of_vertex_on_two_stars hG hJ hForms'.isAppearance φ
        (fun h => hy (rungUnion_subset_stripSystemVertices hForms'.isUVRung h)) hnb hstars
        fun hK4 h => hdeg ⟨hK4, h⟩)
  -- the vertices other than `a` and `b` give branch-vertices with two edges sent into `X`
  obtain ⟨ι, hι⟩ := exists_incidence_dictionary hJ hSN hForms' φ
  have hbig := Set.ncard_le_ncard (s := ι '' {a, b}ᶜ) (fun w ⟨u, hu, hw⟩ => hw ▸
    ⟨hι.mem_branchVertices u, (nontrivial_incidenceSet_iff (hι.mem_iff u)).mpr
      (hfork u (fun h => hu (Or.inl h)) fun h => hu (Or.inr h))⟩ :
        ι '' {a, b}ᶜ ⊆ bigBranchVertices H' (edgePreimage φ (G.neighborSet y))) (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ hι.injective] at hbig
  have hle' : (bigBranchVertices H' (edgePreimage φ (G.neighborSet y))).ncard ≤ 2 :=
    (Set.encard_le_coe_iff_finite_ncard_le.mp hle).2
  have hcompl := Set.ncard_add_ncard_compl ({a, b} : Set U)
  rw [Set.ncard_pair hab.ne] at hcompl
  have hcard : 4 ≤ Nat.card U := hJ.add_one_le_natCard
  have hK4 := hJ.nonempty_iso_top_of_natCard_eq_four (by omega)
  obtain ⟨q, b₁, b₂, hq, hqab, hodd, hE⟩ := hbranch (by
    rw [← (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast (by omega : (bigBranchVertices H' _).ncard = 2))
  refine Or.inr ⟨hK4, ?_⟩
  by_cases hlen : 3 ≤ pathLength q
  · exact ⟨n', H', _, φ, hForms'.isAppearance, isOvershadowedAppearance_of_branch hq hqab hodd hlen
      (hE.superset.trans Set.sdiff_subset)⟩
  · have hqE : trackEdges q = {s(b₁, b₂)} := hqab.trackEdges_eq_singleton_of_length_one (by
      obtain ⟨k, hk⟩ := hodd
      omega)
    refine hover hK4 hForms (degenerate_of_one_edge_branch hG hJ hSN hK4 hForms hForms' φ hab.ne
      hagree hy hsat hfork (s := b₁) (t := b₂) (hqab.isTrackList.trackEdges_subset_edgeSet
        (hqE.superset rfl)) fun e he hne => ?_)
    have h := Set.ext_iff.mp hE e
    rw [hqE, Set.mem_sdiff, Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left hne,
      and_iff_left hne] at h
    exact (⟨fun h => ⟨he, h⟩, fun ⟨_, h⟩ => h⟩ : _ ↔ e ∈ edgePreimage φ (G.neighborSet y)).trans
      (h.trans (or_congr (and_iff_right he) (and_iff_right he)))

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose
the system is nondegenerate if `J` is isomorphic to `K₄`. Let `y` be a vertex outside the system,
and let some choice of rungs form a line graph `L(H)` that the neighbours of `y` saturate. Then the
neighbours of `y` saturate the strip system, or some `J`-enlargement has a nondegenerate appearance
in `G`, or `J` is isomorphic to `K₄` and some appearance of `J` in `G` is overshadowed. This is
statement 8.4 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem saturatesStripSystem_or_enlargement_or_overshadowed [Finite V] [Finite U] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hSN : IsJStripSystem G J S N)
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N)
    (hy : y ∉ stripSystemVertices J S) {n : ℕ} {H : SimpleGraph (Fin n)}
    (hForms : FormsLineGraph G J S N R H) (φ : H.lineGraph ≃g G.induce (rungUnion J R))
    (hsat : SaturatesLineGraph H (edgePreimage φ (G.neighborSet y))) :
    SaturatesStripSystem J S N (G.neighborSet y) ∨ HasNondegenerateEnlargement G J ∨
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ HasOvershadowedAppearance G J) := by
  refine or_iff_not_imp_left.mpr fun hSS => ?_
  -- some choice of rungs has two vertices in one set `N u` that are not adjacent to `y`
  rw [hSN.saturatesStripSystem_iff_rungChoice] at hSS
  simp only [not_forall] at hSS
  obtain ⟨R₁, hR₁, u, hu⟩ := hSS
  -- two choices of rungs that differ on one edge of `J`, the first saturated and the second not
  obtain ⟨a, b, R, R', hab, hR, hR', hSat, hUnsat, hagree⟩ := exists_adjacent_rungChoices
    (P := fun R => ∀ u : U, ((N u ∩ rungUnion J R) \ G.neighborSet y).Subsingleton)
    (fun R R' h hP u => by
      have := hP u
      rwa [rungUnion_congr h] at this)
    (rungChoice_of_formsLineGraph hJ hSN hForms) hR₁
    ((saturatesLineGraph_iff_subsingleton hJ hSN hForms φ _).mp hsat) fun h => hu (h u)
  exact enlargement_or_overshadowed_of_adjacent_choices hG hJ hSN hnd hy hab hR hR' hSat hUnsat
    hagree

end PaperLib.PerfectGraph
