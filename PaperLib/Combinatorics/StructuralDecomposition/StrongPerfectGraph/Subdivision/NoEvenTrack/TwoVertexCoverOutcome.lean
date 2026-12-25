/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EdgeCover
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EdgesAtTwoVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EndColours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.ThreeDisjointEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.PairComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.SmallSeparation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Edge sets that no single branch meets

Let `X` be a set of edges of a cyclically 3-connected bipartite graph `H` such that no even track of
length at least four has its two end edges in `X` and no other edge in `X`. Suppose that `X` has two
disjoint edges, that no branch of `H` meets every edge of `X`, and that `X` does not saturate the
line graph of `H`. Then `X` is the set of all edges at two vertices `c₁, c₂`.

Some branch-vertex `b` has two edges outside `X`. Let `A` be the component of `b` in `H` without the
edges of `X`. No three pairwise disjoint edges of `X` meet `A`, so by König's theorem two vertices
`c₁, c₂` meet every edge of `X` that has an end in `A`. Every edge that leaves `A` is in `X`, so no
edge leaves `A \ {c₁, c₂}` except at `c₁` or `c₂`. Hence one side of this separation is empty or
lies in a branch. The side of `A` has too many neighbours of `b` for that, and if the other side
lies in a branch, then the branch meets every edge of `X`. So `c₁` and `c₂` meet every edge of `X`,
and the argument on edges at two vertices finishes the proof.

## Main results

* `edgesAtTwoVertices_of_not_saturatesLineGraph`: `X` is the set of all edges at two vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Finite W] {H : SimpleGraph W} {X : Set (Sym2 W)}

/-- Suppose there is no even track between edges of `X`, and no branch of `H` meets every edge of
`X`. If `X` does not saturate the line graph of `H`, then at most two vertices meet every edge of
`X`. -/
private theorem exists_cover_card_le_two (hbip : H.IsBipartite) (hc3 : CyclicallyThreeConnected H)
    (hXE : X ⊆ H.edgeSet) (hX : NoEvenTrackBetweenEdges H X)
    (hbranch : ¬ ∃ q, IsBranch H q ∧ ∀ e ∈ X, ∃ v ∈ q, v ∈ e) (hsat : ¬ SaturatesLineGraph H X) :
    ∃ C : Finset W, C.card ≤ 2 ∧ ∀ e ∈ X, ∃ v ∈ C, v ∈ e := by
  classical
  obtain ⟨b, hb, e, he, f, hf, hef⟩ :
      ∃ b ∈ branchVertices H, (H.incidenceSet b \ X).Nontrivial := by
    simpa only [SaturatesLineGraph, not_forall, exists_prop, Set.not_subsingleton_iff] using hsat
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp he.1.2
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hf.1.2
  have hba : H.Adj b a := he.1.1
  have hbc : H.Adj b c := hf.1.1
  obtain ⟨A, hA, hbA⟩ := exists_isComponent_mem (H.deleteEdges X) Set.univ (Set.mem_univ b)
  have haA := hA.mem_of_adj hbA (Set.mem_univ a) (SimpleGraph.deleteEdges_adj.mpr ⟨hba, he.2⟩)
  have hcA := hA.mem_of_adj hbA (Set.mem_univ c) (SimpleGraph.deleteEdges_adj.mpr ⟨hbc, hf.2⟩)
  -- two vertices meet every edge of `X` with an end in `A`
  obtain ⟨C, hC, hcov⟩ := exists_cover_of_forall_card_le (X := {e ∈ X | ∃ v ∈ A, v ∈ e}) (n := 2)
    hbip (fun e he => hXE he.1) fun M hM hdisj => by
      by_contra! hcard
      obtain ⟨e, he, f, hf, g, hg, hef, heg, hfg⟩ := Finset.two_lt_card.mp hcard
      exact no_connected_set_meets_three_disjoint_edges hbip hc3 hXE hX hA.connectedSet (hM he).1
        (hM hf).1 (hM hg).1 (hdisj he hf hef) (hdisj he hg heg) (hdisj hf hg hfg) (hM he).2
        (hM hf).2 (hM hg).2
  refine ⟨C, hC, ?_⟩
  have hP : (A \ C).Nonempty := by
    by_contra! hP
    have h3 : ({b, a, c} : Finset W).card = 3 := Finset.card_eq_three.mpr
      ⟨b, a, c, hba.ne, hbc.ne, fun h => hef (congrArg _ h), rfl⟩
    have hsub : ({b, a, c} : Finset W) ⊆ C := by
      have := Set.sdiff_eq_empty.mp hP
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨this hbA, this haA, this hcA⟩
    exact absurd ((Finset.card_le_card hsub).trans hC) (by omega)
  have hcl : ∀ x ∈ A \ C, ∀ y ∈ (C : Set W)ᶜ, H.Adj x y → y ∈ A \ C := by
    refine fun x hx y hy hxy => ⟨hA.mem_of_adj hx.1 (Set.mem_univ y)
      (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, fun h => ?_⟩), hy⟩
    obtain ⟨v, hv, hve⟩ := hcov _ ⟨h, x, hx.1, Sym2.mem_mk_left _ _⟩
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    exacts [hx.2 hv, hy hv]
  -- every edge of `X` has an end outside `A \ C`
  have hend : ∀ e ∈ X, ∃ v ∉ A \ C, v ∈ e := by
    intro e he
    by_cases h : ∃ v ∈ A, v ∈ e
    · obtain ⟨v, hv, hve⟩ := hcov e ⟨he, h⟩
      exact ⟨v, fun h => h.2 hv, hve⟩
    · induction e with | _ x y =>
      exact ⟨x, fun hx => h ⟨x, hx.1, Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_left _ _⟩
  by_cases hQ : (A \ C ∪ C)ᶜ.Nonempty
  · rcases hc3.exists_branch_of_closed (S := C) (P := A \ C)
      (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hC) (fun x hx => hx.2) hP hQ hcl
      with ⟨q, hq, hV, hE⟩ | ⟨q, hq, hV, -⟩
    · have hAq : ∀ x ∈ A, x ∈ q := fun x hx => hV (by by_cases h : x ∈ C <;> simp [h, hx])
      exact absurd hb (hq.notMem_branchVertices b (mem_interior_of_two_edges hq.isTrackList.nodup
        (hc3.mem_trackEdges_of_adj hq (hAq b hbA) (hAq a haA) hba)
        (hc3.mem_trackEdges_of_adj hq (hAq b hbA) (hAq c hcA) hbc) hef (by simp) (by simp)))
    · exact absurd ⟨q, hq, fun e he => (hend e he).imp fun v hv => ⟨hV hv.1, hv.2⟩⟩ hbranch
  · intro e he
    obtain ⟨v, hv, hve⟩ := hend e he
    exact ⟨v, by_contra fun h => hQ ⟨v, fun h' => h'.elim hv h⟩, hve⟩

/-- Let `H` be bipartite and cyclically 3-connected, and suppose there is no even track between
edges of `X`. If `X` has two disjoint edges, no branch of `H` meets every edge of `X`, and `X` does
not saturate the line graph of `H`, then `X` is the set of edges at two vertices of different
colours that are not in a common branch. -/
theorem edgesAtTwoVertices_of_not_saturatesLineGraph (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (hXE : X ⊆ H.edgeSet) (hX : NoEvenTrackBetweenEdges H X)
    {e f : Sym2 W} (he : e ∈ X) (hf : f ∈ X) (hef : DisjointEdges e f)
    (hbranch : ¬ ∃ q, IsBranch H q ∧ ∀ e ∈ X, ∃ v ∈ q, v ∈ e) (hsat : ¬ SaturatesLineGraph H X) :
    EdgesAtTwoVertices H X := by
  classical
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  obtain ⟨C, hC, hcov⟩ := exists_cover_card_le_two hbip hc3 hXE hX hbranch hsat
  obtain ⟨c₁, hc₁, hce⟩ := hcov e he
  obtain ⟨c₂, hc₂, hcf⟩ := hcov f hf
  have hne : c₁ ≠ c₂ := fun h => hef c₁ ⟨hce, h ▸ hcf⟩
  have hCeq : C = {c₁, c₂} := (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,
    hc₁, hc₂]) (by rwa [Finset.card_pair hne])).symm
  have hcov' : ∀ e ∈ X, c₁ ∈ e ∨ c₂ ∈ e := by simpa [hCeq] using hcov
  have hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q := fun ⟨q, hq, h₁, h₂⟩ =>
    hbranch ⟨q, hq, fun e he => (hcov' e he).elim (fun h => ⟨c₁, h₁, h⟩) fun h => ⟨c₂, h₂, h⟩⟩
  have hnadj := (hc3.ne_and_not_adj_of_no_common_branch hnb).2
  have hconn := hc3.connectedSet_compl_pair_of_no_common_branch hnb
  have hK : ∀ x ∉ ({c₁, c₂} : Set W), ∀ y ∉ ({c₁, c₂} : Set W), s(x, y) ∉ X := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hy
    have := hcov' _ hxy
    simp only [Sym2.mem_iff] at this
    tauto
  obtain ⟨x₁, rfl⟩ := Sym2.mem_iff_exists.mp hce
  obtain ⟨x₂, rfl⟩ := Sym2.mem_iff_exists.mp hcf
  have hoff₁ : ∀ {x}, H.Adj c₁ x → x ∉ ({c₁, c₂} : Set W) := by
    rintro x hx (rfl | rfl)
    exacts [hx.ne rfl, hnadj hx]
  have hoff₂ : ∀ {x}, H.Adj c₂ x → x ∉ ({c₁, c₂} : Set W) := by
    rintro x hx (rfl | rfl)
    exacts [hnadj hx.symm, hx.ne rfl]
  have hx₁ := hoff₁ (hXE he)
  have hx₂ := hoff₂ (hXE hf)
  have hcol : col c₁ ≠ col c₂ := fun h => false_of_ne
    (hX.color_ne hXE col (Sym2.eq_swap ▸ he) (Sym2.eq_swap ▸ hf)
      (by rintro rfl; exact hef x₁ (by simp)) hne
      ((hconn.reachableIn subset_rfl hx₁ hx₂).deleteEdges hK) (by simp) (by simp))
    (col.valid (hXE he)).symm (h ▸ (col.valid (hXE hf)).symm)
  have hmem := fun {y} => hX.mem_of_color_ne hc3 hXE col (D := {c₁, c₂}) (y := y)
    (fun d hd _ _ _ => hd) hconn hK hcol hx₁ he hx₂ hf
  refine ⟨c₁, c₂, fun q hq => Nat.not_even_iff_odd.mp fun h =>
    hcol ((hq.even_pathLength_iff col).mp h), hnb, Set.Subset.antisymm (fun g hg =>
      (hcov' g hg).imp (fun h => ⟨hXE hg, h⟩) fun h => ⟨hXE hg, h⟩) ?_⟩
  rintro g (⟨hg, hcg⟩ | ⟨hg, hcg⟩) <;> obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hcg
  exacts [(hmem (hoff₁ hg)).1 hg, (hmem (hoff₂ hg)).2 hg]

end PaperLib.PerfectGraph
