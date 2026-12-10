/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.DeleteEdgeEndsConnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.SmallSeparation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Deleting two vertices that share no branch

The theorem on two-vertex separations says that one side of such a separation lies inside a branch.
This file uses it in the contrapositive form: deleting two vertices that are not in a common branch
leaves a connected set. It also records that every edge lies in a branch and that deleting the ends
of an edge leaves a connected set.

## Main results

* `connected_compl_pair_of_no_common_branch`: deleting two vertices not in a common branch leaves a
  connected set
* `adjacent_vertices_lie_in_branch`: every edge lies in a branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- Every edge of a cyclically 3-connected graph is contained in one of its branches. -/
theorem adjacent_vertices_lie_in_branch [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) {a b : W} (hab : H.Adj a b) :
    ∃ q : List W, IsBranch H q ∧ a ∈ q ∧ b ∈ q := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨n, J, hJ, ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hc3
  have hdeg : ∀ u : Fin n, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ
  have hrange : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices
      hι htrack hlen hdisj hnew hdeg
  have hbrange : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range
      htrack hrev hdisj hcover hedges
  have hbranch : ∀ u v : Fin n, J.Adj u v → IsBranch H (T u v) := by
    intro u v huv
    apply isBranch_of_ends_branch
        (htrack u v huv)
    · exact fun h => huv.ne (hι h)
    · intro w hw hwb
      exact hnew u v huv w hw (hbrange hwb)
    · exact hrange ⟨u, rfl⟩
    · exact hrange ⟨v, rfl⟩
  have hedge : s(a, b) ∈ H.edgeSet := H.mem_edgeSet.mpr hab
  rw [hedges] at hedge
  simp only [Set.mem_iUnion] at hedge
  obtain ⟨u, v, huv, he⟩ := hedge
  obtain ⟨i, hi, hie⟩ := he
  refine ⟨T u v, hbranch u v huv, ?_, ?_⟩
  · rcases Sym2.eq_iff.mp hie with h | h
    · rw [h.1]
      exact List.getElem_mem _
    · rw [h.1]
      exact List.getElem_mem _
  · rcases Sym2.eq_iff.mp hie with h | h
    · rw [h.2]
      exact List.getElem_mem _
    · rw [h.2]
      exact List.getElem_mem _

omit [DecidableEq W] [Fintype W] in
/-- Disconnectedness of `H` after deleting `{c₁, c₂}` produces a 2-separation containing both `c₁`
and `c₂` on both sides. -/
private theorem exists_two_separation_of_not_connected_compl_pair [Finite W]
    (H : SimpleGraph W) (c₁ c₂ : W)
    (hdis : ¬ ConnectedSet H (({c₁, c₂} : Set W)ᶜ)) :
    ∃ C D : H.Subgraph, C ⊔ D = ⊤ ∧ (C ⊓ D).verts.ncard ≤ 2 ∧
      C.verts ≠ Set.univ ∧ D.verts ≠ Set.univ ∧
      c₁ ∈ C.verts ∧ c₂ ∈ C.verts ∧ c₁ ∈ D.verts ∧ c₂ ∈ D.verts := by
  have := Fintype.ofFinite W
  classical
  let P : Set W := {c₁, c₂}
  let S : Set W := Pᶜ
  unfold ConnectedSet SimpleGraph.Preconnected at hdis
  push Not at hdis
  obtain ⟨u, v, huv⟩ := hdis
  let R : Set W := {x : W | ∃ hx : x ∈ S, (H.induce S).Reachable u ⟨x, hx⟩}
  have hRiff : ∀ {x y : W}, x ∈ S → y ∈ S → H.Adj x y → (x ∈ R ↔ y ∈ R) :=
    fun {x y} hxS hyS hxy =>
      ⟨fun ⟨hxS', hr⟩ =>
        ⟨hyS, hr.trans (SimpleGraph.Adj.reachable
          (show (H.induce S).Adj ⟨x, hxS'⟩ ⟨y, hyS⟩ from hxy))⟩,
       fun ⟨hyS', hr⟩ =>
        ⟨hxS, hr.trans (SimpleGraph.Adj.reachable
          (show (H.induce S).Adj ⟨y, hyS'⟩ ⟨x, hxS⟩ from hxy.symm))⟩⟩
  let CV : Set W := R ∪ P
  let DV : Set W := (S \ R) ∪ P
  let C : H.Subgraph := (⊤ : H.Subgraph).induce CV
  let D : H.Subgraph := (⊤ : H.Subgraph).induce DV
  have hvertex : ∀ x : W, x ∈ CV ∨ x ∈ DV := fun x => by
    by_cases hxP : x ∈ P
    · exact Or.inl (Or.inr hxP)
    · by_cases hxR : x ∈ R
      · exact Or.inl (Or.inl hxR)
      · exact Or.inr (Or.inl ⟨hxP, hxR⟩)
  have hedgeSide : ∀ {x y : W}, H.Adj x y → (x ∈ CV ∧ y ∈ CV) ∨ (x ∈ DV ∧ y ∈ DV) := by
    intro x y hxy
    by_cases hxP : x ∈ P
    · exact (hvertex y).elim (fun hy => Or.inl ⟨Or.inr hxP, hy⟩) (fun hy => Or.inr ⟨Or.inr hxP, hy⟩)
    by_cases hyP : y ∈ P
    · exact (hvertex x).elim (fun hx => Or.inl ⟨hx, Or.inr hyP⟩) (fun hx => Or.inr ⟨hx, Or.inr hyP⟩)
    by_cases hxR : x ∈ R
    · exact Or.inl ⟨Or.inl hxR, Or.inl ((hRiff hxP hyP hxy).mp hxR)⟩
    · exact Or.inr ⟨Or.inl ⟨hxP, hxR⟩, Or.inl ⟨hyP, fun h => hxR ((hRiff hxP hyP hxy).mpr h)⟩⟩
  have hunion : C ⊔ D = ⊤ := le_antisymm le_top
    ⟨fun x _ => hvertex x, fun _ _ hxy =>
      (hedgeSide hxy).elim (fun h => Or.inl ⟨h.1, h.2, hxy⟩) (fun h => Or.inr ⟨h.1, h.2, hxy⟩)⟩
  have hcapSub : (C ⊓ D).verts ⊆ P := fun x hx => by
    simp only [C, D, SimpleGraph.Subgraph.verts_inf, SimpleGraph.Subgraph.induce_verts] at hx
    by_cases hxP : x ∈ P
    · exact hxP
    · exact ((hx.2.resolve_right hxP).2 (hx.1.resolve_right hxP)).elim
  have hcap : (C ⊓ D).verts.ncard ≤ 2 := by
    have hle := Set.ncard_le_ncard hcapSub (Set.toFinite _)
    have hPle : P.ncard ≤ 2 :=
      (Set.ncard_insert_le c₁ {c₂}).trans (by simp only [Set.ncard_singleton]; omega)
    omega
  have huR : (u : W) ∈ R := ⟨u.2, SimpleGraph.Reachable.refl u⟩
  have hCne : C.verts ≠ Set.univ := (Set.ne_univ_iff_exists_notMem CV).mpr
    ⟨(v : W), fun hvC => hvC.elim (fun ⟨_, hr⟩ => huv hr) v.2⟩
  have hDne : D.verts ≠ Set.univ := (Set.ne_univ_iff_exists_notMem DV).mpr
    ⟨(u : W), fun huD => huD.elim (fun h => h.2 huR) u.2⟩
  exact ⟨C, D, hunion, hcap, hCne, hDne,
    Or.inr (by simp [P]), Or.inr (by simp [P]), Or.inr (by simp [P]), Or.inr (by simp [P])⟩

omit [DecidableEq W] [Fintype W] in
/-- If two vertices of a cyclically 3-connected graph are not in a common branch, then the other
vertices form a connected set. This follows from the theorem on two-vertex separations. -/
theorem connected_compl_pair_of_no_common_branch [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) (c₁ c₂ : W)
    (hnoBranch : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    ConnectedSet H (({c₁, c₂} : Set W)ᶜ) := by
  have := Fintype.ofFinite W
  classical
  by_contra hcon
  obtain ⟨C, D, hunion, hcap, hCne, hDne, hc₁C, hc₂C, hc₁D, hc₂D⟩ :=
    exists_two_separation_of_not_connected_compl_pair H c₁ c₂ hcon
  rcases subgraph_le_branch_of_small_separation H hc3 C D hunion hcap hCne hDne with
    ⟨q, hq, hCV, -⟩ | ⟨q, hq, hDV, -⟩
  · exact hnoBranch ⟨q, hq, hCV hc₁C, hCV hc₂C⟩
  · exact hnoBranch ⟨q, hq, hDV hc₁D, hDV hc₂D⟩

omit [DecidableEq W] [Fintype W] in
/-- Deleting the two ends of an edge of a cyclically 3-connected graph leaves a connected set. -/
theorem connectedSet_compl_ends_of_mem_edgeSet [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) (e : Sym2 W) (he : e ∈ H.edgeSet)
    (u v : W) (huv : e = s(u, v)) : ConnectedSet H (({u, v} : Set W)ᶜ) := by
  classical
  have := Fintype.ofFinite W
  apply connected_compl_edge H hc3
  exact H.mem_edgeSet.mp (huv ▸ he)

end PaperLib.PerfectGraph
