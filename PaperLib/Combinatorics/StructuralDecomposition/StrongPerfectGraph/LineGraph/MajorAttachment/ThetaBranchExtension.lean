/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice

/-!
# Adding one track to a theta

This file reads off the branch-vertices of a graph obtained from a theta by adding one track between
two of its vertices. The internal vertices of the new track have degree two and its ends are
branch-vertices. It also shows that an odd new track between the two colour classes keeps the graph
bipartite.

## Main results

* `bipartite_of_branch_extension`: a branch of the right parity keeps the host bipartite
* `bipartite_of_odd_extension`: an odd branch between vertices of different colours keeps the host
  bipartite
* `interior_not_branchVertex`: internal vertices of the extension are not branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {m m' : ℕ} {Θ : SimpleGraph (Fin m)} {z z' : Fin m}
  {H : SimpleGraph (Fin m')} {ρ : Fin m → Fin m'} {p : List (Fin m')}

/-- Reading the new track backwards exchanges its two ends. -/
theorem reverse_extension (hext : IsBranchExtension Θ z z' H ρ p) :
    IsBranchExtension Θ z' z H ρ p.reverse := by
  obtain ⟨hρ, hhom, hp, hp2, hint, hcover, hedges⟩ := hext
  refine ⟨hρ, hhom, isTrackFrom_reverse hp, by
    simpa using hp2, ?_, ?_, ?_⟩
  · intro v hv
    rw [interior_reverse, List.mem_reverse] at hv
    exact hint v hv
  · intro v
    rcases hcover v with h | h
    · exact Or.inl h
    · exact Or.inr (by
        rw [interior_reverse, List.mem_reverse]
        exact h)
  · rw [hedges, trackEdges_reverse]

/-- An internal vertex of the new track has exactly the two track neighbours, so it is not a
branch-vertex of `H`. -/
theorem interior_not_branchVertex (hext : IsBranchExtension Θ z z' H ρ p) :
    ∀ v ∈ interior p, v ∉ branchVertices H := by
  classical
  obtain ⟨hρ, hhom, hp, hp2, hint, hcover, hedges⟩ := hext
  intro v hv hbv
  have hvr : v ∉ Set.range ρ := hint v hv
  obtain ⟨j, hj, hjv⟩ := (mem_interior_iff_exists_getElem_succ p v).mp hv
  have hnd : p.Nodup := hp.1.2.1
  have hsub : H.neighborSet v ⊆
      ({p[j]'(by omega), p[j + 2]'(by omega)} : Set (Fin m')) := by
    intro u hu
    have hmem : s(v, u) ∈ H.edgeSet := hu
    rw [hedges] at hmem
    rcases hmem with ⟨e, he, heq⟩ | ⟨i, hi, heq⟩
    · exfalso
      have hvin : v ∈ Sym2.map ρ e := by rw [heq]; exact Sym2.mem_mk_left _ _
      obtain ⟨c, -, hcv⟩ := Sym2.mem_map.mp hvin
      exact hvr ⟨c, hcv⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hidx : j + 1 = i := hnd.getElem_inj_iff.mp (hjv.trans h1)
        right
        rw [h2]
        exact Set.mem_singleton_iff.mpr
          (getElem_eq_of_index_eq p (by omega) _ _)
      · have hidx : j + 1 = i + 1 := hnd.getElem_inj_iff.mp (hjv.trans h1)
        left
        rw [h2]
        exact getElem_eq_of_index_eq p (by omega) _ _
  have hle : (H.neighborSet v).ncard ≤ 2 := by
    refine le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) ?_
    refine le_trans (Set.ncard_insert_le _ _) ?_
    simp
  have h3 : 3 ≤ (H.neighborSet v).ncard := mem_branchVertices_iff.mp hbv
  omega

/-- An end of the new track that has two further neighbours in `Θ` is a branch-vertex of `H`. -/
theorem end_mem_branchVertices (hext : IsBranchExtension Θ z z' H ρ p)
    (hp3 : 3 ≤ p.length) {c d : Fin m} (hcd : c ≠ d)
    (hzc : Θ.Adj z c) (hzd : Θ.Adj z d) :
    ρ z ∈ branchVertices H := by
  classical
  obtain ⟨hρ, hhom, hp, hp2, hint, hcover, hedges⟩ := hext
  have h0 : p[0]'(by omega) = ρ z := track_head hp (by omega)
  have hadj1 : H.Adj (ρ z) (p[1]'(by omega)) := by
    have h := hp.1.2.2 0 (by omega)
    rwa [h0] at h
  have hint1 : p[1]'(by omega) ∈ interior p := by
    have := getElem_succ_mem_interior p 0 (by omega)
    simpa using this
  have hnr : p[1]'(by omega) ∉ Set.range ρ := hint _ hint1
  have hne1 : ρ c ≠ p[1]'(by omega) := fun h => hnr ⟨c, h⟩
  have hne2 : ρ d ≠ p[1]'(by omega) := fun h => hnr ⟨d, h⟩
  have hcard : ({ρ c, ρ d, p[1]'(by omega)} : Set (Fin m')).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨ρ c, ρ d, p[1]'(by omega), fun h => hcd (hρ h), hne1, hne2, rfl⟩
  have hsub : ({ρ c, ρ d, p[1]'(by omega)} : Set (Fin m')) ⊆ H.neighborSet (ρ z) := by
    intro x hx
    rcases hx with rfl | hx
    · exact hhom z c hzc
    rcases hx with rfl | hx
    · exact hhom z d hzd
    · rw [Set.mem_singleton_iff.mp hx]
      exact hadj1
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard] at this
  exact mem_branchVertices_iff.mpr this

/-- Let `H` be `Θ` with a new branch `p` from `z` to `z'`, and let `Θ` have a 2-colouring in which
`z` has colour `0` and the colour of `z'` is the parity of the length of `p`. Then `H` is bipartite.
The new branch is coloured by the parity of the position. -/
theorem bipartite_of_branch_extension (col : Θ.Coloring (Fin 2))
    (hz : col z = 0) (hz' : (col z' : ℕ) = pathLength p % 2)
    (hext : IsBranchExtension Θ z z' H ρ p) :
    H.IsBipartite := by
  classical
  obtain ⟨hρ, hhom, hp, hplen, hint, hcover, hedges⟩ := hext
  let color : Fin m' → Fin 2 := fun v =>
    if h : ∃ u, ρ u = v then col h.choose else ⟨p.idxOf v % 2, Nat.mod_lt _ (by decide)⟩
  have hold : ∀ u, color (ρ u) = col u := by
    intro u
    dsimp only [color]
    rw [dite_eq_left (show ∃ w, ρ w = ρ u from ⟨u, rfl⟩)]
    congr 1
    exact hρ (Exists.choose_spec (show ∃ w, ρ w = ρ u from ⟨u, rfl⟩))
  have hlast : p[p.length - 1]'(by omega) = ρ z' := by
    have h := hp.2.2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hpath : ∀ (i : ℕ) (hi : i < p.length),
      color p[i] = (⟨i % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) := by
    intro i hi
    by_cases hr : ∃ u, ρ u = p[i]
    · obtain ⟨u, hu⟩ := hr
      have hiends : i = 0 ∨ i = p.length - 1 := by
        by_contra h
        have hi0 : 0 < i := by omega
        have hiL : i + 1 < p.length := by omega
        have hiI : p[i] ∈ interior p := by
          apply (mem_interior_iff_exists_getElem_succ p _).mpr
          refine ⟨i - 1, by omega, ?_⟩
          exact getElem_eq_of_index_eq p (by omega) _ _
        exact hint _ hiI ⟨u, hu⟩
      rcases hiends with rfl | rfl
      · rw [track_head hp (by omega), hold, hz]
        rfl
      · rw [hlast, hold]
        exact Fin.ext hz'
    · dsimp only [color]
      rw [dite_eq_right hr, hp.1.2.1.idxOf_getElem i hi]
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro u v huv
  have he : s(u, v) ∈ H.edgeSet := huv
  rw [hedges] at he
  rcases he with ⟨e, he, heq⟩ | ⟨i, hi, heq⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have heq' : s(ρ a, ρ b) = s(u, v) := heq
      rcases Sym2.eq_iff.mp heq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [← ha, ← hb, hold, hold]; exact col.valid he
      · rw [← ha, ← hb, hold, hold]; exact (col.valid he).symm
  · rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv, hpath i (by omega), hpath (i + 1) hi]
      intro h
      have hm := congrArg Fin.val h
      dsimp only at hm
      omega
    · rw [hu, hv, hpath i (by omega), hpath (i + 1) hi]
      intro h
      have hm := congrArg Fin.val h
      dsimp only at hm
      omega

/-- An odd branch joining a vertex of colour `0` to a vertex of colour `1` keeps the host graph
bipartite. -/
theorem bipartite_of_odd_extension (col : Θ.Coloring (Fin 2))
    (hz : col z = 0) (hz' : col z' = 1)
    (hext : IsBranchExtension Θ z z' H ρ p) (hodd : Odd (pathLength p)) :
    H.IsBipartite :=
  bipartite_of_branch_extension col hz (by rw [hz', Nat.odd_iff.mp hodd]; rfl) hext

end PaperLib.PerfectGraph
