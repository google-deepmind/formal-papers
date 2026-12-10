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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A minimal nonlocal set is a path

This file shows that a minimal connected set `F` whose attachments are not local is the vertex set
of an induced path. The path joins two attachments `x₁, x₂` that are not local together, and the
attachments of `F` minus either end are local.

## Main results

* `exists_path_of_minimal_nonlocal`: a minimal nonlocal set is an induced path whose shortened sets
  are local

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If `{x₁, x₂}` is not local for a bipartite subdivision `H` of a 3-connected graph `J`, then
their images in `G` are distinct and nonadjacent. -/
private theorem nonlocal_pair_ne_and_not_adj {G : SimpleGraph V} {m : ℕ}
    {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ} {H : SimpleGraph (Fin n)}
    {K : Set V} (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    {x₁ x₂ : Sym2 (Fin n)} (hx₁ : x₁ ∈ H.edgeSet) (hx₂ : x₂ ∈ H.edgeSet)
    (hpair : ¬ LocalForLineGraph H {x₁, x₂}) :
    (↑(φ ⟨x₁, hx₁⟩) : V) ≠ (↑(φ ⟨x₂, hx₂⟩) : V) ∧
      ¬ G.Adj (↑(φ ⟨x₁, hx₁⟩) : V) (↑(φ ⟨x₂, hx₂⟩) : V) := by
  classical
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisjint, hnew, hcover, hedges⟩ := hsub.1
  have hdeg : ∀ a : Fin m, 3 ≤ (J.neighborSet a).ncard := fun a =>
    three_le_degree_of_three_connected J hJ a
  have hbv₁ : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι htrack hlenT hdisjint hnew hdeg
  have hbv₂ : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range htrack hrev hdisjint hcover hedges
  have hTint : ∀ a b : Fin m, J.Adj a b → ∀ w ∈ trackInterior (T a b),
      w ∉ branchVertices H := fun a b hab w hw hbr => hnew a b hab w hw (hbv₂ hbr)
  have hTbranch : ∀ a b : Fin m, J.Adj a b → IsBranch H (T a b) := fun a b hab =>
    isBranch_of_ends_branch (htrack a b hab) (fun h => hab.ne (hι h))
      (hTint a b hab) (hbv₁ ⟨a, rfl⟩) (hbv₁ ⟨b, rfl⟩)
  have hedgeTrack : ∀ e ∈ H.edgeSet, ∃ a b : Fin m, J.Adj a b ∧ e ∈ trackEdges (T a b) := by
    intro e he
    rw [hedges] at he; simp only [Set.mem_iUnion] at he
    obtain ⟨a, b, hab, h⟩ := he; exact ⟨a, b, hab, h⟩
  have htrackEq : ∀ a b a' b' : Fin m, J.Adj a b → J.Adj a' b' → s(a, b) = s(a', b') →
      trackEdges (T a b) = trackEdges (T a' b') := by
    intro a b a' b' _ ha'b' hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hrev a' b' ha'b']; exact trackEdges_reverse _
  have hcommon : ∀ (e f : Sym2 (Fin n)), e ∈ H.edgeSet → f ∈ H.edgeSet →
      ∀ w : Fin n, w ∈ e → w ∈ f → LocalForLineGraph H ({e, f} : Set (Sym2 (Fin n))) := by
    intro e f he hf w hwe hwf
    by_cases hwb : w ∈ branchVertices H
    · refine Or.inl ⟨w, hwb, ?_⟩
      rintro g (rfl | hg)
      · exact ⟨he, hwe⟩
      · rw [show g = f from hg]; exact ⟨hf, hwf⟩
    · rcases hcover w with ⟨a, ha⟩ | ⟨a, b, hab, hwint⟩
      · exact absurd (hbv₁ ⟨a, ha.symm⟩) hwb
      · have key : ∀ g ∈ H.edgeSet, w ∈ g → g ∈ trackEdges (T a b) := by
          intro g hg hwg
          obtain ⟨a', b', ha'b', hgt⟩ := hedgeTrack g hg
          obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp hwg
          have hwT : w ∈ T a' b' := (mem_of_mem_trackEdges hgt).1
          by_cases hs : s(a, b) = s(a', b')
          · rw [htrackEq a b a' b' hab ha'b' hs]; exact hgt
          · exact absurd hwT (hdisjint a b a' b' hab ha'b' hs w hwint)
        refine Or.inr ⟨T a b, hTbranch a b hab, ?_⟩
        rintro g (rfl | hg)
        · exact key _ he hwe
        · rw [show g = f from hg]; exact key _ hf hwf
  refine ⟨?_, ?_⟩
  · intro hc
    apply hpair
    have hx : x₁ = x₂ := congrArg Subtype.val (φ.injective (Subtype.ext hc))
    obtain ⟨a, b, hab, hxt⟩ := hedgeTrack x₁ hx₁
    refine Or.inr ⟨T a b, hTbranch a b hab, ?_⟩
    rintro g (rfl | hg)
    · exact hxt
    · rw [show g = x₂ from hg, ← hx]; exact hxt
  · intro hadj
    apply hpair
    have hLadj : H.lineGraph.Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := φ.map_rel_iff.mp hadj
    obtain ⟨-, w, hw1, hw2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hLadj
    exact hcommon x₁ x₂ hx₁ hx₂ w hw1 hw2

omit [Fintype V] [DecidableEq V] in
/-- Removing the last vertex of a nonempty induced path whose vertex set is a minimal nonlocal
connected set `F` yields a set with local attachments. -/
private theorem local_of_remove_path_last {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)}
    {K : Set V} {φ : H.lineGraph ≃g G.induce K} {F : Set V}
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (↑(φ ⟨e, he⟩) : V) ∈ attachments G F₁ K} →
      F₁ = F)
    {L : List V} {e : V} (hL : IsPathList G L) (hLne : L ≠ []) (hLlast : L.getLast? = some e)
    (hLF : {z : V | z ∈ L} = F) :
    LocalForLineGraph H
      {g : Sym2 (Fin n) | ∃ hg : g ∈ H.edgeSet,
        (↑(φ ⟨g, hg⟩) : V) ∈ attachments G (F \ {e}) K} := by
  have hlastEq : L.getLast hLne = e :=
    Option.some_injective _ ((List.getLast?_eq_some_getLast hLne).symm.trans hLlast)
  have heF : e ∈ F := by rw [← hLF]; exact mem_of_getLast?_eq_some hLlast
  have hFdiff : F \ {e} = {z : V | z ∈ L.dropLast} := by
    rw [← hLF]
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [mem_dropLast_iff hL.nodup hLne, hlastEq]
  have hconnDrop : ConnectedSet G {z : V | z ∈ L.dropLast} := by
    by_cases hd : L.dropLast = []
    · rw [hd]; intro a _; exact absurd a.2 (by simp)
    · have h1 : 0 < L.dropLast.length := List.length_pos_of_ne_nil hd
      rw [List.length_dropLast] at h1
      rw [List.dropLast_eq_take]
      exact connectedSet_setOf_mem_of_isPathList (isPathList_take hL (by omega))
  by_contra hc
  have heq := hFmin (F \ {e}) Set.sdiff_subset (hFdiff ▸ hconnDrop) hc
  exact (show e ∈ F \ {e} by rw [heq]; exact heF).2 rfl

omit [Fintype V] [DecidableEq V] in
/-- Let `F` be a connected set, minimal such that its attachments are not local, and let `x₁, x₂` be
attachments of `F` that are not local together. Then `F` is the vertex set of an induced path from
`p₁` to `pₙ` such that `x₁`, the path and `x₂` form an induced path, and the attachments of
`F \ {pₙ}` and of `F \ {p₁}` are local. -/
theorem exists_path_of_minimal_nonlocal (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (F : Set V) (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (↑(φ ⟨e, he⟩) : V) ∈ attachments G F₁ K} →
      F₁ = F)
    (x₁ x₂ : Sym2 (Fin n)) (hx₁ : x₁ ∈ H.edgeSet) (hx₂ : x₂ ∈ H.edgeSet)
    (hx₁att : (↑(φ ⟨x₁, hx₁⟩) : V) ∈ attachments G F K)
    (hx₂att : (↑(φ ⟨x₂, hx₂⟩) : V) ∈ attachments G F K)
    (hpair : ¬ LocalForLineGraph H {x₁, x₂}) :
    ∃ (P : List V) (p₁ pₙ : V),
      IsPathFrom G P p₁ pₙ ∧ {x : V | x ∈ P} = F ∧
      IsPathFrom G ((↑(φ ⟨x₁, hx₁⟩) : V) :: (P ++ [(↑(φ ⟨x₂, hx₂⟩) : V)]))
        (↑(φ ⟨x₁, hx₁⟩) : V) (↑(φ ⟨x₂, hx₂⟩) : V) ∧
      LocalForLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {pₙ}) K} ∧
      LocalForLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₁}) K} := by
  classical
  set u : V := (↑(φ ⟨x₁, hx₁⟩) : V) with hudef
  set v : V := (↑(φ ⟨x₂, hx₂⟩) : V) with hvdef
  have hlocmono : ∀ A B : Set (Sym2 (Fin n)), A ⊆ B →
      LocalForLineGraph H B → LocalForLineGraph H A := by
    rintro A B hAB (⟨c, hc, hs⟩ | ⟨q, hq, hs⟩)
    · exact Or.inl ⟨c, hc, hAB.trans hs⟩
    · exact Or.inr ⟨q, hq, hAB.trans hs⟩
  have huK : u ∈ K := Subtype.coe_prop _
  have hvK : v ∈ K := Subtype.coe_prop _
  obtain ⟨huv, hnadj⟩ := nonlocal_pair_ne_and_not_adj hJ hsub φ hx₁ hx₂ hpair
  ------------------------------------------------------------------
  -- 3.  The path with interior in `F`
  ------------------------------------------------------------------
  obtain ⟨-, hu1⟩ := hx₁att
  obtain ⟨-, hv1⟩ := hx₂att
  obtain ⟨p, hp, h3, hintF, hintconn, ⟨d₁, hd₁, hud₁⟩, ⟨d₂, hd₂, hvd₂⟩⟩ :=
    exists_path_interior_attached hFconn huv hnadj hu1 hv1
  have hPlist : IsPathList G (interior p) := by
    rw [interior_eq_drop_take]
    exact isPathList_take
      (isPathList_drop hp.1 (by omega)) (by omega)
  have hPne : interior p ≠ [] := interior_ne_nil hp.1 h3
  have hPnd : (interior p).Nodup := hPlist.nodup
  -- minimality forces the interior to be all of `F`
  have hPF : {z : V | z ∈ interior p} = F := by
    refine hFmin _ (fun z hz => hintF z hz) hintconn ?_
    intro hc
    refine hpair (hlocmono _ _ ?_ hc)
    rintro g hg
    rcases hg with rfl | hg
    · exact ⟨hx₁, ⟨huK, d₁, hd₁, hud₁⟩⟩
    · have hgf : g = x₂ := hg
      rw [hgf]
      exact ⟨hx₂, ⟨hvK, d₂, hd₂, hvd₂⟩⟩
  ------------------------------------------------------------------
  -- 4.  Naming the two ends of the interior, and the decomposition of `p`
  ------------------------------------------------------------------
  obtain ⟨p1, hp1⟩ : ∃ a : V, (interior p).head? = some a :=
    ⟨(interior p).head hPne, List.head?_eq_some_head hPne⟩
  obtain ⟨pn, hpn⟩ : ∃ a : V, (interior p).getLast? = some a :=
    ⟨(interior p).getLast hPne, List.getLast?_eq_some_getLast hPne⟩
  have hPfrom : IsPathFrom G (interior p) p1 pn := ⟨hPlist, hp1, hpn⟩
  have hlastEq : (interior p).getLast hPne = pn := by
    have := (List.getLast?_eq_some_getLast hPne).symm.trans hpn
    exact Option.some_injective _ this
  have hdecomp : p = u :: (interior p ++ [v]) := by
    have hpne : p ≠ [] := hp.1.1
    obtain ⟨a0, t0, rfl⟩ : ∃ a0 t0, p = a0 :: t0 := by
      cases p with
      | nil => exact absurd rfl hpne
      | cons a t => exact ⟨a, t, rfl⟩
    have ha0 : a0 = u := by
      have hh := hp.2.1
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact hh
    have ht0ne : t0 ≠ [] := by
      intro hc
      rw [hc] at h3
      simp at h3
    have hsplit : t0 = t0.dropLast ++ [t0.getLast ht0ne] :=
      (List.dropLast_append_getLast ht0ne).symm
    have hlastv : t0.getLast ht0ne = v := by
      have hg : (a0 :: t0).getLast (List.cons_ne_nil a0 t0) = v := by
        have hh := hp.2.2
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a0 t0)] at hh
        exact Option.some_injective _ hh
      rw [← hg]
      exact (List.getLast_cons ht0ne).symm
    -- unfold the goal: the steps below need this form
    change a0 :: t0 = u :: (t0.dropLast ++ [v])
    rw [ha0, ← hlastv, ← hsplit]
  have hthird : IsPathFrom G (u :: (interior p ++ [v])) u v := by
    rw [← hdecomp]; exact hp
  have hlocal1 := local_of_remove_path_last hFmin hPlist hPne hpn hPF
  have hlocal2 := local_of_remove_path_last hFmin (isPathList_reverse hPlist)
    (by simpa using hPne) (by rw [List.getLast?_reverse]; exact hp1)
    (by rw [← hPF]; ext z; simp only [Set.mem_ofPred_eq, List.mem_reverse])
  exact ⟨interior p, p1, pn, hPfrom, hPF, hthird, hlocal1, hlocal2⟩

end PaperLib.PerfectGraph
