/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityForm
import Mathlib.Tactic.TypeStar

/-!
# The Roussel–Rubio lemma

Let `X` be anticonnected and let `P` be an odd path off `X` whose ends are `X`-complete. Then some
edge of `P` is `X`-complete, or `P` has length at least five and `X` contains a leap for `P`, or `P`
has length three and its two internal vertices are joined by an odd antipath through `X`.

## Main results

* `completeEdge_or_leap_or_short_antipath`: the Roussel–Rubio lemma

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A leap `a, b ∈ X` for a path `[x0, x1, x2, x3]` of length three yields the length-three antipath
`[x1, b, a, x2]` whose interior lies in `X`. -/
private theorem short_antipath_of_length_three_leap {G : SimpleGraph V} {X : Set V}
    {x0 x1 x2 x3 a b : V} (haX : a ∈ X) (hbX : b ∈ X)
    (hlp : IsLeapForPath G [x0, x1, x2, x3] a b) :
    IsAntipathFrom G [x1, b, a, x2] x1 x2 ∧ Odd (pathLength [x1, b, a, x2]) ∧
      ∀ w ∈ interior [x1, b, a, x2], w ∈ X := by
  obtain ⟨hpathlist, -, hab, hnab, ha, hb⟩ := hlp
  have hlen : ([x0, x1, x2, x3] : List V).length = 4 := rfl
  have ha0 : G.Adj a x0 := (ha 0 (by omega)).mpr (Or.inl rfl)
  have ha1 : G.Adj a x1 := (ha 1 (by omega)).mpr (Or.inr (Or.inl rfl))
  have ha2 : ¬ G.Adj a x2 := fun h => by have := (ha 2 (by omega)).mp h; omega
  have hb1 : ¬ G.Adj b x1 := fun h => by have := (hb 1 (by omega)).mp h; omega
  have hb2 : G.Adj b x2 := (hb 2 (by omega)).mpr (Or.inr (Or.inl (by omega)))
  have hb3 : G.Adj b x3 := (hb 3 (by omega)).mpr (Or.inr (Or.inr (by omega)))
  have hx12 : G.Adj x1 x2 := (hpathlist.adj_iff (i := 1)
      (j := 2) (by omega) (by omega)).mpr (Or.inl rfl)
  have hx02 : ¬ G.Adj x0 x2 := fun h => by
    have := (hpathlist.adj_iff (i := 0) (j := 2) (by omega) (by omega)).mp h; omega
  have hx13 : ¬ G.Adj x1 x3 := fun h => by
    have := (hpathlist.adj_iff (i := 1) (j := 3) (by omega) (by omega)).mp h; omega
  have hx1x2 : x1 ≠ x2 := hx12.ne
  have hx1b : x1 ≠ b := fun h => hx13 (h ▸ hb3)
  have hx1a : x1 ≠ a := ha1.ne'
  have hba : b ≠ a := hab.symm
  have hbx2 : b ≠ x2 := hb2.ne
  have hax2 : a ≠ x2 := fun h => hx02 (h ▸ ha0.symm)
  have e1 : Gᶜ.Adj x1 b := (SimpleGraph.compl_adj ..).mpr ⟨hx1b, fun h => hb1 h.symm⟩
  have e2 : Gᶜ.Adj b a := (SimpleGraph.compl_adj ..).mpr ⟨hba, fun h => hnab h.symm⟩
  have e3 : Gᶜ.Adj a x2 := (SimpleGraph.compl_adj ..).mpr ⟨hax2, ha2⟩
  have n1 : ¬ Gᶜ.Adj x1 a := fun h => ((SimpleGraph.compl_adj ..).mp h).2 ha1.symm
  have n2 : ¬ Gᶜ.Adj x1 x2 := fun h => ((SimpleGraph.compl_adj ..).mp h).2 hx12
  have n3 : ¬ Gᶜ.Adj b x2 := fun h => ((SimpleGraph.compl_adj ..).mp h).2 hb2
  have hnd : ([x1, b, a, x2] : List V).Nodup := by simp [hx1b, hx1a, hx1x2, hba, hbx2, hax2]
  refine ⟨⟨isPathList_four hnd e1 e2 e3 n1 n2 n3, rfl, rfl⟩, ⟨1, rfl⟩, ?_⟩
  intro w hw
  simp only [interior, List.tail_cons, List.dropLast, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hbX
  · exact haX

/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path from `p₁` to `pₙ` off `X` with
odd length, such that `p₁` and `pₙ` are `X`-complete. Then some edge of `P` is `X`-complete, or `P`
has length at least five and some `a, b ∈ X` form a leap for `P`, or `P` has length three with
internal vertices `c, d` joined by an odd antipath whose interior lies in `X`. This is statement 2.1
of Chudnovsky, Robertson, Seymour and Thomas (2006). It is due to Roussel and Rubio. -/
theorem completeEdge_or_leap_or_short_antipath [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X :
    Set V)
    (hX : AnticonnectedSet G X) (p : List V) (p₁ pn : V)
    (hp : IsPathFrom G p p₁ pn) (hpX : ∀ w ∈ p, w ∉ X)
    (hodd : Odd (pathLength p))
    (hp₁ : VertexComplete G p₁ X) (hpn : VertexComplete G pn X) :
    (∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v) ∨
    (5 ≤ pathLength p ∧ ∃ a ∈ X, ∃ b ∈ X, IsLeapForPath G p a b) ∨
    (pathLength p = 3 ∧ ∃ c d : V, interior p = [c, d] ∧
      ∃ q : List V, IsAntipathFrom G q c d ∧ Odd (pathLength q) ∧
        ∀ w ∈ interior q, w ∈ X) := by
  classical
  have hodd2 : pathLength p % 2 = 1 := Nat.odd_iff.mp hodd
  rcases completeEdge_parity_or_leap_or_antipath G hG X hX p p₁ pn hp hpX hp₁ hpn with
    hpar | hleap | hanti
  · left
    obtain ⟨-, -, hpos⟩ := completeEdgeIndices_equiv_completeEdges G X p p₁ pn hp
    exact hpos (by omega)
  · obtain ⟨-, hge3, a, haX, b, hbX, hlp⟩ := hleap
    by_cases h5 : 5 ≤ pathLength p
    · exact Or.inr (Or.inl ⟨h5, a, haX, b, hbX, hlp⟩)
    · have h3 : pathLength p = 3 := by omega
      have hplen : p.length = 4 := by have := length_eq_pathLength_add_one hp.isPathList; omega
      right; right
      rcases p with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, tl⟩⟩⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at hplen <;> try omega
      have htl : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst htl
      exact ⟨rfl, x1, x2, rfl, [x1, b, a, x2],
        short_antipath_of_length_three_leap haX hbX hlp⟩
  · exact Or.inr (Or.inr hanti)

end PaperLib.PerfectGraph
