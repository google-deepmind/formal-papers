/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.Transition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CompleteEnd
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours

/-!
# A rim vertex with neighbours on both sides of the path

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `R` be a path from `f` to `g` off the
rim with no `Y`-complete vertex. Suppose the only rim neighbours of the vertices of `R` other than
`g` are the ends `z` and `a` of a `Y`-complete edge, `f` is the only neighbour of `z` on `R`, and
`a` has another neighbour on `R`. This file shows that `g` cannot have only rim neighbours of the
wheel parity of `a`, one of them not adjacent to `z`.

The arm at `z` that starts at the other rim neighbour `b` gives a transition, so `z` and its two rim
neighbours are `Y`-complete. This arm gives one side path. The part of `R` from its last neighbour
of `a` to `g` gives the other one.

## Main results

* `WheelPath.false_of_shared_neighbour`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ} {R T : List V}
  {f g z a b q : V}

namespace WheelPath

variable (h : WheelPath G C Y π R f g)
include h

/-- Suppose `b` is the only `Y`-complete vertex of the arm `T` that starts at the rim neighbour `b`
of `z`. Then the other rim neighbour `a` of `z` has no neighbour on `T`. Otherwise the rim consists
of `z`, `a` and `T`, so it has at most three `Y`-complete vertices. -/
private theorem not_adj_arm (hz : IsRimNeighbours G C z a b) (hT : RimArm G C g z b q T)
    (hTY : ∀ y ∈ T, VertexComplete G y Y → y = b) : ∀ y ∈ T, ¬ G.Adj a y := by
  intro y hy hay
  obtain ⟨v, hv, hvY, hvz, hva, hvb⟩ := h.isWheel.exists_vertexComplete_ne z a b
  rcases hz.mem_of_connectedSet h.isHoleList
    (hT.isPathFrom.isPathList.connectedSet_setOf_mem.union_singleton ⟨y, hy, hay⟩)
    (fun w hw => hw.elim (fun hw => ⟨hT.subset w hw, ne_of_mem_of_not_mem hw hT.notMem⟩)
      fun hw => hw.symm ▸ ⟨hz.left_mem, hz.adj_left.ne'⟩) (Or.inr rfl)
    (Or.inl hT.isPathFrom.ends_mem.1) hv hvz with hvT | hva'
  exacts [hvb (hTY v hvT hvY), hva hva']

/-- Suppose `z` is `Y`-complete with rim neighbours `a` and `b`, the arm `T` that starts at `b`
avoids `a` and gives a transition, and `a` has a neighbour on `R` other than `f`. Then the part of
`R` from its last neighbour of `a` to `g` gives a side path. Its length has the right parity, since
together with `T` it forms a path between `a` and `b` that `z` sees only at the ends. -/
private theorem exists_sidePath [Finite V] (hz : IsRimNeighbours G C z a b)
    (hzY : VertexComplete G z Y) (hT : RimArm G C g z b q T) (haT : a ∉ T)
    (hzT : Transition G C R f g (z :: T) z q) (hzq : π z ≠ π q)
    (hRz : ∀ x ∈ R, (G.Adj x z ↔ x = f)) (haR : ∃ x ∈ R, x ≠ f ∧ G.Adj a x) :
    ∃ P, SidePath G C Y R f g z a [a] P := by
  have hTY := hT.vertexComplete_iff hz.symm h hzT hzq hzY
  obtain ⟨S, s, hSR, hSf, hS, hSa⟩ := h.isPathFrom.exists_suffix_from_last_of_ne haR
  have hP := hS.cons_of_seesOnly ⟨fun haS => h.notMem a (hSR.subset haS) hz.left_mem, hSa⟩
  have hQ := hP.append hT.isPathFrom.reverse
    (fun x hx hxT => by
      rw [List.mem_reverse] at hxT
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [haT hxT, h.notMem x (hSR.subset hx) (hT.subset x hxT)])
    fun x hx y hy => by
      rw [List.mem_reverse] at hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact iff_of_false (h.not_adj_arm hz hT (fun y hy => (hTY y hy).mp) y hy)
          fun he => h.notMem g h.isPathFrom.ends_mem.2 (he.1 ▸ hz.left_mem)
      · rw [hzT.adj_iff x (hSR.subset hx) y (List.mem_cons_of_mem _ hy)]
        exact or_iff_right fun he => hSf (he.1 ▸ hx)
  have heven := even_pathLength_of_common_neighbour h.inF6.isBerge hQ (hz.not_adj h.isHoleList)
    hz.adj_left hz.adj_right fun w hw hzw => by
      obtain ⟨hw, hwa, hwb⟩ := hQ.mem_interior_iff.mp hw
      rcases List.mem_append.mp hw with hw | hw
      · have hw := (List.mem_cons.mp hw).resolve_left hwa
        exact hSf ((hRz w (hSR.subset hw)).mp hzw.symm ▸ hw)
      · exact hwb ((hT.adj_iff_eq hz.symm hzT.isPathFrom (List.mem_reverse.mp hw)).mp hzw)
  exact ⟨a :: S,
    { isPathList := isPathList_singleton G a
      adj := hz.adj_left
      mem := List.mem_singleton_self a
      subset := by simp [hz.left_mem, hz.adj_left.ne']
      eq_of_vertexComplete := by simp
      isPathFrom := hP
      mem_or := fun x hx => (List.mem_cons.mp hx).imp List.mem_singleton.mpr
        fun hx => ⟨hSR.subset hx, ne_of_mem_of_not_mem hx hSf⟩
      even_length_add := by
        have h1 := hzT.even_length_add h (ne_of_apply_ne π hzq)
        have h2 := hT.isPathFrom.isPathList.length_pos
        rw [pathLength, List.length_append, List.length_reverse] at heven
        rw [List.length_cons] at h1
        rw [Nat.even_iff] at *
        omega }⟩

/-- Let `za` be a rim edge whose ends have opposite wheel parity. Suppose `f` is the only neighbour
of `z` on `R`, the vertex `a` has a neighbour on `R` other than `f`, and the vertices of `R` other
than `g` have no other rim neighbours. Then it is impossible that all rim neighbours of `g` have the
wheel parity of `a` and one of them is not adjacent to `z`. -/
theorem false_of_shared_neighbour [Finite V] (hz : z ∈ C) (ha : a ∈ C) (hza : G.Adj z a)
    (hπ : π z ≠ π a) (hRz : ∀ x ∈ R, (G.Adj x z ↔ x = f))
    (hR : ∀ x ∈ R, x ≠ g → ∀ c ∈ C, G.Adj x c → c = z ∨ c = a)
    (haR : ∃ x ∈ R, x ≠ f ∧ G.Adj a x) (hg : ∀ c ∈ C, G.Adj g c → π c ≠ π z)
    (hg' : ∃ x ∈ C, G.Adj g x ∧ ¬ G.Adj z x) : False := by
  obtain ⟨b, hzab⟩ := h.isHoleList.exists_isRimNeighbours_of_adj hz ha hza
  obtain ⟨x, hx, hgx, hzx⟩ := hg'
  have hxz : x ≠ z := fun he => hg x hx hgx (congrArg π he)
  obtain ⟨-, hzY, haY⟩ := (h.ne_iff_edgeComplete hz ha hza).mp hπ
  obtain ⟨p, q, T, T', hT, hT', hTT⟩ := hzab.exists_arms h.isHoleList ⟨x, hx, hxz, hgx⟩
  have haT := hT.isPathFrom.ends_mem.1
  have hbT := hT'.isPathFrom.ends_mem.1
  have haT' : a ∉ T' := fun haT' => by
    rcases hTT with ⟨rfl, -, hmeet, hcover⟩ | hTT
    · obtain rfl := hmeet a haT haT'
      have hxa : x = a := by
        rcases hcover x hx with rfl | hxT | hxT
        exacts [absurd rfl hxz, (hT.adj_iff x hxT).mp hgx, (hT'.adj_iff x hxT).mp hgx]
      exact hzx (hxa ▸ hza)
    · exact (hTT a haT a haT').1 rfl
  have hzq : π z ≠ π q := (hg q hT'.last_mem hT'.adj_last).symm
  have hzT' : Transition G C R f g (z :: T') z q := hT'.transition hzab.symm haT'
    ((hRz f h.isPathFrom.ends_mem.1).mpr rfl) (fun x hx => (hRz x hx).mp)
    fun x hx y hy hxy => by
      by_contra hxg
      exact (hR x hx hxg y (hT'.subset y hy) hxy).elim (ne_of_mem_of_not_mem hy hT'.notMem)
        (ne_of_mem_of_not_mem hy haT')
  have hbY := (hT'.vertexComplete_iff hzab.symm h hzT' hzq hzY b hbT).mpr rfl
  have hE : CompleteEnd G C Y π R f g z :=
    { h with
      mem := hz
      vertexComplete := hzY
      vertexComplete_of_adj := fun x hx hzx => by
        rcases hzab.eq_or_eq x hx hzx with rfl | rfl <;> assumption
      adj_iff := hRz
      ne_of_adj := fun x hx c hc hxc => by
        by_cases hxg : x = g
        · exact Or.inr (hg c hc (hxg ▸ hxc))
        · rcases hR x hx hxg c hc hxc with rfl | rfl
          exacts [Or.inl rfl, Or.inr hπ.symm]
      adj_of_adj := fun x hx hxg c hc hxc => by
        rcases hR x hx hxg c hc hxc with rfl | rfl
        exacts [Or.inl rfl, Or.inr hza] }
  obtain ⟨P, hP⟩ := h.exists_sidePath hzab hzY hT' haT' hzT' hzq hRz haR
  exact hE.false_of_sidePaths hzab hP (hT'.sidePath hzab.symm h hzT' hzq hzY)
    ⟨x, hx, hgx, hxz, hzx⟩

end WheelPath

end PaperLib.PerfectGraph
