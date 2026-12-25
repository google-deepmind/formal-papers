/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# Paths between two complete vertices

Let `G` be in `F₁₁`, and let `X, Y` be anticonnected sets that are complete to each other. This file
shows that a path whose first vertex is its only `X`-complete vertex and whose last vertex is its
only `Y`-complete vertex has odd length. If the length were even, the result on even paths with
complete ends would show that the path is `a-c-b`, and would give an antipath between `c` and `b`
with interior in `X` and an antipath between `a` and `c` with interior in `Y`. Since `a` and `b` are
nonadjacent, these two antipaths close into an antihole of length more than four, which is
impossible in `F₁₁`.

## Main results

* `odd_pathLength_of_unique_ends`: the parity of the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₁₁`, and let `X, Y` be anticonnected and complete to each other. If a path `p`
has distinct ends `a` and `b`, where `a` is its only `X`-complete vertex and `b` is its only
`Y`-complete vertex, then `p` has odd length. -/
theorem odd_pathLength_of_unique_ends [Finite V] (hG : InF11 G) {X Y : Set V}
    (hX : AnticonnectedSet G X) (hY : AnticonnectedSet G Y) (hXY : G.IsCompleteBetween X Y)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hab : a ≠ b)
    (hXp : ∀ w ∈ p, (VertexComplete G w X ↔ w = a))
    (hYp : ∀ w ∈ p, (VertexComplete G w Y ↔ w = b)) : Odd (pathLength p) := by
  by_contra hodd
  obtain ⟨-, c, rfl, Q, R, ⟨hQ, hQX⟩, ⟨hR, hRY⟩, -⟩ :=
    length_two_and_antipaths_of_even_path hG.toInF5 hX hY hXY hp (Nat.not_odd_iff_even.mp hodd)
      (hp.one_le_pathLength_of_ends_ne hab) hXp hYp
  have hac : G.Adj a c := hp.adj_second (by simp)
  have hcb : G.Adj c b := (hp.adj_penultimate (by simp)).symm
  have hnab : ¬ G.Adj a b := hp.not_adj_of_two_le_pathLength (by simp [pathLength_cons])
  have haX : VertexComplete G a X := (hXp a (by simp)).mpr rfl
  have hbY : VertexComplete G b Y := (hYp b (by simp)).mpr rfl
  have hQmem : ∀ w ∈ Q, w = c ∨ w = b ∨ w ∈ X := fun w hw =>
    hQ.mem_ends_or_mem_of_interior_subset hQX hw
  -- the antipath from `c` to `a` through `X` and `b`
  have hQa : IsAntipathFrom G (Q ++ [a]) c a := by
    refine hQ.isPathFrom.concat ⟨hab, hnab⟩ (fun ha => ?_) fun w hw hwb hadj => ?_
    · rcases hQmem a ha with h | h | h
      exacts [hac.ne h, hab h, G.irrefl (haX a h)]
    · rcases hQmem w hw with rfl | h | h
      exacts [hadj.2 hac, hwb h, hadj.2 (haX w h)]
  have hQaY : ∀ w ∈ interior (Q ++ [a]), w ∈ {w | VertexComplete G w Y} := by
    intro w hw
    obtain ⟨hwQ, hwc, hwa⟩ := hQa.mem_interior_iff.mp hw
    rcases hQmem w (by simpa [hwa] using hwQ) with h | rfl | h
    exacts [(hwc h).elim, hbY, fun y hy => hXY h hy]
  obtain ⟨hhole, hlen⟩ := isAntiholeList_of_two_antipaths (X := Y)
    (fun _ hy _ hw => (hw _ hy).symm) hac.symm hQa hQaY hR.reverse
    fun w hw => hRY w (mem_interior_reverse.mp hw)
  have hQ3 := hQ.three_le_length_of_adj hcb
  have hR3 := hR.three_le_length_of_adj hac
  rw [hG.length_eq_four hhole] at hlen
  simp only [pathLength.eq_1, List.length_append, List.length_reverse, List.length_singleton]
    at hlen
  omega

end PaperLib.PerfectGraph
