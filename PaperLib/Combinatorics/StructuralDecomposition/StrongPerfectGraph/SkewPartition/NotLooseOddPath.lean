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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.K33MinusEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.MixedParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# Odd paths across a non-loose skew partition

Let `G` be in `F₆` and let `(A, B)` be a skew partition of `G` that is not loose. This file shows
that no odd path with interior in `A` joins two nonadjacent vertices of `B`. Such a path has length
three, say `b₁-a₁-a₁'-b₁'`. It can be moved into a second component of `A`, which gives a path
`b₁-a₂-a₂'-b₁'`. The path is also the antipath `a₁-b₁'-b₁-a₁'`, which can be moved into a second
anticomponent of `B`. This gives the antipath `a₁-b₂'-b₂-a₁'`, which is also the path
`b₂'-a₁'-a₁-b₂`. All adjacencies among these eight vertices are now known, except for those between
`{a₂, a₂'}` and `{b₂, b₂'}`. Since `G` has no odd hole, these form a matching with two edges. For
one matching the eight vertices induce a double diamond. For the other they induce the line graph of
`K₃,₃` minus an edge. Neither can occur in `F₆`.

## Main results

* `no_odd_path_of_not_loose`: no odd path with interior in `A` joins two nonadjacent vertices of
  `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}

/-- Let `G` be in `F₆` with a skew partition `(A, B)` that is not loose. An odd path with interior
in `A` between nonadjacent vertices of `B` has length three. If it had length at least five, then
some interior vertex would be complete to an anticomponent of `B` that does not contain the ends. -/
private theorem exists_eq_four_of_not_loose (hG : InF6 G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) {p : List V} {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    (huv : ¬ G.Adj u v) (hp : IsPathFrom G p u v) (hint : ∀ x ∈ interior p, x ∈ A)
    (hodd : Odd (pathLength p)) : ∃ x y, p = [u, x, y, v] := by
  refine hp.exists_eq_four_of_odd_pathLength hodd (not_le.mp fun h5 => ?_) huv
  have hne : u ≠ v := hp.ends_ne (by omega)
  obtain ⟨B₁, hB₁, huB₁⟩ := exists_isComponent_mem Gᶜ B hu
  obtain ⟨B₂, hB₂, hB₂ne⟩ := exists_isComponent_ne hAB.not_anticonnectedSet B₁
  have hdisj := Set.disjoint_right.mp (hB₂.disjoint hB₁ hB₂ne)
  obtain ⟨w, hw, hwB₂⟩ := exists_vertexComplete_interior_of_odd_path hG.toInF5 hp hodd h5
    hB₂.connectedSet (IsAnticomponent.vertexComplete_of_notMem hB₂ hu (hdisj huB₁))
    (IsAnticomponent.vertexComplete_of_notMem hB₂ hv (hdisj (hB₁.mem_of_adj huB₁ hv ⟨hne, huv⟩)))
  exact hAB.not_vertexComplete_of_not_loose hnl (hint w hw) hB₂ hwB₂

/-- Let `G` be in `F₆`, and let `(A, B)` be a skew partition of `G` that is not loose. Then no odd
path joins two nonadjacent vertices of `B` with interior in `A`. -/
theorem no_odd_path_of_not_loose (hG : InF6 G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) {P : List V} {b₁ b₁' : V} (hb₁ : b₁ ∈ B) (hb₁' : b₁' ∈ B)
    (hnadj : ¬ G.Adj b₁ b₁') (hP : IsPathFrom G P b₁ b₁') (hintP : ∀ x ∈ interior P, x ∈ A)
    (hodd : Odd (pathLength P)) : False := by
  have hABc := isSkewPartition_compl.mpr hAB
  have hnlc := mt IsLooseSkewPartition.of_compl hnl
  obtain ⟨a₁, a₁', rfl⟩ := exists_eq_four_of_not_loose hG hAB hnl hb₁ hb₁' hnadj hP hintP hodd
  have ha₁ : a₁ ∈ A := hintP a₁ (by simp [interior])
  have ha₁' : a₁' ∈ A := hintP a₁' (by simp [interior])
  obtain ⟨h₁, h₂, h₃, h₄, -, h₅⟩ := isPathList_four_iff.mp hP.isPathList
  obtain ⟨A₁, hA₁, ha₁A₁⟩ := exists_isComponent_mem G A ha₁
  have ha₁'A₁ : a₁' ∈ A₁ := hA₁.mem_of_adj ha₁A₁ ha₁' h₂
  obtain ⟨A₂, hA₂, hA₂ne⟩ := exists_isComponent_ne hAB.not_connectedSet A₁
  have hanti := hA₁.anticomplete hA₂ hA₂ne.symm
  obtain ⟨B₁, hB₁, hb₁B₁⟩ := exists_isComponent_mem Gᶜ B hb₁
  have hb₁'B₁ : b₁' ∈ B₁ :=
    hB₁.mem_of_adj hb₁B₁ hb₁' ⟨fun h => h₄ (h ▸ h₃.symm), hnadj⟩
  obtain ⟨B₂, hB₂, hB₂ne⟩ := exists_isComponent_ne hAB.not_anticonnectedSet B₁
  have hcomp : ∀ x ∈ B₁, ∀ y ∈ B₂, G.Adj x y := fun x hx y hy =>
    IsAnticomponent.vertexComplete_of_notMem hB₂ (hB₁.subset hx)
      (Set.disjoint_right.mp (hB₂.disjoint hB₁ hB₂ne) hx) y hy
  -- the path `b₁-a₂-a₂'-b₁'` through `A₂`
  obtain ⟨R, hR, hRint, hRodd⟩ :=
    exists_odd_path_in_component hG.isBerge hAB hnl hb₁ hb₁' hnadj hP hintP hodd hA₂
  obtain ⟨a₂, a₂', rfl⟩ := exists_eq_four_of_not_loose hG hAB hnl hb₁ hb₁' hnadj hR
    (fun x hx => hA₂.subset (hRint x hx)) hRodd
  have ha₂ : a₂ ∈ A₂ := hRint a₂ (by simp [interior])
  have ha₂' : a₂' ∈ A₂ := hRint a₂' (by simp [interior])
  -- the antipath `a₁-b₂'-b₂-a₁'` through `B₂`
  obtain ⟨Q, hQ, hQint, hQodd⟩ := exists_odd_path_in_component hG.isBerge.compl hABc hnlc ha₁ ha₁'
    (fun h => h.2 h₂) ⟨hP.isPathList.compl_four, rfl, rfl⟩ (by simp [interior, hb₁, hb₁'])
    ⟨1, rfl⟩ hB₂
  obtain ⟨b₂', b₂, rfl⟩ := exists_eq_four_of_not_loose hG.compl hABc hnlc ha₁ ha₁'
    (fun h => h.2 h₂) hQ (fun x hx => hB₂.subset (hQint x hx)) hQodd
  have hb₂ : b₂ ∈ B₂ := hQint b₂ (by simp [interior])
  have hb₂' : b₂' ∈ B₂ := hQint b₂' (by simp [interior])
  have hS : IsPathList G [b₂', a₁', a₁, b₂] := by simpa using hQ.isPathList.compl_four
  -- each of `b₂, b₂'` sees `a₂` or `a₂'`, and none of `a₂, a₂'` sees both `b₂` and `b₂'`
  have hsee : ∀ w ∈ B₂, G.Adj w a₂ ∨ G.Adj w a₂' := fun w hw => by
    simpa [interior] using exists_adj_interior_of_odd_pathLength hG.isBerge hR hnadj
      (hcomp b₁ hb₁B₁ w hw).symm (hcomp b₁' hb₁'B₁ w hw).symm hRodd
  obtain ⟨l₁, -, l₃, l₄, l₆, l₅⟩ := isPathList_four_iff.mp hS
  have hmiss : ∀ v ∈ A₂, ¬ (G.Adj v b₂' ∧ G.Adj v b₂) := fun v hv h => by
    have : G.Adj v a₁' ∨ G.Adj v a₁ := by
      simpa [interior] using exists_adj_interior_of_odd_pathLength hG.isBerge
        (p := [b₂', a₁', a₁, b₂]) ⟨hS, rfl, rfl⟩ l₆ h.1 h.2 ⟨1, rfl⟩
    exact this.elim (fun h => hanti ha₁'A₁ hv h.symm) fun h => hanti ha₁A₁ hv h.symm
  -- the two paths between `b₁` and `b₁'` form a hole of length six
  have hPint : ∀ x ∈ interior [b₁, a₁, a₁', b₁'], x ∈ A₁ := by simp [interior, ha₁A₁, ha₁'A₁]
  have hC := (hP.isHoleList_append_interior_reverse hR (by simp)
    (fun x hx hx' => Set.disjoint_left.mp (hA₁.disjoint hA₂ hA₂ne.symm)
      (hPint x hx) (hRint x hx')) fun x hx y hy => hanti (hPint x hx) (hRint y hy)).1
  refine hG.false_of_isHoleList_six (e := a₂') (f := a₂) hC (hcomp b₁ hb₁B₁ b₂' hb₂')
    (hcomp b₁ hb₁B₁ b₂ hb₂) (hcomp b₁' hb₁'B₁ b₂' hb₂') (hcomp b₁' hb₁'B₁ b₂ hb₂) l₆
    ⟨l₃, fun h => l₄ h.symm⟩ ⟨l₁.symm, l₅⟩ ?_
  have m₁ := hmiss a₂ ha₂
  have m₂ := hmiss a₂' ha₂'
  have s₁ := hsee b₂ hb₂
  have s₂ := hsee b₂' hb₂'
  rw [G.adj_comm a₂' b₂, G.adj_comm a₂' b₂', G.adj_comm a₂ b₂', G.adj_comm a₂ b₂] at *
  tauto

end PaperLib.PerfectGraph
