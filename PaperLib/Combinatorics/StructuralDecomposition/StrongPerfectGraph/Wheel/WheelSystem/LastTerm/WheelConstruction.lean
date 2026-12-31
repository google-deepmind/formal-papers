/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.ExtendedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrefix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CenterPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CompleteEnd
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CompletePrefix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CompleteRun
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.ReturnPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.WheelFromPath.CompleteEndsWheel
import Mathlib.Tactic.TypeStar

/-!
# The wheel

In the situation of the last-term theorem, fix an attaching path `d-f-⋯-l` that every member of `Y`
sees and an extended path `d-f-⋯-e`. This file finds a wheel with hub `Y`. We may assume that no
return path starts at a `Y`-complete vertex, since such a return path gives a wheel. So `e` is the
only possible `X`-complete vertex of the extended path.

Let `r` be the first `X`-complete vertex of the attaching path. Then `z-d-f-⋯-r` is an even path
whose only `X`-complete vertices are its ends. Both ends are `Y`-complete, since there is no
pseudowheel, so the path has an even number of `Y`-complete edges. Let `a` be the last neighbour of
`c` between `f` and `r`. The part from `a` to `r` is a return path. With `c` in front it has an odd
number of `Y`-complete edges, and `a` is not `Y`-complete. So the path `d-f-⋯-a` has an odd number
of `Y`-complete edges. It contains four consecutive vertices that make `z-d-f-⋯-r` a path that gives
a wheel.

## Main results

* `IsExtendedPath.exists_wheel`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f l e s r : V} {p q P : List V}

/-- If some vertex `v ≠ e` of an extended path `d-f-⋯-e` is `X`-complete, then there is a wheel with
hub `Y`. The term `s` is not adjacent to `v`, so `s = c`. The path from `e` back to the last
`X`-complete vertex before it is a return path, and `e` is `Y`-complete. -/
private theorem IsExtendedPath.exists_wheel_of_vertexComplete [Finite V]
    (hq : IsExtendedPath G X A c d p q f e s) (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hpY : HubHasNeighbours G Y A d p)
    (hex : ∃ v ∈ q, v ≠ e ∧ VertexComplete G v X) : ∃ C, IsWheel G C Y := by
  obtain ⟨v, hv, hve, hvX⟩ := hex
  obtain rfl : s = c := hq.term_mem.resolve_left fun hsX =>
    hve ((hq.term_adj_iff v hv).mp (hvX s hsX).symm)
  obtain ⟨S, r, hSq, hS, hSr⟩ := hq.isPathFrom.reverse.exists_prefix_to_first
    (Q := fun v => VertexComplete G v X) ⟨v, List.mem_reverse.mpr hv, hvX⟩
  have hSq' : ∀ v ∈ S, v ∈ q := fun v hv => List.mem_reverse.mp (hSq.subset hv)
  have hret : IsReturnPath G X A s p S e r :=
    ⟨⟨hS, fun v hv => hq.term_adj_iff v (hSq' v hv), hSr⟩, fun v hv => hq.mem v (hSq' v hv)⟩
  exact hret.exists_wheel hp h hq.exists_not_adj (hq.vertexComplete_last hp h hpY)

/-- Let the initial part `P` of the attaching path end in its first `X`-complete vertex `r`. If `e`
is the only possible `X`-complete vertex of the extended path, then the extended path is an initial
part of `P`. -/
private theorem IsExtendedPath.isPrefix_of_vertexComplete (hq : IsExtendedPath G X A c d p q f e s)
    (hPp : P <+: p) (hP : IsPathFrom G P f r) (hrX : VertexComplete G r X)
    (hno : ∀ v ∈ q, v ≠ e → ¬ VertexComplete G v X) : q <+: P := by
  refine (hq.isPrefix.elim (List.prefix_or_prefix_of_prefix hPp)
    fun hpq => Or.inl (hPp.trans hpq)).elim (fun hPq => ?_) id
  -- If `P` is an initial part of the extended path, then `r = e`, so the two paths are equal.
  have hrP := hP.ends_mem.2
  obtain rfl : r = e := by_contra fun hre => hno r (hPq.subset hrP) hre hrX
  rw [hq.isPathFrom.eq_of_isPrefix_of_mem hPq hrP]

/-- Let `d-f-⋯-l` be an attaching path that every member of `Y` sees, and let `d-f-⋯-e` be an
extended path. Then there is a wheel with hub `Y`. -/
theorem IsExtendedPath.exists_wheel [Finite V] (hq : IsExtendedPath G X A c d p q f e s)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d)
    (hpY : HubHasNeighbours G Y A d p) : ∃ C, IsWheel G C Y := by
  by_cases hno : ∃ v ∈ q, v ≠ e ∧ VertexComplete G v X
  · exact hq.exists_wheel_of_vertexComplete hp h hpY hno
  push Not at hno
  have hdX := hq.not_vertexComplete_last_term hp h hno
  -- The part `P` of the attaching path up to the first `X`-complete vertex `r`.
  obtain ⟨P, r, hPp, hP, hPr⟩ := hp.isPathFrom.exists_prefix_to_first
    (Q := fun v => VertexComplete G v X) ⟨l, hp.last_mem, hp.vertexComplete_last h⟩
  have hrX := (hPr r hP.ends_mem.2).mpr rfl
  have hqP := hq.isPrefix_of_vertexComplete hPp hP hrX hno
  have hP3 : 3 ≤ P.length := (hq.three_le_length hp h).trans hqP.length_le
  have hPB : ∀ v ∈ P, v ∈ B := fun v hv => hp.mem v (hPp.subset hv)
  have hPd : ∀ v ∈ P, (G.Adj d v ↔ v = f) := fun v hv => hp.adj_iff v (hPp.subset hv)
  have hdP := h.isPathFrom_cons h.adj_last hP hPB hPd
  have hends := h.isCompleteEndsPath (Or.inr rfl) hdX ⟨hP, hPd, hPr⟩ hPB hP3
  -- The vertex `e` is `Y`-complete. As there is no pseudowheel, `r` is `Y`-complete too.
  have heP := hqP.subset hq.last_mem
  have hrY : VertexComplete G r Y := by
    by_contra hrY
    exact h.not_isPseudowheel X _ z r ⟨hends, h.center_hub, ⟨e, by simp [heP],
      ne_of_mem_of_not_mem (hPB e heP) h.center_notMem, hq.vertexComplete_last hp h hpY⟩,
      h.not_last_hub, hrY⟩
  -- The part `S` of `P` from the last neighbour `a` of `c` on is a return path.
  have hcP : ∃ v ∈ P, G.Adj c v := (hq.exists_adj c (Or.inr rfl)).elim
    (hp.exists_adj_prefix h hPp hP hP3 hrX hdX) fun ⟨w, hw, hcw⟩ => ⟨w, hqP.subset hw, hcw⟩
  obtain ⟨S, a, ⟨L, rfl⟩, hS, hSc⟩ := hP.exists_suffix_from_last hcP
  have hret : IsReturnPath G X A c p S a r :=
    ⟨⟨hS, hSc, fun v hv => hPr v (List.mem_append_right L hv)⟩,
      fun v hv => Or.inr (hPp.subset (List.mem_append_right L hv))⟩
  by_cases haY : VertexComplete G a Y
  · exact hret.exists_wheel hp h hq.exists_not_adj haY
  -- The path `c-a-⋯-r` has an odd number of `Y`-complete edges, and `ca` is not one of them.
  have hSB : ∀ v ∈ S, v ∈ B := fun _ => hret.mem_right hp h
  have hcS := h.isPathFrom_cons h.adj_center hS hSB hSc
  have hcodd := odd_ncard_listCompleteEdges_of_no_interior_adj h.inF7.isBerge h.hub_anticonnected
    hcS (by rw [pathLength_cons]; exact hret.odd_length hp h hq.exists_not_adj)
    (h.term_hub c (Or.inr rfl)) hrY h.center_hub fun v hv => by
      obtain ⟨hvS, hvc, -⟩ := hcS.mem_interior_iff.mp hv
      exact h.not_adj v (hSB v ((List.mem_cons.mp hvS).resolve_left hvc))
  obtain ⟨S, rfl⟩ := List.head?_eq_some_iff.mp hS.head?_eq
  -- The path `z-d-f-⋯-r` has an even number of them, and `zd` is not one of them.
  have hPeven := even_ncard_listCompleteEdges_of_even h.inF7.isBerge h.hub_anticonnected
    hends.isPathFrom (hends.even_pathLength h.inF7.toInF5) h.center_hub hrY
  rw [← Nat.not_even_iff_odd, hcS.isPathList.even_ncard_listCompleteEdges_cons_cons,
    iff_true_right fun hE : EdgeComplete G Y c a => haY hE.2.2] at hcodd
  rw [hends.isPathFrom.isPathList.even_ncard_listCompleteEdges_cons_cons,
    iff_true_right fun hE : EdgeComplete G Y z d => h.not_last_hub hE.2.2,
    ← List.cons_append, hdP.isPathList.ncard_listCompleteEdges_append, Nat.even_add] at hPeven
  -- So the path from `d` to `a` has an odd number of them.
  obtain ⟨b₁, b₂, b₃, b₄, hinf, h₂, h₃, h₁₄⟩ := (hdP.of_append_cons
    (L := d :: L)).1.exists_infix_of_odd_ncard h.not_last_hub haY (Nat.not_even_iff_odd.mp fun he =>
    hcodd (hPeven.mp he))
  have hinf' : [b₁, b₂, b₃, b₄] <:+: z :: d :: (L ++ a :: S) := hinf.trans ⟨[z], S, by simp⟩
  -- One of `b₁` and `b₄` is `Y`-complete, so both are.
  have h₁ := (hends.vertexComplete_or h.inF7 hinf' h₂ h₃).elim id h₁₄.mpr
  exact exists_wheel_of_path_with_complete_ends h.inF7 hends
    (Or.inr (Or.inl ⟨b₁, b₂, b₃, b₄, hinf', h₁, h₂, h₃, h₁₄.mp h₁⟩))

end PaperLib.PerfectGraph
