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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Spoke
import Mathlib.Tactic.TypeStar

/-!
# A path across a cycle with two complete edges

Let `G` be in `F₆`. Let `f₁-Q-f₂-R-f₁` be a cycle whose only possible chord is `f₁f₂`, so `Q` and
`R` are its two sides, and let `F` be a path from `f₁` to `f₂` whose internal vertices have no
neighbours on the cycle other than `f₁` and `f₂`. Let `Y` be an anticonnected set, and suppose the
`Y`-complete vertices of each side are the ends of one edge. This file shows that `F` contains a
`Y`-complete vertex.

Suppose not. The hole `f₁-F-f₂-R-f₁` is even, and so is the path between the complete edges
through `f₁`. So the path from the complete edge of `Q` through `F` to the complete edge of `R` is
odd, and it has length three. By symmetry the cycle has six vertices and `F` is an edge. Then an
antipath through `Y` gives a long prism in the complement of `G`, which does not exist in `F₆`.

## Main definitions

* `CrossedCycle`: a cycle with two sides and a path between them

## Main results

* `crossing_path_hits_yComplete`: the path contains a complete vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y : Set V} {A B C D F Q R : List V}
  {c d e f₁ f₂ g q₁ q₂ r₁ r₂ : V}

/-- The list `f₁-Q-f₂-R-f₁` is a cycle that is induced except possibly for the edge `f₁f₂`, and `F`
is a path from `f₁` to `f₂` whose internal vertices have no neighbours on the cycle other than `f₁`
and `f₂`. The side `Q` goes from `q₁` to `q₂`, and the side `R` goes from `r₁` to `r₂`. Each side
has at least two vertices, so the cycle has length at least six. -/
structure CrossedCycle (G : SimpleGraph V) (F Q R : List V) (f₁ f₂ q₁ q₂ r₁ r₂ : V) : Prop where
  /-- The list `F` is a path from `f₁` to `f₂`. -/
  isPathFrom : IsPathFrom G F f₁ f₂
  /-- The first side is a path from `q₁` to `q₂`. -/
  isPathFrom_left : IsPathFrom G Q q₁ q₂
  /-- The second side is a path from `r₁` to `r₂`. -/
  isPathFrom_right : IsPathFrom G R r₁ r₂
  /-- The ends of `F` are different. -/
  ne : f₁ ≠ f₂
  /-- The first side has at least two vertices. -/
  two_le_left : 2 ≤ Q.length
  /-- The second side has at least two vertices. -/
  two_le_right : 2 ≤ R.length
  /-- The only edges between `F` and the first side are `f₁q₁` and `f₂q₂`. -/
  adj_left_iff : JoinedAtEnds G F f₁ f₂ Q q₁ q₂
  /-- The only edges between `F` and the second side are `f₁r₁` and `f₂r₂`. -/
  adj_right_iff : JoinedAtEnds G F f₁ f₂ R r₁ r₂
  /-- There are no edges between the two sides. -/
  not_adj : ∀ x ∈ Q, ∀ y ∈ R, ¬ G.Adj x y

namespace CrossedCycle

variable (h : CrossedCycle G F Q R f₁ f₂ q₁ q₂ r₁ r₂)
include h

/-- The two sides can be exchanged. -/
theorem swap : CrossedCycle G F R Q f₁ f₂ r₁ r₂ q₁ q₂ :=
  ⟨h.isPathFrom, h.isPathFrom_right, h.isPathFrom_left, h.ne, h.two_le_right, h.two_le_left,
    h.adj_right_iff, h.adj_left_iff, fun x hx y hy hxy => h.not_adj y hy x hx hxy.symm⟩

/-- The two sides have no common vertex, since such a vertex has a neighbour on its side. -/
private theorem notMem_right : ∀ x ∈ Q, x ∉ R := by
  intro x hx hxR
  obtain ⟨y, hy, hxy⟩ := h.isPathFrom_left.isPathList.exists_adj_mem h.two_le_left hx
  exact h.not_adj y hy x hxR hxy.symm

/-- The path `F` has no vertex on the first side. Such a vertex has a neighbour on that side, so it
is `f₁` or `f₂`, and then it has a neighbour on the other side. -/
private theorem notMem_left : ∀ x ∈ F, x ∉ Q := by
  intro x hx hxQ
  obtain ⟨y, hy, hxy⟩ := h.isPathFrom_left.isPathList.exists_adj_mem h.two_le_left hxQ
  have hr := h.isPathFrom_right.ends_mem
  rcases (h.adj_left_iff x hx y hy).mp hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact h.not_adj _ hxQ _ hr.1 ((h.adj_right_iff _ hx _ hr.1).mpr (Or.inl ⟨rfl, rfl⟩))
  · exact h.not_adj _ hxQ _ hr.2 ((h.adj_right_iff _ hx _ hr.2).mpr (Or.inr ⟨rfl, rfl⟩))

omit h in
/-- Let the sides be `A-B` and `C-D`, where `A` and `C` are spokes for `f₁`, and the reverses of `B`
and `D` are spokes for `f₂`. If `F` has no `Y`-complete vertex, then `A` and `D` have one vertex and
`F` has two. This holds since `A` and `C` have an even number of vertices together, and so do `F`,
`C` and `D`. So the path through `A`, `F` and `D` has an odd number of edges. -/
private theorem length_eq_one [Finite V] (h : CrossedCycle G F (A ++ B) (C ++ D) f₁ f₂ q₁ q₂ r₁ r₂)
    (hG : InF6 G) (hY : AnticonnectedSet G Y) (hF : ∀ w ∈ F, ¬ VertexComplete G w Y)
    (hA : IsSpoke G Y f₁ A q₁ c) (hB : IsSpoke G Y f₂ B.reverse q₂ d)
    (hC : IsSpoke G Y f₁ C r₁ e) (hD : IsSpoke G Y f₂ D.reverse r₂ g) :
    A.length = 1 ∧ F.length = 2 ∧ D.length = 1 := by
  have hf := h.isPathFrom.ends_mem
  have hdB := List.mem_reverse.mp hB.isPathFrom.ends_mem.2
  have hqB := List.mem_reverse.mp hB.isPathFrom.ends_mem.1
  have hrC := hC.isPathFrom.ends_mem.1
  have hAB := List.disjoint_of_nodup_append h.isPathFrom_left.nodup
  have hCD := List.disjoint_of_nodup_append h.isPathFrom_right.nodup
  have hside : ∀ x ∈ A ++ B, ∀ y ∈ C ++ D, x ≠ y ∧ ¬ G.Adj x y := fun x hx y hy =>
    ⟨fun he => h.notMem_right x hx (he ▸ hy), h.not_adj x hx y hy⟩
  have hdA : ∀ w ∈ A, G.Adj d w → w = c := fun w hw hdw =>
    ((h.isPathFrom_left.isPathList.adj_iff_of_append hA.isPathFrom
      (by simpa using hB.isPathFrom.reverse) hw hdB).mp hdw.symm).1
  have hdf : ¬ G.Adj d f₁ := fun hdf => by
    rcases (h.adj_left_iff f₁ hf.1 d (List.mem_append_right A hdB)).mp hdf.symm with h' | h'
    exacts [hAB (h'.2 ▸ hA.isPathFrom.ends_mem.1) hdB, h.ne h'.1]
  have hAC := hA.even_length_add hG.isBerge hY (hF f₁ hf.1) hC
    (fun x hx y hy => hside x (List.mem_append_left B hx) y (List.mem_append_left D hy))
    hB.complete hdf hdA fun w hw hdw =>
      ((hside d (List.mem_append_right A hdB) w (List.mem_append_left D hw)).2 hdw).elim
  have hF2 := h.isPathFrom.two_le_length_of_ends_ne h.ne
  have hFR := even_length_add_of_ends_joined hG.isBerge h.isPathFrom h.isPathFrom_right
    h.swap.notMem_left h.adj_right_iff (Nat.add_le_add hF2 h.two_le_right)
  have hj : JoinedSpokes G Y F A D.reverse f₁ f₂ q₁ r₂ c g := by
    refine ⟨h.isPathFrom, hF, hA, hD, fun u hu w hw => ?_, fun u hu w hw => ?_, fun u hu w hw =>
      hside u (List.mem_append_left B hu) w (List.mem_append_right C (List.mem_reverse.mp hw))⟩
    · have hw' := List.mem_append_left B hw
      refine ⟨fun he => h.notMem_left u hu (he ▸ hw'), fun huw => ?_⟩
      exact ((h.adj_left_iff u hu w hw').mp huw).elim And.left fun h' => (hAB hw (h'.2 ▸ hqB)).elim
    · rw [List.mem_reverse] at hw
      have hw' := List.mem_append_right C hw
      refine ⟨fun he => h.swap.notMem_left u hu (he ▸ hw'), fun huw => ?_⟩
      exact ((h.adj_right_iff u hu w hw').mp huw).elim (fun h' => (hCD (h'.2 ▸ hrC) hw).elim)
        And.left
  have h4 := (hj.length_add_eq_four hG.toInF5 hY (by
    rw [List.length_append] at hFR
    rw [List.length_reverse]
    grind)).1
  have hA1 := hA.length_pos
  have hD1 := hD.length_pos
  rw [List.length_reverse] at h4 hD1
  omega

/-- Let `S` be a list whose entries are `f₁`, `f₂` and vertices of `Y`, and let `q₁` and `r₂` be
`Y`-complete. The only edges of the complement between `{q₁, r₂}` and `S` are `q₁f₂` and `r₂f₁`. -/
private theorem compl_adj_iff {S : List V} (hS : ∀ v ∈ S, v = f₂ ∨ v = f₁ ∨ v ∈ Y)
    (hq₁ : VertexComplete G q₁ Y) (hr₂ : VertexComplete G r₂ Y) :
    ∀ u ∈ [q₁, r₂], ∀ v ∈ S, (Gᶜ.Adj u v ↔ (u = q₁ ∧ v = f₂) ∨ (u = r₂ ∧ v = f₁)) := by
  have hq : q₁ ≠ q₂ := h.isPathFrom_left.ends_ne (Nat.le_sub_one_of_lt h.two_le_left)
  have hr : r₁ ≠ r₂ := h.isPathFrom_right.ends_ne (Nat.le_sub_one_of_lt h.two_le_right)
  have hF := h.isPathFrom.ends_mem
  have hQ := h.isPathFrom_left.ends_mem
  have hR := h.isPathFrom_right.ends_mem
  have hqr : q₁ ≠ r₂ := fun he => h.notMem_right q₁ hQ.1 (he ▸ hR.2)
  have h₁ : G.Adj q₁ f₁ := ((h.adj_left_iff f₁ hF.1 q₁ hQ.1).mpr (Or.inl ⟨rfl, rfl⟩)).symm
  have h₂ : G.Adj r₂ f₂ := ((h.adj_right_iff f₂ hF.2 r₂ hR.2).mpr (Or.inr ⟨rfl, rfl⟩)).symm
  have n₁ : ¬ G.Adj q₁ f₂ := fun ha => by
    simpa [h.ne.symm, hq] using (h.adj_left_iff f₂ hF.2 q₁ hQ.1).mp ha.symm
  have n₂ : ¬ G.Adj r₂ f₁ := fun ha => by
    simpa [h.ne, hr.symm] using (h.adj_right_iff f₁ hF.1 r₂ hR.2).mp ha.symm
  have m₁ : q₁ ≠ f₂ := fun he => h.notMem_left f₂ hF.2 (he ▸ hQ.1)
  have m₂ : r₂ ≠ f₁ := fun he => h.swap.notMem_left f₁ hF.1 (he ▸ hR.2)
  intro u hu v hv
  rw [SimpleGraph.compl_adj]
  rcases List.mem_pair.mp hu with rfl | rfl <;> rcases hS v hv with rfl | rfl | hv
  · simp [n₁, m₁]
  · simp [h₁, h.ne, hqr]
  · refine iff_of_false (fun ha => ha.2 (hq₁ v hv)) ?_
    rintro (⟨-, rfl⟩ | ⟨he, -⟩)
    exacts [n₁ (hq₁ _ hv), hqr he]
  · simp [h₂, h.ne.symm, hqr.symm]
  · simp [n₂, m₂]
  · refine iff_of_false (fun ha => ha.2 (hr₂ v hv)) ?_
    rintro (⟨he, -⟩ | ⟨-, rfl⟩)
    exacts [hqr he.symm, n₂ (hr₂ _ hv)]

/-- The case of a cycle of length six with the chord `f₁f₂`. An antipath from `f₂` to `f₁` through
`Y` and the nonadjacent pairs `q₁, r₂` and `r₁, q₂` form a long prism in the complement. -/
private theorem false_of_short (hG : InF6 G) (hY : AnticonnectedSet G Y) (hF : F.length = 2)
    (hQ : Q.length = 2) (hR : R.length = 2) (hq₁ : VertexComplete G q₁ Y)
    (hq₂ : VertexComplete G q₂ Y) (hr₁ : VertexComplete G r₁ Y) (hr₂ : VertexComplete G r₂ Y)
    (hFY : ∀ w ∈ F, ¬ VertexComplete G w Y) : False := by
  have hf := h.isPathFrom.ends_mem
  have hq := h.isPathFrom_left.ends_mem
  have hr := h.isPathFrom_right.ends_mem
  have hfa := h.isPathFrom.adj_ends_iff.mpr (by rw [pathLength, hF])
  have hqa := h.isPathFrom_left.adj_ends_iff.mpr (by rw [pathLength, hQ])
  have hra := h.isPathFrom_right.adj_ends_iff.mpr (by rw [pathLength, hR])
  have hne : ∀ x ∈ Q, ∀ y ∈ R, x ≠ y := fun x hx y hy he => h.notMem_right x hx (he ▸ hy)
  have hc : ∀ x ∈ Q, ∀ y ∈ R, Gᶜ.Adj x y := fun x hx y hy => ⟨hne x hx y hy, h.not_adj x hx y hy⟩
  obtain ⟨S, hS, hSY⟩ := hY.exists_antipath_interior_in (hFY f₂ hf.2) (hFY f₁ hf.1)
  have hSmem : ∀ v ∈ S, v = f₂ ∨ v = f₁ ∨ v ∈ Y :=
    fun v hv => hS.mem_ends_or_mem_of_interior_subset hSY hv
  have hS3 := hS.three_le_length_of_adj hfa.symm
  refine hG.not_isLongPrism_compl ⟨_, _, _, isPrism_of_paths (hne _ hq.1 _ hr.2)
    (hne _ hq.2 _ hr.1).symm h.ne.symm (isPathFrom_pair (hc _ hq.1 _ hr.2))
    (isPathFrom_pair (hc _ hq.2 _ hr.1).symm) hS ?_
    (h.compl_adj_iff hSmem hq₁ hr₂)
    (h.swap.compl_adj_iff hSmem hr₁ hq₂), 2,
    show 1 < pathLength S by rw [pathLength]; omega⟩
  intro u hu v hv
  rcases List.mem_pair.mp hu with rfl | rfl <;> rcases List.mem_pair.mp hv with rfl | rfl
  · simp [hc _ hq.1 _ hr.1]
  · simp [hqa, hne _ hq.1 _ hr.2, hne _ hq.2 _ hr.1]
  · simp [hra.symm, (hne _ hq.1 _ hr.2).symm, (hne _ hq.2 _ hr.1).symm]
  · simp [(hc _ hq.2 _ hr.2).symm]

end CrossedCycle

/-- Let `G` be in `F₆`, and let `f₁-Q-f₂-R-f₁` be a cycle of length at least six that is induced
except possibly for the edge `f₁f₂`. Let `F` be a path from `f₁` to `f₂` with no edges between its
interior and the vertices of the cycle other than `f₁` and `f₂`. Let `Y` be an anticonnected set
such that the only `Y`-complete vertices of `Q` are the ends of an edge `cd`, and the only
`Y`-complete vertices of `R` are the ends of an edge `eg`. Then some vertex of `F` is `Y`-complete.
This is statement 15.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). If the cycle is
written as `p₁-⋯-pₙ`, then the ends of `F` are `p_h` and `p_j`, and the two edges are `p_i p_{i+1}`
and `pₙp₁`. -/
theorem crossing_path_hits_yComplete [Finite V] (hG : InF6 G)
    (h : CrossedCycle G F Q R f₁ f₂ q₁ q₂ r₁ r₂) (hY : AnticonnectedSet G Y) {c d e g : V}
    (hQ : {w | w ∈ Q ∧ VertexComplete G w Y} = {c, d}) (hcd : G.Adj c d)
    (hR : {w | w ∈ R ∧ VertexComplete G w Y} = {e, g}) (heg : G.Adj e g) :
    ∃ w ∈ F, VertexComplete G w Y := by
  by_contra! hF
  have hf := h.isPathFrom.ends_mem
  -- the two complete edges cut the sides into spokes for `f₁` and `f₂`
  have key : ∀ {Q R q₁ q₂ r₁ r₂ c d}, CrossedCycle G F Q R f₁ f₂ q₁ q₂ r₁ r₂ →
      {w | w ∈ Q ∧ VertexComplete G w Y} = {c, d} → G.Adj c d →
      ∃ A B c d, Q = A ++ B ∧ IsSpoke G Y f₁ A q₁ c ∧ IsSpoke G Y f₂ B.reverse q₂ d := by
    intro Q R q₁ q₂ r₁ r₂ c d h hQ hcd
    have hq := h.isPathFrom_left.ends_mem
    refine h.isPathFrom_left.exists_isSpoke_append
      ((h.adj_left_iff _ hf.1 _ hq.1).mpr (Or.inl ⟨rfl, rfl⟩))
      ((h.adj_left_iff _ hf.2 _ hq.2).mpr (Or.inr ⟨rfl, rfl⟩)) (fun x hx hfx => ?_)
      (fun x hx hfx => ?_) hQ hcd
    exacts [((h.adj_left_iff _ hf.1 _ hx).mp hfx).imp And.right And.right,
      ((h.adj_left_iff _ hf.2 _ hx).mp hfx).imp And.right And.right]
  obtain ⟨A, B, c, d, rfl, hA, hB⟩ := key h hQ hcd
  obtain ⟨C, D, e, g, rfl, hC, hD⟩ := key h.swap hR heg
  obtain ⟨hA1, hF2, hD1⟩ := h.length_eq_one hG hY hF hA hB hC hD
  obtain ⟨hC1, -, hB1⟩ := h.swap.length_eq_one hG hY hF hC hD hA hB
  exact h.false_of_short hG hY hF2 (by rw [List.length_append, hA1, hB1])
    (by rw [List.length_append, hC1, hD1]) (hA.complete_of_length_eq_one hA1)
    (hB.complete_of_length_eq_one (by rwa [List.length_reverse]))
    (hC.complete_of_length_eq_one hC1) (hD.complete_of_length_eq_one (by rwa [List.length_reverse]))
    hF

/-! ### Example -/

/-- The hexagon `0-1-2-3-4-5-0` with the chord `03`. -/
private def crossedCycleWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)]

private instance : DecidableRel crossedCycleWitness.Adj := fun x y => by
  unfold crossedCycleWitness; infer_instance

/-- The chord `03` is a path between the ends of the two sides `1-2` and `5-4` of the hexagon. -/
example : CrossedCycle crossedCycleWitness [0, 3] [1, 2] [5, 4] 0 3 1 2 5 4 where
  isPathFrom := isPathFrom_pair (by decide)
  isPathFrom_left := isPathFrom_pair (by decide)
  isPathFrom_right := isPathFrom_pair (by decide)
  ne := by decide
  two_le_left := by decide
  two_le_right := by decide
  adj_left_iff := by unfold JoinedAtEnds; decide
  adj_right_iff := by unfold JoinedAtEnds; decide
  not_adj := by decide

end PaperLib.PerfectGraph
