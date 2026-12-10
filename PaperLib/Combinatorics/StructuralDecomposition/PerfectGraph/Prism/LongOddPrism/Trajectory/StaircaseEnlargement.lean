/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TrajectoryAntipath
import Mathlib.Tactic.TypeStar

/-!
# Enlarging a staircase

Two cases of the trajectory argument end with a staircase that properly contains the given one. This
file builds these enlargements, in `G` and in the complement, and derives the contradictions with
maximality.

## Main results

* `staircase_adjoin_complete_pair`: adding a pair of complete vertices gives a staircase
* `staircase_compl_adjoin_pair`: a staircase in the complement from the trajectory antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Swapping the two rungs of a step gives a step. -/
private theorem step_symm {G : SimpleGraph V} {A C B : Set V}
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G A C B a₂ R₂ b₂ a₁ R₁ b₁ := by
  classical
  refine ⟨h.rung₂, h.rung₁, ?_, ?_⟩
  · intro z hz₂ hz₁
    exact h.disjoint z hz₁ hz₂
  · intro u hu v hv
    rw [G.adj_comm, h.adj_iff v hv u hu]
    tauto

omit [Fintype V] [DecidableEq V] in
/-- Every vertex of the right class of a step-connected strip has a nonneighbour in the left class.
-/
private theorem exists_left_nonneighbor
    {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {b : V} (hb : b ∈ B) :
    ∃ a ∈ A, ¬ G.Adj a b := by
  obtain ⟨⟨hdAB, -, -⟩, -, -, hinstep, -⟩ := hS
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ := hinstep b (Or.inl (Or.inr hb))
  obtain ⟨hr₁, hr₂, -, hcross⟩ := hstep
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  rcases hmem with hmem | hmem
  · refine ⟨a₂, hr₂.left_mem, fun hadj => ?_⟩
    rcases (hcross b hmem a₂ (isPathFrom_ends_mem hr₂.isPathFrom).1).mp hadj.symm with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hne a₁ hr₁.left_mem b hb h1.symm
    · exact hne a₂ hr₂.left_mem b₂ hr₂.right_mem h2
  · refine ⟨a₁, hr₁.left_mem, fun hadj => ?_⟩
    rcases (hcross a₁ (isPathFrom_ends_mem hr₁.isPathFrom).1 b hmem).mp hadj with
      ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hne a₂ hr₂.left_mem b hb h2.symm
    · exact hne a₁ hr₁.left_mem b₁ hr₁.right_mem h1

/-! ### Enlarging the strip in `G` -/

section Adjoin

variable {G : SimpleGraph V} {A C B : Set V} {u v : V}

omit [Fintype V] [DecidableEq V] in
/-- The two-vertex rung `u`-`b` of the enlarged strip. -/
private theorem rungUB (hS : StepConnected G A C B)
    (hu : u ∉ A ∪ B ∪ C)
    (huAB : VertexComplete G u (A ∪ B)) (huv : u ≠ v)
    {b : V} (hb : b ∈ B) :
    IsRungOfStrip G (A ∪ {u}) C (B ∪ {v}) u [u, b] b := by
  have hub : G.Adj u b := huAB b (Or.inr hb)
  refine ⟨⟨isPathList_pair hub, rfl, rfl⟩,
    Or.inr rfl, Or.inl hb, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
  · intro z hz hzL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rfl
    · exfalso
      rcases hzL with hzA | hzu
      · exact Set.disjoint_left.mp hS.disjoint.1 hzA hb
      · exact hub.ne' (Set.mem_singleton_iff.mp hzu)
  · intro z hz hzR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exfalso
      rcases hzR with hzB | hzv
      · exact hu (Or.inl (Or.inr hzB))
      · exact huv (Set.mem_singleton_iff.mp hzv)
    · rfl

omit [Fintype V] [DecidableEq V] in
/-- The two-vertex rung `a`-`v` of the enlarged strip. -/
private theorem rungAV (hS : StepConnected G A C B)
    (hv : v ∉ A ∪ B ∪ C)
    (hvAB : VertexComplete G v (A ∪ B)) (huv : u ≠ v)
    {a : V} (ha : a ∈ A) :
    IsRungOfStrip G (A ∪ {u}) C (B ∪ {v}) a [a, v] v := by
  have hav : G.Adj a v := (hvAB a (Or.inl ha)).symm
  refine ⟨⟨isPathList_pair hav, rfl, rfl⟩,
    Or.inl ha, Or.inr rfl, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
  · intro z hz hzL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rfl
    · exfalso
      rcases hzL with hzA | hzu
      · exact hv (Or.inl (Or.inl hzA))
      · exact huv (Set.mem_singleton_iff.mp hzu).symm
  · intro z hz hzR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exfalso
      rcases hzR with hzB | hzv
      · exact Set.disjoint_left.mp hS.disjoint.1 ha hzB
      · exact hav.ne (Set.mem_singleton_iff.mp hzv)
    · rfl

omit [DecidableEq V] [Fintype V] in
/-- The steps of the enlarged strip: one new rung on each side, joined across a
nonedge of the old strip. -/
private theorem mkStep (hS : StepConnected G A C B)
    (hu : u ∉ A ∪ B ∪ C) (hv : v ∉ A ∪ B ∪ C)
    (huAB : VertexComplete G u (A ∪ B)) (hvAB : VertexComplete G v (A ∪ B))
    (huvne : u ≠ v) (huvadj : ¬ G.Adj u v)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : ¬ G.Adj a b) :
    IsStep G (A ∪ {u}) C (B ∪ {v}) u [u, b] b a [a, v] v := by
  have hub : G.Adj u b := huAB b (Or.inr hb)
  have hav : G.Adj a v := (hvAB a (Or.inl ha)).symm
  have hua : G.Adj u a := huAB a (Or.inl ha)
  have hbv : G.Adj b v := (hvAB b (Or.inr hb)).symm
  have hune : u ≠ a := fun he => hu (Or.inl (Or.inl (he ▸ ha)))
  have hbne : b ≠ v := hbv.ne
  have hba : ¬ G.Adj b a := fun h => hab h.symm
  refine ⟨rungUB hS hu huAB huvne hb, rungAV hS hv hvAB huvne ha, ?_, ?_⟩
  · intro z hz₁ hz₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with h1 | h1 <;> subst h1 <;> rcases hz₂ with h | h
    · exact hune h
    · exact huvne h
    · exact Set.disjoint_left.mp hS.disjoint.1 ha (h ▸ hb)
    · exact hbne h
  · intro z hz₁ y hz₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2 <;> rw [h1, h2]
    · exact iff_of_true hua (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false huvadj ?_
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hv (Or.inl (Or.inl (h ▸ ha)))
      · exact hub.ne h
    · refine iff_of_false hba ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hub.ne' h
      · exact hav.ne h
    · exact iff_of_true hbv (Or.inr ⟨rfl, rfl⟩)

omit [DecidableEq V] [Fintype V] in
/-- A rung of the old strip is a rung of the enlarged one. -/
private theorem rungOld (hu : u ∉ A ∪ B ∪ C) (hv : v ∉ A ∪ B ∪ C)
    {a b : V} {P : List V} (hP : IsRungOfStrip G A C B a P b) :
    IsRungOfStrip G (A ∪ {u}) C (B ∪ {v}) a P b := by
  refine ⟨hP.isPathFrom, Or.inl hP.left_mem, Or.inl hP.right_mem, ?_, ?_, hP.interior_mem⟩
  · intro z hz hzL
    rcases hzL with hzA | hzu
    · exact hP.eq_left z hz hzA
    · exact absurd (IsRungOfStrip.mem_strip hP z hz) ((Set.mem_singleton_iff.mp hzu) ▸ hu)
  · intro z hz hzR
    rcases hzR with hzB | hzv
    · exact hP.eq_right z hz hzB
    · exact absurd (IsRungOfStrip.mem_strip hP z hz) ((Set.mem_singleton_iff.mp hzv) ▸ hv)

omit [DecidableEq V] [Fintype V] in
/-- A step of the old strip is a step of the enlarged one. -/
private theorem stepOld (hu : u ∉ A ∪ B ∪ C) (hv : v ∉ A ∪ B ∪ C)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hs : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G (A ∪ {u}) C (B ∪ {v}) a₁ R₁ b₁ a₂ R₂ b₂ :=
  ⟨rungOld hu hv hs.rung₁, rungOld hu hv hs.rung₂, hs.disjoint, hs.adj_iff⟩

omit [DecidableEq V] [Fintype V] in
/-- Adjoining a nonadjacent pair of `A ∪ B`-complete vertices outside a step-connected strip
produces a step-connected strip. -/
private theorem stepConnected_adjoin_complete_pair (hS : StepConnected G A C B)
    (hu : u ∉ A ∪ B ∪ C) (hv : v ∉ A ∪ B ∪ C)
    (huAB : VertexComplete G u (A ∪ B)) (hvAB : VertexComplete G v (A ∪ B))
    (huvne : u ≠ v) (huvadj : ¬ G.Adj u v) :
    StepConnected G (A ∪ {u}) C (B ∪ {v}) := by
  obtain ⟨hdAB, hdAC, hdBC⟩ := hS.disjoint
  obtain ⟨a₀, ha₀A⟩ := hS.nonempty.1
  obtain ⟨b₀, hb₀B, ha₀b₀⟩ := exists_right_nonneighbor hS ha₀A
  have hdefStep := mkStep hS hu hv huAB hvAB huvne huvadj ha₀A hb₀B ha₀b₀
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨u, Or.inr rfl⟩, ⟨v, Or.inr rfl⟩⟩, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro z (hzA | hzu) (hzB | hzv)
    · exact Set.disjoint_left.mp hdAB hzA hzB
    · exact hv (Or.inl (Or.inl ((Set.mem_singleton_iff.mp hzv) ▸ hzA)))
    · exact hu (Or.inl (Or.inr ((Set.mem_singleton_iff.mp hzu) ▸ hzB)))
    · exact huvne ((Set.mem_singleton_iff.mp hzu).symm.trans (Set.mem_singleton_iff.mp hzv))
  · refine Set.disjoint_left.mpr ?_
    rintro z (hzA | hzu) hzC
    · exact Set.disjoint_left.mp hdAC hzA hzC
    · exact hu (Or.inr ((Set.mem_singleton_iff.mp hzu) ▸ hzC))
  · refine Set.disjoint_left.mpr ?_
    rintro z (hzB | hzv) hzC
    · exact Set.disjoint_left.mp hdBC hzB hzC
    · exact hv (Or.inr ((Set.mem_singleton_iff.mp hzv) ▸ hzC))
  · rintro z (((hzA | hzu) | (hzB | hzv)) | hzC)
    · obtain ⟨a, P, b, hP, hzP⟩ := hS.exists_rung z (Or.inl (Or.inl hzA))
      exact ⟨a, P, b, rungOld hu hv hP, hzP⟩
    · exact ⟨u, [u, b₀], b₀, rungUB hS hu huAB huvne hb₀B,
        (Set.mem_singleton_iff.mp hzu) ▸ List.mem_cons_self⟩
    · obtain ⟨a, P, b, hP, hzP⟩ := hS.exists_rung z (Or.inl (Or.inr hzB))
      exact ⟨a, P, b, rungOld hu hv hP, hzP⟩
    · exact ⟨a₀, [a₀, v], v, rungAV hS hv hvAB huvne ha₀A,
        (Set.mem_singleton_iff.mp hzv) ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    · obtain ⟨a, P, b, hP, hzP⟩ := hS.exists_rung z (Or.inr hzC)
      exact ⟨a, P, b, rungOld hu hv hP, hzP⟩
  · rintro z (((hzA | hzu) | (hzB | hzv)) | hzC)
    · obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hzm⟩ := hS.exists_step z (Or.inl (Or.inl hzA))
      exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, stepOld hu hv hs, hzm⟩
    · exact ⟨u, [u, b₀], b₀, a₀, [a₀, v], v, hdefStep,
        Or.inl ((Set.mem_singleton_iff.mp hzu) ▸ List.mem_cons_self)⟩
    · obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hzm⟩ := hS.exists_step z (Or.inl (Or.inr hzB))
      exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, stepOld hu hv hs, hzm⟩
    · exact ⟨u, [u, b₀], b₀, a₀, [a₀, v], v, hdefStep,
        Or.inr ((Set.mem_singleton_iff.mp hzv) ▸
          List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
    · obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hzm⟩ := hS.exists_step z (Or.inr hzC)
      exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, stepOld hu hv hs, hzm⟩
  · intro X Y hXY hXYdis hX hY
    rcases hXY with hXY | hXY
    · have huXY : u ∈ X ∪ Y := by rw [hXY]; exact Or.inr rfl
      rcases huXY with huX | huY
      · obtain ⟨z, hzY⟩ := hY
        have hzAu : z ∈ A ∪ {u} := hXY ▸ Or.inr hzY
        have hzA : z ∈ A := hzAu.resolve_right fun h =>
          Set.disjoint_left.mp hXYdis huX ((Set.mem_singleton_iff.mp h) ▸ hzY)
        obtain ⟨c, hcB, hzc⟩ := exists_right_nonneighbor hS hzA
        exact ⟨u, [u, c], c, z, [z, v], v,
          mkStep hS hu hv huAB hvAB huvne huvadj hzA hcB hzc, Or.inl huX, Or.inl hzY⟩
      · obtain ⟨z, hzX⟩ := hX
        have hzAu : z ∈ A ∪ {u} := hXY ▸ Or.inl hzX
        have hzA : z ∈ A := hzAu.resolve_right fun h =>
          Set.disjoint_right.mp hXYdis huY ((Set.mem_singleton_iff.mp h) ▸ hzX)
        obtain ⟨c, hcB, hzc⟩ := exists_right_nonneighbor hS hzA
        exact ⟨z, [z, v], v, u, [u, c], c,
          step_symm (mkStep hS hu hv huAB hvAB huvne huvadj hzA hcB hzc),
          Or.inl hzX, Or.inl huY⟩
    · have hvXY : v ∈ X ∪ Y := by rw [hXY]; exact Or.inr rfl
      rcases hvXY with hvX | hvY
      · obtain ⟨z, hzY⟩ := hY
        have hzBv : z ∈ B ∪ {v} := hXY ▸ Or.inr hzY
        have hzB : z ∈ B := hzBv.resolve_right fun h =>
          Set.disjoint_left.mp hXYdis hvX ((Set.mem_singleton_iff.mp h) ▸ hzY)
        obtain ⟨c, hcA, hzc⟩ := exists_left_nonneighbor hS hzB
        exact ⟨c, [c, v], v, u, [u, z], z,
          step_symm (mkStep hS hu hv huAB hvAB huvne huvadj hcA hzB hzc),
          Or.inr hvX, Or.inr hzY⟩
      · obtain ⟨z, hzX⟩ := hX
        have hzBv : z ∈ B ∪ {v} := hXY ▸ Or.inl hzX
        have hzB : z ∈ B := hzBv.resolve_right fun h =>
          Set.disjoint_right.mp hXYdis hvY ((Set.mem_singleton_iff.mp h) ▸ hzX)
        obtain ⟨c, hcA, hzc⟩ := exists_left_nonneighbor hS hzB
        exact ⟨u, [u, z], z, c, [c, v], v,
          mkStep hS hu hv huAB hvAB huvne huvadj hcA hzB hzc,
          Or.inr hzX, Or.inr hvY⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `u, v` be nonadjacent vertices off the strip, both complete to `A ∪ B`. If `u` sees only `a`
and `v` sees only `b` on the banister `a-R-b`, then adding `u` to `A` and `v` to `B` gives a
staircase with banister `a-R-b`. -/
theorem staircase_adjoin_complete_pair [Finite V] (hS : StepConnected G A C B)
    (hu : u ∉ A ∪ B ∪ C) (hv : v ∉ A ∪ B ∪ C)
    (huAB : VertexComplete G u (A ∪ B)) (hvAB : VertexComplete G v (A ∪ B))
    (huvne : u ≠ v) (huvadj : ¬ G.Adj u v)
    {a b : V} {R : List V} (hR : IsBanister G A C B a R b)
    (hua : G.Adj u a) (hvb : G.Adj v b)
    (huother : ∀ z ∈ R, z ≠ a → ¬ G.Adj u z)
    (hvother : ∀ z ∈ R, z ≠ b → ¬ G.Adj v z)
    (h3 : 3 ≤ pathLength R) :
    IsStaircase G (A ∪ {u}) C (B ∪ {v}) a R b := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨a₀, ha₀A⟩ := hS.nonempty.1
  obtain ⟨b₀, hb₀B⟩ := hS.nonempty.2
  have haR : a ∈ R := (isPathFrom_ends_mem hR.isPathFrom).1
  have hbR : b ∈ R := (isPathFrom_ends_mem hR.isPathFrom).2
  have hab : a ≠ b := isPathFrom_ends_ne hR.isPathFrom (by omega)
  have hnotR : ∀ z : V, VertexComplete G z (A ∪ B) → z ∉ R := by
    intro z hz hzR
    by_cases hza : z = a
    · exact hR.isLeftStar.anticomplete b₀ (Or.inl hb₀B) (hza ▸ hz b₀ (Or.inr hb₀B))
    by_cases hzb : z = b
    · exact hR.isRightStar.anticomplete a₀ (Or.inl ha₀A) (hzb ▸ hz a₀ (Or.inl ha₀A))
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hzR, hza, hzb⟩)
        (Or.inl (Or.inl ha₀A)) (hz a₀ (Or.inl ha₀A))
  have huR : u ∉ R := hnotR u huAB
  have hvR : v ∉ R := hnotR v hvAB
  have hout : ∀ z ∈ R, z ∉ (A ∪ {u}) ∪ (B ∪ {v}) ∪ C := by
    intro z hz hzn
    rcases hzn with ((hzA | hzu) | (hzB | hzv)) | hzC
    · exact hR.notMem z hz (Or.inl (Or.inl hzA))
    · exact huR ((Set.mem_singleton_iff.mp hzu) ▸ hz)
    · exact hR.notMem z hz (Or.inl (Or.inr hzB))
    · exact hvR ((Set.mem_singleton_iff.mp hzv) ▸ hz)
    · exact hR.notMem z hz (Or.inr hzC)
  refine ⟨stepConnected_adjoin_complete_pair hS hu hv huAB hvAB huvne huvadj,
    ⟨hR.isPathFrom, hout, ?_, ?_, ?_⟩, h3⟩
  · refine ⟨hout a haR, ?_, ?_⟩
    · rintro z (hzA | hzu)
      · exact hR.isLeftStar.complete z hzA
      · exact (Set.mem_singleton_iff.mp hzu) ▸ hua.symm
    · rintro z ((hzB | hzv) | hzC) hadj
      · exact hR.isLeftStar.anticomplete z (Or.inl hzB) hadj
      · exact hvother a haR hab ((Set.mem_singleton_iff.mp hzv) ▸ hadj).symm
      · exact hR.isLeftStar.anticomplete z (Or.inr hzC) hadj
  · refine ⟨hout b hbR, ?_, ?_⟩
    · rintro z (hzB | hzv)
      · exact hR.isRightStar.complete z hzB
      · exact (Set.mem_singleton_iff.mp hzv) ▸ hvb.symm
    · rintro z ((hzA | hzu) | hzC) hadj
      · exact hR.isRightStar.anticomplete z (Or.inl hzA) hadj
      · exact huother b hbR hab.symm ((Set.mem_singleton_iff.mp hzu) ▸ hadj).symm
      · exact hR.isRightStar.anticomplete z (Or.inr hzC) hadj
  · intro z hz y hy hadj
    obtain ⟨hzR, hza, hzb⟩ := (mem_interior_iff_of_pathFrom hR.isPathFrom).1 hz
    rcases hy with ((hyA | hyu) | (hyB | hyv)) | hyC
    · exact hR.interior_anticomplete hz (Or.inl (Or.inl hyA)) hadj
    · exact huother z hzR hza ((Set.mem_singleton_iff.mp hyu) ▸ hadj).symm
    · exact hR.interior_anticomplete hz (Or.inl (Or.inr hyB)) hadj
    · exact hvother z hzR hzb ((Set.mem_singleton_iff.mp hyv) ▸ hadj).symm
    · exact hR.interior_anticomplete hz (Or.inr hyC) hadj

omit [Fintype V] [DecidableEq V] in
/-- A staircase obtained by adding one vertex to each end class of a maximal staircase contradicts
maximality. -/
theorem adjoin_complete_pair_absurd {a₀ b₀ : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (hu : u ∉ A ∪ B ∪ C) {a b : V} {R : List V}
    (hstair : IsStaircase G (A ∪ {u}) C (B ∪ {v}) a R b) : False := by
  refine hK.2 ⟨A ∪ {u}, C, B ∪ {v}, a, R, b, hstair, fun _ hz => Or.inl hz,
    fun _ hz => Or.inl hz, fun _ hz => hz, ?_, ?_⟩
  · rintro z ((hzA | hzB) | hzC)
    · exact Or.inl (Or.inl (Or.inl hzA))
    · exact Or.inl (Or.inr (Or.inl hzB))
    · exact Or.inr hzC
  · intro hback
    exact hu (hback (Or.inl (Or.inl (Or.inr rfl))))

end Adjoin

/-! ### Enlarging the strip in the complement -/

section ComplAdjoin

variable {G : SimpleGraph V} {A B : Set V} {p q : V}

omit [Fintype V] [DecidableEq V] in
/-- When the middle class is empty, the ends of any rung are adjacent. -/
private theorem rung_ends_adj_of_empty_middle (hS : StepConnected G A (∅ : Set V) B)
    {a b : V} {P : List V} (hP : IsRungOfStrip G A (∅ : Set V) B a P b) : G.Adj a b := by
  have hint : interior P = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz =>
    Set.notMem_empty z (hP.interior_mem z hz)
  have hlen : P.length - 2 = 0 := by
    have h := length_interior P
    rw [hint, List.length_nil] at h
    exact h.symm
  have hne : a ≠ b := fun he => Set.disjoint_left.mp hS.disjoint.1 hP.left_mem (he ▸ hP.right_mem)
  have h2 : pathLength P = 1 := by
    have hpos := path_length_pos hP.isPathFrom.1
    have h1 : pathLength P ≠ 0 := fun h0 => hne (by
      have hhd := getElem_zero_of_head? hP.isPathFrom.2.1 hpos
      have htl := getElem_last_of_getLast? hP.isPathFrom.2.2 hpos
      rw [pathLength.eq_1] at h0
      rw [← hhd, ← htl]
      exact getElem_congr rfl (by omega) _)
    rw [pathLength.eq_1] at h1 ⊢
    omega
  exact isPathFrom_ends_adj_of_length_one hP.isPathFrom h2

omit [Fintype V] [DecidableEq V] in
/-- With an empty middle class, every vertex of the left class has a neighbour in the right class.
-/
private theorem exists_edge_right (hS : StepConnected G A (∅ : Set V) B)
    {a : V} (ha : a ∈ A) : ∃ b ∈ B, G.Adj a b := by
  obtain ⟨a', P, b', hP, haP⟩ := hS.exists_rung a (Or.inl (Or.inl ha))
  have haa' : a = a' := hP.eq_left a haP ha
  subst a
  exact ⟨b', hP.right_mem, rung_ends_adj_of_empty_middle hS hP⟩

omit [Fintype V] [DecidableEq V] in
/-- With an empty middle class, every vertex of the right class has a neighbour in the left class.
-/
private theorem exists_edge_left (hS : StepConnected G A (∅ : Set V) B)
    {b : V} (hb : b ∈ B) : ∃ a ∈ A, G.Adj a b := by
  obtain ⟨a', P, b', hP, hbP⟩ := hS.exists_rung b (Or.inl (Or.inr hb))
  have hbb' : b = b' := hP.eq_right b hbP hb
  subst b
  exact ⟨a', hP.left_mem, rung_ends_adj_of_empty_middle hS hP⟩

omit [Fintype V] [DecidableEq V] in
/-- The two new rungs and the step joining them, in the complement. -/
private theorem mkStepC (hS : StepConnected G A (∅ : Set V) B)
    (hp : p ∉ A ∪ B ∪ (∅ : Set V)) (hq : q ∉ A ∪ B ∪ (∅ : Set V))
    (hpAB : VertexAnticomplete G p (A ∪ B))
    (hqAB : VertexAnticomplete G q (A ∪ B)) (hpq : G.Adj p q)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    IsStep Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) p [p, a] a b [b, q] q := by
  have hpA : p ∉ A := fun h => hp (Or.inl (Or.inl h))
  have hpB : p ∉ B := fun h => hp (Or.inl (Or.inr h))
  have hqA : q ∉ A := fun h => hq (Or.inl (Or.inl h))
  have hqB : q ∉ B := fun h => hq (Or.inl (Or.inr h))
  have hpqne : p ≠ q := hpq.ne
  have hpa : Gᶜ.Adj p a := (G.compl_adj p a).2 ⟨fun he => hpA (he ▸ ha), hpAB a (Or.inl ha)⟩
  have hpb : Gᶜ.Adj p b := (G.compl_adj p b).2 ⟨fun he => hpB (he ▸ hb), hpAB b (Or.inr hb)⟩
  have haq : Gᶜ.Adj a q :=
    (G.compl_adj a q).2 ⟨fun he => hqA (he ▸ ha), fun h => hqAB a (Or.inl ha) h.symm⟩
  have hbq : Gᶜ.Adj b q :=
    (G.compl_adj b q).2 ⟨fun he => hqB (he ▸ hb), fun h => hqAB b (Or.inr hb) h.symm⟩
  have hane : a ≠ b := hab.ne
  have hrung₁ : IsRungOfStrip Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) p [p, a] a := by
    refine ⟨⟨isPathList_pair hpa, rfl, rfl⟩,
      Or.inr rfl, Or.inl ha, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
    · intro z hz hzL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h
      · exact h
      · exfalso
        rw [h] at hzL
        rcases hzL with hzB | hzp
        · exact Set.disjoint_left.mp hS.disjoint.1 ha hzB
        · exact hpA ((Set.mem_singleton_iff.mp hzp) ▸ ha)
    · intro z hz hzR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h
      · exfalso
        rw [h] at hzR
        rcases hzR with hzA | hzq
        · exact hpA hzA
        · exact hpqne (Set.mem_singleton_iff.mp hzq)
      · exact h
  have hrung₂ : IsRungOfStrip Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) b [b, q] q := by
    refine ⟨⟨isPathList_pair hbq, rfl, rfl⟩,
      Or.inl hb, Or.inr rfl, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
    · intro z hz hzL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h
      · exact h
      · exfalso
        rw [h] at hzL
        rcases hzL with hzB | hzp
        · exact hqB hzB
        · exact hpqne (Set.mem_singleton_iff.mp hzp).symm
    · intro z hz hzR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h
      · exfalso
        rw [h] at hzR
        rcases hzR with hzA | hzq
        · exact Set.disjoint_left.mp hS.disjoint.1 hzA hb
        · exact hqB ((Set.mem_singleton_iff.mp hzq) ▸ hb)
      · exact h
  refine ⟨hrung₁, hrung₂, ?_, ?_⟩
  · intro z hz₁ hz₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2 <;> rw [h1] at h2
    · exact hpB (h2 ▸ hb)
    · exact hpqne h2
    · exact hane h2
    · exact hqA (h2 ▸ ha)
  · intro z hz₁ y hz₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2 <;> rw [h1, h2]
    · exact iff_of_true hpb (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false (fun h => h.2 hpq) ?_
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hqB (h ▸ hb)
      · exact hpA (h ▸ ha)
    · refine iff_of_false (fun h => h.2 hab) ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hpA (h ▸ ha)
      · exact hqB (h ▸ hb)
    · exact iff_of_true haq (Or.inr ⟨rfl, rfl⟩)

omit [DecidableEq V] [Fintype V] in
/-- If the middle class is empty and `p, q` are adjacent vertices off the strip, both anticomplete
to `A ∪ B`, then adding `p` to `B` and `q` to `A` gives a step-connected strip of the complement. -/
theorem stepConnected_compl_adjoin_interior_pair [Finite V] (hS : StepConnected G A (∅ : Set V) B)
    (hp : p ∉ A ∪ B ∪ (∅ : Set V)) (hq : q ∉ A ∪ B ∪ (∅ : Set V))
    (hpAB : VertexAnticomplete G p (A ∪ B))
    (hqAB : VertexAnticomplete G q (A ∪ B)) (hpq : G.Adj p q) :
    StepConnected Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) := by
  have := Fintype.ofFinite V
  classical
  have hpA : p ∉ A := fun h => hp (Or.inl (Or.inl h))
  have hqB : q ∉ B := fun h => hq (Or.inl (Or.inr h))
  have hpqne : p ≠ q := hpq.ne
  obtain ⟨a₀, ha₀A⟩ := hS.nonempty.1
  obtain ⟨b₀, hb₀B, ha₀b₀⟩ := exists_edge_right hS ha₀A
  have hdef := mkStepC hS hp hq hpAB hqAB hpq ha₀A hb₀B ha₀b₀
  refine ⟨⟨?_, Set.disjoint_empty _, Set.disjoint_empty _⟩,
    ⟨⟨p, Or.inr rfl⟩, ⟨q, Or.inr rfl⟩⟩, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro z (hzB | hzp) (hzA | hzq)
    · exact Set.disjoint_left.mp hS.disjoint.1 hzA hzB
    · exact hqB ((Set.mem_singleton_iff.mp hzq) ▸ hzB)
    · exact hpA ((Set.mem_singleton_iff.mp hzp) ▸ hzA)
    · exact hpqne ((Set.mem_singleton_iff.mp hzp).symm.trans (Set.mem_singleton_iff.mp hzq))
  · rintro z (((hzB | hzp) | (hzA | hzq)) | hz0)
    · obtain ⟨c, hcA, hc⟩ := exists_edge_left hS hzB
      exact ⟨z, [z, q], q, (mkStepC hS hp hq hpAB hqAB hpq hcA hzB hc).rung₂, List.mem_cons_self⟩
    · exact ⟨p, [p, a₀], a₀, hdef.rung₁, (Set.mem_singleton_iff.mp hzp) ▸ List.mem_cons_self⟩
    · obtain ⟨c, hcB, hc⟩ := exists_edge_right hS hzA
      exact ⟨p, [p, z], z, (mkStepC hS hp hq hpAB hqAB hpq hzA hcB hc).rung₁,
        List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    · exact ⟨b₀, [b₀, q], q, hdef.rung₂,
        (Set.mem_singleton_iff.mp hzq) ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    · exact absurd hz0 (Set.notMem_empty z)
  · rintro z (((hzB | hzp) | (hzA | hzq)) | hz0)
    · obtain ⟨c, hcA, hc⟩ := exists_edge_left hS hzB
      exact ⟨p, [p, c], c, z, [z, q], q, mkStepC hS hp hq hpAB hqAB hpq hcA hzB hc,
        Or.inr List.mem_cons_self⟩
    · exact ⟨p, [p, a₀], a₀, b₀, [b₀, q], q, hdef,
        Or.inl ((Set.mem_singleton_iff.mp hzp) ▸ List.mem_cons_self)⟩
    · obtain ⟨c, hcB, hc⟩ := exists_edge_right hS hzA
      exact ⟨p, [p, z], z, c, [c, q], q, mkStepC hS hp hq hpAB hqAB hpq hzA hcB hc,
        Or.inl (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
    · exact ⟨p, [p, a₀], a₀, b₀, [b₀, q], q, hdef,
        Or.inr ((Set.mem_singleton_iff.mp hzq) ▸
          List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
    · exact absurd hz0 (Set.notMem_empty z)
  · intro X Y hXY hXYdis hX hY
    rcases hXY with hXY | hXY
    · have hpXY : p ∈ X ∪ Y := by rw [hXY]; exact Or.inr rfl
      rcases hpXY with hpX | hpY
      · obtain ⟨z, hzY⟩ := hY
        have hzBp : z ∈ B ∪ {p} := hXY ▸ Or.inr hzY
        have hzB : z ∈ B := hzBp.resolve_right fun h =>
          Set.disjoint_left.mp hXYdis hpX ((Set.mem_singleton_iff.mp h) ▸ hzY)
        obtain ⟨c, hcA, hc⟩ := exists_edge_left hS hzB
        exact ⟨p, [p, c], c, z, [z, q], q, mkStepC hS hp hq hpAB hqAB hpq hcA hzB hc,
          Or.inl hpX, Or.inl hzY⟩
      · obtain ⟨z, hzX⟩ := hX
        have hzBp : z ∈ B ∪ {p} := hXY ▸ Or.inl hzX
        have hzB : z ∈ B := hzBp.resolve_right fun h =>
          Set.disjoint_right.mp hXYdis hpY ((Set.mem_singleton_iff.mp h) ▸ hzX)
        obtain ⟨c, hcA, hc⟩ := exists_edge_left hS hzB
        exact ⟨z, [z, q], q, p, [p, c], c,
          step_symm (mkStepC hS hp hq hpAB hqAB hpq hcA hzB hc), Or.inl hzX, Or.inl hpY⟩
    · have hqXY : q ∈ X ∪ Y := by rw [hXY]; exact Or.inr rfl
      rcases hqXY with hqX | hqY
      · obtain ⟨z, hzY⟩ := hY
        have hzAq : z ∈ A ∪ {q} := hXY ▸ Or.inr hzY
        have hzA : z ∈ A := hzAq.resolve_right fun h =>
          Set.disjoint_left.mp hXYdis hqX ((Set.mem_singleton_iff.mp h) ▸ hzY)
        obtain ⟨c, hcB, hc⟩ := exists_edge_right hS hzA
        exact ⟨c, [c, q], q, p, [p, z], z,
          step_symm (mkStepC hS hp hq hpAB hqAB hpq hzA hcB hc), Or.inr hqX, Or.inr hzY⟩
      · obtain ⟨z, hzX⟩ := hX
        have hzAq : z ∈ A ∪ {q} := hXY ▸ Or.inl hzX
        have hzA : z ∈ A := hzAq.resolve_right fun h =>
          Set.disjoint_right.mp hXYdis hqY ((Set.mem_singleton_iff.mp h) ▸ hzX)
        obtain ⟨c, hcB, hc⟩ := exists_edge_right hS hzA
        exact ⟨p, [p, z], z, c, [c, q], q, mkStepC hS hp hq hpAB hqAB hpq hzA hcB hc,
          Or.inr hzX, Or.inr hqY⟩

omit [DecidableEq V] [Fintype V] in
/-- With an empty middle class, the strip of the complement from
`stepConnected_compl_adjoin_interior_pair` and the trajectory antipath from `a` to `last` form a
staircase of the complement, when `p` sees only `a` and `q` sees only `last` along the antipath. -/
theorem staircase_compl_adjoin_pair [Finite V] {a last : V} {w : List V}
    (hS : StepConnected G A (∅ : Set V) B)
    (hSnew : StepConnected Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}))
    (ha : IsLeftStar G A (∅ : Set V) B a)
    (hlast : IsRightStar G A (∅ : Set V) B last)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hT3 : 3 ≤ pathLength (a :: w))
    (hpT : ∀ z ∈ a :: w, (Gᶜ.Adj p z ↔ z = a))
    (hqT : ∀ z ∈ a :: w, (Gᶜ.Adj q z ↔ z = last))
    (hpnotT : p ∉ a :: w) (hqnotT : q ∉ a :: w) :
    IsStaircase Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) a (a :: w) last := by
  have := Fintype.ofFinite V
  classical
  set T : List V := a :: w
  have hT : IsPathFrom Gᶜ T a last := hanti
  have haT : a ∈ T := List.mem_cons_self ..
  have hlastT : last ∈ T := mem_of_getLast?_eq_some hT.2.2
  have halast : a ≠ last := isPathFrom_ends_ne hT (by omega)
  have hToutOld : ∀ z ∈ T, z ∉ A ∪ B := by
    intro z hz hzAB
    rcases List.mem_cons.mp hz with hza | hzw
    · exact ha.notMem (hza ▸ Or.inl hzAB)
    · exact bComplete_not_mem_strip hS (hwB z hzw) (Or.inl hzAB)
  have hToutNew : ∀ z ∈ T, z ∉ (B ∪ {p}) ∪ (A ∪ {q}) ∪ (∅ : Set V) := by
    intro z hz hzn
    rcases hzn with ((hzB | hzp) | (hzA | hzq)) | hz0
    · exact hToutOld z hz (Or.inr hzB)
    · exact hpnotT ((Set.mem_singleton_iff.mp hzp) ▸ hz)
    · exact hToutOld z hz (Or.inl hzA)
    · exact hqnotT ((Set.mem_singleton_iff.mp hzq) ▸ hz)
    · exact Set.notMem_empty z hz0
  refine ⟨hSnew, ⟨hT, hToutNew, ?_, ?_, ?_⟩, hT3⟩
  · refine ⟨hToutNew a haT, ?_, ?_⟩
    · rintro z (hzB | hzp)
      · exact (G.compl_adj a z).2
          ⟨fun he => ha.notMem (he ▸ Or.inl (Or.inr hzB)), ha.anticomplete z (Or.inl hzB)⟩
      · exact (Set.mem_singleton_iff.mp hzp) ▸ ((hpT a haT).2 rfl).symm
    · rintro z ((hzA | hzq) | hz0) hadj
      · exact ((G.compl_adj a z).1 hadj).2 (ha.complete z hzA)
      · exact halast ((hqT a haT).1 ((Set.mem_singleton_iff.mp hzq) ▸ hadj).symm)
      · exact Set.notMem_empty z hz0
  · refine ⟨hToutNew last hlastT, ?_, ?_⟩
    · rintro z (hzA | hzq)
      · exact (G.compl_adj last z).2
          ⟨fun he => hlast.notMem (he ▸ Or.inl (Or.inl hzA)), hlast.anticomplete z (Or.inl hzA)⟩
      · exact (Set.mem_singleton_iff.mp hzq) ▸ ((hqT last hlastT).2 rfl).symm
    · rintro z ((hzB | hzp) | hz0) hadj
      · exact ((G.compl_adj last z).1 hadj).2 (hlast.complete z hzB)
      · exact halast ((hpT last hlastT).1 ((Set.mem_singleton_iff.mp hzp) ▸ hadj).symm).symm
      · exact Set.notMem_empty z hz0
  · intro z hz y hy hadj
    obtain ⟨hzT, hza, hzl⟩ := (mem_interior_iff_of_pathFrom hT).1 hz
    have hzw : z ∈ w := (List.mem_cons.mp hzT).resolve_left hza
    rcases hy with ((hyB | hyp) | (hyA | hyq)) | hy0
    · exact ((G.compl_adj z y).1 hadj).2 (hwB z hzw y hyB)
    · exact hza ((hpT z hzT).1 ((Set.mem_singleton_iff.mp hyp) ▸ hadj).symm)
    · exact ((G.compl_adj z y).1 hadj).2 (hbeforeA z hzw hzl y hyA)
    · exact hzl ((hqT z hzT).1 ((Set.mem_singleton_iff.mp hyq) ▸ hadj).symm)
    · exact Set.notMem_empty y hy0

omit [Fintype V] [DecidableEq V] in
/-- A staircase of the complement of this form contradicts strong maximality. -/
theorem compl_adjoin_pair_absurd {C : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hC : C = ∅)
    (hpOut : p ∉ A ∪ B ∪ C) {a last : V} {T : List V}
    (hstair : IsStaircase Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) a T last) : False := by
  have hno : ¬ ∃ (A' C' B' : Set V) (a' : V) (P : List V) (b' : V),
      IsStaircase Gᶜ A' C' B' a' P b' ∧ (A ∪ B ∪ C) ⊂ (A' ∪ B' ∪ C') :=
    hK.2.resolve_left (by rw [hC]; exact Set.not_nonempty_empty)
  refine hno ⟨B ∪ {p}, ∅, A ∪ {q}, a, T, last, hstair, ?_, ?_⟩
  · rintro z ((hzA | hzB) | hzC)
    · exact Or.inl (Or.inr (Or.inl hzA))
    · exact Or.inl (Or.inl (Or.inl hzB))
    · exact absurd (hC ▸ hzC) (Set.notMem_empty z)
  · intro hback
    exact hpOut (hback (Or.inl (Or.inl (Or.inr rfl))))

end ComplAdjoin

end PaperLib.PerfectGraph
