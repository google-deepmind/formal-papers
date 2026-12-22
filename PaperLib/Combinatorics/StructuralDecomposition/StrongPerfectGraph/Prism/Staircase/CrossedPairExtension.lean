/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar

/-!
# Adding a crossed pair to a staircase

Let `x` and `y` be nonadjacent vertices outside a staircase, both complete to `A ∪ B`, with `x`
adjacent to `a₀` but not `b₀`, `y` adjacent to `b₀` but not `a₀`, and neither with a neighbour in
the interior of the banister. This file shows that adding `x` to `A` and `y` to `B` gives a
staircase with the same banister. An old step gives the new two-edge step, and the old rungs and
steps remain valid.

## Main results

* `staircase_adjoin_cross_pair`: the larger staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The crossed paths `[x, b₁]` and `[a₂, y]` form a step of `(A ∪ {x}, C, B ∪ {y})`. -/
private theorem isStep_cross_pair {V : Type*}
    {G : SimpleGraph V} {A C B : Set V} {x y a₂ b₁ : V}
    (hAB : Disjoint A B) (hxVS : x ∉ A ∪ B ∪ C) (hyVS : y ∉ A ∪ B ∪ C)
    (hxyne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hxcomp : VertexComplete G x (A ∪ B)) (hycomp : VertexComplete G y (A ∪ B))
    (ha₂A : a₂ ∈ A) (hb₁B : b₁ ∈ B) (ha₂b₁ : ¬ G.Adj a₂ b₁) :
    IsStep G (A ∪ {x}) C (B ∪ {y}) x [x, b₁] b₁ a₂ [a₂, y] y := by
  have hxA : x ∉ A := fun h => hxVS (Or.inl (Or.inl h))
  have hxB : x ∉ B := fun h => hxVS (Or.inl (Or.inr h))
  have hyA : y ∉ A := fun h => hyVS (Or.inl (Or.inl h))
  have hyB : y ∉ B := fun h => hyVS (Or.inl (Or.inr h))
  have hx_b₁ : x ≠ b₁ := fun h => hxB (h ▸ hb₁B)
  have ha₂_y : a₂ ≠ y := fun h => hyA (h ▸ ha₂A)
  have hb₁_a₂ : b₁ ≠ a₂ := fun h => Set.disjoint_left.mp hAB (h ▸ ha₂A) hb₁B
  have hrx : IsRungOfStrip G (A ∪ {x}) C (B ∪ {y}) x [x, b₁] b₁ := by
    refine ⟨⟨isPathList_pair (hxcomp b₁ (Or.inr hb₁B)), rfl, by simp⟩,
      Or.inr rfl, Or.inl hb₁B, ?_, ?_, by simp [interior]⟩
    · intro w hw hwA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact hwA.elim (fun h => absurd h (Set.disjoint_right.mp hAB hb₁B)) id
    · intro w hw hwB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hwB.elim (fun h => absurd h hxB) (fun h => absurd h hxyne)
      · rfl
  have hry : IsRungOfStrip G (A ∪ {x}) C (B ∪ {y}) a₂ [a₂, y] y := by
    refine ⟨⟨isPathList_pair (hycomp a₂ (Or.inl ha₂A)).symm, rfl, by simp⟩,
      Or.inl ha₂A, Or.inr rfl, ?_, ?_, by simp [interior]⟩
    · intro w hw hwA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact hwA.elim (fun h => absurd h hyA) (fun h => absurd h hxyne.symm)
    · intro w hw hwB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hwB.elim (fun h => absurd h (Set.disjoint_left.mp hAB ha₂A)) id
      · rfl
  have hxa₂ : G.Adj x a₂ := hxcomp a₂ (Or.inl ha₂A)
  have hb₁y : G.Adj b₁ y := (hycomp b₁ (Or.inr hb₁B)).symm
  refine ⟨hrx, hry, ?_, ?_⟩
  · intro z hz1 hz2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · exact hxA ha₂A
    · exact hxyne rfl
    · exact hb₁_a₂ rfl
    · exact hyB hb₁B
  · intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => hxa₂⟩
    · exact ⟨fun h => absurd h hxy,
        fun h => h.elim (fun h => absurd h.2 ha₂_y.symm) (fun h => absurd h.1 hx_b₁)⟩
    · exact ⟨fun h => absurd h.symm ha₂b₁,
        fun h => h.elim (fun h => absurd h.1 hx_b₁.symm) (fun h => absurd h.2 ha₂_y)⟩
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => hb₁y⟩

/-- Removing `u` from the side of a partition of `S ∪ {u}` containing `u` gives a partition of `S`.
-/
private theorem sdiff_singleton_union_eq {V : Type*} {S X Y : Set V} {u : V}
    (huS : u ∉ S) (hXY : X ∪ Y = S ∪ {u}) (hdXY : Disjoint X Y) (huX : u ∈ X) :
    (X \ {u}) ∪ Y = S := by
  ext z
  constructor
  · rintro (⟨hzX, hzu⟩ | hzY)
    · exact (hXY.subset (Or.inl hzX)).resolve_right hzu
    · exact (hXY.subset (Or.inr hzY)).resolve_right fun h =>
        Set.disjoint_left.mp hdXY huX (h ▸ hzY)
  · intro hzS
    rcases hXY.symm.subset (Or.inl hzS) with hzX | hzY
    · exact Or.inl ⟨hzX, fun h => huS (h ▸ hzS)⟩
    · exact Or.inr hzY

/-- If `X ∪ Y = S ∪ {u}` with `u ∈ X`, `u ∉ S`, and `v ∈ S`, then either `X \ {u}` is nonempty
and forms a partition of `S` with `Y`, or `v ∈ Y`. -/
private theorem sdiff_nonempty_or_mem_right {V : Type*} {S X Y : Set V} {u v : V}
    (huS : u ∉ S) (hvS : v ∈ S) (hXY : X ∪ Y = S ∪ {u}) (hdXY : Disjoint X Y) (huX : u ∈ X) :
    ((X \ {u}).Nonempty ∧ (X \ {u}) ∪ Y = S) ∨ v ∈ Y := by
  by_cases hXd : (X \ {u}).Nonempty
  · exact Or.inl ⟨hXd, sdiff_singleton_union_eq huS hXY hdXY huX⟩
  · right
    rcases hXY.symm.subset (Or.inl hvS) with hvX | hvY
    · exact absurd ⟨v, hvX, fun h => huS (h ▸ hvS)⟩ hXd
    · exact hvY

/-- Lift step-connectivity across a partition of `S ∪ {u}` when `S` is `A` or `B` and a new step
joins `u` to some `v ∈ S`. -/
private theorem exists_step_of_adjoin_partition {V : Type*}
    {G : SimpleGraph V} {A C B S X Y : Set V} {x y u v : V}
    (hS : StepConnected G A C B)
    (step_up : ∀ {c₁ d₁ c₂ d₂ : V} {P₁ P₂ : List V}, IsStep G A C B c₁ P₁ d₁ c₂ P₂ d₂ →
      IsStep G (A ∪ {x}) C (B ∪ {y}) c₁ P₁ d₁ c₂ P₂ d₂)
    (hSB : S = A ∨ S = B) (huS : u ∉ S) (hvS : v ∈ S)
    (hEq : X ∪ Y = S ∪ {u}) (hdXY : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hnew : ∃ c₁ P₁ d₁ c₂ P₂ d₂, IsStep G (A ∪ {x}) C (B ∪ {y}) c₁ P₁ d₁ c₂ P₂ d₂ ∧
      (c₁ = u ∨ d₁ = u) ∧ (c₂ = v ∨ d₂ = v)) :
    ∃ c₁ P₁ d₁ c₂ P₂ d₂, IsStep G (A ∪ {x}) C (B ∪ {y}) c₁ P₁ d₁ c₂ P₂ d₂ ∧
      (c₁ ∈ X ∨ d₁ ∈ X) ∧ (c₂ ∈ Y ∨ d₂ ∈ Y) := by
  obtain ⟨e₁, Q₁, f₁, e₂, Q₂, f₂, hst, he₁, he₂⟩ := hnew
  by_cases huX : u ∈ X
  · rcases sdiff_nonempty_or_mem_right huS hvS hEq hdXY huX with ⟨hXd, hOld⟩ | hvY
    · have hOld' : (X \ {u}) ∪ Y = A ∨ (X \ {u}) ∪ Y = B :=
        hSB.imp (fun h => hOld.trans h) (fun h => hOld.trans h)
      obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm₁, hm₂⟩ := hS.exists_step_of_partition (X \ {u}) Y
        hOld' (Set.disjoint_of_subset_left Set.sdiff_subset hdXY) hXd hYne
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm₁.imp (·.1) (·.1), hm₂⟩
    · exact ⟨e₁, Q₁, f₁, e₂, Q₂, f₂, hst,
        he₁.elim (fun h => Or.inl (h ▸ huX)) (fun h => Or.inr (h ▸ huX)),
        he₂.elim (fun h => Or.inl (h ▸ hvY)) (fun h => Or.inr (h ▸ hvY))⟩
  · have huY : u ∈ Y := (hEq.symm.subset (Or.inr rfl)).resolve_left huX
    rcases sdiff_nonempty_or_mem_right huS hvS (Set.union_comm Y X ▸ hEq) hdXY.symm huY with
      ⟨hYd, hOld⟩ | hvX
    · have hOld' : X ∪ (Y \ {u}) = A ∨ X ∪ (Y \ {u}) = B :=
        hSB.imp (fun h => (Set.union_comm X (Y \ {u})).trans (hOld.trans h))
          (fun h => (Set.union_comm X (Y \ {u})).trans (hOld.trans h))
      obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm₁, hm₂⟩ := hS.exists_step_of_partition X (Y \ {u})
        hOld' (Set.disjoint_of_subset_right Set.sdiff_subset hdXY) hXne hYd
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm₁, hm₂.imp (·.1) (·.1)⟩
    · exact ⟨e₂, Q₂, f₂, e₁, Q₁, f₁, isStep_symm hst,
        he₂.elim (fun h => Or.inl (h ▸ hvX)) (fun h => Or.inr (h ▸ hvX)),
        he₁.elim (fun h => Or.inl (h ▸ huY)) (fun h => Or.inr (h ▸ huY))⟩

/-- Add a nonadjacent crossed pair to the two end classes of a step-connected strip. -/
private theorem stepConnected_adjoin_cross_pair
    {V : Type*}
    (G : SimpleGraph V) (A C B : Set V)
    (x y : V)
    (hS : StepConnected G A C B)
    (hxVS : x ∉ A ∪ B ∪ C) (hyVS : y ∉ A ∪ B ∪ C)
    (hxyne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hxcomp : VertexComplete G x (A ∪ B))
    (hycomp : VertexComplete G y (A ∪ B)) :
    StepConnected G (A ∪ {x}) C (B ∪ {y}) := by
  classical
  have hxA : x ∉ A := fun h => hxVS (Or.inl (Or.inl h))
  have hxB : x ∉ B := fun h => hxVS (Or.inl (Or.inr h))
  have hxC : x ∉ C := fun h => hxVS (Or.inr h)
  have hyA : y ∉ A := fun h => hyVS (Or.inl (Or.inl h))
  have hyB : y ∉ B := fun h => hyVS (Or.inl (Or.inr h))
  have hyC : y ∉ C := fun h => hyVS (Or.inr h)
  obtain ⟨a, haA⟩ := hS.nonempty.1
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, ⟨hr1, hr2, _, hedge⟩, -⟩ :=
    hS.exists_step a (Or.inl (Or.inl haA))
  have ha₂A : a₂ ∈ A := hr2.left_mem
  have hb₁B : b₁ ∈ B := hr1.right_mem
  have ha₂b₁ : ¬ G.Adj a₂ b₁ := fun hadj => by
    rcases (hedge b₁ (List.mem_of_mem_getLast? hr1.isPathFrom.getLast?_eq) a₂
        (List.mem_of_mem_head? hr2.isPathFrom.head?_eq)).mp hadj.symm with h | h
    · exact Set.disjoint_left.mp hS.disjoint.1 (h.1 ▸ hr1.left_mem) hb₁B
    · exact Set.disjoint_left.mp hS.disjoint.1 ha₂A (h.2 ▸ hr2.right_mem)
  have rung_up : ∀ {a b : V} {p : List V}, IsRungOfStrip G A C B a p b →
      IsRungOfStrip G (A ∪ {x}) C (B ∪ {y}) a p b := fun hp =>
    ⟨hp.isPathFrom, Or.inl hp.left_mem, Or.inl hp.right_mem,
      fun w hw hwA => hwA.elim (hp.eq_left w hw)
        (fun hwx => absurd (IsRungOfStrip.mem_strip hp w hw) (hwx ▸ hxVS)),
      fun w hw hwB => hwB.elim (hp.eq_right w hw)
        (fun hwy => absurd (IsRungOfStrip.mem_strip hp w hw) (hwy ▸ hyVS)),
      hp.interior_mem⟩
  have step_up : ∀ {c₁ d₁ c₂ d₂ : V} {P₁ P₂ : List V}, IsStep G A C B c₁ P₁ d₁ c₂ P₂ d₂ →
      IsStep G (A ∪ {x}) C (B ∪ {y}) c₁ P₁ d₁ c₂ P₂ d₂ := fun hs =>
    ⟨rung_up hs.rung₁, rung_up hs.rung₂, hs.disjoint, hs.adj_iff⟩
  have hnewstep := isStep_cross_pair hS.disjoint.1 hxVS hyVS hxyne hxy hxcomp hycomp ha₂A hb₁B ha₂b₁
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨x, Or.inr rfl⟩, ⟨y, Or.inr rfl⟩⟩, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun z hzA hzB => by
      rcases hzA with hzA | hzx <;> rcases hzB with hzB | hzy
      · exact Set.disjoint_left.mp hS.disjoint.1 hzA hzB
      · exact hyA (hzy ▸ hzA)
      · exact hxB (hzx ▸ hzB)
      · exact hxyne (hzx.symm.trans hzy)
  · exact Set.disjoint_left.mpr fun z hzA hzC =>
      hzA.elim (fun h => Set.disjoint_left.mp hS.disjoint.2.1 h hzC) (fun h => hxC (h ▸ hzC))
  · exact Set.disjoint_left.mpr fun z hzB hzC =>
      hzB.elim (fun h => Set.disjoint_left.mp hS.disjoint.2.2 h hzC) (fun h => hyC (h ▸ hzC))
  · intro w hw
    rcases hw with ((hwA | hwx) | (hwB | hwy)) | hwC
    · obtain ⟨a', p, b', hp, hwp⟩ := hS.exists_rung w (Or.inl (Or.inl hwA))
      exact ⟨a', p, b', rung_up hp, hwp⟩
    · subst w; exact ⟨x, [x, b₁], b₁, hnewstep.rung₁, by simp⟩
    · obtain ⟨a', p, b', hp, hwp⟩ := hS.exists_rung w (Or.inl (Or.inr hwB))
      exact ⟨a', p, b', rung_up hp, hwp⟩
    · subst w; exact ⟨a₂, [a₂, y], y, hnewstep.rung₂, by simp⟩
    · obtain ⟨a', p, b', hp, hwp⟩ := hS.exists_rung w (Or.inr hwC)
      exact ⟨a', p, b', rung_up hp, hwp⟩
  · intro w hw
    rcases hw with ((hwA | hwx) | (hwB | hwy)) | hwC
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm⟩ := hS.exists_step w (Or.inl (Or.inl hwA))
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm⟩
    · subst w; exact ⟨x, [x, b₁], b₁, a₂, [a₂, y], y, hnewstep, Or.inl (by simp)⟩
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm⟩ := hS.exists_step w (Or.inl (Or.inr hwB))
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm⟩
    · subst w; exact ⟨x, [x, b₁], b₁, a₂, [a₂, y], y, hnewstep, Or.inr (by simp)⟩
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm⟩ := hS.exists_step w (Or.inr hwC)
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm⟩
  · intro X Y hXY hdXY hXne hYne
    rcases hXY with hXY | hXY
    · exact exists_step_of_adjoin_partition hS step_up (Or.inl rfl) hxA ha₂A hXY hdXY hXne hYne
        ⟨x, [x, b₁], b₁, a₂, [a₂, y], y, hnewstep, Or.inl rfl, Or.inl rfl⟩
    · exact exists_step_of_adjoin_partition hS step_up (Or.inr rfl) hyB hb₁B hXY hdXY hXne hYne
        ⟨a₂, [a₂, y], y, x, [x, b₁], b₁, isStep_symm hnewstep, Or.inr rfl, Or.inr rfl⟩

/-- Let `(A, C, B)` with banister `a₀-R₀-b₀` be a staircase, and let `x ≠ y` be nonadjacent vertices
outside it, both complete to `A ∪ B`, with `x` adjacent to `a₀` and not to `b₀`, `y` adjacent to
`b₀` and not to `a₀`, and neither adjacent to an interior vertex of `R₀`. Then `(A ∪ {x}, C, B ∪
{y})` with the same banister is a staircase. -/
theorem staircase_adjoin_cross_pair
    {V : Type*}
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (x y : V) (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hxK : x ∉ staircaseVertices A C B R₀)
    (hyK : y ∉ staircaseVertices A C B R₀)
    (hxyne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hxcomp : VertexComplete G x (A ∪ B))
    (hycomp : VertexComplete G y (A ∪ B))
    (hxa₀ : G.Adj x a₀) (hxb₀ : ¬ G.Adj x b₀)
    (hya₀ : ¬ G.Adj y a₀) (hyb₀ : G.Adj y b₀)
    (hxint : ∀ z ∈ interior R₀, ¬ G.Adj x z)
    (hyint : ∀ z ∈ interior R₀, ¬ G.Adj y z) :
    IsStaircase G (A ∪ {x}) C (B ∪ {y}) a₀ R₀ b₀ := by
  classical
  have hxVS : x ∉ A ∪ B ∪ C := fun h => hxK (Or.inr h)
  have hyVS : y ∉ A ∪ B ∪ C := fun h => hyK (Or.inr h)
  have hxR : x ∉ R₀ := fun h => hxK (Or.inl h)
  have hyR : y ∉ R₀ := fun h => hyK (Or.inl h)
  have hSnew := stepConnected_adjoin_cross_pair G A C B x y hK.stepConnected hxVS hyVS hxyne hxy
    hxcomp hycomp
  have hban := hK.isBanister
  have hbannew : IsBanister G (A ∪ {x}) C (B ∪ {y}) a₀ R₀ b₀ := by
    refine ⟨hban.isPathFrom, ?_, ?_, ?_, ?_⟩
    · intro z hz hznew
      rcases hznew with ((hA | hzx) | (hB | hzy)) | hC
      · exact hban.notMem z hz (Or.inl (Or.inl hA))
      · exact hxR (hzx ▸ hz)
      · exact hban.notMem z hz (Or.inl (Or.inr hB))
      · exact hyR (hzy ▸ hz)
      · exact hban.notMem z hz (Or.inr hC)
    · refine ⟨?_, ?_, ?_⟩
      · intro hz
        rcases hz with ((hA | hzx) | (hB | hzy)) | hC
        · exact hban.isLeftStar.notMem (Or.inl (Or.inl hA))
        · exact hxR (hzx ▸ List.mem_of_mem_head? hban.isPathFrom.head?_eq)
        · exact hban.isLeftStar.notMem (Or.inl (Or.inr hB))
        · exact hyR (hzy ▸ List.mem_of_mem_head? hban.isPathFrom.head?_eq)
        · exact hban.isLeftStar.notMem (Or.inr hC)
      · intro z hz
        rcases hz with hA | hzx
        · exact hban.isLeftStar.complete z hA
        · subst z
          exact hxa₀.symm
      · intro z hz hadj
        rcases hz with (hB | hzy) | hC
        · exact hban.isLeftStar.anticomplete z (Or.inl hB) hadj
        · subst z
          exact hya₀ hadj.symm
        · exact hban.isLeftStar.anticomplete z (Or.inr hC) hadj
    · refine ⟨?_, ?_, ?_⟩
      · intro hz
        rcases hz with ((hA | hzx) | (hB | hzy)) | hC
        · exact hban.isRightStar.notMem (Or.inl (Or.inl hA))
        · exact hxR (hzx ▸ List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq)
        · exact hban.isRightStar.notMem (Or.inl (Or.inr hB))
        · exact hyR (hzy ▸ List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq)
        · exact hban.isRightStar.notMem (Or.inr hC)
      · intro z hz
        rcases hz with hB | hzy
        · exact hban.isRightStar.complete z hB
        · subst z
          exact hyb₀.symm
      · intro z hz hadj
        rcases hz with (hA | hzx) | hC
        · exact hban.isRightStar.anticomplete z (Or.inl hA) hadj
        · subst z
          exact hxb₀ hadj.symm
        · exact hban.isRightStar.anticomplete z (Or.inr hC) hadj
    · intro z hz w hw hadj
      rcases hw with ((hA | hwx) | (hB | hwy)) | hC
      · exact hban.interior_anticomplete hz (Or.inl (Or.inl hA)) hadj
      · subst w
        exact hxint z hz hadj.symm
      · exact hban.interior_anticomplete hz (Or.inl (Or.inr hB)) hadj
      · subst w
        exact hyint z hz hadj.symm
      · exact hban.interior_anticomplete hz (Or.inr hC) hadj
  exact ⟨hSnew, hbannew, hK.three_le_length⟩

end PaperLib.PerfectGraph
