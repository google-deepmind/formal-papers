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
import Mathlib.Tactic.TypeStar

/-!
# A strip in the complement from two stars

When the middle class is empty, a nonadjacent pair of a left star and a right star is an edge of the
complement. Adding them to the two exchanged end classes gives a step-connected strip of the
complement.

## Main results

* `stepConnected_compl_adjoin_stars`: adding two stars gives a strip of the complement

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

omit [DecidableEq V] [Fintype V] in
/-- A rung of a strip with empty middle class consists only of its ends. -/
private theorem mem_rung_of_empty
    {G : SimpleGraph V} {A B : Set V} {a b z : V} {P : List V}
    (hP : IsRungOfStrip G A (∅ : Set V) B a P b) (hz : z ∈ P) :
    z = a ∨ z = b := by
  classical
  by_cases hza : z = a
  · exact Or.inl hza
  by_cases hzb : z = b
  · exact Or.inr hzb
  have hzint := (mem_interior_iff_of_pathFrom hP.isPathFrom).2 ⟨hz, hza, hzb⟩
  exact absurd (hP.interior_mem z hzint) (Set.notMem_empty z)

omit [DecidableEq V] [Fintype V] in
/-- A nonadjacent left-star and right-star form a hub rung `[r, b]` in the complementary strip. -/
private theorem compl_hub_rung {G : SimpleGraph V} {A B : Set V} {r b : V}
    (hS : StepConnected G A (∅ : Set V) B)
    (hr : IsLeftStar G A (∅ : Set V) B r) (hb : IsRightStar G A (∅ : Set V) B b)
    (hrb : ¬ G.Adj r b) :
    IsRungOfStrip Gᶜ (B ∪ {r}) (∅ : Set V) (A ∪ {b}) r [r, b] b := by
  have hrA : r ∉ A := fun h => hr.notMem (Or.inl (Or.inl h))
  have hbB : b ∉ B := fun h => hb.notMem (Or.inl (Or.inr h))
  have hr_ne_b : r ≠ b := by
    obtain ⟨a, ha⟩ := hS.nonempty.1
    intro he
    exact hb.anticomplete a (Or.inl ha) (he ▸ hr.complete a ha)
  have hrbc : Gᶜ.Adj r b := (G.compl_adj r b).2 ⟨hr_ne_b, hrb⟩
  refine ⟨⟨isPathList_pair hrbc, rfl, rfl⟩, Or.inr rfl, Or.inr rfl, ?_, ?_,
    fun _ hz => absurd hz List.not_mem_nil⟩
  · intro z hz hzL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact absurd hzL (fun h => h.elim hbB (fun h => hr_ne_b.symm h))
  · intro z hz hzR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact absurd hzR (fun h => h.elim hrA hr_ne_b)
    · rfl

omit [DecidableEq V] [Fintype V] in
/-- Any nonedge `ac` between `A` and `B` pairs with the hub rung `[r, b]` to form a step in the
complementary strip. -/
private theorem compl_spoke_step {G : SimpleGraph V} {A B : Set V} {r b a c : V}
    (hS : StepConnected G A (∅ : Set V) B)
    (hr : IsLeftStar G A (∅ : Set V) B r) (hb : IsRightStar G A (∅ : Set V) B b)
    (hrb : ¬ G.Adj r b) (ha : a ∈ A) (hc : c ∈ B) (hac : ¬ G.Adj a c) :
    IsStep Gᶜ (B ∪ {r}) (∅ : Set V) (A ∪ {b}) r [r, b] b c [c, a] a := by
  have hAB : Disjoint A B := hS.disjoint.1
  have hrA : r ∉ A := fun h => hr.notMem (Or.inl (Or.inl h))
  have hrB : r ∉ B := fun h => hr.notMem (Or.inl (Or.inr h))
  have hbA : b ∉ A := fun h => hb.notMem (Or.inl (Or.inl h))
  have hbB : b ∉ B := fun h => hb.notMem (Or.inl (Or.inr h))
  have hr_ne_b : r ≠ b := by
    obtain ⟨a₀, ha₀⟩ := hS.nonempty.1
    intro he
    exact hb.anticomplete a₀ (Or.inl ha₀) (he ▸ hr.complete a₀ ha₀)
  have hca : c ≠ a := fun he => Set.disjoint_left.mp hAB (he.symm ▸ ha) hc
  have hcaC : Gᶜ.Adj c a := (G.compl_adj c a).2 ⟨hca, fun h => hac h.symm⟩
  have hspoke : IsRungOfStrip Gᶜ (B ∪ {r}) (∅ : Set V) (A ∪ {b}) c [c, a] a := by
    refine ⟨⟨isPathList_pair hcaC, rfl, rfl⟩, Or.inl hc, Or.inl ha, ?_, ?_,
      fun _ hz => absurd hz List.not_mem_nil⟩
    · intro z hz hzL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rfl
      · exact absurd hzL
          (fun h => h.elim (Set.disjoint_left.mp hAB ha) (fun h => hrA (h.symm ▸ ha)))
    · intro z hz hzR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact absurd hzR (fun h => h.elim (Set.disjoint_right.mp hAB hc) (fun h => hbB (h ▸ hc)))
      · rfl
  have hrc : Gᶜ.Adj r c := (G.compl_adj r c).2
    ⟨fun he => hrB (he ▸ hc), hr.anticomplete c (Or.inl hc)⟩
  have hba : Gᶜ.Adj b a := (G.compl_adj b a).2
    ⟨fun he => hbA (he.symm ▸ ha), hb.anticomplete a (Or.inl ha)⟩
  refine ⟨compl_hub_rung hS hr hb hrb, hspoke, ?_, ?_⟩
  · intro z hz₁ hz₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with hzr | hzb <;> rcases hz₂ with hzc | hza
    · exact hrB (hzr.symm.trans hzc ▸ hc)
    · exact hrA (hzr.symm.trans hza ▸ ha)
    · exact hbB (hzb.symm.trans hzc ▸ hc)
    · exact hbA (hzb.symm.trans hza ▸ ha)
  · intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact iff_of_true hrc (Or.inl ⟨rfl, rfl⟩)
    · exact iff_of_false (fun h => h.2 (hr.complete v ha))
        (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hca h.symm, hr_ne_b h])
    · exact iff_of_false (fun h => h.2 (hb.complete v hc))
        (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [hr_ne_b h.symm, hca h])
    · exact iff_of_true hba (Or.inr ⟨rfl, rfl⟩)

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of `A ∪ B` is an endpoint of a spoke step with the hub `[r, b]`. -/
private theorem exists_compl_spoke_step {G : SimpleGraph V} {A B : Set V} {r b z : V}
    (hS : StepConnected G A (∅ : Set V) B)
    (hr : IsLeftStar G A (∅ : Set V) B r) (hb : IsRightStar G A (∅ : Set V) B b)
    (hrb : ¬ G.Adj r b) (hz : z ∈ A ∪ B) :
    ∃ (c d : V), IsStep Gᶜ (B ∪ {r}) (∅ : Set V) (A ∪ {b})
      r [r, b] b c [c, d] d ∧ (z = c ∨ z = d) := by
  have hAB : Disjoint A B := hS.disjoint.1
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hzR⟩ :=
    hS.exists_step z (hz.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inl (Or.inr h)))
  have ha₁A := hs.rung₁.left_mem
  have hb₁B := hs.rung₁.right_mem
  have ha₂A := hs.rung₂.left_mem
  have hb₂B := hs.rung₂.right_mem
  have ha₁R := mem_of_head?_eq_some hs.rung₁.isPathFrom.2.1
  have hb₁R := mem_of_getLast?_eq_some hs.rung₁.isPathFrom.2.2
  have ha₂R := mem_of_head?_eq_some hs.rung₂.isPathFrom.2.1
  have hb₂R := mem_of_getLast?_eq_some hs.rung₂.isPathFrom.2.2
  have hn12 : ¬ G.Adj a₁ b₂ := by
    intro hadj
    rcases (hs.adj_iff a₁ ha₁R b₂ hb₂R).mp hadj with h | h
    · exact Set.disjoint_left.mp hAB ha₂A (h.2 ▸ hb₂B)
    · exact Set.disjoint_left.mp hAB ha₁A (h.1.symm ▸ hb₁B)
  have hn21 : ¬ G.Adj a₂ b₁ := by
    intro hadj
    rcases (hs.adj_iff b₁ hb₁R a₂ ha₂R).mp hadj.symm with h | h
    · exact Set.disjoint_left.mp hAB ha₁A (h.1 ▸ hb₁B)
    · exact Set.disjoint_left.mp hAB ha₂A (h.2.symm ▸ hb₂B)
  rcases hzR with hzR | hzR
  · rcases mem_rung_of_empty hs.rung₁ hzR with hza | hzb
    · exact ⟨b₂, a₁, compl_spoke_step hS hr hb hrb ha₁A hb₂B hn12, Or.inr hza⟩
    · exact ⟨b₁, a₂, compl_spoke_step hS hr hb hrb ha₂A hb₁B hn21, Or.inl hzb⟩
  · rcases mem_rung_of_empty hs.rung₂ hzR with hza | hzb
    · exact ⟨b₁, a₂, compl_spoke_step hS hr hb hrb ha₂A hb₁B hn21, Or.inr hza⟩
    · exact ⟨b₂, a₁, compl_spoke_step hS hr hb hrb ha₁A hb₂B hn12, Or.inl hzb⟩

omit [DecidableEq V] [Fintype V] in
/-- Any bipartition of `B ∪ {r}` or `A ∪ {b}` into two nonempty parts is crossed by a spoke step. -/
private theorem exists_compl_step_of_partition {G : SimpleGraph V} {A B X Y : Set V} {r b : V}
    (hS : StepConnected G A (∅ : Set V) B)
    (hr : IsLeftStar G A (∅ : Set V) B r) (hb : IsRightStar G A (∅ : Set V) B b)
    (hrb : ¬ G.Adj r b) (hXY : X ∪ Y = B ∪ {r} ∨ X ∪ Y = A ∪ {b})
    (hXYdis : Disjoint X Y) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep Gᶜ (B ∪ {r}) (∅ : Set V) (A ∪ {b}) a₁ R₁ b₁ a₂ R₂ b₂ ∧
        (a₁ ∈ X ∨ b₁ ∈ X) ∧ (a₂ ∈ Y ∨ b₂ ∈ Y) := by
  have cross_from (S : Set V) (hSub : S ⊆ A ∪ B) (v : V) (hvSide : v = r ∨ v = b)
      (hEq : X ∪ Y = S ∪ {v}) :
      ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
        IsStep Gᶜ (B ∪ {r}) (∅ : Set V) (A ∪ {b}) a₁ R₁ b₁ a₂ R₂ b₂ ∧
          (a₁ ∈ X ∨ b₁ ∈ X) ∧ (a₂ ∈ Y ∨ b₂ ∈ Y) := by
    have hvXY : v ∈ X ∪ Y := by rw [hEq]; exact Or.inr rfl
    rcases hvXY with hvX | hvY
    · obtain ⟨z, hzY⟩ := hY
      have hzUnion : z ∈ S ∪ {v} := hEq ▸ Or.inr hzY
      have hzS : z ∈ S := hzUnion.resolve_right (fun h => Set.disjoint_left.mp hXYdis hvX (h ▸ hzY))
      obtain ⟨c, d, hs, hzend⟩ := exists_compl_spoke_step hS hr hb hrb (hSub hzS)
      exact ⟨r, [r, b], b, c, [c, d], d, hs,
        hvSide.elim (fun h => Or.inl (h ▸ hvX)) (fun h => Or.inr (h ▸ hvX)),
        hzend.elim (fun h => Or.inl (h.symm ▸ hzY)) (fun h => Or.inr (h.symm ▸ hzY))⟩
    · obtain ⟨z, hzX⟩ := hX
      have hzUnion : z ∈ S ∪ {v} := hEq ▸ Or.inl hzX
      have hzS : z ∈ S :=
        hzUnion.resolve_right (fun h => Set.disjoint_right.mp hXYdis hvY (h ▸ hzX))
      obtain ⟨c, d, hs, hzend⟩ := exists_compl_spoke_step hS hr hb hrb (hSub hzS)
      exact ⟨c, [c, d], d, r, [r, b], b, step_symm hs,
        hzend.elim (fun h => Or.inl (h.symm ▸ hzX)) (fun h => Or.inr (h.symm ▸ hzX)),
        hvSide.elim (fun h => Or.inl (h ▸ hvY)) (fun h => Or.inr (h ▸ hvY))⟩
  rcases hXY with hXY | hXY
  · exact cross_from B Set.subset_union_right r (Or.inl rfl) hXY
  · exact cross_from A Set.subset_union_left b (Or.inr rfl) hXY

omit [DecidableEq V] [Fintype V] in
/-- If `r` and `b` are opposite stars and miss one another, adjoining them to
the two swapped end classes gives a step-connected strip in the complement. -/
theorem stepConnected_compl_adjoin_stars
    (G : SimpleGraph V) (A B : Set V) (r b : V)
    (hS : StepConnected G A (∅ : Set V) B)
    (hr : IsLeftStar G A (∅ : Set V) B r)
    (hb : IsRightStar G A (∅ : Set V) B b)
    (hrb : ¬ G.Adj r b) :
    StepConnected Gᶜ (B ∪ {r}) (∅ : Set V) (A ∪ {b}) := by
  have hAB : Disjoint A B := hS.disjoint.1
  have hrA : r ∉ A := fun h => hr.notMem (Or.inl (Or.inl h))
  have hbB : b ∉ B := fun h => hb.notMem (Or.inl (Or.inr h))
  have hr_ne_b : r ≠ b := by
    obtain ⟨a, ha⟩ := hS.nonempty.1
    intro he
    exact hb.anticomplete a (Or.inl ha) (he ▸ hr.complete a ha)
  have hhub := compl_hub_rung hS hr hb hrb
  have mem_pair : ∀ {z c d : V}, z = c ∨ z = d → z ∈ [c, d] := fun h =>
    h.elim (fun h => h ▸ List.mem_cons_self)
      (fun h => List.mem_cons_of_mem _ (h ▸ List.mem_singleton_self _))
  refine ⟨?_, ⟨⟨r, Or.inr rfl⟩, ⟨b, Or.inr rfl⟩⟩, ?_, ?_,
    fun X Y hXY hXYdis hX hY => exists_compl_step_of_partition hS hr hb hrb hXY hXYdis hX hY⟩
  · refine ⟨?_, Set.disjoint_empty _, Set.disjoint_empty _⟩
    exact Set.disjoint_left.mpr fun z hzL hzR => by
      rcases hzL with hzB | rfl <;> rcases hzR with hzA | rfl
      · exact Set.disjoint_left.mp hAB hzA hzB
      · exact hbB hzB
      · exact hrA hzA
      · exact hr_ne_b rfl
  · intro z hz
    rcases hz with ((hzB | hzr) | (hzA | hzb)) | hz0
    · obtain ⟨c, d, hs, hzc⟩ := exists_compl_spoke_step hS hr hb hrb (Or.inr hzB)
      exact ⟨c, [c, d], d, hs.rung₂, mem_pair hzc⟩
    · subst z
      exact ⟨r, [r, b], b, hhub, List.mem_cons_self⟩
    · obtain ⟨c, d, hs, hzc⟩ := exists_compl_spoke_step hS hr hb hrb (Or.inl hzA)
      exact ⟨c, [c, d], d, hs.rung₂, mem_pair hzc⟩
    · subst z
      exact ⟨r, [r, b], b, hhub, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    · exact absurd hz0 (Set.notMem_empty z)
  · intro z hz
    rcases hz with ((hzB | hzr) | (hzA | hzb)) | hz0
    · obtain ⟨c, d, hs, hzc⟩ := exists_compl_spoke_step hS hr hb hrb (Or.inr hzB)
      exact ⟨r, [r, b], b, c, [c, d], d, hs, Or.inr (mem_pair hzc)⟩
    · subst z
      obtain ⟨a, ha⟩ := hS.nonempty.1
      obtain ⟨c, d, hs, -⟩ := exists_compl_spoke_step hS hr hb hrb (Or.inl ha)
      exact ⟨r, [r, b], b, c, [c, d], d, hs, Or.inl List.mem_cons_self⟩
    · obtain ⟨c, d, hs, hzc⟩ := exists_compl_spoke_step hS hr hb hrb (Or.inl hzA)
      exact ⟨r, [r, b], b, c, [c, d], d, hs, Or.inr (mem_pair hzc)⟩
    · subst z
      obtain ⟨a, ha⟩ := hS.nonempty.1
      obtain ⟨c, d, hs, -⟩ := exists_compl_spoke_step hS hr hb hrb (Or.inl ha)
      exact ⟨r, [r, b], b, c, [c, d], d, hs,
        Or.inl (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
    · exact absurd hz0 (Set.notMem_empty z)

end PaperLib.PerfectGraph
