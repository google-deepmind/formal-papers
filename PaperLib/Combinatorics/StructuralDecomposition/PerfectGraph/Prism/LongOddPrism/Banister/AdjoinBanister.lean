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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Adding a banister to a strip

A banister `r-Q-v` becomes a new rung of a step-connected strip by adding `r` to `A`, `v` to `B`,
and the interior of `Q` to `C`. If the attachments between the old banister and the new one are only
at the ends, this gives a larger staircase.

## Main results

* `attached_banister_contradicts_maximality`: the larger staircase contradicts maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
private theorem step_symm {G : SimpleGraph V} {A C B : Set V}
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G A C B a₂ R₂ b₂ a₁ R₁ b₁ := by
  refine ⟨h.rung₂, h.rung₁, fun z hz₂ hz₁ => h.disjoint z hz₁ hz₂, ?_⟩
  intro u hu v hv
  rw [G.adj_comm, h.adj_iff v hv u hu]
  tauto

omit [DecidableEq V] [Fintype V] in
/-- An old rung remains a rung after adjoining a banister `r-Q-v` to the strip. -/
private theorem rung_adjoin_banister {G : SimpleGraph V} {A C B : Set V}
    {r v a b : V} {Q R : List V} (hQ : IsBanister G A C B r Q v)
    (hR : IsRungOfStrip G A C B a R b) :
    IsRungOfStrip G (A ∪ {r}) (C ∪ {z : V | z ∈ interior Q}) (B ∪ {v}) a R b := by
  have hrQ : r ∈ Q := mem_of_head?_eq_some hQ.isPathFrom.2.1
  have hvQ : v ∈ Q := mem_of_getLast?_eq_some hQ.isPathFrom.2.2
  refine ⟨hR.isPathFrom, Or.inl hR.left_mem, Or.inl hR.right_mem, ?_, ?_,
    fun z hz => Or.inl (hR.interior_mem z hz)⟩
  · rintro z hz (hzA | hzr)
    · exact hR.eq_left z hz hzA
    · rw [Set.mem_singleton_iff.mp hzr] at hz
      exact absurd (rung_mem_strip hR r hz) (hQ.notMem r hrQ)
  · rintro z hz (hzB | hzv)
    · exact hR.eq_right z hz hzB
    · rw [Set.mem_singleton_iff.mp hzv] at hz
      exact absurd (rung_mem_strip hR v hz) (hQ.notMem v hvQ)

omit [DecidableEq V] [Fintype V] in
/-- A banister `r-Q-v` becomes a rung of the strip enlarged by `r`, `v`, and `interior Q`. -/
private theorem isRungOfStrip_of_banister {G : SimpleGraph V} {A C B : Set V}
    {r v : V} {Q : List V} (hQ : IsBanister G A C B r Q v) :
    IsRungOfStrip G (A ∪ {r}) (C ∪ {z : V | z ∈ interior Q}) (B ∪ {v}) r Q v := by
  refine ⟨hQ.isPathFrom, Or.inr rfl, Or.inr rfl, ?_, ?_, fun _ hz => Or.inr hz⟩
  · rintro z hz (hzA | hzr)
    · exact absurd (Or.inl (Or.inl hzA)) (hQ.notMem z hz)
    · exact hzr
  · rintro z hz (hzB | hzv)
    · exact absurd (Or.inl (Or.inr hzB)) (hQ.notMem z hz)
    · exact hzv

omit [DecidableEq V] [Fintype V] in
/-- A banister `r-Q-v` and any old rung `a₁-R-b` form a step in the enlarged strip. -/
private theorem isStep_of_banister_rung {G : SimpleGraph V} {A C B : Set V}
    {r v a₁ b : V} {Q R : List V} (hQ : IsBanister G A C B r Q v)
    (hR : IsRungOfStrip G A C B a₁ R b) :
    IsStep G (A ∪ {r}) (C ∪ {z : V | z ∈ interior Q}) (B ∪ {v}) r Q v a₁ R b := by
  classical
  refine ⟨isRungOfStrip_of_banister hQ, rung_adjoin_banister hQ hR,
    fun z hzQ hzR => hQ.notMem z hzQ (rung_mem_strip hR z hzR), ?_⟩
  intro q hq y hy
  have hyS := rung_mem_strip hR y hy
  constructor
  · intro hqy
    by_cases hqr : q = r
    · subst q
      rcases hyS with (hyA | hyB) | hyC
      · exact Or.inl ⟨rfl, hR.eq_left y hy hyA⟩
      · exact absurd hqy (hQ.isLeftStar.anticomplete y (Or.inl hyB))
      · exact absurd hqy (hQ.isLeftStar.anticomplete y (Or.inr hyC))
    · by_cases hqv : q = v
      · subst q
        rcases hyS with (hyA | hyB) | hyC
        · exact absurd hqy (hQ.isRightStar.anticomplete y (Or.inl hyA))
        · exact Or.inr ⟨rfl, hR.eq_right y hy hyB⟩
        · exact absurd hqy (hQ.isRightStar.anticomplete y (Or.inr hyC))
      · exact absurd hqy (hQ.interior_anticomplete
          ((mem_interior_iff_of_pathFrom hQ.isPathFrom).2 ⟨hq, hqr, hqv⟩) hyS)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hQ.isLeftStar.complete _ hR.left_mem
    · exact hQ.isRightStar.complete _ hR.right_mem

omit [DecidableEq V] [Fintype V] in
/-- A partition of `S ∪ {w}` (with `w ∉ S`) either restricts to a partition of `S` after deleting
`w` from the part containing it, or separates `{w}` from `S`. -/
private theorem partition_union_singleton_cases {S X Y : Set V} {w : V}
    (hwS : w ∉ S) (hXY : X ∪ Y = S ∪ {w}) (hdXY : Disjoint X Y) :
    ((X \ {w}) ∪ Y = S ∧ (X \ {w}).Nonempty) ∨
    (X ∪ (Y \ {w}) = S ∧ (Y \ {w}).Nonempty) ∨
    (w ∈ X ∧ S ⊆ Y) ∨
    (S ⊆ X ∧ w ∈ Y) := by
  classical
  have hmem : ∀ z, z ∈ X ∨ z ∈ Y ↔ z ∈ S ∨ z = w := fun z => Set.ext_iff.mp hXY z
  by_cases hwX : w ∈ X
  · by_cases hXd : (X \ {w}).Nonempty
    · refine Or.inl ⟨?_, hXd⟩
      ext z
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hzX, hzw⟩ | hzY)
        · exact ((hmem z).mp (Or.inl hzX)).resolve_right hzw
        · exact ((hmem z).mp (Or.inr hzY)).resolve_right
            (fun h => Set.disjoint_left.mp hdXY hwX (h ▸ hzY))
      · intro hzS
        rcases (hmem z).mpr (Or.inl hzS) with hzX | hzY
        · exact Or.inl ⟨hzX, fun h => hwS (h ▸ hzS)⟩
        · exact Or.inr hzY
    · refine Or.inr (Or.inr (Or.inl ⟨hwX, fun z hzS => ?_⟩))
      rcases (hmem z).mpr (Or.inl hzS) with hzX | hzY
      · exact absurd ⟨z, hzX, fun h => hwS (h ▸ hzS)⟩ hXd
      · exact hzY
  · have hwY : w ∈ Y := ((hmem w).mpr (Or.inr rfl)).resolve_left hwX
    by_cases hYd : (Y \ {w}).Nonempty
    · refine Or.inr (Or.inl ⟨?_, hYd⟩)
      ext z
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (hzX | ⟨hzY, hzw⟩)
        · exact ((hmem z).mp (Or.inl hzX)).resolve_right
            (fun h => Set.disjoint_right.mp hdXY hwY (h ▸ hzX))
        · exact ((hmem z).mp (Or.inr hzY)).resolve_right hzw
      · intro hzS
        rcases (hmem z).mpr (Or.inl hzS) with hzX | hzY
        · exact Or.inl hzX
        · exact Or.inr ⟨hzY, fun h => hwS (h ▸ hzS)⟩
    · refine Or.inr (Or.inr (Or.inr ⟨fun z hzS => ?_, hwY⟩))
      rcases (hmem z).mpr (Or.inl hzS) with hzX | hzY
      · exact hzX
      · exact absurd ⟨z, hzY, fun h => hwS (h ▸ hzS)⟩ hYd

omit [DecidableEq V] [Fintype V] in
/-- Adding all vertices of one outside banister as one new rung preserves
step-connectedness. -/
private theorem stepConnected_adjoin_banister
    {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B)
    {r v : V} {Q : List V} (hQ : IsBanister G A C B r Q v) :
    StepConnected G (A ∪ {r}) (C ∪ {z : V | z ∈ interior Q}) (B ∪ {v}) := by
  let D : Set V := {z : V | z ∈ interior Q}
  have hrQ : r ∈ Q := mem_of_head?_eq_some hQ.isPathFrom.2.1
  have hvQ : v ∈ Q := mem_of_getLast?_eq_some hQ.isPathFrom.2.2
  have hrne : r ≠ v := by
    obtain ⟨a, ha⟩ := hS.nonempty.1
    intro hrv
    exact hQ.isRightStar.anticomplete a (Or.inl ha) (hrv ▸ hQ.isLeftStar.complete a ha)
  have hrD : r ∉ D := fun hr => (mem_interior_iff_of_pathFrom hQ.isPathFrom).1 hr |>.2.1 rfl
  have hvD : v ∉ D := fun hv => (mem_interior_iff_of_pathFrom hQ.isPathFrom).1 hv |>.2.2 rfl
  have hDmem : ∀ z ∈ D, z ∈ Q := fun z hz => (mem_interior_iff_of_pathFrom hQ.isPathFrom).1 hz |>.1
  have step_up : ∀ {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V},
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ →
      IsStep G (A ∪ {r}) (C ∪ D) (B ∪ {v}) a₁ R₁ b₁ a₂ R₂ b₂ := fun h =>
    ⟨rung_adjoin_banister hQ h.rung₁, rung_adjoin_banister hQ h.rung₂, h.disjoint, h.adj_iff⟩
  have hnewrung := isRungOfStrip_of_banister hQ
  obtain ⟨a₁, ha₁⟩ := hS.nonempty.1
  obtain ⟨a, R, b, hR, haR⟩ := hS.exists_rung a₁ (Or.inl (Or.inl ha₁))
  have haa₁ : a = a₁ := (hR.eq_left a₁ haR ha₁).symm
  subst a
  have hnewstep := isStep_of_banister_rung hQ hR
  have ⟨hDisjAB, hDisjAC, hDisjBC⟩ := hS.disjoint
  refine ⟨?_, ⟨⟨r, Or.inr rfl⟩, ⟨v, Or.inr rfl⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
    · rintro z (hzA | hzr) (hzB | hzv)
      · exact Set.disjoint_left.mp hDisjAB hzA hzB
      · exact hQ.notMem v hvQ (hzv ▸ Or.inl (Or.inl hzA))
      · exact hQ.notMem r hrQ (hzr ▸ Or.inl (Or.inr hzB))
      · exact hrne (hzr.symm.trans hzv)
    · rintro z (hzA | hzr) (hzC | hzD)
      · exact Set.disjoint_left.mp hDisjAC hzA hzC
      · exact hQ.notMem z (hDmem z hzD) (Or.inl (Or.inl hzA))
      · exact hQ.notMem r hrQ (hzr ▸ Or.inr hzC)
      · exact hrD (hzr ▸ hzD)
    · rintro z (hzB | hzv) (hzC | hzD)
      · exact Set.disjoint_left.mp hDisjBC hzB hzC
      · exact hQ.notMem z (hDmem z hzD) (Or.inl (Or.inr hzB))
      · exact hQ.notMem v hvQ (hzv ▸ Or.inr hzC)
      · exact hvD (hzv ▸ hzD)
  · rintro z (((hzA | hzr) | (hzB | hzv)) | (hzC | hzD))
    · obtain ⟨c, T, d, hT, hzT⟩ := hS.exists_rung z (Or.inl (Or.inl hzA))
      exact ⟨c, T, d, rung_adjoin_banister hQ hT, hzT⟩
    · rw [Set.mem_singleton_iff.mp hzr]; exact ⟨r, Q, v, hnewrung, hrQ⟩
    · obtain ⟨c, T, d, hT, hzT⟩ := hS.exists_rung z (Or.inl (Or.inr hzB))
      exact ⟨c, T, d, rung_adjoin_banister hQ hT, hzT⟩
    · rw [Set.mem_singleton_iff.mp hzv]; exact ⟨r, Q, v, hnewrung, hvQ⟩
    · obtain ⟨c, T, d, hT, hzT⟩ := hS.exists_rung z (Or.inr hzC)
      exact ⟨c, T, d, rung_adjoin_banister hQ hT, hzT⟩
    · exact ⟨r, Q, v, hnewrung, hDmem z hzD⟩
  · rintro z (((hzA | hzr) | (hzB | hzv)) | (hzC | hzD))
    · obtain ⟨c₁, T₁, d₁, c₂, T₂, d₂, hT, hm⟩ := hS.exists_step z (Or.inl (Or.inl hzA))
      exact ⟨c₁, T₁, d₁, c₂, T₂, d₂, step_up hT, hm⟩
    · rw [Set.mem_singleton_iff.mp hzr]; exact ⟨r, Q, v, a₁, R, b, hnewstep, Or.inl hrQ⟩
    · obtain ⟨c₁, T₁, d₁, c₂, T₂, d₂, hT, hm⟩ := hS.exists_step z (Or.inl (Or.inr hzB))
      exact ⟨c₁, T₁, d₁, c₂, T₂, d₂, step_up hT, hm⟩
    · rw [Set.mem_singleton_iff.mp hzv]; exact ⟨r, Q, v, a₁, R, b, hnewstep, Or.inl hvQ⟩
    · obtain ⟨c₁, T₁, d₁, c₂, T₂, d₂, hT, hm⟩ := hS.exists_step z (Or.inr hzC)
      exact ⟨c₁, T₁, d₁, c₂, T₂, d₂, step_up hT, hm⟩
    · exact ⟨r, Q, v, a₁, R, b, hnewstep, Or.inl (hDmem z hzD)⟩
  · intro X Y hXY hdXY hXne hYne
    rcases hXY with hXY | hXY
    · rcases partition_union_singleton_cases
          (fun hrA => hQ.notMem r hrQ (Or.inl (Or.inl hrA))) hXY hdXY with
        ⟨hOld, hXd⟩ | ⟨hOld, hYd⟩ | ⟨hrX, hAY⟩ | ⟨hAX, hrY⟩
      · obtain ⟨c₁, T₁, d₁, c₂, T₂, d₂, hT, hm₁, hm₂⟩ :=
          hS.exists_step_of_partition (X \ {r}) Y (Or.inl hOld)
            (Set.disjoint_of_subset_left Set.sdiff_subset hdXY) hXd hYne
        exact ⟨c₁, T₁, d₁, c₂, T₂, d₂, step_up hT, hm₁.imp And.left And.left, hm₂⟩
      · obtain ⟨c₁, T₁, d₁, c₂, T₂, d₂, hT, hm₁, hm₂⟩ :=
          hS.exists_step_of_partition X (Y \ {r}) (Or.inl hOld)
            (Set.disjoint_of_subset_right Set.sdiff_subset hdXY) hXne hYd
        exact ⟨c₁, T₁, d₁, c₂, T₂, d₂, step_up hT, hm₁, hm₂.imp And.left And.left⟩
      · exact ⟨r, Q, v, a₁, R, b, hnewstep, Or.inl hrX, Or.inl (hAY ha₁)⟩
      · exact ⟨a₁, R, b, r, Q, v, step_symm hnewstep, Or.inl (hAX ha₁), Or.inl hrY⟩
    · rcases partition_union_singleton_cases
          (fun hvB => hQ.notMem v hvQ (Or.inl (Or.inr hvB))) hXY hdXY with
        ⟨hOld, hXd⟩ | ⟨hOld, hYd⟩ | ⟨hvX, hBY⟩ | ⟨hBX, hvY⟩
      · obtain ⟨c₁, T₁, d₁, c₂, T₂, d₂, hT, hm₁, hm₂⟩ :=
          hS.exists_step_of_partition (X \ {v}) Y (Or.inr hOld)
            (Set.disjoint_of_subset_left Set.sdiff_subset hdXY) hXd hYne
        exact ⟨c₁, T₁, d₁, c₂, T₂, d₂, step_up hT, hm₁.imp And.left And.left, hm₂⟩
      · obtain ⟨c₁, T₁, d₁, c₂, T₂, d₂, hT, hm₁, hm₂⟩ :=
          hS.exists_step_of_partition X (Y \ {v}) (Or.inr hOld)
            (Set.disjoint_of_subset_right Set.sdiff_subset hdXY) hXne hYd
        exact ⟨c₁, T₁, d₁, c₂, T₂, d₂, step_up hT, hm₁, hm₂.imp And.left And.left⟩
      · exact ⟨r, Q, v, a₁, R, b, hnewstep, Or.inr hvX, Or.inr (hBY hR.right_mem)⟩
      · exact ⟨a₁, R, b, r, Q, v, step_symm hnewstep, Or.inr (hBX hR.right_mem), Or.inr hvY⟩

omit [DecidableEq V] [Fintype V] in
/-- If `a-P-b` and `r-Q-v` are separated banisters whose only end-attachments are `a-r` and `b-v`,
then `a-P-b` remains a banister for the strip enlarged by `r-Q-v`. -/
private theorem isBanister_adjoin_banister
    {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B)
    {a b r v : V} {P Q : List V}
    (hP : IsBanister G A C B a P b) (hQ : IsBanister G A C B r Q v)
    (hdisj : ∀ z ∈ P, z ∉ Q)
    (hvonly : ∀ z ∈ P, (G.Adj z v ↔ z = b))
    (haonly : ∀ z ∈ Q, (G.Adj a z ↔ z = r))
    (hnolink : ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q)) :
    IsBanister G (A ∪ {r}) (C ∪ {z : V | z ∈ interior Q}) (B ∪ {v}) a P b := by
  let D : Set V := {z : V | z ∈ interior Q}
  obtain ⟨a₁, ha₁⟩ := hS.nonempty.1
  have hab : a ≠ b := fun h =>
    hP.isRightStar.anticomplete a₁ (Or.inl ha₁) (h ▸ hP.isLeftStar.complete a₁ ha₁)
  have hrv : r ≠ v := fun h =>
    hQ.isRightStar.anticomplete a₁ (Or.inl ha₁) (h ▸ hQ.isLeftStar.complete a₁ ha₁)
  have haP : a ∈ P := mem_of_head?_eq_some hP.isPathFrom.2.1
  have hbP : b ∈ P := mem_of_getLast?_eq_some hP.isPathFrom.2.2
  have hrQ : r ∈ Q := mem_of_head?_eq_some hQ.isPathFrom.2.1
  have hvQ : v ∈ Q := mem_of_getLast?_eq_some hQ.isPathFrom.2.2
  have hbTail : b ∈ P.tail := (mem_tail_iff_of_pathFrom hP.isPathFrom).2 ⟨hbP, hab.symm⟩
  have hrDrop : r ∈ Q.dropLast := (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2 ⟨hrQ, hrv⟩
  have hDmem : ∀ z ∈ D, z ∈ Q := fun z hz => (mem_interior_iff_of_pathFrom hQ.isPathFrom).1 hz |>.1
  have hDdrop : ∀ z ∈ D, z ∈ Q.dropLast := fun z hz =>
    let hd := (mem_interior_iff_of_pathFrom hQ.isPathFrom).1 hz
    (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2 ⟨hd.1, hd.2.2⟩
  have hcross := halves_anticomplete_of_not_linked hnolink
  have hnotMemNew : ∀ z ∈ P, z ∉ (A ∪ {r}) ∪ (B ∪ {v}) ∪ (C ∪ D) := by
    rintro z hz (((hzA | hzr) | (hzB | hzv)) | (hzC | hzD))
    · exact hP.notMem z hz (Or.inl (Or.inl hzA))
    · exact hdisj z hz (hzr ▸ hrQ)
    · exact hP.notMem z hz (Or.inl (Or.inr hzB))
    · exact hdisj z hz (hzv ▸ hvQ)
    · exact hP.notMem z hz (Or.inr hzC)
    · exact hdisj z hz (hDmem z hzD)
  refine ⟨hP.isPathFrom, hnotMemNew, ⟨hnotMemNew a haP, ?_, ?_⟩, ⟨hnotMemNew b hbP, ?_, ?_⟩, ?_⟩
  · rintro z (hzA | hzr)
    · exact hP.isLeftStar.complete z hzA
    · rw [Set.mem_singleton_iff.mp hzr]
      exact (haonly r hrQ).2 rfl
  · rintro z ((hzB | hzv) | (hzC | hzD))
    · exact hP.isLeftStar.anticomplete z (Or.inl hzB)
    · rw [Set.mem_singleton_iff.mp hzv]
      exact fun hav => hrv.symm ((haonly v hvQ).1 hav)
    · exact hP.isLeftStar.anticomplete z (Or.inr hzC)
    · exact fun haz =>
        ((mem_interior_iff_of_pathFrom hQ.isPathFrom).1 hzD).2.1 ((haonly z (hDmem z hzD)).1 haz)
  · rintro z (hzB | hzv)
    · exact hP.isRightStar.complete z hzB
    · rw [Set.mem_singleton_iff.mp hzv]
      exact (hvonly b hbP).2 rfl
  · rintro z ((hzA | hzr) | (hzC | hzD))
    · exact hP.isRightStar.anticomplete z (Or.inl hzA)
    · rw [Set.mem_singleton_iff.mp hzr]
      exact hcross b hbTail r hrDrop
    · exact hP.isRightStar.anticomplete z (Or.inr hzC)
    · exact hcross b hbTail z (hDdrop z hzD)
  · intro z hz y hy
    have hzd := (mem_interior_iff_of_pathFrom hP.isPathFrom).1 hz
    have hzTail := (mem_tail_iff_of_pathFrom hP.isPathFrom).2 ⟨hzd.1, hzd.2.1⟩
    rcases hy with ((hyA | hyr) | (hyB | hyv)) | (hyC | hyD)
    · exact hP.interior_anticomplete hz (Or.inl (Or.inl hyA))
    · rw [Set.mem_singleton_iff.mp hyr]
      exact hcross z hzTail r hrDrop
    · exact hP.interior_anticomplete hz (Or.inl (Or.inr hyB))
    · rw [Set.mem_singleton_iff.mp hyv]
      exact fun hzv => hzd.2.2 ((hvonly z hzd.1).1 hzv)
    · exact hP.interior_anticomplete hz (Or.inr hyC)
    · exact hcross z hzTail y (hDdrop y hyD)

omit [DecidableEq V] [Fintype V] in
/-- If the old banister and the new rung have precisely the endpoint
attachments supplied by the parity lemma, the construction is a strict
staircase enlargement and contradicts maximality. -/
theorem attached_banister_contradicts_maximality
    {G : SimpleGraph V} {A C B : Set V}
    {a b r v : V} {P Q : List V}
    (hK : MaximalStaircase G A C B a P b)
    (hQ : IsBanister G A C B r Q v)
    (hdisj : ∀ z ∈ P, z ∉ Q)
    (hvonly : ∀ z ∈ P, (G.Adj z v ↔ z = b))
    (haonly : ∀ z ∈ Q, (G.Adj a z ↔ z = r))
    (hnolink : ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q)) : False := by
  let D : Set V := {z : V | z ∈ interior Q}
  have hSnew := stepConnected_adjoin_banister hK.1.stepConnected hQ
  have hPnew := isBanister_adjoin_banister hK.1.stepConnected hK.1.isBanister hQ
    hdisj hvonly haonly hnolink
  have hstairsNew : IsStaircase G (A ∪ {r}) (C ∪ D) (B ∪ {v}) a P b :=
    ⟨hSnew, hPnew, hK.1.three_le_length⟩
  apply hK.2
  refine ⟨A ∪ {r}, C ∪ D, B ∪ {v}, a, P, b, hstairsNew,
    Set.subset_union_left, Set.subset_union_left, Set.subset_union_left, ?_, ?_⟩
  · rintro z ((hzA | hzB) | hzC)
    · exact Or.inl (Or.inl (Or.inl hzA))
    · exact Or.inl (Or.inr (Or.inl hzB))
    · exact Or.inr (Or.inl hzC)
  · intro hsub
    exact hQ.isLeftStar.notMem (hsub (Or.inl (Or.inl (Or.inr rfl))))

end PaperLib.PerfectGraph
