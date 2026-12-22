/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.RungSuffix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar

/-!
# Two outcomes of the step prism are impossible

Let `F` be a minimal connected set outside a maximal staircase whose attachments are not local, so
`F` is a path `f₁-⋯-f_k`. Suppose `f₁` has a neighbour in `A ∪ C` but is not complete to `A`. A step
`a₁-R₁-b₁, a₂-R₂-b₂` and the banister form a prism, and the theorem on prisms gives a path `P` with
interior in `F` of one of several kinds. This file rules out two of them. If `P` joins the two
triangles, then `f₁` can be added to `A`, some `fᵢ` to `B` and the rest to `C`. If `P` joins a
triangle to a rung, the maximality and minimality give a contradiction in the same way.

## Main results

* `false_of_path_between_triangles`: a path joining the triangles
* `false_of_path_from_triangle_to_rung`: a path from a triangle to a rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Removing `u` from the side of a partition of `S ∪ {u}` containing `u` gives a partition of `S`.
-/
private theorem sdiff_singleton_union_eq {S X Y : Set V} {u : V}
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
private theorem sdiff_nonempty_or_mem_right {S X Y : Set V} {u v : V}
    (huS : u ∉ S) (hvS : v ∈ S) (hXY : X ∪ Y = S ∪ {u}) (hdXY : Disjoint X Y) (huX : u ∈ X) :
    ((X \ {u}).Nonempty ∧ (X \ {u}) ∪ Y = S) ∨ v ∈ Y := by
  by_cases hXd : (X \ {u}).Nonempty
  · exact Or.inl ⟨hXd, sdiff_singleton_union_eq huS hXY hdXY huX⟩
  · right
    rcases hXY.symm.subset (Or.inl hvS) with hvX | hvY
    · exact absurd ⟨v, hvX, fun h => huS (h ▸ hvS)⟩ hXd
    · exact hvY

/-- Adjoining an outside path as one new rung preserves step-connectedness when that path and one
old rung form a step. -/
private theorem stepConnected_adjoin_crossed_path
    (G : SimpleGraph V) (A C B : Set V)
    (hS : StepConnected G A C B)
    (r v : V) (Q : List V) (hQ : IsPathFrom G Q r v)
    (hrv : r ≠ v) (hQout : ∀ z ∈ Q, z ∉ A ∪ B ∪ C)
    (a b : V) (R : List V) (hR : IsRungOfStrip G A C B a R b)
    (hcross : ∀ q ∈ Q, ∀ y ∈ R,
      (G.Adj q y ↔ (q = r ∧ y = a) ∨ (q = v ∧ y = b))) :
    StepConnected G (A ∪ {r}) (C ∪ {z : V | z ∈ interior Q}) (B ∪ {v}) := by
  classical
  let D : Set V := {z : V | z ∈ interior Q}
  have hrQ := List.mem_of_mem_head? hQ.head?_eq
  have hvQ := List.mem_of_mem_getLast? hQ.getLast?_eq
  have hrD : r ∉ D := fun hr => ((mem_interior_iff_of_pathFrom hQ).1 hr).2.1 rfl
  have hvD : v ∉ D := fun hv => ((mem_interior_iff_of_pathFrom hQ).1 hv).2.2 rfl
  have hDmem : ∀ z ∈ D, z ∈ Q := fun z hz => ((mem_interior_iff_of_pathFrom hQ).1 hz).1
  have rung_up : ∀ {c d : V} {P : List V}, IsRungOfStrip G A C B c P d →
      IsRungOfStrip G (A ∪ {r}) (C ∪ D) (B ∪ {v}) c P d := fun hP =>
    ⟨hP.isPathFrom, Or.inl hP.left_mem, Or.inl hP.right_mem,
      fun z hz hzA => hzA.elim (hP.eq_left z hz)
        (fun hzr => absurd (IsRungOfStrip.mem_strip hP z hz) (hzr ▸ hQout r hrQ)),
      fun z hz hzB => hzB.elim (hP.eq_right z hz)
        (fun hzv => absurd (IsRungOfStrip.mem_strip hP z hz) (hzv ▸ hQout v hvQ)),
      fun z hz => Or.inl (hP.interior_mem z hz)⟩
  have step_up : ∀ {c₁ d₁ c₂ d₂ : V} {P₁ P₂ : List V}, IsStep G A C B c₁ P₁ d₁ c₂ P₂ d₂ →
      IsStep G (A ∪ {r}) (C ∪ D) (B ∪ {v}) c₁ P₁ d₁ c₂ P₂ d₂ := fun hs =>
    ⟨rung_up hs.rung₁, rung_up hs.rung₂, hs.disjoint, hs.adj_iff⟩
  have hnewrung : IsRungOfStrip G (A ∪ {r}) (C ∪ D) (B ∪ {v}) r Q v :=
    ⟨hQ, Or.inr rfl, Or.inr rfl,
      fun z hz hzA => hzA.elim (fun h => absurd (Or.inl (Or.inl h)) (hQout z hz)) id,
      fun z hz hzB => hzB.elim (fun h => absurd (Or.inl (Or.inr h)) (hQout z hz)) id,
      fun _ hz => Or.inr hz⟩
  have hnewstep : IsStep G (A ∪ {r}) (C ∪ D) (B ∪ {v}) r Q v a R b :=
    ⟨hnewrung, rung_up hR, fun z hzQ hzR => hQout z hzQ (IsRungOfStrip.mem_strip hR z hzR), hcross⟩
  refine ⟨⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩,
    ⟨⟨r, Or.inr rfl⟩, ⟨v, Or.inr rfl⟩⟩, ?_, ?_, ?_⟩
  · intro z hzA hzB
    rcases hzA with hzA | hzr <;> rcases hzB with hzB | hzv
    · exact Set.disjoint_left.mp hS.disjoint.1 hzA hzB
    · exact hQout v hvQ (hzv ▸ Or.inl (Or.inl hzA))
    · exact hQout r hrQ (hzr ▸ Or.inl (Or.inr hzB))
    · exact hrv (hzr.symm.trans hzv)
  · intro z hzA hzC
    rcases hzA with hzA | hzr <;> rcases hzC with hzC | hzD
    · exact Set.disjoint_left.mp hS.disjoint.2.1 hzA hzC
    · exact hQout z (hDmem z hzD) (Or.inl (Or.inl hzA))
    · exact hQout r hrQ (hzr ▸ Or.inr hzC)
    · exact hrD (hzr ▸ hzD)
  · intro z hzB hzC
    rcases hzB with hzB | hzv <;> rcases hzC with hzC | hzD
    · exact Set.disjoint_left.mp hS.disjoint.2.2 hzB hzC
    · exact hQout z (hDmem z hzD) (Or.inl (Or.inr hzB))
    · exact hQout v hvQ (hzv ▸ Or.inr hzC)
    · exact hvD (hzv ▸ hzD)
  · rintro z (((hzA | hzr) | (hzB | hzv)) | (hzC | hzD))
    · obtain ⟨c, P, d, hP, hzP⟩ := hS.exists_rung z (Or.inl (Or.inl hzA))
      exact ⟨c, P, d, rung_up hP, hzP⟩
    · exact ⟨r, Q, v, hnewrung, hzr ▸ hrQ⟩
    · obtain ⟨c, P, d, hP, hzP⟩ := hS.exists_rung z (Or.inl (Or.inr hzB))
      exact ⟨c, P, d, rung_up hP, hzP⟩
    · exact ⟨r, Q, v, hnewrung, hzv ▸ hvQ⟩
    · obtain ⟨c, P, d, hP, hzP⟩ := hS.exists_rung z (Or.inr hzC)
      exact ⟨c, P, d, rung_up hP, hzP⟩
    · exact ⟨r, Q, v, hnewrung, hDmem z hzD⟩
  · rintro z (((hzA | hzr) | (hzB | hzv)) | (hzC | hzD))
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm⟩ := hS.exists_step z (Or.inl (Or.inl hzA))
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm⟩
    · exact ⟨r, Q, v, a, R, b, hnewstep, Or.inl (hzr ▸ hrQ)⟩
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm⟩ := hS.exists_step z (Or.inl (Or.inr hzB))
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm⟩
    · exact ⟨r, Q, v, a, R, b, hnewstep, Or.inl (hzv ▸ hvQ)⟩
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm⟩ := hS.exists_step z (Or.inr hzC)
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm⟩
    · exact ⟨r, Q, v, a, R, b, hnewstep, Or.inl (hDmem z hzD)⟩
  · intro X Y hXY hdXY hXne hYne
    have hside : ∀ {S : Set V} {u w : V}, (S = A ∨ S = B) → u ∉ S → w ∈ S → X ∪ Y = S ∪ {u} →
        (r = u ∨ v = u) → (a = w ∨ b = w) →
        ∃ c₁ P₁ d₁ c₂ P₂ d₂, IsStep G (A ∪ {r}) (C ∪ D) (B ∪ {v}) c₁ P₁ d₁ c₂ P₂ d₂ ∧
          (c₁ ∈ X ∨ d₁ ∈ X) ∧ (c₂ ∈ Y ∨ d₂ ∈ Y) := by
      intro S u w hSB huS hwS hEq hru haw
      by_cases huX : u ∈ X
      · rcases sdiff_nonempty_or_mem_right huS hwS hEq hdXY huX with ⟨hXd, hOld⟩ | hwY
        · have hOld' := hSB.imp (fun h => hOld.trans h) (fun h => hOld.trans h)
          obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm₁, hm₂⟩ := hS.exists_step_of_partition (X \ {u}) Y
            hOld' (Set.disjoint_of_subset_left Set.sdiff_subset hdXY) hXd hYne
          exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm₁.imp (·.1) (·.1), hm₂⟩
        · exact ⟨r, Q, v, a, R, b, hnewstep,
            hru.elim (fun h => Or.inl (h ▸ huX)) (fun h => Or.inr (h ▸ huX)),
            haw.elim (fun h => Or.inl (h ▸ hwY)) (fun h => Or.inr (h ▸ hwY))⟩
      · have huY : u ∈ Y := (hEq.symm.subset (Or.inr rfl)).resolve_left huX
        rcases sdiff_nonempty_or_mem_right huS hwS (Set.union_comm Y X ▸ hEq) hdXY.symm huY with
          ⟨hYd, hOld⟩ | hwX
        · have hOld' := hSB.imp (fun h => (Set.union_comm X (Y \ {u})).trans (hOld.trans h))
            (fun h => (Set.union_comm X (Y \ {u})).trans (hOld.trans h))
          obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hm₁, hm₂⟩ := hS.exists_step_of_partition X (Y \ {u})
            hOld' (Set.disjoint_of_subset_right Set.sdiff_subset hdXY) hXne hYd
          exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hs, hm₁, hm₂.imp (·.1) (·.1)⟩
        · exact ⟨a, R, b, r, Q, v, isStep_symm hnewstep,
            haw.elim (fun h => Or.inl (h ▸ hwX)) (fun h => Or.inr (h ▸ hwX)),
            hru.elim (fun h => Or.inl (h ▸ huY)) (fun h => Or.inr (h ▸ huY))⟩
    rcases hXY with hXY | hXY
    · exact hside (Or.inl rfl) (fun h => hQout r hrQ (Or.inl (Or.inl h))) hR.left_mem hXY
        (Or.inl rfl) (Or.inl rfl)
    · exact hside (Or.inr rfl) (fun h => hQout v hvQ (Or.inl (Or.inr h))) hR.right_mem hXY
        (Or.inr rfl) (Or.inr rfl)

/-- The old banister remains a banister after adjoining a path `s-q-t` whose only edges to `R₀`
are `s-a₀` and `t-b₀`. -/
private theorem isBanister_adjoin_path
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ s t : V} {R₀ q : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hR3 : 3 ≤ pathLength R₀)
    (hq : IsPathFrom G q s t) (hst : s ≠ t)
    (hQoutside : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀)
    (hsa₀ : G.Adj s a₀) (htb₀ : G.Adj t b₀)
    (hcrossR₀ : ∀ x ∈ q, ∀ k ∈ R₀, G.Adj x k ↔ (x = s ∧ k = a₀) ∨ (x = t ∧ k = b₀)) :
    IsBanister G (A ∪ {s}) (C ∪ {z : V | z ∈ interior q}) (B ∪ {t}) a₀ R₀ b₀ := by
  let D : Set V := {z : V | z ∈ interior q}
  have hsQ := List.mem_of_mem_head? hq.head?_eq
  have htQ := List.mem_of_mem_getLast? hq.getLast?_eq
  have ha₀R₀ := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  have hb₀R₀ := List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq
  have hDmem : ∀ z ∈ D, z ∈ q := fun z hz => ((mem_interior_iff_of_pathFrom hq).1 hz).1
  have hDneS : ∀ z ∈ D, z ≠ s := fun z hz => ((mem_interior_iff_of_pathFrom hq).1 hz).2.1
  have hDneT : ∀ z ∈ D, z ≠ t := fun z hz => ((mem_interior_iff_of_pathFrom hq).1 hz).2.2
  have hQRother : ∀ x ∈ q, x ≠ s → x ≠ t → ∀ z ∈ R₀, ¬ G.Adj x z := fun x hx hxs hxt z hz hxz =>
    ((hcrossR₀ x hx z hz).1 hxz).elim (fun h => hxs h.1) (fun h => hxt h.1)
  have ha₀b₀ : a₀ ≠ b₀ := isPathFrom_ends_ne hban.isPathFrom (le_trans (by decide : 1 ≤ 3) hR3)
  have hta₀ : ¬ G.Adj a₀ t := fun hat =>
    ((hcrossR₀ t htQ a₀ ha₀R₀).1 hat.symm).elim (fun h => hst h.1.symm) (fun h => ha₀b₀ h.2)
  have hsb₀ : ¬ G.Adj b₀ s := fun hbs =>
    ((hcrossR₀ s hsQ b₀ hb₀R₀).1 hbs.symm).elim (fun h => ha₀b₀ h.2.symm) (fun h => hst h.1)
  have hnotMem : ∀ z ∈ R₀, z ∉ (A ∪ {s}) ∪ (B ∪ {t}) ∪ (C ∪ D) := by
    rintro z hz (((hzA | rfl) | (hzB | rfl)) | (hzC | hzD))
    · exact hban.notMem z hz (Or.inl (Or.inl hzA))
    · exact hQoutside z hsQ (Or.inl hz)
    · exact hban.notMem z hz (Or.inl (Or.inr hzB))
    · exact hQoutside z htQ (Or.inl hz)
    · exact hban.notMem z hz (Or.inr hzC)
    · exact hQoutside z (hDmem z hzD) (Or.inl hz)
  refine ⟨hban.isPathFrom, hnotMem, ⟨hnotMem a₀ ha₀R₀, ?_, ?_⟩, ⟨hnotMem b₀ hb₀R₀, ?_, ?_⟩, ?_⟩
  · rintro z (hzA | rfl)
    · exact hban.isLeftStar.complete z hzA
    · exact hsa₀.symm
  · rintro z ((hzB | rfl) | (hzC | hzD)) hadj
    · exact hban.isLeftStar.anticomplete z (Or.inl hzB) hadj
    · exact hta₀ hadj
    · exact hban.isLeftStar.anticomplete z (Or.inr hzC) hadj
    · exact hQRother z (hDmem z hzD) (hDneS z hzD) (hDneT z hzD) a₀ ha₀R₀ hadj.symm
  · rintro z (hzB | rfl)
    · exact hban.isRightStar.complete z hzB
    · exact htb₀.symm
  · rintro z ((hzA | rfl) | (hzC | hzD)) hadj
    · exact hban.isRightStar.anticomplete z (Or.inl hzA) hadj
    · exact hsb₀ hadj
    · exact hban.isRightStar.anticomplete z (Or.inr hzC) hadj
    · exact hQRother z (hDmem z hzD) (hDneS z hzD) (hDneT z hzD) b₀ hb₀R₀ hadj.symm
  · rintro z hz w (((hwA | rfl) | (hwB | rfl)) | (hwC | hwD)) hzw
    · exact hban.interior_anticomplete hz (Or.inl (Or.inl hwA)) hzw
    · have hzdata := (mem_interior_iff_of_pathFrom hban.isPathFrom).1 hz
      exact ((hcrossR₀ w hsQ z hzdata.1).1 hzw.symm).elim
        (fun h => hzdata.2.1 h.2) (fun h => hzdata.2.2 h.2)
    · exact hban.interior_anticomplete hz (Or.inl (Or.inr hwB)) hzw
    · have hzdata := (mem_interior_iff_of_pathFrom hban.isPathFrom).1 hz
      exact ((hcrossR₀ w htQ z hzdata.1).1 hzw.symm).elim
        (fun h => hst h.1.symm) (fun h => hzdata.2.2 h.2)
    · exact hban.interior_anticomplete hz (Or.inr hwC) hzw
    · exact hQRother w (hDmem w hwD) (hDneS w hwD) (hDneT w hwD)
        z ((mem_interior_iff_of_pathFrom hban.isPathFrom).1 hz).1 hzw.symm

/-- A path `s-q-t` outside a maximal staircase whose only edges to `R₁ ∪ R₂ ∪ R₀` are `s-a₁`,
`s-a₀`, `t-b₁`, `t-b₀` enlarges the staircase, giving a contradiction. -/
private theorem two_end_path_enlarges_staircase
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (hFoutside : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (q : List V) (s t : V) (hq : IsPathFrom G q s t)
    (hlen : 2 ≤ q.length) (hqF : ∀ x ∈ q, x ∈ F)
    (hsa₁ : G.Adj s a₁) (hsa₀ : G.Adj s a₀)
    (htb₁ : G.Adj t b₁) (htb₀ : G.Adj t b₀)
    (hcross : ∀ x ∈ q, ∀ k ∈
      ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}),
      G.Adj x k →
        (x = s ∧ (k = a₁ ∨ k = a₀)) ∨
        (x = t ∧ (k = b₁ ∨ k = b₀))) : False := by
  classical
  have hK := hMax.1
  have hban := hK.isBanister
  have hsQ := List.mem_of_mem_head? hq.head?_eq
  have hst : s ≠ t := isPathFrom_ends_ne hq (by rw [pathLength.eq_1]; omega)
  have hQoutside : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀ := fun x hx => hFoutside (hqF x hx)
  have hQstrip : ∀ x ∈ q, x ∉ A ∪ B ∪ C := fun x hx h => hQoutside x hx (Or.inr h)
  have ha₀R₁ : a₀ ∉ R₁ := fun h => hban.notMem a₀
    (List.mem_of_mem_head? hban.isPathFrom.head?_eq) (IsRungOfStrip.mem_strip hstep.rung₁ a₀ h)
  have hb₀R₁ : b₀ ∉ R₁ := fun h => hban.notMem b₀
    (List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq) (IsRungOfStrip.mem_strip
        hstep.rung₁ b₀ h)
  have ha₁R₀ : a₁ ∉ R₀ := fun h => hban.notMem a₁ h (Or.inl (Or.inl hstep.rung₁.left_mem))
  have hb₁R₀ : b₁ ∉ R₀ := fun h => hban.notMem b₁ h (Or.inl (Or.inr hstep.rung₁.right_mem))
  have hcrossR₁ : ∀ x ∈ q, ∀ k ∈ R₁, G.Adj x k ↔ (x = s ∧ k = a₁) ∨ (x = t ∧ k = b₁) := by
    intro x hx k hk
    refine ⟨fun hxk => ?_, fun h => h.elim (fun ⟨rfl, rfl⟩ => hsa₁) (fun ⟨rfl, rfl⟩ => htb₁)⟩
    rcases hcross x hx k (Or.inl (Or.inl hk)) hxk with ⟨hx', hka₁ | hka₀⟩ | ⟨hx', hkb₁ | hkb₀⟩
    · exact Or.inl ⟨hx', hka₁⟩
    · exact (ha₀R₁ (hka₀ ▸ hk)).elim
    · exact Or.inr ⟨hx', hkb₁⟩
    · exact (hb₀R₁ (hkb₀ ▸ hk)).elim
  have hcrossR₀ : ∀ x ∈ q, ∀ k ∈ R₀, G.Adj x k ↔ (x = s ∧ k = a₀) ∨ (x = t ∧ k = b₀) := by
    intro x hx k hk
    refine ⟨fun hxk => ?_, fun h => h.elim (fun ⟨rfl, rfl⟩ => hsa₀) (fun ⟨rfl, rfl⟩ => htb₀)⟩
    rcases hcross x hx k (Or.inr hk) hxk with ⟨hx', hka₁ | hka₀⟩ | ⟨hx', hkb₁ | hkb₀⟩
    · exact (ha₁R₀ (hka₁ ▸ hk)).elim
    · exact Or.inl ⟨hx', hka₀⟩
    · exact (hb₁R₀ (hkb₁ ▸ hk)).elim
    · exact Or.inr ⟨hx', hkb₀⟩
  have hSnew := stepConnected_adjoin_crossed_path G A C B hK.stepConnected s t q hq hst hQstrip
    a₁ b₁ R₁ hstep.rung₁ hcrossR₁
  have hbannew := isBanister_adjoin_path hban hK.three_le_length hq hst hQoutside hsa₀ htb₀ hcrossR₀
  refine hMax.2 ⟨A ∪ {s}, C ∪ {z : V | z ∈ interior q}, B ∪ {t}, a₀, R₀, b₀,
    ⟨hSnew, hbannew, hK.three_le_length⟩,
    Set.subset_union_left, Set.subset_union_left, Set.subset_union_left,
    (Set.ssubset_iff_of_subset ?_).2 ⟨s, Or.inl (Or.inl (Or.inr rfl)), hQstrip s hsQ⟩⟩
  rintro z ((hzA | hzB) | hzC)
  · exact Or.inl (Or.inl (Or.inl hzA))
  · exact Or.inl (Or.inr (Or.inl hzB))
  · exact Or.inr (Or.inl hzC)

/-- Let the staircase be maximal, let `a₁-R₁-b₁, a₂-R₂-b₂` be a step, and let `F` be outside the
staircase with no neighbour of `a₂`. Let the triangles of the prism be relabelled by a permutation,
possibly with the two ends exchanged. Then there is no path `q` in `F` with at least two vertices
from `p₁` to `p₂` such that `p₁` sees the first two triangle vertices `a' 0, a' 1`, `p₂` sees `b' 0,
b' 1`, and there are no other edges between `q` and the three rungs. -/
theorem false_of_path_between_triangles
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (hFoutside : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hnoa₂ : ∀ x ∈ F, ¬ G.Adj x a₂)
    (q : List V) (p₁ p₂ : V)
    (hq : IsPathFrom G q p₁ p₂) (hqF : ∀ x ∈ q, x ∈ F)
    (a' b' : Fin 3 → V) (σ : Equiv.Perm (Fin 3))
    (hab : ((a' = fun i => ![a₁, a₂, a₀] (σ i)) ∧
        (b' = fun i => ![b₁, b₂, b₀] (σ i))) ∨
      ((a' = fun i => ![b₁, b₂, b₀] (σ i)) ∧
        (b' = fun i => ![a₁, a₂, a₀] (σ i))))
    (hcase : 2 ≤ q.length ∧ G.Adj p₁ (a' 0) ∧ G.Adj p₁ (a' 1) ∧
      G.Adj p₂ (b' 0) ∧ G.Adj p₂ (b' 1) ∧
      (∀ x ∈ q, ∀ k ∈
        ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}),
        G.Adj x k →
          (x = p₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨
          (x = p₂ ∧ (k = b' 0 ∨ k = b' 1)))) : False := by
  classical
  obtain ⟨hlen, hp₁a0, hp₁a1, hp₂b0, hp₂b1, hcross⟩ := hcase
  have hp₁F : p₁ ∈ F := hqF p₁ (List.mem_of_mem_head? hq.head?_eq)
  have hp₂F : p₂ ∈ F := hqF p₂ (List.mem_of_mem_getLast? hq.getLast?_eq)
  have pair_of_avoids_one (h0 : σ 0 ≠ 1) (h1 : σ 1 ≠ 1) :
      (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) :=
    (by decide : ∀ i j : Fin 3, i ≠ j → i ≠ 1 → j ≠ 1 → (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))
      (σ 0) (σ 1) (fun he => (by decide : (0 : Fin 3) ≠ 1) (σ.injective he)) h0 h1
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hσ0 : σ 0 ≠ 1 := fun he => hnoa₂ p₁ hp₁F (by simpa [ha, he] using hp₁a0)
    have hσ1 : σ 1 ≠ 1 := fun he => hnoa₂ p₁ hp₁F (by simpa [ha, he] using hp₁a1)
    rcases pair_of_avoids_one hσ0 hσ1 with ⟨h00, h12⟩ | ⟨h02, h10⟩
    · exact two_end_path_enlarges_staircase G A C B a₀ b₀ R₀ hMax F hFoutside
        a₁ b₁ a₂ b₂ R₁ R₂ hstep q p₁ p₂ hq hlen hqF
        (by simpa [ha, h00] using hp₁a0) (by simpa [ha, h12] using hp₁a1)
        (by simpa [hb, h00] using hp₂b0) (by simpa [hb, h12] using hp₂b1)
        (fun x hx k hk hxk => by simpa [ha, hb, h00, h12] using hcross x hx k hk hxk)
    · exact two_end_path_enlarges_staircase G A C B a₀ b₀ R₀ hMax F hFoutside
        a₁ b₁ a₂ b₂ R₁ R₂ hstep q p₁ p₂ hq hlen hqF
        (by simpa [ha, h10] using hp₁a1) (by simpa [ha, h02] using hp₁a0)
        (by simpa [hb, h10] using hp₂b1) (by simpa [hb, h02] using hp₂b0)
        (fun x hx k hk hxk => by simpa [ha, hb, h02, h10, or_comm] using hcross x hx k hk hxk)
  · have hσ0 : σ 0 ≠ 1 := fun he => hnoa₂ p₂ hp₂F (by simpa [hb, he] using hp₂b0)
    have hσ1 : σ 1 ≠ 1 := fun he => hnoa₂ p₂ hp₂F (by simpa [hb, he] using hp₂b1)
    rcases pair_of_avoids_one hσ0 hσ1 with ⟨h00, h12⟩ | ⟨h02, h10⟩
    · refine two_end_path_enlarges_staircase G A C B a₀ b₀ R₀ hMax F hFoutside
        a₁ b₁ a₂ b₂ R₁ R₂ hstep q.reverse p₂ p₁ (isPathFrom_reverse hq) (by simpa)
        (fun x hx => hqF x (List.mem_reverse.mp hx))
        (by simpa [hb, h00] using hp₂b0) (by simpa [hb, h12] using hp₂b1)
        (by simpa [ha, h00] using hp₁a0) (by simpa [ha, h12] using hp₁a1) fun x hx k hk hxk => ?_
      exact (hcross x (List.mem_reverse.mp hx) k hk hxk).elim
        (fun hc => Or.inr ⟨hc.1, by simpa [ha, h00, h12] using hc.2⟩)
        (fun hc => Or.inl ⟨hc.1, by simpa [hb, h00, h12] using hc.2⟩)
    · refine two_end_path_enlarges_staircase G A C B a₀ b₀ R₀ hMax F hFoutside
        a₁ b₁ a₂ b₂ R₁ R₂ hstep q.reverse p₂ p₁ (isPathFrom_reverse hq) (by simpa)
        (fun x hx => hqF x (List.mem_reverse.mp hx))
        (by simpa [hb, h10] using hp₂b1) (by simpa [hb, h02] using hp₂b0)
        (by simpa [ha, h10] using hp₁a1) (by simpa [ha, h02] using hp₁a0) fun x hx k hk hxk => ?_
      exact (hcross x (List.mem_reverse.mp hx) k hk hxk).elim
        (fun hc => Or.inr ⟨hc.1, by simpa [ha, h02, h10, or_comm] using hc.2⟩)
        (fun hc => Or.inl ⟨hc.1, by simpa [hb, h02, h10, or_comm] using hc.2⟩)

/-- A triangle-to-rung path whose target rung is `R₁` or `R₂` contradicts maximality of the
staircase. -/
private theorem positive_missing_rung_contradicts_maximality
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (hFoutside : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (q : List V) (p₁ p₂ : V)
    (hq : IsPathFrom G q p₁ p₂) (hqF : ∀ x ∈ q, x ∈ F)
    (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (σ : Equiv.Perm (Fin 3))
    (hR' : R' = fun i => ![R₁, R₂, R₀] (σ i))
    (hab : ((a' = fun i => ![a₁, a₂, a₀] (σ i)) ∧
        (b' = fun i => ![b₁, b₂, b₀] (σ i))) ∨
      ((a' = fun i => ![b₁, b₂, b₀] (σ i)) ∧
        (b' = fun i => ![a₁, a₂, a₀] (σ i))))
    (hcase : G.Adj p₁ (a' 0) ∧ G.Adj p₁ (a' 1) ∧
      (∃ y ∈ R' 2, y ≠ a' 2 ∧ G.Adj p₂ y) ∧
      (∀ x ∈ q, ∀ k ∈
        ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}),
        k ≠ a' 2 → G.Adj x k →
          (x = p₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨
          (x = p₂ ∧ k ∈ R' 2)))
    (hj : σ 2 ≠ 2) : False := by
  classical
  obtain ⟨ha0, ha1, hy2, honly⟩ := hcase
  have hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀ := fun x hx => hFoutside (hqF x hx)
  have hperm :
      (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) :=
    (by decide : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → k ≠ 2 →
      (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
      (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 1 ∧ k = 0))
      (σ 0) (σ 1) (σ 2)
      (fun he => (by decide : (0 : Fin 3) ≠ 1) (σ.injective he))
      (fun he => (by decide : (0 : Fin 3) ≠ 2) (σ.injective he))
      (fun he => (by decide : (1 : Fin 3) ≠ 2) (σ.injective he)) hj
  rcases hab with ⟨ha, _⟩ | ⟨ha, _⟩
  · rcases hperm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact false_of_path_from_left_ends hMax (isStep_symm hstep) hq hqout
        (by simpa [ha, h1] using ha1) (by simpa [ha, h0] using ha0)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)
    · exact false_of_path_from_left_ends hMax (isStep_symm hstep) hq hqout
        (by simpa [ha, h0] using ha0) (by simpa [ha, h1] using ha1)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)
    · exact false_of_path_from_left_ends hMax hstep hq hqout
        (by simpa [ha, h1] using ha1) (by simpa [ha, h0] using ha0)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)
    · exact false_of_path_from_left_ends hMax hstep hq hqout
        (by simpa [ha, h0] using ha0) (by simpa [ha, h1] using ha1)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)
  · rcases hperm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact false_of_path_from_right_ends hMax (isStep_symm hstep) hq hqout
        (by simpa [ha, h1] using ha1) (by simpa [ha, h0] using ha0)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)
    · exact false_of_path_from_right_ends hMax (isStep_symm hstep) hq hqout
        (by simpa [ha, h0] using ha0) (by simpa [ha, h1] using ha1)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)
    · exact false_of_path_from_right_ends hMax hstep hq hqout
        (by simpa [ha, h1] using ha1) (by simpa [ha, h0] using ha0)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)
    · exact false_of_path_from_right_ends hMax hstep hq hqout
        (by simpa [ha, h0] using ha0) (by simpa [ha, h1] using ha1)
        (by simpa [ha, hR', h2] using hy2)
        (by simpa [ha, hR', h0, h1, h2, Set.union_comm, or_comm] using honly)

/-- Let the staircase be maximal, let `F` be outside it with every proper connected subset local,
let `f₁ ∈ F` have a neighbour in `R₁ \ {b₁}`, and let `F` have no neighbour of `a₂`. Then there is
no path `q` in `F` from `p₁` to `p₂` such that `p₁` sees `a' 0, a' 1`, `p₂` has a neighbour in `R' 2
\ {a' 2}`, and the other edges between `q` and the rungs go from `p₂` to `R' 2`. -/
theorem false_of_path_from_triangle_to_rung
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (hFoutside : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (hMinimal : ∀ D : Set V, D ⊂ F → ConnectedSet G D →
      LocalForStaircase A C B a₀ R₀ b₀
        (attachments G D
          (staircaseVertices A C B R₀)))
    (f₁ : V) (hf₁F : f₁ ∈ F)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hy : ∃ y ∈ R₁, y ≠ b₁ ∧ G.Adj f₁ y)
    (hnoa₂ : ∀ x ∈ F, ¬ G.Adj x a₂)
    (q : List V) (p₁ p₂ : V)
    (hq : IsPathFrom G q p₁ p₂) (hqF : ∀ x ∈ q, x ∈ F)
    (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (σ : Equiv.Perm (Fin 3))
    (hR' : R' = fun i => ![R₁, R₂, R₀] (σ i))
    (hab : ((a' = fun i => ![a₁, a₂, a₀] (σ i)) ∧
        (b' = fun i => ![b₁, b₂, b₀] (σ i))) ∨
      ((a' = fun i => ![b₁, b₂, b₀] (σ i)) ∧
        (b' = fun i => ![a₁, a₂, a₀] (σ i))))
    (hcase : G.Adj p₁ (a' 0) ∧ G.Adj p₁ (a' 1) ∧
      (∃ y ∈ R' 2, y ≠ a' 2 ∧ G.Adj p₂ y) ∧
      (∀ x ∈ q, ∀ k ∈
        ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}),
        k ≠ a' 2 → G.Adj x k →
          (x = p₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨
          (x = p₂ ∧ k ∈ R' 2))) : False := by
  classical
  by_cases hj : σ 2 = 2
  · obtain ⟨hp₁a0, hp₁a1, ⟨y, hyR', hya', hp₂y⟩, honly⟩ := hcase
    have hpair : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) :=
      (by decide : ∀ i j : Fin 3, i ≠ j → i ≠ 2 → j ≠ 2 → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
        (σ 0) (σ 1) (fun he => (by decide : (0 : Fin 3) ≠ 1) (σ.injective he))
        (fun h => (by decide : (0 : Fin 3) ≠ 2) (σ.injective (h.trans hj.symm)))
        (fun h => (by decide : (1 : Fin 3) ≠ 2) (σ.injective (h.trans hj.symm)))
    rcases hab with ⟨ha, _⟩ | ⟨ha, _⟩
    · rcases hpair with ⟨_, h11⟩ | ⟨h01, _⟩
      · exact hnoa₂ p₁ (hqF p₁ (List.mem_of_mem_head? hq.head?_eq)) (by simpa [ha, h11] using hp₁a1)
      · exact hnoa₂ p₁ (hqF p₁ (List.mem_of_mem_head? hq.head?_eq)) (by simpa [ha, h01] using hp₁a0)
    · have hyR₀ : y ∈ R₀ := by simpa [hR', hj] using hyR'
      have hyb₀ : y ≠ b₀ := by simpa [ha, hj] using hya'
      let D : Set V := {x : V | x ∈ q}
      have hDeq : D = F := by
        by_contra hne
        have hloc := hMinimal D (Set.ssubset_iff_subset_ne.2 ⟨fun x hx => hqF x hx, hne⟩)
          (connectedSet_setOf_mem_of_isPathList hq.isPathList)
        have hb₁att : b₁ ∈ attachments G D (staircaseVertices A C B R₀) :=
          ⟨Or.inr (Or.inl (Or.inr hstep.rung₁.right_mem)), p₁, List.mem_of_mem_head? hq.head?_eq,
            hpair.elim (fun ⟨h00, _⟩ => by simpa [ha, h00] using hp₁a0.symm)
              (fun ⟨_, h10⟩ => by simpa [ha, h10] using hp₁a1.symm)⟩
        have hyatt : y ∈ attachments G D (staircaseVertices A C B R₀) :=
          ⟨Or.inl hyR₀, p₂, List.mem_of_mem_getLast? hq.getLast?_eq, hp₂y.symm⟩
        rcases hloc with hloc | hloc | hloc | hloc
        · exact hMax.1.isBanister.notMem y hyR₀ (hloc hyatt)
        · exact hMax.1.isBanister.notMem b₁ (hloc hb₁att) (Or.inl (Or.inr hstep.rung₁.right_mem))
        · rcases hloc hb₁att with hb₁A | hb₁a₀
          · exact Set.disjoint_left.mp hMax.1.stepConnected.disjoint.1 hb₁A hstep.rung₁.right_mem
          · exact hMax.1.isBanister.notMem a₀
              (List.mem_of_mem_head? hMax.1.isBanister.isPathFrom.head?_eq)
              (hb₁a₀.symm ▸ Or.inl (Or.inr hstep.rung₁.right_mem))
        · rcases hloc hyatt with hyB | hyb
          · exact hMax.1.isBanister.notMem y hyR₀ (Or.inl (Or.inr hyB))
          · exact hyb₀ (Set.mem_singleton_iff.mp hyb)
      have hf₁q : f₁ ∈ q := hDeq.symm.subset hf₁F
      obtain ⟨z, hzR₁, hzb₁, hf₁z⟩ := hy
      have hzb₀ : z ≠ b₀ := fun hzb => hMax.1.isBanister.notMem b₀
        (List.mem_of_mem_getLast? hMax.1.isBanister.isPathFrom.getLast?_eq)
        (hzb.symm ▸ IsRungOfStrip.mem_strip hstep.rung₁ z hzR₁)
      have hc := honly f₁ hf₁q z (Or.inl (Or.inl hzR₁)) (by simpa [ha, hj] using hzb₀) hf₁z
      have hc' : (f₁ = p₁ ∧ (z = b₁ ∨ z = b₂)) ∨ (f₁ = p₂ ∧ z ∈ R₀) := by
        rcases hpair with ⟨h00, h11⟩ | ⟨h01, h10⟩
        · simpa [ha, hR', h00, h11, hj] using hc
        · simpa [ha, hR', h01, h10, hj, or_comm] using hc
      rcases hc' with ⟨_, hzb₁' | hzb₂⟩ | ⟨_, hzR₀⟩
      · exact hzb₁ hzb₁'
      · exact hstep.disjoint z hzR₁
          (hzb₂ ▸ List.mem_of_mem_getLast? hstep.rung₂.isPathFrom.getLast?_eq)
      · exact hMax.1.isBanister.notMem z hzR₀ (IsRungOfStrip.mem_strip hstep.rung₁ z hzR₁)
  · exact positive_missing_rung_contradicts_maximality G A C B a₀ b₀ R₀ hMax
      F hFoutside a₁ b₁ a₂ b₂ R₁ R₂ hstep q p₁ p₂ hq hqF a' b' R' σ hR' hab hcase hj

end PaperLib.PerfectGraph
