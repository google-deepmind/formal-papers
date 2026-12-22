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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrepend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Banister.AdjoinBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Banister.EndAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.OddBanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar

/-!
# A staircase attachment path with a complete first vertex

Let `G` be Berge with no appearance of `K₄` and no even prism, and take a maximal staircase. This
file treats a minimal path outside the staircase whose attachments are not local, in the case where
its first vertex is complete to `A`. It shows that one of the outcomes of the result on nonlocal
staircase attachments holds: a major vertex, a banister, or a path from a star. That result uses
this case.

## Main results

* `major_or_banister_or_star_path_of_complete_first_vertex`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

private theorem getElem_eq_of_index_eq' {W : Type*} (p : List W) {i j : ℕ}
    (hi : i < p.length) (hj : j < p.length) (hij : i = j) : p[i]'hi = p[j]'hj := by
  subst j
  rfl

private theorem isPathFrom_take_to_index {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (i : ℕ) (hi : i < p.length) :
    IsPathFrom G (p.take (i + 1)) u (p[i]'hi) := by
  refine ⟨isPathList_take hp.1 (by omega), ?_, ?_⟩
  · simpa [List.head?_take] using hp.2.1
  · have h := getLast?_slice p
        (i := 0) (j := i) (by omega) hi
    simpa using h

/-- The first vertex of `p` having a neighbour in `X`. -/
private theorem exists_min_adj_to_set
    (G : SimpleGraph V) (p : List V) (X : Set V)
    (hex : ∃ x ∈ p, ∃ y ∈ X, G.Adj x y) :
    ∃ (i : ℕ) (hi : i < p.length) (y : V), y ∈ X ∧ G.Adj (p[i]'hi) y ∧
      ∀ (j : ℕ) (hj : j < p.length), j < i → ∀ z ∈ X, ¬ G.Adj (p[j]'hj) z := by
  classical
  obtain ⟨x, hxp, y, hyX, hxy⟩ := hex
  obtain ⟨i₀, hi₀, hi₀x⟩ := List.getElem_of_mem hxp
  have hindex : ∃ i : ℕ, ∃ hi : i < p.length, ∃ y ∈ X, G.Adj (p[i]'hi) y :=
    ⟨i₀, hi₀, y, hyX, hi₀x ▸ hxy⟩
  obtain ⟨hi, y, hyX, hadj⟩ := Nat.find_spec hindex
  refine ⟨Nat.find hindex, hi, y, hyX, hadj, ?_⟩
  intro j hj hji z hzX hjz
  exact Nat.find_min hindex hji ⟨hj, z, hzX, hjz⟩

private theorem left_obstruction_nonlocal
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (D : Set V) (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hleft : ∃ x ∈ D, ∃ u ∈ A ∪ C, G.Adj x u)
    (hrung : ∃ x ∈ D, ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) :
    ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G D (staircaseVertices A C B R₀)) := by
  obtain ⟨x, hxD, u, hu, hxu⟩ := hleft
  obtain ⟨y, hyD, r, hrR, hrne, hyr⟩ := hrung
  have hban := hK.isBanister
  have huS : u ∈ A ∪ B ∪ C := hu.elim (fun h => Or.inl (Or.inl h)) Or.inr
  have huatt : u ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inr huS, x, hxD, hxu.symm⟩
  have hratt : r ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inl hrR, y, hyD, hyr.symm⟩
  rintro (hloc | hloc | hloc | hloc)
  · exact hban.notMem r hrR (hloc hratt)
  · exact hban.notMem u (hloc huatt) huS
  · rcases hloc hratt with hrA | hra
    · exact hban.notMem r hrR (Or.inl (Or.inl hrA))
    · exact hrne (Set.mem_singleton_iff.mp hra)
  · rcases hloc huatt with huB | hub
    · rcases hu with huA | huC
      · exact Set.disjoint_left.mp hK.stepConnected.disjoint.1 huA huB
      · exact Set.disjoint_left.mp hK.stepConnected.disjoint.2.2 huB huC
    · exact hban.notMem b₀
        (List.mem_of_mem_getLast? hban.isPathFrom.2.2)
        (Set.mem_singleton_iff.mp hub ▸ huS)

private theorem right_obstruction_nonlocal
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (D : Set V) (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hright : ∃ x ∈ D, ∃ u ∈ B ∪ C, G.Adj x u)
    (hrung : ∃ x ∈ D, ∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj x r) :
    ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G D (staircaseVertices A C B R₀)) := by
  obtain ⟨x, hxD, u, hu, hxu⟩ := hright
  obtain ⟨y, hyD, r, hrR, hrne, hyr⟩ := hrung
  have hban := hK.isBanister
  have huS : u ∈ A ∪ B ∪ C := hu.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have huatt : u ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inr huS, x, hxD, hxu.symm⟩
  have hratt : r ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inl hrR, y, hyD, hyr.symm⟩
  rintro (hloc | hloc | hloc | hloc)
  · exact hban.notMem r hrR (hloc hratt)
  · exact hban.notMem u (hloc huatt) huS
  · rcases hloc huatt with huA | hua
    · rcases hu with huB | huC
      · exact Set.disjoint_left.mp hK.stepConnected.disjoint.1 huA huB
      · exact Set.disjoint_left.mp hK.stepConnected.disjoint.2.1 huA huC
    · exact hban.notMem a₀ (List.mem_of_mem_head? hban.isPathFrom.2.1)
        (Set.mem_singleton_iff.mp hua ▸ huS)
  · rcases hloc hratt with hrB | hrb
    · exact hban.notMem r hrR (Or.inl (Or.inr hrB))
    · exact hrne (Set.mem_singleton_iff.mp hrb)

/-- If `v` has a neighbour `x` and a nonneighbour `y` in `B`, then some step has its first rung
ending at a neighbour of `v` and its second rung ending at a nonneighbour of `v`. The step comes
from splitting `B` into the neighbours and the nonneighbours of `v`. -/
private theorem exists_step_split_B {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {v x y : V} (hxB : x ∈ B) (hvx : G.Adj v x) (hyB : y ∈ B)
    (hvy : ¬ G.Adj v y) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ G.Adj v b₁ ∧ ¬ G.Adj v b₂ := by
  let X : Set V := {z : V | z ∈ B ∧ G.Adj v z}
  let Y : Set V := {z : V | z ∈ B ∧ ¬ G.Adj v z}
  have hXY : X ∪ Y = B := by
    ext z
    simp only [X, Y, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hdXY : Disjoint X Y := Set.disjoint_left.2 fun z hzX hzY => hzY.2 hzX.2
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hendX, hendY⟩ :=
    hS.exists_step_of_partition X Y (Or.inr hXY) hdXY ⟨x, hxB, hvx⟩ ⟨y, hyB, hvy⟩
  have hAB : ∀ a ∈ A, a ∉ B := fun a ha hb => Set.disjoint_left.mp hS.disjoint.1 ha hb
  refine ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, ?_, ?_⟩
  · rcases hendX with h | h
    · exact (hAB a₁ hstep.rung₁.left_mem h.1).elim
    · exact h.2
  · rcases hendY with h | h
    · exact (hAB a₂ hstep.rung₂.left_mem h.1).elim
    · exact h.2

private theorem prefix_prism_ends [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (p : List V) (f₁ pk : V) (hp : IsPathFrom G p f₁ pk)
    (hpOut : ∀ x ∈ p, x ∉ staircaseVertices A C B R₀)
    (i : ℕ) (hi : i < p.length)
    (hmin : ∀ (j : ℕ) (hj : j < p.length), j < i →
      ∀ z ∈ B ∪ C, ¬ G.Adj (p[j]'hj) z)
    (hnoR₀ : ∀ x ∈ p.take (i + 1), ∀ r ∈ R₀, ¬ G.Adj x r)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (y : V) (hyR₁ : y ∈ R₁) (hya₁ : y ≠ a₁)
    (hiy : G.Adj (p[i]'hi) y)
    (hAComplete : VertexComplete G f₁ A) :
    0 < i ∧ G.Adj (p[i]'hi) b₁ ∧ G.Adj (p[i]'hi) b₂ := by
  classical
  let L : List V := p.take (i + 1)
  let D : Set V := {x : V | x ∈ L}
  let KP : Set V := {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₂} ∪ {x : V | x ∈ R₀}
  have hLp : IsPathFrom G L f₁ (p[i]'hi) := by
    simpa [L] using isPathFrom_take_to_index hp i hi
  have hf₁L : f₁ ∈ L := List.mem_of_mem_head? hLp.2.1
  have hpiL : p[i]'hi ∈ L := List.mem_of_mem_getLast? hLp.2.2
  have hDconn : ConnectedSet G D := connectedSet_setOf_mem_of_isPathList hLp.1
  have hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ :=
    formPrism_of_banister_and_step hK.isBanister hstep
  have hR₁S : ∀ x ∈ R₁, x ∈ A ∪ B ∪ C := IsRungOfStrip.mem_strip hstep.rung₁
  have hR₂S : ∀ x ∈ R₂, x ∈ A ∪ B ∪ C := IsRungOfStrip.mem_strip hstep.rung₂
  have hDK : D ⊆ KPᶜ := by
    intro x hx
    rw [Set.mem_compl_iff]
    rintro ((hxR₁ | hxR₂) | hxR₀)
    · exact hpOut x (List.take_subset _ _ hx) (Or.inr (hR₁S x hxR₁))
    · exact hpOut x (List.take_subset _ _ hx) (Or.inr (hR₂S x hxR₂))
    · exact hpOut x (List.take_subset _ _ hx) (Or.inl hxR₀)
  have ha₁R₁ := List.mem_of_mem_head? hstep.rung₁.isPathFrom.2.1
  have hb₁R₁ := List.mem_of_mem_getLast? hstep.rung₁.isPathFrom.2.2
  have ha₂R₂ := List.mem_of_mem_head? hstep.rung₂.isPathFrom.2.1
  have hb₂R₂ := List.mem_of_mem_getLast? hstep.rung₂.isPathFrom.2.2
  have ha₀R₀ := List.mem_of_mem_head? hK.isBanister.isPathFrom.2.1
  have hb₀R₀ := List.mem_of_mem_getLast? hK.isBanister.isPathFrom.2.2
  have att {z x : V} (hz : z ∈ KP) (hx : x ∈ D) (hzx : G.Adj z x) :
      z ∈ attachments G D KP := ⟨hz, x, hx, hzx⟩
  have ha₁att : a₁ ∈ attachments G D KP :=
    att (Or.inl (Or.inl ha₁R₁)) hf₁L (hAComplete a₁ hstep.rung₁.left_mem).symm
  have ha₂att : a₂ ∈ attachments G D KP :=
    att (Or.inl (Or.inr ha₂R₂)) hf₁L (hAComplete a₂ hstep.rung₂.left_mem).symm
  have hyatt : y ∈ attachments G D KP := att (Or.inl (Or.inl hyR₁)) hpiL hiy.symm
  have hnonlocal : ¬ LocalForPrism ![a₁, a₂, a₀] ![b₁, b₂, b₀]
      R₁ R₂ R₀ (attachments G D KP) := by
    rintro (hloc | hloc | hloc | hloc | hloc)
    · exact hstep.disjoint a₂ (hloc ha₂att) ha₂R₂
    · exact hstep.disjoint a₁ ha₁R₁ (hloc ha₁att)
    · exact hK.isBanister.notMem a₁ (hloc ha₁att) (Or.inl (Or.inl hstep.rung₁.left_mem))
    · have hytri := hloc hyatt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hytri
      rcases hytri with hya₁' | hya₂ | hya₀
      · exact hya₁ hya₁'
      · exact hstep.disjoint y hyR₁ (hya₂ ▸ ha₂R₂)
      · exact hK.isBanister.notMem a₀ ha₀R₀ (hya₀ ▸ hR₁S y hyR₁)
    · have ha₁tri := hloc ha₁att
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha₁tri
      rcases ha₁tri with ha₁b₁ | ha₁b₂ | ha₁b₀
      · exact Set.disjoint_left.mp hK.stepConnected.disjoint.1 hstep.rung₁.left_mem (ha₁b₁ ▸
          hstep.rung₁.right_mem)
      · exact Set.disjoint_left.mp hK.stepConnected.disjoint.1 hstep.rung₁.left_mem (ha₁b₂ ▸
          hstep.rung₂.right_mem)
      · exact hK.isBanister.notMem b₀ hb₀R₀ (ha₁b₀.symm ▸ Or.inl (Or.inl hstep.rung₁.left_mem))
  have hnoThird : ∀ z ∈ attachments G D KP, z ∉ R₀ := by
    intro z hz hzR₀
    obtain ⟨-, x, hxD, hzx⟩ := hz
    exact hnoR₀ x hxD z hzR₀ hzx.symm
  have hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
    rintro ⟨n, H, K', happ, -⟩
    exact hK4 ⟨n, H, K', happ⟩
  have hmaj : IsEvenPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ →
      ∀ z ∈ D, ¬ MajorForPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] z := by
    intro hev
    exact (hNoEvenPrism ⟨![a₁, a₂, a₀], ![b₁, b₂, b₀], R₁, R₂, R₀, hev⟩).elim
  have h104 := attachments_eq_rung_ends_of_none_in_third G hG hK4'
    ![a₁, a₂, a₀] ![b₁, b₂, b₀] ![R₁, R₂, R₀] KP D hform
    (by simp [KP]) hDK hDconn hmaj hnonlocal hnoThird
  have endpoint (b : V) (hbB : b ∈ B) (hbatt : b ∈ attachments G D KP) :
      G.Adj (p[i]'hi) b := by
    obtain ⟨-, x, hxD, hbx⟩ := hbatt
    obtain ⟨j, hjtake, hjx⟩ := List.mem_take_iff_getElem.mp hxD
    have hj : j < p.length := by omega
    have hji : j ≤ i := by omega
    have hjeq : j = i := by
      by_contra hne
      exact hmin j hj (by omega) b (Or.inl hbB) (hjx ▸ hbx.symm)
    have heq : p[j]'hj = p[i]'hi := getElem_eq_of_index_eq' p hj hi hjeq
    rw [← heq, hjx]
    exact hbx.symm
  have hb₁att : b₁ ∈ attachments G D KP := by rw [h104.2]; simp
  have hb₂att : b₂ ∈ attachments G D KP := by rw [h104.2]; simp
  have hipos : 0 < i := by
    by_contra hnot
    have hi0 : i = 0 := by omega
    subst i
    obtain ⟨x, hxD, z, hzD, hxz⟩ := h104.1
    obtain ⟨j, hj, hjx⟩ := List.mem_take_iff_getElem.mp hxD
    obtain ⟨k, hk, hkz⟩ := List.mem_take_iff_getElem.mp hzD
    have hjk : j = k := by omega
    exact hxz (hjx.symm.trans (getElem_eq_of_index_eq' p (by omega) (by omega) hjk) |>.trans hkz)
  exact ⟨hipos, endpoint b₁ hstep.rung₁.right_mem hb₁att,
    endpoint b₂ hstep.rung₂.right_mem hb₂att⟩

/-- Gluing `f` to the reversed rung `a₁-R₁-b₁` gives a hole when `f₁` sees `a₁`, `fk` sees `b₁`,
and no other edges join them. The rung has odd length, so `f` has even length. -/
private theorem even_length_of_rung_hole {G : SimpleGraph V} (hG : IsBerge G) {A C B : Set V}
    {f : List V} {f₁ fk : V} (hf : IsPathFrom G f f₁ fk) (hlen : 2 ≤ f.length) (hf₁fk : f₁ ≠ fk)
    (hfOut : ∀ x ∈ f, x ∉ A ∪ B ∪ C)
    (hbeforeBC : ∀ x ∈ f, x ≠ fk → ∀ y ∈ B ∪ C, ¬ G.Adj x y)
    (htailAC : ∀ x ∈ f, x ≠ f₁ → ∀ y ∈ A ∪ C, ¬ G.Adj x y)
    {a₁ b₁ : V} {R₁ : List V} (hR₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hR₁odd : Odd (pathLength R₁)) (hR₁len : 2 ≤ R₁.length) (hf₁a₁ : G.Adj f₁ a₁)
    (hfkb₁ : G.Adj fk b₁) :
    Even f.length := by
  have hR₁S := IsRungOfStrip.mem_strip hR₁
  have hcross : ∀ x ∈ f, ∀ y ∈ R₁.reverse,
      (G.Adj x y ↔ (x = fk ∧ y = b₁) ∨ (x = f₁ ∧ y = a₁)) := by
    intro x hxf y hyrev
    have hy := List.mem_reverse.mp hyrev
    constructor
    · intro hxy
      rcases hR₁S y hy with (hyA | hyB) | hyC
      · have hxf₁ : x = f₁ := by
          by_contra hxne
          exact htailAC x hxf hxne y (Or.inl hyA) hxy
        exact Or.inr ⟨hxf₁, hR₁.eq_left y hy hyA⟩
      · have hxfk : x = fk := by
          by_contra hxne
          exact hbeforeBC x hxf hxne y (Or.inl hyB) hxy
        exact Or.inl ⟨hxfk, hR₁.eq_right y hy hyB⟩
      · by_cases hxfk : x = fk
        · exact (htailAC x hxf (hxfk ▸ hf₁fk.symm) y (Or.inr hyC) hxy).elim
        · exact (hbeforeBC x hxf hxfk y (Or.inr hyC) hxy).elim
    · rintro (hc | hc)
      · exact hc.1 ▸ hc.2 ▸ hfkb₁
      · exact hc.1 ▸ hc.2 ▸ hf₁a₁
  have hhole : IsHoleList G (f ++ R₁.reverse) :=
    glue_hole hf (isPathFrom_reverse hR₁.isPathFrom)
      (fun x hx hxR => hfOut x hx (hR₁S x (List.mem_reverse.mp hxR))) hcross (by
        rw [List.length_reverse]
        simpa using (show 4 ≤ f.length + R₁.length by omega))
  have hevenHole := hG.even_of_isHoleList hhole
  simp only [List.length_append, List.length_reverse] at hevenHole
  have hR₁even : Even R₁.length := by
    rw [length_eq_pathLength_add_one hR₁.isPathFrom.1]
    exact hR₁odd.add_odd odd_one
  exact (Nat.even_add.mp hevenHole).mpr hR₁even

/-- Gluing `f` to the path `b₀ :: R₂.reverse` gives a hole when `fk` sees `b₀` but not `b₂`, `f₁`
sees `a₂`, and no other edges join them. The rung `a₂-R₂-b₂` has odd length, so `f` has odd
length. -/
private theorem odd_length_of_right_star_hole {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {f : List V} {f₁ fk : V} (hf : IsPathFrom G f f₁ fk) (hlen : 2 ≤ f.length)
    (hf₁fk : f₁ ≠ fk) (hfOut : ∀ x ∈ f, x ∉ A ∪ B ∪ C)
    (hbeforeBC : ∀ x ∈ f, x ≠ fk → ∀ y ∈ B ∪ C, ¬ G.Adj x y)
    (htailAC : ∀ x ∈ f, x ≠ f₁ → ∀ y ∈ A ∪ C, ¬ G.Adj x y)
    {a₂ b₂ : V} {R₂ : List V} (hR₂ : IsRungOfStrip G A C B a₂ R₂ b₂)
    (hR₂odd : Odd (pathLength R₂)) (hR₂len : 2 ≤ R₂.length) (hf₁a₂ : G.Adj f₁ a₂)
    (hfkb₂ : ¬ G.Adj fk b₂) {b₀ : V} (hb₀ : IsRightStar G A C B b₀) (hb₀f : b₀ ∉ f)
    (hfkb₀ : G.Adj fk b₀) (hb₀only : ∀ x ∈ f, G.Adj x b₀ → x = fk) :
    Odd f.length := by
  have hR₂S := IsRungOfStrip.mem_strip hR₂
  have hb₀R₂ : ∀ y ∈ R₂.reverse, (G.Adj b₀ y ↔ y = b₂) := by
    intro y hyrev
    have hy := List.mem_reverse.mp hyrev
    constructor
    · intro hby
      rcases hR₂S y hy with (hyA | hyB) | hyC
      · exact (hb₀.anticomplete y (Or.inl hyA) hby).elim
      · exact hR₂.eq_right y hy hyB
      · exact (hb₀.anticomplete y (Or.inr hyC) hby).elim
    · intro hyb₂
      rw [hyb₂]
      exact hb₀.complete b₂ hR₂.right_mem
  have hb₀notR₂ : b₀ ∉ R₂ := fun h => hb₀.notMem (hR₂S b₀ h)
  have hQ : IsPathFrom G (b₀ :: R₂.reverse) b₀ a₂ :=
    isPathFrom_cons_of_unique_adj (isPathFrom_reverse hR₂.isPathFrom)
      (by simpa using hb₀notR₂) hb₀R₂
  have hdisj : ∀ x ∈ f, x ∉ b₀ :: R₂.reverse := by
    intro x hxf hxQ
    rcases List.mem_cons.mp hxQ with hxb₀ | hxR₂
    · exact hb₀f (hxb₀ ▸ hxf)
    · exact hfOut x hxf (hR₂S x (List.mem_reverse.mp hxR₂))
  have hcross : ∀ x ∈ f, ∀ y ∈ b₀ :: R₂.reverse,
      (G.Adj x y ↔ (x = fk ∧ y = b₀) ∨ (x = f₁ ∧ y = a₂)) := by
    intro x hxf y hyQ
    constructor
    · intro hxy
      rcases List.mem_cons.mp hyQ with hyb₀ | hyrev
      · exact Or.inl ⟨hb₀only x hxf (hyb₀ ▸ hxy), hyb₀⟩
      · have hy := List.mem_reverse.mp hyrev
        rcases hR₂S y hy with (hyA | hyB) | hyC
        · have hxf₁ : x = f₁ := by
            by_contra hxne
            exact htailAC x hxf hxne y (Or.inl hyA) hxy
          exact Or.inr ⟨hxf₁, hR₂.eq_left y hy hyA⟩
        · have hyb : y = b₂ := hR₂.eq_right y hy hyB
          by_cases hxfk : x = fk
          · exact (hfkb₂ (hxfk ▸ hyb ▸ hxy)).elim
          · exact (hbeforeBC x hxf hxfk y (Or.inl hyB) hxy).elim
        · by_cases hxfk : x = fk
          · exact (htailAC x hxf (hxfk ▸ hf₁fk.symm) y (Or.inr hyC) hxy).elim
          · exact (hbeforeBC x hxf hxfk y (Or.inr hyC) hxy).elim
    · rintro (hc | hc)
      · exact hc.1 ▸ hc.2 ▸ hfkb₀
      · exact hc.1 ▸ hc.2 ▸ hf₁a₂
  have hhole : IsHoleList G (f ++ (b₀ :: R₂.reverse)) :=
    glue_hole hf hQ hdisj hcross (by
      simp only [List.length_cons, List.length_reverse]
      omega)
  have hevenHole := hG.even_of_isHoleList hhole
  simp only [List.length_append, List.length_cons,
    List.length_reverse] at hevenHole
  have hR₂even : Even R₂.length := by
    rw [length_eq_pathLength_add_one hR₂.isPathFrom.1]
    exact hR₂odd.add_odd odd_one
  obtain ⟨m, hm⟩ := hevenHole
  obtain ⟨n, hn⟩ := hR₂even
  exact ⟨m - n - 1, by omega⟩

/-- In the second case the last vertex `fk` of `f` is complete to `B`. Otherwise a step splits `B`
into neighbours and nonneighbours of `fk`, and the two holes through `f` built from its rungs give
`f` both even and odd length. -/
private theorem last_vertex_BComplete
    (G : SimpleGraph V) (hG : IsBerge G)
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (f : List V) (f₁ fk : V) (hf : IsPathFrom G f f₁ fk) (hlen : 2 ≤ f.length)
    (hfOut : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀)
    (hAComplete : VertexComplete G f₁ A)
    (hbeforeBC : ∀ x ∈ f, x ≠ fk → ∀ y ∈ B ∪ C, ¬ G.Adj x y)
    (htailAC : ∀ x ∈ f, x ≠ f₁ → ∀ y ∈ A ∪ C, ¬ G.Adj x y)
    (hfkB : ∃ b ∈ B, G.Adj fk b)
    (hfkb₀ : G.Adj fk b₀)
    (hb₀only : ∀ x ∈ f, G.Adj x b₀ → x = fk) :
    VertexComplete G fk B := by
  have hban := hK.isBanister
  have hf₁fk : f₁ ≠ fk := by
    apply isPathFrom_ends_ne hf
    rw [pathLength.eq_1]
    omega
  have hfStripOut : ∀ x ∈ f, x ∉ A ∪ B ∪ C := fun x hx hxs => hfOut x hx (Or.inr hxs)
  intro b hbB
  by_contra hfkb
  obtain ⟨x, hxB, hfkx⟩ := hfkB
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hfkb₁, hfkb₂⟩ :=
    exists_step_split_B hK.stepConnected hxB hfkx hbB hfkb
  obtain ⟨hform, -, hR₁odd, hR₂odd⟩ := formPrism_odd_of_step_banister
    G A C B a₀ b₀ a₁ b₁ a₂ b₂ R₀ R₁ R₂ hK hstep hG hNoEvenPrism
  have hR₁len : 2 ≤ R₁.length := by
    simpa only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] using
      FormPrism.two_le_length (a := ![a₀, a₁, a₂]) (b := ![b₀, b₁, b₂]) (R := ![R₀, R₁, R₂])
        hform 1
  have hR₂len : 2 ≤ R₂.length := by
    simpa only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      FormPrism.two_le_length (a := ![a₀, a₁, a₂]) (b := ![b₀, b₁, b₂]) (R := ![R₀, R₁, R₂])
        hform 2
  have hb₀f : b₀ ∉ f := fun h =>
    hfOut b₀ h (Or.inl (List.mem_of_mem_getLast? hban.isPathFrom.2.2))
  have heven := even_length_of_rung_hole hG hf hlen hf₁fk hfStripOut hbeforeBC htailAC
    hstep.rung₁ hR₁odd hR₁len (hAComplete a₁ hstep.rung₁.left_mem) hfkb₁
  have hodd := odd_length_of_right_star_hole hG hf hlen hf₁fk hfStripOut hbeforeBC htailAC
    hstep.rung₂ hR₂odd hR₂len (hAComplete a₂ hstep.rung₂.left_mem) hfkb₂ hban.isRightStar hb₀f
    hfkb₀ hb₀only
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- Let `f[i]` be the first vertex of `f` with a neighbour `y` in `B ∪ C`, and suppose no vertex of
`f` up to `f[i]` has a neighbour on `R₀`. Then `0 < i` and `f[i]` is complete to `B`. Both follow
from the prism formed by `R₀` and a step through `y`; a nonneighbour of `f[i]` in `B` would give a
second such step that `f[i]` does not see at both ends. -/
private theorem vertexComplete_B_of_prefix [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (f : List V) (f₁ fk : V) (hPath : IsPathFrom G f f₁ fk)
    (hfOut : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀)
    (hAComplete : VertexComplete G f₁ A)
    (i : ℕ) (hi : i < f.length) (y : V) (hyBC : y ∈ B ∪ C) (hfiy : G.Adj (f[i]'hi) y)
    (hmin : ∀ (j : ℕ) (hj : j < f.length), j < i → ∀ z ∈ B ∪ C, ¬ G.Adj (f[j]'hj) z)
    (hnoR₀ : ∀ x ∈ f.take (i + 1), ∀ r ∈ R₀, ¬ G.Adj x r) :
    0 < i ∧ VertexComplete G (f[i]'hi) B := by
  have hS := hK.stepConnected
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hyR₁⟩ : ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V)
      (R₂ : List V) (b₂ : V), IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ y ∈ R₁ := by
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hy⟩ :=
      hS.exists_step y (hyBC.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    rcases hy with hy | hy
    · exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hy⟩
    · exact ⟨a₂, R₂, b₂, a₁, R₁, b₁, isStep_symm hstep, hy⟩
  have hya₁ : y ≠ a₁ := by
    intro hya
    rcases hyBC with hyB | hyC
    · exact Set.disjoint_left.mp hS.disjoint.1 hstep.rung₁.left_mem (hya ▸ hyB)
    · exact Set.disjoint_left.mp hS.disjoint.2.1 hstep.rung₁.left_mem (hya ▸ hyC)
  obtain ⟨hipos, hfib₁, -⟩ := prefix_prism_ends G hG hK4 hNoEvenPrism A C B a₀ b₀ R₀ hK f f₁ fk
    hPath hfOut i hi hmin hnoR₀ a₁ b₁ a₂ b₂ R₁ R₂ hstep y hyR₁ hya₁ hfiy hAComplete
  refine ⟨hipos, fun b hbB => ?_⟩
  by_contra hfib
  obtain ⟨c₁, Q₁, d₁, c₂, Q₂, d₂, hst, hfid₁, hfid₂⟩ :=
    exists_step_split_B hS hstep.rung₁.right_mem hfib₁ hbB hfib
  have hc₁d₁ : c₁ ≠ d₁ := fun h =>
    Set.disjoint_left.mp hS.disjoint.1 hst.rung₁.left_mem (h ▸ hst.rung₁.right_mem)
  have hends := prefix_prism_ends G hG hK4 hNoEvenPrism A C B a₀ b₀ R₀ hK f f₁ fk hPath hfOut i
    hi hmin hnoR₀ c₁ d₁ c₂ d₂ Q₁ Q₂ hst d₁ (List.mem_of_mem_getLast? hst.rung₁.isPathFrom.2.2)
    hc₁d₁.symm hfid₁ hAComplete
  exact hfid₂ hends.2.2

/-- The first case: `f[i]` is the first vertex of `f` with a neighbour in `B ∪ C`, and no vertex of
`f` up to `f[i]` has a neighbour on `R₀`. Then `f₁-⋯-f[i]` is a banister. -/
private theorem isBanister_take [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (f : List V) (f₁ fk : V) (hPath : IsPathFrom G f f₁ fk)
    (hfOut : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀)
    (hLeftUnique : ∀ x ∈ f, (∃ u ∈ A ∪ C, G.Adj x u) → x = f₁)
    (hAComplete : VertexComplete G f₁ A)
    (i : ℕ) (hi : i < f.length) (y : V) (hyBC : y ∈ B ∪ C) (hfiy : G.Adj (f[i]'hi) y)
    (hmin : ∀ (j : ℕ) (hj : j < f.length), j < i → ∀ z ∈ B ∪ C, ¬ G.Adj (f[j]'hj) z)
    (hnoR₀ : ∀ x ∈ f.take (i + 1), ∀ r ∈ R₀, ¬ G.Adj x r) :
    IsBanister G A C B f₁ (f.take (i + 1)) (f[i]'hi) := by
  obtain ⟨hipos, hfiB⟩ := vertexComplete_B_of_prefix G hG hK4 hNoEvenPrism A C B a₀ b₀ R₀ hK f
    f₁ fk hPath hfOut hAComplete i hi y hyBC hfiy hmin hnoR₀
  have hLpath : IsPathFrom G (f.take (i + 1)) f₁ (f[i]'hi) := isPathFrom_take_to_index hPath i hi
  have hLmem : ∀ x ∈ f.take (i + 1), x ∈ f := fun x hx => List.take_subset _ _ hx
  have hfStripOut : ∀ x ∈ f, x ∉ A ∪ B ∪ C := fun x hx hxs => hfOut x hx (Or.inr hxs)
  have hzero : f[0]'(by omega) = f₁ := getElem_zero_of_head? hPath.2.1 (by omega)
  have hfinef₁ : f[i]'hi ≠ f₁ := by
    rw [← hzero]
    exact path_ne_of_ne_index hPath.1 hi (by omega) (by omega)
  refine ⟨hLpath, fun x hx => hfStripOut x (hLmem x hx),
    ⟨hfStripOut f₁ (List.mem_of_mem_head? hPath.2.1), hAComplete, ?_⟩,
    ⟨hfStripOut _ (List.getElem_mem hi), hfiB, ?_⟩, ?_⟩
  · intro z hz hf₁z
    exact hmin 0 (by omega) hipos z hz (hzero ▸ hf₁z)
  · intro z hz hfiz
    exact hfinef₁ (hLeftUnique _ (List.getElem_mem hi) ⟨z, hz, hfiz⟩)
  · intro x hx z hz hxz
    obtain ⟨hxL, hxf₁, hxfi⟩ := (mem_interior_iff_of_pathFrom hLpath).1 hx
    rcases hz with (hzA | hzB) | hzC
    · exact hxf₁ (hLeftUnique x (hLmem x hxL) ⟨z, Or.inl hzA, hxz⟩)
    · obtain ⟨j, hjtake, hjx⟩ := List.mem_take_iff_getElem.mp hxL
      have hj : j < f.length := by omega
      have hji : j < i := by
        by_contra hn
        exact hxfi (hjx.symm.trans (getElem_eq_of_index_eq' f hj hi (by omega)))
      exact hmin j hj hji z (Or.inl hzB) (hjx ▸ hxz)
    · exact hxf₁ (hLeftUnique x (hLmem x hxL) ⟨z, Or.inr hzC, hxz⟩)

/-- In the second case some vertex of `f` up to `f[i]` has a neighbour `r₀` on `R₀`, where `f[i]`
is the first vertex of `f` with a neighbour `y` in `B ∪ C`. Then `f[i]` is the last vertex of `f`:
otherwise `f₁-⋯-f[i]` is a proper connected subset of `F` with nonlocal attachments. -/
private theorem index_eq_of_prefix_rung_adj
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V) (hFvertices : F = {v : V | v ∈ f})
    (hPath : IsPathFrom G f f₁ fk)
    (hFminimal : ∀ D : Set V, D ⊂ F → ConnectedSet G D →
      LocalForStaircase A C B a₀ R₀ b₀ (attachments G D (staircaseVertices A C B R₀)))
    (hAComplete : VertexComplete G f₁ A)
    (i : ℕ) (hi : i < f.length) (y : V) (hyBC : y ∈ B ∪ C) (hfiy : G.Adj (f[i]'hi) y)
    {x₀ r₀ : V} (hx₀ : x₀ ∈ f.take (i + 1)) (hr₀ : r₀ ∈ R₀) (hx₀r₀ : G.Adj x₀ r₀) :
    i = f.length - 1 := by
  have hLpath : IsPathFrom G (f.take (i + 1)) f₁ (f[i]'hi) := isPathFrom_take_to_index hPath i hi
  have ha₀b₀ : a₀ ≠ b₀ := by
    apply isPathFrom_ends_ne hK.isBanister.isPathFrom
    exact le_trans (by decide : 1 ≤ 3) hK.three_le_length
  by_contra hine
  let D : Set V := {x : V | x ∈ f.take (i + 1)}
  have hfkF : fk ∈ F := by rw [hFvertices]; exact List.mem_of_mem_getLast? hPath.2.2
  have hfknotD : fk ∉ D := by
    intro hfkD
    obtain ⟨j, hjtake, hjfk⟩ := List.mem_take_iff_getElem.mp hfkD
    have hj : j < f.length := by omega
    have hlast : f[f.length - 1]'(by omega) = fk := getElem_last_of_getLast? hPath.2.2 (by omega)
    have heq : j = f.length - 1 := hPath.nodup.getElem_inj_iff.mp (hjfk.trans hlast.symm)
    omega
  have hDsub : D ⊆ F := fun x hx => by rw [hFvertices]; exact List.take_subset _ _ hx
  have hDlocal := hFminimal D ⟨hDsub, fun hFD => hfknotD (hFD hfkF)⟩
    (connectedSet_setOf_mem_of_isPathList hLpath.1)
  by_cases hrb : r₀ = b₀
  · obtain ⟨a, haA⟩ := hK.stepConnected.nonempty.1
    exact left_obstruction_nonlocal G A C B a₀ b₀ R₀ D hK
      ⟨f₁, List.mem_of_mem_head? hLpath.2.1, a, Or.inl haA, hAComplete a haA⟩
      ⟨x₀, hx₀, r₀, hr₀, hrb ▸ ha₀b₀.symm, hx₀r₀⟩ hDlocal
  · exact right_obstruction_nonlocal G A C B a₀ b₀ R₀ D hK
      ⟨f[i]'hi, List.mem_of_mem_getLast? hLpath.2.2, y, hyBC, hfiy⟩
      ⟨x₀, hx₀, r₀, hr₀, hrb, hx₀r₀⟩ hDlocal

/-- A banister `f₁-f-fk` outside a maximal staircase contradicts maximality when its last vertex
has `b₀` as its only neighbour on `R₀` and is the only vertex of `f` with a neighbour on `R₀` other
than `a₀`. -/
private theorem false_of_attached_banister
    (G : SimpleGraph V) (hG : IsBerge G)
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hMaximal : MaximalStaircase G A C B a₀ R₀ b₀)
    (f : List V) (f₁ fk : V) (hbanF : IsBanister G A C B f₁ f fk)
    (hfOut : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀)
    (hvonly : ∀ z ∈ R₀, (G.Adj z fk ↔ z = b₀))
    (hRungUnique : ∀ x ∈ f, (∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) → x = fk) :
    False := by
  have hK := hMaximal.1
  have hban := hK.isBanister
  have ha₀b₀ : a₀ ≠ b₀ := by
    apply isPathFrom_ends_ne hban.isPathFrom
    exact le_trans (by decide : 1 ≤ 3) hK.three_le_length
  have hdisjR₀f : ∀ z ∈ R₀, z ∉ f := fun z hzR hzf => hfOut z hzf (Or.inl hzR)
  have hnot_a₀fk : ¬ G.Adj a₀ fk := fun h =>
    ha₀b₀ ((hvonly a₀ (List.mem_of_mem_head? hban.isPathFrom.2.1)).1 h)
  have hnolink : ¬ (({z : V | z ∈ R₀.tail} ∩ {z : V | z ∈ f.dropLast}).Nonempty ∨
      ∃ p ∈ R₀.tail, ∃ q ∈ f.dropLast, G.Adj p q) := by
    rintro (⟨z, hzR, hzf⟩ | ⟨p, hpR, q, hqf, hpq⟩)
    · exact hdisjR₀f z ((mem_tail_iff_of_pathFrom hban.isPathFrom).1 hzR).1
        ((mem_dropLast_iff_of_pathFrom hbanF.isPathFrom).1 hzf).1
    · obtain ⟨hpR₀, hpa₀⟩ := (mem_tail_iff_of_pathFrom hban.isPathFrom).1 hpR
      obtain ⟨hqf', hqfk⟩ := (mem_dropLast_iff_of_pathFrom hbanF.isPathFrom).1 hqf
      exact hqfk (hRungUnique q hqf' ⟨p, hpR₀, hpa₀, hpq.symm⟩)
  have haonly : ∀ z ∈ f, (G.Adj a₀ z ↔ z = f₁) := left_end_sees_exactly_left_end
    hG hNoEvenPrism hK.stepConnected hban hbanF hnot_a₀fk hvonly hnolink hdisjR₀f
  exact attached_banister_contradicts_maximality hMaximal hbanF hdisjR₀f hvonly haonly hnolink

/-- The second case, once `fk` is known to be the first vertex of `f` with a neighbour `y` in
`B ∪ C`: this is impossible. The tail of `f` is a proper connected subset of `F`, so its
attachments are local. Hence `fk` sees `b₀` and no other vertex of `R₀`, and no vertex after `f₁`
sees `A ∪ C`. Then `fk` is complete to `B`, so `f` is a banister, which contradicts maximality. -/
private theorem false_of_last_vertex_attached
    (G : SimpleGraph V) (hG : IsBerge G)
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hMaximal : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V) (hFvertices : F = {v : V | v ∈ f})
    (hPath : IsPathFrom G f f₁ fk) (hLength : 2 ≤ f.length)
    (hfOut : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀)
    (hFminimal : ∀ D : Set V, D ⊂ F → ConnectedSet G D →
      LocalForStaircase A C B a₀ R₀ b₀ (attachments G D (staircaseVertices A C B R₀)))
    (hRungAttach : ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj fk r)
    (hRungUnique : ∀ x ∈ f, (∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) → x = fk)
    (hAComplete : VertexComplete G f₁ A)
    (y : V) (hyBC : y ∈ B ∪ C) (hfky : G.Adj fk y)
    (hbeforeBC : ∀ x ∈ f, x ≠ fk → ∀ z ∈ B ∪ C, ¬ G.Adj x z) :
    False := by
  have hK := hMaximal.1
  have hban := hK.isBanister
  have ha₀b₀ : a₀ ≠ b₀ := by
    apply isPathFrom_ends_ne hban.isPathFrom
    exact le_trans (by decide : 1 ≤ 3) hK.three_le_length
  have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hPath.2.1
  have hfkmem : fk ∈ f := List.mem_of_mem_getLast? hPath.2.2
  have hf₁fk : f₁ ≠ fk := by
    apply isPathFrom_ends_ne hPath
    rw [pathLength.eq_1]
    omega
  have hb₀R₀ : b₀ ∈ R₀ := List.mem_of_mem_getLast? hban.isPathFrom.2.2
  have hfStripOut : ∀ x ∈ f, x ∉ A ∪ B ∪ C := fun x hx hxs => hfOut x hx (Or.inr hxs)
  have hmemTail : ∀ z : V, z ∈ f.tail ↔ z ∈ f ∧ z ≠ f₁ := by
    intro z
    rcases f with _ | ⟨c, t⟩
    · simp at hLength
    · have hc : c = f₁ := by simpa using hPath.2.1
      have hn : f₁ ∉ t := by
        have := (List.nodup_cons.mp hPath.nodup).1
        simpa [hc] using this
      simp only [List.tail_cons, List.mem_cons]
      constructor
      · intro hzt
        exact ⟨Or.inr hzt, fun hzf₁ => hn (hzf₁ ▸ hzt)⟩
      · rintro ⟨hz | hz, hne⟩
        · exact (hne (hz.trans hc)).elim
        · exact hz
  let T : Set V := {z : V | z ∈ f.tail}
  have hTlocal : LocalForStaircase A C B a₀ R₀ b₀
      (attachments G T (staircaseVertices A C B R₀)) := by
    refine hFminimal T ⟨fun z hz => ?_, fun hFT => ?_⟩ ?_
    · rw [hFvertices]
      exact ((hmemTail z).1 hz).1
    · exact ((hmemTail f₁).1 (hFT (by rw [hFvertices]; exact hf₁mem))).2 rfl
    · apply connectedSet_setOf_mem_of_isPathList
      simpa [List.drop_one] using isPathList_drop hPath.1 (k := 1) (by omega)
  have hfkT : fk ∈ T := (hmemTail fk).2 ⟨hfkmem, hf₁fk.symm⟩
  have htailNoR : ∀ x ∈ f, x ≠ f₁ → ∀ r ∈ R₀, r ≠ b₀ → ¬ G.Adj x r := by
    intro x hxf hxf₁ r hrR hrb hxr
    exact right_obstruction_nonlocal G A C B a₀ b₀ R₀ T hK ⟨fk, hfkT, y, hyBC, hfky⟩
      ⟨x, (hmemTail x).2 ⟨hxf, hxf₁⟩, r, hrR, hrb, hxr⟩ hTlocal
  have hfkb₀ : G.Adj fk b₀ := by
    obtain ⟨r, hrR, -, hfkr⟩ := hRungAttach
    by_cases hrb : r = b₀
    · exact hrb ▸ hfkr
    · exact (htailNoR fk hfkmem hf₁fk.symm r hrR hrb hfkr).elim
  have htailAC : ∀ x ∈ f, x ≠ f₁ → ∀ z ∈ A ∪ C, ¬ G.Adj x z := by
    intro x hxf hxf₁ z hz hxz
    exact left_obstruction_nonlocal G A C B a₀ b₀ R₀ T hK
      ⟨x, (hmemTail x).2 ⟨hxf, hxf₁⟩, z, hz, hxz⟩ ⟨fk, hfkT, b₀, hb₀R₀, ha₀b₀.symm, hfkb₀⟩
      hTlocal
  have hyB : y ∈ B := hyBC.resolve_right fun hyC =>
    htailAC fk hfkmem hf₁fk.symm y (Or.inr hyC) hfky
  have hfkB : VertexComplete G fk B := last_vertex_BComplete G hG hNoEvenPrism A C B a₀ b₀ R₀ hK
    f f₁ fk hPath hLength hfOut hAComplete hbeforeBC htailAC ⟨y, hyB, hfky⟩ hfkb₀
    (fun x hxf hxb => hRungUnique x hxf ⟨b₀, hb₀R₀, ha₀b₀.symm, hxb⟩)
  have hbanF : IsBanister G A C B f₁ f fk := by
    refine ⟨hPath, hfStripOut, ⟨hfStripOut f₁ hf₁mem, hAComplete, hbeforeBC f₁ hf₁mem hf₁fk⟩,
      ⟨hfStripOut fk hfkmem, hfkB, htailAC fk hfkmem hf₁fk.symm⟩, ?_⟩
    intro x hx z hz hxz
    obtain ⟨hxf, hxf₁, hxfk⟩ := (mem_interior_iff_of_pathFrom hPath).1 hx
    rcases hz with (hzA | hzB) | hzC
    · exact htailAC x hxf hxf₁ z (Or.inl hzA) hxz
    · exact hbeforeBC x hxf hxfk z (Or.inl hzB) hxz
    · exact htailAC x hxf hxf₁ z (Or.inr hzC) hxz
  have hvonly : ∀ z ∈ R₀, (G.Adj z fk ↔ z = b₀) := by
    intro z hzR
    refine ⟨fun hzk => ?_, fun hz => hz ▸ hfkb₀.symm⟩
    by_contra hzb
    exact htailNoR fk hfkmem hf₁fk.symm z hzR hzb hzk.symm
  exact false_of_attached_banister G hG hNoEvenPrism A C B a₀ b₀ R₀ hMaximal f f₁ fk hbanF hfOut
    hvonly hRungUnique

/-- Let `f` be a path inside a set `F` outside a maximal staircase. Suppose its first vertex `f₁`
is the only vertex of `F` with a neighbour in `A ∪ C`, and `f₁` is `A`-complete. Suppose also its
last vertex is the only vertex of `F` with a neighbour in the rung `R₀` other than `a₀`. Then one
of three things holds. Some vertex of the original set is major for the staircase. Or the original
set contains a banister anticomplete to `R₀`. Or it contains a path from a left or right star to a
vertex with a neighbour in `R₀`, whose other vertices miss `A ∪ B ∪ C`. -/
theorem major_or_banister_or_star_path_of_complete_first_vertex
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (F_orig F : Set V) (f : List V) (f₁ fk : V)
    (hBerge : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (hMaximal : MaximalStaircase G A C B a₀ R₀ b₀)
    (hFsub : F ⊆ F_orig)
    (hFoutside : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (hFminimal : ∀ D : Set V, D ⊂ F → ConnectedSet G D →
      LocalForStaircase A C B a₀ R₀ b₀
        (attachments G D (staircaseVertices A C B R₀)))
    (hFvertices : F = {v : V | v ∈ f})
    (hPath : IsPathFrom G f f₁ fk)
    (hLength : 2 ≤ f.length)
    (hLeftUnique : ∀ x ∈ F, (∃ u ∈ A ∪ C, G.Adj x u) → x = f₁)
    (hRungAttach : ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj fk r)
    (hRungUnique : ∀ x ∈ F, (∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) → x = fk)
    (hAComplete : VertexComplete G f₁ A) :
    (∃ w ∈ F_orig, MajorForStaircase G A C B R₀ w) ∨
    (∃ (u v : V) (R : List V),
      (∀ w ∈ R, w ∈ F_orig) ∧
      IsBanister G A C B u R v ∧
      G.IsAntiCompleteBetween {w : V | w ∈ R} {w : V | w ∈ R₀}) ∨
    (∃ (u v : V) (R : List V),
      (∀ w ∈ R, w ∈ F_orig) ∧
      IsPathFrom G R u v ∧
      ((IsLeftStar G A C B u ∧
          (∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)) ∨
        (IsRightStar G A C B u ∧
          (∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)))) := by
  classical
  have hK : IsStaircase G A C B a₀ R₀ b₀ := hMaximal.1
  have hmemF : ∀ x ∈ f, x ∈ F := fun x hx => by rw [hFvertices]; exact hx
  have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hPath.2.1
  have hfOut : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀ := fun x hx => hFoutside (hmemF x hx)
  have hfStripOut : ∀ x ∈ f, x ∉ A ∪ B ∪ C := fun x hx hxs => hfOut x hx (Or.inr hxs)
  have hLeftUnique' : ∀ x ∈ f, (∃ u ∈ A ∪ C, G.Adj x u) → x = f₁ :=
    fun x hx => hLeftUnique x (hmemF x hx)
  by_cases hBC : ∃ x ∈ f, ∃ y ∈ B ∪ C, G.Adj x y
  · obtain ⟨i, hi, y, hyBC, hfiy, hmin⟩ := exists_min_adj_to_set G f (B ∪ C) hBC
    by_cases hnoR₀ : ∀ x ∈ f.take (i + 1), ∀ r ∈ R₀, ¬ G.Adj x r
    · refine Or.inr (Or.inl ⟨f₁, f[i]'hi, f.take (i + 1),
        fun x hx => hFsub (hmemF x (List.take_subset _ _ hx)), ?_, hnoR₀⟩)
      exact isBanister_take G hBerge hK4 hNoEvenPrism A C B a₀ b₀ R₀ hK f f₁ fk hPath hfOut
        hLeftUnique' hAComplete i hi y hyBC hfiy hmin hnoR₀
    · push Not at hnoR₀
      obtain ⟨x₀, hx₀, r₀, hr₀, hx₀r₀⟩ := hnoR₀
      have hilast : i = f.length - 1 := index_eq_of_prefix_rung_adj G A C B a₀ b₀ R₀ hK F f f₁
        fk hFvertices hPath hFminimal hAComplete i hi y hyBC hfiy hx₀ hr₀ hx₀r₀
      have hfi : f[i]'hi = fk := (getElem_eq_of_index_eq' f hi (by omega) hilast).trans
        (getElem_last_of_getLast? hPath.2.2 (by omega))
      refine (false_of_last_vertex_attached G hBerge hNoEvenPrism A C B a₀ b₀ R₀ hMaximal F f f₁
        fk hFvertices hPath hLength hfOut hFminimal hRungAttach
        (fun x hx => hRungUnique x (hmemF x hx)) hAComplete y hyBC (hfi ▸ hfiy) ?_).elim
      intro x hx hxfk z hz hxz
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
      have hji : j < i := by
        by_contra hn
        exact hxfk ((hjx.symm.trans (getElem_eq_of_index_eq' f hj hi (by omega))).trans hfi)
      exact hmin j hj hji z hz (hjx ▸ hxz)
  · push Not at hBC
    refine Or.inr (Or.inr ⟨f₁, fk, f, fun x hx => hFsub (hmemF x hx), hPath, Or.inl
      ⟨⟨hfStripOut f₁ hf₁mem, hAComplete, fun y hy => hBC f₁ hf₁mem y hy⟩, hRungAttach, ?_⟩⟩)
    intro x hx y hy hxy
    rcases hy with (hyA | hyB) | hyC
    · exact hx.2 (hLeftUnique' x hx.1 ⟨y, Or.inl hyA, hxy⟩)
    · exact hBC x hx.1 y (Or.inl hyB) hxy
    · exact hx.2 (hLeftUnique' x hx.1 ⟨y, Or.inr hyC, hxy⟩)

end PaperLib.PerfectGraph
