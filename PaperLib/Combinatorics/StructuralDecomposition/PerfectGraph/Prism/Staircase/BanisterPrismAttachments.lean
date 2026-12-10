/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.OddBanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The prism of a step and the banister

A step `a₁-R₁-b₁, a₂-R₂-b₂` of a staircase, together with the banister `a₀-R₀-b₀`, forms a prism.
This file shows two facts used before the theorem on prisms is applied. A set `F` with a neighbour
of `R₁ \ {b₁}` and a neighbour of `R₀ \ {a₀}` has nonlocal attachments to the prism. A vertex major
for this prism is major for the staircase, since otherwise an odd hole appears.

## Main results

* `not_localForPrism_of_step`: nonlocal attachments
* `majorForStaircase_of_majorForPrism`: major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A vertex with at least two neighbours in `{x, y, z}` is adjacent to `x` or `y`. -/
private theorem adj_one_other_of_saturated
    [Finite V]
    {G : SimpleGraph V} {v x y z : V}
    (hsat : 2 ≤ (({x, y, z} : Set V) ∩ G.neighborSet v).ncard) :
    G.Adj v x ∨ G.Adj v y := by
  have := Fintype.ofFinite V
  classical
  have hcard : 1 < (({x, y, z} : Set V) ∩ G.neighborSet v).ncard := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    (Set.one_lt_ncard (Set.toFinite (({x, y, z} : Set V) ∩ G.neighborSet v))).mp hcard
  have hpT : p = x ∨ p = y ∨ p = z := by simpa using hp.1
  have hqT : q = x ∨ q = y ∨ q = z := by simpa using hq.1
  have hpA : G.Adj v p := hp.2
  have hqA : G.Adj v q := hq.2
  by_contra h
  push Not at h
  have hpz : p = z := by
    rcases hpT with rfl | rfl | rfl
    · exact (h.1 hpA).elim
    · exact (h.2 hpA).elim
    · rfl
  have hqz : q = z := by
    rcases hqT with rfl | rfl | rfl
    · exact (h.1 hqA).elim
    · exact (h.2 hqA).elim
    · rfl
  exact hpq (hpz.trans hqz.symm)

/-- A vertex with at least two neighbours in `{x, y, z}` that misses `z` sees both `x` and `y`. -/
private theorem adj_other_two_of_saturated
    [Finite V]
    {G : SimpleGraph V} {v x y z : V}
    (hsat : 2 ≤ (({x, y, z} : Set V) ∩ G.neighborSet v).ncard)
    (hvz : ¬ G.Adj v z) :
    G.Adj v x ∧ G.Adj v y := by
  have := Fintype.ofFinite V
  classical
  have hcard : 1 < (({x, y, z} : Set V) ∩ G.neighborSet v).ncard := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    (Set.one_lt_ncard (Set.toFinite (({x, y, z} : Set V) ∩ G.neighborSet v))).mp hcard
  have hpT : p = x ∨ p = y ∨ p = z := by simpa using hp.1
  have hqT : q = x ∨ q = y ∨ q = z := by simpa using hq.1
  have hpA : G.Adj v p := hp.2
  have hqA : G.Adj v q := hq.2
  constructor
  · by_contra hvx
    have hpy : p = y := by
      rcases hpT with rfl | rfl | rfl
      · exact (hvx hpA).elim
      · rfl
      · exact (hvz hpA).elim
    have hqy : q = y := by
      rcases hqT with rfl | rfl | rfl
      · exact (hvx hqA).elim
      · rfl
      · exact (hvz hqA).elim
    exact hpq (hpy.trans hqy.symm)
  · by_contra hvy
    have hpx : p = x := by
      rcases hpT with rfl | rfl | rfl
      · rfl
      · exact (hvy hpA).elim
      · exact (hvz hpA).elim
    have hqx : q = x := by
      rcases hqT with rfl | rfl | rfl
      · rfl
      · exact (hvy hqA).elim
      · exact (hvz hqA).elim
    exact hpq (hpx.trans hqx.symm)

/-- Let `F` be outside a staircase, let `a₁-R₁-b₁, a₂-R₂-b₂` be a step, and suppose some `f₁ ∈ F`
has a neighbour in `R₁ \ {b₁}` and some `f_k ∈ F` has a neighbour in `R₀ \ {a₀}`. Then `F` is
disjoint from the prism formed by `R₁`, `R₂` and `R₀`, and its attachments are not local for that
prism. -/
theorem not_localForPrism_of_step
    [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (F : Set V) (f₁ fk : V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hFoutside : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hy : ∃ y ∈ R₁, y ≠ b₁ ∧ G.Adj f₁ y)
    (hf₁F : f₁ ∈ F)
    (hr : ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj fk r)
    (hfkF : fk ∈ F) :
    let Kp : Set V :=
      {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}
    F ⊆ Kpᶜ ∧
      ¬ LocalForPrism ![a₁, a₂, a₀] ![b₁, b₂, b₀]
        R₁ R₂ R₀ (attachments G F Kp) := by
  have := Fintype.ofFinite V
  classical
  dsimp only
  have hS := hK.stepConnected
  have hban := hK.isBanister
  have hR₁S := rung_mem_strip hstep.rung₁
  have hR₂S := rung_mem_strip hstep.rung₂
  have hFprism : F ⊆
      ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀})ᶜ := by
    intro x hxF hxK
    rcases hxK with (hxR₁ | hxR₂) | hxR₀
    · exact hFoutside hxF (Or.inr (hR₁S x hxR₁))
    · exact hFoutside hxF (Or.inr (hR₂S x hxR₂))
    · exact hFoutside hxF (Or.inl hxR₀)
  refine ⟨hFprism, ?_⟩
  obtain ⟨y, hyR₁, hyb₁, hf₁y⟩ := hy
  obtain ⟨r, hrR₀, hra₀, hfkr⟩ := hr
  have hyatt : y ∈ attachments G F
      ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}) :=
    ⟨Or.inl (Or.inl hyR₁), f₁, hf₁F, hf₁y.symm⟩
  have hratt : r ∈ attachments G F
      ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}) :=
    ⟨Or.inr hrR₀, fk, hfkF, hfkr.symm⟩
  rintro (hloc | hloc | hloc | hloc | hloc)
  · exact hban.notMem r hrR₀ (hR₁S r (hloc hratt))
  · exact hstep.disjoint y hyR₁ (hloc hyatt)
  · exact hban.notMem y (hloc hyatt) (hR₁S y hyR₁)
  · have hh : r = a₁ ∨ r = a₂ ∨ r = a₀ := by simpa using hloc hratt
    rcases hh with hra₁ | hra₂ | hra₀'
    · exact hban.notMem r hrR₀ (hra₁.symm ▸ Or.inl (Or.inl hstep.rung₁.left_mem))
    · exact hban.notMem r hrR₀ (hra₂.symm ▸ Or.inl (Or.inl hstep.rung₂.left_mem))
    · exact hra₀ hra₀'
  · have hh : y = b₁ ∨ y = b₂ ∨ y = b₀ := by simpa using hloc hyatt
    rcases hh with hyb₁' | hyb₂ | hyb₀
    · exact hyb₁ hyb₁'
    · exact hstep.disjoint y hyR₁
        (hyb₂.symm ▸ mem_of_getLast?_eq_some hstep.rung₂.isPathFrom.getLast?_eq)
    · exact hban.notMem y
        (hyb₀.symm ▸ mem_of_getLast?_eq_some hban.isPathFrom.getLast?_eq)
        (hR₁S y hyR₁)

/-- Attaching opposite ends `a₁` and `b₂` of a step to the banister `a₀-R₀-b₀` forms an induced
path `a₁ :: (R₀ ++ [b₂])` from `a₁` to `b₂`. -/
private theorem isPathFrom_step_ends_banister
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hK : IsStaircase G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsPathFrom G (a₁ :: (R₀ ++ [b₂])) a₁ b₂ := by
  have hban := hK.isBanister
  have hAB := hK.stepConnected.disjoint.1
  have ha₁A := hstep.rung₁.left_mem
  have hb₂B := hstep.rung₂.right_mem
  have ha₁b₂ : ¬ G.Adj a₁ b₂ := fun hadj => by
    rcases (hstep.adj_iff a₁ (mem_of_head?_eq_some hstep.rung₁.isPathFrom.head?_eq) b₂
        (mem_of_getLast?_eq_some hstep.rung₂.isPathFrom.getLast?_eq)).mp hadj with h | h
    · exact Set.disjoint_left.mp hAB hstep.rung₂.left_mem (h.2 ▸ hb₂B)
    · exact Set.disjoint_left.mp hAB ha₁A (h.1.symm ▸ hstep.rung₁.right_mem)
  have ha₁other : ∀ z ∈ R₀, z ≠ a₀ → ¬ G.Adj a₁ z := by
    intro z hz hza hadj
    by_cases hzb : z = b₀
    · subst z; exact hban.isRightStar.anticomplete a₁ (Or.inl ha₁A) hadj.symm
    · exact hban.interior_anticomplete ((mem_interior_iff_of_pathFrom hban.isPathFrom).2
        ⟨hz, hza, hzb⟩) (Or.inl (Or.inl ha₁A)) hadj.symm
  have hb₂other : ∀ z ∈ R₀, z ≠ b₀ → ¬ G.Adj b₂ z := by
    intro z hz hzb hadj
    by_cases hza : z = a₀
    · subst z; exact hban.isLeftStar.anticomplete b₂ (Or.inl hb₂B) hadj.symm
    · exact hban.interior_anticomplete ((mem_interior_iff_of_pathFrom hban.isPathFrom).2
        ⟨hz, hza, hzb⟩) (Or.inl (Or.inr hb₂B)) hadj.symm
  exact isPathFrom_cons_concat hban.isPathFrom
    (hban.isLeftStar.complete a₁ ha₁A).symm (hban.isRightStar.complete b₂ hb₂B).symm
    ha₁b₂ (fun e => Set.disjoint_left.mp hAB ha₁A (e ▸ hb₂B))
    (fun h => hban.notMem a₁ h (Or.inl (Or.inl ha₁A)))
    (fun h => hban.notMem b₂ h (Or.inl (Or.inr hb₂B))) ha₁other hb₂other

/-- Let `G` be Berge with no even prism, and let `a₁-R₁-b₁, a₂-R₂-b₂` be a step of a staircase. If a
vertex `v` outside the staircase is major for the prism formed by `R₁`, `R₂` and `R₀`, then `v` is
major for the staircase. -/
theorem majorForStaircase_of_majorForPrism
    [Finite V]
    (G : SimpleGraph V) (hBerge : IsBerge G)
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (hmaj : MajorForPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] v) :
    MajorForStaircase G A C B R₀ v := by
  have := Fintype.ofFinite V
  classical
  have hban := hK.isBanister
  have ha₁A := hstep.rung₁.left_mem
  have ha₂A := hstep.rung₂.left_mem
  have hb₁B := hstep.rung₁.right_mem
  have hb₂B := hstep.rung₂.right_mem
  have hsatA : 2 ≤ (({a₁, a₂, a₀} : Set V) ∩ G.neighborSet v).ncard := by
    simpa only [MajorForPrism, SaturatesPrism, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] using hmaj.1
  have hsatB : 2 ≤ (({b₁, b₂, b₀} : Set V) ∩ G.neighborSet v).ncard := by
    simpa only [MajorForPrism, SaturatesPrism, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] using hmaj.2
  by_cases hR : ∃ z ∈ R₀, G.Adj v z
  · rcases adj_one_other_of_saturated hsatA with hva₁ | hva₂ <;>
      rcases adj_one_other_of_saturated hsatB with hvb₁ | hvb₂
    · exact ⟨hv, ⟨a₁, ha₁A, hva₁⟩, ⟨b₁, hb₁B, hvb₁⟩, hR⟩
    · exact ⟨hv, ⟨a₁, ha₁A, hva₁⟩, ⟨b₂, hb₂B, hvb₂⟩, hR⟩
    · exact ⟨hv, ⟨a₂, ha₂A, hva₂⟩, ⟨b₁, hb₁B, hvb₁⟩, hR⟩
    · exact ⟨hv, ⟨a₂, ha₂A, hva₂⟩, ⟨b₂, hb₂B, hvb₂⟩, hR⟩
  · push Not at hR
    have ⟨hva₁, _⟩ := adj_other_two_of_saturated hsatA
      (hR a₀ (mem_of_head?_eq_some hban.isPathFrom.head?_eq))
    have ⟨_, hvb₂⟩ := adj_other_two_of_saturated hsatB
      (hR b₀ (mem_of_getLast?_eq_some hban.isPathFrom.getLast?_eq))
    let P : List V := a₁ :: (R₀ ++ [b₂])
    have hP : IsPathFrom G P a₁ b₂ := isPathFrom_step_ends_banister hK hstep
    have hvP : v ∉ P := fun hvp => by
      have hm : v = a₁ ∨ v ∈ R₀ ∨ v = b₂ := by simpa [P] using hvp
      rcases hm with rfl | hvR | rfl
      · exact hv (Or.inr (Or.inl (Or.inl ha₁A)))
      · exact hv (Or.inl hvR)
      · exact hv (Or.inr (Or.inl (Or.inr hb₂B)))
    have hPlen : pathLength P = R₀.length + 1 := pathLength_cons_append_singleton a₁ b₂ R₀
    have hhole : IsHoleList G (v :: P) :=
      isHoleList_of_path_add_vertex hP
        (by rw [hPlen, length_eq_pathLength_add_one hban.isPathFrom.isPathList]; omega)
        hva₁ hvb₂ hvP (fun z hz => hR z (by simpa [P, interior] using hz))
    have heven := hBerge.even_of_isHoleList hhole
    have hoddR₀ := (formPrism_odd_of_step_banister G A C B a₀ b₀ a₁ b₁ a₂ b₂ R₀ R₁ R₂ hK hstep
      hBerge hNoEvenPrism).2.1
    have hoddHole : Odd (holeLength (v :: P)) := by
      rw [holeLength_cons v hP.ne_nil, hPlen,
        length_eq_pathLength_add_one hban.isPathFrom.isPathList]
      simpa [Nat.add_assoc] using hoddR₀.add_even (by decide : Even 4)
    exact (Nat.not_even_iff_odd.mpr hoddHole heven).elim

end PaperLib.PerfectGraph
