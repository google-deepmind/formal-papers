/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.CyclicHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex that sees two vertices of every triangle

Let `(P₁, P₂, Q₁, Q₂)` be a knot in a Berge graph whose antipaths have length one and whose paths
are odd. Its vertex set `K` is the line graph of a subdivision of `K₄` with triangles `{x₁, x₂,
a₁}`, `{x₁, y₂, a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`. This file shows that a vertex `f` outside
`K` with neighbours in all but at most one vertex of each triangle resolves the knot. If `f` had no
neighbour in `P₁`, it would be adjacent to all of `x₁, x₂, y₁, y₂`, and `f-x₁-a₁-P₁-b₁-y₁-f` would
be an odd hole. The case with no neighbour in `P₂` is the same.

## Main results

* `resolves_or_no_saturating_vertex`: such a vertex resolves the knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If `S \ N` is a subsingleton, then at least one of any two distinct vertices of `S` lies in
`N`. -/
private theorem mem_or_mem_of_subsingleton {N S : Set V} (h : (S \ N).Subsingleton) {p r : V}
    (hp : p ∈ S) (hr : r ∈ S) (hpr : p ≠ r) : p ∈ N ∨ r ∈ N := by
  by_contra hc
  push Not at hc
  exact hpr (h ⟨hp, hc.1⟩ ⟨hr, hc.2⟩)

/-- Under triangle saturation, every edge between `P₁ ∪ P₂` and `Q₁ ∪ Q₂` meets `N(f) ∩ K`. -/
private theorem saturating_covers_PQ_edges {G : SimpleGraph V}
    {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ f : V} {K : Set V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ1len : pathLength Q₁ = 1) (hQ2len : pathLength Q₂ = 1)
    (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hT₁ : (({x₁, x₂, a₁} : Set V) \ G.neighborSet f).Subsingleton)
    (hT₂ : (({x₁, y₂, a₂} : Set V) \ G.neighborSet f).Subsingleton)
    (hT₃ : (({y₁, y₂, b₁} : Set V) \ G.neighborSet f).Subsingleton)
    (hT₄ : (({y₁, x₂, b₂} : Set V) \ G.neighborSet f).Subsingleton) :
    ∀ u ∈ {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂},
      ∀ w ∈ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂},
        G.Adj u w → u ∈ G.neighborSet f ∩ K ∨ w ∈ G.neighborSet f ∩ K := by
  obtain ⟨-, d1q1, d1q2, d2q1, d2q2, -, -, -, -, -, -, -, hE11, hE12, hE21, hE22, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq : Q₁ = [x₁, y₁] := anti_eq_pair_of_length_one hQ₁ hQ1len
  have hQ₂eq : Q₂ = [x₂, y₂] := anti_eq_pair_of_length_one hQ₂ hQ2len
  have ha₁ : a₁ ∈ P₁ := (isPathFrom_ends_mem hP₁).1
  have hb₁ : b₁ ∈ P₁ := (isPathFrom_ends_mem hP₁).2
  have ha₂ : a₂ ∈ P₂ := (isPathFrom_ends_mem hP₂).1
  have hb₂ : b₂ ∈ P₂ := (isPathFrom_ends_mem hP₂).2
  have hx₁ : x₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hy₁ : y₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hx₂ : x₂ ∈ Q₂ := by rw [hQ₂eq]; simp
  have hy₂ : y₂ ∈ Q₂ := by rw [hQ₂eq]; simp
  have hx₁y₁ : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ (by omega)
  have hx₂y₂ : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ (by omega)
  have hmemK : ∀ v : V, (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) → v ∈ K := fun v hv => by
    rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hfin : ∀ {S : Set V}, (S \ G.neighborSet f).Subsingleton → ∀ {p r : V},
      p ∈ S → r ∈ S → p ≠ r → p ∈ K → r ∈ K →
      (p ∈ G.neighborSet f ∩ K ∨ r ∈ G.neighborSet f ∩ K) := fun {_} hS {_ _} hp hr hpr hpK hrK =>
    (mem_or_mem_of_subsingleton hS hp hr hpr).elim (fun h => Or.inl ⟨h, hpK⟩)
      (fun h => Or.inr ⟨h, hrK⟩)
  intro u hu w hw hadj
  simp only [Set.mem_union, Set.mem_ofPred_eq, hQ₁eq, hQ₂eq, List.mem_cons,
    List.not_mem_nil, or_false] at hu hw
  rcases hu with hu | hu <;> rcases hw with (hw | hw) | (hw | hw) <;> subst w
  · have hua : u = a₁ := ((hE11 u hu x₁ (by simp)).mp hadj).elim And.left fun h => absurd h.2 hx₁y₁
    subst hua
    exact hfin hT₁ (by simp) (by simp) (fun h => d1q1 u hu (h ▸ hx₁))
      (hmemK _ (Or.inl ha₁)) (hmemK _ (Or.inr (Or.inr (Or.inl hx₁))))
  · have hub : u = b₁ :=
      ((hE11 u hu y₁ (by simp)).mp hadj).elim (fun h => absurd h.2.symm hx₁y₁) And.left
    subst hub
    exact hfin hT₃ (by simp) (by simp) (fun h => d1q1 u hu (h ▸ hy₁))
      (hmemK _ (Or.inl hb₁)) (hmemK _ (Or.inr (Or.inr (Or.inl hy₁))))
  · have hua : u = a₁ := ((hE12 u hu x₂ (by simp)).mp hadj).elim And.left fun h => absurd h.2 hx₂y₂
    subst hua
    exact hfin hT₁ (by simp) (by simp) (fun h => d1q2 u hu (h ▸ hx₂))
      (hmemK _ (Or.inl ha₁)) (hmemK _ (Or.inr (Or.inr (Or.inr hx₂))))
  · have hub : u = b₁ :=
      ((hE12 u hu y₂ (by simp)).mp hadj).elim (fun h => absurd h.2.symm hx₂y₂) And.left
    subst hub
    exact hfin hT₃ (by simp) (by simp) (fun h => d1q2 u hu (h ▸ hy₂))
      (hmemK _ (Or.inl hb₁)) (hmemK _ (Or.inr (Or.inr (Or.inr hy₂))))
  · have hua : u = a₂ := ((hE21 u hu x₁ (by simp)).mp hadj).elim And.left fun h => absurd h.2 hx₁y₁
    subst hua
    exact hfin hT₂ (by simp) (by simp) (fun h => d2q1 u hu (h ▸ hx₁))
      (hmemK _ (Or.inr (Or.inl ha₂))) (hmemK _ (Or.inr (Or.inr (Or.inl hx₁))))
  · have hub : u = b₂ :=
      ((hE21 u hu y₁ (by simp)).mp hadj).elim (fun h => absurd h.2.symm hx₁y₁) And.left
    subst hub
    exact hfin hT₄ (by simp) (by simp) (fun h => d2q1 u hu (h ▸ hy₁))
      (hmemK _ (Or.inr (Or.inl hb₂))) (hmemK _ (Or.inr (Or.inr (Or.inl hy₁))))
  · have hub : u = b₂ :=
      ((hE22 u hu x₂ (by simp)).mp hadj).elim (fun h => absurd h.2 hx₂y₂) And.left
    subst hub
    exact hfin hT₄ (by simp) (by simp) (fun h => d2q2 u hu (h ▸ hx₂))
      (hmemK _ (Or.inr (Or.inl hb₂))) (hmemK _ (Or.inr (Or.inr (Or.inr hx₂))))
  · have hua : u = a₂ :=
      ((hE22 u hu y₂ (by simp)).mp hadj).elim And.left fun h => absurd h.2 hx₂y₂.symm
    subst hua
    exact hfin hT₂ (by simp) (by simp) (fun h => d2q2 u hu (h ▸ hy₂))
      (hmemK _ (Or.inr (Or.inl ha₂))) (hmemK _ (Or.inr (Or.inr (Or.inr hy₂))))

/-- A vertex saturating all four corner triangles and adjacent to both `P₁` and `P₂` resolves
the knot. -/
private theorem resolvesKnot_of_saturating [Finite V]
    (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ1len : pathLength Q₁ = 1) (hQ2len : pathLength Q₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (f : V)
    (hT₁ : (({x₁, x₂, a₁} : Set V) \ G.neighborSet f).Subsingleton)
    (hT₂ : (({x₁, y₂, a₂} : Set V) \ G.neighborSet f).Subsingleton)
    (hT₃ : (({y₁, y₂, b₁} : Set V) \ G.neighborSet f).Subsingleton)
    (hT₄ : (({y₁, x₂, b₂} : Set V) \ G.neighborSet f).Subsingleton)
    (hf₁ : ∃ v ∈ P₁, G.Adj f v) (hf₂ : ∃ v ∈ P₂, G.Adj f v) :
    ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, -, -, dq12, -⟩ := knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq : Q₁ = [x₁, y₁] := anti_eq_pair_of_length_one hQ₁ hQ1len
  have hQ₂eq : Q₂ = [x₂, y₂] := anti_eq_pair_of_length_one hQ₂ hQ2len
  have hx₁ : x₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hy₁ : y₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hx₂ : x₂ ∈ Q₂ := by rw [hQ₂eq]; simp
  have hy₂ : y₂ ∈ Q₂ := by rw [hQ₂eq]; simp
  have hmemK : ∀ v : V, (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) → v ∈ K := fun v hv => by
    rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have s₁ := mem_or_mem_of_subsingleton hT₁ (p := x₁) (r := x₂) (by simp) (by simp)
    (fun h => dq12 x₁ hx₁ (h ▸ hx₂))
  have s₂ := mem_or_mem_of_subsingleton hT₂ (p := x₁) (r := y₂) (by simp) (by simp)
    (fun h => dq12 x₁ hx₁ (h ▸ hy₂))
  have s₃ := mem_or_mem_of_subsingleton hT₃ (p := y₁) (r := y₂) (by simp) (by simp)
    (fun h => dq12 y₁ hy₁ (h ▸ hy₂))
  have s₄ := mem_or_mem_of_subsingleton hT₄ (p := y₁) (r := x₂) (by simp) (by simp)
    (fun h => dq12 y₁ hy₁ (h ▸ hx₂))
  refine ⟨?_, ?_, ?_,
    saturating_covers_PQ_edges hknot hP₁ hP₂ hQ₁ hQ₂ hQ1len hQ2len hK hT₁ hT₂ hT₃ hT₄⟩
  · have key : (x₁ ∈ G.neighborSet f ∧ y₁ ∈ G.neighborSet f) ∨
        (x₂ ∈ G.neighborSet f ∧ y₂ ∈ G.neighborSet f) := by tauto
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl fun v hv => ?_
      rw [hQ₁eq] at hv
      rcases List.mem_pair.mp hv with rfl | rfl
      · exact ⟨h1, hmemK _ (Or.inr (Or.inr (Or.inl hx₁)))⟩
      · exact ⟨h2, hmemK _ (Or.inr (Or.inr (Or.inl hy₁)))⟩
    · refine Or.inr fun v hv => ?_
      rw [hQ₂eq] at hv
      rcases List.mem_pair.mp hv with rfl | rfl
      · exact ⟨h1, hmemK _ (Or.inr (Or.inr (Or.inr hx₂)))⟩
      · exact ⟨h2, hmemK _ (Or.inr (Or.inr (Or.inr hy₂)))⟩
  · obtain ⟨v, hv, hadj⟩ := hf₁; exact ⟨v, ⟨hadj, hmemK v (Or.inl hv)⟩, hv⟩
  · obtain ⟨v, hv, hadj⟩ := hf₂; exact ⟨v, ⟨hadj, hmemK v (Or.inr (Or.inl hv))⟩, hv⟩

/-- Closing a path `P₁` into a hole through `y₁`, `f`, and `x₁`. -/
private theorem closing_hole {G : SimpleGraph V} {P₁ : List V} {a₁ b₁ x₁ y₁ f : V}
    (hP₁ : IsPathFrom G P₁ a₁ b₁)
    (hx₁P₁ : x₁ ∉ P₁) (hy₁P₁ : y₁ ∉ P₁) (hfP₁ : f ∉ P₁)
    (hx₁y₁ : x₁ ≠ y₁) (hfx₁ne : f ≠ x₁) (hfy₁ne : f ≠ y₁)
    (hadjx₁ : ∀ u ∈ P₁, (G.Adj u x₁ ↔ u = a₁))
    (hadjy₁ : ∀ u ∈ P₁, (G.Adj u y₁ ↔ u = b₁))
    (hnadj : ¬ G.Adj x₁ y₁)
    (hfx : G.Adj f x₁) (hfy : G.Adj f y₁)
    (hfanti : ∀ v ∈ P₁, ¬ G.Adj f v)
    (h2 : 2 ≤ P₁.length) :
    IsHoleList G (([P₁, [y₁], [f], [x₁]] : List (List V)).flatMap id) ∧
      holeLength (([P₁, [y₁], [f], [x₁]] : List (List V)).flatMap id) = P₁.length + 3 := by
  have hnadj' : ¬ G.Adj y₁ x₁ := fun h => hnadj h.symm
  have hfanti' : ∀ v ∈ P₁, ¬ G.Adj v f := fun v hv h => hfanti v hv h.symm
  refine ⟨?_, by simp [holeLength]⟩
  refine isHoleList_flatMap_of_cyclic G
    ([P₁, [y₁], [f], [x₁]] : List (List V))
    (fun i => if i = 0 then a₁ else if i = 1 then y₁ else if i = 2 then f else x₁)
    (fun i => if i = 0 then b₁ else if i = 1 then y₁ else if i = 2 then f else x₁)
    (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false,
        OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, Nat.reduceEqDiff]
    · exact hP₁
    · exact ⟨isPathList_singleton G y₁, rfl, rfl⟩
    · exact ⟨isPathList_singleton G f, rfl, rfl⟩
    · exact ⟨isPathList_singleton G x₁, rfl, rfl⟩
  · intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;>
      first
        | exact absurd rfl hij
        | (intro z hz hz2
           simp only [List.getElem_cons_zero, List.getElem_cons_succ,
             List.mem_cons, List.not_mem_nil, or_false] at hz hz2
           simp_all)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;>
      simp only [List.length_cons, List.length_nil, List.getElem_cons_zero,
        List.getElem_cons_succ, Nat.reduceMod, Nat.reduceAdd, ite_true, ite_false,
        OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, Nat.reduceEqDiff] <;>
      intro z hz w hw <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hw
    · subst hw; simp [hadjy₁ z hz]
    · subst hz; subst hw; exact iff_of_true hfy.symm ⟨rfl, rfl⟩
    · subst hz; subst hw; exact iff_of_true hfx ⟨rfl, rfl⟩
    · subst hz
      simp only [true_and]
      rw [SimpleGraph.adj_comm]
      exact hadjx₁ w hw
  · intro i j hi hj hij h1 h2'
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;>
      first
        | omega
        | (intro z hz w hw
           simp only [List.getElem_cons_zero, List.getElem_cons_succ,
             List.mem_cons, List.not_mem_nil, or_false] at hz hw
           simp_all)
  · simp only [List.length_flatMap, List.map_cons, List.map_nil, id_eq,
      List.length_singleton, List.sum_cons, List.sum_nil]
    omega

/-- A vertex outside `K` that saturates two corner triangles at the ends of an odd path `P` and
has no neighbour on `P` closes an odd hole through `Q₁` in a Berge graph. -/
private theorem false_of_saturating_anticomplete_to_path
    (G : SimpleGraph V) (hG : IsBerge G) {P Q₁ : List V} {a b x₁ y₁ s t f : V}
    (hP : IsPathFrom G P a b) (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁)
    (hQ1len : pathLength Q₁ = 1) (hoddP : Odd (pathLength P))
    (hdisj : ∀ v ∈ P, v ∉ Q₁) (hfP : f ∉ P)
    (hE : ∀ u ∈ P, ∀ w ∈ ({x₁, y₁} : Set V), G.Adj u w ↔ ((u = a ∧ w = x₁) ∨ (u = b ∧ w = y₁)))
    (hTa : (({x₁, s, a} : Set V) \ G.neighborSet f).Subsingleton)
    (hTb : (({y₁, t, b} : Set V) \ G.neighborSet f).Subsingleton)
    (hfanti : ∀ v ∈ P, ¬ G.Adj f v) : False := by
  have hQ₁eq : Q₁ = [x₁, y₁] := anti_eq_pair_of_length_one hQ₁ hQ1len
  have ha : a ∈ P := (isPathFrom_ends_mem hP).1
  have hb : b ∈ P := (isPathFrom_ends_mem hP).2
  have hx₁ : x₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hy₁ : y₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hx₁P : x₁ ∉ P := fun h => hdisj x₁ h hx₁
  have hy₁P : y₁ ∉ P := fun h => hdisj y₁ h hy₁
  have hax₁ : a ≠ x₁ := fun h => hdisj a ha (h ▸ hx₁)
  have hby₁ : b ≠ y₁ := fun h => hdisj b hb (h ▸ hy₁)
  have hx₁y₁c : Gᶜ.Adj x₁ y₁ := isPathFrom_ends_adj_of_length_one hQ₁ hQ1len
  have hx₁y₁ : x₁ ≠ y₁ := hx₁y₁c.ne
  have hnadj : ¬ G.Adj x₁ y₁ := ((SimpleGraph.compl_adj G x₁ y₁).mp hx₁y₁c).2
  -- Saturation forces `f` to be adjacent to both `x₁` and `y₁`.
  have hfx₁ : G.Adj f x₁ :=
    (mem_or_mem_of_subsingleton hTa (by simp) (by simp) hax₁.symm).resolve_right (hfanti a ha)
  have hfy₁ : G.Adj f y₁ :=
    (mem_or_mem_of_subsingleton hTb (by simp) (by simp) hby₁.symm).resolve_right (hfanti b hb)
  have hadjx₁ : ∀ u ∈ P, (G.Adj u x₁ ↔ u = a) := fun u hu => by
    rw [hE u hu x₁ (by simp)]
    exact ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 hx₁y₁), fun h => Or.inl ⟨h, rfl⟩⟩
  have hadjy₁ : ∀ u ∈ P, (G.Adj u y₁ ↔ u = b) := fun u hu => by
    rw [hE u hu y₁ (by simp)]
    exact ⟨fun h => h.elim (fun h => absurd h.2.symm hx₁y₁) (fun h => h.1),
      fun h => Or.inr ⟨h, rfl⟩⟩
  have hPlen : 2 ≤ P.length := by
    have := length_eq_pathLength_add_one hP.1
    obtain ⟨k, hk⟩ := hoddP
    omega
  -- Then `f-x₁-a-P-b-y₁-f` is an odd hole.
  obtain ⟨hhole, hlen⟩ :=
    closing_hole hP hx₁P hy₁P hfP hx₁y₁ hfx₁.ne hfy₁.ne hadjx₁ hadjy₁ hnadj hfx₁ hfy₁ hfanti hPlen
  have heven := hG.even_of_isHoleList hhole
  rw [hlen] at heven
  obtain ⟨k, hk⟩ := hoddP
  obtain ⟨m, hm⟩ := heven
  unfold pathLength at hk
  omega

/-- In a Berge graph, let the knot have antipaths `Q₁, Q₂` of length one and paths `P₁, P₂` of odd
length, and let `F` be a set outside its vertex set `K`. Then some vertex of `F` has a neighbour set
in `K` that resolves the knot, or no vertex of `F` has neighbours in all but at most one vertex of
each of the triangles `{x₁, x₂, a₁}`, `{x₁, y₂, a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`. -/
theorem resolves_or_no_saturating_vertex [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ1len : pathLength Q₁ = 1) (hQ2len : pathLength Q₂ = 1)
    (hoddP₁ : Odd (pathLength P₁)) (hoddP₂ : Odd (pathLength P₂))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (hFsub : F ⊆ Kᶜ) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K)) ∨
    (∀ f ∈ F, ¬ ((({x₁, x₂, a₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({x₁, y₂, a₂} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, y₂, b₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, x₂, b₂} : Set V) \ G.neighborSet f).Subsingleton)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, d1q1, -, d2q1, -, -, -, -, -, -, -, -, hE11, -, hE21, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  by_cases hex : ∃ f ∈ F, (({x₁, x₂, a₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({x₁, y₂, a₂} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, y₂, b₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, x₂, b₂} : Set V) \ G.neighborSet f).Subsingleton
  · obtain ⟨f, hfF, hT₁, hT₂, hT₃, hT₄⟩ := hex
    have hfK : f ∉ K := hFsub hfF
    refine Or.inl ⟨f, hfF, ?_⟩
    by_cases h₁ : ∃ v ∈ P₁, G.Adj f v
    · by_cases h₂ : ∃ v ∈ P₂, G.Adj f v
      · exact resolvesKnot_of_saturating G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
          hknot hP₁ hP₂ hQ₁ hQ₂ hQ1len hQ2len K hK f hT₁ hT₂ hT₃ hT₄ h₁ h₂
      · push Not at h₂
        have hfP₂ : f ∉ P₂ := fun h => hfK (by rw [hK]; exact Or.inl (Or.inl (Or.inr h)))
        exact (false_of_saturating_anticomplete_to_path G hG hP₂ hQ₁ hQ1len hoddP₂
          d2q1 hfP₂ hE21 hT₂ hT₄ h₂).elim
    · push Not at h₁
      have hfP₁ : f ∉ P₁ := fun h => hfK (by rw [hK]; exact Or.inl (Or.inl (Or.inl h)))
      exact (false_of_saturating_anticomplete_to_path G hG hP₁ hQ₁ hQ1len hoddP₁
        d1q1 hfP₁ hE11 hT₁ hT₃ h₁).elim
  · exact Or.inr fun f hfF hsat => hex ⟨f, hfF, hsat⟩

end PaperLib.PerfectGraph
