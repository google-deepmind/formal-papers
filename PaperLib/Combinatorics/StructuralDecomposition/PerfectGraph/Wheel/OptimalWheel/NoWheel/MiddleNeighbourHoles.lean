/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.IsolatedCompleteEdge
import Mathlib.Tactic.TypeStar

/-!
# Two holes through the middle vertex

These are the two steps used when `y` is adjacent to `c₂`, stated for an abstract arc `Q` of the
rim. First, the cycle through `Q`, `c₂` and `y` shows that `y` is not adjacent to the far end of
`Q`. Second, the hole through `Q`, `c₂`, `y` and `z` is the rim of an odd wheel, which is impossible
in `F₈`.

## Main results

* `not_adj_far_end_of_even_arc`: no edge to the far end
* `false_of_odd_wheel_through_middle`: no odd wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be Berge and let `Q` be an even path of length at least two from `c₃` to `x₀`. Let `c₂`
and `y` be adjacent vertices off `Q`, where `c₃` is the only neighbour of `c₂` on `Q` and `y` has no
neighbour on `Q` other than possibly `x₀`. Then `y` is not adjacent to `x₀`, since the cycle through
`Q`, `c₂` and `y` would be an odd hole. -/
theorem not_adj_far_end_of_even_arc (hBerge : IsBerge G) (Q : List V) (c₃ x₀ y c₂ : V)
    (hQ : IsPathFrom G Q c₃ x₀)
    (hQeven : Even (pathLength Q)) (hQ2 : 2 ≤ pathLength Q)
    (hyQ : y ∉ Q) (hc2Q : c₂ ∉ Q)
    (hyc2 : G.Adj y c₂)
    (hyadj : ∀ v ∈ Q, v ≠ x₀ → ¬ G.Adj y v)
    (hc2adj : ∀ v ∈ Q, (G.Adj c₂ v ↔ v = c₃)) :
    ¬ G.Adj y x₀ := by
  classical
  intro hadj
  have hlen : 3 ≤ Q.length := by
    have := length_eq_pathLength_add_one hQ.1
    omega
  have hyc : y ≠ c₂ := hyc2.ne
  have hpair : IsPathFrom G [y, c₂] y c₂ := ⟨isPathList_pair hyc2, rfl, rfl⟩
  have hhole : IsHoleList G (Q ++ [y, c₂]) := by
    refine glue_hole hQ hpair ?_ ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    · intro x hx hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hyQ hx
      · exact hc2Q hx
    · intro x hx w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | hw
      · rw [hw]
        constructor
        · intro h
          refine Or.inl ⟨?_, rfl⟩
          by_contra hne
          exact hyadj x hx hne h.symm
        · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
          · exact hadj.symm
          · exact absurd h hyc
      · rw [hw]
        constructor
        · intro h
          exact Or.inr ⟨(hc2adj x hx).mp h.symm, rfl⟩
        · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
          · exact absurd h.symm hyc
          · exact ((hc2adj _ hx).mpr rfl).symm
  have hlen2 : (Q ++ [y, c₂]).length = pathLength Q + 3 := by
    have := length_eq_pathLength_add_one hQ.1
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hev := hBerge.even_of_isHoleList hhole
  rw [holeLength, hlen2] at hev
  obtain ⟨r, hr⟩ := hQeven
  obtain ⟨s, hs⟩ := hev
  omega

/-- Dropping the last vertex `x₀` from a path `Q` of length at least two from `c₃` to `x₀` yields a
path from `c₃` to the penultimate vertex `s`, avoiding `x₀`, where `x₀` is adjacent only to `s`. -/
private theorem dropLast_penultimate_facts (Q : List V) (c₃ x₀ : V)
    (hQ : IsPathFrom G Q c₃ x₀) (hQ2 : 2 ≤ pathLength Q) :
    ∃ s : V, s ∈ Q ∧ G.Adj x₀ s ∧ x₀ ∉ Q.dropLast ∧ IsPathFrom G Q.dropLast c₃ s ∧
      ∀ w ∈ Q.dropLast, (G.Adj x₀ w ↔ w = s) := by
  have hQlen : 3 ≤ Q.length := by have := length_eq_pathLength_add_one hQ.1; omega
  have hndQ : Q.Nodup := path_nodup hQ.1
  have hQ0 : Q[0]'(by omega) = c₃ := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQlast : Q[Q.length - 1]'(by omega) = x₀ := getElem_last_of_getLast? hQ.2.2 (by omega)
  set s : V := Q[Q.length - 2]'(by omega) with hsdef
  have hslice : IsPathFrom G Q.dropLast c₃ s := by
    have hslice0 := isPathFrom_slice hQ.1 (i := 0) (j := Q.length - 2) (by omega) (by omega)
    rw [show Q.length - 2 - 0 + 1 = Q.length - 1 by omega, List.drop_zero, hQ0,
      ← List.dropLast_eq_take] at hslice0
    exact hslice0
  have hcat : Q.dropLast ++ [x₀] = Q := by
    have hne : Q ≠ [] := path_ne_nil hQ.1
    have hgl : Q.getLast hne = x₀ :=
      Option.some_injective _ ((List.getLast?_eq_some_getLast hne).symm.trans hQ.2.2)
    rw [← hgl]; exact List.dropLast_append_getLast hne
  have hx0Q₂ : x₀ ∉ Q.dropLast := fun hmem =>
    (List.nodup_append.mp (hcat ▸ hndQ)).2.2 x₀ hmem x₀ (by simp) rfl
  have hx0s : G.Adj x₀ s := by
    have h := path_adj_succ hQ.1 (i := Q.length - 2) (by omega)
    have e : Q[Q.length - 2 + 1]'(by omega) = x₀ :=
      (hndQ.getElem_inj_iff.mpr (show Q.length - 2 + 1 = Q.length - 1 by omega)).trans hQlast
    exact (e ▸ h).symm
  refine ⟨s, List.getElem_mem _, hx0s, hx0Q₂, hslice, fun w hw => ?_⟩
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem (List.dropLast_subset _ hw)
  have hine : i ≠ Q.length - 1 := fun he =>
    hx0Q₂ ((hiv.symm.trans ((hndQ.getElem_inj_iff.mpr he).trans hQlast)) ▸ hw)
  have hws : w = s ↔ i = Q.length - 2 := by rw [← hiv, hsdef]; exact hndQ.getElem_inj_iff
  rw [hws, ← hiv, ← hQlast, path_adj_iff hQ.1 (show Q.length - 1 < Q.length by omega) hi]
  omega

/-- Gluing the four-vertex path `x₀-z-y-c₂` with `Q.dropLast` produces a hole whose tail
`[y, c₂] ++ Q.dropLast` is a path from `y` to the neighbour `s` of `x₀` on `Q`. -/
private theorem hole_and_tail_of_middle_arc (Q : List V) (c₃ x₀ z y c₂ : V)
    (hQ : IsPathFrom G Q c₃ x₀) (hQ2 : 2 ≤ pathLength Q)
    (hzQ : z ∉ Q) (hyQ : y ∉ Q) (hc2Q : c₂ ∉ Q)
    (hx0z : G.Adj x₀ z) (hzy : G.Adj z y) (hyc2 : G.Adj y c₂)
    (hnx0y : ¬ G.Adj x₀ y) (hnx0c2 : ¬ G.Adj x₀ c₂) (hnzc2 : ¬ G.Adj z c₂)
    (hzc2ne : z ≠ c₂)
    (hzadj : ∀ v ∈ Q, (G.Adj z v ↔ v = x₀))
    (hc2adj : ∀ v ∈ Q, (G.Adj c₂ v ↔ v = c₃))
    (hyadj : ∀ v ∈ Q, ¬ G.Adj y v) :
    ∃ s : V, s ∈ Q ∧ G.Adj x₀ s ∧ x₀ ∉ Q.dropLast ∧ c₃ ∈ Q.dropLast ∧
      IsHoleList G (x₀ :: z :: ([y, c₂] ++ Q.dropLast)) ∧
      IsPathFrom G ([y, c₂] ++ Q.dropLast) y s := by
  obtain ⟨s, hsQ, hx0s, hx0Q₂, hslice, hx0Q₂adj⟩ := dropLast_penultimate_facts Q c₃ x₀ hQ hQ2
  set Q₂ : List V := Q.dropLast
  have hQ₂sub : ∀ v ∈ Q₂, v ∈ Q := fun v hv => List.dropLast_subset _ hv
  have hx0y : x₀ ≠ y := fun h => hyQ (h ▸ (mem_of_getLast?_eq_some hQ.2.2))
  have hx0c2 : x₀ ≠ c₂ := fun h => hc2Q (h ▸ (mem_of_getLast?_eq_some hQ.2.2))
  have hnd : ([x₀, z, y, c₂] : List V).Nodup := by
    simp [hx0z.ne, hzy.ne, hyc2.ne, hx0y, hx0c2, hzc2ne]
  have hP : IsPathFrom G [x₀, z, y, c₂] x₀ c₂ :=
    ⟨isPathList_four hnd hx0z hzy hyc2 hnx0y hnx0c2 hnzc2, rfl, rfl⟩
  have hcross : ∀ x ∈ ([x₀, z, y, c₂] : List V), ∀ w ∈ Q₂,
      (G.Adj x w ↔ (x = c₂ ∧ w = c₃) ∨ (x = x₀ ∧ w = s)) := by
    intro x hx w hw
    have hwQ : w ∈ Q := hQ₂sub w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hx0Q₂adj w hw]
      exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h.1 hx0c2) (·.2)⟩
    · rw [hzadj w hwQ]
      exact ⟨fun h => absurd (h ▸ hw) hx0Q₂,
        fun h => h.elim (fun h => absurd h.1 hzc2ne) (fun h => absurd h.1.symm hx0z.ne)⟩
    · exact ⟨fun h => absurd h (hyadj w hwQ),
        fun h => h.elim (fun h => absurd h.1 hyc2.ne) (fun h => absurd h.1.symm hx0y)⟩
    · rw [hc2adj w hwQ]
      exact ⟨fun h => Or.inl ⟨rfl, h⟩, fun h => h.elim (·.2) (fun h => absurd h.1.symm hx0c2)⟩
  have hdisj : ∀ x ∈ ([x₀, z, y, c₂] : List V), x ∉ Q₂ := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hx0Q₂
    · exact fun h => hzQ (hQ₂sub _ h)
    · exact fun h => hyQ (hQ₂sub _ h)
    · exact fun h => hc2Q (hQ₂sub _ h)
  have hhole : IsHoleList G ([x₀, z, y, c₂] ++ Q₂) :=
    glue_hole hP hslice hdisj hcross (by simp)
  have hSpath : IsPathFrom G ([y, c₂] ++ Q₂) y s := by
    refine glue_path ⟨isPathList_pair hyc2, rfl, rfl⟩ hslice ?_ ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun h => hyQ (hQ₂sub _ h)
      · exact fun h => hc2Q (hQ₂sub _ h)
    · intro x hx w hw
      have hwQ : w ∈ Q := hQ₂sub w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨fun h => absurd h (hyadj w hwQ), fun h => absurd h.1 hyc2.ne⟩
      · rw [hc2adj w hwQ]
        exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  exact ⟨s, hsQ, hx0s, hx0Q₂, mem_of_head?_eq_some hslice.2.1, hhole, hSpath⟩

/-- Let `G` be in `F₈` and `Y` nonempty and anticonnected. Let `Q` be a path of length at least two
from `c₃` to `x₀`, and suppose the hole through `Q`, `c₂`, `y` and `z` has exactly the stated
adjacencies. If `x₀`, `z`, `c₂` and `c₃` are `Y`-complete, `y` is not, and no neighbour of `x₀` on
`Q` is `Y`-complete, then this hole is the rim of an odd wheel with hub `Y`. This is impossible in
`F₈`. -/
theorem false_of_odd_wheel_through_middle [Finite V] (hG : InF8 G) (Y : Set V)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (Q : List V) (c₃ x₀ z y c₂ : V)
    (hQ : IsPathFrom G Q c₃ x₀)
    (hQ2 : 2 ≤ pathLength Q)
    (hQY : ∀ v ∈ Q, v ∉ Y)
    (hzQ : z ∉ Q) (hyQ : y ∉ Q) (hc2Q : c₂ ∉ Q)
    (hyY : y ∉ Y) (hzYm : z ∉ Y) (hc2Ym : c₂ ∉ Y)
    (hx0z : G.Adj x₀ z) (hzy : G.Adj z y) (hyc2 : G.Adj y c₂)
    (hnx0y : ¬ G.Adj x₀ y) (hnx0c2 : ¬ G.Adj x₀ c₂) (hnzc2 : ¬ G.Adj z c₂)
    (hzc2ne : z ≠ c₂)
    (hzadj : ∀ v ∈ Q, (G.Adj z v ↔ v = x₀))
    (hc2adj : ∀ v ∈ Q, (G.Adj c₂ v ↔ v = c₃))
    (hyadj : ∀ v ∈ Q, ¬ G.Adj y v)
    (hx0C : VertexComplete G x₀ Y) (hzC : VertexComplete G z Y)
    (hc2C : VertexComplete G c₂ Y) (hc3C : VertexComplete G c₃ Y)
    (hyNC : ¬ VertexComplete G y Y)
    (hnbrNC : ∀ v ∈ Q, G.Adj x₀ v → ¬ VertexComplete G v Y) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨-, hnoOW, -⟩, -⟩ := hG
  have hQlen : 3 ≤ Q.length := by
    have := length_eq_pathLength_add_one hQ.1
    omega
  obtain ⟨s, hsQ, hx0s, hx0Q₂, hc3Q₂, hhole, hSpath⟩ :=
    hole_and_tail_of_middle_arc Q c₃ x₀ z y c₂ hQ hQ2 hzQ hyQ hc2Q
      hx0z hzy hyc2 hnx0y hnx0c2 hnzc2 hzc2ne hzadj hc2adj hyadj
  have hQ₂sub : ∀ v ∈ Q.dropLast, v ∈ Q := fun v hv => List.dropLast_subset _ hv
  have hx0c2 : x₀ ≠ c₂ := fun h => hc2Q (h ▸ (mem_of_getLast?_eq_some hQ.2.2))
  have hD6 : 6 ≤ (x₀ :: z :: ([y, c₂] ++ Q.dropLast)).length := by
    simp only [List.length_cons, List.length_append, List.length_nil, List.length_dropLast]
    omega
  have hseg : IsSegment G (x₀ :: z :: ([y, c₂] ++ Q.dropLast)) Y [x₀, z] :=
    isSegment_of_isolated_complete_edge hhole hD6 hSpath hx0C hzC hyNC (hnbrNC s hsQ hx0s)
  have hc2c3 : G.Adj c₂ c₃ := (hc2adj c₃ (mem_of_head?_eq_some hQ.2.1)).mpr rfl
  have hnotY : ∀ v ∈ x₀ :: z :: ([y, c₂] ++ Q.dropLast), v ∉ Y := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | (rfl | rfl) | hv
    · exact hQY v (mem_of_getLast?_eq_some hQ.2.2)
    · exact hzYm
    · exact hyY
    · exact hc2Ym
    · exact hQY v (hQ₂sub v hv)
  have hwheel : IsWheel G (x₀ :: z :: ([y, c₂] ++ Q.dropLast)) Y := by
    refine ⟨hhole, by rw [holeLength]; exact hD6, hYne, hYanti, hnotY,
      x₀, z, c₂, c₃, by simp, by simp, by simp, by simp [hc3Q₂],
      ⟨hx0z, hx0C, hzC⟩, ⟨hc2c3, hc2C, hc3C⟩, hx0c2, ?_, hzc2ne, ?_⟩
    · exact fun h => hx0Q₂ (h ▸ hc3Q₂)
    · exact fun h => hzQ (hQ₂sub _ (h ▸ hc3Q₂))
  exact hnoOW ⟨_, Y, hwheel, [x₀, z], hseg, ⟨0, rfl⟩⟩

end PaperLib.PerfectGraph
