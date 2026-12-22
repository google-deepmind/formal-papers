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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrepend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.CompleteOrLeftStar
import Mathlib.Tactic.TypeStar

/-!
# A vertex seeing the left end and the banister interior

If a vertex outside the staircase sees `a₀`, misses `b₀`, and has a neighbour in the interior of a
banister of length at least three, then it is `B`-complete or a left star.

## Main results

* `vertexComplete_B_or_leftStar_of_adj_interior`: the vertex is `B`-complete or a left star

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Two `getElem`s at provably equal indices agree.  Stated as a lemma to avoid the
"motive is not type correct" failure of rewriting an index in place. -/
private theorem getElem_eq_of_eq {V : Type*} {l : List V} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem exists_max_adj {V : Type*} (G : SimpleGraph V) (v : V) (l : List V)
    (k0 : ℕ) (hk0 : k0 < l.length) (hk01 : 1 ≤ k0) (hk0adj : G.Adj v (l[k0]'hk0)) :
    ∃ (i : ℕ) (hilt : i < l.length), 1 ≤ i ∧ G.Adj v (l[i]'hilt) ∧
      ∀ (m : ℕ) (hm : m < l.length), i < m → ¬ G.Adj v (l[m]'hm) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range l.length).filter
      (fun k => 1 ≤ k ∧ ∃ h : k < l.length, G.Adj v (l[k]'h)) := ⟨_, rfl⟩
  have hmemT : ∀ k : ℕ,
      k ∈ T ↔ (k < l.length ∧ 1 ≤ k ∧ ∃ h : k < l.length, G.Adj v (l[k]'h)) := by
    intro k
    rw [hT, Finset.mem_filter, Finset.mem_range]
  have hne : T.Nonempty := ⟨k0, (hmemT k0).mpr ⟨hk0, hk01, hk0, hk0adj⟩⟩
  obtain ⟨hlt, h1, _, hadj⟩ := (hmemT _).mp (Finset.max'_mem T hne)
  refine ⟨T.max' hne, hlt, h1, hadj, ?_⟩
  intro m hm hgt hadjm
  have hle : m ≤ T.max' hne := Finset.le_max' T m ((hmemT m).mpr ⟨hm, by omega, hm, hadjm⟩)
  omega

/-- From a vertex `v` outside `R₀` that misses `b₀` and sees an interior vertex of `R₀`, build an
induced path from `v` to `b₀` along the tail of `R₀` starting at its last neighbour of `v`. -/
private theorem exists_tail_path_to_right {V : Type*} (G : SimpleGraph V)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hR0 : IsPathFrom G R₀ a₀ b₀)
    (hR0S : ∀ w ∈ R₀, w ∉ A ∪ B ∪ C)
    (hantiint : G.IsAntiCompleteBetween {w : V | w ∈ interior R₀} (A ∪ B ∪ C))
    (hlen4 : 4 ≤ R₀.length)
    {v : V} (hvABC : v ∉ A ∪ B ∪ C) (hvR0 : v ∉ R₀)
    (hb : ¬ G.Adj v b₀) (hint : ∃ x ∈ interior R₀, G.Adj v x) :
    ∃ Q : List V, IsPathFrom G Q v b₀ ∧
      (∀ w ∈ Q, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V)) ∧
      G.IsAntiCompleteBetween {w : V | w ∈ interior Q} (A ∪ B ∪ C) := by
  have hjlt : R₀.length - 1 < R₀.length := by omega
  have ha0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hR0.head?_eq (by omega)
  have hb0 : R₀[R₀.length - 1]'hjlt = b₀ := getElem_last_of_getLast? hR0.getLast?_eq (by omega)
  have ha0mem : a₀ ∈ R₀ := List.mem_of_mem_head? hR0.head?_eq
  obtain ⟨x, hxint, hvx⟩ := hint
  obtain ⟨k0, hk0, hk01, -, hk0x⟩ := exists_getElem_of_mem_interior hR0.isPathList hxint
  have hk0adj : G.Adj v (R₀[k0]'hk0) := by rw [hk0x]; exact hvx
  obtain ⟨i, hilt, hi1, hiadj, hmax⟩ := exists_max_adj G v R₀ k0 hk0 hk01 hk0adj
  have hi2 : i + 2 ≤ R₀.length := by
    by_contra hcon
    refine hb ?_
    have hii : (R₀[i]'hilt) = b₀ := by
      rw [getElem_eq_of_eq hilt hjlt (by omega)]
      exact hb0
    rw [← hii]; exact hiadj
  have hij : i < R₀.length - 1 := by omega
  let tail := (R₀.drop i).take (R₀.length - 1 - i + 1)
  have hvQ0 : v ∉ tail := fun hh =>
    hvR0 (List.mem_of_mem_drop (List.mem_of_mem_take hh))
  have hadjQ0 : ∀ y ∈ tail, (G.Adj v y ↔ y = R₀[i]'hilt) := by
    intro y hy
    obtain ⟨k, hk, hk1, -, hky⟩ := (mem_slice_iff R₀ (le_of_lt hij) hjlt).mp hy
    constructor
    · intro hadj
      have hkeq : k = i := by
        by_contra hnee
        exact hmax k hk (by omega) (by rw [hky]; exact hadj)
      rw [← hky, getElem_eq_of_eq hk hilt hkeq]
    · intro hyi
      rw [hyi]; exact hiadj
  have hQ : IsPathFrom G (v :: tail) v b₀ := by
    have hslice := isPathFrom_slice hR0.isPathList hij hjlt
    have hcons := isPathFrom_cons_of_unique_adj hslice hvQ0 hadjQ0
    rw [hb0] at hcons
    exact hcons
  refine ⟨v :: tail, hQ, ?_, ?_⟩
  · intro w hw hcon
    rcases List.mem_cons.mp hw with rfl | hwQ
    · rcases hcon with h | h
      · exact hvABC h
      · exact hvR0 (by rw [(h : w = a₀)]; exact ha0mem)
    · have hwR : w ∈ R₀ := List.mem_of_mem_drop (List.mem_of_mem_take hwQ)
      rcases hcon with h | h
      · exact hR0S w hwR h
      · obtain ⟨k, hk, hk1, -, hkw⟩ := (mem_slice_iff R₀ (le_of_lt hij) hjlt).mp hwQ
        have hne0 : (R₀[k]'hk) ≠ (R₀[0]'(by omega)) :=
          path_ne_of_ne_index hR0.isPathList hk (by omega) (by omega)
        exact hne0 (by rw [hkw, (h : w = a₀), ← ha0])
  · intro w hw
    obtain ⟨hwmem, hwv, hwb⟩ := (mem_interior_iff_of_pathFrom hQ).mp hw
    have hwQ : w ∈ tail := by
      rcases List.mem_cons.mp hwmem with h | h
      · exact absurd h hwv
      · exact h
    obtain ⟨k, hk, hk1, hk2, hkw⟩ := (mem_slice_iff R₀ (le_of_lt hij) hjlt).mp hwQ
    have hkne : k ≠ R₀.length - 1 := by
      intro hcon
      exact hwb (by rw [← hkw, getElem_eq_of_eq hk hjlt hcon]; exact hb0)
    have hwint : w ∈ interior R₀ := by
      rw [← hkw]
      exact getElem_mem_interior hR0.isPathList hk (by omega) (by omega)
    exact hantiint hwint

/-- Let `a₀-R₀-b₀` be a banister of length at least three of a step-connected strip, and let `v` be
outside the staircase with a neighbour in the strip. If `v` sees `a₀`, misses `b₀`, and has a
neighbour in the interior of `R₀`, then `v` is `B`-complete or a left star. -/
theorem vertexComplete_B_or_leftStar_of_adj_interior {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hS : StepConnected G A C B) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hlen : 3 ≤ pathLength R₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (hvS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀)
    (hint : ∃ x ∈ interior R₀, G.Adj v x) :
    VertexComplete G v B ∨ IsLeftStar G A C B v := by
  classical
  obtain ⟨hR0, hR0S, -, -, hantiint⟩ := id hban
  have hlen4 : 4 ≤ R₀.length := by rw [pathLength] at hlen; omega
  have hjlt : R₀.length - 1 < R₀.length := by omega
  have ha0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hR0.head?_eq (by omega)
  have hb0 : R₀[R₀.length - 1]'hjlt = b₀ := getElem_last_of_getLast? hR0.getLast?_eq (by omega)
  have ha0mem : a₀ ∈ R₀ := List.mem_of_mem_head? hR0.head?_eq
  have hb0mem : b₀ ∈ R₀ := List.mem_of_mem_getLast? hR0.getLast?_eq
  have hvABC : v ∉ A ∪ B ∪ C := fun h => hv (Set.mem_union_right _ h)
  have hvR0 : v ∉ R₀ := fun h => hv (Set.mem_union_left _ h)
  have ha0b0 : a₀ ≠ b₀ := by
    rw [← ha0, ← hb0]
    exact path_ne_of_ne_index hR0.isPathList (by omega) hjlt (by omega)
  obtain ⟨Q, hQ, hQavoid, hQint⟩ :=
    exists_tail_path_to_right G hR0 hR0S hantiint hlen4 hvABC hvR0 hb hint
  have hP : IsPathFrom G [v, a₀] v a₀ := ⟨isPathList_pair ha, by simp, by simp⟩
  have hPavoid : ∀ w ∈ [v, a₀], w ∉ (A ∪ B ∪ C) ∪ ({b₀} : Set V) := by
    intro w hw hcon
    have hw' : w = v ∨ w = a₀ := by simpa using hw
    rcases hw' with rfl | rfl
    · rcases hcon with h | h
      · exact hvABC h
      · exact hvR0 (by rw [(h : w = b₀)]; exact hb0mem)
    · rcases hcon with h | h
      · exact hR0S w ha0mem h
      · exact ha0b0 h
  have hPQint : G.IsAntiCompleteBetween
      ({w : V | w ∈ interior [v, a₀]} ∪ {w : V | w ∈ interior Q}) (A ∪ B ∪ C) := by
    rintro w (hw | hw)
    · exact absurd hw (by simp [interior])
    · exact hQint hw
  exact vertexComplete_B_or_isLeftStar_of_paths G hG hK4 A C B hS a₀ b₀ R₀ hban v
    hvABC hvS hb [v, a₀] Q hP hPavoid hQ hQavoid hPQint

end PaperLib.PerfectGraph
