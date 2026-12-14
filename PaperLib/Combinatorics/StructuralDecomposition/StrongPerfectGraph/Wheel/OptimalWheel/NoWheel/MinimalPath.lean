/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# A path of minimum length

A path from `z` to a set `A` whose vertices avoid a forbidden set, and whose interior avoids `Y` and
has no `Y`-complete vertex, can be shortened at its first vertex with a neighbour in `A`. So we may
assume that no vertex of the path before the last two has a neighbour in `A`.

## Main results

* `exists_min_clean_path`: the shortened path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Truncating a clean path at the first vertex adjacent to `a ∈ A` and appending `a` gives a
strictly shorter clean path ending at `a`. -/
private theorem shorten_clean_path {Y A F : Set V} {z v : V} (hzA : z ∉ A)
    (hAF : ∀ a ∈ A, a ∉ F) {S : List V} (hSpath : IsPathFrom G S z v)
    (hSF : ∀ u ∈ S, u ∉ F)
    (hSint : ∀ u ∈ interior S, u ∉ Y ∧ ¬ VertexComplete G u Y)
    {i : ℕ} (hi : i + 2 < S.length) {a : V} (haA : a ∈ A)
    (hadj : G.Adj (S[i]'(by omega)) a)
    (hnoearlier : ∀ (j : ℕ) (hj : j < S.length), j < i → ¬ G.Adj (S[j]'hj) a) :
    let S' := S.take (i + 1) ++ [a]
    IsPathFrom G S' z a ∧ 2 ≤ S'.length ∧ S'.length < S.length ∧
      (∀ u ∈ S', u ∉ F) ∧ (∀ u ∈ interior S', u ∉ Y ∧ ¬ VertexComplete G u Y) := by
  have hS0 : S[0]'(by omega) = z := getElem_zero_of_head? hSpath.2.1 (by omega)
  have hnd : S.Nodup := hSpath.1.nodup
  have htake : IsPathFrom G (S.take (i + 1)) z (S[i]'(by omega)) := by
    refine ⟨isPathList_take hSpath.1 (by omega), ?_, ?_⟩
    · rw [List.head?_take, ite_eq_right (by omega)]
      exact hSpath.2.1
    · rw [List.getLast?_take, ite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem (show i < S.length by omega),
        Option.some_or]
  have htakelen : (S.take (i + 1)).length = i + 1 := by
    simp only [List.length_take]; omega
  have hmemtake : ∀ u ∈ S.take (i + 1), ∃ j, ∃ hj : j < S.length, j ≤ i ∧ S[j]'hj = u := by
    intro u hu
    obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hu
    rw [htakelen] at hj
    exact ⟨j, by omega, by omega, by rw [← hju, List.getElem_take]⟩
  have haNotTake : a ∉ S.take (i + 1) := by
    intro hmem
    obtain ⟨j, hj, hji, hju⟩ := hmemtake a hmem
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hzA (by rw [← hju, hS0] at haA; exact haA)
    · have hadj' := path_adj_succ hSpath.1 (i := j - 1) (by omega)
      have he : S[j - 1 + 1]'(by omega) = a :=
        (hnd.getElem_inj_iff.mpr (show j - 1 + 1 = j by omega)).trans hju
      rw [he] at hadj'
      exact hnoearlier (j - 1) (by omega) (by omega) hadj'
  have hglue : IsPathFrom G (S.take (i + 1) ++ [a]) z a := by
    refine glue_path htake ⟨isPathList_singleton G a, rfl, rfl⟩ ?_ ?_
    · intro u hu hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact haNotTake (hmem ▸ hu)
    · intro u hu b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      obtain ⟨j, hj, hji, hju⟩ := hmemtake u hu
      rcases Nat.lt_or_ge j i with hlt | hge
      · constructor
        · intro hcon
          exact absurd (hb ▸ hcon) (hju ▸ hnoearlier j hj hlt)
        · rintro ⟨hcon, -⟩
          exfalso
          have := hnd.getElem_inj_iff.mp (hju.trans hcon)
          omega
      · have hje : j = i := by omega
        have : u = S[i]'(by omega) := by
          rw [← hju]
          exact hnd.getElem_inj_iff.mpr hje
        rw [this, hb]
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hadj⟩
  have hlen'' : (S.take (i + 1) ++ [a]).length = i + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, htakelen]
  refine ⟨hglue, by omega, by omega, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu' | hu'
    · exact hSF u (List.take_subset _ _ hu')
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      exact hu' ▸ hAF a haA
  · intro u hu
    rw [mem_interior_iff_of_pathFrom hglue] at hu
    obtain ⟨huS, huz, hua⟩ := hu
    have huT : u ∈ S.take (i + 1) := by
      rcases List.mem_append.mp huS with h' | h'
      · exact h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        exact absurd h' hua
    obtain ⟨j, hj, hji, hju⟩ := hmemtake u huT
    refine hSint u ((mem_interior_iff_of_pathFrom hSpath).mpr ⟨hju ▸ List.getElem_mem hj,
      huz, ?_⟩)
    intro he
    have hlast : S[S.length - 1]'(by omega) = v :=
      getElem_last_of_getLast? hSpath.2.2 (by omega)
    have := hnd.getElem_inj_iff.mp (hju.trans (he.trans hlast.symm))
    omega

/-- Let `T` be a path with at least two vertices from `z ∉ A` to a vertex of `A`, avoiding `F`,
whose interior has no vertex in `Y` and no `Y`-complete vertex. Suppose `A` and `F` are disjoint.
Then there is a path `S` with the same properties, ending in `A`, such that no vertex of `S` before
the last two has a neighbour in `A`. -/
theorem exists_min_clean_path (Y A F : Set V) (z : V) (hzA : z ∉ A) (hAF : ∀ a ∈ A, a ∉ F)
    (T : List V) (w : V) (hT2 : 2 ≤ T.length)
    (hpath : IsPathFrom G T z w) (hwA : w ∈ A)
    (havoid : ∀ v ∈ T, v ∉ F)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y) :
    ∃ (S : List V) (v : V),
      2 ≤ S.length ∧ IsPathFrom G S z v ∧ v ∈ A ∧
      (∀ u ∈ S, u ∉ F) ∧
      (∀ u ∈ interior S, u ∉ Y ∧ ¬ VertexComplete G u Y) ∧
      (∀ (i : ℕ) (hi : i + 2 < S.length),
        VertexAnticomplete G (S[i]'(by omega)) A) := by
  classical
  let Good : List V → Prop := fun S =>
    (∃ v, IsPathFrom G S z v ∧ v ∈ A) ∧ 2 ≤ S.length ∧ (∀ u ∈ S, u ∉ F) ∧
      (∀ u ∈ interior S, u ∉ Y ∧ ¬ VertexComplete G u Y)
  have hex : ∃ n : ℕ, ∃ S : List V, Good S ∧ S.length = n :=
    ⟨T.length, T, ⟨⟨w, hpath, hwA⟩, hT2, havoid, hint⟩, rfl⟩
  obtain ⟨S, hS, hSlen⟩ := Nat.find_spec hex
  have hmin : ∀ S' : List V, Good S' → S.length ≤ S'.length := by
    intro S' hS'
    rw [hSlen]
    exact Nat.find_min' hex ⟨S', hS', rfl⟩
  obtain ⟨⟨v, hSpath, hvA⟩, hS2, hSF, hSint⟩ := hS
  refine ⟨S, v, hS2, hSpath, hvA, hSF, hSint, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi a haA hadj
    obtain ⟨hglue, hlen2, hlt, hF', hint'⟩ :=
      shorten_clean_path hzA hAF hSpath hSF hSint hi haA hadj
        (fun j _ hji => ih j hji (by omega) a haA)
    have := hmin _ ⟨⟨a, hglue, haA⟩, hlen2, hF', hint'⟩
    omega

end PaperLib.PerfectGraph
