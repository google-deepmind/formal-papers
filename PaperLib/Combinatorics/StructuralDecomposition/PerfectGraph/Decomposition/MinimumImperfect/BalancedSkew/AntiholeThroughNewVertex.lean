/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AdjoinVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# No odd antihole through the added vertex

Let `(A, B)` be a balanced skew partition and `B₁` an anticomponent of `B`. Add a new vertex `z`
adjacent exactly to `B₁`. This file shows that every antihole of the new graph through `z` has even
length. Exactly two vertices of the antihole other than `z` are nonadjacent to `z`, so the others
lie in `B₁`. An odd antihole would then give an odd antipath with ends in `A` and interior in `B₁`,
which balance forbids.

## Main results

* `even_holeLength_compl_adjoinVertex`: antiholes through the new vertex are even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Rewriting the index of a `getElem`. -/
private theorem getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : (l[a]'ha) = (l[b]'hb) := by
  subst h; rfl

/-- Deleting the adjoined vertex `Sum.inr ()` from an antihole of length at least five yields an
antipath in `G` with adjacent ends outside `B₁` and interior inside `B₁`. -/
private theorem exists_antipath_of_adjoinVertex_antihole {V : Type*}
    {G : SimpleGraph V} {B₁ : Set V} {d : List (V ⊕ Unit)}
    (hd : IsHoleList ((adjoinVertex G B₁)ᶜ) d) (hlen : 5 ≤ d.length)
    (hd0 : ∀ h : 0 < d.length, (d[0]'h) = Sum.inr ()) :
    ∃ x₀ y₀ : V, ∃ q₀ : List V,
      x₀ ∉ B₁ ∧ y₀ ∉ B₁ ∧ G.Adj x₀ y₀ ∧ IsPathFrom Gᶜ q₀ x₀ y₀ ∧
      q₀.length = d.length - 1 ∧ (∀ u ∈ interior q₀, u ∈ B₁) := by
  have hinl : ∀ t : V ⊕ Unit, (adjoinVertex G B₁).Adj (Sum.inr ()) t →
      ∃ w : V, t = Sum.inl w ∧ w ∈ B₁ := by
    rintro (a | u) h
    · exact ⟨a, rfl, h⟩
    · exact absurd h (adjoinVertex_not_adj_inr_inr G B₁ () u)
  have hnotz : ∀ t : V ⊕ Unit, t ≠ Sum.inr () → ∃ w : V, t = Sum.inl w := by
    rintro (a | u) h
    · exact ⟨a, rfl⟩
    · exact absurd (by cases u; rfl) h
  have hzx : ((adjoinVertex G B₁)ᶜ).Adj (d[0]'(by omega)) (d[1]'(by omega)) :=
    (hole_adj_head_iff hd hlen (by omega)).mpr (Or.inl rfl)
  have hzy : ((adjoinVertex G B₁)ᶜ).Adj (d[0]'(by omega)) (d[d.length - 1]'(by omega)) :=
    (hole_adj_head_iff hd hlen (by omega)).mpr (Or.inr rfl)
  rw [hd0 (by omega)] at hzx hzy
  obtain ⟨x₀, hx0⟩ := hnotz _ (fun h => hzx.1 h.symm)
  obtain ⟨y₀, hy0⟩ := hnotz _ (fun h => hzy.1 h.symm)
  have hx0nB₁ : x₀ ∉ B₁ := fun hmem => hzx.2 (by rw [hx0]; exact hmem)
  have hy0nB₁ : y₀ ∉ B₁ := fun hmem => hzy.2 (by rw [hy0]; exact hmem)
  have hother : ∀ (j : ℕ) (hj : j < d.length), j ≠ 1 → j ≠ d.length - 1 →
      (d[j]'hj) ≠ (Sum.inr () : V ⊕ Unit) → ∃ w : V, (d[j]'hj) = Sum.inl w ∧ w ∈ B₁ := by
    intro j hj hj1 hjn hjz
    have hne : (d[0]'(by omega)) ≠ (d[j]'hj) := by
      rw [hd0 (by omega)]; exact fun h => hjz h.symm
    have hadjG' : (adjoinVertex G B₁).Adj (d[0]'(by omega)) (d[j]'hj) := by
      by_contra hcon
      rcases (hole_adj_head_iff hd hlen hj).mp ⟨hne, hcon⟩ with h | h
      · exact hj1 h
      · exact hjn h
    rw [hd0 (by omega)] at hadjG'
    exact hinl _ hadjG'
  have hpath := isPathFrom_tail_of_isHoleList hd hlen
  have hqz : ∀ u ∈ d.tail, u ≠ (Sum.inr () : V ⊕ Unit) := fun u hu => by
    rw [hole_mem_tail_iff hd hlen u] at hu
    rw [← hd0 (by omega)]
    exact hu.2
  obtain ⟨q₀, hq₀, hq₀len⟩ := exists_eq_map_inl hqz
  have hpath0 : IsPathFrom Gᶜ q₀ x₀ y₀ := by
    rw [isPathFrom_compl_map_inl G B₁ q₀ x₀ y₀, ← hq₀, ← hx0, ← hy0]
    exact hpath
  have hintB₁ : ∀ u ∈ interior q₀, u ∈ B₁ := by
    intro u hu
    have hmapu : (Sum.inl u : V ⊕ Unit) ∈ interior d.tail := by
      rw [hq₀, interior_map]; exact List.mem_map_of_mem hu
    rw [hole_mem_interior_tail_iff hd hlen _] at hmapu
    obtain ⟨humem, hune0, hune1, hune2⟩ := hmapu
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem humem
    obtain ⟨w, hw, hwB₁⟩ := hother j hj
      (fun h => hune1 (hjeq.symm.trans (getElem_congr_idx d hj (by omega) h)))
      (fun h => hune2 (hjeq.symm.trans (getElem_congr_idx d hj (by omega) h)))
      (fun h => hune0 (hjeq.symm.trans (h.trans (hd0 (by omega)).symm)))
    exact (Sum.inl_injective (hjeq.symm.trans hw)) ▸ hwB₁
  have hadjxy : G.Adj x₀ y₀ := by
    have hne := hole_getElem_one_ne_last hd hlen
    have hnadj := hole_not_adj_getElem_one_last hd hlen
    have hG' : (adjoinVertex G B₁).Adj (d[1]'(by omega)) (d[d.length - 1]'(by omega)) := by
      by_contra hcon; exact hnadj ⟨hne, hcon⟩
    rw [hx0, hy0, adjoinVertex_adj_inl_inl] at hG'
    exact hG'
  exact ⟨x₀, y₀, q₀, hx0nB₁, hy0nB₁, hadjxy, hpath0, by rw [hq₀len]; exact List.length_tail, hintB₁⟩

/-- Every antihole of `G' = adjoinVertex G B₁`, that is, every hole of `(G')ᶜ`, that passes
through the new vertex `z = Sum.inr ()` has even length. -/
theorem even_holeLength_compl_adjoinVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B B₁ : Set V}
    (hAB : A ∪ B = Set.univ) (hbal : Balanced G A B)
    (hB₁ : IsAnticomponent G B B₁)
    {c : List (V ⊕ Unit)} (hc : IsHoleList ((adjoinVertex G B₁)ᶜ) c)
    (hz : (Sum.inr () : V ⊕ Unit) ∈ c) :
    Even (holeLength c) := by
  have := Fintype.ofFinite V
  classical
  by_contra hnoteven
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hnoteven
  have hc4 : 4 ≤ c.length := hc.four_le_length
  have hlen5 : 5 ≤ c.length := by
    have : holeLength c = c.length := rfl
    omega
  obtain ⟨m, hm, hmz⟩ := List.getElem_of_mem hz
  let d := c.rotate m
  have hd : IsHoleList ((adjoinVertex G B₁)ᶜ) d := isHoleList_rotate hc m
  have hdlen : d.length = c.length := List.length_rotate ..
  have hd0 : ∀ h : 0 < d.length, (d[0]'h) = Sum.inr () := fun h => by
    simp only [d, List.getElem_rotate]
    exact (getElem_congr_idx c _ hm
      (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hm)).trans hmz
  obtain ⟨x₀, y₀, q₀, hx0nB₁, hy0nB₁, hadjxy, hpath0, hq₀lenval, hintB₁⟩ :=
    exists_antipath_of_adjoinVertex_antihole hd (by omega) hd0
  have hcompl : G.IsCompleteBetween B₁ (B \ B₁) := complete_sdiff_of_isAnticomponent G hB₁
  have hq0 : (q₀[0]'(by omega)) = x₀ := getElem_zero_of_head? hpath0.head?_eq (by omega)
  have hqlast : (q₀[q₀.length - 1]'(by omega)) = y₀ :=
    getElem_last_of_getLast? hpath0.getLast?_eq (by omega)
  have hadj1 : Gᶜ.Adj (q₀[0]'(by omega)) (q₀[1]'(by omega)) :=
    path_adj_succ hpath0.isPathList (show 0 + 1 < q₀.length by omega)
  have hint1 : (q₀[1]'(by omega)) ∈ interior q₀ :=
    getElem_mem_interior hpath0.isPathList (by omega) (by omega) (by omega)
  have hadj2 : Gᶜ.Adj (q₀[q₀.length - 2]'(by omega)) (q₀[q₀.length - 1]'(by omega)) := by
    have h := path_adj_succ hpath0.isPathList (show (q₀.length - 2) + 1 < q₀.length by omega)
    rwa [getElem_congr_idx q₀ (show (q₀.length - 2) + 1 < q₀.length by omega)
      (show q₀.length - 1 < q₀.length by omega) (by omega)] at h
  have hint2 : (q₀[q₀.length - 2]'(by omega)) ∈ interior q₀ :=
    getElem_mem_interior hpath0.isPathList (by omega) (by omega) (by omega)
  have hx₀notB : x₀ ∉ B := fun hxB => by
    have hadj := hcompl (hintB₁ _ hint1) ⟨hxB, hx0nB₁⟩
    rw [hq0] at hadj1
    exact hadj1.2 hadj.symm
  have hy₀notB : y₀ ∉ B := fun hyB => by
    have hadj := hcompl (hintB₁ _ hint2) ⟨hyB, hy0nB₁⟩
    rw [hqlast] at hadj2
    exact hadj2.2 hadj
  have hx₀A : x₀ ∈ A := (hAB ▸ Set.mem_univ x₀ : x₀ ∈ A ∪ B).resolve_right hx₀notB
  have hy₀A : y₀ ∈ A := (hAB ▸ Set.mem_univ y₀ : y₀ ∈ A ∪ B).resolve_right hy₀notB
  have hodd : Odd (pathLength q₀) := by
    rw [Nat.odd_iff]
    have : pathLength q₀ = q₀.length - 1 := rfl
    have : holeLength c = c.length := rfl
    omega
  exact hbal.2 x₀ y₀ q₀ hx₀A hy₀A hadjxy hpath0 (fun u hu => hB₁.1 (hintB₁ u hu)) hodd

end PaperLib.PerfectGraph
