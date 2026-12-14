/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleArc
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.OddPathCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# No complete vertex next to the start of a path

Let `G` be in `F₁₁`, let `X` be anticonnected, and let `p₁-⋯-pₙ` with `n ≥ 4` be a path
avoiding `X` whose ends are `X`-complete and whose internal vertices are not. This file shows that
no `X`-complete vertex `y` outside `X` and off the path is adjacent to both `p₁` and `p₂`. Let `Q`
be an antipath joining `p₂` and `p₃` with interior in `X`. It closes into an antihole through `pₙ`,
so `Q` has length two, and its middle vertex `x` is nonadjacent to `p₂` and `p₃`. Let `i > 1` be
smallest with `x` adjacent to `pᵢ`. Then `x-p₁-⋯-pᵢ-x` is a hole of length at least six, and `y` is
adjacent to the three consecutive vertices `x, p₁, p₂` of it. This is impossible in `F₁₁`.

## Main results

* `not_exists_complete_adj_first_edge`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Produces a vertex `x ∈ X` adjacent to neither `p[1]` nor `p[2]` by closing an antipath from
`p[1]` to `p[2]` through `pₙ`. -/
private theorem exists_X_nonadj_second_third {G : SimpleGraph V} (hG : InF11 G)
    {X : Set V} (hX : AnticonnectedSet G X) {p : List V} {pₙ : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hodd5 : 5 ≤ p.length)
    (hPn : (p[p.length - 1]'(by omega)) = pₙ) (hpₙX : VertexComplete G pₙ X)
    (hint : ∀ w ∈ interior p, ¬ VertexComplete G w X) :
    ∃ x ∈ X, ¬ G.Adj (p[1]'(by omega)) x ∧ ¬ G.Adj (p[2]'(by omega)) x := by
  have hnd : p.Nodup := hp.nodup
  have hadj : ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length),
      (G.Adj (p[i]'hi) (p[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) :=
    fun i j hi hj => hp.adj_iff hi hj
  have hp2nc : ∃ w ∈ X, ¬ G.Adj (p[1]'(by omega)) w := by
    by_contra hc; push Not at hc
    exact hint _ (getElem_mem_interior hp (by omega) (by omega) (by omega)) hc
  have hp3nc : ∃ w ∈ X, ¬ G.Adj (p[2]'(by omega)) w := by
    by_contra hc; push Not at hc
    exact hint _ (getElem_mem_interior hp (by omega) (by omega) (by omega)) hc
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hX
    (hpX _ (List.getElem_mem (by omega))) (hpX _ (List.getElem_mem (by omega))) hp2nc hp3nc
  have hQ' : IsPathFrom Gᶜ Q (p[1]'(by omega)) (p[2]'(by omega)) := hQ
  have hQ12 : p[1]'(by omega) ≠ p[2]'(by omega) := fun h => by
    have := hnd.getElem_inj_iff.mp h; omega
  have hQlen1 : pathLength Q ≠ 1 := fun h1 =>
    (isPathFrom_ends_adj_of_length_one hQ' h1).2 ((hadj 1 2 (by omega) (by omega)).mpr (Or.inl rfl))
  have hQlen0 : pathLength Q ≠ 0 := fun h0 => by
    have hl1 : Q.length = 1 := by
      have := pathLength.eq_1 Q; have := path_length_pos hQ'.isPathList; omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hl1
    rw [hw] at hQ'
    exact hQ12 ((by simpa using hQ'.head?_eq : w = p[1]'(by omega)).symm.trans
      (by simpa using hQ'.getLast?_eq : w = p[2]'(by omega)))
  have hQmem : ∀ w ∈ Q, w = p[1]'(by omega) ∨ w = p[2]'(by omega) ∨ w ∈ X := fun w hw => by
    by_cases h1 : w = p[1]'(by omega)
    · exact Or.inl h1
    by_cases h2 : w = p[2]'(by omega)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hQint w ((mem_interior_iff_of_pathFrom hQ').mpr ⟨hw, h1, h2⟩)))
  have hpnQ : pₙ ∉ Q := fun hw => by
    rcases hQmem pₙ hw with h | h | h
    · rw [← hPn] at h; have := hnd.getElem_inj_iff.mp h; omega
    · rw [← hPn] at h; have := hnd.getElem_inj_iff.mp h; omega
    · exact hpX pₙ (by rw [← hPn]; exact List.getElem_mem _) h
  have hanti : IsHoleList Gᶜ (pₙ :: Q) := by
    refine isHoleList_of_path_add_vertex hQ' (by omega) ⟨?_, ?_⟩ ⟨?_, ?_⟩ hpnQ
      (fun w hw h => h.2 (hpₙX w (hQint w hw)))
    · rw [← hPn]; intro h; have := hnd.getElem_inj_iff.mp h; omega
    · rw [← hPn]; intro h; rw [hadj (p.length - 1) 1 (by omega) (by omega)] at h; omega
    · rw [← hPn]; intro h; have := hnd.getElem_inj_iff.mp h; omega
    · rw [← hPn]; intro h; rw [hadj (p.length - 1) 2 (by omega) (by omega)] at h; omega
  have hQ2eq : pathLength Q = 2 := by
    have h4 := hG.2 (pₙ :: Q) hanti
    rw [holeLength_cons pₙ hQ'.isPathList.ne_nil] at h4; omega
  have hQ3 : Q.length = 3 := by
    have := pathLength.eq_1 Q; have := path_length_pos hQ'.isPathList; omega
  obtain ⟨a, x, b, hQeq⟩ := length_eq_three hQ3
  subst hQeq
  have hQa : a = p[1]'(by omega) := by simpa using hQ'.head?_eq
  have hQb : b = p[2]'(by omega) := by simpa using hQ'.getLast?_eq
  have hcadj1 : Gᶜ.Adj a x := (hQ'.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)
  have hcadj2 : Gᶜ.Adj b x := (hQ'.adj_iff (i := 2) (j := 1) (by simp) (by simp)).mpr (Or.inr rfl)
  exact ⟨x, hQint x (by simp [interior]), by rw [← hQa]; exact hcadj1.2,
    by rw [← hQb]; exact hcadj2.2⟩

/-- From a vertex `x ∈ X` adjacent to `p₁` and `pₙ` but neither `p₂` nor `p₃`, builds a hole of
length at least six containing `x, p₁, p₂` consecutively. -/
private theorem exists_long_hole_with_prefix {G : SimpleGraph V} (hG : InF11 G)
    {X : Set V} {p : List V} {p₁ p₂ pₙ x : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hodd5 : 5 ≤ p.length)
    (hP0 : (p[0]'(by omega)) = p₁) (hP1 : (p[1]'(by omega)) = p₂)
    (hPn : (p[p.length - 1]'(by omega)) = pₙ)
    (hxX : x ∈ X) (hp₁X : VertexComplete G p₁ X) (hpₙX : VertexComplete G pₙ X)
    (hxa2 : ¬ G.Adj (p[1]'(by omega)) x) (hxb3 : ¬ G.Adj (p[2]'(by omega)) x) :
    ∃ h : List V, IsHoleList G h ∧ 6 ≤ holeLength h ∧
      ∃ r : ℕ, ∃ hr : 3 ≤ (h.rotate r).length,
        (h.rotate r)[0]'(by omega) = x ∧ (h.rotate r)[1]'(by omega) = p₁ ∧
        (h.rotate r)[2]'(by omega) = p₂ := by
  classical
  have hpos : 0 < p.length := by omega
  have hgc : ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length), i = j →
      (p[i]'hi) = (p[j]'hj) := fun _ _ _ _ h => by subst h; rfl
  have hexk : ∃ k : ℕ, ∃ h : k < p.length, 1 ≤ k ∧ G.Adj x (p[k]'h) :=
    ⟨p.length - 1, by omega, by omega, by rw [hPn]; exact (hpₙX x hxX).symm⟩
  obtain ⟨k, hk, hk1, hxk, hkmin⟩ :
      ∃ k : ℕ, ∃ h : k < p.length, 1 ≤ k ∧ G.Adj x (p[k]'h) ∧
        ∀ (m : ℕ) (hm : m < p.length), 1 ≤ m → G.Adj x (p[m]'hm) → k ≤ m := by
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hexk
    exact ⟨Nat.find hexk, h1, h2, h3, fun m hm hm1 hm2 => Nat.find_min' hexk ⟨hm, hm1, hm2⟩⟩
  have hk3 : 3 ≤ k := by
    by_contra hc
    rcases (by omega : k = 1 ∨ k = 2) with h | h
    · exact hxa2 (by rw [← hgc k 1 hk (by omega) h]; exact hxk.symm)
    · exact hxb3 (by rw [← hgc k 2 hk (by omega) h]; exact hxk.symm)
  have htakelen : (p.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have htakefrom : IsPathFrom G (p.take (k + 1)) (p[0]'hpos) (p[k]'hk) :=
    ⟨isPathList_take hp (by omega),
      by rw [List.head?_take, ite_eq_right (by omega), List.head?_eq_getElem?,
        List.getElem?_eq_getElem hpos],
      by rw [List.getLast?_take, ite_eq_right (by omega)]
         simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hk, Option.some_or]⟩
  have hhole : IsHoleList G (x :: p.take (k + 1)) := by
    refine isHoleList_of_path_add_vertex htakefrom (by rw [pathLength.eq_1, htakelen]; omega)
      (by rw [hP0]; exact (hp₁X x hxX).symm) hxk
      (fun h => hpX x (List.take_subset _ _ h) hxX) fun w hw hadjxw => ?_
    obtain ⟨hwmem, hw0, hwk⟩ := (mem_interior_iff_of_pathFrom htakefrom).mp hw
    obtain ⟨t, ht, htw⟩ := List.getElem_of_mem hwmem
    have htk : t < k + 1 := by rw [htakelen] at ht; omega
    have htv : (p[t]'(by omega)) = w := by rw [← List.getElem_take (i := t)]; exact htw
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h1
      · exact absurd (by rw [← htw, List.getElem_take]; exact hgc t 0 (by omega) hpos h0) hw0
      · exact h1
    have htne : t ≠ k := fun h =>
      hwk (by rw [← htw, List.getElem_take]; exact hgc t k (by omega) hk h)
    have := hkmin t (by omega) ht1 (by rw [htv]; exact hadjxw)
    omega
  have hlenhole : holeLength (x :: p.take (k + 1)) = k + 2 := by
    rw [holeLength, List.length_cons, htakelen]
  have hhole6 : 6 ≤ holeLength (x :: p.take (k + 1)) := by
    obtain ⟨m, hm⟩ := hG.isBerge.even_of_isHoleList hhole; omega
  refine ⟨x :: p.take (k + 1), hhole, hhole6, 0,
    by rw [List.rotate_zero, List.length_cons, htakelen]; omega, ?_, ?_, ?_⟩
  · simp [List.rotate_zero]
  · simp only [List.rotate_zero, List.getElem_cons_succ, List.getElem_take, hP0]
  · simp only [List.rotate_zero, List.getElem_cons_succ, List.getElem_take, hP1]

/-- Let `G` be in `F₁₁`, let `X` be anticonnected, and let `p₁-⋯-pₙ` be a path with `n
≥ 4` that avoids `X`, whose ends are `X`-complete and whose internal vertices are not. Then no
`X`-complete vertex outside `X` and off the path is adjacent to both `p₁` and `p₂`. This is
statement 24.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem not_exists_complete_adj_first_edge [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (X : Set V) (hX : AnticonnectedSet G X)
    (p : List V) (p₁ p₂ pₙ : V)
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hn : 4 ≤ p.length)
    (hhead : p.head? = some p₁) (hsnd : p.tail.head? = some p₂)
    (hlast : p.getLast? = some pₙ)
    (hp₁X : VertexComplete G p₁ X) (hpₙX : VertexComplete G pₙ X)
    (hint : ∀ w ∈ interior p, ¬ VertexComplete G w X) :
    ¬ ∃ y : V, y ∉ X ∧ y ∉ p ∧ VertexComplete G y X ∧ G.Adj y p₁ ∧ G.Adj y p₂ := by
  classical
  rintro ⟨y, hyX, hyp, hyXc, hyp₁, hyp₂⟩
  have hpos : 0 < p.length := by omega
  have hP0 : (p[0]'hpos) = p₁ := getElem_zero_of_head? hhead hpos
  have hPn : (p[p.length - 1]'(by omega)) = pₙ := getElem_last_of_getLast? hlast hpos
  have hP1 : (p[1]'(by omega)) = p₂ := by
    have h := hsnd
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)] at h
    have h' : (p.tail[0]'(by rw [List.length_tail]; omega)) = p₂ := Option.some_inj.mp h
    rw [← h']; simp [List.getElem_tail]
  have hends : ∀ (k : ℕ) (hk : k < p.length), VertexComplete G (p[k]'hk) X →
      k = 0 ∨ k = p.length - 1 := fun k hk hcomp => by
    by_contra hcon; push Not at hcon
    exact hint _ (getElem_mem_interior hp hk (by omega) (by omega)) hcomp
  have hnotodd : ¬ Odd (pathLength p) := fun hodd => by
    obtain ⟨a, hamem, b, hbmem, hab, haX, hbX⟩ :=
      exists_edgeComplete_of_odd_path G hG p p₁ pₙ ⟨hp, hhead, hlast⟩ hodd X hX hp₁X hpₙX
    obtain ⟨i, hi, hia⟩ := List.getElem_of_mem hamem
    obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hbmem
    have hie := hends i hi (by rw [hia]; exact haX)
    have hje := hends j hj (by rw [hjb]; exact hbX)
    have hadjij := (hp.adj_iff hi hj).mp (by rw [hia, hjb]; exact hab)
    omega
  have hodd5 : 5 ≤ p.length := by
    have hpe := pathLength.eq_1 p
    rcases Nat.even_or_odd (pathLength p) with ⟨m, hm⟩ | ho
    · omega
    · exact absurd ho hnotodd
  obtain ⟨x, hxX, hxa2, hxb3⟩ :=
    exists_X_nonadj_second_third hG hX hp hpX hodd5 hPn hpₙX hint
  obtain ⟨h, hhole, hhole6, r, hr, hr0, hr1, hr2⟩ :=
    exists_long_hole_with_prefix hG hp hpX hodd5 hP0 hP1 hPn hxX hp₁X hpₙX hxa2 hxb3
  exact hG.inF10.not_exists_adj_consecutive hhole hhole6
    ⟨y, x, p₁, p₂, ⟨r, prefix_three hr hr0 hr1 hr2⟩, hyXc x hxX, hyp₁, hyp₂⟩

end PaperLib.PerfectGraph
