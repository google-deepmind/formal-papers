/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Moving a balanced pair

Let `(A, B)` be balanced and `C` outside `A ∪ B`. If `A` is connected, every vertex of `B` sees `A`,
and `A` is anticomplete to `C`, then `(C, B)` is balanced. If `B` is anticonnected, no vertex of `A`
is `B`-complete, and `B` is complete to `C`, then `(A, C)` is balanced.

## Main results

* `balanced_transfer`: the two transfers

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.7)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper facts about paths -/

section Helpers

variable {V : Type*}

/-- The interior of a path on at least three vertices is itself a path, running from the
second vertex to the second-from-last. -/
private theorem isPathFrom_interior' {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) (h3 : 3 ≤ p.length) :
    IsPathFrom G (interior p) (p[1]'(by omega)) (p[p.length - 2]'(by omega)) := by
  have hd : IsPathList G (p.drop 1) := isPathList_drop hp (by omega)
  have ht : IsPathList G ((p.drop 1).take (p.length - 2)) :=
    isPathList_take hd (by omega)
  have hkey : p.length - 2 - 1 + 1 = p.length - 2 := by omega
  have hh := head?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)
  have hl := getLast?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)
  rw [hkey] at hh hl
  exact ⟨by rw [interior_eq_drop_take]; exact ht,
    by rw [interior_eq_drop_take]; exact hh,
    by rw [interior_eq_drop_take]; exact hl⟩

/-- A four-element list with the three consecutive edges present and the three
non-consecutive pairs absent is a path. -/
private theorem isPathList_four' {G : SimpleGraph V} {a b c d : V}
    (hnd : [a, b, c, d].Nodup)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj b d) :
    IsPathList G [a, b, c, d] := by
  have key : ∀ i j : ℕ, i < 4 → j < 4 →
      ∀ (hi : i < [a, b, c, d].length) (hj : j < [a, b, c, d].length),
        (G.Adj ([a, b, c, d][i]'hi) ([a, b, c, d][j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi4 hj4
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by first | omega | tauto)
      | exact iff_of_true h1 (by first | omega | tauto)
      | exact iff_of_true h2 (by first | omega | tauto)
      | exact iff_of_true h3 (by first | omega | tauto)
      | exact iff_of_true h1.symm (by first | omega | tauto)
      | exact iff_of_true h2.symm (by first | omega | tauto)
      | exact iff_of_true h3.symm (by first | omega | tauto)
      | exact iff_of_false n1 (by omega)
      | exact iff_of_false n2 (by omega)
      | exact iff_of_false n3 (by omega)
      | exact iff_of_false (fun h => n1 h.symm) (by omega)
      | exact iff_of_false (fun h => n2 h.symm) (by omega)
      | exact iff_of_false (fun h => n3 h.symm) (by omega)
  exact ⟨by simp, hnd, fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj⟩

/-- A list of length four has exactly four elements. -/
private theorem length_eq_four' {α : Type*} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- Characterizes complement edges between an antipath `P` with interior in `C` and the reversed
interior of an antipath `Q` with interior in `B`, when `B` is complete to `C`. -/
private theorem antipath_cross_adj_iff {G : SimpleGraph V} {B C : Set V}
    {u v : V} {P Q : List V} (huv' : u ≠ v) (hBC : G.IsCompleteBetween B C)
    (hP : IsAntipathFrom G P u v) (hPint : ∀ x ∈ interior P, x ∈ C)
    (hQ : IsAntipathFrom G Q u v) (hQint : ∀ x ∈ interior Q, x ∈ B) (hQ3 : 3 ≤ Q.length) :
    ∀ x ∈ P, ∀ y ∈ (interior Q).reverse,
      Gᶜ.Adj x y ↔
        (x = v ∧ y = Q[Q.length - 2]'(by omega)) ∨ (x = u ∧ y = Q[1]'(by omega)) := by
  have hQl : IsPathList Gᶜ Q := hQ.isPathList
  have hQ0 : Q[0]'(by omega) = u := getElem_zero_of_head? hQ.head?_eq (by omega)
  have hQn : Q[Q.length - 1]'(by omega) = v := getElem_last_of_getLast? hQ.getLast?_eq (by omega)
  intro x hx y hy
  obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hQl (List.mem_reverse.mp hy)
  have hA_u : Gᶜ.Adj u (Q[k]'hk) ↔ k = 1 := by
    rw [← hQ0, hQ.adj_iff (i := 0) (j := k) (by omega) hk]
    omega
  have hA_v : Gᶜ.Adj v (Q[k]'hk) ↔ k = Q.length - 2 := by
    rw [← hQn, hQ.adj_iff (i := Q.length - 1) (j := k) (by omega) hk]
    omega
  have hE1 : Q[k]'hk = Q[1]'(by omega) ↔ k = 1 := hQ.nodup.getElem_inj_iff
  have hE2 : Q[k]'hk = Q[Q.length - 2]'(by omega) ↔ k = Q.length - 2 := hQ.nodup.getElem_inj_iff
  by_cases hxu : x = u
  · rw [hxu]
    refine ⟨fun h => Or.inr ⟨rfl, hE1.mpr (hA_u.mp h)⟩, ?_⟩
    rintro (⟨hc, -⟩ | ⟨-, hc⟩)
    · exact absurd hc huv'
    · exact hA_u.mpr (hE1.mp hc)
  by_cases hxv : x = v
  · rw [hxv]
    refine ⟨fun h => Or.inl ⟨rfl, hE2.mpr (hA_v.mp h)⟩, ?_⟩
    rintro (⟨-, hc⟩ | ⟨hc, -⟩)
    · exact hA_v.mpr (hE2.mp hc)
    · exact absurd hc.symm huv'
  · have hxi : x ∈ interior P := (mem_interior_iff_of_pathFrom hP).mpr ⟨hx, hxu, hxv⟩
    have hGadj : G.Adj (Q[k]'hk) x := hBC (hQint _ (List.mem_reverse.mp hy)) (hPint x hxi)
    refine iff_of_false (fun hc => hc.2 hGadj.symm) ?_
    rintro (⟨hc, -⟩ | ⟨hc, -⟩)
    · exact hxv hc
    · exact hxu hc

end Helpers

/-! ### The second part of statement 2.7 of Chudnovsky, Robertson, Seymour and Thomas (2006) -/

section Transfer

variable {V : Type*}

/-- No odd antipath joins adjacent vertices of `A` through `C` under the transfer hypotheses. -/
private theorem not_odd_antipath_transfer {G : SimpleGraph V} (hG : IsBerge G)
    {A B C : Set V} (hbal : Balanced G A B) (hCB : ∀ c ∈ C, c ∉ B)
    (hBanti : AnticonnectedSet G B) (hnc : ∀ a ∈ A, ¬ VertexComplete G a B)
    (hBC : G.IsCompleteBetween B C) {u v : V} {P : List V}
    (huA : u ∈ A) (hvA : v ∈ A) (huv : G.Adj u v)
    (hP : IsAntipathFrom G P u v) (hPint : ∀ x ∈ interior P, x ∈ C)
    (hodd : Odd (pathLength P)) : False := by
  classical
  have huv' : u ≠ v := G.ne_of_adj huv
  have hPl : IsPathList Gᶜ P := hP.isPathList
  have hlen1 : P.length = pathLength P + 1 := length_eq_pathLength_add_one hPl
  have hoddm : pathLength P % 2 = 1 := Nat.odd_iff.mp hodd
  have hne1 : pathLength P ≠ 1 := fun h1 => (isPathFrom_ends_adj_of_length_one hP h1).2 huv
  have hP4 : 4 ≤ P.length := by omega
  have hu0 : P[0]'(by omega) = u := getElem_zero_of_head? hP.head?_eq (by omega)
  have hulast : P[P.length - 1]'(by omega) = v := getElem_last_of_getLast? hP.getLast?_eq (by omega)
  have huB : u ∉ B := fun huB => by
    have hadj : Gᶜ.Adj (P[0]'(by omega)) (P[1]'(by omega)) :=
      (hP.adj_iff (i := 0) (j := 1) (by omega) (by omega)).mpr (Or.inl rfl)
    rw [hu0] at hadj
    exact hadj.2 (hBC huB (hPint _ (getElem_mem_interior hPl (by omega) (by omega) (by omega))))
  have hvB : v ∉ B := fun hvB => by
    have hadj : Gᶜ.Adj (P[P.length - 1]'(by omega)) (P[P.length - 2]'(by omega)) :=
      (hP.adj_iff (i := P.length - 1)
          (j := P.length - 2) (by omega) (by omega)).mpr (Or.inr (by omega))
    rw [hulast] at hadj
    exact hadj.2 (hBC hvB (hPint _ (getElem_mem_interior hPl (by omega) (by omega) (by omega))))
  have hunb : ∃ x ∈ B, ¬ G.Adj u x := by
    by_contra hcon; push Not at hcon; exact hnc u huA hcon
  have hvnb : ∃ x ∈ B, ¬ G.Adj v x := by
    by_contra hcon; push Not at hcon; exact hnc v hvA hcon
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hBanti huB hvB hunb hvnb
  have hQeven : ¬ Odd (pathLength Q) := hbal.2 u v Q huA hvA huv hQ hQint
  have hQl : IsPathList Gᶜ Q := hQ.isPathList
  have hQpos : 0 < Q.length := path_length_pos hQl
  have hQlen1 : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQl
  have hQ2 : 2 ≤ Q.length := by
    by_contra hcon
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : Q.length = 1)
    have h1 : a = u := by simpa only [List.head?_cons, Option.some.injEq] using hQ.head?_eq
    have h2 : a = v := by
      simpa only [List.getLast?_singleton, Option.some.injEq] using hQ.getLast?_eq
    exact huv' (h1.symm.trans h2)
  have hQ3 : 3 ≤ Q.length := by
    by_contra hcon
    exact (isPathFrom_ends_adj_of_length_one hQ (by simp only [pathLength]; omega)).2 huv
  have hR : IsPathFrom Gᶜ (interior Q).reverse
      (Q[Q.length - 2]'(by omega)) (Q[1]'(by omega)) :=
    isPathFrom_reverse (isPathFrom_interior' hQl (by omega))
  have hdisj : ∀ x ∈ P, x ∉ (interior Q).reverse := by
    intro x hx hxR
    have hxB : x ∈ B := hQint x (List.mem_reverse.mp hxR)
    by_cases h1 : x = u
    · exact huB (h1 ▸ hxB)
    by_cases h2 : x = v
    · exact hvB (h2 ▸ hxB)
    exact hCB x (hPint x ((mem_interior_iff_of_pathFrom hP).mpr ⟨hx, h1, h2⟩)) hxB
  have hhole : IsHoleList Gᶜ (P ++ (interior Q).reverse) :=
    glue_hole hP hR hdisj (antipath_cross_adj_iff huv' hBC hP hPint hQ hQint hQ3) (by omega)
  have heven : Even (holeLength (P ++ (interior Q).reverse)) := hG.even_of_isHoleList_compl hhole
  have hlenhole : holeLength (P ++ (interior Q).reverse) = P.length + (Q.length - 2) := by
    simp only [holeLength, List.length_append, List.length_reverse, length_interior]
  rw [hlenhole] at heven
  have h1 : (P.length + (Q.length - 2)) % 2 = 0 := Nat.even_iff.mp heven
  have h2 : pathLength Q % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hQeven)
  omega

/-- A length-three path between nonadjacent vertices of `C` with interior in `A` reorders into a
length-three antipath between adjacent vertices of `A` with interior in `C`. -/
private theorem pathLength_ne_three_of_no_odd_antipath {G : SimpleGraph V} {A C : Set V}
    (part2 : ∀ (u v : V) (p : List V), u ∈ A → v ∈ A → G.Adj u v →
      IsAntipathFrom G p u v → (∀ x ∈ interior p, x ∈ C) → ¬ Odd (pathLength p))
    {u v : V} {P : List V} (huC : u ∈ C) (hvC : v ∈ C) (hnadj : ¬ G.Adj u v)
    (hP : IsPathFrom G P u v) (hPint : ∀ x ∈ interior P, x ∈ A) :
    pathLength P ≠ 3 := by
  intro h3
  have hPl : IsPathList G P := hP.isPathList
  have hl4 : P.length = 4 := by
    have := length_eq_pathLength_add_one hPl; omega
  obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four' hl4
  have hu0 : x0 = u := by simpa only [List.head?_cons, Option.some.injEq] using hP.head?_eq
  have hv3 : x3 = v := by
    simpa only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
      using hP.getLast?_eq
  have hnd : [x0, x1, x2, x3].Nodup := hP.nodup
  have e01 : G.Adj x0 x1 := (hP.adj_iff (i := 0) (j := 1) (by omega) (by omega)).mpr (Or.inl rfl)
  have e12 : G.Adj x1 x2 := (hP.adj_iff (i := 1) (j := 2) (by omega) (by omega)).mpr (Or.inl rfl)
  have e23 : G.Adj x2 x3 := (hP.adj_iff (i := 2) (j := 3) (by omega) (by omega)).mpr (Or.inl rfl)
  have n02 : ¬ G.Adj x0 x2 := fun h => by
    have := (hP.adj_iff (i := 0) (j := 2) (by omega) (by omega)).mp h; omega
  have n13 : ¬ G.Adj x1 x3 := fun h => by
    have := (hP.adj_iff (i := 1) (j := 3) (by omega) (by omega)).mp h; omega
  have n03 : ¬ G.Adj x0 x3 := by rw [hu0, hv3]; exact hnadj
  have hperm : [x0, x1, x2, x3].Perm [x1, x3, x0, x2] :=
    (List.Perm.swap x1 x0 [x2, x3]).trans
      ((((List.Perm.swap x3 x2 []).cons x0).cons x1).trans
        ((List.Perm.swap x3 x0 [x2]).cons x1))
  have hnd' : [x1, x3, x0, x2].Nodup := hperm.nodup_iff.mp hnd
  have d02 : x0 ≠ x2 := fun h => by subst h; simp at hnd
  have d03 : x0 ≠ x3 := fun h => by subst h; simp at hnd
  have d13 : x1 ≠ x3 := fun h => by subst h; simp at hnd
  have hAP : IsAntipathFrom G [x1, x3, x0, x2] x1 x2 := by
    refine ⟨isPathList_four' hnd' ⟨d13, n13⟩ ⟨Ne.symm d03, fun h => n03 h.symm⟩ ⟨d02, n02⟩
      (fun h => h.2 e01.symm) (fun h => h.2 e12) (fun h => h.2 e23.symm),
      by simp only [List.head?_cons],
      by simp only [List.getLast?_cons_cons, List.getLast?_singleton]⟩
  have hintAP : ∀ z ∈ interior [x1, x3, x0, x2], z ∈ C := by
    intro z hz
    have hzx : z = x3 ∨ z = x0 := by simpa [interior] using hz
    rcases hzx with rfl | rfl
    · rw [hv3]; exact hvC
    · rw [hu0]; exact huC
  have hx1A : x1 ∈ A := hPint _ (getElem_mem_interior hPl (k := 1) (by omega) (by omega) (by omega))
  have hx2A : x2 ∈ A := hPint _ (getElem_mem_interior hPl (k := 2) (by omega) (by omega) (by omega))
  exact part2 x1 x2 [x1, x3, x0, x2] hx1A hx2A e12 hAP hintAP ⟨1, by simp [pathLength]⟩

/-- A leap `(a, b)` in `B` for an odd path `P` with interior in `A` gives an odd path between
`a` and `b` with interior in `A`, contradicting balance of `(A, B)`. -/
private theorem false_of_leap_transfer {G : SimpleGraph V} {A B : Set V}
    (hbal : Balanced G A B) {P : List V} (hPl : IsPathList G P) (hP3 : 3 ≤ P.length)
    (hPB : ∀ w ∈ P, w ∉ B) (hPint : ∀ x ∈ interior P, x ∈ A)
    (hodd : Odd (pathLength P)) {a b : V} (haB : a ∈ B) (hbB : b ∈ B)
    (hleap : IsLeapForPath G P a b) : False := by
  obtain ⟨-, -, hab, hnab, hAd, hBd⟩ := hleap
  have hIP : IsPathFrom G (interior P) (P[1]'(by omega)) (P[P.length - 2]'(by omega)) :=
    isPathFrom_interior' hPl hP3
  have hsother : ∀ x ∈ interior P, x ≠ P[1]'(by omega) → ¬ G.Adj a x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hPl hx
    have hc := (hAd k hk).mp hadj
    exact hxne (by congr 1; omega)
  have htother : ∀ x ∈ interior P, x ≠ P[P.length - 2]'(by omega) → ¬ G.Adj b x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hPl hx
    have hc := (hBd k hk).mp hadj
    exact hxne (by congr 1; omega)
  have hW : IsPathFrom G (a :: (interior P ++ [b])) a b :=
    isPathFrom_cons_concat hIP ((hAd 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
      ((hBd (P.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))) hnab hab
      (fun h => hPB a (interior_subset h) haB) (fun h => hPB b (interior_subset h) hbB)
      hsother htother
  have hWlen : pathLength (a :: (interior P ++ [b])) = pathLength P := by
    rw [pathLength_cons_append_singleton, length_interior]
    simp only [pathLength]
    omega
  have hWint : ∀ x ∈ interior (a :: (interior P ++ [b])), x ∈ A := by
    intro x hx
    rw [show interior (a :: (interior P ++ [b])) = interior P by
      simp only [interior, List.tail_cons, List.dropLast_concat]] at hx
    exact hPint x hx
  exact hbal.1 a b _ haB hbB hnab hW hWint (by rw [hWlen]; exact hodd)

/-- The second transfer clause: if `(A, B)` is balanced, `B` is anticonnected, no vertex of `A`
is `B`-complete, and `B` is complete to `C`, then `(A, C)` is balanced. -/
private theorem balanced_transfer' [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {A B C : Set V}
    (hbal : Balanced G A B) (hC : C ⊆ (A ∪ B)ᶜ)
    (hBanti : AnticonnectedSet G B)
    (hnc : ∀ a ∈ A, ¬ VertexComplete G a B)
    (hBC : G.IsCompleteBetween B C) :
    Balanced G A C := by
  classical
  have hCB : ∀ c ∈ C, c ∉ B := fun c hc hcB => (hC hc) (Or.inr hcB)
  have part2 : ∀ (u v : V) (p : List V), u ∈ A → v ∈ A → G.Adj u v →
      IsAntipathFrom G p u v → (∀ x ∈ interior p, x ∈ C) → ¬ Odd (pathLength p) :=
    fun _ _ _ huA hvA huv hP hPint hodd =>
      not_odd_antipath_transfer hG hbal hCB hBanti hnc hBC huA hvA huv hP hPint hodd
  refine ⟨?_, part2⟩
  intro u v P huC hvC hnadj hP hPint hodd
  have hPl : IsPathList G P := hP.isPathList
  have hlen1 : P.length = pathLength P + 1 := length_eq_pathLength_add_one hPl
  have hoddm : pathLength P % 2 = 1 := Nat.odd_iff.mp hodd
  have hne1 : pathLength P ≠ 1 := fun h1 => hnadj (isPathFrom_ends_adj_of_length_one hP h1)
  have hne3 : pathLength P ≠ 3 :=
    pathLength_ne_three_of_no_odd_antipath part2 huC hvC hnadj hP hPint
  have hn6 : 6 ≤ P.length := by omega
  have hu0 : P[0]'(by omega) = u := getElem_zero_of_head? hP.head?_eq (by omega)
  have hulast : P[P.length - 1]'(by omega) = v := getElem_last_of_getLast? hP.getLast?_eq (by omega)
  have hPB : ∀ w ∈ P, w ∉ B := by
    intro w hw hwB
    by_cases h1 : w = u
    · exact hCB u huC (h1 ▸ hwB)
    by_cases h2 : w = v
    · exact hCB v hvC (h2 ▸ hwB)
    obtain ⟨k, hk, hk1, hk2, rfl⟩ :=
      exists_getElem_of_mem_interior hPl ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, h1, h2⟩)
    have hau : G.Adj (P[k]'hk) (P[0]'(by omega)) := by rw [hu0]; exact hBC hwB huC
    have hav : G.Adj (P[k]'hk) (P[P.length - 1]'(by omega)) := by rw [hulast]; exact hBC hwB hvC
    have c1 := (hP.adj_iff (i := k) (j := 0) hk (by omega)).mp hau
    have c2 := (hP.adj_iff (i := k) (j := P.length - 1) hk (by omega)).mp hav
    omega
  rcases completeEdge_or_leap_or_short_antipath G hG B hBanti P u v hP hPB hodd
      (fun x hx => (hBC hx huC).symm) (fun x hx => (hBC hx hvC).symm) with hc1 | hc2 | hc3
  · obtain ⟨x, hx, y, hy, hadj, hxc, hyc⟩ := hc1
    have hend : ∀ w ∈ P, VertexComplete G w B → w = u ∨ w = v := fun w hw hwc => by
      by_contra hcon; push Not at hcon
      exact hnc w (hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hcon.1, hcon.2⟩)) hwc
    rcases hend x hx hxc with rfl | rfl <;> rcases hend y hy hyc with rfl | rfl
    · exact G.irrefl hadj
    · exact hnadj hadj
    · exact hnadj hadj.symm
    · exact G.irrefl hadj
  · obtain ⟨_, a, haB, b, hbB, hleap⟩ := hc2
    exact false_of_leap_transfer hbal hPl (by omega) hPB hPint hodd haB hbB hleap
  · exact absurd hc3.1 (by omega)

end Transfer

variable {V : Type*}
/-- Let `(A, B)` be balanced in a Berge graph and let `C` be outside `A ∪ B`. First, if `A` is
connected, every vertex of `B` has a neighbour in `A`, and `A` is anticomplete to `C`, then `(C, B)`
is balanced. Second, if `B` is anticonnected, no vertex of `A` is `B`-complete, and `B` is complete
to `C`, then `(A, C)` is balanced. This is statement 2.7 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem balanced_transfer [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V)
    (hbal : Balanced G A B) (C : Set V) (hC : C ⊆ (A ∪ B)ᶜ) :
    (ConnectedSet G A → (∀ b ∈ B, ∃ a ∈ A, G.Adj b a) → G.IsAntiCompleteBetween A C →
      Balanced G C B) ∧
    (AnticonnectedSet G B → (∀ a ∈ A, ¬ VertexComplete G a B) → G.IsCompleteBetween B C →
      Balanced G A C) := by
  classical
  constructor
  · -- the first statement is the second one in the complement
    intro hAconn hBnbr hAC
    refine balanced_compl.mp
      (balanced_transfer' hG.compl
        (balanced_compl.mpr hbal) ?_ ?_ ?_ ?_)
    · intro c hc
      have h := hC hc
      simp only [Set.mem_compl_iff, Set.mem_union] at h ⊢
      tauto
    · unfold AnticonnectedSet
      rw [compl_compl]
      exact hAconn
    · intro b hb hcomp
      obtain ⟨a, haA, hadj⟩ := hBnbr b hb
      exact ((G.compl_adj b a).mp (hcomp a haA)).2 hadj
    · intro a ha c hc
      exact (G.compl_adj a c).mpr ⟨fun h => (hC hc) (Or.inl (h ▸ ha)), hAC ha hc⟩
  · intro hBanti hnc hBC
    exact balanced_transfer' hG hbal hC hBanti hnc hBC

end PaperLib.PerfectGraph
