/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex with two neighbours in a triangle

Let `A = {a₁, a₂, a₃}` be a triangle in a Berge graph and `F` a set disjoint from `A` in which each
`aᵢ` has exactly one neighbour `bᵢ`. Suppose `F` contains a path `P` from `b₁` to `b₂` and a path
`R` from `b₃` to a vertex of `P`, where the vertex of `R` before `P` has exactly one neighbour `y`
on `P`. This file shows that `y` has at least two neighbours in `A`. It follows from the result on
vertices with neighbours in a triangle.

## Main results

* `two_le_ncard_neighborSet_inter_triangle`: the two neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Prepending a vertex adjacent only to the head of a path yields a path. -/
private theorem isPathList_cons {V : Type*} {G : SimpleGraph V} {r : List V} {v x : V}
    (hr : IsPathList G r) (hhead : r.head? = some x) (hv : v ∉ r)
    (hadj : ∀ y ∈ r, (G.Adj v y ↔ y = x)) :
    IsPathList G (v :: r) := by
  have hrlen : 0 < r.length := path_length_pos hr
  have hr0 : r[0]'hrlen = x := getElem_zero_of_head? hhead hrlen
  refine ⟨by simp, List.nodup_cons.mpr ⟨hv, hr.nodup⟩, ?_⟩
  intro i j hi hj
  rcases i with _ | s <;> rcases j with _ | t
  · simp
  · have ht : t < r.length := by simpa using hj
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj (r[t]'ht) (List.getElem_mem ht), ← hr0, hr.nodup.getElem_inj_iff]
    omega
  · have hs : s < r.length := by simpa using hi
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [SimpleGraph.adj_comm, hadj (r[s]'hs) (List.getElem_mem hs), ← hr0,
      hr.nodup.getElem_inj_iff]
    omega
  · have hs : s < r.length := by simpa using hi
    have ht : t < r.length := by simpa using hj
    simp only [List.getElem_cons_succ]
    rw [hr.adj_iff hs ht]
    omega

/-- An element of `l.take k` occurs in `l` at an index strictly less than `k`. -/
private theorem mem_take_index {V : Type*} {l : List V} {k : ℕ} {x : V}
    (hx : x ∈ l.take k) :
    ∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i]'hi = x := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_take] at hi
  refine ⟨i, by omega, by omega, by simpa only [List.getElem_take] using hix⟩

/-- An element of `l.drop k` occurs in `l` at an index at least `k`. -/
private theorem mem_drop_index {V : Type*} {l : List V} {k : ℕ} {x : V}
    (hx : x ∈ l.drop k) :
    ∃ (i : ℕ) (hi : i < l.length), k ≤ i ∧ l[i]'hi = x := by
  obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_drop] at hj
  refine ⟨k + j, by omega, by omega, by simpa only [List.getElem_drop] using hjx⟩

/-- Equal indices yield equal list entries. -/
private theorem getElem_congr_idx {V : Type*} {l : List V} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst j
  rfl

/-- Two prepended lists `a :: L₁` and `b :: L₂` are disjoint when `a ≠ b`, `a, b ∉ F`, `L₁, L₂ ⊆ F`,
and `L₁` is disjoint from `L₂`. -/
private theorem disjoint_cons_of_disjoint {V : Type*} {F : Set V} {a b : V} {L₁ L₂ : List V}
    (hab : a ≠ b) (haF : a ∉ F) (hbF : b ∉ F)
    (h1F : ∀ x ∈ L₁, x ∈ F) (h2F : ∀ x ∈ L₂, x ∈ F) (hdisj : ∀ x ∈ L₁, x ∉ L₂) :
    ∀ x ∈ a :: L₁, x ∉ b :: L₂ := by
  intro x hx hxb
  rcases List.mem_cons.mp hx with rfl | hx1
  · rcases List.mem_cons.mp hxb with rfl | hx2
    · exact hab rfl
    · exact haF (h2F _ hx2)
  · rcases List.mem_cons.mp hxb with rfl | hx2
    · exact hbF (h1F _ hx1)
    · exact hdisj x hx1 hx2

/-- Cross-edges between `a :: L₁` and `b :: L₂` occur solely between `a` and `b` when `L₁, L₂ ⊆ F`
are anticomplete, `a, b ∉ F` are adjacent, and their unique `F`-neighbours are absent from the
opposite tail. -/
private theorem cross_adj_cons_iff {V : Type*} {G : SimpleGraph V} {F : Set V}
    {a b ba bb : V} {L₁ L₂ : List V}
    (hab : G.Adj a b) (haF : a ∉ F) (hbF : b ∉ F)
    (h1F : ∀ x ∈ L₁, x ∈ F) (h2F : ∀ x ∈ L₂, x ∈ F)
    (haAdj : ∀ f ∈ F, G.Adj a f ↔ f = ba) (hbAdj : ∀ f ∈ F, G.Adj b f ↔ f = bb)
    (hba2 : ba ∉ L₂) (hbb1 : bb ∉ L₁) (hno : ∀ x ∈ L₁, ∀ z ∈ L₂, ¬ G.Adj x z) :
    ∀ x ∈ a :: L₁, ∀ z ∈ b :: L₂, (G.Adj x z ↔ (x = a ∧ z = b)) := by
  intro x hx z hz
  rcases List.mem_cons.mp hx with rfl | hx1 <;> rcases List.mem_cons.mp hz with rfl | hz2
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hab⟩
  · exact ⟨fun had => absurd ((haAdj z (h2F z hz2)).mp had ▸ hz2) hba2,
      fun ⟨_, hzEq⟩ => absurd (hzEq ▸ h2F z hz2) hbF⟩
  · exact ⟨fun had => absurd ((hbAdj x (h1F x hx1)).mp had.symm ▸ hx1) hbb1,
      fun ⟨hxEq, _⟩ => absurd (hxEq ▸ h1F x hx1) haF⟩
  · exact ⟨fun had => absurd had (hno x hx1 z hz2),
      fun ⟨hxEq, _⟩ => absurd (hxEq ▸ h1F x hx1) haF⟩

/-- Two distinct neighbours of `y` inside `A` give `2 ≤ (G.neighborSet y ∩ A).ncard`. -/
private theorem two_le_ncard_of_two_adj {V : Type*} [Finite V] {G : SimpleGraph V} {A : Set V}
    {y u v : V} (huv : u ≠ v) (huA : u ∈ A) (hvA : v ∈ A)
    (hyu : G.Adj y u) (hyv : G.Adj y v) :
    2 ≤ (G.neighborSet y ∩ A).ncard := by
  have hsub : ({u, v} : Set V) ⊆ G.neighborSet y ∩ A := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨hyu, huA⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact ⟨hyv, hvA⟩
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  simpa [Set.ncard_pair huv] using hc

/-- The three paths `a₁ :: P.take s`, `a₂ :: (P.drop (s + 1)).reverse`, and
`a₃ :: R.take (R.length - 1)` linking `y` onto the triangle `{a₁, a₂, a₃}` are induced paths. -/
private theorem triangle_link_paths {V : Type*} {G : SimpleGraph V} {F : Set V}
    {a₁ a₂ a₃ b₁ b₂ b₃ w : V} {P R : List V}
    (ha₁F : a₁ ∉ F) (ha₂F : a₂ ∉ F) (ha₃F : a₃ ∉ F)
    (hadj : ∀ f ∈ F,
      (G.Adj a₁ f ↔ f = b₁) ∧ (G.Adj a₂ f ↔ f = b₂) ∧ (G.Adj a₃ f ↔ f = b₃))
    (hP : IsPathFrom G P b₁ b₂) (hPF : ∀ p ∈ P, p ∈ F)
    (hR : IsPathFrom G R b₃ w) (hRF : ∀ r ∈ R, r ∈ F)
    (hRlen : 2 ≤ R.length) {s : ℕ} (hs : s < P.length) :
    IsPathList G (a₁ :: P.take s) ∧
      IsPathList G (a₂ :: (P.drop (s + 1)).reverse) ∧
      IsPathList G (a₃ :: R.take (R.length - 1)) := by
  have hPpos : 0 < P.length := path_length_pos hP.isPathList
  have hRpos : 0 < R.length := path_length_pos hR.isPathList
  have hP0 : P[0]'hPpos = b₁ := getElem_zero_of_head? hP.head?_eq hPpos
  have hR0 : R[0]'hRpos = b₃ := getElem_zero_of_head? hR.head?_eq hRpos
  have hLF : ∀ x ∈ P.take s, x ∈ F := fun x hx => hPF x (List.take_subset _ _ hx)
  have hQF : ∀ x ∈ (P.drop (s + 1)).reverse, x ∈ F := fun x hx =>
    hPF x (List.drop_subset _ _ (List.mem_reverse.mp hx))
  have hTF : ∀ x ∈ R.take (R.length - 1), x ∈ F := fun x hx => hRF x (List.take_subset _ _ hx)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hs0 : s = 0
    · subst s; simpa using isPathList_singleton G a₁
    · have hLpos : 0 < (P.take s).length := by rw [List.length_take]; omega
      have hLhead : (P.take s).head? = some b₁ := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLpos, List.getElem_take]
        exact congrArg some hP0
      exact isPathList_cons (isPathList_take hP.isPathList (by omega)) hLhead
        (fun ha => ha₁F (hLF a₁ ha)) (fun x hx => (hadj x (hLF x hx)).1)
  · by_cases hslast : s + 1 = P.length
    · have hQnil : (P.drop (s + 1)).reverse = [] := by simp [hslast]
      rw [hQnil]; exact isPathList_singleton G a₂
    · have hsnext : s + 1 < P.length := by omega
      have hQhead : (P.drop (s + 1)).reverse.head? = some b₂ := by
        simp only [List.head?_reverse, List.getLast?_drop, Nat.not_le.mpr hsnext, ite_false]
        exact hP.getLast?_eq
      exact isPathList_cons (isPathList_reverse (isPathList_drop hP.isPathList hsnext)) hQhead
        (fun ha => ha₂F (hQF a₂ ha)) (fun x hx => (hadj x (hQF x hx)).2.1)
  · have hTpos : 0 < (R.take (R.length - 1)).length := by rw [List.length_take]; omega
    have hThead : (R.take (R.length - 1)).head? = some b₃ := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hTpos, List.getElem_take]
      exact congrArg some hR0
    exact isPathList_cons (isPathList_take hR.isPathList (by omega)) hThead
      (fun ha => ha₃F (hTF a₃ ha)) (fun x hx => (hadj x (hTF x hx)).2.2)

/-- The vertex `y = P[s]` has a neighbour on each of the three paths `a₁ :: P.take s`,
`a₂ :: (P.drop (s + 1)).reverse`, and `a₃ :: R.take (R.length - 1)`. -/
private theorem triangle_link_y_nbrs {V : Type*} {G : SimpleGraph V} {F : Set V}
    {a₁ a₂ a₃ b₁ b₂ b₃ y : V} {P R : List V}
    (hbF : b₁ ∈ F ∧ b₂ ∈ F ∧ b₃ ∈ F)
    (hadj : ∀ f ∈ F,
      (G.Adj a₁ f ↔ f = b₁) ∧ (G.Adj a₂ f ↔ f = b₂) ∧ (G.Adj a₃ f ↔ f = b₃))
    (hP : IsPathFrom G P b₁ b₂) (hRlen : 2 ≤ R.length)
    {s : ℕ} (hs : s < P.length) (hsy : P[s]'hs = y)
    (hyP : y ∈ P) (hattach : ∀ p ∈ P, G.Adj (R[R.length - 2]'(by omega)) p ↔ p = y) :
    (∃ x ∈ a₁ :: P.take s, G.Adj y x) ∧
      (∃ x ∈ a₂ :: (P.drop (s + 1)).reverse, G.Adj y x) ∧
      (∃ x ∈ a₃ :: R.take (R.length - 1), G.Adj y x) := by
  have hPpos : 0 < P.length := path_length_pos hP.isPathList
  have hP0 : P[0]'hPpos = b₁ := getElem_zero_of_head? hP.head?_eq hPpos
  have hPlast : P[P.length - 1]'(by omega) = b₂ := getElem_last_of_getLast? hP.getLast?_eq hPpos
  refine ⟨?_, ?_, ?_⟩
  · by_cases hs0 : s = 0
    · have hyb : y = b₁ := hsy.symm.trans ((getElem_congr_idx hs hPpos hs0).trans hP0)
      exact ⟨a₁, by simp, hyb ▸ ((hadj b₁ hbF.1).1.mpr rfl).symm⟩
    · have hxL : P[s - 1]'(by omega) ∈ P.take s :=
        List.mem_iff_getElem.mpr ⟨s - 1, by rw [List.length_take]; omega, List.getElem_take⟩
      have had := path_adj_succ hP.isPathList (i := s - 1) (by omega)
      have helem : P[s - 1 + 1]'(by omega) = P[s]'hs := getElem_congr_idx _ _ (by omega)
      exact ⟨P[s - 1]'(by omega), by simp [hxL], hsy ▸ helem ▸ had.symm⟩
  · by_cases hslast : s + 1 = P.length
    · have hyb : y = b₂ :=
        hsy.symm.trans ((getElem_congr_idx hs (by omega) (by omega)).trans hPlast)
      exact ⟨a₂, by simp, hyb ▸ ((hadj b₂ hbF.2.1).2.1.mpr rfl).symm⟩
    · have hsnext : s + 1 < P.length := by omega
      have hxdrop : P[s + 1]'hsnext ∈ P.drop (s + 1) :=
        List.mem_iff_getElem.mpr
          ⟨0, by rw [List.length_drop]; omega, by simp only [List.getElem_drop, Nat.add_zero]⟩
      have hxQ : P[s + 1]'hsnext ∈ (P.drop (s + 1)).reverse := List.mem_reverse.mpr hxdrop
      exact ⟨P[s + 1]'hsnext, by simp [hxQ], hsy ▸ path_adj_succ hP.isPathList (i := s) hsnext⟩
  · have hxT : R[R.length - 2]'(by omega) ∈ R.take (R.length - 1) :=
      List.mem_iff_getElem.mpr
        ⟨R.length - 2, by rw [List.length_take]; omega, List.getElem_take⟩
    exact ⟨R[R.length - 2]'(by omega), by simp [hxT], ((hattach y hyP).mpr rfl).symm⟩

/-- The three paths `a₁ :: P.take s`, `a₂ :: (P.drop (s + 1)).reverse`, and
`a₃ :: R.take (R.length - 1)` are pairwise disjoint and have cross-edges only inside the triangle
`{a₁, a₂, a₃}`. -/
private theorem triangle_link_disjoint_and_cross {V : Type*} {G : SimpleGraph V} {A F : Set V}
    {a₁ a₂ a₃ b₁ b₂ b₃ w y : V} {P R : List V}
    (hA : IsTriangle G A) (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A) (ha₃A : a₃ ∈ A)
    (haDistinct : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (ha₁F : a₁ ∉ F) (ha₂F : a₂ ∉ F) (ha₃F : a₃ ∉ F)
    (hadj : ∀ f ∈ F,
      (G.Adj a₁ f ↔ f = b₁) ∧ (G.Adj a₂ f ↔ f = b₂) ∧ (G.Adj a₃ f ↔ f = b₃))
    (hP : IsPathFrom G P b₁ b₂) (hPF : ∀ p ∈ P, p ∈ F)
    (hR : IsPathFrom G R b₃ w) (hRF : ∀ r ∈ R, r ∈ F)
    (hb₃P : b₃ ∉ P) (hRlen : 2 ≤ R.length)
    (hinter : {v : V | v ∈ R} ∩ {v : V | v ∈ P} = {w})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < P.length),
      ¬ G.Adj (R[t]'(by omega)) (P[d]'hd))
    {s : ℕ} (hs : s < P.length) (hsy : P[s]'hs = y)
    (hattach : ∀ p ∈ P, G.Adj (R[R.length - 2]'(by omega)) p ↔ p = y) :
    let L := P.take s
    let Q := (P.drop (s + 1)).reverse
    let T := R.take (R.length - 1)
    ((∀ x ∈ a₁ :: L, x ∉ a₂ :: Q) ∧ (∀ x ∈ a₁ :: L, x ∉ a₃ :: T) ∧
      (∀ x ∈ a₂ :: Q, x ∉ a₃ :: T)) ∧
    ((∀ x ∈ a₁ :: L, ∀ z ∈ a₂ :: Q, G.Adj x z ↔ x = a₁ ∧ z = a₂) ∧
      (∀ x ∈ a₁ :: L, ∀ z ∈ a₃ :: T, G.Adj x z ↔ x = a₁ ∧ z = a₃) ∧
      (∀ x ∈ a₂ :: Q, ∀ z ∈ a₃ :: T, G.Adj x z ↔ x = a₂ ∧ z = a₃)) := by
  intro L Q T
  have hPpos : 0 < P.length := path_length_pos hP.isPathList
  have hRpos : 0 < R.length := path_length_pos hR.isPathList
  have hP0 : P[0]'hPpos = b₁ := getElem_zero_of_head? hP.head?_eq hPpos
  have hPlast : P[P.length - 1]'(by omega) = b₂ := getElem_last_of_getLast? hP.getLast?_eq hPpos
  have hRlast : R[R.length - 1]'(by omega) = w := getElem_last_of_getLast? hR.getLast?_eq hRpos
  have hLP : ∀ x ∈ L, x ∈ P := fun _ hx => List.take_subset _ _ hx
  have hQP : ∀ x ∈ Q, x ∈ P := fun _ hx => List.drop_subset _ _ (List.mem_reverse.mp hx)
  have hTR : ∀ x ∈ T, x ∈ R := fun _ hx => List.take_subset _ _ hx
  have hLF : ∀ x ∈ L, x ∈ F := fun x hx => hPF x (hLP x hx)
  have hQF : ∀ x ∈ Q, x ∈ F := fun x hx => hPF x (hQP x hx)
  have hTF : ∀ x ∈ T, x ∈ F := fun x hx => hRF x (hTR x hx)
  have hTnotP : ∀ x ∈ T, x ∉ P := by
    intro x hxT hxP
    have hxw : x = w := Set.mem_singleton_iff.mp (hinter ▸ ⟨hTR x hxT, hxP⟩)
    obtain ⟨i, hi, hiT, hix⟩ := mem_take_index hxT
    have := hR.nodup.getElem_inj_iff.mp (hix.trans (hxw.trans hRlast.symm))
    omega
  have hLQdisj : ∀ x ∈ L, x ∉ Q := fun x hxL hxQ => by
    obtain ⟨i, hi, his, hix⟩ := mem_take_index hxL
    obtain ⟨j, hj, hsj, hjx⟩ := mem_drop_index (List.mem_reverse.mp hxQ)
    have := hP.nodup.getElem_inj_iff.mp (hix.trans hjx.symm); omega
  have hyL : y ∉ L := fun hy => by
    obtain ⟨i, hi, his, hiy⟩ := mem_take_index hy
    have := hP.nodup.getElem_inj_iff.mp (hiy.trans hsy.symm); omega
  have hyQ : y ∉ Q := fun hy => by
    obtain ⟨i, hi, hsi, hiy⟩ := mem_drop_index (List.mem_reverse.mp hy)
    have := hP.nodup.getElem_inj_iff.mp (hiy.trans hsy.symm); omega
  have hb₁Q : b₁ ∉ Q := fun hb => by
    obtain ⟨i, hi, hsi, hib⟩ := mem_drop_index (List.mem_reverse.mp hb)
    have := hP.nodup.getElem_inj_iff.mp (hib.trans hP0.symm); omega
  have hb₂L : b₂ ∉ L := fun hb => by
    obtain ⟨i, hi, his, hib⟩ := mem_take_index hb
    have := hP.nodup.getElem_inj_iff.mp (hib.trans hPlast.symm); omega
  have hLQno : ∀ x ∈ L, ∀ z ∈ Q, ¬ G.Adj x z := fun x hx z hz had => by
    obtain ⟨i, hi, his, hix⟩ := mem_take_index hx
    obtain ⟨j, hj, hsj, hjz⟩ := mem_drop_index (List.mem_reverse.mp hz)
    have hpAdj : G.Adj (P[i]'hi) (P[j]'hj) := by simpa [hix, hjz] using had
    rcases (hP.isPathList.adj_iff hi hj).mp hpAdj with h | h <;> omega
  have hPTno : ∀ p ∈ P, p ≠ y → ∀ z ∈ T, ¬ G.Adj p z := by
    intro p hp hpy z hz had
    obtain ⟨d, hd, hdp⟩ := List.getElem_of_mem hp
    obtain ⟨t, ht, htT, htz⟩ := mem_take_index hz
    by_cases hearly : t + 2 < R.length
    · exact hclean t d hearly hd (by simpa [hdp, htz] using had.symm)
    · have htpen : t = R.length - 2 := by omega
      subst t
      exact hpy ((hattach p hp).mp (htz ▸ had.symm))
  exact ⟨⟨disjoint_cons_of_disjoint haDistinct.1 ha₁F ha₂F hLF hQF hLQdisj,
      disjoint_cons_of_disjoint haDistinct.2.1 ha₁F ha₃F hLF hTF
        (fun x hxL hxT => hTnotP x hxT (hLP x hxL)),
      disjoint_cons_of_disjoint haDistinct.2.2 ha₂F ha₃F hQF hTF
        (fun x hxQ hxT => hTnotP x hxT (hQP x hxQ))⟩,
    ⟨cross_adj_cons_iff (hA.2 a₁ ha₁A a₂ ha₂A haDistinct.1) ha₁F ha₂F hLF hQF
        (fun f hf => (hadj f hf).1) (fun f hf => (hadj f hf).2.1) hb₁Q hb₂L hLQno,
      cross_adj_cons_iff (hA.2 a₁ ha₁A a₃ ha₃A haDistinct.2.1) ha₁F ha₃F hLF hTF
        (fun f hf => (hadj f hf).1) (fun f hf => (hadj f hf).2.2)
        (fun hb => hTnotP b₁ hb (mem_of_head?_eq_some hP.head?_eq))
        (fun hb => hb₃P (hLP b₃ hb))
        (fun x hxL z hzT => hPTno x (hLP x hxL) (fun h => hyL (h ▸ hxL)) z hzT),
      cross_adj_cons_iff (hA.2 a₂ ha₂A a₃ ha₃A haDistinct.2.2) ha₂F ha₃F hQF hTF
        (fun f hf => (hadj f hf).2.1) (fun f hf => (hadj f hf).2.2)
        (fun hb => hTnotP b₂ hb (mem_of_getLast?_eq_some hP.getLast?_eq))
        (fun hb => hb₃P (hQP b₃ hb))
        (fun x hxQ z hzT => hPTno x (hQP x hxQ) (fun h => hyQ (h ▸ hxQ)) z hzT)⟩⟩

/-- Let `G` be Berge, `A = {a₁, a₂, a₃}` a triangle, and `F` disjoint from `A` with `b₁, b₂,
b₃ ∈ F` such that `bᵢ` is the only neighbour of `aᵢ` in `F`. Let `P ⊆ F` be a path from `b₁` to
`b₂`, and `R ⊆ F` a path from `b₃ ∉ P` to a vertex `w` of `P`, meeting `P` only in `w`, where no
vertex of `R` other than the last two has a neighbour on `P` and the second to last vertex of `R`
sees only `y` on `P`. Then `y` has at least two neighbours in `A`. -/
theorem two_le_ncard_neighborSet_inter_triangle
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (A F : Set V) (a₁ a₂ a₃ b₁ b₂ b₃ : V)
    (hA : IsTriangle G A)
    (hAeq : A = {a₁, a₂, a₃})
    (haDistinct : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (hbF : b₁ ∈ F ∧ b₂ ∈ F ∧ b₃ ∈ F)
    (hdisj : Disjoint F A)
    (hadj : ∀ f ∈ F,
      (G.Adj a₁ f ↔ f = b₁) ∧
      (G.Adj a₂ f ↔ f = b₂) ∧
      (G.Adj a₃ f ↔ f = b₃))
    (P R : List V) (w y : V)
    (hP : IsPathFrom G P b₁ b₂)
    (hPF : ∀ p ∈ P, p ∈ F)
    (hR : IsPathFrom G R b₃ w)
    (hRF : ∀ r ∈ R, r ∈ F)
    (hb₃P : b₃ ∉ P)
    (hRlen : 2 ≤ R.length)
    (hinter : {v : V | v ∈ R} ∩ {v : V | v ∈ P} = {w})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < P.length),
      ¬ G.Adj (R[t]'(by omega)) (P[d]'hd))
    (hyP : y ∈ P)
    (hattach : ∀ p ∈ P,
      G.Adj (R[R.length - 2]'(by omega)) p ↔ p = y) :
    2 ≤ (G.neighborSet y ∩ A).ncard := by
  classical
  obtain ⟨s, hs, hsy⟩ := List.getElem_of_mem hyP
  have ha₁A : a₁ ∈ A := by rw [hAeq]; simp
  have ha₂A : a₂ ∈ A := by rw [hAeq]; simp
  have ha₃A : a₃ ∈ A := by rw [hAeq]; simp
  have ha₁F : a₁ ∉ F := fun h => Set.disjoint_left.mp hdisj h ha₁A
  have ha₂F : a₂ ∉ F := fun h => Set.disjoint_left.mp hdisj h ha₂A
  have ha₃F : a₃ ∉ F := fun h => Set.disjoint_left.mp hdisj h ha₃A
  obtain ⟨hLpath, hQpath, hTpath⟩ :=
    triangle_link_paths ha₁F ha₂F ha₃F hadj hP hPF hR hRF hRlen hs
  obtain ⟨hn₁, hn₂, hn₃⟩ :=
    triangle_link_y_nbrs hbF hadj hP hRlen hs hsy hyP hattach
  obtain ⟨hdisjPaths, hcrossPaths⟩ :=
    triangle_link_disjoint_and_cross hA ha₁A ha₂A ha₃A haDistinct ha₁F ha₂F ha₃F
      hadj hP hPF hR hRF hb₃P hRlen hinter hclean hs hsy hattach
  have hlink : VertexCanBeLinkedOntoTriangle G y a₁ a₂ a₃ :=
    ⟨a₁ :: P.take s, a₂ :: (P.drop (s + 1)).reverse, a₃ :: R.take (R.length - 1),
      ⟨hLpath, hQpath, hTpath⟩, hdisjPaths, by simp, hcrossPaths, ⟨hn₁, hn₂, hn₃⟩⟩
  rcases adj_two_of_linked_onto_triangle G hG y a₁ a₂ a₃ hlink with h12 | h13 | h23
  · exact two_le_ncard_of_two_adj haDistinct.1 ha₁A ha₂A h12.1 h12.2
  · exact two_le_ncard_of_two_adj haDistinct.2.1 ha₁A ha₃A h13.1 h13.2
  · exact two_le_ncard_of_two_adj haDistinct.2.2 ha₂A ha₃A h23.1 h23.2

end PaperLib.PerfectGraph
