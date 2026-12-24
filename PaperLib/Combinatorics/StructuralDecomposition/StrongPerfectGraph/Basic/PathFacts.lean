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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import Mathlib.Tactic.IntervalCases

/-!
# Small facts about paths

This file collects facts about paths that are used in many places: when the ends are distinct or
adjacent, the neighbours of an end, initial and final pieces, and paths with three or five
vertices.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The ends of a path can be replaced by equal vertices. -/
theorem IsPathFrom.congr_ends {V : Type*} {G : SimpleGraph V} {l : List V}
    {x y x' y' : V} (h : IsPathFrom G l x y) (hx : x = x') (hy : y = y') :
    IsPathFrom G l x' y' :=
  ⟨h.1, hx ▸ h.2.1, hy ▸ h.2.2⟩

/-- An edge is a path with two vertices. -/
theorem isPathFrom_pair {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsPathFrom G [u, v] u v :=
  ⟨isPathList_pair huv, rfl, rfl⟩

/-- The final piece of a path from position `k` is a path from its vertex at position `k` to its
last vertex. -/
theorem isPathFrom_drop_getElem {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.drop k) (p[k]'hk) (p[p.length - 1]'(by omega)) := by
  refine ⟨isPathList_drop hp hk, ?_, ?_⟩
  · rw [List.head?_drop, List.getElem?_eq_getElem hk]
  · rw [List.getLast?_drop]
    simp only [Nat.not_le.mpr hk, ite_false]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

/-- The initial piece of a path up to position `k` is a path from its first vertex to its vertex at
position `k`. -/
theorem isPathFrom_take_getElem {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.take (k + 1)) (p[0]'(by omega)) (p[k]'hk) := by
  refine ⟨isPathList_take hp (Nat.succ_pos k), ?_, ?_⟩
  · rw [List.head?_take]
    simp only [Nat.succ_ne_zero, ite_false]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  · rw [List.getLast?_take]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hk]
    rfl

/-- Removing the last vertex of a path with at least two vertices leaves a path to the
second-to-last vertex. -/
theorem isPathFrom_dropLast
    {V : Type*} {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ p.length) :
    IsPathFrom G p.dropLast a (p[p.length - 2]'(by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.dropLast_eq_take]
    exact isPathList_take hp.1 (by omega)
  · have h0 : p[0]'(by omega) = a :=
      getElem_zero_of_head? hp.2.1 (by omega)
    have hh := head?_slice p
      (i := 0) (j := p.length - 2) (by omega) (by omega)
    rw [List.dropLast_eq_take]
    have he : p.length - 2 - 0 + 1 = p.length - 1 := by omega
    rw [he] at hh
    simpa [h0] using hh
  · have hl := getLast?_slice p
      (i := 0) (j := p.length - 2) (by omega) (by omega)
    rw [List.dropLast_eq_take]
    have he : p.length - 2 - 0 + 1 = p.length - 1 := by omega
    rw [he] at hl
    exact hl

/-- A path whose two ends coincide is a single vertex, so it has length `0`.  This is
the degenerate case that the complementation of `Balanced` has to dispose of. -/
theorem not_odd_pathLength_of_ends_eq {V : Type*} {G : SimpleGraph V} {p : List V} {u : V} (h :
    IsPathFrom G p u u) :
    ¬ Odd (pathLength p) := by
  have h1 : ¬ (1 ≤ pathLength p) := fun hl => isPathFrom_ends_ne h hl rfl
  have h0 : pathLength p = 0 := by omega
  rw [h0]
  simp

/-- A path between two different vertices has length at least one. -/
theorem one_le_pathLength_of_ne {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V} (hp :
    IsPathFrom G p u v)
    (huv : u ≠ v) : 1 ≤ pathLength p := by
  rcases p with _ | ⟨x, _ | ⟨y, q⟩⟩
  · exact absurd rfl hp.1.1
  · obtain ⟨-, hu, hv⟩ := hp
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hu hv
    exact absurd (hu.symm.trans hv) huv
  · simp [pathLength]

/-- Every vertex of a path with named ends is one of the two ends or an interior vertex. -/
theorem mem_ends_or_mem_of_interior_subset {V : Type*} {G : SimpleGraph V} {C : Set V} {p : List V}
    {a b : V}
    (hp : IsPathFrom G p a b) (hint : ∀ v ∈ interior p, v ∈ C)
    {u : V} (hu : u ∈ p) : u = a ∨ u = b ∨ u ∈ C := by
  by_cases h1 : u = a
  · exact Or.inl h1
  by_cases h2 : u = b
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (hint u ((mem_interior_iff_of_pathFrom hp).mpr ⟨hu, h1, h2⟩)))

/-- The two ends of a path are determined by the list. -/
theorem end_eq_of_same_path {V : Type*} {G : SimpleGraph V} {p : List V} {a b c d : V}
    (h : IsPathFrom G p a b) (h' : IsPathFrom G p c d) : a = c ∧ b = d :=
  ⟨Option.some.inj (h.2.1.symm.trans h'.2.1), Option.some.inj (h.2.2.symm.trans h'.2.2)⟩

/-- A path with two vertices has no internal vertices. -/
theorem interior_pair {A : Type*} (a b : A) : interior [a, b] = [] := by
  simp [interior]

/-- Every vertex of a path with at least two vertices has a neighbour on the path. -/
theorem exists_adj_mem_of_isPathList {V : Type*} {G : SimpleGraph V} {p : List V} (hp :
    IsPathList G p)
    (h2 : 2 ≤ p.length) {u : V} (hu : u ∈ p) : ∃ v ∈ p, G.Adj u v := by
  obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu
  by_cases hk1 : k + 1 < p.length
  · refine ⟨p[k + 1]'hk1, List.getElem_mem _, ?_⟩
    rw [← hku]
    exact path_adj_succ hp hk1
  · have hk0 : 1 ≤ k := by omega
    refine ⟨p[k - 1]'(by omega), List.getElem_mem _, ?_⟩
    rw [← hku, SimpleGraph.adj_comm]
    have := path_adj_succ (i := k - 1) hp (by omega)
    have he : k - 1 + 1 = k := by omega
    simpa only [he] using this

/-- A final segment of an induced path to `w` is an induced path from its first vertex to `w`. -/
theorem isPathFrom_drop {V : Type*} {G : SimpleGraph V} {p : List V} {u w : V} (hp : IsPathFrom G
    p u w)
    {k : ℕ} (hk : k < p.length) : IsPathFrom G (p.drop k) (p[k]'hk) w :=
  ⟨isPathList_drop hp.1 hk,
   by rw [List.head?_drop, List.getElem?_eq_getElem hk],
   by rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hp.2.2⟩

/-- An initial segment of an induced path from `u` is an induced path from `u` to its last vertex.
-/
theorem isPathFrom_take_succ {V : Type*} {G : SimpleGraph V} {p : List V} {u w : V} (hp :
    IsPathFrom G p u w)
    {k : ℕ} (hk : k < p.length) : IsPathFrom G (p.take (k + 1)) u (p[k]'hk) := by
  obtain ⟨hpl, hhead, -⟩ := hp
  refine ⟨isPathList_take hpl (by omega), ?_, ?_⟩
  · obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hpl.1
    rw [List.take_succ_cons]
    exact hhead
  · have h := getLast?_slice p (i := 0) (j := k) (by omega) hk
    simp only [Nat.sub_zero, List.drop_zero] at h
    exact h

/-- A vertex lies in the tail of a path from `u` exactly when it lies on the path and differs from
`u`. -/
theorem mem_tail_iff_of_pathFrom {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V} (h :
    IsPathFrom G p u v) {x : V} :
    x ∈ p.tail ↔ (x ∈ p ∧ x ≠ u) := by
  cases p with
  | nil => exact absurd rfl h.1.1
  | cons a t =>
    have ha : a = u := Option.some.inj h.2.1
    have hnd : (a :: t).Nodup := h.1.nodup
    simp only [List.tail_cons]
    constructor
    · intro hx
      refine ⟨List.mem_cons_of_mem _ hx, ?_⟩
      intro hxu
      have hxa : x = a := hxu.trans ha.symm
      rw [hxa] at hx
      exact (List.nodup_cons.mp hnd).1 hx
    · rintro ⟨hx, hxu⟩
      rcases List.mem_cons.mp hx with hxa | hx'
      · exact absurd (hxa.trans ha) hxu
      · exact hx'

/-- The starting vertex of an induced path has at most one neighbour on the path. -/
theorem IsPathFrom.eq_of_adj_head {V : Type*}
    {G : SimpleGraph V} {a b z z' : V} {R : List V}
    (hR : IsPathFrom G R a b) (hz : z ∈ R) (haz : G.Adj a z)
    (hz' : z' ∈ R) (haz' : G.Adj a z') : z = z' := by
  have hRpos : 0 < R.length := path_length_pos hR.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.2.1 hRpos
  have key : ∀ u ∈ R, G.Adj a u → ∃ h : 1 < R.length, u = R[1]'h := by
    intro u hu hau
    obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp hu
    have h1 : G.Adj (R[0]'hRpos) (R[k]'hk) := by rw [hR0, hku]; exact hau
    have hcase := (hR.1.adj_iff hRpos hk).1 h1
    have hk1 : k = 1 := by omega
    exact ⟨by omega, hku ▸ getElem_congr rfl hk1 hk⟩
  obtain ⟨_, hz1⟩ := key z hz haz
  obtain ⟨_, hz1'⟩ := key z' hz' haz'
  rw [hz1, hz1']

/-- An antipath with distinct ends has at least two vertices. -/
theorem two_le_length_of_isAntipathFrom {V : Type*} {G : SimpleGraph V} {q : List V} {q₁ qk : V}
    (hq : IsAntipathFrom G q q₁ qk) (hne : q₁ ≠ qk) : 2 ≤ q.length := by
  have hpos := path_length_pos hq.isPathList
  by_contra hc
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : q.length = 1)
  have h1 : x = q₁ := by simpa using hq.head?_eq
  have h2 : x = qk := by simpa using hq.getLast?_eq
  exact hne (h1.symm.trans h2)

/-- A connected subset of a path containing both endpoints contains the entire path. -/
theorem path_subset_of_connected
    {V : Type*} {G : SimpleGraph V} {p : List V} {a₁ a₂ : V}
    (hp : IsPathFrom G p a₁ a₂) {C : Set V} (hCsub : C ⊆ {v : V | v ∈ p})
    (hC : ConnectedSet G C) (h₁ : a₁ ∈ C) (h₂ : a₂ ∈ C) :
    {v : V | v ∈ p} ⊆ C := by
  classical
  have hlen : 0 < p.length := path_length_pos hp.isPathList
  have hzero : p[0]'hlen = a₁ := getElem_zero_of_head? hp.head?_eq hlen
  have hlast : p[p.length - 1]'(by omega) = a₂ :=
    getElem_last_of_getLast? hp.getLast?_eq hlen
  intro x hx
  by_contra hxC
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  subst hxi
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (hzero ▸ h₁) hxC
    · exact h
  have hilast : i < p.length - 1 := by
    rcases Nat.lt_or_ge i (p.length - 1) with h | h
    · exact h
    · have : i = p.length - 1 := by omega
      subst this
      exact absurd (hlast ▸ h₂) hxC
  set P : Set V := {v : V | ∃ j, ∃ _ : j < p.length, j < i ∧ v = p[j]} with hP
  set Q : Set V := {v : V | ∃ j, ∃ _ : j < p.length, i < j ∧ v = p[j]} with hQ
  have hPQ : G.IsAntiCompleteBetween P Q := by
    rintro a ⟨j, hj, hji, rfl⟩ b ⟨k, hk, hik, rfl⟩
    exact path_not_adj_of_gap hp.isPathList hj hk (by omega) (by omega)
  have hsub : C ⊆ P ∪ Q := by
    intro c hc
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp (hCsub hc)
    have hji : j ≠ i := fun he => hxC (he ▸ hcj ▸ hc)
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inl ⟨j, hj, h, hcj.symm⟩
    · exact Or.inr ⟨j, hj, by omega, hcj.symm⟩
  have ha₁P : a₁ ∈ P := ⟨0, hlen, hi0, hzero.symm⟩
  have hCP : C ⊆ P := connectedSet_subset_of_anticomplete hPQ hC hsub h₁ ha₁P
  obtain ⟨k, hk, hki, hak⟩ := hCP h₂
  have : k = p.length - 1 := by
    have hnd := hp.isPathList.nodup
    have heq : p[k]'hk = p[p.length - 1]'(by omega) := by rw [← hak, hlast]
    exact hnd.getElem_inj_iff.mp heq
  omega

/-- Every vertex of a path from `u` to `w` is `u`, `w` or an interior vertex. -/
theorem eq_or_eq_or_mem_interior {V : Type*} {G : SimpleGraph V} {P : List V} {u w x : V}
    (hP : IsPathFrom G P u w) (hx : x ∈ P) : x = u ∨ x = w ∨ x ∈ interior P := by
  by_cases h1 : x = u
  · exact Or.inl h1
  by_cases h2 : x = w
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hP).mpr ⟨hx, h1, h2⟩))

/-- An edge of a path of length at least two has an internal end. Thus it cannot be
complete to `F` when every internal vertex fails to be complete to `F`. -/
theorem no_completeEdge_of_clean {V : Type*} {G : SimpleGraph V} {p : List V} {a b : V} {F : Set V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ pathLength p)
    (hinterior : ∀ w ∈ interior p, ¬ VertexComplete G w F) :
    ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G F u v := by
  rintro ⟨u, hu, v, hv, hadj, huc, hvc⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hc := (hp.1.adj_iff hi hj).mp hadj
  have hl := length_eq_pathLength_add_one hp.1
  have hmid : (1 ≤ i ∧ i + 2 ≤ p.length) ∨ (1 ≤ j ∧ j + 2 ≤ p.length) := by omega
  rcases hmid with h | h
  · exact hinterior _ (getElem_mem_interior hp.1 hi h.1 h.2) huc
  · exact hinterior _ (getElem_mem_interior hp.1 hj h.1 h.2) hvc

/-- Prepending a vertex adjacent only to the head of a path yields a path. -/
theorem isPathList_cons_of_adj_head {V : Type*} {G : SimpleGraph V} {r : List V} {v x : V}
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

/-- Among the internal vertices of a path, the only neighbour of the first vertex is the second
vertex. -/
theorem adj_head_interior_iff {V : Type*} {H : SimpleGraph V} {P : List V} {a b x : V}
    (hP : IsPathFrom H P a b) (h3 : 3 ≤ P.length) (hx : x ∈ interior P) :
    (H.Adj a x ↔ x = P[1]'(by omega)) := by
  have hpos : 0 < P.length := by omega
  have ⟨hPpath, hPhead, _⟩ := hP
  have ⟨_, hPnodup, _⟩ := hPpath
  have h0 : P[0]'hpos = a := getElem_zero_of_head? hPhead hpos
  obtain ⟨i, hi, hi1, hi2, rfl⟩ := exists_getElem_of_mem_interior hPpath hx
  constructor
  · intro hadj
    rw [← h0] at hadj
    exact hPnodup.getElem_inj_iff.mpr (by
      rcases (hPpath.adj_iff hpos hi).mp hadj with h | h <;> omega)
  · intro he
    have hi' : i = 1 := hPnodup.getElem_inj_iff.mp he
    rw [← h0]
    exact (hPpath.adj_iff hpos hi).mpr (by omega)

/-- Among the internal vertices of a path, the only neighbour of the last vertex is the
second-to-last vertex. -/
theorem adj_last_interior_iff {V : Type*} {H : SimpleGraph V} {P : List V} {a b x : V}
    (hP : IsPathFrom H P a b) (h3 : 3 ≤ P.length) (hx : x ∈ interior P) :
    (H.Adj b x ↔ x = P[P.length - 2]'(by omega)) := by
  have hpos : 0 < P.length := by omega
  have ⟨hPpath, _, hPlast⟩ := hP
  have ⟨_, hPnodup, _⟩ := hPpath
  have hlast : P[P.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hPlast hpos
  obtain ⟨i, hi, hi1, hi2, rfl⟩ := exists_getElem_of_mem_interior hPpath hx
  constructor
  · intro hadj
    rw [← hlast] at hadj
    exact hPnodup.getElem_inj_iff.mpr (by
      rcases (hPpath.adj_iff (by omega) hi).mp hadj with h | h <;> omega)
  · intro he
    have hi' : i = P.length - 2 := hPnodup.getElem_inj_iff.mp he
    rw [← hlast]
    exact (hPpath.adj_iff (by omega) hi).mpr (by omega)

/-- A path with distinct ends consists of its first vertex, its interior and its last vertex. -/
theorem eq_cons_interior_append_of_isPathFrom {V : Type*} {G : SimpleGraph V} {P : List V}
    {a b : V} (hP : IsPathFrom G P a b) (hab : a ≠ b) :
    P = a :: (interior P ++ [b]) := by
  rcases P with _ | ⟨x, l⟩
  · simp [IsPathFrom, IsPathList] at hP
  · have hxa : x = a := by simpa using hP.2.1
    subst x
    have hl : l ≠ [] := by
      intro he
      subst l
      have : a = b := by simpa using hP.2.2
      exact hab this
    have hlast : l.getLast? = some b := by
      have h := hP.2.2
      rwa [List.getLast?_cons_of_ne_nil hl] at h
    simp only [interior, List.tail_cons]
    rw [List.dropLast_append_getLast? b hlast]

/-- Two adjacent vertices of an induced path occupy consecutive positions. -/
theorem exists_index_of_adj {V : Type*} {G : SimpleGraph V} {Q : List V} {c d : V}
    (hQ : IsPathList G Q) (hc : c ∈ Q) (hd : d ∈ Q) (hcd : G.Adj c d) :
    ∃ (t : ℕ) (ht : t + 1 < Q.length),
      ((Q[t]'(by omega) = c ∧ Q[t + 1]'ht = d) ∨
        (Q[t]'(by omega) = d ∧ Q[t + 1]'ht = c)) := by
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hd
  have hij := (hQ.adj_iff hi hj).mp (by simpa [hie, hje] using hcd)
  rcases hij with hij | hij
  · refine ⟨i, by omega, Or.inl ⟨hie, ?_⟩⟩
    simpa [hij] using hje
  · refine ⟨j, by omega, Or.inr ⟨hje, ?_⟩⟩
    simpa [hij] using hie

/-- A three-vertex induced path. -/
theorem isPathList_three {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hxzne : x ≠ z) :
    IsPathList G [x, y, z] := by
  have hxy' : x ≠ y := hxy.ne
  have hyz' : y ≠ z := hyz.ne
  refine ⟨by simp, by simp [hxy', hyz', hxzne], ?_⟩
  have key : ∀ i j : ℕ, i < 3 → j < 3 →
      ∀ (hi : i < [x, y, z].length) (hj : j < [x, y, z].length),
      (G.Adj ([x, y, z][i]'hi) ([x, y, z][j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi3 hj3
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
      first
        | exact iff_of_false (fun h => G.irrefl h) (by first | omega | tauto)
        | exact iff_of_true hxy (by first | omega | tauto)
        | exact iff_of_true hyz (by first | omega | tauto)
        | exact iff_of_true hxy.symm (by first | omega | tauto)
        | exact iff_of_true hyz.symm (by first | omega | tauto)
        | exact iff_of_false hxz (by omega)
        | exact iff_of_false (fun h => hxz h.symm) (by omega)
  intro i j hi hj
  exact key i j (by simpa using hi) (by simpa using hj) hi hj

/-- A path of length at least two has distinct endpoints. -/
theorem IsPathFrom.ends_ne {V : Type*} {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hP2 : 2 ≤ P.length) : a ≠ b := by
  intro he
  have h0 : P[0]'(by omega) = a := getElem_zero_of_head? hP.2.1 (by omega)
  have hl : P[P.length - 1]'(by omega) = b := getElem_last_of_getLast? hP.2.2 (by omega)
  have hi := (List.Nodup.getElem_inj_iff hP.1.nodup).mp (h0.trans (he.trans hl.symm))
  omega

/-- A single vertex forms a path from itself to itself. -/
theorem isPathFrom_singleton {V : Type*} (G : SimpleGraph V) (x : V) : IsPathFrom G [x] x x :=
  ⟨isPathList_singleton G x, rfl, rfl⟩

/-- The ends of a path of length at least two are not adjacent. -/
theorem not_adj_of_two_le_pathLength {V : Type*} {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ pathLength p) : ¬ G.Adj a b := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = a := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = b := getElem_last_of_getLast? hp.2.2 hpos
  rw [← h0, ← hl]
  apply path_ends_not_adj hp.1
  rw [pathLength.eq_1] at hlen; omega

/-- A path whose ends are adjacent has length one. -/
theorem pathLength_one_of_ends_adj {V : Type*} {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hadj : G.Adj a b) : pathLength p = 1 := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = a := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = b := getElem_last_of_getLast? hp.2.2 hpos
  have hkey := (hp.1.adj_iff hpos (by omega : p.length - 1 < p.length)).mp
    (by rw [h0, hl]; exact hadj)
  rw [pathLength.eq_1]; omega

/-- The first vertex of a path does not lie in its tail. -/
theorem head_notMem_tail {V : Type*} {G : SimpleGraph V} {R : List V} {u v : V}
    (hR : IsPathFrom G R u v) : u ∉ R.tail := by
  obtain ⟨hp, hh, hl⟩ := hR
  cases R with
  | nil => simp
  | cons a rest =>
      have ha : a = u := by simpa using hh
      simp only [List.tail_cons]
      rw [← ha]
      exact (List.nodup_cons.mp hp.nodup).1

/-- A five-element list with exactly its four consecutive edges is an induced path. -/
theorem isPathList_five {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hnd : [a, b, c, d, e].Nodup)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj a e)
    (n4 : ¬ G.Adj b d) (n5 : ¬ G.Adj b e) (n6 : ¬ G.Adj c e) :
    IsPathList G [a, b, c, d, e] := by
  have key : ∀ i j : ℕ, i < 5 → j < 5 →
      ∀ (hi : i < [a, b, c, d, e].length) (hj : j < [a, b, c, d, e].length),
        (G.Adj ([a, b, c, d, e][i]'hi) ([a, b, c, d, e][j]'hj) ↔
          (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi5 hj5
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true h1 (by decide)
      | exact iff_of_true h2 (by decide)
      | exact iff_of_true h3 (by decide)
      | exact iff_of_true h4 (by decide)
      | exact iff_of_true h1.symm (by decide)
      | exact iff_of_true h2.symm (by decide)
      | exact iff_of_true h3.symm (by decide)
      | exact iff_of_true h4.symm (by decide)
      | exact iff_of_false n1 (by decide)
      | exact iff_of_false n2 (by decide)
      | exact iff_of_false n3 (by decide)
      | exact iff_of_false n4 (by decide)
      | exact iff_of_false n5 (by decide)
      | exact iff_of_false n6 (by decide)
      | exact iff_of_false (fun h => n1 h.symm) (by decide)
      | exact iff_of_false (fun h => n2 h.symm) (by decide)
      | exact iff_of_false (fun h => n3 h.symm) (by decide)
      | exact iff_of_false (fun h => n4 h.symm) (by decide)
      | exact iff_of_false (fun h => n5 h.symm) (by decide)
      | exact iff_of_false (fun h => n6 h.symm) (by decide)
  exact ⟨by simp, hnd, fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj⟩

/-- If `v` is adjacent to `l[k0]`, then there is a last neighbour `l[i]` of `v` on `l`, and
`k0 ≤ i`. -/
theorem exists_max_adj_on_list {V : Type*} (G : SimpleGraph V) (v : V) (l : List V)
    (k0 : ℕ) (hk0 : k0 < l.length) (hk0adj : G.Adj v (l[k0]'hk0)) :
    ∃ (i : ℕ) (hilt : i < l.length), k0 ≤ i ∧ G.Adj v (l[i]'hilt) ∧
      ∀ (m : ℕ) (hm : m < l.length), i < m → ¬ G.Adj v (l[m]'hm) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range l.length).filter
      (fun k => ∃ h : k < l.length, G.Adj v (l[k]'h)) := ⟨_, rfl⟩
  have hmemT : ∀ k : ℕ,
      k ∈ T ↔ (k < l.length ∧ ∃ h : k < l.length, G.Adj v (l[k]'h)) := by
    intro k
    rw [hT, Finset.mem_filter, Finset.mem_range]
  have hne : T.Nonempty := ⟨k0, (hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩⟩
  obtain ⟨hlt, _, hadj⟩ := (hmemT _).mp (Finset.max'_mem T hne)
  refine ⟨T.max' hne, hlt, Finset.le_max' T k0 ((hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩), hadj, ?_⟩
  intro m hm hgt hadjm
  have hle : m ≤ T.max' hne := Finset.le_max' T m ((hmemT m).mpr ⟨hm, hm, hadjm⟩)
  omega

/-- If `v` is adjacent to `l[k0]`, then there is a first neighbour `l[i]` of `v` on `l`, and
`i ≤ k0`. -/
theorem exists_min_adj_on_list {V : Type*} (G : SimpleGraph V) (v : V) (l : List V)
    (k0 : ℕ) (hk0 : k0 < l.length) (hk0adj : G.Adj v (l[k0]'hk0)) :
    ∃ (i : ℕ) (hilt : i < l.length), i ≤ k0 ∧ G.Adj v (l[i]'hilt) ∧
      ∀ (m : ℕ) (hm : m < l.length), m < i → ¬ G.Adj v (l[m]'hm) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range l.length).filter
      (fun k => ∃ h : k < l.length, G.Adj v (l[k]'h)) := ⟨_, rfl⟩
  have hmemT : ∀ k : ℕ,
      k ∈ T ↔ (k < l.length ∧ ∃ h : k < l.length, G.Adj v (l[k]'h)) := by
    intro k
    rw [hT, Finset.mem_filter, Finset.mem_range]
  have hne : T.Nonempty := ⟨k0, (hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩⟩
  obtain ⟨hlt, _, hadj⟩ := (hmemT _).mp (Finset.min'_mem T hne)
  refine ⟨T.min' hne, hlt, Finset.min'_le T k0 ((hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩), hadj, ?_⟩
  intro m hm hgt hadjm
  have hle : T.min' hne ≤ m := Finset.min'_le T m ((hmemT m).mpr ⟨hm, hm, hadjm⟩)
  omega

end PaperLib.PerfectGraph
