/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions

/-!
# Paths inside a hole

Let `C` be a hole. A path of `G` with all its vertices on `C` runs along `C`, in one of the two
directions. So a path of the hole needs no positions on `C`: it is a path `P` of `G` such that every
vertex of `P` is on `C`. This file proves this and some facts about such paths. Two nonadjacent
vertices of `C` are joined by exactly two of these paths, which together cover `C`.

## Main results

* `IsHoleList.eq_or_eq_of_adj`: a vertex of a hole has at most two neighbours on it
* `IsHoleList.exists_append_perm`: a path inside a hole runs along it
* `IsHoleList.exists_isPathList_cons`, `IsHoleList.exists_isPathList_concat`: such a path can be
  extended in the hole
* `not_adj_interior_of_mem`: the interior of such a path has no other neighbours on the hole
* `IsHoleList.false_of_subset_path`: no hole lies on a path
* `IsHoleList.exists_path_of_mem`: any two vertices of a hole are joined by a path inside it
* `IsHoleList.exists_complementary_path`: the other path between the ends of a path inside a hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C P : List V} {u v : V}

/-- A vertex of a path or hole has at most two neighbours on it. -/
private theorem eq_of_adj_of_mem (hC : IsPathList G C ∨ IsHoleList G C) {x a b c : V} (hx : x ∈ C)
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c)
    (hab : a ≠ b) : c = a ∨ c = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hc
  have hjk : j ≠ k := fun h => hab (getElem_congr_idx h)
  refine (show l = j ∨ l = k from ?_).imp getElem_congr_idx getElem_congr_idx
  rcases hC with hC | hC
  · rw [hC.adj_iff] at hxa hxb hxc
    omega
  · rw [hC.adj_getElem_iff] at hxa hxb hxc
    have := hC.four_le_length
    omega

/-- A vertex of a hole has at most two neighbours on it. -/
theorem IsHoleList.eq_or_eq_of_adj (hC : IsHoleList G C) {x a b c : V} (hx : x ∈ C) (ha : a ∈ C)
    (hb : b ∈ C) (hc : c ∈ C) (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c) (hab : a ≠ b) :
    c = a ∨ c = b :=
  eq_of_adj_of_mem (Or.inr hC) hx ha hb hc hxa hxb hxc hab

/-- A path that starts along a hole and stays on it is an initial part of the hole. -/
private theorem prefix_of_first_two (hC : IsHoleList G C) (hP : IsPathList G P)
    (hPC : ∀ x ∈ P, x ∈ C) (h1 : 1 < P.length) (h1C : 1 < C.length)
    (h0 : P[0]'(Nat.lt_of_succ_lt h1) = C[0]'(Nat.lt_of_succ_lt h1C)) (h1' : P[1] = C[1]) :
    P <+: C := by
  have hle : P.length ≤ C.length := (hP.nodup.subperm hPC).length_le
  have key : ∀ (i : ℕ) (hi : i < P.length), P[i] = C[i]'(hi.trans_le hle) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with - | - | i
      · exact h0
      · exact h1'
      obtain ⟨j, hj, hji⟩ := List.getElem_of_mem (hPC _ (List.getElem_mem hi))
      have hadj := hP.adj_succ hi
      rw [ih (i + 1) (by omega) (by omega), ← hji] at hadj
      have hidx := (hC.adj_getElem_iff _ hj).mp hadj
      have hne : ∀ (k : ℕ) (hk : k < i + 2), j ≠ k := by
        rintro k hk rfl
        rw [← ih j hk (by omega)] at hji
        have := hP.nodup.getElem_inj_iff.mp hji
        omega
      have := hne 0 (by omega)
      have := hne i (by omega)
      rw [← hji]
      exact getElem_congr_idx (by omega)
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by rw [List.length_take]; omega) fun i hi _ => ?_
  rw [List.getElem_take, key i hi]

/-- A proper initial part of a hole is a path. -/
theorem IsHoleList.isPathList_of_append {l l' : List V} (hC : IsHoleList G (l ++ l')) (hl : l ≠ [])
    (hl' : l' ≠ []) : IsPathList G l :=
  hC.isPathList_of_infix (List.prefix_append l l').isInfix hl (by simpa [List.length_pos_iff])

/-- A path of `G` with all its vertices on a hole runs along the hole. So the hole, read from the
first vertex of the path in one of the two directions, is this path followed by the other vertices.
-/
private theorem exists_isRotated_append (hC : IsHoleList G C) (hP : IsPathList G P)
    (hPC : ∀ x ∈ P, x ∈ C) : ∃ R, P ++ R ~r C ∨ P ++ R ~r C.reverse := by
  match P, hP with
  | [], hP => exact absurd rfl hP.ne_nil
  | x :: l, hP =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (hPC x List.mem_cons_self)
    have hD : IsHoleList G (x :: (t ++ s)) := by
      simpa [List.rotate_append_length_eq] using hC.rotate s.length
    have hrot : x :: (t ++ s) ~r s ++ x :: t := List.isRotated_append (l := x :: t)
    match l, hP with
    | [], _ => exact ⟨t ++ s, Or.inl hrot⟩
    | y :: l, hP =>
      -- in one of the two directions the second vertex of the path follows the first one
      obtain ⟨D, hD, hDC, h1, h0, h1y⟩ : ∃ D, IsHoleList G D ∧
          (D ~r s ++ x :: t ∨ D ~r (s ++ x :: t).reverse) ∧
          ∃ h1 : 1 < D.length, x = D[0]'(Nat.lt_of_succ_lt h1) ∧ y = D[1] := by
        have hxy : G.Adj x y := hP.adj_succ (i := 0) (by simp)
        obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem
          (hrot.mem_iff.mpr (hPC y (List.mem_cons_of_mem _ List.mem_cons_self)))
        have h4 := hD.four_le_length
        rcases (show j = 1 ∨ j = (x :: (t ++ s)).length - 1 by
          have := (hD.adj_getElem_iff (i := 0) (by omega) hj).mp (by rw [hjy]; exact hxy)
          omega) with rfl | rfl
        · exact ⟨_, hD, Or.inl hrot, hj, rfl, hjy.symm⟩
        · have hrev : (x :: (t ++ s)).reverse.rotate (t ++ s).reverse.length =
              x :: (t ++ s).reverse := by
            rw [List.reverse_cons, List.rotate_append_length_eq, List.singleton_append]
          refine ⟨_, hrev ▸ hD.reverse.rotate _,
            Or.inr ((hrev ▸ List.IsRotated.forall _ _ : _ ~r _).trans hrot.reverse), ?_, rfl, ?_⟩
          · rw [List.length_cons, List.length_reverse, ← List.length_cons (a := x)]
            omega
          · rw [← hjy, List.getElem_cons_succ, List.getElem_reverse, List.getElem_cons]
            simp only [List.length_cons] at h4 ⊢
            rw [dite_eq_right (by omega)]
            exact getElem_congr_idx (by omega)
      obtain ⟨R, rfl⟩ := prefix_of_first_two hD hP (fun z hz => hDC.elim (·.mem_iff.mpr (hPC z hz))
        (·.mem_iff.mpr (List.mem_reverse.mpr (hPC z hz)))) (by simp) h1 h0 h1y
      exact ⟨R, hDC⟩

/-- A path of `G` with all its vertices on a hole can be continued around the hole, by the other
vertices of the hole. -/
theorem IsHoleList.exists_append_perm (hC : IsHoleList G C) (hP : IsPathList G P)
    (hPC : ∀ x ∈ P, x ∈ C) : ∃ R, IsHoleList G (P ++ R) ∧ (P ++ R).Perm C := by
  obtain ⟨R, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := (exists_isRotated_append hC hP hPC).imp
    fun R hR => hR.imp List.IsRotated.symm List.IsRotated.symm
  · exact ⟨R, hk ▸ hC.rotate k, hk ▸ C.rotate_perm k⟩
  · exact ⟨R, hk ▸ hC.reverse.rotate k, hk ▸ (C.reverse.rotate_perm k).trans C.reverse_perm⟩

/-- A path in a hole that leaves out at least two vertices of the hole can be extended in the hole
beyond its first vertex. -/
theorem IsHoleList.exists_isPathList_cons (hC : IsHoleList G C) (hP : IsPathList G P)
    (hPC : ∀ x ∈ P, x ∈ C) (hlen : P.length + 2 ≤ C.length) : ∃ r ∈ C, IsPathList G (r :: P) := by
  obtain ⟨R, hR, hperm⟩ := hC.exists_append_perm hP hPC
  have h2 := hperm.length_eq
  rw [List.length_append] at h2
  obtain ⟨T, r, rfl⟩ := R.eq_nil_or_concat'.resolve_left (by
    rintro rfl
    simp only [List.length_nil, add_zero] at h2
    omega)
  rw [List.length_append, List.length_singleton] at h2
  have hD : IsHoleList G (r :: P ++ T) := by
    have := hR.rotate (P ++ T).length
    rwa [← List.append_assoc, List.rotate_append_length_eq] at this
  exact ⟨r, hperm.mem_iff.mp (by simp), hD.isPathList_of_append (List.cons_ne_nil _ _)
    (List.length_pos_iff.mp (by omega))⟩

/-- A path in a hole that leaves out at least two vertices of the hole can be extended in the hole
beyond its last vertex. -/
theorem IsHoleList.exists_isPathList_concat (hC : IsHoleList G C) (hP : IsPathList G P)
    (hPC : ∀ x ∈ P, x ∈ C) (hlen : P.length + 2 ≤ C.length) :
    ∃ r ∈ C, IsPathList G (P ++ [r]) := by
  obtain ⟨r, hr, h⟩ := hC.exists_isPathList_cons hP.reverse
    (fun x hx => hPC x (List.mem_reverse.mp hx)) (by rwa [List.length_reverse])
  exact ⟨r, hr, by simpa using h.reverse⟩

/-- Let `P` be a path inside a path or hole `C`. A vertex of `C` that is not on `P` has no neighbour
in the interior of `P`. -/
theorem not_adj_interior_of_mem (hC : IsPathList G C ∨ IsHoleList G C) (hP : IsPathList G P)
    (hPC : ∀ x ∈ P, x ∈ C) {x y : V} (hx : x ∈ C) (hxP : x ∉ P) (hy : y ∈ interior P) :
    ¬ G.Adj x y := by
  obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp hy
  intro hadj
  have hmem : ∀ (i : ℕ) (hi : i < P.length), P[i] ∈ C := fun i hi => hPC _ (List.getElem_mem hi)
  rcases eq_of_adj_of_mem hC (hmem k hk) (hmem (k - 1) (by omega)) (hmem (k + 1) (by omega)) hx
    ((hP.adj_iff _ _).mpr (Or.inr (by omega))) ((hP.adj_iff _ _).mpr (Or.inl rfl)) hadj.symm
    (hP.ne_of_ne_index _ _ (by omega)) with rfl | rfl
  exacts [hxP (List.getElem_mem _), hxP (List.getElem_mem _)]

/-- No hole has all its vertices on a path. The vertex of the hole that comes last on the path would
need its two neighbours on the hole both just before it. -/
theorem IsHoleList.false_of_subset_path (hC : IsHoleList G C) (hP : IsPathList G P)
    (hCP : ∀ x ∈ C, x ∈ P) : False := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hC.four_le_length)
  obtain ⟨k, ⟨hk, hkC⟩, hmax⟩ := exists_isGreatest_positions (p := (· ∈ C)) ⟨x, hCP x hx, hx⟩
  obtain ⟨Q, a, b, hQ, hlen, hmem, hadj⟩ := hC.exists_path_minus_vertex hkC
  have hpred : ∀ z ∈ Q, G.Adj P[k] z → z = P[k - 1]'(by omega) := by
    intro z hz hkz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hCP z ((hmem z).mp hz).1)
    have hjk := hmax ⟨hj, ((hmem _).mp hz).1⟩
    have := (hP.adj_iff hk hj).mp hkz
    exact getElem_congr_idx (by omega)
  have hab := hQ.ends_mem
  refine hQ.ends_ne ?_ ((hpred a hab.1 ((hadj a hab.1).mpr (Or.inl rfl))).trans
    (hpred b hab.2 ((hadj b hab.2).mpr (Or.inr rfl))).symm)
  have := hC.four_le_length
  rw [pathLength]
  omega

/-- Any two vertices of a hole are joined by a path inside it. -/
theorem IsHoleList.exists_path_of_mem (hC : IsHoleList G C) (hu : u ∈ C) (hv : v ∈ C) :
    ∃ P, IsPathFrom G P u v ∧ ∀ x ∈ P, x ∈ C :=
  ConnectedSet.exists_isPathFrom (connectedSet_setOf_mem_of_isChain
    (List.isChain_iff_getElem.mpr fun _ hi => hC.adj_succ hi)) hu hv

/-- Let `P` be a path inside a hole `C` whose ends `u` and `v` are distinct and not adjacent. Then
there is a second path `Q` from `u` to `v` inside `C`. The two paths together cover `C`, they share
only `u` and `v`, and their lengths add up to the length of `C`. -/
theorem IsHoleList.exists_complementary_path (hC : IsHoleList G C) (hP : IsPathFrom G P u v)
    (hPC : ∀ x ∈ P, x ∈ C) (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    ∃ Q, IsPathFrom G Q u v ∧ (∀ x, x ∈ C ↔ x ∈ P ∨ x ∈ Q) ∧ (∀ x ∈ P, x ∈ Q → x = u ∨ x = v) ∧
      pathLength P + pathLength Q = C.length := by
  obtain ⟨R, hR, hperm⟩ := hC.exists_append_perm hP.isPathList hPC
  have h3 := hP.three_le_length_of_not_adj huv hadj
  obtain ⟨A, rfl⟩ : ∃ A, P = u :: (A ++ [v]) := by
    match P, hP, h3 with
    | a :: b :: l, hP, _ =>
      obtain rfl : a = u := Option.some_injective _ hP.head?_eq
      obtain ⟨T, w, hT⟩ := (b :: l).eq_nil_or_concat'.resolve_left (List.cons_ne_nil _ _)
      rw [hT] at hP ⊢
      obtain rfl : w = v := by simpa [List.getLast?_cons] using hP.getLast?_eq
      exact ⟨T, rfl⟩
  have hD : IsHoleList G (v :: R ++ u :: A) := by
    have := hR.rotate (u :: A).length
    rwa [show u :: (A ++ [v]) ++ R = (u :: A) ++ (v :: R) by simp,
      List.rotate_append_length_eq] at this
  have hpath : IsPathFrom G (v :: (R ++ [u])) v u := by
    refine ⟨IsHoleList.isPathList_of_append (l := v :: (R ++ [u])) (l' := A)
      (by simpa using hD) (List.cons_ne_nil _ _) ?_, rfl, List.getLast?_concat (l := v :: R)⟩
    rintro rfl
    simp at h3
  have hnd := hR.nodup
  refine ⟨_, hpath.reverse, fun x => ?_, fun x hx hxQ => ?_, ?_⟩
  · rw [← hperm.mem_iff]
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
    tauto
  · simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
      at hx hxQ
    have := List.disjoint_of_nodup_append hnd (a := x) (by simpa using hx)
    tauto
  · rw [← hperm.length_eq]
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil,
      List.length_reverse]
    omega

end PaperLib.PerfectGraph
