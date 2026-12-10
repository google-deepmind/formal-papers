/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.AuxiliaryEndGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.TrackListFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# No end is joined to both other marked edges

This file shows that no end of a marked edge `x k` is joined in `K` to an end of `x i` and to an end
of `x j`. Otherwise the two tracks, each extended by the marked edge at its far end, together with
`x k`, would be three tracks from a common end that contradict `no_three_marked_tracks_at_vertex`.

## Main results

* `no_double_foreign`: no end is joined to ends of both other marked edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- Given two lists whose first element of `P` lies in `Q`, finds the last index of `P` in `Q`. -/
private theorem exists_last_intersection {P Q : List W} (hPne : 0 < P.length)
    (h0Q : P[0]'hPne ∈ Q) :
    ∃ (p : ℕ) (h : p < P.length), P[p]'h ∈ Q ∧ ∀ r (hr : r < P.length), p < r → P[r]'hr ∉ Q := by
  classical
  let pred : ℕ → Prop := fun r => ∃ h : r < P.length, P[r]'h ∈ Q
  have hspec : pred (Nat.findGreatest pred (P.length - 1)) :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨hPne, h0Q⟩
  obtain ⟨hlt, hmem⟩ := hspec
  refine ⟨Nat.findGreatest pred (P.length - 1), hlt, hmem, ?_⟩
  intro r hr hgt hrQ
  exact Nat.findGreatest_is_greatest hgt (by omega) ⟨hr, hrQ⟩

omit [Fintype W] [DecidableEq W] in
/-- Appending a vertex `w` to a track ending at `b` puts `s(b, w)` in its edge set. -/
private theorem last_edge_mem_concat_of_track {G : SimpleGraph W} {R : List W} {a b : W}
    (hR : IsTrackFrom G R a b) (w : W) : s(b, w) ∈ trackEdges (R ++ [w]) := by
  have hpos : 0 < R.length := List.length_pos_of_ne_nil hR.1.1
  have hlast := getElem_length_sub_one_eq_of_getLast?_eq_some hR.2.2 hpos
  have h := last_edge_mem_concat hpos w
  rwa [hlast] at h

omit [Fintype W] [DecidableEq W] in
/-- Appending a vertex to a nontrivial suffix slice of a track in `H \ X` starts outside `X`. -/
private theorem first_edge_slice_concat_notMem_X {H : SimpleGraph W} {X : Set (Sym2 W)}
    {R : List W} (hR : IsTrackList (H.deleteEdges X) R) {p : ℕ} (hp : p + 1 < R.length) (w : W)
    (hlen : 2 ≤ (trackSlice R p (R.length - 1) ++ [w]).length) :
    s((trackSlice R p (R.length - 1) ++ [w])[0]'(by omega),
      (trackSlice R p (R.length - 1) ++ [w])[1]'(by omega)) ∉ X := by
  have hL : (trackSlice R p (R.length - 1)).length = R.length - 1 - p + 1 :=
    length_trackSlice R (by omega : R.length - 1 < R.length) (by omega)
  have h2 : 2 ≤ (trackSlice R p (R.length - 1)).length := by omega
  rw [first_edge_concat h2]
  have e0 : (trackSlice R p (R.length - 1))[0]'(by omega) = R[p]'(by omega) := by
    rw [getElem_trackSlice R (by omega) (by omega : p + 0 < R.length)]
    exact getElem_eq_of_index_eq R (by omega) _ _
  have e1 : (trackSlice R p (R.length - 1))[1]'(by omega) = R[p + 1]'hp := by
    rw [getElem_trackSlice R (by omega) hp]
  rw [e0, e1]
  exact edge_not_mem_of_delete hR hp

omit [Fintype W] [DecidableEq W] in
/-- Appending a vertex to a reversed nontrivial prefix slice in `H \ X` starts outside `X`. -/
private theorem first_edge_rev_slice_concat_notMem_X {H : SimpleGraph W} {X : Set (Sym2 W)}
    {Q : List W} (hQ : IsTrackList (H.deleteEdges X) Q) {mq : ℕ}
    (hmq0 : 0 < mq) (hmqlt : mq < Q.length) (w : W)
    (hlen : 2 ≤ ((trackSlice Q 0 mq).reverse ++ [w]).length) :
    s(((trackSlice Q 0 mq).reverse ++ [w])[0]'(by omega),
      ((trackSlice Q 0 mq).reverse ++ [w])[1]'(by omega)) ∉ X := by
  have hL : (trackSlice Q 0 mq).length = mq + 1 := by
    simpa using length_trackSlice Q hmqlt (Nat.zero_le mq)
  have h2 : 2 ≤ ((trackSlice Q 0 mq).reverse).length := by
    simp only [List.length_reverse, hL]; omega
  rw [first_edge_concat h2]
  have e0 : ((trackSlice Q 0 mq).reverse)[0]'(by omega) = Q[mq]'hmqlt := by
    rw [List.getElem_reverse,
      getElem_trackSlice Q (by rw [hL]; omega) (by rw [hL]; omega)]
    exact getElem_eq_of_index_eq Q (by rw [hL]; omega) _ _
  have e1 : ((trackSlice Q 0 mq).reverse)[1]'(by omega) = Q[mq - 1]'(by omega) := by
    rw [List.getElem_reverse,
      getElem_trackSlice Q (by rw [hL]; omega) (by rw [hL]; omega)]
    exact getElem_eq_of_index_eq Q (by rw [hL]; omega) _ _
  rw [e0, e1, Sym2.eq_swap]
  have hnot := edge_not_mem_of_delete hQ (n := mq - 1) (by omega : mq - 1 + 1 < Q.length)
  have hidx : Q[mq - 1 + 1]'(by omega : mq - 1 + 1 < Q.length) = Q[mq]'hmqlt :=
    getElem_eq_of_index_eq Q (by omega) _ _
  rwa [hidx] at hnot

omit [Fintype W] [DecidableEq W] in
/-- Appending distinct vertices `a ∉ B` and `b ∉ A` preserves intersection `{t}`. -/
private theorem concat_inter_eq_of_pieces {A B : List W} {a b t : W}
    (hAB : ∀ z ∈ A, z ∈ B → z = t) (hbA : b ∉ A) (haB : a ∉ B) (hab : a ≠ b) :
    ∀ z : W, z ∈ A ++ [a] → z ∈ B ++ [b] → z = t := by
  intro z hz1 hz2
  rcases mem_concat_iff.mp hz1 with h1 | h1 <;> rcases mem_concat_iff.mp hz2 with h2 | h2
  · exact hAB z h1 h2
  · exact absurd (h2 ▸ h1) hbA
  · exact absurd (h1 ▸ h2) haB
  · exact absurd (h1.symm.trans h2) hab

omit [DecidableEq W] [Fintype W] in
/-- Two tracks in `H \ X` from `u` to `v` and `w`, together with disjoint marked edges at `u`, `v`
and `w`, produce three tracks meeting only at a common end `t` with at least two starting outside
`X`. -/
private theorem exists_three_marked_tracks_of_two_tracks
    {H : SimpleGraph W} {X : Set (Sym2 W)} {P Q : List W} {u v w u' v' w' : W}
    (hP : IsTrackFrom (H.deleteEdges X) P u v) (hQ : IsTrackFrom (H.deleteEdges X) Q u w)
    (hadjk : H.Adj u u') (hadji : H.Adj v v') (hadjj : H.Adj w w')
    (hXk : s(u, u') ∈ X) (hXi : s(v, v') ∈ X) (hXj : s(w, w') ∈ X)
    (hvu : v ≠ u) (hv'w' : v' ≠ w') (hv'u' : v' ≠ u') (hw'u' : w' ≠ u')
    (hwP : w ∉ P) (hw'P : w' ∉ P) (hu'P : u' ∉ P) (hv'P : v' ∉ P)
    (hv'Q : v' ∉ Q) (hu'Q : u' ∉ Q) (hw'Q : w' ∉ Q) :
    ∃ (b a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
        (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
      IsTrackFrom H P₁ b a₁ ∧ IsTrackFrom H P₂ b a₂ ∧ IsTrackFrom H P₃ b a₃ ∧
      (∀ z : W, z ∈ P₁ → z ∈ P₂ → z = b) ∧
      (∀ z : W, z ∈ P₁ → z ∈ P₃ → z = b) ∧
      (∀ z : W, z ∈ P₂ → z ∈ P₃ → z = b) ∧
      (∃ e ∈ trackEdges P₁, e ∈ X) ∧
      (∃ e ∈ trackEdges P₂, e ∈ X) ∧
      (∃ e ∈ trackEdges P₃, e ∈ X) ∧
      ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
       (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
       (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X)) := by
  classical
  obtain ⟨⟨hQne_nil, hQnd, -⟩, hQhead, hQlast⟩ := id hQ
  have hPne : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  have hQne : 0 < Q.length := List.length_pos_of_ne_nil hQne_nil
  have hP0 : P[0]'hPne = u := getElem_zero_eq_of_head?_eq_some hP.2.1 hPne
  have hPl : P[P.length - 1]'(by omega) = v :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hP.2.2 hPne
  have hQ0 : Q[0]'hQne = u := getElem_zero_eq_of_head?_eq_some hQhead hQne
  have hQl : Q[Q.length - 1]'(by omega) = w :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hQlast hQne
  obtain ⟨p, hplt, htQ, hgreat⟩ :=
    exists_last_intersection hPne (by rw [hP0, ← hQ0]; exact List.getElem_mem hQne)
  obtain ⟨mq, hmqlt, hQmq⟩ := List.mem_iff_getElem.mp htQ
  set t : W := P[p]'hplt with htdef
  have hR₁ : IsTrackFrom (H.deleteEdges X) (trackSlice P p (P.length - 1)) t v := by
    rw [htdef]
    have h := isTrackFrom_trackSlice (i := p) (j := P.length - 1) hP.1
      (by omega : P.length - 1 < P.length) (by omega)
    rwa [hPl] at h
  have hR₂ : IsTrackFrom (H.deleteEdges X) (trackSlice Q mq (Q.length - 1)) t w := by
    rw [← hQmq]
    have h := isTrackFrom_trackSlice (i := mq) (j := Q.length - 1) hQ.1
      (by omega : Q.length - 1 < Q.length) (by omega)
    rwa [hQl] at h
  have hR₃ : IsTrackFrom (H.deleteEdges X) (trackSlice Q 0 mq).reverse t u := by
    rw [← hQmq]
    have h := isTrackFrom_trackSlice (i := 0) (j := mq) hQ.1 hmqlt (Nat.zero_le _)
    rw [hQ0] at h
    exact isTrackFrom_reverse h
  have hL₁ : (trackSlice P p (P.length - 1)).length = P.length - 1 - p + 1 :=
    length_trackSlice P (by omega : P.length - 1 < P.length) (by omega)
  have hL₂ : (trackSlice Q mq (Q.length - 1)).length = Q.length - 1 - mq + 1 :=
    length_trackSlice Q (by omega : Q.length - 1 < Q.length) (by omega)
  have hL₃ : (trackSlice Q 0 mq).length = mq + 1 := by
    simpa using length_trackSlice Q hmqlt (Nat.zero_le mq)
  have hR₁Q : ∀ z ∈ trackSlice P p (P.length - 1), z ∈ Q → z = t := by
    intro z hz hzQ
    obtain ⟨r, hr, hpr, -, hrz⟩ :=
      (mem_trackSlice_iff (by omega : P.length - 1 < P.length) (by omega)).mp hz
    rcases eq_or_lt_of_le hpr with rfl | h
    · exact hrz.symm
    · exact absurd (hrz ▸ hzQ) (hgreat r hr h)
  have hR₂₃ : ∀ z ∈ trackSlice Q mq (Q.length - 1), z ∈ (trackSlice Q 0 mq).reverse → z = t := by
    intro z h2 h3
    obtain ⟨r₁, hr₁, hle₁, -, he₁⟩ :=
      (mem_trackSlice_iff (by omega : Q.length - 1 < Q.length) (by omega)).mp h2
    obtain ⟨r₂, hr₂, -, hle₂', he₂⟩ :=
      (mem_trackSlice_iff hmqlt (Nat.zero_le mq)).mp (List.mem_reverse.mp h3)
    have hrr : r₁ = r₂ := hQnd.getElem_inj_iff.mp (he₁.trans he₂.symm)
    rw [← hQmq, ← he₁]
    exact getElem_eq_of_index_eq Q (by omega) hr₁ hmqlt
  have hlen₁ : 2 ≤ (trackSlice P p (P.length - 1) ++ [v']).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hL₁]; omega
  have hlen₂ : 2 ≤ (trackSlice Q mq (Q.length - 1) ++ [w']).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hL₂]; omega
  have hlen₃ : 2 ≤ ((trackSlice Q 0 mq).reverse ++ [u']).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, hL₃]
    omega
  have hmqne : mq ≠ Q.length - 1 := fun h =>
    hwP ((by rw [← hQmq, ← hQl]; exact getElem_eq_of_index_eq Q h hmqlt (by omega) : t = w) ▸
      List.getElem_mem hplt)
  have h2first := first_edge_slice_concat_notMem_X hQ.1 (by omega : mq + 1 < Q.length) w' hlen₂
  refine ⟨t, v', w', u',
    trackSlice P p (P.length - 1) ++ [v'],
    trackSlice Q mq (Q.length - 1) ++ [w'],
    (trackSlice Q 0 mq).reverse ++ [u'], hlen₁, hlen₂, hlen₃,
    isTrackFrom_concat (isTrackFrom_of_delete hR₁) hadji (fun h => hv'P (mem_of_mem_trackSlice h)),
    isTrackFrom_concat (isTrackFrom_of_delete hR₂) hadjj (fun h => hw'Q (mem_of_mem_trackSlice h)),
    isTrackFrom_concat (isTrackFrom_of_delete hR₃) hadjk
      (fun h => hu'Q (mem_of_mem_trackSlice (List.mem_reverse.mp h))),
    concat_inter_eq_of_pieces (fun z h1 h2 => hR₁Q z h1 (mem_of_mem_trackSlice h2))
      (fun h => hw'P (mem_of_mem_trackSlice h)) (fun h => hv'Q (mem_of_mem_trackSlice h)) hv'w',
    concat_inter_eq_of_pieces
      (fun z h1 h3 => hR₁Q z h1 (mem_of_mem_trackSlice (List.mem_reverse.mp h3)))
      (fun h => hu'P (mem_of_mem_trackSlice h))
      (fun h => hv'Q (mem_of_mem_trackSlice (List.mem_reverse.mp h))) hv'u',
    concat_inter_eq_of_pieces hR₂₃ (fun h => hu'Q (mem_of_mem_trackSlice h))
      (fun h => hw'Q (mem_of_mem_trackSlice (List.mem_reverse.mp h))) hw'u',
    ⟨_, last_edge_mem_concat_of_track hR₁ v', hXi⟩,
    ⟨_, last_edge_mem_concat_of_track hR₂ w', hXj⟩,
    ⟨_, last_edge_mem_concat_of_track hR₃ u', hXk⟩, ?_⟩
  by_cases hpv : p = P.length - 1
  · have htv : t = v := by
      rw [htdef, ← hPl]; exact getElem_eq_of_index_eq P hpv hplt (by omega)
    have hmq0 : mq ≠ 0 := fun h =>
      hvu (htv ▸ (by rw [← hQmq, ← hQ0]; exact getElem_eq_of_index_eq Q h hmqlt hQne))
    exact Or.inr (Or.inr ⟨h2first,
      first_edge_rev_slice_concat_notMem_X hQ.1 (by omega) hmqlt u' hlen₃⟩)
  · exact Or.inl ⟨first_edge_slice_concat_notMem_X hP.1 (by omega) v' hlen₁, h2first⟩

omit [DecidableEq W] [Fintype W] in
/-- If there are no three tracks as in `no_three_marked_tracks_at_vertex`, then for distinct `i, j,
k`, no end of `x k` is joined in the auxiliary graph to an end of `x i` and to an end of `x j`. -/
theorem no_double_foreign
    (H : SimpleGraph W) (X : Set (Sym2 W)) (A : Set W) (x : Fin 3 → Sym2 W)
    (hxX : ∀ i, x i ∈ X) (hxE : ∀ i, x i ∈ H.edgeSet)
    (hdisj : ∀ i j, i ≠ j → DisjointEdges (x i) (x j))
    (hno_three_tracks :
      ¬ ∃ (b a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
          (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
        IsTrackFrom H P₁ b a₁ ∧ IsTrackFrom H P₂ b a₂ ∧ IsTrackFrom H P₃ b a₃ ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₂ → v = b) ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₃ → v = b) ∧
        (∀ v : W, v ∈ P₂ → v ∈ P₃ → v = b) ∧
        (∃ e ∈ trackEdges P₁, e ∈ X) ∧
        (∃ e ∈ trackEdges P₂, e ∈ X) ∧
        (∃ e ∈ trackEdges P₃, e ∈ X) ∧
        ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
         (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
         (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u v w : W} (hu : u ∈ x k) (hv : v ∈ x i) (hw : w ∈ x j)
    (h1 : KAdj H X A x u v) (h2 : KAdj H X A x u w) : False := by
  classical
  obtain ⟨P, hP, -, hPT⟩ := h1
  obtain ⟨Q, hQ, -, hQT⟩ := h2
  obtain ⟨u', hxk⟩ := Sym2.mem_iff_exists.mp hu
  obtain ⟨v', hxi⟩ := Sym2.mem_iff_exists.mp hv
  obtain ⟨w', hxj⟩ := Sym2.mem_iff_exists.mp hw
  have hu'x : u' ∈ x k := by rw [hxk]; exact Sym2.mem_mk_right _ _
  have hv'x : v' ∈ x i := by rw [hxi]; exact Sym2.mem_mk_right _ _
  have hw'x : w' ∈ x j := by rw [hxj]; exact Sym2.mem_mk_right _ _
  have hadjk : H.Adj u u' := by have h := hxE k; rw [hxk] at h; exact h
  have hadji : H.Adj v v' := by have h := hxE i; rw [hxi] at h; exact h
  have hadjj : H.Adj w w' := by have h := hxE j; rw [hxj] at h; exact h
  have hne : ∀ (a b : W) (p q : Fin 3), p ≠ q → a ∈ x p → b ∈ x q → a ≠ b :=
    fun a b p q hpq ha hb hab => hdisj p q hpq a ⟨ha, hab ▸ hb⟩
  have hnotP : ∀ z : W, z ∈ Terminals x → z ≠ u → z ≠ v → z ∉ P :=
    fun z hz h1 h2 hzP => (hPT z hzP hz).elim h1 h2
  have hnotQ : ∀ z : W, z ∈ Terminals x → z ≠ u → z ≠ w → z ∉ Q :=
    fun z hz h1 h2 hzQ => (hQT z hzQ hz).elim h1 h2
  exact hno_three_tracks (exists_three_marked_tracks_of_two_tracks hP hQ hadjk hadji hadjj
    (by rw [← hxk]; exact hxX k) (by rw [← hxi]; exact hxX i) (by rw [← hxj]; exact hxX j)
    (hne v u i k hik hv hu) (hne v' w' i j hij hv'x hw'x) (hne v' u' i k hik hv'x hu'x)
    (hne w' u' j k hjk hw'x hu'x)
    (hnotP w ⟨j, hw⟩ (hne w u j k hjk hw hu) (hne w v j i hij.symm hw hv))
    (hnotP w' ⟨j, hw'x⟩ (hne w' u j k hjk hw'x hu) (hne w' v j i hij.symm hw'x hv))
    (hnotP u' ⟨k, hu'x⟩ hadjk.ne' (hne u' v k i (Ne.symm hik) hu'x hv))
    (hnotP v' ⟨i, hv'x⟩ (hne v' u i k hik hv'x hu) hadji.ne')
    (hnotQ v' ⟨i, hv'x⟩ (hne v' u i k hik hv'x hu) (hne v' w i j hij hv'x hw))
    (hnotQ u' ⟨k, hu'x⟩ hadjk.ne' (hne u' w k j (Ne.symm hjk) hu'x hw))
    (hnotQ w' ⟨j, hw'x⟩ (hne w' u j k hjk hw'x hu) hadjj.ne'))

end PaperLib.PerfectGraph
