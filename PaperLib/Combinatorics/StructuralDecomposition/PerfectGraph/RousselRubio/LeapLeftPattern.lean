/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# The left case of an antipath across a path

Let `p` be an induced path and let `p_s-q-p_{s+1}` be an odd antipath whose internal vertices have
neighbours on both sides of `p`. If the complement gives an antipath that closes through two
vertices before `p_s`, then the nonedges between `q` and five consecutive vertices of `p` are
exactly three named pairs.

## Main results

* `leap_left_nonedges`: the nonedges in the left case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- An element of `p.take k` occurs at some index `< k` in `p`. -/
private theorem mem_take_index {p : List V} {k : ℕ} {z : V} (hz : z ∈ p.take k) :
    ∃ i : ℕ, ∃ hi : i < p.length, i < k ∧ p[i]'hi = z := by
  obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hz
  have hip : i < p.length := lt_of_lt_of_le hi (by
    simp only [List.length_take]
    exact Nat.min_le_right _ _)
  have hik : i < k := by
    rw [List.length_take] at hi
    omega
  refine ⟨i, hip, hik, ?_⟩
  rw [← hieq]
  exact (List.getElem_take ..).symm

/-- An element of `p.drop k` occurs at some index `≥ k` in `p`. -/
private theorem mem_drop_index {p : List V} {k : ℕ} {z : V} (hz : z ∈ p.drop k) :
    ∃ i : ℕ, ∃ hi : i < p.length, k ≤ i ∧ p[i]'hi = z := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hz
  have hjlen : j < p.length - k := by simpa only [List.length_drop] using hj
  refine ⟨k + j, by omega, by omega, ?_⟩
  rw [← hjeq]
  simp only [List.getElem_drop]

/-- The element at index `i ≥ k` belongs to `p.drop k`. -/
private theorem mem_drop_of_index {p : List V} {k i : ℕ} (hi : i < p.length) (hki : k ≤ i) :
    p[i]'hi ∈ p.drop k := by
  refine List.mem_iff_getElem.mpr ⟨i - k, by simp only [List.length_drop]; omega, ?_⟩
  rw [List.getElem_drop]
  have heq : k + (i - k) = i := by omega
  simp only [heq]

/-- Two distinct vertices that are nonadjacent in `Gᶜ` are adjacent in `G`. -/
private theorem adj_of_not_compl_adj {G : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (hc : ¬ Gᶜ.Adj x y) : G.Adj x y := by
  by_contra hcon
  exact hc ((G.compl_adj x y).2 ⟨hne, hcon⟩)

/-- Entry `j + 2` of `u :: ((a :: q) ++ [v])` is `q[j]`. -/
private theorem get_q_in_left_path (u a v : V) (q : List V) {j : ℕ} (hj : j < q.length) :
    (u :: ((a :: q) ++ [v]))[j + 2]'(by
      rw [List.length_cons, List.length_append, List.length_cons, List.length_singleton]; omega) =
      q[j]'hj := by
  rw [List.getElem_cons_succ, List.getElem_append_left (by rw [List.length_cons]; omega),
    List.getElem_cons_succ]

/-- The last entry of `u :: ((a :: q) ++ [v])` is `v`. -/
private theorem get_last_in_left_path (u a v : V) (q : List V) :
    (u :: ((a :: q) ++ [v]))[q.length + 2]'(by
      rw [List.length_cons, List.length_append, List.length_cons, List.length_singleton]; omega) =
      v := by
  rw [List.getElem_cons_succ, List.getElem_append_right (by rw [List.length_cons])]
  simp only [List.length_cons, List.getElem_singleton]

/-- The two vertices `u, v ∈ p.take (s - 1)` closing the left complement path must be
`p[s - 3]` and `p[s - 2]`, so in particular `3 ≤ s`. -/
private theorem left_ends_eq_prev_two {G : SimpleGraph V} {p q : List V} {s : ℕ}
    (hp : IsPathList G p) (hs1 : 2 ≤ s) (hslt : s < p.length) (hq3 : 3 ≤ q.length)
    {u v : V} (hu : u ∈ p.take (s - 1)) (hv : v ∈ p.take (s - 1))
    (huv : ¬ Gᶜ.Adj u v)
    (hW : IsPathList Gᶜ (u :: ((p[s - 1]'(by omega) :: q) ++ [v]))) :
    ∃ hs3 : 3 ≤ s, p[s - 3]'(by omega) = u ∧ p[s - 2]'(by omega) = v := by
  have hsm1lt : s - 1 < p.length := by omega
  let W : List V := u :: ((p[s - 1]'(by omega) :: q) ++ [v])
  have hW' : IsPathList Gᶜ W := hW
  have hWlen : W.length = q.length + 3 := by
    simp only [W, List.length_cons, List.length_append, List.length_nil]
  have hW0 : W[0]'(by omega) = u := rfl
  have hW1 : W[1]'(by omega) = p[s - 1]'(by omega) := rfl
  have hWlast : W[q.length + 2]'(by omega) = v := get_last_in_left_path u _ v q
  obtain ⟨iu, hiu, hius, hiueq⟩ := mem_take_index hu
  obtain ⟨iv, hiv, hivs, hiveq⟩ := mem_take_index hv
  have hpsv_ne : p[s - 1]'hsm1lt ≠ v := fun he =>
    path_ne_of_ne_index hW' (i := 1) (j := q.length + 2) (by omega) (by omega) (by omega)
      (hW1.trans (he.trans hWlast.symm))
  have hpsv_nc : ¬ Gᶜ.Adj (p[s - 1]'hsm1lt) v := fun hadj =>
    path_not_adj_of_gap hW' (i := 1) (j := q.length + 2)
      (by omega) (by omega) (by omega) (by omega) (by simpa only [hW1, hWlast] using hadj)
  have hpsv : G.Adj (p[s - 1]'hsm1lt) v := adj_of_not_compl_adj hpsv_ne hpsv_nc
  have hiv_eq : iv = s - 2 := by
    rw [← hiveq] at hpsv
    rcases (path_adj_iff hp hsm1lt hiv).mp hpsv with h | h <;> omega
  subst iv
  have huv_ne : u ≠ v := fun he =>
    path_ne_of_ne_index hW' (i := 0) (j := q.length + 2) (by omega) (by omega) (by omega)
      (hW0.trans (he.trans hWlast.symm))
  have huvG : G.Adj u v := adj_of_not_compl_adj huv_ne huv
  have hiune : iu ≠ s - 2 := fun he => huv_ne (by rw [← hiueq, ← hiveq]; subst he; rfl)
  have hs3 : 3 ≤ s := by omega
  have hiu_eq : iu = s - 3 := by
    rw [← hiueq, ← hiveq] at huvG
    rcases (path_adj_iff hp hiu hiv).mp huvG with h | h <;> omega
  subst iu
  exact ⟨hs3, hiueq, hiveq⟩

/-- Every vertex of `W = u :: ((p[s - 1] :: q) ++ [v])` lies outside `T = {z | z ∈ p.drop s}`,
and `u, v` are the exact vertices of `W` complete to `T` in `Gᶜ`. -/
private theorem left_path_vs_suffix {G : SimpleGraph V} {p q : List V} {s : ℕ}
    (hp : IsPathList G p) (hs3 : 3 ≤ s) (hslt : s < p.length)
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y)
    {u v : V} (hiueq : p[s - 3]'(by omega) = u) (hiveq : p[s - 2]'(by omega) = v) :
    let T : Set V := {z : V | z ∈ p.drop s}
    let W : List V := u :: ((p[s - 1]'(by omega) :: q) ++ [v])
    (∀ z ∈ W, z ∉ T) ∧ VertexComplete Gᶜ u T ∧ VertexComplete Gᶜ v T ∧
      (∀ z ∈ W, VertexComplete Gᶜ z T → z = u ∨ z = v) := by
  intro T W
  have hnotT : ∀ (k : ℕ) (hk : k < p.length), k < s → p[k]'hk ∉ T := by
    intro k hk hks hzT
    obtain ⟨i, hi, his, hiz⟩ := mem_drop_index hzT
    have := hp.nodup.getElem_inj_iff.mp hiz
    omega
  have hWout : ∀ z ∈ W, z ∉ T := by
    intro z hz hzT
    simp only [W, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hz
    rcases hz with rfl | rfl | hz | rfl
    · exact hnotT (s - 3) (by omega) (by omega) (hiueq.symm ▸ hzT)
    · exact hnotT (s - 1) (by omega) (by omega) hzT
    · obtain ⟨i, hi, his, hiz⟩ := mem_drop_index hzT
      obtain ⟨zL, hzL, hzzL⟩ := hqleft z hz
      obtain ⟨j, hj, hjs, hjz⟩ := mem_take_index hzL
      rw [← hiz, ← hjz] at hzzL
      rcases (path_adj_iff hp hi hj).mp hzzL with h | h <;> omega
    · exact hnotT (s - 2) (by omega) (by omega) (hiveq.symm ▸ hzT)
  have hcomp_of_gap : ∀ (k : ℕ) (hk : k < p.length), k + 2 ≤ s → VertexComplete Gᶜ (p[k]'hk) T := by
    intro k hk hks z hzT
    obtain ⟨i, hi, his, hiz⟩ := mem_drop_index hzT
    refine (G.compl_adj _ _).2 ⟨fun he => by
      have := hp.nodup.getElem_inj_iff.mp (he.trans hiz.symm); omega, ?_⟩
    rw [← hiz]
    exact path_not_adj_of_gap hp hk hi (by omega) (by omega)
  have huT : VertexComplete Gᶜ u T := hiueq ▸ hcomp_of_gap (s - 3) (by omega) (by omega)
  have hvT : VertexComplete Gᶜ v T := hiveq ▸ hcomp_of_gap (s - 2) (by omega) (by omega)
  have hcomplete_unique : ∀ z ∈ W, VertexComplete Gᶜ z T → z = u ∨ z = v := by
    intro z hz hc
    simp only [W, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hz
    rcases hz with hz | rfl | hz | hz
    · exact Or.inl hz
    · have hmem : p[s]'hslt ∈ T := mem_drop_of_index hslt le_rfl
      have hadj := path_adj_succ hp (i := s - 1) (by omega)
      have heq : s - 1 + 1 = s := by omega
      have hadj' : G.Adj (p[s - 1]'(by omega)) (p[s]'hslt) := by simpa only [heq] using hadj
      exact False.elim (((G.compl_adj _ _).1 (hc _ hmem)).2 hadj')
    · obtain ⟨zR, hzR, hzzR⟩ := hqright z hz
      have hzRT : zR ∈ T := by
        obtain ⟨i, hi, his, hiz⟩ := mem_drop_index hzR
        exact hiz ▸ mem_drop_of_index hi (by omega)
      exact False.elim (((G.compl_adj _ _).1 (hc zR hzRT)).2 hzzR)
    · exact Or.inr hz
  exact ⟨hWout, huT, hvT, hcomplete_unique⟩

/-- Applying the odd-path leap theorem in `Gᶜ` to `W` and the suffix `p.drop s` produces a leap
whose two vertices are `p[s + 1]` and `p[s]`. -/
private theorem exists_leap_right_pair [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {p q : List V} {s : ℕ} (hp : IsPathList G p) (hs3 : 3 ≤ s) (hs2 : s ≤ p.length - 2)
    (hq3 : 3 ≤ q.length) (hqodd : Odd q.length)
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y)
    {u v : V} (huv : ¬ Gᶜ.Adj u v)
    (hiueq : p[s - 3]'(by omega) = u) (hiveq : p[s - 2]'(by omega) = v)
    (hW : IsPathList Gᶜ (u :: ((p[s - 1]'(by omega) :: q) ++ [v]))) :
    IsLeapForPath Gᶜ (u :: ((p[s - 1]'(by omega) :: q) ++ [v]))
      (p[s + 1]'(by omega)) (p[s]'(by omega)) := by
  have := Fintype.ofFinite V
  classical
  let T : Set V := {z : V | z ∈ p.drop s}
  let W : List V := u :: ((p[s - 1]'(by omega) :: q) ++ [v])
  have hWlen : W.length = q.length + 3 := by
    simp only [W, List.length_cons, List.length_append, List.length_nil]
  have hW1 : W[1]'(by omega) = p[s - 1]'(by omega) := rfl
  have hTanti : AnticonnectedSet Gᶜ T := by
    unfold AnticonnectedSet
    simpa only [compl_compl] using
      connectedSet_setOf_mem_of_isPathList (isPathList_drop hp (by omega))
  obtain ⟨hWout, huT, hvT, hcomplete_unique⟩ :=
    left_path_vs_suffix hp hs3 (by omega) hqleft hqright hiueq hiveq
  have hWhead : W.head? = some u := rfl
  have hWlastopt : W.getLast? = some v := by
    simp only [W]
    rw [List.getLast?_cons_of_ne_nil (by simp only [ne_eq, List.append_eq_nil_iff,
        List.cons_ne_self, not_false_eq_true, and_false]),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hWodd : Odd (pathLength W) := by
    obtain ⟨k, hk⟩ := hqodd
    refine ⟨k + 1, ?_⟩
    simp only [pathLength, hWlen]; omega
  have h21 := completeEdge_or_leap_or_short_antipath Gᶜ hG.compl T hTanti W u v
    ⟨hW, hWhead, hWlastopt⟩ hWout hWodd huT hvT
  have hleap : 5 ≤ pathLength W ∧ ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath Gᶜ W a b := by
    rcases h21 with hedge | hleap | hshort
    · obtain ⟨a, haW, b, hbW, hab, haT, hbT⟩ := hedge
      rcases hcomplete_unique a haW haT with rfl | rfl <;>
        rcases hcomplete_unique b hbW hbT with rfl | rfl
      · exact False.elim ((Gᶜ).irrefl hab)
      · exact False.elim (huv hab)
      · exact False.elim (huv hab.symm)
      · exact False.elim ((Gᶜ).irrefl hab)
    · exact hleap
    · have : pathLength W = q.length + 2 := by simp only [pathLength, hWlen]; omega
      omega
  obtain ⟨-, a, haT, b, hbT, hleap⟩ := hleap
  have hleap' := hleap
  obtain ⟨-, -, habne, habnc, -, hbadj⟩ := hleap
  obtain ⟨ia, hia, hsia, hiaeq⟩ := mem_drop_index haT
  obtain ⟨ib, hib, hsib, hibeq⟩ := mem_drop_index hbT
  have hbps_ne : b ≠ p[s - 1]'(by omega) := fun he =>
    hWout _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true]) (he ▸ hbT)
  have hbps_nc : ¬ Gᶜ.Adj b (p[s - 1]'(by omega)) := fun hadj => by
    rw [← hW1] at hadj
    rcases (hbadj 1 (by omega)).mp hadj with h | h | h <;> omega
  have hbps : G.Adj b (p[s - 1]'(by omega)) := adj_of_not_compl_adj hbps_ne hbps_nc
  have hib_eq : ib = s := by
    rw [← hibeq] at hbps
    rcases (path_adj_iff hp hib (by omega)).mp hbps with h | h <;> omega
  subst ib
  have habG : G.Adj a b := adj_of_not_compl_adj habne habnc
  have hia_eq : ia = s + 1 := by
    rw [← hiaeq, ← hibeq] at habG
    rcases (path_adj_iff hp hia hib).mp habG with h | h <;> omega
  subst ia
  exact hiaeq.symm ▸ hibeq.symm ▸ hleap'

/-- Once the four anchor vertices `p[s - 3], p[s - 2], p[s], p[s + 1]` are identified on the left
complement path and leap, the nonedges between `(p.drop (s - 3)).take 5` and `q` are the three
named pairs. -/
private theorem nonedge_pattern_of_left_leap {G : SimpleGraph V} {p q : List V} {s : ℕ}
    (hp : IsPathList G p) (hs3 : 3 ≤ s) (hs2 : s ≤ p.length - 2) (hq3 : 3 ≤ q.length)
    (hqnd : q.Nodup)
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y)
    {u v : V} (hiueq : p[s - 3]'(by omega) = u) (hiveq : p[s - 2]'(by omega) = v)
    (hW : IsPathList Gᶜ (u :: ((p[s - 1]'(by omega) :: q) ++ [v])))
    (hleap : IsLeapForPath Gᶜ (u :: ((p[s - 1]'(by omega) :: q) ++ [v]))
      (p[s + 1]'(by omega)) (p[s]'(by omega))) :
    ∀ x ∈ (p.drop (s - 3)).take 5, ∀ y ∈ q,
      (¬ G.Adj x y ↔
        (x = p[s - 2]'(by omega) ∧ y = q[q.length - 1]'(by omega)) ∨
          (x = p[s - 1]'(by omega) ∧ y = q[0]'(by omega)) ∨
          (x = p[s]'(by omega) ∧ y = q[q.length - 1]'(by omega))) := by
  let W : List V := u :: ((p[s - 1]'(by omega) :: q) ++ [v])
  have hW' : IsPathList Gᶜ W := hW
  have hleap' : IsLeapForPath Gᶜ W (p[s + 1]'(by omega)) (p[s]'(by omega)) := hleap
  have hWlen : W.length = q.length + 3 := by
    simp only [W, List.length_cons, List.length_append, List.length_nil]
  have hW0 : W[0]'(by omega) = u := rfl
  have hW1 : W[1]'(by omega) = p[s - 1]'(by omega) := rfl
  have hWlast : W[q.length + 2]'(by omega) = v := get_last_in_left_path u _ v q
  have hWq : ∀ (j : ℕ) (hj : j < q.length), W[j + 2]'(by omega) = q[j]'hj :=
    fun j hj => get_q_in_left_path u _ v q hj
  obtain ⟨hWout, -, -, -⟩ :=
    left_path_vs_suffix hp hs3 (by omega) hqleft hqright hiueq hiveq
  obtain ⟨-, -, -, -, haadj, hbadj⟩ := hleap'
  have hindex_pattern : ∀ (k : ℕ) (hk : k < p.length), s - 3 ≤ k → k ≤ s + 1 →
      ∀ (j : ℕ) (hj : j < q.length),
        (¬ G.Adj (p[k]'hk) (q[j]'hj) ↔
          (k = s - 2 ∧ j = q.length - 1) ∨ (k = s - 1 ∧ j = 0) ∨
            (k = s ∧ j = q.length - 1)) := by
    intro k hk hkl hku j hj
    have hjW : j + 2 < W.length := by omega
    have hqyW : q[j]'hj ∈ W := by rw [← hWq j hj]; exact List.getElem_mem hjW
    have hpxqy_ne : p[k]'hk ≠ q[j]'hj := by
      by_cases hkt : s ≤ k
      · exact fun he => hWout _ hqyW (he ▸ mem_drop_of_index hk hkt)
      · rcases (by omega : k = s - 3 ∨ k = s - 2 ∨ k = s - 1) with rfl | rfl | rfl
        · exact fun he => path_ne_of_ne_index hW' (i := 0) (j := j + 2) (by omega) hjW (by omega)
            (by simpa only [hW0, hWq j hj, hiueq] using he)
        · exact fun he => path_ne_of_ne_index hW' (i := q.length + 2) (j := j + 2)
            (by omega) hjW (by omega) (by simpa only [hWlast, hWq j hj, hiveq] using he)
        · exact fun he => path_ne_of_ne_index hW' (i := 1) (j := j + 2) (by omega) hjW (by omega)
            (by simpa only [hW1, hWq j hj] using he)
    have hnonedge : ¬ G.Adj (p[k]'hk) (q[j]'hj) ↔ Gᶜ.Adj (p[k]'hk) (q[j]'hj) :=
      ⟨fun hn => (G.compl_adj _ _).2 ⟨hpxqy_ne, hn⟩, fun hc => ((G.compl_adj _ _).1 hc).2⟩
    rcases (by omega : k = s - 3 ∨ k = s - 2 ∨ k = s - 1 ∨ k = s ∨ k = s + 1) with
      rfl | rfl | rfl | hk0 | rfl
    · rw [hnonedge]
      have hpath : Gᶜ.Adj (p[s - 3]'(by omega)) (q[j]'hj) ↔
          (0 + 1 = j + 2 ∨ j + 2 + 1 = 0) := by
        simpa only [hW0, hWq j hj, hiueq] using
          path_adj_iff hW' (i := 0) (j := j + 2) (by omega) hjW
      rw [hpath]; omega
    · rw [hnonedge]
      have hpath : Gᶜ.Adj (p[s - 2]'(by omega)) (q[j]'hj) ↔
          (q.length + 2 + 1 = j + 2 ∨ j + 2 + 1 = q.length + 2) := by
        simpa only [hWlast, hWq j hj, hiveq] using
          path_adj_iff hW' (i := q.length + 2) (j := j + 2) (by omega) hjW
      rw [hpath]; omega
    · rw [hnonedge]
      have hpath : Gᶜ.Adj (p[s - 1]'(by omega)) (q[j]'hj) ↔
          (1 + 1 = j + 2 ∨ j + 2 + 1 = 1) := by
        simpa only [hW1, hWq j hj] using path_adj_iff hW' (i := 1) (j := j + 2) (by omega) hjW
      rw [hpath]; omega
    · subst k
      rw [hnonedge]
      have hadj : Gᶜ.Adj (p[s]'(by omega)) (q[j]'hj) ↔
          (j + 2 = 0 ∨ j + 2 = W.length - 2 ∨ j + 2 = W.length - 1) := by
        simpa only [hWq j hj] using hbadj (j + 2) hjW
      rw [hadj, hWlen]; omega
    · rw [hnonedge]
      have hadj : Gᶜ.Adj (p[s + 1]'(by omega)) (q[j]'hj) ↔
          (j + 2 = 0 ∨ j + 2 = 1 ∨ j + 2 = W.length - 1) := by
        simpa only [hWq j hj] using haadj (j + 2) hjW
      rw [hadj, hWlen]; omega
  intro x hx y hy
  have h5 : s + 1 - (s - 3) + 1 = 5 := by omega
  have hx' : x ∈ (p.drop (s - 3)).take (s + 1 - (s - 3) + 1) := by rwa [h5]
  obtain ⟨k, hk, hkl, hku, hkx⟩ :=
    (mem_slice_iff p (i := s - 3) (j := s + 1) (by omega) (by omega)).mp hx'
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
  rw [← hkx, ← hjy, hindex_pattern k hk hkl hku j hj]
  simp only [hp.nodup.getElem_inj_iff, hqnd.getElem_inj_iff]

/-- In the left case, `s ≥ 3`, and the only nonedges between the five vertices of `p` from `p[s -
3]` on and the vertices of `q` are `p[s - 2]` with the last vertex of `q`, `p[s - 1]` with the first
vertex of `q`, and `p[s]` with the last vertex of `q`. -/
theorem leap_left_nonedges [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (m n s : ℕ) (p q : List V)
    (hp : IsPathList G p) (hpm : p.length = m)
    (hs1 : 2 ≤ s) (hs2 : s ≤ m - 2)
    (hqn : q.length = n) (hn2 : 2 ≤ n) (hnodd : Odd n)
    (hQ : IsAntipathFrom G (p[s - 1] :: (q ++ [p[s]])) p[s - 1] p[s])
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y)
    (u : V) (hu : u ∈ p.take (s - 1)) (v : V) (hv : v ∈ p.take (s - 1))
    (huv : ¬ Gᶜ.Adj u v)
    (hW : IsPathList Gᶜ (u :: ((p[s - 1] :: q) ++ [v]))) :
    3 ≤ s ∧ ∀ x ∈ (p.drop (s - 3)).take 5, ∀ y ∈ q,
      (¬ G.Adj x y ↔
        (x = p[s - 2] ∧ y = q[n - 1]) ∨ (x = p[s - 1] ∧ y = q[0]) ∨
          (x = p[s] ∧ y = q[n - 1])) := by
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hnodd; omega
  obtain ⟨hs3, hiueq, hiveq⟩ :=
    left_ends_eq_prev_two hp hs1 (by omega) (by omega) hu hv huv hW
  have hleap := exists_leap_right_pair hG hp hs3 (by omega) (by omega) (hqn ▸ hnodd)
    hqleft hqright huv hiueq hiveq hW
  have hqnd : q.Nodup := (List.nodup_append.mp hQ.nodup.tail).1
  refine ⟨hs3, ?_⟩
  subst hqn
  exact nonedge_pattern_of_left_leap hp hs3 (by omega) (by omega) hqnd hqleft hqright
    hiueq hiveq hW hleap

end PaperLib.PerfectGraph
