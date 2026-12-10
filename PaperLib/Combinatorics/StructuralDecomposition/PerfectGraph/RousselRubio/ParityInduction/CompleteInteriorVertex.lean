/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A `T`-complete interior vertex

Let `G` be Berge, let `T` be an anticonnected set, and let `P` be a path disjoint from `T` whose two
ends are `T`-complete. The parity form of the Roussel–Rubio lemma says that the number of
`T`-complete edges of `P` has the same parity as the length of `P`, unless `P` has odd length at
least three and a leap in `T`, or `P` has length three and its two interior vertices are joined by
an odd antipath with interior in `T`. A leap is a pair of nonadjacent vertices `a, b` of `T` such
that `a` sees exactly the first two and the last vertex of `P`, and `b` sees exactly the first and
the last two. This file handles the case where some interior vertex `z` of `P` is `T`-complete. Then
`P` splits at `z` into two shorter paths with `T`-complete ends. If the parity form holds for both
halves, and `P` has neither a leap nor the exceptional antipath, then the parities of the halves add
up. The exceptional outcomes for a half would give an odd hole or an odd antihole, which a Berge
graph does not have.

## Main results

* `completeEdge_parity_of_split_at_complete`: the split case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Two contradictions with the Berge property -/

/-- Neither vertex of a leap for a path of length at least four lies on the path. -/
private theorem leap_ends_notMem_path {V : Type*} {G : SimpleGraph V} {Q : List V} {a b : V}
    (hpl : IsPathList G Q) (hn4 : 4 ≤ Q.length)
    (hA : ∀ i (hi : i < Q.length), G.Adj a (Q[i]'hi) ↔ i = 0 ∨ i = 1 ∨ i = Q.length - 1)
    (hB : ∀ i (hi : i < Q.length), G.Adj b (Q[i]'hi) ↔
      i = 0 ∨ i = Q.length - 2 ∨ i = Q.length - 1) :
    a ∉ Q ∧ b ∉ Q := by
  refine ⟨fun hmem => ?_, fun hmem => ?_⟩
  · obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp hmem
    have h0 : G.Adj (Q[k]'hk) (Q[0]'(by omega)) := hka ▸ (hA 0 (by omega)).mpr (Or.inl rfl)
    have h1 : G.Adj (Q[k]'hk) (Q[1]'(by omega)) := hka ▸ (hA 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    have e0 := (path_adj_iff hpl hk (by omega)).mp h0
    have e1 := (path_adj_iff hpl hk (by omega)).mp h1
    omega
  · obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.mp hmem
    have h0 : G.Adj (Q[k]'hk) (Q[0]'(by omega)) := hkb ▸ (hB 0 (by omega)).mpr (Or.inl rfl)
    have h1 : G.Adj (Q[k]'hk) (Q[Q.length - 1]'(by omega)) :=
      hkb ▸ (hB (Q.length - 1) (by omega)).mpr (Or.inr (Or.inr rfl))
    have e0 := (path_adj_iff hpl hk (by omega)).mp h0
    have e1 := (path_adj_iff hpl hk (by omega)).mp h1
    omega

/-- A leap on an odd path `Q` together with a `T`-complete vertex `x ∉ Q ∪ T` that misses the
interior of `Q` forms an odd hole, contradicting `IsBerge`. -/
private theorem leapOddHoleAbsurd {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G) {T : Set V} {Q : List V} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hleap : IsLeapForPath G Q a b)
    (hodd : Odd (pathLength Q)) (h3 : 3 ≤ pathLength Q)
    {x : V} (hxT : VertexComplete G x T) (hxnT : x ∉ T) (hxQ : x ∉ Q)
    (hxmid : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k + 2 ≤ Q.length → ¬ G.Adj x (Q[k]'hk)) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hpl, -, hab, hnab, hA, hB⟩ := hleap
  have hn : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hpl
  have hn4 : 4 ≤ Q.length := by have := Nat.odd_iff.mp hodd; omega
  obtain ⟨haQ, hbQ⟩ := leap_ends_notMem_path hpl hn4 hA hB
  have hj1 : (1 : ℕ) < Q.length - 2 := by omega
  have hj2 : Q.length - 2 < Q.length := by omega
  let mid := (Q.drop 1).take ((Q.length - 2) - 1 + 1)
  have hmidP : IsPathFrom G mid (Q[1]'(by omega)) (Q[Q.length - 2]'hj2) :=
    isPathFrom_slice hpl hj1 hj2
  have hmidlen : mid.length = Q.length - 2 := by
    dsimp only [mid]; rw [length_slice Q (le_of_lt hj1) hj2]; omega
  have hmidmem : ∀ y ∈ mid, ∃ (k : ℕ) (hk : k < Q.length), 1 ≤ k ∧ k ≤ Q.length - 2 ∧ Q[k]'hk = y :=
    fun y hy => (mem_slice_iff Q (le_of_lt hj1) hj2).mp hy
  have hadja : G.Adj a (Q[1]'(by omega)) := (hA 1 (by omega)).mpr (Or.inr (Or.inl rfl))
  have hadjb : G.Adj b (Q[Q.length - 2]'hj2) := (hB (Q.length - 2) hj2).mpr (Or.inr (Or.inl rfl))
  have hamid : a ∉ mid := fun hy => by
    obtain ⟨k, hk, -, -, hkq⟩ := hmidmem a hy; exact haQ (hkq ▸ List.getElem_mem hk)
  have hbmid : b ∉ mid := fun hy => by
    obtain ⟨k, hk, -, -, hkq⟩ := hmidmem b hy; exact hbQ (hkq ▸ List.getElem_mem hk)
  have hothera : ∀ y ∈ mid, y ≠ (Q[1]'(by omega)) → ¬ G.Adj a y := fun y hy hyne hadj => by
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hmidmem y hy
    have hcase := (hA k hk).mp hadj
    have hkne : k ≠ 1 := fun h => hyne (by subst h; rfl)
    omega
  have hotherb : ∀ y ∈ mid, y ≠ (Q[Q.length - 2]'hj2) → ¬ G.Adj b y := fun y hy hyne hadj => by
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hmidmem y hy
    have hcase := (hB k hk).mp hadj
    have hkne : k ≠ Q.length - 2 := fun h => hyne (by subst h; rfl)
    omega
  have hW : IsPathFrom G (a :: (mid ++ [b])) a b :=
    isPathFrom_cons_concat hmidP hadja hadjb hnab hab hamid hbmid hothera hotherb
  have hWlen : (a :: (mid ++ [b])).length = Q.length := by rw [length_cons_append_singleton]; omega
  have hxW : x ∉ (a :: (mid ++ [b])) := fun hmem => by
    rcases mem_cons_append_singleton.mp hmem with h | h | h
    · exact hxnT (h ▸ ha)
    · obtain ⟨k, hk, -, -, hkq⟩ := hmidmem x h; exact hxQ (hkq ▸ List.getElem_mem hk)
    · exact hxnT (h ▸ hb)
  have hint : ∀ y ∈ interior (a :: (mid ++ [b])), ¬ G.Adj x y := by
    intro y hy
    have hy' : y ∈ mid := by simpa [interior] using hy
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := hmidmem y hy'
    exact hxmid k hk hk1 (by omega)
  have heven := even_of_path_closed_by_vertex hG hW (by omega) hxW (hxT a ha) (hxT b hb) hint
  rw [hWlen, Nat.even_iff] at heven
  have := Nat.odd_iff.mp hodd
  omega

/-- An odd antipath between adjacent vertices `c, d` with interior in `T`, closed by a `T`-complete
vertex `x ∉ T` missing `c` and `d`, forms an odd antihole, contradicting `IsBerge`. -/
private theorem antipathOddAntiholeAbsurd {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G) {T : Set V} {Q : List V} {c d : V}
    (hcd : G.Adj c d) (hQ : IsAntipathFrom G Q c d) (hodd : Odd (pathLength Q))
    (hQT : ∀ w ∈ interior Q, w ∈ T)
    {x : V} (hxT : VertexComplete G x T) (hxnT : x ∉ T)
    (hxc : x ≠ c) (hxd : x ≠ d) (hnc : ¬ G.Adj x c) (hnd : ¬ G.Adj x d) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQ.isAntipathList
  have hodd' : pathLength Q % 2 = 1 := Nat.odd_iff.mp hodd
  have hne1 : pathLength Q ≠ 1 := fun h =>
    ((G.compl_adj c d).mp (isPathFrom_ends_adj_of_length_one hQ h)).2 hcd
  have hxQ : x ∉ Q := fun hmem =>
    hxnT (hQT x ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hmem, hxc, hxd⟩))
  have heven := even_length_of_antipath_closed_by_vertex hG hQ (by omega) hxQ
    hxc hxd hnc hnd (fun y hy => hxT y (hQT y hy))
  rw [Nat.even_iff] at heven
  omega

/-- The prefix `P.take (j + 1)` has neither a leap nor a length-three odd antipath in `T`, since
the opposite endpoint `s` is `T`-complete and misses the prefix's interior. -/
private theorem no_leap_or_antipath_take {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G) {T : Set V} {P : List V} {r s z : V}
    (hP : IsPathFrom G P r s) (hPT : ∀ w ∈ P, w ∉ T) (hs : VertexComplete G s T)
    {j : ℕ} (hjpos : 0 < j) (hjlt : j < pathLength P) (hz : P[j]? = some z) :
    ¬ (Odd (pathLength (P.take (j + 1))) ∧ 3 ≤ pathLength (P.take (j + 1)) ∧
        ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G (P.take (j + 1)) a b) ∧
    ¬ (pathLength (P.take (j + 1)) = 3 ∧
        ∃ c d : V, interior (P.take (j + 1)) = [c, d] ∧
          ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
            ∀ w ∈ interior Q, w ∈ T) := by
  have := Fintype.ofFinite V
  classical
  have hpos : 0 < P.length := path_length_pos hP.isPathList
  have hlenP : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hjP : j < P.length := by omega
  have hrE : P[0]'hpos = r := getElem_zero_of_head? hP.head?_eq hpos
  have hsE : P[P.length - 1]'(by omega) = s := getElem_last_of_getLast? hP.getLast?_eq hpos
  have hzE : P[j]'hjP = z := Option.some_injective _ (by rwa [List.getElem?_eq_getElem hjP] at hz)
  have hsT : s ∉ T := hPT s (mem_of_getLast?_eq_some hP.getLast?_eq)
  have hPLlen : (P.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
  have hPL : IsPathFrom G (P.take (j + 1)) r z := by
    refine ⟨isPathList_take hP.isPathList (by omega), ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega), ← List.head?_eq_getElem?]
      exact hP.head?_eq
    · rw [List.getLast?_eq_getElem?, hPLlen]; simp only [Nat.add_sub_cancel]
      rw [List.getElem?_take_of_lt (by omega)]; exact hz
  have hmemL : ∀ y : V, y ∈ P.take (j + 1) →
      ∃ (k : ℕ) (hk : k < P.length), k ≤ j ∧ P[k]'hk = y := by
    intro y hy
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
    refine ⟨k, by omega, by omega, by rw [← hky, List.getElem_take]⟩
  constructor
  · rintro ⟨hoddL, h3L, a, ha, b, hb, hleap⟩
    refine leapOddHoleAbsurd hG ha hb hleap hoddL h3L hs hsT ?_ ?_
    · intro hmem
      obtain ⟨k, hk, hkj, hkq⟩ := hmemL s hmem
      have := hP.nodup.getElem_inj_iff.mp (hkq.trans hsE.symm); omega
    · intro k hk hk1 hk2 hadj
      have hkP : k < P.length := by omega
      have heq : (P.take (j + 1))[k]'hk = P[k]'hkP := List.getElem_take
      rw [heq, ← hsE] at hadj
      have := (path_adj_iff hP.isPathList (by omega) hkP).mp hadj; omega
  · rintro ⟨h3L, c, d, hIeq, Q, hQ, hQodd, hQT⟩
    have hj3 : j = 3 := by simp only [pathLength, hPLlen] at h3L; omega
    have hIndup : (interior (P.take (j + 1))).Nodup :=
      List.Nodup.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _)) hPL.nodup
    have hcdne : c ≠ d := by rw [hIeq] at hIndup; simpa using hIndup
    have hcI : c ∈ interior (P.take (j + 1)) := by rw [hIeq]; simp
    have hdI : d ∈ interior (P.take (j + 1)) := by rw [hIeq]; simp
    have hcmem := (mem_interior_iff_of_pathFrom hPL).mp hcI
    have hdmem := (mem_interior_iff_of_pathFrom hPL).mp hdI
    obtain ⟨kc, hkc, hkcj, hkcq⟩ := hmemL c hcmem.1
    obtain ⟨kd, hkd, hkdj, hkdq⟩ := hmemL d hdmem.1
    have hkc0 : kc ≠ 0 := fun h => hcmem.2.1 (by subst h; exact hkcq.symm.trans hrE)
    have hkcJ : kc ≠ j := fun h => hcmem.2.2 (by subst h; exact hkcq.symm.trans hzE)
    have hkd0 : kd ≠ 0 := fun h => hdmem.2.1 (by subst h; exact hkdq.symm.trans hrE)
    have hkdJ : kd ≠ j := fun h => hdmem.2.2 (by subst h; exact hkdq.symm.trans hzE)
    have hkne : kc ≠ kd := fun h => hcdne (by subst h; exact hkcq.symm.trans hkdq)
    have hcdadj : G.Adj c d := by
      rw [← hkcq, ← hkdq]; exact (path_adj_iff hP.isPathList hkc hkd).mpr (by omega)
    have hsc : s ≠ c := fun h => by
      have := hP.nodup.getElem_inj_iff.mp (hsE.trans (h.trans hkcq.symm)); omega
    have hsd : s ≠ d := fun h => by
      have := hP.nodup.getElem_inj_iff.mp (hsE.trans (h.trans hkdq.symm)); omega
    have hnsc : ¬ G.Adj s c := fun hadj => by
      rw [← hkcq, ← hsE] at hadj; have := (path_adj_iff hP.isPathList (by omega) hkc).mp hadj; omega
    have hnsd : ¬ G.Adj s d := fun hadj => by
      rw [← hkdq, ← hsE] at hadj; have := (path_adj_iff hP.isPathList (by omega) hkd).mp hadj; omega
    exact antipathOddAntiholeAbsurd hG hcdadj hQ hQodd hQT hs hsT hsc hsd hnsc hnsd

/-- The suffix `P.drop j` has neither a leap nor a length-three odd antipath in `T`, since the
opposite endpoint `r` is `T`-complete and misses the suffix's interior. -/
private theorem no_leap_or_antipath_drop {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G) {T : Set V} {P : List V} {r s z : V}
    (hP : IsPathFrom G P r s) (hPT : ∀ w ∈ P, w ∉ T) (hr : VertexComplete G r T)
    {j : ℕ} (hjpos : 0 < j) (hjlt : j < pathLength P) (hz : P[j]? = some z) :
    ¬ (Odd (pathLength (P.drop j)) ∧ 3 ≤ pathLength (P.drop j) ∧
        ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G (P.drop j) a b) ∧
    ¬ (pathLength (P.drop j) = 3 ∧
        ∃ c d : V, interior (P.drop j) = [c, d] ∧
          ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
            ∀ w ∈ interior Q, w ∈ T) := by
  have := Fintype.ofFinite V
  classical
  have hpos : 0 < P.length := path_length_pos hP.isPathList
  have hlenP : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hjP : j < P.length := by omega
  have hrE : P[0]'hpos = r := getElem_zero_of_head? hP.head?_eq hpos
  have hsE : P[P.length - 1]'(by omega) = s := getElem_last_of_getLast? hP.getLast?_eq hpos
  have hzE : P[j]'hjP = z := Option.some_injective _ (by rwa [List.getElem?_eq_getElem hjP] at hz)
  have hrT : r ∉ T := hPT r (mem_of_head?_eq_some hP.head?_eq)
  have hPRlen : (P.drop j).length = P.length - j := List.length_drop
  have hPR : IsPathFrom G (P.drop j) z s := by
    refine ⟨isPathList_drop hP.isPathList (by omega), ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_drop]; simpa using hz
    · have hidx : j + (P.length - j - 1) = P.length - 1 := by omega
      rw [List.getLast?_eq_getElem?, hPRlen, List.getElem?_drop, hidx, ← List.getLast?_eq_getElem?]
      exact hP.getLast?_eq
  have hmemR : ∀ y : V, y ∈ P.drop j → ∃ (k : ℕ) (hk : k < P.length), j ≤ k ∧ P[k]'hk = y := by
    intro y hy
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
    refine ⟨j + k, by omega, by omega, by rw [← hky, List.getElem_drop]⟩
  constructor
  · rintro ⟨hoddR, h3R, a, ha, b, hb, hleap⟩
    refine leapOddHoleAbsurd hG ha hb hleap hoddR h3R hr hrT ?_ ?_
    · intro hmem
      obtain ⟨k, hk, hkj, hkq⟩ := hmemR r hmem
      have := hP.nodup.getElem_inj_iff.mp (hkq.trans hrE.symm); omega
    · intro k hk hk1 hk2 hadj
      have hkP : j + k < P.length := by omega
      have heq : (P.drop j)[k]'hk = P[j + k]'hkP := List.getElem_drop
      rw [heq, ← hrE] at hadj
      have := (path_adj_iff hP.isPathList hpos hkP).mp hadj; omega
  · rintro ⟨h3R, c, d, hIeq, Q, hQ, hQodd, hQT⟩
    have hlenEq : pathLength P = j + 3 := by simp only [pathLength, hPRlen] at h3R; omega
    have hIndup : (interior (P.drop j)).Nodup :=
      List.Nodup.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _)) hPR.nodup
    have hcdne : c ≠ d := by rw [hIeq] at hIndup; simpa using hIndup
    have hcI : c ∈ interior (P.drop j) := by rw [hIeq]; simp
    have hdI : d ∈ interior (P.drop j) := by rw [hIeq]; simp
    have hcmem := (mem_interior_iff_of_pathFrom hPR).mp hcI
    have hdmem := (mem_interior_iff_of_pathFrom hPR).mp hdI
    obtain ⟨kc, hkc, hkcj, hkcq⟩ := hmemR c hcmem.1
    obtain ⟨kd, hkd, hkdj, hkdq⟩ := hmemR d hdmem.1
    have hkcJ : kc ≠ j := fun h => hcmem.2.1 (by subst h; exact hkcq.symm.trans hzE)
    have hkcL : kc ≠ P.length - 1 := fun h => hcmem.2.2 (by subst h; exact hkcq.symm.trans hsE)
    have hkdJ : kd ≠ j := fun h => hdmem.2.1 (by subst h; exact hkdq.symm.trans hzE)
    have hkdL : kd ≠ P.length - 1 := fun h => hdmem.2.2 (by subst h; exact hkdq.symm.trans hsE)
    have hkne : kc ≠ kd := fun h => hcdne (by subst h; exact hkcq.symm.trans hkdq)
    have hcdadj : G.Adj c d := by
      rw [← hkcq, ← hkdq]; exact (path_adj_iff hP.isPathList hkc hkd).mpr (by omega)
    have hrc : r ≠ c := fun h => by
      have := hP.nodup.getElem_inj_iff.mp (hrE.trans (h.trans hkcq.symm)); omega
    have hrd : r ≠ d := fun h => by
      have := hP.nodup.getElem_inj_iff.mp (hrE.trans (h.trans hkdq.symm)); omega
    have hnrc : ¬ G.Adj r c := fun hadj => by
      rw [← hkcq, ← hrE] at hadj; have := (path_adj_iff hP.isPathList hpos hkc).mp hadj; omega
    have hnrd : ¬ G.Adj r d := fun hadj => by
      rw [← hkdq, ← hrE] at hadj; have := (path_adj_iff hP.isPathList hpos hkd).mp hadj; omega
    exact antipathOddAntiholeAbsurd hG hcdadj hQ hQodd hQT hr hrT hrc hrd hnrc hnrd

/-- Splitting `P` at index `j < P.length` partitions its `T`-complete edge indices into those of
`P.take (j + 1)` and those of `P.drop j`. -/
private theorem ncard_completeEdge_indices_split {V : Type*} (G : SimpleGraph V) (T : Set V)
    (P : List V) {j : ℕ} (hj : j < P.length) :
    ({i : ℕ | i + 1 < P.length ∧
        ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧ EdgeComplete G T u v} : Set ℕ).ncard =
      ({i : ℕ | i + 1 < (P.take (j + 1)).length ∧
        ∃ u v : V, (P.take (j + 1))[i]? = some u ∧ (P.take (j + 1))[i + 1]? = some v ∧
          EdgeComplete G T u v} : Set ℕ).ncard +
      ({i : ℕ | i + 1 < (P.drop j).length ∧
        ∃ u v : V, (P.drop j)[i]? = some u ∧ (P.drop j)[i + 1]? = some v ∧
          EdgeComplete G T u v} : Set ℕ).ncard := by
  have hPLlen : (P.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
  have hPRlen : (P.drop j).length = P.length - j := List.length_drop
  let L : Set ℕ := {i : ℕ | i < j ∧
    ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧ EdgeComplete G T u v}
  let R : Set ℕ := {i : ℕ | j + i + 1 < P.length ∧
    ∃ u v : V, P[j + i]? = some u ∧ P[j + i + 1]? = some v ∧ EdgeComplete G T u v}
  have hLset : ({i : ℕ | i + 1 < (P.take (j + 1)).length ∧
      ∃ u v : V, (P.take (j + 1))[i]? = some u ∧ (P.take (j + 1))[i + 1]? = some v ∧
        EdgeComplete G T u v} : Set ℕ) = L := by
    ext i; simp only [Set.mem_ofPred_eq, hPLlen, L]
    constructor
    · rintro ⟨hi, u, v, hu, hv, hE⟩
      rw [List.getElem?_take_of_lt (by omega)] at hu; rw [List.getElem?_take_of_lt (by omega)] at hv
      exact ⟨by omega, u, v, hu, hv, hE⟩
    · rintro ⟨hi, u, v, hu, hv, hE⟩
      exact ⟨by omega, u, v, by rw [List.getElem?_take_of_lt (by omega)]; exact hu,
        by rw [List.getElem?_take_of_lt (by omega)]; exact hv, hE⟩
  have hRset : ({i : ℕ | i + 1 < (P.drop j).length ∧
      ∃ u v : V, (P.drop j)[i]? = some u ∧ (P.drop j)[i + 1]? = some v ∧
        EdgeComplete G T u v} : Set ℕ) = R := by
    ext i; simp only [Set.mem_ofPred_eq, hPRlen, List.getElem?_drop, ← Nat.add_assoc, R]
    exact ⟨fun ⟨hi, h⟩ => ⟨by omega, h⟩, fun ⟨hi, h⟩ => ⟨by omega, h⟩⟩
  have hUnion : ({i : ℕ | i + 1 < P.length ∧
      ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧ EdgeComplete G T u v} : Set ℕ) =
      L ∪ (fun i => j + i) '' R := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, L, R]
    constructor
    · rintro ⟨hi, hE⟩
      by_cases hij : i < j
      · exact Or.inl ⟨hij, hE⟩
      · refine Or.inr ⟨i - j, ?_, by omega⟩
        have hsum : j + (i - j) = i := by omega
        rw [hsum]; exact ⟨hi, hE⟩
    · rintro (⟨hij, hE⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨by omega, hE⟩
      · exact hk
  have hdisj : Disjoint L ((fun i => j + i) '' R) :=
    Set.disjoint_left.mpr fun i hi ⟨k, _, hki⟩ => by
      dsimp only at hki
      have : i < j := hi.1; omega
  have hfin1 : L.Finite := Set.Finite.subset (Set.finite_Iio j) (fun _ hi => hi.1)
  have hfin2 : ((fun i => j + i) '' R).Finite :=
    Set.Finite.image _ (Set.Finite.subset (Set.finite_Iio P.length) (fun _ hi => by
      have := hi.1; simp only [Set.mem_Iio]; omega))
  rw [hLset, hRset, hUnion, Set.ncard_union_eq hdisj hfin1 hfin2,
    Set.ncard_image_of_injective _ (add_right_injective j)]

/-- Let `G` be Berge, and `P` a path from `r` to `s` disjoint from `T` with `r,
s` both `T`-complete. Let `z = P[j]` be an
interior vertex. If the parity form holds for `P.take (j + 1)` and for
`P.drop j`, then the number of `T`-complete edges of `P` has the same parity as the length of `P`.
-/
theorem completeEdge_parity_of_split_at_complete
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (T : Set V)
    (P : List V) (r s : V)
    (hP : IsPathFrom G P r s) (hPT : ∀ w ∈ P, w ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (j : ℕ) (hjpos : 0 < j) (hjlt : j < pathLength P)
    (z : V) (hz : P[j]? = some z)
    (hLeft :
      (({i : ℕ | i + 1 < (P.take (j + 1)).length ∧
          ∃ u v : V, (P.take (j + 1))[i]? = some u ∧
            (P.take (j + 1))[i + 1]? = some v ∧
              EdgeComplete G T u v} : Set ℕ).ncard % 2 =
          pathLength (P.take (j + 1)) % 2) ∨
        (Odd (pathLength (P.take (j + 1))) ∧
          3 ≤ pathLength (P.take (j + 1)) ∧
          ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G (P.take (j + 1)) a b) ∨
        (pathLength (P.take (j + 1)) = 3 ∧
          ∃ c d : V, interior (P.take (j + 1)) = [c, d] ∧
            ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
              ∀ w ∈ interior Q, w ∈ T))
    (hRight :
      (({i : ℕ | i + 1 < (P.drop j).length ∧
          ∃ u v : V, (P.drop j)[i]? = some u ∧
            (P.drop j)[i + 1]? = some v ∧
              EdgeComplete G T u v} : Set ℕ).ncard % 2 =
          pathLength (P.drop j) % 2) ∨
        (Odd (pathLength (P.drop j)) ∧ 3 ≤ pathLength (P.drop j) ∧
          ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G (P.drop j) a b) ∨
        (pathLength (P.drop j) = 3 ∧
          ∃ c d : V, interior (P.drop j) = [c, d] ∧
            ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
              ∀ w ∈ interior Q, w ∈ T)) :
    (({i : ℕ | i + 1 < P.length ∧
        ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
          EdgeComplete G T u v} : Set ℕ).ncard % 2 = pathLength P % 2) := by
  have hlenP : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  obtain ⟨hLeftNoLeap, hLeftNoAnti⟩ := no_leap_or_antipath_take hG hP hPT hs hjpos hjlt hz
  obtain ⟨hRightNoLeap, hRightNoAnti⟩ := no_leap_or_antipath_drop hG hP hPT hr hjpos hjlt hz
  have hLpar := hLeft.elim id fun h => h.elim (absurd · hLeftNoLeap) (absurd · hLeftNoAnti)
  have hRpar := hRight.elim id fun h => h.elim (absurd · hRightNoLeap) (absurd · hRightNoAnti)
  have hPLpl : pathLength (P.take (j + 1)) = j := by
    simp only [pathLength, List.length_take]; omega
  have hPRpl : pathLength (P.drop j) = pathLength P - j := by
    simp only [pathLength, List.length_drop]; omega
  rw [hPLpl] at hLpar
  rw [hPRpl] at hRpar
  rw [ncard_completeEdge_indices_split G T P (j := j) (by omega)]
  omega

end PaperLib.PerfectGraph
