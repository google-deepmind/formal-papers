/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CyclicHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar

/-!
# Rungs along a cycle form an even hole

Let `(S, N)` be a `J`-strip system in a Berge graph, and let `C` be a cycle of `J` with at least
four vertices. Choose a rung for each edge of `C`. Walking around `C` and following each chosen rung
gives a hole of `G`. Its length is the sum of the lengths of the rungs plus the number of vertices
of `C`. This file shows that this number is even, since a hole in a Berge graph is even.

## Main results

* `even_cycle_sum`: the length of the hole is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Basic properties of the cyclic successor index `(i + 1) % n` for `4 ≤ n`. -/
private theorem cyclic_next_facts {n : ℕ} (hn : 4 ≤ n) :
    (∀ i, (i + 1) % n < n) ∧
    (∀ i < n, (i + 1) % n ≠ i) ∧
    (∀ i j, i < n → j < n → (i + 1) % n = (j + 1) % n → i = j) ∧
    (∀ i < n, ((i + 1) % n + 1) % n ≠ i) := by
  have hform : ∀ i < n, (i + 1) % n = if i + 1 = n then 0 else i + 1 := fun i hi => by
    by_cases hlast : i + 1 = n
    · simp [hlast]
    · rw [ite_eq_right hlast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun i => Nat.mod_lt _ (by omega), fun i hi => ?_,
    fun i j hi hj heq => ?_, fun i hi heq => ?_⟩
  · rw [hform i hi]; split_ifs <;> omega
  · rw [hform i hi, hform j hj] at heq; split_ifs at heq <;> omega
  · have hni : (i + 1) % n < n := Nat.mod_lt _ (by omega)
    rw [hform _ hni, hform i hi] at heq; split_ifs at heq <;> omega

/-- Two distinct rungs around a cycle of length at least four are vertex-disjoint. -/
private theorem cycle_rungs_disjoint {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {C : List U} (hlen : 4 ≤ C.length) (hnd : C.Nodup) {P : List (List V)}
    (hPlen : P.length = C.length)
    (hrungAt : ∀ (i : ℕ) (hi : i < C.length),
      IsUVRung G J S N (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))
        (P[i]'(by rw [hPlen]; exact hi))) :
    ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j →
      ∀ x ∈ P[i]'hi, x ∉ P[j]'hj := by
  obtain ⟨hnext_lt, -, -, hnext_next_ne⟩ := cyclic_next_facts hlen
  intro i j hi hj hij x hx hy
  have hic : i < C.length := hPlen ▸ hi
  have hjc : j < C.length := hPlen ▸ hj
  have he : s(C[i]'hic, C[(i + 1) % C.length]'(hnext_lt i)) ≠
      s(C[j]'hjc, C[(j + 1) % C.length]'(hnext_lt j)) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact hij ((List.Nodup.getElem_inj_iff hnd).mp h.1)
    · have h1 : i = (j + 1) % C.length := (List.Nodup.getElem_inj_iff hnd).mp h.1
      have h2 : (i + 1) % C.length = j := (List.Nodup.getElem_inj_iff hnd).mp h.2
      exact hnext_next_ne i hic (by rw [h2, h1.symm])
  have hxi := rung_subset_strip (hrungAt i hic) x hx
  have hyj := rung_subset_strip (hrungAt j hjc) x hy
  exact (Set.disjoint_left.mp
    (IsJStripSystem.disjoint hSN _ _ _ _ (rung_adj (hrungAt i hic)) (rung_adj (hrungAt j hjc)) he)
        hxi) hyj

/-- Two cyclically consecutive rungs around a cycle of length at least four have an edge between
them precisely at their shared end-clique vertices. -/
private theorem cycle_rungs_consecutive_adj_iff {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {C : List U} (hlen : 4 ≤ C.length) (hnd : C.Nodup) {P : List (List V)}
    (hPlen : P.length = C.length) {s t : ℕ → V}
    (hrungAt : ∀ (i : ℕ) (hi : i < C.length),
      IsUVRung G J S N (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))
        (P[i]'(by rw [hPlen]; exact hi)))
    (hs : ∀ (i : ℕ) (hi : i < C.length), ∀ x ∈ P[i]'(by rw [hPlen]; exact hi),
      x ∈ N (C[i]'hi) ↔ x = s i)
    (ht : ∀ (i : ℕ) (hi : i < C.length), ∀ x ∈ P[i]'(by rw [hPlen]; exact hi),
      x ∈ N (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) ↔ x = t i) :
    ∀ (i : ℕ) (hi : i < P.length) (x : V), x ∈ P[i]'hi →
      ∀ (y : V), y ∈ P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)) →
      (G.Adj x y ↔ x = t i ∧ y = s ((i + 1) % P.length)) := by
  obtain ⟨hnext_lt, -, -, hnext_next_ne⟩ := cyclic_next_facts hlen
  intro i hi x hx y hy
  have hic : i < C.length := hPlen ▸ hi
  have hind : (i + 1) % P.length = (i + 1) % C.length := by rw [hPlen]
  have hni : (i + 1) % C.length < C.length := hnext_lt i
  have hy' : y ∈ P[(i + 1) % C.length]'(by rw [hPlen]; exact hni) := by simpa only [hind] using hy
  rw [hind]
  have hri := hrungAt i hic
  have hrn := hrungAt ((i + 1) % C.length) hni
  have hab : J.Adj (C[i]'hic) (C[(i + 1) % C.length]'hni) := rung_adj hri
  have hbd : J.Adj (C[(i + 1) % C.length]'hni)
      (C[((i + 1) % C.length + 1) % C.length]'(hnext_lt _)) := rung_adj hrn
  have had : C[i]'hic ≠ C[((i + 1) % C.length + 1) % C.length]'(hnext_lt _) := fun heq =>
    hnext_next_ne i hic ((List.Nodup.getElem_inj_iff hnd).mp heq).symm
  have hxSba : x ∈ S (C[(i + 1) % C.length]'hni) (C[i]'hic) := by
    rw [← IsJStripSystem.symm hSN _ _ hab]; exact rung_subset_strip hri x hx
  have hySbd := rung_subset_strip hrn y hy'
  have hxN := ht i hic x hx
  have hyN := hs ((i + 1) % C.length) hni y hy'
  constructor
  · intro hxy
    have hn := mem_N_of_adj hSN hab.symm hbd had hxSba hySbd hxy
    exact ⟨hxN.mp hn.1, hyN.mp hn.2⟩
  · rintro ⟨hxt, hys⟩
    exact stripSystemNuv_complete hSN hab.symm hbd had ⟨hxN.mpr hxt, hxSba⟩ ⟨hyN.mpr hys, hySbd⟩

/-- Two non-consecutive rungs around a cycle of length at least four are anticomplete. -/
private theorem cycle_rungs_nonconsecutive_not_adj {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {C : List U} (hlen : 4 ≤ C.length) (hnd : C.Nodup) {P : List (List V)}
    (hPlen : P.length = C.length)
    (hrungAt : ∀ (i : ℕ) (hi : i < C.length),
      IsUVRung G J S N (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))
        (P[i]'(by rw [hPlen]; exact hi))) :
    ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
      i ≠ j → j ≠ (i + 1) % P.length → i ≠ (j + 1) % P.length →
      ∀ x ∈ P[i]'hi, ∀ y ∈ P[j]'hj, ¬ G.Adj x y := by
  obtain ⟨hnext_lt, hnext_ne, hnext_inj, -⟩ := cyclic_next_facts hlen
  have cne : ∀ (i j : ℕ) (hi : i < C.length) (hj : j < C.length), i ≠ j → C[i]'hi ≠ C[j]'hj :=
    fun _ _ _ _ hij heq => hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
  intro i j hi hj hij hjnext hinext x hx y hy
  have hic : i < C.length := hPlen ▸ hi
  have hjc : j < C.length := hPlen ▸ hj
  have hjni : j ≠ (i + 1) % C.length := hPlen ▸ hjnext
  have hinj : i ≠ (j + 1) % C.length := hPlen ▸ hinext
  have hni := hnext_lt i
  have hnj := hnext_lt j
  have hfour : [C[i]'hic, C[(i + 1) % C.length]'hni, C[j]'hjc,
      C[(j + 1) % C.length]'hnj].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false]
    exact ⟨⟨cne i _ hic hni (hnext_ne i hic).symm, cne i j hic hjc hij, cne i _ hic hnj hinj⟩,
      ⟨cne _ j hni hjc hjni.symm, cne _ _ hni hnj (fun heq => hij (hnext_inj i j hic hjc heq))⟩,
      cne j _ hjc hnj (hnext_ne j hjc).symm⟩
  exact IsJStripSystem.anticomplete hSN _ _ _ _ (rung_adj (hrungAt i hic)) (rung_adj (hrungAt j
      hjc)) hfour
    (rung_subset_strip (hrungAt i hic) x hx) (rung_subset_strip (hrungAt j hjc) y hy)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph, and let `C` be a list of at least four
distinct vertices of `J`. If `R x y` is an `xy`-rung for each cyclically consecutive pair `x, y` of
`C`, then the sum of the lengths of these rungs plus the length of `C` is even. -/
theorem even_cycle_sum {V U : Type*}
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (C : List U) (hlen : 4 ≤ C.length) (hnd : C.Nodup)
    (R : U → U → List V)
    (hR : ∀ p ∈ C.zip (C.rotate 1), IsUVRung G J S N p.1 p.2 (R p.1 p.2)) :
    Even (((C.zip (C.rotate 1)).map (fun p => pathLength (R p.1 p.2))).sum + C.length) := by
  classical
  have hcpos : 0 < C.length := by omega
  let E : List (U × U) := C.zip (C.rotate 1)
  have hElen : E.length = C.length := by simp [E]
  have hEget (i : ℕ) (hi : i < C.length) :
      E[i]'(by omega) = (C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ hcpos)) := by
    simp only [E, List.getElem_zip]
    rw [List.getElem_rotate]
  let P : List (List V) := E.map (fun p => R p.1 p.2)
  have hPlen : P.length = C.length := by simp [P, hElen]
  have hPget (i : ℕ) (hi : i < C.length) :
      P[i]'(by omega) = R (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ hcpos)) := by
    simp only [P, List.getElem_map]
    rw [hEget i hi]
  have hrungAt (i : ℕ) (hi : i < C.length) :
      IsUVRung G J S N (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ hcpos))
        (P[i]'(by omega)) := by
    have hmE : E[i]'(by omega) ∈ E := List.getElem_mem (l := E) (n := i) (by omega)
    have hr := hR (E[i]'(by omega)) (by simpa only [E] using hmE)
    rw [hEget i hi] at hr
    rwa [hPget i hi]
  have hdata : ∀ (i : ℕ) (hi : i < C.length),
      ∃ s t : V, IsPathFrom G (P[i]'(by omega)) s t ∧
        (∀ x ∈ P[i]'(by omega), x ∈ N (C[i]'hi) ↔ x = s) ∧
        (∀ x ∈ P[i]'(by omega), x ∈ N (C[(i + 1) % C.length]'(Nat.mod_lt _ hcpos)) ↔ x = t) :=
    fun i hi => rung_isPath (hrungAt i hi)
  choose s₀ t₀ hdata using hdata
  let s : ℕ → V := fun i => if hi : i < C.length then s₀ i hi else s₀ 0 hcpos
  let t : ℕ → V := fun i => if hi : i < C.length then t₀ i hi else s₀ 0 hcpos
  have hhole : IsHoleList G (P.flatMap id) := by
    refine isHoleList_flatMap_of_cyclic G P s t (by rw [hPlen]; omega)
      (fun i hi => by
        have hic : i < C.length := hPlen ▸ hi
        simpa [s, t, hic] using (hdata i hic).1)
      (cycle_rungs_disjoint hSN hlen hnd hPlen hrungAt)
      (cycle_rungs_consecutive_adj_iff hSN hlen hnd hPlen hrungAt
        (fun i hi x hx => by simpa [s, hi] using (hdata i hi).2.1 x hx)
        (fun i hi x hx => by simpa [t, hi] using (hdata i hi).2.2 x hx))
      (cycle_rungs_nonconsecutive_not_adj hSN hlen hnd hPlen hrungAt) ?_
    rw [List.length_flatMap]
    calc 4 ≤ P.length := by rw [hPlen]; exact hlen
      _ ≤ (P.map List.length).sum := by
        have hle : (P.map List.length).length ≤ (P.map List.length).sum := by
          apply List.length_le_sum_of_one_le (P.map List.length)
          intro n hn
          obtain ⟨Q, hQP, rfl⟩ := List.mem_map.mp hn
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hQP
          have hic : i < C.length := hPlen ▸ hi
          have hpos := path_length_pos (hdata i hic).1.isPathList
          omega
        simpa using hle
  have heven : Even ((P.flatMap id).length) := hG.even_of_isHoleList hhole
  simp only [List.length_flatMap, id_eq] at heven
  have hlengths : (P.map List.length).sum =
      (E.map (fun p => pathLength (R p.1 p.2))).sum + C.length := by
    have hmap : P.map List.length = E.map (fun p => pathLength (R p.1 p.2) + 1) := by
      simp only [P, List.map_map]
      apply List.map_congr_left
      intro p hp
      obtain ⟨_, _, hpath, -, -⟩ := rung_isPath (hR p (by simpa [E] using hp))
      have hpos := path_length_pos hpath.isPathList
      simp only [Function.comp_apply, pathLength]
      omega
    rw [hmap, List.sum_map_add]
    simp [hElen]
  rw [hlengths] at heven
  simpa [E] using heven

end PaperLib.PerfectGraph
