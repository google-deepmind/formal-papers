/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import Mathlib.Tactic.TypeStar

/-!
# An antipath in the complement

Let `x` see only `p₁` on a path and let `S` be a long antipath from `x` to `p₁` whose interior sees
`p_j` or `pₙ`. The theorem on odd paths with complete ends and the attachment parity lemma, both in
the complement, show that `j` is the second index.

## Main results

* `complete_index_eq_one`: the index is the second one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- A vertex lies in `P.drop k` if and only if it is `P[i]` for some `i ≥ k`. -/
theorem mem_drop_iff {P : List V} {k : ℕ} {v : V} :
    v ∈ P.drop k ↔ ∃ i, ∃ hi : i < P.length, k ≤ i ∧ P[i]'hi = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine ⟨k + i, by have hh := hi; simp only [List.length_drop] at hh; omega,
      by omega, ?_⟩
    simp
  · rintro ⟨i, hi, hki, rfl⟩
    have hj : i - k < (P.drop k).length := by rw [List.length_drop]; omega
    have he : (P.drop k)[i - k]'hj = P[i]'hi := by simp [Nat.add_sub_of_le hki]
    exact he ▸ List.getElem_mem hj

/-- Appending `z` to `S` yields an even-length antipath `S ++ [z]` against `P.drop 1`, so `S`
itself has odd length. -/
private theorem odd_pathLength_of_antipath_concat_z [Finite V]
    {G : SimpleGraph V} (hG : InF5 G) {P S : List V} {p₁ pₙ x z : V}
    (hP : IsPathFrom G P p₁ pₙ) (hlen : 4 ≤ P.length) (hxP : x ∉ P) (hzP : z ∉ P)
    (hS : IsAntipathFrom G S x p₁) (hSlong : 4 ≤ S.length)
    (hzS : z ∉ S) (hzcomp : ∀ v ∈ S, v ≠ p₁ → G.Adj z v)
    (hzanti : VertexAnticomplete G z {v | v ∈ P})
    (hSout1 : ∀ v ∈ S, v ∉ P.drop 1)
    (hxanti1 : ∀ v ∈ P.drop 1, ¬ G.Adj x v)
    (hpnDrop1 : pₙ ∈ P.drop 1)
    {j : ℕ} (hj : j < P.length) (hjpos : 0 < j)
    (hint : ∀ v ∈ interior S, G.Adj v (P[j]'hj) ∨ G.Adj v pₙ) :
    Odd (pathLength S) := by
  classical
  have := Fintype.ofFinite V
  have hp₁P := mem_of_head?_eq_some hP.head?_eq
  have hp0 : P[0]'(by omega) = p₁ := getElem_zero_of_head? hP.head?_eq (by omega)
  have hQ : IsAntipathFrom G (S ++ [z]) x z := by
    apply isPathFrom_concat hS
    · exact (SimpleGraph.compl_adj G z p₁).mpr ⟨fun he => hzP (he ▸ hp₁P), hzanti p₁ hp₁P⟩
    · exact hzS
    · intro v hv hne hadj
      exact ((SimpleGraph.compl_adj G z v).mp hadj).2 (hzcomp v hv hne)
  have hzx : G.Adj z x := hzcomp x (mem_of_head?_eq_some hS.head?_eq) (fun he => hxP (he ▸ hp₁P))
  have hQout : ∀ v ∈ S ++ [z], v ∉ P.drop 1 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hSout1 v hv
    · have he : v = z := List.mem_singleton.mp hv
      exact fun hm => hzP (he ▸ List.drop_subset _ _ hm)
  have hQint : ∀ v ∈ interior (S ++ [z]), ∃ a ∈ P.drop 1, G.Adj v a := by
    intro v hv
    have hparts := (mem_interior_iff_of_pathFrom hQ).mp hv
    have hvS : v ∈ S := by
      rcases List.mem_append.mp hparts.1 with hs | hz
      · exact hs
      · exact (hparts.2.2 (List.mem_singleton.mp hz)).elim
    by_cases hvp : v = p₁
    · subst v
      refine ⟨P[1]'(by omega), mem_drop_iff.mpr ⟨1, by omega, le_rfl, rfl⟩, ?_⟩
      simpa only [hp0] using path_adj_succ hP.isPathList (i := 0) (by omega)
    · rcases hint v ((mem_interior_iff_of_pathFrom hS).mpr ⟨hvS, hparts.2.1, hvp⟩) with ha | ha
      · exact ⟨P[j]'hj, mem_drop_iff.mpr ⟨j, hj, by omega, rfl⟩, ha⟩
      · exact ⟨pₙ, hpnDrop1, ha⟩
  have hSeven : Even (pathLength (S ++ [z])) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have hconn1 : ConnectedSet G {v | v ∈ P.drop 1} :=
      connectedSet_setOf_mem_of_isPathList (isPathList_drop hP.isPathList (by omega))
    have hthree := antipath_length_three_of_odd hG hconn1 hQ ho hzx.symm hQout hxanti1
      (fun v hv => hzanti v (List.drop_subset _ _ hv)) hQint
    simp only [pathLength, List.length_append, List.length_singleton] at hthree
    omega
  rw [Nat.even_iff] at hSeven
  rw [Nat.odd_iff]
  simp only [pathLength, List.length_append, List.length_singleton] at *
  omega

/-- Let `G` be in `F₅` and `P` a path from `p₁` to `pₙ` with at least four vertices. Let `x` see
only `p₁` on `P`, let `z` have no neighbour on `P`, and let `S` be an antipath from `x` to `p₁` with
at least four vertices, meeting `P` only in `p₁`, with `z` adjacent to all of `S` except `p₁`. If
every interior vertex of `S` sees `p_j` or `pₙ` for some positive index `j`, then `j = 1`. -/
theorem complete_index_eq_one [Finite V]
    (G : SimpleGraph V) (hG : InF5 G) (P : List V) (p₁ pₙ x z : V)
    (hP : IsPathFrom G P p₁ pₙ) (hlen : 4 ≤ P.length)
    (hxP : x ∉ P) (hzP : z ∉ P)
    (hxonly : ∀ v ∈ P, G.Adj x v → v = p₁)
    (hzanti : VertexAnticomplete G z {v | v ∈ P})
    (S : List V) (hS : IsAntipathFrom G S x p₁) (hSlong : 4 ≤ S.length)
    (hSP : ∀ v ∈ S, v ∈ P → v = p₁)
    (hzS : z ∉ S)
    (hzcomp : ∀ v ∈ S, v ≠ p₁ → G.Adj z v)
    (j : ℕ) (hj : j < P.length) (hjpos : 0 < j)
    (hint : ∀ v ∈ interior S, G.Adj v (P[j]'hj) ∨ G.Adj v pₙ) :
    j = 1 := by
  classical
  have := Fintype.ofFinite V
  have hp₁P := mem_of_head?_eq_some hP.head?_eq
  have hp0 : P[0]'(by omega) = p₁ := getElem_zero_of_head? hP.head?_eq (by omega)
  have hpn : P[P.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hP.getLast?_eq (by omega)
  have hp₁not (k : ℕ) (hk : 0 < k) : p₁ ∉ P.drop k := by
    intro hm
    obtain ⟨i, hi, hki, hi0⟩ := mem_drop_iff.mp hm
    have := hP.nodup.getElem_inj_iff.mp (hi0.trans hp0.symm)
    omega
  have hSout (k : ℕ) (hk : 0 < k) : ∀ v ∈ S, v ∉ P.drop k :=
    fun v hv hm => hp₁not k hk (hSP v hv (List.drop_subset _ _ hm) ▸ hm)
  have hxanti (k : ℕ) (hk : 0 < k) : ∀ v ∈ P.drop k, ¬ G.Adj x v :=
    fun v hv hadj => hp₁not k hk (hxonly v (List.drop_subset _ _ hv) hadj ▸ hv)
  have hpnDrop (k : ℕ) (hk : k < P.length) : pₙ ∈ P.drop k :=
    mem_drop_iff.mpr ⟨P.length - 1, by omega, by omega, hpn⟩
  have hxp₁ : G.Adj x p₁ := by
    have hn := path_ends_not_adj hS.isAntipathList (by omega)
    rw [getElem_zero_of_head? hS.head?_eq (by omega),
      getElem_last_of_getLast? hS.getLast?_eq (by omega)] at hn
    by_contra ha
    exact hn ((SimpleGraph.compl_adj G x p₁).mpr ⟨fun he => hxP (he ▸ hp₁P), ha⟩)
  have hSodd := odd_pathLength_of_antipath_concat_z hG hP hlen hxP hzP hS hSlong hzS hzcomp hzanti
    (hSout 1 (by omega)) (hxanti 1 (by omega)) (hpnDrop 1 (by omega)) hj hjpos hint
  by_contra hjne
  have hjtwo : 2 ≤ j := by omega
  have hp₁anti : ∀ v ∈ P.drop 2, ¬ G.Adj p₁ v := by
    intro v hv ha
    obtain ⟨i, hi, h2i, rfl⟩ := mem_drop_iff.mp hv
    rw [← hp0] at ha
    have := (path_adj_iff hP.isPathList (by omega) hi).mp ha
    omega
  have hint2 : ∀ v ∈ interior S, ∃ a ∈ P.drop 2, G.Adj v a := by
    intro v hv
    rcases hint v hv with ha | ha
    · exact ⟨P[j]'hj, mem_drop_iff.mpr ⟨j, hj, hjtwo, rfl⟩, ha⟩
    · exact ⟨pₙ, hpnDrop 2 (by omega), ha⟩
  have hzI : ∀ v ∈ interior S, G.Adj z v := fun v hv =>
    let hparts := (mem_interior_iff_of_pathFrom hS).mp hv
    hzcomp v hparts.1 hparts.2.2
  have hconn2 : ConnectedSet G {v | v ∈ P.drop 2} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_drop hP.isPathList (by omega))
  obtain ⟨v, hv, ha⟩ | ⟨v, hv, ha⟩ :=
    exists_adj_end_of_odd_antipath hG.isBerge hconn2 (fun hm => hzP (List.drop_subset _ _ hm))
      (fun v hv => hzanti v (List.drop_subset _ _ hv)) hS hSodd hxp₁ (hSout 2 (by omega)) hint2 hzI
  · exact hxanti 2 (by omega) v hv ha
  · exact hp₁anti v hv ha

end PaperLib.PerfectGraph
