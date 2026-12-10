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
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Base cases of the parity form

Let `G` be Berge, let `T` be an anticonnected set, and let `P` be a path disjoint from `T` whose two
ends are `T`-complete. The parity form of the Roussel–Rubio lemma says that the number of
`T`-complete edges of `P` has the same parity as the length of `P`, unless `P` has odd length at
least three and a leap in `T`, or `P` has length three and its two interior vertices are joined by
an odd antipath with interior in `T`. A leap is a pair of nonadjacent vertices `a, b` of `T` such
that `a` sees exactly the first two and the last vertex of `P`, and `b` sees exactly the first and
the last two. This file handles the two base cases, where `T` is empty or `P` has length at most
two. In both cases the parity statement holds outright.

## Main results

* `completeEdge_parity_base`: the base cases

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

/-- An index `i` with known consecutive entries `a` and `b` on a path belongs to the set of
`T`-complete edge indices if and only if both `a` and `b` are `T`-complete. -/
private theorem mem_completeEdgeIndices_iff {V : Type*}
    {G : SimpleGraph V} {T : Set V} {P : List V} (hpath : IsPathList G P)
    {i : ℕ} {a b : V} (ha : P[i]? = some a) (hb : P[i + 1]? = some b) :
    (i + 1 < P.length ∧ ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
        EdgeComplete G T u v) ↔
      (VertexComplete G a T ∧ VertexComplete G b T) := by
  have hi1 : i + 1 < P.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hb
    simp at hb
  have hai : i < P.length := by omega
  constructor
  · rintro ⟨-, u, v, hu, hv, hE⟩
    rw [ha] at hu
    rw [hb] at hv
    obtain rfl : a = u := Option.some_injective _ hu
    obtain rfl : b = v := Option.some_injective _ hv
    exact ⟨hE.2.1, hE.2.2⟩
  · rintro ⟨hA, hB⟩
    refine ⟨hi1, a, b, ha, hb, ?_, hA, hB⟩
    have ea : P[i]'hai = a := by
      rw [List.getElem?_eq_getElem hai] at ha; exact Option.some_injective _ ha
    have eb : P[i + 1]'hi1 = b := by
      rw [List.getElem?_eq_getElem hi1] at hb; exact Option.some_injective _ hb
    rw [← ea, ← eb]
    exact (hpath.adj_iff i (i + 1) hai hi1).mpr (Or.inl rfl)

/-- On a path of length at most two with `T`-complete ends, the number of `T`-complete edges has
the same parity as the path length. -/
private theorem completeEdge_parity_of_short {V : Type*}
    {G : SimpleGraph V} {T : Set V} {P : List V} {r s : V}
    (hP : IsPathFrom G P r s)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hm : pathLength P ≤ 2) :
    ({i : ℕ | i + 1 < P.length ∧ ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
        EdgeComplete G T u v}).ncard % 2 = pathLength P % 2 := by
  classical
  set CEI : Set ℕ :=
    {i | i + 1 < P.length ∧ ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
      EdgeComplete G T u v}
  obtain ⟨hpath, hhead, hlast⟩ := hP
  have hpos : 0 < P.length := path_length_pos hpath
  have hP0 : P[0]? = some r := by rw [← List.head?_eq_getElem?]; exact hhead
  have hPn : P[P.length - 1]? = some s := by rw [← List.getLast?_eq_getElem?]; exact hlast
  have hlen3 : P.length ≤ 3 := by rw [pathLength] at hm; omega
  have hcases : P.length = 1 ∨ P.length = 2 ∨ P.length = 3 := by omega
  rcases hcases with hn | hn | hn
  · have hempty : CEI = ∅ := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hi => by have := hi.1; omega
    have hpl : pathLength P = 0 := by rw [pathLength]; omega
    rw [hempty, Set.ncard_empty, hpl]
  · have hP1 : P[1]? = some s := by
      have he : P.length - 1 = 1 := by omega
      rw [he] at hPn; exact hPn
    have hsingle : CEI = {0} := by
      ext i
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hi; have := hi.1; omega
      · rintro rfl; exact (mem_completeEdgeIndices_iff hpath hP0 hP1).mpr ⟨hr, hs⟩
    have hpl : pathLength P = 1 := by rw [pathLength]; omega
    rw [hsingle, Set.ncard_singleton, hpl]
  · have h1lt : 1 < P.length := by omega
    set z : V := P[1]'h1lt
    have hP1 : P[1]? = some z := List.getElem?_eq_getElem h1lt
    have hP2 : P[2]? = some s := by
      have he : P.length - 1 = 2 := by omega
      rw [he] at hPn; exact hPn
    have hpl : pathLength P = 2 := by rw [pathLength]; omega
    have hzero : (0 : ℕ) ∈ CEI ↔ VertexComplete G z T := by
      rw [show ((0 : ℕ) ∈ CEI) ↔ _ from mem_completeEdgeIndices_iff hpath hP0 hP1]
      exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
    have hone : (1 : ℕ) ∈ CEI ↔ VertexComplete G z T := by
      rw [show ((1 : ℕ) ∈ CEI) ↔ _ from mem_completeEdgeIndices_iff hpath hP1 hP2]
      exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
    by_cases hz : VertexComplete G z T
    · have hpair : CEI = {0, 1} := by
        ext i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hi; have := hi.1; omega
        · rintro (rfl | rfl)
          · exact hzero.mpr hz
          · exact hone.mpr hz
      rw [hpair, Set.ncard_pair (by norm_num : (0 : ℕ) ≠ 1), hpl]
    · have hempty : CEI = ∅ := by
        ext i
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hi
        have hb := hi.1
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hz (hzero.mp hi)
        · exact hz (hone.mp hi)
      rw [hempty, Set.ncard_empty, hpl]

/-- Let `P` be a path from `r` to `s` with `r` and `s` both `T`-complete. If `T` is empty or `P` has
length at most two, then the number of `T`-complete edges of `P` has the same parity as the length
of `P`. -/
theorem completeEdge_parity_base
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (T : Set V) (P : List V) (r s : V)
    (hP : IsPathFrom G P r s)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hbase : T = ∅ ∨ pathLength P ≤ 2) :
    let completeEdgeIndices : Set ℕ :=
      {i | i + 1 < P.length ∧
        ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
          EdgeComplete G T u v}
    completeEdgeIndices.ncard % 2 = pathLength P % 2 := by
  have := Fintype.ofFinite V
  intro CEI
  rcases hbase with rfl | hm
  · have hall : CEI = Set.Iio (P.length - 1) := by
      ext i
      simp only [Set.mem_Iio]
      constructor
      · intro hi; have := hi.1; omega
      · intro hi
        have hi1 : i + 1 < P.length := by omega
        have hai : i < P.length := by omega
        refine (mem_completeEdgeIndices_iff hP.isPathList
          (List.getElem?_eq_getElem hai) (List.getElem?_eq_getElem hi1)).mpr ⟨?_, ?_⟩
        · intro x hx; exact absurd hx (Set.notMem_empty x)
        · intro x hx; exact absurd hx (Set.notMem_empty x)
    rw [hall, Set.ncard_Iio_nat, pathLength]
  · exact completeEdge_parity_of_short hP hr hs hm

end PaperLib.PerfectGraph
