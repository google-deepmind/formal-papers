/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Segment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteRuns
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar

/-!
# Wheel parity as a function

Let `(C, Y)` be a wheel. Two rim vertices have the same wheel parity if a path of `C` between them
has an even number of `Y`-complete edges. This file shows that wheel parity comes from a function
`π` with values `0` and `1`. It also shows that a rim edge whose first end is not `Y`-complete joins
vertices of the same parity, that the ends of a `Y`-complete edge have opposite parity, and that an
odd wheel has two rim vertices of opposite parity, neither `Y`-complete.

## Main results

* `exists_parity_function`: the parity function
* `exists_two_nonComplete_opposite`: two noncomplete vertices of opposite parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-! ### Reading positions off the list -/

/-- The rim vertex at position `i < |C|` is marked as `Y`-complete exactly when it is `Y`-complete.
-/
theorem cycVert_iff_vertexComplete {i : ℕ} (hi : i < C.length) :
    CycVert G Y C i ↔ VertexComplete G (C[i]'hi) Y := by
  constructor
  · rintro ⟨u, hu, huY⟩
    rw [Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi] at hu
    rw [Option.some_injective _ hu]
    exact huY
  · intro h
    refine ⟨C[i]'hi, ?_, h⟩
    rw [Nat.mod_eq_of_lt hi]
    exact List.getElem?_eq_getElem hi

/-- For every `m`, some offset `t < |C|` from position `k` has `(k + t) mod |C| = m mod |C|`. -/
theorem exists_offset_mod_eq (hn : 0 < C.length) (k m : ℕ) :
    ∃ t < C.length, (k + t) % C.length = m % C.length := by
  refine ⟨(m + C.length - k % C.length) % C.length, Nat.mod_lt _ hn, ?_⟩
  have hkm : k % C.length < C.length := Nat.mod_lt _ hn
  have s1 : (k + (m + C.length - k % C.length) % C.length) % C.length
      = (k % C.length + (m + C.length - k % C.length) % C.length) % C.length :=
    (Nat.mod_add_mod k C.length _).symm
  have s2 : (k % C.length + (m + C.length - k % C.length) % C.length) % C.length
      = (k % C.length + (m + C.length - k % C.length)) % C.length := Nat.add_mod_mod _ _ _
  have s3 : k % C.length + (m + C.length - k % C.length) = m + C.length := by omega
  rw [s1, s2, s3, Nat.add_mod_right]

/-! ### Counting `Y`-complete edges along a run -/

/-- A run of `L` consecutive `Y`-complete positions, ending because position `k+L` is not
`Y`-complete, carries exactly `L - 1` of the `Y`-complete cyclic edges. -/
theorem cycCount_run (hC : IsHoleList G C) {k L : ℕ}
    (hall : ∀ t < L, CycVert G Y C (k + t))
    (hnext : ¬ CycVert G Y C (k + L)) :
    cycCount G Y C (k + L) = cycCount G Y C k + (L - 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  have hsum : ∑ t ∈ Finset.range (M + 1),
      (if CycEdge G Y C (k + t) then 1 else 0) = M := by
    rw [Finset.sum_range_succ]
    have h1 : ∀ t ∈ Finset.range M,
        (if CycEdge G Y C (k + t) then 1 else 0) = 1 := by
      intro t ht
      rw [Finset.mem_range] at ht
      exact ite_eq_left (cycEdge_of_run (L := M + 1) hC hall (by omega))
    have h2 : ¬ CycEdge G Y C (k + M) := by
      intro hce
      refine hnext ?_
      have hv := cycVert_succ_of_cycEdge hC hce
      rwa [show k + M + 1 = k + (M + 1) by omega] at hv
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ite_eq_right h2]
    omega
  rw [cycCount_add, hsum]
  omega

/-- If every cyclic edge is `Y`-complete then the total count is the length of the cycle. -/
theorem cycCount_full (hall : ∀ m : ℕ, CycEdge G Y C m) :
    cycCount G Y C C.length = C.length := by
  rw [cycCount_eq_sum, Finset.sum_congr rfl (fun t _ => ite_eq_left (hall t))]
  simp

/-! ### The parity function -/

/-- If `C` is a hole with an even number of `Y`-complete edges, then there is a function `π` with
values below `2` such that two distinct rim vertices have the same wheel parity exactly when they
have the same value of `π`. -/
theorem exists_parity_function (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length)) :
    ∃ π : V → ℕ, (∀ x : V, π x < 2) ∧ ∀ x y : V, x ∈ C → y ∈ C → x ≠ y →
      (SameWheelParity G C Y x y ↔ π x = π y) := by
  classical
  obtain ⟨idx, hkey⟩ : ∃ idx : V → ℕ, ∀ x ∈ C, ∃ hi : idx x < C.length, (C[idx x]'hi) = x := by
    refine ⟨fun x => if h : ∃ i : ℕ, ∃ hi : i < C.length, (C[i]'hi) = x then h.choose else 0, ?_⟩
    intro x hx
    have h : ∃ i : ℕ, ∃ hi : i < C.length, (C[i]'hi) = x := by
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
      exact ⟨i, hi, hix⟩
    simp only [dite_eq_left h]
    exact h.choose_spec
  refine ⟨fun x => cycCount G Y C (idx x) % 2, fun x => Nat.mod_lt _ (by norm_num), ?_⟩
  intro x y hx hy hxy
  obtain ⟨hix, hixv⟩ := hkey x hx
  obtain ⟨hiy, hiyv⟩ := hkey y hy
  have hne : idx x ≠ idx y := by
    intro h
    refine hxy ?_
    rw [← hixv, ← hiyv]
    simp only [h]
  have hiff := sameWheelParity_iff hC heven hix hiy hne
  rw [hixv, hiyv] at hiff
  exact hiff

/-! ### Adjacent rim vertices, one of them not `Y`-complete -/

/-- If `C` is a hole with an even number of `Y`-complete edges, and `x, y` are adjacent rim vertices
with `x` not `Y`-complete, then `x` and `y` have the same wheel parity. -/
theorem sameWheelParity_of_adj_of_not_complete (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length)) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hadj : G.Adj x y) (hnc : ¬ VertexComplete G x Y) :
    SameWheelParity G C Y x y := by
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
  have hadjidx : G.Adj (C[i]'hi) (C[j]'hj) := by rw [hix, hjy]; exact hadj
  have hncI : ¬ CycVert G Y C i := by
    rw [cycVert_iff_vertexComplete hi, hix]; exact hnc
  have hij : i ≠ j := by rintro rfl; exact G.irrefl hadjidx
  have hstep : ∀ m : ℕ, ¬ CycEdge G Y C m →
      cycCount G Y C (m + 1) % 2 = cycCount G Y C m % 2 := by
    intro m hce
    rw [cycCount_succ, ite_eq_right hce]
    simp
  have hwrap : ¬ CycEdge G Y C (C.length - 1) →
      cycCount G Y C (C.length - 1) % 2 = cycCount G Y C 0 % 2 := by
    intro hce
    have h1 : cycCount G Y C ((C.length - 1) + 1)
        = cycCount G Y C (C.length - 1) + 0 := by
      rw [cycCount_succ, ite_eq_right hce]
    rw [show (C.length - 1) + 1 = C.length by omega] at h1
    obtain ⟨f, hf⟩ := heven
    rw [cycCount_zero]
    omega
  have hpar : cycCount G Y C i % 2 = cycCount G Y C j % 2 := by
    rcases hole_adj_index hC hi hj hadjidx with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h
      exact (hstep i (fun hce => hncI (cycVert_of_cycEdge hC hce))).symm
    · subst h
      exact hstep j (fun hce => hncI (cycVert_succ_of_cycEdge hC hce))
    · subst h1; subst h2
      refine (hwrap (fun hce => hncI ?_)).symm
      refine (cycVert_congr ?_).mp
        (cycVert_succ_of_cycEdge hC hce)
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self, Nat.zero_mod]
    · subst h1; subst h2
      exact hwrap (fun hce => hncI (cycVert_of_cycEdge hC hce))
  have hsame : SameWheelParity G C Y (C[i]'hi) (C[j]'hj) :=
    (sameWheelParity_iff hC heven hi hj hij).mpr hpar
  rw [hix, hjy] at hsame
  exact hsame

/-- The two ends of a `Y`-complete edge of the rim have opposite wheel parity. -/
theorem not_sameWheelParity_of_edgeComplete (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length)) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hE : EdgeComplete G Y x y) :
    ¬ SameWheelParity G C Y x y := by
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
  have hadjidx : G.Adj (C[i]'hi) (C[j]'hj) := by rw [hix, hjy]; exact hE.1
  have hij : i ≠ j := by rintro rfl; exact G.irrefl hadjidx
  have hcvi : CycVert G Y C i := by rw [cycVert_iff_vertexComplete hi, hix]; exact hE.2.1
  have hcvj : CycVert G Y C j := by rw [cycVert_iff_vertexComplete hj, hjy]; exact hE.2.2
  have hstep : ∀ m : ℕ, CycEdge G Y C m →
      cycCount G Y C (m + 1) % 2 ≠ cycCount G Y C m % 2 := by
    intro m hce
    rw [cycCount_succ, ite_eq_left hce]
    omega
  have hwrap : CycEdge G Y C (C.length - 1) →
      cycCount G Y C (C.length - 1) % 2 ≠ cycCount G Y C 0 % 2 := by
    intro hce
    have h1 : cycCount G Y C ((C.length - 1) + 1)
        = cycCount G Y C (C.length - 1) + 1 := by
      rw [cycCount_succ, ite_eq_left hce]
    rw [show (C.length - 1) + 1 = C.length by omega] at h1
    obtain ⟨f, hf⟩ := heven
    rw [cycCount_zero]
    omega
  have hzero : CycVert G Y C 0 → CycVert G Y C C.length := by
    intro h
    exact (cycVert_congr (by rw [Nat.mod_self, Nat.zero_mod])).mp h
  have hpar : cycCount G Y C i % 2 ≠ cycCount G Y C j % 2 := by
    rcases hole_adj_index hC hi hj hadjidx with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h
      exact fun hq => hstep i ((cycEdge_iff hC).mpr ⟨hcvi, hcvj⟩) hq.symm
    · subst h
      exact hstep j ((cycEdge_iff hC).mpr ⟨hcvj, hcvi⟩)
    · subst h1; subst h2
      refine fun hq => hwrap ((cycEdge_iff hC).mpr ⟨hcvj, ?_⟩) hq.symm
      rw [show C.length - 1 + 1 = C.length by omega]
      exact hzero hcvi
    · subst h1; subst h2
      refine hwrap ((cycEdge_iff hC).mpr ⟨hcvi, ?_⟩)
      rw [show C.length - 1 + 1 = C.length by omega]
      exact hzero hcvj
  intro hsame
  rw [← hix, ← hjy] at hsame
  exact hpar ((sameWheelParity_iff hC heven hi hj hij).mp hsame)

/-! ### The two flanking vertices of an odd segment -/

/-- A segment of the wheel occupies consecutive `Y`-complete positions of the rim: it has at least
one vertex, leaves out at least one rim vertex, and all its positions from some `k` on are
`Y`-complete. -/
theorem isSegment_arc (hC : IsHoleList G C) {S : List V} (hS : IsSegment G C Y S) :
    ∃ k : ℕ, 1 ≤ S.length ∧ S.length + 1 ≤ C.length ∧
      (∀ t < S.length, CycVert G Y C (k + t)) := by
  have hn : 0 < C.length := by have := hC.1; omega
  obtain ⟨⟨hpath, ⟨k, hk⟩, hSY⟩, -⟩ := hS
  have hpos : 1 ≤ S.length := path_length_pos hpath
  obtain ⟨S', hS'pre, hS'mem, hS'len, hS'path⟩ : ∃ S' : List V, S' <+: C.rotate k ∧
      (∀ x, x ∈ S' ↔ x ∈ S) ∧ S'.length = S.length ∧ IsPathList G S' := by
    rcases hk with h | h
    · exact ⟨S, h, fun _ => Iff.rfl, rfl, hpath⟩
    · exact ⟨S.reverse, h, fun x => List.mem_reverse, by simp,
        isPathList_reverse hpath⟩
  refine ⟨k, hpos, ?_, ?_⟩
  · have := length_le_of_path_prefix hC hS'path hS'pre
    omega
  · intro t ht
    have ht' : t < S'.length := by omega
    exact ⟨S'[t]'ht', prefix_pos hn hS'pre ht',
      (hSY _ ((hS'mem _).mp (List.getElem_mem ht'))).2⟩

/-- Every odd wheel `(C, Y)` in a Berge graph has two rim vertices of opposite wheel parity, neither
of them `Y`-complete. The rim has at least two odd segments, which gives such a pair. -/
theorem exists_two_nonComplete_opposite [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {C : List V} {Y : Set V} (hw : IsWheel G C Y) (hodd : IsOddWheel G C Y) :
    ∃ u w : V, u ∈ C ∧ w ∈ C ∧ ¬ VertexComplete G u Y ∧ ¬ VertexComplete G w Y ∧
      OppositeWheelParity G C Y u w := by
  classical
  have heven := even_cycCount_of_wheel hBerge hw
  have hhole : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  obtain ⟨-, S, hS, hSodd⟩ := hodd
  obtain ⟨k, hL1, hLn, hall⟩ := isSegment_arc hhole hS
  have hLeven : Even S.length :=
    (odd_pathLength_iff_even_length hL1).mp hSodd
  have hLn2 : S.length + 2 ≤ C.length := by
    by_contra hcon
    have hLeq : C.length = S.length + 1 := by omega
    by_cases hfull : CycVert G Y C (k + S.length)
    · have hallpos : ∀ m : ℕ, CycVert G Y C m := by
        intro m
        obtain ⟨t, ht, hteq⟩ := exists_offset_mod_eq hn k m
        refine (cycVert_congr hteq).mp ?_
        rcases Nat.lt_or_ge t S.length with h | h
        · exact hall t h
        · have htt : t = S.length := by omega
          rw [htt]; exact hfull
      have hcc : cycCount G Y C C.length = C.length :=
        cycCount_full (fun m =>
          (cycEdge_iff hhole).mpr ⟨hallpos m, hallpos (m + 1)⟩)
      rw [hcc] at heven
      obtain ⟨e, he⟩ := hLeven
      obtain ⟨f, hf⟩ := heven
      omega
    · have hcc := cycCount_run hhole hall hfull
      have hcc2 : cycCount G Y C (k + C.length)
          = cycCount G Y C (k + S.length) + 0 := by
        rw [show k + C.length = (k + S.length) + 1 by omega, cycCount_succ,
          ite_eq_right (not_cycEdge_at_run_end hhole hfull)]
      rw [cycCount_add_length] at hcc2
      obtain ⟨e, he⟩ := hLeven
      obtain ⟨f, hf⟩ := heven
      omega
  obtain ⟨k', -, hall', hnext', hprev', -⟩ := isSegment_run hhole hS hLn2
  have hccL := cycCount_run hhole hall' hnext'
  have hccP : cycCount G Y C (k' + (C.length - 1))
      = cycCount G Y C k' + cycCount G Y C C.length := by
    have h1 : cycCount G Y C ((k' + (C.length - 1)) + 1)
        = cycCount G Y C (k' + (C.length - 1)) + 0 := by
      rw [cycCount_succ,
        ite_eq_right (not_cycEdge_at_run_end hhole hprev')]
    rw [show (k' + (C.length - 1)) + 1 = k' + C.length by omega,
      cycCount_add_length] at h1
    omega
  have hiL : (k' + S.length) % C.length < C.length := Nat.mod_lt _ hn
  have hjP : (k' + (C.length - 1)) % C.length < C.length := Nat.mod_lt _ hn
  have hpari : cycCount G Y C ((k' + S.length) % C.length) % 2
      = cycCount G Y C (k' + S.length) % 2 :=
    (cycCount_mod_two heven _).symm
  have hparj : cycCount G Y C ((k' + (C.length - 1)) % C.length) % 2
      = cycCount G Y C (k' + (C.length - 1)) % 2 :=
    (cycCount_mod_two heven _).symm
  have hdiff : cycCount G Y C ((k' + S.length) % C.length) % 2
      ≠ cycCount G Y C ((k' + (C.length - 1)) % C.length) % 2 := by
    obtain ⟨e, he⟩ := hLeven
    obtain ⟨f, hf⟩ := heven
    omega
  have hijne : (k' + S.length) % C.length ≠ (k' + (C.length - 1)) % C.length := by
    intro h; rw [h] at hdiff; exact hdiff rfl
  refine ⟨C[(k' + S.length) % C.length]'hiL, C[(k' + (C.length - 1)) % C.length]'hjP,
    List.getElem_mem _, List.getElem_mem _, ?_, ?_,
    hole_ne_of_ne_index hhole _ _ hijne, List.getElem_mem _, List.getElem_mem _, ?_⟩
  · rw [← cycVert_iff_vertexComplete hiL]
    intro hcv
    exact hnext' ((cycVert_congr (by simp)).mp hcv)
  · rw [← cycVert_iff_vertexComplete hjP]
    intro hcv
    exact hprev' ((cycVert_congr (by simp)).mp hcv)
  · rw [sameWheelParity_iff hhole heven hiL hjP hijne]
    exact hdiff

end PaperLib.PerfectGraph
