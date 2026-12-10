/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddCompleteEdges.BlockData
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Reducing to intervals without internal neighbours

If an interval whose ends see `x` has an internal neighbour of `x`, it splits into two shorter such
intervals, and the counts of complete edges add. So it is enough to prove evenness for intervals
with no internal neighbour of `x`.

## Main results

* `parity_of_intervals_without_internal_neighbor`: the reduction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Complete edges of a sub-slice are contained in those of a larger slice. -/
private theorem slice_edges_mono (G : SimpleGraph V) (A : Set V) (P : List V)
    {a b d e : ℕ} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e)
    (he : e < P.length) :
    listCompleteEdges G A ((P.drop b).take (d - b + 1)) ⊆
      listCompleteEdges G A ((P.drop a).take (e - a + 1)) := by
  have hsub : ∀ v ∈ (P.drop b).take (d - b + 1),
      v ∈ (P.drop a).take (e - a + 1) := by
    intro v hv
    obtain ⟨i, hi, hbi, hid, hiv⟩ :=
      (mem_slice_iff P hbd (lt_of_le_of_lt hde he)).mp hv
    exact (mem_slice_iff P (by omega) he).mpr
      ⟨i, hi, by omega, by omega, hiv⟩
  rintro f ⟨u, hu, v, hv, rfl, hE⟩
  exact ⟨u, hsub u hu, v, hsub v hv, rfl, hE⟩

/-- Cutting an induced path at a vertex partitions its complete edges. -/
private theorem slice_edges_split [Finite V] (G : SimpleGraph V) (A : Set V) (P : List V)
    (hP : IsPathList G P) {a m d : ℕ} (ham : a ≤ m) (hmd : m ≤ d)
    (hd : d < P.length) :
    (listCompleteEdges G A ((P.drop a).take (d - a + 1))).ncard =
      (listCompleteEdges G A ((P.drop a).take (m - a + 1))).ncard +
      (listCompleteEdges G A ((P.drop m).take (d - m + 1))).ncard := by
  classical
  have := Fintype.ofFinite V
  have hmem {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) {v : V} :=
    @mem_slice_iff V P i j hij hj v
  have hunion : listCompleteEdges G A ((P.drop a).take (d - a + 1)) =
      listCompleteEdges G A ((P.drop a).take (m - a + 1)) ∪
      listCompleteEdges G A ((P.drop m).take (d - m + 1)) := by
    apply Set.Subset.antisymm
    · rintro f ⟨u, hu, v, hv, rfl, hE⟩
      obtain ⟨i, hi, hai, hid, rfl⟩ := (hmem (by omega) hd).mp hu
      obtain ⟨j, hj, haj, hjd, rfl⟩ := (hmem (by omega) hd).mp hv
      have hij := (path_adj_iff hP hi hj).mp hE.1
      by_cases hm : i ≤ m ∧ j ≤ m
      · left
        exact ⟨_, (hmem ham (by omega)).mpr ⟨i, hi, hai, hm.1, rfl⟩,
          _, (hmem ham (by omega)).mpr ⟨j, hj, haj, hm.2, rfl⟩, rfl, hE⟩
      · right
        exact ⟨_, (hmem hmd hd).mpr ⟨i, hi, by omega, hid, rfl⟩,
          _, (hmem hmd hd).mpr ⟨j, hj, by omega, hjd, rfl⟩, rfl, hE⟩
    · exact Set.union_subset
        (slice_edges_mono G A P le_rfl ham hmd hd)
        (slice_edges_mono G A P ham hmd le_rfl hd)
  have hdisj : Disjoint (listCompleteEdges G A ((P.drop a).take (m - a + 1)))
      (listCompleteEdges G A ((P.drop m).take (d - m + 1))) := by
    refine Set.disjoint_left.mpr ?_
    rintro f ⟨u, hu, v, hv, hf, hE⟩ ⟨u', hu', v', hv', hf', hE'⟩
    obtain ⟨i, hi, -, him, rfl⟩ := (hmem ham (by omega)).mp hu
    obtain ⟨j, hj, -, hjm, rfl⟩ := (hmem ham (by omega)).mp hv
    obtain ⟨k, hk, hmk, -, rfl⟩ := (hmem hmd hd).mp hu'
    obtain ⟨l, hl, hml, -, rfl⟩ := (hmem hmd hd).mp hv'
    have hij := (path_adj_iff hP hi hj).mp hE.1
    rcases Sym2.eq_iff.mp (hf.symm.trans hf') with ⟨hik, hjl⟩ | ⟨hil, hjk⟩
    · have := hP.nodup.getElem_inj_iff.mp hik
      have := hP.nodup.getElem_inj_iff.mp hjl
      omega
    · have := hP.nodup.getElem_inj_iff.mp hil
      have := hP.nodup.getElem_inj_iff.mp hjk
      omega
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- Let `P` be a path and `x` a vertex. Suppose every interval of `P` whose ends see `x` and whose
interior does not has an even number of `A`-complete edges. Then every interval of `P` whose ends
see `x` has an even number of `A`-complete edges. -/
theorem parity_of_intervals_without_internal_neighbor [Finite V]
    (G : SimpleGraph V) (A : Set V) (P : List V) (hP : IsPathList G P) (x : V)
    (hbase : ∀ a d (had : a < d) (hd : d < P.length),
      G.Adj x (P[a]'(lt_trans had hd)) → G.Adj x (P[d]'hd) →
      (∀ k (hk : k < P.length), a < k → k < d → ¬ G.Adj x (P[k]'hk)) →
      Even (listCompleteEdges G A ((P.drop a).take (d - a + 1))).ncard) :
    ∀ a d (had : a < d) (hd : d < P.length),
      G.Adj x (P[a]'(lt_trans had hd)) → G.Adj x (P[d]'hd) →
      Even (listCompleteEdges G A ((P.drop a).take (d - a + 1))).ncard := by
  classical
  have := Fintype.ofFinite V
  intro a d had hd hxa hxd
  generalize hn : d - a = n
  induction n using Nat.strong_induction_on generalizing a d with
  | ind n ih =>
    rw [← hn]
    by_cases hex : ∃ k, ∃ hk : k < P.length,
        a < k ∧ k < d ∧ G.Adj x (P[k]'hk)
    · obtain ⟨k, hk, hak, hkd, hxk⟩ := hex
      have hleft := ih (k - a) (by omega) a k hak hk hxa hxk rfl
      have hright := ih (d - k) (by omega) k d hkd hd hxk hxd rfl
      rw [slice_edges_split G A P hP (a := a) (m := k) (d := d)
        (by omega) (by omega) hd]
      exact hleft.add hright
    · apply hbase a d had hd hxa hxd
      intro k hk hak hkd hxk
      exact hex ⟨k, hk, hak, hkd, hxk⟩

end PaperLib.PerfectGraph
