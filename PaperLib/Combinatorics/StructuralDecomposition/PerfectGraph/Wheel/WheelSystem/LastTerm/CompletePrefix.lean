/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.HubNeighbours
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.OddIndex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.HubNeighbourTools
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.ReturnPaths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No complete vertex before `pᵢ`

Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. This file shows that either the result on paths with complete ends
applies, or none of `x_{t+1}, p₁, …, p_{i−1}` is `X_{t−1}`-complete. It then shows that `x_t` has a
neighbour among `p₁, …, p_k`, where `p_k` is the first `X_{t−1}`-complete vertex.

## Main results

* `hasWheelPath_or_no_complete_prefix`: the two outcomes
* `exists_adj_prefix_of_even`: `x_t` sees the prefix

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Given an `X_{t - 1}`-complete vertex `q[l]` with `l + 2 ≤ i`, the last such index `L` yields
a return path `x t :: S.reverse` from `x t` to `q[L]` of length `i - L ≥ 3` whose only
`X_{t - 1}`-complete vertex is `q[L]`. -/
private theorem exists_last_complete_return_path [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V}
    {i s : ℕ} (hext : IsExtendedPath G z A₀ x t p q i s)
    (hsupport : ∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1))
    (hi1q : i - 1 < q.length) (hc5 : OddReturnPaths G z A₀ x t p)
    (hA : ∃ l, l + 2 ≤ i ∧ ∃ hl : l < q.length,
      VertexComplete G q[l] (wheelSystemX x (t - 1))) :
    ∃ (L : ℕ) (hLq : L < q.length),
      L + 3 ≤ i ∧
      IsPathFrom G (((q.drop L).take (i - 1 - L + 1)).reverse) q[i - 1] q[L] ∧
      IsPathFrom G (x t :: ((q.drop L).take (i - 1 - L + 1)).reverse) (x t) q[L] ∧
      ((q.drop L).take (i - 1 - L + 1)).length = i - L ∧
      (∀ v ∈ x t :: ((q.drop L).take (i - 1 - L + 1)).reverse,
        VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = q[L]) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  obtain ⟨-, hq, hqAt, -, hi2, hiq, hst, hsnone, hcover⟩ := hext
  have hqpath : IsPathList G q := by
    have := isPathList_drop hq (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using this
  have hmemtake : ∀ l, l + 2 ≤ i → ∀ hl : l < q.length, q[l] ∈ (x (t + 1) :: q).take i := by
    intro l hli hl
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [List.take_succ_cons]
    refine List.mem_cons_of_mem _ ?_
    have hlen : l < (q.take i').length := by simp only [List.length_take]; omega
    have := List.getElem_mem hlen; rwa [List.getElem_take] at this
  have hwhole : i < (x (t + 1) :: q).length := by simp only [List.length_cons]; omega
  have helem : (x (t + 1) :: q)[i] = q[i - 1] := by cases i with | zero => omega | succ _ => rfl
  have hspi : G.Adj (x s) q[i - 1] := by
    obtain ⟨w, hw, hsw⟩ := hcover s hst
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact (hsnone w hw hsw).elim
    · have he : w = (x (t + 1) :: q)[i] := List.mem_singleton.mp hw
      simpa only [he, helem] using hsw
  obtain ⟨l0, hl0⟩ := hA
  set Pr : ℕ → Prop := fun l => l + 2 ≤ i ∧ ∃ hl : l < q.length,
    VertexComplete G q[l] (wheelSystemX x (t - 1))
  set L := Nat.findGreatest Pr (i - 2)
  obtain ⟨hLi, hLq, hLc⟩ := Nat.findGreatest_spec (P := Pr) (n := i - 2) (m := l0) (by omega) hl0
  have hmax : ∀ k, L < k → k ≤ i - 2 → ¬ Pr k := fun k hk1 hk2 =>
    Nat.findGreatest_is_greatest hk1 hk2
  have hsteq : s = t := by
    by_contra hne
    exact hsnone q[L] (hmemtake L hLi hLq) (hLc (x s) ⟨s, by omega, rfl⟩).symm
  rw [hsteq] at hspi hsnone
  have hinotX : ¬ VertexComplete G q[i - 1] (wheelSystemX x (t - 1)) := fun hcon =>
    wheelSystemA_no_complete (hqAt q[i - 1] (List.getElem_mem hi1q)) fun _ ⟨j, hj, he⟩ => by
      subst he; by_cases hjs : j = t
      · exact (hjs ▸ hspi).symm
      · exact hcon (x j) ⟨j, by omega, rfl⟩
  set S : List V := (q.drop L).take (i - 1 - L + 1)
  have hSlen : S.length = i - L := by
    rw [length_slice q (i := L) (j := i - 1) (by omega) hi1q]; omega
  have hSrev : IsPathFrom G S.reverse q[i - 1] q[L] :=
    isPathFrom_reverse (isPathFrom_slice hqpath (by omega) hi1q)
  have hSrevmem : ∀ w ∈ S.reverse, ∃ (k : ℕ) (hk : k < q.length), L ≤ k ∧ k ≤ i - 1 ∧ q[k] = w :=
    fun w hw => (mem_slice_iff q (i := L) (j := i - 1) (by omega) hi1q).mp (List.mem_reverse.mp hw)
  have hxtnotS : x t ∉ S.reverse := fun hm => by
    obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem _ hm
    exact x_notMem_wheelSystemA hws (j := t) (by omega) (hkw ▸ hqAt q[k] (List.getElem_mem hk))
  have hR : IsPathFrom G (x t :: S.reverse) (x t) q[L] := by
    refine isPathFrom_cons hSrev hspi hxtnotS fun w hw hne => ?_
    obtain ⟨k, hk, _, hki, hkw⟩ := hSrevmem w hw
    have hkne : k ≠ i - 1 := fun hcon => hne (by rw [← hkw]; exact getElem_congr_idx q hk hi1q hcon)
    exact hkw ▸ hsnone q[k] (hmemtake k (by omega) hk)
  have huniq : ∀ v ∈ x t :: S.reverse, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = q[L] := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨fun hc => (hws.not_vertexComplete t (by omega) (by omega) hc).elim, fun he =>
        (x_notMem_wheelSystemA hws (j := t) (by omega)
          (he ▸ hqAt q[L] (List.getElem_mem hLq))).elim⟩
    · obtain ⟨k, hk, hkL, hki, rfl⟩ := hSrevmem v hv
      refine ⟨fun hc => ?_, fun he => by
        rw [getElem_congr_idx q hk hLq ((path_nodup hqpath).getElem_inj_iff.mp he)]; exact hLc⟩
      by_cases hkeq : k = L
      · exact getElem_congr_idx q hk hLq hkeq
      · by_cases hki1 : k = i - 1
        · exact (hinotX (hki1 ▸ hc)).elim
        · exact (hmax k (by omega) (by omega) ⟨by omega, hk, hc⟩).elim
  have hin : ∀ v ∈ x t :: S.reverse, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
    intro v hv hne
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hne rfl).elim
    · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem v hv
      exact (hsupport v (hkw ▸ List.getElem_mem hk)).symm
  obtain ⟨_, hlen5⟩ := hc5 (x t :: S.reverse) q[L] hR huniq hin
  have hRlen : pathLength (x t :: S.reverse) = i - L := by
    simp only [pathLength, List.length_cons, List.length_reverse, hSlen]; omega
  exact ⟨L, hLq, by omega, hSrev, hR, hSlen, huniq⟩

omit [DecidableEq V] [Fintype V] in
/-- If some vertex `q[l]` with `l + 2 ≤ i` is `X_{t - 1}`-complete, reversing the segment from
`q[i - 1]` back to the last such `q[L]` and prepending `z, x t` gives a wheel path. -/
private theorem hasWheelPath_of_complete_before_i [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V}
    {i s : ℕ} (hext : IsExtendedPath G z A₀ x t p q i s)
    (hsupport : ∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1))
    (hi1q : i - 1 < q.length) (hicY : VertexComplete G q[i - 1] Y)
    (hc5 : OddReturnPaths G z A₀ x t p)
    (hA : ∃ l, l + 2 ≤ i ∧ ∃ hl : l < q.length,
      VertexComplete G q[l] (wheelSystemX x (t - 1))) :
    HasWheelPath G (wheelSystemX x (t - 1)) Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, _, _, _⟩ := h
  have ⟨hws, hYne, hYanti, _, hzY, hxY, _⟩ := hhub
  obtain ⟨-, -, hqAt, -, -, -, -, -, -⟩ := id hext
  obtain ⟨L, hLq, hL3, hSrev, hR, hSlen, huniq⟩ :=
    exists_last_complete_return_path h hext hsupport hi1q hc5 hA
  set S : List V := (q.drop L).take (i - 1 - L + 1)
  have hSrevmem : ∀ w ∈ S.reverse, ∃ (k : ℕ) (hk : k < q.length), L ≤ k ∧ k ≤ i - 1 ∧ q[k] = w :=
    fun w hw => (mem_slice_iff q (i := L) (j := i - 1) (by omega) hi1q).mp (List.mem_reverse.mp hw)
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := fun _ ⟨j, hj, he⟩ =>
    he ▸ hws.adj j (by omega)
  have hXY : G.IsCompleteBetween (wheelSystemX x (t - 1)) Y := fun _ ⟨j, hj, he⟩ y hy =>
    he ▸ hxY j (by omega) y hy
  have hznot : z ∉ x t :: S.reverse := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact (hws.notMem_and_ne t (by omega)).2 he.symm
    · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem _ hm
      exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
        (Set.mem_of_eq_of_mem hkw.symm (hqAt q[k] (List.getElem_mem hk)))
  have hP : IsPathFrom G (z :: x t :: S.reverse) z q[L] := by
    refine isPathFrom_cons hR (hws.adj t (by omega)) hznot fun w hw hne => ?_
    rcases List.mem_cons.mp hw with he | hw
    · exact (hne he).elim
    · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem w hw
      exact hkw ▸ wheelSystemA_no_nbr (hqAt q[k] (List.getElem_mem hk))
  have hPlen : pathLength (z :: x t :: S.reverse) = i - L + 1 := by
    simp only [pathLength, List.length_cons, List.length_reverse, hSlen]; omega
  have htake3 : (z :: x t :: S.reverse).take 3 = [z, x t, q[i - 1]] := by
    have h1 : S.reverse.take 1 = [q[i - 1]] := by rw [List.take_one, hSrev.2.1]; rfl
    simp only [List.take_succ_cons, h1]
  refine ⟨z :: x t :: S.reverse, z, q[L],
    Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY hvX hvY)),
    ⟨x 0, 0, by omega, rfl⟩, hYne, anticonnected_wheelSystemX hws (t - 1) (by omega),
    hYanti, hXY, hP.1, ?_, by rw [hPlen]; omega, hP.2.1, hP.2.2, ?_, Or.inl ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨fun ⟨j, hj, he⟩ => (hws.notMem_and_ne j (by omega)).2 he.symm,
        fun hzy => G.irrefl (hzY v hzy)⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨fun ⟨j, hj, he⟩ => by have := hws.inj t (by omega) j (by omega) he; omega,
          fun hm => G.irrefl (hxY t (by omega) (x t) hm)⟩
      · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem v hv
        have hvA : v ∈ wheelSystemA G z A₀ x t := hkw ▸ hqAt q[k] (List.getElem_mem hk)
        exact ⟨fun ⟨j, hj, he⟩ => x_notMem_wheelSystemA hws (j := j) (by omega) (he ▸ hvA),
          fun hvY => not_mem_wheelSystemA_of_mem_hub hxY (j := t) (by omega) hvY hvA⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨fun _ => Or.inl rfl, fun _ => hzX⟩
    · rw [huniq v hv]
      exact ⟨Or.inr, fun h => h.elim (fun he => absurd (he ▸ hv) hznot) id⟩
  · intro v hv
    rw [htake3] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hzY
    · exact hxY t (by omega)
    · exact hicY

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Let `x_{t+1}-p₁-⋯-p_n` be an
extended path with indices `i` and `s`. Suppose the new vertices lie in `A_{t−1}`, `pᵢ` is
`Y`-complete, and every return path is odd. Then `X_{t−1}` and `Y` have a path as in the result on
paths with complete ends, or `i ≤ m` and none of `x_{t+1}, p₁, …, p_{i−1}` is `X_{t−1}`-complete. -/
theorem hasWheelPath_or_no_complete_prefix [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ :
    Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hext : IsExtendedPath G z A₀ x t p q i s)
    (hsupport : ∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1))
    (hic : ∃ hi : i - 1 < q.length, VertexComplete G q[i - 1] Y)
    (hc5 : OddReturnPaths G z A₀ x t p) :
    HasWheelPath G (wheelSystemX x (t - 1)) Y ∨
      (i ≤ p.length ∧ ∀ v ∈ (x (t + 1) :: q).take i,
        ¬ VertexComplete G v (wheelSystemX x (t - 1))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hi1q, hicY⟩ := hic
  by_cases hA : ∃ l, l + 2 ≤ i ∧ ∃ hl : l < q.length,
      VertexComplete G q[l] (wheelSystemX x (t - 1))
  · exact Or.inl (hasWheelPath_of_complete_before_i h hext hsupport hi1q hicY hc5 hA)
  · right
    have ⟨_, _, hframe, ht, hhub, _, _, _⟩ := h
    have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
    have ⟨_, hpne_nil, hpAboth, hpatt⟩ := hp
    have ⟨hpref, _, _, _, hi2, _, _, _, _⟩ := hext
    rw [not_exists] at hA
    simp only [not_and, not_exists] at hA
    have hMlt : p.length - 1 < p.length := by
      have : 0 < p.length := List.length_pos_of_ne_nil hpne_nil; omega
    have hpq : p.length ≤ q.length := hpref.length_le
    have hMq : p.length - 1 < q.length := by omega
    have hpm : q[p.length - 1]'hMq = p[p.length - 1]'hMlt := (hpref.getElem hMlt).symm
    have hpmA : p[p.length - 1]'hMlt ∈ wheelSystemA G z A₀ x t :=
      (hpAboth _ (List.getElem_mem hMlt)).1
    have hpmc : VertexComplete G (p[p.length - 1]'hMlt) (wheelSystemX x (t - 1)) :=
      vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
        (wheelSystemA_no_nbr hpmA) (hpAboth _ (List.getElem_mem hMlt)).2
        ((hpatt (p.length - 1) hMlt).mpr (by omega))
    have hip : i ≤ p.length := by
      by_contra hcon
      exact hA (p.length - 1) (by omega) hMq (by rw [hpm]; exact hpmc)
    refine ⟨hip, ?_⟩
    have hxt1 := not_vertexComplete_last_term_of_extended h hp hext hip hA hc5
    intro v hv
    obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hi', List.take_succ_cons] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hxt1
    · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
      have hklen : k < (q.take i').length := hk
      simp only [List.length_take] at hklen
      have hkq : k < q.length := by omega
      have hqv : q[k] = v := by rw [← hkv, List.getElem_take]
      rw [← hqv]
      exact hA k (by omega) hkq

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of `(x (t + 1) :: p.take (k - 1)).reverse` is `x (t + 1)` or `p[j]` with
`j + 1 < k`. -/
private theorem mem_rev_prefix {x : ℕ → V} {t k : ℕ} {p : List V} {v : V} (hk : k ≤ p.length)
    (hv : v ∈ (x (t + 1) :: p.take (k - 1)).reverse) :
    v = x (t + 1) ∨ ∃ (j : ℕ) (hj : j < p.length), j + 1 < k ∧ p[j]'hj = v := by
  rcases List.mem_cons.mp (List.mem_reverse.mp hv) with he | hv'
  · exact Or.inl he
  · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv'
    simp only [List.length_take] at hj
    exact Or.inr ⟨j, by omega, by omega, by rw [← hjv, List.getElem_take]⟩

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of a path from `u` to `w` is `u`, `w`, or in its interior. -/
private theorem mem_pathFrom_cases {G : SimpleGraph V} {S : List V} {u w v : V}
    (hS : IsPathFrom G S u w) (hv : v ∈ S) :
    v = u ∨ v = w ∨ v ∈ interior S := by
  rcases eq_or_ne v u with he | h1
  · exact Or.inl he
  rcases eq_or_ne v w with he | h2
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hS).mpr ⟨hv, h1, h2⟩))

omit [DecidableEq V] [Fintype V] in
/-- On an attaching path `x (t + 1) :: p`, `x (t + 1)` is adjacent to `p[j]` iff `j = 0`. -/
private theorem adj_last_term_attaching_iff {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    (j : ℕ) (hj : j < p.length) :
    G.Adj (x (t + 1)) (p[j]'hj) ↔ j = 0 := by
  have hh := path_adj_iff hp.1 (i := 0) (j := j + 1) (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hh
  rw [hh]; omega

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of `S` other than `x t` lies in `A_t`. -/
private theorem mem_return_path_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t k : ℕ} {p S : List V} (ht : 2 ≤ t)
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega)))
    (hSint : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k)
    {v : V} (hv : v ∈ S) (hvne : v ≠ x t) :
    v ∈ wheelSystemA G z A₀ x t := by
  have := Fintype.ofFinite V
  classical
  rcases mem_pathFrom_cases hS hv with he | he | he
  · exact absurd he hvne
  · exact he ▸ (hp.2.2.1 _ (List.getElem_mem (by omega))).1
  · rcases hSint _ he with hh | hh
    · exact wheelSystemA_mono (by omega) hh
    · exact (hp.2.2.1 _ (List.mem_of_mem_drop hh)).1

omit [DecidableEq V] [Fintype V] in
/-- No vertex of `S ++ (x (t + 1) :: p.take (k - 1)).reverse` lies in `X_{t - 1}`. -/
private theorem not_mem_wheelSystemX_of_hole [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t k : ℕ} {p S : List V} (ht : 2 ≤ t)
    (hws : IsWheelSystem G z A₀ x (t + 1)) (hp : IsAttachingPath G z A₀ x t p)
    (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega)))
    (hSint : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k)
    {w : V} (hw : w ∈ S ++ (x (t + 1) :: p.take (k - 1)).reverse) :
    w ∉ wheelSystemX x (t - 1) := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨j, hj, rfl⟩
  rcases List.mem_append.mp hw with hw | hw
  · rcases eq_or_ne (x j) (x t) with he | hne
    · have := hws.inj j (by omega) t (by omega) he; omega
    · exact x_notMem_wheelSystemA hws (j := j) (by omega)
        (mem_return_path_wheelSystemA ht hp hk3 hkm hS hSint hw hne)
  · rcases mem_rev_prefix hkm hw with he | ⟨j', hj', _, he⟩
    · have := hws.inj j (by omega) (t + 1) le_rfl he; omega
    · exact x_notMem_wheelSystemA hws (j := j) (by omega)
        (he ▸ (hp.2.2.1 _ (List.getElem_mem hj')).1)

omit [DecidableEq V] [Fintype V] in
/-- No vertex of `(x (t + 1) :: p.take (k - 1)).reverse` is `X_{t - 1}`-complete. -/
private theorem not_vertexComplete_rev_prefix [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t k : ℕ} {p : List V}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (hp : IsAttachingPath G z A₀ x t p)
    (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    {w : V} (hw : w ∈ (x (t + 1) :: p.take (k - 1)).reverse) :
    ¬ VertexComplete G w (wheelSystemX x (t - 1)) := by
  have := Fintype.ofFinite V
  classical
  intro hwc
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hp.1 (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hmem : w ∈ z :: x (t + 1) :: p.take k := by
    rcases mem_rev_prefix hkm hw with he | ⟨j, hj, hjk, he⟩
    · exact he ▸ List.mem_cons_of_mem _ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      have hlt : j < (p.take k).length := by simp only [List.length_take]; omega
      have hh := List.getElem_mem hlt; rw [List.getElem_take] at hh; exact he ▸ hh
  rcases (hP.completeEnds w hmem).mp hwc with he | he <;>
    rcases mem_rev_prefix hkm hw with hf | ⟨j, hj, hjk, hf⟩
  · exact (hws.notMem_and_ne (t + 1) le_rfl).2 (hf.symm.trans he)
  · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
      (Set.mem_of_eq_of_mem (hf.trans he).symm (hp.2.2.1 _ (List.getElem_mem hj)).1)
  · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl
      (hf ▸ he ▸ (hp.2.2.1 _ (List.getElem_mem (by omega))).1)
  · have := (path_nodup hppath).getElem_inj_iff.mp (hf.trans he); omega

omit [DecidableEq V] [Fintype V] in
/-- Comparing complete-edge parity on `z :: S` and on the hole
`C = S ++ (x (t + 1) :: p.take (k - 1)).reverse` shows that the `X_{t - 1}`-complete vertices of `C`
form a single edge `{a, b}`. -/
private theorem exists_unique_complete_edge_on_hole [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    {k : ℕ} (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    {S : List V} (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega)))
    (hSint : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k)
    (hSeven : Even (pathLength S))
    (hSc : ∃ v ∈ interior S, VertexComplete G v (wheelSystemX x (t - 1)))
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hC : IsHoleList G (S ++ (x (t + 1) :: p.take (k - 1)).reverse)) :
    ∃ a b : V,
      {w : V | w ∈ S ++ (x (t + 1) :: p.take (k - 1)).reverse ∧
        VertexComplete G w (wheelSystemX x (t - 1))} = {a, b} ∧ a ≠ b ∧ G.Adj a b := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, _, _, _⟩ := h
  have hBerge := hGF.isBerge
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hk1 : k - 1 < p.length := by omega
  have hSA : ∀ v ∈ S, v ≠ x t → v ∈ wheelSystemA G z A₀ x t := fun _ =>
    mem_return_path_wheelSystemA ht hp hk3 hkm hS hSint
  have hXout : ∀ w ∈ S ++ (x (t + 1) :: p.take (k - 1)).reverse, w ∉ wheelSystemX x (t - 1) :=
    fun _ => not_mem_wheelSystemX_of_hole ht hws hp hk3 hkm hS hSint
  have hRnc : ∀ w ∈ (x (t + 1) :: p.take (k - 1)).reverse,
      ¬ VertexComplete G w (wheelSystemX x (t - 1)) := fun _ =>
    not_vertexComplete_rev_prefix hws hp hk3 hkm hP
  have hzc : VertexComplete G z (wheelSystemX x (t - 1)) := fun _ ⟨j, hj, he⟩ =>
    he ▸ hws.adj j (by omega)
  have hpkc : VertexComplete G (p[k - 1]'hk1) (wheelSystemX x (t - 1)) := by
    refine (hP.completeEnds _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))).mpr (Or.inr rfl)
    have hlt : k - 1 < (p.take k).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt; rwa [List.getElem_take] at hh
  have hzS : z ∉ S := fun hz =>
    (eq_or_ne z (x t)).elim (fun he => (hws.notMem_and_ne t (by omega)).2 he.symm)
      (fun hne => z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (hSA z hz hne))
  have hL : IsPathFrom G (z :: S) z (p[k - 1]'hk1) :=
    isPathFrom_cons hS (hws.adj t (by omega)) hzS
      (fun v hv hne => wheelSystemA_no_nbr (hSA v hv hne))
  have hSpos : 0 < S.length := path_length_pos hS.1
  have hLodd : Odd (pathLength (z :: S)) := by
    have h1 : pathLength (z :: S) = pathLength S + 1 := by
      rw [pathLength_cons, pathLength.eq_1]; omega
    obtain ⟨d, hd⟩ := hSeven; exact ⟨d, by omega⟩
  have hznbr : ∀ v ∈ z :: S, G.Adj z v → v = x t := by
    intro v hv hadjv
    obtain ⟨n, hn, hnv⟩ := List.getElem_of_mem hv
    have hdd := (path_adj_iff hL.1 (i := 0) (by simp only [List.length_cons]; omega) hn).mp
      (by simp only [List.getElem_cons_zero]; rw [hnv]; exact hadjv)
    rw [← hnv, getElem_congr_idx (z :: S) hn
      (show 1 < (z :: S).length by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons] at hn; omega)]
    exact getElem_zero_of_head? hS.2.1 hSpos
  have hLXout : ∀ w ∈ z :: S, w ∉ wheelSystemX x (t - 1) := by
    rintro w hw ⟨j, hj, rfl⟩
    rcases List.mem_cons.mp hw with he | he
    · exact (hws.notMem_and_ne j (by omega)).2 he
    · exact hXout _ (List.mem_append_left _ he) ⟨j, hj, rfl⟩
  have hXanti : AnticonnectedSet G (wheelSystemX x (t - 1)) :=
    anticonnected_wheelSystemX hws (t - 1) (by omega)
  obtain ⟨w0, hw0int, hw0c⟩ := hSc
  have hLcount : {e : Sym2 V | ∃ u ∈ z :: S, ∃ v ∈ z :: S, e = s(u, v) ∧
      EdgeComplete G (wheelSystemX x (t - 1)) u v}.ncard % 2 = 1 := by
    rcases (completeEdge_parity G hBerge (wheelSystemX x (t - 1)) hXanti (z :: S) hLXout).1
        (z :: S) z (p[k - 1]'hk1) (Or.inl ⟨hL.1, List.infix_refl _⟩) hL hzc hpkc with hcnt | honly
    · rw [hcnt]; obtain ⟨d, hd⟩ := hLodd; omega
    · exact absurd (honly w0 (List.mem_cons_of_mem _ (interior_subset hw0int)) hw0c)
        (fun hc => hc.elim (fun he => hzS (he ▸ interior_subset hw0int))
          ((mem_interior_iff_of_pathFrom hS).mp hw0int).2.2)
  have hxtnc : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.not_vertexComplete t (by omega) (by omega)
  have hEeq : {e : Sym2 V | ∃ u ∈ z :: S, ∃ v ∈ z :: S, e = s(u, v) ∧
        EdgeComplete G (wheelSystemX x (t - 1)) u v}
      = {e : Sym2 V | ∃ u ∈ S ++ (x (t + 1) :: p.take (k - 1)).reverse,
        ∃ v ∈ S ++ (x (t + 1) :: p.take (k - 1)).reverse, e = s(u, v) ∧
        EdgeComplete G (wheelSystemX x (t - 1)) u v} := by
    ext e; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨u, hu, v, hv, rfl, hedge⟩
      have hune : u ≠ z := fun h => hxtnc ((hznbr v hv (h ▸ hedge.1)) ▸ hedge.2.2)
      have hvne : v ≠ z := fun h => hxtnc ((hznbr u hu (h ▸ hedge.1.symm)) ▸ hedge.2.1)
      exact ⟨u, List.mem_append_left _ ((List.mem_cons.mp hu).resolve_left hune),
        v, List.mem_append_left _ ((List.mem_cons.mp hv).resolve_left hvne), rfl, hedge⟩
    · rintro ⟨u, hu, v, hv, rfl, hedge⟩
      have huS := (List.mem_append.mp hu).resolve_right (fun hr => hRnc u hr hedge.2.1)
      have hvS := (List.mem_append.mp hv).resolve_right (fun hr => hRnc v hr hedge.2.2)
      exact ⟨u, List.mem_cons_of_mem _ huS, v, List.mem_cons_of_mem _ hvS, rfl, hedge⟩
  rcases (completeEdge_parity G hBerge (wheelSystemX x (t - 1)) hXanti _ hXout).2 hC with
    heven | hres
  · exfalso; rw [← hEeq] at heven; obtain ⟨d, hd⟩ := heven; omega
  · exact hres

omit [DecidableEq V] [Fintype V] in
/-- From a leap `{c, d} ⊆ X` across an edge `{u, v} = {a, b}` of a hole `C` of length at least `6`,
pick one of `c, d` adjacent to `u` and nonadjacent to `u₁, u₂, u₃`. -/
private theorem exists_hub_vertex_of_leap {G : SimpleGraph V} {X : Set V} {C : List V}
    (hC : IsHoleList G C) (hCl6 : 6 ≤ C.length) (hXout : ∀ w ∈ C, w ∉ X)
    {a b u v c d : V} (hu : u = a ∨ u = b) (hv : v = a ∨ v = b)
    (huC : u ∈ C) (hvC : v ∈ C) (hcX : c ∈ X) (hdX : d ∈ X)
    (hlp : IsLeapForHole G C u v c d)
    {u₁ u₂ u₃ : V} (hu₁C : u₁ ∈ C) (hu₂C : u₂ ∈ C) (hu₃C : u₃ ∈ C)
    (hu₁nab : ∀ w, (w = a ∨ w = b) → w ≠ u₁) (hu₂nab : ∀ w, (w = a ∨ w = b) → w ≠ u₂)
    (hu₃nab : ∀ w, (w = a ∨ w = b) → w ≠ u₃)
    (hnoab : ∀ w, (w = a ∨ w = b) → ¬ G.Adj u₂ w ∧ ¬ G.Adj u₃ w) :
    ∃ hh ∈ X, (G.Adj hh a ∨ G.Adj hh b) ∧ ¬ G.Adj hh u₁ ∧ ¬ G.Adj hh u₂ ∧ ¬ G.Adj hh u₃ := by
  obtain ⟨-, idx, hhead, hlast, hDpath, _, _, -, hAdjc, hAdjd⟩ := hlp
  have hbridge : ∀ (e w : V), e ≠ u → e ≠ v → ((G.deleteEdges {s(u, v)}).Adj e w ↔ G.Adj e w) := by
    intro e w heu hev
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact heu h1
    · exact hev h1
  have hDlen : (C.rotate idx).length = C.length := List.length_rotate ..
  have hDnd : (C.rotate idx).Nodup := List.nodup_rotate.mpr hC.2.1
  have hD0 : (C.rotate idx)[0]'(by omega) = v := getElem_zero_of_head? hhead (by omega)
  have hDl : (C.rotate idx)[(C.rotate idx).length - 1]'(by omega) = u :=
    getElem_last_of_getLast? hlast (by omega)
  have hcu : c ≠ u := fun he => hXout u huC (he ▸ hcX)
  have hcv : c ≠ v := fun he => hXout v hvC (he ▸ hcX)
  have hdu : d ≠ u := fun he => hXout u huC (he ▸ hdX)
  have hdv : d ≠ v := fun he => hXout v hvC (he ▸ hdX)
  have hidx1 : ∀ w ∈ C, w ≠ u → w ≠ v → G.Adj c w →
      ∃ hh : 1 < (C.rotate idx).length, w = (C.rotate idx)[1]'hh := by
    intro w hw hwu hwv hadj
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (List.mem_rotate.mpr hw)
    rcases (hAdjc n hn).mp ((hbridge c _ hcu hcv).mpr (by rw [hnw]; exact hadj)) with h0 | h1 | h2
    · exact absurd (by rw [← hnw, getElem_congr_idx _ hn (by omega) h0]; exact hD0) hwv
    · exact ⟨by omega, by rw [← hnw, getElem_congr_idx _ hn (show 1 < _ by omega) h1]⟩
    · exact absurd (by rw [← hnw, getElem_congr_idx _ hn (by omega) h2]; exact hDl) hwu
  have hidx2 : ∀ w ∈ C, w ≠ u → w ≠ v → G.Adj d w →
      ∃ hh : (C.rotate idx).length - 2 < (C.rotate idx).length,
        w = (C.rotate idx)[(C.rotate idx).length - 2]'hh := by
    intro w hw hwu hwv hadj
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (List.mem_rotate.mpr hw)
    rcases (hAdjd n hn).mp ((hbridge d _ hdu hdv).mpr (by rw [hnw]; exact hadj)) with h0 | h1 | h2
    · exact absurd (by rw [← hnw, getElem_congr_idx _ hn (by omega) h0]; exact hD0) hwv
    · exact ⟨by omega, by rw [← hnw, getElem_congr_idx _ hn (show _ - 2 < _ by omega) h1]⟩
    · exact absurd (by rw [← hnw, getElem_congr_idx _ hn (by omega) h2]; exact hDl) hwu
  have kA : ∀ w ∈ C, w ≠ u → w ≠ v → G.Adj c w → G.Adj w v := fun w hw hwu hwv hadj => by
    obtain ⟨hh, hwe⟩ := hidx1 w hw hwu hwv hadj
    have hadj01 := path_adj_succ hDpath (i := 0) (by omega)
    rw [hD0, getElem_congr_idx _ (show 0 + 1 < (C.rotate idx).length by omega) hh rfl] at hadj01
    rw [hwe]; exact (SimpleGraph.deleteEdges_adj.mp hadj01).1.symm
  have kB : ∀ w ∈ C, w ≠ u → w ≠ v → G.Adj d w → G.Adj w u := fun w hw hwu hwv hadj => by
    obtain ⟨hh, hwe⟩ := hidx2 w hw hwu hwv hadj
    have hadj01 := path_adj_succ hDpath (i := (C.rotate idx).length - 2) (by omega)
    rw [getElem_congr_idx (C.rotate idx) (a := (C.rotate idx).length - 2 + 1)
      (b := (C.rotate idx).length - 1) (by omega) (by omega) (by omega), hDl] at hadj01
    rw [hwe]; exact (SimpleGraph.deleteEdges_adj.mp hadj01).1
  have kD1 : G.Adj c u := by
    have hq := (hAdjc ((C.rotate idx).length - 1) (by omega)).mpr (Or.inr (Or.inr rfl))
    rw [hDl] at hq; exact (hbridge c _ hcu hcv).mp hq
  have kD2 : G.Adj d u := by
    have hq := (hAdjd ((C.rotate idx).length - 1) (by omega)).mpr (Or.inr (Or.inr rfl))
    rw [hDl] at hq; exact (hbridge d _ hdu hdv).mp hq
  have hua : ∀ e : V, G.Adj e u → G.Adj e a ∨ G.Adj e b := fun e he =>
    hu.elim (fun hf => Or.inl (hf ▸ he)) (fun hf => Or.inr (hf ▸ he))
  by_cases hcu1 : G.Adj c u₁
  · refine ⟨d, hdX, hua d kD2, fun hdu1 => ?_,
      fun hadj => (hnoab u hu).1 (kB _ hu₂C (fun he => hu₂nab u hu he.symm)
        (fun he => hu₂nab v hv he.symm) hadj),
      fun hadj => (hnoab u hu).2 (kB _ hu₃C (fun he => hu₃nab u hu he.symm)
        (fun he => hu₃nab v hv he.symm) hadj)⟩
    obtain ⟨_, hwe⟩ := hidx1 u₁ hu₁C (fun he => hu₁nab u hu he.symm)
      (fun he => hu₁nab v hv he.symm) hcu1
    obtain ⟨_, hwe'⟩ := hidx2 u₁ hu₁C (fun he => hu₁nab u hu he.symm)
      (fun he => hu₁nab v hv he.symm) hdu1
    have := hDnd.getElem_inj_iff.mp (hwe.symm.trans hwe'); omega
  · exact ⟨c, hcX, hua c kD1, hcu1,
      fun hadj => (hnoab v hv).1 (kA _ hu₂C (fun he => hu₂nab u hu he.symm)
        (fun he => hu₂nab v hv he.symm) hadj),
      fun hadj => (hnoab v hv).2 (kA _ hu₃C (fun he => hu₃nab u hu he.symm)
        (fun he => hu₃nab v hv he.symm) hadj)⟩

omit [DecidableEq V] [Fintype V] in
/-- From a hat or leap on a hole `C` of length at least `6` whose unique complete edge for `X` is
`{a, b}`, extract `hh ∈ X` adjacent to `a` or `b` and nonadjacent to three non-neighbour vertices
`u₁, u₂, u₃ ∈ C`. -/
private theorem exists_hub_vertex_of_hat_or_leap [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {X : Set V} (hXanti : AnticonnectedSet G X) {C : List V}
    (hC : IsHoleList G C) (hCl6 : 6 ≤ C.length) (hXout : ∀ w ∈ C, w ∉ X)
    {a b : V} (hab : {w : V | w ∈ C ∧ VertexComplete G w X} = {a, b}) (habadj : G.Adj a b)
    {u₁ u₂ u₃ : V} (hu₁C : u₁ ∈ C) (hu₂C : u₂ ∈ C) (hu₃C : u₃ ∈ C)
    (hu₁nab : ∀ w, (w = a ∨ w = b) → w ≠ u₁) (hu₂nab : ∀ w, (w = a ∨ w = b) → w ≠ u₂)
    (hu₃nab : ∀ w, (w = a ∨ w = b) → w ≠ u₃)
    (hnoab : ∀ w, (w = a ∨ w = b) → ¬ G.Adj u₂ w ∧ ¬ G.Adj u₃ w) :
    ∃ hh ∈ X, (G.Adj hh a ∨ G.Adj hh b) ∧ ¬ G.Adj hh u₁ ∧ ¬ G.Adj hh u₂ ∧ ¬ G.Adj hh u₃ := by
  have := Fintype.ofFinite V
  classical
  have hmemab : ∀ w ∈ C, VertexComplete G w X → w = a ∨ w = b := fun w hw hwc => by
    have hh : w ∈ ({a, b} : Set V) := by rw [← hab]; exact ⟨hw, hwc⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hh
  have habmem : ∀ w : V, (w = a ∨ w = b) → w ∈ C ∧ VertexComplete G w X := fun w hw => by
    have hh : w ∈ ({a, b} : Set V) :=
      hw.elim (fun h => h ▸ Set.mem_insert _ _) (fun h => h ▸ Set.mem_insert_of_mem _ rfl)
    rwa [← hab] at hh
  have hCbig : 4 < holeLength C := by simp only [holeLength]; omega
  rcases hat_or_leap_of_complete_edge G hBerge X hXanti C hC hXout hCbig a b
      (habmem a (Or.inl rfl)).1 (habmem b (Or.inr rfl)).1 habadj
      (habmem a (Or.inl rfl)).2 (habmem b (Or.inr rfl)).2 hmemab with
    ⟨hh, hhX, _, _, _, _, hha, _, hhatNo⟩ | ⟨c, hcX, d, hdX, hl | hl⟩
  · exact ⟨hh, hhX, Or.inl hha,
      hhatNo _ hu₁C (fun he => hu₁nab a (Or.inl rfl) he.symm)
        (fun he => hu₁nab b (Or.inr rfl) he.symm),
      hhatNo _ hu₂C (fun he => hu₂nab a (Or.inl rfl) he.symm)
        (fun he => hu₂nab b (Or.inr rfl) he.symm),
      hhatNo _ hu₃C (fun he => hu₃nab a (Or.inl rfl) he.symm)
        (fun he => hu₃nab b (Or.inr rfl) he.symm)⟩
  · exact exists_hub_vertex_of_leap hC hCl6 hXout (Or.inl rfl) (Or.inr rfl)
      (habmem a (Or.inl rfl)).1 (habmem b (Or.inr rfl)).1 hcX hdX hl
      hu₁C hu₂C hu₃C hu₁nab hu₂nab hu₃nab hnoab
  · exact exists_hub_vertex_of_leap hC hCl6 hXout (Or.inr rfl) (Or.inl rfl)
      (habmem b (Or.inr rfl)).1 (habmem a (Or.inl rfl)).1 hcX hdX hl
      hu₁C hu₂C hu₃C hu₁nab hu₂nab hu₃nab hnoab

omit [DecidableEq V] [Fintype V] in
/-- The set `(S.drop 1 ∪ p.take (k - 1)) ∪ {hh}` catches the triangle `{z, x t, x (t + 1)}`. -/
private theorem catches_triangle_of_return_and_prefix [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    {k : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hadj : G.Adj (x t) (x (t + 1))) {S : List V}
    (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega))) (hSlen3 : 3 ≤ S.length)
    (hSint : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k)
    {jhh : ℕ} (hjhh : jhh ≤ t - 1) (hhS : ∃ w ∈ S, w ≠ x t ∧ G.Adj (x jhh) w) :
    Catches G (({v : V | v ∈ S.drop 1} ∪ {v : V | v ∈ p.take (k - 1)}) ∪ {x jhh})
      {z, x t, x (t + 1)} := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hk1 : k - 1 < p.length := by omega
  have hp0 : (0 : ℕ) < p.length := by omega
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hp.1 (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hSA : ∀ v ∈ S, v ≠ x t → v ∈ wheelSystemA G z A₀ x t := fun _ =>
    mem_return_path_wheelSystemA ht hp hk3 hkm hS hSint
  have hxtA : x t ∉ wheelSystemA G z A₀ x t := x_notMem_wheelSystemA hws (j := t) (by omega)
  have hzAt : z ∉ wheelSystemA G z A₀ x t := z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
  have hS0 : S[0]'(by omega) = x t := getElem_zero_of_head? hS.2.1 (by omega)
  have hSnd : S.Nodup := path_nodup hS.1
  have hdrop1 : ∀ w : V, w ∈ S → w ≠ x t → w ∈ S.drop 1 := by
    intro w hw hne
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hw
    have hn0 : n ≠ 0 := fun he => hne (by rw [← hnw, getElem_congr_idx S hn (by omega) he, hS0])
    have hlt : n - 1 < (S.drop 1).length := by simp only [List.length_drop]; omega
    have hq := List.getElem_mem hlt
    rwa [List.getElem_drop, getElem_congr_idx S (show 1 + (n - 1) < S.length by omega) hn
      (by omega), hnw] at hq
  have hdrop1' : ∀ w ∈ S.drop 1, w ∈ S ∧ w ≠ x t := fun w hw => by
    refine ⟨List.mem_of_mem_drop hw, fun he => ?_⟩
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hn; rw [List.getElem_drop] at hnw
    have := hSnd.getElem_inj_iff.mp (hnw.trans (he.trans hS0.symm)); omega
  have htkmem : ∀ (j : ℕ) (hj : j < p.length), j + 1 < k → (p[j]'hj) ∈ p.take (k - 1) := by
    intro j hj hjk
    have hlt : j < (p.take (k - 1)).length := by simp only [List.length_take]; omega
    have hq := List.getElem_mem hlt; rwa [List.getElem_take] at hq
  have hzxt : G.Adj z (x t) := hws.adj t (by omega)
  have hzxt1 : G.Adj z (x (t + 1)) := hws.adj (t + 1) le_rfl
  have hFcon : ConnectedSet G
      (({v : V | v ∈ S.drop 1} ∪ {v : V | v ∈ p.take (k - 1)}) ∪ {x jhh}) := by
    refine connectedSet_union_singleton ?_
      (let ⟨w, hwS, hwne, hhw⟩ := hhS; ⟨w, Or.inl (hdrop1 w hwS hwne), hhw⟩)
    refine connectedSet_union
      (connectedSet_setOf_mem_of_isPathList (isPathList_drop hS.1 (k := 1) (by omega)))
      (connectedSet_setOf_mem_of_isPathList (isPathList_take hppath (k := k - 1) (by omega)))
      (Or.inr ⟨p[k - 1]'hk1, hdrop1 _ (mem_of_getLast?_eq_some hS.2.2)
        (fun he => hxtA (he ▸ hpA _ (List.getElem_mem hk1))),
        p[k - 2]'(by omega), htkmem (k - 2) (by omega) (by omega), ?_⟩)
    have hq := path_adj_succ hppath (i := k - 2) (by omega)
    rw [getElem_congr_idx p (show k - 2 + 1 < p.length by omega) hk1 (by omega)] at hq
    exact hq.symm
  have hFdisj : Disjoint (({v : V | v ∈ S.drop 1} ∪ {v : V | v ∈ p.take (k - 1)}) ∪ {x jhh})
      {z, x t, x (t + 1)} := by
    rw [Set.disjoint_left]
    intro w hwF hwT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwT
    rcases hwF with (hw | hw) | rfl
    · obtain ⟨hwS, hwne⟩ := hdrop1' w hw
      rcases hwT with rfl | rfl | rfl
      · exact hzAt (hSA _ hwS hwne)
      · exact hwne rfl
      · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl (hSA _ hwS hwne)
    · have hwA := hpA w (List.mem_of_mem_take hw)
      rcases hwT with rfl | rfl | rfl
      · exact hzAt hwA
      · exact hxtA hwA
      · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl hwA
    · rcases hwT with he | he | he
      · exact (hws.notMem_and_ne jhh (by omega)).2 he
      · have := hws.inj jhh (by omega) t (by omega) he; omega
      · have := hws.inj jhh (by omega) (t + 1) le_rfl he; omega
  have hTri : IsTriangle G ({z, x t, x (t + 1)} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨z, x t, x (t + 1), hzxt.ne, hzxt1.ne, hadj.ne, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hzxt
    · exact hzxt1
    · exact hzxt.symm
    · exact absurd rfl huv
    · exact hadj
    · exact hzxt1.symm
    · exact hadj.symm
    · exact absurd rfl huv
  refine ⟨hTri, hFcon, hFdisj, fun a' ha' => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
  rcases ha' with rfl | rfl | rfl
  · exact ⟨x jhh, Or.inr rfl, hws.adj jhh (by omega)⟩
  · refine ⟨S[1]'(by omega), Or.inl (Or.inl (hdrop1 _ (List.getElem_mem (by omega)) fun he => by
      have := hSnd.getElem_inj_iff.mp (he.trans hS0.symm); omega)), ?_⟩
    have hq := path_adj_succ hS.1 (i := 0) (by omega)
    rwa [hS0, getElem_congr_idx S (show 0 + 1 < S.length by omega) (by omega) rfl] at hq
  · exact ⟨p[0]'hp0, Or.inl (Or.inr (htkmem 0 hp0 (by omega))),
      (adj_last_term_attaching_iff hp 0 hp0).mpr rfl⟩

omit [DecidableEq V] [Fintype V] in
/-- A vertex `hh ∈ X_{t - 1}` adjacent into `S \ {x t}` and nonadjacent to `x t, x (t + 1), p[0]`
extends `S.drop 1 ∪ p.take (k - 1)` to catch the triangle `{z, x t, x (t + 1)}` with `z` having
unique neighbour `hh`, contradicting `InF7 G`. -/
private theorem false_of_hub_vertex_catching_triangle [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    {k : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hadj : G.Adj (x t) (x (t + 1))) (hnone : ∀ v ∈ p.take k, ¬ G.Adj (x t) v)
    {S : List V} (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega))) (hSlen3 : 3 ≤ S.length)
    (hSint : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k)
    {hh : V} (hhX : hh ∈ wheelSystemX x (t - 1))
    (hhS : ∃ w ∈ S, w ≠ x t ∧ G.Adj hh w)
    (hhxt : ¬ G.Adj hh (x t)) (hhxt1 : ¬ G.Adj hh (x (t + 1)))
    (hhp0 : ¬ G.Adj hh (p[0]'(by omega))) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, hxt1A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hk1 : k - 1 < p.length := by omega
  have hp0 : (0 : ℕ) < p.length := by omega
  obtain ⟨jhh, hjhh, rfl⟩ := hhX
  have hSA : ∀ v ∈ S, v ≠ x t → v ∈ wheelSystemA G z A₀ x t := fun _ =>
    mem_return_path_wheelSystemA ht hp hk3 hkm hS hSint
  have hS0 : S[0]'(by omega) = x t := getElem_zero_of_head? hS.2.1 (by omega)
  have hdrop1' : ∀ w ∈ S.drop 1, w ∈ S ∧ w ≠ x t := fun w hw => by
    refine ⟨List.mem_of_mem_drop hw, fun he => ?_⟩
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hn; rw [List.getElem_drop] at hnw
    have := (path_nodup hS.1).getElem_inj_iff.mp (hnw.trans (he.trans hS0.symm)); omega
  have htk : ∀ w ∈ p.take (k - 1),
      ∃ (j : ℕ) (hj : j < p.length), j + 1 < k ∧ p[j]'hj = w := fun w hw => by
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
    simp only [List.length_take] at hj
    exact ⟨j, by omega, by omega, by rw [← hjw, List.getElem_take]⟩
  have hxt1noS : ∀ w ∈ S.drop 1, ¬ G.Adj (x (t + 1)) w := by
    intro w hw hadjw
    obtain ⟨hwS, hwne⟩ := hdrop1' w hw
    rcases mem_pathFrom_cases hS hwS with he | he | he
    · exact hwne he
    · exact absurd ((adj_last_term_attaching_iff hp (k - 1) hk1).mp (he ▸ hadjw)) (by omega)
    · rcases hSint _ he with hq | hq
      · exact hxt1A w hq hadjw
      · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hq
        simp only [List.length_drop] at hj; rw [List.getElem_drop] at hjw
        exact absurd ((adj_last_term_attaching_iff hp (k + j) (by omega)).mp (hjw ▸ hadjw))
          (by omega)
  have hzno : ∀ w : V, (w ∈ S.drop 1 ∨ w ∈ p.take (k - 1)) → ¬ G.Adj z w := by
    rintro w (hw | hw)
    · exact wheelSystemA_no_nbr (hSA w (hdrop1' w hw).1 (hdrop1' w hw).2)
    · exact wheelSystemA_no_nbr (hp.2.2.1 w (List.mem_of_mem_take hw)).1
  set F : Set V := ({v : V | v ∈ S.drop 1} ∪ {v : V | v ∈ p.take (k - 1)}) ∪ {x jhh}
  set T : Set V := {z, x t, x (t + 1)}
  have hFcatch := catches_triangle_of_return_and_prefix h hp hk3 hkm hadj hS hSlen3 hSint hjhh hhS
  have hunique : ∀ w ∈ F, G.Adj z w → w = x jhh := fun w hwF hadjw => by
    rcases hwF with (hw | hw) | he
    · exact absurd hadjw (hzno w (Or.inl hw))
    · exact absurd hadjw (hzno w (Or.inr hw))
    · exact he
  have hcommon : ∀ w ∈ F, G.Adj (x jhh) w → ¬ G.Adj (x (t + 1)) w := by
    rintro w ((hw | hw) | rfl) hadjw hadj2
    · exact hxt1noS w hw hadj2
    · obtain ⟨j, hj, _, rfl⟩ := htk w hw
      have hj0 : j = 0 := (adj_last_term_attaching_iff hp j hj).mp hadj2
      exact hhp0 (by rwa [getElem_congr_idx p hp0 hj hj0.symm])
    · exact G.irrefl hadjw
  have honesub : ∀ (w c : V), (∀ a' ∈ T, G.Adj w a' → a' = c) →
      (G.neighborSet w ∩ T).ncard ≤ 1 := fun w c hsub => by
    have hss : G.neighborSet w ∩ T ⊆ ({c} : Set V) := fun a' ⟨ha1, ha2⟩ => hsub a' ha2 ha1
    exact (Set.ncard_le_ncard hss (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have hone : ∀ w ∈ F, (G.neighborSet w ∩ T).ncard ≤ 1 := by
    rintro w ((hw | hw) | rfl)
    · refine honesub _ (x t) fun a' ha' hadjw => ?_
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
      rcases ha' with rfl | rfl | rfl
      · exact absurd hadjw.symm (hzno w (Or.inl hw))
      · rfl
      · exact absurd hadjw.symm (hxt1noS w hw)
    · obtain ⟨j, hj, hjk, hjw⟩ := htk w hw
      by_cases hj0 : j = 0
      · refine honesub _ (x (t + 1)) fun a' ha' hadjw => ?_
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact absurd hadjw.symm (hzno w (Or.inr hw))
        · refine absurd (hjw ▸ hadjw.symm) (hnone _ ?_)
          have hlt : j < (p.take k).length := by simp only [List.length_take]; omega
          have hq := List.getElem_mem hlt; rwa [List.getElem_take] at hq
        · rfl
      · refine honesub _ (x t) fun a' ha' hadjw => ?_
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact absurd hadjw.symm (hzno w (Or.inr hw))
        · rfl
        · exact absurd ((adj_last_term_attaching_iff hp j hj).mp (hjw ▸ hadjw.symm)) hj0
    · refine honesub _ z fun a' ha' hadjw => ?_
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
      rcases ha' with rfl | rfl | rfl
      · rfl
      · exact absurd hadjw hhxt
      · exact absurd hadjw hhxt1
  exact false_of_catches_unique_neighbour hGF (F := F) (T := T) (u := z) (v := x (t + 1))
    (z := x jhh) hFcatch (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    (hws.adj (t + 1) le_rfl).ne hunique hcommon hone

omit [DecidableEq V] [Fintype V] in
/-- A hole `S ++ (x (t + 1) :: p.take (k - 1)).reverse` with `S` even and containing an internal
`X_{t - 1}`-complete vertex yields a contradiction in `F₇`. -/
private theorem false_of_even_return_path_with_complete_interior [Finite V] {G : SimpleGraph V}
    {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} {k : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hadj : G.Adj (x t) (x (t + 1))) (hnone : ∀ v ∈ p.take k, ¬ G.Adj (x t) v)
    {S : List V} (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega)))
    (hSint : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k)
    (hSeven : Even (pathLength S))
    (hSc : ∃ v ∈ interior S, VertexComplete G v (wheelSystemX x (t - 1)))
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hC : IsHoleList G (S ++ (x (t + 1) :: p.take (k - 1)).reverse)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, hxt1A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hk1 : k - 1 < p.length := by omega
  have hp0 : (0 : ℕ) < p.length := by omega
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hp.1 (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hXout : ∀ w ∈ S ++ (x (t + 1) :: p.take (k - 1)).reverse, w ∉ wheelSystemX x (t - 1) :=
    fun _ => not_mem_wheelSystemX_of_hole ht hws hp hk3 hkm hS hSint
  have hRnc : ∀ w ∈ (x (t + 1) :: p.take (k - 1)).reverse,
      ¬ VertexComplete G w (wheelSystemX x (t - 1)) := fun _ =>
    not_vertexComplete_rev_prefix hws hp hk3 hkm hP
  obtain ⟨a, b, hab, _, habadj⟩ :=
    exists_unique_complete_edge_on_hole h hp hk3 hkm hS hSint hSeven hSc hP hC
  set C : List V := S ++ (x (t + 1) :: p.take (k - 1)).reverse
  have hCcompS : ∀ w ∈ C, VertexComplete G w (wheelSystemX x (t - 1)) → w ∈ S := fun w hw hwc =>
    (List.mem_append.mp hw).resolve_right (fun hr => hRnc w hr hwc)
  have habmem : ∀ w : V, (w = a ∨ w = b) → w ∈ C ∧ VertexComplete G w (wheelSystemX x (t - 1)) :=
    fun w hw => by
      have hh : w ∈ ({a, b} : Set V) :=
        hw.elim (fun h => h ▸ Set.mem_insert _ _) (fun h => h ▸ Set.mem_insert_of_mem _ rfl)
      rwa [← hab] at hh
  have hxtnab : ∀ w : V, (w = a ∨ w = b) → w ≠ x t := fun w hw he =>
    hws.not_vertexComplete t (by omega) (by omega) (he ▸ (habmem w hw).2)
  have hxt1nab : ∀ w : V, (w = a ∨ w = b) → w ≠ x (t + 1) := fun w hw he =>
    hRnc _ (List.mem_reverse.mpr List.mem_cons_self) (he ▸ (habmem w hw).2)
  have hp0take : p[0]'hp0 ∈ p.take (k - 1) := by
    have hlt : (0 : ℕ) < (p.take (k - 1)).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt; rwa [List.getElem_take] at hh
  have hp0nab : ∀ w : V, (w = a ∨ w = b) → w ≠ p[0]'hp0 := fun w hw he =>
    hRnc _ (List.mem_reverse.mpr (List.mem_cons_of_mem _ hp0take)) (he ▸ (habmem w hw).2)
  have hnoab : ∀ w : V, (w = a ∨ w = b) → ¬ G.Adj (x (t + 1)) w ∧ ¬ G.Adj (p[0]'hp0) w := by
    intro w hw
    obtain ⟨hwC, hwc⟩ := habmem w hw
    rcases mem_pathFrom_cases hS (hCcompS w hwC hwc) with he | rfl | he
    · exact absurd he (hxtnab w hw)
    · exact ⟨fun h => absurd ((adj_last_term_attaching_iff hp (k - 1) hk1).mp h) (by omega),
        fun h => by have := (hppath.2.2 0 (k - 1) hp0 hk1).mp h; omega⟩
    · rcases hSint _ he with hq | hq
      · exact ⟨fun h => hxt1A w hq h, fun h => (hp.2.2.2 0 hp0).not.mpr (by omega) ⟨w, hq, h⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        simp only [List.length_drop] at hj; simp only [List.getElem_drop]
        exact ⟨fun h => absurd ((adj_last_term_attaching_iff hp (k + j) (by omega)).mp h)
            (by omega),
          fun h => by have := (hppath.2.2 0 (k + j) hp0 (by omega)).mp h; omega⟩
  have hSlen3 : 3 ≤ S.length := by
    refine three_le_length_of_not_adj hS
      (fun he => x_notMem_wheelSystemA hws (j := t) (by omega)
        (he ▸ (hp.2.2.1 _ (List.getElem_mem hk1)).1)) ?_
    refine hnone _ ?_
    have hlt : k - 1 < (p.take k).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt; rwa [List.getElem_take] at hh
  have hCl6 : 6 ≤ C.length := by
    simp only [C, List.length_append, List.length_reverse, List.length_cons, List.length_take]
    omega
  obtain ⟨hh, hhX, hhab, hhxt, hhxt1, hhp0⟩ :=
    exists_hub_vertex_of_hat_or_leap hGF.isBerge
      (anticonnected_wheelSystemX hws (t - 1) (by omega)) hC hCl6 hXout hab habadj
      (List.mem_append_left _ (mem_of_head?_eq_some hS.2.1))
      (List.mem_append_right _ (List.mem_reverse.mpr List.mem_cons_self))
      (List.mem_append_right _ (List.mem_reverse.mpr (List.mem_cons_of_mem _ hp0take)))
      hxtnab hxt1nab hp0nab hnoab
  have hhS : ∃ w ∈ S, w ≠ x t ∧ G.Adj hh w :=
    hhab.elim
      (fun hq => ⟨a, hCcompS a (habmem a (Or.inl rfl)).1 (habmem a (Or.inl rfl)).2,
        hxtnab a (Or.inl rfl), hq⟩)
      (fun hq => ⟨b, hCcompS b (habmem b (Or.inr rfl)).1 (habmem b (Or.inr rfl)).2,
        hxtnab b (Or.inr rfl), hq⟩)
  exact false_of_hub_vertex_catching_triangle h hp hk3 hkm hadj hnone hS hSlen3 hSint hhX hhS hhxt
    hhxt1 hhp0

omit [DecidableEq V] [Fintype V] in
/-- Gluing a path `S` from `x t` to `p[k - 1]` with interior in `A_{t - 1} ∪ p.drop k` to
`(x (t + 1) :: p.take (k - 1)).reverse` forms a hole when `G.Adj (x t) (x (t + 1))` and `x t`
misses `p.take k`. -/
private theorem isHoleList_return_and_prefix [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p S : List V} {k : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hadj : G.Adj (x t) (x (t + 1))) (hnone : ∀ v ∈ p.take k, ¬ G.Adj (x t) v)
    (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega)))
    (hSint : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k) :
    IsHoleList G (S ++ (x (t + 1) :: p.take (k - 1)).reverse) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, hxt1A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hk1 : k - 1 < p.length := by omega
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hp.1 (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hpnd : p.Nodup := path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hxtA : x t ∉ wheelSystemA G z A₀ x t := x_notMem_wheelSystemA hws (j := t) (by omega)
  have hbaseeq : (x (t + 1) :: p).take k = x (t + 1) :: p.take (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rfl
  have hbase : IsPathFrom G (x (t + 1) :: p.take (k - 1)) (x (t + 1)) (p[k - 2]'(by omega)) := by
    have hh := isPathFrom_slice hp.1 (i := 0) (j := k - 1) (by omega)
      (by simp only [List.length_cons]; omega)
    simp only [List.drop_zero, Nat.sub_zero] at hh
    have hLidx : (x (t + 1) :: p)[k - 1]'(by simp only [List.length_cons]; omega)
        = p[k - 2]'(show k - 2 < p.length by omega) := by
      have h2 : k - 1 = (k - 2) + 1 := by omega
      simp only [h2, List.getElem_cons_succ]
    rwa [show k - 1 + 1 = k from by omega, hbaseeq, hLidx] at hh
  have hcross : ∀ a ∈ S, ∀ b ∈ (x (t + 1) :: p.take (k - 1)).reverse,
      (G.Adj a b ↔ (a = p[k - 1]'hk1 ∧ b = p[k - 2]'(by omega)) ∨ (a = x t ∧ b = x (t + 1))) := by
    refine fun a ha b hb => ⟨fun hab => ?_, ?_⟩
    · rcases mem_pathFrom_cases hS ha with rfl | rfl | hain
      · rcases mem_rev_prefix hkm hb with rfl | ⟨j, hj, hjk, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · refine absurd hab (hnone _ ?_)
          have hlt : j < (p.take k).length := by simp only [List.length_take]; omega
          have hh := List.getElem_mem hlt; rwa [List.getElem_take] at hh
      · rcases mem_rev_prefix hkm hb with rfl | ⟨j, hj, hjk, rfl⟩
        · exact absurd ((adj_last_term_attaching_iff hp (k - 1) hk1).mp hab.symm) (by omega)
        · have := (hppath.2.2 (k - 1) j hk1 hj).mp hab
          exact Or.inl ⟨rfl, getElem_congr_idx p hj (by omega) (by omega)⟩
      · exfalso
        rcases hSint a hain with haA | haD
        · rcases mem_rev_prefix hkm hb with rfl | ⟨j, hj, hjk, rfl⟩
          · exact hxt1A a haA hab.symm
          · exact (hp.2.2.2 j hj).not.mpr (by omega) ⟨a, haA, hab.symm⟩
        · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem haD
          simp only [List.length_drop] at hj'; simp only [List.getElem_drop] at hab
          rcases mem_rev_prefix hkm hb with rfl | ⟨j, hj, hjk, rfl⟩
          · exact absurd ((adj_last_term_attaching_iff hp (k + j') (by omega)).mp hab.symm)
              (by omega)
          · have := (hppath.2.2 (k + j') j (by omega) hj).mp hab; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hh := path_adj_succ hppath (i := k - 2) (by omega)
        rw [getElem_congr_idx p (show k - 2 + 1 < p.length by omega) hk1 (by omega)] at hh
        exact hh.symm
      · exact hadj
  have hdisjSR : ∀ a ∈ S, a ∉ (x (t + 1) :: p.take (k - 1)).reverse := by
    intro a ha hb
    rcases mem_rev_prefix hkm hb with he | ⟨j, hj, hjk, hje⟩
    · rcases mem_pathFrom_cases hS ha with h1 | h1 | h1
      · have := hws.inj t (by omega) (t + 1) le_rfl (h1.symm.trans he); omega
      · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl
          (he ▸ h1 ▸ hpA _ (List.getElem_mem hk1))
      · rcases hSint a h1 with hh | hh
        · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl (he ▸ hh)
        · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl
            (he ▸ hpA _ (List.mem_of_mem_drop hh))
    · rcases mem_pathFrom_cases hS ha with h1 | h1 | h1
      · exact hxtA (h1 ▸ hje ▸ hpA _ (List.getElem_mem hj))
      · have := hpnd.getElem_inj_iff.mp (hje.trans h1); omega
      · rcases hSint a h1 with hh | hh
        · exact (hp.2.2.1 _ (List.getElem_mem hj)).2 (hje ▸ hh)
        · obtain ⟨j', hj', hj'e⟩ := List.getElem_of_mem hh
          simp only [List.length_drop] at hj'; rw [List.getElem_drop] at hj'e
          have := hpnd.getElem_inj_iff.mp (hj'e.trans hje.symm); omega
  have hSlen : 2 ≤ S.length := by
    have := path_length_pos hS.1
    by_contra hcon
    have h0 := getElem_zero_of_head? hS.2.1 (by omega)
    have hl := getElem_last_of_getLast? hS.2.2 (by omega)
    rw [getElem_congr_idx S (show S.length - 1 < S.length by omega)
      (show 0 < S.length by omega) (by omega)] at hl
    exact hxtA ((h0 ▸ hl) ▸ hpA _ (List.getElem_mem hk1))
  exact glue_hole hS (isPathFrom_reverse hbase) hdisjSR hcross
    (by simp only [List.length_reverse, List.length_cons, List.length_take]; omega)

omit [DecidableEq V] [Fintype V] in
/-- If `x t` is adjacent to `x (t + 1)` and misses `p.take k`, then gluing a path from `x t` to
`p[k - 1]` through `A_{t - 1} ∪ p.drop k` to the reversed prefix yields a contradiction. -/
private theorem false_of_adj_last_and_no_prefix_nbr [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    {k : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hc5 : OddReturnPaths G z A₀ x t p)
    (hnone : ∀ v ∈ p.take k, ¬ G.Adj (x t) v)
    (hadj : G.Adj (x t) (x (t + 1))) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, _, _, hpatt⟩ := hp
  have hk1 : k - 1 < p.length := by omega
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hkodd : Odd k := by
    have hlen : pathLength (z :: x (t + 1) :: p.take k) = k + 1 := by
      simp only [pathLength, List.length_cons, List.length_take]; omega
    rw [hlen] at hkeven
    obtain ⟨d, hd⟩ := hkeven
    exact ⟨d - 1, by omega⟩
  have hpkc : VertexComplete G (p[k - 1]'hk1) (wheelSystemX x (t - 1)) := by
    refine (hP.completeEnds _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))).mpr (Or.inr rfl)
    have hlt : k - 1 < (p.take k).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  have hFcon : ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k}) :=
    connectedSet_union_drop_of_isAttachingPath h hp k
  obtain ⟨B, hB0, hBcon, hBadj, hBz, hBX⟩ := hws.exists_connectedSet t (by omega) (by omega)
  have hxtnbr : ∃ f ∈ wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k}, G.Adj (x t) f := by
    obtain ⟨a, ha, hadja⟩ := exists_adj_wheelSystemA_of_witness
      (i := t - 1) hB0 hBcon hBz hBX hBadj
    exact ⟨a, Or.inl ha, hadja⟩
  have hpknbr : ∃ f ∈ wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k},
      G.Adj (p[k - 1]'hk1) f := by
    rcases Nat.lt_or_ge (k - 1 + 1) p.length with hlt | hge
    · have hdropk : p[k]'(by omega) ∈ p.drop k := by
        have hlt' : 0 < (p.drop k).length := by simp only [List.length_drop]; omega
        have hh := List.getElem_mem hlt'
        rw [List.getElem_drop] at hh
        rwa [getElem_congr_idx p (a := k + 0) (b := k) (by omega) (by omega) (Nat.add_zero k)] at hh
      refine ⟨p[k]'(by omega), Or.inr hdropk, ?_⟩
      have hh := path_adj_succ hppath (i := k - 1) (by omega)
      rwa [getElem_congr_idx p (show k - 1 + 1 < p.length by omega)
        (show k < p.length by omega) (by omega)] at hh
    · obtain ⟨a, ha, hadja⟩ := (hpatt (k - 1) hk1).mpr (by omega)
      exact ⟨a, Or.inl ha, hadja⟩
  obtain ⟨S, hS, hSint⟩ := exists_path_interior_in hFcon hxtnbr hpknbr
  have hC : IsHoleList G (S ++ (x (t + 1) :: p.take (k - 1)).reverse) :=
    isHoleList_return_and_prefix h hp hk3 hkm hadj hnone hS hSint
  have hCeven : Even (S ++ (x (t + 1) :: p.take (k - 1)).reverse).length := by
    simpa only [holeLength] using hGF.isBerge.even_of_isHoleList hC
  have hSeven : Even (pathLength S) := by
    have hlenR : ((x (t + 1) :: p.take (k - 1)).reverse).length = k := by
      simp only [List.length_reverse, List.length_cons, List.length_take]; omega
    rw [List.length_append, hlenR] at hCeven
    obtain ⟨d, hd⟩ := hCeven
    obtain ⟨e, he⟩ := hkodd
    have := pathLength.eq_1 S
    exact ⟨d - e - 1, by omega⟩
  -- Since return paths are odd, some internal vertex of `S` is `X_{t-1}`-complete.
  have hSc : ∃ v ∈ interior S, VertexComplete G v (wheelSystemX x (t - 1)) := by
    by_contra hcon
    push Not at hcon
    have huniq : ∀ v ∈ S, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[k - 1]'hk1 := by
      intro v hv
      refine ⟨fun hvc => ?_, fun he => he ▸ hpkc⟩
      rcases mem_pathFrom_cases hS hv with rfl | he | hin
      · exact absurd hvc (hws.not_vertexComplete t (by omega) (by omega))
      · exact he
      · exact absurd hvc (hcon v hin)
    have hin : ∀ v ∈ S, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
      intro v hv hvne
      rcases mem_pathFrom_cases hS hv with he | he | hin
      · exact absurd he hvne
      · exact Or.inr (he ▸ List.getElem_mem hk1)
      · rcases hSint v hin with hh | hh
        · exact Or.inl hh
        · exact Or.inr (List.mem_of_mem_drop hh)
    obtain ⟨hodd, -⟩ := hc5 S _ hS huniq hin
    exact (Nat.not_odd_iff_even.mpr hSeven) hodd
  exact false_of_even_return_path_with_complete_interior h hp hk3 hkm hadj hnone hS hSint hSeven
    hSc hP hC

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Let `x_{t+1}-p₁-⋯-p_n` be an
extended path with indices `i` and `s`. Let `i ≤ k ≤ m` with `k ≥ 3`, suppose `z-x_{t+1}-p₁-⋯-p_k`
satisfies the common hypotheses of the result on paths with complete ends and has even length, and
every return path is odd. Then `x_t` is adjacent to one of `p₁, …, p_k`. -/
theorem exists_adj_prefix_of_even [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V} {i s k : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hext : IsExtendedPath G z A₀ x t p q i s)
    (hik : i ≤ k) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hc5 : OddReturnPaths G z A₀ x t p) :
    ∃ v ∈ p.take k, G.Adj (x t) v := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon0
  have hcon : ∀ v ∈ p.take k, ¬ G.Adj (x t) v := fun v hv hva => hcon0 ⟨v, hv, hva⟩
  obtain ⟨hpref, -, -, -, -, -, -, -, hcover⟩ := hext
  have hadj : G.Adj (x t) (x (t + 1)) := by
    obtain ⟨w, hw, hadjw⟩ := hcover t le_rfl
    rw [List.take_succ_cons] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hadjw
    · exfalso
      obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
      have hllen : l < (q.take i).length := hl
      simp only [List.length_take] at hllen
      have hlp : l < p.length := by omega
      have hlq : l < q.length := by omega
      have hqp : q[l]'hlq = p[l]'hlp := (hpref.getElem hlp).symm
      have hwq : q[l]'hlq = w := by rw [← hlw, List.getElem_take]
      have hmem : p[l]'hlp ∈ p.take k := by
        have hlt : l < (p.take k).length := by simp only [List.length_take]; omega
        have := List.getElem_mem hlt
        rwa [List.getElem_take] at this
      exact hcon _ hmem (by rwa [← hqp, hwq])
  exact false_of_adj_last_and_no_prefix_nbr h hp hk3 hkm hP hkeven hc5 hcon hadj

end PaperLib.PerfectGraph
end
