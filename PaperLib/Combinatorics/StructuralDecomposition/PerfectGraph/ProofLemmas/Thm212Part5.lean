/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part4
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Pseudowheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.WheelSystemBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.TwoPathsHole
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Prelim
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203AntipathTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.KiteTailBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Claim3Tools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212EndgameTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.FirstTargetInducedPathInConnectedSet
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_10
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212RunParity
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212OnlyTwoComplete
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleArithmetic
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S17.Thm_17_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S21.Thm_21_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S15.Thm_15_7
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Claim5Antipath

/-!
Part 5 of the 6 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Part4`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm212
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio.SPGT PaperLib.PerfectGraph.Types.TriangleCatching.SPGT
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Claim 21.2(6), p. 134.
PAPER: "We may assume that none of `x_{t+1},p₁,…,p_{i-1}` is
`X_{t-1}`-complete, and in particular `i ≤ m`."
The discarded case supplies 21.1's first alternative on the reversed path
`z-x_t-p_i-⋯-p_h`, which is the witness on the left. -/
theorem endgame_claim6_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : GoodPath G z A₀ x t p) (hext : Extended G z A₀ x t p q i s)
    (hsupport : ∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1))
    (hiodd : Odd i) (hic : ∃ hi : i - 1 < q.length, VertexComplete G q[i - 1] Y)
    (hc5 : OddReturnPaths G z A₀ x t p) :
    Thm211Witness G (wheelSystemX x (t - 1)) Y ∨
      (i ≤ p.length ∧ ∀ v ∈ (x (t + 1) :: q).take i,
        ¬ VertexComplete G v (wheelSystemX x (t - 1))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  obtain ⟨hpref, hq, hqAt, hcov, hi2, hiq, hst, hsnone, hcover⟩ := id hext
  obtain ⟨hi1q, hicY⟩ := hic
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hXY : Complete G (wheelSystemX x (t - 1)) Y := by
    rintro w ⟨j, hj, rfl⟩ y hy
    exact hhub.2.2.2.2.2.1 j (by omega) y hy
  have hzY : z ∉ Y := fun hzy => G.irrefl (hhub.2.2.2.2.1 z hzy)
  have hxtY : VertexComplete G (x t) Y := hhub.2.2.2.2.2.1 t (by omega)
  have hxtnotY : x t ∉ Y := fun hm => G.irrefl (hxtY (x t) hm)
  have hxtnotX : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.2.2.2.2.2.1 t (by omega) (by omega)
  have hqpath : IsPathList G q := by
    have := PathBasics.isPathList_drop hq (k := 1) (by simp; omega)
    simpa using this
  have hmemtake : ∀ l, l + 2 ≤ i → ∀ hl : l < q.length,
      q[l] ∈ (x (t + 1) :: q).take i := by
    intro l hli hl
    have hsplit : (x (t + 1) :: q).take i = x (t + 1) :: q.take (i - 1) := by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp
    rw [hsplit]
    refine List.mem_cons_of_mem _ ?_
    have hlen : l < (q.take (i - 1)).length := by
      simp only [List.length_take]; omega
    have := List.getElem_mem hlen
    rwa [List.getElem_take] at this
  have hwhole : i < (x (t + 1) :: q).length := by simp; omega
  have helem : (x (t + 1) :: q)[i] = q[i - 1] := by
    cases i with
    | zero => omega
    | succ i => rfl
  have hspi : G.Adj (x s) q[i - 1] := by
    obtain ⟨w, hw, hsw⟩ := hcover s hst
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact (hsnone w hw hsw).elim
    · have he : w = (x (t + 1) :: q)[i] := by simpa using hw
      simpa only [he, helem] using hsw
  by_cases hA : ∃ l, l + 2 ≤ i ∧ ∃ hl : l < q.length,
      VertexComplete G q[l] (wheelSystemX x (t - 1))
  · left
    obtain ⟨l0, hl0⟩ := hA
    set Pr : ℕ → Prop := fun l => l + 2 ≤ i ∧ ∃ hl : l < q.length,
      VertexComplete G q[l] (wheelSystemX x (t - 1)) with hPr
    have hl0P : Pr l0 := hl0
    have hl0b : l0 ≤ i - 2 := by omega
    set L := Nat.findGreatest Pr (i - 2) with hL
    have hPL : Pr L := Nat.findGreatest_spec (m := l0) hl0b hl0P
    have hLle : L ≤ i - 2 := Nat.findGreatest_le _
    have hmax : ∀ k, L < k → k ≤ i - 2 → ¬ Pr k := fun k hk1 hk2 =>
      Nat.findGreatest_is_greatest hk1 hk2
    obtain ⟨hLi, hLq, hLc⟩ := hPL
    -- `s = t`
    have hsteq : s = t := by
      by_contra hne
      have hsX : x s ∈ wheelSystemX x (t - 1) := ⟨s, by omega, rfl⟩
      exact hsnone q[L] (hmemtake L hLi hLq) (hLc (x s) hsX).symm
    rw [hsteq] at hspi hsnone
    have hinotX : ¬ VertexComplete G q[i - 1] (wheelSystemX x (t - 1)) := by
      intro hcon
      refine WheelSystemBasics.wheelSystemA_no_complete
        (hqAt q[i - 1] (List.getElem_mem hi1q)) ?_
      rintro w ⟨j, hj, rfl⟩
      by_cases hjs : j = t
      · exact (hjs ▸ hspi).symm
      · exact hcon (x j) ⟨j, by omega, rfl⟩
    set S : List V := (q.drop L).take (i - 1 - L + 1) with hS
    have hSpath : IsPathFrom G S q[L] q[i - 1] := by
      rw [hS]; exact PathBasics.isPathFrom_slice hqpath (by omega) hi1q
    have hSlen : S.length = i - L := by
      rw [hS, PathBasics.length_slice q (i := L) (j := i - 1) (by omega) hi1q]
      omega
    have hSrev : IsPathFrom G S.reverse q[i - 1] q[L] := PathBasics.isPathFrom_reverse hSpath
    have hSrevmem : ∀ w ∈ S.reverse, ∃ (k : ℕ) (hk : k < q.length),
        L ≤ k ∧ k ≤ i - 1 ∧ q[k] = w := by
      intro w hw
      have hw' : w ∈ S := List.mem_reverse.mp hw
      rw [hS] at hw'
      exact (PathBasics.mem_slice_iff q (i := L) (j := i - 1) (by omega) hi1q).mp hw'
    have hxtnotS : x t ∉ S.reverse := by
      intro hm
      obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem _ hm
      exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
        (hkw ▸ hqAt q[k] (List.getElem_mem hk))
    have hR : IsPathFrom G (x t :: S.reverse) (x t) q[L] := by
      refine PathAttach.isPathFrom_cons hSrev hspi hxtnotS ?_
      intro w hw hne
      obtain ⟨k, hk, hkL, hki, hkw⟩ := hSrevmem w hw
      have hkne : k ≠ i - 1 := by
        intro hcon
        apply hne
        rw [← hkw]
        exact HoleArithmetic.getElem_congr_idx q hk hi1q hcon
      exact hkw ▸ hsnone q[k] (hmemtake k (by omega) hk)
    have hRlen : pathLength (x t :: S.reverse) = i - L := by
      simp only [pathLength, List.length_cons, List.length_reverse, hSlen]
      omega
    have huniq : ∀ v ∈ (x t :: S.reverse),
        VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = q[L] := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · constructor
        · intro hc; exact (hxtnotX hc).elim
        · intro he
          exact (Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
            (he ▸ hqAt q[L] (List.getElem_mem hLq))).elim
      · obtain ⟨k, hk, hkL, hki, hkw⟩ := hSrevmem v hv
        subst hkw
        have hnd := PathBasics.path_nodup hqpath
        constructor
        · intro hc
          by_cases hkeq : k = L
          · exact HoleArithmetic.getElem_congr_idx q hk hLq hkeq
          · exfalso
            by_cases hki1 : k = i - 1
            · exact hinotX (hki1 ▸ hc)
            · exact hmax k (by omega) (by omega) ⟨by omega, hk, hc⟩
        · intro he
          have hkL' : k = L := hnd.getElem_inj_iff.mp he
          rw [HoleArithmetic.getElem_congr_idx q hk hLq hkL']; exact hLc
    have hin : ∀ v ∈ (x t :: S.reverse), v ≠ x t →
        v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
      intro v hv hne
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (hne rfl).elim
      · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem v hv
        exact (hsupport v (hkw ▸ List.getElem_mem hk)).symm
    obtain ⟨hodd5, hlen5⟩ := hc5 (x t :: S.reverse) q[L] hR huniq hin
    rw [hRlen] at hodd5 hlen5
    have hznot : z ∉ (x t :: S.reverse) := by
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · exact (hws.2.2.1 t (by omega)).2 he.symm
      · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem _ hm
        refine Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) ?_
        have hmm : q[k] ∈ wheelSystemA G z A₀ x t := hqAt q[k] (List.getElem_mem hk)
        rwa [hkw] at hmm
    have hP : IsPathFrom G (z :: x t :: S.reverse) z q[L] := by
      refine PathAttach.isPathFrom_cons hR (hws.2.2.2.2.2.2 t (by omega)) hznot ?_
      intro w hw hne
      rcases List.mem_cons.mp hw with he | hw
      · exact (hne he).elim
      · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem w hw
        exact hkw ▸ WheelSystemBasics.wheelSystemA_no_nbr (hqAt q[k] (List.getElem_mem hk))
    have hPlen : pathLength (z :: x t :: S.reverse) = i - L + 1 := by
      simp only [pathLength, List.length_cons, List.length_reverse, hSlen]
      omega
    have htake3 : (z :: x t :: S.reverse).take 3 = [z, x t, q[i - 1]] := by
      have h1 : S.reverse.take 1 = [q[i - 1]] := by
        rw [List.take_one, hSrev.2.1]; rfl
      simp only [List.take_succ_cons, h1]
    refine ⟨z :: x t :: S.reverse, z, q[L],
      Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY v hvX v hvY)),
      ⟨x 0, 0, by omega, rfl⟩, hhub.2.1,
      Thm203Prelim.anticonnected_wheelSystemX hws (t - 1) (by omega),
      hhub.2.2.1, hXY, hP.1, ?_, ?_, hP.2.1, hP.2.2, ?_, Or.inl ?_⟩
    · -- outside
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨?_, hzY⟩
        rintro ⟨j, hj, he⟩
        exact (hws.2.2.1 j (by omega)).2 he.symm
      · rcases List.mem_cons.mp hv with rfl | hv
        · refine ⟨?_, hxtnotY⟩
          rintro ⟨j, hj, he⟩
          have := hws.2.1 t (by omega) j (by omega) he
          omega
        · obtain ⟨k, hk, _, _, hkw⟩ := hSrevmem v hv
          have hvA : v ∈ wheelSystemA G z A₀ x t := hkw ▸ hqAt q[k] (List.getElem_mem hk)
          refine ⟨?_, ?_⟩
          · rintro ⟨j, hj, he⟩
            exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (he ▸ hvA)
          · intro hvY
            exact Thm203Prelim.Y_notMem_wheelSystemA hhub.2.2.2.2.2.1
              (j := t) (by omega) hvY hvA
    · rw [hPlen]; omega
    · -- complete ends
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨fun _ => Or.inl rfl, fun _ => hzX⟩
      · rw [huniq v hv]
        refine ⟨Or.inr, ?_⟩
        rintro (he | he)
        · rw [he] at hv; exact absurd hv hznot
        · exact he
    · -- first alternative of 21.1
      intro v hv
      rw [htake3] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hhub.2.2.2.2.1
      · exact hxtY
      · exact hicY
  · -- Case B: none of `p₁,…,p_{i-1}` is `X_{t-1}`-complete
    right
    rw [not_exists] at hA
    simp only [not_and, not_exists] at hA
    have hMlt : p.length - 1 < p.length := by
      have := hp.2.1
      have : 0 < p.length := List.length_pos_of_ne_nil this
      omega
    have hpq : p.length ≤ q.length := hpref.length_le
    have hMq : p.length - 1 < q.length := by omega
    have hpm : q[p.length - 1]'hMq = p[p.length - 1]'hMlt :=
      (hpref.getElem hMlt).symm
    have hpmA : p[p.length - 1]'hMlt ∈ wheelSystemA G z A₀ x t :=
      (hp.2.2.1 _ (List.getElem_mem hMlt)).1
    have hpmc : VertexComplete G (p[p.length - 1]'hMlt) (wheelSystemX x (t - 1)) :=
      Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
        (WheelSystemBasics.wheelSystemA_no_nbr hpmA)
        (hp.2.2.1 _ (List.getElem_mem hMlt)).2
        ((hp.2.2.2 (p.length - 1) hMlt).mpr (by omega))
    have hip : i ≤ p.length := by
      by_contra hcon
      exact hA (p.length - 1) (by omega) hMq (by rw [hpm]; exact hpmc)
    refine ⟨hip, ?_⟩
    have hxt1 := claim6_hub_not_complete_gap h hp hext hip hA hc5
    intro v hv
    have hsplit : (x (t + 1) :: q).take i = x (t + 1) :: q.take (i - 1) := by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp
    rw [hsplit] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hxt1
    · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
      have hklen : k < (q.take (i - 1)).length := hk
      simp only [List.length_take] at hklen
      have hkq : k < q.length := by omega
      have : q[k] = v := by
        rw [← hkv, List.getElem_take]
      rw [← this]
      exact hA k (by omega) hkq

omit [DecidableEq V] [Fintype V] in
/-- The counting-and-17.1 half of 21.2(8), printed p. 134.

PAPER: *"The path `z-x_t-S-p_k` is odd, and its ends are `X_{t−1}`-complete, so by 2.3 it
contains an odd number of `X_{t−1}`-complete edges.  Since `x_t` is not `X_{t−1}`-complete, all
these `X_{t−1}`-complete edges belong to `S` and hence to `C`, and there are no further
`X_{t−1}`-complete edges in `C`.  Thus an odd number of edges of `C` are `X_{t−1}`-complete,
and so by 2.3 there is exactly one, and exactly two `X_{t−1}`-complete vertices.  Since `p_k`
is `X_{t−1}`-complete, the second such vertex is the neighbour of `p_k` in `S`.  This therefore
does not belong to `A_{t−1}`, and so `k < m`, and `p_{k+1}` is the second `X_{t−1}`-complete
vertex of `C`.  By 2.10 applied to `C`, `X_{t−1}` contains a leap or hat, and in either case
some `x ∈ X_{t−1}` is nonadjacent to all of `x_t, x_{t+1}, p₁`, and adjacent to `p_k`.  Hence
`(V(C) \ {x_t, x_{t+1}}) ∪ {x}` (`= F` say) catches the triangle `{z, x_t, x_{t+1}}`; the only
neighbour of `z` in `F` is `x`; the only neighbour of `x_{t+1}` in `F` is `p₁`; and `x, p₁` are
nonadjacent, and are both nonadjacent to `x_t`, contrary to 17.1."*

The hole `C` of the paper is the list `S ++ (x_{t+1} :: p₁-⋯-p_{k−1}).reverse`, i.e. the cycle
`x_t-x_{t+1}-p₁-⋯-p_k-S-x_t` read from `x_t` along `S` first.  `hSc` is the sentence *"by (5),
some internal vertex of `S` is `X_{t−1}`-complete"*, which is proved in `claim8_hole_gap`. -/
theorem claim8_count [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p : List V} {k : ℕ}
    (hp : GoodPath G z A₀ x t p) (hk3 : 3 ≤ k) (hkm : k ≤ p.length) (_hkodd : Odd k)
    (hadj : G.Adj (x t) (x (t + 1)))
    (hnone : ∀ v ∈ p.take k, ¬ G.Adj (x t) v)
    {S : List V} (hS : IsPathFrom G S (x t) (p[k - 1]'(by omega)))
    (hSint : ∀ v ∈ SPGT.interior S,
      v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k)
    (hSeven : Even (pathLength S))
    (hSc : ∃ v ∈ SPGT.interior S, VertexComplete G v (wheelSystemX x (t - 1)))
    (hP : Thm212EndgameTools.PathFor211 G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hC : IsHoleList G (S ++ (x (t + 1) :: p.take (k - 1)).reverse)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hGF.1.1.1.1
  have hk1 : k - 1 < p.length := by omega
  have hppath : IsPathList G p := by
    have hh := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using hh
  have hpnd : p.Nodup := PathBasics.path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hpA1 : ∀ v ∈ p, v ∉ wheelSystemA G z A₀ x (t - 1) := fun v hv => (hp.2.2.1 v hv).2
  have hxt1p : ∀ (j : ℕ) (hj : j < p.length), G.Adj (x (t + 1)) (p[j]'hj) ↔ j = 0 := by
    intro j hj
    have hh := hp.1.2.2 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
    have h0 : (x (t + 1) :: p)[0]'(by simp) = x (t + 1) := rfl
    have hj1 : (x (t + 1) :: p)[j + 1]'(by simp only [List.length_cons]; omega) = p[j]'hj := rfl
    rw [h0, hj1] at hh
    rw [hh]; omega
  have hxtA : x t ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
  have hzAt : z ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
  have hdropidx : ∀ v ∈ p.drop k, ∃ (j : ℕ) (hj : j < p.length), k ≤ j ∧ (p[j]'hj) = v := by
    intro v hv
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    simp only [List.length_drop] at hj
    refine ⟨k + j, by omega, by omega, ?_⟩
    rw [← hjv, List.getElem_drop]
  have hRmem : ∀ v ∈ (x (t + 1) :: p.take (k - 1)).reverse,
      v = x (t + 1) ∨ ∃ (j : ℕ) (hj : j < p.length), j + 1 < k ∧ (p[j]'hj) = v := by
    intro v hv
    rcases List.mem_cons.mp (List.mem_reverse.mp hv) with he | hv'
    · exact Or.inl he
    · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv'
      simp only [List.length_take] at hj
      exact Or.inr ⟨j, by omega, by omega, by rw [← hjv, List.getElem_take]⟩
  have hSmem : ∀ v ∈ S, v = x t ∨ v = (p[k - 1]'hk1) ∨ v ∈ SPGT.interior S := by
    intro v hv
    rcases eq_or_ne v (x t) with he | h1
    · exact Or.inl he
    rcases eq_or_ne v (p[k - 1]'hk1) with he | h2
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ((PathBasics.mem_interior_iff_of_pathFrom hS).mpr ⟨hv, h1, h2⟩))
  have hznep : ∀ (j : ℕ) (hj : j < p.length), z ≠ (p[j]'hj) :=
    fun j hj he => hzAt (he ▸ hpA _ (List.getElem_mem hj))
  have hzxt1ne : z ≠ x (t + 1) := fun he => (hws.2.2.1 (t + 1) le_rfl).2 he.symm
  have hxt1notp : ∀ (j : ℕ) (hj : j < p.length), x (t + 1) ≠ (p[j]'hj) :=
    fun j hj he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
      (he ▸ hpA _ (List.getElem_mem hj))
  have hxnotA : ∀ (j : ℕ), j ≤ t - 1 → x j ∉ wheelSystemA G z A₀ x t :=
    fun j hj => Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega)
  -- vertices of `C` are outside `X_{t-1}`
  have hXout : ∀ w ∈ (S ++ (x (t + 1) :: p.take (k - 1)).reverse),
      w ∉ wheelSystemX x (t - 1) := by
    intro w hw hwX
    obtain ⟨j, hj, rfl⟩ := hwX
    rcases List.mem_append.mp hw with hw | hw
    · rcases hSmem _ hw with he | he | he
      · have := hws.2.1 j (by omega) t (by omega) he
        omega
      · exact hxnotA j hj (he ▸ hpA _ (List.getElem_mem hk1))
      · rcases hSint _ he with hh | hh
        · exact hxnotA j hj (WheelSystemBasics.wheelSystemA_mono (by omega) hh)
        · exact hxnotA j hj (hpA _ (List.mem_of_mem_drop hh))
    · rcases hRmem _ hw with he | ⟨j', hj', hj'k, he⟩
      · have := hws.2.1 j (by omega) (t + 1) le_rfl he
        omega
      · exact hxnotA j hj (he ▸ hpA _ (List.getElem_mem hj'))
  -- the vertices of the `R`-part of `C` are not `X_{t-1}`-complete
  have hxtnc : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.2.2.2.2.2.1 t (by omega) (by omega)
  have hRnc : ∀ w ∈ (x (t + 1) :: p.take (k - 1)).reverse,
      ¬ VertexComplete G w (wheelSystemX x (t - 1)) := by
    intro w hw hwc
    have hmem : w ∈ (z :: x (t + 1) :: p.take k) := by
      rcases hRmem w hw with he | ⟨j, hj, hjk, he⟩
      · exact he ▸ List.mem_cons_of_mem _ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        have hlt : j < (p.take k).length := by simp only [List.length_take]; omega
        have hh := List.getElem_mem hlt
        rw [List.getElem_take] at hh
        exact he ▸ hh
    rcases (hP.completeEnds w hmem).mp hwc with he | he <;>
      rcases hRmem w hw with hf | ⟨j, hj, hjk, hf⟩
    · exact hzxt1ne (he.symm.trans hf)
    · exact hznep j hj (he.symm.trans hf.symm)
    · exact hxt1notp (k - 1) hk1 (hf.symm.trans he)
    · have := hpnd.getElem_inj_iff.mp (hf.trans he)
      omega
  -- the odd path `z-x_t-S-p_k`
  have hzc : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro u ⟨j, hj, rfl⟩
    exact hws.2.2.2.2.2.2 j (by omega)
  have hpkmem : (p[k - 1]'hk1) ∈ (z :: x (t + 1) :: p.take k) := by
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    have hlt : k - 1 < (p.take k).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  have hpkc : VertexComplete G (p[k - 1]'hk1) (wheelSystemX x (t - 1)) :=
    (hP.completeEnds _ hpkmem).mpr (Or.inr rfl)
  have hSA : ∀ v ∈ S, v ≠ x t → v ∈ wheelSystemA G z A₀ x t := by
    intro v hv hvne
    rcases hSmem v hv with he | he | he
    · exact absurd he hvne
    · exact he ▸ hpA _ (List.getElem_mem hk1)
    · rcases hSint _ he with hh | hh
      · exact WheelSystemBasics.wheelSystemA_mono (by omega) hh
      · exact hpA _ (List.mem_of_mem_drop hh)
  have hzS : z ∉ S := by
    intro hz
    rcases eq_or_ne z (x t) with he | hne
    · exact (hws.2.2.1 t (by omega)).2 he.symm
    · exact hzAt (hSA z hz hne)
  have hzadjS : ∀ v ∈ S, v ≠ x t → ¬ G.Adj z v :=
    fun v hv hne => WheelSystemBasics.wheelSystemA_no_nbr (hSA v hv hne)
  have hzxt : G.Adj z (x t) := hws.2.2.2.2.2.2 t (by omega)
  have hL : IsPathFrom G (z :: S) z (p[k - 1]'hk1) :=
    PathAttach.isPathFrom_cons hS hzxt hzS hzadjS
  have hSpos : 0 < S.length := PathBasics.path_length_pos hS.1
  have hLodd : Odd (pathLength (z :: S)) := by
    have h1 : pathLength (z :: S) = pathLength S + 1 := by
      rw [PathBasics.pathLength_cons, PathBasics.pathLength_eq]; omega
    obtain ⟨d, hd⟩ := hSeven
    exact ⟨d, by omega⟩
  have hS0 : S[0]'hSpos = x t := PathBasics.getElem_zero_of_head? hS.2.1 hSpos
  have hznbr : ∀ v ∈ (z :: S), G.Adj z v → v = x t := by
    intro v hv hadjv
    obtain ⟨n, hn, hnv⟩ := List.getElem_of_mem hv
    have h0 : (z :: S)[0]'(by simp) = z := rfl
    rw [← hnv] at hadjv ⊢
    rw [← h0] at hadjv
    have hdd := (PathBasics.path_adj_iff hL.1 (by simp) hn).mp hadjv
    have hn1 : n = 1 := by simp only [List.length_cons] at hn; omega
    rw [HoleArithmetic.getElem_congr_idx (z :: S) hn
      (show 1 < (z :: S).length by simp only [List.length_cons]; omega) hn1]
    exact hS0
  have hLXout : ∀ w ∈ (z :: S), w ∉ wheelSystemX x (t - 1) := by
    intro w hw hwX
    obtain ⟨j, hj, rfl⟩ := hwX
    rcases List.mem_cons.mp hw with he | he
    · exact (hws.2.2.1 j (by omega)).2 he
    · rcases eq_or_ne (x j) (x t) with hf | hf
      · have := hws.2.1 j (by omega) t (by omega) hf
        omega
      · exact hxnotA j hj (hSA _ he hf)
  have hXanti : AnticonnectedSet G (wheelSystemX x (t - 1)) :=
    Thm203Prelim.anticonnected_wheelSystemX hws (t - 1) (by omega)
  have h23L := (PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_3 G hBerge (wheelSystemX x (t - 1))
    hXanti (z :: S) (Or.inl hL.1) hLXout).1 (z :: S) z (p[k - 1]'hk1)
    (Or.inl ⟨hL.1, List.infix_refl _⟩) hL hzc hpkc
  obtain ⟨w0, hw0int, hw0c⟩ := hSc
  have hw0S : w0 ∈ S := PathBasics.interior_subset hw0int
  have hw0ne : w0 ≠ z := fun he => hzS (he ▸ hw0S)
  have hw0nepk : w0 ≠ (p[k - 1]'hk1) :=
    ((PathBasics.mem_interior_iff_of_pathFrom hS).mp hw0int).2.2
  have hLcount : {e : Sym2 V | ∃ u ∈ (z :: S), ∃ v ∈ (z :: S), e = s(u, v) ∧
      EdgeComplete G (wheelSystemX x (t - 1)) u v}.ncard % 2 = 1 := by
    rcases h23L with hcnt | honly
    · rw [hcnt]
      obtain ⟨d, hd⟩ := hLodd
      omega
    · exact absurd (honly w0 (List.mem_cons_of_mem _ hw0S) hw0c)
        (fun hc => hc.elim hw0ne hw0nepk)
  -- the complete edges of `C` are exactly the complete edges of `z-x_t-S-p_k`
  have hCcompS : ∀ w ∈ (S ++ (x (t + 1) :: p.take (k - 1)).reverse),
      VertexComplete G w (wheelSystemX x (t - 1)) → w ∈ S := by
    intro w hw hwc
    rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact absurd hwc (hRnc w hw)
  have hEeq : {e : Sym2 V | ∃ u ∈ (z :: S), ∃ v ∈ (z :: S), e = s(u, v) ∧
        EdgeComplete G (wheelSystemX x (t - 1)) u v}
      = {e : Sym2 V | ∃ u ∈ (S ++ (x (t + 1) :: p.take (k - 1)).reverse),
        ∃ v ∈ (S ++ (x (t + 1) :: p.take (k - 1)).reverse), e = s(u, v) ∧
        EdgeComplete G (wheelSystemX x (t - 1)) u v} := by
    ext e
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hedge⟩
      have hune : u ≠ z := by
        rintro rfl
        exact hxtnc ((hznbr v hv hedge.1) ▸ hedge.2.2)
      have hvne : v ≠ z := by
        rintro rfl
        exact hxtnc ((hznbr u hu hedge.1.symm) ▸ hedge.2.1)
      exact ⟨u, List.mem_append_left _ ((List.mem_cons.mp hu).resolve_left hune),
        v, List.mem_append_left _ ((List.mem_cons.mp hv).resolve_left hvne), rfl, hedge⟩
    · rintro ⟨u, hu, v, hv, rfl, hedge⟩
      exact ⟨u, List.mem_cons_of_mem _ (hCcompS u hu hedge.2.1),
        v, List.mem_cons_of_mem _ (hCcompS v hv hedge.2.2), rfl, hedge⟩
  -- so by 2.3 applied to the hole, `C` has exactly two `X_{t-1}`-complete vertices
  have h23C := (PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_3 G hBerge (wheelSystemX x (t - 1))
    hXanti _ (Or.inr hC) hXout).2 hC
  obtain ⟨a, b, hab, habne, habadj⟩ : ∃ a b : V,
      {w : V | w ∈ (S ++ (x (t + 1) :: p.take (k - 1)).reverse) ∧
        VertexComplete G w (wheelSystemX x (t - 1))} = {a, b} ∧ a ≠ b ∧ G.Adj a b := by
    rcases h23C with heven | hres
    · exfalso
      rw [← hEeq] at heven
      obtain ⟨d, hd⟩ := heven
      omega
    · exact hres
  set C : List V := S ++ (x (t + 1) :: p.take (k - 1)).reverse with hCdef
  have hp0 : (0 : ℕ) < p.length := by omega
  have hxtC : x t ∈ C := List.mem_append_left _ (PathBasics.head_mem hS.2.1)
  have hxt1C : x (t + 1) ∈ C :=
    List.mem_append_right _ (List.mem_reverse.mpr List.mem_cons_self)
  have hp0C : (p[0]'hp0) ∈ C := by
    refine List.mem_append_right _ (List.mem_reverse.mpr (List.mem_cons_of_mem _ ?_))
    have hlt : (0 : ℕ) < (p.take (k - 1)).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  have hmemab : ∀ w ∈ C, VertexComplete G w (wheelSystemX x (t - 1)) → w = a ∨ w = b := by
    intro w hw hwc
    have hh : w ∈ ({a, b} : Set V) := by rw [← hab]; exact ⟨hw, hwc⟩
    simpa using hh
  have habmem : ∀ w : V, (w = a ∨ w = b) →
      w ∈ C ∧ VertexComplete G w (wheelSystemX x (t - 1)) := by
    intro w hw
    have hh : w ∈ ({a, b} : Set V) := by rcases hw with rfl | rfl <;> simp
    rw [← hab] at hh
    exact hh
  have hxtnab : ∀ w : V, (w = a ∨ w = b) → w ≠ x t :=
    fun w hw he => hxtnc (he ▸ (habmem w hw).2)
  have hxt1nab : ∀ w : V, (w = a ∨ w = b) → w ≠ x (t + 1) := by
    intro w hw he
    exact hRnc _ (List.mem_reverse.mpr List.mem_cons_self) (he ▸ (habmem w hw).2)
  have hp0nab : ∀ w : V, (w = a ∨ w = b) → w ≠ (p[0]'hp0) := by
    intro w hw he
    refine hRnc _ (List.mem_reverse.mpr (List.mem_cons_of_mem _ ?_)) (he ▸ (habmem w hw).2)
    have hlt : (0 : ℕ) < (p.take (k - 1)).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  -- neither `x_{t+1}` nor `p₁` has a neighbour among the two complete vertices
  have hnoab : ∀ w : V, (w = a ∨ w = b) →
      ¬ G.Adj (x (t + 1)) w ∧ ¬ G.Adj (p[0]'hp0) w := by
    intro w hw
    obtain ⟨hwC, hwc⟩ := habmem w hw
    have hwS : w ∈ S := hCcompS w hwC hwc
    rcases hSmem w hwS with he | he | he
    · exact absurd he (hxtnab w hw)
    · subst he
      refine ⟨fun hadj => ?_, fun hadj => ?_⟩
      · exact absurd ((hxt1p (k - 1) hk1).mp hadj) (by omega)
      · have := (hppath.2.2 0 (k - 1) hp0 hk1).mp hadj
        omega
    · rcases hSint _ he with hh | hh
      · refine ⟨fun hadj => hxt1A w hh hadj, fun hadj => ?_⟩
        exact (hp.2.2.2 0 hp0).not.mpr (by omega) ⟨w, hh, hadj⟩
      · obtain ⟨j, hj, hkj, rfl⟩ := hdropidx _ hh
        refine ⟨fun hadj => ?_, fun hadj => ?_⟩
        · exact absurd ((hxt1p j hj).mp hadj) (by omega)
        · have := (hppath.2.2 0 j hp0 hj).mp hadj
          omega
  -- 2.10 applied to `C`
  have hSlen3 : 3 ≤ S.length := by
    refine MinimalConnectedIsPath.three_le_length_of_not_adj hS ?_ ?_
    · intro he
      exact hxtA (he ▸ hpA _ (List.getElem_mem hk1))
    · refine hnone _ ?_
      have hlt : k - 1 < (p.take k).length := by simp only [List.length_take]; omega
      have hh := List.getElem_mem hlt
      rwa [List.getElem_take] at hh
  have hClen : C.length = S.length + k := by
    simp only [hCdef, List.length_append, List.length_reverse, List.length_cons,
      List.length_take]
    omega
  have hCbig : 4 < holeLength C := by simp only [holeLength, hClen]; omega
  have h210 := PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_10 G hBerge (wheelSystemX x (t - 1))
    hXanti C hC hXout hCbig a b (habmem a (Or.inl rfl)).1 (habmem b (Or.inr rfl)).1 habadj
    (habmem a (Or.inl rfl)).2 (habmem b (Or.inr rfl)).2 hmemab
  have hCnd : C.Nodup := hC.2.1
  have hXne : ∀ (c : V), c ∈ wheelSystemX x (t - 1) → ∀ w ∈ C, c ≠ w :=
    fun c hc w hw he => hXout w hw (he ▸ hc)
  have hgood : ∃ hh ∈ wheelSystemX x (t - 1), (G.Adj hh a ∨ G.Adj hh b) ∧
      ¬ G.Adj hh (x t) ∧ ¬ G.Adj hh (x (t + 1)) ∧ ¬ G.Adj hh (p[0]'hp0) := by
    rcases h210 with ⟨hh, hhX, hhat⟩ | ⟨c, hcX, d, hdX, hlp⟩
    · exact ⟨hh, hhX, Or.inl hhat.2.2.2.2.1,
        hhat.2.2.2.2.2.2 _ hxtC (fun he => hxtnab a (Or.inl rfl) he.symm)
          (fun he => hxtnab b (Or.inr rfl) he.symm),
        hhat.2.2.2.2.2.2 _ hxt1C (fun he => hxt1nab a (Or.inl rfl) he.symm)
          (fun he => hxt1nab b (Or.inr rfl) he.symm),
        hhat.2.2.2.2.2.2 _ hp0C (fun he => hp0nab a (Or.inl rfl) he.symm)
          (fun he => hp0nab b (Or.inr rfl) he.symm)⟩
    · have hbridge : ∀ (u v e w : V), e ≠ u → e ≠ v →
          ((G.deleteEdges {s(u, v)}).Adj e w ↔ G.Adj e w) := by
        intro u v e w heu hev
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact heu h1
        · exact hev h1
      have key : ∀ (u v : V), (u = a ∨ u = b) → (v = a ∨ v = b) →
          IsLeapForHole G C u v c d →
          (∀ w ∈ C, w ≠ u → w ≠ v → G.Adj c w → G.Adj w v) ∧
          (∀ w ∈ C, w ≠ u → w ≠ v → G.Adj d w → G.Adj w u) ∧
          (∀ w ∈ C, ∀ w' ∈ C, w ≠ u → w ≠ v → w' ≠ u → w' ≠ v →
            G.Adj c w → G.Adj d w' → w ≠ w') ∧ (G.Adj c u ∧ G.Adj d u) := by
        rintro u v hu hv ⟨-, idx, hhead, hlast, hlpath⟩
        obtain ⟨hDpath, hDlen2, hcdne, -, hAdjc, hAdjd⟩ := hlpath
        have hDlen : (C.rotate idx).length = C.length := List.length_rotate ..
        have hDnd : (C.rotate idx).Nodup := List.nodup_rotate.mpr hCnd
        have hCl6 : 6 ≤ C.length := by rw [hClen]; omega
        have hD0 : (C.rotate idx)[0]'(by omega) = v :=
          PathBasics.getElem_zero_of_head? hhead (by omega)
        have hDl : (C.rotate idx)[(C.rotate idx).length - 1]'(by omega) = u :=
          PathBasics.getElem_last_of_getLast? hlast (by omega)
        have hcu : c ≠ u := hXne c hcX u (habmem u hu).1
        have hcv : c ≠ v := hXne c hcX v (habmem v hv).1
        have hdu : d ≠ u := hXne d hdX u (habmem u hu).1
        have hdv : d ≠ v := hXne d hdX v (habmem v hv).1
        have hidx1 : ∀ w ∈ C, w ≠ u → w ≠ v → G.Adj c w →
            ∃ hh : 1 < (C.rotate idx).length, w = (C.rotate idx)[1]'hh := by
          intro w hw hwu hwv hadj
          obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (List.mem_rotate.mpr hw)
          have hh := (hAdjc n hn).mp
            ((hbridge u v c _ hcu hcv).mpr (by rw [hnw]; exact hadj))
          have hn1 : n = 1 := by
            rcases hh with h0 | h1 | h2
            · exact absurd (by rw [← hnw,
                HoleArithmetic.getElem_congr_idx _ hn (by omega) h0]; exact hD0) hwv
            · exact h1
            · exact absurd (by rw [← hnw,
                HoleArithmetic.getElem_congr_idx _ hn (by omega) h2]; exact hDl) hwu
          exact ⟨by omega, by rw [← hnw,
            HoleArithmetic.getElem_congr_idx _ hn (show 1 < _ by omega) hn1]⟩
        have hidx2 : ∀ w ∈ C, w ≠ u → w ≠ v → G.Adj d w →
            ∃ hh : (C.rotate idx).length - 2 < (C.rotate idx).length,
              w = (C.rotate idx)[(C.rotate idx).length - 2]'hh := by
          intro w hw hwu hwv hadj
          obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (List.mem_rotate.mpr hw)
          have hh := (hAdjd n hn).mp
            ((hbridge u v d _ hdu hdv).mpr (by rw [hnw]; exact hadj))
          have hn1 : n = (C.rotate idx).length - 2 := by
            rcases hh with h0 | h1 | h2
            · exact absurd (by rw [← hnw,
                HoleArithmetic.getElem_congr_idx _ hn (by omega) h0]; exact hD0) hwv
            · exact h1
            · exact absurd (by rw [← hnw,
                HoleArithmetic.getElem_congr_idx _ hn (by omega) h2]; exact hDl) hwu
          exact ⟨by omega, by rw [← hnw,
            HoleArithmetic.getElem_congr_idx _ hn (show _ - 2 < _ by omega) hn1]⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro w hw hwu hwv hadj
          obtain ⟨hh, hwe⟩ := hidx1 w hw hwu hwv hadj
          have hadj01 := PathBasics.path_adj_succ hDpath (i := 0) (by omega)
          rw [hD0, HoleArithmetic.getElem_congr_idx _
            (show 0 + 1 < (C.rotate idx).length by omega) hh rfl] at hadj01
          rw [hwe]
          exact ((SimpleGraph.deleteEdges_adj.mp hadj01).1).symm
        · intro w hw hwu hwv hadj
          obtain ⟨hh, hwe⟩ := hidx2 w hw hwu hwv hadj
          have hadj01 := PathBasics.path_adj_succ hDpath
            (i := (C.rotate idx).length - 2) (by omega)
          rw [HoleArithmetic.getElem_congr_idx _
            (show (C.rotate idx).length - 2 + 1 < (C.rotate idx).length by omega)
            (show (C.rotate idx).length - 1 < (C.rotate idx).length by omega) (by omega),
            hDl] at hadj01
          rw [hwe]
          exact (SimpleGraph.deleteEdges_adj.mp hadj01).1
        · intro w hw w' hw' hwu hwv hw'u hw'v hadj hadj' he
          obtain ⟨hh, hwe⟩ := hidx1 w hw hwu hwv hadj
          obtain ⟨hh', hwe'⟩ := hidx2 w' hw' hw'u hw'v hadj'
          rw [hwe, hwe'] at he
          have := hDnd.getElem_inj_iff.mp he
          omega
        · have hq := (hAdjc ((C.rotate idx).length - 1) (by omega)).mpr
            (Or.inr (Or.inr rfl))
          rw [hDl] at hq
          exact (hbridge u v c _ hcu hcv).mp hq
        · have hq := (hAdjd ((C.rotate idx).length - 1) (by omega)).mpr
            (Or.inr (Or.inr rfl))
          rw [hDl] at hq
          exact (hbridge u v d _ hdu hdv).mp hq
      have hcase : ∀ (u v : V), (u = a ∨ u = b) → (v = a ∨ v = b) →
          IsLeapForHole G C u v c d → ∃ hh ∈ wheelSystemX x (t - 1),
            (G.Adj hh a ∨ G.Adj hh b) ∧
            ¬ G.Adj hh (x t) ∧ ¬ G.Adj hh (x (t + 1)) ∧ ¬ G.Adj hh (p[0]'hp0) := by
        intro u v hu hv hlk
        obtain ⟨kA, kB, kC, kD1, kD2⟩ := key u v hu hv hlk
        have hxt1u : x (t + 1) ≠ u := fun he => hxt1nab u hu he.symm
        have hxt1v : x (t + 1) ≠ v := fun he => hxt1nab v hv he.symm
        have hp0u : (p[0]'hp0) ≠ u := fun he => hp0nab u hu he.symm
        have hp0v : (p[0]'hp0) ≠ v := fun he => hp0nab v hv he.symm
        have hxtu : x t ≠ u := fun he => hxtnab u hu he.symm
        have hxtv : x t ≠ v := fun he => hxtnab v hv he.symm
        have hc1 : ¬ G.Adj c (x (t + 1)) := fun hadj =>
          (hnoab v hv).1 (kA _ hxt1C hxt1u hxt1v hadj)
        have hc2 : ¬ G.Adj c (p[0]'hp0) := fun hadj =>
          (hnoab v hv).2 (kA _ hp0C hp0u hp0v hadj)
        have hd1 : ¬ G.Adj d (x (t + 1)) := fun hadj =>
          (hnoab u hu).1 (kB _ hxt1C hxt1u hxt1v hadj)
        have hd2 : ¬ G.Adj d (p[0]'hp0) := fun hadj =>
          (hnoab u hu).2 (kB _ hp0C hp0u hp0v hadj)
        have hua : ∀ e : V, G.Adj e u → (G.Adj e a ∨ G.Adj e b) := by
          intro e he
          rcases hu with hf | hf
          · exact Or.inl (hf ▸ he)
          · exact Or.inr (hf ▸ he)
        by_cases hcxt : G.Adj c (x t)
        · exact ⟨d, hdX, hua d kD2, fun hdxt =>
            kC (x t) hxtC (x t) hxtC hxtu hxtv hxtu hxtv hcxt hdxt rfl, hd1, hd2⟩
        · exact ⟨c, hcX, hua c kD1, hcxt, hc1, hc2⟩
      rcases hlp with hl | hl
      · exact hcase a b (Or.inl rfl) (Or.inr rfl) hl
      · exact hcase b a (Or.inr rfl) (Or.inl rfl) hl
  -- 17.1: `F = (V(C) \ {x_t, x_{t+1}}) ∪ {x}` catches the triangle `{z, x_t, x_{t+1}}`
  obtain ⟨hh, hhX, hhab, hhxt, hhxt1, hhp0⟩ := hgood
  have hSnd : S.Nodup := PathBasics.path_nodup hS.1
  have hdrop1 : ∀ w : V, w ∈ S → w ≠ x t → w ∈ S.drop 1 := by
    intro w hw hne
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hw
    have hn0 : n ≠ 0 := by
      intro he
      exact hne (by rw [← hnw, HoleArithmetic.getElem_congr_idx S hn hSpos he, hS0])
    have hlt : n - 1 < (S.drop 1).length := by simp only [List.length_drop]; omega
    have hq := List.getElem_mem hlt
    rw [List.getElem_drop, HoleArithmetic.getElem_congr_idx S
      (show 1 + (n - 1) < S.length by omega) hn (by omega), hnw] at hq
    exact hq
  have hdrop1' : ∀ w ∈ S.drop 1, w ∈ S ∧ w ≠ x t := by
    intro w hw
    refine ⟨List.mem_of_mem_drop hw, ?_⟩
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hn
    rw [List.getElem_drop] at hnw
    intro he
    have := hSnd.getElem_inj_iff.mp (hnw.trans (he.trans hS0.symm))
    omega
  have htk : ∀ w ∈ p.take (k - 1),
      ∃ (j : ℕ) (hj : j < p.length), j + 1 < k ∧ (p[j]'hj) = w := by
    intro w hw
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
    simp only [List.length_take] at hj
    exact ⟨j, by omega, by omega, by rw [← hjw, List.getElem_take]⟩
  have htkmem : ∀ (j : ℕ) (hj : j < p.length), j + 1 < k → (p[j]'hj) ∈ p.take (k - 1) := by
    intro j hj hjk
    have hlt : j < (p.take (k - 1)).length := by simp only [List.length_take]; omega
    have hq := List.getElem_mem hlt
    rwa [List.getElem_take] at hq
  have hp0take : (p[0]'hp0) ∈ p.take (k - 1) := htkmem 0 hp0 (by omega)
  have hnonetk : ∀ w ∈ p.take (k - 1), ¬ G.Adj (x t) w := by
    intro w hw
    obtain ⟨j, hj, hjk, hjw⟩ := htk w hw
    refine hjw ▸ hnone _ ?_
    have hlt : j < (p.take k).length := by simp only [List.length_take]; omega
    have hq := List.getElem_mem hlt
    rwa [List.getElem_take] at hq
  have hxt1noS : ∀ w ∈ S.drop 1, ¬ G.Adj (x (t + 1)) w := by
    intro w hw hadjw
    obtain ⟨hwS, hwne⟩ := hdrop1' w hw
    rcases hSmem w hwS with he | he | he
    · exact hwne he
    · have : G.Adj (x (t + 1)) (p[k - 1]'hk1) := by rw [← he]; exact hadjw
      exact absurd ((hxt1p (k - 1) hk1).mp this) (by omega)
    · rcases hSint _ he with hq | hq
      · exact hxt1A w hq hadjw
      · obtain ⟨j, hj, hkj, hjw⟩ := hdropidx _ hq
        have : G.Adj (x (t + 1)) (p[j]'hj) := by rw [hjw]; exact hadjw
        exact absurd ((hxt1p j hj).mp this) (by omega)
  have hzno : ∀ w : V, (w ∈ S.drop 1 ∨ w ∈ p.take (k - 1)) → ¬ G.Adj z w := by
    rintro w (hw | hw)
    · obtain ⟨hwS, hwne⟩ := hdrop1' w hw
      exact WheelSystemBasics.wheelSystemA_no_nbr (hSA w hwS hwne)
    · obtain ⟨j, hj, hjk, hjw⟩ := htk w hw
      exact WheelSystemBasics.wheelSystemA_no_nbr (hjw ▸ hpA _ (List.getElem_mem hj))
  set F : Set V := ({v : V | v ∈ S.drop 1} ∪ {v : V | v ∈ p.take (k - 1)}) ∪ {hh}
    with hFdef
  set T : Set V := ({z, x t, x (t + 1)} : Set V) with hTdef
  have hzxt1 : G.Adj z (x (t + 1)) := hws.2.2.2.2.2.2 (t + 1) le_rfl
  have hzhh : G.Adj z hh := hzc hh hhX
  have hhxtne : hh ≠ x t := by
    obtain ⟨j, hj, rfl⟩ := hhX
    intro he
    have := hws.2.1 j (by omega) t (by omega) he
    omega
  have hhxt1ne : hh ≠ x (t + 1) := by
    obtain ⟨j, hj, rfl⟩ := hhX
    intro he
    have := hws.2.1 j (by omega) (t + 1) le_rfl he
    omega
  have hhzne : hh ≠ z := by
    obtain ⟨j, hj, rfl⟩ := hhX
    exact (hws.2.2.1 j (by omega)).2
  have hpkS : (p[k - 1]'hk1) ∈ S := PathBasics.getLast_mem hS.2.2
  have hpkxt : (p[k - 1]'hk1) ≠ x t := fun he => hxtA (he ▸ hpA _ (List.getElem_mem hk1))
  have hFmem : ∀ w ∈ F, w ∈ S.drop 1 ∨ w ∈ p.take (k - 1) ∨ w = hh := by
    rintro w ((hw | hw) | hw)
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr hw)
  have hS1 : 1 < S.length := by omega
  have hSsecond : (S[1]'hS1) ∈ S.drop 1 := hdrop1 _ (List.getElem_mem hS1) (by
    intro he
    have := hSnd.getElem_inj_iff.mp (he.trans hS0.symm)
    omega)
  have hxtS1 : G.Adj (x t) (S[1]'hS1) := by
    have hq := PathBasics.path_adj_succ hS.1 (i := 0) (by omega)
    rw [hS0, HoleArithmetic.getElem_congr_idx S (show 0 + 1 < S.length by omega) hS1 rfl] at hq
    exact hq
  have hxt1p0 : G.Adj (x (t + 1)) (p[0]'hp0) := (hxt1p 0 hp0).mpr rfl
  have hFcon : ConnectedSet G F := by
    refine ConnectedSetUnionAttach.connectedSet_union_singleton ?_ ?_
    · refine ConnectedSetUnionAttach.connectedSet_union
        (InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
          (PathBasics.isPathList_drop hS.1 (k := 1) (by omega)))
        (InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
          (PathBasics.isPathList_take hppath (k := k - 1) (by omega)))
        (Or.inr ⟨p[k - 1]'hk1, hdrop1 _ hpkS hpkxt, p[k - 2]'(by omega),
          htkmem (k - 2) (by omega) (by omega), ?_⟩)
      have hq := PathBasics.path_adj_succ hppath (i := k - 2) (by omega)
      rw [HoleArithmetic.getElem_congr_idx p (show k - 2 + 1 < p.length by omega)
        hk1 (by omega)] at hq
      exact hq.symm
    · rcases hhab with hq | hq
      · exact ⟨a, Or.inl (hdrop1 a (hCcompS a (habmem a (Or.inl rfl)).1
          (habmem a (Or.inl rfl)).2) (hxtnab a (Or.inl rfl))), hq⟩
      · exact ⟨b, Or.inl (hdrop1 b (hCcompS b (habmem b (Or.inr rfl)).1
          (habmem b (Or.inr rfl)).2) (hxtnab b (Or.inr rfl))), hq⟩
  have hFdisj : Disjoint F T := by
    rw [Set.disjoint_left]
    intro w hwF hwT
    simp only [hTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hwT
    have hkey : w = z ∨ w = x t ∨ w = x (t + 1) := hwT
    rcases hFmem w hwF with hw | hw | he
    · obtain ⟨hwS, hwne⟩ := hdrop1' w hw
      rcases hkey with hf | hf | hf
      · exact hzS (hf ▸ hwS)
      · exact hwne hf
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
          (hf ▸ hSA w hwS hwne)
    · obtain ⟨j, hj, hjk, hjw⟩ := htk w hw
      have hwA : w ∈ wheelSystemA G z A₀ x t := hjw ▸ hpA _ (List.getElem_mem hj)
      rcases hkey with hf | hf | hf
      · exact hzAt (hf ▸ hwA)
      · exact hxtA (hf ▸ hwA)
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl (hf ▸ hwA)
    · rcases hkey with hf | hf | hf
      · exact hhzne (he.symm.trans hf)
      · exact hhxtne (he.symm.trans hf)
      · exact hhxt1ne (he.symm.trans hf)
  have hTri : IsTriangle G T := by
    refine ⟨Set.ncard_eq_three.mpr ⟨z, x t, x (t + 1), hzxt.ne, hzxt1.ne, hadj.ne, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [hTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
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
  have hFcatch : Catches G F T := by
    refine ⟨hTri, hFcon, hFdisj, ?_⟩
    intro a' ha'
    simp only [hTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact ⟨hh, Or.inr rfl, hzhh⟩
    · exact ⟨S[1]'hS1, Or.inl (Or.inl hSsecond), hxtS1⟩
    · exact ⟨p[0]'hp0, Or.inl (Or.inr hp0take), hxt1p0⟩
  have hunique : ∀ w ∈ F, G.Adj z w → w = hh := by
    intro w hwF hadjw
    rcases hFmem w hwF with hw | hw | he
    · exact absurd hadjw (hzno w (Or.inl hw))
    · exact absurd hadjw (hzno w (Or.inr hw))
    · exact he
  have hcommon : ∀ w ∈ F, G.Adj hh w → ¬ G.Adj (x (t + 1)) w := by
    intro w hwF hadjw hadj2
    rcases hFmem w hwF with hw | hw | he
    · exact hxt1noS w hw hadj2
    · obtain ⟨j, hj, hjk, hjw⟩ := htk w hw
      have hj0 : j = 0 := (hxt1p j hj).mp (by rw [hjw]; exact hadj2)
      refine hhp0 ?_
      rw [HoleArithmetic.getElem_congr_idx p hp0 hj hj0.symm, hjw]
      exact hadjw
    · exact G.irrefl (he ▸ hadjw)
  have honesub : ∀ (w c : V), (∀ a' ∈ T, G.Adj w a' → a' = c) →
      (G.neighborSet w ∩ T).ncard ≤ 1 := by
    intro w c hsub
    have hss : (G.neighborSet w ∩ T) ⊆ ({c} : Set V) := by
      rintro a' ⟨ha1, ha2⟩
      exact hsub a' ha2 ha1
    calc (G.neighborSet w ∩ T).ncard ≤ ({c} : Set V).ncard :=
          Set.ncard_le_ncard hss (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
  have hone : ∀ w ∈ F, (G.neighborSet w ∩ T).ncard ≤ 1 := by
    intro w hwF
    rcases hFmem w hwF with hw | hw | he
    · refine honesub _ (x t) ?_
      intro a' ha' hadjw
      simp only [hTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
      rcases ha' with rfl | rfl | rfl
      · exact absurd hadjw.symm (hzno w (Or.inl hw))
      · rfl
      · exact absurd hadjw.symm (hxt1noS w hw)
    · obtain ⟨j, hj, hjk, hjw⟩ := htk w hw
      by_cases hj0 : j = 0
      · refine honesub _ (x (t + 1)) ?_
        intro a' ha' hadjw
        simp only [hTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact absurd hadjw.symm (hzno w (Or.inr hw))
        · exact absurd hadjw.symm (hnonetk w hw)
        · rfl
      · refine honesub _ (x t) ?_
        intro a' ha' hadjw
        simp only [hTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact absurd hadjw.symm (hzno w (Or.inr hw))
        · rfl
        · exact absurd ((hxt1p j hj).mp (by rw [hjw]; exact hadjw.symm)) hj0
    · refine honesub _ z ?_
      intro a' ha' hadjw
      simp only [hTdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
      rcases ha' with rfl | rfl | rfl
      · rfl
      · exact absurd (by rw [← he]; exact hadjw) hhxt
      · exact absurd (by rw [← he]; exact hadjw) hhxt1
  exact Thm212Claim3Tools.catch_obstruction hGF (F := F) (T := T) (u := z)
    (v := x (t + 1)) (z := hh) hFcatch (by simp [hTdef]) (by simp [hTdef]) hzxt1.ne
    hunique hcommon hone

omit [DecidableEq V] [Fintype V] in
/-- The hole argument inside 21.2(8), printed p. 134.

PAPER: *"Let `S` be a path between `x_t, p_k` with interior in `A_{t−1} ∪ {p_{k+1},…,p_m}`,
and let `C` be the hole `x_t-x_{t+1}-p₁-⋯-p_k-S-x_t`.  Since `C` is even and `k` is odd, it
follows that `S` is even, and so by (5), some internal vertex of `S` is `X_{t−1}`-complete.
The path `z-x_t-S-p_k` is odd, and its ends are `X_{t−1}`-complete, so by 2.3 it contains an
odd number of `X_{t−1}`-complete edges. … By 2.10 applied to `C`, `X_{t−1}` contains a leap or
hat, and in either case some `x ∈ X_{t−1}` is nonadjacent to all of `x_t, x_{t+1}, p₁`, and
adjacent to `p_k`.  Hence `(V(C) \ {x_t, x_{t+1}}) ∪ {x}` (`= F` say) catches the triangle
`{z, x_t, x_{t+1}}`; the only neighbour of `z` in `F` is `x`; the only neighbour of `x_{t+1}`
in `F` is `p₁`; and `x, p₁` are nonadjacent, and are both nonadjacent to `x_t`, contrary to
17.1."*

`hnone` is the assumption for contradiction of (8), and `hadj` is the sentence *"From the
definition of `i` it follows that `x_t` is adjacent to `x_{t+1}`"*, which is proved below. -/
theorem claim8_hole_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p q : List V} {i s k : ℕ}
    (hp : GoodPath G z A₀ x t p) (_hext : Extended G z A₀ x t p q i s)
    (hik : i ≤ k) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : Thm212EndgameTools.PathFor211 G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hc5 : OddReturnPaths G z A₀ x t p)
    (hnone : ∀ v ∈ p.take k, ¬ G.Adj (x t) v)
    (hadj : G.Adj (x t) (x (t + 1))) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hGF.1.1.1.1
  have hk1 : k - 1 < p.length := by omega
  have hpne : 0 < p.length := by omega
  have hMlt : p.length - 1 < p.length := by omega
  have hppath : IsPathList G p := by
    have hh := PathBasics.isPathList_drop hp.1 (k := 1) (by simp; omega)
    simpa using hh
  have hpnd : p.Nodup := PathBasics.path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hp.2.2.1 v hv).1
  have hpA1 : ∀ v ∈ p, v ∉ wheelSystemA G z A₀ x (t - 1) := fun v hv => (hp.2.2.1 v hv).2
  have hxt1p : ∀ (j : ℕ) (hj : j < p.length), G.Adj (x (t + 1)) (p[j]'hj) ↔ j = 0 := by
    intro j hj
    have hh := hp.1.2.2 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
    have h0 : (x (t + 1) :: p)[0]'(by simp) = x (t + 1) := rfl
    have hj1 : (x (t + 1) :: p)[j + 1]'(by simp only [List.length_cons]; omega) = p[j]'hj := rfl
    rw [h0, hj1] at hh
    rw [hh]; omega
  -- `k` is odd
  have hkodd : Odd k := by
    have hlen : pathLength (z :: x (t + 1) :: p.take k) = k + 1 := by
      simp only [pathLength, List.length_cons, List.length_take]
      omega
    rw [hlen] at hkeven
    obtain ⟨d, hd⟩ := hkeven
    exact ⟨d - 1, by omega⟩
  -- `p_k` is `X_{t-1}`-complete
  have hpkmem : (p[k - 1]'hk1) ∈ (z :: x (t + 1) :: p.take k) := by
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    have hlt : k - 1 < (p.take k).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_take] at hh
  have hpkc : VertexComplete G (p[k - 1]'hk1) (wheelSystemX x (t - 1)) :=
    (hP.completeEnds _ hpkmem).mpr (Or.inr rfl)
  -- the connected set `A_{t-1} ∪ {p_{k+1},…,p_m}`
  have hFcon : ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k}) :=
    goodPath_suffix_connected h hp k
  have hxtA : x t ∉ wheelSystemA G z A₀ x t :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
  have hxtA1 : x t ∉ wheelSystemA G z A₀ x (t - 1) :=
    Thm203Prelim.x_notMem_wheelSystemA hws (j := t) (by omega)
  have hdropmem : ∀ (j : ℕ) (hj : j < p.length), k ≤ j → (p[j]'hj) ∈ p.drop k := by
    intro j hj hkj
    have hlt : j - k < (p.drop k).length := by simp only [List.length_drop]; omega
    have hh := List.getElem_mem hlt
    rwa [List.getElem_drop, HoleArithmetic.getElem_congr_idx p
      (show k + (j - k) < p.length by omega) hj (by omega)] at hh
  have hdropidx : ∀ v ∈ p.drop k, ∃ (j : ℕ) (hj : j < p.length), k ≤ j ∧ (p[j]'hj) = v := by
    intro v hv
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    simp only [List.length_drop] at hj
    refine ⟨k + j, by omega, by omega, ?_⟩
    rw [← hjv, List.getElem_drop]
  have hxtF : x t ∉ wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k} := by
    rintro (hv | hv)
    · exact hxtA1 hv
    · exact hxtA (hpA _ (List.mem_of_mem_drop hv))
  have hpkF : (p[k - 1]'hk1) ∉ wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k} := by
    rintro (hv | hv)
    · exact hpA1 _ (List.getElem_mem hk1) hv
    · obtain ⟨j, hj, hkj, hjv⟩ := hdropidx _ hv
      have := hpnd.getElem_inj_iff.mp hjv
      omega
  -- `x_t` and `p_k` both have neighbours in that set
  obtain ⟨B, hB0, hBcon, hBadj, hBz, hBX⟩ := hws.2.2.2.2.1 t (by omega) (by omega)
  have hxtnbr : ∃ f ∈ wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k},
      G.Adj (x t) f := by
    obtain ⟨a, ha, hadja⟩ := WheelSystemBasics.exists_adj_wheelSystemA_of_witness
      (i := t - 1) hB0 hBcon hBz hBX hBadj
    exact ⟨a, Or.inl ha, hadja⟩
  have hpknbr : ∃ f ∈ wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop k},
      G.Adj (p[k - 1]'hk1) f := by
    rcases Nat.lt_or_ge (k - 1 + 1) p.length with hlt | hge
    · refine ⟨p[k]'(by omega), Or.inr (hdropmem k (by omega) le_rfl), ?_⟩
      have hh := PathBasics.path_adj_succ hppath (i := k - 1) (by omega)
      rwa [HoleArithmetic.getElem_congr_idx p (show k - 1 + 1 < p.length by omega)
        (show k < p.length by omega) (by omega)] at hh
    · obtain ⟨a, ha, hadja⟩ := (hp.2.2.2 (k - 1) hk1).mpr (by omega)
      exact ⟨a, Or.inl ha, hadja⟩
  obtain ⟨S, hS, hSint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hFcon hxtF hpkF hxtnbr hpknbr
  have hSint' : ∀ v ∈ SPGT.interior S,
      v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop k := hSint
  -- the hole `x_t-x_{t+1}-p₁-⋯-p_k-S-x_t`
  have hbaseeq : (x (t + 1) :: p).take k = x (t + 1) :: p.take (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp
  have hLidx : (x (t + 1) :: p)[k - 1]'(by simp only [List.length_cons]; omega)
      = p[k - 2]'(show k - 2 < p.length by omega) := by
    have h2 : k - 1 = (k - 2) + 1 := by omega
    simp only [h2, List.getElem_cons_succ]
  have hbase : IsPathFrom G (x (t + 1) :: p.take (k - 1)) (x (t + 1))
      (p[k - 2]'(show k - 2 < p.length by omega)) := by
    have hh := PathBasics.isPathFrom_slice hp.1 (i := 0) (j := k - 1)
      (show 0 < k - 1 by omega) (show k - 1 < (x (t + 1) :: p).length by
        simp only [List.length_cons]; omega)
    simp only [List.drop_zero, Nat.sub_zero] at hh
    rw [show k - 1 + 1 = k from by omega, hbaseeq, hLidx] at hh
    exact hh
  have hRp : IsPathFrom G ((x (t + 1) :: p.take (k - 1)).reverse) (p[k - 2]'(by omega))
      (x (t + 1)) := PathBasics.isPathFrom_reverse hbase
  have hRmem : ∀ v ∈ (x (t + 1) :: p.take (k - 1)).reverse,
      v = x (t + 1) ∨ ∃ (j : ℕ) (hj : j < p.length), j + 1 < k ∧ (p[j]'hj) = v := by
    intro v hv
    rcases List.mem_cons.mp (List.mem_reverse.mp hv) with he | hv'
    · exact Or.inl he
    · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv'
      simp only [List.length_take] at hj
      exact Or.inr ⟨j, by omega, by omega, by rw [← hjv, List.getElem_take]⟩
  have hSmem : ∀ v ∈ S, v = x t ∨ v = (p[k - 1]'hk1) ∨ v ∈ SPGT.interior S := by
    intro v hv
    rcases eq_or_ne v (x t) with he | h1
    · exact Or.inl he
    rcases eq_or_ne v (p[k - 1]'hk1) with he | h2
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ((PathBasics.mem_interior_iff_of_pathFrom hS).mpr ⟨hv, h1, h2⟩))
  have hpkne : (p[k - 1]'hk1) ≠ x (t + 1) :=
    fun he => Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
      (he ▸ hpA _ (List.getElem_mem hk1))
  have hxtnep : ∀ (j : ℕ) (hj : j < p.length), x t ≠ (p[j]'hj) :=
    fun j hj he => hxtA (he ▸ hpA _ (List.getElem_mem hj))
  have hcross : ∀ a ∈ S, ∀ b ∈ (x (t + 1) :: p.take (k - 1)).reverse,
      (G.Adj a b ↔ (a = (p[k - 1]'hk1) ∧ b = (p[k - 2]'(by omega))) ∨
        (a = x t ∧ b = x (t + 1))) := by
    intro a ha b hb
    constructor
    · intro hab
      rcases hSmem a ha with rfl | rfl | hain
      · rcases hRmem b hb with rfl | ⟨j, hj, hjk, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd hab (hnone _ (by
            have hlt : j < (p.take k).length := by simp only [List.length_take]; omega
            have hh := List.getElem_mem hlt
            rwa [List.getElem_take] at hh))
      · rcases hRmem b hb with rfl | ⟨j, hj, hjk, rfl⟩
        · exact absurd ((hxt1p (k - 1) hk1).mp hab.symm) (by omega)
        · refine Or.inl ⟨rfl, ?_⟩
          have := (hppath.2.2 (k - 1) j hk1 hj).mp hab
          exact HoleArithmetic.getElem_congr_idx p hj (by omega) (by omega)
      · exfalso
        rcases hSint' a hain with haA | haD
        · rcases hRmem b hb with rfl | ⟨j, hj, hjk, rfl⟩
          · exact hxt1A a haA hab.symm
          · exact (hp.2.2.2 j hj).not.mpr (by omega) ⟨a, haA, hab.symm⟩
        · obtain ⟨j', hj', hkj', rfl⟩ := hdropidx _ haD
          rcases hRmem b hb with rfl | ⟨j, hj, hjk, rfl⟩
          · exact absurd ((hxt1p j' hj').mp hab.symm) (by omega)
          · have := (hppath.2.2 j' j hj' hj).mp hab
            omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hh := PathBasics.path_adj_succ hppath (i := k - 2) (by omega)
        rw [HoleArithmetic.getElem_congr_idx p (show k - 2 + 1 < p.length by omega)
          hk1 (by omega)] at hh
        exact hh.symm
      · exact hadj
  have hdisjSR : ∀ a ∈ S, a ∉ (x (t + 1) :: p.take (k - 1)).reverse := by
    intro a ha hb
    rcases hRmem a hb with he | ⟨j, hj, hjk, hje⟩
    · rcases hSmem a ha with h1 | h1 | h1
      · have := hws.2.1 t (by omega) (t + 1) le_rfl (h1.symm.trans he)
        omega
      · exact hpkne (h1.symm.trans he)
      · rcases hSint' a h1 with hh | hh
        · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl (he ▸ hh)
        · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl
            (he ▸ hpA _ (List.mem_of_mem_drop hh))
    · rcases hSmem a ha with h1 | h1 | h1
      · exact hxtnep j hj (h1 ▸ hje.symm)
      · have := hpnd.getElem_inj_iff.mp (hje.trans h1)
        omega
      · rcases hSint' a h1 with hh | hh
        · exact hpA1 _ (List.getElem_mem hj) (hje ▸ hh)
        · obtain ⟨j', hj', hkj', hj'e⟩ := hdropidx _ hh
          have := hpnd.getElem_inj_iff.mp (hj'e.trans hje.symm)
          omega
  have hSlen : 2 ≤ S.length := by
    have := PathBasics.path_length_pos hS.1
    have hne : x t ≠ (p[k - 1]'hk1) := hxtnep _ hk1
    by_contra hcon
    have h1 : S.length = 1 := by omega
    have h0 := PathBasics.getElem_zero_of_head? hS.2.1 (by omega)
    have hl := PathBasics.getElem_last_of_getLast? hS.2.2 (by omega)
    rw [HoleArithmetic.getElem_congr_idx S (show S.length - 1 < S.length by omega)
      (show 0 < S.length by omega) (by omega)] at hl
    exact hne (h0 ▸ hl)
  have hC : IsHoleList G (S ++ (x (t + 1) :: p.take (k - 1)).reverse) :=
    PathGlue.glue_hole hS hRp hdisjSR hcross (by
      simp only [List.length_reverse, List.length_cons, List.length_take]
      omega)
  -- `C` is even and `k` is odd, so `S` is even
  have hCeven : Even (S ++ (x (t + 1) :: p.take (k - 1)).reverse).length := by
    have := hBerge.1 _ hC
    simpa [holeLength] using this
  have hSeven : Even (pathLength S) := by
    have hlenR : ((x (t + 1) :: p.take (k - 1)).reverse).length = k := by
      simp only [List.length_reverse, List.length_cons, List.length_take]; omega
    rw [List.length_append, hlenR] at hCeven
    obtain ⟨d, hd⟩ := hCeven
    obtain ⟨e, he⟩ := hkodd
    have hpl := PathBasics.pathLength_eq S
    exact ⟨d - e - 1, by omega⟩
  -- by (5), some internal vertex of `S` is `X_{t-1}`-complete
  have hSc : ∃ v ∈ SPGT.interior S, VertexComplete G v (wheelSystemX x (t - 1)) := by
    by_contra hcon
    push Not at hcon
    have huniq : ∀ v ∈ S, VertexComplete G v (wheelSystemX x (t - 1)) ↔
        v = (p[k - 1]'hk1) := by
      intro v hv
      constructor
      · intro hvc
        rcases hSmem v hv with rfl | he | hin
        · exact absurd hvc (hws.2.2.2.2.2.1 t (by omega) (by omega))
        · exact he
        · exact absurd hvc (hcon v hin)
      · rintro rfl; exact hpkc
    have hin : ∀ v ∈ S, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
      intro v hv hvne
      rcases hSmem v hv with he | he | hin
      · exact absurd he hvne
      · exact Or.inr (he ▸ List.getElem_mem hk1)
      · rcases hSint' v hin with hh | hh
        · exact Or.inl hh
        · exact Or.inr (List.mem_of_mem_drop hh)
    obtain ⟨hodd, -⟩ := hc5 S _ hS huniq hin
    exact (Nat.not_odd_iff_even.mpr hSeven) hodd
  exact claim8_count h hp hk3 hkm hkodd hadj hnone hS hSint' hSeven hSc hP hC

omit [DecidableEq V] [Fintype V] in
/-- Claim 21.2(8), p. 134.
PAPER: "`x_t` is adjacent to one of `p₁,…,p_k`."
Here `p_k` is the first complete vertex, and the prefix has even length by (7). -/
theorem endgame_claim8_gap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) {p q : List V} {i s k : ℕ}
    (hp : GoodPath G z A₀ x t p) (hext : Extended G z A₀ x t p q i s)
    (hik : i ≤ k) (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hP : Thm212EndgameTools.PathFor211 G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1])
    (hkeven : Even (pathLength (z :: x (t + 1) :: p.take k)))
    (hc5 : OddReturnPaths G z A₀ x t p) :
    ∃ v ∈ p.take k, G.Adj (x t) v := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon0
  have hcon : ∀ v ∈ p.take k, ¬ G.Adj (x t) v := by
    intro v hv hva
    exact hcon0 ⟨v, hv, hva⟩
  obtain ⟨hpref, hq, hqAt, hcov, hi2, hiq, hst, hsnone, hcover⟩ := id hext
  have hadj : G.Adj (x t) (x (t + 1)) := by
    obtain ⟨w, hw, hadjw⟩ := hcover t le_rfl
    have hsplit : (x (t + 1) :: q).take (i + 1) = x (t + 1) :: q.take i := by simp
    rw [hsplit] at hw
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
      refine hcon _ hmem ?_
      rw [← hqp, hwq]
      exact hadjw
  exact claim8_hole_gap h hp hext hik hk3 hkm hP hkeven hc5 hcon hadj

end PaperLib.PerfectGraph.ProofLemmas.Thm212
end
