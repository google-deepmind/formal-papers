/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.ThreeBreaker.BreakerContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AnticompleteUnionAnticonnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.ThreeBreaker.EvenPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.MixedParity
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Even antipaths through one side

If the skew partition is not balanced, any two adjacent vertices of `A ∪ C` are joined by an even
antipath with interior in `X ∪ Y ∪ B`.

## Main results

* `ThreeBreakerContext.exists_even_antipath`: the even antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of `A ∪ C` has a nonneighbour in `B`. -/
private theorem exists_nonadj_B_of_mem_AC [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    {z : V} (hz : z ∈ A ∪ C) : ∃ b ∈ B, ¬ G.Adj z b := by
  obtain ⟨hAB, -, hBC⟩ := c.strip_stepConnected.disjoint
  have hACnotB : z ∉ B := fun hzB =>
    hz.elim (fun hzA => (Set.disjoint_left.mp hAB hzA) hzB)
      (fun hzC => (Set.disjoint_left.mp hBC hzB) hzC)
  have hzStrip : z ∈ A ∪ B ∪ C := hz.elim (fun h => Or.inl (Or.inl h)) Or.inr
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hzR⟩ := c.strip_stepConnected.exists_step z hzStrip
  have hb₁R : b₁ ∈ R₁ := mem_of_getLast?_eq_some hs.rung₁.isPathFrom.2.2
  have hb₂R : b₂ ∈ R₂ := mem_of_getLast?_eq_some hs.rung₂.isPathFrom.2.2
  have hb₁B : b₁ ∈ B := hs.rung₁.right_mem
  have hb₂B : b₂ ∈ B := hs.rung₂.right_mem
  rcases hzR with hzR₁ | hzR₂
  · refine ⟨b₂, hb₂B, fun hzb₂ => ?_⟩
    rcases (hs.adj_iff z hzR₁ b₂ hb₂R).mp hzb₂ with hleft | hright
    · exact (Set.disjoint_left.mp hAB hs.rung₂.left_mem) (hleft.2 ▸ hb₂B)
    · exact hACnotB (hright.1.symm ▸ hb₁B)
  · refine ⟨b₁, hb₁B, fun hzb₁ => ?_⟩
    rcases (hs.adj_iff b₁ hb₁R z hzR₂).mp hzb₁.symm with hleft | hright
    · exact (Set.disjoint_left.mp hAB hs.rung₁.left_mem) (hleft.1 ▸ hb₁B)
    · exact hACnotB (hright.2.symm ▸ hb₂B)

omit [DecidableEq V] [Fintype V] in
/-- A 4-vertex path from `y ∈ Y` to `b ∈ B` with interior in `A ∪ C` yields mixed parity with
`exists_even_path` and contradicts the absence of a balanced skew partition. -/
private theorem false_of_four_path_mixed_parity [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hskew : IsSkewPartition G (breakerSide G A C B x)ᶜ (breakerSide G A C B x))
    (hno : ¬ AdmitsBalancedSkewPartition G)
    {y b s t : V} (hyY : y ∈ breakerCompleteSet G A C B x) (hbB : b ∈ B)
    (hsAC : s ∈ A ∪ C) (htAC : t ∈ A ∪ C) (hyb : ¬ G.Adj y b) (hybne : y ≠ b)
    (hpodd : IsPathFrom G [y, s, t, b] y b) : False := by
  have hpoddInt : ∀ z ∈ interior [y, s, t, b], z ∈ (breakerSide G A C B x)ᶜ := by
    intro z hz
    have hz' : z = s ∨ z = t := by
      simp only [interior, List.dropLast_cons_of_ne_nil, List.dropLast_singleton,
        List.tail_cons, List.mem_cons, List.not_mem_nil, or_false, ne_eq,
        List.cons_ne_nil, not_false_eq_true] at hz
      exact hz
    rcases hz' with rfl | rfl
    · exact c.AC_disjoint_W z hsAC
    · exact c.AC_disjoint_W z htAC
  obtain ⟨p, hp, hpint, hpeven⟩ :=
    ThreeBreakerContext.exists_even_path c (Or.inl hyY) (Or.inr hbB) hyb hybne
  have hpint' : ∀ z ∈ interior p, z ∈ (breakerSide G A C B x)ᶜ :=
    fun z hz => c.AC_disjoint_W z (hpint z hz)
  exact hno (isLoose_and_balanced_of_mixed_parity G c.berge
    (breakerSide G A C B x)ᶜ (breakerSide G A C B x) hskew (Or.inl
      ⟨y, b, [y, s, t, b], p,
        Or.inl (Or.inr hyY), Or.inr hbB, hpodd, hpoddInt,
        ⟨1, rfl⟩, hp, hpint', hpeven⟩)).2

omit [DecidableEq V] [Fintype V] in
/-- If `a₀` lies in the interior of the antipath `q` between adjacent vertices `u, v ∈ A ∪ C` with
interior in `B ∪ {a₀}`, then `pathLength q` is even. -/
private theorem even_pathLength_of_a₀_mem_interior [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ x q : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hskew : IsSkewPartition G (breakerSide G A C B x)ᶜ (breakerSide G A C B x))
    (hno : ¬ AdmitsBalancedSkewPartition G)
    {u v : V} (hu : u ∈ A ∪ C) (hv : v ∈ A ∪ C) (huv : G.Adj u v)
    (hq : IsAntipathFrom G q u v) (hqint₀ : ∀ z ∈ interior q, z ∈ B ∪ ({a₀} : Set V))
    (hQlen3 : 3 ≤ q.length) (ha₀int : a₀ ∈ interior q) :
    Even (pathLength q) := by
  obtain ⟨⟨-, hqNd, -⟩, -, -⟩ := id hq
  have hQlenEq : q.length = pathLength q + 1 := length_eq_pathLength_add_one hq.1
  obtain ⟨i, hi, hi1, hi2, hiEq⟩ := exists_getElem_of_mem_interior hq.1 ha₀int
  have hnear : ∀ (k : ℕ) (hk : k < q.length), 1 ≤ k → k + 2 ≤ q.length →
      k = i ∨ i + 1 = k ∨ k + 1 = i := by
    intro k hk hk1 hk2
    by_cases hki : k = i
    · exact Or.inl hki
    have hkB : (q[k]'hk) ∈ B := by
      rcases hqint₀ (q[k]'hk) (getElem_mem_interior hq.1 hk hk1 hk2) with hkB | hk₀
      · exact hkB
      · exact absurd (hqNd.getElem_inj_iff.mp ((Set.mem_singleton_iff.mp hk₀).trans hiEq.symm)) hki
    have hne : q[i]'hi ≠ q[k]'hk := fun he => hki (hqNd.getElem_inj_iff.mp he).symm
    have hnadj : ¬ G.Adj (q[i]'hi) (q[k]'hk) := by
      rw [hiEq]
      exact c.leftStar_a₀.anticomplete (q[k]'hk) (Or.inl hkB)
    exact Or.inr ((path_adj_iff hq.1 hi hk).mp ((G.compl_adj _ _).mpr ⟨hne, hnadj⟩))
  have hi_le_two : i ≤ 2 := by
    rcases hnear 1 (by omega) (by omega) (by omega) with h | h | h <;> omega
  have hQlen5 : q.length ≤ 5 := by
    rcases hnear (q.length - 2) (by omega) (by omega) (by omega) with h | h | h <;> omega
  by_contra hnotEven
  have hoddmod : pathLength q % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnotEven)
  have hQlen4 : q.length = 4 := by omega
  obtain ⟨x₀, x₁, x₂, x₃, rfl⟩ := length_eq_four hQlen4
  have h01c : Gᶜ.Adj x₀ x₁ :=
    (path_adj_iff hq.1 (i := 0) (j := 1) (by omega) (by omega)).mpr (Or.inl rfl)
  have h12c : Gᶜ.Adj x₁ x₂ :=
    (path_adj_iff hq.1 (i := 1) (j := 2) (by omega) (by omega)).mpr (Or.inl rfl)
  have h23c : Gᶜ.Adj x₂ x₃ :=
    (path_adj_iff hq.1 (i := 2) (j := 3) (by omega) (by omega)).mpr (Or.inl rfl)
  have h02ne : x₀ ≠ x₂ :=
    path_ne_of_ne_index hq.1 (i := 0) (j := 2) (by omega) (by omega) (by omega)
  have h03ne : x₀ ≠ x₃ :=
    path_ne_of_ne_index hq.1 (i := 0) (j := 3) (by omega) (by omega) (by omega)
  have h13ne : x₁ ≠ x₃ :=
    path_ne_of_ne_index hq.1 (i := 1) (j := 3) (by omega) (by omega) (by omega)
  have h02 : G.Adj x₀ x₂ := by
    by_contra hn
    have := (path_adj_iff hq.1 (i := 0) (j := 2) (by omega) (by omega)).mp
      ((G.compl_adj _ _).mpr ⟨h02ne, hn⟩)
    omega
  have h13 : G.Adj x₁ x₃ := by
    by_contra hn
    have := (path_adj_iff hq.1 (i := 1) (j := 3) (by omega) (by omega)).mp
      ((G.compl_adj _ _).mpr ⟨h13ne, hn⟩)
    omega
  have hx₀u : x₀ = u := Option.some.inj hq.2.1
  have hx₃v : x₃ = v := Option.some.inj hq.2.2
  have h03 : G.Adj x₀ x₃ := by rw [hx₀u, hx₃v]; exact huv
  have hx₀AC : x₀ ∈ A ∪ C := hx₀u ▸ hu
  have hx₃AC : x₃ ∈ A ∪ C := hx₃v ▸ hv
  have haCases : a₀ = x₁ ∨ a₀ = x₂ := by
    simp only [interior, List.dropLast_cons_of_ne_nil, List.dropLast_singleton,
      List.tail_cons, List.mem_cons, List.not_mem_nil, or_false, ne_eq,
      List.cons_ne_nil, not_false_eq_true] at ha₀int
    exact ha₀int
  rcases haCases with rfl | rfl
  · have hx₂B : x₂ ∈ B := by
      have hx₂int : x₂ ∈ interior [x₀, a₀, x₂, x₃] :=
        List.mem_cons_of_mem _ (List.mem_singleton_self _)
      rcases hqint₀ x₂ hx₂int with hx₂B | hx₂a
      · exact hx₂B
      · exact absurd (Set.mem_singleton_iff.mp hx₂a).symm h12c.1
    have hnd : [a₀, x₃, x₀, x₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨h13ne, h01c.1.symm, h12c.1⟩, ⟨h03ne.symm, h23c.1.symm⟩, h02ne⟩
    have hpodd : IsPathFrom G [a₀, x₃, x₀, x₂] a₀ x₂ :=
      ⟨isPathList_four hnd h13 h03.symm h02 (fun h => h01c.2 h.symm) h12c.2
        (fun h => h23c.2 h.symm), rfl, rfl⟩
    exact false_of_four_path_mixed_parity c hskew hno c.a₀_mem_Y hx₂B hx₃AC hx₀AC
      h12c.2 h12c.1 hpodd
  · have hx₁B : x₁ ∈ B := by
      have hx₁int : x₁ ∈ interior [x₀, x₁, a₀, x₃] := List.mem_cons_self
      rcases hqint₀ x₁ hx₁int with hx₁B | hx₁a
      · exact hx₁B
      · exact absurd (Set.mem_singleton_iff.mp hx₁a) h12c.1
    have hnd : [a₀, x₀, x₃, x₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨h02ne.symm, h23c.1, h12c.1.symm⟩, ⟨h03ne, h01c.1⟩, h13ne.symm⟩
    have hpodd : IsPathFrom G [a₀, x₀, x₃, x₁] a₀ x₁ :=
      ⟨isPathList_four hnd h02.symm h03 h13.symm h23c.2 (fun h => h12c.2 h.symm)
        h01c.2, rfl, rfl⟩
    exact false_of_four_path_mixed_parity c hskew hno c.a₀_mem_Y hx₁B hx₀AC hx₃AC
      (fun h => h12c.2 h.symm) h12c.1.symm hpodd

omit [DecidableEq V] [Fintype V] in
/-- If the complement of `breakerSide` and `breakerSide` form a skew partition and `G` has no
balanced skew partition, then any two adjacent vertices of `A ∪ C` are joined by an even antipath
with interior in `breakerSide`. -/
theorem ThreeBreakerContext.exists_even_antipath [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀
    b₀ : V}
    {R₀ : List V}
    {x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hskew : IsSkewPartition G (breakerSide G A C B x)ᶜ (breakerSide G A C B x))
    (hno : ¬ AdmitsBalancedSkewPartition G)
    {u v : V} (hu : u ∈ A ∪ C) (hv : v ∈ A ∪ C) (huv : G.Adj u v) :
    ∃ q : List V, IsAntipathFrom G q u v ∧ (∀ z ∈ interior q, z ∈ breakerSide G A C B x) ∧
      Even (pathLength q) := by
  have := Fintype.ofFinite V
  classical
  have hACsubStrip : A ∪ C ⊆ A ∪ B ∪ C := fun _ hz =>
    hz.elim (fun h => Or.inl (Or.inl h)) Or.inr
  have hanti : G.IsAntiCompleteBetween ({a₀} : Set V) B := fun z hz b hb =>
    (Set.mem_singleton_iff.mp hz) ▸ c.leftStar_a₀.anticomplete b (Or.inl hb)
  have hB₀anti : AnticonnectedSet G (B ∪ ({a₀} : Set V)) := by
    rw [Set.union_comm]
    exact anticonnectedSet_union_of_anticomplete G {a₀} B hanti
      (Set.singleton_nonempty a₀) c.B_nonempty
  have hB₀subW : B ∪ ({a₀} : Set V) ⊆ breakerSide G A C B x := by
    rintro z (hzB | hz₀)
    · exact Or.inr hzB
    · exact (Set.mem_singleton_iff.mp hz₀) ▸ Or.inl (Or.inr c.a₀_mem_Y)
  have huout : u ∉ B ∪ ({a₀} : Set V) := fun h => c.AC_disjoint_W u hu (hB₀subW h)
  have hvout : v ∉ B ∪ ({a₀} : Set V) := fun h => c.AC_disjoint_W v hv (hB₀subW h)
  obtain ⟨bu, hbuB, hbu⟩ := exists_nonadj_B_of_mem_AC c hu
  obtain ⟨bv, hbvB, hbv⟩ := exists_nonadj_B_of_mem_AC c hv
  obtain ⟨q, hq, hqint₀⟩ := exists_antipath_interior_in hB₀anti huout hvout
    ⟨bu, Or.inl hbuB, hbu⟩ ⟨bv, Or.inl hbvB, hbv⟩
  have hqintW : ∀ z ∈ interior q, z ∈ breakerSide G A C B x := fun z hz => hB₀subW (hqint₀ z hz)
  refine ⟨q, hq, hqintW, ?_⟩
  have hQlen3 : 3 ≤ q.length := three_le_length_of_nonadj_ends hq huv.ne (fun hc => hc.2 huv)
  have hQlenEq : q.length = pathLength q + 1 := length_eq_pathLength_add_one hq.1
  by_cases ha₀int : a₀ ∈ interior q
  · exact even_pathLength_of_a₀_mem_interior c hskew hno hu hv huv hq hqint₀ hQlen3 ha₀int
  · have hqintB : ∀ z ∈ interior q, z ∈ B := fun z hz =>
      (hqint₀ z hz).resolve_right (fun hz₀ => ha₀int ((Set.mem_singleton_iff.mp hz₀) ▸ hz))
    by_cases hlen4 : 4 ≤ q.length
    · have hb₀u : b₀ ≠ u := fun h => c.rightStar_b₀.notMem (h.symm ▸ hACsubStrip hu)
      have hb₀v : b₀ ≠ v := fun h => c.rightStar_b₀.notMem (h.symm ▸ hACsubStrip hv)
      have hb₀q : b₀ ∉ q := fun hbq =>
        c.rightStar_b₀.notMem (Or.inl (Or.inr
          (hqintB b₀ ((mem_interior_iff_of_pathFrom hq).mpr ⟨hbq, hb₀u, hb₀v⟩))))
      obtain ⟨k, hk⟩ := even_length_of_antipath_closed_by_vertex c.berge hq hlen4 hb₀q
        hb₀u hb₀v (c.rightStar_b₀.anticomplete u hu) (c.rightStar_b₀.anticomplete v hv)
        (fun z hz => c.rightStar_b₀.complete z (hqintB z hz))
      exact ⟨k - 1, by omega⟩
    · exact ⟨1, by omega⟩

end PaperLib.PerfectGraph
