/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A side with no branch-vertex lies in a branch

This file shows that, after deleting at most two vertices of a cyclically 3-connected graph, a
nonempty closed side containing no branch-vertex lies in a single branch. Paths from the side toward
the ends of its track must hit the deleted vertices.

## Main results

* `branchless_side_contained`: a side with no branch-vertex lies in one branch
* `isBranch_of_isSubdivisionWith`: a subdividing track is a branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- In a subdivision of a 3-connected graph, each track is a branch. -/
theorem isBranch_of_isSubdivisionWith [Finite W]
    {U : Type*} [Finite U] {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W}
    (hJ : IsKConnected J 3) (hS : IsSubdivisionWith J H ι T)
    {u v : U} (huv : J.Adj u v) : IsBranch H (T u v) := by
  have := Fintype.ofFinite W
  have hrange : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices
      hS.inj hS.track hS.len hS.disj hS.new
      (three_le_degree_of_three_connected J
          hJ)
  have hbrsub : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range
      hS.track hS.rev hS.disj hS.cover hS.edges
  exact isBranch_of_ends_branch
    (hS.track u v huv) (fun h => huv.ne (hS.inj h))
    (fun w hw hbranch => hS.new u v huv w hw (hbrsub hbranch))
    (hrange ⟨u, rfl⟩) (hrange ⟨v, rfl⟩)

omit [Fintype W] [DecidableEq W] in
/-- Two distinct common vertices force two subdividing tracks to represent the same original
edge. -/
theorem same_original_edge_of_two_common
    {U : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W}
    (hS : IsSubdivisionWith J H ι T)
    {a b c d : U} (hab : J.Adj a b) (hcd : J.Adj c d)
    {x y : W} (hxy : x ≠ y)
    (hxab : x ∈ T a b) (hyab : y ∈ T a b)
    (hxcd : x ∈ T c d) (hycd : y ∈ T c d) : s(a, b) = s(c, d) := by
  by_contra hne
  have hxabi : x ∉ trackInterior (T a b) := fun hx => hS.disj a b c d hab hcd hne x hx hxcd
  have hyabi : y ∉ trackInterior (T a b) := fun hy => hS.disj a b c d hab hcd hne y hy hycd
  have hxcdi : x ∉ trackInterior (T c d) :=
    fun hx => hS.disj c d a b hcd hab (Ne.symm hne) x hx hxab
  have hycdi : y ∉ trackInterior (T c d) :=
    fun hy => hS.disj c d a b hcd hab (Ne.symm hne) y hy hyab
  have hxabEnds : x = ι a ∨ x = ι b :=
    mem_ends_of_mem
      (hS.track a b hab).2.1 (hS.track a b hab).2.2 hxab hxabi
  have hyabEnds : y = ι a ∨ y = ι b :=
    mem_ends_of_mem
      (hS.track a b hab).2.1 (hS.track a b hab).2.2 hyab hyabi
  have hxcdEnds : x = ι c ∨ x = ι d :=
    mem_ends_of_mem
      (hS.track c d hcd).2.1 (hS.track c d hcd).2.2 hxcd hxcdi
  have hycdEnds : y = ι c ∨ y = ι d :=
    mem_ends_of_mem
      (hS.track c d hcd).2.1 (hS.track c d hcd).2.2 hycd hycdi
  have orient : ∀ {p q : W}, p ≠ q →
      (x = p ∨ x = q) → (y = p ∨ y = q) →
      (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    intro p q hpq hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact absurd (hx.trans hy.symm) hxy
  have hiab : ι a ≠ ι b := fun h => hab.ne (hS.inj h)
  have hicd : ι c ≠ ι d := fun h => hcd.ne (hS.inj h)
  rcases orient hiab hxabEnds hyabEnds with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩ <;>
    rcases orient hicd hxcdEnds hycdEnds with ⟨hxc, hyd⟩ | ⟨hxd, hyc⟩
  · apply hne
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨hS.inj (hxa.symm.trans hxc), hS.inj (hyb.symm.trans hyd)⟩
  · apply hne
    apply Sym2.eq_iff.mpr
    exact Or.inr ⟨hS.inj (hxa.symm.trans hxd), hS.inj (hyb.symm.trans hyc)⟩
  · apply hne
    apply Sym2.eq_iff.mpr
    exact Or.inr ⟨hS.inj (hya.symm.trans hyd), hS.inj (hxb.symm.trans hxc)⟩
  · apply hne
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨hS.inj (hya.symm.trans hyc), hS.inj (hxb.symm.trans hxd)⟩

omit [Fintype W] [DecidableEq W] in
/-- A branch-free closed side meeting the interior of a subdividing track forces two distinct
separator vertices to occur on that track, one on each side of the chosen vertex. -/
theorem separator_hits_both_sides [Finite W]
    {U : Type*} [Finite U] {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W}
    (hJ : IsKConnected J 3) (hSdata : IsSubdivisionWith J H ι T)
    (S E : Set W) (hES : E ⊆ Sᶜ)
    (hEcl : ∀ e ∈ E, ∀ w ∈ Sᶜ, H.Adj e w → w ∈ E)
    (hEnb : ∀ e ∈ E, e ∉ branchVertices H)
    {a b : U} (hab : J.Adj a b) {k : ℕ} (hk : k + 2 < (T a b).length)
    (hzE : (T a b)[k + 1]'(by omega) ∈ E) :
    ∃ (i j : ℕ) (hi : i < (T a b).length) (hj : j < (T a b).length),
      i < k + 1 ∧ k + 1 < j ∧ (T a b)[i]'hi ∈ S ∧ (T a b)[j]'hj ∈ S := by
  have := Fintype.ofFinite W
  have hq : IsTrackFrom H (T a b) (ι a) (ι b) := hSdata.track a b hab
  have hbranchA : ι a ∈ branchVertices H := by
    rw [branch_eq_range hJ hSdata]
    exact ⟨a, rfl⟩
  have hbranchB : ι b ∈ branchVertices H := by
    rw [branch_eq_range hJ hSdata]
    exact ⟨b, rfl⟩
  have hznotS : (T a b)[k + 1]'(by omega) ∉ S := hES hzE
  have hleft : ∃ (i : ℕ) (hi : i < (T a b).length),
      i < k + 1 ∧ (T a b)[i]'hi ∈ S := by
    by_contra hnone
    push Not at hnone
    let L := trackSlice (T a b) 0 (k + 1)
    have hL := isTrackFrom_trackSlice
      (i := 0) (j := k + 1) hq.1 (by omega) (by omega)
    have hLX : ∀ w ∈ L, w ∈ Sᶜ := by
      intro w hw hwS
      obtain ⟨i, hi, -, hik, hiw⟩ :=
        (mem_trackSlice_iff (R := T a b) (by omega)
            (by omega)).mp hw
      have hilt : i < k + 1 := by
        by_contra hnot
        have hieq : i = k + 1 := by omega
        apply hznotS
        have hiS : (T a b)[i]'hi ∈ S := by rw [hiw]; exact hwS
        exact getElem_eq_of_index_eq (T a b) hieq hi (by omega) ▸ hiS
      have hiS : (T a b)[i]'hi ∈ S := by rw [hiw]; exact hwS
      exact hnone i hi hilt hiS
    have hstart : (T a b)[k + 1]'(by omega) ∈ L := by
      apply (mem_trackSlice_iff (R := T a b) (by omega)
          (by omega)).mpr
      exact ⟨k + 1, by omega, by omega, by omega, rfl⟩
    have hend : (T a b)[0]'(by omega) ∈ L := by
      apply (mem_trackSlice_iff (R := T a b) (by omega)
          (by omega)).mpr
      exact ⟨0, by omega, by omega, by omega, rfl⟩
    obtain ⟨⟨-, -, hLadj⟩, -, -⟩ := hL
    have hrch : ReachableIn H Sᶜ ((T a b)[k + 1]'(by omega)) ((T a b)[0]'(by omega)) :=
      reachableIn_of_chain L (List.isChain_iff_getElem.mpr hLadj) hLX hstart hend
    have hzeroE : (T a b)[0]'(by omega) ∈ E := reachableIn_closed hEcl hzE hrch
    apply hEnb _ hzeroE
    rw [track_head hq (by omega)]
    exact hbranchA
  have hright : ∃ (j : ℕ) (hj : j < (T a b).length),
      k + 1 < j ∧ (T a b)[j]'hj ∈ S := by
    by_contra hnone
    push Not at hnone
    let R := trackSlice (T a b) (k + 1) ((T a b).length - 1)
    have hR := isTrackFrom_trackSlice
      (i := k + 1) (j := (T a b).length - 1) hq.1 (by omega) (by omega)
    have hRX : ∀ w ∈ R, w ∈ Sᶜ := by
      intro w hw hwS
      obtain ⟨j, hj, hkj, -, hjw⟩ :=
        (mem_trackSlice_iff (R := T a b) (by omega)
            (by omega)).mp hw
      have hgt : k + 1 < j := by
        by_contra hnot
        have hjeq : j = k + 1 := by omega
        apply hznotS
        have hjS : (T a b)[j]'hj ∈ S := by rw [hjw]; exact hwS
        exact getElem_eq_of_index_eq (T a b) hjeq hj (by omega) ▸ hjS
      have hjS : (T a b)[j]'hj ∈ S := by rw [hjw]; exact hwS
      exact hnone j hj hgt hjS
    have hstart : (T a b)[k + 1]'(by omega) ∈ R := by
      apply (mem_trackSlice_iff (R := T a b) (by omega)
          (by omega)).mpr
      exact ⟨k + 1, by omega, by omega, by omega, rfl⟩
    have hend : (T a b)[(T a b).length - 1]'(by omega) ∈ R := by
      apply (mem_trackSlice_iff (R := T a b) (by omega)
          (by omega)).mpr
      exact ⟨(T a b).length - 1, by omega, by omega, by omega, rfl⟩
    obtain ⟨⟨-, -, hRadj⟩, -, -⟩ := hR
    have hrch : ReachableIn H Sᶜ ((T a b)[k + 1]'(by omega))
        ((T a b)[(T a b).length - 1]'(by omega)) :=
      reachableIn_of_chain R (List.isChain_iff_getElem.mpr hRadj) hRX hstart hend
    have hlastE : (T a b)[(T a b).length - 1]'(by omega) ∈ E :=
      reachableIn_closed hEcl hzE hrch
    apply hEnb _ hlastE
    have hlast : (T a b)[(T a b).length - 1]'(by omega) = ι b := by
      have h := hq.2.2
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      exact Option.some_injective _ h
    rw [hlast]
    exact hbranchB
  obtain ⟨i, hiB, hi, hiS⟩ := hleft
  obtain ⟨j, hjB, hkj, hjS⟩ := hright
  exact ⟨i, j, hiB, hjB, hi, hkj, hiS, hjS⟩

omit [Fintype W] [DecidableEq W] in
/-- Any edge of `H` whose endpoints lie in a subset contained in a subdividing track `T a b` belongs
to `trackEdges (T a b)`. -/
private theorem edges_subset_trackEdges_of_subset
    {U : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
    (hSdata : IsSubdivisionWith J H ι T) {a b : U} (hab : J.Adj a b)
    {M : Set W} (hVsub : M ⊆ {w : W | w ∈ T a b}) :
    {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ M} ⊆ trackEdges (T a b) := by
  rintro e ⟨heH, heEnds⟩
  rw [hSdata.edges] at heH
  simp only [Set.mem_iUnion] at heH
  obtain ⟨c, d, hcd, m, hm, heq⟩ := heH
  let u : W := (T c d)[m]'(by omega)
  let v : W := (T c d)[m + 1]'hm
  obtain ⟨⟨-, -, hadjcd⟩, -, -⟩ := hSdata.track c d hcd
  have huv : u ≠ v := (hadjcd m hm).ne
  have hue : u ∈ e := by rw [heq]; simp [u]
  have hve : v ∈ e := by rw [heq]; simp [v]
  have huq : u ∈ T a b := hVsub (heEnds u hue)
  have hvq : v ∈ T a b := hVsub (heEnds v hve)
  have hedgeEq := same_original_edge_of_two_common hSdata hab hcd huv
    huq hvq (List.getElem_mem _) (List.getElem_mem _)
  have hemem : e ∈ trackEdges (T c d) := ⟨m, hm, heq⟩
  rcases Sym2.eq_iff.mp hedgeEq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · subst c
    subst d
    exact hemem
  · have hac' : c = b := hbc.symm
    have hbd' : d = a := had.symm
    subst c
    subst d
    rw [hSdata.rev a b hab, trackEdges_reverse] at hemem
    exact hemem

omit [DecidableEq W] [Fintype W] in
/-- A nonempty branch-free side which is closed under adjacency outside a separator of size at
most two is contained, vertices and edges, in one branch. -/
theorem branchless_side_contained [Finite W]
    (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    (S E : Set W) (hScard : S.ncard ≤ 2)
    (hEne : E.Nonempty) (hES : E ⊆ Sᶜ)
    (hEcl : ∀ e ∈ E, ∀ w ∈ Sᶜ, H.Adj e w → w ∈ E)
    (hEnb : ∀ e ∈ E, e ∉ branchVertices H) :
    ∃ q : List W, IsBranch H q ∧ E ∪ S ⊆ {v : W | v ∈ q} ∧
      {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ E ∪ S} ⊆ trackEdges q := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨n, J, hJ, hsub⟩ := hc3
  obtain ⟨ι, T, hSdata⟩ := hsub
  obtain ⟨z, hzE⟩ := hEne
  have hznotRange : z ∉ Set.range ι := by
    intro hz
    apply hEnb z hzE
    rw [branch_eq_range hJ hSdata]
    exact hz
  obtain ⟨a, b, hab, hzint⟩ :
      ∃ a b : Fin n, J.Adj a b ∧ z ∈ trackInterior (T a b) := by
    rcases hSdata.cover z with hz | hz
    · exact absurd ⟨hz.choose, hz.choose_spec.symm⟩ hznotRange
    · exact hz
  obtain ⟨k, hk, hkz⟩ :=
    (mem_trackInterior_iff (T a b) z).mp hzint
  have hkE : (T a b)[k + 1]'(by omega) ∈ E := by rw [hkz]; exact hzE
  obtain ⟨i, j, hi, hj, hik, hkj, hiS, hjS⟩ :=
    separator_hits_both_sides hJ hSdata S E hES hEcl hEnb hab hk hkE
  have hSsub_of_pair : ∀ {c d : Fin n} (hcd : J.Adj c d) {i' j' : ℕ}
      (hi' : i' < (T c d).length) (hj' : j' < (T c d).length),
      i' ≠ j' → (T c d)[i']'hi' ∈ S → (T c d)[j']'hj' ∈ S → S ⊆ {t : W | t ∈ T c d} := by
    intro c d hcd i' j' hi' hj' hij hi'S hj'S
    obtain ⟨⟨-, hnd, -⟩, -, -⟩ := hSdata.track c d hcd
    have hxy' : (T c d)[i']'hi' ≠ (T c d)[j']'hj' := fun heq => hij (hnd.getElem_inj_iff.mp heq)
    have hp : ({(T c d)[i']'hi', (T c d)[j']'hj'} : Set W) ⊆ S := by
      rintro t (rfl | rfl) <;> assumption
    have hpEq : ({(T c d)[i']'hi', (T c d)[j']'hj'} : Set W) = S :=
      Set.eq_of_subset_of_ncard_le hp (by rw [Set.ncard_pair hxy']; exact hScard)
    intro t ht
    rw [← hpEq] at ht
    rcases ht with rfl | rfl <;> exact List.getElem_mem _
  let x : W := (T a b)[i]'hi
  let y : W := (T a b)[j]'hj
  obtain ⟨⟨-, hndab, -⟩, -, -⟩ := hSdata.track a b hab
  have hxy : x ≠ y := fun h => (by omega : i ≠ j) (hndab.getElem_inj_iff.mp h)
  have hxS : x ∈ S := hiS
  have hyS : y ∈ S := hjS
  have hSsub : S ⊆ {w : W | w ∈ T a b} := hSsub_of_pair hab hi hj (by omega) hiS hjS
  have hEsub : E ⊆ {w : W | w ∈ T a b} := by
    intro w hwE
    have hwRange : w ∉ Set.range ι := by
      intro hw
      apply hEnb w hwE
      rw [branch_eq_range hJ hSdata]
      exact hw
    obtain ⟨c, d, hcd, hwint⟩ :
        ∃ c d : Fin n, J.Adj c d ∧ w ∈ trackInterior (T c d) := by
      rcases hSdata.cover w with hw | hw
      · exact absurd ⟨hw.choose, hw.choose_spec.symm⟩ hwRange
      · exact hw
    obtain ⟨m, hm, hmw⟩ := (mem_trackInterior_iff (T c d) w).mp hwint
    have hmE : (T c d)[m + 1]'(by omega) ∈ E := by rw [hmw]; exact hwE
    obtain ⟨i', j', hi', hj', hi'lt, hj'gt, hi'S, hj'S⟩ :=
      separator_hits_both_sides hJ hSdata S E hES hEcl hEnb hcd hm hmE
    have hSsub' : S ⊆ {t : W | t ∈ T c d} := hSsub_of_pair hcd hi' hj' (by omega) hi'S hj'S
    have hxT : x ∈ T c d := hSsub' hxS
    have hyT : y ∈ T c d := hSsub' hyS
    have hedgeEq := same_original_edge_of_two_common hSdata hab hcd hxy
      (List.getElem_mem _) (List.getElem_mem _) hxT hyT
    have hwlist : w ∈ T c d :=
      mem_track_of_mem_trackInterior hwint
    rcases Sym2.eq_iff.mp hedgeEq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · subst c
      subst d
      exact hwlist
    · have hac' : c = b := hbc.symm
      have hbd' : d = a := had.symm
      subst c
      subst d
      rw [hSdata.rev a b hab] at hwlist
      simpa using hwlist
  have hVsub : E ∪ S ⊆ {w : W | w ∈ T a b} := Set.union_subset hEsub hSsub
  refine ⟨T a b, isBranch_of_isSubdivisionWith hJ hSdata hab, hVsub,
    edges_subset_trackEdges_of_subset hSdata hab hVsub⟩

end PaperLib.PerfectGraph
