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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowConnectivityTools
import Mathlib.Tactic.TypeStar

/-!
# Deleting a branch keeps the graph connected

In a cyclically 3-connected graph `H`, deleting all vertices of a branch leaves a connected set. The
branch comes from an edge `ab` of a 3-connected graph `J`. Every other vertex of `J` gives a
branch-vertex that survives, any two of these are joined because `J` minus `a` and `b` is connected,
and every other subdividing track survives whole.

## Main results

* `branch_complement_connected`: the vertices off a branch form a connected set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- An element at an interior index of a list belongs to `trackInterior`. -/
private theorem mem_interior_of_index {l : List W} {j : ℕ} (hj : j + 1 < l.length)
    (h0 : 0 < j) : l[j]'(by omega) ∈ trackInterior l := by
  refine (mem_trackInterior_iff l _).mpr ⟨j - 1, by omega, ?_⟩
  exact getElem_eq_of_index_eq l (by omega) (by omega) (by omega)

omit [Fintype W] [DecidableEq W] in
/-- Every vertex surviving outside the branch `T a b` reaches the image of a surviving vertex of
`J`. -/
private theorem reachableIn_image_of_mem_compl {M : ℕ} {J : SimpleGraph (Fin M)} {H : SimpleGraph W}
    {ι : Fin M → W} {T : Fin M → Fin M → List W} (hS : IsSubdivisionWith J H ι T)
    {a b : Fin M} (hab : J.Adj a b) {X : Set W} (hXiff : ∀ z : W, z ∈ X ↔ z ∉ T a b)
    (hTa : ι a ∈ T a b) (hTb : ι b ∈ T a b)
    (hbase : ∀ c : Fin M, c ≠ a → c ≠ b → ι c ∈ X)
    (hinner : ∀ c d : Fin M, J.Adj c d → s(c, d) ≠ s(a, b) →
      ∀ (j : ℕ) (hj : j + 1 < (T c d).length), 0 < j → (T c d)[j]'(by omega) ∈ X)
    {z : W} (hz : z ∈ X) :
    ∃ c : Fin M, c ≠ a ∧ c ≠ b ∧ ReachableIn H X z (ι c) := by
  rcases hS.cover z with ⟨c, rfl⟩ | ⟨c, d, hcd, hint⟩
  · have hca : c ≠ a := by rintro rfl; exact (hXiff _).mp hz hTa
    have hcb : c ≠ b := by rintro rfl; exact (hXiff _).mp hz hTb
    exact ⟨c, hca, hcb, ReachableIn.refl hz⟩
  · have hzT : z ∈ T c d := mem_track_of_mem_trackInterior hint
    have hne : s(c, d) ≠ s(a, b) := by
      intro hc
      refine (hXiff z).mp hz ?_
      rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hzT; exact hzT
      · rw [h1, h2, hS.rev a b hab] at hzT; exact List.mem_reverse.mp hzT
    obtain ⟨k, hk2, hkz⟩ := (mem_trackInterior_iff (T c d) z).mp hint
    obtain ⟨⟨-, -, hadj⟩, -, -⟩ := id (hS.track c d hcd)
    have hchain : List.IsChain H.Adj (T c d) := List.isChain_iff_getElem.mpr hadj
    by_cases hcok : c ≠ a ∧ c ≠ b
    · refine ⟨c, hcok.1, hcok.2, ?_⟩
      refine reachableIn_of_chain ((T c d).take (k + 2)) (hchain.take _) ?_ ?_ ?_
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [List.length_take] at hj
        rw [List.getElem_take]
        by_cases h0 : j = 0
        · subst h0
          rw [track_head (hS.track c d hcd) (by omega)]
          exact hbase c hcok.1 hcok.2
        · exact hinner c d hcd hne j (by omega) (by omega)
      · have hlen : k + 1 < ((T c d).take (k + 2)).length := by rw [List.length_take]; omega
        have h0 : ((T c d).take (k + 2))[k + 1]'hlen = (T c d)[k + 1]'(by omega) := by
          rw [List.getElem_take]
        rw [← hkz, ← h0]; exact List.getElem_mem _
      · have hlen0 : 0 < ((T c d).take (k + 2)).length := by rw [List.length_take]; omega
        have h0 : ((T c d).take (k + 2))[0]'hlen0 = (T c d)[0]'(by omega) := by
          rw [List.getElem_take]
        rw [← track_head (hS.track c d hcd) (by omega), ← h0]; exact List.getElem_mem _
    · have hc' : c = a ∨ c = b := by
        by_contra hcon; push Not at hcon; exact hcok ⟨hcon.1, hcon.2⟩
      have hda : d ≠ a := by
        intro hda
        rcases hc' with h | h
        · exact hcd.ne (h.trans hda.symm)
        · exact hne (by rw [h, hda, Sym2.eq_swap])
      have hdb : d ≠ b := by
        intro hdb
        rcases hc' with h | h
        · exact hne (by rw [h, hdb])
        · exact hcd.ne (h.trans hdb.symm)
      refine ⟨d, hda, hdb, ?_⟩
      refine reachableIn_of_chain ((T c d).drop (k + 1)) (hchain.drop _) ?_ ?_ ?_
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [List.length_drop] at hj
        rw [List.getElem_drop]
        by_cases hlast : (k + 1 + j) + 1 = (T c d).length
        · have hdl : (T c d)[k + 1 + j]'(by omega) = ι d := by
            rw [getElem_eq_of_index_eq (T c d) (by omega : k + 1 + j = (T c d).length - 1)
              (by omega) (by omega)]
            exact track_getLast (hS.track c d hcd) (by omega)
          rw [hdl]; exact hbase d hda hdb
        · exact hinner c d hcd hne (k + 1 + j) (by omega) (by omega)
      · have hlen0 : 0 < ((T c d).drop (k + 1)).length := by rw [List.length_drop]; omega
        have h0 : ((T c d).drop (k + 1))[0]'hlen0 = (T c d)[k + 1 + 0]'(by omega) := by
          rw [List.getElem_drop]
        have h1 : (T c d)[k + 1 + 0]'(by omega) = (T c d)[k + 1]'(by omega) :=
          getElem_eq_of_index_eq (T c d) (by omega) (by omega) (by omega)
        rw [← hkz, ← h1, ← h0]; exact List.getElem_mem _
      · have hlen : (T c d).length - 1 - (k + 1) < ((T c d).drop (k + 1)).length := by
          rw [List.length_drop]; omega
        have h0 : ((T c d).drop (k + 1))[(T c d).length - 1 - (k + 1)]'hlen
            = (T c d)[k + 1 + ((T c d).length - 1 - (k + 1))]'(by omega) := by
          rw [List.getElem_drop]
        have h1 : (T c d)[k + 1 + ((T c d).length - 1 - (k + 1))]'(by omega)
            = (T c d)[(T c d).length - 1]'(by omega) :=
          getElem_eq_of_index_eq (T c d) (by omega) (by omega) (by omega)
        rw [← track_getLast (hS.track c d hcd) (by omega), ← h1, ← h0]; exact List.getElem_mem _

omit [DecidableEq W] [Fintype W] in
/-- In a cyclically 3-connected graph, the vertices that are not on a given branch with at least two
vertices form a connected set. -/
theorem branch_complement_connected [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H)
    {q : List W} (hq : IsBranch H q) (hq2 : 2 ≤ q.length) :
    ConnectedSet H ({x : W | x ∈ q}ᶜ) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨M, J, hJ, hsub⟩ := hc3
  obtain ⟨ι, T, hS⟩ := hsub
  have hdeg := three_le_degree_of_three_connected J hJ
  obtain ⟨a, b, hab, hEq⟩ := exists_trackEdges_eq_of_isBranch
    hS.inj hS.track hS.len hS.rev hS.disj hS.new hS.cover hS.edges hdeg hq hq2
  set X : Set W := {x : W | x ∈ q}ᶜ with hXdef
  have hTlen : 2 ≤ (T a b).length := by
    have := hS.len a b hab
    simp only [trackLength] at this
    omega
  have hmemq : ∀ z : W, z ∈ q ↔ z ∈ T a b := by
    intro z
    exact ⟨fun h => mem_of_trackEdges_eq hq2 hEq h,
      fun h => mem_of_trackEdges_eq hTlen hEq.symm h⟩
  have hXiff : ∀ z : W, z ∈ X ↔ z ∉ T a b := by
    intro z
    simp only [hXdef, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact not_congr (hmemq z)
  have hTa : ι a ∈ T a b := List.mem_of_head? (hS.track a b hab).2.1
  have hTb : ι b ∈ T a b := List.mem_of_getLast? (hS.track a b hab).2.2
  -- images of vertices other than `a`, `b` survive
  have hbase : ∀ c : Fin M, c ≠ a → c ≠ b → ι c ∈ X := by
    intro c hca hcb
    rw [hXiff]
    intro hc
    by_cases hint : ι c ∈ trackInterior (T a b)
    · exact hS.new a b hab _ hint ⟨c, rfl⟩
    · rcases mem_ends_of_mem (hS.track a b hab).2.1
        (hS.track a b hab).2.2 hc hint with h | h
      · exact hca (hS.inj h)
      · exact hcb (hS.inj h)
  -- a whole subdividing track other than the branch, both of whose ends survive, lies in `X`
  have hinner : ∀ c d : Fin M, J.Adj c d → s(c, d) ≠ s(a, b) →
      ∀ (j : ℕ) (hj : j + 1 < (T c d).length), 0 < j → (T c d)[j]'(by omega) ∈ X := by
    intro c d hcd hne j hj h0
    rw [hXiff]
    exact hS.disj c d a b hcd hab hne _ (mem_interior_of_index hj h0)
  have hedge : ∀ c d : Fin M, J.Adj c d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      ReachableIn H X (ι c) (ι d) := by
    intro c d hcd hca hcb hda hdb
    have hne : s(c, d) ≠ s(a, b) := by
      intro hc
      rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hca h1
      · exact hcb h1
    obtain ⟨⟨-, -, hadj⟩, hhd, hlt⟩ := id (hS.track c d hcd)
    refine reachableIn_of_chain (T c d) (List.isChain_iff_getElem.mpr hadj) ?_
      (List.mem_of_head? hhd) (List.mem_of_getLast? hlt)
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    by_cases h0 : j = 0
    · subst h0
      have : (T c d)[0]'hj = ι c := track_head (hS.track c d hcd) hj
      rw [this]; exact hbase c hca hcb
    by_cases hlast : j + 1 = (T c d).length
    · have : (T c d)[j]'hj = ι d := by
        rw [getElem_eq_of_index_eq (T c d) (by omega : j = (T c d).length - 1) hj (by omega)]
        exact track_getLast (hS.track c d hcd) (by omega)
      rw [this]; exact hbase d hda hdb
    · exact hinner c d hcd hne j (by omega) (by omega)
  -- any two surviving images are joined inside `X`
  have hall : ∀ p r : Fin M, p ≠ a → p ≠ b → r ≠ a → r ≠ b → ReachableIn H X (ι p) (ι r) := by
    intro p r hpa hpb hra hrb
    have hcard : ({a, b} : Set (Fin M)).ncard < 3 := by
      have h1 := Set.ncard_insert_le a ({b} : Set (Fin M))
      have h2 : ({b} : Set (Fin M)).ncard = 1 := Set.ncard_singleton b
      omega
    have hc := hJ.2 _ hcard
    have hpm : p ∈ ((({a, b} : Set (Fin M)))ᶜ) := by
      rintro (h | h)
      · exact hpa h
      · exact hpb h
    have hrm : r ∈ ((({a, b} : Set (Fin M)))ᶜ) := by
      rintro (h | h)
      · exact hra h
      · exact hrb h
    obtain ⟨wk⟩ := hc.preconnected ⟨p, hpm⟩ ⟨r, hrm⟩
    exact reachableIn_of_walk (H := H) (X := X)
      (fun c : ↥((({a, b} : Set (Fin M)))ᶜ) => ι (c : Fin M))
      (fun c => hbase _ (fun h => c.2 (Or.inl h)) (fun h => c.2 (Or.inr h)))
      (fun c d hcd => hedge c.1 d.1 hcd (fun h => c.2 (Or.inl h)) (fun h => c.2 (Or.inr h))
        (fun h => d.2 (Or.inl h)) (fun h => d.2 (Or.inr h))) wk
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨c, hca, hcb, hrc⟩ :=
    reachableIn_image_of_mem_compl hS hab hXiff hTa hTb hbase hinner hu
  obtain ⟨d, hda, hdb, hrd⟩ :=
    reachableIn_image_of_mem_compl hS hab hXiff hTa hTb hbase hinner hv
  obtain ⟨h1, h2, hr⟩ :=
    (hrc.trans (hall c d hca hcb hda hdb)).trans hrd.symm
  exact hr

end PaperLib.PerfectGraph
