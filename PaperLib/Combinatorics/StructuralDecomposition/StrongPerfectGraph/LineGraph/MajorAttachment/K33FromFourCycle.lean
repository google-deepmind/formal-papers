/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Recognising `K₃,₃`

This file shows that a 3-connected graph with a four-cycle of degree-three vertices and two extra
vertices attached in the right pattern is `K₃,₃`. It is used when the major attachment argument
identifies `J`.

## Main results

* `k33_of_four_cycle_degree_three`: the graph being subdivided is `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Build a `K₃,₃` isomorphism from two disjoint triples forming a complete bipartite graph. -/
private theorem k33_iso_of_parts
    {m : ℕ} {J : SimpleGraph (Fin m)} {a b c d p q : Fin m}
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hap' : a ≠ p) (haq' : a ≠ q)
    (hbc' : b ≠ c) (hbd' : b ≠ d) (hbp' : b ≠ p) (hbq' : b ≠ q)
    (hcd' : c ≠ d) (hcp' : c ≠ p) (hcq' : c ≠ q)
    (hdp' : d ≠ p) (hdq' : d ≠ q) (hpq' : p ≠ q)
    (hall : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q)
    (hab : J.Adj a b) (hbc : J.Adj b c) (hcd : J.Adj c d) (hda : J.Adj d a)
    (hap : J.Adj a p) (hcp : J.Adj c p) (hbq : J.Adj b q) (hdq : J.Adj d q)
    (hpq : J.Adj p q)
    (hnac : ¬ J.Adj a c) (hnaq : ¬ J.Adj a q) (hncq : ¬ J.Adj c q)
    (hnbd : ¬ J.Adj b d) (hnbp : ¬ J.Adj b p) (hndp : ¬ J.Adj d p) :
    Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  apply iso_completeBipartite_three_three ![a, c, q] ![b, d, p]
  · intro i j hij
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact absurd hij hac'
    | 0, 2 => exact absurd hij haq'
    | 1, 0 => exact absurd hij hac'.symm
    | 1, 1 => rfl
    | 1, 2 => exact absurd hij hcq'
    | 2, 0 => exact absurd hij haq'.symm
    | 2, 1 => exact absurd hij hcq'.symm
    | 2, 2 => rfl
  · intro i j hij
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact absurd hij hbd'
    | 0, 2 => exact absurd hij hbp'
    | 1, 0 => exact absurd hij hbd'.symm
    | 1, 1 => rfl
    | 1, 2 => exact absurd hij hdp'
    | 2, 0 => exact absurd hij hbp'.symm
    | 2, 1 => exact absurd hij hdp'.symm
    | 2, 2 => rfl
  · intro i j
    match i, j with
    | 0, 0 => exact hab'
    | 0, 1 => exact had'
    | 0, 2 => exact hap'
    | 1, 0 => exact hbc'.symm
    | 1, 1 => exact hcd'
    | 1, 2 => exact hcp'
    | 2, 0 => exact hbq'.symm
    | 2, 1 => exact hdq'.symm
    | 2, 2 => exact hpq'.symm
  · intro x
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
  · intro i j
    match i, j with
    | 0, 0 => exact hab
    | 0, 1 => exact hda.symm
    | 0, 2 => exact hap
    | 1, 0 => exact hbc.symm
    | 1, 1 => exact hcd
    | 1, 2 => exact hcp
    | 2, 0 => exact hbq.symm
    | 2, 1 => exact hdq.symm
    | 2, 2 => exact hpq.symm
  · intro i j
    match i, j with
    | 0, 0 => exact J.irrefl
    | 0, 1 => exact hnac
    | 0, 2 => exact hnaq
    | 1, 0 => exact fun h => hnac h.symm
    | 1, 1 => exact J.irrefl
    | 1, 2 => exact hncq
    | 2, 0 => exact fun h => hnaq h.symm
    | 2, 1 => exact fun h => hncq h.symm
    | 2, 2 => exact J.irrefl
  · intro i j
    match i, j with
    | 0, 0 => exact J.irrefl
    | 0, 1 => exact hnbd
    | 0, 2 => exact hnbp
    | 1, 0 => exact fun h => hnbd h.symm
    | 1, 1 => exact J.irrefl
    | 1, 2 => exact hndp
    | 2, 0 => exact fun h => hnbp h.symm
    | 2, 1 => exact fun h => hndp h.symm
    | 2, 2 => exact J.irrefl

/-- Let `J` be 3-connected with distinct vertices `a, b, c, d, p, q`, where `a-b-c-d-a` is a cycle
of degree-three vertices, `p` is adjacent to `a` and `c`, and `q` is adjacent to `b` and `d`. Then
`J` is `K₃,₃`, `p` is adjacent to `q`, these are all the vertices, and the listed pairs are
nonadjacent. -/
theorem k33_of_four_cycle_degree_three
    {m : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3)
    {a b c d p q : Fin m} (hnd : [a, b, c, d, p, q].Nodup)
    (hab : J.Adj a b) (hbc : J.Adj b c) (hcd : J.Adj c d) (hda : J.Adj d a)
    (hap : J.Adj a p) (hcp : J.Adj c p) (hbq : J.Adj b q) (hdq : J.Adj d q)
    (hdega : (J.neighborSet a).ncard = 3) (hdegb : (J.neighborSet b).ncard = 3)
    (hdegc : (J.neighborSet c).ncard = 3) (hdegd : (J.neighborSet d).ncard = 3) :
    Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ J.Adj p q ∧
      (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q) ∧
      ¬ J.Adj a c ∧ ¬ J.Adj a q ∧ ¬ J.Adj c q ∧
      ¬ J.Adj b d ∧ ¬ J.Adj b p ∧ ¬ J.Adj d p := by
  classical
  have hn := hnd
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨hab', hac', had', hap', haq'⟩, ⟨hbc', hbd', hbp', hbq'⟩,
    ⟨hcd', hcp', hcq'⟩, ⟨hdp', hdq'⟩, hpq'⟩ := hn
  have hall := six_vertices_of_alternating_degree_three_cycle hJ hab hbc hcd hda hap hcp hbq hdq
    hac' hap' haq' hbd' hbp' hcq' hdp' hpq'
    hdega hdegb hdegc hdegd
  have hNa := fun x (hx : J.Adj a x) =>
    neighbor_of_degree_three hdega hbd' hbp' hdp' hab hda.symm hap hx
  have hNc := fun x (hx : J.Adj c x) =>
    neighbor_of_degree_three hdegc hbd' hbp' hdp' hbc.symm hcd hcp hx
  have hNb := fun x (hx : J.Adj b x) =>
    neighbor_of_degree_three hdegb hac' haq' hcq' hab.symm hbc hbq hx
  have hNd := fun x (hx : J.Adj d x) =>
    neighbor_of_degree_three hdegd hac' haq' hcq' hda hcd.symm hdq hx
  have hnac : ¬ J.Adj a c := fun h => by
    rcases hNa c h with rfl | rfl | rfl
    · exact hbc' rfl
    · exact hcd' rfl
    · exact hcp' rfl
  have hnaq : ¬ J.Adj a q := fun h => by
    rcases hNa q h with rfl | rfl | rfl
    · exact hbq' rfl
    · exact hdq' rfl
    · exact hpq' rfl
  have hncq : ¬ J.Adj c q := fun h => by
    rcases hNc q h with rfl | rfl | rfl
    · exact hbq' rfl
    · exact hdq' rfl
    · exact hpq' rfl
  have hnbd : ¬ J.Adj b d := fun h => by
    rcases hNb d h with rfl | rfl | rfl
    · exact had' rfl
    · exact hcd' rfl
    · exact hdq' rfl
  have hnbp : ¬ J.Adj b p := fun h => by
    rcases hNb p h with rfl | rfl | rfl
    · exact hap' rfl
    · exact hcp' rfl
    · exact hpq' rfl
  have hndp : ¬ J.Adj d p := fun h => by
    rcases hNd p h with rfl | rfl | rfl
    · exact hap' rfl
    · exact hcp' rfl
    · exact hpq' rfl
  have hpq : J.Adj p q := by
    by_contra hh
    have hs : J.neighborSet p ⊆ ({a, c} : Set (Fin m)) := by
      intro x hx
      rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact False.elim (hnbp hx.symm)
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · exact False.elim (hndp hx.symm)
      · exact False.elim (J.irrefl hx)
      · exact False.elim (hh hx)
    have hle := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_pair hac'] at hle
    have := three_le_degree_of_three_connected J hJ p
    omega
  refine ⟨?_, hpq, hall, hnac, hnaq, hncq, hnbd, hnbp, hndp⟩
  exact k33_iso_of_parts hab' hac' had' hap' haq' hbc' hbd' hbp' hbq' hcd' hcp' hcq'
    hdp' hdq' hpq' hall hab hbc hcd hda hap hcp hbq hdq hpq hnac hnaq hncq hnbd hnbp hndp

end PaperLib.PerfectGraph
