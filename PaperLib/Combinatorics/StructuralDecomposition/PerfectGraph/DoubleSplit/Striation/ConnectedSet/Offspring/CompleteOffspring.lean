/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.AntirungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.AntirungSurgery
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.OddHole
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The two offspring of an antistrip are complete

Let `T = (X, Z, Y)` be an antistrip, and let `R` be an odd path from `r` to `s` that misses `T` and
whose interior has no neighbours in `T`. Suppose every antirung of `T` has one end adjacent to `r`
and the other adjacent to `s`, and no vertex of `X ∪ Y` is adjacent to both. This file shows that
the offspring of `T` belonging to the neighbours of `r` is complete to the one belonging to the
neighbours of `s`. A nonedge between them can be moved, by surgery on antirungs, to a nonedge `pq`
with both ends in `X` or both in `Y`. Such `p` and `q` have a common neighbour `d` on any strip that
is parallel or co-parallel to `T`, and then `d-p-r-R-s-q-d` is an odd hole.

## Main results

* `offspringVertices_complete_of_common_neighbours`: the offspring are complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let the strip `S` be parallel or co-parallel to the antistrip `T`. Two vertices that both lie in
the first set of `T`, or both lie in its last set, have a common neighbour in `S`. One end set of
`S` is complete to the first and middle sets of `T`, and the other is complete to the middle and
last sets. -/
theorem exists_strip_common_neighbour_of_same_end {G : SimpleGraph V} {Sx Tx : Set V × Set V ×
    Set V}
    (hS : IsStrip G Sx) (hpc : ParallelStripAntistrip G Sx Tx ∨ CoParallel G Sx Tx)
    {p q : V} (hpos : (p ∈ Tx.1 ∧ q ∈ Tx.1) ∨ (p ∈ Tx.2.2 ∧ q ∈ Tx.2.2)) :
    ∃ d ∈ stripVertices Sx, G.Adj d p ∧ G.Adj d q := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  obtain ⟨-, -, -, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hS
  have hA : a ∈ stripVertices (A, C, B) := Or.inl (Or.inl ha)
  have hB : b ∈ stripVertices (A, C, B) := Or.inl (Or.inr hb)
  rcases hpos with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rcases hpc with h | h
    · exact ⟨a, hA, h.1.1 ha (Or.inl hp), h.1.1 ha (Or.inl hq)⟩
    · exact ⟨b, hB, h.1.2 hb (Or.inl hp), h.1.2 hb (Or.inl hq)⟩
  · rcases hpc with h | h
    · exact ⟨b, hB, h.1.2 hb (Or.inl hp), h.1.2 hb (Or.inl hq)⟩
    · exact ⟨a, hA, h.1.1 ha (Or.inl hp), h.1.1 ha (Or.inl hq)⟩

omit [DecidableEq V] [Fintype V] in
/-- Unpacks an offspring vertex into its antirung, endpoints, and endpoint adjacencies to `r` and
`s`. -/
private lemma offspring_antirung_data {G : SimpleGraph V} {Tx : Set V × Set V × Set V}
    {r s u : V}
    (hsplit : ∀ (Q : List V) (x y : V), IsSRung Gᶜ Tx Q → IsPathFrom Gᶜ Q x y →
      (G.Adj r x ∧ G.Adj s y) ∨ (G.Adj s x ∧ G.Adj r y))
    (hXY : ∀ z ∈ Tx.1 ∪ Tx.2.2, ¬ (G.Adj r z ∧ G.Adj s z))
    (hu : u ∈ offspringVertices G Tx {z : V | G.Adj r z}) :
    ∃ Q a b, IsSRung Gᶜ Tx Q ∧ u ∈ Q ∧ IsPathFrom Gᶜ Q a b ∧ a ∈ Tx.1 ∧ b ∈ Tx.2.2 ∧
      G.Adj r a ∧ ¬ G.Adj s a ∧ G.Adj s b ∧ ¬ G.Adj r b := by
  obtain ⟨Q, hQ, huQ, x₁, hx₁h, hrx₁⟩ := hu
  obtain ⟨a, b, hpath, haX, hbY⟩ := exists_ends_of_isSRung Tx Q hQ
  have hax : a = x₁ := Option.some.inj (hpath.2.1.symm.trans hx₁h)
  subst hax
  have hsa : ¬ G.Adj s a := fun h => hXY a (Or.inl haX) ⟨hrx₁, h⟩
  have hsb : G.Adj s b := by
    rcases hsplit Q a b hQ hpath with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hsa
  have hrb : ¬ G.Adj r b := fun h => hXY b (Or.inr hbY) ⟨h, hsb⟩
  exact ⟨Q, a, b, hQ, huQ, hpath, haX, hbY, hrx₁, hsa, hsb, hrb⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `T` be an antistrip, and let `R` be an odd path from `r` to `s` that
misses `T` and whose interior has no neighbours in `T`. Suppose every antirung of `T` has one end
adjacent to `r` and the other adjacent to `s`, and no vertex of the end sets of `T` is adjacent to
both. Suppose also that any two vertices both in the first set of `T`, or both in its last set, have
a common neighbour off `R` with no neighbour on `R`. Then the offspring vertices of `T` for the
neighbours of `r` are complete to those for the neighbours of `s`. -/
theorem offspringVertices_complete_of_common_neighbours [Finite V] {G : SimpleGraph V} (hG :
    IsBerge G)
    {Tx : Set V × Set V × Set V} (hTx : IsAntistrip G Tx)
    {R : List V} {r s : V} (hR : IsPathFrom G R r s) (hodd : Odd (pathLength R))
    (hsplit : ∀ (Q : List V) (x y : V), IsSRung Gᶜ Tx Q → IsPathFrom Gᶜ Q x y →
      (G.Adj r x ∧ G.Adj s y) ∨ (G.Adj s x ∧ G.Adj r y))
    (hXY : ∀ z ∈ Tx.1 ∪ Tx.2.2, ¬ (G.Adj r z ∧ G.Adj s z))
    (hout : ∀ z ∈ stripVertices Tx, z ∉ R)
    (hintanti : ∀ z ∈ stripVertices Tx, ∀ w ∈ interior R, ¬ G.Adj z w)
    (hcomm : ∀ p q : V, ((p ∈ Tx.1 ∧ q ∈ Tx.1) ∨ (p ∈ Tx.2.2 ∧ q ∈ Tx.2.2)) →
      ∃ d : V, G.Adj d p ∧ G.Adj d q ∧ d ∉ R ∧ ∀ w ∈ R, ¬ G.Adj d w) :
    G.IsCompleteBetween (offspringVertices G Tx {z : V | G.Adj r z})
      (offspringVertices G Tx {z : V | G.Adj s z}) := by
  have := Fintype.ofFinite V
  classical
  have hdXY : ∀ w, w ∈ Tx.1 → w ∉ Tx.2.2 := by
    obtain ⟨X, Z, Y⟩ := Tx; obtain ⟨h1, -⟩ := hTx; exact fun w hw => Set.disjoint_left.mp h1 hw
  intro u hu v hv
  by_contra hno
  obtain ⟨Q, a, b, hQ, huQ, hpath, haX, hbY, hra, hsa, hsb, hrb⟩ :=
    offspring_antirung_data hsplit hXY hu
  obtain ⟨Q', a', b', hQ', hvQ', hpath', haX', hbY', hsa', hra', hrb', hsb'⟩ :=
    offspring_antirung_data (fun Q x y hQ hp => (hsplit Q x y hQ hp).symm)
      (fun z hz ⟨h1, h2⟩ => hXY z hz ⟨h2, h1⟩) hv
  have huV : u ∈ stripVertices Tx := mem_stripVertices_of_mem_srung hQ huQ
  have hvV : v ∈ stripVertices Tx := mem_stripVertices_of_mem_srung hQ' hvQ'
  have hole : ∀ p q : V, p ∈ stripVertices Tx → q ∈ stripVertices Tx →
      G.Adj r p → ¬ G.Adj s p → G.Adj s q → ¬ G.Adj r q → ¬ G.Adj p q →
      ((p ∈ Tx.1 ∧ q ∈ Tx.1) ∨ (p ∈ Tx.2.2 ∧ q ∈ Tx.2.2)) → False := by
    intro p q hpV hqV hrp hsp hsq hrq hpq hpos
    obtain ⟨d, hdp, hdq, hdR, hdnone⟩ := hcomm p q hpos
    exact no_nonedge_with_common_neighbour hG hR hodd hrp hsp hsq hrq
      hpq hdp hdq (hout p hpV) (hout q hqV) hdR (hintanti p hpV) (hintanti q hqV) hdnone
  by_cases hub : u = b
  · have hune : u ≠ a := fun h => hdXY a haX (h ▸ hub ▸ hbY)
    by_cases hvb' : v = b'
    · exact hole v u hvV huV (hvb' ▸ hrb') (hvb' ▸ hsb') (hub ▸ hsb) (hub ▸ hrb)
        (fun h => hno h.symm) (Or.inr ⟨hvb' ▸ hbY', hub ▸ hbY⟩)
    · obtain ⟨P, hP, hPfrom⟩ := exists_sRung_of_reachThroughZ hTx haX' hbY
        (reachThroughZ_head hQ' hpath' hvQ' hvb') (reachThroughZ_last hQ hpath huQ hune)
        (fun h => hno h.symm)
      rcases hsplit P a' b hP hPfrom with ⟨h, -⟩ | ⟨-, h⟩
      · exact hra' h
      · exact hrb h
  · by_cases hva' : v = a'
    · by_cases hua : u = a
      · exact hole u v huV hvV (hua ▸ hra) (hua ▸ hsa) (hva' ▸ hsa') (hva' ▸ hra')
          hno (Or.inl ⟨hua ▸ haX, hva' ▸ haX'⟩)
      · have hvb' : v ≠ b' := fun h => hdXY a' haX' (hva' ▸ h ▸ hbY')
        obtain ⟨P, hP, hPfrom⟩ := exists_sRung_of_reachThroughZ hTx haX' hbY
          (reachThroughZ_head hQ' hpath' hvQ' hvb') (reachThroughZ_last hQ hpath huQ hua)
          (fun h => hno h.symm)
        rcases hsplit P a' b hP hPfrom with ⟨h, -⟩ | ⟨-, h⟩
        · exact hra' h
        · exact hrb h
    · obtain ⟨P, hP, hPfrom⟩ := exists_sRung_of_reachThroughZ hTx haX hbY'
        (reachThroughZ_head hQ hpath huQ hub) (reachThroughZ_last hQ' hpath' hvQ' hva') hno
      rcases hsplit P a b' hP hPfrom with ⟨-, h⟩ | ⟨h, -⟩
      · exact hsb' h
      · exact hsa h

end PaperLib.PerfectGraph
