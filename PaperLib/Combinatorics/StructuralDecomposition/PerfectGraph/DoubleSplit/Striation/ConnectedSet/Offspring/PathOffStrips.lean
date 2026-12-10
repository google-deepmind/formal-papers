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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.AntirungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Antistrips
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.CompleteOffspring
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.PathStripParallel
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.TwistOrCopy
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import Mathlib.Tactic.TypeStar

/-!
# Offspring for a path with no strip neighbours

Let `R` be an odd path from `r` to `s` with vertex set `F`, off a striation of a Berge graph, such
that `F` has no neighbours on the strips. Suppose every vertex of an antistrip is adjacent to `r` or
`s`, every vertex of a middle set of an antistrip is adjacent to both, no vertex of an end set of an
antistrip is adjacent to both, and the interior of `R` has no neighbours on the antistrips. These
are the facts that the attachment theorem for knots gives about such a set. This file defines
`pathEndNeighbours`, which gives the neighbours of `r` or of `s`, and proves four facts. Every
antirung has one end adjacent to `r` and the other adjacent to `s`, by an odd hole in `G` or its
complement. The two offspring of each antistrip are complete to each other, and so they are
disjoint. Finally, every strip forms a twist with the path strip on two offspring, or `r` and `s`
copy the ends of some strip on every antistrip.

## Main definitions

* `pathEndNeighbours`: the neighbours of one end of the path

## Main results

* `antirung_ends_adj_different_path_ends`: the ends of an antirung see different ends of the path
* `offspringVertices_complete`: the two offspring are complete
* `twist_or_copy_of_path_off_strips`: a twist or a copied strip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of neighbours of `r` for `true`, and the set of neighbours of `s` for `false`. -/
@[expose] def pathEndNeighbours (Gx : SimpleGraph V) (r s : V) : Bool → Set V
  | true => {z : V | Gx.Adj r z}
  | false => {z : V | Gx.Adj s z}

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a striation `(S, T)`, and let `R` be an odd path from `r` to `s ≠ r` whose
vertex set `F` lies off the striation and has no neighbours on the strips. Suppose every vertex of
an antistrip is adjacent to `r` or to `s`, every vertex of the middle set of an antistrip is
adjacent to both, no vertex of an end set of an antistrip is adjacent to both, and the interior of
`R` has no neighbours on the antistrips. Then every antirung from `x` to `y` has `x` adjacent to `r`
and `y` adjacent to `s`, or `x` adjacent to `s` and `y` adjacent to `r`. -/
theorem antirung_ends_adj_different_path_ends [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ)
    {R : List V} {r s : V}
    (hR : IsPathFrom Gx R r s) (hRset : {v : V | v ∈ R} = F)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (hcover : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ∨ Gx.Adj s z))
    (hZ : ∀ (k : Fin n) (z : V), z ∈ (T k).2.1 → (Gx.Adj r z ∧ Gx.Adj s z))
    (hXY : ∀ (k : Fin n) (z : V), z ∈ (T k).1 ∪ (T k).2.2 → ¬ (Gx.Adj r z ∧ Gx.Adj s z))
    (j : Fin n) {Q : List V} (hQ : IsSRung Gxᶜ (T j) Q) {x y : V}
    (hQxy : IsPathFrom Gxᶜ Q x y) :
    (Gx.Adj r x ∧ Gx.Adj s y) ∨ (Gx.Adj s x ∧ Gx.Adj r y) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, hpab, haX, hbY⟩ := exists_ends_of_isSRung (T j) Q hQ
  obtain ⟨rfl, rfl⟩ := end_eq_of_same_path hQxy hpab
  have hXsub : ∀ Tx : Set V × Set V × Set V, Tx.1 ⊆ stripVertices Tx := by
    rintro ⟨X, Z, Y⟩ z hz; exact Or.inl (Or.inl hz)
  have hYsub : ∀ Tx : Set V × Set V × Set V, Tx.2.2 ⊆ stripVertices Tx := by
    rintro ⟨X, Z, Y⟩ z hz; exact Or.inl (Or.inr hz)
  have hrF : r ∈ F := hRset ▸ (mem_of_head?_eq_some hR.2.1)
  have hsF : s ∈ F := hRset ▸ (mem_of_getLast?_eq_some hR.2.2)
  have hnx := hXY j x (Or.inl haX)
  have hny := hXY j y (Or.inr hbY)
  rcases hcover j x (hXsub (T j) haX) with hx | hx <;>
    rcases hcover j y (hYsub (T j) hbY) with hy | hy
  · exact absurd (false_of_antirung_ends_adj_same_path_end hG hL hFsub hnoS j hQ hQxy hrF hsF
      hx hy (fun h => hnx ⟨hx, h⟩) (fun h => hny ⟨hy, h⟩) (fun z hz => (hZ j z hz).2)) id
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact absurd (false_of_antirung_ends_adj_same_path_end hG hL hFsub hnoS j hQ hQxy hsF hrF
      hx hy (fun h => hnx ⟨h, hx⟩) (fun h => hny ⟨h, hy⟩) (fun z hz => (hZ j z hz).1)) id

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a striation `(S, T)`, and let `R` be an odd path from `r` to `s ≠ r` whose
vertex set `F` lies off the striation and has no neighbours on the strips. Suppose every vertex of
an antistrip is adjacent to `r` or to `s`, every vertex of the middle set of an antistrip is
adjacent to both, no vertex of an end set of an antistrip is adjacent to both, and the interior of
`R` has no neighbours on the antistrips. Then for every antistrip, its offspring vertices for the
neighbours of `r` are complete to its offspring vertices for the neighbours of `s`. -/
theorem offspringVertices_complete [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ)
    {R : List V} {r s : V}
    (hR : IsPathFrom Gx R r s) (hodd : Odd (pathLength R)) (hRset : {v : V | v ∈ R} = F)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (hcover : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ∨ Gx.Adj s z))
    (hZ : ∀ (k : Fin n) (z : V), z ∈ (T k).2.1 → (Gx.Adj r z ∧ Gx.Adj s z))
    (hXY : ∀ (k : Fin n) (z : V), z ∈ (T k).1 ∪ (T k).2.2 → ¬ (Gx.Adj r z ∧ Gx.Adj s z))
    (hint : ∀ k : Fin n,
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k)))
    (j : Fin n) :
    Gx.IsCompleteBetween (offspringVertices Gx (T j) (pathEndNeighbours Gx r s true))
      (offspringVertices Gx (T j) (pathEndNeighbours Gx r s false)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hstrips, hantis, -, -, -, -, -, hm2, hn2, -, -, hparall, -⟩ := id hL
  let i₀ : Fin m := ⟨0, by omega⟩
  have hFR : ∀ w ∈ R, w ∈ F := fun w hw => hRset ▸ hw
  have hout : ∀ z ∈ stripVertices (T j), z ∉ R := fun z hz hzR =>
    hFsub (hFR z hzR) (stripVertices_T_subset S T j hz)
  have hintanti : ∀ z ∈ stripVertices (T j), ∀ w ∈ interior R, ¬ Gx.Adj z w :=
    fun z hz w hw hadj => hint j hw hz hadj.symm
  have hcomm : ∀ p q : V, ((p ∈ (T j).1 ∧ q ∈ (T j).1) ∨ (p ∈ (T j).2.2 ∧ q ∈ (T j).2.2)) →
      ∃ d : V, Gx.Adj d p ∧ Gx.Adj d q ∧ d ∉ R ∧ ∀ w ∈ R, ¬ Gx.Adj d w := by
    intro p q hpos
    obtain ⟨d, hd, h1, h2⟩ := exists_strip_common_neighbour_of_same_end (hstrips i₀)
      (hparall i₀ j) hpos
    exact ⟨d, h1, h2,
      fun hdR => hFsub (hFR d hdR) (stripVertices_S_subset S T i₀ hd),
      fun w hw hadj => hnoS i₀ (hFR w hw) hd hadj.symm⟩
  exact offspringVertices_complete_of_common_neighbours hG (hantis j) hR hodd
    (fun Q x y hQ hp =>
        antirung_ends_adj_different_path_ends hG hL hFsub hR hRset hnoS hcover hZ hXY j hQ
          hp)
    (hXY j) hout hintanti hcomm

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a striation `(S, T)`, and let `R` be an odd path from `r` to `s ≠ r` whose
vertex set `F` lies off the striation and has no neighbours on the strips. Suppose every vertex of
an antistrip is adjacent to `r` or to `s`, every vertex of the middle set of an antistrip is
adjacent to both, no vertex of an end set of an antistrip is adjacent to both, and the interior of
`R` has no neighbours on the antistrips. Then for every antistrip, its offspring vertices for the
neighbours of `r` and for the neighbours of `s` are disjoint. This follows from the completeness,
since no vertex is adjacent to itself. -/
theorem offspringVertices_disjoint [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ)
    {R : List V} {r s : V}
    (hR : IsPathFrom Gx R r s) (hodd : Odd (pathLength R)) (hRset : {v : V | v ∈ R} = F)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (hcover : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ∨ Gx.Adj s z))
    (hZ : ∀ (k : Fin n) (z : V), z ∈ (T k).2.1 → (Gx.Adj r z ∧ Gx.Adj s z))
    (hXY : ∀ (k : Fin n) (z : V), z ∈ (T k).1 ∪ (T k).2.2 → ¬ (Gx.Adj r z ∧ Gx.Adj s z))
    (hint : ∀ k : Fin n,
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k)))
    (j : Fin n) :
    Disjoint (offspringVertices Gx (T j) (pathEndNeighbours Gx r s true)) (offspringVertices Gx (T
        j) (pathEndNeighbours Gx r s false)) := by
  classical
  have := Fintype.ofFinite V
  refine Set.disjoint_left.mpr (fun v hv hv' => ?_)
  exact absurd (offspringVertices_complete hG hL hFsub hR hodd hRset hnoS hcover hZ hXY hint j
    hv hv') Gx.irrefl

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a striation `(S, T)`, and let `R` be an odd path from `r` to `s ≠ r` whose
vertex set `F` lies off the striation and has no neighbours on the strips. Suppose every vertex of
an antistrip is adjacent to `r` or to `s`, every vertex of the middle set of an antistrip is
adjacent to both, no vertex of an end set of an antistrip is adjacent to both, and the interior of
`R` has no neighbours on the antistrips. Then either every strip forms a twist with the path strip
of `R` on two nonempty offspring, or some strip has ends `a` and `b`, one in each end set, such that
on every antistrip `r` has the same neighbours as `a` and `s` has the same neighbours as `b`. -/
theorem twist_or_copy_of_path_off_strips [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ)
    {R : List V} {r s : V}
    (hR : IsPathFrom Gx R r s) (hRset : {v : V | v ∈ R} = F)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (hcover : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ∨ Gx.Adj s z))
    (hZ : ∀ (k : Fin n) (z : V), z ∈ (T k).2.1 → (Gx.Adj r z ∧ Gx.Adj s z))
    (hXY : ∀ (k : Fin n) (z : V), z ∈ (T k).1 ∪ (T k).2.2 → ¬ (Gx.Adj r z ∧ Gx.Adj s z))
    (hint : ∀ k : Fin n,
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k))) :
    (∀ i : Fin m, ∃ p q : Fin n × Bool, p ≠ q ∧
        (offspringVertices Gx (T p.1) (pathEndNeighbours Gx r s p.2)).Nonempty ∧
        (offspringVertices Gx (T q.1) (pathEndNeighbours Gx r s q.2)).Nonempty ∧
        IsTwist Gx (pathStrip R r s) (S i)
          (offspring Gx (T p.1) (pathEndNeighbours Gx r s p.2))
          (offspring Gx (T q.1) (pathEndNeighbours Gx r s q.2))) ∨
      (∃ (i : Fin m) (a b : V),
        ((a ∈ (S i).1 ∧ b ∈ (S i).2.2) ∨ (a ∈ (S i).2.2 ∧ b ∈ (S i).1)) ∧
        (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (Gx.Adj r w ↔ Gx.Adj a w)) ∧
        (∀ (j : Fin n) (w : V), w ∈ stripVertices (T j) → (Gx.Adj s w ↔ Gx.Adj b w))) := by
  have := Fintype.ofFinite V
  classical
  have hXsub : ∀ Tx : Set V × Set V × Set V, Tx.1 ⊆ stripVertices Tx := by
    rintro ⟨X, Z, Y⟩ z hz; exact Or.inl (Or.inl hz)
  have hsplit : ∀ (j : Fin n) (Q : List V) (x y : V), IsSRung Gxᶜ (T j) Q →
      IsPathFrom Gxᶜ Q x y → (Gx.Adj r x ∧ Gx.Adj s y) ∨ (Gx.Adj s x ∧ Gx.Adj r y) :=
    fun j Q x y hQ hp =>
        antirung_ends_adj_different_path_ends hG hL hFsub hR hRset hnoS hcover hZ hXY j hQ
          hp
  refine twist_or_copy_of_pathStrip_parallel hL (pathEndNeighbours Gx r s)
    (fun j => parallel_pathStrip_offspring (hL.2.1 j) (hsplit j) (hZ j) (hXY j)
      (hint j))
    (fun j => coParallel_pathStrip_offspring (hL.2.1 j) (hsplit j) (hZ j) (hXY j)
      (hint j))
    (fun j => offspringVertices_union_eq (hL.2.1 j)
      (fun z hz => hcover j z (hXsub (T j) hz)))

end PaperLib.PerfectGraph
