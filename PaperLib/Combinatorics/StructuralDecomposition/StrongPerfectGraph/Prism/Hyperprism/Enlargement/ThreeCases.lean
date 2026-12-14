/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.EvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.OddPath
import Mathlib.Tactic.TypeStar

/-!
# The three ways to enlarge a hyperprism

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file collects the three results that give a bigger hyperprism from a minimal connected set with
nonlocal attachments: when some attachment lies in a `C`-set, and when the set is a path of even or
of odd length between an `A`-set and a `B`-set. Each statement repeats one proved in a separate
file.

## Main results

* `biggerHyperprism_case_interior`: an attachment in a `C`-set
* `biggerHyperprism_case_even_path`: an even attachment path
* `biggerHyperprism_case_odd_path`: an odd attachment path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no nondegenerate appearance of `K₄` and no balanced skew partition. If a
minimal connected set with nonlocal attachments has an attachment in some `Cᵢ`, then there is a
bigger hyperprism. This repeats `biggerHyperprism_of_interior_attachment`. -/
theorem biggerHyperprism_case_interior
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hInterior : ∃ (i : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) ∧ x ∈ C i) :
    BiggerHyperprism G A B C :=
  biggerHyperprism_of_interior_attachment G A B C F hG hK4 hNoBalanced hH hF hInterior

/-- A minimal connected set with nonlocal attachments that is an even path between `Aᵢ` and `Bⱼ`, as
in `biggerHyperprism_of_even_attachment_path`, gives a bigger hyperprism. -/
theorem biggerHyperprism_case_even_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hNoC : ∀ x ∈ attachments G F (hyperVerts A B C), ∀ k : Fin 3, x ∉ C k)
    (i j : Fin 3) (hij : i ≠ j) (xA xB : V)
    (hxAA : xA ∈ A i)
    (hxBB : xB ∈ B j)
    (hPath : ∃ f : List V,
      f ≠ [] ∧ (∀ v ∈ f, v ∈ F) ∧
      IsPathFrom G (xA :: (f ++ [xB])) xA xB ∧
      (∀ v ∈ f, G.Adj xA v ↔ f.head? = some v) ∧
      (∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v) ∧
      F = {v : V | v ∈ f} ∧ Even f.length) :
    BiggerHyperprism G A B C :=
  biggerHyperprism_of_even_attachment_path
    G A B C F hG hH hF hNoC i j hij xA xB hxAA hxBB hPath

/-- A minimal connected set with nonlocal attachments that is an odd path between `Aᵢ` and `Bⱼ`, as
in `biggerHyperprism_of_odd_attachment_path`, gives a bigger hyperprism. -/
theorem biggerHyperprism_case_odd_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hNoC : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) → x ∉ C k)
    {i j : Fin 3} (hij : i ≠ j) {xA xB : V}
    (hxAA : xA ∈ A i)
    (hxBB : xB ∈ B j)
    (hPath : ∃ f : List V,
      f ≠ [] ∧ (∀ v ∈ f, v ∈ F) ∧
      IsPathFrom G (xA :: (f ++ [xB])) xA xB ∧
      (∀ v ∈ f, G.Adj xA v ↔ f.head? = some v) ∧
      (∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v) ∧
      F = {v : V | v ∈ f} ∧ Odd f.length) :
    BiggerHyperprism G A B C :=
  biggerHyperprism_of_odd_attachment_path
    G A B C F hG hK4 hNoBalanced hH hF hNoC hij hxAA hxBB hPath

end PaperLib.PerfectGraph
