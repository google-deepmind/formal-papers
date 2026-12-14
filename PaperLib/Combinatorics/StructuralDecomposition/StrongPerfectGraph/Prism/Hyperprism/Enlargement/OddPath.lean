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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.OddPathData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.TwoEndedExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TypeStar

/-!
# An odd attachment path gives a bigger hyperprism

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `F` be a minimal connected set outside the hyperprism whose attachments are not local, and let
`x_A ∈ Aᵢ` and `x_B ∈ Bⱼ` with `i ≠ j` be attachments of `F`. Suppose `F` is the vertex set of a
path `f` such that `x_A`, `f` and `x_B` form a path in which `x_A` sees only the first vertex of `f`
and `x_B` sees only the last. This file treats the case where `f` has an odd number of vertices.
Then `f` sees both ends of matching rungs, so after splitting and regrouping the strips both ends of
`f` join the first strip. This gives a bigger hyperprism.

## Main results

* `biggerHyperprism_of_odd_attachment_path`: the bigger hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no nondegenerate appearance of `K₄` and no balanced skew partition, and
let `F` be a minimal connected set with nonlocal attachments, none in a `C`-set. If `F` is the
vertex set of a path `f` with an odd number of vertices joining `x_A ∈ Aᵢ` and `x_B ∈ Bⱼ` with `i ≠
j` as above, then there is a bigger hyperprism. -/
theorem biggerHyperprism_of_odd_attachment_path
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
    BiggerHyperprism G A B C := by
  obtain ⟨f, hfne, hfF, hfull, hleft, hright, hFeq, hodd⟩ := hPath
  have hperm : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by decide
  obtain ⟨σ, hσ0, hσ1⟩ := hperm i j hij
  have hH' := isHyperprism_perm hG hH σ
  have hF' := minimalNonlocalConnectedSet_perm σ hF
  have hNoC' : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F
        (hyperVerts (fun r => A (σ r)) (fun r => B (σ r)) (fun r => C (σ r))) →
      x ∉ C (σ k) := fun k x hx => hNoC (σ k) x (by rwa [hyperVerts_perm] at hx)
  obtain ⟨A₀, B₀, C₀, p, u, v, hH₀, hverts, hup, hvp, huv, hnd, hout,
      huComplete, hvComplete, hcross, hrung⟩ :=
    exists_two_ended_extension_of_odd_path
      G (fun r => A (σ r)) (fun r => B (σ r)) (fun r => C (σ r)) F hG hK4
      hNoBalanced hH' hF' hNoC' (by simpa only [hσ0] using hxAA) (by simpa only [hσ1] using hxBB)
      f hfne hfF hfull hleft hright hFeq hodd
  rw [hyperVerts_perm] at hverts
  obtain ⟨Anew, Bnew, Cnew, hHnew, hstrict⟩ :=
    biggerHyperprism_of_two_ended_extension
      G A₀ B₀ C₀ hH₀ p u v hup hvp huv hout huComplete hvComplete hcross hrung
  exact ⟨Anew, Bnew, Cnew, hHnew, by rwa [hverts] at hstrict⟩

end PaperLib.PerfectGraph
