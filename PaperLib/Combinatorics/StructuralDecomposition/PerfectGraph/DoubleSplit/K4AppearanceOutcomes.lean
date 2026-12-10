/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.Outcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.K33Appearance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.K4Appearance
import Mathlib.Tactic.TypeStar

/-!
# Berge graphs with an appearance of `K₄`

Let `G` be Berge with an appearance of `K₄`. This file states that `G` or its complement is the line
graph of a bipartite graph, or `G` is a double split graph, or `G` or its complement admits a proper
2-join, or `G` admits a balanced skew partition. If some appearance of `K₄` in `G` or its complement
is nondegenerate, the result on nondegenerate appearances gives this. If `G` contains `L(K₃,₃)` as
an induced subgraph, the result on `L(K₃,₃)` gives a line graph, a nondegenerate appearance or a
balanced skew partition. Otherwise the result on degenerate appearances applies, and its last
outcome contradicts the hypothesis.

## Main results

* `lineGraph_or_doubleSplit_or_decomposition_of_k4_appearance`: the combined outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.7)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `K₃,₃` is bipartite: colour the left half `0` and the right half `1`. -/
private theorem completeBipartite_isBipartite (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))) ?_⟩
  intro u v hadj
  cases u <;> cases v <;> simp_all [_root_.completeBipartiteGraph_adj]

/-- A graph isomorphic to `L(K₃,₃)` is the line graph of a bipartite graph.  The only work is
moving `K₃,₃` off `Fin 3 ⊕ Fin 3` onto `Fin 6`, since `IsLineGraphOfBipartite` quantifies over
graphs on `Fin n`. -/
private theorem isLineGraphOfBipartite_of_iso_L33 {W : Type*} (X : SimpleGraph W)
    (h : Nonempty (X ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)) :
    IsLineGraphOfBipartite X := by
  obtain ⟨e⟩ := h
  have hc6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  have eo : completeBipartiteGraph (Fin 3) (Fin 3) ≃g
      (completeBipartiteGraph (Fin 3) (Fin 3)).overFin hc6 :=
    (completeBipartiteGraph (Fin 3) (Fin 3)).overFinIso hc6
  refine ⟨6, (completeBipartiteGraph (Fin 3) (Fin 3)).overFin hc6, ?_, ?_⟩
  · exact SimpleGraph.Colorable.of_hom eo.symm.toHom (completeBipartite_isBipartite 3 3)
  · exact ⟨e.trans (SimpleGraph.Iso.lineGraph eo)⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with an appearance of `K₄`. Then `G` or its complement is the line graph of a
bipartite graph, or `G` is a double split graph, or `G` or its complement admits a proper 2-join, or
`G` admits a balanced skew partition. This is statement 9.7 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem lineGraph_or_doubleSplit_or_decomposition_of_k4_appearance [Finite V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (happ : Appears G (⊤ : SimpleGraph (Fin 4))) :
    (IsLineGraphOfBipartite G ∨ IsLineGraphOfBipartite Gᶜ) ∨
    IsDoubleSplitGraph G ∨
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
    AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  have hGc : IsBerge Gᶜ := hG.compl
  by_cases hndG : ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H
  · obtain ⟨n, H, K, hap, hnd⟩ := hndG
    rcases lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance G hG n H K hap hnd
        with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr h))
  by_cases hndGc : ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H
  · obtain ⟨n, H, K, hap, hnd⟩ := hndGc
    rcases lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance Gᶜ hGc n H K hap hnd
        with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr
        (admitsBalancedSkewPartition_compl.mp
            h)))
  -- From here on every appearance of `K₄` in `G` and in `Gᶜ` is degenerate.
  -- Next handle the case where `G` contains `L(K₃,₃)` as an induced subgraph.
  by_cases hL33 : ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)
  · obtain ⟨K, hK⟩ := hL33
    rcases k33_lineGraph_or_k4_appearance_or_balancedSkewPartition G hG K hK with
      h | ⟨n, H, hsub, hnd, hh⟩ | h
    · -- `G` is isomorphic to `L(K₃,₃)`, and `K₃,₃` is bipartite.
      exact Or.inl (Or.inl (isLineGraphOfBipartite_of_iso_L33 G h))
    · -- A nondegenerate appearance of `K₄` in `G` or `Gᶜ` contradicts the earlier cases.
      rcases hh with ⟨K', hK'⟩ | ⟨K', hK'⟩
      · exact absurd ⟨n, H, K', ⟨hsub, hK'⟩, hnd⟩ hndG
      · exact absurd ⟨n, H, K', ⟨hsub, hK'⟩, hnd⟩ hndGc
    · exact Or.inr (Or.inr (Or.inr h))
  -- Otherwise `G` has no induced `L(K₃,₃)` and all appearances of `K₄` are degenerate.
  · have hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
        IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
          DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
      intro n H K hap
      by_contra hc
      exact hndG ⟨n, H, K, hap, hc⟩
    have hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
        IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
          DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
      intro n H K hap
      by_contra hc
      exact hndGc ⟨n, H, K, hap, hc⟩
    rcases doubleSplit_or_decomposition_of_degenerate_k4 G hG hdegG hdegGc hL33 with h | h | h |
        ⟨hno, -⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd happ hno

end PaperLib.PerfectGraph
