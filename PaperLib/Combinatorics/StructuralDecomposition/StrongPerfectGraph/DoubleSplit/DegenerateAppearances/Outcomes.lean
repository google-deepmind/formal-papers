/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.Reduction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromDegenerate
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Striation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.MaximalStriationOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.VertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33LineGraphComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.OvershadowedAppearance
import Mathlib.Tactic.TypeStar

/-!
# Graphs whose appearances of `K₄` are degenerate

Let `G` be Berge with no induced subgraph isomorphic to `L(K₃,₃)`, such that every appearance of
`K₄` in `G` or its complement is degenerate. This file states that `G` is a double split graph, or
`G` admits a balanced skew partition, or `G` or its complement admits a proper 2-join, or `K₄`
appears in neither `G` nor its complement. The proof first shows that no `K₄`-enlargement appears,
and that an overshadowed appearance of `K₄` would give a balanced skew partition. A degenerate
appearance gives a knot, and a knot gives a striation. A maximal striation, with the vertices off it
split into local and resolving ones, gives the outcome.

## Main results

* `doubleSplit_or_decomposition_of_degenerate_k4`: the outcome for degenerate appearances

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Absence of `K₄`-enlargements -/

/-- If every appearance of `K₄` in `G` is degenerate and no induced subgraph of `G` is isomorphic
to the line graph of `K₃,₃`, then no `K₄`-enlargement appears in `G`. -/
private theorem no_k4_enlargement_appears {G : SimpleGraph V}
    (hdeg : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ Appears G J' := by
  rintro ⟨m, J', henl, n, H, K, happ⟩
  obtain ⟨e⟩ := henl.nonempty_iso_k33 (by norm_num)
    (fun ⟨n, H, K, h, hnd⟩ => hnd (hdeg n H K h)) happ
  exact hnoL33 ⟨K, happ.nonempty_iso.map e.lineGraph.symm.trans⟩

/-- If no induced subgraph of `G` is `L(K₃,₃)` and every appearance of `K₄` in `G` or its complement
is degenerate, then no `K₄`-enlargement appears in `G` or its complement. -/
private theorem k4EnlargementFree {G : SimpleGraph V}
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    ¬ EnlargementAppearsInEither G (⊤ : SimpleGraph (Fin 4)) := by
  rintro ⟨m, J', henl, happ | happ⟩
  · exact no_k4_enlargement_appears hdegG hnoL33 ⟨m, J', henl, happ⟩
  · exact no_k4_enlargement_appears hdegGc (no_L33_induced_compl hnoL33) ⟨m, J', henl, happ⟩

/-! ### Absence of overshadowed appearances -/

/-- A Berge graph with no `K₄`-enlargement and no balanced skew partition has no overshadowed
appearance of `K₄`. -/
private theorem overshadowedFree [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hnoenl : ¬ EnlargementAppearsInEither G (⊤ : SimpleGraph (Fin 4)))
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ¬ HasOvershadowedAppearance G (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  obtain ⟨m, J', henl, n', H', K', happ, -⟩ | h :=
    enlargement_or_balancedSkewPartition_of_overshadowed hG (by norm_num) h
  · exact hnoenl ⟨m, J', henl, Or.inl ⟨n', H', K', happ⟩⟩
  · exact hbsp h

/-! ### The two cases -/

/-- If `K₄` appears in `G` and every appearance is degenerate, then `G` has a maximal striation. The
vertices off it split into the vertices whose neighbours in the striation are local and the others,
whose neighbours resolve it. So the outcome of a maximal striation applies. -/
private theorem doubleSplitOutcome_of_appears [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoenl : ¬ EnlargementAppearsInEither G (⊤ : SimpleGraph (Fin 4)))
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (happ : Appears G (⊤ : SimpleGraph (Fin 4))) :
    DoubleSplitOutcome G := by
  classical
  have hnoenlc : ¬ EnlargementAppearsInEither Gᶜ (⊤ : SimpleGraph (Fin 4)) := fun h =>
    hnoenl (enlargementAppearsInEither_compl.mp h)
  have hnoover := overshadowedFree hG hnoenl hbsp
  have hnoovercompl := overshadowedFree hG.compl hnoenlc
    fun h => hbsp (admitsBalancedSkewPartition_compl.mp h)
  obtain ⟨n, H, K, happ⟩ := happ
  obtain ⟨k⟩ := happ.nonempty_knot_of_degenerate (degenerateAppearance_K4_iff.mp (hdegG n H K happ))
  obtain ⟨m, n, S, T, hmax⟩ := (k.hasStriationOn_verts hG).exists_maximalStriation
  let L := striationVertices S T
  have hs : MaximalStriationHypotheses G S T := ⟨hmax, hG, hnoenl, hnoover, hnoovercompl⟩
  refine MaximalStriationPartition.outcome (S := S) (T := T)
    (M := {v | v ∉ L ∧ LocalForStriation G S T (G.neighborSet v ∩ L)})
    (N := {v | v ∉ L ∧ ¬ LocalForStriation G S T (G.neighborSet v ∩ L)})
    ⟨hs, ?_, ?_, fun hv => hv.2, fun hv =>
      (local_or_resolves_of_maximalStriation hs hv.1).resolve_left hv.2⟩
  · ext v
    by_cases hloc : LocalForStriation G S T (G.neighborSet v ∩ L) <;> simp [hloc, L]
  · exact Set.disjoint_left.mpr fun v hv hv' => hv'.2 hv.2

/-- Let `G` be Berge with no induced subgraph isomorphic to the line graph of `K₃,₃`, and suppose
every appearance of `K₄` in `G` or in its complement is degenerate. Then `G` is a double split
graph, or `G` admits a balanced skew partition, or `G` or its complement admits a proper 2-join, or
`K₄` appears in neither `G` nor its complement. This is statement 9.6 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem doubleSplit_or_decomposition_of_degenerate_k4 [Finite V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    IsDoubleSplitGraph G ∨
    AdmitsBalancedSkewPartition G ∨
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
    (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧ ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4))) := by
  by_contra hcon
  have hcompl : ¬ DoubleSplitOutcome Gᶜ := fun h => hcon h.of_compl
  have hnoenl := k4EnlargementFree hdegG hdegGc hnoL33
  by_cases happ : Appears G (⊤ : SimpleGraph (Fin 4))
  · exact hcon (doubleSplitOutcome_of_appears hG hdegG hnoenl
      (fun h => hcon (Or.inr (Or.inl h))) happ)
  by_cases happc : Appears Gᶜ (⊤ : SimpleGraph (Fin 4))
  · exact hcompl (doubleSplitOutcome_of_appears hG.compl hdegGc
      (fun h => hnoenl (enlargementAppearsInEither_compl.mp h))
      (fun h => hcompl (Or.inr (Or.inl h))) happc)
  · exact hcon (Or.inr (Or.inr (Or.inr ⟨happ, happc⟩)))

end PaperLib.PerfectGraph
