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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MaximalAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# Appearances of `K₄`

If a Berge graph contains a nondegenerate appearance of `K₄`, then it is the line graph of a
bipartite graph, or it admits a proper 2-join, or it admits a balanced skew partition.

## Main results

* `lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance`: the three outcomes for a
  nondegenerate appearance of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper lemmas -/

/-- An appearance of `J` in `G` bounds the number of edges of `J` by `|V(G)|`. -/
private theorem edge_bound_of_appearance {Vx : Type*} [Fintype Vx] {U : Type*}
    (G : SimpleGraph Vx) (J : SimpleGraph U) {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set Vx)
    (happ : IsAppearance G J H K) : J.edgeSet.ncard ≤ Fintype.card Vx := by
  have h1 : J.edgeSet.ncard ≤ H.edgeSet.ncard :=
    edgeSet_ncard_le_of_isSubdivision J H happ.isBipartiteSubdivision.1
  obtain ⟨φ⟩ := happ.nonempty_iso
  have h2 : H.edgeSet.ncard = K.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr φ.toEquiv
  have h3 : K.ncard ≤ Fintype.card Vx :=
    (Set.ncard_le_card K).trans_eq
      Nat.card_eq_fintype_card
  omega

variable {V : Type*}

/-- Let `G` be Berge with a nondegenerate appearance of `K₄`. Then `G` is the line graph of a
bipartite graph, or `G` admits a proper 2-join, or `G` admits a balanced skew partition. This is
statement 5.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem lineGraph_or_proper2Join_or_balancedSkewPartition_of_k4_appearance [Finite V] (G :
    SimpleGraph V) (hG : IsBerge G)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (hnd : NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H) :
    IsLineGraphOfBipartite G ∨ AdmitsProper2Join G ∨ AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  -- take a 3-connected `J` with a nondegenerate appearance in `G`, maximal under enlargement
  obtain ⟨⟨m, J⟩, ⟨hJ3, n₁, H₁, K₁, happ₁, hnd₁⟩, hmax⟩ :=
    exists_max_nat
      (fun x : (m : ℕ) × SimpleGraph (Fin m) =>
        IsKConnected x.2 3 ∧
          ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
            IsAppearance G x.2 H' K' ∧ NondegenerateAppearance x.2 H')
      (fun x => x.2.edgeSet.ncard) (Fintype.card V)
      (by
        rintro ⟨m', J'⟩ ⟨-, n', H', K', happ', -⟩
        exact edge_bound_of_appearance G J' H' K' happ')
      ⟨⟨4, (⊤ : SimpleGraph (Fin 4))⟩, k4_three_connected, n, H, K, happ, hnd⟩
  have hnoenl : ¬ ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')),
      IsJEnlargement J J' ∧
      ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H' := by
    rintro ⟨m', J', ⟨hJ'3, S, hSne, nD, Dg, hDsub, ⟨φ⟩⟩, n', H', K', happ', hnd'⟩
    have h1 : J.edgeSet.ncard ≤ Dg.edgeSet.ncard :=
      edgeSet_ncard_le_of_isSubdivision J Dg hDsub
    have h2 : Dg.edgeSet.ncard < J'.edgeSet.ncard :=
      edgeSet_ncard_lt_of_ne_top J' hJ'3 S hSne Dg φ
    have h3 := hmax ⟨m', J'⟩ ⟨hJ'3, n', H', K', happ', hnd'⟩
    simp only at h3
    omega
  have h54 := eq_lineGraph_or_proper2Join_or_balancedSkewPartition_of_no_enlargement G hG m J hJ3
      hnoenl n₁ H₁ K₁ happ₁ (fun hd => absurd hd hnd₁)
  rcases h54 with hiso | ⟨-, h2join⟩ | hskew
  · exact Or.inl ⟨n₁, H₁, happ₁.1.2, hiso⟩
  · exact Or.inr (Or.inl h2join)
  · exact Or.inr (Or.inr hskew)

end PaperLib.PerfectGraph
