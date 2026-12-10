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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.MaximalStriation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.NoK4Enlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.VertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.K33LineGraphComplement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.OvershadowedAppearance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Reducing the degenerate case to a maximal striation

Let `G` be Berge with no induced `L(K₃,₃)`, such that every appearance of `K₄` in `G` or its
complement is degenerate. The aim is to show that `G` is a double split graph, or `G` admits a
balanced skew partition, or `G` or its complement admits a proper 2-join, or `K₄` appears in neither
`G` nor its complement. This file names this conclusion `DoubleSplitOutcome` and shows that it
passes from the complement to `G`. Each part is kept by complementation, since the complement of a
double split graph is a double split graph, a balanced skew partition of the complement is one of
`G`, and the last two parts are symmetric. Then it reduces the theorem to three steps, stated as
properties. A degenerate appearance gives a striation, an appearance of `K₄` needs eight vertices,
and a maximal striation with the vertices off it split into local and resolving ones gives the
conclusion. Along the way it shows that no `K₄`-enlargement appears, and that an overshadowed
appearance of `K₄` would give a balanced skew partition. The vertex attachment theorem for
striations gives the split.

## Main definitions

* `DoubleSplitOutcome`: the four outcomes for degenerate appearances
* `StriationOfDegenerateAppearances`: degenerate appearances give a striation
* `EightVerticesOfK4Appearance`: an appearance of `K₄` needs eight vertices
* `OutcomeOfMaximalStriation`: a maximal striation gives the outcome

## Main results

* `doubleSplitOutcome_of_compl`: the outcome passes from the complement
* `doubleSplitOutcome_of_steps`: the reduction to three steps

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### The four-way outcome for degenerate appearances -/

/-- The four outcomes: `G` is a double split graph, or `G` admits a balanced skew partition, or `G`
or its complement admits a proper 2-join, or `K₄` appears in neither `G` nor its complement. -/
@[expose] def DoubleSplitOutcome (G : SimpleGraph V) : Prop :=
  IsDoubleSplitGraph G ∨
  AdmitsBalancedSkewPartition G ∨
  (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
  (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧ ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4)))

/-- If `DoubleSplitOutcome` holds for the complement of `G`, then it holds for `G`. -/
theorem doubleSplitOutcome_of_compl {G : SimpleGraph V} (h : DoubleSplitOutcome Gᶜ) :
    DoubleSplitOutcome G := by
  have hcc : Gᶜᶜ = G := compl_compl G
  rcases h with hds | hbsp | h2j | hnoapp
  · -- a double split graph: `IsDoubleSplitGraph Gᶜ → IsDoubleSplitGraph Gᶜᶜ = G`
    exact Or.inl (hcc ▸ isDoubleSplitGraph_compl hds)
  · exact Or.inr (Or.inl (admitsBalancedSkewPartition_compl.mp hbsp))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rcases h2j with h | h
    · exact Or.inr h
    · exact Or.inl (hcc ▸ h)
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
    · exact hcc ▸ hnoapp.2
    · exact hnoapp.1

/-! ### Absence of `K₄`-enlargements -/

/-- Delivered in the disjunctive shape that `local_or_resolves_of_maximalStriation` and
`localForStriation_attachments_of_connected` take as their `hnoenl`. -/
private theorem k4EnlargementFree {G : SimpleGraph V}
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J') := by
  have hG := no_k4_enlargement_appears G hdegG hnoL33
  have hGc := no_k4_enlargement_appears Gᶜ hdegGc
    (no_L33_induced_compl hnoL33)
  rintro ⟨m, J', henl, happ | happ⟩
  · exact hG ⟨m, J', henl, happ⟩
  · exact hGc ⟨m, J', henl, happ⟩

/-! ### Absence of overshadowed appearances -/

/-- A Berge graph with no `K₄`-enlargement and no balanced skew partition has no overshadowed
appearance of `K₄`. -/
private theorem overshadowedFree [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        IsOvershadowedAppearance G H K' φ := by
  classical
  have := Fintype.ofFinite V
  rintro ⟨n, H, K', φ, happ, hover⟩
  rcases enlargement_or_balancedSkewPartition_of_overshadowed G hG (⊤ : SimpleGraph (Fin 4))
      k4_three_connected H K' φ happ hover with h | h
  · obtain ⟨m, J', henl, n', H', K'', happ', -⟩ := h
    exact hnoenl ⟨m, J', henl, Or.inl ⟨n', H', K'', happ'⟩⟩
  · exact hbsp h

/-! ### The pieces still to be built -/

/-- If every appearance of `K₄` in `G` is degenerate and `K₄` appears in `G`, then `G` has a
striation. -/
@[expose] def StriationOfDegenerateAppearances (Gx : SimpleGraph V) : Prop :=
  (∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H) →
  Appears Gx (⊤ : SimpleGraph (Fin 4)) →
  ∃ (m n : ℕ) (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V),
    IsStriation Gx S T

/-- If `K₄` appears in `G`, then `G` has at least eight vertices. -/
@[expose] def EightVerticesOfK4Appearance (Gx : SimpleGraph V) : Prop :=
  Appears Gx (⊤ : SimpleGraph (Fin 4)) → 8 ≤ Nat.card V

/-- Suppose `G` is Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and has at least eight vertices. Let `(S, T)` be a
maximal striation, and let the vertices off it be split into a set `M` of vertices whose neighbours
in the striation are local and a set `N` of vertices whose neighbours resolve the striation. Then
`DoubleSplitOutcome` holds for `G`. -/
@[expose] def OutcomeOfMaximalStriation (Gx : SimpleGraph V) : Prop :=
  IsBerge Gx →
  (¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
    IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J')) →
  (¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ : H.lineGraph ≃g Gx.induce K'),
    IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ) →
  (¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ : H.lineGraph ≃g Gxᶜ.induce K'),
    IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ) →
  8 ≤ Nat.card V →
  ∀ (m n : ℕ) (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V),
    MaximalStriation Gx S T →
    ∀ M N : Set V,
      M ∪ N = (striationVertices S T)ᶜ →
      Disjoint M N →
      (∀ v ∈ M, LocalForStriation Gx S T (Gx.neighborSet v ∩ striationVertices S T)) →
      (∀ v ∈ N, ResolvesStriation Gx S T (Gx.neighborSet v ∩ striationVertices S T)) →
      DoubleSplitOutcome Gx

/-! ### The assembly -/

/-- Partition the vertices outside a maximal striation into local vertices `M` and resolving
vertices `N`. -/
private theorem exists_MN [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (m n : ℕ) (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (hL : MaximalStriation G S T) :
    ∃ M N : Set V,
      M ∪ N = (striationVertices S T)ᶜ ∧
      Disjoint M N ∧
      (∀ v ∈ M, LocalForStriation G S T (G.neighborSet v ∩ striationVertices S T)) ∧
      (∀ v ∈ N, ResolvesStriation G S T (G.neighborSet v ∩ striationVertices S T)) := by
  have := Fintype.ofFinite V
  classical
  refine ⟨{v | v ∉ striationVertices S T ∧
      LocalForStriation G S T (G.neighborSet v ∩ striationVertices S T)},
    {v | v ∉ striationVertices S T ∧
      ¬ LocalForStriation G S T (G.neighborSet v ∩ striationVertices S T)},
    ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      by_cases hloc : LocalForStriation G S T (G.neighborSet v ∩ striationVertices S T)
      · exact Or.inl ⟨h, hloc⟩
      · exact Or.inr ⟨h, hloc⟩
  · rw [Set.disjoint_left]
    rintro v ⟨-, hloc⟩ ⟨-, hnloc⟩
    exact hnloc hloc
  · rintro v ⟨-, hloc⟩
    exact hloc
  · rintro v ⟨hv, hnloc⟩
    rcases local_or_resolves_of_maximalStriation G hG hnoenl hnoover hnoovercompl
        m n S T hL v hv (G.neighborSet v ∩ striationVertices S T) rfl with h | h
    · exact absurd h hnloc
    · exact h

/-- Let `G` be Berge with no induced `L(K₃,₃)`, such that every appearance of `K₄` in `G` or its
complement is degenerate. If `StriationOfDegenerateAppearances`, `EightVerticesOfK4Appearance` and
`OutcomeOfMaximalStriation` hold for all graphs on the same vertices, then `DoubleSplitOutcome`
holds for `G`. -/
theorem doubleSplitOutcome_of_steps [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K))
    (hstr : ∀ Gx : SimpleGraph V, StriationOfDegenerateAppearances Gx)
    (h8 : ∀ Gx : SimpleGraph V, EightVerticesOfK4Appearance Gx)
    (hmain : ∀ Gx : SimpleGraph V, OutcomeOfMaximalStriation Gx) :
    DoubleSplitOutcome G := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  have hcc : Gᶜᶜ = G := compl_compl G
  -- the fourth alternative fails, so `K₄` appears in one of `G`, `Gᶜ`
  have hexapp : Appears G (⊤ : SimpleGraph (Fin 4)) ∨ Appears Gᶜ (⊤ : SimpleGraph (Fin 4)) := by
    by_contra h
    push Not at h
    exact hcon (Or.inr (Or.inr (Or.inr ⟨h.1, h.2⟩)))
  -- the second alternative fails
  have hbspG : ¬ AdmitsBalancedSkewPartition G := fun h => hcon (Or.inr (Or.inl h))
  have hbspGc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun h =>
    hbspG (admitsBalancedSkewPartition_compl.mp h)
  have hnoenl := k4EnlargementFree hdegG hdegGc hnoL33
  have hGc : IsBerge Gᶜ := hG.compl
  have hnoenlc : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gᶜ J' ∨ Appears Gᶜᶜ J') := by
    rw [hcc]
    rintro ⟨m, J', he, h⟩
    exact hnoenl ⟨m, J', he, h.symm⟩
  have hnoover := overshadowedFree hG hnoenl hbspG
  have hnoovercompl := overshadowedFree hGc hnoenlc hbspGc
  -- the same two facts, read at `Gᶜ`
  have hnooverc' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜᶜ.induce K'),
      IsAppearance Gᶜᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧
        IsOvershadowedAppearance Gᶜᶜ H K' φ := by
    rw [hcc]; exact hnoover
  rcases hexapp with happ | happ
  · -- `L(H)` is an appearance of `K₄` in `G`
    obtain ⟨m, n, S, T, hstriation⟩ := hstr G hdegG happ
    obtain ⟨m', n', S', T', hmax, -⟩ :=
      exists_maximalStriation G S T hstriation
    obtain ⟨M, N, hcover, hdisj, hMloc, hNres⟩ :=
      exists_MN G hG hnoenl hnoover hnoovercompl m' n' S' T' hmax
    exact hcon (hmain G hG hnoenl hnoover hnoovercompl (h8 G happ) m' n' S' T' hmax
      M N hcover hdisj hMloc hNres)
  · -- Apply the same argument in `Gᶜ` and return via `doubleSplitOutcome_of_compl`.
    obtain ⟨m, n, S, T, hstriation⟩ := hstr Gᶜ hdegGc happ
    obtain ⟨m', n', S', T', hmax, -⟩ :=
      exists_maximalStriation Gᶜ S T hstriation
    obtain ⟨M, N, hcover, hdisj, hMloc, hNres⟩ :=
      exists_MN Gᶜ hGc hnoenlc hnoovercompl hnooverc' m' n' S' T' hmax
    exact hcon (doubleSplitOutcome_of_compl (hmain Gᶜ hGc hnoenlc hnoovercompl hnooverc' (h8
        Gᶜ happ)
      m' n' S' T' hmax M N hcover hdisj hMloc hNres))

end PaperLib.PerfectGraph
