/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CriticalImperfectComplement
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AntitwinExtremalClique

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

open PaperLib.PerfectGraph.Types.Core

/-- A critical-imperfect antitwin pair has a nonempty stable set on its `u`-side
that is maximal against vertices on either antitwin side. -/
theorem AntitwinDualExtremalStableSet
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ SPGT.IsPerfect K)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → SPGT.IsPerfect (K.induce X))
    (u v : W) (huv : u ≠ v)
    (hanti : ∀ z : W, z ≠ u → z ≠ v →
      Xor (K.Adj z u) (K.Adj z v)) :
    ∃ R : Set W,
      R ⊆ {z : W | z ≠ u ∧ z ≠ v ∧ K.Adj z u} ∧
      R.Nonempty ∧
      Set.Pairwise R (fun x y => ¬ K.Adj x y) ∧
      ∀ z : W,
        z ∈ (({x : W | x ≠ u ∧ x ≠ v ∧ K.Adj x u} ∪
          {x : W | x ≠ u ∧ x ≠ v ∧ K.Adj x v}) \ R) →
        ∃ r ∈ R, K.Adj z r := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨hKcnonperfect, hKcproper⟩ :=
    CriticalImperfectComplement K hKnonperfect hKproper
  have hantic : ∀ z : W, z ≠ u → z ≠ v →
      Xor ((Kᶜ).Adj z u) ((Kᶜ).Adj z v) := by
    intro z hzu hzv
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
    simp only [ne_eq, hzu, hzv, not_false_eq_true, true_and]
    exact xor_not_not.mpr (hanti z hzu hzv)
  obtain ⟨R, hRsub, hRnonempty, hRclique, hRmax⟩ :=
    AntitwinExtremalClique Kᶜ hKcnonperfect hKcproper u v huv hantic
  refine ⟨R, ?_, hRnonempty, ?_, ?_⟩
  · intro z hz
    rcases hRsub hz with ⟨hzu, hzv, hzcv⟩
    rw [SimpleGraph.compl_adj] at hzcv
    refine ⟨hzu, hzv, ?_⟩
    rcases hanti z hzu hzv with hzu' | hzv'
    · exact hzu'.1
    · exact (hzcv.2 hzv'.1).elim
  · simpa only [SimpleGraph.isClique_compl, SimpleGraph.isIndepSet_iff] using hRclique
  · intro z hz
    rcases hz with ⟨hzside, hznotR⟩
    have hzcside :
        z ∈ (({x : W | x ≠ u ∧ x ≠ v ∧ (Kᶜ).Adj x u} ∪
          {x : W | x ≠ u ∧ x ≠ v ∧ (Kᶜ).Adj x v}) \ R) := by
      refine ⟨?_, hznotR⟩
      rcases hzside with hzP | hzQ
      · rcases hzP with ⟨hzu, hzv, hzku⟩
        refine Or.inr ⟨hzu, hzv, ?_⟩
        rw [SimpleGraph.compl_adj]
        refine ⟨hzv, ?_⟩
        rcases hanti z hzu hzv with hzu' | hzv'
        · exact hzu'.2
        · exact (hzv'.2 hzku).elim
      · rcases hzQ with ⟨hzu, hzv, hzkv⟩
        refine Or.inl ⟨hzu, hzv, ?_⟩
        rw [SimpleGraph.compl_adj]
        refine ⟨hzu, ?_⟩
        rcases hanti z hzu hzv with hzu' | hzv'
        · exact (hzu'.2 hzkv).elim
        · exact hzv'.2
    obtain ⟨r, hrR, hzrc⟩ := hRmax z hzcside
    refine ⟨r, hrR, ?_⟩
    have hzr : z ≠ r := by
      intro hzr
      apply hznotR
      simpa only [hzr] using hrR
    by_contra hzrK
    apply hzrc
    rw [SimpleGraph.compl_adj]
    exact ⟨hzr, hzrK⟩

end PaperLib.PerfectGraph.ProofLemmas
