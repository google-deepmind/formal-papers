module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.CycleInsertion
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Meyniel
public import PaperLib.Combinatorics.Digraph.RobustExpander

/-!
# Non-Vacuity and Sharpness Witnesses for Meyniel's Theorem

This module provides non-vacuity and sharpness witnesses for Meyniel's theorem and its directed
Hamilton path corollary, re-exporting the consolidated restricted-degree, path/cycle-insertion,
and Meyniel Hamiltonicity APIs from `PaperLib.Combinatorics.Digraph.CycleInsertion` and
`PaperLib.Combinatorics.Digraph.Meyniel`:

- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` satisfies `M_1`, strong
  connectivity, and looplessness (`Digraph.hasMeynielCondition_top_loopless_fin4`).
- Sharpness witness against weakening `M_1` to `M_0`: `K_{1, 2}^*` on `Fin 3`
  (`Digraph.not_hasDirectedHamiltonCycle_meyniel_zero_fin3`).
- Sharpness witness against weakening `M_{-1}` to `M_{-2}`: `K_2^* ⊔ K_2^*` on `Fin 4`
  (`Digraph.not_hasDirectedHamiltonPath_meyniel_neg_two_fin4`).

## Main declarations

- `Digraph.hasMeynielCondition_top_loopless_fin4`
- `Digraph.not_hasDirectedHamiltonCycle_meyniel_zero_fin3`
- `Digraph.not_hasDirectedHamiltonPath_meyniel_neg_two_fin4`

## References

* Samvel Kh. Darbinyan, *Cycles of many lengths in digraphs with Meyniel-like condition*,
  arXiv:1911.05998 (2019) (source licensed under CC0 1.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma totalDegree_eq_card_filter_add {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (v : V) :
    D.totalDegree v = #{w : V | D.Adj v w} + #{u : V | D.Adj u v} := by
  rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` satisfies all
hypotheses of Meyniel's theorem (`M_1`, strongly connected, loopless) and contains a directed
Hamilton cycle. -/
theorem hasMeynielCondition_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.IsLoopless ∧ 2 ≤ Fintype.card (Fin 4) ∧
      (⊤ : Digraph (Fin 4)).loopless.IsStronglyConnected ∧
      (⊤ : Digraph (Fin 4)).loopless.HasMeynielCondition 1 ∧
      (⊤ : Digraph (Fin 4)).loopless.HasDirectedHamiltonCycle := by
  have hham := hasDirectedHamiltonCycle_top_loopless_fin4
  have hmey : (⊤ : Digraph (Fin 4)).loopless.HasMeynielCondition 1 := fun x y hne h1 _ ↦
    (h1 ⟨trivial, hne⟩).elim
  exact ⟨isLoopless_loopless _, by decide,
    isStronglyConnected_iff_quiver.mpr hham.isStronglyConnected, hmey, hham⟩

private def completeBipartiteFin3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)

private instance : DecidableRel completeBipartiteFin3.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)))

/-- Sharpness witness against weakening `M_1` to `M_0` in Meyniel's theorem: `K_{1, 2}^*` on
`Fin 3` is loopless, strongly connected, and satisfies `M_0`, yet has no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_meyniel_zero_fin3 :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧
      D.HasMeynielCondition 0 ∧ ¬ D.HasDirectedHamiltonCycle := by
  refine ⟨completeBipartiteFin3, fun v ↦ by revert v; decide, fun u v ↦ ?_, ?_, fun hham ↦ ?_⟩
  · exact (show ReflTransGen completeBipartiteFin3.Adj u 0 by
      fin_cases u <;> [exact .refl; exact .single (by decide); exact .single (by decide)]).trans
      (by fin_cases v <;> [exact .refl; exact .single (by decide); exact .single (by decide)])
  · intro x y hne h1 h2
    rw [totalDegree_eq_card_filter_add, totalDegree_eq_card_filter_add]
    revert x y hne h1 h2; decide
  · obtain ⟨C, hC, hlen⟩ :=
      exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
    rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;>
      try (simp only [List.length_cons, List.length_nil, Fintype.card_fin] at hlen; omega)
    have h12 : completeBipartiteFin3.Adj a b := (List.isChain_cons_cons.mp hC.isChain).1
    have h23 : completeBipartiteFin3.Adj b c :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC.isChain).2).1
    have h31 : completeBipartiteFin3.Adj c a := hC.adj_getLast_head
    clear hC hlen; revert a b c h12 h23 h31; decide

private def twoDisjointCliquesFin4 : Digraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u.val < 2 ↔ v.val < 2)

private instance : DecidableRel twoDisjointCliquesFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ↔ v.val < 2)))

/-- Sharpness witness against weakening `M_{-1}` to `M_{-2}` in the Hamilton path corollary:
`K_2^* ⊔ K_2^*` on `Fin 4` is loopless and satisfies `M_{-2}`, yet has no directed Hamilton
path. -/
theorem not_hasDirectedHamiltonPath_meyniel_neg_two_fin4 :
    ∃ D : Digraph (Fin 4), D.IsLoopless ∧ D.HasMeynielCondition (-2) ∧
      ¬ D.HasDirectedHamiltonPath := by
  refine ⟨twoDisjointCliquesFin4, fun _ h ↦ h.1 rfl, ?_, fun hpath ↦ ?_⟩
  · intro x y hne h1 h2
    rw [totalDegree_eq_card_filter_add, totalDegree_eq_card_filter_add]
    revert x y hne h1 h2; decide
  · obtain ⟨_, ψ, hψ⟩ := hasDirectedHamiltonPath_iff.mp hpath
    have hstep : ∀ (i : ℕ) (hi : i < Fintype.card (Fin 4)),
        (ψ ⟨i, hi⟩).val < 2 ↔ (ψ ⟨0, by decide⟩).val < 2 := fun i hi ↦ by
      induction i with | zero => rfl | succ k ih => exact (hψ k hi).2.symm.trans (ih (by omega))
    have h0 := hstep (ψ.symm 0).val (ψ.symm 0).isLt
    have h2 := hstep (ψ.symm 2).val (ψ.symm 2).isLt
    simp only [Fin.eta, Equiv.apply_symm_apply] at h0 h2
    exact absurd (h0.trans h2.symm) (by decide)

end Witnesses

end Digraph
