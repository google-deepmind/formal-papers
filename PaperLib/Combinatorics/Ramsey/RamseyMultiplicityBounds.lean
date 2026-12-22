module

public import PaperLib.Combinatorics.DenseGraphLimits.Commonality
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Diagonal Ramsey Thresholds, Ramsey Multiplicity, and the McKay–Radziszowski Conjecture

This module establishes general characterizations of diagonal two-colour clique Ramsey inequalities
`SimpleGraph.cliqueRamsey k k ≤ n` in terms of monochromatic `k`-clique forcing on `Fin n` and
positivity of the Ramsey multiplicity `SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin k)) n`,
and defines the open McKay–Radziszowski conjecture `SimpleGraph.McKayRadziszowskiConjecture`
($R(5, 5) = 43$).

## Main declarations

- `SimpleGraph.isEdgeRamsey₂_top_iff_forall_not_cliqueFree`: `⊤ : SimpleGraph (Fin n)` is
  two-colour edge-Ramsey for `(⊤ : SimpleGraph (Fin k), ⊤ : SimpleGraph (Fin k))` iff every
  graph on `Fin n` or its complement fails to be `k`-clique-free.
- `SimpleGraph.cliqueRamsey_le_iff_forall_not_cliqueFree`: `cliqueRamsey k k ≤ n` iff every graph
  on `Fin n` or its complement contains a `k`-clique.
- `SimpleGraph.cliqueRamsey_le_iff_ramseyMultiplicity_pos`: `cliqueRamsey k k ≤ n` iff
  `0 < ramseyMultiplicity (⊤ : SimpleGraph (Fin k)) n`.
- `SimpleGraph.McKayRadziszowskiConjecture`: the open conjecture `cliqueRamsey 5 5 = 43`.

## References

* Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, *Study of Exoo's Lower
  Bound for Ramsey number $R(5,5)$*, arXiv:2212.12630 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-- The complete graph `⊤ : SimpleGraph (Fin n)` is two-colour edge-Ramsey for two copies of
`⊤ : SimpleGraph (Fin k)` if and only if every graph `G` on `Fin n` or its complement `Gᶜ`
contains a `k`-clique. -/
theorem isEdgeRamsey₂_top_iff_forall_not_cliqueFree {n k : ℕ} :
    (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k)) ↔
      ∀ G : SimpleGraph (Fin n), ¬ G.CliqueFree k ∨ ¬ Gᶜ.CliqueFree k := by
  classical
  rw [SimpleGraph.isEdgeRamsey₂_iff]
  constructor
  · intro h G
    rcases h G.toTopEdgeLabeling with h0 | h1
    · rw [G.toTopEdgeLabeling_labelGraph_compl,
        ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h0
      exact Or.inr h0
    · rw [G.toTopEdgeLabeling_labelGraph,
        ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h1
      exact Or.inl h1
  · intro h C
    rcases h (C.labelGraph 0) with h0 | h1
    · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp h0)
    · rw [← SimpleGraph.TopEdgeLabeling.labelGraph_one_eq_compl C,
        SimpleGraph.not_cliqueFree_iff_top_isContained] at h1
      exact Or.inr h1

/-- The diagonal clique Ramsey number `cliqueRamsey k k` is at most `n` if and only if every
graph `G` on `Fin n` or its complement `Gᶜ` contains a `k`-clique. -/
theorem cliqueRamsey_le_iff_forall_not_cliqueFree {n k : ℕ} :
    SimpleGraph.cliqueRamsey k k ≤ n ↔
      ∀ G : SimpleGraph (Fin n), ¬ G.CliqueFree k ∨ ¬ Gᶜ.CliqueFree k := by
  rw [SimpleGraph.cliqueRamsey_le_iff, isEdgeRamsey₂_top_iff_forall_not_cliqueFree]

/-- The diagonal clique Ramsey number `cliqueRamsey k k` is at most `n` if and only if the
Ramsey multiplicity `ramseyMultiplicity (⊤ : SimpleGraph (Fin k)) n` is strictly positive. -/
theorem cliqueRamsey_le_iff_ramseyMultiplicity_pos {n k : ℕ} :
    SimpleGraph.cliqueRamsey k k ≤ n ↔
      0 < SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin k)) n := by
  rw [cliqueRamsey_le_iff_forall_not_cliqueFree]
  constructor
  · intro h
    obtain ⟨G, hG⟩ :=
      SimpleGraph.exists_monochromaticLabelledCopyCount_eq_ramseyMultiplicity
        (⊤ : SimpleGraph (Fin k)) n
    rw [← hG, SimpleGraph.monochromaticLabelledCopyCount_def, Nat.add_pos_iff_pos_or_pos,
      SimpleGraph.labelledCopyCount_pos, SimpleGraph.labelledCopyCount_pos,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained]
    exact h G
  · intro hpos G
    have hle : 0 < (⊤ : SimpleGraph (Fin k)).monochromaticLabelledCopyCount G :=
      lt_of_lt_of_le hpos (SimpleGraph.ramseyMultiplicity_le (⊤ : SimpleGraph (Fin k)) G)
    rw [SimpleGraph.monochromaticLabelledCopyCount_def, Nat.add_pos_iff_pos_or_pos,
      SimpleGraph.labelledCopyCount_pos, SimpleGraph.labelledCopyCount_pos,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained] at hle
    exact hle

/-- **McKay–Radziszowski Conjecture ($R(5, 5) = 43$).** The open conjecture asserting that the
diagonal two-colour clique Ramsey number `SimpleGraph.cliqueRamsey 5 5` equals `43`. -/
@[expose] def McKayRadziszowskiConjecture : Prop :=
  SimpleGraph.cliqueRamsey 5 5 = 43

@[simp]
theorem mcKayRadziszowskiConjecture_def :
    McKayRadziszowskiConjecture = (SimpleGraph.cliqueRamsey 5 5 = 43) :=
  rfl

theorem mcKayRadziszowskiConjecture_iff :
    McKayRadziszowskiConjecture ↔ SimpleGraph.cliqueRamsey 5 5 = 43 :=
  Iff.rfl

end SimpleGraph
