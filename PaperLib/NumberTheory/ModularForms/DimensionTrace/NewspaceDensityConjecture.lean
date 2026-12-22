/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.DimensionTrace.AtkinLehnerLi
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Asymptotic Density Conjecture for Weight-Two Newspace Dimensions

Formalizes the value set $\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N)) : N \ge 1\}$ of
complex dimensions of weight-two cuspidal newspaces on $\Gamma_0(N)$, its level-one base-case
membership $0 \in \{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N)) : N \ge 1\}$, and Greg
Martin's open conjecture (recorded in Ross 2025, *Research in Number Theory* 11:74, Section 6)
asserting that this set of natural numbers has asymptotic density $0$, together with conditional
corollaries under standard Lean axioms.

## Main definitions

- `ModularForm.newspaceWeightTwoDimensionSet`: the set of natural numbers realized as
  $\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N))$ for some level $N \ge 1$.
- `ModularForm.MartinNewspaceDimensionDensityConjecture`: Greg Martin's open conjecture that
  `ModularForm.newspaceWeightTwoDimensionSet` has asymptotic density $0$.

## Main results

- `ModularForm.newspaceWeightTwoDimensionSet_def`,
  `ModularForm.mem_newspaceWeightTwoDimensionSet_iff`: defining characterizations of
  `ModularForm.newspaceWeightTwoDimensionSet`.
- `ModularForm.zero_mem_newspaceWeightTwoDimensionSet`,
  `ModularForm.newspaceWeightTwoDimensionSet_nonempty`: unconditional level-one witness confirming
  $0 = \dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(1))$ lies in the value set.
- `ModularForm.martinNewspaceDimensionDensityConjecture_def`,
  `ModularForm.martinNewspaceDimensionDensityConjecture_iff`: defining characterizations of
  `ModularForm.MartinNewspaceDimensionDensityConjecture`.
- `ModularForm.MartinNewspaceDimensionDensityConjecture.hasAsymptoticDensity_compl`,
  `ModularForm.MartinNewspaceDimensionDensityConjecture.infinite_compl`,
  `ModularForm.MartinNewspaceDimensionDensityConjecture.exists_omitted`: conditional consequences
  deducing density-$1$ and infinitude of omitted natural numbers under standard Lean axioms.

## References

- G. Martin (recorded in Ross, *Research in Number Theory* **11** (2025), no. 74, Section 6),
  Conjecture on the asymptotic density of weight-two newspace dimensions.
* Erick Ross, *Dimension sequences of modular forms*, arXiv:2507.12340 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace ModularForm

open CongruenceSubgroup Matrix.SpecialLinearGroup ProbabilityTheory
open scoped MatrixGroups ModularForm

/-- The set $\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N)) : N \ge 1\} \subseteq \mathbb{N}$
of natural numbers realized as dimensions of weight-two cuspidal newspaces on $\Gamma_0(N)$. -/
def newspaceWeightTwoDimensionSet : Set ℕ :=
  {d : ℕ | ∃ N : ℕ, 1 ≤ N ∧ Module.finrank ℂ (cuspFormsNewGamma0 N 2) = d}

/-- Defining equation for `ModularForm.newspaceWeightTwoDimensionSet`. -/
theorem newspaceWeightTwoDimensionSet_def :
    newspaceWeightTwoDimensionSet =
      {d : ℕ | ∃ N : ℕ, 1 ≤ N ∧ Module.finrank ℂ (cuspFormsNewGamma0 N 2) = d} := by
  rfl

@[simp, grind =]
theorem mem_newspaceWeightTwoDimensionSet_iff {d : ℕ} :
    d ∈ newspaceWeightTwoDimensionSet ↔
      ∃ N : ℕ, 1 ≤ N ∧ Module.finrank ℂ (cuspFormsNewGamma0 N 2) = d := by
  rfl

private lemma finrank_cuspForm_congr_grp {G₁ G₂ : Subgroup (GL (Fin 2) ℝ)} [G₁.HasDetOne]
    [G₂.HasDetOne] (hG : G₁ = G₂) (w : ℤ) :
    Module.finrank ℂ (CuspForm G₁ w) = Module.finrank ℂ (CuspForm G₂ w) := by
  subst hG
  rfl

/-- At level $N = 1$, $S_2^{\mathrm{new}}(\Gamma_0(1)) = S_2(\mathrm{SL}_2(\mathbb{Z})) = \{0\}$,
so $0$ belongs to `ModularForm.newspaceWeightTwoDimensionSet`. -/
theorem zero_mem_newspaceWeightTwoDimensionSet :
    0 ∈ newspaceWeightTwoDimensionSet := by
  refine ⟨1, le_rfl, ?_⟩
  have hgrp : (Gamma0 1).map (mapGL ℝ) = 𝒮ℒ := by
    rw [CongruenceSubgroup.Gamma0_one_top, Subgroup.map_top]
  rw [finrank_cuspFormsNewGamma0_one 2, finrank_cuspForm_congr_grp hgrp 2]
  simpa using CuspForm.dimension_level_one 2 (by decide)

/-- The set `ModularForm.newspaceWeightTwoDimensionSet` is nonempty. -/
theorem newspaceWeightTwoDimensionSet_nonempty :
    newspaceWeightTwoDimensionSet.Nonempty :=
  ⟨0, zero_mem_newspaceWeightTwoDimensionSet⟩

/-- **Martin's Weight-Two Newspace Dimension Density Conjecture** (Greg Martin; recorded in Ross
2025, *Research in Number Theory* 11:74, Section 6): the set
$\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N)) : N \ge 1\}$ has natural asymptotic density
$0$ in $\mathbb{N}$. -/
def MartinNewspaceDimensionDensityConjecture : Prop :=
  HasAsymptoticDensity newspaceWeightTwoDimensionSet 0

/-- Unfolding equation for `ModularForm.MartinNewspaceDimensionDensityConjecture`. -/
theorem martinNewspaceDimensionDensityConjecture_def :
    MartinNewspaceDimensionDensityConjecture =
      HasAsymptoticDensity newspaceWeightTwoDimensionSet 0 := by
  rfl

@[simp, grind =]
theorem martinNewspaceDimensionDensityConjecture_iff :
    MartinNewspaceDimensionDensityConjecture ↔
      HasAsymptoticDensity newspaceWeightTwoDimensionSet 0 := by
  rfl

/-- Under `ModularForm.MartinNewspaceDimensionDensityConjecture`, the complementary set of natural
numbers omitted by $\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$ has asymptotic
density $1$. -/
theorem MartinNewspaceDimensionDensityConjecture.hasAsymptoticDensity_compl
    (h : MartinNewspaceDimensionDensityConjecture) :
    HasAsymptoticDensity newspaceWeightTwoDimensionSetᶜ 1 := by
  simpa only [sub_zero] using h.compl

/-- Under `ModularForm.MartinNewspaceDimensionDensityConjecture`, infinitely many natural numbers
are omitted by the weight-two newspace dimension sequence
$\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$. -/
theorem MartinNewspaceDimensionDensityConjecture.infinite_compl
    (h : MartinNewspaceDimensionDensityConjecture) :
    {d : ℕ | ∀ N : ℕ, 1 ≤ N → Module.finrank ℂ (cuspFormsNewGamma0 N 2) ≠ d}.Infinite := by
  have hcompl : {d : ℕ | ∀ N : ℕ, 1 ≤ N → Module.finrank ℂ (cuspFormsNewGamma0 N 2) ≠ d} =
      newspaceWeightTwoDimensionSetᶜ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_newspaceWeightTwoDimensionSet_iff,
      not_exists, not_and]
  rw [hcompl]
  exact h.hasAsymptoticDensity_compl.infinite_of_pos zero_lt_one

/-- Under `ModularForm.MartinNewspaceDimensionDensityConjecture`, at least one natural number is
omitted by $\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$. -/
theorem MartinNewspaceDimensionDensityConjecture.exists_omitted
    (h : MartinNewspaceDimensionDensityConjecture) :
    ∃ d : ℕ, ∀ N : ℕ, 1 ≤ N → Module.finrank ℂ (cuspFormsNewGamma0 N 2) ≠ d :=
  h.infinite_compl.nonempty

end ModularForm
