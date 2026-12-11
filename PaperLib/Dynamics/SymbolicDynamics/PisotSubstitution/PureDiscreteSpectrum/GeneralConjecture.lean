/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.CycleComparisonNorm

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.Conjecture
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIndependent
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFiniteComparison

/-!
# Pure discrete spectrum on finite alphabets with at least two letters

## Main results

* `native_cycleNormComparison` compares all iterates of two closed chains using linear
  independence of the first iterates of the nonzero chain over the Laurent fraction field.
* `native_irreducible_pisot_nontrivial` gives the symbolic and tiling conclusions for
  primitive irreducible Pisot substitutions on at least two letters.

## References

* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot substitution
  conjecture*, in Mathematics of Aperiodic Order, Progr. Math. 309 (2015), 33–72.
  DOI 10.1007/978-3-0348-0903-0_2.
* Chunqing Liu and Chuyu Liu, *Pure discrete spectrum for irreducible Pisot substitutions*
  (2026).
-/

public section

noncomputable section
namespace PaperLib.Pisot.Native

/-- For an irreducible Pisot substitution with eigenvalue `β` and Perron lengths `ℓ`, the
norms of all iterates of a closed chain are bounded by a constant times the norms of the
corresponding iterates of any fixed nonzero closed chain. -/
theorem native_cycleNormComparison {alphabetCard : ℕ} [AlphabetSize alphabetCard]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ) : CycleNormComparison σ := by
  intro C D hne hC hD
  have hsize : Fintype.card Letter - 1 + 1 = Fintype.card Letter := by
    have hcard : 0 < Fintype.card Letter := Fintype.card_pos
    omega
  exact native_cycle_comparison_from_finite_independence σ β ℓ hP hℓ
    (Fintype.card Letter - 1) hsize C D hC hD
    (native_initial_iterates_fraction_independent σ β ℓ hP hℓ C hne)

/-- The irreducible Pisot conjecture for primitive substitutions on at least two letters. -/
theorem native_irreducible_pisot_nontrivial : NativeNontrivialPisotConjecture := by
  apply native_nontrivial_pisot_of_cycle_comparison
  intro alphabetCard hAlphabet hTwo σ β hp hP
  obtain ⟨ℓ, hℓ⟩ := exists_native_perron_length σ β hp hP
  exact native_cycleNormComparison σ β ℓ hP hℓ

end PaperLib.Pisot.Native
