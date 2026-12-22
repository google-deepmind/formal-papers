module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebSpace
public import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
public import Mathlib.Probability.Independence.Basic

import PaperLib.Combinatorics.Hypergraph.HypergraphonBitNoise

/-!
# Independent Uniform Random Variables on Loeb Ultraproduct Spaces

This module re-exports the independent uniform Loeb noise theorem
`UniformHypergraphon.exists_indep_uniform_loeb` under
`TauCeti.UniformHypergraph.exists_indep_uniform_loeb` for compatibility with
`TauCeti.UniformHypergraph` callers.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology ENNReal

namespace TauCeti.UniformHypergraph

open PaperLib.UniformHypergraphon

/-- **Independent Uniform Noise on Loeb Ultraproduct Spaces**: whenever `n m → ∞` and `S` is a
nonempty coordinate set, for any countable family `𝒞` of internal sets on `S` there exists a
`loebSub n k S`-measurable random variable `W : LoebSpace n k → ℝ` distributed according to
`unitIntervalMeasure` and independent of
`loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞)`. -/
theorem exists_indep_uniform_loeb {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty)
    (𝒞 : ℕ → Set (LoebSpace n k)) (h𝒞 : ∀ j, 𝒞 j ∈ internalAlgebra n k S) :
    ∃ W : LoebSpace n k → ℝ,
      Measurable[loebSub n k S] W ∧
      (loebMeasure n hn k).map W = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap W inferInstance)
        (loebLower n k S ⊔ MeasurableSpace.generateFrom (Set.range 𝒞))
        (loebMeasure n hn k) :=
  UniformHypergraphon.exists_indep_uniform_loeb hn hgrow hS 𝒞 h𝒞

end TauCeti.UniformHypergraph
