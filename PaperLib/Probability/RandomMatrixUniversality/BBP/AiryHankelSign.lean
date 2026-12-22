module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel

import PaperLib.Probability.RandomMatrixUniversality.AiryFredholm

/-!
# Nonnegativity of the GOE Tracy--Widom Fredholm Determinant (under standard Lean axioms)

This module proves `0 ≤ tracyWidomGOECdf s` for every `s : ℝ` using only standard Lean axioms,
delegating to `ProbabilityTheory.airyHankelCdf_nonneg` from
`PaperLib.Probability.RandomMatrixUniversality.AiryFredholm`.

## Main declarations

* `ProbabilityTheory.tracyWidomGOECdf_nonneg`: for every `s : ℝ`, `0 ≤ tracyWidomGOECdf s`.
-/

public section

noncomputable section

namespace ProbabilityTheory

/-- For every `s : ℝ`, `0 ≤ tracyWidomGOECdf s`. -/
theorem tracyWidomGOECdf_nonneg (s : ℝ) : 0 ≤ tracyWidomGOECdf s := by
  have heq : tracyWidomGOECdf s = airyHankelCdf s := by
    rw [tracyWidomGOECdf_def, airyHankelCdf_eq_series]
    simp_rw [airyHankelFredholmTerm_def]
  rw [heq]
  exact airyHankelCdf_nonneg s

end ProbabilityTheory
