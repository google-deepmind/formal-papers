module

public import PaperLib.Probability.GaussianTail.CraigIntegral

/-!
# Exponential Expectations of the Gaussian Tail Function

This module re-exports `PaperLib.Probability.GaussianTail.CraigIntegral` and provides the
scaled expectation identity `ProbabilityTheory.integral_gaussianQ_sqrt_two_mul_expMeasure` for
$\gamma \mapsto Q(\sqrt{2 c \gamma})$ under `ProbabilityTheory.expMeasure r` ($r > 0$, $c \ge 0$),
proved under standard Lean axioms by specializing
`ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure` at $a = 2 c$.

## Main results

- `ProbabilityTheory.integral_gaussianQ_sqrt_two_mul_expMeasure`: closed-form expectation
  $\int Q(\sqrt{2 c \gamma})\,\mathrm{d}(\mathrm{expMeasure}\;r)(\gamma) =
  \frac{1}{2}(1 - \sqrt{c / (r + c)})$.

## References

- Marvin K. Simon and Mohamed-Slim Alouini, *Digital Communication over Fading Channels*, 2nd ed.,
  Wiley, 2005, Chapter 5.
* Ferdi Kara, Hakan Kaya, *Improved User Fairness in Decode-Forward Relaying Non-orthogonal
  Multiple Access Schemes with Imperfect SIC*, arXiv:2004.12353 (2020) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

/-- Closed-form expectation of $\gamma \mapsto Q(\sqrt{2 c \gamma})$ under `expMeasure r` for
$r > 0$ and $c \ge 0$. -/
theorem integral_gaussianQ_sqrt_two_mul_expMeasure {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r = (1 - Real.sqrt (c / (r + c))) / 2 := by
  have h1 := integral_gaussianQ_sqrt_expMeasure hr (mul_nonneg zero_le_two hc)
  have hfrac : 2 * c / (2 * r + 2 * c) = c / (r + c) := by
    have hrc : r + c ≠ 0 := by linarith
    field_simp [hrc]
  simpa only [mul_assoc, hfrac] using h1

end ProbabilityTheory

end
