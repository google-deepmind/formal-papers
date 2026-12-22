module

public import PaperLib.Probability.GaussianTail.CraigIntegral

/-!
# Craig's Integral Formula for the Gaussian Tail Function

This module re-exports `PaperLib.Probability.GaussianTail.CraigIntegral` and provides the
snake-case theorem `ProbabilityTheory.gaussianQ_eq_craig_integral` as a direct alias of
`ProbabilityTheory.gaussianQ_eq_craigIntegral`, proved under standard Lean axioms.

## Main results

- `ProbabilityTheory.gaussianQ_eq_craig_integral`: Craig's finite-interval trigonometric integral
  representation for `ProbabilityTheory.gaussianQ` on $[0, \infty)$.

## References

- John W. Craig, *A new, simple and exact result for calculating the probability of error for
  two-dimensional signal constellations*, IEEE Military Communications Conference (MILCOM), 1991,
  pp. 571–575.
* Peng Zhang, Jian Dang, Zaichen Zhang, *Code-Domain Grouped Index Modulation for Spectrally
  Efficient Spread-Spectrum Communications*, arXiv:2608.24642 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

/-- **Craig's integral formula** for the standard Gaussian tail function: for every $x \ge 0$,
$$Q(x) = \frac{1}{\pi} \int_0^{\pi/2} \exp\!\left(-\frac{x^2}{2\sin^2\theta}\right) d\theta.$$ -/
theorem gaussianQ_eq_craig_integral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) :=
  gaussianQ_eq_craigIntegral hx

end ProbabilityTheory

end
