/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerMonotone
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay

/-!
# Pollard's Complete Monotonicity and Positivity for Mittag-Leffler Functions

Provides the classical one-parameter Pollard complete monotonicity theorem for
$x \mapsto E_\alpha(-x)$ ($0 < \alpha \le 1$) and global real-line strict positivity of
$E_\alpha(-x)$ and $E_{\alpha, \alpha}(-x)$, factored onto the canonical characterizations in
`PaperLib.Analysis.SpecialFunctions.MittagLefflerMonotone` and the negative-axis positivity results
in `PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay`.

This module also publicly re-exports `PaperLib.Analysis.SpecialFunctions.MittagLeffler` and
`PaperLib.Analysis.SpecialFunctions.MittagLefflerMonotone`, preserving downstream access to the
derivative identity `Real.hasDerivAt_mittagLefflerOne` / `Real.mul_deriv_mittagLefflerOne` and
the explicit integer-order evaluations at $\alpha = 3, 4$.

## Main declarations

- `Real.isCompletelyMonotone_mittagLefflerOne_neg`: Pollard's complete monotonicity theorem for
  $x \mapsto E_\alpha(-x)$ when $0 < \alpha \le 1$.
- `Real.mittagLefflerOne_neg_pos`, `Real.mittagLeffler_self_neg_pos`,
  `Real.mittagLeffler_self_neg_nonneg`: strict positivity and nonnegativity of $E_\alpha(-x)$ and
  $E_{\alpha, \alpha}(-x)$ on $\mathbb{R}$ for $0 < \alpha \le 1$.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section

namespace Real

/-- **Pollard's complete monotonicity theorem (1948)**: for $0 < \alpha \le 1$, the function
$x \mapsto E_\alpha(-x)$ is completely monotone on $[0, \infty)$. -/
theorem isCompletelyMonotone_mittagLefflerOne_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) :=
  (isCompletelyMonotone_mittagLefflerOne_neg_iff hα0).mpr hα1

/-- Strict positivity of $E_\alpha(-x)$ on $\mathbb{R}$ for $0 < \alpha \le 1$. -/
theorem mittagLefflerOne_neg_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    0 < Real.mittagLefflerOne α (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [Real.mittagLefflerOne_def]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 hx
  · exact Real.mittagLefflerOne_pos hα0 (neg_nonneg.mpr hx)

/-- Strict positivity of $E_{\alpha, \alpha}(-x)$ on $\mathbb{R}$ for $0 < \alpha \le 1$. -/
theorem mittagLeffler_self_neg_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    0 < Real.mittagLeffler α α (-x) := by
  rcases le_total 0 x with hx | hx
  · exact Real.mittagLeffler_neg_pos hα0 hα1 le_rfl hx
  · exact Real.mittagLeffler_pos hα0 hα0 (neg_nonneg.mpr hx)

/-- Nonnegativity of $E_{\alpha, \alpha}(-x)$ on $\mathbb{R}$ for $0 < \alpha \le 1$. -/
theorem mittagLeffler_self_neg_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    0 ≤ Real.mittagLeffler α α (-x) :=
  (mittagLeffler_self_neg_pos hα0 hα1 x).le

end Real
