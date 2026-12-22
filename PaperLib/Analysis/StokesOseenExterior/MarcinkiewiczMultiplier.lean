module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier

import PaperLib.Analysis.StokesOseenExterior.KyedMarcinkiewicz

/-!
# Marcinkiewicz $L^q(\mathbb{R}^d)$ Fourier Multiplier Theorem

This module provides the compatibility entrypoints `TauCeti.PDE.memLp_top_of_lizorkin_zero` and
`TauCeti.PDE.marcinkiewicz_multiplier_proved` (the $\beta = 0$ case of Lizorkin's multiplier
theorem), delegating directly to the unified Marcinkiewicz pipeline in
`PaperLib.Analysis.StokesOseenExterior.KyedMarcinkiewicz` and
`PaperLib.Analysis.StokesOseenExterior.DyadicBoxCalculus`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory
open scoped ENNReal

/-- Every symbol satisfying the $\beta = 0$ Lizorkin (Marcinkiewicz) condition lies in
$L^\infty(\mathbb{R}^d)$. -/
theorem memLp_top_of_lizorkin_zero {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) : MemLp m ∞ volume :=
  memLp_top_of_satisfiesLizorkinSymbolBound hm

/-- **$d$-dimensional Marcinkiewicz $L^q(\mathbb{R}^d)$ Fourier multiplier theorem**: for every
dimension $d \in \mathbb{N}$ and exponent $1 < q < \infty$, there exists a constant $C > 0$
depending only on $(d, q)$ such that every symbol $m$ satisfying the $\beta = 0$ Lizorkin
(Marcinkiewicz) bound with constant $B$ is an $(L^q(\mathbb{R}^d), L^q(\mathbb{R}^d))$ Fourier
multiplier with bound $C B$. -/
theorem marcinkiewicz_multiplier_proved {d : ℕ} {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ),
      SatisfiesLizorkinSymbolBound d 0 B m →
      IsEuclideanLpMultiplier d q q (C * B) m :=
  marcinkiewicz_fourier_multiplier_pure d hq

end TauCeti.PDE
