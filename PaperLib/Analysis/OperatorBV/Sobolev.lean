/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.SobolevBase
public import PaperLib.Analysis.OperatorBV.Symbol

import PaperLib.Analysis.BoundedVariation.OperatorBV.VanSchaftingenDuality

/-!
# Limiting $L^1$ Gagliardo--Nirenberg--Sobolev Inequality for Cancelling Operators

For a finite-dimensional real inner product space $E$ of dimension $d \ge 2$ and an
$\mathbb{R}$-elliptic, cancelling constant-coefficient homogeneous first-order symbol
$\mathbb{A} : E \to \mathcal{L}(V, W)$, this module proves unconditionally under standard Lean
axioms Van Schaftingen's limiting $L^1$ Sobolev inequality
`OperatorBV.vanSchaftingen_limiting_sobolev` and derives the unified $\mathbb{C}$-elliptic Sobolev
bound `OperatorBV.IsCEllipticSymbol.exists_eLpNorm_sobolev_le` across all dimensions $d \ge 1$ by
combining `vanSchaftingen_limiting_sobolev` ($d \ge 2$) with the unconditional one-dimensional
Fundamental Theorem of Calculus bound and sharpness counterexamples in
`PaperLib.Analysis.OperatorBV.SobolevBase`.

## Main results

* `OperatorBV.vanSchaftingen_limiting_sobolev`
* `OperatorBV.IsCEllipticSymbol.exists_eLpNorm_sobolev_le`

## References

* J. Van Schaftingen, *Limiting Sobolev inequalities for vector fields and canceling linear
  differential operators*, J. Eur. Math. Soc. (JEMS) 15 (2013), no. 3, 877–921, Theorem 1.3.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Van Schaftingen Limiting $L^1$ Sobolev Inequality -/

section VanSchaftingenPillar

/-- **Van Schaftingen's limiting $L^1$ Sobolev inequality**
(J. Van Schaftingen, *Limiting Sobolev inequalities for vector fields and canceling linear
differential operators*, *J. Eur. Math. Soc. (JEMS)* **15** (2013), no. 3, 877--921, Theorem 1.3):
for `dim_ℝ E ≥ 2` and any $\mathbb{R}$-elliptic, cancelling first-order constant-coefficient symbol
`A : E →L[ℝ] (V →L[ℝ] W)`, there exists `C > 0` such that
`‖u‖_{L^{d/(d-1)}(E)} ≤ C ‖A(D)u‖_{L¹(E)}` for all smooth compactly supported fields
`u ∈ 𝓓(⊤, V)`. -/
theorem vanSchaftingen_limiting_sobolev {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hE : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA_ell : IsEllipticSymbol A) (hA_canc : IsCancellingSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓((⊤ : Opens E), V),
      eLpNorm (u : E → V)
        ((Module.finrank ℝ E : ℝ≥0∞) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) volume ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume :=
  PaperLib.OperatorBV.exists_eLpNorm_sobolev_le_of_cancelling hE hA_ell hA_canc

/-- **Unified $\mathbb{C}$-elliptic limiting $L^1$ Sobolev inequality (`d ≥ 1`)**:
for any finite-dimensional real inner product space `E` with `1 ≤ Module.finrank ℝ E` and any
$\mathbb{C}$-elliptic symbol `A : E →L[ℝ] (V →L[ℝ] W)`, there exists `C > 0` such that every
`u ∈ 𝓓(⊤, V)` satisfies `‖u‖_{L^{d/(d-1)}(E)} ≤ C ‖A(D)u‖_{L¹(E)}` (with `d / (d - 1) = ∞` in
`ℝ≥0∞` when `d = 1`). -/
theorem IsCEllipticSymbol.exists_eLpNorm_sobolev_le {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hE : 1 ≤ Module.finrank ℝ E) {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓((⊤ : Opens E), V),
      eLpNorm (u : E → V)
        ((Module.finrank ℝ E : ℝ≥0∞) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) volume ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume := by
  rcases eq_or_lt_of_le hE with h1 | h2
  · have h1' : Module.finrank ℝ E = 1 := h1.symm
    obtain ⟨C, hC, hbd⟩ :=
      OperatorBV.IsEllipticSymbol.exists_eLpNorm_top_le_of_finrank_eq_one h1' hA.isEllipticSymbol
    have hexp :
        ((Module.finrank ℝ E : ℝ≥0∞) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) = (⊤ : ℝ≥0∞) := by
      rw [h1']
      simp
    rw [hexp]
    exact ⟨C, hC, hbd⟩
  · have h2' : 2 ≤ Module.finrank ℝ E := h2
    exact vanSchaftingen_limiting_sobolev h2' hA.isEllipticSymbol (hA.isCancellingSymbol h2')

end VanSchaftingenPillar

end OperatorBV
