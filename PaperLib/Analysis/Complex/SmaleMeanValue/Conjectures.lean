module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Classical Smale and Dubinin--Sugawa Conjectures and Degree-2 Cases

This module defines the classical and normalized Smale mean value quantities and conjectures, the
Miles--Leighton--Pilgrim critical-point iteration conjecture, and the classical and normalized
Dubinin--Sugawa dual conjectures for complex polynomials $P \in \mathbb{C}[z]$ ($\deg P \ge 2$),
together with their definitional API lemmas and unconditional verification in degree $2$.

## Main declarations

* `Polynomial.smaleRatio`, `Polynomial.smaleConst`: Smale's minimal critical difference-quotient
  ratio at a non-critical point and its supremum over all non-critical points.
* `Polynomial.SmaleMeanValueConjectureWeak`, `Polynomial.SmaleMeanValueConjectureSharp`,
  `Polynomial.SmaleMeanValueConjecture`: the weak ($K = 1$), sharp ($K = (n - 1)/n$), and
  disjunctive forms of Smale's mean value conjecture.
* `Polynomial.smaleNormalizedVal`, `Polynomial.SmaleNormalizedMeanValueConjecture`,
  `Polynomial.SmaleNormalizedMeanValueConjectureLiteral`: the normalized Smale functional
  $\inf_{P'(w) = 0} |P(w)/w|$ for $P(0) = 0, P'(0) = 1$, together with its inequality and literal
  equality formulations.
* `Polynomial.MilesLeightonPilgrimConjecture`: the Miles--Leighton--Pilgrim dynamical conjecture
  asserting the existence of a critical point $w$ with $|P(w)/w| \le 1$ whose forward orbit under
  $P$ converges to $0$.
* `Polynomial.dubininSugawaRatio`, `Polynomial.dubininSugawaConst`,
  `Polynomial.DubininSugawaDualConjecture`, `Polynomial.dubininSugawaNormalizedVal`,
  `Polynomial.DubininSugawaNormalizedDualConjecture`,
  `Polynomial.DubininSugawaNormalizedDualConjectureLiteral`: the Dubinin--Sugawa dual supremum
  functional, constant, and conjectures with lower bound $1/n$.
* `Polynomial.smaleMeanValueSharp_implies_weak`: implication from the sharp form to the weak form
  of Smale's mean value conjecture.
* `Polynomial.exists_crit_norm_sub_div_le_half_of_natDegree_eq_two`,
  `Polynomial.exists_crit_norm_div_two_le_of_natDegree_eq_two`: unconditional proof of both the
  sharp Smale bound and the Dubinin--Sugawa dual bound for quadratic polynomials ($\deg P = 2$).

## References

* K. Mahesh Krishna, *C*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean
  Value Conjecture*, arXiv:2206.08154 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set
open scoped Topology

namespace Polynomial

/-! ### Classical Smale Quantities and Conjectures -/

/-- **Smale's critical difference-quotient ratio:** for $P \in \mathbb{C}[z]$ and
$z \in \mathbb{C}$, $\|P'(z)\|^{-1} \inf_{P'(w) = 0} \|P(z) - P(w)\| / \|z - w\|$. -/
noncomputable def smaleRatio (P : ℂ[X]) (z : ℂ) : ℝ :=
  (‖P.derivative.eval z‖)⁻¹ *
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0})

/-- **Smale's polynomial constant:** for $P \in \mathbb{C}[z]$, the supremum of `smaleRatio P z`
over all non-critical points $z \in \mathbb{C}$ ($P'(z) \ne 0$). -/
noncomputable def smaleConst (P : ℂ[X]) : ℝ :=
  sSup (smaleRatio P '' {z : ℂ | P.derivative.eval z ≠ 0})

/-- **Weak Smale Mean Value Conjecture ($K = 1$):** for every polynomial $P \in \mathbb{C}[z]$ of
degree $\ge 2$ and every $z \in \mathbb{C}$ with $P'(z) \ne 0$,
$\inf_{P'(w) = 0} \|P(z) - P(w)\| / \|z - w\| \le \|P'(z)\|$. -/
def SmaleMeanValueConjectureWeak : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) ≤
      ‖P.derivative.eval z‖

/-- **Sharp Smale Mean Value Conjecture ($K = (n - 1)/n$):** for every polynomial
$P \in \mathbb{C}[z]$ of degree $n \ge 2$ and every $z \in \mathbb{C}$ with $P'(z) \ne 0$,
$\inf_{P'(w) = 0} \|P(z) - P(w)\| / \|z - w\| \le \frac{n - 1}{n}\,\|P'(z)\|$. -/
def SmaleMeanValueConjectureSharp : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) ≤
      ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖

/-- **Smale's Mean Value Conjecture (disjunctive formulation):** either the weak ($K = 1$) or the
sharp ($K = (n - 1)/n$) form of Smale's mean value conjecture holds. -/
def SmaleMeanValueConjecture : Prop :=
  SmaleMeanValueConjectureWeak ∨ SmaleMeanValueConjectureSharp

/-- Definitional unfolding of `Polynomial.smaleRatio`. -/
theorem smaleRatio_def (P : ℂ[X]) (z : ℂ) :
    smaleRatio P z = (‖P.derivative.eval z‖)⁻¹ *
      sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
        {w : ℂ | P.derivative.eval w = 0}) := by
  rfl

/-- Definitional unfolding of `Polynomial.smaleConst`. -/
theorem smaleConst_def (P : ℂ[X]) :
    smaleConst P = sSup (smaleRatio P '' {z : ℂ | P.derivative.eval z ≠ 0}) := by
  rfl

/-- Definitional unfolding of `Polynomial.SmaleMeanValueConjectureWeak`. -/
theorem smaleMeanValueConjectureWeak_def :
    SmaleMeanValueConjectureWeak =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
          {w : ℂ | P.derivative.eval w = 0}) ≤ ‖P.derivative.eval z‖) := by
  rfl

/-- Simp equivalence for `Polynomial.SmaleMeanValueConjectureWeak`. -/
@[simp]
theorem smaleMeanValueConjectureWeak_iff :
    SmaleMeanValueConjectureWeak ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
          {w : ℂ | P.derivative.eval w = 0}) ≤ ‖P.derivative.eval z‖ := by
  exact Iff.rfl

/-- Definitional unfolding of `Polynomial.SmaleMeanValueConjectureSharp`. -/
theorem smaleMeanValueConjectureSharp_def :
    SmaleMeanValueConjectureSharp =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
          {w : ℂ | P.derivative.eval w = 0}) ≤
          ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖) := by
  rfl

/-- Simp equivalence for `Polynomial.SmaleMeanValueConjectureSharp`. -/
@[simp]
theorem smaleMeanValueConjectureSharp_iff :
    SmaleMeanValueConjectureSharp ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
          {w : ℂ | P.derivative.eval w = 0}) ≤
          ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖ := by
  exact Iff.rfl

/-- Definitional unfolding of `Polynomial.SmaleMeanValueConjecture`. -/
theorem smaleMeanValueConjecture_def :
    SmaleMeanValueConjecture = (SmaleMeanValueConjectureWeak ∨ SmaleMeanValueConjectureSharp) := by
  rfl

/-- Simp equivalence for `Polynomial.SmaleMeanValueConjecture`. -/
@[simp]
theorem smaleMeanValueConjecture_iff :
    SmaleMeanValueConjecture ↔ SmaleMeanValueConjectureWeak ∨ SmaleMeanValueConjectureSharp := by
  exact Iff.rfl

/-! ### Normalized Smale Quantities and Conjectures -/

/-- **Normalized Smale critical value functional:** for $P \in \mathbb{C}[z]$, the infimum
$\inf_{P'(w) = 0} \|P(w) / w\|$. -/
noncomputable def smaleNormalizedVal (P : ℂ[X]) : ℝ :=
  sInf ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0})

/-- **Normalized Smale Mean Value Conjecture:** for every normalized polynomial
$P \in \mathbb{C}[z]$ with $\deg P = n \ge 2$, $P(0) = 0$, and $P'(0) = 1$,
$\inf_{P'(w) = 0} \|P(w) / w\| \le \frac{n - 1}{n}$. -/
def SmaleNormalizedMeanValueConjecture : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
    smaleNormalizedVal P ≤ ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)

/-- **Literal (equality) form of the Normalized Smale Mean Value Conjecture:** asserts
$\inf_{P'(w) = 0} \|P(w) / w\| = \frac{n - 1}{n}$ for every normalized polynomial $P$ of degree
$n \ge 2$ with $P(0) = 0$ and $P'(0) = 1$ (note that the inequality direction is
`SmaleNormalizedMeanValueConjecture`). -/
def SmaleNormalizedMeanValueConjectureLiteral : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
    smaleNormalizedVal P = ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)

/-- Definitional unfolding of `Polynomial.smaleNormalizedVal`. -/
theorem smaleNormalizedVal_def (P : ℂ[X]) :
    smaleNormalizedVal P =
      sInf ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0}) := by
  rfl

/-- Definitional unfolding of `Polynomial.SmaleNormalizedMeanValueConjecture`. -/
theorem smaleNormalizedMeanValueConjecture_def :
    SmaleNormalizedMeanValueConjecture =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        smaleNormalizedVal P ≤ ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)) := by
  rfl

/-- Simp equivalence for `Polynomial.SmaleNormalizedMeanValueConjecture`. -/
@[simp]
theorem smaleNormalizedMeanValueConjecture_iff :
    SmaleNormalizedMeanValueConjecture ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        smaleNormalizedVal P ≤ ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) := by
  exact Iff.rfl

/-- Definitional unfolding of `Polynomial.SmaleNormalizedMeanValueConjectureLiteral`. -/
theorem smaleNormalizedMeanValueConjectureLiteral_def :
    SmaleNormalizedMeanValueConjectureLiteral =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        smaleNormalizedVal P = ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)) := by
  rfl

/-- Simp equivalence for `Polynomial.SmaleNormalizedMeanValueConjectureLiteral`. -/
@[simp]
theorem smaleNormalizedMeanValueConjectureLiteral_iff :
    SmaleNormalizedMeanValueConjectureLiteral ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        smaleNormalizedVal P = ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) := by
  exact Iff.rfl

/-! ### Miles--Leighton--Pilgrim Dynamics Conjecture -/

/-- **Miles--Leighton--Pilgrim Conjecture:** for every normalized polynomial $P \in \mathbb{C}[z]$
with $\deg P \ge 2$, $P(0) = 0$, and $P'(0) = 1$, there exists a critical point $w \in \mathbb{C}$
($P'(w) = 0$) satisfying $\|P(w) / w\| \le 1$ whose forward iterate sequence $P^{\circ m}(w)$
converges to $0$ as $m \to \infty$. -/
def MilesLeightonPilgrimConjecture : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
    ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖P.eval w / w‖ ≤ 1 ∧
      Filter.Tendsto (fun m : ℕ ↦ (fun u : ℂ ↦ P.eval u)^[m] w) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Polynomial.MilesLeightonPilgrimConjecture`. -/
theorem milesLeightonPilgrimConjecture_def :
    MilesLeightonPilgrimConjecture =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖P.eval w / w‖ ≤ 1 ∧
          Filter.Tendsto (fun m : ℕ ↦ (fun u : ℂ ↦ P.eval u)^[m] w) Filter.atTop (nhds 0)) := by
  rfl

/-- Simp equivalence for `Polynomial.MilesLeightonPilgrimConjecture`. -/
@[simp]
theorem milesLeightonPilgrimConjecture_iff :
    MilesLeightonPilgrimConjecture ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖P.eval w / w‖ ≤ 1 ∧
          Filter.Tendsto (fun m : ℕ ↦ (fun u : ℂ ↦ P.eval u)^[m] w) Filter.atTop (nhds 0) := by
  exact Iff.rfl

/-! ### Classical and Normalized Dubinin--Sugawa Dual Quantities and Conjectures -/

/-- **Dubinin--Sugawa dual critical ratio:** for $P \in \mathbb{C}[z]$ and $z \in \mathbb{C}$,
$\|P'(z)\|^{-1} \sup_{P'(w) = 0} \|P(z) - P(w)\| / \|z - w\|$. -/
noncomputable def dubininSugawaRatio (P : ℂ[X]) (z : ℂ) : ℝ :=
  (‖P.derivative.eval z‖)⁻¹ *
    sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0})

/-- **Dubinin--Sugawa polynomial constant:** for $P \in \mathbb{C}[z]$, the infimum of
`dubininSugawaRatio P z` over all non-critical points $z \in \mathbb{C}$ ($P'(z) \ne 0$). -/
noncomputable def dubininSugawaConst (P : ℂ[X]) : ℝ :=
  sInf (dubininSugawaRatio P '' {z : ℂ | P.derivative.eval z ≠ 0})

/-- **Dubinin--Sugawa Dual Conjecture:** for every polynomial $P \in \mathbb{C}[z]$ of degree
$n \ge 2$ and every $z \in \mathbb{C}$ with $P'(z) \ne 0$,
$\|P'(z)\| / n \le \sup_{P'(w) = 0} \|P(z) - P(w)\| / \|z - w\|$. -/
def DubininSugawaDualConjecture : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
    ‖P.derivative.eval z‖ / (P.natDegree : ℝ) ≤
      sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0})

/-- **Normalized Dubinin--Sugawa dual critical value functional:** for $P \in \mathbb{C}[z]$,
the supremum $\sup_{P'(w) = 0} \|P(w) / w\|$. -/
noncomputable def dubininSugawaNormalizedVal (P : ℂ[X]) : ℝ :=
  sSup ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0})

/-- **Normalized Dubinin--Sugawa Dual Conjecture:** for every normalized polynomial
$P \in \mathbb{C}[z]$ with $\deg P = n \ge 2$, $P(0) = 0$, and $P'(0) = 1$,
$n^{-1} \le \sup_{P'(w) = 0} \|P(w) / w\|$. -/
def DubininSugawaNormalizedDualConjecture : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
    ((P.natDegree : ℝ))⁻¹ ≤ dubininSugawaNormalizedVal P

/-- **Literal (equality) form of the Normalized Dubinin--Sugawa Dual Conjecture:** asserts
$\sup_{P'(w) = 0} \|P(w) / w\| = n^{-1}$ for every normalized polynomial $P$ of degree $n \ge 2$
with $P(0) = 0$ and $P'(0) = 1$ (note that the inequality direction is
`DubininSugawaNormalizedDualConjecture`). -/
def DubininSugawaNormalizedDualConjectureLiteral : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
    dubininSugawaNormalizedVal P = ((P.natDegree : ℝ))⁻¹

/-- Definitional unfolding of `Polynomial.dubininSugawaRatio`. -/
theorem dubininSugawaRatio_def (P : ℂ[X]) (z : ℂ) :
    dubininSugawaRatio P z = (‖P.derivative.eval z‖)⁻¹ *
      sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
        {w : ℂ | P.derivative.eval w = 0}) := by
  rfl

/-- Definitional unfolding of `Polynomial.dubininSugawaConst`. -/
theorem dubininSugawaConst_def (P : ℂ[X]) :
    dubininSugawaConst P = sInf (dubininSugawaRatio P '' {z : ℂ | P.derivative.eval z ≠ 0}) := by
  rfl

/-- Definitional unfolding of `Polynomial.DubininSugawaDualConjecture`. -/
theorem dubininSugawaDualConjecture_def :
    DubininSugawaDualConjecture =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        ‖P.derivative.eval z‖ / (P.natDegree : ℝ) ≤
          sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0})) := by
  rfl

/-- Simp equivalence for `Polynomial.DubininSugawaDualConjecture`. -/
@[simp]
theorem dubininSugawaDualConjecture_iff :
    DubininSugawaDualConjecture ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        ‖P.derivative.eval z‖ / (P.natDegree : ℝ) ≤
          sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0}) := by
  exact Iff.rfl

/-- Definitional unfolding of `Polynomial.dubininSugawaNormalizedVal`. -/
theorem dubininSugawaNormalizedVal_def (P : ℂ[X]) :
    dubininSugawaNormalizedVal P =
      sSup ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0}) := by
  rfl

/-- Definitional unfolding of `Polynomial.DubininSugawaNormalizedDualConjecture`. -/
theorem dubininSugawaNormalizedDualConjecture_def :
    DubininSugawaNormalizedDualConjecture =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        ((P.natDegree : ℝ))⁻¹ ≤ dubininSugawaNormalizedVal P) := by
  rfl

/-- Simp equivalence for `Polynomial.DubininSugawaNormalizedDualConjecture`. -/
@[simp]
theorem dubininSugawaNormalizedDualConjecture_iff :
    DubininSugawaNormalizedDualConjecture ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        ((P.natDegree : ℝ))⁻¹ ≤ dubininSugawaNormalizedVal P := by
  exact Iff.rfl

/-- Definitional unfolding of `Polynomial.DubininSugawaNormalizedDualConjectureLiteral`. -/
theorem dubininSugawaNormalizedDualConjectureLiteral_def :
    DubininSugawaNormalizedDualConjectureLiteral =
      (∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        dubininSugawaNormalizedVal P = ((P.natDegree : ℝ))⁻¹) := by
  rfl

/-- Simp equivalence for `Polynomial.DubininSugawaNormalizedDualConjectureLiteral`. -/
@[simp]
theorem dubininSugawaNormalizedDualConjectureLiteral_iff :
    DubininSugawaNormalizedDualConjectureLiteral ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
        dubininSugawaNormalizedVal P = ((P.natDegree : ℝ))⁻¹ := by
  exact Iff.rfl

/-! ### Relations and Unconditional Degree-2 Theorems -/

/-- The sharp form of Smale's mean value conjecture ($K = (n - 1)/n$) implies the weak form
($K = 1$), since $(n - 1)/n \le 1$ for every $n \ge 2$. -/
theorem smaleMeanValueSharp_implies_weak :
    SmaleMeanValueConjectureSharp → SmaleMeanValueConjectureWeak := by
  intro hSharp P hP z hz
  have h1 := hSharp P hP z hz
  have hn_pos : (0 : ℝ) < (P.natDegree : ℝ) := by positivity
  have hratio : ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    linarith
  have hmul : ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖ ≤
      1 * ‖P.derivative.eval z‖ :=
    mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  linarith

private lemma quadratic_eval_and_deriv {P : ℂ[X]} (hP : P.natDegree = 2) :
    P.coeff 2 ≠ 0 ∧
      (∀ u : ℂ, P.eval u = P.coeff 2 * u ^ 2 + P.coeff 1 * u + P.coeff 0) ∧
      (∀ u : ℂ, P.derivative.eval u = 2 * P.coeff 2 * u + P.coeff 1) := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  have ha2_ne : P.coeff 2 ≠ 0 := by
    rw [← hP, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP0
  have hsum : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 := by
    have h1 := P.as_sum_range_C_mul_X_pow
    rw [hP] at h1
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_assoc]
  refine ⟨ha2_ne, fun u ↦ ?_, fun u ↦ ?_⟩
  · conv_lhs => rw [hsum]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · have hderiv : P.derivative = C (P.coeff 1) + C (2 * P.coeff 2) * X := by
      conv_lhs => rw [hsum]
      simp only [derivative_add, derivative_C, derivative_mul, derivative_X, derivative_pow,
        Nat.cast_ofNat, C_mul]
      ring
    rw [hderiv]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring

private lemma exists_crit_norm_sub_div_eq_half_of_natDegree_eq_two {P : ℂ[X]}
    (hP : P.natDegree = 2) {z : ℂ} (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ = ‖P.derivative.eval z‖ / 2 := by
  obtain ⟨ha2_ne, heval, hderiv⟩ := quadratic_eval_and_deriv hP
  let a₂ : ℂ := P.coeff 2
  let a₁ : ℂ := P.coeff 1
  let w : ℂ := -a₁ / (2 * a₂)
  have h2a2_ne : (2 : ℂ) * a₂ ≠ 0 := mul_ne_zero two_ne_zero ha2_ne
  have hw : P.derivative.eval w = 0 := by
    rw [hderiv]
    dsimp [w, a₂, a₁]
    field_simp [h2a2_ne]
    ring
  refine ⟨w, hw, ?_⟩
  have hzw_ne : z - w ≠ 0 := by
    intro h0
    have heq : w = z := (sub_eq_zero.mp h0).symm
    exact hz (heq ▸ hw)
  have hzw_norm_ne : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr hzw_ne
  have ha1_eq : a₁ = -2 * a₂ * w := by
    dsimp [w, a₂, a₁]
    field_simp [h2a2_ne]
  have hdiff_eval : P.eval z - P.eval w = a₂ * (z - w) ^ 2 := by
    rw [heval z, heval w]
    change a₂ * z ^ 2 + a₁ * z + P.coeff 0 - (a₂ * w ^ 2 + a₁ * w + P.coeff 0) = a₂ * (z - w) ^ 2
    rw [ha1_eq]
    ring
  have hderiv_z : P.derivative.eval z = 2 * a₂ * (z - w) := by
    rw [hderiv z]
    change 2 * a₂ * z + a₁ = 2 * a₂ * (z - w)
    rw [ha1_eq]
    ring
  rw [hdiff_eval, hderiv_z, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat]
  field_simp [hzw_norm_ne]

/-- **Sharp Smale Mean Value Theorem in Degree 2:** every quadratic polynomial
$P \in \mathbb{C}[z]$ ($\deg P = 2$) has a critical point $w \in \mathbb{C}$ ($P'(w) = 0$)
satisfying $\|P(z) - P(w)\| / \|z - w\| \le \frac{2 - 1}{2}\,\|P'(z)\|$ whenever $P'(z) \ne 0$. -/
theorem exists_crit_norm_sub_div_le_half_of_natDegree_eq_two {P : ℂ[X]}
    (hP : P.natDegree = 2) {z : ℂ} (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ ≤ ((2 : ℝ) - 1) / (2 : ℝ) * ‖P.derivative.eval z‖ := by
  obtain ⟨w, hw, heq⟩ := exists_crit_norm_sub_div_eq_half_of_natDegree_eq_two hP hz
  refine ⟨w, hw, ?_⟩
  linarith

/-- **Dubinin--Sugawa Dual Bound in Degree 2:** every quadratic polynomial $P \in \mathbb{C}[z]$
($\deg P = 2$) has a critical point $w \in \mathbb{C}$ ($P'(w) = 0$) satisfying
$\|P'(z)\| / 2 \le \|P(z) - P(w)\| / \|z - w\|$ whenever $P'(z) \ne 0$. -/
theorem exists_crit_norm_div_two_le_of_natDegree_eq_two {P : ℂ[X]}
    (hP : P.natDegree = 2) {z : ℂ} (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.derivative.eval z‖ / 2 ≤ ‖P.eval z - P.eval w‖ / ‖z - w‖ := by
  obtain ⟨w, hw, heq⟩ := exists_crit_norm_sub_div_eq_half_of_natDegree_eq_two hP hz
  exact ⟨w, hw, le_of_eq heq.symm⟩

/-- **Infimum Form of Sharp Smale MVT in Degree 2:** for every quadratic polynomial
$P \in \mathbb{C}[z]$ ($\deg P = 2$) and every $z \in \mathbb{C}$ with $P'(z) \ne 0$,
$\inf_{P'(w) = 0} \|P(z) - P(w)\| / \|z - w\| \le \frac{2 - 1}{2}\,\|P'(z)\|$. -/
theorem sInf_crit_norm_sub_div_le_half_of_natDegree_eq_two {P : ℂ[X]}
    (hP : P.natDegree = 2) {z : ℂ} (hz : P.derivative.eval z ≠ 0) :
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) ≤
      ((2 : ℝ) - 1) / (2 : ℝ) * ‖P.derivative.eval z‖ := by
  obtain ⟨w, hw, hle⟩ := exists_crit_norm_sub_div_le_half_of_natDegree_eq_two hP hz
  have hbdd : BddBelow
      ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩
  exact (csInf_le hbdd ⟨w, hw, rfl⟩).trans hle

/-- **Supremum Form of Dubinin--Sugawa Dual Bound in Degree 2:** for every quadratic polynomial
$P \in \mathbb{C}[z]$ ($\deg P = 2$) and every $z \in \mathbb{C}$ with $P'(z) \ne 0$,
$\|P'(z)\| / 2 \le \sup_{P'(w) = 0} \|P(z) - P(w)\| / \|z - w\|$. -/
theorem norm_div_two_le_sSup_crit_of_natDegree_eq_two {P : ℂ[X]}
    (hP : P.natDegree = 2) {z : ℂ} (hz : P.derivative.eval z ≠ 0) :
    ‖P.derivative.eval z‖ / 2 ≤
      sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
        {w : ℂ | P.derivative.eval w = 0}) := by
  obtain ⟨w, hw, hle⟩ := exists_crit_norm_div_two_le_of_natDegree_eq_two hP hz
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hz
  have hfin_crit : ({w : ℂ | P.derivative.eval w = 0} : Set ℂ).Finite := by
    refine P.derivative.roots.toFinset.finite_toSet.subset fun v hv ↦ ?_
    exact Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv)
  have hbdd : BddAbove
      ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) :=
    (hfin_crit.image _).bddAbove
  exact hle.trans (le_csSup hbdd ⟨w, hw, rfl⟩)

end Polynomial
