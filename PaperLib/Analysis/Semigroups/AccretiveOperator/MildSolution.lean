/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.AccretiveOperator.Discretization

import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Mild Solutions, Bénilan Contraction, and Uniform $\varepsilon$-Approximation

This module builds the Bénilan–Crandall–Pazy mild solution theory for nonlinear evolution
inclusions `u'(t) + A u(t) ∋ f(t)` with `u(0) = u₀` in real normed and Banach spaces `E`.

We define Bénilan's shifted $\varepsilon$-discretizations (`IsIntervalEpsDiscretization`), exact
and sampled $\varepsilon$-approximate solutions (`IsEpsApproxSolutionOn`,
`IsSampledApproxSolutionOn`), compact-interval mild and sampled mild solutions (`IsMildSolutionOn`,
`IsSampledMildSolutionOn`), and global `[0, ∞)` mild solutions (`IsGlobalMildSolution`,
`IsGlobalSampledMildSolution`).

Using `kobayashi_double_index_integral_bound` and `exists_lipschitzWith_integral_sub_le`, we prove:
* subinterval restriction (`IsMildSolutionOn.mono_interval`,
  `IsSampledMildSolutionOn.mono_interval`),
* domain closure membership (`IsMildSolutionOn.mem_closure_dom`),
* Kobayashi's uniform integral comparison on `[0, T]` (`kobayashi_Icc_bound`),
* Bénilan's integral contraction inequality and uniqueness
  (`norm_sub_le_add_intervalIntegral_of_isMildSolutionOn`,
  `norm_sub_le_add_integral_of_isMildSolutionOn`, `eqOn_of_isMildSolutionOn_ae`,
  `eqOn_of_isMildSolutionOn`, `eqOn_of_isGlobalMildSolution`),
* uniform convergence rate of arbitrary $\varepsilon$-approximate solutions
  (`tendsto_epsApprox_uniform`).

## Main declarations

* `IsIntervalEpsDiscretization`, `IsEpsApproxSolutionOn`, `IsSampledApproxSolutionOn`:
  Bénilan $\varepsilon$-discretizations and implicit Euler approximate solutions.
* `IsMildSolutionOn`, `IsSampledMildSolutionOn`, `IsGlobalMildSolution`,
  `IsGlobalSampledMildSolution`: compact and global mild solution predicates.
* `IsMildSolutionOn.mono_interval`, `IsSampledMildSolutionOn.mono_interval`:
  restriction to smaller intervals `[0, a] ⊆ [0, b]`.
* `IsMildSolutionOn.mem_closure_dom`, `kobayashi_Icc_bound`,
  `norm_sub_le_add_intervalIntegral_of_isMildSolutionOn`,
  `norm_sub_le_add_integral_of_isMildSolutionOn`, `eqOn_of_isMildSolutionOn`,
  `eqOn_of_isGlobalMildSolution`: domain closure, Bénilan integral contraction, and uniqueness.
* `tendsto_epsApprox_uniform`: uniform convergence of $\varepsilon$-approximate solutions.

## References

* V. Barbu, *Nonlinear Differential Equations of Monotone Types in Banach Spaces*, Springer, 2010.
* P. Bénilan, *Équations d'évolution dans un espace de Banach quelconque et applications*,
  Ph.D. thesis, Université de Paris-Sud, Orsay, 1972.
* P. Bénilan, M. G. Crandall, and A. Pazy, *Nonlinear Evolution Equations Governed by Accretive
  Operators*, 1988.
* Davide Bianchi, Alberto G. Setti, Radosław K. Wojciechowski, *The generalized porous medium
  equation on graphs: existence and uniqueness of solutions with ℓ^1 data*, arXiv:2112.01733
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace AccretiveOperator

/-! ### Mild solutions and $\varepsilon$-approximate solutions -/

section SolutionDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Bénilan's shifted $\varepsilon$-discretization of `f : ℝ → E` on `[0, T]`: a strictly
monotone partition `0 ≤ t 0 < t 1 < ... < t n ≤ T` with `t 0 ≤ ε`, step sizes `≤ ε`, final gap
`T - t (Fin.last n) ≤ ε`, and discrete $L^1$ forcing error `≤ ε`. -/
def IsIntervalEpsDiscretization (f : ℝ → E) (T ε : ℝ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) : Prop :=
  0 ≤ t 0 ∧ t 0 ≤ ε ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
    (∀ i : Fin n, stepSize t i ≤ ε) ∧ T - t (Fin.last n) ≤ ε ∧
    (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε

/-- Defining characterization of `IsIntervalEpsDiscretization`. -/
theorem isIntervalEpsDiscretization_def {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} :
    IsIntervalEpsDiscretization f T ε t f_disc ↔
      0 ≤ t 0 ∧ t 0 ≤ ε ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
        (∀ i : Fin n, stepSize t i ≤ ε) ∧ T - t (Fin.last n) ≤ ε ∧
        (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε := Iff.rfl

/-- Unfolding equivalence for `IsIntervalEpsDiscretization`. -/
@[simp, grind =]
theorem isIntervalEpsDiscretization_iff {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} :
    IsIntervalEpsDiscretization f T ε t f_disc ↔
      0 ≤ t 0 ∧ t 0 ≤ ε ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
        (∀ i : Fin n, stepSize t i ≤ ε) ∧ T - t (Fin.last n) ≤ ε ∧
        (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε := Iff.rfl

/-- Monotonicity of `IsIntervalEpsDiscretization` in `ε`. -/
theorem IsIntervalEpsDiscretization.mono_eps {f : ℝ → E} {T ε ε' : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) (hε : ε ≤ ε') :
    IsIntervalEpsDiscretization f T ε' t f_disc :=
  ⟨h.1, h.2.1.trans hε, h.2.2.1, h.2.2.2.1, fun i ↦ (h.2.2.2.2.1 i).trans hε,
    h.2.2.2.2.2.1.trans hε, h.2.2.2.2.2.2.trans hε⟩

/-- Strict monotonicity of the time partition in `IsIntervalEpsDiscretization`. -/
theorem IsIntervalEpsDiscretization.strictMono {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) : StrictMono t := h.2.2.1

/-- Nonnegativity of the tolerance `ε` in `IsIntervalEpsDiscretization`. -/
theorem IsIntervalEpsDiscretization.nonneg_eps {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) : 0 ≤ ε := h.1.trans h.2.1

/-- Bound `t 0 ≤ ε` in `IsIntervalEpsDiscretization`. -/
theorem IsIntervalEpsDiscretization.first_le {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) : t 0 ≤ ε := h.2.1

/-- Step size bound `stepSize t i ≤ ε` in `IsIntervalEpsDiscretization`. -/
theorem IsIntervalEpsDiscretization.stepSize_le {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) (i : Fin n) : stepSize t i ≤ ε :=
  h.2.2.2.2.1 i

/-- Final-node bound `t (Fin.last n) ≤ T` in `IsIntervalEpsDiscretization`. -/
theorem IsIntervalEpsDiscretization.last_le {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) : t (Fin.last n) ≤ T := h.2.2.2.1

/-- End-gap bound `T - t (Fin.last n) ≤ ε` in `IsIntervalEpsDiscretization`. -/
theorem IsIntervalEpsDiscretization.gap_le {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) : T - t (Fin.last n) ≤ ε :=
  h.2.2.2.2.2.1

/-- Discrete $L^1$ error bound in `IsIntervalEpsDiscretization`. -/
theorem IsIntervalEpsDiscretization.integral_err_le {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) :
    (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε := h.2.2.2.2.2.2

/-- Every node of `IsIntervalEpsDiscretization f T ε t f_disc` lies in `Set.Icc 0 T`. -/
theorem IsIntervalEpsDiscretization.mem_Icc {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsIntervalEpsDiscretization f T ε t f_disc) (k : Fin (n + 1)) : t k ∈ Set.Icc 0 T :=
  ⟨h.1.trans (h.2.2.1.monotone (Fin.zero_le k)),
    (h.2.2.1.monotone (Fin.le_last k)).trans h.2.2.2.1⟩

/-- Every `IsEpsDiscretization` with `0 ≤ ε` is an `IsIntervalEpsDiscretization`. -/
theorem IsEpsDiscretization.isIntervalEpsDiscretization {f : ℝ → E} {T ε : ℝ} (hε : 0 ≤ ε)
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsEpsDiscretization f T ε t f_disc) :
    IsIntervalEpsDiscretization f T ε t f_disc := by
  rw [isEpsDiscretization_iff, isPartition_iff] at h
  exact ⟨h.1.1.symm.le, h.1.1.symm ▸ hε, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2⟩

variable [NormedSpace ℝ E]

/-- An **$\varepsilon$-approximate solution** starting at `u₀` is a partition `t`, discrete forcing
`f_disc`, and implicit Euler chain `u_disc` forming an `IsEpsDiscretization` with
`u_disc 0 = u₀`. -/
def IsEpsApproxSolutionOn (A : E → Set E) (f : ℝ → E) (T ε : ℝ) (u₀ : E)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E) : Prop :=
  IsEpsDiscretization f T ε t f_disc ∧ u_disc 0 = u₀ ∧ IsImplicitEulerChain A f_disc t u_disc

/-- Defining characterization of `IsEpsApproxSolutionOn`. -/
theorem isEpsApproxSolutionOn_def {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E} :
    IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc ↔
      IsEpsDiscretization f T ε t f_disc ∧ u_disc 0 = u₀ ∧
        IsImplicitEulerChain A f_disc t u_disc := Iff.rfl

/-- Unfolding equivalence for `IsEpsApproxSolutionOn`. -/
@[simp, grind =]
theorem isEpsApproxSolutionOn_iff {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E} :
    IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc ↔
      IsEpsDiscretization f T ε t f_disc ∧ u_disc 0 = u₀ ∧
        IsImplicitEulerChain A f_disc t u_disc := Iff.rfl

/-- Extracts `IsEpsDiscretization` from `IsEpsApproxSolutionOn`. -/
theorem IsEpsApproxSolutionOn.isEpsDiscretization {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc) :
    IsEpsDiscretization f T ε t f_disc := h.1

/-- Initial value `u_disc 0 = u₀` of `IsEpsApproxSolutionOn`. -/
theorem IsEpsApproxSolutionOn.initial {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc) : u_disc 0 = u₀ := h.2.1

/-- Implicit Euler chain property of `IsEpsApproxSolutionOn`. -/
theorem IsEpsApproxSolutionOn.chain {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc) :
    IsImplicitEulerChain A f_disc t u_disc := h.2.2

/-- Monotonicity of `IsEpsApproxSolutionOn` in `ε`. -/
theorem IsEpsApproxSolutionOn.mono_eps {A : E → Set E} {f : ℝ → E} {T ε ε' : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc) (hε : ε ≤ ε') :
    IsEpsApproxSolutionOn A f T ε' u₀ t f_disc u_disc :=
  ⟨h.1.mono_eps hε, h.2⟩

/-- A **sampled $\varepsilon$-approximate solution** starting at `u₀` uses right-endpoint sampling
`f_disc i = f (t i.succ)`. -/
def IsSampledApproxSolutionOn (A : E → Set E) (f : ℝ → E) (T ε : ℝ) (u₀ : E)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E) : Prop :=
  IsSampledEpsDiscretization f T ε t f_disc ∧ u_disc 0 = u₀ ∧
    IsImplicitEulerChain A f_disc t u_disc

/-- Defining characterization of `IsSampledApproxSolutionOn`. -/
theorem isSampledApproxSolutionOn_def {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E} :
    IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc ↔
      IsSampledEpsDiscretization f T ε t f_disc ∧ u_disc 0 = u₀ ∧
        IsImplicitEulerChain A f_disc t u_disc := Iff.rfl

/-- Unfolding equivalence for `IsSampledApproxSolutionOn`. -/
@[simp, grind =]
theorem isSampledApproxSolutionOn_iff {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E} :
    IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc ↔
      IsSampledEpsDiscretization f T ε t f_disc ∧ u_disc 0 = u₀ ∧
        IsImplicitEulerChain A f_disc t u_disc := Iff.rfl

/-- Extracts `IsSampledEpsDiscretization` from `IsSampledApproxSolutionOn`. -/
theorem IsSampledApproxSolutionOn.isSampledEpsDiscretization {A : E → Set E} {f : ℝ → E}
    {T ε : ℝ} {u₀ : E} {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    {u_disc : Fin (n + 1) → E} (h : IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc) :
    IsSampledEpsDiscretization f T ε t f_disc := h.1

/-- Initial value `u_disc 0 = u₀` of `IsSampledApproxSolutionOn`. -/
theorem IsSampledApproxSolutionOn.initial {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc) : u_disc 0 = u₀ := h.2.1

/-- Implicit Euler chain property of `IsSampledApproxSolutionOn`. -/
theorem IsSampledApproxSolutionOn.chain {A : E → Set E} {f : ℝ → E} {T ε : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc) :
    IsImplicitEulerChain A f_disc t u_disc := h.2.2

/-- Extracts `IsEpsApproxSolutionOn` from `IsSampledApproxSolutionOn`. -/
theorem IsSampledApproxSolutionOn.isEpsApproxSolutionOn {A : E → Set E} {f : ℝ → E} {T ε : ℝ}
    {u₀ : E} {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc) :
    IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc :=
  ⟨h.1.isEpsDiscretization, h.2⟩

/-- Monotonicity of `IsSampledApproxSolutionOn` in `ε`. -/
theorem IsSampledApproxSolutionOn.mono_eps {A : E → Set E} {f : ℝ → E} {T ε ε' : ℝ} {u₀ : E}
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (h : IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc) (hε : ε ≤ ε') :
    IsSampledApproxSolutionOn A f T ε' u₀ t f_disc u_disc :=
  ⟨h.1.mono_eps hε, h.2⟩

/-- A function `u : ℝ → E` is a **mild solution** of `u' + A u ∋ f` on `[0, T]` with initial
value `u₀` (in the sense of Bénilan–Crandall–Pazy) if `u` is continuous on `[0, T]`, `u 0 = u₀`,
and for every `ε > 0` there is an `IsIntervalEpsDiscretization` and an implicit Euler chain
starting within `< ε` of `u₀` whose piecewise-constant approximation approximates `u` uniformly
within `< ε` on `[t 0, t (Fin.last n)]`. -/
def IsMildSolutionOn (A : E → Set E) (f : ℝ → E) (T : ℝ) (u₀ : E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E),
        IsIntervalEpsDiscretization f T ε t f_disc ∧ ‖u_disc 0 - u₀‖ < ε ∧
          IsImplicitEulerChain A f_disc t u_disc ∧
          ∀ r ∈ Set.Icc (t 0) (t (Fin.last n)), ‖u r - piecewiseConstApprox t u_disc r‖ < ε

/-- Defining characterization of `IsMildSolutionOn`. -/
theorem isMildSolutionOn_def {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsMildSolutionOn A f T u₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E),
            IsIntervalEpsDiscretization f T ε t f_disc ∧ ‖u_disc 0 - u₀‖ < ε ∧
              IsImplicitEulerChain A f_disc t u_disc ∧
              ∀ r ∈ Set.Icc (t 0) (t (Fin.last n)),
                ‖u r - piecewiseConstApprox t u_disc r‖ < ε :=
  Iff.rfl

/-- Unfolding equivalence for `IsMildSolutionOn`. -/
@[simp, grind =]
theorem isMildSolutionOn_iff {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsMildSolutionOn A f T u₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E),
            IsIntervalEpsDiscretization f T ε t f_disc ∧ ‖u_disc 0 - u₀‖ < ε ∧
              IsImplicitEulerChain A f_disc t u_disc ∧
              ∀ r ∈ Set.Icc (t 0) (t (Fin.last n)),
                ‖u r - piecewiseConstApprox t u_disc r‖ < ε :=
  Iff.rfl

/-- Continuity on `Set.Icc 0 T` for any mild solution. -/
theorem IsMildSolutionOn.continuousOn {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) : ContinuousOn u (Set.Icc 0 T) := hu.1

/-- Initial condition `u 0 = u₀` for any mild solution. -/
theorem IsMildSolutionOn.initial {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) : u 0 = u₀ := hu.2.1

/-- Extracts an $\varepsilon$-discretization and implicit Euler chain approximating `u`. -/
theorem IsMildSolutionOn.approx {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E),
      IsIntervalEpsDiscretization f T ε t f_disc ∧ ‖u_disc 0 - u₀‖ < ε ∧
        IsImplicitEulerChain A f_disc t u_disc ∧
        ∀ r ∈ Set.Icc (t 0) (t (Fin.last n)), ‖u r - piecewiseConstApprox t u_disc r‖ < ε :=
  hu.2.2 hε

/-- Congruence of `IsMildSolutionOn` for functions agreeing on `Set.Icc 0 T` when `0 ≤ T`. -/
theorem IsMildSolutionOn.congr_eqOn {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : E} {u v : ℝ → E} (hu : IsMildSolutionOn A f T u₀ u)
    (huv : Set.EqOn u v (Set.Icc 0 T)) :
    IsMildSolutionOn A f T u₀ v := by
  refine ⟨hu.1.congr huv.symm, by rw [← huv ⟨le_rfl, hT⟩, hu.2.1], fun ε hε ↦ ?_⟩
  obtain ⟨n, t, f_disc, u_disc, hdisc, h0, hchain, happrox⟩ := hu.2.2 hε
  refine ⟨n, t, f_disc, u_disc, hdisc, h0, hchain, fun r hr ↦ ?_⟩
  have hr_Icc : r ∈ Set.Icc 0 T :=
    ⟨(hdisc.mem_Icc 0).1.trans hr.1, hr.2.trans (hdisc.mem_Icc (Fin.last n)).2⟩
  rw [← huv hr_Icc]
  exact happrox r hr

/-- A function `u : ℝ → E` is a **sampled mild solution** of `u' + A u ∋ f` on `[0, T]` with
initial value `u₀` if `u` is continuous on `[0, T]`, `u 0 = u₀`, and for every `ε > 0` there
exists a sampled $\varepsilon$-approximate solution starting at `u₀` whose piecewise-constant
approximation approximates `u` uniformly within `< ε` on `[0, t (Fin.last n)]`. -/
def IsSampledMildSolutionOn (A : E → Set E) (f : ℝ → E) (T : ℝ) (u₀ : E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E),
        IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc ∧
          ∀ r ∈ Set.Icc 0 (t (Fin.last n)), ‖u r - piecewiseConstApprox t u_disc r‖ < ε

/-- Defining characterization of `IsSampledMildSolutionOn`. -/
theorem isSampledMildSolutionOn_def {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsSampledMildSolutionOn A f T u₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E),
            IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc ∧
              ∀ r ∈ Set.Icc 0 (t (Fin.last n)), ‖u r - piecewiseConstApprox t u_disc r‖ < ε :=
  Iff.rfl

/-- Unfolding equivalence for `IsSampledMildSolutionOn`. -/
@[simp, grind =]
theorem isSampledMildSolutionOn_iff {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsSampledMildSolutionOn A f T u₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) (u_disc : Fin (n + 1) → E),
            IsSampledApproxSolutionOn A f T ε u₀ t f_disc u_disc ∧
              ∀ r ∈ Set.Icc 0 (t (Fin.last n)), ‖u r - piecewiseConstApprox t u_disc r‖ < ε :=
  Iff.rfl

/-- Continuity on `Set.Icc 0 T` for any sampled mild solution. -/
theorem IsSampledMildSolutionOn.continuousOn {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsSampledMildSolutionOn A f T u₀ u) : ContinuousOn u (Set.Icc 0 T) := hu.1

/-- Initial condition `u 0 = u₀` for any sampled mild solution. -/
theorem IsSampledMildSolutionOn.initial {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsSampledMildSolutionOn A f T u₀ u) : u 0 = u₀ := hu.2.1

/-- Every `IsSampledMildSolutionOn` is an `IsMildSolutionOn`. -/
theorem IsSampledMildSolutionOn.isMildSolutionOn {A : E → Set E} {f : ℝ → E} {T : ℝ} {u₀ : E}
    {u : ℝ → E} (hu : IsSampledMildSolutionOn A f T u₀ u) :
    IsMildSolutionOn A f T u₀ u := by
  refine ⟨hu.1, hu.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨n, t, f_disc, u_disc, hsol, happrox⟩ := hu.2.2 hε
  have hdisc := hsol.isSampledEpsDiscretization.isEpsDiscretization
  rw [isEpsDiscretization_iff, isPartition_iff] at hdisc
  refine ⟨n, t, f_disc, u_disc,
    hsol.isSampledEpsDiscretization.isEpsDiscretization.isIntervalEpsDiscretization hε.le,
    by simpa [hsol.initial], hsol.chain, fun r hr ↦ happrox r (by simpa [hdisc.1.1] using hr)⟩

/-- Congruence of `IsSampledMildSolutionOn` for functions agreeing on `Set.Icc 0 T`
when `0 ≤ T`. -/
theorem IsSampledMildSolutionOn.congr_eqOn {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : E} {u v : ℝ → E} (hu : IsSampledMildSolutionOn A f T u₀ u)
    (huv : Set.EqOn u v (Set.Icc 0 T)) :
    IsSampledMildSolutionOn A f T u₀ v := by
  refine ⟨hu.1.congr huv.symm, by rw [← huv ⟨le_rfl, hT⟩, hu.2.1], fun ε hε ↦ ?_⟩
  obtain ⟨n, t, f_disc, u_disc, hsol, happrox⟩ := hu.2.2 hε
  have hdisc := hsol.isSampledEpsDiscretization.isEpsDiscretization
  rw [isEpsDiscretization_iff, isPartition_iff] at hdisc
  refine ⟨n, t, f_disc, u_disc, hsol, fun r hr ↦ ?_⟩
  have hr_Icc : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans hdisc.1.2.2⟩
  rw [← huv hr_Icc]
  exact happrox r hr

/-- A function `u : ℝ → E` is a **global mild solution** on `[0, ∞)` if its restriction to every
compact interval `[0, a]` (`a > 0`) is a mild solution on `[0, a]`. -/
def IsGlobalMildSolution (A : E → Set E) (f : ℝ → E) (u₀ : E) (u : ℝ → E) : Prop :=
  ∀ ⦃a : ℝ⦄, 0 < a → IsMildSolutionOn A f a u₀ u

/-- Defining characterization of `IsGlobalMildSolution`. -/
theorem isGlobalMildSolution_def {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalMildSolution A f u₀ u ↔ ∀ ⦃a : ℝ⦄, 0 < a → IsMildSolutionOn A f a u₀ u := Iff.rfl

/-- Unfolding equivalence for `IsGlobalMildSolution`. -/
@[simp, grind =]
theorem isGlobalMildSolution_iff {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalMildSolution A f u₀ u ↔ ∀ ⦃a : ℝ⦄, 0 < a → IsMildSolutionOn A f a u₀ u := Iff.rfl

/-- A function `u : ℝ → E` is a **global sampled mild solution** on `[0, ∞)` if its restriction
to every compact interval `[0, a]` (`a > 0`) is a sampled mild solution on `[0, a]`. -/
def IsGlobalSampledMildSolution (A : E → Set E) (f : ℝ → E) (u₀ : E) (u : ℝ → E) : Prop :=
  ∀ ⦃a : ℝ⦄, 0 < a → IsSampledMildSolutionOn A f a u₀ u

/-- Defining characterization of `IsGlobalSampledMildSolution`. -/
theorem isGlobalSampledMildSolution_def {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalSampledMildSolution A f u₀ u ↔
      ∀ ⦃a : ℝ⦄, 0 < a → IsSampledMildSolutionOn A f a u₀ u := Iff.rfl

/-- Unfolding equivalence for `IsGlobalSampledMildSolution`. -/
@[simp, grind =]
theorem isGlobalSampledMildSolution_iff {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E} :
    IsGlobalSampledMildSolution A f u₀ u ↔
      ∀ ⦃a : ℝ⦄, 0 < a → IsSampledMildSolutionOn A f a u₀ u := Iff.rfl

/-- Every global sampled mild solution is a global mild solution. -/
theorem IsGlobalSampledMildSolution.isGlobalMildSolution {A : E → Set E} {f : ℝ → E} {u₀ : E}
    {u : ℝ → E} (hu : IsGlobalSampledMildSolution A f u₀ u) :
    IsGlobalMildSolution A f u₀ u :=
  fun _ ha ↦ (hu ha).isMildSolutionOn

/-- Continuity of a global mild solution on `Set.Ici 0`. -/
theorem IsGlobalMildSolution.continuousOn {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E}
    (hu : IsGlobalMildSolution A f u₀ u) : ContinuousOn u (Set.Ici 0) := by
  intro r hr
  have hr_mem : r ∈ Set.Icc 0 (r + 1) := ⟨hr, by linarith⟩
  have hcont := (hu (by linarith [show 0 ≤ r from hr] : 0 < r + 1)).continuousOn
  have hwithin : ContinuousWithinAt u (Set.Ici 0 ∩ Set.Ioo (-1) (r + 1)) r :=
    (hcont r hr_mem).mono fun s hs ↦ ⟨hs.1, hs.2.2.le⟩
  have hnhds : Set.Ioo (-1) (r + 1) ∈ nhds r :=
    Ioo_mem_nhds (by linarith [show 0 ≤ r from hr]) (by linarith)
  exact (continuousWithinAt_inter' (nhdsWithin_le_nhds hnhds)).mp hwithin

/-- Initial value `u 0 = u₀` of a global mild solution. -/
theorem IsGlobalMildSolution.initial {A : E → Set E} {f : ℝ → E} {u₀ : E} {u : ℝ → E}
    (hu : IsGlobalMildSolution A f u₀ u) : u 0 = u₀ :=
  (hu zero_lt_one).initial

/-- Congruence of `IsGlobalMildSolution` on `Set.Ici 0`. -/
theorem IsGlobalMildSolution.congr_eqOn {A : E → Set E} {f : ℝ → E} {u₀ : E} {u v : ℝ → E}
    (hu : IsGlobalMildSolution A f u₀ u) (huv : Set.EqOn u v (Set.Ici 0)) :
    IsGlobalMildSolution A f u₀ v :=
  fun _ ha ↦ (hu ha).congr_eqOn ha.le (huv.mono fun _ hx ↦ hx.1)

/-- Congruence of `IsGlobalSampledMildSolution` on `Set.Ici 0`. -/
theorem IsGlobalSampledMildSolution.congr_eqOn {A : E → Set E} {f : ℝ → E} {u₀ : E} {u v : ℝ → E}
    (hu : IsGlobalSampledMildSolution A f u₀ u) (huv : Set.EqOn u v (Set.Ici 0)) :
    IsGlobalSampledMildSolution A f u₀ v :=
  fun _ ha ↦ (hu ha).congr_eqOn ha.le (huv.mono fun _ hx ↦ hx.1)

end SolutionDefs

/-! ### Partition node lookup, subinterval restriction, and domain closure -/

section NodeHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma mem_Ioc_subinterval {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {r : ℝ} (hr : r ∈ Set.Ioc (t 0) (t (Fin.last n))) :
    ∃ i : Fin n, r ∈ Set.Ioc (t i.castSucc) (t i.succ) := by
  induction n with
  | zero => simp only [Fin.last_zero] at hr; linarith [hr.1, hr.2]
  | succ n ih =>
    rcases le_or_gt r (t (Fin.last n).castSucc) with hle | hlt
    · obtain ⟨i, hi⟩ := ih (fun j k hjk ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hjk))
        ⟨by simpa using hr.1, hle⟩
      exact ⟨i.castSucc, by simpa [Fin.castSucc_succ] using hi⟩
    · exact ⟨Fin.last n, hlt, by simpa [Fin.succ_last] using hr.2⟩

/-- Node lookup for `piecewiseConstApprox`: for any `r ∈ [t 0, t (Fin.last n)]` there is an index
`k : Fin (n + 1)` with `piecewiseConstApprox t u_disc r = u_disc k`, `r ≤ t k`, and
`t k - r ≤ ε`, recording either `k = 0 ∧ r = t 0` or `k = i.succ` with
`r ∈ Set.Ioc (t i.castSucc) (t i.succ)`. -/
theorem exists_node_of_mem_Icc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {ε : ℝ} (hε : 0 ≤ ε) (ht_step : ∀ i : Fin n, stepSize t i ≤ ε)
    (u_disc : Fin (n + 1) → E) {r : ℝ} (hr : r ∈ Set.Icc (t 0) (t (Fin.last n))) :
    ∃ k : Fin (n + 1),
      piecewiseConstApprox t u_disc r = u_disc k ∧ r ≤ t k ∧ t k - r ≤ ε ∧
      ((k = 0 ∧ r = t 0) ∨ ∃ i : Fin n, k = i.succ ∧ r ∈ Set.Ioc (t i.castSucc) (t i.succ)) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · exact ⟨0, piecewiseConstApprox_zero t u_disc, le_rfl, by simpa using hε, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨i, hi⟩ := mem_Ioc_subinterval ht ⟨hgt, hr.2⟩
    refine ⟨i.succ, piecewiseConstApprox_of_mem_Ioc ht u_disc hi, hi.2, ?_, .inr ⟨i, rfl, hi⟩⟩
    have h1 : t i.succ - r ≤ stepSize t i := by rw [stepSize_apply]; linarith [hi.1]
    exact h1.trans (ht_step i)

private lemma node_le_of_le {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂) {k₁ k₂ : Fin (n + 1)}
    (hk₁ : (k₁ = 0 ∧ r₁ = t 0) ∨
      ∃ i : Fin n, k₁ = i.succ ∧ r₁ ∈ Set.Ioc (t i.castSucc) (t i.succ))
    (hr₂ : r₂ ≤ t k₂) : k₁ ≤ k₂ := by
  rcases hk₁ with ⟨rfl, _⟩ | ⟨i, rfl, hi⟩
  · exact Fin.zero_le k₂
  · by_contra hlt
    have hk2_le : k₂ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (by
      have hnot := Fin.not_le.mp hlt
      simp only [Fin.lt_def, Fin.val_succ] at hnot
      simp only [Fin.val_castSucc]; omega)
    have h1 : t k₂ ≤ t i.castSucc := ht.monotone hk2_le
    linarith [hi.1, hr₁₂, hr₂]

end NodeHelpers

section IntervalAndKobayashi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_dom_of_mem_Ioc {A : E → Set E} {n : ℕ} {f_disc : Fin n → E}
    {t : Fin (n + 1) → ℝ} (ht : StrictMono t) {u_disc : Fin (n + 1) → E}
    (hu : IsImplicitEulerChain A f_disc t u_disc)
    {r : ℝ} (hr : r ∈ Set.Ioc (t 0) (t (Fin.last n))) :
    piecewiseConstApprox t u_disc r ∈ dom A := by
  obtain ⟨i, hi⟩ := mem_Ioc_subinterval ht hr
  rw [piecewiseConstApprox_of_mem_Ioc ht u_disc hi]
  exact hu.mem_dom i

private lemma truncate_interval_discretization {A : E → Set E} {f : ℝ → E} (a : ℝ) {b ε : ℝ}
    (hab : a ≤ b) {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    {u_disc : Fin (n + 1) → E} (hdisc : IsIntervalEpsDiscretization f b ε t f_disc)
    (ht0 : t 0 ≤ a) (hchain : IsImplicitEulerChain A f_disc t u_disc) :
    ∃ (m : ℕ) (hm : m ≤ n),
      let s : Fin (m + 1) → ℝ := fun j ↦ t ⟨j.val, by omega⟩
      let g_disc : Fin m → E := fun l ↦ f_disc ⟨l.val, by omega⟩
      let v_disc : Fin (m + 1) → E := fun j ↦ u_disc ⟨j.val, by omega⟩
      IsIntervalEpsDiscretization f a ε s g_disc ∧
      v_disc 0 = u_disc 0 ∧ s 0 = t 0 ∧
      s (Fin.last m) ≤ t (Fin.last n) ∧
      IsImplicitEulerChain A g_disc s v_disc ∧
      (∀ r ∈ Set.Icc (s 0) (s (Fin.last m)),
        piecewiseConstApprox s v_disc r = piecewiseConstApprox t u_disc r) := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k : Fin (n + 1) ↦ t k ≤ a)
  have h0S : (0 : Fin (n + 1)) ∈ S := by simp [S, ht0]
  let K : Fin (n + 1) := S.max' ⟨0, h0S⟩
  have hK_mem : K ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hKt : t K ≤ a := (Finset.mem_filter.mp hK_mem).2
  let m : ℕ := K.val
  have hm : m ≤ n := Nat.le_of_lt_succ K.isLt
  refine ⟨m, hm, ?_⟩
  intro s g_disc v_disc
  have hs0 : s 0 = t 0 := rfl
  have hs_last : s (Fin.last m) = t K := congrArg t (Fin.ext rfl)
  have hs_strict : StrictMono s := fun i j hij ↦ hdisc.strictMono (by exact hij)
  have hstep_eq : ∀ l : Fin m, stepSize s l = stepSize t ⟨l.val, by omega⟩ := fun l ↦ by
    simp only [stepSize_apply, s, Fin.val_succ, Fin.val_castSucc]; rfl
  have hgap : a - s (Fin.last m) ≤ ε := by
    rw [hs_last]
    rcases lt_or_ge K.val n with hlt | hge
    · let K1 : Fin (n + 1) := ⟨K.val + 1, by omega⟩
      have hK1_gt : K < K1 := by simp [K1, Fin.lt_def]
      have hK1_not : K1 ∉ S := fun hmem ↦ (Finset.le_max' S K1 hmem).not_gt hK1_gt
      have hK1_gt_a : a < t K1 := by
        by_contra hle; exact hK1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
      let p : Fin n := ⟨K.val, hlt⟩
      have h1 : t K1 - t K = stepSize t p := by
        have hp_cast : p.castSucc = K := Fin.ext rfl
        have hp_succ : p.succ = K1 := Fin.ext rfl
        rw [← hp_cast, ← hp_succ, stepSize_apply]
      linarith [hdisc.stepSize_le p]
    · have hK_eq : K = Fin.last n := Fin.ext (le_antisymm (Nat.le_of_lt_succ K.isLt) hge)
      rw [hK_eq]; linarith [hdisc.gap_le, hab]
  have hsum_int : (∑ l : Fin m, ∫ r in s l.castSucc..s l.succ, ‖f r - g_disc l‖) ≤ ε := by
    let emb : Fin m ↪ Fin n := ⟨fun l ↦ ⟨l.val, by omega⟩, fun i j h ↦ by
      ext; exact Fin.mk.inj h⟩
    have h_eq : (∑ l : Fin m, ∫ r in s l.castSucc..s l.succ, ‖f r - g_disc l‖) =
        ∑ l : Fin m, ∫ r in t (emb l).castSucc..t (emb l).succ, ‖f r - f_disc (emb l)‖ :=
      Finset.sum_congr rfl fun l _ ↦ by
        simp only [s, g_disc, emb, Fin.val_castSucc, Fin.val_succ]; rfl
    rw [h_eq, ← Finset.sum_map Finset.univ emb
      (fun i ↦ ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖)]
    refine (Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_).trans hdisc.integral_err_le
    exact intervalIntegral.integral_nonneg (hdisc.strictMono (Fin.castSucc_lt_succ (i := i))).le
      fun _ _ ↦ norm_nonneg _
  rw [isIntervalEpsDiscretization_iff]
  refine ⟨⟨hs0 ▸ hdisc.1, hs0 ▸ hdisc.first_le, hs_strict, hs_last ▸ hKt,
      fun l ↦ hstep_eq l ▸ hdisc.stepSize_le ⟨l.val, by omega⟩, hgap, hsum_int⟩,
    rfl, rfl, hs_last.symm ▸ hdisc.strictMono.monotone (Fin.le_last K), ?_, ?_⟩
  · rw [isImplicitEulerChain_iff]
    intro l
    have hcl := hchain
    rw [isImplicitEulerChain_iff] at hcl
    obtain ⟨v, hv, hst⟩ := hcl ⟨l.val, by omega⟩
    have hsucc : v_disc l.succ = u_disc (⟨l.val, by omega⟩ : Fin n).succ := rfl
    have hcast : v_disc l.castSucc = u_disc (⟨l.val, by omega⟩ : Fin n).castSucc := rfl
    have hg : g_disc l = f_disc ⟨l.val, by omega⟩ := rfl
    refine ⟨v, hsucc ▸ hv, ?_⟩
    rw [hsucc, hcast, hg, hstep_eq l]
    exact hst
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · rw [piecewiseConstApprox_zero, hs0, piecewiseConstApprox_zero]; rfl
    · obtain ⟨l, hl⟩ := mem_Ioc_subinterval hs_strict ⟨hgt, hr.2⟩
      rw [piecewiseConstApprox_of_mem_Ioc hs_strict v_disc hl]
      have hl' : r ∈ Set.Ioc (t (⟨l.val, by omega⟩ : Fin n).castSucc)
          (t (⟨l.val, by omega⟩ : Fin n).succ) := hl
      rw [piecewiseConstApprox_of_mem_Ioc hdisc.strictMono u_disc hl']
      rfl

/-- Subinterval restriction of `IsMildSolutionOn`: any mild solution on `[0, b]` restricts to
a mild solution on `[0, a]` whenever `0 < a ≤ b`. -/
theorem IsMildSolutionOn.mono_interval {A : E → Set E} {f : ℝ → E} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn A f b u₀ u) :
    IsMildSolutionOn A f a u₀ u := by
  refine ⟨hu.1.mono (Set.Icc_subset_Icc_right hab), hu.2.1, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (a / 2)
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_a : ε' ≤ a := (min_le_right _ _).trans (by linarith)
  obtain ⟨n, t, f_disc, u_disc, hdisc, hu0, hchain, happrox⟩ := hu.2.2 hε'
  obtain ⟨m, hm, htr⟩ := truncate_interval_discretization a hab hdisc
    (hdisc.first_le.trans hε'_le_a) hchain
  let s : Fin (m + 1) → ℝ := fun j ↦ t ⟨j.val, by omega⟩
  let g_disc : Fin m → E := fun l ↦ f_disc ⟨l.val, by omega⟩
  let v_disc : Fin (m + 1) → E := fun j ↦ u_disc ⟨j.val, by omega⟩
  rcases htr with ⟨hs_disc, hv0, hs0, hs_le_t, hv_chain, hpca⟩
  refine ⟨m, s, g_disc, v_disc, hs_disc.mono_eps hε'_le_ε, ?_, hv_chain, fun r hr ↦ ?_⟩
  · change ‖u_disc 0 - u₀‖ < ε
    exact hu0.trans_le hε'_le_ε
  · rw [hpca r hr]
    exact (happrox r ⟨hs0 ▸ hr.1, hr.2.trans hs_le_t⟩).trans_le hε'_le_ε

/-- Subinterval restriction of `IsSampledMildSolutionOn`: any sampled mild solution on `[0, b]`
restricts to a sampled mild solution on `[0, a]` whenever `0 < a ≤ b`. -/
theorem IsSampledMildSolutionOn.mono_interval {A : E → Set E} {f : ℝ → E} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {u₀ : E} {u : ℝ → E} (hu : IsSampledMildSolutionOn A f b u₀ u) :
    IsSampledMildSolutionOn A f a u₀ u := by
  refine ⟨hu.1.mono (Set.Icc_subset_Icc_right hab), hu.2.1, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (a / 2)
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨n, t, f_disc, u_disc, hsol, happrox⟩ := hu.2.2 hε'
  have hsdisc := hsol.isSampledEpsDiscretization
  rw [isSampledEpsDiscretization_iff, isEpsDiscretization_iff, isPartition_iff] at hsdisc
  have hdisc := hsol.isSampledEpsDiscretization.isEpsDiscretization.isIntervalEpsDiscretization
    hε'.le
  obtain ⟨m, hm, htr⟩ := truncate_interval_discretization a hab hdisc
    (hsdisc.1.1.1 ▸ ha.le) hsol.chain
  let s : Fin (m + 1) → ℝ := fun j ↦ t ⟨j.val, by omega⟩
  let g_disc : Fin m → E := fun l ↦ f_disc ⟨l.val, by omega⟩
  let v_disc : Fin (m + 1) → E := fun j ↦ u_disc ⟨j.val, by omega⟩
  rcases htr with ⟨hs_disc, hv0, hs0, hs_le_t, hv_chain, hpca⟩
  have hs_eps : IsSampledEpsDiscretization f a ε' s g_disc := by
    rw [isSampledEpsDiscretization_iff, isEpsDiscretization_iff, isPartition_iff]
    exact ⟨⟨⟨hs0.trans hsdisc.1.1.1, hs_disc.strictMono, hs_disc.last_le⟩,
      hs_disc.stepSize_le, hs_disc.gap_le, hs_disc.integral_err_le⟩,
      fun l ↦ hsdisc.2 ⟨l.val, by omega⟩⟩
  have hs_sol : IsSampledApproxSolutionOn A f a ε' u₀ s g_disc v_disc :=
    ⟨hs_eps, hv0.trans hsol.initial, hv_chain⟩
  refine ⟨m, s, g_disc, v_disc, hs_sol.mono_eps hε'_le_ε, fun r hr ↦ ?_⟩
  have hr_s : r ∈ Set.Icc (s 0) (s (Fin.last m)) :=
    ⟨by change t 0 ≤ r; rw [hsdisc.1.1.1]; exact hr.1, hr.2⟩
  rw [hpca r hr_s]
  have hr_t : r ∈ Set.Icc 0 (t (Fin.last n)) := ⟨hr.1, hr_s.2.trans hs_le_t⟩
  exact (happrox r hr_t).trans_le hε'_le_ε

/-- Every value `u r` (`r ∈ [0, T]`) of a mild solution lies in `closure (dom A)` when `0 < T`. -/
theorem IsMildSolutionOn.mem_closure_dom {A : E → Set E} {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn A f T u₀ u) :
    ∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A) := by
  have hIoo : ∀ r ∈ Set.Ioo 0 T, u r ∈ closure (dom A) := fun r hr ↦ by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let ε : ℝ := min (δ / 2) (min r (T - r) / 2)
    have hε : 0 < ε := lt_min (by positivity) (by
      have h1 : 0 < r := hr.1
      have h2 : 0 < T - r := sub_pos.mpr hr.2
      positivity)
    obtain ⟨n, t, f_disc, u_disc, hdisc, _, hchain, happrox⟩ := hu.2.2 hε
    have ht0 : t 0 < r := by
      have hlt : ε < r := (min_le_right _ _).trans_lt (by linarith [min_le_left r (T - r), hr.1])
      exact hdisc.first_le.trans_lt hlt
    have htlast : r ≤ t (Fin.last n) := by
      have hlt : ε < T - r := (min_le_right _ _).trans_lt (by
        linarith [min_le_right r (T - r), sub_pos.mpr hr.2])
      linarith [hdisc.gap_le]
    have hdom := mem_dom_of_mem_Ioc hdisc.strictMono hchain ⟨ht0, htlast⟩
    have hε_le : ε ≤ δ := (min_le_left _ _).trans (by linarith)
    have hdist : dist (u r) (piecewiseConstApprox t u_disc r) < δ := by
      rw [dist_eq_norm]
      exact (happrox r ⟨ht0.le, htlast⟩).trans_le hε_le
    exact ⟨piecewiseConstApprox t u_disc r, hdom, hdist⟩
  have hsub : Set.Icc 0 T ⊆ closure (Set.Ioo 0 T) := by rw [closure_Ioo hT.ne]
  intro r hr
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (hsub hr)
  have hlim : Filter.Tendsto (u ∘ seq) atTop (nhds (u r)) :=
    (hu.continuousOn r hr).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hseq_lim (Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hseq_mem k)))
  exact isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ hIoo (seq k) (hseq_mem k))

/-- **Kobayashi integral comparison bound on `[0, T]`**: adapts
`kobayashi_double_index_integral_bound` to arbitrary strictly monotone chains inside `[0, T]`,
replacing local step-interval integrals by global integrals over `Set.Icc 0 T` and bounding time
differences by `T`. -/
theorem kobayashi_Icc_bound {A : E → Set E} (hA : IsAccretive A) {T : ℝ}
    {f g : ℝ → E} (hf : IntegrableOn f (Set.Icc 0 T)) (hg : IntegrableOn g (Set.Icc 0 T))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {n m : ℕ} {t : Fin (n + 1) → ℝ} {s : Fin (m + 1) → ℝ}
    {f_disc : Fin n → E} {g_disc : Fin m → E}
    (ht : StrictMono t) (hs : StrictMono s)
    (ht_Icc : ∀ k : Fin (n + 1), t k ∈ Set.Icc 0 T)
    (hs_Icc : ∀ l : Fin (m + 1), s l ∈ Set.Icc 0 T)
    (ht_step : ∀ k : Fin n, stepSize t k ≤ ε₁)
    (hs_step : ∀ l : Fin m, stepSize s l ≤ ε₂)
    (ht_err : (∑ k : Fin n, ∫ r in t k.castSucc..t k.succ, ‖f r - f_disc k‖) ≤ ε₁)
    (hs_err : (∑ l : Fin m, ∫ r in s l.castSucc..s l.succ, ‖g r - g_disc l‖) ≤ ε₂)
    {u_disc : Fin (n + 1) → E} {v_disc : Fin (m + 1) → E}
    (hu : IsImplicitEulerChain A f_disc t u_disc)
    (hv : IsImplicitEulerChain A g_disc s v_disc)
    {i₀ i : Fin (n + 1)} {j₀ j : Fin (m + 1)} (hi : i₀ ≤ i) (hj : j₀ ≤ j)
    {x w_x : E} (hwx : w_x ∈ A x) {L : ℝ≥0} {M : ℝ} {F G : ℝ → E}
    (hF_lip : LipschitzWith L F) (hG_lip : LipschitzWith L G)
    (hF_bd : ∀ r : ℝ, ‖F r‖ ≤ M) (hG_bd : ∀ r : ℝ, ‖G r‖ ≤ M) :
    ‖u_disc i - v_disc j‖ ≤
      ‖u_disc i₀ - v_disc j₀‖ + 2 * ‖u_disc i₀ - x‖ + ε₁ + ε₂ +
      2 * (∫ r in Set.Icc 0 T, ‖f r - F r‖) +
      2 * (∫ r in Set.Icc 0 T, ‖g r - G r‖) +
      (∫ r in t i₀..t i, ‖f r - g r‖) +
      (L : ℝ) * |t i₀ - s j₀| * T +
      3 * (L : ℝ) * ε₁ * T + (L : ℝ) * ε₂ * T +
      (M + M + ‖w_x‖ + (L : ℝ) * (2 * T)) *
        Real.sqrt (((t i - t i₀) - (s j - s j₀)) ^ 2 + ε₁ * T + ε₂ * T) := by
  have hT0 : 0 ≤ T := (ht_Icc 0).1.trans (ht_Icc 0).2
  have hti₀_le : t i₀ ≤ t i := ht.monotone hi
  have hsj₀_le : s j₀ ≤ s j := hs.monotone hj
  have ht_sub : Set.uIcc (t i₀) (t i) ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le hti₀_le]; exact Set.Icc_subset_Icc (ht_Icc i₀).1 (ht_Icc i).2
  have hs_sub : Set.uIcc (s j₀) (s j) ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le hsj₀_le]; exact Set.Icc_subset_Icc (hs_Icc j₀).1 (hs_Icc j).2
  have ht_int_le : t i - t i₀ ≤ T := by linarith [(ht_Icc i₀).1, (ht_Icc i).2]
  have hs_int_le : s j - s j₀ ≤ T := by linarith [(hs_Icc j₀).1, (hs_Icc j).2]
  have ht_int_nonneg : 0 ≤ t i - t i₀ := sub_nonneg.mpr hti₀_le
  have hs_int_nonneg : 0 ≤ s j - s j₀ := sub_nonneg.mpr hsj₀_le
  have h_ii_f : IntervalIntegrable f volume (t i₀) (t i) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hti₀_le).mpr
      (hf.mono_set (Set.uIcc_of_le hti₀_le ▸ ht_sub))
  have h_ii_gt : IntervalIntegrable g volume (t i₀) (t i) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hti₀_le).mpr
      (hg.mono_set (Set.uIcc_of_le hti₀_le ▸ ht_sub))
  have h_ii_gs : IntervalIntegrable g volume (s j₀) (s j) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsj₀_le).mpr
      (hg.mono_set (Set.uIcc_of_le hsj₀_le ▸ hs_sub))
  have hmain := kobayashi_double_index_integral_bound hA ht hs ht_step hs_step ht_err hs_err hu hv
    hi hj h_ii_f h_ii_gt h_ii_gs hwx hF_lip hG_lip hF_bd hG_bd
  have h_fF_Icc : IntegrableOn (fun r ↦ ‖f r - F r‖) (Set.Icc 0 T) :=
    (hf.sub hF_lip.continuous.continuousOn.integrableOn_Icc).norm
  have h_gG_Icc : IntegrableOn (fun r ↦ ‖g r - G r‖) (Set.Icc 0 T) :=
    (hg.sub hG_lip.continuous.continuousOn.integrableOn_Icc).norm
  have hsub_mono : ∀ {a b : ℝ} {φ : ℝ → ℝ}, a ≤ b → Set.Icc a b ⊆ Set.Icc 0 T →
      IntegrableOn φ (Set.Icc 0 T) → (∀ r, 0 ≤ φ r) →
      ∫ r in a..b, φ r ≤ ∫ r in Set.Icc 0 T, φ r := fun hab hsub hφ hnn ↦ by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hφ (ae_of_all _ hnn) (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)
  have hfF_le := hsub_mono hti₀_le (Set.uIcc_of_le hti₀_le ▸ ht_sub) h_fF_Icc fun _ ↦ norm_nonneg _
  have hgGs_le := hsub_mono hsj₀_le (Set.uIcc_of_le hsj₀_le ▸ hs_sub) h_gG_Icc fun _ ↦ norm_nonneg _
  have hgGt_le := hsub_mono hti₀_le (Set.uIcc_of_le hti₀_le ▸ ht_sub) h_gG_Icc fun _ ↦ norm_nonneg _
  have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0)
  have hL_nonneg : (0 : ℝ) ≤ L := L.coe_nonneg
  have hL1 : (L : ℝ) * |t i₀ - s j₀| * (t i - t i₀) ≤ (L : ℝ) * |t i₀ - s j₀| * T :=
    mul_le_mul_of_nonneg_left ht_int_le (mul_nonneg hL_nonneg (abs_nonneg _))
  have hL2 : 3 * (L : ℝ) * ε₁ * (t i - t i₀) ≤ 3 * (L : ℝ) * ε₁ * T :=
    mul_le_mul_of_nonneg_left ht_int_le (by positivity)
  have hL3 : (L : ℝ) * ε₂ * (s j - s j₀) ≤ (L : ℝ) * ε₂ * T :=
    mul_le_mul_of_nonneg_left hs_int_le (by positivity)
  have hcoef : M + M + ‖w_x‖ + (L : ℝ) * ((t i - t i₀) + (s j - s j₀)) ≤
      M + M + ‖w_x‖ + (L : ℝ) * (2 * T) := by gcongr; linarith
  have hcoef_nonneg : 0 ≤ M + M + ‖w_x‖ + (L : ℝ) * (2 * T) := by positivity
  have hsqrt :
      Real.sqrt (((t i - t i₀) - (s j - s j₀)) ^ 2 + ε₁ * (t i - t i₀) + ε₂ * (s j - s j₀)) ≤
        Real.sqrt (((t i - t i₀) - (s j - s j₀)) ^ 2 + ε₁ * T + ε₂ * T) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hprod := mul_le_mul hcoef hsqrt (Real.sqrt_nonneg _) hcoef_nonneg
  linarith

end IntervalAndKobayashi

/-! ### Bénilan integral contraction, uniqueness, and uniform approximation -/

section ContractionUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mul_sqrt_le_of_mul_le_sq {K R ε C₂ η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hprod : K ^ 2 * R ≤ ε * C₂) (hC₂ : 0 ≤ C₂) (hε : ε ≤ η ^ 2 / (C₂ + 1)) :
    K * Real.sqrt R ≤ η := by
  have hC₂_pos : 0 < C₂ + 1 := by linarith
  have hεC : ε * C₂ ≤ η ^ 2 := calc
    ε * C₂ ≤ (η ^ 2 / (C₂ + 1)) * C₂ := mul_le_mul_of_nonneg_right hε hC₂
    _ = η ^ 2 * (C₂ / (C₂ + 1)) := by ring
    _ ≤ η ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hC₂_pos).mpr (by linarith)) (sq_nonneg _)
    _ = η ^ 2 := by ring
  have hsq : K * Real.sqrt R = Real.sqrt (K ^ 2 * R) := by
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
  rw [hsq]
  exact (Real.sqrt_le_sqrt (hprod.trans hεC)).trans_eq (Real.sqrt_sq hη)

private lemma mul_div_bound {D ε η : ℝ} (hD : 0 < D) (hε : ε ≤ η / D) : D * ε ≤ η :=
  (mul_le_mul_of_nonneg_left hε hD.le).trans_eq (mul_div_cancel₀ _ hD.ne')

private lemma integral_contraction_interior {A : E → Set E} (hA : IsAccretive A)
    {f g : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) (hg : IntegrableOn g (Set.Icc 0 T))
    {u₀ v₀ : E} {u v : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) (hv : IsMildSolutionOn A g T v₀ v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < T) :
    ‖u r₂ - v r₂‖ ≤ ‖u r₁ - v r₁‖ + ∫ τ in r₁..r₂, ‖f τ - g τ‖ := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hr₁_Icc : r₁ ∈ Set.Icc 0 T := ⟨hr₁.le, (hr₁₂.trans hr₂).le⟩
  have hr₂_Icc : r₂ ∈ Set.Icc 0 T := ⟨(hr₁.trans hr₁₂).le, hr₂.le⟩
  obtain ⟨x, hx_dom, hux⟩ := Metric.mem_closure_iff.mp (hu.mem_closure_dom hT r₁ hr₁_Icc)
    (η / 8) (by positivity)
  obtain ⟨w_x, hwx⟩ := hx_dom
  obtain ⟨L₁, M₁, F, hF_lip, hF_bd, hF_int⟩ :=
    exists_lipschitzWith_integral_sub_le hT.le hf (by positivity : 0 < η / 16)
  obtain ⟨L₂, M₂, G, hG_lip, hG_bd, hG_int⟩ :=
    exists_lipschitzWith_integral_sub_le hT.le hg (by positivity : 0 < η / 16)
  let L : ℝ≥0 := max L₁ L₂
  let M : ℝ := max M₁ M₂
  have hF_lip' : LipschitzWith L F := hF_lip.weaken (le_max_left L₁ L₂)
  have hG_lip' : LipschitzWith L G := hG_lip.weaken (le_max_right L₁ L₂)
  have hF_bd' : ∀ r : ℝ, ‖F r‖ ≤ M := fun r ↦ (hF_bd r).trans (le_max_left _ _)
  have hG_bd' : ∀ r : ℝ, ‖G r‖ ≤ M := fun r ↦ (hG_bd r).trans (le_max_right _ _)
  let P : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, ‖f τ - g τ‖
  have hfg_int : IntegrableOn (fun τ ↦ ‖f τ - g τ‖) (Set.Ioo 0 T) :=
    IntegrableOn.mono_set (hf.sub hg).norm Set.Ioo_subset_Icc_self
  have hfg_ii : IntervalIntegrable (fun τ ↦ ‖f τ - g τ‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hf.sub hg).norm
  have hP_cont : ContinuousOn P (Set.Icc 0 T) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hfg_int
      ⟨le_rfl, hT.le⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hP_cont r₁ hr₁_Icc (η / 8) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hP_cont r₂ hr₂_Icc (η / 8) (by positivity)
  let K : ℝ := M + M + ‖w_x‖ + (L : ℝ) * (2 * T)
  have hK_nonneg : 0 ≤ K := by
    have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd' 0); positivity
  let D : ℝ := 8 + 5 * (L : ℝ) * T
  have hD_pos : 0 < D := by positivity
  let C₂ : ℝ := K ^ 2 * (4 + 2 * T)
  let bound₁ : ℝ := min (min r₁ (T - r₂) / 2) (min (δ₁ / 2) (δ₂ / 2))
  let bound₂ : ℝ := min 1 (min ((η / 8) / D) ((η / 8) ^ 2 / (C₂ + 1)))
  let ε : ℝ := min bound₁ bound₂
  have hε_pos : 0 < ε := by
    have hT2 : 0 < T - r₂ := sub_pos.mpr hr₂
    have hb₁ : 0 < bound₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hb₂ : 0 < bound₂ := lt_min zero_lt_one (lt_min (div_pos (by positivity) hD_pos)
      (div_pos (by positivity) (by positivity)))
    exact lt_min hb₁ hb₂
  have hε_b1 : ε ≤ bound₁ := min_le_left _ _
  have hε_b2 : ε ≤ bound₂ := min_le_right _ _
  have hε_le_one : ε ≤ 1 := hε_b2.trans (min_le_left _ _)
  have hε_lt_r1 : ε < r₁ := by
    have h1 := hε_b1.trans (min_le_left _ _); linarith [min_le_left r₁ (T - r₂), hr₁]
  have hε_lt_Tr2 : ε < T - r₂ := by
    have h1 := hε_b1.trans (min_le_left _ _); linarith [min_le_right r₁ (T - r₂), sub_pos.mpr hr₂]
  have hε_lt_δ1 : ε < δ₁ :=
    (hε_b1.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ₁_pos)
  have hε_lt_δ2 : ε < δ₂ :=
    (hε_b1.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ₂_pos)
  obtain ⟨n, t, f_disc, u_disc, ht, _, hu_chain, hu_app⟩ := hu.approx hε_pos
  obtain ⟨m, s, g_disc, v_disc, hs, _, hv_chain, hv_app⟩ := hv.approx hε_pos
  have hr₁_t : r₁ ∈ Set.Icc (t 0) (t (Fin.last n)) :=
    ⟨ht.first_le.trans hε_lt_r1.le, by linarith [ht.gap_le, hε_lt_Tr2, hr₁₂]⟩
  have hr₂_t : r₂ ∈ Set.Icc (t 0) (t (Fin.last n)) :=
    ⟨(ht.first_le.trans hε_lt_r1.le).trans hr₁₂.le, by linarith [ht.gap_le, hε_lt_Tr2]⟩
  have hr₁_s : r₁ ∈ Set.Icc (s 0) (s (Fin.last m)) :=
    ⟨hs.first_le.trans hε_lt_r1.le, by linarith [hs.gap_le, hε_lt_Tr2, hr₁₂]⟩
  have hr₂_s : r₂ ∈ Set.Icc (s 0) (s (Fin.last m)) :=
    ⟨(hs.first_le.trans hε_lt_r1.le).trans hr₁₂.le, by linarith [hs.gap_le, hε_lt_Tr2]⟩
  obtain ⟨i₀, hi₀_app, hi₀_le, hi₀_eps, hi₀_spec⟩ :=
    exists_node_of_mem_Icc ht.strictMono hε_pos.le ht.stepSize_le u_disc hr₁_t
  obtain ⟨i, hi_app, hi_le, hi_eps, _⟩ :=
    exists_node_of_mem_Icc ht.strictMono hε_pos.le ht.stepSize_le u_disc hr₂_t
  obtain ⟨j₀, hj₀_app, hj₀_le, hj₀_eps, hj₀_spec⟩ :=
    exists_node_of_mem_Icc hs.strictMono hε_pos.le hs.stepSize_le v_disc hr₁_s
  obtain ⟨j, hj_app, hj_le, hj_eps, _⟩ :=
    exists_node_of_mem_Icc hs.strictMono hε_pos.le hs.stepSize_le v_disc hr₂_s
  have hi : i₀ ≤ i := node_le_of_le ht.strictMono hr₁₂.le hi₀_spec hi_le
  have hj : j₀ ≤ j := node_le_of_le hs.strictMono hr₁₂.le hj₀_spec hj_le
  have hkob := kobayashi_Icc_bound hA hf hg hε_pos.le hε_pos.le ht.strictMono hs.strictMono
    ht.mem_Icc hs.mem_Icc ht.stepSize_le hs.stepSize_le ht.integral_err_le hs.integral_err_le
    hu_chain hv_chain hi hj hwx hF_lip' hG_lip' hF_bd' hG_bd'
  have hui₀ : ‖u r₁ - u_disc i₀‖ < ε := hi₀_app ▸ hu_app r₁ hr₁_t
  have hui : ‖u r₂ - u_disc i‖ < ε := hi_app ▸ hu_app r₂ hr₂_t
  have hvj₀ : ‖v r₁ - v_disc j₀‖ < ε := hj₀_app ▸ hv_app r₁ hr₁_s
  have hvj : ‖v r₂ - v_disc j‖ < ε := hj_app ▸ hv_app r₂ hr₂_s
  have hi₀_sub : ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T →
      ∫ τ in a..b, ‖f τ - g τ‖ = P b - P a := fun a b ha hb ↦ by
    dsimp [P]
    rw [intervalIntegral.integral_interval_sub_left
      (hfg_ii.mono_set (by
        rw [Set.uIcc_of_le hT.le]; exact Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hb))
      (hfg_ii.mono_set (by
        rw [Set.uIcc_of_le hT.le]; exact Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ha))]
  have hP1 : |P (t i₀) - P r₁| < η / 8 := by
    have hdist : dist (t i₀) r₁ < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi₀_le)]; exact hi₀_eps.trans_lt hε_lt_δ1
    simpa [Real.dist_eq] using hδ₁ (t i₀) (ht.mem_Icc i₀) hdist
  have hP2 : |P (t i) - P r₂| < η / 8 := by
    have hdist : dist (t i) r₂ < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi_le)]; exact hi_eps.trans_lt hε_lt_δ2
    simpa [Real.dist_eq] using hδ₂ (t i) (ht.mem_Icc i) hdist
  have h_fg_sub : ∫ τ in t i₀..t i, ‖f τ - g τ‖ ≤ (∫ τ in r₁..r₂, ‖f τ - g τ‖) + η / 4 := by
    rw [hi₀_sub (t i₀) (t i) (ht.mem_Icc i₀) (ht.mem_Icc i), hi₀_sub r₁ r₂ hr₁_Icc hr₂_Icc]
    linarith [(abs_lt.mp hP1).1, (abs_lt.mp hP2).2]
  have ht0_s0 : |t i₀ - s j₀| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hti_sj : |t i - s j| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_abs : |(t i - t i₀) - (s j - s j₀)| ≤ 2 * ε := by
    calc |(t i - t i₀) - (s j - s j₀)| = |(t i - s j) - (t i₀ - s j₀)| := by ring_nf
      _ ≤ |t i - s j| + |t i₀ - s j₀| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have hsq_le : ((t i - t i₀) - (s j - s j₀)) ^ 2 ≤ 4 * ε := by
    rw [← sq_abs]
    have h2 : |(t i - t i₀) - (s j - s j₀)| ^ 2 ≤ (2 * ε) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    nlinarith [sq_nonneg ε, hε_le_one]
  have hK_sqrt : K * Real.sqrt (((t i - t i₀) - (s j - s j₀)) ^ 2 + ε * T + ε * T) ≤ η / 8 :=
    mul_sqrt_le_of_mul_le_sq hK_nonneg (by positivity)
      (calc K ^ 2 * (((t i - t i₀) - (s j - s j₀)) ^ 2 + ε * T + ε * T)
          ≤ K ^ 2 * (ε * (4 + 2 * T)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
        _ = ε * C₂ := by dsimp [C₂]; ring)
      (by dsimp [C₂]; positivity) (hε_b2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hD_eps : D * ε ≤ η / 8 :=
    mul_div_bound hD_pos (hε_b2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hL_tot : (L : ℝ) * |t i₀ - s j₀| * T + 3 * (L : ℝ) * ε * T + (L : ℝ) * ε * T ≤
      5 * (L : ℝ) * T * ε := by
    have h1 : (L : ℝ) * |t i₀ - s j₀| * T ≤ (L : ℝ) * ε * T := by gcongr
    linarith
  have htri_out :
      ‖u r₂ - v r₂‖ ≤ ‖u r₂ - u_disc i‖ + ‖u_disc i - v_disc j‖ + ‖v r₂ - v_disc j‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (u r₂) (u_disc i) (v r₂)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (u_disc i) (v_disc j) (v r₂)
    rw [norm_sub_rev (v_disc j) (v r₂)] at h2; linarith
  have htri_in :
      ‖u_disc i₀ - v_disc j₀‖ ≤ ‖u r₁ - v r₁‖ + ‖u r₁ - u_disc i₀‖ + ‖v r₁ - v_disc j₀‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (u_disc i₀) (u r₁) (v_disc j₀)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (u r₁) (v r₁) (v_disc j₀)
    rw [norm_sub_rev (u_disc i₀) (u r₁)] at h1; linarith
  have htri_x : ‖u_disc i₀ - x‖ ≤ ‖u r₁ - u_disc i₀‖ + ‖u r₁ - x‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (u_disc i₀) (u r₁) x
    rw [norm_sub_rev (u_disc i₀) (u r₁)] at h1; exact h1
  have hux_norm : ‖u r₁ - x‖ < η / 8 := by simpa [dist_eq_norm] using hux
  change _ ≤ _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + K * _ at hkob
  dsimp [D] at hD_eps
  linarith

/-- **Bénilan's integral contraction**: for any two mild solutions `u` (`f`, `u₀`) and `v`
(`g`, `v₀`) of an accretive operator `A` on `[0, T]` (`0 < T`) with integrable forcing terms,
`‖u t₂ - v t₂‖ ≤ ‖u t₁ - v t₁‖ + ∫ τ in t₁..t₂, ‖f τ - g τ‖` for all `0 ≤ t₁ ≤ t₂ ≤ T`. -/
theorem norm_sub_le_add_intervalIntegral_of_isMildSolutionOn {A : E → Set E} (hA : IsAccretive A)
    {f g : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) (hg : IntegrableOn g (Set.Icc 0 T))
    {u₀ v₀ : E} {u v : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) (hv : IsMildSolutionOn A g T v₀ v)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (ht₁₂ : t₁ ≤ t₂) :
    ‖u t₂ - v t₂‖ ≤ ‖u t₁ - v t₁‖ + ∫ τ in t₁..t₂, ‖f τ - g τ‖ := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht_lt
  · simp
  let d : ℝ := (t₂ - t₁) / 4
  have hd_pos : 0 < d := by dsimp [d]; positivity
  let a : ℕ → ℝ := fun k ↦ t₁ + d / ((k : ℝ) + 1)
  let b : ℕ → ℝ := fun k ↦ t₂ - d / ((k : ℝ) + 1)
  have hdk_pos : ∀ k : ℕ, 0 < d / ((k : ℝ) + 1) := fun k ↦ div_pos hd_pos (by positivity)
  have hdk_le : ∀ k : ℕ, d / ((k : ℝ) + 1) ≤ d := fun k ↦
    div_le_self hd_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Ioo t₁ t₂ := fun k ↦
    ⟨by dsimp [a]; linarith [hdk_pos k], by
      have h1 := hdk_le k; change t₁ + d / ((k : ℝ) + 1) < t₂; dsimp [d] at h1 ⊢; linarith⟩
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Ioo t₁ t₂ := fun k ↦
    ⟨by have h1 := hdk_le k; change t₁ < t₂ - d / ((k : ℝ) + 1); dsimp [d] at h1 ⊢; linarith,
      by dsimp [b]; linarith [hdk_pos k]⟩
  have ha_lt_b : ∀ k : ℕ, a k < b k := fun k ↦ by
    have h1 := hdk_le k
    change t₁ + d / ((k : ℝ) + 1) < t₂ - d / ((k : ℝ) + 1)
    dsimp [d] at h1 ⊢; linarith
  have ha_Icc : ∀ k : ℕ, a k ∈ Set.Icc 0 T := fun k ↦
    ⟨ht₁.1.trans (ha_mem k).1.le, (ha_mem k).2.le.trans ht₂.2⟩
  have hb_Icc : ∀ k : ℕ, b k ∈ Set.Icc 0 T := fun k ↦
    ⟨ht₁.1.trans (hb_mem k).1.le, (hb_mem k).2.le.trans ht₂.2⟩
  have hbd : ∀ k : ℕ, ‖u (b k) - v (b k)‖ ≤ ‖u (a k) - v (a k)‖ + ∫ τ in a k..b k, ‖f τ - g τ‖ :=
    fun k ↦ integral_contraction_interior hA hT hf hg hu hv
      (ht₁.1.trans_lt (ha_mem k).1) (ha_lt_b k) ((hb_mem k).2.trans_le ht₂.2)
  have hdiv_tendsto : Filter.Tendsto (fun k : ℕ ↦ d / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_lim : Filter.Tendsto a atTop (nhds t₁) := by
    simpa [a] using tendsto_const_nhds.add hdiv_tendsto
  have hb_lim : Filter.Tendsto b atTop (nhds t₂) := by
    simpa [b] using tendsto_const_nhds.sub hdiv_tendsto
  have h_lhs : Filter.Tendsto (fun k ↦ ‖u (b k) - v (b k)‖) atTop (nhds ‖u t₂ - v t₂‖) :=
    (((hu.continuousOn t₂ ht₂).sub (hv.continuousOn t₂ ht₂)).norm).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
        (Eventually.of_forall hb_Icc))
  have hfg_int : IntegrableOn (fun τ ↦ ‖f τ - g τ‖) (Set.Ioo 0 T) :=
    IntegrableOn.mono_set (hf.sub hg).norm Set.Ioo_subset_Icc_self
  have hfg_ii : IntervalIntegrable (fun τ ↦ ‖f τ - g τ‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hf.sub hg).norm
  let P : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, ‖f τ - g τ‖
  have hP_cont : ContinuousOn P (Set.Icc 0 T) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hfg_int
      ⟨le_rfl, hT.le⟩
  have hP_sub : ∀ r₁ r₂ : ℝ, r₁ ∈ Set.Icc 0 T → r₂ ∈ Set.Icc 0 T →
      ∫ τ in r₁..r₂, ‖f τ - g τ‖ = P r₂ - P r₁ := fun r₁ r₂ hr₁ hr₂ ↦ by
    dsimp [P]
    rw [intervalIntegral.integral_interval_sub_left
      (hfg_ii.mono_set (by
        rw [Set.uIcc_of_le hT.le]; exact Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hr₂))
      (hfg_ii.mono_set (by
        rw [Set.uIcc_of_le hT.le]; exact Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hr₁))]
  have h_rhs1 : Filter.Tendsto (fun k ↦ ‖u (a k) - v (a k)‖) atTop (nhds ‖u t₁ - v t₁‖) :=
    (((hu.continuousOn t₁ ht₁).sub (hv.continuousOn t₁ ht₁)).norm).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
        (Eventually.of_forall ha_Icc))
  have h_rhs2 : Filter.Tendsto (fun k ↦ ∫ τ in a k..b k, ‖f τ - g τ‖) atTop
      (nhds (∫ τ in t₁..t₂, ‖f τ - g τ‖)) := by
    rw [hP_sub t₁ t₂ ht₁ ht₂]
    have heq : (fun k ↦ ∫ τ in a k..b k, ‖f τ - g τ‖) = fun k ↦ P (b k) - P (a k) :=
      funext fun k ↦ hP_sub (a k) (b k) (ha_Icc k) (hb_Icc k)
    rw [heq]
    exact ((hP_cont t₂ ht₂).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hb_lim (Eventually.of_forall hb_Icc))).sub
      ((hP_cont t₁ ht₁).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ ha_lim (Eventually.of_forall ha_Icc)))
  exact le_of_tendsto_of_tendsto' h_lhs (h_rhs1.add h_rhs2) hbd

/-- Bénilan's integral contraction starting from `t₁ = 0`:
`‖u r - v r‖ ≤ ‖u₀ - v₀‖ + ∫ τ in 0..r, ‖f τ - g τ‖` for every `r ∈ [0, T]`. -/
theorem norm_sub_le_add_integral_of_isMildSolutionOn {A : E → Set E} (hA : IsAccretive A)
    {f g : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) (hg : IntegrableOn g (Set.Icc 0 T))
    {u₀ v₀ : E} {u v : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) (hv : IsMildSolutionOn A g T v₀ v)
    {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    ‖u r - v r‖ ≤ ‖u₀ - v₀‖ + ∫ τ in (0 : ℝ)..r, ‖f τ - g τ‖ := by
  have h := norm_sub_le_add_intervalIntegral_of_isMildSolutionOn hA hT hf hg hu hv
    ⟨le_rfl, hT.le⟩ hr hr.1
  rwa [hu.initial, hv.initial] at h

/-- **Uniqueness of mild solutions on `[0, T]`**: two mild solutions of an accretive operator
with the same forcing a.e. on `[0, T]` and the same initial value agree on `[0, T]`. -/
theorem eqOn_of_isMildSolutionOn_ae {A : E → Set E} (hA : IsAccretive A)
    {f g : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) (hg : IntegrableOn g (Set.Icc 0 T))
    (hfg : f =ᵐ[volume.restrict (Set.Icc 0 T)] g)
    {u₀ : E} {u v : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) (hv : IsMildSolutionOn A g T u₀ v) :
    Set.EqOn u v (Set.Icc 0 T) := fun r hr ↦ by
  have hint_zero : ∫ τ in (0 : ℝ)..r, ‖f τ - g τ‖ = 0 := by
    rw [intervalIntegral.integral_of_le hr.1, ← integral_Icc_eq_integral_Ioc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hr.2) hfg]
      with τ hτ
    simp [hτ]
  have hnorm := norm_sub_le_add_integral_of_isMildSolutionOn hA hT hf hg hu hv hr
  rw [sub_self, norm_zero, hint_zero, add_zero] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Uniqueness of mild solutions on `[0, T]` for equal forcing `f`. -/
theorem eqOn_of_isMildSolutionOn {A : E → Set E} (hA : IsAccretive A)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} {u v : ℝ → E}
    (hu : IsMildSolutionOn A f T u₀ u) (hv : IsMildSolutionOn A f T u₀ v) :
    Set.EqOn u v (Set.Icc 0 T) :=
  eqOn_of_isMildSolutionOn_ae hA hT hf hf EventuallyEq.rfl hu hv

/-- Global Bénilan integral contraction on `[0, ∞)`. -/
theorem norm_sub_le_add_integral_of_isGlobalMildSolution {A : E → Set E} (hA : IsAccretive A)
    {f g : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    (hg : ∀ a > 0, IntegrableOn g (Set.Icc 0 a))
    {u₀ v₀ : E} {u v : ℝ → E}
    (hu : IsGlobalMildSolution A f u₀ u) (hv : IsGlobalMildSolution A g v₀ v)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖u r - v r‖ ≤ ‖u₀ - v₀‖ + ∫ τ in (0 : ℝ)..r, ‖f τ - g τ‖ := by
  have ha : 0 < r + 1 := by linarith
  exact norm_sub_le_add_integral_of_isMildSolutionOn hA ha (hf _ ha) (hg _ ha) (hu ha) (hv ha)
    ⟨hr, by linarith⟩

/-- **Uniqueness of global mild solutions on `[0, ∞)`**. -/
theorem eqOn_of_isGlobalMildSolution {A : E → Set E} (hA : IsAccretive A)
    {f : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : E} {u v : ℝ → E}
    (hu : IsGlobalMildSolution A f u₀ u) (hv : IsGlobalMildSolution A f u₀ v) :
    Set.EqOn u v (Set.Ici 0) := fun r hr ↦ by
  have hnorm := norm_sub_le_add_integral_of_isGlobalMildSolution hA hf hf hu hv hr
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

private lemma tendsto_epsApprox_interior {A : E → Set E} (hA : IsAccretive A)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn A f T u₀ u)
    {x w_x : E} (hwx : w_x ∈ A x) {L : ℝ≥0} {M : ℝ} {F : ℝ → E}
    (hF_lip : LipschitzWith L F) (hF_bd : ∀ r : ℝ, ‖F r‖ ≤ M)
    {η : ℝ} (hF_int : ∫ r in Set.Icc 0 T, ‖f r - F r‖ ≤ η / 16)
    (hux : ‖u₀ - x‖ < η / 8)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_one : ε ≤ 1)
    (hD_bd : (5 + 4 * (L : ℝ) * T) * ε ≤ η / 8)
    (hC_bd : ε ≤ (η / 8) ^ 2 / ((M + M + ‖w_x‖ + (L : ℝ) * (2 * T)) ^ 2 * (4 + 2 * T) + 1))
    {n : ℕ} {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (happrox : IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc)
    {r' : ℝ} (hr' : r' ∈ Set.Icc 0 (t (Fin.last n))) (hr'_Ioo : r' ∈ Set.Ioo 0 T) :
    ‖u r' - piecewiseConstApprox t u_disc r'‖ ≤ (3 / 4) * η := by
  have hη : 0 < η := by linarith [norm_nonneg (u₀ - x)]
  let K : ℝ := M + M + ‖w_x‖ + (L : ℝ) * (2 * T)
  have hK_nonneg : 0 ≤ K := by
    have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0); positivity
  let C₂ : ℝ := K ^ 2 * (4 + 2 * T)
  let D' : ℝ := 4 + 2 * (L : ℝ) * T
  refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
  let ε' : ℝ := min (ε / 2) (min (min r' (T - r') / 2)
    (min (θ / (4 * D' + 4)) ((θ / 4) ^ 2 / (C₂ + 1))))
  have hε'_pos : 0 < ε' := by
    have hr1 : 0 < r' := hr'_Ioo.1
    have hr2 : 0 < T - r' := sub_pos.mpr hr'_Ioo.2
    positivity
  have hε'_half : ε' ≤ ε / 2 := min_le_left _ _
  have hε'_mid : ε' ≤ min r' (T - r') / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_lt_r' : ε' < r' := by linarith [min_le_left r' (T - r'), hr'_Ioo.1]
  have hε'_lt_Tr' : ε' < T - r' := by linarith [min_le_right r' (T - r'), sub_pos.mpr hr'_Ioo.2]
  obtain ⟨m, s, g_disc, v_disc, hs, hv₀, hv_chain, hv_app⟩ := hu.approx hε'_pos
  have ht_int := happrox.isEpsDiscretization.isIntervalEpsDiscretization hε_pos.le
  have ht_part := happrox.isEpsDiscretization
  rw [isEpsDiscretization_iff, isPartition_iff] at ht_part
  have hr'_t : r' ∈ Set.Icc (t 0) (t (Fin.last n)) := by simpa [ht_part.1.1] using hr'
  have hr'_s : r' ∈ Set.Icc (s 0) (s (Fin.last m)) :=
    ⟨hs.first_le.trans hε'_lt_r'.le, by linarith [hs.gap_le, hε'_lt_Tr']⟩
  obtain ⟨i, hi_app, hi_le, hi_eps, _⟩ :=
    exists_node_of_mem_Icc ht_int.strictMono hε_pos.le ht_int.stepSize_le u_disc hr'_t
  obtain ⟨j, hj_app, hj_le, hj_eps, _⟩ :=
    exists_node_of_mem_Icc hs.strictMono hε'_pos.le hs.stepSize_le v_disc hr'_s
  have hkob := kobayashi_Icc_bound hA hf hf hε_pos.le hε'_pos.le ht_int.strictMono hs.strictMono
    ht_int.mem_Icc hs.mem_Icc ht_int.stepSize_le hs.stepSize_le ht_int.integral_err_le
    hs.integral_err_le happrox.chain hv_chain (Fin.zero_le i) (Fin.zero_le j) hwx hF_lip hF_lip
    hF_bd hF_bd
  have hfg_self : ∫ τ in t 0..t i, ‖f τ - f τ‖ = 0 := by simp
  rw [hfg_self, ht_part.1.1, happrox.initial, add_zero] at hkob
  have hs0_le : |s 0| ≤ ε' := (abs_of_nonneg hs.1).symm ▸ hs.first_le
  have hL_s0 : (L : ℝ) * |0 - s 0| * T ≤ (L : ℝ) * ε' * T := by
    rw [zero_sub, abs_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs0_le L.coe_nonneg) hT.le
  have hti_sj : |t i - s j| ≤ ε + ε' := by rw [abs_le]; constructor <;> linarith
  have hsq_rad : (t i - 0 - (s j - s 0)) ^ 2 + ε * T + ε' * T ≤ ε * (4 + 2 * T) := by
    have h_abs_ts : |t i - 0 - (s j - s 0)| ≤ ε + 2 * ε' := by
      calc |t i - 0 - (s j - s 0)| = |(t i - s j) + s 0| := by ring_nf
        _ ≤ |t i - s j| + |s 0| := abs_add_le _ _
        _ ≤ ε + 2 * ε' := by linarith
    have h_sq : (t i - 0 - (s j - s 0)) ^ 2 ≤ 4 * ε := by
      have h1 : (t i - 0 - (s j - s 0)) ^ 2 ≤ (2 * ε) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_abs_ts.trans (by linarith)) 2
      nlinarith [sq_nonneg ε, hε_one]
    have h_rad1 : ε * T + ε' * T ≤ 2 * ε * T := by nlinarith [hT.le]
    linarith
  have hK_bd : K * Real.sqrt ((t i - 0 - (s j - s 0)) ^ 2 + ε * T + ε' * T) ≤ η / 8 :=
    mul_sqrt_le_of_mul_le_sq hK_nonneg (by positivity)
      (calc K ^ 2 * ((t i - 0 - (s j - s 0)) ^ 2 + ε * T + ε' * T)
          ≤ K ^ 2 * (ε * (4 + 2 * T)) := mul_le_mul_of_nonneg_left hsq_rad (sq_nonneg K)
        _ = ε * C₂ := by dsimp [C₂]; ring)
      (by dsimp [C₂]; positivity) hC_bd
  have h_ε_bd : ε + 3 * (L : ℝ) * ε * T ≤ η / 8 := by
    have h_mul : ε + 3 * (L : ℝ) * ε * T ≤ (5 + 4 * (L : ℝ) * T) * ε := by
      have h1 : (0 : ℝ) ≤ (L : ℝ) * T * ε := by positivity
      have h2 : (L : ℝ) * ε * T = (L : ℝ) * T * ε := by ring
      linarith [hε_pos.le]
    exact h_mul.trans hD_bd
  have h_ε'_bd : 3 * ε' + 2 * (L : ℝ) * ε' * T ≤ θ := by
    have h1 : ε' ≤ θ / (4 * D' + 4) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hD'_eq : 3 * ε' + 2 * (L : ℝ) * ε' * T ≤ D' * ε' := by
      dsimp [D']; rw [show (4 + 2 * (L : ℝ) * T) * ε' = 4 * ε' + 2 * (L : ℝ) * ε' * T by ring]
      linarith [hε'_pos.le]
    calc 3 * ε' + 2 * (L : ℝ) * ε' * T ≤ D' * ε' := hD'_eq
      _ ≤ D' * (θ / (4 * D' + 4)) := mul_le_mul_of_nonneg_left h1 (by dsimp [D']; positivity)
      _ ≤ θ := by
          rw [mul_div_assoc', div_le_iff₀ (by dsimp [D']; positivity)]
          nlinarith [hθ, show 0 ≤ D' by dsimp [D']; positivity]
  have hv_diff : ‖u₀ - v_disc 0‖ < ε' := by rw [norm_sub_rev]; exact hv₀
  have hv_app' : ‖u r' - v_disc j‖ < ε' := hj_app ▸ hv_app r' hr'_s
  have htri : ‖u r' - u_disc i‖ ≤ ‖u r' - v_disc j‖ + ‖u_disc i - v_disc j‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (u r') (v_disc j) (u_disc i)
    rw [norm_sub_rev (v_disc j) (u_disc i)] at h1; exact h1
  rw [hi_app]
  change _ ≤ _ + _ + _ + _ + _ + _ + _ + _ + _ + K * _ at hkob
  linarith [hF_int]

/-- **Uniform convergence rate for $\varepsilon$-approximate solutions**: if `u` is a mild solution
of an accretive operator `A` on `[0, T]` (`0 < T`) with integrable forcing `f`, then for every
`η > 0` there is `δ > 0` such that EVERY `IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc` with
`0 < ε < δ` stays within `< η` of `u` uniformly on `[0, t (Fin.last n)]`. -/
theorem tendsto_epsApprox_uniform {A : E → Set E} (hA : IsAccretive A)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn A f T u₀ u) :
    ∀ η > 0, ∃ δ > 0, ∀ ⦃ε : ℝ⦄, 0 < ε → ε < δ →
      ∀ ⦃n : ℕ⦄ ⦃t : Fin (n + 1) → ℝ⦄ ⦃f_disc : Fin n → E⦄ ⦃u_disc : Fin (n + 1) → E⦄,
        IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc →
        ∀ r ∈ Set.Icc 0 (t (Fin.last n)), ‖u r - piecewiseConstApprox t u_disc r‖ < η := by
  intro η hη
  obtain ⟨x, hx_dom, hux⟩ := Metric.mem_closure_iff.mp
    (hu.mem_closure_dom hT 0 ⟨le_rfl, hT.le⟩) (η / 8) (by positivity)
  rw [hu.initial, dist_eq_norm] at hux
  obtain ⟨w_x, hwx⟩ := hx_dom
  obtain ⟨L, M, F, hF_lip, hF_bd, hF_int⟩ :=
    exists_lipschitzWith_integral_sub_le hT.le hf (by positivity : 0 < η / 16)
  let K : ℝ := M + M + ‖w_x‖ + (L : ℝ) * (2 * T)
  have hK_nonneg : 0 ≤ K := by
    have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0); positivity
  let D : ℝ := 5 + 4 * (L : ℝ) * T
  have hD_pos : 0 < D := by positivity
  let C₂ : ℝ := K ^ 2 * (4 + 2 * T)
  let δ : ℝ := min 1 (min ((η / 8) / D) ((η / 8) ^ 2 / (C₂ + 1)))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min (div_pos (by positivity) hD_pos)
      (div_pos (by positivity) (by positivity)))
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt n t f_disc u_disc happrox r hr ↦ ?_⟩
  have hε_one : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
  have hD_bd : D * ε ≤ η / 8 :=
    mul_div_bound hD_pos (hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hC_bd : ε ≤ (η / 8) ^ 2 / (C₂ + 1) :=
    hε_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hIoo_bound : ∀ r' ∈ Set.Icc 0 (t (Fin.last n)), r' ∈ Set.Ioo 0 T →
      ‖u r' - piecewiseConstApprox t u_disc r'‖ ≤ (3 / 4) * η :=
    fun r' hr' hr'_Ioo ↦ tendsto_epsApprox_interior hA hT hf hu hwx hF_lip hF_bd hF_int hux
      hε_pos hε_one hD_bd hC_bd happrox hr' hr'_Ioo
  have ht_part := happrox.isEpsDiscretization
  rw [isEpsDiscretization_iff, isPartition_iff] at ht_part
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · calc ‖u 0 - piecewiseConstApprox t u_disc 0‖
        = ‖u 0 - piecewiseConstApprox t u_disc (t 0)‖ := by rw [ht_part.1.1]
      _ = ‖u₀ - u₀‖ := by rw [piecewiseConstApprox_zero, happrox.initial, hu.initial]
      _ = 0 := by simp
      _ < η := hη
  · rcases lt_or_ge r (t (Fin.last n)) with hr_lt_last | hr_eq_last
    · exact (hIoo_bound r hr ⟨hr_pos, hr_lt_last.trans_le ht_part.1.2.2⟩).trans_lt (by linarith)
    · have hr_eq : r = t (Fin.last n) := le_antisymm hr.2 hr_eq_last
      have hn_pos : 0 < n := by
        by_contra hn0; obtain rfl := Nat.eq_zero_of_not_pos hn0
        have : t (Fin.last 0) = 0 := by simp [ht_part.1.1]
        linarith
      let p : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
      have hp_succ : p.succ = Fin.last n := Fin.ext (by dsimp [p]; omega)
      have h_tp_lt : t p.castSucc < t (Fin.last n) :=
        hp_succ ▸ ht_part.1.2.1 (Fin.castSucc_lt_succ (i := p))
      have h_tp_nonneg : 0 ≤ t p.castSucc :=
        ht_part.1.1 ▸ ht_part.1.2.1.monotone (Fin.zero_le _)
      have hr_Icc : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans ht_part.1.2.2⟩
      obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousOn_iff.mp hu.continuousOn r hr_Icc (η / 8)
        (by positivity)
      let r' : ℝ := max ((t p.castSucc + t (Fin.last n)) / 2) (t (Fin.last n) - δu / 2)
      have hr'_gt : t p.castSucc < r' := lt_max_of_lt_left (by linarith)
      have hr'_lt : r' < t (Fin.last n) := max_lt (by linarith) (by linarith)
      have hpca_eq : piecewiseConstApprox t u_disc r' = piecewiseConstApprox t u_disc r := by
        rw [piecewiseConstApprox_of_mem_Ioc ht_part.1.2.1 u_disc ⟨hr'_gt, hp_succ ▸ hr'_lt.le⟩,
          piecewiseConstApprox_of_mem_Ioc ht_part.1.2.1 u_disc
            ⟨hr_eq ▸ h_tp_lt, hp_succ ▸ hr_eq.le⟩]
      have hr'_sub := hIoo_bound r' ⟨h_tp_nonneg.trans hr'_gt.le, hr'_lt.le⟩
        ⟨h_tp_nonneg.trans_lt hr'_gt, hr'_lt.trans_le ht_part.1.2.2⟩
      have hu_rr' : ‖u r' - u r‖ < η / 8 := by
        have hdist : dist r' r < δu := by
          rw [hr_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt), neg_sub]
          linarith [le_max_right ((t p.castSucc + t (Fin.last n)) / 2) (t (Fin.last n) - δu / 2)]
        simpa [dist_eq_norm] using hδu r' ⟨h_tp_nonneg.trans hr'_gt.le,
          hr'_lt.le.trans ht_part.1.2.2⟩ hdist
      calc ‖u r - piecewiseConstApprox t u_disc r‖
          ≤ ‖u r - u r'‖ + ‖u r' - piecewiseConstApprox t u_disc r'‖ := by
            rw [← hpca_eq]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < η / 8 + (3 / 4) * η := by rw [norm_sub_rev (u r) (u r')]; linarith
        _ < η := by linarith

end ContractionUniqueness

end AccretiveOperator
