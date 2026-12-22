module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Time, Fixed-Time, and Predefined-Time Stability of Dynamical Systems

Domain-agnostic foundations for Lyapunov, asymptotic, finite-time, and fixed-time stability of
nonautonomous differential equations $y' = f(t, y)$ and Filippov sliding-mode trajectories relative
to a nonempty target or switching set $\Gamma$ in a real normed space $E$:

1. **Classical and sliding-mode ODE solutions** (using Mathlib's point-to-set distance
   `Metric.infDist`):
   `PaperLib.Dynamics.IsClassicalSolution` ($y$ continuous on $[t_0, \infty)$ with
   $y'(t) = f(t, y(t))$ for all $t > t_0$) and `PaperLib.Dynamics.IsSlidingSolution` ($y$
   continuous on $[t_0, \infty)$ with $y'(t) = f(t, y(t))$ for all $t > t_0$ with
   $y(t) \notin \Gamma$), together with `PaperLib.Dynamics.IsClassicalSolution.isSlidingSolution`
   and projection APIs.
2. **Stability hierarchy for nonautonomous and sliding-mode systems**:
   - Local Lyapunov stability (`PaperLib.Dynamics.IsLocallyLyapunovStable`).
   - Local asymptotic stability (`PaperLib.Dynamics.IsLocallyAsymptoticallyStable`).
   - Local finite-time stability with locally bounded settling time
     (`PaperLib.Dynamics.IsLocallyFiniteTimeStable`).
   - Local fixed-time stability (`PaperLib.Dynamics.IsLocallyFixedTimeStable`) and domain-restricted
     global fixed-time stability (`PaperLib.Dynamics.IsGloballyFixedTimeStableOn`), forming the
     basis for predefined-time stability with prescribed uniform settling-time bound $T_{\max}$.
3. **Structural implication hierarchy**:
   - `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isLocallyFixedTimeStable` and
     `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isLocallyFixedTimeStable_univ`.
   - `PaperLib.Dynamics.isLocallyFiniteTimeStable_of_isLocallyFixedTimeStable`.
   - `PaperLib.Dynamics.IsLocallyFiniteTimeStable.isLocallyAsymptoticallyStable`,
     `PaperLib.Dynamics.IsLocallyFixedTimeStable.isLocallyAsymptoticallyStable`, and
     `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isLocallyAsymptoticallyStable`.
4. **Non-vacuity and strict hierarchy separation witnesses on $\mathbb{R}$**:
   Concrete vector fields on $\mathbb{R}$ witnessing global fixed-time stability on $\mathbb{R}$,
   local fixed-time stability without global fixed-time stability, local finite-time stability
   without local fixed-time stability, local asymptotic stability without local finite-time
   stability, local Lyapunov stability without local asymptotic stability, and instability.

## Main definitions

- `PaperLib.Dynamics.IsClassicalSolution`, `PaperLib.Dynamics.IsSlidingSolution`,
  `PaperLib.Dynamics.IsLocallyLyapunovStable`, `PaperLib.Dynamics.IsLocallyAsymptoticallyStable`,
  `PaperLib.Dynamics.IsLocallyFiniteTimeStable`, `PaperLib.Dynamics.IsLocallyFixedTimeStable`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableOn`.

## Main results

- `PaperLib.Dynamics.isClassicalSolution_def`, `PaperLib.Dynamics.isClassicalSolution_iff`,
  `PaperLib.Dynamics.IsClassicalSolution.continuousOn`,
  `PaperLib.Dynamics.IsClassicalSolution.hasDerivAt`, `PaperLib.Dynamics.isSlidingSolution_def`,
  `PaperLib.Dynamics.isSlidingSolution_iff`,
  `PaperLib.Dynamics.IsClassicalSolution.isSlidingSolution`,
  `PaperLib.Dynamics.IsSlidingSolution.continuousOn`,
  `PaperLib.Dynamics.IsSlidingSolution.hasDerivAt`,
  `PaperLib.Dynamics.IsSlidingSolution.mono_set`,
  `PaperLib.Dynamics.IsSlidingSolution.mono_time`.
- `PaperLib.Dynamics.isLocallyLyapunovStable_def`, `PaperLib.Dynamics.isLocallyLyapunovStable_iff`,
  `PaperLib.Dynamics.IsLocallyLyapunovStable.nonempty`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStable_def`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStable_iff`,
  `PaperLib.Dynamics.IsLocallyAsymptoticallyStable.isLocallyLyapunovStable`,
  `PaperLib.Dynamics.IsLocallyAsymptoticallyStable.nonempty`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStable_def`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStable_iff`,
  `PaperLib.Dynamics.isLocallyFixedTimeStable_def`,
  `PaperLib.Dynamics.isLocallyFixedTimeStable_iff`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_def`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_iff`.
- `PaperLib.Dynamics.isLocallyFiniteTimeStable_of_isLocallyFixedTimeStable`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isLocallyFixedTimeStable`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isLocallyFixedTimeStable_univ`,
  `PaperLib.Dynamics.IsLocallyFiniteTimeStable.isLocallyAsymptoticallyStable`,
  `PaperLib.Dynamics.IsLocallyFixedTimeStable.isLocallyAsymptoticallyStable`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isLocallyAsymptoticallyStable`.
- `PaperLib.Dynamics.isLocallyFixedTimeStable_negSign_and_not_isGloballyFixedTimeStableOn_univ`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStable_not_isLocallyFixedTimeStable`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStable_linearNeg_and_not_isLocallyFiniteTimeStable`,
  `PaperLib.Dynamics.isLocallyLyapunovStable_zero_and_not_isLocallyAsymptoticallyStable`,
  `PaperLib.Dynamics.not_isLocallyLyapunovStable_linearPos`.

## References

- A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides*, Mathematics and Its
  Applications, Springer Netherlands, 1988, DOI `10.1007/978-94-015-7793-9`.
- C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Texts in Applied
  Mathematics **34**, Springer, New York, 2006, DOI `10.1007/0-387-35794-7`.
- S. P. Bhat and D. S. Bernstein, *Finite-Time Stability of Continuous Autonomous Systems*,
  SIAM J. Control Optim. **38** (2000), no. 3, 751–766, DOI `10.1137/S0363012997321358`.
- J. D. Sánchez-Torres, D. Gómez-Gutiérrez, E. López, and A. G. Loukianov, *A class of
  predefined-time stable dynamical systems*, IMA J. Math. Control Inform. **35** (2017),
  Suppl. 1, i1–i29, DOI `10.1093/imamci/dnx004`.
- E. Jimenez-Rodriguez, A. J. Munoz-Vazquez, J. D. Sanchez-Torres, M. Defoort, and
  A. G. Loukianov, *A Lyapunov-Like Characterization of Predefined-Time Stability*, IEEE Trans.
  Automat. Control **65** (2020), no. 11, 4922–4927, DOI `10.1109/TAC.2020.2967555`.
* Alireza Mohammadi, Hafiz Malik, Masoud Abbaszadeh, *Generation of Wheel Lockup Attacks on
  Nonlinear Dynamics of Vehicle Traction*, arXiv:2112.09229 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Dynamics

open Filter Metric Set
open scoped Topology

/-! ### 1. Classical and Sliding-Mode Solutions of Nonautonomous ODEs -/

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory `y : ℝ → E` is a classical solution to the nonautonomous ODE `y' = f t y`
starting at `t₀ : ℝ` if `y` is continuous on `[t₀, ∞)` and satisfies `HasDerivAt y (f t (y t)) t`
for all `t > t₀`. -/
@[expose] def IsClassicalSolution (f : ℝ → E → E) (t₀ : ℝ) (y : ℝ → E) : Prop :=
  ContinuousOn y (Set.Ici t₀) ∧ ∀ t > t₀, HasDerivAt y (f t (y t)) t

/-- Definitional unfolding of `PaperLib.Dynamics.IsClassicalSolution`. -/
theorem isClassicalSolution_def (f : ℝ → E → E) (t₀ : ℝ) (y : ℝ → E) :
    IsClassicalSolution f t₀ y =
      (ContinuousOn y (Set.Ici t₀) ∧ ∀ t > t₀, HasDerivAt y (f t (y t)) t) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsClassicalSolution`. -/
@[grind =]
theorem isClassicalSolution_iff {f : ℝ → E → E} {t₀ : ℝ} {y : ℝ → E} :
    IsClassicalSolution f t₀ y ↔
      ContinuousOn y (Set.Ici t₀) ∧ ∀ t > t₀, HasDerivAt y (f t (y t)) t :=
  Iff.rfl

/-- Continuity of a classical solution on `[t₀, ∞)`. -/
theorem IsClassicalSolution.continuousOn {f : ℝ → E → E} {t₀ : ℝ} {y : ℝ → E}
    (hy : IsClassicalSolution f t₀ y) : ContinuousOn y (Set.Ici t₀) :=
  hy.1

/-- Pointwise differentiability of a classical solution for `t > t₀`. -/
theorem IsClassicalSolution.hasDerivAt {f : ℝ → E → E} {t₀ : ℝ} {y : ℝ → E}
    (hy : IsClassicalSolution f t₀ y) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt y (f t (y t)) t :=
  hy.2 t ht

/-- A trajectory `y : ℝ → E` is a sliding-mode solution to `y' = f t y` relative to a target or
discontinuity set `Γ : Set E` from initial time `t₀ : ℝ` if `y` is continuous on `[t₀, ∞)` and
satisfies `HasDerivAt y (f t (y t)) t` at every time `t > t₀` with `y t ∉ Γ`. -/
@[expose] def IsSlidingSolution (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) (y : ℝ → E) : Prop :=
  ContinuousOn y (Set.Ici t₀) ∧ ∀ t > t₀, y t ∉ Γ → HasDerivAt y (f t (y t)) t

/-- Definitional unfolding of `PaperLib.Dynamics.IsSlidingSolution`. -/
theorem isSlidingSolution_def (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) (y : ℝ → E) :
    IsSlidingSolution f Γ t₀ y =
      (ContinuousOn y (Set.Ici t₀) ∧ ∀ t > t₀, y t ∉ Γ → HasDerivAt y (f t (y t)) t) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsSlidingSolution`. -/
@[grind =]
theorem isSlidingSolution_iff {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} {y : ℝ → E} :
    IsSlidingSolution f Γ t₀ y ↔
      ContinuousOn y (Set.Ici t₀) ∧ ∀ t > t₀, y t ∉ Γ → HasDerivAt y (f t (y t)) t :=
  Iff.rfl

/-- Every classical solution to `y' = f t y` from `t₀` is a sliding-mode solution relative to any
set `Γ : Set E`. -/
theorem IsClassicalSolution.isSlidingSolution {f : ℝ → E → E} {t₀ : ℝ} {y : ℝ → E}
    (hy : IsClassicalSolution f t₀ y) (Γ : Set E) : IsSlidingSolution f Γ t₀ y :=
  ⟨hy.1, fun t ht _ ↦ hy.2 t ht⟩

/-- Continuity of a sliding-mode solution on `[t₀, ∞)`. -/
theorem IsSlidingSolution.continuousOn {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} {y : ℝ → E}
    (hy : IsSlidingSolution f Γ t₀ y) : ContinuousOn y (Set.Ici t₀) :=
  hy.1

/-- Pointwise differentiability of a sliding-mode solution off the set `Γ` for `t > t₀`. -/
theorem IsSlidingSolution.hasDerivAt {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} {y : ℝ → E}
    (hy : IsSlidingSolution f Γ t₀ y) {t : ℝ} (ht : t₀ < t) (hnt : y t ∉ Γ) :
    HasDerivAt y (f t (y t)) t :=
  hy.2 t ht hnt

/-- Enlarging the switching set `Γ₁ ⊆ Γ₂` preserves `Dynamics.IsSlidingSolution`. -/
theorem IsSlidingSolution.mono_set {f : ℝ → E → E} {Γ₁ Γ₂ : Set E} {t₀ : ℝ} {y : ℝ → E}
    (hy : IsSlidingSolution f Γ₁ t₀ y) (hsub : Γ₁ ⊆ Γ₂) :
    IsSlidingSolution f Γ₂ t₀ y :=
  ⟨hy.1, fun t ht hnt ↦ hy.2 t ht fun hmem ↦ hnt (hsub hmem)⟩

/-- Restricting a sliding-mode solution to a later initial time `t₁ ≥ t₀` yields a sliding-mode
solution from `t₁`. -/
theorem IsSlidingSolution.mono_time {f : ℝ → E → E} {Γ : Set E} {t₀ t₁ : ℝ} {y : ℝ → E}
    (hy : IsSlidingSolution f Γ t₀ y) (ht : t₀ ≤ t₁) :
    IsSlidingSolution f Γ t₁ y :=
  ⟨hy.1.mono (Set.Ici_subset_Ici.2 ht), fun s hs hnt ↦ hy.2 s (ht.trans_lt hs) hnt⟩

end Solutions

/-! ### 3. Stability Predicates -/

section StabilityPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `Γ : Set E` is locally Lyapunov stable for `y' = f t y` from initial time `t₀ : ℝ` if
`Γ` is nonempty and for every `ε > 0` there exists `δ > 0` such that every sliding-mode solution
starting within distance `< δ` of `Γ` remains within distance `< ε` of `Γ` for all `t ≥ t₀`. -/
@[expose] def IsLocallyLyapunovStable (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) : Prop :=
  Γ.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
    Metric.infDist (y t₀) Γ < δ → ∀ t ≥ t₀, Metric.infDist (y t) Γ < ε

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyLyapunovStable`. -/
theorem isLocallyLyapunovStable_def (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) :
    IsLocallyLyapunovStable f Γ t₀ =
      (Γ.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
        Metric.infDist (y t₀) Γ < δ → ∀ t ≥ t₀, Metric.infDist (y t) Γ < ε) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyLyapunovStable`. -/
@[grind =]
theorem isLocallyLyapunovStable_iff {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} :
    IsLocallyLyapunovStable f Γ t₀ ↔
      Γ.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
        Metric.infDist (y t₀) Γ < δ → ∀ t ≥ t₀, Metric.infDist (y t) Γ < ε :=
  Iff.rfl

/-- Local Lyapunov stability of `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyLyapunovStable.nonempty
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyLyapunovStable f Γ t₀) : Γ.Nonempty :=
  h.1

/-- A set `Γ : Set E` is locally asymptotically stable for `y' = f t y` from initial time `t₀ : ℝ`
if it is locally Lyapunov stable (in particular nonempty) and there exists `r > 0` such that every
sliding-mode solution starting within distance `< r` of `Γ` satisfies
`Metric.infDist (y t) Γ → 0` as `t → ∞`. -/
@[expose] def IsLocallyAsymptoticallyStable (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) : Prop :=
  IsLocallyLyapunovStable f Γ t₀ ∧
    ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
      Metric.infDist (y t₀) Γ < r →
        Filter.Tendsto (fun t ↦ Metric.infDist (y t) Γ) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyAsymptoticallyStable`. -/
theorem isLocallyAsymptoticallyStable_def (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) :
    IsLocallyAsymptoticallyStable f Γ t₀ =
      (IsLocallyLyapunovStable f Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y → Metric.infDist (y t₀) Γ < r →
          Filter.Tendsto (fun t ↦ Metric.infDist (y t) Γ) Filter.atTop (𝓝 0)) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyAsymptoticallyStable`. -/
@[grind =]
theorem isLocallyAsymptoticallyStable_iff {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} :
    IsLocallyAsymptoticallyStable f Γ t₀ ↔
      IsLocallyLyapunovStable f Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y → Metric.infDist (y t₀) Γ < r →
          Filter.Tendsto (fun t ↦ Metric.infDist (y t) Γ) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Local asymptotic stability implies local Lyapunov stability. -/
theorem IsLocallyAsymptoticallyStable.isLocallyLyapunovStable
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyAsymptoticallyStable f Γ t₀) :
    IsLocallyLyapunovStable f Γ t₀ :=
  h.1

/-- Local asymptotic stability of `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyAsymptoticallyStable.nonempty
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyAsymptoticallyStable f Γ t₀) : Γ.Nonempty :=
  h.1.1

/-- A set `Γ : Set E` is locally finite-time stable for `y' = f t y` from initial time `t₀ : ℝ`
if `Γ` is nonempty, `Γ` is locally Lyapunov stable, and there exist `r > 0` and a nonnegative
settling-time function `T : E → ℝ` that is locally bounded on `{x | Metric.infDist x Γ < r}`
such that
every sliding-mode solution starting within distance `< r` of `Γ` reaches `Γ` at `t₀ + T (y t₀)`
and remains in `Γ` for all `t ≥ t₀ + T (y t₀)`. -/
@[expose] def IsLocallyFiniteTimeStable (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) : Prop :=
  Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
    ∃ r > 0, ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
      (∀ x, Metric.infDist x Γ < r → ∃ M > 0, ∃ ρ > 0, ∀ z, dist z x < ρ → T z ≤ M) ∧
      (∀ y, IsSlidingSolution f Γ t₀ y → Metric.infDist (y t₀) Γ < r →
        y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ)

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyFiniteTimeStable`. -/
theorem isLocallyFiniteTimeStable_def (f : ℝ → E → E) (Γ : Set E) (t₀ : ℝ) :
    IsLocallyFiniteTimeStable f Γ t₀ =
      (Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
        ∃ r > 0, ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
          (∀ x, Metric.infDist x Γ < r → ∃ M > 0, ∃ ρ > 0, ∀ z, dist z x < ρ → T z ≤ M) ∧
          (∀ y, IsSlidingSolution f Γ t₀ y → Metric.infDist (y t₀) Γ < r →
            y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ)) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyFiniteTimeStable`. -/
@[grind =]
theorem isLocallyFiniteTimeStable_iff {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} :
    IsLocallyFiniteTimeStable f Γ t₀ ↔
      Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
        ∃ r > 0, ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
          (∀ x, Metric.infDist x Γ < r → ∃ M > 0, ∃ ρ > 0, ∀ z, dist z x < ρ → T z ≤ M) ∧
          (∀ y, IsSlidingSolution f Γ t₀ y → Metric.infDist (y t₀) Γ < r →
            y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ) :=
  Iff.rfl

/-- Local finite-time stability of `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyFiniteTimeStable.nonempty
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStable f Γ t₀) : Γ.Nonempty :=
  h.1

/-- Local finite-time stability implies local Lyapunov stability. -/
theorem IsLocallyFiniteTimeStable.isLocallyLyapunovStable
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStable f Γ t₀) :
    IsLocallyLyapunovStable f Γ t₀ :=
  h.2.1

/-- A set `Γ : Set E` is locally fixed-time stable for `y' = f t y` from initial time `t₀ : ℝ`
with uniform settling-time bound `Tmax : ℝ` if `0 < Tmax`, `Γ` is nonempty, `Γ` is locally
Lyapunov stable, and there exists `r > 0` such that every sliding-mode solution starting within
distance `< r` of `Γ` enters `Γ` at some time `tStar ∈ [t₀, t₀ + Tmax]` and remains in `Γ` for
all `t ≥ tStar`. -/
@[expose] def IsLocallyFixedTimeStable (f : ℝ → E → E) (Γ : Set E) (t₀ Tmax : ℝ) : Prop :=
  0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
    ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
      Metric.infDist (y t₀) Γ < r → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyFixedTimeStable`. -/
theorem isLocallyFixedTimeStable_def (f : ℝ → E → E) (Γ : Set E) (t₀ Tmax : ℝ) :
    IsLocallyFixedTimeStable f Γ t₀ Tmax =
      (0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
          Metric.infDist (y t₀) Γ < r → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyFixedTimeStable`. -/
@[grind =]
theorem isLocallyFixedTimeStable_iff {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ} :
    IsLocallyFixedTimeStable f Γ t₀ Tmax ↔
      0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
          Metric.infDist (y t₀) Γ < r → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ :=
  Iff.rfl

/-- Local fixed-time stability requires a strictly positive settling-time bound `Tmax`. -/
theorem IsLocallyFixedTimeStable.pos_Tmax
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStable f Γ t₀ Tmax) : 0 < Tmax :=
  h.1

/-- Local fixed-time stability of `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyFixedTimeStable.nonempty
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStable f Γ t₀ Tmax) : Γ.Nonempty :=
  h.2.1

/-- Local fixed-time stability implies local Lyapunov stability. -/
theorem IsLocallyFixedTimeStable.isLocallyLyapunovStable
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStable f Γ t₀ Tmax) :
    IsLocallyLyapunovStable f Γ t₀ :=
  h.2.2.1

/-- Increasing the settling-time bound `Tmax₁ ≤ Tmax₂` preserves local fixed-time stability. -/
theorem IsLocallyFixedTimeStable.mono_Tmax
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax₁ Tmax₂ : ℝ}
    (h : IsLocallyFixedTimeStable f Γ t₀ Tmax₁) (hT : Tmax₁ ≤ Tmax₂) :
    IsLocallyFixedTimeStable f Γ t₀ Tmax₂ := by
  refine ⟨h.1.trans_le hT, h.2.1, h.2.2.1, ?_⟩
  obtain ⟨r, hr, hfix⟩ := h.2.2.2
  refine ⟨r, hr, fun y hy hy0 ↦ ?_⟩
  obtain ⟨tStar, htStar, hmem⟩ := hfix y hy hy0
  exact ⟨tStar, Set.Icc_subset_Icc_right (add_le_add_right hT t₀) htStar, hmem⟩

/-- A set `Γ : Set E` is globally fixed-time stable on a domain `D : Set E` for `y' = f t y` from
initial time `t₀ : ℝ` with uniform settling-time bound `Tmax : ℝ` if `0 < Tmax`, `Γ` is nonempty,
`Γ` is locally Lyapunov stable, and every sliding-mode solution remaining in `D` for all `t ≥ t₀`
enters `Γ` at some time `tStar ∈ [t₀, t₀ + Tmax]` and remains in `Γ` for all `t ≥ tStar`. -/
@[expose] def IsGloballyFixedTimeStableOn (f : ℝ → E → E) (D Γ : Set E) (t₀ Tmax : ℝ) : Prop :=
  0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
    ∀ y, IsSlidingSolution f Γ t₀ y →
      (∀ t ≥ t₀, y t ∈ D) → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ

/-- Definitional unfolding of `PaperLib.Dynamics.IsGloballyFixedTimeStableOn`. -/
theorem isGloballyFixedTimeStableOn_def (f : ℝ → E → E) (D Γ : Set E) (t₀ Tmax : ℝ) :
    IsGloballyFixedTimeStableOn f D Γ t₀ Tmax =
      (0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
        ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsGloballyFixedTimeStableOn`. -/
@[grind =]
theorem isGloballyFixedTimeStableOn_iff {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ} :
    IsGloballyFixedTimeStableOn f D Γ t₀ Tmax ↔
      0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStable f Γ t₀ ∧
        ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ :=
  Iff.rfl

/-- Global fixed-time stability on `D` requires a strictly positive settling-time bound `Tmax`. -/
theorem IsGloballyFixedTimeStableOn.pos_Tmax
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f D Γ t₀ Tmax) : 0 < Tmax :=
  h.1

/-- Global fixed-time stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsGloballyFixedTimeStableOn.nonempty
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f D Γ t₀ Tmax) : Γ.Nonempty :=
  h.2.1

/-- Global fixed-time stability on `D` implies local Lyapunov stability. -/
theorem IsGloballyFixedTimeStableOn.isLocallyLyapunovStable
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f D Γ t₀ Tmax) :
    IsLocallyLyapunovStable f Γ t₀ :=
  h.2.2.1

/-- Increasing the settling-time bound `Tmax₁ ≤ Tmax₂` preserves global fixed-time stability on
`D`. -/
theorem IsGloballyFixedTimeStableOn.mono_Tmax
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax₁ Tmax₂ : ℝ}
    (h : IsGloballyFixedTimeStableOn f D Γ t₀ Tmax₁) (hT : Tmax₁ ≤ Tmax₂) :
    IsGloballyFixedTimeStableOn f D Γ t₀ Tmax₂ := by
  refine ⟨h.1.trans_le hT, h.2.1, h.2.2.1, fun y hy hyD ↦ ?_⟩
  obtain ⟨tStar, htStar, hmem⟩ := h.2.2.2 y hy hyD
  exact ⟨tStar, Set.Icc_subset_Icc_right (add_le_add_right hT t₀) htStar, hmem⟩

/-- Shrinking the domain `D₁ ⊆ D₂` preserves global fixed-time stability. -/
theorem IsGloballyFixedTimeStableOn.mono_domain
    {f : ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f D₂ Γ t₀ Tmax) (hsub : D₁ ⊆ D₂) :
    IsGloballyFixedTimeStableOn f D₁ Γ t₀ Tmax :=
  ⟨h.1, h.2.1, h.2.2.1, fun y hy hyD₁ ↦ h.2.2.2 y hy fun t ht ↦ hsub (hyD₁ t ht)⟩

end StabilityPredicates

/-! ### 4. Structural Hierarchy Theorems -/

section StructuralTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every locally fixed-time stable system is locally finite-time stable, with settling-time
function bounded uniformly by `Tmax`. -/
theorem isLocallyFiniteTimeStable_of_isLocallyFixedTimeStable
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStable f Γ t₀ Tmax) :
    IsLocallyFiniteTimeStable f Γ t₀ := by
  obtain ⟨hTmax, hΓ, hLyap, r, hr, hfix⟩ := h
  refine ⟨hΓ, hLyap, r, hr, fun _ ↦ Tmax, fun _ ↦ hTmax.le,
    fun _ _ ↦ ⟨Tmax, hTmax, 1, zero_lt_one, fun _ _ ↦ le_rfl⟩, fun y hy hy0 ↦ ?_⟩
  obtain ⟨tStar, ⟨_, htStar_le⟩, hmem⟩ := hfix y hy hy0
  exact ⟨hmem (t₀ + Tmax) htStar_le, fun t ht ↦ hmem t (htStar_le.trans ht)⟩

/-- If a system is globally fixed-time stable on `D` relative to `Γ`, and `D` contains an
open `r`-neighborhood `{x | Metric.infDist x Γ < r}` of `Γ` (`r > 0`), then it is locally fixed-time
stable relative to `Γ`. -/
theorem IsGloballyFixedTimeStableOn.isLocallyFixedTimeStable
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f D Γ t₀ Tmax)
    {r : ℝ} (hr : 0 < r) (hD : {x | Metric.infDist x Γ < r} ⊆ D) :
    IsLocallyFixedTimeStable f Γ t₀ Tmax := by
  obtain ⟨hTmax, hΓ, hLyap, hglob⟩ := h
  obtain ⟨δ, hδ, hstab⟩ := hLyap.2 r hr
  exact ⟨hTmax, hΓ, hLyap, δ, hδ, fun y hy hy0 ↦
    hglob y hy fun t ht ↦ hD (hstab y hy hy0 t ht)⟩

/-- A system that is globally fixed-time stable on `Set.univ` relative to `Γ` is locally
fixed-time stable relative to `Γ`. -/
theorem IsGloballyFixedTimeStableOn.isLocallyFixedTimeStable_univ
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f Set.univ Γ t₀ Tmax) :
    IsLocallyFixedTimeStable f Γ t₀ Tmax :=
  h.isLocallyFixedTimeStable zero_lt_one (Set.subset_univ _)

/-- Every locally finite-time stable system is locally asymptotically stable. -/
theorem IsLocallyFiniteTimeStable.isLocallyAsymptoticallyStable
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStable f Γ t₀) :
    IsLocallyAsymptoticallyStable f Γ t₀ := by
  obtain ⟨_, hLyap, r, hr, T, _, _, hreach⟩ := h
  refine ⟨hLyap, r, hr, fun y hy hy0 ↦ ?_⟩
  have hev : (fun t ↦ Metric.infDist (y t) Γ) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_atTop.2
      ⟨t₀ + T (y t₀), fun t ht ↦ Metric.infDist_zero_of_mem ((hreach y hy hy0).2 t ht)⟩
  exact tendsto_const_nhds.congr' hev.symm

/-- Every locally fixed-time stable system is locally asymptotically stable. -/
theorem IsLocallyFixedTimeStable.isLocallyAsymptoticallyStable
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStable f Γ t₀ Tmax) :
    IsLocallyAsymptoticallyStable f Γ t₀ :=
  (isLocallyFiniteTimeStable_of_isLocallyFixedTimeStable h).isLocallyAsymptoticallyStable

/-- If a system is globally fixed-time stable on `D` relative to `Γ`, and `D` contains an
open `r`-neighborhood `{x | Metric.infDist x Γ < r}` of `Γ` (`r > 0`), then it is locally
asymptotically stable relative to `Γ`. -/
theorem IsGloballyFixedTimeStableOn.isLocallyAsymptoticallyStable
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f D Γ t₀ Tmax)
    {r : ℝ} (hr : 0 < r) (hD : {x | Metric.infDist x Γ < r} ⊆ D) :
    IsLocallyAsymptoticallyStable f Γ t₀ :=
  (h.isLocallyFixedTimeStable hr hD).isLocallyAsymptoticallyStable

end StructuralTheorems

/-! ### 5. Non-Vacuity and Strict Hierarchy Separation Witnesses -/

section Witnesses

private lemma infDist_singleton_zero (x : ℝ) : Metric.infDist x ({0} : Set ℝ) = |x| := by
  simp

private lemma upper_bound_on_Icc
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) {y : ℝ → ℝ}
    (hcont : ContinuousOn y (Set.Icc t₁ t₂))
    (hderiv : ∀ t ∈ Set.Ioo t₁ t₂, 0 < y t → ∃ d ≤ (0 : ℝ), HasDerivAt y d t) :
    y t₂ ≤ max 0 (y t₁) := by
  classical
  by_contra! hgt
  set M : ℝ := max 0 (y t₁)
  have hM0 : 0 ≤ M := le_max_left 0 (y t₁)
  set S : Set ℝ := Set.Icc t₁ t₂ ∩ y ⁻¹' Set.Iic M
  have hS_ne : S.Nonempty := ⟨t₁, ⟨le_rfl, ht₁₂⟩, le_max_right 0 (y t₁)⟩
  have hS_bdd : BddAbove S := ⟨t₂, fun _ hx ↦ hx.1.2⟩
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hys : y s ≤ M := hs_mem.2
  have hs_lt : s < t₂ := lt_of_le_of_ne hs_mem.1.2 fun h ↦ by
    rw [h] at hys
    exact hgt.not_ge hys
  have hIoc_gt : ∀ t ∈ Set.Ioc s t₂, M < y t := by
    intro t ht
    by_contra! hle
    have htS : t ∈ S := ⟨⟨hs_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact ht.1.not_ge (le_csSup hS_bdd htS)
  have hcont_s : ContinuousOn y (Set.Icc s t₂) :=
    hcont.mono fun _ hx ↦ ⟨hs_mem.1.1.trans hx.1, hx.2⟩
  have hg_spec : ∀ t : ℝ, ∃ d : ℝ, t ∈ Set.Ioo s t₂ → d ≤ 0 ∧ HasDerivAt y d t := by
    intro t
    by_cases ht : t ∈ Set.Ioo s t₂
    · obtain ⟨d, hd0, hd⟩ :=
        hderiv t ⟨hs_mem.1.1.trans_lt ht.1, ht.2⟩ (hM0.trans_lt (hIoc_gt t ⟨ht.1, ht.2.le⟩))
      exact ⟨d, fun _ ↦ ⟨hd0, hd⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose g hg using hg_spec
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope y g hs_lt hcont_s fun t ht ↦ (hg t ht).2
  have hgc_le : g c ≤ 0 := (hg c hc).1
  have hslope_pos : 0 < (y t₂ - y s) / (t₂ - s) :=
    div_pos (sub_pos.mpr (hys.trans_lt hgt)) (sub_pos.mpr hs_lt)
  linarith

private lemma upper_bound_of_signDissipative
    {f : ℝ → ℝ → ℝ} (hpos : ∀ t x, 0 < x → f t x ≤ 0)
    {t₁ : ℝ} {y : ℝ → ℝ} (hy : IsSlidingSolution f {0} t₁ y) :
    ∀ t ≥ t₁, y t ≤ max 0 (y t₁) := fun _ ht₂ ↦
  upper_bound_on_Icc ht₂ (hy.1.mono Set.Icc_subset_Ici_self) fun t ht hy_pos ↦
    ⟨f t (y t), hpos t (y t) hy_pos, hy.2 t ht.1 hy_pos.ne'⟩

private lemma neg_isSlidingSolution_zero
    {f : ℝ → ℝ → ℝ} {t₁ : ℝ} {y : ℝ → ℝ} (hy : IsSlidingSolution f {0} t₁ y) :
    IsSlidingSolution (fun t x ↦ -f t (-x)) {0} t₁ (fun t ↦ -y t) := by
  refine ⟨hy.1.neg, fun t ht hnt ↦ ?_⟩
  have hnt' : y t ∉ ({0} : Set ℝ) := by
    simp only [Set.mem_singleton_iff, neg_eq_zero] at hnt ⊢
    exact hnt
  convert (hy.2 t ht hnt').neg using 1
  simp

private lemma odd_isSlidingSolution_zero
    {f : ℝ → ℝ → ℝ} (hodd : ∀ t x, -f t (-x) = f t x)
    {t₁ : ℝ} {y : ℝ → ℝ} (hy : IsSlidingSolution f {0} t₁ y) :
    IsSlidingSolution f {0} t₁ (fun t ↦ -y t) := by
  have h := neg_isSlidingSolution_zero hy
  have hfun : (fun t x ↦ -f t (-x)) = f := funext fun t ↦ funext (hodd t)
  rwa [hfun] at h

private lemma signDissipative_bounds
    {f : ℝ → ℝ → ℝ} (hpos : ∀ t x, 0 < x → f t x ≤ 0) (hneg : ∀ t x, x < 0 → 0 ≤ f t x)
    {t₁ : ℝ} {y : ℝ → ℝ} (hy : IsSlidingSolution f {0} t₁ y) :
    (∀ t ≥ t₁, |y t| ≤ |y t₁|) ∧ (y t₁ = 0 → ∀ t ≥ t₁, y t = 0) := by
  have hup := upper_bound_of_signDissipative hpos hy
  have hpos_neg : ∀ t x, 0 < x → -f t (-x) ≤ 0 := fun t x hx ↦
    neg_nonpos.mpr (hneg t (-x) (neg_lt_zero.mpr hx))
  have hdown := upper_bound_of_signDissipative hpos_neg (neg_isSlidingSolution_zero hy)
  refine ⟨fun t ht ↦ ?_, fun hy0 t ht ↦ ?_⟩
  · have h1 := hup t ht
    have h2 : -y t ≤ max 0 (-y t₁) := hdown t ht
    rw [abs_le]
    constructor
    · have hmax : max 0 (-y t₁) ≤ |y t₁| := max_le (abs_nonneg _) (neg_le_abs _)
      linarith
    · have hmax : max 0 (y t₁) ≤ |y t₁| := max_le (abs_nonneg _) (le_abs_self _)
      linarith
  · have h1 := hup t ht
    have h2 : -y t ≤ max 0 (-y t₁) := hdown t ht
    simp [hy0] at h1 h2
    linarith

private lemma nonneg_of_signDissipative
    {f : ℝ → ℝ → ℝ} (hneg : ∀ t x, x < 0 → 0 ≤ f t x)
    {t₁ : ℝ} {y : ℝ → ℝ} (hy : IsSlidingSolution f {0} t₁ y) (hy₁ : 0 ≤ y t₁) :
    ∀ t ≥ t₁, 0 ≤ y t := by
  intro t ht
  have hpos_neg : ∀ s x, 0 < x → -f s (-x) ≤ 0 := fun s x hx ↦
    neg_nonpos.mpr (hneg s (-x) (neg_lt_zero.mpr hx))
  have hdn := upper_bound_of_signDissipative hpos_neg (neg_isSlidingSolution_zero hy) t ht
  have hmax : max 0 (-y t₁) = 0 := max_eq_left (neg_nonpos.mpr hy₁)
  linarith

private lemma isLocallyLyapunovStable_of_signDissipative
    {f : ℝ → ℝ → ℝ} (hpos : ∀ t x, 0 < x → f t x ≤ 0) (hneg : ∀ t x, x < 0 → 0 ≤ f t x)
    (t₀ : ℝ) : IsLocallyLyapunovStable f {0} t₀ := by
  refine ⟨⟨0, rfl⟩, fun ε hε ↦ ?_⟩
  refine ⟨ε, hε, fun y hy hy0 t ht ↦ ?_⟩
  rw [infDist_singleton_zero] at hy0 ⊢
  exact ((signDissipative_bounds hpos hneg hy).1 t ht).trans_lt hy0

private noncomputable def rateSign (c x : ℝ) : ℝ :=
  if 0 < x then -c else if x < 0 then c else 0

private lemma rateSign_pos {c x : ℝ} (hx : 0 < x) : rateSign c x = -c := by
  dsimp [rateSign]
  split_ifs
  rfl

private lemma rateSign_neg {c x : ℝ} (hx : x < 0) : rateSign c x = c := by
  dsimp [rateSign]
  split_ifs <;> [linarith; rfl]

private lemma rateSign_odd (c x : ℝ) : -rateSign c (-x) = rateSign c x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [rateSign_neg hx, rateSign_pos (neg_pos.mpr hx), neg_neg]
  · simp [rateSign]
  · rw [rateSign_pos hx, rateSign_neg (neg_lt_zero.mpr hx)]

private lemma rateSign_settling
    {c : ℝ} (hc : 0 < c) {y : ℝ → ℝ}
    (hy : IsSlidingSolution (fun _ x ↦ rateSign c x) {0} 0 y) :
    ∀ t ≥ |y 0| / c, y t = 0 := by
  have hpos : ∀ (_ : ℝ) x, 0 < x → rateSign c x ≤ 0 := fun _ x hx ↦ by
    rw [rateSign_pos hx]
    linarith
  have hneg : ∀ (_ : ℝ) x, x < 0 → 0 ≤ rateSign c x := fun _ x hx ↦ by
    rw [rateSign_neg hx]
    linarith
  have hpos_case : ∀ z : ℝ → ℝ,
      IsSlidingSolution (fun _ x ↦ rateSign c x) {0} 0 z → 0 < z 0 →
      z (z 0 / c) = 0 := by
    intro z hz hz0
    by_contra hzT_ne
    set T : ℝ := z 0 / c
    have hT_pos : 0 < T := div_pos hz0 hc
    have hz_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < z t := by
      intro t ht
      refine lt_of_le_of_ne (nonneg_of_signDissipative hneg hz hz0.le t ht.1) fun hzt0 ↦ hzT_ne ?_
      exact (signDissipative_bounds hpos hneg (hz.mono_time ht.1)).2 hzt0.symm T ht.2
    have hcont : ContinuousOn z (Set.Icc 0 T) := hz.1.mono Set.Icc_subset_Ici_self
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt z (-c) t := by
      intro t ht
      have hzt_pos : 0 < z t := hz_pos t ⟨ht.1.le, ht.2.le⟩
      rw [← rateSign_pos hzt_pos]
      exact hz.2 t ht.1 hzt_pos.ne'
    obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope z (fun _ ↦ -c) hT_pos hcont hderiv
    rw [sub_zero, eq_div_iff hT_pos.ne'] at hu
    have hcT : -c * T = -z 0 := by
      dsimp [T]
      field_simp [hc.ne']
    have hzT_pos : 0 < z T := hz_pos T ⟨hT_pos.le, le_rfl⟩
    linarith
  intro t ht
  rcases lt_trichotomy (y 0) 0 with hy0_neg | hy0_zero | hy0_pos
  · have hy_neg : IsSlidingSolution (fun _ x ↦ rateSign c x) {0} 0 (fun s ↦ -y s) :=
      odd_isSlidingSolution_zero (fun _ x ↦ rateSign_odd c x) hy
    have hT_eq : |y 0| / c = (-y 0) / c := by rw [abs_of_neg hy0_neg]
    have hnyT : -y (|y 0| / c) = 0 := hT_eq ▸ hpos_case (fun s ↦ -y s) hy_neg (neg_pos.mpr hy0_neg)
    have hyT : y (|y 0| / c) = 0 := neg_eq_zero.mp hnyT
    have hT_nonneg : 0 ≤ |y 0| / c := div_nonneg (abs_nonneg _) hc.le
    exact (signDissipative_bounds hpos hneg (hy.mono_time hT_nonneg)).2 hyT t ht
  · have hT_eq : |y 0| / c = 0 := by simp [hy0_zero]
    rw [hT_eq] at ht
    exact (signDissipative_bounds hpos hneg hy).2 hy0_zero t ht
  · have hT_eq : |y 0| / c = y 0 / c := by rw [abs_of_pos hy0_pos]
    have hyT : y (|y 0| / c) = 0 := hT_eq ▸ hpos_case y hy hy0_pos
    have hT_nonneg : 0 ≤ |y 0| / c := div_nonneg (abs_nonneg _) hc.le
    exact (signDissipative_bounds hpos hneg (hy.mono_time hT_nonneg)).2 hyT t ht

private lemma fixedTime_witness_pos_case
    {f : ℝ → ℝ → ℝ}
    (hf_pos : ∀ t x, 0 < x → f t x = -(1 + x) ^ 2)
    (hf_neg : ∀ t x, x < 0 → f t x = (1 - x) ^ 2)
    {y : ℝ → ℝ} (hy : IsSlidingSolution f {0} 0 y) (hy0 : 0 < y 0) :
    y 1 = 0 := by
  have hpos : ∀ t x, 0 < x → f t x ≤ 0 := fun t x hx ↦ by
    rw [hf_pos t x hx]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hneg : ∀ t x, x < 0 → 0 ≤ f t x := fun t x hx ↦ by
    rw [hf_neg t x hx]
    positivity
  by_contra hy1_ne
  have hy_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < y t := by
    intro t ht
    refine lt_of_le_of_ne (nonneg_of_signDissipative hneg hy hy0.le t ht.1) fun hyt0 ↦ hy1_ne ?_
    exact (signDissipative_bounds hpos hneg (hy.mono_time ht.1)).2 hyt0.symm 1 ht.2
  let g : ℝ → ℝ := fun t ↦ t + (1 + y t)⁻¹
  have hcont_g : ContinuousOn g (Set.Icc 0 1) := by
    refine continuousOn_id.add (ContinuousOn.inv₀ (continuousOn_const.add (hy.1.mono ?_)) ?_)
    · exact Set.Icc_subset_Ici_self
    · intro t ht
      linarith [hy_pos t ht]
  have hderiv_g : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 2 t := by
    intro t ht
    have hyt_pos : 0 < y t := hy_pos t ⟨ht.1.le, ht.2.le⟩
    have hyd : HasDerivAt y (-(1 + y t) ^ 2) t := by
      rw [← hf_pos t (y t) hyt_pos]
      exact hy.2 t ht.1 hyt_pos.ne'
    have h1y_ne : 1 + y t ≠ 0 := by linarith
    have hinv : HasDerivAt (fun s ↦ (1 + y s)⁻¹) (1 : ℝ) t := by
      have hraw := (hyd.const_add 1).inv h1y_ne
      have heq : -(-(1 + y t) ^ 2) / (1 + y t) ^ 2 = (1 : ℝ) := by
        field_simp [h1y_ne]
      rwa [heq] at hraw
    have hadd := (hasDerivAt_id' t).add hinv
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rwa [h2] at hadd
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (2 : ℝ)) zero_lt_one hcont_g hderiv_g
  have hg1 : g 1 < 2 := by
    have h1y1 : 1 < 1 + y 1 := by linarith [hy_pos 1 ⟨zero_le_one, le_rfl⟩]
    have hinv1 : (1 + y 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1y1
    dsimp [g]
    linarith
  have hg0 : 0 < g 0 := by
    have hinv0 : 0 < (1 + y 0)⁻¹ := inv_pos.mpr (by linarith)
    dsimp [g]
    linarith
  rw [sub_zero, div_one] at hc
  linarith

-- Positive non-vacuity witness for `PaperLib.Dynamics.IsGloballyFixedTimeStableOn` on `Set.univ`
-- with `Tmax = 1` (and hence for all weaker stability notions in the hierarchy).
example :
    IsGloballyFixedTimeStableOn
      (fun (_ : ℝ) (x : ℝ) ↦ if 0 < x then -(1 + x) ^ 2 else if x < 0 then (1 - x) ^ 2 else 0)
      Set.univ {0} 0 1 := by
  let f : ℝ → ℝ → ℝ :=
    fun _ x ↦ if 0 < x then -(1 + x) ^ 2 else if x < 0 then (1 - x) ^ 2 else 0
  have hf_pos : ∀ t x, 0 < x → f t x = -(1 + x) ^ 2 := fun _ x hx ↦ by
    dsimp [f]
    split_ifs
    rfl
  have hf_neg : ∀ t x, x < 0 → f t x = (1 - x) ^ 2 := fun _ x hx ↦ by
    dsimp [f]
    split_ifs <;> [linarith; rfl]
  have hpos : ∀ t x, 0 < x → f t x ≤ 0 := fun t x hx ↦ by
    rw [hf_pos t x hx]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hneg : ∀ t x, x < 0 → 0 ≤ f t x := fun t x hx ↦ by
    rw [hf_neg t x hx]
    positivity
  refine ⟨zero_lt_one, ⟨0, rfl⟩, isLocallyLyapunovStable_of_signDissipative hpos hneg 0,
    fun y hy _ ↦ ?_⟩
  rcases lt_trichotomy (y 0) 0 with hy0_neg | hy0_zero | hy0_pos
  · have hf_odd : ∀ t x, -f t (-x) = f t x := by
      intro t x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [hf_neg t x hx, hf_pos t (-x) (neg_pos.mpr hx)]
        ring
      · simp [f]
      · rw [hf_pos t x hx, hf_neg t (-x) (neg_lt_zero.mpr hx)]
        ring
    have hy1 : y 1 = 0 := neg_eq_zero.mp
      (fixedTime_witness_pos_case hf_pos hf_neg (odd_isSlidingSolution_zero hf_odd hy)
        (neg_pos.mpr hy0_neg))
    refine ⟨1, ⟨zero_le_one, by norm_num⟩, fun t ht ↦ ?_⟩
    exact (signDissipative_bounds hpos hneg (hy.mono_time zero_le_one)).2 hy1 t ht
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, fun t ht ↦ ?_⟩
    exact (signDissipative_bounds hpos hneg hy).2 hy0_zero t ht
  · have hy1 : y 1 = 0 := fixedTime_witness_pos_case hf_pos hf_neg hy hy0_pos
    refine ⟨1, ⟨zero_le_one, by norm_num⟩, fun t ht ↦ ?_⟩
    exact (signDissipative_bounds hpos hneg (hy.mono_time zero_le_one)).2 hy1 t ht

/-- Strict separation witness between local fixed-time stability and global fixed-time stability on
`Set.univ`: the discontinuous relay system `y' = -sign(y)` is locally fixed-time stable around `0`
with `Tmax = 1`, yet fails global fixed-time stability on `Set.univ` for every `Tmax > 0`. -/
theorem isLocallyFixedTimeStable_negSign_and_not_isGloballyFixedTimeStableOn_univ :
    IsLocallyFixedTimeStable
      (fun (_ : ℝ) (x : ℝ) ↦ if 0 < x then (-1 : ℝ) else if x < 0 then 1 else 0) {0} 0 1 ∧
    ∀ Tmax > 0, ¬ IsGloballyFixedTimeStableOn
      (fun (_ : ℝ) (x : ℝ) ↦ if 0 < x then (-1 : ℝ) else if x < 0 then 1 else 0)
      Set.univ {0} 0 Tmax := by
  let f : ℝ → ℝ → ℝ := fun _ x ↦ rateSign 1 x
  have hpos : ∀ t x, 0 < x → f t x ≤ 0 := fun _ x hx ↦ by
    dsimp [f]
    rw [rateSign_pos hx]
    norm_num
  have hneg : ∀ t x, x < 0 → 0 ≤ f t x := fun _ x hx ↦ by
    dsimp [f]
    rw [rateSign_neg hx]
    norm_num
  change IsLocallyFixedTimeStable f {0} 0 1 ∧
    ∀ Tmax > 0, ¬ IsGloballyFixedTimeStableOn f Set.univ {0} 0 Tmax
  constructor
  · refine ⟨zero_lt_one, ⟨0, rfl⟩, isLocallyLyapunovStable_of_signDissipative hpos hneg 0,
      1, zero_lt_one, fun y hy hy0 ↦ ?_⟩
    rw [infDist_singleton_zero] at hy0
    have hset : ∀ t ≥ |y 0| / 1, y t = 0 := rateSign_settling zero_lt_one hy
    have hle1 : |y 0| / 1 ≤ 1 := by linarith
    refine ⟨1, ⟨zero_le_one, by norm_num⟩, fun t ht ↦ ?_⟩
    exact hset t (hle1.trans ht)
  · intro Tmax _ hglob
    let y : ℝ → ℝ := fun t ↦ max 0 (Tmax + 1 - t)
    have hy_sol : IsSlidingSolution f {0} 0 y := by
      refine ⟨(continuous_const.max (continuous_const.sub continuous_id)).continuousOn,
        fun t _ hnt ↦ ?_⟩
      have hyt_pos : 0 < y t := by
        have hne : y t ≠ 0 := fun h ↦ hnt h
        exact lt_of_le_of_ne (le_max_left _ _) hne.symm
      have hlt : t < Tmax + 1 := by
        by_contra! hge
        have hmax0 : y t = 0 := max_eq_left (by linarith)
        linarith
      have hev : y =ᶠ[𝓝 t] fun s ↦ Tmax + 1 - s := by
        filter_upwards [eventually_lt_nhds hlt] with s hs
        exact max_eq_right (by linarith)
      have hd := (hasDerivAt_const t (Tmax + 1)).sub (hasDerivAt_id' t)
      rw [zero_sub] at hd
      dsimp [f]
      rw [rateSign_pos hyt_pos]
      exact hd.congr_of_eventuallyEq hev
    obtain ⟨tStar, ⟨_, htStar_le⟩, hmem⟩ := hglob.2.2.2 y hy_sol (fun _ _ ↦ Set.mem_univ _)
    have hyT : y Tmax ∈ ({0} : Set ℝ) := hmem Tmax (by linarith)
    have hyT_val : y Tmax = 1 := by
      dsimp [y]
      rw [max_eq_right (by linarith)]
      ring
    simp [hyT_val] at hyT

private lemma infDist_range_int (x : ℝ) :
    Metric.infDist x (Set.range (Int.cast : ℤ → ℝ)) = |x - round x| := by
  refine le_antisymm ?_ ?_
  · have hmem : (round x : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨round x, rfl⟩
    have h := Metric.infDist_le_dist_of_mem (x := x) hmem
    rwa [Real.dist_eq] at h
  · have h0 : (0 : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨(0 : ℤ), Int.cast_zero⟩
    rw [Metric.le_infDist ⟨0, h0⟩]
    rintro _ ⟨k, rfl⟩
    simpa [Real.dist_eq] using round_le x k

private lemma round_eq_of_abs_sub_lt {x : ℝ} {n : ℤ} (hx : |x - n| < 1 / 2) :
    round x = n := by
  rw [abs_lt] at hx
  exact round_eq_iff.2 ⟨by linarith, by linarith⟩

private lemma notMem_range_int_of_abs_sub {x : ℝ} {n : ℤ}
    (hne : x ≠ n) (hlt : |x - n| < 1 / 2) : x ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨k, rfl⟩
  have hkn : k ≠ n := fun h ↦ hne (congrArg Int.cast h)
  have habs : (1 : ℤ) ≤ |k - n| := Int.one_le_abs (sub_ne_zero.2 hkn)
  have habsR : (1 : ℝ) ≤ |(k : ℝ) - n| := by exact_mod_cast habs
  linarith

private lemma intCell_abs_sub_le
    {y : ℝ → ℝ}
    (hy : IsSlidingSolution
      (fun (_ : ℝ) (x : ℝ) ↦ rateSign ((2 : ℝ) ^ (-(Int.natAbs (round x) : ℤ))) (x - round x))
      (Set.range (Int.cast : ℤ → ℝ)) 0 y)
    {n : ℤ} (hy0 : |y 0 - n| < 1 / 4) :
    ∀ t ≥ 0, |y t - n| ≤ |y 0 - n| := by
  let f : ℝ → ℝ → ℝ :=
    fun _ x ↦ rateSign ((2 : ℝ) ^ (-(Int.natAbs (round x) : ℤ))) (x - round x)
  change IsSlidingSolution f (Set.range (Int.cast : ℤ → ℝ)) 0 y at hy
  let c : ℝ := (2 : ℝ) ^ (-(Int.natAbs n : ℤ))
  have hc_pos : 0 < c := by positivity
  intro t₂ ht₂
  by_contra! hgt
  set S : Set ℝ := Set.Icc 0 t₂ ∩ (fun t ↦ |y t - n|) ⁻¹' Set.Ici (1 / 3)
  have hcont_abs : ContinuousOn (fun t ↦ |y t - n|) (Set.Icc 0 t₂) :=
    ((hy.1.mono Set.Icc_subset_Ici_self).sub continuousOn_const).abs
  obtain ⟨t₁, ht₁_ge, ht₁_lt, hIcc_lt⟩ :
      ∃ t₁ ≥ 0, |y 0 - n| < |y t₁ - n| ∧ ∀ t ∈ Set.Icc (0 : ℝ) t₁, |y t - n| < 1 / 2 := by
    by_cases hS : S.Nonempty
    · have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
      have hS_closed : IsClosed S :=
        hcont_abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      set t₁ : ℝ := sInf S
      have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS hS_bdd
      have h13 : (1 : ℝ) / 3 ≤ |y t₁ - n| := ht₁_mem.2
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
        have h0' : (1 : ℝ) / 3 ≤ |y 0 - n| := h0 ▸ h13
        linarith
      have ht₁_le_third : |y t₁ - n| ≤ 1 / 3 := by
        let F : Set ℝ := Set.Icc 0 t₂ ∩ (fun t ↦ |y t - n|) ⁻¹' Set.Iic (1 / 3)
        have hF_closed : IsClosed F :=
          hcont_abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hsub : Set.Ico (0 : ℝ) t₁ ⊆ F := by
          intro t ht
          refine ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, ?_⟩
          by_contra hgt3
          have hge3 : (1 : ℝ) / 3 ≤ |y t - n| := by
            change ¬(|y t - n| ≤ 1 / 3) at hgt3
            linarith
          exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hge3⟩)
        have ht₁_cl : t₁ ∈ closure (Set.Ico (0 : ℝ) t₁) := by
          rw [closure_Ico ht₁_pos.ne]
          exact ⟨ht₁_mem.1.1, le_rfl⟩
        exact (closure_minimal hsub hF_closed ht₁_cl).2
      refine ⟨t₁, ht₁_mem.1.1, by linarith, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · linarith
      · have ht_notS : t ∉ S := fun htS ↦ hlt.not_ge (csInf_le hS_bdd htS)
        have hlt3 : |y t - n| < 1 / 3 := by
          by_contra! hge3
          exact ht_notS ⟨⟨ht.1, ht.2.trans ht₁_mem.1.2⟩, hge3⟩
        linarith
    · refine ⟨t₂, ht₂, hgt, fun t ht ↦ ?_⟩
      have ht_notS : t ∉ S := fun htS ↦ hS ⟨t, htS⟩
      have hlt3 : |y t - n| < 1 / 3 := by
        by_contra! hge3
        exact ht_notS ⟨ht, hge3⟩
      linarith
  let z : ℝ → ℝ := fun t ↦ y t - n
  have hcont_z : ContinuousOn z (Set.Icc 0 t₁) :=
    (hy.1.mono Set.Icc_subset_Ici_self).sub continuousOn_const
  have hz_up : z t₁ ≤ max 0 (z 0) := by
    refine upper_bound_on_Icc ht₁_ge hcont_z fun t ht hzt_pos ↦ ?_
    have hlt2 : |y t - n| < 1 / 2 := hIcc_lt t ⟨ht.1.le, ht.2.le⟩
    have hrnd : round (y t) = n := round_eq_of_abs_sub_lt hlt2
    have hnt : y t ∉ Set.range (Int.cast : ℤ → ℝ) :=
      notMem_range_int_of_abs_sub (sub_ne_zero.mp hzt_pos.ne') hlt2
    have hyd : HasDerivAt y (-c) t := by
      have hraw := hy.2 t ht.1 hnt
      have hf_eq : f t (y t) = -c := by
        dsimp [f, c]
        rw [hrnd]
        exact rateSign_pos hzt_pos
      rwa [hf_eq] at hraw
    exact ⟨-c, by linarith, hyd.sub_const (n : ℝ)⟩
  have hz_dn : -z t₁ ≤ max 0 (-z 0) := by
    refine upper_bound_on_Icc ht₁_ge hcont_z.neg fun t ht hnzt_pos ↦ ?_
    have hlt2 : |y t - n| < 1 / 2 := hIcc_lt t ⟨ht.1.le, ht.2.le⟩
    have hrnd : round (y t) = n := round_eq_of_abs_sub_lt hlt2
    have hyt_lt : y t - n < 0 := neg_pos.mp hnzt_pos
    have hnt : y t ∉ Set.range (Int.cast : ℤ → ℝ) :=
      notMem_range_int_of_abs_sub (sub_ne_zero.mp hyt_lt.ne) hlt2
    have hyd : HasDerivAt y c t := by
      have hraw := hy.2 t ht.1 hnt
      have hf_eq : f t (y t) = c := by
        dsimp [f, c]
        rw [hrnd]
        exact rateSign_neg hyt_lt
      rwa [hf_eq] at hraw
    exact ⟨-c, by linarith, (hyd.sub_const (n : ℝ)).neg⟩
  have hle : |y t₁ - n| ≤ |y 0 - n| := by
    change |z t₁| ≤ |z 0|
    rw [abs_le]
    have h1 : max 0 (-z 0) ≤ |z 0| := max_le (abs_nonneg _) (neg_le_abs _)
    have h2 : max 0 (z 0) ≤ |z 0| := max_le (abs_nonneg _) (le_abs_self _)
    exact ⟨by linarith, by linarith⟩
  linarith

/-- Strict separation witness between local finite-time stability and local fixed-time stability:
on `ℝ` relative to `Γ = Set.range (Int.cast : ℤ → ℝ)`, a piecewise-constant feedback whose
convergence rate `2 ^ (-Int.natAbs (round x))` decays across integer cells is locally finite-time
stable yet fails local fixed-time stability for every `Tmax > 0`. -/
theorem isLocallyFiniteTimeStable_not_isLocallyFixedTimeStable :
    IsLocallyFiniteTimeStable
      (fun (_ : ℝ) (x : ℝ) ↦
        let n : ℤ := round x
        let c : ℝ := (2 : ℝ) ^ (-(Int.natAbs n : ℤ))
        if (n : ℝ) < x then -c else if x < (n : ℝ) then c else 0)
      (Set.range (Int.cast : ℤ → ℝ)) 0 ∧
    ∀ Tmax > 0, ¬ IsLocallyFixedTimeStable
      (fun (_ : ℝ) (x : ℝ) ↦
        let n : ℤ := round x
        let c : ℝ := (2 : ℝ) ^ (-(Int.natAbs n : ℤ))
        if (n : ℝ) < x then -c else if x < (n : ℝ) then c else 0)
      (Set.range (Int.cast : ℤ → ℝ)) 0 Tmax := by
  let Γ : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
  let f : ℝ → ℝ → ℝ :=
    fun _ x ↦ rateSign ((2 : ℝ) ^ (-(Int.natAbs (round x) : ℤ))) (x - round x)
  have hf_eq : (fun (_ : ℝ) (x : ℝ) ↦
      let n : ℤ := round x
      let c : ℝ := (2 : ℝ) ^ (-(Int.natAbs n : ℤ))
      if (n : ℝ) < x then -c else if x < (n : ℝ) then c else 0) = f := by
    ext _ x
    dsimp [f, rateSign]
    rcases lt_trichotomy (round x : ℝ) x with hx | hx | hx
    · have h1 : 0 < x - (round x : ℝ) := sub_pos.mpr hx
      simp [hx, h1]
    · have h1 : ¬ ((round x : ℝ) < x) := hx.not_lt
      have h2 : ¬ (x < (round x : ℝ)) := hx.symm.not_lt
      have h3 : ¬ (0 < x - (round x : ℝ)) := by linarith
      have h4 : ¬ (x - (round x : ℝ) < 0) := by linarith
      simp [h1, h2, h3, h4]
    · have h1 : ¬ ((round x : ℝ) < x) := hx.not_gt
      have h2 : ¬ (0 < x - (round x : ℝ)) := by linarith
      have h3 : x - (round x : ℝ) < 0 := sub_lt_zero.mpr hx
      simp [h1, hx, h2, h3]
  rw [hf_eq]
  have h0 : (0 : ℝ) ∈ Γ := ⟨(0 : ℤ), Int.cast_zero⟩
  have hLyap : IsLocallyLyapunovStable f Γ 0 := by
    refine ⟨⟨0, h0⟩, fun ε hε ↦ ?_⟩
    refine ⟨min ε (1 / 4), lt_min hε (by norm_num), fun y hy hy0 t ht ↦ ?_⟩
    rw [infDist_range_int] at hy0
    have hy0' : |y 0 - round (y 0)| < 1 / 4 := hy0.trans_le (min_le_right _ _)
    have hle := intCell_abs_sub_le hy hy0' t ht
    have hmem : (round (y 0) : ℝ) ∈ Γ := ⟨round (y 0), rfl⟩
    have hdist_le : Metric.infDist (y t) Γ ≤ |y t - round (y 0)| := by
      have h := Metric.infDist_le_dist_of_mem (x := y t) hmem
      rwa [Real.dist_eq] at h
    exact hdist_le.trans_lt (hle.trans_lt (hy0.trans_le (min_le_left _ _)))
  constructor
  · refine ⟨⟨0, h0⟩, hLyap, 1 / 4, by norm_num,
      fun x ↦ (2 : ℝ) ^ Int.natAbs (round x) * |x - round x|,
      fun x ↦ by positivity, ?_, fun y hy hy0 ↦ ?_⟩
    · intro x hx
      rw [infDist_range_int] at hx
      set n : ℤ := round x
      refine ⟨(2 : ℝ) ^ Int.natAbs n, by positivity, 1 / 4, by norm_num, fun z hzx ↦ ?_⟩
      rw [Real.dist_eq] at hzx
      have hzn : |z - n| < 1 / 2 := by
        calc
          |z - n| = |(z - x) + (x - n)| := by ring_nf
          _ ≤ |z - x| + |x - n| := abs_add_le _ _
          _ < 1 / 4 + 1 / 4 := add_lt_add hzx hx
          _ = 1 / 2 := by norm_num
      have hrnd : round z = n := round_eq_of_abs_sub_lt hzn
      have hzn_le : |z - n| ≤ 1 := by linarith
      dsimp only
      rw [hrnd]
      exact mul_le_of_le_one_right (by positivity) hzn_le
    · rw [infDist_range_int] at hy0
      set n : ℤ := round (y 0)
      set c : ℝ := (2 : ℝ) ^ (-(Int.natAbs n : ℤ))
      have hc_pos : 0 < c := by positivity
      let z : ℝ → ℝ := fun t ↦ y t - n
      have hz_sol : IsSlidingSolution (fun _ u ↦ rateSign c u) {0} 0 z := by
        refine ⟨hy.1.sub continuousOn_const, fun t ht hnt ↦ ?_⟩
        have hle := intCell_abs_sub_le hy hy0 t ht.le
        have hlt2 : |y t - n| < 1 / 2 := by linarith
        have hrnd : round (y t) = n := round_eq_of_abs_sub_lt hlt2
        have hntΓ : y t ∉ Γ :=
          notMem_range_int_of_abs_sub (sub_ne_zero.mp fun h ↦ hnt h) hlt2
        have hyd := hy.2 t ht hntΓ
        have hf_eq' : f t (y t) = rateSign c (z t) := by
          dsimp [f, c, z]
          rw [hrnd]
        rw [hf_eq'] at hyd
        exact hyd.sub_const (n : ℝ)
      have hT_eq : |z 0| / c = (2 : ℝ) ^ Int.natAbs n * |y 0 - n| := by
        dsimp [z, c]
        rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
      have hset := rateSign_settling hc_pos hz_sol
      rw [hT_eq] at hset
      dsimp only
      rw [zero_add]
      refine ⟨⟨n, ?_⟩, fun t ht ↦ ⟨n, ?_⟩⟩
      · exact (sub_eq_zero.mp (hset _ le_rfl)).symm
      · exact (sub_eq_zero.mp (hset t ht)).symm
  · intro Tmax hTmax ⟨_, _, _, r, hr, hfix⟩
    set d : ℝ := min (r / 2) (1 / 4)
    have hd_pos : 0 < d := lt_min (half_pos hr) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt (Tmax / d)
    have hn_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hTmax_lt : Tmax < (2 : ℝ) ^ n * d := by
      have h1 : Tmax / d < (2 : ℝ) ^ n := hn.trans hn_pow
      exact (div_lt_iff₀ hd_pos).mp h1
    let c : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    have hc_pos : 0 < c := by positivity
    let x₀ : ℝ := (n : ℝ) + d
    let y : ℝ → ℝ := fun t ↦ max (n : ℝ) (x₀ - c * t)
    have hy_bnd : ∀ t ≥ 0, (n : ℝ) ≤ y t ∧ y t ≤ (n : ℝ) + 1 / 4 := by
      intro t ht
      refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
      have hct : 0 ≤ c * t := mul_nonneg hc_pos.le ht
      have hd14 : d ≤ 1 / 4 := min_le_right _ _
      dsimp [x₀]
      linarith
    have hy_rnd : ∀ t ≥ 0, round (y t) = (n : ℤ) := by
      intro t ht
      obtain ⟨h1, h2⟩ := hy_bnd t ht
      refine round_eq_of_abs_sub_lt (abs_lt.mpr ?_)
      rw [Int.cast_natCast]
      exact ⟨by linarith, by linarith⟩
    have hy_sol : IsSlidingSolution f Γ 0 y := by
      have hcont_y : Continuous y :=
        continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
      refine ⟨hcont_y.continuousOn, fun t ht hnt ↦ ?_⟩
      have hne : y t ≠ (n : ℝ) := fun h ↦ hnt ⟨(n : ℤ), h.symm⟩
      have hgt : (n : ℝ) < y t := lt_of_le_of_ne (hy_bnd t ht.le).1 hne.symm
      have hlt : c * t < x₀ - n := by
        by_contra! hge
        have hmax : y t = n := max_eq_left (by linarith)
        exact hne hmax
      have hev : y =ᶠ[𝓝 t] fun s ↦ x₀ - c * s := by
        have ht_lt : t < (x₀ - n) / c := (lt_div_iff₀' hc_pos).mpr hlt
        filter_upwards [eventually_lt_nhds ht_lt] with s hs
        have hcs : c * s < x₀ - n := (lt_div_iff₀' hc_pos).mp hs
        exact max_eq_right (by linarith)
      have hd : HasDerivAt (fun s ↦ x₀ - c * s) (-c) t := by
        have hsub := (hasDerivAt_const t x₀).sub ((hasDerivAt_id' t).const_mul c)
        rw [zero_sub, mul_one] at hsub
        exact hsub
      have hf_eq' : f t (y t) = -c := by
        dsimp [f]
        rw [hy_rnd t ht.le, Int.natAbs_natCast]
        exact rateSign_pos (sub_pos.mpr hgt)
      rw [hf_eq']
      exact hd.congr_of_eventuallyEq hev
    have hy0_lt : Metric.infDist (y 0) Γ < r := by
      have hy0_eq : y 0 = x₀ := by
        dsimp [y, x₀]
        rw [mul_zero, sub_zero]
        exact max_eq_right (by linarith)
      rw [hy0_eq]
      have hmem : ((n : ℤ) : ℝ) ∈ Γ := ⟨(n : ℤ), rfl⟩
      have hdist : Metric.infDist x₀ Γ ≤ d := by
        have h := Metric.infDist_le_dist_of_mem (x := x₀) hmem
        rw [Real.dist_eq, Int.cast_natCast, add_sub_cancel_left, abs_of_pos hd_pos] at h
        exact h
      exact hdist.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
    obtain ⟨tStar, ⟨_, htStar_le⟩, hmem⟩ := hfix y hy_sol hy0_lt
    have hyT_mem : y Tmax ∈ Γ := hmem Tmax (by linarith)
    have hcT_lt : c * Tmax < d := by
      dsimp [c]
      rw [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity)]
      exact hTmax_lt
    have hyT_gt : (n : ℝ) < y Tmax :=
      lt_max_of_lt_right (by change (n : ℝ) < ((n : ℝ) + d) - c * Tmax; linarith)
    have hyT_le : y Tmax ≤ (n : ℝ) + 1 / 4 := (hy_bnd Tmax hTmax.le).2
    have hyT_notMem : y Tmax ∉ Γ := by
      refine notMem_range_int_of_abs_sub (n := (n : ℤ)) ?_ (abs_lt.mpr ?_)
      · rw [Int.cast_natCast]
        exact hyT_gt.ne'
      · rw [Int.cast_natCast]
        exact ⟨by linarith, by linarith⟩
    exact hyT_notMem hyT_mem

private lemma exp_mul_eq_of_hasDerivAt_neg
    {z : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hcont : ContinuousOn z (Set.Icc 0 T))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) T, HasDerivAt z (-z u) u) :
    Real.exp T * z T = z 0 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp u * z u
  have hcont_g : ContinuousOn g (Set.Icc 0 T) :=
    Real.continuous_exp.continuousOn.mul hcont
  have hderiv_g : ∀ u ∈ Set.Ioo (0 : ℝ) T, HasDerivAt g 0 u := by
    intro u hu
    have hprod := (Real.hasDerivAt_exp u).mul (hderiv u hu)
    have heq : Real.exp u * z u + Real.exp u * -z u = 0 := by ring
    rwa [heq] at hprod
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hT hcont_g hderiv_g
  rw [sub_zero] at hc
  have hgT0 : g T = g 0 := sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right hT.ne')
  dsimp [g] at hgT0
  rwa [Real.exp_zero, one_mul] at hgT0

private lemma linearNeg_sliding_eq
    {y : ℝ → ℝ} (hy : IsSlidingSolution (fun (_ : ℝ) (x : ℝ) ↦ -x) {0} 0 y) :
    ∀ t ≥ 0, y t = y 0 * Real.exp (-t) := by
  have hpos : ∀ (_ : ℝ) (x : ℝ), 0 < x → -x ≤ 0 := fun _ _ hx ↦ neg_nonpos.mpr hx.le
  have hneg : ∀ (_ : ℝ) (x : ℝ), x < 0 → 0 ≤ -x := fun _ _ hx ↦ neg_nonneg.mpr hx.le
  have hzero_case : ∀ z : ℝ → ℝ,
      IsSlidingSolution (fun (_ : ℝ) (x : ℝ) ↦ -x) {0} 0 z → 0 < z 0 →
      ∀ t ≥ 0, z t = z 0 * Real.exp (-t) := by
    intro z hz hz0 t ht
    have hz_pos : ∀ s ≥ 0, 0 < z s := by
      intro s hs
      refine lt_of_le_of_ne (nonneg_of_signDissipative hneg hz hz0.le s hs) fun hzs0 ↦ ?_
      set S : Set ℝ := Set.Icc 0 s ∩ z ⁻¹' {0}
      have hS_ne : S.Nonempty := ⟨s, ⟨hs, le_rfl⟩, hzs0.symm⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
      have hS_closed : IsClosed S :=
        (hz.1.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      set tStar : ℝ := sInf S
      have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by
        have hz0_eq : z 0 = 0 := h0 ▸ htStar_mem.2
        linarith
      have hmul := exp_mul_eq_of_hasDerivAt_neg htStar_pos
        (hz.1.mono fun _ hx ↦ hx.1)
        fun u hu ↦ by
          have hzu_ne : z u ≠ 0 := fun hzu0 ↦
            hu.2.not_ge (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans htStar_mem.1.2⟩, hzu0⟩)
          exact hz.2 u hu.1 hzu_ne
      have hzt : z tStar = 0 := htStar_mem.2
      rw [hzt, mul_zero] at hmul
      linarith
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hmul := exp_mul_eq_of_hasDerivAt_neg ht_pos (hz.1.mono Set.Icc_subset_Ici_self)
        fun u hu ↦ hz.2 u hu.1 (hz_pos u hu.1.le).ne'
      rw [Real.exp_neg, eq_mul_inv_iff_mul_eq₀ (Real.exp_pos t).ne', mul_comm, hmul]
  intro t ht
  rcases lt_trichotomy (y 0) 0 with hy0_neg | hy0_zero | hy0_pos
  · have hy_neg : IsSlidingSolution (fun (_ : ℝ) (x : ℝ) ↦ -x) {0} 0 (fun s ↦ -y s) :=
      odd_isSlidingSolution_zero (fun _ _ ↦ neg_neg _) hy
    have hny := hzero_case (fun s ↦ -y s) hy_neg (neg_pos.mpr hy0_neg) t ht
    linarith
  · have hyt : y t = 0 := (signDissipative_bounds hpos hneg hy).2 hy0_zero t ht
    rw [hyt, hy0_zero, zero_mul]
  · exact hzero_case y hy hy0_pos t ht

/-- Strict separation witness between local asymptotic stability and local finite-time stability:
the linear system `y' = -y` on `ℝ` is locally asymptotically stable around `0`, yet fails local
finite-time stability. -/
theorem isLocallyAsymptoticallyStable_linearNeg_and_not_isLocallyFiniteTimeStable :
    IsLocallyAsymptoticallyStable (fun (_ : ℝ) (x : ℝ) ↦ -x) {0} 0 ∧
    ¬ IsLocallyFiniteTimeStable (fun (_ : ℝ) (x : ℝ) ↦ -x) {0} 0 := by
  let f : ℝ → ℝ → ℝ := fun _ x ↦ -x
  have hpos : ∀ t x, 0 < x → f t x ≤ 0 := fun _ _ hx ↦ neg_nonpos.mpr hx.le
  have hneg : ∀ t x, x < 0 → 0 ≤ f t x := fun _ _ hx ↦ neg_nonneg.mpr hx.le
  constructor
  · refine ⟨isLocallyLyapunovStable_of_signDissipative hpos hneg 0, 1, zero_lt_one,
      fun y hy _ ↦ ?_⟩
    have hev : (fun t ↦ Metric.infDist (y t) {0}) =ᶠ[Filter.atTop]
        fun t ↦ |y 0| * Real.exp (-t) := by
      refine Filter.eventually_atTop.2 ⟨0, fun t ht ↦ ?_⟩
      dsimp only
      rw [infDist_singleton_zero, linearNeg_sliding_eq hy t ht, abs_mul,
        abs_of_pos (Real.exp_pos (-t))]
    have htend : Filter.Tendsto (fun t ↦ |y 0| * Real.exp (-t)) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
    exact htend.congr' hev.symm
  · rintro ⟨_, _, r, hr, T, _, _, hreach⟩
    let y : ℝ → ℝ := fun t ↦ (r / 2) * Real.exp (-t)
    have hy_sol : IsSlidingSolution f {0} 0 y := by
      refine (IsClassicalSolution.isSlidingSolution ⟨?_, fun t _ ↦ ?_⟩ {0})
      · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      · have hd := (hasDerivAt_neg t).exp.const_mul (r / 2)
        have heq : (r / 2) * (Real.exp (-t) * (-1 : ℝ)) = f t (y t) := by
          dsimp [f, y]
          ring
        rwa [heq] at hd
    have hy0_lt : Metric.infDist (y 0) {0} < r := by
      rw [infDist_singleton_zero]
      have hy0_eq : y 0 = r / 2 := by simp [y]
      rw [hy0_eq, abs_of_pos (half_pos hr)]
      linarith
    have hyT_mem := (hreach y hy_sol hy0_lt).1
    have hyT_pos : 0 < y (0 + T (y 0)) := mul_pos (half_pos hr) (Real.exp_pos _)
    simp only [Set.mem_singleton_iff] at hyT_mem
    linarith

/-- Strict separation witness between local Lyapunov stability and local asymptotic stability:
the trivial system `y' = 0` on `ℝ` is locally Lyapunov stable around `0`, yet fails local
asymptotic stability. -/
theorem isLocallyLyapunovStable_zero_and_not_isLocallyAsymptoticallyStable :
    IsLocallyLyapunovStable (fun (_ _ : ℝ) ↦ (0 : ℝ)) {0} 0 ∧
    ¬ IsLocallyAsymptoticallyStable (fun (_ _ : ℝ) ↦ (0 : ℝ)) {0} 0 := by
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  refine ⟨isLocallyLyapunovStable_of_signDissipative (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) 0,
    ?_⟩
  rintro ⟨_, r, hr, hattr⟩
  let y : ℝ → ℝ := fun _ ↦ r / 2
  have hy_sol : IsSlidingSolution f {0} 0 y :=
    (IsClassicalSolution.isSlidingSolution
      ⟨continuousOn_const, fun t _ ↦ hasDerivAt_const t (r / 2)⟩ {0})
  have hy0_lt : Metric.infDist (y 0) {0} < r := by
    rw [infDist_singleton_zero, abs_of_pos (half_pos hr)]
    linarith
  have htend := hattr y hy_sol hy0_lt
  have hconst : (fun t ↦ Metric.infDist (y t) {0}) = fun _ ↦ r / 2 := by
    ext t
    rw [infDist_singleton_zero, abs_of_pos (half_pos hr)]
  rw [hconst] at htend
  have hzero : r / 2 = 0 := (tendsto_nhds_unique htend tendsto_const_nhds).symm
  linarith

/-- Negative witness for local Lyapunov stability: the exponentially unstable system `y' = y` on
`ℝ` is not locally Lyapunov stable around `0`. -/
theorem not_isLocallyLyapunovStable_linearPos :
    ¬ IsLocallyLyapunovStable (fun (_ : ℝ) (x : ℝ) ↦ x) {0} 0 := by
  intro hstab
  obtain ⟨δ, hδ, hbound⟩ := hstab.2 1 zero_lt_one
  let c : ℝ := min (δ / 2) 1
  have hc_pos : 0 < c := lt_min (half_pos hδ) zero_lt_one
  let y : ℝ → ℝ := fun t ↦ c * Real.exp t
  have hy_sol : IsSlidingSolution (fun (_ : ℝ) (x : ℝ) ↦ x) {0} 0 y := by
    refine IsClassicalSolution.isSlidingSolution
      ⟨(continuous_const.mul Real.continuous_exp).continuousOn, fun t _ ↦ ?_⟩ {0}
    exact (Real.hasDerivAt_exp t).const_mul c
  have hy0_lt : Metric.infDist (y 0) {0} < δ := by
    rw [infDist_singleton_zero]
    have hy0_eq : y 0 = c := by simp [y]
    rw [hy0_eq, abs_of_pos hc_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt := hbound y hy_sol hy0_lt (1 / c) (div_pos zero_lt_one hc_pos).le
  rw [infDist_singleton_zero] at hlt
  have hexp : 1 / c + 1 ≤ Real.exp (1 / c) := Real.add_one_le_exp (1 / c)
  have hy_ge : 1 + c ≤ y (1 / c) := by
    dsimp [y]
    calc
      1 + c = c * (1 / c + 1) := by field_simp [hc_pos.ne']
      _ ≤ c * Real.exp (1 / c) := mul_le_mul_of_nonneg_left hexp hc_pos.le
  have hy_abs : 1 + c ≤ |y (1 / c)| := hy_ge.trans (le_abs_self _)
  linarith

end Witnesses

end PaperLib.Dynamics

end
