module

public import PaperLib.Dynamics.Nonautonomous.PredefinedTimeStability.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Domain-Relative Predefined-Time Stability

Domain-relative Lyapunov, asymptotic, finite-time, fixed-time, and predefined-time stability
predicates for nonautonomous differential equations $y' = f(t, y)$ and Filippov sliding-mode
trajectories evolving inside a domain $D \subseteq E$ relative to a target set $\Gamma \subseteq E$
in a real normed space $E$:

1. **Domain-relative local stability predicates**:
   - Local Lyapunov stability on $D$ (`PaperLib.Dynamics.IsLocallyLyapunovStableOn`).
   - Local asymptotic stability on $D$ (`PaperLib.Dynamics.IsLocallyAsymptoticallyStableOn`).
   - Local finite-time stability on $D$ with locally bounded settling time
     (`PaperLib.Dynamics.IsLocallyFiniteTimeStableOn`).
   - Local fixed-time stability on $D$ with uniform settling-time bound $T_{\max} > 0$
     (`PaperLib.Dynamics.IsLocallyFixedTimeStableOn`).
2. **Domain-relative global fixed-time and predefined-time stability**:
   - Global finite-time stability on $D$ (`PaperLib.Dynamics.IsGloballyFiniteTimeStableOn`).
   - Global fixed-time stability on $D$ (`PaperLib.Dynamics.IsGloballyFixedTimeStableDomain`).
   - Strong predefined-time stability on $D$ (`PaperLib.Dynamics.IsPredefinedTimeStableOn`),
     requiring global fixed-time stability on $D$ with uniform settling time $T_{\max} = T_c$ for
     every prescribed time constant $T_c > 0$.
3. **Global-space bridges and structural implication hierarchy**:
   - Equivalence with ambient-space predicates when $D = \mathrm{univ}$
     (`PaperLib.Dynamics.isLocallyLyapunovStableOn_univ_iff`,
     `PaperLib.Dynamics.isLocallyAsymptoticallyStableOn_univ_iff`,
     `PaperLib.Dynamics.isLocallyFiniteTimeStableOn_univ_iff`,
     `PaperLib.Dynamics.isLocallyFixedTimeStableOn_univ_iff`,
     `PaperLib.Dynamics.isGloballyFixedTimeStableDomain_univ_iff`) and embedding from
     `PaperLib.Dynamics.IsGloballyFixedTimeStableOn`.
   - Full implication hierarchy from predefined-time and global fixed-time stability on $D$ down
     to local fixed-time, global/local finite-time, local asymptotic, and local Lyapunov
     stability on $D$.
4. **Time-rescaling construction and non-vacuity**:
   - General time-rescaling theorem converting any globally fixed-time stable system on
     `Set.univ` with settling-time bound $1$ into a strongly predefined-time stable parameterized
     family on any domain $D \subseteq E$
     (`PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isPredefinedTimeStableOn_timeRescaled`),
     illustrated on $\mathbb{R}$ by an explicit superlinear-quadratic sliding-mode example.

## Main definitions

- `PaperLib.Dynamics.IsLocallyLyapunovStableOn`,
  `PaperLib.Dynamics.IsLocallyAsymptoticallyStableOn`,
  `PaperLib.Dynamics.IsLocallyFiniteTimeStableOn`,
  `PaperLib.Dynamics.IsLocallyFixedTimeStableOn`,
  `PaperLib.Dynamics.IsGloballyFiniteTimeStableOn`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableDomain`,
  `PaperLib.Dynamics.IsPredefinedTimeStableOn`.

## Main results

- `PaperLib.Dynamics.isLocallyLyapunovStableOn_def`,
  `PaperLib.Dynamics.isLocallyLyapunovStableOn_iff`,
  `PaperLib.Dynamics.IsLocallyLyapunovStableOn.nonempty`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStableOn_def`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStableOn_iff`,
  `PaperLib.Dynamics.IsLocallyAsymptoticallyStableOn.nonempty`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStableOn_def`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStableOn_iff`,
  `PaperLib.Dynamics.isLocallyFixedTimeStableOn_def`,
  `PaperLib.Dynamics.isLocallyFixedTimeStableOn_iff`,
  `PaperLib.Dynamics.isGloballyFiniteTimeStableOn_def`,
  `PaperLib.Dynamics.isGloballyFiniteTimeStableOn_iff`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableDomain_def`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableDomain_iff`,
  `PaperLib.Dynamics.isPredefinedTimeStableOn_def`,
  `PaperLib.Dynamics.isPredefinedTimeStableOn_iff`.
- `PaperLib.Dynamics.isLocallyLyapunovStableOn_univ_iff`,
  `PaperLib.Dynamics.isLocallyAsymptoticallyStableOn_univ_iff`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStableOn_univ_iff`,
  `PaperLib.Dynamics.isLocallyFixedTimeStableOn_univ_iff`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableDomain_univ_iff`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isGloballyFixedTimeStableDomain`.
- `PaperLib.Dynamics.IsGloballyFixedTimeStableDomain.isLocallyFixedTimeStableOn`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableDomain.isGloballyFiniteTimeStableOn`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStableOn_of_isLocallyFixedTimeStableOn`,
  `PaperLib.Dynamics.IsLocallyFiniteTimeStableOn.isLocallyAsymptoticallyStableOn`,
  `PaperLib.Dynamics.IsLocallyFixedTimeStableOn.isLocallyAsymptoticallyStableOn`,
  `PaperLib.Dynamics.IsGloballyFixedTimeStableDomain.isLocallyAsymptoticallyStableOn`,
  `PaperLib.Dynamics.IsPredefinedTimeStableOn.isLocallyFixedTimeStableOn`,
  `PaperLib.Dynamics.IsPredefinedTimeStableOn.isLocallyFiniteTimeStableOn`,
  `PaperLib.Dynamics.IsPredefinedTimeStableOn.isLocallyAsymptoticallyStableOn`.
- `PaperLib.Dynamics.IsGloballyFixedTimeStableOn.isPredefinedTimeStableOn_timeRescaled`.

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

/-! ### 1. Domain-Relative Local Stability Predicates -/

section LocalDomainStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `Γ : Set E` is locally Lyapunov stable on a domain `D : Set E` for `y' = f t y` from
initial time `t₀ : ℝ` if `Γ` is nonempty and for every `ε > 0` there exists `δ > 0` such that
every sliding-mode solution remaining in `D` for all `t ≥ t₀` and starting within distance `< δ`
of `Γ` stays within distance `< ε` of `Γ` for all `t ≥ t₀`. -/
@[expose] def IsLocallyLyapunovStableOn (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) : Prop :=
  Γ.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
    (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < δ → ∀ t ≥ t₀, Metric.infDist (y t) Γ < ε

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyLyapunovStableOn`. -/
theorem isLocallyLyapunovStableOn_def (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) :
    IsLocallyLyapunovStableOn f D Γ t₀ =
      (Γ.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
        (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < δ → ∀ t ≥ t₀, Metric.infDist (y t) Γ < ε) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyLyapunovStableOn`. -/
@[grind =]
theorem isLocallyLyapunovStableOn_iff {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ} :
    IsLocallyLyapunovStableOn f D Γ t₀ ↔
      Γ.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
        (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < δ → ∀ t ≥ t₀, Metric.infDist (y t) Γ < ε :=
  Iff.rfl

/-- Local Lyapunov stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyLyapunovStableOn.nonempty
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyLyapunovStableOn f D Γ t₀) : Γ.Nonempty :=
  h.1

/-- Shrinking the domain `D₁ ⊆ D₂` preserves local Lyapunov stability. -/
theorem IsLocallyLyapunovStableOn.mono_domain
    {f : ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyLyapunovStableOn f D₂ Γ t₀) (hsub : D₁ ⊆ D₂) :
    IsLocallyLyapunovStableOn f D₁ Γ t₀ := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun y hy hyD₁ hy0 t ht ↦ hstab y hy (fun s hs ↦ hsub (hyD₁ s hs)) hy0 t ht⟩

/-- A set `Γ : Set E` is locally asymptotically stable on a domain `D : Set E` for `y' = f t y`
from initial time `t₀ : ℝ` if it is locally Lyapunov stable on `D` (in particular nonempty) and
there exists `r > 0` such that every sliding-mode solution remaining in `D` for all `t ≥ t₀` and
starting within distance `< r` of `Γ` satisfies `Metric.infDist (y t) Γ → 0` as `t → ∞`. -/
@[expose] def IsLocallyAsymptoticallyStableOn (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) : Prop :=
  IsLocallyLyapunovStableOn f D Γ t₀ ∧
    ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
      (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < r →
      Filter.Tendsto (fun t ↦ Metric.infDist (y t) Γ) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyAsymptoticallyStableOn`. -/
theorem isLocallyAsymptoticallyStableOn_def (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) :
    IsLocallyAsymptoticallyStableOn f D Γ t₀ =
      (IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < r →
          Filter.Tendsto (fun t ↦ Metric.infDist (y t) Γ) Filter.atTop (𝓝 0)) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyAsymptoticallyStableOn`. -/
@[grind =]
theorem isLocallyAsymptoticallyStableOn_iff {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ} :
    IsLocallyAsymptoticallyStableOn f D Γ t₀ ↔
      IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < r →
          Filter.Tendsto (fun t ↦ Metric.infDist (y t) Γ) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Local asymptotic stability on `D` implies local Lyapunov stability on `D`. -/
theorem IsLocallyAsymptoticallyStableOn.isLocallyLyapunovStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyAsymptoticallyStableOn f D Γ t₀) :
    IsLocallyLyapunovStableOn f D Γ t₀ :=
  h.1

/-- Local asymptotic stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyAsymptoticallyStableOn.nonempty
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyAsymptoticallyStableOn f D Γ t₀) : Γ.Nonempty :=
  h.1.1

/-- Shrinking the domain `D₁ ⊆ D₂` preserves local asymptotic stability. -/
theorem IsLocallyAsymptoticallyStableOn.mono_domain
    {f : ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyAsymptoticallyStableOn f D₂ Γ t₀) (hsub : D₁ ⊆ D₂) :
    IsLocallyAsymptoticallyStableOn f D₁ Γ t₀ := by
  obtain ⟨hLyap, r, hr, hattr⟩ := h
  exact ⟨hLyap.mono_domain hsub, r, hr,
    fun y hy hyD₁ hy0 ↦ hattr y hy (fun s hs ↦ hsub (hyD₁ s hs)) hy0⟩

/-- A set `Γ : Set E` is locally finite-time stable on a domain `D : Set E` for `y' = f t y`
from initial time `t₀ : ℝ` if `Γ` is nonempty, `Γ` is locally Lyapunov stable on `D`, and there
exist `r > 0` and a nonnegative settling-time function `T : E → ℝ` locally bounded on
`{x ∈ D | Metric.infDist x Γ < r}` such that every sliding-mode solution remaining in `D` for all
`t ≥ t₀` and starting within distance `< r` of `Γ` reaches `Γ` at `t₀ + T (y t₀)` and remains in
`Γ` for all `t ≥ t₀ + T (y t₀)`. -/
@[expose] def IsLocallyFiniteTimeStableOn (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) : Prop :=
  Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
    ∃ r > 0, ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
      (∀ x ∈ D, Metric.infDist x Γ < r → ∃ M > 0, ∃ ρ > 0, ∀ z ∈ D, dist z x < ρ → T z ≤ M) ∧
      (∀ y, IsSlidingSolution f Γ t₀ y → (∀ t ≥ t₀, y t ∈ D) →
        Metric.infDist (y t₀) Γ < r →
        y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ)

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyFiniteTimeStableOn`. -/
theorem isLocallyFiniteTimeStableOn_def (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) :
    IsLocallyFiniteTimeStableOn f D Γ t₀ =
      (Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ r > 0, ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
          (∀ x ∈ D, Metric.infDist x Γ < r → ∃ M > 0, ∃ ρ > 0, ∀ z ∈ D, dist z x < ρ → T z ≤ M) ∧
          (∀ y, IsSlidingSolution f Γ t₀ y → (∀ t ≥ t₀, y t ∈ D) →
            Metric.infDist (y t₀) Γ < r →
            y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ)) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyFiniteTimeStableOn`. -/
@[grind =]
theorem isLocallyFiniteTimeStableOn_iff {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ} :
    IsLocallyFiniteTimeStableOn f D Γ t₀ ↔
      Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ r > 0, ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
          (∀ x ∈ D, Metric.infDist x Γ < r → ∃ M > 0, ∃ ρ > 0, ∀ z ∈ D, dist z x < ρ → T z ≤ M) ∧
          (∀ y, IsSlidingSolution f Γ t₀ y → (∀ t ≥ t₀, y t ∈ D) →
            Metric.infDist (y t₀) Γ < r →
            y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ) :=
  Iff.rfl

/-- Local finite-time stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyFiniteTimeStableOn.nonempty
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStableOn f D Γ t₀) : Γ.Nonempty :=
  h.1

/-- Local finite-time stability on `D` implies local Lyapunov stability on `D`. -/
theorem IsLocallyFiniteTimeStableOn.isLocallyLyapunovStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStableOn f D Γ t₀) :
    IsLocallyLyapunovStableOn f D Γ t₀ :=
  h.2.1

/-- Shrinking the domain `D₁ ⊆ D₂` preserves local finite-time stability. -/
theorem IsLocallyFiniteTimeStableOn.mono_domain
    {f : ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStableOn f D₂ Γ t₀) (hsub : D₁ ⊆ D₂) :
    IsLocallyFiniteTimeStableOn f D₁ Γ t₀ := by
  obtain ⟨hΓ, hLyap, r, hr, T, hT0, hTbdd, hreach⟩ := h
  refine ⟨hΓ, hLyap.mono_domain hsub, r, hr, T, hT0, fun x hx hxr ↦ ?_,
    fun y hy hyD₁ hy0 ↦ hreach y hy (fun s hs ↦ hsub (hyD₁ s hs)) hy0⟩
  obtain ⟨M, hM, ρ, hρ, hle⟩ := hTbdd x (hsub hx) hxr
  exact ⟨M, hM, ρ, hρ, fun z hz hzx ↦ hle z (hsub hz) hzx⟩

/-- A set `Γ : Set E` is locally fixed-time stable on a domain `D : Set E` for `y' = f t y`
from initial time `t₀ : ℝ` with uniform settling-time bound `Tmax : ℝ` if `0 < Tmax`, `Γ` is
nonempty, `Γ` is locally Lyapunov stable on `D`, and there exists `r > 0` such that every
sliding-mode solution remaining in `D` for all `t ≥ t₀` and starting within distance `< r` of `Γ`
enters `Γ` at some time `tStar ∈ [t₀, t₀ + Tmax]` and remains in `Γ` for all `t ≥ tStar`. -/
@[expose] def IsLocallyFixedTimeStableOn (f : ℝ → E → E) (D Γ : Set E) (t₀ Tmax : ℝ) : Prop :=
  0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
    ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
      (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < r →
      ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyFixedTimeStableOn`. -/
theorem isLocallyFixedTimeStableOn_def (f : ℝ → E → E) (D Γ : Set E) (t₀ Tmax : ℝ) :
    IsLocallyFixedTimeStableOn f D Γ t₀ Tmax =
      (0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < r →
          ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyFixedTimeStableOn`. -/
@[grind =]
theorem isLocallyFixedTimeStableOn_iff {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ} :
    IsLocallyFixedTimeStableOn f D Γ t₀ Tmax ↔
      0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ r > 0, ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → Metric.infDist (y t₀) Γ < r →
          ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ :=
  Iff.rfl

/-- Local fixed-time stability on `D` requires a strictly positive settling-time bound `Tmax`. -/
theorem IsLocallyFixedTimeStableOn.pos_Tmax
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStableOn f D Γ t₀ Tmax) : 0 < Tmax :=
  h.1

/-- Local fixed-time stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsLocallyFixedTimeStableOn.nonempty
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStableOn f D Γ t₀ Tmax) : Γ.Nonempty :=
  h.2.1

/-- Local fixed-time stability on `D` implies local Lyapunov stability on `D`. -/
theorem IsLocallyFixedTimeStableOn.isLocallyLyapunovStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStableOn f D Γ t₀ Tmax) :
    IsLocallyLyapunovStableOn f D Γ t₀ :=
  h.2.2.1

/-- Increasing the settling-time bound `Tmax₁ ≤ Tmax₂` preserves local fixed-time stability on
`D`. -/
theorem IsLocallyFixedTimeStableOn.mono_Tmax
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax₁ Tmax₂ : ℝ}
    (h : IsLocallyFixedTimeStableOn f D Γ t₀ Tmax₁) (hT : Tmax₁ ≤ Tmax₂) :
    IsLocallyFixedTimeStableOn f D Γ t₀ Tmax₂ := by
  refine ⟨h.1.trans_le hT, h.2.1, h.2.2.1, ?_⟩
  obtain ⟨r, hr, hfix⟩ := h.2.2.2
  refine ⟨r, hr, fun y hy hyD hy0 ↦ ?_⟩
  obtain ⟨tStar, htStar, hmem⟩ := hfix y hy hyD hy0
  exact ⟨tStar, Set.Icc_subset_Icc_right (add_le_add_right hT t₀) htStar, hmem⟩

/-- Shrinking the domain `D₁ ⊆ D₂` preserves local fixed-time stability. -/
theorem IsLocallyFixedTimeStableOn.mono_domain
    {f : ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStableOn f D₂ Γ t₀ Tmax) (hsub : D₁ ⊆ D₂) :
    IsLocallyFixedTimeStableOn f D₁ Γ t₀ Tmax := by
  obtain ⟨hTmax, hΓ, hLyap, r, hr, hfix⟩ := h
  exact ⟨hTmax, hΓ, hLyap.mono_domain hsub, r, hr,
    fun y hy hyD₁ hy0 ↦ hfix y hy (fun s hs ↦ hsub (hyD₁ s hs)) hy0⟩

end LocalDomainStability

/-! ### 2. Domain-Relative Global Fixed-Time and Predefined-Time Stability -/

section GlobalAndPredefinedDomainStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `Γ : Set E` is globally finite-time stable on a domain `D : Set E` for `y' = f t y`
from initial time `t₀ : ℝ` if `Γ` is nonempty, `Γ` is locally Lyapunov stable on `D`, and there
exists a nonnegative settling-time function `T : E → ℝ` locally bounded on `D` such that every
sliding-mode solution remaining in `D` for all `t ≥ t₀` reaches `Γ` at `t₀ + T (y t₀)` and remains
in `Γ` for all `t ≥ t₀ + T (y t₀)`. -/
@[expose] def IsGloballyFiniteTimeStableOn (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) : Prop :=
  Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
    ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
      (∀ x ∈ D, ∃ M > 0, ∃ ρ > 0, ∀ z ∈ D, dist z x < ρ → T z ≤ M) ∧
      (∀ y, IsSlidingSolution f Γ t₀ y → (∀ t ≥ t₀, y t ∈ D) →
        y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ)

/-- Definitional unfolding of `PaperLib.Dynamics.IsGloballyFiniteTimeStableOn`. -/
theorem isGloballyFiniteTimeStableOn_def (f : ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) :
    IsGloballyFiniteTimeStableOn f D Γ t₀ =
      (Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
          (∀ x ∈ D, ∃ M > 0, ∃ ρ > 0, ∀ z ∈ D, dist z x < ρ → T z ≤ M) ∧
          (∀ y, IsSlidingSolution f Γ t₀ y → (∀ t ≥ t₀, y t ∈ D) →
            y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ)) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsGloballyFiniteTimeStableOn`. -/
@[grind =]
theorem isGloballyFiniteTimeStableOn_iff {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ} :
    IsGloballyFiniteTimeStableOn f D Γ t₀ ↔
      Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∃ T : E → ℝ, (∀ x, 0 ≤ T x) ∧
          (∀ x ∈ D, ∃ M > 0, ∃ ρ > 0, ∀ z ∈ D, dist z x < ρ → T z ≤ M) ∧
          (∀ y, IsSlidingSolution f Γ t₀ y → (∀ t ≥ t₀, y t ∈ D) →
            y (t₀ + T (y t₀)) ∈ Γ ∧ ∀ t ≥ t₀ + T (y t₀), y t ∈ Γ) :=
  Iff.rfl

/-- Global finite-time stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsGloballyFiniteTimeStableOn.nonempty
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsGloballyFiniteTimeStableOn f D Γ t₀) : Γ.Nonempty :=
  h.1

/-- Global finite-time stability on `D` implies local Lyapunov stability on `D`. -/
theorem IsGloballyFiniteTimeStableOn.isLocallyLyapunovStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsGloballyFiniteTimeStableOn f D Γ t₀) :
    IsLocallyLyapunovStableOn f D Γ t₀ :=
  h.2.1

/-- Shrinking the domain `D₁ ⊆ D₂` preserves global finite-time stability. -/
theorem IsGloballyFiniteTimeStableOn.mono_domain
    {f : ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ : ℝ}
    (h : IsGloballyFiniteTimeStableOn f D₂ Γ t₀) (hsub : D₁ ⊆ D₂) :
    IsGloballyFiniteTimeStableOn f D₁ Γ t₀ := by
  obtain ⟨hΓ, hLyap, T, hT0, hTbdd, hreach⟩ := h
  refine ⟨hΓ, hLyap.mono_domain hsub, T, hT0, fun x hx ↦ ?_,
    fun y hy hyD₁ ↦ hreach y hy (fun s hs ↦ hsub (hyD₁ s hs))⟩
  obtain ⟨M, hM, ρ, hρ, hle⟩ := hTbdd x (hsub hx)
  exact ⟨M, hM, ρ, hρ, fun z hz hzx ↦ hle z (hsub hz) hzx⟩

/-- A set `Γ : Set E` is globally fixed-time stable on a domain `D : Set E` for `y' = f t y`
from initial time `t₀ : ℝ` with uniform settling-time bound `Tmax : ℝ` if `0 < Tmax`, `Γ` is
nonempty, `Γ` is locally Lyapunov stable on `D`, and every sliding-mode solution remaining in `D`
for all `t ≥ t₀` enters `Γ` at some time `tStar ∈ [t₀, t₀ + Tmax]` and remains in `Γ` for all
`t ≥ tStar`. -/
@[expose] def IsGloballyFixedTimeStableDomain (f : ℝ → E → E) (D Γ : Set E) (t₀ Tmax : ℝ) : Prop :=
  0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
    ∀ y, IsSlidingSolution f Γ t₀ y →
      (∀ t ≥ t₀, y t ∈ D) → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ

/-- Definitional unfolding of `PaperLib.Dynamics.IsGloballyFixedTimeStableDomain`. -/
theorem isGloballyFixedTimeStableDomain_def (f : ℝ → E → E) (D Γ : Set E) (t₀ Tmax : ℝ) :
    IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax =
      (0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsGloballyFixedTimeStableDomain`. -/
@[grind =]
theorem isGloballyFixedTimeStableDomain_iff {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ} :
    IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax ↔
      0 < Tmax ∧ Γ.Nonempty ∧ IsLocallyLyapunovStableOn f D Γ t₀ ∧
        ∀ y, IsSlidingSolution f Γ t₀ y →
          (∀ t ≥ t₀, y t ∈ D) → ∃ tStar ∈ Set.Icc t₀ (t₀ + Tmax), ∀ t ≥ tStar, y t ∈ Γ :=
  Iff.rfl

/-- Global fixed-time stability on `D` requires a strictly positive settling-time bound `Tmax`. -/
theorem IsGloballyFixedTimeStableDomain.pos_Tmax
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax) : 0 < Tmax :=
  h.1

/-- Global fixed-time stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsGloballyFixedTimeStableDomain.nonempty
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax) : Γ.Nonempty :=
  h.2.1

/-- Global fixed-time stability on `D` implies local Lyapunov stability on `D`. -/
theorem IsGloballyFixedTimeStableDomain.isLocallyLyapunovStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax) :
    IsLocallyLyapunovStableOn f D Γ t₀ :=
  h.2.2.1

/-- Increasing the settling-time bound `Tmax₁ ≤ Tmax₂` preserves global fixed-time stability on
`D`. -/
theorem IsGloballyFixedTimeStableDomain.mono_Tmax
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax₁ Tmax₂ : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax₁) (hT : Tmax₁ ≤ Tmax₂) :
    IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax₂ := by
  refine ⟨h.1.trans_le hT, h.2.1, h.2.2.1, fun y hy hyD ↦ ?_⟩
  obtain ⟨tStar, htStar, hmem⟩ := h.2.2.2 y hy hyD
  exact ⟨tStar, Set.Icc_subset_Icc_right (add_le_add_right hT t₀) htStar, hmem⟩

/-- Shrinking the domain `D₁ ⊆ D₂` preserves global fixed-time stability on `D`. -/
theorem IsGloballyFixedTimeStableDomain.mono_domain
    {f : ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D₂ Γ t₀ Tmax) (hsub : D₁ ⊆ D₂) :
    IsGloballyFixedTimeStableDomain f D₁ Γ t₀ Tmax :=
  ⟨h.1, h.2.1, h.2.2.1.mono_domain hsub,
    fun y hy hyD₁ ↦ h.2.2.2 y hy fun s hs ↦ hsub (hyD₁ s hs)⟩

/-- A parameterized family of vector fields `f : ℝ → ℝ → E → E` is strongly predefined-time
stable on a domain `D : Set E` relative to `Γ : Set E` from initial time `t₀ : ℝ` if for every
prescribed settling-time constant `Tc > 0`, `Γ` is globally fixed-time stable on `D` for `f Tc`
with uniform settling-time bound `Tmax = Tc`. -/
@[expose] def IsPredefinedTimeStableOn (f : ℝ → ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) : Prop :=
  ∀ Tc > 0, IsGloballyFixedTimeStableDomain (f Tc) D Γ t₀ Tc

/-- Definitional unfolding of `PaperLib.Dynamics.IsPredefinedTimeStableOn`. -/
theorem isPredefinedTimeStableOn_def (f : ℝ → ℝ → E → E) (D Γ : Set E) (t₀ : ℝ) :
    IsPredefinedTimeStableOn f D Γ t₀ =
      (∀ Tc > 0, IsGloballyFixedTimeStableDomain (f Tc) D Γ t₀ Tc) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsPredefinedTimeStableOn`. -/
@[grind =]
theorem isPredefinedTimeStableOn_iff {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ} :
    IsPredefinedTimeStableOn f D Γ t₀ ↔
      ∀ Tc > 0, IsGloballyFixedTimeStableDomain (f Tc) D Γ t₀ Tc :=
  Iff.rfl

/-- Predefined-time stability on `D` relative to `Γ` implies `Γ` is nonempty. -/
theorem IsPredefinedTimeStableOn.nonempty
    {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D Γ t₀) : Γ.Nonempty :=
  (h 1 zero_lt_one).nonempty

/-- Predefined-time stability on `D` implies local Lyapunov stability on `D` for every `Tc > 0`. -/
theorem IsPredefinedTimeStableOn.isLocallyLyapunovStableOn
    {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D Γ t₀) {Tc : ℝ} (hTc : 0 < Tc) :
    IsLocallyLyapunovStableOn (f Tc) D Γ t₀ :=
  (h Tc hTc).isLocallyLyapunovStableOn

/-- Shrinking the domain `D₁ ⊆ D₂` preserves predefined-time stability. -/
theorem IsPredefinedTimeStableOn.mono_domain
    {f : ℝ → ℝ → E → E} {D₁ D₂ Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D₂ Γ t₀) (hsub : D₁ ⊆ D₂) :
    IsPredefinedTimeStableOn f D₁ Γ t₀ :=
  fun Tc hTc ↦ (h Tc hTc).mono_domain hsub

/-- Predefined-time stability on `D` yields global fixed-time stability on `D` with settling-time
bound `Tc` for any `Tc > 0`. -/
theorem IsPredefinedTimeStableOn.isGloballyFixedTimeStableDomain
    {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D Γ t₀) {Tc : ℝ} (hTc : 0 < Tc) :
    IsGloballyFixedTimeStableDomain (f Tc) D Γ t₀ Tc :=
  h Tc hTc

end GlobalAndPredefinedDomainStability

/-! ### 3. Bridges with Global-Space Stability Predicates -/

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient local Lyapunov stability implies local Lyapunov stability on any domain `D`. -/
theorem IsLocallyLyapunovStable.isLocallyLyapunovStableOn
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyLyapunovStable f Γ t₀) (D : Set E) :
    IsLocallyLyapunovStableOn f D Γ t₀ := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun y hy _ hy0 t ht ↦ hstab y hy hy0 t ht⟩

/-- Local Lyapunov stability on `Set.univ` coincides with ambient local Lyapunov stability. -/
theorem isLocallyLyapunovStableOn_univ_iff
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} :
    IsLocallyLyapunovStableOn f Set.univ Γ t₀ ↔ IsLocallyLyapunovStable f Γ t₀ := by
  simp only [isLocallyLyapunovStableOn_iff, isLocallyLyapunovStable_iff,
    Set.mem_univ, implies_true, forall_true_left]

/-- Ambient local asymptotic stability implies local asymptotic stability on any domain `D`. -/
theorem IsLocallyAsymptoticallyStable.isLocallyAsymptoticallyStableOn
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyAsymptoticallyStable f Γ t₀) (D : Set E) :
    IsLocallyAsymptoticallyStableOn f D Γ t₀ := by
  obtain ⟨hLyap, r, hr, hattr⟩ := h
  exact ⟨hLyap.isLocallyLyapunovStableOn D, r, hr, fun y hy _ hy0 ↦ hattr y hy hy0⟩

/-- Local asymptotic stability on `Set.univ` coincides with ambient local asymptotic stability. -/
theorem isLocallyAsymptoticallyStableOn_univ_iff
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} :
    IsLocallyAsymptoticallyStableOn f Set.univ Γ t₀ ↔
      IsLocallyAsymptoticallyStable f Γ t₀ := by
  rw [isLocallyAsymptoticallyStableOn_iff, isLocallyAsymptoticallyStable_iff,
    isLocallyLyapunovStableOn_univ_iff]
  simp only [Set.mem_univ, implies_true, forall_true_left]

/-- Ambient local finite-time stability implies local finite-time stability on any domain `D`. -/
theorem IsLocallyFiniteTimeStable.isLocallyFiniteTimeStableOn
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStable f Γ t₀) (D : Set E) :
    IsLocallyFiniteTimeStableOn f D Γ t₀ := by
  obtain ⟨hΓ, hLyap, r, hr, T, hT0, hTbdd, hreach⟩ := h
  refine ⟨hΓ, hLyap.isLocallyLyapunovStableOn D, r, hr, T, hT0, fun x _ hxr ↦ ?_,
    fun y hy _ hy0 ↦ hreach y hy hy0⟩
  obtain ⟨M, hM, ρ, hρ, hle⟩ := hTbdd x hxr
  exact ⟨M, hM, ρ, hρ, fun z _ hzx ↦ hle z hzx⟩

/-- Local finite-time stability on `Set.univ` coincides with ambient local finite-time
stability. -/
theorem isLocallyFiniteTimeStableOn_univ_iff
    {f : ℝ → E → E} {Γ : Set E} {t₀ : ℝ} :
    IsLocallyFiniteTimeStableOn f Set.univ Γ t₀ ↔ IsLocallyFiniteTimeStable f Γ t₀ := by
  rw [isLocallyFiniteTimeStableOn_iff, isLocallyFiniteTimeStable_iff,
    isLocallyLyapunovStableOn_univ_iff]
  simp only [Set.mem_univ, implies_true, forall_true_left]

/-- Ambient local fixed-time stability implies local fixed-time stability on any domain `D`. -/
theorem IsLocallyFixedTimeStable.isLocallyFixedTimeStableOn
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStable f Γ t₀ Tmax) (D : Set E) :
    IsLocallyFixedTimeStableOn f D Γ t₀ Tmax := by
  obtain ⟨hTmax, hΓ, hLyap, r, hr, hfix⟩ := h
  exact ⟨hTmax, hΓ, hLyap.isLocallyLyapunovStableOn D, r, hr,
    fun y hy _ hy0 ↦ hfix y hy hy0⟩

/-- Local fixed-time stability on `Set.univ` coincides with ambient local fixed-time stability. -/
theorem isLocallyFixedTimeStableOn_univ_iff
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ} :
    IsLocallyFixedTimeStableOn f Set.univ Γ t₀ Tmax ↔
      IsLocallyFixedTimeStable f Γ t₀ Tmax := by
  rw [isLocallyFixedTimeStableOn_iff, isLocallyFixedTimeStable_iff,
    isLocallyLyapunovStableOn_univ_iff]
  simp only [Set.mem_univ, implies_true, forall_true_left]

/-- Global fixed-time stability with ambient Lyapunov stability implies domain-relative global
fixed-time stability on `D`. -/
theorem IsGloballyFixedTimeStableOn.isGloballyFixedTimeStableDomain
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableOn f D Γ t₀ Tmax) :
    IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax :=
  ⟨h.1, h.2.1, h.2.2.1.isLocallyLyapunovStableOn D, h.2.2.2⟩

/-- Domain-relative global fixed-time stability on `Set.univ` coincides with
`PaperLib.Dynamics.IsGloballyFixedTimeStableOn` on `Set.univ`. -/
theorem isGloballyFixedTimeStableDomain_univ_iff
    {f : ℝ → E → E} {Γ : Set E} {t₀ Tmax : ℝ} :
    IsGloballyFixedTimeStableDomain f Set.univ Γ t₀ Tmax ↔
      IsGloballyFixedTimeStableOn f Set.univ Γ t₀ Tmax := by
  rw [isGloballyFixedTimeStableDomain_iff, isGloballyFixedTimeStableOn_iff,
    isLocallyLyapunovStableOn_univ_iff]

end Bridges

/-! ### 4. Structural Implication Hierarchy on a Domain -/

section DomainHierarchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global fixed-time stability on `D` implies local fixed-time stability on `D` with the same
uniform settling-time bound `Tmax`. -/
theorem IsGloballyFixedTimeStableDomain.isLocallyFixedTimeStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax) :
    IsLocallyFixedTimeStableOn f D Γ t₀ Tmax :=
  ⟨h.1, h.2.1, h.2.2.1, 1, zero_lt_one, fun y hy hyD _ ↦ h.2.2.2 y hy hyD⟩

/-- Global fixed-time stability on `D` implies global finite-time stability on `D`, with constant
settling-time function `T _ = Tmax`. -/
theorem IsGloballyFixedTimeStableDomain.isGloballyFiniteTimeStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax) :
    IsGloballyFiniteTimeStableOn f D Γ t₀ := by
  obtain ⟨hTmax, hΓ, hLyap, hglob⟩ := h
  refine ⟨hΓ, hLyap, fun _ ↦ Tmax, fun _ ↦ hTmax.le,
    fun _ _ ↦ ⟨Tmax, hTmax, 1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩, fun y hy hyD ↦ ?_⟩
  obtain ⟨tStar, ⟨_, htStar_le⟩, hmem⟩ := hglob y hy hyD
  exact ⟨hmem (t₀ + Tmax) htStar_le, fun t ht ↦ hmem t (htStar_le.trans ht)⟩

/-- Global finite-time stability on `D` implies local finite-time stability on `D`. -/
theorem IsGloballyFiniteTimeStableOn.isLocallyFiniteTimeStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsGloballyFiniteTimeStableOn f D Γ t₀) :
    IsLocallyFiniteTimeStableOn f D Γ t₀ := by
  obtain ⟨hΓ, hLyap, T, hT0, hTbdd, hreach⟩ := h
  exact ⟨hΓ, hLyap, 1, zero_lt_one, T, hT0, fun x hx _ ↦ hTbdd x hx,
    fun y hy hyD _ ↦ hreach y hy hyD⟩

/-- Local fixed-time stability on `D` implies local finite-time stability on `D`, with constant
settling-time function `T _ = Tmax`. -/
theorem isLocallyFiniteTimeStableOn_of_isLocallyFixedTimeStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStableOn f D Γ t₀ Tmax) :
    IsLocallyFiniteTimeStableOn f D Γ t₀ := by
  obtain ⟨hTmax, hΓ, hLyap, r, hr, hfix⟩ := h
  refine ⟨hΓ, hLyap, r, hr, fun _ ↦ Tmax, fun _ ↦ hTmax.le,
    fun _ _ _ ↦ ⟨Tmax, hTmax, 1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩, fun y hy hyD hy0 ↦ ?_⟩
  obtain ⟨tStar, ⟨_, htStar_le⟩, hmem⟩ := hfix y hy hyD hy0
  exact ⟨hmem (t₀ + Tmax) htStar_le, fun t ht ↦ hmem t (htStar_le.trans ht)⟩

/-- Local finite-time stability on `D` implies local asymptotic stability on `D`. -/
theorem IsLocallyFiniteTimeStableOn.isLocallyAsymptoticallyStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsLocallyFiniteTimeStableOn f D Γ t₀) :
    IsLocallyAsymptoticallyStableOn f D Γ t₀ := by
  obtain ⟨_, hLyap, r, hr, T, _, _, hreach⟩ := h
  refine ⟨hLyap, r, hr, fun y hy hyD hy0 ↦ ?_⟩
  have hev : (fun t ↦ Metric.infDist (y t) Γ) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_atTop.2
      ⟨t₀ + T (y t₀), fun t ht ↦ Metric.infDist_zero_of_mem ((hreach y hy hyD hy0).2 t ht)⟩
  exact tendsto_const_nhds.congr' hev.symm

/-- Global finite-time stability on `D` implies local asymptotic stability on `D`. -/
theorem IsGloballyFiniteTimeStableOn.isLocallyAsymptoticallyStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsGloballyFiniteTimeStableOn f D Γ t₀) :
    IsLocallyAsymptoticallyStableOn f D Γ t₀ :=
  h.isLocallyFiniteTimeStableOn.isLocallyAsymptoticallyStableOn

/-- Local fixed-time stability on `D` implies local asymptotic stability on `D`. -/
theorem IsLocallyFixedTimeStableOn.isLocallyAsymptoticallyStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsLocallyFixedTimeStableOn f D Γ t₀ Tmax) :
    IsLocallyAsymptoticallyStableOn f D Γ t₀ :=
  (isLocallyFiniteTimeStableOn_of_isLocallyFixedTimeStableOn h).isLocallyAsymptoticallyStableOn

/-- Global fixed-time stability on `D` implies local asymptotic stability on `D`. -/
theorem IsGloballyFixedTimeStableDomain.isLocallyAsymptoticallyStableOn
    {f : ℝ → E → E} {D Γ : Set E} {t₀ Tmax : ℝ}
    (h : IsGloballyFixedTimeStableDomain f D Γ t₀ Tmax) :
    IsLocallyAsymptoticallyStableOn f D Γ t₀ :=
  h.isLocallyFixedTimeStableOn.isLocallyAsymptoticallyStableOn

/-- Predefined-time stability on `D` implies global finite-time stability on `D` for every
`Tc > 0`. -/
theorem IsPredefinedTimeStableOn.isGloballyFiniteTimeStableOn
    {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D Γ t₀) {Tc : ℝ} (hTc : 0 < Tc) :
    IsGloballyFiniteTimeStableOn (f Tc) D Γ t₀ :=
  (h Tc hTc).isGloballyFiniteTimeStableOn

/-- Predefined-time stability on `D` implies local fixed-time stability on `D` with settling-time
bound `Tc` for every `Tc > 0`. -/
theorem IsPredefinedTimeStableOn.isLocallyFixedTimeStableOn
    {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D Γ t₀) {Tc : ℝ} (hTc : 0 < Tc) :
    IsLocallyFixedTimeStableOn (f Tc) D Γ t₀ Tc :=
  (h Tc hTc).isLocallyFixedTimeStableOn

/-- Predefined-time stability on `D` implies local finite-time stability on `D` for every
`Tc > 0`. -/
theorem IsPredefinedTimeStableOn.isLocallyFiniteTimeStableOn
    {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D Γ t₀) {Tc : ℝ} (hTc : 0 < Tc) :
    IsLocallyFiniteTimeStableOn (f Tc) D Γ t₀ :=
  isLocallyFiniteTimeStableOn_of_isLocallyFixedTimeStableOn (h.isLocallyFixedTimeStableOn hTc)

/-- Predefined-time stability on `D` implies local asymptotic stability on `D` for every
`Tc > 0`. -/
theorem IsPredefinedTimeStableOn.isLocallyAsymptoticallyStableOn
    {f : ℝ → ℝ → E → E} {D Γ : Set E} {t₀ : ℝ}
    (h : IsPredefinedTimeStableOn f D Γ t₀) {Tc : ℝ} (hTc : 0 < Tc) :
    IsLocallyAsymptoticallyStableOn (f Tc) D Γ t₀ :=
  (h.isLocallyFixedTimeStableOn hTc).isLocallyAsymptoticallyStableOn

end DomainHierarchy

/-! ### 5. Time-Rescaling Construction and Non-Vacuity -/

section Witness

private lemma isSlidingSolution_timeRescaled
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {Γ : Set E} {Tc : ℝ} (hTc : 0 < Tc) {y : ℝ → E}
    (hy : IsSlidingSolution (fun t x ↦ (1 / Tc) • f (t / Tc) x) Γ 0 y) :
    IsSlidingSolution f Γ 0 (fun s ↦ y (Tc * s)) := by
  refine ⟨hy.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
    (fun s hs ↦ mul_nonneg hTc.le hs), fun s hs hnt ↦ ?_⟩
  have hyd := hy.hasDerivAt (mul_pos hTc hs) hnt
  have hmul : HasDerivAt (fun u : ℝ ↦ Tc * u) Tc s := by
    simpa using (hasDerivAt_id' s).const_mul Tc
  have hcomp := hyd.scomp s hmul
  rw [smul_smul, mul_one_div_cancel hTc.ne', one_smul, mul_div_cancel_left₀ s hTc.ne'] at hcomp
  exact hcomp

/-- Time-rescaling construction of strongly predefined-time stable families: if `Γ` is globally
fixed-time stable on `Set.univ` for `y' = f t y` from initial time `0` with uniform settling-time
bound `1`, then the time-rescaled family `(Tc, t, x) ↦ (1 / Tc) • f (t / Tc) x` is strongly
predefined-time stable on any domain `D : Set E` relative to `Γ` from initial time `0`. -/
theorem IsGloballyFixedTimeStableOn.isPredefinedTimeStableOn_timeRescaled
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {Γ : Set E}
    (h : IsGloballyFixedTimeStableOn f Set.univ Γ 0 1) (D : Set E) :
    IsPredefinedTimeStableOn
      (fun (Tc : ℝ) (t : ℝ) (x : E) ↦ (1 / Tc) • f (t / Tc) x) D Γ 0 := by
  intro Tc hTc
  have hLyap : IsLocallyLyapunovStable
      (fun (t : ℝ) (x : E) ↦ (1 / Tc) • f (t / Tc) x) Γ 0 := by
    refine ⟨h.nonempty, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hstab⟩ := h.isLocallyLyapunovStable.2 ε hε
    refine ⟨δ, hδ, fun y hy hy0 t ht ↦ ?_⟩
    have hz0 : Metric.infDist ((fun s ↦ y (Tc * s)) 0) Γ < δ := by simpa using hy0
    have hzt := hstab (fun s ↦ y (Tc * s)) (isSlidingSolution_timeRescaled hTc hy) hz0
      (t / Tc) (div_nonneg ht hTc.le)
    have hmul : Tc * (t / Tc) = t := mul_div_cancel₀ t hTc.ne'
    simpa [hmul] using hzt
  have hglob : IsGloballyFixedTimeStableOn
      (fun (t : ℝ) (x : E) ↦ (1 / Tc) • f (t / Tc) x) Set.univ Γ 0 Tc := by
    refine ⟨hTc, h.nonempty, hLyap, fun y hy _ ↦ ?_⟩
    obtain ⟨sStar, ⟨hs0, hs1⟩, hmem⟩ :=
      h.2.2.2 (fun s ↦ y (Tc * s)) (isSlidingSolution_timeRescaled hTc hy)
        (fun _ _ ↦ Set.mem_univ _)
    rw [zero_add] at hs1
    refine ⟨Tc * sStar, ⟨mul_nonneg hTc.le hs0, ?_⟩, fun t ht ↦ ?_⟩
    · rw [zero_add]
      exact mul_le_of_le_one_right hTc.le hs1
    · have hst : sStar ≤ t / Tc := (le_div_iff₀' hTc).mpr ht
      have hyt := hmem (t / Tc) hst
      have hmul : Tc * (t / Tc) = t := mul_div_cancel₀ t hTc.ne'
      simpa [hmul] using hyt
  exact hglob.isGloballyFixedTimeStableDomain.mono_domain (Set.subset_univ D)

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
  refine ⟨⟨0, rfl⟩, fun ε hε ↦ ⟨ε, hε, fun y hy hy0 t ht ↦ ?_⟩⟩
  simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero] at hy0 ⊢
  exact ((signDissipative_bounds hpos hneg hy).1 t ht).trans_lt hy0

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

private lemma superlinearQuad_fixedTime :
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

-- Non-vacuity witness for `PaperLib.Dynamics.IsPredefinedTimeStableOn` (and hence all
-- domain-relative fixed-time, finite-time, asymptotic, and Lyapunov stability predicates) on any
-- domain `D : Set ℝ` relative to `{0}` from initial time `0`.
example (D : Set ℝ) :
    IsPredefinedTimeStableOn
      (fun (Tc : ℝ) (_ : ℝ) (x : ℝ) ↦
        (1 / Tc) * (if 0 < x then -(1 + x) ^ 2 else if x < 0 then (1 - x) ^ 2 else 0))
      D {0} 0 :=
  superlinearQuad_fixedTime.isPredefinedTimeStableOn_timeRescaled D

end Witness

end PaperLib.Dynamics

end
