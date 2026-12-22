module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Storage Functions, Losslessness, and Cyclo-Dissipativity

This module develops the foundational behavioral dissipativity theory of Willems (*Archive for
Rational Mechanics and Analysis* 45(5), 321–351, 1972; *Annals of Systems Research* 3, 61–80,
1973), Hill and Moylan (*Journal of the Franklin Institute* 309(5), 327–357, 1980), and van der
Schaft (*L₂-Gain and Passivity Techniques in Nonlinear Control*, 3rd ed., Springer, 2017) on
arbitrary state spaces `X` and external signal spaces `W`.

A continuous-time state-external dynamical system is modeled canonically by its behavior
`B : Set ((ℝ → X) × (ℝ → W))` of admissible state-external trajectory pairs `(x, w)` together with
a real-valued supply rate `s : W → ℝ`. For storage functions, along every trajectory `(x, w) ∈ B`
and interval `[t₁, t₂]` (`t₁ ≤ t₂`), we require explicit Lebesgue interval integrability of
`t ↦ s (w t)` (which implies `PaperLib.Dynamics.HasLocallyIntegrableSupply B s`) and compare the
net stored-energy increment `S (x t₂) - S (x t₁)` against the supplied energy
`∫ t in t₁..t₂, s (w t)`. For the cyclo-dissipativity and cyclo-losslessness predicates below,
interval integrability is required explicitly only on cyclic intervals (`x t₂ = x t₁` or
`x t₁ = x₀ ∧ x t₂ = x₀`), without stipulating `HasLocallyIntegrableSupply B s` on acyclic
intervals.

## Main declarations

- `PaperLib.Dynamics.HasLocallyIntegrableSupply`, `PaperLib.Dynamics.IsStorageFunction`,
  `PaperLib.Dynamics.IsLosslessStorageFunction`: local interval integrability of the supply rate
  along trajectories in `B`, general (possibly indefinite) storage functions satisfying the integral
  dissipation inequality `S (x t₂) - S (x t₁) ≤ ∫ t in t₁..t₂, s (w t)`, and lossless storage
  functions satisfying the integral power-balance equality.
- `PaperLib.Dynamics.IsDissipativeBehavior`, `PaperLib.Dynamics.IsLosslessBehavior`: existence of
  nonnegative storage functions and lossless storage functions, together with affine constant shifts
  (`PaperLib.Dynamics.isStorageFunction_add_const_iff`,
  `PaperLib.Dynamics.isLosslessStorageFunction_add_const_iff`), conic and convex closure
  (`PaperLib.Dynamics.IsStorageFunction.add`, `PaperLib.Dynamics.IsStorageFunction.const_mul`,
  `PaperLib.Dynamics.IsStorageFunction.convex_comb`), and equivalence with lower-bounded storage
  functions (`PaperLib.Dynamics.isDissipativeBehavior_iff_exists_lower_bound`,
  `PaperLib.Dynamics.isDissipativeBehavior_iff_exists_bddBelow`,
  `PaperLib.Dynamics.isLosslessBehavior_iff_exists_lower_bound`,
  `PaperLib.Dynamics.isLosslessBehavior_iff_exists_bddBelow`).
- `PaperLib.Dynamics.IsCycloDissipativeBehavior`, `PaperLib.Dynamics.IsCycloLosslessBehavior`,
  `PaperLib.Dynamics.IsCycloDissipativeBehaviorAt`, `PaperLib.Dynamics.IsCycloLosslessBehaviorAt`:
  external net-work characterizations along cyclic trajectories (`x t₂ = x t₁`) and
  basepoint-anchored cycles (`x t₁ = x₀ ∧ x t₂ = x₀`), universal basepoint decompositions
  (`PaperLib.Dynamics.isCycloDissipativeBehavior_iff_forall_at`,
  `PaperLib.Dynamics.isCycloLosslessBehavior_iff_forall_at`), the implication hierarchy from
  arbitrary (possibly indefinite) storage functions to cyclo-dissipativity and cyclo-losslessness
  (`PaperLib.Dynamics.IsStorageFunction.isCycloDissipativeBehavior`,
  `PaperLib.Dynamics.IsLosslessStorageFunction.isCycloLosslessBehavior`), grounded passivity lower
  bounds (`PaperLib.Dynamics.IsStorageFunction.nonneg_integral_of_nonneg`), and Fundamental Theorem
  of Calculus bridges (`PaperLib.Dynamics.isLosslessStorageFunction_of_hasDerivAt`,
  `PaperLib.Dynamics.isStorageFunction_of_hasDerivAt_le`,
  `PaperLib.Dynamics.isLosslessStorageFunction_of_absolutelyContinuousOnInterval`).
- `PaperLib.Dynamics.scalarIntegratorBehavior`, `PaperLib.Dynamics.planarSaddleBehavior`: concrete
  ODE behaviors certifying losslessness and dissipativity of the scalar integrator via
  `S(x) = (1 / 2) * x ^ 2` and strict separation between cyclo-losslessness/indefinite storage and
  dissipativity via the planar saddle storage `S(x₁, x₂) = (1 / 2) * (x₁ ^ 2 - x₂ ^ 2)`
  (`PaperLib.Dynamics.isCycloLosslessBehavior_planarSaddleBehavior`,
  `PaperLib.Dynamics.not_isDissipativeBehavior_planarSaddleBehavior`).

## References

- J. C. Willems, *Dissipative dynamical systems part I: General theory*, Archive for Rational
  Mechanics and Analysis (1972), DOI `10.1007/bf00276493`.
- J. C. Willems, *Dissipative dynamical systems part II: Linear systems with quadratic supply
  rates*, Archive for Rational Mechanics and Analysis (1972), DOI `10.1007/bf00276494`.
- A. van der Schaft, *Cyclo-Dissipativity Revisited*, IEEE Transactions on Automatic Control
  (2020), DOI `10.1109/tac.2020.3013941`.
- J. K. Hale, *Asymptotic Behavior of Dissipative Systems*, American Mathematical Society (2010),
  DOI `10.1090/surv/025`.
- L. Perko, *Differential Equations and Dynamical Systems*, Springer-Verlag (2001),
  DOI `10.1007/978-1-4613-0003-8`.
* Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices*, arXiv:2210.14057
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

section Definitions

variable {X W : Type*}

/-- A state-external behavior `B : Set ((ℝ → X) × (ℝ → W))` has locally integrable supply with
respect to a supply rate `s : W → ℝ` if `t ↦ s (xw.2 t)` is Lebesgue interval-integrable on every
compact interval `[t₁, t₂]` along every trajectory `xw ∈ B`. -/
def HasLocallyIntegrableSupply (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) : Prop :=
  ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂

/-- Definitional equality for `PaperLib.Dynamics.HasLocallyIntegrableSupply`. -/
theorem hasLocallyIntegrableSupply_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) :
    HasLocallyIntegrableSupply B s =
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ,
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.HasLocallyIntegrableSupply`. -/
@[grind =]
theorem hasLocallyIntegrableSupply_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    HasLocallyIntegrableSupply B s ↔
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ,
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ :=
  Iff.rfl

/-- A function `S : X → ℝ` is a storage function for a behavior `B : Set ((ℝ → X) × (ℝ → W))`
with respect to a supply rate `s : W → ℝ` if along every trajectory `xw ∈ B` and every interval
`t₁ ≤ t₂`, the supply `t ↦ s (xw.2 t)` is interval-integrable and satisfies Willems' dissipation
inequality `S (xw.1 t₂) - S (xw.1 t₁) ≤ ∫ t in t₁..t₂, s (xw.2 t)`. -/
def IsStorageFunction (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (S : X → ℝ) : Prop :=
  ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
    IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
      S (xw.1 t₂) - S (xw.1 t₁) ≤ ∫ t in t₁..t₂, s (xw.2 t)

/-- Definitional equality for `PaperLib.Dynamics.IsStorageFunction`. -/
theorem isStorageFunction_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (S : X → ℝ) :
    IsStorageFunction B s S =
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          S (xw.1 t₂) - S (xw.1 t₁) ≤ ∫ t in t₁..t₂, s (xw.2 t) := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsStorageFunction`. -/
@[grind =]
theorem isStorageFunction_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} :
    IsStorageFunction B s S ↔
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          S (xw.1 t₂) - S (xw.1 t₁) ≤ ∫ t in t₁..t₂, s (xw.2 t) :=
  Iff.rfl

/-- A function `S : X → ℝ` is a lossless storage function for a behavior `B` with respect to a
supply rate `s : W → ℝ` if along every trajectory `xw ∈ B` and every interval `t₁ ≤ t₂`, the
supply `t ↦ s (xw.2 t)` is interval-integrable and satisfies the exact energy balance
`S (xw.1 t₂) - S (xw.1 t₁) = ∫ t in t₁..t₂, s (xw.2 t)`. -/
def IsLosslessStorageFunction (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (S : X → ℝ) : Prop :=
  ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
    IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
      S (xw.1 t₂) - S (xw.1 t₁) = ∫ t in t₁..t₂, s (xw.2 t)

/-- Definitional equality for `PaperLib.Dynamics.IsLosslessStorageFunction`. -/
theorem isLosslessStorageFunction_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (S : X → ℝ) :
    IsLosslessStorageFunction B s S =
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          S (xw.1 t₂) - S (xw.1 t₁) = ∫ t in t₁..t₂, s (xw.2 t) := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsLosslessStorageFunction`. -/
@[grind =]
theorem isLosslessStorageFunction_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} :
    IsLosslessStorageFunction B s S ↔
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          S (xw.1 t₂) - S (xw.1 t₁) = ∫ t in t₁..t₂, s (xw.2 t) :=
  Iff.rfl

/-- A behavior `B` is dissipative with respect to a supply rate `s : W → ℝ` if it admits a
nonnegative storage function `S : X → ℝ`. -/
def IsDissipativeBehavior (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) : Prop :=
  ∃ S : X → ℝ, (∀ x, 0 ≤ S x) ∧ IsStorageFunction B s S

/-- Definitional equality for `PaperLib.Dynamics.IsDissipativeBehavior`. -/
theorem isDissipativeBehavior_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) :
    IsDissipativeBehavior B s = ∃ S : X → ℝ, (∀ x, 0 ≤ S x) ∧ IsStorageFunction B s S := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsDissipativeBehavior`. -/
@[grind =]
theorem isDissipativeBehavior_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsDissipativeBehavior B s ↔ ∃ S : X → ℝ, (∀ x, 0 ≤ S x) ∧ IsStorageFunction B s S :=
  Iff.rfl

/-- A behavior `B` is lossless with respect to a supply rate `s : W → ℝ` if it admits a
nonnegative lossless storage function `S : X → ℝ`. -/
def IsLosslessBehavior (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) : Prop :=
  ∃ S : X → ℝ, (∀ x, 0 ≤ S x) ∧ IsLosslessStorageFunction B s S

/-- Definitional equality for `PaperLib.Dynamics.IsLosslessBehavior`. -/
theorem isLosslessBehavior_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) :
    IsLosslessBehavior B s = ∃ S : X → ℝ, (∀ x, 0 ≤ S x) ∧ IsLosslessStorageFunction B s S := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsLosslessBehavior`. -/
@[grind =]
theorem isLosslessBehavior_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsLosslessBehavior B s ↔ ∃ S : X → ℝ, (∀ x, 0 ≤ S x) ∧ IsLosslessStorageFunction B s S :=
  Iff.rfl

/-- A behavior `B` is cyclo-dissipative with respect to a supply rate `s : W → ℝ` if along every
cyclic trajectory `xw ∈ B` (`xw.1 t₂ = xw.1 t₁` with `t₁ ≤ t₂`), the supply is interval-integrable
on `[t₁, t₂]` and the net supplied energy satisfies `0 ≤ ∫ t in t₁..t₂, s (xw.2 t)`. Note that
interval integrability is required only on cyclic intervals, not globally via
`HasLocallyIntegrableSupply B s`. -/
def IsCycloDissipativeBehavior (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) : Prop :=
  ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₂ = xw.1 t₁ →
    IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
      0 ≤ ∫ t in t₁..t₂, s (xw.2 t)

/-- Definitional equality for `PaperLib.Dynamics.IsCycloDissipativeBehavior`. -/
theorem isCycloDissipativeBehavior_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) :
    IsCycloDissipativeBehavior B s =
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₂ = xw.1 t₁ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          0 ≤ ∫ t in t₁..t₂, s (xw.2 t) := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsCycloDissipativeBehavior`. -/
@[grind =]
theorem isCycloDissipativeBehavior_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsCycloDissipativeBehavior B s ↔
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₂ = xw.1 t₁ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          0 ≤ ∫ t in t₁..t₂, s (xw.2 t) :=
  Iff.rfl

/-- A behavior `B` is cyclo-lossless with respect to a supply rate `s : W → ℝ` if along every
cyclic trajectory `xw ∈ B` (`xw.1 t₂ = xw.1 t₁` with `t₁ ≤ t₂`), the supply is interval-integrable
on `[t₁, t₂]` and the net supplied energy vanishes: `∫ t in t₁..t₂, s (xw.2 t) = 0`. Note that
interval integrability is required only on cyclic intervals, not globally via
`HasLocallyIntegrableSupply B s`. -/
def IsCycloLosslessBehavior (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) : Prop :=
  ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₂ = xw.1 t₁ →
    IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
      ∫ t in t₁..t₂, s (xw.2 t) = 0

/-- Definitional equality for `PaperLib.Dynamics.IsCycloLosslessBehavior`. -/
theorem isCycloLosslessBehavior_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) :
    IsCycloLosslessBehavior B s =
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₂ = xw.1 t₁ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          ∫ t in t₁..t₂, s (xw.2 t) = 0 := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsCycloLosslessBehavior`. -/
@[grind =]
theorem isCycloLosslessBehavior_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsCycloLosslessBehavior B s ↔
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₂ = xw.1 t₁ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          ∫ t in t₁..t₂, s (xw.2 t) = 0 :=
  Iff.rfl

/-- A behavior `B` is cyclo-dissipative at a base state `x₀ : X` with respect to `s : W → ℝ` if
along every trajectory `xw ∈ B` and interval `t₁ ≤ t₂` with `xw.1 t₁ = x₀` and `xw.1 t₂ = x₀`,
the supply is interval-integrable on `[t₁, t₂]` and `0 ≤ ∫ t in t₁..t₂, s (xw.2 t)`. Note that
interval integrability is required only on these `x₀`-anchored cyclic intervals, not globally via
`HasLocallyIntegrableSupply B s`. -/
def IsCycloDissipativeBehaviorAt (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x₀ : X) : Prop :=
  ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₁ = x₀ → xw.1 t₂ = x₀ →
    IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
      0 ≤ ∫ t in t₁..t₂, s (xw.2 t)

/-- Definitional equality for `PaperLib.Dynamics.IsCycloDissipativeBehaviorAt`. -/
theorem isCycloDissipativeBehaviorAt_def
    (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x₀ : X) :
    IsCycloDissipativeBehaviorAt B s x₀ =
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₁ = x₀ → xw.1 t₂ = x₀ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          0 ≤ ∫ t in t₁..t₂, s (xw.2 t) := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsCycloDissipativeBehaviorAt`. -/
@[grind =]
theorem isCycloDissipativeBehaviorAt_iff
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x₀ : X} :
    IsCycloDissipativeBehaviorAt B s x₀ ↔
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₁ = x₀ → xw.1 t₂ = x₀ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          0 ≤ ∫ t in t₁..t₂, s (xw.2 t) :=
  Iff.rfl

/-- A behavior `B` is cyclo-lossless at a base state `x₀ : X` with respect to `s : W → ℝ` if along
every trajectory `xw ∈ B` and interval `t₁ ≤ t₂` with `xw.1 t₁ = x₀` and `xw.1 t₂ = x₀`, the
supply is interval-integrable on `[t₁, t₂]` and `∫ t in t₁..t₂, s (xw.2 t) = 0`. Note that
interval integrability is required only on these `x₀`-anchored cyclic intervals, not globally via
`HasLocallyIntegrableSupply B s`. -/
def IsCycloLosslessBehaviorAt (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x₀ : X) : Prop :=
  ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₁ = x₀ → xw.1 t₂ = x₀ →
    IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
      ∫ t in t₁..t₂, s (xw.2 t) = 0

/-- Definitional equality for `PaperLib.Dynamics.IsCycloLosslessBehaviorAt`. -/
theorem isCycloLosslessBehaviorAt_def
    (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x₀ : X) :
    IsCycloLosslessBehaviorAt B s x₀ =
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₁ = x₀ → xw.1 t₂ = x₀ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          ∫ t in t₁..t₂, s (xw.2 t) = 0 := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsCycloLosslessBehaviorAt`. -/
@[grind =]
theorem isCycloLosslessBehaviorAt_iff
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x₀ : X} :
    IsCycloLosslessBehaviorAt B s x₀ ↔
      ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → xw.1 t₁ = x₀ → xw.1 t₂ = x₀ →
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          ∫ t in t₁..t₂, s (xw.2 t) = 0 :=
  Iff.rfl

end Definitions

/-! ### Behavior monotonicity and local integrability extraction -/

section MonotonicityAndIntegrability

variable {X W : Type*}

/-- Sub-behaviors inherit local supply integrability. -/
theorem HasLocallyIntegrableSupply.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : HasLocallyIntegrableSupply B s) (hB : B' ⊆ B) :
    HasLocallyIntegrableSupply B' s :=
  fun xw hxw ↦ h xw (hB hxw)

/-- Sub-behaviors inherit storage functions. -/
theorem IsStorageFunction.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsStorageFunction B s S) (hB : B' ⊆ B) :
    IsStorageFunction B' s S :=
  fun xw hxw ↦ h xw (hB hxw)

/-- Sub-behaviors inherit lossless storage functions. -/
theorem IsLosslessStorageFunction.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsLosslessStorageFunction B s S) (hB : B' ⊆ B) :
    IsLosslessStorageFunction B' s S :=
  fun xw hxw ↦ h xw (hB hxw)

/-- Sub-behaviors of a dissipative behavior are dissipative with respect to the same supply rate. -/
theorem IsDissipativeBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsDissipativeBehavior B s) (hB : B' ⊆ B) :
    IsDissipativeBehavior B' s :=
  let ⟨S, hS₀, hS⟩ := h
  ⟨S, hS₀, hS.mono hB⟩

/-- Sub-behaviors of a lossless behavior are lossless with respect to the same supply rate. -/
theorem IsLosslessBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsLosslessBehavior B s) (hB : B' ⊆ B) :
    IsLosslessBehavior B' s :=
  let ⟨S, hS₀, hS⟩ := h
  ⟨S, hS₀, hS.mono hB⟩

/-- Sub-behaviors of a cyclo-dissipative behavior are cyclo-dissipative. -/
theorem IsCycloDissipativeBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsCycloDissipativeBehavior B s) (hB : B' ⊆ B) :
    IsCycloDissipativeBehavior B' s :=
  fun xw hxw ↦ h xw (hB hxw)

/-- Sub-behaviors of a cyclo-lossless behavior are cyclo-lossless. -/
theorem IsCycloLosslessBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsCycloLosslessBehavior B s) (hB : B' ⊆ B) :
    IsCycloLosslessBehavior B' s :=
  fun xw hxw ↦ h xw (hB hxw)

/-- Sub-behaviors inherit cyclo-dissipativity at a given base state `x₀`. -/
theorem IsCycloDissipativeBehaviorAt.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x₀ : X}
    (h : IsCycloDissipativeBehaviorAt B s x₀) (hB : B' ⊆ B) :
    IsCycloDissipativeBehaviorAt B' s x₀ :=
  fun xw hxw ↦ h xw (hB hxw)

/-- Sub-behaviors inherit cyclo-losslessness at a given base state `x₀`. -/
theorem IsCycloLosslessBehaviorAt.mono {B B' : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x₀ : X}
    (h : IsCycloLosslessBehaviorAt B s x₀) (hB : B' ⊆ B) :
    IsCycloLosslessBehaviorAt B' s x₀ :=
  fun xw hxw ↦ h xw (hB hxw)

/-- Every lossless storage function is a storage function. -/
theorem IsLosslessStorageFunction.isStorageFunction
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsLosslessStorageFunction B s S) :
    IsStorageFunction B s S :=
  fun xw hxw t₁ t₂ hle ↦ ⟨(h xw hxw t₁ t₂ hle).1, (h xw hxw t₁ t₂ hle).2.le⟩

/-- Existence of any storage function implies local interval integrability of the supply rate on
all oriented intervals `[t₁, t₂]`. -/
theorem IsStorageFunction.hasLocallyIntegrableSupply
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsStorageFunction B s S) :
    HasLocallyIntegrableSupply B s := by
  intro xw hxw t₁ t₂
  rcases le_total t₁ t₂ with hle | hle
  · exact (h xw hxw t₁ t₂ hle).1
  · exact (h xw hxw t₂ t₁ hle).1.symm

/-- Existence of any lossless storage function implies local interval integrability of the supply
rate on all oriented intervals `[t₁, t₂]`. -/
theorem IsLosslessStorageFunction.hasLocallyIntegrableSupply
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsLosslessStorageFunction B s S) :
    HasLocallyIntegrableSupply B s :=
  h.isStorageFunction.hasLocallyIntegrableSupply

/-- Every dissipative behavior has locally integrable supply. -/
theorem IsDissipativeBehavior.hasLocallyIntegrableSupply
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsDissipativeBehavior B s) :
    HasLocallyIntegrableSupply B s :=
  let ⟨_, _, hS⟩ := h
  hS.hasLocallyIntegrableSupply

/-- Every lossless behavior has locally integrable supply. -/
theorem IsLosslessBehavior.hasLocallyIntegrableSupply
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsLosslessBehavior B s) :
    HasLocallyIntegrableSupply B s :=
  let ⟨_, _, hS⟩ := h
  hS.hasLocallyIntegrableSupply

end MonotonicityAndIntegrability

/-! ### Affine constant shift, conic closure, and lower-bounded storage -/

section AffineShiftAndConicClosure

variable {X W : Type*}

/-- Adding an arbitrary real constant to a storage function preserves the storage-function
dissipation inequality. -/
theorem IsStorageFunction.add_const {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsStorageFunction B s S) (c : ℝ) :
    IsStorageFunction B s (fun x ↦ S x + c) := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hint, hsub⟩ := h xw hxw t₁ t₂ hle
  exact ⟨hint, by simpa only [add_sub_add_right_eq_sub] using hsub⟩

/-- Subtracting an arbitrary real constant from a storage function yields a storage function. -/
theorem IsStorageFunction.sub_const {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsStorageFunction B s S) (c : ℝ) :
    IsStorageFunction B s (fun x ↦ S x - c) := by
  simpa only [sub_eq_add_neg] using h.add_const (-c)

/-- Shifting a candidate storage function by an additive constant leaves `IsStorageFunction`
invariant. -/
theorem isStorageFunction_add_const_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    {S : X → ℝ} {c : ℝ} :
    IsStorageFunction B s (fun x ↦ S x + c) ↔ IsStorageFunction B s S :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.sub_const c, fun h ↦ h.add_const c⟩

/-- Adding an arbitrary real constant to a lossless storage function preserves the exact energy
balance. -/
theorem IsLosslessStorageFunction.add_const
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsLosslessStorageFunction B s S) (c : ℝ) :
    IsLosslessStorageFunction B s (fun x ↦ S x + c) := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hint, heq⟩ := h xw hxw t₁ t₂ hle
  exact ⟨hint, by simpa only [add_sub_add_right_eq_sub] using heq⟩

/-- Subtracting an arbitrary real constant from a lossless storage function yields a lossless
storage function. -/
theorem IsLosslessStorageFunction.sub_const
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsLosslessStorageFunction B s S) (c : ℝ) :
    IsLosslessStorageFunction B s (fun x ↦ S x - c) := by
  simpa only [sub_eq_add_neg] using h.add_const (-c)

/-- Shifting a candidate storage function by an additive constant leaves
`IsLosslessStorageFunction` invariant. -/
theorem isLosslessStorageFunction_add_const_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    {S : X → ℝ} {c : ℝ} :
    IsLosslessStorageFunction B s (fun x ↦ S x + c) ↔ IsLosslessStorageFunction B s S :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.sub_const c, fun h ↦ h.add_const c⟩

/-- Pointwise sum of two storage functions is a storage function with respect to the sum of their
supply rates. -/
theorem IsStorageFunction.add {B : Set ((ℝ → X) × (ℝ → W))} {s₁ s₂ : W → ℝ} {S₁ S₂ : X → ℝ}
    (h₁ : IsStorageFunction B s₁ S₁) (h₂ : IsStorageFunction B s₂ S₂) :
    IsStorageFunction B (fun w ↦ s₁ w + s₂ w) (fun x ↦ S₁ x + S₂ x) := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hint₁, hsub₁⟩ := h₁ xw hxw t₁ t₂ hle
  obtain ⟨hint₂, hsub₂⟩ := h₂ xw hxw t₁ t₂ hle
  refine ⟨hint₁.add hint₂, ?_⟩
  rw [intervalIntegral.integral_add hint₁ hint₂]
  linarith

/-- Nonnegative scalar multiple of a storage function is a storage function with respect to the
correspondingly scaled supply rate. -/
theorem IsStorageFunction.const_mul {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsStorageFunction B s S) {c : ℝ} (hc : 0 ≤ c) :
    IsStorageFunction B (fun w ↦ c * s w) (fun x ↦ c * S x) := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hint, hsub⟩ := h xw hxw t₁ t₂ hle
  refine ⟨hint.const_mul c, ?_⟩
  rw [← mul_sub, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hsub hc

/-- Convex combinations of storage functions for the same behavior and supply rate remain storage
functions. -/
theorem IsStorageFunction.convex_comb {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S₁ S₂ : X → ℝ}
    (h₁ : IsStorageFunction B s S₁) (h₂ : IsStorageFunction B s S₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsStorageFunction B s (fun x ↦ a * S₁ x + b * S₂ x) := by
  have hsum := (h₁.const_mul ha).add (h₂.const_mul hb)
  have hs : (fun w ↦ a * s w + b * s w) = s := by
    ext w
    rw [← add_mul, hab, one_mul]
  rwa [hs] at hsum

/-- Pointwise sum of two lossless storage functions is a lossless storage function with respect to
the sum of their supply rates. -/
theorem IsLosslessStorageFunction.add {B : Set ((ℝ → X) × (ℝ → W))} {s₁ s₂ : W → ℝ}
    {S₁ S₂ : X → ℝ} (h₁ : IsLosslessStorageFunction B s₁ S₁)
    (h₂ : IsLosslessStorageFunction B s₂ S₂) :
    IsLosslessStorageFunction B (fun w ↦ s₁ w + s₂ w) (fun x ↦ S₁ x + S₂ x) := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hint₁, heq₁⟩ := h₁ xw hxw t₁ t₂ hle
  obtain ⟨hint₂, heq₂⟩ := h₂ xw hxw t₁ t₂ hle
  refine ⟨hint₁.add hint₂, ?_⟩
  rw [intervalIntegral.integral_add hint₁ hint₂]
  linarith

/-- Any real scalar multiple of a lossless storage function is a lossless storage function with
respect to the correspondingly scaled supply rate. -/
theorem IsLosslessStorageFunction.const_mul {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsLosslessStorageFunction B s S) (c : ℝ) :
    IsLosslessStorageFunction B (fun w ↦ c * s w) (fun x ↦ c * S x) := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hint, heq⟩ := h xw hxw t₁ t₂ hle
  refine ⟨hint.const_mul c, ?_⟩
  rw [← mul_sub, heq, intervalIntegral.integral_const_mul]

/-- Affine combinations (`a + b = 1`) of lossless storage functions for the same behavior and
supply rate remain lossless storage functions. -/
theorem IsLosslessStorageFunction.affine_comb {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    {S₁ S₂ : X → ℝ} (h₁ : IsLosslessStorageFunction B s S₁)
    (h₂ : IsLosslessStorageFunction B s S₂) {a b : ℝ} (hab : a + b = 1) :
    IsLosslessStorageFunction B s (fun x ↦ a * S₁ x + b * S₂ x) := by
  have hsum := (h₁.const_mul a).add (h₂.const_mul b)
  have hs : (fun w ↦ a * s w + b * s w) = s := by
    ext w
    rw [← add_mul, hab, one_mul]
  rwa [hs] at hsum

/-- A behavior is dissipative if and only if it admits a storage function uniformly bounded from
below by some real constant `m`. -/
theorem isDissipativeBehavior_iff_exists_lower_bound
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsDissipativeBehavior B s ↔
      ∃ (S : X → ℝ) (m : ℝ), (∀ x, m ≤ S x) ∧ IsStorageFunction B s S := by
  constructor
  · rintro ⟨S, hS₀, hS⟩
    exact ⟨S, 0, hS₀, hS⟩
  · rintro ⟨S, m, hm, hS⟩
    exact ⟨fun x ↦ S x - m, fun x ↦ sub_nonneg.mpr (hm x), hS.sub_const m⟩

/-- A behavior is dissipative if and only if it admits a storage function whose range in `ℝ` is
bounded below. -/
theorem isDissipativeBehavior_iff_exists_bddBelow
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsDissipativeBehavior B s ↔
      ∃ S : X → ℝ, BddBelow (Set.range S) ∧ IsStorageFunction B s S := by
  rw [isDissipativeBehavior_iff_exists_lower_bound]
  constructor
  · rintro ⟨S, m, hm, hS⟩
    refine ⟨S, ⟨m, ?_⟩, hS⟩
    rintro _ ⟨x, rfl⟩
    exact hm x
  · rintro ⟨S, ⟨m, hm⟩, hS⟩
    exact ⟨S, m, fun x ↦ hm (Set.mem_range_self x), hS⟩

/-- A behavior is lossless if and only if it admits a lossless storage function uniformly bounded
from below by some real constant `m`. -/
theorem isLosslessBehavior_iff_exists_lower_bound
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsLosslessBehavior B s ↔
      ∃ (S : X → ℝ) (m : ℝ), (∀ x, m ≤ S x) ∧ IsLosslessStorageFunction B s S := by
  constructor
  · rintro ⟨S, hS₀, hS⟩
    exact ⟨S, 0, hS₀, hS⟩
  · rintro ⟨S, m, hm, hS⟩
    exact ⟨fun x ↦ S x - m, fun x ↦ sub_nonneg.mpr (hm x), hS.sub_const m⟩

/-- A behavior is lossless if and only if it admits a lossless storage function whose range in `ℝ`
is bounded below. -/
theorem isLosslessBehavior_iff_exists_bddBelow
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsLosslessBehavior B s ↔
      ∃ S : X → ℝ, BddBelow (Set.range S) ∧ IsLosslessStorageFunction B s S := by
  rw [isLosslessBehavior_iff_exists_lower_bound]
  constructor
  · rintro ⟨S, m, hm, hS⟩
    refine ⟨S, ⟨m, ?_⟩, hS⟩
    rintro _ ⟨x, rfl⟩
    exact hm x
  · rintro ⟨S, ⟨m, hm⟩, hS⟩
    exact ⟨S, m, fun x ↦ hm (Set.mem_range_self x), hS⟩

end AffineShiftAndConicClosure

/-! ### Cyclo-dissipativity hierarchy, grounded passivity bound, and differential bridges -/

section HierarchyAndDifferentialBridges

variable {X W : Type*}

/-- Every lossless behavior is dissipative with respect to the same supply rate. -/
theorem IsLosslessBehavior.isDissipativeBehavior
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsLosslessBehavior B s) :
    IsDissipativeBehavior B s :=
  let ⟨S, hS₀, hS⟩ := h
  ⟨S, hS₀, hS.isStorageFunction⟩

/-- Existence of any (possibly indefinite and unbounded-below) storage function `S : X → ℝ`
implies that `B` is cyclo-dissipative with respect to `s`. -/
theorem IsStorageFunction.isCycloDissipativeBehavior
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsStorageFunction B s S) :
    IsCycloDissipativeBehavior B s := by
  intro xw hxw t₁ t₂ hle hx
  obtain ⟨hint, hsub⟩ := h xw hxw t₁ t₂ hle
  rw [hx, sub_self] at hsub
  exact ⟨hint, hsub⟩

/-- Existence of any (possibly indefinite and unbounded-below) lossless storage function
`S : X → ℝ` implies that `B` is cyclo-lossless with respect to `s`. -/
theorem IsLosslessStorageFunction.isCycloLosslessBehavior
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : IsLosslessStorageFunction B s S) :
    IsCycloLosslessBehavior B s := by
  intro xw hxw t₁ t₂ hle hx
  obtain ⟨hint, heq⟩ := h xw hxw t₁ t₂ hle
  rw [hx, sub_self] at heq
  exact ⟨hint, heq.symm⟩

/-- Every dissipative behavior is cyclo-dissipative. -/
theorem IsDissipativeBehavior.isCycloDissipativeBehavior
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsDissipativeBehavior B s) :
    IsCycloDissipativeBehavior B s :=
  let ⟨_, _, hS⟩ := h
  hS.isCycloDissipativeBehavior

/-- Every lossless behavior is cyclo-lossless. -/
theorem IsLosslessBehavior.isCycloLosslessBehavior
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsLosslessBehavior B s) :
    IsCycloLosslessBehavior B s :=
  let ⟨_, _, hS⟩ := h
  hS.isCycloLosslessBehavior

/-- Every cyclo-lossless behavior is cyclo-dissipative. -/
theorem IsCycloLosslessBehavior.isCycloDissipativeBehavior
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (h : IsCycloLosslessBehavior B s) :
    IsCycloDissipativeBehavior B s :=
  fun xw hxw t₁ t₂ hle hx ↦ ⟨(h xw hxw t₁ t₂ hle hx).1, (h xw hxw t₁ t₂ hle hx).2.ge⟩

/-- Cyclo-losslessness at `x₀` implies cyclo-dissipativity at `x₀`. -/
theorem IsCycloLosslessBehaviorAt.isCycloDissipativeBehaviorAt
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x₀ : X}
    (h : IsCycloLosslessBehaviorAt B s x₀) :
    IsCycloDissipativeBehaviorAt B s x₀ :=
  fun xw hxw t₁ t₂ hle hx₁ hx₂ ↦
    ⟨(h xw hxw t₁ t₂ hle hx₁ hx₂).1, (h xw hxw t₁ t₂ hle hx₁ hx₂).2.ge⟩

/-- A behavior is cyclo-dissipative if and only if it is cyclo-dissipative at every base state
`x₀ : X`. -/
theorem isCycloDissipativeBehavior_iff_forall_at
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsCycloDissipativeBehavior B s ↔ ∀ x₀ : X, IsCycloDissipativeBehaviorAt B s x₀ := by
  constructor
  · intro h x₀ xw hxw t₁ t₂ hle hx₁ hx₂
    exact h xw hxw t₁ t₂ hle (hx₂.trans hx₁.symm)
  · intro h xw hxw t₁ t₂ hle hx
    exact h (xw.1 t₁) xw hxw t₁ t₂ hle rfl hx

/-- A behavior is cyclo-lossless if and only if it is cyclo-lossless at every base state
`x₀ : X`. -/
theorem isCycloLosslessBehavior_iff_forall_at
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} :
    IsCycloLosslessBehavior B s ↔ ∀ x₀ : X, IsCycloLosslessBehaviorAt B s x₀ := by
  constructor
  · intro h x₀ xw hxw t₁ t₂ hle hx₁ hx₂
    exact h xw hxw t₁ t₂ hle (hx₂.trans hx₁.symm)
  · intro h xw hxw t₁ t₂ hle hx
    exact h (xw.1 t₁) xw hxw t₁ t₂ hle rfl hx

/-- Grounded initial-state passivity bound: for a nonnegative storage function `S` on `B`, any
trajectory `xw ∈ B` starting at a zero-storage state `S (xw.1 t₁) = 0` absorbs nonnegative net
supplied energy `0 ≤ ∫ t in t₁..t₂, s (xw.2 t)` over every interval `t₁ ≤ t₂`. -/
theorem IsStorageFunction.nonneg_integral_of_nonneg
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (hS : IsStorageFunction B s S) (hS₀ : ∀ x, 0 ≤ S x)
    {xw : (ℝ → X) × (ℝ → W)} (hxw : xw ∈ B) {t₁ t₂ : ℝ}
    (ht₁ : S (xw.1 t₁) = 0) (hle : t₁ ≤ t₂) :
    0 ≤ ∫ t in t₁..t₂, s (xw.2 t) := by
  have hsub := (hS xw hxw t₁ t₂ hle).2
  rw [ht₁, sub_zero] at hsub
  exact (hS₀ (xw.1 t₂)).trans hsub

/-- Fundamental Theorem of Calculus criterion for lossless storage functions: if on every interval
`t₁ ≤ t₂` along `xw ∈ B`, `t ↦ s (xw.2 t)` is interval-integrable and `τ ↦ S (xw.1 τ)` has
pointwise derivative `s (xw.2 t)` for all `t ∈ Set.uIcc t₁ t₂`, then `S` is a lossless storage
function. -/
theorem isLosslessStorageFunction_of_hasDerivAt
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
        ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun τ ↦ S (xw.1 τ)) (s (xw.2 t)) t) :
    IsLosslessStorageFunction B s S := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hint, hderiv⟩ := h xw hxw t₁ t₂ hle
  exact ⟨hint, (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm⟩

/-- Global-in-time pointwise differential criterion for lossless storage functions. -/
theorem isLosslessStorageFunction_of_forall_hasDerivAt
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (hint : HasLocallyIntegrableSupply B s)
    (hderiv : ∀ xw ∈ B, ∀ t : ℝ, HasDerivAt (fun τ ↦ S (xw.1 τ)) (s (xw.2 t)) t) :
    IsLosslessStorageFunction B s S :=
  isLosslessStorageFunction_of_hasDerivAt fun xw hxw t₁ t₂ _hle ↦
    ⟨hint xw hxw t₁ t₂, fun t _ht ↦ hderiv xw hxw t⟩

/-- Differential dissipation inequality criterion for storage functions: if on every interval
`t₁ ≤ t₂` along `xw ∈ B`, `τ ↦ S (xw.1 τ)` has an interval-integrable derivative `d` on
`Set.uIcc t₁ t₂` bounded pointwise on `Set.Icc t₁ t₂` by the interval-integrable supply
`t ↦ s (xw.2 t)`, then `S` is a storage function. -/
theorem isStorageFunction_of_hasDerivAt_le
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      ∃ d : ℝ → ℝ,
        IntervalIntegrable d MeasureTheory.volume t₁ t₂ ∧
          IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
          (∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun τ ↦ S (xw.1 τ)) (d t) t) ∧
          ∀ t ∈ Set.Icc t₁ t₂, d t ≤ s (xw.2 t)) :
    IsStorageFunction B s S := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨d, hd_int, hs_int, hderiv, hle_ds⟩ := h xw hxw t₁ t₂ hle
  refine ⟨hs_int, ?_⟩
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hd_int]
  exact intervalIntegral.integral_mono_on hle hd_int hs_int hle_ds

/-- Global-in-time differential dissipation inequality criterion for storage functions. -/
theorem isStorageFunction_of_forall_hasDerivAt_le
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (hs : HasLocallyIntegrableSupply B s)
    (hderiv : ∀ xw ∈ B, ∃ d : ℝ → ℝ,
      (∀ t₁ t₂ : ℝ, IntervalIntegrable d MeasureTheory.volume t₁ t₂) ∧
        (∀ t : ℝ, HasDerivAt (fun τ ↦ S (xw.1 τ)) (d t) t) ∧
        ∀ t : ℝ, d t ≤ s (xw.2 t)) :
    IsStorageFunction B s S :=
  isStorageFunction_of_hasDerivAt_le fun xw hxw t₁ t₂ _hle ↦
    let ⟨d, hd_int, hd_deriv, hd_le⟩ := hderiv xw hxw
    ⟨d, hd_int t₁ t₂, hs xw hxw t₁ t₂, fun t _ht ↦ hd_deriv t, fun t _ht ↦ hd_le t⟩

/-- Lebesgue Fundamental Theorem of Calculus criterion for lossless storage functions along
absolutely continuous composite storage trajectories `τ ↦ S (xw.1 τ)`. -/
theorem isLosslessStorageFunction_of_absolutelyContinuousOnInterval
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (h : ∀ xw ∈ B, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      AbsolutelyContinuousOnInterval (fun τ ↦ S (xw.1 τ)) t₁ t₂ ∧
        IntervalIntegrable (fun t ↦ s (xw.2 t)) MeasureTheory.volume t₁ t₂ ∧
        (∀ᵐ t, t ∈ Set.Ioc t₁ t₂ → deriv (fun τ ↦ S (xw.1 τ)) t = s (xw.2 t))) :
    IsLosslessStorageFunction B s S := by
  intro xw hxw t₁ t₂ hle
  obtain ⟨hac, hs_int, hae⟩ := h xw hxw t₁ t₂ hle
  refine ⟨hs_int, ?_⟩
  rw [← hac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hae] with t ht ht_mem
  rw [Set.uIoc_of_le hle] at ht_mem
  exact ht ht_mem

end HierarchyAndDifferentialBridges

/-! ### Non-vacuity and strict separation witnesses -/

section Witnesses

/-- Behavior of the continuous-input scalar integrator `ẋ(t) = u(t)`, `y(t) = x(t)`, modeled as
state-external trajectories `(x, uy)` in `(ℝ → ℝ) × (ℝ → ℝ × ℝ)` with `uy t = (u t, y t)`. -/
def scalarIntegratorBehavior : Set ((ℝ → ℝ) × (ℝ → ℝ × ℝ)) :=
  {xw | Continuous (fun t ↦ (xw.2 t).1) ∧
    (∀ t, HasDerivAt xw.1 ((xw.2 t).1) t) ∧
    ∀ t, (xw.2 t).2 = xw.1 t}

/-- Definitional equality for `PaperLib.Dynamics.scalarIntegratorBehavior`. -/
theorem scalarIntegratorBehavior_def :
    scalarIntegratorBehavior =
      {xw : (ℝ → ℝ) × (ℝ → ℝ × ℝ) |
        Continuous (fun t ↦ (xw.2 t).1) ∧
          (∀ t, HasDerivAt xw.1 ((xw.2 t).1) t) ∧
          ∀ t, (xw.2 t).2 = xw.1 t} := by
  rfl

/-- Membership characterization for `PaperLib.Dynamics.scalarIntegratorBehavior`. -/
@[grind =]
theorem mem_scalarIntegratorBehavior_iff {xw : (ℝ → ℝ) × (ℝ → ℝ × ℝ)} :
    xw ∈ scalarIntegratorBehavior ↔
      Continuous (fun t ↦ (xw.2 t).1) ∧
        (∀ t, HasDerivAt xw.1 ((xw.2 t).1) t) ∧
        ∀ t, (xw.2 t).2 = xw.1 t :=
  Iff.rfl

/-- Non-vacuity of `scalarIntegratorBehavior` witnessed by the unit-ramp trajectory
`x(t) = t`, `u(t) = 1`, `y(t) = t`. -/
theorem scalarIntegratorBehavior_nonempty : scalarIntegratorBehavior.Nonempty :=
  ⟨(fun t ↦ t, fun t ↦ (1, t)), continuous_const, fun t ↦ hasDerivAt_id t, fun _ ↦ rfl⟩

/-- The quadratic energy `S(x) = (1 / 2) * x ^ 2` is a lossless storage function for
`scalarIntegratorBehavior` with respect to the passivity supply rate `s(u, y) = y * u`. -/
theorem isLosslessStorageFunction_scalarIntegratorBehavior :
    IsLosslessStorageFunction scalarIntegratorBehavior
      (fun uy ↦ uy.2 * uy.1) (fun x ↦ (1 / 2 : ℝ) * x ^ 2) := by
  apply isLosslessStorageFunction_of_forall_hasDerivAt
  · intro xw hxw t₁ t₂
    obtain ⟨hu_cont, hx_deriv, hy_eq⟩ := hxw
    have hx_cont : Continuous xw.1 :=
      continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
    have hy_cont : Continuous (fun t ↦ (xw.2 t).2) := by
      have hfun : (fun t ↦ (xw.2 t).2) = xw.1 := funext hy_eq
      rwa [hfun]
    exact (hy_cont.mul hu_cont).intervalIntegrable t₁ t₂
  · intro xw hxw t
    obtain ⟨_, hx_deriv, hy_eq⟩ := hxw
    convert (((hx_deriv t).pow 2).const_mul (1 / 2 : ℝ)) using 1
    rw [hy_eq t]
    ring

/-- The scalar integrator behavior is lossless with respect to the passivity supply rate
`s(u, y) = y * u`. -/
theorem isLosslessBehavior_scalarIntegratorBehavior :
    IsLosslessBehavior scalarIntegratorBehavior (fun uy ↦ uy.2 * uy.1) :=
  ⟨fun x ↦ (1 / 2 : ℝ) * x ^ 2, fun x ↦ by positivity,
    isLosslessStorageFunction_scalarIntegratorBehavior⟩

/-- The scalar integrator behavior is dissipative with respect to the passivity supply rate
`s(u, y) = y * u`. -/
theorem isDissipativeBehavior_scalarIntegratorBehavior :
    IsDissipativeBehavior scalarIntegratorBehavior (fun uy ↦ uy.2 * uy.1) :=
  isLosslessBehavior_scalarIntegratorBehavior.isDissipativeBehavior

/-- Behavior of the two-port planar saddle integrator `ẋ₁ = u₁`, `ẋ₂ = u₂`, `y₁ = x₁`,
`y₂ = -x₂` with continuous inputs `(u₁, u₂)`, modeled as trajectories `(x, uy)` in
`(ℝ → ℝ × ℝ) × (ℝ → (ℝ × ℝ) × (ℝ × ℝ))`. -/
def planarSaddleBehavior : Set ((ℝ → ℝ × ℝ) × (ℝ → (ℝ × ℝ) × (ℝ × ℝ))) :=
  {xw | Continuous (fun t ↦ (xw.2 t).1.1) ∧
    Continuous (fun t ↦ (xw.2 t).1.2) ∧
    (∀ t, HasDerivAt (fun τ ↦ (xw.1 τ).1) ((xw.2 t).1.1) t) ∧
    (∀ t, HasDerivAt (fun τ ↦ (xw.1 τ).2) ((xw.2 t).1.2) t) ∧
    ∀ t, (xw.2 t).2 = ((xw.1 t).1, -(xw.1 t).2)}

/-- Definitional equality for `PaperLib.Dynamics.planarSaddleBehavior`. -/
theorem planarSaddleBehavior_def :
    planarSaddleBehavior =
      {xw : (ℝ → ℝ × ℝ) × (ℝ → (ℝ × ℝ) × (ℝ × ℝ)) |
        Continuous (fun t ↦ (xw.2 t).1.1) ∧
          Continuous (fun t ↦ (xw.2 t).1.2) ∧
          (∀ t, HasDerivAt (fun τ ↦ (xw.1 τ).1) ((xw.2 t).1.1) t) ∧
          (∀ t, HasDerivAt (fun τ ↦ (xw.1 τ).2) ((xw.2 t).1.2) t) ∧
          ∀ t, (xw.2 t).2 = ((xw.1 t).1, -(xw.1 t).2)} := by
  rfl

/-- Membership characterization for `PaperLib.Dynamics.planarSaddleBehavior`. -/
@[grind =]
theorem mem_planarSaddleBehavior_iff {xw : (ℝ → ℝ × ℝ) × (ℝ → (ℝ × ℝ) × (ℝ × ℝ))} :
    xw ∈ planarSaddleBehavior ↔
      Continuous (fun t ↦ (xw.2 t).1.1) ∧
        Continuous (fun t ↦ (xw.2 t).1.2) ∧
        (∀ t, HasDerivAt (fun τ ↦ (xw.1 τ).1) ((xw.2 t).1.1) t) ∧
        (∀ t, HasDerivAt (fun τ ↦ (xw.1 τ).2) ((xw.2 t).1.2) t) ∧
        ∀ t, (xw.2 t).2 = ((xw.1 t).1, -(xw.1 t).2) :=
  Iff.rfl

/-- Non-vacuity of `planarSaddleBehavior` witnessed by the unit-ramp trajectory along the negative
energy axis `x(t) = (0, t)`, `u(t) = (0, 1)`, `y(t) = (0, -t)`. -/
theorem planarSaddleBehavior_nonempty : planarSaddleBehavior.Nonempty :=
  ⟨(fun t ↦ (0, t), fun t ↦ ((0, 1), (0, -t))), continuous_const, continuous_const,
    fun t ↦ hasDerivAt_const t 0, fun t ↦ hasDerivAt_id t, fun _ ↦ rfl⟩

/-- The indefinite quadratic form `S(x₁, x₂) = (1 / 2) * (x₁ ^ 2 - x₂ ^ 2)` is a lossless storage
function for `planarSaddleBehavior` with respect to the two-port passivity supply rate
`s((u₁, u₂), (y₁, y₂)) = y₁ * u₁ + y₂ * u₂`. -/
theorem isLosslessStorageFunction_planarSaddleBehavior :
    IsLosslessStorageFunction planarSaddleBehavior
      (fun uy ↦ uy.2.1 * uy.1.1 + uy.2.2 * uy.1.2)
      (fun x ↦ (1 / 2 : ℝ) * (x.1 ^ 2 - x.2 ^ 2)) := by
  apply isLosslessStorageFunction_of_forall_hasDerivAt
  · intro xw hxw t₁ t₂
    obtain ⟨hu₁_cont, hu₂_cont, hx₁_deriv, hx₂_deriv, hy_eq⟩ := hxw
    have hx₁_cont : Continuous (fun t ↦ (xw.1 t).1) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hx₁_deriv t).continuousAt
    have hx₂_cont : Continuous (fun t ↦ (xw.1 t).2) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hx₂_deriv t).continuousAt
    have hy₁_cont : Continuous (fun t ↦ (xw.2 t).2.1) := by
      have hfst : (fun t ↦ (xw.2 t).2.1) = fun t ↦ (xw.1 t).1 :=
        funext fun t ↦ by rw [hy_eq t]
      rwa [hfst]
    have hy₂_cont : Continuous (fun t ↦ (xw.2 t).2.2) := by
      have hsnd : (fun t ↦ (xw.2 t).2.2) = fun t ↦ -(xw.1 t).2 :=
        funext fun t ↦ by rw [hy_eq t]
      rw [hsnd]
      exact hx₂_cont.neg
    exact ((hy₁_cont.mul hu₁_cont).add (hy₂_cont.mul hu₂_cont)).intervalIntegrable t₁ t₂
  · intro xw hxw t
    obtain ⟨_, _, hx₁_deriv, hx₂_deriv, hy_eq⟩ := hxw
    convert ((((hx₁_deriv t).pow 2).sub ((hx₂_deriv t).pow 2)).const_mul (1 / 2 : ℝ)) using 1
    rw [hy_eq t]
    ring

/-- The planar saddle behavior is cyclo-lossless with respect to the two-port passivity supply
rate `s((u₁, u₂), (y₁, y₂)) = y₁ * u₁ + y₂ * u₂`. -/
theorem isCycloLosslessBehavior_planarSaddleBehavior :
    IsCycloLosslessBehavior planarSaddleBehavior
      (fun uy ↦ uy.2.1 * uy.1.1 + uy.2.2 * uy.1.2) :=
  isLosslessStorageFunction_planarSaddleBehavior.isCycloLosslessBehavior

/-- The planar saddle behavior is cyclo-dissipative with respect to the two-port passivity supply
rate `s((u₁, u₂), (y₁, y₂)) = y₁ * u₁ + y₂ * u₂`. -/
theorem isCycloDissipativeBehavior_planarSaddleBehavior :
    IsCycloDissipativeBehavior planarSaddleBehavior
      (fun uy ↦ uy.2.1 * uy.1.1 + uy.2.2 * uy.1.2) :=
  isCycloLosslessBehavior_planarSaddleBehavior.isCycloDissipativeBehavior

/-- Strict separation between cyclo-losslessness (and existence of an indefinite lossless storage
function) and dissipativity: `planarSaddleBehavior` admits no nonnegative storage function with
respect to `s((u₁, u₂), (y₁, y₂)) = y₁ * u₁ + y₂ * u₂`, because arbitrarily large energy
`(1 / 2) * T ^ 2` can be extracted from `(0, 0)` along `x(t) = (0, t)`, `u(t) = (0, 1)`,
`y(t) = (0, -t)`. -/
theorem not_isDissipativeBehavior_planarSaddleBehavior :
    ¬ IsDissipativeBehavior planarSaddleBehavior
      (fun uy ↦ uy.2.1 * uy.1.1 + uy.2.2 * uy.1.2) := by
  rintro ⟨S, hS₀, hS⟩
  let xw : (ℝ → ℝ × ℝ) × (ℝ → (ℝ × ℝ) × (ℝ × ℝ)) :=
    (fun t ↦ (0, t), fun t ↦ ((0, 1), (0, -t)))
  have hmem : xw ∈ planarSaddleBehavior :=
    ⟨continuous_const, continuous_const, fun t ↦ hasDerivAt_const t 0,
      fun t ↦ hasDerivAt_id t, fun _ ↦ rfl⟩
  let T : ℝ := S (0, 0) + 2
  have hT : 0 ≤ T := by
    have h0 := hS₀ (0, 0)
    linarith
  have hdiss := (hS xw hmem 0 T hT).2
  have hbal := (isLosslessStorageFunction_planarSaddleBehavior xw hmem 0 T hT).2
  rw [← hbal] at hdiss
  have hST : 0 ≤ S (0, S (0, 0) + 2) := hS₀ (0, T)
  dsimp [xw, T] at hdiss
  nlinarith [sq_nonneg (S (0, 0))]

/-- Consequently, `planarSaddleBehavior` is not lossless (with a nonnegative storage function)
with respect to the two-port passivity supply rate. -/
theorem not_isLosslessBehavior_planarSaddleBehavior :
    ¬ IsLosslessBehavior planarSaddleBehavior
      (fun uy ↦ uy.2.1 * uy.1.1 + uy.2.2 * uy.1.2) :=
  fun h ↦ not_isDissipativeBehavior_planarSaddleBehavior h.isDissipativeBehavior

end Witnesses

end PaperLib.Dynamics
