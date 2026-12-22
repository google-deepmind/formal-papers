module

public import PaperLib.Dynamics.Flow.DissipativeSystem.AvailableStorage

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Passivity, Power-Conjugate Supply Rates, and Parallel Interconnection

This module develops input-output and state-space passivity theory on real inner-product port
spaces `E` and finite-dimensional Euclidean multi-port spaces `EuclideanSpace ℝ ι`, following
Willems (*Archive for Rational Mechanics and Analysis* 45(5), 321–351, 1972; *Annals of Systems
Research* 3, 61–80, 1973), Hill and Moylan (*Journal of the Franklin Institute* 309(5), 327–357,
1980), and van der Schaft (*L₂-Gain and Passivity Techniques in Nonlinear Control*, 3rd ed.,
Springer, 2017).

Specializing general behavioral dissipativity to the power-conjugate bilinear supply rate
`passivitySupplyRate (u, y) = inner ℝ y u` yields passive, lossless passive, cyclo-passive, and
cyclo-lossless passive port behaviors together with grounded rest-state energy nonnegativity,
available-storage passivity equivalence, invariance under parallel port interconnection, exact
quadratic available storage on a Carathéodory gyrator-coupled two-port system, and infinite
available storage on an active negative-conductance counterexample.

## Main declarations

- `PaperLib.Dynamics.passivitySupplyRate`, `PaperLib.Dynamics.vecPassivitySupplyRate`,
  `PaperLib.Dynamics.passivitySupplyRate_real`,
  `PaperLib.Dynamics.passivitySupplyRate_euclideanSpace`: inner-product power-conjugate supply
  rate `inner ℝ uy.2 uy.1`, coordinate dot-product supply rate `dotProduct uy.2 uy.1`, and
  scalar/Euclidean bridges.
- `PaperLib.Dynamics.IsPassiveBehavior`, `PaperLib.Dynamics.IsLosslessPassiveBehavior`,
  `PaperLib.Dynamics.IsCycloPassiveBehavior`, `PaperLib.Dynamics.IsCycloLosslessPassiveBehavior`,
  `PaperLib.Dynamics.IsCycloPassiveBehaviorAt`,
  `PaperLib.Dynamics.IsCycloLosslessPassiveBehaviorAt`: passivity predicates and their implication
  hierarchy (`IsLosslessPassiveBehavior.isPassiveBehavior`,
  `IsPassiveBehavior.isCycloPassiveBehavior`,
  `IsLosslessPassiveBehavior.isCycloLosslessPassiveBehavior`,
  `IsCycloLosslessPassiveBehavior.isCycloPassiveBehavior`).
- `PaperLib.Dynamics.le_integral_passivity_of_grounded`,
  `PaperLib.Dynamics.nonneg_integral_passivity_of_grounded`,
  `PaperLib.Dynamics.eq_integral_passivity_of_lossless_grounded`,
  `PaperLib.Dynamics.isPassiveBehavior_iff_availableStorage_ne_top`: rest-state absorbed-energy
  lower bounds and Willems' available-storage criterion for passivity.
- `PaperLib.Dynamics.parallelPortBehavior`: parallel port interconnection `B₁ ∥ B₂` sharing
  input `u` and summing outputs `y₁ + y₂`, preserving passive storage functions, lossless passive
  storage functions, passivity, lossless passivity, cyclo-passivity, and cyclo-lossless
  passivity.
- `PaperLib.Dynamics.gyratorPortBehavior`: Carathéodory two-port gyrator-coupled integrator
  behavior on state space `ℝ × ℝ` and port space `EuclideanSpace ℝ (Fin 2)` with locally
  integrable inputs, certified to be a lossless passive stationary state behavior with exact
  quadratic available storage `realAvailableStorage (gyratorPortBehavior ω) passivitySupplyRate x =
  (1 / 2) * (x.1 ^ 2 + x.2 ^ 2)` (`PaperLib.Dynamics.realAvailableStorage_gyratorPortBehavior`).
- `PaperLib.Dynamics.negConductanceBehavior`: active negative-conductance stationary state
  behavior `y(t) = -u(t)` with `L²_loc` inputs on any nontrivial real inner-product port space `E`,
  satisfying `availableStorage _ passivitySupplyRate x₀ = ⊤` and refuting cyclo-passivity,
  passivity, and existence of any passive storage function.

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

/-! ### Power-conjugate supply rates on inner-product and Euclidean port spaces -/

section SupplyRates

/-- Power-conjugate inner-product passivity supply rate `s_pass(u, y) = inner ℝ y u` on a real
inner-product port space `E × E`. -/
def passivitySupplyRate {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (uy : E × E) : ℝ :=
  inner ℝ uy.2 uy.1

/-- Definitional equality for `PaperLib.Dynamics.passivitySupplyRate`. -/
theorem passivitySupplyRate_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (passivitySupplyRate : E × E → ℝ) = fun uy ↦ inner ℝ uy.2 uy.1 := by rfl

@[grind =]
theorem passivitySupplyRate_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (uy : E × E) : passivitySupplyRate uy = inner ℝ uy.2 uy.1 := by rfl

/-- Symmetry of the real inner-product passivity supply rate in `(u, y)`. -/
theorem passivitySupplyRate_comm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u y : E) : passivitySupplyRate (u, y) = inner ℝ u y := real_inner_comm u y

/-- On `ℝ`, `passivitySupplyRate (u, y)` reduces to `y * u`. -/
theorem passivitySupplyRate_real (u y : ℝ) : passivitySupplyRate (u, y) = y * u :=
  Real.inner_apply y u

/-- Coordinate dot-product passivity supply rate `dotProduct uy.2 uy.1` on `(ι → ℝ) × (ι → ℝ)`. -/
def vecPassivitySupplyRate {ι : Type*} [Fintype ι] (uy : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  dotProduct uy.2 uy.1

/-- Definitional equality for `PaperLib.Dynamics.vecPassivitySupplyRate`. -/
theorem vecPassivitySupplyRate_def {ι : Type*} [Fintype ι] :
    (vecPassivitySupplyRate : (ι → ℝ) × (ι → ℝ) → ℝ) = fun uy ↦ dotProduct uy.2 uy.1 := by rfl

@[grind =]
theorem vecPassivitySupplyRate_apply {ι : Type*} [Fintype ι] (uy : (ι → ℝ) × (ι → ℝ)) :
    vecPassivitySupplyRate uy = dotProduct uy.2 uy.1 := by rfl

/-- On `EuclideanSpace ℝ ι`, `passivitySupplyRate (u, y)` equals the coordinate power sum
`∑ i, y.ofLp i * u.ofLp i`. -/
theorem passivitySupplyRate_euclideanSpace {ι : Type*} [Fintype ι]
    (u y : EuclideanSpace ℝ ι) :
    passivitySupplyRate (u, y) = ∑ i, y.ofLp i * u.ofLp i := by
  rw [passivitySupplyRate_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Real.inner_apply (y.ofLp i) (u.ofLp i)

/-- Bridge identifying `passivitySupplyRate` on `EuclideanSpace ℝ ι` with `vecPassivitySupplyRate`
on coordinate vectors. -/
theorem passivitySupplyRate_euclideanSpace_eq_vecPassivitySupplyRate {ι : Type*} [Fintype ι]
    (u y : EuclideanSpace ℝ ι) :
    passivitySupplyRate (u, y) = vecPassivitySupplyRate (u.ofLp, y.ofLp) := by
  rw [passivitySupplyRate_euclideanSpace, vecPassivitySupplyRate_apply, dotProduct]

end SupplyRates

/-! ### Passivity predicates, behavioral hierarchy, and rest-state bounds -/

section PassivityHierarchy

variable {X E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A port behavior `B : Set ((ℝ → X) × (ℝ → E × E))` is passive if it is dissipative with respect
to `passivitySupplyRate` (i.e. admits a nonnegative passive storage function). -/
def IsPassiveBehavior (B : Set ((ℝ → X) × (ℝ → E × E))) : Prop :=
  IsDissipativeBehavior B passivitySupplyRate

/-- Definitional equality for `PaperLib.Dynamics.IsPassiveBehavior`. -/
theorem isPassiveBehavior_def (B : Set ((ℝ → X) × (ℝ → E × E))) :
    IsPassiveBehavior B = IsDissipativeBehavior B passivitySupplyRate := by rfl

@[grind =]
theorem isPassiveBehavior_iff {B : Set ((ℝ → X) × (ℝ → E × E))} :
    IsPassiveBehavior B ↔ IsDissipativeBehavior B passivitySupplyRate := Iff.rfl

/-- A port behavior `B` is lossless passive if it is lossless with respect to
`passivitySupplyRate` (i.e. admits a nonnegative lossless passive storage function). -/
def IsLosslessPassiveBehavior (B : Set ((ℝ → X) × (ℝ → E × E))) : Prop :=
  IsLosslessBehavior B passivitySupplyRate

/-- Definitional equality for `PaperLib.Dynamics.IsLosslessPassiveBehavior`. -/
theorem isLosslessPassiveBehavior_def (B : Set ((ℝ → X) × (ℝ → E × E))) :
    IsLosslessPassiveBehavior B = IsLosslessBehavior B passivitySupplyRate := by rfl

@[grind =]
theorem isLosslessPassiveBehavior_iff {B : Set ((ℝ → X) × (ℝ → E × E))} :
    IsLosslessPassiveBehavior B ↔ IsLosslessBehavior B passivitySupplyRate := Iff.rfl

/-- A port behavior `B` is cyclo-passive if it is cyclo-dissipative with respect to
`passivitySupplyRate`. -/
def IsCycloPassiveBehavior (B : Set ((ℝ → X) × (ℝ → E × E))) : Prop :=
  IsCycloDissipativeBehavior B passivitySupplyRate

/-- Definitional equality for `PaperLib.Dynamics.IsCycloPassiveBehavior`. -/
theorem isCycloPassiveBehavior_def (B : Set ((ℝ → X) × (ℝ → E × E))) :
    IsCycloPassiveBehavior B = IsCycloDissipativeBehavior B passivitySupplyRate := by rfl

@[grind =]
theorem isCycloPassiveBehavior_iff {B : Set ((ℝ → X) × (ℝ → E × E))} :
    IsCycloPassiveBehavior B ↔ IsCycloDissipativeBehavior B passivitySupplyRate := Iff.rfl

/-- A port behavior `B` is cyclo-lossless passive if it is cyclo-lossless with respect to
`passivitySupplyRate`. -/
def IsCycloLosslessPassiveBehavior (B : Set ((ℝ → X) × (ℝ → E × E))) : Prop :=
  IsCycloLosslessBehavior B passivitySupplyRate

/-- Definitional equality for `PaperLib.Dynamics.IsCycloLosslessPassiveBehavior`. -/
theorem isCycloLosslessPassiveBehavior_def (B : Set ((ℝ → X) × (ℝ → E × E))) :
    IsCycloLosslessPassiveBehavior B = IsCycloLosslessBehavior B passivitySupplyRate := by rfl

@[grind =]
theorem isCycloLosslessPassiveBehavior_iff {B : Set ((ℝ → X) × (ℝ → E × E))} :
    IsCycloLosslessPassiveBehavior B ↔ IsCycloLosslessBehavior B passivitySupplyRate := Iff.rfl

/-- A port behavior `B` is cyclo-passive at base state `x₀ : X` if it is cyclo-dissipative at `x₀`
with respect to `passivitySupplyRate`. -/
def IsCycloPassiveBehaviorAt (B : Set ((ℝ → X) × (ℝ → E × E))) (x₀ : X) : Prop :=
  IsCycloDissipativeBehaviorAt B passivitySupplyRate x₀

/-- Definitional equality for `PaperLib.Dynamics.IsCycloPassiveBehaviorAt`. -/
theorem isCycloPassiveBehaviorAt_def (B : Set ((ℝ → X) × (ℝ → E × E))) (x₀ : X) :
    IsCycloPassiveBehaviorAt B x₀ = IsCycloDissipativeBehaviorAt B passivitySupplyRate x₀ := by rfl

@[grind =]
theorem isCycloPassiveBehaviorAt_iff {B : Set ((ℝ → X) × (ℝ → E × E))} {x₀ : X} :
    IsCycloPassiveBehaviorAt B x₀ ↔ IsCycloDissipativeBehaviorAt B passivitySupplyRate x₀ := Iff.rfl

/-- A port behavior `B` is cyclo-lossless passive at base state `x₀ : X` if it is cyclo-lossless at
`x₀` with respect to `passivitySupplyRate`. -/
def IsCycloLosslessPassiveBehaviorAt (B : Set ((ℝ → X) × (ℝ → E × E))) (x₀ : X) : Prop :=
  IsCycloLosslessBehaviorAt B passivitySupplyRate x₀

/-- Definitional equality for `PaperLib.Dynamics.IsCycloLosslessPassiveBehaviorAt`. -/
theorem isCycloLosslessPassiveBehaviorAt_def (B : Set ((ℝ → X) × (ℝ → E × E))) (x₀ : X) :
    IsCycloLosslessPassiveBehaviorAt B x₀ =
      IsCycloLosslessBehaviorAt B passivitySupplyRate x₀ := by rfl

@[grind =]
theorem isCycloLosslessPassiveBehaviorAt_iff {B : Set ((ℝ → X) × (ℝ → E × E))} {x₀ : X} :
    IsCycloLosslessPassiveBehaviorAt B x₀ ↔
      IsCycloLosslessBehaviorAt B passivitySupplyRate x₀ := Iff.rfl

/-- Sub-behaviors of a passive behavior are passive. -/
theorem IsPassiveBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → E × E))}
    (h : IsPassiveBehavior B) (hB : B' ⊆ B) : IsPassiveBehavior B' :=
  isPassiveBehavior_iff.mpr ((isPassiveBehavior_iff.mp h).mono hB)

/-- Sub-behaviors of a lossless passive behavior are lossless passive. -/
theorem IsLosslessPassiveBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → E × E))}
    (h : IsLosslessPassiveBehavior B) (hB : B' ⊆ B) : IsLosslessPassiveBehavior B' :=
  isLosslessPassiveBehavior_iff.mpr ((isLosslessPassiveBehavior_iff.mp h).mono hB)

/-- Sub-behaviors of a cyclo-passive behavior are cyclo-passive. -/
theorem IsCycloPassiveBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → E × E))}
    (h : IsCycloPassiveBehavior B) (hB : B' ⊆ B) : IsCycloPassiveBehavior B' :=
  isCycloPassiveBehavior_iff.mpr ((isCycloPassiveBehavior_iff.mp h).mono hB)

/-- Sub-behaviors of a cyclo-lossless passive behavior are cyclo-lossless passive. -/
theorem IsCycloLosslessPassiveBehavior.mono {B B' : Set ((ℝ → X) × (ℝ → E × E))}
    (h : IsCycloLosslessPassiveBehavior B) (hB : B' ⊆ B) : IsCycloLosslessPassiveBehavior B' :=
  isCycloLosslessPassiveBehavior_iff.mpr ((isCycloLosslessPassiveBehavior_iff.mp h).mono hB)

/-- Every lossless passive behavior is passive. -/
theorem IsLosslessPassiveBehavior.isPassiveBehavior {B : Set ((ℝ → X) × (ℝ → E × E))}
    (h : IsLosslessPassiveBehavior B) : IsPassiveBehavior B :=
  isPassiveBehavior_iff.mpr (isLosslessPassiveBehavior_iff.mp h).isDissipativeBehavior

/-- Every passive behavior is cyclo-passive. -/
theorem IsPassiveBehavior.isCycloPassiveBehavior {B : Set ((ℝ → X) × (ℝ → E × E))}
    (h : IsPassiveBehavior B) : IsCycloPassiveBehavior B :=
  isCycloPassiveBehavior_iff.mpr (isPassiveBehavior_iff.mp h).isCycloDissipativeBehavior

/-- Every lossless passive behavior is cyclo-lossless passive. -/
theorem IsLosslessPassiveBehavior.isCycloLosslessPassiveBehavior
    {B : Set ((ℝ → X) × (ℝ → E × E))} (h : IsLosslessPassiveBehavior B) :
    IsCycloLosslessPassiveBehavior B :=
  isCycloLosslessPassiveBehavior_iff.mpr
    (isLosslessPassiveBehavior_iff.mp h).isCycloLosslessBehavior

/-- Every cyclo-lossless passive behavior is cyclo-passive. -/
theorem IsCycloLosslessPassiveBehavior.isCycloPassiveBehavior
    {B : Set ((ℝ → X) × (ℝ → E × E))} (h : IsCycloLosslessPassiveBehavior B) :
    IsCycloPassiveBehavior B :=
  isCycloPassiveBehavior_iff.mpr
    (isCycloLosslessPassiveBehavior_iff.mp h).isCycloDissipativeBehavior

/-- Cyclo-lossless passivity at `x₀` implies cyclo-passivity at `x₀`. -/
theorem IsCycloLosslessPassiveBehaviorAt.isCycloPassiveBehaviorAt
    {B : Set ((ℝ → X) × (ℝ → E × E))} {x₀ : X} (h : IsCycloLosslessPassiveBehaviorAt B x₀) :
    IsCycloPassiveBehaviorAt B x₀ :=
  isCycloPassiveBehaviorAt_iff.mpr
    (isCycloLosslessPassiveBehaviorAt_iff.mp h).isCycloDissipativeBehaviorAt

/-- Basepoint decomposition of cyclo-passivity. -/
theorem isCycloPassiveBehavior_iff_forall_at {B : Set ((ℝ → X) × (ℝ → E × E))} :
    IsCycloPassiveBehavior B ↔ ∀ x₀ : X, IsCycloPassiveBehaviorAt B x₀ :=
  isCycloDissipativeBehavior_iff_forall_at

/-- Basepoint decomposition of cyclo-lossless passivity. -/
theorem isCycloLosslessPassiveBehavior_iff_forall_at {B : Set ((ℝ → X) × (ℝ → E × E))} :
    IsCycloLosslessPassiveBehavior B ↔ ∀ x₀ : X, IsCycloLosslessPassiveBehaviorAt B x₀ :=
  isCycloLosslessBehavior_iff_forall_at

/-- Along any trajectory `xw ∈ B` initialized at a zero-storage state `S (xw.1 0) = 0` of a
passive storage function `S`, the stored energy `S (xw.1 t)` never exceeds the cumulative supplied
work `∫ τ in 0..t, inner ℝ (xw.2 τ).2 (xw.2 τ).1` for `0 ≤ t`. -/
theorem le_integral_passivity_of_grounded
    {B : Set ((ℝ → X) × (ℝ → E × E))} {S : X → ℝ}
    (hS : IsStorageFunction B passivitySupplyRate S)
    {xw : (ℝ → X) × (ℝ → E × E)} (hxw : xw ∈ B)
    (h0 : S (xw.1 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    S (xw.1 t) ≤ ∫ τ in (0 : ℝ)..t, inner ℝ (xw.2 τ).2 (xw.2 τ).1 := by
  have hdiss := ((isStorageFunction_iff.mp hS) xw hxw 0 t ht).2
  rw [h0, sub_zero] at hdiss
  exact hdiss

/-- Rest-state passivity inequality: for a nonnegative passive storage function `S`, any
trajectory `xw ∈ B` starting at a grounded state `S (xw.1 0) = 0` absorbs nonnegative cumulative
energy `0 ≤ ∫ τ in 0..t, inner ℝ (xw.2 τ).2 (xw.2 τ).1` for every `0 ≤ t`. -/
theorem nonneg_integral_passivity_of_grounded
    {B : Set ((ℝ → X) × (ℝ → E × E))} {S : X → ℝ}
    (hS : IsStorageFunction B passivitySupplyRate S) (hS₀ : ∀ x, 0 ≤ S x)
    {xw : (ℝ → X) × (ℝ → E × E)} (hxw : xw ∈ B)
    (h0 : S (xw.1 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ τ in (0 : ℝ)..t, inner ℝ (xw.2 τ).2 (xw.2 τ).1 :=
  hS.nonneg_integral_of_nonneg hS₀ hxw h0 ht

/-- Rest-state lossless energy balance: for a lossless passive storage function `S`, any trajectory
`xw ∈ B` starting at `S (xw.1 0) = 0` satisfies
`∫ τ in 0..t, inner ℝ (xw.2 τ).2 (xw.2 τ).1 = S (xw.1 t)` for every `0 ≤ t`. -/
theorem eq_integral_passivity_of_lossless_grounded {B : Set ((ℝ → X) × (ℝ → E × E))} {S : X → ℝ}
    (hS : IsLosslessStorageFunction B passivitySupplyRate S) {xw : (ℝ → X) × (ℝ → E × E)}
    (hxw : xw ∈ B) (h0 : S (xw.1 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, inner ℝ (xw.2 τ).2 (xw.2 τ).1) = S (xw.1 t) := by
  have hbal := ((isLosslessStorageFunction_iff.mp hS) xw hxw 0 t ht).2
  rw [h0, sub_zero] at hbal; exact hbal.symm

/-- Passive available storage vanishes at any grounded state `S x₀ = 0` of a nonnegative passive
storage function `S`. -/
theorem availableStorage_passivity_eq_zero_of_grounded
    {B : Set ((ℝ → X) × (ℝ → E × E))} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B passivitySupplyRate S) (hS₀ : ∀ x, 0 ≤ S x) (hx₀ : S x₀ = 0) :
    availableStorage B passivitySupplyRate x₀ = 0 := availableStorage_eq_zero_of_grounded hS hS₀ hx₀

/-- Real passive available storage vanishes at any grounded state `S x₀ = 0` of a nonnegative
passive storage function `S`. -/
theorem realAvailableStorage_passivity_eq_zero_of_grounded
    {B : Set ((ℝ → X) × (ℝ → E × E))} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B passivitySupplyRate S) (hS₀ : ∀ x, 0 ≤ S x) (hx₀ : S x₀ = 0) :
    realAvailableStorage B passivitySupplyRate x₀ = 0 :=
  realAvailableStorage_eq_zero_of_grounded hS hS₀ hx₀

/-- Available-storage characterization of passivity on stationary state behaviors. -/
theorem isPassiveBehavior_iff_availableStorage_ne_top {B : Set ((ℝ → X) × (ℝ → E × E))}
    (hstat : IsStationaryStateBehavior B)
    (hloc : HasLocallyIntegrableSupply B passivitySupplyRate) :
    IsPassiveBehavior B ↔ ∀ x : X, availableStorage B passivitySupplyRate x ≠ ⊤ :=
  isDissipativeBehavior_iff_availableStorage_ne_top hstat hloc

end PassivityHierarchy

/-! ### Parallel port interconnection -/

section ParallelInterconnection

/-- Parallel port interconnection `B₁ ∥ B₂` on product state space `X₁ × X₂`, sharing the port
input trajectory `u` and summing port output trajectories `y t = y₁ t + y₂ t`. -/
def parallelPortBehavior {X₁ X₂ E : Type*} [Add E]
    (B₁ : Set ((ℝ → X₁) × (ℝ → E × E))) (B₂ : Set ((ℝ → X₂) × (ℝ → E × E))) :
    Set ((ℝ → X₁ × X₂) × (ℝ → E × E)) :=
  {xw | ∃ y₁ y₂ : ℝ → E,
    ((fun t ↦ (xw.1 t).1), (fun t ↦ ((xw.2 t).1, y₁ t))) ∈ B₁ ∧
      ((fun t ↦ (xw.1 t).2), (fun t ↦ ((xw.2 t).1, y₂ t))) ∈ B₂ ∧
      ∀ t : ℝ, (xw.2 t).2 = y₁ t + y₂ t}

/-- Definitional equality for `PaperLib.Dynamics.parallelPortBehavior`. -/
theorem parallelPortBehavior_def {X₁ X₂ E : Type*} [Add E]
    (B₁ : Set ((ℝ → X₁) × (ℝ → E × E))) (B₂ : Set ((ℝ → X₂) × (ℝ → E × E))) :
    parallelPortBehavior B₁ B₂ =
      {xw : (ℝ → X₁ × X₂) × (ℝ → E × E) | ∃ y₁ y₂ : ℝ → E,
        ((fun t ↦ (xw.1 t).1), (fun t ↦ ((xw.2 t).1, y₁ t))) ∈ B₁ ∧
          ((fun t ↦ (xw.1 t).2), (fun t ↦ ((xw.2 t).1, y₂ t))) ∈ B₂ ∧
          ∀ t : ℝ, (xw.2 t).2 = y₁ t + y₂ t} := by rfl

@[grind =]
theorem mem_parallelPortBehavior_iff {X₁ X₂ E : Type*} [Add E]
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    {xw : (ℝ → X₁ × X₂) × (ℝ → E × E)} :
    xw ∈ parallelPortBehavior B₁ B₂ ↔ ∃ y₁ y₂ : ℝ → E,
      ((fun t ↦ (xw.1 t).1), (fun t ↦ ((xw.2 t).1, y₁ t))) ∈ B₁ ∧
        ((fun t ↦ (xw.1 t).2), (fun t ↦ ((xw.2 t).1, y₂ t))) ∈ B₂ ∧
        ∀ t : ℝ, (xw.2 t).2 = y₁ t + y₂ t := Iff.rfl

section InnerProductParallel

variable {X₁ X₂ E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem passivitySupplyRate_eq_of_output_add {uy : ℝ → E × E} {y₁ y₂ : ℝ → E}
    (hy : ∀ t : ℝ, (uy t).2 = y₁ t + y₂ t) :
    (fun t ↦ passivitySupplyRate (uy t)) =
      fun t ↦ passivitySupplyRate ((uy t).1, y₁ t) + passivitySupplyRate ((uy t).1, y₂ t) :=
  funext fun t ↦ by
    rw [passivitySupplyRate_apply, passivitySupplyRate_apply, passivitySupplyRate_apply,
      hy t, inner_add_left]

/-- Parallel port interconnection preserves local integrability of `passivitySupplyRate`. -/
theorem HasLocallyIntegrableSupply.parallelPortBehavior
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    (h₁ : HasLocallyIntegrableSupply B₁ passivitySupplyRate)
    (h₂ : HasLocallyIntegrableSupply B₂ passivitySupplyRate) :
    HasLocallyIntegrableSupply (PaperLib.Dynamics.parallelPortBehavior B₁ B₂)
      passivitySupplyRate := by
  rw [hasLocallyIntegrableSupply_iff] at h₁ h₂ ⊢
  rintro xw ⟨y₁, y₂, hmem₁, hmem₂, hy⟩ t₁ t₂
  rw [passivitySupplyRate_eq_of_output_add hy]
  exact (h₁ _ hmem₁ t₁ t₂).add (h₂ _ hmem₂ t₁ t₂)

/-- Sum storage `x ↦ S₁ x.1 + S₂ x.2` is a passive storage function on `parallelPortBehavior B₁ B₂`
whenever `S₁` and `S₂` are passive storage functions on `B₁` and `B₂`. -/
theorem IsStorageFunction.parallelPortBehavior
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    {S₁ : X₁ → ℝ} {S₂ : X₂ → ℝ}
    (h₁ : IsStorageFunction B₁ passivitySupplyRate S₁)
    (h₂ : IsStorageFunction B₂ passivitySupplyRate S₂) :
    IsStorageFunction (PaperLib.Dynamics.parallelPortBehavior B₁ B₂) passivitySupplyRate
      (fun x ↦ S₁ x.1 + S₂ x.2) := by
  rw [isStorageFunction_iff] at h₁ h₂ ⊢
  rintro xw ⟨y₁, y₂, hmem₁, hmem₂, hy⟩ t₁ t₂ hle
  obtain ⟨hint₁, hsub₁⟩ := h₁ _ hmem₁ t₁ t₂ hle
  obtain ⟨hint₂, hsub₂⟩ := h₂ _ hmem₂ t₁ t₂ hle
  dsimp only at hint₁ hint₂ hsub₁ hsub₂
  rw [passivitySupplyRate_eq_of_output_add hy]
  refine ⟨hint₁.add hint₂, ?_⟩
  rw [intervalIntegral.integral_add hint₁ hint₂]
  linarith

/-- Sum storage `x ↦ S₁ x.1 + S₂ x.2` is a lossless passive storage function on
`parallelPortBehavior B₁ B₂` whenever `S₁` and `S₂` are lossless passive storage functions on `B₁`
and `B₂`. -/
theorem IsLosslessStorageFunction.parallelPortBehavior
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    {S₁ : X₁ → ℝ} {S₂ : X₂ → ℝ}
    (h₁ : IsLosslessStorageFunction B₁ passivitySupplyRate S₁)
    (h₂ : IsLosslessStorageFunction B₂ passivitySupplyRate S₂) :
    IsLosslessStorageFunction (PaperLib.Dynamics.parallelPortBehavior B₁ B₂) passivitySupplyRate
      (fun x ↦ S₁ x.1 + S₂ x.2) := by
  rw [isLosslessStorageFunction_iff] at h₁ h₂ ⊢
  rintro xw ⟨y₁, y₂, hmem₁, hmem₂, hy⟩ t₁ t₂ hle
  obtain ⟨hint₁, heq₁⟩ := h₁ _ hmem₁ t₁ t₂ hle
  obtain ⟨hint₂, heq₂⟩ := h₂ _ hmem₂ t₁ t₂ hle
  dsimp only at hint₁ hint₂ heq₁ heq₂
  rw [passivitySupplyRate_eq_of_output_add hy]
  refine ⟨hint₁.add hint₂, ?_⟩
  rw [intervalIntegral.integral_add hint₁ hint₂]
  linarith

/-- Parallel port interconnection of two passive behaviors is passive. -/
theorem IsPassiveBehavior.parallelPortBehavior
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    (h₁ : IsPassiveBehavior B₁) (h₂ : IsPassiveBehavior B₂) :
    IsPassiveBehavior (PaperLib.Dynamics.parallelPortBehavior B₁ B₂) := by
  rw [isPassiveBehavior_iff, isDissipativeBehavior_iff] at h₁ h₂ ⊢
  obtain ⟨S₁, hS₁₀, hS₁⟩ := h₁
  obtain ⟨S₂, hS₂₀, hS₂⟩ := h₂
  exact ⟨fun x ↦ S₁ x.1 + S₂ x.2, fun x ↦ add_nonneg (hS₁₀ x.1) (hS₂₀ x.2),
    hS₁.parallelPortBehavior hS₂⟩

/-- Parallel port interconnection of two lossless passive behaviors is lossless passive. -/
theorem IsLosslessPassiveBehavior.parallelPortBehavior
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    (h₁ : IsLosslessPassiveBehavior B₁) (h₂ : IsLosslessPassiveBehavior B₂) :
    IsLosslessPassiveBehavior (PaperLib.Dynamics.parallelPortBehavior B₁ B₂) := by
  rw [isLosslessPassiveBehavior_iff, isLosslessBehavior_iff] at h₁ h₂ ⊢
  obtain ⟨S₁, hS₁₀, hS₁⟩ := h₁
  obtain ⟨S₂, hS₂₀, hS₂⟩ := h₂
  exact ⟨fun x ↦ S₁ x.1 + S₂ x.2, fun x ↦ add_nonneg (hS₁₀ x.1) (hS₂₀ x.2),
    hS₁.parallelPortBehavior hS₂⟩

/-- Parallel port interconnection of two cyclo-passive behaviors is cyclo-passive. -/
theorem IsCycloPassiveBehavior.parallelPortBehavior
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    (h₁ : IsCycloPassiveBehavior B₁) (h₂ : IsCycloPassiveBehavior B₂) :
    IsCycloPassiveBehavior (PaperLib.Dynamics.parallelPortBehavior B₁ B₂) := by
  rw [isCycloPassiveBehavior_iff, isCycloDissipativeBehavior_iff] at h₁ h₂ ⊢
  rintro xw ⟨y₁, y₂, hmem₁, hmem₂, hy⟩ t₁ t₂ hle hx
  have hx₁ : (xw.1 t₂).1 = (xw.1 t₁).1 := congrArg Prod.fst hx
  have hx₂ : (xw.1 t₂).2 = (xw.1 t₁).2 := congrArg Prod.snd hx
  obtain ⟨hint₁, hge₁⟩ := h₁ _ hmem₁ t₁ t₂ hle hx₁
  obtain ⟨hint₂, hge₂⟩ := h₂ _ hmem₂ t₁ t₂ hle hx₂
  dsimp only at hint₁ hint₂ hge₁ hge₂
  rw [passivitySupplyRate_eq_of_output_add hy]
  refine ⟨hint₁.add hint₂, ?_⟩
  rw [intervalIntegral.integral_add hint₁ hint₂]
  exact add_nonneg hge₁ hge₂

/-- Parallel port interconnection of two cyclo-lossless passive behaviors is cyclo-lossless
passive. -/
theorem IsCycloLosslessPassiveBehavior.parallelPortBehavior
    {B₁ : Set ((ℝ → X₁) × (ℝ → E × E))} {B₂ : Set ((ℝ → X₂) × (ℝ → E × E))}
    (h₁ : IsCycloLosslessPassiveBehavior B₁) (h₂ : IsCycloLosslessPassiveBehavior B₂) :
    IsCycloLosslessPassiveBehavior (PaperLib.Dynamics.parallelPortBehavior B₁ B₂) := by
  rw [isCycloLosslessPassiveBehavior_iff, isCycloLosslessBehavior_iff] at h₁ h₂ ⊢
  rintro xw ⟨y₁, y₂, hmem₁, hmem₂, hy⟩ t₁ t₂ hle hx
  have hx₁ : (xw.1 t₂).1 = (xw.1 t₁).1 := congrArg Prod.fst hx
  have hx₂ : (xw.1 t₂).2 = (xw.1 t₁).2 := congrArg Prod.snd hx
  obtain ⟨hint₁, heq₁⟩ := h₁ _ hmem₁ t₁ t₂ hle hx₁
  obtain ⟨hint₂, heq₂⟩ := h₂ _ hmem₂ t₁ t₂ hle hx₂
  dsimp only at hint₁ hint₂ heq₁ heq₂
  rw [passivitySupplyRate_eq_of_output_add hy]
  refine ⟨hint₁.add hint₂, ?_⟩
  rw [intervalIntegral.integral_add hint₁ hint₂, heq₁, heq₂, add_zero]

end InnerProductParallel

end ParallelInterconnection

/-! ### Lossless gyrator-coupled two-port benchmark -/

section GyratorBenchmark

/-- Carathéodory two-port gyrator-coupled integrator behavior `ẋ₁ = -ω x₂ + u₁`,
`ẋ₂ = ω x₁ + u₂` (in integral form from `t = 0`), `y = (x₁, x₂)` on state space `ℝ × ℝ` and
Euclidean port space `EuclideanSpace ℝ (Fin 2)` with locally Lebesgue-integrable inputs. -/
def gyratorPortBehavior (ω : ℝ) :
    Set ((ℝ → ℝ × ℝ) × (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
  {xw | Continuous xw.1 ∧
    (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ (xw.2 t).1.ofLp 0) MeasureTheory.volume t₁ t₂) ∧
    (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ (xw.2 t).1.ofLp 1) MeasureTheory.volume t₁ t₂) ∧
    (∀ t : ℝ, (xw.1 t).1 = (xw.1 0).1 +
      ∫ τ in (0 : ℝ)..t, (-ω * (xw.1 τ).2 + (xw.2 τ).1.ofLp 0)) ∧
    (∀ t : ℝ, (xw.1 t).2 = (xw.1 0).2 +
      ∫ τ in (0 : ℝ)..t, (ω * (xw.1 τ).1 + (xw.2 τ).1.ofLp 1)) ∧
    ∀ t : ℝ, (xw.2 t).2 = WithLp.toLp 2 ![(xw.1 t).1, (xw.1 t).2]}

/-- Definitional equality for `PaperLib.Dynamics.gyratorPortBehavior`. -/
theorem gyratorPortBehavior_def (ω : ℝ) :
    gyratorPortBehavior ω =
      {xw : (ℝ → ℝ × ℝ) × (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) |
        Continuous xw.1 ∧
          (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ (xw.2 t).1.ofLp 0) MeasureTheory.volume t₁ t₂) ∧
          (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ (xw.2 t).1.ofLp 1) MeasureTheory.volume t₁ t₂) ∧
          (∀ t : ℝ, (xw.1 t).1 = (xw.1 0).1 +
            ∫ τ in (0 : ℝ)..t, (-ω * (xw.1 τ).2 + (xw.2 τ).1.ofLp 0)) ∧
          (∀ t : ℝ, (xw.1 t).2 = (xw.1 0).2 +
            ∫ τ in (0 : ℝ)..t, (ω * (xw.1 τ).1 + (xw.2 τ).1.ofLp 1)) ∧
          ∀ t : ℝ, (xw.2 t).2 = WithLp.toLp 2 ![(xw.1 t).1, (xw.1 t).2]} := by rfl

@[grind =]
theorem mem_gyratorPortBehavior_iff {ω : ℝ}
    {xw : (ℝ → ℝ × ℝ) × (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} :
    xw ∈ gyratorPortBehavior ω ↔ Continuous xw.1 ∧
      (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ (xw.2 t).1.ofLp 0) MeasureTheory.volume t₁ t₂) ∧
      (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ (xw.2 t).1.ofLp 1) MeasureTheory.volume t₁ t₂) ∧
      (∀ t : ℝ, (xw.1 t).1 = (xw.1 0).1 +
        ∫ τ in (0 : ℝ)..t, (-ω * (xw.1 τ).2 + (xw.2 τ).1.ofLp 0)) ∧
      (∀ t : ℝ, (xw.1 t).2 = (xw.1 0).2 +
        ∫ τ in (0 : ℝ)..t, (ω * (xw.1 τ).1 + (xw.2 τ).1.ofLp 1)) ∧
      ∀ t : ℝ, (xw.2 t).2 = WithLp.toLp 2 ![(xw.1 t).1, (xw.1 t).2] := Iff.rfl

private theorem gyrator_rhs₁_intervalIntegrable {ω : ℝ}
    {xw : (ℝ → ℝ × ℝ) × (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hxw : xw ∈ gyratorPortBehavior ω) (t₁ t₂ : ℝ) :
    IntervalIntegrable (fun τ ↦ -ω * (xw.1 τ).2 + (xw.2 τ).1.ofLp 0)
      MeasureTheory.volume t₁ t₂ := by
  obtain ⟨hx_cont, hu0, -, -, -, -⟩ := hxw
  exact ((continuous_const.mul hx_cont.snd).intervalIntegrable t₁ t₂).add (hu0 t₁ t₂)

private theorem gyrator_rhs₂_intervalIntegrable {ω : ℝ}
    {xw : (ℝ → ℝ × ℝ) × (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hxw : xw ∈ gyratorPortBehavior ω) (t₁ t₂ : ℝ) :
    IntervalIntegrable (fun τ ↦ ω * (xw.1 τ).1 + (xw.2 τ).1.ofLp 1)
      MeasureTheory.volume t₁ t₂ := by
  obtain ⟨hx_cont, -, hu1, -, -, -⟩ := hxw
  exact ((continuous_const.mul hx_cont.fst).intervalIntegrable t₁ t₂).add (hu1 t₁ t₂)

private theorem concat_integral_from_zero {x₁ x₂ f₁ f₂ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hmatch : x₁ T = x₂ 0)
    (hf₁ : ∀ a b : ℝ, IntervalIntegrable f₁ MeasureTheory.volume a b)
    (hf₂ : ∀ a b : ℝ, IntervalIntegrable f₂ MeasureTheory.volume a b)
    (hx₁ : ∀ t : ℝ, x₁ t = x₁ 0 + ∫ τ in (0 : ℝ)..t, f₁ τ)
    (hx₂ : ∀ t : ℝ, x₂ t = x₂ 0 + ∫ τ in (0 : ℝ)..t, f₂ τ)
    (t : ℝ) :
    concatTraj x₁ x₂ T t = concatTraj x₁ x₂ T 0 +
      ∫ τ in (0 : ℝ)..t, concatTraj f₁ f₂ T τ := by
  rw [concatTraj_zero_of_nonneg hT]
  rcases le_or_gt t T with htT | hTt
  · rw [concatTraj_of_le htT, hx₁ t]
    congr 1
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    rcases le_total 0 t with h0t | ht0
    · rw [Set.uIoc_of_le h0t] at hτ
      exact (concatTraj_of_le (hτ.2.trans htT)).symm
    · rw [Set.uIoc_comm, Set.uIoc_of_le ht0] at hτ
      exact (concatTraj_of_le (hτ.2.trans hT)).symm
  · rw [concatTraj_of_lt hTt]
    have hsub : 0 ≤ t - T := sub_nonneg.mpr hTt.le
    have hsplit := integral_concatTraj_of_nonneg hT hsub (hf₁ 0 T) (hf₂ 0 (t - T))
    have ht_eq : T + (t - T) = t := add_sub_cancel T t
    rw [ht_eq] at hsplit
    rw [hsplit]
    have h1 := hx₁ T
    have h2 := hx₂ (t - T)
    linarith

private theorem shift_integral_from_zero {x f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b)
    (hx : ∀ t : ℝ, x t = x 0 + ∫ τ in (0 : ℝ)..t, f τ) (τ₀ t : ℝ) :
    shiftTraj x τ₀ t = shiftTraj x τ₀ 0 + ∫ τ in (0 : ℝ)..t, shiftTraj f τ₀ τ := by
  simp only [shiftTraj_apply, zero_add]
  have htr := integral_shiftTraj f τ₀ 0 t
  simp only [shiftTraj_apply, zero_add] at htr
  rw [htr]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hf 0 τ₀) (hf τ₀ (t + τ₀))
  linarith [hx (t + τ₀), hx τ₀]

/-- The gyrator-coupled two-port behavior `gyratorPortBehavior ω` is a stationary Markov state
behavior for every coupling frequency `ω : ℝ`. -/
theorem isStationaryStateBehavior_gyratorPortBehavior (ω : ℝ) :
    IsStationaryStateBehavior (gyratorPortBehavior ω) := by
  rw [isStationaryStateBehavior_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ω * z.2, -ω * z.1]
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.1, z.2]
    refine ⟨(fun _ ↦ z, fun _ ↦ (u₀, y₀)), ⟨continuous_const,
      fun t₁ t₂ ↦ intervalIntegrable_const, fun t₁ t₂ ↦ intervalIntegrable_const,
      fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ rfl⟩, rfl⟩
    · have hzero : (fun _ : ℝ ↦ -ω * z.2 + u₀.ofLp 0) = fun _ ↦ (0 : ℝ) :=
        funext fun _ ↦ by change -ω * z.2 + ω * z.2 = 0; ring
      dsimp only
      rw [hzero, intervalIntegral.integral_zero, add_zero]
    · have hzero : (fun _ : ℝ ↦ ω * z.1 + u₀.ofLp 1) = fun _ ↦ (0 : ℝ) :=
        funext fun _ ↦ by change ω * z.1 + -ω * z.1 = 0; ring
      dsimp only
      rw [hzero, intervalIntegral.integral_zero, add_zero]
  · intro xw hxw τ₀
    have hf₁ := gyrator_rhs₁_intervalIntegrable hxw
    have hf₂ := gyrator_rhs₂_intervalIntegrable hxw
    obtain ⟨hx_cont, hu0, hu1, hx1, hx2, hy⟩ := hxw
    simp only [mem_gyratorPortBehavior_iff, shiftTraj_def]
    refine ⟨hx_cont.comp (continuous_id.add continuous_const),
      fun t₁ t₂ ↦ by
        simpa only [shiftTraj_def] using intervalIntegrable_shiftTraj (hu0 (t₁ + τ₀) (t₂ + τ₀)),
      fun t₁ t₂ ↦ by
        simpa only [shiftTraj_def] using intervalIntegrable_shiftTraj (hu1 (t₁ + τ₀) (t₂ + τ₀)),
      fun t ↦ by simpa only [shiftTraj_def] using shift_integral_from_zero hf₁ hx1 τ₀ t,
      fun t ↦ by simpa only [shiftTraj_def] using shift_integral_from_zero hf₂ hx2 τ₀ t,
      fun t ↦ hy (t + τ₀)⟩
  · intro xw₁ hxw₁ xw₂ hxw₂ T hT hmatch
    have hf₁_1 := gyrator_rhs₁_intervalIntegrable hxw₁
    have hf₁_2 := gyrator_rhs₁_intervalIntegrable hxw₂
    have hf₂_1 := gyrator_rhs₂_intervalIntegrable hxw₁
    have hf₂_2 := gyrator_rhs₂_intervalIntegrable hxw₂
    obtain ⟨hx₁_cont, hu₁_0, hu₁_1, hx₁_1, hx₁_2, hy₁⟩ := hxw₁
    obtain ⟨hx₂_cont, hu₂_0, hu₂_1, hx₂_1, hx₂_2, hy₂⟩ := hxw₂
    have hxc_cont : Continuous (concatTraj xw₁.1 xw₂.1 T) := by
      rw [concatTraj_def]
      refine Continuous.if_le hx₁_cont (hx₂_cont.comp (continuous_id.sub continuous_const))
        continuous_id continuous_const fun t ht ↦ ?_
      rw [ht, sub_self, hmatch]
    have huc0 := comp_concatTraj
      (fun uy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ uy.1.ofLp 0) xw₁.2 xw₂.2 T
    have huc1 := comp_concatTraj
      (fun uy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ uy.1.ofLp 1) xw₁.2 xw₂.2 T
    refine ⟨hxc_cont,
      fun t₁ t₂ ↦ huc0 ▸ intervalIntegrable_concatTraj hu₁_0 hu₂_0 T t₁ t₂,
      fun t₁ t₂ ↦ huc1 ▸ intervalIntegrable_concatTraj hu₁_1 hu₂_1 T t₁ t₂,
      fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ by by_cases ht : t ≤ T <;> simp [concatTraj_apply, ht, hy₁, hy₂]⟩
    · have hfun_fst := comp_concatTraj Prod.fst xw₁.1 xw₂.1 T
      have hrhs : (fun τ ↦ -ω * (concatTraj xw₁.1 xw₂.1 T τ).2 +
            (concatTraj xw₁.2 xw₂.2 T τ).1.ofLp 0) =
          concatTraj (fun τ ↦ -ω * (xw₁.1 τ).2 + (xw₁.2 τ).1.ofLp 0)
            (fun τ ↦ -ω * (xw₂.1 τ).2 + (xw₂.2 τ).1.ofLp 0) T := by
        ext τ; by_cases hτ : τ ≤ T <;> simp [concatTraj_apply, hτ]
      rw [hrhs]
      simpa only [← hfun_fst] using
        concat_integral_from_zero hT (congrArg Prod.fst hmatch) hf₁_1 hf₁_2 hx₁_1 hx₂_1 t
    · have hfun_snd := comp_concatTraj Prod.snd xw₁.1 xw₂.1 T
      have hrhs : (fun τ ↦ ω * (concatTraj xw₁.1 xw₂.1 T τ).1 +
            (concatTraj xw₁.2 xw₂.2 T τ).1.ofLp 1) =
          concatTraj (fun τ ↦ ω * (xw₁.1 τ).1 + (xw₁.2 τ).1.ofLp 1)
            (fun τ ↦ ω * (xw₂.1 τ).1 + (xw₂.2 τ).1.ofLp 1) T := by
        ext τ; by_cases hτ : τ ≤ T <;> simp [concatTraj_apply, hτ]
      rw [hrhs]
      simpa only [← hfun_snd] using
        concat_integral_from_zero hT (congrArg Prod.snd hmatch) hf₂_1 hf₂_2 hx₁_2 hx₂_2 t

/-- Local interval integrability of `passivitySupplyRate` along `gyratorPortBehavior ω`. -/
theorem hasLocallyIntegrableSupply_gyratorPortBehavior (ω : ℝ) :
    HasLocallyIntegrableSupply (gyratorPortBehavior ω) passivitySupplyRate := by
  rw [hasLocallyIntegrableSupply_iff]
  intro xw hxw t₁ t₂
  obtain ⟨hx_cont, hu0, hu1, -, -, hy⟩ := hxw
  have hsupply : (fun t ↦ passivitySupplyRate (xw.2 t)) =
      fun t ↦ (xw.1 t).1 * (xw.2 t).1.ofLp 0 + (xw.1 t).2 * (xw.2 t).1.ofLp 1 := by
    ext t
    rw [passivitySupplyRate_euclideanSpace, Fin.sum_univ_two, hy t]
    rfl
  rw [hsupply]
  exact ((hu0 t₁ t₂).continuousOn_mul hx_cont.fst.continuousOn).add
    ((hu1 t₁ t₂).continuousOn_mul hx_cont.snd.continuousOn)

private theorem ac_and_ae_deriv_of_integral_from_zero {g f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b)
    (hg : ∀ t : ℝ, g t = g 0 + ∫ τ in (0 : ℝ)..t, f τ)
    (t₁ t₂ : ℝ) :
    AbsolutelyContinuousOnInterval g t₁ t₂ ∧
      ∀ᵐ t, t ∈ Set.uIcc t₁ t₂ → HasDerivAt g (f t) t := by
  have hshift : ∀ t : ℝ, g t = g t₁ + ∫ τ in t₁..t, f τ := by
    intro t
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hf 0 t₁) (hf t₁ t)
    linarith [hg t, hg t₁]
  have hfun : g = fun t ↦ g t₁ + ∫ τ in t₁..t, f τ := funext hshift
  constructor
  · rw [hfun]
    have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ g t₁) t₁ t₂ :=
      (LipschitzWith.const' (K := 0) (g t₁)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_int : AbsolutelyContinuousOnInterval (fun t ↦ ∫ τ in t₁..t, f τ) t₁ t₂ :=
      (hf t₁ t₂).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
    exact hac_const.fun_add hac_int
  · filter_upwards [(hf t₁ t₂).ae_hasDerivAt_integral] with t ht ht_mem
    rw [hfun]
    exact (ht ht_mem t₁ Set.left_mem_uIcc).const_add (g t₁)

/-- The quadratic energy `S(x₁, x₂) = (1 / 2) * (x₁ ^ 2 + x₂ ^ 2)` is a lossless passive storage
function for `gyratorPortBehavior ω`. -/
theorem isLosslessStorageFunction_gyratorPortBehavior (ω : ℝ) :
    IsLosslessStorageFunction (gyratorPortBehavior ω) passivitySupplyRate
      (fun x ↦ (1 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2)) := by
  apply isLosslessStorageFunction_of_absolutelyContinuousOnInterval
  intro xw hxw t₁ t₂ hle
  have hf₁ := gyrator_rhs₁_intervalIntegrable hxw
  have hf₂ := gyrator_rhs₂_intervalIntegrable hxw
  have hs_int :=
    (hasLocallyIntegrableSupply_iff.mp (hasLocallyIntegrableSupply_gyratorPortBehavior ω))
      xw hxw t₁ t₂
  obtain ⟨-, -, -, hx1, hx2, hy⟩ := hxw
  obtain ⟨hac₁, hderiv₁⟩ := ac_and_ae_deriv_of_integral_from_zero hf₁ hx1 t₁ t₂
  obtain ⟨hac₂, hderiv₂⟩ := ac_and_ae_deriv_of_integral_from_zero hf₂ hx2 t₁ t₂
  have hac_sq₁ : AbsolutelyContinuousOnInterval (fun τ ↦ (xw.1 τ).1 ^ 2) t₁ t₂ := by
    simpa only [sq] using hac₁.fun_mul hac₁
  have hac_sq₂ : AbsolutelyContinuousOnInterval (fun τ ↦ (xw.1 τ).2 ^ 2) t₁ t₂ := by
    simpa only [sq] using hac₂.fun_mul hac₂
  refine ⟨(hac_sq₁.fun_add hac_sq₂).const_mul (1 / 2 : ℝ), hs_int, ?_⟩
  filter_upwards [hderiv₁, hderiv₂] with t hd₁ hd₂ ht_mem
  have ht_uIcc : t ∈ Set.uIcc t₁ t₂ := by
    rw [Set.uIcc_of_le hle]
    exact ⟨ht_mem.1.le, ht_mem.2⟩
  have hS_deriv : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ((xw.1 τ).1 ^ 2 + (xw.1 τ).2 ^ 2))
      ((1 / 2 : ℝ) * (2 * (xw.1 t).1 ^ (2 - 1) * (-ω * (xw.1 t).2 + (xw.2 t).1.ofLp 0) +
        2 * (xw.1 t).2 ^ (2 - 1) * (ω * (xw.1 t).1 + (xw.2 t).1.ofLp 1))) t :=
    (((hd₁ ht_uIcc).pow 2).add ((hd₂ ht_uIcc).pow 2)).const_mul (1 / 2 : ℝ)
  rw [hS_deriv.deriv, passivitySupplyRate_euclideanSpace, Fin.sum_univ_two, hy t]
  change (1 / 2 : ℝ) * (2 * (xw.1 t).1 ^ 1 * (-ω * (xw.1 t).2 + (xw.2 t).1.ofLp 0) +
      2 * (xw.1 t).2 ^ 1 * (ω * (xw.1 t).1 + (xw.2 t).1.ofLp 1)) =
    (xw.1 t).1 * (xw.2 t).1.ofLp 0 + (xw.1 t).2 * (xw.2 t).1.ofLp 1
  ring

/-- `gyratorPortBehavior ω` is lossless passive for every `ω : ℝ`. -/
theorem isLosslessPassiveBehavior_gyratorPortBehavior (ω : ℝ) :
    IsLosslessPassiveBehavior (gyratorPortBehavior ω) := by
  rw [isLosslessPassiveBehavior_iff, isLosslessBehavior_iff]
  exact ⟨fun x ↦ (1 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2), fun x ↦ by positivity,
    isLosslessStorageFunction_gyratorPortBehavior ω⟩

/-- `gyratorPortBehavior ω` is passive for every `ω : ℝ`. -/
theorem isPassiveBehavior_gyratorPortBehavior (ω : ℝ) :
    IsPassiveBehavior (gyratorPortBehavior ω) :=
  (isLosslessPassiveBehavior_gyratorPortBehavior ω).isPassiveBehavior

/-- Exact real available storage of `gyratorPortBehavior ω`: for every coupling frequency `ω : ℝ`
and initial state `z : ℝ × ℝ`, the passive available storage equals `(1 / 2) * (z.1 ^ 2 + z.2 ^ 2)`
and is attained along the linear discharging trajectory on `[0, 1]`. -/
theorem realAvailableStorage_gyratorPortBehavior (ω : ℝ) (z : ℝ × ℝ) :
    realAvailableStorage (gyratorPortBehavior ω) passivitySupplyRate z =
      (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) := by
  have hlossless := isLosslessStorageFunction_gyratorPortBehavior ω
  have hS_stor := hlossless.isStorageFunction
  have hS₀ : ∀ x : ℝ × ℝ, 0 ≤ (1 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) := fun x ↦ by positivity
  apply le_antisymm
  · exact realAvailableStorage_le_of_isStorageFunction hS_stor hS₀ z
  · let x : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * z.1, (1 - t) * z.2)
    let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![-z.1 + ω * (1 - t) * z.2, -z.2 - ω * (1 - t) * z.1]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![(x t).1, (x t).2]
    let xw : (ℝ → ℝ × ℝ) × (ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      (x, fun t ↦ (u t, y t))
    have hmem : xw ∈ gyratorPortBehavior ω := by
      have hx_cont : Continuous x :=
        ((continuous_const.sub continuous_id).mul continuous_const).prodMk
          ((continuous_const.sub continuous_id).mul continuous_const)
      have hu0_cont : Continuous (fun t : ℝ ↦ -z.1 + ω * (1 - t) * z.2) :=
        continuous_const.add ((continuous_const.mul (continuous_const.sub continuous_id)).mul
          continuous_const)
      have hu1_cont : Continuous (fun t : ℝ ↦ -z.2 - ω * (1 - t) * z.1) :=
        continuous_const.sub ((continuous_const.mul (continuous_const.sub continuous_id)).mul
          continuous_const)
      refine ⟨hx_cont, fun t₁ t₂ ↦ hu0_cont.intervalIntegrable t₁ t₂,
        fun t₁ t₂ ↦ hu1_cont.intervalIntegrable t₁ t₂, fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ rfl⟩
      · have hrhs : (fun τ : ℝ ↦ -ω * (x τ).2 + (u τ).ofLp 0) = fun _ ↦ -z.1 :=
          funext fun τ ↦ by change -ω * ((1 - τ) * z.2) + (-z.1 + ω * (1 - τ) * z.2) = -z.1; ring
        rw [hrhs, intervalIntegral.integral_const]
        change (1 - t) * z.1 = (1 - 0) * z.1 + (t - 0) • (-z.1)
        simp only [smul_eq_mul]; ring
      · have hrhs : (fun τ : ℝ ↦ ω * (x τ).1 + (u τ).ofLp 1) = fun _ ↦ -z.2 :=
          funext fun τ ↦ by change ω * ((1 - τ) * z.1) + (-z.2 - ω * (1 - τ) * z.1) = -z.2; ring
        rw [hrhs, intervalIntegral.integral_const]
        change (1 - t) * z.2 = (1 - 0) * z.2 + (t - 0) • (-z.2)
        simp only [smul_eq_mul]; ring
    have hx0 : xw.1 0 = z := by ext <;> simp [xw, x]
    have hfin := availableStorage_ne_top_of_isStorageFunction hS_stor hS₀ z
    have hle := neg_integral_le_realAvailableStorage hfin hmem hx0 zero_le_one
    have hbal := ((isLosslessStorageFunction_iff.mp hlossless) xw hmem 0 1 zero_le_one).2
    have hx1_val : xw.1 1 = (0, 0) := by ext <;> simp [xw, x]
    rw [← hbal, hx0, hx1_val] at hle
    linarith

/-- Exact `ENNReal` available storage of `gyratorPortBehavior ω`. -/
theorem availableStorage_gyratorPortBehavior (ω : ℝ) (z : ℝ × ℝ) :
    availableStorage (gyratorPortBehavior ω) passivitySupplyRate z =
      ENNReal.ofReal ((1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2)) := by
  have hS_stor := (isLosslessStorageFunction_gyratorPortBehavior ω).isStorageFunction
  have hS₀ : ∀ x : ℝ × ℝ, 0 ≤ (1 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) := fun x ↦ by positivity
  have hfin := availableStorage_ne_top_of_isStorageFunction hS_stor hS₀ z
  rw [← ENNReal.ofReal_toReal hfin, ← realAvailableStorage_def,
    realAvailableStorage_gyratorPortBehavior]

end GyratorBenchmark

/-! ### Active negative-conductance counterexample -/

section NegativeConductance

/-- Active memoryless negative-conductance port behavior `y(t) = -u(t)` with constant state
trajectories `x(t) = x(0)` and locally square-integrable measurable input signals `u ∈ L²_loc(ℝ, E)`
on a real inner-product port space `E`. -/
def negConductanceBehavior (X E : Type*) [SeminormedAddCommGroup E] :
    Set ((ℝ → X) × (ℝ → E × E)) :=
  {xw | (∀ t : ℝ, xw.1 t = xw.1 0) ∧
    MeasureTheory.AEStronglyMeasurable (fun t ↦ (xw.2 t).1) MeasureTheory.volume ∧
    (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ ‖(xw.2 t).1‖ ^ 2) MeasureTheory.volume t₁ t₂) ∧
    ∀ t : ℝ, (xw.2 t).2 = -(xw.2 t).1}

/-- Definitional equality for `PaperLib.Dynamics.negConductanceBehavior`. -/
theorem negConductanceBehavior_def (X E : Type*) [SeminormedAddCommGroup E] :
    negConductanceBehavior X E =
      {xw : (ℝ → X) × (ℝ → E × E) | (∀ t : ℝ, xw.1 t = xw.1 0) ∧
        MeasureTheory.AEStronglyMeasurable (fun t ↦ (xw.2 t).1) MeasureTheory.volume ∧
        (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ ‖(xw.2 t).1‖ ^ 2) MeasureTheory.volume t₁ t₂) ∧
        ∀ t : ℝ, (xw.2 t).2 = -(xw.2 t).1} := by rfl

@[grind =]
theorem mem_negConductanceBehavior_iff {X E : Type*} [SeminormedAddCommGroup E]
    {xw : (ℝ → X) × (ℝ → E × E)} :
    xw ∈ negConductanceBehavior X E ↔ (∀ t : ℝ, xw.1 t = xw.1 0) ∧
      MeasureTheory.AEStronglyMeasurable (fun t ↦ (xw.2 t).1) MeasureTheory.volume ∧
      (∀ t₁ t₂ : ℝ, IntervalIntegrable (fun t ↦ ‖(xw.2 t).1‖ ^ 2) MeasureTheory.volume t₁ t₂) ∧
      ∀ t : ℝ, (xw.2 t).2 = -(xw.2 t).1 := Iff.rfl

/-- `negConductanceBehavior X E` is a stationary Markov state behavior for any state space `X` and
seminormed port space `E`. -/
theorem isStationaryStateBehavior_negConductanceBehavior (X E : Type*) [SeminormedAddCommGroup E] :
    IsStationaryStateBehavior (negConductanceBehavior X E) := by
  rw [isStationaryStateBehavior_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x₀
    refine ⟨(fun _ ↦ x₀, fun _ ↦ (0, 0)), ?_, rfl⟩
    exact ⟨fun _ ↦ rfl, MeasureTheory.aestronglyMeasurable_const,
      fun t₁ t₂ ↦ intervalIntegrable_const (c := ‖(0 : E)‖ ^ 2), fun _ ↦ by simp⟩
  · rintro xw ⟨hx_const, hu_meas, hu_int, hy⟩ τ
    simp only [mem_negConductanceBehavior_iff, shiftTraj_def]
    refine ⟨fun t ↦ (hx_const (t + τ)).trans (hx_const (0 + τ)).symm,
      hu_meas.comp_measurePreserving (MeasureTheory.measurePreserving_add_right _ τ),
      fun t₁ t₂ ↦ by
        simpa only [shiftTraj_def] using intervalIntegrable_shiftTraj (hu_int (t₁ + τ) (t₂ + τ)),
      fun t ↦ hy (t + τ)⟩
  · rintro xw₁ ⟨hx₁_const, hu₁_meas, hu₁_int, hy₁⟩
      xw₂ ⟨hx₂_const, hu₂_meas, hu₂_int, hy₂⟩ T hT hmatch
    have hxc_const : ∀ t : ℝ, concatTraj xw₁.1 xw₂.1 T t = concatTraj xw₁.1 xw₂.1 T 0 := by
      intro t
      rw [concatTraj_zero_of_nonneg hT]
      by_cases ht : t ≤ T
      · rw [concatTraj_of_le ht, hx₁_const t]
      · rw [concatTraj_of_lt (not_le.mp ht), hx₂_const (t - T), ← hmatch, hx₁_const T]
    have huc_eq : (fun t ↦ (concatTraj xw₁.2 xw₂.2 T t).1) =
        (Set.Iic T).piecewise (fun t ↦ (xw₁.2 t).1) (fun t ↦ (xw₂.2 (t - T)).1) := by
      ext t
      by_cases ht : t ≤ T <;> simp [concatTraj_apply, Set.piecewise, ht]
    have hu₂_shift_meas : MeasureTheory.AEStronglyMeasurable
        (fun t ↦ (xw₂.2 (t - T)).1) MeasureTheory.volume :=
      hu₂_meas.comp_measurePreserving (MeasureTheory.measurePreserving_sub_right _ T)
    have huc_meas : MeasureTheory.AEStronglyMeasurable
        (fun t ↦ (concatTraj xw₁.2 xw₂.2 T t).1) MeasureTheory.volume := by
      rw [huc_eq]
      exact MeasureTheory.AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet
        hu₁_meas.restrict hu₂_shift_meas.restrict
    have hnorm_eq : (fun t ↦ ‖(concatTraj xw₁.2 xw₂.2 T t).1‖ ^ 2) =
        concatTraj (fun t ↦ ‖(xw₁.2 t).1‖ ^ 2) (fun t ↦ ‖(xw₂.2 t).1‖ ^ 2) T :=
      comp_concatTraj (fun uy : E × E ↦ ‖uy.1‖ ^ 2) xw₁.2 xw₂.2 T
    refine ⟨hxc_const, huc_meas,
      fun t₁ t₂ ↦ hnorm_eq ▸ intervalIntegrable_concatTraj hu₁_int hu₂_int T t₁ t₂,
      fun t ↦ ?_⟩
    by_cases ht : t ≤ T
    · simp [concatTraj_apply, ht, hy₁ t]
    · simp [concatTraj_apply, ht, hy₂ (t - T)]

/-- Local interval integrability of `passivitySupplyRate` along `negConductanceBehavior X E`, where
`passivitySupplyRate (u(t), -u(t)) = -‖u(t)‖ ^ 2`. -/
theorem hasLocallyIntegrableSupply_negConductanceBehavior
    (X E : Type*) [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    HasLocallyIntegrableSupply (negConductanceBehavior X E) passivitySupplyRate := by
  rw [hasLocallyIntegrableSupply_iff]
  rintro xw ⟨-, -, hu_int, hy⟩ t₁ t₂
  have hsupply : (fun t ↦ passivitySupplyRate (xw.2 t)) = fun t ↦ -(‖(xw.2 t).1‖ ^ 2) := by
    ext t
    rw [passivitySupplyRate_apply, hy t, inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hsupply]
  exact (hu_int t₁ t₂).neg

/-- On any nontrivial real inner-product port space `E`, the active negative-conductance behavior
has infinite available storage (`availableStorage = ⊤`) at every state `x₀ : X`. -/
theorem availableStorage_negConductanceBehavior_eq_top
    {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] (x₀ : X) :
    availableStorage (negConductanceBehavior X E) passivitySupplyRate x₀ = ⊤ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  let xw : (ℝ → X) × (ℝ → E × E) := (fun _ ↦ x₀, fun _ ↦ (v, -v))
  have hmem : xw ∈ negConductanceBehavior X E :=
    ⟨fun _ ↦ rfl, MeasureTheory.aestronglyMeasurable_const,
      fun t₁ t₂ ↦ intervalIntegrable_const (c := ‖v‖ ^ 2), fun _ ↦ rfl⟩
  by_contra hne
  obtain ⟨M, hM⟩ := availableStorage_ne_top_iff_bddAbove.mp hne
  let T : ℝ := (max M 0 + 1) / ‖v‖ ^ 2
  have hT_pos : 0 < T := div_pos (by positivity) hv_pos
  have hint : -∫ t in (0 : ℝ)..T, passivitySupplyRate (xw.2 t) = max M 0 + 1 := by
    have hval : passivitySupplyRate (v, -v) = -(‖v‖ ^ 2) := by
      rw [passivitySupplyRate_apply, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [xw, hval, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [T]
    field_simp [hv_pos.ne']
  have hmem_E : max M 0 + 1 ∈
      extractedEnergySet (negConductanceBehavior X E) passivitySupplyRate x₀ :=
    mem_extractedEnergySet_iff.mpr ⟨xw, hmem, rfl, T, hT_pos.le, hint.symm⟩
  have hle : max M 0 + 1 ≤ M := hM hmem_E
  have hM_le : M ≤ max M 0 := le_max_left M 0
  linarith

/-- On any nontrivial real inner-product port space `E`, `negConductanceBehavior X E` fails
cyclo-passivity at every state `x₀ : X`. -/
theorem not_isCycloPassiveBehaviorAt_negConductanceBehavior
    {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] (x₀ : X) :
    ¬ IsCycloPassiveBehaviorAt (negConductanceBehavior X E) x₀ := by
  rw [isCycloPassiveBehaviorAt_iff, isCycloDissipativeBehaviorAt_iff]
  intro hcyclo
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  let xw : (ℝ → X) × (ℝ → E × E) := (fun _ ↦ x₀, fun _ ↦ (v, -v))
  have hmem : xw ∈ negConductanceBehavior X E :=
    ⟨fun _ ↦ rfl, MeasureTheory.aestronglyMeasurable_const,
      fun t₁ t₂ ↦ intervalIntegrable_const (c := ‖v‖ ^ 2), fun _ ↦ rfl⟩
  have hge := (hcyclo xw hmem 0 1 zero_le_one rfl rfl).2
  have hval : passivitySupplyRate (v, -v) = -(‖v‖ ^ 2) := by
    rw [passivitySupplyRate_apply, inner_neg_left, real_inner_self_eq_norm_sq]
  simp only [xw, hval, intervalIntegral.integral_const, sub_zero, one_smul] at hge
  linarith

/-- On a nonempty state space `X` and nontrivial real inner-product port space `E`,
`negConductanceBehavior X E` is not cyclo-passive. -/
theorem not_isCycloPassiveBehavior_negConductanceBehavior
    {X E : Type*} [Nonempty X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsCycloPassiveBehavior (negConductanceBehavior X E) := by
  rw [isCycloPassiveBehavior_iff_forall_at]
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact not_isCycloPassiveBehaviorAt_negConductanceBehavior x₀ (h x₀)

/-- On a nonempty state space `X` and nontrivial real inner-product port space `E`,
`negConductanceBehavior X E` is not passive. -/
theorem not_isPassiveBehavior_negConductanceBehavior
    {X E : Type*} [Nonempty X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsPassiveBehavior (negConductanceBehavior X E) :=
  fun h ↦ not_isCycloPassiveBehavior_negConductanceBehavior h.isCycloPassiveBehavior

/-- On a nonempty state space `X` and nontrivial real inner-product port space `E`,
`negConductanceBehavior X E` admits no passive storage function of any sign. -/
theorem not_exists_isStorageFunction_negConductanceBehavior
    {X E : Type*} [Nonempty X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ ∃ S : X → ℝ, IsStorageFunction (negConductanceBehavior X E) passivitySupplyRate S := by
  rintro ⟨S, hS⟩
  exact not_isCycloPassiveBehavior_negConductanceBehavior
    (isCycloPassiveBehavior_iff.mpr hS.isCycloDissipativeBehavior)

end NegativeConductance

end PaperLib.Dynamics
