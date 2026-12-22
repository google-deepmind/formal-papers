module

public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Calculus.Taylor.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# Backward Characteristics, Linear Transport, and Advective Semi-Lagrangian Consistency

This module develops the continuous method of characteristics for 1D linear transport equations,
bridges autonomous globally Lipschitz characteristic flows to `ODE.globalSolution`, proves
constancy along characteristics on convex time sets via the multivariable chain rule, and
establishes one-step characteristic-foot bounds (explicit Euler, explicit RK2 midpoint, and
implicit midpoint) together with advective semi-Lagrangian local truncation consistency estimates
and sharpness witnesses for the foot-error exponent.

## Main declarations

- **Linear transport & characteristic flows**: `IsLinearTransportOn`, `IsLinearTransportSolution`,
  `IsCharacteristicCurveOn`, `IsCharacteristicCurve`, `abs_characteristicCurveOn_sub_le`,
  `eq_of_isCharacteristicCurveOn`, `isCharacteristicCurveOn_comp`.
- **TauCeti autonomous ODE bridge**: `autonomousCharFlow`, `autonomousCharFlow_self`,
  `hasDerivAt_autonomousCharFlow`, `isCharacteristicCurve_autonomousCharFlow`,
  `autonomousCharFlow_eq`, `autonomousCharFlow_comp`, `abs_autonomousCharFlow_sub_le`.
- **Chain rule & constancy along characteristics**: `hasDerivAt_comp_prod_of_differentiableAt`,
  `hasDerivAt_along_characteristic`, `deriv_along_characteristic_eq_zero`,
  `transport_eq_along_characteristic`, `transport_eq_backward_step`,
  `transport_eq_init_along_characteristic`, `transport_unique_on`, plus travelling-wave positive
  and discontinuous negative witnesses.
- **Discrete characteristic feet & trajectory bounds**: `exactCharacteristicFoot`,
  `approxCharacteristicFoot`, `eulerTrajectoryApprox`, `rk2TrajectoryApprox`,
  `implicitMidpointMap`, `IsConsistentTrajectoryApprox`, `IsOrderRCharacteristicFoot`,
  `isOrderRCharacteristicFoot_euler_of_trajectory_bound`, `isOrderRCharacteristicFoot_euler`,
  `isOrderRCharacteristicFoot_rk2`, `contractingWith_implicitMidpointMap`,
  `existsUnique_isFixedPt_implicitMidpointMap`,
  `abs_sub_characteristic_of_isFixedPt_implicitMidpointMap`.
- **Advective semi-Lagrangian consistency & sharpness**: `advectiveSLUpdate`,
  `advectiveSLConsistencyError`, `advectiveSLOneStepError_le`,
  `advectiveSLConsistencyError_le_of_orderR`,
  `advectiveSLConsistencyError_le_of_consistentTrajectory`,
  `sharpness_consistentTrajectory_eq_pow`, `sharpness_consistentTrajectory_order_one_witness`.
-/

@[expose] public section

noncomputable section

namespace NumericalAnalysis

section LinearTransportAndCharacteristics

/-- Classical linear transport equation `u_t + f(x, t) u_x = 0` on `ℝ × I` with initial datum
`u(·, 0) = u₀`. Explicit `DifferentiableAt` guards exclude vacuous solutions where `deriv`
totalizes to `0`. -/
def IsLinearTransportOn (f : ℝ × ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop :=
  (∀ x, u x 0 = u₀ x) ∧ ∀ x, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (u x) t ∧ deriv (u x) t + f (x, t) * deriv (fun y ↦ u y t) x = 0

lemma isLinearTransportOn_def (f : ℝ × ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) :
    IsLinearTransportOn f I u u₀ = ((∀ x, u x 0 = u₀ x) ∧ ∀ x, ∀ t ∈ I,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t + f (x, t) * deriv (fun y ↦ u y t) x = 0) := rfl

@[simp, grind =] lemma isLinearTransportOn_iff (f : ℝ × ℝ → ℝ) (I : Set ℝ)
    (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) :
    IsLinearTransportOn f I u u₀ ↔ (∀ x, u x 0 = u₀ x) ∧ ∀ x, ∀ t ∈ I,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t + f (x, t) * deriv (fun y ↦ u y t) x = 0 := Iff.rfl

/-- Restriction of `IsLinearTransportOn` to a subset `J ⊆ I`. -/
theorem IsLinearTransportOn.mono {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hJI : J ⊆ I) (hu : IsLinearTransportOn f I u u₀) : IsLinearTransportOn f J u u₀ :=
  ⟨hu.1, fun x t ht ↦ hu.2 x t (hJI ht)⟩

/-- Characterization of global linear transport solutions on `Set.univ`. -/
theorem isLinearTransportOn_univ_iff (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) :
    IsLinearTransportOn f Set.univ u u₀ ↔ (∀ x, u x 0 = u₀ x) ∧ ∀ x t,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t + f (x, t) * deriv (fun y ↦ u y t) x = 0 := by simp [isLinearTransportOn_iff]

/-- Classical linear transport solution on the finite time slab `[0, T]` with `0 ≤ T`. -/
def IsLinearTransportSolution (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (T : ℝ) : Prop :=
  0 ≤ T ∧ IsLinearTransportOn f (Set.Icc 0 T) u u₀

lemma isLinearTransportSolution_def (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (T : ℝ) :
    IsLinearTransportSolution f u u₀ T = (0 ≤ T ∧ IsLinearTransportOn f (Set.Icc 0 T) u u₀) := rfl

@[simp, grind =] lemma isLinearTransportSolution_iff (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (u₀ : ℝ → ℝ) (T : ℝ) :
    IsLinearTransportSolution f u u₀ T ↔ 0 ≤ T ∧ IsLinearTransportOn f (Set.Icc 0 T) u u₀ := Iff.rfl

/-- Any global linear transport solution restricts to a slab solution on `[0, T]` (`0 ≤ T`). -/
theorem IsLinearTransportOn.isLinearTransportSolution {f : ℝ × ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : IsLinearTransportOn f Set.univ u u₀) :
    IsLinearTransportSolution f u u₀ T := ⟨hT, hu.mono (Set.subset_univ _)⟩

/-- Characteristic flow `X x t s` solving `d/ds X(x, t; s) = f(X(x, t; s), s)` for `s ∈ I` with
initial value `X(x, t; t) = x` for every `t ∈ I`. -/
def IsCharacteristicCurveOn (f : ℝ × ℝ → ℝ) (I : Set ℝ) (X : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ I, X x t t = x) ∧
    ∀ x, ∀ t ∈ I, ∀ s ∈ I, HasDerivAt (fun τ ↦ X x t τ) (f (X x t s, s)) s

lemma isCharacteristicCurveOn_def (f : ℝ × ℝ → ℝ) (I : Set ℝ) (X : ℝ → ℝ → ℝ → ℝ) :
    IsCharacteristicCurveOn f I X = ((∀ x, ∀ t ∈ I, X x t t = x) ∧
      ∀ x, ∀ t ∈ I, ∀ s ∈ I, HasDerivAt (fun τ ↦ X x t τ) (f (X x t s, s)) s) := rfl

@[simp, grind =] lemma isCharacteristicCurveOn_iff (f : ℝ × ℝ → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ → ℝ → ℝ) :
    IsCharacteristicCurveOn f I X ↔ (∀ x, ∀ t ∈ I, X x t t = x) ∧
      ∀ x, ∀ t ∈ I, ∀ s ∈ I, HasDerivAt (fun τ ↦ X x t τ) (f (X x t s, s)) s := Iff.rfl

/-- Restriction of `IsCharacteristicCurveOn` to a subset `J ⊆ I`. -/
theorem IsCharacteristicCurveOn.mono {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hJI : J ⊆ I) (hX : IsCharacteristicCurveOn f I X) : IsCharacteristicCurveOn f J X :=
  ⟨fun x t ht ↦ hX.1 x t (hJI ht), fun x t ht s hs ↦ hX.2 x t (hJI ht) s (hJI hs)⟩

/-- Global characteristic flow solving `d/ds X(x, t; s) = f(X(x, t; s), s)` on all of `ℝ`. -/
def IsCharacteristicCurve (f : ℝ × ℝ → ℝ) (X : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsCharacteristicCurveOn f Set.univ X

lemma isCharacteristicCurve_def (f : ℝ × ℝ → ℝ) (X : ℝ → ℝ → ℝ → ℝ) :
    IsCharacteristicCurve f X = IsCharacteristicCurveOn f Set.univ X := rfl

@[simp, grind =] lemma isCharacteristicCurve_iff (f : ℝ × ℝ → ℝ) (X : ℝ → ℝ → ℝ → ℝ) :
    IsCharacteristicCurve f X ↔ IsCharacteristicCurveOn f Set.univ X := Iff.rfl

/-- Any global characteristic flow restricts to `IsCharacteristicCurveOn f I X` for any `I`. -/
theorem IsCharacteristicCurve.isCharacteristicCurveOn {f : ℝ × ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hX : IsCharacteristicCurve f X) (I : Set ℝ) : IsCharacteristicCurveOn f I X :=
  hX.mono (Set.subset_univ I)

private lemma dist_trajectories_of_ode {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {K : NNReal} (hf : ∀ s ∈ I, LipschitzWith K (fun y ↦ f (y, s))) {γ₁ γ₂ : ℝ → ℝ}
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I)
    (h₁ : ∀ r ∈ I, HasDerivAt γ₁ (f (γ₁ r, r)) r) (h₂ : ∀ r ∈ I, HasDerivAt γ₂ (f (γ₂ r, r)) r) :
    |γ₁ s - γ₂ s| ≤ |γ₁ t - γ₂ t| * Real.exp ((K : ℝ) * |s - t|) := by
  rcases le_total t s with hts | hst
  · have hsub : Set.Icc t s ⊆ I := hI.ordConnected.out ht hs
    have hgr := dist_le_of_trajectories_ODE_of_mem (v := fun r z ↦ f (z, r))
      (s := fun _ ↦ Set.univ) (K := K) (a := t) (b := s) (δ := |γ₁ t - γ₂ t|)
      (fun r hr ↦ (hf r (hsub (Set.Ico_subset_Icc_self hr))).lipschitzOnWith)
      (fun r hr ↦ (h₁ r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (h₁ r (hsub (Set.Ico_subset_Icc_self hr))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (fun r hr ↦ (h₂ r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (h₂ r (hsub (Set.Ico_subset_Icc_self hr))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (by simp [Real.dist_eq]) s (Set.right_mem_Icc.mpr hts)
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] using hgr
  · have hneg_sub : ∀ r ∈ Set.Icc (-t) (-s), -r ∈ I := fun r hr ↦
      hI.ordConnected.out hs ht ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hrev : ∀ (γ : ℝ → ℝ), (∀ r ∈ I, HasDerivAt γ (f (γ r, r)) r) → ∀ r ∈ Set.Icc (-t) (-s),
        HasDerivAt (fun τ ↦ γ (-τ)) (-f (γ (-r), -r)) r := fun γ hγ r hr ↦ by
      have hc : HasDerivAt (fun τ ↦ γ (-τ)) (f (γ (-r), -r) * (-1)) r :=
        (hγ (-r) (hneg_sub r hr)).comp r (hasDerivAt_neg r)
      simpa only [mul_neg, mul_one] using hc
    have hgr := dist_le_of_trajectories_ODE_of_mem (v := fun r z ↦ -f (z, -r))
      (s := fun _ ↦ Set.univ) (K := K) (a := -t) (b := -s) (δ := |γ₁ t - γ₂ t|)
      (fun r hr ↦ ((LipschitzWith.id.neg.comp
        (hf (-r) (hneg_sub r (Set.Ico_subset_Icc_self hr)))).weaken (by simp)).lipschitzOnWith)
      (fun r hr ↦ (hrev γ₁ h₁ r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hrev γ₁ h₁ r (Set.Ico_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (fun r hr ↦ (hrev γ₂ h₂ r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hrev γ₂ h₂ r (Set.Ico_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (by simp [Real.dist_eq]) (-s) (Set.right_mem_Icc.mpr (neg_le_neg hst))
    have hdist : |γ₁ s - γ₂ s| ≤ |γ₁ t - γ₂ t| * Real.exp ((K : ℝ) * (-s - -t)) := by
      simpa only [Real.dist_eq, neg_neg] using hgr
    exact hdist.trans_eq <| by
      rw [show -s - -t = -(s - t) by ring, abs_of_nonpos (sub_nonpos.mpr hst)]

/-- Grönwall separation bound `|X x t s - X y t s| ≤ |x - y| * exp (K * |s - t|)` for
characteristics on a convex time set `I`. -/
theorem abs_characteristicCurveOn_sub_le {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {K : NNReal} (hf : ∀ s ∈ I, LipschitzWith K (fun y ↦ f (y, s)))
    {X : ℝ → ℝ → ℝ → ℝ} (hX : IsCharacteristicCurveOn f I X) (x y : ℝ)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    |X x t s - X y t s| ≤ |x - y| * Real.exp ((K : ℝ) * |s - t|) := by
  simpa only [hX.1 x t ht, hX.1 y t ht] using dist_trajectories_of_ode hI hf ht hs
    (fun r hr ↦ hX.2 x t ht r hr) (fun r hr ↦ hX.2 y t ht r hr)

/-- Uniqueness of ODE integral curves on a convex time set `I` under uniform spatial
`LipschitzWith K` bounds on `f`. -/
theorem eq_of_isCharacteristicCurveOn {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {K : NNReal} (hf : ∀ s ∈ I, LipschitzWith K (fun y ↦ f (y, s)))
    {X : ℝ → ℝ → ℝ → ℝ} (hX : IsCharacteristicCurveOn f I X) {γ : ℝ → ℝ}
    {x t : ℝ} (ht : t ∈ I) (hγ_init : γ t = x)
    (hγ_deriv : ∀ s ∈ I, HasDerivAt γ (f (γ s, s)) s) : ∀ s ∈ I, γ s = X x t s := fun s hs ↦ by
  have h := dist_trajectories_of_ode hI hf ht hs hγ_deriv (fun r hr ↦ hX.2 x t ht r hr)
  rw [hγ_init, hX.1 x t ht, sub_self, abs_zero, zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Flow composition identity `X (X x t τ) τ s = X x t s` on a convex time set `I` under uniform
spatial Lipschitz bounds. -/
theorem isCharacteristicCurveOn_comp {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {K : NNReal} (hf : ∀ s ∈ I, LipschitzWith K (fun y ↦ f (y, s)))
    {X : ℝ → ℝ → ℝ → ℝ} (hX : IsCharacteristicCurveOn f I X) (x : ℝ)
    {t τ s : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) (hs : s ∈ I) : X (X x t τ) τ s = X x t s :=
  (eq_of_isCharacteristicCurveOn hI hf hX hτ rfl (fun r hr ↦ hX.2 x t ht r hr) s hs).symm

/-- Autonomous characteristic flow constructed from `ODE.globalSolution` for a globally Lipschitz
vector field `v : ℝ → ℝ`. -/
def autonomousCharFlow (v : ℝ → ℝ) {K : NNReal} (hv : LipschitzWith K v) (x t s : ℝ) : ℝ :=
  ODE.globalSolution v hv x (s - t)

lemma autonomousCharFlow_def (v : ℝ → ℝ) {K : NNReal} (hv : LipschitzWith K v) :
    autonomousCharFlow v hv = fun x t s ↦ ODE.globalSolution v hv x (s - t) := rfl

@[simp, grind =] lemma autonomousCharFlow_apply (v : ℝ → ℝ) {K : NNReal}
    (hv : LipschitzWith K v) (x t s : ℝ) :
    autonomousCharFlow v hv x t s = ODE.globalSolution v hv x (s - t) := rfl

/-- At `s = t`, `autonomousCharFlow v hv x t t = x`. -/
theorem autonomousCharFlow_self (v : ℝ → ℝ) {K : NNReal} (hv : LipschitzWith K v) (x t : ℝ) :
    autonomousCharFlow v hv x t t = x := by
  simp only [autonomousCharFlow_apply, sub_self, ODE.globalSolution_zero]

/-- Derivative of `s ↦ autonomousCharFlow v hv x t s` via `ODE.hasDerivAt_globalSolution`. -/
theorem hasDerivAt_autonomousCharFlow (v : ℝ → ℝ) {K : NNReal} (hv : LipschitzWith K v)
    (x t s : ℝ) :
    HasDerivAt (fun τ ↦ autonomousCharFlow v hv x t τ) (v (autonomousCharFlow v hv x t s)) s := by
  have hcomp : HasDerivAt (fun τ ↦ ODE.globalSolution v hv x (τ - t))
      (v (ODE.globalSolution v hv x (s - t)) * 1) s :=
    (ODE.hasDerivAt_globalSolution v hv x (s - t)).comp s ((hasDerivAt_id s).sub_const t)
  simpa only [autonomousCharFlow_apply, mul_one] using hcomp

/-- `autonomousCharFlow v hv` is a global characteristic curve of `fun p ↦ v p.1`. -/
theorem isCharacteristicCurve_autonomousCharFlow (v : ℝ → ℝ) {K : NNReal}
    (hv : LipschitzWith K v) :
    IsCharacteristicCurve (fun p : ℝ × ℝ ↦ v p.1) (autonomousCharFlow v hv) :=
  ⟨fun x t _ ↦ autonomousCharFlow_self v hv x t,
    fun x t _ s _ ↦ hasDerivAt_autonomousCharFlow v hv x t s⟩

/-- Uniqueness for autonomous characteristic curves via `ODE.eq_globalSolution`. -/
theorem autonomousCharFlow_eq (v : ℝ → ℝ) {K : NNReal} (hv : LipschitzWith K v) {γ : ℝ → ℝ}
    {x t : ℝ} (hγ_init : γ t = x) (hγ_deriv : ∀ s, HasDerivAt γ (v (γ s)) s) :
    γ = autonomousCharFlow v hv x t := by
  have hη_deriv : ∀ r, HasDerivAt (fun τ ↦ γ (t + τ)) (v (γ (t + r))) r := fun r ↦ by
    have hc : HasDerivAt (fun τ ↦ γ (t + τ)) (v (γ (t + r)) * 1) r :=
      (hγ_deriv (t + r)).comp r ((hasDerivAt_id r).const_add t)
    simpa only [mul_one] using hc
  have hη_eq : (fun r ↦ γ (t + r)) = ODE.globalSolution v hv x := by
    simpa only [add_zero, hγ_init] using ODE.eq_globalSolution v hv hη_deriv
  ext s; simpa only [add_sub_cancel, autonomousCharFlow_apply] using congrFun hη_eq (s - t)

/-- Flow composition identity for `autonomousCharFlow` via `ODE.globalSolution_add`. -/
theorem autonomousCharFlow_comp (v : ℝ → ℝ) {K : NNReal} (hv : LipschitzWith K v)
    (x t τ s : ℝ) :
    autonomousCharFlow v hv (autonomousCharFlow v hv x t τ) τ s =
      autonomousCharFlow v hv x t s := by
  simp only [autonomousCharFlow_apply, ← ODE.globalSolution_add]; congr 1; ring

/-- Exponential separation bound for `autonomousCharFlow` via `ODE.dist_globalSolution_le`. -/
theorem abs_autonomousCharFlow_sub_le (v : ℝ → ℝ) {K : NNReal} (hv : LipschitzWith K v)
    (x y t s : ℝ) :
    |autonomousCharFlow v hv x t s - autonomousCharFlow v hv y t s| ≤
      |x - y| * Real.exp ((K : ℝ) * |s - t|) := by
  simpa only [autonomousCharFlow_apply, Real.dist_eq] using
    ODE.dist_globalSolution_le v hv x y (s - t)

/-- Multivariable chain rule for `τ ↦ u (γ τ) τ` assuming joint differentiability of
`Function.uncurry u` at `(γ s, s)`. -/
theorem hasDerivAt_comp_prod_of_differentiableAt {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {γ' s : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (γ s, s)) (hγ : HasDerivAt γ γ' s) :
    HasDerivAt (fun τ ↦ u (γ τ) τ)
      (deriv (u (γ s)) s + γ' * deriv (fun y ↦ u y s) (γ s)) s := by
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (Function.uncurry u) (γ s, s)
  have hL : HasFDerivAt (Function.uncurry u) L (γ s, s) := hu.hasFDerivAt
  have hx : HasDerivAt (fun y ↦ u y s) (L (1, 0)) (γ s) := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      HasFDerivAt.comp_hasDerivAt (γ s) hL
        (HasDerivAt.prodMk (hasDerivAt_id (γ s)) (hasDerivAt_const (γ s) s))
  have ht : HasDerivAt (u (γ s)) (L (0, 1)) s := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      HasFDerivAt.comp_hasDerivAt s hL
        (HasDerivAt.prodMk (hasDerivAt_const s (γ s)) (hasDerivAt_id s))
  have hcomp : HasDerivAt (fun τ ↦ u (γ τ) τ) (L (γ', 1)) s := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      HasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (γ τ, τ)) s hL
        (HasDerivAt.prodMk hγ (hasDerivAt_id s))
  refine hcomp.congr_deriv ?_
  have hsplit : (γ', (1 : ℝ)) = γ' • (1, 0) + (1 : ℝ) • (0, 1) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
    ← hx.deriv, ← ht.deriv, add_comm]

/-- Along any characteristic curve of `f`, a jointly differentiable solution of `u_t + f u_x = 0`
has zero derivative with respect to `s`. -/
theorem hasDerivAt_along_characteristic {f : ℝ × ℝ → ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ} {x t s : ℝ}
    (hu : IsLinearTransportOn f I u u₀) (hX : IsCharacteristicCurveOn f I X)
    (ht : t ∈ I) (hs : s ∈ I)
    (hdiff : DifferentiableAt ℝ (Function.uncurry u) (X x t s, s)) :
    HasDerivAt (fun τ ↦ u (X x t τ) τ) 0 s :=
  (hasDerivAt_comp_prod_of_differentiableAt hdiff (hX.2 x t ht s hs)).congr_deriv
    (hu.2 (X x t s) s hs).2.2

/-- Pointwise zero derivative `deriv (fun τ ↦ u (X x t τ) τ) s = 0` along a characteristic curve. -/
theorem deriv_along_characteristic_eq_zero {f : ℝ × ℝ → ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ} {x t s : ℝ}
    (hu : IsLinearTransportOn f I u u₀) (hX : IsCharacteristicCurveOn f I X)
    (ht : t ∈ I) (hs : s ∈ I)
    (hdiff : DifferentiableAt ℝ (Function.uncurry u) (X x t s, s)) :
    deriv (fun τ ↦ u (X x t τ) τ) s = 0 :=
  (hasDerivAt_along_characteristic hu hX ht hs hdiff).deriv

/-- **Constancy along characteristics** on any convex time set `I`: `u x t = u (X x t s) s`. -/
theorem transport_eq_along_characteristic {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hu : IsLinearTransportOn f I u u₀) (hX : IsCharacteristicCurveOn f I X)
    {x t s : ℝ} (ht : t ∈ I) (hs : s ∈ I)
    (hdiff : ∀ τ ∈ I, DifferentiableAt ℝ (Function.uncurry u) (X x t τ, τ)) :
    u x t = u (X x t s) s := by
  have hderiv : ∀ τ ∈ I, HasFDerivWithinAt (fun r ↦ u (X x t r) r) (0 : ℝ →L[ℝ] ℝ) I τ :=
    fun τ hτ ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
        (hasDerivAt_along_characteristic hu hX ht hτ (hdiff τ hτ)).hasFDerivAt.hasFDerivWithinAt
          (s := I)
  have hnorm : ‖u (X x t t) t - u (X x t s) s‖ ≤ 0 * ‖t - s‖ :=
    hI.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv (fun _ _ ↦ by simp) hs ht
  have heq : u (X x t t) t = u (X x t s) s :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  simpa only [hX.1 x t ht] using heq

/-- Exact backward characteristic step identity `u x t = u (X x t (t - dt)) (t - dt)` on a convex
time set `I`. -/
theorem transport_eq_backward_step {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hu : IsLinearTransportOn f I u u₀) (hX : IsCharacteristicCurveOn f I X)
    {x t dt : ℝ} (ht : t ∈ I) (hs : t - dt ∈ I)
    (hdiff : ∀ τ ∈ I, DifferentiableAt ℝ (Function.uncurry u) (X x t τ, τ)) :
    u x t = u (X x t (t - dt)) (t - dt) :=
  transport_eq_along_characteristic hI hu hX ht hs hdiff

/-- Characteristic representation formula `u x t = u₀ (X x t 0)` on a convex time set `I`
containing `0`. -/
theorem transport_eq_init_along_characteristic {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hu : IsLinearTransportOn f I u u₀) (hX : IsCharacteristicCurveOn f I X)
    (h0 : (0 : ℝ) ∈ I) {x t : ℝ} (ht : t ∈ I)
    (hdiff : ∀ τ ∈ I, DifferentiableAt ℝ (Function.uncurry u) (X x t τ, τ)) :
    u x t = u₀ (X x t 0) := by
  rw [transport_eq_along_characteristic hI hu hX ht h0 hdiff, hu.1]

/-- Uniqueness of jointly differentiable linear transport solutions sharing an initial datum `u₀`
whenever characteristics exist on a convex set `I` containing `0`. -/
theorem transport_unique_on {f : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u₁ u₂ : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hu₁ : IsLinearTransportOn f I u₁ u₀) (hu₂ : IsLinearTransportOn f I u₂ u₀)
    (hX : IsCharacteristicCurveOn f I X) (h0 : (0 : ℝ) ∈ I) {x t : ℝ} (ht : t ∈ I)
    (hdiff₁ : ∀ τ ∈ I, DifferentiableAt ℝ (Function.uncurry u₁) (X x t τ, τ))
    (hdiff₂ : ∀ τ ∈ I, DifferentiableAt ℝ (Function.uncurry u₂) (X x t τ, τ)) :
    u₁ x t = u₂ x t := by
  rw [transport_eq_init_along_characteristic hI hu₁ hX h0 ht hdiff₁,
    transport_eq_init_along_characteristic hI hu₂ hX h0 ht hdiff₂]

/-- Positive travelling-wave witness for `IsLinearTransportOn`: for any constant speed `c` and
differentiable `u₀`, `u x t = u₀ (x - c * t)` solves `u_t + c u_x = 0` on any `I`. -/
theorem isLinearTransportOn_travellingWave (c : ℝ) (I : Set ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : Differentiable ℝ u₀) :
    IsLinearTransportOn (fun _ ↦ c) I (fun x t ↦ u₀ (x - c * t)) u₀ := by
  refine ⟨fun x ↦ by simp, fun x t _ ↦ ?_⟩
  have hx : HasDerivAt (fun y ↦ u₀ (y - c * t)) (deriv u₀ (x - c * t) * 1) x :=
    (hu₀ (x - c * t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))
  have ht : HasDerivAt (fun τ ↦ u₀ (x - c * τ)) (deriv u₀ (x - c * t) * (-c)) t :=
    (hu₀ (x - c * t)).hasDerivAt.comp t
      (by simpa using ((hasDerivAt_id t).const_mul c).const_sub x)
  exact ⟨hx.differentiableAt, ht.differentiableAt, by rw [hx.deriv, ht.deriv]; ring⟩

/-- Concrete affine travelling-wave slab witness for `IsLinearTransportSolution`. -/
theorem isLinearTransportSolution_affine_witness (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsLinearTransportSolution (fun _ ↦ c) (fun x t ↦ x - c * t) id T :=
  (isLinearTransportOn_travellingWave c Set.univ differentiable_id).isLinearTransportSolution hT

/-- Positive witness for `IsCharacteristicCurve`: constant-velocity lines `x + c * (s - t)`. -/
theorem isCharacteristicCurve_const (c : ℝ) :
    IsCharacteristicCurve (fun _ ↦ c) (fun x t s ↦ x + c * (s - t)) := by
  refine ⟨fun x t _ ↦ by ring, fun x t _ s _ ↦ ?_⟩
  have hlin : HasDerivAt (fun τ ↦ x + c * (τ - t)) (c * 1) s :=
    (((hasDerivAt_id s).sub_const t).const_mul c).const_add x
  simpa only [mul_one] using hlin

/-- Negative witness showing why `IsLinearTransportOn` requires explicit `DifferentiableAt`
guards: the discontinuous travelling step `u x t = if x - t ≤ 0 then 0 else 1` fails
`IsLinearTransportOn` whenever `0 ∈ I`, even though `deriv` totalizes to `0` at jumps. -/
theorem not_isLinearTransportOn_step {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) :
    ¬ IsLinearTransportOn (fun _ ↦ (1 : ℝ)) I
      (fun x t ↦ if x - t ≤ 0 then (0 : ℝ) else 1)
      (fun x ↦ if x ≤ 0 then (0 : ℝ) else 1) := by
  intro h
  have hcont : ContinuousAt (fun y : ℝ ↦ if y ≤ 0 then (0 : ℝ) else 1) 0 := by
    simpa only [sub_zero] using (h.2 0 0 h0).1.continuousAt
  have hev : ∀ᶠ y : ℝ in nhds 0, (if y ≤ 0 then (0 : ℝ) else 1) < (1 / 2 : ℝ) :=
    (by simpa only [le_refl, ↓reduceIte] using hcont.tendsto :
      Filter.Tendsto (fun y : ℝ ↦ if y ≤ 0 then (0 : ℝ) else 1) (nhds 0) (nhds 0)).eventually
      (Iio_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hval := hball (y := δ / 2)
    (by simp only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [ite_eq_right (not_le.mpr (half_pos hδ))] at hval; norm_num at hval

/-- Negative witness for `IsCharacteristicCurve`: stationary trajectories fail the unit-velocity
characteristic ODE. -/
theorem not_isCharacteristicCurve_const :
    ¬ IsCharacteristicCurve (fun _ ↦ (1 : ℝ)) (fun x _ _ ↦ x) := by
  intro h; have heq := (h.2 0 0 trivial 0 trivial).deriv; rw [deriv_const] at heq; norm_num at heq

end LinearTransportAndCharacteristics

section DiscreteCharacteristicsAndConsistency

/-- Exact backward characteristic departure foot `X (x_i, t_{n+1}; t_n)` on the uniform grid. -/
def exactCharacteristicFoot (X : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  X (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) (uniformTimeNode dt n)

lemma exactCharacteristicFoot_def (X : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) (i : ℤ) :
    exactCharacteristicFoot X dx dt n i =
      X (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) (uniformTimeNode dt n) := rfl

@[simp, grind =] lemma exactCharacteristicFoot_apply (X : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ)
    (i : ℤ) :
    exactCharacteristicFoot X dx dt n i =
      X (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) (uniformTimeNode dt n) := rfl

/-- Approximate backward characteristic departure foot `XDelta (x_i, t_{n+1}; t_n)` on the uniform
grid. -/
def approxCharacteristicFoot (XDelta : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  XDelta (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) (uniformTimeNode dt n)

lemma approxCharacteristicFoot_def (XDelta : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) (i : ℤ) :
    approxCharacteristicFoot XDelta dx dt n i =
      XDelta (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) (uniformTimeNode dt n) := rfl

@[simp, grind =] lemma approxCharacteristicFoot_apply (XDelta : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ)
    (n : ℕ) (i : ℤ) :
    approxCharacteristicFoot XDelta dx dt n i =
      XDelta (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) (uniformTimeNode dt n) := rfl

/-- Explicit Euler characteristic trajectory approximation `x + (s - t) * f(x, t)`. -/
def eulerTrajectoryApprox (f : ℝ × ℝ → ℝ) (x t s : ℝ) : ℝ := x + (s - t) * f (x, t)

lemma eulerTrajectoryApprox_def (f : ℝ × ℝ → ℝ) :
    eulerTrajectoryApprox f = fun x t s ↦ x + (s - t) * f (x, t) := rfl

@[simp, grind =] lemma eulerTrajectoryApprox_apply (f : ℝ × ℝ → ℝ) (x t s : ℝ) :
    eulerTrajectoryApprox f x t s = x + (s - t) * f (x, t) := rfl

/-- Explicit two-stage midpoint (RK2) characteristic trajectory approximation
`x + (s - t) * f (x + ((s - t) / 2) * f (x, t), (t + s) / 2)`. -/
def rk2TrajectoryApprox (f : ℝ × ℝ → ℝ) (x t s : ℝ) : ℝ :=
  x + (s - t) * f (x + ((s - t) / 2) * f (x, t), (t + s) / 2)

lemma rk2TrajectoryApprox_def (f : ℝ × ℝ → ℝ) :
    rk2TrajectoryApprox f =
      fun x t s ↦ x + (s - t) * f (x + ((s - t) / 2) * f (x, t), (t + s) / 2) := rfl

@[simp, grind =] lemma rk2TrajectoryApprox_apply (f : ℝ × ℝ → ℝ) (x t s : ℝ) :
    rk2TrajectoryApprox f x t s =
      x + (s - t) * f (x + ((s - t) / 2) * f (x, t), (t + s) / 2) := rfl

/-- Fixed-point operator `z ↦ x + (s - t) * f ((x + z) / 2, (t + s) / 2)` defining the implicit
midpoint characteristic foot `X^{imp}(x, t; s)`. -/
def implicitMidpointMap (f : ℝ × ℝ → ℝ) (x t s z : ℝ) : ℝ :=
  x + (s - t) * f ((x + z) / 2, (t + s) / 2)

lemma implicitMidpointMap_def (f : ℝ × ℝ → ℝ) (x t s : ℝ) :
    implicitMidpointMap f x t s = fun z ↦ x + (s - t) * f ((x + z) / 2, (t + s) / 2) := rfl

@[simp, grind =] lemma implicitMidpointMap_apply (f : ℝ × ℝ → ℝ) (x t s z : ℝ) :
    implicitMidpointMap f x t s z = x + (s - t) * f ((x + z) / 2, (t + s) / 2) := rfl

/-- One-step advective semi-Lagrangian grid update `I V (XDelta (x_i, t_{n+1}; t_n))`. -/
def advectiveSLUpdate (I : (ℤ → ℝ) → (ℝ → ℝ)) (XDelta : ℝ → ℝ → ℝ → ℝ)
    (dx dt : ℝ) (n : ℕ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  I V (approxCharacteristicFoot XDelta dx dt n i)

lemma advectiveSLUpdate_def (I : (ℤ → ℝ) → (ℝ → ℝ)) (XDelta : ℝ → ℝ → ℝ → ℝ)
    (dx dt : ℝ) (n : ℕ) (V : ℤ → ℝ) :
    advectiveSLUpdate I XDelta dx dt n V =
      fun i ↦ I V (approxCharacteristicFoot XDelta dx dt n i) := rfl

@[simp, grind =] lemma advectiveSLUpdate_apply (I : (ℤ → ℝ) → (ℝ → ℝ)) (XDelta : ℝ → ℝ → ℝ → ℝ)
    (dx dt : ℝ) (n : ℕ) (V : ℤ → ℝ) (i : ℤ) :
    advectiveSLUpdate I XDelta dx dt n V i = I V (approxCharacteristicFoot XDelta dx dt n i) := rfl

/-- Local truncation consistency residual
`(u(x_i, t_{n+1}) - I U^n (XDelta(x_i, t_{n+1}; t_n))) / dt` of the advective semi-Lagrangian
scheme. -/
def advectiveSLConsistencyError (u : ℝ → ℝ → ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ))
    (XDelta : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  (u (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) -
    advectiveSLUpdate I XDelta dx dt n
      (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n))) i) / dt

lemma advectiveSLConsistencyError_def (u : ℝ → ℝ → ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ))
    (XDelta : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) :
    advectiveSLConsistencyError u I XDelta dx dt n = fun i ↦
      (u (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) -
        advectiveSLUpdate I XDelta dx dt n
          (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n))) i) / dt := rfl

@[simp, grind =] lemma advectiveSLConsistencyError_apply (u : ℝ → ℝ → ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ))
    (XDelta : ℝ → ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) (i : ℤ) :
    advectiveSLConsistencyError u I XDelta dx dt n i =
      (u (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) -
        advectiveSLUpdate I XDelta dx dt n
          (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n))) i) / dt := rfl

/-- Literal Eq. (7) one-step trajectory bound `|XDelta(x, t; t - dt) - X(x, t; t - dt)| ≤ C dt^r`
uniformly in `(x, t)` for `dt ∈ (0, dtMax]`. -/
def IsConsistentTrajectoryApprox (X XDelta : ℝ → ℝ → ℝ → ℝ) (r : ℕ) (C dtMax : ℝ) : Prop :=
  0 ≤ C ∧ 0 < dtMax ∧
    ∀ x t dt, dt ∈ Set.Ioc 0 dtMax → |XDelta x t (t - dt) - X x t (t - dt)| ≤ C * dt ^ r

lemma isConsistentTrajectoryApprox_def (X XDelta : ℝ → ℝ → ℝ → ℝ) (r : ℕ) (C dtMax : ℝ) :
    IsConsistentTrajectoryApprox X XDelta r C dtMax = (0 ≤ C ∧ 0 < dtMax ∧
      ∀ x t dt, dt ∈ Set.Ioc 0 dtMax → |XDelta x t (t - dt) - X x t (t - dt)| ≤ C * dt ^ r) := rfl

@[simp, grind =] lemma isConsistentTrajectoryApprox_iff (X XDelta : ℝ → ℝ → ℝ → ℝ) (r : ℕ)
    (C dtMax : ℝ) :
    IsConsistentTrajectoryApprox X XDelta r C dtMax ↔ 0 ≤ C ∧ 0 < dtMax ∧
      ∀ x t dt, dt ∈ Set.Ioc 0 dtMax → |XDelta x t (t - dt) - X x t (t - dt)| ≤ C * dt ^ r :=
  Iff.rfl

/-- Corrected order-`r` one-step characteristic-foot error bound
`|XDelta(x, t; t - dt) - X(x, t; t - dt)| ≤ C dt^(r + 1)` uniformly in `(x, t)` for
`dt ∈ (0, dtMax]`, yielding divided consistency order `O(dt^r)`. -/
def IsOrderRCharacteristicFoot (X XDelta : ℝ → ℝ → ℝ → ℝ) (r : ℕ) (C dtMax : ℝ) : Prop :=
  0 ≤ C ∧ 0 < dtMax ∧
    ∀ x t dt, dt ∈ Set.Ioc 0 dtMax → |XDelta x t (t - dt) - X x t (t - dt)| ≤ C * dt ^ (r + 1)

lemma isOrderRCharacteristicFoot_def (X XDelta : ℝ → ℝ → ℝ → ℝ) (r : ℕ) (C dtMax : ℝ) :
    IsOrderRCharacteristicFoot X XDelta r C dtMax = (0 ≤ C ∧ 0 < dtMax ∧
      ∀ x t dt, dt ∈ Set.Ioc 0 dtMax →
        |XDelta x t (t - dt) - X x t (t - dt)| ≤ C * dt ^ (r + 1)) := rfl

@[simp, grind =] lemma isOrderRCharacteristicFoot_iff (X XDelta : ℝ → ℝ → ℝ → ℝ) (r : ℕ)
    (C dtMax : ℝ) :
    IsOrderRCharacteristicFoot X XDelta r C dtMax ↔ 0 ≤ C ∧ 0 < dtMax ∧
      ∀ x t dt, dt ∈ Set.Ioc 0 dtMax →
        |XDelta x t (t - dt) - X x t (t - dt)| ≤ C * dt ^ (r + 1) := Iff.rfl

/-- Exact bridge between `IsOrderRCharacteristicFoot` of order `r` and
`IsConsistentTrajectoryApprox` with exponent `r + 1`. -/
theorem isOrderRCharacteristicFoot_iff_isConsistentTrajectoryApprox
    (X XDelta : ℝ → ℝ → ℝ → ℝ) (r : ℕ) (C dtMax : ℝ) :
    IsOrderRCharacteristicFoot X XDelta r C dtMax ↔
      IsConsistentTrajectoryApprox X XDelta (r + 1) C dtMax := Iff.rfl

private lemma lipschitz_nonneg {g : ℝ → ℝ} {L : ℝ}
    (h : ∀ y₁ y₂, |g y₁ - g y₂| ≤ L * |y₁ - y₂|) : 0 ≤ L := by
  have h01 := h 1 0; simp only [sub_zero, abs_one, mul_one] at h01; exact (abs_nonneg _).trans h01

private lemma taylorWithinEval_univ_one (y : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval y 1 Set.univ x₀ x = y x₀ + deriv y x₀ * (x - x₀) := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    Nat.factorial_zero, Nat.cast_one, smul_eq_mul]
  rw [show (0 + 1 : ℕ) = 1 from rfl, iteratedDeriv_one]; ring

private lemma taylor_bound_on_subinterval {y : ℝ → ℝ} {n : ℕ} {a b x₀ x M : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hy : ∀ τ ∈ Set.Icc a b, ContDiffAt ℝ (n + 1) y τ)
    (hM : ∀ τ ∈ Set.Ioo a b, |iteratedDeriv (n + 1) y τ| ≤ M) :
    |y x - taylorWithinEval y n Set.univ x₀ x| ≤ M * |x - x₀| ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  TauCeti.abs_sub_taylorWithinEval_le (fun τ hτ ↦ hy τ (Set.uIcc_subset_Icc hx₀ hx hτ)) fun τ hτ ↦
    hM τ ⟨(le_min hx₀.1 hx.1).trans_lt hτ.1, hτ.2.trans_le (max_le hx₀.2 hx.2)⟩

private lemma abs_midpoint_quadrature_sub_le {y : ℝ → ℝ} {t dt M₃ : ℝ} (hdt : 0 ≤ dt)
    (hy_c3 : ∀ τ ∈ Set.Icc (t - dt) t, ContDiffAt ℝ 3 y τ)
    (hM3 : ∀ τ ∈ Set.Ioo (t - dt) t, |iteratedDeriv 3 y τ| ≤ M₃) :
    |(y t - y (t - dt)) - dt * deriv y ((t + (t - dt)) / 2)| ≤ (M₃ / 24) * dt ^ 3 := by
  let tMid : ℝ := (t + (t - dt)) / 2
  have htMid : tMid ∈ Set.Icc (t - dt) t := ⟨by dsimp [tMid]; linarith, by dsimp [tMid]; linarith⟩
  have hR := taylor_bound_on_subinterval (n := 2) htMid ⟨by linarith, le_rfl⟩ hy_c3 hM3
  have hL := taylor_bound_on_subinterval (n := 2) htMid ⟨le_rfl, by linarith⟩ hy_c3 hM3
  rw [show |t - tMid| = dt / 2 by
    dsimp [tMid]; rw [show t - (t + (t - dt)) / 2 = dt / 2 by ring, abs_of_nonneg (by linarith)]]
    at hR
  rw [show |(t - dt) - tMid| = dt / 2 by
    dsimp [tMid]; rw [show (t - dt) - (t + (t - dt)) / 2 = -(dt / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]] at hL
  have hcancel : taylorWithinEval y 2 Set.univ tMid t -
      taylorWithinEval y 2 Set.univ tMid (t - dt) = dt * deriv y tMid := by
    rw [TauCeti.taylorWithinEval_univ_two, TauCeti.taylorWithinEval_univ_two]; dsimp [tMid]; ring
  rw [show (y t - y (t - dt)) - dt * deriv y tMid = (y t - taylorWithinEval y 2 Set.univ tMid t) -
    (y (t - dt) - taylorWithinEval y 2 Set.univ tMid (t - dt)) by linarith]
  exact ((abs_sub _ _).trans (add_le_add hR hL)).trans_eq (by norm_num [Nat.factorial]; ring)

/-- Explicit Euler attains `IsOrderRCharacteristicFoot` with `r = 1` and constant `M₂ / 2`
from any uniform `C^2` trajectory second-derivative bound `|X''| ≤ M₂`. -/
theorem isOrderRCharacteristicFoot_euler_of_trajectory_bound {f : ℝ × ℝ → ℝ}
    {X : ℝ → ℝ → ℝ → ℝ} {M₂ dtMax : ℝ} (hdtMax : 0 < dtMax) (hM2_nonneg : 0 ≤ M₂)
    (hX : IsCharacteristicCurve f X) (hX_c2 : ∀ x t τ, ContDiffAt ℝ 2 (X x t) τ)
    (hM2 : ∀ x t τ, |iteratedDeriv 2 (X x t) τ| ≤ M₂) :
    IsOrderRCharacteristicFoot X (eulerTrajectoryApprox f) 1 (M₂ / 2) dtMax := by
  refine ⟨by positivity, hdtMax, fun x t dt hdt ↦ ?_⟩
  have hderiv : HasDerivAt (fun τ ↦ X x t τ) (f (x, t)) t := by
    simpa only [hX.1 x t trivial] using hX.2 x t trivial t trivial
  have htay := TauCeti.abs_sub_taylorWithinEval_le (f := X x t) (n := 1) (x₀ := t) (x := t - dt)
    (fun τ _ ↦ hX_c2 x t τ) (fun τ _ ↦ hM2 x t τ)
  rw [taylorWithinEval_univ_one, hX.1 x t trivial, hderiv.deriv, abs_sub_comm,
    show x + f (x, t) * (t - dt - t) = eulerTrajectoryApprox f x t (t - dt) by
      rw [eulerTrajectoryApprox_apply]; ring,
    show (t - dt) - t = -dt by ring, abs_neg, abs_of_pos hdt.1] at htay
  exact htay.trans_eq (by norm_num [Nat.factorial]; ring)

/-- Explicit Euler attains `IsOrderRCharacteristicFoot` with `r = 1` and constant
`F₁ * (F₀ + 1) / 2` for any `C^1` velocity field `f` satisfying `|f| ≤ F₀`, `|∂_x f| ≤ F₁`, and
`|∂_t f| ≤ F₁`. -/
theorem isOrderRCharacteristicFoot_euler {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {X : ℝ → ℝ → ℝ → ℝ} (hX : IsCharacteristicCurve f X) {F₀ F₁ dtMax : ℝ}
    (hdtMax : 0 < dtMax) (hF0 : ∀ p, |f p| ≤ F₀)
    (hFx : ∀ y τ, |deriv (fun z ↦ f (z, τ)) y| ≤ F₁)
    (hFt : ∀ y τ, |deriv (fun r ↦ f (y, r)) τ| ≤ F₁) :
    IsOrderRCharacteristicFoot X (eulerTrajectoryApprox f) 1 (F₁ * (F₀ + 1) / 2) dtMax := by
  have hF0_nonneg : 0 ≤ F₀ := (abs_nonneg _).trans (hF0 (0, 0))
  have hF1_nonneg : 0 ≤ F₁ := (abs_nonneg _).trans (hFt 0 0)
  have hderiv : ∀ x t r, HasDerivAt (X x t) (f (X x t r, r)) r :=
    fun x t r ↦ hX.2 x t trivial r trivial
  have hderiv_eq : ∀ x t, deriv (X x t) = fun r ↦ f (X x t r, r) :=
    fun x t ↦ funext fun r ↦ (hderiv x t r).deriv
  have hc2 : ∀ x t, ContDiff ℝ 2 (X x t) := fun x t ↦ by
    have hy_diff : Differentiable ℝ (X x t) := fun r ↦ (hderiv x t r).differentiableAt
    have hy_c1 : ContDiff ℝ 1 (X x t) := contDiff_one_iff_deriv.mpr
      ⟨hy_diff, hderiv_eq x t ▸ hf.continuous.comp (hy_diff.continuous.prodMk continuous_id)⟩
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hy_diff, by simp, hderiv_eq x t ▸ hf.comp (hy_c1.prodMk contDiff_id)⟩
  have hM2 : ∀ x t τ, |iteratedDeriv 2 (X x t) τ| ≤ F₁ * (F₀ + 1) := fun x t τ ↦ by
    have hchain := hasDerivAt_comp_prod_of_differentiableAt (u := fun z r ↦ f (z, r))
      ((hf.differentiable one_ne_zero) (X x t τ, τ)) (hderiv x t τ)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq x t, hchain.deriv]
    calc
      |deriv (fun r ↦ f (X x t τ, r)) τ + f (X x t τ, τ) * deriv (fun z ↦ f (z, τ)) (X x t τ)|
          ≤ |deriv (fun r ↦ f (X x t τ, r)) τ| +
            |f (X x t τ, τ)| * |deriv (fun z ↦ f (z, τ)) (X x t τ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ F₁ + F₀ * F₁ :=
          add_le_add (hFt _ _) (mul_le_mul (hF0 _) (hFx _ _) (abs_nonneg _) hF0_nonneg)
      _ = F₁ * (F₀ + 1) := by ring
  exact isOrderRCharacteristicFoot_euler_of_trajectory_bound hdtMax (by positivity) hX
    (fun x t τ ↦ (hc2 x t).contDiffAt) hM2

/-- Explicit RK2 midpoint attains `IsOrderRCharacteristicFoot` with `r = 2` and sharp constant
`F₁ * M₂ / 8 + M₃ / 24` under uniform spatial derivative bound `|∂_x f| ≤ F₁` and uniform `C^3`
trajectory bounds `|X''| ≤ M₂`, `|X'''| ≤ M₃`. -/
theorem isOrderRCharacteristicFoot_rk2 {f : ℝ × ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    {F₁ M₂ M₃ dtMax : ℝ} (hdtMax : 0 < dtMax) (hM2_nonneg : 0 ≤ M₂) (hM3_nonneg : 0 ≤ M₃)
    (hX : IsCharacteristicCurve f X) (hf_diff : ∀ τ, Differentiable ℝ (fun y ↦ f (y, τ)))
    (hf_deriv : ∀ y τ, |deriv (fun z ↦ f (z, τ)) y| ≤ F₁)
    (hX_c3 : ∀ x t τ, ContDiffAt ℝ 3 (X x t) τ)
    (hM2 : ∀ x t τ, |iteratedDeriv 2 (X x t) τ| ≤ M₂)
    (hM3 : ∀ x t τ, |iteratedDeriv 3 (X x t) τ| ≤ M₃) :
    IsOrderRCharacteristicFoot X (rk2TrajectoryApprox f) 2 (F₁ * M₂ / 8 + M₃ / 24) dtMax := by
  have hF1_nonneg : 0 ≤ F₁ := (abs_nonneg _).trans (hf_deriv 0 0)
  have hf_lip : ∀ x₁ x₂ τ, |f (x₁, τ) - f (x₂, τ)| ≤ F₁ * |x₁ - x₂| := fun x₁ x₂ τ ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hf_diff τ z) (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hf_deriv z τ)
      (Set.mem_univ x₂) (Set.mem_univ x₁)
  refine ⟨by positivity, hdtMax, fun x t dt hdt ↦ ?_⟩
  let tMid : ℝ := (t + (t - dt)) / 2
  have hdt0 : 0 ≤ dt := hdt.1.le
  have hderiv_t : HasDerivAt (fun τ ↦ X x t τ) (f (x, t)) t := by
    simpa only [hX.1 x t trivial] using hX.2 x t trivial t trivial
  have hstage : |(x - (dt / 2) * f (x, t)) - X x t tMid| ≤ (M₂ / 8) * dt ^ 2 := by
    have htay := TauCeti.abs_sub_taylorWithinEval_le (f := X x t) (n := 1) (x₀ := t) (x := tMid)
      (fun τ _ ↦ (hX_c3 x t τ).of_le (by norm_num)) (fun τ _ ↦ hM2 x t τ)
    rw [taylorWithinEval_univ_one, hX.1 x t trivial, hderiv_t.deriv, abs_sub_comm,
      show x + f (x, t) * (tMid - t) = x - (dt / 2) * f (x, t) by dsimp [tMid]; ring,
      show |tMid - t| = dt / 2 by
        dsimp [tMid]; rw [show (t + (t - dt)) / 2 - t = -(dt / 2) by ring, abs_neg,
          abs_of_nonneg (by linarith)]] at htay
    exact htay.trans_eq (by norm_num [Nat.factorial]; ring)
  have hquad := abs_midpoint_quadrature_sub_le (y := X x t) (t := t) hdt0
    (fun τ _ ↦ hX_c3 x t τ) (fun τ _ ↦ hM3 x t τ)
  rw [hX.1 x t trivial, (hX.2 x t trivial tMid trivial).deriv] at hquad
  rw [show rk2TrajectoryApprox f x t (t - dt) - X x t (t - dt) =
      (-dt) * (f (x - (dt / 2) * f (x, t), tMid) - f (X x t tMid, tMid)) +
        ((x - X x t (t - dt)) - dt * f (X x t tMid, tMid)) by
    rw [rk2TrajectoryApprox_apply]; dsimp [tMid]
    rw [show x + ((t - dt - t) / 2) * f (x, t) = x - (dt / 2) * f (x, t) by ring]; ring]
  calc
    |(-dt) * (f (x - (dt / 2) * f (x, t), tMid) - f (X x t tMid, tMid)) +
        ((x - X x t (t - dt)) - dt * f (X x t tMid, tMid))|
        ≤ dt * |f (x - (dt / 2) * f (x, t), tMid) - f (X x t tMid, tMid)| +
          |(x - X x t (t - dt)) - dt * f (X x t tMid, tMid)| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg, abs_of_nonneg hdt0])
    _ ≤ dt * (F₁ * |(x - (dt / 2) * f (x, t)) - X x t tMid|) + (M₃ / 24) * dt ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left (hf_lip _ _ _) hdt0) hquad
    _ ≤ dt * (F₁ * ((M₂ / 8) * dt ^ 2)) + (M₃ / 24) * dt ^ 3 := by gcongr
    _ = (F₁ * M₂ / 8 + M₃ / 24) * dt ^ (2 + 1) := by ring

/-- Under `(|s - t| / 2) * F₁ ≤ θ < 1` and spatial `F₁`-Lipschitz continuity of `f` at
`(t + s) / 2`, `implicitMidpointMap f x t s` is a contraction on `ℝ` with constant `θ`. -/
theorem contractingWith_implicitMidpointMap {f : ℝ × ℝ → ℝ} {x t s F₁ θ : ℝ}
    (hθ_nonneg : 0 ≤ θ) (hθ_lt : θ < 1) (hstep : |s - t| / 2 * F₁ ≤ θ)
    (hf_lip : ∀ y₁ y₂, |f (y₁, (t + s) / 2) - f (y₂, (t + s) / 2)| ≤ F₁ * |y₁ - y₂|) :
    ContractingWith (Real.toNNReal θ) (implicitMidpointMap f x t s) := by
  refine ⟨Real.toNNReal_lt_one.mpr hθ_lt, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hθ_nonneg, Real.dist_eq, Real.dist_eq, implicitMidpointMap_apply,
    implicitMidpointMap_apply,
    show x + (s - t) * f ((x + z₁) / 2, (t + s) / 2) -
      (x + (s - t) * f ((x + z₂) / 2, (t + s) / 2)) =
      (s - t) * (f ((x + z₁) / 2, (t + s) / 2) - f ((x + z₂) / 2, (t + s) / 2)) by ring, abs_mul]
  have hmid : |(x + z₁) / 2 - (x + z₂) / 2| = |z₁ - z₂| / 2 := by
    rw [show (x + z₁) / 2 - (x + z₂) / 2 = (z₁ - z₂) / 2 by ring, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
  calc
    |s - t| * |f ((x + z₁) / 2, (t + s) / 2) - f ((x + z₂) / 2, (t + s) / 2)|
        ≤ |s - t| * (F₁ * |(x + z₁) / 2 - (x + z₂) / 2|) :=
        mul_le_mul_of_nonneg_left (hf_lip _ _) (abs_nonneg _)
    _ = |s - t| / 2 * F₁ * |z₁ - z₂| := by rw [hmid]; ring
    _ ≤ θ * |z₁ - z₂| := mul_le_mul_of_nonneg_right hstep (abs_nonneg _)

/-- Unique existence of the implicit midpoint characteristic foot as the fixed point of
`implicitMidpointMap f x t s`. -/
theorem existsUnique_isFixedPt_implicitMidpointMap {f : ℝ × ℝ → ℝ} {x t s F₁ θ : ℝ}
    (hθ_nonneg : 0 ≤ θ) (hθ_lt : θ < 1) (hstep : |s - t| / 2 * F₁ ≤ θ)
    (hf_lip : ∀ y₁ y₂, |f (y₁, (t + s) / 2) - f (y₂, (t + s) / 2)| ≤ F₁ * |y₁ - y₂|) :
    ∃! z : ℝ, Function.IsFixedPt (implicitMidpointMap f x t s) z := by
  have hc := contractingWith_implicitMidpointMap (x := x) hθ_nonneg hθ_lt hstep hf_lip
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun _ hz ↦ hc.fixedPoint_unique hz⟩

/-- Third-order `O(dt ^ 3)` foot error bound for any fixed point `z` of the implicit midpoint
operator `implicitMidpointMap f x t (t - dt)` when `(dt / 2) * F₁ ≤ θ < 1`. -/
theorem abs_sub_characteristic_of_isFixedPt_implicitMidpointMap {f : ℝ × ℝ → ℝ}
    {X : ℝ → ℝ → ℝ → ℝ} {x t dt z F₁ θ M₂ M₃ : ℝ} (hdt : 0 ≤ dt) (hθ_lt : θ < 1)
    (hstep : dt / 2 * F₁ ≤ θ)
    (hfix : Function.IsFixedPt (implicitMidpointMap f x t (t - dt)) z)
    (hX_init : X x t t = x)
    (hX_deriv_mid : HasDerivAt (fun τ ↦ X x t τ)
      (f (X x t ((t + (t - dt)) / 2), (t + (t - dt)) / 2)) ((t + (t - dt)) / 2))
    (hf_lip : ∀ y₁ y₂, |f (y₁, (t + (t - dt)) / 2) - f (y₂, (t + (t - dt)) / 2)| ≤
      F₁ * |y₁ - y₂|)
    (hX_c3 : ∀ τ ∈ Set.Icc (t - dt) t, ContDiffAt ℝ 3 (X x t) τ)
    (hM2 : ∀ τ ∈ Set.Ioo (t - dt) t, |iteratedDeriv 2 (X x t) τ| ≤ M₂)
    (hM3 : ∀ τ ∈ Set.Ioo (t - dt) t, |iteratedDeriv 3 (X x t) τ| ≤ M₃) :
    |z - X x t (t - dt)| ≤ (F₁ * M₂ / 8 + M₃ / 24) / (1 - θ) * dt ^ 3 := by
  let tMid : ℝ := (t + (t - dt)) / 2
  have hF1_nonneg : 0 ≤ F₁ := lipschitz_nonneg hf_lip
  have hz : z = x - dt * f ((x + z) / 2, tMid) := by
    have heq := hfix.eq; rw [implicitMidpointMap_apply] at heq; dsimp [tMid]; linarith
  have havg : |(X x t t + X x t (t - dt)) / 2 - X x t tMid| ≤ (M₂ / 8) * dt ^ 2 := by
    have htMid : tMid ∈ Set.Icc (t - dt) t := ⟨by dsimp [tMid]; linarith, by dsimp [tMid]; linarith⟩
    have hc2 : ∀ τ ∈ Set.Icc (t - dt) t, ContDiffAt ℝ 2 (X x t) τ :=
      fun τ hτ ↦ (hX_c3 τ hτ).of_le (by norm_num)
    have hR := taylor_bound_on_subinterval (n := 1) htMid ⟨by linarith, le_rfl⟩ hc2 hM2
    have hL := taylor_bound_on_subinterval (n := 1) htMid ⟨le_rfl, by linarith⟩ hc2 hM2
    rw [show |t - tMid| = dt / 2 by
      dsimp [tMid]; rw [show t - (t + (t - dt)) / 2 = dt / 2 by ring, abs_of_nonneg (by linarith)]]
      at hR
    rw [show |(t - dt) - tMid| = dt / 2 by
      dsimp [tMid]; rw [show (t - dt) - (t + (t - dt)) / 2 = -(dt / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith)]] at hL
    have hsum : taylorWithinEval (X x t) 1 Set.univ tMid t +
        taylorWithinEval (X x t) 1 Set.univ tMid (t - dt) = 2 * X x t tMid := by
      rw [taylorWithinEval_univ_one, taylorWithinEval_univ_one]; dsimp [tMid]; ring
    rw [show (X x t t + X x t (t - dt)) / 2 - X x t tMid =
      ((X x t t - taylorWithinEval (X x t) 1 Set.univ tMid t) +
        (X x t (t - dt) - taylorWithinEval (X x t) 1 Set.univ tMid (t - dt))) / 2 by linarith,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hR hL))
      zero_le_two).trans_eq (by norm_num [Nat.factorial]; ring)
  have hquad := abs_midpoint_quadrature_sub_le (y := X x t) hdt hX_c3 hM3
  rw [hX_init, hX_deriv_mid.deriv] at hquad
  have hmid_le : |(x + z) / 2 - X x t tMid| ≤
      |z - X x t (t - dt)| / 2 + |(X x t t + X x t (t - dt)) / 2 - X x t tMid| := by
    rw [show (x + z) / 2 - X x t tMid =
        (z - X x t (t - dt)) / 2 + ((X x t t + X x t (t - dt)) / 2 - X x t tMid) by
      rw [hX_init]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num])
  have hbound : |z - X x t (t - dt)| ≤
      θ * |z - X x t (t - dt)| + (F₁ * M₂ / 8 + M₃ / 24) * dt ^ 3 := by
    calc
      |z - X x t (t - dt)|
          ≤ dt * |f ((x + z) / 2, tMid) - f (X x t tMid, tMid)| +
            |(x - X x t (t - dt)) - dt * f (X x t tMid, tMid)| := by
          rw [show z - X x t (t - dt) =
            (-dt) * (f ((x + z) / 2, tMid) - f (X x t tMid, tMid)) +
              ((x - X x t (t - dt)) - dt * f (X x t tMid, tMid)) by nth_rw 1 [hz]; ring]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg, abs_of_nonneg hdt])
      _ ≤ dt * (F₁ * |(x + z) / 2 - X x t tMid|) + (M₃ / 24) * dt ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_left (hf_lip _ _) hdt) hquad
      _ ≤ dt * (F₁ * (|z - X x t (t - dt)| / 2 +
            |(X x t t + X x t (t - dt)) / 2 - X x t tMid|)) + (M₃ / 24) * dt ^ 3 := by gcongr
      _ ≤ dt * (F₁ * (|z - X x t (t - dt)| / 2 + (M₂ / 8) * dt ^ 2)) + (M₃ / 24) * dt ^ 3 := by
          gcongr
      _ = (dt / 2 * F₁) * |z - X x t (t - dt)| + (F₁ * M₂ / 8 + M₃ / 24) * dt ^ 3 := by ring
      _ ≤ θ * |z - X x t (t - dt)| + (F₁ * M₂ / 8 + M₃ / 24) * dt ^ 3 := by gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hθ_lt)]; linarith

/-- One-step error bound for `advectiveSLUpdate` given the exact backward characteristic identity
`u(x_i, t_{n+1}) = u(X(x_i, t_{n+1}; t_n), t_n)`, spatial Lipschitz constant `Lu` of `u(·, t_n)`,
and nodal interpolation error `Cx * dx^(p + 1)`. -/
theorem advectiveSLOneStepError_le {u : ℝ → ℝ → ℝ} {I : (ℤ → ℝ) → (ℝ → ℝ)}
    {X XDelta : ℝ → ℝ → ℝ → ℝ} {dx dt Lu Cx : ℝ} {n p : ℕ} {i : ℤ}
    (hu_step : u (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) =
      u (exactCharacteristicFoot X dx dt n i) (uniformTimeNode dt n))
    (hu_lip : ∀ y₁ y₂, |u y₁ (uniformTimeNode dt n) - u y₂ (uniformTimeNode dt n)| ≤
      Lu * |y₁ - y₂|)
    (hInterp : |u (approxCharacteristicFoot XDelta dx dt n i) (uniformTimeNode dt n) -
      I (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n)))
        (approxCharacteristicFoot XDelta dx dt n i)| ≤ Cx * dx ^ (p + 1)) :
    |u (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) -
      advectiveSLUpdate I XDelta dx dt n
        (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n))) i| ≤
      Lu * |approxCharacteristicFoot XDelta dx dt n i - exactCharacteristicFoot X dx dt n i| +
        Cx * dx ^ (p + 1) := by
  rw [advectiveSLUpdate_apply, hu_step]
  let zE : ℝ := exactCharacteristicFoot X dx dt n i
  let zA : ℝ := approxCharacteristicFoot XDelta dx dt n i
  let tn : ℝ := uniformTimeNode dt n
  calc
    |u zE tn - I (sampleUniformGrid dx (fun x ↦ u x tn)) zA|
        ≤ |u zE tn - u zA tn| + |u zA tn - I (sampleUniformGrid dx (fun x ↦ u x tn)) zA| := by
        rw [show u zE tn - I (sampleUniformGrid dx (fun x ↦ u x tn)) zA =
          (u zE tn - u zA tn) + (u zA tn - I (sampleUniformGrid dx (fun x ↦ u x tn)) zA) by ring]
        exact abs_add_le _ _
    _ ≤ Lu * |zE - zA| + Cx * dx ^ (p + 1) := add_le_add (hu_lip _ _) hInterp
    _ = Lu * |zA - zE| + Cx * dx ^ (p + 1) := by rw [abs_sub_comm zE zA]

/-- **Advective semi-Lagrangian consistency theorem (Eq. 9)**: for a linear transport solution `u`
with spatial Lipschitz constant `Lu`, an order-`r` characteristic foot `IsOrderRCharacteristicFoot`
(`O(dt^(r+1))` foot error), and a spatial interpolator with error `≤ Cx * dx^(p+1)`, the divided
truncation error satisfies `|τ_i^n| ≤ Lu * Ct * dt^r + Cx * dx^(p+1) / dt`. -/
theorem advectiveSLConsistencyError_le_of_orderR {f : ℝ × ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {I : (ℤ → ℝ) → (ℝ → ℝ)} {X XDelta : ℝ → ℝ → ℝ → ℝ}
    {dx dt Ct dtMax Lu Cx : ℝ} {n r p : ℕ} {i : ℤ}
    (hu : IsLinearTransportOn f J u u₀) (hX : IsCharacteristicCurveOn f J X)
    (htn : uniformTimeNode dt n ∈ J) (htn1 : uniformTimeNode dt (n + 1) ∈ J)
    (hdiff : ∀ τ ∈ J, DifferentiableAt ℝ (Function.uncurry u)
      (X (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) τ, τ))
    (hfoot : IsOrderRCharacteristicFoot X XDelta r Ct dtMax) (hdt : dt ∈ Set.Ioc 0 dtMax)
    (hu_lip : ∀ y₁ y₂, |u y₁ (uniformTimeNode dt n) - u y₂ (uniformTimeNode dt n)| ≤
      Lu * |y₁ - y₂|)
    (hInterp : |u (approxCharacteristicFoot XDelta dx dt n i) (uniformTimeNode dt n) -
      I (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n)))
        (approxCharacteristicFoot XDelta dx dt n i)| ≤ Cx * dx ^ (p + 1)) :
    |advectiveSLConsistencyError u I XDelta dx dt n i| ≤
      Lu * Ct * dt ^ r + Cx * dx ^ (p + 1) / dt := by
  have hLu : 0 ≤ Lu := lipschitz_nonneg hu_lip
  have hdt_nonneg : 0 ≤ dt := hdt.1.le
  have hfoot_dt :
      |approxCharacteristicFoot XDelta dx dt n i - exactCharacteristicFoot X dx dt n i| ≤
        Ct * dt ^ (r + 1) := by
    rw [approxCharacteristicFoot_apply, exactCharacteristicFoot_apply,
      show uniformTimeNode dt n = uniformTimeNode dt (n + 1) - dt by
        rw [uniformTimeNode_succ]; ring]
    exact hfoot.2.2 (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) dt hdt
  have hstep : |advectiveSLConsistencyError u I XDelta dx dt n i| ≤
      (Lu * |approxCharacteristicFoot XDelta dx dt n i - exactCharacteristicFoot X dx dt n i| +
        Cx * dx ^ (p + 1)) / dt := by
    rw [advectiveSLConsistencyError_apply, abs_div, abs_of_pos hdt.1]
    exact div_le_div_of_nonneg_right (advectiveSLOneStepError_le
      (transport_eq_along_characteristic hJ hu hX htn1 htn hdiff) hu_lip hInterp) hdt_nonneg
  calc
    |advectiveSLConsistencyError u I XDelta dx dt n i|
        ≤ (Lu * |approxCharacteristicFoot XDelta dx dt n i - exactCharacteristicFoot X dx dt n i| +
            Cx * dx ^ (p + 1)) / dt := hstep
    _ ≤ (Lu * (Ct * dt ^ (r + 1)) + Cx * dx ^ (p + 1)) / dt := by gcongr
    _ = Lu * Ct * dt ^ r + Cx * dx ^ (p + 1) / dt := by
        have hdt_ne : dt ≠ 0 := hdt.1.ne'; rw [pow_succ]; field_simp

/-- Divided truncation-error bound under the literal Eq. (7) hypothesis
`IsConsistentTrajectoryApprox X XDelta r Ct dtMax` (`r ≥ 1`), showing the loss of one power of
`dt` (`dt ^ (r - 1)` instead of `dt ^ r`). -/
theorem advectiveSLConsistencyError_le_of_consistentTrajectory {f : ℝ × ℝ → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {I : (ℤ → ℝ) → (ℝ → ℝ)}
    {X XDelta : ℝ → ℝ → ℝ → ℝ} {dx dt Ct dtMax Lu Cx : ℝ} {n r p : ℕ} {i : ℤ} (hr : 1 ≤ r)
    (hu : IsLinearTransportOn f J u u₀) (hX : IsCharacteristicCurveOn f J X)
    (htn : uniformTimeNode dt n ∈ J) (htn1 : uniformTimeNode dt (n + 1) ∈ J)
    (hdiff : ∀ τ ∈ J, DifferentiableAt ℝ (Function.uncurry u)
      (X (uniformGridNode dx i) (uniformTimeNode dt (n + 1)) τ, τ))
    (hfoot : IsConsistentTrajectoryApprox X XDelta r Ct dtMax) (hdt : dt ∈ Set.Ioc 0 dtMax)
    (hu_lip : ∀ y₁ y₂, |u y₁ (uniformTimeNode dt n) - u y₂ (uniformTimeNode dt n)| ≤
      Lu * |y₁ - y₂|)
    (hInterp : |u (approxCharacteristicFoot XDelta dx dt n i) (uniformTimeNode dt n) -
      I (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n)))
        (approxCharacteristicFoot XDelta dx dt n i)| ≤ Cx * dx ^ (p + 1)) :
    |advectiveSLConsistencyError u I XDelta dx dt n i| ≤
      Lu * Ct * dt ^ (r - 1) + Cx * dx ^ (p + 1) / dt := by
  have hfoot' : IsOrderRCharacteristicFoot X XDelta (r - 1) Ct dtMax := by
    rw [isOrderRCharacteristicFoot_iff_isConsistentTrajectoryApprox, Nat.sub_add_cancel hr]
    exact hfoot
  exact advectiveSLConsistencyError_le_of_orderR hJ hu hX htn htn1 hdiff hfoot' hdt hu_lip hInterp

/-- Sharpness of the `r - 1` consistency exponent for `IsConsistentTrajectoryApprox`: for constant
advection `f ≡ c`, exact linear wave `u(x, t) = x - c * t`, perturbed foot
`XDelta(x, t; s) = x + c * (s - t) + (t - s)^r` (`r ≥ 1`), and any affine-reproducing interpolator
`I`, the foot satisfies `IsConsistentTrajectoryApprox X XDelta r 1 dtMax` yet
`|advectiveSLConsistencyError u I XDelta dx dt n i| = dt ^ (r - 1)`. -/
theorem sharpness_consistentTrajectory_eq_pow {r : ℕ} (hr : 1 ≤ r) (c dx dt dtMax : ℝ)
    (hdt : 0 < dt) (hdtMax : 0 < dtMax) (n : ℕ) (i : ℤ) (I : (ℤ → ℝ) → (ℝ → ℝ))
    (hI_aff : ∀ b y : ℝ, I (sampleUniformGrid dx (fun z ↦ z + b)) y = y + b) :
    let f : ℝ × ℝ → ℝ := fun _ ↦ c
    let u : ℝ → ℝ → ℝ := fun x t ↦ x - c * t
    let X : ℝ → ℝ → ℝ → ℝ := fun x t s ↦ x + c * (s - t)
    let XDelta : ℝ → ℝ → ℝ → ℝ := fun x t s ↦ x + c * (s - t) + (t - s) ^ r
    IsLinearTransportOn f Set.univ u id ∧ IsCharacteristicCurve f X ∧
      IsConsistentTrajectoryApprox X XDelta r 1 dtMax ∧
      |advectiveSLConsistencyError u I XDelta dx dt n i| = dt ^ (r - 1) := by
  intro f u X XDelta
  refine ⟨?_, isCharacteristicCurve_const c, ?_, ?_⟩
  · simpa only [f, u, id_eq] using isLinearTransportOn_travellingWave c Set.univ differentiable_id
  · refine ⟨zero_le_one, hdtMax, fun x t δ hδ ↦ ?_⟩
    simp only [XDelta, X]
    rw [show x + c * (t - δ - t) + (t - (t - δ)) ^ r - (x + c * (t - δ - t)) = δ ^ r by ring,
      abs_of_nonneg (pow_nonneg hδ.1.le r), one_mul]
  · simp only [advectiveSLConsistencyError_apply, advectiveSLUpdate_apply,
      approxCharacteristicFoot_apply, u, XDelta]
    rw [show (fun x : ℝ ↦ x - c * uniformTimeNode dt n) =
        fun x ↦ x + (-c * uniformTimeNode dt n) by ext x; ring, hI_aff, uniformTimeNode_succ,
      show (uniformGridNode dx i - c * (uniformTimeNode dt n + dt) -
        (uniformGridNode dx i + c * (uniformTimeNode dt n - (uniformTimeNode dt n + dt)) +
          (uniformTimeNode dt n + dt - uniformTimeNode dt n) ^ r +
          -c * uniformTimeNode dt n)) = -(dt ^ r) by ring,
      abs_div, abs_neg, abs_of_nonneg (pow_nonneg hdt.le r), abs_of_pos hdt,
      show dt ^ r = dt ^ (r - 1) * dt by conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ],
      mul_div_cancel_right₀ _ hdt.ne']

/-- Explicit `r = 1` sharpness witness refuting Eq. (9) under Eq. (7): for `f ≡ c`,
`u(x, t) = x - c * t`, and `XDelta(x, t; s) = x + (s - t) * c + (t - s)`, we have
`IsConsistentTrajectoryApprox X XDelta 1 1 dtMax`, `XDelta` is NOT `IsOrderRCharacteristicFoot` of
order `1` for any `(C, dtMax)`, and for every affine-reproducing `I` the consistency error equals
`1` for all `dt > 0` (hence is NOT `O(dt)`). -/
theorem sharpness_consistentTrajectory_order_one_witness (c dx : ℝ) (n : ℕ) (i : ℤ)
    (I : (ℤ → ℝ) → (ℝ → ℝ))
    (hI_aff : ∀ b y : ℝ, I (sampleUniformGrid dx (fun z ↦ z + b)) y = y + b) :
    let X : ℝ → ℝ → ℝ → ℝ := fun x t s ↦ x + (s - t) * c
    let XDelta : ℝ → ℝ → ℝ → ℝ := fun x t s ↦ x + (s - t) * c + (t - s)
    let u : ℝ → ℝ → ℝ := fun x t ↦ x - c * t
    (∀ dtMax, 0 < dtMax → IsConsistentTrajectoryApprox X XDelta 1 1 dtMax) ∧
      (∀ C dtMax, 0 < dtMax → ¬ IsOrderRCharacteristicFoot X XDelta 1 C dtMax) ∧
      (∀ dt, 0 < dt → |advectiveSLConsistencyError u I XDelta dx dt n i| = 1) ∧
      ¬ ∃ C : ℝ, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
        |advectiveSLConsistencyError u I XDelta dx dt n i| ≤ C * dt := by
  intro X XDelta u
  have hX_eq : X = fun x t s ↦ x + c * (s - t) := by ext x t s; ring
  have hXD_eq : XDelta = fun x t s ↦ x + c * (s - t) + (t - s) ^ 1 := by
    ext x t s; simp only [XDelta, pow_one]; ring
  have hsmall : ∀ C dtMax, 0 < dtMax → ∃ dt ∈ Set.Ioc (0 : ℝ) dtMax, C * dt < 1 :=
    fun C dtMax hdtMax ↦ by
      let dt : ℝ := min dtMax (1 / (2 * (|C| + 1)))
      have hpos : 0 < dt := lt_min hdtMax (by positivity)
      refine ⟨dt, ⟨hpos, min_le_left _ _⟩, ?_⟩
      calc
        C * dt ≤ |C| * (1 / (2 * (|C| + 1))) := (le_abs_self _).trans <| by
          rw [abs_mul, abs_of_pos hpos]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg C]
  refine ⟨fun dtMax hdtMax ↦ ?_, fun C dtMax hdtMax hord ↦ ?_, fun dt hdt ↦ ?_, ?_⟩
  · simpa only [← hX_eq, ← hXD_eq] using
      (sharpness_consistentTrajectory_eq_pow le_rfl c dx 1 dtMax zero_lt_one hdtMax n i I
        hI_aff).2.2.1
  · obtain ⟨dt, hdt_mem, hlt⟩ := hsmall C dtMax hdtMax
    have hle := hord.2.2 0 0 dt hdt_mem
    rw [show XDelta 0 0 (0 - dt) - X 0 0 (0 - dt) = dt by dsimp [XDelta, X]; ring,
      abs_of_pos hdt_mem.1, show (1 + 1 : ℕ) = 2 from rfl, sq] at hle
    nlinarith [hdt_mem.1]
  · simpa only [← hXD_eq, Nat.sub_self, pow_zero] using
      (sharpness_consistentTrajectory_eq_pow le_rfl c dx dt 1 hdt zero_lt_one n i I hI_aff).2.2.2
  · rintro ⟨C, hC⟩
    obtain ⟨dt, hdt_mem, hlt⟩ := hsmall C 1 zero_lt_one
    have h1 : |advectiveSLConsistencyError u I XDelta dx dt n i| = 1 := by
      simpa only [← hXD_eq, Nat.sub_self, pow_zero] using
        (sharpness_consistentTrajectory_eq_pow le_rfl c dx dt 1 hdt_mem.1 zero_lt_one n i I
          hI_aff).2.2.2
    linarith [hC dt hdt_mem]

end DiscreteCharacteristicsAndConsistency

end NumericalAnalysis
