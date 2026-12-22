module

public import PaperLib.Analysis.PDE.ChannelStokes.StripSpaces
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Channel Slab Navier-Slip Function Spaces and Solutions

Function spaces, boundary-condition predicates, periodic Sobolev norms, coordinate-calculus and
Fubini helpers, and global solution predicates for the 2D incompressible Navier–Stokes equations
on the horizontally $2\pi L$-periodic channel slab $\mathbb{R} \times [-1, 1]$ under Navier-slip
boundary conditions (standard Lean axioms).

## Main declarations

* `NavierSlip.pt2`, `NavierSlip.closedChannelStrip`, `NavierSlip.periodicCell`
* `NavierSlip.IsHorizPeriodic`, `NavierSlip.IsOddEvenSymmetric`, `NavierSlip.HasZeroHorizMean`,
  `NavierSlip.IsNavierSlipVelocity`,
  `NavierSlip.hasZeroHorizMean_of_isOddEvenSymmetric_of_isHorizPeriodic`
* `NavierSlip.cellL2NormSq`, `NavierSlip.cellL2Norm`, `NavierSlip.IsInChannelH2`,
  `NavierSlip.cellH2Vec`, `NavierSlip.cellH2Norm`, `NavierSlip.isInChannelH2_of_contDiffOn`,
  `NavierSlip.isInChannelH2_of_contDiff`, `NavierSlip.cellL2Norm_add_le`,
  `NavierSlip.cellL2Norm_sub_le`, `NavierSlip.cellL2Norm_le_sqrt_two_mul_cellH2Norm`
* `NavierSlip.setIntegral_channelSlice_eq_iterated`,
  `NavierSlip.integrableOn_periodicCell_of_continuousOn`,
  `NavierSlip.intervalIntegrable_iterated_of_continuousOn`,
  `NavierSlip.hasDerivAt_coord_pt2_left`, `NavierSlip.hasDerivAt_coord_pt2_right`,
  `NavierSlip.IsHorizPeriodic.fderiv`
* `NavierSlip.IsGlobalPeriodicNavierSlipSolution`,
  `NavierSlip.isGlobalPeriodicNavierSlipSolution_zero`

## References

* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace NavierSlip

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Planar coordinates, slab domains, periodicity, symmetry, and Navier-slip conditions -/

/-- Planar point $(x_1, x_2) \in \mathbb{R}^2$ represented in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, x₂]

theorem pt2_def : pt2 = fun x₁ x₂ : ℝ ↦ WithLp.toLp 2 ![x₁, x₂] := by unfold pt2; rfl

@[simp, grind =] theorem pt2_apply_zero (x₁ x₂ : ℝ) : pt2 x₁ x₂ 0 = x₁ := by unfold pt2; rfl

@[simp, grind =] theorem pt2_apply_one (x₁ x₂ : ℝ) : pt2 x₁ x₂ 1 = x₂ := by unfold pt2; rfl

/-- Reconstructing any point of `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
@[simp] theorem pt2_coords (x : EuclideanSpace ℝ (Fin 2)) : pt2 (x 0) (x 1) = x := by
  ext i; fin_cases i <;> simp

private def pt2CLM : ℝ × ℝ →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₁

private theorem pt2CLM_apply (p : ℝ × ℝ) : pt2CLM p = pt2 p.1 p.2 := by
  ext i; fin_cases i <;> simp [pt2CLM]

/-- Uncurried planar coordinate embedding `(x₁, x₂) ↦ pt2 x₁ x₂` is smooth (`C^∞`). -/
theorem contDiff_pt2_uncurry : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) :=
  (funext fun p ↦ (pt2CLM_apply p).symm : (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) = ⇑pt2CLM) ▸
    pt2CLM.contDiff

/-- Derivative of `s ↦ pt2 s x₂` along the horizontal unit vector. -/
theorem hasDerivAt_pt2_left (x₁ x₂ : ℝ) :
    HasDerivAt (fun s ↦ pt2 s x₂) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x₁ := by
  have h : HasDerivAt (fun s ↦ pt2CLM (s, x₂)) (pt2CLM (1, 0)) x₁ :=
    pt2CLM.hasFDerivAt.comp_hasDerivAt x₁ ((hasDerivAt_id x₁).prodMk (hasDerivAt_const x₁ x₂))
  simpa only [pt2CLM_apply, show pt2 (1 : ℝ) 0 = e₀ by ext i; fin_cases i <;> simp] using h

/-- Derivative of `y ↦ pt2 x₁ y` along the vertical unit vector. -/
theorem hasDerivAt_pt2_right (x₁ x₂ : ℝ) :
    HasDerivAt (fun y ↦ pt2 x₁ y) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x₂ := by
  have h : HasDerivAt (fun y ↦ pt2CLM (x₁, y)) (pt2CLM (0, 1)) x₂ :=
    pt2CLM.hasFDerivAt.comp_hasDerivAt x₂ ((hasDerivAt_const x₂ x₁).prodMk (hasDerivAt_id x₂))
  simpa only [pt2CLM_apply, show pt2 (0 : ℝ) 1 = e₁ by ext i; fin_cases i <;> simp] using h

/-- The closed horizontal channel slab $\mathbb{R} \times [-1, 1] \subseteq \mathbb{R}^2$. -/
def closedChannelStrip : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ∈ Set.Icc (-1 : ℝ) 1}

theorem closedChannelStrip_def : closedChannelStrip = {x | x 1 ∈ Set.Icc (-1 : ℝ) 1} := by
  unfold closedChannelStrip; rfl

@[simp, grind =] theorem mem_closedChannelStrip_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedChannelStrip ↔ -1 ≤ x 1 ∧ x 1 ≤ 1 := by unfold closedChannelStrip; rfl

/-- The open channel strip is contained in `closedChannelStrip`. -/
theorem channelStrip_subset_closedChannelStrip :
    (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedChannelStrip := fun _ hx ↦ by
  rw [SetLike.mem_coe, mem_channelStrip_iff] at hx
  exact mem_closedChannelStrip_iff.2 ⟨hx.1.le, hx.2.le⟩

/-- The fundamental open period cell $(0, 2\pi L) \times (-1, 1)$ of horizontal
period $2\pi L$. -/
abbrev periodicCell (L : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) := channelSlice 0 (2 * Real.pi * L)

/-- The open period cell $(0, 2\pi L) \times (-1, 1)$ is contained in `closedChannelStrip`. -/
theorem periodicCell_subset_closedChannelStrip (L : ℝ) :
    (periodicCell L : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedChannelStrip :=
  (channelSlice_subset_channelStrip 0 (2 * Real.pi * L)).trans
    channelStrip_subset_closedChannelStrip

/-- Horizontal $2\pi L$-periodicity of a map $f : \mathbb{R}^2 \to \alpha$ in the first
coordinate: $f(x_1 + 2\pi L, x_2) = f(x_1, x_2)$ for all $x_1, x_2 \in \mathbb{R}$. -/
def IsHorizPeriodic {α : Type*} (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ x₁ x₂ : ℝ, f (pt2 (x₁ + 2 * Real.pi * L) x₂) = f (pt2 x₁ x₂)

theorem isHorizPeriodic_def {α : Type*} (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsHorizPeriodic L f = ∀ x₁ x₂ : ℝ, f (pt2 (x₁ + 2 * Real.pi * L) x₂) = f (pt2 x₁ x₂) := by
  unfold IsHorizPeriodic; rfl

@[simp, grind =]
theorem isHorizPeriodic_iff {α : Type*} {L : ℝ} {f : EuclideanSpace ℝ (Fin 2) → α} :
    IsHorizPeriodic L f ↔ ∀ x₁ x₂ : ℝ, f (pt2 (x₁ + 2 * Real.pi * L) x₂) = f (pt2 x₁ x₂) := by
  unfold IsHorizPeriodic; rfl

/-- Integer horizontal period shifts preserve any `IsHorizPeriodic L f` function. -/
theorem IsHorizPeriodic.add_horizShift_int {α : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : IsHorizPeriodic L f) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    f (x + horizShift ((m : ℝ) * (2 * Real.pi * L))) = f x := by
  have hint : ∀ n : ℤ, ∀ x₁ x₂ : ℝ,
      f (pt2 (x₁ + (n : ℝ) * (2 * Real.pi * L)) x₂) = f (pt2 x₁ x₂) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
        intro x₁ x₂
        rw [show x₁ + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi * L) =
            (x₁ + ((k : ℤ) : ℝ) * (2 * Real.pi * L)) + 2 * Real.pi * L by push_cast; ring,
          isHorizPeriodic_iff.1 hf, ih]
    | pred k ih =>
        intro x₁ x₂; have ih' := ih x₁ x₂; rw [Int.cast_neg] at ih'
        have hstep := isHorizPeriodic_iff.1 hf
          (x₁ + -((k : ℤ) : ℝ) * (2 * Real.pi * L) - 2 * Real.pi * L) x₂
        rw [sub_add_cancel] at hstep
        rw [show x₁ + ((-((k : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi * L) =
          x₁ + -((k : ℤ) : ℝ) * (2 * Real.pi * L) - 2 * Real.pi * L by push_cast; ring,
          ← hstep, ih']
  have hx : x + horizShift ((m : ℝ) * (2 * Real.pi * L)) =
      pt2 (x 0 + (m : ℝ) * (2 * Real.pi * L)) (x 1) := by ext i; fin_cases i <;> simp
  rw [hx, hint m (x 0) (x 1), pt2_coords]

/-- The Fréchet derivative of a horizontally $2\pi L$-periodic map is horizontally
$2\pi L$-periodic. -/
theorem IsHorizPeriodic.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → F} (hf : IsHorizPeriodic L f) :
    IsHorizPeriodic L (fderiv ℝ f) := by
  intro x₁ x₂
  have hcomp : (fun z ↦ f (z + horizShift (2 * Real.pi * L))) = f := funext fun z ↦ by
    have hz : z + horizShift (2 * Real.pi * L) = pt2 (z 0 + 2 * Real.pi * L) (z 1) := by
      ext i; fin_cases i <;> simp
    rw [hz, isHorizPeriodic_iff.1 hf (z 0) (z 1), pt2_coords]
  have hpt : pt2 (x₁ + 2 * Real.pi * L) x₂ = pt2 x₁ x₂ + horizShift (2 * Real.pi * L) := by
    ext i; fin_cases i <;> simp
  rw [hpt, ← fderiv_comp_add_right (horizShift (2 * Real.pi * L)), hcomp]

/-- Odd-even horizontal reflection symmetry of a planar velocity field on the channel slab:
$u_1(-x_1, x_2) = -u_1(x_1, x_2)$ and $u_2(-x_1, x_2) = u_2(x_1, x_2)$ for all
$x_1 \in \mathbb{R}$ and $x_2 \in [-1, 1]$. -/
def IsOddEvenSymmetric (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x₁ : ℝ, ∀ x₂ ∈ Set.Icc (-1 : ℝ) 1,
    u (pt2 (-x₁) x₂) 0 = -u (pt2 x₁ x₂) 0 ∧ u (pt2 (-x₁) x₂) 1 = u (pt2 x₁ x₂) 1

theorem isOddEvenSymmetric_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsOddEvenSymmetric u = ∀ x₁ : ℝ, ∀ x₂ ∈ Set.Icc (-1 : ℝ) 1,
      u (pt2 (-x₁) x₂) 0 = -u (pt2 x₁ x₂) 0 ∧ u (pt2 (-x₁) x₂) 1 = u (pt2 x₁ x₂) 1 := by
  unfold IsOddEvenSymmetric; rfl

@[simp, grind =]
theorem isOddEvenSymmetric_iff {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsOddEvenSymmetric u ↔ ∀ x₁ : ℝ, ∀ x₂ ∈ Set.Icc (-1 : ℝ) 1,
      u (pt2 (-x₁) x₂) 0 = -u (pt2 x₁ x₂) 0 ∧ u (pt2 (-x₁) x₂) 1 = u (pt2 x₁ x₂) 1 := by
  unfold IsOddEvenSymmetric; rfl

/-- Vanishing horizontal mean $\int_0^{2\pi L} u_1(x_1, x_2)\,dx_1 = 0$ across every horizontal
cross-section $x_2 \in [-1, 1]$. -/
def HasZeroHorizMean (L : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x₂ ∈ Set.Icc (-1 : ℝ) 1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), u (pt2 x₁ x₂) 0 = 0

theorem hasZeroHorizMean_def (L : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    HasZeroHorizMean L u = ∀ x₂ ∈ Set.Icc (-1 : ℝ) 1,
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), u (pt2 x₁ x₂) 0 = 0 := by unfold HasZeroHorizMean; rfl

@[simp, grind =]
theorem hasZeroHorizMean_iff {L : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    HasZeroHorizMean L u ↔ ∀ x₂ ∈ Set.Icc (-1 : ℝ) 1,
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), u (pt2 x₁ x₂) 0 = 0 := by unfold HasZeroHorizMean; rfl

/-- Every horizontally $2\pi L$-periodic velocity field satisfying odd-even reflection symmetry
has vanishing horizontal mean on $[-1, 1]$. -/
theorem hasZeroHorizMean_of_isOddEvenSymmetric_of_isHorizPeriodic
    {L : ℝ} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hper : IsHorizPeriodic L u) (hsym : IsOddEvenSymmetric u) : HasZeroHorizMean L u := by
  intro x₂ hx₂
  have hsub : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), u (pt2 (2 * Real.pi * L - x₁) x₂) 0) =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), u (pt2 x₁ x₂) 0 := by
    simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun x₁ ↦ u (pt2 x₁ x₂) 0) (a := (0 : ℝ)) (b := 2 * Real.pi * L) (2 * Real.pi * L)
  have hneg : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), u (pt2 (2 * Real.pi * L - x₁) x₂) 0) =
      -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), u (pt2 x₁ x₂) 0) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    rw [show 2 * Real.pi * L - x₁ = -x₁ + 2 * Real.pi * L by ring,
      isHorizPeriodic_iff.1 hper (-x₁) x₂, (isOddEvenSymmetric_iff.1 hsym x₁ x₂ hx₂).1]
  linarith

/-- Navier-slip velocity boundary conditions on $\mathbb{R} \times [-1, 1]$ with period $2\pi L$,
viscosity $\mu$, and slip coefficients $\Xi = (\xi_-, \xi_+)$: horizontal $2\pi L$-periodicity,
impermeability $u_2(x_1, \pm 1) = 0$, and tangential Navier-slip laws
$\mu \partial_2 u_1(x_1, 1) = \xi_+ u_1(x_1, 1)$ and
$\mu \partial_2 u_1(x_1, -1) = -\xi_- u_1(x_1, -1)$. -/
def IsNavierSlipVelocity (L μ : ℝ) (Ξ : ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsHorizPeriodic L u ∧ ∀ x₁ : ℝ, u (pt2 x₁ 1) 1 = 0 ∧ u (pt2 x₁ (-1)) 1 = 0 ∧
    DifferentiableAt ℝ (fun y ↦ u (pt2 x₁ y) 0) 1 ∧
    DifferentiableAt ℝ (fun y ↦ u (pt2 x₁ y) 0) (-1) ∧
    μ * deriv (fun y ↦ u (pt2 x₁ y) 0) 1 = Ξ.2 * u (pt2 x₁ 1) 0 ∧
    μ * deriv (fun y ↦ u (pt2 x₁ y) 0) (-1) = -Ξ.1 * u (pt2 x₁ (-1)) 0

theorem isNavierSlipVelocity_def (L μ : ℝ) (Ξ : ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsNavierSlipVelocity L μ Ξ u = (IsHorizPeriodic L u ∧ ∀ x₁ : ℝ, u (pt2 x₁ 1) 1 = 0 ∧
      u (pt2 x₁ (-1)) 1 = 0 ∧ DifferentiableAt ℝ (fun y ↦ u (pt2 x₁ y) 0) 1 ∧
      DifferentiableAt ℝ (fun y ↦ u (pt2 x₁ y) 0) (-1) ∧
      μ * deriv (fun y ↦ u (pt2 x₁ y) 0) 1 = Ξ.2 * u (pt2 x₁ 1) 0 ∧
      μ * deriv (fun y ↦ u (pt2 x₁ y) 0) (-1) = -Ξ.1 * u (pt2 x₁ (-1)) 0) := by
  unfold IsNavierSlipVelocity; rfl

@[simp, grind =]
theorem isNavierSlipVelocity_iff {L μ : ℝ} {Ξ : ℝ × ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsNavierSlipVelocity L μ Ξ u ↔ IsHorizPeriodic L u ∧ ∀ x₁ : ℝ, u (pt2 x₁ 1) 1 = 0 ∧
      u (pt2 x₁ (-1)) 1 = 0 ∧ DifferentiableAt ℝ (fun y ↦ u (pt2 x₁ y) 0) 1 ∧
      DifferentiableAt ℝ (fun y ↦ u (pt2 x₁ y) 0) (-1) ∧
      μ * deriv (fun y ↦ u (pt2 x₁ y) 0) 1 = Ξ.2 * u (pt2 x₁ 1) 0 ∧
      μ * deriv (fun y ↦ u (pt2 x₁ y) 0) (-1) = -Ξ.1 * u (pt2 x₁ (-1)) 0 := by
  unfold IsNavierSlipVelocity; rfl

/-- Linearity under subtraction for `IsNavierSlipVelocity`. -/
theorem IsNavierSlipVelocity.sub {L μ : ℝ} {Ξ : ℝ × ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h₁ : IsNavierSlipVelocity L μ Ξ u₁) (h₂ : IsNavierSlipVelocity L μ Ξ u₂) :
    IsNavierSlipVelocity L μ Ξ (u₁ - u₂) := by
  refine isNavierSlipVelocity_iff.2
    ⟨isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      simp [(isNavierSlipVelocity_iff.1 h₁).1 x₁ x₂, (isNavierSlipVelocity_iff.1 h₂).1 x₁ x₂],
      fun x₁ ↦ ?_⟩
  obtain ⟨h1a, h1b, hd1a, hd1b, hs1a, hs1b⟩ := (isNavierSlipVelocity_iff.1 h₁).2 x₁
  obtain ⟨h2a, h2b, hd2a, hd2b, hs2a, hs2b⟩ := (isNavierSlipVelocity_iff.1 h₂).2 x₁
  have hf : (fun y ↦ (u₁ - u₂) (pt2 x₁ y) 0) =
      (fun y ↦ u₁ (pt2 x₁ y) 0) - (fun y ↦ u₂ (pt2 x₁ y) 0) := rfl
  refine ⟨by simp [h1a, h2a], by simp [h1b, h2b], hd1a.sub hd2a, hd1b.sub hd2b, ?_, ?_⟩ <;>
    rw [hf]
  · rw [deriv_sub hd1a hd2a]; simp only [Pi.sub_apply, WithLp.ofLp_sub] at *; linarith
  · rw [deriv_sub hd1b hd2b]; simp only [Pi.sub_apply, WithLp.ofLp_sub] at *; linarith

/-! ### Period-cell $L^2$ and $H^2$ norms, local $H^2$ membership, and integration helpers -/

/-- Squared $L^2$ norm $\int_0^{2\pi L} \int_{-1}^1 \|v(x_1, x_2)\|^2\,dx_2\,dx_1$ on the period
cell $(0, 2\pi L) \times (-1, 1)$. -/
def cellL2NormSq (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, ‖v (pt2 x₁ x₂)‖ ^ 2

theorem cellL2NormSq_def :
    cellL2NormSq = fun (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ↦
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, ‖v (pt2 x₁ x₂)‖ ^ 2 := by
  unfold cellL2NormSq; rfl

@[simp, grind =]
theorem cellL2NormSq_apply (L : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    cellL2NormSq L v =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, ‖v (pt2 x₁ x₂)‖ ^ 2 := by
  unfold cellL2NormSq; rfl

/-- Nonnegativity of `cellL2NormSq` when `0 ≤ L`. -/
theorem cellL2NormSq_nonneg {L : ℝ} (hL : 0 ≤ L)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : 0 ≤ cellL2NormSq L v :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _

/-- Period-cell $L^2$ norm
$\bigl(\int_0^{2\pi L} \int_{-1}^1 \|v(x_1, x_2)\|^2\,dx_2\,dx_1\bigr)^{1/2}$. -/
def cellL2Norm (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (cellL2NormSq L v)

theorem cellL2Norm_def :
    cellL2Norm = fun (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ↦
      Real.sqrt (cellL2NormSq L v) := by unfold cellL2Norm; rfl

@[simp, grind =]
theorem cellL2Norm_apply (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    cellL2Norm L v = Real.sqrt (cellL2NormSq L v) := by unfold cellL2Norm; rfl

/-- The period-cell $L^2$ norm is nonnegative for every $L$ and $v$. -/
theorem cellL2Norm_nonneg (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cellL2Norm L v := Real.sqrt_nonneg _

/-- Componentwise local $H^2$ membership of a planar vector field on the channel strip
$\mathbb{R} \times (-1, 1)$. -/
def IsInChannelH2 (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin 2, IsInLocalWkp 2 (fun x ↦ v x i)

theorem isInChannelH2_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsInChannelH2 v = ∀ i : Fin 2, IsInLocalWkp 2 (fun x ↦ v x i) := by
  unfold IsInChannelH2; rfl

@[grind =]
theorem isInChannelH2_iff {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsInChannelH2 v ↔ ∀ i : Fin 2, IsInLocalWkp 2 (fun x ↦ v x i) := by
  unfold IsInChannelH2; rfl

/-- Closure of `IsInChannelH2` under subtraction. -/
theorem IsInChannelH2.sub {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : IsInChannelH2 u) (hv : IsInChannelH2 v) : IsInChannelH2 (u - v) :=
  (show u - v = u + (-1 : ℝ) • v by ext x i; simp [sub_eq_add_neg]) ▸
    isInChannelH2_iff.2 fun i ↦
      (isInChannelH2_iff.1 hu i).add ((isInChannelH2_iff.1 hv i).smul (-1))

/-- Canonical extraction of the componentwise $W^{2,2}$ Sobolev vector of $v$ on
`periodicCell L`. -/
def cellH2Vec (L : ℝ) {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : IsInChannelH2 v) : Fin 2 → Wkp volume (periodicCell L) 2 2 :=
  fun i ↦ sliceWkp (isInChannelH2_iff.1 hv i) 0 (2 * Real.pi * L)

theorem cellH2Vec_def (L : ℝ) {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : IsInChannelH2 v) : cellH2Vec L hv =
      fun i ↦ sliceWkp (isInChannelH2_iff.1 hv i) 0 (2 * Real.pi * L) := by
  unfold cellH2Vec; rfl

@[simp, grind =]
theorem cellH2Vec_apply (L : ℝ) {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : IsInChannelH2 v) (i : Fin 2) :
    cellH2Vec L hv i = sliceWkp (isInChannelH2_iff.1 hv i) 0 (2 * Real.pi * L) := by
  unfold cellH2Vec; rfl

/-- Linearity under subtraction for `cellH2Vec`. -/
theorem cellH2Vec_sub (L : ℝ) {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : IsInChannelH2 u) (hv : IsInChannelH2 v) :
    cellH2Vec L (hu.sub hv) = cellH2Vec L hu - cellH2Vec L hv := by
  ext i; simp only [cellH2Vec_apply, Pi.sub_apply]; refine sliceWkp_eq_of_value_ae_eq _ ?_
  rw [← Wkp.valueL_apply 2, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  filter_upwards [Lp.coeFn_sub (Wkp.value 2 (cellH2Vec L hu i)) (Wkp.value 2 (cellH2Vec L hv i)),
    value_sliceWkp_ae (isInChannelH2_iff.1 hu i) 0 (2 * Real.pi * L),
    value_sliceWkp_ae (isInChannelH2_iff.1 hv i) 0 (2 * Real.pi * L)] with x h1 h2 h3
  exact h1.trans (by simp [h2, h3])

/-- Period-cell $H^2$ norm of $v$ on `periodicCell L` (equal to `‖cellH2Vec L hv‖` when
`hv : IsInChannelH2 v`, and `0` otherwise). -/
def cellH2Norm (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if hv : IsInChannelH2 v then ‖cellH2Vec L hv‖ else 0

@[simp, grind =]
theorem cellH2Norm_of_isInChannelH2 (L : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : IsInChannelH2 v) :
    cellH2Norm L v = ‖cellH2Vec L hv‖ := by unfold cellH2Norm; split_ifs; rfl

@[simp, grind =]
theorem cellH2Norm_of_not_isInChannelH2 (L : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : ¬ IsInChannelH2 v) :
    cellH2Norm L v = 0 := by unfold cellH2Norm; split_ifs; rfl

/-- Nonnegativity of `cellH2Norm`. -/
theorem cellH2Norm_nonneg (L : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cellH2Norm L v := by
  unfold cellH2Norm; split_ifs; exacts [norm_nonneg _, le_rfl]

private theorem isInLocalWkp_of_contDiffOn {m : ℕ} {U : Set E2} {f : E2 → ℝ}
    (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) (hf : ContDiffOn ℝ m f U) :
    IsInLocalWkp m f := by
  rw [isInLocalWkp_def]; intro a b _
  let K := (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  have hΩK : (channelSlice a b : Set _) ⊆ K := fun x hx ↦ by
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
    exact ⟨(x 0, x 1), ⟨⟨hx.1.le, hx.2.1.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩, pt2_coords x⟩
  exact Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m hU hf hK hΩK
    (by rintro _ ⟨⟨_, _⟩, ⟨_, hx₂⟩, rfl⟩; exact hstrip (mem_closedChannelStrip_iff.2 hx₂))

/-- Every vector field of class $C^2$ on an open neighborhood
$U \supseteq \mathbb{R} \times [-1, 1]$ belongs locally to $H^2$ on the channel strip
(`IsInChannelH2`). -/
theorem isInChannelH2_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) (hv : ContDiffOn ℝ 2 v U) :
    IsInChannelH2 v := isInChannelH2_iff.2 fun i ↦ isInLocalWkp_of_contDiffOn hU hstrip
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv)

/-- Every globally $C^2$ vector field on $\mathbb{R}^2$ satisfies `IsInChannelH2`. -/
theorem isInChannelH2_of_contDiff {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiff ℝ 2 v) : IsInChannelH2 v :=
  isInChannelH2_of_contDiffOn isOpen_univ (subset_univ _) hv.contDiffOn

private def prodToE2 : ℝ × ℝ ≃ᵐ E2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodToE2_apply (q : ℝ × ℝ) : prodToE2 q = pt2 q.1 q.2 := by
  ext i; fin_cases i <;> simp [prodToE2]

private theorem measurePreserving_prodToE2 :
    MeasurePreserving prodToE2 (volume.prod volume) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

/-- Fubini/Tonelli identification of a set integral on `channelSlice c d` with iterated interval
integrals in both coordinate orders. -/
theorem setIntegral_channelSlice_eq_iterated {c d : ℝ} (hcd : c ≤ d)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IntegrableOn g (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2))) volume) :
    (∫ p in (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2))), g p =
        ∫ x₁ in c..d, ∫ x₂ in (-1 : ℝ)..1, g (pt2 x₁ x₂)) ∧
      (∫ p in (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2))), g p =
        ∫ x₂ in (-1 : ℝ)..1, ∫ x₁ in c..d, g (pt2 x₁ x₂)) := by
  have hpre : prodToE2 ⁻¹' (channelSlice c d : Set _) = Ioo c d ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToE2_apply, mem_channelSlice_iff, and_assoc]
  have hmp : MeasurePreserving prodToE2
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))
      (volume.restrict (channelSlice c d : Set _)) := by
    rw [Measure.prod_restrict]; simpa only [hpre] using
      measurePreserving_prodToE2.restrict_preimage (measurableSet_channelSlice c d)
  have hprod : Integrable (fun q : ℝ × ℝ ↦ g (pt2 q.1 q.2))
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    simpa only [Function.comp_def, prodToE2_apply] using hmp.integrable_comp_of_integrable hg
  have hx (y : ℝ) : ∫ x in c..d, g (pt2 x y) = ∫ x in Ioo c d, g (pt2 x y) := by
    rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
  have hy (x : ℝ) : ∫ y in (-1 : ℝ)..1, g (pt2 x y) = ∫ y in Ioo (-1 : ℝ) 1, g (pt2 x y) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hbase : ∫ p in (channelSlice c d : Set _), g p = ∫ q : ℝ × ℝ, g (pt2 q.1 q.2)
      ∂((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    rw [← hmp.integral_comp']; simp_rw [prodToE2_apply]
  exact ⟨by rw [hbase, integral_prod _ hprod, intervalIntegral.integral_of_le hcd,
      integral_Ioc_eq_integral_Ioo]; simp_rw [hy],
    by rw [hbase, integral_prod_symm _ hprod, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]; simp_rw [hx]⟩

private theorem integrable_norm_sq_of_memLp {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
  simpa using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

/-- Any scalar function continuous on `closedChannelStrip` is integrable on `periodicCell L`. -/
theorem integrableOn_periodicCell_of_continuousOn (L : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g closedChannelStrip) :
    IntegrableOn g (periodicCell L : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  by_cases hL : 0 < L
  · exact ((hg.mono (by rintro _ ⟨⟨_, _⟩, ⟨_, h⟩, rfl⟩; exact mem_closedChannelStrip_iff.2 h)
      ).integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).image
        contDiff_pt2_uncurry.continuous)).mono_set fun x hx ↦ by
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
      exact ⟨(x 0, x 1), ⟨⟨hx.1.le, hx.2.1.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩, pt2_coords x⟩
  · rw [coe_channelSlice_eq_empty (by nlinarith [Real.pi_pos, not_lt.1 hL])]
    exact integrableOn_empty

/-- Iterated interval integrability on `[0, 2πL] × [-1, 1]` for functions continuous on
`closedChannelStrip`. -/
theorem intervalIntegrable_iterated_of_continuousOn {L : ℝ} (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContinuousOn g closedChannelStrip) :
    (∀ x₁ ∈ Set.uIcc 0 (2 * Real.pi * L),
      IntervalIntegrable (fun x₂ ↦ g (pt2 x₁ x₂)) volume (-1) 1) ∧
    IntervalIntegrable (fun x₁ ↦ ∫ x₂ in (-1 : ℝ)..1, g (pt2 x₁ x₂))
      volume 0 (2 * Real.pi * L) := by
  refine ⟨fun x₁ _ ↦ ContinuousOn.intervalIntegrable ?_, ContinuousOn.intervalIntegrable ?_⟩
  · rw [Set.uIcc_of_le (by norm_num)]
    exact hg.comp (contDiff_pt2_uncurry.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
      fun _ hy ↦ mem_closedChannelStrip_iff.2 hy
  · rw [Set.uIcc_of_le (by positivity)]
    let F0 : ℝ → ℝ → ℝ := fun x₁ x₂ ↦
      g (pt2 (max 0 (min (2 * Real.pi * L) x₁)) (max (-1 : ℝ) (min 1 x₂)))
    have hmap : Continuous (fun p : ℝ × ℝ ↦ pt2 (max 0 (min (2 * Real.pi * L) p.1))
        (max (-1 : ℝ) (min 1 p.2))) := contDiff_pt2_uncurry.continuous.comp
      (((continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst).prodMk
        ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_snd))
    have hcc : Continuous F0.uncurry := hg.comp_continuous hmap fun p ↦
      mem_closedChannelStrip_iff.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine ((continuous_parametric_integral_of_continuous (μ := volume)
      (s := Set.Icc (-1 : ℝ) 1) hcc isCompact_Icc).continuousOn
      (s := Set.Icc 0 (2 * Real.pi * L))).congr fun x₁ hx₁ ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x₂ hx₂ ↦ ?_; dsimp [F0]
    rw [min_eq_right hx₁.2, max_eq_right hx₁.1, min_eq_right hx₂.2, max_eq_right hx₂.1]

/-- Horizontal coordinate partial derivative of a $C^1$ vector field evaluated at `pt2 s x₂`. -/
theorem hasDerivAt_coord_pt2_left {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U)
    (i : Fin 2) (s x₂ : ℝ) (hx₂ : x₂ ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t ↦ F (pt2 t x₂) i)
      ((fderiv ℝ F (pt2 s x₂) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) i) s := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_proj, PiLp.proj_apply] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (pt2 s x₂)
      ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hstrip
        (mem_closedChannelStrip_iff.2 (by simpa using hx₂))))).hasFDerivAt).comp_hasDerivAt s
      (hasDerivAt_pt2_left s x₂)

/-- Vertical coordinate partial derivative of a $C^1$ vector field evaluated at `pt2 x₁ y`. -/
theorem hasDerivAt_coord_pt2_right {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U)
    (i : Fin 2) (x₁ y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t ↦ F (pt2 x₁ t) i)
      ((fderiv ℝ F (pt2 x₁ y) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) i) y := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_proj, PiLp.proj_apply] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (pt2 x₁ y)
      ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hstrip
        (mem_closedChannelStrip_iff.2 (by simpa using hy))))).hasFDerivAt).comp_hasDerivAt y
      (hasDerivAt_pt2_right x₁ y)

private theorem memLp_periodicCell_of_continuousOn (L : ℝ) {v : E2 → E2}
    (hv : ContinuousOn v closedChannelStrip) :
    MemLp v 2 (volume.restrict (periodicCell L : Set E2)) := by
  by_cases hL : 0 < L
  · obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image
      contDiff_pt2_uncurry.continuous).bddAbove_image
      ((hv.mono (by rintro _ ⟨⟨_, _⟩, ⟨_, h⟩, rfl⟩; exact mem_closedChannelStrip_iff.2 h)).norm)
    have : IsFiniteMeasure (volume.restrict (periodicCell L : Set E2)) :=
      isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 (2 * Real.pi * L)).measure_lt_top.ne
    exact MemLp.of_bound
      ((hv.mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
        (periodicCell L).isOpen.measurableSet) M ((ae_restrict_iff'
        (periodicCell L).isOpen.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ by
          rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
          exact hM ⟨x, ⟨(x 0, x 1), ⟨⟨hx.1.le, hx.2.1.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩,
            pt2_coords x⟩, rfl⟩))
  · rw [coe_channelSlice_eq_empty (by nlinarith [Real.pi_pos, not_lt.1 hL]),
      Measure.restrict_empty]; simp [MemLp]

private theorem cellL2Norm_eq_norm_toLp {L : ℝ} (hL : 0 ≤ L) {v : E2 → E2}
    (hv : MemLp v 2 (volume.restrict (periodicCell L : Set E2))) :
    cellL2Norm L v = ‖hv.toLp v‖ := by
  have hsq : cellL2NormSq L v = ‖hv.toLp v‖ ^ 2 := by
    rw [cellL2NormSq_apply, MemLp.norm_toLp_sq hv]
    exact (setIntegral_channelSlice_eq_iterated (by positivity)
      (integrable_norm_sq_of_memLp hv)).1.symm
  rw [cellL2Norm_apply, hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for `cellL2Norm` on vector fields continuous on `closedChannelStrip`. -/
theorem cellL2Norm_add_le {L : ℝ} (hL : 0 ≤ L)
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContinuousOn u closedChannelStrip) (hw : ContinuousOn w closedChannelStrip) :
    cellL2Norm L (u + w) ≤ cellL2Norm L u + cellL2Norm L w := by
  have hmu := memLp_periodicCell_of_continuousOn L hu
  have hmw := memLp_periodicCell_of_continuousOn L hw
  rw [cellL2Norm_eq_norm_toLp hL (hmu.add hmw), cellL2Norm_eq_norm_toLp hL hmu,
    cellL2Norm_eq_norm_toLp hL hmw, MemLp.toLp_add]; exact norm_add_le _ _

/-- Difference triangle inequality for `cellL2Norm` on vector fields continuous on
`closedChannelStrip`. -/
theorem cellL2Norm_sub_le {L : ℝ} (hL : 0 ≤ L)
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContinuousOn u closedChannelStrip) (hw : ContinuousOn w closedChannelStrip) :
    cellL2Norm L (u - w) ≤ cellL2Norm L u + cellL2Norm L w := by
  have hmu := memLp_periodicCell_of_continuousOn L hu
  have hmw := memLp_periodicCell_of_continuousOn L hw
  rw [cellL2Norm_eq_norm_toLp hL (hmu.sub hmw), cellL2Norm_eq_norm_toLp hL hmu,
    cellL2Norm_eq_norm_toLp hL hmw, MemLp.toLp_sub]; exact norm_sub_le _ _

private theorem cellL2NormSq_eq_sum_norm_value_sq {L : ℝ} (hL : 0 ≤ L) {v : E2 → E2}
    (hv : IsInChannelH2 v) :
    cellL2NormSq L v = ∑ i : Fin 2, ‖Wkp.value 2 (cellH2Vec L hv i)‖ ^ 2 := by
  let μL := volume.restrict (periodicCell L : Set E2)
  have hi_ae (i : Fin 2) :
      (fun x ↦ (Wkp.value 2 (cellH2Vec L hv i) x) ^ 2) =ᵐ[μL] fun x ↦ (v x i) ^ 2 := by
    filter_upwards [value_sliceWkp_ae (isInChannelH2_iff.1 hv i) 0 (2 * Real.pi * L)] with x hx
    rw [cellH2Vec_apply, hx]
  have hi_int (i : Fin 2) : Integrable (fun x ↦ (v x i) ^ 2) μL :=
    (integrable_norm_sq_of_memLp (Lp.memLp (Wkp.value 2 (cellH2Vec L hv i)))).congr
      (by filter_upwards [hi_ae i] with x hx; simpa [Real.norm_eq_abs, sq_abs] using hx)
  have hnorm_eq : (fun x ↦ ‖v x‖ ^ 2) = fun x ↦ (v x 0) ^ 2 + (v x 1) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have htot_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) (periodicCell L : Set _) volume := by
    rw [IntegrableOn, hnorm_eq]; exact (hi_int 0).add (hi_int 1)
  rw [cellL2NormSq_apply, ← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
    (by positivity) htot_int).1]
  change (∫ x, ‖v x‖ ^ 2 ∂μL) = _
  rw [hnorm_eq, integral_add (hi_int 0) (hi_int 1), Fin.sum_univ_two]
  have hterm (i : Fin 2) : ∫ x, (v x i) ^ 2 ∂μL = ‖Wkp.value 2 (cellH2Vec L hv i)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value 2 (cellH2Vec L hv i))]
    exact integral_congr_ae
      (by filter_upwards [hi_ae i] with x hx; simpa [Real.norm_eq_abs, sq_abs] using hx.symm)
  rw [hterm 0, hterm 1]

/-- Period-cell $L^2$-to-$H^2$ norm bound: `cellL2Norm L v ≤ √2 * cellH2Norm L v` for every
`v` satisfying `IsInChannelH2 v` and `0 ≤ L`. -/
theorem cellL2Norm_le_sqrt_two_mul_cellH2Norm {L : ℝ} (hL : 0 ≤ L)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : IsInChannelH2 v) :
    cellL2Norm L v ≤ Real.sqrt 2 * cellH2Norm L v := by
  rw [cellL2Norm_apply, cellL2NormSq_eq_sum_norm_value_sq hL hv, cellH2Norm_of_isInChannelH2 L hv]
  have hle (i : Fin 2) : ‖Wkp.value 2 (cellH2Vec L hv i)‖ ^ 2 ≤ ‖cellH2Vec L hv‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      ((Wkp.norm_value_le 2 _).trans (norm_le_pi_norm (cellH2Vec L hv) i))
  calc Real.sqrt (∑ i : Fin 2, ‖Wkp.value 2 (cellH2Vec L hv i)‖ ^ 2)
      ≤ Real.sqrt (2 * ‖cellH2Vec L hv‖ ^ 2) :=
        Real.sqrt_le_sqrt (by rw [Fin.sum_univ_two]; linarith [hle 0, hle 1])
    _ = Real.sqrt 2 * ‖cellH2Vec L hv‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-! ### Global periodic Navier-slip solutions -/

/-- Global strong/classical solution `(u, q)` of the 2D incompressible Navier–Stokes equations on
`[0, ∞) × ℝ × (-1, 1)` with horizontal period `2πL`, viscosity `μ`, Navier-slip coefficients
`Ξ = (ξ_-, ξ_+)`, and initial velocity `u₀`. -/
def IsGlobalPeriodicNavierSlipSolution (L μ : ℝ) (Ξ : ℝ × ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x ∈ closedChannelStrip, u (0, x) = u₀ x) ∧
  IsClassicalNavierStokesOn μ 0 (Set.Ioi 0) channelStrip u q ∧
  (∀ t ∈ Set.Ici (0 : ℝ), IsNavierSlipVelocity L μ Ξ (fun x ↦ u (t, x))) ∧
  (∀ t ∈ Set.Ioi (0 : ℝ), IsHorizPeriodic L (fun x ↦ q (t, x))) ∧
  (∃ U_open : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U_open ∧ closedChannelStrip ⊆ U_open ∧
    ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U_open) ∧
    ContDiffOn ℝ 1 q (Set.Ioi (0 : ℝ) ×ˢ U_open)) ∧
  (∃ hH2 : ∀ t : Set.Ici (0 : ℝ), IsInChannelH2 (fun x ↦ u (t.val, x)),
    Continuous (fun t : Set.Ici (0 : ℝ) ↦ cellH2Vec L (hH2 t)))

theorem isGlobalPeriodicNavierSlipSolution_def (L μ : ℝ) (Ξ : ℝ × ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q =
      ((∀ x ∈ closedChannelStrip, u (0, x) = u₀ x) ∧
      IsClassicalNavierStokesOn μ 0 (Set.Ioi 0) channelStrip u q ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsNavierSlipVelocity L μ Ξ (fun x ↦ u (t, x))) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), IsHorizPeriodic L (fun x ↦ q (t, x))) ∧
      (∃ U_open : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U_open ∧ closedChannelStrip ⊆ U_open ∧
        ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U_open) ∧
        ContDiffOn ℝ 1 q (Set.Ioi (0 : ℝ) ×ˢ U_open)) ∧
      (∃ hH2 : ∀ t : Set.Ici (0 : ℝ), IsInChannelH2 (fun x ↦ u (t.val, x)),
        Continuous (fun t : Set.Ici (0 : ℝ) ↦ cellH2Vec L (hH2 t)))) := by
  unfold IsGlobalPeriodicNavierSlipSolution; rfl

@[simp, grind =]
theorem isGlobalPeriodicNavierSlipSolution_iff {L μ : ℝ} {Ξ : ℝ × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q ↔
      (∀ x ∈ closedChannelStrip, u (0, x) = u₀ x) ∧
      IsClassicalNavierStokesOn μ 0 (Set.Ioi 0) channelStrip u q ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsNavierSlipVelocity L μ Ξ (fun x ↦ u (t, x))) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), IsHorizPeriodic L (fun x ↦ q (t, x))) ∧
      (∃ U_open : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U_open ∧ closedChannelStrip ⊆ U_open ∧
        ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U_open) ∧
        ContDiffOn ℝ 1 q (Set.Ioi (0 : ℝ) ×ˢ U_open)) ∧
      (∃ hH2 : ∀ t : Set.Ici (0 : ℝ), IsInChannelH2 (fun x ↦ u (t.val, x)),
        Continuous (fun t : Set.Ici (0 : ℝ) ↦ cellH2Vec L (hH2 t))) := by
  unfold IsGlobalPeriodicNavierSlipSolution; rfl

/-- The identically zero velocity and pressure solve the global periodic Navier-slip problem for
zero initial data. -/
theorem isGlobalPeriodicNavierSlipSolution_zero (L μ : ℝ) (Ξ : ℝ × ℝ) :
    IsGlobalPeriodicNavierSlipSolution L μ Ξ 0 0 0 := by
  rw [isGlobalPeriodicNavierSlipSolution_iff]
  refine ⟨fun _ _ ↦ rfl, fun t _ ↦ ⟨contDiffOn_const, isClassicalDivergenceFreeOn_zero _,
      differentiableOn_const 0, fun x _ ↦ ⟨differentiableAt_const 0, ?_⟩⟩,
    fun _ _ ↦ isNavierSlipVelocity_iff.2 ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨rfl, rfl,
      differentiableAt_const 0, differentiableAt_const 0, by simp, by simp⟩⟩,
    fun _ _ _ _ ↦ rfl, ⟨Set.univ, isOpen_univ, subset_univ _, contDiffOn_const, contDiffOn_const⟩,
    ?_⟩
  · have h2 : Δ (fun _ : E2 ↦ (0 : E2)) x = 0 := by simp
    have h3 : ∇ (fun _ : E2 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
    change deriv (fun _ : ℝ ↦ (0 : E2)) t + directionalConvection 0 0 x -
        μ • Δ (fun _ : E2 ↦ (0 : E2)) x + ∇ (fun _ : E2 ↦ (0 : ℝ)) x = 0
    rw [deriv_const, h2, h3]; simp
  · have hz : IsInChannelH2 (0 : E2 → E2) := isInChannelH2_of_contDiff contDiff_const
    exact ⟨fun _ ↦ hz, continuous_const (y := cellH2Vec L hz)⟩

end NavierSlip
