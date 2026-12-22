/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.Semijet

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stationary First-Order Hamilton–Jacobi Viscosity Solutions

Foundational theory of viscosity subsolutions, supersolutions, and solutions for stationary
first-order Hamilton–Jacobi equations $F(x, u(x), \nabla u(x)) = 0$ on real Hilbert spaces and
finite-dimensional Euclidean spaces:

1. Local stationary first-order viscosity predicates (`IsFirstOrderViscositySubsolutionOn`,
   `IsFirstOrderViscositySupersolutionOn`, `IsFirstOrderViscositySolutionOn`) on
   $\Omega \subseteq E$ with `_def`, `@[simp, grind =]` `_iff`, negation duality, open-subdomain
   monotonicity, domain congruence, and equivalence with global $C^1$ strictly touching test
   functions via radial smooth cutoffs and quartic perturbations $\varphi_1 \pm \|\cdot - x_0\|^4$.
2. Crandall–Lions strict global extremum first-order viscosity predicates
   (`IsStrictGlobalFirstOrderSubsolution`, `IsStrictGlobalFirstOrderSupersolution`,
   `IsStrictGlobalFirstOrderSolution`) on $E$, together with their unconditional equivalence on
   finite-dimensional inner product spaces to `IsFirstOrderViscosity*On Set.univ` via a locally
   finite smooth radial majorant requiring zero growth restrictions on $u$.
3. Classical $C^1$ consistency on open subdomains $\Omega \subseteq E$ and globally on $E$.
4. Positive smooth multiplier change-of-variable equivalence (`mulTransformHamiltonian`) sending
   $u \mapsto \chi u$ for positive $C^1$ multipliers $\chi$ and positive prefactors $\alpha$, in
   both local and strict global viscosity formulations.
5. Nonsmooth $C^0 \setminus C^1$ corner witness $u(x) = -\|x\|$ on `EuclideanSpace ℝ (Fin 1)`
   solving $u(x) + \sqrt{\|\nabla u(x)\|^2 + 1} = -\|x\| + \sqrt{2}$, contrasted with $+\|x\|$
   failing the viscosity supersolution inequality at the origin.

## Main declarations

* `Viscosity.IsFirstOrderViscositySubsolutionOn`,
  `Viscosity.IsFirstOrderViscositySupersolutionOn`,
  `Viscosity.IsFirstOrderViscositySolutionOn`,
  `Viscosity.isFirstOrderViscositySubsolutionOn_iff_strict`,
  `Viscosity.isFirstOrderViscositySupersolutionOn_iff_strict`,
  `Viscosity.isFirstOrderViscositySolutionOn_iff_strict`.
* `Viscosity.IsStrictGlobalFirstOrderSubsolution`,
  `Viscosity.IsStrictGlobalFirstOrderSupersolution`,
  `Viscosity.IsStrictGlobalFirstOrderSolution`,
  `Viscosity.isStrictGlobalFirstOrderSubsolution_iff_isFirstOrderViscositySubsolutionOn_univ`,
  `Viscosity.isStrictGlobalFirstOrderSupersolution_iff_isFirstOrderViscositySupersolutionOn_univ`,
  `Viscosity.isStrictGlobalFirstOrderSolution_iff_isFirstOrderViscositySolutionOn_univ`.
* `Viscosity.isFirstOrderViscositySubsolutionOn_iff_classical`,
  `Viscosity.isFirstOrderViscositySupersolutionOn_iff_classical`,
  `Viscosity.isFirstOrderViscositySolutionOn_iff_classical`,
  `Viscosity.isStrictGlobalFirstOrderSolution_iff_classical`.
* `Viscosity.mulTransformHamiltonian`,
  `Viscosity.isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian`,
  `Viscosity.isFirstOrderViscositySupersolutionOn_iff_mulTransformHamiltonian`,
  `Viscosity.isFirstOrderViscositySolutionOn_iff_mulTransformHamiltonian`,
  `Viscosity.isStrictGlobalFirstOrderSubsolution_iff_mulTransformHamiltonian`,
  `Viscosity.isStrictGlobalFirstOrderSupersolution_iff_mulTransformHamiltonian`,
  `Viscosity.isStrictGlobalFirstOrderSolution_iff_mulTransformHamiltonian`.
* `Viscosity.isStrictGlobalFirstOrderSolution_neg_norm_fin1`,
  `Viscosity.not_contDiff_neg_norm_fin1`,
  `Viscosity.not_isStrictGlobalFirstOrderSupersolution_norm_fin1`,
  `Viscosity.not_isStrictGlobalFirstOrderSupersolution_norm_rhs_fin1`.

## References

* Huynh P.N. Le, Thuy T. Le, Loc H. Nguyen, *The Carleman convexification method for
  Hamilton-Jacobi equations on the whole space*, arXiv:2206.09824 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set TauCeti.PDE Topology
open scoped ContDiff Gradient

namespace Viscosity

/-! ### Section 1: Smooth Quartic Perturbation and Radial Cutoff Helpers -/

section SmoothHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_norm_pow_four_sub (x₀ : E) :
    ContDiff ℝ ∞ (fun y : E ↦ ‖y - x₀‖ ^ 4) := by
  have hsq : ContDiff ℝ ∞ (fun y : E ↦ ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  simpa only [← pow_mul] using hsq.pow 2

/-- Localizes any function that is $C^1$ at `x₀` to a globally $C^1$ function agreeing with it on
a neighborhood of `x₀`. -/
private lemma exists_contDiff_eq_nhds_of_contDiffAt {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 φ x₀) :
    ∃ φ₁ : E → ℝ, ContDiff ℝ 1 φ₁ ∧ φ₁ =ᶠ[𝓝 x₀] φ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hφ.eventually (by simp))
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let η : E → ℝ :=
    fun y ↦ 1 - Real.smoothTransition ((4 * ‖y - x₀‖ ^ 2 - r ^ 2) / (3 * r ^ 2))
  have hsq : ContDiff ℝ ∞ (fun y : E ↦ ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul hsq).sub contDiff_const).div_const (3 * r ^ 2)))
  have hη_one : ∀ y ∈ ball x₀ (r / 2), η y = 1 := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    have hle : (4 * ‖y - x₀‖ ^ 2 - r ^ 2) / (3 * r ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (y - x₀)]) (by positivity)
    simp only [η, Real.smoothTransition.zero_of_nonpos hle, sub_zero]
  have hη_zero : ∀ y, r ≤ ‖y - x₀‖ → η y = 0 := fun y hy ↦ by
    have hge : 1 ≤ (4 * ‖y - x₀‖ ^ 2 - r ^ 2) / (3 * r ^ 2) :=
      (one_le_div (by positivity)).mpr (by nlinarith)
    simp only [η, Real.smoothTransition.one_of_one_le hge, sub_self]
  refine ⟨fun y ↦ η y * φ y, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · rcases lt_or_ge ‖y - x₀‖ (2 * r) with hy | hy
    · have hyd : dist y x₀ < r₀ := by rw [dist_eq_norm]; dsimp [r] at hy; linarith
      exact (hη_cd.contDiffAt.of_le (by simp)).mul (hball hyd)
    · have hopen : IsOpen {z : E | r < ‖z - x₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hy_mem : y ∈ {z : E | r < ‖z - x₀‖} := by
        rw [Set.mem_ofPred_eq]; linarith
      have hev : (fun z ↦ η z * φ z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hy_mem] with z hz
        rw [hη_zero z hz.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [ball_mem_nhds x₀ (half_pos hr)] with y hy
    rw [hη_one y hy, one_mul]

private lemma neg_neg_fun {α : Type*} (u : α → ℝ) : (fun x ↦ - -u x) = u := by
  ext x; exact neg_neg (u x)

private lemma neg_neg_hamiltonian {α : Type*} [AddGroup α] (F : α × ℝ × α → ℝ) :
    (fun q : α × ℝ × α ↦
      - -F ((q.1, -q.2.1, -q.2.2).1, -(q.1, -q.2.1, -q.2.2).2.1, -(q.1, -q.2.1, -q.2.2).2.2)) =
      F := by
  ext ⟨x, s, p⟩; simp

variable [CompleteSpace E]

private lemma hasGradientAt_norm_pow_four_sub (x₀ : E) :
    HasGradientAt (fun y : E ↦ ‖y - x₀‖ ^ 4) 0 x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using ((hasFDerivAt_id x₀).sub_const x₀).norm_sq
  have hquart := (hasDerivAt_pow 2 ((fun y : E ↦ ‖y - x₀‖ ^ 2) x₀)).comp_hasFDerivAt x₀ hnorm
  simpa only [Function.comp_def, ← pow_mul, smul_zero] using hquart

private lemma gradient_add_norm_pow_four_sub {φ : E → ℝ} {x₀ : E}
    (hφ : DifferentiableAt ℝ φ x₀) :
    ∇ (fun y ↦ φ y + ‖y - x₀‖ ^ 4) x₀ = ∇ φ x₀ := by
  have hq := hasGradientAt_norm_pow_four_sub x₀
  change ∇ (φ + fun y ↦ ‖y - x₀‖ ^ 4) x₀ = ∇ φ x₀
  rw [TauCeti.gradient_add hφ hq.differentiableAt, hq.gradient, add_zero]

private lemma gradient_add_const_at (φ : E → ℝ) (c : ℝ) (x₀ : E) :
    ∇ (fun y ↦ φ y + c) x₀ = ∇ φ x₀ := by
  simp only [gradient, fderiv_add_const]

private lemma gradient_neg_at (φ : E → ℝ) (x₀ : E) :
    ∇ (fun y ↦ -φ y) x₀ = -∇ φ x₀ :=
  TauCeti.gradient_neg

end SmoothHelpers

/-! ### Section 2: Local Stationary First-Order Viscosity Predicates -/

section LocalFirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : E → ℝ` is a stationary first-order viscosity **subsolution** of
$F(x, u(x), \nabla u(x)) = 0$ on `Ω` if `u` is continuous on `Ω` and whenever a function `φ` that
is $C^1$ at `x₀` touches `u` from above at `x₀` relative to `Ω`, we have
`F (x₀, u x₀, ∇ φ x₀) ≤ 0`. -/
def IsFirstOrderViscositySubsolutionOn (Ω : Set E) (F : E × ℝ × E → ℝ) (u : E → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    ∀ (φ : E → ℝ) (x₀ : E), ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
      F (x₀, u x₀, ∇ φ x₀) ≤ 0

/-- `u : E → ℝ` is a stationary first-order viscosity **supersolution** of
$F(x, u(x), \nabla u(x)) = 0$ on `Ω` if `u` is continuous on `Ω` and whenever a function `φ` that
is $C^1$ at `x₀` touches `u` from below at `x₀` relative to `Ω`, we have
`0 ≤ F (x₀, u x₀, ∇ φ x₀)`. -/
def IsFirstOrderViscositySupersolutionOn (Ω : Set E) (F : E × ℝ × E → ℝ) (u : E → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    ∀ (φ : E → ℝ) (x₀ : E), ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
      0 ≤ F (x₀, u x₀, ∇ φ x₀)

/-- `u : E → ℝ` is a stationary first-order viscosity **solution** of
$F(x, u(x), \nabla u(x)) = 0$ on `Ω` if it is simultaneously a viscosity subsolution and a
viscosity supersolution on `Ω`. -/
def IsFirstOrderViscositySolutionOn (Ω : Set E) (F : E × ℝ × E → ℝ) (u : E → ℝ) : Prop :=
  IsFirstOrderViscositySubsolutionOn Ω F u ∧ IsFirstOrderViscositySupersolutionOn Ω F u

/-- Definitional unfolding of `IsFirstOrderViscositySubsolutionOn`. -/
theorem isFirstOrderViscositySubsolutionOn_def (Ω : Set E) (F : E × ℝ × E → ℝ) (u : E → ℝ) :
    IsFirstOrderViscositySubsolutionOn Ω F u =
      (ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
          F (x₀, u x₀, ∇ φ x₀) ≤ 0) := by
  rw [IsFirstOrderViscositySubsolutionOn]

/-- Definitional unfolding of `IsFirstOrderViscositySupersolutionOn`. -/
theorem isFirstOrderViscositySupersolutionOn_def (Ω : Set E) (F : E × ℝ × E → ℝ) (u : E → ℝ) :
    IsFirstOrderViscositySupersolutionOn Ω F u =
      (ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
          0 ≤ F (x₀, u x₀, ∇ φ x₀)) := by
  rw [IsFirstOrderViscositySupersolutionOn]

/-- Definitional unfolding of `IsFirstOrderViscositySolutionOn`. -/
theorem isFirstOrderViscositySolutionOn_def (Ω : Set E) (F : E × ℝ × E → ℝ) (u : E → ℝ) :
    IsFirstOrderViscositySolutionOn Ω F u =
      (IsFirstOrderViscositySubsolutionOn Ω F u ∧ IsFirstOrderViscositySupersolutionOn Ω F u) := by
  rw [IsFirstOrderViscositySolutionOn]

@[simp, grind =]
theorem isFirstOrderViscositySubsolutionOn_iff {Ω : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsFirstOrderViscositySubsolutionOn Ω F u ↔
      ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
          F (x₀, u x₀, ∇ φ x₀) ≤ 0 := by
  rw [isFirstOrderViscositySubsolutionOn_def]

@[simp, grind =]
theorem isFirstOrderViscositySupersolutionOn_iff {Ω : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsFirstOrderViscositySupersolutionOn Ω F u ↔
      ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
          0 ≤ F (x₀, u x₀, ∇ φ x₀) := by
  rw [isFirstOrderViscositySupersolutionOn_def]

@[simp, grind =]
theorem isFirstOrderViscositySolutionOn_iff {Ω : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsFirstOrderViscositySolutionOn Ω F u ↔
      IsFirstOrderViscositySubsolutionOn Ω F u ∧ IsFirstOrderViscositySupersolutionOn Ω F u := by
  rw [isFirstOrderViscositySolutionOn_def]

/-- Continuity of a stationary first-order viscosity subsolution on `Ω`. -/
theorem IsFirstOrderViscositySubsolutionOn.continuousOn {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} (h : IsFirstOrderViscositySubsolutionOn Ω F u) : ContinuousOn u Ω :=
  h.1

/-- Continuity of a stationary first-order viscosity supersolution on `Ω`. -/
theorem IsFirstOrderViscositySupersolutionOn.continuousOn {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} (h : IsFirstOrderViscositySupersolutionOn Ω F u) : ContinuousOn u Ω :=
  h.1

/-- Continuity of a stationary first-order viscosity solution on `Ω`. -/
theorem IsFirstOrderViscositySolutionOn.continuousOn {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} (h : IsFirstOrderViscositySolutionOn Ω F u) : ContinuousOn u Ω :=
  h.1.1

/-- Negation duality: `u` is a stationary first-order viscosity supersolution of
$F(x, u(x), \nabla u(x)) = 0$ on `Ω` if and only if `-u` is a viscosity subsolution of
$-F(x, -v(x), -\nabla v(x)) = 0$ on `Ω`. -/
theorem isFirstOrderViscositySupersolutionOn_iff_neg {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} :
    IsFirstOrderViscositySupersolutionOn Ω F u ↔
      IsFirstOrderViscositySubsolutionOn Ω
        (fun q ↦ -F (q.1, -q.2.1, -q.2.2)) (fun x ↦ -u x) := by
  rw [isFirstOrderViscositySupersolutionOn_iff, isFirstOrderViscositySubsolutionOn_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu.neg, fun φ x₀ hφ ht ↦ ?_⟩,
    fun ⟨hu, h⟩ ↦ ⟨hu.neg.congr fun x _ ↦ (neg_neg (u x)).symm, fun φ x₀ hφ ht ↦ ?_⟩⟩
  · have ht' : TouchesFromBelowOn Ω u (fun x ↦ -φ x) x₀ := by
      rw [touchesFromBelowOn_iff_neg]
      simpa only [Pi.neg_def, neg_neg] using ht
    have hres := h (fun x ↦ -φ x) x₀ hφ.neg ht'
    rw [gradient_neg_at] at hres
    simp only [neg_neg]
    linarith
  · have hres := h (fun x ↦ -φ x) x₀ hφ.neg (touchesFromBelowOn_iff_neg.mp ht)
    rw [gradient_neg_at] at hres
    simp only [neg_neg] at hres
    linarith

/-- Negation duality in the reverse direction for `IsFirstOrderViscositySubsolutionOn`. -/
theorem isFirstOrderViscositySubsolutionOn_iff_neg {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} :
    IsFirstOrderViscositySubsolutionOn Ω F u ↔
      IsFirstOrderViscositySupersolutionOn Ω
        (fun q ↦ -F (q.1, -q.2.1, -q.2.2)) (fun x ↦ -u x) := by
  rw [isFirstOrderViscositySupersolutionOn_iff_neg, neg_neg_hamiltonian, neg_neg_fun]

/-- Negation duality for `IsFirstOrderViscositySolutionOn`. -/
theorem isFirstOrderViscositySolutionOn_iff_neg {Ω : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsFirstOrderViscositySolutionOn Ω F u ↔
      IsFirstOrderViscositySolutionOn Ω
        (fun q ↦ -F (q.1, -q.2.1, -q.2.2)) (fun x ↦ -u x) := by
  rw [isFirstOrderViscositySolutionOn_iff, isFirstOrderViscositySolutionOn_iff, and_comm]
  exact and_congr isFirstOrderViscositySupersolutionOn_iff_neg
    isFirstOrderViscositySubsolutionOn_iff_neg

/-- Open-subdomain monotonicity for `IsFirstOrderViscositySubsolutionOn`. -/
theorem IsFirstOrderViscositySubsolutionOn.mono {Ω Ω' : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (h : IsFirstOrderViscositySubsolutionOn Ω F u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsFirstOrderViscositySubsolutionOn Ω' F u := by
  rw [isFirstOrderViscositySubsolutionOn_iff] at h ⊢
  refine ⟨h.1.mono hsub, fun φ x₀ hφ ht ↦ ?_⟩
  rw [touchesFromAboveOn_iff] at ht
  refine h.2 φ x₀ hφ (touchesFromAboveOn_iff.mpr ⟨hsub ht.1, ht.2.1, ?_⟩)
  have hle := ht.2.2
  rw [nhdsWithin_eq_nhds.mpr (hΩ'.mem_nhds ht.1)] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Open-subdomain monotonicity for `IsFirstOrderViscositySupersolutionOn`. -/
theorem IsFirstOrderViscositySupersolutionOn.mono {Ω Ω' : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (h : IsFirstOrderViscositySupersolutionOn Ω F u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsFirstOrderViscositySupersolutionOn Ω' F u :=
  isFirstOrderViscositySupersolutionOn_iff_neg.mpr
    ((isFirstOrderViscositySupersolutionOn_iff_neg.mp h).mono hΩ' hsub)

/-- Open-subdomain monotonicity for `IsFirstOrderViscositySolutionOn`. -/
theorem IsFirstOrderViscositySolutionOn.mono {Ω Ω' : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (h : IsFirstOrderViscositySolutionOn Ω F u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsFirstOrderViscositySolutionOn Ω' F u :=
  ⟨h.1.mono hΩ' hsub, h.2.mono hΩ' hsub⟩

/-- Congruence of `IsFirstOrderViscositySubsolutionOn` under functions agreeing on `Ω` and
Hamiltonians agreeing over `Ω`. -/
theorem IsFirstOrderViscositySubsolutionOn.congr {Ω : Set E} {F₁ F₂ : E × ℝ × E → ℝ}
    {u₁ u₂ : E → ℝ} (h : IsFirstOrderViscositySubsolutionOn Ω F₁ u₁)
    (hF : ∀ x ∈ Ω, ∀ s p, F₁ (x, s, p) = F₂ (x, s, p)) (hu : Set.EqOn u₁ u₂ Ω) :
    IsFirstOrderViscositySubsolutionOn Ω F₂ u₂ := by
  rw [isFirstOrderViscositySubsolutionOn_iff] at h ⊢
  refine ⟨h.1.congr hu.symm, fun φ x₀ hφ ht ↦ ?_⟩
  rw [touchesFromAboveOn_iff] at ht
  have ht₁ : TouchesFromAboveOn Ω u₁ φ x₀ := by
    rw [touchesFromAboveOn_iff]
    refine ⟨ht.1, (hu ht.1).trans ht.2.1, ?_⟩
    filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hyΩ
    rwa [hu hyΩ]
  have hres := h.2 φ x₀ hφ ht₁
  rwa [hF x₀ ht.1 (u₁ x₀) (∇ φ x₀), hu ht.1] at hres

/-- Congruence of `IsFirstOrderViscositySupersolutionOn` under functions agreeing on `Ω` and
Hamiltonians agreeing over `Ω`. -/
theorem IsFirstOrderViscositySupersolutionOn.congr {Ω : Set E} {F₁ F₂ : E × ℝ × E → ℝ}
    {u₁ u₂ : E → ℝ} (h : IsFirstOrderViscositySupersolutionOn Ω F₁ u₁)
    (hF : ∀ x ∈ Ω, ∀ s p, F₁ (x, s, p) = F₂ (x, s, p)) (hu : Set.EqOn u₁ u₂ Ω) :
    IsFirstOrderViscositySupersolutionOn Ω F₂ u₂ := by
  rw [isFirstOrderViscositySupersolutionOn_iff_neg] at h ⊢
  exact h.congr (fun x hx s p ↦ by rw [hF x hx (-s) (-p)]) fun x hx ↦ by dsimp; rw [hu hx]

/-- Congruence of `IsFirstOrderViscositySolutionOn` under functions agreeing on `Ω` and
Hamiltonians agreeing over `Ω`. -/
theorem IsFirstOrderViscositySolutionOn.congr {Ω : Set E} {F₁ F₂ : E × ℝ × E → ℝ}
    {u₁ u₂ : E → ℝ} (h : IsFirstOrderViscositySolutionOn Ω F₁ u₁)
    (hF : ∀ x ∈ Ω, ∀ s p, F₁ (x, s, p) = F₂ (x, s, p)) (hu : Set.EqOn u₁ u₂ Ω) :
    IsFirstOrderViscositySolutionOn Ω F₂ u₂ :=
  ⟨h.1.congr hF hu, h.2.congr hF hu⟩

/-- **Strict-touching and global-$C^1$ equivalence for subsolutions**: testing against functions
that are $C^1$ at `x₀` and touch `u` from above on `Ω` is equivalent to testing against globally
$C^1$ functions `φ` (`ContDiff ℝ 1 φ`) that strictly touch `u` from above on `Ω` (realized via a
smooth radial cutoff and the quartic perturbation `φ₁ + ‖· - x₀‖ ^ 4`). -/
theorem isFirstOrderViscositySubsolutionOn_iff_strict {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} :
    IsFirstOrderViscositySubsolutionOn Ω F u ↔
      ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ → StrictTouchesFromAboveOn Ω u φ x₀ →
          F (x₀, u x₀, ∇ φ x₀) ≤ 0 := by
  rw [isFirstOrderViscositySubsolutionOn_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun φ x₀ hφ ht ↦ h φ x₀ hφ.contDiffAt ht.touchesFromAboveOn⟩,
    fun ⟨hu, h⟩ ↦ ⟨hu, fun φ x₀ hφ ht ↦ ?_⟩⟩
  obtain ⟨φ₁, hφ₁_cd, hφ₁_eq⟩ := exists_contDiff_eq_nhds_of_contDiffAt hφ
  let ψ : E → ℝ := fun y ↦ φ₁ y + ‖y - x₀‖ ^ 4
  have hψ_cd : ContDiff ℝ 1 ψ :=
    hφ₁_cd.add ((contDiff_norm_pow_four_sub x₀).of_le (by simp))
  have hφ₁_x₀ : φ₁ x₀ = φ x₀ := hφ₁_eq.eq_of_nhds
  rw [touchesFromAboveOn_iff] at ht
  have hψ_st : StrictTouchesFromAboveOn Ω u ψ x₀ := by
    rw [strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, by simp [ψ, hφ₁_x₀, ht.2.1], ?_⟩
    filter_upwards [ht.2.2, hφ₁_eq.filter_mono nhdsWithin_le_nhds] with y hy hφ₁y hne
    have hpos : 0 < ‖y - x₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 4
    change u y < φ₁ y + ‖y - x₀‖ ^ 4
    linarith
  have hg : ∇ ψ x₀ = ∇ φ x₀ :=
    (gradient_add_norm_pow_four_sub (hφ₁_cd.differentiable one_ne_zero x₀)).trans hφ₁_eq.gradient_eq
  have hres := h ψ x₀ hψ_cd hψ_st
  rwa [hg] at hres

/-- **Strict-touching and global-$C^1$ equivalence for supersolutions**: testing against functions
that are $C^1$ at `x₀` and touch `u` from below on `Ω` is equivalent to testing against globally
$C^1$ functions `φ` (`ContDiff ℝ 1 φ`) that strictly touch `u` from below on `Ω` (realized via a
smooth radial cutoff and the quartic perturbation `φ₁ - ‖· - x₀‖ ^ 4`). -/
theorem isFirstOrderViscositySupersolutionOn_iff_strict {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} :
    IsFirstOrderViscositySupersolutionOn Ω F u ↔
      ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ → StrictTouchesFromBelowOn Ω u φ x₀ →
          0 ≤ F (x₀, u x₀, ∇ φ x₀) := by
  rw [isFirstOrderViscositySupersolutionOn_iff_neg, isFirstOrderViscositySubsolutionOn_iff_strict]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu.neg.congr fun x _ ↦ (neg_neg (u x)).symm, fun φ x₀ hφ ht ↦ ?_⟩,
    fun ⟨hu, h⟩ ↦ ⟨hu.neg, fun φ x₀ hφ ht ↦ ?_⟩⟩
  · have hres := h (fun x ↦ -φ x) x₀ hφ.neg (strictTouchesFromBelowOn_iff_neg.mp ht)
    rw [gradient_neg_at] at hres
    simp only [neg_neg] at hres
    linarith
  · have ht' : StrictTouchesFromBelowOn Ω u (fun x ↦ -φ x) x₀ := by
      rw [strictTouchesFromBelowOn_iff_neg]
      simpa only [Pi.neg_def, neg_neg] using ht
    have hres := h (fun x ↦ -φ x) x₀ hφ.neg ht'
    rw [gradient_neg_at] at hres
    simp only [neg_neg]
    linarith

/-- **Strict-touching and global-$C^1$ equivalence for solutions**. -/
theorem isFirstOrderViscositySolutionOn_iff_strict {Ω : Set E} {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsFirstOrderViscositySolutionOn Ω F u ↔
      (ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ → StrictTouchesFromAboveOn Ω u φ x₀ →
          F (x₀, u x₀, ∇ φ x₀) ≤ 0) ∧
      (ContinuousOn u Ω ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ → StrictTouchesFromBelowOn Ω u φ x₀ →
          0 ≤ F (x₀, u x₀, ∇ φ x₀)) := by
  rw [isFirstOrderViscositySolutionOn_iff, isFirstOrderViscositySubsolutionOn_iff_strict,
    isFirstOrderViscositySupersolutionOn_iff_strict]

end LocalFirstOrder

/-! ### Section 3: Global Strict-Extremum Stationary First-Order Viscosity Predicates -/

section StrictGlobalFirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Crandall–Lions global strict-maximum stationary first-order viscosity **subsolution** on `E`:
`u` is continuous on `E` and whenever `φ ∈ C¹(E)` is such that `u - φ` attains a strict global
maximum on `E` at `x₀`, we have `F (x₀, u x₀, ∇ φ x₀) ≤ 0`. -/
def IsStrictGlobalFirstOrderSubsolution (F : E × ℝ × E → ℝ) (u : E → ℝ) : Prop :=
  Continuous u ∧
    ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ →
      (∀ x, x ≠ x₀ → u x - φ x < u x₀ - φ x₀) → F (x₀, u x₀, ∇ φ x₀) ≤ 0

/-- Crandall–Lions global strict-minimum stationary first-order viscosity **supersolution** on `E`:
`u` is continuous on `E` and whenever `φ ∈ C¹(E)` is such that `u - φ` attains a strict global
minimum on `E` at `x₀`, we have `0 ≤ F (x₀, u x₀, ∇ φ x₀)`. -/
def IsStrictGlobalFirstOrderSupersolution (F : E × ℝ × E → ℝ) (u : E → ℝ) : Prop :=
  Continuous u ∧
    ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ →
      (∀ x, x ≠ x₀ → u x₀ - φ x₀ < u x - φ x) → 0 ≤ F (x₀, u x₀, ∇ φ x₀)

/-- Crandall–Lions global strict-extremum stationary first-order viscosity **solution** on `E`. -/
def IsStrictGlobalFirstOrderSolution (F : E × ℝ × E → ℝ) (u : E → ℝ) : Prop :=
  IsStrictGlobalFirstOrderSubsolution F u ∧ IsStrictGlobalFirstOrderSupersolution F u

/-- Definitional unfolding of `IsStrictGlobalFirstOrderSubsolution`. -/
theorem isStrictGlobalFirstOrderSubsolution_def (F : E × ℝ × E → ℝ) (u : E → ℝ) :
    IsStrictGlobalFirstOrderSubsolution F u =
      (Continuous u ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ →
          (∀ x, x ≠ x₀ → u x - φ x < u x₀ - φ x₀) → F (x₀, u x₀, ∇ φ x₀) ≤ 0) := by
  rw [IsStrictGlobalFirstOrderSubsolution]

/-- Definitional unfolding of `IsStrictGlobalFirstOrderSupersolution`. -/
theorem isStrictGlobalFirstOrderSupersolution_def (F : E × ℝ × E → ℝ) (u : E → ℝ) :
    IsStrictGlobalFirstOrderSupersolution F u =
      (Continuous u ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ →
          (∀ x, x ≠ x₀ → u x₀ - φ x₀ < u x - φ x) → 0 ≤ F (x₀, u x₀, ∇ φ x₀)) := by
  rw [IsStrictGlobalFirstOrderSupersolution]

/-- Definitional unfolding of `IsStrictGlobalFirstOrderSolution`. -/
theorem isStrictGlobalFirstOrderSolution_def (F : E × ℝ × E → ℝ) (u : E → ℝ) :
    IsStrictGlobalFirstOrderSolution F u =
      (IsStrictGlobalFirstOrderSubsolution F u ∧ IsStrictGlobalFirstOrderSupersolution F u) := by
  rw [IsStrictGlobalFirstOrderSolution]

@[simp, grind =]
theorem isStrictGlobalFirstOrderSubsolution_iff {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSubsolution F u ↔
      Continuous u ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ →
          (∀ x, x ≠ x₀ → u x - φ x < u x₀ - φ x₀) → F (x₀, u x₀, ∇ φ x₀) ≤ 0 := by
  rw [isStrictGlobalFirstOrderSubsolution_def]

@[simp, grind =]
theorem isStrictGlobalFirstOrderSupersolution_iff {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSupersolution F u ↔
      Continuous u ∧
        ∀ (φ : E → ℝ) (x₀ : E), ContDiff ℝ 1 φ →
          (∀ x, x ≠ x₀ → u x₀ - φ x₀ < u x - φ x) → 0 ≤ F (x₀, u x₀, ∇ φ x₀) := by
  rw [isStrictGlobalFirstOrderSupersolution_def]

@[simp, grind =]
theorem isStrictGlobalFirstOrderSolution_iff {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSolution F u ↔
      IsStrictGlobalFirstOrderSubsolution F u ∧ IsStrictGlobalFirstOrderSupersolution F u := by
  rw [isStrictGlobalFirstOrderSolution_def]

/-- Continuity of a strict global first-order subsolution. -/
theorem IsStrictGlobalFirstOrderSubsolution.continuous {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (h : IsStrictGlobalFirstOrderSubsolution F u) : Continuous u :=
  h.1

/-- Continuity of a strict global first-order supersolution. -/
theorem IsStrictGlobalFirstOrderSupersolution.continuous {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (h : IsStrictGlobalFirstOrderSupersolution F u) : Continuous u :=
  h.1

/-- Continuity of a strict global first-order solution. -/
theorem IsStrictGlobalFirstOrderSolution.continuous {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (h : IsStrictGlobalFirstOrderSolution F u) : Continuous u :=
  h.1.1

/-- Negation duality for `IsStrictGlobalFirstOrderSupersolution`. -/
theorem isStrictGlobalFirstOrderSupersolution_iff_neg {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSupersolution F u ↔
      IsStrictGlobalFirstOrderSubsolution
        (fun q ↦ -F (q.1, -q.2.1, -q.2.2)) (fun x ↦ -u x) := by
  rw [isStrictGlobalFirstOrderSupersolution_iff, isStrictGlobalFirstOrderSubsolution_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu.neg, fun φ x₀ hφ hmax ↦ ?_⟩,
    fun ⟨hu, h⟩ ↦ ⟨by rw [← neg_neg_fun u]; exact hu.neg, fun φ x₀ hφ hmin ↦ ?_⟩⟩
  · have hres := h (fun x ↦ -φ x) x₀ hφ.neg fun x hx ↦ by linarith [hmax x hx]
    rw [gradient_neg_at] at hres
    simp only [neg_neg]
    linarith
  · have hres := h (fun x ↦ -φ x) x₀ hφ.neg fun x hx ↦ by linarith [hmin x hx]
    rw [gradient_neg_at] at hres
    simp only [neg_neg] at hres
    linarith

/-- Negation duality in the reverse direction for `IsStrictGlobalFirstOrderSubsolution`. -/
theorem isStrictGlobalFirstOrderSubsolution_iff_neg {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSubsolution F u ↔
      IsStrictGlobalFirstOrderSupersolution
        (fun q ↦ -F (q.1, -q.2.1, -q.2.2)) (fun x ↦ -u x) := by
  rw [isStrictGlobalFirstOrderSupersolution_iff_neg, neg_neg_hamiltonian, neg_neg_fun]

/-- Negation duality for `IsStrictGlobalFirstOrderSolution`. -/
theorem isStrictGlobalFirstOrderSolution_iff_neg {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSolution F u ↔
      IsStrictGlobalFirstOrderSolution
        (fun q ↦ -F (q.1, -q.2.1, -q.2.2)) (fun x ↦ -u x) := by
  rw [isStrictGlobalFirstOrderSolution_iff, isStrictGlobalFirstOrderSolution_iff, and_comm]
  exact and_congr isStrictGlobalFirstOrderSupersolution_iff_neg
    isStrictGlobalFirstOrderSubsolution_iff_neg

/-- On any real Hilbert space `E`, every whole-space local viscosity subsolution is a strict global
first-order subsolution. -/
theorem IsFirstOrderViscositySubsolutionOn.isStrictGlobalFirstOrderSubsolution
    {F : E × ℝ × E → ℝ} {u : E → ℝ} (h : IsFirstOrderViscositySubsolutionOn Set.univ F u) :
    IsStrictGlobalFirstOrderSubsolution F u := by
  rw [isFirstOrderViscositySubsolutionOn_iff] at h
  rw [isStrictGlobalFirstOrderSubsolution_iff]
  refine ⟨continuousOn_univ.mp h.1, fun φ x₀ hφ hmax ↦ ?_⟩
  let φ_shift : E → ℝ := fun x ↦ φ x + (u x₀ - φ x₀)
  have ht : TouchesFromAboveOn Set.univ u φ_shift x₀ := by
    rw [touchesFromAboveOn_iff]
    refine ⟨trivial, by simp [φ_shift], .of_forall fun x ↦ ?_⟩
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [φ_shift]
    · dsimp [φ_shift]; linarith [hmax x hne]
  have hres := h.2 φ_shift x₀ (hφ.contDiffAt.add contDiffAt_const) ht
  rwa [gradient_add_const_at] at hres

end StrictGlobalFirstOrder

/-! ### Section 4: Equivalence of Local Whole-Space and Strict Global Predicates -/

section EquivalenceUniv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Locally finite smooth radial majorant on a finite-dimensional real inner product space: given
continuous `u` and $C^1$ `ψ` with `u x < ψ x` on `closedBall x₀ δ \ {x₀}` (`0 < δ ≤ 1`), constructs
`W ∈ C^1(E)` vanishing on a neighborhood of `x₀` such that `u x < ψ x + W x` for all `x ≠ x₀`,
with zero growth assumption on `u`. -/
private lemma exists_contDiff_radial_majorant {u ψ : E → ℝ} {x₀ : E} {δ : ℝ}
    (hu : Continuous u) (hψ : ContDiff ℝ 1 ψ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hlocal : ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → u x < ψ x) :
    ∃ W : E → ℝ, ContDiff ℝ 1 W ∧ W =ᶠ[𝓝 x₀] 0 ∧ ∀ x, x ≠ x₀ → u x < ψ x + W x := by
  have hsq : ContDiff ℝ ∞ (fun x : E ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  let θ₀ : E → ℝ :=
    fun x ↦ Real.smoothTransition ((4 * ‖x - x₀‖ ^ 2 - δ ^ 2) / (3 * δ ^ 2))
  let θ : ℕ → E → ℝ :=
    fun k x ↦ Real.smoothTransition ((‖x - x₀‖ ^ 2 - (k : ℝ) ^ 2) / (2 * (k : ℝ) + 1))
  let S : ℕ → Set ℝ := fun k ↦ (fun y ↦ |u y - ψ y|) '' closedBall x₀ ((k : ℝ) + 2)
  let M : ℕ → ℝ := fun k ↦ sSup (S k) + 1
  have hθ₀_cd : ContDiff ℝ ∞ θ₀ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul hsq).sub contDiff_const).div_const (3 * δ ^ 2))
  have hθ_cd : ∀ k : ℕ, ContDiff ℝ ∞ (θ k) := fun k ↦
    Real.smoothTransition.contDiff.comp
      ((hsq.sub contDiff_const).div_const (2 * (k : ℝ) + 1))
  have hθ₀_zero : ∀ x ∈ closedBall x₀ (δ / 2), θ₀ x = 0 := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) (by positivity))
  have hθ₀_one : ∀ x, δ ≤ ‖x - x₀‖ → θ₀ x = 1 := fun x hx ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by nlinarith))
  have hθ_zero : ∀ (k : ℕ) (x : E), ‖x - x₀‖ ≤ k → θ k x = 0 := fun k x hx ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) (by positivity))
  have hθ_one : ∀ (k : ℕ) (x : E), (k : ℝ) + 1 ≤ ‖x - x₀‖ → θ k x = 1 := fun k x hx ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by nlinarith))
  have hS_bdd : ∀ k : ℕ, BddAbove (S k) := fun k ↦
    ((isCompact_closedBall x₀ ((k : ℝ) + 2)).image (hu.sub hψ.continuous).abs).bddAbove
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦ by
    have h0 : 0 ≤ sSup (S k) := (abs_nonneg _).trans
      (le_csSup (hS_bdd k) ⟨x₀, mem_closedBall_self (by positivity), rfl⟩)
    dsimp [M]; linarith
  have hM_gt : ∀ (k : ℕ) (y : E), y ∈ closedBall x₀ ((k : ℝ) + 2) → u y - ψ y < M k :=
    fun k y hy ↦ by
      have hle : |u y - ψ y| ≤ sSup (S k) := le_csSup (hS_bdd k) ⟨y, hy, rfl⟩
      dsimp [M]; linarith [le_abs_self (u y - ψ y)]
  let W : E → ℝ := fun x ↦ M 0 * θ₀ x + ∑' n : ℕ, M (n + 1) * θ (n + 1) x
  have hW_fin : ∀ (N : ℕ) (y : E), y ∈ ball x₀ ((N : ℝ) + 1) →
      W y = M 0 * θ₀ y + ∑ n ∈ Finset.range N, M (n + 1) * θ (n + 1) y := fun N y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    dsimp [W]; congr 1
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hnk : ‖y - x₀‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast; linarith
    rw [hθ_zero (n + 1) y hnk, mul_zero]
  have hW_cd : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.mpr fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x - x₀‖
    have hx_ball : x ∈ ball x₀ ((N : ℝ) + 1) := by rw [mem_ball, dist_eq_norm]; linarith
    let W_N : E → ℝ := fun y ↦ M 0 * θ₀ y + ∑ n ∈ Finset.range N, M (n + 1) * θ (n + 1) y
    have hWN_cd : ContDiff ℝ 1 W_N :=
      ((contDiff_const.mul hθ₀_cd).add
        (ContDiff.sum fun n _ ↦ contDiff_const.mul (hθ_cd (n + 1)))).of_le (by simp)
    exact hWN_cd.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_ball) fun y hy ↦ hW_fin N y hy)
  have hW_nhds : W =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [ball_mem_nhds x₀ (half_pos hδ_pos)] with y hy
    have hy1 : y ∈ ball x₀ ((0 : ℕ) + 1 : ℝ) := by rw [mem_ball] at hy ⊢; push_cast; linarith
    rw [hW_fin 0 y hy1, Finset.range_zero, Finset.sum_empty, add_zero,
      hθ₀_zero y (ball_subset_closedBall hy), mul_zero]
    rfl
  refine ⟨W, hW_cd, hW_nhds, fun x hx_ne ↦ ?_⟩
  have hterm_nonneg : ∀ (n : ℕ) (y : E), 0 ≤ M (n + 1) * θ (n + 1) y := fun n _ ↦
    mul_nonneg (hM_pos (n + 1)).le (Real.smoothTransition.nonneg _)
  have h0_nonneg : ∀ y : E, 0 ≤ M 0 * θ₀ y := fun _ ↦
    mul_nonneg (hM_pos 0).le (Real.smoothTransition.nonneg _)
  rcases le_or_gt ‖x - x₀‖ δ with hrδ | hrδ
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x - x₀‖
    have hx_ball : x ∈ ball x₀ ((N : ℝ) + 1) := by rw [mem_ball, dist_eq_norm]; linarith
    have hW_nonneg : 0 ≤ W x := by
      rw [hW_fin N x hx_ball]
      exact add_nonneg (h0_nonneg x) (Finset.sum_nonneg fun n _ ↦ hterm_nonneg n x)
    have hx_cb : x ∈ closedBall x₀ δ := by rwa [mem_closedBall, dist_eq_norm]
    linarith [hlocal x hx_cb hx_ne]
  · rcases le_or_gt ‖x - x₀‖ 2 with hr2 | hr2
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x - x₀‖
      have hx_ball : x ∈ ball x₀ ((N : ℝ) + 1) := by rw [mem_ball, dist_eq_norm]; linarith
      have hM0_le : M 0 ≤ W x := by
        rw [hW_fin N x hx_ball, hθ₀_one x hrδ.le, mul_one]
        linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.range N) ↦ hterm_nonneg n x]
      have hx_cb : x ∈ closedBall x₀ (((0 : ℕ) : ℝ) + 2) := by
        rw [mem_closedBall, dist_eq_norm]; push_cast; linarith
      linarith [hM_gt 0 x hx_cb]
    · set k : ℕ := Nat.floor ‖x - x₀‖
      have hk_le : (k : ℝ) ≤ ‖x - x₀‖ := Nat.floor_le (norm_nonneg _)
      have hk_lt : ‖x - x₀‖ < (k : ℝ) + 1 := Nat.lt_floor_add_one ‖x - x₀‖
      obtain ⟨m, hkm⟩ : ∃ m, k = m + 2 := Nat.exists_eq_add_of_le' (Nat.le_floor hr2.le)
      set N : ℕ := max (k + 1) (m + 1)
      have hx_ball : x ∈ ball x₀ ((N : ℝ) + 1) := by
        rw [mem_ball, dist_eq_norm]
        have hN_ge : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_left (k + 1) (m + 1)
        linarith
      have hm_mem : m ∈ Finset.range N := Finset.mem_range.mpr
        (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right (k + 1) (m + 1)))
      have hθm_one : θ (m + 1) x = 1 := hθ_one (m + 1) x (by
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [hkm]; push_cast; ring
        linarith)
      have hMm_le : M (m + 1) ≤ W x := by
        rw [hW_fin N x hx_ball]
        have hsum_le := Finset.single_le_sum (fun n _ ↦ hterm_nonneg n x) hm_mem
        rw [hθm_one, mul_one] at hsum_le
        linarith [h0_nonneg x]
      have hx_cb : x ∈ closedBall x₀ (((m + 1 : ℕ) : ℝ) + 2) := by
        rw [mem_closedBall, dist_eq_norm]
        have hcast : ((m + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by rw [hkm]; push_cast; ring
        linarith
      linarith [hM_gt (m + 1) x hx_cb]

/-- **Equivalence of strict global and local whole-space first-order viscosity subsolutions**:
on any finite-dimensional real inner product space `E`, `IsStrictGlobalFirstOrderSubsolution F u`
is equivalent to `IsFirstOrderViscositySubsolutionOn Set.univ F u` without any growth assumption
on `u`. -/
theorem isStrictGlobalFirstOrderSubsolution_iff_isFirstOrderViscositySubsolutionOn_univ
    {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSubsolution F u ↔ IsFirstOrderViscositySubsolutionOn Set.univ F u := by
  refine ⟨fun h ↦ ?_, IsFirstOrderViscositySubsolutionOn.isStrictGlobalFirstOrderSubsolution⟩
  rw [isStrictGlobalFirstOrderSubsolution_iff] at h
  rw [isFirstOrderViscositySubsolutionOn_iff_strict]
  refine ⟨h.1.continuousOn, fun φ x₀ hφ ht ↦ ?_⟩
  rw [strictTouchesFromAboveOn_iff, nhdsWithin_univ] at ht
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ht.2.2
  set δ : ℝ := min (r / 2) 1
  have hlocal : ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → u x < φ x := fun x hx hne ↦
    hball (lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hr)) hne
  obtain ⟨W, hW_cd, hW_nhds, hW_gt⟩ :=
    exists_contDiff_radial_majorant h.1 hφ (lt_min (half_pos hr) zero_lt_one) (min_le_right _ _)
      hlocal
  let Φ : E → ℝ := fun x ↦ φ x + W x
  have hW_x₀ : W x₀ = 0 := hW_nhds.eq_of_nhds
  have hΦ_max : ∀ x, x ≠ x₀ → u x - Φ x < u x₀ - Φ x₀ := fun x hne ↦ by
    dsimp [Φ]; rw [hW_x₀, add_zero, ht.2.1, sub_self]; linarith [hW_gt x hne]
  have hW_grad : ∇ W x₀ = 0 := hW_nhds.gradient_eq.trans (by simp [gradient])
  have hΦ_grad : ∇ Φ x₀ = ∇ φ x₀ := by
    change ∇ (φ + W) x₀ = ∇ φ x₀
    rw [TauCeti.gradient_add (hφ.differentiable one_ne_zero x₀)
      (hW_cd.differentiable one_ne_zero x₀), hW_grad, add_zero]
  have hres := h.2 Φ x₀ (hφ.add hW_cd) hΦ_max
  rwa [hΦ_grad] at hres

/-- **Equivalence of strict global and local whole-space first-order viscosity supersolutions**
on any finite-dimensional real inner product space `E`. -/
theorem isStrictGlobalFirstOrderSupersolution_iff_isFirstOrderViscositySupersolutionOn_univ
    {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSupersolution F u ↔
      IsFirstOrderViscositySupersolutionOn Set.univ F u := by
  rw [isStrictGlobalFirstOrderSupersolution_iff_neg,
    isFirstOrderViscositySupersolutionOn_iff_neg,
    isStrictGlobalFirstOrderSubsolution_iff_isFirstOrderViscositySubsolutionOn_univ]

/-- **Equivalence of strict global and local whole-space first-order viscosity solutions**
on any finite-dimensional real inner product space `E`. -/
theorem isStrictGlobalFirstOrderSolution_iff_isFirstOrderViscositySolutionOn_univ
    {F : E × ℝ × E → ℝ} {u : E → ℝ} :
    IsStrictGlobalFirstOrderSolution F u ↔ IsFirstOrderViscositySolutionOn Set.univ F u := by
  rw [isStrictGlobalFirstOrderSolution_iff, isFirstOrderViscositySolutionOn_iff,
    isStrictGlobalFirstOrderSubsolution_iff_isFirstOrderViscositySubsolutionOn_univ,
    isStrictGlobalFirstOrderSupersolution_iff_isFirstOrderViscositySupersolutionOn_univ]

end EquivalenceUniv

/-! ### Section 5: Classical $C^1$ Solution Equivalence -/

section ClassicalEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_eq_of_isLocalMax_sub {u φ : E → ℝ} {x₀ : E}
    (hu : DifferentiableAt ℝ u x₀) (hφ : DifferentiableAt ℝ φ x₀)
    (hmax : IsLocalMax (fun x ↦ u x - φ x) x₀) :
    ∇ φ x₀ = ∇ u x₀ := by
  have hfeq : fderiv ℝ φ x₀ = fderiv ℝ u x₀ :=
    (sub_eq_zero.mp ((fderiv_sub hu hφ).symm.trans hmax.fderiv_eq_zero)).symm
  simp only [gradient, hfeq]

/-- **Classical $C^1$ equivalence for local stationary first-order subsolutions**: on an open set
`Ω ⊆ E`, a $C^1$ function `u` on `Ω` is a viscosity subsolution of $F(x, u(x), \nabla u(x)) = 0$
if and only if `F (x, u x, ∇ u x) ≤ 0` for all `x ∈ Ω`. -/
theorem isFirstOrderViscositySubsolutionOn_iff_classical {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    IsFirstOrderViscositySubsolutionOn Ω F u ↔ ∀ x ∈ Ω, F (x, u x, ∇ u x) ≤ 0 := by
  rw [isFirstOrderViscositySubsolutionOn_iff]
  refine ⟨fun ⟨_, h⟩ x hx ↦ h u x (hu.contDiffAt (hΩ.mem_nhds hx))
    (touchesFromAboveOn_iff.mpr ⟨hx, rfl, .of_forall fun _ ↦ le_rfl⟩),
    fun h ↦ ⟨hu.continuousOn, fun φ x₀ hφ ht ↦ ?_⟩⟩
  rw [touchesFromAboveOn_iff] at ht
  have hu_at : ContDiffAt ℝ 1 u x₀ := hu.contDiffAt (hΩ.mem_nhds ht.1)
  have hle : ∀ᶠ x in 𝓝 x₀, u x ≤ φ x := by
    have hle' := ht.2.2
    rwa [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds ht.1)] at hle'
  have hmax : IsLocalMax (fun x ↦ u x - φ x) x₀ :=
    hle.mono fun x hx ↦ by linarith [ht.2.1]
  rw [gradient_eq_of_isLocalMax_sub (hu_at.differentiableAt one_ne_zero)
    (hφ.differentiableAt one_ne_zero) hmax]
  exact h x₀ ht.1

/-- **Classical $C^1$ equivalence for local stationary first-order supersolutions**: on an open set
`Ω ⊆ E`, a $C^1$ function `u` on `Ω` is a viscosity supersolution of $F(x, u(x), \nabla u(x)) = 0$
if and only if `0 ≤ F (x, u x, ∇ u x)` for all `x ∈ Ω`. -/
theorem isFirstOrderViscositySupersolutionOn_iff_classical {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    IsFirstOrderViscositySupersolutionOn Ω F u ↔ ∀ x ∈ Ω, 0 ≤ F (x, u x, ∇ u x) := by
  rw [isFirstOrderViscositySupersolutionOn_iff_neg,
    isFirstOrderViscositySubsolutionOn_iff_classical hΩ hu.neg]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hres := h x hx; rw [gradient_neg_at] at hres; simp only [neg_neg] at hres; linarith
  · rw [gradient_neg_at]; simp only [neg_neg]; linarith [h x hx]

/-- **Classical $C^1$ equivalence for local stationary first-order solutions**: on an open set
`Ω ⊆ E`, a $C^1$ function `u` on `Ω` is a viscosity solution of $F(x, u(x), \nabla u(x)) = 0$ if
and only if `F (x, u x, ∇ u x) = 0` for all `x ∈ Ω`. -/
theorem isFirstOrderViscositySolutionOn_iff_classical {Ω : Set E} {F : E × ℝ × E → ℝ}
    {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    IsFirstOrderViscositySolutionOn Ω F u ↔ ∀ x ∈ Ω, F (x, u x, ∇ u x) = 0 := by
  rw [isFirstOrderViscositySolutionOn_iff,
    isFirstOrderViscositySubsolutionOn_iff_classical hΩ hu,
    isFirstOrderViscositySupersolutionOn_iff_classical hΩ hu]
  exact ⟨fun ⟨h1, h2⟩ x hx ↦ le_antisymm (h1 x hx) (h2 x hx),
    fun h ↦ ⟨fun x hx ↦ (h x hx).le, fun x hx ↦ (h x hx).ge⟩⟩

/-- **Classical $C^1$ equivalence for strict global first-order subsolutions**: for `u ∈ C¹(E)`,
`IsStrictGlobalFirstOrderSubsolution F u ↔ ∀ x, F (x, u x, ∇ u x) ≤ 0`. -/
theorem isStrictGlobalFirstOrderSubsolution_iff_classical {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) :
    IsStrictGlobalFirstOrderSubsolution F u ↔ ∀ x, F (x, u x, ∇ u x) ≤ 0 := by
  rw [isStrictGlobalFirstOrderSubsolution_iff]
  refine ⟨fun ⟨_, h⟩ x₀ ↦ ?_, fun h ↦ ⟨hu.continuous, fun φ x₀ hφ hmax ↦ ?_⟩⟩
  · let φ : E → ℝ := fun x ↦ u x + ‖x - x₀‖ ^ 4
    have hφ_cd : ContDiff ℝ 1 φ := hu.add ((contDiff_norm_pow_four_sub x₀).of_le (by simp))
    have hφ_max : ∀ x, x ≠ x₀ → u x - φ x < u x₀ - φ x₀ := fun x hne ↦ by
      have hpos : 0 < ‖x - x₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 4
      dsimp [φ]; simp only [sub_self, norm_zero]; linarith
    have hres := h φ x₀ hφ_cd hφ_max
    rwa [gradient_add_norm_pow_four_sub (hu.differentiable one_ne_zero x₀)] at hres
  · have hloc : IsLocalMax (fun x ↦ u x - φ x) x₀ := .of_forall fun x ↦ by
      rcases eq_or_ne x x₀ with rfl | hne
      · exact le_rfl
      · exact (hmax x hne).le
    rw [gradient_eq_of_isLocalMax_sub (hu.differentiable one_ne_zero x₀)
      (hφ.differentiable one_ne_zero x₀) hloc]
    exact h x₀

/-- **Classical $C^1$ equivalence for strict global first-order supersolutions**: for `u ∈ C¹(E)`,
`IsStrictGlobalFirstOrderSupersolution F u ↔ ∀ x, 0 ≤ F (x, u x, ∇ u x)`. -/
theorem isStrictGlobalFirstOrderSupersolution_iff_classical {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) :
    IsStrictGlobalFirstOrderSupersolution F u ↔ ∀ x, 0 ≤ F (x, u x, ∇ u x) := by
  rw [isStrictGlobalFirstOrderSupersolution_iff_neg,
    isStrictGlobalFirstOrderSubsolution_iff_classical hu.neg]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hres := h x; rw [gradient_neg_at] at hres; simp only [neg_neg] at hres; linarith
  · rw [gradient_neg_at]; simp only [neg_neg]; linarith [h x]

/-- **Classical $C^1$ equivalence for strict global first-order solutions**: for `u ∈ C¹(E)`,
`IsStrictGlobalFirstOrderSolution F u ↔ ∀ x, F (x, u x, ∇ u x) = 0`. -/
theorem isStrictGlobalFirstOrderSolution_iff_classical {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) :
    IsStrictGlobalFirstOrderSolution F u ↔ ∀ x, F (x, u x, ∇ u x) = 0 := by
  rw [isStrictGlobalFirstOrderSolution_iff,
    isStrictGlobalFirstOrderSubsolution_iff_classical hu,
    isStrictGlobalFirstOrderSupersolution_iff_classical hu]
  exact ⟨fun ⟨h1, h2⟩ x ↦ le_antisymm (h1 x) (h2 x),
    fun h ↦ ⟨fun x ↦ (h x).le, fun x ↦ (h x).ge⟩⟩

end ClassicalEquivalence

/-! ### Section 6: Positive Smooth Multiplier Change-of-Variable Equivalence -/

section MultiplierChangeOfVariable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Transformed first-order Hamiltonian governing $v(x) = \chi(x) u(x)$ when $u$ solves
$F(x, u(x), \nabla u(x)) = 0$, scaled by an outer positive factor $\alpha(x)$:
\[
  \widetilde{F}_{\alpha,\chi}(x, s, q)
    = \alpha(x)\, F\Bigl(x,\; \frac{s}{\chi(x)},\;
        \chi(x)^{-2}\bigl(\chi(x) q - s \nabla \chi(x)\bigr)\Bigr).
\] -/
def mulTransformHamiltonian (α χ : E → ℝ) (F : E × ℝ × E → ℝ) : E × ℝ × E → ℝ :=
  fun p ↦ α p.1 * F (p.1, p.2.1 / χ p.1, (χ p.1 ^ 2)⁻¹ • (χ p.1 • p.2.2 - p.2.1 • ∇ χ p.1))

/-- Definitional unfolding of `mulTransformHamiltonian`. -/
theorem mulTransformHamiltonian_def (α χ : E → ℝ) (F : E × ℝ × E → ℝ) :
    mulTransformHamiltonian α χ F =
      fun p ↦ α p.1 * F (p.1, p.2.1 / χ p.1,
        (χ p.1 ^ 2)⁻¹ • (χ p.1 • p.2.2 - p.2.1 • ∇ χ p.1)) := by
  ext p
  rw [mulTransformHamiltonian]

@[simp, grind =]
theorem mulTransformHamiltonian_apply (α χ : E → ℝ) (F : E × ℝ × E → ℝ)
    (x : E) (s : ℝ) (q : E) :
    mulTransformHamiltonian α χ F (x, s, q) =
      α x * F (x, s / χ x, (χ x ^ 2)⁻¹ • (χ x • q - s • ∇ χ x)) := by
  rw [mulTransformHamiltonian_def]

private lemma gradient_mul_at {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  have hfd : HasFDerivAt (fun y ↦ f y * g y)
      (toDual ℝ E (f x • ∇ g x + g x • ∇ f x)) x := by
    refine (hf.hasFDerivAt.smul hg.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ← toDual_gradient, toDual_apply_apply, map_add, map_smul, smul_eq_mul]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma mulTransformHamiltonian_eval_eq {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {x₀ : E}
    (hχ0 : χ x₀ ≠ 0) (s : ℝ) (p : E) :
    mulTransformHamiltonian α χ F (x₀, χ x₀ * s, χ x₀ • p + s • ∇ χ x₀) =
      α x₀ * F (x₀, s, p) := by
  rw [mulTransformHamiltonian_apply, mul_div_cancel_left₀ s hχ0]
  have hvec : (χ x₀ ^ 2)⁻¹ • (χ x₀ • (χ x₀ • p + s • ∇ χ x₀) - (χ x₀ * s) • ∇ χ x₀) = p := by
    rw [smul_add, smul_smul, smul_smul, ← sq, add_sub_cancel_right,
      inv_smul_smul₀ (pow_ne_zero 2 hχ0)]
  rw [hvec]

private lemma mulTransformHamiltonian_neg_comm (α χ : E → ℝ) (F : E × ℝ × E → ℝ) :
    mulTransformHamiltonian α χ (fun q ↦ -F (q.1, -q.2.1, -q.2.2)) =
      fun q ↦ -mulTransformHamiltonian α χ F (q.1, -q.2.1, -q.2.2) := by
  ext ⟨x, s, p⟩
  simp only [mulTransformHamiltonian_apply, neg_div, smul_neg, neg_smul, sub_neg_eq_add, mul_neg]
  congr 3
  rw [← smul_neg, neg_sub, sub_eq_add_neg, add_comm]

private lemma isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian_aux
    {Ω : Set E} {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hχ : ∀ x ∈ Ω, ContDiffAt ℝ 1 χ x)
    (hχ_pos : ∀ x ∈ Ω, 0 < χ x) (hα_pos : ∀ x ∈ Ω, 0 < α x) :
    IsFirstOrderViscositySubsolutionOn Ω F u ↔
      IsFirstOrderViscositySubsolutionOn Ω
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  have hχ_cont : ContinuousOn χ Ω := fun x hx ↦ (hχ x hx).continuousAt.continuousWithinAt
  rw [isFirstOrderViscositySubsolutionOn_iff, isFirstOrderViscositySubsolutionOn_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hχ_cont.mul hu, fun ψ x₀ hψ ht ↦ ?_⟩,
    fun ⟨hχu, h⟩ ↦ ⟨?_, fun φ x₀ hφ ht ↦ ?_⟩⟩
  · rw [touchesFromAboveOn_iff] at ht
    have hx₀ : x₀ ∈ Ω := ht.1
    have hχ_at : ContDiffAt ℝ 1 χ x₀ := hχ x₀ hx₀
    have hχ0_ne : χ x₀ ≠ 0 := (hχ_pos x₀ hx₀).ne'
    let φ : E → ℝ := fun x ↦ ψ x / χ x
    have hφ_cd : ContDiffAt ℝ 1 φ x₀ := hψ.div hχ_at hχ0_ne
    have hφ_x₀ : φ x₀ = u x₀ := by
      dsimp [φ]; rw [← ht.2.1, mul_div_cancel_left₀ (u x₀) hχ0_ne]
    have ht_φ : TouchesFromAboveOn Ω u φ x₀ := by
      rw [touchesFromAboveOn_iff]
      refine ⟨hx₀, hφ_x₀.symm, ?_⟩
      filter_upwards [ht.2.2, self_mem_nhdsWithin] with x hx hxΩ
      exact (le_div_iff₀' (hχ_pos x hxΩ)).mpr hx
    have hmul_eq : (fun x ↦ χ x * φ x) =ᶠ[𝓝 x₀] ψ :=
      ((hχ_at.continuousAt.eventually (Ioi_mem_nhds (hχ_pos x₀ hx₀))).mono fun _ hx ↦ hx.ne').mono
        fun x hx ↦ mul_div_cancel₀ (ψ x) hx
    have hψ_grad : ∇ ψ x₀ = χ x₀ • ∇ φ x₀ + u x₀ • ∇ χ x₀ := by
      rw [← hmul_eq.gradient_eq, gradient_mul_at (hχ_at.differentiableAt one_ne_zero)
        (hφ_cd.differentiableAt one_ne_zero), hφ_x₀]
    rw [hψ_grad, mulTransformHamiltonian_eval_eq hχ0_ne (u x₀) (∇ φ x₀)]
    exact mul_nonpos_of_nonneg_of_nonpos (hα_pos x₀ hx₀).le (h φ x₀ hφ_cd ht_φ)
  · exact (hχu.div hχ_cont fun x hx ↦ (hχ_pos x hx).ne').congr
      fun x hx ↦ (mul_div_cancel_left₀ (u x) (hχ_pos x hx).ne').symm
  · rw [touchesFromAboveOn_iff] at ht
    have hx₀ : x₀ ∈ Ω := ht.1
    have hχ_at : ContDiffAt ℝ 1 χ x₀ := hχ x₀ hx₀
    let ψ : E → ℝ := fun x ↦ χ x * φ x
    have ht_ψ : TouchesFromAboveOn Ω (fun x ↦ χ x * u x) ψ x₀ := by
      rw [touchesFromAboveOn_iff]
      refine ⟨hx₀, by dsimp [ψ]; rw [ht.2.1], ?_⟩
      filter_upwards [ht.2.2, self_mem_nhdsWithin] with x hx hxΩ
      exact mul_le_mul_of_nonneg_left hx (hχ_pos x hxΩ).le
    have hψ_grad : ∇ ψ x₀ = χ x₀ • ∇ φ x₀ + u x₀ • ∇ χ x₀ := by
      rw [gradient_mul_at (hχ_at.differentiableAt one_ne_zero) (hφ.differentiableAt one_ne_zero),
        ← ht.2.1]
    have hres := h ψ x₀ (hχ_at.mul hφ) ht_ψ
    rw [hψ_grad, mulTransformHamiltonian_eval_eq (hχ_pos x₀ hx₀).ne' (u x₀) (∇ φ x₀)] at hres
    exact nonpos_of_mul_nonpos_right hres (hα_pos x₀ hx₀)

/-- **Positive smooth multiplier equivalence for local stationary first-order subsolutions** on an
open set `Ω` with `ContDiffOn ℝ 1 χ Ω`: `u` is a viscosity subsolution for `F` on `Ω` if and only
if `x ↦ χ x * u x` is a viscosity subsolution for `mulTransformHamiltonian α χ F` on `Ω`. -/
theorem isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian_of_contDiffOn
    {Ω : Set E} {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ 1 χ Ω)
    (hχ_pos : ∀ x ∈ Ω, 0 < χ x) (hα_pos : ∀ x ∈ Ω, 0 < α x) :
    IsFirstOrderViscositySubsolutionOn Ω F u ↔
      IsFirstOrderViscositySubsolutionOn Ω
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) :=
  isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian_aux
    (fun _ hx ↦ hχ.contDiffAt (hΩ.mem_nhds hx)) hχ_pos hα_pos

/-- **Positive smooth multiplier equivalence for local stationary first-order supersolutions** on
an open set `Ω` with `ContDiffOn ℝ 1 χ Ω`. -/
theorem isFirstOrderViscositySupersolutionOn_iff_mulTransformHamiltonian_of_contDiffOn
    {Ω : Set E} {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ 1 χ Ω)
    (hχ_pos : ∀ x ∈ Ω, 0 < χ x) (hα_pos : ∀ x ∈ Ω, 0 < α x) :
    IsFirstOrderViscositySupersolutionOn Ω F u ↔
      IsFirstOrderViscositySupersolutionOn Ω
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  rw [isFirstOrderViscositySupersolutionOn_iff_neg,
    isFirstOrderViscositySupersolutionOn_iff_neg,
    isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian_of_contDiffOn
      hΩ hχ hχ_pos hα_pos,
    mulTransformHamiltonian_neg_comm]
  simp only [mul_neg]

/-- **Positive smooth multiplier equivalence for local stationary first-order solutions** on an
open set `Ω` with `ContDiffOn ℝ 1 χ Ω`. -/
theorem isFirstOrderViscositySolutionOn_iff_mulTransformHamiltonian_of_contDiffOn
    {Ω : Set E} {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ 1 χ Ω)
    (hχ_pos : ∀ x ∈ Ω, 0 < χ x) (hα_pos : ∀ x ∈ Ω, 0 < α x) :
    IsFirstOrderViscositySolutionOn Ω F u ↔
      IsFirstOrderViscositySolutionOn Ω
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  rw [isFirstOrderViscositySolutionOn_iff, isFirstOrderViscositySolutionOn_iff,
    isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian_of_contDiffOn
      hΩ hχ hχ_pos hα_pos,
    isFirstOrderViscositySupersolutionOn_iff_mulTransformHamiltonian_of_contDiffOn
      hΩ hχ hχ_pos hα_pos]

/-- **Positive smooth multiplier equivalence for local stationary first-order subsolutions** on
any subset `Ω ⊆ E` when `ContDiff ℝ 1 χ`, `∀ x, 0 < χ x`, and `∀ x, 0 < α x`. -/
theorem isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian
    {Ω : Set E} {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) (hα_pos : ∀ x, 0 < α x) :
    IsFirstOrderViscositySubsolutionOn Ω F u ↔
      IsFirstOrderViscositySubsolutionOn Ω
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) :=
  isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian_aux
    (fun _ _ ↦ hχ.contDiffAt) (fun x _ ↦ hχ_pos x) (fun x _ ↦ hα_pos x)

/-- **Positive smooth multiplier equivalence for local stationary first-order supersolutions** on
any subset `Ω ⊆ E` when `ContDiff ℝ 1 χ`, `∀ x, 0 < χ x`, and `∀ x, 0 < α x`. -/
theorem isFirstOrderViscositySupersolutionOn_iff_mulTransformHamiltonian
    {Ω : Set E} {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) (hα_pos : ∀ x, 0 < α x) :
    IsFirstOrderViscositySupersolutionOn Ω F u ↔
      IsFirstOrderViscositySupersolutionOn Ω
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  rw [isFirstOrderViscositySupersolutionOn_iff_neg,
    isFirstOrderViscositySupersolutionOn_iff_neg,
    isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian hχ hχ_pos hα_pos,
    mulTransformHamiltonian_neg_comm]
  simp only [mul_neg]

/-- **Positive smooth multiplier equivalence for local stationary first-order solutions** on any
subset `Ω ⊆ E` when `ContDiff ℝ 1 χ`, `∀ x, 0 < χ x`, and `∀ x, 0 < α x`. -/
theorem isFirstOrderViscositySolutionOn_iff_mulTransformHamiltonian
    {Ω : Set E} {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) (hα_pos : ∀ x, 0 < α x) :
    IsFirstOrderViscositySolutionOn Ω F u ↔
      IsFirstOrderViscositySolutionOn Ω
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  rw [isFirstOrderViscositySolutionOn_iff, isFirstOrderViscositySolutionOn_iff,
    isFirstOrderViscositySubsolutionOn_iff_mulTransformHamiltonian hχ hχ_pos hα_pos,
    isFirstOrderViscositySupersolutionOn_iff_mulTransformHamiltonian hχ hχ_pos hα_pos]

/-- **Positive smooth multiplier equivalence for strict global first-order subsolutions**: for any
`χ ∈ C¹(E)` with `∀ x, 0 < χ x` and any `α : E → ℝ` with `∀ x, 0 < α x`, `u` is a strict global
first-order subsolution for `F` if and only if `x ↦ χ x * u x` is a strict global first-order
subsolution for `mulTransformHamiltonian α χ F`. -/
theorem isStrictGlobalFirstOrderSubsolution_iff_mulTransformHamiltonian
    {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) (hα_pos : ∀ x, 0 < α x) :
    IsStrictGlobalFirstOrderSubsolution F u ↔
      IsStrictGlobalFirstOrderSubsolution
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  rw [isStrictGlobalFirstOrderSubsolution_iff, isStrictGlobalFirstOrderSubsolution_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hχ.continuous.mul hu, fun ψ x₀ hψ hmax ↦ ?_⟩,
    fun ⟨hχu, h⟩ ↦ ⟨?_, fun φ x₀ hφ hmax ↦ ?_⟩⟩
  · let ψ_shift : E → ℝ := fun x ↦ ψ x + (χ x₀ * u x₀ - ψ x₀)
    have hψs_cd : ContDiff ℝ 1 ψ_shift := hψ.add contDiff_const
    let φ : E → ℝ := fun x ↦ ψ_shift x / χ x
    have hφ_cd : ContDiff ℝ 1 φ := hψs_cd.div hχ fun x ↦ (hχ_pos x).ne'
    have hφ_x₀ : φ x₀ = u x₀ := by
      dsimp [φ, ψ_shift]
      rw [add_sub_cancel, mul_div_cancel_left₀ (u x₀) (hχ_pos x₀).ne']
    have hφ_max : ∀ x, x ≠ x₀ → u x - φ x < u x₀ - φ x₀ := fun x hne ↦ by
      rw [hφ_x₀, sub_self, sub_neg]
      exact (lt_div_iff₀' (hχ_pos x)).mpr (by dsimp [ψ_shift]; linarith [hmax x hne])
    have hmul_eq : (fun x ↦ χ x * φ x) = ψ_shift :=
      funext fun x ↦ mul_div_cancel₀ (ψ_shift x) (hχ_pos x).ne'
    have hψ_grad : ∇ ψ x₀ = χ x₀ • ∇ φ x₀ + u x₀ • ∇ χ x₀ := by
      rw [← gradient_add_const_at ψ (χ x₀ * u x₀ - ψ x₀) x₀]
      change ∇ ψ_shift x₀ = _
      rw [← hmul_eq, gradient_mul_at (hχ.differentiable one_ne_zero x₀)
        (hφ_cd.differentiable one_ne_zero x₀), hφ_x₀]
    rw [hψ_grad, mulTransformHamiltonian_eval_eq (hχ_pos x₀).ne' (u x₀) (∇ φ x₀)]
    exact mul_nonpos_of_nonneg_of_nonpos (hα_pos x₀).le (h φ x₀ hφ_cd hφ_max)
  · have hdiv : Continuous (fun x ↦ (χ x * u x) / χ x) :=
      hχu.div hχ.continuous fun x ↦ (hχ_pos x).ne'
    rwa [show u = fun x ↦ (χ x * u x) / χ x from
      funext fun x ↦ (mul_div_cancel_left₀ (u x) (hχ_pos x).ne').symm]
  · let φ_shift : E → ℝ := fun x ↦ φ x + (u x₀ - φ x₀)
    have hφs_cd : ContDiff ℝ 1 φ_shift := hφ.add contDiff_const
    let ψ : E → ℝ := fun x ↦ χ x * φ_shift x
    have hφs_x₀ : φ_shift x₀ = u x₀ := by dsimp [φ_shift]; ring
    have hψ_max : ∀ x, x ≠ x₀ → χ x * u x - ψ x < χ x₀ * u x₀ - ψ x₀ := fun x hne ↦ by
      dsimp [ψ]
      rw [hφs_x₀, sub_self, sub_neg]
      exact mul_lt_mul_of_pos_left (by dsimp [φ_shift]; linarith [hmax x hne]) (hχ_pos x)
    have hψ_grad : ∇ ψ x₀ = χ x₀ • ∇ φ x₀ + u x₀ • ∇ χ x₀ := by
      rw [gradient_mul_at (hχ.differentiable one_ne_zero x₀)
        (hφs_cd.differentiable one_ne_zero x₀), hφs_x₀,
        gradient_add_const_at φ (u x₀ - φ x₀) x₀]
    have hres := h ψ x₀ (hχ.mul hφs_cd) hψ_max
    rw [hψ_grad, mulTransformHamiltonian_eval_eq (hχ_pos x₀).ne' (u x₀) (∇ φ x₀)] at hres
    exact nonpos_of_mul_nonpos_right hres (hα_pos x₀)

/-- **Positive smooth multiplier equivalence for strict global first-order supersolutions**. -/
theorem isStrictGlobalFirstOrderSupersolution_iff_mulTransformHamiltonian
    {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) (hα_pos : ∀ x, 0 < α x) :
    IsStrictGlobalFirstOrderSupersolution F u ↔
      IsStrictGlobalFirstOrderSupersolution
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  rw [isStrictGlobalFirstOrderSupersolution_iff_neg,
    isStrictGlobalFirstOrderSupersolution_iff_neg,
    isStrictGlobalFirstOrderSubsolution_iff_mulTransformHamiltonian hχ hχ_pos hα_pos,
    mulTransformHamiltonian_neg_comm]
  simp only [mul_neg]

/-- **Positive smooth multiplier equivalence for strict global first-order solutions**. -/
theorem isStrictGlobalFirstOrderSolution_iff_mulTransformHamiltonian
    {α χ : E → ℝ} {F : E × ℝ × E → ℝ} {u : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_pos : ∀ x, 0 < χ x) (hα_pos : ∀ x, 0 < α x) :
    IsStrictGlobalFirstOrderSolution F u ↔
      IsStrictGlobalFirstOrderSolution
        (mulTransformHamiltonian α χ F) (fun x ↦ χ x * u x) := by
  rw [isStrictGlobalFirstOrderSolution_iff, isStrictGlobalFirstOrderSolution_iff,
    isStrictGlobalFirstOrderSubsolution_iff_mulTransformHamiltonian hχ hχ_pos hα_pos,
    isStrictGlobalFirstOrderSupersolution_iff_mulTransformHamiltonian hχ hχ_pos hα_pos]

end MultiplierChangeOfVariable

/-! ### Section 7: Nonsmooth Corner Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section CornerWitnesses

private def toEuclideanFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  invFun x := (WithLp.ofLp x) 0
  left_inv _ := rfl
  right_inv x := by ext i; rw [Fin.eq_zero i]
  norm_map' t := by
    change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = ‖t‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

private lemma norm_euclideanFin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |toEuclideanFin1.symm x| := by
  conv_lhs => rw [← toEuclideanFin1.apply_symm_apply x, toEuclideanFin1.norm_map]
  exact Real.norm_eq_abs _

private lemma hasDerivAt_comp_toEuclideanFin1 {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hφ : DifferentiableAt ℝ φ x₀) :
    HasDerivAt (fun t ↦ φ (toEuclideanFin1 t))
      (toEuclideanFin1.symm (∇ φ x₀)) (toEuclideanFin1.symm x₀) := by
  set t₀ : ℝ := toEuclideanFin1.symm x₀
  have hx₀ : toEuclideanFin1 t₀ = x₀ := toEuclideanFin1.apply_symm_apply x₀
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    toEuclideanFin1.toContinuousLinearEquiv.toContinuousLinearMap
  have hline : HasDerivAt (fun t : ℝ ↦ toEuclideanFin1 t) (toEuclideanFin1 1) t₀ := by
    simpa [L] using (L.hasFDerivAt (x := t₀)).hasDerivAt
  have hdiff : DifferentiableAt ℝ φ (toEuclideanFin1 t₀) := by rwa [hx₀]
  refine (hdiff.hasFDerivAt.comp_hasDerivAt t₀ hline).congr_deriv ?_
  rw [← toDual_gradient, toDual_apply_apply, hx₀]
  have hmap := toEuclideanFin1.inner_map_map (toEuclideanFin1.symm (∇ φ x₀)) 1
  rw [toEuclideanFin1.apply_symm_apply] at hmap
  simpa [Real.inner_apply] using hmap

private lemma neg_one_le_of_hasDerivAt_zero {g : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt g d 0)
    (hlow : ∀ t : ℝ, 0 < t → -t ≤ g t - g 0) : -1 ≤ d := by
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (0 + t) - g 0)) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  calc (-1 : ℝ) = t⁻¹ * (-t) := by rw [mul_neg, inv_mul_cancel₀ ht.ne']
    _ ≤ t⁻¹ * (g (0 + t) - g 0) := by
      rw [zero_add]; exact mul_le_mul_of_nonneg_left (hlow t ht) (inv_nonneg.mpr ht.le)

private lemma le_one_of_hasDerivAt_zero {g : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt g d 0)
    (hlow : ∀ t : ℝ, t < 0 → t ≤ g t - g 0) : d ≤ 1 := by
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (0 + t) - g 0)) (𝓝[<] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  rw [zero_add]
  have hmul := mul_le_mul_of_nonpos_left (hlow t ht) (inv_nonpos.mpr ht.le)
  rwa [inv_mul_cancel₀ ht.ne] at hmul

private lemma norm_grad_eq_one_of_localExtr_neg_norm_fin1 {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hφ : ContDiff ℝ 1 φ) (hx₀ : x₀ ≠ 0)
    (hextr : IsLocalExtr (fun x ↦ -‖x‖ - φ x) x₀) :
    ‖∇ φ x₀‖ = 1 := by
  let t₀ : ℝ := toEuclideanFin1.symm x₀
  have ht₀_ne : t₀ ≠ 0 := fun h ↦ hx₀ (by
    rw [← toEuclideanFin1.apply_symm_apply x₀]
    change toEuclideanFin1 t₀ = 0
    rw [h, map_zero])
  have hd := hasDerivAt_comp_toEuclideanFin1 (hφ.differentiable one_ne_zero x₀)
  have hslice : IsLocalExtr (fun t : ℝ ↦ -|t| - φ (toEuclideanFin1 t)) t₀ := by
    have hcomp : IsLocalExtr (fun t : ℝ ↦ -‖toEuclideanFin1 t‖ - φ (toEuclideanFin1 t)) t₀ := by
      have hx₀_eq : toEuclideanFin1 t₀ = x₀ := toEuclideanFin1.apply_symm_apply x₀
      rw [← hx₀_eq] at hextr
      exact hextr.comp_of_tendsto toEuclideanFin1.continuous.continuousAt
    refine hcomp.congr (.of_forall fun t ↦ ?_)
    dsimp; rw [toEuclideanFin1.norm_map, Real.norm_eq_abs]
  rw [norm_euclideanFin1_eq_abs]
  rcases lt_trichotomy t₀ 0 with ht_neg | ht_zero | ht_pos
  · have hev : (fun t : ℝ ↦ t - φ (toEuclideanFin1 t)) =ᶠ[𝓝 t₀]
        (fun t : ℝ ↦ -|t| - φ (toEuclideanFin1 t)) := by
      filter_upwards [Iio_mem_nhds ht_neg] with t (ht : t < 0)
      rw [abs_of_neg ht, neg_neg]
    have h0 := (hslice.congr hev.symm).hasDerivAt_eq_zero ((hasDerivAt_id t₀).sub hd)
    rw [show toEuclideanFin1.symm (∇ φ x₀) = 1 by linarith, abs_one]
  · exact absurd ht_zero ht₀_ne
  · have hev : (fun t : ℝ ↦ -t - φ (toEuclideanFin1 t)) =ᶠ[𝓝 t₀]
        (fun t : ℝ ↦ -|t| - φ (toEuclideanFin1 t)) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with t (ht : 0 < t)
      rw [abs_of_pos ht]
    have h0 := (hslice.congr hev.symm).hasDerivAt_eq_zero ((hasDerivAt_id t₀).neg.sub hd)
    rw [show toEuclideanFin1.symm (∇ φ x₀) = -1 by linarith, abs_neg, abs_one]

/-- Nonsmooth $C^0 \setminus C^1$ corner witness: on `EuclideanSpace ℝ (Fin 1)`, the concave
corner function $u(x) = -\|x\|$ is a strict global first-order viscosity solution of
$u(x) + \sqrt{\|\nabla u(x)\|^2 + 1} = -\|x\| + \sqrt{2}$. -/
theorem isStrictGlobalFirstOrderSolution_neg_norm_fin1 :
    IsStrictGlobalFirstOrderSolution
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        q.2.1 + √(‖q.2.2‖ ^ 2 + 1) - (-‖q.1‖ + √2))
      (fun x ↦ -‖x‖) := by
  rw [isStrictGlobalFirstOrderSolution_iff, isStrictGlobalFirstOrderSubsolution_iff,
    isStrictGlobalFirstOrderSupersolution_iff]
  refine ⟨⟨continuous_norm.neg, fun φ x₀ hφ hmax ↦ ?_⟩,
    ⟨continuous_norm.neg, fun φ x₀ hφ hmin ↦ ?_⟩⟩
  · rcases eq_or_ne x₀ 0 with rfl | hx₀
    · have hd : HasDerivAt (fun t ↦ φ (toEuclideanFin1 t)) (toEuclideanFin1.symm (∇ φ 0)) 0 := by
        simpa using hasDerivAt_comp_toEuclideanFin1 (hφ.differentiable one_ne_zero 0)
      have hlow_all : ∀ t : ℝ, t ≠ 0 → -|t| ≤ φ (toEuclideanFin1 t) - φ (toEuclideanFin1 0) :=
        fun t ht ↦ by
          have hx_ne : toEuclideanFin1 t ≠ 0 := fun h ↦
            ht (toEuclideanFin1.injective (h.trans (map_zero _).symm))
          have h := hmax (toEuclideanFin1 t) hx_ne
          rw [norm_zero, neg_zero, zero_sub, toEuclideanFin1.norm_map, Real.norm_eq_abs] at h
          rw [map_zero]
          linarith
      have hd_ge : -1 ≤ toEuclideanFin1.symm (∇ φ 0) :=
        neg_one_le_of_hasDerivAt_zero hd fun t ht ↦ by
          have := hlow_all t ht.ne'; rwa [abs_of_pos ht] at this
      have hd_le : toEuclideanFin1.symm (∇ φ 0) ≤ 1 :=
        le_one_of_hasDerivAt_zero hd fun t ht ↦ by
          have := hlow_all t ht.ne; rwa [abs_of_neg ht, neg_neg] at this
      have habs : |toEuclideanFin1.symm (∇ φ 0)| ≤ 1 := abs_le.mpr ⟨hd_ge, hd_le⟩
      have hsq_le : ‖∇ φ 0‖ ^ 2 + 1 ≤ 2 := by
        rw [norm_euclideanFin1_eq_abs]; nlinarith [abs_nonneg (toEuclideanFin1.symm (∇ φ 0))]
      dsimp only
      rw [norm_zero, neg_zero, zero_add]
      linarith [Real.sqrt_le_sqrt hsq_le]
    · have hextr : IsLocalExtr (fun x ↦ -‖x‖ - φ x) x₀ :=
        Or.inr (.of_forall fun x ↦
          (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hmax x hne).le)
      dsimp only
      rw [norm_grad_eq_one_of_localExtr_neg_norm_fin1 hφ hx₀ hextr]
      norm_num
  · rcases eq_or_ne x₀ 0 with rfl | hx₀
    · exfalso
      have hd : HasDerivAt (fun t ↦ φ (toEuclideanFin1 t)) (toEuclideanFin1.symm (∇ φ 0)) 0 := by
        simpa using hasDerivAt_comp_toEuclideanFin1 (hφ.differentiable one_ne_zero 0)
      have hup_all : ∀ t : ℝ, t ≠ 0 → φ (toEuclideanFin1 t) - φ (toEuclideanFin1 0) ≤ -|t| :=
        fun t ht ↦ by
          have hx_ne : toEuclideanFin1 t ≠ 0 := fun h ↦
            ht (toEuclideanFin1.injective (h.trans (map_zero _).symm))
          have h := hmin (toEuclideanFin1 t) hx_ne
          rw [norm_zero, neg_zero, zero_sub, toEuclideanFin1.norm_map, Real.norm_eq_abs] at h
          rw [map_zero]
          linarith
      have hd_le : toEuclideanFin1.symm (∇ φ 0) ≤ -1 := by
        have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (toEuclideanFin1 (0 + t)) -
            φ (toEuclideanFin1 0))) (𝓝[>] 0) (𝓝 (toEuclideanFin1.symm (∇ φ 0))) :=
          (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
            (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
        refine le_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [zero_add]
        have hup := hup_all t ht.ne'
        rw [abs_of_pos ht] at hup
        have hmul := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr ht.le)
        rwa [mul_neg, inv_mul_cancel₀ ht.ne'] at hmul
      have hd_ge : 1 ≤ toEuclideanFin1.symm (∇ φ 0) := by
        have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (toEuclideanFin1 (0 + t)) -
            φ (toEuclideanFin1 0))) (𝓝[<] 0) (𝓝 (toEuclideanFin1.symm (∇ φ 0))) :=
          (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
            (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
        refine ge_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
        rw [zero_add]
        have hup := hup_all t ht.ne
        rw [abs_of_neg ht, neg_neg] at hup
        have hmul := mul_le_mul_of_nonpos_left hup (inv_nonpos.mpr ht.le)
        rwa [inv_mul_cancel₀ ht.ne] at hmul
      linarith
    · have hextr : IsLocalExtr (fun x ↦ -‖x‖ - φ x) x₀ :=
        Or.inl (.of_forall fun x ↦
          (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hmin x hne).le)
      dsimp only
      rw [norm_grad_eq_one_of_localExtr_neg_norm_fin1 hφ hx₀ hextr]
      norm_num

/-- The corner solution $u(x) = -\|x\|$ on `EuclideanSpace ℝ (Fin 1)` is not $C^1$ (confirming that
`isStrictGlobalFirstOrderSolution_neg_norm_fin1` is a genuine $C^0 \setminus C^1$ witness). -/
theorem not_contDiff_neg_norm_fin1 :
    ¬ ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) := by
  intro hcd
  have hd : HasDerivAt (fun t : ℝ ↦ -‖toEuclideanFin1 t‖)
      (toEuclideanFin1.symm (∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0)) 0 := by
    simpa using hasDerivAt_comp_toEuclideanFin1 (hcd.differentiable one_ne_zero 0)
  set d : ℝ := toEuclideanFin1.symm (∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0)
  have hfun : (fun t : ℝ ↦ -‖toEuclideanFin1 t‖) = fun t : ℝ ↦ -|t| := by
    ext t; rw [toEuclideanFin1.norm_map, Real.norm_eq_abs]
  rw [hfun] at hd
  have hpos_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|0 + t| - -|(0 : ℝ)|)) (𝓝[>] 0) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, abs_zero, neg_zero, sub_zero, abs_of_pos ht, mul_neg, inv_mul_cancel₀ ht.ne']
  have hd_pos : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|0 + t| - -|(0 : ℝ)|)) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  have hd_val : d = -1 := tendsto_nhds_unique hd_pos hpos_lim
  have hneg_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|0 + t| - -|(0 : ℝ)|)) (𝓝[<] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [zero_add, abs_zero, neg_zero, sub_zero, abs_of_neg ht, neg_neg, inv_mul_cancel₀ ht.ne]
  have hd_neg : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|0 + t| - -|(0 : ℝ)|)) (𝓝[<] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
  have hd_val2 : d = 1 := tendsto_nhds_unique hd_neg hneg_lim
  linarith

/-- Negative sign-flip witness: on `EuclideanSpace ℝ (Fin 1)`, the convex corner function
$v(x) = +\|x\|$ fails `IsStrictGlobalFirstOrderSupersolution` for
$F(x, s, p) = s + \sqrt{\|p\|^2 + 1} - (-\|x\| + \sqrt{2})$ at `x₀ = 0` (tested against `φ ≡ 0`). -/
theorem not_isStrictGlobalFirstOrderSupersolution_norm_fin1 :
    ¬ IsStrictGlobalFirstOrderSupersolution
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        q.2.1 + √(‖q.2.2‖ ^ 2 + 1) - (-‖q.1‖ + √2))
      (fun x ↦ ‖x‖) := by
  intro h
  rw [isStrictGlobalFirstOrderSupersolution_iff] at h
  have h0 := h.2 (fun _ ↦ 0) 0 contDiff_const fun x hx ↦ by
    simp only [norm_zero, sub_zero]; exact norm_pos_iff.mpr hx
  have hg : ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 = 0 := by simp [gradient]
  rw [hg] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.sqrt_one, neg_zero] at h0
  have hlt : √(2 : ℝ) > 1 := by
    rw [gt_iff_lt, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Even when the right-hand side is adjusted to $+\|x\| + \sqrt{2}$ so that $v(x) = +\|x\|$ solves
$v(x) + \sqrt{\|\nabla v(x)\|^2 + 1} = \|x\| + \sqrt{2}$ classically at every $x \ne 0$,
$v(x) = +\|x\|$ still fails the viscosity supersolution condition at the origin `x₀ = 0`. -/
theorem not_isStrictGlobalFirstOrderSupersolution_norm_rhs_fin1 :
    ¬ IsStrictGlobalFirstOrderSupersolution
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        q.2.1 + √(‖q.2.2‖ ^ 2 + 1) - (‖q.1‖ + √2))
      (fun x ↦ ‖x‖) := by
  intro h
  rw [isStrictGlobalFirstOrderSupersolution_iff] at h
  have h0 := h.2 (fun _ ↦ 0) 0 contDiff_const fun x hx ↦ by
    simp only [norm_zero, sub_zero]; exact norm_pos_iff.mpr hx
  have hg : ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 = 0 := by simp [gradient]
  rw [hg] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.sqrt_one] at h0
  have hlt : √(2 : ℝ) > 1 := by
    rw [gt_iff_lt, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

end CornerWitnesses

end Viscosity
