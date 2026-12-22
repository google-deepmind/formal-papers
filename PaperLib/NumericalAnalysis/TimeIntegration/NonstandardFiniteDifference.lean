module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nonstandard Finite Difference Denominators and Semi-Implicit Gain-Loss Schemes

This module develops the foundational numerical analysis of nonstandard finite difference (NSFD)
denominator functions and semi-implicit gain-loss (production-destruction) time-stepping schemes on
arbitrary index types $\iota$.

## Main declarations

- `NumericalAnalysis.IsNsfdDenominator`, `NumericalAnalysis.isNsfdDenominator_iff`,
  `NumericalAnalysis.IsNsfdDenominator.pos`, `NumericalAnalysis.IsNsfdDenominator.sub_self_isBigO`,
  `NumericalAnalysis.IsNsfdDenominator.isBigO_self`,
  `NumericalAnalysis.IsNsfdDenominator.tendsto_zero`:
  predicate characterizing admissible NSFD denominator functions $\phi(\Delta t) > 0$ with
  $\phi(\Delta t) = \Delta t + O(\Delta t^2)$ as $\Delta t \to 0^+$.
- `NumericalAnalysis.isNsfdDenominator_id`, `NumericalAnalysis.expNsfdDenominator`,
  `NumericalAnalysis.expNsfdDenominator_def`, `NumericalAnalysis.expNsfdDenominator_apply`,
  `NumericalAnalysis.isNsfdDenominator_expNsfdDenominator`:
  the standard identity denominator $\phi(\Delta t) = \Delta t$ and exact exponential denominator
  $\phi_\lambda(\Delta t) = (1 - e^{-\lambda \Delta t}) / \lambda$ for $\lambda > 0$.
- `NumericalAnalysis.nsfdGainLossStep`, `NumericalAnalysis.nsfdGainLossStep_def`,
  `NumericalAnalysis.nsfdGainLossStep_apply`, `NumericalAnalysis.nsfdGainLossStep_eq_iff`,
  `NumericalAnalysis.nsfdGainLossIter`, `NumericalAnalysis.nsfdGainLossIter_zero`,
  `NumericalAnalysis.nsfdGainLossIter_succ`:
  semi-implicit gain-loss NSFD update and its iterated trajectory on $\iota \to \mathbb{R}$.
- `NumericalAnalysis.nsfdGainLossStep_nonneg`, `NumericalAnalysis.nsfdGainLossIter_nonneg`,
  `NumericalAnalysis.nsfdGainLossIter_mem_of_mapsTo`,
  `NumericalAnalysis.isBounded_range_nsfdGainLossIter`:
  unconditional preservation of componentwise nonnegativity and boundedness on positively
  invariant sets for arbitrary step sizes $\Delta t > 0$.
- `NumericalAnalysis.nsfdGainLossStep_oneStepError_isBigO`,
  `NumericalAnalysis.nsfdGainLossStep_oneStepError_isBigO_of_contDiffAt`:
  first-order temporal consistency ($O(\Delta t^2)$ one-step truncation error as $\Delta t \to 0^+$)
  for smooth solutions of gain-loss differential systems.
- `NumericalAnalysis.fluxGain`, `NumericalAnalysis.fluxLossRate`,
  `NumericalAnalysis.sum_fluxGain_sub_fluxLossRate_mul_eq_zero`,
  `NumericalAnalysis.hasDerivAt_sum_of_flux`:
  telescoping total-mass conservation for conservative pairwise flux production-destruction
  systems.

## References

* Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi, *Structure-Preserving Neural ODEs
  via Nonstandard Finite Difference Discretization*, arXiv:2607.10858 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

open Filter Asymptotics
open scoped Topology

/-! ### Nonstandard Finite Difference Denominator Functions -/

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ is an admissible nonstandard finite difference
(NSFD) denominator function if $\phi(\Delta t) > 0$ for all $\Delta t > 0$ and
$\phi(\Delta t) - \Delta t = O(\Delta t^2)$ as $\Delta t \to 0^+$. -/
def IsNsfdDenominator (φ : ℝ → ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → 0 < φ h) ∧
    (fun h : ℝ ↦ φ h - h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)

/-- Definitional unfolding of `IsNsfdDenominator`. -/
theorem isNsfdDenominator_def (φ : ℝ → ℝ) :
    IsNsfdDenominator φ =
      ((∀ h : ℝ, 0 < h → 0 < φ h) ∧
        (fun h : ℝ ↦ φ h - h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) :=
  rfl

/-- Characterization of `IsNsfdDenominator` in terms of positivity on $(0, \infty)$ and
second-order asymptotic agreement with the identity step size as $\Delta t \to 0^+$. -/
@[simp, grind =]
theorem isNsfdDenominator_iff {φ : ℝ → ℝ} :
    IsNsfdDenominator φ ↔
      (∀ h : ℝ, 0 < h → 0 < φ h) ∧
        (fun h : ℝ ↦ φ h - h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
  Iff.rfl

/-- Positivity of an admissible NSFD denominator at any positive step size. -/
theorem IsNsfdDenominator.pos {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) {h : ℝ} (hh : 0 < h) :
    0 < φ h :=
  hφ.1 h hh

/-- Nonnegativity of an admissible NSFD denominator at any positive step size. -/
theorem IsNsfdDenominator.nonneg {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) {h : ℝ} (hh : 0 < h) :
    0 ≤ φ h :=
  (hφ.pos hh).le

/-- Second-order asymptotic bound $\phi(h) - h = O(h^2)$ as $h \to 0^+$. -/
theorem IsNsfdDenominator.sub_self_isBigO {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) :
    (fun h : ℝ ↦ φ h - h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
  hφ.2

/-- First-order asymptotic bound $\phi(h) = O(h)$ as $h \to 0^+$. -/
theorem IsNsfdDenominator.isBigO_self {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) :
    φ =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h) := by
  have h1 : (fun h : ℝ ↦ φ h - h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h) := by
    refine hφ.sub_self_isBigO.trans ?_
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, one_mul, abs_of_pos hh.1]
    have hle : h ≤ 1 := hh.2.le
    nlinarith [hh.1]
  have h2 : (fun h : ℝ ↦ h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h) := isBigO_refl _ _
  have hsum := h1.add h2
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  ring

/-- Right-hand limit $\lim_{h \to 0^+} \phi(h) = 0$ for an admissible NSFD denominator. -/
theorem IsNsfdDenominator.tendsto_zero {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) :
    Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousWithinAt
  exact hφ.isBigO_self.trans_tendsto h0

/-- The identity function $\phi(\Delta t) = \Delta t$ is an admissible NSFD denominator. -/
theorem isNsfdDenominator_id : IsNsfdDenominator id := by
  refine ⟨fun h hh ↦ hh, ?_⟩
  simp only [id_eq, sub_self]
  exact isBigO_zero _ _

/-- The classical exponential NSFD denominator $\phi_\lambda(h) = (1 - e^{-\lambda h}) / \lambda$,
which integrates the linear decay equation $\dot{x} = -\lambda x$ exactly. -/
noncomputable def expNsfdDenominator (lam h : ℝ) : ℝ :=
  (1 - Real.exp (-lam * h)) / lam

/-- Function-level unfolding of `expNsfdDenominator`. -/
theorem expNsfdDenominator_def (lam : ℝ) :
    expNsfdDenominator lam = fun h ↦ (1 - Real.exp (-lam * h)) / lam :=
  rfl

/-- Pointwise evaluation of `expNsfdDenominator`. -/
@[simp, grind =]
theorem expNsfdDenominator_apply (lam h : ℝ) :
    expNsfdDenominator lam h = (1 - Real.exp (-lam * h)) / lam :=
  rfl

/-- For every $\lambda > 0$, the exponential denominator
$\phi_\lambda(h) = (1 - e^{-\lambda h}) / \lambda$ is an admissible NSFD denominator function. -/
theorem isNsfdDenominator_expNsfdDenominator {lam : ℝ} (hlam : 0 < lam) :
    IsNsfdDenominator (expNsfdDenominator lam) := by
  refine ⟨?_, ?_⟩
  · intro h hh
    apply div_pos _ hlam
    have hneg : -lam * h < 0 := by nlinarith
    linarith [Real.exp_lt_one_iff.mpr hneg]
  · have hbound : ∀ h : ℝ, 0 ≤ h →
        |expNsfdDenominator lam h - h| ≤ lam * h ^ 2 := by
      intro h hh
      have hprod : Real.exp (-lam * h) * Real.exp (lam * h) = 1 := by
        rw [← Real.exp_add]
        simp
      have he_pos : 1 + lam * h ≤ Real.exp (lam * h) := by
        linarith [Real.add_one_le_exp (lam * h)]
      have he_neg : 1 - lam * h ≤ Real.exp (-lam * h) := by
        linarith [Real.add_one_le_exp (-lam * h)]
      have hnonpos : expNsfdDenominator lam h - h ≤ 0 := by
        rw [expNsfdDenominator_apply, sub_nonpos, div_le_iff₀ hlam]
        nlinarith
      have hpos1 : 0 < 1 + lam * h := by positivity
      have hinv : Real.exp (-lam * h) ≤ 1 / (1 + lam * h) := by
        rw [le_div_iff₀ hpos1]
        calc
          Real.exp (-lam * h) * (1 + lam * h) ≤ Real.exp (-lam * h) * Real.exp (lam * h) :=
            mul_le_mul_of_nonneg_left he_pos (Real.exp_pos _).le
          _ = 1 := hprod
      have hlower : -(lam * h ^ 2) ≤ expNsfdDenominator lam h - h := by
        rw [expNsfdDenominator_apply, le_sub_iff_add_le, le_div_iff₀ hlam]
        have hstep1 : 1 - 1 / (1 + lam * h) ≤ 1 - Real.exp (-lam * h) := by linarith
        have hstep2 : (1 - 1 / (1 + lam * h)) * (1 + lam * h) = lam * h := by
          field_simp [hpos1.ne']
          ring
        have hstep3 : (-(lam * h ^ 2) + h) * lam * (1 + lam * h) ≤ lam * h := by
          have : (-(lam * h ^ 2) + h) * lam * (1 + lam * h) =
              lam * h - lam ^ 3 * h ^ 3 := by ring
          rw [this]
          have : 0 ≤ lam ^ 3 * h ^ 3 := by positivity
          linarith
        nlinarith
      rw [abs_of_nonpos hnonpos]
      linarith
    rw [isBigO_iff]
    refine ⟨lam, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    exact hbound h hh.le

/-! ### Semi-Implicit Gain-Loss NSFD Update and Iteration -/

/-- Explicit closed-form semi-implicit nonstandard finite difference update for a gain-loss
system $\dot{x}_i = G_i(x, t) - L_i(x, t) x_i$:
$$x_i^{\mathrm{new}} = \frac{x_i + \phi(\Delta t)\, G_i(x, t)}{1 + \phi(\Delta t)\, L_i(x, t)}.$$ -/
noncomputable def nsfdGainLossStep {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ) (φ : ℝ → ℝ)
    (dt t : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (x i + φ dt * G x t i) / (1 + φ dt * L x t i)

/-- Function-level unfolding of `nsfdGainLossStep`. -/
theorem nsfdGainLossStep_def {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ) (φ : ℝ → ℝ)
    (dt t : ℝ) (x : ι → ℝ) :
    nsfdGainLossStep G L φ dt t x =
      fun i ↦ (x i + φ dt * G x t i) / (1 + φ dt * L x t i) :=
  rfl

/-- Pointwise evaluation of `nsfdGainLossStep`. -/
@[simp, grind =]
theorem nsfdGainLossStep_apply {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ) (φ : ℝ → ℝ)
    (dt t : ℝ) (x : ι → ℝ) (i : ι) :
    nsfdGainLossStep G L φ dt t x i = (x i + φ dt * G x t i) / (1 + φ dt * L x t i) :=
  rfl

/-- Equivalence between the closed-form explicit NSFD update `nsfdGainLossStep` and the
semi-implicit difference equation $(y_i - x_i) / \phi(\Delta t) = G_i(x, t) - L_i(x, t) y_i$
whenever $\phi(\Delta t) \neq 0$ and $1 + \phi(\Delta t) L_i(x, t) \neq 0$. -/
theorem nsfdGainLossStep_eq_iff {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ) (φ : ℝ → ℝ)
    {dt t : ℝ} (hφ : φ dt ≠ 0) (x : ι → ℝ) (i : ι)
    (hden : 1 + φ dt * L x t i ≠ 0) (y : ℝ) :
    y = nsfdGainLossStep G L φ dt t x i ↔
      (y - x i) / φ dt = G x t i - L x t i * y := by
  rw [nsfdGainLossStep_apply, eq_div_iff hden, div_eq_iff hφ]
  constructor <;> intro h <;> linear_combination h

/-- Iterated NSFD trajectory $x^n$ generated from $x^0 = x_0$ on the uniform time grid
$t_n = n \Delta t$. -/
noncomputable def nsfdGainLossIter {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ) (φ : ℝ → ℝ)
    (dt : ℝ) (x₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x₀
  | n + 1 => nsfdGainLossStep G L φ dt ((n : ℝ) * dt) (nsfdGainLossIter G L φ dt x₀ n)

/-- Initial condition $x^0 = x_0$ for `nsfdGainLossIter`. -/
@[simp, grind =]
theorem nsfdGainLossIter_zero {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ) (φ : ℝ → ℝ)
    (dt : ℝ) (x₀ : ι → ℝ) :
    nsfdGainLossIter G L φ dt x₀ 0 = x₀ :=
  rfl

/-- Step recurrence $x^{n+1} = \mathrm{nsfdGainLossStep}(x^n, n \Delta t)$ for
`nsfdGainLossIter`. -/
@[simp, grind =]
theorem nsfdGainLossIter_succ {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ) (φ : ℝ → ℝ)
    (dt : ℝ) (x₀ : ι → ℝ) (n : ℕ) :
    nsfdGainLossIter G L φ dt x₀ (n + 1) =
      nsfdGainLossStep G L φ dt ((n : ℝ) * dt) (nsfdGainLossIter G L φ dt x₀ n) :=
  rfl

/-! ### Unconditional Positivity and Boundedness -/

/-- A single step of `nsfdGainLossStep` preserves componentwise nonnegativity whenever
$\phi(\Delta t) \ge 0$ and $G, L \ge 0$. -/
theorem nsfdGainLossStep_nonneg {ι : Type*} {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ}
    {dt t : ℝ} (hφ : 0 ≤ φ dt) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hG : ∀ i, 0 ≤ G x t i) (hL : ∀ i, 0 ≤ L x t i) (i : ι) :
    0 ≤ nsfdGainLossStep G L φ dt t x i := by
  rw [nsfdGainLossStep_apply]
  apply div_nonneg
  · exact add_nonneg (hx i) (mul_nonneg hφ (hG i))
  · linarith [mul_nonneg hφ (hL i)]

/-- Unconditional preservation of componentwise nonnegativity along the full iterated NSFD
sequence for arbitrary non-negative step denominators $\phi(\Delta t) \ge 0$. -/
theorem nsfdGainLossIter_nonneg {ι : Type*} {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ}
    {dt : ℝ} (hφ : 0 ≤ φ dt)
    (hGL : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ t i, 0 ≤ G x t i ∧ 0 ≤ L x t i)
    {x₀ : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (n : ℕ) :
    ∀ i : ι, 0 ≤ nsfdGainLossIter G L φ dt x₀ n i := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    intro i
    rw [nsfdGainLossIter_succ]
    exact nsfdGainLossStep_nonneg hφ ih
      (fun j ↦ (hGL _ ih ((n : ℝ) * dt) j).1)
      (fun j ↦ (hGL _ ih ((n : ℝ) * dt) j).2) i

/-- Positive invariance of any subset $\Omega \subseteq \iota \to \mathbb{R}$ mapped into itself
by the NSFD step operator at all grid times $t_n = n \Delta t$. -/
theorem nsfdGainLossIter_mem_of_mapsTo {ι : Type*} {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ}
    {dt : ℝ} {Ω : Set (ι → ℝ)}
    (hinv : ∀ n : ℕ, Set.MapsTo (nsfdGainLossStep G L φ dt ((n : ℝ) * dt)) Ω Ω)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    nsfdGainLossIter G L φ dt x₀ n ∈ Ω := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [nsfdGainLossIter_succ]
    exact hinv n ih

/-- If the NSFD iteration remains inside a bornologically bounded invariant set $\Omega$, then the
entire numerical trajectory $\{x^n : n \in \mathbb{N}\}$ is bounded. -/
theorem isBounded_range_nsfdGainLossIter {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ}
    {dt : ℝ} {Ω : Set (ι → ℝ)} (hbdd : Bornology.IsBounded Ω)
    (hinv : ∀ n : ℕ, Set.MapsTo (nsfdGainLossStep G L φ dt ((n : ℝ) * dt)) Ω Ω)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ Ω) :
    Bornology.IsBounded (Set.range (nsfdGainLossIter G L φ dt x₀)) := by
  refine hbdd.subset ?_
  rintro _ ⟨n, rfl⟩
  exact nsfdGainLossIter_mem_of_mapsTo hinv hx₀ n

/-! ### First-Order Temporal Consistency -/

/-- One-step local truncation error estimate for `nsfdGainLossStep`: if $x_i$ satisfies the
gain-loss differential equation at $t$ with second-order Taylor remainder
$x_i(t + h) - x_i(t) - h \dot{x}_i(t) = O(h^2)$ as $h \to 0^+$, $L_i(x(t), t) \ge 0$, and $\phi$ is
an admissible NSFD denominator, then $x_i(t + h) - \mathrm{nsfdGainLossStep}(x(t), t, h)_i = O(h^2)$
as $h \to 0^+$. -/
theorem nsfdGainLossStep_oneStepError_isBigO {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ)
    {x : ℝ → ι → ℝ} {t : ℝ} {i : ι}
    (hL : 0 ≤ L (x t) t i)
    (htaylor : (fun h : ℝ ↦ x (t + h) i - x t i -
        h * (G (x t) t i - L (x t) t i * x t i)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ x (t + h) i - nsfdGainLossStep G L φ h t (x t) i) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
  set g₀ := G (x t) t i
  set l₀ := L (x t) t i
  set rhs := g₀ - l₀ * x t i
  have hstep_diff :
      (fun h : ℝ ↦ nsfdGainLossStep G L φ h t (x t) i - x t i - h * rhs) =O[𝓝[>] (0 : ℝ)]
        (fun h : ℝ ↦ h ^ 2) := by
    have hnum1 : (fun h : ℝ ↦ (φ h - h) * rhs) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
      hφ.sub_self_isBigO.mul (isBigO_const_const rhs (by norm_num : (1 : ℝ) ≠ 0) _)
        |>.congr' EventuallyEq.rfl (by filter_upwards with h; ring)
    have hnum2 : (fun h : ℝ ↦ -(h * φ h * l₀ * rhs)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
      have hprod : (fun h : ℝ ↦ h * φ h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
        simpa [sq] using (isBigO_refl (fun h : ℝ ↦ h) _).mul hφ.isBigO_self
      have hconst : (fun _ : ℝ ↦ l₀ * rhs) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_const_const (l₀ * rhs) (by norm_num) _
      have hprod' := hprod.mul hconst
      refine hprod'.neg_left.congr' ?_ ?_
      · filter_upwards with h; ring
      · filter_upwards with h; ring
    have hnum : (fun h : ℝ ↦ (φ h - h) * rhs + -(h * φ h * l₀ * rhs)) =O[𝓝[>] (0 : ℝ)]
        (fun h : ℝ ↦ h ^ 2) := hnum1.add hnum2
    rw [isBigO_iff] at hnum ⊢
    obtain ⟨C, hC⟩ := hnum
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with h hh (hhpos : 0 < h)
    have hden_ge : 1 ≤ 1 + φ h * l₀ := by
      linarith [mul_nonneg (hφ.nonneg hhpos) hL]
    have hden_pos : 0 < 1 + φ h * l₀ := by linarith
    have hden_ne : 1 + φ h * L (x t) t i ≠ 0 := hden_pos.ne'
    have halg : nsfdGainLossStep G L φ h t (x t) i - x t i - h * rhs =
        ((φ h - h) * rhs + -(h * φ h * l₀ * rhs)) / (1 + φ h * l₀) := by
      rw [nsfdGainLossStep_apply]
      dsimp [rhs, g₀, l₀]
      field_simp [hden_ne]
      ring
    rw [halg, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc
      |(φ h - h) * rhs + -(h * φ h * l₀ * rhs)| / (1 + φ h * l₀)
          ≤ |(φ h - h) * rhs + -(h * φ h * l₀ * rhs)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge
      _ = ‖(φ h - h) * rhs + -(h * φ h * l₀ * rhs)‖ := by rw [div_one, Real.norm_eq_abs]
      _ ≤ C * ‖h ^ 2‖ := hh
  have hcomb := htaylor.sub hstep_diff
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  ring

/-- First-order consistency of `nsfdGainLossStep` when the exact solution component
$s \mapsto x(s)_i$ is twice continuously differentiable at $t$ (`ContDiffAt ℝ 2`) and solves the
gain-loss equation at $t$. -/
theorem nsfdGainLossStep_oneStepError_isBigO_of_contDiffAt {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ)
    {x : ℝ → ι → ℝ} {t : ℝ} {i : ι}
    (hc2 : ContDiffAt ℝ 2 (fun s ↦ x s i) t)
    (hode : HasDerivAt (fun s ↦ x s i) (G (x t) t i - L (x t) t i * x t i) t)
    (hL : 0 ≤ L (x t) t i) :
    (fun h : ℝ ↦ x (t + h) i - nsfdGainLossStep G L φ h t (x t) i) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
  refine nsfdGainLossStep_oneStepError_isBigO hφ hL ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hc2.eventually (by decide))
  set b := t + δ / 2 with hb
  have htb : t < b := by linarith
  have hIcc_c2 : ContDiffOn ℝ 2 (fun s ↦ x s i) (Set.Icc t b) := by
    intro s hs
    have hs_ball : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    exact (hδ_sub hs_ball).contDiffWithinAt
  have hrem : (fun s : ℝ ↦
      (fun τ ↦ x τ i) s - taylorWithinEval (fun τ ↦ x τ i) 2 (Set.Icc t b) t s) =O[𝓝[Set.Icc t b] t]
      (fun s : ℝ ↦ (s - t) ^ 2) :=
    (taylor_isLittleO (convex_Icc t b) (Set.left_mem_Icc.mpr htb.le) hIcc_c2).isBigO
  have hmap : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc t b] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousWithinAt (fun h : ℝ ↦ t + h) (Set.Ioi 0) 0 :=
        (continuous_const.add continuous_id).continuousWithinAt
      rw [ContinuousWithinAt, add_zero] at hcont
      exact hcont
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ_pos)] with h hh
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hrem_h : (fun h : ℝ ↦
      x (t + h) i - taylorWithinEval (fun τ ↦ x τ i) 2 (Set.Icc t b) t (t + h)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) :=
    (hrem.comp_tendsto hmap).congr' EventuallyEq.rfl (by filter_upwards with h; simp)
  have hderivWithin : derivWithin (fun τ ↦ x τ i) (Set.Icc t b) t =
      G (x t) t i - L (x t) t i * x t i := by
    rw [hode.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc htb t (Set.left_mem_Icc.mpr htb.le))]
  let c₂ := ((2 : ℝ) * 1)⁻¹ * iteratedDerivWithin 2 (fun τ ↦ x τ i) (Set.Icc t b) t
  have hquad : (fun h : ℝ ↦ c₂ * h ^ 2) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa using (isBigO_const_const c₂ (by norm_num : (1 : ℝ) ≠ 0) (𝓝[>] (0 : ℝ))).mul
      (isBigO_refl (fun h : ℝ ↦ h ^ 2) _)
  have hsum := hrem_h.add hquad
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
    pow_one, iteratedDerivWithin_one, smul_eq_mul, add_sub_cancel_left]
  rw [hderivWithin]
  dsimp [c₂]
  ring

/-! ### Conservative Pairwise Flux Systems -/

/-- Total incoming flux $G_i(x, t) = \sum_{j \neq i} \Phi_{ji}(x, t)$ into compartment $i$
from a pairwise transfer rate tensor $\Phi_{ji}(x, t)$. -/
def fluxGain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, Φ x t j i

/-- Unfolding of `fluxGain`. -/
theorem fluxGain_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    fluxGain Φ x t i = ∑ j ∈ Finset.univ.erase i, Φ x t j i :=
  rfl

/-- Per-capita outgoing flux loss rate $L_i(x, t) = (\sum_{j \neq i} \Phi_{ij}(x, t)) / x_i$
from compartment $i$. -/
noncomputable def fluxLossRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, Φ x t i j) / x i

/-- Unfolding of `fluxLossRate`. -/
theorem fluxLossRate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    fluxLossRate Φ x t i = (∑ j ∈ Finset.univ.erase i, Φ x t i j) / x i :=
  rfl

/-- Telescoping conservation identity for pairwise flux production-destruction systems:
whenever every compartment with $x_i = 0$ has zero total outgoing flux,
$\sum_i (G_i(x, t) - L_i(x, t) x_i) = 0$. -/
theorem sum_fluxGain_sub_fluxLossRate_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ι → ℝ) (t : ℝ)
    (hzero : ∀ i : ι, x i = 0 → ∑ j ∈ Finset.univ.erase i, Φ x t i j = 0) :
    ∑ i : ι, (fluxGain Φ x t i - fluxLossRate Φ x t i * x i) = 0 := by
  have hterm : ∀ i : ι, fluxGain Φ x t i - fluxLossRate Φ x t i * x i =
      ∑ j ∈ Finset.univ.erase i, Φ x t j i - ∑ j ∈ Finset.univ.erase i, Φ x t i j := by
    intro i
    rw [fluxGain_def, fluxLossRate_def]
    by_cases hxi : x i = 0
    · rw [hxi, mul_zero, sub_zero, hzero i hxi, sub_zero]
    · rw [div_mul_cancel₀ _ hxi]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hswap : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Φ x t j i =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Φ x t i j := by
    have hlhs : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Φ x t j i =
        ∑ i : ι, ∑ j : ι, if j = i then 0 else Φ x t j i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else Φ x t j i)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
    have hrhs : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Φ x t i j =
        ∑ i : ι, ∑ j : ι, if j = i then 0 else Φ x t i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else Φ x t i j)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  linarith

/-- Any trajectory solving the pairwise flux production-destruction ODE system at time $t$
has zero time derivative of total mass $\sum_i x_i(t)$. -/
theorem hasDerivAt_sum_of_flux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ℝ → ι → ℝ) (t : ℝ)
    (hzero : ∀ i : ι, x t i = 0 → ∑ j ∈ Finset.univ.erase i, Φ (x t) t i j = 0)
    (hode : ∀ i : ι, HasDerivAt (fun s ↦ x s i)
      (fluxGain Φ (x t) t i - fluxLossRate Φ (x t) t i * x t i) t) :
    HasDerivAt (fun s ↦ ∑ i : ι, x s i) 0 t := by
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hode i
  rwa [sum_fluxGain_sub_fluxLossRate_mul_eq_zero Φ (x t) t hzero] at hsum

end NumericalAnalysis
