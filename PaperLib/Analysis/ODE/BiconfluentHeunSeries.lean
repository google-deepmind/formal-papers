module

public import PaperLib.Analysis.QDifference.HeunODE
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Ronveaux Biconfluent Heun Equation, Frobenius Series, and Polynomial Truncation

Canonical Frobenius power-series theory for the Ronveaux biconfluent Heun ODE
$$x y''(x) + (1 + \alpha - \beta x - 2 x^2) y'(x) +
\left((\gamma - \alpha - 2) x - \frac{\delta + (1 + \alpha)\beta}{2}\right) y(x) = 0$$
over general fields, normed fields, and `[RCLike 𝕜]`.

## References

* Edilberto O. Silva, *Ground state of a bosonic massive charged particle in the presence of
  external fields in a G\"odel-type spacetime*, arXiv:1807.02838 (2018) (source licensed under
  CC0 1.0).
-/

public section

open Filter Set
open scoped Topology

namespace ODE

/-! ### Section 1: Ronveaux Biconfluent Heun ODE, Bridge, and Power Gauge -/

section GeneralField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Solution predicate for the canonical Ronveaux biconfluent Heun differential equation
$x y''(x) + (1 + \alpha - \beta x - 2 x^2) y'(x) +
\bigl((\gamma - \alpha - 2) x - (\delta + (1 + \alpha)\beta)/2\bigr) y(x) = 0$. -/
def IsRonveauxBiconfluentHeunODESolOn (α β γ δ : 𝕜) (y : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  IsSecondOrderLinearODESolOn (fun x ↦ x) (fun x ↦ 1 + α - β * x - 2 * x ^ 2)
    (fun x ↦ (γ - α - 2) * x - (δ + (1 + α) * β) / 2) y S

/-- Definitional unfolding of `ODE.IsRonveauxBiconfluentHeunODESolOn`. -/
theorem isRonveauxBiconfluentHeunODESolOn_def (α β γ δ : 𝕜) (y : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ y S =
      IsSecondOrderLinearODESolOn (fun x ↦ x) (fun x ↦ 1 + α - β * x - 2 * x ^ 2)
        (fun x ↦ (γ - α - 2) * x - (δ + (1 + α) * β) / 2) y S := by rfl

/-- Pointwise characterization of `ODE.IsRonveauxBiconfluentHeunODESolOn`. -/
@[simp, grind =]
theorem isRonveauxBiconfluentHeunODESolOn_iff (α β γ δ : 𝕜) (y : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ y S ↔
      ∀ x ∈ S, DifferentiableAt 𝕜 y x ∧ DifferentiableAt 𝕜 (deriv y) x ∧
        x * deriv (deriv y) x + (1 + α - β * x - 2 * x ^ 2) * deriv y x +
          ((γ - α - 2) * x - (δ + (1 + α) * β) / 2) * y x = 0 :=
  isSecondOrderLinearODESolOn_iff _ _ _ y S

/-- Domain monotonicity for `ODE.IsRonveauxBiconfluentHeunODESolOn`. -/
theorem IsRonveauxBiconfluentHeunODESolOn.mono {α β γ δ : 𝕜} {y : 𝕜 → 𝕜} {S T : Set 𝕜}
    (hy : IsRonveauxBiconfluentHeunODESolOn α β γ δ y T) (hST : S ⊆ T) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ y S := IsSecondOrderLinearODESolOn.mono hy hST

/-- Congruence on open sets under local equality of `y`. -/
theorem IsRonveauxBiconfluentHeunODESolOn.congr {α β γ δ : 𝕜} {y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : IsOpen S) (hy : IsRonveauxBiconfluentHeunODESolOn α β γ δ y₁ S)
    (heq : Set.EqOn y₁ y₂ S) : IsRonveauxBiconfluentHeunODESolOn α β γ δ y₂ S :=
  IsSecondOrderLinearODESolOn.congr hS hy heq

/-- The zero function solves the Ronveaux biconfluent Heun ODE. -/
theorem IsRonveauxBiconfluentHeunODESolOn.zero (α β γ δ : 𝕜) (S : Set 𝕜) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ 0 S := IsSecondOrderLinearODESolOn.zero _ _ _ S

/-- Sum of two Ronveaux biconfluent Heun solutions on an open set `S`. -/
theorem IsRonveauxBiconfluentHeunODESolOn.add {α β γ δ : 𝕜} {y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : IsOpen S) (h₁ : IsRonveauxBiconfluentHeunODESolOn α β γ δ y₁ S)
    (h₂ : IsRonveauxBiconfluentHeunODESolOn α β γ δ y₂ S) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (y₁ + y₂) S :=
  IsSecondOrderLinearODESolOn.add hS h₁ h₂

/-- Negation of a Ronveaux biconfluent Heun solution. -/
theorem IsRonveauxBiconfluentHeunODESolOn.neg {α β γ δ : 𝕜} {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (h : IsRonveauxBiconfluentHeunODESolOn α β γ δ y S) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (-y) S := IsSecondOrderLinearODESolOn.neg h

/-- Difference of two Ronveaux biconfluent Heun solutions on an open set `S`. -/
theorem IsRonveauxBiconfluentHeunODESolOn.sub {α β γ δ : 𝕜} {y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : IsOpen S) (h₁ : IsRonveauxBiconfluentHeunODESolOn α β γ δ y₁ S)
    (h₂ : IsRonveauxBiconfluentHeunODESolOn α β γ δ y₂ S) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (y₁ - y₂) S :=
  IsSecondOrderLinearODESolOn.sub hS h₁ h₂

/-- Scalar multiple of a Ronveaux biconfluent Heun solution. -/
theorem IsRonveauxBiconfluentHeunODESolOn.smul {α β γ δ : 𝕜} {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (h : IsRonveauxBiconfluentHeunODESolOn α β γ δ y S) (c : 𝕜) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (c • y) S := IsSecondOrderLinearODESolOn.smul h c

end GeneralField

/-- Scaling bridge between `ODE.IsRonveauxBiconfluentHeunODESolOn` and
`ODE.IsBiconfluentHeunODESolOn` under $z = c x$ for any $c \in \mathbb{C}$ with $c^2 = 2$. -/
theorem isBiconfluentHeunODESolOn_iff_ronveaux_of_sq {α β γ δ c : ℂ} (hc : c ^ 2 = 2)
    {y : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ y (S \ {0}) ↔
      IsBiconfluentHeunODESolOn (-(γ - α - 2) / 2) (1 + α) (β / c)
        (-(δ + (1 + α) * β) / (2 * c)) (fun z ↦ y (z / c)) {z | z / c ∈ S} := by
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0] at hc; norm_num at hc
  constructor
  · intro hy; rw [isRonveauxBiconfluentHeunODESolOn_def] at hy; rw [isBiconfluentHeunODESolOn_def]
    have hsc := isSecondOrderLinearODESolOn_comp_const_mul (hS.sdiff isClosed_singleton)
      (inv_ne_zero hc0) (S := {z : ℂ | z / c ∈ S} \ {0}) (fun z hz ↦
        ⟨by simpa [div_eq_inv_mul] using hz.1,
          mul_ne_zero (inv_ne_zero hc0) (by simpa using hz.2)⟩) hy
    simp_rw [← div_eq_inv_mul] at hsc
    intro z hz; obtain ⟨hd1, hd2, heq⟩ := hsc z hz
    refine ⟨hd1, hd2, ?_⟩; dsimp only at heq ⊢
    rw [show 1 * deriv (deriv fun z ↦ y (z / c)) z +
          (-z - β / c + (1 + α) / z) * deriv (fun z ↦ y (z / c)) z +
          (-(-(γ - α - 2) / 2) + -(δ + (1 + α) * β) / (2 * c) / z) * y (z / c) =
        (c * z)⁻¹ * ((z / c / c⁻¹ ^ 2) * deriv (deriv fun z ↦ y (z / c)) z +
          ((1 + α - β * (z / c) - 2 * (z / c) ^ 2) / c⁻¹) * deriv (fun z ↦ y (z / c)) z +
          ((γ - α - 2) * (z / c) - (δ + (1 + α) * β) / 2) * y (z / c)) from by
      rw [show (2 : ℂ) = c ^ 2 from hc.symm]; field_simp [hc0, show z ≠ 0 by simpa using hz.2]
      ring, heq, mul_zero]
  · intro hg; rw [isBiconfluentHeunODESolOn_def] at hg; rw [isRonveauxBiconfluentHeunODESolOn_def]
    have hsc := isSecondOrderLinearODESolOn_comp_const_mul
      ((hS.preimage (continuous_id.div_const c)).sdiff isClosed_singleton) hc0 (S := S \ {0})
      (fun x hx ↦ ⟨by simpa [mul_div_cancel_left₀ _ hc0] using hx.1,
        mul_ne_zero hc0 (by simpa using hx.2)⟩) hg
    simp_rw [mul_div_cancel_left₀ _ hc0] at hsc
    intro x hx; obtain ⟨hd1, hd2, heq⟩ := hsc x hx
    refine ⟨hd1, hd2, ?_⟩; dsimp only at heq ⊢
    rw [show x * deriv (deriv y) x + (1 + α - β * x - 2 * x ^ 2) * deriv y x +
          ((γ - α - 2) * x - (δ + (1 + α) * β) / 2) * y x =
        (c ^ 2 * x) * ((1 / c ^ 2) * deriv (deriv y) x +
          ((-((c * x)) - β / c + (1 + α) / (c * x)) / c) * deriv y x +
          (-(-(γ - α - 2) / 2) + -(δ + (1 + α) * β) / (2 * c) / (c * x)) * y x) from by
      rw [show (2 : ℂ) = c ^ 2 from hc.symm]; field_simp [hc0, show x ≠ 0 by simpa using hx.2]
      ring, heq, mul_zero]

/-- Canonical coordinate bridge $z = \sqrt{2}\,x$ between
`ODE.IsRonveauxBiconfluentHeunODESolOn` and `ODE.IsBiconfluentHeunODESolOn`. -/
theorem isBiconfluentHeunODESolOn_iff_ronveaux {α β γ δ : ℂ} {y : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ y (S \ {0}) ↔
      IsBiconfluentHeunODESolOn (-(γ - α - 2) / 2) (1 + α) (β / (Real.sqrt 2 : ℂ))
        (-(δ + (1 + α) * β) / (2 * (Real.sqrt 2 : ℂ)))
        (fun z ↦ y (z / (Real.sqrt 2 : ℂ))) {z | z / (Real.sqrt 2 : ℂ) ∈ S} :=
  isBiconfluentHeunODESolOn_iff_ronveaux_of_sq (by norm_cast; exact Real.sq_sqrt (by norm_num)) hS

/-- A solution to the Ronveaux biconfluent Heun ODE on an open set `S` induces a solution to
`ODE.IsBiconfluentHeunODESolOn` under $z = \sqrt{2}\,x$. -/
theorem IsRonveauxBiconfluentHeunODESolOn.to_isBiconfluentHeunODESolOn {α β γ δ : ℂ}
    {y : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hy : IsRonveauxBiconfluentHeunODESolOn α β γ δ y S) :
    IsBiconfluentHeunODESolOn (-(γ - α - 2) / 2) (1 + α) (β / (Real.sqrt 2 : ℂ))
      (-(δ + (1 + α) * β) / (2 * (Real.sqrt 2 : ℂ)))
      (fun z ↦ y (z / (Real.sqrt 2 : ℂ))) {z | z / (Real.sqrt 2 : ℂ) ∈ S} :=
  (isBiconfluentHeunODESolOn_iff_ronveaux hS).mp (hy.mono Set.sdiff_subset)

private lemma biconfluentHeun_pow_gauge_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (pow : 𝕜 → 𝕜 → 𝕜) {α β γ δ : 𝕜} {z : 𝕜 → 𝕜} {S : Set 𝕜} (hS : IsOpen S)
    (hd : ∀ (p : 𝕜) {x : 𝕜}, x ∈ S →
      (∀ᶠ t in 𝓝 x, HasDerivAt (fun t ↦ pow t p) (p * pow t (p - 1)) t) ∧
      x * pow x (p - 1) = pow x p)
    (hinv : ∀ x ∈ S, pow x α * pow x (-α) = 1) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (fun x ↦ pow x (-α) * z x) S ↔
      IsRonveauxBiconfluentHeunODESolOn (-α) β γ δ z S := by
  have hmp : ∀ (α' : 𝕜) (w : 𝕜 → 𝕜), IsRonveauxBiconfluentHeunODESolOn (-α') β γ δ w S →
      IsRonveauxBiconfluentHeunODESolOn α' β γ δ (fun x ↦ pow x (-α') * w x) S := by
    intro α' w hw; rw [isRonveauxBiconfluentHeunODESolOn_iff] at hw ⊢; intro x hx
    obtain ⟨hw1, hw2, hweq⟩ := hw x hx
    obtain ⟨hr1, h1⟩ := hd (-α') hx; obtain ⟨hr2, h2⟩ := hd (-α' - 1) hx
    have hp1 := hr1.self_of_nhds; have hmul := hp1.fun_mul hw1.hasDerivAt
    have hev : (fun t ↦ (-α') * pow t (-α' - 1) * w t + pow t (-α') * deriv w t) =ᶠ[𝓝 x]
        deriv (fun t ↦ pow t (-α') * w t) := by
      filter_upwards [hS.mem_nhds hx, hr1] with t ht hrt
      exact (hrt.fun_mul (hw t ht).1.hasDerivAt).deriv.symm
    have hd2' := ((((hr2.self_of_nhds.const_mul (-α')).fun_mul hw1.hasDerivAt).fun_add
      (hp1.fun_mul hw2.hasDerivAt)).congr_of_eventuallyEq hev.symm).congr_deriv (by ring :
        _ = (-α') * (-α' - 1) * pow x (-α' - 1 - 1) * w x +
          2 * (-α') * pow x (-α' - 1) * deriv w x + pow x (-α') * deriv (deriv w) x)
    refine ⟨hmul.differentiableAt, hd2'.differentiableAt, ?_⟩
    rw [hmul.deriv, hd2'.deriv, show x * ((-α') * (-α' - 1) * pow x (-α' - 1 - 1) * w x +
          2 * (-α') * pow x (-α' - 1) * deriv w x + pow x (-α') * deriv (deriv w) x) +
        (1 + α' - β * x - 2 * x ^ 2) * ((-α') * pow x (-α' - 1) * w x + pow x (-α') * deriv w x) +
        ((γ - α' - 2) * x - (δ + (1 + α') * β) / 2) * (pow x (-α') * w x) =
      pow x (-α') * (x * deriv (deriv w) x + (1 + (-α') - β * x - 2 * x ^ 2) * deriv w x +
        ((γ - (-α') - 2) * x - (δ + (1 + (-α')) * β) / 2) * w x) from by
      rw [← h1, ← h2]; field_simp [(by norm_num : (2 : 𝕜) ≠ 0)]; ring, hweq, mul_zero]
  refine ⟨fun hy ↦ (hmp (-α) _ (by simpa using hy)).congr hS fun x hx ↦ ?_, hmp α z⟩
  rw [neg_neg, ← mul_assoc, hinv x hx, one_mul]

/-- Complex power gauge symmetry for the second Frobenius solution on open subsets of
$\mathbb{C} \setminus (-\infty, 0]$. -/
theorem biconfluentHeun_cpow_gauge_iff {α β γ δ : ℂ} {z : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hSlit : S ⊆ Complex.slitPlane) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (fun x ↦ x ^ (-α) * z x) S ↔
      IsRonveauxBiconfluentHeunODESolOn (-α) β γ δ z S :=
  biconfluentHeun_pow_gauge_iff (· ^ ·) hS
    (fun p _ hx ↦ ⟨Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds (hSlit hx))
        fun _ ht ↦ (Complex.hasStrictDerivAt_cpow_const ht).hasDerivAt, by
      have hx0 := Complex.slitPlane_ne_zero (hSlit hx)
      rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]; field_simp [hx0]⟩)
    fun x hx ↦ by
      have hx0 := Complex.slitPlane_ne_zero (hSlit hx)
      rw [← Complex.cpow_add _ _ hx0, add_neg_cancel, Complex.cpow_zero]

/-- Real power gauge symmetry for the second Frobenius solution on open subsets of
$(0, \infty)$. -/
theorem biconfluentHeun_rpow_gauge_iff {α β γ δ : ℝ} {z : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hPos : S ⊆ Set.Ioi 0) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (fun x ↦ x ^ (-α) * z x) S ↔
      IsRonveauxBiconfluentHeunODESolOn (-α) β γ δ z S :=
  biconfluentHeun_pow_gauge_iff (· ^ ·) hS
    (fun p _ hx ↦ ⟨Filter.Eventually.mono (isOpen_Ioi.mem_nhds (hPos hx)) fun _ ht ↦
        Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'), by
      have hxpos := hPos hx; rw [Real.rpow_sub hxpos, Real.rpow_one]; field_simp [hxpos.ne']⟩)
    fun x hx ↦ by rw [← Real.rpow_add (hPos hx), add_neg_cancel, Real.rpow_zero]

/-! ### Section 2: Three-Term Recurrence and Polynomial Structure in $\delta$ -/

section RecurrenceAndPoly

variable {𝕜 : Type*} [Field 𝕜]

/-- Three-term recurrence coefficients $A_\upsilon(\alpha, \beta, \gamma, \delta)$ for the
Ronveaux biconfluent Heun Frobenius series around $x = 0$. -/
def biconfluentHeunCoeff (α β γ δ : 𝕜) : ℕ → 𝕜
  | 0 => 1
  | 1 => (δ + β * (1 + α)) / 2
  | υ + 2 =>
      ((υ + 1 : 𝕜) * β + (δ + β * (1 + α)) / 2) * biconfluentHeunCoeff α β γ δ (υ + 1) -
        (υ + 1 : 𝕜) * ((υ + 1 : 𝕜) + α) * (γ - 2 - α - 2 * (υ : 𝕜)) *
          biconfluentHeunCoeff α β γ δ υ

/-- Base value $A_0(\alpha, \beta, \gamma, \delta) = 1$. -/
@[simp] theorem biconfluentHeunCoeff_zero (α β γ δ : 𝕜) :
    biconfluentHeunCoeff α β γ δ 0 = 1 := by rfl

/-- Base value $A_1(\alpha, \beta, \gamma, \delta) = (\delta + \beta(1 + \alpha))/2$. -/
@[simp] theorem biconfluentHeunCoeff_one (α β γ δ : 𝕜) :
    biconfluentHeunCoeff α β γ δ 1 = (δ + β * (1 + α)) / 2 := by rfl

/-- Three-term recurrence step for `ODE.biconfluentHeunCoeff`. -/
@[simp] theorem biconfluentHeunCoeff_succ_succ (α β γ δ : 𝕜) (υ : ℕ) :
    biconfluentHeunCoeff α β γ δ (υ + 2) =
      ((υ + 1 : 𝕜) * β + (δ + β * (1 + α)) / 2) * biconfluentHeunCoeff α β γ δ (υ + 1) -
        (υ + 1 : 𝕜) * ((υ + 1 : 𝕜) + α) * (γ - 2 - α - 2 * (υ : 𝕜)) *
          biconfluentHeunCoeff α β γ δ υ := by rfl

/-- Polynomial $P_\upsilon(\delta) \in \mathbb{K}[X]$ giving the dependence of
$A_\upsilon(\alpha, \beta, \gamma, \delta)$ on $\delta$. -/
noncomputable def biconfluentHeunCoeffPoly (α β γ : 𝕜) : ℕ → Polynomial 𝕜
  | 0 => 1
  | 1 => Polynomial.C (2⁻¹ : 𝕜) * Polynomial.X + Polynomial.C (β * (1 + α) / 2)
  | υ + 2 =>
      (Polynomial.C (2⁻¹ : 𝕜) * Polynomial.X +
          Polynomial.C ((υ + 1 : 𝕜) * β + β * (1 + α) / 2)) *
          biconfluentHeunCoeffPoly α β γ (υ + 1) -
        Polynomial.C ((υ + 1 : 𝕜) * ((υ + 1 : 𝕜) + α) * (γ - 2 - α - 2 * (υ : 𝕜))) *
          biconfluentHeunCoeffPoly α β γ υ

/-- Base polynomial $P_0(\delta) = 1$. -/
@[simp] theorem biconfluentHeunCoeffPoly_zero (α β γ : 𝕜) :
    biconfluentHeunCoeffPoly α β γ 0 = 1 := by rfl

/-- Base polynomial $P_1(\delta) = \frac{1}{2}\delta + \frac{1}{2}\beta(1 + \alpha)$. -/
@[simp] theorem biconfluentHeunCoeffPoly_one (α β γ : 𝕜) :
    biconfluentHeunCoeffPoly α β γ 1 =
      Polynomial.C (2⁻¹ : 𝕜) * Polynomial.X + Polynomial.C (β * (1 + α) / 2) := by rfl

/-- Recurrence step for `ODE.biconfluentHeunCoeffPoly`. -/
@[simp] theorem biconfluentHeunCoeffPoly_succ_succ (α β γ : 𝕜) (υ : ℕ) :
    biconfluentHeunCoeffPoly α β γ (υ + 2) =
      (Polynomial.C (2⁻¹ : 𝕜) * Polynomial.X +
          Polynomial.C ((υ + 1 : 𝕜) * β + β * (1 + α) / 2)) *
          biconfluentHeunCoeffPoly α β γ (υ + 1) -
        Polynomial.C ((υ + 1 : 𝕜) * ((υ + 1 : 𝕜) + α) * (γ - 2 - α - 2 * (υ : 𝕜))) *
          biconfluentHeunCoeffPoly α β γ υ := by rfl

/-- Evaluation of `ODE.biconfluentHeunCoeffPoly` at $\delta$ equals `ODE.biconfluentHeunCoeff`. -/
@[simp] theorem biconfluentHeunCoeffPoly_eval (α β γ δ : 𝕜) (υ : ℕ) :
    (biconfluentHeunCoeffPoly α β γ υ).eval δ = biconfluentHeunCoeff α β γ δ υ := by
  refine Nat.twoStepInduction ?_ ?_ (fun k hk1 hk2 ↦ ?_) υ
  · simp
  · simp only [biconfluentHeunCoeffPoly_one, biconfluentHeunCoeff_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
  · simp only [biconfluentHeunCoeffPoly_succ_succ, biconfluentHeunCoeff_succ_succ,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, hk1, hk2]; ring

private lemma natDegree_and_leadingCoeff_linear {a b : 𝕜} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 ∧
      (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff = a := by
  have hdeg : (Polynomial.C b).degree < (Polynomial.C a * Polynomial.X).degree := by
    rw [Polynomial.degree_C_mul_X ha]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr zero_lt_one)
  exact ⟨by rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ ha],
    by rw [Polynomial.leadingCoeff_add_of_degree_lt' hdeg, Polynomial.leadingCoeff_C_mul_X]⟩

private lemma natDegree_and_leadingCoeff_biconfluentHeunCoeffPoly [CharZero 𝕜]
    (α β γ : 𝕜) (υ : ℕ) :
    (biconfluentHeunCoeffPoly α β γ υ).natDegree = υ ∧
      (biconfluentHeunCoeffPoly α β γ υ).leadingCoeff = (2⁻¹ : 𝕜) ^ υ := by
  have hhalf : (2⁻¹ : 𝕜) ≠ 0 := inv_ne_zero (by norm_num)
  refine Nat.twoStepInduction ?_ ?_ (fun k hk0 hk1 ↦ ?_) υ
  · simp
  · rw [biconfluentHeunCoeffPoly_one, pow_one]; exact natDegree_and_leadingCoeff_linear hhalf
  · set L := Polynomial.C (2⁻¹ : 𝕜) * Polynomial.X +
      Polynomial.C ((k + 1 : 𝕜) * β + β * (1 + α) / 2)
    obtain ⟨hLdeg, hLlc⟩ := natDegree_and_leadingCoeff_linear
      (a := (2⁻¹ : 𝕜)) (b := (k + 1 : 𝕜) * β + β * (1 + α) / 2) hhalf
    have hnz : L.leadingCoeff * (biconfluentHeunCoeffPoly α β γ (k + 1)).leadingCoeff ≠ 0 := by
      rw [hLlc, hk1.2, ← pow_succ']; exact pow_ne_zero _ hhalf
    have hQdeg : (L * biconfluentHeunCoeffPoly α β γ (k + 1)).natDegree = k + 2 := by
      rw [Polynomial.natDegree_mul' hnz, hLdeg, hk1.1]; ring
    have hRdeg : (Polynomial.C ((k + 1 : 𝕜) * ((k + 1 : 𝕜) + α) *
        (γ - 2 - α - 2 * (k : 𝕜))) * biconfluentHeunCoeffPoly α β γ k).natDegree <
        (L * biconfluentHeunCoeffPoly α β γ (k + 1)).natDegree :=
      hQdeg ▸ lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by rw [hk0.1]; omega)
    rw [biconfluentHeunCoeffPoly_succ_succ]
    refine ⟨(Polynomial.natDegree_sub_eq_left_of_natDegree_lt hRdeg).trans hQdeg,
      (Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hRdeg)).trans ?_⟩
    rw [Polynomial.leadingCoeff_mul' hnz, hLlc, hk1.2, ← pow_succ']

/-- Over any field of characteristic zero, `ODE.biconfluentHeunCoeffPoly` has degree
$\upsilon$. -/
theorem natDegree_biconfluentHeunCoeffPoly [CharZero 𝕜] (α β γ : 𝕜) (υ : ℕ) :
    (biconfluentHeunCoeffPoly α β γ υ).natDegree = υ :=
  (natDegree_and_leadingCoeff_biconfluentHeunCoeffPoly α β γ υ).1

/-- Over any field of characteristic zero, `ODE.biconfluentHeunCoeffPoly` has leading
coefficient $2^{-\upsilon}$. -/
theorem leadingCoeff_biconfluentHeunCoeffPoly [CharZero 𝕜] (α β γ : 𝕜) (υ : ℕ) :
    (biconfluentHeunCoeffPoly α β γ υ).leadingCoeff = (2⁻¹ : 𝕜) ^ υ :=
  (natDegree_and_leadingCoeff_biconfluentHeunCoeffPoly α β γ υ).2

end RecurrenceAndPoly

/-! ### Section 3: Frobenius Series, Convergence, Derivatives, and ODE Solution -/

section Definitions

variable {𝕜 : Type*} [Field 𝕜]

/-- Normalized $\upsilon$-th Taylor coefficient
$d_\upsilon = A_\upsilon / \bigl((1 + \alpha)_\upsilon \, \upsilon!\bigr)$. -/
noncomputable def biconfluentHeunNormCoeff (α β γ δ : 𝕜) (υ : ℕ) : 𝕜 :=
  biconfluentHeunCoeff α β γ δ υ / ((ascPochhammer 𝕜 υ).eval (1 + α) * (υ.factorial : 𝕜))

/-- Definitional unfolding of `ODE.biconfluentHeunNormCoeff`. -/
theorem biconfluentHeunNormCoeff_def (α β γ δ : 𝕜) (υ : ℕ) :
    biconfluentHeunNormCoeff α β γ δ υ = biconfluentHeunCoeff α β γ δ υ /
      ((ascPochhammer 𝕜 υ).eval (1 + α) * (υ.factorial : 𝕜)) := by rfl

/-- Base normalized coefficient $d_0 = 1$. -/
@[simp] theorem biconfluentHeunNormCoeff_zero (α β γ δ : 𝕜) :
    biconfluentHeunNormCoeff α β γ δ 0 = 1 := by simp [biconfluentHeunNormCoeff_def]

/-- First normalized coefficient $d_1 = (\delta + \beta(1 + \alpha)) / (2 (1 + \alpha))$. -/
@[simp] theorem biconfluentHeunNormCoeff_one (α β γ δ : 𝕜) :
    biconfluentHeunNormCoeff α β γ δ 1 = ((δ + β * (1 + α)) / 2) / (1 + α) := by
  simp [biconfluentHeunNormCoeff_def]

/-- The $\upsilon$-th summand of the Ronveaux biconfluent Heun Frobenius series at $x$. -/
noncomputable def biconfluentHeunTerm (α β γ δ x : 𝕜) (υ : ℕ) : 𝕜 :=
  (biconfluentHeunCoeff α β γ δ υ / ((ascPochhammer 𝕜 υ).eval (1 + α) * (υ.factorial : 𝕜))) *
    x ^ υ

/-- Definitional unfolding of `ODE.biconfluentHeunTerm`. -/
theorem biconfluentHeunTerm_def (α β γ δ x : 𝕜) (υ : ℕ) :
    biconfluentHeunTerm α β γ δ x υ = (biconfluentHeunCoeff α β γ δ υ /
      ((ascPochhammer 𝕜 υ).eval (1 + α) * (υ.factorial : 𝕜))) * x ^ υ := by rfl

/-- Expresses `ODE.biconfluentHeunTerm` via `ODE.biconfluentHeunNormCoeff`. -/
theorem biconfluentHeunTerm_eq_normCoeff_mul_pow (α β γ δ x : 𝕜) (υ : ℕ) :
    biconfluentHeunTerm α β γ δ x υ = biconfluentHeunNormCoeff α β γ δ υ * x ^ υ := by rfl

/-- The zeroth Frobenius term equals $1$. -/
@[simp] theorem biconfluentHeunTerm_zero_index (α β γ δ x : 𝕜) :
    biconfluentHeunTerm α β γ δ x 0 = 1 := by simp [biconfluentHeunTerm_def]

/-- At $x = 0$, only the $\upsilon = 0$ Frobenius term is nonzero. -/
@[simp] theorem biconfluentHeunTerm_at_zero (α β γ δ : 𝕜) (υ : ℕ) :
    biconfluentHeunTerm α β γ δ 0 υ = if υ = 0 then 1 else 0 := by
  cases υ <;> simp [biconfluentHeunTerm_def]

end Definitions

/-- The Ronveaux biconfluent Heun Frobenius series
$\mathrm{HeunB}(\alpha, \beta, \gamma, \delta; x) = \sum_{\upsilon = 0}^\infty
\frac{A_\upsilon(\alpha, \beta, \gamma, \delta)}{(1 + \alpha)_\upsilon \, \upsilon!} x^\upsilon$.
-/
noncomputable def biconfluentHeunSeries {𝕜 : Type*} [NormedField 𝕜]
    (α β γ δ x : 𝕜) : 𝕜 := ∑' υ : ℕ, biconfluentHeunTerm α β γ δ x υ

/-- Definitional unfolding of `ODE.biconfluentHeunSeries`. -/
theorem biconfluentHeunSeries_def {𝕜 : Type*} [NormedField 𝕜]
    (α β γ δ x : 𝕜) :
    biconfluentHeunSeries α β γ δ x = ∑' υ : ℕ, biconfluentHeunTerm α β γ δ x υ := by rfl

/-- Value at $x = 0$: $\mathrm{HeunB}(\alpha, \beta, \gamma, \delta; 0) = 1$. -/
@[simp] theorem biconfluentHeunSeries_zero {𝕜 : Type*} [NormedField 𝕜]
    (α β γ δ : 𝕜) : biconfluentHeunSeries α β γ δ 0 = 1 := by rw [biconfluentHeunSeries_def]; simp

private lemma denom_ne_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (α : 𝕜)
    (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0) (υ : ℕ) :
    (ascPochhammer 𝕜 υ).eval (1 + α) * (υ.factorial : 𝕜) ≠ 0 := by
  refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero υ))
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩; apply hα k; rw [hk]; ring

private lemma denom_succ {𝕜 : Type*} [Field 𝕜] (α : 𝕜) (υ : ℕ) :
    (ascPochhammer 𝕜 (υ + 1)).eval (1 + α) * ((υ + 1).factorial : 𝕜) =
      ((υ + 1 : 𝕜) * ((υ + 1 : 𝕜) + α)) *
        ((ascPochhammer 𝕜 υ).eval (1 + α) * (υ.factorial : 𝕜)) := by
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

/-- Three-term recurrence for the normalized Frobenius coefficients
whenever $\alpha \notin \{-1, -2, -3, \dots\}$. -/
theorem biconfluentHeunNormCoeff_recurrence {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0) (β γ δ : 𝕜) (υ : ℕ) :
    (υ + 2 : 𝕜) * ((υ + 2 : 𝕜) + α) * biconfluentHeunNormCoeff α β γ δ (υ + 2) =
      ((υ + 1 : 𝕜) * β + (δ + β * (1 + α)) / 2) *
          biconfluentHeunNormCoeff α β γ δ (υ + 1) -
        (γ - α - 2 - 2 * (υ : 𝕜)) * biconfluentHeunNormCoeff α β γ δ υ := by
  have hD₀ := denom_ne_zero α hα υ
  have h2α : (υ + 2 : 𝕜) + α ≠ 0 := by convert hα (υ + 1) using 1; push_cast; ring
  have h1α : (υ + 1 : 𝕜) + α ≠ 0 := by convert hα υ using 1; ring
  have h2nz : (υ + 2 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (υ + 1)
  have h1nz : (υ + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero υ
  simp only [biconfluentHeunNormCoeff_def]
  rw [biconfluentHeunCoeff_succ_succ, denom_succ α (υ + 1), denom_succ α υ]
  push_cast; rw [show (υ : 𝕜) + 1 + 1 = (υ : 𝕜) + 2 by ring]
  field_simp [hD₀, h2nz, h2α, h1nz, h1α]; ring

section ConvergenceAndSolution

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_natCast_add_one (n : ℕ) : ‖(n : 𝕜) + 1‖ = (n : ℝ) + 1 := by
  simpa [Nat.cast_add] using RCLike.norm_natCast (K := 𝕜) (n + 1)

private lemma norm_natCast_add_two (n : ℕ) : ‖(n : 𝕜) + 2‖ = (n : ℝ) + 2 := by
  simpa [Nat.cast_add] using RCLike.norm_natCast (K := 𝕜) (n + 2)

/-- Explicit $O(1 / (\upsilon + 1))$ recurrence norm bound on normalized Frobenius
coefficients over $\mathbb{R}$ or $\mathbb{C}$. -/
theorem biconfluentHeunNormCoeff_bound {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0)
    (β γ δ : 𝕜) :
    ∃ C ≥ 0, ∀ υ : ℕ, ‖biconfluentHeunNormCoeff α β γ δ (υ + 2)‖ ≤
      C / (υ + 1 : ℝ) *
        (‖biconfluentHeunNormCoeff α β γ δ (υ + 1)‖ +
          ‖biconfluentHeunNormCoeff α β γ δ υ‖) := by
  set d := biconfluentHeunNormCoeff α β γ δ; set N₀ : ℕ := Nat.ceil (2 * ‖α‖)
  set M : ℝ := max (‖β‖ + ‖(δ + β * (1 + α)) / 2‖) (‖γ - α - 2‖ + 2)
  set B₀ : ℝ := ∑ k ∈ Finset.range N₀, ‖((k + 2 : 𝕜) + α)⁻¹‖
  set C : ℝ := M * max 2 ((N₀ + 1 : ℝ) * B₀)
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C, mul_nonneg hM (le_trans (by positivity) (le_max_left _ _)), fun υ ↦ ?_⟩
  have hden_ne : (υ + 2 : 𝕜) + α ≠ 0 := by convert hα (υ + 1) using 1; push_cast; ring
  have h2_pos : (0 : ℝ) < υ + 2 := by positivity
  have h1_pos : (0 : ℝ) < υ + 1 := by positivity
  have hden_pos : 0 < ‖(υ + 2 : 𝕜) + α‖ := norm_pos_iff.mpr hden_ne
  have hnum1 : ‖(υ + 1 : 𝕜) * β + (δ + β * (1 + α)) / 2‖ ≤ (υ + 1 : ℝ) * M := by
    have h1 : ‖(υ + 1 : 𝕜) * β‖ = (υ + 1 : ℝ) * ‖β‖ := by rw [norm_mul, norm_natCast_add_one]
    have h2 : ‖(δ + β * (1 + α)) / 2‖ ≤ (υ + 1 : ℝ) * ‖(δ + β * (1 + α)) / 2‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    exact (norm_add_le _ _).trans <| (by linarith : _ ≤ (υ + 1 : ℝ) *
      (‖β‖ + ‖(δ + β * (1 + α)) / 2‖)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h1_pos.le)
  have hnum2 : ‖γ - α - 2 - 2 * (υ : 𝕜)‖ ≤ (υ + 1 : ℝ) * M := by
    have h1 : ‖(2 : 𝕜) * (υ : 𝕜)‖ = 2 * (υ : ℝ) := by
      rw [norm_mul, RCLike.norm_natCast (K := 𝕜)]; simp
    have h2 : ‖γ - α - 2‖ ≤ (υ + 1 : ℝ) * ‖γ - α - 2‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    exact (norm_sub_le _ _).trans <| (by linarith : _ ≤ (υ + 1 : ℝ) *
      (‖γ - α - 2‖ + 2)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h1_pos.le)
  have hrhs : (υ + 2 : ℝ) * ‖(υ + 2 : 𝕜) + α‖ * ‖d (υ + 2)‖ ≤
      (υ + 1 : ℝ) * M * (‖d (υ + 1)‖ + ‖d υ‖) := by
    rw [← norm_natCast_add_two (𝕜 := 𝕜) υ, ← norm_mul, ← norm_mul,
      biconfluentHeunNormCoeff_recurrence hα β γ δ υ]
    refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
    calc _ ≤ (υ + 1 : ℝ) * M * ‖d (υ + 1)‖ + (υ + 1 : ℝ) * M * ‖d υ‖ := by gcongr
      _ = (υ + 1 : ℝ) * M * (‖d (υ + 1)‖ + ‖d υ‖) := by ring
  have hdiv : ‖d (υ + 2)‖ ≤
      ((υ + 1 : ℝ) / ((υ + 2 : ℝ) * ‖(υ + 2 : 𝕜) + α‖)) * M * (‖d (υ + 1)‖ + ‖d υ‖) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos h2_pos hden_pos)]; linarith
  have h12 : (υ + 1 : ℝ) / (υ + 2 : ℝ) ≤ 1 := (div_le_one h2_pos).mpr (by linarith)
  have hfactor : (υ + 1 : ℝ) / ((υ + 2 : ℝ) * ‖(υ + 2 : 𝕜) + α‖) ≤
      max 2 ((N₀ + 1 : ℝ) * B₀) / (υ + 1 : ℝ) := by
    rw [show (υ + 1 : ℝ) / ((υ + 2 : ℝ) * ‖(υ + 2 : 𝕜) + α‖) =
      ((υ + 1 : ℝ) / (υ + 2 : ℝ)) * (1 / ‖(υ + 2 : 𝕜) + α‖) by field_simp]
    by_cases hN : N₀ ≤ υ
    · have hceil : 2 * ‖α‖ ≤ (υ : ℝ) := Nat.ceil_le.mp hN
      have htri : (υ + 2 : ℝ) - ‖α‖ ≤ ‖(υ + 2 : 𝕜) + α‖ := by
        simpa [show (υ : 𝕜) + 2 - (-α) = (υ + 2 : 𝕜) + α by ring, norm_neg,
          norm_natCast_add_two] using norm_sub_norm_le ((υ : 𝕜) + 2) (-α)
      calc _ ≤ 1 * (1 / ((υ + 1 : ℝ) / 2)) := by gcongr; linarith
        _ = 2 / (υ + 1 : ℝ) := by field_simp
        _ ≤ max 2 ((N₀ + 1 : ℝ) * B₀) / (υ + 1 : ℝ) := by gcongr; exact le_max_left _ _
    · have hlt : υ < N₀ := Nat.lt_of_not_ge hN
      have hinv : 1 / ‖(υ + 2 : 𝕜) + α‖ ≤ B₀ := by
        rw [one_div, ← norm_inv]
        exact Finset.single_le_sum (fun (k : ℕ) _ ↦ norm_nonneg (((k + 2 : 𝕜) + α)⁻¹))
          (Finset.mem_range.mpr hlt)
      have hN1 : (1 : ℝ) ≤ (N₀ + 1 : ℝ) / (υ + 1 : ℝ) := by
        rw [one_le_div h1_pos]; exact_mod_cast Nat.succ_le_succ hlt.le
      calc _ ≤ ((N₀ + 1 : ℝ) / (υ + 1 : ℝ)) * B₀ :=
            mul_le_mul (h12.trans hN1) hinv (by positivity) (by positivity)
        _ ≤ max 2 ((N₀ + 1 : ℝ) * B₀) / (υ + 1 : ℝ) := by
            rw [div_mul_eq_mul_div]; gcongr; exact le_max_right _ _
  refine hdiv.trans ?_
  rw [show C / (υ + 1 : ℝ) = max 2 ((N₀ + 1 : ℝ) * B₀) / (υ + 1 : ℝ) * M by dsimp [C]; ring]
  gcongr

/-- Geometric majorant on every disk $\|x\| \le R$ ($R > 0$):
$\|d_\upsilon\| R^\upsilon \le K (3/4)^\upsilon$ for all $\upsilon \in \mathbb{N}$. -/
theorem biconfluentHeunNormCoeff_geometric_bound {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0)
    (β γ δ : 𝕜) {R : ℝ} (hR : 0 < R) :
    ∃ K ≥ 0, ∀ υ : ℕ, ‖biconfluentHeunNormCoeff α β γ δ υ‖ * R ^ υ ≤ K * (3 / 4 : ℝ) ^ υ := by
  obtain ⟨C, hC, hbound⟩ := biconfluentHeunNormCoeff_bound hα β γ δ
  set d := biconfluentHeunNormCoeff α β γ δ; set a : ℕ → ℝ := fun υ ↦ ‖d υ‖ * R ^ υ
  set N₁ : ℕ := Nat.ceil (4 * C * max R (R ^ 2))
  set K : ℝ := ∑ k ∈ Finset.range (N₁ + 2), a k / (3 / 4 : ℝ) ^ k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ ↦ div_nonneg (ha_nonneg k) (by positivity)
  refine ⟨K, hK, fun υ ↦ Nat.strong_induction_on υ fun m hm ↦ ?_⟩
  by_cases hm_lt : m < N₁ + 2
  · exact (div_le_iff₀ (by positivity)).mp <|
      Finset.single_le_sum (fun k _ ↦ div_nonneg (ha_nonneg k) (by positivity))
        (Finset.mem_range.mpr hm_lt)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hk_ceil : 4 * C * max R (R ^ 2) ≤ (k + 1 : ℝ) :=
      (Nat.ceil_le.mp (by omega : N₁ ≤ k)).trans (by exact_mod_cast (by omega : k ≤ k + 1))
    have hc1 : C * R / (k + 1 : ℝ) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr <|
      (mul_le_mul_of_nonneg_left (le_max_left R (R ^ 2)) hC).trans (by linarith)
    have hc2 : C * R ^ 2 / (k + 1 : ℝ) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr <|
      (mul_le_mul_of_nonneg_left (le_max_right R (R ^ 2)) hC).trans (by linarith)
    have hstep : a (k + 2) ≤ (1 / 4 : ℝ) * a (k + 1) + (1 / 4 : ℝ) * a k := by
      calc a (k + 2) ≤ (C / (k + 1 : ℝ) * (‖d (k + 1)‖ + ‖d k‖)) * R ^ (k + 2) :=
            mul_le_mul_of_nonneg_right (hbound k) (by positivity)
        _ = (C * R / (k + 1 : ℝ)) * a (k + 1) + (C * R ^ 2 / (k + 1 : ℝ)) * a k := by
            dsimp [a]; ring
        _ ≤ (1 / 4 : ℝ) * a (k + 1) + (1 / 4 : ℝ) * a k := by gcongr
    have hk1 := hm (k + 1) (by omega); have hk0 := hm k (by omega)
    calc a (k + 2) ≤ (1 / 4 : ℝ) * (K * (3 / 4 : ℝ) ^ (k + 1)) +
          (1 / 4 : ℝ) * (K * (3 / 4 : ℝ) ^ k) := hstep.trans (by gcongr)
      _ = K * (3 / 4 : ℝ) ^ k * (7 / 16 : ℝ) := by ring
      _ ≤ K * (3 / 4 : ℝ) ^ k * (9 / 16 : ℝ) := by gcongr; norm_num
      _ = K * (3 / 4 : ℝ) ^ (k + 2) := by ring

private lemma summable_p34 (p : ℕ) : Summable (fun υ : ℕ ↦ (υ : ℝ) ^ p * (3 / 4 : ℝ) ^ υ) := by
  simpa using summable_pow_mul_geometric_of_norm_lt_one p (r := (3 / 4 : ℝ)) (by norm_num)

private lemma summable_majorant_deg1 (K R : ℝ) :
    Summable (fun υ : ℕ ↦ (υ + 1 : ℝ) / R * (K * (3 / 4 : ℝ) ^ (υ + 1))) :=
  (((summable_p34 1).add (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
    (by norm_num))).mul_left (3 * K / (4 * R))).congr fun υ ↦ by simp only [pow_one]; ring

private lemma summable_majorant_deg2 (K R : ℝ) :
    Summable (fun υ : ℕ ↦ (υ + 2 : ℝ) * (υ + 1 : ℝ) / R ^ 2 * (K * (3 / 4 : ℝ) ^ (υ + 2))) :=
  ((((summable_p34 2).add ((summable_p34 1).mul_left 3)).add ((summable_geometric_of_lt_one
    (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)).mul_left
      (9 * K / (16 * R ^ 2))).congr fun υ ↦ by simp only [pow_one]; ring

private lemma norm_deriv_term_le {α : 𝕜} (β γ δ : 𝕜) {R K : ℝ} (hR : 0 < R)
    (hK : ∀ υ : ℕ, ‖biconfluentHeunNormCoeff α β γ δ υ‖ * R ^ υ ≤ K * (3 / 4 : ℝ) ^ υ)
    (υ : ℕ) {y : 𝕜} (hy : ‖y‖ ≤ R) :
    ‖(υ + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (υ + 1) * y ^ υ‖ ≤
      (υ + 1 : ℝ) / R * (K * (3 / 4 : ℝ) ^ (υ + 1)) := by
  rw [norm_mul, norm_mul, norm_pow, norm_natCast_add_one]
  calc (υ + 1 : ℝ) * ‖biconfluentHeunNormCoeff α β γ δ (υ + 1)‖ * ‖y‖ ^ υ
      ≤ (υ + 1 : ℝ) * ‖biconfluentHeunNormCoeff α β γ δ (υ + 1)‖ * R ^ υ := by gcongr
    _ = (υ + 1 : ℝ) / R * (‖biconfluentHeunNormCoeff α β γ δ (υ + 1)‖ * R ^ (υ + 1)) := by
        rw [pow_succ]; field_simp [hR.ne']
    _ ≤ (υ + 1 : ℝ) / R * (K * (3 / 4 : ℝ) ^ (υ + 1)) :=
        mul_le_mul_of_nonneg_left (hK (υ + 1)) (by positivity)

private lemma norm_secondDeriv_term_le {α : 𝕜} (β γ δ : 𝕜) {R K : ℝ} (hR : 0 < R)
    (hK : ∀ υ : ℕ, ‖biconfluentHeunNormCoeff α β γ δ υ‖ * R ^ υ ≤ K * (3 / 4 : ℝ) ^ υ)
    (υ : ℕ) {y : 𝕜} (hy : ‖y‖ ≤ R) :
    ‖(υ + 2 : 𝕜) * (υ + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (υ + 2) * y ^ υ‖ ≤
      (υ + 2 : ℝ) * (υ + 1 : ℝ) / R ^ 2 * (K * (3 / 4 : ℝ) ^ (υ + 2)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_natCast_add_two, norm_natCast_add_one]
  calc (υ + 2 : ℝ) * (υ + 1 : ℝ) * ‖biconfluentHeunNormCoeff α β γ δ (υ + 2)‖ * ‖y‖ ^ υ
      ≤ (υ + 2 : ℝ) * (υ + 1 : ℝ) * ‖biconfluentHeunNormCoeff α β γ δ (υ + 2)‖ * R ^ υ := by
        gcongr
    _ = (υ + 2 : ℝ) * (υ + 1 : ℝ) / R ^ 2 *
          (‖biconfluentHeunNormCoeff α β γ δ (υ + 2)‖ * R ^ (υ + 2)) := by
        rw [pow_succ, pow_succ]; field_simp [hR.ne']; ring
    _ ≤ (υ + 2 : ℝ) * (υ + 1 : ℝ) / R ^ 2 * (K * (3 / 4 : ℝ) ^ (υ + 2)) :=
        mul_le_mul_of_nonneg_left (hK (υ + 2)) (by positivity)

/-- Global absolute summability of the Ronveaux biconfluent Heun Frobenius series on `𝕜`. -/
theorem summable_biconfluentHeunTerm {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0) (β γ δ x : 𝕜) :
    Summable (fun υ : ℕ ↦ biconfluentHeunTerm α β γ δ x υ) := by
  obtain ⟨K, _, hK⟩ :=
    biconfluentHeunNormCoeff_geometric_bound hα β γ δ (by positivity : 0 < ‖x‖ + 1)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ))
    (by norm_num) (by norm_num)).mul_left K) fun υ ↦ ?_
  rw [biconfluentHeunTerm_eq_normCoeff_mul_pow, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_nonneg x]) _) (norm_nonneg _)).trans (hK υ)

/-- Global summability of the termwise first-derivative series of `ODE.biconfluentHeunSeries`. -/
theorem summable_biconfluentHeunTerm_deriv {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0)
    (β γ δ x : 𝕜) :
    Summable (fun υ : ℕ ↦ (υ + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (υ + 1) * x ^ υ) := by
  have hR : (0 : ℝ) < ‖x‖ + 1 := by positivity
  obtain ⟨K, _, hK⟩ := biconfluentHeunNormCoeff_geometric_bound hα β γ δ hR
  exact Summable.of_norm_bounded (summable_majorant_deg1 K (‖x‖ + 1)) fun υ ↦
    norm_deriv_term_le β γ δ hR hK υ (by linarith)

/-- Global summability of the termwise second-derivative series of
`ODE.biconfluentHeunSeries`. -/
theorem summable_biconfluentHeunTerm_secondDeriv {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0)
    (β γ δ x : 𝕜) :
    Summable (fun υ : ℕ ↦
      (υ + 2 : 𝕜) * (υ + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (υ + 2) * x ^ υ) := by
  have hR : (0 : ℝ) < ‖x‖ + 1 := by positivity
  obtain ⟨K, _, hK⟩ := biconfluentHeunNormCoeff_geometric_bound hα β γ δ hR
  exact Summable.of_norm_bounded (summable_majorant_deg2 K (‖x‖ + 1)) fun υ ↦
    norm_secondDeriv_term_le β γ δ hR hK υ (by linarith)

private lemma hasDerivAt_powerSeries_of_bound (c : ℕ → 𝕜) {x : 𝕜} {R : ℝ} (hR : 0 < R)
    (hxR : ‖x‖ < R) {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ (k : ℕ) (y : 𝕜), ‖y‖ ≤ R → ‖(k + 1 : 𝕜) * c (k + 1) * y ^ k‖ ≤ u k) :
    HasDerivAt (fun y : 𝕜 ↦ ∑' υ : ℕ, c υ * y ^ υ)
      (∑' k : ℕ, (k + 1 : 𝕜) * c (k + 1) * x ^ k) x := by
  let u' : ℕ → ℝ := fun υ ↦ match υ with | 0 => 0 | k + 1 => u k
  let g : ℕ → 𝕜 → 𝕜 := fun υ y ↦ c υ * y ^ υ
  let g' : ℕ → 𝕜 → 𝕜 := fun υ y ↦ (υ : 𝕜) * c υ * y ^ (υ - 1)
  have hu' : Summable u' := (summable_nat_add_iff 1).mp hu
  have hg : ∀ υ y, y ∈ Metric.ball (0 : 𝕜) R → HasDerivAt (g υ) (g' υ y) y := fun υ y _ ↦
    (((hasDerivAt_id y).pow υ).const_mul (c υ)).congr_deriv (by simp; ring)
  have hg' : ∀ υ y, y ∈ Metric.ball (0 : 𝕜) R → ‖g' υ y‖ ≤ u' υ := fun υ y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases υ with | zero => simp [g', u'] | succ k => simpa [g', u'] using hbound k y hy.le
  have hg0 : Summable (fun υ ↦ g υ 0) := summable_of_ne_finset_zero (s := {0}) fun υ hυ ↦ by
    cases υ with | zero => exact (hυ (Finset.mem_singleton_self 0)).elim | succ k => simp [g]
  have hxball : x ∈ Metric.ball (0 : 𝕜) R := by rwa [Metric.mem_ball, dist_zero_right]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu' Metric.isOpen_ball
    (convex_ball (0 : 𝕜) R).isPreconnected hg hg' (Metric.mem_ball_self hR) hg0 hxball
  rwa [show ∑' υ : ℕ, g' υ x = ∑' k : ℕ, (k + 1 : 𝕜) * c (k + 1) * x ^ k by
    rw [(Summable.of_norm_bounded hu' fun υ ↦ hg' υ x hxball).tsum_eq_zero_add]; simp [g']]
    at htsum

/-- Termwise first derivative of `ODE.biconfluentHeunSeries` everywhere on `𝕜`. -/
theorem hasDerivAt_biconfluentHeunSeries {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0)
    (β γ δ x : 𝕜) :
    HasDerivAt (biconfluentHeunSeries α β γ δ)
      (∑' υ : ℕ, (υ + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (υ + 1) * x ^ υ) x := by
  have hR : (0 : ℝ) < ‖x‖ + 1 := by positivity
  obtain ⟨K, _, hK⟩ := biconfluentHeunNormCoeff_geometric_bound hα β γ δ hR
  exact (hasDerivAt_powerSeries_of_bound (biconfluentHeunNormCoeff α β γ δ) hR (by linarith)
    (summable_majorant_deg1 K (‖x‖ + 1)) fun k _ hy ↦
      norm_deriv_term_le β γ δ hR hK k hy).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Termwise second derivative of `ODE.biconfluentHeunSeries` everywhere on `𝕜`. -/
theorem hasDerivAt_deriv_biconfluentHeunSeries {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0)
    (β γ δ x : 𝕜) :
    HasDerivAt (deriv (biconfluentHeunSeries α β γ δ))
      (∑' υ : ℕ, (υ + 2 : 𝕜) * (υ + 1 : 𝕜) *
        biconfluentHeunNormCoeff α β γ δ (υ + 2) * x ^ υ) x := by
  rw [show deriv (biconfluentHeunSeries α β γ δ) =
      fun y ↦ ∑' υ : ℕ, (υ + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (υ + 1) * y ^ υ from
    funext fun y ↦ (hasDerivAt_biconfluentHeunSeries hα β γ δ y).deriv]
  have hR : (0 : ℝ) < ‖x‖ + 1 := by positivity
  obtain ⟨K, _, hK⟩ := biconfluentHeunNormCoeff_geometric_bound hα β γ δ hR
  refine (hasDerivAt_powerSeries_of_bound
    (fun υ ↦ (υ + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (υ + 1)) hR (by linarith)
    (summable_majorant_deg2 K (‖x‖ + 1)) fun k y hy ↦ ?_).congr_deriv
    (tsum_congr fun k ↦ by push_cast; ring)
  rw [show ((k + 1 : ℕ) : 𝕜) + 1 = (k + 2 : 𝕜) by push_cast; ring,
    show (k + 1 : 𝕜) * ((k + 2 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (k + 1 + 1)) * y ^ k =
      (k + 2 : 𝕜) * (k + 1 : 𝕜) * biconfluentHeunNormCoeff α β γ δ (k + 2) * y ^ k by ring]
  exact norm_secondDeriv_term_le β γ δ hR hK k hy

/-- The Frobenius series `ODE.biconfluentHeunSeries` solves the Ronveaux biconfluent Heun
differential equation everywhere on `𝕜` whenever $\alpha \notin \{-1, -2, -3, \dots\}$. -/
theorem biconfluentHeunSeries_isODESolOn {α : 𝕜} (hα : ∀ υ : ℕ, 1 + α + (υ : 𝕜) ≠ 0)
    (β γ δ : 𝕜) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (biconfluentHeunSeries α β γ δ) Set.univ := by
  rw [isRonveauxBiconfluentHeunODESolOn_iff]; intro x _
  have hd1 := hasDerivAt_biconfluentHeunSeries hα β γ δ x
  have hd2 := hasDerivAt_deriv_biconfluentHeunSeries hα β γ δ x
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩; rw [hd1.deriv, hd2.deriv]
  set d := biconfluentHeunNormCoeff α β γ δ; set c0 : 𝕜 := (δ + β * (1 + α)) / 2
  set S := biconfluentHeunSeries α β γ δ x
  set D1 := ∑' υ : ℕ, (υ + 1 : 𝕜) * d (υ + 1) * x ^ υ
  set D2 := ∑' υ : ℕ, (υ + 2 : 𝕜) * (υ + 1 : 𝕜) * d (υ + 2) * x ^ υ
  have hs0 : HasSum (fun υ : ℕ ↦ d υ * x ^ υ) S := by
    rw [show S = ∑' υ : ℕ, d υ * x ^ υ from by
      simp_rw [S, biconfluentHeunSeries_def, biconfluentHeunTerm_eq_normCoeff_mul_pow]; rfl]
    exact ((summable_biconfluentHeunTerm hα β γ δ x).congr fun υ ↦
      biconfluentHeunTerm_eq_normCoeff_mul_pow _ _ _ _ _ _).hasSum
  have hs1 : HasSum (fun υ : ℕ ↦ (υ + 1 : 𝕜) * d (υ + 1) * x ^ υ) D1 :=
    (summable_biconfluentHeunTerm_deriv hα β γ δ x).hasSum
  have hs2 : HasSum (fun υ : ℕ ↦ (υ + 2 : 𝕜) * (υ + 1 : 𝕜) * d (υ + 2) * x ^ υ) D2 :=
    (summable_biconfluentHeunTerm_secondDeriv hα β γ δ x).hasSum
  have hD : HasSum (fun υ : ℕ ↦ (-2 * (υ : 𝕜) * d υ) * x ^ (υ + 1)) (-(2 * x ^ 2) * D1) := by
    refine (hasSum_nat_add_iff' (f := fun υ : ℕ ↦ (-2 * (υ : 𝕜) * d υ) * x ^ (υ + 1)) 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    exact (hs1.mul_left (-(2 * x ^ 2))).congr_fun fun υ ↦ by push_cast; ring
  have hall : HasSum (fun _ : ℕ ↦ (0 : 𝕜)) (x * D2 + ((1 + α) * D1 -
      ∑ i ∈ Finset.range 1, (1 + α) * ((i + 1 : 𝕜) * d (i + 1) * x ^ i)) +
      -(β * x) * D1 + -(2 * x ^ 2) * D1 + ((γ - α - 2) * x) * S +
      (-c0 * S - ∑ i ∈ Finset.range 1, -c0 * (d i * x ^ i))) := by
    refine ((((((hs2.mul_left x).add ((hasSum_nat_add_iff' 1).mpr
        (hs1.mul_left (1 + α)))).add (hs1.mul_left (-(β * x)))).add hD).add
        (hs0.mul_left ((γ - α - 2) * x))).add
        ((hasSum_nat_add_iff' 1).mpr (hs0.mul_left (-c0)))).congr_fun fun υ ↦ ?_
    have hrec := biconfluentHeunNormCoeff_recurrence hα β γ δ υ
    symm; dsimp only [c0]; rw [show d (υ + 1 + 1) = d (υ + 2) from rfl]; push_cast
    linear_combination (x ^ (υ + 1)) * hrec
  have huniq := hall.unique hasSum_zero
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] at huniq
  have hconst : (1 + α) * d 1 - c0 * d 0 = 0 := by
    dsimp [d, c0]; rw [biconfluentHeunNormCoeff_one, biconfluentHeunNormCoeff_zero]
    field_simp [show 1 + α ≠ 0 by simpa using hα 0]; ring
  rw [show (δ + (1 + α) * β) / 2 = c0 by dsimp [c0]; ring]
  linear_combination huniq + hconst

/-- Second Frobenius solution $x^{-\alpha}\,\mathrm{HeunB}(-\alpha, \beta, \gamma, \delta; x)$
on the complex slit plane whenever $\alpha \notin \{1, 2, 3, \dots\}$. -/
theorem cpow_mul_biconfluentHeunSeries_isODESolOn {α : ℂ}
    (hα : ∀ υ : ℕ, 1 + (-α) + (υ : ℂ) ≠ 0) (β γ δ : ℂ) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ
      (fun x ↦ x ^ (-α) * biconfluentHeunSeries (-α) β γ δ x) Complex.slitPlane :=
  (biconfluentHeun_cpow_gauge_iff Complex.isOpen_slitPlane Subset.rfl).mpr
    ((biconfluentHeunSeries_isODESolOn hα β γ δ).mono (Set.subset_univ _))

/-- Second Frobenius solution $x^{-\alpha}\,\mathrm{HeunB}(-\alpha, \beta, \gamma, \delta; x)$
on $(0, \infty) \subseteq \mathbb{R}$ whenever $\alpha \notin \{1, 2, 3, \dots\}$. -/
theorem rpow_mul_biconfluentHeunSeries_isODESolOn {α : ℝ}
    (hα : ∀ υ : ℕ, 1 + (-α) + (υ : ℝ) ≠ 0) (β γ δ : ℝ) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ
      (fun x ↦ x ^ (-α) * biconfluentHeunSeries (-α) β γ δ x) (Set.Ioi 0) :=
  (biconfluentHeun_rpow_gauge_iff isOpen_Ioi Subset.rfl).mpr
    ((biconfluentHeunSeries_isODESolOn hα β γ δ).mono (Set.subset_univ _))

end ConvergenceAndSolution

/-! ### Section 4: Polynomial Truncation, Even/Odd Degeneration, and Witnesses -/

/-- Polynomial truncation of the three-term recurrence: if $\gamma - \alpha - 2 = 2n$ and
$A_{n+1} = 0$, then $A_\upsilon = 0$ for all $\upsilon \ge n + 1$. -/
theorem biconfluentHeunCoeff_eq_zero_of_ge_of_trunc {𝕜 : Type*} [Field 𝕜]
    {α β γ δ : 𝕜} {n : ℕ} (hγ : γ - α - 2 = 2 * (n : 𝕜))
    (hAn : biconfluentHeunCoeff α β γ δ (n + 1) = 0) :
    ∀ υ ≥ n + 1, biconfluentHeunCoeff α β γ δ υ = 0 := by
  have hA2 : biconfluentHeunCoeff α β γ δ (n + 2) = 0 := by
    rw [biconfluentHeunCoeff_succ_succ, hAn, mul_zero, zero_sub,
      show γ - 2 - α - 2 * (n : 𝕜) = 0 by linear_combination hγ, mul_zero, zero_mul, neg_zero]
  have hshift : ∀ k : ℕ, biconfluentHeunCoeff α β γ δ (n + 1 + k) = 0 :=
    Nat.twoStepInduction hAn hA2 fun m hm1 hm2 ↦ by
      rw [show n + 1 + (m + 2) = (n + 1 + m) + 2 by omega, biconfluentHeunCoeff_succ_succ,
        show (n + 1 + m) + 1 = n + 1 + (m + 1) by omega, hm2, hm1]; ring
  intro υ hυ; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hυ; exact hshift k

/-- Under $\gamma - \alpha - 2 = 2n$ and $A_{n+1} = 0$, the Frobenius series collapses to a
polynomial of degree at most $n$. -/
theorem biconfluentHeunSeries_eq_sum_range_of_trunc {𝕜 : Type*} [NormedField 𝕜]
    {α β γ δ : 𝕜} {n : ℕ} (hγ : γ - α - 2 = 2 * (n : 𝕜))
    (hAn : biconfluentHeunCoeff α β γ δ (n + 1) = 0) (x : 𝕜) :
    biconfluentHeunSeries α β γ δ x =
      ∑ υ ∈ Finset.range (n + 1), biconfluentHeunTerm α β γ δ x υ := by
  rw [biconfluentHeunSeries_def]; refine tsum_eq_sum fun υ hυ ↦ ?_
  rw [Finset.mem_range, not_lt] at hυ
  rw [biconfluentHeunTerm_def, biconfluentHeunCoeff_eq_zero_of_ge_of_trunc hγ hAn υ hυ,
    zero_div, zero_mul]

/-- Exact characterization of consecutive vanishing $A_{n+1} = A_{n+2} = 0$ when $A_n \neq 0$
and $n + 1 + \alpha \neq 0$. -/
theorem biconfluentHeunCoeff_trunc_iff {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {α β γ δ : 𝕜} {n : ℕ} (hAn : biconfluentHeunCoeff α β γ δ n ≠ 0)
    (hα : (n + 1 : 𝕜) + α ≠ 0) :
    (biconfluentHeunCoeff α β γ δ (n + 1) = 0 ∧ biconfluentHeunCoeff α β γ δ (n + 2) = 0) ↔
      (biconfluentHeunCoeff α β γ δ (n + 1) = 0 ∧ γ - α - 2 = 2 * (n : 𝕜)) := by
  refine and_congr_right fun hAn1 ↦ ?_
  have hn1 : (n + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [biconfluentHeunCoeff_succ_succ, hAn1, mul_zero, zero_sub, neg_eq_zero]
  simp only [mul_eq_zero, hn1, hα, hAn, false_or, or_false]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- When $\beta = \delta = 0$, all odd-indexed coefficients vanish:
$A_{2k+1}(\alpha, 0, \gamma, 0) = 0$. -/
theorem biconfluentHeunCoeff_odd_zero {𝕜 : Type*} [Field 𝕜] (α γ : 𝕜) (k : ℕ) :
    biconfluentHeunCoeff α 0 γ 0 (2 * k + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, biconfluentHeunCoeff_succ_succ, ih]; simp

/-- Even-degree polynomial degeneration: when $\beta = \delta = 0$ and
$\gamma - \alpha - 2 = 4 \bar{n}$, all coefficients with $\upsilon \ge 2 \bar{n} + 1$ vanish. -/
theorem biconfluentHeunCoeff_eq_zero_of_ge_of_even_trunc {𝕜 : Type*} [Field 𝕜]
    {α γ : 𝕜} {nbar : ℕ} (hγ : γ - α - 2 = 4 * (nbar : 𝕜)) :
    ∀ υ ≥ 2 * nbar + 1, biconfluentHeunCoeff α 0 γ 0 υ = 0 :=
  biconfluentHeunCoeff_eq_zero_of_ge_of_trunc (n := 2 * nbar)
    (by push_cast; linear_combination hγ) (biconfluentHeunCoeff_odd_zero α γ nbar)

/-- Under even truncation ($\beta = \delta = 0$, $\gamma - \alpha - 2 = 4 \bar{n}$), the
Frobenius series reduces to an even polynomial of degree at most $2 \bar{n}$. -/
theorem biconfluentHeunSeries_eq_sum_even_of_trunc {𝕜 : Type*} [NormedField 𝕜]
    {α γ : 𝕜} {nbar : ℕ} (hγ : γ - α - 2 = 4 * (nbar : 𝕜)) (x : 𝕜) :
    biconfluentHeunSeries α 0 γ 0 x =
      ∑ k ∈ Finset.range (nbar + 1), biconfluentHeunTerm α 0 γ 0 x (2 * k) := by
  rw [biconfluentHeunSeries_eq_sum_range_of_trunc (n := 2 * nbar)
    (by push_cast; linear_combination hγ) (biconfluentHeunCoeff_odd_zero α γ nbar) x]
  have hsub : (Finset.range (nbar + 1)).image (2 * ·) ⊆ Finset.range (2 * nbar + 1) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_image fun _ _ _ _ h ↦ by omega
  · intro m hm hm_img; rw [Finset.mem_range] at hm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hm_img (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by omega⟩)).elim
    · rw [biconfluentHeunTerm_def, biconfluentHeunCoeff_odd_zero, zero_div, zero_mul]

private lemma one_add_zero_add_nat_ne_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (υ : ℕ) :
    1 + (0 : 𝕜) + (υ : 𝕜) ≠ 0 := by
  rw [add_zero, add_comm, ← Nat.cast_one, ← Nat.cast_add]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero υ)

/-- Non-vacuity constant witness ($n = 0$): $\mathrm{HeunB}(0, 0, 2, 0; x) = 1$. -/
theorem biconfluentHeunSeries_zero_zero_two_zero {𝕜 : Type*} [NormedField 𝕜]
    (x : 𝕜) : biconfluentHeunSeries (0 : 𝕜) 0 2 0 x = 1 := by
  simpa using biconfluentHeunSeries_eq_sum_range_of_trunc
    (α := (0 : 𝕜)) (β := 0) (γ := 2) (δ := 0) (n := 0) (by ring) (by simp) x

/-- Non-vacuity witness ($n = 0$): $y(x) = 1$ solves the Ronveaux biconfluent Heun ODE with
$(\alpha, \beta, \gamma, \delta) = (0, 0, 2, 0)$ on `Set.univ`. -/
theorem isRonveauxBiconfluentHeunODESolOn_const_one_witness {𝕜 : Type*} [RCLike 𝕜] :
    IsRonveauxBiconfluentHeunODESolOn (0 : 𝕜) 0 2 0 (fun _ ↦ (1 : 𝕜)) Set.univ :=
  (biconfluentHeunSeries_isODESolOn one_add_zero_add_nat_ne_zero (0 : 𝕜) 2 0).congr isOpen_univ
    fun x _ ↦ biconfluentHeunSeries_zero_zero_two_zero x

/-- Non-trivial degree-$1$ polynomial witness ($n = 1$):
$\mathrm{HeunB}(0, 1, 4, 1; x) = 1 + x$. -/
theorem biconfluentHeunSeries_zero_one_four_one {𝕜 : Type*} [NormedField 𝕜]
    [CharZero 𝕜] (x : 𝕜) : biconfluentHeunSeries (0 : 𝕜) 1 4 1 x = 1 + x := by
  have hA2 : biconfluentHeunCoeff (0 : 𝕜) 1 4 1 2 = 0 := by
    rw [biconfluentHeunCoeff_succ_succ]; norm_num
  rw [biconfluentHeunSeries_eq_sum_range_of_trunc (α := (0 : 𝕜)) (β := 1) (γ := 4)
    (δ := 1) (n := 1) (by norm_num) hA2 x, Finset.sum_range_succ, Finset.sum_range_one,
    biconfluentHeunTerm_zero_index, biconfluentHeunTerm_def]
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, mul_one,
    pow_one, biconfluentHeunCoeff_one]; norm_num

/-- Non-vacuity witness ($n = 1$): $y(x) = 1 + x$ solves the Ronveaux biconfluent Heun ODE with
$(\alpha, \beta, \gamma, \delta) = (0, 1, 4, 1)$ on `Set.univ`. -/
theorem isRonveauxBiconfluentHeunODESolOn_linear_witness {𝕜 : Type*} [RCLike 𝕜] :
    IsRonveauxBiconfluentHeunODESolOn (0 : 𝕜) 1 4 1 (fun x : 𝕜 ↦ 1 + x) Set.univ :=
  (biconfluentHeunSeries_isODESolOn one_add_zero_add_nat_ne_zero (1 : 𝕜) 4 1).congr isOpen_univ
    fun x _ ↦ biconfluentHeunSeries_zero_one_four_one x

/-- Sharpness characterization for the constant solution $y \equiv 1$ on `Set.univ`. -/
theorem isRonveauxBiconfluentHeunODESolOn_const_one_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] (α β γ δ : 𝕜) :
    IsRonveauxBiconfluentHeunODESolOn α β γ δ (fun _ ↦ (1 : 𝕜)) Set.univ ↔
      δ + (1 + α) * β = 0 ∧ γ - α - 2 = 0 := by
  rw [isRonveauxBiconfluentHeunODESolOn_iff]
  have hd : deriv (fun _ : 𝕜 ↦ (1 : 𝕜)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t (1 : 𝕜)
  have hd2 : deriv (fun _ : 𝕜 ↦ (0 : 𝕜)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t (0 : 𝕜)
  constructor
  · intro h; have h0 := (h 0 (Set.mem_univ 0)).2.2; have h1 := (h 1 (Set.mem_univ 1)).2.2
    rw [hd, hd2] at h0 h1; dsimp only at h0 h1
    exact ⟨(div_eq_zero_iff.mp (show (δ + (1 + α) * β) / 2 = 0 by
      linear_combination -h0)).resolve_right (by norm_num), by linear_combination h1 - h0⟩
  · rintro ⟨h1, h2⟩ x _
    refine ⟨differentiableAt_const 1, by rw [hd]; exact differentiableAt_const 0, ?_⟩
    rw [hd, hd2, h1, h2]; simp

/-- Sharpness obstruction: $y(x) = 1$ fails to solve the Ronveaux biconfluent Heun ODE on
`Set.univ` whenever $\delta + (1 + \alpha)\beta \neq 0$ or $\gamma - \alpha - 2 \neq 0$. -/
theorem not_isRonveauxBiconfluentHeunODESolOn_const_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {α β γ δ : 𝕜}
    (h : δ + (1 + α) * β ≠ 0 ∨ γ - α - 2 ≠ 0) :
    ¬ IsRonveauxBiconfluentHeunODESolOn α β γ δ (fun _ ↦ (1 : 𝕜)) Set.univ := by
  rw [isRonveauxBiconfluentHeunODESolOn_const_one_iff]
  rintro ⟨h1, h2⟩; exact h.elim (· h1) (· h2)

end ODE
