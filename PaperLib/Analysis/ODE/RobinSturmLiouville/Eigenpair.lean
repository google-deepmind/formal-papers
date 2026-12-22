module

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regular Robin Sturm–Liouville Eigenpairs, Rayleigh Numerator, and Picone Theory

This module develops the foundational eigenpair predicate, smoothness bridges, orthogonality,
Picone defect identity, variational maximization, and uniqueness of positive eigenpairs for
regular two-sided Robin Sturm–Liouville boundary value problems on `[a, b]` (`a < b`):
$$(p(x) u'(x))' + (r(x) - \lambda w(x)) u(x) = 0 \quad (x \in [a, b]),$$
$$p(a) u'(a) + \kappa_a u(a) = 0, \qquad p(b) u'(b) - \kappa_b u(b) = 0.$$

Because the spectral parameter appears with sign `-\lambda w(x)` (`w > 0`), any nodeless positive
eigenpair `(\lambda_0, \varphi_0)` is maximal among all nontrivial eigenvalues and maximizes the
Robin Rayleigh quotient over `C^1([a, b])`. All results hold under standard Lean axioms.

## Main declarations

* `ODE.IsRobinSturmLiouvilleEigenpair`, `ODE.isRobinSturmLiouvilleEigenpair_def`,
  `ODE.isRobinSturmLiouvilleEigenpair_iff`, `ODE.IsRobinSturmLiouvilleEigenpair.lt`,
  `ODE.IsRobinSturmLiouvilleEigenpair.contDiffOn`, `ODE.IsRobinSturmLiouvilleEigenpair.eq_zero`,
  `ODE.IsRobinSturmLiouvilleEigenpair.left_bc`, `ODE.IsRobinSturmLiouvilleEigenpair.right_bc`,
  `ODE.IsRobinSturmLiouvilleEigenpair.const_mul`: regular Robin Sturm–Liouville eigenpair
  predicate on `[a, b]`, field projections, and homogeneity.
* `ODE.robinRayleighNumerator`, `ODE.robinRayleighNumerator_def`,
  `ODE.robinRayleighNumerator_apply`, `ODE.robinRayleighNumerator_eq_deriv`: Robin Rayleigh
  numerator and its global-derivative integral representation.
* `ODE.IsRobinSturmLiouvilleEigenpair.isSturmLiouvilleSolOn`,
  `ODE.isRobinSturmLiouvilleEigenpair_iff_isSturmLiouvilleSolOn`,
  `ODE.isRobinSturmLiouvilleEigenpair_iff_deriv`,
  `ODE.IsRobinSturmLiouvilleEigenpair.contDiffOn_three`,
  `ODE.IsRobinSturmLiouvilleEigenpair.integral_eq`,
  `ODE.IsRobinSturmLiouvilleEigenpair.robinRayleighNumerator_eq`: quasi-derivative and
  global-derivative bridges, `C^3([a, b])` regularity, integrated balance, and Rayleigh identity.
* `ODE.robinEigenpair_orthogonality`, `ODE.robinEigenpair_eq_of_pos_on_Ioo`,
  `ODE.robinEigenpair_eqOn_of_pos_on_Ioo`, `ODE.robinRayleighNumerator_picone_eq`,
  `ODE.robinRayleighNumerator_le_of_pos_eigenpair`, `ODE.robinEigenvalue_le_of_pos_eigenpair`:
  Lagrange–Wronskian orthogonality, uniqueness of positive eigenpairs, exact Picone defect
  identity, variational maximization, and spectral maximality over nontrivial Robin eigenpairs.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace ODE

/-! ### 1. Robin Sturm–Liouville Eigenpairs, Rayleigh Numerator, and Smoothness Bridges -/

section EigenpairDefs

/-- Regular two-sided Robin Sturm–Liouville eigenpair `(lam, u)` on `[a, b]`: `a < b`, `u` is
`C^2` on `[a, b]`, `(p u')' + (r - lam * w) u = 0` holds pointwise on `[a, b]` using
within-`[a, b]` derivatives, and `p(a) u'(a) + κa u(a) = 0`, `p(b) u'(b) - κb u(b) = 0`. -/
def IsRobinSturmLiouvilleEigenpair (p r w : ℝ → ℝ) (a b κa κb lam : ℝ) (u : ℝ → ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ 2 u (Icc a b) ∧
    (∀ x ∈ Icc a b,
      derivWithin (fun y ↦ p y * derivWithin u (Icc a b) y) (Icc a b) x +
        (r x - lam * w x) * u x = 0) ∧
    p a * derivWithin u (Icc a b) a + κa * u a = 0 ∧
    p b * derivWithin u (Icc a b) b - κb * u b = 0

/-- Definitional unfolding of `ODE.IsRobinSturmLiouvilleEigenpair`. -/
theorem isRobinSturmLiouvilleEigenpair_def (p r w : ℝ → ℝ) (a b κa κb lam : ℝ) (u : ℝ → ℝ) :
    IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u =
      (a < b ∧ ContDiffOn ℝ 2 u (Icc a b) ∧
        (∀ x ∈ Icc a b,
          derivWithin (fun y ↦ p y * derivWithin u (Icc a b) y) (Icc a b) x +
            (r x - lam * w x) * u x = 0) ∧
        p a * derivWithin u (Icc a b) a + κa * u a = 0 ∧
        p b * derivWithin u (Icc a b) b - κb * u b = 0) := by rfl

/-- Characterization of `ODE.IsRobinSturmLiouvilleEigenpair`. -/
@[simp, grind =]
theorem isRobinSturmLiouvilleEigenpair_iff {p r w : ℝ → ℝ} {a b κa κb lam : ℝ} {u : ℝ → ℝ} :
    IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u ↔
      a < b ∧ ContDiffOn ℝ 2 u (Icc a b) ∧
        (∀ x ∈ Icc a b,
          derivWithin (fun y ↦ p y * derivWithin u (Icc a b) y) (Icc a b) x +
            (r x - lam * w x) * u x = 0) ∧
        p a * derivWithin u (Icc a b) a + κa * u a = 0 ∧
        p b * derivWithin u (Icc a b) b - κb * u b = 0 := by rfl

variable {p r w u : ℝ → ℝ} {a b κa κb lam : ℝ}

/-- Strict interval nondegeneracy `a < b` of a Robin Sturm–Liouville eigenpair. -/
theorem IsRobinSturmLiouvilleEigenpair.lt
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u) : a < b := h.1

/-- `C^2([a, b])` regularity of a Robin Sturm–Liouville eigenfunction. -/
theorem IsRobinSturmLiouvilleEigenpair.contDiffOn
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u) : ContDiffOn ℝ 2 u (Icc a b) :=
  h.2.1

/-- Pointwise self-adjoint differential equation of a Robin Sturm–Liouville eigenpair on
`[a, b]`. -/
theorem IsRobinSturmLiouvilleEigenpair.eq_zero
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (fun y ↦ p y * derivWithin u (Icc a b) y) (Icc a b) x +
      (r x - lam * w x) * u x = 0 :=
  h.2.2.1 x hx

/-- Left Robin boundary condition `p(a) u'(a) + κa u(a) = 0`. -/
theorem IsRobinSturmLiouvilleEigenpair.left_bc
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u) :
    p a * derivWithin u (Icc a b) a + κa * u a = 0 :=
  h.2.2.2.1

/-- Right Robin boundary condition `p(b) u'(b) - κb u(b) = 0`. -/
theorem IsRobinSturmLiouvilleEigenpair.right_bc
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u) :
    p b * derivWithin u (Icc a b) b - κb * u b = 0 :=
  h.2.2.2.2

/-- Robin Rayleigh numerator associated with `(p, r)` and boundary parameters `(κa, κb)` on
`[a, b]`, defined by `κa u(a)^2 + κb u(b)^2 + ∫ x in a..b, (r(x) u(x)^2 - p(x) u'(x)^2)`. -/
noncomputable def robinRayleighNumerator (p r : ℝ → ℝ) (a b κa κb : ℝ) (u : ℝ → ℝ) : ℝ :=
  κa * u a ^ 2 + κb * u b ^ 2 +
    ∫ x in a..b, (r x * u x ^ 2 - p x * derivWithin u (Icc a b) x ^ 2)

/-- Function-level unfolding of `ODE.robinRayleighNumerator`. -/
theorem robinRayleighNumerator_def (p r : ℝ → ℝ) (a b κa κb : ℝ) :
    robinRayleighNumerator p r a b κa κb = fun u ↦
      κa * u a ^ 2 + κb * u b ^ 2 +
        ∫ x in a..b, (r x * u x ^ 2 - p x * derivWithin u (Icc a b) x ^ 2) := by rfl

/-- Pointwise evaluation of `ODE.robinRayleighNumerator`. -/
@[simp, grind =]
theorem robinRayleighNumerator_apply (p r : ℝ → ℝ) (a b κa κb : ℝ) (u : ℝ → ℝ) :
    robinRayleighNumerator p r a b κa κb u =
      κa * u a ^ 2 + κb * u b ^ 2 +
        ∫ x in a..b, (r x * u x ^ 2 - p x * derivWithin u (Icc a b) x ^ 2) := by rfl

/-- On `[a, b]` (`a ≤ b`), `ODE.robinRayleighNumerator` agrees with the classical `deriv` integral
for every function `v : ℝ → ℝ`, since `derivWithin v (Icc a b)` equals `deriv v` on `(a, b)`. -/
theorem robinRayleighNumerator_eq_deriv (p r : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (κa κb : ℝ)
    (v : ℝ → ℝ) :
    robinRayleighNumerator p r a b κa κb v =
      κa * v a ^ 2 + κb * v b ^ 2 + ∫ x in a..b, (r x * v x ^ 2 - p x * deriv v x ^ 2) := by
  rw [robinRayleighNumerator_apply]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ b := ae_iff.2 (by simp)
  filter_upwards [hne] with x hxb hx
  rw [uIoc_of_le hab] at hx
  have hmem : x ∈ Ioo a b := ⟨hx.1, hx.2.lt_of_ne hxb⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)]

/-- Scalar multiplication of a Robin Sturm–Liouville eigenfunction by `c : ℝ`. -/
theorem IsRobinSturmLiouvilleEigenpair.const_mul
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u) (c : ℝ) :
    IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam (fun x ↦ c * u x) := by
  have hpu_eq : (fun y ↦ p y * derivWithin (fun z ↦ c * u z) (Icc a b) y) =
      (fun y ↦ c * (p y * derivWithin u (Icc a b) y)) := by
    ext y; rw [derivWithin_const_mul_field]; ring
  refine ⟨h.lt, contDiffOn_const.mul h.contDiffOn, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [hpu_eq, derivWithin_const_mul_field]
    linear_combination c * h.eq_zero hx
  · rw [derivWithin_const_mul_field]; linear_combination c * h.left_bc
  · rw [derivWithin_const_mul_field]; linear_combination c * h.right_bc

/-- Bridge from `ODE.IsRobinSturmLiouvilleEigenpair` to `ODE.IsSturmLiouvilleSolOn` with
quasi-derivative `x ↦ p x * derivWithin u (Icc a b) x`. -/
theorem IsRobinSturmLiouvilleEigenpair.isSturmLiouvilleSolOn
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x) :
    IsSturmLiouvilleSolOn p (fun x ↦ r x - lam * w x) u
      (fun x ↦ p x * derivWithin u (Icc a b) x) (Icc a b) := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc h.lt
  have hu_diff : DifferentiableOn ℝ u (Icc a b) :=
    h.contDiffOn.differentiableOn (by norm_num)
  have hdu_c1 : ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) :=
    ((contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω)) huniq).1 h.contDiffOn).2.2
  have hpu_diff : DifferentiableOn ℝ (fun x ↦ p x * derivWithin u (Icc a b) x) (Icc a b) :=
    (hp.mul hdu_c1).differentiableOn one_ne_zero
  rw [isSturmLiouvilleSolOn_iff]
  intro x hx
  have hpx : p x ≠ 0 := (hp_pos x hx).ne'
  refine ⟨hp_pos x hx, ?_, ?_⟩
  · refine ((hu_diff x hx).hasDerivWithinAt).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hpx]
  · refine ((hpu_diff x hx).hasDerivWithinAt).congr_deriv ?_
    linarith [h.eq_zero hx]

/-- Equivalence between `ODE.IsRobinSturmLiouvilleEigenpair` and `ODE.IsSturmLiouvilleSolOn` with
Robin boundary conditions under `C^1` positive weight `p` and continuous `r, w`. -/
theorem isRobinSturmLiouvilleEigenpair_iff_isSturmLiouvilleSolOn
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x) :
    IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u ↔
      ∃ u₁ : ℝ → ℝ,
        IsSturmLiouvilleSolOn p (fun x ↦ r x - lam * w x) u u₁ (Icc a b) ∧
        u₁ a + κa * u a = 0 ∧ u₁ b - κb * u b = 0 := by
  constructor
  · intro h
    exact ⟨fun x ↦ p x * derivWithin u (Icc a b) x,
      h.isSturmLiouvilleSolOn hp hp_pos, h.left_bc, h.right_bc⟩
  · rintro ⟨u₁, hsol, hleft, hright⟩
    have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hdu : ∀ x ∈ Icc a b, derivWithin u (Icc a b) x = u₁ x / p x :=
      fun x hx ↦ (hsol.hasDerivWithinAt_left hx).derivWithin (huniq x hx)
    have hpu : ∀ x ∈ Icc a b, p x * derivWithin u (Icc a b) x = u₁ x := fun x hx ↦ by
      rw [hdu x hx, mul_div_cancel₀ _ (hsol.ne_zero_weight hx)]
    have hpu_eq : EqOn (fun x ↦ p x * derivWithin u (Icc a b) x) u₁ (Icc a b) := hpu
    have hdu₁ : ∀ x ∈ Icc a b,
        derivWithin u₁ (Icc a b) x = -((r x - lam * w x) * u x) :=
      fun x hx ↦ (hsol.hasDerivWithinAt_right hx).derivWithin (huniq x hx)
    have hu₁_c1 : ContDiffOn ℝ 1 u₁ (Icc a b) := by
      refine (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ∞ω)) huniq).2
        ⟨fun x hx ↦ (hsol.hasDerivWithinAt_right hx).differentiableWithinAt,
          fun hc ↦ by simp at hc, contDiffOn_zero.2 ?_⟩
      exact (((hr.sub (continuousOn_const.mul hw)).mul hsol.continuousOn_left).neg).congr
        fun x hx ↦ hdu₁ x hx
    have hquot_c1 : ContDiffOn ℝ 1 (fun x ↦ u₁ x / p x) (Icc a b) :=
      hu₁_c1.div hp fun x hx ↦ hsol.ne_zero_weight hx
    have hu_c2 : ContDiffOn ℝ 2 u (Icc a b) :=
      (contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω)) huniq).2
        ⟨fun x hx ↦ (hsol.hasDerivWithinAt_left hx).differentiableWithinAt,
          fun hc ↦ by simp at hc, hquot_c1.congr hdu⟩
    refine ⟨hab, hu_c2, fun x hx ↦ ?_, ?_, ?_⟩
    · rw [derivWithin_congr hpu_eq (hpu x hx), hdu₁ x hx]; ring
    · rwa [hpu a (left_mem_Icc.2 hab.le)]
    · rwa [hpu b (right_mem_Icc.2 hab.le)]

/-- Classical global-`deriv` characterization of `ODE.IsRobinSturmLiouvilleEigenpair` when `p` is
globally `C^1` on `ℝ` and `u` is globally `C^2` on `ℝ`. -/
theorem isRobinSturmLiouvilleEigenpair_iff_deriv
    (hab : a < b) (hp : ContDiff ℝ 1 p) (hu : ContDiff ℝ 2 u) :
    IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u ↔
      (∀ x ∈ Icc a b, deriv (fun y ↦ p y * deriv u y) x + (r x - lam * w x) * u x = 0) ∧
        p a * deriv u a + κa * u a = 0 ∧
        p b * deriv u b - κb * u b = 0 := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu_c1 : ContDiff ℝ 1 (deriv u) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).1 hu).2.2
  have hpu_diff : Differentiable ℝ (fun y ↦ p y * deriv u y) :=
    (hp.mul hdu_c1).differentiable one_ne_zero
  have hdu_eq : ∀ x ∈ Icc a b, derivWithin u (Icc a b) x = deriv u x :=
    fun x hx ↦ (hu_diff x).hasDerivAt.hasDerivWithinAt.derivWithin (huniq x hx)
  have hpu_eq : EqOn (fun y ↦ p y * derivWithin u (Icc a b) y)
      (fun y ↦ p y * deriv u y) (Icc a b) := fun y hy ↦ by dsimp only; rw [hdu_eq y hy]
  have hdpu_eq : ∀ x ∈ Icc a b,
      derivWithin (fun y ↦ p y * derivWithin u (Icc a b) y) (Icc a b) x =
        deriv (fun y ↦ p y * deriv u y) x := fun x hx ↦ by
    rw [derivWithin_congr hpu_eq (hpu_eq hx)]
    exact (hpu_diff x).hasDerivAt.hasDerivWithinAt.derivWithin (huniq x hx)
  rw [isRobinSturmLiouvilleEigenpair_iff]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, ?_, ?_⟩, fun ⟨heq, ha, hb⟩ ↦
    ⟨hab, hu.contDiffOn, fun x hx ↦ ?_, ?_, ?_⟩⟩
  · rw [← hdpu_eq x hx]; exact h.2.2.1 x hx
  · rw [← hdu_eq a (left_mem_Icc.2 hab.le)]; exact h.2.2.2.1
  · rw [← hdu_eq b (right_mem_Icc.2 hab.le)]; exact h.2.2.2.2
  · rw [hdpu_eq x hx]; exact heq x hx
  · rw [hdu_eq a (left_mem_Icc.2 hab.le)]; exact ha
  · rw [hdu_eq b (right_mem_Icc.2 hab.le)]; exact hb

/-- Higher `C^3([a, b])` regularity of a Robin Sturm–Liouville eigenfunction when `p` is `C^2` and
`r, w` are `C^1` on `[a, b]` with `p > 0`. -/
theorem IsRobinSturmLiouvilleEigenpair.contDiffOn_three
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hp : ContDiffOn ℝ 2 p (Icc a b))
    (hr : ContDiffOn ℝ 1 r (Icc a b)) (hw : ContDiffOn ℝ 1 w (Icc a b))
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x) :
    ContDiffOn ℝ 3 u (Icc a b) := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc h.lt
  have hsol := h.isSturmLiouvilleSolOn (hp.of_le (by norm_num)) hp_pos
  set u₁ : ℝ → ℝ := fun x ↦ p x * derivWithin u (Icc a b) x
  have hu_c1 : ContDiffOn ℝ 1 u (Icc a b) := h.contDiffOn.of_le (by norm_num)
  have hrhs_c1 : ContDiffOn ℝ 1 (fun x ↦ -((r x - lam * w x) * u x)) (Icc a b) :=
    ((hr.sub (contDiffOn_const.mul hw)).mul hu_c1).neg
  have hdu₁ : ∀ x ∈ Icc a b,
      derivWithin u₁ (Icc a b) x = -((r x - lam * w x) * u x) :=
    fun x hx ↦ (hsol.hasDerivWithinAt_right hx).derivWithin (huniq x hx)
  have hu₁_c2 : ContDiffOn ℝ 2 u₁ (Icc a b) :=
    (contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω)) huniq).2
      ⟨fun x hx ↦ (hsol.hasDerivWithinAt_right hx).differentiableWithinAt,
        fun hc ↦ by simp at hc, hrhs_c1.congr hdu₁⟩
  have hdu_eq : EqOn (derivWithin u (Icc a b)) (fun x ↦ u₁ x / p x) (Icc a b) := fun x hx ↦ by
    dsimp only [u₁]; rw [mul_div_cancel_left₀ _ (hp_pos x hx).ne']
  have hquot_c2 : ContDiffOn ℝ 2 (fun x ↦ u₁ x / p x) (Icc a b) :=
    hu₁_c2.div hp fun x hx ↦ (hp_pos x hx).ne'
  exact (contDiffOn_succ_iff_derivWithin (n := (2 : ℕ∞ω)) huniq).2
    ⟨h.contDiffOn.differentiableOn (by norm_num), fun hc ↦ by simp at hc,
      hquot_c2.congr hdu_eq⟩

end EigenpairDefs

/-! ### 2. Orthogonality, Rayleigh Identity, Picone Defect Identity, and Uniqueness -/

section OrthogonalityAndPicone

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) :
    ∫ x in a..b, f' x = f b - f a :=
  integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun x hx ↦ (hf x hx).continuousWithinAt)
    (fun x hx ↦ ((hf x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (hf'.intervalIntegrable_of_Icc hab)

private lemma integral_pos_of_nonneg_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx₀_pos : 0 < g x₀) :
    0 < ∫ x in a..b, g x := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1
      ((hg_cont x₀ hx₀).eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))))
  let c : ℝ := max a (x₀ - ε / 2)
  let d : ℝ := min b (x₀ + ε / 2)
  have hcd : c < d :=
    max_lt (lt_min hab (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
  have hc_ge : a ≤ c := le_max_left _ _
  have hd_le : d ≤ b := min_le_left _ _
  have hsub_ge : ∀ s ∈ Icc c d, g x₀ / 2 ≤ g s := fun s hs ↦ by
    have hdist : dist s x₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, le_max_right a (x₀ - ε / 2)],
        by linarith [hs.2, min_le_right b (x₀ + ε / 2)]⟩
    exact (hε hdist ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩).le
  have hi1 : IntervalIntegrable g volume a c :=
    (hg_cont.mono (Icc_subset_Icc_right (hcd.le.trans hd_le))).intervalIntegrable_of_Icc hc_ge
  have hi2 : IntervalIntegrable g volume c d :=
    (hg_cont.mono (Icc_subset_Icc hc_ge hd_le)).intervalIntegrable_of_Icc hcd.le
  have hi3 : IntervalIntegrable g volume d b :=
    (hg_cont.mono (Icc_subset_Icc_left (hc_ge.trans hcd.le))).intervalIntegrable_of_Icc hd_le
  have hpos_cd : 0 < ∫ s in c..d, g s := by
    have hle := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hi2 hsub_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_pos (sub_pos.2 hcd) (half_pos hx₀_pos)).trans_le hle
  have hnn1 : 0 ≤ ∫ s in a..c, g s :=
    intervalIntegral.integral_nonneg hc_ge fun s hs ↦
      hg_nn s ⟨hs.1, hs.2.trans (hcd.le.trans hd_le)⟩
  have hnn3 : 0 ≤ ∫ s in d..b, g s :=
    intervalIntegral.integral_nonneg hd_le fun s hs ↦
      hg_nn s ⟨(hc_ge.trans hcd.le).trans hs.1, hs.2⟩
  have hsum : (∫ s in a..c, g s) + (∫ s in c..d, g s) + ∫ s in d..b, g s = ∫ s in a..b, g s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  linarith

private lemma hasDerivWithinAt_quasi_of_eigenpair
    {p r w u : ℝ → ℝ} {a b κa κb lam : ℝ}
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) :
    ∀ x ∈ Icc a b,
      HasDerivWithinAt u (derivWithin u (Icc a b) x) (Icc a b) x ∧
      HasDerivWithinAt (fun y ↦ p y * derivWithin u (Icc a b) y)
        (-((r x - lam * w x) * u x)) (Icc a b) x := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc h.lt
  have hu_diff : DifferentiableOn ℝ u (Icc a b) :=
    h.contDiffOn.differentiableOn (by norm_num)
  have hdu_c1 : ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) :=
    ((contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω)) huniq).1 h.contDiffOn).2.2
  have hpu_diff : DifferentiableOn ℝ (fun y ↦ p y * derivWithin u (Icc a b) y) (Icc a b) :=
    (hp.mul hdu_c1).differentiableOn one_ne_zero
  intro x hx
  refine ⟨(hu_diff x hx).hasDerivWithinAt, ((hpu_diff x hx).hasDerivWithinAt).congr_deriv ?_⟩
  linarith [h.eq_zero hx]

/-- **Integrated Robin Sturm–Liouville balance.** Integrating `(p u')' + (r - lam w) u = 0` over
`[a, b]` against the Robin boundary conditions yields
`κa u(a) + κb u(b) + ∫ x in a..b, r(x) u(x) = lam * ∫ x in a..b, w(x) u(x)`. -/
theorem IsRobinSturmLiouvilleEigenpair.integral_eq
    {p r w u : ℝ → ℝ} {a b κa κb lam : ℝ}
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b)) :
    κa * u a + κb * u b + (∫ x in a..b, r x * u x) = lam * ∫ x in a..b, w x * u x := by
  have hd := hasDerivWithinAt_quasi_of_eigenpair h hp
  have hu_cont : ContinuousOn u (Icc a b) := h.contDiffOn.continuousOn
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc h.lt.le (fun x hx ↦ (hd x hx).2)
    (((hr.sub (continuousOn_const.mul hw)).mul hu_cont).neg)
  have hru_int : IntervalIntegrable (fun x ↦ r x * u x) volume a b :=
    (hr.mul hu_cont).intervalIntegrable_of_Icc h.lt.le
  have hwu_int : IntervalIntegrable (fun x ↦ w x * u x) volume a b :=
    (hw.mul hu_cont).intervalIntegrable_of_Icc h.lt.le
  have hsplit : (∫ x in a..b, -((r x - lam * w x) * u x)) =
      lam * (∫ x in a..b, w x * u x) - ∫ x in a..b, r x * u x := by
    have heq : (fun x ↦ -((r x - lam * w x) * u x)) =
        fun x ↦ lam * (w x * u x) - r x * u x := by ext x; ring
    rw [heq, intervalIntegral.integral_sub (hwu_int.const_mul lam) hru_int,
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  linarith [h.left_bc, h.right_bc]

/-- **Robin Rayleigh quotient identity.** Every Robin Sturm–Liouville eigenpair `(lam, u)`
satisfies `robinRayleighNumerator p r a b κa κb u = lam * ∫ x in a..b, w x * u x ^ 2`. -/
theorem IsRobinSturmLiouvilleEigenpair.robinRayleighNumerator_eq
    {p r w u : ℝ → ℝ} {a b κa κb lam : ℝ}
    (h : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b)) :
    robinRayleighNumerator p r a b κa κb u = lam * ∫ x in a..b, w x * u x ^ 2 := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc h.lt
  have hd := hasDerivWithinAt_quasi_of_eigenpair h hp
  have hu_cont : ContinuousOn u (Icc a b) := h.contDiffOn.continuousOn
  have hdu_cont : ContinuousOn (derivWithin u (Icc a b)) (Icc a b) :=
    (((contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω)) huniq).1 h.contDiffOn).2.2).continuousOn
  set F : ℝ → ℝ := fun x ↦ u x * (p x * derivWithin u (Icc a b) x)
  set F' : ℝ → ℝ := fun x ↦
    p x * derivWithin u (Icc a b) x ^ 2 - (r x - lam * w x) * u x ^ 2
  have hF_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt F (F' x) (Icc a b) x := fun x hx ↦ by
    refine ((hd x hx).1.mul (hd x hx).2).congr_deriv ?_
    dsimp only [F']; ring
  have hF'_cont : ContinuousOn F' (Icc a b) :=
    (hp.continuousOn.mul (hdu_cont.pow 2)).sub
      ((hr.sub (continuousOn_const.mul hw)).mul (hu_cont.pow 2))
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc h.lt.le hF_deriv hF'_cont
  have h1_int : IntervalIntegrable
      (fun x ↦ r x * u x ^ 2 - p x * derivWithin u (Icc a b) x ^ 2) volume a b :=
    ((hr.mul (hu_cont.pow 2)).sub
      (hp.continuousOn.mul (hdu_cont.pow 2))).intervalIntegrable_of_Icc h.lt.le
  have h2_int : IntervalIntegrable (fun x ↦ w x * u x ^ 2) volume a b :=
    (hw.mul (hu_cont.pow 2)).intervalIntegrable_of_Icc h.lt.le
  have hsplit : (∫ x in a..b, F' x) =
      lam * (∫ x in a..b, w x * u x ^ 2) -
        ∫ x in a..b, (r x * u x ^ 2 - p x * derivWithin u (Icc a b) x ^ 2) := by
    have heq : F' = fun x ↦
        lam * (w x * u x ^ 2) - (r x * u x ^ 2 - p x * derivWithin u (Icc a b) x ^ 2) := by
      ext x; dsimp only [F']; ring
    rw [heq, intervalIntegral.integral_sub (h2_int.const_mul lam) h1_int,
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have hFa : F a = -(κa * u a ^ 2) := by
    dsimp only [F]; linear_combination u a * h.left_bc
  have hFb : F b = κb * u b ^ 2 := by
    dsimp only [F]; linear_combination u b * h.right_bc
  rw [robinRayleighNumerator_apply]
  linarith

/-- **Lagrange–Wronskian orthogonality of Robin Sturm–Liouville eigenpairs.** Any two Robin
eigenpairs `(lam₁, u₁)` and `(lam₂, u₂)` satisfy
`(lam₁ - lam₂) * ∫ x in a..b, w x * u₁ x * u₂ x = 0`. -/
theorem robinEigenpair_orthogonality
    {p r w u₁ u₂ : ℝ → ℝ} {a b κa κb lam₁ lam₂ : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (h₁ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₁ u₁)
    (h₂ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₂ u₂) :
    (lam₁ - lam₂) * ∫ x in a..b, w x * u₁ x * u₂ x = 0 := by
  have hd₁ := hasDerivWithinAt_quasi_of_eigenpair h₁ hp
  have hd₂ := hasDerivWithinAt_quasi_of_eigenpair h₂ hp
  set W : ℝ → ℝ := fun x ↦
    u₁ x * (p x * derivWithin u₂ (Icc a b) x) -
      (p x * derivWithin u₁ (Icc a b) x) * u₂ x
  set W' : ℝ → ℝ := fun x ↦ (lam₂ - lam₁) * (w x * u₁ x * u₂ x)
  have hW_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt W (W' x) (Icc a b) x := fun x hx ↦ by
    refine (((hd₁ x hx).1.mul (hd₂ x hx).2).sub
      ((hd₁ x hx).2.mul (hd₂ x hx).1)).congr_deriv ?_
    dsimp only [W']; ring
  have hwu_cont : ContinuousOn (fun x ↦ w x * u₁ x * u₂ x) (Icc a b) :=
    (hw.mul h₁.contDiffOn.continuousOn).mul h₂.contDiffOn.continuousOn
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc h₁.lt.le hW_deriv
    (continuousOn_const.mul hwu_cont)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hWa : W a = 0 := by
    dsimp only [W]; linear_combination u₁ a * h₂.left_bc - u₂ a * h₁.left_bc
  have hWb : W b = 0 := by
    dsimp only [W]; linear_combination u₁ b * h₂.right_bc - u₂ b * h₁.right_bc
  linarith

/-- **Uniqueness of the positive Robin eigenvalue.** Any two Robin eigenpairs `(lam₁, u₁)` and
`(lam₂, u₂)` whose eigenfunctions are strictly positive on `(a, b)` share the same eigenvalue
`lam₁ = lam₂`. -/
theorem robinEigenpair_eq_of_pos_on_Ioo
    {p r w u₁ u₂ : ℝ → ℝ} {a b κa κb lam₁ lam₂ : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (h₁ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₁ u₁)
    (h₂ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₂ u₂)
    (hu₁_pos : ∀ x ∈ Ioo a b, 0 < u₁ x) (hu₂_pos : ∀ x ∈ Ioo a b, 0 < u₂ x) :
    lam₁ = lam₂ := by
  have horth := robinEigenpair_orthogonality hp hw h₁ h₂
  have hcl : Icc a b ⊆ closure (Ioo a b) := (closure_Ioo h₁.lt.ne).ge
  have hu₁_nn : ∀ x ∈ Icc a b, 0 ≤ u₁ x := fun x hx ↦ by
    have : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
    exact ge_of_tendsto ((h₁.contDiffOn.continuousOn x hx).mono Ioo_subset_Icc_self).tendsto
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hu₁_pos y hy).le)
  have hu₂_nn : ∀ x ∈ Icc a b, 0 ≤ u₂ x := fun x hx ↦ by
    have : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
    exact ge_of_tendsto ((h₂.contDiffOn.continuousOn x hx).mono Ioo_subset_Icc_self).tendsto
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hu₂_pos y hy).le)
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [h₁.lt], by linarith [h₁.lt]⟩
  have hmid_icc : (a + b) / 2 ∈ Icc a b := Ioo_subset_Icc_self hmid
  have hint_pos : 0 < ∫ x in a..b, w x * u₁ x * u₂ x :=
    integral_pos_of_nonneg_continuousOn h₁.lt
      ((hw.mul h₁.contDiffOn.continuousOn).mul h₂.contDiffOn.continuousOn)
      (fun x hx ↦ mul_nonneg (mul_nonneg (hw_pos x hx).le (hu₁_nn x hx)) (hu₂_nn x hx))
      hmid_icc (mul_pos (mul_pos (hw_pos _ hmid_icc) (hu₁_pos _ hmid)) (hu₂_pos _ hmid))
  exact sub_eq_zero.1 ((mul_eq_zero.1 horth).resolve_right hint_pos.ne')

/-- **Uniqueness of normalized positive Robin eigenfunctions.** Any two Robin eigenpairs
`(lam₁, u₁)` and `(lam₂, u₂)` positive on `(a, b)` and normalized by
`∫ x in a..b, w x * uᵢ x ^ 2 = 1` satisfy `lam₁ = lam₂` and `EqOn u₁ u₂ (Icc a b)`. -/
theorem robinEigenpair_eqOn_of_pos_on_Ioo
    {p r w u₁ u₂ : ℝ → ℝ} {a b κa κb lam₁ lam₂ : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (h₁ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₁ u₁)
    (h₂ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₂ u₂)
    (hu₁_pos : ∀ x ∈ Ioo a b, 0 < u₁ x) (hu₂_pos : ∀ x ∈ Ioo a b, 0 < u₂ x)
    (hnorm₁ : ∫ x in a..b, w x * u₁ x ^ 2 = 1)
    (hnorm₂ : ∫ x in a..b, w x * u₂ x ^ 2 = 1) :
    EqOn u₁ u₂ (Icc a b) := by
  have hlam : lam₁ = lam₂ :=
    robinEigenpair_eq_of_pos_on_Ioo hp hw hw_pos h₁ h₂ hu₁_pos hu₂_pos
  subst hlam
  have hs₁ := h₁.isSturmLiouvilleSolOn hp hp_pos
  have hs₂ := h₂.isSturmLiouvilleSolOn hp hp_pos
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 h₁.lt.le
  have hWa : TauCeti.scalarWronskian u₁ (fun x ↦ p x * derivWithin u₁ (Icc a b) x)
      u₂ (fun x ↦ p x * derivWithin u₂ (Icc a b) x) a = 0 := by
    rw [TauCeti.scalarWronskian_apply]
    linear_combination u₁ a * h₂.left_bc - u₂ a * h₁.left_bc
  have hW : ∀ x ∈ Icc a b,
      TauCeti.scalarWronskian u₁ (fun y ↦ p y * derivWithin u₁ (Icc a b) y)
        u₂ (fun y ↦ p y * derivWithin u₂ (Icc a b) y) x = 0 := fun x hx ↦ by
    rw [hs₁.scalarWronskian_eq hs₂ ordConnected_Icc ha_mem hx, hWa]
  have hs₁_ioo := hs₁.mono Ioo_subset_Icc_self
  have hs₂_ioo := hs₂.mono Ioo_subset_Icc_self
  have hquot : ∀ x ∈ Ioo a b, HasDerivWithinAt (fun y ↦ u₂ y / u₁ y) 0 (Ioo a b) x := by
    intro x hx
    have hu₁x : u₁ x ≠ 0 := (hu₁_pos x hx).ne'
    have hpx : p x ≠ 0 := (hp_pos x (Ioo_subset_Icc_self hx)).ne'
    have hWx := hW x (Ioo_subset_Icc_self hx)
    rw [TauCeti.scalarWronskian_apply] at hWx
    refine ((hs₂_ioo.hasDerivWithinAt_left hx).div
      (hs₁_ioo.hasDerivWithinAt_left hx) hu₁x).congr_deriv ?_
    calc ((p x * derivWithin u₂ (Icc a b) x / p x) * u₁ x -
            u₂ x * (p x * derivWithin u₁ (Icc a b) x / p x)) / u₁ x ^ 2
        = (u₁ x * (p x * derivWithin u₂ (Icc a b) x) -
            p x * derivWithin u₁ (Icc a b) x * u₂ x) / (p x * u₁ x ^ 2) := by
            field_simp [hpx, hu₁x]
      _ = 0 := by rw [hWx, zero_div]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [h₁.lt], by linarith [h₁.lt]⟩
  set c : ℝ := u₂ ((a + b) / 2) / u₁ ((a + b) / 2)
  have hc_pos : 0 < c := div_pos (hu₂_pos _ hmid) (hu₁_pos _ hmid)
  have heq_ioo : ∀ x ∈ Ioo a b, u₂ x = c * u₁ x := fun x hx ↦ by
    have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le hquot
      (C := 0) (fun _ _ ↦ norm_zero.le) hmid hx
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact (div_eq_iff (hu₁_pos x hx).ne').1 h
  have heq_icc : EqOn u₂ (fun x ↦ c * u₁ x) (Icc a b) :=
    EqOn.of_subset_closure heq_ioo h₂.contDiffOn.continuousOn
      (continuousOn_const.mul h₁.contDiffOn.continuousOn) Ioo_subset_Icc_self
      (closure_Ioo h₁.lt.ne).ge
  have hsq_eq : (∫ x in a..b, w x * u₂ x ^ 2) = c ^ 2 * ∫ x in a..b, w x * u₁ x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h₁.lt.le] at hx
    have hux : u₂ x = c * u₁ x := heq_icc hx
    rw [hux]; ring
  rw [hnorm₁, hnorm₂, mul_one] at hsq_eq
  have hc_one : c = 1 := by nlinarith [hc_pos]
  intro x hx
  have hux : u₂ x = c * u₁ x := heq_icc hx
  rw [hux, hc_one, one_mul]

/-- **Exact Picone variational defect identity.** For any positive Robin eigenpair `(lam₀, φ₀)`
(`φ₀ > 0` on `[a, b]`) and any `v` that is `C^1` on `[a, b]`,
`lam₀ * ∫ w v^2 - robinRayleighNumerator p r a b κa κb v = ∫ p * (v' - v * φ₀' / φ₀)^2`. -/
theorem robinRayleighNumerator_picone_eq
    {p r w φ₀ v : ℝ → ℝ} {a b κa κb lam₀ : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hφ₀ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₀ φ₀)
    (hφ₀_pos : ∀ x ∈ Icc a b, 0 < φ₀ x)
    (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    lam₀ * (∫ x in a..b, w x * v x ^ 2) - robinRayleighNumerator p r a b κa κb v =
      ∫ x in a..b,
        p x * (derivWithin v (Icc a b) x -
          v x * derivWithin φ₀ (Icc a b) x / φ₀ x) ^ 2 := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hφ₀.lt
  have hdφ := hasDerivWithinAt_quasi_of_eigenpair hφ₀ hp
  have hv_diff : DifferentiableOn ℝ v (Icc a b) := hv.differentiableOn one_ne_zero
  have hdv_cont : ContinuousOn (derivWithin v (Icc a b)) (Icc a b) :=
    (((contDiffOn_succ_iff_derivWithin (n := (0 : ℕ∞ω)) huniq).1 hv).2.2).continuousOn
  have hdφ_cont : ContinuousOn (derivWithin φ₀ (Icc a b)) (Icc a b) :=
    (((contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω)) huniq).1 hφ₀.contDiffOn).2.2).continuousOn
  set Q : ℝ → ℝ := fun x ↦ v x ^ 2 * (p x * derivWithin φ₀ (Icc a b) x) / φ₀ x
  set D : ℝ → ℝ := fun x ↦
    p x * (derivWithin v (Icc a b) x - v x * derivWithin φ₀ (Icc a b) x / φ₀ x) ^ 2
  set Q' : ℝ → ℝ := fun x ↦
    lam₀ * (w x * v x ^ 2) - (r x * v x ^ 2 - p x * derivWithin v (Icc a b) x ^ 2) - D x
  have hQ_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt Q (Q' x) (Icc a b) x := fun x hx ↦ by
    have hφx : φ₀ x ≠ 0 := (hφ₀_pos x hx).ne'
    have hdv_sq : HasDerivWithinAt (fun y ↦ v y ^ 2)
        (2 * v x * derivWithin v (Icc a b) x) (Icc a b) x := by
      simpa only [Pi.pow_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
        ((hv_diff x hx).hasDerivWithinAt).pow 2
    refine ((hdv_sq.mul (hdφ x hx).2).div (hdφ x hx).1 hφx).congr_deriv ?_
    simp only [Pi.mul_apply, Q', D]; field_simp [hφx]; ring
  have h1_cont : ContinuousOn (fun x ↦ w x * v x ^ 2) (Icc a b) :=
    hw.mul (hv.continuousOn.pow 2)
  have h2_cont : ContinuousOn
      (fun x ↦ r x * v x ^ 2 - p x * derivWithin v (Icc a b) x ^ 2) (Icc a b) :=
    (hr.mul (hv.continuousOn.pow 2)).sub (hp.continuousOn.mul (hdv_cont.pow 2))
  have hD_cont : ContinuousOn D (Icc a b) :=
    hp.continuousOn.mul ((hdv_cont.sub ((hv.continuousOn.mul hdφ_cont).div
      hφ₀.contDiffOn.continuousOn fun x hx ↦ (hφ₀_pos x hx).ne')).pow 2)
  have hQ'_cont : ContinuousOn Q' (Icc a b) :=
    ((continuousOn_const.mul h1_cont).sub h2_cont).sub hD_cont
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hφ₀.lt.le hQ_deriv hQ'_cont
  have hi1 := h1_cont.intervalIntegrable_of_Icc (μ := volume) hφ₀.lt.le
  have hi2 := h2_cont.intervalIntegrable_of_Icc (μ := volume) hφ₀.lt.le
  have hiD := hD_cont.intervalIntegrable_of_Icc (μ := volume) hφ₀.lt.le
  have hsplit : (∫ x in a..b, Q' x) =
      lam₀ * (∫ x in a..b, w x * v x ^ 2) -
        (∫ x in a..b, (r x * v x ^ 2 - p x * derivWithin v (Icc a b) x ^ 2)) -
        ∫ x in a..b, D x := by
    have heq : Q' = fun x ↦
        (lam₀ * (w x * v x ^ 2) - (r x * v x ^ 2 - p x * derivWithin v (Icc a b) x ^ 2)) - D x :=
      rfl
    rw [heq, intervalIntegral.integral_sub ((hi1.const_mul lam₀).sub hi2) hiD,
      intervalIntegral.integral_sub (hi1.const_mul lam₀) hi2,
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have hφa : φ₀ a ≠ 0 := (hφ₀_pos a (left_mem_Icc.2 hφ₀.lt.le)).ne'
  have hφb : φ₀ b ≠ 0 := (hφ₀_pos b (right_mem_Icc.2 hφ₀.lt.le)).ne'
  have hQa : Q a = -(κa * v a ^ 2) := by
    dsimp only [Q]; rw [div_eq_iff hφa]; linear_combination v a ^ 2 * hφ₀.left_bc
  have hQb : Q b = κb * v b ^ 2 := by
    dsimp only [Q]; rw [div_eq_iff hφb]; linear_combination v b ^ 2 * hφ₀.right_bc
  rw [robinRayleighNumerator_apply]
  linarith

/-- **Picone variational maximization for any positive Robin eigenpair.** If `(lam₀, φ₀)` is a
Robin eigenpair with `φ₀ > 0` on `[a, b]` and `p > 0` on `[a, b]`, then for every `v` that is
`C^1` on `[a, b]`,
`robinRayleighNumerator p r a b κa κb v ≤ lam₀ * ∫ x in a..b, w x * v x ^ 2`. -/
theorem robinRayleighNumerator_le_of_pos_eigenpair
    {p r w φ₀ v : ℝ → ℝ} {a b κa κb lam₀ : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hφ₀ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₀ φ₀)
    (hφ₀_pos : ∀ x ∈ Icc a b, 0 < φ₀ x)
    (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    robinRayleighNumerator p r a b κa κb v ≤ lam₀ * ∫ x in a..b, w x * v x ^ 2 := by
  have hpic := robinRayleighNumerator_picone_eq hp hr hw hφ₀ hφ₀_pos hv
  have hnn : 0 ≤ ∫ x in a..b,
      p x * (derivWithin v (Icc a b) x -
        v x * derivWithin φ₀ (Icc a b) x / φ₀ x) ^ 2 :=
    intervalIntegral.integral_nonneg hφ₀.lt.le fun x hx ↦
      mul_nonneg (hp_pos x hx).le (sq_nonneg _)
  linarith

/-- **Spectral maximality of a positive Robin eigenpair.** If `(lam₀, φ₀)` is a Robin eigenpair
with `φ₀ > 0` on `[a, b]`, then every nontrivial Robin eigenpair `(lam, u)` (`∃ x ∈ Icc a b,
u x ≠ 0`) satisfies `lam ≤ lam₀`. -/
theorem robinEigenvalue_le_of_pos_eigenpair
    {p r w φ₀ u : ℝ → ℝ} {a b κa κb lam₀ lam : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (hφ₀ : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₀ φ₀)
    (hφ₀_pos : ∀ x ∈ Icc a b, 0 < φ₀ x)
    (hu : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0) :
    lam ≤ lam₀ := by
  have hle := robinRayleighNumerator_le_of_pos_eigenpair hp hr hw hp_pos hφ₀ hφ₀_pos
    (hu.contDiffOn.of_le (by norm_num))
  rw [hu.robinRayleighNumerator_eq hp hr hw] at hle
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hint_pos : 0 < ∫ x in a..b, w x * u x ^ 2 :=
    integral_pos_of_nonneg_continuousOn hu.lt (hw.mul (hu.contDiffOn.continuousOn.pow 2))
      (fun x hx ↦ mul_nonneg (hw_pos x hx).le (sq_nonneg _))
      hx₀ (mul_pos (hw_pos x₀ hx₀) (sq_pos_of_ne_zero hux₀))
  exact le_of_mul_le_mul_right hle hint_pos

end OrthogonalityAndPicone

end ODE
