module

public import PaperLib.Analysis.ODE.RobinSturmLiouville.Eigenpair
public import PaperLib.Analysis.ODE.RobinSturmLiouville.PruferShooting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Principal Eigenpair and Variational Theory of Regular Robin Sturm–Liouville Problems

This module defines the canonical principal (nodeless) eigenpair `(λ₀, φ₀)` of a regular
two-sided Robin Sturm–Liouville boundary value problem on `[a, b]` (`a < b`),
$$(p(x) u'(x))' + (r(x) - \lambda w(x)) u(x) = 0 \quad (x \in [a, b]),$$
$$p(a) u'(a) + \kappa_a u(a) = 0, \qquad p(b) u'(b) - \kappa_b u(b) = 0,$$
from `ODE.existsUnique_robinPrincipal_global`, together with its variational Rayleigh/Picone
maximization, integral positivity, quantitative short-interval lower bound, and closed-form
Neumann and hyperbolic-cosine Robin witnesses. All results hold under standard Lean axioms.

## Main declarations

* `ODE.robinPrincipalEigenvalue`, `ODE.robinPrincipalEigenvalue_def`,
  `ODE.robinPrincipalEigenfun`, `ODE.robinPrincipalEigenfun_def`: canonical principal eigenvalue
  and normalized strictly positive principal eigenfunction.
* `ODE.isRobinSturmLiouvilleEigenpair_robinPrincipal`, `ODE.robinPrincipalEigenfun_pos`,
  `ODE.integral_robinPrincipalEigenfun_sq`, `ODE.contDiffOn_robinPrincipalEigenfun`,
  `ODE.contDiffOn_three_robinPrincipalEigenfun`, `ODE.contDiff_two_robinPrincipalEigenfun`,
  `ODE.contDiff_three_robinPrincipalEigenfun`: eigenpair specification, strict positivity,
  weighted `L²` normalization, local `C²`/`C³` regularity, and global `C²(ℝ)`/`C³(ℝ)` regularity.
* `ODE.eq_robinPrincipalEigenvalue_of_pos_on_Ioo`,
  `ODE.eqOn_robinPrincipalEigenfun_of_pos_on_Ioo`,
  `ODE.le_robinPrincipalEigenvalue_of_nontrivial`:
  uniqueness among positive eigenpairs and spectral maximality over nontrivial Robin eigenpairs.
* `ODE.robinPrincipalEigenvalue_eq_rayleighNumerator`,
  `ODE.robinRayleighNumerator_le_robinPrincipalEigenvalue`,
  `ODE.robinRayleighNumerator_le_robinPrincipalEigenvalue_of_contDiff`,
  `ODE.integral_robinPrincipalEigenfun_eq`,
  `ODE.le_robinPrincipalEigenvalue_mul_integral_weight`,
  `ODE.div_integral_weight_le_robinPrincipalEigenvalue`,
  `ODE.robinPrincipalEigenvalue_pos`, `ODE.short_interval_le_robinPrincipalEigenvalue`:
  Rayleigh identity, Picone variational maximization, constant-test lower bound, strict
  positivity for dissipative Robin data, and quantitative short-interval blow-up bound.
* `ODE.isRobinSturmLiouvilleEigenpair_const_neumann`,
  `ODE.robinPrincipalEigenvalue_const_neumann`, `ODE.robinPrincipalEigenvalue_cosh_robin`,
  `ODE.not_isRobinSturmLiouvilleEigenpair_const_one`:
  closed-form Neumann and hyperbolic-cosine Robin witnesses and a negative non-eigenpair witness.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace ODE

/-! ### 1. Canonical Robin Principal Eigenpair, Global Smoothness, and Uniqueness -/

section PrincipalEigenpair

/-- Canonical **principal (nodeless) Robin Sturm–Liouville eigenvalue** `λ₀` for
`(p u')' + (r - λ w) u = 0` on `[a, b]` with boundary conditions `p(a) u'(a) + κa u(a) = 0`
and `p(b) u'(b) - κb u(b) = 0` (defined via `Classical.choose` when the regular hypotheses
hold, and `0` otherwise). -/
noncomputable def robinPrincipalEigenvalue (p r w : ℝ → ℝ) (a b κa κb : ℝ) : ℝ :=
  @dite ℝ
    (a < b ∧ ContDiffOn ℝ 1 p (Icc a b) ∧ ContinuousOn r (Icc a b) ∧
      ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧ (∀ x ∈ Icc a b, 0 < w x))
    (Classical.propDecidable _)
    (fun h ↦
      (existsUnique_robinPrincipal_global p r w h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2 κa κb).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `ODE.robinPrincipalEigenvalue`. -/
theorem robinPrincipalEigenvalue_def (p r w : ℝ → ℝ) (a b κa κb : ℝ) :
    robinPrincipalEigenvalue p r w a b κa κb =
      @dite ℝ
        (a < b ∧ ContDiffOn ℝ 1 p (Icc a b) ∧ ContinuousOn r (Icc a b) ∧
          ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧ (∀ x ∈ Icc a b, 0 < w x))
        (Classical.propDecidable _)
        (fun h ↦
          (existsUnique_robinPrincipal_global p r w h.1 h.2.1 h.2.2.1 h.2.2.2.1
            h.2.2.2.2.1 h.2.2.2.2.2 κa κb).choose)
        (fun _ ↦ 0) := by rfl

/-- Canonical normalized positive **principal Robin Sturm–Liouville eigenfunction** `φ₀ : ℝ → ℝ`,
extracted from `ODE.existsUnique_robinPrincipal_global` so that `φ₀` is globally `C²(ℝ)` whenever
`p` is globally `C¹(ℝ)` with `p > 0` on `ℝ` (and `0` outside regular hypotheses). -/
noncomputable def robinPrincipalEigenfun (p r w : ℝ → ℝ) (a b κa κb : ℝ) (x : ℝ) : ℝ :=
  @dite ℝ
    (a < b ∧ ContDiffOn ℝ 1 p (Icc a b) ∧ ContinuousOn r (Icc a b) ∧
      ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧ (∀ x ∈ Icc a b, 0 < w x))
    (Classical.propDecidable _)
    (fun h ↦
      (existsUnique_robinPrincipal_global p r w h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2 κa κb).choose_spec.1.choose x)
    (fun _ ↦ 0)

/-- Definitional unfolding of `ODE.robinPrincipalEigenfun`. -/
theorem robinPrincipalEigenfun_def (p r w : ℝ → ℝ) (a b κa κb : ℝ) :
    robinPrincipalEigenfun p r w a b κa κb = fun x ↦
      @dite ℝ
        (a < b ∧ ContDiffOn ℝ 1 p (Icc a b) ∧ ContinuousOn r (Icc a b) ∧
          ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧ (∀ x ∈ Icc a b, 0 < w x))
        (Classical.propDecidable _)
        (fun h ↦
          (existsUnique_robinPrincipal_global p r w h.1 h.2.1 h.2.2.1 h.2.2.2.1
            h.2.2.2.2.1 h.2.2.2.2.2 κa κb).choose_spec.1.choose x)
        (fun _ ↦ 0) := by rfl

private lemma robinPrincipal_spec
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    let lam₀ := robinPrincipalEigenvalue p r w a b κa κb
    let φ₀ := robinPrincipalEigenfun p r w a b κa κb
    IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₀ φ₀ ∧
    (∀ x ∈ Icc a b, 0 < φ₀ x) ∧
    (∫ x in a..b, w x * φ₀ x ^ 2 = 1) ∧
    ((ContDiff ℝ 1 p ∧ ∀ x : ℝ, 0 < p x) → ContDiff ℝ 2 φ₀) ∧
    ((ContDiff ℝ 2 p ∧ ContDiff ℝ 1 r ∧ ContDiff ℝ 1 w ∧ ∀ x : ℝ, 0 < p x) →
      ContDiff ℝ 3 φ₀) := by
  have hcond : a < b ∧ ContDiffOn ℝ 1 p (Icc a b) ∧ ContinuousOn r (Icc a b) ∧
      ContinuousOn w (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧ (∀ x ∈ Icc a b, 0 < w x) :=
    ⟨hab, hp, hr, hw, hp_pos, hw_pos⟩
  have hlam : robinPrincipalEigenvalue p r w a b κa κb =
      (existsUnique_robinPrincipal_global p r w hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        hcond.2.2.2.2.1 hcond.2.2.2.2.2 κa κb).choose := by
    rw [robinPrincipalEigenvalue_def]
    exact dite_eq_left hcond
  have hfun : robinPrincipalEigenfun p r w a b κa κb =
      (existsUnique_robinPrincipal_global p r w hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        hcond.2.2.2.2.1 hcond.2.2.2.2.2 κa κb).choose_spec.1.choose := by
    ext x
    rw [robinPrincipalEigenfun_def]
    exact dite_eq_left hcond
  dsimp only
  rw [hlam, hfun]
  exact (existsUnique_robinPrincipal_global p r w hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
    hcond.2.2.2.2.1 hcond.2.2.2.2.2 κa κb).choose_spec.1.choose_spec

/-- **Existence and specification of the canonical principal Robin eigenpair.** Under regular
Sturm–Liouville hypotheses `a < b`, `p ∈ C¹([a, b])`, `r, w ∈ C⁰([a, b])`, `p > 0`, `w > 0`,
`(robinPrincipalEigenvalue, robinPrincipalEigenfun)` is a Robin Sturm–Liouville eigenpair. -/
theorem isRobinSturmLiouvilleEigenpair_robinPrincipal
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    IsRobinSturmLiouvilleEigenpair p r w a b κa κb
      (robinPrincipalEigenvalue p r w a b κa κb)
      (robinPrincipalEigenfun p r w a b κa κb) :=
  (robinPrincipal_spec hab hp hr hw hp_pos hw_pos).1

/-- Strict positivity of `ODE.robinPrincipalEigenfun` everywhere on `[a, b]`. -/
theorem robinPrincipalEigenfun_pos
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    ∀ x ∈ Icc a b, 0 < robinPrincipalEigenfun p r w a b κa κb x :=
  (robinPrincipal_spec hab hp hr hw hp_pos hw_pos).2.1

/-- Weighted $L^2$ normalization `∫ x in a..b, w(x) φ₀(x)^2 = 1` of
`ODE.robinPrincipalEigenfun`. -/
theorem integral_robinPrincipalEigenfun_sq
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    ∫ x in a..b, w x * robinPrincipalEigenfun p r w a b κa κb x ^ 2 = 1 :=
  (robinPrincipal_spec hab hp hr hw hp_pos hw_pos).2.2.1

/-- `C²([a, b])` regularity of `ODE.robinPrincipalEigenfun`. -/
theorem contDiffOn_robinPrincipalEigenfun
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    ContDiffOn ℝ 2 (robinPrincipalEigenfun p r w a b κa κb) (Icc a b) :=
  (isRobinSturmLiouvilleEigenpair_robinPrincipal hab hp hr hw hp_pos hw_pos).contDiffOn

/-- Higher `C³([a, b])` regularity of `ODE.robinPrincipalEigenfun` when `p` is `C²([a, b])` and
`r, w` are `C¹([a, b])`. -/
theorem contDiffOn_three_robinPrincipalEigenfun
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hr : ContDiffOn ℝ 1 r (Icc a b))
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    ContDiffOn ℝ 3 (robinPrincipalEigenfun p r w a b κa κb) (Icc a b) :=
  (isRobinSturmLiouvilleEigenpair_robinPrincipal hab (hp.of_le (by norm_num))
    hr.continuousOn hw.continuousOn hp_pos hw_pos).contDiffOn_three hp hr hw hp_pos

/-- Global `C²(ℝ)` regularity of `ODE.robinPrincipalEigenfun` when `p` is globally `C¹(ℝ)` with
`0 < p` everywhere on `ℝ` and `r, w` are continuous on `[a, b]`. -/
theorem contDiff_two_robinPrincipalEigenfun
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiff ℝ 1 p) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x : ℝ, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    ContDiff ℝ 2 (robinPrincipalEigenfun p r w a b κa κb) :=
  (robinPrincipal_spec hab hp.contDiffOn hr hw (fun x _ ↦ hp_pos x) hw_pos).2.2.2.1
    ⟨hp, hp_pos⟩

/-- Global `C³(ℝ)` regularity of `ODE.robinPrincipalEigenfun` when `p` is globally `C²(ℝ)` with
`0 < p` everywhere on `ℝ` and `r, w` are globally `C¹(ℝ)`. -/
theorem contDiff_three_robinPrincipalEigenfun
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiff ℝ 2 p) (hr : ContDiff ℝ 1 r) (hw : ContDiff ℝ 1 w)
    (hp_pos : ∀ x : ℝ, 0 < p x) (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    ContDiff ℝ 3 (robinPrincipalEigenfun p r w a b κa κb) :=
  (robinPrincipal_spec hab (hp.of_le (by norm_num)).contDiffOn
    hr.continuous.continuousOn hw.continuous.continuousOn
    (fun x _ ↦ hp_pos x) hw_pos).2.2.2.2 ⟨hp, hr, hw, hp_pos⟩

/-- **Uniqueness of the principal Robin eigenvalue.** Any Robin eigenpair `(lam, u)` with `u > 0`
on `(a, b)` satisfies `lam = robinPrincipalEigenvalue p r w a b κa κb`. -/
theorem eq_robinPrincipalEigenvalue_of_pos_on_Ioo
    {p r w u : ℝ → ℝ} {a b κa κb lam : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (hu : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hu_pos : ∀ x ∈ Ioo a b, 0 < u x) :
    lam = robinPrincipalEigenvalue p r w a b κa κb :=
  robinEigenpair_eq_of_pos_on_Ioo hp hw hw_pos hu
    (isRobinSturmLiouvilleEigenpair_robinPrincipal hu.lt hp hr hw hp_pos hw_pos)
    hu_pos
    fun x hx ↦ robinPrincipalEigenfun_pos hu.lt hp hr hw hp_pos hw_pos x (Ioo_subset_Icc_self hx)

/-- **Uniqueness of the normalized positive principal Robin eigenfunction.** Any Robin eigenpair
`(lam, u)` with `u > 0` on `(a, b)` and `∫ x in a..b, w x * u x ^ 2 = 1` agrees on `[a, b]`
with `ODE.robinPrincipalEigenfun p r w a b κa κb`. -/
theorem eqOn_robinPrincipalEigenfun_of_pos_on_Ioo
    {p r w u : ℝ → ℝ} {a b κa κb lam : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (hu : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hu_pos : ∀ x ∈ Ioo a b, 0 < u x)
    (hnorm : ∫ x in a..b, w x * u x ^ 2 = 1) :
    EqOn u (robinPrincipalEigenfun p r w a b κa κb) (Icc a b) :=
  robinEigenpair_eqOn_of_pos_on_Ioo hp hw hp_pos hw_pos hu
    (isRobinSturmLiouvilleEigenpair_robinPrincipal hu.lt hp hr hw hp_pos hw_pos)
    hu_pos
    (fun x hx ↦
      robinPrincipalEigenfun_pos hu.lt hp hr hw hp_pos hw_pos x (Ioo_subset_Icc_self hx))
    hnorm
    (integral_robinPrincipalEigenfun_sq hu.lt hp hr hw hp_pos hw_pos)

/-- **Spectral maximality of `ODE.robinPrincipalEigenvalue`.** Every nontrivial Robin eigenpair
`(lam, u)` satisfies `lam ≤ robinPrincipalEigenvalue p r w a b κa κb`. -/
theorem le_robinPrincipalEigenvalue_of_nontrivial
    {p r w u : ℝ → ℝ} {a b κa κb lam : ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (hu : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0) :
    lam ≤ robinPrincipalEigenvalue p r w a b κa κb :=
  robinEigenvalue_le_of_pos_eigenpair hp hr hw hp_pos hw_pos
    (isRobinSturmLiouvilleEigenpair_robinPrincipal hu.lt hp hr hw hp_pos hw_pos)
    (robinPrincipalEigenfun_pos hu.lt hp hr hw hp_pos hw_pos) hu hne

end PrincipalEigenpair

/-! ### 2. Rayleigh Identity, Picone Maximization, Positivity, and Short-Interval Bound -/

section VariationalAndPositivity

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

/-- **Principal Robin Rayleigh identity.** `robinPrincipalEigenvalue` equals the Robin Rayleigh
numerator evaluated on the normalized principal eigenfunction `robinPrincipalEigenfun`. -/
theorem robinPrincipalEigenvalue_eq_rayleighNumerator
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    robinPrincipalEigenvalue p r w a b κa κb =
      robinRayleighNumerator p r a b κa κb (robinPrincipalEigenfun p r w a b κa κb) := by
  have h := (isRobinSturmLiouvilleEigenpair_robinPrincipal
    (κa := κa) (κb := κb) hab hp hr hw hp_pos hw_pos).robinRayleighNumerator_eq hp hr hw
  rw [integral_robinPrincipalEigenfun_sq (κa := κa) (κb := κb) hab hp hr hw hp_pos hw_pos,
    mul_one] at h
  exact h.symm

/-- **Picone variational maximization for `ODE.robinPrincipalEigenvalue`.** For every `v` that is
`C^1([a, b])`, `robinRayleighNumerator p r a b κa κb v ≤ robinPrincipalEigenvalue * ∫ w v^2`. -/
theorem robinRayleighNumerator_le_robinPrincipalEigenvalue
    {p r w v : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    robinRayleighNumerator p r a b κa κb v ≤
      robinPrincipalEigenvalue p r w a b κa κb * ∫ x in a..b, w x * v x ^ 2 :=
  robinRayleighNumerator_le_of_pos_eigenpair hp hr hw hp_pos
    (isRobinSturmLiouvilleEigenpair_robinPrincipal hab hp hr hw hp_pos hw_pos)
    (robinPrincipalEigenfun_pos hab hp hr hw hp_pos hw_pos) hv

/-- Global-`deriv` form of Picone variational maximization for `v : ℝ → ℝ` with
`ContDiff ℝ 1 v`. -/
theorem robinRayleighNumerator_le_robinPrincipalEigenvalue_of_contDiff
    {p r w v : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) (hv : ContDiff ℝ 1 v) :
    κa * v a ^ 2 + κb * v b ^ 2 + ∫ x in a..b, (r x * v x ^ 2 - p x * deriv v x ^ 2) ≤
      robinPrincipalEigenvalue p r w a b κa κb * ∫ x in a..b, w x * v x ^ 2 := by
  rw [← robinRayleighNumerator_eq_deriv p r hab.le κa κb v]
  exact robinRayleighNumerator_le_robinPrincipalEigenvalue hab hp hr hw hp_pos hw_pos
    hv.contDiffOn

/-- Integrated eigenpair balance for `(robinPrincipalEigenvalue, robinPrincipalEigenfun)`. -/
theorem integral_robinPrincipalEigenfun_eq
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    let lam₀ := robinPrincipalEigenvalue p r w a b κa κb
    let φ₀ := robinPrincipalEigenfun p r w a b κa κb
    κa * φ₀ a + κb * φ₀ b + (∫ x in a..b, r x * φ₀ x) = lam₀ * ∫ x in a..b, w x * φ₀ x :=
  (isRobinSturmLiouvilleEigenpair_robinPrincipal hab hp hr hw hp_pos hw_pos).integral_eq hp hr hw

/-- **Constant-test lower bound** (from Picone maximization at `v ≡ 1`):
`κa + κb + ∫ x in a..b, r x ≤ robinPrincipalEigenvalue p r w a b κa κb * ∫ x in a..b, w x`. -/
theorem le_robinPrincipalEigenvalue_mul_integral_weight
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    κa + κb + (∫ x in a..b, r x) ≤
      robinPrincipalEigenvalue p r w a b κa κb * ∫ x in a..b, w x := by
  have h := robinRayleighNumerator_le_robinPrincipalEigenvalue_of_contDiff
    (κa := κa) (κb := κb) hab hp hr hw hp_pos hw_pos (v := fun _ ↦ 1) contDiff_const
  simpa only [one_pow, mul_one, deriv_const', zero_pow two_ne_zero, mul_zero, sub_zero] using h

/-- **Explicit quotient lower bound** on `ODE.robinPrincipalEigenvalue`:
`(κa + κb + ∫ x in a..b, r x) / (∫ x in a..b, w x) ≤ robinPrincipalEigenvalue`. -/
theorem div_integral_weight_le_robinPrincipalEigenvalue
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) :
    (κa + κb + (∫ x in a..b, r x)) / (∫ x in a..b, w x) ≤
      robinPrincipalEigenvalue p r w a b κa κb := by
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hw_int_pos : 0 < ∫ x in a..b, w x :=
    integral_pos_of_nonneg_continuousOn hab hw (fun x hx ↦ (hw_pos x hx).le)
      hmid (hw_pos _ hmid)
  exact (div_le_iff₀ hw_int_pos).2
    (le_robinPrincipalEigenvalue_mul_integral_weight hab hp hr hw hp_pos hw_pos)

/-- **Strict positivity of the principal Robin eigenvalue** when `0 < κa + κb` and `r ≥ 0` on
`[a, b]`. -/
theorem robinPrincipalEigenvalue_pos
    {p r w : ℝ → ℝ} {a b κa κb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (hκ : 0 < κa + κb) (hr_nn : ∀ x ∈ Icc a b, 0 ≤ r x) :
    0 < robinPrincipalEigenvalue p r w a b κa κb := by
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hw_int_pos : 0 < ∫ x in a..b, w x :=
    integral_pos_of_nonneg_continuousOn hab hw (fun x hx ↦ (hw_pos x hx).le)
      hmid (hw_pos _ hmid)
  have hr_int_nn : 0 ≤ ∫ x in a..b, r x :=
    intervalIntegral.integral_nonneg hab.le hr_nn
  have hnum_pos : 0 < κa + κb + ∫ x in a..b, r x := by linarith
  exact lt_of_lt_of_le (div_pos hnum_pos hw_int_pos)
    (div_integral_weight_le_robinPrincipalEigenvalue hab hp hr hw hp_pos hw_pos)

/-- **Quantitative short-interval blow-up lower bound**: whenever `0 < κa + κb`, `0 ≤ r` on
`[a, b]`, and `w ≤ wmax` on `[a, b]`,
`(κa + κb) / ((b - a) * wmax) ≤ robinPrincipalEigenvalue p r w a b κa κb`, which diverges to
`+∞` as `b - a → 0⁺`. -/
theorem short_interval_le_robinPrincipalEigenvalue
    {p r w : ℝ → ℝ} {a b κa κb wmax : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x)
    (hκ : 0 < κa + κb) (hr_nn : ∀ x ∈ Icc a b, 0 ≤ r x)
    (hw_le : ∀ x ∈ Icc a b, w x ≤ wmax) :
    (κa + κb) / ((b - a) * wmax) ≤ robinPrincipalEigenvalue p r w a b κa κb := by
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hw_int_pos : 0 < ∫ x in a..b, w x :=
    integral_pos_of_nonneg_continuousOn hab hw (fun x hx ↦ (hw_pos x hx).le)
      hmid (hw_pos _ hmid)
  have hw_int_le : (∫ x in a..b, w x) ≤ (b - a) * wmax := by
    have hle := intervalIntegral.integral_mono_on hab.le
      (hw.intervalIntegrable_of_Icc hab.le) (intervalIntegrable_const (μ := volume)) hw_le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hr_int_nn : 0 ≤ ∫ x in a..b, r x :=
    intervalIntegral.integral_nonneg hab.le hr_nn
  have hquot1 : (κa + κb) / ((b - a) * wmax) ≤ (κa + κb) / (∫ x in a..b, w x) :=
    div_le_div_of_nonneg_left hκ.le hw_int_pos hw_int_le
  have hquot2 : (κa + κb) / (∫ x in a..b, w x) ≤
      (κa + κb + ∫ x in a..b, r x) / (∫ x in a..b, w x) :=
    div_le_div_of_nonneg_right (by linarith) hw_int_pos.le
  exact (hquot1.trans hquot2).trans
    (div_integral_weight_le_robinPrincipalEigenvalue hab hp hr hw hp_pos hw_pos)

end VariationalAndPositivity

/-! ### 3. Closed-Form Positive and Negative Witnesses -/

section Witnesses

/-- Closed-form constant-potential Neumann eigenpair `(c, fun _ ↦ 1)` on `[a, b]` (`a < b`). -/
theorem isRobinSturmLiouvilleEigenpair_const_neumann {a b c : ℝ} (hab : a < b) :
    IsRobinSturmLiouvilleEigenpair (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ 1) a b 0 0 c
      (fun _ ↦ 1) := by
  rw [isRobinSturmLiouvilleEigenpair_iff_deriv hab contDiff_const contDiff_const]
  refine ⟨fun _ _ ↦ ?_, ?_, ?_⟩
  · simp [deriv_const']
  · simp [deriv_const']
  · simp [deriv_const']

/-- Exact closed-form evaluation of `ODE.robinPrincipalEigenvalue` for the constant-coefficient
Neumann problem (`p = 1`, `r = c`, `w = 1`, `κa = κb = 0`): `robinPrincipalEigenvalue = c`. -/
theorem robinPrincipalEigenvalue_const_neumann {a b c : ℝ} (hab : a < b) :
    robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ 1) a b 0 0 = c := by
  symm
  exact eq_robinPrincipalEigenvalue_of_pos_on_Ioo contDiffOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    (isRobinSturmLiouvilleEigenpair_const_neumann hab) fun _ _ ↦ zero_lt_one

/-- Exact closed-form symmetric hyperbolic-cosine Robin witness on `[-1, 1]` with `p = 1`,
`r = 0`, `w = 1`, and `κa = κb = Real.tanh 1` (eigenvalue `1`, eigenfunction `Real.cosh`). -/
theorem robinPrincipalEigenvalue_cosh_robin :
    robinPrincipalEigenvalue (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      (-1) 1 (Real.tanh 1) (Real.tanh 1) = 1 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hc2 : ContDiff ℝ 2 Real.cosh := Real.contDiff_cosh
  have heig : IsRobinSturmLiouvilleEigenpair (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      (-1) 1 (Real.tanh 1) (Real.tanh 1) 1 Real.cosh := by
    rw [isRobinSturmLiouvilleEigenpair_iff_deriv hab contDiff_const hc2]
    have hd_eq : (fun y ↦ (1 : ℝ) * deriv Real.cosh y) = Real.sinh := by
      ext y; rw [one_mul, (Real.hasDerivAt_cosh y).deriv]
    refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
    · rw [hd_eq, (Real.hasDerivAt_sinh x).deriv]; ring
    · rw [one_mul, (Real.hasDerivAt_cosh (-1)).deriv, Real.sinh_neg, Real.cosh_neg,
        Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos 1).ne']; ring
    · rw [one_mul, (Real.hasDerivAt_cosh 1).deriv, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos 1).ne']; ring
  symm
  exact eq_robinPrincipalEigenvalue_of_pos_on_Ioo contDiffOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    heig fun x _ ↦ Real.cosh_pos x

/-- Negative witness: `u ≡ 1` is not a Robin eigenpair on `[0, 1]` for `p = 1`, `r = 0`,
`w = 1`, `κa = κb = 0`, and `λ = 1`. -/
theorem not_isRobinSturmLiouvilleEigenpair_const_one :
    ¬ IsRobinSturmLiouvilleEigenpair (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 0 1 0 0 1
      (fun _ ↦ 1) := by
  intro h
  rw [isRobinSturmLiouvilleEigenpair_iff_deriv (by norm_num) contDiff_const contDiff_const] at h
  have h0 := h.1 0 ⟨le_rfl, zero_le_one⟩
  simp [deriv_const'] at h0

end Witnesses

end ODE
