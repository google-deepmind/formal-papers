module

public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Invariance
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Meromorphic.Basic

/-!
# The Holomorphic Fixed-Point Index and Global Residue Relations

At an isolated fixed point $z_0 \in \mathbb{C}$ of a holomorphic germ $f \colon \mathbb{C} \to
\mathbb{C}$, the meromorphic differential $(z - f(z))^{-1}\,\mathrm{d}z$ carries the holomorphic
fixed-point index $\iota(f, z_0) = \mathrm{Res}_{z = z_0}((z - f(z))^{-1})$. This module develops
the local and global theory of $\iota(f, z_0)$:

- isolated holomorphic fixed points, punctured isolation, finite positive contact order, and small
  circle integral representations via Cauchy's residue theorem;
- evaluation $\iota(f, z_0) = (1 - f'(z_0))^{-1}$ at simple fixed points ($f'(z_0) \ne 1$),
  specialization $\iota(f, z_0) = 1$ at superattracting fixed points, the real-part identity for
  $(1 - w)^{-1}$, and the real-part trichotomy around $1 / 2$ characterizing attracting,
  indifferent, and repelling fixed points;
- parabolic residue formulas $\iota(f, z_0) = a_3 / a_2^2$ for multiplicity-$2$ jets and
  $\iota(f, z_0) = \beta$ for prepared multiplicity-$(\nu + 1)$ normal-form jets;
- local biholomorphic conjugacy invariance $\iota(g, \varphi(z_0)) = \iota(f, z_0)$ across all
  isolated holomorphic fixed points (including parabolic fixed points of arbitrary multiplicity) via
  small-shift morsification;
- the global polynomial fixed-point formula $\sum_{z \in \mathrm{Fix}(P)} \iota(P, z) = 0$ for
  $\deg(P) \ge 2$, its simple-fixed-point specialization, the fixed-point dichotomy (every complex
  polynomial of degree at least $2$ has either a repelling fixed point or a fixed point of
  multiplier $1$), and quadratic/cubic witnesses.

## Main declarations

- `Dynamics.IsIsolatedHolomorphicFixedPt`, `Dynamics.holomorphicFixedPtIndex`: isolated holomorphic
  fixed points and the residue invariant $\iota(f, z_0)$.
- `Dynamics.IsIsolatedHolomorphicFixedPt.eventually_eq_circleIntegral`,
  `Dynamics.holomorphicFixedPtIndex_of_deriv_ne_one`,
  `Dynamics.IsSuperattractingFixedPt.holomorphicFixedPtIndex_eq_one`: contour integral
  representation and simple/superattracting index formulas.
- `Complex.re_inv_one_sub`,
  `Dynamics.isAttractingFixedPt_iff_one_half_lt_re_holomorphicFixedPtIndex`,
  `Dynamics.isIndifferentFixedPt_iff_re_holomorphicFixedPtIndex_eq_one_half`,
  `Dynamics.isRepellingFixedPt_iff_re_holomorphicFixedPtIndex_lt_one_half`: multiplier real-part
  identity and dynamical trichotomy.
- `Dynamics.holomorphicFixedPtIndex_of_parabolic_jet_two`,
  `Dynamics.holomorphicFixedPtIndex_of_parabolic_normalForm`: parabolic residue formulas.
- `Dynamics.IsIsolatedHolomorphicFixedPt.of_eventuallyEq_comp`,
  `Dynamics.holomorphicFixedPtIndex_eq_of_eventuallyEq_comp`: local biholomorphic conjugacy
  invariance.
- `Polynomial.fixedPointFinset`, `Polynomial.sum_holomorphicFixedPtIndex_fixedPointFinset_eq_zero`,
  `Polynomial.card_fixedPointFinset_eq_natDegree`,
  `Polynomial.sum_inv_one_sub_derivative_fixedPointFinset_eq_zero`,
  `Polynomial.exists_isRepellingFixedPt_or_isFixedPt_and_derivative_eq_one`: global polynomial
  residue formula and fixed-point dichotomy.

## References

* Mohd Vaseem, *Real non-attractive fixed point conjecture for complex harmonic functions*,
  arXiv:2507.18414 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology Metric Complex
open scoped Polynomial Real

namespace Complex

/-- For every $w \in \mathbb{C} \setminus \{1\}$,
$\mathrm{Re}((1 - w)^{-1}) = \frac{1}{2} + \frac{1 - \lVert w \rVert^2}{2 \lVert 1 - w \rVert^2}$.
-/
theorem re_inv_one_sub {w : ℂ} (hw : w ≠ 1) :
    ((1 - w)⁻¹).re = 1 / 2 + (1 - ‖w‖ ^ 2) / (2 * ‖1 - w‖ ^ 2) := by
  have hne : normSq (1 - w) ≠ 0 := (normSq_pos.mpr (sub_ne_zero.mpr hw.symm)).ne'
  rw [Complex.inv_re, ← normSq_eq_norm_sq w, ← normSq_eq_norm_sq (1 - w)]
  have hexp : normSq (1 - w) = 1 - 2 * w.re + normSq w := by
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
  simp only [sub_re, one_re]; field_simp [hne]; linear_combination -hexp

end Complex

namespace Dynamics

section DefsAndBasic

/-- A point $z_0 \in \mathbb{C}$ is an isolated holomorphic fixed point of
$f \colon \mathbb{C} \to \mathbb{C}$ if $f$ is analytic at $z_0$, fixes $z_0$, and does not agree
with the identity map on any neighborhood of $z_0$. -/
def IsIsolatedHolomorphicFixedPt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ Function.IsFixedPt f z₀ ∧ ¬ (f =ᶠ[𝓝 z₀] id)

/-- Definitional equality expanding `Dynamics.IsIsolatedHolomorphicFixedPt f z₀`. -/
lemma isIsolatedHolomorphicFixedPt_def (f : ℂ → ℂ) (z₀ : ℂ) :
    IsIsolatedHolomorphicFixedPt f z₀ =
      (AnalyticAt ℂ f z₀ ∧ Function.IsFixedPt f z₀ ∧ ¬ (f =ᶠ[𝓝 z₀] id)) := rfl

/-- Simp characterization of `Dynamics.IsIsolatedHolomorphicFixedPt f z₀`. -/
@[simp, grind =] lemma isIsolatedHolomorphicFixedPt_iff {f : ℂ → ℂ} {z₀ : ℂ} :
    IsIsolatedHolomorphicFixedPt f z₀ ↔
      AnalyticAt ℂ f z₀ ∧ Function.IsFixedPt f z₀ ∧ ¬ (f =ᶠ[𝓝 z₀] id) := Iff.rfl

/-- A map with an isolated holomorphic fixed point at $z_0$ is analytic at $z_0$. -/
lemma IsIsolatedHolomorphicFixedPt.analyticAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) : AnalyticAt ℂ f z₀ := hf.1

/-- An isolated holomorphic fixed point $z_0$ of $f$ satisfies $f(z_0) = z_0$. -/
lemma IsIsolatedHolomorphicFixedPt.isFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) : Function.IsFixedPt f z₀ := hf.2.1

/-- A map with an isolated holomorphic fixed point at $z_0$ is not eventually equal to the
identity near $z_0$. -/
lemma IsIsolatedHolomorphicFixedPt.not_eventuallyEq_id {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) : ¬ (f =ᶠ[𝓝 z₀] id) := hf.2.2

/-- Local germ congruence for `Dynamics.IsIsolatedHolomorphicFixedPt`. -/
theorem IsIsolatedHolomorphicFixedPt.congr {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ}
    (hf₁ : IsIsolatedHolomorphicFixedPt f₁ z₀) (heq : f₁ =ᶠ[𝓝 z₀] f₂) :
    IsIsolatedHolomorphicFixedPt f₂ z₀ :=
  ⟨hf₁.analyticAt.congr heq, heq.self_of_nhds.symm.trans hf₁.isFixedPt.eq,
    fun hid ↦ hf₁.not_eventuallyEq_id (heq.trans hid)⟩

/-- Local germ equivalence for `Dynamics.IsIsolatedHolomorphicFixedPt`. -/
theorem isIsolatedHolomorphicFixedPt_congr {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ} (heq : f₁ =ᶠ[𝓝 z₀] f₂) :
    IsIsolatedHolomorphicFixedPt f₁ z₀ ↔ IsIsolatedHolomorphicFixedPt f₂ z₀ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- An isolated holomorphic fixed point satisfies $f(z) \ne z$ on a punctured neighborhood of
$z_0$. -/
theorem IsIsolatedHolomorphicFixedPt.eventually_ne_id_nhdsNE {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ z := by
  rcases (analyticAt_id.sub hf.analyticAt).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact absurd (h0.mono fun _ hz ↦ (sub_eq_zero.mp hz).symm) hf.not_eventuallyEq_id
  · exact hne.mono fun _ hz hfz ↦ hz (sub_eq_zero.mpr hfz.symm)

/-- At an isolated holomorphic fixed point $z_0$ of $f$, the displacement $z \mapsto z - f(z)$ has
a finite positive analytic order of vanishing at $z_0$. -/
theorem IsIsolatedHolomorphicFixedPt.exists_pos_analyticOrderAt_sub {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) :
    ∃ m : ℕ, 0 < m ∧ analyticOrderAt (fun z ↦ z - f z) z₀ = m := by
  have hsub : AnalyticAt ℂ (fun z ↦ z - f z) z₀ := analyticAt_id.sub hf.analyticAt
  have hne_top : analyticOrderAt (fun z ↦ z - f z) z₀ ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    exact fun h0 ↦ hf.not_eventuallyEq_id (h0.mono fun _ hz ↦ (sub_eq_zero.mp hz).symm)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact absurd (sub_eq_zero.mpr hf.isFixedPt.eq.symm) (hsub.analyticOrderAt_eq_zero.mp hm.symm)
  · exact ⟨m, hpos, hm.symm⟩

/-- The holomorphic fixed-point index $\iota(f, z_0) := \mathrm{Res}_{z = z_0}((z - f(z))^{-1})$
of $f \colon \mathbb{C} \to \mathbb{C}$ at $z_0 \in \mathbb{C}$. -/
noncomputable def holomorphicFixedPtIndex (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  TauCeti.Contour.residue (fun z ↦ (z - f z)⁻¹) z₀

/-- Definitional equality expanding `Dynamics.holomorphicFixedPtIndex f z₀`. -/
lemma holomorphicFixedPtIndex_def (f : ℂ → ℂ) (z₀ : ℂ) :
    holomorphicFixedPtIndex f z₀ = TauCeti.Contour.residue (fun z ↦ (z - f z)⁻¹) z₀ := rfl

/-- Punctured-neighborhood congruence for `Dynamics.holomorphicFixedPtIndex`. -/
theorem holomorphicFixedPtIndex_congr_nhdsNE {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ}
    (h : f₁ =ᶠ[𝓝[≠] z₀] f₂) :
    holomorphicFixedPtIndex f₁ z₀ = holomorphicFixedPtIndex f₂ z₀ :=
  TauCeti.Contour.residue_congr_nhdsNE (h.mono fun _ hz ↦ by dsimp only; rw [hz])

/-- Neighborhood congruence for `Dynamics.holomorphicFixedPtIndex`. -/
theorem holomorphicFixedPtIndex_congr {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ} (h : f₁ =ᶠ[𝓝 z₀] f₂) :
    holomorphicFixedPtIndex f₁ z₀ = holomorphicFixedPtIndex f₂ z₀ :=
  holomorphicFixedPtIndex_congr_nhdsNE (h.filter_mono nhdsWithin_le_nhds)

end DefsAndBasic

section CircleSimpleAndParabolic

private lemma residue_inv_sub_circleIntegral {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (hS : (S : Set ℂ) ⊆ ball c R) (hf : ∀ z ∈ closedBall c R, AnalyticAt ℂ f z)
    (hzero : ∀ z ∈ closedBall c R, z - f z = 0 → z ∈ S) :
    (∑ z ∈ S, TauCeti.Contour.residue (fun w ↦ (w - f w)⁻¹) z) =
      (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), (z - f z)⁻¹ := by
  have hmero : MeromorphicOn (fun z ↦ (z - f z)⁻¹) (closedBall c R) :=
    fun z hz ↦ ((analyticAt_id.sub (hf z hz)).meromorphicAt).fun_inv
  have hsupp : ∀ z ∈ closedBall c R,
      meromorphicOrderAt (fun w ↦ (w - f w)⁻¹) z < 0 → z ∈ S := by
    intro z hz hord
    refine hzero z hz ?_
    by_contra hne0
    have han : AnalyticAt ℂ (fun w ↦ (w - f w)⁻¹) z := (analyticAt_id.sub (hf z hz)).inv hne0
    exact absurd hord (not_lt.mpr han.meromorphicOrderAt_nonneg)
  have hthm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hR S hmero hS hsupp
  have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [hthm, inv_mul_cancel_left₀ h2pi_ne]

/-- If $f$ is analytic at $z_0$ and $f(z_0) \ne z_0$, then $\iota(f, z_0) = 0$. -/
theorem holomorphicFixedPtIndex_of_not_isFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : ¬ Function.IsFixedPt f z₀) :
    holomorphicFixedPtIndex f z₀ = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt
    ((analyticAt_id.sub hf).inv (sub_ne_zero.mpr (Ne.symm hfix)))

/-- At an isolated holomorphic fixed point $z_0$ of $f$, $z \mapsto (z - f(z))^{-1}$ is meromorphic
at $z_0$. -/
theorem IsIsolatedHolomorphicFixedPt.meromorphicAt_inv_sub {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) :
    MeromorphicAt (fun z ↦ (z - f z)⁻¹) z₀ :=
  ((analyticAt_id.sub hf.analyticAt).meromorphicAt).fun_inv

/-- At an isolated holomorphic fixed point $z_0$ of $f$, $z \mapsto (z - f(z))^{-1}$ has strictly
negative meromorphic order at $z_0$. -/
theorem IsIsolatedHolomorphicFixedPt.meromorphicOrderAt_inv_sub_lt_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) :
    meromorphicOrderAt (fun z ↦ (z - f z)⁻¹) z₀ < 0 := by
  obtain ⟨m, hm_pos, hm_ord⟩ := hf.exists_pos_analyticOrderAt_sub
  have hsub : AnalyticAt ℂ (fun z ↦ z - f z) z₀ := analyticAt_id.sub hf.analyticAt
  have hm_mero : meromorphicOrderAt (fun z ↦ z - f z) z₀ = ((m : ℤ) : WithTop ℤ) := by
    rw [hsub.meromorphicOrderAt_eq, hm_ord]; simp
  rw [fun_meromorphicOrderAt_inv, hm_mero]
  change ((- (m : ℤ) : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
  rw [WithTop.coe_lt_coe]; omega

/-- For all sufficiently small radii $\rho > 0$ around an isolated holomorphic fixed point $z_0$,
$\iota(f, z_0) = (2 \pi \mathrm{i})^{-1} \oint_{\lVert z - z_0 \rVert = \rho} (z - f(z))^{-1}\,
\mathrm{d}z$. -/
theorem IsIsolatedHolomorphicFixedPt.eventually_eq_circleIntegral {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      holomorphicFixedPtIndex f z₀ =
        (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(z₀, ρ), (z - f z)⁻¹ := by
  obtain ⟨r₁, hr₁, han⟩ := Metric.eventually_nhds_iff.mp hf.analyticAt.eventually_analyticAt
  obtain ⟨r₂, hr₂, hne⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hf.eventually_ne_id_nhdsNE)
  set r₀ : ℝ := min r₁ r₂ / 2
  have hr₀_lt : r₀ < min r₁ r₂ := half_lt_self (lt_min hr₁ hr₂)
  filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hr₁ hr₂))] with ρ ⟨hρ_pos, hρ_lt⟩
  have hcb₁ : closedBall z₀ ρ ⊆ ball z₀ r₁ :=
    closedBall_subset_ball (hρ_lt.trans (hr₀_lt.trans_le (min_le_left r₁ r₂)))
  have hcb₂ : closedBall z₀ ρ ⊆ ball z₀ r₂ :=
    closedBall_subset_ball (hρ_lt.trans (hr₀_lt.trans_le (min_le_right r₁ r₂)))
  have hS : (({z₀} : Finset ℂ) : Set ℂ) ⊆ ball z₀ ρ := by simp [mem_ball_self hρ_pos]
  have heq := residue_inv_sub_circleIntegral hρ_pos {z₀} hS (fun z hz ↦ han (hcb₁ hz))
    fun z hz h0 ↦ Finset.mem_singleton.mpr <| by
      by_contra hzne
      exact hne (hcb₂ hz) hzne (sub_eq_zero.mp h0).symm
  rwa [Finset.sum_singleton, ← holomorphicFixedPtIndex_def] at heq

/-- If $f$ is analytic at $z_0$, fixes $z_0$, and $f'(z_0) \ne 1$, then $z_0$ is an isolated
holomorphic fixed point of $f$. -/
theorem isIsolatedHolomorphicFixedPt_of_deriv_ne_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : Function.IsFixedPt f z₀) (hderiv : deriv f z₀ ≠ 1) :
    IsIsolatedHolomorphicFixedPt f z₀ :=
  ⟨hf, hfix, fun hid ↦ hderiv (by rw [hid.deriv_eq, deriv_id])⟩

/-- At a simple holomorphic fixed point ($f(z_0) = z_0$ and $f'(z_0) \ne 1$),
$\iota(f, z_0) = (1 - f'(z_0))^{-1}$. -/
theorem holomorphicFixedPtIndex_of_deriv_ne_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : Function.IsFixedPt f z₀) (hderiv : deriv f z₀ ≠ 1) :
    holomorphicFixedPtIndex f z₀ = (1 - deriv f z₀)⁻¹ := by
  have hh : AnalyticAt ℂ (fun z ↦ z - f z) z₀ := analyticAt_id.sub hf
  have hhd : deriv (fun z ↦ z - f z) z₀ = 1 - deriv f z₀ :=
    ((hasDerivAt_id z₀).sub hf.differentiableAt.hasDerivAt).deriv
  rw [holomorphicFixedPtIndex_def, TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero hh
    (sub_eq_zero.mpr hfix.eq.symm) (hhd ▸ sub_ne_zero.mpr hderiv.symm), hhd]

/-- Every superattracting fixed point at which $f$ is analytic has holomorphic fixed-point index
$\iota(f, z_0) = 1$. -/
theorem IsSuperattractingFixedPt.holomorphicFixedPtIndex_eq_one {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsSuperattractingFixedPt f z₀) (hf : AnalyticAt ℂ f z₀) :
    holomorphicFixedPtIndex f z₀ = 1 := by
  rw [holomorphicFixedPtIndex_of_deriv_ne_one hf h.1 (by rw [h.deriv_eq_zero]; exact zero_ne_one),
    h.deriv_eq_zero, sub_zero, inv_one]

/-- At a holomorphic fixed point $z_0$ with $f'(z_0) \ne 1$, $z_0$ is attracting if and only if
$\mathrm{Re}(\iota(f, z_0)) > 1 / 2$. -/
theorem isAttractingFixedPt_iff_one_half_lt_re_holomorphicFixedPtIndex {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : Function.IsFixedPt f z₀) (hderiv : deriv f z₀ ≠ 1) :
    IsAttractingFixedPt f z₀ ↔ 1 / 2 < (holomorphicFixedPtIndex f z₀).re := by
  have hden : 0 < 2 * ‖1 - deriv f z₀‖ ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hderiv.symm)))
  rw [isAttractingFixedPt_iff, and_iff_right hfix, and_iff_right hf.differentiableAt,
    holomorphicFixedPtIndex_of_deriv_ne_one hf hfix hderiv, Complex.re_inv_one_sub hderiv,
    lt_add_iff_pos_right, div_pos_iff_of_pos_right hden, sub_pos]
  exact ⟨fun hlt ↦ by nlinarith [norm_nonneg (deriv f z₀)],
    fun hsq ↦ by nlinarith [norm_nonneg (deriv f z₀)]⟩

/-- At a holomorphic fixed point $z_0$ with $f'(z_0) \ne 1$, $z_0$ is indifferent if and only if
$\mathrm{Re}(\iota(f, z_0)) = 1 / 2$. -/
theorem isIndifferentFixedPt_iff_re_holomorphicFixedPtIndex_eq_one_half {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : Function.IsFixedPt f z₀) (hderiv : deriv f z₀ ≠ 1) :
    IsIndifferentFixedPt f z₀ ↔ (holomorphicFixedPtIndex f z₀).re = 1 / 2 := by
  have hden : 2 * ‖1 - deriv f z₀‖ ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hderiv.symm)))
  rw [isIndifferentFixedPt_iff, and_iff_right hfix, and_iff_right hf.differentiableAt,
    holomorphicFixedPtIndex_of_deriv_ne_one hf hfix hderiv, Complex.re_inv_one_sub hderiv,
    add_eq_left, div_eq_zero_iff, or_iff_left hden, sub_eq_zero]
  exact ⟨fun heq ↦ by rw [heq, one_pow], fun hsq ↦ by nlinarith [norm_nonneg (deriv f z₀)]⟩

/-- At a holomorphic fixed point $z_0$ with $f'(z_0) \ne 1$, $z_0$ is repelling if and only if
$\mathrm{Re}(\iota(f, z_0)) < 1 / 2$. -/
theorem isRepellingFixedPt_iff_re_holomorphicFixedPtIndex_lt_one_half {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : Function.IsFixedPt f z₀) (hderiv : deriv f z₀ ≠ 1) :
    IsRepellingFixedPt f z₀ ↔ (holomorphicFixedPtIndex f z₀).re < 1 / 2 := by
  have hden : 0 < 2 * ‖1 - deriv f z₀‖ ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hderiv.symm)))
  rw [isRepellingFixedPt_iff, and_iff_right hfix, and_iff_right hf.differentiableAt,
    holomorphicFixedPtIndex_of_deriv_ne_one hf hfix hderiv, Complex.re_inv_one_sub hderiv,
    add_lt_iff_neg_left, div_neg_iff, or_iff_right (not_and_of_not_right _ hden.not_gt),
    and_iff_left hden, sub_neg]
  exact ⟨fun hgt ↦ by nlinarith [norm_nonneg (deriv f z₀)],
    fun hsq ↦ by nlinarith [norm_nonneg (deriv f z₀)]⟩

/-- If $f(z) = z + a_2 (z - z_0)^2 + a_3 (z - z_0)^3 + (z - z_0)^4 R(z)$ near $z_0$ with
$a_2 \ne 0$ and $R$ analytic at $z_0$, then $z_0$ is an isolated holomorphic fixed point of $f$. -/
theorem isIsolatedHolomorphicFixedPt_of_parabolic_jet_two {f R : ℂ → ℂ} {z₀ a₂ a₃ : ℂ}
    (ha₂ : a₂ ≠ 0) (hR : AnalyticAt ℂ R z₀)
    (hf : f =ᶠ[𝓝 z₀] fun z ↦
      z + a₂ * (z - z₀) ^ 2 + a₃ * (z - z₀) ^ 3 + (z - z₀) ^ 4 * R z) :
    IsIsolatedHolomorphicFixedPt f z₀ := by
  set g : ℂ → ℂ := fun z ↦ z + a₂ * (z - z₀) ^ 2 + a₃ * (z - z₀) ^ 3 + (z - z₀) ^ 4 * R z
  refine IsIsolatedHolomorphicFixedPt.congr ?_ hf.symm
  refine ⟨by dsimp only [g]; fun_prop, by simp [Function.IsFixedPt, g], fun hid ↦ ?_⟩
  set q : ℂ → ℂ := fun z ↦ a₂ + a₃ * (z - z₀) + (z - z₀) ^ 2 * R z
  have hq_cont : ContinuousAt q z₀ := (by dsimp only [q]; fun_prop : AnalyticAt ℂ q z₀).continuousAt
  have hq_zero : q =ᶠ[𝓝[≠] z₀] 0 := by
    filter_upwards [nhdsWithin_le_nhds hid, self_mem_nhdsWithin] with z hz hzne
    have hsub : (z - z₀) ^ 2 * q z = 0 := by
      have h1 : g z - z = 0 := sub_eq_zero.mpr hz
      dsimp only [g, q] at h1 ⊢; linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hzne))
  have hq0 : q z₀ = 0 := tendsto_nhds_unique (hq_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hq_zero.symm)
  exact ha₂ (by simpa [q] using hq0)

/-- Parabolic residue formula for multiplicity-$2$ jets: if
$f(z) = z + a_2 (z - z_0)^2 + a_3 (z - z_0)^3 + (z - z_0)^4 R(z)$ near $z_0$ with $a_2 \ne 0$ and
$R$ analytic at $z_0$, then $\iota(f, z_0) = a_3 / a_2^2$. -/
theorem holomorphicFixedPtIndex_of_parabolic_jet_two {f R : ℂ → ℂ} {z₀ a₂ a₃ : ℂ}
    (ha₂ : a₂ ≠ 0) (hR : AnalyticAt ℂ R z₀)
    (hf : f =ᶠ[𝓝 z₀] fun z ↦
      z + a₂ * (z - z₀) ^ 2 + a₃ * (z - z₀) ^ 3 + (z - z₀) ^ 4 * R z) :
    holomorphicFixedPtIndex f z₀ = a₃ / a₂ ^ 2 := by
  set p : ℂ → ℂ := fun z ↦ -a₂ - a₃ * (z - z₀) - (z - z₀) ^ 2 * R z
  have hp_an : AnalyticAt ℂ p z₀ := by dsimp only [p]; fun_prop
  have hp0 : p z₀ = -a₂ := by simp [p]
  have hp_ne : p z₀ ≠ 0 := hp0 ▸ neg_ne_zero.mpr ha₂
  set Q : ℂ → ℂ := fun z ↦ (p z)⁻¹
  have hQ_an : AnalyticAt ℂ Q z₀ := hp_an.inv hp_ne
  have heq : (fun z ↦ (z - f z)⁻¹) =ᶠ[𝓝[≠] z₀] fun z ↦ Q z / (z - z₀) ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hf] with z hz
    have hsub : z - f z = (z - z₀) ^ 2 * p z := by rw [hz]; dsimp only [p]; ring
    rw [hsub, mul_inv, div_eq_mul_inv, mul_comm]
  rw [holomorphicFixedPtIndex_def, TauCeti.Contour.residue_congr_nhdsNE heq,
    show (2 : ℕ) = 1 + 1 from rfl, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hQ_an 1,
    iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hd_p : HasDerivAt p (-a₃) z₀ := by
    have hd1 : HasDerivAt (fun z ↦ -a₂ - a₃ * (z - z₀)) (-a₃) z₀ := by
      simpa using
        (hasDerivAt_const z₀ (-a₂)).fun_sub (((hasDerivAt_id' z₀).sub_const z₀).const_mul a₃)
    have hd2 : HasDerivAt (fun z ↦ (z - z₀) ^ 2 * R z) 0 z₀ := by
      have hpow : HasDerivAt (fun z ↦ (z - z₀) ^ 2) 0 z₀ := by
        simpa using ((hasDerivAt_id' z₀).sub_const z₀).fun_pow 2
      simpa using hpow.fun_mul hR.differentiableAt.hasDerivAt
    simpa [p] using hd1.fun_sub hd2
  rw [(hd_p.fun_inv hp_ne).deriv, hp0, neg_neg, neg_sq]

/-- If $\nu \ge 1$, $R$ is analytic at $z_0$, and
$f(z) = z - (z - z_0)^{\nu + 1} + \beta (z - z_0)^{2\nu + 1} + (z - z_0)^{2\nu + 2} R(z)$ near
$z_0$, then $z_0$ is an isolated holomorphic fixed point of $f$. -/
theorem isIsolatedHolomorphicFixedPt_of_parabolic_normalForm {f R : ℂ → ℂ} {z₀ β : ℂ} {ν : ℕ}
    (hν : 1 ≤ ν) (hR : AnalyticAt ℂ R z₀)
    (hf : f =ᶠ[𝓝 z₀] fun z ↦
      z - (z - z₀) ^ (ν + 1) + β * (z - z₀) ^ (2 * ν + 1) + (z - z₀) ^ (2 * ν + 2) * R z) :
    IsIsolatedHolomorphicFixedPt f z₀ := by
  set g : ℂ → ℂ := fun z ↦
    z - (z - z₀) ^ (ν + 1) + β * (z - z₀) ^ (2 * ν + 1) + (z - z₀) ^ (2 * ν + 2) * R z
  refine IsIsolatedHolomorphicFixedPt.congr ?_ hf.symm
  have hg_fix : Function.IsFixedPt g z₀ := by
    simp [Function.IsFixedPt, g, zero_pow (by omega : ν + 1 ≠ 0),
      zero_pow (by omega : 2 * ν + 1 ≠ 0), zero_pow (by omega : 2 * ν + 2 ≠ 0)]
  refine ⟨by dsimp only [g]; fun_prop, hg_fix, fun hid ↦ ?_⟩
  set q : ℂ → ℂ := fun z ↦ 1 - β * (z - z₀) ^ ν - (z - z₀) ^ (ν + 1) * R z
  have hq_cont : ContinuousAt q z₀ := (by dsimp only [q]; fun_prop : AnalyticAt ℂ q z₀).continuousAt
  have hq_zero : q =ᶠ[𝓝[≠] z₀] 0 := by
    filter_upwards [nhdsWithin_le_nhds hid, self_mem_nhdsWithin] with z hz hzne
    have hsub : (z - z₀) ^ (ν + 1) * q z = 0 := by
      have h1 : z - g z = 0 := sub_eq_zero.mpr hz.symm
      dsimp only [g, q] at h1 ⊢
      have hp1 : (z - z₀) ^ (2 * ν + 1) = (z - z₀) ^ (ν + 1) * (z - z₀) ^ ν := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (z - z₀) ^ (2 * ν + 2) = (z - z₀) ^ (ν + 1) * (z - z₀) ^ (ν + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hp1, hp2] at h1; linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero (ν + 1) (sub_ne_zero.mpr hzne))
  have hq0 : q z₀ = 0 := tendsto_nhds_unique (hq_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hq_zero.symm)
  have hqz₀ : q z₀ = 1 := by
    simp [q, zero_pow (by omega : ν ≠ 0), zero_pow (by omega : ν + 1 ≠ 0)]
  exact one_ne_zero (hqz₀ ▸ hq0)

/-- Parabolic residue formula in prepared normal form: if $\nu \ge 1$, $R$ is analytic at $z_0$,
and $f(z) = z - (z - z_0)^{\nu + 1} + \beta (z - z_0)^{2\nu + 1} + (z - z_0)^{2\nu + 2} R(z)$ near
$z_0$, then $\iota(f, z_0) = \beta$. -/
theorem holomorphicFixedPtIndex_of_parabolic_normalForm {f R : ℂ → ℂ} {z₀ β : ℂ} {ν : ℕ}
    (hν : 1 ≤ ν) (hR : AnalyticAt ℂ R z₀)
    (hf : f =ᶠ[𝓝 z₀] fun z ↦
      z - (z - z₀) ^ (ν + 1) + β * (z - z₀) ^ (2 * ν + 1) + (z - z₀) ^ (2 * ν + 2) * R z) :
    holomorphicFixedPtIndex f z₀ = β := by
  set v : ℂ → ℂ := fun z ↦ β + (z - z₀) * R z
  set u : ℂ → ℂ := fun z ↦ (z - z₀) ^ ν * v z
  have hv_an : AnalyticAt ℂ v z₀ := by dsimp only [v]; fun_prop
  have hu_an : AnalyticAt ℂ u z₀ := by dsimp only [u]; fun_prop
  have h1u0 : 1 - u z₀ ≠ 0 := by simp [u, zero_pow (by omega : ν ≠ 0)]
  set S : ℂ → ℂ := fun z ↦ R z + (z - z₀) ^ (ν - 1) * (v z ^ 2 * (1 - u z)⁻¹)
  have hS_an : AnalyticAt ℂ S z₀ := hR.add (((analyticAt_id.sub analyticAt_const).pow (ν - 1)).mul
    ((hv_an.pow 2).mul ((analyticAt_const.sub hu_an).inv h1u0)))
  have h1u_ne : ∀ᶠ z in 𝓝 z₀, 1 - u z ≠ 0 :=
    (continuousAt_const.sub hu_an.continuousAt).eventually_ne h1u0
  set m₁ : ℂ → ℂ := fun z ↦ 1 / (z - z₀) ^ (ν + 1)
  set m₂ : ℂ → ℂ := fun z ↦ β * (z - z₀)⁻¹
  have hm₁_mero : MeromorphicAt m₁ z₀ := by dsimp only [m₁]; fun_prop
  have hm₂_mero : MeromorphicAt m₂ z₀ := by dsimp only [m₂]; fun_prop
  have hdecomp : (fun z ↦ (z - f z)⁻¹) =ᶠ[𝓝[≠] z₀] S + (m₁ + m₂) := by
    filter_upwards [nhdsWithin_le_nhds hf, nhdsWithin_le_nhds h1u_ne, self_mem_nhdsWithin] with
      z hz h1uz hzne
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    have hzf : z - f z = (z - z₀) ^ (ν + 1) * (1 - u z) := by
      rw [hz]; dsimp only [u, v]
      have hp1 : (z - z₀) ^ (2 * ν + 1) = (z - z₀) ^ (ν + 1) * (z - z₀) ^ ν := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (z - z₀) ^ (2 * ν + 2) = (z - z₀) ^ (ν + 1) * (z - z₀) ^ ν * (z - z₀) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [hp1, hp2]; ring
    have hgeom : (1 - u z)⁻¹ = 1 + u z + u z ^ 2 * (1 - u z)⁻¹ := by field_simp [h1uz]; ring
    have hu_div : u z / (z - z₀) ^ (ν + 1) = β * (z - z₀)⁻¹ + R z := by
      dsimp only [u, v]
      rw [pow_succ (z - z₀) ν, ← div_eq_mul_inv]
      field_simp [hsub_ne, pow_ne_zero ν hsub_ne]
    have hu2_div : u z ^ 2 * (1 - u z)⁻¹ / (z - z₀) ^ (ν + 1) =
        (z - z₀) ^ (ν - 1) * (v z ^ 2 * (1 - u z)⁻¹) := by
      dsimp only [u]
      have hp : (z - z₀) ^ ν * (z - z₀) ^ ν = (z - z₀) ^ (ν + 1) * (z - z₀) ^ (ν - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hsq : ((z - z₀) ^ ν * v z) ^ 2 = (z - z₀) ^ ν * (z - z₀) ^ ν * v z ^ 2 := by ring
      rw [hsq, hp]; field_simp [pow_ne_zero (ν + 1) hsub_ne]
    have hcalc : ((z - z₀) ^ (ν + 1))⁻¹ * (1 + u z + u z ^ 2 * (1 - u z)⁻¹) =
        1 / (z - z₀) ^ (ν + 1) + u z / (z - z₀) ^ (ν + 1) +
          u z ^ 2 * (1 - u z)⁻¹ / (z - z₀) ^ (ν + 1) := by simp only [div_eq_mul_inv]; ring
    dsimp only [Pi.add_apply, S, m₁, m₂]
    conv_lhs => rw [hzf, mul_inv, hgeom]
    rw [hcalc, hu_div, hu2_div]; ring
  rw [holomorphicFixedPtIndex_def, TauCeti.Contour.residue_congr_nhdsNE hdecomp,
    TauCeti.Contour.residue_add hS_an.meromorphicAt.eventually_differentiableAt
      (hm₁_mero.add hm₂_mero).eventually_differentiableAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hS_an, zero_add,
    TauCeti.Contour.residue_add hm₁_mero.eventually_differentiableAt
      hm₂_mero.eventually_differentiableAt]
  have hres₁ : TauCeti.Contour.residue m₁ z₀ = 0 := by
    dsimp only [m₁]
    rw [TauCeti.Contour.residue_const_div_sub_pow 1 z₀ ν, ite_eq_right_iff]; omega
  rw [hres₁, TauCeti.Contour.residue_const_mul_sub_inv β z₀, zero_add]

end CircleSimpleAndParabolic

section ConjugacyInvariance

private lemma exists_analytic_chart {φ : ℂ → ℂ} {z₀ : ℂ} (hφ : AnalyticAt ℂ φ z₀)
    (hφ' : deriv φ z₀ ≠ 0) {s : Set ℂ} (hs : s ∈ 𝓝 z₀) :
    ∃ Θ : OpenPartialHomeomorph ℂ ℂ, ⇑Θ = φ ∧ z₀ ∈ Θ.source ∧ Θ.source ⊆ s ∧
      AnalyticOnNhd ℂ φ Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target := by
  set L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv φ z₀) hφ')
  have hfderiv : fderiv ℂ φ z₀ = (L : ℂ →L[ℂ] ℂ) := by
    ext; simp [L, hφ.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  exact hφ.exists_openPartialHomeomorph hfderiv hs

/-- If $z_0$ is an isolated holomorphic fixed point of $f$, $\varphi$ is analytic at $z_0$ with
$\varphi'(z_0) \ne 0$, and $g$ is analytic at $\varphi(z_0)$ with
$\varphi \circ f = g \circ \varphi$ on a neighborhood of $z_0$, then $\varphi(z_0)$ is an isolated
holomorphic fixed point of $g$. -/
theorem IsIsolatedHolomorphicFixedPt.of_eventuallyEq_comp {f g φ : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) (hφ : AnalyticAt ℂ φ z₀) (hφ' : deriv φ z₀ ≠ 0)
    (hg : AnalyticAt ℂ g (φ z₀)) (hconj : φ ∘ f =ᶠ[𝓝 z₀] g ∘ φ) :
    IsIsolatedHolomorphicFixedPt g (φ z₀) := by
  have hg_fix : Function.IsFixedPt g (φ z₀) := by
    have heval : φ (f z₀) = g (φ z₀) := hconj.self_of_nhds
    rwa [hf.isFixedPt.eq, eq_comm] at heval
  refine ⟨hg, hg_fix, fun hid ↦ hf.not_eventuallyEq_id ?_⟩
  obtain ⟨Θ, hΘ, hz₀Θ, -, -, -⟩ := exists_analytic_chart hφ hφ' Filter.univ_mem
  have hev_fΘ : ∀ᶠ z in 𝓝 z₀, f z ∈ Θ.source :=
    hf.analyticAt.continuousAt.eventually (hf.isFixedPt.eq.symm ▸ Θ.open_source.mem_nhds hz₀Θ)
  filter_upwards [Θ.open_source.mem_nhds hz₀Θ, hev_fΘ, hconj, hφ.continuousAt.eventually hid] with
    z hz hfz hcz hgid
  exact Θ.injOn hfz hz (hΘ.symm ▸ hcz.trans hgid)

private lemma tendsto_circleIntegral_inv_of_continuousOn {F : ℂ → ℂ → ℂ} {c : ℂ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r)
    (hcont : ContinuousOn (Function.uncurry F) (closedBall (0 : ℂ) r ×ˢ sphere c R))
    (hne : ∀ z ∈ sphere c R, F 0 z ≠ 0) :
    Tendsto (fun s : ℂ ↦ ∮ z in C(c, R), (F s z)⁻¹) (𝓝 0)
      (𝓝 (∮ z in C(c, R), (F 0 z)⁻¹)) := by
  set K := sphere c R
  have hK_comp : IsCompact K := isCompact_sphere c R
  have hF0_cont : ContinuousOn (F 0) K :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hz ↦ ⟨mem_closedBall_self hr.le, hz⟩
  obtain ⟨z_min, hz_min, hmin⟩ := hK_comp.exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hR.le) (continuous_norm.comp_continuousOn hF0_cont)
  set m : ℝ := ‖F 0 z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne z_min hz_min)
  have hm_le : ∀ z ∈ K, m ≤ ‖F 0 z‖ := fun _ hz ↦ hmin hz
  have hunif_F : UniformContinuousOn (Function.uncurry F) (closedBall (0 : ℂ) r ×ˢ K) :=
    ((isCompact_closedBall 0 r).prod hK_comp).uniformContinuousOn_of_continuous hcont
  have h_unif_F : TendstoUniformlyOn F (F 0) (𝓝 0) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif_F ε hε
    filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hr hδ_pos)] with s hs z hz
    have hs_cb : s ∈ closedBall (0 : ℂ) r :=
      ball_subset_closedBall (ball_subset_ball (min_le_left r δ) hs)
    have hdist : dist ((0 : ℂ), z) (s, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      simpa [dist_comm] using ball_subset_ball (min_le_right r δ) hs
    exact hδ (0, z) ⟨mem_closedBall_self hr.le, hz⟩ (s, z) ⟨hs_cb, hz⟩ hdist
  have h_unif_inv : TendstoUniformlyOn (fun s z ↦ (F s z)⁻¹) (fun z ↦ (F 0 z)⁻¹) (𝓝 0) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev1 := Metric.tendstoUniformlyOn_iff.mp h_unif_F (m / 2) (half_pos hm_pos)
    have hev2 := Metric.tendstoUniformlyOn_iff.mp h_unif_F (ε * (m ^ 2 / 2)) (by positivity)
    filter_upwards [hev1, hev2] with s hs1 hs2 z hz
    have hd1 : ‖F 0 z - F s z‖ < m / 2 := by simpa [dist_eq_norm] using hs1 z hz
    have hd2 : ‖F 0 z - F s z‖ < ε * (m ^ 2 / 2) := by simpa [dist_eq_norm] using hs2 z hz
    have hF0_pos : 0 < ‖F 0 z‖ := hm_pos.trans_le (hm_le z hz)
    have hFs_ge : m / 2 ≤ ‖F s z‖ := by
      have htri := norm_add_le (F s z) (F 0 z - F s z)
      rw [add_sub_cancel] at htri; linarith [hm_le z hz]
    have hFs_pos : 0 < ‖F s z‖ := (half_pos hm_pos).trans_le hFs_ge
    rw [dist_eq_norm, show (F 0 z)⁻¹ - (F s z)⁻¹ = (F s z - F 0 z) / (F 0 z * F s z) by
      field_simp [norm_ne_zero_iff.mp hF0_pos.ne', norm_ne_zero_iff.mp hFs_pos.ne'],
      norm_div, norm_sub_rev, norm_mul]
    have hden_ge : m ^ 2 / 2 ≤ ‖F 0 z‖ * ‖F s z‖ := by
      linarith [mul_le_mul (hm_le z hz) hFs_ge (half_pos hm_pos).le hF0_pos.le]
    have hden_pos : 0 < m ^ 2 / 2 := by positivity
    calc ‖F 0 z - F s z‖ / (‖F 0 z‖ * ‖F s z‖)
        ≤ ‖F 0 z - F s z‖ / (m ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_ge
      _ < (ε * (m ^ 2 / 2)) / (m ^ 2 / 2) := div_lt_div_of_pos_right hd2 hden_pos
      _ = ε := mul_div_cancel_right₀ ε hden_pos.ne'
  refine h_unif_inv.tendsto_circleIntegral_of_continuousOn hR.le ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hr,
    Metric.tendstoUniformlyOn_iff.mp h_unif_F (m / 2) (half_pos hm_pos)] with s hs_r hs_half
  refine (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hz ↦ ⟨ball_subset_closedBall hs_r, hz⟩).inv₀ fun z hz ↦ ?_
  have hd1 : ‖F 0 z - F s z‖ < m / 2 := by simpa [dist_eq_norm] using hs_half z hz
  have htri := norm_add_le (F s z) (F 0 z - F s z)
  rw [add_sub_cancel] at htri
  exact norm_ne_zero_iff.mp (by linarith [hm_le z hz] : 0 < ‖F s z‖).ne'

private lemma deriv_ne_zero_of_openPartialHomeomorph {Θ : OpenPartialHomeomorph ℂ ℂ} {φ : ℂ → ℂ}
    (hΘ : ⇑Θ = φ) (hφ : AnalyticOnNhd ℂ φ Θ.source) (hψ : AnalyticOnNhd ℂ Θ.symm Θ.target)
    {z : ℂ} (hz : z ∈ Θ.source) : deriv φ z ≠ 0 := by
  intro h0
  have hψφ : ⇑Θ.symm ∘ φ =ᶠ[𝓝 z] id := by
    filter_upwards [Θ.open_source.mem_nhds hz] with y hy
    simpa [hΘ] using Θ.left_inv hy
  have h1 : deriv (⇑Θ.symm ∘ φ) z = 1 := by rw [hψφ.deriv_eq, deriv_id]
  have hφz_tgt : φ z ∈ Θ.target := hΘ ▸ Θ.map_source hz
  have hchain : deriv (⇑Θ.symm ∘ φ) z = deriv ⇑Θ.symm (φ z) * deriv φ z :=
    ((hψ (φ z) hφz_tgt).differentiableAt.hasDerivAt.comp z (hφ z hz).differentiableAt.hasDerivAt
      ).deriv
  rw [hchain, h0, mul_zero] at h1
  exact zero_ne_one h1

private lemma morsified_circleIntegral_eq {f φ ψ : ℂ → ℂ} {Θ : OpenPartialHomeomorph ℂ ℂ}
    {z₀ w₀ s : ℂ} {ρ ρ' η : ℝ} (hρ_pos : 0 < ρ) (hρ'_pos : 0 < ρ')
    (hΘ : ⇑Θ = φ) (hψ : ψ = ⇑Θ.symm) (hf_fix : Function.IsFixedPt f z₀)
    (hf_an_cb : ∀ z ∈ closedBall z₀ ρ, AnalyticAt ℂ f z) (hΘ_cb : closedBall z₀ ρ ⊆ Θ.source)
    (hcb_tgt : closedBall w₀ ρ' ⊆ Θ.target) (hψ_cb_ball : ∀ u ∈ closedBall w₀ ρ', ψ u ∈ ball z₀ ρ)
    (hφ_an_Θ : AnalyticOnNhd ℂ φ Θ.source) (hψ_an_Θ : AnalyticOnNhd ℂ Θ.symm Θ.target)
    (hh_ne_punc : ∀ z ∈ closedBall z₀ ρ, z ≠ z₀ → z - f z ≠ 0 ∧ deriv (fun w ↦ w - f w) z ≠ 0)
    (hη_le : ∀ z ∈ closedBall z₀ ρ \ (Θ.source ∩ Θ ⁻¹' ball w₀ ρ'), η ≤ ‖z - f z‖)
    (hs_src : ∀ u ∈ closedBall w₀ ρ', f (ψ u) + s ∈ Θ.source)
    (hs_lt_η : ‖s‖ < η) (hs_ne : s ≠ 0) :
    (∮ u in C(w₀, ρ'), (u - φ (f (ψ u) + s))⁻¹) = ∮ z in C(z₀, ρ), (z - (f z + s))⁻¹ := by
  classical
  set U : Set ℂ := Θ.source ∩ Θ ⁻¹' ball w₀ ρ'
  let f_s : ℂ → ℂ := fun z ↦ f z + s
  let g_s : ℂ → ℂ := fun u ↦ φ (f (ψ u) + s)
  have hzero_in_U : ∀ z ∈ closedBall z₀ ρ, z - f_s z = 0 → z ∈ U ∧ z ≠ z₀ := by
    intro z hz hzf
    have hhz : z - f z = s := by dsimp only [f_s] at hzf; linear_combination hzf
    have hzU : z ∈ U := by
      by_contra hz_notU
      exact absurd hs_lt_η (not_lt.mpr (hhz ▸ hη_le z ⟨hz, hz_notU⟩))
    exact ⟨hzU, fun heq ↦ hs_ne (hhz.symm.trans (heq ▸ sub_eq_zero.mpr hf_fix.eq.symm))⟩
  have hfs_sub_an : AnalyticOnNhd ℂ (fun z ↦ z - f_s z) (closedBall z₀ ρ) :=
    fun z hz ↦ analyticAt_id.sub ((hf_an_cb z hz).add analyticAt_const)
  have hfs_z₀_ne : z₀ - f_s z₀ ≠ 0 := by
    dsimp only [f_s]; rw [hf_fix.eq, sub_add_cancel_left]; exact neg_ne_zero.mpr hs_ne
  have hfin_S : {z ∈ closedBall z₀ ρ | z - f_s z = 0}.Finite :=
    hfs_sub_an.finite_setOf_mem_and_eq_zero_of_isCompact (convex_closedBall z₀ ρ).isPreconnected
      (mem_closedBall_self hρ_pos.le) hfs_z₀_ne (isCompact_closedBall z₀ ρ) subset_rfl
  set S_s : Finset ℂ := hfin_S.toFinset
  have hS_s_sub : (S_s : Set ℂ) ⊆ ball z₀ ρ := by
    intro z hz
    rcases hfin_S.mem_toFinset.mp hz with ⟨hz_cb, hzf⟩
    have hzU := (hzero_in_U z hz_cb hzf).1
    have hψΘ : ψ (Θ z) = z := hψ ▸ Θ.left_inv hzU.1
    exact hψΘ ▸ hψ_cb_ball (Θ z) (ball_subset_closedBall hzU.2)
  have hres_f := residue_inv_sub_circleIntegral hρ_pos S_s hS_s_sub
    (fun z hz ↦ (hf_an_cb z hz).add analyticAt_const)
    fun z hz hzf ↦ hfin_S.mem_toFinset.mpr ⟨hz, hzf⟩
  have hgs_an : ∀ u ∈ closedBall w₀ ρ', AnalyticAt ℂ g_s u := fun u hu ↦
    (hφ_an_Θ _ (hs_src u hu)).comp_of_eq
      (((hf_an_cb (ψ u) (ball_subset_closedBall (hψ_cb_ball u hu))).comp_of_eq
        (hψ ▸ hψ_an_Θ u (hcb_tgt hu)) rfl).add analyticAt_const) rfl
  set T_s : Finset ℂ := S_s.image φ
  have hT_s_sub : (T_s : Set ℂ) ⊆ ball w₀ ρ' := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨z, hzS, rfl⟩
    rcases hfin_S.mem_toFinset.mp hzS with ⟨hz_cb, hzf⟩
    exact congrFun hΘ z ▸ (hzero_in_U z hz_cb hzf).1.2
  have hzero_g : ∀ u ∈ closedBall w₀ ρ', u - g_s u = 0 → u ∈ T_s := by
    intro u hu hug
    set z := ψ u
    have hz_src : z ∈ Θ.source := by dsimp only [z]; rw [hψ]; exact Θ.map_target (hcb_tgt hu)
    have hφz : φ z = u := by simpa [hΘ, z, hψ] using Θ.right_inv (hcb_tgt hu)
    have hfz_eq : f z + s = z := Θ.injOn (hs_src u hu) hz_src (by
      rw [hΘ, hφz]; exact (sub_eq_zero.mp hug).symm)
    refine Finset.mem_image.mpr ⟨z, hfin_S.mem_toFinset.mpr
      ⟨ball_subset_closedBall (hψ_cb_ball u hu), sub_eq_zero.mpr hfz_eq.symm⟩, hφz⟩
  have hres_g := residue_inv_sub_circleIntegral hρ'_pos T_s hT_s_sub hgs_an hzero_g
  have hinj_φ : Set.InjOn φ S_s := fun z₁ hz₁ z₂ hz₂ hφ12 ↦
    Θ.injOn (hΘ_cb (hfin_S.mem_toFinset.mp hz₁).1) (hΘ_cb (hfin_S.mem_toFinset.mp hz₂).1)
      (by rwa [hΘ])
  have hsum_eq : (∑ u ∈ T_s, TauCeti.Contour.residue (fun v ↦ (v - g_s v)⁻¹) u) =
      ∑ z ∈ S_s, TauCeti.Contour.residue (fun w ↦ (w - f_s w)⁻¹) z := by
    rw [Finset.sum_image hinj_φ]
    refine Finset.sum_congr rfl fun z hzS ↦ ?_
    rcases hfin_S.mem_toFinset.mp hzS with ⟨hz_cb, hzf⟩
    rcases hzero_in_U z hz_cb hzf with ⟨hzU, hzne⟩
    have hfix_fs : Function.IsFixedPt f_s z := (sub_eq_zero.mp hzf).symm
    have hd_fs : deriv f_s z = deriv f z :=
      ((hf_an_cb z hz_cb).differentiableAt.hasDerivAt.add_const s).deriv
    have hd_h : deriv (fun w ↦ w - f w) z = 1 - deriv f z :=
      ((hasDerivAt_id z).sub (hf_an_cb z hz_cb).differentiableAt.hasDerivAt).deriv
    have hderiv_fs_ne : deriv f_s z ≠ 1 := fun heq1 ↦
      (hh_ne_punc z hz_cb hzne).2 (by rw [hd_h, ← hd_fs, heq1, sub_self])
    have hconj_s : φ ∘ f_s =ᶠ[𝓝 z] g_s ∘ φ := by
      filter_upwards [Θ.open_source.mem_nhds hzU.1] with y hy
      have hΘy : ψ (φ y) = y := by simpa [hΘ, hψ] using Θ.left_inv hy
      dsimp only [Function.comp_apply, f_s, g_s]; rw [hΘy]
    have hφ_an_z : AnalyticAt ℂ φ z := hφ_an_Θ z hzU.1
    have hφ'_z : deriv φ z ≠ 0 := deriv_ne_zero_of_openPartialHomeomorph hΘ hφ_an_Θ hψ_an_Θ hzU.1
    have hgs_an_φz : AnalyticAt ℂ g_s (φ z) :=
      hgs_an (φ z) (ball_subset_closedBall (hT_s_sub (Finset.mem_image_of_mem φ hzS)))
    have hfs_an_z : AnalyticAt ℂ f_s z := (hf_an_cb z hz_cb).add analyticAt_const
    have hmul_eq : deriv g_s (φ z) = deriv f_s z := fixedPtMultiplier_eq_of_eventuallyEq_comp
      hfix_fs hfs_an_z.differentiableAt hφ_an_z.differentiableAt hφ'_z hgs_an_φz.differentiableAt
      hconj_s
    have hfix_gs : Function.IsFixedPt g_s (φ z) := by
      have hev0 : φ (f_s z) = g_s (φ z) := hconj_s.self_of_nhds
      rwa [hfix_fs.eq, eq_comm] at hev0
    rw [← holomorphicFixedPtIndex_def, ← holomorphicFixedPtIndex_def,
      holomorphicFixedPtIndex_of_deriv_ne_one hgs_an_φz hfix_gs (hmul_eq.symm ▸ hderiv_fs_ne),
      holomorphicFixedPtIndex_of_deriv_ne_one hfs_an_z hfix_fs hderiv_fs_ne, hmul_eq]
  have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact mul_left_cancel₀ (inv_ne_zero h2pi_ne) (hres_g.symm.trans (hsum_eq.trans hres_f))

private lemma IsIsolatedHolomorphicFixedPt.eventually_deriv_sub_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) :
    ∀ᶠ z in 𝓝[≠] z₀, deriv (fun w ↦ w - f w) z ≠ 0 := by
  set h : ℂ → ℂ := fun z ↦ z - f z
  have hh_an : AnalyticAt ℂ h z₀ := analyticAt_id.sub hf.analyticAt
  have hh_z₀ : h z₀ = 0 := sub_eq_zero.mpr hf.isFixedPt.eq.symm
  refine hh_an.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hd0 ↦ ?_
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.mp (hd0.and hh_an.eventually_analyticAt)
  have hconst : h =ᶠ[𝓝 z₀] fun _ ↦ h z₀ :=
    eventually_of_mem (ball_mem_nhds z₀ hr) fun w hw ↦
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
        (fun y hy ↦ (hball y hy).2.differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hball y hy).1) hw (mem_ball_self hr)
  exact hf.not_eventuallyEq_id (hconst.mono fun _ hz ↦ (sub_eq_zero.mp (hz.trans hh_z₀)).symm)

/-- Local biholomorphic conjugacy invariance of `Dynamics.holomorphicFixedPtIndex`: if $z_0$ is an
isolated holomorphic fixed point of $f$, $\varphi$ is analytic at $z_0$ with $\varphi'(z_0) \ne 0$,
and $g$ is analytic at $\varphi(z_0)$ with $\varphi \circ f = g \circ \varphi$ on a neighborhood of
$z_0$, then $\iota(g, \varphi(z_0)) = \iota(f, z_0)$. -/
theorem holomorphicFixedPtIndex_eq_of_eventuallyEq_comp {f g φ : ℂ → ℂ} {z₀ : ℂ}
    (hf : IsIsolatedHolomorphicFixedPt f z₀) (hφ : AnalyticAt ℂ φ z₀) (hφ' : deriv φ z₀ ≠ 0)
    (hg : AnalyticAt ℂ g (φ z₀)) (hconj : φ ∘ f =ᶠ[𝓝 z₀] g ∘ φ) :
    holomorphicFixedPtIndex g (φ z₀) = holomorphicFixedPtIndex f z₀ := by
  set w₀ : ℂ := φ z₀
  have hg_iso : IsIsolatedHolomorphicFixedPt g w₀ := hf.of_eventuallyEq_comp hφ hφ' hg hconj
  set h : ℂ → ℂ := fun z ↦ z - f z
  have hh'_ne : ∀ᶠ z in 𝓝[≠] z₀, deriv h z ≠ 0 := hf.eventually_deriv_sub_ne_zero
  obtain ⟨Θ, hΘ, hz₀Θ, hΘ_conj, hφ_an_Θ, hψ_an_Θ⟩ :=
    exists_analytic_chart hφ hφ' (hconj : {z : ℂ | φ (f z) = g (φ z)} ∈ 𝓝 z₀)
  set ψ : ℂ → ℂ := ⇑Θ.symm
  have hw₀Θ : w₀ ∈ Θ.target := by have h1 := Θ.map_source hz₀Θ; rwa [hΘ] at h1
  have hψ_w₀ : ψ w₀ = z₀ := by simpa [hΘ, ψ, w₀] using Θ.left_inv hz₀Θ
  have hev_Θ : ∀ᶠ z in 𝓝 z₀, z ∈ Θ.source := Θ.open_source.mem_nhds hz₀Θ
  have hev_fΘ : ∀ᶠ z in 𝓝 z₀, f z ∈ Θ.source :=
    hf.analyticAt.continuousAt.eventually (hf.isFixedPt.eq.symm ▸ Θ.open_source.mem_nhds hz₀Θ)
  obtain ⟨r_f, hr_f, hball_f⟩ := Metric.eventually_nhds_iff.mp
    (hf.analyticAt.eventually_analyticAt.and (hev_Θ.and hev_fΘ))
  obtain ⟨r_ne, hr_ne, hball_ne⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hf.eventually_ne_id_nhdsNE.and hh'_ne))
  obtain ⟨r_int, hr_int, hball_int⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hf.eventually_eq_circleIntegral)
  set ρ : ℝ := min r_f (min r_ne r_int) / 2
  have hρ_pos : 0 < ρ := half_pos (lt_min hr_f (lt_min hr_ne hr_int))
  have hρ_lt : ρ < min r_f (min r_ne r_int) := half_lt_self (lt_min hr_f (lt_min hr_ne hr_int))
  have hρ_rf : ρ < r_f := hρ_lt.trans_le (min_le_left _ _)
  have hρ_rne : ρ < r_ne := (hρ_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hρ_rint : ρ < r_int := (hρ_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have h_idx_f := hball_int (by simpa [Real.dist_eq, abs_of_pos hρ_pos] using hρ_rint) hρ_pos
  have hf_an_cb : ∀ z ∈ closedBall z₀ ρ, AnalyticAt ℂ f z :=
    fun z hz ↦ (hball_f (closedBall_subset_ball hρ_rf hz)).1
  have hΘ_cb : closedBall z₀ ρ ⊆ Θ.source :=
    fun z hz ↦ (hball_f (closedBall_subset_ball hρ_rf hz)).2.1
  have hfΘ_cb : ∀ z ∈ closedBall z₀ ρ, f z ∈ Θ.source :=
    fun z hz ↦ (hball_f (closedBall_subset_ball hρ_rf hz)).2.2
  have hh_ne_punc : ∀ z ∈ closedBall z₀ ρ, z ≠ z₀ → h z ≠ 0 ∧ deriv h z ≠ 0 := fun z hz hzne ↦
    ⟨sub_ne_zero.mpr (hball_ne (closedBall_subset_ball hρ_rne hz) hzne).1.symm,
      (hball_ne (closedBall_subset_ball hρ_rne hz) hzne).2⟩
  have hev_w_tgt : ∀ᶠ u in 𝓝 w₀, u ∈ Θ.target := Θ.open_target.mem_nhds hw₀Θ
  have hev_ψ_ball : ∀ᶠ u in 𝓝 w₀, ψ u ∈ ball z₀ ρ :=
    (hψ_an_Θ w₀ hw₀Θ).continuousAt.eventually (hψ_w₀.symm ▸ ball_mem_nhds z₀ hρ_pos)
  obtain ⟨r_w, hr_w, hball_w⟩ := Metric.eventually_nhds_iff.mp
    (hev_w_tgt.and (hev_ψ_ball.and hg.eventually_analyticAt))
  obtain ⟨r_gne, hr_gne, hball_gne⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hg_iso.eventually_ne_id_nhdsNE)
  obtain ⟨r_gint, hr_gint, hball_gint⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hg_iso.eventually_eq_circleIntegral)
  set ρ' : ℝ := min r_w (min r_gne r_gint) / 2
  have hρ'_pos : 0 < ρ' := half_pos (lt_min hr_w (lt_min hr_gne hr_gint))
  have hρ'_lt : ρ' < min r_w (min r_gne r_gint) :=
    half_lt_self (lt_min hr_w (lt_min hr_gne hr_gint))
  have hρ'_rw : ρ' < r_w := hρ'_lt.trans_le (min_le_left _ _)
  have hρ'_rgne : ρ' < r_gne := (hρ'_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hρ'_rgint : ρ' < r_gint := (hρ'_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have h_idx_g := hball_gint (by simpa [Real.dist_eq, abs_of_pos hρ'_pos] using hρ'_rgint) hρ'_pos
  have hcb_tgt : closedBall w₀ ρ' ⊆ Θ.target :=
    fun u hu ↦ (hball_w (closedBall_subset_ball hρ'_rw hu)).1
  have hψ_cb_ball : ∀ u ∈ closedBall w₀ ρ', ψ u ∈ ball z₀ ρ :=
    fun u hu ↦ (hball_w (closedBall_subset_ball hρ'_rw hu)).2.1
  have hg_ne_punc : ∀ u ∈ closedBall w₀ ρ', u ≠ w₀ → g u ≠ u :=
    fun u hu hune ↦ hball_gne (closedBall_subset_ball hρ'_rgne hu) hune
  have h_fψ_mem : ∀ u ∈ closedBall w₀ ρ',
      ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), u), (fun s v : ℂ ↦ f (ψ v) + s) p.1 p.2 ∈ Θ.source := by
    intro u hu
    have hz : ψ u ∈ closedBall z₀ ρ := ball_subset_closedBall (hψ_cb_ball u hu)
    have hfzu : f (ψ u) + 0 ∈ Θ.source := by rw [add_zero]; exact hfΘ_cb (ψ u) hz
    have hc2 : ContinuousAt (fun p : ℂ × ℂ ↦ f (ψ p.2)) (0, u) := ContinuousAt.comp (g := f ∘ ψ)
      ((hf_an_cb (ψ u) hz).continuousAt.comp (hψ_an_Θ u (hcb_tgt hu)).continuousAt) continuousAt_snd
    exact (hc2.add continuousAt_fst).eventually (Θ.open_source.mem_nhds hfzu)
  obtain ⟨δ_s, hδ_s_pos, hδ_s_ball⟩ := Metric.eventually_nhds_iff.mp <|
    (isCompact_closedBall w₀ ρ').eventually_forall_of_forall_eventually
      (x₀ := (0 : ℂ)) (P := fun s v : ℂ ↦ f (ψ v) + s ∈ Θ.source) h_fψ_mem
  set r_s : ℝ := δ_s / 2
  have hr_s_pos : 0 < r_s := half_pos hδ_s_pos
  have hr_s_mem : ∀ s ∈ closedBall (0 : ℂ) r_s, ∀ u ∈ closedBall w₀ ρ',
      f (ψ u) + s ∈ Θ.source :=
    fun s hs u hu ↦ hδ_s_ball (closedBall_subset_ball (half_lt_self hδ_s_pos) hs) u hu
  set U : Set ℂ := Θ.source ∩ Θ ⁻¹' ball w₀ ρ'
  have hz₀U : z₀ ∈ U := ⟨hz₀Θ, by rw [Set.mem_preimage, hΘ]; exact mem_ball_self hρ'_pos⟩
  have h_eta_ex : ∃ η > 0, ∀ z ∈ closedBall z₀ ρ \ U, η ≤ ‖h z‖ := by
    rcases Set.eq_empty_or_nonempty (closedBall z₀ ρ \ U) with hemp | hne_ann
    · exact ⟨1, zero_lt_one, fun z hz ↦ by rw [hemp] at hz; exact False.elim hz⟩
    · have hU_open : IsOpen U := Θ.isOpen_inter_preimage isOpen_ball
      have hK_ann : IsCompact (closedBall z₀ ρ \ U) := (isCompact_closedBall z₀ ρ).diff hU_open
      have hh_cont_ann : ContinuousOn (fun z ↦ ‖h z‖) (closedBall z₀ ρ \ U) :=
        continuous_norm.comp_continuousOn (continuousOn_id.sub fun z hz ↦
          (hf_an_cb z hz.1).continuousAt.continuousWithinAt)
      obtain ⟨z_m, hz_m, hmin_m⟩ := hK_ann.exists_isMinOn hne_ann hh_cont_ann
      have hzm_ne : h z_m ≠ 0 := (hh_ne_punc z_m hz_m.1 fun heq ↦ hz_m.2 (heq ▸ hz₀U)).1
      exact ⟨‖h z_m‖, norm_pos_iff.mpr hzm_ne, fun _ hz ↦ hmin_m hz⟩
  obtain ⟨η, hη_pos, hη_le⟩ := h_eta_ex
  have hg_s_zero : ∀ u ∈ closedBall w₀ ρ', φ (f (ψ u) + 0) = g u := by
    intro u hu
    have hcz : φ (f (ψ u)) = g (φ (ψ u)) := hΘ_conj (Θ.map_target (hcb_tgt hu))
    have hφψ : φ (ψ u) = u := by simpa [hΘ, ψ] using Θ.right_inv (hcb_tgt hu)
    rw [add_zero, hcz, hφψ]
  have hF1_cont : ContinuousOn (Function.uncurry fun s z ↦ z - (f z + s))
      (closedBall (0 : ℂ) r_s ×ˢ sphere z₀ ρ) := by
    refine continuousOn_snd.sub (ContinuousOn.add ?_ continuousOn_fst)
    exact fun p hp ↦ ((hf_an_cb p.2 (sphere_subset_closedBall hp.2)).continuousAt.comp
      continuousAt_snd).continuousWithinAt
  have hF2_cont : ContinuousOn (Function.uncurry fun s u ↦ u - φ (f (ψ u) + s))
      (closedBall (0 : ℂ) r_s ×ˢ sphere w₀ ρ') := by
    refine continuousOn_snd.sub fun p hp ↦ ?_
    have hu_cb : p.2 ∈ closedBall w₀ ρ' := sphere_subset_closedBall hp.2
    have hc2 : ContinuousAt (fun q : ℂ × ℂ ↦ f (ψ q.2)) p := ContinuousAt.comp (g := f ∘ ψ)
      ((hf_an_cb (ψ p.2) (ball_subset_closedBall (hψ_cb_ball p.2 hu_cb))).continuousAt.comp
        (hψ_an_Θ p.2 (hcb_tgt hu_cb)).continuousAt) continuousAt_snd
    exact ((hφ_an_Θ _ (hr_s_mem p.1 hp.1 p.2 hu_cb)).continuousAt.comp_of_eq
      (hc2.add continuousAt_fst) rfl).continuousWithinAt
  have hF1_ne : ∀ z ∈ sphere z₀ ρ, z - (f z + 0) ≠ 0 := fun z hz ↦ by
    rw [add_zero]
    exact (hh_ne_punc z (sphere_subset_closedBall hz) fun heq ↦
      hρ_pos.ne (by simpa [heq] using hz)).1
  have hF2_ne : ∀ u ∈ sphere w₀ ρ', u - φ (f (ψ u) + 0) ≠ 0 := fun u hu ↦ by
    rw [hg_s_zero u (sphere_subset_closedBall hu)]
    exact sub_ne_zero.mpr (hg_ne_punc u (sphere_subset_closedBall hu) fun heq ↦
      hρ'_pos.ne (by simpa [heq] using hu)).symm
  have hlim1 := tendsto_circleIntegral_inv_of_continuousOn hρ_pos hr_s_pos hF1_cont hF1_ne
  have hlim2 := tendsto_circleIntegral_inv_of_continuousOn hρ'_pos hr_s_pos hF2_cont hF2_ne
  have hint0_f : (∮ z in C(z₀, ρ), (z - (f z + 0))⁻¹) = ∮ z in C(z₀, ρ), (z - f z)⁻¹ :=
    circleIntegral.integral_congr hρ_pos.le fun _ _ ↦ by simp
  have hint0_g : (∮ u in C(w₀, ρ'), (u - φ (f (ψ u) + 0))⁻¹) = ∮ u in C(w₀, ρ'), (u - g u)⁻¹ :=
    circleIntegral.integral_congr hρ'_pos.le fun u hu ↦ by
      rw [hg_s_zero u (sphere_subset_closedBall hu)]
  rw [hint0_f] at hlim1
  rw [hint0_g] at hlim2
  have heq_int : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∮ u in C(w₀, ρ'), (u - φ (f (ψ u) + s))⁻¹) = ∮ z in C(z₀, ρ), (z - (f z + s))⁻¹ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (lt_min hr_s_pos hη_pos)),
      self_mem_nhdsWithin] with s hs_ball hs_ne
    have hs_norm : ‖s‖ < min r_s η := by simpa using hs_ball
    exact morsified_circleIntegral_eq hρ_pos hρ'_pos hΘ rfl hf.isFixedPt hf_an_cb hΘ_cb hcb_tgt
      hψ_cb_ball hφ_an_Θ hψ_an_Θ hh_ne_punc hη_le
      (hr_s_mem s (mem_closedBall_zero_iff.mpr (hs_norm.trans_le (min_le_left _ _)).le))
      (hs_norm.trans_le (min_le_right _ _)) hs_ne
  have hint_eq : (∮ u in C(w₀, ρ'), (u - g u)⁻¹) = ∮ z in C(z₀, ρ), (z - f z)⁻¹ :=
    tendsto_nhds_unique (hlim2.mono_left nhdsWithin_le_nhds)
      ((hlim1.mono_left nhdsWithin_le_nhds).congr' (heq_int.mono fun _ hs ↦ hs.symm))
  rw [h_idx_g, h_idx_f, hint_eq]

end ConjugacyInvariance

end Dynamics

namespace Polynomial

private lemma analyticAt_eval (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ P.eval z :=
  P.differentiable.differentiableOn.analyticAt Filter.univ_mem

/-- The finite set $\mathrm{Fix}(P) := \{z \in \mathbb{C} \mid P(z) = z\}$ of complex fixed points
of $P \in \mathbb{C}[X]$ (when $P \ne X$), defined as the distinct roots of $X - P$. -/
noncomputable def fixedPointFinset (P : ℂ[X]) : Finset ℂ := by
  classical
  exact (X - P).roots.toFinset

/-- Definitional equality expanding `Polynomial.fixedPointFinset P`. -/
lemma fixedPointFinset_def (P : ℂ[X]) :
    P.fixedPointFinset =
      @Multiset.toFinset ℂ (Classical.decEq ℂ) (X - P).roots := rfl

/-- When $P \ne X$, a complex number $z \in \mathbb{C}$ belongs to `Polynomial.fixedPointFinset` if
and only if $P(z) = z$. -/
@[simp, grind =] theorem mem_fixedPointFinset_iff {P : ℂ[X]} (hP : P ≠ X) {z : ℂ} :
    z ∈ P.fixedPointFinset ↔ Function.IsFixedPt P.eval z := by
  rw [fixedPointFinset_def, @Multiset.mem_toFinset ℂ (Classical.decEq ℂ),
    mem_roots (sub_ne_zero.mpr hP.symm), IsRoot.def, eval_sub, eval_X, sub_eq_zero, eq_comm]
  rfl

private lemma ne_X_of_two_le_natDegree {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) : P ≠ X := by
  rintro rfl; rw [natDegree_X] at hdeg; omega

private lemma natDegree_X_sub_eq {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) :
    (X - P).natDegree = P.natDegree := by
  have hlt : (X : ℂ[X]).natDegree < (-P).natDegree := by rw [natDegree_X, natDegree_neg]; omega
  rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_neg]

/-- For a polynomial $P \in \mathbb{C}[X]$ of degree at least $2$, $z \in \mathrm{Fix}(P)$ if and
only if $P(z) = z$. -/
theorem mem_fixedPointFinset_iff_of_two_le_natDegree {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) {z : ℂ} :
    z ∈ P.fixedPointFinset ↔ Function.IsFixedPt P.eval z :=
  mem_fixedPointFinset_iff (ne_X_of_two_le_natDegree hdeg)

/-- Every complex polynomial $P \in \mathbb{C}[X]$ of degree at least $2$ has at least one complex
fixed point. -/
theorem fixedPointFinset_nonempty {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) :
    P.fixedPointFinset.Nonempty := by
  have hQ_deg : 0 < (X - P).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_X_sub_eq hdeg]; omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X - P) hQ_deg.ne'
  rw [IsRoot.def, eval_sub, eval_X, sub_eq_zero] at hz
  exact ⟨z, (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mpr hz.symm⟩

/-- Every fixed point $z \in \mathrm{Fix}(P)$ of a polynomial $P \in \mathbb{C}[X]$ of degree at
least $2$ is an isolated holomorphic fixed point of $P$. -/
theorem isIsolatedHolomorphicFixedPt_eval_of_mem_fixedPointFinset {P : ℂ[X]}
    (hdeg : 2 ≤ P.natDegree) {z : ℂ} (hz : z ∈ P.fixedPointFinset) :
    Dynamics.IsIsolatedHolomorphicFixedPt P.eval z := by
  refine ⟨analyticAt_eval P z, (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mp hz,
    fun hid ↦ ne_X_of_two_le_natDegree hdeg ?_⟩
  have hP_an : AnalyticOnNhd ℂ P.eval Set.univ := fun w _ ↦ analyticAt_eval P w
  have heqOn : Set.EqOn P.eval (X : ℂ[X]).eval Set.univ :=
    hP_an.eqOn_of_preconnected_of_eventuallyEq (fun w _ ↦ analyticAt_eval X w)
      isPreconnected_univ (Set.mem_univ z) (hid.mono fun _ hw ↦ by simpa using hw)
  exact Polynomial.funext fun w ↦ heqOn (Set.mem_univ w)

/-- Global polynomial holomorphic fixed-point formula: for every $P \in \mathbb{C}[X]$ of degree
$d \ge 2$, the sum of the holomorphic fixed-point indices across $\mathrm{Fix}(P)$ vanishes. -/
theorem sum_holomorphicFixedPtIndex_fixedPointFinset_eq_zero {P : ℂ[X]}
    (hdeg : 2 ≤ P.natDegree) :
    (∑ z ∈ P.fixedPointFinset, Dynamics.holomorphicFixedPtIndex P.eval z) = 0 := by
  set Q : ℂ[X] := X - P
  have hQ_deg : Q.natDegree = P.natDegree := natDegree_X_sub_eq hdeg
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  set a : ℂ := Q.leadingCoeff
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hQ_ne)
  have h_equiv : Asymptotics.IsEquivalent (Bornology.cobounded ℂ) Q.eval
      (fun z : ℂ ↦ a * z ^ Q.natDegree) := Q.isEquivalent_cobounded_leading_monomial
  obtain ⟨R₁, -, hR₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (h_equiv.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨R₂, hR₂_sub⟩ := P.fixedPointFinset.finite_toSet.isBounded.subset_ball (0 : ℂ)
  set R₀ : ℝ := max 1 (max R₁ R₂)
  have h_sum_const : ∀ᶠ R : ℝ in atTop,
      (∑ z ∈ P.fixedPointFinset, Dynamics.holomorphicFixedPtIndex P.eval z) =
        (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), (z - P.eval z)⁻¹ := by
    filter_upwards [eventually_gt_atTop R₀] with R hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hR.le)
    have hR_gt_R₂ : R₂ < R := lt_of_le_of_lt ((le_max_right R₁ R₂).trans (le_max_right 1 _)) hR
    exact Dynamics.residue_inv_sub_circleIntegral hR_pos P.fixedPointFinset
      (hR₂_sub.trans (ball_subset_ball hR_gt_R₂.le)) (fun z _ ↦ analyticAt_eval P z)
      fun z _ h0 ↦ (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mpr (sub_eq_zero.mp h0).symm
  have h_tendsto_zero : Tendsto
      (fun R : ℝ ↦ (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), (z - P.eval z)⁻¹)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero'
      (f := fun R : ℝ ↦
        ‖((2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), (z - P.eval z)⁻¹) - 0‖)
      (g := fun R : ℝ ↦ (2 / ‖a‖) * R⁻¹)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop R₀] with R hR
      rw [sub_zero]
      have hR_gt_1 : 1 < R := lt_of_le_of_lt (le_max_left 1 _) hR
      have hR_pos : 0 < R := zero_lt_one.trans hR_gt_1
      have hR_ge_R₁ : R₁ ≤ R := ((le_max_left R₁ R₂).trans (le_max_right 1 _)).trans hR.le
      have h_on_sphere : ∀ z ∈ sphere (0 : ℂ) R,
          ‖(z - P.eval z)⁻¹‖ ≤ 2 / (‖a‖ * R ^ P.natDegree) := by
        intro z hz
        have hz_norm : ‖z‖ = R := by simpa using hz
        have hlo_z : ‖Q.eval z - a * z ^ Q.natDegree‖ ≤ (1 / 2 : ℝ) * ‖a * z ^ Q.natDegree‖ :=
          hR₁ (by rw [Set.mem_ofPred_eq, hz_norm]; exact hR_ge_R₁)
        have hlead_norm : ‖a * z ^ Q.natDegree‖ = ‖a‖ * R ^ P.natDegree := by
          rw [norm_mul, norm_pow, hz_norm, hQ_deg]
        have htri := norm_add_le (Q.eval z) (a * z ^ Q.natDegree - Q.eval z)
        rw [add_sub_cancel, norm_sub_rev] at htri
        have hQ_ge : (1 / 2 : ℝ) * (‖a‖ * R ^ P.natDegree) ≤ ‖Q.eval z‖ := by
          linarith [hlo_z, hlead_norm, htri]
        have hQ_eval : Q.eval z = z - P.eval z := by simp [Q]
        rw [norm_inv, ← hQ_eval]
        calc (‖Q.eval z‖)⁻¹
            ≤ ((1 / 2 : ℝ) * (‖a‖ * R ^ P.natDegree))⁻¹ := inv_anti₀ (by positivity) hQ_ge
          _ = 2 / (‖a‖ * R ^ P.natDegree) := by field_simp [ha_pos.ne', hR_pos.ne']
      have h_int_le := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        hR_pos.le h_on_sphere
      rw [smul_eq_mul] at h_int_le
      have hpow_ge : R ^ 2 ≤ R ^ P.natDegree := pow_le_pow_right₀ hR_gt_1.le hdeg
      calc ‖(2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), (z - P.eval z)⁻¹‖
          ≤ R * (2 / (‖a‖ * R ^ P.natDegree)) := h_int_le
        _ ≤ R * (2 / (‖a‖ * R ^ 2)) := by gcongr
        _ = (2 / ‖a‖) * R⁻¹ := by field_simp [ha_pos.ne', hR_pos.ne']
    · simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 / ‖a‖)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_sum_const) h_tendsto_zero

/-- If $P \in \mathbb{C}[X]$ has degree $d \ge 2$ and every fixed point $z \in \mathrm{Fix}(P)$
satisfies $P'(z) \ne 1$, then $\lvert \mathrm{Fix}(P) \rvert = d$. -/
theorem card_fixedPointFinset_eq_natDegree {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree)
    (hsimple : ∀ z ∈ P.fixedPointFinset, P.derivative.eval z ≠ 1) :
    P.fixedPointFinset.card = P.natDegree := by
  set Q : ℂ[X] := X - P
  have hQ_deg : Q.natDegree = P.natDegree := natDegree_X_sub_eq hdeg
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hnodup : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z; rw [count_roots]; by_contra hgt
    have h1lt : 1 < rootMultiplicity z Q := by omega
    rcases (one_lt_rootMultiplicity_iff_isRoot hQ_ne).mp h1lt with ⟨hroot, hderiv0⟩
    rw [IsRoot.def, eval_sub, eval_X, sub_eq_zero] at hroot
    have hz_fix := (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mpr hroot.symm
    have hdQ : Q.derivative.eval z = 1 - P.derivative.eval z := by simp [Q]
    rw [IsRoot.def, hdQ, sub_eq_zero] at hderiv0
    exact hsimple z hz_fix hderiv0.symm
  rw [fixedPointFinset_def, @Multiset.toFinset_card_of_nodup ℂ (Classical.decEq ℂ) Q.roots hnodup,
    ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hQ_deg]

/-- Simple-fixed-point specialization of the global polynomial holomorphic fixed-point formula: if
$P \in \mathbb{C}[X]$ has degree $d \ge 2$ and $P'(z) \ne 1$ for every $z \in \mathrm{Fix}(P)$, then
$\sum_{z \in \mathrm{Fix}(P)} (1 - P'(z))^{-1} = 0$. -/
theorem sum_inv_one_sub_derivative_fixedPointFinset_eq_zero {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree)
    (hsimple : ∀ z ∈ P.fixedPointFinset, P.derivative.eval z ≠ 1) :
    (∑ z ∈ P.fixedPointFinset, (1 - P.derivative.eval z)⁻¹) = 0 := by
  rw [← sum_holomorphicFixedPtIndex_fixedPointFinset_eq_zero hdeg]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hfix := (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mp hz
  have hdP : deriv P.eval z = P.derivative.eval z := (P.hasDerivAt z).deriv
  rw [Dynamics.holomorphicFixedPtIndex_of_deriv_ne_one (analyticAt_eval P z) hfix
    (hdP ▸ hsimple z hz), hdP]

/-- Fixed-point dichotomy for complex polynomials: every $P \in \mathbb{C}[X]$ of degree $d \ge 2$
possesses either a repelling fixed point or a fixed point of multiplier $1$. -/
theorem exists_isRepellingFixedPt_or_isFixedPt_and_derivative_eq_one {P : ℂ[X]}
    (hdeg : 2 ≤ P.natDegree) :
    ∃ z₀ : ℂ, Dynamics.IsRepellingFixedPt P.eval z₀ ∨
      (Function.IsFixedPt P.eval z₀ ∧ P.derivative.eval z₀ = 1) := by
  by_contra hnot
  push Not at hnot
  have hre_pos : ∀ z ∈ P.fixedPointFinset,
      0 < (Dynamics.holomorphicFixedPtIndex P.eval z).re := by
    intro z hz
    have hfix := (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mp hz
    rcases hnot z with ⟨hnot_rep, hnot_par⟩
    have hdP : deriv P.eval z = P.derivative.eval z := (P.hasDerivAt z).deriv
    have hderiv_ne_1 : deriv P.eval z ≠ 1 := hdP ▸ hnot_par hfix
    have hnorm_le_1 : ‖deriv P.eval z‖ ≤ 1 := by
      by_contra hgt
      exact hnot_rep ⟨hfix, (P.hasDerivAt z).differentiableAt, not_le.mp hgt⟩
    rw [Dynamics.holomorphicFixedPtIndex_of_deriv_ne_one (analyticAt_eval P z) hfix hderiv_ne_1,
      Complex.re_inv_one_sub hderiv_ne_1]
    have hden_pos : 0 < 2 * ‖1 - deriv P.eval z‖ ^ 2 :=
      mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hderiv_ne_1.symm)))
    have hsq_le : ‖deriv P.eval z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (deriv P.eval z)]
    have hfrac_nn := div_nonneg (sub_nonneg.mpr hsq_le) hden_pos.le
    exact add_pos_of_pos_of_nonneg one_half_pos hfrac_nn
  have hsum_pos := Finset.sum_pos hre_pos (fixedPointFinset_nonempty hdeg)
  rw [← Complex.re_sum, sum_holomorphicFixedPtIndex_fixedPointFinset_eq_zero hdeg, zero_re]
    at hsum_pos
  exact lt_irrefl 0 hsum_pos

end Polynomial

namespace Dynamics

section Witnesses

/-- The identity map on $\mathbb{C}$ does not have an isolated holomorphic fixed point at $0$. -/
theorem not_isIsolatedHolomorphicFixedPt_id_zero :
    ¬ IsIsolatedHolomorphicFixedPt (id : ℂ → ℂ) 0 := by
  simp [EventuallyEq.refl]

/-- For $P(X) = X^2 \in \mathbb{C}[X]$, $0$ is a superattracting isolated holomorphic fixed point
with $\iota(P, 0) = 1$, and $1$ is a repelling isolated holomorphic fixed point with
$\iota(P, 1) = -1$. -/
theorem isIsolatedHolomorphicFixedPt_and_index_X_sq :
    IsIsolatedHolomorphicFixedPt (Polynomial.X ^ 2 : ℂ[X]).eval 0 ∧
      holomorphicFixedPtIndex (Polynomial.X ^ 2 : ℂ[X]).eval 0 = 1 ∧
      IsRepellingFixedPt (Polynomial.X ^ 2 : ℂ[X]).eval 1 ∧
      holomorphicFixedPtIndex (Polynomial.X ^ 2 : ℂ[X]).eval 1 = -1 := by
  set P : ℂ[X] := Polynomial.X ^ 2
  have hP_an0 : AnalyticAt ℂ P.eval 0 :=
    P.differentiable.differentiableOn.analyticAt Filter.univ_mem
  have hP_an1 : AnalyticAt ℂ P.eval 1 :=
    P.differentiable.differentiableOn.analyticAt Filter.univ_mem
  have hd0 : HasDerivAt P.eval 0 0 := by
    have h := P.hasDerivAt 0
    have hv : P.derivative.eval 0 = 0 := by simp [P]
    rwa [hv] at h
  have hd1 : HasDerivAt P.eval 2 1 := by
    have h := P.hasDerivAt 1
    have hv : P.derivative.eval 1 = 2 := by simp [P]; norm_num
    rwa [hv] at h
  have hfix0 : Function.IsFixedPt P.eval 0 := by simp [Function.IsFixedPt, P]
  have hfix1 : Function.IsFixedPt P.eval 1 := by simp [Function.IsFixedPt, P]
  refine ⟨isIsolatedHolomorphicFixedPt_of_deriv_ne_one hP_an0 hfix0
    (by rw [hd0.deriv]; exact zero_ne_one),
    ?_, ⟨hfix1, hd1.differentiableAt, by rw [hd1.deriv]; norm_num⟩, ?_⟩
  · rw [holomorphicFixedPtIndex_of_deriv_ne_one hP_an0 hfix0
      (by rw [hd0.deriv]; exact zero_ne_one), hd0.deriv]; norm_num
  · rw [holomorphicFixedPtIndex_of_deriv_ne_one hP_an1 hfix1
      (by rw [hd1.deriv]; norm_num), hd1.deriv]; norm_num

/-- For $P(X) = X + X^2 \in \mathbb{C}[X]$, $0$ is a parabolic isolated holomorphic fixed point of
multiplier $1$ with $\mathrm{Fix}(X + X^2) = \{0\}$ and $\iota(P, 0) = 0$. -/
theorem fixedPointFinset_and_index_X_add_X_sq :
    (Polynomial.X + Polynomial.X ^ 2 : ℂ[X]).fixedPointFinset = {0} ∧
      (Polynomial.X + Polynomial.X ^ 2 : ℂ[X]).derivative.eval 0 = 1 ∧
      IsIsolatedHolomorphicFixedPt (Polynomial.X + Polynomial.X ^ 2 : ℂ[X]).eval 0 ∧
      holomorphicFixedPtIndex (Polynomial.X + Polynomial.X ^ 2 : ℂ[X]).eval 0 = 0 := by
  set P : ℂ[X] := Polynomial.X + Polynomial.X ^ 2
  have hdeg : 2 ≤ P.natDegree := by
    have hlt : (Polynomial.X : ℂ[X]).natDegree < (Polynomial.X ^ 2 : ℂ[X]).natDegree := by simp
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hfin : P.fixedPointFinset = {0} := by
    ext z
    rw [Polynomial.mem_fixedPointFinset_iff_of_two_le_natDegree hdeg, Finset.mem_singleton,
      Function.IsFixedPt]
    simp [P]
  have hiso : IsIsolatedHolomorphicFixedPt P.eval 0 :=
    Polynomial.isIsolatedHolomorphicFixedPt_eval_of_mem_fixedPointFinset hdeg
      (by rw [hfin]; exact Finset.mem_singleton_self 0)
  have hidx : holomorphicFixedPtIndex P.eval 0 = 0 := by
    have hsum := Polynomial.sum_holomorphicFixedPtIndex_fixedPointFinset_eq_zero hdeg
    rwa [hfin, Finset.sum_singleton] at hsum
  exact ⟨hfin, by simp [P], hiso, hidx⟩

/-- For $P(X) = X + X^2 + X^3 \in \mathbb{C}[X]$, $0$ is a multiplicity-$2$ parabolic isolated
holomorphic fixed point with $\iota(P, 0) = 1$. -/
theorem isIsolatedHolomorphicFixedPt_and_index_X_add_X_sq_add_X_cube :
    IsIsolatedHolomorphicFixedPt
        (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℂ[X]).eval 0 ∧
      holomorphicFixedPtIndex
        (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℂ[X]).eval 0 = 1 := by
  have hjet : (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℂ[X]).eval =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ z + (1 : ℂ) * (z - 0) ^ 2 + (1 : ℂ) * (z - 0) ^ 3 + (z - 0) ^ 4 * (0 : ℂ → ℂ) z :=
    Eventually.of_forall fun z ↦ by simp
  refine ⟨isIsolatedHolomorphicFixedPt_of_parabolic_jet_two one_ne_zero analyticAt_const hjet, ?_⟩
  rw [holomorphicFixedPtIndex_of_parabolic_jet_two one_ne_zero analyticAt_const hjet]; norm_num

end Witnesses

end Dynamics

end
