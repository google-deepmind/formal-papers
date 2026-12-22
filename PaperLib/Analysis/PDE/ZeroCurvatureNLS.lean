module

public import PaperLib.Analysis.PDE.DispersiveSolitaryModulation.VirialIdentity
public import PaperLib.Analysis.ODE.LaxPair

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Zakharov–Shabat Zero-Curvature Representation and Linearized Focusing NLS

Temporal phase gauge transformations, background-shifted focusing cubic nonlinear Schrödinger (NLS)
flows, linearized focusing NLS symmetry equations and their invariances, and the $2 \times 2$
Zakharov–Shabat Lax pair with its algebraic and analytic zero-curvature equivalences.

## Main declarations

- `PDE.nlsPhaseGauge`, `PDE.isNLSSolution_nlsPhaseGauge_iff`,
  `PDE.isNLSSolution_shifted_iff`, `PDE.isNLSSolution_stokesWave`.
- `PDE.IsLinearizedNLS`, `PDE.IsLinearizedShiftedNLS`,
  `PDE.isLinearizedNLS_nlsPhaseGauge_iff`, `PDE.isLinearizedShiftedNLS_translate_iff`,
  `PDE.isLinearizedShiftedNLS_reflect_iff`, `PDE.isLinearizedShiftedNLS_of_param_deriv`.
- `PDE.zsPauli3`, `PDE.zsLaxX`, `PDE.zsLaxT`, `PDE.zsShiftedLaxT`,
  `PDE.zsZeroCurvature_eq`, `PDE.zsShiftedZeroCurvature_eq`,
  `PDE.isNLSSolution_iff_zsZeroCurvature`, `PDE.isShiftedNLSSolution_iff_zsShiftedZeroCurvature`.
- `PDE.exists_nonconstant_isLinearizedShiftedNLS`,
  `PDE.exists_contDiff_not_isLinearizedShiftedNLS`.

## References

* P. G. Grinevich, P. M. Santini, *The linear and nonlinear instability of the Akhmediev
  breather*, arXiv:2011.11402 (2020) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace PDE

open Filter Set PaperLib.PDE
open scoped Matrix Topology

/-! ### 1. Phase gauge transformations and background-shifted focusing NLS -/

/-- Temporal phase gauge transformation $\mathcal{G}_\omega(u)(t, x) = e^{i \omega t} u(t, x)$. -/
def nlsPhaseGauge (ω : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ω * t) * u t x

/-- Definitional unfolding of `PDE.nlsPhaseGauge`. -/
lemma nlsPhaseGauge_def (ω : ℝ) (u : ℝ → ℝ → ℂ) :
    nlsPhaseGauge ω u = fun t x : ℝ ↦ Complex.exp (Complex.I * ω * t) * u t x := by rfl

/-- Pointwise evaluation of `PDE.nlsPhaseGauge`. -/
@[simp, grind =] lemma nlsPhaseGauge_apply (ω : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    nlsPhaseGauge ω u t x = Complex.exp (Complex.I * ω * t) * u t x := by rfl

/-- Zero-frequency phase gauge is the identity on space-time fields. -/
@[simp, grind =] lemma nlsPhaseGauge_zero (u : ℝ → ℝ → ℂ) : nlsPhaseGauge 0 u = u := by
  ext t x; simp

/-- Composition law $\mathcal{G}_{\omega_1}(\mathcal{G}_{\omega_2}(u)) =
\mathcal{G}_{\omega_1 + \omega_2}(u)$ for temporal phase gauge transformations. -/
lemma nlsPhaseGauge_comp (ω₁ ω₂ : ℝ) (u : ℝ → ℝ → ℂ) :
    nlsPhaseGauge ω₁ (nlsPhaseGauge ω₂ u) = nlsPhaseGauge (ω₁ + ω₂) u := by
  ext t x; simp only [nlsPhaseGauge_apply, Complex.ofReal_add]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Inverse cancellation $\mathcal{G}_{-\omega}(\mathcal{G}_\omega(u)) = u$. -/
@[simp, grind =] lemma nlsPhaseGauge_neg_self (ω : ℝ) (u : ℝ → ℝ → ℂ) :
    nlsPhaseGauge (-ω) (nlsPhaseGauge ω u) = u := by
  rw [nlsPhaseGauge_comp, neg_add_cancel, nlsPhaseGauge_zero]

/-- Pointwise modulus invariance $|\mathcal{G}_\omega(u)(t, x)| = |u(t, x)|$. -/
@[grind =] lemma norm_nlsPhaseGauge (ω : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    ‖nlsPhaseGauge ω u t x‖ = ‖u t x‖ := by
  rw [nlsPhaseGauge_apply, norm_mul,
    show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma hasDerivAt_cexp_I_freq (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ)) (Complex.I * (ω : ℂ)) t := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      (hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (ω : ℂ))
  exact ((Complex.hasDerivAt_exp _).comp t hlin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_nlsPhaseGauge_time {u : ℝ → ℝ → ℂ} {u' : ℂ} {ω t x : ℝ}
    (hu : HasDerivAt (fun s ↦ u s x) u' t) :
    HasDerivAt (fun s ↦ nlsPhaseGauge ω u s x)
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (u' + Complex.I * (ω : ℂ) * u t x)) t :=
  ((hasDerivAt_cexp_I_freq ω t).mul hu).congr_deriv (by ring)

private lemma isNLSSolution_nlsPhaseGauge_of {μ c : ℝ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hu : IsNLSSolution μ (fun s ↦ g s - c) u) :
    IsNLSSolution μ g (nlsPhaseGauge (μ * c) u) := by
  obtain ⟨hdt, hdx, hpde⟩ := isNLSSolution_iff.mp hu
  refine isNLSSolution_iff.mpr ⟨fun t x ↦
    (hasDerivAt_nlsPhaseGauge_time (hdt t x).hasDerivAt).differentiableAt,
    fun t ↦ contDiff_const.mul (hdx t), fun t x ↦ ?_⟩
  have hx2 : iteratedDeriv 2 (nlsPhaseGauge (μ * c) u t) x =
      Complex.exp (Complex.I * ((μ * c : ℝ) : ℂ) * (t : ℂ)) * iteratedDeriv 2 (u t) x :=
    iteratedDeriv_const_mul _ (hdx t).contDiffAt
  rw [(hasDerivAt_nlsPhaseGauge_time (ω := μ * c) (hdt t x).hasDerivAt).deriv, hx2,
    norm_nlsPhaseGauge]
  simp only [nlsPhaseGauge_apply]
  have hp := hpde t x; push_cast at hp ⊢
  linear_combination Complex.exp (Complex.I * (μ * c) * t) * hp +
    Complex.exp (Complex.I * (μ * c) * t) * (μ * c) * u t x * Complex.I_mul_I

/-- General phase-gauge equivalence for nonlinear Schrödinger equations: $\mathcal{G}_{\mu c}(u)$
solves $i\,\partial_t v + \partial_x^2 v + \mu g(|v|^2) v = 0$ if and only if $u$ solves
$i\,\partial_t u + \partial_x^2 u + \mu (g(|u|^2) - c) u = 0$. -/
theorem isNLSSolution_nlsPhaseGauge_iff (μ c : ℝ) (g : ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsNLSSolution μ g (nlsPhaseGauge (μ * c) u) ↔ IsNLSSolution μ (fun s ↦ g s - c) u := by
  refine ⟨fun hg ↦ ?_, isNLSSolution_nlsPhaseGauge_of⟩
  have hg' : IsNLSSolution μ (fun s ↦ (g s - c) - -c) (nlsPhaseGauge (μ * c) u) := by
    rwa [show (fun s ↦ (g s - c) - -c) = g from funext fun _ ↦ by ring]
  simpa only [mul_neg, nlsPhaseGauge_neg_self] using isNLSSolution_nlsPhaseGauge_of hg'

/-- Background-shifted focusing cubic NLS equivalence: $u$ solves
$i\,\partial_t u + \partial_x^2 u + 2(|u|^2 - 1) u = 0$ if and only if $\mathcal{G}_2(u)$ solves the
focusing cubic NLS equation $i\,\partial_t v + \partial_x^2 v + 2|v|^2 v = 0$. -/
theorem isNLSSolution_shifted_iff {u : ℝ → ℝ → ℂ} :
    IsNLSSolution 2 (fun s ↦ s - 1) u ↔ IsNLSSolution 2 id (nlsPhaseGauge 2 u) := by
  simpa only [mul_one, id_eq] using (isNLSSolution_nlsPhaseGauge_iff 2 1 id u).symm

/-- The constant unit field $u(t, x) = 1$ solves the background-shifted focusing cubic NLS
equation. -/
theorem isNLSSolution_const_one_shifted :
    IsNLSSolution 2 (fun s ↦ s - 1) (fun _ _ ↦ 1) := by
  refine isNLSSolution_iff.mpr
    ⟨fun _ _ ↦ differentiableAt_const (1 : ℂ), fun _ ↦ contDiff_const, fun _ _ ↦ ?_⟩
  simp [iteratedDeriv_const]

/-- The spatially homogeneous Stokes wave $u_0(t, x) = e^{2 i t}$ solves focusing cubic NLS. -/
theorem isNLSSolution_stokesWave :
    IsNLSSolution 2 id (fun t _ ↦ Complex.exp (2 * Complex.I * t)) := by
  convert isNLSSolution_shifted_iff.mp isNLSSolution_const_one_shifted using 1
  ext t x; simp only [nlsPhaseGauge_apply, mul_one]; congr 1; push_cast; ring

/-! ### 2. Linearized focusing NLS and symmetry invariances -/

/-- Classical solution $w$ of the linearized focusing cubic NLS equation
$i\,\partial_t w + \partial_x^2 w + 4|u|^2 w + 2 u^2 \bar{w} = 0$ around $u$. -/
def IsLinearizedNLS (u w : ℝ → ℝ → ℂ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (w t)) ∧
    ∀ t x : ℝ, Complex.I * deriv (fun s ↦ w s x) t + iteratedDeriv 2 (w t) x +
      (4 * ‖u t x‖ ^ 2 : ℝ) * w t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) = 0

/-- Classical solution $w$ of the linearized background-shifted focusing cubic NLS equation
$i\,\partial_t w + \partial_x^2 w + (4|u|^2 - 2) w + 2 u^2 \bar{w} = 0$ around $u$. -/
def IsLinearizedShiftedNLS (u w : ℝ → ℝ → ℂ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (w t)) ∧
    ∀ t x : ℝ, Complex.I * deriv (fun s ↦ w s x) t + iteratedDeriv 2 (w t) x +
      (4 * ‖u t x‖ ^ 2 - 2 : ℝ) * w t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) = 0

/-- Definitional unfolding of `PDE.IsLinearizedNLS`. -/
lemma isLinearizedNLS_def (u w : ℝ → ℝ → ℂ) :
    IsLinearizedNLS u w =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (w t)) ∧
        ∀ t x : ℝ, Complex.I * deriv (fun s ↦ w s x) t + iteratedDeriv 2 (w t) x +
          (4 * ‖u t x‖ ^ 2 : ℝ) * w t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) = 0) := by rfl

/-- Equivalence characterization of `PDE.IsLinearizedNLS`. -/
@[grind =] lemma isLinearizedNLS_iff {u w : ℝ → ℝ → ℂ} :
    IsLinearizedNLS u w ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (w t)) ∧
        ∀ t x : ℝ, Complex.I * deriv (fun s ↦ w s x) t + iteratedDeriv 2 (w t) x +
          (4 * ‖u t x‖ ^ 2 : ℝ) * w t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) = 0 := by rfl

/-- Definitional unfolding of `PDE.IsLinearizedShiftedNLS`. -/
lemma isLinearizedShiftedNLS_def (u w : ℝ → ℝ → ℂ) :
    IsLinearizedShiftedNLS u w =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (w t)) ∧
        ∀ t x : ℝ, Complex.I * deriv (fun s ↦ w s x) t + iteratedDeriv 2 (w t) x +
          (4 * ‖u t x‖ ^ 2 - 2 : ℝ) * w t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) = 0) := by
  rfl

/-- Equivalence characterization of `PDE.IsLinearizedShiftedNLS`. -/
@[grind =] lemma isLinearizedShiftedNLS_iff {u w : ℝ → ℝ → ℂ} :
    IsLinearizedShiftedNLS u w ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (w t)) ∧
        ∀ t x : ℝ, Complex.I * deriv (fun s ↦ w s x) t + iteratedDeriv 2 (w t) x +
          (4 * ‖u t x‖ ^ 2 - 2 : ℝ) * w t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) = 0 := by
  rfl

private def IsLinearizedAux (α : ℝ) (u w : ℝ → ℝ → ℂ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (w t)) ∧
    ∀ t x : ℝ, Complex.I * deriv (fun s ↦ w s x) t + iteratedDeriv 2 (w t) x +
      (4 * ‖u t x‖ ^ 2 + α : ℝ) * w t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) = 0

private lemma isLinearizedNLS_iff_aux {u w : ℝ → ℝ → ℂ} :
    IsLinearizedNLS u w ↔ IsLinearizedAux 0 u w := by
  simp only [IsLinearizedNLS, IsLinearizedAux, add_zero]

private lemma isLinearizedShiftedNLS_iff_aux {u w : ℝ → ℝ → ℂ} :
    IsLinearizedShiftedNLS u w ↔ IsLinearizedAux (-2) u w := by
  simp only [IsLinearizedShiftedNLS, IsLinearizedAux, sub_eq_add_neg]

private lemma isLinearizedAux_zero (α : ℝ) (u : ℝ → ℝ → ℂ) : IsLinearizedAux α u 0 := by
  refine ⟨fun _ _ ↦ differentiableAt_const (0 : ℂ), fun _ ↦ contDiff_const, fun t x ↦ ?_⟩
  rw [Pi.zero_apply, iteratedDeriv_succ']; simp

/-- The zero field solves `PDE.IsLinearizedNLS u` around every background $u$. -/
@[simp] lemma isLinearizedNLS_zero (u : ℝ → ℝ → ℂ) : IsLinearizedNLS u 0 :=
  isLinearizedNLS_iff_aux.mpr (isLinearizedAux_zero 0 u)

/-- The zero field solves `PDE.IsLinearizedShiftedNLS u` around every background $u$. -/
@[simp] lemma isLinearizedShiftedNLS_zero (u : ℝ → ℝ → ℂ) : IsLinearizedShiftedNLS u 0 :=
  isLinearizedShiftedNLS_iff_aux.mpr (isLinearizedAux_zero (-2) u)

private lemma conj_cexp_I_mul_mul (ω t : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by rw [← Complex.exp_conj]; simp

private lemma isLinearizedAux_nlsPhaseGauge_of {α ω : ℝ} {u w : ℝ → ℝ → ℂ}
    (hw : IsLinearizedAux (α - ω) u w) :
    IsLinearizedAux α (nlsPhaseGauge ω u) (nlsPhaseGauge ω w) := by
  obtain ⟨hdt, hdx, hpde⟩ := hw
  refine ⟨fun t x ↦ (hasDerivAt_nlsPhaseGauge_time (hdt t x).hasDerivAt).differentiableAt,
    fun t ↦ contDiff_const.mul (hdx t), fun t x ↦ ?_⟩
  have hx2 : iteratedDeriv 2 (nlsPhaseGauge ω w t) x =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * iteratedDeriv 2 (w t) x :=
    iteratedDeriv_const_mul _ (hdx t).contDiffAt
  have hexp_cancel : (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) ^ 2 *
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    rw [sq, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [(hasDerivAt_nlsPhaseGauge_time (ω := ω) (hdt t x).hasDerivAt).deriv, hx2, norm_nlsPhaseGauge]
  simp only [nlsPhaseGauge_apply, map_mul, conj_cexp_I_mul_mul]
  have hp := hpde t x; push_cast at hp hexp_cancel ⊢
  linear_combination Complex.exp (Complex.I * ω * t) * hp +
    Complex.exp (Complex.I * ω * t) * ω * w t x * Complex.I_mul_I +
    2 * (u t x) ^ 2 * starRingEnd ℂ (w t x) * hexp_cancel

private lemma IsLinearizedAux.add {α : ℝ} {u w₁ w₂ : ℝ → ℝ → ℂ}
    (hw₁ : IsLinearizedAux α u w₁) (hw₂ : IsLinearizedAux α u w₂) :
    IsLinearizedAux α u (w₁ + w₂) := by
  obtain ⟨hdt₁, hdx₁, hp₁⟩ := hw₁; obtain ⟨hdt₂, hdx₂, hp₂⟩ := hw₂
  refine ⟨fun t x ↦ (hdt₁ t x).add (hdt₂ t x), fun t ↦ (hdx₁ t).add (hdx₂ t), fun t x ↦ ?_⟩
  have hdt : deriv (fun s ↦ (w₁ + w₂) s x) t =
      deriv (fun s ↦ w₁ s x) t + deriv (fun s ↦ w₂ s x) t :=
    ((hdt₁ t x).hasDerivAt.fun_add (hdt₂ t x).hasDerivAt).deriv
  have hdx : iteratedDeriv 2 ((w₁ + w₂) t) x =
      iteratedDeriv 2 (w₁ t) x + iteratedDeriv 2 (w₂ t) x :=
    iteratedDeriv_add (hdx₁ t).contDiffAt (hdx₂ t).contDiffAt
  rw [hdt, hdx]; simp only [Pi.add_apply, map_add]; linear_combination hp₁ t x + hp₂ t x

private lemma IsLinearizedAux.neg {α : ℝ} {u w : ℝ → ℝ → ℂ} (hw : IsLinearizedAux α u w) :
    IsLinearizedAux α u (-w) := by
  obtain ⟨hdt, hdx, hp⟩ := hw
  refine ⟨fun t x ↦ (hdt t x).neg, fun t ↦ (hdx t).neg, fun t x ↦ ?_⟩
  have hd : deriv (fun s ↦ (-w) s x) t = -deriv (fun s ↦ w s x) t :=
    (hdt t x).hasDerivAt.fun_neg.deriv
  have hx : iteratedDeriv 2 ((-w) t) x = -iteratedDeriv 2 (w t) x := iteratedDeriv_neg 2 (w t) x
  rw [hd, hx]; simp only [Pi.neg_apply, map_neg]; linear_combination -(hp t x)

private lemma IsLinearizedAux.sub {α : ℝ} {u w₁ w₂ : ℝ → ℝ → ℂ}
    (hw₁ : IsLinearizedAux α u w₁) (hw₂ : IsLinearizedAux α u w₂) :
    IsLinearizedAux α u (w₁ - w₂) := by simpa only [sub_eq_add_neg] using hw₁.add hw₂.neg

private lemma IsLinearizedAux.real_smul {α : ℝ} {u w : ℝ → ℝ → ℂ}
    (hw : IsLinearizedAux α u w) (c : ℝ) : IsLinearizedAux α u (c • w) := by
  obtain ⟨hdt, hdx, hp⟩ := hw
  rw [show c • w = fun t x ↦ (c : ℂ) * w t x from funext fun _ ↦ funext fun _ ↦ Complex.real_smul]
  refine ⟨fun t x ↦ (hdt t x).const_mul (c : ℂ), fun t ↦ contDiff_const.mul (hdx t), fun t x ↦ ?_⟩
  have hx2 : iteratedDeriv 2 (fun y ↦ (c : ℂ) * w t y) x = (c : ℂ) * iteratedDeriv 2 (w t) x :=
    iteratedDeriv_const_mul (c : ℂ) (hdx t).contDiffAt
  rw [((hdt t x).hasDerivAt.const_mul (c : ℂ)).deriv, hx2]
  simp only [map_mul, Complex.conj_ofReal]; linear_combination (c : ℂ) * hp t x

private lemma IsLinearizedAux.translate_space {α : ℝ} {u w : ℝ → ℝ → ℂ}
    (hw : IsLinearizedAux α u w) (x₀ : ℝ) :
    IsLinearizedAux α (fun t x ↦ u t (x - x₀)) (fun t x ↦ w t (x - x₀)) := by
  obtain ⟨hdt, hdx, hp⟩ := hw
  refine ⟨fun t x ↦ hdt t (x - x₀), fun t ↦ (hdx t).comp (contDiff_id.sub contDiff_const),
    fun t x ↦ ?_⟩
  rw [iteratedDeriv_comp_sub_const]; exact hp t (x - x₀)

private lemma IsLinearizedAux.reflect_space {α : ℝ} {u w : ℝ → ℝ → ℂ}
    (hw : IsLinearizedAux α u w) :
    IsLinearizedAux α (fun t x ↦ u t (-x)) (fun t x ↦ w t (-x)) := by
  obtain ⟨hdt, hdx, hp⟩ := hw
  refine ⟨fun t x ↦ hdt t (-x), fun t ↦ (hdx t).comp contDiff_neg, fun t x ↦ ?_⟩
  rw [iteratedDeriv_comp_neg]; simpa using hp t (-x)

section LinearizedAPI
variable {u w w₁ w₂ : ℝ → ℝ → ℂ}

/-- Phase-gauge equivalence for linearized focusing NLS: $\mathcal{G}_2(w)$ solves
`PDE.IsLinearizedNLS` around $\mathcal{G}_2(u)$ if and only if $w$ solves
`PDE.IsLinearizedShiftedNLS` around $u$. -/
theorem isLinearizedNLS_nlsPhaseGauge_iff :
    IsLinearizedNLS (nlsPhaseGauge 2 u) (nlsPhaseGauge 2 w) ↔ IsLinearizedShiftedNLS u w := by
  rw [isLinearizedNLS_iff_aux, isLinearizedShiftedNLS_iff_aux]
  refine ⟨fun hg ↦ ?_, fun hw ↦
    isLinearizedAux_nlsPhaseGauge_of (α := 0) (ω := 2) (by simpa only [zero_sub] using hw)⟩
  have hg' : IsLinearizedAux (-2 - -2) (nlsPhaseGauge 2 u) (nlsPhaseGauge 2 w) := by
    simpa only [sub_neg_eq_add, neg_add_cancel] using hg
  have hback := isLinearizedAux_nlsPhaseGauge_of hg'
  rwa [nlsPhaseGauge_neg_self, nlsPhaseGauge_neg_self] at hback

/-- Sum of two solutions of `PDE.IsLinearizedNLS u`. -/
theorem IsLinearizedNLS.add (hw₁ : IsLinearizedNLS u w₁) (hw₂ : IsLinearizedNLS u w₂) :
    IsLinearizedNLS u (w₁ + w₂) :=
  isLinearizedNLS_iff_aux.mpr
    ((isLinearizedNLS_iff_aux.mp hw₁).add (isLinearizedNLS_iff_aux.mp hw₂))

/-- Negation of a solution of `PDE.IsLinearizedNLS u`. -/
theorem IsLinearizedNLS.neg (hw : IsLinearizedNLS u w) : IsLinearizedNLS u (-w) :=
  isLinearizedNLS_iff_aux.mpr (isLinearizedNLS_iff_aux.mp hw).neg

/-- Difference of two solutions of `PDE.IsLinearizedNLS u`. -/
theorem IsLinearizedNLS.sub (hw₁ : IsLinearizedNLS u w₁) (hw₂ : IsLinearizedNLS u w₂) :
    IsLinearizedNLS u (w₁ - w₂) :=
  isLinearizedNLS_iff_aux.mpr
    ((isLinearizedNLS_iff_aux.mp hw₁).sub (isLinearizedNLS_iff_aux.mp hw₂))

/-- Real scalar multiple `c • w` of a solution of `PDE.IsLinearizedNLS u`. -/
theorem IsLinearizedNLS.real_smul (hw : IsLinearizedNLS u w) (c : ℝ) :
    IsLinearizedNLS u (c • w) :=
  isLinearizedNLS_iff_aux.mpr ((isLinearizedNLS_iff_aux.mp hw).real_smul c)

/-- Sum of two solutions of `PDE.IsLinearizedShiftedNLS u`. -/
theorem IsLinearizedShiftedNLS.add (hw₁ : IsLinearizedShiftedNLS u w₁)
    (hw₂ : IsLinearizedShiftedNLS u w₂) : IsLinearizedShiftedNLS u (w₁ + w₂) :=
  isLinearizedShiftedNLS_iff_aux.mpr
    ((isLinearizedShiftedNLS_iff_aux.mp hw₁).add (isLinearizedShiftedNLS_iff_aux.mp hw₂))

/-- Negation of a solution of `PDE.IsLinearizedShiftedNLS u`. -/
theorem IsLinearizedShiftedNLS.neg (hw : IsLinearizedShiftedNLS u w) :
    IsLinearizedShiftedNLS u (-w) :=
  isLinearizedShiftedNLS_iff_aux.mpr (isLinearizedShiftedNLS_iff_aux.mp hw).neg

/-- Difference of two solutions of `PDE.IsLinearizedShiftedNLS u`. -/
theorem IsLinearizedShiftedNLS.sub (hw₁ : IsLinearizedShiftedNLS u w₁)
    (hw₂ : IsLinearizedShiftedNLS u w₂) : IsLinearizedShiftedNLS u (w₁ - w₂) :=
  isLinearizedShiftedNLS_iff_aux.mpr
    ((isLinearizedShiftedNLS_iff_aux.mp hw₁).sub (isLinearizedShiftedNLS_iff_aux.mp hw₂))

/-- Real scalar multiple `c • w` of a solution of `PDE.IsLinearizedShiftedNLS u`. -/
theorem IsLinearizedShiftedNLS.real_smul (hw : IsLinearizedShiftedNLS u w) (c : ℝ) :
    IsLinearizedShiftedNLS u (c • w) :=
  isLinearizedShiftedNLS_iff_aux.mpr ((isLinearizedShiftedNLS_iff_aux.mp hw).real_smul c)

/-- Spatial translation covariance for `PDE.IsLinearizedShiftedNLS`. -/
theorem IsLinearizedShiftedNLS.translate_space (hw : IsLinearizedShiftedNLS u w) (x₀ : ℝ) :
    IsLinearizedShiftedNLS (fun t x ↦ u t (x - x₀)) (fun t x ↦ w t (x - x₀)) :=
  isLinearizedShiftedNLS_iff_aux.mpr ((isLinearizedShiftedNLS_iff_aux.mp hw).translate_space x₀)

/-- Spatial translation equivalence for `PDE.IsLinearizedShiftedNLS`. -/
theorem isLinearizedShiftedNLS_translate_iff (x₀ : ℝ) :
    IsLinearizedShiftedNLS (fun t x ↦ u t (x - x₀)) (fun t x ↦ w t (x - x₀)) ↔
      IsLinearizedShiftedNLS u w :=
  ⟨fun h ↦ by simpa only [sub_neg_eq_add, add_sub_cancel_right] using h.translate_space (-x₀),
    fun h ↦ h.translate_space x₀⟩

/-- Spatial parity reflection covariance for `PDE.IsLinearizedShiftedNLS`. -/
theorem IsLinearizedShiftedNLS.reflect_space (hw : IsLinearizedShiftedNLS u w) :
    IsLinearizedShiftedNLS (fun t x ↦ u t (-x)) (fun t x ↦ w t (-x)) :=
  isLinearizedShiftedNLS_iff_aux.mpr (isLinearizedShiftedNLS_iff_aux.mp hw).reflect_space

/-- Spatial parity reflection equivalence for `PDE.IsLinearizedShiftedNLS`. -/
theorem isLinearizedShiftedNLS_reflect_iff :
    IsLinearizedShiftedNLS (fun t x ↦ u t (-x)) (fun t x ↦ w t (-x)) ↔
      IsLinearizedShiftedNLS u w :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.reflect_space, fun h ↦ h.reflect_space⟩

/-- Around a spatially even potential $u(t, -x) = u(t, x)$, reflecting $x \mapsto -x$ preserves
`PDE.IsLinearizedShiftedNLS u`. -/
theorem IsLinearizedShiftedNLS.reflect_of_even (hw : IsLinearizedShiftedNLS u w)
    (hu : ∀ t x : ℝ, u t (-x) = u t x) : IsLinearizedShiftedNLS u (fun t x ↦ w t (-x)) := by
  simpa only [show (fun t x ↦ u t (-x)) = u from funext fun t ↦ funext fun x ↦ hu t x] using
    hw.reflect_space

/-- Around a spatially even potential $u(t, -x) = u(t, x)$, the spatial even part
$\frac{1}{2}(w(t, x) + w(t, -x))$ solves `PDE.IsLinearizedShiftedNLS u`. -/
theorem IsLinearizedShiftedNLS.evenPart_of_even (hw : IsLinearizedShiftedNLS u w)
    (hu : ∀ t x : ℝ, u t (-x) = u t x) :
    IsLinearizedShiftedNLS u (fun t x ↦ (w t x + w t (-x)) / 2) := by
  convert (hw.add (hw.reflect_of_even hu)).real_smul (1 / 2 : ℝ) using 1
  ext t x; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul]; push_cast; ring

/-- Around a spatially even potential $u(t, -x) = u(t, x)$, the spatial odd part
$\frac{1}{2}(w(t, x) - w(t, -x))$ solves `PDE.IsLinearizedShiftedNLS u`. -/
theorem IsLinearizedShiftedNLS.oddPart_of_even (hw : IsLinearizedShiftedNLS u w)
    (hu : ∀ t x : ℝ, u t (-x) = u t x) :
    IsLinearizedShiftedNLS u (fun t x ↦ (w t x - w t (-x)) / 2) := by
  convert (hw.sub (hw.reflect_of_even hu)).real_smul (1 / 2 : ℝ) using 1
  ext t x; simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul]; push_cast; ring

end LinearizedAPI

private lemma hasDerivAt_conj_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf

/-- Parametric differentiation invariance for `PDE.IsLinearizedShiftedNLS`: if $W(\mu)$ solves
`PDE.IsLinearizedShiftedNLS u (W μ)` for all $\mu$ near $\mu_0$ and $\partial_\mu$ commutes at
$\mu_0$ with $\partial_t$ and $\partial_x^2$, then $W' = \partial_\mu W(\mu_0)$ solves
`PDE.IsLinearizedShiftedNLS u W'`. -/
theorem isLinearizedShiftedNLS_of_param_deriv {μ₀ : ℝ} {u W' : ℝ → ℝ → ℂ} {W : ℝ → ℝ → ℝ → ℂ}
    (hW : ∀ᶠ μ in 𝓝 μ₀, IsLinearizedShiftedNLS u (W μ))
    (hW'_dt : ∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ W' s x) t)
    (hW'_dx : ∀ t : ℝ, ContDiff ℝ 2 (W' t))
    (hW_pt : ∀ t x : ℝ, HasDerivAt (fun μ ↦ W μ t x) (W' t x) μ₀)
    (hW_dt : ∀ t x : ℝ,
      HasDerivAt (fun μ ↦ deriv (fun s ↦ W μ s x) t) (deriv (fun s ↦ W' s x) t) μ₀)
    (hW_dx2 : ∀ t x : ℝ,
      HasDerivAt (fun μ ↦ iteratedDeriv 2 (W μ t) x) (iteratedDeriv 2 (W' t) x) μ₀) :
    IsLinearizedShiftedNLS u W' := by
  refine isLinearizedShiftedNLS_iff.mpr ⟨hW'_dt, hW'_dx, fun t x ↦ ?_⟩
  let F : ℝ → ℂ := fun μ ↦
    Complex.I * deriv (fun s ↦ W μ s x) t + iteratedDeriv 2 (W μ t) x +
      (4 * ‖u t x‖ ^ 2 - 2 : ℝ) * W μ t x + 2 * (u t x) ^ 2 * starRingEnd ℂ (W μ t x)
  have hF_zero : HasDerivAt F 0 μ₀ :=
    (hasDerivAt_const μ₀ (0 : ℂ)).congr_of_eventuallyEq
      (hW.mono fun μ hμ ↦ (isLinearizedShiftedNLS_iff.mp hμ).2.2 t x)
  exact (((((hW_dt t x).const_mul Complex.I).add (hW_dx2 t x)).add
    ((hW_pt t x).const_mul _)).add
    ((hasDerivAt_conj_comp (hW_pt t x)).const_mul (2 * (u t x) ^ 2))).unique hF_zero

/-! ### 3. Zakharov–Shabat Lax matrices and zero-curvature equivalence -/

/-- The third Pauli matrix $\sigma_3 = \mathrm{diag}(1, -1)$ in $M_2(\mathbb{C})$. -/
def zsPauli3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Definitional unfolding of `PDE.zsPauli3`. -/
lemma zsPauli3_def : zsPauli3 = !![1, 0; 0, -1] := by rfl

/-- Entry `(0, 0)` of `PDE.zsPauli3`. -/
@[simp, grind =] lemma zsPauli3_zero_zero : zsPauli3 0 0 = 1 := by rfl

/-- Entry `(0, 1)` of `PDE.zsPauli3`. -/
@[simp, grind =] lemma zsPauli3_zero_one : zsPauli3 0 1 = 0 := by rfl

/-- Entry `(1, 0)` of `PDE.zsPauli3`. -/
@[simp, grind =] lemma zsPauli3_one_zero : zsPauli3 1 0 = 0 := by rfl

/-- Entry `(1, 1)` of `PDE.zsPauli3`. -/
@[simp, grind =] lemma zsPauli3_one_one : zsPauli3 1 1 = -1 := by rfl

/-- `PDE.zsPauli3` is traceless. -/
@[simp, grind =] lemma trace_zsPauli3 : zsPauli3.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- `PDE.zsPauli3` squares to the $2 \times 2$ identity matrix. -/
@[simp, grind =] lemma zsPauli3_sq : zsPauli3 ^ 2 = 1 := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Zakharov–Shabat spatial Lax matrix $\mathcal{L}_{\mathrm{ZS}}(u, \lambda)$. -/
def zsLaxX (u lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * lam, Complex.I * u; Complex.I * starRingEnd ℂ u, Complex.I * lam]

/-- Definitional unfolding of `PDE.zsLaxX`. -/
lemma zsLaxX_def (u lam : ℂ) :
    zsLaxX u lam =
      !![-Complex.I * lam, Complex.I * u; Complex.I * starRingEnd ℂ u, Complex.I * lam] := by rfl

/-- Entry `(0, 0)` of `PDE.zsLaxX`. -/
@[simp, grind =] lemma zsLaxX_zero_zero (u lam : ℂ) : zsLaxX u lam 0 0 = -Complex.I * lam := by rfl

/-- Entry `(0, 1)` of `PDE.zsLaxX`. -/
@[simp, grind =] lemma zsLaxX_zero_one (u lam : ℂ) : zsLaxX u lam 0 1 = Complex.I * u := by rfl

/-- Entry `(1, 0)` of `PDE.zsLaxX`. -/
@[simp, grind =]
lemma zsLaxX_one_zero (u lam : ℂ) : zsLaxX u lam 1 0 = Complex.I * starRingEnd ℂ u := by rfl

/-- Entry `(1, 1)` of `PDE.zsLaxX`. -/
@[simp, grind =] lemma zsLaxX_one_one (u lam : ℂ) : zsLaxX u lam 1 1 = Complex.I * lam := by rfl

/-- The Zakharov–Shabat spatial Lax matrix is traceless. -/
@[simp, grind =] lemma trace_zsLaxX (u lam : ℂ) : (zsLaxX u lam).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Zakharov–Shabat temporal Lax matrix $\mathcal{V}_{\mathrm{ZS}}(u, u_x, \lambda)$. -/
def zsLaxT (u ux lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * Complex.I * lam ^ 2 + Complex.I * (‖u‖ ^ 2 : ℝ), 2 * Complex.I * lam * u - ux;
    2 * Complex.I * lam * starRingEnd ℂ u + starRingEnd ℂ ux,
    2 * Complex.I * lam ^ 2 - Complex.I * (‖u‖ ^ 2 : ℝ)]

/-- Definitional unfolding of `PDE.zsLaxT`. -/
lemma zsLaxT_def (u ux lam : ℂ) :
    zsLaxT u ux lam =
      !![-2 * Complex.I * lam ^ 2 + Complex.I * (‖u‖ ^ 2 : ℝ), 2 * Complex.I * lam * u - ux;
        2 * Complex.I * lam * starRingEnd ℂ u + starRingEnd ℂ ux,
        2 * Complex.I * lam ^ 2 - Complex.I * (‖u‖ ^ 2 : ℝ)] := by rfl

/-- Entry `(0, 0)` of `PDE.zsLaxT`. -/
@[simp, grind =] lemma zsLaxT_zero_zero (u ux lam : ℂ) :
    zsLaxT u ux lam 0 0 = -2 * Complex.I * lam ^ 2 + Complex.I * (‖u‖ ^ 2 : ℝ) := by rfl

/-- Entry `(0, 1)` of `PDE.zsLaxT`. -/
@[simp, grind =] lemma zsLaxT_zero_one (u ux lam : ℂ) :
    zsLaxT u ux lam 0 1 = 2 * Complex.I * lam * u - ux := by rfl

/-- Entry `(1, 0)` of `PDE.zsLaxT`. -/
@[simp, grind =] lemma zsLaxT_one_zero (u ux lam : ℂ) :
    zsLaxT u ux lam 1 0 = 2 * Complex.I * lam * starRingEnd ℂ u + starRingEnd ℂ ux := by rfl

/-- Entry `(1, 1)` of `PDE.zsLaxT`. -/
@[simp, grind =] lemma zsLaxT_one_one (u ux lam : ℂ) :
    zsLaxT u ux lam 1 1 = 2 * Complex.I * lam ^ 2 - Complex.I * (‖u‖ ^ 2 : ℝ) := by rfl

/-- The Zakharov–Shabat temporal Lax matrix is traceless. -/
@[simp, grind =] lemma trace_zsLaxT (u ux lam : ℂ) : (zsLaxT u ux lam).trace = 0 := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, zsLaxT_zero_zero, zsLaxT_one_one]
  ring

/-- Background-shifted Zakharov–Shabat temporal Lax matrix
$\mathcal{V}_{\mathrm{ZS}}^{\mathrm{sh}}(u, u_x, \lambda) =
\mathcal{V}_{\mathrm{ZS}}(u, u_x, \lambda) - i\sigma_3$. -/
def zsShiftedLaxT (u ux lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  zsLaxT u ux lam - Complex.I • zsPauli3

/-- Definitional unfolding of `PDE.zsShiftedLaxT`. -/
lemma zsShiftedLaxT_def (u ux lam : ℂ) :
    zsShiftedLaxT u ux lam = zsLaxT u ux lam - Complex.I • zsPauli3 := by rfl

/-- Entry `(0, 0)` of `PDE.zsShiftedLaxT`. -/
@[simp, grind =] lemma zsShiftedLaxT_zero_zero (u ux lam : ℂ) :
    zsShiftedLaxT u ux lam 0 0 = -2 * Complex.I * lam ^ 2 + Complex.I * (‖u‖ ^ 2 - 1 : ℝ) := by
  simp only [zsShiftedLaxT_def, Matrix.sub_apply, Matrix.smul_apply, zsLaxT_zero_zero,
    zsPauli3_zero_zero, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring

/-- Entry `(0, 1)` of `PDE.zsShiftedLaxT`. -/
@[simp, grind =] lemma zsShiftedLaxT_zero_one (u ux lam : ℂ) :
    zsShiftedLaxT u ux lam 0 1 = 2 * Complex.I * lam * u - ux := by simp [zsShiftedLaxT_def]

/-- Entry `(1, 0)` of `PDE.zsShiftedLaxT`. -/
@[simp, grind =] lemma zsShiftedLaxT_one_zero (u ux lam : ℂ) :
    zsShiftedLaxT u ux lam 1 0 = 2 * Complex.I * lam * starRingEnd ℂ u + starRingEnd ℂ ux := by
  simp [zsShiftedLaxT_def]

/-- Entry `(1, 1)` of `PDE.zsShiftedLaxT`. -/
@[simp, grind =] lemma zsShiftedLaxT_one_one (u ux lam : ℂ) :
    zsShiftedLaxT u ux lam 1 1 = 2 * Complex.I * lam ^ 2 - Complex.I * (‖u‖ ^ 2 - 1 : ℝ) := by
  simp only [zsShiftedLaxT_def, Matrix.sub_apply, Matrix.smul_apply, zsLaxT_one_one,
    zsPauli3_one_one, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring

/-- The background-shifted Zakharov–Shabat temporal Lax matrix is traceless. -/
@[simp, grind =] lemma trace_zsShiftedLaxT (u ux lam : ℂ) : (zsShiftedLaxT u ux lam).trace = 0 := by
  rw [zsShiftedLaxT_def, Matrix.trace_sub, Matrix.trace_smul, trace_zsLaxT, trace_zsPauli3,
    smul_zero, sub_zero]

private lemma ofReal_norm_sq_eq_mul_conj (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma coe_norm_sq_eq_mul_conj (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  exact_mod_cast ofReal_norm_sq_eq_mul_conj z

private def zsLaxTAux (α : ℝ) (u ux lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  zsLaxT u ux lam + ((α : ℂ) * Complex.I) • zsPauli3

private lemma zsZeroCurvatureAux_eq (α : ℝ) (u₀ ut ux uxx lam : ℂ) :
    !![0, Complex.I * ut; Complex.I * starRingEnd ℂ ut, 0] -
        !![Complex.I * (ux * starRingEnd ℂ u₀ + u₀ * starRingEnd ℂ ux),
          2 * Complex.I * lam * ux - uxx;
          2 * Complex.I * lam * starRingEnd ℂ ux + starRingEnd ℂ uxx,
          -Complex.I * (ux * starRingEnd ℂ u₀ + u₀ * starRingEnd ℂ ux)] +
        Matrix.adCommutator (zsLaxX u₀ lam) (zsLaxTAux α u₀ ux lam) =
      !![0, Complex.I * ut + uxx + (2 * (‖u₀‖ ^ 2 + α) : ℝ) * u₀;
        -starRingEnd ℂ (Complex.I * ut + uxx + (2 * (‖u₀‖ ^ 2 + α) : ℝ) * u₀), 0] := by
  ext i j
  rw [zsLaxTAux, Matrix.add_apply, Matrix.sub_apply, Matrix.adCommutator_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · simp only [Fin.isValue, zsPauli3_zero_zero, zsPauli3_zero_one, zsPauli3_one_zero,
      zsLaxX_zero_zero, zsLaxX_zero_one, zsLaxX_one_zero, zsLaxT_zero_zero, zsLaxT_zero_one,
      zsLaxT_one_zero]; ring
  · simp only [Fin.isValue, zsPauli3_zero_zero, zsPauli3_zero_one, zsPauli3_one_one,
      zsLaxX_zero_zero, zsLaxX_zero_one, zsLaxX_one_one, zsLaxT_zero_zero, zsLaxT_zero_one,
      zsLaxT_one_one]; push_cast; rw [coe_norm_sq_eq_mul_conj]
    linear_combination (-2 * u₀ ^ 2 * starRingEnd ℂ u₀ - 2 * (α : ℂ) * u₀) * Complex.I_mul_I
  · simp only [Fin.isValue, zsPauli3_zero_zero, zsPauli3_one_zero, zsPauli3_one_one,
      zsLaxX_zero_zero, zsLaxX_one_zero, zsLaxX_one_one, zsLaxT_zero_zero, zsLaxT_one_zero,
      zsLaxT_one_one, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; rw [coe_norm_sq_eq_mul_conj]
    linear_combination (2 * u₀ * (starRingEnd ℂ u₀) ^ 2 +
      2 * (α : ℂ) * starRingEnd ℂ u₀) * Complex.I_mul_I
  · simp only [Fin.isValue, zsPauli3_zero_one, zsPauli3_one_zero, zsPauli3_one_one,
      zsLaxX_zero_one, zsLaxX_one_zero, zsLaxX_one_one, zsLaxT_zero_one, zsLaxT_one_zero,
      zsLaxT_one_one]; ring

/-- Algebraic Zakharov–Shabat zero-curvature identity: the curvature matrix $L_t - V_x + [L, V]$ is
off-diagonal and independent of $\lambda$, with $(0, 1)$ entry $i u_t + u_{xx} + 2|u_0|^2 u_0$. -/
theorem zsZeroCurvature_eq (u₀ ut ux uxx lam : ℂ) :
    !![0, Complex.I * ut; Complex.I * starRingEnd ℂ ut, 0] -
        !![Complex.I * (ux * starRingEnd ℂ u₀ + u₀ * starRingEnd ℂ ux),
          2 * Complex.I * lam * ux - uxx;
          2 * Complex.I * lam * starRingEnd ℂ ux + starRingEnd ℂ uxx,
          -Complex.I * (ux * starRingEnd ℂ u₀ + u₀ * starRingEnd ℂ ux)] +
        Matrix.adCommutator (zsLaxX u₀ lam) (zsLaxT u₀ ux lam) =
      !![0, Complex.I * ut + uxx + (2 * ‖u₀‖ ^ 2 : ℝ) * u₀;
        -starRingEnd ℂ (Complex.I * ut + uxx + (2 * ‖u₀‖ ^ 2 : ℝ) * u₀), 0] := by
  simpa only [zsLaxTAux, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] using
    zsZeroCurvatureAux_eq 0 u₀ ut ux uxx lam

/-- Algebraic background-shifted Zakharov–Shabat zero-curvature identity: the shifted curvature
matrix $L_t - V_x + [L, V^{\mathrm{sh}}]$ is off-diagonal and independent of $\lambda$, with
$(0, 1)$ entry $i u_t + u_{xx} + 2(|u_0|^2 - 1) u_0$. -/
theorem zsShiftedZeroCurvature_eq (u₀ ut ux uxx lam : ℂ) :
    !![0, Complex.I * ut; Complex.I * starRingEnd ℂ ut, 0] -
        !![Complex.I * (ux * starRingEnd ℂ u₀ + u₀ * starRingEnd ℂ ux),
          2 * Complex.I * lam * ux - uxx;
          2 * Complex.I * lam * starRingEnd ℂ ux + starRingEnd ℂ uxx,
          -Complex.I * (ux * starRingEnd ℂ u₀ + u₀ * starRingEnd ℂ ux)] +
        Matrix.adCommutator (zsLaxX u₀ lam) (zsShiftedLaxT u₀ ux lam) =
      !![0, Complex.I * ut + uxx + (2 * (‖u₀‖ ^ 2 - 1) : ℝ) * u₀;
        -starRingEnd ℂ (Complex.I * ut + uxx + (2 * (‖u₀‖ ^ 2 - 1) : ℝ) * u₀), 0] := by
  simpa only [zsLaxTAux, zsShiftedLaxT_def, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    neg_smul, ← sub_eq_add_neg] using zsZeroCurvatureAux_eq (-1) u₀ ut ux uxx lam

private lemma hasEntryDerivAt_zsLaxX {f : ℝ → ℂ} {ut : ℂ} {t : ℝ} (hf : HasDerivAt f ut t)
    (lam : ℂ) :
    Matrix.HasEntryDerivAt (fun s ↦ zsLaxX (f s) lam)
      !![0, Complex.I * ut; Complex.I * starRingEnd ℂ ut, 0] t := by
  rw [Matrix.hasEntryDerivAt_iff]; intro i j; fin_cases i <;> fin_cases j
  · exact hasDerivAt_const t (-Complex.I * lam)
  · exact hf.const_mul Complex.I
  · exact (hasDerivAt_conj_comp hf).const_mul Complex.I
  · exact hasDerivAt_const t (Complex.I * lam)

private lemma hasEntryDerivAt_zsLaxTAux (α : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (lam : ℂ)
    (x : ℝ) :
    Matrix.HasEntryDerivAt (fun y ↦ zsLaxTAux α (g y) (deriv g y) lam)
      !![Complex.I * (deriv g x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (deriv g x)),
        2 * Complex.I * lam * deriv g x - iteratedDeriv 2 g x;
        2 * Complex.I * lam * starRingEnd ℂ (deriv g x) + starRingEnd ℂ (iteratedDeriv 2 g x),
        -Complex.I * (deriv g x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (deriv g x))] x := by
  have hg1 : HasDerivAt g (deriv g x) x :=
    (hg.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    have hd := (hg.differentiable_iteratedDeriv 1 (by decide : (1 : WithTop ℕ∞) < 2) x).hasDerivAt
    rw [iteratedDeriv_one] at hd; rwa [iteratedDeriv_succ, iteratedDeriv_one]
  have hnsq : HasDerivAt (fun y ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ))
      (deriv g x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (deriv g x)) x := by
    rw [show (fun y ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ)) = fun y ↦ g y * starRingEnd ℂ (g y) from
      funext fun y ↦ ofReal_norm_sq_eq_mul_conj (g y)]
    exact hg1.mul (hasDerivAt_conj_comp hg1)
  let V' : Matrix (Fin 2) (Fin 2) ℂ :=
    !![Complex.I * (deriv g x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (deriv g x)),
      2 * Complex.I * lam * deriv g x - iteratedDeriv 2 g x;
      2 * Complex.I * lam * starRingEnd ℂ (deriv g x) + starRingEnd ℂ (iteratedDeriv 2 g x),
      -Complex.I * (deriv g x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (deriv g x))]
  have h0 : Matrix.HasEntryDerivAt (fun y ↦ zsLaxT (g y) (deriv g y) lam) V' x := by
    rw [Matrix.hasEntryDerivAt_iff]; intro i j; fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, V', Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · simpa only [zsLaxT_zero_zero, zero_add] using
        (hasDerivAt_const x (-2 * Complex.I * lam ^ 2)).fun_add (hnsq.const_mul Complex.I)
    · simpa only [zsLaxT_zero_one] using (hg1.const_mul (2 * Complex.I * lam)).fun_sub hg2
    · simpa only [zsLaxT_one_zero] using
        ((hasDerivAt_conj_comp hg1).const_mul (2 * Complex.I * lam)).fun_add
          (hasDerivAt_conj_comp hg2)
    · simpa only [zsLaxT_one_one, zero_sub, neg_mul] using
        (hasDerivAt_const x (2 * Complex.I * lam ^ 2)).fun_sub (hnsq.const_mul Complex.I)
  simpa only [zsLaxTAux, add_zero] using
    h0.add (Matrix.HasEntryDerivAt.const (((α : ℂ) * Complex.I) • zsPauli3) x)

private lemma isNLSSolution_iff_zsZeroCurvatureAux (α : ℝ) {u : ℝ → ℝ → ℂ}
    (hc : ∀ t : ℝ, ContDiff ℝ 2 (u t)) (lam : ℂ) :
    IsNLSSolution 2 (fun s ↦ s + α) u ↔
      ∀ t x : ℝ, ∃ Lt Vx : Matrix (Fin 2) (Fin 2) ℂ,
        Matrix.HasEntryDerivAt (fun s ↦ zsLaxX (u s x) lam) Lt t ∧
          Matrix.HasEntryDerivAt (fun y ↦ zsLaxTAux α (u t y) (deriv (u t) y) lam) Vx x ∧
          Lt - Vx + Matrix.adCommutator (zsLaxX (u t x) lam)
            (zsLaxTAux α (u t x) (deriv (u t) x) lam) = 0 := by
  rw [isNLSSolution_iff]
  constructor
  · rintro ⟨hd, _, hpde⟩ t x
    refine ⟨_, _, hasEntryDerivAt_zsLaxX (hd t x).hasDerivAt lam,
      hasEntryDerivAt_zsLaxTAux α (hc t) lam x, ?_⟩
    rw [zsZeroCurvatureAux_eq, hpde t x, map_zero, neg_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro hzc
    have hd : ∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t := fun t x ↦ by
      obtain ⟨Lt, _, hLt, _, _⟩ := hzc t x
      have h01 : HasDerivAt (fun s ↦ Complex.I * u s x) (Lt 0 1) t := hLt.apply 0 1
      exact ((h01.const_mul (-Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          dsimp only; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        )).differentiableAt
    refine ⟨hd, hc, fun t x ↦ ?_⟩
    obtain ⟨Lt, Vx, hLt, hVx, hmat⟩ := hzc t x
    have hLt_eq : Lt = _ := Matrix.ext fun i j ↦
      (hLt.apply i j).unique ((hasEntryDerivAt_zsLaxX (hd t x).hasDerivAt lam).apply i j)
    have hVx_eq : Vx = _ := Matrix.ext fun i j ↦
      (hVx.apply i j).unique ((hasEntryDerivAt_zsLaxTAux α (hc t) lam x).apply i j)
    rw [hLt_eq, hVx_eq, zsZeroCurvatureAux_eq] at hmat
    simpa only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] using
      congrFun (congrFun hmat 0) 1

/-- Zero-curvature characterization of focusing cubic NLS: for spatially $C^2$ fields $u$,
`PaperLib.PDE.IsNLSSolution 2 id u` holds if and only if `PDE.zsLaxX` and `PDE.zsLaxT` admit
entrywise derivatives satisfying $\partial_t L - \partial_x V + [L, V] = 0$ at any fixed
$\lambda \in \mathbb{C}$. -/
theorem isNLSSolution_iff_zsZeroCurvature {u : ℝ → ℝ → ℂ}
    (hc : ∀ t : ℝ, ContDiff ℝ 2 (u t)) (lam : ℂ) :
    IsNLSSolution 2 id u ↔
      ∀ t x : ℝ, ∃ Lt Vx : Matrix (Fin 2) (Fin 2) ℂ,
        Matrix.HasEntryDerivAt (fun s ↦ zsLaxX (u s x) lam) Lt t ∧
          Matrix.HasEntryDerivAt (fun y ↦ zsLaxT (u t y) (deriv (u t) y) lam) Vx x ∧
          Lt - Vx + Matrix.adCommutator (zsLaxX (u t x) lam)
            (zsLaxT (u t x) (deriv (u t) x) lam) = 0 := by
  rw [show (id : ℝ → ℝ) = fun s ↦ s + 0 by ext s; simp]
  simpa only [zsLaxTAux, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] using
    isNLSSolution_iff_zsZeroCurvatureAux 0 hc lam

/-- Zero-curvature characterization of background-shifted focusing cubic NLS: for spatially $C^2$
fields $u$, `PaperLib.PDE.IsNLSSolution 2 (fun s ↦ s - 1) u` holds if and only if `PDE.zsLaxX` and
`PDE.zsShiftedLaxT` satisfy $\partial_t L - \partial_x V^{\mathrm{sh}} + [L, V^{\mathrm{sh}}] = 0$
at any fixed $\lambda \in \mathbb{C}$. -/
theorem isShiftedNLSSolution_iff_zsShiftedZeroCurvature {u : ℝ → ℝ → ℂ}
    (hc : ∀ t : ℝ, ContDiff ℝ 2 (u t)) (lam : ℂ) :
    IsNLSSolution 2 (fun s ↦ s - 1) u ↔
      ∀ t x : ℝ, ∃ Lt Vx : Matrix (Fin 2) (Fin 2) ℂ,
        Matrix.HasEntryDerivAt (fun s ↦ zsLaxX (u s x) lam) Lt t ∧
          Matrix.HasEntryDerivAt (fun y ↦ zsShiftedLaxT (u t y) (deriv (u t) y) lam) Vx x ∧
          Lt - Vx + Matrix.adCommutator (zsLaxX (u t x) lam)
            (zsShiftedLaxT (u t x) (deriv (u t) x) lam) = 0 := by
  simpa only [zsLaxTAux, zsShiftedLaxT_def, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    neg_smul, ← sub_eq_add_neg] using isNLSSolution_iff_zsZeroCurvatureAux (-1) hc lam

/-! ### 4. Non-vacuity and sharpness witnesses -/

/-- **Non-vacuity witness for `PDE.IsLinearizedShiftedNLS`**: around $u(t, x) = 1$, the Galilean
symmetry profile $w(t, x) = i x$ is jointly $C^\infty$, spatially non-constant at every time $t$,
and solves `PDE.IsLinearizedShiftedNLS u w`. -/
theorem exists_nonconstant_isLinearizedShiftedNLS :
    ∃ u w : ℝ → ℝ → ℂ, ContDiff ℝ ⊤ (Function.uncurry u) ∧
      IsNLSSolution 2 (fun s ↦ s - 1) u ∧ ContDiff ℝ ⊤ (Function.uncurry w) ∧
      IsLinearizedShiftedNLS u w ∧ ∀ t : ℝ, ∃ x₁ x₂ : ℝ, w t x₁ ≠ w t x₂ := by
  refine ⟨fun _ _ ↦ 1, fun _ x ↦ Complex.I * (x : ℂ), contDiff_const,
    isNLSSolution_const_one_shifted,
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd), ?_, fun _ ↦ ⟨0, 1, ?_⟩⟩
  · refine isLinearizedShiftedNLS_iff.mpr
      ⟨fun _ x ↦ differentiableAt_const (Complex.I * (x : ℂ)),
        fun _ ↦ contDiff_const.mul Complex.ofRealCLM.contDiff, fun t x ↦ ?_⟩
    have hx2 : iteratedDeriv 2 (fun y : ℝ ↦ Complex.I * (y : ℂ)) x = 0 := by
      have hd1 : deriv (fun y : ℝ ↦ Complex.I * (y : ℂ)) = fun _ ↦ Complex.I :=
        funext fun y ↦ (((hasDerivAt_id y).ofReal_comp.const_mul Complex.I).congr_deriv
          (by simp)).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    rw [deriv_const, hx2]
    simp only [norm_one, one_pow, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  · intro h; simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one] at h
    exact Complex.I_ne_zero h.symm

/-- **Non-tautology witness for `PDE.IsLinearizedShiftedNLS` and `PDE.IsLinearizedNLS`**: for every
background field $u$, the smooth field $(t, x) \mapsto t$ violates both linearized equations. -/
theorem exists_contDiff_not_isLinearizedShiftedNLS (u : ℝ → ℝ → ℂ) :
    ∃ w : ℝ → ℝ → ℂ, ContDiff ℝ ⊤ (Function.uncurry w) ∧ ¬ IsLinearizedShiftedNLS u w ∧
      ¬ IsLinearizedNLS u w := by
  have hdt : deriv (fun s : ℝ ↦ (s : ℂ)) 0 = 1 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
  refine ⟨fun t _ ↦ (t : ℂ), Complex.ofRealCLM.contDiff.comp contDiff_fst, fun hw ↦ ?_,
    fun hw ↦ ?_⟩
  · have hp := (isLinearizedShiftedNLS_iff.mp hw).2.2 0 0; rw [hdt] at hp; simp at hp
  · have hp := (isLinearizedNLS_iff.mp hw).2.2 0 0; rw [hdt] at hp; simp at hp

end PDE

end
