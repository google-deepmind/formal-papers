module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Basic.Complex.OfRealSub

/-!
# Linearized Shear-Flow Stability: Rayleigh, Fjørtoft, and Howard Semicircle Theorems

This module formalizes classical linearized inviscid stability theory for steady parallel shear
flows `(U(y), 0)` on `[a, b]` (`a < b`), governed by the Rayleigh eigenvalue problem
`(U(y) - c) (φ''(y) - k^2 φ(y)) - U''(y) φ(y) = 0` with `φ(a) = φ(b) = 0`.

## Main declarations

* `TauCeti.PDE.rayleighDirichletEnergy`, `TauCeti.PDE.IsRayleighEigenmodeOn`,
  `TauCeti.PDE.IsUnstableRayleighModeOn`: Rayleigh Dirichlet functional, classical shear
  eigenmodes, complex-conjugate symmetry, and strictly unstable modes (`0 < c.im`).
* `TauCeti.PDE.IsRayleighEigenmodeOn.rayleigh_integral_identity`,
  `TauCeti.PDE.IsRayleighEigenmodeOn.integral_second_deriv_div_norm_sq_eq_zero`,
  `TauCeti.PDE.IsRayleighEigenmodeOn.integral_second_deriv_mul_sub_re_eq_neg_energy`,
  `TauCeti.PDE.IsRayleighEigenmodeOn.rayleighDirichletEnergy_pos`: Rayleigh's quotient integral
  identities and strict positivity of the $L^2$ and Dirichlet functionals.
* `TauCeti.PDE.IsRayleighEigenmodeOn.exists_inflection_point`,
  `TauCeti.PDE.IsRayleighEigenmodeOn.exists_fjortoft_point`, `TauCeti.PDE.poiseuilleProfile`,
  `TauCeti.PDE.cubicShearProfile`: Rayleigh's inflection-point theorem, Fjørtoft's necessary
  criterion, stability of Poiseuille (`1 - y^2`) and cubic (`y^3`) flows, and neutral witnesses.
* `TauCeti.PDE.howardDisplacement`, `TauCeti.PDE.IsRayleighEigenmodeOn.howard_divergence_eq_zero`,
  `TauCeti.PDE.IsRayleighEigenmodeOn.howard_semicircle_le`: Howard's reduced displacement
  `W = φ / (U - c)`, quadratic integral and moment identities, and semicircle bounds.

## References

* Dušan Božić, Anubhav Dwivedi, Mihailo R. Jovanović, *From oblique-wave forcing to streak
  reinforcement: A perturbation-based frequency-response framework*, arXiv:2602.09137 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE
open _root_.MeasureTheory Set

/-! ### Private analytic and complex-arithmetic helpers -/
private lemma deriv_deriv_conj_real (φ : ℝ → ℂ) (y : ℝ) :
    deriv (deriv (fun s ↦ starRingEnd ℂ (φ s))) y = starRingEnd ℂ (deriv (deriv φ) y) := by
  simp only [← Complex.star_def, deriv.star' (𝕜 := ℝ), deriv.star (𝕜 := ℝ)]

private lemma div_ofReal_sub_norm_sq_parts (u d r : ℝ) (c : ℂ) :
    (((d : ℂ) / ((u : ℂ) - c)) * (r : ℂ) ^ 2).re = d * (u - c.re) / ‖(u : ℂ) - c‖ ^ 2 * r ^ 2 ∧
      (((d : ℂ) / ((u : ℂ) - c)) * (r : ℂ) ^ 2).im = c.im * (d / ‖(u : ℂ) - c‖ ^ 2 * r ^ 2) := by
  rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.inv_def]
  constructor <;>
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.normSq_eq_norm_sq]; ring

private lemma integral_pos_of_pos_on_Ioo {a b : ℝ} {g w : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hw : ContinuousOn w (Icc a b)) (hwb : w b = 0)
    (hw_nonneg : ∀ y ∈ Ioo a b, 0 ≤ w y) (hw_pos : ∃ y₀ ∈ Ioo a b, 0 < w y₀)
    (hg_pos : ∀ y ∈ Ioo a b, 0 < g y) : 0 < ∫ y in a..b, g y * w y := by
  obtain ⟨y₀, hy₀, hw₀⟩ := hw_pos
  refine intervalIntegral.integral_pos hab (hg.mul hw) (fun y hy ↦ ?_)
    ⟨y₀, Ioo_subset_Icc_self hy₀, mul_pos (hg_pos y₀ hy₀) hw₀⟩
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · simp [hwb]
  · exact mul_nonneg (hg_pos y ⟨hy.1, hlt⟩).le (hw_nonneg y ⟨hy.1, hlt⟩)

private lemma pos_on_Ioo_of_ne_zero {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hne : ∀ y ∈ Ioo a b, g y ≠ 0) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo a b) (hg₀ : 0 < g y₀) :
    ∀ y ∈ Ioo a b, 0 < g y := fun y hy ↦ by
  rcases lt_or_gt_of_ne (hne y hy) with hlt | hgt
  · exfalso
    obtain ⟨z, hz, hgz⟩ := isPreconnected_Ioo.intermediate_value₂ hy hy₀
      (hg.mono Ioo_subset_Icc_self) continuousOn_const hlt.le hg₀.le
    exact hne z hz hgz
  · exact hgt

private lemma integral_norm_sq_pos_of_Ioo {a b : ℝ} {ψ : ℝ → ℂ} (hab : a < b)
    (hψ : ContinuousOn ψ (Icc a b)) (hne : ∃ y₀ ∈ Ioo a b, ψ y₀ ≠ 0) :
    0 < ∫ y in a..b, ‖ψ y‖ ^ 2 := by
  obtain ⟨y₀, hy₀, hψ₀⟩ := hne
  exact intervalIntegral.integral_pos hab ((continuous_norm.comp_continuousOn hψ).pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨y₀, Ioo_subset_Icc_self hy₀, sq_pos_of_pos (norm_pos_iff.mpr hψ₀)⟩

private lemma integral_norm_deriv_sq_pos_of_Ioo {a b : ℝ} {ψ : ℝ → ℂ} (hab : a < b)
    (hψ : Differentiable ℝ ψ) (hψ' : ContinuousOn (deriv ψ) (Icc a b)) (ha : ψ a = 0)
    (hne : ∃ y₀ ∈ Ioo a b, ψ y₀ ≠ 0) : 0 < ∫ y in a..b, ‖deriv ψ y‖ ^ 2 := by
  obtain ⟨y₀, hy₀, hψ₀⟩ := hne
  have hex : ∃ y₁ ∈ Icc a b, deriv ψ y₁ ≠ 0 := by
    by_contra! hzero
    have hay₀ : a ≤ y₀ := hy₀.1.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ (hψ y).hasDerivAt)
      ((hψ'.mono (Icc_subset_Icc_right hy₀.2.le)).intervalIntegrable_of_Icc hay₀)
    have hcongr : EqOn (deriv ψ) (fun _ ↦ (0 : ℂ)) (uIcc a y₀) := by
      rw [uIcc_of_le hay₀]; exact fun y hy ↦ hzero y (Icc_subset_Icc_right hy₀.2.le hy)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero,
      ha, sub_zero] at hftc
    exact hψ₀ hftc.symm
  obtain ⟨y₁, hy₁, hdy₁⟩ := hex
  exact intervalIntegral.integral_pos hab ((continuous_norm.comp_continuousOn hψ').pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨y₁, hy₁, sq_pos_of_pos (norm_pos_iff.mpr hdy₁)⟩

private lemma energy_pos_of_Ioo {k a b : ℝ} {ψ : ℝ → ℂ} (hab : a < b) (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) (ha : ψ a = 0) (hne : ∃ y₀ ∈ Ioo a b, ψ y₀ ≠ 0) :
    0 < ∫ y in a..b, (‖deriv ψ y‖ ^ 2 + k ^ 2 * ‖ψ y‖ ^ 2) := by
  have hd_pos := integral_norm_deriv_sq_pos_of_Ioo hab hψ hψ'.continuous.continuousOn ha hne
  have hint_d : IntervalIntegrable (fun y ↦ ‖deriv ψ y‖ ^ 2) volume a b :=
    ((continuous_norm.comp hψ'.continuous).pow 2).intervalIntegrable a b
  have hint_p : IntervalIntegrable (fun y ↦ k ^ 2 * ‖ψ y‖ ^ 2) volume a b :=
    (continuous_const.mul ((continuous_norm.comp hψ.continuous).pow 2)).intervalIntegrable a b
  refine lt_of_lt_of_le hd_pos
    (intervalIntegral.integral_mono_on hab.le hint_d (hint_d.add hint_p) fun y _ ↦ ?_)
  linarith [show 0 ≤ k ^ 2 * ‖ψ y‖ ^ 2 by positivity]

private lemma integral_ibp_vanishing {a b : ℝ} {F W : ℝ → ℂ} (hab : a ≤ b)
    (hF : Differentiable ℝ F) (hdF : ContinuousOn (deriv F) (Icc a b)) (hW : Differentiable ℝ W)
    (hW' : Differentiable ℝ (deriv W)) (hWa : W a = 0) (hWb : W b = 0) :
    ∫ y in a..b, (deriv F y * starRingEnd ℂ (W y) + F y * starRingEnd ℂ (deriv W y)) = 0 := by
  have hprod : ∀ y : ℝ, HasDerivAt (fun s ↦ F s * starRingEnd ℂ (W s))
      (deriv F y * starRingEnd ℂ (W y) + F y * starRingEnd ℂ (deriv W y)) y := fun y ↦
    (hF y).hasDerivAt.mul (HasDerivAt.star (𝕜 := ℝ) (f := W) (hW y).hasDerivAt)
  have hint1 : IntervalIntegrable (fun y ↦ deriv F y * starRingEnd ℂ (W y)) volume a b :=
    (hdF.mul (Complex.continuous_conj.comp hW.continuous).continuousOn).intervalIntegrable_of_Icc
      hab
  have hint2 : IntervalIntegrable (fun y ↦ F y * starRingEnd ℂ (deriv W y)) volume a b :=
    (hF.continuous.mul (Complex.continuous_conj.comp hW'.continuous)).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprod y) (hint1.add hint2)
  have hbdry : F b * starRingEnd ℂ (W b) - F a * starRingEnd ℂ (W a) = 0 := by simp [hWa, hWb]
  rwa [hbdry] at hftc

/-! ### Rayleigh Dirichlet functional, classical eigenmodes, and unstable modes -/

/-- The Rayleigh Dirichlet functional
$\mathcal{Q}_k(\phi; a, b) = \int_a^b (|\phi'(y)|^2 + k^2 |\phi(y)|^2) \, dy$. -/
def rayleighDirichletEnergy (k a b : ℝ) (φ : ℝ → ℂ) : ℝ :=
  ∫ y in a..b, (‖deriv φ y‖ ^ 2 + k ^ 2 * ‖φ y‖ ^ 2)

/-- Unfolding formula for the Rayleigh Dirichlet functional `rayleighDirichletEnergy`. -/
@[simp, grind =] theorem rayleighDirichletEnergy_apply (k a b : ℝ) (φ : ℝ → ℂ) :
    rayleighDirichletEnergy k a b φ = ∫ y in a..b, (‖deriv φ y‖ ^ 2 + k ^ 2 * ‖φ y‖ ^ 2) := rfl

/-- Nonnegativity of the Rayleigh Dirichlet functional for $a \le b$. -/
theorem rayleighDirichletEnergy_nonneg {k a b : ℝ} {φ : ℝ → ℂ} (hab : a ≤ b) :
    0 ≤ rayleighDirichletEnergy k a b φ :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity

/-- Evenness of the Rayleigh Dirichlet functional in the wavenumber $k$. -/
theorem rayleighDirichletEnergy_neg (k a b : ℝ) (φ : ℝ → ℂ) :
    rayleighDirichletEnergy (-k) a b φ = rayleighDirichletEnergy k a b φ := by simp

/-- Complex conjugation preserves the Rayleigh Dirichlet functional. -/
theorem rayleighDirichletEnergy_conj (k a b : ℝ) (φ : ℝ → ℂ) :
    rayleighDirichletEnergy k a b (fun y ↦ starRingEnd ℂ (φ y)) =
      rayleighDirichletEnergy k a b φ := by
  simp only [rayleighDirichletEnergy_apply, ← Complex.star_def, deriv.star (𝕜 := ℝ), norm_star]

/-- Classical Rayleigh shear-eigenmodes $\phi : \mathbb{R} \to \mathbb{C}$ for background profile
$U : \mathbb{R} \to \mathbb{R}$, real wavenumber $k$, and complex phase speed $c$ on $[a, b]$
($a < b$): $\phi, \phi'$ are differentiable on $\mathbb{R}$, $\phi''$ is continuous on $[a, b]$,
$\phi(a) = \phi(b) = 0$, $\phi(y_0) \neq 0$ for some $y_0 \in (a, b)$, and
$(U(y) - c)(\phi''(y) - k^2 \phi(y)) - U''(y) \phi(y) = 0$ on $[a, b]$. -/
def IsRayleighEigenmodeOn (U : ℝ → ℝ) (k : ℝ) (c : ℂ) (a b : ℝ) (φ : ℝ → ℂ) : Prop :=
  a < b ∧ Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
    ContinuousOn (deriv (deriv φ)) (Set.Icc a b) ∧ φ a = 0 ∧ φ b = 0 ∧
    (∃ y₀ ∈ Set.Ioo a b, φ y₀ ≠ 0) ∧ ∀ y ∈ Set.Icc a b,
      ((U y : ℂ) - c) * (deriv (deriv φ) y - (k : ℂ) ^ 2 * φ y) -
        ((deriv (deriv U) y : ℝ) : ℂ) * φ y = 0

/-- Characterization of the classical Rayleigh shear-eigenmode predicate `IsRayleighEigenmodeOn`.
-/
@[simp, grind =]
theorem isRayleighEigenmodeOn_iff (U : ℝ → ℝ) (k : ℝ) (c : ℂ) (a b : ℝ) (φ : ℝ → ℂ) :
    IsRayleighEigenmodeOn U k c a b φ ↔ a < b ∧ Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
      ContinuousOn (deriv (deriv φ)) (Set.Icc a b) ∧ φ a = 0 ∧ φ b = 0 ∧
      (∃ y₀ ∈ Set.Ioo a b, φ y₀ ≠ 0) ∧ ∀ y ∈ Set.Icc a b,
        ((U y : ℂ) - c) * (deriv (deriv φ) y - (k : ℂ) ^ 2 * φ y) -
          ((deriv (deriv U) y : ℝ) : ℂ) * φ y = 0 := Iff.rfl

namespace IsRayleighEigenmodeOn
section Projections
variable {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}

/-- Strict channel-width inequality $a < b$. -/
theorem lt (h : IsRayleighEigenmodeOn U k c a b φ) : a < b := h.1

/-- Global differentiability of $\phi$ on $\mathbb{R}$. -/
theorem differentiable (h : IsRayleighEigenmodeOn U k c a b φ) : Differentiable ℝ φ := h.2.1

/-- Global differentiability of $\phi'$ on $\mathbb{R}$. -/
theorem differentiable_deriv (h : IsRayleighEigenmodeOn U k c a b φ) :
    Differentiable ℝ (deriv φ) := h.2.2.1

/-- Continuity of $\phi''$ on $[a, b]$. -/
theorem continuousOn_deriv_deriv (h : IsRayleighEigenmodeOn U k c a b φ) :
    ContinuousOn (deriv (deriv φ)) (Icc a b) := h.2.2.2.1

/-- Left Dirichlet boundary condition $\phi(a) = 0$. -/
theorem apply_left_eq_zero (h : IsRayleighEigenmodeOn U k c a b φ) : φ a = 0 := h.2.2.2.2.1

/-- Right Dirichlet boundary condition $\phi(b) = 0$. -/
theorem apply_right_eq_zero (h : IsRayleighEigenmodeOn U k c a b φ) : φ b = 0 := h.2.2.2.2.2.1

/-- Existence of $y_0 \in (a, b)$ with $\phi(y_0) \neq 0$. -/
theorem exists_ne_zero (h : IsRayleighEigenmodeOn U k c a b φ) :
    ∃ y₀ ∈ Ioo a b, φ y₀ ≠ 0 := h.2.2.2.2.2.2.1

/-- Pointwise Rayleigh stability equation on $[a, b]$. -/
theorem eq_on (h : IsRayleighEigenmodeOn U k c a b φ) {y : ℝ} (hy : y ∈ Icc a b) :
    ((U y : ℂ) - c) * (deriv (deriv φ) y - (k : ℂ) ^ 2 * φ y) -
      ((deriv (deriv U) y : ℝ) : ℂ) * φ y = 0 := h.2.2.2.2.2.2.2 y hy

/-- Evenness of `IsRayleighEigenmodeOn` in the wavenumber $k$. -/
theorem neg_wavenumber (h : IsRayleighEigenmodeOn U k c a b φ) :
    IsRayleighEigenmodeOn U (-k) c a b φ :=
  ⟨h.lt, h.differentiable, h.differentiable_deriv, h.continuousOn_deriv_deriv,
    h.apply_left_eq_zero, h.apply_right_eq_zero, h.exists_ne_zero,
    fun _ hy ↦ by simpa using h.eq_on hy⟩

/-- Complex-conjugate symmetry: if $\phi$ is a Rayleigh eigenmode for $(U, k, c)$ on $[a, b]$, then
$\overline{\phi}$ is a Rayleigh eigenmode for $(U, k, \overline{c})$ on $[a, b]$. -/
theorem conj (h : IsRayleighEigenmodeOn U k c a b φ) :
    IsRayleighEigenmodeOn U k (starRingEnd ℂ c) a b (fun y ↦ starRingEnd ℂ (φ y)) := by
  refine ⟨h.lt, fun y ↦ ((h.differentiable y).hasDerivAt.star).differentiableAt, ?_, ?_,
    by simp [h.apply_left_eq_zero], by simp [h.apply_right_eq_zero], ?_, ?_⟩
  · simp only [← Complex.star_def, deriv.star' (𝕜 := ℝ)]
    exact fun y ↦ ((h.differentiable_deriv y).hasDerivAt.star).differentiableAt
  · rw [funext (deriv_deriv_conj_real φ)]
    exact Complex.continuous_conj.comp_continuousOn h.continuousOn_deriv_deriv
  · obtain ⟨y₀, hy₀, hφ₀⟩ := h.exists_ne_zero
    exact ⟨y₀, hy₀, map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hφ₀⟩
  · intro y hy; rw [deriv_deriv_conj_real]
    simpa only [map_sub, map_mul, map_pow, Complex.conj_ofReal, map_zero] using
      congrArg (starRingEnd ℂ) (h.eq_on hy)

end Projections
end IsRayleighEigenmodeOn

/-- Strictly unstable classical Rayleigh shear-eigenmodes ($\mathrm{Im}(c) > 0$) on $[a, b]$. -/
def IsUnstableRayleighModeOn (U : ℝ → ℝ) (k : ℝ) (c : ℂ) (a b : ℝ) (φ : ℝ → ℂ) : Prop :=
  IsRayleighEigenmodeOn U k c a b φ ∧ 0 < c.im

/-- Characterization of the strictly unstable Rayleigh mode predicate `IsUnstableRayleighModeOn`.
-/
@[simp, grind =]
theorem isUnstableRayleighModeOn_iff (U : ℝ → ℝ) (k : ℝ) (c : ℂ) (a b : ℝ) (φ : ℝ → ℂ) :
    IsUnstableRayleighModeOn U k c a b φ ↔ IsRayleighEigenmodeOn U k c a b φ ∧ 0 < c.im := Iff.rfl

/-- Underlying classical Rayleigh eigenmode of a strictly unstable mode. -/
theorem IsUnstableRayleighModeOn.isRayleighEigenmodeOn
    {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}
    (h : IsUnstableRayleighModeOn U k c a b φ) : IsRayleighEigenmodeOn U k c a b φ := h.1

/-- Positive imaginary phase speed $\mathrm{Im}(c) > 0$ of a strictly unstable mode. -/
theorem IsUnstableRayleighModeOn.im_pos {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}
    (h : IsUnstableRayleighModeOn U k c a b φ) : 0 < c.im := h.2

/-- Nonzero imaginary phase speed $\mathrm{Im}(c) \neq 0$ of a strictly unstable mode. -/
theorem IsUnstableRayleighModeOn.im_ne_zero {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}
    (h : IsUnstableRayleighModeOn U k c a b φ) : c.im ≠ 0 := h.2.ne'

/-- Complex-conjugate bridge: any Rayleigh eigenmode with $\mathrm{Im}(c) \neq 0$ yields a strictly
unstable Rayleigh mode ($\mathrm{Im}(c') > 0$) on $[a, b]$. -/
theorem IsRayleighEigenmodeOn.exists_isUnstableRayleighModeOn_of_im_ne_zero
    {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}
    (h : IsRayleighEigenmodeOn U k c a b φ) (hc : c.im ≠ 0) :
    ∃ (c' : ℂ) (φ' : ℝ → ℂ), IsUnstableRayleighModeOn U k c' a b φ' := by
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · exact ⟨starRingEnd ℂ c, fun y ↦ starRingEnd ℂ (φ y), h.conj, by simpa using hlt⟩
  · exact ⟨c, φ, h, hgt⟩

/-! ### Rayleigh quotient integral identity and strict Dirichlet positivity -/

namespace IsRayleighEigenmodeOn
section IntegralIdentity
variable {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}

/-- Strict positivity $\int_a^b |\phi(y)|^2 \, dy > 0$ for any classical Rayleigh eigenmode. -/
theorem integral_norm_sq_pos (h : IsRayleighEigenmodeOn U k c a b φ) :
    0 < ∫ y in a..b, ‖φ y‖ ^ 2 :=
  integral_norm_sq_pos_of_Ioo h.lt h.differentiable.continuous.continuousOn h.exists_ne_zero

/-- Strict positivity $\int_a^b |\phi'(y)|^2 \, dy > 0$ for any classical Rayleigh eigenmode. -/
theorem integral_norm_deriv_sq_pos (h : IsRayleighEigenmodeOn U k c a b φ) :
    0 < ∫ y in a..b, ‖deriv φ y‖ ^ 2 :=
  integral_norm_deriv_sq_pos_of_Ioo h.lt h.differentiable
    h.differentiable_deriv.continuous.continuousOn h.apply_left_eq_zero h.exists_ne_zero

/-- Strict positivity $\mathcal{Q}_k(\phi; a, b) > 0$ of the Rayleigh Dirichlet functional. -/
theorem rayleighDirichletEnergy_pos (h : IsRayleighEigenmodeOn U k c a b φ) :
    0 < rayleighDirichletEnergy k a b φ :=
  energy_pos_of_Ioo h.lt h.differentiable h.differentiable_deriv
    h.apply_left_eq_zero h.exists_ne_zero

private lemma intervalIntegrable_rayleigh_quotient (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : ContinuousOn U (Icc a b)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : c.im ≠ 0) :
    IntervalIntegrable
      (fun y ↦ (((deriv (deriv U) y : ℝ) : ℂ) / ((U y : ℂ) - c)) * (‖φ y‖ ^ 2 : ℂ))
      volume a b := by
  have hUc : ContinuousOn (fun y ↦ (U y : ℂ) - c) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hU).sub continuousOn_const
  have hU''c : ContinuousOn (fun y ↦ ((deriv (deriv U) y : ℝ) : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hU''
  have hφc : Continuous (fun y : ℝ ↦ (‖φ y‖ ^ 2 : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_norm.comp h.differentiable.continuous)).pow 2
  exact ((hU''c.div hUc fun _ _ ↦ Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _).mul
    hφc.continuousOn).intervalIntegrable_of_Icc h.lt.le

/-- **Rayleigh's complex quotient integral identity:**
$\mathcal{Q}_k(\phi; a, b) + \int_a^b \frac{U''(y)}{U(y) - c} |\phi(y)|^2 \, dy = 0$. -/
theorem rayleigh_integral_identity (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : ContinuousOn U (Icc a b)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : c.im ≠ 0) :
    (rayleighDirichletEnergy k a b φ : ℂ) +
      ∫ y in a..b, (((deriv (deriv U) y : ℝ) : ℂ) / ((U y : ℂ) - c)) * (‖φ y‖ ^ 2 : ℂ) = 0 := by
  have hInt_quot := h.intervalIntegrable_rayleigh_quotient hU hU'' hc
  have hab : a ≤ b := h.lt.le
  have hibp := integral_ibp_vanishing hab h.differentiable_deriv h.continuousOn_deriv_deriv
    h.differentiable h.differentiable_deriv h.apply_left_eq_zero h.apply_right_eq_zero
  have hibp_eq : EqOn
      (fun y ↦ deriv (deriv φ) y * starRingEnd ℂ (φ y) + deriv φ y * starRingEnd ℂ (deriv φ y))
      (fun y ↦ deriv (deriv φ) y * starRingEnd ℂ (φ y) + (‖deriv φ y‖ ^ 2 : ℂ)) (uIcc a b) :=
    fun y _ ↦ by dsimp only; rw [RCLike.mul_conj]; rfl
  rw [intervalIntegral.integral_congr hibp_eq] at hibp
  have hdnorm_cont : Continuous (fun y : ℝ ↦ (‖deriv φ y‖ ^ 2 : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_norm.comp h.differentiable_deriv.continuous)).pow 2
  have hconj_φ : ContinuousOn (fun y ↦ starRingEnd ℂ (φ y)) (Icc a b) :=
    (Complex.continuous_conj.comp h.differentiable.continuous).continuousOn
  have hint_dd : IntervalIntegrable (fun y ↦ deriv (deriv φ) y * starRingEnd ℂ (φ y)) volume a b :=
    (h.continuousOn_deriv_deriv.mul hconj_φ).intervalIntegrable_of_Icc hab
  have hint_dnorm : IntervalIntegrable (fun y : ℝ ↦ (‖deriv φ y‖ ^ 2 : ℂ)) volume a b :=
    hdnorm_cont.intervalIntegrable a b
  rw [intervalIntegral.integral_add hint_dd hint_dnorm] at hibp
  have hpnorm_cont : Continuous (fun y : ℝ ↦ (k : ℂ) ^ 2 * (‖φ y‖ ^ 2 : ℂ)) :=
    continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_norm.comp h.differentiable.continuous)).pow 2)
  have hint_pnorm : IntervalIntegrable (fun y : ℝ ↦ (k : ℂ) ^ 2 * (‖φ y‖ ^ 2 : ℂ)) volume a b :=
    hpnorm_cont.intervalIntegrable a b
  have hpt : EqOn
      (fun y ↦ (((deriv (deriv U) y : ℝ) : ℂ) / ((U y : ℂ) - c)) * (‖φ y‖ ^ 2 : ℂ) +
        (k : ℂ) ^ 2 * (‖φ y‖ ^ 2 : ℂ))
      (fun y ↦ deriv (deriv φ) y * starRingEnd ℂ (φ y)) (uIcc a b) := by
    rw [uIcc_of_le hab]; intro y hy; dsimp only
    have heq : ((deriv (deriv U) y : ℝ) : ℂ) * φ y =
        (deriv (deriv φ) y - (k : ℂ) ^ 2 * φ y) * ((U y : ℂ) - c) := by
      linear_combination -(h.eq_on hy)
    have hmul := congrArg (· * starRingEnd ℂ (φ y))
      ((div_eq_iff (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _)).mpr heq)
    have hnorm : φ y * starRingEnd ℂ (φ y) = (‖φ y‖ ^ 2 : ℂ) := by simpa using RCLike.mul_conj (φ y)
    calc (((deriv (deriv U) y : ℝ) : ℂ) / ((U y : ℂ) - c)) * (‖φ y‖ ^ 2 : ℂ) +
          (k : ℂ) ^ 2 * (‖φ y‖ ^ 2 : ℂ)
        = (((deriv (deriv U) y : ℝ) : ℂ) * φ y / ((U y : ℂ) - c)) * starRingEnd ℂ (φ y) +
            (k : ℂ) ^ 2 * (φ y * starRingEnd ℂ (φ y)) := by rw [← hnorm, mul_div_assoc]; ring
      _ = (deriv (deriv φ) y - (k : ℂ) ^ 2 * φ y) * starRingEnd ℂ (φ y) +
            (k : ℂ) ^ 2 * (φ y * starRingEnd ℂ (φ y)) := by rw [hmul]
      _ = deriv (deriv φ) y * starRingEnd ℂ (φ y) := by ring
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hpt
  rw [intervalIntegral.integral_add hInt_quot hint_pnorm] at hint_eq
  have hQ_cast : (rayleighDirichletEnergy k a b φ : ℂ) =
      (∫ y in a..b, (‖deriv φ y‖ ^ 2 : ℂ)) + ∫ y in a..b, (k : ℂ) ^ 2 * (‖φ y‖ ^ 2 : ℂ) := by
    rw [rayleighDirichletEnergy_apply, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_add hint_dnorm hint_pnorm]
    exact intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
  rw [hQ_cast]; linear_combination hibp + hint_eq

/-- **Imaginary part of Rayleigh's integral identity:**
$\int_a^b \frac{U''(y)}{|U(y) - c|^2} |\phi(y)|^2 \, dy = 0$ when $\mathrm{Im}(c) \neq 0$. -/
theorem integral_second_deriv_div_norm_sq_eq_zero (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : ContinuousOn U (Icc a b)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : c.im ≠ 0) :
    ∫ y in a..b, deriv (deriv U) y / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2 = 0 := by
  have him := congrArg Complex.im (h.rayleigh_integral_identity hU hU'' hc)
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at him
  rw [← RCLike.im_eq_complex_im, ← intervalIntegral.intervalIntegral_im
    (h.intervalIntegrable_rayleigh_quotient hU hU'' hc)] at him
  simp only [RCLike.im_eq_complex_im] at him
  have hcongr : EqOn
      (fun y ↦ ((((deriv (deriv U) y : ℝ) : ℂ) / ((U y : ℂ) - c)) * (‖φ y‖ ^ 2 : ℂ)).im)
      (fun y ↦ c.im * (deriv (deriv U) y / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2)) (uIcc a b) :=
    fun y _ ↦ (div_ofReal_sub_norm_sq_parts (U y) (deriv (deriv U) y) ‖φ y‖ c).2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul] at him
  exact (mul_eq_zero.mp him).resolve_left hc

/-- **Real part of Rayleigh's integral identity:**
$\int_a^b \frac{U''(y)(U(y) - \mathrm{Re}(c))}{|U(y) - c|^2} |\phi(y)|^2 \, dy
= -\mathcal{Q}_k(\phi; a, b)$ when $\mathrm{Im}(c) \neq 0$. -/
theorem integral_second_deriv_mul_sub_re_eq_neg_energy (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : ContinuousOn U (Icc a b)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : c.im ≠ 0) :
    ∫ y in a..b, deriv (deriv U) y * (U y - c.re) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2 =
      -rayleighDirichletEnergy k a b φ := by
  have hre := congrArg Complex.re (h.rayleigh_integral_identity hU hU'' hc)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  rw [← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re
    (h.intervalIntegrable_rayleigh_quotient hU hU'' hc)] at hre
  simp only [RCLike.re_eq_complex_re] at hre
  have hcongr : EqOn
      (fun y ↦ ((((deriv (deriv U) y : ℝ) : ℂ) / ((U y : ℂ) - c)) * (‖φ y‖ ^ 2 : ℂ)).re)
      (fun y ↦ deriv (deriv U) y * (U y - c.re) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2) (uIcc a b) :=
    fun y _ ↦ (div_ofReal_sub_norm_sq_parts (U y) (deriv (deriv U) y) ‖φ y‖ c).1
  rw [intervalIntegral.integral_congr hcongr] at hre; linarith

end IntegralIdentity
end IsRayleighEigenmodeOn

/-! ### Rayleigh's inflection-point theorem, Fjørtoft's theorem, and concrete shear profiles -/

/-- **Rayleigh's inflection-point theorem.** If $U$ and $U''$ are continuous on $[a, b]$ and admit
a Rayleigh eigenmode on $[a, b]$ with $\mathrm{Im}(c) \neq 0$, then $U''(y_\ast) = 0$ for some
$y_\ast \in (a, b)$. -/
theorem IsRayleighEigenmodeOn.exists_inflection_point {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ}
    {φ : ℝ → ℂ} (h : IsRayleighEigenmodeOn U k c a b φ) (hU : ContinuousOn U (Icc a b))
    (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b)) (hc : c.im ≠ 0) :
    ∃ y ∈ Ioo a b, deriv (deriv U) y = 0 := by
  by_contra! hne
  obtain ⟨y₀, hy₀, hφ₀⟩ := h.exists_ne_zero
  have hw_cont : ContinuousOn (fun y ↦ ‖φ y‖ ^ 2 / ‖(U y : ℂ) - c‖ ^ 2) (Icc a b) := by
    have hUc : ContinuousOn (fun y ↦ ‖(U y : ℂ) - c‖ ^ 2) (Icc a b) :=
      (continuous_norm.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hU).sub continuousOn_const)).pow 2
    exact (((continuous_norm.comp h.differentiable.continuous).pow 2).continuousOn).div hUc
      fun _ _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _))
  have hw_b : ‖φ b‖ ^ 2 / ‖(U b : ℂ) - c‖ ^ 2 = 0 := by simp [h.apply_right_eq_zero]
  have hw_nn : ∀ y ∈ Ioo a b, 0 ≤ ‖φ y‖ ^ 2 / ‖(U y : ℂ) - c‖ ^ 2 := fun _ _ ↦ by positivity
  have hw_pos : ∃ y₁ ∈ Ioo a b, 0 < ‖φ y₁‖ ^ 2 / ‖(U y₁ : ℂ) - c‖ ^ 2 :=
    ⟨y₀, hy₀, div_pos (sq_pos_of_pos (norm_pos_iff.mpr hφ₀))
      (sq_pos_of_pos (norm_pos_iff.mpr (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _)))⟩
  have hint0 : ∫ y in a..b, deriv (deriv U) y * (‖φ y‖ ^ 2 / ‖(U y : ℂ) - c‖ ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun y ↦
      deriv (deriv U) y / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2) (fun _ _ ↦ by ring)]
    exact h.integral_second_deriv_div_norm_sq_eq_zero hU hU'' hc
  rcases lt_or_gt_of_ne (hne y₀ hy₀) with hneg₀ | hpos₀
  · have hpos := integral_pos_of_pos_on_Ioo h.lt (g := fun s ↦ -deriv (deriv U) s) hU''.neg
      hw_cont hw_b hw_nn hw_pos (pos_on_Ioo_of_ne_zero hU''.neg
        (fun y hy ↦ neg_ne_zero.mpr (hne y hy)) hy₀ (neg_pos.mpr hneg₀))
    have hneg0 : ∫ y in a..b, -deriv (deriv U) y * (‖φ y‖ ^ 2 / ‖(U y : ℂ) - c‖ ^ 2) = 0 := by
      simp_rw [neg_mul, intervalIntegral.integral_neg, hint0, neg_zero]
    exact hpos.ne' hneg0
  · exact (integral_pos_of_pos_on_Ioo h.lt hU'' hw_cont hw_b hw_nn hw_pos
      (pos_on_Ioo_of_ne_zero hU'' hne hy₀ hpos₀)).ne' hint0

/-- Rayleigh stability criterion when $U'' > 0$ on $(a, b)$. -/
theorem not_isRayleighEigenmodeOn_of_second_deriv_pos {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ}
    {φ : ℝ → ℂ} (hU : ContinuousOn U (Icc a b)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hpos : ∀ y ∈ Ioo a b, 0 < deriv (deriv U) y) (hc : c.im ≠ 0) :
    ¬ IsRayleighEigenmodeOn U k c a b φ := fun h ↦ by
  obtain ⟨y, hy, hy0⟩ := h.exists_inflection_point hU hU'' hc; exact (hpos y hy).ne' hy0

/-- Rayleigh stability criterion when $U'' < 0$ on $(a, b)$. -/
theorem not_isRayleighEigenmodeOn_of_second_deriv_neg {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ}
    {φ : ℝ → ℂ} (hU : ContinuousOn U (Icc a b)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hneg : ∀ y ∈ Ioo a b, deriv (deriv U) y < 0) (hc : c.im ≠ 0) :
    ¬ IsRayleighEigenmodeOn U k c a b φ := fun h ↦ by
  obtain ⟨y, hy, hy0⟩ := h.exists_inflection_point hU hU'' hc; exact (hneg y hy).ne hy0

/-- Plane Poiseuille parabolic velocity profile $U(y) = 1 - y^2$. -/
def poiseuilleProfile (y : ℝ) : ℝ := 1 - y ^ 2

/-- Unfolding formula for the plane Poiseuille velocity profile `poiseuilleProfile`. -/
@[simp, grind =] theorem poiseuilleProfile_apply (y : ℝ) : poiseuilleProfile y = 1 - y ^ 2 := rfl

/-- Plane Poiseuille flow has constant second derivative $U''(y) = -2$. -/
@[simp] theorem deriv_deriv_poiseuilleProfile (y : ℝ) : deriv (deriv poiseuilleProfile) y = -2 := by
  have h1 : deriv poiseuilleProfile = fun s : ℝ ↦ -(2 * s) := funext fun s ↦ by
    have hd : HasDerivAt poiseuilleProfile (0 - 2 * s ^ (2 - 1) * 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).pow 2)
    rw [hd.deriv]; ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(2 * s)) (-(2 * 1)) y := ((hasDerivAt_id y).const_mul 2).neg
  rw [h1, hd2.deriv]; ring

/-- Modal stability of plane Poiseuille flow $U(y) = 1 - y^2$ on every $[a, b]$. -/
theorem not_isRayleighEigenmodeOn_poiseuilleProfile {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}
    (hc : c.im ≠ 0) : ¬ IsRayleighEigenmodeOn poiseuilleProfile k c a b φ := by
  have hU : Continuous poiseuilleProfile := continuous_const.sub (continuous_id.pow 2)
  have hU'' : Continuous (deriv (deriv poiseuilleProfile)) := by
    rw [funext deriv_deriv_poiseuilleProfile]; exact continuous_const
  exact not_isRayleighEigenmodeOn_of_second_deriv_neg hU.continuousOn hU''.continuousOn
    (fun y _ ↦ by rw [deriv_deriv_poiseuilleProfile]; norm_num) hc

/-- **Fjørtoft's integral identity:** for every $U_s \in \mathbb{R}$,
$\int_a^b \frac{U''(y)(U(y) - U_s)}{|U(y) - c|^2} |\phi(y)|^2 \, dy =
-\mathcal{Q}_k(\phi; a, b)$. -/
theorem IsRayleighEigenmodeOn.fjortoft_integral_eq_neg_energy
    {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ} {φ : ℝ → ℂ}
    (h : IsRayleighEigenmodeOn U k c a b φ) (hU : ContinuousOn U (Icc a b))
    (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b)) (hc : c.im ≠ 0) (Us : ℝ) :
    ∫ y in a..b, deriv (deriv U) y * (U y - Us) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2 =
      -rayleighDirichletEnergy k a b φ := by
  have hab : a ≤ b := h.lt.le
  have hUc : ContinuousOn (fun y ↦ ‖(U y : ℂ) - c‖ ^ 2) (Icc a b) :=
    (continuous_norm.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hU).sub continuousOn_const)).pow 2
  have hφc : ContinuousOn (fun y ↦ ‖φ y‖ ^ 2) (Icc a b) :=
    ((continuous_norm.comp h.differentiable.continuous).pow 2).continuousOn
  have hden : ∀ y ∈ Icc a b, ‖(U y : ℂ) - c‖ ^ 2 ≠ 0 :=
    fun _ _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _))
  have hint1 : IntervalIntegrable
      (fun y ↦ deriv (deriv U) y * (U y - c.re) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2) volume a b :=
    (((hU''.mul (hU.sub continuousOn_const)).div hUc hden).mul hφc).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable
      (fun y ↦ (c.re - Us) * (deriv (deriv U) y / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2)) volume a b :=
    (continuousOn_const.mul ((hU''.div hUc hden).mul hφc)).intervalIntegrable_of_Icc hab
  have hsplit : EqOn
      (fun y ↦ deriv (deriv U) y * (U y - Us) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2)
      (fun y ↦ deriv (deriv U) y * (U y - c.re) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2 +
        (c.re - Us) * (deriv (deriv U) y / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2))
      (uIcc a b) := fun _ _ ↦ by ring
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul,
    h.integral_second_deriv_mul_sub_re_eq_neg_energy hU hU'' hc,
    h.integral_second_deriv_div_norm_sq_eq_zero hU hU'' hc, mul_zero, add_zero]

/-- Strict negativity of Fjørtoft's weighted integral when $\mathrm{Im}(c) \neq 0$. -/
theorem IsRayleighEigenmodeOn.fjortoft_integral_neg {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ}
    {φ : ℝ → ℂ} (h : IsRayleighEigenmodeOn U k c a b φ) (hU : ContinuousOn U (Icc a b))
    (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b)) (hc : c.im ≠ 0) (Us : ℝ) :
    ∫ y in a..b, deriv (deriv U) y * (U y - Us) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2 < 0 := by
  rw [h.fjortoft_integral_eq_neg_energy hU hU'' hc Us]
  exact neg_lt_zero.mpr h.rayleighDirichletEnergy_pos

/-- **Fjørtoft's necessary criterion for instability:** under $\mathrm{Im}(c) \neq 0$, for every
$U_s \in \mathbb{R}$, there exists $y \in (a, b)$ with $U''(y)(U(y) - U_s) < 0$. -/
theorem IsRayleighEigenmodeOn.exists_fjortoft_point {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ}
    {φ : ℝ → ℂ} (h : IsRayleighEigenmodeOn U k c a b φ) (hU : ContinuousOn U (Icc a b))
    (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b)) (hc : c.im ≠ 0) (Us : ℝ) :
    ∃ y ∈ Ioo a b, deriv (deriv U) y * (U y - Us) < 0 := by
  by_contra! hnonneg
  have hint_nonneg : 0 ≤
      ∫ y in a..b, deriv (deriv U) y * (U y - Us) / ‖(U y : ℂ) - c‖ ^ 2 * ‖φ y‖ ^ 2 := by
    refine intervalIntegral.integral_nonneg h.lt.le fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · simp [h.apply_left_eq_zero]
    · rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · simp [h.apply_right_eq_zero]
      · exact mul_nonneg (div_nonneg (hnonneg y ⟨hgt, hlt⟩) (sq_nonneg _)) (sq_nonneg _)
  linarith [h.fjortoft_integral_neg hU hU'' hc Us]

/-- Contrapositive Fjørtoft stability criterion when $U''(y)(U(y) - U_s) \ge 0$ on $(a, b)$. -/
theorem not_isRayleighEigenmodeOn_of_fjortoft_nonneg {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b : ℝ}
    {φ : ℝ → ℂ} (hU : ContinuousOn U (Icc a b)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    {Us : ℝ} (hnonneg : ∀ y ∈ Ioo a b, 0 ≤ deriv (deriv U) y * (U y - Us)) (hc : c.im ≠ 0) :
    ¬ IsRayleighEigenmodeOn U k c a b φ := fun h ↦ by
  obtain ⟨y, hy, hlt⟩ := h.exists_fjortoft_point hU hU'' hc Us
  exact (not_lt_of_ge (hnonneg y hy)) hlt

/-- Inflectional cubic shear profile $U(y) = y^3$. -/
def cubicShearProfile (y : ℝ) : ℝ := y ^ 3

/-- Unfolding formula for the inflectional cubic shear profile `cubicShearProfile`. -/
@[simp, grind =] theorem cubicShearProfile_apply (y : ℝ) : cubicShearProfile y = y ^ 3 := rfl

/-- Second derivative $U''(y) = 6 y$ of $U(y) = y^3$. -/
@[simp]
theorem deriv_deriv_cubicShearProfile (y : ℝ) : deriv (deriv cubicShearProfile) y = 6 * y := by
  have h1 : deriv cubicShearProfile = fun s : ℝ ↦ 3 * s ^ 2 := funext fun s ↦ by
    have hd : HasDerivAt cubicShearProfile (3 * s ^ (3 - 1) * 1) s := (hasDerivAt_id s).pow 3
    rw [hd.deriv]; ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * y ^ (2 - 1) * 1)) y :=
    ((hasDerivAt_id y).pow 2).const_mul 3
  rw [h1, hd2.deriv]; ring

/-- Interior inflection point $0 \in (-1, 1)$ of $U(y) = y^3$. -/
theorem deriv_deriv_cubicShearProfile_zero :
    0 ∈ Ioo (-1 : ℝ) 1 ∧ deriv (deriv cubicShearProfile) 0 = 0 := ⟨by norm_num, by simp⟩

/-- Modal stability of the inflectional cubic profile $U(y) = y^3$ on $[-1, 1]$ via Fjørtoft's
criterion at $U_s = 0$ ($U''(y)(U(y) - 0) = 6 y^4 \ge 0$). -/
theorem not_isRayleighEigenmodeOn_cubicShearProfile {k : ℝ} {c : ℂ} {φ : ℝ → ℂ} (hc : c.im ≠ 0) :
    ¬ IsRayleighEigenmodeOn cubicShearProfile k c (-1) 1 φ := by
  have hU : Continuous cubicShearProfile := continuous_id.pow 3
  have hU'' : Continuous (deriv (deriv cubicShearProfile)) := by
    rw [funext deriv_deriv_cubicShearProfile]; exact continuous_const.mul continuous_id
  refine not_isRayleighEigenmodeOn_of_fjortoft_nonneg hU.continuousOn hU''.continuousOn
    (Us := 0) (fun y _ ↦ ?_) hc
  rw [deriv_deriv_cubicShearProfile, cubicShearProfile_apply]
  linarith [show 0 ≤ 6 * y ^ 4 by positivity, show 6 * y * (y ^ 3 - 0) = 6 * y ^ 4 by ring]

/-! ### Neutral eigenmode witnesses and non-vacuity -/
private lemma hasDerivAt_ofReal_sin (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos y : ℂ) y :=
  (Real.hasDerivAt_sin y).ofReal_comp

private lemma deriv_ofReal_sin :
    deriv (fun s : ℝ ↦ (Real.sin s : ℂ)) = fun s : ℝ ↦ (Real.cos s : ℂ) :=
  funext fun y ↦ (hasDerivAt_ofReal_sin y).deriv

private lemma deriv_deriv_ofReal_sin :
    deriv (deriv (fun s : ℝ ↦ (Real.sin s : ℂ))) = fun s : ℝ ↦ -(Real.sin s : ℂ) := by
  rw [deriv_ofReal_sin]; ext y; simpa using (Real.hasDerivAt_cos y).ofReal_comp.deriv

/-- Neutral Rayleigh eigenmode $\phi(y) = \sin y$ on constant profile $U \equiv c_0$ on $[0, \pi]$
at $c = c_0$ for every $k \in \mathbb{R}$. -/
theorem isRayleighEigenmodeOn_const_sin (c₀ k : ℝ) :
    IsRayleighEigenmodeOn (fun _ ↦ c₀) k (c₀ : ℂ) 0 Real.pi (fun y ↦ (Real.sin y : ℂ)) := by
  refine ⟨Real.pi_pos, fun y ↦ (hasDerivAt_ofReal_sin y).differentiableAt, ?_, ?_,
    by simp, by simp, ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩,
    fun _ _ ↦ by simp⟩
  · rw [deriv_ofReal_sin]
    exact fun y ↦ (Real.hasDerivAt_cos y).ofReal_comp.differentiableAt
  · rw [deriv_deriv_ofReal_sin]
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).neg.continuousOn

/-- The neutral mode $\phi(y) = \sin y$ at $c = c_0 \in \mathbb{R}$ is not strictly unstable. -/
theorem not_isUnstableRayleighModeOn_const_sin (c₀ k : ℝ) :
    ¬ IsUnstableRayleighModeOn (fun _ ↦ c₀) k (c₀ : ℂ) 0 Real.pi
        (fun y ↦ (Real.sin y : ℂ)) := by simp

private lemma isRayleighEigenmodeOn_sin_zero_on {b : ℝ} (hb : Real.pi ≤ b)
    (hsin_b : Real.sin b = 0) :
    IsRayleighEigenmodeOn Real.sin 0 0 0 b (fun y ↦ (Real.sin y : ℂ)) := by
  refine ⟨lt_of_lt_of_le Real.pi_pos hb, fun y ↦ (hasDerivAt_ofReal_sin y).differentiableAt,
    ?_, ?_, by simp, by simp [hsin_b],
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩, ?_⟩
  · rw [deriv_ofReal_sin]
    exact fun y ↦ (Real.hasDerivAt_cos y).ofReal_comp.differentiableAt
  · rw [deriv_deriv_ofReal_sin]
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).neg.continuousOn
  · intro y _
    have hddU : deriv (deriv Real.sin) y = -Real.sin y := by simp [Real.deriv_sin]
    rw [hddU, congrFun deriv_deriv_ofReal_sin y]; push_cast; ring

/-- Neutral Rayleigh eigenmode $\phi(y) = \sin y$ on curved profile $U(y) = \sin y$ on $[0, \pi]$
at $(k, c) = (0, 0)$. -/
theorem isRayleighEigenmodeOn_sin_zero :
    IsRayleighEigenmodeOn Real.sin 0 0 0 Real.pi (fun y ↦ (Real.sin y : ℂ)) :=
  isRayleighEigenmodeOn_sin_zero_on le_rfl Real.sin_pi

/-- Neutral Rayleigh eigenmode $\phi(y) = \sin y$ on full-period jet $U(y) = \sin y$ on $[0, 2\pi]$
at $(k, c) = (0, 0)$. -/
theorem isRayleighEigenmodeOn_sin_two_pi_zero :
    IsRayleighEigenmodeOn Real.sin 0 0 0 (2 * Real.pi) (fun y ↦ (Real.sin y : ℂ)) :=
  isRayleighEigenmodeOn_sin_zero_on (by linarith [Real.pi_pos]) Real.sin_two_pi

/-- Neutral Rayleigh eigenmode $\phi_k(y) = \sin(\sqrt{1 - k^2}\, y)$ on the sinusoidal jet
$U(y) = \sin y$ on $[0, \pi / \sqrt{1 - k^2}]$ at $c = 0$ for every $|k| < 1$. -/
theorem isRayleighEigenmodeOn_sin_of_abs_lt_one {k : ℝ} (hk : |k| < 1) :
    IsRayleighEigenmodeOn Real.sin k 0 0 (Real.pi / Real.sqrt (1 - k ^ 2))
      (fun y ↦ (Real.sin (Real.sqrt (1 - k ^ 2) * y) : ℂ)) := by
  set α : ℝ := Real.sqrt (1 - k ^ 2)
  have h1k : 0 < 1 - k ^ 2 := by nlinarith [abs_lt.mp hk]
  have hα : 0 < α := Real.sqrt_pos.mpr h1k
  have hα_sq : α ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1k.le
  have hd1 : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ (Real.sin (α * s) : ℂ))
      ((α * Real.cos (α * y) : ℝ) : ℂ) y := fun y ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α y := by
      simpa using (hasDerivAt_id y).const_mul α
    have hreal : HasDerivAt (fun s : ℝ ↦ Real.sin (α * s)) (α * Real.cos (α * y)) y := by
      convert hlin.sin using 1; ring
    exact hreal.ofReal_comp
  have hderiv1 : deriv (fun s : ℝ ↦ (Real.sin (α * s) : ℂ)) =
      fun s : ℝ ↦ ((α * Real.cos (α * s) : ℝ) : ℂ) := funext fun y ↦ (hd1 y).deriv
  have hd2 : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ ((α * Real.cos (α * s) : ℝ) : ℂ))
      ((-(α ^ 2 * Real.sin (α * y)) : ℝ) : ℂ) y := fun y ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α y := by
      simpa using (hasDerivAt_id y).const_mul α
    have hreal : HasDerivAt (fun s : ℝ ↦ α * Real.cos (α * s))
        (-(α ^ 2 * Real.sin (α * y))) y := by
      convert hlin.cos.const_mul α using 1; ring
    exact hreal.ofReal_comp
  have hderiv2 : deriv (deriv (fun s : ℝ ↦ (Real.sin (α * s) : ℂ))) =
      fun s : ℝ ↦ ((-(α ^ 2 * Real.sin (α * s)) : ℝ) : ℂ) := by
    rw [hderiv1]; exact funext fun y ↦ (hd2 y).deriv
  refine ⟨div_pos Real.pi_pos hα, fun y ↦ (hd1 y).differentiableAt,
    by rw [hderiv1]; exact fun y ↦ (hd2 y).differentiableAt, ?_, by simp, ?_, ?_, ?_⟩
  · rw [hderiv2]
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).neg)).continuousOn
  · simp [mul_div_cancel₀ _ hα.ne']
  · refine ⟨Real.pi / (2 * α), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) hα]
      nlinarith [Real.pi_pos, hα]
    · have harg : α * (Real.pi / (2 * α)) = Real.pi / 2 := by field_simp [hα.ne']
      simp [harg]
  · intro y _
    have hddU : deriv (deriv Real.sin) y = -Real.sin y := by simp [Real.deriv_sin]
    rw [hddU, congrFun hderiv2 y, hα_sq]; push_cast; ring

/-- The identically zero function is never a classical Rayleigh eigenmode. -/
theorem not_isRayleighEigenmodeOn_zero (U : ℝ → ℝ) (k : ℝ) (c : ℂ) (a b : ℝ) :
    ¬ IsRayleighEigenmodeOn U k c a b (fun _ ↦ 0) := by simp

/-- Non-vacuity and non-tautology synthesis for `IsRayleighEigenmodeOn` on `[0, π]`. -/
theorem exists_isRayleighEigenmodeOn_and_not :
    (∃ φ : ℝ → ℂ, IsRayleighEigenmodeOn Real.sin 0 0 0 Real.pi φ) ∧
      (∃ φ : ℝ → ℂ, ¬ IsRayleighEigenmodeOn Real.sin 0 0 0 Real.pi φ) :=
  ⟨⟨fun y ↦ (Real.sin y : ℂ), isRayleighEigenmodeOn_sin_zero⟩,
    ⟨fun _ ↦ 0, not_isRayleighEigenmodeOn_zero Real.sin 0 0 0 Real.pi⟩⟩

/-! ### Howard's reduced displacement substitution and semicircle theorem -/

/-- Howard's reduced displacement amplitude $W(y) = \frac{\phi(y)}{U(y) - c}$. -/
def howardDisplacement (U : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ) (y : ℝ) : ℂ := φ y / ((U y : ℂ) - c)

/-- Unfolding formula for Howard's reduced displacement amplitude `howardDisplacement`. -/
@[simp, grind =] theorem howardDisplacement_apply (U : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ) (y : ℝ) :
    howardDisplacement U c φ y = φ y / ((U y : ℂ) - c) := rfl

/-- Reconstruction $\phi(y) = (U(y) - c) W(y)$ whenever $\mathrm{Im}(c) \neq 0$ (which forces
$U(y) - c \neq 0$ for all $y \in \mathbb{R}$). -/
theorem eq_mul_howardDisplacement (U : ℝ → ℝ) {c : ℂ} (hc : c.im ≠ 0) (φ : ℝ → ℂ) (y : ℝ) :
    φ y = ((U y : ℂ) - c) * howardDisplacement U c φ y :=
  (mul_div_cancel₀ (φ y) (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _)).symm

namespace IsRayleighEigenmodeOn
section Howard
variable {U : ℝ → ℝ} {k : ℝ} {c : ℂ} {a b Umin Umax : ℝ} {φ : ℝ → ℂ}
private lemma deriv_howardDisplacement_eq (hU : Differentiable ℝ U) (hφ : Differentiable ℝ φ)
    (hc : c.im ≠ 0) (y : ℝ) :
    deriv (howardDisplacement U c φ) y =
      (deriv φ y * ((U y : ℂ) - c) - φ y * ((deriv U y : ℝ) : ℂ)) / ((U y : ℂ) - c) ^ 2 := by
  have hUc : HasDerivAt (fun s ↦ (U s : ℂ) - c) ((deriv U y : ℝ) : ℂ) y := by
    simpa using (hU y).hasDerivAt.ofReal_comp.sub_const c
  exact ((hφ y).hasDerivAt.div hUc (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _)).deriv

/-- Global differentiability of $W = \phi / (U - c)$ when $\mathrm{Im}(c) > 0$. -/
theorem differentiable_howardDisplacement (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hc : 0 < c.im) :
    Differentiable ℝ (howardDisplacement U c φ) := fun y ↦
  (h.differentiable y).div
    ((hU y).hasDerivAt.ofReal_comp.differentiableAt.sub (differentiableAt_const c))
    (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc.ne' _)

/-- Global differentiability of $W'$ when $U, U'$ are differentiable and $\mathrm{Im}(c) > 0$. -/
theorem differentiable_deriv_howardDisplacement (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U)) (hc : 0 < c.im) :
    Differentiable ℝ (deriv (howardDisplacement U c φ)) := by
  rw [funext (deriv_howardDisplacement_eq hU h.differentiable hc.ne')]; intro y
  have hUc := (hU y).hasDerivAt.ofReal_comp.differentiableAt.sub (differentiableAt_const c)
  have hU'c := (hU' y).hasDerivAt.ofReal_comp.differentiableAt
  exact (((h.differentiable_deriv y).mul hUc).sub ((h.differentiable y).mul hU'c)).div
    (hUc.pow 2) (pow_ne_zero 2 (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc.ne' _))

private lemma hasDerivAt_sq_sub_mul_deriv_howardDisplacement (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ)) (hc : c.im ≠ 0) (y : ℝ) :
    HasDerivAt (fun s ↦ ((U s : ℂ) - c) ^ 2 * deriv (howardDisplacement U c φ) s)
      (((U y : ℂ) - c) * deriv (deriv φ) y - ((deriv (deriv U) y : ℝ) : ℂ) * φ y) y := by
  have hfn : (fun s ↦ ((U s : ℂ) - c) ^ 2 * deriv (howardDisplacement U c φ) s) =
      fun s ↦ deriv φ s * ((U s : ℂ) - c) - φ s * ((deriv U s : ℝ) : ℂ) := funext fun s ↦ by
    rw [deriv_howardDisplacement_eq hU hφ hc s]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc _))
  rw [hfn]
  have hUc : HasDerivAt (fun s ↦ (U s : ℂ) - c) ((deriv U y : ℝ) : ℂ) y := by
    simpa using (hU y).hasDerivAt.ofReal_comp.sub_const c
  convert ((hφ' y).hasDerivAt.mul hUc).sub
    ((hφ y).hasDerivAt.mul (hU' y).hasDerivAt.ofReal_comp) using 1; ring

private lemma continuousOn_deriv_howard_flux (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U))
    (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b)) (hc : 0 < c.im) :
    ContinuousOn
      (deriv fun s ↦ ((U s : ℂ) - c) ^ 2 * deriv (howardDisplacement U c φ) s) (Icc a b) := by
  have hF := hasDerivAt_sq_sub_mul_deriv_howardDisplacement hU hU' h.differentiable
    h.differentiable_deriv hc.ne'
  rw [funext fun y ↦ (hF y).deriv]
  have hcont_U : ContinuousOn (fun y ↦ (U y : ℂ) - c) (Icc a b) :=
    ((Complex.continuous_ofReal.comp hU.continuous).sub continuous_const).continuousOn
  exact (hcont_U.mul h.continuousOn_deriv_deriv).sub
    ((Complex.continuous_ofReal.comp_continuousOn hU'').mul
      h.differentiable.continuous.continuousOn)

/-- Continuity of $W''$ on $[a, b]$ when $U, U'$ are differentiable, $U''$ is continuous on
$[a, b]$, and $\mathrm{Im}(c) > 0$. -/
theorem continuousOn_deriv_deriv_howardDisplacement (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U))
    (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b)) (hc : 0 < c.im) :
    ContinuousOn (deriv (deriv (howardDisplacement U c φ))) (Icc a b) := by
  let F : ℝ → ℂ := fun s ↦ ((U s : ℂ) - c) ^ 2 * deriv (howardDisplacement U c φ) s
  have hF_deriv := hasDerivAt_sq_sub_mul_deriv_howardDisplacement hU hU' h.differentiable
    h.differentiable_deriv hc.ne'
  have hW'_eq : deriv (howardDisplacement U c φ) = fun s ↦ F s / ((U s : ℂ) - c) ^ 2 :=
    funext fun s ↦
      (mul_div_cancel_left₀ _
        (pow_ne_zero 2 (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc.ne' _))).symm
  have hW'' : ∀ y : ℝ, deriv (deriv (howardDisplacement U c φ)) y =
      (deriv F y * ((U y : ℂ) - c) ^ 2 -
        F y * (2 * ((U y : ℂ) - c) * ((deriv U y : ℝ) : ℂ))) / (((U y : ℂ) - c) ^ 2) ^ 2 := by
    intro y; rw [hW'_eq]
    have hUc : HasDerivAt (fun s ↦ (U s : ℂ) - c) ((deriv U y : ℝ) : ℂ) y := by
      simpa using (hU y).hasDerivAt.ofReal_comp.sub_const c
    have hden : HasDerivAt (fun s ↦ ((U s : ℂ) - c) ^ 2)
        (2 * ((U y : ℂ) - c) * ((deriv U y : ℝ) : ℂ)) y := by convert hUc.pow 2 using 1; ring
    exact ((hF_deriv y).differentiableAt.hasDerivAt.div hden
      (pow_ne_zero 2 (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc.ne' _))).deriv
  rw [funext hW'']
  have hcont_U : ContinuousOn (fun y ↦ (U y : ℂ) - c) (Icc a b) :=
    ((Complex.continuous_ofReal.comp hU.continuous).sub continuous_const).continuousOn
  have hcont_U' : ContinuousOn (fun y ↦ ((deriv U y : ℝ) : ℂ)) (Icc a b) :=
    (Complex.continuous_ofReal.comp hU'.continuous).continuousOn
  have hW'_cont : ContinuousOn (deriv (howardDisplacement U c φ)) (Icc a b) :=
    (h.differentiable_deriv_howardDisplacement hU hU' hc).continuous.continuousOn
  have hcont_F : ContinuousOn F (Icc a b) := (hcont_U.pow 2).mul hW'_cont
  exact (((h.continuousOn_deriv_howard_flux hU hU' hU'' hc).mul (hcont_U.pow 2)).sub
    (hcont_F.mul ((continuousOn_const.mul hcont_U).mul hcont_U'))).div
    ((hcont_U.pow 2).pow 2)
    (fun _ _ ↦ pow_ne_zero 2 (pow_ne_zero 2 (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc.ne' _)))

/-- Left Dirichlet boundary condition $W(a) = 0$. -/
theorem howardDisplacement_left_eq_zero (h : IsRayleighEigenmodeOn U k c a b φ) :
    howardDisplacement U c φ a = 0 := by simp [h.apply_left_eq_zero]

/-- Right Dirichlet boundary condition $W(b) = 0$. -/
theorem howardDisplacement_right_eq_zero (h : IsRayleighEigenmodeOn U k c a b φ) :
    howardDisplacement U c φ b = 0 := by simp [h.apply_right_eq_zero]

/-- **Howard's divergence-form stability equation:**
$\frac{d}{dy}((U(y) - c)^2 W'(y)) - k^2 (U(y) - c)^2 W(y) = 0$ on $[a, b]$. -/
theorem howard_divergence_eq_zero (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hc : 0 < c.im) {y : ℝ} (hy : y ∈ Icc a b) :
    deriv (fun s ↦ ((U s : ℂ) - c) ^ 2 * deriv (howardDisplacement U c φ) s) y -
      (k : ℂ) ^ 2 * ((U y : ℂ) - c) ^ 2 * howardDisplacement U c φ y = 0 := by
  rw [(hasDerivAt_sq_sub_mul_deriv_howardDisplacement hU hU' h.differentiable
    h.differentiable_deriv hc.ne' y).deriv, eq_mul_howardDisplacement U hc.ne' φ y]
  have heq := h.eq_on hy; rw [eq_mul_howardDisplacement U hc.ne' φ y] at heq
  linear_combination heq

/-- Strict positivity $\mathcal{Q}_k(W; a, b) > 0$ for $W = \phi / (U - c)$. -/
theorem rayleighDirichletEnergy_howardDisplacement_pos (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U)) (hc : 0 < c.im) :
    0 < rayleighDirichletEnergy k a b (howardDisplacement U c φ) := by
  obtain ⟨y₀, hy₀, hφ₀⟩ := h.exists_ne_zero
  exact energy_pos_of_Ioo h.lt (h.differentiable_howardDisplacement hU hc)
    (h.differentiable_deriv_howardDisplacement hU hU' hc) h.howardDisplacement_left_eq_zero
    ⟨y₀, hy₀, div_ne_zero hφ₀ (Complex.ofReal_sub_ne_zero_of_im_ne_zero hc.ne' _)⟩

private lemma continuous_howard_integrand (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U)) (hc : 0 < c.im) :
    Continuous (fun y ↦ ‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
      k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2) :=
  ((continuous_norm.comp
    (h.differentiable_deriv_howardDisplacement hU hU' hc).continuous).pow 2).add
    (continuous_const.mul
      ((continuous_norm.comp (h.differentiable_howardDisplacement hU hc).continuous).pow 2))

private lemma intervalIntegrable_sub_sq_mul_howard_energy (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U)) (hc : 0 < c.im) :
    IntervalIntegrable (fun y ↦ ((U y : ℂ) - c) ^ 2 *
      ((‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
        k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2 : ℝ) : ℂ)) volume a b :=
  ((((Complex.continuous_ofReal.comp hU.continuous).sub continuous_const).pow 2).mul
    (Complex.continuous_ofReal.comp
      (h.continuous_howard_integrand hU hU' hc))).intervalIntegrable a b

/-- **Howard's quadratic integral identity:** $\int_a^b (U(y) - c)^2 Q(y) \, dy = 0$ where
$Q(y) = |W'(y)|^2 + k^2 |W(y)|^2$. -/
theorem integral_sub_sq_mul_howard_energy_eq_zero (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U))
    (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b)) (hc : 0 < c.im) :
    ∫ y in a..b, ((U y : ℂ) - c) ^ 2 * ((‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
        k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2 : ℝ) : ℂ) = 0 := by
  let W := howardDisplacement U c φ
  let F : ℝ → ℂ := fun s ↦ ((U s : ℂ) - c) ^ 2 * deriv W s
  have hF_deriv := hasDerivAt_sq_sub_mul_deriv_howardDisplacement hU hU' h.differentiable
    h.differentiable_deriv hc.ne'
  have hibp := integral_ibp_vanishing h.lt.le (fun y ↦ (hF_deriv y).differentiableAt)
    (h.continuousOn_deriv_howard_flux hU hU' hU'' hc) (h.differentiable_howardDisplacement hU hc)
    (h.differentiable_deriv_howardDisplacement hU hU' hc)
    h.howardDisplacement_left_eq_zero h.howardDisplacement_right_eq_zero
  have hcongr : EqOn
      (fun y ↦ ((U y : ℂ) - c) ^ 2 * ((‖deriv W y‖ ^ 2 + k ^ 2 * ‖W y‖ ^ 2 : ℝ) : ℂ))
      (fun y ↦ deriv F y * starRingEnd ℂ (W y) + F y * starRingEnd ℂ (deriv W y)) (uIcc a b) := by
    rw [uIcc_of_le h.lt.le]; intro y hy; dsimp only [F]
    rw [sub_eq_zero.mp (h.howard_divergence_eq_zero hU hU' hc hy)]
    push_cast
    have hW : W y * starRingEnd ℂ (W y) = (‖W y‖ : ℂ) ^ 2 := by simpa using RCLike.mul_conj (W y)
    have hdW : deriv W y * starRingEnd ℂ (deriv W y) = (‖deriv W y‖ : ℂ) ^ 2 := by
      simpa using RCLike.mul_conj (deriv W y)
    rw [← hW, ← hdW]; ring
  rwa [intervalIntegral.integral_congr hcongr]

/-- **Howard's first moment identity:**
$\int_a^b U(y) Q(y) \, dy = \mathrm{Re}(c) \int_a^b Q(y) \, dy$. -/
theorem howard_first_moment (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) :
    ∫ y in a..b, U y * (‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
        k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2) =
      c.re * rayleighDirichletEnergy k a b (howardDisplacement U c φ) := by
  have hQ_cont := h.continuous_howard_integrand hU hU' hc
  have him := congrArg (RCLike.im (K := ℂ))
    (h.integral_sub_sq_mul_howard_energy_eq_zero hU hU' hU'' hc)
  rw [map_zero, ← intervalIntegral.intervalIntegral_im
    (h.intervalIntegrable_sub_sq_mul_howard_energy hU hU' hc)] at him
  let Q : ℝ → ℝ := fun y ↦ ‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
    k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2
  have him_pt : ∀ y : ℝ, (((U y : ℂ) - c) ^ 2 * (Q y : ℂ)).im =
      (-2 * c.im) * (U y * Q y - c.re * Q y) := fun y ↦ by
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  change ∫ y in a..b, (((U y : ℂ) - c) ^ 2 * (Q y : ℂ)).im = 0 at him
  simp_rw [him_pt, intervalIntegral.integral_const_mul] at him
  have hdiff_zero : ∫ y in a..b, (U y * Q y - c.re * Q y) = 0 :=
    (mul_eq_zero.mp him).resolve_left (by linarith)
  have hint_UQ : IntervalIntegrable (fun y ↦ U y * Q y) volume a b :=
    (hU.continuous.mul hQ_cont).intervalIntegrable a b
  have hint_cQ : IntervalIntegrable (fun y ↦ c.re * Q y) volume a b :=
    (continuous_const.mul hQ_cont).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint_UQ hint_cQ,
    intervalIntegral.integral_const_mul] at hdiff_zero
  exact sub_eq_zero.mp hdiff_zero

private lemma integral_quad_howard_integrand (h : IsRayleighEigenmodeOn U k c a b φ)
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ (deriv U)) (hc : 0 < c.im) (α β : ℝ) :
    let Q := fun y ↦ ‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
      k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2
    ∫ y in a..b, (U y ^ 2 * Q y - (α * (U y * Q y) - β * Q y)) =
      (∫ y in a..b, U y ^ 2 * Q y) - (α * (∫ y in a..b, U y * Q y) -
        β * rayleighDirichletEnergy k a b (howardDisplacement U c φ)) := by
  have hQ := h.continuous_howard_integrand hU hU' hc
  let Q : ℝ → ℝ := fun y ↦ ‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
    k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2
  have hint_U2Q : IntervalIntegrable (fun y ↦ U y ^ 2 * Q y) volume a b :=
    ((hU.continuous.pow 2).mul hQ).intervalIntegrable a b
  have hint_UQ : IntervalIntegrable (fun y ↦ α * (U y * Q y)) volume a b :=
    (continuous_const.mul (hU.continuous.mul hQ)).intervalIntegrable a b
  have hint_cQ : IntervalIntegrable (fun y ↦ β * Q y) volume a b :=
    (continuous_const.mul hQ).intervalIntegrable a b
  change ∫ y in a..b, (U y ^ 2 * Q y - (α * (U y * Q y) - β * Q y)) = _
  rw [intervalIntegral.integral_sub hint_U2Q (hint_UQ.sub hint_cQ),
    intervalIntegral.integral_sub hint_UQ hint_cQ,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl

/-- **Howard's second moment identity:**
$\int_a^b U(y)^2 Q(y) \, dy = (\mathrm{Re}(c)^2 + \mathrm{Im}(c)^2) \int_a^b Q(y) \, dy$. -/
theorem howard_second_moment (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) :
    ∫ y in a..b, U y ^ 2 * (‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
        k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2) =
      (c.re ^ 2 + c.im ^ 2) * rayleighDirichletEnergy k a b (howardDisplacement U c φ) := by
  have hre := congrArg (RCLike.re (K := ℂ))
    (h.integral_sub_sq_mul_howard_energy_eq_zero hU hU' hU'' hc)
  rw [map_zero, ← intervalIntegral.intervalIntegral_re
    (h.intervalIntegrable_sub_sq_mul_howard_energy hU hU' hc)] at hre
  let Q : ℝ → ℝ := fun y ↦ ‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
    k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2
  have hre_pt : ∀ y : ℝ, (((U y : ℂ) - c) ^ 2 * (Q y : ℂ)).re =
      U y ^ 2 * Q y - (2 * c.re * (U y * Q y) - (c.re ^ 2 - c.im ^ 2) * Q y) := fun y ↦ by
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  change ∫ y in a..b, (((U y : ℂ) - c) ^ 2 * (Q y : ℂ)).re = 0 at hre
  simp_rw [hre_pt] at hre
  rw [h.integral_quad_howard_integrand hU hU' hc (2 * c.re) (c.re ^ 2 - c.im ^ 2),
    h.howard_first_moment hU hU' hU'' hc] at hre
  linarith

/-- **Howard's semicircle theorem.** If $U_{\min} \le U(y) \le U_{\max}$ on $[a, b]$ and $\phi$ is
a Rayleigh eigenmode on $[a, b]$ with $\mathrm{Im}(c) > 0$, then
$\bigl(\mathrm{Re}(c) - \frac{U_{\min} + U_{\max}}{2}\bigr)^2 + \mathrm{Im}(c)^2
\le \bigl(\frac{U_{\max} - U_{\min}}{2}\bigr)^2$. -/
theorem howard_semicircle_le (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) (hbounds : ∀ y ∈ Icc a b, Umin ≤ U y ∧ U y ≤ Umax) :
    (c.re - (Umin + Umax) / 2) ^ 2 + c.im ^ 2 ≤ ((Umax - Umin) / 2) ^ 2 := by
  let Q : ℝ → ℝ := fun y ↦ ‖deriv (howardDisplacement U c φ) y‖ ^ 2 +
    k ^ 2 * ‖howardDisplacement U c φ y‖ ^ 2
  have hnonpos : ∫ y in a..b, (U y - Umin) * (U y - Umax) * Q y ≤ 0 := by
    have hneg_nonneg : 0 ≤ ∫ y in a..b, -((U y - Umin) * (U y - Umax) * Q y) := by
      refine intervalIntegral.integral_nonneg h.lt.le fun y hy ↦ ?_
      obtain ⟨hmin, hmax⟩ := hbounds y hy
      have hQ_nn : 0 ≤ Q y := by positivity
      have hfac := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmin) (sub_nonpos.mpr hmax)
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hfac hQ_nn)
    rw [intervalIntegral.integral_neg] at hneg_nonneg; linarith
  have hexp : ∀ y : ℝ, (U y - Umin) * (U y - Umax) * Q y =
      U y ^ 2 * Q y - ((Umin + Umax) * (U y * Q y) - (Umin * Umax) * Q y) := fun _ ↦ by ring
  simp_rw [hexp] at hnonpos
  rw [h.integral_quad_howard_integrand hU hU' hc (Umin + Umax) (Umin * Umax),
    h.howard_second_moment hU hU' hU'' hc, h.howard_first_moment hU hU' hU'' hc] at hnonpos
  have hprod : (c.re ^ 2 + c.im ^ 2 - (Umin + Umax) * c.re + Umin * Umax) *
      rayleighDirichletEnergy k a b (howardDisplacement U c φ) ≤ 0 := by linarith
  have hcoef := nonpos_of_mul_nonpos_left hprod
    (h.rayleighDirichletEnergy_howardDisplacement_pos hU hU' hc)
  linarith [show (c.re - (Umin + Umax) / 2) ^ 2 + c.im ^ 2 - ((Umax - Umin) / 2) ^ 2 =
      c.re ^ 2 + c.im ^ 2 - (Umin + Umax) * c.re + Umin * Umax by ring]

/-- Strict velocity gap $U_{\min} < U_{\max}$ forced by any unstable Rayleigh mode. -/
theorem howard_lt_bounds (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) (hbounds : ∀ y ∈ Icc a b, Umin ≤ U y ∧ U y ≤ Umax) : Umin < Umax := by
  have hsemi := h.howard_semicircle_le hU hU' hU'' hc hbounds
  obtain ⟨ha_min, ha_max⟩ := hbounds a (left_mem_Icc.mpr h.lt.le)
  rcases eq_or_lt_of_le (ha_min.trans ha_max) with rfl | hlt
  · exfalso; linarith [sq_pos_of_pos hc, sq_nonneg (c.re - (Umin + Umin) / 2),
      show ((Umin - Umin) / 2) ^ 2 = 0 by ring]
  · exact hlt

private lemma howard_abs_re_sub_lt (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) (hbounds : ∀ y ∈ Icc a b, Umin ≤ U y ∧ U y ≤ Umax) :
    |c.re - (Umin + Umax) / 2| < (Umax - Umin) / 2 := by
  have hsemi := h.howard_semicircle_le hU hU' hU'' hc hbounds
  have hgap : 0 < (Umax - Umin) / 2 := by linarith [h.howard_lt_bounds hU hU' hU'' hc hbounds]
  simpa [abs_of_pos hgap] using sq_lt_sq.mp (by linarith [sq_pos_of_pos hc] :
    (c.re - (Umin + Umax) / 2) ^ 2 < ((Umax - Umin) / 2) ^ 2)

/-- Strict lower phase-speed bound $U_{\min} < \mathrm{Re}(c)$ for an unstable Rayleigh mode. -/
theorem howard_re_gt (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) (hbounds : ∀ y ∈ Icc a b, Umin ≤ U y ∧ U y ≤ Umax) : Umin < c.re := by
  linarith [(abs_lt.mp (h.howard_abs_re_sub_lt hU hU' hU'' hc hbounds)).1]

/-- Strict upper phase-speed bound $\mathrm{Re}(c) < U_{\max}$ for an unstable Rayleigh mode. -/
theorem howard_re_lt (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) (hbounds : ∀ y ∈ Icc a b, Umin ≤ U y ∧ U y ≤ Umax) : c.re < Umax := by
  linarith [(abs_lt.mp (h.howard_abs_re_sub_lt hU hU' hU'' hc hbounds)).2]

/-- Howard's imaginary phase-speed bound $\mathrm{Im}(c) \le \frac{U_{\max} - U_{\min}}{2}$ for an
unstable Rayleigh mode. -/
theorem howard_im_le (h : IsRayleighEigenmodeOn U k c a b φ) (hU : Differentiable ℝ U)
    (hU' : Differentiable ℝ (deriv U)) (hU'' : ContinuousOn (deriv (deriv U)) (Icc a b))
    (hc : 0 < c.im) (hbounds : ∀ y ∈ Icc a b, Umin ≤ U y ∧ U y ≤ Umax) :
    c.im ≤ (Umax - Umin) / 2 := by
  have hsemi := h.howard_semicircle_le hU hU' hU'' hc hbounds
  have hgap : 0 ≤ (Umax - Umin) / 2 := by linarith [h.howard_lt_bounds hU hU' hU'' hc hbounds]
  have habs : |c.im| ≤ |(Umax - Umin) / 2| :=
    sq_le_sq.mp (by linarith [sq_nonneg (c.re - (Umin + Umax) / 2)])
  rwa [abs_of_pos hc, abs_of_nonneg hgap] at habs

end Howard
end IsRayleighEigenmodeOn
end TauCeti.PDE
