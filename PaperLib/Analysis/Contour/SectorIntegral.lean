module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cauchy's Theorem on Circular Sectors and Fresnel Contour Rotation

This module develops Cauchy's integral theorem on annular and full circular sectors in `ℂ`,
improper ray-to-ray contour rotation for holomorphic integrands on infinite sectors, Jordan-type
and Abel-damped Fresnel arc-vanishing criteria on `[0, π / 4]`, and exact positive/negative
Fresnel integral witnesses demonstrating both non-vacuity and sharpness of the arc-vanishing
condition.

## Main declarations

* `Complex.closedAnnularSector`, `Complex.openAnnularSector`,
  `Complex.closedInfiniteSector`, `Complex.openInfiniteSector`: polar annular and infinite sectors
  with `_def`, `@[simp, grind =] mem_*`, compactness, and inclusion APIs.
* `Complex.integral_annularSector_eq_zero`: Cauchy's theorem on a closed annular sector
  `[ε, R] × [θ₁, θ₂]` (`0 < ε ≤ R`, `θ₁ ≤ θ₂`) via logarithmic pullback to a rectangle.
* `Complex.integral_sector_eq_zero`, `Complex.integral_sector_zero_eq`: Cauchy's theorem on a full
  circular sector `[0, R] × [θ₁, θ₂]` (requiring only continuity at the vertex `0`), and its
  `θ₁ = 0` specialization.
* `Complex.tendsto_integral_ray_eq_rotated`: improper ray rotation from `[0, ∞)` to the rotated
  ray `e^{i α} [0, ∞)` when the outer circular arc integral vanishes and the rotated integrand is
  integrable on `(0, ∞)`.
* `Complex.tendsto_fresnel_arc_zero`, `Complex.tendsto_fresnel_arc_damped_zero`,
  `Complex.tendsto_integral_ray_eq_rotated_damped`: Jordan-type and Abel-damped arc-vanishing
  criteria on `[0, π / 4]` and the resulting automatic Fresnel contour rotation theorem.
* `Complex.tendsto_integral_exp_I_mul_sq`, `Complex.tendsto_integral_mul_exp_damped_I_mul_sq`:
  exact evaluation of the classical Fresnel integral `∫_0^∞ exp (i γ r²) dr` and the Abel-damped
  oscillatory integral `∫_0^∞ r exp ((-ε + i γ) r²) dr`.
* `Complex.integral_mul_exp_I_mul_sq`, `Complex.not_tendsto_integral_mul_exp_I_mul_sq`,
  `Complex.integral_arc_mul_exp_I_mul_sq`, `Complex.not_tendsto_arc_mul_exp_I_mul_sq_zero`:
  closed-form primitive and arc integral for `z exp (i γ z²)` (`γ > 0`), showing that both the
  unregularized real-ray integral diverges and the arc integral fails to vanish, witnessing
  sharpness of the arc-vanishing and damping hypotheses.

## References

* Fabrizio Colombo, Elodie Pozzi, Irene Sabadini, Brett D. Wick, *Aharonov-Bohm effect and
  superoscillations*, arXiv:2404.17828 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Polar Sector Sets -/

section SectorSets

/-- The closed annular circular sector
`{z : ℂ | ∃ r ∈ [r₁, r₂], ∃ θ ∈ [θ₁, θ₂], z = r * exp (I * θ)}`.
At `r₁ = 0` this is the closed circular sector of radius `r₂` between angles `θ₁` and `θ₂`. -/
def closedAnnularSector (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  {z | ∃ r ∈ Icc r₁ r₂, ∃ θ ∈ Icc θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))}

/-- Defining formula for `closedAnnularSector`. -/
theorem closedAnnularSector_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    closedAnnularSector r₁ r₂ θ₁ θ₂ =
      {z | ∃ r ∈ Icc r₁ r₂, ∃ θ ∈ Icc θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))} := by rfl

@[simp, grind =]
theorem mem_closedAnnularSector {r₁ r₂ θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ closedAnnularSector r₁ r₂ θ₁ θ₂ ↔
      ∃ r ∈ Icc r₁ r₂, ∃ θ ∈ Icc θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ)) := by rfl

/-- Any polar point `r * exp (I * θ)` with `r ∈ [r₁, r₂]` and `θ ∈ [θ₁, θ₂]` belongs to
`closedAnnularSector r₁ r₂ θ₁ θ₂`. -/
theorem mul_exp_I_mem_closedAnnularSector {r₁ r₂ θ₁ θ₂ r θ : ℝ}
    (hr : r ∈ Icc r₁ r₂) (hθ : θ ∈ Icc θ₁ θ₂) :
    (r : ℂ) * exp (I * (θ : ℂ)) ∈ closedAnnularSector r₁ r₂ θ₁ θ₂ :=
  ⟨r, hr, θ, hθ, rfl⟩

/-- Every closed annular circular sector is compact as the continuous polar image of
`[r₁, r₂] × [θ₁, θ₂]`. -/
theorem isCompact_closedAnnularSector (r₁ r₂ θ₁ θ₂ : ℝ) :
    IsCompact (closedAnnularSector r₁ r₂ θ₁ θ₂) := by
  have heq : closedAnnularSector r₁ r₂ θ₁ θ₂ =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp (I * (p.2 : ℂ))) '' (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) := by
    ext z
    simp only [mem_closedAnnularSector, mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨r, hr, θ, hθ, hz⟩ ↦ ⟨r, θ, ⟨hr, hθ⟩, hz.symm⟩,
      fun ⟨r, θ, ⟨hr, hθ⟩, hz⟩ ↦ ⟨r, hr, θ, hθ, hz.symm⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- Monotonicity of `closedAnnularSector` under shrinking the radial and angular intervals. -/
theorem closedAnnularSector_subset_closedAnnularSector {r₁ r₂ r₁' r₂' θ₁ θ₂ θ₁' θ₂' : ℝ}
    (hr₁ : r₁' ≤ r₁) (hr₂ : r₂ ≤ r₂') (hθ₁ : θ₁' ≤ θ₁) (hθ₂ : θ₂ ≤ θ₂') :
    closedAnnularSector r₁ r₂ θ₁ θ₂ ⊆ closedAnnularSector r₁' r₂' θ₁' θ₂' :=
  fun _ ⟨r, hr, θ, hθ, hz⟩ ↦
    ⟨r, Icc_subset_Icc hr₁ hr₂ hr, θ, Icc_subset_Icc hθ₁ hθ₂ hθ, hz⟩

/-- The open annular circular sector
`{z : ℂ | ∃ r ∈ (r₁, r₂), ∃ θ ∈ (θ₁, θ₂), z = r * exp (I * θ)}`.
At `r₁ = 0` this is the open circular sector of radius `r₂` between angles `θ₁` and `θ₂`. -/
def openAnnularSector (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  {z | ∃ r ∈ Ioo r₁ r₂, ∃ θ ∈ Ioo θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))}

/-- Defining formula for `openAnnularSector`. -/
theorem openAnnularSector_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    openAnnularSector r₁ r₂ θ₁ θ₂ =
      {z | ∃ r ∈ Ioo r₁ r₂, ∃ θ ∈ Ioo θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))} := by rfl

@[simp, grind =]
theorem mem_openAnnularSector {r₁ r₂ θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ openAnnularSector r₁ r₂ θ₁ θ₂ ↔
      ∃ r ∈ Ioo r₁ r₂, ∃ θ ∈ Ioo θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ)) := by rfl

/-- Every open annular sector is contained in the corresponding closed annular sector. -/
theorem openAnnularSector_subset_closedAnnularSector (r₁ r₂ θ₁ θ₂ : ℝ) :
    openAnnularSector r₁ r₂ θ₁ θ₂ ⊆ closedAnnularSector r₁ r₂ θ₁ θ₂ :=
  fun _ ⟨r, hr, θ, hθ, hz⟩ ↦ ⟨r, Ioo_subset_Icc_self hr, θ, Ioo_subset_Icc_self hθ, hz⟩

/-- Monotonicity of `openAnnularSector` under shrinking the radial and angular intervals. -/
theorem openAnnularSector_subset_openAnnularSector {r₁ r₂ r₁' r₂' θ₁ θ₂ θ₁' θ₂' : ℝ}
    (hr₁ : r₁' ≤ r₁) (hr₂ : r₂ ≤ r₂') (hθ₁ : θ₁' ≤ θ₁) (hθ₂ : θ₂ ≤ θ₂') :
    openAnnularSector r₁ r₂ θ₁ θ₂ ⊆ openAnnularSector r₁' r₂' θ₁' θ₂' :=
  fun _ ⟨r, hr, θ, hθ, hz⟩ ↦
    ⟨r, Ioo_subset_Ioo hr₁ hr₂ hr, θ, Ioo_subset_Ioo hθ₁ hθ₂ hθ, hz⟩

/-- The closed infinite sector
`{z : ℂ | ∃ r ≥ 0, ∃ θ ∈ [θ₁, θ₂], z = r * exp (I * θ)}`. -/
def closedInfiniteSector (θ₁ θ₂ : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Icc θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))}

/-- Defining formula for `closedInfiniteSector`. -/
theorem closedInfiniteSector_def (θ₁ θ₂ : ℝ) :
    closedInfiniteSector θ₁ θ₂ =
      {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Icc θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))} := by rfl

@[simp, grind =]
theorem mem_closedInfiniteSector {θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ closedInfiniteSector θ₁ θ₂ ↔
      ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Icc θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ)) := by rfl

/-- Every closed annular sector with `0 ≤ r₁` lies in the closed infinite sector with the same
angular bounds. -/
theorem closedAnnularSector_subset_closedInfiniteSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    closedAnnularSector r₁ r₂ θ₁ θ₂ ⊆ closedInfiniteSector θ₁ θ₂ :=
  fun _ ⟨r, hr, θ, hθ, hz⟩ ↦ ⟨r, hr₁.trans hr.1, θ, hθ, hz⟩

/-- The open infinite sector
`{z : ℂ | ∃ r > 0, ∃ θ ∈ (θ₁, θ₂), z = r * exp (I * θ)}`. -/
def openInfiniteSector (θ₁ θ₂ : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 < r ∧ ∃ θ ∈ Ioo θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))}

/-- Defining formula for `openInfiniteSector`. -/
theorem openInfiniteSector_def (θ₁ θ₂ : ℝ) :
    openInfiniteSector θ₁ θ₂ =
      {z | ∃ r : ℝ, 0 < r ∧ ∃ θ ∈ Ioo θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ))} := by rfl

@[simp, grind =]
theorem mem_openInfiniteSector {θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ openInfiniteSector θ₁ θ₂ ↔
      ∃ r : ℝ, 0 < r ∧ ∃ θ ∈ Ioo θ₁ θ₂, z = (r : ℂ) * exp (I * (θ : ℂ)) := by rfl

/-- Every open annular sector with `0 ≤ r₁` lies in the open infinite sector with the same
angular bounds. -/
theorem openAnnularSector_subset_openInfiniteSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    openAnnularSector r₁ r₂ θ₁ θ₂ ⊆ openInfiniteSector θ₁ θ₂ :=
  fun _ ⟨r, hr, θ, hθ, hz⟩ ↦ ⟨r, hr₁.trans_lt hr.1, θ, hθ, hz⟩

/-- Every open infinite sector is contained in the corresponding closed infinite sector. -/
theorem openInfiniteSector_subset_closedInfiniteSector (θ₁ θ₂ : ℝ) :
    openInfiniteSector θ₁ θ₂ ⊆ closedInfiniteSector θ₁ θ₂ :=
  fun _ ⟨r, hr, θ, hθ, hz⟩ ↦ ⟨r, hr.le, θ, Ioo_subset_Icc_self hθ, hz⟩

end SectorSets

/-! ### Cauchy's Theorem on Annular and Full Circular Sectors -/

section CauchySector

private lemma exp_re_add_im_polar (x θ : ℝ) :
    exp ((x : ℂ) + (θ : ℂ) * I) = ((Real.exp x : ℝ) : ℂ) * exp (I * (θ : ℂ)) := by
  rw [exp_add, ofReal_exp, mul_comm (θ : ℂ) I]

private lemma integral_exp_radial_eq (g : ℂ → ℂ) {a b : ℝ} (θ : ℝ) :
    (∫ x in a..b, g (exp ((x : ℂ) + (θ : ℂ) * I)) * exp ((x : ℂ) + (θ : ℂ) * I)) =
      ∫ r in Real.exp a..Real.exp b, g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ)) := by
  let h : ℝ → ℂ := fun r ↦ g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ))
  have hcongr : ∀ x : ℝ,
      g (exp ((x : ℂ) + (θ : ℂ) * I)) * exp ((x : ℂ) + (θ : ℂ) * I) =
        Real.exp x • (h ∘ Real.exp) x := fun x ↦ by
    dsimp only [h, Function.comp_apply]
    rw [exp_re_add_im_polar, Complex.real_smul]
    ring
  simp_rw [hcongr]
  exact intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := h)
    Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    (fun x _ ↦ (Real.exp_pos x).le)

private lemma I_smul_integral_exp_arc_eq (g : ℂ → ℂ) (a θ₁ θ₂ : ℝ) :
    I • (∫ y in θ₁..θ₂, g (exp ((a : ℂ) + (y : ℂ) * I)) * exp ((a : ℂ) + (y : ℂ) * I)) =
      ∫ θ in θ₁..θ₂,
        g (((Real.exp a : ℝ) : ℂ) * exp (I * (θ : ℂ))) *
          (I * ((Real.exp a : ℝ) : ℂ) * exp (I * (θ : ℂ))) := by
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [exp_re_add_im_polar]
  ring

/-- **Cauchy's theorem on a closed annular circular sector**: if `0 < ε ≤ R`, `θ₁ ≤ θ₂`, and
`g : ℂ → ℂ` is continuous on `closedAnnularSector ε R θ₁ θ₂` and complex-differentiable on
`openAnnularSector ε R θ₁ θ₂`, then the positively oriented boundary integral around the annular
sector vanishes. -/
theorem integral_annularSector_eq_zero {ε R θ₁ θ₂ : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (hθ : θ₁ ≤ θ₂)
    {g : ℂ → ℂ} (hc : ContinuousOn g (closedAnnularSector ε R θ₁ θ₂))
    (hd : DifferentiableOn ℂ g (openAnnularSector ε R θ₁ θ₂)) :
    (∫ r in ε..R, g ((r : ℂ) * exp (I * (θ₁ : ℂ))) * exp (I * (θ₁ : ℂ)))
      + (∫ θ in θ₁..θ₂, g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))))
      - (∫ r in ε..R, g ((r : ℂ) * exp (I * (θ₂ : ℂ))) * exp (I * (θ₂ : ℂ)))
      - (∫ θ in θ₁..θ₂, g ((ε : ℂ) * exp (I * (θ : ℂ))) * (I * (ε : ℂ) * exp (I * (θ : ℂ)))) =
      0 := by
  set a := Real.log ε
  set b := Real.log R
  have ha : Real.exp a = ε := Real.exp_log hε
  have hb : Real.exp b = R := Real.exp_log (hε.trans_le hR)
  have hab : a ≤ b := Real.log_le_log hε hR
  let z : ℂ := ⟨a, θ₁⟩
  let w : ℂ := ⟨b, θ₂⟩
  have hmaps_closed : MapsTo exp ([[z.re, w.re]] ×ℂ [[z.im, w.im]])
      (closedAnnularSector ε R θ₁ θ₂) := by
    rintro u ⟨hre, him⟩
    rw [uIcc_of_le hab] at hre
    rw [uIcc_of_le hθ] at him
    refine ⟨Real.exp u.re, ⟨ha ▸ Real.exp_le_exp.mpr hre.1, hb ▸ Real.exp_le_exp.mpr hre.2⟩,
      u.im, him, ?_⟩
    conv_lhs => rw [← Complex.re_add_im u]
    exact exp_re_add_im_polar u.re u.im
  have hmaps_open : MapsTo exp
      (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im))
      (openAnnularSector ε R θ₁ θ₂) := by
    rintro u ⟨hre, him⟩
    rw [min_eq_left hab, max_eq_right hab] at hre
    rw [min_eq_left hθ, max_eq_right hθ] at him
    refine ⟨Real.exp u.re, ⟨ha ▸ Real.exp_lt_exp.mpr hre.1, hb ▸ Real.exp_lt_exp.mpr hre.2⟩,
      u.im, him, ?_⟩
    conv_lhs => rw [← Complex.re_add_im u]
    exact exp_re_add_im_polar u.re u.im
  have hrect_c : ContinuousOn (fun u : ℂ ↦ g (exp u) * exp u) ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    (hc.comp Complex.continuous_exp.continuousOn hmaps_closed).mul
      Complex.continuous_exp.continuousOn
  have hrect_d : DifferentiableOn ℂ (fun u : ℂ ↦ g (exp u) * exp u)
      (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) :=
    (hd.comp Complex.differentiable_exp.differentiableOn hmaps_open).mul
      Complex.differentiable_exp.differentiableOn
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (E := ℂ) (fun u ↦ g (exp u) * exp u) z w hrect_c hrect_d
  dsimp only [z, w] at hrect
  rw [integral_exp_radial_eq g θ₁, integral_exp_radial_eq g θ₂,
    I_smul_integral_exp_arc_eq g b θ₁ θ₂, I_smul_integral_exp_arc_eq g a θ₁ θ₂,
    ha, hb] at hrect
  linear_combination hrect

/-- **Cauchy's theorem on a full circular sector**: if `0 ≤ R`, `θ₁ ≤ θ₂`, and `g : ℂ → ℂ` is
continuous on `closedAnnularSector 0 R θ₁ θ₂` (requiring only continuity at the vertex `0`, not
differentiability there) and complex-differentiable on `openAnnularSector 0 R θ₁ θ₂`, then the
sum of the positively oriented boundary integrals along the two rays and outer circular arc is
zero. -/
theorem integral_sector_eq_zero {R θ₁ θ₂ : ℝ} (hR : 0 ≤ R) (hθ : θ₁ ≤ θ₂) {g : ℂ → ℂ}
    (hc : ContinuousOn g (closedAnnularSector 0 R θ₁ θ₂))
    (hd : DifferentiableOn ℂ g (openAnnularSector 0 R θ₁ θ₂)) :
    (∫ r in (0 : ℝ)..R, g ((r : ℂ) * exp (I * (θ₁ : ℂ))) * exp (I * (θ₁ : ℂ)))
      + (∫ θ in θ₁..θ₂, g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))))
      - (∫ r in (0 : ℝ)..R, g ((r : ℂ) * exp (I * (θ₂ : ℂ))) * exp (I * (θ₂ : ℂ))) = 0 := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  obtain ⟨M, hM⟩ := (isCompact_closedAnnularSector 0 R θ₁ θ₂).exists_bound_of_continuousOn hc
  have hray : ∀ θ ∈ Icc θ₁ θ₂,
      Tendsto (fun ε : ℝ ↦ ∫ r in ε..R, g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ)))
        (𝓝[>] 0)
        (𝓝 (∫ r in (0 : ℝ)..R, g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ)))) := by
    intro θ hθm
    have hcont : ContinuousOn
        (fun r : ℝ ↦ g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ))) (Icc 0 R) :=
      (hc.comp (by fun_prop) fun r hr ↦ mul_exp_I_mem_closedAnnularSector hr hθm).mul
        continuousOn_const
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun ε : ℝ ↦ M * ε) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hRpos] with ε hε
      have hsub : (∫ r in ε..R, g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ))) -
          (∫ r in (0 : ℝ)..R, g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ))) =
          -(∫ r in (0 : ℝ)..ε, g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ))) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hcont.mono (Icc_subset_Icc_right hε.2.le)).intervalIntegrable_of_Icc (μ := volume)
            hε.1.le)
          ((hcont.mono (Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc (μ := volume)
            hε.2.le)
        linear_combination hadd
      rw [norm_norm, hsub, norm_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (a := (0 : ℝ)) (b := ε) (f := fun r : ℝ ↦
          g ((r : ℂ) * exp (I * (θ : ℂ))) * exp (I * (θ : ℂ))) fun r hr ↦ by
        rw [uIoc_of_le hε.1.le] at hr
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
        exact hM _ (mul_exp_I_mem_closedAnnularSector ⟨hr.1.le, hr.2.trans hε.2.le⟩ hθm)
      simpa [sub_zero, abs_of_pos hε.1] using hle
    · have ht : Tendsto (fun ε : ℝ ↦ M * ε) (𝓝[>] 0) (𝓝 (M * 0)) :=
        (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
      simpa [mul_zero] using ht
  have harc : Tendsto
      (fun ε : ℝ ↦ ∫ θ in θ₁..θ₂,
        g ((ε : ℂ) * exp (I * (θ : ℂ))) * (I * (ε : ℂ) * exp (I * (θ : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ε : ℝ ↦ M * ε * (θ₂ - θ₁)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hRpos] with ε hε
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ε)
        (a := θ₁) (b := θ₂) (f := fun θ : ℝ ↦
          g ((ε : ℂ) * exp (I * (θ : ℂ))) * (I * (ε : ℂ) * exp (I * (θ : ℂ)))) fun θ hθ' ↦ by
        rw [uIoc_of_le hθ] at hθ'
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hε.1.le, Complex.norm_exp_I_mul_ofReal, mul_one]
        exact mul_le_mul_of_nonneg_right
          (hM _ (mul_exp_I_mem_closedAnnularSector ⟨hε.1.le, hε.2.le⟩ ⟨hθ'.1.le, hθ'.2⟩))
          hε.1.le
      simpa [abs_of_nonneg (sub_nonneg.mpr hθ)] using hle
    · have ht : Tendsto (fun ε : ℝ ↦ M * ε * (θ₂ - θ₁)) (𝓝[>] 0) (𝓝 (M * 0 * (θ₂ - θ₁))) :=
        (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds
      simpa [mul_zero, zero_mul] using ht
  let outerArc : ℂ :=
    ∫ θ in θ₁..θ₂, g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ)))
  have hlim := ((hray θ₁ ⟨le_rfl, hθ⟩).add (tendsto_const_nhds (x := outerArc))).sub
    (hray θ₂ ⟨hθ, le_rfl⟩) |>.sub harc
  rw [sub_zero] at hlim
  have hzero : Tendsto (fun ε : ℝ ↦
      (∫ r in ε..R, g ((r : ℂ) * exp (I * (θ₁ : ℂ))) * exp (I * (θ₁ : ℂ)))
        + (∫ θ in θ₁..θ₂, g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))))
        - (∫ r in ε..R, g ((r : ℂ) * exp (I * (θ₂ : ℂ))) * exp (I * (θ₂ : ℂ)))
        - (∫ θ in θ₁..θ₂, g ((ε : ℂ) * exp (I * (θ : ℂ))) * (I * (ε : ℂ) * exp (I * (θ : ℂ)))))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hRpos] with ε hε
    exact (integral_annularSector_eq_zero hε.1 hε.2.le hθ
      (hc.mono (closedAnnularSector_subset_closedAnnularSector hε.1.le le_rfl le_rfl le_rfl))
      (hd.mono (openAnnularSector_subset_openAnnularSector hε.1.le le_rfl le_rfl le_rfl))).symm
  exact tendsto_nhds_unique hlim hzero

/-- Specialization of `integral_sector_eq_zero` to a sector `[0, R] × [0, α]` based on the
positive real axis: the integral along `[0, R]` equals the integral along the rotated ray
`u ↦ u * exp (I * α)` minus the outer circular arc integral. -/
theorem integral_sector_zero_eq {R α : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) {g : ℂ → ℂ}
    (hc : ContinuousOn g (closedAnnularSector 0 R 0 α))
    (hd : DifferentiableOn ℂ g (openAnnularSector 0 R 0 α)) :
    (∫ r in (0 : ℝ)..R, g (r : ℂ)) =
      (∫ u in (0 : ℝ)..R, g ((u : ℂ) * exp (I * (α : ℂ))) * exp (I * (α : ℂ)))
        - ∫ θ in (0 : ℝ)..α,
            g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))) := by
  have h := integral_sector_eq_zero hR hα hc hd
  simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at h
  linear_combination h

/-- **Improper ray rotation (Fresnel contour rotation)**: if `0 ≤ α`, `g : ℂ → ℂ` is continuous
on `closedInfiniteSector 0 α` and complex-differentiable on `openInfiniteSector 0 α`, the outer
circular arc integral over `[0, α]` vanishes as `R → ∞`, and the rotated ray integrand is
integrable on `(0, ∞)`, then the improper integral `∫ r in 0..R, g r` converges as `R → ∞` to the
rotated ray integral `∫ u in Ioi 0, g (u * exp (I * α)) * exp (I * α)`. -/
theorem tendsto_integral_ray_eq_rotated {α : ℝ} (hα : 0 ≤ α) {g : ℂ → ℂ}
    (hc : ContinuousOn g (closedInfiniteSector 0 α))
    (hd : DifferentiableOn ℂ g (openInfiniteSector 0 α))
    (harc : Tendsto
      (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..α,
        g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0))
    (hint : IntegrableOn
      (fun u : ℝ ↦ g ((u : ℂ) * exp (I * (α : ℂ))) * exp (I * (α : ℂ))) (Ioi 0)) :
    Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, g (r : ℂ)) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), g ((u : ℂ) * exp (I * (α : ℂ))) * exp (I * (α : ℂ)))) := by
  have hrot := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hsub := hrot.sub harc
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (integral_sector_zero_eq hR hα
    (hc.mono (closedAnnularSector_subset_closedInfiniteSector le_rfl))
    (hd.mono (openAnnularSector_subset_openInfiniteSector le_rfl))).symm

end CauchySector

/-! ### Jordan-Type and Abel-Damped Fresnel Arc-Vanishing Criteria -/

section FresnelArc

private lemma one_le_cos_add_sin_two_mul {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 4)) :
    1 ≤ Real.cos (2 * θ) + Real.sin (2 * θ) := by
  have h2θ : 2 * θ ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc0 : 0 ≤ Real.cos (2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [h2θ.1, Real.pi_pos], h2θ.2⟩
  have hs0 : 0 ≤ Real.sin (2 * θ) :=
    Real.sin_nonneg_of_mem_Icc ⟨h2θ.1, by linarith [h2θ.2, Real.pi_pos]⟩
  have hc1 : Real.cos (2 * θ) ≤ 1 := Real.cos_le_one _
  have hs1 : Real.sin (2 * θ) ≤ 1 := Real.sin_le_one _
  have hsq : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  nlinarith

private lemma poly_exp_quad_le {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
      (1 + R) ^ k * Real.exp (-δ * R ^ 2 + c * R) ≤ K * Real.exp (-(δ / 4) * R ^ 2) := by
  refine ⟨2 ^ k * Real.exp (c ^ 2 / (2 * δ)) * ((k.factorial : ℝ) / (δ / 4) ^ k), by positivity,
    fun R hR ↦ ?_⟩
  have h1R : (1 + R) ^ k ≤ 2 ^ k * R ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  have hquad : -δ * R ^ 2 + c * R ≤
      -(δ / 4) * R + c ^ 2 / (2 * δ) + -(δ / 4) * R ^ 2 := by
    have hnum : 0 ≤ (δ * R - c) ^ 2 / (2 * δ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (δ / 2) * R ^ 2 + c ^ 2 / (2 * δ) - c * R = (δ * R - c) ^ 2 / (2 * δ) := by
      field_simp
      ring
    nlinarith [show R ≤ R ^ 2 by nlinarith]
  have hpow : R ^ k * Real.exp (-(δ / 4) * R) ≤ (k.factorial : ℝ) / (δ / 4) ^ k := by
    have hfac := Real.pow_div_factorial_le_exp (x := (δ / 4) * R) (by positivity) k
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hfac
    have hmul := mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-(δ / 4) * R)).le
    have hexp_one : Real.exp ((δ / 4) * R) * (k.factorial : ℝ) * Real.exp (-(δ / 4) * R) =
        (k.factorial : ℝ) := by
      rw [mul_right_comm, ← Real.exp_add]
      have hsum : (δ / 4) * R + -(δ / 4) * R = 0 := by ring
      rw [hsum, Real.exp_zero, one_mul]
    rw [mul_assoc, hexp_one] at hmul
    rw [le_div_iff₀ (by positivity : 0 < (δ / 4) ^ k)]
    linarith
  calc (1 + R) ^ k * Real.exp (-δ * R ^ 2 + c * R)
      ≤ (2 ^ k * R ^ k) * Real.exp (-(δ / 4) * R + c ^ 2 / (2 * δ) + -(δ / 4) * R ^ 2) :=
        mul_le_mul h1R (Real.exp_le_exp.mpr hquad) (Real.exp_pos _).le (by positivity)
    _ = 2 ^ k * Real.exp (c ^ 2 / (2 * δ)) * (R ^ k * Real.exp (-(δ / 4) * R)) *
          Real.exp (-(δ / 4) * R ^ 2) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 2 ^ k * Real.exp (c ^ 2 / (2 * δ)) * ((k.factorial : ℝ) / (δ / 4) ^ k) *
          Real.exp (-(δ / 4) * R ^ 2) := by
        gcongr

private lemma tendsto_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ Real.exp (-a * R ^ 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hsq : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hneg : Tendsto (fun R : ℝ ↦ -(a * R ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop ha hsq)
  exact hneg.congr fun R ↦ by ring

/-- **Jordan-type Fresnel arc-vanishing criterion on `[0, π / 4]`**: if `0 < γ` and `g` satisfies
`‖g (R * exp (I * θ))‖ ≤ C * exp (-γ * R² * sin (2 * θ))` for `R ≥ 1` and `θ ∈ [0, π / 4]`, then
the outer circular arc integral over `[0, π / 4]` vanishes as `R → ∞` at rate `O(1 / R)`. -/
theorem tendsto_fresnel_arc_zero {γ C : ℝ} (hγ : 0 < γ) {g : ℂ → ℂ}
    (hbound : ∀ R : ℝ, 1 ≤ R → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 4),
      ‖g ((R : ℂ) * exp (I * (θ : ℂ)))‖ ≤ C * Real.exp (-γ * R ^ 2 * Real.sin (2 * θ))) :
    Tendsto
      (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 4),
        g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    have h1 := hbound 1 le_rfl 0 ⟨le_rfl, by positivity⟩
    simp only [mul_zero, Real.sin_zero, Real.exp_zero, mul_one] at h1
    exact (norm_nonneg _).trans h1
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ C * Real.pi / (4 * γ) * R⁻¹) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    set β : ℝ := 4 * γ / Real.pi * R ^ 2
    have hβ : 0 < β := by positivity
    have hcont : Continuous (fun θ : ℝ ↦ C * R * Real.exp (-β * θ)) := by fun_prop
    have hle : ‖∫ θ in (0 : ℝ)..(Real.pi / 4),
        g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ)))‖ ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 4), C * R * Real.exp (-β * θ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by positivity)
        (Eventually.of_forall fun θ hθ ↦ ?_) (hcont.intervalIntegrable _ _)
      have hθm : θ ∈ Icc (0 : ℝ) (Real.pi / 4) := ⟨hθ.1.le, hθ.2⟩
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hRpos.le, Complex.norm_exp_I_mul_ofReal, mul_one]
      have hsin : 2 / Real.pi * (2 * θ) ≤ Real.sin (2 * θ) :=
        Real.mul_le_sin (by linarith [hθm.1]) (by linarith [hθm.2])
      have hexp : -γ * R ^ 2 * Real.sin (2 * θ) ≤ -β * θ := by
        have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ γ * R ^ 2)
        have hring : γ * R ^ 2 * (2 / Real.pi * (2 * θ)) = β * θ := by simp only [β]; ring
        linarith
      calc ‖g ((R : ℂ) * exp (I * (θ : ℂ)))‖ * R
          ≤ (C * Real.exp (-γ * R ^ 2 * Real.sin (2 * θ))) * R :=
            mul_le_mul_of_nonneg_right (hbound R hR θ hθm) hRpos.le
        _ ≤ (C * Real.exp (-β * θ)) * R := by gcongr
        _ = C * R * Real.exp (-β * θ) := by ring
    have heval : (∫ θ in (0 : ℝ)..(Real.pi / 4), C * R * Real.exp (-β * θ)) =
        C * R / β * (1 - Real.exp (-β * (Real.pi / 4))) := by
      have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 4),
          HasDerivAt (fun t : ℝ ↦ -(C * R / β) * Real.exp (-β * t))
            (C * R * Real.exp (-β * θ)) θ := by
        intro θ _
        have h1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) θ := by
          simpa using (hasDerivAt_id θ).const_mul (-β)
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (Real.exp (-β * θ) * (-β)) θ :=
          (Real.hasDerivAt_exp (-β * θ)).comp θ h1
        have h3 := h2.const_mul (-(C * R / β))
        have hval : -(C * R / β) * (Real.exp (-β * θ) * (-β)) = C * R * Real.exp (-β * θ) := by
          field_simp [hβ.ne']
        rwa [hval] at h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      simp only [mul_zero, Real.exp_zero, mul_one]
      ring
    have hcoeff : C * R / β = C * Real.pi / (4 * γ) * R⁻¹ := by
      simp only [β]
      field_simp [hγ.ne', hRpos.ne', Real.pi_ne_zero]
    rw [heval, hcoeff] at hle
    refine hle.trans ?_
    have hsub : 1 - Real.exp (-β * (Real.pi / 4)) ≤ 1 := by
      linarith [Real.exp_pos (-β * (Real.pi / 4))]
    have hfac : 0 ≤ C * Real.pi / (4 * γ) * R⁻¹ := by positivity
    simpa [mul_one] using mul_le_mul_of_nonneg_left hsub hfac
  · have ht : Tendsto (fun R : ℝ ↦ C * Real.pi / (4 * γ) * R⁻¹) atTop
        (𝓝 (C * Real.pi / (4 * γ) * 0)) := tendsto_const_nhds.mul tendsto_inv_atTop_zero
    simpa [mul_zero] using ht

/-- **Abel-damped Fresnel arc-vanishing criterion on `[0, π / 4]`**: if `0 < ε`, `0 < γ`,
`c, C : ℝ`, `k : ℕ`, and `g : ℂ → ℂ` satisfies
`‖g (R * exp (I * θ))‖ ≤ C * (1 + R)^k * exp (-ε R² cos(2θ) - γ R² sin(2θ) + c R)`
for all `R ≥ 1` and `θ ∈ [0, π / 4]`, then the outer circular arc integral over `[0, π / 4]`
vanishes as `R → ∞`. -/
theorem tendsto_fresnel_arc_damped_zero {ε γ c C : ℝ} {k : ℕ} (hε : 0 < ε) (hγ : 0 < γ)
    {g : ℂ → ℂ}
    (hbound : ∀ R : ℝ, 1 ≤ R → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 4),
      ‖g ((R : ℂ) * exp (I * (θ : ℂ)))‖ ≤
        C * (1 + R) ^ k *
          Real.exp (-ε * R ^ 2 * Real.cos (2 * θ) - γ * R ^ 2 * Real.sin (2 * θ) + c * R)) :
    Tendsto
      (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 4),
        g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    have h1 := hbound 1 le_rfl 0 ⟨le_rfl, by positivity⟩
    rw [mul_assoc] at h1
    have hpos : 0 < (1 + (1 : ℝ)) ^ k *
        Real.exp (-ε * 1 ^ 2 * Real.cos (2 * 0) - γ * 1 ^ 2 * Real.sin (2 * 0) + c * 1) := by
      positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hpos
  set δ := min ε γ
  have hδ : 0 < δ := lt_min hε hγ
  obtain ⟨K, _, hK⟩ := poly_exp_quad_le hδ c (k + 1)
  refine squeeze_zero_norm'
    (a := fun R : ℝ ↦ C * K * (Real.pi / 4) * Real.exp (-(δ / 4) * R ^ 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 ≤ R := by linarith
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * K * Real.exp (-(δ / 4) * R ^ 2)) (a := (0 : ℝ)) (b := Real.pi / 4)
      (f := fun θ : ℝ ↦
        g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ)))) fun θ hθ ↦ by
      rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hθ
      have hθm : θ ∈ Icc (0 : ℝ) (Real.pi / 4) := ⟨hθ.1.le, hθ.2⟩
      have h2θ : 2 * θ ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθm.1], by linarith [hθm.2]⟩
      have hc0 : 0 ≤ Real.cos (2 * θ) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [h2θ.1, Real.pi_pos], h2θ.2⟩
      have hs0 : 0 ≤ Real.sin (2 * θ) :=
        Real.sin_nonneg_of_mem_Icc ⟨h2θ.1, by linarith [h2θ.2, Real.pi_pos]⟩
      have hsum : 1 ≤ Real.cos (2 * θ) + Real.sin (2 * θ) := one_le_cos_add_sin_two_mul hθm
      have hdamp : δ ≤ ε * Real.cos (2 * θ) + γ * Real.sin (2 * θ) := by
        have h1 : δ * Real.cos (2 * θ) ≤ ε * Real.cos (2 * θ) :=
          mul_le_mul_of_nonneg_right (min_le_left ε γ) hc0
        have h2 : δ * Real.sin (2 * θ) ≤ γ * Real.sin (2 * θ) :=
          mul_le_mul_of_nonneg_right (min_le_right ε γ) hs0
        nlinarith [mul_le_mul_of_nonneg_left hsum hδ.le]
      have hexp : -ε * R ^ 2 * Real.cos (2 * θ) - γ * R ^ 2 * Real.sin (2 * θ) + c * R ≤
          -δ * R ^ 2 + c * R := by
        have hmul := mul_le_mul_of_nonneg_left hdamp (sq_nonneg R)
        linarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hR0, Complex.norm_exp_I_mul_ofReal, mul_one]
      calc ‖g ((R : ℂ) * exp (I * (θ : ℂ)))‖ * R
          ≤ (C * (1 + R) ^ k *
              Real.exp (-ε * R ^ 2 * Real.cos (2 * θ) - γ * R ^ 2 * Real.sin (2 * θ) + c * R)) *
              R := mul_le_mul_of_nonneg_right (hbound R hR θ hθm) hR0
        _ ≤ (C * (1 + R) ^ k * Real.exp (-δ * R ^ 2 + c * R)) * (1 + R) := by
            have hR1 : R ≤ 1 + R := by linarith
            gcongr
        _ = C * ((1 + R) ^ (k + 1) * Real.exp (-δ * R ^ 2 + c * R)) := by rw [pow_succ]; ring
        _ ≤ C * (K * Real.exp (-(δ / 4) * R ^ 2)) := mul_le_mul_of_nonneg_left (hK R hR) hC0
        _ = C * K * Real.exp (-(δ / 4) * R ^ 2) := by ring
    have hpi : |Real.pi / 4 - 0| = Real.pi / 4 := by
      rw [sub_zero, abs_of_pos (by positivity)]
    rw [hpi] at hle
    linarith
  · simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_exp_neg_mul_sq_atTop (by positivity))

/-- **Abel-damped Fresnel contour rotation to angle `π / 4`**: if `0 < ε`, `0 < γ`, `g : ℂ → ℂ`
is continuous on `closedInfiniteSector 0 (π / 4)`, complex-differentiable on
`openInfiniteSector 0 (π / 4)`, and satisfies the Abel-damped quadratic-exponential bound on
`[1, ∞) × [0, π / 4]`, then both the arc integral vanishes and the rotated ray integrand is
integrable on `(0, ∞)`, so `∫ r in 0..R, g r` converges to the rotated ray integral at `π / 4`. -/
theorem tendsto_integral_ray_eq_rotated_damped {ε γ c C : ℝ} {k : ℕ} (hε : 0 < ε) (hγ : 0 < γ)
    {g : ℂ → ℂ} (hc : ContinuousOn g (closedInfiniteSector 0 (Real.pi / 4)))
    (hd : DifferentiableOn ℂ g (openInfiniteSector 0 (Real.pi / 4)))
    (hbound : ∀ R : ℝ, 1 ≤ R → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 4),
      ‖g ((R : ℂ) * exp (I * (θ : ℂ)))‖ ≤
        C * (1 + R) ^ k *
          Real.exp (-ε * R ^ 2 * Real.cos (2 * θ) - γ * R ^ 2 * Real.sin (2 * θ) + c * R)) :
    Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, g (r : ℂ)) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ),
        g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
  have harc := tendsto_fresnel_arc_damped_zero hε hγ hbound
  have hC0 : 0 ≤ C := by
    have h1 := hbound 1 le_rfl 0 ⟨le_rfl, by positivity⟩
    rw [mul_assoc] at h1
    have hpos : 0 < (1 + (1 : ℝ)) ^ k *
        Real.exp (-ε * 1 ^ 2 * Real.cos (2 * 0) - γ * 1 ^ 2 * Real.sin (2 * 0) + c * 1) := by
      positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hpos
  let φ : ℝ → ℂ := fun u ↦
    g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))
  have hcont : ContinuousOn φ (Ici (0 : ℝ)) := by
    refine (hc.comp (by fun_prop) fun u hu ↦ ?_).mul continuousOn_const
    exact ⟨u, hu, Real.pi / 4, ⟨by positivity, le_rfl⟩, rfl⟩
  have hint_Ioc : IntegrableOn φ (Ioc (0 : ℝ) 1) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨K, _, hK⟩ := poly_exp_quad_le hγ c k
  have hint_Ioi : IntegrableOn φ (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ C * K * Real.exp (-(γ / 4) * u ^ 2)) (Ioi (1 : ℝ)) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < γ / 4)).const_mul (C * K)).integrableOn
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
    have hbd := hbound u hu1 (Real.pi / 4) ⟨by positivity, le_rfl⟩
    have h2pi : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2pi, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_sub, mul_one,
      ← neg_mul] at hbd
    have hnorm : ‖φ u‖ = ‖g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))‖ := by
      dsimp only [φ]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [hnorm]
    calc ‖g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))‖
        ≤ C * (1 + u) ^ k * Real.exp (-γ * u ^ 2 + c * u) := hbd
      _ = C * ((1 + u) ^ k * Real.exp (-γ * u ^ 2 + c * u)) := by ring
      _ ≤ C * (K * Real.exp (-(γ / 4) * u ^ 2)) := mul_le_mul_of_nonneg_left (hK u hu1) hC0
      _ = C * K * Real.exp (-(γ / 4) * u ^ 2) := by ring
  have hint : IntegrableOn φ (Ioi (0 : ℝ)) := by
    have hunion : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion]
    exact hint_Ioc.union hint_Ioi
  exact tendsto_integral_ray_eq_rotated (by positivity : (0 : ℝ) ≤ Real.pi / 4) hc hd harc hint

end FresnelArc

/-! ### Fresnel Integral Witnesses and Sharpness Counterexample -/

section FresnelWitnesses

private lemma exp_I_mul_pi_div_two : exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
  rw [mul_comm, ofReal_div, ofReal_ofNat, exp_mul_I, cos_pi_div_two, sin_pi_div_two]
  simp

private lemma polar_sq_re_damped (ε γ R θ : ℝ) :
    (((-(ε : ℂ) + I * (γ : ℂ)) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2)).re =
      -ε * R ^ 2 * Real.cos (2 * θ) - γ * R ^ 2 * Real.sin (2 * θ) := by
  have hexp : exp (I * (θ : ℂ)) ^ 2 = exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, hexp, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im,
    pow_two]
  ring

private lemma polar_pi_div_four_sq (u : ℝ) :
    ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 2 = I * (u : ℂ) ^ 2 := by
  rw [mul_pow, ← exp_natCast_mul]
  have harg : (2 : ℕ) * (I * ((Real.pi / 4 : ℝ) : ℂ)) = I * ((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, exp_I_mul_pi_div_two]
  ring

/-- **Classical Fresnel integral**: for every `γ > 0`,
`∫ r in 0..R, exp (i γ r²) → (√(π / γ) / 2) * exp (i π / 4)` as `R → ∞`. -/
theorem tendsto_integral_exp_I_mul_sq {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, exp (I * (γ : ℂ) * (r : ℂ) ^ 2)) atTop
      (𝓝 (((Real.sqrt (Real.pi / γ) / 2 : ℝ) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
  let g : ℂ → ℂ := fun z ↦ exp (I * (γ : ℂ) * z ^ 2)
  have hg_diff : Differentiable ℂ g := by fun_prop
  have harc : Tendsto
      (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 4),
        g ((R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0) := by
    refine tendsto_fresnel_arc_zero (C := 1) hγ fun R _ θ _ ↦ ?_
    dsimp only [g]
    rw [norm_exp, one_mul]
    have hre := polar_sq_re_damped 0 γ R θ
    simp only [ofReal_zero, neg_zero, zero_add, zero_mul, zero_sub] at hre
    rw [hre]
    exact le_of_eq (congr_arg Real.exp (by ring))
  have hrot_eq : ∀ u : ℝ,
      g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.exp (-γ * u ^ 2) : ℝ) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    intro u
    dsimp only [g]
    rw [polar_pi_div_four_sq, ofReal_exp]
    congr 2
    have hI : I * (γ : ℂ) * (I * (u : ℂ) ^ 2) = ((-(γ * u ^ 2) : ℝ) : ℂ) := by
      push_cast
      calc I * (γ : ℂ) * (I * (u : ℂ) ^ 2) = (I * I) * ((γ : ℂ) * (u : ℂ) ^ 2) := by ring
        _ = -((γ : ℂ) * (u : ℂ) ^ 2) := by rw [I_mul_I]; ring
    rw [hI]
    push_cast
    ring
  have hint : IntegrableOn
      (fun u : ℝ ↦ g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) *
        exp (I * ((Real.pi / 4 : ℝ) : ℂ)))
      (Ioi 0) := by
    simp_rw [hrot_eq]
    exact (((integrable_exp_neg_mul_sq hγ).ofReal (𝕜 := ℂ)).mul_const _).integrableOn
  have hmain := tendsto_integral_ray_eq_rotated (by positivity : (0 : ℝ) ≤ Real.pi / 4)
    hg_diff.continuous.continuousOn hg_diff.differentiableOn harc hint
  have heval : (∫ u in Ioi (0 : ℝ),
      g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) =
      ((Real.sqrt (Real.pi / γ) / 2 : ℝ) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    simp_rw [hrot_eq]
    rw [integral_mul_const]
    have hofR : (∫ u in Ioi (0 : ℝ), ((Real.exp (-γ * u ^ 2) : ℝ) : ℂ)) =
        ((∫ u in Ioi (0 : ℝ), Real.exp (-γ * u ^ 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofR, integral_gaussian_Ioi]
  simpa only [g, heval] using hmain

/-- **Abel-damped linear Fresnel integral**: for `0 < ε` and `0 < γ`, rotating to `π / 4` via
`tendsto_integral_ray_eq_rotated_damped` yields
`∫ r in 0..R, r * exp ((-ε + i γ) r²) → (2 * (ε - i γ))⁻¹` as `R → ∞`. -/
theorem tendsto_integral_mul_exp_damped_I_mul_sq {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    Tendsto
      (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R,
        (r : ℂ) * exp ((-(ε : ℂ) + I * (γ : ℂ)) * (r : ℂ) ^ 2))
      atTop (𝓝 ((2 * ((ε : ℂ) - I * (γ : ℂ)))⁻¹)) := by
  let g : ℂ → ℂ := fun z ↦ z * exp ((-(ε : ℂ) + I * (γ : ℂ)) * z ^ 2)
  have hg_diff : Differentiable ℂ g := by fun_prop
  have hbound : ∀ R : ℝ, 1 ≤ R → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 4),
      ‖g ((R : ℂ) * exp (I * (θ : ℂ)))‖ ≤
        1 * (1 + R) ^ 1 *
          Real.exp (-ε * R ^ 2 * Real.cos (2 * θ) - γ * R ^ 2 * Real.sin (2 * θ) + 0 * R) := by
    intro R hR θ _
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Complex.norm_exp_I_mul_ofReal, mul_one, norm_exp, polar_sq_re_damped]
    simp only [one_mul, pow_one, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hmain := tendsto_integral_ray_eq_rotated_damped hε hγ
    hg_diff.continuous.continuousOn hg_diff.differentiableOn hbound
  have heval : (∫ u in Ioi (0 : ℝ),
      g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) =
      (2 * ((ε : ℂ) - I * (γ : ℂ)))⁻¹ := by
    have hrot : ∀ u : ℝ,
        g ((u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) =
          I * ((u : ℂ) * exp (-((γ : ℂ) + I * (ε : ℂ)) * (u : ℂ) ^ 2)) := by
      intro u
      dsimp only [g]
      rw [polar_pi_div_four_sq]
      have hexp : exp (I * ((Real.pi / 4 : ℝ) : ℂ)) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) = I := by
        rw [← exp_add]
        have harg : I * ((Real.pi / 4 : ℝ) : ℂ) + I * ((Real.pi / 4 : ℝ) : ℂ) =
            I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [harg, exp_I_mul_pi_div_two]
      have harg2 : (-(ε : ℂ) + I * (γ : ℂ)) * (I * (u : ℂ) ^ 2) =
          -((γ : ℂ) + I * (ε : ℂ)) * (u : ℂ) ^ 2 := by
        calc (-(ε : ℂ) + I * (γ : ℂ)) * (I * (u : ℂ) ^ 2)
            = ((I * I) * (γ : ℂ) - I * (ε : ℂ)) * (u : ℂ) ^ 2 := by ring
          _ = -((γ : ℂ) + I * (ε : ℂ)) * (u : ℂ) ^ 2 := by rw [I_mul_I]; ring
      rw [harg2]
      calc (u : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) *
              exp (-((γ : ℂ) + I * (ε : ℂ)) * (u : ℂ) ^ 2) *
              exp (I * ((Real.pi / 4 : ℝ) : ℂ))
          = (exp (I * ((Real.pi / 4 : ℝ) : ℂ)) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) *
              ((u : ℂ) * exp (-((γ : ℂ) + I * (ε : ℂ)) * (u : ℂ) ^ 2)) := by ring
        _ = I * ((u : ℂ) * exp (-((γ : ℂ) + I * (ε : ℂ)) * (u : ℂ) ^ 2)) := by rw [hexp]
    simp_rw [hrot]
    rw [integral_const_mul, integral_mul_cexp_neg_mul_sq (b := (γ : ℂ) + I * (ε : ℂ))
      (by simp [hγ])]
    have hne1 : (2 : ℂ) * ((γ : ℂ) + I * (ε : ℂ)) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, zero_re, re_ofNat, im_ofNat,
        mul_zero, sub_zero, add_zero, zero_mul] at hre
      linarith
    have hne2 : (2 : ℂ) * ((ε : ℂ) - I * (γ : ℂ)) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im, zero_re, re_ofNat, im_ofNat,
        mul_zero, sub_zero, zero_mul] at hre
      linarith
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_eq_div_iff hne1 hne2]
    calc I * (2 * ((ε : ℂ) - I * (γ : ℂ)))
        = 2 * (I * (ε : ℂ) - (I * I) * (γ : ℂ)) := by ring
      _ = 1 * (2 * ((γ : ℂ) + I * (ε : ℂ))) := by rw [I_mul_I]; ring
  simpa only [g, heval] using hmain

private lemma not_tendsto_exp_I_mul_sq {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ exp (I * (γ : ℂ) * (R : ℂ) ^ 2)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * (n : ℝ) / γ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi / γ) tendsto_natCast_atTop_atTop)
        |>.congr fun n ↦ by ring)
  have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt ((2 * (n : ℝ) + 1) * Real.pi / γ)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    have hlin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
      (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    exact (Tendsto.const_mul_atTop (by positivity : 0 < Real.pi / γ) hlin).congr fun n ↦ by ring
  have hL1 : L = 1 := by
    have hcomp := hL.comp h1
    have hconst : Tendsto (fun n : ℕ ↦ exp (I * (γ : ℂ) *
        ((Real.sqrt (2 * Real.pi * (n : ℝ) / γ) : ℝ) : ℂ) ^ 2)) atTop (𝓝 (1 : ℂ)) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
      have harg : I * (γ : ℂ) * ((2 * Real.pi * (n : ℝ) / γ : ℝ) : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        push_cast
        field_simp [hγ.ne']
      rw [harg, exp_natCast_mul, exp_two_pi_mul_I, one_pow]
    exact tendsto_nhds_unique hcomp hconst
  have hL2 : L = -1 := by
    have hcomp := hL.comp h2
    have hconst : Tendsto (fun n : ℕ ↦ exp (I * (γ : ℂ) *
        ((Real.sqrt ((2 * (n : ℝ) + 1) * Real.pi / γ) : ℝ) : ℂ) ^ 2)) atTop (𝓝 (-1 : ℂ)) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
      have harg : I * (γ : ℂ) * (((2 * (n : ℝ) + 1) * Real.pi / γ : ℝ) : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * I) + (Real.pi : ℂ) * I := by
        push_cast
        field_simp [hγ.ne']
      rw [harg, exp_add, exp_natCast_mul, exp_two_pi_mul_I, one_pow, one_mul, exp_pi_mul_I]
    exact tendsto_nhds_unique hcomp hconst
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  exact hne (hL1.symm.trans hL2)

/-- Exact finite-interval primitive for the unregularized linear Fresnel integrand: for every
`γ ≠ 0` and `R : ℝ`,
`∫ r in 0..R, r * exp (i γ r²) = (exp (i γ R²) - 1) / (2 i γ)`. -/
theorem integral_mul_exp_I_mul_sq {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, (r : ℂ) * exp (I * (γ : ℂ) * (r : ℂ) ^ 2)) =
      (exp (I * (γ : ℂ) * (R : ℂ) ^ 2) - 1) / (2 * I * (γ : ℂ)) := by
  have hden : 2 * I * (γ : ℂ) ≠ 0 := by simp [Complex.I_ne_zero, hγ]
  have hcont : Continuous (fun r : ℝ ↦ (r : ℂ) * exp (I * (γ : ℂ) * (r : ℂ) ^ 2)) := by fun_prop
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ exp (I * (γ : ℂ) * (t : ℂ) ^ 2) / (2 * I * (γ : ℂ)))
        ((r : ℂ) * exp (I * (γ : ℂ) * (r : ℂ) ^ 2)) r := by
    intro r _
    have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun t : ℝ ↦ I * (γ : ℂ) * (t : ℂ) ^ 2)
        (I * (γ : ℂ) * (2 * (r : ℂ))) r := by
      simpa [pow_one, mul_one] using (hofR.pow 2).const_mul (I * (γ : ℂ))
    have hexp : HasDerivAt (fun t : ℝ ↦ exp (I * (γ : ℂ) * (t : ℂ) ^ 2))
        (exp (I * (γ : ℂ) * (r : ℂ) ^ 2) * (I * (γ : ℂ) * (2 * (r : ℂ)))) r :=
      (Complex.hasDerivAt_exp _).comp r hsq
    have hdiv := hexp.div_const (2 * I * (γ : ℂ))
    have hval : exp (I * (γ : ℂ) * (r : ℂ) ^ 2) * (I * (γ : ℂ) * (2 * (r : ℂ))) /
        (2 * I * (γ : ℂ)) = (r : ℂ) * exp (I * (γ : ℂ) * (r : ℂ) ^ 2) := by
      have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
      field_simp [hden, hγc]
    rwa [hval] at hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    exp_zero, sub_div]

/-- **Divergence of the unregularized linear Fresnel integral**: for every `γ > 0`,
`∫ r in 0..R, r * exp (i γ r²)` has no finite limit as `R → ∞`. -/
theorem not_tendsto_integral_mul_exp_I_mul_sq {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ L : ℂ, Tendsto
      (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (r : ℂ) * exp (I * (γ : ℂ) * (r : ℂ) ^ 2))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  refine not_tendsto_exp_I_mul_sq hγ ⟨2 * I * (γ : ℂ) * L + 1, ?_⟩
  have hden : 2 * I * (γ : ℂ) ≠ 0 := by simp [Complex.I_ne_zero, hγ.ne']
  have hconv : Tendsto (fun R : ℝ ↦
      2 * I * (γ : ℂ) * ((exp (I * (γ : ℂ) * (R : ℂ) ^ 2) - 1) / (2 * I * (γ : ℂ))) + 1)
      atTop (𝓝 (2 * I * (γ : ℂ) * L + 1)) := by
    simp_rw [← integral_mul_exp_I_mul_sq hγ.ne']
    exact (tendsto_const_nhds.mul hL).add tendsto_const_nhds
  refine hconv.congr fun R ↦ ?_
  rw [mul_div_cancel₀ _ hden, sub_add_cancel]

/-- Exact closed form of the outer circular arc integral over `[0, π / 4]` for
`g z = z * exp (i γ z²)` (`γ ≠ 0`). -/
theorem integral_arc_mul_exp_I_mul_sq {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 4),
      ((R : ℂ) * exp (I * (θ : ℂ))) *
        exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2) *
        (I * (R : ℂ) * exp (I * (θ : ℂ)))) =
      (exp (-(γ : ℂ) * (R : ℂ) ^ 2) - exp (I * (γ : ℂ) * (R : ℂ) ^ 2)) / (2 * I * (γ : ℂ)) := by
  have hden : 2 * I * (γ : ℂ) ≠ 0 := by simp [Complex.I_ne_zero, hγ]
  have hcont : Continuous (fun θ : ℝ ↦
      ((R : ℂ) * exp (I * (θ : ℂ))) *
        exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2) *
        (I * (R : ℂ) * exp (I * (θ : ℂ)))) := by fun_prop
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt
        (fun t : ℝ ↦ exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (t : ℂ))) ^ 2) / (2 * I * (γ : ℂ)))
        (((R : ℂ) * exp (I * (θ : ℂ))) *
          exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2) *
          (I * (R : ℂ) * exp (I * (θ : ℂ)))) θ := by
    intro θ _
    have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    have hIθ : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I θ := by simpa using hofR.const_mul I
    have hexpI : HasDerivAt (fun t : ℝ ↦ exp (I * (t : ℂ))) (exp (I * (θ : ℂ)) * I) θ :=
      (Complex.hasDerivAt_exp _).comp θ hIθ
    have hpolar : HasDerivAt (fun t : ℝ ↦ (R : ℂ) * exp (I * (t : ℂ)))
        ((R : ℂ) * (exp (I * (θ : ℂ)) * I)) θ := hexpI.const_mul (R : ℂ)
    have hsq : HasDerivAt (fun t : ℝ ↦ I * (γ : ℂ) * ((R : ℂ) * exp (I * (t : ℂ))) ^ 2)
        (I * (γ : ℂ) * (2 * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 1 *
          ((R : ℂ) * (exp (I * (θ : ℂ)) * I)))) θ := (hpolar.pow 2).const_mul (I * (γ : ℂ))
    have hcomp : HasDerivAt (fun t : ℝ ↦ exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (t : ℂ))) ^ 2))
        (exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2) *
          (I * (γ : ℂ) * (2 * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 1 *
            ((R : ℂ) * (exp (I * (θ : ℂ)) * I))))) θ :=
      (Complex.hasDerivAt_exp _).comp θ hsq
    have hdiv := hcomp.div_const (2 * I * (γ : ℂ))
    have hval : exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2) *
          (I * (γ : ℂ) * (2 * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 1 *
            ((R : ℂ) * (exp (I * (θ : ℂ)) * I)))) / (2 * I * (γ : ℂ)) =
        ((R : ℂ) * exp (I * (θ : ℂ))) *
          exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2) *
          (I * (R : ℂ) * exp (I * (θ : ℂ))) := by
      have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
      simp only [pow_one]
      field_simp [hden, hγc]
    rwa [hval] at hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hpi : I * (γ : ℂ) * ((R : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 2 =
      -(γ : ℂ) * (R : ℂ) ^ 2 := by
    rw [polar_pi_div_four_sq]
    calc I * (γ : ℂ) * (I * (R : ℂ) ^ 2) = (I * I) * (γ : ℂ) * (R : ℂ) ^ 2 := by ring
      _ = -(γ : ℂ) * (R : ℂ) ^ 2 := by rw [I_mul_I]; ring
  rw [hpi]
  simp only [ofReal_zero, mul_zero, exp_zero, mul_one, sub_div]

/-- **Sharpness of the arc-vanishing hypothesis**: for every `γ > 0`, the outer circular arc
integral of the entire function `g z = z * exp (i γ z²)` over `[0, π / 4]` does not tend to `0`
as `R → ∞` (even though its rotated ray integrand `u ↦ i u exp (-γ u²)` is integrable on
`(0, ∞)`), showing that neither the arc-vanishing hypothesis in `tendsto_integral_ray_eq_rotated`
nor the damping parameter `0 < ε` in `tendsto_fresnel_arc_damped_zero` can be omitted. -/
theorem not_tendsto_arc_mul_exp_I_mul_sq_zero {γ : ℝ} (hγ : 0 < γ) :
    ¬ Tendsto
      (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 4),
        ((R : ℂ) * exp (I * (θ : ℂ))) *
          exp (I * (γ : ℂ) * ((R : ℂ) * exp (I * (θ : ℂ))) ^ 2) *
          (I * (R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0) := by
  intro harc
  refine not_tendsto_exp_I_mul_sq hγ ⟨0, ?_⟩
  have hden : 2 * I * (γ : ℂ) ≠ 0 := by simp [Complex.I_ne_zero, hγ.ne']
  have hdecay : Tendsto (fun R : ℝ ↦ exp (-(γ : ℂ) * (R : ℂ) ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ ↦ ((Real.exp (-γ * R ^ 2) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_exp_neg_mul_sq_atTop hγ)
    rw [ofReal_zero] at ht
    refine ht.congr fun R ↦ ?_
    rw [ofReal_exp]
    push_cast
    ring_nf
  have hdiff : Tendsto (fun R : ℝ ↦
      exp (-(γ : ℂ) * (R : ℂ) ^ 2) -
        2 * I * (γ : ℂ) *
          ((exp (-(γ : ℂ) * (R : ℂ) ^ 2) - exp (I * (γ : ℂ) * (R : ℂ) ^ 2)) /
            (2 * I * (γ : ℂ))))
      atTop (𝓝 0) := by
    simp_rw [← integral_arc_mul_exp_I_mul_sq hγ.ne']
    simpa [mul_zero, sub_zero] using hdecay.sub (tendsto_const_nhds.mul harc)
  refine hdiff.congr fun R ↦ ?_
  rw [mul_div_cancel₀ _ hden]
  ring

end FresnelWitnesses

end Complex
