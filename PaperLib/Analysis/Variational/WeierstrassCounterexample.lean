/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weierstrass's Counterexample to the Naive Dirichlet Principle

Weierstrass's 1870 counterexample shows that a variational functional bounded below on `C¹([-1, 1])`
with prescribed boundary values need not attain its infimum: the degenerate weighted energy
`weierstrassEnergy u = ∫ x in (-1)..1, (x * u'(x)) ^ 2` is strictly positive whenever `a ≠ b`, yet
the explicit smooth family `weierstrassApprox a b ε` sends the energy to `0` as `ε → 0⁺` while
converging pointwise to a discontinuous step function. By contrast, the unweighted 1D Dirichlet
energy `dirichletEnergy1D u = ∫ x in (-1)..1, u'(x) ^ 2` attains its unique minimum at
`affineInterpolant a b`, with first variation governed by Euler–Lagrange integration by parts.

## Main declarations

* `Variational.weierstrassEnergy`, `Variational.dirichletEnergy1D`,
  `Variational.IsWeierstrassAdmissible`, `Variational.affineInterpolant`,
  `Variational.weierstrassApprox`.
* `Variational.weierstrassEnergy_nonneg`, `Variational.dirichletEnergy1D_nonneg`,
  `Variational.weierstrassEnergy_pos_of_ne`.
* `Variational.contDiff_weierstrassApprox`, `Variational.isWeierstrassAdmissible_weierstrassApprox`,
  `Variational.hasDerivAt_weierstrassApprox`, `Variational.weierstrassEnergy_weierstrassApprox_le`,
  `Variational.tendsto_weierstrassEnergy_weierstrassApprox`,
  `Variational.tendsto_weierstrassApprox_of_neg`, `Variational.tendsto_weierstrassApprox_of_pos`.
* `Variational.sInf_weierstrassEnergy_eq_zero`, `Variational.not_exists_isMinOn_weierstrassEnergy`,
  `Variational.isMinOn_weierstrassEnergy_const`.
* `Variational.isWeierstrassAdmissible_affineInterpolant`,
  `Variational.dirichletEnergy1D_affineInterpolant`,
  `Variational.dirichletEnergy1D_eq_add_sub_affineInterpolant`,
  `Variational.dirichletEnergy1D_affineInterpolant_le`,
  `Variational.isMinOn_dirichletEnergy1D_affineInterpolant`,
  `Variational.dirichletEnergy1D_eq_affineInterpolant_iff`.
* `Variational.dirichletEnergy1D_add_smul`, `Variational.hasDerivAt_dirichletEnergy1D`,
  `Variational.integral_deriv_mul_deriv_eq_neg_integral_deriv_deriv_mul`,
  `Variational.hasDerivAt_dirichletEnergy1D_eq_neg_two_mul_integral_deriv_deriv`.
* `Variational.exists_weierstrassAdmissible_witnesses`,
  `Variational.weierstrass_counterexample_unit_step`, `Variational.weierstrass_sharpness_const_one`.

## References

* Martin J. Gander, Hui Zhang, *Schwarz methods by domain truncation*, arXiv:2207.09791 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Variational

/-! ### Definitions and basic API -/

/-- Weierstrass's degenerate weighted energy functional
`∫ x in (-1)..1, (x * deriv u x) ^ 2` on `[-1, 1]`. -/
noncomputable def weierstrassEnergy (u : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (x * deriv u x) ^ 2

/-- The unweighted one-dimensional Dirichlet energy functional
`∫ x in (-1)..1, (deriv u x) ^ 2` on `[-1, 1]`. -/
noncomputable def dirichletEnergy1D (u : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (deriv u x) ^ 2

/-- Admissibility for the Weierstrass and 1D Dirichlet problems on `[-1, 1]`:
`u` is `C¹` on `[-1, 1]` with prescribed boundary values `u (-1) = a` and `u 1 = b`. -/
def IsWeierstrassAdmissible (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Icc (-1) 1) ∧ u (-1) = a ∧ u 1 = b

/-- The unique affine (1D harmonic) interpolant on `[-1, 1]` taking value `a` at `-1`
and value `b` at `1`. -/
noncomputable def affineInterpolant (a b x : ℝ) : ℝ :=
  (a + b) / 2 + ((b - a) / 2) * x

/-- Explicit smooth minimizing sequence for Weierstrass's functional on `[-1, 1]`,
interpolating between `a` at `-1` and `b` at `1` across a transition layer of width `ε > 0`. -/
noncomputable def weierstrassApprox (a b ε : ℝ) (x : ℝ) : ℝ :=
  (a + b) / 2 + ((b - a) / (2 * Real.arctan (1 / ε))) * Real.arctan (x / ε)

theorem weierstrassEnergy_def (u : ℝ → ℝ) :
    weierstrassEnergy u = ∫ x in (-1 : ℝ)..1, (x * deriv u x) ^ 2 := rfl

theorem dirichletEnergy1D_def (u : ℝ → ℝ) :
    dirichletEnergy1D u = ∫ x in (-1 : ℝ)..1, (deriv u x) ^ 2 := rfl

@[simp, grind =]
theorem isWeierstrassAdmissible_iff (a b : ℝ) (u : ℝ → ℝ) :
    IsWeierstrassAdmissible a b u ↔ ContDiffOn ℝ 1 u (Icc (-1) 1) ∧ u (-1) = a ∧ u 1 = b :=
  Iff.rfl

theorem affineInterpolant_def (a b x : ℝ) :
    affineInterpolant a b x = (a + b) / 2 + ((b - a) / 2) * x := rfl

theorem weierstrassApprox_def (a b ε x : ℝ) :
    weierstrassApprox a b ε x =
      (a + b) / 2 + ((b - a) / (2 * Real.arctan (1 / ε))) * Real.arctan (x / ε) := rfl

@[simp, grind =]
theorem affineInterpolant_neg_one (a b : ℝ) : affineInterpolant a b (-1) = a := by
  simp only [affineInterpolant_def]; ring

@[simp, grind =]
theorem affineInterpolant_one (a b : ℝ) : affineInterpolant a b 1 = b := by
  simp only [affineInterpolant_def]; ring

@[simp, grind =]
theorem affineInterpolant_zero (a b : ℝ) : affineInterpolant a b 0 = (a + b) / 2 := by
  simp only [affineInterpolant_def]; ring

@[simp, grind =]
theorem affineInterpolant_self (a x : ℝ) : affineInterpolant a a x = a := by
  simp only [affineInterpolant_def]; ring

@[simp, grind =]
theorem weierstrassApprox_zero (a b ε : ℝ) : weierstrassApprox a b ε 0 = (a + b) / 2 := by
  simp [weierstrassApprox_def]

@[simp, grind =]
theorem weierstrassApprox_self (a ε x : ℝ) : weierstrassApprox a a ε x = a := by
  simp only [weierstrassApprox_def]; ring

@[simp]
theorem weierstrassEnergy_const (c : ℝ) : weierstrassEnergy (fun _ ↦ c) = 0 := by
  simp [weierstrassEnergy_def]

@[simp]
theorem dirichletEnergy1D_const (c : ℝ) : dirichletEnergy1D (fun _ ↦ c) = 0 := by
  simp [dirichletEnergy1D_def]

/-- Every constant function `x ↦ a` is admissible for matching boundary values `a = b`. -/
theorem isWeierstrassAdmissible_const (a : ℝ) : IsWeierstrassAdmissible a a (fun _ ↦ a) :=
  ⟨contDiffOn_const, rfl, rfl⟩

/-- `weierstrassEnergy` is always nonnegative. -/
theorem weierstrassEnergy_nonneg (u : ℝ → ℝ) : 0 ≤ weierstrassEnergy u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _

/-- `dirichletEnergy1D` is always nonnegative. -/
theorem dirichletEnergy1D_nonneg (u : ℝ → ℝ) : 0 ≤ dirichletEnergy1D u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _

/-! ### Internal regularity and derivative-on-interval helpers -/

private lemma deriv_eq_derivWithin_Ioo {u : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv u x = derivWithin u (Icc (-1) 1) x :=
  (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm

private lemma hasDerivAt_of_contDiffOn_one {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc (-1) 1))
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt u (derivWithin u (Icc (-1) 1) x) x :=
  (hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

private lemma continuousOn_derivWithin_Icc {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc (-1) 1)) :
    ContinuousOn (derivWithin u (Icc (-1) 1)) (Icc (-1) 1) :=
  hu.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl

private lemma integral_congr_Ioo {f g : ℝ → ℝ} (h : ∀ x ∈ Ioo (-1 : ℝ) 1, f x = g x) :
    (∫ x in (-1 : ℝ)..1, f x) = ∫ x in (-1 : ℝ)..1, g x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 hx
  rw [uIoc_of_le (by norm_num)] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩

private lemma weierstrassEnergy_eq_derivWithin (u : ℝ → ℝ) :
    weierstrassEnergy u = ∫ x in (-1 : ℝ)..1, (x * derivWithin u (Icc (-1) 1) x) ^ 2 :=
  integral_congr_Ioo fun _ hx ↦ by rw [deriv_eq_derivWithin_Ioo hx]

private lemma dirichletEnergy1D_eq_derivWithin (u : ℝ → ℝ) :
    dirichletEnergy1D u = ∫ x in (-1 : ℝ)..1, (derivWithin u (Icc (-1) 1) x) ^ 2 :=
  integral_congr_Ioo fun _ hx ↦ by rw [deriv_eq_derivWithin_Ioo hx]

private lemma eq_of_derivWithin_eq_zero_on_Ioo {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (-1) 1))
    (hzero : ∀ x ∈ Ioo (-1 : ℝ) 1, derivWithin u (Icc (-1) 1) x = 0)
    {x y : ℝ} (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) : u x = u y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u hlt
    (hu.continuousOn.mono (Icc_subset_Icc hx.1 hy.2)) fun t ht ↦
      (hasDerivAt_of_contDiffOn_one hu ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
        |>.differentiableAt.differentiableWithinAt
  have hc' : c ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hnum : (u y - u x) / (y - x) = 0 := by
    rw [← hslope, deriv_eq_derivWithin_Ioo hc', hzero c hc']
  have hsub : u y - u x = 0 := (div_eq_zero_iff.mp hnum).resolve_right (sub_ne_zero.mpr hlt.ne')
  linarith

/-! ### Strict positivity of Weierstrass's energy for distinct boundary values -/

/-- If `u` is `C¹([-1, 1])` with distinct boundary values `u (-1) = a ≠ b = u 1`, then
Weierstrass's energy `weierstrassEnergy u` is strictly positive. -/
theorem weierstrassEnergy_pos_of_ne {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsWeierstrassAdmissible a b u) (hab : a ≠ b) : 0 < weierstrassEnergy u := by
  rw [weierstrassEnergy_eq_derivWithin]
  have hcont_du := continuousOn_derivWithin_Icc hu.1
  have hex : ∃ x₀ ∈ Ioo (-1 : ℝ) 1, x₀ ≠ 0 ∧ derivWithin u (Icc (-1) 1) x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ Ioo (-1 : ℝ) 1, derivWithin u (Icc (-1) 1) x = 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        have hcont0 : ContinuousAt (derivWithin u (Icc (-1) 1)) 0 :=
          hcont_du.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
        have hev : derivWithin u (Icc (-1) 1) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact hall t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
        exact tendsto_nhds_unique
          ((hcont0.tendsto.mono_left nhdsWithin_le_nhds).congr' hev) tendsto_const_nhds
      · exact hall x hx hx0
    have heq : u (-1) = u 1 :=
      eq_of_derivWithin_eq_zero_on_Ioo hu.1 hzero ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    exact hab (hu.2.1.symm.trans (heq.trans hu.2.2))
  obtain ⟨x₀, hx₀, hx₀_ne, hdu₀⟩ := hex
  exact intervalIntegral.integral_pos (by norm_num) ((continuousOn_id.mul hcont_du).pow 2)
    (fun _ _ ↦ sq_nonneg _)
    ⟨x₀, Ioo_subset_Icc_self hx₀, sq_pos_of_ne_zero (mul_ne_zero hx₀_ne hdu₀)⟩

/-! ### Explicit smooth minimizing sequence -/

private lemma arctan_one_div_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.arctan (1 / ε) := by
  rw [← Real.arctan_zero]; exact Real.arctan_strictMono (div_pos zero_lt_one hε)

/-- `weierstrassApprox a b ε` takes the boundary value `a` at `-1` for every `ε > 0`. -/
@[simp, grind =]
theorem weierstrassApprox_neg_one (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    weierstrassApprox a b ε (-1) = a := by
  have hat : Real.arctan (1 / ε) ≠ 0 := (arctan_one_div_pos hε).ne'
  rw [weierstrassApprox_def, neg_div, Real.arctan_neg]; field_simp [hat]; ring

/-- `weierstrassApprox a b ε` takes the boundary value `b` at `1` for every `ε > 0`. -/
@[simp, grind =]
theorem weierstrassApprox_one (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    weierstrassApprox a b ε 1 = b := by
  have hat : Real.arctan (1 / ε) ≠ 0 := (arctan_one_div_pos hε).ne'
  rw [weierstrassApprox_def]; field_simp [hat]; ring

/-- `weierstrassApprox a b ε` is infinitely differentiable on `ℝ`. -/
theorem contDiff_weierstrassApprox (a b ε : ℝ) : ContDiff ℝ ⊤ (weierstrassApprox a b ε) := by
  unfold weierstrassApprox
  exact contDiff_const.add
    (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const ε)))

/-- For every `ε > 0`, `weierstrassApprox a b ε` is admissible with boundary values `a` and `b`. -/
theorem isWeierstrassAdmissible_weierstrassApprox (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsWeierstrassAdmissible a b (weierstrassApprox a b ε) :=
  ⟨((contDiff_weierstrassApprox a b ε).of_le (by simp)).contDiffOn,
    weierstrassApprox_neg_one a b hε, weierstrassApprox_one a b hε⟩

private lemma hasDerivAt_arctan_div {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (t / ε)) (ε / (ε ^ 2 + x ^ 2)) x := by
  have h2 := (Real.hasDerivAt_arctan (x / ε)).comp x ((hasDerivAt_id x).div_const ε)
  have hEq : ε / (ε ^ 2 + x ^ 2) = 1 / (1 + (x / ε) ^ 2) * (1 / ε) := by
    have hε0 : ε ≠ 0 := hε.ne'
    have hden : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp [hε0, hden]
  exact hEq.symm ▸ h2

/-- Explicit derivative formula for `weierstrassApprox a b ε` when `ε > 0`. -/
theorem hasDerivAt_weierstrassApprox (a b : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (weierstrassApprox a b ε)
      (((b - a) / (2 * Real.arctan (1 / ε))) * (ε / (ε ^ 2 + x ^ 2))) x :=
  ((hasDerivAt_arctan_div hε x).const_mul ((b - a) / (2 * Real.arctan (1 / ε)))).const_add
    ((a + b) / 2)

/-- Quantitative upper bound on the Weierstrass energy of `weierstrassApprox a b ε` for `ε > 0`. -/
theorem weierstrassEnergy_weierstrassApprox_le (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    weierstrassEnergy (weierstrassApprox a b ε) ≤
      (b - a) ^ 2 * ε / (2 * Real.arctan (1 / ε)) := by
  set C : ℝ := (b - a) / (2 * Real.arctan (1 / ε))
  have hat : 0 < Real.arctan (1 / ε) := arctan_one_div_pos hε
  have hderiv : ∀ x, deriv (weierstrassApprox a b ε) x = C * (ε / (ε ^ 2 + x ^ 2)) :=
    fun x ↦ (hasDerivAt_weierstrassApprox a b hε x).deriv
  have hcont_base : Continuous (fun x : ℝ ↦ ε / (ε ^ 2 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity
  have hcont_lhs : Continuous (fun x : ℝ ↦ (x * deriv (weierstrassApprox a b ε) x) ^ 2) := by
    simp_rw [hderiv]; exact (continuous_id.mul (continuous_const.mul hcont_base)).pow 2
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1,
      (x * deriv (weierstrassApprox a b ε) x) ^ 2 ≤ (C ^ 2 * ε) * (ε / (ε ^ 2 + x ^ 2)) := by
    intro x _
    rw [hderiv x]
    have hden : 0 < ε ^ 2 + x ^ 2 := by positivity
    have hdiff : (C ^ 2 * ε) * (ε / (ε ^ 2 + x ^ 2)) - (x * (C * (ε / (ε ^ 2 + x ^ 2)))) ^ 2 =
        C ^ 2 * ε ^ 4 / (ε ^ 2 + x ^ 2) ^ 2 := by field_simp [hden.ne']; ring
    linarith [show (0 : ℝ) ≤ C ^ 2 * ε ^ 4 / (ε ^ 2 + x ^ 2) ^ 2 by positivity]
  have hftc : (∫ x in (-1 : ℝ)..1, ε / (ε ^ 2 + x ^ 2)) = 2 * Real.arctan (1 / ε) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_arctan_div hε x) (hcont_base.intervalIntegrable (-1) 1),
      neg_div, Real.arctan_neg]; ring
  calc weierstrassEnergy (weierstrassApprox a b ε)
      ≤ ∫ x in (-1 : ℝ)..1, (C ^ 2 * ε) * (ε / (ε ^ 2 + x ^ 2)) := by
          rw [weierstrassEnergy_def]
          exact intervalIntegral.integral_mono_on (by norm_num)
            (hcont_lhs.intervalIntegrable (-1) 1)
            ((continuous_const.mul hcont_base).intervalIntegrable (-1) 1) hpt
    _ = (C ^ 2 * ε) * (2 * Real.arctan (1 / ε)) := by
          rw [intervalIntegral.integral_const_mul, hftc]
    _ = (b - a) ^ 2 * ε / (2 * Real.arctan (1 / ε)) := by dsimp only [C]; field_simp [hat.ne']

private lemma tendsto_two_mul_arctan_one_div :
    Tendsto (fun ε : ℝ ↦ 2 * Real.arctan (1 / ε)) (𝓝[>] 0) (𝓝 Real.pi) := by
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((Real.tendsto_arctan_atTop.comp hinv).mono_right nhdsWithin_le_nhds)

/-- The Weierstrass energy of `weierstrassApprox a b ε` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_weierstrassEnergy_weierstrassApprox (a b : ℝ) :
    Tendsto (fun ε ↦ weierstrassEnergy (weierstrassApprox a b ε)) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto (fun ε : ℝ ↦ (b - a) ^ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (b - a) ^ 2)).mul
      (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0))
  have hbound := hnum.div tendsto_two_mul_arctan_one_div Real.pi_ne_zero
  rw [zero_div] at hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun ε ↦ weierstrassEnergy_nonneg (weierstrassApprox a b ε))
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      weierstrassEnergy_weierstrassApprox_le a b hε)

private lemma tendsto_weierstrassApprox_of_tendsto_arctan (a b x L : ℝ)
    (hL : Tendsto (fun ε : ℝ ↦ Real.arctan (x / ε)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε ↦ weierstrassApprox a b ε x) (𝓝[>] 0)
      (𝓝 ((a + b) / 2 + ((b - a) / Real.pi) * L)) := by
  simp_rw [weierstrassApprox_def]
  exact tendsto_const_nhds.add
    ((tendsto_const_nhds.div tendsto_two_mul_arctan_one_div Real.pi_ne_zero).mul hL)

/-- For every `x < 0`, `weierstrassApprox a b ε x` converges to `a` as `ε → 0⁺`. -/
theorem tendsto_weierstrassApprox_of_neg (a b : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (fun ε ↦ weierstrassApprox a b ε x) (𝓝[>] 0) (𝓝 a) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ x / ε) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hx
  have hlim := tendsto_weierstrassApprox_of_tendsto_arctan a b x (-(Real.pi / 2))
    ((Real.tendsto_arctan_atBot.comp hdiv).mono_right nhdsWithin_le_nhds)
  rwa [show (a + b) / 2 + ((b - a) / Real.pi) * (-(Real.pi / 2)) = a by
    field_simp [Real.pi_ne_zero]; ring] at hlim

/-- For every `x > 0`, `weierstrassApprox a b ε x` converges to `b` as `ε → 0⁺`. -/
theorem tendsto_weierstrassApprox_of_pos (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε ↦ weierstrassApprox a b ε x) (𝓝[>] 0) (𝓝 b) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ x / ε) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hx
  have hlim := tendsto_weierstrassApprox_of_tendsto_arctan a b x (Real.pi / 2)
    ((Real.tendsto_arctan_atTop.comp hdiv).mono_right nhdsWithin_le_nhds)
  rwa [show (a + b) / 2 + ((b - a) / Real.pi) * (Real.pi / 2) = b by
    field_simp [Real.pi_ne_zero]; ring] at hlim

/-! ### Infimum equals zero and Weierstrass's non-attainment theorem -/

/-- The infimum of `weierstrassEnergy` over all `C¹([-1, 1])` functions with boundary values
`u (-1) = a` and `u 1 = b` equals `0`. -/
theorem sInf_weierstrassEnergy_eq_zero (a b : ℝ) :
    sInf (weierstrassEnergy '' {u | IsWeierstrassAdmissible a b u}) = 0 := by
  set S : Set ℝ := weierstrassEnergy '' {u | IsWeierstrassAdmissible a b u}
  have hlb : ∀ y ∈ S, (0 : ℝ) ≤ y := by rintro _ ⟨u, _, rfl⟩; exact weierstrassEnergy_nonneg u
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev := (tendsto_weierstrassEnergy_weierstrassApprox a b).eventually (gt_mem_nhds hδ)
    obtain ⟨ε, hε, hlt⟩ := ((eventually_nhdsWithin_of_forall fun _ h ↦ h).and hev).exists
    have hle : sInf S ≤ weierstrassEnergy (weierstrassApprox a b ε) :=
      csInf_le ⟨0, hlb⟩ ⟨weierstrassApprox a b ε,
        isWeierstrassAdmissible_weierstrassApprox a b hε, rfl⟩
    linarith
  · exact le_csInf ⟨_, weierstrassApprox a b 1,
      isWeierstrassAdmissible_weierstrassApprox a b zero_lt_one, rfl⟩ hlb

/-- Weierstrass's 1870 counterexample: whenever `a ≠ b`, the weighted energy `weierstrassEnergy`
attains no minimum on the class of `C¹([-1, 1])` functions with `u (-1) = a` and `u 1 = b`. -/
theorem not_exists_isMinOn_weierstrassEnergy {a b : ℝ} (hab : a ≠ b) :
    ¬ ∃ u, IsWeierstrassAdmissible a b u ∧
      IsMinOn weierstrassEnergy {v | IsWeierstrassAdmissible a b v} u := by
  rintro ⟨u, hu, hmin⟩
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      weierstrassEnergy u ≤ weierstrassEnergy (weierstrassApprox a b ε) :=
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      hmin (isWeierstrassAdmissible_weierstrassApprox a b hε)
  linarith [weierstrassEnergy_pos_of_ne hu hab,
    ge_of_tendsto (tendsto_weierstrassEnergy_weierstrassApprox a b) hle]

/-- Sharpness at `a = b`: when the boundary values coincide, the constant function `fun _ ↦ a`
is an admissible global minimizer of `weierstrassEnergy`. -/
theorem isMinOn_weierstrassEnergy_const (a : ℝ) :
    IsWeierstrassAdmissible a a (fun _ ↦ a) ∧
      IsMinOn weierstrassEnergy {v | IsWeierstrassAdmissible a a v} (fun _ ↦ a) :=
  ⟨isWeierstrassAdmissible_const a, fun v _ ↦ by simpa using weierstrassEnergy_nonneg v⟩

/-! ### Contrast with the unweighted 1D Dirichlet integral and first variation -/

/-- Exact quadratic expansion of `dirichletEnergy1D (u + ε v)` for `u, v ∈ C¹([-1, 1])`. -/
theorem dirichletEnergy1D_add_smul {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (-1) 1)) (hv : ContDiffOn ℝ 1 v (Icc (-1) 1)) (ε : ℝ) :
    dirichletEnergy1D (fun x ↦ u x + ε * v x) =
      dirichletEnergy1D u + (2 * ∫ x in (-1 : ℝ)..1, deriv u x * deriv v x) * ε +
        dirichletEnergy1D v * ε ^ 2 := by
  have hint_u2 : IntervalIntegrable (fun x ↦ (derivWithin u (Icc (-1) 1) x) ^ 2) volume (-1) 1 :=
    ((continuousOn_derivWithin_Icc hu).pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hint_uv : IntervalIntegrable
      (fun x ↦ derivWithin u (Icc (-1) 1) x * derivWithin v (Icc (-1) 1) x) volume (-1) 1 :=
    ((continuousOn_derivWithin_Icc hu).mul
      (continuousOn_derivWithin_Icc hv)).intervalIntegrable_of_Icc (by norm_num)
  have hint_v2 : IntervalIntegrable (fun x ↦ (derivWithin v (Icc (-1) 1) x) ^ 2) volume (-1) 1 :=
    ((continuousOn_derivWithin_Icc hv).pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hcross : (∫ x in (-1 : ℝ)..1, deriv u x * deriv v x) =
      ∫ x in (-1 : ℝ)..1, derivWithin u (Icc (-1) 1) x * derivWithin v (Icc (-1) 1) x :=
    integral_congr_Ioo fun _ hx ↦ by rw [deriv_eq_derivWithin_Ioo hx, deriv_eq_derivWithin_Ioo hx]
  have hexpand : dirichletEnergy1D (fun x ↦ u x + ε * v x) =
      ∫ x in (-1 : ℝ)..1, ((derivWithin u (Icc (-1) 1) x) ^ 2 +
        (2 * ε) * (derivWithin u (Icc (-1) 1) x * derivWithin v (Icc (-1) 1) x)) +
        ε ^ 2 * (derivWithin v (Icc (-1) 1) x) ^ 2 := by
    rw [dirichletEnergy1D_def]
    refine integral_congr_Ioo fun x hx ↦ ?_
    have hsum : HasDerivAt (fun t ↦ u t + ε * v t)
        (derivWithin u (Icc (-1) 1) x + ε * derivWithin v (Icc (-1) 1) x) x :=
      (hasDerivAt_of_contDiffOn_one hu hx).add ((hasDerivAt_of_contDiffOn_one hv hx).const_mul ε)
    rw [hsum.deriv]; ring
  rw [hexpand,
    intervalIntegral.integral_add
      (hint_u2.add (hint_uv.const_mul (2 * ε))) (hint_v2.const_mul (ε ^ 2)),
    intervalIntegral.integral_add hint_u2 (hint_uv.const_mul (2 * ε)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← dirichletEnergy1D_eq_derivWithin u, ← dirichletEnergy1D_eq_derivWithin v, ← hcross]
  ring

/-- `affineInterpolant a b` is infinitely differentiable on `ℝ`. -/
theorem contDiff_affineInterpolant (a b : ℝ) : ContDiff ℝ ⊤ (affineInterpolant a b) := by
  unfold affineInterpolant; exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- `affineInterpolant a b` is admissible with boundary values `a` and `b`. -/
theorem isWeierstrassAdmissible_affineInterpolant (a b : ℝ) :
    IsWeierstrassAdmissible a b (affineInterpolant a b) :=
  ⟨((contDiff_affineInterpolant a b).of_le (by simp)).contDiffOn,
    affineInterpolant_neg_one a b, affineInterpolant_one a b⟩

/-- The derivative of `affineInterpolant a b` is identically `(b - a) / 2`. -/
theorem hasDerivAt_affineInterpolant (a b x : ℝ) :
    HasDerivAt (affineInterpolant a b) ((b - a) / 2) x := by
  have h : HasDerivAt (fun t : ℝ ↦ (a + b) / 2 + ((b - a) / 2) * t) (((b - a) / 2) * 1) x :=
    ((hasDerivAt_id x).const_mul ((b - a) / 2)).const_add ((a + b) / 2)
  rwa [mul_one] at h

/-- The 1D Dirichlet energy of `affineInterpolant a b` equals `(b - a) ^ 2 / 2`. -/
@[simp, grind =]
theorem dirichletEnergy1D_affineInterpolant (a b : ℝ) :
    dirichletEnergy1D (affineInterpolant a b) = (b - a) ^ 2 / 2 := by
  rw [dirichletEnergy1D_def]
  simp_rw [fun x ↦ (hasDerivAt_affineInterpolant a b x).deriv]
  rw [intervalIntegral.integral_const]; norm_num; ring

/-- Orthogonal (Pythagorean) decomposition of the 1D Dirichlet energy around
`affineInterpolant a b`: for any admissible `u`, `dirichletEnergy1D u` splits as the sum of the
energy of `affineInterpolant a b` and the energy of `u - affineInterpolant a b`. -/
theorem dirichletEnergy1D_eq_add_sub_affineInterpolant {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsWeierstrassAdmissible a b u) :
    dirichletEnergy1D u =
      dirichletEnergy1D (affineInterpolant a b) +
        dirichletEnergy1D (fun x ↦ u x - affineInterpolant a b x) := by
  set w : ℝ → ℝ := fun x ↦ u x - affineInterpolant a b x
  have hw_cd : ContDiffOn ℝ 1 w (Icc (-1) 1) :=
    hu.1.sub (isWeierstrassAdmissible_affineInterpolant a b).1
  have hu_eq : u = fun x ↦ affineInterpolant a b x + 1 * w x := by ext x; simp [w]
  have hcross : (∫ x in (-1 : ℝ)..1, deriv (affineInterpolant a b) x * deriv w x) = 0 := by
    have heq : (∫ x in (-1 : ℝ)..1, deriv (affineInterpolant a b) x * deriv w x) =
        ∫ x in (-1 : ℝ)..1, ((b - a) / 2) * derivWithin w (Icc (-1) 1) x :=
      integral_congr_Ioo fun x hx ↦ by
        rw [(hasDerivAt_affineInterpolant a b x).deriv, deriv_eq_derivWithin_Ioo hx]
    have hftc0 : (∫ x in (-1 : ℝ)..1, derivWithin w (Icc (-1) 1) x) = 0 := by
      simpa [w, hu.2.1, hu.2.2] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (by norm_num) hw_cd.continuousOn (fun x hx ↦ hasDerivAt_of_contDiffOn_one hw_cd hx)
        ((continuousOn_derivWithin_Icc hw_cd).intervalIntegrable_of_Icc (by norm_num))
    rw [heq, intervalIntegral.integral_const_mul, hftc0, mul_zero]
  conv_lhs => rw [hu_eq]
  rw [dirichletEnergy1D_add_smul (isWeierstrassAdmissible_affineInterpolant a b).1 hw_cd 1, hcross]
  ring

/-- Global minimization of the 1D Dirichlet energy: `affineInterpolant a b` minimizes
`dirichletEnergy1D` over all admissible `C¹([-1, 1])` functions. -/
theorem dirichletEnergy1D_affineInterpolant_le {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsWeierstrassAdmissible a b u) :
    dirichletEnergy1D (affineInterpolant a b) ≤ dirichletEnergy1D u := by
  rw [dirichletEnergy1D_eq_add_sub_affineInterpolant hu]
  linarith [dirichletEnergy1D_nonneg (fun x ↦ u x - affineInterpolant a b x)]

/-- `affineInterpolant a b` is a global minimizer of `dirichletEnergy1D` on the admissible class. -/
theorem isMinOn_dirichletEnergy1D_affineInterpolant (a b : ℝ) :
    IsMinOn dirichletEnergy1D {v | IsWeierstrassAdmissible a b v} (affineInterpolant a b) :=
  fun _ hv ↦ dirichletEnergy1D_affineInterpolant_le hv

/-- Uniqueness of the 1D Dirichlet minimizer: an admissible function `u` achieves the minimum
Dirichlet energy if and only if `u` agrees with `affineInterpolant a b` on `[-1, 1]`. -/
theorem dirichletEnergy1D_eq_affineInterpolant_iff {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsWeierstrassAdmissible a b u) :
    dirichletEnergy1D u = dirichletEnergy1D (affineInterpolant a b) ↔
      EqOn u (affineInterpolant a b) (Icc (-1) 1) := by
  constructor
  · intro heq
    set w : ℝ → ℝ := fun x ↦ u x - affineInterpolant a b x
    have hw_cd : ContDiffOn ℝ 1 w (Icc (-1) 1) :=
      hu.1.sub (isWeierstrassAdmissible_affineInterpolant a b).1
    have hw_energy : dirichletEnergy1D w = 0 := by
      linarith [dirichletEnergy1D_eq_add_sub_affineInterpolant hu]
    have hdw_zero : ∀ x ∈ Ioo (-1 : ℝ) 1, derivWithin w (Icc (-1) 1) x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < dirichletEnergy1D w := by
        rw [dirichletEnergy1D_eq_derivWithin w]
        exact intervalIntegral.integral_pos (by norm_num)
          ((continuousOn_derivWithin_Icc hw_cd).pow 2) (fun _ _ ↦ sq_nonneg _)
          ⟨x, Ioo_subset_Icc_self hx, sq_pos_of_ne_zero hne⟩
      linarith
    intro x hx
    have hwx : u x - affineInterpolant a b x = 0 :=
      (eq_of_derivWithin_eq_zero_on_Ioo hw_cd hdw_zero hx ⟨le_rfl, by norm_num⟩).trans
        (by simp [w, hu.2.1])
    linarith
  · intro heq
    rw [dirichletEnergy1D_eq_derivWithin u,
      dirichletEnergy1D_eq_derivWithin (affineInterpolant a b)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [derivWithin_congr heq (heq hx)]

/-- First variation of the 1D Dirichlet energy at `u ∈ C¹([-1, 1])` in direction
`v ∈ C¹([-1, 1])`. -/
theorem hasDerivAt_dirichletEnergy1D {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (-1) 1)) (hv : ContDiffOn ℝ 1 v (Icc (-1) 1)) :
    HasDerivAt (fun ε ↦ dirichletEnergy1D (fun x ↦ u x + ε * v x))
      (2 * ∫ x in (-1 : ℝ)..1, deriv u x * deriv v x) 0 := by
  set B : ℝ := 2 * ∫ x in (-1 : ℝ)..1, deriv u x * deriv v x
  have hfun : (fun ε ↦ dirichletEnergy1D (fun x ↦ u x + ε * v x)) =
      fun ε ↦ dirichletEnergy1D u + B * ε + dirichletEnergy1D v * (ε * ε) := by
    ext ε; rw [dirichletEnergy1D_add_smul hu hv ε, sq]
  rw [hfun]
  have h12 : HasDerivAt
      (fun ε : ℝ ↦ dirichletEnergy1D u + B * ε + dirichletEnergy1D v * (ε * ε))
      (B * 1 + dirichletEnergy1D v * (1 * 0 + 0 * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul B).const_add (dirichletEnergy1D u)).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (dirichletEnergy1D v))
  have hval : B * 1 + dirichletEnergy1D v * (1 * 0 + 0 * 1) = B := by ring
  rwa [hval] at h12

/-- Integration-by-parts Euler–Lagrange identity on `[-1, 1]`: for `u ∈ C²([-1, 1])` and
`v ∈ C¹([-1, 1])` vanishing at `-1` and `1`,
`∫ x in (-1)..1, u'(x) v'(x) = - ∫ x in (-1)..1, u''(x) v(x)`. -/
theorem integral_deriv_mul_deriv_eq_neg_integral_deriv_deriv_mul {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc (-1) 1)) (hv : ContDiffOn ℝ 1 v (Icc (-1) 1))
    (hv_neg : v (-1) = 0) (hv_pos : v 1 = 0) :
    (∫ x in (-1 : ℝ)..1, deriv u x * deriv v x) =
      - ∫ x in (-1 : ℝ)..1, deriv (deriv u) x * v x := by
  set du : ℝ → ℝ := derivWithin u (Icc (-1) 1)
  have hdu_cd : ContDiffOn ℝ 1 du (Icc (-1) 1) :=
    hu.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
  have hint_ddu : IntervalIntegrable
      (fun x ↦ derivWithin du (Icc (-1) 1) x * v x) volume (-1) 1 :=
    ((continuousOn_derivWithin_Icc hdu_cd).mul hv.continuousOn).intervalIntegrable_of_Icc
      (by norm_num)
  have hint_du : IntervalIntegrable
      (fun x ↦ du x * derivWithin v (Icc (-1) 1) x) volume (-1) 1 :=
    (hdu_cd.continuousOn.mul (continuousOn_derivWithin_Icc hv)).intervalIntegrable_of_Icc
      (by norm_num)
  have hftc : (∫ x in (-1 : ℝ)..1,
      (derivWithin du (Icc (-1) 1) x * v x + du x * derivWithin v (Icc (-1) 1) x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (hdu_cd.continuousOn.mul hv.continuousOn)
      (fun x hx ↦ (hasDerivAt_of_contDiffOn_one hdu_cd hx).mul (hasDerivAt_of_contDiffOn_one hv hx))
      (hint_ddu.add hint_du)]
    dsimp only [Pi.mul_apply]; rw [hv_pos, hv_neg]; ring
  rw [intervalIntegral.integral_add hint_ddu hint_du] at hftc
  have hlhs := integral_congr_Ioo fun x hx ↦ show deriv u x * deriv v x =
      du x * derivWithin v (Icc (-1) 1) x by
    rw [deriv_eq_derivWithin_Ioo hx, deriv_eq_derivWithin_Ioo hx]
  have hrhs := integral_congr_Ioo fun x hx ↦ show deriv (deriv u) x * v x =
      derivWithin du (Icc (-1) 1) x * v x by
    have hev : deriv u =ᶠ[𝓝 x] du := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht; exact deriv_eq_derivWithin_Ioo ht
    rw [hev.deriv_eq, deriv_eq_derivWithin_Ioo hx]
  rw [hlhs, hrhs]; linarith

/-- Combined Euler–Lagrange first variation formula for `u ∈ C²([-1, 1])` and `v ∈ C¹([-1, 1])`
with homogeneous boundary values `v (-1) = 0` and `v 1 = 0`. -/
theorem hasDerivAt_dirichletEnergy1D_eq_neg_two_mul_integral_deriv_deriv {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc (-1) 1)) (hv : ContDiffOn ℝ 1 v (Icc (-1) 1))
    (hv_neg : v (-1) = 0) (hv_pos : v 1 = 0) :
    HasDerivAt (fun ε ↦ dirichletEnergy1D (fun x ↦ u x + ε * v x))
      (-2 * ∫ x in (-1 : ℝ)..1, deriv (deriv u) x * v x) 0 := by
  have h := hasDerivAt_dirichletEnergy1D (hu.of_le (by norm_num)) hv
  rw [integral_deriv_mul_deriv_eq_neg_integral_deriv_deriv_mul hu hv hv_neg hv_pos] at h
  simpa [mul_neg, neg_mul] using h

/-! ### Concrete nontrivial positive and negative witnesses -/

/-- Non-vacuity and non-tautology witnesses for `IsWeierstrassAdmissible 0 1` on `ℝ → ℝ`:
`affineInterpolant 0 1` is admissible, whereas the constant zero function is not. -/
theorem exists_weierstrassAdmissible_witnesses :
    (∃ u, IsWeierstrassAdmissible 0 1 u) ∧ (∃ u, ¬ IsWeierstrassAdmissible 0 1 u) := by
  refine ⟨⟨affineInterpolant 0 1, isWeierstrassAdmissible_affineInterpolant 0 1⟩,
    ⟨fun _ ↦ 0, ?_⟩⟩
  rintro ⟨_, _, h1⟩; norm_num at h1

/-- Concrete Weierstrass counterexample witness at `a = 0, b = 1`: the infimum of
`weierstrassEnergy` is `0`, no `C¹` minimizer exists, while the unweighted 1D Dirichlet energy
attains its unique minimum `1 / 2` at `affineInterpolant 0 1`. -/
theorem weierstrass_counterexample_unit_step :
    sInf (weierstrassEnergy '' {u | IsWeierstrassAdmissible 0 1 u}) = 0 ∧
      (¬ ∃ u, IsWeierstrassAdmissible 0 1 u ∧
        IsMinOn weierstrassEnergy {v | IsWeierstrassAdmissible 0 1 v} u) ∧
      dirichletEnergy1D (affineInterpolant 0 1) = 1 / 2 ∧
      IsMinOn dirichletEnergy1D {v | IsWeierstrassAdmissible 0 1 v} (affineInterpolant 0 1) := by
  refine ⟨sInf_weierstrassEnergy_eq_zero 0 1,
    not_exists_isMinOn_weierstrassEnergy zero_ne_one, ?_,
    isMinOn_dirichletEnergy1D_affineInterpolant 0 1⟩
  simp

/-- Concrete sharpness witness at `a = 1, b = 1`: when the boundary values match, the constant
function `1` is an admissible global minimizer of `weierstrassEnergy` with energy `0`. -/
theorem weierstrass_sharpness_const_one :
    IsWeierstrassAdmissible 1 1 (fun _ ↦ 1) ∧
      IsMinOn weierstrassEnergy {v | IsWeierstrassAdmissible 1 1 v} (fun _ ↦ 1) ∧
      weierstrassEnergy (fun _ ↦ 1) = 0 :=
  ⟨(isMinOn_weierstrassEnergy_const 1).1, (isMinOn_weierstrassEnergy_const 1).2,
    weierstrassEnergy_const 1⟩

end Variational
