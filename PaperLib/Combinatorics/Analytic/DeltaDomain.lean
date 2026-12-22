module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Flajolet–Odlyzko $\Delta$-Domains and Polar-Contour Cauchy Integrals

This module develops Flajolet–Odlyzko $\Delta$-domain geometry, star-convexity, and
piecewise-affine polar-contour deformation of Cauchy's coefficient integral:

1. **$\Delta$-domains (`deltaDomain`, `rescaledDeltaDomain`)**: half-plane / cosine-norm
   characterization (`mem_deltaDomain_iff_re_lt_cos_mul_norm`), openness (`isOpen_deltaDomain`,
   `isOpen_rescaledDeltaDomain`), slit-plane containment
   (`one_sub_mem_slitPlane_of_mem_deltaDomain`,
   `one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain`),
   punctured-disc inclusion (`closedBall_sdiff_one_subset_deltaDomain`, `ball_subset_deltaDomain`),
   star-convexity about `0` (`starConvex_deltaDomain`), and positive/negative witnesses.
2. **Polar-contour Cauchy integral (`deltaDomain_iteratedDeriv_div_factorial_eq_polar_integral`)**:
   expresses `iteratedDeriv n E 0 / n.factorial` as a piecewise-affine polar contour integral
   inside `deltaDomain φ R`.

## Main declarations

- `Combinatorics.Analytic.deltaDomain`, `Combinatorics.Analytic.deltaDomain_def`,
  `Combinatorics.Analytic.mem_deltaDomain_iff`, `Combinatorics.Analytic.rescaledDeltaDomain`,
  `Combinatorics.Analytic.rescaledDeltaDomain_def`,
  `Combinatorics.Analytic.mem_rescaledDeltaDomain_iff`,
  `Combinatorics.Analytic.rescaledDeltaDomain_one`,
  `Combinatorics.Analytic.deltaDomain_mono`, `Combinatorics.Analytic.rescaledDeltaDomain_mono`,
  `Combinatorics.Analytic.mem_deltaDomain_iff_re_lt_cos_mul_norm`,
  `Combinatorics.Analytic.isOpen_deltaDomain`, `Combinatorics.Analytic.isOpen_rescaledDeltaDomain`,
  `Combinatorics.Analytic.one_sub_mem_slitPlane_of_mem_deltaDomain`,
  `Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain`,
  `Combinatorics.Analytic.closedBall_sdiff_one_subset_deltaDomain`,
  `Combinatorics.Analytic.ball_subset_deltaDomain`, `Combinatorics.Analytic.starConvex_deltaDomain`,
  `Combinatorics.Analytic.zero_mem_deltaDomain`, `Combinatorics.Analytic.one_notMem_deltaDomain`,
  `Combinatorics.Analytic.deltaDomain_witnesses`,
  `Combinatorics.Analytic.rescaledDeltaDomain_witnesses`,
  `Combinatorics.Analytic.deltaDomain_iteratedDeriv_div_factorial_eq_polar_integral`.
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Topology Asymptotics

namespace Combinatorics.Analytic

/-! ### Flajolet–Odlyzko $\Delta$-Domains and Star-Convexity -/

/-- The unit Flajolet–Odlyzko $\Delta$-domain of half-angle `φ` and outer radius `R`:
`{z : ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}`. -/
@[expose]
def deltaDomain (φ R : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}

/-- Unfolding formula for `Combinatorics.Analytic.deltaDomain`. -/
theorem deltaDomain_def (φ R : ℝ) :
    deltaDomain φ R = {z : ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|} :=
  rfl

/-- Membership characterization of `Combinatorics.Analytic.deltaDomain`. -/
@[simp, grind =]
theorem mem_deltaDomain_iff {φ R : ℝ} {z : ℂ} :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)| :=
  Iff.rfl

/-- The rescaled Flajolet–Odlyzko $\Delta$-domain at `ρ`: `{z : ℂ | z / ρ ∈ deltaDomain φ R}`. -/
@[expose]
def rescaledDeltaDomain (ρ : ℂ) (φ R : ℝ) : Set ℂ :=
  {z : ℂ | z / ρ ∈ deltaDomain φ R}

/-- Unfolding formula for `Combinatorics.Analytic.rescaledDeltaDomain`. -/
theorem rescaledDeltaDomain_def (ρ : ℂ) (φ R : ℝ) :
    rescaledDeltaDomain ρ φ R = {z : ℂ | z / ρ ∈ deltaDomain φ R} :=
  rfl

/-- Membership characterization of `Combinatorics.Analytic.rescaledDeltaDomain`. -/
@[simp, grind =]
theorem mem_rescaledDeltaDomain_iff {ρ : ℂ} {φ R : ℝ} {z : ℂ} :
    z ∈ rescaledDeltaDomain ρ φ R ↔ z / ρ ∈ deltaDomain φ R :=
  Iff.rfl

/-- At `ρ = 1`, the rescaled $\Delta$-domain coincides with the unit $\Delta$-domain. -/
@[simp]
theorem rescaledDeltaDomain_one (φ R : ℝ) :
    rescaledDeltaDomain (1 : ℂ) φ R = deltaDomain φ R := by
  ext z; simp

/-- Monotonicity of `deltaDomain φ R` (shrinking in `φ`, growing in `R`). -/
theorem deltaDomain_mono {φ₁ φ₂ R₁ R₂ : ℝ} (hφ : φ₁ ≤ φ₂) (hR : R₂ ≤ R₁) :
    deltaDomain φ₂ R₂ ⊆ deltaDomain φ₁ R₁ := fun _ hz ↦
  ⟨hz.1.trans_le hR, hz.2.1, hφ.trans_lt hz.2.2⟩

/-- Monotonicity of `rescaledDeltaDomain ρ φ R` (shrinking in `φ`, growing in `R`). -/
theorem rescaledDeltaDomain_mono {ρ : ℂ} {φ₁ φ₂ R₁ R₂ : ℝ} (hφ : φ₁ ≤ φ₂) (hR : R₂ ≤ R₁) :
    rescaledDeltaDomain ρ φ₂ R₂ ⊆ rescaledDeltaDomain ρ φ₁ R₁ := fun _ hz ↦
  deltaDomain_mono hφ hR hz

/-- For `0 ≤ φ < π`, membership in `deltaDomain φ R` holds if and only if `‖z‖ < R` and
`(z - 1).re < Real.cos φ * ‖z - 1‖`. -/
theorem mem_deltaDomain_iff_re_lt_cos_mul_norm {φ R : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ < Real.pi)
    {z : ℂ} :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ (z - 1).re < Real.cos φ * ‖z - 1‖ := by
  by_cases hz1 : z = 1
  · subst hz1; simp
  have hnorm : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have harg_mem : |Complex.arg (z - 1)| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
  have hφ_mem : φ ∈ Set.Icc 0 Real.pi := ⟨hφ0, hφπ.le⟩
  rw [mem_deltaDomain_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [hz1, ne_eq, not_false_eq_true, true_and]
  rw [← Real.strictAntiOn_cos.lt_iff_gt harg_mem hφ_mem, Real.cos_abs,
    ← Complex.norm_mul_cos_arg (z - 1), mul_comm ‖z - 1‖, mul_lt_mul_iff_left₀ hnorm]

/-- For `0 ≤ φ < π`, `deltaDomain φ R` is open in `ℂ`. -/
theorem isOpen_deltaDomain {φ R : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ < Real.pi) :
    IsOpen (deltaDomain φ R) := by
  have heq : deltaDomain φ R =
      {z : ℂ | ‖z‖ < R} ∩ {z : ℂ | (z - 1).re < Real.cos φ * ‖z - 1‖} := by
    ext z; exact mem_deltaDomain_iff_re_lt_cos_mul_norm hφ0 hφπ
  rw [heq]
  refine IsOpen.inter (isOpen_lt continuous_norm continuous_const) ?_
  exact isOpen_lt (Complex.continuous_re.comp (continuous_id.sub continuous_const))
    (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))

/-- For `0 ≤ φ < π`, `rescaledDeltaDomain ρ φ R` is open in `ℂ`. -/
theorem isOpen_rescaledDeltaDomain {ρ : ℂ} {φ R : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ < Real.pi) :
    IsOpen (rescaledDeltaDomain ρ φ R) :=
  (isOpen_deltaDomain hφ0 hφπ).preimage (continuous_id.div_const ρ)

/-- For `0 ≤ φ`, every point `z ∈ deltaDomain φ R` satisfies `1 - z ∈ Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain {φ R : ℝ} {z : ℂ}
    (hφ0 : 0 ≤ φ) (hz : z ∈ deltaDomain φ R) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2.1
  have hre : 0 ≤ (z - 1).re := by
    simpa [Complex.sub_re, Complex.one_re] using neg_nonneg.mpr hnot.1
  have him : (z - 1).im = 0 := by
    simp only [Complex.sub_im, Complex.one_im] at hnot ⊢
    linarith [hnot.2]
  have harg : Complex.arg (z - 1) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩
  have hlt := hφ0.trans_lt hz.2.2
  rw [harg, abs_zero] at hlt
  exact lt_irrefl 0 hlt

/-- For `0 ≤ φ`, every point `z ∈ rescaledDeltaDomain ρ φ R` satisfies
`1 - z / ρ ∈ Complex.slitPlane`. -/
theorem one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain {ρ : ℂ} {φ R : ℝ} {z : ℂ}
    (hφ0 : 0 ≤ φ) (hz : z ∈ rescaledDeltaDomain ρ φ R) :
    1 - z / ρ ∈ Complex.slitPlane :=
  one_sub_mem_slitPlane_of_mem_deltaDomain hφ0 hz

/-- Whenever `φ < π / 2` and `1 < R`, the punctured closed unit disc `closedBall 0 1 \ {1}` is
contained in `deltaDomain φ R`. -/
theorem closedBall_sdiff_one_subset_deltaDomain {φ R : ℝ}
    (hφ : φ < Real.pi / 2) (hR : 1 < R) :
    Metric.closedBall (0 : ℂ) 1 \ {1} ⊆ deltaDomain φ R := by
  intro z hz
  have hnorm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
  have hz1 : z ≠ 1 := hz.2
  refine ⟨hnorm.trans_lt hR, hz1, ?_⟩
  have hz_re : z.re < 1 := by
    rcases lt_or_ge z.re 1 with hlt | hge
    · exact hlt
    · exfalso
      have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [norm_nonneg z]
      have him0 : z.im = 0 := by nlinarith
      have hre1 : z.re = 1 := by nlinarith
      exact hz1 (Complex.ext hre1 him0)
  have harg_gt : Real.pi / 2 < |Complex.arg (z - 1)| := by
    by_contra hle
    push Not at hle
    have hre0 : 0 ≤ (z - 1).re := Complex.abs_arg_le_pi_div_two_iff.mp hle
    simp only [Complex.sub_re, Complex.one_re] at hre0
    linarith
  exact hφ.trans harg_gt

/-- Whenever `φ < π / 2` and `1 ≤ R`, the open unit disc `ball 0 1` is contained in
`deltaDomain φ R`. -/
theorem ball_subset_deltaDomain {φ R : ℝ}
    (hφ : φ < Real.pi / 2) (hR : 1 ≤ R) :
    Metric.ball (0 : ℂ) 1 ⊆ deltaDomain φ R := by
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz1 : z ≠ 1 := by
    intro h; subst h; simp at hnorm
  refine ⟨hnorm.trans_le hR, hz1, ?_⟩
  have hz_re : z.re < 1 := (Complex.re_le_norm z).trans_lt hnorm
  have harg_gt : Real.pi / 2 < |Complex.arg (z - 1)| := by
    by_contra hle
    push Not at hle
    have hre0 : 0 ≤ (z - 1).re := Complex.abs_arg_le_pi_div_two_iff.mp hle
    simp only [Complex.sub_re, Complex.one_re] at hre0
    linarith
  exact hφ.trans harg_gt

/-- `0` lies in `deltaDomain φ R` whenever `φ < π` and `0 < R`. -/
theorem zero_mem_deltaDomain {φ R : ℝ} (hφπ : φ < Real.pi) (hR : 0 < R) :
    (0 : ℂ) ∈ deltaDomain φ R := by
  refine ⟨by simpa using hR, zero_ne_one, ?_⟩
  simpa [Complex.arg_neg_one, abs_of_pos Real.pi_pos] using hφπ

/-- `1` never lies in `deltaDomain φ R`. -/
theorem one_notMem_deltaDomain (φ R : ℝ) : (1 : ℂ) ∉ deltaDomain φ R := by
  simp

/-- Whenever `0 < φ ≤ π / 2` and `0 < R`, `deltaDomain φ R` is star-convex with respect to `0`. -/
theorem starConvex_deltaDomain {φ R : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ ≤ Real.pi / 2) (hR : 0 < R) :
    StarConvex ℝ (0 : ℂ) (deltaDomain φ R) := by
  have hφπ' : φ < Real.pi := hφπ.trans_lt (half_lt_self Real.pi_pos)
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφπ⟩
  intro w hw a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  rw [smul_zero, zero_add, Complex.real_smul]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa using zero_mem_deltaDomain hφπ' hR
  rcases eq_or_lt_of_le hb1 with rfl | hb_lt
  · simpa using hw
  rw [mem_deltaDomain_iff_re_lt_cos_mul_norm hφ0.le hφπ'] at hw ⊢
  refine ⟨?_, ?_⟩
  · calc ‖(b : ℂ) * w‖ = b * ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hb_lt.le (norm_nonneg w)
      _ < R := by simpa using hw.1
  set z : ℂ := (b : ℂ) * w
  rcases lt_or_ge (z - 1).re 0 with hz_neg | hz_nn
  · exact hz_neg.trans_le (mul_nonneg hcos_nn (norm_nonneg _))
  have ha12 : (z - 1).re < b * (w - 1).re := by
    have : (z - 1).re = -(1 - b) + b * (w - 1).re := by
      simp [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    linarith
  have hw_re_pos : 0 < (w - 1).re := by
    have : 0 < b * (w - 1).re := hz_nn.trans_lt ha12
    exact (mul_pos_iff_of_pos_left hb_pos).mp this
  have hcos_pos : 0 < Real.cos φ := by
    have : 0 < Real.cos φ * ‖w - 1‖ := hw_re_pos.trans hw.2
    exact pos_of_mul_pos_left this (norm_nonneg _)
  have him_ne : (w - 1).im ≠ 0 := by
    intro him0
    have hnorm_eq : ‖w - 1‖ = (w - 1).re := by
      rw [Complex.norm_def, Complex.normSq_apply, him0, mul_zero, add_zero,
        ← sq, Real.sqrt_sq hw_re_pos.le]
    have hlt := hw.2
    rw [hnorm_eq] at hlt
    have hcos_le : Real.cos φ * (w - 1).re ≤ 1 * (w - 1).re :=
      mul_le_mul_of_nonneg_right (Real.cos_le_one φ) hw_re_pos.le
    linarith
  have hz_im : (z - 1).im = b * (w - 1).im := by
    simp [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hz_norm_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : (z - 1).im = 0 := by rw [h0]; simp
    rw [hz_im] at this
    exact him_ne ((mul_eq_zero.mp this).resolve_left hb_pos.ne')
  have hw_norm_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : (w - 1).im = 0 := by rw [h0]; simp
    exact him_ne this
  have hsq_le : ((z - 1).re * (b * ‖w - 1‖)) ^ 2 ≤ ((b * (w - 1).re) * ‖z - 1‖) ^ 2 := by
    have hz_sq : ‖z - 1‖ ^ 2 = (z - 1).re ^ 2 + (b * (w - 1).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz_im, ← sq, ← sq]
    have hw_sq : b ^ 2 * ‖w - 1‖ ^ 2 = (b * (w - 1).re) ^ 2 + (b * (w - 1).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]; ring
    rw [mul_pow, mul_pow, mul_pow, hz_sq, hw_sq]
    have hdiff : (b * (w - 1).re) ^ 2 - (z - 1).re ^ 2 ≥ 0 := by nlinarith
    nlinarith [sq_nonneg (b * (w - 1).im)]
  have hmul_le : (z - 1).re * (b * ‖w - 1‖) ≤ (b * (w - 1).re) * ‖z - 1‖ := by
    have h1 : 0 ≤ (z - 1).re * (b * ‖w - 1‖) := by positivity
    have h2 : 0 ≤ (b * (w - 1).re) * ‖z - 1‖ := by positivity
    nlinarith [sq_nonneg ((b * (w - 1).re) * ‖z - 1‖ - (z - 1).re * (b * ‖w - 1‖))]
  have hstrict : (z - 1).re * (b * ‖w - 1‖) < (Real.cos φ * ‖z - 1‖) * (b * ‖w - 1‖) := by
    calc (z - 1).re * (b * ‖w - 1‖)
        ≤ (b * (w - 1).re) * ‖z - 1‖ := hmul_le
      _ < (b * (Real.cos φ * ‖w - 1‖)) * ‖z - 1‖ := by
          gcongr; exact hw.2
      _ = (Real.cos φ * ‖z - 1‖) * (b * ‖w - 1‖) := by ring
  exact lt_of_mul_lt_mul_right hstrict (by positivity)

/-- Concrete positive and negative membership witnesses for `deltaDomain`, including a point
outside the closed unit disc (`1 + I / 2`), the excluded singularity `1`, a ray point `3 / 2`,
and an outer-radius boundary point `-2`. -/
theorem deltaDomain_witnesses :
    (1 + Complex.I / 2 : ℂ) ∈ deltaDomain (Real.pi / 4) 2 ∧
      (3 / 2 : ℂ) ∉ deltaDomain (Real.pi / 4) 2 ∧
      (-2 : ℂ) ∉ deltaDomain (Real.pi / 4) 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hsq : ‖(1 + Complex.I / 2 : ℂ)‖ ^ 2 < 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (1 + Complex.I / 2 : ℂ)]
  · intro h
    have him := congrArg Complex.im h
    norm_num at him
  · have harg : Complex.arg ((1 + Complex.I / 2 : ℂ) - 1) = Real.pi / 2 := by
      rw [add_sub_cancel_left]
      exact Complex.arg_eq_pi_div_two_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [harg, abs_of_pos Real.pi_div_two_pos]
    linarith [Real.pi_pos]
  · intro h
    have harg : Complex.arg ((3 / 2 : ℂ) - 1) = 0 := by
      have : (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.arg_ofReal_of_nonneg (by norm_num)]
    have hlt := h.2.2
    rw [harg, abs_zero] at hlt
    linarith [Real.pi_pos]
  · intro h
    have hnorm := h.1
    norm_num at hnorm

/-- Concrete positive and negative membership witnesses for `rescaledDeltaDomain`. -/
theorem rescaledDeltaDomain_witnesses :
    (2 + Complex.I : ℂ) ∈ rescaledDeltaDomain 2 (Real.pi / 4) 2 ∧
      (3 : ℂ) ∉ rescaledDeltaDomain 2 (Real.pi / 4) 2 := by
  refine ⟨?_, ?_⟩
  · rw [mem_rescaledDeltaDomain_iff]
    have hdiv : (2 + Complex.I : ℂ) / 2 = 1 + Complex.I / 2 := by ring
    rw [hdiv]
    exact deltaDomain_witnesses.1
  · rw [mem_rescaledDeltaDomain_iff]
    have hdiv : (3 : ℂ) / 2 = (3 / 2 : ℂ) := by ring
    rw [hdiv]
    exact deltaDomain_witnesses.2.1

/-! ### Polar-Contour Cauchy Coefficient Integral on $\Delta$-Domains -/

private lemma polar_piece_integral_eq
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (deltaDomain φ R \ {0}))
    (hdF_cont : ContinuousOn (deriv F) (deltaDomain φ R \ {0}))
    {a b c₁ : ℝ} (hab : a ≤ b) (ha_ge : -Real.pi ≤ a) (hb_le : b ≤ Real.pi)
    {r : ℝ → ℝ}
    (hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < r θ ∧ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R)
    (hr_aff : ∀ θ ∈ Set.Icc a b, r θ = r a + c₁ * (θ - a)) :
    (∫ θ in a..b,
      F ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((c₁ : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) -
    (∫ θ in a..b,
      F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (∫ s in (0 : ℝ)..1,
        F ((((1 - s) * (1 / 2 : ℝ) + s * r b : ℝ) : ℂ) * Complex.exp ((b : ℂ) * Complex.I)) *
          (((r b - 1 / 2 : ℝ) : ℂ) * Complex.exp ((b : ℂ) * Complex.I))) -
      (∫ s in (0 : ℝ)..1,
        F ((((1 - s) * (1 / 2 : ℝ) + s * r a : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) *
          (((r a - 1 / 2 : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I))) := by
  have hφπ' : φ < Real.pi := hφπ.trans (half_lt_self Real.pi_pos)
  have hU₀_open : IsOpen (deltaDomain φ R \ {0}) :=
    (isOpen_deltaDomain hφ0.le hφπ').sdiff isClosed_singleton
  have hF_cont : ContinuousOn F (deltaDomain φ R \ {0}) := hF_diff.continuousOn
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ deltaDomain φ R := ball_subset_deltaDomain hφπ hR.le
  let r_aff : ℝ → ℝ := fun θ ↦ r a + c₁ * (θ - a)
  let ρ : ℝ → ℝ → ℝ := fun s θ ↦ (1 - s) * (1 / 2 : ℝ) + s * r_aff θ
  let H : ℝ → ℝ → ℂ := fun s θ ↦ (ρ s θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let Hs : ℝ → ℂ := fun θ ↦ ((r_aff θ - 1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let Hθ : ℝ → ℝ → ℂ := fun s θ ↦
    (((s * c₁ : ℝ) : ℂ) + Complex.I * (ρ s θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)
  let Hsθ : ℝ → ℂ := fun θ ↦
    (((c₁ : ℝ) : ℂ) + Complex.I * ((r_aff θ - 1 / 2 : ℝ) : ℂ)) *
      Complex.exp ((θ : ℂ) * Complex.I)
  let K : ℝ → ℝ → ℂ := fun s θ ↦ deriv F (H s θ) * Hs θ * Hθ s θ + F (H s θ) * Hsθ θ
  have hH_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc a b,
      H s θ ∈ deltaDomain φ R \ {0} := by
    intro s hs θ hθ
    have hθ_pi : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨ha_ge.trans hθ.1, hθ.2.trans hb_le⟩
    have hrθ_pos : 0 < r θ := (hr_mem θ hθ_pi).1
    have hw_mem : (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R :=
      (hr_mem θ hθ_pi).2
    have hρ_eq : ρ s θ = (1 - s) * (1 / 2 : ℝ) + s * r θ := by
      simp only [ρ, r_aff, (hr_aff θ hθ).symm]
    have hρ_pos : 0 < ρ s θ := by
      rw [hρ_eq]
      have h1ms : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · norm_num
      · positivity
    refine ⟨?_, ?_⟩
    · rcases lt_or_ge (ρ s θ) 1 with hlt | hge
      · apply hball_sub
        rw [Metric.mem_ball, dist_zero_right]
        simpa only [H, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] using hlt
      · have hle_r : ρ s θ ≤ r θ := by
          rw [hρ_eq]
          have hr_ge1 : 1 ≤ r θ := by
            by_contra hr_lt1
            push Not at hr_lt1
            have : (1 - s) * (1 / 2 : ℝ) + s * r θ < (1 - s) * 1 + s * 1 := by
              nlinarith [hs.1, hs.2]
            linarith
          nlinarith [hs.1, hs.2]
        let t : ℝ := ρ s θ / r θ
        have hstar := starConvex_deltaDomain hφ0 hφπ.le (zero_lt_one.trans hR) hw_mem
          (sub_nonneg.mpr ((div_le_one hrθ_pos).mpr hle_r)) (by positivity) (sub_add_cancel 1 t)
        rw [smul_zero, zero_add, Complex.real_smul] at hstar
        convert hstar using 1
        simp only [H, t]
        push_cast [hrθ_pos.ne']
        field_simp [hrθ_pos.ne']
    · simp only [Set.mem_singleton_iff, H, mul_eq_zero, Complex.ofReal_eq_zero]
      rintro (h0 | hexp0)
      · linarith
      · exact Complex.exp_ne_zero _ hexp0
  have hK_cont : ContinuousOn K.uncurry (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := by
    have hH_cont : Continuous fun p : ℝ × ℝ ↦ H p.1 p.2 := by dsimp only [H, ρ, r_aff]; fun_prop
    have hHs_cont : Continuous fun p : ℝ × ℝ ↦ Hs p.2 := by dsimp only [Hs, r_aff]; fun_prop
    have hHθ_cont : Continuous fun p : ℝ × ℝ ↦ Hθ p.1 p.2 := by
      dsimp only [Hθ, ρ, r_aff]; fun_prop
    have hHsθ_cont : Continuous fun p : ℝ × ℝ ↦ Hsθ p.2 := by dsimp only [Hsθ, r_aff]; fun_prop
    have hH_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ H p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) (deltaDomain φ R \ {0}) :=
      fun p hp ↦ hH_mem p.1 hp.1 p.2 hp.2
    exact (((hdF_cont.comp hH_cont.continuousOn hH_maps).mul hHs_cont.continuousOn).mul
      hHθ_cont.continuousOn).add
      ((hF_cont.comp hH_cont.continuousOn hH_maps).mul hHsθ_cont.continuousOn)
  have hderiv_s : ∀ θ ∈ Set.Icc a b, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s' : ℝ ↦ F (H s' θ) * Hθ s' θ) (K s θ) s := by
    intro θ hθ s hs
    have hF_at := (hF_diff.differentiableAt (hU₀_open.mem_nhds (hH_mem s hs θ hθ))).hasDerivAt
    have hρ_s : HasDerivAt (fun s' : ℝ ↦ ρ s' θ) (r_aff θ - 1 / 2) s := by
      have h1 : HasDerivAt (fun s' : ℝ ↦ (1 - s') * (1 / 2 : ℝ)) (-(1 / 2)) s := by
        simpa using ((hasDerivAt_id s).const_sub 1).mul_const (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun s' : ℝ ↦ s' * r_aff θ) (r_aff θ) s := by
        simpa using (hasDerivAt_id s).mul_const (r_aff θ)
      convert h1.add h2 using 1; ring
    have hH_s : HasDerivAt (fun s' : ℝ ↦ H s' θ) (Hs θ) s :=
      hρ_s.ofReal_comp.mul_const (Complex.exp ((θ : ℂ) * Complex.I))
    have hHθ_s : HasDerivAt (fun s' : ℝ ↦ Hθ s' θ) (Hsθ θ) s := by
      have h1 : HasDerivAt (fun s' : ℝ ↦ ((s' * c₁ : ℝ) : ℂ)) (c₁ : ℂ) s := by
        simpa using ((hasDerivAt_id s).mul_const c₁).ofReal_comp
      exact (h1.add (hρ_s.ofReal_comp.const_mul Complex.I)).mul_const
        (Complex.exp ((θ : ℂ) * Complex.I))
    have hFH : HasDerivAt (F ∘ fun s' : ℝ ↦ H s' θ) (Hs θ • deriv F (H s θ)) s :=
      hF_at.scomp s hH_s
    refine (hFH.mul hHθ_s).congr_deriv ?_
    dsimp only [K, Function.comp_def]; simp only [smul_eq_mul]; ring
  have hderiv_θ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc a b,
      HasDerivAt (fun θ' : ℝ ↦ F (H s θ') * Hs θ') (K s θ) θ := by
    intro s hs θ hθ
    have hF_at := (hF_diff.differentiableAt (hU₀_open.mem_nhds (hH_mem s hs θ hθ))).hasDerivAt
    have hexp_θ : HasDerivAt (fun θ' : ℝ ↦ Complex.exp ((θ' : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
      have h1 : HasDerivAt (fun θ' : ℝ ↦ (θ' : ℂ) * Complex.I) Complex.I θ := by
        simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
      simpa [mul_comm] using h1.cexp
    have hr_θ : HasDerivAt r_aff c₁ θ := by
      have h1 : HasDerivAt (fun θ' : ℝ ↦ r a + c₁ * (θ' - a)) (c₁ * 1) θ :=
        (((hasDerivAt_id θ).sub_const a).const_mul c₁).const_add (r a)
      simpa [r_aff] using h1
    have hH_θ : HasDerivAt (fun θ' : ℝ ↦ H s θ') (Hθ s θ) θ := by
      have hρ_θ : HasDerivAt (fun θ' : ℝ ↦ ρ s θ') (s * c₁) θ := by
        simpa [ρ] using (hr_θ.const_mul s).const_add ((1 - s) * (1 / 2 : ℝ))
      convert hρ_θ.ofReal_comp.mul hexp_θ using 1; dsimp only [Hθ]; push_cast; ring
    have hHs_θ : HasDerivAt Hs (Hsθ θ) θ := by
      convert ((hr_θ.sub_const (1 / 2 : ℝ)).ofReal_comp).mul hexp_θ using 1
      dsimp only [Hsθ]; ring
    have hFH : HasDerivAt (F ∘ fun θ' : ℝ ↦ H s θ') (Hθ s θ • deriv F (H s θ)) θ :=
      hF_at.scomp θ hH_θ
    refine (hFH.mul hHs_θ).congr_deriv ?_
    dsimp only [K, Function.comp_def]; simp only [smul_eq_mul]; ring
  have hK_int : IntegrableOn K.uncurry (Set.uIoc 0 1 ×ˢ Set.uIoc a b) := by
    refine (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le hab]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (a := 0) (b := 1)
    (c := a) (d := b) hK_int
  have hF_θ_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun θ' ↦ F (H s θ')) (Set.Icc a b) := fun s hs ↦
    hF_cont.comp (by dsimp only [H, ρ, r_aff]; fun_prop) fun θ' hθ' ↦ hH_mem s hs θ' hθ'
  have hF_s_int : ∀ θ ∈ Set.Icc a b,
      ContinuousOn (fun s' ↦ F (H s' θ)) (Set.Icc 0 1) := fun θ hθ ↦
    hF_cont.comp (by dsimp only [H, ρ, r_aff]; fun_prop) fun s' hs' ↦ hH_mem s' hs' θ hθ
  have hlhs : ∫ θ in a..b, ∫ s in (0 : ℝ)..1, K s θ =
      (∫ θ in a..b,
        F ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (((c₁ : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ θ in a..b,
        F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    have hint1 : ∀ θ ∈ Set.Icc a b,
        ∫ s in (0 : ℝ)..1, K s θ = F (H 1 θ) * Hθ 1 θ - F (H 0 θ) * Hθ 0 θ := fun θ hθ ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s' ↦ F (H s' θ) * Hθ s' θ)
        (fun s hs ↦ hderiv_s θ hθ s (by rwa [Set.uIcc_of_le zero_le_one] at hs)) ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hdF_s : ContinuousOn (fun s' ↦ deriv F (H s' θ)) (Set.Icc 0 1) :=
        hdF_cont.comp (by dsimp only [H, ρ, r_aff]; fun_prop) fun s' hs' ↦ hH_mem s' hs' θ hθ
      have hHθ_s : ContinuousOn (fun s' ↦ Hθ s' θ) (Set.Icc 0 1) := by
        dsimp only [Hθ, ρ, r_aff]; fun_prop
      exact ((hdF_s.mul continuousOn_const).mul hHθ_s).add
        ((hF_s_int θ hθ).mul continuousOn_const)
    have hcongr1 : ∫ θ in a..b, ∫ s in (0 : ℝ)..1, K s θ =
        ∫ θ in a..b, (F (H 1 θ) * Hθ 1 θ - F (H 0 θ) * Hθ 0 θ) :=
      intervalIntegral.integral_congr fun θ hθ ↦ hint1 θ (by rwa [Set.uIcc_of_le hab] at hθ)
    have hi1 : IntervalIntegrable (fun θ ↦ F (H 1 θ) * Hθ 1 θ) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact (hF_θ_int 1 (Set.right_mem_Icc.mpr zero_le_one)).mul
        (by dsimp only [Hθ, ρ, r_aff]; fun_prop)
    have hi0 : IntervalIntegrable (fun θ ↦ F (H 0 θ) * Hθ 0 θ) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact (hF_θ_int 0 (Set.left_mem_Icc.mpr zero_le_one)).mul
        (by dsimp only [Hθ, ρ, r_aff]; fun_prop)
    rw [hcongr1, intervalIntegral.integral_sub hi1 hi0]
    congr 1
    · refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hab] at hθ
      dsimp only [H, Hθ, ρ, r_aff]; rw [(hr_aff θ hθ).symm]; simp
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_; simp [H, Hθ, ρ]
  have hrhs : ∫ s in (0 : ℝ)..1, ∫ θ in a..b, K s θ =
      (∫ s in (0 : ℝ)..1,
        F ((((1 - s) * (1 / 2 : ℝ) + s * r b : ℝ) : ℂ) * Complex.exp ((b : ℂ) * Complex.I)) *
          (((r b - 1 / 2 : ℝ) : ℂ) * Complex.exp ((b : ℂ) * Complex.I))) -
      (∫ s in (0 : ℝ)..1,
        F ((((1 - s) * (1 / 2 : ℝ) + s * r a : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) *
          (((r a - 1 / 2 : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I))) := by
    have hint2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫ θ in a..b, K s θ = F (H s b) * Hs b - F (H s a) * Hs a := fun s hs ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ' ↦ F (H s θ') * Hs θ')
        (fun θ hθ ↦ hderiv_θ s hs θ (by rwa [Set.uIcc_of_le hab] at hθ)) ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      have hdF_θ : ContinuousOn (fun θ' ↦ deriv F (H s θ')) (Set.Icc a b) :=
        hdF_cont.comp (by dsimp only [H, ρ, r_aff]; fun_prop) fun θ' hθ' ↦ hH_mem s hs θ' hθ'
      have hHs_c : ContinuousOn Hs (Set.Icc a b) := by dsimp only [Hs, r_aff]; fun_prop
      have hHθ_c : ContinuousOn (fun θ' ↦ Hθ s θ') (Set.Icc a b) := by
        dsimp only [Hθ, ρ, r_aff]; fun_prop
      have hHsθ_c : ContinuousOn Hsθ (Set.Icc a b) := by dsimp only [Hsθ, r_aff]; fun_prop
      exact ((hdF_θ.mul hHs_c).mul hHθ_c).add ((hF_θ_int s hs).mul hHsθ_c)
    have hcongr2 : ∫ s in (0 : ℝ)..1, ∫ θ in a..b, K s θ =
        ∫ s in (0 : ℝ)..1, (F (H s b) * Hs b - F (H s a) * Hs a) :=
      intervalIntegral.integral_congr fun s hs ↦ hint2 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)
    have hib : IntervalIntegrable (fun s ↦ F (H s b) * Hs b) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (hF_s_int b (Set.right_mem_Icc.mpr hab)).mul continuousOn_const
    have hia : IntervalIntegrable (fun s ↦ F (H s a) * Hs a) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (hF_s_int a (Set.left_mem_Icc.mpr hab)).mul continuousOn_const
    rw [hcongr2, intervalIntegral.integral_sub hib hia]
    congr 1 <;> refine intervalIntegral.integral_congr fun s _ ↦ ?_
    · dsimp only [H, Hs, ρ, r_aff]; rw [(hr_aff b (Set.right_mem_Icc.mpr hab)).symm]
    · dsimp only [H, Hs, ρ, r_aff]; rw [(hr_aff a (Set.left_mem_Icc.mpr hab)).symm]
  rw [← hlhs, ← hswap, hrhs]

/-- **Polar-contour Cauchy coefficient integral on $\Delta$-domains.** If `0 < φ < π / 2`, `1 < R`,
`E` is holomorphic on `deltaDomain φ R`, and `r : ℝ → ℝ` is continuous and piecewise-affine along a
monotone partition `ϑ : Fin (m + 1) → ℝ` of `[-π, π]` with `r (-π) = r π` such that
`r θ * exp (θ * I) ∈ deltaDomain φ R` and `0 < r θ` for all `θ ∈ [-π, π]`, then for every `n : ℕ`,
`iteratedDeriv n E 0 / n!` equals `(2πi)⁻¹` times the contour integral of `E(z) / z ^ (n + 1)`
along `θ ↦ r θ * exp (θ * I)`. -/
theorem deltaDomain_iteratedDeriv_div_factorial_eq_polar_integral
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (deltaDomain φ R)) (n : ℕ)
    {m : ℕ} {ϑ : Fin (m + 1) → ℝ} (hϑ_mono : Monotone ϑ)
    (hϑ_start : ϑ 0 = -Real.pi) (hϑ_end : ϑ (Fin.last m) = Real.pi)
    {r : ℝ → ℝ} {slope : Fin m → ℝ}
    (hr_per : r (-Real.pi) = r Real.pi)
    (hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < r θ ∧ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R)
    (hr_aff : ∀ j : Fin m, ∀ θ ∈ Set.Icc (ϑ j.castSucc) (ϑ j.succ),
      r θ = r (ϑ j.castSucc) + slope j * (θ - ϑ j.castSucc)) :
    iteratedDeriv n E 0 / (n.factorial : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∑ j : Fin m,
        ∫ θ in (ϑ j.castSucc)..(ϑ j.succ),
          (E ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          (((slope j : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hφπ' : φ < Real.pi := hφπ.trans (half_lt_self Real.pi_pos)
  let U : Set ℂ := deltaDomain φ R
  have hU_open : IsOpen U := isOpen_deltaDomain hφ0.le hφπ'
  have hU₀_open : IsOpen (U \ {0}) := hU_open.sdiff isClosed_singleton
  let F : ℂ → ℂ := fun z ↦ E z / z ^ (n + 1)
  have hF_diff : DifferentiableOn ℂ F (U \ {0}) :=
    (hE.mono Set.sdiff_subset).div (differentiableOn_pow _) fun z hz ↦
      pow_ne_zero _ (Set.mem_sdiff_singleton.mp hz).2
  have hdF_cont : ContinuousOn (deriv F) (U \ {0}) :=
    (hF_diff.analyticOnNhd hU₀_open).deriv.continuousOn
  have hF_cont : ContinuousOn F (U \ {0}) := hF_diff.continuousOn
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ U := ball_subset_deltaDomain hφπ hR.le
  have hcball_sub : Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) ⊆ U :=
    (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)).trans hball_sub
  have hcauchy : ∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (n + 1)) • E z =
      (2 * Real.pi * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n E 0 :=
    (hE.mono hcball_sub).circleIntegral_one_div_sub_center_pow_smul (by norm_num) n
  have hF_circle :
      (∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (n + 1)) • E z) =
        ∫ θ in (-Real.pi)..Real.pi,
          F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hcongr :
        (∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (n + 1)) • E z) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [circleIntegral]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [circleMap, deriv_circleMap, zero_add, sub_zero, smul_eq_mul, F]
      push_cast; ring
    rw [hcongr]
    have hper : Function.Periodic (fun θ : ℝ ↦
        F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (2 * Real.pi) := by
      intro θ
      have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        simpa [Complex.ofReal_add, Complex.ofReal_mul] using Complex.exp_mul_I_periodic θ
      simp only [hexp]
    have heq := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring] at heq
    exact heq.symm
  let G : ℝ → ℂ := fun θ ↦
    ∫ s in (0 : ℝ)..1,
      F ((((1 - s) * (1 / 2 : ℝ) + s * r θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((r θ - 1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hpiece : ∀ j : Fin m,
      (∫ θ in (ϑ j.castSucc)..(ϑ j.succ),
        F ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (((slope j : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ θ in (ϑ j.castSucc)..(ϑ j.succ),
        F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        G (ϑ j.succ) - G (ϑ j.castSucc) := fun j ↦
    polar_piece_integral_eq hφ0 hφπ hR hF_diff hdF_cont (hϑ_mono (Fin.castSucc_le_succ j))
      (hϑ_start ▸ hϑ_mono (Fin.zero_le _)) (hϑ_end ▸ hϑ_mono (Fin.le_last _))
      hr_mem (hr_aff j)
  have hsum_eq :
      (∑ j : Fin m,
        ∫ θ in (ϑ j.castSucc)..(ϑ j.succ),
          F ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((slope j : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ θ in (-Real.pi)..Real.pi,
        F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
    have hcirc_int : ∀ k : Fin m, IntervalIntegrable (fun θ ↦
        F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume (ϑ k.castSucc) (ϑ k.succ) := fun k ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      have hmap : ContinuousOn (fun θ' : ℝ ↦ (1 / 2 : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))
          (Set.uIcc (ϑ k.castSucc) (ϑ k.succ)) := by fun_prop
      have hF0 : ContinuousOn (fun θ' : ℝ ↦
          F ((1 / 2 : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)))
          (Set.uIcc (ϑ k.castSucc) (ϑ k.succ)) :=
        hF_cont.comp hmap fun θ' _ ↦ ⟨hball_sub (by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I]
          norm_num),
          mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)⟩
      exact hF0.mul (by fun_prop)
    let fϑ : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then ϑ ⟨k, hk⟩ else Real.pi
    have hf0 : fϑ 0 = -Real.pi := by simp [fϑ, hϑ_start]
    have hfm : fϑ m = Real.pi := by
      simp only [fϑ, Nat.lt_succ_self, ↓reduceDIte]
      exact hϑ_end
    have hcirc_sum : ∑ j : Fin m,
        ∫ θ in (ϑ j.castSucc)..(ϑ j.succ),
          F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ∫ θ in (-Real.pi)..Real.pi,
          F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      have hcongr : ∑ j : Fin m,
          ∫ θ in (ϑ j.castSucc)..(ϑ j.succ),
            F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          ∑ k ∈ Finset.range m,
          ∫ θ in (fϑ k)..(fϑ (k + 1)),
            F ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (Complex.I * (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [fϑ, Fin.castSucc, Fin.succ]
        rfl
      rw [hcongr, ← hf0, ← hfm]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ by
        simp only [fϑ, show k < m + 1 by omega, show k + 1 < m + 1 by omega, ↓reduceDIte]
        exact hcirc_int ⟨k, hk⟩
    rw [← hcirc_sum, ← Finset.sum_sub_distrib]
    simp_rw [hpiece]
    have htele : ∑ j : Fin m, (G (ϑ j.succ) - G (ϑ j.castSucc)) =
        G (ϑ (Fin.last m)) - G (ϑ 0) := by
      have hcongr : ∑ j : Fin m, (G (ϑ j.succ) - G (ϑ j.castSucc)) =
          ∑ k ∈ Finset.range m, (G (fϑ (k + 1)) - G (fϑ k)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [fϑ, Fin.castSucc, Fin.succ]
        rfl
      rw [hcongr, Finset.sum_range_sub (fun k ↦ G (fϑ k)) m, hf0, hfm, hϑ_start, hϑ_end]
    rw [htele, hϑ_start, hϑ_end]
    have hG_eq : G Real.pi = G (-Real.pi) := by
      dsimp only [G]
      have hexp_eq : Complex.exp ((Real.pi : ℂ) * Complex.I) =
          Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) := by
        simp [Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I]
      simp only [hr_per, hexp_eq]
    exact sub_eq_zero.mpr hG_eq
  have hsum_val :
      ∑ j : Fin m,
        ∫ θ in (ϑ j.castSucc)..(ϑ j.succ),
          F ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((slope j : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (2 * Real.pi * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n E 0 := by
    rw [sub_eq_zero.mp hsum_eq, ← hF_circle, hcauchy]
  rw [hsum_val, smul_eq_mul]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp

end Combinatorics.Analytic
