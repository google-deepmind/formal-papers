/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Analytic Space of Bounded Mean Oscillation $\mathrm{BMOA}(\mathbb{D})$

Canonical Banach space `Complex.DiskBMOASpace` ($\mathrm{BMOA}(\mathbb{D})$) on
`Metric.ball (0 : ℂ) 1` with Möbius-invariant norm
`‖f‖ = ‖f 0‖ + ⨆ a : ball 0 1, hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a)`.

## Main declarations

- `Complex.mobiusInvolution`: involutive disk automorphism `(a - z) / (1 - star a * z)`.
- `Complex.hardyTwoNorm`: radial $H^2(\mathbb{D})$ norm, Parseval identity
  (`Complex.hardyTwoNorm_eq_sqrt_tsum_taylor`), and `TauCeti.HardySpace` bridge.
- `Complex.SatisfiesBMOABound`, `Complex.DiskBMOASpace`, `Complex.DiskBMOASpace.bmoaSeminorm`:
  canonical Banach space (`NormedAddCommGroup`, `NormedSpace ℂ`, `NormedSpace ℝ`, `CompleteSpace`,
  `Nontrivial`), normalized to vanish outside `Metric.ball (0 : ℂ) 1`.
- `Complex.DiskBMOASpace.hardyTwoNorm_le_norm`,
  `Complex.DiskBMOASpace.one_sub_norm_sq_mul_norm_deriv_le`,
  `Complex.DiskBMOASpace.norm_apply_le_log`, `Complex.DiskBMOASpace.ofBounded`,
  `Complex.DiskBMOASpace.monomial`, `Complex.DiskBMOASpace.evalCLM`,
  `Complex.DiskBMOASpace.taylorCoeffCLM`, `Complex.DiskBMOASpace.conjInvolution`,
  `Complex.DiskBMOASpace.negLogOneSub`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### 1. Involutive Möbius Automorphisms of the Unit Disk -/

section MobiusInvolution
/-- The Möbius automorphism $\varphi_a(z) = (a - z) / (1 - \bar{a} z)$ of `ball 0 1`. -/
def mobiusInvolution (a z : ℂ) : ℂ := (a - z) / (1 - star a * z)
/-- Definitional unfolding of `mobiusInvolution`. -/
theorem mobiusInvolution_def (a z : ℂ) : mobiusInvolution a z = (a - z) / (1 - star a * z) := rfl
@[simp, grind =] theorem mobiusInvolution_zero_left (z : ℂ) : mobiusInvolution 0 z = -z := by
  simp [mobiusInvolution_def]
@[simp, grind =] theorem mobiusInvolution_zero_right (a : ℂ) : mobiusInvolution a 0 = a := by
  simp [mobiusInvolution_def]
@[simp, grind =] theorem mobiusInvolution_self (a : ℂ) : mobiusInvolution a a = 0 := by
  simp [mobiusInvolution_def]
/-- Non-vanishing of `1 - star a * z` for `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem one_sub_star_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := fun h ↦ by
  have hnorm : ‖star a * z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, norm_star] at hnorm; nlinarith [norm_nonneg a, norm_nonneg z]
/-- Fundamental Möbius norm identity `‖1 - ā z‖² - ‖a - z‖² = (1 - ‖a‖²)(1 - ‖z‖²)`. -/
theorem norm_sq_one_sub_star_mul_sub_norm_sq_sub (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖a - z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  refine Complex.ofReal_injective ?_; push_cast
  rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj']
  simp only [map_sub, map_one, map_mul, star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring
/-- `mobiusInvolution a` maps the open unit disk into itself when `‖a‖ < 1`. -/
theorem norm_mobiusInvolution_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖mobiusInvolution a z‖ < 1 := by
  have hden_pos : 0 < ‖1 - star a * z‖ := norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha hz.le)
  rw [mobiusInvolution_def, norm_div, div_lt_one hden_pos]
  have hid := norm_sq_one_sub_star_mul_sub_norm_sq_sub a z
  have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  nlinarith [norm_nonneg (a - z), hden_pos]

/-- `mobiusInvolution a` maps `ball 0 1` to `ball 0 1` for `a ∈ ball 0 1`. -/
theorem mapsTo_mobiusInvolution_ball {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (mobiusInvolution a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hz ↦
  mem_ball_zero_iff.mpr
    (norm_mobiusInvolution_lt_one (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz))
/-- `mobiusInvolution a` preserves the unit circle when `‖a‖ < 1`. -/
theorem norm_mobiusInvolution_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖mobiusInvolution a z‖ = 1 := by
  have hden_pos : 0 < ‖1 - star a * z‖ := norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha hz.le)
  rw [mobiusInvolution_def, norm_div, div_eq_one_iff_eq hden_pos.ne']
  have hid := norm_sq_one_sub_star_mul_sub_norm_sq_sub a z
  rw [hz, one_pow, sub_self, mul_zero] at hid; nlinarith [norm_nonneg (a - z), hden_pos]
/-- Involution property `φ_a(φ_a(z)) = z` on the closed unit disk for `‖a‖ < 1`. -/
theorem mobiusInvolution_involutive {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    mobiusInvolution a (mobiusInvolution a z) = z := by
  have hden : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha hz
  have hnorm : 1 - star a * a ≠ 0 := one_sub_star_mul_ne_zero ha ha.le
  rw [mobiusInvolution_def, mobiusInvolution_def,
      show a - (a - z) / (1 - star a * z) = z * (1 - star a * a) / (1 - star a * z) by
        rw [sub_div' hden]; congr 1; ring,
      show 1 - star a * ((a - z) / (1 - star a * z)) = (1 - star a * a) / (1 - star a * z) by
        rw [mul_div_assoc', sub_div' hden]; congr 1; ring,
      div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ z hnorm]
/-- Complex derivative of `mobiusInvolution a` wherever `1 - star a * z ≠ 0`. -/
theorem hasDerivAt_mobiusInvolution {a z : ℂ} (hden : 1 - star a * z ≠ 0) :
    HasDerivAt (mobiusInvolution a) (-(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * z) ^ 2) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - star a * w) (-star a) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (star a)).const_sub 1
  refine (((hasDerivAt_id' z).const_sub a).div hd hden).congr_deriv ?_
  have hmul : star a * a = ((‖a‖ : ℂ) ^ 2) := by rw [star_def, mul_comm, Complex.mul_conj']
  congr 1; linear_combination hmul
/-- Holomorphicity of `mobiusInvolution a` on `ball 0 1` for `‖a‖ < 1`. -/
theorem differentiableOn_mobiusInvolution {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobiusInvolution a) (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_mobiusInvolution
    (one_sub_star_mul_ne_zero ha (mem_ball_zero_iff.mp hz).le)).differentiableAt
    |>.differentiableWithinAt
@[simp] theorem deriv_mobiusInvolution_zero (a : ℂ) :
    deriv (mobiusInvolution a) 0 = -(1 - (‖a‖ : ℂ) ^ 2) := by
  simpa using (hasDerivAt_mobiusInvolution (a := a) (z := 0) (by simp)).deriv
/-- Continuity of `mobiusInvolution a` on `closedBall 0 1` for `‖a‖ < 1`. -/
theorem continuousOn_mobiusInvolution_closedBall {a : ℂ} (ha : ‖a‖ < 1) :
    ContinuousOn (mobiusInvolution a) (closedBall (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_mobiusInvolution
    (one_sub_star_mul_ne_zero ha (mem_closedBall_zero_iff.mp hz))).continuousAt.continuousWithinAt
/-- `mobiusInvolution a` maps `closedBall 0 r` (`r < 1`) into `ball 0 1`. -/
theorem mobiusInvolution_mapsTo_closedBall {a : ℂ} (ha : ‖a‖ < 1) {r : ℝ} (hr : r < 1) :
    MapsTo (mobiusInvolution a) (closedBall (0 : ℂ) r) (ball (0 : ℂ) 1) := fun _ hz ↦
  mem_ball_zero_iff.mpr
    (norm_mobiusInvolution_lt_one ha ((mem_closedBall_zero_iff.mp hz).trans_lt hr))
/-- Conjugation equivariance of `mobiusInvolution`. -/
theorem star_mobiusInvolution (a z : ℂ) :
    star (mobiusInvolution a z) = mobiusInvolution (star a) (star z) := by
  simp [mobiusInvolution_def]
end MobiusInvolution
/-! ### 2. Radial Hardy $H^2$ Norm and Parseval Bridge to `TauCeti.HardySpace` -/
section HardyTwoNorm
private lemma ofReal_mul_fourier_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * AddCircle.fourier (1 : ℤ) θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    AddCircle.fourier_apply, one_zsmul, Circle.norm_coe, mul_one]; exact hr.2
/-- The radial $L^2$ mean square of `h : ℂ → ℂ` at radius `r` on the unit circle. -/
def radialL2MeanSq (h : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ θ : AddCircle (1 : ℝ), ‖h ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖ ^ 2 ∂AddCircle.haarAddCircle
/-- Definitional unfolding of `radialL2MeanSq`. -/
theorem radialL2MeanSq_def (h : ℂ → ℂ) (r : ℝ) :
    radialL2MeanSq h r =
      ∫ θ : AddCircle (1 : ℝ),
        ‖h ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖ ^ 2 ∂AddCircle.haarAddCircle := rfl
/-- Nonnegativity of `radialL2MeanSq`. -/
theorem radialL2MeanSq_nonneg (h : ℂ → ℂ) (r : ℝ) : 0 ≤ radialL2MeanSq h r :=
  integral_nonneg fun _ ↦ sq_nonneg _
@[simp] theorem radialL2MeanSq_zero_radius (h : ℂ → ℂ) : radialL2MeanSq h 0 = ‖h 0‖ ^ 2 := by
  simp [radialL2MeanSq_def]
/-- The Hardy $H^2(\mathbb{D})$ norm of a function `h : ℂ → ℂ` on the open unit disk. -/
def hardyTwoNorm (h : ℂ → ℂ) : ℝ := (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val) ^ (1 / 2 : ℝ)
/-- Definitional unfolding of `hardyTwoNorm`. -/
theorem hardyTwoNorm_def (h : ℂ → ℂ) :
    hardyTwoNorm h = (⨆ r : Set.Ico (0 : ℝ) 1, ∫ θ : AddCircle (1 : ℝ),
      ‖h ((r.val : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) :=
        rfl

/-- Agreement of `hardyTwoNorm` with the nested `⨆ r ∈ Set.Ico (0 : ℝ) 1` form. -/
theorem hardyTwoNorm_eq_ciSup_mem (h : ℂ → ℂ) :
    hardyTwoNorm h = (⨆ r ∈ Set.Ico (0 : ℝ) 1, ∫ θ : AddCircle (1 : ℝ),
      ‖h ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) := by
  change (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val) ^ (1 / 2 : ℝ) =
    (⨆ r : ℝ, ⨆ (_ : r ∈ Set.Ico (0 : ℝ) 1), radialL2MeanSq h r) ^ (1 / 2 : ℝ)
  congr 1
  by_cases hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val)
  · obtain ⟨M, hM⟩ := hbdd
    have hbdd' : BddAbove
        (range fun r : ℝ ↦ ⨆ (_ : r ∈ Set.Ico (0 : ℝ) 1), radialL2MeanSq h r) :=
      ⟨max M 0, by
        rintro _ ⟨r, rfl⟩; dsimp only; by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
        · rw [ciSup_pos hr]; exact (hM ⟨⟨r, hr⟩, rfl⟩).trans (le_max_left _ _)
        · rw [ciSup_neg hr, Real.sSup_empty]; exact le_max_right _ _⟩
    refine le_antisymm (ciSup_le fun r ↦ by simpa [ciSup_pos r.property] using le_ciSup hbdd' r.val)
      (ciSup_le fun r ↦ ?_)
    by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
    · rw [ciSup_pos hr]; exact le_ciSup ⟨M, hM⟩ ⟨r, hr⟩
    · rw [ciSup_neg hr, Real.sSup_empty]
      exact Real.iSup_nonneg fun s : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq_nonneg h s.val
  · have hbdd' : ¬ BddAbove
        (range fun r : ℝ ↦ ⨆ (_ : r ∈ Set.Ico (0 : ℝ) 1), radialL2MeanSq h r) := fun ⟨M, hM⟩ ↦
      hbdd ⟨M, by rintro _ ⟨⟨r, hr⟩, rfl⟩; simpa only [ciSup_pos hr] using hM ⟨r, rfl⟩⟩
    rw [Real.iSup_of_not_bddAbove hbdd, Real.iSup_of_not_bddAbove hbdd']

/-- Nonnegativity of `hardyTwoNorm`. -/
theorem hardyTwoNorm_nonneg (h : ℂ → ℂ) : 0 ≤ hardyTwoNorm h :=
  Real.rpow_nonneg (Real.iSup_nonneg fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq_nonneg h r.val) _

/-- Squared formula for `hardyTwoNorm`. -/
theorem hardyTwoNorm_sq (h : ℂ → ℂ) :
    hardyTwoNorm h ^ 2 = ⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val := by
  have hnn : 0 ≤ ⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val :=
    Real.iSup_nonneg fun r ↦ radialL2MeanSq_nonneg h r.val
  change ((⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val) ^ (1 / 2 : ℝ)) ^ 2 = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num

/-- Congruence of `hardyTwoNorm` on `ball 0 1`. -/
theorem hardyTwoNorm_congr_ball {h₁ h₂ : ℂ → ℂ} (heq : EqOn h₁ h₂ (ball (0 : ℂ) 1)) :
    hardyTwoNorm h₁ = hardyTwoNorm h₂ := by
  rw [hardyTwoNorm_def, hardyTwoNorm_def]; congr 1
  exact iSup_congr fun r ↦ integral_congr_ae (Eventually.of_forall fun θ ↦ by
    dsimp only; rw [heq (ofReal_mul_fourier_mem_ball r.property θ)])

private lemma hasFPowerSeriesOnBall_apply_eq_taylor {h : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ℝ≥0∞} (hfp : HasFPowerSeriesOnBall h p 0 R) (n : ℕ) (z : ℂ) :
    p n (fun _ : Fin n ↦ z) = iteratedDeriv n h 0 / (n.factorial : ℂ) * z ^ n := by
  have h1 := hfp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ : Fin n ↦ z)
  have h2 : (∑ _σ : Equiv.Perm (Fin n), p n (fun _ : Fin n ↦ z)) =
      (n.factorial : ℂ) * p n (fun _ : Fin n ↦ z) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h3 : iteratedFDeriv ℂ n h 0 (fun _ : Fin n ↦ z) = z ^ n * iteratedDeriv n h 0 := by
    simpa only [iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, mul_one, Finset.prod_const,
      Finset.card_fin] using
      ((iteratedFDeriv ℂ n h 0).map_smul_univ (fun _ : Fin n ↦ z) (fun _ ↦ 1))
  rw [h2, h3] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  linear_combination h1.symm

private lemma summable_norm_taylorCoeff_mul_pow {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n h 0 / (n.factorial : ℂ) * (r : ℂ) ^ n‖) := by
  obtain ⟨r', hrr', hr'1⟩ := exists_between hr1
  have hr'pos : 0 < r' := hr0.trans_lt hrr'
  lift r' to ℝ≥0 using hr'pos.le
  have hfp := (hh.mono (closedBall_subset_ball hr'1)).hasFPowerSeriesOnBall hr'pos
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries h 0 r').radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hfp.r_le
    rw [eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal hr0,
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr'pos).mpr hrr'
  exact ((cauchyPowerSeries h 0 r').summable_norm_apply hmem).congr fun n ↦
    hasFPowerSeriesOnBall_apply_eq_taylor hfp n (r : ℂ) ▸ rfl

private lemma summable_norm_sq_taylorCoeff_mul_pow {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n)) := by
  have hs := summable_norm_taylorCoeff_mul_pow hh hr0 hr1
  refine (hs.of_norm_bounded_eventually
    ((hs.tendsto_cofinite_zero.eventually (Iic_mem_nhds zero_lt_one)).mono fun n hn ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_right (norm_nonneg _) hn)).congr fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow, ← pow_mul,
          mul_comm n 2]

/-- Parseval identity for radial circles of a holomorphic function on `ball 0 1`. -/
theorem radialL2MeanSq_eq_tsum_taylor {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialL2MeanSq h r =
      ∑' n : ℕ, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n) := by
  let c : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ) * (r : ℂ) ^ n
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖) := summable_norm_taylorCoeff_mul_pow hh hr0 hr1
  have hc_sq : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) :=
    (summable_norm_sq_taylorCoeff_mul_pow hh hr0 hr1).congr fun n ↦ by
      simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow,
        ← pow_mul, mul_comm n 2]
  let g : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun n ↦ c n • AddCircle.fourier (n : ℤ)
  have hg_sum : Summable g :=
    Summable.of_norm_bounded hc_sum fun n ↦ by rw [norm_smul, AddCircle.fourier_norm, mul_one]
  let F : C(AddCircle (1 : ℝ), ℂ) := ∑' n : ℕ, g n
  let seq : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨c, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hc_sq)⟩
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm seq
  have hx_eq : (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F := by
    have hs2 : HasSum (fun n : ℕ ↦ c n • AddCircle.fourierBasis (T := 1) (n : ℤ))
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
      have hs1 : HasSum (fun n : ℕ ↦ c n • TauCeti.hardyBasis n) x := by
        simpa [x, seq] using TauCeti.hardyBasis.hasSum_repr x
      simpa only [Function.comp_def, Submodule.subtype_apply, map_smul,
        TauCeti.coe_hardyBasis] using
        hs1.map TauCeti.hardySubmodule.subtype TauCeti.hardySubmodule.subtypeₗᵢ.continuous
    change _ = ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ (∑' n, g n)
    rw [ContinuousLinearMap.map_tsum _ hg_sum, ← hs2.tsum_eq]
    exact tsum_congr fun n ↦ by simp [g]
  have hF_apply : ∀ θ : AddCircle (1 : ℝ), F θ = h ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ) :=
    fun θ ↦ by
    rw [tsum_apply hg_sum θ,
      ← (Complex.hasSum_taylorSeries_on_ball hh (ofReal_mul_fourier_mem_ball ⟨hr0, hr1⟩ θ)).tsum_eq]
    exact tsum_congr fun n ↦ by
      simp only [g, c, smul_apply, smul_eq_mul, sub_zero, mul_pow, AddCircle.fourier_apply,
        one_zsmul, AddCircle.toCircle_zsmul, zpow_natCast, Circle.coe_pow, div_eq_inv_mul]; ring
  have hnorm_sq : radialL2MeanSq h r = ‖x‖ ^ 2 := by
    rw [radialL2MeanSq_def, ← Submodule.norm_coe x, ← Lp.integral_norm_sq_eq_norm_sq _, hx_eq]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (AddCircle.haarAddCircle (T := 1)) F] with θ hθ
    rw [hθ, hF_apply]
  rw [hnorm_sq, ← TauCeti.hardyBasis.repr.norm_map x,
    show TauCeti.hardyBasis.repr x = seq by simp [x]]
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) seq
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, seq, lp.coe_mk] at hlp
  rw [hlp]; exact tsum_congr fun n ↦ by
    simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow,
      ← pow_mul, mul_comm n 2]

/-- Monotonicity of `radialL2MeanSq h r` in `r ∈ [0, 1)` for holomorphic `h`. -/
theorem radialL2MeanSq_mono {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    radialL2MeanSq h r₁ ≤ radialL2MeanSq h r₂ := by
  rw [radialL2MeanSq_eq_tsum_taylor hh hr₁ (h12.trans_lt hr₂),
    radialL2MeanSq_eq_tsum_taylor hh (hr₁.trans h12) hr₂]
  exact (summable_norm_sq_taylorCoeff_mul_pow hh hr₁ (h12.trans_lt hr₂)).tsum_le_tsum
    (fun _ ↦ by gcongr) (summable_norm_sq_taylorCoeff_mul_pow hh (hr₁.trans h12) hr₂)

private lemma sum_taylor_le_of_radial_le {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ r ∈ Set.Ico (0 : ℝ) 1, radialL2MeanSq h r ≤ M) (s : Finset ℕ) :
    ∑ n ∈ s, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 ≤ M := by
  have htend : Tendsto (fun r : ℝ ↦ ∑ n ∈ s,
      ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n)) (𝓝[<] 1)
      (𝓝 (∑ n ∈ s, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2)) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦
      ∑ n ∈ s, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  calc ∑ n ∈ s, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n)
      ≤ ∑' n, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n) :=
        (summable_norm_sq_taylorCoeff_mul_pow hh hr.1.le hr.2).sum_le_tsum s
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
    _ = radialL2MeanSq h r := (radialL2MeanSq_eq_tsum_taylor hh hr.1.le hr.2).symm
    _ ≤ M := hM r ⟨hr.1.le, hr.2⟩

/-- Boundedness of radial $L^2$ means characterizes $\ell^2$ summability of Taylor coefficients. -/
theorem bddAbove_radialL2MeanSq_iff_summable_taylor {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) :
    BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val) ↔
      Summable (fun n : ℕ ↦ ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2) := by
  constructor
  · rintro ⟨M, hM⟩
    exact summable_of_sum_le (fun _ ↦ sq_nonneg _)
      (sum_taylor_le_of_radial_le hh fun r hr ↦ hM ⟨⟨r, hr⟩, rfl⟩)
  · intro hsum
    refine ⟨∑' n, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2, ?_⟩
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    change radialL2MeanSq h r ≤ _
    rw [radialL2MeanSq_eq_tsum_taylor hh hr.1 hr.2]
    exact (summable_norm_sq_taylorCoeff_mul_pow hh hr.1 hr.2).tsum_le_tsum
      (fun n ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1 hr.2.le)) hsum

/-- `hardyTwoNorm h` equals the $\ell^2$ norm of the Taylor coefficients of `h`. -/
theorem hardyTwoNorm_eq_sqrt_tsum_taylor {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2)) :
    hardyTwoNorm h =
      (∑' n : ℕ, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  change (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val) ^ (1 / 2 : ℝ) = _
  congr 1
  have hbdd := (bddAbove_radialL2MeanSq_iff_summable_taylor hh).mpr hsum
  refine le_antisymm (ciSup_le fun ⟨r, hr⟩ ↦ ?_)
    (hsum.tsum_le_of_sum_le (sum_taylor_le_of_radial_le hh fun r hr ↦ le_ciSup hbdd ⟨r, hr⟩))
  change radialL2MeanSq h r ≤ _
  rw [radialL2MeanSq_eq_tsum_taylor hh hr.1 hr.2]
  exact (summable_norm_sq_taylorCoeff_mul_pow hh hr.1 hr.2).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1 hr.2.le)) hsum

/-- Realization of any holomorphic function with bounded radial $L^2$ means as a
`TauCeti.HardySpace` disk function of identical norm. -/
theorem exists_hardySpace_diskFunction_eq {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val)) :
    ∃ x : TauCeti.HardySpace,
      (∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = h z) ∧ ‖x‖ = hardyTwoNorm h := by
  have hsum := (bddAbove_radialL2MeanSq_iff_summable_taylor hh).mp hbdd
  let seq : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ),
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)⟩
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm seq
  refine ⟨x, fun z hz ↦ ?_, ?_⟩
  · rw [TauCeti.HardySpace.diskFunction_def]
    simp_rw [← TauCeti.hardyBasis_repr, show TauCeti.hardyBasis.repr x = seq by simp [x]]
    rw [← (Complex.hasSum_taylorSeries_on_ball hh hz).tsum_eq]
    exact tsum_congr fun n ↦ by
      simp only [seq, lp.coe_mk, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
  · rw [hardyTwoNorm_eq_sqrt_tsum_taylor hh hsum, ← TauCeti.hardyBasis.repr.norm_map x,
      show TauCeti.hardyBasis.repr x = seq by simp [x],
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, seq, lp.coe_mk]

private lemma hardySpace_taylorCoeff_eq (x : TauCeti.HardySpace) (n : ℕ) :
    iteratedDeriv n x.diskFunction 0 / (n.factorial : ℂ) =
      AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n := by
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
    (hasFPowerSeriesOnBall_apply_eq_taylor x.hasFPowerSeriesOnBall_diskFunction n 1).symm

private lemma hardySpace_summable_taylor (x : TauCeti.HardySpace) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n x.diskFunction 0 / (n.factorial : ℂ)‖ ^ 2) := by
  simp_rw [hardySpace_taylorCoeff_eq, ← TauCeti.hardyBasis_repr]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp (TauCeti.hardyBasis.repr x)).summable (by norm_num)

/-- For every `x : TauCeti.HardySpace`, `hardyTwoNorm x.diskFunction = ‖x‖`. -/
theorem hardyTwoNorm_diskFunction_eq_norm (x : TauCeti.HardySpace) :
    hardyTwoNorm x.diskFunction = ‖x‖ := by
  rw [hardyTwoNorm_eq_sqrt_tsum_taylor x.differentiableOn_diskFunction
    (hardySpace_summable_taylor x)]
  simp_rw [hardySpace_taylorCoeff_eq, ← TauCeti.hardyBasis_repr]
  rw [← TauCeti.hardyBasis.repr.norm_map x,
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

/-- Radial $L^2$ means of `x.diskFunction` are bounded above for `x : TauCeti.HardySpace`. -/
theorem bddAbove_radialL2MeanSq_diskFunction (x : TauCeti.HardySpace) :
    BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq x.diskFunction r.val) :=
  (bddAbove_radialL2MeanSq_iff_summable_taylor x.differentiableOn_diskFunction).mpr
    (hardySpace_summable_taylor x)

private lemma hardyTwoNorm_sq_eq_tsum_taylor {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2)) :
    hardyTwoNorm h ^ 2 = ∑' n : ℕ, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 := by
  rw [hardyTwoNorm_eq_sqrt_tsum_taylor hh hsum, ← Real.rpow_natCast,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]; norm_num

/-- Taylor coefficients are bounded by `hardyTwoNorm h`. -/
theorem norm_taylorCoeff_le_hardyTwoNorm {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val)) (n : ℕ) :
    ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ≤ hardyTwoNorm h := by
  have hsum := (bddAbove_radialL2MeanSq_iff_summable_taylor hh).mp hbdd
  have hsq : ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 ≤ hardyTwoNorm h ^ 2 := by
    rw [hardyTwoNorm_sq_eq_tsum_taylor hh hsum]; exact hsum.le_tsum n (fun _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (iteratedDeriv n h 0 / (n.factorial : ℂ)), hardyTwoNorm_nonneg h]

/-- First-derivative bound `‖deriv h 0‖ ≤ hardyTwoNorm h`. -/
theorem norm_deriv_zero_le_hardyTwoNorm {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val)) :
    ‖deriv h 0‖ ≤ hardyTwoNorm h := by
  simpa [iteratedDeriv_one] using norm_taylorCoeff_le_hardyTwoNorm hh hbdd 1

/-- Pointwise growth bound `‖h z‖ ≤ hardyTwoNorm h / √(1 - ‖z‖²)` on `ball 0 1`. -/
theorem norm_apply_le_hardyTwoNorm_div_sqrt {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖h z‖ ≤ hardyTwoNorm h / √(1 - ‖z‖ ^ 2) := by
  obtain ⟨x, hx_eq, hx_norm⟩ := exists_hardySpace_diskFunction_eq hh hbdd
  rw [← hx_eq z hz, ← hx_norm]; exact x.norm_diskFunction_le (mem_ball_zero_iff.mp hz)

/-- Triangle inequality for `hardyTwoNorm`. -/
theorem hardyTwoNorm_add_le {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (ball (0 : ℂ) 1))
    (hh₂ : DifferentiableOn ℂ h₂ (ball (0 : ℂ) 1))
    (hb₁ : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h₁ r.val))
    (hb₂ : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h₂ r.val)) :
    hardyTwoNorm (h₁ + h₂) ≤ hardyTwoNorm h₁ + hardyTwoNorm h₂ := by
  obtain ⟨x₁, hx₁, hn₁⟩ := exists_hardySpace_diskFunction_eq hh₁ hb₁
  obtain ⟨x₂, hx₂, hn₂⟩ := exists_hardySpace_diskFunction_eq hh₂ hb₂
  have heq : EqOn (h₁ + h₂) (x₁ + x₂).diskFunction (ball (0 : ℂ) 1) := fun z hz ↦ by
    simp only [Pi.add_apply, TauCeti.HardySpace.diskFunction_add x₁ x₂ (mem_ball_zero_iff.mp hz),
      hx₁ z hz, hx₂ z hz]
  rw [hardyTwoNorm_congr_ball heq, hardyTwoNorm_diskFunction_eq_norm, ← hn₁, ← hn₂]
  exact norm_add_le x₁ x₂

/-- Positive homogeneity of `hardyTwoNorm`. -/
theorem hardyTwoNorm_const_mul (c : ℂ) (h : ℂ → ℂ) :
    hardyTwoNorm (fun z ↦ c * h z) = ‖c‖ * hardyTwoNorm h := by
  have hnn : 0 ≤ ⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val :=
    Real.iSup_nonneg fun r ↦ radialL2MeanSq_nonneg h r.val
  change (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq (fun z ↦ c * h z) r.val) ^ (1 / 2 : ℝ) =
    ‖c‖ * (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val) ^ (1 / 2 : ℝ)
  have hrad : (fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq (fun z ↦ c * h z) r.val) =
      fun r : Set.Ico (0 : ℝ) 1 ↦ ‖c‖ ^ 2 * radialL2MeanSq h r.val :=
    funext fun r ↦ by simp only [radialL2MeanSq_def, norm_mul, mul_pow, integral_const_mul]
  rw [hrad, ← Real.mul_iSup_of_nonneg (sq_nonneg ‖c‖), Real.mul_rpow (sq_nonneg ‖c‖) hnn]
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c)]; norm_num

/-- Invariance of `radialL2MeanSq` under reflection `z ↦ -z`. -/
theorem radialL2MeanSq_comp_neg (h : ℂ → ℂ) (r : ℝ) :
    radialL2MeanSq (fun z ↦ h (-z)) r = radialL2MeanSq h r := by
  rw [radialL2MeanSq_def, radialL2MeanSq_def,
    ← integral_add_right_eq_self (μ := AddCircle.haarAddCircle (T := 1))
      (fun θ : AddCircle (1 : ℝ) ↦ ‖h ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖ ^ 2)
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ))]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hhalf : AddCircle.fourier (1 : ℤ) (θ + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
    -AddCircle.fourier (1 : ℤ) θ := by
    rw [AddCircle.fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, AddCircle.fourier_apply, one_zsmul,
      show ((2 * π * (1 / 2 : ℝ) : ℝ) : ℂ) * I = π * I by push_cast; ring,
      Complex.exp_pi_mul_I, mul_neg_one]
  dsimp only; rw [hhalf, mul_neg]

/-- Quadratic bound
`radialL2MeanSq (h₁ + h₂) r ≤ 2 * radialL2MeanSq h₁ r + 2 * radialL2MeanSq h₂ r`. -/
theorem radialL2MeanSq_add_le_two_mul {h₁ h₂ : ℂ → ℂ}
    (hc₁ : ContinuousOn h₁ (ball (0 : ℂ) 1)) (hc₂ : ContinuousOn h₂ (ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialL2MeanSq (fun z ↦ h₁ z + h₂ z) r ≤ 2 * radialL2MeanSq h₁ r + 2 * radialL2MeanSq h₂ r := by
  have hint : ∀ {g : ℂ → ℂ}, ContinuousOn g (ball (0 : ℂ) 1) → Integrable
      (fun θ : AddCircle (1 : ℝ) ↦
        ‖g ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖ ^ 2) AddCircle.haarAddCircle :=
    fun hg ↦ ((hg.comp_continuous (continuous_const.mul (AddCircle.fourier (1 : ℤ)).continuous)
      (fun θ ↦ ofReal_mul_fourier_mem_ball hr θ)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [radialL2MeanSq_def, radialL2MeanSq_def, radialL2MeanSq_def, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hint hc₁).const_mul 2) ((hint hc₂).const_mul 2)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((hint hc₁).const_mul 2).add ((hint hc₂).const_mul 2)) (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have htri := norm_add_le (h₁ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ))
    (h₂ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ))
  nlinarith [sq_nonneg (‖h₁ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖ -
    ‖h₂ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)‖),
    norm_nonneg (h₁ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ) +
      h₂ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ))]

/-- Invariance of `hardyTwoNorm` under reflection `z ↦ -z`. -/
theorem hardyTwoNorm_comp_neg (h : ℂ → ℂ) :
    hardyTwoNorm (fun z ↦ h (-z)) = hardyTwoNorm h := by
  change (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq (fun z ↦ h (-z)) r.val) ^ (1 / 2 : ℝ) =
    (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq h r.val) ^ (1 / 2 : ℝ)
  simp_rw [radialL2MeanSq_comp_neg]

/-- Pythagorean identity `‖h - h(0)‖_{H²}² + |h(0)|² = ‖h‖_{H²}²`. -/
theorem hardyTwoNorm_sub_zero_sq_add {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val)) :
    hardyTwoNorm (fun z ↦ h z - h 0) ^ 2 + ‖h 0‖ ^ 2 = hardyTwoNorm h ^ 2 := by
  have hsum := (bddAbove_radialL2MeanSq_iff_summable_taylor hh).mp hbdd
  have hh' : DifferentiableOn ℂ (fun z ↦ h z - h 0) (ball (0 : ℂ) 1) :=
    hh.sub (differentiableOn_const _)
  have hder : ∀ n : ℕ, iteratedDeriv (n + 1) (fun z ↦ h z - h 0) 0 = iteratedDeriv (n + 1) h 0 :=
    fun n ↦ by
      rw [iteratedDeriv_succ' (f := fun z ↦ h z - h 0), iteratedDeriv_succ' (f := h)]
      exact (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        fun z hz ↦ ((hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const
          (h 0)).deriv).iteratedDeriv_eq n
  have hsum' : Summable (fun n : ℕ ↦
      ‖iteratedDeriv n (fun z ↦ h z - h 0) 0 / (n.factorial : ℂ)‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr hsum).congr fun n ↦ by rw [hder n]
  rw [hardyTwoNorm_sq_eq_tsum_taylor hh hsum, hardyTwoNorm_sq_eq_tsum_taylor hh' hsum',
    hsum.tsum_eq_zero_add, hsum'.tsum_eq_zero_add]
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add]
  simp_rw [hder]; ring

/-- Subtracting `h 0` does not increase `hardyTwoNorm`. -/
theorem hardyTwoNorm_sub_zero_le {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val)) :
    hardyTwoNorm (fun z ↦ h z - h 0) ≤ hardyTwoNorm h := by
  have hpy := hardyTwoNorm_sub_zero_sq_add hh hbdd
  nlinarith [hardyTwoNorm_nonneg (fun z ↦ h z - h 0), hardyTwoNorm_nonneg h, sq_nonneg ‖h 0‖]

end HardyTwoNorm

/-! ### 3. The Canonical Banach Space `Complex.DiskBMOASpace` -/

section DiskBMOASpaceDef

/-- A function `f : ℂ → ℂ` satisfies the BMOA bound if it is holomorphic on `Metric.ball (0 : ℂ) 1`
and the radial $L^2$ means of `z ↦ f (mobiusInvolution a z) - f a` are uniformly bounded. -/
def SatisfiesBMOABound (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ a ∈ ball (0 : ℂ) 1,
      ∀ r ∈ Set.Ico (0 : ℝ) 1,
        radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r ≤ C ^ 2

/-- Definitional unfolding of `SatisfiesBMOABound`. -/
theorem satisfiesBMOABound_def (f : ℂ → ℂ) :
    SatisfiesBMOABound f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a ∈ ball (0 : ℂ) 1,
          ∀ r ∈ Set.Ico (0 : ℝ) 1,
            radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r ≤ C ^ 2 :=
  Iff.rfl

/-- Characterization of `SatisfiesBMOABound` via bounded Möbius-pullback $H^2$ norms. -/
theorem satisfiesBMOABound_iff (f : ℂ → ℂ) :
    SatisfiesBMOABound f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      (∀ a ∈ ball (0 : ℂ) 1,
        BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦
          radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r.val)) ∧
      BddAbove (range fun a : ball (0 : ℂ) 1 ↦
        hardyTwoNorm (fun z ↦ f (mobiusInvolution a.val z) - f a.val)) := by
  constructor
  · rintro ⟨hf, C, hC, hbound⟩
    refine ⟨hf, fun a ha ↦ ⟨C ^ 2, by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hbound a ha r hr⟩, C, ?_⟩
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    have hsq : hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a) ^ 2 ≤ C ^ 2 := by
      rw [hardyTwoNorm_sq]; exact ciSup_le fun ⟨r, hr⟩ ↦ hbound a ha r hr
    nlinarith [hardyTwoNorm_nonneg (fun z ↦ f (mobiusInvolution a z) - f a), hC]
  · rintro ⟨hf, hrad, M, hM⟩
    refine ⟨hf, max M 0, le_max_right _ _, fun a ha r hr ↦ ?_⟩
    have hle := (hM ⟨⟨a, ha⟩, rfl⟩).trans (le_max_left M 0)
    have hsq : radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r ≤
        hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a) ^ 2 := by
      rw [hardyTwoNorm_sq]; exact le_ciSup (hrad a ha) ⟨r, hr⟩
    exact hsq.trans (pow_le_pow_left₀ (hardyTwoNorm_nonneg _) hle 2)

/-- Congruence of `SatisfiesBMOABound` on `ball 0 1`. -/
theorem SatisfiesBMOABound.congr_ball {f g : ℂ → ℂ} (hf : SatisfiesBMOABound f)
    (heq : EqOn f g (ball (0 : ℂ) 1)) : SatisfiesBMOABound g := by
  rcases hf with ⟨hdiff, C, hC, hbound⟩
  refine ⟨hdiff.congr (fun _ hz ↦ (heq hz).symm), C, hC, fun a ha r hr ↦ ?_⟩
  rw [show radialL2MeanSq (fun z ↦ g (mobiusInvolution a z) - g a) r =
      radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r from
    integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only
      rw [heq (mapsTo_mobiusInvolution_ball ha (ofReal_mul_fourier_mem_ball hr θ)), heq ha])]
  exact hbound a ha r hr

/-- The Banach space $\mathrm{BMOA}(\mathbb{D})$ of holomorphic functions of bounded mean
oscillation on the open unit disk, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
structure DiskBMOASpace where
  /-- Underlying function `ℂ → ℂ`, supported inside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity and uniform Möbius-invariant $H^2$ oscillation bound. -/
  satisfiesBMOABound' : SatisfiesBMOABound toFun
  /-- Canonical zero normalization outside the open unit disk. -/
  zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskBMOASpace

/-- Function-like coercion evaluating `f : DiskBMOASpace` on `ℂ`. -/
instance : FunLike DiskBMOASpace ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : ℂ → ℂ) (hf : SatisfiesBMOABound f)
    (hz : ∀ z, z ∉ ball (0 : ℂ) 1 → f z = 0) : ((⟨f, hf, hz⟩ : DiskBMOASpace) : ℂ → ℂ) = f := rfl
@[ext] theorem ext {f g : DiskBMOASpace} (h : ∀ z : ℂ, f z = g z) : f = g := DFunLike.ext f g h
/-- Every `f : DiskBMOASpace` satisfies `SatisfiesBMOABound`. -/
theorem satisfiesBMOABound (f : DiskBMOASpace) : SatisfiesBMOABound f := f.satisfiesBMOABound'
/-- Holomorphicity of `f : DiskBMOASpace` on `ball 0 1`. -/
theorem differentiableOn (f : DiskBMOASpace) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.satisfiesBMOABound'.1
/-- Analyticity of `f : DiskBMOASpace` on `ball 0 1`. -/
theorem analyticOnNhd (f : DiskBMOASpace) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball
@[simp, grind =] theorem apply_eq_zero_of_notMem (f : DiskBMOASpace) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.zero_of_notMem' z hz

/-- Extensionality on `ball 0 1` for `DiskBMOASpace`. -/
theorem ext_ball {f g : DiskBMOASpace} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]

/-- Construct an element of `DiskBMOASpace` from any function satisfying `SatisfiesBMOABound`. -/
def mkOfDifferentiableOn (f : ℂ → ℂ) (hf : SatisfiesBMOABound f) : DiskBMOASpace := by
  classical exact
    { toFun := fun z ↦ if z ∈ ball (0 : ℂ) 1 then f z else 0
      satisfiesBMOABound' := hf.congr_ball fun z hz ↦ by simp [hz]
      zero_of_notMem' := fun z hz ↦ by simp [hz] }

@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ} (hf : SatisfiesBMOABound f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : mkOfDifferentiableOn f hf z = f z := by
  classical change (if z ∈ ball (0 : ℂ) 1 then f z else 0) = f z; simp [hz]

/-- Outside `ball 0 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =] theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : SatisfiesBMOABound f) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf z = 0 := by
  classical change (if z ∈ ball (0 : ℂ) 1 then f z else 0) = 0; simp [hz]

/-- Boundedness of radial $L^2$ means after Möbius pullback at `a ∈ ball 0 1`. -/
theorem bddAbove_radial_mobius (f : DiskBMOASpace) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦
      radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r.val) :=
  ((satisfiesBMOABound_iff f).mp f.satisfiesBMOABound).2.1 a ha

/-- Uniform boundedness of Möbius-pullback $H^2$ norms over `a ∈ ball 0 1`. -/
theorem bddAbove_mobius (f : DiskBMOASpace) :
    BddAbove (range fun a : ball (0 : ℂ) 1 ↦
      hardyTwoNorm (fun z ↦ f (mobiusInvolution a.val z) - f a.val)) :=
  ((satisfiesBMOABound_iff f).mp f.satisfiesBMOABound).2.2

/-- The Möbius-invariant BMOA seminorm. -/
def bmoaSeminorm (f : DiskBMOASpace) : ℝ :=
  ⨆ a : ball (0 : ℂ) 1, hardyTwoNorm (fun z ↦ f (mobiusInvolution a.val z) - f a.val)

/-- Definitional unfolding of `bmoaSeminorm`. -/
theorem bmoaSeminorm_def (f : DiskBMOASpace) :
    f.bmoaSeminorm =
      ⨆ a : ball (0 : ℂ) 1, hardyTwoNorm (fun z ↦ f (mobiusInvolution a.val z) - f a.val) := rfl
/-- Nonnegativity of `bmoaSeminorm`. -/
theorem bmoaSeminorm_nonneg (f : DiskBMOASpace) : 0 ≤ f.bmoaSeminorm :=
  Real.iSup_nonneg fun _ ↦ hardyTwoNorm_nonneg _
/-- Each Möbius pullback $H^2$ norm is bounded by `f.bmoaSeminorm`. -/
theorem hardyTwoNorm_mobius_sub_le_bmoaSeminorm (f : DiskBMOASpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a) ≤ f.bmoaSeminorm :=
  le_ciSup f.bddAbove_mobius ⟨a, ha⟩
/-- Upper bound criterion for `f.bmoaSeminorm`. -/
theorem bmoaSeminorm_le {f : DiskBMOASpace} {C : ℝ}
    (h : ∀ a ∈ ball (0 : ℂ) 1, hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a) ≤ C) :
    f.bmoaSeminorm ≤ C := ciSup_le fun ⟨a, ha⟩ ↦ h a ha

/-- Radial $L^2$ criterion for bounding `f.bmoaSeminorm`. -/
theorem bmoaSeminorm_le_of_radial_le {f : DiskBMOASpace} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ ball (0 : ℂ) 1, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r ≤ C ^ 2) :
    f.bmoaSeminorm ≤ C := bmoaSeminorm_le fun a ha ↦ by
  have hsq : hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a) ^ 2 ≤ C ^ 2 := by
    rw [hardyTwoNorm_sq]; exact ciSup_le fun ⟨r, hr⟩ ↦ h a ha r hr
  nlinarith [hardyTwoNorm_nonneg (fun z ↦ f (mobiusInvolution a z) - f a)]

/-- Canonical norm on `DiskBMOASpace`: `‖f‖ = ‖f 0‖ + f.bmoaSeminorm`. -/
instance : Norm DiskBMOASpace where norm f := ‖f 0‖ + f.bmoaSeminorm

/-- Definitional unfolding of `‖f‖` on `DiskBMOASpace`. -/
theorem norm_def (f : DiskBMOASpace) :
    ‖f‖ = ‖f 0‖ + ⨆ a : ball (0 : ℂ) 1,
      hardyTwoNorm (fun z ↦ f (mobiusInvolution a.val z) - f a.val) := rfl
/-- Expansion `‖f‖ = ‖f 0‖ + f.bmoaSeminorm`. -/
theorem norm_eq_norm_zero_add_bmoaSeminorm (f : DiskBMOASpace) :
    ‖f‖ = ‖f 0‖ + f.bmoaSeminorm := rfl
/-- Bound `‖f 0‖ ≤ ‖f‖`. -/
theorem norm_zero_apply_le (f : DiskBMOASpace) : ‖f 0‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right f.bmoaSeminorm_nonneg
/-- Bound `f.bmoaSeminorm ≤ ‖f‖`. -/
theorem bmoaSeminorm_le_norm (f : DiskBMOASpace) : f.bmoaSeminorm ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- Boundedness of the radial $L^2$ means of `f : DiskBMOASpace`. -/
theorem bddAbove_radial (f : DiskBMOASpace) :
    BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq f r.val) := by
  rcases f.satisfiesBMOABound with ⟨_, C, _, hb⟩
  refine ⟨2 * C ^ 2 + 2 * ‖f 0‖ ^ 2, ?_⟩
  rintro _ ⟨⟨r, hr⟩, rfl⟩
  have h1 := radialL2MeanSq_add_le_two_mul (h₁ := fun z ↦ f z - f 0) (h₂ := fun _ ↦ f 0)
    (f.differentiableOn.continuousOn.sub continuousOn_const) continuousOn_const hr
  simp only [sub_add_cancel] at h1
  have h2 : radialL2MeanSq (fun _ ↦ f 0) r = ‖f 0‖ ^ 2 := by simp [radialL2MeanSq_def]
  have h3 : radialL2MeanSq (fun z ↦ f z - f 0) r =
      radialL2MeanSq (fun z ↦ f (mobiusInvolution 0 z) - f 0) r := by
    simpa only [mobiusInvolution_zero_left] using
      (radialL2MeanSq_comp_neg (fun z ↦ f z - f 0) r).symm
  linarith [hb 0 (mem_ball_self zero_lt_one) r hr]

/-- Embedding bound `hardyTwoNorm f ≤ ‖f‖`. -/
theorem hardyTwoNorm_le_norm (f : DiskBMOASpace) : hardyTwoNorm f ≤ ‖f‖ := by
  have hpy := hardyTwoNorm_sub_zero_sq_add f.differentiableOn f.bddAbove_radial
  have hsub : hardyTwoNorm (fun z ↦ f z - f 0) ≤ f.bmoaSeminorm := by
    rw [show hardyTwoNorm (fun z ↦ f z - f 0) =
        hardyTwoNorm (fun z ↦ f (mobiusInvolution 0 z) - f 0) by
      simpa only [mobiusInvolution_zero_left] using
        (hardyTwoNorm_comp_neg (fun z ↦ f z - f 0)).symm]
    exact f.hardyTwoNorm_mobius_sub_le_bmoaSeminorm (mem_ball_self zero_lt_one)
  have hsq : hardyTwoNorm f ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_eq_norm_zero_add_bmoaSeminorm, ← hpy]
    nlinarith [hardyTwoNorm_nonneg (fun z ↦ f z - f 0), norm_nonneg (f 0), f.bmoaSeminorm_nonneg]
  nlinarith [hardyTwoNorm_nonneg f, norm_nonneg (f 0), f.bmoaSeminorm_nonneg,
    f.norm_eq_norm_zero_add_bmoaSeminorm]

/-- **Bloch derivative bound**: `(1 - ‖a‖^2) * ‖deriv f a‖ ≤ f.bmoaSeminorm`. -/
theorem one_sub_norm_sq_mul_norm_deriv_le_bmoaSeminorm (f : DiskBMOASpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : (1 - ‖a‖ ^ 2) * ‖deriv f a‖ ≤ f.bmoaSeminorm := by
  let h : ℂ → ℂ := fun z ↦ f (mobiusInvolution a z) - f a
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (f.differentiableOn.comp (differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
      (mapsTo_mobiusInvolution_ball ha)).sub (differentiableOn_const _)
  have hφ0 : HasDerivAt (mobiusInvolution a) (-(1 - (‖a‖ : ℂ) ^ 2)) 0 :=
    (hasDerivAt_mobiusInvolution (a := a) (z := 0) (by simp)).congr_deriv (by simp)
  have hf_at : HasDerivAt f (deriv f a) (mobiusInvolution a 0) := by
    rw [mobiusInvolution_zero_right]
    exact (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have hderiv : deriv h 0 = deriv f a * -(1 - (‖a‖ : ℂ) ^ 2) :=
    ((hf_at.comp 0 hφ0).sub_const (f a)).deriv
  have hnorm0 : ‖deriv h 0‖ = (1 - ‖a‖ ^ 2) * ‖deriv f a‖ := by
    rw [hderiv, norm_mul, norm_neg,
      show (1 - (‖a‖ : ℂ) ^ 2) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]), mul_comm]
  rw [← hnorm0]
  exact (norm_deriv_zero_le_hardyTwoNorm hh_diff (f.bddAbove_radial_mobius ha)).trans
    (f.hardyTwoNorm_mobius_sub_le_bmoaSeminorm ha)

/-- Derivative bound `(1 - ‖a‖²) * ‖deriv f a‖ ≤ ‖f‖`. -/
theorem one_sub_norm_sq_mul_norm_deriv_le (f : DiskBMOASpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : (1 - ‖a‖ ^ 2) * ‖deriv f a‖ ≤ ‖f‖ :=
  (f.one_sub_norm_sq_mul_norm_deriv_le_bmoaSeminorm ha).trans f.bmoaSeminorm_le_norm

/-- **Interior logarithmic growth bound** for `f : DiskBMOASpace`. -/
theorem norm_apply_le_log (f : DiskBMOASpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖f 0‖ + (1 / 2) * f.bmoaSeminorm * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z
  have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2]
  have hden_pos : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < 1 - (t * ‖z‖) ^ 2 := fun {t} ht0 ht1 ↦ by
    have hlt : t * ‖z‖ < 1 := by nlinarith
    nlinarith [mul_nonneg ht0 hzpos.le]
  have hderiv_comp : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (γ s)) (deriv f (γ t) * z) t := fun t ht ↦ by
    have hγt : HasDerivAt γ z t := by
      simpa [γ] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hft := (f.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hγ_mem t ht))).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    exact (hft.comp_hasDerivAt t hγt).congr_deriv (by simp [mul_comm])
  have hcont_df : ContinuousOn (fun t : ℝ ↦ deriv f (γ t) * z) (uIcc (0 : ℝ) 1) :=
    ((f.differentiableOn.deriv isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn hγ_mem).mul continuousOn_const
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ ‖z‖ / (1 - (t * ‖z‖) ^ 2)) (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div
      (continuousOn_const.sub ((continuousOn_id.mul continuousOn_const).pow 2))
      fun t ht ↦ (hden_pos ht.1 ht.2).ne'
  have hbound_int : ‖f z - f 0‖ ≤
      f.bmoaSeminorm * ∫ t in (0 : ℝ)..1, ‖z‖ / (1 - (t * ‖z‖) ^ 2) := by
    rw [show f z - f 0 = ∫ t in (0 : ℝ)..1, deriv f (γ t) * z by
      simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp
        hcont_df.intervalIntegrable).symm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t ht ↦ ?_) (continuousOn_const.mul hcont_rhs).intervalIntegrable
    have hbloch := f.one_sub_norm_sq_mul_norm_deriv_le_bmoaSeminorm
      (hγ_mem t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at hbloch
    rw [norm_mul, mul_div_assoc', le_div_iff₀ (hden_pos ht.1.le ht.2)]; nlinarith [hzpos]
  let L : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log ((1 + t * ‖z‖) / (1 - t * ‖z‖))
  have hL_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt L (‖z‖ / (1 - (t * ‖z‖) ^ 2)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : 0 < 1 + t * ‖z‖ := by nlinarith [ht.1, hzpos]
    have h2 : 0 < 1 - t * ‖z‖ := by nlinarith [ht.2, hz1, hzpos]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s * ‖z‖) ‖z‖ t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const ‖z‖).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖z‖) (-‖z‖) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const ‖z‖).const_sub 1
    refine (((hd1.div hd2 h2.ne').log (div_pos h1 h2).ne').const_mul (1 / 2)).congr_deriv ?_
    change (1 / 2 : ℝ) * (((‖z‖ * (1 - t * ‖z‖) - (1 + t * ‖z‖) * (-‖z‖)) / (1 - t * ‖z‖) ^ 2) /
      ((1 + t * ‖z‖) / (1 - t * ‖z‖))) = ‖z‖ / (1 - (t * ‖z‖) ^ 2)
    have hne : 1 - (t * ‖z‖) ^ 2 ≠ 0 := (hden_pos ht.1 ht.2).ne'
    field_simp [h1.ne', h2.ne', hne]; ring
  rw [show (∫ t in (0 : ℝ)..1, ‖z‖ / (1 - (t * ‖z‖) ^ 2)) =
      (1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) by
    simpa [L] using intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv
      hcont_rhs.intervalIntegrable] at hbound_int
  have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by
    simpa [add_sub_cancel] using norm_add_le (f 0) (f z - f 0)
  linarith

/-- Pointwise evaluation bound `‖f z‖ ≤ ‖f‖ / √(1 - ‖z‖²)` on `ball 0 1`. -/
theorem norm_apply_le_div_sqrt (f : DiskBMOASpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖f‖ / √(1 - ‖z‖ ^ 2) :=
  (norm_apply_le_hardyTwoNorm_div_sqrt f.differentiableOn f.bddAbove_radial hz).trans
    (div_le_div_of_nonneg_right f.hardyTwoNorm_le_norm (Real.sqrt_nonneg _))

/-! ### 4. Vector Space, Normed Space, and Banach Space Structure -/

/-- Zero element of `DiskBMOASpace`. -/
instance : Zero DiskBMOASpace where
  zero := ⟨0, ⟨differentiableOn_const 0, 0, le_rfl, fun _ _ _ _ ↦ by simp [radialL2MeanSq_def]⟩,
    fun _ _ ↦ rfl⟩
@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskBMOASpace) z = 0 := rfl

/-- Pointwise negation on `DiskBMOASpace`. -/
instance : Neg DiskBMOASpace where
  neg f := ⟨-f, by
    rcases f.satisfiesBMOABound with ⟨hd, C, hC, hb⟩
    refine ⟨hd.neg, C, hC, fun a ha r hr ↦ ?_⟩
    rw [show radialL2MeanSq (fun z ↦ (-f : ℂ → ℂ) (mobiusInvolution a z) - (-f : ℂ → ℂ) a) r =
        radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r from
      integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only [Pi.neg_apply]
        rw [show -f (mobiusInvolution a ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)) - -f a =
            -(f (mobiusInvolution a ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)) -
              f a) by ring, norm_neg])]
    exact hb a ha r hr, fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz]⟩
@[simp, grind =] theorem neg_apply (f : DiskBMOASpace) (z : ℂ) : (-f) z = -(f z) := rfl

/-- Pointwise addition on `DiskBMOASpace`. -/
instance : Add DiskBMOASpace where
  add f g := ⟨f + g, by
    rcases f.satisfiesBMOABound with ⟨hdf, Cf, hCf, hbf⟩
    rcases g.satisfiesBMOABound with ⟨hdg, Cg, hCg, hbg⟩
    refine ⟨hdf.add hdg, 2 * (Cf + Cg), by linarith, fun a ha r hr ↦ ?_⟩
    have hφ := (differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha)).continuousOn
    have hle := radialL2MeanSq_add_le_two_mul
      (h₁ := fun z ↦ f (mobiusInvolution a z) - f a)
      (h₂ := fun z ↦ g (mobiusInvolution a z) - g a)
      ((hdf.continuousOn.comp hφ (mapsTo_mobiusInvolution_ball ha)).sub continuousOn_const)
      ((hdg.continuousOn.comp hφ (mapsTo_mobiusInvolution_ball ha)).sub continuousOn_const) hr
    rw [show (fun z ↦ (f + g : ℂ → ℂ) (mobiusInvolution a z) - (f + g : ℂ → ℂ) a) =
        fun z ↦ (f (mobiusInvolution a z) - f a) + (g (mobiusInvolution a z) - g a) from
      funext fun z ↦ by simp only [Pi.add_apply]; ring]
    nlinarith [hbf a ha r hr, hbg a ha r hr, sq_nonneg (Cf - Cg)],
    fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]⟩
@[simp, grind =] theorem add_apply (f g : DiskBMOASpace) (z : ℂ) : (f + g) z = f z + g z := rfl

/-- Pointwise subtraction on `DiskBMOASpace`. -/
instance : Sub DiskBMOASpace where sub f g := f + (-g)
@[simp, grind =] theorem sub_apply (f g : DiskBMOASpace) (z : ℂ) : (f - g) z = f z - g z :=
  (sub_eq_add_neg (f z) (g z)).symm

/-- Pointwise complex scalar multiplication on `DiskBMOASpace`. -/
instance : SMul ℂ DiskBMOASpace where
  smul c f := ⟨fun z ↦ c * f z, by
    rcases f.satisfiesBMOABound with ⟨hd, C, hC, hb⟩
    refine ⟨(differentiableOn_const c).mul hd, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC,
      fun a ha r hr ↦ ?_⟩
    rw [show radialL2MeanSq (fun z ↦ c * f (mobiusInvolution a z) - c * f a) r =
        ‖c‖ ^ 2 * radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r by
      simp only [radialL2MeanSq_def, ← mul_sub, norm_mul, mul_pow, integral_const_mul], mul_pow]
    exact mul_le_mul_of_nonneg_left (hb a ha r hr) (sq_nonneg ‖c‖),
    fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz]⟩
@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskBMOASpace) (z : ℂ) : (c • f) z = c * f z := rfl

/-- Pointwise real scalar multiplication on `DiskBMOASpace`. -/
instance : SMul ℝ DiskBMOASpace where smul r f := (r : ℂ) • f
@[simp, grind =]
theorem real_smul_apply (r : ℝ) (f : DiskBMOASpace) (z : ℂ) : (r • f) z = (r : ℂ) * f z := rfl

/-- Additive commutative group structure on `DiskBMOASpace`. -/
instance : AddCommGroup DiskBMOASpace where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _; sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Complex vector space structure on `DiskBMOASpace`. -/
instance : Module ℂ DiskBMOASpace where
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _

/-- Real vector space structure on `DiskBMOASpace`. -/
instance : Module ℝ DiskBMOASpace := Module.compHom DiskBMOASpace (algebraMap ℝ ℂ)
/-- Compatibility of real and complex scalar multiplication on `DiskBMOASpace`. -/
instance : IsScalarTower ℝ ℂ DiskBMOASpace where smul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]

/-- Subadditivity of `bmoaSeminorm`. -/
theorem bmoaSeminorm_add_le (f g : DiskBMOASpace) :
    (f + g).bmoaSeminorm ≤ f.bmoaSeminorm + g.bmoaSeminorm := by
  refine bmoaSeminorm_le fun a ha ↦ ?_
  have hφ := differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha)
  rw [show (fun z ↦ (f + g) (mobiusInvolution a z) - (f + g) a) =
      (fun z ↦ f (mobiusInvolution a z) - f a) + (fun z ↦ g (mobiusInvolution a z) - g a) from
    funext fun z ↦ by simp only [add_apply, Pi.add_apply]; ring]
  exact (hardyTwoNorm_add_le
    ((f.differentiableOn.comp hφ (mapsTo_mobiusInvolution_ball ha)).sub (differentiableOn_const _))
    ((g.differentiableOn.comp hφ (mapsTo_mobiusInvolution_ball ha)).sub (differentiableOn_const _))
    (f.bddAbove_radial_mobius ha) (g.bddAbove_radial_mobius ha)).trans
    (add_le_add (f.hardyTwoNorm_mobius_sub_le_bmoaSeminorm ha)
      (g.hardyTwoNorm_mobius_sub_le_bmoaSeminorm ha))

/-- Homogeneity of `bmoaSeminorm`. -/
theorem bmoaSeminorm_smul (c : ℂ) (f : DiskBMOASpace) :
    (c • f).bmoaSeminorm = ‖c‖ * f.bmoaSeminorm := by
  rw [bmoaSeminorm_def, bmoaSeminorm_def,
    show (fun a : ball (0 : ℂ) 1 ↦ hardyTwoNorm (fun z ↦ (c • f) (mobiusInvolution a.val z) -
        (c • f) a.val)) = fun a : ball (0 : ℂ) 1 ↦
        ‖c‖ * hardyTwoNorm (fun z ↦ f (mobiusInvolution a.val z) -
          f a.val) from funext fun ⟨a, _⟩ ↦ by
      rw [show (fun z ↦ (c • f) (mobiusInvolution a z) - (c • f) a) =
          fun z ↦ c * (f (mobiusInvolution a z) - f a) from
        funext fun z ↦ by simp only [smul_apply]; ring, hardyTwoNorm_const_mul],
    ← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Definiteness of the norm on `DiskBMOASpace`. -/
theorem norm_eq_zero_iff (f : DiskBMOASpace) : ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro h
    have h0 : ‖f 0‖ = 0 := by
      linarith [norm_nonneg (f 0), f.bmoaSeminorm_nonneg, f.norm_eq_norm_zero_add_bmoaSeminorm]
    have hs : f.bmoaSeminorm = 0 := by
      linarith [norm_nonneg (f 0), f.bmoaSeminorm_nonneg, f.norm_eq_norm_zero_add_bmoaSeminorm]
    refine ext_ball fun z hz ↦ ?_
    have hle := f.norm_apply_le_log hz
    rw [h0, hs, mul_zero, zero_mul, add_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rintro rfl
    have hs : (0 : DiskBMOASpace).bmoaSeminorm = 0 :=
      le_antisymm (bmoaSeminorm_le fun _ _ ↦ by simp [hardyTwoNorm_def])
        (0 : DiskBMOASpace).bmoaSeminorm_nonneg
    rw [norm_eq_norm_zero_add_bmoaSeminorm, zero_apply, norm_zero, hs, add_zero]

/-- `NormedSpace.Core` witness for `Complex.DiskBMOASpace`. -/
theorem normedSpaceCore : NormedSpace.Core ℂ DiskBMOASpace where
  norm_nonneg f := add_nonneg (norm_nonneg _) f.bmoaSeminorm_nonneg
  norm_eq_zero_iff := norm_eq_zero_iff
  norm_smul c f := by
    rw [norm_eq_norm_zero_add_bmoaSeminorm, smul_apply, norm_mul, bmoaSeminorm_smul, ← mul_add,
      ← norm_eq_norm_zero_add_bmoaSeminorm]
  norm_triangle f g := by
    have h1 := norm_add_le (f 0) (g 0); have h2 := bmoaSeminorm_add_le f g
    change ‖f 0 + g 0‖ + (f + g).bmoaSeminorm ≤ (‖f 0‖ + f.bmoaSeminorm) + (‖g 0‖ + g.bmoaSeminorm)
    linarith

/-- Normed additive commutative group structure on `DiskBMOASpace`. -/
instance : NormedAddCommGroup DiskBMOASpace := NormedAddCommGroup.ofCore normedSpaceCore
/-- Complex normed space structure on `DiskBMOASpace`. -/
instance : NormedSpace ℂ DiskBMOASpace := NormedSpace.ofCore normedSpaceCore
/-- Real normed space structure on `DiskBMOASpace`. -/
instance : NormedSpace ℝ DiskBMOASpace where
  norm_smul_le r f := by change ‖(r : ℂ) • f‖ ≤ _; rw [norm_smul, Complex.norm_real]

private lemma radialL2MeanSq_mobius_sub_le_norm_sq (f : DiskBMOASpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r ≤ ‖f‖ ^ 2 := by
  have h1 : radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r ≤
      hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a) ^ 2 := by
    rw [hardyTwoNorm_sq]; exact le_ciSup (f.bddAbove_radial_mobius ha) ⟨r, hr⟩
  exact h1.trans (pow_le_pow_left₀ (hardyTwoNorm_nonneg _)
    ((f.hardyTwoNorm_mobius_sub_le_bmoaSeminorm ha).trans f.bmoaSeminorm_le_norm) 2)

private lemma tendsto_radialL2MeanSq_of_locallyUniform {g : ℕ → ℂ → ℂ} {glim : ℂ → ℂ}
    (hloc : TendstoLocallyUniformlyOn g glim atTop (ball (0 : ℂ) 1))
    (hg_cont : ∀ m, ContinuousOn (g m) (ball (0 : ℂ) 1))
    (hglim_cont : ContinuousOn glim (ball (0 : ℂ) 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun m ↦ radialL2MeanSq (fun z ↦ g m (mobiusInvolution a z) - g m a) r) atTop
      (𝓝 (radialL2MeanSq (fun z ↦ glim (mobiusInvolution a z) - glim a) r)) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let K : Set ℂ := mobiusInvolution a '' closedBall (0 : ℂ) r
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    ((continuousOn_mobiusInvolution_closedBall ha1).mono (closedBall_subset_closedBall hr.2.le))
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact mobiusInvolution_mapsTo_closedBall ha1 hr.2 hz
  have hK_unif :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc K hK_sub hK_comp
  have hmap_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      mobiusInvolution a ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)) :=
    (continuousOn_mobiusInvolution_closedBall ha1).comp_continuous
      (continuous_const.mul (AddCircle.fourier (1 : ℤ)).continuous) fun θ ↦
        ball_subset_closedBall (ofReal_mul_fourier_mem_ball hr θ)
  have hθ_mem : ∀ θ : AddCircle (1 : ℝ),
    mobiusInvolution a ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ) ∈ K :=
    fun θ ↦ ⟨(r : ℂ) * AddCircle.fourier (1 : ℤ) θ, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        AddCircle.fourier_apply, one_zsmul, Circle.norm_coe, mul_one], rfl⟩
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hglim_cont.mono hK_sub)
  have hev : ∀ᶠ m in atTop, ∀ θ : AddCircle (1 : ℝ),
      ‖g m (mobiusInvolution a ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)) - g m a‖ ^ 2 ≤
        (B + ‖glim a‖ + 2) ^ 2 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hK_unif) 1 zero_lt_one,
      (hloc.tendsto_at ha).eventually (Metric.ball_mem_nhds (glim a) zero_lt_one)] with m hmK hma θ
    set w := mobiusInvolution a ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)
    have h1 : ‖g m w - glim w‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hmK w (hθ_mem θ)
    have h2 : ‖g m a - glim a‖ < 1 := by simpa [dist_eq_norm] using hma
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      linarith [hB w (hθ_mem θ), norm_sub_norm_le (g m w) (glim w),
        norm_sub_norm_le (g m a) (glim a), norm_sub_le (g m w) (g m a)]) 2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  rw [← tendsto_add_atTop_iff_nat N₀]
  exact tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (B + ‖glim a‖ + 2) ^ 2)
    (fun m ↦ (((hg_cont (m + N₀)).comp_continuous hmap_cont (fun θ ↦ hK_sub (hθ_mem θ))).sub
      continuous_const).norm.pow 2 |>.aestronglyMeasurable) (integrable_const _)
    (fun m ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hN₀ (m + N₀) (Nat.le_add_left N₀ m) θ)
    (Eventually.of_forall fun θ ↦
      (((hK_unif.tendsto_at (hθ_mem θ)).sub (hloc.tendsto_at ha)).norm.pow 2).comp
        (tendsto_add_atTop_nat N₀))

/-- `Complex.DiskBMOASpace` is a Banach space. -/
instance : CompleteSpace DiskBMOASpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ z ∈ ball (0 : ℂ) 1, CauchySeq (fun n ↦ u n z) := fun z hz ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    have hpos : 0 < √(1 - ‖z‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])
    obtain ⟨N, hN⟩ := hu (ε * √(1 - ‖z‖ ^ 2)) (mul_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hlt : ‖u m - u n‖ < ε * √(1 - ‖z‖ ^ 2) := by simpa [dist_eq_norm] using hN m hm n hn
    exact ((u m - u n).norm_apply_le_div_sqrt hz).trans_lt
      ((div_lt_div_of_pos_right hlt hpos).trans_eq (mul_div_cancel_right₀ ε hpos.ne'))
  choose g hg using fun z : ball (0 : ℂ) 1 ↦
    cauchySeq_tendsto_of_complete (hpt_cauchy z.val z.property)
  let f : ℂ → ℂ := fun z ↦ by classical exact if hz : z ∈ ball (0 : ℂ) 1 then g ⟨z, hz⟩ else 0
  have hf_tend : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ u n z) atTop (𝓝 (f z)) := fun z hz ↦ by
    classical simpa only [f, hz, ↓reduceDIte] using hg ⟨z, hz⟩
  have hunif_ball : ∀ R : ℝ, 0 ≤ R → R < 1 →
      TendstoUniformlyOn (fun n z ↦ u n z) f atTop (closedBall (0 : ℂ) R) := fun R hR0 hR1 ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hpos : 0 < √(1 - R ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((ε / 2) * √(1 - R ^ 2)) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)
    have hsqrt_le : √(1 - R ^ 2) ≤ √(1 - ‖z‖ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])
    have hle := le_of_tendsto ((hf_tend z hz1).dist tendsto_const_nhds)
      ((eventually_ge_atTop N).mono fun m hm ↦ by
        rw [dist_eq_norm]
        have h2 : ‖u m - u n‖ < (ε / 2) * √(1 - R ^ 2) := by
          simpa [dist_eq_norm] using hN m hm n hn
        exact ((u m - u n).norm_apply_le_div_sqrt hz1).trans
          ((div_le_div_of_nonneg_left (norm_nonneg _) hpos hsqrt_le).trans
            ((div_le_div_of_nonneg_right h2.le hpos.le).trans_eq
              (mul_div_cancel_right₀ (ε / 2) hpos.ne'))))
    linarith
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) f atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      exact (hunif_ball ‖z₀‖ (norm_nonneg z₀) (mem_ball_zero_iff.mp (hK_sub hz₀K))).mono
        fun z hz ↦ mem_closedBall_zero_iff.mpr (hz₀max hz)
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact (hunif_ball 0 le_rfl zero_lt_one).mono (empty_subset _)
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (u n).differentiableOn) isOpen_ball
  obtain ⟨M, hM⟩ := hu.isBounded_range.subset_closedBall (0 : DiskBMOASpace)
  let F : DiskBMOASpace := ⟨f, ⟨hf_diff, M,
    (norm_nonneg (u 0)).trans (mem_closedBall_zero_iff.mp (hM ⟨0, rfl⟩)), fun a ha r hr ↦
    le_of_tendsto (tendsto_radialL2MeanSq_of_locallyUniform hloc
      (fun m ↦ (u m).differentiableOn.continuousOn) hf_diff.continuousOn ha hr)
      (Eventually.of_forall fun m ↦ ((u m).radialL2MeanSq_mobius_sub_le_norm_sq ha hr).trans
        (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hM ⟨m, rfl⟩)) 2))⟩,
    fun z hz ↦ by classical simp only [f, hz, ↓reduceDIte]⟩
  refine ⟨F, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq_norm_zero_add_bmoaSeminorm]
  have h0_le : ‖(u n - F) 0‖ ≤ ε / 4 :=
    le_of_tendsto ((tendsto_const_nhds.sub (hf_tend 0 (mem_ball_self zero_lt_one))).norm)
      ((eventually_ge_atTop N).mono fun m hm ↦ ((u n - u m).norm_zero_apply_le).trans
        (by simpa [dist_eq_norm] using (hN n hn m hm).le))
  have hs_le : (u n - F).bmoaSeminorm ≤ ε / 4 := by
    refine bmoaSeminorm_le_of_radial_le (by linarith) fun a ha r hr ↦ ?_
    have hloc_sub : TendstoLocallyUniformlyOn (fun m z ↦ u n z - u m z) (fun z ↦ u n z - f z)
        atTop (ball (0 : ℂ) 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hloc ⊢
      intro K hK_sub hK_comp; rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hloc K hK_sub hK_comp)) δ hδ] with
        m hm z hz
      simpa [dist_eq_norm, norm_sub_rev] using hm z hz
    refine le_of_tendsto (tendsto_radialL2MeanSq_of_locallyUniform hloc_sub
      (fun m ↦ ((u n).differentiableOn.sub (u m).differentiableOn).continuousOn)
      ((u n).differentiableOn.sub hf_diff).continuousOn ha hr) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact ((u n - u m).radialL2MeanSq_mobius_sub_le_norm_sq ha hr).trans
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using (hN n hn m hm).le) 2)
  linarith

/-! ### 5. Bounded Functions, Monomials, Functionals, Conjugation, and Unbounded Witness -/

/-- Uniform $L^2$ Möbius-oscillation bound `(2 * M)²` for functions bounded by `M` on `ball 0 1`. -/
theorem radialL2MeanSq_mobius_sub_le_of_bounded {f : ℂ → ℂ} {M : ℝ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r ≤ (2 * M) ^ 2 := by
  rw [radialL2MeanSq_def]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_const ((2 * M) ^ 2)) (Eventually.of_forall fun θ ↦ ?_)).trans_eq (by simp)
  have htri := norm_sub_le (f (mobiusInvolution a ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ))) (f a)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [hb _ (mapsTo_mobiusInvolution_ball ha
      (ofReal_mul_fourier_mem_ball hr θ)), hb a ha]) 2

/-- Embed any bounded holomorphic function on `Metric.ball (0 : ℂ) 1` into `DiskBMOASpace`. -/
def ofBounded {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) : DiskBMOASpace :=
  mkOfDifferentiableOn f ⟨hf, 2 * M, by linarith, fun _ ha _ hr ↦
    radialL2MeanSq_mobius_sub_le_of_bounded hb ha hr⟩

@[simp, grind =] theorem ofBounded_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofBounded hf hM hb z = f z := mkOfDifferentiableOn_apply_of_mem _ hz

/-- Norm bound for $H^\infty(\mathbb{D}) \hookrightarrow \mathrm{BMOA}(\mathbb{D})$. -/
theorem norm_ofBounded_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ‖ofBounded hf hM hb‖ ≤ 3 * M := by
  have h0 : ‖ofBounded hf hM hb 0‖ ≤ M := by
    rw [ofBounded_apply_of_mem hf hM hb (mem_ball_self zero_lt_one)]
    exact hb 0 (mem_ball_self zero_lt_one)
  have hs : (ofBounded hf hM hb).bmoaSeminorm ≤ 2 * M :=
    bmoaSeminorm_le_of_radial_le (by linarith) fun a ha r hr ↦ by
      rw [show radialL2MeanSq (fun z ↦ ofBounded hf hM hb (mobiusInvolution a z) -
            ofBounded hf hM hb a) r = radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r from
          integral_congr_ae (Eventually.of_forall fun θ ↦ by
            dsimp only
            rw [ofBounded_apply_of_mem hf hM hb (mapsTo_mobiusInvolution_ball ha
              (ofReal_mul_fourier_mem_ball hr θ)), ofBounded_apply_of_mem hf hM hb ha])]
      exact radialL2MeanSq_mobius_sub_le_of_bounded hb ha hr
  rw [norm_eq_norm_zero_add_bmoaSeminorm]; linarith

/-- The `n`-th holomorphic monomial `z ↦ z ^ n` in `DiskBMOASpace`. -/
def monomial (n : ℕ) : DiskBMOASpace :=
  ofBounded (f := fun z : ℂ ↦ z ^ n) (differentiable_pow n).differentiableOn zero_le_one
    fun z hz ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
@[simp, grind =] theorem monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial n z = z ^ n := ofBounded_apply_of_mem _ _ _ hz
/-- Norm bound `‖monomial n‖ ≤ 3` in `DiskBMOASpace`. -/
theorem norm_monomial_le (n : ℕ) : ‖monomial n‖ ≤ 3 := by
  simpa [monomial] using norm_ofBounded_le (f := fun z : ℂ ↦ z ^ n)
    (differentiable_pow n).differentiableOn zero_le_one (fun z hz ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)

/-- Nontriviality of `DiskBMOASpace`. -/
instance : Nontrivial DiskBMOASpace :=
  ⟨⟨monomial 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp [monomial_apply_of_mem 0 (mem_ball_self zero_lt_one)] at h0⟩⟩
/-- Continuous point evaluation at `z ∈ Metric.ball (0 : ℂ) 1` on `DiskBMOASpace`. -/
def evalCLM (z : ball (0 : ℂ) 1) : DiskBMOASpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : DiskBMOASpace ↦ f z.val
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : DiskBMOASpace →ₗ[ℂ] ℂ)
    (1 / √(1 - ‖z.val‖ ^ 2))
    fun f ↦ by simpa [one_div, div_eq_inv_mul, mul_comm] using f.norm_apply_le_div_sqrt z.property
@[simp, grind =] theorem evalCLM_apply (z : ball (0 : ℂ) 1) (f : DiskBMOASpace) :
    evalCLM z f = f z.val := rfl
/-- Continuous `n`-th Taylor coefficient functional on `DiskBMOASpace`. -/
def taylorCoeffCLM (n : ℕ) : DiskBMOASpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : DiskBMOASpace ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
       map_add' := fun f g ↦ by
         have h := iteratedDeriv_add (n := n)
           ((f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top)
           ((g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top)
         change iteratedDeriv n (⇑f + ⇑g) 0 / (n.factorial : ℂ) = _; rw [h, add_div]
       map_smul' := fun c f ↦ by
         change iteratedDeriv n (fun z ↦ c * f z) 0 / (n.factorial : ℂ) = _
         rw [iteratedDeriv_const_mul_field c, RingHom.id_apply, smul_eq_mul, mul_div_assoc] } :
      DiskBMOASpace →ₗ[ℂ] ℂ)
    1 fun f ↦ by
      rw [one_mul]
      exact (norm_taylorCoeff_le_hardyTwoNorm f.differentiableOn f.bddAbove_radial n).trans
        f.hardyTwoNorm_le_norm
/-- Pointwise evaluation formula for `taylorCoeffCLM`. -/
@[grind =] theorem taylorCoeffCLM_apply (n : ℕ) (f : DiskBMOASpace) :
    taylorCoeffCLM n f = iteratedDeriv n f 0 / (n.factorial : ℂ) := rfl
/-- Taylor coefficient bound `‖taylorCoeffCLM n f‖ ≤ ‖f‖`. -/
theorem norm_taylorCoeffCLM_le (n : ℕ) (f : DiskBMOASpace) : ‖taylorCoeffCLM n f‖ ≤ ‖f‖ :=
  (norm_taylorCoeff_le_hardyTwoNorm f.differentiableOn f.bddAbove_radial n).trans
    f.hardyTwoNorm_le_norm
/-- Power-series representation `f z = ∑' n, taylorCoeffCLM n f * z ^ n` on `ball 0 1`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskBMOASpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    simp only [taylorCoeffCLM_apply, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
/-- Taylor-coefficient uniqueness on `DiskBMOASpace`. -/
theorem ext_of_taylorCoeffCLM_eq {f g : DiskBMOASpace}
    (h : ∀ n : ℕ, taylorCoeffCLM n f = taylorCoeffCLM n g) : f = g :=
  ext_ball fun z hz ↦ by
    have hf := f.hasSum_taylorCoeffCLM_mul_pow hz; simp_rw [h] at hf
    exact hf.unique (g.hasSum_taylorCoeffCLM_mul_pow hz)

@[simp] theorem taylorCoeffCLM_monomial (n k : ℕ) :
    taylorCoeffCLM n (monomial k) = if n = k then 1 else 0 := by
  have heq : (monomial k : ℂ → ℂ) =ᶠ[𝓝 0] (fun z : ℂ ↦ z ^ k) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ monomial_apply_of_mem k hz
  rw [taylorCoeffCLM_apply, heq.iteratedDeriv_eq n, iteratedDeriv_pow]
  by_cases hnk : n = k
  · subst hnk; simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp only [hnk, ↓reduceIte]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · simp [zero_pow (by omega : k - n ≠ 0)]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

private lemma exists_hardySpace_conj (f : DiskBMOASpace) :
    ∃ x : TauCeti.HardySpace,
      (∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = star (f (star z))) ∧
      ∀ n : ℕ, AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        star (taylorCoeffCLM n f) := by
  have hsum : Summable (fun n : ℕ ↦ ‖star (taylorCoeffCLM n f)‖ ^ 2) := by
    simp_rw [norm_star, taylorCoeffCLM_apply]
    exact (bddAbove_radialL2MeanSq_iff_summable_taylor f.differentiableOn).mp f.bddAbove_radial
  let seq : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun n ↦ star (taylorCoeffCLM n f),
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)⟩
  refine ⟨TauCeti.hardyBasis.repr.symm seq, fun z hz ↦ ?_, fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]; simp [seq]⟩
  rw [TauCeti.HardySpace.diskFunction_def]
  simp_rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  exact (((f.hasSum_taylorCoeffCLM_mul_pow (by simpa [mem_ball_zero_iff] using hz)).map
    (starRingEnd ℂ) Complex.continuous_conj).congr_fun fun _ ↦ by simp [seq]).tsum_eq

private lemma radialL2MeanSq_conj_mobius {f : ℂ → ℂ} {a : ℂ} {r : ℝ} :
    radialL2MeanSq (fun z ↦ star (f (star (mobiusInvolution a z))) - star (f (star a))) r =
      radialL2MeanSq (fun z ↦ f (mobiusInvolution (star a) z) - f (star a)) r := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg (AddCircle (1 : ℝ)))
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    Measure.measurePreserving_neg AddCircle.haarAddCircle
  rw [radialL2MeanSq_def, radialL2MeanSq_def, ← hmp.integral_comp'
    (g := fun θ : AddCircle (1 : ℝ) ↦
      ‖f (mobiusInvolution (star a) ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)) - f (star a)‖ ^ 2)]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hfour : star ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ) =
    (r : ℂ) * AddCircle.fourier (1 : ℤ) (-θ) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, AddCircle.fourier_apply,
        AddCircle.fourier_apply,
      one_zsmul, one_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, mul_comm]
  simp only [MeasurableEquiv.neg_apply, ← star_sub, norm_star, star_mobiusInvolution, hfour]

/-- Schwarz conjugation `f ↦ (z ↦ star (f (star z)))` on `DiskBMOASpace`. -/
def conjInvolution (f : DiskBMOASpace) : DiskBMOASpace :=
  mkOfDifferentiableOn (fun z ↦ star (f (star z))) (by
    obtain ⟨x, hx, _⟩ := exists_hardySpace_conj f
    rcases f.satisfiesBMOABound with ⟨_, C, hC, hb⟩
    refine ⟨x.differentiableOn_diskFunction.congr (fun z hz ↦ (hx z hz).symm), C, hC,
      fun a ha r hr ↦ ?_⟩
    rw [radialL2MeanSq_conj_mobius]
    exact hb (star a) (by simpa [mem_ball_zero_iff] using ha) r hr)
@[simp, grind =] theorem conjInvolution_apply_of_mem (f : DiskBMOASpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : conjInvolution f z = star (f (star z)) :=
  mkOfDifferentiableOn_apply_of_mem _ hz
@[simp] theorem conjInvolution_conjInvolution (f : DiskBMOASpace) :
    conjInvolution (conjInvolution f) = f :=
  ext_ball fun z hz ↦ by
    rw [conjInvolution_apply_of_mem _ hz,
      conjInvolution_apply_of_mem _ (by simpa [mem_ball_zero_iff] using hz), star_star, star_star]
@[simp] theorem conjInvolution_add (f g : DiskBMOASpace) :
    conjInvolution (f + g) = conjInvolution f + conjInvolution g :=
  ext_ball fun z hz ↦ by simp [conjInvolution_apply_of_mem _ hz]
@[simp] theorem conjInvolution_smul (c : ℂ) (f : DiskBMOASpace) :
    conjInvolution (c • f) = star c • conjInvolution f :=
  ext_ball fun z hz ↦ by simp [conjInvolution_apply_of_mem _ hz]

@[simp] theorem taylorCoeffCLM_conjInvolution (n : ℕ) (f : DiskBMOASpace) :
    taylorCoeffCLM n (conjInvolution f) = star (taylorCoeffCLM n f) := by
  obtain ⟨x, hx, hcoeff⟩ := exists_hardySpace_conj f
  have heq : (conjInvolution f : ℂ → ℂ) =ᶠ[𝓝 0] x.diskFunction :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun z hz ↦ by rw [conjInvolution_apply_of_mem f hz, hx z hz]
  rw [taylorCoeffCLM_apply, heq.iteratedDeriv_eq n, hardySpace_taylorCoeff_eq, hcoeff]

@[simp] theorem norm_conjInvolution (f : DiskBMOASpace) : ‖conjInvolution f‖ = ‖f‖ := by
  have hle : ∀ g : DiskBMOASpace, ‖conjInvolution g‖ ≤ ‖g‖ := fun g ↦ by
    rw [norm_eq_norm_zero_add_bmoaSeminorm, norm_eq_norm_zero_add_bmoaSeminorm,
      conjInvolution_apply_of_mem g (mem_ball_self zero_lt_one), star_zero, norm_star]
    gcongr; refine bmoaSeminorm_le fun a ha ↦ ?_
    have heq : hardyTwoNorm (fun z ↦ conjInvolution g (mobiusInvolution a z) - conjInvolution g a) =
        hardyTwoNorm (fun z ↦ g (mobiusInvolution (star a) z) - g (star a)) := by
      rw [hardyTwoNorm_congr_ball (h₂ := fun z ↦ star (g (star (mobiusInvolution a z))) -
        star (g (star a))) (fun z hz ↦ by
          rw [conjInvolution_apply_of_mem g (mapsTo_mobiusInvolution_ball ha hz),
            conjInvolution_apply_of_mem g ha])]
      change (⨆ r : Set.Ico (0 : ℝ) 1, radialL2MeanSq _ r.val) ^ (1 / 2 : ℝ) = _
      simp_rw [radialL2MeanSq_conj_mobius]; rfl
    rw [heq]
    exact g.hardyTwoNorm_mobius_sub_le_bmoaSeminorm (by simpa [mem_ball_zero_iff] using ha)
  exact le_antisymm (hle f) (by simpa using hle (conjInvolution f))

private lemma hasDerivAt_log_one_add_mul {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ Complex.log (1 + c * w)) ((1 + c * z)⁻¹ * c) z := by
  have hslit : 1 + c * z ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hnorm : ‖c * z‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg c, norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hre := Complex.re_le_norm (-(c * z))
    simp only [Complex.add_re, Complex.one_re, norm_neg, Complex.neg_re] at hre ⊢; linarith
  exact (Complex.hasDerivAt_log hslit).comp z (by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul c).const_add 1)

private lemma exists_hardySpace_log_one_add {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ x : TauCeti.HardySpace,
      (∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = Complex.log (1 + c * z)) ∧
      ‖x‖ ≤ (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ) := by
  let a : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * c ^ n / (n : ℂ)
  have hsum_inv : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two
  have ha_le : ∀ n : ℕ, ‖a n‖ ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ := fun n ↦ by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [a]
    · simp only [a, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, div_pow, inv_eq_one_div]
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (pow_nonneg (norm_nonneg c) n) (pow_le_one₀ (norm_nonneg c) hc)) (sq_nonneg _)
  have hsum : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2) :=
    hsum_inv.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha_le
  let seq : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨a, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)⟩
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm seq
  refine ⟨x, fun z hz ↦ ?_, ?_⟩
  · rw [TauCeti.HardySpace.diskFunction_def]
    simp_rw [← TauCeti.hardyBasis_repr, show TauCeti.hardyBasis.repr x = seq by simp [x]]
    have hcz : ‖c * z‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg c, norm_nonneg z, mem_ball_zero_iff.mp hz]
    exact ((Complex.hasSum_taylorSeries_log hcz).congr_fun fun n ↦ by
      simp only [seq, lp.coe_mk, a, mul_pow]; ring).tsum_eq
  · rw [← TauCeti.hardyBasis.repr.norm_map x, show TauCeti.hardyBasis.repr x = seq by simp [x],
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, seq, lp.coe_mk]
    exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _)
      (hsum.tsum_le_tsum ha_le hsum_inv) (by positivity)

/-- The canonical unbounded BMOA function `z ↦ -Complex.log (1 - z)` on `Metric.ball (0 : ℂ) 1`. -/
def negLogOneSub : DiskBMOASpace :=
  mkOfDifferentiableOn (fun z ↦ -Complex.log (1 - z)) (by
    have hslit : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ∈ slitPlane := fun z hz ↦ by
      rw [Complex.mem_slitPlane_iff]; left
      have hre := Complex.re_le_norm z; have hz1 := mem_ball_zero_iff.mp hz
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hdiff : DifferentiableOn ℂ (fun z ↦ -Complex.log (1 - z)) (ball (0 : ℂ) 1) :=
      fun z hz ↦ (((Complex.hasDerivAt_log (hslit z hz)).comp z
        ((hasDerivAt_id' z).const_sub 1)).neg).differentiableAt.differentiableWithinAt
    let B : ℝ := (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
    refine ⟨hdiff, 2 * B, by positivity, fun a ha r hr ↦ ?_⟩
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have h1a_ne : 1 - a ≠ 0 := fun h ↦ by have := sub_eq_zero.mp h; subst this; simp at ha1
    let u : ℂ := (1 - star a) / (1 - a)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_div, show 1 - star a = star (1 - a) by simp, norm_star,
        div_self (norm_ne_zero_iff.mpr h1a_ne)]
    have hsa_le : ‖-star a‖ ≤ 1 := by rw [norm_neg, norm_star]; exact ha1.le
    have hid : EqOn (fun z ↦ (-Complex.log (1 - mobiusInvolution a z)) - (-Complex.log (1 - a)))
        (fun z ↦ Complex.log (1 + (-star a) * z) - Complex.log (1 + u * z)) (ball (0 : ℂ) 1) := by
      let g : ℂ → ℂ := fun z ↦
        ((-Complex.log (1 - mobiusInvolution a z)) - (-Complex.log (1 - a))) -
          (Complex.log (1 + (-star a) * z) - Complex.log (1 + u * z))
      have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g 0 z := fun z hz ↦ by
        have hden : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hz).le
        have h1uz_ne : 1 + u * z ≠ 0 := fun h0 ↦ by
          have hnorm : ‖u * z‖ = 1 := by
            rw [show u * z = -1 by linear_combination h0, norm_neg, norm_one]
          rw [norm_mul, hu_norm, one_mul] at hnorm; linarith [mem_ball_zero_iff.mp hz]
        have hu_mul : (1 - a) * u = 1 - star a := mul_div_cancel₀ _ h1a_ne
        have h1mφ : 1 - mobiusInvolution a z = (1 - a) * (1 + u * z) / (1 - star a * z) := by
          rw [mobiusInvolution_def, sub_div' hden, one_mul]; congr 1
          calc (1 - star a * z) - (a - z) = (1 - a) + (1 - star a) * z := by ring
            _ = (1 - a) + (1 - a) * u * z := by rw [hu_mul]
            _ = (1 - a) * (1 + u * z) := by ring
        have hlogφ0 : HasDerivAt (fun w ↦ Complex.log (1 - mobiusInvolution a w))
            ((1 - mobiusInvolution a z)⁻¹ * -(-(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * z) ^ 2)) z :=
          HasDerivAt.comp z (Complex.hasDerivAt_log
            (hslit (mobiusInvolution a z) (mapsTo_mobiusInvolution_ball ha hz)))
            ((hasDerivAt_mobiusInvolution hden).const_sub 1)
        refine ((hlogφ0.neg.sub_const _).sub ((hasDerivAt_log_one_add_mul hsa_le hz).sub
          (hasDerivAt_log_one_add_mul hu_norm.le hz))).congr_deriv ?_
        have hmul_a : star a * a = (‖a‖ : ℂ) ^ 2 := by rw [star_def, mul_comm, Complex.mul_conj']
        have hnum_eq : -(1 - (‖a‖ : ℂ) ^ 2) =
            (1 - a) * ((-star a) * (1 + u * z) - (1 - star a * z) * u) := by
          rw [← hmul_a]
          calc -(1 - star a * a) = -((1 - a) * star a + (1 - star a)) := by ring
            _ = -((1 - a) * star a + (1 - a) * u) := by rw [hu_mul]
            _ = (1 - a) * ((-star a) * (1 + u * z) - (1 - star a * z) * u) := by ring
        rw [h1mφ, show 1 + -star a * z = 1 - star a * z by ring, inv_div, sub_eq_zero,
          show -((1 - star a * z) / ((1 - a) * (1 + u * z)) *
              -(-(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * z) ^ 2)) =
            -(1 - (‖a‖ : ℂ) ^ 2) / ((1 - a) * ((1 - star a * z) * (1 + u * z))) by
            field_simp [hden, h1a_ne, h1uz_ne],
          hnum_eq, mul_div_mul_left _ _ h1a_ne, ← div_eq_inv_mul, ← div_eq_inv_mul,
          div_sub_div _ _ hden h1uz_ne]
      intro z hz
      have hconst := (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by
          rw [fderivWithin_of_isOpen isOpen_ball hw, (hg_deriv w hw).hasFDerivAt.fderiv]; simp)
        hz (mem_ball_self zero_lt_one)
      exact sub_eq_zero.mp (hconst.trans (by simp [g]))
    obtain ⟨x₁, hx₁, hn₁⟩ := exists_hardySpace_log_one_add hsa_le
    obtain ⟨x₂, hx₂, hn₂⟩ := exists_hardySpace_log_one_add hu_norm.le
    let y : TauCeti.HardySpace := x₁ + (-1 : ℂ) • x₂
    rw [show radialL2MeanSq (fun z ↦ (-Complex.log (1 - mobiusInvolution a z)) -
          (-Complex.log (1 - a))) r = radialL2MeanSq y.diskFunction r from
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          have hmem := ofReal_mul_fourier_mem_ball hr θ
          have hval := hid hmem; dsimp only [y] at hval ⊢
          rw [hval, TauCeti.HardySpace.diskFunction_add x₁ ((-1 : ℂ) • x₂)
            (mem_ball_zero_iff.mp hmem), TauCeti.HardySpace.diskFunction_smul,
            hx₁ _ hmem, hx₂ _ hmem]; ring_nf)]
    have hle1 : radialL2MeanSq y.diskFunction r ≤ ‖y‖ ^ 2 := by
      rw [← hardyTwoNorm_diskFunction_eq_norm y, hardyTwoNorm_sq]
      exact le_ciSup (bddAbove_radialL2MeanSq_diskFunction y) ⟨r, hr⟩
    have hny : ‖y‖ ≤ 2 * B :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_neg, norm_one, one_mul]; linarith)
    exact hle1.trans (pow_le_pow_left₀ (norm_nonneg _) hny 2))

@[simp, grind =] theorem negLogOneSub_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    negLogOneSub z = -Complex.log (1 - z) := by
  dsimp only [negLogOneSub]; exact mkOfDifferentiableOn_apply_of_mem _ hz

/-- `negLogOneSub` is unbounded on `Metric.ball (0 : ℂ) 1`, witnessing `H^∞(𝔻) ⊊ BMOA(𝔻)`. -/
theorem not_bddAbove_norm_negLogOneSub :
    ¬ BddAbove (range fun z : ball (0 : ℂ) 1 ↦ ‖negLogOneSub z.val‖) := by
  rintro ⟨M, hM⟩
  let r : ℝ := 1 - Real.exp (-(max M 0 + 1))
  have hexp_pos : 0 < Real.exp (-(max M 0 + 1)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-(max M 0 + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [le_max_right M 0])
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hle : ‖negLogOneSub (r : ℂ)‖ ≤ M := hM ⟨⟨(r : ℂ), hr_mem⟩, rfl⟩
  rw [negLogOneSub_apply_of_mem hr_mem,
    show (1 : ℂ) - (r : ℂ) = ((Real.exp (-(max M 0 + 1)) : ℝ) : ℂ) by push_cast [r]; ring,
    ← Complex.ofReal_log hexp_pos.le, Real.log_exp, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [le_max_right M 0])] at hle
  linarith [le_max_left M 0]

end DiskBMOASpace

end DiskBMOASpaceDef

end Complex
