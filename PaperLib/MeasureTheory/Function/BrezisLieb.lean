module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# The Brezis–Lieb Missing-Term Theorem and Riesz–Scheffé `Lᵖ` Convergence

Pointwise almost-everywhere convergence `f i → g` of an `Lᵖ`-bounded family `(0 < p < ∞)` does not
in general imply norm convergence `‖f i - g‖_{Lᵖ(μ)} → 0` because mass may escape to infinity or
concentrate at scales invisible pointwise. Brezis and Lieb proved that the missing `Lᵖ` energy is
captured asymptotically by the difference `f i - g`:
`∫ ‖f i‖ ^ p ∂μ - ∫ ‖f i - g‖ ^ p ∂μ → ∫ ‖g‖ ^ p ∂μ`.

This module develops the quantitative power-remainder inequality, the Brezis–Lieb missing-term
theorem, the Riesz–Scheffé `Lᵖ` norm-convergence criteria under both almost-everywhere convergence
and convergence in measure, and the translation-bubble sharpness witness on `(ℝ, volume)` for
arbitrary measure spaces `(α, μ)` and seminormed groups `E`:

1. **Uniform quantitative power remainder inequality** (`MeasureTheory.powerRemainderConst`,
   `MeasureTheory.abs_norm_add_rpow_sub_le`, `MeasureTheory.exists_power_remainder_bound`): for any
   seminormed group `E`, `0 < p`, and `0 < ε`, the explicit nonnegative constant
   `powerRemainderConst p ε` satisfies
   `|‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + powerRemainderConst p ε * ‖b‖ ^ p` uniformly in `a, b`.
2. **The Brezis–Lieb missing-term theorem**
   (`MeasureTheory.eventually_memLp_of_eventually_eLpNorm_le`,
   `MeasureTheory.eventually_integrable_brezis_lieb_remainder`,
   `MeasureTheory.tendsto_lintegral_ofReal_abs_rpow_sub`,
   `MeasureTheory.tendsto_integral_abs_norm_rpow_sub`,
   `MeasureTheory.tendsto_integral_norm_rpow_sub`,
   `MeasureTheory.tendsto_eLpNorm_toReal_rpow_sub`, and companion `ℝ≥0` and `0 < q : ℝ` forms):
   for `0 < p < ∞` (`p ≠ 0`, `p ≠ ∞`), a countably generated filter `l` (including `l = ⊥`),
   `μ`-a.e. strongly measurable `f i`, `g ∈ Lᵖ(μ)`, `f i → g` `μ`-almost everywhere, and
   `eLpNorm (f i) p μ` eventually bounded, all `p`-th power integrands are eventually Bochner
   integrable and the missing-term remainder tends to `0` in both `lintegral` and `integral`.
3. **Riesz–Scheffé `Lᵖ` norm-convergence criteria**
   (`MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_sub`,
   `MeasureTheory.tendsto_eLpNorm_sub_iff_of_ae`,
   `MeasureTheory.tendsto_eLpNorm_sub_iff_of_tendstoInMeasure`): for `0 < p < ∞`, `f i, g ∈ Lᵖ(μ)`,
   and a countably generated filter `l`, under either `μ`-almost-everywhere convergence or
   `TendstoInMeasure μ f l g`, `eLpNorm (f i - g) p μ → 0` iff `eLpNorm (f i) p μ → eLpNorm g p μ`.
4. **Translation-bubble sharpness witness and `L^∞` failure** (`MeasureTheory.brezisLiebBubbleBase`,
   `MeasureTheory.brezisLiebBubbleSeq`, `MeasureTheory.tendsto_brezisLiebBubbleSeq`,
   `MeasureTheory.integral_abs_brezisLiebBubbleSeq_rpow_sub_eq`,
   `MeasureTheory.not_tendsto_eLpNorm_brezisLiebBubbleSeq_sub_top`): on `(ℝ, volume)`,
   `f_n = 1_{[0, 1]} + 1_{[n + 2, n + 3]}` converges pointwise everywhere to `f = 1_{[0, 1]}` with
   missing-term decomposition `2 - 1 = 1` for `0 < p < ∞`, while at `p = ∞` it satisfies
   `‖f_n‖_{L^∞} = 1 = ‖f‖_{L^∞}` yet `‖f_n - f‖_{L^∞} = 1 ↛ 0`.

## Main declarations

* `MeasureTheory.powerRemainderConst`, `MeasureTheory.powerRemainderConst_def`,
  `MeasureTheory.powerRemainderConst_of_le_one`, `MeasureTheory.powerRemainderConst_of_nonpos`,
  `MeasureTheory.powerRemainderConst_of_gt_one`, `MeasureTheory.powerRemainderConst_nonneg`,
  `MeasureTheory.abs_norm_add_rpow_sub_le`, `MeasureTheory.exists_power_remainder_bound`.
* `MeasureTheory.eventually_memLp_of_eventually_eLpNorm_le`,
  `MeasureTheory.integrable_norm_rpow_of_memLp`,
  `MeasureTheory.eventually_integrable_norm_rpow_of_eLpNorm_le`,
  `MeasureTheory.eventually_integrable_norm_sub_rpow_of_eLpNorm_le`,
  `MeasureTheory.eventually_integrable_brezis_lieb_remainder`.
* `MeasureTheory.tendsto_integral_abs_norm_rpow_sub`,
  `MeasureTheory.tendsto_lintegral_ofReal_abs_rpow_sub`,
  `MeasureTheory.tendsto_integral_norm_rpow_sub`,
  `MeasureTheory.tendsto_eLpNorm_toReal_rpow_sub`,
  `MeasureTheory.tendsto_integral_abs_norm_rpow_sub_of_nnreal`,
  `MeasureTheory.tendsto_integral_norm_rpow_sub_of_nnreal`,
  `MeasureTheory.tendsto_integral_abs_norm_rpow_sub_ofReal`,
  `MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal`.
* `MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_sub`,
  `MeasureTheory.tendsto_eLpNorm_sub_iff_of_ae`,
  `MeasureTheory.tendsto_eLpNorm_sub_iff_of_tendstoInMeasure`.
* `MeasureTheory.brezisLiebBubbleBase`, `MeasureTheory.brezisLiebBubbleBase_def`,
  `MeasureTheory.brezisLiebBubbleBase_apply`, `MeasureTheory.brezisLiebBubbleSeq`,
  `MeasureTheory.brezisLiebBubbleSeq_def`, `MeasureTheory.brezisLiebBubbleSeq_apply`,
  `MeasureTheory.brezisLiebBubbleSeq_sub_base`, `MeasureTheory.tendsto_brezisLiebBubbleSeq`,
  `MeasureTheory.integrable_abs_brezisLiebBubbleBase_rpow`,
  `MeasureTheory.integrable_abs_brezisLiebBubbleSeq_sub_rpow`,
  `MeasureTheory.integrable_abs_brezisLiebBubbleSeq_rpow`,
  `MeasureTheory.integral_abs_brezisLiebBubbleBase_rpow`,
  `MeasureTheory.integral_abs_brezisLiebBubbleSeq_sub_rpow`,
  `MeasureTheory.integral_abs_brezisLiebBubbleSeq_rpow`,
  `MeasureTheory.integral_abs_brezisLiebBubbleSeq_rpow_sub_eq`,
  `MeasureTheory.eLpNorm_brezisLiebBubbleBase_top`, `MeasureTheory.memLp_brezisLiebBubbleBase_top`,
  `MeasureTheory.eLpNorm_brezisLiebBubbleSeq_sub_top`,
  `MeasureTheory.eLpNorm_brezisLiebBubbleSeq_top`,
  `MeasureTheory.memLp_brezisLiebBubbleSeq_top`,
  `MeasureTheory.not_tendsto_eLpNorm_brezisLiebBubbleSeq_sub_top`.

## References

* Sekhar Ghosh, Vishvesh Kumar, Michael Ruzhansky, *Best constants in subelliptic fractional
  Sobolev and Gagliardo-Nirenberg inequalities and ground states on stratified Lie groups*,
  arXiv:2306.07657 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Uniform quantitative power remainder inequality -/

section PowerRemainder

/-- Explicit nonnegative constant in the uniform quantitative `p`-th power remainder inequality
`|‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + powerRemainderConst p ε * ‖b‖ ^ p`: equal to `1` when
`p ≤ 1` or `ε ≤ 0`, and to `p * 2 ^ (p - 1) + ((p - 1) / ε) ^ (p - 1) * (2 ^ (p - 1)) ^ p` when
`1 < p` and `0 < ε`. -/
def powerRemainderConst (p ε : ℝ) : ℝ :=
  if p ≤ 1 ∨ ε ≤ 0 then 1
  else p * (2 : ℝ) ^ (p - 1) + ((p - 1) / ε) ^ (p - 1) * ((2 : ℝ) ^ (p - 1)) ^ p

/-- Unfolded formula for `powerRemainderConst p ε`. -/
theorem powerRemainderConst_def (p ε : ℝ) :
    powerRemainderConst p ε =
      if p ≤ 1 ∨ ε ≤ 0 then 1
      else p * (2 : ℝ) ^ (p - 1) + ((p - 1) / ε) ^ (p - 1) * ((2 : ℝ) ^ (p - 1)) ^ p := by rfl

/-- For `p ≤ 1`, `powerRemainderConst p ε` equals `1`. -/
@[simp, grind =]
theorem powerRemainderConst_of_le_one {p : ℝ} (hp : p ≤ 1) (ε : ℝ) :
    powerRemainderConst p ε = 1 :=
  ite_eq_left (Or.inl hp)

/-- For `ε ≤ 0`, `powerRemainderConst p ε` equals `1`. -/
@[simp, grind =]
theorem powerRemainderConst_of_nonpos (p : ℝ) {ε : ℝ} (hε : ε ≤ 0) :
    powerRemainderConst p ε = 1 :=
  ite_eq_left (Or.inr hε)

/-- For `1 < p` and `0 < ε`, `powerRemainderConst p ε` expands to the Young-absorption formula. -/
theorem powerRemainderConst_of_gt_one {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    powerRemainderConst p ε =
      p * (2 : ℝ) ^ (p - 1) + ((p - 1) / ε) ^ (p - 1) * ((2 : ℝ) ^ (p - 1)) ^ p :=
  ite_eq_right (by push Not; exact ⟨hp, hε⟩)

/-- `powerRemainderConst p ε` is nonnegative for all real parameters `p` and `ε`. -/
theorem powerRemainderConst_nonneg (p ε : ℝ) : 0 ≤ powerRemainderConst p ε := by
  rw [powerRemainderConst_def]
  split_ifs with h
  · positivity
  · push Not at h
    have : 0 ≤ p - 1 := by linarith [h.1]
    have : 0 ≤ p := by linarith [h.1]
    have : 0 < ε := h.2
    positivity

private lemma abs_rpow_sub_rpow_le_mul_max_rpow_sub_one {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 1 ≤ p) : |x ^ p - y ^ p| ≤ p * |x - y| * max x y ^ (p - 1) := by
  have hsub : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hp0 : 0 ≤ p := by linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ ↦ t ^ p)
    (f' := fun t : ℝ ↦ p * t ^ (p - 1)) (s := Icc (min x y) (max x y))
    (C := p * max x y ^ (p - 1))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := le_trans (le_min hx hy) ht.1
      rw [Real.norm_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg ht0 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2 hsub) hp0)
    (convex_Icc _ _) ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  simp only [Real.norm_eq_abs] at h
  rw [abs_sub_comm y x, abs_sub_comm (y ^ p) (x ^ p)] at h
  linarith

private lemma mul_rpow_sub_one_le {u v p ε : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 1 < p) (hε : 0 < ε) :
    p * (2 : ℝ) ^ (p - 1) * (u ^ (p - 1) * v) ≤
      ε * u ^ p + (((p - 1) / ε) ^ (p - 1) * ((2 : ℝ) ^ (p - 1)) ^ p) * v ^ p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  have hq : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by field_simp [hp1.ne', hp0.ne']; ring⟩
  set A := (ε * (p / (p - 1))) ^ ((p - 1) / p) * u ^ (p - 1)
  set B := (ε * (p / (p - 1))) ^ (-((p - 1) / p)) * (p * (2 : ℝ) ^ (p - 1) * v)
  have hεp : 0 < ε * (p / (p - 1)) := by positivity
  have hyoung := Real.young_inequality_of_nonneg (by positivity : 0 ≤ A) (by positivity : 0 ≤ B)
    hq.symm
  have hAB : A * B = p * (2 : ℝ) ^ (p - 1) * (u ^ (p - 1) * v) := by
    dsimp [A, B]
    have hmul :
        (ε * (p / (p - 1))) ^ ((p - 1) / p) * (ε * (p / (p - 1))) ^ (-((p - 1) / p)) = 1 := by
      rw [← Real.rpow_add hεp, add_neg_cancel, Real.rpow_zero]
    calc (ε * (p / (p - 1))) ^ ((p - 1) / p) * u ^ (p - 1) *
          ((ε * (p / (p - 1))) ^ (-((p - 1) / p)) * (p * (2 : ℝ) ^ (p - 1) * v))
        = ((ε * (p / (p - 1))) ^ ((p - 1) / p) * (ε * (p / (p - 1))) ^ (-((p - 1) / p))) *
          (p * (2 : ℝ) ^ (p - 1) * (u ^ (p - 1) * v)) := by ring
      _ = p * (2 : ℝ) ^ (p - 1) * (u ^ (p - 1) * v) := by rw [hmul, one_mul]
  have hAp : A ^ (p / (p - 1)) / (p / (p - 1)) = ε * u ^ p := by
    dsimp [A]
    have he1 : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hp1.ne']
    have he2 : (p - 1) * (p / (p - 1)) = p := by field_simp [hp1.ne']
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hεp.le, ← Real.rpow_mul hu, he1, he2, Real.rpow_one]
    field_simp [hp0.ne', hp1.ne']
  have hBp : B ^ p / p = (((p - 1) / ε) ^ (p - 1) * ((2 : ℝ) ^ (p - 1)) ^ p) * v ^ p := by
    dsimp [B]
    have h2 : 0 ≤ p * (2 : ℝ) ^ (p - 1) := by positivity
    have he3 : -((p - 1) / p) * p = -(p - 1) := by field_simp [hp0.ne']
    rw [Real.mul_rpow (by positivity) (mul_nonneg h2 hv),
      Real.mul_rpow h2 hv, Real.mul_rpow hp0.le (by positivity),
      ← Real.rpow_mul hεp.le, he3, Real.rpow_neg hεp.le, ← Real.inv_rpow hεp.le]
    have hinv : (ε * (p / (p - 1)))⁻¹ = ((p - 1) / ε) * p⁻¹ := by
      field_simp [hε.ne', hp0.ne', hp1.ne']
    rw [hinv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hp0.le]
    have hp_pow : p ^ p = p ^ (p - 1) * p := by
      rw [← Real.rpow_add_one hp0.ne', sub_add_cancel]
    have hp_pos : p ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
    calc ((p - 1) / ε) ^ (p - 1) * (p ^ (p - 1))⁻¹ * (p ^ p * ((2 : ℝ) ^ (p - 1)) ^ p * v ^ p) / p
        = ((p - 1) / ε) ^ (p - 1) * ((p ^ (p - 1))⁻¹ * (p ^ (p - 1) * p) / p) *
            (((2 : ℝ) ^ (p - 1)) ^ p * v ^ p) := by rw [hp_pow]; ring
      _ = (((p - 1) / ε) ^ (p - 1) * ((2 : ℝ) ^ (p - 1)) ^ p) * v ^ p := by
        rw [inv_mul_cancel_left₀ hp_pos, div_self hp0.ne', mul_one, mul_assoc]
  linarith [hyoung]

/-- **Uniform quantitative power remainder inequality** with explicit constant
`powerRemainderConst p ε`: for any seminormed group `E`, `0 < p`, `0 < ε`, and `a, b : E`,
`|‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + powerRemainderConst p ε * ‖b‖ ^ p`. -/
theorem abs_norm_add_rpow_sub_le {E : Type*} [SeminormedAddCommGroup E] {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (a b : E) :
    |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + powerRemainderConst p ε * ‖b‖ ^ p := by
  have hu : 0 ≤ ‖a‖ := norm_nonneg a
  have hv : 0 ≤ ‖b‖ := norm_nonneg b
  have hab : 0 ≤ ‖a + b‖ := norm_nonneg (a + b)
  have hdiff : |‖a + b‖ - ‖a‖| ≤ ‖b‖ := (abs_norm_sub_norm_le (a + b) a).trans_eq (by simp)
  rcases le_or_gt p 1 with hp1 | hp1
  · rw [powerRemainderConst_of_le_one hp1, one_mul]
    have hholder := Real.abs_rpow_sub_rpow_le hab hu hp.le hp1
    have hpow : |‖a + b‖ - ‖a‖| ^ p ≤ ‖b‖ ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hdiff hp.le
    linarith [mul_nonneg hε.le (Real.rpow_nonneg hu p)]
  · rw [powerRemainderConst_of_gt_one hp1 hε]
    have hsub : 0 ≤ p - 1 := by linarith
    have hmvt := abs_rpow_sub_rpow_le_mul_max_rpow_sub_one hab hu hp1.le
    have hmax_pow : max ‖a + b‖ ‖a‖ ^ (p - 1) ≤ (‖a‖ + ‖b‖) ^ (p - 1) :=
      Real.rpow_le_rpow (le_trans hab (le_max_left _ _))
        (max_le (norm_add_le a b) (le_add_of_nonneg_right hv)) hsub
    have hstep1 : p * |‖a + b‖ - ‖a‖| * max ‖a + b‖ ‖a‖ ^ (p - 1) ≤
        p * ‖b‖ * (‖a‖ + ‖b‖) ^ (p - 1) := by gcongr
    have hstep2 : (‖a‖ + ‖b‖) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ (p - 1) + ‖b‖ ^ (p - 1)) := by
      have h := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (‖a‖₊ : ℝ≥0∞) (‖b‖₊ : ℝ≥0∞) hsub
      simp only [← ENNReal.coe_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_rpow_of_nonneg _ hsub,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
      exact_mod_cast h
    have hb_pow : ‖b‖ ^ (p - 1) * ‖b‖ = ‖b‖ ^ p := by
      rcases hv.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp.ne', mul_zero]
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hstep3 : p * ‖b‖ * (‖a‖ + ‖b‖) ^ (p - 1) ≤
        p * (2 : ℝ) ^ (p - 1) * (‖a‖ ^ (p - 1) * ‖b‖) + p * (2 : ℝ) ^ (p - 1) * ‖b‖ ^ p :=
      calc p * ‖b‖ * (‖a‖ + ‖b‖) ^ (p - 1)
          ≤ p * ‖b‖ * ((2 : ℝ) ^ (p - 1) * (‖a‖ ^ (p - 1) + ‖b‖ ^ (p - 1))) := by gcongr
        _ = p * (2 : ℝ) ^ (p - 1) * (‖a‖ ^ (p - 1) * ‖b‖) +
            p * (2 : ℝ) ^ (p - 1) * (‖b‖ ^ (p - 1) * ‖b‖) := by ring
        _ = p * (2 : ℝ) ^ (p - 1) * (‖a‖ ^ (p - 1) * ‖b‖) +
            p * (2 : ℝ) ^ (p - 1) * ‖b‖ ^ p := by rw [hb_pow]
    linarith [mul_rpow_sub_one_le hu hv hp1 hε]

/-- **Uniform quantitative power remainder inequality.** For any seminormed group `E`, `0 < p`,
and `0 < ε`, there exists a constant `C ≥ 0` depending only on `p` and `ε` such that
`|‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p` for all `a, b : E`. -/
theorem exists_power_remainder_bound {E : Type*} [SeminormedAddCommGroup E] {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E, |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p :=
  ⟨powerRemainderConst p ε, powerRemainderConst_nonneg p ε, abs_norm_add_rpow_sub_le hp hε⟩

end PowerRemainder

/-! ### 2. Seminormed-group `Lᵖ` helpers and the Brezis–Lieb missing-term theorem -/

section SeminormLpHelpers

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [SeminormedAddCommGroup E]
  {f g : α → E} {p : ℝ≥0∞}

private lemma eLpNorm_norm_seminorm (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ‖f x‖) p μ = eLpNorm f p μ :=
  eLpNorm_congr_eNorm_ae hf.norm hf <| .of_forall fun _ ↦ by
    rw [Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]

private lemma memLp_norm_seminorm (hf : MemLp f p μ) :
    MemLp (fun x ↦ ‖f x‖) p μ :=
  memLp_iff.mpr <| (inhmgELpNorm_mono_eNorm hf.aestronglyMeasurable.norm fun _ ↦ by
    rw [Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]).trans_lt (memLp_iff.mp hf)

private lemma eLpNorm_neg_seminorm (f : α → E) (p : ℝ≥0∞) :
    eLpNorm (-f) p μ = eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_congr_eNorm_ae hf.neg hf (.of_forall fun _ ↦ by simp)
  · have hnf : ¬ AEStronglyMeasurable (-f) μ := fun h ↦ hf (by simpa using h.neg)
    rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hnf]

private lemma eLpNorm_sub_le_seminorm (f g : α → E) (p : ℝ≥0∞) :
    eLpNorm (f - g) p μ ≤ p.LpAddConst * (eLpNorm f p μ + eLpNorm g p μ) := by
  simpa only [sub_eq_add_neg, eLpNorm_neg_seminorm] using eLpNorm_add_le' (f := f) (g := -g) p

private lemma memLp_sub_seminorm (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (f - g) p μ := by
  rw [sub_eq_add_neg]
  refine hf.add (memLp_iff.mpr ?_)
  exact (inhmgELpNorm_mono_eNorm hg.aestronglyMeasurable.neg fun _ ↦ by simp).trans_lt
    (memLp_iff.mp hg)

/-- For a seminormed-group-valued function `f ∈ Lᵖ(μ)` with `0 < p < ∞`, the real norm power
`x ↦ ‖f x‖ ^ p.toReal` is Bochner integrable with respect to `μ`. -/
theorem integrable_norm_rpow_of_memLp (hf : MemLp f p μ) (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) :
    Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ := by
  simpa only [norm_norm] using (memLp_norm_seminorm hf).integrable_norm_rpow hp₀ hp_top

private lemma integral_norm_rpow_eq_eLpNorm_toReal_rpow (hf : MemLp f p μ) (hp₀ : p ≠ 0)
    (hp_top : p ≠ ∞) :
    (∫ x, ‖f x‖ ^ p.toReal ∂μ) = (eLpNorm f p μ).toReal ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hlp := lpNorm_eq_integral_norm_rpow_toReal hp₀ hp_top
    (memLp_norm_seminorm hf).aestronglyMeasurable
  simp only [norm_norm, ← toReal_eLpNorm, eLpNorm_norm_seminorm hf.aestronglyMeasurable] at hlp
  have hint_nn : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hlp, ← Real.rpow_mul hint_nn, inv_mul_cancel₀ hpos.ne', Real.rpow_one]

private lemma ofReal_toReal_rpow_inv_eq_eLpNorm (hf : MemLp f p μ) (hp₀ : p ≠ 0)
    (hp_top : p ≠ ∞) :
    ENNReal.ofReal ((eLpNorm f p μ).toReal ^ p.toReal) ^ p.toReal⁻¹ = eLpNorm f p μ := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hpos.le,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hpos.ne', ENNReal.rpow_one]

end SeminormLpHelpers

section BrezisLieb

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} [SeminormedAddCommGroup E]
  {l : Filter ι} {f : ι → α → E} {g : α → E} {p : ℝ≥0∞}

/-- If `eLpNorm (f i) p μ` is eventually bounded by a finite extended-nonnegative constant `M < ∞`
along `l` for `p ≠ 0`, then `f i` eventually belongs to `Lᵖ(μ)`. -/
theorem eventually_memLp_of_eventually_eLpNorm_le (hp₀ : p ≠ 0)
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    ∀ᶠ i in l, MemLp (f i) p μ :=
  let ⟨_, hM, hle⟩ := hbdd
  hle.mono fun _ hi ↦ (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hi.trans_lt hM)

/-- Under an eventual finite `Lᵖ(μ)` bound (`0 < p < ∞`), `x ↦ ‖f i x‖ ^ p.toReal` is eventually
Bochner integrable along `l`. -/
theorem eventually_integrable_norm_rpow_of_eLpNorm_le
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    ∀ᶠ i in l, Integrable (fun x ↦ ‖f i x‖ ^ p.toReal) μ :=
  (eventually_memLp_of_eventually_eLpNorm_le hp₀ hbdd).mono fun _ hfi ↦
    integrable_norm_rpow_of_memLp hfi hp₀ hp_top

/-- Under `g ∈ Lᵖ(μ)` and an eventual finite `Lᵖ(μ)` bound on `f i` (`0 < p < ∞`), the difference
power `x ↦ ‖f i x - g x‖ ^ p.toReal` is eventually Bochner integrable along `l`. -/
theorem eventually_integrable_norm_sub_rpow_of_eLpNorm_le
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hg : MemLp g p μ)
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    ∀ᶠ i in l, Integrable (fun x ↦ ‖f i x - g x‖ ^ p.toReal) μ :=
  (eventually_memLp_of_eventually_eLpNorm_le hp₀ hbdd).mono fun _ hfi ↦ by
    simpa only [Pi.sub_apply] using
      integrable_norm_rpow_of_memLp (memLp_sub_seminorm hfi hg) hp₀ hp_top

/-- Under `g ∈ Lᵖ(μ)` and an eventual finite `Lᵖ(μ)` bound on `f i` (`0 < p < ∞`), the Brezis–Lieb
remainder `x ↦ |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal|` is eventually
Bochner integrable along `l` (guarding Bochner's integral against non-integrable default zero). -/
theorem eventually_integrable_brezis_lieb_remainder
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hg : MemLp g p μ)
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    ∀ᶠ i in l,
      Integrable
        (fun x ↦ |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal|) μ := by
  filter_upwards [eventually_integrable_norm_rpow_of_eLpNorm_le hp₀ hp_top hbdd,
    eventually_integrable_norm_sub_rpow_of_eLpNorm_le hp₀ hp_top hg hbdd] with _ h1 h2
  exact ((h1.sub h2).sub (integrable_norm_rpow_of_memLp hg hp₀ hp_top)).norm

/-- **The Brezis–Lieb missing-term theorem (`L¹` Bochner remainder form).** Let `(α, μ)` be an
arbitrary measure space, `E` a seminormed additive commutative group, `0 < p < ∞` (`p ≠ 0`,
`p ≠ ∞`), and `l` a countably generated filter on `ι`. If each `f i` is `μ`-almost everywhere
strongly measurable, `g ∈ Lᵖ(μ)`, `f i x → g x` for `μ`-almost every `x` along `l`, and
`eLpNorm (f i) p μ` is eventually bounded by some `M < ∞` along `l`, then
`∫ x, |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ → 0` along `l`. -/
theorem tendsto_integral_abs_norm_rpow_sub [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g p μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    Tendsto (fun i ↦ ∫ x, |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ)
      l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rcases hbdd with ⟨M, hM, hle⟩
  have hfi_lp : ∀ᶠ i in l, MemLp (f i) p μ :=
    hle.mono fun _ hi ↦ (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hi.trans_lt hM)
  set K : ℝ≥0∞ := p.LpAddConst * (M + eLpNorm g p μ)
  have hK_lt : K < ∞ :=
    ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p) (ENNReal.add_lt_top.2 ⟨hM, hg.eLpNorm_lt_top⟩)
  set B : ℝ := K.toReal ^ p.toReal + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ K.toReal ^ p.toReal := Real.rpow_nonneg ENNReal.toReal_nonneg _
    linarith
  have hsub_int_le : ∀ᶠ i in l, ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ ≤ B := by
    filter_upwards [hle, hfi_lp] with i hi hfi
    have hsub_lp : MemLp (f i - g) p μ := memLp_sub_seminorm hfi hg
    have hint_eq := integral_norm_rpow_eq_eLpNorm_toReal_rpow hsub_lp hp₀ hp_top
    simp only [Pi.sub_apply] at hint_eq
    rw [hint_eq]
    have hle_K : eLpNorm (f i - g) p μ ≤ K :=
      (eLpNorm_sub_le_seminorm (f i) g p).trans
        (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) zero_le)
    have hrpow : (eLpNorm (f i - g) p μ).toReal ^ p.toReal ≤ K.toReal ^ p.toReal :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hK_lt.ne hle_K) hpos.le
    dsimp [B]; linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε : ℝ := η / (2 * B)
  have hε : 0 < ε := div_pos hη (mul_pos zero_lt_two hB_pos)
  set C : ℝ := powerRemainderConst p.toReal ε
  have hC0 : 0 ≤ C := powerRemainderConst_nonneg p.toReal ε
  let W : ι → α → ℝ := fun i x ↦
    max (|‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| -
      ε * ‖f i x - g x‖ ^ p.toReal) 0
  have hW_meas : ∀ i, AEStronglyMeasurable (W i) μ := fun i ↦ by
    have hm1 := ((hf_meas i).norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable
    have hm2 := (((hf_meas i).sub hg.aestronglyMeasurable).norm.aemeasurable.pow_const
      p.toReal).aestronglyMeasurable
    have hm3 := (hg.aestronglyMeasurable.norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable
    exact (((hm1.sub hm2).sub hm3).norm.sub (hm2.const_mul ε)).sup aestronglyMeasurable_const
  have hW_le : ∀ i x, ‖W i x‖ ≤ (1 + C) * ‖g x‖ ^ p.toReal := fun i x ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
    have hrem := abs_norm_add_rpow_sub_le hpos hε (f i x - g x) (g x)
    rw [sub_add_cancel] at hrem
    have htri : |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ≤
        |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal| + ‖g x‖ ^ p.toReal :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    linarith
  have hbound_int : Integrable (fun x ↦ (1 + C) * ‖g x‖ ^ p.toReal) μ :=
    (integrable_norm_rpow_of_memLp hg hp₀ hp_top).const_mul (1 + C)
  have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ W i x) l (𝓝 0) := by
    filter_upwards [hae] with x hx
    have hsub0 : Tendsto (fun i ↦ ‖f i x - g x‖) l (𝓝 0) := by
      simpa using (hx.sub_const (g x)).norm
    have hsub_p : Tendsto (fun i ↦ ‖f i x - g x‖ ^ p.toReal) l (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hpos.ne'] using
        (Real.continuousAt_rpow_const 0 p.toReal (Or.inr hpos.le)).tendsto.comp hsub0
    have hfx_p : Tendsto (fun i ↦ ‖f i x‖ ^ p.toReal) l (𝓝 (‖g x‖ ^ p.toReal)) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const ‖g x‖ p.toReal (Or.inr hpos.le)).tendsto.comp hx.norm
    have hrem0 : Tendsto
        (fun i ↦ |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal|) l (𝓝 0) := by
      simpa using ((hfx_p.sub hsub_p).sub_const (‖g x‖ ^ p.toReal)).abs
    simpa [W] using (hrem0.sub (hsub_p.const_mul ε)).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hW_int_lim : Tendsto (fun i ↦ ∫ x, W i x ∂μ) l (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (1 + C) * ‖g x‖ ^ p.toReal)
      (.of_forall hW_meas) (.of_forall fun i ↦ .of_forall (hW_le i)) hbound_int hW_ae
  filter_upwards [hfi_lp, hsub_int_le,
    hW_int_lim.eventually (gt_mem_nhds (half_pos hη))] with i hfi hsub_le hWi
  have h2_base : Integrable (fun x ↦ ‖f i x - g x‖ ^ p.toReal) μ := by
    simpa only [Pi.sub_apply] using
      integrable_norm_rpow_of_memLp (memLp_sub_seminorm hfi hg) hp₀ hp_top
  have hrem_int :
      Integrable (fun x ↦ |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal|) μ :=
    (((integrable_norm_rpow_of_memLp hfi hp₀ hp_top).sub h2_base).sub
      (integrable_norm_rpow_of_memLp hg hp₀ hp_top)).norm
  have hWi_int : Integrable (W i) μ := hbound_int.mono' (hW_meas i) (.of_forall (hW_le i))
  have hsub_int : Integrable (fun x ↦ ε * ‖f i x - g x‖ ^ p.toReal) μ := h2_base.const_mul ε
  have hint_le : ∫ x, |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ ≤
      (∫ x, W i x ∂μ) + ε * ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ := by
    rw [← integral_const_mul, ← integral_add hWi_int hsub_int]
    exact integral_mono hrem_int (hWi_int.add hsub_int) fun x ↦ by
      linarith [le_max_left (|‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| -
        ε * ‖f i x - g x‖ ^ p.toReal) 0]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hmul : ε * ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left hsub_le hε.le).trans_eq (by dsimp [ε]; field_simp [hB_pos.ne'])
  linarith

/-- **The Brezis–Lieb missing-term theorem (lower-integral `lintegral` form).** Under the
hypotheses of `tendsto_integral_abs_norm_rpow_sub`, the extended-nonnegative lower integral
`∫⁻ x, ENNReal.ofReal |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ`
converges to `0` along `l`. -/
theorem tendsto_lintegral_ofReal_abs_rpow_sub [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g p μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    Tendsto (fun i ↦ ∫⁻ x,
      ENNReal.ofReal |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ)
      l (𝓝 0) := by
  have hint := tendsto_integral_abs_norm_rpow_sub hp₀ hp_top hf_meas hg hae hbdd
  have hofReal : Tendsto (fun i ↦ ENNReal.ofReal
      (∫ x, |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ)) l (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint
  refine hofReal.congr' ?_
  filter_upwards [eventually_integrable_brezis_lieb_remainder hp₀ hp_top hg hbdd] with _ hrem
  exact ofReal_integral_eq_lintegral_ofReal hrem (.of_forall fun _ ↦ abs_nonneg _)

/-- **The Brezis–Lieb missing-term theorem (difference of `p`-th power integrals).** Under the
hypotheses of `tendsto_integral_abs_norm_rpow_sub`,
`(∫ x, ‖f i x‖ ^ p.toReal ∂μ) - ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ → ∫ x, ‖g x‖ ^ p.toReal ∂μ`
along `l`. -/
theorem tendsto_integral_norm_rpow_sub [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g p μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    Tendsto (fun i ↦ (∫ x, ‖f i x‖ ^ p.toReal ∂μ) - ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ)
      l (𝓝 (∫ x, ‖g x‖ ^ p.toReal ∂μ)) := by
  have habs := tendsto_integral_abs_norm_rpow_sub hp₀ hp_top hf_meas hg hae hbdd
  have hdiff : Tendsto (fun i ↦
      ((∫ x, ‖f i x‖ ^ p.toReal ∂μ) - ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ) -
        ∫ x, ‖g x‖ ^ p.toReal ∂μ) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ habs
    filter_upwards [eventually_integrable_norm_rpow_of_eLpNorm_le hp₀ hp_top hbdd,
      eventually_integrable_norm_sub_rpow_of_eLpNorm_le hp₀ hp_top hg hbdd] with i h1 h2
    have h3 := integrable_norm_rpow_of_memLp hg hp₀ hp_top
    have hsub12 :
        Integrable (fun x ↦ ‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal) μ := h1.sub h2
    rw [← integral_sub h1 h2, ← integral_sub hsub12 h3, Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  simpa using hdiff.add_const (∫ x, ‖g x‖ ^ p.toReal ∂μ)

/-- **The Brezis–Lieb missing-term theorem (`eLpNorm` `p`-th power difference form).** Under the
hypotheses of `tendsto_integral_abs_norm_rpow_sub`,
`(eLpNorm (f i) p μ).toReal ^ p.toReal - (eLpNorm (f i - g) p μ).toReal ^ p.toReal` tends to
`(eLpNorm g p μ).toReal ^ p.toReal` along `l`. -/
theorem tendsto_eLpNorm_toReal_rpow_sub [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g p μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    Tendsto (fun i ↦ (eLpNorm (f i) p μ).toReal ^ p.toReal -
        (eLpNorm (f i - g) p μ).toReal ^ p.toReal)
      l (𝓝 ((eLpNorm g p μ).toReal ^ p.toReal)) := by
  have hint := tendsto_integral_norm_rpow_sub hp₀ hp_top hf_meas hg hae hbdd
  rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow hg hp₀ hp_top] at hint
  refine hint.congr' ?_
  filter_upwards [eventually_memLp_of_eventually_eLpNorm_le hp₀ hbdd] with i hfi
  have h1 := integral_norm_rpow_eq_eLpNorm_toReal_rpow hfi hp₀ hp_top
  have h2 := integral_norm_rpow_eq_eLpNorm_toReal_rpow (memLp_sub_seminorm hfi hg) hp₀ hp_top
  simp only [Pi.sub_apply] at h2
  rw [h1, h2]

private lemma exists_lt_top_of_nnreal_bound
    (hbdd : ∃ M : ℝ≥0, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M :=
  let ⟨M, hM⟩ := hbdd; ⟨M, ENNReal.coe_lt_top, hM⟩

/-- Companion to `tendsto_integral_abs_norm_rpow_sub` with an `ℝ≥0` norm bound `M : ℝ≥0`. -/
theorem tendsto_integral_abs_norm_rpow_sub_of_nnreal [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g p μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M : ℝ≥0, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    Tendsto (fun i ↦ ∫ x, |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ)
      l (𝓝 0) :=
  tendsto_integral_abs_norm_rpow_sub hp₀ hp_top hf_meas hg hae
    (exists_lt_top_of_nnreal_bound hbdd)

/-- Companion to `tendsto_integral_norm_rpow_sub` with an `ℝ≥0` norm bound `M : ℝ≥0`. -/
theorem tendsto_integral_norm_rpow_sub_of_nnreal [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g p μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M : ℝ≥0, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M) :
    Tendsto (fun i ↦ (∫ x, ‖f i x‖ ^ p.toReal ∂μ) - ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ)
      l (𝓝 (∫ x, ‖g x‖ ^ p.toReal ∂μ)) :=
  tendsto_integral_norm_rpow_sub hp₀ hp_top hf_meas hg hae
    (exists_lt_top_of_nnreal_bound hbdd)

/-- Real-exponent companion (`0 < q : ℝ`) to `tendsto_integral_abs_norm_rpow_sub`. -/
theorem tendsto_integral_abs_norm_rpow_sub_ofReal [l.IsCountablyGenerated]
    {q : ℝ} (hq : 0 < q) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) (ENNReal.ofReal q) μ ≤ M) :
    Tendsto (fun i ↦ ∫ x, |‖f i x‖ ^ q - ‖f i x - g x‖ ^ q - ‖g x‖ ^ q| ∂μ) l (𝓝 0) := by
  simpa only [ENNReal.toReal_ofReal hq.le] using
    tendsto_integral_abs_norm_rpow_sub (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
      hf_meas hg hae hbdd

/-- Real-exponent companion (`0 < q : ℝ`) to `tendsto_integral_norm_rpow_sub`. -/
theorem tendsto_integral_norm_rpow_sub_ofReal [l.IsCountablyGenerated]
    {q : ℝ} (hq : 0 < q) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) (ENNReal.ofReal q) μ ≤ M) :
    Tendsto (fun i ↦ (∫ x, ‖f i x‖ ^ q ∂μ) - ∫ x, ‖f i x - g x‖ ^ q ∂μ)
      l (𝓝 (∫ x, ‖g x‖ ^ q ∂μ)) := by
  simpa only [ENNReal.toReal_ofReal hq.le] using
    tendsto_integral_norm_rpow_sub (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
      hf_meas hg hae hbdd

/-! ### 3. Riesz–Scheffé `Lᵖ` norm-convergence criteria -/

/-- For `0 < p < ∞` (`p ≠ 0`, `p ≠ ∞`), `f i, g ∈ Lᵖ(μ)`, and any filter `l`, convergence in `Lᵖ`
seminorm `eLpNorm (f i - g) p μ → 0` implies `eLpNorm (f i) p μ → eLpNorm g p μ` (covering both
`0 < p < 1` and `1 ≤ p < ∞` via `abs_norm_add_rpow_sub_le`). -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_lp : ∀ i, MemLp (f i) p μ) (hg : MemLp g p μ)
    (hsub : Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 (eLpNorm g p μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hsub_toReal : Tendsto (fun i ↦ (eLpNorm (f i - g) p μ).toReal) l (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub
  have hsub_rpow : Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ) l (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 p.toReal (Or.inr hpos.le)).tendsto.comp hsub_toReal
    rw [Real.zero_rpow hpos.ne'] at hc
    refine hc.congr fun i ↦ ?_
    have h2 :=
      integral_norm_rpow_eq_eLpNorm_toReal_rpow (memLp_sub_seminorm (hf_lp i) hg) hp₀ hp_top
    simpa only [Function.comp_apply, Pi.sub_apply] using h2.symm
  have hint_diff : Tendsto (fun i ↦ (∫ x, ‖f i x‖ ^ p.toReal ∂μ) - ∫ x, ‖g x‖ ^ p.toReal ∂μ)
      l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set Bg : ℝ := (∫ x, ‖g x‖ ^ p.toReal ∂μ) + 1
    have hBg_pos : 0 < Bg := by
      have : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      linarith
    set ε : ℝ := η / (2 * Bg)
    have hε : 0 < ε := div_pos hη (mul_pos zero_lt_two hBg_pos)
    set C : ℝ := powerRemainderConst p.toReal ε
    have hC_pos : 0 < C + 1 := by linarith [powerRemainderConst_nonneg p.toReal ε]
    filter_upwards [hsub_rpow.eventually
      (gt_mem_nhds (div_pos hη (mul_pos zero_lt_two hC_pos)))] with i hi
    have h1 := integrable_norm_rpow_of_memLp (hf_lp i) hp₀ hp_top
    have h2 : Integrable (fun x ↦ ‖f i x - g x‖ ^ p.toReal) μ := by
      simpa only [Pi.sub_apply] using
        integrable_norm_rpow_of_memLp (memLp_sub_seminorm (hf_lp i) hg) hp₀ hp_top
    have h3 := integrable_norm_rpow_of_memLp hg hp₀ hp_top
    rw [Real.dist_eq, sub_zero, ← integral_sub h1 h3]
    have habs_le : |∫ x, (‖f i x‖ ^ p.toReal - ‖g x‖ ^ p.toReal) ∂μ| ≤
        ε * (∫ x, ‖g x‖ ^ p.toReal ∂μ) + C * ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ :=
      calc |∫ x, (‖f i x‖ ^ p.toReal - ‖g x‖ ^ p.toReal) ∂μ|
          ≤ ∫ x, |‖f i x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, (ε * ‖g x‖ ^ p.toReal + C * ‖f i x - g x‖ ^ p.toReal) ∂μ :=
            integral_mono (h1.sub h3).norm ((h3.const_mul ε).add (h2.const_mul C)) fun x ↦ by
              simpa [add_sub_cancel] using abs_norm_add_rpow_sub_le hpos hε (g x) (f i x - g x)
        _ = ε * (∫ x, ‖g x‖ ^ p.toReal ∂μ) + C * ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ := by
            rw [integral_add (h3.const_mul ε) (h2.const_mul C), integral_const_mul,
              integral_const_mul]
    have hlt_Bg : ∫ x, ‖g x‖ ^ p.toReal ∂μ < Bg := by dsimp [Bg]; linarith
    have hεg : ε * (∫ x, ‖g x‖ ^ p.toReal ∂μ) < η / 2 :=
      (mul_lt_mul_of_pos_left hlt_Bg hε).trans_eq (by dsimp [ε]; field_simp [hBg_pos.ne'])
    have hCi : C * (∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ) ≤ η / 2 := by
      have hsub_nn : 0 ≤ ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      calc C * (∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ)
          ≤ (C + 1) * (∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ) := by linarith
        _ ≤ (C + 1) * (η / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hi.le hC_pos.le
        _ = η / 2 := by field_simp [hC_pos.ne']
    linarith
  have hint : Tendsto (fun i ↦ ∫ x, ‖f i x‖ ^ p.toReal ∂μ) l (𝓝 (∫ x, ‖g x‖ ^ p.toReal ∂μ)) := by
    simpa using hint_diff.add_const (∫ x, ‖g x‖ ^ p.toReal ∂μ)
  have hofReal : Tendsto (fun i ↦ ENNReal.ofReal (∫ x, ‖f i x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹) l
      (𝓝 (ENNReal.ofReal (∫ x, ‖g x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹)) :=
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hint).ennrpow_const p.toReal⁻¹
  rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow hg hp₀ hp_top,
    ofReal_toReal_rpow_inv_eq_eLpNorm hg hp₀ hp_top] at hofReal
  refine hofReal.congr fun i ↦ ?_
  rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow (hf_lp i) hp₀ hp_top,
    ofReal_toReal_rpow_inv_eq_eLpNorm (hf_lp i) hp₀ hp_top]

/-- **Riesz–Scheffé `Lᵖ` norm-convergence criterion under `μ`-almost-everywhere convergence.**
For `0 < p < ∞` (`p ≠ 0`, `p ≠ ∞`), a countably generated filter `l`, `f i, g ∈ Lᵖ(μ)`, and
`f i x → g x` for `μ`-almost every `x` along `l`, `eLpNorm (f i - g) p μ → 0` holds if and only if
`eLpNorm (f i) p μ → eLpNorm g p μ`. -/
theorem tendsto_eLpNorm_sub_iff_of_ae [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_lp : ∀ i, MemLp (f i) p μ) (hg : MemLp g p μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0) ↔
      Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 (eLpNorm g p μ)) := by
  refine ⟨tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp₀ hp_top hf_lp hg, fun hnorm ↦ ?_⟩
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hbdd : ∃ M < ∞, ∀ᶠ i in l, eLpNorm (f i) p μ ≤ M :=
    ⟨eLpNorm g p μ + 1, ENNReal.add_lt_top.2 ⟨hg.eLpNorm_lt_top, ENNReal.one_lt_top⟩,
      (hnorm.eventually (gt_mem_nhds (ENNReal.lt_add_right hg.eLpNorm_ne_top one_ne_zero))).mono
        fun _ hi ↦ hi.le⟩
  have hbl := tendsto_eLpNorm_toReal_rpow_sub hp₀ hp_top
    (fun i ↦ (hf_lp i).aestronglyMeasurable) hg hae hbdd
  have hnorm_toReal : Tendsto (fun i ↦ (eLpNorm (f i) p μ).toReal ^ p.toReal) l
      (𝓝 ((eLpNorm g p μ).toReal ^ p.toReal)) :=
    (Real.continuousAt_rpow_const _ p.toReal (Or.inr hpos.le)).tendsto.comp
      ((ENNReal.tendsto_toReal hg.eLpNorm_ne_top).comp hnorm)
  have hsub_rpow : Tendsto (fun i ↦ (eLpNorm (f i - g) p μ).toReal ^ p.toReal) l (𝓝 0) := by
    simpa [Function.comp_def] using hnorm_toReal.sub hbl
  have hofReal : Tendsto
      (fun i ↦ ENNReal.ofReal ((eLpNorm (f i - g) p μ).toReal ^ p.toReal) ^ p.toReal⁻¹)
      l (𝓝 0) := by
    have hc := (ENNReal.continuous_ofReal.tendsto 0 |>.comp hsub_rpow).ennrpow_const p.toReal⁻¹
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (inv_pos.2 hpos)] at hc
    simpa [Function.comp_def] using hc
  exact hofReal.congr fun i ↦
    ofReal_toReal_rpow_inv_eq_eLpNorm (memLp_sub_seminorm (hf_lp i) hg) hp₀ hp_top

/-- **Riesz–Scheffé `Lᵖ` norm-convergence criterion under convergence in `μ`-measure.** For
`0 < p < ∞` (`p ≠ 0`, `p ≠ ∞`), a countably generated filter `l`, `f i, g ∈ Lᵖ(μ)`, and
`TendstoInMeasure μ f l g`, `eLpNorm (f i - g) p μ → 0` holds if and only if
`eLpNorm (f i) p μ → eLpNorm g p μ`. -/
theorem tendsto_eLpNorm_sub_iff_of_tendstoInMeasure [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (hf_lp : ∀ i, MemLp (f i) p μ) (hg : MemLp g p μ)
    (hmeas : TendstoInMeasure μ f l g) :
    Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0) ↔
      Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 (eLpNorm g p μ)) := by
  refine ⟨tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp₀ hp_top hf_lp hg, fun hnorm ↦ ?_⟩
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  by_contra hnot
  obtain ⟨s, hs_nhds, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨φ, hφ_mono, hφ_not⟩ := extraction_of_frequently_atTop hfreq
  have hmeas_sub : TendstoInMeasure μ (fun k ↦ f (u (φ k))) atTop g :=
    fun ε hε ↦ (hmeas ε hε).comp (hu.comp hφ_mono.tendsto_atTop)
  obtain ⟨ψ, hψ_mono, hae_sub⟩ := hmeas_sub.exists_seq_tendsto_ae
  have hnorm_sub : Tendsto (fun k ↦ eLpNorm (f (u (φ (ψ k)))) p μ) atTop (𝓝 (eLpNorm g p μ)) :=
    hnorm.comp (hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
  have hconv := (tendsto_eLpNorm_sub_iff_of_ae hp₀ hp_top
    (fun k ↦ hf_lp (u (φ (ψ k)))) hg hae_sub).2 hnorm_sub
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hconv.eventually hs_nhds)
  exact hφ_not (ψ K) (hK K le_rfl)

end BrezisLieb

/-! ### 4. Translation-bubble sharpness witness and `L^∞` failure on `(ℝ, volume)` -/

section BubbleWitness

/-- Base unit-interval profile `1_{[0, 1]} : ℝ → ℝ` for the Brezis–Lieb translation-bubble
witness on `(ℝ, volume)`. -/
def brezisLiebBubbleBase : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)

/-- Unfolded formula for `brezisLiebBubbleBase`. -/
theorem brezisLiebBubbleBase_def :
    brezisLiebBubbleBase = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) := by rfl

/-- Pointwise evaluation of `MeasureTheory.brezisLiebBubbleBase`. -/
@[simp, grind =]
theorem brezisLiebBubbleBase_apply (x : ℝ) :
    brezisLiebBubbleBase x = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) x := by rfl

/-- Escaping translation-bubble sequence `f_n = 1_{[0, 1]} + 1_{[n + 2, n + 3]} : ℝ → ℝ`
(`n : ℕ`), which converges pointwise everywhere to `brezisLiebBubbleBase` while carrying a unit
missing-term bubble at infinity. -/
def brezisLiebBubbleSeq (n : ℕ) : ℝ → ℝ :=
  brezisLiebBubbleBase + (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ 1)

/-- Unfolded formula for `brezisLiebBubbleSeq n`. -/
theorem brezisLiebBubbleSeq_def (n : ℕ) :
    brezisLiebBubbleSeq n =
      brezisLiebBubbleBase + (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ 1) := by rfl

/-- Pointwise evaluation of `MeasureTheory.brezisLiebBubbleSeq`. -/
@[simp, grind =]
theorem brezisLiebBubbleSeq_apply (n : ℕ) (x : ℝ) :
    brezisLiebBubbleSeq n x =
      brezisLiebBubbleBase x +
        (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ 1) x := by rfl

/-- Difference between `brezisLiebBubbleSeq n` and `brezisLiebBubbleBase`, isolating the escaping
bubble on `[n + 2, n + 3]`. -/
@[simp, grind =]
theorem brezisLiebBubbleSeq_sub_base (n : ℕ) :
    brezisLiebBubbleSeq n - brezisLiebBubbleBase =
      (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ 1) :=
  add_sub_cancel_left _ _

/-- `brezisLiebBubbleSeq n` converges pointwise everywhere on `ℝ` to `brezisLiebBubbleBase` as
`n → ∞`. -/
theorem tendsto_brezisLiebBubbleSeq (x : ℝ) :
    Tendsto (fun n ↦ brezisLiebBubbleSeq n x) atTop (𝓝 (brezisLiebBubbleBase x)) := by
  refine (tendsto_const_nhds (x := brezisLiebBubbleBase x)).congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx_not : x ∉ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) := fun hx ↦ by
    linarith [hx.1, (Nat.cast_le.2 hn : (N : ℝ) ≤ n)]
  simp [hx_not]

private lemma integrable_indicator_Icc_one (a b : ℝ) :
    Integrable ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) volume :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

private lemma abs_indicator_Icc_rpow_eq {a b p : ℝ} (hp : 0 < p) :
    (fun x : ℝ ↦ |(Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) x| ^ p) =
      (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) := by
  ext x
  by_cases hx : x ∈ Set.Icc a b <;> simp [hx, Real.zero_rpow hp.ne']

private lemma integral_abs_indicator_Icc_rpow {a b p : ℝ} (hab : a ≤ b) (hp : 0 < p) :
    ∫ x : ℝ, |(Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) x| ^ p = b - a := by
  rw [abs_indicator_Icc_rpow_eq hp, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_one]

/-- For every `0 < p`, `x ↦ |brezisLiebBubbleBase x| ^ p` is Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_brezisLiebBubbleBase_rpow {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ |brezisLiebBubbleBase x| ^ p) volume := by
  rw [brezisLiebBubbleBase_def, abs_indicator_Icc_rpow_eq hp]
  exact integrable_indicator_Icc_one 0 1

/-- For every `n : ℕ` and `0 < p`, `x ↦ |brezisLiebBubbleSeq n x - brezisLiebBubbleBase x| ^ p` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_brezisLiebBubbleSeq_sub_rpow (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ |brezisLiebBubbleSeq n x - brezisLiebBubbleBase x| ^ p) volume := by
  have heq : (fun x : ℝ ↦ |brezisLiebBubbleSeq n x - brezisLiebBubbleBase x| ^ p) =
      (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ (1 : ℝ)) := by
    simpa using abs_indicator_Icc_rpow_eq (a := (n : ℝ) + 2) (b := (n : ℝ) + 3) hp
  rw [heq]
  exact integrable_indicator_Icc_one ((n : ℝ) + 2) ((n : ℝ) + 3)

private lemma disjoint_bubble_intervals (n : ℕ) :
    Disjoint (Set.Icc (0 : ℝ) 1) (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1, Nat.cast_nonneg (α := ℝ) n]

private lemma abs_brezisLiebBubbleSeq_rpow_eq_add (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ ↦ |brezisLiebBubbleSeq n x| ^ p) =
      fun x : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x +
        (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hdisj := disjoint_bubble_intervals n
  ext x
  by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1
  · simp [brezisLiebBubbleSeq_apply, brezisLiebBubbleBase_apply, hx1,
      Set.disjoint_left.1 hdisj hx1]
  · by_cases hx2 : x ∈ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) <;>
      simp [brezisLiebBubbleSeq_apply, brezisLiebBubbleBase_apply, hx1, hx2,
        Real.zero_rpow hp.ne']

/-- For every `n : ℕ` and `0 < p`, `x ↦ |brezisLiebBubbleSeq n x| ^ p` is Lebesgue integrable on
`ℝ`. -/
theorem integrable_abs_brezisLiebBubbleSeq_rpow (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ |brezisLiebBubbleSeq n x| ^ p) volume := by
  rw [abs_brezisLiebBubbleSeq_rpow_eq_add n hp]
  exact (integrable_indicator_Icc_one 0 1).add
    (integrable_indicator_Icc_one ((n : ℝ) + 2) ((n : ℝ) + 3))

/-- For every `0 < p`, `∫ x, |brezisLiebBubbleBase x| ^ p = 1`. -/
theorem integral_abs_brezisLiebBubbleBase_rpow {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, |brezisLiebBubbleBase x| ^ p = 1 := by
  rw [brezisLiebBubbleBase_def, integral_abs_indicator_Icc_rpow zero_le_one hp, sub_zero]

/-- For every `n : ℕ` and `0 < p`, the escaping bubble carries constant nonzero missing energy
`∫ x, |brezisLiebBubbleSeq n x - brezisLiebBubbleBase x| ^ p = 1`. -/
theorem integral_abs_brezisLiebBubbleSeq_sub_rpow (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, |brezisLiebBubbleSeq n x - brezisLiebBubbleBase x| ^ p = 1 := by
  have heq : (fun x : ℝ ↦ |brezisLiebBubbleSeq n x - brezisLiebBubbleBase x| ^ p) =
      fun x : ℝ ↦ |(Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ (1 : ℝ)) x| ^ p := by
    ext x; simp
  rw [heq, integral_abs_indicator_Icc_rpow (by linarith) hp]
  ring

/-- For every `n : ℕ` and `0 < p`, `∫ x, |brezisLiebBubbleSeq n x| ^ p = 2`. -/
theorem integral_abs_brezisLiebBubbleSeq_rpow (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, |brezisLiebBubbleSeq n x| ^ p = 2 := by
  rw [abs_brezisLiebBubbleSeq_rpow_eq_add n hp,
    integral_add (integrable_indicator_Icc_one 0 1)
      (integrable_indicator_Icc_one ((n : ℝ) + 2) ((n : ℝ) + 3)),
    integral_indicator_const _ measurableSet_Icc, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le zero_le_one,
    Real.volume_real_Icc_of_le (by linarith : (n : ℝ) + 2 ≤ (n : ℝ) + 3)]
  simp only [smul_eq_mul, mul_one]
  ring

/-- Exact Brezis–Lieb identity `2 - 1 = 1` for the escaping bubble sequence at every finite
exponent `0 < p`: `(∫ |f_n| ^ p) - (∫ |f_n - f| ^ p) = ∫ |f| ^ p`. -/
theorem integral_abs_brezisLiebBubbleSeq_rpow_sub_eq (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ, |brezisLiebBubbleSeq n x| ^ p) -
        (∫ x : ℝ, |brezisLiebBubbleSeq n x - brezisLiebBubbleBase x| ^ p) =
      ∫ x : ℝ, |brezisLiebBubbleBase x| ^ p := by
  rw [integral_abs_brezisLiebBubbleSeq_rpow n hp,
    integral_abs_brezisLiebBubbleSeq_sub_rpow n hp,
    integral_abs_brezisLiebBubbleBase_rpow hp]
  norm_num

/-- At `p = ∞`, `‖brezisLiebBubbleBase‖_{L^∞(ℝ)} = 1`. -/
@[simp]
theorem eLpNorm_brezisLiebBubbleBase_top :
    eLpNorm brezisLiebBubbleBase ∞ volume = 1 := by
  have hvol_ne : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Icc]; norm_num
  rw [brezisLiebBubbleBase_def,
    eLpNorm_indicator_const' measurableSet_Icc.nullMeasurableSet hvol_ne ENNReal.top_ne_zero]
  simp

/-- `brezisLiebBubbleBase` belongs to `L^∞(ℝ, volume)`. -/
theorem memLp_brezisLiebBubbleBase_top :
    MemLp brezisLiebBubbleBase ∞ volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_brezisLiebBubbleBase_top]
  exact ENNReal.one_lt_top

/-- At `p = ∞`, `‖brezisLiebBubbleSeq n - brezisLiebBubbleBase‖_{L^∞(ℝ)} = 1` for every `n : ℕ`. -/
theorem eLpNorm_brezisLiebBubbleSeq_sub_top (n : ℕ) :
    eLpNorm (brezisLiebBubbleSeq n - brezisLiebBubbleBase) ∞ volume = 1 := by
  have hvol_ne : volume (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) ≠ 0 := by
    rw [Real.volume_Icc, show ((n : ℝ) + 3) - ((n : ℝ) + 2) = 1 by ring]; norm_num
  rw [brezisLiebBubbleSeq_sub_base,
    eLpNorm_indicator_const' measurableSet_Icc.nullMeasurableSet hvol_ne ENNReal.top_ne_zero]
  simp

/-- At `p = ∞`, `‖brezisLiebBubbleSeq n‖_{L^∞(ℝ)} = 1` for every `n : ℕ`. -/
@[simp]
theorem eLpNorm_brezisLiebBubbleSeq_top (n : ℕ) :
    eLpNorm (brezisLiebBubbleSeq n) ∞ volume = 1 := by
  have heq : brezisLiebBubbleSeq n =
      (Set.Icc (0 : ℝ) 1 ∪ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    rw [brezisLiebBubbleSeq_apply, brezisLiebBubbleBase_apply,
      Set.indicator_union_of_disjoint (disjoint_bubble_intervals n)]
  have hmeas : NullMeasurableSet
      (Set.Icc (0 : ℝ) 1 ∪ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) volume :=
    (measurableSet_Icc.union measurableSet_Icc).nullMeasurableSet
  have hvol_ne : volume (Set.Icc (0 : ℝ) 1 ∪ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) ≠ 0 := fun h0 ↦ by
    have hsub : volume (Set.Icc (0 : ℝ) 1) = 0 :=
      le_antisymm ((measure_mono Set.subset_union_left).trans_eq h0) zero_le
    rw [Real.volume_Icc] at hsub; norm_num at hsub
  rw [heq, eLpNorm_indicator_const' hmeas hvol_ne ENNReal.top_ne_zero]
  simp

/-- `brezisLiebBubbleSeq n` belongs to `L^∞(ℝ, volume)` for every `n : ℕ`. -/
theorem memLp_brezisLiebBubbleSeq_top (n : ℕ) :
    MemLp (brezisLiebBubbleSeq n) ∞ volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_brezisLiebBubbleSeq_top]
  exact ENNReal.one_lt_top

/-- **Sharpness at `p = ∞`:** although `brezisLiebBubbleSeq n → brezisLiebBubbleBase` pointwise
everywhere and `‖brezisLiebBubbleSeq n‖_{L^∞} = 1 = ‖brezisLiebBubbleBase‖_{L^∞}`, the `L^∞`
error `eLpNorm (brezisLiebBubbleSeq n - brezisLiebBubbleBase) ∞ volume = 1` does not tend to `0`,
showing `p < ∞` is essential in the Riesz–Scheffé criterion. -/
theorem not_tendsto_eLpNorm_brezisLiebBubbleSeq_sub_top :
    ¬ Tendsto (fun n ↦ eLpNorm (brezisLiebBubbleSeq n - brezisLiebBubbleBase) ∞ volume)
        atTop (𝓝 0) := by
  simp_rw [eLpNorm_brezisLiebBubbleSeq_sub_top]
  exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end BubbleWitness

end MeasureTheory
