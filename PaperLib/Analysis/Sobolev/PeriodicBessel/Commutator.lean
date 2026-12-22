module

public import PaperLib.Analysis.Sobolev.PeriodicBessel.BesselSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.PSeries.Shifted

/-!
# Bessel Multipliers, Bilinear Multiplication, and Lannes–Kato–Ponce Commutators

This module extends the periodic Bessel–Sobolev Hilbert scale `PeriodicBessel.CircleBesselSobolev`
with Bessel shift multipliers, negative/fractional Sobolev multiplication, and commutator estimates:

1. **Bessel potential multipliers (`PeriodicBessel.besselShiftCLM`,
   `PeriodicBessel.besselShiftCLE`)**: for `r + σ ≤ s`, multiplication by `besselWeight T σ`
   defines a contractive linear map `H^s →L[ℝ] H^r`, and an isometric isomorphism `H^s ≃L[ℝ] H^r`
   when `r + σ = s`.
2. **Bilinear Sobolev multiplication (`PeriodicBessel.mulActionCLM`) and Moser's tame product
   estimate (`PeriodicBessel.exists_pos_norm_mulCLM_tame_le`)**: for `r > 1 / 2` and `-r ≤ t ≤ r`,
   discrete Fourier convolution defines `H^r × H^t → H^t`, satisfying the extended Leibniz rule;
   for `1 / 2 < r ≤ t`, `‖u * v‖_{H^t} ≤ C (‖u‖_{H^r} ‖v‖_{H^t} + ‖u‖_{H^t} ‖v‖_{H^r})`.
3. **Lannes, Taylor, and Kato–Ponce Bessel commutators (`PeriodicBessel.besselCommutatorCLM`,
   `PeriodicBessel.exists_pos_norm_besselCommutator_taylor_le`,
   `PeriodicBessel.exists_pos_norm_besselCommutatorCLM_tame_le`)**: for `r > 1 / 2` and
   `-1 / 2 < t ≤ r + 1`, `[Λ^t, g] h` maps `H^{r+1} × H^{t-1} → H^0` boundedly, yielding Taylor's
   commutator in `H^s` and the tame Kato–Ponce bound for `r + 1 ≤ t`.

## Main declarations

* `PeriodicBessel.besselShiftCLM`, `PeriodicBessel.besselShiftCLE`,
  `PeriodicBessel.norm_besselShiftCLM_eq`
* `PeriodicBessel.summable_coeff_mul`, `PeriodicBessel.mulActionCLM`,
  `PeriodicBessel.derivCLM_mulActionCLM`, `PeriodicBessel.exists_pos_norm_mulActionCLM_le`,
  `PeriodicBessel.exists_pos_norm_mulCLM_tame_le`
* `PeriodicBessel.besselCommutatorCLM`, `PeriodicBessel.inclusion_besselCommutatorCLM_eq`,
  `PeriodicBessel.exists_pos_norm_besselCommutatorCLM_le`,
  `PeriodicBessel.exists_pos_norm_besselCommutator_taylor_le`,
  `PeriodicBessel.exists_pos_norm_besselCommutatorCLM_tame_le`

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Topology
open scoped DiscreteConvolution ENNReal InnerProductSpace NNReal Real

namespace PeriodicBessel

/-! ### 0. Internal Weight, Summability, and Convolution Infrastructure -/

private lemma one_add_besselFreq_sq_pos (T : ℝ) (n : ℤ) : 0 < 1 + besselFreq T n ^ 2 :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg _))

private lemma wnorm_nn (T s : ℝ) (c : ℤ → ℂ) (k : ℤ) : 0 ≤ besselWeight T s k * ‖c k‖ :=
  mul_nonneg (besselWeight_nonneg T s k) (norm_nonneg _)

private lemma besselWeight_neg_order (T s : ℝ) (n : ℤ) :
    besselWeight T (-s) n = (besselWeight T s n)⁻¹ := by
  rw [besselWeight_def, besselWeight_def, neg_div,
    Real.rpow_neg (one_add_besselFreq_sq_pos T n).le]

private lemma besselWeight_mul_neg_order (T s : ℝ) (n : ℤ) :
    besselWeight T s n * besselWeight T (-s) n = 1 := by
  rw [besselWeight_neg_order, mul_inv_cancel₀ (besselWeight_pos T s n).ne']

private lemma norm_le_of_forall_weight_le {T₁ s₁ T₂ s₂ : ℝ} {u : CircleBesselSobolev T₁ s₁}
    {v : CircleBesselSobolev T₂ s₂} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℤ, besselWeight T₂ s₂ n * ‖v.coeff n‖ ≤
      C * (besselWeight T₁ s₁ n * ‖u.coeff n‖)) : ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]; refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq v) ((hasSum_norm_sq u).mul_left _)
  simpa only [mul_pow, besselWeight_sq] using pow_le_pow_left₀ (wnorm_nn T₂ s₂ v.coeff n) (h n) 2

private lemma summable_besselWeight_rpow_neg {T : ℝ} (hT : 0 < T) {α p : ℝ}
    (hαp : α * p < -1) : Summable fun n : ℤ ↦ besselWeight T α n ^ p := by
  refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (besselWeight_nonneg T α n) p)
    (fun n ↦ ?_) ((TauCeti.summable_one_add_abs_int_rpow hαp).mul_left
      (circleWeightUpperConst T (α * p)))
  have hle := besselWeight_le_circleWeightUpperConst_mul_weight hT (α * p) n
  rw [TauCeti.CircleSobolev.weight_def] at hle; refine hle.trans_eq' ?_
  rw [besselWeight_def, besselWeight_def, ← Real.rpow_mul (one_add_besselFreq_sq_pos T n).le]
  congr 1; ring

private lemma summable_besselWeight_sq_neg {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 1 / 2 < r) :
    Summable fun n : ℤ ↦ besselWeight T (-r) n ^ 2 := by
  simpa only [Real.rpow_two] using
    summable_besselWeight_rpow_neg hT (α := -r) (p := 2) (by linarith)

private def negWeightL2Norm (T r : ℝ) : ℝ := √(∑' n : ℤ, besselWeight T (-r) n ^ 2)

private lemma negWeightL2Norm_nonneg (T r : ℝ) : 0 ≤ negWeightL2Norm T r := Real.sqrt_nonneg _

private lemma besselWeight_le_mul_of_abs_le {T : ℝ} (_hT : 0 < T) {c : ℝ} (hc : 1 ≤ c) {t : ℝ}
    (ht : 0 ≤ t) {n k : ℤ} (hnk : |(n : ℝ)| ≤ c * |(k : ℝ)|) :
    besselWeight T t n ≤ c ^ t * besselWeight T t k := by
  have hsq : |(n : ℝ)| ^ 2 ≤ c ^ 2 * |(k : ℝ)| ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hnk 2
  have hfreq : besselFreq T n ^ 2 ≤ c ^ 2 * besselFreq T k ^ 2 := by
    rw [besselFreq_def, besselFreq_def,
      show (2 * π * (n : ℝ) / T) ^ 2 = (2 * π / T) ^ 2 * |(n : ℝ)| ^ 2 by rw [sq_abs]; ring,
      show c ^ 2 * (2 * π * (k : ℝ) / T) ^ 2 = (2 * π / T) ^ 2 * (c ^ 2 * |(k : ℝ)| ^ 2) by
        rw [sq_abs]; ring]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hbase : 1 + besselFreq T n ^ 2 ≤ c ^ 2 * (1 + besselFreq T k ^ 2) := by
    have := one_le_pow₀ (n := 2) hc; nlinarith [sq_nonneg (besselFreq T k)]
  rw [besselWeight_def, besselWeight_def]
  refine (Real.rpow_le_rpow (one_add_besselFreq_sq_pos T n).le hbase
    (div_nonneg ht zero_le_two)).trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg c) (one_add_besselFreq_sq_pos T k).le, ← Real.rpow_natCast,
    Nat.cast_ofNat, ← Real.rpow_mul (zero_lt_one.trans_le hc).le, mul_div_cancel₀ _ two_ne_zero]

private lemma besselWeight_le_mul_of_abs_le_nonpos {T : ℝ} (hT : 0 < T) {c : ℝ} (hc : 1 ≤ c)
    {s : ℝ} (hs : s ≤ 0) {m k : ℤ} (hmk : |(m : ℝ)| ≤ c * |(k : ℝ)|) :
    besselWeight T s k ≤ c ^ (-s) * besselWeight T s m := by
  have hpos := besselWeight_le_mul_of_abs_le hT hc (neg_nonneg.2 hs) hmk
  rw [besselWeight_neg_order, besselWeight_neg_order,
    inv_le_iff_one_le_mul₀ (besselWeight_pos T s m)] at hpos
  have hwk := besselWeight_pos T s k
  exact (le_mul_of_one_le_right hwk.le hpos).trans_eq (by field_simp [hwk.ne'])

private lemma abs_sub_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ Set.uIcc a b) : |x - a| ≤ |b - a| := by
  rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]; linarith

private lemma summable_mul_of_summable_sq {f g : ℤ → ℝ} (hf : Summable fun n ↦ f n ^ 2)
    (hg : Summable fun n ↦ g n ^ 2) : Summable fun n ↦ f n * g n :=
  Summable.of_norm_bounded ((hf.add hg).div_const 2) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f n| - |g n|), sq_abs (f n), sq_abs (g n)]

private lemma summable_besselWeight_mul_norm_sq {T s : ℝ} (u : CircleBesselSobolev T s) :
    Summable fun n : ℤ ↦ (besselWeight T s n * ‖u.coeff n‖) ^ 2 :=
  u.summable_bessel.congr fun n ↦ by rw [mul_pow, besselWeight_sq]

private lemma tsum_weight_mul_norm_sq_eq {T s : ℝ} (u : CircleBesselSobolev T s) :
    ∑' n : ℤ, (besselWeight T s n * ‖u.coeff n‖) ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum]; exact tsum_congr fun n ↦ by rw [mul_pow, besselWeight_sq]

private lemma tsum_ennreal_mul_le_l2 {f g : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hfs : Summable fun n ↦ f n ^ 2) (hgs : Summable fun n ↦ g n ^ 2) :
    (∑' n : ℤ, ENNReal.ofReal (f n) * ENNReal.ofReal (g n)) ≤
      ENNReal.ofReal (√(∑' n : ℤ, f n ^ 2) * √(∑' n : ℤ, g n ^ 2)) := by
  have hsq (h : ℤ → ℝ) (hh : ∀ n, 0 ≤ h n) (hhs : Summable fun n ↦ h n ^ 2) :
      (∑' n : ℤ, ENNReal.ofReal (h n) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal √(∑' n : ℤ, h n ^ 2) := by
    have ht : ∑' n : ℤ, ENNReal.ofReal (h n) ^ (2 : ℝ) = ENNReal.ofReal (∑' n : ℤ, h n ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhs]
      exact tsum_congr fun n ↦ by rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hh n) 2]
    rw [ht, ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
  simpa only [hsq f hf hfs, hsq g hg hgs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] using
    ENNReal.inner_le_Lp_mul_Lq_tsum (fun n : ℤ ↦ ENNReal.ofReal (f n))
      (fun n : ℤ ↦ ENNReal.ofReal (g n)) Real.HolderConjugate.two_two

private lemma tsum_ennreal_l1_weight_le {T : ℝ} (hT : 0 < T) {r s d : ℝ} (hr : 1 / 2 < r)
    (hsd : d - s = -r) (u : CircleBesselSobolev T s) :
    (∑' n : ℤ, ENNReal.ofReal (besselWeight T d n * ‖u.coeff n‖)) ≤
      ENNReal.ofReal (negWeightL2Norm T r * ‖u‖) := by
  have h := tsum_ennreal_mul_le_l2 (f := besselWeight T (-r))
    (g := fun n ↦ besselWeight T s n * ‖u.coeff n‖) (fun _ ↦ besselWeight_nonneg _ _ _)
    (wnorm_nn T s u.coeff) (summable_besselWeight_sq_neg hT hr)
    (summable_besselWeight_mul_norm_sq u)
  rw [tsum_weight_mul_norm_sq_eq u, Real.sqrt_sq (norm_nonneg u)] at h
  refine h.trans_eq' (tsum_congr fun k ↦ ?_)
  rw [← ENNReal.ofReal_mul (besselWeight_nonneg T (-r) k), ← mul_assoc, ← besselWeight_add,
    show -r + s = d by linarith]

private lemma tsum_ennreal_weight_mul_norm_sq {T s : ℝ} (u : CircleBesselSobolev T s) :
    (∑' n : ℤ, ENNReal.ofReal (besselWeight T s n * ‖u.coeff n‖) ^ 2) =
      ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← tsum_weight_mul_norm_sq_eq u,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_besselWeight_mul_norm_sq u)]
  exact tsum_congr fun n ↦ (ENNReal.ofReal_pow (wnorm_nn T s u.coeff n) 2).symm

private lemma tsum_norm_mul_le {T s₁ s₂ : ℝ} (hs : s₁ + s₂ = 0)
    (a : CircleBesselSobolev T s₁) (b : CircleBesselSobolev T s₂) :
    (Summable fun m : ℤ ↦ ‖a.coeff m * b.coeff m‖) ∧
      ‖∑' m : ℤ, a.coeff m * b.coeff m‖ ≤ ‖a‖ * ‖b‖ := by
  have hid (m : ℤ) : (besselWeight T s₁ m * ‖a.coeff m‖) *
      (besselWeight T s₂ m * ‖b.coeff m‖) = ‖a.coeff m * b.coeff m‖ := by
    rw [norm_mul, show (besselWeight T s₁ m * ‖a.coeff m‖) * (besselWeight T s₂ m * ‖b.coeff m‖) =
      (besselWeight T s₁ m * besselWeight T s₂ m) * (‖a.coeff m‖ * ‖b.coeff m‖) by ring,
      ← besselWeight_add, hs, besselWeight_zero_left, one_mul]
  have hsum : Summable fun m : ℤ ↦ ‖a.coeff m * b.coeff m‖ :=
    (summable_mul_of_summable_sq (summable_besselWeight_mul_norm_sq a)
      (summable_besselWeight_mul_norm_sq b)).congr hid
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans ?_⟩
  have hcs := tsum_ennreal_mul_le_l2 (wnorm_nn T s₁ a.coeff) (wnorm_nn T s₂ b.coeff)
    (summable_besselWeight_mul_norm_sq a) (summable_besselWeight_mul_norm_sq b)
  rw [tsum_weight_mul_norm_sq_eq a, tsum_weight_mul_norm_sq_eq b, Real.sqrt_sq (norm_nonneg a),
    Real.sqrt_sq (norm_nonneg b), ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum] at *
  exact hcs.trans_eq' (tsum_congr fun m ↦ by
    rw [← ENNReal.ofReal_mul (wnorm_nn T s₁ a.coeff m), hid m])

private lemma eLpNorm_count_ofReal_eq {f : ℤ → ℝ} (hf : ∀ n : ℤ, 0 ≤ f n) {p : ℝ≥0}
    (hp : p ≠ 0) (hfs : Summable fun n : ℤ ↦ f n ^ (p : ℝ)) :
    eLpNorm (fun n : ℤ ↦ ENNReal.ofReal (f n)) (p : ℝ≥0∞) Measure.count =
      ENNReal.ofReal ((∑' n : ℤ, f n ^ (p : ℝ)) ^ (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp)
  rw [MeasureTheory.eLpNorm_nnreal_eq_lintegral hp Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [eNorm_eq_self, MeasureTheory.lintegral_count, ENNReal.ofReal_rpow_of_nonneg (hf _)
    hp_pos.le]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hf n) _) hfs,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (hf n) _)
      (by positivity)]

private lemma eLpNorm_two_ofReal_weight {T s : ℝ} (u : CircleBesselSobolev T s) :
    eLpNorm (fun n : ℤ ↦ ENNReal.ofReal (besselWeight T s n * ‖u.coeff n‖)) 2 Measure.count =
      ENNReal.ofReal ‖u‖ := by
  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, eLpNorm_count_ofReal_eq
    (wnorm_nn T s u.coeff) two_ne_zero
    (by simpa only [NNReal.coe_ofNat, Real.rpow_two] using summable_besselWeight_mul_norm_sq u)]
  simp_rw [NNReal.coe_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow, tsum_weight_mul_norm_sq_eq u,
    Real.sqrt_sq (norm_nonneg u)]

private lemma eLpNorm_two_count_eq (f : ℤ → ℝ≥0∞) :
    eLpNorm f 2 Measure.count = (∑' n : ℤ, f n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, MeasureTheory.eLpNorm_nnreal_eq_lintegral
    two_ne_zero Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [eNorm_eq_self, MeasureTheory.lintegral_count]; rfl

private lemma eLpNorm_two_count_mul_left (c : ℝ≥0∞) (g : ℤ → ℝ≥0∞) :
    eLpNorm (fun n : ℤ ↦ c * g n) 2 Measure.count = c * eLpNorm g 2 Measure.count := by
  rw [eLpNorm_two_count_eq, eLpNorm_two_count_eq, show (∑' n : ℤ, (c * g n) ^ (2 : ℝ)) =
      c ^ (2 : ℝ) * ∑' n : ℤ, g n ^ (2 : ℝ) from (ENNReal.tsum_mul_left.symm ▸
        tsum_congr fun n ↦ ENNReal.mul_rpow_of_nonneg _ _ zero_le_two),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]

private lemma lconvolution_count_eq_addRingConvolution (f g : ℤ → ℝ≥0∞) :
    (f ⋆ₗ[Measure.count] g) = f ⋆ᵣ₊ g := by
  ext n; rw [MeasureTheory.lconvolution_def, MeasureTheory.lintegral_count,
    DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft n).tsum_eq]
  exact tsum_congr fun m ↦ by simp only [Equiv.subLeft_apply]; congr 2; ring

private lemma eLpNorm_two_count_le_of_sq {f : ℤ → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (h : ∑' n : ℤ, f n ^ 2 ≤ ENNReal.ofReal (M ^ 2)) :
    eLpNorm f 2 Measure.count ≤ ENNReal.ofReal M := by
  rw [eLpNorm_two_count_eq]; simp_rw [ENNReal.rpow_two]
  have hp := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hM] at hp

private lemma bessel_l1_l2_eLpNorm_le {T : ℝ} (hT : 0 < T) {r d s₁ s₂ : ℝ} (hr : 1 / 2 < r)
    (hsd : d - s₁ = -r) (u : CircleBesselSobolev T s₁) (v : CircleBesselSobolev T s₂) :
    eLpNorm ((fun k ↦ ENNReal.ofReal (besselWeight T d k * ‖u.coeff k‖)) ⋆ᵣ₊
        (fun m ↦ ENNReal.ofReal (besselWeight T s₂ m * ‖v.coeff m‖))) 2 Measure.count ≤
      ENNReal.ofReal (negWeightL2Norm T r * ‖u‖ * ‖v‖) := by
  refine eLpNorm_two_count_le_of_sq (by positivity [negWeightL2Norm_nonneg T r])
    ((DiscreteConvolution.tsum_addRingConvolution_sq_le' _ _).trans ?_)
  have hf := tsum_ennreal_l1_weight_le hT hr hsd u
  have hg := (tsum_ennreal_weight_mul_norm_sq v).le
  calc _ ≤ ENNReal.ofReal (negWeightL2Norm T r * ‖u‖) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by gcongr
    _ = ENNReal.ofReal ((negWeightL2Norm T r * ‖u‖ * ‖v‖) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity [negWeightL2Norm_nonneg T r]) 2,
          ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

private lemma bessel_l2_l1_eLpNorm_le {T : ℝ} (hT : 0 < T) {r s₁ s₂ : ℝ} (hr : 1 / 2 < r)
    (u : CircleBesselSobolev T s₁) (v : CircleBesselSobolev T s₂) :
    eLpNorm ((fun k ↦ ENNReal.ofReal (besselWeight T s₁ k * ‖u.coeff k‖)) ⋆ᵣ₊
        (fun m ↦ ENNReal.ofReal (besselWeight T (-r) m * (besselWeight T s₂ m * ‖v.coeff m‖))))
        2 Measure.count ≤ ENNReal.ofReal (negWeightL2Norm T r * ‖u‖ * ‖v‖) := by
  refine eLpNorm_two_count_le_of_sq (by positivity [negWeightL2Norm_nonneg T r])
    (((DiscreteConvolution.tsum_addRingConvolution_sq_le _ _).trans_eq (mul_comm _ _)).trans ?_)
  have hf := (tsum_ennreal_weight_mul_norm_sq u).le
  have hg : (∑' m : ℤ, ENNReal.ofReal
      (besselWeight T (-r) m * (besselWeight T s₂ m * ‖v.coeff m‖))) ≤
      ENNReal.ofReal (negWeightL2Norm T r * ‖v‖) := by
    refine (tsum_ennreal_l1_weight_le hT hr (by ring : (s₂ - r) - s₂ = -r) v).trans_eq'
      (tsum_congr fun m ↦ ?_)
    rw [← mul_assoc, ← besselWeight_add, show -r + s₂ = s₂ - r by ring]
  calc _ ≤ ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (negWeightL2Norm T r * ‖v‖) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((negWeightL2Norm T r * ‖u‖ * ‖v‖) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity [negWeightL2Norm_nonneg T r]) 2,
          ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

private lemma bessel_conv_bound {T s : ℝ} (term : ℤ → ℤ → ℂ) (hs : ∀ n : ℤ, Summable (term n))
    {K₁ K₂ M₁ M₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {a₁ b₁ a₂ b₂ c₂ : ℤ → ℝ} (ha₁ : ∀ k, 0 ≤ a₁ k) (hb₁ : ∀ m, 0 ≤ b₁ m)
    (ha₂ : ∀ k, 0 ≤ a₂ k) (hb₂ : ∀ m, 0 ≤ b₂ m) (hc₂ : ∀ n, 0 ≤ c₂ n)
    (hpt : ∀ n m : ℤ, besselWeight T s n * ‖term n m‖ ≤
      K₁ * (a₁ (n - m) * b₁ m) + K₂ * (c₂ n * (a₂ (n - m) * b₂ m)))
    (hB₁ : eLpNorm ((fun k ↦ ENNReal.ofReal (a₁ k)) ⋆ᵣ₊ (fun m ↦ ENNReal.ofReal (b₁ m)))
      2 Measure.count ≤ ENNReal.ofReal M₁)
    (hB₂ : eLpNorm (fun n ↦ ENNReal.ofReal (c₂ n) *
      ((fun k ↦ ENNReal.ofReal (a₂ k)) ⋆ᵣ₊ (fun m ↦ ENNReal.ofReal (b₂ m))) n)
      2 Measure.count ≤ ENNReal.ofReal M₂) :
    Summable (fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ s * ‖∑' m : ℤ, term n m‖ ^ 2) ∧
      ∀ w : CircleBesselSobolev T s, (∀ n : ℤ, w.coeff n = ∑' m : ℤ, term n m) →
        ‖w‖ ≤ K₁ * M₁ + K₂ * M₂ := by
  let B₁ := (fun k ↦ ENNReal.ofReal (a₁ k)) ⋆ᵣ₊ (fun m ↦ ENNReal.ofReal (b₁ m))
  let B₂ := fun n ↦ ENNReal.ofReal (c₂ n) *
    ((fun k ↦ ENNReal.ofReal (a₂ k)) ⋆ᵣ₊ (fun m ↦ ENNReal.ofReal (b₂ m))) n
  have hB : eLpNorm (fun n ↦ ENNReal.ofReal K₁ * B₁ n + ENNReal.ofReal K₂ * B₂ n)
      2 Measure.count ≤ ENNReal.ofReal (K₁ * M₁ + K₂ * M₂) := by
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [eLpNorm_two_count_mul_left, eLpNorm_two_count_mul_left,
      ENNReal.ofReal_add (mul_nonneg hK₁ hM₁) (mul_nonneg hK₂ hM₂),
      ENNReal.ofReal_mul hK₁, ENNReal.ofReal_mul hK₂]; gcongr
  have hsum : ∑' n : ℤ, (ENNReal.ofReal K₁ * B₁ n + ENNReal.ofReal K₂ * B₂ n) ^ 2 ≤
      ENNReal.ofReal ((K₁ * M₁ + K₂ * M₂) ^ 2) := by
    rw [eLpNorm_two_count_eq] at hB
    have hp := ENNReal.rpow_le_rpow hB zero_le_two
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at hp
    simp_rw [ENNReal.rpow_two] at hp
    rwa [← ENNReal.ofReal_pow (add_nonneg (mul_nonneg hK₁ hM₁) (mul_nonneg hK₂ hM₂)) 2] at hp
  have hnpt (n : ℤ) : ENNReal.ofReal (besselWeight T s n * ‖∑' m : ℤ, term n m‖) ≤
      ENNReal.ofReal K₁ * B₁ n + ENNReal.ofReal K₂ * B₂ n := by
    have hnorm : besselWeight T s n * ‖∑' m : ℤ, term n m‖ ≤
        ∑' m : ℤ, besselWeight T s n * ‖term n m‖ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hs n).norm)
        (besselWeight_nonneg _ _ _)
    refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (besselWeight_nonneg T s n)
      (norm_nonneg _)) ((hs n).norm.mul_left _)]
    refine (_root_.tsum_le_tsum (g := fun m ↦
        ENNReal.ofReal K₁ * (ENNReal.ofReal (a₁ (n - m)) * ENNReal.ofReal (b₁ m)) +
          ENNReal.ofReal K₂ * (ENNReal.ofReal (c₂ n) *
            (ENNReal.ofReal (a₂ (n - m)) * ENNReal.ofReal (b₂ m))))
      fun m ↦ (ENNReal.ofReal_le_ofReal (hpt n m)).trans_eq <| by
        rw [ENNReal.ofReal_add (mul_nonneg hK₁ (mul_nonneg (ha₁ _) (hb₁ _)))
            (mul_nonneg hK₂ (mul_nonneg (hc₂ _) (mul_nonneg (ha₂ _) (hb₂ _)))),
          ENNReal.ofReal_mul hK₁, ENNReal.ofReal_mul (ha₁ _), ENNReal.ofReal_mul hK₂,
          ENNReal.ofReal_mul (hc₂ _), ENNReal.ofReal_mul (ha₂ _)]).trans_eq ?_
    rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp only [B₁, B₂, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  have htsum : ∑' n : ℤ, ENNReal.ofReal ((1 + besselFreq T n ^ 2) ^ s * ‖∑' m, term n m‖ ^ 2) ≤
      ENNReal.ofReal ((K₁ * M₁ + K₂ * M₂) ^ 2) :=
    (_root_.tsum_le_tsum (g := fun n ↦ (ENNReal.ofReal K₁ * B₁ n + ENNReal.ofReal K₂ * B₂ n) ^ 2)
      fun n ↦ by
        rw [← besselWeight_sq, ← mul_pow,
          ENNReal.ofReal_pow (mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _)) 2]
        exact pow_le_pow_left (hnpt n) 2).trans hsum
  refine ⟨(ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum)).congr
    fun n ↦ ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg
      (one_add_besselFreq_sq_pos T n).le s) (sq_nonneg _)), fun w hw ↦ ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg w) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_eq_tsum, ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Real.rpow_nonneg
      (one_add_besselFreq_sq_pos T n).le s) (sq_nonneg _)) w.summable_bessel]
  simpa only [hw] using htsum

private lemma conv_hermitian {T s₁ s₂ : ℝ} (K : ℤ → ℤ → ℂ)
    (hK : ∀ n m : ℤ, K (-n) (-m) = star (K n m))
    (u : CircleBesselSobolev T s₁) (v : CircleBesselSobolev T s₂) (n : ℤ)
    (hs : Summable fun m : ℤ ↦ K n m * u.coeff (n - m) * v.coeff m) :
    (∑' m : ℤ, K (-n) m * u.coeff (-n - m) * v.coeff m) =
      star (∑' m : ℤ, K n m * u.coeff (n - m) * v.coeff m) := by
  have hconj : star (∑' m : ℤ, K n m * u.coeff (n - m) * v.coeff m) =
      ∑' m : ℤ, star (K n m * u.coeff (n - m) * v.coeff m) := by
    simpa [Complex.star_def, map_ofNat] using Complex.conjCLE.toContinuousLinearMap.map_tsum hs
  rw [hconj, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun m ↦ by
    simp only [Equiv.neg_apply, show -n - (-m) = -(n - m) by ring, hK n m, u.coeff_neg,
      v.coeff_neg, star_mul']

private def mkConvCLM {T s₁ s₂ s₃ : ℝ} (K : ℤ → ℤ → ℂ)
    (f : CircleBesselSobolev T s₁ → CircleBesselSobolev T s₂ → CircleBesselSobolev T s₃)
    (hf : ∀ u v n, (f u v).coeff n = ∑' m : ℤ, K n m * u.coeff (n - m) * v.coeff m)
    (hs : ∀ (u : CircleBesselSobolev T s₁) (v : CircleBesselSobolev T s₂) n,
      Summable fun m : ℤ ↦ K n m * u.coeff (n - m) * v.coeff m)
    (C : ℝ) (hbd : ∀ u v, ‖f u v‖ ≤ C * ‖u‖ * ‖v‖) :
    CircleBesselSobolev T s₁ →L[ℝ] CircleBesselSobolev T s₂ →L[ℝ]
      CircleBesselSobolev T s₃ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ f
    (fun u₁ u₂ v ↦ by
      ext n; rw [hf, coeff_add, hf, hf, ← (hs u₁ v n).tsum_add (hs u₂ v n)]
      exact tsum_congr fun m ↦ by simp only [coeff_add]; ring)
    (fun c u v ↦ by
      ext n; rw [hf, coeff_smul, hf, Complex.real_smul, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by simp only [coeff_smul, Complex.real_smul]; ring)
    (fun u v₁ v₂ ↦ by
      ext n; rw [hf, coeff_add, hf, hf, ← (hs u v₁ n).tsum_add (hs u v₂ n)]
      exact tsum_congr fun m ↦ by simp only [coeff_add]; ring)
    (fun c u v ↦ by
      ext n; rw [hf, coeff_smul, hf, Complex.real_smul, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by simp only [coeff_smul, Complex.real_smul]; ring)) C hbd

/-! ### 1. Bessel Multiplier Operator `besselShiftCLM` and Equivalence `besselShiftCLE` -/

private lemma besselShift_hermitian (T σ : ℝ) {c : ℤ → ℂ} (hc : ∀ n : ℤ, c (-n) = star (c n))
    (n : ℤ) : ((besselWeight T σ (-n) : ℝ) : ℂ) * c (-n) =
      star (((besselWeight T σ n : ℝ) : ℂ) * c n) := by
  simp only [besselWeight_neg_freq, hc n, star_mul', Complex.star_def, Complex.conj_ofReal,
    mul_comm]

private lemma besselShift_weight_bound (T σ : ℝ) {r s : ℝ} (hrs : r + σ ≤ s) (c : ℤ → ℂ)
    (n : ℤ) : besselWeight T r n * ‖((besselWeight T σ n : ℝ) : ℂ) * c n‖ ≤
      1 * (besselWeight T s n * ‖c n‖) := by
  rw [one_mul, norm_mul, Complex.norm_real, norm_besselWeight, ← mul_assoc,
    ← besselWeight_add T r σ n]
  exact mul_le_mul_of_nonneg_right (besselWeight_le_besselWeight T hrs n) (norm_nonneg _)

/-- The Bessel potential multiplier `Λ^σ` sending `u ∈ H^s` to `(w_{T,σ}(n) u_n)_n ∈ H^r`
whenever `r + σ ≤ s`. -/
def besselShiftCLM (T σ : ℝ) {r s : ℝ} (hrs : r + σ ≤ s) :
    CircleBesselSobolev T s →L[ℝ] CircleBesselSobolev T r :=
  LinearMap.mkContinuous
    { toFun u := ⟨fun n ↦ ((besselWeight T σ n : ℝ) : ℂ) * u.coeff n,
        besselShift_hermitian T σ u.coeff_neg,
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
          have hp := pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T r n) (norm_nonneg _))
            (besselShift_weight_bound T σ hrs u.coeff n) 2
          simpa only [one_mul, mul_pow, besselWeight_sq] using hp) u.summable_bessel⟩
      map_add' := fun u v ↦ by ext n; simp [mul_add]
      map_smul' := fun c u ↦ by
        ext n; simp only [coeff_smul, RingHom.id_apply, Complex.real_smul]; ring }
    1 fun u ↦ norm_le_of_forall_weight_le zero_le_one (besselShift_weight_bound T σ hrs u.coeff)

@[simp] theorem coeff_besselShiftCLM (T σ : ℝ) {r s : ℝ} (hrs : r + σ ≤ s)
    (u : CircleBesselSobolev T s) (n : ℤ) :
    (besselShiftCLM T σ hrs u).coeff n = ((besselWeight T σ n : ℝ) : ℂ) * u.coeff n := by rfl

/-- Contractive norm estimate `‖besselShiftCLM T σ hrs u‖ ≤ ‖u‖`. -/
theorem norm_besselShiftCLM_le (T σ : ℝ) {r s : ℝ} (hrs : r + σ ≤ s)
    (u : CircleBesselSobolev T s) : ‖besselShiftCLM T σ hrs u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using norm_le_of_forall_weight_le (v := besselShiftCLM T σ hrs u) (C := 1)
    zero_le_one (besselShift_weight_bound T σ hrs u.coeff)

@[simp] theorem besselShiftCLM_zero (T : ℝ) {r s : ℝ} (hrs : r + (0 : ℝ) ≤ s)
    (u : CircleBesselSobolev T s) :
    besselShiftCLM T 0 hrs u = inclusion (by linarith) u := by ext n; simp

@[simp] theorem besselShiftCLM_besselShiftCLM (T σ₁ σ₂ : ℝ) {q r s : ℝ} (hqr : q + σ₁ ≤ r)
    (hrs : r + σ₂ ≤ s) (u : CircleBesselSobolev T s) :
    besselShiftCLM T σ₁ hqr (besselShiftCLM T σ₂ hrs u) =
      besselShiftCLM T (σ₁ + σ₂) (by linarith) u := by
  ext n; simp only [coeff_besselShiftCLM, besselWeight_add]; push_cast; ring

/-- When `r + σ = s`, `besselShiftCLM T σ hrs.le` preserves the Sobolev norm isometrically. -/
theorem norm_besselShiftCLM_eq (T σ : ℝ) {r s : ℝ} (hrs : r + σ = s)
    (u : CircleBesselSobolev T s) : ‖besselShiftCLM T σ hrs.le u‖ = ‖u‖ := by
  refine le_antisymm (norm_besselShiftCLM_le T σ hrs.le u) ?_
  have hinv : besselShiftCLM T (-σ) (by linarith : s + (-σ) ≤ r) (besselShiftCLM T σ hrs.le u) =
      u := by
    rw [besselShiftCLM_besselShiftCLM]; ext n; simp [show -σ + σ = 0 by ring]
  simpa only [hinv] using
    norm_besselShiftCLM_le T (-σ) (by linarith : s + (-σ) ≤ r) (besselShiftCLM T σ hrs.le u)

/-- Continuous linear isomorphism `Λ^σ : H^s ≃L[ℝ] H^r` when `r + σ = s`. -/
def besselShiftCLE (T σ : ℝ) {r s : ℝ} (hrs : r + σ = s) :
    CircleBesselSobolev T s ≃L[ℝ] CircleBesselSobolev T r :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (besselShiftCLM T σ hrs.le)
    (besselShiftCLM T (-σ) (by linarith : s + (-σ) ≤ r))
    (by ext v n; simp [show σ + -σ = 0 by ring])
    (by ext u n; simp [show -σ + σ = 0 by ring])

@[simp] theorem besselShiftCLE_apply (T σ : ℝ) {r s : ℝ} (hrs : r + σ = s)
    (u : CircleBesselSobolev T s) :
    besselShiftCLE T σ hrs u = besselShiftCLM T σ hrs.le u := by rfl

@[simp] theorem besselShiftCLE_symm_apply (T σ : ℝ) {r s : ℝ} (hrs : r + σ = s)
    (v : CircleBesselSobolev T r) :
    (besselShiftCLE T σ hrs).symm v = besselShiftCLM T (-σ) (by linarith : s + (-σ) ≤ r) v := by
  rfl

/-! ### 2. Bilinear Sobolev Multiplication Action (`r > 1 / 2`, `-r ≤ t ≤ r`) -/

/-- Absolute Fourier convolution summability for `u ∈ H^r` and `v ∈ H^t` when `-r ≤ t ≤ r`. -/
theorem summable_coeff_mul (T : ℝ) {r t : ℝ} (ht₁ : -r ≤ t) (ht₂ : t ≤ r)
    (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t) (n : ℤ) :
    Summable fun m : ℤ ↦ u.coeff (n - m) * v.coeff m := by
  let C := 2 ^ (|t| / 2) * besselWeight T (-t) n
  have hC : 0 ≤ C := mul_nonneg (by positivity) (besselWeight_nonneg _ _ _)
  have hu := (Equiv.subLeft n).summable_iff.2 (summable_besselWeight_mul_norm_sq u)
  refine Summable.of_norm_bounded ((summable_mul_of_summable_sq hu
    (summable_besselWeight_mul_norm_sq v)).mul_left C) fun m ↦ ?_
  have hp := besselWeight_add_freq_le T (-t) (-(n - m)) n
  simp only [neg_sub, sub_add_cancel, abs_neg] at hp
  rw [show m - n = -(n - m) by ring, besselWeight_neg_freq] at hp
  have hw : besselWeight T (-r) (n - m) * besselWeight T (-t) m ≤ C := by
    refine (mul_le_mul_of_nonneg_left hp (besselWeight_nonneg _ _ _)).trans ?_
    rw [show besselWeight T (-r) (n - m) * (2 ^ (|t| / 2) * besselWeight T |t| (n - m) *
        besselWeight T (-t) n) = C * besselWeight T (|t| - r) (n - m) by
      rw [show |t| - r = -r + |t| by ring, besselWeight_add]; dsimp [C]; ring]
    exact mul_le_of_le_one_right hC ((besselWeight_le_besselWeight T
      (sub_nonpos.2 (abs_le.2 ⟨ht₁, ht₂⟩)) (n - m)).trans_eq (besselWeight_zero_left T _))
  have hid : ‖u.coeff (n - m) * v.coeff m‖ =
      (besselWeight T (-r) (n - m) * besselWeight T (-t) m) *
        ((besselWeight T r (n - m) * ‖u.coeff (n - m)‖) *
          (besselWeight T t m * ‖v.coeff m‖)) := by
    rw [norm_mul, show (besselWeight T (-r) (n - m) * besselWeight T (-t) m) *
        ((besselWeight T r (n - m) * ‖u.coeff (n - m)‖) * (besselWeight T t m * ‖v.coeff m‖)) =
      (besselWeight T r (n - m) * besselWeight T (-r) (n - m)) *
        (besselWeight T t m * besselWeight T (-t) m) * (‖u.coeff (n - m)‖ * ‖v.coeff m‖) by ring,
      besselWeight_mul_neg_order, besselWeight_mul_neg_order, one_mul, one_mul]
  exact hid ▸ mul_le_mul_of_nonneg_right hw (mul_nonneg (wnorm_nn _ _ _ _) (wnorm_nn _ _ _ _))

private lemma mulAction_nonneg_bound {T : ℝ} (hT : 0 < T) {r t : ℝ} (hr : 1 / 2 < r)
    (ht0 : 0 ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t) :
    Summable (fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ t *
      ‖∑' m : ℤ, u.coeff (n - m) * v.coeff m‖ ^ 2) ∧
      ∀ w : CircleBesselSobolev T t,
        (∀ n : ℤ, w.coeff n = ∑' m : ℤ, u.coeff (n - m) * v.coeff m) →
        ‖w‖ ≤ 2 * 2 ^ t * negWeightL2Norm T r * ‖u‖ * ‖v‖ := by
  let a₁ := fun k ↦ besselWeight T 0 k * ‖u.coeff k‖
  let b₁ := fun m ↦ besselWeight T t m * ‖v.coeff m‖
  let a₂ := fun k ↦ besselWeight T r k * ‖u.coeff k‖
  let b₂ := fun m ↦ besselWeight T (-r) m * (besselWeight T t m * ‖v.coeff m‖)
  have hM := mul_nonneg (mul_nonneg (negWeightL2Norm_nonneg T r) (norm_nonneg u)) (norm_nonneg v)
  have hpt (n m : ℤ) : besselWeight T t n * ‖u.coeff (n - m) * v.coeff m‖ ≤
      2 ^ t * (a₁ (n - m) * b₁ m) + 2 ^ t * (1 * (a₂ (n - m) * b₂ m)) := by
    have ha1 : 0 ≤ a₁ (n - m) * b₁ m := mul_nonneg (wnorm_nn _ _ _ _) (wnorm_nn _ _ _ _)
    have ha2 : 0 ≤ a₂ (n - m) * b₂ m :=
      mul_nonneg (wnorm_nn _ _ _ _) (mul_nonneg (besselWeight_nonneg _ _ _) (wnorm_nn _ _ _ _))
    have htri : |(n : ℝ)| ≤ |((n - m : ℤ) : ℝ)| + |(m : ℝ)| := by
      simpa only [Int.cast_sub, sub_add_cancel] using abs_add_le ((n - m : ℤ) : ℝ) m
    rw [norm_mul, one_mul]
    rcases le_or_gt |(n - m : ℤ)| |(m : ℤ)| with hkm | hmk
    · have hn : |(n : ℝ)| ≤ 2 * |(m : ℝ)| := by
        have : |((n - m : ℤ) : ℝ)| ≤ |(m : ℝ)| := by exact_mod_cast hkm
        linarith
      have hw := besselWeight_le_mul_of_abs_le hT (by norm_num : (1 : ℝ) ≤ 2) ht0 hn
      refine ((mul_le_mul_of_nonneg_right hw
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by dsimp [a₁, b₁]; rw [besselWeight_zero_left]; ring)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) ha2))
    · have hn : |(n : ℝ)| ≤ 2 * |((n - m : ℤ) : ℝ)| := by
        have : |(m : ℝ)| ≤ |((n - m : ℤ) : ℝ)| := by exact_mod_cast hmk.le
        linarith
      have hw1 := besselWeight_le_mul_of_abs_le hT (by norm_num : (1 : ℝ) ≤ 2) ht0 (k := n - m) hn
      have hw2 := besselWeight_le_mul_of_abs_le_nonpos hT le_rfl (by linarith : t - r ≤ 0)
        (m := m) (k := n - m) (by rw [one_mul]; exact_mod_cast hmk.le)
      rw [Real.one_rpow, one_mul] at hw2
      have hw3 : besselWeight T t (n - m) ≤
          besselWeight T r (n - m) * (besselWeight T (-r) m * besselWeight T t m) := by
        rw [show besselWeight T t (n - m) = besselWeight T r (n - m) *
              besselWeight T (t - r) (n - m) by rw [← besselWeight_add]; congr 1; ring,
            show besselWeight T (-r) m * besselWeight T t m = besselWeight T (t - r) m by
              rw [← besselWeight_add]; congr 1; ring]
        exact mul_le_mul_of_nonneg_left hw2 (besselWeight_nonneg _ _ _)
      have htot := hw1.trans (mul_le_mul_of_nonneg_left hw3 (by positivity))
      refine ((mul_le_mul_of_nonneg_right htot
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by dsimp [a₂, b₂]; ring)).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) ha1))
  have hres := bessel_conv_bound (K₁ := 2 ^ t) (K₂ := 2 ^ t)
    (fun n m ↦ u.coeff (n - m) * v.coeff m) (summable_coeff_mul T (by linarith) ht₂ u v)
    (by positivity) (by positivity) hM hM (wnorm_nn T 0 u.coeff) (wnorm_nn T t v.coeff)
    (wnorm_nn T r u.coeff) (fun m ↦ mul_nonneg (besselWeight_nonneg _ _ _) (wnorm_nn _ _ _ _))
    (fun _ ↦ zero_le_one) hpt (bessel_l1_l2_eLpNorm_le hT hr (by ring : (0 : ℝ) - r = -r) u v)
    (by simpa only [ENNReal.ofReal_one, one_mul] using bessel_l2_l1_eLpNorm_le hT hr u v)
  exact ⟨hres.1, fun w hw ↦ (hres.2 w hw).trans_eq (by ring)⟩

private lemma mulAction_neg_bound {T : ℝ} (hT : 0 < T) {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht0 : t < 0) (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t) :
    Summable (fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ t *
      ‖∑' m : ℤ, u.coeff (n - m) * v.coeff m‖ ^ 2) ∧
      ∀ w : CircleBesselSobolev T t,
        (∀ n : ℤ, w.coeff n = ∑' m : ℤ, u.coeff (n - m) * v.coeff m) →
        ‖w‖ ≤ 2 * 2 ^ |t| * negWeightL2Norm T r * ‖u‖ * ‖v‖ := by
  let p := -t; have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hpr : p ≤ r := by dsimp [p]; linarith
  have htp : -p = t := by dsimp [p]; ring
  let C := 2 * 2 ^ p * negWeightL2Norm T r
  let c : ℤ → ℂ := fun n ↦ ∑' m : ℤ, u.coeff (n - m) * v.coeff m
  have hc_sym (n : ℤ) : c (-n) = star (c n) := by
    simpa only [one_mul] using conv_hermitian (fun _ _ ↦ 1) (fun _ _ ↦ by simp) u v n
      (by simpa only [one_mul] using summable_coeff_mul T ht₁ (by linarith) u v n)
  let uRefl : CircleBesselSobolev T r := ⟨fun k ↦ u.coeff (-k),
    fun k ↦ by simpa only [neg_neg] using u.coeff_neg (-k),
    ((Equiv.neg ℤ).summable_iff.2 u.summable_bessel).congr fun k ↦ by simp⟩
  have huRefl : ‖uRefl‖ = ‖u‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <|
    by rw [norm_sq_eq_tsum, norm_sq_eq_tsum, ← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun k ↦
      by simp [uRefl]
  have hfin (F : Finset ℤ) : ∑ n ∈ F, (1 + besselFreq T n ^ 2) ^ t * ‖c n‖ ^ 2 ≤
      (C * ‖u‖ * ‖v‖) ^ 2 := by
    let F' : Finset ℤ := F ∪ F.image Neg.neg
    have hF'neg (n : ℤ) : (-n ∈ F') ↔ (n ∈ F') := by
      simp only [F', Finset.mem_union, Finset.mem_image]; constructor <;>
        rintro (h | ⟨k, hk, hkn⟩) <;> [exact Or.inr ⟨-n, h, neg_neg n⟩;
          exact Or.inl ((by omega : k = n) ▸ hk); exact Or.inr ⟨n, h, rfl⟩;
          exact Or.inl ((by omega : k = -n) ▸ hk)]
    let w : CircleBesselSobolev T p :=
      ⟨fun n ↦ if n ∈ F' then ((besselWeight T (-p) n ^ 2 : ℝ) : ℂ) * star (c n) else 0,
       fun n ↦ by by_cases hn : n ∈ F' <;> simp [hn, hF'neg n, besselWeight_neg_freq, hc_sym n],
       summable_of_ne_finset_zero (s := F') fun n hn ↦ by simp [hn]⟩
    let S : ℝ := ∑ n ∈ F', (1 + besselFreq T n ^ 2) ^ t * ‖c n‖ ^ 2
    have hw_norm_sq : ‖w‖ ^ 2 = S := by
      rw [norm_sq_eq_tsum, tsum_eq_sum (s := F') fun n hn ↦ by simp [w, hn]]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← htp, ← besselWeight_sq T (-p) n, ← besselWeight_sq T p n]
      simp only [w, hn, ↓reduceIte, norm_mul, Complex.norm_real, norm_pow, norm_besselWeight,
        norm_star]
      calc besselWeight T p n ^ 2 * (besselWeight T (-p) n ^ 2 * ‖c n‖) ^ 2
          = (besselWeight T p n * besselWeight T (-p) n) ^ 2 *
              (besselWeight T (-p) n ^ 2 * ‖c n‖ ^ 2) := by ring
        _ = besselWeight T (-p) n ^ 2 * ‖c n‖ ^ 2 := by
            rw [besselWeight_mul_neg_order, one_pow, one_mul]
    let uw : CircleBesselSobolev T p := ⟨fun m ↦ ∑' n : ℤ, uRefl.coeff (m - n) * w.coeff n,
      fun m ↦ by
        simpa only [one_mul] using conv_hermitian (fun _ _ ↦ 1) (fun _ _ ↦ by simp) uRefl w m
          (by simpa only [one_mul] using summable_coeff_mul T (by linarith) hpr uRefl w m),
      (mulAction_nonneg_bound hT hr hp0 hpr uRefl w).1⟩
    have hSc : (S : ℂ) = ∑' m : ℤ, uw.coeff m * v.coeff m := by
      have h1 : (S : ℂ) = ∑ n ∈ F', w.coeff n * c n := by
        push_cast [S]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hmc : c n * star (c n) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
          simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' (c n)
        simp only [w, hn, ↓reduceIte, ← htp, ← besselWeight_sq T (-p) n, mul_assoc,
          mul_comm (star (c n))]
        rw [hmc]; push_cast; ring
      have h2 : ∑ n ∈ F', w.coeff n * c n =
          ∑' m : ℤ, ∑ n ∈ F', w.coeff n * (u.coeff (n - m) * v.coeff m) := by
        simpa only [c, ← tsum_mul_left] using (Summable.tsum_finsetSum fun n _ ↦
          (summable_coeff_mul T ht₁ (by linarith) u v n).mul_left (w.coeff n)).symm
      rw [h1, h2]; refine tsum_congr fun m ↦ ?_
      have hfin_uw : ∑ n ∈ F', w.coeff n * (u.coeff (n - m) * v.coeff m) =
          (∑ n ∈ F', uRefl.coeff (m - n) * w.coeff n) * v.coeff m := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [uRefl, show -(m - n) = n - m by ring]; ring
      rw [hfin_uw]; congr 1; exact (tsum_eq_sum fun n hn ↦ by simp [w, hn]).symm
    have hS_le : S ≤ C * ‖u‖ * ‖w‖ * ‖v‖ := by
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ by positivity
      have huw := (mulAction_nonneg_bound hT hr hp0 hpr uRefl w).2 uw (fun _ ↦ rfl)
      have hcs := (tsum_norm_mul_le (by dsimp [p]; ring) uw v).2
      rw [← hSc, Complex.norm_real, Real.norm_of_nonneg hS0] at hcs
      calc S ≤ ‖uw‖ * ‖v‖ := hcs
        _ ≤ (C * ‖uRefl‖ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right huw (norm_nonneg v)
        _ = C * ‖u‖ * ‖w‖ * ‖v‖ := by rw [huRefl]
    have hS_sq : S ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
      rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
      · rw [← hw_norm_sq, ← hw0, sq, mul_zero]; exact sq_nonneg _
      · exact (hw_norm_sq ▸ pow_le_pow_left₀ (norm_nonneg w)
          (le_of_mul_le_mul_right (by linarith [show ‖w‖ * ‖w‖ = S by rw [← sq, hw_norm_sq]])
            hwpos) 2)
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ by
      positivity).trans hS_sq
  refine ⟨summable_of_sum_le (fun _ ↦ by positivity) hfin, fun w hw ↦ ?_⟩
  have hCnn : 0 ≤ C * ‖u‖ * ‖v‖ := by
    have := negWeightL2Norm_nonneg T r; dsimp [C]; positivity
  rw [show 2 * 2 ^ |t| * negWeightL2Norm T r * ‖u‖ * ‖v‖ = C * ‖u‖ * ‖v‖ by
    dsimp [C, p]; rw [abs_of_neg ht0]]
  refine (pow_le_pow_iff_left₀ (norm_nonneg w) hCnn two_ne_zero).1 ?_
  rw [norm_sq_eq_tsum]
  exact Real.tsum_le_of_sum_le (fun _ ↦ by positivity) (fun F ↦ by simpa only [hw] using hfin F)

private lemma mulAction_bound {T : ℝ} (hT : 0 < T) {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t) :
    Summable (fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ t *
      ‖∑' m : ℤ, u.coeff (n - m) * v.coeff m‖ ^ 2) ∧
      ∀ w : CircleBesselSobolev T t,
        (∀ n : ℤ, w.coeff n = ∑' m : ℤ, u.coeff (n - m) * v.coeff m) →
        ‖w‖ ≤ 2 * 2 ^ |t| * negWeightL2Norm T r * ‖u‖ * ‖v‖ := by
  rcases le_or_gt 0 t with ht0 | ht0
  · simpa only [abs_of_nonneg ht0] using mulAction_nonneg_bound hT hr ht0 ht₂ u v
  · exact mulAction_neg_bound hT hr ht₁ ht0 u v

private def mulActionAux (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t) :
    CircleBesselSobolev T t where
  coeff n := ∑' m : ℤ, u.coeff (n - m) * v.coeff m
  coeff_neg n := by
    simpa only [one_mul] using conv_hermitian (fun _ _ ↦ 1) (fun _ _ ↦ by simp) u v n
      (by simpa only [one_mul] using summable_coeff_mul T ht₁ ht₂ u v n)
  summable_bessel := (mulAction_bound hT.out hr ht₁ ht₂ u v).1

/-- Bilinear Sobolev multiplication action `H^r × H^t → H^t` via discrete Fourier convolution,
for `1 / 2 < r` and `-r ≤ t ≤ r`. -/
def mulActionCLM (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) :
    CircleBesselSobolev T r →L[ℝ] CircleBesselSobolev T t →L[ℝ] CircleBesselSobolev T t :=
  mkConvCLM (fun _ _ ↦ 1) (mulActionAux T hr ht₁ ht₂)
    (fun u v n ↦ by simp [mulActionAux])
    (fun u v n ↦ by simpa only [one_mul] using summable_coeff_mul T ht₁ ht₂ u v n)
    (2 * 2 ^ |t| * negWeightL2Norm T r) fun u v ↦
      (mulAction_bound hT.out hr ht₁ ht₂ u v).2 (mulActionAux T hr ht₁ ht₂ u v) (fun _ ↦ rfl)

@[simp] theorem coeff_mulActionCLM (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t)
    (n : ℤ) :
    (mulActionCLM T hr ht₁ ht₂ u v).coeff n = ∑' m : ℤ, u.coeff (n - m) * v.coeff m := by rfl

/-- At `t = r`, `mulActionCLM` coincides with the Banach algebra multiplication `mulCLM`. -/
theorem mulActionCLM_eq_mulCLM (T : ℝ) [Fact (0 < T)] {r : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ r) (ht₂ : r ≤ r) (u v : CircleBesselSobolev T r) :
    mulActionCLM T hr ht₁ ht₂ u v = mulCLM T hr u v := by ext n; simp [coeff_mulCLM]

/-- Compatibility of `mulActionCLM` with Sobolev inclusions in the second argument. -/
theorem inclusion_mulActionCLM (T : ℝ) [Fact (0 < T)] {r s t : ℝ} (hr : 1 / 2 < r)
    (hs₁ : -r ≤ s) (hs₂ : s ≤ r) (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (hst : s ≤ t)
    (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t) :
    inclusion hst (mulActionCLM T hr ht₁ ht₂ u v) =
      mulActionCLM T hr hs₁ hs₂ u (inclusion hst v) := by ext n; simp

/-- Compatibility of `mulActionCLM` with Sobolev inclusions in the first argument. -/
theorem mulActionCLM_inclusion_left (T : ℝ) [Fact (0 < T)] {r s t : ℝ} (hr : 1 / 2 < r)
    (hrs : r ≤ s) (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T s)
    (v : CircleBesselSobolev T t) :
    mulActionCLM T hr ht₁ ht₂ (inclusion hrs u) v =
      mulActionCLM T (hr.trans_le hrs) (by linarith) (by linarith) u v := by ext n; simp

/-- On supercritical spaces `1 / 2 < t ≤ r`, `mulActionCLM` represents pointwise multiplication
of periodic representatives. -/
@[simp] theorem toPeriodicFun_mulActionCLM (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht : 1 / 2 < t) (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T r)
    (v : CircleBesselSobolev T t) (x : ℝ) :
    toPeriodicFun T ht (mulActionCLM T hr ht₁ ht₂ u v) x =
      toPeriodicFun T (ht.trans_le ht₂) u x * toPeriodicFun T ht v x := by
  have heq : mulActionCLM T hr ht₁ ht₂ u v = mulCLM T ht (inclusion ht₂ u) v := by
    ext n; simp [coeff_mulCLM]
  rw [heq, toPeriodicFun_mulCLM, toPeriodicFun_inclusion]

/-- **Extended Sobolev Leibniz Rule** for `mulActionCLM` when `r > 3 / 2` and `1 - r ≤ t - 1`,
`t ≤ r`. -/
theorem derivCLM_mulActionCLM (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 3 / 2 < r)
    (ht₁ : 1 - r ≤ t - 1) (ht₂ : t ≤ r) (u : CircleBesselSobolev T r)
    (v : CircleBesselSobolev T t) :
    derivCLM T (by linarith : (t - 1) + 1 ≤ t)
        (mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ t) ht₂ u v) =
      mulActionCLM T (by linarith : 1 / 2 < r - 1) (by linarith : -(r - 1) ≤ t - 1)
          (by linarith : t - 1 ≤ r - 1)
          (derivCLM T (by linarith : (r - 1) + 1 ≤ r) u) (inclusion (by linarith : t - 1 ≤ t) v) +
        mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ t - 1)
          (by linarith : t - 1 ≤ r) u (derivCLM T (by linarith : (t - 1) + 1 ≤ t) v) := by
  let L := (derivCLM T (by linarith : (t - 1) + 1 ≤ t)).comp
    (mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ t) ht₂ u)
  let R := (mulActionCLM T (by linarith : 1 / 2 < r - 1) (by linarith : -(r - 1) ≤ t - 1)
      (by linarith : t - 1 ≤ r - 1) (derivCLM T (by linarith : (r - 1) + 1 ≤ r) u)).comp
        (inclusion (by linarith : t - 1 ≤ t)) +
    (mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ t - 1) (by linarith : t - 1 ≤ r)
      u).comp (derivCLM T (by linarith : (t - 1) + 1 ≤ t))
  have hLR (N : ℕ) : L (truncProj T t t N v) = R (truncProj T t t N v) := by
    let vN := truncProj T t r N v
    have hmul : mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ t) ht₂ u
        (inclusion ht₂ vN) = inclusion ht₂ (mulCLM T (by linarith : 1 / 2 < r) u vN) := by
      ext n; simp [coeff_mulCLM]
    have hderiv : derivCLM T (by linarith : (t - 1) + 1 ≤ t)
          (inclusion ht₂ (mulCLM T (by linarith : 1 / 2 < r) u vN)) =
        inclusion (by linarith : t - 1 ≤ r - 1) (derivCLM T (by linarith : (r - 1) + 1 ≤ r)
          (mulCLM T (by linarith : 1 / 2 < r) u vN)) := by ext n; simp
    change derivCLM T _ (mulActionCLM T _ _ _ u (truncProj T t t N v)) = _
    rw [show truncProj T t t N v = inclusion ht₂ vN by ext n; simp [vN], hmul, hderiv,
      derivCLM_mulCLM T hr u vN, map_add]; ext n
    simp only [R, vN, add_apply, ContinuousLinearMap.comp_apply, coeff_add, coeff_inclusion,
      coeff_mulCLM, coeff_mulActionCLM, coeff_derivCLM, coeff_truncProj]
  exact tendsto_nhds_unique ((L.continuous.tendsto v).comp (tendsto_truncProj T t v))
    (((R.continuous.tendsto v).comp (tendsto_truncProj T t v)).congr fun N ↦ (hLR N).symm)

/-- Explicit bilinear operator norm bound for `mulActionCLM`. -/
theorem norm_mulActionCLM_le (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t) :
    ‖mulActionCLM T hr ht₁ ht₂ u v‖ ≤ ‖mulActionCLM T hr ht₁ ht₂‖ * ‖u‖ * ‖v‖ :=
  (mulActionCLM T hr ht₁ ht₂).le_opNorm₂ u v

/-- Existence of a positive constant `C > 0` with
`‖mulActionCLM T hr ht₁ ht₂ u v‖ ≤ C ‖u‖ ‖v‖`. -/
theorem exists_pos_norm_mulActionCLM_le (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) :
    ∃ C > 0, ∀ (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T t),
      ‖mulActionCLM T hr ht₁ ht₂ u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨max 1 ‖mulActionCLM T hr ht₁ ht₂‖, lt_max_of_lt_left zero_lt_one, fun u v ↦
    ((mulActionCLM T hr ht₁ ht₂).le_opNorm₂ u v).trans (by gcongr; exact le_max_right _ _)⟩

/-- **Moser's Tame Product Estimate.** For `1 / 2 < r` and `r ≤ t`, there exists `C > 0` such that
`‖u * v‖_{H^t} ≤ C (‖u‖_{H^r} ‖v‖_{H^t} + ‖u‖_{H^t} ‖v‖_{H^r})` for all `u, v ∈ H^t`. -/
theorem exists_pos_norm_mulCLM_tame_le (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (hrt : r ≤ t) :
    ∃ C > 0, ∀ u v : CircleBesselSobolev T t,
      ‖mulCLM T (hr.trans_le hrt) u v‖ ≤
        C * (‖inclusion hrt u‖ * ‖v‖ + ‖u‖ * ‖inclusion hrt v‖) := by
  let C₀ : ℝ := 2 ^ t * negWeightL2Norm T r
  refine ⟨max 1 C₀, lt_max_of_lt_left zero_lt_one, fun u v ↦ ?_⟩
  let u_r := inclusion hrt u; let v_r := inclusion hrt v
  let a₁ := fun k ↦ besselWeight T 0 k * ‖u_r.coeff k‖
  let b₁ := fun m ↦ besselWeight T t m * ‖v.coeff m‖
  let a₂ := fun k ↦ besselWeight T t k * ‖u.coeff k‖
  let b₂ := fun m ↦ besselWeight T (-r) m * (besselWeight T r m * ‖v_r.coeff m‖)
  have ht0 : 0 ≤ t := by linarith
  have hpt (n m : ℤ) : besselWeight T t n * ‖u.coeff (n - m) * v.coeff m‖ ≤
      2 ^ t * (a₁ (n - m) * b₁ m) + 2 ^ t * (1 * (a₂ (n - m) * b₂ m)) := by
    have ha1 : 0 ≤ a₁ (n - m) * b₁ m := mul_nonneg (wnorm_nn _ _ _ _) (wnorm_nn _ _ _ _)
    have ha2 : 0 ≤ a₂ (n - m) * b₂ m :=
      mul_nonneg (wnorm_nn _ _ _ _) (mul_nonneg (besselWeight_nonneg _ _ _) (wnorm_nn _ _ _ _))
    have htri : |(n : ℝ)| ≤ |((n - m : ℤ) : ℝ)| + |(m : ℝ)| := by
      simpa only [Int.cast_sub, sub_add_cancel] using abs_add_le ((n - m : ℤ) : ℝ) m
    rw [norm_mul, one_mul]
    rcases le_or_gt |(n - m : ℤ)| |(m : ℤ)| with hkm | hmk
    · have hn : |(n : ℝ)| ≤ 2 * |(m : ℝ)| := by
        have : |((n - m : ℤ) : ℝ)| ≤ |(m : ℝ)| := by exact_mod_cast hkm
        linarith
      have hw := besselWeight_le_mul_of_abs_le hT.out (by norm_num : (1 : ℝ) ≤ 2) ht0 hn
      refine ((mul_le_mul_of_nonneg_right hw
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by simp only [a₁, b₁, u_r, coeff_inclusion, besselWeight_zero_left]; ring)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) ha2))
    · have hn : |(n : ℝ)| ≤ 2 * |((n - m : ℤ) : ℝ)| := by
        have : |(m : ℝ)| ≤ |((n - m : ℤ) : ℝ)| := by exact_mod_cast hmk.le
        linarith
      have hw := besselWeight_le_mul_of_abs_le hT.out (by norm_num : (1 : ℝ) ≤ 2) ht0
        (k := n - m) hn
      have hbm : b₂ m = ‖v.coeff m‖ := by
        simp only [b₂, v_r, coeff_inclusion]
        rw [← mul_assoc, mul_comm (besselWeight T (-r) m), besselWeight_mul_neg_order, one_mul]
      refine ((mul_le_mul_of_nonneg_right hw
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by dsimp [a₂]; rw [hbm]; ring)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) ha1))
  have hM₁ := mul_nonneg (mul_nonneg (negWeightL2Norm_nonneg T r) (norm_nonneg u_r))
    (norm_nonneg v)
  have hM₂ := mul_nonneg (mul_nonneg (negWeightL2Norm_nonneg T r) (norm_nonneg u))
    (norm_nonneg v_r)
  have hres := bessel_conv_bound (K₁ := 2 ^ t) (K₂ := 2 ^ t)
    (fun n m ↦ u.coeff (n - m) * v.coeff m)
    (summable_coeff_mul T (by linarith) le_rfl u v)
    (by positivity) (by positivity) hM₁ hM₂ (wnorm_nn T 0 u_r.coeff) (wnorm_nn T t v.coeff)
    (wnorm_nn T t u.coeff) (fun m ↦ mul_nonneg (besselWeight_nonneg _ _ _) (wnorm_nn _ _ _ _))
    (fun _ ↦ zero_le_one) hpt
    (bessel_l1_l2_eLpNorm_le hT.out hr (by ring : (0 : ℝ) - r = -r) u_r v)
    (by simpa only [ENNReal.ofReal_one, one_mul] using bessel_l2_l1_eLpNorm_le hT.out hr u v_r)
  refine (hres.2 (mulCLM T (hr.trans_le hrt) u v) (fun n ↦ by simp [coeff_mulCLM])).trans ?_
  rw [show 2 ^ t * (negWeightL2Norm T r * ‖u_r‖ * ‖v‖) +
      2 ^ t * (negWeightL2Norm T r * ‖u‖ * ‖v_r‖) =
    C₀ * (‖u_r‖ * ‖v‖ + ‖u‖ * ‖v_r‖) by dsimp [C₀]; ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 3. Lannes, Taylor, and Kato–Ponce Bessel Commutators -/

private lemma summable_besselCommutator_term {T : ℝ} {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1) (g : CircleBesselSobolev T (r + 1))
    (h : CircleBesselSobolev T (t - 1)) (n : ℤ) :
    Summable fun m : ℤ ↦
      ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) * g.coeff (n - m) * h.coeff m := by
  have h1 := (summable_coeff_mul T (by linarith : -(r + 1) ≤ t - 1) (by linarith : t - 1 ≤ r + 1)
    g h n).mul_left ((besselWeight T t n : ℝ) : ℂ)
  have h2 := summable_coeff_mul T (by linarith : -(r + 1) ≤ -1) (by linarith : (-1 : ℝ) ≤ r + 1)
    g (besselShiftCLM T t (by linarith : (-1 : ℝ) + t ≤ t - 1) h) n
  exact (h1.sub h2).congr fun m ↦ by simp only [coeff_besselShiftCLM, Complex.ofReal_sub]; ring

private lemma abs_besselWeight_sub_le_of_two_mul_le {T t : ℝ} (hT : 0 < T) {n m : ℤ}
    (hnm : 2 * |((n - m : ℤ) : ℝ)| ≤ |(m : ℝ)|) :
    |besselWeight T t n - besselWeight T t m| ≤
      |t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) *
        besselWeight T 1 (n - m) * besselWeight T (t - 1) m := by
  set ξ₁ : ℝ := besselFreq T m; set ξ₂ : ℝ := besselFreq T n
  let M : ℝ := |t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) * besselWeight T (t - 1) m
  have hderiv (x : ℝ) (_ : x ∈ Set.uIcc ξ₁ ξ₂) :
      HasDerivWithinAt (fun y : ℝ ↦ (1 + y ^ 2) ^ (t / 2))
        (t * x * (1 + x ^ 2) ^ ((t - 2) / 2)) (Set.uIcc ξ₁ ξ₂) x := by
    have hd : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add 1
    convert (HasDerivAt.rpow_const (p := t / 2) hd (Or.inl (by positivity))).hasDerivWithinAt
      (s := Set.uIcc ξ₁ ξ₂) using 1
    rw [show t / 2 - 1 = (t - 2) / 2 by ring]; ring
  have hdiff : |ξ₂ - ξ₁| ≤ |ξ₁| / 2 := by
    rw [show ξ₂ - ξ₁ = besselFreq T (n - m) by
        simp only [ξ₂, ξ₁, besselFreq_def, Int.cast_sub]; ring, abs_besselFreq hT,
      abs_besselFreq hT, show 2 * π * |(m : ℝ)| / T / 2 = 2 * π * (|(m : ℝ)| / 2) / T by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hT.le
  have hbound : ∀ x ∈ Set.uIcc ξ₁ ξ₂, ‖t * x * (1 + x ^ 2) ^ ((t - 2) / 2)‖ ≤ M := by
    intro x hx
    have hx_sub := abs_sub_le_of_mem_uIcc hx
    have hx_lo : |ξ₁| / 2 ≤ |x| := by
      have := abs_sub_abs_le_abs_sub ξ₁ x; rw [abs_sub_comm] at this; linarith
    have hx_hi : |x| ≤ 3 / 2 * |ξ₁| := by
      have := abs_add_le (x - ξ₁) ξ₁; rw [sub_add_cancel] at this; linarith
    have h1x_lo : (1 / 4 : ℝ) * (1 + ξ₁ ^ 2) ≤ 1 + x ^ 2 := by
      nlinarith [sq_abs x, sq_abs ξ₁, abs_nonneg ξ₁, abs_nonneg x]
    have h1x_hi : 1 + x ^ 2 ≤ (9 / 4 : ℝ) * (1 + ξ₁ ^ 2) := by
      nlinarith [sq_abs x, sq_abs ξ₁, abs_nonneg ξ₁, abs_nonneg x]
    have hpow_le : (1 + x ^ 2) ^ ((t - 1) / 2) ≤
        max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) * besselWeight T (t - 1) m := by
      rw [besselWeight_def]; rcases le_or_gt 0 (t - 1) with ht1 | ht1
      · refine ((Real.rpow_le_rpow (by positivity) h1x_hi (div_nonneg ht1 zero_le_two)).trans_eq
          ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        rw [Real.mul_rpow (by norm_num) (by positivity),
          show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          mul_div_cancel₀ _ two_ne_zero]
      · refine ((Real.rpow_le_rpow_of_nonpos (by positivity) h1x_lo
          (div_nonpos_of_nonpos_of_nonneg ht1.le zero_le_two)).trans_eq ?_).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        rw [Real.mul_rpow (by norm_num) (by positivity),
          show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 2; ring
    have hx_le : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) ((t - 2) / 2))]
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le (abs_nonneg t))
      (by positivity)).trans_eq (by rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
      )).trans ((mul_le_mul_of_nonneg_left hpow_le (abs_nonneg t)).trans_eq (by dsimp [M]; ring))
  have hmvt := (convex_uIcc ξ₁ ξ₂).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [Real.norm_eq_abs] at hmvt
  rw [← besselWeight_def, ← besselWeight_def, show ξ₂ - ξ₁ = besselFreq T (n - m) by
    simp only [ξ₂, ξ₁, besselFreq_def, Int.cast_sub]; ring] at hmvt
  have hfreq : |besselFreq T (n - m)| ≤ besselWeight T 1 (n - m) := by
    simpa only [zero_add, besselWeight_zero_left, mul_one] using
      abs_besselFreq_mul_besselWeight_le T 0 (n - m)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (abs_nonneg t)
    (le_max_of_le_right (Real.rpow_nonneg zero_le_two _))) (besselWeight_nonneg _ _ _)
  exact (hmvt.trans (mul_le_mul_of_nonneg_left hfreq hM)).trans_eq (by dsimp [M]; ring)

private lemma besselCommutator_split_le {T t : ℝ} (hT : 0 < T) (n m : ℤ) :
    |besselWeight T t n - besselWeight T t m| ≤
      (|t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) + 2) *
          besselWeight T 1 (n - m) * besselWeight T (t - 1) m +
        if |(m : ℝ)| < 2 * |((n - m : ℤ) : ℝ)| then besselWeight T t n else 0 := by
  let K₁ : ℝ := |t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) + 2
  split_ifs with hlt
  · have hw1 := besselWeight_le_mul_of_abs_le hT (by norm_num : (1 : ℝ) ≤ 2) zero_le_one hlt.le
    rw [Real.rpow_one] at hw1
    have h0 : 0 ≤ |t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) := by positivity
    have hK : 2 ≤ K₁ := by dsimp [K₁]; linarith
    have htm : besselWeight T t m ≤ K₁ * besselWeight T 1 (n - m) * besselWeight T (t - 1) m := by
      rw [show besselWeight T t m = besselWeight T 1 m * besselWeight T (t - 1) m by
        rw [← besselWeight_add]; congr 1; ring]
      exact (mul_le_mul_of_nonneg_right (hw1.trans (mul_le_mul_of_nonneg_right hK
        (besselWeight_nonneg _ _ _))) (besselWeight_nonneg _ _ _)).trans_eq (by ring)
    exact ((abs_sub _ _).trans (by rw [abs_of_pos (besselWeight_pos _ _ _),
      abs_of_pos (besselWeight_pos _ _ _), add_comm])).trans (add_le_add_left htm _)
  · rw [add_zero]
    exact (abs_besselWeight_sub_le_of_two_mul_le (t := t) hT (not_lt.1 hlt)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (besselWeight_nonneg _ _ _)) (besselWeight_nonneg _ _ _))

private lemma besselCommutator_nonneg_bound {T : ℝ} (hT : 0 < T) {r t : ℝ} (hr : 1 / 2 < r)
    (ht0 : 0 ≤ t) (ht₂ : t ≤ r + 1) :
    ∃ C > 0, ∀ (g : CircleBesselSobolev T (r + 1)) (h : CircleBesselSobolev T (t - 1)),
      Summable (fun n : ℤ ↦ ‖∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
        g.coeff (n - m) * h.coeff m‖ ^ 2) ∧
      ∀ w : CircleBesselSobolev T 0,
        (∀ n : ℤ, w.coeff n = ∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
          g.coeff (n - m) * h.coeff m) →
        ‖w‖ ≤ C * ‖g‖ * ‖h‖ := by
  let K₁ : ℝ := |t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) + 2
  let K₂ : ℝ := 3 ^ t * 2 ^ (r + 1 - t); let C₀ : ℝ := (K₁ + K₂) * negWeightL2Norm T r
  refine ⟨max 1 C₀, lt_max_of_lt_left zero_lt_one, fun g h ↦ ?_⟩
  let f₁ := fun k ↦ besselWeight T 1 k * ‖g.coeff k‖
  let b := fun m ↦ besselWeight T (t - 1) m * ‖h.coeff m‖
  let f₂ := fun k ↦ besselWeight T (r + 1) k * ‖g.coeff k‖
  let g₂ := fun m ↦ besselWeight T (-r) m * (besselWeight T (t - 1) m * ‖h.coeff m‖)
  have hpt (n m : ℤ) : besselWeight T 0 n *
      ‖((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) * g.coeff (n - m) * h.coeff m‖ ≤
      K₁ * (f₁ (n - m) * b m) + K₂ * (1 * (f₂ (n - m) * g₂ m)) := by
    have htail : (if |(m : ℝ)| < 2 * |((n - m : ℤ) : ℝ)| then besselWeight T t n else 0) ≤
        K₂ * besselWeight T (r + 1) (n - m) *
          (besselWeight T (-r) m * besselWeight T (t - 1) m) := by
      split_ifs with hlarge
      · have hn_le : |(n : ℝ)| ≤ 3 * |((n - m : ℤ) : ℝ)| := by
          have := abs_add_le ((n - m : ℤ) : ℝ) m
          have hlt := hlarge; rw [Int.cast_sub] at this hlt ⊢; rw [sub_add_cancel] at this; linarith
        have htr := besselWeight_le_mul_of_abs_le_nonpos hT (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : t - (r + 1) ≤ 0) hlarge.le; rw [neg_sub] at htr
        have h1 := besselWeight_le_mul_of_abs_le hT (by norm_num : (1 : ℝ) ≤ 3) ht0 hn_le
        rw [show besselWeight T t (n - m) = besselWeight T (t - (r + 1)) (n - m) *
            besselWeight T (r + 1) (n - m) by rw [← besselWeight_add]; congr 1; ring] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htr
          (besselWeight_nonneg _ _ _)) (by positivity))
        rw [show besselWeight T (t - (r + 1)) m = besselWeight T (-r) m *
          besselWeight T (t - 1) m by rw [← besselWeight_add]; congr 1; ring] at h2
        exact h2.trans_eq (by dsimp [K₂]; ring)
      · exact mul_nonneg (mul_nonneg (by positivity) (besselWeight_nonneg _ _ _))
          (mul_nonneg (besselWeight_nonneg _ _ _) (besselWeight_nonneg _ _ _))
    rw [besselWeight_zero_left, one_mul, one_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have htot := (besselCommutator_split_le (t := t) hT n m).trans (add_le_add_right htail _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htot (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by dsimp [f₁, b, f₂, g₂]; ring)
  have hM := mul_nonneg (mul_nonneg (negWeightL2Norm_nonneg T r) (norm_nonneg g)) (norm_nonneg h)
  have hres := bessel_conv_bound (fun n m ↦ ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
      g.coeff (n - m) * h.coeff m) (summable_besselCommutator_term hr (by linarith) ht₂ g h)
    (by positivity) (by positivity) hM hM (wnorm_nn T 1 g.coeff) (wnorm_nn T (t - 1) h.coeff)
    (wnorm_nn T (r + 1) g.coeff)
    (fun m ↦ mul_nonneg (besselWeight_nonneg _ _ _) (wnorm_nn _ _ _ _)) (fun _ ↦ zero_le_one) hpt
    (bessel_l1_l2_eLpNorm_le hT hr (by ring : 1 - (r + 1) = -r) g h)
    (by simpa only [ENNReal.ofReal_one, one_mul] using bessel_l2_l1_eLpNorm_le hT hr g h)
  refine ⟨by simpa only [Real.rpow_zero, one_mul] using hres.1, fun w hw ↦ (hres.2 w hw).trans ?_⟩
  rw [show K₁ * (negWeightL2Norm T r * ‖g‖ * ‖h‖) + K₂ * (negWeightL2Norm T r * ‖g‖ * ‖h‖) =
    C₀ * ‖g‖ * ‖h‖ by dsimp [C₀]; ring]
  gcongr; exact le_max_right _ _

private lemma besselCommutator_neg_bound {T : ℝ} (hT : 0 < T) {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht0 : t < 0) :
    ∃ C > 0, ∀ (g : CircleBesselSobolev T (r + 1)) (h : CircleBesselSobolev T (t - 1)),
      Summable (fun n : ℤ ↦ ‖∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
        g.coeff (n - m) * h.coeff m‖ ^ 2) ∧
      ∀ w : CircleBesselSobolev T 0,
        (∀ n : ℤ, w.coeff n = ∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
          g.coeff (n - m) * h.coeff m) →
        ‖w‖ ≤ C * ‖g‖ * ‖h‖ := by
  let c : ℝ := (max 0 (1 / 2 - (r + t)) + (-t)) / 2
  have hmax_lt : max 0 (1 / 2 - (r + t)) < -t := max_lt (by linarith) (by linarith)
  have hc_pos : 0 < c := by dsimp [c]; linarith [le_max_left (0 : ℝ) (1 / 2 - (r + t))]
  have hc_neg_t : c < -t := by dsimp [c]; linarith
  have hc_half : c < 1 / 2 := hc_neg_t.trans (by linarith)
  have hc_rt : 1 / 2 - (r + t) < c := by
    dsimp [c]; linarith [le_max_right (0 : ℝ) (1 / 2 - (r + t))]
  let u0 : ℝ≥0 := ⟨c⁻¹, inv_nonneg.2 hc_pos.le⟩
  let s0 : ℝ≥0 := ⟨(1 / 2 - c)⁻¹, inv_nonneg.2 (by linarith)⟩
  let p0 : ℝ≥0 := ⟨(1 - c)⁻¹, inv_nonneg.2 (by linarith)⟩
  have hu0 : u0 ≠ 0 := NNReal.coe_ne_zero.1 (inv_ne_zero hc_pos.ne')
  have hs0 : s0 ≠ 0 := NNReal.coe_ne_zero.1 (inv_ne_zero (by linarith))
  have hp0 : p0 ≠ 0 := NNReal.coe_ne_zero.1 (inv_ne_zero (by linarith))
  have hp0_ge_one : (1 : ℝ≥0∞) ≤ (p0 : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
    change (1 : ℝ) ≤ (1 - c)⁻¹; rw [one_le_inv₀ (by linarith)]; linarith
  have htu : t * (u0 : ℝ) < -1 := by
    change t * c⁻¹ < -1; rw [← div_eq_mul_inv, div_lt_iff₀ hc_pos]; linarith
  have hrts : -(r + t) * (s0 : ℝ) < -1 := by
    change -(r + t) * (1 / 2 - c)⁻¹ < -1
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]; linarith
  let K₁ : ℝ := |t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) + 2
  let K₂ : ℝ := 2 ^ (1 - t)
  let N_u : ℝ := (∑' n : ℤ, besselWeight T t n ^ (u0 : ℝ)) ^ (1 / (u0 : ℝ))
  let N_s : ℝ := (∑' n : ℤ, besselWeight T (-(r + t)) n ^ (s0 : ℝ)) ^ (1 / (s0 : ℝ))
  let C₀ : ℝ := K₁ * negWeightL2Norm T r + K₂ * N_u * N_s
  have hNu : 0 ≤ N_u :=
    Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (besselWeight_nonneg _ _ _) _) _
  have hNs : 0 ≤ N_s :=
    Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (besselWeight_nonneg _ _ _) _) _
  refine ⟨max 1 C₀, lt_max_of_lt_left zero_lt_one, fun g h ↦ ?_⟩
  let f₁ := fun k ↦ besselWeight T 1 k * ‖g.coeff k‖
  let b := fun m ↦ besselWeight T (t - 1) m * ‖h.coeff m‖
  let f₂ := fun k ↦ besselWeight T (-(r + t)) k * (besselWeight T (r + 1) k * ‖g.coeff k‖)
  have hpt (n m : ℤ) : besselWeight T 0 n * ‖((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
      g.coeff (n - m) * h.coeff m‖ ≤
      K₁ * (f₁ (n - m) * b m) + K₂ * (besselWeight T t n * (f₂ (n - m) * b m)) := by
    have htail : (if |(m : ℝ)| < 2 * |((n - m : ℤ) : ℝ)| then besselWeight T t n else 0) ≤
        K₂ * besselWeight T t n * (besselWeight T (-(r + t)) (n - m) *
          besselWeight T (r + 1) (n - m) * besselWeight T (t - 1) m) := by
      split_ifs with hlarge
      · have hm_wt2 := besselWeight_le_mul_of_abs_le hT (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 0 ≤ 1 - t) hlarge.le
        have h1 : besselWeight T (1 - t) m * besselWeight T (t - 1) m = 1 := by
          rw [← besselWeight_add, show (1 - t) + (t - 1) = 0 by ring, besselWeight_zero_left]
        have h2 : besselWeight T (-(r + t)) (n - m) * besselWeight T (r + 1) (n - m) =
            besselWeight T (1 - t) (n - m) := by rw [← besselWeight_add]; congr 1; ring
        have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_wt2
          (besselWeight_nonneg T (t - 1) m)) (besselWeight_nonneg T t n)
        rw [h1, mul_one] at hle; exact hle.trans_eq (by rw [← h2]; ring)
      · exact mul_nonneg (mul_nonneg (by positivity) (besselWeight_nonneg _ _ _))
          (mul_nonneg (mul_nonneg (besselWeight_nonneg _ _ _) (besselWeight_nonneg _ _ _))
            (besselWeight_nonneg _ _ _))
    rw [besselWeight_zero_left, one_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htot := (besselCommutator_split_le (t := t) hT n m).trans (add_le_add_right htail _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htot (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by dsimp [f₁, b, f₂]; ring)
  have hB₂ : eLpNorm (fun n ↦ ENNReal.ofReal (besselWeight T t n) *
      ((fun k ↦ ENNReal.ofReal (f₂ k)) ⋆ᵣ₊ (fun m ↦ ENNReal.ofReal (b m))) n)
      2 Measure.count ≤ ENNReal.ofReal (N_u * N_s * ‖g‖ * ‖h‖) := by
    let w_t : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (besselWeight T t n)
    let w_s : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (besselWeight T (-(r + t)) k)
    let aE : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (besselWeight T (r + 1) k * ‖g.coeff k‖)
    let f2E : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (f₂ k)
    let bE : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (b m)
    have hcoe_inv (a : ℝ≥0) (ha : a ≠ 0) (x : ℝ) (hax : (a : ℝ) = x⁻¹) :
        (a : ℝ≥0∞)⁻¹ = ENNReal.ofReal x := by
      rw [← ENNReal.coe_inv ha, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hax, inv_inv]
    have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.coe_ofNat (n := 2)]; exact hcoe_inv 2 two_ne_zero (1 / 2) (by norm_num)
    have ht1 : ENNReal.HolderTriple (u0 : ℝ≥0∞) (s0 : ℝ≥0∞) 2 := ⟨by
      rw [hcoe_inv u0 hu0 c rfl, hcoe_inv s0 hs0 (1 / 2 - c) rfl, h2inv,
        ← ENNReal.ofReal_add hc_pos.le (by linarith)]; congr 1; ring⟩
    have ht2 : ENNReal.HolderTriple (s0 : ℝ≥0∞) 2 (p0 : ℝ≥0∞) := ⟨by
      rw [hcoe_inv s0 hs0 (1 / 2 - c) rfl, h2inv, hcoe_inv p0 hp0 (1 - c) rfl,
        ← ENNReal.ofReal_add (by linarith) (by norm_num)]; congr 1; ring⟩
    have hyoung_exp : (p0 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 + (s0 : ℝ≥0∞)⁻¹ := by
      rw [hcoe_inv p0 hp0 (1 - c) rfl, h2inv, hcoe_inv s0 hs0 (1 / 2 - c) rfl,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) (by norm_num),
        ← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
    have hhold1 := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (μ := Measure.count)
      (f := w_t) (g := f2E ⋆ₗ[Measure.count] bE) (hpqr := ht1)
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    have hyoung := eLpNorm_lconvolution_le hp0_ge_one (by norm_num : (1 : ℝ≥0∞) ≤ 2) hyoung_exp
      (Measurable.of_discrete.aemeasurable (f := f2E) (μ := Measure.count))
      (Measurable.of_discrete.aemeasurable (f := bE) (μ := Measure.count))
    have hhold2 := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (μ := Measure.count)
      (f := w_s) (g := aE) (hpqr := ht2)
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [show w_s * aE = f2E from funext fun k ↦
      (ENNReal.ofReal_mul (besselWeight_nonneg T (-(r + t)) k)).symm] at hhold2
    rw [show (fun n ↦ ENNReal.ofReal (besselWeight T t n) * (f2E ⋆ᵣ₊ bE) n) =
        w_t * (f2E ⋆ₗ[Measure.count] bE) from funext fun n ↦ by
      simp only [Pi.mul_apply, w_t, lconvolution_count_eq_addRingConvolution]]
    refine (hhold1.trans (mul_le_mul_of_nonneg_left (hyoung.trans (mul_le_mul_of_nonneg_right hhold2
      zero_le)) zero_le)).trans_eq ?_
    rw [eLpNorm_count_ofReal_eq (fun _ ↦ besselWeight_nonneg _ _ _) hu0
        (summable_besselWeight_rpow_neg hT htu), eLpNorm_count_ofReal_eq
        (fun _ ↦ besselWeight_nonneg _ _ _) hs0 (summable_besselWeight_rpow_neg hT hrts),
      eLpNorm_two_ofReal_weight g, eLpNorm_two_ofReal_weight h]
    change ENNReal.ofReal N_u * (ENNReal.ofReal N_s * ENNReal.ofReal ‖g‖ * ENNReal.ofReal ‖h‖) = _
    rw [← ENNReal.ofReal_mul hNs, ← ENNReal.ofReal_mul (mul_nonneg hNs (norm_nonneg g)),
      ← ENNReal.ofReal_mul hNu]; congr 1; ring
  have hres := bessel_conv_bound (fun n m ↦ ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
      g.coeff (n - m) * h.coeff m) (summable_besselCommutator_term hr ht₁ (by linarith) g h)
    (by positivity) (by positivity)
    (mul_nonneg (mul_nonneg (negWeightL2Norm_nonneg T r) (norm_nonneg g)) (norm_nonneg h))
    (by positivity) (wnorm_nn T 1 g.coeff) (wnorm_nn T (t - 1) h.coeff)
    (fun m ↦ mul_nonneg (besselWeight_nonneg _ _ _) (wnorm_nn _ _ _ _))
    (wnorm_nn T (t - 1) h.coeff) (fun _ ↦ besselWeight_nonneg _ _ _) hpt
    (bessel_l1_l2_eLpNorm_le hT hr (by ring : 1 - (r + 1) = -r) g h) hB₂
  refine ⟨by simpa only [Real.rpow_zero, one_mul] using hres.1, fun w hw ↦ (hres.2 w hw).trans ?_⟩
  rw [show K₁ * (negWeightL2Norm T r * ‖g‖ * ‖h‖) + K₂ * (N_u * N_s * ‖g‖ * ‖h‖) =
    C₀ * ‖g‖ * ‖h‖ by dsimp [C₀]; ring]
  gcongr; exact le_max_right _ _

private lemma besselCommutator_bound {T : ℝ} (hT : 0 < T) {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1) :
    ∃ C > 0, ∀ (g : CircleBesselSobolev T (r + 1)) (h : CircleBesselSobolev T (t - 1)),
      Summable (fun n : ℤ ↦ ‖∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
        g.coeff (n - m) * h.coeff m‖ ^ 2) ∧
        ∀ w : CircleBesselSobolev T 0,
          (∀ n : ℤ, w.coeff n = ∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
            g.coeff (n - m) * h.coeff m) →
          ‖w‖ ≤ C * ‖g‖ * ‖h‖ := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact besselCommutator_nonneg_bound hT hr ht0 ht₂
  · exact besselCommutator_neg_bound hT hr ht₁ ht0

private def besselCommutatorAux (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1) (g : CircleBesselSobolev T (r + 1))
    (h : CircleBesselSobolev T (t - 1)) : CircleBesselSobolev T 0 where
  coeff n := ∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
    g.coeff (n - m) * h.coeff m
  coeff_neg n := conv_hermitian (fun a b ↦ ((besselWeight T t a - besselWeight T t b : ℝ) : ℂ))
    (fun a b ↦ by simp [besselWeight_neg_freq]) g h n
    (summable_besselCommutator_term hr ht₁ ht₂ g h n)
  summable_bessel := by
    simpa only [Real.rpow_zero, one_mul] using
      ((Classical.choose_spec (besselCommutator_bound hT.out hr ht₁ ht₂)).2 g h).1

/-- **Lannes Bessel Commutator.** For `1 / 2 < r` and `-1 / 2 < t ≤ r + 1`, the commutator
`[Λ^t, g] h` with multiplier `besselWeight T t` maps `H^{r+1} × H^{t-1} → H^0` continuously. -/
def besselCommutatorCLM (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1) :
    CircleBesselSobolev T (r + 1) →L[ℝ] CircleBesselSobolev T (t - 1) →L[ℝ]
      CircleBesselSobolev T 0 :=
  mkConvCLM (fun n m ↦ ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ))
    (besselCommutatorAux T hr ht₁ ht₂) (fun _ _ _ ↦ rfl)
    (fun g h n ↦ summable_besselCommutator_term hr ht₁ ht₂ g h n)
    (Classical.choose (besselCommutator_bound hT.out hr ht₁ ht₂))
    fun g h ↦ ((Classical.choose_spec (besselCommutator_bound hT.out hr ht₁ ht₂)).2 g h).2
      (besselCommutatorAux T hr ht₁ ht₂ g h) (fun _ ↦ rfl)

@[simp] theorem coeff_besselCommutatorCLM (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1) (g : CircleBesselSobolev T (r + 1))
    (h : CircleBesselSobolev T (t - 1)) (n : ℤ) :
    (besselCommutatorCLM T hr ht₁ ht₂ g h).coeff n =
      ∑' m : ℤ, ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) *
        g.coeff (n - m) * h.coeff m := by rfl

/-- Compatibility of `besselCommutatorCLM` with `[Λ^t, g] h = Λ^t(g h) - g (Λ^t h)` in
`H^{-1}`. -/
theorem inclusion_besselCommutatorCLM_eq (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1) (g : CircleBesselSobolev T (r + 1))
    (h : CircleBesselSobolev T (t - 1)) :
    inclusion (by norm_num : (-1 : ℝ) ≤ 0) (besselCommutatorCLM T hr ht₁ ht₂ g h) =
      besselShiftCLM T t (by linarith : (-1 : ℝ) + t ≤ t - 1)
          (mulActionCLM T (by linarith : 1 / 2 < r + 1) (by linarith : -(r + 1) ≤ t - 1)
            (by linarith : t - 1 ≤ r + 1) g h) -
        mulActionCLM T (by linarith : 1 / 2 < r + 1) (by linarith : -(r + 1) ≤ (-1 : ℝ))
          (by linarith : (-1 : ℝ) ≤ r + 1) g
          (besselShiftCLM T t (by linarith : (-1 : ℝ) + t ≤ t - 1) h) := by
  ext n
  have hs1 := summable_coeff_mul T (by linarith : -(r + 1) ≤ t - 1) (by linarith : t - 1 ≤ r + 1)
    g h n
  have hs2 := summable_coeff_mul T (by linarith : -(r + 1) ≤ (-1 : ℝ))
    (by linarith : (-1 : ℝ) ≤ r + 1) g
    (besselShiftCLM T t (by linarith : (-1 : ℝ) + t ≤ t - 1) h) n
  simp only [coeff_inclusion, coeff_besselCommutatorCLM, coeff_sub, coeff_besselShiftCLM,
    coeff_mulActionCLM] at hs2 ⊢
  rw [← tsum_mul_left, ← (hs1.mul_left ((besselWeight T t n : ℝ) : ℂ)).tsum_sub hs2]
  exact tsum_congr fun m ↦ by rw [Complex.ofReal_sub]; ring

/-- Existence of a positive constant `C > 0` with
`‖besselCommutatorCLM T hr ht₁ ht₂ g h‖ ≤ C ‖g‖ ‖h‖`. -/
theorem exists_pos_norm_besselCommutatorCLM_le (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -1 / 2 < t) (ht₂ : t ≤ r + 1) :
    ∃ C > 0, ∀ (g : CircleBesselSobolev T (r + 1)) (h : CircleBesselSobolev T (t - 1)),
      ‖besselCommutatorCLM T hr ht₁ ht₂ g h‖ ≤ C * ‖g‖ * ‖h‖ :=
  ⟨max 1 ‖besselCommutatorCLM T hr ht₁ ht₂‖, lt_max_of_lt_left zero_lt_one, fun g h ↦
    ((besselCommutatorCLM T hr ht₁ ht₂).le_opNorm₂ g h).trans (by gcongr; exact le_max_right _ _)⟩

/-- **Kato–Ponce Tame Commutator Estimate.** For `1 / 2 < r` and `r + 1 ≤ t`, there exists `C > 0`
such that `‖[Λ^t, g] h‖_{H^0} ≤ C (‖g‖_{H^{r+1}} ‖h‖_{H^{t-1}} + ‖g‖_{H^t} ‖h‖_{H^r})` for all
`g ∈ H^t` and `h ∈ H^{t-1}`. -/
theorem exists_pos_norm_besselCommutatorCLM_tame_le (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ}
    (hr : 1 / 2 < r) (hrt : r + 1 ≤ t) :
    ∃ C > 0, ∀ (g : CircleBesselSobolev T t) (h : CircleBesselSobolev T (t - 1)),
      ‖besselCommutatorCLM T (by linarith : 1 / 2 < t - 1) (by linarith : -1 / 2 < t)
          (by linarith : t ≤ (t - 1) + 1) (inclusion (by linarith : (t - 1) + 1 ≤ t) g) h‖ ≤
        C * (‖inclusion hrt g‖ * ‖h‖ + ‖g‖ * ‖inclusion (by linarith : r ≤ t - 1) h‖) := by
  let K₁ : ℝ := |t| * max ((3 / 2 : ℝ) ^ (t - 1)) ((2 : ℝ) ^ (1 - t)) + 2
  let K₂ : ℝ := 3 ^ t
  let C₀ : ℝ := max K₁ K₂ * negWeightL2Norm T r
  refine ⟨max 1 C₀, lt_max_of_lt_left zero_lt_one, fun g h ↦ ?_⟩
  let g_lo := inclusion hrt g
  let h_lo := inclusion (by linarith : r ≤ t - 1) h
  let f₁ := fun k ↦ besselWeight T 1 k * ‖g_lo.coeff k‖
  let b := fun m ↦ besselWeight T (t - 1) m * ‖h.coeff m‖
  let f₂ := fun k ↦ besselWeight T t k * ‖g.coeff k‖
  let g₂ := fun m ↦ besselWeight T (-r) m * (besselWeight T r m * ‖h_lo.coeff m‖)
  have ht0 : 0 ≤ t := by linarith
  have hpt (n m : ℤ) : besselWeight T 0 n *
      ‖((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) * g.coeff (n - m) * h.coeff m‖ ≤
      K₁ * (f₁ (n - m) * b m) + K₂ * (1 * (f₂ (n - m) * g₂ m)) := by
    have htail : (if |(m : ℝ)| < 2 * |((n - m : ℤ) : ℝ)| then besselWeight T t n else 0) ≤
        K₂ * besselWeight T t (n - m) * (besselWeight T (-r) m * besselWeight T r m) := by
      split_ifs with hlarge
      · have hn_le : |(n : ℝ)| ≤ 3 * |((n - m : ℤ) : ℝ)| := by
          have := abs_add_le ((n - m : ℤ) : ℝ) m
          have hlt := hlarge; rw [Int.cast_sub] at this hlt ⊢; rw [sub_add_cancel] at this; linarith
        have h1 := besselWeight_le_mul_of_abs_le hT.out (by norm_num : (1 : ℝ) ≤ 3) ht0 hn_le
        have hmr : besselWeight T (-r) m * besselWeight T r m = 1 := by
          rw [mul_comm, besselWeight_mul_neg_order]
        exact h1.trans_eq (by rw [hmr, mul_one])
      · exact mul_nonneg (mul_nonneg (by positivity) (besselWeight_nonneg _ _ _))
          (mul_nonneg (besselWeight_nonneg _ _ _) (besselWeight_nonneg _ _ _))
    rw [besselWeight_zero_left, one_mul, one_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have htot := (besselCommutator_split_le (t := t) hT.out n m).trans (add_le_add_right htail _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htot (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by simp only [f₁, b, f₂, g₂, g_lo, h_lo, coeff_inclusion]; ring)
  have hM₁ := mul_nonneg (mul_nonneg (negWeightL2Norm_nonneg T r) (norm_nonneg g_lo))
    (norm_nonneg h)
  have hM₂ := mul_nonneg (mul_nonneg (negWeightL2Norm_nonneg T r) (norm_nonneg g))
    (norm_nonneg h_lo)
  let g' : CircleBesselSobolev T ((t - 1) + 1) := inclusion (by linarith : (t - 1) + 1 ≤ t) g
  have hres := bessel_conv_bound
    (fun n m ↦ ((besselWeight T t n - besselWeight T t m : ℝ) : ℂ) * g.coeff (n - m) * h.coeff m)
    (fun n ↦ by
      simpa only [g', coeff_inclusion] using
        summable_besselCommutator_term (r := t - 1) (by linarith) (by linarith) (by linarith)
          g' h n)
    (by positivity) (by positivity) hM₁ hM₂ (wnorm_nn T 1 g_lo.coeff)
    (wnorm_nn T (t - 1) h.coeff) (wnorm_nn T t g.coeff)
    (fun m ↦ mul_nonneg (besselWeight_nonneg _ _ _) (wnorm_nn _ _ _ _)) (fun _ ↦ zero_le_one) hpt
    (bessel_l1_l2_eLpNorm_le hT.out hr (by ring : 1 - (r + 1) = -r) g_lo h)
    (by simpa only [ENNReal.ofReal_one, one_mul] using bessel_l2_l1_eLpNorm_le hT.out hr g h_lo)
  refine (hres.2 (besselCommutatorCLM T (by linarith : 1 / 2 < t - 1) (by linarith : -1 / 2 < t)
    (by linarith : t ≤ (t - 1) + 1) g' h) (fun n ↦ by
      simp only [g', coeff_besselCommutatorCLM, coeff_inclusion])).trans ?_
  have hK₁_le : K₁ ≤ max K₁ K₂ := le_max_left _ _
  have hK₂_le : K₂ ≤ max K₁ K₂ := le_max_right _ _
  calc K₁ * (negWeightL2Norm T r * ‖g_lo‖ * ‖h‖) + K₂ * (negWeightL2Norm T r * ‖g‖ * ‖h_lo‖)
      ≤ max K₁ K₂ * (negWeightL2Norm T r * ‖g_lo‖ * ‖h‖) +
          max K₁ K₂ * (negWeightL2Norm T r * ‖g‖ * ‖h_lo‖) :=
        add_le_add (mul_le_mul_of_nonneg_right hK₁_le hM₁) (mul_le_mul_of_nonneg_right hK₂_le hM₂)
    _ = C₀ * (‖g_lo‖ * ‖h‖ + ‖g‖ * ‖h_lo‖) := by dsimp [C₀]; ring
    _ ≤ max 1 C₀ * (‖g_lo‖ * ‖h‖ + ‖g‖ * ‖h_lo‖) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Taylor's Commutator Estimate.** For `m > 0`, `s ≥ 0`, and `3 / 2 < s + m ≤ σ`,
`[Λ^m, f] g` lies in `H^s` with `‖w‖_{H^s} ≤ C ‖f‖_{H^σ} ‖g‖_{H^{s+m-1}}`, via
`Λ^s [Λ^m, f] g = [Λ^{s+m}, f] g - [Λ^s, f] Λ^m g`. -/
theorem exists_pos_norm_besselCommutator_taylor_le (T : ℝ) [hT : Fact (0 < T)] {m s σ : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (hsm : 3 / 2 < s + m) (hσ : s + m ≤ σ) :
    ∃ C > 0, ∀ (f : CircleBesselSobolev T σ) (g : CircleBesselSobolev T (s + m - 1)),
      ∃ w : CircleBesselSobolev T s,
        inclusion hs w = besselCommutatorCLM T (by linarith : 1 / 2 < s + m - 1)
          (by linarith : -1 / 2 < m) (by linarith : m ≤ (s + m - 1) + 1)
          (inclusion (by linarith : (s + m - 1) + 1 ≤ σ) f)
          (inclusion (by linarith : m - 1 ≤ s + m - 1) g) ∧
        ‖w‖ ≤ C * ‖f‖ * ‖g‖ := by
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_pos_norm_besselCommutatorCLM_le T
    (by linarith : 1 / 2 < s + m - 1) (by linarith : -1 / 2 < s + m)
    (by linarith : s + m ≤ (s + m - 1) + 1)
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_pos_norm_besselCommutatorCLM_le T
    (by linarith : 1 / 2 < s + m - 1) (by linarith : -1 / 2 < s)
    (by linarith : s ≤ (s + m - 1) + 1)
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun f g ↦ ?_⟩
  let f₀ := inclusion (by linarith : (s + m - 1) + 1 ≤ σ) f
  let u₁ := besselCommutatorCLM T (by linarith : 1 / 2 < s + m - 1)
    (by linarith : -1 / 2 < s + m) (by linarith : s + m ≤ (s + m - 1) + 1) f₀ g
  let u₂ := besselCommutatorCLM T (by linarith : 1 / 2 < s + m - 1)
    (by linarith : -1 / 2 < s) (by linarith : s ≤ (s + m - 1) + 1) f₀
    (besselShiftCLM T m (by linarith : (s - 1) + m ≤ s + m - 1) g)
  let w : CircleBesselSobolev T s := besselShiftCLM T (-s) (by linarith : s + (-s) ≤ 0) (u₁ - u₂)
  refine ⟨w, ?_, ?_⟩
  · ext n
    have hsA := summable_besselCommutator_term (by linarith : 1 / 2 < s + m - 1)
      (by linarith : -1 / 2 < s + m) (by linarith : s + m ≤ (s + m - 1) + 1) f₀ g n
    have hsB := summable_besselCommutator_term (by linarith : 1 / 2 < s + m - 1)
      (by linarith : -1 / 2 < s) (by linarith : s ≤ (s + m - 1) + 1) f₀
      (besselShiftCLM T m (by linarith : (s - 1) + m ≤ s + m - 1) g) n
    simp only [w, u₁, u₂, coeff_inclusion, coeff_besselShiftCLM, coeff_sub,
      coeff_besselCommutatorCLM] at hsB ⊢
    rw [← hsA.tsum_sub hsB, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    simp only [f₀, coeff_inclusion, besselWeight_add T s m n, besselWeight_add T s m k,
      Complex.ofReal_sub, Complex.ofReal_mul]
    have hmulC : ((besselWeight T (-s) n : ℝ) : ℂ) * ((besselWeight T s n : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_comm, besselWeight_mul_neg_order, Complex.ofReal_one]
    linear_combination (((besselWeight T m n : ℝ) : ℂ) - ((besselWeight T m k : ℝ) : ℂ)) *
      f.coeff (n - k) * g.coeff k * hmulC
  · have hf₀ : ‖f₀‖ ≤ ‖f‖ := norm_inclusion_le _ f
    have hg₀ : ‖besselShiftCLM T m (by linarith : (s - 1) + m ≤ s + m - 1) g‖ ≤ ‖g‖ :=
      norm_besselShiftCLM_le _ _ _ g
    calc ‖w‖ ≤ ‖u₁ - u₂‖ := norm_besselShiftCLM_le _ _ _ (u₁ - u₂)
      _ ≤ ‖u₁‖ + ‖u₂‖ := norm_sub_le u₁ u₂
      _ ≤ C₁ * ‖f₀‖ * ‖g‖ + C₂ * ‖f₀‖ *
            ‖besselShiftCLM T m (by linarith : (s - 1) + m ≤ s + m - 1) g‖ :=
          add_le_add (hB₁ f₀ g) (hB₂ f₀ _)
      _ ≤ C₁ * ‖f‖ * ‖g‖ + C₂ * ‖f‖ * ‖g‖ := by gcongr
      _ = (C₁ + C₂) * ‖f‖ * ‖g‖ := by ring

end PeriodicBessel
