module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.PsiMixing
public import Mathlib.Data.Nat.Fib.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Almost-Everywhere Khinchin–Lévy Denominator Growth Law

This module establishes the almost-everywhere Khinchin–Lévy exponential growth law for regular
continued-fraction continuant denominators `Dynamics.convDen x k` together with its
quadratic-irrational separation witness at the golden-ratio fractional part `(√5 - 1) / 2`:

1. **Khinchin–Lévy constant (`GenContFract.khintchineLevyConst`)**:
   `π ^ 2 / (12 * log 2)`, identified with the Gauss logarithmic moment
   `∫ x, (-Real.log x) ∂gaussMeasure` and shown to satisfy `1 < khintchineLevyConst`.
2. **Fractional-part and integer-translation invariance of `Dynamics.convDen`**:
   `Dynamics.convDen (Int.fract x) k = Dynamics.convDen x k` and `1`-periodicity
   `Dynamics.convDen (x + m) k = Dynamics.convDen x k` for all `x : ℝ`, `m : ℤ`, and `k : ℕ`.
3. **Almost-everywhere Khinchin–Lévy theorem**: combining Birkhoff's pointwise ergodic theorem for
   `gaussMap` on `(ℝ, gaussMeasure)` applied to `-Real.log` with the uniform `log 2` Gauss-orbit
   product discrepancy bound `abs_log_convDen_sub_sum_neg_log_le`, we prove
   `Real.log (Dynamics.convDen x k) / k → khintchineLevyConst` as `k → ∞` for
   `gaussMeasure`-almost every `x`, for `μ`-almost every `x` under any Borel measure
   `μ ≪ gaussMeasure` (or `μ ≪ volume.restrict (Icc 0 1)`), for restricted Lebesgue-almost every
   `x ∈ [0, 1)`, and — by `1`-periodicity and countable additivity over `[m, m + 1)` — for
   Lebesgue-almost every `x : ℝ`.
4. **Quadratic-irrational separation at `x_* = (√5 - 1) / 2`**: `x_*` is irrational in `[0, 1)`
   with fixed Gauss orbit `gaussMap x_* = x_*`, Fibonacci denominators
   `Dynamics.convDen x_* k = Nat.fib (k + 1)`, and strictly smaller asymptotic growth rate
   `Real.log (Dynamics.convDen x_* k) / k → Real.log ((1 + √5) / 2) < 1 / 2 < khintchineLevyConst`,
   demonstrating that the almost-everywhere law does not extend to all irrational numbers in
   `[0, 1)`.

## Main declarations

- `GenContFract.khintchineLevyConst`, `GenContFract.khintchineLevyConst_def`,
  `GenContFract.integral_neg_log_gaussMeasure_eq_khintchineLevyConst`,
  `GenContFract.khintchineLevyConst_pos`, `GenContFract.one_lt_khintchineLevyConst`:
  the Khinchin–Lévy constant `π ^ 2 / (12 * log 2)` and its positivity and `> 1` bounds.
- `Dynamics.convDen_fract`, `Dynamics.convDen_add_int`, `Dynamics.convDen_int_add`:
  fractional-part invariance and `ℤ`-periodicity of `Dynamics.convDen`.
- `GenContFract.ae_gaussMeasure_tendsto_log_convDen_div`,
  `GenContFract.ae_tendsto_log_convDen_div_of_ac`,
  `GenContFract.ae_tendsto_log_convDen_div_of_ac_volume`,
  `GenContFract.ae_restrict_Ico_tendsto_log_convDen_div`,
  `GenContFract.ae_volume_tendsto_log_convDen_div`: almost-everywhere Khinchin–Lévy convergence
  under `gaussMeasure`, absolutely continuous measures, `volume.restrict (Ico 0 1)`, and `volume`.
- `GenContFract.irrational_sqrt_five_sub_one_div_two`,
  `GenContFract.gaussMap_sqrt_five_sub_one_div_two`,
  `GenContFract.convDen_sqrt_five_sub_one_div_two`,
  `GenContFract.tendsto_log_convDen_div_sqrt_five_sub_one_div_two`,
  `GenContFract.log_one_add_sqrt_five_div_two_lt_half`,
  `GenContFract.log_one_add_sqrt_five_div_two_lt_khintchineLevyConst`,
  `GenContFract.log_one_add_sqrt_five_div_two_ne_khintchineLevyConst`,
  `GenContFract.not_tendsto_log_convDen_div_sqrt_five_sub_one_div_two`,
  `GenContFract.exists_irrational_mem_Ico_not_tendsto_log_convDen_div`: golden-ratio Fibonacci
  denominators and quadratic-irrational separation witness.

## References

* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

/-- Fractional-part invariance of continuant denominators: `convDen (Int.fract x) k = convDen x k`
for every `x : ℝ` and `k : ℕ`. -/
@[simp, grind =]
theorem convDen_fract (x : ℝ) (k : ℕ) : convDen (Int.fract x) k = convDen x k := by
  rw [convDen_eq_cfDen_gaussDigit, convDen_eq_cfDen_gaussDigit (α := x), Int.fract_fract]

/-- Right integer-translation invariance (`1`-periodicity) of continuant denominators:
`convDen (x + m) k = convDen x k` for every `x : ℝ`, `m : ℤ`, and `k : ℕ`. -/
@[simp, grind =]
theorem convDen_add_int (x : ℝ) (m : ℤ) (k : ℕ) : convDen (x + (m : ℝ)) k = convDen x k := by
  rw [← convDen_fract (x + (m : ℝ)), Int.fract_add_intCast, convDen_fract]

/-- Left integer-translation invariance (`1`-periodicity) of continuant denominators:
`convDen (m + x) k = convDen x k` for every `m : ℤ`, `x : ℝ`, and `k : ℕ`. -/
@[simp, grind =]
theorem convDen_int_add (m : ℤ) (x : ℝ) (k : ℕ) : convDen ((m : ℝ) + x) k = convDen x k := by
  rw [add_comm, convDen_add_int]

end Dynamics

namespace GenContFract

/-! ### 1. The Khinchin–Lévy Constant -/

section KhintchineLevyConstant

/-- The Khinchin–Lévy exponential denominator growth constant `π ^ 2 / (12 * log 2)` for regular
continued-fraction convergents. -/
noncomputable def khintchineLevyConst : ℝ :=
  Real.pi ^ 2 / (12 * Real.log 2)

/-- Definitional formula for `GenContFract.khintchineLevyConst`. -/
theorem khintchineLevyConst_def : khintchineLevyConst = Real.pi ^ 2 / (12 * Real.log 2) :=
  rfl

/-- Identification of `khintchineLevyConst` with the Gauss logarithmic expectation
`∫ x, (-Real.log x) ∂gaussMeasure`. -/
theorem integral_neg_log_gaussMeasure_eq_khintchineLevyConst :
    ∫ x : ℝ, (-Real.log x) ∂gaussMeasure = khintchineLevyConst :=
  integral_neg_log_gaussMeasure.trans khintchineLevyConst_def.symm

/-- Strict positivity `0 < khintchineLevyConst`. -/
theorem khintchineLevyConst_pos : 0 < khintchineLevyConst := by
  rw [khintchineLevyConst_def]
  exact div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos (by norm_num) (Real.log_pos one_lt_two))

/-- Strict lower bound `1 < khintchineLevyConst` (`π ^ 2 > 9 > 12 * log 2`). -/
theorem one_lt_khintchineLevyConst : 1 < khintchineLevyConst := by
  rw [khintchineLevyConst_def, one_lt_div (mul_pos (by norm_num) (Real.log_pos one_lt_two))]
  have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlog : 12 * Real.log 2 < 9 := by linarith [Real.log_two_lt_d9]
  linarith

end KhintchineLevyConstant

/-! ### 2. Almost-Everywhere Khinchin–Lévy Convergence -/

section AlmostEverywhereKhintchineLevy

/-- Deterministic transfer from Birkhoff convergence of `-Real.log` along the Gauss orbit of an
irrational `x ∈ [0, 1)` to convergence of `Real.log (Dynamics.convDen x k) / k`. -/
private lemma tendsto_log_convDen_div_of_tendsto_birkhoffAverage {x L : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x)
    (hbirk : Tendsto (fun k : ℕ ↦ birkhoffAverage ℝ gaussMap (fun y : ℝ ↦ -Real.log y) k x)
      atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop (𝓝 L) := by
  have hdiff : Tendsto
      (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ) -
        birkhoffAverage ℝ gaussMap (fun y : ℝ ↦ -Real.log y) k x)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun k : ℕ ↦ Real.log 2 / (k : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_one_div] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log 2)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have havg : birkhoffAverage ℝ gaussMap (fun y : ℝ ↦ -Real.log y) k x =
        (∑ j ∈ Finset.range k, -Real.log (gaussMap^[j] x)) / (k : ℝ) := by
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
    rw [havg, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right (abs_log_convDen_sub_sum_neg_log_le hx hirr k) hk_pos.le
  simpa only [add_zero] using (hbirk.add hdiff).congr fun k ↦ by ring

/-- Almost every real with respect to `gaussMeasure` lies in `[0, 1)` and is irrational. -/
private lemma ae_gaussMeasure_mem_Ico_and_irrational :
    ∀ᵐ x ∂gaussMeasure, x ∈ Ico (0 : ℝ) 1 ∧ Irrational x := by
  rw [ae_iff]
  have hrat : gaussMeasure (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
    apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null inter_subset_left ((countable_range _).measure_zero volume)
  have hsub : {x : ℝ | ¬ (x ∈ Ico (0 : ℝ) 1 ∧ Irrational x)} ⊆
      (Icc (0 : ℝ) 1)ᶜ ∪ {1} ∪ Set.range (Rat.cast : ℚ → ℝ) := by
    intro x hx
    by_cases hx01 : x ∈ Ico (0 : ℝ) 1
    · right
      have hnot : ¬ Irrational x := fun hirr ↦ hx ⟨hx01, hirr⟩
      obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot
      exact ⟨q, hq.symm⟩
    · left
      by_cases hx1 : x = 1
      · exact Or.inr hx1
      · left
        intro hIcc
        exact hx01 ⟨hIcc.1, lt_of_le_of_ne hIcc.2 hx1⟩
  exact measure_mono_null hsub <|
    measure_union_null (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1)) hrat

/-- **Almost-Everywhere Khinchin–Lévy Theorem under `gaussMeasure`**: for `gaussMeasure`-almost
every `x : ℝ`, `Real.log (Dynamics.convDen x k) / k → khintchineLevyConst` as `k → ∞`. -/
theorem ae_gaussMeasure_tendsto_log_convDen_div :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop
        (𝓝 khintchineLevyConst) := by
  have hbirk : ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun k : ℕ ↦ birkhoffAverage ℝ gaussMap (fun y : ℝ ↦ -Real.log y) k x)
        atTop (𝓝 khintchineLevyConst) := by
    simpa only [integral_neg_log_gaussMeasure_eq_khintchineLevyConst] using
      ergodic_gaussMap.ae_tendsto_birkhoffAverage_integral integrable_neg_log_gaussMeasure
  filter_upwards [ae_gaussMeasure_mem_Ico_and_irrational, hbirk] with x ⟨hx, hirr⟩ hlim
  exact tendsto_log_convDen_div_of_tendsto_birkhoffAverage hx hirr hlim

/-- **Almost-Everywhere Khinchin–Lévy Theorem under `μ ≪ gaussMeasure`**: for every Borel measure
`μ` on `ℝ` absolutely continuous with respect to `gaussMeasure`,
`Real.log (Dynamics.convDen x k) / k → khintchineLevyConst` as `k → ∞` for `μ`-almost every
`x : ℝ`. -/
theorem ae_tendsto_log_convDen_div_of_ac {μ : Measure ℝ} (hμ : μ ≪ gaussMeasure) :
    ∀ᵐ x ∂μ,
      Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop
        (𝓝 khintchineLevyConst) :=
  hμ.ae_le ae_gaussMeasure_tendsto_log_convDen_div

/-- **Almost-Everywhere Khinchin–Lévy Theorem under `μ ≪ volume.restrict (Icc 0 1)`**: for every
Borel measure `μ` on `ℝ` absolutely continuous with respect to restricted Lebesgue measure on
`[0, 1]`, `Real.log (Dynamics.convDen x k) / k → khintchineLevyConst` as `k → ∞` for `μ`-almost
every `x : ℝ`. -/
theorem ae_tendsto_log_convDen_div_of_ac_volume {μ : Measure ℝ}
    (hμ : μ ≪ volume.restrict (Icc (0 : ℝ) 1)) :
    ∀ᵐ x ∂μ,
      Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop
        (𝓝 khintchineLevyConst) :=
  ae_tendsto_log_convDen_div_of_ac
    ((absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc μ).mpr hμ)

/-- **Almost-Everywhere Khinchin–Lévy Theorem on `[0, 1)`**: for Lebesgue-almost every
`x ∈ [0, 1)`, `Real.log (Dynamics.convDen x k) / k → khintchineLevyConst` as `k → ∞`. -/
theorem ae_restrict_Ico_tendsto_log_convDen_div :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop
        (𝓝 khintchineLevyConst) :=
  ae_tendsto_log_convDen_div_of_ac_volume
    (Measure.restrict_mono_set volume Ico_subset_Icc_self).absolutelyContinuous

/-- **Global Almost-Everywhere Khinchin–Lévy Theorem on `ℝ`**: for Lebesgue-almost every `x : ℝ`,
`Real.log (Dynamics.convDen x k) / k → khintchineLevyConst` as `k → ∞`. -/
theorem ae_volume_tendsto_log_convDen_div :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop
        (𝓝 khintchineLevyConst) := by
  let P : ℝ → Prop := fun x ↦
    Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop
      (𝓝 khintchineLevyConst)
  have hIco : volume ({y : ℝ | ¬ P y} ∩ Ico (0 : ℝ) 1) = 0 := by
    have hae : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), P y :=
      ae_restrict_Ico_tendsto_log_convDen_div
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hae
  rw [ae_iff]
  change volume {x : ℝ | ¬ P x} = 0
  have hcov : {x : ℝ | ¬ P x} ⊆ ⋃ m : ℤ, ({x : ℝ | ¬ P x} ∩ Ico (m : ℝ) ((m : ℝ) + 1)) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
  refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun m ↦ ?_)
  have hshift : {x : ℝ | ¬ P x} ∩ Ico (m : ℝ) ((m : ℝ) + 1) ⊆
      (fun x : ℝ ↦ Int.cast (-m) + x) ⁻¹' ({y : ℝ | ¬ P y} ∩ Ico (0 : ℝ) 1) := by
    intro x ⟨hPx, hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · intro hPy
      apply hPx
      simpa only [P, Dynamics.convDen_int_add (-m) x] using hPy
    · change 0 ≤ Int.cast (-m) + x ∧ Int.cast (-m) + x < 1
      rw [Int.cast_neg]
      exact ⟨by linarith, by linarith⟩
  refine measure_mono_null hshift ?_
  rw [measure_preimage_add volume (Int.cast (-m)), hIco]

end AlmostEverywhereKhintchineLevy

/-! ### 3. Quadratic-Irrational Separation Witness (`x_* = (√5 - 1) / 2`) -/

section GoldenRatioSeparation

/-- The golden-ratio fractional part `(√5 - 1) / 2` is irrational. -/
theorem irrational_sqrt_five_sub_one_div_two : Irrational ((Real.sqrt 5 - 1) / 2) := by
  obtain ⟨heq, _, _, _, hirr, _⟩ := golden_ratio_infEval_witness
  exact heq ▸ hirr

/-- The golden-ratio fractional part `(√5 - 1) / 2` is a fixed point of `gaussMap`. -/
theorem gaussMap_sqrt_five_sub_one_div_two :
    gaussMap ((Real.sqrt 5 - 1) / 2) = (Real.sqrt 5 - 1) / 2 := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ 1) i := fun _ _ ↦ le_rfl
  obtain ⟨heq, _, _, _, _, _⟩ := golden_ratio_infEval_witness
  rw [← heq]
  exact gaussMap_infEvalInt_zero ha

/-- Every continuant denominator of `(√5 - 1) / 2` is a shifted Fibonacci number:
`Dynamics.convDen ((√5 - 1) / 2) k = Nat.fib (k + 1)`. -/
theorem convDen_sqrt_five_sub_one_div_two (k : ℕ) :
    Dynamics.convDen ((Real.sqrt 5 - 1) / 2) k = Nat.fib (k + 1) := by
  obtain ⟨heq, _, hlo, hhi, _, hdig⟩ := golden_ratio_infEval_witness
  have hx : (Real.sqrt 5 - 1) / 2 ∈ Ico (0 : ℝ) 1 := by
    rw [heq] at hlo hhi
    exact ⟨by linarith, hhi⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · rw [Dynamics.convDen_one, ← cfDigit_eq_cfPartQuotNat hx 0, hdig 1 le_rfl, Nat.fib_two]
    · rw [Dynamics.convDen_add_two, ← cfDigit_eq_cfPartQuotNat hx (m + 1),
        hdig (m + 2) (by omega), one_mul, ih (m + 1) (by omega), ih m (by omega),
        add_comm, ← Nat.fib_add_two]

/-- For `x_* = (√5 - 1) / 2`, the normalized logarithmic continuant denominators satisfy
`Real.log (Dynamics.convDen x_* k) / k → Real.log ((1 + √5) / 2)` as `k → ∞`. -/
theorem tendsto_log_convDen_div_sqrt_five_sub_one_div_two :
    Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen ((Real.sqrt 5 - 1) / 2) k : ℝ) / (k : ℝ))
      atTop (𝓝 (Real.log ((1 + Real.sqrt 5) / 2))) := by
  obtain ⟨heq, _, hlo, hhi, _, _⟩ := golden_ratio_infEval_witness
  rw [heq] at hlo hhi
  set x : ℝ := (Real.sqrt 5 - 1) / 2
  have hx : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  have hmul : x * ((1 + Real.sqrt 5) / 2) = 1 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp only [x]
    nlinarith
  have hinv : x⁻¹ = (1 + Real.sqrt 5) / 2 := inv_eq_of_mul_eq_one_right hmul
  have hneg_log : -Real.log x = Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [← hinv, Real.log_inv]
  have hbirk : Tendsto (fun k : ℕ ↦ birkhoffAverage ℝ gaussMap (fun y : ℝ ↦ -Real.log y) k x)
      atTop (𝓝 (Real.log ((1 + Real.sqrt 5) / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
    have hsum : (∑ j ∈ Finset.range k, -Real.log (gaussMap^[j] x)) =
        (k : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
      have hiter : ∀ j : ℕ, gaussMap^[j] x = x :=
        Function.iterate_fixed gaussMap_sqrt_five_sub_one_div_two
      simp_rw [hiter, hneg_log, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ hk_ne]
  exact tendsto_log_convDen_div_of_tendsto_birkhoffAverage hx irrational_sqrt_five_sub_one_div_two
    hbirk

/-- Strict upper bound `Real.log ((1 + √5) / 2) < 1 / 2`. -/
theorem log_one_add_sqrt_five_div_two_lt_half :
    Real.log ((1 + Real.sqrt 5) / 2) < 1 / 2 := by
  have hs5 : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  have hphi_lt : (1 + Real.sqrt 5) / 2 < 13 / 8 := by linarith
  have hexp_ge : (13 / 8 : ℝ) ≤ Real.exp (1 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
    norm_num [Finset.sum_range_succ] at hsum
    exact hsum
  calc Real.log ((1 + Real.sqrt 5) / 2)
      < Real.log (Real.exp (1 / 2)) :=
        Real.log_lt_log hphi_pos (hphi_lt.trans_le hexp_ge)
    _ = 1 / 2 := Real.log_exp (1 / 2)

/-- The logarithmic golden ratio is strictly smaller than `khintchineLevyConst`. -/
theorem log_one_add_sqrt_five_div_two_lt_khintchineLevyConst :
    Real.log ((1 + Real.sqrt 5) / 2) < khintchineLevyConst :=
  (log_one_add_sqrt_five_div_two_lt_half.trans (by norm_num : (1 / 2 : ℝ) < 1)).trans
    one_lt_khintchineLevyConst

/-- The logarithmic golden ratio differs from `khintchineLevyConst`. -/
theorem log_one_add_sqrt_five_div_two_ne_khintchineLevyConst :
    Real.log ((1 + Real.sqrt 5) / 2) ≠ khintchineLevyConst :=
  log_one_add_sqrt_five_div_two_lt_khintchineLevyConst.ne

/-- At the golden-ratio fractional part `x_* = (√5 - 1) / 2`, the normalized logarithmic continuant
denominators do not converge to `khintchineLevyConst`. -/
theorem not_tendsto_log_convDen_div_sqrt_five_sub_one_div_two :
    ¬ Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen ((Real.sqrt 5 - 1) / 2) k : ℝ) / (k : ℝ))
        atTop (𝓝 khintchineLevyConst) := fun h ↦
  log_one_add_sqrt_five_div_two_ne_khintchineLevyConst
    (tendsto_nhds_unique tendsto_log_convDen_div_sqrt_five_sub_one_div_two h)

/-- **Quadratic-Irrational Separation Witness**: there exists an irrational `x ∈ [0, 1)` whose
continuant denominators violate the Khinchin–Lévy growth law
`Real.log (Dynamics.convDen x k) / k → khintchineLevyConst`. -/
theorem exists_irrational_mem_Ico_not_tendsto_log_convDen_div :
    ∃ x ∈ Ico (0 : ℝ) 1, Irrational x ∧
      ¬ Tendsto (fun k : ℕ ↦ Real.log (Dynamics.convDen x k : ℝ) / (k : ℝ)) atTop
          (𝓝 khintchineLevyConst) := by
  obtain ⟨heq, _, hlo, hhi, _, _⟩ := golden_ratio_infEval_witness
  rw [heq] at hlo hhi
  exact ⟨(Real.sqrt 5 - 1) / 2, ⟨by linarith, hhi⟩, irrational_sqrt_five_sub_one_div_two,
    not_tendsto_log_convDen_div_sqrt_five_sub_one_div_two⟩

end GoldenRatioSeparation

end GenContFract
