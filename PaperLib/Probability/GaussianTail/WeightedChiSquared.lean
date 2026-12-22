module

public import PaperLib.Probability.Concentration.GaussianQuadraticForm

/-!
# Weighted Chi-Squared Sub-Gamma MGF and Laurent–Massart Tail Bounds

This module develops two-sided weighted chi-squared concentration inequalities for finite linear
combinations $\sum_{i \in s} w_i Z_i^2$ of mutually independent standard real Gaussian random
variables $Z_i \sim \mathcal{N}(0, 1)$ with nonnegative weights:

1. **Lower-tail sub-Gaussian MGF bound**: building on
   `ProbabilityTheory.hasSubGammaMGF_const_sub_gammaMeasure` and
   `TauCeti.Probability.chiSquaredMeasure`, the negated centered weighted sum
   $\sum_{i \in s} w_i - \sum_{i \in s} w_i Z_i^2$ satisfies `HasSubGammaMGF` with variance factor
   $2 \sum_{i \in s} w_i^2$ and scale parameter $0$.
2. **Strict and weak weighted Laurent–Massart tails (`ℝ≥0` weights)**: combining the lower-tail MGF
   bound with the upper-tail `iIndepFun.hasSubGammaMGF_sum_mul_sq_sub_gaussianReal` and
   `iIndepFun.measureReal_sum_mul_sq_gt_gaussianReal_le` from
   `PaperLib.Probability.Concentration.GaussianQuadraticForm` gives the unconditional strict
   lower tail ($<$), together with the weak lower ($\le$) and upper ($\ge$) tails under the
   positive-variance hypothesis $0 < \sum_{i \in s} w_i^2$.
3. **Real-weight (`∀ i ∈ s, 0 ≤ a i`) Laurent–Massart corollaries**: explicit centered tail bounds
   in terms of $2 \sqrt{\sum_{i \in s} a_i^2}\,\sqrt{t} + 2 (\sup_{i \in s} a_i)\,t$ and
   $-2 \sqrt{\sum_{i \in s} a_i^2}\,\sqrt{t}$, together with `Finset.sup'` and `‖a‖` ($\ell^\infty$)
   specializations.
4. **Non-vacuity and sharpness witnesses**: a concrete `[Nontrivial]` witness on `Fin 2 → ℝ` with
   `w = ![1, 2]` and `t = 1`, and a sharpness counterexample at `w = 0, t = 1` proving that both
   weak ($\le$ and $\ge$) tail inequalities fail when $\sum_{i \in s} w_i^2 = 0$.

## Main declarations

- `ProbabilityTheory.iIndepFun.hasSubGammaMGF_sub_sum_mul_sq_gaussianReal`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_lt_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_le_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_ge_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_gt_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_ge_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_lt_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_le_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_gt_sup'_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_ge_sup'_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_gt_norm_gaussianReal_le`
- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_sq_sub_ge_norm_gaussianReal_le`
- `ProbabilityTheory.exists_nontrivial_weighted_chi_sq_witness`
- `ProbabilityTheory.measureReal_zero_weight_chi_sq_weak_tail_eq_one`
- `ProbabilityTheory.exists_nontrivial_weighted_chi_sq_zero_sharpness`

## References

* Reihaneh Malekian, Hao Xing, Arian Maleki, *Is speckle noise more challenging to mitigate than
  additive noise?*, arXiv:2409.16585 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Lower-tail sub-gamma MGF and `ℝ≥0`-weighted Laurent–Massart tails -/

section NonnegWeights

private lemma two_mul_sqrt_sum_sq_mul_eq {ι : Type*} (w : ι → ℝ≥0) (s : Finset ι) (t : ℝ) :
    √(2 * ((2 * ∑ i ∈ s, w i ^ 2 : ℝ≥0) : ℝ) * t) =
      2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t) := by
  push_cast
  rw [show 2 * (2 * ∑ i ∈ s, (w i : ℝ) ^ 2) * t =
      2 ^ 2 * ((∑ i ∈ s, (w i : ℝ) ^ 2) * t) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- **Lower-tail sub-Gaussian MGF bound for weighted chi-squared sums**: for mutually independent
standard real Gaussian variables `Z : ι → Ω → ℝ` (`HasLaw (Z i) (gaussianReal 0 1) P`),
nonnegative weights `w : ι → ℝ≥0`, and finite index set `s : Finset ι`, the negated centered
weighted sum `ω ↦ (∑ i ∈ s, (w i : ℝ)) - ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2` satisfies
`HasSubGammaMGF` with variance factor `2 * ∑ i ∈ s, w i ^ 2` and scale parameter `0`. -/
theorem iIndepFun.hasSubGammaMGF_sub_sum_mul_sq_gaussianReal
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (w : ι → ℝ≥0) (s : Finset ι) :
    HasSubGammaMGF (fun ω ↦ (∑ i ∈ s, (w i : ℝ)) - ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2)
      (2 * ∑ i ∈ s, w i ^ 2) 0 P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hchi1 (i : ι) : HasSubGammaMGF (fun ω ↦ 1 - Z i ω ^ 2) 2 0 P := by
    have hlaw_sq : HasLaw (fun ω ↦ Z i ω ^ 2) (chiSquaredMeasure 1) P :=
      (⟨by fun_prop, gaussianReal_map_sq⟩ :
        HasLaw (fun x : ℝ ↦ x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1)).comp (hZ i)
    have hbase := hasSubGammaMGF_const_sub_gammaMeasure (a := (1 / 2 : ℝ≥0)) (r := (1 / 2 : ℝ≥0))
      (by norm_num) (by norm_num)
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by push_cast; rfl,
      ← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_one,
      ← hlaw_sq.map_eq] at hbase
    have hbase' := HasSubGammaMGF.of_map (X := fun y : ℝ ↦ ((1 / 2 : ℝ≥0) : ℝ) /
      ((1 / 2 : ℝ≥0) : ℝ) - y) hlaw_sq.aemeasurable hbase
    refine (hbase'.congr (.of_forall fun ω ↦ by
      change ((1 / 2 : ℝ≥0) : ℝ) / ((1 / 2 : ℝ≥0) : ℝ) - Z i ω ^ 2 = 1 - Z i ω ^ 2
      simp)).mono ?_ le_rfl
    apply le_of_eq; ext; push_cast; norm_num
  have hindep_term : iIndepFun (fun i ω ↦ (w i : ℝ) * (1 - Z i ω ^ 2)) P :=
    hindep.comp (fun i x ↦ (w i : ℝ) * (1 - x ^ 2)) (fun _ ↦ by fun_prop)
  refine ((HasSubGammaMGF.sum_of_iIndepFun hindep_term (s := s)
    fun i _ ↦ (hchi1 i).const_mul_nonneg (w i)).congr (.of_forall fun ω ↦ ?_)).mono ?_ ?_
  · simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  · exact le_of_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  · exact Finset.sup_le_iff.mpr fun _ _ ↦ by simp

/-- **Strict lower-tail Laurent–Massart inequality for `ℝ≥0`-weighted chi-squared sums**:
unconditionally for all `w : ι → ℝ≥0`, `s : Finset ι`, and `t ≥ 0`,
`P.real {ω | ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2 < (∑ i ∈ s, (w i : ℝ)) -
  2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t)} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_lt_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (w : ι → ℝ≥0) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2 <
        (∑ i ∈ s, (w i : ℝ)) - 2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t)} ≤ Real.exp (-t) := by
  have hq := (hindep.hasSubGammaMGF_sub_sum_mul_sq_gaussianReal
    hZ w s).measureReal_gt_quantile_le ht
  rw [two_mul_sqrt_sum_sq_mul_eq w s t, NNReal.coe_zero, zero_mul, add_zero] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- **Weak (`≤`) lower-tail Laurent–Massart inequality for `ℝ≥0`-weighted chi-squared sums**:
when `0 < ∑ i ∈ s, w i ^ 2`, for every `t ≥ 0`,
`P.real {ω | ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2 ≤ (∑ i ∈ s, (w i : ℝ)) -
  2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t)} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_le_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (w : ι → ℝ≥0) (s : Finset ι) (hw : 0 < ∑ i ∈ s, w i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2 ≤
        (∑ i ∈ s, (w i : ℝ)) - 2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t)} ≤ Real.exp (-t) := by
  have hq := (hindep.hasSubGammaMGF_sub_sum_mul_sq_gaussianReal
    hZ w s).measureReal_ge_quantile_le (Or.inl (mul_pos zero_lt_two hw)) ht
  rw [two_mul_sqrt_sum_sq_mul_eq w s t, NNReal.coe_zero, zero_mul, add_zero] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- **Weak (`≥`) upper-tail Laurent–Massart inequality for `ℝ≥0`-weighted chi-squared sums**:
when `0 < ∑ i ∈ s, w i ^ 2`, for every `t ≥ 0`,
`P.real {ω | (∑ i ∈ s, (w i : ℝ)) + 2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t) +
  2 * ((s.sup w : ℝ≥0) : ℝ) * t ≤ ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_ge_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (w : ι → ℝ≥0) (s : Finset ι) (hw : 0 < ∑ i ∈ s, w i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ i ∈ s, (w i : ℝ)) + 2 * √((∑ i ∈ s, (w i : ℝ) ^ 2) * t) +
        2 * ((s.sup w : ℝ≥0) : ℝ) * t ≤ ∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2} ≤ Real.exp (-t) := by
  have hq := (hindep.hasSubGammaMGF_sum_mul_sq_sub_gaussianReal
    hZ w s).measureReal_ge_quantile_le (Or.inl (mul_pos zero_lt_two hw)) ht
  rw [two_mul_sqrt_sum_sq_mul_eq w s t] at hq; push_cast at hq
  refine (le_of_eq ?_).trans hq; congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have hsplit : ∑ i ∈ s, (w i : ℝ) * (Z i ω ^ 2 - 1) =
      (∑ i ∈ s, (w i : ℝ) * Z i ω ^ 2) - ∑ i ∈ s, (w i : ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; constructor <;> intro hω <;> linarith

end NonnegWeights

/-! ### 2. Real-weight (`ℝ`) Laurent–Massart centered corollaries -/

section RealWeights

private lemma sum_coe_toNNReal_eq {ι : Type*} {a : ι → ℝ} {s : Finset ι}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, (Real.toNNReal (a i) : ℝ)) = ∑ i ∈ s, a i :=
  Finset.sum_congr rfl fun i hi ↦ Real.coe_toNNReal _ (ha i hi)

private lemma sum_sq_coe_toNNReal_eq {ι : Type*} {a : ι → ℝ} {s : Finset ι}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, (Real.toNNReal (a i) : ℝ) ^ 2) = ∑ i ∈ s, a i ^ 2 :=
  Finset.sum_congr rfl fun i hi ↦ by rw [Real.coe_toNNReal _ (ha i hi)]

private lemma sum_coe_toNNReal_mul_sq_eq {ι : Type*} {a : ι → ℝ} {s : Finset ι}
    (ha : ∀ i ∈ s, 0 ≤ a i) (z : ι → ℝ) :
    (∑ i ∈ s, (Real.toNNReal (a i) : ℝ) * z i ^ 2) = ∑ i ∈ s, a i * z i ^ 2 :=
  Finset.sum_congr rfl fun i hi ↦ by rw [Real.coe_toNNReal _ (ha i hi)]

private lemma sum_toNNReal_sq_pos {ι : Type*} {a : ι → ℝ} {s : Finset ι}
    (ha : ∀ i ∈ s, 0 ≤ a i) (ha_pos : 0 < ∑ i ∈ s, a i ^ 2) :
    0 < ∑ i ∈ s, Real.toNNReal (a i) ^ 2 := by
  rw [← NNReal.coe_pos]; push_cast; rwa [sum_sq_coe_toNNReal_eq ha]

private lemma sqrt_sum_sq_mul_eq {ι : Type*} (a : ι → ℝ) (s : Finset ι) (t : ℝ) :
    √((∑ i ∈ s, a i ^ 2) * t) = √(∑ i ∈ s, a i ^ 2) * √t :=
  Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) t

private lemma coe_sup_toNNReal_eq_sup' {ι : Type*} {a : ι → ℝ} {s : Finset ι}
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ((s.sup (fun i ↦ Real.toNNReal (a i)) : ℝ≥0) : ℝ) = s.sup' hs a := by
  refine le_antisymm ?_ ?_
  · have hnn : 0 ≤ s.sup' hs a := by
      obtain ⟨i, hi⟩ := hs; exact (ha i hi).trans (Finset.le_sup' a hi)
    rw [← Real.coe_toNNReal (s.sup' hs a) hnn, NNReal.coe_le_coe, Finset.sup_le_iff]
    exact fun i hi ↦ Real.toNNReal_le_toNNReal (Finset.le_sup' a hi)
  · exact Finset.sup'_le hs a fun i hi ↦ by
      rw [← Real.coe_toNNReal (a i) (ha i hi), NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun j ↦ Real.toNNReal (a j)) hi

/-- **Strict centered upper-tail Laurent–Massart inequality for `ℝ`-weights**: for mutually
independent standard real Gaussian variables `Z : ι → Ω → ℝ`, weights `a : ι → ℝ` nonnegative on
`s : Finset ι`, and `t ≥ 0`,
`P.real {ω | 2 * √(∑ i ∈ s, a i ^ 2) * √t +
  2 * ((s.sup (fun i ↦ Real.toNNReal (a i)) : ℝ≥0) : ℝ) * t <
  (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_gt_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (s : Finset ι) (ha : ∀ i ∈ s, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i ∈ s, a i ^ 2) * √t +
        2 * ((s.sup (fun i ↦ Real.toNNReal (a i)) : ℝ≥0) : ℝ) * t <
        (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i} ≤ Real.exp (-t) := by
  let w : ι → ℝ≥0 := fun i ↦ Real.toNNReal (a i)
  have hgt := hindep.measureReal_sum_mul_sq_gt_gaussianReal_le hZ w s ht
  refine (le_of_eq ?_).trans hgt
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [sum_coe_toNNReal_eq ha, sum_sq_coe_toNNReal_eq ha,
    sum_coe_toNNReal_mul_sq_eq ha (fun i ↦ Z i ω), sqrt_sum_sq_mul_eq a s t]
  constructor <;> intro hω <;> linarith

/-- **Weak (`≥`) centered upper-tail Laurent–Massart inequality for `ℝ`-weights**: when
`∀ i ∈ s, 0 ≤ a i` and `0 < ∑ i ∈ s, a i ^ 2`, for every `t ≥ 0`,
`P.real {ω | 2 * √(∑ i ∈ s, a i ^ 2) * √t +
  2 * ((s.sup (fun i ↦ Real.toNNReal (a i)) : ℝ≥0) : ℝ) * t ≤
  (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_ge_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (s : Finset ι) (ha : ∀ i ∈ s, 0 ≤ a i) (ha_pos : 0 < ∑ i ∈ s, a i ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i ∈ s, a i ^ 2) * √t +
        2 * ((s.sup (fun i ↦ Real.toNNReal (a i)) : ℝ≥0) : ℝ) * t ≤
        (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i} ≤ Real.exp (-t) := by
  let w : ι → ℝ≥0 := fun i ↦ Real.toNNReal (a i)
  have hge := hindep.measureReal_sum_mul_sq_ge_gaussianReal_le hZ w s
    (sum_toNNReal_sq_pos ha ha_pos) ht
  refine (le_of_eq ?_).trans hge
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [sum_coe_toNNReal_eq ha, sum_sq_coe_toNNReal_eq ha,
    sum_coe_toNNReal_mul_sq_eq ha (fun i ↦ Z i ω), sqrt_sum_sq_mul_eq a s t]
  constructor <;> intro hω <;> linarith

/-- **Strict centered lower-tail Laurent–Massart inequality for `ℝ`-weights**: unconditionally for
all `a : ι → ℝ` with `∀ i ∈ s, 0 ≤ a i` and all `t ≥ 0`,
`P.real {ω | (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i < -2 * √(∑ i ∈ s, a i ^ 2) * √t} ≤
  exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_lt_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (s : Finset ι) (ha : ∀ i ∈ s, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i <
        -2 * √(∑ i ∈ s, a i ^ 2) * √t} ≤ Real.exp (-t) := by
  let w : ι → ℝ≥0 := fun i ↦ Real.toNNReal (a i)
  have hlt := hindep.measureReal_sum_mul_sq_lt_gaussianReal_le hZ w s ht
  refine (le_of_eq ?_).trans hlt
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [sum_coe_toNNReal_eq ha, sum_sq_coe_toNNReal_eq ha,
    sum_coe_toNNReal_mul_sq_eq ha (fun i ↦ Z i ω), sqrt_sum_sq_mul_eq a s t]
  constructor <;> intro hω <;> linarith

/-- **Weak (`≤`) centered lower-tail Laurent–Massart inequality for `ℝ`-weights**: when
`∀ i ∈ s, 0 ≤ a i` and `0 < ∑ i ∈ s, a i ^ 2`, for every `t ≥ 0`,
`P.real {ω | (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i ≤ -2 * √(∑ i ∈ s, a i ^ 2) * √t} ≤
  exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_le_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (s : Finset ι) (ha : ∀ i ∈ s, 0 ≤ a i) (ha_pos : 0 < ∑ i ∈ s, a i ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i ≤
        -2 * √(∑ i ∈ s, a i ^ 2) * √t} ≤ Real.exp (-t) := by
  let w : ι → ℝ≥0 := fun i ↦ Real.toNNReal (a i)
  have hle := hindep.measureReal_sum_mul_sq_le_gaussianReal_le hZ w s
    (sum_toNNReal_sq_pos ha ha_pos) ht
  refine (le_of_eq ?_).trans hle
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [sum_coe_toNNReal_eq ha, sum_sq_coe_toNNReal_eq ha,
    sum_coe_toNNReal_mul_sq_eq ha (fun i ↦ Z i ω), sqrt_sum_sq_mul_eq a s t]
  constructor <;> intro hω <;> linarith

/-- **Strict centered upper-tail Laurent–Massart inequality (`Finset.sup'` form)** for a nonempty
finite set `s` and nonnegative weights `a : ι → ℝ` (`∀ i ∈ s, 0 ≤ a i`). -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_gt_sup'_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 ≤ a i)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i ∈ s, a i ^ 2) * √t + 2 * s.sup' hs a * t <
        (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i} ≤ Real.exp (-t) := by
  simpa only [coe_sup_toNNReal_eq_sup' hs ha] using
    hindep.measureReal_sum_mul_sq_sub_gt_gaussianReal_le hZ a s ha ht

/-- **Weak (`≥`) centered upper-tail Laurent–Massart inequality (`Finset.sup'` form)** for a
nonempty finite set `s` and nonnegative weights `a : ι → ℝ` with `0 < ∑ i ∈ s, a i ^ 2`. -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_ge_sup'_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 ≤ a i)
    (ha_pos : 0 < ∑ i ∈ s, a i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i ∈ s, a i ^ 2) * √t + 2 * s.sup' hs a * t ≤
        (∑ i ∈ s, a i * Z i ω ^ 2) - ∑ i ∈ s, a i} ≤ Real.exp (-t) := by
  simpa only [coe_sup_toNNReal_eq_sup' hs ha] using
    hindep.measureReal_sum_mul_sq_sub_ge_gaussianReal_le hZ a s ha ha_pos ht

/-- **Strict centered upper-tail Laurent–Massart inequality (`ℓ^∞` norm form)** over `[Fintype ι]`
for nonnegative weights `a : ι → ℝ`:
`P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * ‖a‖ * t < (∑ i, a i * Z i ω ^ 2) - ∑ i, a i} ≤
  exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_gt_norm_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * ‖a‖ * t <
        (∑ i, a i * Z i ω ^ 2) - ∑ i, a i} ≤ Real.exp (-t) := by
  have hnorm : ((Finset.univ.sup (fun i ↦ Real.toNNReal (a i)) : ℝ≥0) : ℝ) = ‖a‖ := by
    rw [Pi.norm_def]
    congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
    ext; simp [Real.coe_toNNReal _ (ha i), abs_of_nonneg (ha i)]
  simpa only [hnorm] using
    hindep.measureReal_sum_mul_sq_sub_gt_gaussianReal_le hZ a Finset.univ (fun i _ ↦ ha i) ht

/-- **Weak (`≥`) centered upper-tail Laurent–Massart inequality (`ℓ^∞` norm form)** over
`[Fintype ι]` for nonnegative weights `a : ι → ℝ` with `0 < ∑ i, a i ^ 2`:
`P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * ‖a‖ * t ≤ (∑ i, a i * Z i ω ^ 2) - ∑ i, a i} ≤
  exp (-t)`. -/
theorem iIndepFun.measureReal_sum_mul_sq_sub_ge_norm_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha_pos : 0 < ∑ i, a i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * ‖a‖ * t ≤
        (∑ i, a i * Z i ω ^ 2) - ∑ i, a i} ≤ Real.exp (-t) := by
  have hnorm : ((Finset.univ.sup (fun i ↦ Real.toNNReal (a i)) : ℝ≥0) : ℝ) = ‖a‖ := by
    rw [Pi.norm_def]
    congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
    ext; simp [Real.coe_toNNReal _ (ha i), abs_of_nonneg (ha i)]
  simpa only [hnorm] using
    hindep.measureReal_sum_mul_sq_sub_ge_gaussianReal_le hZ a Finset.univ (fun i _ ↦ ha i) ha_pos ht

end RealWeights

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Concrete `[Nontrivial]` positive Laurent–Massart witness** on `Fin 2 → ℝ` with standard
product Gaussian law `P`, coordinate projections `Z i ω = ω i`, weights `w = ![1, 2]`, and
threshold `t = 1`: the negated centered sum satisfies `HasSubGammaMGF ... 10 0 P`, and both the
weak upper tail at `3 + 2 * √5 + 4` and the weak lower tail at `3 - 2 * √5` are bounded by
`exp (-1) < 1`. -/
theorem exists_nontrivial_weighted_chi_sq_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Z : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) ∧
        HasSubGammaMGF (fun ω ↦ 3 - (Z 0 ω ^ 2 + 2 * Z 1 ω ^ 2)) 10 0 P ∧
        P.real {ω | 3 + 2 * √5 + 4 ≤ Z 0 ω ^ 2 + 2 * Z 1 ω ^ 2} ≤ Real.exp (-1) ∧
        P.real {ω | Z 0 ω ^ 2 + 2 * Z 1 ω ^ 2 ≤ 3 - 2 * √5} ≤ Real.exp (-1) ∧
        Real.exp (-1) < 1 := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let Z : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let w : Fin 2 → ℝ≥0 := ![1, 2]
  have hindep : iIndepFun Z P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) i).map_eq⟩
  have hw_sum : (∑ i : Fin 2, (w i : ℝ)) = 3 := by simp [w, Fin.sum_univ_two]; norm_num
  have hw_sq_nn : ∑ i : Fin 2, w i ^ 2 = 5 := by
    apply NNReal.eq; push_cast; simp [w, Fin.sum_univ_two]; norm_num
  have hw_sq : (∑ i : Fin 2, (w i : ℝ) ^ 2) = 5 := by simp [w, Fin.sum_univ_two]; norm_num
  have hw_sup : ((Finset.univ.sup w : ℝ≥0) : ℝ) = 2 := by
    have hsup : Finset.univ.sup w = 2 := by
      refine le_antisymm (Finset.sup_le_iff.mpr fun i _ ↦ ?_)
        (Finset.le_sup (f := w) (Finset.mem_univ (1 : Fin 2)))
      fin_cases i <;> simp [w]
    simp [hsup]
  have hw_pos : 0 < ∑ i : Fin 2, w i ^ 2 := by rw [hw_sq_nn]; norm_num
  have hsum_val (ω : Fin 2 → ℝ) :
      (∑ i : Fin 2, (w i : ℝ) * Z i ω ^ 2) = Z 0 ω ^ 2 + 2 * Z 1 ω ^ 2 := by
    simp [w, Fin.sum_univ_two]
  have hsg : HasSubGammaMGF (fun ω ↦ 3 - (Z 0 ω ^ 2 + 2 * Z 1 ω ^ 2)) 10 0 P := by
    have h := hindep.hasSubGammaMGF_sub_sum_mul_sq_gaussianReal hZ w Finset.univ
    rw [hw_sq_nn, show 2 * (5 : ℝ≥0) = 10 by norm_num] at h
    exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [hw_sum, hsum_val])
  have hge := hindep.measureReal_sum_mul_sq_ge_gaussianReal_le hZ w Finset.univ hw_pos
    zero_le_one
  have hle := hindep.measureReal_sum_mul_sq_le_gaussianReal_le hZ w Finset.univ hw_pos
    zero_le_one
  simp_rw [hw_sum, hw_sq, hw_sup, hsum_val, mul_one] at hge hle
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hge
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, Z, inferInstance, hindep, hZ, hsg, hge, hle,
    Real.exp_lt_one_iff.mpr (by norm_num)⟩

/-- **Zero-weight weak-tail evaluation**: on any probability space, when `w = 0` and `t = 1`, both
the weak `≤` lower-tail event and the weak `≥` upper-tail event equal `Set.univ` and have
probability `1 > exp (-1)`. -/
theorem measureReal_zero_weight_chi_sq_weak_tail_eq_one
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (s : Finset ι) :
    P.real {ω | (∑ i ∈ s, ((0 : ι → ℝ≥0) i : ℝ)) +
        2 * √((∑ i ∈ s, ((0 : ι → ℝ≥0) i : ℝ) ^ 2) * 1) +
        2 * ((s.sup (0 : ι → ℝ≥0) : ℝ≥0) : ℝ) * 1 ≤
        ∑ i ∈ s, ((0 : ι → ℝ≥0) i : ℝ) * Z i ω ^ 2} = 1 ∧
      P.real {ω | ∑ i ∈ s, ((0 : ι → ℝ≥0) i : ℝ) * Z i ω ^ 2 ≤
        (∑ i ∈ s, ((0 : ι → ℝ≥0) i : ℝ)) -
          2 * √((∑ i ∈ s, ((0 : ι → ℝ≥0) i : ℝ) ^ 2) * 1)} = 1 := by
  have hsup : (s.sup (0 : ι → ℝ≥0) : ℝ≥0) = 0 :=
    le_antisymm (Finset.sup_le_iff.mpr fun _ _ ↦ le_rfl) bot_le
  simp [hsup]

/-- **Sharpness counterexample for the `0 < ∑ w_i ^ 2` hypothesis**: on the nontrivial space
`Fin 2 → ℝ` with standard product Gaussian law `P`, at `w = 0` and `t = 1` (so `∑ w_i ^ 2 = 0`),
both weak (`≥` and `≤`) Laurent–Massart tail probabilities equal `1`, strictly exceeding
`exp (-1)`. -/
theorem exists_nontrivial_weighted_chi_sq_zero_sharpness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Z : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) ∧
        (∑ i : Fin 2, ((0 : Fin 2 → ℝ≥0) i) ^ 2) = 0 ∧
        Real.exp (-1) < P.real {ω | (∑ i : Fin 2, ((0 : Fin 2 → ℝ≥0) i : ℝ)) +
            2 * √((∑ i : Fin 2, ((0 : Fin 2 → ℝ≥0) i : ℝ) ^ 2) * 1) +
            2 * ((Finset.univ.sup (0 : Fin 2 → ℝ≥0) : ℝ≥0) : ℝ) * 1 ≤
            ∑ i : Fin 2, ((0 : Fin 2 → ℝ≥0) i : ℝ) * Z i ω ^ 2} ∧
        Real.exp (-1) < P.real {ω | ∑ i : Fin 2, ((0 : Fin 2 → ℝ≥0) i : ℝ) * Z i ω ^ 2 ≤
            (∑ i : Fin 2, ((0 : Fin 2 → ℝ≥0) i : ℝ)) -
              2 * √((∑ i : Fin 2, ((0 : Fin 2 → ℝ≥0) i : ℝ) ^ 2) * 1)} := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let Z : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun Z P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) i).map_eq⟩
  obtain ⟨h1, h2⟩ := measureReal_zero_weight_chi_sq_weak_tail_eq_one P Z Finset.univ
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, Z, inferInstance, hindep, hZ, by simp,
    h1.symm ▸ hexp, h2.symm ▸ hexp⟩

end Witnesses

end ProbabilityTheory

end
